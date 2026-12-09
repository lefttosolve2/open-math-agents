import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1.R1.H1`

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

def rootR116 : Nat := 0x100280000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000000ff000000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 116 ∨ x.val ∈ ([105, 103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 ≤ x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 119
(br 136
(br 98
(br 132
(br 86
(k 7 10 0x4dcab51a14970ab3f847ced8e2aa1fcc79a890cde5a7330a644854514b351e8c711e2ae2673968ab82a241ed1e6189d96cc71124b91e6139aa424e764edee1963646d3b30c4c8d27b4784ba4eb124e5552d9d9ed8e44c8fa6e97bec61a5e1a4f74b23a97c6c4b5325292d34cece691)
(br 118
(k 6 8 0x2566d1665292b27d5689055a16920e72d90a64938e62374b5994b4ec90c6d4e9125e559e60d46391f1f9da2626f1d0ef558d84887d4fa3c3e986ab1261748943b1e56a9)
(br 142
(k 7 11 0x1464592eb10ab458a7638fb4ad1b0fe63cecc299116a50a38d956146a4c6cab5892d14e4991e2c96d451624c9fd72850b927aa2c7c5894b377d89f23cc72e65611e8513f2714e529ce760a7aba154528a9dda49ba4e9dd56369101968b2f08b24c7b32cddf623c2eae443b1cab95847cbd454f5410fa2f95b3acde3618ea2c7e76a9)
(br 150
(k 6 9 0x14e75034a7d568929613b4facc4fa9cea2cc36a9cd2911135566a25c26d2e429914b4ad1e1cc8f2acc74c95b2acada564d07b27d54a2c4ceaa9)
(k 7 12 0x4bcb10a3a59f655d1c44d1b449373ed1b5fa7c9b9378dbcc27ca72c522a0a0a2aca727c214914fac5e21f69f1f69dd1c2d94655cad523c42e4b28512631e564843996d3ea92e827d4e912e430cba0dd553a8731f61f48795bc51b23d3ea912e0eef14f858d3b3289d9f5e29f1f88dbc54eb10913995227c7349a94db3d)))))
(br 120
(k 7 10 0x53cb45994e92a744f99213e64a2c458db2ba684899295a2d3a0fabf157515217dd3676a5192958c94584bb252b3e88b2452b4ee2e244c9538969952b7dae422d4a06745a9449916a90fa44a8e562ac3eaa47da6e4ecfb4ac5d1f6959b69aa54f891d1448c53bee8a2c6773d097bed4e0cad554cb522c3)
(br 138
(k 7 10 0x95842ac4a99bbec27cf34e87d20e9595a6d1e68da569d9384dd52fb8ea944e836c04a2bcd4e8b91d4adf6b9051cdc3f916ab4c8b12b43cd2b45a94da2c42663a1fd3eab162a3102ad428214876a94d2f0f3b5832a2e967dd144052b459324faad52c3)
(br 144
(k 7 11 0x2b49e90264a945292eb90c95391d3254a08b8b9f6c95ca744b6768389bc7426f5b8ecbc6496396cedf61ec89a7c538ed4fb0d07a581d5f71d44d2e1554ed4b9aab461c74ed93a44958969db134893d282ed52876a5b37122d509a2e8da4b5222055b456184088b45cfb3acb5721d4f705d459324ed22c328296bb421cc795a765165e22c4ba4c87186772aa7b9bbee3aa9)
(br 150
(br 84
(k 7 10 0x117112ed0e6479aa638772fc3ecadda26e4e9aa63a1df71d236a292b4384ee8a3565efb256ed48c4c3e8a218e2dc05024ac918b8499952b7dae41b45b1e6ed10efb4087308727df6813b66e122815c91d08149ab442a7c4bcca3b9134acd6916a84cc043ea7d56c3)
(k 7 10 0xc70c95595b130ab4c82dab502c311730d563ed1d4054eb91722b5029d0a715b132e43ed3b5395ac336897c9d1313b97c5c14ead89bec3b966ed0fb5382d9ab3b56b0d024bc9d96f0ad40c9eb62e457204d5a5b0c297133fc5c5988eafd4e102c31ee5392f1356bee6a91))
(k 7 12 0x44c4f64697a6e1233d3b52f9da26f720a0fa47a7c3e922ad2fdda097a95163dc153b270c90b997bddf60a742853cbd773992efb3b42b5da2aa8515b4b6189dc745995b2f7dbdc9291d05b40ab5862b5db27488c349447c56c0676a5d044ec7b52de61ec9d96d5a2057eed1415381f66f1d7d814c778ea1c2883daaa44a576c6d5345))))))
(br 106
(br 92
(br 72
(k 6 7 0x11b1d75114e4058628456bee3626c3bab456bedef450a79ea3a2aac356c842ac83de54e8b836ca5860db2909b3689b549d5f72d)
(k 7 12 0x1fc4d9b429d36eb1572b0eb1d1011f71d3f92b7595d3ec574fb404fa3ed5b4509756bacf225680a5c3ee3a80a569b0794792ead36c544754a1869b25d5a434459871d22e618b3b0d1e45d2ead3cc8496825dd73d1572d958499d43aaba8b29cc31458abee3a16d210a73ed028f25c4845b40a4d5aa9))
(br 97
(br 84
(k 7 12 0x27c2147776a449f877215da2162b1d0fb2853b4291d12f4ecb6123a2cf51d75a144ee3a6d4f896c1c96a242ecf47dbb522a71da0f12ed1490a946d4f83dcb4379b47bbb5223c5211eeed27f158ea6c20f4544816e4e1f65b96a426f1367b488408ef630f63bcdc554a148c8526ad)
(br 86
(k 6 10 0x8a9b4137479366da89421153fa6c2ad1e4dc1e42791234ece65ac9b52d3b9385b204a1a26839297dcd4112631dcc20c72f3992b83d765a137270c293c1e4291)
(k 7 10 0x23a8b1f4286a3c74a29d6519f62a790a33ea3af113e3e83acfa9fa284f9ef353c49aaba27d23a4c563a85101a29018e8850bf30855cd4f9449765a4b52176a4447476a85ee1429127a799087d9074d9e4839d6484ed1d67d3ca862a27c95883a564d9c4db5d0798ac75e2a5)))
(br 88
(k 7 10 0x7daec1493a8a3dc93c16ba9d08b5288ec6c9113e48a3aeb53886c9c4f9235d5143debb1d4daa4959f628b27475362854a14e27b1756c14a183fa6ca1a395a95bedd71507dae892a764e22e9593d7da6c3e87d9ea9dd609b9dc94a193d8dbee3af1)
(br 95
(k 7 9 0x28efb8a9e290a84458fa242797693f3c4459f6769e63a276832632b0a71e4b31d4ea6c135aaa2e5a2367dc063a4748b89f9286f16d4f274e8fb49d5a911f61f6f74e8a11da7d9e62a256ed0ed3c923271da4893b3b9084ecec275157dc75e2a5)
(br 89
(k 6 10 0x20e3c9e241d0b1d063bee3aa911d789451f676c750a24e870fb8a9da3ac75521f71d4e849d029d1158b9f6792a55a9b24e2a52722e53917079094b3ee2a475e2a5)
(k 7 10 0x76a6c22ca7488911171d75a8429dd629cfb3b5363ac7d9da9b9589e926a723c959f63eced9d9428714e0f69d9d5f623c7976a6e3a09b2268afb08996a7a8ea9ced48aa45487923aa97d847642792a5da0e6ab3b4fb488752048a9521232d4089d3dbedd6ad))))))
(br 86
(br 138
(br 117
(k 6 9 0x794b44be86f724e41646a71564e8524f254c15731717296a368f8516c6a5c7e5e2e4c795c248da3e45d4731e56fb13223cda548f225ef745cbe23cab31d42c3)
(br 97
(k 7 12 0x264589594c9b43eaa48fa5e9588f28e6e2649b23e4e1f68f2469ba29e42d8a3b18c711ea39ba1458e5627c5da4e8628cf731e9617655d0d2b11f4b9b97c498a295e52297210da51cdc1e4855d9274de96919f745408a3484256a5c9d235169a2ecfb9b9b51e146909e48555854a04832158ea1)
(k 7 13 0xc729ced28efb1da2528da656658881264ed63c9c508a73b49bbecf21665d9b44bced5dc84a393a948b8a2c6cab296486469b5392103ccd63e23e6f457dae47d92d1471f49c5163f2f03d8839792c5f25e733f87b3694737a592727b2f2aa5155550aa21744f927772f85dd469f9383cd455539cde362e4559365c98e5b063946752a252a849628c935ac9f93863a3c34a4c9f2fcde5709)))
(br 130
(k 7 11 0x12325e91d142458e3ac4d9d717122ed4e89b16b89a974108954b0c4d85da052254bb68b2705cd0517938b9172a92a2a5c5c5c92263bee2624689a9d1718efb758a2c346924414507a297263aa5872d05cbac1468555d2d2d8b94531ca2d2e3e292ab13db1ae425e274515175b1e5e1223697263c4e4e0b6ab13d2c4be3aae42f8973ab1e5709)
(br 118
(k 7 13 0x12723693aa421a7908a9113648aa63a2531323a52c7391902917b815cc74d91d1365761aa45d84dd43554f6456383d95d5220d029193d140c73a9e40f6511e4eaa90c732a44123432a4f2c3a295d2842ee1a1eebb30c7d9765f98c5fa7e8a7952c844ad568da6e0911ce37370919b98f2714a4dd864898f2baa84ed77102549ce6f1b2969d81367954ced8f1f152a591d8d89789cbe8b09)
(br 134
(k 7 11 0x1d4eb0755489731e2675cb417654ae4ea25c7952c842a53604dd14ea9d8d89b1521a50ab99691d0f21e593451272a4eab90f2a5909451453aaa4555413a94b210754e848eca6942cb5d6a70b93ad5244c36ae4eb96c5c2854a0ebb29a50a089a2a4c8121552c3)
(br 132
(k 7 12 0x1846921423d42a513b48890d14f219532276910859d9e54b3d03ecd4aa24e5dced2229426f553087b9392e653695513f1b2e475aad0ab102a6c6737da764ee4e11e560e7372af3d8d8591548d9726d52839a4f570e65586d5c98f6318f6f9a83ad2e790ca3caa68a75)
(k 7 10 0xa953839ced271d6a96189dbdc508f2eb05290b3b7ba449b8ea4ec7575aa5f7450c942880a9c9a9019db0c26a739dbed22186515f6652141375713b4531df67554cb4528a92e4ea26a75294b28c24ed75324ec3c952755386d1844c954509223ca95862a49d2ca4ea844f68a52cec638b9136a29e49d5d89b549d5f721))))))
(br 82
(br 100
(k 6 9 0x7dc742c5d63ad1d24e9291b53c368a9d0daae87baedf644c44ced2523a574bb9da4e8b11294a7a368ab4ea9e1b2124e173177584d917270b3b0936117211fd133b868a7166fb166654ac4ea6e3af1)
(br 92
(br 142
(k 7 11 0x3ddf63ed2754d146188da575d116c3368fe26f451619b9fdf71514142897a6efb46d3ba2895a3715142853f88d947506562a4539ce777f2367d91cdb0913b0549d65e1e4752a66e9dbee8a4ac51d577dcd50d3f823bec459948fa6c25eff2b36bc43a92b459090ea45becca1b6821327d9fc8b5085492e8adfc4392e424a730cfb4991cf21370d4ac978a924e6e95bede321)
(k 7 12 0x4249ebacfb2424c5093f833c5c9ecbdd72b0674592e2970723709296c326efba2893a2cfb30e424acfb0fb073faec61a420fb4b9949b41c1b6aab120ec3a2bcc848a90ba4e9073eaec5892761bce8a30c95c2497a4642656f13f897a4c9d0ea19d1745cadd70520e93a763c44991721a08f10db2161861c85e70d))
(br 134
(k 6 10 0xbf4940838bd54bb93d44939d623aebae91b3ae8aa927628b3b24eeb4f88b142539372324693bac599164dced1b8e8c346c7bced76f1)
(k 7 11 0x5141664193645d753b2727b0914e599472ed2b3e93af108b7584dbc4fe09f78a9c78a6c41d06515163acfe4aebaa1368a94dc50c6c4d8eba388399d761d67f0ce43d7656f13e88b2fc2e9ee79a6ca29472717eeb4ec547d8972a6123ec5397e4d8bf26d4225c8732c26361ef2522afb4e89b14e1f4428cf3b4f85d2451621567351064b9163ed665387d285366d10e22d664daa5e31d))))
(br 118
(k 0 0 0x0)
(br 92
(k 7 11 0xc91e65da1478a2e75047a4cd20ca789fd62595234c92b46ca1a8efb8e8a71d717047927378ea56fb3a841d434512790a64a2bed7609993c8498a4ec708f9a4ca539f74579c542c47b325d63cc18b249193891116c91d4eb5388a9e27f2441d62a96bae2e257154b5f705)
(k 7 12 0x24a46d7e870f192925a2a6c137558bbac26e4e3ec78c5cbf75c147d83ed17aaa0cbb3cc7dc744968b274d895c5cfb12b7dafc41a56a175c542acbb29e2624e9dc9453d153615653c4c4d963270b258bae0ac9)))))))
(br 80
(br 118
(br 132
(br 96
(br 134
(k 5 6 0x13526a4d576799442b62a25c7f1e68b529a41e71b47d0a2b48daed4b41)
(k 7 11 0x5b090bcd2e6b202aa9ec4f9e68b24e4d642bb1014de4e07544cee3e4bd3b28e2ee5e9dd16265949dcb4114a9a3c541954a30cea51cbb25cd34507f52d044dd1a4388730ceb3595a3c9da3e22f35898773dd571eea30ee7ba3e56ab25e9d92b2ec29c87549773ba292b5144855a1b656a55568255456cdc3a86d1dd1a55d3e43cae6b1b))
(br 102
(k 6 12 0x2cc998654ce4ebb14a22566404f35f91514b215d8476aa8aafcb31153daeccb3711508a90897a569ba67154850265215768f202485771b)
(k 7 12 0x2d8f73743449a9426e664d537137331554d5225490b3b8b9334bd3b8989da6b174de36b308f9588f5364e4d47bd165e4cc47cac28b1d5066f1b12e7bcbc25f0d9993548c9ee649cf70d2770ee54d6676bb0ee1224298c429375d9dd1e10a77558a309326ceaa92161a49d214dd7722aa90b651a1502c3)))
(br 102
(br 128
(k 7 13 0x11e851766514561c7c4a5824a62e0a18f74526e9dda4cabb079215aabf8ec9c92a5217e5d9968a13b2569fa771d32afdab2108727c5713e6d928932e6a789f1ee3a9d99490a6e57c6d091484ca4852a42c769e9d9dc242774f9029b5d843a6d671b)
(k 7 10 0x23d2930c3593613696ca4f6b3048cb6c24968a12d9da3d4324a7b94aec2cd0622c44cf74b1832b0c13f8b61ecc1a2a6d3e25247a926d032ca6929a973368b0cd5292c32f40d1577150d5898bb8d9170d523e26f746e3a29d17909252425da3c5dc6c2fe568eb56322fcc30c32ce8e8314f4dd665fc746189d266d55fbcc51d35b285f26ea62566723d376184de9290994958eaee2afb))
(br 97
(br 96
(k 6 9 0xa2c8447c9c485f2085a2c95210ab4294a1227121ccb297bc4c94a6e23c93a56851f5f214665246ab7bc544de2a25e9dab49da5ebb7b89f40420d363dab4428fa52aee4f0d)
(k 7 10 0x101033d148586aa444e5240880d14a93a8899e54b210bb9386723c8e8af377d88525e5b1532128def1509abde26968f723b0123e938f789a46421f2475217bc4c99a430d548a305ba3a6e51d2b7c92f28c1d57e26d5b497b9e44a4f73e68a998f751a141d4ada28fb8eaa62ad5))
(br 137
(br 96
(k 7 9 0x27d4b2113f2513e2748fa3c54a289d13eab92945485234d62a1764fa6c9111e9da9652f711e4e8ca2152129642c94b9cd5221eeab15735157153e945484428fb351562edee4fc944fc5536f910a274851a44d53b3d953454d87b2acc91413daecfa27ca0a5e9daed4b0d)
(k 6 10 0x8ebeca323aa928a8ea14a50874291d54a6c8b8a5242917bab44762a9088a9f4a58688ed149114a3dc85eebb10a2429b136ab136bb4e91b090d15f213a949edeebb042a3c9a90a7b7baad22c9))
(k 7 11 0x4842ed830d04fc550d10b0121aa55f90114b0d5d846e4a9b1367cc5494a360db1ba289f45ca29f21f32536c6d230113a428d2525353e89f13baa9ecc9a284da7cad2ed4b0d60c9c10a54bed0e214a94d84ad234da1a4ec844cdf7155f849d2286d14329aa2a486aed3652c844d89b7dc555a2749109d4dc85931d)))))
(br 106
(br 134
(br 102
(k 7 11 0x94c748d93701116f313e438428fe9f056cce6a7b0fe9b8b8832531d4051620c892154eb311627d333cd364853311740a8e360f2499025b4853326619dee7f9dafc97891cb4a4c9eb620c3ccf6a91e68b998871ec81276918a579a2e4223aa906752a15d64d52311d93a4c8ba0546c3)
(k 7 10 0x2b479ae431d3348cf345b0c8ba46eb0935c8eb294b94589b294bf1e6b98a9e44d9d66197244cb91294bde6c33ae2a26ceb30c979f494ae44d8b12fcfa4a47d4758655c7f137335ccd475841618c31d7175ca06728518e8e9362b51d7583ac7453bcd724cd172672f2768999c75a7c1dc9b4beb2ad1024fd15acbcc3ac7586a9))
(br 128
(br 102
(k 7 11 0x1450ff1505d0ca93ae92b1d1234594f2122e1268b8e9470fe93127a391b49d748a4547dc751711545c8e9245ca71e69308b3fc8e423ec90a2b1740afc1f7470b6909763a27c48676939ec5d2062e07f8ba4a9b91acc8ba3a475ee0f23d92b1d9394511748d02a38a9174a51d48c91a2c40a8e42c3)
(k 7 12 0xad244a2a425147f2362ab924e23428a7748ab64229a2466b177893545d2312378a8c3e92328b35569e62ac30938d8a7276c3939231749945c568ba56d3b93b0c2ea2e41cbf5392761a46420fb30e8a51cacaecdc3ccd45198f1f1452ad8626a91a6d0b498a89a9354dac4b31f68d9214d5220bb354dafc4ad3baea424ed579ab0de31d))
(br 131
(br 142
(k 7 12 0x22cc32562ee91a4461b3461aa6b72714e548a766c6c3f93517261984754a50a45d3a2fc4aa9d170ea94b0d2224c4e9ec7554cb453830d6d166189d0fecd2a49aa8f572ac843fa6a5489ba8aa39525866a5b143aea9e7fb9831d0a9922ca7156c345e9315)
(k 7 11 0x9aa4ec31225f966cd78ca493945549e266c644894a5c8a96189d0a961ab4aa30de2186830fe40ab461bcc4a52361d143f91653eaf3566c848984895a79afd9a2a52b245721369595a565e6a90aa91e94c868e4ae6a91a45872d22661a2e2ccc341831eca94b0d179588ba6c4da94cd26a4d952c3568cd0f225a9b549274bca4ccd4353d1663b0de715))
(br 125
(br 138
(k 7 12 0x1134ac59d1c61a0c5298675a7cad166758a96192b5cbe4334fe4e52b27295ae4c32b5d71704bccc7f66bcca2a724a4b8a8a3f8c6ba18e27c5897e4b1ecff471865fa4c30dd63fa969210a3cd14428c2c7163a388b99c584ca7b3ce9e7f9a8aca8e3dd15531d)
(k 7 11 0xb925a245e2c309192b3496a4aeb0671fc7b4d65a254588963d9fd359cc749c8aca8ea99284e90b2d04ed268e0ee56984b19ace459b343aa8ea98ec4c4742055aeb4e9454b424d8675c7552162eb152c326a274b34a9531d7883c68f391673520c3093b1d1529aab59b19))
(k 7 12 0x25a0ee3cca55ac318658953251565c84a90b3958854a8d871d15a5263a2571d4585ca347d33466ab4526564fe2631e9f1d4c9239289b474cd242b914958bae2e0ab26e46979d4831164d95650dd69f14991a271d0813c92f54ab587150c39c89d908c32e4215861fd73479685c986912a49d898b313ebf44ceb069968851e4fac31524b65679ae62af9)))))
(br 102
(br 142
(br 100
(k 6 9 0x23c7b0bb479728d8954853afb09b8b94f07090ca49d4594e0f7334d52530c341fcbb9287d916bb328bb4a8bb1167dae50b01)
(br 82
(k 6 11 0x8520e8f2baa2a12f10c33ed337b8858d8c307f86afde217e7f8488720e8320e8b1665697e2ccbb22e0e7f90d943ad273033311721868c349d1b4860f2905da2cc33ed09328b08eba49e63641d1f15)
(br 76
(k 5 8 0x1152ed290da0ab3545483a55768f1095f9095dbc441cda1f7218a830a526d04b369fd0a41d2ab9)
(k 7 10 0x17492a2a6d08b32c345ca543288a2fcb3439094f8b32ed2b470b92fd164050753c8c849f6a281b5e286a370992890c547d916955c845c041dcf7bb879c569efb425769322a80a52478fb7888499480a6c4e935256370759891a153525e3fc5445a55720f655572556370107f5ca3715274215254860283ca57e8d))))
(br 148
(br 134
(k 6 10 0x9ca6ceb0f38a90a9a85dc86ca2ce2e8b09baee2a3aca39ca42c324299a6a0ca8b4aa4ac9192758eb53890b244853e49d924cde6c11ee939413cd3b90a66bb45845ccceb107459234ecf333c8586a5)
(br 131
(k 7 10 0x20cc95997e8d09119c81519371726a53e46202b32fc3288accecabb408b3121b2aed4a8b123458d61213584b8dd554a64a9c2ed2a2fc484f6bb9a8bf24299aee2a9906d0da8f3c66a45478cd51a1acbb26c8aa8a15e428b528f320c454ca93a8abf0853d94648536ad09a92ab2cce2a2949590aed02c3)
(k 6 8 0x1865d96725186a488b264fe2ec2966740b0e8a0814fafdd71514e6192a8d8a730d1ba28eb1e317166538a764c6e4b01)))
(br 100
(k 6 9 0x24a8cbec2cb3590c1c9288dc95e68bc042e4c126cfa4852745889539250aba672d5d9f45056514ab2cee428b7989abdd014ce2f0d)
(k 7 10 0x1012372512a2ee4a2e5238aa64799761b449e0ebb478bf2ede22ec8486d2562af35c9130833ce430713e79c243051e3cd73154685960f211130d1e644c2430dee27cad8b8849f6bf10797aa6bb24e2ee0ec379c55033520e485271d645a9c33b0cad868f1095c263624444a7de33526e8dc541fc679da367591b3ac428f23fa6d5b0d8b81831b9ac249991e8dc5425f358486761c35e6a5))))
(br 86
(br 142
(br 132
(k 7 11 0x1331621b4a93ad1436953150555886d2a4ea0fec72ae2a4b02155663ac6aa404549d4b1a28fb4ac95d24a98ad1c5d8bb22a30b1d3631c8523d8623d1a2acc74553230c2a9875510a30aed633505dd16022a4bb3a86d2a62a9311e214b32ecea25c86a367f58855a372f23e95d1446c8f36cdd35083cde568dd262aa5)
(br 125
(k 6 10 0x10112664a7430c919acb43a8c94288f31e6b3909d31d393a8eb31e8aa919230c919a94b210c751c93758514da54d6463cd447d1d3618e47d15860f23fcd46d4854b15)
(k 7 12 0x63a6ceb24275c341ed3a15341838514eaa91929d8694580883c6c9d2ac5587f4db1d338a9f41013c9769b20ea5908c73ac792528d91e26d8e6d8aa6421455a37359c84293707968eb1929b24e4ba96422ac8da6ceb8ac5c08f2acc7838b186a16724d44a43baae0e8596863886a4e8a75549350f2549d43ca9642152930db2906d83a3c1d536c70a53dd0a264a53caae2ac3)))
(br 138
(br 97
(k 6 9 0x12314645d231072f3686d52d641e5021e54a23c8131de631d0d91d3426cbb868992951e28d56212792150226c4d9f68f63cd44c91a1b4794088d2a8c11e4499b4d21e453537b99b54b29)
(k 7 9 0x10d8bac42c4c79a9f463a64588810f7477d890ca5323ec4c8ba5e1629b25ef3a6863a64b12044c9629b9ac241b54713a86d643ed09a6a044c8fb2358bac4ba667b9e68b8b31b5324bc7595679d348d9567992f234b1b9cd61216690ca5f6a5))
(k 6 8 0x49ceb2b27594b17064c5e267594a7d117215622c4404b18ba6e6a25c26e4e4d50a4bc5d4b09162948c1212859a836aec36a1275a154ac3)))
(br 134
(br 82
(k 7 12 0x9f3ccbb14f515165d92975a14799274591b474f34b883c750b0904663a6d4589da7c1667f22cdb1d2ecce27cb0c750af10da12e42ac4758489b2fde242441d164dc55e610a8b20e4db0c429e7095dae445b24459367588b10a78d944dc544eea28da2a75c5d3e5d99242422e6684c55e610ac324299c4c2ee433b1864f841b0d7622d93273ae52c1)
(br 78
(k 6 10 0x3e411d41c5c2ecf3b5a2d36273172727d408f391ac42668ba4d238e921247157987ca4d76b9053cf67d8988b9d545177254d87b2ec3dd3c3d977071173aa6d72c9)
(k 7 10 0x1e2b12a42a460976649f4ef1304a5238cc548ba3af158bac368bb20f39428f960b0c8e8eb4586d177136185d993291e31d9987540424de31d3262e0c3294747ca3b1b0c9458c325cd72307b22cda78c5c8e9925dc4e9e24c619ecab11579a2c2c51649e664cc3d92d484ef4361aee0eb9)))
(br 138
(br 82
(br 96
(k 5 7 0x267090a6cce2e9a8acae5e67d0ce19d163ec8b90884a7cfe8d)
(k 7 11 0x1352043ad161f53323a7f2568ebaccef115d8b9e62565da36679a83ae6e19de3173ce9a12e3f8c3419554acf345dce521fd290fb424ff1b11633a3ef18e9b43cd1a3e88d95c46cfb9abc63a8504bcc34588b46897a5cfa67958fb5d8a7897d361222e0e6d7989722c8494750d4f7d9fc949e44d5493fa149592b45df68391b0fe47becbb26c7ba2ee64ac9b8f9b63ab9))
(k 6 10 0xba17626f907d7c9ee2ea462663ee8e91a6e3a3ec8ea467d899173ec9989b8b91d7d8813ea0dd6b109b2ecfb48c8384a9a5f6938e923588771fc8f1f6871767b22e7d9e65da4df2b9))
(k 6 8 0x41c5d87baedf683c84b28ea46d62f110a368789fc851366d3a81247f9abc45c9e28509722d72214978d85fa148ca5667789b56309)))))))
(br 73
(br 92
(br 130
(br 120
(k 7 12 0x2ec53c7c23aab9cc5c22d4a48c9c97931a390d93bac4e8a93a83b97f1749d07458774f5d641d7606f4e91b6723a254ba47527869d5373324e2153619dd641ceb14e9b9992726ceb8b8eb2a4a514a9b61c8c528c34750a45e7214ac39183ac7446c244693a2369a8ea5b1730cbb2b)
(br 132
(k 6 8 0x14a1451b310a9314a29111d5282a93d54944429c51a2571749d1f56d0422e4556833c5c489e633a2d1a81)
(br 126
(k 6 10 0x1f68ba15925d95a8108b838c322e4619c978f819c779c914228c25f13a8b25a99be62e911578ea0e918912ee3f31)
(br 138
(k 5 9 0x29c8d2b42563a256593ccbb3e86714471468f32ed3b310fa15b452d90745cfe6392b49dd701)
(k 7 12 0x514214a9526462b44695aa921a9e95a858bce4a08549231da28758b6a711729d0280ab445d5a910c5234ad8ba3aa909b2462e9d9c9411012e95a4e8c348d163f2711d2b4eb4c4c21273ad5a6122ca74092312731d2a7cc7491c1e024e818657333ecbb548813e458ceb49d1a6a9177c98c7d986bb08d275167cca5232d)))))
(br 134
(br 120
(k 5 7 0x22f01294528a526e662954e26e2ec90aaa2e754e9330de9b4a89d2fd4b1d)
(br 128
(k 6 9 0x93be523129504f9429aa30c7ec5d5a411d6485e61926acee361d69731e475f21224295548549d48515a4da559b1d)
(br 144
(k 6 8 0xf314b4114e19b653089d266cd79b244689b2b52a274799e54b29136948cd04da065ea95684594f3b79b542ae57676a53c8950f2d5295521d4184de956683c9d45a4c9ab9bc2951a64a2d3b1d)
(k 7 10 0x10afd22ecd4245292724f333cdf212d56985ab510569d6813542055a5dcb50a1841c63aa5849450a2951458ea949681c54e5b8d8ad4766675b5552324255aa1dceaa90951dde65d87b8ee610eea73a9929b0818483b98666192611924914e5b8d8d575ab59b41))))
(br 126
(br 124
(k 6 9 0x255768ec1c0c33112a4ec84274ca42a463a20e995d87d18aa764c6c2349d9092d13d42d55223159317)
(br 142
(k 7 12 0x10a215921943348a42a36e29119a8391f8acc44553a4a81768b4ed3a654c8652547dacb154688d274a4a7679528652944ecf232b15932111a2362a3344893b243433bab4ca244996289a98c45276591568b42846ab49da6c4b4c2994ac043ed174e88aa74953b89d2957e21445d1f329dcc710e639558ba5536f1)
(br 148
(k 7 9 0x19a314cd4c841e733546a44484813288196848d3d3b46ab418699c1d1b3291b96aec2b51b7da2e6186510a4acb5322375f09e42c1d1b0110a62a8a48e0e55d070c79d99a9911aa73ee362948d4be2ec9)
(k 7 11 0x2944dc9cc1d5a30c83a36033507d18e99121a7a9e36485354b60ec914a19a912b47b15ac3202276913355a99090cf5222e29110248c855a55d07276f180a34a59a9212fa85294348a7c853997b144867a808b1bad4f97cd59317))))
(br 138
(br 124
(k 5 10 0x8d3349d07d9328bcad37243336689bc853b6509d95a032d)
(br 106
(k 5 8 0xa923a7959495cb430e4615b234bdd625e8b25a9995bdc9595a8e9e6fb11a3c8ff01)
(k 7 10 0x969e27f15aeb25656a032309d1e34d9595a919311f72179a9430c855699a2b497b35323c54a0c779cc5213c42b4ff0146cd42cb2146a5a13a66cacbb242ad7b88d17679a7490ab5f7290459fcc729ea4a5af712a294fefb9892b256f7256fb04ecae0e4ddf765908792a442952ad07f4ab36020fefb1f65f93619d098fa95e31d)))
(br 132
(k 6 9 0x12d3cc215564c8f152cd410290bce822424d9d52b2b490bce6acd0ca428a9184ea2346521413e422b755549d59a2442451a66c84ab2823caaaa9628164a938d0454c84b2bc54b1d)
(br 128
(k 7 11 0x5142565a850eaa2aa42364278891153239688394e48cb52128a0bb4593a4296aa63ac5145488ad234475867990b54569f24a9523e8f97d890b5464a5af9538a2b2453ca4d58fa2e0923fa542448a909211fd2aad12128221c477dd14eaa924e13675909458da9e3acd)
(k 7 10 0x4d95acd0957892162cb49ca5a7892d3c4fe315222776590c7454a424cd2104dccc3aa66ab2d099a3755488b2aaa6f2aa9b90c759af9078cd454be4788c94ed964256d1b4ac90b25299687992d489454b553216a91b122a0d1462ce41d55298829eb654b15232d0c5296ae31522282a51aa1e58a52d5d2d54862a6459637174ec863b07)))))))
(br 86
(br 72
(br 130
(k 6 10 0x1d693cbcc3152d512d7da2e9988184917758bb938949aa77619244acee839093ae2e31476aee4e5f)
(br 106
(k 3 4 0x129253274742365301)
(br 142
(k 7 13 0x1872d1db4528a968a294b5790bec9194f8da2e115f66192f50d1b76bf4528d309090a5a7e9f6c59487ebb42390709319521db451d6c53be4c959174263622e849db1b629091eeed5d97c909454e6323143baedfa1fc770be238ee1a68a7326e468edaac6cab848514d2732eca29b4a980cec45cca296324dd1b0ee9d7d83ee5ac51217d99602cd)
(k 7 10 0x109232fd1fa6687ea132f30d4a0e7214251b3f51a40445d86fd1facd40cd449c409872d80919123838fb8ba329db0dfa45c65464315870166ca43164e1dc4edfb196183491b1b30ca2c7c554e61cc81619273dc775dcee12ed))))
(br 64
(br 102
(k 6 9 0x1f65063691a5301132246f7619f7150ee7b8d50ef413e8276f797b547b92193ca5870d1419ac24848fda08849fb4115558e6f219a91b4ac9b948fd2435513e97cd59317)
(k 7 11 0x51521274bb145548949770d4065a2a545908bb3ec47907959767d9d62a4a47ba0e8b9179d96c9dc85fac30fb8a91580a1a4d44c8fa4e4858bb25fa24e9d2a48bb260aeb085a08429fac32ee6a0fd2ee6a8a9842d85b2362aa91861873546a8285768398ce93aee0b09))
(br 128
(k 6 10 0xeb30ccd0c20bb9abf515354da990c242847a147d89991bf5d648c4a6368b8fb8ea14968a78ea547da8294a3b4566b24a08c33ac4cc6c7323cbb8e8eb5160a26c4354593b0ddaa9)
(br 144
(k 7 10 0x3b43a9331d08ba0f1d4eb242ee764ecc936a94475f64748e86125c9d8bbf592eb0da4dc8aca50d354c23b47da0f1d51476a3b0d21a4760ed554b0c314a5a09da25c1cd3b46e6a611b53218b1d3b553090671cd4a355524753723b1b2528dbf447a37094c894c5c53d4e8b8894bc6c8bbec594c223b1b53c3592cd)
(k 7 11 0x11976a0b093ac4c90d6ab349aa5276854c6454c35156a8a982b0c4d5057589abf59ac920a3ae1a265fa236fd14b0d669071db0d41552082b550d61aa4649860a4aac8d957358bb25d6fd11b8e917097cd5931b7e875a36d525a99a36c986b348e839a666a4d5da82c24c341)))))
(br 98
(br 84
(br 130
(k 5 9 0x4e9aa639231d0da2e92b76c243c9e2c3202524da4e9574bc7923e3aeb15630de2a5)
(br 132
(k 6 9 0xcd19aa520e1dd8e559211c4913288d994c70ce8f0e6ab4c8ab23c909954b1d12b485013c8c746d1d45eaa276c72ac8f9682251e63c9d1f07b208ee44c6c49d1e63cae82ed)
(k 7 11 0x294ed1ab151220cb372751b90c744863a6189d2046f66a2af911522aeb14e8ab35f248446ceba0d14619f6a0cb4174f245ca2beceb30ccaf90918da428a8ab96a663a12b63826cb5231d102c3256908819692d504798db35db0104adab2d6192b2572146c4c9213a8753558646d5b48cb63b07)))
(br 85
(k 6 9 0x8a9e3071078e992fd14a2960a08580c6d2b76839a6425e42a58ec2445dfa1e317828a0bf48d416125052127a5ccee718e85ce2efd22f056491d48cadc6e02eb)
(br 83
(br 131
(k 5 7 0x242244c993a120aa3cc8463916918ed6c3254a848790872c92a852463b1b)
(br 95
(k 5 8 0x9142466849e0ad548a2c49e0284cec8ba5e42676fb212668795288ec048ebf48ec25231b)
(k 7 10 0x18e8b3ac84cec8e8917699a3b6122431d325fa335f31b0f13c8c74c93b3ad1b1aa78bece21d70511d8dc243c6128ba36fb4891728a2062efb11b30d2264bf430d273ad23050f247505236ed488c74cc24833d19a488cd426761871f4cd3b7d818e39c763e3f4f18bd5c4763e8b99dd6244489443ad228d12250466be466a76ed809e6254918e9e63677)))
(k 7 10 0x3c44b8f184845c750711b8ec2496c164e911154265693929274f18ba36cd08e6a845d230578b0c8a9177e91522e95bc60a11c7306d95a3c22466cae2ef18489106748a2d2b8390742478a0a3c6132b0e678cec7e8f324248c76131b22e0e248a431d4bbed7ea5))))
(br 100
(k 6 8 0x236ed09b4293a4852b1d105435e2909faa51394b496c5e0a09963a2e9b7ebac1da9508f86a759a4348ebc4cd5289d41d36bb)
(br 102
(br 93
(k 6 8 0x1db1b404619da9523a7c8811f7218a81e27199c7420666f986a7497838a5c1c5daf75f87da1a670e278bdd2aa5)
(k 7 11 0x86a543ed0d4ac5c6703fcbd36f71f61cdf26a8d52431d8684ddf26523b0d80901425155148e94b0d12f86b5536a90a93c4d54d8d5141484f9242d554c367645c479e2fd23f01112355530d7588f0992962ef12328ab55f6a71228d91b23620291a4c9c8e102994b87db5412f7dc75e20758ebf41a63b0126af98d91b6aa454e2132b1e6fb1321ee833cce246521236fd489b484909959368da7d4abf))
(k 7 12 0x14e8e91522b1d4ca6c8e922eb0496569d9651e539223b45390d76c75364344951e53c15d6a920e9082dc1de23ee2a0792460f2120ef11e315529051d486a0a25a7583c748a92731e0a4761a25a95a3a752460e9b21a838fb41c7da7c7dc749a0c22ec150d13707aaa9d52c31154292230d464e8f112212273123279089178c1d0d09b3c4f22663fc1c8e9e6fb38c554abf))))))
(br 143
(br 59
(br 92
(br 130
(k 6 10 0x7b1fa9b2ac42a9c18e958a9fac309715a8f2e96240c24213574d97c558c1246962ad525d8a731d338a8a722e53a6de2849d43a87ea549d434de1e30d9a89d1e30d6484dccd1730e468b)
(br 134
(k 7 12 0x9ac04c9101948bb58a143254e2668ba82814db3445cea919929d13b3ac3c95742aad1a47513478552152e45c2050a4b48d324eb4908d2a9414b4c9234ea2342da050b791e68bdcd36ad0c35d858d649dcd49db251645ceb558ab1773345cc35691746cf355c8e992505e76d236505e7734da5445d36aba4210291ab5d6d5)
(br 126
(k 7 9 0x13b80a64a5a768da9c9d89531696c30b142a2a9aa662b456a3d87230c53ae52315155888b26c55d5aab9a8c564c5c259929188f10a62a9e762b57610aad195360c23cab4c50f14c96245d92855582c6768b08b30d62bb0b0d0d2345aac3da6d2b1d)
(k 6 11 0x75cd430e5626d2b8ac744794145d1d3ad2e504c345d564b48aa351d2528edcd4ec509ba089b8b8c953b34187458a84dc5cc329e42d51328a98a2ac58d14cd27695b163b09))))
(br 86
(br 102
(k 6 8 0x2827511e949093f58a23cfd9aa64245f680b54759362830d405e645c436427eb0e528113b2d9f6758fd253014348f3cd36c9)
(br 132
(k 6 11 0xc50fb1865598f2b28b3b8092212eab12ec7435631d0a5d5d561758e2451e2c4ab97c7540c148d8f63051323673559572664cea6c74d8abccd2b0f74b618a0d14c315248b1c3389163b1676ed)
(br 117
(k 5 7 0x2358261c34a0987011aa7ea1b171522a61a4888f2ac48d32c712254b0c7eb26031d)
(br 97
(k 7 10 0x8ea1a8294580aa42a46982b048095182a44588b69987920ac12c479a068a26c7da3d8f152524066a0f3452969da45aa0f254cec548a5c04f34514b4ee0289a45db210639ee7620a8e92176a3df61ec21aae63a3d360b6909e458a155641576fd)
(k 6 9 0x1848a842b25fb0113a275fab10bb7ea4482a1a515fa3f47d9da9711d7d932c747a3616296c1430902588ed60c34275023b58229d1b156c743562fd3e8ed16276bf44d9763dc152313)))))
(br 88
(k 7 10 0x16c8b5393e55b146391b53c4c17645a560a898c58484ea26951e28da9dfa91082b1d2a2ad0962882a1455b14408aba2cbb55841a1491a2d8e957eb0c1e26091d548f346cdb0d4a91d41464a3b0d4e901435153c5aa2131741412a5d3253b1d12e475473253a7b46dfa9b)
(br 84
(k 7 11 0x30de6cd12d3ae0284b144352a1d7010f63998e5591f0962c744d90d31c8d6184f8f655c24c362c140f6fb8e8a72460a23aeb6291d23b0d13e48a2b0514e4fd2145536f361b5411e4dc244fb358209f80b34558ab398c79dc258a20a84b149d9f6a70f621ad579a6d86ed)
(br 85
(k 7 9 0x264c309aa35fa2750930e0a11f0913e25c8580a6c4690ac376b047e8ed1e286a744ebf536275d6c9079808851e48ea65fa47452eaec9099236523f5158ec05d60eb4cc749591b052764ece661bb612c5)
(k 7 12 0x30d2b0532494a3a20286c9592cd20a668cd3cc86c74899370564a748a92943440522d56684ee1a1d5fa811fa4342553f2966b244d9870513a3249f899534ee121d48da7d9a3ec63a144098e9161bb5823ecfd04c922c78ea0a46c63ceddb0923a265019487313b80c6ddacd08abcdf6c31aa94a3a1864cca51d7e91d8482658f1d061bf50230d1a245332980bad8aa7))))))
(br 66
(br 86
(br 100
(k 6 10 0x2266685c99a8f19a9f22e9b4089f1d69758bf45c8fb2ae264b53693c1423afd4d8fb7589b27d9b01)
(br 118
(k 6 7 0x1013f4809230921a4092780922c710241509488911225b538fd63b0c9d9158990593840a44515418993b4796e12c1)
(br 130
(k 7 10 0x4cc4dbec2d936a71232d847c8d8ec31015068e91861ac62a2c5fb1d1f65394b8b8816389729cc78a8911f68bd8463d45fb1309b228b69984fa6d4e2942c4fb3561c9c5883ab045cac68e5289ed4d450e64f96d0309)
(k 7 11 0x1239cbf48ba47154348488148c75a961b411410eb52b042aeeb8ba0452ac61a0b98bac28105cce51ab17e8a096246ae44e53f58d4eeb80cd466a1a1f73b30dfb2908f31dd61861a848a511afd0d252c252227d4148c3ee5a153454268275236021f7391f7150c35598e46bf427e8e52c25631d))))
(br 77
(k 7 11 0xa5abae455d4a64864a95822031d187053cc64864bf464a96af175c95c08bbc60a7eaad9221aa5245820d240992610ae25a2d729710d415aa4144b6523cbb479a95820b7350fc48852bc63b2f46c828a586bcd72a7156247054355215280c142a60a86a02ed6090d11d80bf43a9224095280c15724144cbf47eae592c7)
(br 68
(k 6 12 0x8499a9921230e1a44c12335288a3ca429d233578badfab10c358c1482a261630d7599a61b5414154c258a09d96e1216d86a7212ab60bb458a94668fd588eb5594ac9)
(br 149
(k 7 10 0x4b44fbc445d1d5c8c761858c75d71511d628c1768972a4a375855b557228d9b0118a147558ab27ca947b143c572a58e84f956c115225cc355b15db091526094a618c91db2718ec34a8c72ac93a5c63986424c393a3d7305)
(br 158
(k 7 10 0xcd2a455b243b61a2ae12294c382b044350521acd618a509d96e12ed12252987056090508d41586fd20a7e93b46ceb29a9562a71d6548eb30d4e30cb1324ed7e8a3aac5888f54c744ed1b5388f5485355bb612c508b424c34789abf5055385297c459faa7a183adaa3ad4b0d10930c7555976244c9a5c144d5054897664bf4d6b9)
(k 7 13 0x14a828a530ddac110552b246a8c1768c12c43f562c3334b64ea9c08b94ef18ebf5015899230463ac4475630518e53bf58630cbb66a54474ed23a61ac4c97e92332464c743b54ecd8085591f1d11eed84b1416329759862ed9a27cfd13e519297599b011db0962866992bb0ed60992ab23aa94789aa5d72304a9324768b1325d66688eb1d86950cd80a12c51562ec9ac051d4bae6c265))))))
(br 52
(br 86
(br 130
(k 7 10 0x48c743ed176091748c4c0e6c748b0c999f652cbb18f4561863d4561898918ebf42956258559525722c2a8beced8982da9cacb1d8715076a468a10286d1582122c39693330ced8ac9c244c1478c12449755891282a6a8ac12ed021364792e5d081969cd8f09)
(br 134
(k 7 11 0xc331d270ed89a5c1da7b6393e20c2248fa29aa5b53cec2e44bb35e6424a576c6c618a38b84792a792754e639092468bc4d2eab09d2b88a8e6811648a9f43c88151a0d4e29476c54529626d192274fd58a552e22b2332460880d14f2ed63a6c355024ed375284eac63a27ea71631511e23d4ecd266a0a5e46eb)
(br 126
(k 6 10 0x324465624e5932328a1f661c651752ca429d8a14b1912ec95889f286515f69d92c4a9bd23326031d14b46e1258521898464e6a79d857276a725cc74d894a9c203453cb1d86ed)
(k 7 10 0x4b422f1390bb49ca5b1d1394ddd6334a751de624263b0dda8ec544a4cd22f216a862881a2a44a28911aa7990b0dda8e8c948c66ca43ed231d968619d7230f31d8ac042962a12e5dac51514631cf248b1458a963a10279282c118248b143ca825058a8ab1ddb09))))
(br 92
(k 7 10 0x13a264ae63a2c828f18e84ec15e680a5c4552e2ae0218278a948f2ac78a4e97123458c749d1e9d82cac28f1d23aa58a8809e5aa2743c63aa511d4b98e957e823dfaa50b240a3445a2e9d0fd4b98e95828274a578c744a9ab012823091653bcc3c54a4eb261a9b)
(br 98
(k 7 11 0x12924f0519a8d91e63bb479a564ed2720c7d9274599493cad3e22efd26e22ceb47c2586a50c11b4fd1fa914f882a24788f1829f484c7478bf546b10895193a112fd1fa29613572b880bad0963aac789922528ebae028284696e12a7)
(br 88
(k 7 13 0x9112e4a48a9830d11db191d64bc51648a94409172b8919e68b1927b4b88a91d788c9869fa368435928b4e95c22b0d3c516a723a205fa324f386a5d4a25c4bbc41b63a9120a9d6aa6c6aa3a1d6325370d137054e880c742469b8ec141251625c9d4d91d45dd70d7891d1367598e610b0c75e2639b44da762a2acc71297588b2949b8ebc44493705136176a59d9d62458612eab274c78ec65fa95)
(br 96
(k 7 10 0x12951b3449d3b05212899016692b61bb428e0a31dda324ed11731e6293c153a9b10d1413268a829d51203acb5da3c50d64a259a2266687ec9536c90f34dc153aa72469d88abee8e4159243486ca47dbb505329655147da471515d93c16561e29f3cc49c45cee1a82b254e24e275925707922d3e4144ec35924151579a9c5d90d648a2c150d79a5d36a5)
(k 6 8 0x96a2a52b0c4f92b3cc914784a8fb48c64809f6895388ea549d0f18e89719df6a55db3409126e4f054e878c154a1e30509b8691326e0a9d20a14e8b7ea9556c9))))))
(br 38
(br 86
(br 132
(k 6 10 0xa528a58854a3480a64b12468e52c742e4a560962488b0a451740c144b91e415124690252879204a96190551522ed)
(br 128
(k 6 10 0x135514f6ed1f676c748b92e2640df1d39a76fb47ae425c8f7dbac2ba2e2447b28c398f675a3d8e0e69f121516765d9d68f93b0c1e51e30d02146c36a992cd)
(k 7 11 0x25dda3b4cd8bc84246722465b1d1863559a354589231d75c644d572234811d58675a3a4d51d66c549a9da2ecb18e8971327da3c25c739aa2aa75c8a70e6c71324692240c5d862049ab259a48c4c8913350222f3958cd49ab2425d631d75bf412b4560893b054a0a740bf49d12a0b68f29d02c15c88117d2d14576c9d2305)))
(br 92
(k 7 12 0xa50fd8baac9491d8491d4a4b8cd6021ec58924cd07b23602798a58ea2ec297045c754a2742a51e3ad2ed508b849e625d7664a961a4d4c97e8a725c4e94a8b13abb1fa78922ab82cf48b8ce63848c5d5621282c9cc7478359560eb37a34c6491174753520523629095296548e0a8b3352f2b)
(br 98
(k 7 10 0x1867e9f7294243b5355195654c0412efb528c31870519b014a8ab2a4a5478cd30d0511a4ed33095384eceb848977da9478ac430e0a264ed30e022a6128f32d84162eb4b93e49c93a94c3828b115251baccd24ec380823e3a23ddaa92c411654bb51d47a96132b)
(br 83
(k 7 12 0x6abac4a9626ab0c415823050564a9460992cd19a6a8c18a8cd7e8cd3b6122c4a5182c38286abac6ab0c64864c350560a944c98264b34a73d048987050a0c4d09213053abb58214b0d1e3051d6fd588355f6c36687ea0a91294cd64a24415222c4d5758849e2b110949e0a86b054a254a5152d5618c91aa254515f6918eb0d9b19)
(br 74
(k 7 11 0x152c31164895211d4626433a9576cd12212ef15289f668a5244eb55b242065230e0a64830d17186a0a2e53b08c98cc34788c3282a6a2e4f0552b046a8912c295a4ef18285d95224e9778a94c30c19c9398c8465171d45de2eb868911164b848cd51247632eb30dfab1)
(k 6 9 0x132cd12227d9a55b2494925335928289113ecd10540656c3186ab76b0411b09335da6aaa4335863b43294195c24459d664c343ec8b33c1582a5))))))
(br 83
(br 86
(k 7 13 0xc90fab11228083ea76c1868730c23c8e73b11a1f563397e8909fa9966cd423a99324b17e88d3accd16276a460212246c742448d9dbb612c50c13c96220c7d1e5320c337aa44066a769e51b150c25892d4888911aa92c61a3349180b544c8fb26aeb25f3b41886b0ceb4246ab351222a79202a9469d43e8f2488ea26c23cba468eb09548469629b8aa4f05)
(k 7 12 0x589aa46bac2a51ac313246b3466986234b1325fa0a98eb1462bb6123ee0a11a23562eb1d69db0c3a91a4c992cd29cf43253a6a83553248b0d9b1909f4243ab0dda5887ea0a91648eb10548ac4c36a8c91e27521a435016ab0d9a8924a8a93b9a915919153c60a455055c935648c1768928ea82b253a3044c92f46ae4c96689d2a49141454c34909e26691b48c05aa9b))
(br 86
(br 99
(k 6 9 0x9d186206124253273046bb61261a8c7d840c14958c59d8e6ed8491d48dd61f7354547dc15728f0791f4ea0c28f4c876c8486a0a8ab051a22b011dafd24f0515382c25029b)
(k 7 10 0x2051e4f88f2bcdc19a8147882840aa5db09335464f99c4e9224ad4621a8a9aaeb2aec31aa4ed02cd4f81bcbca313535672548d566d5d37171da19b4109f9db0c48bb60209f47b14ed8484893f2b0999ed1ebb02ba3ca3a982b9749f79a6e0b27))
(br 92
(k 5 9 0x31c2360a6a89932495c153a8f0c5354aeab04363a79b344cd3b052824c986d5939052758e9b)
(k 7 12 0x4153a55b244e8549570976b04769aa234815184ca7d76cd0cd0d561aa4325054e8916aac64e086a05aaa915251b044bca327278d5dfa3c5051394ede2fd2a67ec553a3c5aab18b84e91ac1075475aaa963a6c49d3e08da26269f04fbb61282a3d523b513117898b12a6ed93a4446952cd30d462128095c618fb1710175b1d56c5))))))))
(br 66
(br 157
(br 134
(br 82
(k 7 11 0x1d6a9304abd443cd1dab9d709162fd1093f545408eb609e42b4b17e8c1116b184a3451509409514a5821534508399d4422e2f0958d5499933ae8bba88a74de8a2675d1768bd45457b8c122f5d515d646c8dc74476ae9985320dd7178482c62ead2edfb41127135ab860cd6a3174f8999572672745ec2b32ca4cd578ba6c4dafe3af1)
(br 118
(k 6 7 0x139063ce6831d14130e725068a0d301504a0a0612ad1863dd270f2a0d153611e45d566523426ca78dd0612c1)
(br 88
(k 7 10 0x45d2930c9c8ca789f43b91a78ae4aa9557c8aa9a480ae65207bce4a7bc52b1dbe9bc4a4aace4d2a284691b1d717a0ce5725061278a04328fd1570946845e72b9426aa10e3e9729578cd4a89555068a1175586f16d4ead1d69f7e853d2b1d27de323)
(k 7 11 0x7c93340acc7c9029d0eb33652468cd1d64d99b6b19b357cb045044e89b274d2f18e8999bd4120260cd5f24051a11b7114f0115630d334d94f29202f91ee8b8f24ad0502b92463a8918b99ac0491a6ac1468b922f091014e5721ecc345d9a45e133509ca5b333f57230c7bccd9b2940ab4205662ac80a9c40a029b5c896d049ca0552d5))))
(br 132
(br 118
(k 7 10 0x2364c541388bf40a944d91e15c7328abf23d4a23d56101368b71b44d4ec123623c2c8da598592dc6d4e2267323d5244c7d30d56c50a2b0446a46e23482a66f1b26e2a51f27a088f11e5b2cc29d1749e7a1ce6aa2dcd02ad)
(k 7 11 0x13d27afd1fa335e627cad3f5022b4fd52d048d845a9d72788eb558813c4295e27f13e52b059a102ad08d80ae48d85c9dd3d55a6eb17e8a70c152b34ad79cd4122a96295a2b4fd5882e48f62a442a58a1a55a5cc04f10ab5686d7eac68e31427ca72ad8a56c0426d72f11728d95627d5a5d846ae51b7eac66a172ad8fe559c4911665f8559164d9d572f108b5c8bf78ac54b1d))
(br 137
(k 7 11 0xd559bb4768ed5391d63be42e59a1455d9335454556ca52d76855b14cd9281eec32d4e4506ba96a8a26cad9c85c94afb1bced0fb3b52230b26c28f8ebdc295765988ec6cc723663912b32ad8a11740cd4315231d1228ebb55a205512631d26af95c84da2eb30cd40ab445d36b913626d7256b1c928ed7b98e1de2eab6491b1669d10e5994e3bae42b8fe3dcde2b4649f4b93baac2588729cb641b1d62fd)
(br 139
(br 126
(k 7 12 0xf691296364e502295e2b309b334a559b246689d5391d0533bb247ca3ac355b142451a7694a4d54140840a6ca564ab4559354f5d60ad3baacf1618832cc8b52ac47c89eaac9b648912c501156599bcaabc63a244813c42354e13d362347b3c46f15d57011161dc6f55ac66ab9)
(k 7 9 0xf705cc74a3b54ed26cb46694a4d4d5968a92e5392963af11da3b5823b672475e21729b27c6aa3678acc8da9d9b0109d2add69ea3a0b32e68f2d6a83568e46cb937a9c3263a4c55596acd9a18aa72ac66acddaf9))
(br 141
(k 7 11 0x1f4a70a79499215653bae4a3263ac513253b544f864c9566474c9568475d72353b340b660a9cad2cd220c52d966a76695715b2729d36ed0993b5662b4a50a69f19a2657252acc3b55a588559bc995c9deae334a5324b114f2b63a7d1565d96699176ed9b8949f28e8389231d76b145688d80852cc5018eae45986d3e5352dac54e2ccb92c4a09daad1724db258efd)
(k 6 10 0x51415ac9a2bdc66bc42e4a7668759eeab27ea72a58a1bc9abed233255b2d15a2b4b94fe46fd2c256a8a668a1a9c48cd45499a569bc6695ac9ae86295ac9a0864b364a2a5db27))))))
(br 150
(br 100
(br 86
(k 6 10 0x9189b8ec04c11137e91b476034120a8e90589ccc25c9f1fa9b17212f7ed462675aacc23ac4dae4cd4098317)
(k 7 11 0x46c76c4c89a748d9333f62683a6c7c905789011168bc140ee6122e663c4818bbf536b90ed3345cbf6361fb1b8b8912e60a8989983889972fd1fa1db2382a26c71fa3fc5c475fa45d9b074dacc29f073f50520a7ec5d72202c53f47694f83a447e9177ca6e3a1258dbf445a4b0513d828532529ea6dfb1775892a2f05097d462ea0bf47b9fa48bb626ab))
(br 118
(k 7 10 0x474c344c5f90944c9d5d9012028111d8d8babee2e3de269159b346691d7e8cd12214663a1d531d8091d4ae261cc145528f226ab84b14335f24c453b0e2a14e4a5372712953b360249cc382855893aed3653c162615347aa489a9c89aae12c1)
(br 145
(br 106
(k 5 8 0x2ac9b61c4c30ca7488b92a68233454956c378c1c31cc3548815cc150d)
(br 130
(k 7 9 0x1569108153a2e9b0ab488a740bac2346948b0c29e2622f2724b134d8ad08fa98674f8d2a7758288824895134ab586c12568e8ea80880a365213af114f80c34275e231e02953489b45c59a9c8ba5680a2d02b9)
(k 7 12 0x2b475a26c521ab933480a26669fa9918a668ad609414057222675986c518648ab42b5fa50602b9075ab61acd40901314cd4ccd486913202eb10748b0d8a11340a6c40b0d5a2446191aad1d61a48da7c05722ccc343475a9f0166ca4506262b4b97e8348cd4ca442a58b41838a7282a9282254d2b908b62a66031d)))
(br 154
(br 96
(k 6 8 0xc32048d19a9f089a460a628f966a9c244755c98aab0b94251a1333ad9b0d4250222e9122eeb0eab9227090c22e48f3ab0e0aad)
(k 7 12 0x9111578c747890748884a0ef120e915f9760a278b548ba0e8114e8b9f69159b341076a91aa72cd222271d424910ab8ea13014c859a44cd40b1422e44e528d489133acc30c38ba0a80a4509212cd40ab44c94f49df21568f15a82a1a9b2648eb5682414569770d4247d856c5dfa45c75c560b6140845d02fd4147cd452223b2b0c65144ca56a652cf727808808a72ad0120249166828d20e7ea65e2b9))
(br 163
(br 142
(k 6 10 0x1d5311570120e989e2d5107989e2cd0ad29c7562859bed074059a9128230de23c4515049218a568ad4dd04f115b013a9f2a91aa3a8f99884793655cae021fa66bed2b2ade2b9)
(k 7 9 0x1732782c24798ad212a924e84b04a487540ae60a30c3ed82b93ae5230449d8280ae5f31520a2ccab5c87dd8d9a4a4fd4d92509d355472b938cd18cfd4a4f90f126a52d5618a733455b14ad07b4d956b90a72e4ab8281cd9aa77cb05d717))
(br 64
(br 190
(k 6 11 0xc53f4f310d978c3334b91666344e2ed521a8a859b34b98bbe444d4e44df62b612304ad2e62f0518630e2624ea59f6b929645df6c333462972eb29ea5c4e72335e729)
(k 7 9 0xf12564355b4121a8a8cd1730da08c11fb418bbe4898a0c4d09608b296548c4c89a4e8bbac45d27a0aa70956895a275f22e1d6274124f535cc144891362834923135682f917391fabb2669b86f45cbead0f98dc057215b012670d44c28e7256c5d9b29))
(k 6 9 0x24f0915a2e52b245ab1719a5c92233582f9069568915c8a9cac4393b27172489d71760c14334b9186939d6c1226919c8cd79ca4334134ad31682a92880d29595ae4a978844d1756ca489b15231d)))))))
(br 164
(br 118
(br 132
(k 6 9 0x102a52569390d4dcc22ac61a3c2da6c959bc8b95393a8d02ad0e62a51e45c95c4d56c515393a2e23cab958ab1568f334938ab8ba2ee6c1)
(k 7 11 0x14ec145c949aa66a3b01152102bb56835a9cad2469b1864d94abb60c342759a3061a324a93342ad1e1572b28a9f2ed364355ac189bdc102cd8b855b24a0902ad89bf42628d1956626ca55f8a96189394a49c7bcdd8681568a51238993348d865b137619fcc7034ab58622c7f52a358315))
(br 100
(k 7 13 0xeb8ba26c516609ac4d174dae48bacdf22ce4a22ead80b343ecad9c859bed074059b1d226919179c89d09b45d56eb22eb978c140b32b433ae6534f17256bae3622c9aa6c9a8309029b5683fa6c9f59b3413e2295c4f14d360a6ab122409e29b5c84f9368156bae2e0b92ae732f1022e4c2136b92ad233516624557258982b4ab30d044d97245d66495569109b5995656c063afd)
(br 82
(br 130
(k 6 8 0x81244424eb3f4e2424eb3f5024ade2b91024e8495c897a5699ae6124a50d116b91069d7588b4ac9193a86bade2b1)
(br 126
(k 5 7 0x2fcb9081a0ab445cb9a397646d5b290e22b5231d)
(br 134
(k 7 11 0x4a5171872344c359364a5772702b537338b858cbde7090a7a4ead918bf26cad8b94f425e608d84ac63a304388f260b341d62f09a0c6c29c9b12791afd3e3051516260c5d5a212b18ebac3ac8d9d64dc8d3ef1)
(k 7 9 0x22f25059b36371d095bae2e2c4f19a875a748d948758feb18ec5418691669453349128a2459b1b8e898c5c78cd42ed3a468c356ca458c762b07056cd62a3042b636304f19ac5d9a156336367124429c921248b5cac63b09))))
(br 145
(k 7 12 0x125a2a731d05c9d6b14e8c36a828d62c356a3b1514512258b548d986cd8ec1c3ad8a137276aa3a3551d66c048e88d2c430e2aab24ea2a3a9b13f28aa358bad5a1d45c91b3ad5a81668a9335ab0d1622c63a15ab1618ad47455879d3d1d45ac57230c2452ba793ab978823d8ea927a5fac49ca7e4eae44e62e9fab5d705)
(br 154
(br 86
(k 7 11 0xeb08ebf509a0863a6ceb80972609d48e98613701849825c93923a89bf50948a3482889ce63a4143ebac18d46c320a46ae62a2ac55b0c970ae318969111b489bc7591746c9bbacca1f556a384ac430e2a1274de2a86b0e8a186fd4889391775c344d98623e6f1518699a2efd5c8519371722efd6691322a80bcc5594e1662dd04c34d8de334c351c5e1281)
(br 102
(k 6 11 0xd56197e5da64086d04ea9b264c2b911b4c9aa173131665f972fd46a44848bf5d9092128d1fa795c8fd44d0d4244fc5d668110246840c35094f88dbe54ec105997317469aa09f8bacd02f1)
(k 7 9 0x1231784886c5de212948a34988ab2352299117489055da05fab923a21a29e3a8723a912267d58858c5572d513258889a448aae424495922b98bc251a13258c267a4e429f1358c5428a021449948855a366358c263ac5)))
(br 64
(k 7 10 0x56c550d21a7ed0418675973178a8a922e79ae4cd86b544f59a2762a2368ba26c52e5fa334a09e6b986be42745c986ad8a85688d5cc561a176b97e94517656a2efd24e99c359b29226758eb589172448bbac97a562ccab8bc255a22ead434136ad8bc243cd1a56c544cd2f8992f8bbf57305)
(br 55
(br 163
(k 7 9 0x424455631724a669fa1728d8aca417315628b97e91766be43e4c311ab91f2eb8ab542b62675875ccc75c5c9fa721235d999fb135cc147d9d683892cfc315223ad6339898274fe55c54559575cc265622af942466c064f1d)
(k 7 11 0x10912786be4568c52e5f26ac5c8b8f11d69d2b6570518a82a1a7e91b45cf366ca4314ad2a4a22e43adaaa9388d533494ab431952c5488839ef4523689ce42e4ab95c25631d21245475c6d137c8b944ceb1d6182a72cd9a5cbe466a261733975b562e4cd2544c3ad6256875ccd731708bc255a2671713a56c55732b828829ab451e695d3c86b0c8b879a02872034f8db34434f756c4c8b92280bae536b))
(br 37
(k 6 9 0x3f4cd2c4569fa66ca47e8b966be42c4755690918eeb14e4fbec7e851cae12ab62865132b966c741d684aac2c626c75689b5cc142e60a4f444d625c9f62a20a2c5f7394545cb363ad5)
(k 7 9 0x3f466c94568fd5c87ea659b290fd5c8fd4558a66be41627d11ab98ab54759093ad5a0fb1315aeb58898c5495c24f15cc14334fd0c54797309a08c53f5152727eb36621d6c51d6ad3360221cc318675ce427c9d7cc545cc25631d)))))))))
(br 142
(br 100
(k 7 9 0xad2ac75ac60a83ce446d665ca0e46d272e44dacc37ab602cd10759956172599b6c215a55986822b4910fb22e8bb0ae4eb5889f1f675ab4496369aa6e02fd025a5c80a6d72236fd09b8bbed663f556f1)
(br 118
(k 5 8 0x1310c52869bab5fa256c584a44848bb2cd9b011093f55a1671b669014255341)
(br 82
(k 7 11 0x10d424fd2a47ecc47e875424cd3f6827108dc1d9a2b5fa84a44116a0c1d05a289d2e425cc65993f1b7e846a830d15c45ae612b12122567dae4bf1629f11b3ed62b39a8a726c3aa52bf2cc424eab90fb4dd7e538fb59ac4da17e4dc1458c25520758d9564dae475ac61af1)
(br 154
(k 7 11 0x759f6354f12457e5d818e367da4566cd07330d4e5990955880c253229c8d9f6b348b147e9093f4ea136759d6023f53948ab49ca1a9887ea64f94884c91b093f60213626e127db344cbf5e2b9045dd70d41cfb9c8d5788c31725588d5698e122ac3ede255a4422cbea7ae42db0c5389f5f8c72ad3756badfab1)
(br 163
(k 7 11 0x6ad04f110995ac46295a504695c8f11454154875986a91d6286fd1fd869558924939863ec1a48d53956eb62c941aab12e4ad368f10b182a0f390c53997255c2552751fa2c4eb629453f572f90f14c9765989b5c9410eb53a343acfb53a644d9d67ea129f1d66fa98eb3187323cd53c5864a4d53c44dae496cd)
(k 6 8 0x19a99186a92e44258a669275c9c494909938ad8d90995a44146bf2cd9a4ad72f1094bf6868d8f127b0995894a564eb1))))))
(br 139
(br 132
(k 6 11 0x9cbf46689eaac817e8812961b41236589015c83ad1af146c4ad8675aad8a1674b4ac28c9f95bc51b668ad10252a6c56c6c60962eb86cd45593d608ab56899cf57305136868c526aad8d92b4c556ed)
(br 117
(k 7 10 0xc93c53918a274ab92be427c5ccf498ccd824c5e23049eac42c51a9eae4558c95cab6730518226ac14f9415689aa5240ae4b5a6ab19cc34272b0ae66a2729aac61a29cc9252a0956c5928c52e45c8c555b2415a6494d2e5393e55ac67afd)
(k 7 12 0x20af115a78bf4435e220264ca4a5858d45f7357eae44d61a3c64a4e52517278cd5fa2029b21a3ee6af11013249aae44d4c94dbc6964d5f6fd141928648cc519666394c6e9ecd12baa9f6324d53b45060229cb37db363635426d3b051f69ab35e33118a6a8c93559a3346ada5da18a6acf5257c92b1acc31e2a50c13c89d3c54a9b11627a5705f15e67393c536b98281d67256a6c9e8ad9ac6e1b27)))
(br 141
(k 7 12 0x109434528bb12a4097659c059a15ac11e62a602c584bb40b366bb6624347ebac76a1acda0be45d94a76829c53b15e6ed8488129484bb61b2f0a7669273ac496a278945a0b361a1764fcc4eb7e8c5304ad15a3059a62bce133502cd92f1668d5092a6d82ed14e4099212abb29cb376b360220264ae456865103415d8b32045d966ed80880d1592cd0b92c60224aab64badfb29)
(k 7 13 0x978ab294b1314cd9585c98b3527a588999e33d5c89ecad5b05056c16569bbb64f091d60f399b34eb9482053375ce45dbe4ed139829f226cbb76cbc75822ca79ca04569766f5c99a3054a76ca466972528ad4d8cd2e4a52c576202b91e2b126ec175cd64f0d)))))))
(br 150
(br 52
(br 86
(br 100
(k 6 9 0x17223c9f7583a9fd361d5054bbf482845dd705a893345e429d099c4ceb82b0425cea20f214052acd)
(br 64
(k 7 11 0x4891524626184c15c8c5455860b32ee0e89ccca5c5c868914860ea5a7645576c366ca43ed0db089d17261984839868bb3642d50bb3093a8490926d8222e9b2828b8c77dc4c7da2eeb22b0924941177331222ac9b60c5c8ac24bf05)
(br 145
(k 6 10 0x2031d12305094a3ac580831d869182d24415413084cbacb90da51b0ccd808c348a54504c28084d9d70560c3425545336823365250480a5ccd8e90d13a4887f66c1dab21)
(k 7 12 0xc54a408ac548c743dd228bb54435821867da131345d230525219a61c1d0d6aa0a474434c305a08c52544a86f62c74d5061c4d174aa9305489835911594836c55aa8291d41509a088499b1d8087d8c51cd27336031d3548bc152241582505292764ece65d90966c745c9861ecc366b564347))))
(br 92
(k 7 11 0xa7354cd041d16c5539f412382bc4c14d8909b480b34a39053164631592f1538918baf10eac155a343358a185216aa64404bb7e92345d2122e45b25e20decd23a82bc448e0282d84789943d9565d8809bc8ea032345c1d660612ee0af111d80976fd4da54266c18292122a82bc63a3c4f94143c63a23cc182c8cea2431d22af9415764c4434ea4aa2f2121a22c9b8b845d3ca4ccc4d9171782bc5929d)
(br 96
(k 7 12 0x1123ea8c8991384889488faa7226449071f2bf10976a25462454ecd20a425da1234798f0511b31ebaed48863903053b54e41556c509b8b9f2919293e59a8a8754944dc55da10e63a6e0a0ed849d66d629251d505315568d21a8a98a22efd4359221b4521b250a766c55f21371714e4dc545d89b3ed4f13768838959bd8a539763cc79a8cbb4dc9c478bb4d855b254f1324e8b95653bae0a9d)
(br 98
(k 7 12 0x4a5e28927436a8e37a46911134e8613349d4c89d409231f633c5c9183d76c6c45e524ed1b1bd238e8a319e0abf19240a9623a93c8d16325238dc1d22a71e21da99848ed13e80a059a1170740441e471d08b91917409f70520ec920a8488da531342512ed48acc204c93091d2470110545d3ac9758fd3c48161837a6612ab)
(br 100
(k 6 9 0x829da9520a1db1322705478fd41c89c15369d12543454627054d845dd6f123a83a452aab11a136f10ab44a0e2371376a452a20e911da1e34521a83c84e623d1644d0748a559ab3)
(k 7 11 0x22683a454e1570791b0c41d2251afc78acc48851a449faaa51a6d7e59a744052a3ecf941d2226441daa9120e6a879c1d3a40432c1d22a35f8f93b43b51e9928e409da952528e883c85f2245212fc9576a757620451d233b6423b54644c41c34fb2ec76c045da2f0740a544a901247073ee3a22ca73ec4ac5df20f7899947c88da55f71976a4566cd))))))
(br 59
(br 86
(br 72
(k 6 11 0x19a3358681234426a62ecf622e62ced8630cfb66919232cd4c84258ac146cd48c99a46c74a88f64691721226e2e5f40c14898a7256c3838fb45e0ad5)
(br 96
(k 7 11 0x3148991e4d972224754561241d176690d3ad1320e4562eb904b9262f0946cd40ca9b25461a357241d9b290fa45dd621af321b1766b2475839a548961840c5c61cad1384861a54812344e8c348d13479d57305)
(br 64
(k 6 10 0xa92744ed414d9aa26d865d82dc1552b9282176619a91382c248a93535642435153f81e67f4dccc83a26c394890a6e2ecd)
(k 7 12 0x3348e8b982aa4415136487ea64c921ad55c84aca43ecfed53259a1055c9d466a644a97266b5444dfa86b26826104da5552468c30c2b96a89b152c326b0907ea0e6ac8d3530ae41fe6acd4c91d11d7ebacb904aa6e0ecd64c841413fa6c8f3a91a415120c326d2a46c744765691c155209ac5646b926b090fe4a8c21369554c75322e4eb3359301))))
(br 92
(br 78
(k 6 8 0x4a441ceb1d11a22e1ee9ef129e8bb04eb0525630491ac860c5517a3be48ea4625626868c58b8f11ee0ac9)
(br 106
(k 5 9 0x1b48e8ea53b344748d9888e9bc8bd1c86c8e829094540aa489a0e30ca745e0a91)
(k 7 11 0xab1566507526d82404549827555c144688d2a845be43e51740a6cca11d3e4fe9b1825163a7ca9ceacd081235450ea40b054e324479d481192918758ea64405828d55b14075a0c063a7c841d872b22cbb829054347ec5c8b9ec4362e3f5014cc6c4ae025d88d9c9292eeda0ea30d8e0a64c1d361928e83a9860af123a7c84982aa4809135dbf55695)))
(br 84
(br 118
(k 6 9 0x8780b14808c18aa0ac3060c5df228f1524248c5c48c75f618b1b80b3418aab8b8ab31c63b1462a3e57091aa6097713)
(k 7 12 0x13a9b8983ab1c8d61a1305282505e6194c38e8244eb191f7452324a907a2b0c3ed1726c8f3292a4dd4546ceac17cb34156c38ba4631c61aac4a8c355a663a1d4ab42455b0e0ac51224743aa26912262664629c998ea6d8e41ca59f640c5c2ae0f2312b83a2e1164d9570791d54416564150d91cfcac8ab91c4d86d5))
(br 85
(k 6 8 0x30c769324251d1330175891a648161b146288bbad2a20e44cf69b0538bbad3ac9113424fa62876a6c8290162bacc320a44ddb09468eb10564a6d3ac1)
(k 7 12 0x95082b0d2ac11134888132440bb52acd1051371d20a8e8f776c4d924a51d1f651cc920666f90818a848bde26ed66a742458622e8da648ba44474f94a4ed20ed548b0d9a648275d6810c94768a2771b76891c14a5c1daa910cd4a8cd76a658a2267d3348da2646cea668ed2058a91061b1e0a0ba737c862a0a9140883b3592951133ae0a33513768cd44d923ad3e46ceb7ca7582a7)))))
(br 86
(br 64
(k 7 14 0xf713b1749d3b0da4553aeb152c3282305d60a33a98a82d062611560cd5867d0bb25232b0e6a49cc34d58a227333ecb0c5e0a6aa44245562827dc14d5479291d494c548ab540df07999f7054dae4a094122ac1176f39a9132b695c9d1782c2462a2a22e9b64884b049bc84277134bcbb1fd365190944d3e753166a20ec11868b994c504db0ef6136c199c565222e61c849da8226d868bc35aacd)
(br 100
(k 5 9 0x172610a7a79133ae828b9cc6d0a74755d90a7426a753e90575b041f66a26ceacd)
(br 76
(k 7 10 0xc523ad51aa314d5a08c535523590fb3ae2a20f1d42682314d54888ec1c62c2642122368c754c76034705489b66c860e485fa1b4a980c8c8092111dadc04da2526ab0cb92ecc21fd4115720f5b58ce63ed073fc859a14e6297e5d901464da0ae7359cec228f66ab352335)
(k 7 9 0x2244cd173da444055220c89608a9489744d9522247588961972c1829d4548c3037d061acd448fb44c899868b9f67b186ab48b54203354161248572355050758e9ab210b982c05522aca70de5905f1179d9fe6ab31aaa9488c511561973290c354c146184ee2f094f90924689a2ac363cd5828d))))
(br 98
(br 84
(k 7 11 0x21283bcc83c8c123233ce0ed51220ca7b0ca731566f1019d9f53244d0710f210839beb69105c98e87a38ab91c04eb1d0de226872e58211e93a266f11f23ad8755585593f1340c146685050e40b3422c9121cea264fb1d80a0a4162611243b1c89aac4ee4e89a3e12ed)
(br 85
(k 6 9 0x8b24640884a027d2e5828d2128a845ae48ea6a76c24c2991393c4c97598641489bb6128903eb25d69d)
(k 7 10 0x91a76adae5324e88ba127d88ba271b76a7c84a468e87376a6522b319a618cd425da30ccd4c8d526a91d6c8dbb52222e8d3b4469db131354690976b3582a3041d0ec94e878d6cc94688e9079a9d448e0e8d20a2475b83b5483b24424fb46e7aed4893b1fa8492383d6c0b33b3ec1ccb31b48bb532a7)))
(br 106
(k 7 12 0x1072fc0de91136815f841cfb66a05669d0754d84890736a9d861e29b30c910fb53b357e3c5669923a21c8123a754d87527a83a34912240de5d448ca3690243507107489035520a869f73f10248c4cea9b6191d10222c40d55133ab3566a919a0eacd409150754db3532256871167526290a3441d368154844d291ac1c559274d87553c1522b9)
(br 102
(br 92
(k 6 8 0x8126426d023051b1511a08acccfb7ca6d026511d5488b27566405070a683c748da0ef9538592a48da0ef920e99913a0c8d3675)
(br 89
(k 6 8 0x405070ed40a744051a4050211b1d101206aa89bb4eaa908a2347c9da813287dc74ed1f68b9da9b1f683cd4ea91)
(k 7 10 0x1f28110245df2912b695a36990fa275da0fa451f2654090744c4d60e8ba6d1a3ab0423d321d51227c37925226ed4fa3c3a91540a6d3abb1078687d0ca810faed608ed478f31013ac741d68a1367509b40996aaf913a45502ed5faa43b4809d55211b7c9d522274f14c83aa4486aa5861f43ebb43eb2446dda1231b7c9d582a7)))
(br 78
(k 6 9 0x103051232060a45c4fa9ddb1320aeb1254162e4760e63893c143b5029b5d848c4c0593acbe26c153b24133151d63a4342ed83157c89117478923609d60a1e30d0ea3dc1592b9)
(k 7 10 0x244788f13288b29c48de2ab14e91226959134aeb223caba383798f5b2ae46a982ae4789361229b55972186a90c3839538b98e13e73205569b11e55936b982b04235361f2828eaab488c342444a44848c72ad368d22a5591744d1b4554e12b8ac2513549f582ed))))))))
(br 157
(br 52
(br 126
(br 82
(k 7 9 0xad53c6c304c3a391b485195691b46576ed0c34f8c92b55633464a32735388d8e6a73dd3723116122a0b14e6669e24dc673dd771d078b1439ab53e19a8b2828c992735391d32439ab5562e51b1256493c64982733c53717)
(br 98
(k 6 10 0x45d16204f14fac44584a9034111645d1db09e423a8b5cb24a645c3cc6ceea72464253e46c458794cc5e0251c4ac8e3a113251164ec7592ab2369185593b398ba522748f19a9f2463aad)
(k 7 12 0x48a9c26d3a49556c913a26d560cd275da64c94555da335927553b041d4bb8c9e264ac4274cab91412832143646137336484f936c92329cc8c84a32ed476aa3248cca41b56248c6f48c7448a92638bb40bb68aad1764a4ed2825dc755a3e52913a3085da6e02275e31d5c837c7445c8c8ed54475165dd041064598491a589d9c9771922e51d238ebc56295)))
(br 134
(br 102
(k 6 9 0x22e6f11737a2d2a4eacc4753a30d2a30592a708f2563a23c9f0ea4aa9d9225461a3daaad12a6194e1cd1e29c94bad0623c424e64b59853b0464acd16a5)
(k 7 12 0x796aae40c9539db450c747855575dad53cab464876d743254e76c9cf2a501e5db45162a556c2476852c857249c99a2e93d453958822c9b93ac423a99a54b926d633914e638b9a1c85929d049d36c94e8ed4a46488f24e9b76d155a0fe9b22c759294f95a79921649cc45eaa64c9d4ac11662cc64a6d7228a8b5889f1731d0ab4d972c94e8c114545d629f04d9fc298ce8b58c74939ee8bb254af1))
(br 132
(k 7 9 0x46c2cc9b36bc41622c52347a28912c54aad047a442ccf223d234712217e9139a963ac5062a64ad0e2909e2a58eb3460831d1a48a9d8a0c723a91aeb1430481478639e5361952345568599769111e4589139b143888f9094d5055540b348d91ba09379087baec89a3673a2b054aed)
(br 128
(k 7 10 0xaaae97648a543c8fb48d148eb14a2a3a2cc26cf2b917248986ad908b30918eac5e2d515a18635522ad908ad60bb455d278e8674491d4f893c744ac84224953988d244892dc6d4e0fb1bd1e1bc53b252a48c755acd)
(k 7 10 0x304ed1223ac914eb544654e1ab2159b341aaeb9c91d7883c54b1d334ed90921033a95aaf114e51521568f159b3632fb23a668c928aad768b3304c509d3b642d516623aed3246ac854ecd7c8ab1222767211791ab642d51215694515b215dbb42ed22324919ca431d1254f847c75255db35ef13)))))
(br 126
(br 88
(k 7 10 0x95117325365ca7427632911362ac559fc4db051a26c2ae2ec322eb94a88ba6d3a4f0c124b194d89b13723474289933556855c5d1b6288ea2caba369b116ab4a98430c9b91862b0e2e26c5591755d36958ebc489a365c82466b1d5691b11da3c4d2abb)
(br 86
(k 7 13 0x2346299a8148c999324f93346840b1d86186b90f64f8cd2445b48586810735c922202449cc4f60a362f350b9335022668dae51b29025602792451a4049a9849a9cca3a6acd4cc742aceb2e49b918cd3141f4cd4fcd62e09b3f99b018eb2455976184c12ec4c89aaad1a73848898f6bb489170e6a7c6d2122ea39ef131761e4ab985931d4d9231454092313084a34f24092948c8586ed)
(k 7 10 0x2442052abb076c4d3a1369d55b244a876c4d3a2347d13a9b55901324751929d1f2951da3a992cd53b043acc3334675be2e132488f48e9e63645c4a9331d22ec30734cc2556c50aa328c92654e2ac609393354e55cd51a2ecc94e8c929c9d1923363a9962815661c5e033511a8dca44cd76f9117559014dc752ab9)))
(br 132
(k 7 12 0x117075a7cb1155155828d8bcd448858d168e0f30113291176b19ac744c88d0ea998e80ff1dab8758b94eb9102ad9ab34152b114f358d88d2c48d9727895511a7955cd62e2a448963350a9a295647d1e3ac5044d1b3aa9d821d5522648111ac12442ae7980839a64c254cc34088f11b39a35821949c91523350f24498226d0220523455689ca3c47aa42648d8da9c1ce3695aad8aed)
(br 134
(br 102
(k 6 9 0xa92e4a28a92e4ea1726f4a84ab066af915246ceb4855a2429b5cb5450636998abce49f8ba0429d724855ac9)
(k 7 13 0xde9535536798e879324aaad0c94a9aab910214f57d37216487d1ee9b5888d2c490b25729d0156727d2e476d155a48c56976ed324eb2e53a32430d4e5d9545d9f440536409f2b94ab04465f28e95a48c99be4486471d1238eac52a31cf7123a8bac61973216a87b98263a6c7bb0ddaa908b2ecaba6d6248c4dc5d724745cb253af1))
(br 128
(k 7 15 0xb12e5e28db148d83cb0c27ae64230cb178b5430636ed18a315da3dc769d6a9a28d509153b14b904d4ed1bd864dd74f21cd22ad2eca29457698aa990825522b178c74a29e23b4fb909ee3549b9ab213c62e24a8ba7c496ae554c18ba6c94a3a515f26aa9c11ac553bb636cd)
(k 7 11 0x121242b914e32556eb0a9619215cb54ed13e4d899a6d722e4d546d4ecd0cd6a8649629d8e86aa9dd6788c5334ad908ed1e2d523a769aa5694ecd8cbec66861bb55a13653b043b4c754972d509b5c94ecd7c8b5a9e2eebf21244c11566091d0ab618915dc855a54bb42b6724e8b99084758f390b9a6a3a76c8552d515a5c92528aed5db35ef13))))))
(br 86
(br 102
(k 6 8 0x911d44258a1862a1866a99090c1c37c0522d512b8a94190a36242d50fe115833526a6aa6e2e1364fc54c51368b9866594a0494a3a27c970ea9aa6e2ec9)
(br 58
(k 7 12 0x5899282a74a2aa4c110260bf4163058a90545dfa45ced908a92c63a9b1218e88bbde2a2a49d8684d9860ab909b555051b62a7e846c558210548d21a2a6d52c32028691543426c9764bf62e405418e89d14540aa60aeb22a8da5625c58d5460a34a59524352f418b9170c258c6c1bcc32b8e8a59371744caaa8226cc754855a3447b0d832b76840c5c27d0258cae0b09)
(br 168
(k 6 10 0x10d1862650d89ca430861c5dfa1e62a0fb151230958cd40c54d5d7177eb248aa1a123216190d75b542567d8a8791fa869a47d89895a42791326184bb4122eb8b869324b1246260d248bae4705)
(br 190
(k 6 10 0x908fd25691c85361fb1b2568dc5d231d22e919177e895c7642c3048c75ee1dad5908ed7ec4c3561a26afd4362e15251404918e92345e0aeb0b18e9da2643f62e812c66a1568ecad1b62858cae0b09)
(k 7 12 0xc308ab0e6a81212b12127e852d1b2ae2f092968dbf66a2e50912355b0c474f29b8aa343ad4e242b93ae2e45446c8586d50e61827d89855c8d86ed115919233263a1d64eaac75a7e2e1d6812469b2422971748e2a183357ea358645d1d09f408793049146cd61230c9592b46c2491a6dda5f)))))
(br 98
(br 132
(k 6 10 0x28eb111b53cd42c4a911aab95c14122b10b1a286f47aa42a6ae47aae5626454a45358dc742452e1ec8b549350ea4cbad1b5391b4f81e8f2993f44c9f49aa3557170c30ab23cfa31d0e61aa656ed)
(k 7 11 0x54c8c132eb54cac274a91862a4a3a75d6f191c142c63a998eb16247552c3334275f2475eeb9958f313e1f602c33ac153012c5171d91c54a79fa3e53566880ca53513af9758a92453548e3b1b1fa8d96320a7ed3c53dfaa71153c4fe909faab5c83b52ea927c2e51b3c496a76687da9ca908d78a427eaad8611d0f7054baa448a46152750d29120672a707d4b8fd4c8c94eaadd717))
(br 106
(k 7 10 0x242cd089b0d9a912369d080b0e2a1da9b4eaac43a2648dd65392b0ea4cc8ca3a471d3b5363b4651b44952148cea46a9d86a913a5492224626274a2aa44fd1336c54f14dac458883a66422acf241d054889ec1c2ae4679c543a8ab116757bc75052423ccab91c3552226459074c899234811ee91272758ba6c83a9d9ab9)
(br 102
(k 7 9 0x1131921bcc98e945267157c8f711efb44dda9d0755f9e612b0df1b3aafe3a22abf76aa41d44ccd6361e2916182748ac91e24d6367560a9c468992354e1e43389b305e68d8a82edf264a744683da2f29409929b3285390d4dc5c26e1af9147908f748909a0c74eab9)
(k 7 12 0x3e51d29cc92364d9563291d8aae489891619e27e8f12ae1226689a5709246f13f5730511325689a2f09608468eb130eb0954bb448d170bb4dc4dda1f28b9478ea462471d8691d1ee0a9b58849626fd136559770d24b1d22675c1592474c919291c34949f2195458e91d2ec136f78e9d475a565dbe68e47458a3a7591c543a9761334d9d7171223a977134acde1fb1345d920a6b13ac459d6f191c15729d))))))))))))
(br 99
(br 125
(br 86
(br 122
(br 144
(k 7 10 0x83cd42ef4b41d224554252d3941c50c550329075609223147e984154f2759a83aa743a89720c9d34a84ad841a3652915bc7425d122aaa0a04449061d4fea13083aa0c7b13b8fa7eeb4e89991f9da875d11e4daae0c341975434b14247cea973c85d4740bb4b25eee8e9a5231121e09b26e97299e488a1e912893b046a3e771f2569dc3cce20c2bc9b29c3c2047b2355e1e4734fcde86ed)
(br 154
(k 5 9 0x11944444d0b390750eb1350894c4d020f6812351d12989b55232d23afd22309)
(br 174
(k 6 9 0x23e5698c545048129a918c8c1276818abb43f4f21fb41308854ed823b50f04ea32699cadd2227c8aadd431d0b722a8f8f90f4eca798909103150feb99585c9ec48a066711)
(br 149
(k 7 12 0x2444b5158e8916a8752de0a1424fc559213e34c56226d2969c89d096579869dca51127e2598657bce2a81111348ea0c936c56e2445033711d444fe4451d36909b8882a228aa3c94a6d02b920a1832d8e84e53a8120a76a3a91102c18ca1e1e6813062a95)
(k 7 11 0x324ed02e87540cb60b1f13e4888fa1e81538829b47b8fd4b63e87a05061bc7b47d0f4ac64216662161e192c17e89130460a565a182950b2184c12452a6f9cc7428483a6e81948c12563a23e99a6e8176c548a84092319099d1c29e633b40c55da3f4508494ec9ba85031594896c4c1d582215031f828226539228142d144dd4240c56233f)))))
(br 87
(br 118
(br 144
(k 7 9 0x9d1019b9e44898a30d2a6111f45cf212335314c34b06292b3b181a2c3cf2731224ed3121f1d17561a452a11a9162ce4122553143989137a567612a629e63a10248912511e68aa91320f69923461a54c208141b253a2355315)
(k 7 10 0x9ca449baa498a3a491524292a80a2e4466f512324e6522ba47d531108142ca68a28aa9111549235d8ec3c4a91f9889ac7d1d45e022624943c256324e62f3b40bf49ba224dc953266243cb8861274f398ced0315))
(br 130
(k 7 9 0x151a9c6c4552b2b26a22a8dc19351724ad64c9a9c7c4d5fa8a824a04a9152919688394f4b12a53d4c53d5c2052a46d3e73171225ac8f9ec2a68af3b391b1525acf340cb444d02fd249352549ca444f8f646aa44fb26a33f)
(br 142
(k 7 11 0x1e4a1244244a1ac842a2b5d22b218889d24422a6141a556e69242889221cc5b90132aa68a202a94852a48425513136765baa66a43cb709a984fea18aa642a4454c295ac8909e4fd45490a128a9842ea72912866a0c2835ba34405fa099329e413e8a9d908fd429114043f91a4ec844dcfe2349f41a862ac9)
(br 138
(k 7 10 0x255212b2810a14c8a91851b3505d534d24f86146b242353f9a841ced92f305452a6111b214c84ec849098592484614093b13b3fcdc4693e34a0d432910a2e50227450a0c8507f4e90b653489fc04b910618469206ca9d26e515012e6ca993d853ceca16183f90242c041a54240a0d3f11)
(k 6 10 0x4b5014849690fa2ca448a128d01a6772d27687d1502515094fc442643ea066a2142051a4fcd5922348112a9a91a64895409cc0d2814ace413f016491728b0f40a1652fd)))))
(br 136
(br 97
(k 7 10 0x26e76c841cd3250a0a26e79225ab090d596a4241535484c24d48ba7f051094b54ed539a444c9121aa812027b4d8894faa44de8a96a14548da4dd0a14e2046941a7c539729b0da42a3e7623c3dc8fa6e9f36a0d4315)
(br 92
(k 5 7 0x1214b994549d4a2a14274912a65a84c141fd3a2154e0eb36add2e4791d10a7b2a2909a53715)
(br 117
(k 7 11 0x2668fa56a191f4ad1e752426a9334ad438aa840c239b551547ceca393f828911334fd1ea925a9d6ac4c4ad1d549474fc4fe0a919692b26a47c7e2b0123e0d2d5a8889214660798f8a99fd14693a88f0698aa0c6a9ce76a7)
(k 7 11 0x9f25ceaa8aa66b3714e4f875454d547cec58a0a29c9acddaa4dcf70b7258b7319213dd8c41cec3ce6e8788f242a79d9ce3a0979692d82ac496a422ddef1d11e20d6ed589a449d875242798e8d58486ac251d2ae43e873b5389143c95a3f1d808850ea408d32d0ea4fc147ba431d25a84862a047554b56269b))))
(br 80
(k 7 13 0x11309f2346994a6c4b96b41bac1e68323e6a09f9ba1436a0c42a0652c313648915619d6d51294062a2c48d27eba2344b936755481d68a0968344e2a6d12e4f91e89aa6b24542a6bb130d6139aea77373f8ee05d594ab3747bac20daa915b8479375d485922ae9da0c969520b731d845b8ac4c46a44419392151547b0c4252123e0251c456c31f202484ea1fe2b4f89a6e6b1d)
(br 143
(br 118
(k 5 7 0x1313d9314a91b539354c6029b1821ec775490190890939809e4857e853aa62ac3)
(br 130
(k 7 11 0x1069f25c8f2dc39c2489a124256e9111a3d873538399d51e26a8f25d6eb911e234752a6b264885409150eb2d11b35c185ca125d173353241d5722e61281a9895263012e4f69b09521582175221d4a727d524544faa66ac3)
(br 142
(k 7 11 0x29c8f1528acd4c90b93095248adc19d4e404c15047b4b8754788d1633b054cb602759a87ea2a9b6484b506915b9542a462a444aac65a356120c258a5458a15fa22a8484b91b357eac4a911ec13a8b12444f8e64dd4e1e2e4419393ba456f59)
(k 6 11 0xd5484899316acb42c48d136c95c88d6186375c5427d025b87d3ac216b2c31024692ab99a89f26d92fd01b66a0d6338e68d4a8812c50ab917d234814a8799a90ac37e9ab29))))
(br 150
(br 52
(k 7 14 0x7ed04204957e94d2b25bbacc38aac426d3a48b548a8916a848b5586f32428b895183155c885454d561ca44293a6088f488213555898280a826d16212c9d9bd2295085275624ed0f4893b60d768e21f5d0fd215622c52295ac90112a1fd3a22e7b20d2eb1089a0d2e915bc745889d609224ad3f45d13368618eba3ac49fa2eb3aa2914a90944c899250305)
(br 66
(k 6 9 0x27cc31825c8c18e9d48e972488a960a3494a0a8e91dae88e92c619bd2a22eeb30c9ba868d8a7130b930cea256771d9aac45062e18648973179a89130cb994889a6c912e60a81)
(k 7 10 0x409cc8ab0c2458729212244c38da27051210ea4cc05522747330d620959bd644d9869593baed1d82264b14ec80853964519c92e6f152b748c74315822e53a20535102c10755ca76720da2e53ab109b4ea04ae89b40b062a2c4908b19a95327d02fd09ac053227d6226c84a7d026d09f3a91a4ec9ba7d02c13982248161b545c98689c143051a26cb71833b47c75525b)))
(br 157
(br 66
(k 6 10 0x172898b92045cac62efd1693f62e2c6ba9a90f3f5da6485b22efd43cdf1d0c1469021f4a72cd6226ec376830a6d9315)
(k 7 11 0x1aa76c650944c3e9d61828f618c12044a94eed4dc544a91a22a89a3ca73e890a648d3982ecdc8f61860bb4c94d89cadc87bb4184519c9bd231d1297e861c85da1834522efd4244a8c53547ea562f3909d5884abf509308c56090f061a3c25235d10f0ed39cde8a1843da74914ac863a484909544c5023264261061a0d3e3253647b041edd623d72204c94da749490247529589b62a69))
(k 6 8 0xed26b05029e72eb828539865ccd5fb17162244de26afd24899da495d14fd20e9ba2f391fa588fd80cd4eb1d))))))))
(br 98
(br 87
(br 118
(k 6 8 0x4b5212328ea541ed064852a4fa24438f68e87d4753ea92764748d9c95227c9ca350a22e8d91790a2480a3690d3c8f91d8bce4f691)
(br 64
(br 121
(k 5 7 0xee41c551b04e97e2b0725a1224e95311a29eb0f)
(k 7 12 0x852a667272809ed0527a9693b1111b1ee3e1e291838912031f8292d1374f9744fa76222449f1fb0111a232917596b898a9216b3398b97c4e501969fa227397a82c672fd0959c9632d09196cd62e8892d272fd8292405d20285b5d165210a54d16230f083588f14566a13e95a731543e52174488834fcb41ee5a9d88cec46545404834d91a2a52111b154f93943d3af9))
(br 136
(k 5 7 0x8e93e8512d4fa241a43da7cb136a3a911521a45d3d91d8da0a9d)
(br 154
(k 5 7 0x2a49109f54be490909484c213f173cde248a3420d1d4a8899f51d4253e1ac379ed22b1)
(k 7 11 0xb112a4889146ca4589231d13af90b14a9230512d5356225a43dfa952442462e83a1e8d949174ae0a27290a35f224b1722a3d642788fd12af158ca4234b18a87aa3642f91e69ca57052edac1bd2225421d3ea92460a10e46d3ea97c8428849fa8920cba9f25aa68851be3a9129a969017e8838b9e641c531fa9ca6e5d8ea55621622c4c3154249691741e52f12451b59)))))
(br 92
(br 136
(k 6 11 0xf12444c84d9d481264ae2a49b3d84b9fd6213f369029b264d32d1359689721522245531d10a1a4a696952504654b53220cf3244f69d)
(br 122
(k 6 8 0x7c9221231d3a8f14690741490be5029b0858e915484fd20b2d4089a88540ce4909751aa714794a3a8291d485f29d)
(k 7 13 0x2344e9530513a54c744b8735387895960a3482a05371f1024754e414acc75361627989d236527cc54a3c767626c992544a9324e9bc4e94e305374718281969a42065a4952dac81662ca35e240cb682455e62642447596ac48d3ce6a1fa8110796ac43062a8d94846c55f22cca0a6d2520258cd499a76298972ce9e29f153de56839bc48a023e495a0e955889b60d663a85)))
(br 89
(k 7 11 0x21442a64a9222912369b10a09a7ea144050b154c87725695548fd1e4a91db2112d549574b50b0110a236a39ed53114d89d9ec991a4525594e47a8527646c80d5e5aed13596a431148c7446880a6c69276734c9471a5222460a2644d90ea923a3d9e29188c2453887906814e91d20e82a043da3b113b522f5)
(br 83
(br 122
(k 6 11 0xf91f31d096bcd029d22221f2d485da4b5214e63a1394851976a0b5309dbb65ad54089bbcc8fa8e674fa447c90290876cb51d23a76c8706484f12428111f44ced9ca466a8d)
(k 7 13 0xef49137aca8f2d47d3b25a1ce766f0ee8cbb496a431103ca155246d3e469211fb4746d329b0912065a8884b53b42a234328f1b4dc4c23b370910eaa98ec7d3bac89b234912ba1cd3d26e931d0b13552246bce8e20e9b9de6a13e34a4623091151f3174750a1a41d63a254c18ba151f4d840c5c349033b23b1f8c825c6c8dcfc8da3b372368ec7ceeeb))
(br 84
(k 7 10 0x388f97587326e8fbac4c89bcb51f3da463a7710e1ed1347523111124887ca14fa162858e91184a7c42a3e47c4f8f7118492d1f2858983b45d1db553d9014c9dc404f24043ad06268503aa1c851eeaa89c463a9b)
(k 7 12 0x993f44047ea73374b93e4ad2a8510a37a22ae8772146f9c9495749512b594d44b90e6f4465a910da4288e92d9aa14fa48853ca68516b96a452f131474d436c453e12277096cde6a1ccdb114bc24969fa8a9190859a94d2a535294753523e7ca2e55d3720c958ea152eeb))))))
(br 106
(br 84
(br 77
(k 6 11 0x225158890511311455258fa7c3889f222789d4919291153cf4488224b66d4f888d14953acb428e14e23453aa748d8798fbb42e9138a9111ed3a2443dc45da244f1284a4c44eb1d)
(br 97
(k 7 10 0x8ec7d2d20a8c8769de3a8728a8e8852051d298969dd1d4b9190ba79c544f9231115d2ea231d43a84449054551a45d193c44091b1520a88c6e7a28b3d117339e6891e7074665a2231b7683ba449b84d9e87383a163aa7)
(br 117
(k 6 10 0x4451735a5d422244468b3d539d423e95c451e4f48898d429f2224690511f119ea4488a765253b9b839a7c2e9ee3e0e647a1477538851e2774a84dcd68727c5386b958ee299d5431d)
(k 7 12 0x11347c5391f3b12550a0a88a5a3cd2d25711222b3848a48ed274789365a4c4f19d93713b3b0739d936228f0ee950d63c8ea574c20c23a9ad2aa18ea1c445130ee4467b1d3b51e11d39a1489a3a769dd4e2232d0c20968896e633ac754291))))
(br 88
(k 7 10 0x3c49aa8496896aaf1978a54958b78386f1e2b73b90753a4450829cfb3912b2d428b7142874e91d4142254f2d48c4c0b78ba3af134895a73054750a2b68522478c654e05bcb62e88bc420cba4e96b2dcfb1512b1d50bac46cf32244ecda9ac641ce929ac1d4f09)
(br 89
(k 6 9 0x1018a93b55de31d1018a9e29b13b39c242162a968750859c8618a95d2ba4ad1de2878e889cb4888878ebc5eaa11023aa3a16ea12268110a206ba1ecb79cc3dea9d)
(k 7 11 0x23b0910a2588540c54f1131244f1a3826bc66a1346d40cb445de21e7150f5a39e72d22a8bce44fc750a4e5254d49ecb51d2368e907969751148a841dd227592d4e48ec3dea3ac754747b91196a72914789c90faea75150799a865ae92af111d43d3b130f95761e475e2f511545e729589d5744ed24958ebac879d64b53989a2e4e49aa2ef125c9cd763a4443d67296c4c25b351ea83d74bb1d41a4542b7))))
(br 92
(br 122
(br 78
(k 6 9 0x22a4549790ca4304975b8aea854111e34b068f1d1290d2c196c147989bade3a47420c7bb5cb61e43c1d5424b58315a3be4458ea1ec3d97490a2a75a188a9d5d711)
(k 7 10 0x3e51108fa060a28f150ea2ec3df32d3f43499232555889224549c9d542454539d5820d23acad3578c743f4c994860cb60a115509e2691e2c90c19c8c196a422862a789d63a95242485f24b48fc260a123393f448c84f18e83d21441d4241c7f48cb45ad0748c849cbf652214a89b46492af312178c7439be62a8d))
(br 126
(br 66
(k 6 9 0x41d64264b141a03351254d536c91079c88d2c61e4b60241c80a6d93290b1419354a4b164c14a3a6a4c8c980826e3f3513532537177889a84b4ad3c4a8c99ac1d631d)
(k 7 9 0x1944d50530d4f070c194915414d29b0f16494e252814d494b2536af08ac3e521943292eb72a6a4d1e3a164838288f95eb1485929d08b23e0e1e31d1944e65282a3b0710194a0a564f18ea6cd2107a991b291030522e20e0eb1202788f12c4a60e6b1838994dc755e95))
(br 130
(k 7 11 0x11b4551d064c762b1f0692c51d9c92b404f316f1d8aabc2c50a578c1122b115f013291d30c6908b4fd6b42ac6562bc694d94d162b383cb49c8818a84a5233942454c555e18315095aa68f098f840a14a92b6910814db065a8d15e5251fa3992888c92bc51e8b1175858d1cc91625b8834c592af131a39931f14775953118a92b0a7ac45d95dac9587560922b70751a5822565307529d3d63474465a9d)
(br 100
(k 6 8 0x3e4694c447a3e20c7f29e7b57c843490a0a68357ac41d5365b88b0c63a9fc7ca3a87298753ad1ea116595931838751ed3711)
(k 7 10 0x12115ea396eb10b79da9af32429685094c6f1e6b75886f2dd1b290f6524a64d8a14787b258690b6752c298a42650fa3f8f623cea3b5b834b0429a0e14d2ab137c74878f343d6e0a1b09949b2763cc75508c196d3e8ef924216295a3a7f1a475968368e2b11a4a39d542515311531d28e95931798a98ed942c61e8ebdccb11)))))
(br 88
(br 126
(k 7 11 0x225d6618835790545c45d1b94a0a8ed748391dadcd50aa723255d3b3b91d45c3bc7d3b89844841c5d1f4ee326911744a15d625d192024191f8e9dd076188ca7d012770f4140df4f8093e4650741c5c45eb212e6a5b84b3b8a9ade3230cb74d41865d2dd075383c755e95)
(br 130
(k 7 12 0x2147725a9d089a3a859ca9c2934f47e2620f398e83ba3f1323ec313a3889fdac3ecd4a623a36a0d6eaf8a94f139abcac1ae365b8a6af75880c4c79cc48fa3a899dc578872cd0a30c7523691474f33b8eb30c79abc2bd6f1d29d3c1ac5322eb7578a394cb7759872b0f35793561c1e5a95)
(k 6 8 0x17c830ee53c94cad4929a54508fb130fe8987f8e906253314752aaf0a64199215e5394a3a2dc8722c21c8b64a3a5320d42eb)))
(br 96
(br 83
(k 7 12 0x26c3ac9594875324958ebf496a264d9d622675a3a619dd2a2369f88ecf62eeb30d0b050256b20e69527349a39d44ab263a28f3308196c7d3f82840c4d1943c19cbb15102a39369da4a4b62a4dc6f2fe47d1e3a850de26ef341d02232f323e8e9d7cbd4428ee45c8da629f4d89bc6c1dc893ac7c85619152762433b79c3deaed)
(k 6 11 0x8f82a44eb0758e9190fb4128296a2669414ed3e51ef5034953484eb1d12d11341c54faf97aa8426e3a23c8e93a9b82824a9f8ea6ddaa9))
(br 87
(k 7 12 0x1393b4f13f43d9da2031d0f6ed4c91d1174d602fd3b5364e47ca3b1550a145c4694d89da9c4d5250ab15b891534a6e2e26e3a1f28ec3c4761e853c4fd0f9508f9b8879a84ff157a8f52144ed258bc8440bf4539371576a3490842c3c92c5d367e94b575392268129e0a0c27b0f68110640932a70fe214814d88141a862a9d)
(k 7 9 0xf525422315758eb0ee48c752a9d07ca3a5311d299fc8f7588ece447494aa28d36c55eaa123a8a88e936857e8852544867691098c54fd42a6dda1da851158ea847e9e23c436a9c949f2a18aa348782ec748ea167223aa18a91d78a55eab3))))))))
(br 131
(br 122
(br 100
(k 7 9 0x9b1668d0f645536ad0a346841a8ca5a568f5691d1e3294a8b307b46abc259153dab44aaae666f06b608912855e05b958f68f26d5a3049ca448e9cc8ea14f1559f40e691969fa7888eb04fd3c44ac569656c969fa8acbc96a3a88d2c3e91a3accd36112ad2548e9133e51d3ea4556a7)
(br 86
(br 136
(k 6 11 0x12b478d54ec843488aa0536292ae8d5a5c85153d82fad67b2acdf3324e99915486964cd56a7133137434aeba26ea18ab0c898a0a6cab99830d5444d7450c565709)
(br 130
(k 6 9 0x49c49d0249c9accd23451352dcc24093348ce429c53d393e94e9d40837ccc9aa9d232d13649d333784dc9d0d24f35538851d586c1)
(k 7 11 0x2df0910d42cb49394b90cd4968a730e422348f156911029b84895c2437839d6d021e43d9866b2179b54354f648515408b59ecab0939eed655a574137890a449aa6c7ea424da044853340aad4e56d2b1213094335354969fa1e46190a2a8161ca42549d306b628455b0460d04fa27248a4212ac13ad6c486fa2b29ab04eb4b18248aad4e1fa4d6427925a90a2aa115695b05871d)))
(br 92
(br 77
(k 6 9 0x21ef921a4ec1488aa6446d64686d3f48d40a2c40840a0c2ea451a474b58f333266a4ab6a5c4ceaa74243a84291a3ad0e3a204444d240a148a9e28d1d656c3)
(k 7 10 0x998428c284a455e414938f91230521f11999bd3a7b040a548d5791d234499a53a2bcb313a37a4e66849872b23a244f182862a047991da59d44848123b35a5a354e2d694a354244429663aec750522221e8ece49ca1b27829d494886ce68282a353a8b))
(br 96
(k 7 11 0xa713a4295d3e8de28428696a7498a15b8559426b12a5194255d044d4aa135a5d3cd6a712b29d2a2ad2b50b0ceb1d13508b4da749990261a55465592744c93c7449ea70f53c141267d30c8b508852449392799a2d4e24c90899a9e1e814d92110b0f0754e8fa42c7556f9)
(br 98
(k 7 11 0x2129b1027c8f9354879e6814e817de67b4ac84a6d1a20a44e6a88ccd0948abc959118788525295bc509469054447ca230f4753aab0f34089a8ab4099d1d24240c3c204f94d4d6f34684e4d5476ba90a4c97a524e60a8144426c8b409530d72f25b1d3a84d8d73946cd522a7)
(k 6 9 0x11114e156a71e695a3ac342cb4538c2ae98614f4b49c45984ab212424ae5288bc4499424d89526c2561e8555843e0a8e9f423e4e8b5b887a3a506566f22d661029b23a87aad4e9d))))))
(br 106
(br 97
(br 86
(k 7 12 0x2221ad5e50c9c4d8d63d8ab39cb45581ad3639d145794288c76ba0d68f26e4e444a115673222579432748c842029b3c88f136792be4e3988f11f11132af3084dd9c57a235148c244d9514c9431512b3b8d64dc6b17cf6234489121dc892dc6d4e1ec8aa04409d536a9)
(k 7 10 0x26c3c5224750a1cd564051d8da9c484ee53abcae8ab49e3a4741ad4f27488959e6488758ecb50a20c8b26e79889a929baae3a858a807d409ae56af091d165648e02ab78a845585151d959ad261bc1d63aab096a42758ea4d2a4843ac74f30931dc499d63b1b5393d21a44e5a751213ac74285112b93d3ba4536a9))
(br 87
(br 132
(k 6 8 0x4991aa726cb112b5991d40536990714992d25624eb71d48848cd51ac512f5488d202814d8a08f3010791866b514c8a929aaa98522ad)
(br 76
(k 6 11 0x4ae6317056d450f948a77cdac26e5e798b326df28114e93089ab52b8a91579830943153c653591153c60229de6123212d689c555b3511548696485154063646d5b8788510a3ccd5431d)
(br 83
(k 6 11 0xad2451d11d4a9514891d50d2c1f2912b50140a6c429220f9415354898c489ac9b40854ab49a936914688eaa5271b)
(k 7 10 0x1fc2566283091569ec48841a756615729157054a8489ed5a15a8d0879c58a2055a9d10d388a9988ad0be9d1b68a484b12a63a95a09bc93879c6487c151d4e89b0f3a7a743ce9ea18a92b3cde27d0ab26d22152ad4ac4d86f55a465a06b62936914044e9221ec9b54ab48a9e32b9885492a488ab50cd48aade3b17))))
(br 77
(k 7 11 0x10b1d23e243234d65a49a22911134293a24296c4d09488789234d6127d8083c90a9913a9110a226858aa863aab12a266268489690a992863a10a36a648ea8602b313225b093a89925aa70c50ba7596c252226453a4d112444264629d26889d63aa912254893a7450c54fa485152428ac7c5452254cb493a853227439a4e91102a953854c8cac8408eaa991c7c5490248cb4408a93ac4612ad)
(br 72
(k 7 10 0x174732369088b96d3c4b56f172ba2ba9ad6e5a0e75b12350d2e422842a542938da9c1ac7b479112c5161cc4d6974f5ac4994288a2c252829c4d71b53c9c06125ab430a856e2528ea6b2d2842236ba29119092956e5a6b5381cc8553cb453c44a155c4c13546a2d1b5395629a56cab96a9d6212b4794e7714e9354893cb48da567707355c455b09)
(k 5 8 0xa102028555cd54315045a9d6207b47c7d5a13258a2c23c935495b5b20256856a248d89aace709)))))
(br 98
(br 87
(br 124
(k 5 7 0x4744751b2108da9d1d49aa4799118ea742c63a20672fd)
(br 70
(k 6 9 0x4252d45484a2af322a4acde17c7746d4f2922684a560c62fce52224515123095690979cd42a26d1862a4b4409139ace5223cd2b78c14309155892246d2b84a431d)
(k 7 11 0x3da7484a24274913d8712e4a9245270512a4890124526274952442732b4a8a748a4e0a4552d4ae22690f3136ad2460a0be9b25282a22415112f9ee661e329414690d72f5392d44c2ac9ca6cd2274913d97e2e4041ed3a56536ad3cc54d4e8892b54e0b0fa0a049a91223a4766a9586f8b9ac2566f82a6a8ba3aab4a8a314e4b62e849ac8b87d9a9ed22b1)))
(br 92
(br 77
(k 7 11 0x9d3c478c8494bf50914e84c748b83aa366a404fd94a0a1fb590ea938ed5c8ba6a3f6521228d3f448a760a28b414252b45d351235d8ec7c2431d3a84aa43234d51a1d4852469aa45323f48d40cb43a8f12a4852e8813693a4263b11)
(k 7 10 0x7c8f6a91fa7ca3a13a4a9bc3b8e64051d3da665a2742449d3da6622b307cc051d08d31885259de36a7127162fd8e891a745892346902a78f8789a44091aa712346a748ba3a9a8851cd2791a649196b9584d9aac65a03d96a644ca76228b23a7c87bb1915a79154786f4255211d3c92753d1a8b15d3491a7c83acb5658ec6d4e93))
(br 77
(br 136
(k 6 7 0x11d2ac84ab44553245d223e54145d530103acb62e152569d6120eb2d4741cd2254ab533130ea4c93a2055a47522a7)
(k 7 11 0x10121230439a463aa71093f62e2366a3c480c9e52262a782853a3453a02752645487553a4e3b5713329c5495b418282528d53a44829fb0122e282998093548d4ead98a124d4a91561d552951564d55a1d5530107316d2691a6aa78ec7c2a5214c9138b8609224cc2426460a34b7139a81a54e468489cd33139488b29c8bcc44092314e8134c4e0a244951521d643230ea4ccd41d552214a93049153a4e3b2d))
(k 7 11 0x1025b2a49aa2e91a8c358b6a713a4d582549352c51d42aac9192b8e8a9116b116228cab60a341ec89aac7354a665a26a8d2ac3c8734ca9c8eaa5262a4ad88c244b6522cc934b51f9a8458f71f12f54d4e93828b34cca7889294153548c4b52153834cb6571189829d273525a4ae7b118486b12c4a91629c8b9a92b14e8b91cb42c491a9d171f2131115222c3992135d6d1b53a4e3a91))))
(br 86
(br 130
(br 97
(k 7 11 0x236fd153151820ef1b549fa4d62b1f182544608e4609d4b9946b19a88dd24de2ac9892260a6e46850a8a355248abc1561ad468558898a34404ea9b5488f26a54a34950479be1a1066a856091348c9ad45232d055a572d428a8cb52311)
(br 83
(k 6 9 0x1350b64e90b49096c4d569109113a7511a5b8dae42042da3636af097c8c93d4e1e3043ba744e4d279244855587929a9146893d4440d045491342c0499a4e89c44ea9b)
(br 139
(k 6 8 0x1572d0545571396a44b9048cb6965ad1595848c7636af15e07da8c4e5a28261204a09a430903397ea2a9b)
(br 62
(k 7 10 0x8398a6c17c833d8834dabc1ed5e47ae42588112d361dc8555c4c4282d8f68f5c9511464789d2448555d2626244a8a355e48cc9122a8c4c3da6aa9c05374f0fd4692d0b71347887a267ea05361bcb71495794989a053b41)
(k 6 9 0x1ed1eb905f20cf6af15e88939454c928842b0457ce488c56b21ed529b22242a4e444444f610a4ecb6828f5c80ed3a489a48d0be419ec598a94691b4ad2a1064acbe814ed055e6f)))))
(br 142
(br 77
(k 7 11 0x4a90aab142990a4c4d4275182152650fa41c54549d5425d06096c96c849244d420f230a2aa14c8a91843b90a96c0521284eb350c22433d1851a2a48f98496c0496c8440612184852a586a13a9452127ec7c404e654cb430a853323075539860c265202552428495275297154cc44202fd9a8c11851525a4288550aae2e2354e3f430c5532c9)
(br 85
(k 6 9 0x264e68a8c9192a1429f414e84c44a1309113991729d0a9122a968ee509321e52a4886f444509dc3aa9d0ac3)
(br 141
(k 6 10 0xb3378b391d3c3a92a47b0c0c13aa3d72488254eea723d872d1220beb123cfa16c4b538b1096a723d868502fa267d5191e61a845643092250cd51a12c3f96c7b4c83dd6c509fd92af)
(k 7 10 0x2dd42429f42c66a37a4464abc2c50a23475ac8c1244a12c442942759ab0c6191e5b8b717d5e7b1424895e2832d47d1122eb7244469114e9224cabcf74b166184912850615f212472da09414562e122832cc48a8c46932938c28aa3c46abe120853a91aa306b9390a57d538aa3d872b))))
(br 138
(k 7 12 0x2e495b0ca58c995abc3d8c94d896841a86ab59618c34d457b26625345791b1372b50cd61317142538a14c8c916260cb57223446984a703b985363da655e13742a34af1832d0999a902a161ca45086905f99a967b4e94e1ed3223ca70f6995c834a63330aa9866293a6499a9d361373326f2b84826d4333156555374310a2048520d3750cad8711)
(k 7 10 0x4447d11aa7192af08d2c6362748ba5479a228f3d846a9d36b912d91850aa45ca4ec19a8c1948950631572996a156206996a8a8588b0c075184be41a866a28563092965790a215626489b30d090ab26d0a57c4e6a42453ae42548555b0c4291f214999a91364a6e462648d8a70da30a6536b90994d86f264f614e858dabc2366a247634a891a0451ac6b142b0e52fd))))
(br 126
(br 92
(k 7 11 0x14e674744096278b2460a1e22c9ea6e730521e6486d3063b1510f236484cb1d8a8f95250f22f3982858a431564a7445a2e6195d87899116b130c30e6b170f296ca60256c4995f1b1864ca6c49a4622b4922f2d1324e91758c7e968b8ea542065245d2344e0a20a9aa2e91a2d622372925af915b53c161e14e692642cc5392e361bd234d516b18e9291171d0f14c9633580893236992f2475354ca6d9285)
(k 7 11 0x8baac42a9d0911d2ad1b4284051d559cc4e65a8b106854ab0c096858d8c32824762e61aac94a028ea2b1b4aabc96a120935188aa2d629561887a3a9d1068d4db044c94e1828d1566094e9d4d92d25a9d135969f42ad36851154683e9329b42abe26c9))
(br 130
(br 92
(br 78
(k 7 13 0x4b61a24e722bc2c5064b09693a4e6624e2f2b19259891234609226f538305418e9239c9d4c94784e4e34124493b05271b24e3263649c25c6e825647516b58a630f3cc30a4449d6298b25119988dce62e7b1923a8753e5264b43ac562e122889d54e9b28aaea724ad1d075609634754f58a1491ce65a14b4ae9288ddc9b23a79d3e2a24d1f2472d4464e8b)
(k 7 13 0x939cc6c7b48abc9688b9c8f222d2222de2a70f68d88f9587724495bc4c13a8f111ec18aaa44a5222b2851299ea46722062a0ae8b30d824ac48d867578a6c454f12141e323b1cb51616e7b0c261a4d525349346d5e505451273908d24d82a2a721d493788931d65b630c24b6028ad34c94d8214de215172d2bd6695))
(br 96
(k 6 8 0x8b14658a5496a3a44d274ea9c8d88dc7c9c8b1b1cb40ea6b5494e934ab0c192a74991f4b43f8eeab24d3a246692ad1a9b)
(k 7 10 0x854891b2ad8657a9c55854aacb79685450f37aad0a23f274748ba4e2ac42a9e272d48822cef150ab549232d0de856196b2dc2596e16f173586f61cac378d71b0969ad0225b012451d2670f37aad5e9510a2cca74d8f116244e668b8b153cb5222ac44d274aa44af09598a262267d57a6c4d88157a9d3ac9)))
(br 134
(k 7 11 0x8dc74c923645592af111475654291121e79be445ac42cb1b508a17c88b588f3889d68a12b949e6b12528bb262ab9060c75922ad1b578af12c589ec9b127468508c146d763a1e77358a2c5963b1b5c9212a445a848eb04565e63691d25af3428969ac8eaac8e9e6af5483ea3a8b60ac58695)
(k 7 11 0x2aa9691a234938e855c5c3ba9d929b2668b8ab45d2a45c8ba6c40a9d92af25679846cac96c3cf394896c6d2b52c578c1969bc9098250a4ca1a560975da5ade3a1176b4cd1d08ba1a66a5bcc349624ccae224a51126224c7b90a2299136a72364dc5d92b9))))))))
(br 117
(br 83
(br 86
(br 136
(k 6 9 0x12349c93bcc3d43aa8aa8c168e5152d414f59f89689d246a3050909d469b5bd64f1323a9aa8a8a8d58489110a4ed04409231928a8495f4ed4b909e5eb1f)
(br 130
(k 6 11 0x27e8510d969eb271499ca5a26a98a149f9fb2d8b93513a434da1cc6b26a5f428b72d3d64e4c44090b4912e3388f398ee0d25894d0a2dcb6474f28e23e7e2055e4d5174fe5a0609d48193dadeb13)
(br 121
(k 5 7 0x4541a66f1d11d354693d66f091aa3486b469630d)
(k 7 10 0x80d1c9aa8e9dcdc50e032708f848993049aac5fa5f496a9650479a19d6031f26e135a09d67e3f4f5a3c4c205aa4deaa315353ca261831d23a96ac460861468791853247c89a3e9ba15633526e216824de6a817ec5c3a9aa9da5a31515354398b68f8f91d23a8523a8ac7c8f8691d51d9f847cfe272d80875314850c247d321dc8540cd44fe869ba3f1d05c51d8cc7d2d398a1aae7342ac5fb23))))
(br 106
(br 121
(k 5 8 0x82a12931ae9f1b18a5895286cdc508851632d3d60b27)
(k 7 12 0x8e891276222434723d6b89bd450d11a38a99c842953391524ea7c918d89f1394299c15e6f176aa96a443590648cde2e1b4a38a19ca14a3a744faa41ea8d27642286729189be42a526969ea214938d8f5102a3ad71748c5895227d3a48c6e9e10ab128e40a742d6f59ca444283bd1e3647aa6270508f9b88ecde362bc4d2ab378b836a3a99112b10ea8eaa49ca228ea3e3e4dd171324891a8dd1e2709))
(br 98
(br 124
(k 6 9 0x45519040bce2af50ee2048d578fd4291920a8a9fb4f0d73749c6c205365ad5e28e9b8eb6b7ac4c8ca6e4844288d33ce69f17)
(br 130
(k 6 10 0x25a7ac9c7a853292f3918af1832d12611b25a3d753f5263614c38a44488939c99e2f4f0d20d301a796b57848ce53f075b5d1deb13)
(k 7 10 0x8d47429f418b9399484593d3a90717588c111930a4299232b18ebf448dfa9a9e6246f322e79cd51a27b474d523246f358921132244b19ea33370ea2c87554c7e3b0908ad34fd10a34cb5320fd4294d6248d1b7986d132204db2d0992c63efd9491f1231766e175238f9dc938850eb2d91a2626448952758fa6e3b01)))
(br 96
(k 6 9 0x11d42a542c51d4abf413630d133bcb44f9868ea4d2a4754749d4f14742a4f2d4ec1456e0a8f89f51c27327b5892dae8ef947626f5)
(br 88
(k 7 10 0x247013cc4750b612467992378a248ba4679c645791a05b3cc8211b48e0279cb4a74f42c144485347453e460ea538ba7614c29bc48ec663e692bd2a2028ec7c4fa028ec6c50e7a44d0d46d1247c3aa3a434b0a9f3580d5ca72308b3386727d1f2ae7a0b66720d121868329e7529c5d0afd)
(k 6 10 0x21af311b488ce7993951d2d898934b6b6244889d53b05102406522060a7c93a45c8ba0d1afd20a889118f82760a275f2752d68d89915445e6f5))))))
(br 137
(br 86
(br 132
(k 7 10 0x4b4c508d57cd4589158f93925d1596c8c204919689b20d5e11230a04917a93347c62abe2e11f1f91b54349aa45e5a45497a4440a7c9a915409528d578489025255130cbdeb05027d064891f519789b1623aa5c41a7e8e2824fd1ca88aea26832f7a91f4cc4dd1dab11)
(br 139
(k 6 9 0x1398ea85110b74885342cb42c44692242abe7211aa913a1152311a889d08a914cc609235196c14296f713925cd351968b74842fa055e4be3efd)
(k 7 12 0x55a846ac44096758e840c8622f50af3d4b28ea859ca2a1b486a76a30508a8c996a830126aa0bf6463d44fd477e89cd1deb418e95b544549274ea042748f9fa4eb70b7579eb47151478a89de8e5265e08d3baa67f331aa2c50a0d26d1029d24458a165a0c68d5786120496aa2917ad3e0a7d25a4b4a18e847d762225a2852d8ac8c284b7aec76022dca3d048fc8dfa99)))
(br 98
(k 6 11 0x20c2e899c18fd07540cb4f5b58405332d91a6c6aa3a476024063ea908ebe4fd42ac48f9ea48c349ea429d4968f942c0536ab101244d62743e5124bdeb6b41848a348ba0536af)
(br 106
(k 7 11 0x9920a9510a418854f9222d65ad479c985eaa12124891d2453a2429d2452a14733a3a773e43ebd542ab0f91e43aa744e5f27aa4542b70af4b60a50ac41ad5e27c4fbdd420a13a94c992223b95e2ea1b094d91d23a4c91184a7c8ea451ea9)
(br 122
(k 6 9 0x11a0f930a147d50abc4752a244faab23a4753a26c8e9f556c109b3a8de4bd2a4687518441a0a888837c9bd3ab9)
(k 7 10 0x3252947409637a0d720cb4d12f51d432564be4948b78ea227c88bac52b0d192548772bc4eb05361232d2dcc105342ac44196b29abd2a2c52d162af08357a345b91e222754d92723c96a2257cbd069d5cc145044864aa0a75562744c8a685578ab6091722f1f22eaf588991f224a8f22e97a0d929d0c94e932af132132851328d64a6d72fd)))))
(br 143
(br 126
(k 7 10 0x80ca42029b4cc74af3044050a243254e89945d5ec91362528346891c05321f49922e45d1a9b2429d64ae48b89b8fa5cc5d0245c91c55014c848d330109f23cea46b063a264418838ac5d92ad09aa2d2a4ec994242b5194ab0c19e8e40992224adb184ad6478a32814d4c99dc5d06b1)
(br 132
(k 7 10 0xaa970aa791323aa3e3a2c45888323d431d08350c462a1e4448eb417aab448d1a588992bc3c98248ab4b11414c8794d91ea98eb1423a796281e68e48b155e1231d10d3aa3a474f29b11121b234f922264918ea3d5258891a3c4d8a4c8ca0c451e5f08d444774b91147934589221e68e2b33b45d020f34188a0d5ad5)
(k 7 11 0x1358ba46b10c18e9aa186a13244e986b90298d297c8450c550627ca5a2a8f61ab622f512948d620c347c5430e2b111154c895244831828aa3d871d5682655256d04b10ab4c92d265632928292c758b01)))
(br 77
(br 149
(k 7 10 0x9321249b54c9093829090499d63b0104549c158a0818bc141d63a86c25aaa910113546c258a7a87522e91a361a2044a8eb0d1174a98a5d049a23413aa7451d35a983cc25261dd574b6468d82ae42e9928887d0bf170408eb055cc248493282c06a61330112d4457280c2646ad)
(br 167
(br 86
(k 6 8 0x848c911596a660323135356124d45ca92c97ec5ca48ba40549409920fb2d0fa8591a4e204c11a4525722fa14a888d2fabe2f05)
(k 7 10 0x2024e953051413c60a2349d48882a5602b920a549094157217257c15220549f60a7cc6c2a6824b42665ab934c8e02c5109a393e425223e50543449c255242417d231757b54579721e27d1e32d25ab90be49549919498b97220440c5d5e9d8291b10b171254050a274858babdfac9))
(k 6 9 0x12f1724cd5b11056c76024761a13ab9202ad88c9c314a0ab492b263a888c91931d7e911324a90fda3992b97cc6c808fd15a2b58b01a0862c04609925cbf64b23)))
(br 71
(br 149
(br 86
(k 7 11 0x12386a022dd4120e0a7d13b2d9158882a4b71d80a648e85bc74d69d8475426b20a9a8818a9525b12f30a2af5798a4984a94564688c249aa46354f54e49bc56121431d808853d60a2147aa2b2f22a80c9e22c3)
(k 7 10 0x14249bdd013d50520ac1091c153ad5088bd5424a498b250d44424d112291a1412da4cd3054eae42361a26449c758a215110b22a88d5ca4e0a159155e70d2921e32549c1492c449da221345913b9b9654464a5549c25aaa9))
(k 7 9 0x2742762ac935446dfa4044eb262a08dbe5e69d868f319315425eab90f986824e1280c7480be58a1e70d1224ede7096aaa41ea485ab0926a6ac35e61a46aa84869fa435096a94e464053302aa860299202c3276969451d51550c263aad))
(br 149
(br 65
(k 7 12 0x50b544144891b0979b14848a69791722eaec342bd8b099d9056183493f6193a88c3464c1486a12d515ec579ac42c464927297b901163096284ec45ea2144992a46abc499e69d82857a3426b173cd2ab10b1aca229d86ae48ba12299053d50997a7621a88ccc88a640776acdc3abd52f09798f328e3d66b0923b0103a9e66b0508150897a2a6d1e4854fc4586ad)
(k 7 9 0xd52bc187056aaa41e68d869ea1530d6aa8404d84a031d498f357b143cd297b909629117a815f294d5e68d86824d1aa908b79a4624e8e9d82ae4265e64b880a6491a6a234918e9aaa3c256e41422b4725bcd86ad))
(k 6 8 0x10223612809f2c504ebe62a3e61a18af943414d5efd8bae4868f93de2a18af38c862c2462be457bf62eb11e611aaf3f62ead)))))))
(br 121
(br 83
(br 141
(br 155
(k 6 10 0x9abb48e91daea6ac50973bb54304ad2ba9ab1484b54c6135629ab0913d6a95b1d35a440ea4690b0d568504f9476ba9a9dc234ee6b62ae45891110b0d56885305da18c428a91d9ddaac3)
(k 7 12 0x2e42b4c53550920486a128d318c5354629ab0943526af26a2a5da3568ec302c4a957d444896325ae8619727132692252ad3b51d12242a932d18a6a9da713260257446d242c449c148d62835a355d6a9da7184857b14214a96187148b5457a75f2172931ae1b4f))
(br 69
(k 6 10 0x10f1aa80a0a88c9c4edaa2343496246cdd8b0922a93876a448144446c266e1f264c544756b82c9c49d3b87cdd82f510a24664c35054453a22a8ea7688c3c4467b3722a84d3d8a49c4ee1e84cddeab9)
(k 7 10 0x4247aa5a90a1a2e44893a2e50af58787315a629aa8384cdc619ea1498ed3cad26b0509123a76cdd5b1129ef59384b5867ac341aa62c652650881234569e5eb0923256893286122b57217c48926737ac3eb66b)))
(br 149
(br 71
(br 92
(k 6 11 0x264c92853a2142dced5b1509d08aa769e61a86ca22ca911a64a74184b6ad9dc345488d2b69305099424c35698b1121a88a2a08d1dab612f5)
(k 7 13 0x3d44150124a2693762c244b5491dac5849ad0e1aa6b48aa44c8d61329124e519a46b25a20440986765b84886cb488c843e9db1504094f3488d204be5b1aede4b9118a83496c6b0d24fa0c13e79768d34993c25ea1eb5d48484a0a88c9c36c542228596a4249e121eaa18a9ad86ad))
(br 65
(br 132
(k 7 11 0x7aae44697209125cb4a3cec36c45622c458a4434a5e5545ba3a355ec506d408f24c9112848ea1aaf061cdd3ef526a4ed8a15534cedaa26e9f7ad74c2355210eaf54b8af3d62a4448aa0a4de5a69284414d226a5d2053e46abc4090512f413491a4fbd64ead)
(br 92
(k 6 12 0x1333b277257bc5478c449c9e22928895f3330e2b0524224e8a1d48d455ea2144e5214564aaea842aaba9d2b676494439623491a274df3f5787aa85870d)
(k 7 10 0x1114146090d20ab7445624cced56c74415821db271332caed90c4427eed90c34509db1556bd4456b2829214555ac312d3c60a2b6224fe1a544a11926a90514315434c24b99886a0ab10f158942d50b188b164a12ab1082a229196911908a18aab586af)))
(k 7 12 0xc52b48a84ea84456465ba55620d69554a1c2a58a25d5b09115425424550925d5af510521d2a09fd661a955895ac315a435154a8d52b486a2a952584eb149295a7a9aaa12dabc3d62215ec53d6122346930d234fc4ed3a2651d49bde2a093a7c542bd1a4b9270915e275162a5873f8288d2b45794f4995d19315192f745a743dc54a2b4f498c111aa122a4ede2b1458456b33f61a561ab9)))
(br 71
(k 7 11 0x444d58e91d4b5112b68d85b1ee76ed08c9125b9db5612a90998e890bb62243490a5a42c45867a95b069264e61f5523b4769a64e3b41a5db273dcec618769a676508a988c6e12ad2220a94ec458a284772763e4c9446369d27688ab61a425eab9)
(k 7 9 0xf50f560adc619aa44488c744f692aec258ab113a0fb3b9e90f4244ec458a43d0d42486a229d7aae4264ed8897243c86a233322287bb5ea6195b21a9a8aca7ce60616ac8476c76ba13ec53d4ed93cee12ad))))
(br 123
(br 137
(br 122
(k 7 13 0x8d1365591a26aa1484234618aa7290a0586ad096a1682c9042b0d425b8c356b54275722b44a9364eae6421464d95733495222b29b0a39d9567d10a51b0c2e986b918655b54b70fac9509250c9558a12ad6e7d146c360c7464972628c326e9dc255a3553b11)
(br 136
(k 6 8 0x26c4d89b998a92158615296c5c0d32d42b0e1aad1725488323d5aa5956274969a42665a854db145895216e35a44c356861a24915586187584ab48e875474a655aa536d5)
(br 80
(k 7 10 0x8eadc61cd4c908394a3a8b8755b87d2ad923e48e9f62a9d0831f49b9a9929484db0c0d73761ca62a1571722e455329b15648d4620d6e7d08d51b0e3aad0835b9523e8c32d8a92447d11d51b0cd651c8a9f4910859ca2a1d4ad10a67619dd562744893aad0ad61a2e8eaa536d5)
(br 150
(k 7 11 0x2649b8ebf4a0a528ea744293a12cab4aac42c458956857e8b72e4ab4eb24456ce17c776183bac61210248cd4c9051cecb655ac62e30e522a44796e404fb4f1522c50b332425892317058a1546c38eab40b634a6c8f4c8a3588246569910a81156b18b8912a45895248cd5230be21491a78a9479be3ac506b1dd5220c95588398ee9130d5a10a56b0c915589089d40922ad09d1d63a3baa536d5)
(br 157
(k 7 10 0x19262a8c48c6f32546ad1463556e22e84a8c2649125add5a8322a6296e275722125b56a3c22a9d23ac5608fd3148f5c9290bea323a6aa3d5a9b0ad5184acfa56a8d062e4ad4790d22a869fab92b48e95aa30fa8f4da1421a7eae4ad4d8ad1324a99d560c92da746aaa44685b8e9096aab51e77)
(k 7 11 0x95040b053655a748a88d2c50930e4653cc38eab426d5a548952a49d55b5423c56a8c928b91f62b6b9586aaa494986ad358c9354c523a3bab4b355822a8d6288d56cd48695b291724953562be4919471d11d54b553685))))))
(br 77
(br 149
(k 7 12 0x424f54342132362a644258a0a146c255a7acd4434f55c8f556ca47a845e2a9d22af55c8612a423582265731506996c058a3d44b22a1a4a123c7784d1c23e773514930c8d5b1d0a98482f89d205eaa308524e3aa960884d244290911f152128ad54d33b034b061a5562a4be1e2ae32f556bb4273090da4ec555a1da49c2552d5)
(br 161
(k 7 11 0x911fb0126643ddaf51427ab041db150ed48c450d6a888b14d598aa494a462162e7693345c3ca2aed889170a19a9db0d08d9a9da1a69a4ee4315121456924b5210db1541a03116191108194a22c3242608a4cbc3cc86228a886a2b2f2772187bb5eaad2822b62a22a7ea662e08d42bf42655b154365228f1522e4c52d2161efd11743e76c57c83ac543a98622d3af50ea2e8a64b532c50f561ab622b9)
(k 7 9 0x2120d23db143d692ad88ccc88846b14ad84c8c10a43cad7abb51d9981a58a56c24628852855b1d91d6c2b62a1431d2b4b90b9ab92d349425f8b88a8ed86ab42b5db1d1aa629722e55a4e51d1aa8e9daad2fc5e7611954bb4549e31d076b04b98e89ca843b90aed56c36674f)))
(br 89
(br 122
(k 6 9 0x8ad3c2b5da12ac945d0c31496b25db0f11d122ed14b2fc455a2459244488ae488b2516314c955ccc6495a3261a4563a12c5f21e9108348b14234958ab25db2b)
(k 7 9 0xb11374c92ac510a50d6c768852a445c558b2b22e2971162862cb51176a442a4ed1cd5a256ed15b2326a91854a45db2d0f199c458b0929622a8ea9e9d13a4a9174752342bf44091d9191d27622c54591d0974f22e8e84b5624b4ec348aa128b891d252d8eb1656b9))
(br 149
(br 122
(k 6 8 0x56c242b464ae61b29172608b978850b245c8fb4f8ac748a98a11560a756e5588c9213061a17c9bcee2a8f0961830d2aa3cc24aa91b159da0d5aed)
(k 7 11 0x2a40ef3b58952951261f48b9da842a58b010c12a51e254a1276c5ae8c176c545091e2a58a45d5a9111551952126a96a85596269101559dd8a08d9a9aa7920c1a67608130cecb68f11e3b43bb567254a455b0910945d8a4ecb1324192933b8aeced0656ca62a08b106b1192325069d2b67729868c93148aa74b713a3ba4c24caecec22e624eebb154e98a4b4456133b56a3e3ab9))
(k 6 10 0x3d4b12b4b916256b0c18b0930d6227a7acbd721470930d5b3b06b4ec4458a6ac25521119993b76bd4444f623a7d132734547b9dc255a4744cab46b086a2ac94ea2d728f)))))
(br 122
(br 118
(br 96
(k 6 9 0x27d063bcacab1464f840ced2b2569f41ab43d9020e240a2a9d2155629220e1a90d0c4093f2b56a6c93a6e8f91f5182b8ce814de5ea7)
(br 86
(k 7 14 0x11f2cc59aac40922424f29b24248522245210578be814e8af3c9395752148a0c90accf61e521166915588148488a7290a448894147672909e537430795589127e0919ca04f2a341921122ab5389d245662228aa4343554a8a2247e12794dcec598795ad3b41840a0cfa13aab0313ca8cbe274850519c90da8a22444818489520e42794d8a32cc2f91a9b2ad232b)
(k 7 10 0x2aca702fce502b308159859a1440c552a10a17c579c95e9b29c4e6b609539cb4a3a768ece6860ee2fce656b348b2496a1205f1cd564d94e799089b0a1c84f242aacb34480d2a3adacc40a42ae8ce51a9d22c5)))
(br 124
(k 7 12 0xd53149da1acc1f582304b94d8852869d5989d1827d89d040eeab898c515689b04474c21d626b94d87908d629925ca149110256d136a9729d59ccc216c65ae4e24d3658c9b5585c9835924c2728b2b8e681182c90b93144350ac1aa8f26718a2058264a8cae87951cde760c140a8c2758212260d354193a436b09d24481235722058a2447d2144ea05823048d64cbe26a7)
(br 136
(k 6 10 0x2b459a2c24566ab23e9b116122b3558c513ab92b537431162e42bb1f84ab506116b92b5365982b6433753cec5c98a2e4ae90659b553a4ccaec255b2b)
(br 130
(k 7 12 0x12726c2e4c93d95624e81122c9adacc5595912260b25371f1460c1409932f5392f1419382e49640d04c199896ae4ad3065f6b4d88107d64a44c155c4c282ad2e50a0ad356d73115a5c9262acc52b4b9b58b95bd053a4955d16e1f5922e4ad316d739488b910248ab6122745053ab92d64093ac52a628cb7a093e9508184ab5832b)
(br 142
(k 7 12 0xb329c1ae7251c932dc348ab22cba9daea42a1242574356ba90a9d22c516e56cadc4cde998adc8437a454ead2bab893913b5d508898933c8694ece6822748b093ada9e42b909b29d0a47d134e93f436664ec8b24a99c7c55c4c9da9ceac1115988c22bb15509390c35d488ad15a4aa6c4bcfa4aa9d82c9)
(k 6 9 0x9ca132b5793b4ad5a8324a848a145acc5596b56496a1290896814de761c442a8425a4435a0626a7))))))
(br 132
(br 106
(k 7 11 0x2ac44a32b1046abe36a9111518af5493b10176abd32b31da264912c848abcb13683b4e6992464247d3b122af12b5794e9305594653cee3e95bb6ba4ac276778f83ba1e56ed54b1444c95c9d469d853cece64ec4194f1f2569b94f11090c6d4e774889587b40a0c8da565491f07754cddda8d0a70e6b376a641ae6e8fa2695a455ead)
(br 98
(k 7 10 0x54c8cfd23491ac4a4a6e8fc751112656d6611a498a94dc6e3e11a48ab491a8e9b89896ce448871245275d0b11a5222b4c3490774889b2bc774386d49aa657050e22be4213b3c923218c857d6d6614f2f12154abb1b9b89d99c54d36574a99da8c908af046d04f29baec6e3e4e43b936ab13948acc30692488794dab41dd224381dc751e683014daa656ed)
(k 7 11 0x11d11f2bd123bac4c114e608af236a710229cc1498ea9b11b9ea56a95cc14556763e88d2a536ed0b191a3a88826ca734cec95c449babdda4451d2724ec48c7ce61553aa6c9107b4d8f4155367954bb68a040a6c9159d24409221a6a258c4c13f1b0f69b54c7c2bc2bcc349468790f25ae4e814d87696293acd222349f25e4f877444ea9b54cae0aad)))
(br 126
(br 92
(k 7 11 0xaf22eb309da0e2e9d23e9309dac52a2a33b2629dce53a8b2768ea468983ba7a56ced0646d3b08510b5d9dcf5669911d48d161132d8d625926858d8589f2c5131205f2575628507ca3a85ae9dc4c91aad9da9c9d8f920a5698a215f28110a8aa354e324989828d9291d8b898a02732026d1293e5024a6028508598985329b)
(br 87
(k 7 9 0x4148d22a9912a80bb494a0a46c8acedda81105569059c88d2b62a44c8da7640532b31493e6261c494c068a9b42b2482889a25f220a7ca9d17409012240ce569cc859da05dac50359f46f51844ceeab24a8b9ad2a12a26e4b42ced4eb1)
(k 7 12 0x2c4b30955898a929323044b41cd2b3b15644a154eb11465391955b144be0aae95d1d491b150520a5899285a0ab4fb1307cc4d0a4e88d1328ea1566133310814cc4c48d1d40449a47314c91340a9c76902b36285392b3b23e89832502a73b67715608c126494a0a2830589a04a0a3ac92928f94960bb55a9b)))
(br 130
(br 137
(br 83
(k 6 9 0x52673478d9dc21497d26d618c4be936b8d88524556ad25e91825f232055a8511aaf28249cd2468c12928197cb6d69b)
(k 7 10 0xa91564d92c2b65a2bcad15e9b1367754a043badc274a3aa4ee12a4e9536b9582053a54cb4b5abd5a6f0ee1076b9584a9226f122ad0a8a755a1627d4a9dd561dcaca142e90264abca915a649f537330b30b12a52aab3b8b12e42e5629d10a3b95ea92725352396a44c1958b91514eb243a8baa93053725))
(br 149
(k 7 14 0x13aab3144688d51b0411a3499339b5ab415a818b8faa90b7419660d288ab434a3e88a8d372712a04aa936b1853a57d0b339c840a924acce2a4cd1713656dad522830116b54c949c92da0a564e16295141a9ab45895a26d527da2abc4b6d691857ac52f45e722829ca6cb79389d2d6a9ccc5ac9386d068ab9)
(k 7 10 0x7349c93a5ab92363045c982851a65a0c18ec6d269b1314da464743da46b91223b53611653936850ea378f69d5ccb6b6b30ad99a4e15a16249a9c358f64fab5531b5795b15e24d4f1b5c8324eda99eca9a8d23153324a9ae50a1f4ed54c6d371f)))
(br 124
(br 98
(k 7 10 0x4c952b30852a49d5991146c9eced4eb927628c8cc6c8cd6d4e4ec76c6d66af13b24c46d271d1199dbb6b6474ed16b2e9021dc8576cec4754e5ca4c2662a474ed5493b11a1a6c608818a84dc551d4289d95640a74890ba40a6d5f13)
(k 7 11 0x1929b0c93e9371325a12d44e768d9dc9ba2ae449cb58a6a1a2c3b88ba1ced72172222b99fd0d360a73ec6416ea13eaac4ed49608c953a6e271511553842a456606513b1523a85a1a6d82ed13b042cdd318d87756e76a72362849d137a39da999dacd5e1322649d53abc2ce764655e489153ea8626d5))
(k 7 13 0x226c915f1717260ca5111928ba521134ca6c57c5c24f6b156a745d234ad37118aab44b56216b4da4e89889aa6832d095c4e5ab191810a9989cb65226315514a1a3695cb622c5048c8e2644c56c6c49abeb5cad11056cc68695c5d5ed50c53250a5484355a629928513e88937a0aa6362bc2d67b57ab4a72232b03cd0caf628856082bb434aed72d28755257411e5524ac446d65049f3cd0c7b56a6e4eed)))))))))))
(br 89
(br 125
(br 122
(br 106
(br 120
(k 6 8 0x14252a9311125256322849d2948788cac2ec21d072b889392ec418832ba9543cae173f05290e832565707)
(k 7 12 0xc25092f4087ccc4a166c649a8ed2844388553a067f130c250c1c12a285da2849529ced40899285f32d42839a9c95c1caea72b74e898a2214798985f24c420df32d40a74215123c925309021bc8198a543b8854388795a859b0f08d2ba6d3365e26a899889913e5693335308ad05699c569fe5f131730f408cd0c2448f295ab62309))
(br 92
(br 150
(k 6 9 0x97c4c9a8613c4912756e0c3413c68f1d094974b7205230503fa862a4760e1d45d1bc3a8c28aa045d891aa8bb83d1c4eade1ef9)
(br 51
(k 6 9 0x28297a526d1221e4a18a8952964208aa949595d1de31d20e24278a6478a963afd1225082829540c85f2cd)
(k 7 13 0x92a3a27657a0c739792f47a9c192fd9787eced1387adc29a5e23a94a5e7f5b88d20478a951ef72529092f3983dccd2f5788aca5212431da7c1c958f98a9053e64a2454506d235061b593151221930b40bf6521924e56e913c63b6f08d8491d7885d93983ca51d7e9353e42464a28657116694413f4ae168e9b62a1f31514311668216c994a05fa0a517657110f795c75e359)))
(br 100
(k 7 10 0x1fb192631523a899116683ccc4818a848c75fa8f0ad336222630f14e7e9ef2f48911113445ee91479134644c6167cc5503450ed4290b44e72444569844acdaa11ee1ec8f29e7e4ce0e818a853a165260e910c2ad22a4fca4bde1683a05fb2912b46a0e2563a1324754b3323b2b888475074accc9884abdca794cfc11e957b89583cae16f1)
(br 102
(k 7 12 0x13509f9ef135688f0979ce1e7ba448aa42a1a28752053a176a126685a4440cade311089a232f4883a8f63486989a2291479470d32f454a0a5e4568f1325e5b949484f70f4453a28f1528e7bc4c4852b5087b4e87712a67a9c3d02ed041e4210a3396f412435387a052a2671943c9084dd1ced2061f454885bc3c8adbc2de1ebf28e8aa0e282612448396e8187cb53af9)
(br 98
(k 7 13 0x88a429912f8892176a447ea421fa850fd29e5ea3a0e7348ca4252fd3c889ca487bb52223294d1489cb443e761da912526d97c8441e52fd3992d3f443ddb2130814f5396c3c94c4c76c450a4aca3a0f2925232c4419e1e46be62a8123a51d157ca422952213953a8e83ca50512187be5022428188a740da40cd63220e5651d079484fa568104f9b4ce4fd473da4622f1)
(k 7 12 0x9d21e90a044bdee73091408814e8204cf470814a522b79d813b2b4a450c549798503075790f4bd472a62a6adcd616f72a70739a0c2748a839a35fb2930876c644ec743f54a5bca5223f4a2a5a7ec6476c3d15408ed20f2990a5423d2d3b9ee3f52d16e1cc817bd149c97796ca66a2dc4fe228e94f94bde4313))))))
(br 87
(br 102
(br 82
(k 7 11 0x46c8dcbc2232f22a88a068a42de255e3687236274f12231b9f84ec642ba6a90a265ea7089238892b8a74191d2168ea23593f895c2d1d257110a71b0e629aa50f3712b8a9570fe398cf6590883121a99cc9d8e9373c49d88c1c4691225464a347ea26893984452156cdc64bc4ff17)
(br 70
(k 7 10 0x206031725a26e5d0779b9218ba062af90308e355172fdacc74788f120656103374bd0741cd44184ea3721284818788127e4c53911242cf62f1b80bb483915125a9c6c8aae492bc62e13792c8445d7240c543d90f1b508b93c54ec9)
(k 7 11 0xb98b8b98391109aae60e2166ec91178dbb54223a87be40bb3f8795b110839b90f8bbb53a7b05ca36f90ca8dbb52a0bb1111d4d636c913f4d636ed50a1c0e2f9838ad22ab98b92d3b476a234513726f658893776c547693d3b433c548b355092d4548a856a572d62c448a917aabb53a22a6708b9bd5a3f5153c4cf0b15333bb44392b8b887a36893391b43d2183be52a81)))
(br 98
(br 131
(k 5 7 0x2444693548b249a90b528912b6227cd1509064d4e1e485f31d)
(br 139
(k 7 12 0x67244909fa48b2490854c8454cb4fd45502103112953a454469032d3f572102529923251b211255290246d5c4fa7264bf5e33b040bb5221da7b908857ec4c8aaae878717e8791849d2a64203dce4aeed3249ca95231d)
(br 155
(k 7 10 0x42d114243b90f1d122528a7468734ac65408fc849fa96a422247e8a584a4265ae9213f52d40cbc90a02126227cc6c406d61952f9d8814184495ce646ceead0ca11d9ca4488a3a9d3b8a2c4513425122049d15d5a7b)
(k 7 12 0x1ed0f121464f6515018d9090a564bf446d0a912a65e17239d7433a021da8196a1440972a9879011ec7ca223e57294aa70f1213f4912165254c89a2345408a9222915ccbece870fd3b4914088146cf152843e8a81234ee2944644890a54c3e8a8115d2a53995a9eb93c429c6d0f5709da04ce47636064d16335710e3bc6e7e10e40c665ea7))))
(br 86
(br 155
(k 7 11 0x26a990499aa04194fe39a9452a8ac922e45d9245e6a12d4ccd4c927698a044089d9fd42a5948b2a84594f699294516029f88c542a4ba22b2188a6a0c3152149911590a8592115329fc7352c745ac8a840986433b3f8573987ea2a573d91b26afd0aaa2c8454c54eeed)
(k 6 9 0x7b43c40a3610b40a37013bd5c1428111540a968a4ae522053a4a44a5154093195c151d4ac1c7ea2a948814e89d47494a364560f314a8456631b8092f4a62717))
(br 100
(k 7 10 0x13745e024d51778a64838ee4d4ce27e2e9124a8aa764ec9bc4c53a0f5985897c4c2e4a697cee2e3c5018ea3449642202409551d245fa1026d26e618a91512940c3cabc6c43c7cc6eb280cdc2862a7ec5d0aed11d9c81b4cabb11a369ce4220e33c849ba0e2362e79222858a894a37410bb216529113b948bb8dc85fa48490a3485a2efd07f8bc75e2a5)
(k 6 9 0x474f9133110914382f8ba914686f4453b0505d48832ca48ba6c9790785a55022541952280a3a4048ebc66a854c9054a4246523c62f5920e3c62e809bc8aa0a81106273294889b80cd51afd)))))
(br 102
(br 136
(br 82
(k 7 13 0x1fca9152a0a324bc693dd928f04ece72f87889a5e85bde6a21697a2a87232a707e9786947bde7e4ec8594f3f2cb2f90d142065621c8f5487f8bcdc4893619cad28f1928e33b251e1345d992515236b43c6c0e2bb3251db293a2458af10819a89d788768671b49a878d89b9941fcb6790fea18a895a0c8a8a192a7a4953d95a1e1ed5)
(br 78
(k 7 10 0x771fc879bc2768fa395a690e2348f2d5069909f2244ad8b95220c1a67ead0837c8779fc3daa7b2ca6a87b25f3fa29457b8a4ccd2b8a8a9968a3aae53cf447922244e64dd15138d95a75078cb50a25aad15a75a28a29e4a14b62a1135690695cb58a20c8393f3baec4b67ead12dabcac4ecfe378be3b87741c3daa81)
(br 80
(k 7 11 0x2046a8fe8708740a142028b2b89aa0cce3b90f22a92c8483a6e1dc67a3cd4244ae214ef3f3d842d745c95151daaa920492c848ea8e48cd44d480d14f23250a48cfd0e5d1e2215494d50e5151515a41cd502f7)
(br 72
(k 7 12 0x42cf940cf4ed13643a144388540cd442d02c50ee4d9d43aa4a1844d14e759a9744be4a3298a42896a1415b2d97b15021344dc946491d41e5a7889a8525aa4937908ad9fb14f625f451032113d4dc7e408a74de8f2d07b4d8414751953c6cea731255165e515253da2e136a2cbe920ea8f28a813c66af7)
(k 6 9 0x1d4808eb450ea409fd0a9b13f27ef78993b1e46e242751e4e6204d50f240c0536ad1aa1d50219417656d51d4814589aa8a3695a451026525644d374ad3f56b551ea9)))))
(br 80
(br 118
(k 7 9 0x8ed743dd1c43e4a8a91d115293253bd1cf69d25a14b0f45e425143dcdc324f633d4ca3d862a812328e88319e2a0ee438cf77153612161ed510124480a04ee15c809227719cf61ab0f19c80a143292197a3a9aa450f1b)
(br 106
(k 6 8 0x2b30f43c6440a3292a2b0b1155292d455024952daba1f170a4a1e8e22a8b21425672a49fd4b1d10e495194567245506568850b699aae7910e529fe3b35)
(k 7 10 0x49441833c84839ee33c551740cd40cf2113533c55027883fcdd1b1659abc62ea51154d57226b210fe33ab219e6b154088124a8aae51b8bb24a385664a8a975354696148415cf71b033935154050e4dc9aa43073dae5921fc0ae6743c6c2149ba2e7fb2bc54b1d)))
(br 66
(br 150
(k 6 10 0xd51013c4d2565231d07323c9ac6d22ed22e87887985015c91714539972ac89b9cddb0f08776c6d22f90918b9da1231714941d2a4ec3df281)
(br 164
(k 6 10 0x26d928090187bb4988c910248cd636f90ed29478b264a26a811e2a511a52b25fb170b92748488f7ea1e19cc918e3671a0876bf42953b0f9888f256020c29eb25231d)
(k 7 10 0x98be428301769099a8ed4d5f31b1414d63632617252c298909192f780895788612367ecc48da1646e629111a52bc66a244276630f405f31d23a356622829d23ab97b8769dc9aa4a989cc3ba6e364f5514044694a4ad04b9282817e92512b1d0fe4acd5e3172024f5f27687ecd6263b64a42535262f98e901052a76631d14a568ca5c902fd26a294957ebc62f3b)))
(br 150
(br 52
(k 6 10 0x11e4387ca3b452030f1f28e9db2139878ccc5b9db2145a54769f2a08f947487bb6427884abb4f9355029d0ba13a652556e16e957c87516e653145d83e6b31b43a55da91)
(k 7 10 0xd50c2f909d769356aa2418a7b76a4440490a035554921405124d49a9371d10746e6af9489d43e53a0b31d4d480be5724d4b70caed488b71555b9d47323a87a026f54a349a878c5daa22ea92aa9d76843d0737a7483a6df2811f247428a82d511a505213a87580be440512354ea4051aed5483ac74f90f6236b2202757cbb5221fc4dd015486a9fd454ebe4488c5549554ebb50277))
(br 157
(br 52
(k 7 10 0x9d2549192c5c23452a44958bc7435632254256829d2463b0f203150f152c244891d24a32bb53a5682b56f1d2a2b2ab64893f23d16c911e9bbb52a21eb719c53a6f1d04e8e70fae902ed16578c5d4b21)
(k 7 10 0xf1648737694e8d075649da40a444050247922ad11a398f922aed4789aa2a43d13a2be4316428abb5022054542446c3daaa924a51caa9218991ab78e8389ecb743cf16a8389237121f417688f24248a1e7b7c876c841edda6ac55029d))
(k 6 8 0xd50a99cd9276a6c409923263a46df29111a0ca8d8e91d6a8d5204809028d76aa4455aa103157c88aa1eb78e94128e899218ba1e71205da9d))))))
(br 92
(br 80
(k 7 11 0x2ed092527907f8b96584a143692b3f92b3387f8bbc48b8c919d17a994f85814e168b9fd1a0a799d166d12a79135524ce8506dac9474ecce58c9b0c74f4ee2e7f8e87bc4411d4468e753fadd3b1510f4442c66b1d9687f0f21fd0b1d21e3fa362a21e43ceb2d10f438f63ac7552d5)
(br 136
(k 7 12 0x13baea17150f21e485849151e6424ade24547554c748a86d789221021d48142a6c9909aa149a9ce5e91045cbcea408f6a99684c9370913542a4442922a98eb14529522ed014d852c2426e12851e43aa2aa98e89b0bb1d53685087b15023aaa65ad50758aa0a22c8f1ee3a263154162e1d4428d23a9fcc54165a9d)
(br 66
(br 150
(k 7 12 0xb18eb1458c1429d62d511d4c8ea6a8a725683a54f958d6429e0a3e61e09523d0f2b09933d3e8e1fc58a562e43c309631d0b18ed3e0e6f058a562e2c5aa4060a5d101244ea40480bf5322ae53c0491469aa29e958bb09648c760e9529d633525221f297e8f96a93f0cf4729d170ce5d9223ac1e0a81)
(k 7 11 0x4548ab5484878a6e4a43c14e2e7f8a83fc55aa4cc9182a340f92c4a53fc5e2a82a7453a6e23c789f29599e8e4548aa730f8b82961f3124429a0e43c4e94a7f8a841d2f368fed584ac69240480d14a0a6245d0758ce44c962404b16a94b092568bbc6af1d10719d019a8a51e2c92c28120a8e935204a53265e67a488ece4594b116351a7cd44c94a0fe9b6496140d244c90146902474338ff3520cee2efd))
(k 7 9 0xe7211178ebc4485e23c84796e79468731e290d3cda0b787c5d3b150a98285bc74f920ea396f054e8752c48d26a99152816289926c4688f26d02a96a8369e2c516240b5421f1714b8ec1cde21e7b23e8e4750f5ba74d32d))))
(br 82
(br 136
(br 120
(k 5 8 0x4d52b09f4adaa2c445c6736b169a454aeb553b3b11b4ed2ba391546d214ae6f1d)
(k 7 12 0x24ad521f1b0f756976428c5a48c59a810b0f2ee7ed54e8d54743550ea4c3d534502b676732a58a7684eaec48a362455a732a63b2107362854d14959533707321cc71b8e82772141a274546d375683cab44298a1526d215631d6ac24649da568d54e8f2275522366ad1d3784895a375f11b9aa57471423c953378e8524ce5bc3c87ca44acad8ba1ed524287a5656cde7715))
(br 80
(k 7 11 0x21246e4221290aeccb1d3b42767f22e2e0fe33ab4ed45d022766d16b41cdac9106ad948ed10751cff1d45e371527622e6d16e8b9fe3af107f8b88e9c48da2e839fc4d5498e9da6723a44c83569e62a13745d573c90a3fc75e2d5)
(br 66
(k 7 11 0x1091628b91e2a53a4c47127284ac5aa17e29ac52b24b1778c741fe121fe2a8787f9a8fd454f111d84a2a4ae1ed54394e35478cd4ce1aa14d631513a4d502fd1578e9faf18bcec0e247ce63a8a87123dfa3f5e22370908b97e3645ca64f60f150538da0e4ec756217c4c51b15041d5726ac63b093c5ab49)
(k 6 10 0xb18bc74d54ece426e649ce3a1cddb211aa1ce3b0922e46492c5daa0b1aba43178ebc443e62589372dc9599d1778826de256c5e4315))))
(br 132
(br 106
(k 6 10 0x2929aa343688942887a3a8510e6d4f86d4dac496896a3a8512f4d8e66da4851d2f3996c4d8e66d9aa648e91a36a1e11b0f12b4291d43cee6d438a3c743a9078e9b536a908f88936ad)
(k 7 11 0x1cc9b2468f1b08146d0afd10a8a8b12dca3a6c4b53b9a9ce3a2c49b0ea1069b9d66a7326f158882463695a5f1182ab43c562136489941bd47a49ce3a829373c41ce6e0e648d1e36789dc404abac4e62c63678a166a4ec54cbc89d1c4c8d2ad1124c92223a96d1c3d995521fc4c952909cd5b37073488850f63186339a463a0ea909cc9b56c6c4495226b2d48bc622c5))
(br 77
(br 137
(k 6 10 0xa39ee8ba7424485768a4a2e857eb24054c6e6b473b88ecb447c45ee1dc574a62ead1f23de8a45e5221e36c513f438a2dac4051e1de922367750c568e1fe2ed5)
(k 7 11 0x28e3490521e8bc94ee0ff1588a7476b244288aa36879dcf722a949158dc5e02ad03c62e690e2770be2ece3114e877222bb2b552455111770745d0142b547e92a0fe9292b474453a117769070feabc5dfa85139454f142a55924bd3b0734890b29101429113dc6c88a758a2148d9ee8bc055a29288942968509e4718ad1c5262a96c1c143154b4f13f8f1abc5dab1d))
(br 72
(br 142
(k 7 12 0x9d5b878a166afd011e6109921cca83ca692857e8a111e254e73b76b245665a243373de228794245d1122e90bb49bcd67608d96a424a88f9a984a95bab410a34cdcca51d2125a1d68b353993a0ca39cec4c8f60ae7b29ea3c6d0e1ceaf2d769454ec7e8e68564855d478dcd47ba369ad142b4e64e843eb6abddd5f8dc8622c5)
(k 6 9 0x4445bcb49a840c5e5a117416928564bf4a58e642bb49d9294148ca044f8d242bb65a5151b1378da2622c508bcd5fa11b217692922f0596897d14338969cc9bbdcaec511796c1622ad))
(k 7 11 0x3f4215fac912d3f50ac5076c3d521527707f469da8511a215daa18a843d422c4a1a7a145da1ea996b543ba22508404f17ea64a142850a029ca14f14a83fa143c50afd5884a9fcfd0fd4c9e4889623f9fa0fe7ea7cca850854461ea96280fe87a7c3faae87a550ab113b8a95778a1e9909a9e47f8a89a9fd0a26a791fde2a10ee1741e47ba3ccd42137256564560e851dcda87aa5ab1d)))))))))
(br 123
(br 122
(br 118
(br 102
(k 6 11 0x9189595a0415640d2c9b95a850914256d231117612d4ea0692504ab2125dd09a0a06570f1122749aaad42464288cf2928e88cfc9483f8e63d8cf471ad57354892d2832b2133511a9a86795ca50313)
(k 7 10 0x14b21a9b136a324254d0d30c244681ad371317d428508aa7281aa89098452cbe89a06322429b1439097d429d1234ae12287214ae1e28b2b4d42867b5dc86269124212242a04ab87848c8c95a3cab8484c9024289a9cd234589b142ae5a284b0a06262569ac4d220bea1142611425251340a162ac9))
(br 76
(br 92
(k 7 10 0x44cacc552928278c744e92250de311142489e240a264a51da7c2c898919861e849028890923afd23b2d48d244e830d041868248c765a8aa124251d23a9ea9b0b78cac1b5762452b282bb9489d888f11227899e3b21)
(k 7 11 0x2228f10288885cd5fa293118491d073a29571122691ca6427908ca3cc220c5da8a96c4e529125a475292ba90c648ecb6260e70f41a744d6162149d88887a1c4d61688a46924ac4ec44958ea22a8187c2d0628288a42ab242a089185890a76234589b1443c4a523139683ccc5118a84194589d0442d1da4a45fa42c8322a85a55e2c9))
(br 132
(k 6 9 0x1494855678b14408c50a2509d646b9024646f16290d28aa99234651385a055b35172173411e33585a94294da6299a25e750979ccd245503452ad5b11)
(br 69
(br 100
(k 7 10 0x94a236712a8749c919453f6168790d3c4b92550e2570d43d11bb91193d047894249c852962212a4acbf7749e175d12b4be2a868978f195c563a1423c54a5f22a2526d4cd9a1446778a54454f12c8fd42ae6174f)
(k 7 9 0xa521f4126a20495a6af152c2c295231d13a78c441e30b2066a0594d616912065228622cd256878fd4554a43486a961624490a9495a2a86883246168194835c8c4e8ea3c49146adc508679090b4ad3378a963a2429fc8c3c63b331424e921176f152d0c1d481a4d2e22b9))
(k 7 12 0x10d13b1121a889d48d10bb0885a5496c4c8597e5288a044455a4742fa06a64453a445e2c526a42d1310644d224b55a8194881106a10f19aa92910819487b86ab622cd1473a87ea5424536cd40ae47e911668fd21440a44f1518b950b247890b44e523c422893bc66aa18890b4742850a4ec448e9857325)))))
(br 136
(br 102
(br 69
(k 6 12 0x2944d50d529b42964a910aed2e0e42d3352e6e1313d914510f6559744e9a47511e4666a86a96b71d13649e964fd1791c044d4851954249cada865f4dd4ac9)
(br 118
(k 6 9 0x22e8123240a7447aa426c7b2ee525753a55894849a2d0cb1cdd1340a8458e4a1ceb61ed639b9190f6778987b0f69b2ae2e4dc1d67a4d95b4dd1332d15f291)
(k 7 12 0xad4dc4dc34899f28e889ab61a8511340a3ac51422ac8ebc5220f72911e4dc3489aad5b35050cd6325f93543536292a13489d0bb50a14a7251422b53a24af14887ba594b2629aa4b6312313558298f7671023d822a5e5f27c7f4289f1ecef430ee3f929434f7134dc5c408a93a9138b81e54a549433713752bc66b09)))
(br 98
(br 120
(k 4 7 0x8b0c9244da45e5a4ec9c9aa7b09)
(k 7 11 0x11322a4ce3a22c48a6496a764f61045aa4872463a29499890afd1992a464e25a99152ed89cdc1329b42852a2c994e94b0b192c9c44c85cd69626b6b4964e99242a5bb5234529248c475222455a226919ad2e8a2a454994bf0e6ad07b54c84548a55f854c4d0b56cd66e1134da1487aa557091164d896a3a9b25a994288e89f89b2f96a652223c9b25a1d63a8b54896a653ab9))
(k 7 12 0x1174962a9b0832ed623a89b1623aa2d171e2998aae4ed28627b2f42d324864a50d318ba123c4a928a78a6e8b152848b14dde33510744d374c9074dd17218e8839363264e575338ea2e1a76a944d53626a912949b937154c80bf294da1b2744e2e4542153648c7451521489531376889aac9a9334be9289d1476a2a90889a16739acde12ad)))
(br 80
(br 102
(br 118
(k 7 10 0x5d929274819597c3da5687256204ab1ee929b07f2a65610e40caec258c97d3e962ac586c6a7a066a13b430ba38caca4a05371508519e5613e5d9966e4dd570913e26cbba185da7c8110a48aacce4744765a94c5c325564089bb2cd4196c24dd24f713)
(br 100
(k 6 10 0x10d15686cd44d69e8c92b80a2a29e99cd61a8b0853b842eae5f53c8ea2ab9434fe215564051521455cd51717)
(br 82
(k 6 11 0x5b09599cad8694f44e52789fc3fa6ca08f12ae3a8b821c831fd532ae7b1d8681b99c5683733d5e6b0924a8a90745e3a86886a2e575966a428409570912578957171532ae5685c3440956b2cd4ce8b)
(k 7 11 0x9522e45974426932324a2c689c964622d1721658c9b87a272545652495152a41ecc245cbb472665264a52613238e87f226ab2168ba12f19aa340ce951574f8ce854544190d4557680a2e52435150ad2ae9f8686778c5c45e7a4484d78c266a81))))
(br 118
(k 5 9 0x42a441528ad2536ad055cb5222429d2a494a3a8529490a455b1314944d3709)
(k 7 11 0x4745da66326162dc2dcc9a7a3a5395a0eb910244e2a51d238e94747452c9b8aa34ac9238aac4b75ca741b6b206736a2e521b45ccf62e2127f22eca24e89a144acfe42c2417c675c9928b8681b4ae78a2c4c92145516c90fe17333a2cda0cf09117173c808b099599c338ff1742ae63aa522a9a87b949225289945e262644d48555880cad134d94b178e8a5089c353652cd448d36434ab52c7612ad)))
(br 150
(br 102
(k 7 11 0x3261a89ca426e1e86be49ba271d49422a813250194933465157c907247018ea2c2a63b09078a6e66a584755694a4533898215f2b916f411565ccc45c8b755a4410a4abe6622de82813c65717095c3c54c4e8222689989154243391e8497713408bb8851ed370f06727e8f9189aa3c7b5dc4d22ed)
(br 92
(k 7 9 0xc94a442be45b9592dd6223af1117496465bac62a9d0f9928992c53a4a88d22ec911391889aae2eb1132649631d1514c4ba45d0264be50afd21e89a122565358893a2d9242493a443ba7495941564ee854c81de569925640ac455b262e4cd4b1163acac83a66849332308b2646142b263ac5)
(br 98
(k 7 10 0x20f2704292139d15331312b26de22ad32136ab3c5630913a78889aac95bc53717042885a2a6c91898398d242c4c428e6992a43992147a4612ed29608f1950b5b4ad0e23c42952ab275361cc45e969592d2311ec91133991347bb5231d)
(k 7 10 0x4751349495c5d0d4da74558774d88bc4c89a4a9b4e92a156869030923a8bc4d0afd041d228511742c4dfa2544aa444a90a2145d90a9548c4ddac923a4748e85bc7627354c819cb755c4e2e4a51d1139485b1de3a9925698a3a10291a8e27174d891ac4246730ee9b58cd4808690d301488bb1ccab58c7612ad))))
(br 66
(br 164
(br 118
(k 5 6 0x11d1362055a3f593131024c4715058b092824686513e8d40887a5592cd)
(br 102
(k 6 12 0x9152c30d1c84c8c244798ba827523a04d97e9194c94406131d918788f18ba466a8d10d458b9245478bbe421a78c5e6a43486a2c9a9fb179490f4348b1fb177ca0445878a7c4faae2ec9)
(k 7 11 0x2130d1fa245311fb1312258c762e404612449187385a0486ac44887358c7612ad22e7c90b4564e454fd1fa998984dcab122f146839ac55b35848633f51313989a13470a23096248cd4928ab23e13238eb147e8fd22e918eb247887f589092c4c93e4265222269958c758a2061a21e43d177ca048b91d4cb25fab9)))
(br 142
(k 7 12 0x71404b10ed48d144882ad1a91568712448f122ab6489d2ad6242d0d45d73391324d9220ed46a455a26452a2c9d2ad624dd016484cdf2aeac531405175cbf442ca7c5c52c368243d17989331565cc5ced4892545e02cd062dc52221a711569bb16822468f8088d1fa99295724d4ad3f4a558c244251752886ccd0913595c5d9af1)
(k 7 13 0x43d17058c5d0b3e64a24af927264c5dfa24af9177291e31786ae44d61686829f297ec2c7c833a028194c351643452c2e4a4a52576892a02789cca18809e29f296565f1013c53e4051a9b1434d9254d657630964f9563b53595cc42461615691a5a82244c978d3e2ecd058cd64a10e4d9fa4055a2ac52bc48166cd6464d452a6acd0b99ebf44d6570d8b886c5c3290d26b3746caddb09)))
(br 102
(k 6 9 0x23445be495a8e2466a64c743488b26a913a93546891649291d42349d95c54275f2c515678cd503170814e83ad048d08d84a0552ed)
(k 7 10 0x122c93b48e89922e4cd1c4c963235ca7445e3a48c98c5c8bc744e91d54bb5361025893645d233520230962515231d152ed84ab48b9da3e44ae9f1707eb269f0b5c89148c26a64a469f0b09b3c9524e9232b8e90b28f1d22e1cca2a46173526a8a88f8e848cd51d56c8c4c88f54bb612c5)))))))
(br 131
(br 122
(br 83
(k 7 12 0x21c4b0d5aadac1aa851ab09b1935b5c8ca392d42521a789cc843a8cd48891335934f9984858a648a1669e497a9290a74999fa87a146499a9189aac669aa1fab98e8f112266aad9244c314cd488a0bf4f164c8c6ac447ec766a2444b57233d051111655848aad731d1068eb56434b1223f475244c508d9a9f2cd9c8fd8e8a5c5499a4ef1266a48810c35919a679abf5930b)
(br 132
(k 7 10 0x2b50f2434b0aba0c4c1b68287cac4c99a10d4d9844d0f21cccd40b555a156c5334b289b4ad02294a3a349990b56262ed4d1393a977410755351b4719a0aa509d49146d9430a4211b21a390f4ad02d55cc8c5283da56b9354da0a4a56756aa6ca1669234cc4ce26ab127334733c83a9e53644b555b11)
(br 76
(br 92
(k 6 11 0x27487929508a7a4661a093a47446a6b293e5232d2231514948bf43f4c243c87a3a8b368a39ec8b4ad3a0e72d235224444ed1d772113528f2191895a7622f1)
(k 7 11 0x4c51124494cb49189d2ae3a94bf48e8a1948514f34988c548e96528e4be2b11a2813b47899cd56133aac544dc9c1ee26418614aaee532125a4b66a7c84893b4590b1455a5254c99ca62a122ab10b4ce93297e894a55e2c904752398894c4d4240a148992b4a9865a23420caaaec74978b2c4c9591a52ad0eaa38bb949b4399761cd06247452ae269d9084a4dabb20de2d5))
(br 69
(br 92
(k 7 10 0x445353e43c66a88c34469aa485f2552563e48ac461e5353528437a36728112d2349d0a234c35e30521a43d394e8a120486a469d96836a06422744ec1441a3490a95e34122243e5e8e9112ecb2c7696242f9414294695da1f119988289d889a482a046692f4448190b548aa42445e2a595d74949f21e3050eb0b9c86a8eb3548c91a9576454fd4863b4f)
(k 6 8 0x419e4f114aa112ba4a742865a286422bb2b78a54c504088d94c8c78c452206f40a7449c6740a850610b4ce56d51224d53390be52acd))
(br 55
(br 160
(k 7 13 0x12a793c441a3a242798791320c4da56569d1fa474fd3c90a1ab0f4eb14294af7e886a9495428d54e844d0a30cb48690f44d0b391360e693ca4d54ec849491385bf5022348f26cab3f41ce427e84e4d255c865214439a068a13623ce7216ac4c2ad2b8791d4a4d52be424a5237ea54f2ad25a4a5fa29494a55e2c90814d89528eaea9487a3ad53c92d42895234a5788613c53ab9)
(k 7 10 0x21f1110f3cbe49092b25681a4b544851240b143c5aaa504da04f1468f152b2444e520cd948cd91d266209b334d255ca642136792143c8d29d09b3c992cd88ab43c656878409e3390ab7cc3d9a4c52121e66a428156849c794a50b66a048599af164a5442864b348d4d8fd454f11e478a154a3f52d455511f32120af14a8f121e3e47ba3c453ab9))
(br 74
(k 5 7 0xcd40cd440ca42065a21a752d296a1c96a059af90fe578d225878c2c9aaed0ed5)
(k 7 10 0x3dc4496be4949f23c6229119a26d1ac92a62229b8688d54434b3652ad15e4bd3a0d597a74889116aa859a2443361aa164848cbc64a22690d24b11a4bd02235aaaf56a0c3e53a10296b344088d13666a04fe25a66a04d2ad9481ed9aa11063da75ab131f221e3a9294d52f66a044b59af94d8f93349688366b554212d3abe53ab9)))))))
(br 87
(br 76
(br 106
(k 7 11 0x2a455115569e49d01855b09a8856c554207b5dcb5f3332363c5427c96c19a0242501a89b4809515691dbe8a113af94088d1b49d4742b68a296a18ed068e0dabb1431d28a8ea4ead9a82863a8752c847c8a51533794b1d2a6f98d835d4e570f)
(k 6 8 0x1218ea9478a2a4e91d102f920335428872026f202734a8f124278c548592f89a3a8529592fd0f654ce64e88da16732528e87b9aaedfa1ec9d0f685a04879ce2aad))
(br 132
(k 7 11 0x111222ad23ac50a15052f4455a4bcb2c459a810b9628999376b18a56d2c56c6c1e25cce50d31cae6a2e52b0cd2b4de334912866b1b8ea342458a6689bab47ea46364dcf1454cd436561e2cd8887319b2b2423894248c6e3aa50ce2c91d3350d9584d5d8a917280a0406db4b350140ab53615230ab5014ac95cbd1ad5)
(br 83
(br 133
(k 6 10 0x4762a82a34122a523501249f2c509d90a3a3c602d51215288d2b2484a1112f133a9672354484e250a948d8e88d80b3419a7ea24915288a9dc4d4921d9bd1ac9)
(k 7 13 0x40b14cd10a4ab543363a2042052a4692359325f2474c92466a23480a3a952462e274a523a8ba6a275f2c512a1f28e9c51acda3894a0a7c88d6ac0429efd4689aa359ac9b5894b34354cd2168b0f0f982a446a85498c5b468712849152c744754a628890b68d66b26a71b))
(br 139
(br 102
(k 7 12 0x857c901888a10a156a75aa7b035cb542226ad25ec91ab014d87f1216aab53a4a48da17392730104a535518dcd63388ac2cff2b4aa043387ea4295224e64ac78c2cfe0d6852242af39859218ea54dea50fe46d218e82ca04a1a1655d478da966f8091b0ee37c2c37a6d928d)
(k 7 11 0x18a4e60a9111a0de9b62b24185aa2e41bd1a40992c514b56a56d5968c5294c913985ae5fb132564ad723252d7884e8c2a8ab43c51a56a962a26b213c44e95146c54648c946cb58a1e2951e2a509556aa48584da046f5692d456569d6acc44292a324a9296b946885254c92424eb15f22428aa34d5295431d))
(br 55
(br 160
(k 6 10 0x21e42d2b86a540e30f82a743f54ac90852929d10f8d881a2aa60a42c39824cd50b1b7e89586ab4789134852ba88a9cae1e274fd7cb142b4a5256427884aa570f11a4aab5524ad0f4753ad5)
(k 7 11 0x4842b6cb153f4569fa54d4998c144e95b1105293b1195854a53314851156b54529922b4c994a223260a20cad6ad44a99aa454852a5514c60a356230f11a6a88d3553625a6aab44d91ac93d955135aa881529aaad10d52b261643c26e525153a86840a6daaad14ac988b344e8fd4a9922747eae58a2a44187987a75aa26c4e92a833259af9))
(k 6 11 0x21e812865288ab4c91930d2227cb1415b1525502242819a843535509ec8d42d9212b2d17240cd5f21029d43622cd0cd19d064b4cd4a8834684a53566a550b15266aed0e2227ca744193556a84f6d5))))))
(br 136
(br 102
(br 132
(k 6 9 0x15a1ce7b3510b650ada5a57150ab509a49b95223c52d4796a6d72750f25089ecbd1d9b9e2a514e4d9155444d9d5522929a9e4408f29b5683cc554ad5)
(br 83
(k 5 7 0x29496a4f0110a4883c9d4a545d2c429431e290d2d2289aac52e4293a02245930b)
(br 139
(k 6 9 0x286a59cc4552da588aa5b4b45d8c2c74d1226ad2e5b130f6a592d10d38a262147548d7333172789ab4b3f8811d4a5356ae9b)
(k 7 12 0x32d2d431ab2b256f123a808b940696356572d2524d4d513b4585a0286c9c86856c350a6289bc8426ecb498a94944e6a226ad2744190ea16a826daa751370f10b52b24939453562644cd54dab4de28a5d48c12db29a440be4b88d2d5b59564c52785cac1aa3d4e881508573c4d552aed1733))))
(br 82
(k 7 11 0x2bb1d4ac6aa163550da885dca45da1b3323b0ba2c9c89848ab64e86853c4c5693b276a84ed7454947368a5d1d3b418ec84575762ee968590f4d666324a91e4ad22e2e43cd76569d9882ac97a2e8622e961728b95d763a121a5a167313742d324594e5d93c545d9154149d14d5465664c364ef11aa2c4c59e9150893cb555a4d5154f5651567326e596932311e559aa48d655ccae3b09)
(br 106
(k 7 10 0xdaa90a39ee96ad05dcb4aec741b6570954845c7542871524753a45d335682ed3b312428ac74e28083c88ec8495c9d3a4cd526f8981d552589b41d5521d4f2ad84a6c176814d8a13c86d4742ad162ad4f2d14e4dc250a16e959768f1761bcea9b0e61947596a3a86a2d52b9)
(br 98
(k 7 10 0x214a94741572b969178a943a2890ca42a5334589a6c8982b64f35227214c897a168ec854e25b138ba444de5626f473a89ad15373c5220e66d9e848a434b4ae3a51448cdd5b0909b369093c51d089aae56264819acb50a19c3aa6c3aa2d52296589091fcf622e5f2d2131d4889107b90a653ab9)
(k 6 10 0x22a8e893c148bc54e289a6c8e8ea4c52728f33484999332b45e2a43c44cdf2b45d0d82ae48a8ea4c90f1629ec25054891d45499d150928a94c4ca2c0536ad)))))
(br 80
(br 102
(br 132
(k 5 6 0x204918d31d12b2b62e226679a93d46c9b9943faae3aa5)
(br 139
(k 6 9 0x135324a514b90c744b50a1ab2d4546ac86976326a5295a14b9aa94ce10aab64d3c6aa6a3548110ac996c4c648c95ca262423fb56029b)
(k 7 12 0x4d44d47f569594d506d522a21a830f6b944e6ac921a8582e57641a0281083b292aa594883405aa243232942172152d763a1562166778a94524b95d92741a04d50d5a7c766a8b22a2468d12a42aae3a10f86d6455d1c42c8daa236a5c743391da59ab2111642d294750b0d5284750f1b42cab64889a0cd50da22693a0c9135878d2c12327b9927abc2d1b33a9485a3655b266aa7)))
(br 106
(k 6 9 0x8d1532d0f24289aa2d531d115247218e890c760289a6c8991da5a4e2931d44c8ea162a78a943f88b23a86c54f22931d434434f9879358e9072d4285d12da39d44b5f291c3c21d4e45c7552b9)
(k 7 11 0x564b78e82de533345d62b9136514588a73ad6442963232dc43a2e48c36cd516955cc3454c45ac4da46853c4c5d99327859098b8f110f0b0fe339925dd3c5ad2317633c2d1727075428b95d9390b9abcae2f0986829d175c9233915d4587953a2f1512245c6d5cc843689ed043fa146d5cc263aa509b4c852a66264d4852949b2663a4348d90155c7612ad)))
(br 150
(br 102
(br 124
(k 7 11 0x4bd351aa80d2c5c921a5d3c5d94b48a0295dac356422acaba749b28c90a544aa463658c9b95c5cb5895234910de855589ad5c64d3d47202649236b10a48aae36a71363269eb18c92526ad8e42172653549521662136216624dc4aca6c64652946e9e6116e2ea6a8b23655a9d2333)
(br 106
(k 6 8 0x1271fc254ad86ccc1524a9462f3112a11a4a94553211174abc422c37a6e660fe9b84884aed0f21245c865e06f2549b90ab62e81)
(k 7 12 0x48441bc478a442b4bb9993746c4abc62e810ea4297221a954d54e214951372f26246e42255e28d8bb244da2a4292a9a886c3cad378555225dccd162b455a36918b82aa6cad224912548564864c54954d45396345c848da26b19931746ca43262e0a2a93244a9a64209590a9d09808b74d5231238d88555a9cabc5d231d)))
(br 92
(br 106
(k 6 10 0x8d26481087934bb4c92a61091cad1625490a65766d0990bb438969529e89aacc2132bb12b0f4081b66a9908b45e3a878872266f959335da5562850da2dc6f3aa62236422ec8f254c243c45aed02a9)
(br 98
(k 7 11 0xc90e7291931d09a468da0914c9346d234b61631d42cd44083aa6e8e0ea468d240d2d1b9c84892137d2d1b8e842aac42a6d931708b8e89d1174263a85b28abc5e721b49d2a43fa1e8545c4e90a990ab469624cc26472b)
(k 7 10 0x204c926a9911622e6a86ac430aa298899236a758be44348e99280cd50a2728b3c416d0f53a1453a4416cea2ae02a982a3425691c351621e6f22c47532205f253c48d173545d62fd10243d2b2ed630d42a5458847562850babb7c8f91231bd0a48ceab18691d10da7a662de2eb18a8910d2f1123458851646937ac60a9d)))
(br 77
(br 137
(k 7 11 0x2744e9dc3f50a4ab244ca2e84891a74de2348123c42541409fc4091a6f2d8614292945ca09298bc8c51563093bab4426461027f8b8750a9a0a0455a342a646992d8813249942b1445d3a42a3a1628ba743baa55a2c442a6576425410df490ff17484ead5)
(k 6 9 0x13311d568990eaa96ac8c5d9922c4476aa9d6a88a984991bca5a4709569a46a99298a3a354bb324474ad3691d2b53a6f34a54a0a0a7c8ad3164e153418e8ad12b9ab161301))
(br 72
(k 7 10 0x4d4204ab899f21028d957139aa14255161568523655a554f0522622f134289529e0ac90ab2c455c15294762e0ab5bc748ed1489a4f354c93547612ad2523263a4151d9591d26e94c4e2e29c8b08d78c24538b7270a7266024ad1b2dc4e6ac5)
(k 7 10 0x9aa1a85089aad1a4cab44753223445ac480a666ac50a3a3aa7a58bb89b5423a7ca1afd429051768da831d4a84ca159211d42a544750f42a64848852548da564d8eaa5aa4744051d4591d8dcd484895214a98ecad8a87)))))
(br 66
(br 164
(br 102
(k 7 11 0x24448a94f91018e9a499b54425aa81048be502205aa651023f47ea96522963a20437a75f214b096a9e4308f9474e2408a7488a780a344a5fa13624556fd8bb24649aa4d4d526ac98b8a52043f62e1a48d53a443d9fa8bb2652f1)
(br 106
(k 6 10 0x514476ba4768b27132265360e240a350d475721068d52c5452bc420c754051a2ee1a40445ac63b09)
(br 92
(k 7 10 0x43c58c2432616948b18ec542734f3782d9d54e1bca72568ea2e2a2475929c4755d899be1e2349d78c141d60a46c58c263a185095d86f204a52670548e1e78c342446f4693111b9aa45323c54a2ec4ce0a94c3d0207f4dc5ca8a6592fd)
(k 7 10 0x5392229c6f89c1484c3411b6d4f62a5148dc249d8e884ded0b0cf1b2ee1aa51fa1298a9fa8ea6cc22268122ab1378b15044d92226d025287358cd4489631d84ab4899e216278a962a8e8a522e9128248c75fac9))))
(br 142
(k 6 11 0x85d3c48a035d50429d41a283c922a766c6c6694186c3c588b98095d53df21cc4e9565cce455973358bbf44f6821d4a54881ccd52e66b4b2ac9ac6c529732b588d508b9a9cc9ac8e0309)
(k 7 11 0x4064e3c573353e4091404ad91a366b0913a809e210146cd612d522e94894c6c1e54f274f5f2255171aaa714e29e36f911a6ac266acd10b8d9310a72359a5cd3c5c96280c264621f29236cd7c9352173905cb24f99c8954065217278d3c5ca366acd27215a9b296822e446ce6b19ac262efd08b29d4a4e430d44b150445e56f15c86acd47c9aa712664e62e813c59a4cd2b23695cd4589aa56c8e130d)))
(br 102
(k 6 10 0x2344891ac9091328ad2459246ca44853a48890a7445aa446e2e913a901244559c51a245931d0539d52246838903454ebe4103698b8818d91751c8ba526f9088d47535849e2d5)
(br 106
(k 6 9 0xda9923aa9131475524762a15a4753a549be4278a6c1b62a08b3a91aa90a9379326d90ae40ada5cd4e64acad4d87916e3aaa63a2a4bb15a469cc264b13691a0db0156a6e4709)
(k 7 10 0x23b15273351728eb244d922454206724a53d48bf448bc43aa1ea95cc148994522f158e8992370d10f948b78ec5414e8e3c64629c3a9628b5b858d1458c3cdf055ca748288bade3a22f0520b131521fcea87c753614b9aa34a09629b2452313648c7612ad)))))))))
(br 133
(br 122
(br 147
(br 106
(k 6 10 0x294950815292b3308d40a9c4586b53a848890f4ac82ce50222d429d12a445313d895378a192898a54a14594ecd0899592b4699a0f289061205468d0da3ca3d5b0923a13284a8c4ed248ea5656f1)
(br 95
(k 6 9 0x1e51e9913e9ca0484a444094af10de41a74455092129110948a3c4ca76925261aad078cd4f913e48a069e24506ada4acd)
(br 51
(k 6 9 0x8f204911031543429e9586bc4264818aa122126d4882969a6d78b143a99229b154086490315379350f3154c95b23e12ad21a325e22548b42502cd)
(br 183
(k 7 10 0x64a2c4c98a87192334c9b393e4394c4c9090ad324c3132f864a2c87b3cbc379321ac669bd0249464a2c64a64aea3099205064251d488f12044c902915c93150440a8261264998db092124ca455a26315092518daf1245928f0a58488e9b5e24e85f4895a22cf12459228c92a459ab7)
(k 6 11 0x475093c4509e29d1e21315061e9ca04f14eb148ea22504a0a653a23e12ad08d1e5f22749f22d02cd21e50492848c578827d0335143111025cbe59a51)))))
(br 135
(k 7 11 0xb7092ae4d54382e53a66d05255b8ab2749ca04c9272b91318882449daecc5f2cd10a8493f66b554f5b0e61fa81102cd25e5264692ae44c52566b550f67040c255a6a90966892a13573b8cd22a8499ab92122859ad54389d3345c9aa66c256f2b)
(br 159
(k 7 11 0x264b90997897251354569aa64899356262657367048a64817e9e220c14d0295668991e2515c8832568ea55aa871921926d4c89112a48b34204c224532ad132c97e80b34f5cc744ca440fe45d9c3fd3d2ac978adc9ca3a6299a16ef110278bf592272813c49c8f18eae43ab343688d15e46a05fa1ccaf1b5e2c9ac939474668da8eb24a2475aaa7)
(k 6 9 0x6122c992dc998da578ce64a1aa706ad3c89add5a122c52e42456eada48cd0b756d1466ae4544dad595c245b90252842a9681948a7a26ad122b99a853a061a1334943448c944cadc868679aa9d92fd))))
(br 87
(br 83
(k 7 11 0x20424501aa9e29914f2094f3b94f82a344ca744153548848a948786748a048d9e840a448d3b887a3a95274918cb142b30f7ca020df0f2b29aa0d014687121e8908933bc54acd1e221a8127a8ca0e7224251bc63a20b3d13b198782650a46cf602d50f1488399e2fd448f13f58a0713c54a896683c5fb4f224831dd1ac9)
(br 139
(br 167
(k 7 11 0x25444a943f8cd51cac468d54c87f1e2a352c743293a2943ba35e2408a14d48a98a9a8674aa04114cea566a7c5550a7887b828692347ea0433a958a91212519094888d122a526455e7266a05faad20a23a86a94c514acd788a510278a3442a44235466f265fac9)
(k 7 11 0xfd1fa770d53d89d51d2c4260a7edac25e454f151dbc51d4c4162a3561278dac24ed59c90166a12334d578d5cbe1e235613573bcac27b396290f263396a8c98a90f27cc9669390c987b3602314d58482e90252b34d53249118a4e51d6a91966a8de2294468c5334ad4091d102a8ab54a15a519fd2f649143b99256a65fb37))
(br 155
(k 6 11 0x889931512795864ce5157cc946695a2b42b66acd40827d2b6698a56cd51a28c95b3440ab54a19aa514a9aa35ab0915a065256929ad649ac04398a2a14eec90e6ad7e91d0ae7b1e280a1c879ddaa99)
(k 7 11 0x3c5aa9918a6aa56414d597c24308d54ca134f23a9992b1de4a242788eed515afd4c9214bc6acae121e2c533478aa4d519a6a9fa7719a192997e99e9f572564ae4a28c9e95a324d59597cde14a46b143c48195b348dab4528ad46b56122b42b52b23b55324bc214816aa8c6299a244f141552474bb6aa1c408f910a4ab5481324c2294890656a99a56a54de4c99e9f27))))
(br 136
(k 7 11 0x22ab909d5cb1421aa95cb542458a6ac049ba1a256c55c815286cce6ea5053a1e6ed58e8d54742831d5298a6acac3254b0d93bc44ae3a6282963b2b6ac244366e27aa74961e17e56d146ac942164b0d9392710f4ad3a48ccc2750d93a2c4e90f429194f522a77c84e9222454f5b10f2b06b26aa6a06572721a1028b4257e2ed2b6acdde2cd)
(br 80
(k 7 11 0x5b90e7883c4a687152b795ae40b78bc742de2af95ca74ad17619e5624ea71579da4e9ca57178692b22e22ca736ac63aa522a90a021359ba9ef18e91d529154849ec3c42c0572d524649489a4f2346909408852764ae4f25649251464fd0aa745daa5142e833d3d0991c749e894c5e5619d0945d03351358495919d4e22c9b9fc8c8959599e2ea510619e5626e93a2ca745e3a29d1780b55e2cd)
(br 66
(br 171
(br 132
(k 6 9 0x12b0e6ad1238e895a344ad1a56c066ac5101469018eb546a94a14b2b9ab342658a5c94a11d9bac456c066a26ab953e2efd)
(k 7 11 0x9ea02c51fa6284fc58cd69ef16a8f114f5895a45d92fd48c7422f2b8e91729e1a0ce56c352524b17475faa521a4360216252c35e22648e9e2a71324750d4d54f0127a3269f177eae49e83394f279a85193e53c9e1a11737494928539ba1ca70c99299c5c55114a6490341a7c5dfa12b2450f332523566a8e844a961aa713e4d6571778893d052527a27b0f3c6571708d948a09e246d65239ba9e02cd))
(br 164
(br 147
(k 5 9 0x56a3ac5434d51aa4e8b986be40b92466a8d2133d629096a89ca961af1)
(br 139
(k 7 10 0x3547eab4408813c58a11340bf440c155a64a4444c4e9fc84a450f82864c5505435e2234990ca3b93b87a0453d32c97eae445662204ab2e4738493908151c545c95b09a7a26455052770d788f114f29b2444d0248ab5faa5)
(k 7 9 0x244325fa87ae42e5fa3f67e172fd1faa587905455091721730584c3c5cbf6ce8713d849fa1fb130a57ec767e3f5092136787a9c3f48e8fd52a1d16475150acae4ee2e50efd4c8fd2a5011e2d5538c513540899629722b54afd3561337)))
(br 126
(k 7 10 0x21e89935a788aa533f406ce8721a2e67e878ce80a9c8686111d58c24999a8a59358dd544966ac943eb23345c95b3580cdc237355888131440ab489b25222349aa04c9668175624cd6458933351229c8919aa04c95c87f0bf1b13e3f8ad2fcbc9ba4a531567899d4b17)
(k 6 11 0x45572d51335cc3486ab264a6acd04d5235d4758a6a95a3148eb56124251711a56d6493b259b010cd4750d4050e4749909aa963b099b93d0a384cad0d93915172cd14f5559a28c6752c7452c362ef1))))
(br 59
(br 164
(k 7 10 0x13254b54264f254b148293a26afd4155a514fd62a44488a96a843ce68d0e69906d43aa491a6a916288123c80a1e990813c9528d04c902fd9a98a45e0a9156c244c9563c4879e49121ea98288d0f146a2c990c97e9e2a2a44a9629aa454f111a4cbf4b396e878879bc878feb78bc153ab9)
(k 7 11 0x54b54c50a92648d6a9590e735628b12041e66b0156c24648a284ccdd179abf55a28a78cd4c962a444c901558f12b25bc5445465496b24962efd4e84e952ac88d1b66a3c4fd64a2d8a29c9921ea96aae44255a22d5227c5b9020eab99aaac80aa51a22e811176abc53a2043aa4ab7324114539d5fa78cd522cd))
(k 7 13 0xb92446288d2b5ab0914549652254ad15a4aade3a2b45ba55aa48490c742254f4549592cd09d5c98a2e5aa45486a328ad644a8a7a288d8ab259af922e12b4aae61a2ecc922f2b14f4ad2a90aba4dd2b8bc742dc67458c9146b18bc354a22e84cac8bb258a2725d90945e564cc9bd75091064ac5e3aa56a9212428ca574513a4dd4a4ad174ac7412b80912c94a91752c359af1)))))))
(br 122
(br 106
(br 149
(k 6 11 0x819cc248489576a14cd099928995c909494edab9dc574f22949984882ccc9cacf414445465e88c244c942ed42881444ed66a1c206822060a88c9c6687722d3ab7)
(br 144
(k 7 11 0xb9494ab2ec1e4a5ae8a54c8cd538cd2edda2049929612334b719aa749e475b176274438ee939bc528b74a8b74ed7516574bb12a5cc9d329289d976872dddb4323a9d94116f659193b06d275334313ab70998e9ee8e4fd4148c3d9565dd1c58543aeceddb13)
(k 7 11 0x458a79d84756e7b14e89ceeba9d1da9d8b92551622ced3b89ca633b53a142650a4e8eebb1da29c8cbb6762749521d76cd282538a5999da50491a865a29c112a7a0c8d9a2b64ec2154a53d6d032f053d6e832384c34284ed0edad881177473b6872d42853ced33176adc9c9cc4d3a13a4a9574356ca725aed05da550e53ccd9af9)))
(br 92
(br 124
(k 6 10 0xab42cbd3b053cbd274b50a6693b5d0de5d8a396e614e8bb44d3b0e72149ca766d044748d4345dcb50a28f2d445222ec939ed3a21a61086d049530a049113a48c459b33)
(k 7 12 0x8486d18491425322849146d34436662149192b242365a1766d908c58485b94e8d668992dd3b4108527672868aed252209dad98539a094711350e8f4114789d76431d01d48b21b332b6a79ca1446c25021ecb708142a9c2dd1b0948c14558f6336462124e83dccd2366d24574cd33c86b6454456921eeba9d3349289da0c86861749d3365711))
(br 102
(k 7 11 0xab10d2ad4ec90349493dccd2529d3a244929dcb729d57110814a8bb4e881255568989d256760ee9d43424e814a8814453a6f9984ecec42922ab53be42149b48891d6c50cecbbcac4acef534089d9365dd0c53286a99eca7122b74e84e8ce810f63f90aa12a69da8e5392b5ba4556ed)
(br 100
(k 7 12 0x6d88a649524a5386d3e5da9114e4ae467c889a149da5715768a09db430a73b4859c8ae9db6109a85969fb5b1413b65a8acaea68107729cf229d225fc494e76744c92899286267742aac2862a505fb0d)
(br 98
(k 6 10 0x4444c922ed3e42449f506222729125a85769f21fb414144cbe4a71214e52229d0aeda9a043791611d321324d89945d0cee23a889f33b53a744c89c9e4731025f3b84ea047ca154eab)
(k 7 10 0x2ac368f23095b42a0434896c15029d03da7482a22812acee223152229d4364f3322226c910f248c45024843bc54915582de431d077a4907114ea6456d2b40956868a4aac3aa56818289d9ccab88c244ed2b40a1a245560852769226cbb90d0d2b15650d3a8686750e43133b84a87b89a7444e4295a456eed))))))
(br 132
(br 118
(br 106
(k 6 10 0x2267737029c879dd6e321333b898a5264a99bc8422c6d2bc505128552821cef3b2bd530d145545115050a214a96692f44426ec5548bb4cced0f2b)
(k 7 11 0x2044c95495a1a8b8e64dd5e6108d39902a926e296424ed112a67795a443995e9d92b339135252b3b85798cfd11b2ad3b9ba962e8510207719ea6811564ad4954d0285508485133b0873899495843cee6e8110e25687ada262254e9bc6c4f52b42aad4acd13b9791312f9dcdce62232b09f44889244a94393246c8636153111dc89a1556c5))
(k 7 11 0x92b34c512d62c8c0db4d434ad336762568d256ad578958469b61b3b91b5452877215624de3a2e4ad334669724ed62853142833d9b91b57a962efd12354cab46c558a71de368d13d5294754c7348d1ab92b6222912363655b1454d0245e3644d56ada488895f3d2224b57255b142c4b92a65ad510a57a4e3550e3b96e8d15348a2226cab2de921035357ab65705))
(br 126
(br 87
(k 7 9 0xc9153828718e9337c9bcb3a6e4de3a205f29923623448c7440992f99da9c24480902cd8d8990cda0a04a52028ab246690b379dc5c4ec6290a668cd8bc6e021369d8f922e658da14bb4895b2029bc6c9b856d065f1322e12285648f92158b3b23694a6e8bb3502ed)
(br 66
(br 157
(k 7 12 0x2947ca02c90de4cc4c7ca1a2b6a5338ee22c22c99476b6671debb5714a2e4a50ee99aecdc2c61a296525263a173597ca9c2050e3354e9bbb4649625953d4059a324f92c57212258d95158e84f6b264ae480a82cd23a8aa966f17)
(k 7 13 0x1232942ae8729eb60ed29d222c465438769dd37570ab4889d2ad3717a18b107764a44a4a966f1d1597c9254ce924a51d09b91a3b25ab8acbe51d48d4e8bae44a8a53264a48cf95383baad1b236f9768a1aaca1c6e2e2533349455a9c20343558808c9489cc9b8dc5c38902eda4b344394e8691d14f0526eed4be9313))
(k 7 11 0x13744c9b0b74e98ab918a314ad0ed5698a731769d13a6495b1348889a7446b2480a26ad24a80b153624a54cab8a87382d2445e2b3b1154693b455324ed629d1f28eaa69191d22eb13e676c55c840ab48d24a46e2e912662454e234918b89176ced9a77)))
(br 124
(br 102
(br 118
(k 7 11 0x13b0d23b86344d0a204d557a344dce611ca72ec8c8a74dec2739d91d25680cb50a4dd1b1368157a546aa42505113892b45c7740a748a86f0ee9b9689b888952248d1368157aa4464a9cac77bb93610e690ca779d8658889bcb5394a54517694cf50a91)
(br 83
(k 6 8 0x23491214469470f3114288d224de254751124a9bcac89bcb68e8525cec489594450aab0c94a91a254918c88d244ee25a7535512156772250b1b)
(br 139
(k 7 10 0x223432224444da7a85a1aac2be6e1cc9ba1c6c3b8389dc80a3a9ea14224953493d428a90713ca74ee6fa187f1dc44a7a0a69f274ab3ba166f3b0964b50264a222448d2aa93a76256b281218810af4693a22cf488cb4b213a518814f89d2aca322cf4254c60c281aacb50a214af444a99568d9dd372b)
(k 6 11 0x21cb71dd2759c4b6622ee4f4308926e8f1310e938ef3b0812384ac9b96a144aabd114383aaa4889029d244893b8ab5b84da1c2355259ca3d0d3a772dcdf33))))
(br 118
(k 6 8 0xc50859bc6c27a856a83b8f6a92166f3b10a254854889b956a962c7426f154298a21427632af6a92b4749126c9ba5eaf0ee379154750a4dced5313)
(br 106
(k 7 9 0x1333b1214551a454a2a154212b42cb48d4c8a714e850de9509a99061ac86f98a35521dc3bcc429e773d2768d9771911b3bc4c1de828bcad3aaf08d1430d2a288a62204a19e9552ee572d42846d844eeaa20426c451625a4d44d4e8515e88933969bd52b9)
(br 98
(k 6 10 0x4c90a2a48508b9dd74e6214a98dc74428814e899a2e3bd1c4f51d42b26764749d88a6c4748d42845c45522766f4453ab911d468952362a1733d4750a2e4815486f29c53aa48d91595c5d3aaf)
(k 7 10 0x1332ab174295249d174dae4578b72e45c95ea946853a4445e5ac906f22ca796ae50b050ee22222a86c4cef3345d36504b12ec95adc22e7ba387111b2122eb1378bb8892b5bc5451c45d626f2de9296c15729d)))))
(br 130
(br 87
(k 6 10 0x125226ed49c2e687172861726ad0d5392a6650d1376aec48a8a3b4a789c6c12a54b54a091593d4cde24e6354e2f2b)
(br 136
(k 5 8 0x29445d4a852448a9174da745268a6aaa4429221aa5d5485b94f454eae527)
(k 7 12 0x5895a9b11ab918a56a44569da22ab946aa41c5314d8b18988b46c532dc51686899ed729d15a51c14a4dce515a1c5ca78e8873b4a78983ba2c548ce2a4ee6f22b172c29ea26a75ca1411653ac50a44c7754917102c5102c912545c899dd3ab1045d14ed3baa53649c89a9c95c5c9598aed48845ec240437a46b195a549b1622ad5b44d02a716e2147753a443166210275a088d80aa40f66f256b758a75732d)))
(br 118
(k 7 13 0x1521ecd54350b1b085568810e68d629ab3b1aa1a5453150a48495b152211b214b5531303b9ec9f4287531522285123151a10f2b2252a0d24f8853da441a65a1bd92951369d8629de368d3989b2a72b0ef1326ea1aa61ed538da574528a62823a6f654a8953169b3b4089118a8d2543394e27689a92a13ba155610b3b2bc959214aeee4a44fc8a4fd033d42a85aacd)
(br 102
(k 7 12 0x2e4ab434c93545152b3248d4a98a254a16aca4314d59fa57110852bd926a826d432312346843a14776496f2b948ab355231ab2b88c94559926a86aced1b9493b13f42c6e22a723695a7611b2b9489298a3aa6c911728d95692a162213e812249da568da3446d1b2509b2ae4a852769564857c6c509414f50a2055f2b2224e53d42cedab17)
(k 7 10 0x26c9115ec92822bc2c62b3b8b842a6e5288ae4a0857c562ead192156548a95ccb6821569b2bc8aae62e17211b40d752242cb652454489522acb995cb622c5045d2342a844c8855388508d42c562f3b445724ac2b68f21455111319586d215159dc5d5ed5))))))))))))
(br 124
(br 102
(br 83
(br 125
(br 141
(br 59
(k 6 10 0x75264851314b61e9d11d578a2c3d325498225b0f18b1d4e9749baaea9a8e18a998781ea5602444ed1ab2d4d522730afa2a6a2450f123554065a890469c4913069221c2da355e3ae5b39)
(k 7 12 0x41c0d6399d6d661cb49babc9794117f0125ac1a3a4c354752d89b26a98c1d0a464a4ce5354b52f1d64dc3d2613583c7490c3cc957d4c242ed404c9578c52fc9b30e233f2225787522526474da1269b25a894ac5c968c33060e41d1263))
(br 106
(k 5 7 0x11728e1da918b8b1a46232d1529ca031509d2457e18ca92456f0f)
(br 92
(k 5 8 0x43d0b4318a3acbc4752122f2d3a92d8aafc2be420c67596c1caea5a8a89143e42f5)
(k 7 11 0x89254851d42232daba6496912485eb2f1353264213548b0e5b0721e4b49bc843153242c3eae51cce4844a97e2558b0f97953223212d69ba5e3068f2d83d148ca0e51e2a4a89ba26917a9374fd861eb211ea24ceb19064bd52b1560a3c41e3a41e1e41d1525ef55f846c84474e3474458a11741e5a106f58cd1d821a43184b3bc5418e1ef55b89516e60c55929d))))
(br 117
(br 139
(k 6 10 0x244df3b21a98a148d8c1868915597293132489725b8851d5832d04c91a7724c91218690c5aca8e772dcb24743ad043ba7a910ea49b050b37172608de5ba2313)
(br 135
(k 7 10 0x1111367513af50853d532469522649310196a525d1270d3bae43b9ea98877262f5b588d83b1be86773d68e2364f1dd26c511bac82150d4b4ef1bb592d2e4a087796a768e27d3746d26c10934a86f27e93a6e6d7a9132c22ccdc6ad0ceeb7)
(k 7 10 0x26a771223061a80a148cc44428a0bf4ee4b62225a7725b4f80d1c429269f96b51cef372329a91b429197aa221358da447ace421637019bc2c51e7e4f9473044aadcee2e4489415ccfe2216e774fc5bd1deb1325a4e5ea22301b393921b1d25b010952e60367279194b4a4a5a8521a6ac449cbd67e3550d0c186c748691e1d57301458499d49521a852228cb5488a2a7aafc4350b4290d7ab053f27)))
(br 133
(br 136
(k 6 11 0x1524bd2746d374c92249d0a9f042d166e93c0454841c645f9e53a13e3b89f7acc43ccf42ccdd32488773d53d42c3c4f4f54d522c9)
(k 7 9 0x80ca494bf494a4f3d20260c3449e824889f46d83352323788dd54fd4288dd566a236952331509099d2a0fd315c9dd933b11a2748d4186ac642ecde1e11a3552a6f8088aa3592af26e4bce24cd376089aa7c4f8de9a88b5bce460972c99384e98237c643c9924286337cc61ef5))
(br 131
(br 141
(k 7 9 0x4c922c312a3ab046188d1e460d56a65562e1e48d16b9895594a6b573ba1412c38d563a2434724353878a3a1c6f2360264abcb59863547528e649a43553546abcc612b01474318953547b473b84ac7460ab29112a60d1c4ab262f2d)
(k 7 10 0x6354c4b6862e483326664b62e43d2121e96d0c4e92d5c8c986cccee10664abc87bd6a69b10a9696b889111825bd545bce6668b10a4b51145921192fd2630f3b83bc3e264d46f2dd391114c4ef0f0794ab2666ab))
(br 141
(k 7 11 0x111276899dc9312644cee6f112306aa5925a44cee2fcb949a6c26d261369f1bc4056556d36936086f3b49344c21c9649cdd5e951224684e92a2a66f4cc655e5fb5421e22498af1dced444b21da951da88a1c4c8f293236c20fb11152368f2934db1460876a567e4f9121726093c55c5c60a7d361e4b9304acaac258b996e7655cdc3068e76c4cee85)
(k 7 11 0x306b5cfc632327ad4ca99261eb2f086bd53e3bdae26222c505d3ba74305270d0a9499114b50ab9a1a6c4292298842873214ee6b126594c51cc30a74ee42cc68616e4c6d67726697bd626ab13a5c8992747d235aa152931bd8a0c2b9428234855cc046a973110935c8ed3253ac1b984e8775c9ab432521dd175c9136a99c6aa8e8e2e494a6e55a5455bd4549373b9112a53ec512633941398ee42b56633b))))))
(br 92
(br 125
(br 87
(k 7 10 0x2148d1214550146a6c7aa6a45d372434f8aa64326424546b20e5683899c552d12e49c85ea4bc62c1c8ac5d36810534ad2e45d2b498a2a05364551aa925a9892d9089b3d6822ed4112ba892db2cc4a216e49cac9b80887a032d45420d6e33c850295)
(br 77
(k 7 10 0x13f8883fcac18cfe2a09f474fe3624c80a1496a2b672cf4787a1c8d94531496d1c4e98b2f8883cd02a3c55ea9723a324a2c3e22485ea43d1d102bb165408eb2b22e5b0707f8a8aacb50a4b496c5496d552717)
(k 7 12 0x4444acb496a42f517e596567a8f3a7c54324652fd072428b8884aa4d0f06549c863a26e1c4c195a4c4ad93118a91545c42c1c8a87388a2c41cd2959692b22228f5195c54ae8a0c452f210c18a8932de1f2d7aa748396e17e870ca4751741d3f5fa2c5052b2997e2569bc5495bad2d32a5c9aa2a6aa3e22455170ea0ea4ac7443b14d619d1f2b21e88899d162a21f339686f16e6312e3396f558e99526a9)))
(br 139
(br 77
(k 7 13 0x488ea1aa91409948d21f3b16b958d583cb4114991d48da39312e90d3f5024ad0796a144bd024b60eaf122978914add61492f8fe3bcac3b90d456934387a4c4553d14d5262b0f3290121a75a09070ff2b96c4415e538aaaac9)
(k 6 10 0x2968795746dd6932dc87abc2161e2ae677baac44556579112dc75a427eaacaf3bc4c3565a4447ea1464cb5562648d23a8692b96a555f070914593222a8b4e888c54d54b88aa6526bf))
(br 76
(br 131
(k 6 9 0x131445515a44d6924855e13da3c85ea8d17687843ed69b23699aec9e26c8f11e419376b959632d72b12b1d4591b4ac8eaac87dacef2d)
(br 137
(k 6 9 0x1670515dcfc9d95f4f1ee9b10f21f21278eb445154867ef51ee29ef55b92e4787aadd063dd372b156578915b8b74dc1d5365bd1dd62ac2ea8eaf2de1e26cab445ee77)
(k 7 10 0x44451d373b89395c6c2575125721a0851ecb2b0af1dea34f8abcc4dc49caea24b48aafd3788bdc5b8b71ee779591124ef55fc2c5b87b9de5605d4990a873dc1fe8e7b9dc438ee24d6b7bcad36242f5136456221fd267aa047b9dd7f0f)))
(br 69
(k 7 11 0x10132480c344366e44493a9f1516e2dc9775c365622b2f49d36f30b795879cdcbf08540a6c4b602a884990285a0cae1a25a9dc062a2fc23e673788bdc21aa79ee77958f5222a95fc2c8e90a103217a9274ce22474356434b0b78e901476874f0ab2d69b9589d0ea9b5dcce5b07)
(br 62
(k 7 12 0x23c7726a3dd1b3bc4c75a363ac579270f86849a5b0f44c41c35ef2b1e63ce2285a1ebf085abc8f1de6e28a9ab24650ab878b74899277898216b757a0c968ab24c40ade1a2e8ab7b9dc326227b8934551175a268f9589d1924a91aaf25a444778789ac4d92ab83ccc7b8af7985252d95bdc57bce2a23cbf0933261a8abce362fe162bc96c6e0e3253b095d262a9a9dc64abe274f)
(br 153
(br 48
(k 7 12 0xb72bc9321e7baac4ad2a24c43d272b4ea0c2acb72445796e9d3bc4c55810d41cad5e5d9572d4a820c7b578851d47b5dcb53b07095c3682257079691564952226f71930755a3c4364e28f552830d7981ee8e778984fdea46e5687143a09de1e44c2574149842d05030d7b87ab2494898a049e21a81958ab3bcb60e9b)
(k 6 8 0x24e7991d445ee3dcf515248896b053a7787a6c3dc9dd3cf54789fbd4af4d8b716f4712286c3ca18eb47bdcef1307ac86d22bc4aaac57a227aa6e1e122ab2227aa6d92222af2529b3244dd1e5b07))
(k 6 8 0xf717e0ee9b136bf75c6c4ec2c93a22969ea3bc3c9fa4e4ecafa78811d4af4d887c84a7c9dea28eeb43c94bdcef13)))))))
(br 95
(br 84
(br 136
(k 7 10 0x1370f21e95827e8a8722c22907a28f362a3c9b5b0ea8d90720f1d1464dc3c98bce8a7122a46d8a21f2d1f71b1d685a0f27a2c0442d0f13261bce8a11e4d1e74130e6a3b4c38a84087b3ea7c85a5c3cd8676a1c456167ba2c79a3d8b37)
(k 6 9 0x1db5321f4546c43ec27690b4569642e6a28b0d43de7370de23e8e18a531f745409db01061c05e6405f63ecf38792b43c20e8dcd6b680bec46d0780887a64c39bbccb72d))
(br 81
(k 7 11 0x9b0c38dc1c41d8643d074dd32f321a7993785840bb61e8b8619da8b994a39da753565a690ea20c714084f916651d487b55221c47993f374fd331112b3ce1e930206528acdc9cc9e161332149cc383893a045553f4093e993b61ef5)
(k 7 11 0x23c9a9923a8d9079095b968831118c9c424df6769968a264126584ef4387bb43ba1e46c71a3bee2a21e76cec87a4c8388387cb4a09da134717dc45aa42c49d1707083769330f7aa7438902488fb87887bede61c47dc3cf38a92d2160ef2d8ba441c5f70f6a890bec7dbcc18c777dc3dea4448e911959e68f1264de2255126524ee2762243c8329ef340c547d92149e0e20e1642de61fc9d87bd532b7)))
(br 98
(br 87
(br 125
(k 6 10 0x4492b2109523643371354983c91238a4d52202870ce934a935202ed24d1b1b121b592688a74a294527622223451e7358d87b10ef319e2a5544189533d043d8ce41a364281)
(k 7 12 0x1f4c385cdc3ccee22a1de36f310288881a0c3cfa20c41bcd861030f26e2f2b22e809174f889204d64dd0651c3ea046f13626d3e55893a6d02ed87c4c468c339821f314e53337a6a95235561213092138a233323b174e82ae668b986950f3999018ba6c80a4233a350307))
(br 85
(k 7 11 0x55c4ed324eced9c88b85ba0a04ed4fc3c22e8ad3e9220487bb5359dbdc27715445ee8f09587949042ce4ef433ae2e20285445ee9b095bdc27dee8f0f745dda40a6d0a05b4dbde2213f377ac4c61a72879594d63a1030f7a8f709b99c3e2307)
(k 7 13 0x23c933d40a29b23d2a2369b2568f8087ba1e9f9b90112b8abcc1db014dc3c4de2a46d150ce8ec862e12a9b3ce1e4ac8b94195c6c958ee474cb3780bed261371c465499130cb374052efb137459470712b3892b8088b04b7dac661a5c879e69327e6e7708187893d160289a6c9ba0e4cd4179a3e22a9)))
(br 77
(br 87
(k 7 13 0x13a40933272022052b170b5c6e8e20427ed65793c4c88a1a51c3cc9e664c880c9e9ef308187899c3de6234455e68091b4aa0440cbd2e2748084b4ac6e2efb0a93d81c4de952a4c95583793a593251a4b425af53553a4a92d13ac93e864bd486a5a9530ccc80993171063d4e243d214abed021c444a54878a9cad0224296cad0f559aa5908921e96ca5026abcc144794b5024d4816aaed3307)
(br 93
(k 7 10 0x88a032705ad032b50d1b76c3c88a1e3b65650c8f89bdc44cee0c241d82772550e0b311184484ee3d682446327108ca5b4746cee913a8fb11b7d9ee0c2c10ba71879dd2641d1b43c898ed87cec87a1a851f693115354f31110d7b9f61dc852561e1f65b83cb5029d)
(k 7 11 0x40c1c93843a061e3248183bd4799137b8869aa951f68396e5a45c455aaf7498454fa1ac6d0d14749d07a2994d58888aa02f3266f712a44d030f2024acb4454b292ce2156021e4514aa4d82a9077898c91da64d0e1e21420692c110152442b24ef43226eb8b9172222450b13276499011da9ac4d0ac17b8408ef2d09640a1440bd47a8754295244522c310a7a8ee266774ab260eab)))
(br 71
(br 91
(k 7 12 0x101222549332b080cb61a3b52d8abdc4344b5520b7494b4f54cc54548f54cc4656f304744abce9e8b12a990a9328aa6a88b1dd2b339686ad2c4e8f35485da75ab338889d25a997ac1c48982808a7b04329ea4aa463219448b562220f2d0cb1120ef5909334de2a3d5114ddd6fb13255a7e1544e952650bb4eb56221654a52264badeb13)
(k 7 11 0x2373744c999867ac1c41e5a11533bed26a90ee0f59bb262622ac91933b11564bac454fa76a764351522b3b64cac409da1339d9e4910fa8564c4dee3d5130651d65a429137ad3c8d84a9353ec4e66c90814052a205114c896a151148b0e0eab12a48932456763b49989834a548b22225b2b4cd02c322299838ed1db134f9151116ac4c4baae22a28a938da2677a3bec4b443becee4b43cc7b1145c1d3abb))
(br 87
(br 125
(k 7 13 0x8d2ca80a6a76a1c80a324dd1744a4c878672ecf39086d43ca887741ecb218d88ba4ce21218bc6c7692737809cc2dc7149a744cc83d14137249de8b018d91b4dca2cae2a224f50ee0ce428f34595c04aba6e7a93f2cb2ba2cc61e16f5b5556753c80cdd1706b19e8a8acac8d8bb5b9e6554bb339dc54e1ef5266516b6b2c1e4281)
(br 131
(k 7 11 0x96772566b12d8081de42ab3ccbb4cd3c558559bce23cc3569a51e5a46cab9aa1b2b3085d9dc2742494661959768340ccc408484df1b8e91d204186a240cb65646e031712d3491b08390a5ad5a388707790a666a1e680b54ab3791b3f52d2aa96c8496c0502c3)
(k 7 10 0x133409870b05bccc40b0d0610d40ccc40b0c42d0d455024568e77798812dc1dd021dd6f331029916e3555740c5e1f2b24e404de26e8ba24a0bd477409171767709096656809ac40a0d6e06b2adea3ba043b9bc5d956b723228941536424a6020ce7740bb61f13)))
(br 91
(k 7 12 0x759e72b023a453afb09d266a322e4280917106fb48c1c15713758fb8a84c4f65da74ab87889c3c22e811c61eab9c84cd03138687590d79cac07b0f3cc87a4487aed3afb0489769d7d8872250d99a9f07969dc43c8aa1af39588aa04d509c9de1e53e2a8c8713063a9d7da4c1db2b8792b858ab0559be1f4115699242ed89890d3e0e2428a9372727728e206924787a75f6f5)
(br 93
(k 6 11 0xed077618773d5db131ee1daf70418a73b76c3cee1ee4b87b3bbb62621c8b838409dc4b5029710a870608e31b43cee937da7487810335619da7789830dea5f0619982165a81619de0eab)
(k 7 11 0x40a6e2053330e2683bd411b258defb41e5a22c8a8997d9012448b83cb58622cc31173a91b80833c643993a7760bed26a903f7b8792161e618404eef710a1db0f48533133408eb38d24ee504ed10238ccdeac9898851ea6f0ea4b60277236968779992d8bb260eab))))))))))
(br 98
(br 87
(br 126
(k 7 10 0x1034f09da7b2616103311631987a9c9d9d68593b16242c6c58883409930b07746506eb53cdc2e481275924f84aa042ad2a40ac63251c649db3725c4e9571710a9f44864a8e97102a745d371314e4c50a0e2589cc18d1b58a163a22424d56710999bd56b10a733a0672484428819cc4c58c759307)
(br 84
(br 131
(k 5 9 0x233334dbcd0128261cac809018ec6c4f44ac74cf2113aa683ece531828a0cacfb9e91b3ee3b0f)
(k 7 12 0x80bac2562a8e8814953af30fa4aa7a4ec3c1731787895d1ca7c9de69b202237017585890b3787887c64858631de374f79a9c7692b26e02514d529d0f3388926d3f1309f76a3a27d2f13e979da8ec6c4fcdc7685d0774393eeda29378ec3ce628a7d0ce4dd3f3d1218093b26e90d161eed4084dd7488a431d5c8b5974934445153e79a053afb))
(br 78
(br 64
(k 7 10 0x9f20e88bcd0f0a78991b7988549e1e7913e1761e20cfb10f39a4ea779c64c922683a2e41cb68d913514f514e8bcc61f3922e5387b7d8c98388ccc48394f456a837c4c1aa6fa0c1c75a9c5765e24e0e27cf6fb7ac844dd061e74f4d8f5898c943cf35387b3cdf715)
(k 7 12 0x23a7911d3c85344b24448899f7451f71564c44a090f9890f3acd513e5db590545479d46b24548ba2aeb0779bc3c21c7b1bd064fc4c8791d90c1e8e8888cc4c3ae43251073eceb45e431d146879d63ae4288c55926107d85a2e45c22f0f299453ae36455e6779589f20e261eb0b0eeeb5391d3cc4986f1dd570f12646c860e45ceb0ee6f4447a9514853983a4df671))
(br 138
(k 7 11 0x14e419366d12b369014add6499f44759285055a7cfa2369b27c4da04da1f66d27a8ebaca30fa23a7f7da7d0ab11624083cc674095653d726110279a6889a567dac45597261156798ea5410a4f8eb2ae9e779592545c649e74f4d88326e264dc75a273906d16e163cdd74f5381dcf59b9cc4dc90d3cdab912a3fa05f68d)
(k 7 10 0x42c40c1ca303b94f2546828e0eb18e9db1b21689838a3440cf62e2c63aeb0712c42354e819e81dd92b18e937102fb76c3c4a9013243399276cc41f677aec74f546820c4b99d03190fba2b249519241dea8d0c94b92a216899f6972027346ae4db21)))))
(br 122
(br 96
(k 6 8 0x8f44c40c551d21eab23a10f36a6c8aa42a740ae443e728aa3a474fb21e798f3759194fa9cba43c43cf353c642732753c15029d)
(br 78
(k 7 11 0x4fc9c45933072262561f66e778784cc742067239c3e0eab2a24551d308fb5062244c2bb1d49c1c4bbed0f90ae43c9192628cc3d394543ae8f2130837c3c8abcc859f643de69f38890a7d19888eb1f689ce49c9f69f03cc9e328a84f9cc9b2324b9088b2ac1f47326e5e8312e730f0738c9191e64e43e728abcd02a7)
(k 6 9 0x10f10f3ace240a9c43d1d07387bb44e60e87a354e11a8ec1c469391cddb0f558a711a2354eb936c84102792143ad1e116f33ad028d5391343d560879f7118ea1455502539b4408a736a357315)))
(br 136
(br 84
(k 7 12 0x14e83a360a238d15f67323c8ca744764241d19a2883a33453ec4c43c92bce8a21e5b5e7453e93a768f343e6246d212024fd16262ac90c6c1450a3e8cb452763a9b1aa8da2626e7dd1449e8a8a9f53e45493d160226f4d7987da0e798cb3720eab26e4ad377dc6e3ac31e68790236883a2c9711730e0e930ea9b3ecca4548dd1495a3b211f65386d175370faa8510e24f503210fa4ed1682b9)
(k 7 10 0xb908553842bed6214f1d2c53629cab0fa194da20ca742ac58621e7b9f71d14e215366d5cc54236c9538a7898ab1e622a6964a9d3620e7da4c9b5041dc921a62a9088f13645d0ca8c5c45a1c9318b25729d))
(br 73
(br 117
(k 7 9 0x609fa2564acee7120ac14eae4ab13621e47636799dc476028f9591945d0f4043291b4bc3bcdce61c53b1d7daa44566e5254f1dd378d88aa0a8ca2e4e4f44755319236fb2e6476323ce7b37878c12ac3067a8a9fa811524f4fd60ae62ea7)
(br 92
(k 7 9 0x11b256a7c542031d5484dc75820a98ec5e424dd1712b324f34ed3e2afb1163f50a26d821dd3a2744f54e475f65d54c3c608fd429510e7210e6c14e88da425d28a2da4e87a431d5491d0c18ea744ec8464bf6cb07)
(k 7 10 0x8b42a9c46e1e83838c85f63cd1e4eaa43b91d8388aa6436a3ac11f68ba0e2051d1fb3187a154e24ef341c1768a4e9457689d9883cb063b0f54a6c46cf24289bc844863b1b5482563a369fa42a9c514ea8091b8eaa60ec3)))
(br 66
(br 157
(k 7 12 0x1923ac9b2e51b2507d85a273526e27df6478fb23c405d6a7a78eb11ab93b879b043e91b0132537151ee1528f29e4e1e62e1832987858bacc311eb98acf480913588f73ad13608a714e9b14e47aa42e5363ec5ca7239c3d4e7711e515f626e1e9fa3843ceeab0fb4fac5931d0a98988ea9c2054e5591d54a6e1eed0b94791743d3626f1716240c2c20536205730f538a7103171124da7e26fd)
(br 171
(k 7 10 0x8dc3c22c3bc6d4f0704e5630f53bec4953d8593d15258c760e42c5594f077eb0c42e4a45d0f9e843d56c18e90b14f0f23a64c1dfab90c19293a15653c3d350ab60885a9e0325ae8c11e69ca9d0f1f653c5e7a4dd2b3ec54c8b45e7a304879cd393ba9e3a192ab2168ba9dfaeb)
(k 7 11 0x11b45464c75d61394acacc31862569527cfa8f8988e9d71722e47656182ed13a8189bdd36ab13d759861394fc4cfa1d72b097272a33193f1301cd929f9c861a5c43d0e9f8abee3ab111b87858c3df68988ec54fd618fd474589033d0ab304fa2648139a7277759150c18e9fb1b45c6089d3f503130c1769454c5030f4da9c192712045a63a29cab469132ad92b18a88e9a48d27a81608811564db25fab9)))
(br 59
(br 157
(br 84
(k 6 9 0xf73ec399db0f13a46de67b88dc74ed87a6c5f9159ba56455e6515217d9eec31e623a9b7b89b87ae4a6a7a455e61ef158094722c798dea72ae1e11f3751e3aeb)
(k 7 12 0x7bb0ceb1861ee9b7e846a6d82b1079a367930464a763a1e6996187e83991a5d2062a20446c818aa3672793041ce3a1ce1e43d1579a75d6a711d13653c3c53936c97e89b29d8242d1743c30b253a0c9859e74f21629e1e731563cc8f4dbde2ab9))
(k 7 10 0x8d956588ab7e8714e82754f1b1e67ba1e9b60c74559324086d589fac30e64c9027e982474204e70f4e83e9e48e992fd304879929d55bac29e64ac4da3acf743cc94e864c2c8ebdc4dc3dfa46c4d92b75c5c7bc3d82b9))
(k 7 9 0x4951d0f7478f74d8234da4ea6d721929b464236794dc048153c5427c8ba06264d8879929b5c90b45d0f1173c90b45d3c44d0298a6c2c30f3090f40c654efd13e4095613f134753a102a711a40a6d72c1)))))))
(br 106
(br 92
(br 84
(br 150
(k 7 10 0x5da6c1b6828aa2f2b1334d91145d2229e875da56fb2967d93622e610774994e1dd174d9d68e24cab23c911265593675958fb12a1dd260ee754db0c90a2d77071ee8b82e7559dcf54e09543cadf62147d8611d6d624cab269be0f0f)
(k 7 10 0x11522b5d9d8aac85254555e456226d2168b83ac860e41c42a9e1e266f714f0b14e1d5371724288c1c24d4f0f2ecf4878914d6a214e117278390b41e9f5714f3b908a14ee2a8d1e68791ba0a2241c8dbcc83c3c47936222499d55610f3acee614acaea30d))
(br 72
(k 7 10 0xa72541e7275398c8291343c95a0f1b2564ac5398c8b83c9e027d222444a26d04da0ec329d4209b32d74da2845392eaf14f3b20ef546c844acf70a73abee2226c41cdcbf16e55cac26d0a4a542fb8b8771364ac5c22e9622e228bd8c42a4e254ab30cac90a22bb8389922c5d8ef2b0de4c86f45c1cbf3ec3793d3d47742a9e1f2d)
(br 66
(k 7 11 0x27a4d9944067b050de4089ecee028d0f3318ee469699e9352d28186a848b91b3dc9bc5c88a2efb41e8e0ab284c647c1ca0a2a8bbdc45d4288bae56222fb0c240a23075d9070eeab0ee55a8422c819e88b83981505517aa9e1f2d)
(k 7 9 0x2fd073d5023d52ea710796a22177077aa6c4d92a4ad074055d4c90f133079694f4ad074a439c051aaf25a508930934d516a1256af3e89da2296a9c9da5a88a6ca7a5629ea74692b4c853d1af34dabcdb15))))
(br 95
(k 7 11 0x839b424c87cb64e9107d8d86d90a2a24441d4e6d96b0c43e5a49c28e76ed2ed0790bd41f54627d2141c5189bbde8a90b0cf53c81865b0f0f745d0796b0c88a168792d8393f2748a8441d0f9690f0fb0749853cb525889421e646d215da0450a2e888bb83c9d3608b51cf32ee43070b79c9770b0f35386149d391651649e1614f3114e50cb5f624222e4e71132835dc3dea9d)
(br 97
(br 84
(k 7 10 0x25b450fb41e5b3115e20f2d3b4ee9110d75828e730d122ed8989bc54a29458abb52d7d945093969d4f32460ea1076a5b1ba38918b8a3a4f2d12b0d7990d0da99c4428511a1c5c768ee8889150c4dee1b4910955dcb60e9b11242844c96c1e8f453a89692d8dd14969b48dbad3e22a6d4344de367d8fb83cb5e6242889b449e168ba0f3d1177d86383cb48dbb522a7)
(k 7 11 0x2367d0a714eaf3d4db2106d53c548a8429f6a714e818b845d4e8511753a460f2d15e5191622ceb28cfa174ed1da28ceb3ec54f224e95bac2dc1d170eb4f8fb41d4541c442d9461e64fa9dd7150fb42d179ea5a0778994e5b28c3d54eeb86ce50a4e48394f212168ba262370124f11a29f42e8a73dcfb888a72560f2d1f689bb522a1))
(br 93
(k 7 11 0x13b0b133070ed21a245db115492128b110ee914ec4c909273ec4fa431325a90c1d3af510a41c76c4d220b74e93276c4c4c521a6a1a969330757876c8485a1e89896a630f7d830cb4505172183a75ea951f6899137b9214b60e4b489bddda12596c9cfb25a86a22f7048a565a88c1c36a1a1ef1112290ceddb13548a3a367aa26fb0389023cbb626f723645c1d3a9b)
(br 84
(k 6 7 0x3ee1ea11421bd4eeb10744e1e20e3bc3d2aaf1d6839f641c959d71147888bad4e2843d95e3bbb62691)
(br 78
(k 7 10 0x52d2748489ce44452175a3c41cfb7a95e3ec272fb7a9d64547dce6267750843911458ee4b4e6eb102204de28efb28f1325bd54f0f1424ae0e7d92142cfb057ce52b0f1f6eb24228673133b87dc4449e570b24f0709cc15ea1dc6350c4d1e43d0b44ca38f58790f39bac758f585c9d4e91)
(k 6 8 0x28cf525687bac20e2683abc1dcfa41d135783ec55d67910f7a9d693876c841f5eb39898eb3ec29e4f071393e95d76c4cc64ac4e61ef52731307d9cbacee91)))))))
(br 92
(br 122
(br 78
(br 135
(k 7 11 0x7b20eba611364390626cf7271f621c8353c548984849196a9e7e731063d94743aec1069321a2ea1c89a0e6f99883945544ba932dc8ea2b477da542a32b8689b24c50549545266121a5151d4b4babb999371d713538969cd32771053487d9ec82a824c8ea6139907177591821c4ea46dac60ade1a8b)
(br 121
(k 6 8 0x9795c351120a4151d8395188c9c958979b92b50e4e3ec39d041ee965dd1c4deca4c94324cbb5d83c842665ea192751d252665623cbf29e9e2229751df715)
(k 7 11 0xbf29c8aa2286cac5385b94f3f18c488ea77a38b795c4c9385ad7f275d85ba228f20c4b96f1595c2c22d76436568e82846f04b3a986832b11653d831d9682e845d2d438ed7413c4cc9e9bae86f266974713349899a3aee43071474ae2216960c765a41c2dc8b20ea7a6e638e9775d0a8cae22979092b4444ba3b370e2585428887560d1e2afb)))
(br 66
(k 7 11 0x4f50f13d3a93642d4e435d626653c3428f6999c761ec10f3222eb0a1205364bd4f0f9e9110998994f0f15950982fb8e8c12861a3ec8121aa146c54868509591fd83157d82acef2b1414c9169b040a1d365448157bec9d8c1b59475ac8b2824bd6bc0a06b64fc8b27e4bc9a817da9e1e1861bc61a0cac60c74558fb5388b5dc3e0f2d)
(k 7 11 0x20f2d2848686496ea136c5483a1675a1e8e85d8b77dc3c309164a5517dc1e5a9111d21f2d30896aecc33a91d4362a22af305dcb4ba10e3bcce1b0f22afb44c8e82ed465b074db041ce1e28f4b13673838a125caf1e6a74344c8977d9ce2a0fb39c3c39a2652c7383c85228d)))
(br 126
(br 66
(br 131
(k 6 11 0x44c171a7c1636263058992d8ba4461846e0a96b0cee45aec54c969dc8ba28770eea722e0b0f0c24891b0965597645d5cb4ab32d58c7444e664f62ec9)
(br 137
(k 6 10 0x2c453a045791e2448153d3c45d56651026486124430922813267e474c98ba6c30855a34e24890f2ed020c2ab6483262a8eccd254d4b5a16a3cc55e194a89628ad5420d62a89228d22e92b267677)
(k 7 10 0x29c9b28e9b9dcc9129b88a64d99214758a0c58b266f1709723d9245c5562e53cee9153c2c22ac94782aa91a1c5d36f715e16b51cee9922d174d93d2628122c4be7629829ced1b3bcdc989024ee7a09645cec399599daacee4ed2d4dd0d4f0f)))
(br 74
(k 7 10 0x932bc8f085a0c4ee2b0f9b9dc176ab274494c35dcecee21e5d9227757c4c2462e24c436667745e1e5552d25a2ee7677117a1a4dee9b0ab3b91d4984d8ab28f1b969dc60a1e9329e4762eaf3988b1228e9dc8ea4e9624c22e9e9914596ccc9aa664989b2c5330ef1b96b0d7707)
(k 7 12 0xab27a9b1928983ba44c985864a3a7383cd426e2e89858b261626cb17bc945784ba469e20e6720c4989b3ba44e70509b60853a2cc19d88309b86c4d4f57c548784ca0c91049c1d16bb329920454685b9dc9332a4432c744b5eebb24258b264a0694dcec87a4c3061e8d0f744e422bd62c98a8a59770721e4750f2ee0e8b11753e16878a3cc41ce634989893048cb6367311796d2cbb839de0a9d)))
(br 130
(br 78
(br 150
(k 7 10 0x12b41d0f0bf87a56eb133839d61761f311177d8bb45e0e43c4ac5e629117e26cbf7591b22c429773345e0e2ed1d0bb42d1c4bd2b2daddf6b12b65068695893a2e5bcad0f7591d2668ed3df605b3a96e37dac2ecea4b05dc6eb229e8e3796e6323a4769e24ea79d4c2235162d65d29e7537a4e0ec1)
(k 7 11 0x1634517693a1e75b04588589225dc1ceb0e70f3b84acbb7d93345d0f3bac62b491168a9523090f48820e56eb43c45e3afb28a4a63a8786f08d2fa2e4f0760a4c1d63eac453e4e91a28266778984d8ee3ed3e567dac62aaf))
(br 70
(k 7 9 0xfb0fe758b1a4d3c43cfb11653c1e022aca758cb422ca77585d116738390121df69110f3ad278090720e7dc05155788dc042be02fb43e5aa90fb0752f91f074990f41d5626c4dbac498b6459564dc1c4dbee5ac1)
(k 7 10 0x1f55f0120e3b9070fb4f3ed5e9110d475072669b49b044069e3b8a7abe5615e42ac4c18ec5493a822665d95857cac8792e9392b8ba6dd645c8092260d34205012c50a4c50154922877d86129f01039b48c221cc924ac443c87cc4c21250f80aa43aa020ee874db0430d0e2ecee53c30a525d57a460f2d)))
(br 134
(br 78
(br 100
(k 5 7 0x4949513626d424ad1326c7ba1e7758d14565e64d887d656315)
(k 7 11 0x43e2a4556243c8abcd828d0499d6a2176499d68a236751bc7b9d687a4cc22dc7b9d65161e9360d04254ba3ad0f3a8759d6823acbb0952ec3d8243cbb1d683a1e5dd64b758cb4ae91729e5a92a8a43d2d1179592f79a1f1528a96a2e12d3ba154e5dac8184ef0f127959770707bccceb43cc29b092da6668792f43e2af34988ac3c4ae2af35ba843dd073ce8a51475508428eaeb2ee5b11))
(br 96
(k 6 9 0x5ba844d4930fab750cac43cf39b8b74d6264d46f2dc4ccba46a4c4996e9aa865677049aeea22369330cbb50c1c4089d9448aa341761e83cb4ee20f2d235269b)
(k 7 12 0x1dc3b841ac5ee2c5d72b26c509025656287977070615095e2851e20287cdc928b1998bb4069f133b83cc79d3d1780abc9686125a6d3b86d1855eb10b714485b48874d49330a865640485185371510743e5a579074992d10796a1e41d2651a08899dc1b51e514934d4b73b88bc56b2514b7a0caca2c1d4213550c4c4d626771421246d3ad1e25b570bb4543c46bacef2b26e02a9)))
(br 100
(k 7 11 0xfb1f7134ac1dcaf3688b1ddd74f07b11e6924c1dd3623d26619d8692269ba56a79855f2110f46d4e45c47a2ca79b88baca319589b0ebb2cadf71107b9d73744cee4dca79e87da1c459477dd94f79587711e899f6850fb29ed2f3a788b4da843cceb45cf71177b9de5624a778990f45d2b1d74f44d3626caf26695addf6b1)
(br 80
(k 7 11 0xee4dc4cfb29e8b94e7d8eb26dee75162469267b849bdceb2b22e0fe5bc5ca4875b485f98ec3477dc7422dee51df6bb1265b9131371729c8e137177bc3c9ea562dc92a5747b2875c95ee4bc6d0a71de8e4996f331ee3b94e5bbae9ef3)
(k 7 13 0x12b7ba1e77378832ec9b21e759de8e0e70f5b85f860bdd766f1765fd1e761f67121e2576b2eed21ef2bb293b7dc85264ac7b9e622d178790f45e569b0f392a2e4cafc9fa569bbee22650f343d479d87bd1e420df3b2bd6243c379273b60a3411f2b758fb4ae1e11d3fbec5466e7da570f21e0c656eb8891d2ec14cb73fcac5f8b795bac9597f0f22e2ec5ba387594e2243d6efb588a396f330fb23c3d832d)))))))
(br 96
(br 122
(br 78
(br 83
(k 7 10 0x13f1d23aa3c4c89a8e9b83ac652197bec4f82fe0b279cc2c4e54790a3b0710e22cd23783787d41bec42a4eeb26e8e4ccb5c9c75c4e0a20a96ce41f50644d3618cdf2714522699d66331513f96a15030f0ee3a92745502116b710641d3753d168126887a671920e56d3787cb487a0f2111620d3f27b59272428ca5b3724f4f22a93c2c97915a392d9bbecc6f3)
(br 95
(k 6 8 0x1473cc9ca4e5d93b083a1aeddb0f0b5aec5da3b4b45c1c8788b978b5a2d41938b71be4b0b12ea3896c75218390702ea2e3b2f22a9cc3d6efb)
(k 7 10 0x4dd1341c879478981dcea8b838a39d483a4df6bb08b5060e4e52d2429c90796a05f6b7137419471743eadc3bbb6261567d0ba8b83883a4c18cfe3d8899a4155265d3baddf6a1095ade168994711334addf624cb7126bb83a3c12abb7993f0f324e6676aee1e2045d9023bbb62643df6204ab0fb49aee0e9b)))
(br 74
(k 7 13 0x5bcb422a4e4f33264f0b44d070c98590b7992d83cdd4e73115539153e8f33ec4cd464dd4f0f41e5a8122649c5b9f61627c8aadc96a3a9ba9df62431d2567da672d83a3c6184b4c321e89a4e8393733409844dd1326d0264987155196e13e455930b3cc4d95b3589b40c3c8790f1029f93bad4f0d)
(k 7 11 0x8aa842ad430f089a0e8f21e8ca26815189398c85a26839cc5155d59632815391341d0f5590744c96c3d151923267a49dda16176c3c53bce2b0d11643e2aab509f48689f30ced5089f3ed0747875cdd131370f41d5641c1b49f206172713e7d87da2c8199c548683cd164353e40c9e1689bac55826e670d24eed0539f89b2d40c3d4e85)))
(br 118
(br 137
(k 7 11 0x87a6c25715495369d034a7c87aad360814dc3d4e85146559522ec43a2e2ac87aa5ee851ee23a87bdd56176f710b0f549dd3613a772154f3b02ad0a4bd1495a8e2acef153e8a78eef76189f4d8bb29cc31ee9b10e4daa42ea1a2ac55b0dee779d90d0eb550772669b5a5ef254d43292725ca93e83b91e4352d353a88693f0f2d647bdd0b451520b6856188521e7721e9f4d87514e6321e773ec56e6a1)
(k 7 11 0x3a91b42a4ea7276bf03b9769d8a90a274650a4c345da7686526571517653a164e9b055cae3a618456571d4797e4746192b8ea841770d4564e22b2b8ed243b8bb86a1e8ba573b4dbdc508429dd4e0a98b9cc8f22e53a4a9d4d91b13750c5586fb))
(br 126
(k 7 10 0xfb1313eeb23675afc839d60ef3b89a6c539362fc92a6dee29cbb45e0e455251923dc5d9dd364554f3b899194148e9924f864adc9b2fe972517e47482d1d4e7375a749b9ee26cbb8385891b5dc1d86204b7186bb0f74d9865392530d773b8982268ba04e6a7758a730c7ba6c45d4e9bbac5da2e28cbb61c1d2695)
(br 130
(br 150
(k 7 9 0xbf29c4e853a74d22450f42a6c478ab4d93a1374f4ac23d168bc1c1269d4dbed2b1d1f612637aa3451276311b3b9268783b0c5f94749d174d8b710692a6c93afc8da2e8784d93a9d3a26c7d893a1e9fa6d4e8511d539dd2aeb)
(k 6 10 0x30e0f1d18675a3c0f341e36878e98624a9d21a8ed844ed3ca2a3b3d75a9c24e5da74a720e53883a553a8721e83a2e46d0f41d174ea6e3a23b07618811069d1454ebec93a3c4ea6c8ea9dd693))
(br 134
(br 74
(k 7 10 0xa71254ce56f743c8dc1c14ca7508bb43cee16ea1276773ec4c1f67641c9da66f743e3a2050a43c43d4f1d49a6c7991326dee5160e4ac8dcdc1f65b07276f73b82ecd5422669b11b8e9770749b0c53d1d1029b5382991e53add4213e2e8de40a9c4790240552b73b88ea9c4747d47cac1178eaa65615253bcc839b9dc29f1b53a6d26eb)
(k 6 8 0xbb3243490a5ae8b0f050cae4a42895c94c94dc746494520453b26760fab7136c950c4c54a4e2564da4c95ade4a26c40a9d0aeb))
(k 6 10 0x12b2fc79a36a71766493353ca7799434ae1e14f4f3dc45e870f22e14358666879de8efb8ea6c26d921928f1f411a77a388d7b9929b09b64a9e76494a71529b28e5b9f54313))))))
(br 100
(br 78
(br 87
(k 7 9 0x1452263bc9445d251d68ba0e5610fac9d6778983f94c8323a34913495372a9ddf7152264291320e93a267d829174acfb44e2a44c89c3c828fb8aa4af341cee9b10b3ccee22f21444a12062a2367d93651a060aa7)
(br 117
(k 6 9 0x7da8493a2a889429b1421dc8aa27174daac1431544cee040a1c299fca58aa7750c55f644c30a223ed43150fa48c151eb7)
(k 7 11 0x8394f051ee83939455f63ec955d90722afb5885dbec7d9075da3c7d92d83a544a9f64160ea748c74588bb21ab12445da3c2ad6ea73b8ab10e3baeca79d8589f62229c5b9f45597690bb458c55431309dbb6262562e5388544d1d8391d515051e67dc54fd07dc54ef1358892a664b69e82c9c76853a492a4cc3bbb6270f20a1de260ef478ebec7dc1d769b)))
(br 74
(k 6 8 0xb13ac4348f50bd52103b5569b8a9ea790a18e8fb44d0f768734b5623d4589178ac7489bb5568510a2570f156eb41e5a4b4bb21683a1eab7a83ee36bb0f587aadda91)
(k 7 10 0xa9a8a25a42e8aa75b89bc4d0743d569108dabc87a26ab1567548bb4768912264fbd5420ed40a855e3dd073ac7e9db1326c898638391376a855658a14508538869b543157a89b58915125908818abec22b0d859158d91341d36fd25a1e685902a18abd55e8d)))
(br 126
(br 87
(k 7 11 0x45c8b883298734ee3243cef1310b46cbba788346c2266f9caacbb99a2e20c8d9cc55ce48d82e9dc839991ba3aed870704ed1d17898834e4bb83a6c4e64a46e0a4762a21e7323a4909740a452a0964884b87c6c43ce619c9140c2c23b3f45cae40bad0aa7)
(k 7 10 0x1254cdee9b17e46d4eeb0958391746c9b29c5da6e7b88dc5e0e958e84353346d7707618a71437ba6c2ad554652a2451b139d9dc2aa778987345cab44c8ba36434ab46e5ac383907091aa91b1322e46c55c5c1de372d83b0c9ba2627e36123378bbad4e85))
(br 78
(br 130
(k 7 12 0x8bc4c5ba262ddd6fb41c3ee8e3ed6e1f491899dc8790614c5dade2615616e7d319062448337ccd17838710a66f2ddf6af22e939172374741c3dc3ca2cb4ee49d070913edac29f073e9f62462e8112545ce21bcfb4757a6c939d63ccfb3ad6e3eceebf)
(br 138
(k 7 12 0xfb44c2ddf6eb0b77d87d899dc43c79a4a8ba0e56898532ddf6af0f35781f51795abc8b91795bad0612ab71e60a63bade3aaf0554b90f5bbadf615f2508eaddd6fb106559465b9f626a108b879f61f51108725df645a85d6bf1768e8772865625a5095f4f2224752795a9f330af4464f257982868695c9ca1c761e1e687a2d1729e95ca5d628eeb22e2568f1d7d9470fa81256af1431ee663e9477d9de269b)
(k 6 8 0x5fbacaf0f388a6c2dc8babceb508eb5f8af285114dc7415f458c85bcad0f16f395090f3cc79a0eaf083255365fbae5a7d)))
(br 130
(k 7 11 0x16f1d36a54a2a448e85b4d9d60de5bc7483b0d2b2d1222a51b43448a054e234409567d1571d0e25b9b483883a9e738d8a29bcb78690721e6f55aa45596e914aabc51d171dc55902af8991514743c6df6157398384d5d68ece44cd5e61a2683d161a43ceb22e23b2928e13f47a7c6d0efb10e3ec7d9cc7da04ab579870796935135439474351d2591d244de7313575aac57931105d627b0b48a054e85)
(k 7 13 0x9b3ac96b0ca107d30d171de564d94e2de2683abc619d65090f3ad0757a3a610474df0f4d945619d61e683b0e5a23a839d7351e64b6ae14ef341e8a7584b45e1f590d6b757aa44ce2a9692d57896a9dd661853abc2254f53bac759ee4b60e41d7641de6c3a29071359ca84619d683cb4fa0ee83ce63a85))))))))))
(br 84
(br 134
(br 131
(br 136
(k 7 11 0x26629516bb14e4d90b1773357ab49092d6a89bcb416d214daa244d155ac31864cc2e5aa52a2d764cc2b6b6c395c9c5764e14e45986d590c7430d5a79a6a12d5c97e8b22e9b3a89b23d4a30c47ab46193345cadaacd)
(br 106
(br 97
(k 6 8 0x23b1b143272b65d9e72d14ea092d25b7ba89b42bc931c6a22b4f350849ab4a708524cea9ba0ccc24d7695840abe1624cbb1772d91857c25e62bca112a50a4e3b21)
(k 7 12 0x14eaf21e5da9490c7429d0faca8242c91aecf30bb85c9ea248d0b1774f06fa0c7642b90f3a892d21f1f5b90f21c7b2054214e872055ecd25653428d4424cea47ea3415c849a5b41049ae48f21c9ba0ccc25aa0a4d7247937215d88726d621e68d095cbd0256d1aad29c58a6d5f09))
(br 82
(k 7 12 0x9b2c4aca82b90d65191e4d8f123a87aad734923a09d8e9bd3642484c751e23a2ae826f11a8b5c8b926d869301d586589765f1c5362131d4785d9569323a8ba2c8f0de6191d8ba6d72474b15045ca3a1c52161a4d2b1f242176731ad62af)
(br 130
(k 7 9 0xb118226d631d05da4c47e8a3ccbb96ac52a23e49a5b411124291a51526c156b0c4083796e9558abc4ea8a127453a8610c24ac6e4acb6759688fc761e2344a9849d2ae55d2647e1e96d05821e65da74a29e65d9d5e2b9)
(k 7 11 0x2bc0ea5ba0c24b91264d9462ee8a6093750b0c9595a4b509455e63ab3484885a56455e6b917228d270a151d65861825b182a384ab66a8d0852558221247e8b410b928ac349c846188fd15215ca84eb1d13611b3b9371d25a9988ca831f17679cb68ac326a43eb2186bb3ce8a46d0f8eabd2ab1)))))
(br 117
(br 136
(k 7 10 0x11f4d97e959d48e9e65fac445cb94d91e3cd1f49c95ae57ea523a0eeb923c3aa6c3a97292afde624a5d095cfd45a09d602cd0b995b54514ea17c5bc4c4792eb999a2e1dca327c93618a2a327727c4fc9c224853a882d15033f45d4ead)
(br 106
(k 7 13 0x1053b926538a14153624295958499dc9ea9e1e14e772bc935681429795a3c4b916299214a9dca883ad063e7ba6c4d8d61653bcdca646d2147eb6a779ae42bca18991e12b4924ca153adc8c92a45c27c9ba5de6778f91f2a3050ee8fbcd4ec315e102af4d91d13647d128cc254eb1)
(br 130
(k 7 11 0x20228902ad10e2c54e162a78793944e2e0ae14a8b60a6c789622e52560a02bf078a3485a0572205824747d58a9eae8522e24f5b5388b8ee46a3a17317b2b06569311746c87d0d4e26e562b45bc045ba2e53ac626af)
(br 88
(k 5 7 0xfabf0975fa944b8534654e9503c4fa875f8f153a1412b174d86b1bd4eaf)
(k 7 11 0x8584c04506131716e7b94e504c39bbcc514ee29d0a57c2c4dc9bc7de6cd0a656d5a304ad428f39281dd82f3404a09824e4539871580891c044dd179db0612ad9aa344797e0c3809dd2a2151329c42d6c42b049512a42c055a0eec326ca724250602bf15b1873744d422849390909126c350602ad3ac7425c935c88bd0447e3a7993ec14d823f0960c749f3cd1e25c3cc9f60a157ea5)))))
(br 121
(br 83
(k 7 11 0x3b9825fc6c609625fc3c10273569ab0904698e3685abc2bc354c6a115f0b10276cec6b9790b1ab1b21651636638fb0c3c499c144ccaf29a34a8b569e1d48d5f893093ada6f1b0ee8aa430b23624e42879ad5ab90b94995e3b43a8c176c74b18784ec14569d4d51355c90f8e9e63e9b)
(br 95
(k 7 13 0x4dced28b250de0ea21cc13c54b3728b253e8852949b76c7446846ceca10879ba15da52c24235010449025b4fcdd5ac30ea9ba3a26675494204ca4cceb45888929871152b34546664ccc3a2888a760a0a14453a871ee9b3a8455090eb339ab350213b3b942531432f212c14687d30c21de260a149993342e8a61c454ab9)
(br 77
(br 123
(k 5 7 0x6aa22cd0ed87cec1bc8e9da589de674f14a8e96228250b55732b)
(k 7 11 0x1724acac668cd928cd388d52c52a2050530cd55cc7c76c3c569da6a8b1334d53b4e2334ed8091d354b14a85968a4a9d48124284b55735708eb04c323a619aab9958852849292a55c931aaa15ccae5e334b98788eb3495236d516c5c986851aaa10849e2b9abcbe9e8714547656355252e440962af97858c74cd0959f94ac312530cba6a90252ae63e97))
(br 71
(k 5 7 0x399ab092944094acd1458f9114ec99c7d5a5153308d42d6f1fa7899a3f4f0a5a2cee56b9)
(k 7 13 0x3c42556ecd15a2de9eb930c3b55a16eb14a8d52b42c68a99a4295618c31d49aa0461b559a24c204d52349557846abe9e6f07b4b8953051a7d0f15054f3a94f46a2c4692ec35c85690f093346a95a2c52aaf031a5d2a494959f9334fe6ec310282826693a79868d609212dd0527624cafa7a344ee42d512ec34aae65677)))))
(br 123
(br 137
(k 7 10 0x4aac46695a36cd44ce6b1d28258a1e90b546197626c87a42bb30e76ed06aa6e665193315a58a8e164e4c18e836a1ec11861373343d834176a140fa66c2e6a273350753eade3a26cb72162b66a8eb0daa3045d9f44ed769b1764cc6ac863ac376a8466972354654791223c4e9aab93b8d51aa42d6c90aac5dbb53628d331026a90ac326690bb55b11)
(br 95
(k 6 8 0x8d2c4a51726694b0b1359d942234b129452b050b1d0a3486768589bc766711266286560ea42d25254de76ed)
(k 7 11 0x5da5456c24cd0758e86f242ab6aae44094a7689326711404ad5c9095d8a50a14bd72d5093215722e450addaa30437a4d4b1d18284849a76c152bb6568f08e8b180d5ca38b81dd5aed0f1428c14994258c76664cd2108552885285ab1718608561ae55a485275da031124e13f275d9274cd86eda185ca94b1050ae62ed5126356762152560bb4428753b5423b52f13a8f49c76569b)))
(br 135
(br 130
(k 7 13 0x1ee3e2c65a9b0b1538b114ac15f8504a749a3ec11418fac5371d12b3b853a6d2b49a5a17e3b91b4da57458f9414b51f6085f94e8d51602b908eac536504ed29c4dccc53c6e3e06fa2ac42de8b0195abc49d3626d4e21c9b15a27d36a7428b91022b4b1378fa76a6c5c858dad36a709d4057213a812c4fab73b844a56569bc9b3b4a711256a56b75444ad6e76c0453ac55f13)
(k 5 9 0xb9246b113b09ba2d0626578ad1d421c9b13650d15828523e8997ea513b53b5612ed))
(k 7 13 0xb1a78b15fa56c344d2714f2e458c754e8986096289a9e4e8505dd464f1f23e2b626474ad53abc16282d3d45619054457226ea72fe3a28b11668a32e5451631d14e5163e1aca757c140bf328eb4566c464e90c045f94e23aa75798613b0505316e8b5f95b538a7a56774a9d4042d5e9e5356d4e49c29d17aca83578f829eae8fd06021dc37a3e568d5c8579731d13e8f04b93ec38889f42afd4af1))))))
(br 139
(br 106
(br 125
(br 117
(k 6 10 0x2462224448c758a0eacd5c95a9b11d628c32724d8f8b98891d50a5c889869f10513644c951dab9118d8c34148dc752a1323a903578ca9c6694e1ed5a4749146448ab4953b91547542b7)
(k 7 10 0xc33ba5c47586a70b9334ea56a3a9b046a9d9a2344495a9f6193b4746695ac319a989398ed5d365b0ad9689b528552958645488cb57212f11668f14b4255862c53677136858e9b411246a9d9a5cc3c3d8d62f8b73b8752c4814d8629dc8ea8462887cee7b11b884d94e8526a5ba8443d2d9b8cd4f4e311979051393a98a1dd631d06f629865896f2d4a889cb48891396addda91))
(br 131
(br 72
(k 6 8 0x52c7498bc48fa22475135088ea7a5d57c844689b2dcaf5691f2be9a8ec24458af4d83d9164d94457ac52a4ac2bd2a6b1624a97289a6d572d)
(k 7 10 0x44d56b90909dd56c3212668b996a6c2e92a4c50955896a12b933484b0d164f49d2272d33466a12754dcac5093625a951629b368954252dab84d9421bd5e85a54969428b90c74669722af0b1cc469ac5b539310f635a643b85b53a343992135a555e25466a1253933899215ca0536ad))
(br 123
(k 6 9 0x3accd10f55ae43da561db11a19431432fb1496a3ab94285699b430eab950a6c44817d8aa323a1b49128e5a9b42830d466b0ae474be9b508908f676a6c90aacef13)
(br 133
(k 7 11 0x28456abc508912b55e0b756c24f18f9ac8e8eb4b8911bd355796e1395ca93093c6562bc2bd3f75ade26771351034d44d1a03b91291112ad9adc6aa2b632236913ad1323a89a141ad2289abd1f8291f2342c66a5bc75e2a7)
(k 7 11 0x1372b11314d4e8d05b9dc534654e2bd374d0e225c918f93616e774651f53c742dcb625c4b9de3e0eab94d857a23555391118a5babe26ad2aa14e7e2b536428ad27256a9d5e173112bc6292a5c8955b9de5629cb91dc56c449796e4f93956abe2705095758ab5c8b984845cec53676eb4154f0f)))))
(br 118
(k 7 10 0xc524431612cd1379d9098da9c156cd80884aac55902c195a6c4266e4eafc5f85bc4c44d2560a6d3a18acd1829b11d484a16098b1355bdc528a712d62a4d9a2728ea02cd57921404bf101668ad1371b8eb04e6136a544c1d5015f92126f2d62b350217ea544c24a49a6c4da95831d07546d152da420b639a9c9314960a6c8c936af87b353afb)
(br 130
(br 92
(br 117
(k 6 9 0x469acc114c42a2a214a6ad27a4e8af56a6c2349d3b95e0f65b9dcaf56c4c2bd5afb1364295e1ac4697d2630c4ea34ef2b)
(k 7 12 0x1390fa4ad1a8ebc41827545875235564d9f72d1132fc45a9d0a5788b24c2268d5588d499166710a49a26750f6499134dab60f332ba2355d535e20ea952ae5a7d9712545388d3b8ad35abc3595653a16169111622aad26288a74296723062b1d4d87b11a42a2c42a6d7e0af4689323612772829789d4bcab10aa52ba6e570f))
(br 120
(k 5 7 0x11d4ac7c428915791d8fa9c2963ebf1222450161c1c538c525656eb)
(br 141
(k 7 12 0x5f85898277215365284db052640452ac55f1d15e5f87195c245f8aad6457a9452a4e0e2b45696c912b2495012d901489949f94a497db0c38a4a314b13044ec954e24c6292a609de5629c47526c11022455e49b1453ab5f6eb)
(k 7 11 0x314ad4b45f857c2d4f274241c5367d88cb14c12b54eeb17e2b5270a5609631d43d3614ead2570f57856abe26304b744c6295afb29257a6c60a9dd69d2266190f579d62bc75a7443d3ac14d8772bc8089544e5b0709d4752b4dc3c89bad8aab))))
(br 102
(br 136
(k 7 9 0x15a87bec8ac1c22c8a98a7b838978f6c526a3165a8aab5f737062cbc629ec9a9324550252b0df71b136758c5116499d682404f624c41c9b62a2a8111641d363dcfb499d65eb909b809ee4bc4893662b0e0eab)
(br 142
(br 82
(k 4 7 0x24c6b06515f1b7da0e952fc3ed269b)
(br 76
(k 5 7 0x41c7dab495097a9c9539c6c12677628775f94e9d1073b82be43074a857c1d36ab)
(k 7 13 0x1f622d8248a031f09d061bee36971729b202ab20e80add2a2425b9829d1074058aab2e5162e2b9489dc1732b7b8ad2b2651829d077282aaab5831b1222b642b97da4c9a8839ecbe35892aac55994ee2bc9d538fb4048da857e20325454499d450a6259642809957215f1b0a6b90eef728e498f75bc04809424550157c1d2a8d)))
(k 7 12 0x41c15b37b8bec9b97289856cdc5f9365095ab97dc842b60f0921280833bec1b57301928256af7d8a129caf83c6c7b844ccea183aac4acbf7d890aac33a84af83ae66a8d22a41c951354552d7dab44866a8a97e41d8a819b85695e45502fb15f078d827ceec50b6bf096a4a5b7da9d3a2428ac1c3dcee4b60ec51ee83a6d569904aaae0e455377d860890c6d8afb49846e4287bed5ea5)))
(br 98
(br 142
(k 7 13 0x5044b8ab2e51648c2521055bae131f24c2acc1a08b90ee83936ab84a14126b97d89b1728da445c9568da4e0f2d1224b509619d61d7371c5012028395e363ad3a404eb090c1ceec31ee83a029b55a644b8f6519d629c7725e4aabc2460f2d8d8f741c26dee83d1c4b60e75cd556b11f63ed0757884a428dc1c8d9215c8714ebed26a5)
(br 136
(k 6 11 0x173150ab17255cf61215a6515a4e95695d562a44caf256c32269d0eab9256ab96c1c275725f8ab89bdc485154b4ca4b63644d3a12f3acb572fb09da7c915f92d25b09838244b996cedf6f1)
(br 82
(k 5 7 0x15617d164dc1c90a2afb2124bc4ed04c38389d7da4c254932460e24c1f53e531adf6af)
(k 7 11 0x968b9338af30c9b5692d48c1c8a8912e642fb25615f0b3ed3e10796cbd1948bc4989722e4a62e557011564952d89896a133746d222031b1138394d80aad364b496a2a3ed3790a04485f71b11f4b60e80aad8623655c2525455d699046e1246c80aacfb35ae8839d73710f80aae9a1d6fb0658d957099e814cab80cd40913ad5e7d9ad742455f4d7884daac8d8c32bd5707102fb0c37d83a9230784bc65ab1))))
(br 86
(k 7 12 0xeb9bc25010af30e0e7d8838817db0d0910230c8d7dbae6e2429b121839f60a6fb75a3573351376189bb0c4dae4a63dd0797c444252d8392d7da0248448a42fb4056e5f84995f0742c9689390982fb1265bbace6136579264a839a4c9b60c1c4995e4bcc1538c32bd2afb28e18d27018d9211d6c115e994e8fb4f47dd95012431514e404854d8631f755499d5731d)
(k 7 11 0x8e91d3a8fb87ac44dabc554f14dbac29c3badcaca6c7ba0e7da4cea4be22b920e43c9f0f11e32f88ac5360ea87a6c46df61f5e29f5f9073ec55936851f64860e9318697c45723c42325f7da4caf093559e224a899f53a3c5629b26e42de21ee7da7c7893a9b42afc4b9162ac1b50f608f7a09e29b428f71e226e1e26e42fb2430749ae63aa5)))))))
(br 149
(br 118
(br 123
(k 7 11 0x1532742853b1d11966c3c1365fced4a28c4ee6ea4c863a1430f66c546089f5f949142388cda4d4c2946b6097618c6b62cdd1e28448a149b8c5669dc38a6d562149b1221c58a776ac244b5416288f60848b5447b04ee1764da744d99aab3554313)
(br 125
(k 7 10 0x6ac3c6ac544384dd4ac1478c14e86292a4d9232d10e4d95a50c55ab1d1264d88d4551e13688a028162846c55114043ba7488a0210f478aa3d7e1dc95354245218ca228aa3d6ecd137498951261c5373bb152e2850e44480a8b1b14a4dd8b2126f154084de231b0a1a2c55aac3)
(br 121
(k 7 10 0x26d3ec5938c58e84ea6ebf0714de36c56684dc6d87111863159a122c54742de4a4a88125b2762b351e14528b4162a6c26c8762c742047928a21d474162b34514eec38dc040ee60a6c9d88725e6ebf4082966e334a593adc21e8e9b899d250193b151e0489de6e1874138b15ab09)
(k 6 10 0x274428ef13062cb54128345898a0b14a289b62a043b96eab66c0426d8a08549c774db0425e4fa966ebf4081c5373bb15560873bb15ab09))))
(br 106
(br 125
(br 92
(k 6 8 0x19b1115b0511f849ef1d2168292d142f78ea542a31184a0a126cd9281d523098ecbc8a85ba3c935691566a5a143611618fd063b45)
(br 74
(k 5 7 0x336172525a66c644b58675c148d9074c44dac65a2c5e242def1d)
(br 146
(k 6 10 0x23a871d61dd1148adc9f8b12cb11ab92e1333ae2287a388ca8b473b9ee9b09721c9b8883ae5e7118651d2f759ac97a6d262449b27ec33aceec51d62448ed14a5bad86a1)
(k 7 10 0x4551114575a74cd16e4d8a29351e5158b1d2ae2ecb18391d7b915274cd176589ef1d38843c745299a75922b74785162a8eb0d42244a55144f92e4392696c24ab92fa39ef1d62d2415b454b6122845095b458a8499ac2468a772b4245415ba3c4b8eb5ba863a4243150f1d11ecd30e2337))))
(br 131
(br 97
(k 7 10 0x25a9512a5085785d50c84a62424165a95115a9a84d6870be56cb9888489ad428b1214752a4cd575688aa6284a3a655d8ad2432f0ba4b58a2855b4511d90a54d6931090bb21b8862942af0d65da4c44a462ea2e8a1231751644d15215588fa0b2d11d2e92d55e47214a9dc90a0a4863a474508ee470a11de4323a49152828ec25218f9234148ed542f9724852abb44e5a4753d33436aec48502ad246229b)
(br 132
(k 6 10 0x111aa89ab7126475224389157b144bd9a17d262349357ab409a8d11e3bb34ad9a8ada2865222795063a22c8f24d452ae5ab918a204755699a2c63a17c55a47130eab92c65a9b)
(k 7 11 0x31622a52267bae49091fa2a6caf1428892625a88a4482a5ab93351e222a51571308f2d896c4d563dd26b9096cc60a88abc172932be0a15a96cc51388a6cdf332224445dcc5362631152896a6c52936f712a4d8955b92d62d763a23b2d25b232628aa5a5763af75c8558eb1113388add9a8b11d4894a668a4c5448d2a89cb458c75364851d0eead08166a6d5e99)))
(br 123
(k 6 9 0x5089124ab9334ef0b0eb479362ad7226d3226ca119a7792c548e89514c5caacee495431312d09162c751e1731d4d8ab26d261723ad8b1d14c4757266aacef09)
(br 121
(k 7 10 0x1728f15e2428acfd8677093b15227589524f250eeb14d83bc955e22a254718f9dd8622b312ca5163f415cc1421d26968a29d6935c82eae462a14970cd4b50f470e224caf92973274d8669c447c942ea8ab90b930e8a545d6abcdcef09)
(k 7 10 0x26c8f2264d91f2f12f5ca3447d114b96e47cabd15113bab451d1f3b82466e77569474d91f1d15e247112bc93a4d36126b915a42526b74792330c3c64a2de13473bc145682555e47d72849ac92a267592550572849de0b0f11e2e4439728f428a2a1f093b8425226292a569ac15b09ab96e7757884957619dc5da3de30b)))))
(br 130
(br 92
(br 59
(k 7 10 0x12324e3a95186ad14509faae8fa2c2d5a812164b64a4761225b07618eb216a0c3ca091361c1e7275109a295647d078e899bc509858f31264cd2b073ad865d0af78a129c8405e687abca621e75c04f14a95722661c1c4250280c3d5630c61c1ceb0de84c3d828d)
(br 87
(k 5 8 0xa29ac15e8a97a6d5a810be0c295314d6205365d083a4cbe8d)
(br 73
(k 6 9 0x4750e93a3c4750e9b11e4b88d5bbac0ba874dc3c4b91d2356e0eb56d048d28280a8a60c768e11a56c24eb97bec1742fa3666a0856d151d7d8514ba569bc998ada297d8707)
(k 7 11 0x16e8b0ce839095b93156c52d164e8f24e2125d2ba6c4091e2ad8a182754e847b04ab46cb443ceb9e84b91e7d1758a2049785b5ba3c97569411d72f4ec444d91e22c79a3cce25a618810579e93aa52fa2c4ce2693a3c294be2ba6e0e445450c378a23570fba3a4e42cfbab87d8396c9105d4d87d5fc3d0e85))))
(br 86
(k 7 10 0x22b1d49d093ac75a12424be3ae02810eb2456e44c848fb80a4449bac7da0e60a6c5ba2680abd03451334752743c3ed0260d15361dd1124dd628a0ee4dd16268157a74479366189b5792723a61c1d261467d1269120241d829b2bcb623a9b22249bac40abd3b1b)
(br 98
(k 7 11 0x1d6714044cd2d8e8f384893939d68f1367595e44d0224caf4454a9d15e2bcc38383bc261eab24a1dcaf3e821e1f0949c498eeeb9e9114e88f0c6c31072dc4e5a0873ae8e2e9dc92abc4bcc17d986938ec6c30cee578579f48b0eec325b092024ac9de628327202c3838932bdd6f1)
(k 7 10 0x10e4b64e5b2bc7715e3b83cd02af08ba29dce29d2364443c4fa1f53e85528850faa526c3888722d0aeb4eafc4395628e496465bc7455a371330cee1dc0d6879692418d6e43cde9d1d6f120e87aad5e9508d7588547d4a21443bac8fa957e1b48547c24c8b1266fada262964a9d4d84ea1c41e3a20f1d23ab14d9d6619dc27483c75365288f275d661a4d2ac1))))
(br 102
(br 136
(k 7 11 0x1d68261855c3ceb92c049a9379289d24e405255ba3cb90b747cdca60c34b85b1ad0ebf10e9b24a8fa8e8f0c335cdeb6f305296e8f2e4388f23aaae12575338595d11e4592143d37099782453622d8aab61c1c4953a4788f9b9371374e89721d730b30ee24963246c24e1f3717226c8f5298b1d1722baa8a1e373511e9bc965efb)
(br 142
(k 7 10 0x404c12fc57926b90479728735a844395e3dd0149a543dd019287da66c18a9013292a770714e9561f61c60f1f1ee7da4d1e23cab107478934e956c5156953ba6426cf22127da3ce212a19d8a47bed263ec38b155ea520e21c9b7d89b2ac35936b98f89bbecf741c60cd430e0e46c9d7dd1c5c90755adcee212f32124d9095cbdc5b8c5306364e94721ca78beb70bef75cbed2675)
(k 7 10 0xb91e69510b79c94858578b78fc2c92a12f3a0a648ca121f6f38a884bcd263cd5ea5115103097b8a183840a8a6092a235731515b3050249d578d88128e6e4bc979828d5cc25e618a509dc3ee2a28612b90b92b55e30cfb508a184a061735)))
(br 98
(br 142
(br 123
(k 5 6 0x13328c96a444e91eeb10e4d9721ac8b48847a65d677)
(k 7 11 0x3bc6c8f12624e364ed2324d1f012ae9088f93c2c4467e40509ab85ca221e6029b09380a228f9384ea1c80a228f0eb80a223ac4f849de6ef3038a4c38a5c759dc87a384950e9924a38a953a24c24511a3a1c25f1147d4a975c89321c0758da4d2e439ac4e89d798c324e36779bbec61a1209d88a2d322131f2bd4a47cea22d2746c8f89ba2c752dc2488c84ba444b78ea61cb44452d1871f458b93ac264707))
(br 136
(k 7 10 0x1e32524e4de128aab4455e61871583855ceec313f5658614e4ef341de34d055cdcb984884c6c4265f377d8fb0ee4ddf683b0c318da0ef0b41cea11f573ec61c1cbb0978cf47888f80a2628e30e6ef32265c89b2bd623c4b961c1eb626ef33ee3206761c1d572d)
(k 7 11 0x3ec9b9730744c7594127cc379c0444d221dd865c95f0b2024248521289cb5ee212898ab61cb60e2132d115426761273756880b0d0996cd5e64248708f84a9a910ab3bb0e169911579a161f7352690720e8aa124fbcd2641c83bcd5ea520284a2a5252515e8f87d3bcd61607d32c551921642d5ef1a688489b8ef0978c2e7a3dc61a270710e4049bc24969193728b0140bce5ab1)))
(br 86
(k 7 11 0x2027b8c32025b18646ae5e64dd1326ec313740abcb985cd480a6e6197297c444dcb923e6a8a8a4a6e65049d14cb012544e8eb47cec3b8774e85b3ac9147add321ac770b60c19bc2424d6f0175a3c7594718693809014ddf683c6c4b95e5b884bdd073ed26b94684b926eb126c31362147726e83a4d8615c7725c9375c6c3edd63ed369d20e7b8b7212773ed07266f749ae4eb1d)
(br 82
(br 142
(br 92
(k 6 10 0x1311367da0e7bb04ab9f6859eef11ee25c22a8fa399cf77d95783a4c1268a99c59612254c18aa5df6182a0c260f1f1254cd3aad941839094cd214bdf63cc4bbede311)
(k 7 10 0x1f6f10455eef17da0e931e2af1f6839ee3ddd62130709f7b92127a8a9c4cefb498a396e4bbed078fa3c3dc47957079e8f18a8f741d3a22c9396d629b20e41c8abed09a489da4a8f20e9d1f6859eef14287d4dc79c6c1f53e43bc622bf))
(k 6 8 0x1729dbdc27ca35f8c14795f0b292588855f91e2bd2a3ac8fd755953572f32369b9e226e5e2ad7311))
(k 5 8 0xf35797e4dac4495365cc44839ee759323de9e3ce660eb2bd62950ea4db05f71d))))))))
(br 144
(br 118
(br 125
(br 102
(k 7 11 0x47c26c8fa5ea73acb4314e23cd0f3691f3ad04808774d89793461a5e755f90143d8a2029721e77a9a048e91f7982555e7729c3d8eeb787a7479a3a809016091d2031f5ba3c4788d30d1d3b89fb0c9fabd0e4051d4b90f27a3bc754f1b29e1ac46ce6a72848f9e86295f0f4487521e79a346291e7b1e6c309547c74ef37)
(k 7 11 0x8f09b40b142b443ea6816281e4e640426f414fc3d02c5a2abc276ad8aa2240456c468a315014543cc56c45018fd14a2a222b62b37409458db0c8f92247c96b168a05556c7d0f15a52cdc27e3e09b40a7d8a102af47d5b45a089f26c18737a2ab622187010489de6e1de8aad9dc4c6295a2b495314ee18a5694f2f0538ee4db161f1b02acf43c9dd8a444a091a930f246abd5b373981e55ead4e91f1d))
(br 123
(k 6 8 0x316231d15a529aa1dd8b0918a0f645cdd8652afc50c770eaa1b09116aa6c568c32b43ad84618ad48936d550861ab4609876115625a7b4d8915db54ef13)
(br 121
(k 7 10 0x12a45ced864ed9a77212888cd8fa3c48937356125792f47c84a23373544466e4463f1b61a9c22a3353a0f2af15a77a2c3e8644466c063e9b23a4dd868484d4444d93b88c7d251458fc0423cb652cd63dcdd9abf)
(k 6 10 0x9b0c59dabc4a98b1311a29c9b11aaf316361dc9b558c540b3444c0aa7939ab68a2fd4a44c1dc8b9dcdc3ca3289a3e24c3ba7e6f1b0779baad8a0a2a9aaf89ab4236762b66e2b73b8c93b89a9dab09))))
(br 106
(br 131
(br 136
(k 7 10 0x142871869b1722e4a2a6d5a136ad99856d5a9312256a6e12136ad61d9c2dd22186a1439264249126684ab51e1230b5398c89a3a26d7229691a6d4e48c8faa34b8489b24c2ee8689a4691619dc2b7099693a2dd9a1cc4bce74b2b69e9872342e3a8b)
(br 87
(k 7 9 0x35936910ada04d64dab44e97256936bb13d2e97630c4c9ac468731ad02a711a619327756c2c2e4953b8735391527536f30f64391b29f0b52c498a7439235b3190b24c9110b43a9c439224a9ac3ca6ea610e4ccd46f2dc4a974ef1d)
(br 143
(k 5 8 0x4d986910c33587520427a4d36ad2ec334915387761c2c52936136a75c90b12d2ea6d86f3)
(br 150
(k 6 10 0x9b0bb849869310e539261ec9797679a05364f0a730d4218b092e5266314f4099a849862e4bb30e467984e96f5b8ea2c5da962ecc38d9ee42425686c37989118a9b2e4a395613655977474ab0e4677)
(k 7 10 0x42c255863796f1d1094d91d4f572255872314517656d722ed874d9184e9dc9e93d629875327a29c4ec8eb68b8e8bb2b42769a49d459ec8c4255a5cbcc5d8a75b81e4eb5b0eb1b619171da4a4c08185a9c40a2d72244ad3cc3ac74859e68ed5d86a1)))))
(k 7 10 0x5390f2b43bc766e4462627ca6ab456c463f0911d788a12be9e8990f2b45dbc63f0b097abc48cef3715f0b1433b95b0f5382555e5c9dc56a9c92986232c353c2e3ef317284a220ad6193d4b4ad5cc45362b4439225c88ed3cad0ea9b61a8484846aad722b54319c2b4a12563a7b619de26f7))
(br 142
(br 82
(k 7 10 0xfb1170710e45ae427d224fc9f43afc274f12e50e13b072e5169b08b3ce6e8988b838b97da3c196123cd0f3dd360ca1966ec52e48f26df646cfb1726285cb0e93531724aa2e0e9309bbec2750e48c1d8aaf)
(br 98
(k 7 12 0x3dcdd1b7da0e7108b839371372b69b9c517070734f89d4dd16fb8893b4050b43c9bbdc2370f122438e661cde22fb2460ab61cde23073b90f03c9cc244ee659b87387bec46d533989d45c1d26991f644d1b51d238390143d0b3dcfb41cee4dc505170704f92e739b89121e365cbee224050f0ca46e1e1dc39ab43b92e659bbec5587954e8a888ab46c4f96c1d2675)
(br 86
(br 58
(k 6 9 0x839f68d09b3ed2f1128425d9a6188da553626d72772027b89bbac4dce650572f3538b926c55c0cc3bab9de36c3839072744b94e30e0f1b1d66698737099d06a641d372834f31ae5f693)
(k 7 13 0x1134dd0929cc30f64993efb11b1727b1073ed26579cc848732bcb97d994404f741ceb3ee6e3ed078d9566a41c39bec809dc808737dabd2a18630caf7dcdcb98aa3416f01398f61e44fa3c9b8b67b8883dc5dbed0739d4d260cb1b2748984d6a7377d83cd4e0e735788f0b7a299439a54ee99))
(k 7 10 0x13b22c3aa9cfb26511032cddf64560e20f3d1e6838b923df71511e41cfb5c97e6514f809f648c7715639abe0e9546883a3c4d1365384d479547d8ab4d97e47c544d9f60e6af83a55321365396efb0c648d170708b5c8fb5fc44195f643cf33ed369321e85a2646c4d4b74acddf64b511839dceacd))))
(br 136
(br 102
(k 7 13 0x6188123c770a7a2cbc264754b94f3f0933a88f24ce611c2652f3f3d87b102c33bcdd5a1d4314bf438ad49d6c5f9363bd1421c9326ecb2f1224f50f0b0c62be7e7b87bec4d8f61f661d14c54881dcf7371321edf618a8161d155a26c455f67b87c1c4d6b68d82827d9d57e4d1415f9c68a2042fc9ba09d57220e4ed7e2047313e7556cd42fe827d987459b89b2fe4af3)
(k 7 11 0x479366d25e3aa749b8579d6a720ec31869bbee8a14e618657da0572ad1360b996c251383883bc53d22644c97c24c3838c34bdf72d48884a26f728a788f126f1b3689bd15099693d4ebed3e41c4d90b2945d27d5e4f52d9dbec85a768d85c957073ed3796c261e44cc314e4c826ece8161d14f728a2448161853d1626fb1323ac255ac5))
(br 154
(k 7 12 0x1731f04ecaf98a06a69b879a0ec33ec47dd62771961879c655e99a290742cfb5cab430c61ab60e3de7620256987079694f3ec8095a15a815158615a81489721354b1f15a29e7652abe16c50a18382b60eaf102a101dd2256a0456ae5f71f8581dd7f3704a9de3f0b25e1dc2e616972de3e2066efb11e4aa6e5cc1de6cd)
(k 7 10 0xf741c2560ecd2267ba0ec511f628839dd9b0b05165b074250b6282e45cadca2a05f70b12a47cfba284e91e3bafc42cee5fa364af366d048585ca6661a4b1f798a68fb41d5f0b6285f89a41d5f0b17e83bcd9aa5))))))
(br 159
(br 125
(br 136
(br 102
(k 7 12 0x29c5fa1c9b4045f838a1d8af317246d7e7526a4089b25ceaad09729caf399163181cd4e28a635f9370f43cbc9a835abc3aa9e8a14f314de2b0b05d4b856936b1a5c4d9dd8a0ba873dc439d6775f85d3cd0121c3cd0f2e9dd5e7b0bf4b824c6d0e4d89b5684394f1b48b0c4d98629d5ad5)
(br 106
(k 6 9 0x9127aeb25a4f9229b0a5244a726e26c507b9c5134daec4d86d5392d9894a1b5763b49b0899692d76a9d22122a756b0c0ea9b9689b25c9da3d5ab9)
(k 7 10 0x4c4b90755cc142e62aa51133ae3640461a9e8a4b57228ac3075a2ae62aad13761bb42467a76a5a3b45ccb6763b49bcb6262bc43cbc1dc569ad5f0b05d579ec9694a3b4a524a9b9755e9f052c6d2d3b5221743bbb4318b69bcb53e27c4c902a756b0e8ac5)))
(br 130
(k 7 10 0x2e51330c2e4c344d4f2d1365f9154b57215ab90ac96e36c313616d5b13236eb53a14609626a8d546e2614196b541c63ea4c6d86202a4c6dd6771313ad3aa28b12344ea5c2990162a1c8088d56a9e362b481234a721d72af)
(k 7 10 0x3353546c26caf66c3c28f312944ad65624cc6295a66d166b1523226b196684795ea515a668ad51677358ac2c143139286199af3186669728594c19a7779d162a2846199b0b8cb54282af6691b3548f13a8d91e6a9de2633429caf66c3c4ee5b1315e0f6af66c6e020b648c6c96b5430d2287b345795996c4c488af314d587cee3206aa868ac31423cd5e21e772857ecd0a723d9a618a79db062aed)))
(br 123
(br 137
(k 7 10 0xad1196695a8f0915594613b1d2220f63ab0e3ad54d8d53b51e850cd9a8cd8889d2e456cdc46a3e3a494c36a8ab07b1ad228f76a848785c9871d5691d4459a2644d9724457725122c36a847c746ab0c6aa1e48aedda77)
(k 7 10 0x2863b0b4545cc448790f8a9253c42b586b90716187792b56229b137628756692526e5cc74ed878524ee50c7616142a32768ea4a76c3e2a078d6e3aa526661ab493a3a122f161b14505334953a455255c8c39bb3424f3766bb622bf))
(br 133
(br 83
(k 7 11 0x9ea4622c5354888c323e731868f89157d3dab1d141a2893d7475ab4f11d68dc758a13d514eb1166c04918a2a03231d65cc6d1da79458991d2464063b4f15a1aac32e69e236eb30c40ae57e89d250a236475e244d1daea4478a0216f1d48a1e56ae42a2a2ab636c38f811ad556d4456a1f1f44d5f05)
(br 95
(k 7 9 0x61cdd0111f4466e4444bc7de2a51864dd115294f5cc54438439871d9b861c45e21d71d80b1447e3a1731f187378882e5171d14545c4602cd0eb30c0ea4edc69eb9514ee282a523678927a0ae48db0e3f05)
(k 7 12 0x11516e429431d23b11141808eb4c94a889aa4045058aeb1aaf18e8a7adc244b9a78b9a0c9e0a1e2952e4ad23a80b345191e5792e0f1a795ab95bc14d6202575e28eb142e68a8e91d80b34d51e21f55e08b0ea7d78d3d7215b4561c14ef1f16e282ad629111dd9a10e8516e2dd5aaf099a82b93d88aae51e1726f28a7d5b9de0b13)))
(br 121
(br 136
(br 95
(k 7 10 0x618eb4ee4b4d17278c748e9314551d5c93b2628ea6ceb92a744cd7275986ad1259d84ea1e3a23b1b61b149b90f3ac62a6b5b18a4dceb45a089b1ee6601cc9b458dcdd860ef454de4acd23a1ed3b66986ed)
(k 7 10 0x5cab430ca0986b95688dabcc362861c6ceb668af30dda771d649ca5629611aceb46d9a314a0ab57224e2b63ac524e4ce36cd19aed9ba3c0e292d148eae61e495459385159a7119a8eae452a2a8299b5d0ad828756695b2034562d042c458a74c52d2a0b368a78c963e9b))
(br 130
(k 7 11 0x304c32e50e579233b8851aa8d9dc8095f27a7a6c3ad1b3b8619dc3b4e23b60246d0f5ca1d0abf09989da09dd3611eb70d54753625525578d55c986775d8a52e4c326eb624a4bae41c4eec32827689b92c9e371f)
(k 7 11 0xb71720af6abae4a2bc2752a56972b78e9dc58a3e47e3a2c4a592a6c4c5410879b91b3ba663a475da1d6c52944c94acd16f1d3b64abf0af4c845a831f11f23f419393575a645363eb162892c7d9a25c75cdc47d3756c9c142871de36788eb9bc8c5f8993ad5ab78e85793b66c7c334af8fc6ddb01)))
(br 135
(br 130
(k 7 11 0x4695ab95bc7c1434aaad1b578ab22d72282d528e76c6c8d8b7a09daad0f65796e55ae626770854391b2664c51d92d0c1ecfa8dc4cee9b092a751b8e941495d608b42a1c21d3a22d1a775cafc2c6d6274d510b1b13a8da6e3a22c9d21446cee2b73d0b6bf42a1c8e8889d53a5685d4c43ac750a9b5c8163493b90b1b898a9a044f5628ea271b5794515a6ac445264692a1492abdd6a7)
(k 6 8 0x58b14cd14e28a9dcb58a136c51d44dc944f9413aa9d9b1123628b1f9da2647c899dc314af8da9c9dafd9aed))
(k 7 11 0xc5334283454959b111251428d282755f855a374748d8a16e99075a091aa756c741dd4f12513e80d3cef1b49d3613e8e95b5b1aa6295a2b50b4328a6a92540453d6349428ad88c8c2b6225789e8ada4a15113a85ca14af92c6d4e27523101526462b33d404a0c9429cea92d26368509f4e89d085539874556c457e246a384953ad55b9dc356ba29c9f4e8a756c44a38912b56e53abe2705))))))
(br 131
(br 102
(k 7 11 0x3542867211ed556c54518ea3555b091722e64e54c22c9b61d1440942d511e9509b8f88d5788150ae62af30af47e2a8d893c7c969dd224b42551a776082acf448b55431d0b93d8d530cf74889b24462a6e812e448b5489a66978fb4cdaa8f5688714e4391e6311e489dca58c32970b2687562a2e3a25a7323c315173723a85ae5e711)
(br 106
(br 142
(k 6 9 0x23e50a2279085a2924428c24566223c9b2148b8892d0a72ec55425b08f24c4aa1cc228623c9ba5c56222bca726d626d27a4b48b6289b29d6291)
(k 7 10 0x424a88b744a7a44d4796c445c8ba26cb92544d9725b06322cba91968952328a9f69b11544536c32e4dabb1491368cabe1208d61a9c36ae62a09145c244daec4d976af092a882ed654209a4adad16c396bcc544234b7312862a2dc489dc3085f4092d48a4c4690248abe122665b1361e46d5ca3c9318689216424ee44d090b729d132731a4622ad))
(br 98
(br 136
(k 7 11 0x28c789722fa1c5ca6c939452ad862b4be8084da9499a3d722e4808c342d5b4589d9c969ee5390b44d8621d1d7d9130912faa22ac9329ceb37848f10c37995b4544e66630a0ae4b5abc20279cb6d6c3a2a1242d4b8e9dc42c96a16c38090b216176d6c37989bbed0b50c5561285d2e3a8b)
(k 7 10 0x1274248db0c0ba8b1d6128dc7493a1209130cc6751628b8ea1456a3a46cf1474922172715b1b122122a524c76aeaf045a7a4e46d863ed278e927a691b1465391e173a0c75172785c7c4895a2c4ad956c38094120246cc6c349c488b713829091374c89b1364922d02c379848a028b1561de6e46d0e134ab45ac44589e2e453a44c33185b899d63b2d))
(br 86
(br 142
(k 6 10 0x9b23c931094552d203579b884a5a8a96d7217c4928c9130460a86368d2369683c8cb01a283ba44af2a6a29cd6e9918624c499374539824d86c18d8c12541dd769326d7275)
(k 7 10 0xb681136578404ea8161d142d91ab91422348157c2c619722e4af26d2f42c3288150b0e8b1110129d130753ed769b102af12624ceac3a28a0c4c2147724d8254522c38d8c144424e4e1962a2a6933ad1446885478bb3ed261d5364912d80a449c8609d501968c18a861c04505014453675a296d7305))
(k 7 10 0x1114e42e622bb045bc430e226d23e8d5cbcc4792aaba3e23c9549839abca322cbf26d6255d31075aba3e49b04bd917115cc741e2b13e8b1a6889a1c80ae42ed822e602c30fa3c522404458ab19586bba2ac65a3ec8b30c4a9b4788bb888bb589f54a49c53abc78b0c30cee2be37130c13c4ea4891579822e4f5780ae51b05)))))
(br 125
(br 155
(br 86
(k 7 11 0x47c8dc2480931405ee8d8a0a03578487524444c7316e8f4cc065b1d0a1202993548136a8a405d71512e318c52bcee1ccc32bd3e0c5399726693c4b54e424ef571674993e3babcb61f44fb0c39902af2e41cc7b4b92647b34da16e630cd4083d6a9dd2311)
(k 7 12 0x28a76c045d9220f3a2cb58a18a7766c44768776698a3b4d50cac59688b2848f1dc7d194c5a2c7454e3a76823ca71d369d64042e4c545c74bb0a562a7e8b1525a18acd3c480cb45b942354a55c86b194406ae7762c263a1db2d514eb8ad3c2228da2ac31228ac7447badaa11e50c748da459a09f2462309454196128ac758b3d))
(br 123
(k 6 10 0x4aa031da991166a3c25e99a771162bc4ada921de4a8a84f51e4dc74ad13644cbe224c5151423bc951d8581da9b2253e850631ad22a11864b4915d9de26d5)
(br 143
(br 133
(k 2 2 0xd514ac5)
(br 45
(k 6 11 0x11e57d5c1ee8a789aa1aa8da6c8fa386aa0b4949478c06ae7725e51ca3aa624ab63620a3a91aad5c9e222497c4daa47a9c5288aa3c56b559a1aa652fcad5c8ad2e55eb7)
(k 7 12 0x1d6d52a611ab9b3a5c5ca36355d7471aa45572b711d479aa173051722ec8f2068b019684d9d62848d66a3cb907b999d6d506327d1e35466a3cee54d474b94e3556f458a88d27ca3826ae52e22d6f1d222c51d64d94e47622d578d8c66972126b9a292222eae2e426d72792371323d4e45423d9b4517eb922ad523a6abc56e45)))
(br 151
(br 133
(k 4 5 0xc5334b9040ab622d51aaf1)
(br 67
(k 7 10 0x20a46ae4f135478c7420b2d5c827cb5ab131aa355e23c4998812d88996cdad596c648299a8e8524da9b17c3ccda24a9c9e2146299a93284c618a8523aa12bd3f1b0b98e85c9e30928f450bfa29731d628479731d668bb25a2128936a7c5898a9ec75ab11)
(k 6 9 0x4644b91d53c6c544914994257c24898d58ca3b2d2262beae2221ce3a2e5113ab3457a1296a22ad2268e9720da8961b554e1ab19444498f6478eb45c756e5b)))
(br 141
(k 7 11 0x84a3a66d252d0c3499494b54e4513e899133b84b586ed11350c75115396c46612a28bf8e84719a8e9765ca6c5091da4a5a88a9c9e4f466c6466a24c63b52d1455458b112853e05b61976d512a92b149292a23d7e62b346a962474eb628d55d93cee87)
(k 6 12 0x46ae4a6a292a829db1511e7890930ccd6ac645c8a113c9f1ddaa355e31d28a315e2314cd2b57227c776ac444468a44572142849d69f28a48a12759ddab13))))))
(br 123
(br 137
(k 6 8 0xcd31447ab4315562b66e2244f9768f0c33b53e9b6aa1412261cdd5a2ad9a1da9115a4fb0daaa119a2adda136b1176619da913adaa77)
(k 7 11 0x22284b544754a425dac123a216124ed2747456c2622c5222cd23a8a88584a0247582eb0d58484bdab438a899b56229b2164051118a52c2d1e44449e2244616c5788eb31431522314a5519d709146215d71518a668a324484a2aeb42909146c3335430b01ac7b23e4e91628a35288f66c466ebf))
(br 133
(br 143
(k 7 13 0xad25c77102a7354cd17253c44aba6e53c74a084c9e43ad058b010b923c669aa3353ea71aa77abce46286186195f4553c655a4dd2566856d160b1b0d54a94f5c8b9888d53164a23aad24ac547829b1431ab54e27c4faa741065ae8ad204b90b91f5028fa0b160214a48c6c3e8c32bd5b45080ab68ab982c9c5295e5c9aa2025794b5d6285c91e5fa963af1)
(br 155
(k 7 11 0x355250a74f8c5514ee27c74cd0c5222ad5388f29c5f9112bd5ac580c9c2fe3a3b8409dcae91da2b1602eb4543154e33488b157e1aa13d8b4518b573b8ab9dcaf11d3b97e2655ac58094909dab532c50a72dc9756b542786a95aa7aba1462a028e86a9027756abdd7090bf8e81de7688afc578af40a22a762884a3ab72ec8ea9daaf1)
(k 6 11 0xf118a669aa56c246aa2a2bde34f1d67894215a66bae22bf15a2be0b1311227e7a56840b14d518a9f15b4928433448b54ad31abe9e13eaf446264046295b4928480c457f27)))
(br 121
(br 136
(k 6 11 0x1ccc35694107321d7f09087076734fa9c538eec362861afc7766cdc0d6a756c9c5f9366191b075a2c7429d7227d87155691b1365ca3a8f1868ea958a26ca29731517e47972eb2829bc6d9b1f)
(br 128
(k 7 11 0xbf26ddb09474459d61164fb14969421425d1e45b4fab4a9bb5360cac511e1d68f8eab66f27186235724745da7727136619724168b1528a2362aeb5688b061a05273c9e33b24e49d1e9b0a2a3d32504c340bad8a23c9dc9ddb1f)
(br 130
(k 6 8 0x1d7410852bd36172855f8b9214af53cbc53c9c93856a9c60a568a29493a6caf78853b0c4d92a53c9e361453b97e7d0f14c62a8d2368aab5731f)
(k 7 10 0x8d93393ae4668af6ac9421e3618a6ac665e938ed11e5c9e2c511a21d8ad5a7a9c24a852865ebf19a22456d45aa4eceb54496d6d8a504c12855723291768568ee61b543b92d8c93b3ad5ac52768d8774653b46cda48bb54e0b63b946cd0ee52b1491bb57f37))))
(k 7 11 0x1aaa710a88afc3148f2fc60ab63b3711d06a9dea2ad9bc8c4449f6a8772bd1156c4c08d2b4ee539115fd1e3629cbf17e854464e15a7713e56abc56c46270511d628a483ba3677152e2299830956823cf15f847ab66f1d415119391d414829dcaf446260c391c544de2a5068b1d162455458eb163f01)))))))))))
(br 134
(br 74
(br 131
(br 97
(br 96
(k 6 10 0x3baeca31721dca366ca44d9464755a8d0f5266a29517aa4d5a53846a4d47050a0cad465d9274588323c47a2d421bc6b24e6d22c730dabb499157aa944582ea46731f51d3b9454cd0ab1)
(k 7 11 0x2c45c8b96a83b94257ac62a6d129408a15c8a16a93526a21eb32d2b2a0905246bba88ac98c79dacbb24d145d88aa5abb2f94e4d5073358a1410b297a8bb5c88caec2b50a4d5235dcb48590b5dabd62fd15a9082be42d5294e21dc1dd5673214214f59a92b1be52a31aa9a92d94abd0214628e52813544188f45a9542cd))
(br 102
(k 7 11 0xa185aec8abcc2475120576d52464e616c90698e8c111d42d4f5da854a16f216aa2c2842b616af528a13063a6a8484ef1d13655c8c34a3b1b03bd5e730b64a9c1e6453d4578c22bcfb0b408af2ec43d563da166f296521ec34c8c3ecbc7ac2c304ee50ca59226ca12dc4d5eabb256af6accc42e729590b4ae6a3a88595a1fe56af529aa8e855bc44db0455a859317)
(br 122
(k 7 13 0x1d4c22054ead25a2761e136619092b7881d4f242a041d60af11024a50535526858d55d8a0a0478c153661999410d5aec846a94aa114a1fc296725dcce0af145ae442c7d216a778b2479a568584d9773321ea715a5b93343d4e5114e147419593685a060a414a8a730b475415284da5e85ccc5253645616a750592c1)
(br 92
(br 139
(k 5 8 0x2ad1b10b3f9d446d5e46d26558fd22a754dab41fe2a26de2c91831d)
(br 69
(k 6 9 0x2c42c5e30549c50a3e2141fbc56206996cac87c7e0a43d218ed04949e624ec13c60a1272124ec18ed744b60a305218e91d26b330b12866a52c2c3c4ea2ac8d76163152468fbc5e74f)
(br 153
(k 6 9 0x12342c7b115192f13c90aab25224c773aa6c649aa2849a9dceabb0a1504f152a0a2bc3690abb5886087578c144153a57887aad0ab137d142be1624cf610530a4c852bd3624c4995e5098c85cad7727)
(k 7 11 0xbb2ac2ed829312d589e2af11d8da1655891d6c3f94d766311d8d95642d1d48d767711d8d8bb9690b48c102589dd771b0b14e982305762c50a2c5e32ba288d95650d235d9dd2b8791b1929cc843061e90c741d50f4750b8d8ab26e4624c9b162af95d14df41))))
(k 7 10 0x2b4829929791ac12c42ee423c88fac5e242d290a9a9c8b94a4c2168b94a8582a51622824154145e72b14e8bb0a153b264221ea70b15d9dca113a53a4c5890a45cbb192a749a6c878bb23d421ccbb15d45a2f2949a95831d145409aa2573310b1d2168e90b5d8f14b5e642d3510b059986f176b73f44750b37a14f1a0d1562af)))))
(br 137
(br 122
(k 7 11 0x7976c846113a0fe42bdd868125a2ec2baf7769e642d51864ccc3948bb30ca0addaacd1369a89b4092112b475ee156773dcb787d04de06d216528ebdd86b90f21b450ccca706f7ba1f4166b2450512283514554a2728130c8791d75a9e0a13685a9d92c1)
(br 123
(br 80
(k 6 12 0x2ec64b04506168ea2eb916eb5ac4205725896e2e4b13a8ed2dcce183352c5921ed774f19a608874549d588cd64d8447535928c1294cd8b9da27cbb6199433576325721866d1863ea1464a756277)
(k 7 11 0x3244559226d72791922829b58a744751ecd1626485bb34ad15a4dae4b194cb421e58666cd64840b34d53b476b25760c966c5ced17660b0d5a0c94b93a6f2526aa6d7223ac1117b59929d07d6096b0fac94ecec2d664a762f2d589dc176cd28285986b919b354084dae5aa2168edf44f855ae47d3bdac30cfb35589da85))
(br 117
(k 6 9 0xb94098335053c7e46554accb62eb118248d6230448d1d42ac54f0117249c972bc49ca745e5a53c9fa9d179ca15622e58305)
(k 7 12 0x8506f5bb345593626c6ab3652a7042a9d62fd02068221e02b90579bc7d3b8ab53ac50a2e41f4ee26e4e5bac53a47c1dd36a760c14242af5686d45592ed0c9a28609aa6499aa7909450b74eabe0a2e457b340ef0115ead5ca345ba3e5c95a102ad57a9445d0a176b73b88d8f82ed6e7757ac5fb0b))))
(br 117
(br 88
(br 83
(k 6 10 0x1e7612246091d78c64464da7e92345c42cf3474a71f789a445a3222e91a3a8b1171978a8442d177e9e2af22e8e92747e020829a517013ce9e25b5924648e0b45448409ac414d28e9cd5a85)
(k 7 10 0x918f1858a57984d5599cbc62e9710b3ce3212ca595852bcd0b8f895ae46914a8b1e6af999594644ed5e0a7394bbc41ed2f3715e10b35aba772b8b92745c232fd4bc7c429833761a0c1862e080a5e46533cd164152945c4bc7d3a1e28dc5d5e9b))
(br 96
(k 7 10 0x5696f330774fc5c478774f88f51b0c7a8f5568f54f9e6a7079c654e669732908f9e6770f33ba6d7226c3ccad5c9de6a2844da4c5b9de3a8d09b5c843d02a74291710fa2a3aa728a8e88d30d732b499330eec30ad43d1d0ce9f93842e724fc9e9ea77ac1441420e2e82a4ca1a891f3cd050e64acf51463b6526829c8f20e324da4c186cd79a8652a5)
(br 92
(k 7 13 0x202798c345d5a3548b1e6c37a88143d013cc80cd466a42d53bcdc789e6808368f28d30e52485aa242f308f52a2c25de6c37a8c356c7c57905479213c42952e5791e5bca478c14d209794c84909e422eaf9abc51a33494a47216a86d2143cd429761cac3c66a12ea512e8d356461ef2b43cf3406524042750193bc60a1fa9ca043a88d95bc62e9b)
(k 6 10 0xf51299ca14b703b9e54e1fa42a0586ad252156539dc938e83dc7740ab485a46a76a80a697408e31f24c26e14e3e9779a854a474d51018e9e6206568f23a6aa9d6ecd))))
(br 123
(br 77
(br 149
(k 6 12 0x969b49d13a7890e274de96ae433466b54c12c44082c4db29474deb99d837916b9799dc409825ca14768cd1f48d4743e941474dea56087923a610f24e9bd729313306f29d0572609daf5)
(k 7 12 0x80a3a5452d56c5c10a49ca4ed1dd5a1dc8524e3b330b91264745cca4eec12c666f30438de4eced624a4b39162762f3b5c87993e30e2ec11aabb11766899ca51760ab44cd29b389d8bae526334b9172d53b50a1293559aad2c499a522c52919ad58bae4ee176102ad61ca45dbb5eb43))
(br 149
(br 122
(k 6 10 0x64bc51d1aa23b21284f15c8f164a2c7891d4a572294c9475833319a78878b2576274cd5b8c90dea56087890a8b1566f5cd041772156992ed)
(k 7 13 0x78ac4508eec10da788bb0fa47b052632422d1778ac44ed1d504fac150a943c92e4284ee82bb13b49ca6b75084e98317498252a094d4296d3d2712550506788db3b0a19093b78c751e42c94894cceca96d3c274f149c744e9214548ea82f179864ac57655ceceeb917214252d05765b8c926729266d510a325424cd271d4791d4d49ab54999aa9aa042ae6a1b4ad79b24eecd))
(k 6 9 0x334a514ac12c445ae4ad0bba090b999daf50f5508cd10b7ab054a0f59ab04855688530562c30cd558f5335763d4a5608ab4753b081324ee568d57ac2c56bcd728f)))
(br 121
(br 83
(k 6 9 0x454792723991f43e2ac1026e3ef15894543c589269b14249a95831d14543e2a78abc11f36ac62a25ab14288dcdc52c7d82c322a909aa6491556d3714b1f1169d905324a54dc3d82f5)
(br 155
(k 7 11 0x1e2b10eec117609d94cdab17889da2d82a512d4857629582f50b7142979595a16e8b117217a8c10b14e9830f11d354c245c845b8ea4699212e1b517454cd62f13bae45287aa5d7229e4cdea8f5d95a1927d25a8b5b887a4c6a9021ed0b64aecad0c945adceecd19a304ee252c12b2b19683d6526aa04ed0f54ba9642c3)
(br 143
(br 91
(k 6 10 0x45445b0445bc41f445a9582f512e257153e82c62a04b36cfde2773d516b90a34ed0b378fa474c929516cd14a7696295a1622a66cad0b2eceeaf)
(br 75
(k 7 10 0xf5176cd08b1adea22ceeb91727324a2c51613ab92aea2a66b18e99a14abb2e452b05ea9b102378cd9985d9dc9b929daaf22a0bb249468113350a959a14258ccca3106a56082059ad53b44d9ea8ca9642c3)
(k 7 11 0xcd45a94b114abb1eab90cd85abc3b4b13689fae45797258d15e21264dae4b120a64962bb2be660c95db34c31163553661ae46a9daaf9085c99a9b0c92c666bb878b1176f509aa04c95db344588b5d86f22d36b92b23c66a234812427899a6fa0a6676abeae77)))
(br 149
(k 7 13 0x58861c846d5c95e870cd2e4c3508c3485ea4849b57a5c182f54d8a111ef56195e13661ac423c6b10a485413c4d29b2484da1490a82f536ae436abd0e26cc31e261ac41b41da2c8e962614d986b907d30d02acabcee142a5242484ee50ae43b62a3b64250582f5116969ea3251d3bb34668cd3babd6f3f)
(k 6 9 0x3b8931215cbd48515e455217aa5e5e334c12668aae4b1182589258aa66769de1e1e2b924c5ca14267578d9de9e9b)))))
(br 133
(br 143
(br 126
(k 6 9 0x2b602b91015c878c5d9a811867a8a7c04f522ead5c8c366ca4569e2224ad578c13c5eaa51862e4c32bd1a4d457d15e2b1)
(br 120
(k 7 12 0xb764b345ba943b83257252a3d2e07764b34b92956e14aa32bc5c992971825ca3c515050eb355c962156334f55dd5d92773ed3c2dd6225cb7268c12ec45912b76697257847aae5bae4408ab6488b5bb34ee14ac128aabae41f6ae51b2445addeb4113947444b254a1d444a94448eec966852b049fa7215675a2b25eaa70555285b9dd7214b39668cd2e4da3354717)
(k 6 9 0xaf0eeb930c29d92cd09aae58216f1d354a2b259a17261b060a14ac119a325827d0c966905474c960a9deb270ad1dd723259b21)))
(br 83
(k 7 9 0x1e2b13042c542a522a7e8ad42982c308e9aa46d2164c0676cd1fa66ab63c63a0fd3c56266d3e022055aaf09f4758220449d0252b055a29244b0460c544fd339aa3a8a89b8a3adce5490eb6193bc592f5)
(br 149
(k 7 12 0xaf172192a16099a186a12be43010ab5c8b9588813042668bd5e3a45e6ab923a9393345eaeb15081dd92cd2943bae6760b9092b1ab9471757bc49986d266c152992266a10c999b043054a6ad464e1515054ac10eea08b594c8ea829aa3e66b924e0ea8aa3d2e3bb25e2f5)
(k 6 9 0x294429015088e992f13b95ab930c474bb32516324fa61bd46695a45d270793bc745299a57c65e220256cecaf7e86096e8b1aa2bcad40845b054a64ccc52b0dea83))))
(br 122
(k 7 11 0xd53243ba6e48c21d825bc165611655a466720a919dc5d99ab78fd043063a24ec18282149d1857260c14ee1831d0615c86f21c7760c1537330c18e84db060a14166b244d837a6ca09aeb6c191a9c1457603b9e577216a992ed)
(k 7 12 0xa4a5a8a8dac92c494b0445d626aabc08baecae521064555f2b2569b8bae426e2e538ea29c9288923ead26d4f2314e52537176485bc5ca76ab34515175883054f3b529292b494a2e9b5c9410813054b2966bf412b57ac428b012c65640536b9428475274dac4b94e94524ca509347d371d0778f893a2e9347c774dae58305))))))))
(br 79
(br 86
(br 83
(br 117
(k 7 9 0x40511274ada865f8834ea0423e93cd48fa4f11419e426a96a7313558491447d399272b68fd5d433cd06b11277a84fe46858e820ce68558923127ada4c202a8c8cd32d21689a4623e4ef58288123c0d33b3c93b47d2736a0c8ba469f88385a154ac1)
(k 7 10 0x192f529460992cd21210ac17a99aab0829dcf53c9621e48560a6c849365299a162734ed131da9b42c6c24ce642849b0485529861023688fbd4f242b0536f305549fa8b417ea158616c23c93a0cd2c1127828c1ab8b17ea154a0c9a2b0515192184794093532582fd7a8325fb3f49c3d593571ea8924e7ea159b0b))
(br 137
(k 7 10 0x13f4e5fac909d2164e3bac48790f3f66e4bd04183694b5ee4e49d3349aa0a52b05d64d496ac4c916254582a57ec5c103352958212d75c5c75c8d630922a1437ba6ca526e9393f28a42cd5eef560bb49b833503352962e2148393830440b34ee7f28c40982968ed25b11a2896cd5fa51a15eec3)
(br 65
(k 7 12 0xf70f1d69723a0a58ecdc185534ee3b2b7b9d60589cccd296773726e3555929460cd5ef2b79c248aa1249caf26c93cae1e26c50830896a9b05eb2b7bbb485875bce3e42e6e414eb93851617377bb0c0c187c9d1d4d852c9d1d135abc265614b3740429656424a55fbde7645452986fd85860d8d3b14660cadd717)
(br 128
(k 7 10 0x21261c6d3b19a61c2c61bac7595e0c987c5d9a1b4c11d6cd61cac7599a0c185c9d3761a3c8d8799d92b48dd635429a146ac259a13b84a0435502cd61afc849d6424ed87860bb4eb9383cc9c93a1266cae2e4adee9b)
(br 155
(k 6 10 0x879e72b76bd42c4af95c248b8d584b34214cd79b0c334857989dc25ee8f084bcc1631d84bde761daf705b84986f395853d3b0c2589ce1221586f38d8fd3d48bb3451b0e16bf)
(k 7 11 0x76c9c76860bb536f71270ed849e630e16759de3e1db0f49c24ec176bdc3069e19af7a1c5c1830f0f560bddda3de2e183173ce9e3b4d8eb22e93c2c3ccf79da3649e16530f745cf68d8c375d0c14690c24c37ba3630dd6858ed7f49))))))
(br 88
(br 82
(k 7 11 0x8300ff1795bdd068508541c248590b8f8f345e564add6f10eb4591f7e8849e2a13691f60a6c4e8bb3ad0a3ccf743cfd92860ced0f3f62e25cc11b49d90f5d8538d9d68584afc143153c4da20c810eb1e26d4189b2046d45c7d824ec5f8b71b20a11357789fb0b24e23e93a0d7e22c8344bad0aa7)
(k 6 9 0x40ced1b42d1311b44bac48dd6bf1e68787d75a742bc8794f139c841ce422672a7759131064d94eeb8a8bf23e3b881579b425f0f5fa1612d5))
(br 96
(br 82
(br 83
(k 7 13 0x4ec215370509b42c6c486763c48a9e31f43d361cc872769321636f3036a2c818f88b508f116d0a1053c63e690daa11e285b08852867a3c4a18c878a149da4e835f92713a93d5c8fbf5eb0b10649c0b75794aca9b12739906bf4292724f5b498791b4bf4f5423c51b0e678bcc3cd06bf0fd334f13c927334f136c663e44d2313f50535428f33993578c7c3391347c9deaeb)
(k 7 11 0x1ea851e68b89745d167687bd144bc84eb1b58683127459276192b3b5ee24e8b30dd68f10924a76d0e1e758a1926ed3ae4e286ed226c37b8f755d1f50c1cc8fa766d214872515746dd74944e2e9b1632168dc7442906a4c9d3b8b88d9d68d21c92a143acf32691b4ee6e8127683848f73cc7b850cdde6bb1422164a28af743d1f41caddabf))
(k 7 12 0x14e194f53dd42c92527aa0421675afcf55384a6269b2fc1e6eb53bd5022fc8330c49e16878ab91f2713da7c8dd6a7829092264d97e26cc350bdc5f8bf29dea4151d42453976f5282a49493d687134dc3dda85192768810bb7abb57e3b50520a42c748e88e8d32382bac64b3443c22ceb43d0234c8e0a3cddaf553a74929137687bbb58644cc309392a0aeb34875a3cbf1ee87a0a9b8e93517e4dbb6128d))
(br 100
(k 5 10 0x3349d092c7d0f3d43d682f7668cd44d3a26d4abb115769250ef173d59a3347ea3536af)
(br 102
(br 80
(br 95
(k 7 13 0x11665021603273c68a909217989f94593c2d4328b3b7b84bc94f528a8575c448b8aba8a75a14f58883c6167996c799177b9b66a810da2128b8eb6194e6d24a5399d0a424a73ca94909577b853a161ed5)
(k 7 10 0x3b9d68529c8ba6e539e60da8326dee1ee8375a9452849d3761c441de2e20d86812961627e8321625d071f1029b79abc3d47ba15861137b9dc9b9283dd87111574dde64dc84c4def3540844c5f7ba6d4abb))
(k 5 7 0x88902bf040bdc7bb0d3653878a9c3c54e1e28561a24799ee3ce128ba057ea5))
(k 6 9 0x13626ce30908f26ce3211027b9d6852124288b424ed3caec485092150245c40c24798bb87bb4f2bf0837588a8a79cbad0a07a94a3dd36ed909e42d9ee294f587a157ea1))))))
(br 69
(br 92
(br 131
(br 82
(k 7 12 0x2742ed0f50c54409621b543091768a88d506125061ec12729588fbcc1d44d79d968a0691d6caf30a6bb99bc487976fd053a152110a7ab045dc44f2454f50c3589828546a0a30487a14ac8ce30e5679a1f1513748cbe33aed422747507561cac3d51129aec8886da485fbf92f50c91ccecaf378dec286121d5e217c8e8bbaba1e533c90522b2b4750f0fabb6085099c87a9c61a3d0aab)
(br 78
(k 6 8 0x14278bcc7a9431d145a09211772d1eaf1889d44750a8a850ca49c9e3417aa3496a2a17f594443badee6b10b13061e1a51110f34b04a2a9eb19683a8d2a7a4f331fde305)
(k 7 12 0x14e4750f5591120aa72acea267354acf343d027ea14968ab6088fa5a49ccde20e24e502a72728aaac4a50a8aa8495a0af17a85bbd42c4cf3543dfa8d25288a3a4754e26a8883acbe5a814d842aca888f32ee6a8150b3442410249d6e1242c3c84bcd4e4541d5eb0933440a228510a3687595cb53645442c24cd4743e90abb12d8490b0f55879c5487a5a8523a79b3542d5)))
(br 121
(br 59
(k 7 11 0x4ce3ef107129c8aa851af507ac44998fa36b2542cd12191893958cd425219b8a787b547a8229d6f13d6225152123ef1176668f71d73f78c44ea12f230f5a19d6b718293468f1454a0d15624cc78bac8fc3e0a114751334850f8a8f1484eb3b22a47de34f23e888a1a56551b47590d15929d)
(br 77
(k 6 10 0x2743492b36a947b9d4298d2649828d0f14865e8786d3c4516cf3f9593b2852fa787aa8b2b053509eb2f0694e82cd754a3d51b1f4b8853d44694b1f538d50bea121499d3c8aa827890a50cadef7b)
(k 7 12 0x6088d7aa845ba942154a15c75a5d4213a529d6978f8b714a348da295860d2a575a5e562dc4b96f1f0c15b8c32744ea94eb4bcddea8309aa059a6a84456e75256a7b253a3acf52dc7596e7bcac4e8a184a424ed2b78cdd4a8f0eb55d42193333ae76454a1ded3b43c7584e4eb529aaa1214a73747e7a45490945425214a5d73712143e764cc8a9b4a9aaeaca0ef62948d75c7deaa7)))
(br 117
(br 149
(k 6 11 0x6690af719a6a93a610977892d93c4413b2d93c144e860a8a84a14cdaba6e5152e2c4973356f2318225ca628430d06a53396f17)
(k 7 12 0x5f858cd4a59bc2c2c66a8894b2714b170f593858a148d2963e14ef508d789832d828f553cbf1623d54b3711a588ea52c7e161053c69ea711a9a86752c7c5acea9b8bce442c4b54f235895f115214f1539574dc8c47d2e077aba154f0b2164b64f054685950a26ceb1166c04215ea1eaa726d4a58a2e949aa12d7a92da1a9c4eafe0b0f))
(br 123
(br 77
(k 6 8 0x8d23c25b6b8bb545891a19a36cadab590f5668fd42a2e4ac42c5daa8106d7a9423c5434291d47a949991725ebb4068711)
(k 7 12 0x30c13b97a228552cf44248552bd44ed5614288a773d2169dbd54a8f1424e8a110a5bcec9da165750997bd54a4ecd53d4852841bcea64a74508853c47f29e78cbcab7a909214f19da951e13a6f23a6aa4cc93bcac42845d6542a04b12342050ad550823cb7789d48d0f13ac441fa85ac8851d6225bac53abf))
(br 135
(k 6 9 0xa112b3b97e53cec42826e2b3b468a726d4afd0a726d2d428514ee4d97eb14e89b2941a65a8fa75830513942a1214ea5282c90a784b56462752113352b063a0a730a1424cc29d14e528694eb060af5)
(br 122
(k 6 10 0x1d4a578d64d50fd528a54ea0c3054a6485165e9714b3778a4f2b0f13f54a4e5453f6b31f02dde2266f1889d53abf23e4bd2724f372831f4189fa4e99bc63a3c4cd1e27ec7d92a7)
(k 7 11 0x3f44e94a2950a50a0c9d9012981d622f13f6b6a70bb325fb1f10a2747e992a50c94b83c672a55b9ae3e20285101429425353d3c9089d82845d4a2228fa952e830756494a8f78cac0eacd1599ba3e2de2e23ab720ac9a7a75e240478861a0d1a20d0ab111a53ca2c7d3ac97e9dc3f50a078c44eacd3f54e5085acb7444eaf14153abf)))))))
(br 88
(br 82
(br 83
(k 7 11 0x83a8441cf350c249dbf4859e6444224ce515e71f758f33248c9e6839d71123a79a84daf11e6648eb0d236c7482c3c3ade2f30dac98fb04475e27e893a0c1e3618e8b5a77179c94c82a25d641482a261e0eb29d3c8979884d5c93d1482ccd0f3f60e85)
(k 7 10 0x3ad3b95bdd07150f72569bc5cf341c24759273dc618c3999d71721675c7c4bdee799d73741bc4848134cf450be19e8a8510928af141915222f12f9b58707051146f17b841bac64bcc41c1e3e3dd071d75123e75a2e7ba0ef18888b9b5429b))
(k 7 11 0x246eb20e23f0b029d5e1278c8c41c5dd6a71092125fbad4e508c11d63dd0f1de12fd4da3441d7e1112dcfa15588bdd06bf7588ba22f741d051e2222f792a0b1d1e69188bbc62245d2323ef38a92324f1182bad369d079a9e3a26ca11154e54e8575879a5aa705b14e4d968973b9b43ac4d53a1612d5))
(br 96
(br 82
(br 83
(k 7 10 0x1051e31d0694663e50b2447cce8e91564bd48b8bfc2c8591f33c5e724dd2745c8c86b575eb1f8ebac828a18590524f0b4187aacb218ec1c429ea3d5d624876c7c853d5023d60b0f1e23d60ea193b4750b0eb4763f1941caea2a41bd6fe28428c6435915509ea792144b8e61d91525eaa509e269b295d3d592f3)
(k 7 10 0x2ecf31e6c921616375c5d864dd1f0c324bcd2e8326e16533b0c5966ebb358ab23a85aec4d66690b0cbe24f0b1274549ad14924849acccaec341c1c20dea4de3a958971eb276491d1278ec7c9396f2b75894ce49798630ecb2b042c26cb1d83a3c1eb432f8c9939d625de68b91f282f51775b23a595e65dd242b90a1fc57508aec75057aa0e0e9b))
(k 7 12 0x1e68114e2841e31f44a9e1629de6c92120d6a129dea22aa11eaa779bb40839aa8d0206550bcd92cd21e20e75a3d563ad073d493204204c3051052ac8187bb54e8520e758429e70930d420eb93a2e83a8d368d0a734a0e21e8514e4dc163a20e79c7479b259a1e72910b1d17e1e6694754f05759230f153adc418690eb7993949e1e8153c145f8a7828a7408a779bb5ea9d))
(br 100
(k 6 8 0x284f34ea6c7e90b78942f51ee26c8fa6eb77988f9219bbcc4d4daf708f7baad42cd1e64547bb35421fa47cf5788f587a9d56a5)
(br 102
(br 82
(k 6 10 0x41ceb3cc8891f44a9c799118393613641cec79c7d1209097e0e671ee2677f06790d960e8325e8f9ee485498388f9bbcd42c30fd428f33dc4449ba1759bf88aa127f4cd2110b37b2c1d42bb)
(k 7 9 0x3cc3ac7447d078ea9c88a3abf17e1d622444bf40aec47dd67b9391ab1d83949444d513a494d2484f76ac748e88f90aeb889ab015f8f33dc4dd862b6c33dc1c4057e4dde61b5ee454852436544428b3353e173583a0576a1))
(k 6 9 0x2128a90a8121226e7ac248540b0c9087aa23073c902bb1218e91d1233b50b0f7a883404f3041cce0e2fc837b9157988375a1586a1))))))
(br 59
(br 86
(br 137
(br 123
(k 7 11 0x1439aa22c3142ed07d3ad0a1da9ab0484933619da85468cd2227d0fa66c5c3ebb53aab0eb2ac7b8b81f4ed649ec8d2c6d645c32542889f616971698b9da1337aa044eac43d66a4eddac13da6c475350f59c99ac919b1199a124747b1a5da8f)
(br 135
(k 6 10 0xc91772309cc153ab70ab19a5dadd3a415366f01f53aab26c4eade0b334244491a42a3a234d594858a149d13a4db060aa710a468bb2dc42abd422ec2856e2dc7b5dbd53a123a1d9d36ed)
(k 7 11 0x30d4258cdd210c34783ca047ad051a3348d15e9d23c484a21d4c2976491f58bf48892e50d4e4444d5113d9234451e7d19a4eadc3060a88a468d83ca249d5ba9e7e14e84a34505152151b0b3551d9b840a22b926a82b04469424eade2eeb)))
(br 83
(br 117
(k 6 9 0x790ea55926611ab2103cc7e6a2363a82c044e9128b844cfc798fc441a49382b0423ef51eb056088aa34f227e4deb28d428f54153a81)
(br 133
(k 6 9 0x9d1eb151453555e23e6aa5d7321085469862048aa8ac95780a635d3e523263e817abf4242c94b890b2512cd)
(k 7 11 0x1cd3319b431726695f1b058a248d2d9562c4830ed355122151a539b8ed1fa66aae873b105476869b13a42929102468f3151721e68a4edeb210f2a1c3d360794d95e61d153b53d378dbcc2366a215626a8c3828938e92319a4eccc4298666d0d560691fac930d0464c8490a67110f53c93a3f50a812c47aa5258891bd592266f582842cf5298eb053707)))
(br 92
(br 139
(k 6 9 0x22a7904540a144294f3ae6ac115e5ba743f515334fe3ad15415824153a93115162fd85941445d6972564ac469ab437b8215028890560914617592d425290c27919258bf60e9b)
(br 97
(k 6 9 0x1628520ec1216214c195a3e08d9a9aaeb9b894a0a88ccc5d86160cae0e8f0fe2365dc1cf760a4c2ec60a2240a160e25299c1dee9b)
(br 132
(k 5 7 0xa0c1c41e6a8d12e79ac48d8af25e561ccbb1d6499849791b546a8ea235631d)
(br 153
(k 7 10 0x8eb04b10348f3454e9073dd9b11111204205eb2112ec17989320a7aa6e1e23a88bd488a15ee0d29b2acc115e415114dd1440905609634f839bc6495e1929ad3c799ef3b20aeb478eb4b9050f59492d3060a811e683cd479a9e53e0f231e62474f83b25364148ea0aab20aa0a3a7f23a1149d82b052661)
(k 7 10 0x5444eac442d2e4991d1ee75cad1f0123ac120a18225e8af31262c53b078d882a7466982938791b48c91cdc57cac9a9ab1f758ab850dea6ac7e42f325655c42d16362746190c1c4e926414f54dc3cdf41)))))
(br 128
(k 6 10 0x3dc3b6761db1f4ade63f616af08dbcd0fa089724c9b8bb34257457689da4daa1aa127578ecadee26a23c97a28cd6acdde7091fa0ff37799eec319a4169e247350799ba3f1d8489acdd86eb)
(br 155
(br 97
(k 6 9 0x1d6c107f215023ad828f19a3dd829307a9db334843a9626d5d875cfc41bdd0a3ac9aa1242c1d5ea1)
(br 117
(k 5 7 0x66a3c3e842a861260a3445d095083d53a9360c748499ad5)
(k 7 12 0x2040c31d3b576a126a8e8559765f11e5dceddac11565dac4126c1768ed46855a350225d6273126176932f8fd192192c18ea23331ee454fd859e74f3e82ecc2d5848ab2ec7309d5b9564989310aa15dcec2a72ba78852ee76f708f24eba4ad2e284c15dbcddaf50932fa3a64a22192a1282f30f708179d14f599c44fa2acfd8b91d0c240b5612cd042976ed50888a2e810fa8ba12a1839153f616af)))
(br 164
(br 131
(k 7 11 0x4441bd174dc744a6862ec649829b99bd40d58da6e2e09b40cd429eab2ec9b40ca51199b34a091a1d63a205aa13524699d54c2185769b58c243099a429621766d1aacd085cd458c7511a2a1542252812c48ea3582c3)
(k 7 10 0x18317246f31d699bdc24248dea8ebb61e253337b8355eecd8bd0c7ba1e3dd0f42dea222f743d1766849bdd8613a691d4334c34793a8175afc216af3ad3a46879b34eb498ed3ac379da56545336cef34d8ed06f3b4c34dbcd0b21261bad071f))
(k 7 12 0xbb24cbe37a123dddaf512637a12cd1e685879c26562133383abc1ec8124cc2eb20e1771f1335dc1d42c313f30e161da9d87a2e3ac999db0f45e8615e1bd3661bcc829db0f213172127699a758f34dbde560af2aa9b1bdeb3345c4d66623aa12c6570909b142bb9984991d50aee86176a1176c195b0e0f91)))))))
(br 92
(br 78
(br 130
(k 6 9 0x2eceb45304959772d12ba791f53e661fc325362edeb338389f8b7abd3c4ae9e7f16f3385bc42dc78c5e560ea5ba4af179bac0bb37d1562127392ed830f)
(br 100
(k 6 8 0x4a5171e243de7251e629e424ede226690a1ef392849a22f3a295442e9e42d177b93948545798f745ca7a76f327623c7fa7c2de275)
(br 88
(k 6 9 0x16e1765321eb792a8a4512e4ad3b17e1752f0b4189994c1f68345798fd1fb712aa9686fa0d15768522a41e5a2ec7f788f326c42cf3aca22bb2dee62ec8ba6e3675)
(k 7 12 0x788a77a8564938dd148dce43dd1b9ca8521173858937b8bf3ce36f13ac741e26f8584dbdc95bad0f8b8b716ea70f1a78f1759ea6f7983f9828327675c3c7a939454c1a7bce52236a1484c110a3de4a7abc63a8d1ea3c64a8b94e3d51d0a126675bc64a29deaf334853d152d1ee79a5acd15148444dee83d16824854296aec41a423f917758f73cd0b2568fa2eeb2a93329d178dbc4eb11))))
(br 70
(br 96
(k 4 4 0x203351d6878eb43d5705)
(br 66
(k 7 11 0xb111b42ceb2bca64cca0a52eb61a84426e23f4b4a667edc5869b0f38d8fd8589cd0479bc49bc05d626c4dbcc4ecb644cd64dc3c8a9e226a94c05fb0b282252fd8094178baf0e1369dc3c4a502eb1d7091d63cbc442d064d49aa770b80a1efdb8a9c08275284b19a90245d09266c39587bbc63a0a785bf48494eeb80895c5d09252809622c5019190540a9e1eab)
(k 7 12 0x1e69712e1ea64c8442d5f012abf482853c2cf32a9053d48ba56246eb26b0b809e642d92554b87bcac8da1664a57073fbc426a42d93155793532479bd4455e680b552e6d11523a9a9ab090f1b890f359bd363c44d5e28ac5c405ab0955885b2478878c2e03350f3999d7052a290a2a78bd54e79)))
(br 106
(k 7 12 0x334849d6791133f9d6850336826155a4c66a2a909ee1626d485e64ac8309ca43418fa6ef375a5c1e684a2ecd4085d3c8eb1394d502406830910946ce29f90e3cd0255a9c206d23fb0d0a9b0933e8799f4f23ccf713b276ab53a2f0f0c385a8245d0294bad2d1173f91787879a05d7154284b9744050255c5c4b84a61eab42a9c42e0225c93799f59aa1)
(k 7 12 0x1e21d67ba0ec3888f144478a229b1333dde288a84ea3ad0542c3ae82859073ad872b26626ca175bcd0f4085da0335041bc616b17ea144cd0244ceb88a3a0cec908b294451d498ab1bc7d1a4c922e3d8216266f1f616814b8855381e2a7889d49a86f1147b94a228490f08594bdc1d4de30bce82282453262e814d85160210f0b24a8b9eea23d4d3111350ce80a162e4d4fa8106d229073cd0b2ab2542cd))))
(br 88
(k 7 10 0x15628aaf85a9c30d097e8fd0fd61bc509368a72bcc30ab53c250a23a84a6d828d15e4d844cfaa110f89a3aa74291b25c9b84b5442d1b43d7e1767d8990724af357892bcc788f13aa0a3de4b1d07d8285dc444092e7b7bc4d369d)
(br 96
(br 83
(k 6 8 0x839e6c921eed08964b3455826d570f76902851d621eeb13987bd60a13b87bd5da2dc87a36ed8e8cd4ec83a6d929d)
(k 7 12 0xf3668ed7aa263cdd61eb051073cd9a26c929f63ac91ee1ee9b8991d26c8e8f6397abb5769d13b44dda226ed428c308580bad1a6690503dc4e1eed10f8281edeb0f76883a2692c8ced8e90744d929d0fa768f780a3536ab1254e9ea1e6eb0b792c751a1ee839078b9e6cd0f344cfaf56488508a976f73ec4c2362a2ec97234693289b21d0b0903eaedeec326e085899ae1e13f8ec4c1f5572b7bbd5daa1))
(br 100
(k 7 10 0x7abf5153c6164ecf51e3073cced4dabc3b5ea25685c1c92bcc42cf741cfeab1ea92892bcd0b3eaed9aa117641d36136ab111204a13eaee2629c839074d94eab28241cf399842cba26c8af392aed9a4943b50692bcd0724a44e1e839ec4560e1339dc95e6a1087bce7628af385a9d5e9d)
(br 102
(k 7 11 0xb72ec5bc743cd5e42d1341ca74acf35b83ccf7a09d4a2a057711126578f314580875c95e6bf07b838f792aec1773fb28f32eea280b0c4043ae4af35f9013cd866988909203171e680afc3cd0b9aa12bb20226af35789b8aa19c8b355d8f3222bb1d72942b0d021d685101879ee494c379afc809598790f20e0e494c379abdaaa1)
(k 5 7 0x1869720e3b5e65babc3b4899d67d8a97e791ea759374fc55a2a29cab9cbad8685)))))))
(br 139
(br 86
(br 102
(k 6 9 0x15615ea11d6a335c4c2855e558d70713a405462529abdd26bf2cea7a0e15696c1ceb2f9413257213af789929504c9356029b)
(br 132
(k 7 12 0x142b13b41846d0ed4d97ec1499414055e50cd4499422fc83a6c839d683404b63ae6f151da8a875d74759cd158f87f509131ac8329d5ea50c325a29c839d9a54640489a025b4d8a726d5ed51415ca028989b405132d883aac5f8d69329c61a8e6e85)
(k 7 11 0x304fd0eb9cc14d515e619d71526e26ec39c9054e8af216c33ae2a053a1562eb2bc49889a153615e29d0a8d85b0dfb590af7e893a73054553a26c93455827d22643ceb5387914e858a87947c8990653abc44d3630d4e857e8fd45475a728ac7c4da1582a515e29d0a608793048aabc9c9fa854d8968459c9fa8522a82b0526b9)))
(br 92
(k 7 11 0x1ac3f54a8312e0f2a11d68508575d3d4e530ab24cd612ed5294c141cac28656214972861624ca187afc5395633542192fd49c1c3546a99a1aaeb1fd0a759c8505ab093344299a6abdc424cd306aeeb9588580860c145084542a961e335929b)
(br 102
(k 5 9 0x8390141cd6af00fe5b3aa9586578c960a6c5187b87f28e16a53aa1e4548535602bf)
(k 7 11 0x20e4d97f1508361842c3c9da0d7f090c342a8421457a6dfa215aa0fa832fc4188343e0a2927d44cea9b4e92b43c4dbf44689b4e83aa9d0b391362154e29cce257274eceb41bc54a20e8514e4d89721e75a9cce04bd06566d41a943ad4e40536d584ac42154e11a4ea0ca494f0f4d8a70a787a6c3c57e4d8eb8fa0d4ac113609b7ea2a8d04da16a782a755ec9))))
(br 149
(br 118
(k 6 9 0x428f74257e5da94c9085529ea405360c33f90b097991310aa5424f57bab4529ea106f513752afc1a50e9b87893020d5a694d94b3b14a0be36d04834d93325e8356bd5eec1)
(br 97
(br 131
(k 7 10 0x8366a84610f533b04508b11eaad11e7aa95826d0adb48bf15a529568f26e6610b5694b65a2a1420c3690a5f49866909454949099ab34da8350abc08f52bd58215c3a9ad5a284889c42b90e4453535cdd9aa3)
(k 7 10 0x50b345c9299bbd426aa166823d2f4b8ce25cda8352bc42e4cd4b81654a3348556a3d299b8f193bac5c8855084d8cd41a94b11011ea52a0d9aa1142b94b885294a10f52142bb355a10aad5fa8c7a825afc8350a5e6ef3))
(br 132
(k 7 12 0x2c42dd5a23eaba9562eb0ad136b99a91f0855cd954a2ec43a1563070af304508a0c1d5eb90ae468853348a24c85282cd9b885335eaad9a8af1a43d4af979715a4af46cd54a26c25d424295ea558bcc5d97e5784ecd27aa3c9b28c4793649aec8aa02af56857a6d620af79d6c9a965136afa0cbd72d5)
(br 62
(k 7 10 0x52ac4d518278cd4589e3051827899a4d49d1579ab34f1508f1305eb0b2263ade22166acf53566c44589aa2c4c20c241672b14e90b14257b549b9724e543356687ac2c4dbcd82304c917e4dac5e34f1132b60a529ea4d4a509e28cc24cd2ef56089d95ea5182f57884dde6285ef350f35789b60bd4759e67bb559b41)
(br 55
(k 7 13 0x6495e34c15114da74d50f78995ead10b4464e2ddd689a9410f34c150b60bd42154a4b8c10f242982ad0f521616ab47921444c14dae426d3a6a8c9305ea27278ac420deac1528f509b2bc60a0deb07568bb136970af6a8977a9e44b92d3ad1e8514a26c977ab057341)
(k 6 10 0x6a91120aeb44d5a6918220a9a907a0b055af51364e896c447a8853d6ab291ef351eb4156b3429906252a0ab4be4b90b50485b0466aad1e505293cc26a828c1a0bd60e4a5eead0f7a0b3536b9))))))
(br 159
(br 83
(br 135
(k 6 8 0x10b0520aaf18244842aad5a0c142c15371310a809db3b0af16260a160aeb27632460c153630460c15d6f5)
(k 7 12 0x2fc5fae4d51fb391623f573011722755ec91151ccd20fd5c94a5312c6b1cd0a0e641ced5ead0c14194530515123a0a52fd5687ea34789827d64bd44150a3f482a1562609056a8850fd42ae60206134a8c349e429a144e927829390c17a95e6185a0c888617a95e1d50a6b20a7a84f21682a2247429cd5aeb))
(br 118
(k 5 6 0x192a11763dd5a3d582830f7568f560a3c568c12844edeead7a8f73cd4abf)
(br 97
(k 6 9 0x3d4a112e832ec93ab4479424192756bac12ea14194f4d851ab57ef7142172419371f162669215cafd2e53c2b6925cafdee29447ab4429e22252966a866ef3)
(br 62
(k 7 10 0xa68cd88cdc2b616828cd88c4c79866982f38f91189a6c60992569768f182788c17a89d758d515b11668c15cafc5699280a0a28c56abc5c95a788c960a3c5d95a5cafe161462750ebf23c9b79d3c3d4eb1ea8f9b878abc8f0f56099ab7066a6cf579a5e3e3d44ebc47594a20deac126a7a92f6ab357e1ee9b324ad15afd1113aa6a6a85bab5eacd0ad7ab062741)
(k 7 11 0x19a2b57275a3c7b860972f38fa6c7a99a3356e334b979880addd6404b97bafc2951e3dd362348f2755b1306495b1347866972f343d131e6f74d8f709b5cbcd7e15aeb2bc89a6c6089b906bf2bc9b56bd428d7e4d875a3c4a51147936f756b341d64a5eead47882a1450deaf325cf74dae4c333)))))
(br 49
(br 83
(k 7 11 0x6095f0f0da2e4f2309e2f309d568f564856c4c60bd61eab192182b92be0a0af529ab091871f4dc3046d5c8ad57d3de644c6aa0aaf87c6c6187eac4ad528d53f57224ead274f1888f11e4d5275420fd52972649ab072b55e27264b045698264c54f11295055a4dc78abb1f64bf5eb0b)
(br 95
(k 7 10 0x10f21213a5090952cce0e7b821e66cd1430979aec49c9718242a94a15c84e9467d139529421832756ccdea0a37a9433366842a9442a844dd2742ab440542cd61c2c79906878ad4043e98767938a3217270cd5ca5e3e2849d1e6a5061215e685ab66eeb)
(br 71
(k 7 9 0x3ccb70839e6a561b34c90f58990b418f564b043cd863acc38f87532442943013ce9e3ac61c2cf37a8a52ae0eb90a31d60f5867f186859b8c3214c1186eb9383ebd430ae4cd15b919e7091375190b42b0e0ead)
(k 7 11 0x3dc7a986f31727a95e285870b09d588f55c95aeb0ad2855e10b56a8e4e3cd6e186f30669fa9761c2c57866b0cb94bbad071f09d15ecd424ed19a9ca02c350841abca30c38590b57c9c4eadd5b1304995f37849862342bcfa9d212932f8bb09d1bc6199a12af30d063d49d3c457976cd176162bb79c244394619b0b19abb41b0d424e4a50fa9321261a857307))))
(br 169
(br 29
(br 131
(k 7 11 0x2e4cd19af317266b24648c34255a1926a9e57293061a8d5a5389d1274cd82a785817d727930417d5a9d33456b0d561e6c1121454cd79a1eb919a41582ad0a3306663054ec94dbd4425626689d3d4cd1eaa76487ea128d212455aa66a6d723cc30dfa9099b291e6828b93d4cd94a6d1b13a4851553c2d5aaf)
(br 83
(k 7 11 0x739d9ea2e4d522aad579571925c9aaaf182304d590a2af58fa6c57ab6305213249d8fc6c5c8c9354ad5789bc54f17ac2c8095a798b93050120a26ac15c5eaad93bac6097235612354a1758ed41482ab4d557857ab4b93249d1da5555a4eb045c982649e5eb0f)
(k 7 12 0x21276986a11da177274ecc37b8c3798939f61616ef342e3e83084ab676859e6304849ea859e6ad758f38fa3c1761e5015691f3d582ed3ae4e9b09b9062fab5ea1eead6689325c9b5c89b1eea5274de3dcf3618a514226ef70f30f568ad2949b60bd5dabf)))
(br 39
(br 83
(k 7 12 0x6b2b64ecf5b38356428acec3c94b452428abd63e9b093a42c315a6ac2460992f5358f32ca57923505eaad3245795a6497d37070b920e56c24f53590913af55585cc550515aa524c569728507964bd5370f13741d5e5c8bf10664c1e4e304c97ac2cb39051823abd43060b0f4043d60aad938f3354305e6f52b66eeb)
(k 7 11 0xed425271da2edee7987a9f61628cbb3cd0b8fa0c56864a850e2bc61a84f62b68dab52621261a4c61a84d630c252cd579867b15f0b41c1c7a9da938f53b61e182ed19af38f8798acd255b0915ac31822bde6649c4668cd182f5378fa3ce1261a0c378f3618f384ae60e9b20e48d1b21f1f4b4fa09d7a8a566a0c938b983a6e6619af72530720ef361826deb0f1ea52bdddabf))
(br 83
(k 7 11 0x274ad3555e485578fa6c2beb68fc6c9c9e6484c3157093d55a22af56482b4c92fa6d5f071215c86a9cc83579157ac2c8095a79bac1ea589cd562b4529aa2b50b0910af535857a94d52fc9bbd43993735ab5d70f)
(k 7 10 0x7a99a8311e41ae44797e2fcaf2ed060d5579eb074d84bc7cf715e2bc5caac78a6deb07a09bc8388f26c56c9b56c1e460ad2967647cdc2bd370779c242b57e4bcbf7b883109484fd919153f52194ab60e35483a6ead12e57a95e6c30978fa6e20c5194abf878bb14a7aafdeeed))))
(br 39
(br 179
(br 83
(k 7 12 0x2e4828c191a5ef5126304b942864c8d2f7aa6c8f9454cc52c865e454529ab2122a426664568a274ad294d51aaf590cbc216127ac3d36f31822fcf3528a53c4fd618bf5c9013264e7ac2c47dfa1b485528bf1e69b03cc7de6f55c8852958208552bcdaa0c191c3c33946889e71f22282c9d5aeb)
(br 77
(br 131
(k 7 10 0x1ea90ca55a5db0c485868f8c30a53d6b70997bcc5692d3f5212ed862b4add04b28a158d26132314a588d55d8669ea6130d5a2c4c92ece211156d150926a9494588b3506186a53245293ab12124a59a223454250642496af6f51dab4668a535612bba489ada488cb50521242d057333)
(k 6 9 0xa28ed8aa4219a712e63ef307ab05da0f576b04b11e6b943c3c568ad15a7b99a764cc2155a5db0d1115a44d274ecf560bb6861295cccde6f7))
(k 7 11 0x2bcbb1925dd8464bd47b9095bab419a7aa76b618625b5b84a4d762ed09176c3508bb176a10d55da4d730714a2960e28c2ee0eaf0f79d861c1d7675a4d5a083ccd770b4243ae3e1094854a66aee0ec3176ed50a0c334f57ba1e43e6642491b357628a90cdc274a59088399bde760a15c88366ccc49d2e51b0e1615aa3222a114641a95d6bf)))
(br 131
(k 7 13 0x1e688ab4b90bf4e94626abb509114bcd54db345f87b578c911130ab4b94dbd485852c2d5e035642649832f798c991a6c8aa670b7aa9c2bd4a2b5460b6ad355113d456a14889ea42b3536106ad2533915a2673526d9abb50b0c4d89b0c3ad936ad09b50aee4613723042d2452bd4af4dcbde709)
(br 155
(k 6 9 0xad0eb498ad51923849da6b1111430b3ea1276a0c0a1669ed3b7b8cd3d616425d6bf1093d4859d84990aad10a7a90f52ca5d64e4c928b0127264bd616a7)
(k 7 11 0xf30456769b2123a9eb5b79a9c5b8c1324ad53c4c2fd6e214a1bac609122155a21537132b61e69b99a5ef514a6a9da1827a90a9b89ced4f0f033536f344ceba09da1eaab1564dcec21ef52ba8aced36f3064bd49d2968a3f6770b06ace4c9858a51454dae4259454dbd435682eb79ddd4f1f21e2c4bb0c32fab430ae65e1865b976a105f3d93b41ab4998531ee769b8993b4cd7ef7))))
(br 83
(k 7 11 0x39c84f10af97c542b4d557890972589aa4555aaf97a6c514931e6af2662e4c991bd5370f1014164e87819d4a455ab1f799154050f24e39a2a49c73455eaad91bac7999214af14547315a64c9cd23c5420737ea2a93ab47eb25eb0b)
(br 77
(br 123
(k 6 9 0x889db4314f50e522b623130f594a23330bf518c3182ed9c8ed4e41ea6130e5276d555b3b1414d466ca466c4666f3)
(k 7 12 0x4bcd530d3b076bd5825d95e573ac97109978304b97ad04c3a184b4f17ad04c30b15697709918a52e4c9354919872d14a29572569926915a18572931e7111925c92751509568bb6a93544464aab2f3559aaf14a609922aacd272aa9844b59a2ef2d3087d30c88986f749568f32830f5cbd66707))
(br 95
(k 6 11 0x24cf348c889e614b0930e46eb272336022744264e9b8cd0c351c9eaaad1db39405ee4845194b092dc6719a5cbdde73b0ad274a1106a5999870b)
(k 7 12 0x2345ba745d8cd3da8466884a4d763d6162bccd0c299bd449b0d09ad81fe72ab176935cc1c52a0e1e649e1675cf452c65091aa216971126766b0ced5084ed9a619d65715e5da17070a334a221e46699d4257c4d5a8307d33475a8d8220ecd5c8d53354222675a77393cd4a3cc61c2ca0a12859e661bac2de6e304eb93894ccd09276ed7bc4c3d6662ed0b24685ae69e42e4e2ed0b61c1d5a8f))))))))))))))
(br 139
(br 74
(br 131
(br 97
(br 87
(k 7 10 0xdb1514a85902202738d956fd04b3b891408372943f6027755b14103158591508194bf5f617c2066a778dab40d65d4886d2448d879859ce42d514a25637409212b440c04e60969923612e42d54d43f52156a04eecd)
(br 59
(k 7 11 0x1831d1578eb3422d9a1250a304da47505246b1204d548cb430a6a2451d628ad26b1d1b456a45aa26cab2045395645cd59b211315690a2c5162b47322e422b4b12e4db15182668cd8d840a467da172909ba4c6d5a11673205622c442ab49ca6acd55873214558f442e6a91a2d72fd)
(k 7 10 0x9382b04cd1aa294938e845a859b2111d2c50a6099a304cd2155b2d0c12c5162b50a182932864224cda4d460a4c60a954715156157394b4d2102ad2c50a11b60a94ad10a45ae526fd10a10a48bf4ab354d610b1b498216af0b1825699a6abecabc6ce6a7)))
(br 102
(br 87
(k 6 9 0x78943352528aa0478a428a9faa510248481529216aab4469ab012164b4fd485568dc749aa5a14a7f28c4094b398a92d0da51c6e3b2b)
(k 7 14 0x1926a90aad132469aa3a992b49e22271d3565a3250ab90d2428a160a8c276428089d14af16290b474a50ee7560a9c908de1a4a12f856a028e9cc909fa8b3b8789a42f91d3b89cbf4a333c7c8ea158a1430b23e50c5497cb45192290c7592ab0fd8988d18248c7444d22d51226996a3eb7))
(br 142
(br 58
(k 6 9 0x2c491126c114258855d26b9608d548cb46085089d49d2d732104daad8a26c2dd3b1f5889d1267360bf413a9b5898224c6d4857315)
(br 149
(k 6 7 0xbe9326c489362acb910a48b563e2843fac4c1246cb2d0fe519821267f5c834a8c499fd361746d28d5f15)
(k 7 12 0x2ac2acd548d2c5885bd8d722e582fb1625c8930937da16b9216af26cfe2bc9b51c54172775b8775587da952721057ac4e615e4dac53a14ac515eb1559054b4ab0af58bec57c2c2c5f685a2d72fd12251885558c53042fae5264e442d5c244b14e9932d4d86294a58924528e2488935c9355897d5f1b)))
(br 137
(k 6 10 0x579564ac3f95e4dae49990a123589936f48aae0a256af2e41d53655a9695a45ab2d1824157226cab156b996820d730b0b14893980aad5efd)
(br 152
(k 7 10 0x64a760af11922acb93c60a6acb42b5265c8a31627f4d85c89d589fca357c5413b05788932ac8b26c1a4b14e9aaaf1825c8c9629aaf19684ea2c5182fb0526a51725689d589921a5463fa6c2f96e11ab92c4fe51abe2b2b)
(k 6 10 0x12657c84d51223a9926acb44d5e246e720c1b18b14e9927f156459f61bc754da465b050933395e2bcda2bc46c045b93652ab44db2450926753fc5412d8d9f6ad499294b50b15afb5789140536fd))))))
(br 125
(br 87
(br 102
(k 7 11 0x4ac90ab487878a427ea4cce4ae6a8d1e24549abf4a0c855a454455028dd961e9908acac8aa42ad9ba362252b78a94409218791b80bb4498e64e8991368d5c8a11371c527014863624c49a3499295e31d)
(br 92
(k 6 9 0x12d3f4d74f08288d7ec045bc769e530a64b60a1ac8311a2dd62538acac2c48aa431d62848cb515828b129f011321753558de5fa9b11a0e68d9aa2a243418e84ecb5153f60aad)
(k 7 11 0x454fd245211233706b13dfa8aa049d22a454fd948a7a872945502040cd4ee498db0c1cc8314de21517596e9d1231b8285ba7494a364e9b50f0a6eb8a85927c2c8f1489ac9491b249e24e9029b1538ea763c5124d89d8ca0c52a3640b0dfab12b211a58ce5d63f5218e9214b4879d71523246586fd408814e82c65b57484fd1fa9a92b4687e99c535288358bade2c5)))
(br 92
(br 77
(k 6 9 0x454fd0da7ea2c324de9d242971aa349324088164a143259a3f4f23c487d053a21464a74be2426494b2f0c966d0490b0c296426489099461a6c74fe93)
(br 86
(k 6 9 0x791b4d27b22a8306f2423690669968851cc8e9ec3f63a6b0fd5894a5ba0e3e970fd4859a2149ca5a879fa9091e3a0c233b049d2150693)
(k 7 12 0x11622a7f50adc429011624854b1d50a5c1ec78a3e8b5b83c5153f63f1d4b8fd3ac5291d2622a1e28a98e3a3d86945adc808f13f47ea426921496a2a90915484a6a18ea5c649321fcfd4863a93a79941631522c8aa0d6e58c96a2a78d3c669e2eb20c2c50a163151624554b1d5094d2e1e2a53342fa75272b)))
(br 86
(br 73
(k 5 7 0x2763ac1182a513a2364ec7582eb10242811ce71d60b0c23721242814c8651831b2763acd)
(br 66
(k 5 9 0x9b93a9729d62eb1054551d64a6ccd20a58902c3)
(k 7 11 0xcd1318a99a768c92c63a9d1224558666cdc488b766b548a890d2c911ce6e3f4ed1624f94e2c5371d4e8cd23b396a9a423a9d305360738eb058623646eae5bac48e9864a56ed54889923ad56684ddd6b11754da744bb341ccde5392e6191d3556e9134cb45292266852a7c669d69719a48a044f8fd304cd4b9ce6e4846096e61bf6521fa6914e5ba44eb3353a2a22de62913adab1f)))
(br 88
(br 126
(k 6 12 0x910a6eb252c32262dc4d93e9d22c9b8a697759864dc61a33292324da7426e3af18f93713e4da7420d6ef19d9a43ad128516e46cf10f68daae9d4d93789841a058677)
(k 7 11 0x215d6f10eb4e95d3ade2d51d70513a1e2a1528529b586274958a62dd3aa10fa4ea15d71513a6a89d354829aa918989b14cb7102215e2c52370510a1d48334853a1522d57589161cb494877137298ee9729c9b8d84d4b748cb5aa25c3d9223a89134a6c4db241a5d61dd22b74e89a8915bb54244970914bd5e3e0a67f50a95e31d))
(br 91
(k 7 12 0x23a82bac50a940698aa75d6c9096bad3a1423acef3903d184ee0ee3dc748350cb5220759c9dc4a63aa50ee2451d50bade2d5049a650224c909a448692c90712446092275324ee1827532526244a7c84d31d4e8529328b089a099225c6513b198e9a40eb1d8ca4c2466a1a4388d2489d4998e93b3ac2491a85cd44ec759277788972722465a6911d1233978831a465a879ddaacd)
(k 7 11 0x17d3b1e2cd236339212e819d1af1204d59cbac8ea269d86a99dd7190854093a788eb3c4969e2916aa6c214914084d9131b668474ee96a4423a778da6acd6a8913544866e24e36245aacd52b0c415d6274f1668758e88161905335121929d4a4f18c882a0424d9a8eb2536454f1094bc63a3c43f9962aa107f8a894a6ce645455cbf1d23b191929b78a4d4ac1))))))
(br 123
(br 137
(k 7 12 0x8ea752116255972fd3343f5622c5aa3551d5c89d3f47eb35563347ea3a3259aad2c492a3a7eae692771da335398e862aacb12e5fa8515a66814d365bac53a2b4c9314cd0ed4758a5899285192669dd56162ad0cd3f4eeab26cb75c8ad156b92c41bd3a20d22b76acb4558ab7683d8ceab6687d27490ae451b0c48addaaa1)
(k 7 12 0x2c4b71aa4ec58c75e2a50b14e9aaeb11d50a5a22a8ea856e21e75c5526b91d613a94a4c99a1eab668eb075ca4c98aa3a9325a78a2a1aa8ea159aab5c9dc126abc74ad0b9abc06963c4fd282589aa498d542836a427eae478b54d3019d8d530430c4990acd949aaad1fa4eceeb1085354cd9284c887cecd249d35298a88aced297eae68621446a3a52b04474eeb1049b364a968349634d4a62a8eae6569b))
(br 133
(br 143
(br 126
(k 7 11 0x3c51d58bacc31e2a50b778b341e31d668809ac2bd6e835c99458894a6ab17586b20cc55789cabd4a4dd2926af166a24759862055e2ac33abc40556409350eb1d78add9a20b131e23c66a3c56f1d30d624e53512e7b29e8294fab95eb75c9dc2b2c3336524a5374e63a5466a4d60aad)
(k 7 11 0x2e5aa66c8428cb93acaf468912bc958a6a5ae87d3ac9127295a95aa244750eec9233390af359472b6689ad5d31828750b7298b1122b78c8b119ac90cd36922b73bcfc3356e60962193570d6b716ed53b8cd14aa3162eb29ce63af1))
(br 137
(k 6 8 0x19a1dc4899aa119aaf6ac84162859c85c9aa4ece55f05172244c316eb93b8ad2e4b1214668b75889cadd72779d83baac418eeb91624066a8ecdd5efd)
(k 7 14 0x8a8a32dcaf8ebc4758b79d95efd11b669fa354b1324b7040a458aeb0d54bb0ccd3b856baccd1fac3428cd0a58e99af15083f5023c4fd589aa912331d0f17e98a668f1335ab011fa8d9aa66ab55e3f43acc3a49dc304b12b5d666986850f18e8c366a840c635ac5fa354fd3360256abe6ea7046b14d59c99a05690ab92755f3905b9dd72274812c4b957c560a142a52e45c9dc17e0a8aa3a66abde32b)))
(br 135
(br 149
(k 6 10 0x9dd355ed53b457858d35731515a4f96e215563555e2343bb24ed4db342bc8513657a767210aaf26e5a162af274a4ae62a4e52d1015c9aa4ea5a8aabe4e314b13044e9495cc55d705)
(k 7 11 0x2bc559aacd23a9395f0514a2c2609631b8e88ec6d9afd0a6ae62a2a6c96682bd56cd7682e49d9389d8ece4c129257c560a1daa0b34629724e5623ac75fa9b27622b3b5791b4ed9a2ad1b236cd10a5891d214b141cedfb37))
(br 126
(br 143
(k 7 10 0x51a46b1ca49aa3aad040b0e524bcc33c54a8eb144766e2965226a9f2951d78b0458d061394699cee4bc7b4d95ab909b9a9354754d15ab9276c22b47b2728e94e6e26a408af46d8c33c8e52465392462249b296c72909bb1cd4528a64dc75e2b1)
(k 6 8 0x18258bc5290af5893e568ea9b11a4ec852bd621827746460962ad8e8ad2bc57ac507370c12e4ee5840a28d5c8d351968c52e48ea3296829ae4ab9cac55f13))
(k 7 12 0x9d454f13048522a789829317260962569932d25a8a9e2af15a2743abc496a458a215624b582a7097589725b8b909731ac50a2e4f1172c1498852745c8636acb4204b12dd73153c55e17214b1b60a4c37926af4d89d3c478c6ca3b5448982ad0912752d30446bc6ae11449a7636b923a4e9396aadcef2b13a608b13050a042ac572162856ace55e2e4c116220d724eaa36110213e85588c52bd3348b565b13)))))))
(br 64
(br 102
(br 95
(br 128
(k 6 9 0x2847511b8891b4dcba9150b94a144dd425cc54518a327d5a214972428b28c7ba0e26e427f50b5435542ed)
(k 7 12 0x15b0711152942fb27a8aa2248478c44ea0a18ad4cd5879c43541b49596d3ea11159489f6aab5ee2c661a8c519d44a4f146d46912c651ab41d54a50a6e0e22ad512e455212a70f4da94a17dd2485827a8c5194a4b511569427f83cdc4c942222911d53643c2b66b211324d92650c55f6223151424db55eeb9))
(br 77
(br 92
(k 6 10 0x4052d3f43ae224865a751fb5520241cfb909fac5107948569ed2f888572342860f2f64c5456888a5a9110922cac22ab4c9839210ff157dcd42433d121969d43a95b15839f6455ee0fe90d3602d5)
(br 128
(k 5 10 0xc51114a4c93b50a2362a629aaaf0c93f50a41d4f6284fb262a4842da433d0fe57d35aaad)
(k 7 14 0x878c983aac2a6fb879073ed92af0af4b4a1a971183ab4568fd8787ea22949aaad7b83f8eeab1aa94a2254cc3354eead0651155a2b5aaaf83842becc10fd878c13260eab13e4acfb87992af08dcd484a2a90a948aa5b2925ad5838d57b929504a9b25faad2fd241faa53a852c3d821fb0f57811b0711afb5795715649c4484f7135308ea76c24768ea62935b7bf5564b4f79483aa42ad09d56abdab13)))
(br 92
(k 6 9 0x8ac044b90945556f70c515b357e9d71f156578f71659abf4ef1312645497508a0c04649948a89335cad5e24d5afb1321ec3da655e1d446b14338c94c91b1510b6492232542244674685f45cd55707)
(br 86
(k 7 12 0x4f9aaf722b0105f4ddfa252fd80c7c808968d53ba7c488eeab7b827cef351219a84f9dcaf21683377ec4c858d63549d3d89d07f45484a42d54c88ac45214e9dc9b9424c9ad5e2530144c618fe0dd5f3751911244852844b66a529154453a5097c0ff3744d32445134e9dd570706b9b9016a8913d8509324548aa648aa84ef374055e1fb4140526fb)
(k 7 10 0x22b0122b0709e9c60e7da2644d3e80b0c404d642c3b50a43daa8ac04ee1ac9c97c90c4c9a86b8ab244f5216ac060e26a8ace50f22ac922b017dabc4f86b1fa808f740656770ea1c51333a030755844bec80c1c6b09733a1e3b6023f5014f9dd5ec5)))))
(br 98
(br 117
(br 126
(k 7 14 0x1211e3291623c6762bca72c52229cb13ad1c25c1ddf69b91382a442f9069b57956414915386b20c970a624632a71063aa6d620cf1f106af52ce49c95e2b32d5884f18485a08fb44e0aad25e26e6925e34a6d5a22625e3e9b588859371f44d5612f41c7c4bc4c4e87890a4497c97ce526fb2ce5052f2fa6d5ec9)
(k 7 12 0x11f08ccd672a7226f702447d5794a53cd5e212ea53245c8915795b359089d15e43d7256c844b841ce52b578c14654ef196887964348a6830af5299c2755ec90fa34ab252ab62afb1224e83f98244cd230513569729b17289aac489824ea26a79692b15afb14d3ca9d261f4ad1139793b2d12d0bf397da57153c55f05))
(br 137
(k 7 11 0x20b391f6246221368d14aad15a9120e6d57883abdaa244af76c845689f2b4fe2b4af2e64225cd54884db54b910aab7b86b29cab2722be9642a6e0f2d0ab9c9398f89f26c1929b4eaac97968488834e9362242fa749b27ce44da5d5e1564db24649daa0cb50afd)
(br 92
(k 7 11 0x12657c14c114b12657a76fbae86d3dc36bed07a69079ec848388f8fb9d9828d9087da34fe20c4dc04c93684995f2b3ec7da9c36a6e1f151ee30537485f63052109b60a4455936c983cb49c9222bca71929b08549901325365f1224a60226d928ba78a525ab11562449322d4e4db2676fd)
(br 97
(br 126
(k 6 7 0xd629a9d1f14a46d4e57853a148b246b30715e15924ca55a1069121638a5d621e26913e20c979cabd4afb)
(k 7 14 0x1012aa7b8ad15a912bc4595e22d235d83855294917dc8414e918388517e134fe29e32917dcb42fdee2bc80a2e0e11a5693b52c842fa767f7dc5441d5e14a458ab20c7d96d5e489f43c8a7489264acfb12295c1d5e8d2144454e6d276122fb24248c1d5f5d9a88b0a64f8cea51ee4f95e3ee768d8a827c915794efb0a748c1e5af1))
(br 87
(k 7 10 0x1e24922a136ad998914e4c9406365f12145446522f12fc2c8a86ace495c56030f21f272723562a4ddfa22b2b26e8329e164b426a76a44c32113a42bf49b9fa90c541feba8a937968830ee44936c9106a57ebc5f73b)
(k 7 11 0x445ee82a02bf216a70ed8084855b49405ee4549d4042c5922af2d4555a4843cb24789169153915486030715a4ad3b418ab80bde629b0f1839073de229384dbf44d9ee7dc5420d7e7b8aecd5157d8831069b7ebc676a5))))))
(br 106
(br 92
(br 132
(k 6 10 0x539224d92b4bc440c23fadca74881ea442e95a7f4d92e7704b955539366dae875a9e5a850839b89c95aeb8f8992462620c25d072f958914ae0e17c2fc1d36af)
(k 7 10 0x4295e911fc1150b57829e173d42c149bcb422e0e22ca72be1e20e7d9348d2b4fe1348d14e2bd5a6115a797596910796a3e57d843cc443f93ba6c04db15132539368f9421228d2b44d9b55e21645afc2e95a488da9b7b836c042bc794dab49e8772beba96a460f21))
(br 95
(k 7 11 0x524a70d70120225ab11f67ba76629b0858a9e23de4e07f8abec244f74f906f19da941f62a3ee5a484f110a3ee7715528853c434c054214b21111284f23ea6252c548887f80a455ac3101368fa7690f53887a2c971069b27ca69379692daaa456202da0c9f8ad748fd3487bb54a22a30cc2a31464c93e79111aa84194f555889da6a7980a455b09)
(br 97
(k 7 9 0x78a123ee5aa72127885f0da838a883c550915ef12454ea5027d4b1542880db48aa035d20e455f680d352d78a84578fe3ed0796883a9426c7f80a464228c4ed4a6d1f626cd23ed4a798a88fa6f4d146f70838f93928e6e53bac574734555e4dc1e12ad)
(br 91
(k 6 10 0x1e9a517093ac9122248a944890f75a743c55e5288abec7dbc5d6a103cc5457c254a20eaf1f653bad3a0613f97c898fb75861849dc9687384831aab090d31330a0c75a9d22ad)
(k 7 11 0x1010a757c142b48398856becf78995e274f70ad4d94f057590744d0529c4ed134d94ead48cb498907578a1528a120a295f69b29dd7150fb4053629e4e3ec1b49d0f6837da6c9b94d8ca9dd6f10552444ed5e6da687d23e9d9b6ba09597cdb492aa830733693b1ec4e5a13e6d2444492f3ed74759464891f13b4dabcdb4d0eb9bcb54e26c52936a31064152d20f5529a5365a9dc4d364152d53a455b09)))))
(br 118
(k 6 13 0x1f68510b090455f67ea6d5a242215fa4c62afb57b243dc455ef314d8f749c10f2b4d29b29c4d94f157d89b29dfb3b529212ab2d13b4dbde2609ba4cac52cdc4d97e89bde12c1)
(br 126
(br 92
(br 66
(k 7 12 0x29cb120a20e8b589c42f8af3b9294d9292aab19b853c141dd4f5585a4458a7a23e89a0f719aa524d4a50d655ac66e2bc414398d7354a6e2a785ab44a66e7dc3cb290b117079ea522768d2765720e8b14e4b95645c2e6b011f6839eec9)
(k 7 13 0x1564b8ab25cee12e60c7d373ec5b91707498971067307741c9b2ace55f35075cf4578ef0b48a1f0509b9d8ab8f853a2c794993914e4dced4f579831508d26c9330c4d926610ee498936095e459a88fb04af26464a6c938a96130457a449b24e0aad15a1494dc5676a5))
(br 86
(br 97
(k 6 9 0x85a148a8a742ac48a85b8f85f4293d4555ea507707785a16261dc858385f8f855d43acc1cfb8dcd47d91f8590b0a748cd5150be15f0b53a969f29)
(k 7 13 0x429591a62ac90be4185b2bdf62ad4e0e6fb1153495e839ba940a32d95e7d0c258a466a26a7d3a93925a8faae0a2450a1398f90a57cdd4b1316229d0a0af9bcf44295f41528855244990a2dc1d1b25a4990a578852be17379a88fc2e0b091492f91953864a6a52d863e29df62148f82fb2692ab898b12151510a208852be12304fa2c523350855396e57a966eeb))
(k 7 11 0xee913ac3bb0c7d9d643e169d88397abc78a76276832450f57a940ea6b2ae2642caaa829acde1251c9119d3d0ea5375875245868514f47d132d93b43c8996d5e106eb12d3ac4d3a464a9a5278c7d4a9b13e28d068993a4544fc7d4a20e61a954ec11054e8fa13b0b09d8aced5e11b1521455c4c44d5644d1f5884e90a5f57bad36c9)))
(br 130
(br 86
(k 7 11 0x1133ac9307aaf24e8991357a749387da9dd6898914cc7d93644d0b53bad0f5ca1475a6242d723ac22ae5268fb04938915c8b929c419732b172fb758c124448aac47ec21567d246de9d89cb49390b49d4a4c4b75790b1367f1114ad370f5c8b929c419732b1725bbedd71523627b492e6562e4a74ac2be72999112bedf1375848889a9cbf42d248994eaf47e1709)
(k 7 13 0xeb2fc43ca7579d7151d6f10af3389b3c507092164d97e910a742a2a2fca714f538490b3ade2a52a6788e24b5d63ae92899275fa7457913589132bd4ec909d294424b67894a43ceb4ea0c4b53b134d885cf51f12d93a264b5d69d53b0421f0b42887a2a790fe4add61373909b1eafc4dcae1e8521e41b04a69073ad099e83bce6ba083cf55f391622bc53a167b0985a451ab9))
(br 86
(br 125
(k 6 10 0x53c3c4de76a51379dabc294f24283eab252da4da277373f89bced3129642c315e2be422429b3689343d8224c64a6cfeb9079538af1f4694c66e2bc6d214795c93d4e5352a7210fe57cdd4aeb)
(k 7 10 0x4ac5cc7cb084c9e6e215e799acdc2c4859d95e127a9b243ccad370114a2ac935c9430b14e8c34c653494042234390ae53630ca5126b95fbdc4b5826484eadd5e304b74dd4a1fd212dc3694b909374f5c8acc6d0b093338c1ac9d4216b2a1618ab54c99a36a996c52ed25194ba687f0ff2b4cca388cde1307))
(k 7 11 0x43c4ac7dcc50687ac42aca783887ac5f6c920e3ed0f4d87da6c7da9d92af08314df643d3626d92eb07527df6839070a6839b506106389b44f85b28d06f10537da0e20de29d4d83c53b11284855f8fb0db070da3e9d6f1538f7242fb1f71f1217da1f491363ee3ebf24287a9d8220c9b1372b071284854d8c11fd7ef7087b051a1368343c50a229dcacdafb182428f29092b368753fc1d72a5))))))))
(br 79
(br 95
(br 102
(k 6 11 0x4945b4de36fd12b94a2226f2b769ab0108da53013c6b213248542f19a8f152c2ca484483da6d6350c941a6570128655e5749949352232524aa578850c945305b50bb5aaf7)
(br 106
(k 6 9 0xa50ed95c242e94a52c529233b88848c4492a96e22e73b50ca6142a507195c25daf70da1b5860712850a3cc5436bc54a2951107728672475e37126a3c54a88cbd22fb)
(k 7 13 0x4249d1fa24f054e842a6ddac12361fb2946d86ad1e246c58bc53623a93ca444493978fb60c6c4164e9d10988bc5221f7291f71b122f161b140c1a1a3a768c192bdc476728a91d90bec24c857da1661bf652276f723e9dc2c90a2a21e8514360a4e3a9dbed3a424c152511126fd26216cc1026921b29cd82930b6a18ebee364652522a8ea4b2b0a38f91d3f4c1429430b0da8a9fa24453a14c18ebede2a5)))
(br 83
(br 96
(k 7 10 0x4888da444dc3d0aed0ab76896bb43a90a93c6d22c525246d2630d1223a849b50f07dc6e0aeb42ab43c516454f2494c54891246c913b4ea404f13b50acd0fb76a0a0eb1d2af057599a9d049bf44550a39bee521f6931f6858d8464eb41c7c1d75782a153a2143f63eeb23a7ebede2a5)
(br 98
(k 6 9 0x4dac46a9e2a52ae3361e10155a64b13c5fa851fa1a4715299a9d0774e9aa3ede21f73d1aa9b9784d9f71b1f6d576a3291)
(k 7 10 0x157053f49090982923295118a93548ca57e9e4488f14289924450bc66a3c54a11930919489e2fd75b341e2a512d3c65e917db540a19a9f41347d92a459a26c8a9faa5202cd56b242ad1b84a262add610b849cc84aac19d56eb5691d4148ca0a9110b154244a63e4a42dc6d0afd0da4891d3f50af1529092940faab75a149e83ee5a78c465e55a45aab1)))
(br 77
(br 106
(k 6 9 0xfef10714292f50bdd4ac305b484f2ad2bc8e94a23b35574ba3e8eb2942dbc48f87389c24da15e5d15d7891396c4522b1)
(br 120
(k 6 11 0x2464a42bed5e60962fd04be3efd1f692a927f24a6d5890506d38a4b1d11f4ed25525f6fd60a94295eecd0fd1fa3f8daa530df6c5)
(br 85
(k 6 11 0x4d41dd215253560992fd089a1582ed226809137e869235823b4fd27305175a4a03153c864c050aad1fa1855e6090142b1449464d24215931f44dfa44dee30450e1e90a849132602cd)
(k 7 10 0x654548523a4890afd33444922c51fab110f484a4c558212f50aaec17b8368e249893a4b04c37ea949092189845686830cd95d2466a43137b883287497e83f5928580ab48e8b13060a1931d7e901669099583255a60962fd12560c144555a2b4b13060b2b75842bf4ed15ec51fa90ab4568da7e922b11250738e9fb4952b05f71b))))
(br 86
(br 125
(k 7 11 0x2431d2bc7ea42c30c93e95e9d09d1b5d6d50305fb1f8e860bf439c86763f441c54c55792d061444c13f8db1522a8ec85873711b8a89db25fa0f26d22ac126b2126afd61c04889821daa590935192af16260a42a57e860cb42854b2194864a227d12164abd3a4b5ab13)
(k 7 11 0x3366a64bf46abac182cd7b8c3192eb828eb0cd87a16ab356129b8c323a9aa2a6ac248e915649aacd80cac295fa162d5758415d69d1d61626d84b56564ac52cec4d612276a52bdfb0b9ba0c425219aa0a32464a743054a324b13066b377e8a50fecd22266a749093b4b4324b13ecd5fa2147ecd59aab1114b6129093a66b55ee3f4853042666acd17c1d4857e9112a32d82a7417e1266b55d713))
(br 98
(br 125
(k 7 9 0x12935626910b17e93a1c5221071f0834eced823f40da7e9c4fe48b0de2a510f8a8917e891908fd1fa852ba3ba46520bea51227ed64429231d8d89309790a95110a6c94e87ea9496a420cea50b6c97ecede2af)
(k 7 10 0x3f4f108d335e3353245893b48887a028d1ee99669864055f2b26e3c6566193b1e30b1824e9e31f1ee356124e9821a4f778cad4a26284cac958f19bc2d5e831194889d3550a274d52ad124a49d3550713))
(k 7 11 0x226f716290829c6d82236b11868ea36c18abec758aba76f742e3a608eb46c533042985f46c5358c75f6f10fb57846d137da9582ed11b809e24dc3fc942e9da9aa343dd0f80a15561ef292423de4a3de6a42aae26cd0f722a78922fb6183ae26808a57da143ed4a75bc562d5))))))
(br 92
(br 126
(br 66
(k 6 10 0x4db24710a59c8294999abee3a0ef1f3ec8f9f69b64bc44991d10bb893655cd51a2b31d157354c89b64c045590f29e9dc064641d0f27a83a0d4a1568d3c450d4b8399c759869da0e6a2ad92b1)
(br 73
(k 6 8 0x828a7649f4839074ed4f122eb53a344688d0b2978e91d0fb8e96491829929d0fb649e20fb0743d82a5)
(k 7 11 0x2e32311d82adc29cab4686b4ccd40de91a658a495051014dc8c92a2ab74680fb789956f1d4e89d053a7a9c4951546a6d922c2fb11d3269ea71152730f3de8692a6c292b0b049cac2f18e9931f529a4474c94c89b2c432a6455932c9628b70f148a1e3c63a990f122a2ab14145bb253a0672c64a47e2a82c8c47e16a79254567675adc29f0b3ad3b9293b47e2ac90ab8f89c9931f759392971d83cd51a77)))
(br 102
(k 7 11 0x4d4b73254e2649aa857e4d63f0b156214429d4994d880a344d9d48a9258ea6450b557ef714226a64a3a932de9e08ea74be9aa4cb795888932594d47ba2a6d11a3a933210999a9aa915f86f4d51114242b2536fb18a8a9159484b4eb652ca80c56224544d9bc8aade3a2849b1d4559321d5372b4766a2144dc44a107548cb5ab07)
(br 106
(k 7 12 0xf72847da0a80a14405493b90f292eb4282961e758f27d8891d1ef0f44475d247da033550887d44b126b01101aec44db1513626ca1809011431d83c841fd2207a912ae56475352ba8e956b79d88792b75d74809623794b1d428294ab959f623092564ae0a0da90afd2b7b826cdb112dc42923357d92b4760f2d)
(br 98
(k 7 11 0x26c5891b1509b9c8559dc9b95c1461878956779581b52129d3d4e4863f0b099294b126e26e57358493926c304ef2b82bac29eab3b88d4b45321536f729e7589d4994e1822767278a2a1b49d969a42366a88992854dbec24688a6e5a4552d424c3212234751a65a9b9590911b214560216252861a366b1f1354694a82a4c2ca6b2d9c829448a4e970909d3f92b52d232d14b49c863b07)
(br 130
(k 7 11 0x2936b0b22450fa4c8c3acee2c5012733309b95bad0b3515621e733aceeb707897e0e2450f3ad4e93075d2562292b114d3ad0f3ec462a4451f84899c1c95bade227a8547d82a5272788691825f9394760e7da4c8fa7278dc4b21231d1158ebeca1a570f1154b5f64bcb795baeba22a789fc9792b4e50b78a453322a50c5dc9b95cc6730f1927d8b795bae929d)
(br 82
(k 7 12 0x95ac5112563252b85bc450936f710f60834d4c7d234ce25ca64ad4f5bbec5355d9993117c9b30ef6486730711f5b8284da286124ede32b7b887ce450c50c6736d854243d831512623eb0c54daf11650ca9322aa1b0c85f6186a11fc1426da5c247da9650c860f1d)
(k 6 9 0x4a4b11f675c4539099444b13f92f25258bddd72b0b758a220a158c45f70f1ee8389693707378fb41d26484f15846f2c51f5bc742ddf6c9)))))))
(br 98
(br 85
(k 6 9 0x334c323a3f592eb21e0f1a4a02f7669872b0be52d4f8094a1dc8097d9a22301137959358e8fd809dd87070fd838f123a878eac127679529352944694a88c1d9a2c4a553c3f63a42505a794dd6a7)
(br 83
(k 6 11 0x83b34eb127489d6b1222a503ea5ab113583a3612324913f54a26a8d122a56688d0911f66ab10678fa95d6f1192182299a54a9d1d60ea9b10aeb295624447dbb522d5)
(k 7 12 0x1394697c34a0c9b202334c39b84164e910de49c7446a3acd4e848c44757889b20288b0c916aafc83a6e445aa4452b26d07788fb0f125e3e831e23c443d3a78c944e9e34934a6d82a520e7d89b30c8fa6eeb7e880923091374ad064bbac41946c30c92f8fb3595d3f47dc4475c7d06a519250d2b3acfb4193b9288d1ee6d0ae7da493b80a6de2244a5052c76122126d9689dd749dd344acdb2d78a6daab1)))
(br 106
(br 95
(k 7 12 0x34a22a728c7ba6448c1c4d24e5053c4ee1a64eb7445221472b0a4adce31d0ee3ee5a88a459a9d1e24c51d96a223c48ea5f2d4889b10f539f49184ac434a3a41c78a969ac05861469093642c059a05d9aa3449ccd8885d9a9ed22a1)
(k 7 11 0x20e41e22a51064d9ee8091d83a847da0e1e27d9648eb3434a22234ed3ba453a08948c454ab712d4d496a2327048cd69e14b399b49183c2441e2a8491d78a944661210a96c269e4648caddf6eb5382e93b445493ebc41e3113e84d5f683cb4ba9121207778bde76095bade284d762220c2d9665a6d12b445ee7d91d83a7536b1))
(br 102
(br 95
(k 6 9 0x14265048a8c48602a132ca414e754888e9a54211db2aaa2dca19acdd254cbc43b4a4c44ea4444ca23254883c51f5bc2c3c438c8492a456efb22a90c1e3a9d)
(k 7 11 0x129274f11f6234a583b046489ac750126a404eec383aac7884d60e8d1922c8fb92a95829b142528a510b41d22ab29e3ed3508e9366a75488911231d4454af120e245212433b3adf69d5b8853b44e92e7523e508f17db248e8f111f7894e160d29d3c5f61fa9110a2ad431d83a9582a7))
(br 88
(k 7 14 0x75936f11e255a123c4ab7597e4943ea4af14d89aa9cab25253de219d56eb30d0afd2128a9fa214c1143150eb53bf65220c217351ee6d419f71d24a474fd0752d943351426d41875c7d11525929b0eb829fa21636c7e3aa778a944157e5248e94afd0c92963a3ecf7989113887ba0e52c747ba0eb594a88a0c7db26da12b51bdcfb26307a4c5475c14939fa4a429946f17b91d193317dc95369d)
(k 7 14 0x13aa73aca526c1e24edfaa553aac26dfa192fd0b77da0e26dfb1d13612d8ea4e913ad4f054e89b14e4dbedda11d85bc4fb08361890a2aab8ec1c0ca3ec54fd4d46d7893a3f47ebc443e2a8e8697ea769241464bed0f92a6c878eb3c487a3e9d82898bedda4dceb2bb3b7e9051e29bbac19c53a79293c4b71fa7894e3f0b2722153a788e6fb1fa28643078ea9d4ac1)))))))))
(br 79
(br 144
(br 86
(br 125
(br 155
(k 6 9 0xc506121e9da0424ddac139bd4324da3c93b12e29ce69360a9424a761b4614488e984732863d83093b4329c5592af1ea9691d4555e20488bd51d454da23a769cd82454f544476c04f2c3)
(k 7 11 0x3b5150af8a8e74542489bd428511529114a5ea222a53ac39bd4af9783b5114a5ea732bc39906a58fa5c40a6a6494a456223b4a9911a2c5439a963e2048f1cdea46c768d252a3c3689333a049d9ea4ed2d3d65e252a50eaed8f9cd82444f54ea9c608f59f8f5106a530c476767a9cea6454971869d9ea20d13889e44ee3a3d5dac1a291112f76a22f54e8a530ca1c4c89bd652f7))
(br 132
(k 7 12 0x11d3b47691d3b586750c149d4e46d7e304c317e61bde6e2bced89cd45098223f0b44dfa1ee899375f9e43486950a3ec176a941cdd67985466ef39a8612fe221ee5f9e49392e39b05daf514a3b5114489b1cd32c52228ea16052afe6b3779b34a58ea808af30901202f36691347c732bc6d335320ee7bcdd1f44c2941024198457ada02738789bced2b7bafcf2d5)
(br 118
(k 6 10 0x49caf0d53c93a49c3ca6d82f5093a6e28a8ecdd27809e5861370160bcc06a9e57f437a887bd6561e495a1ec14d89b136a14443c93a51d3560bd626f7)
(br 97
(k 7 11 0x29d1f11b49e3b0114e14f438da3efd0d5409279a92b14f1f19a0e7434ae2b270811fd9b3788bcc19b1fab88a94a9aced1119b1f5391d047368f2338794791f39d144d6032993c2c88915949aa1e440bad0b5f911454ab9b84a62a6a9dc44529408775583b8be796ad7626f7)
(k 7 10 0x1fa8e9dc831fabf21e13b115fbd47b8fd3ca6c8a9faaf041a6f118788fc2dfa26cbf17f0b2568f92e93a6f1179b34475d6354c966839c7ccd26a3063aeb7e839bac8e91552b05e626cf304ec45024d51d60badeaa7)))))
(br 98
(br 125
(k 7 11 0xf53043263a7aa74226ed475118d8614086723a84828a05eb2f1da88a3b1b399e29114e2fd2e2448125cce0e678a9c2129bc74e297498c92964ba444ba74f188840d4c306873722a4bca488bc5eaa527687878b0c20e5e1ecee33a06ce0ba4ec4497bb4889db5109d889db254b87aa043d686891ea52a3a1269d889c464922449ee6eaf)
(k 7 10 0x574733544c912ab0ee2454f1b1926a891336524243b94e4da44b292240b35db0113653a3a09966aaca7888bf1230926448a9daa122731534da568135466aaddaf5066d3d4e3344899b3532464838a9de2a58f8c3888849868322264a567757c2c1da61bd54a26d5626a0f49d88a44c30ed88a957ef7))
(br 96
(br 118
(k 7 10 0x2748489b7b9f63349b87a4c475137d81953653b361f2d0a726d9a798757dc7c44e9693a2a10f1d123134247d91e55b0cea28e6546c8abcd9aa11ee7da1e3cc2fd4e4bbee3e236f33dc8e91f89bed42a524e2fe6e4ac26e8626e57157b9377d833a86f7898bf1764e9574711553a061ef5)
(k 7 10 0xf322a4d97e29ceb4753a2529114e7dc752afd0c33ec5f88f7d8799a54e9d8ebd429dfa4760229d0987864a849ac7e1609acdd7f0979b34958c329c958bf9b89bafd9b097984db0dee3cc1ef5d5b677291ee5389b9ee3b4992f0534bc6c7ba3d431d7d86529c9b14e29c53bac4bbee531f11d7da4dfa23ca73cc618a723d377dc75eaa5))
(br 100
(k 5 8 0x2542449d539015090b4ab341ee7dbb52a142fb528ed42d9abb0cd769f633536af)
(br 102
(br 95
(k 7 12 0x23efd23b01186768ed4940ee992690692c7c4c987378891b35425d422846952cde12f32223d54e8483cd4a81285da22a928a16abcc1dd3a1ecbb6abd5330f26a5288114e29a954211a3a9033510653a963e14a8314b5b27aa7496230b)
(k 7 11 0xfd404808a7bf63693a3ea7137508a126e22f30778f8a55091f23e9153c2c2054208179b0c89bb43d51f44e222871376a84ee1430144488c7d1e44488c7c84892a4440a85da3d5330f4daec768993b61e47e16156ed42e26424ed23f0b0ee3b46aa0e3ef303baaca39ed1b76a171350849d4346d424cbb43b5422553293bcd36af))
(k 7 10 0x8f29d0911d508a726ea584bcc899134dbdc0791dddaf589844dea24a76c4d3af74791f06d3894344cf2226f54cbdd36bb11d3d5424e94a48ced4bc9ba9612079508a16194b150794d9223b54a49d3b1109a7a876cad4b097b9091763b54229c2c8e28b08b38aed3af5132928f353a12912120f240aedda53a961ebf))))))
(br 154
(br 123
(br 95
(br 133
(k 7 9 0x88a943f66e22309529d64dc8161ab44752748986244f19d9093c478a8a9188b14618813c537496764dc56d22f12b61e7459ba0622cd0f159e7620e7e52525052c25e35b93892cec5699a60c9c66b0e6ef5)
(k 7 12 0xad12260b1478b55191ea3165605296d9b2b788768f5adc8c5184da76833692255c6695b494b53b2dcadaa4ecb59e6186772b1fa162d52eedb239bc243b6867d9093b4a29d7010d58481b542cd76d265602dd8d42cd2570930ca28c3295473b9bc5449501084ab546a2cdc9bd2c214a2a5a910faf1628a316c916a89116ceb66d6e4f11))
(br 137
(br 86
(k 7 12 0x142286d7153f428511b5b342947aa05820853994ca3589374ecf5858514e647956c5888b119a20489308f3116ac2427650c54fd308fd094ac65b15368f24e42c4fe7ecdd451eb2942bec3b828a7ed650285252335aa183153366e7f298851b4445f64d9fe861026a97c6a94b559dcce51b0c3087ea128142852d864d9dd8210ac330542146a2b05eaed)
(br 96
(k 5 7 0xcd284669dc23c9b4296126d42ed252848cd295873b044a06122058611ebb2a2a2aaddaf5)
(k 7 13 0x1f447b3447942ed1362849b5587aa9442922a16ab0c7a9fa3f5f6122a1768409dc1f55640830cedb0a04bea126c0daa2c45321eaed48836a647a8ce96bb5428f6687a85b4da64951ea3b9361eaed47a45aabb19a7a81da4c903454da1447b3556c51112158a07d42ce450c5488937091f684cb5aa1dd2d26dfab1)))
(br 125
(k 7 9 0x1e32f88b5412a8f8e8475e2952328f7a915445aabb10a8e84b5e3094758a45497c2497c75aa26dfab11ea8c847a147926efd8e89b3ac9bb0d2d0c32966f3b8a86ac243ec545284b56309399151e48561cde22ad)
(br 149
(k 7 11 0x2c460b14ad12552892892ced56569dd9a0479f556c9314ad305eb0b13b628eb18a56a6ccd4c8136a15db344db05db151224d840a859a09b55b34429ea4d8752ad42ed0da4d906a56089b355622945894a831828f0911f562776290108352ac44d94a26ccd0752f906a547b055b09)
(k 7 13 0x19aa2c44888ed30e4630cad948ed06d409113c942c36ac54425156a93d4659a1870b608a54256252c8aa2228e133b19a0cd125023c9fa731f612334249e47d61c2d5a3d4c53343f5ea3d5aa4244c9431166aec8ca16334a514af58490976b04768528e6c184ab51f37)))))
(br 125
(br 88
(br 126
(k 5 8 0x2b63b3712252ca4f1056cdc78d1e3b2d0774dd2aaf26e948428fa1dd2b1d788eb4c6371f)
(br 120
(k 6 8 0x759b41b4a6429f44e54b979474de371d14a0f68dcdc4295f2f84b142232f84816d4b4706d4387f528a748cde3a29dd6d5)
(k 7 11 0x11d11d42bac1f62628f1b3563a414d57584de268eb1444ceb88b55232d10a226851aa8dd1c2267d30cdcfe0fa2872935453c6d4b132366ac74da09542d1dd71509e8ee25b2f1eccac507f3e9114b4e6ad9b83169221cbf3ae234714e4458a56cde361ed1b14e8895b3705696e5a1b52d2b496abaa5aa26388cbdab09)))
(br 86
(br 126
(k 5 8 0x47cf5265864747d3d5926107323e3e9b82be6f1d15f1f64c04578fa273137a87ad1c8fd9d8681)
(k 7 10 0x142226f540cb46a91153888d142244b9847988b5453c6e8e2bc88a5a1aa61206ba429fc1fcaf30a22c59bc2444cda285111928512e539e68a35457d14264a1a29d69705b324f2a78f8424eb3091f285113cd344d94a46d865b0fe758a152b268e0a10f31164a942867e35428511a2cfcf20a681222793fb0c0c27f1b6d2151649026d05b528ae79a2abe6f15))
(br 98
(k 7 10 0x57cb415ea540c544dd5e889330910a2343f87da2a04c95788915e64902490f5409b54af1051e3b11a2867232898d588cfc23f29b383dbb5119babe5a2231b111226f597b5453cde1222227b1b4b5118489799deaa713f324fa46abde291)
(k 7 10 0x789b4eb067a2a844b488bc542912722261210a810f2a18a888d1d654a44dd431578a949f8a12968e11d50a144762a529e68a294da47ca2a5b1123b1b42522bf089848818a87d26c95225e242489a3a849232d06d3c68a48c7c78a12f54caec3f450c54f1b3a6e3b44752a2854b1507d12b0b7abc451d3623cfa52bf576c9))))
(br 117
(br 83
(br 96
(k 6 9 0x10b21221616ad33450e368592d8983ab3452bc63efd11b27a56c2d0a46c56c4e5b0520a93a3e20436d144094af10571845b47cfc4091e475e3278585599c16e7e93a3e26f5)
(k 7 11 0x10b2fd022127e9ea73127888938fd8f9ce1646cb647deac33cab44cac693a26113a3a3f1b7e92755c339ccab23f1b2227a8a516320e3e995fbc616cd0d5888fd8f896a12ad3549195785a2644e370522650d138d8f18fbf50ab1))
(br 95
(k 6 8 0x8584a94529eac10f14c94a7e878c7d6708378c9e16cd1061fa11f117ab353220a6109966c448a9ea810f3016192b51ca3c6e12ad)
(k 7 11 0x10911147b3447d133d4fa3d5130fa9b66819d5189bd4994a88d1fa7d57b241ddfa44dea44d9a30d2a18684a3c9b52b04354fd4dac42c65a28f137e88586189bd59a3348ac14fd4045895e7a830b24ef13a781e6031514789a3efd10b11f117ab35320c182a032b0834064e0992059b11182fd2af013bc7d8628f2b44e12ad)))
(br 121
(br 96
(k 7 11 0x7aa029b13749d4a808f52371f82b0c9392741a02ed1da297271153c5274da371f24ef582891142a5102f585a9c295061e36755d7e1e28d90a509eaa5538f10f141caca79380eaad4197ecd11ac510b56bd44197e46d4e5dbb4314f55393d314f541a966f09)
(br 102
(k 7 10 0x8a893a3eaf78a0c47e364ecc34966e23e50cdde2bf0abc6c2655e4957ef18f85fa642b4fa28d455fb0c61cb461852b0d7ef19b8af3141b4a340ab4958f55d95a8f1738fa6e4f110419db279588dd5d7e112a12ec285111032741ab4398f21cc8d9e6ae4ec2dd5cda51afe6f09)
(br 98
(k 7 9 0x96c0430e6f1114f47d861b54e186614cc541115698456986859b8a314e854cc246192b47d5e29461abd02f10495e31f24e9b578f126f095f90544485839c2e6f0911f85bc430e3e3c478c444ee33099bc6ca7839c2dea4dc9d4e91)
(k 7 10 0x2442864e5d97e2ecaf8fbc45f943151375289b5d86195140523371ea123519ba957f092220da11f2b1368dc7e4ec38a8a711e41c9c3e94a16c36a04e6146611428896f7a9aa791575fa5a8561cde12ad))))
(br 126
(k 7 11 0x19a58a1466992608c178bd47aafc3053f7ac4c569626199a22661d9d2e2bc56bd43c52a2b506cd10156b0eae1ea52922c914ab114ac1132649225a43c8dac960b34668c17a8c1182cda7bc54f1f0ee2655e29d9214ef56091f2bc579dc4747d4050aa75887ab047ab357e0792c6263250a7d0b1424a742a949da3ecd1513097e17ea760bd4204fa4cabd5b37)
(br 120
(br 102
(k 7 10 0x12b1f029a55773715e30caf28e4e8f8c306297586204c93eabe6e8323e20ece146839381e4752dd14295427a9b42f8f6910bea39bafc19c7d618c530c7d9b88d295422452f27f190c3324fb37889194443268a30eaf370db3f0995fc9dea1f4c508c9b54a3ab049392fb1afe3ea7)
(k 7 10 0xaf424c132442562609860da2863ac1478c31f49bc757e08fac50a2c5431d53a94151529b51e5f85296c52a3a6d5383691a2ecfa8f11a368faa764bd43b88f93855d5e7d8f85894a46c24579f4c39b829612619b45185f489f57e10a23c677aa4448a3442a2244612222916192f193450ea45cfc489925543edc503277a9b54ec5))
(br 132
(k 7 12 0x8f2fcab94288a9c55d4e31489ab68af507ab051e182f553a3727047d5e3a2ae55eba2c55a852bd8a27aa50da4c8a72fd2260b14186ae304851e4419fc479b6de3e97ead0ee5384194e99398770ad306ae51a0cbf40b35eb37)
(k 6 11 0x55d8666c7d370ad828817a8539930511e53bd43d54e5f85f9945f94ef5a2b15220a7b4986489254048329eaf050419b51e5f88294a6d92823ea2b49b43695b4553bd58207d4193720d7e8166c9d15))))))))
(br 123
(br 118
(k 7 12 0xf51825f85d97e8ca86ba2fd02136bb2b4c17ac3c19a9526c26d9aa15d84083ed246d0be8150b357e0852fbd55a26c8ea840d2ad2353607f32a859b491420be81418a347936f560c544798a14628cbf155683351f235d84799a23d374914192a3af560c4c5089b6a840cdcd55f94956856956611c4916285fa042ae6d6693748cca8f0ee4daad8309)
(br 132
(k 7 10 0x3a9eacd11a0ee4da3556c513d7a95a06d47b0478afd9a1e2f562a941f52d62855c555ab10a3abb6547850bc5621422951ec111e78afd9a28eaeac452a3c334ee4daad8a2c43baac19a7512669295828f56c74488914d88e8cd47676a55f84daaca56283ea151d1372d5887a984409626d1e55ad5)
(br 125
(k 6 7 0x4a51914a2c5d67ac544567621423d4ac1106ad7ac2c479e2304c52b68a9685fdfc64901136a1568a560a3e2b1d)
(br 146
(k 6 10 0x3d499294911229b14a8eafc5083ba45aa48c9b4c94a142d52948aa16995fb3411d42a6c30b355652b1466891926cd9487706966a3c46a6c668694d94e3a52b04356263c4c58e93b2854ab1)
(k 7 9 0x1eb0b19226d622768352c54508cd5f98a648c51e24da95631d25a6a887c0519669291026ac3c33592629830b7a8cd19ac51aa62c044e9e27d8ed044b44e9231d6287892d89c75aa214c9192bb2b5ea1065fc2c4a51d5583d6528ea3d7713668bf2b41863a7ab14439133e9474dac4c90ad7a86d16c77668bb2c4ad4ddae2a99)))))
(br 125
(br 155
(k 7 10 0xdc971864aaec8d9ea57b2430dda3b51d7a8499429dc5487bd54ac108aa5a789b48aa563a475096aac4444da9692243c9122c7f3e8918e93912f0908327623151ea27ea5d3622f10f523b054a1e2831e214a8384cbc84a3b1b57b146a93b4458a062cf623092229dc554a11d3b4a560c549dc3dea222f54748d8a7155792d0af3691d3fc2440511304813f91136c5586ad)
(br 163
(br 117
(k 5 9 0x8ea0ac12128d84aa762a2160a20c5b6aac44552a06491cbf1de3a82c6e02ad)
(k 7 12 0x20b4507760c74354ed619057a860a3c25522d50874ac6e3b2d088b0daa355117a858b54a2a36a518258a563af11622b4d50498d9aa47c7536255490da4183f982a1a48c13c4a14ac7433ced4a274f112aad1dac17a8c12024a9e48518a569fc3d55a6d61c5447a0a589490a5a4c751125af16295a2b45295b4517e6295a589b458a45ab09))
(br 179
(k 6 9 0x4151121630e22445aa12b0b445eaf1082d155e314c12b5eb1514a628ad4092f6ac2410944562d597bac3d53a2c4bb6a901568eb3d484c05030f)
(k 7 12 0x4b4f106d62c25152369686ac644f5eb11788c52c452962490afa29b62b3f04aaedaa76a2b0f12d3d4ed8c8274ad29652829db458a8f524622222f10e27ac265e274c115e619da52495529243d65a46e2a3d5e2849b4529aa3554218d8a14a634aa448a95a6abae3e97))))
(br 135
(br 118
(k 7 11 0x15a6093b0517641583130629dd561dc2a677aba4e9b5d83290a6aa84815fb34214ee3358a19a6a9427726d76156852755a27426c56d24eeab0ad3b84721cab9dd368160bd405d90a712054ad55f83baad8a0eeab0ef1b17e8160885184a494940b055b09)
(k 7 12 0xa09324462a92b1448b5485a52888bf6a9110eec93564acd04eaacc5304ad3b8a0b14c1132649de162ac1dd8a9d15610659682ad9bb3622106cd48c568ad66c45aaf5162628eb5f92d17e46cee162832fe4e9d3068217e3ba4e911622fe4e9d1ea2fe4ec192c1462840d059a314cd8884da948d11b3eac455b140b1a4d5cee93ab60a574579dc445063bab42448782afdab09))
(br 117
(k 7 10 0x22aad24a2b447906a561b34608ad30e22f50c9429820f236a64c38a864a3c4751145888902a161afc61ab59b010f1274953d58210280a82ad1aa4e9e2a7ac4fa23c6aac458afd160a547b049392760ab5870510511f1d5287d4151d588829eb5725c7a91d0ef058dd1d5a0eead2c5ab09)
(br 121
(br 147
(k 7 10 0xaf3044950952ac420a88bc481578668daf12747891d4ac51463686d1e4c1222cd4093aad146369116690a2224469267488791b46696c44586a356a3c476124060a0f2cd202ad2c4b62545887957c068a14a76d252516260c14569631118a6a85b568c535563013686aac5229b)
(br 155
(k 6 10 0xed668ed96858b55e31d19a2963b0b25a788929dabf1e296b0d9b11085494a53557e2958a23a3b57ea5608bf3548d8a5aeb15620d2613343e94a66cec184cd216ae5f10a369463fb0d5b09)
(k 7 10 0x8da1246d0114a76a0315101454f1628bf66c467e87095668cd808cd888af30e0a1da92a94f515acd24aaf8a8579ea6d24492d16136723a22cc33b60a8883b59b111da4b4c161c163628ad54750b163052642960a88b0de2292a51aa8323a76a0a6aafe1357)))
(br 147
(k 7 10 0x10515af51e2578c5888569b5ea2128124a9d0f527ac584bc6ae07aa0a8184ab41f53a14b0978b15468310914a66bc4ce2650514978a9482a043c58a66c4546bf1861e27aa958a045c7e0a20b0922deaa5608a515a122bb3ebd5928f)
(k 7 11 0x8f9fbd4304b192857ab4b14c8c52b4c1619112c4fa5fcdc52a0a2bd8a2944cd5e3a1f495304c57a84c9dc4466ebf668a53d4808a541888cdd7ecd077ab8a59bb1586f120a414f5335023d4c5335e225c7a8a562bc44155a629dc103050ad7aa0a8ea9582415112958a8fab91d2b455c8f8ea22c523a88b344086095b5952850b34ad88bd66f09)))))))))
(br 74
(br 144
(br 106
(br 131
(br 97
(br 102
(k 6 10 0x37a447322cf31224b4e71f122398735388b1cd56771564593548d76f521645a849a9021c4de234da1c485a04e6af)
(k 7 11 0x3d55d28a4d41bc9a2ecef458f849cd61ac775dd155e28e296529a84f1de46bb7aab44981ed75421ee27aed5d7a95d2ed5f1d1275687aa2d4a061958808c31d8da175d217275783493511f237a9263bab48f926a510624c773cabd766d15e14e772bca1ae848d355d9dc4d4775dabd5a0c2a12be3a28459d5a2eabc730a8ab4ee57aee5a91))
(br 102
(k 6 9 0x1dc26b5d45aac2051e3f90e14f55c8ca54591f1e61b4619a87f91bd532bb11d48d168f8ee4a4a77aadc9488753840a0c2166b438f34a56b3ba6656af)
(k 7 10 0x29447522a70a7a28a78eabc4e86147429d43274891f52843a7448a9c4755d48a2dea11da09855eb715a8eaba2351626c990ee7aa2caf3688b48885adca0abcab2ba8b30ae457857d352d5c894a469d2b5ea2bc94a469abd51d3c48f92615b297a82988f674ad5e6d4c85ca4c5ccb49695b283298e9234ebd516bb)))
(br 133
(k 7 11 0x46430caf336034f08f5296e19a972dc4bb0d4212eb9334c33b8c316e7757cac3354e938619767717261a85ef132ba66877464ad16ecd5389712f2b2b40f2ad2ae79b3440d36fa9a9dd196185b9de4b1f)
(br 135
(k 7 11 0x19a6bad87955a56f51765b82e5ee7ad76568b0f55d857aecda15e7715e5da5e91bd59a990b77a8bb2bde7250bb52a4e8e848adcaf10e15a913b95ebb8981de771f1232b09d986bb130779583cd0561077a3a835d89aedea464f51e6771063cceebb1eab766bb44899a7981beb62b66f8993b8faddeaa7)
(k 7 10 0xaf4dc9ca70c356cdc2857230d5f2b15e1223cab58612ec35c8af142c33b59b1f0b930e6e2dca11769995bdc5c8a3a528ea9d6e0691dd36b90c2768ed50891274929843089193bb5eab70ab3c92228447672f551b0c76a4a48ced9684ebb4ee09b23cda990f63cb0c4e92d4882fd74f2ed7aaedef13))))
(br 118
(br 102
(k 7 11 0x11b8fabc5b87726d76579134ac9b29c1c4e6775585bc7c57a6de60f69d13248aaca99361034155abc559475066ebb7ac3c1dc975d95e5381ee1e9d5b82991d95824e3a9d3b9eabb13b95877a79137aadc87a024069e7aabe6e25c61a9c96840a5c7750aec9baa612e4394e7e102673babe36fb)
(br 100
(k 5 9 0x12709d4da3b0f17648bdc1154eadcbb2449b8ebec348b72edf613abb1560f6a10f6775da45ef13)
(k 7 10 0x23e9b91d93b0c3b95e30e3e9104ea6c9bb0c9ba56f58a8bb186771224e8795d87961bd626f713a5592747513226af156136694ebd5770f1134ed222449d7a89d5789883bc3ca98ef378eabc2451e4ebd5761845791e29cf7948a78d8f515f019b9e48f8a72367757a4586fb0246764d91d3bbed4e55814a793989140bed5ec5)))
(br 142
(br 125
(br 100
(k 6 10 0x4ad3ab71364794e4eab453855e8675a756e26d5a770873dcb79582659ab729cee4d89d838aba746d2aecd56a4c1dd4e3ac871556e1fc7bcad071dd76a1)
(br 91
(k 7 10 0x4893af51eaa50931dd0747842e564de9e839a53a53de2cd15e0eeaf17666a3d32176808c212d5d9dc7b4e9a522ad0f62bcd6284c6458a122ca61267bc565628430a2a932be0e12f2d24c4ad06af568ad2ca94d2d5d050d3d3731c54f125deab9)
(k 7 10 0x20eaf30460ab42be0eb915e6293746c75244995687acdcb294257c1d73351375d89bcac995798a0e6a76087ac3c4accf5725611deb371ea4dbdc285823083d91e694ec1d72334669071ee839bcc2b9073468b228b055a930bb14d2b11e5d9865cc1d424ac9b19a14582ad18262c1d262b4668c539c1c329e32b578a0850c551ec10a1368f2505827888b4bae5eaa5)))
(br 131
(br 97
(k 6 9 0x932bc669dc6099a24d5a1768da4d4a294993144cb355e732ae2ec95976c17a8a9c6c56cad26335428f0793b98a0e6459dcaf66aac46a5a3044c985ea116c11e4614986142d42b9)
(br 160
(k 6 9 0x8f15a3d54e736097275056932615c8499bca56087728593291823d5722dc37ae4d264a7455972274ab2e41d582734995ec5)
(k 7 13 0x43c57adc52b24c5142284c2b916e2ed423b9294ad5ecd0859dd9218a649e44e99a77558931826499a634784cb14c1324e6a714a5b8936284991ea5608932844996e690da4b4a130a643c92650a95728b1568d9427a95e24c60bd423685b051e4e956a12bcc6314c126a5bb3455b24ee2dca13d4cd2bc1cd9a774c8a525ab7314274ea3d4a152b041a4994996e52a86246a1a4d2d98ae5174f)))
(k 7 12 0x15e0ee9fc6d4f431ea29e373724e07756cdd860ef4748d2712756cdd4f0126e618c329d5af30eb1326195b019b8c50b9326a62dcc53269e2acb93c449cdcb4d3d331595bdc14257c069e50456a3c30d4a5b91ea12bc919576496e29eb97b9de570b0c12e5ea19a569ea999b8f553c3c26cad1dd4e618af19a60972777e8b9266ad186a10fd5c8c9264c3569ddee2644cadcc33043785d9853261ae5eb13)))
(br 100
(br 102
(k 7 11 0x538a791c041765599ca7509333b9650d32d91c1cfb0e6594bb256b79287726e1e0693baec26ceead07787addf61423ba649abee0ef31f653889adca73b8fb29ca7a6b075084b96e8b16efb112a71562ad4e22c6d252675b9dc465075085dbc4ab0bb40956673acef350ab3bc963f0b)
(k 7 10 0x3b85c8db07498eb29c83ae65a575251de16c507dbad3a20e7dae4959f6eb4994d11b2307dae4f646ca45957275c2e922ba2969ef709d2954e5752595bcc89c2c5396e2dc9b5c84e9a49b8a536a4d5afb9d824d769d294eb13a4c9167dae63f15))
(br 148
(br 102
(br 131
(k 7 12 0x11b2d1565b834bc4a152a2c579422bd1aa70afa28a1069aaa56af08b5dd3cce176a116e5dbd478a56afa185c96e5695e1ec695d93c773cc5d9e68b96a643d6463d457d547a95e8d102a1a1a0220cf3077308b19e66139a6437916799a41cd5a1bc4f5184f0c2775d8bb5785d95f7b79a065ac3)
(k 6 10 0x11f0a730e3f01186f30b77ac4c398515331f79c3c1e65b9de560c3bea0422cce4b94ea51e280adc25ca75296efd4d63f0b))
(br 98
(k 6 8 0x30ca54ac245870720229df6172fb87852b0c4685919cf2b983a4c43c917595643d0b25b075c9dc9690b3ecc37e8225f683bf54a21e95bed072e51aaf)
(br 86
(k 7 11 0x2e4c32861434dceec37b8c329cb7186777dcec30dee838c313746cedf69304ccacc3838a50f2810c28d7dabc42c8595d4549b839f68d5c883abd4a26ef70a73dd860d246add724554afb9dbf426ec37b89ba35f6176990bbb38bb3bb0c9b81d8ef670ef4f7bbee264b54112d505366126454d3657beca09f6b7035d0c09f239c944f21cc8d1233f6728aa04c2c30614caee0ef5)
(k 6 9 0x41d26a51d652bf4256fb41d424993a3ec96c4c4e8bb96c1dea46c61c7c9bbdc3bc2c809762bca624c973dd367abec4889b2be021872d5d94714a46ce4bb7ac1dfab9))))
(br 154
(br 133
(k 7 10 0xfb2e4c51f6cd172569011727762891264810ad409327766c7c1721dd76fb09920576670cf0766a842358a3ecfd568f12848d0de398d63ccee9913f2b4777d8ad1e6778fa0e81142468732ac774c853d573baa6fb4099d9aaf)
(k 7 11 0x26f3b404f522a5045687755b0e26f71310bb61ae5264b58a2ed9a33466b0cad8cd559361033961ab429586bb7ac1c1867dc7e0e173077a8308a73ecc3399339383ab0d77071723ee763ed5e294eb2e4c31865cbee3f155683b9422edea3ed5e23c5095e5165a8161c1d9af3))
(br 160
(k 7 11 0x1eb1302e4ab37c4ca70995ca6deb0f1fa25a4eae42ad124e89d132bbb2ab5eb0705cc3c399024e9825cc1dea236af2e47a83babce63d5729966bcc2bc2b50757a95fa3ec7dadca71dc409e6a10de8988c94f568ef572ddf695abc0af33d1495bc54a06740d1479976f15bc7d9b0b)
(k 7 10 0x126fd41c668c123c3054e335f62b4cd3ad86812568f8c3839f6b98abcc2055e334d20cd57a042ad9a693391f75c2c26cc37b97262883ae5fa11e2ed7222d5650c1d9a3acaf15652b148a8bb7eae45b883aacce75b361699))))))))
(br 102
(br 133
(br 122
(k 6 9 0x4d5562ad6e8d0b7358b73b9290c3415c93578a64a09279a9153c5331e651b0e52810c1518b9146815b86b17c3c6ae99a1e7755b24509e225e46285273c66a4089124f511167dcc56ed5)
(k 7 11 0x1250ab78c7445867282929f6b7215062aeab0fb87adcef3b14a5c877558c91f6a526419c993ee2a815d8839e71561a843b96e4764e0ce831dc3ed4a972ac29582a378c7c928d58086113261d854149430d256ac064e16e8d264a501e461b2a7333839357da062a2047da944c94b1d019eae83a4e6b4ccd5e2af))
(br 131
(k 7 13 0x3565a1f661a947db262af325a35587230c31e299b55ea4ccfb0a340b0e2b3503d4a10feaf8a9e36b4c87a9e26915e7aa34d59982ecf3509ea099999468157c55872916e938ab294b77b9650f2369471b49c2ad42f74c8991d40ab2bc96778d8991d65b4708d1d66e2bd0f35295236189d13661d1c98d94a48c326c8714aafb2c6c608c92945c91f5950c5498bddf71d)
(br 135
(k 6 9 0x1194947a89b406820a5235ee9b92c8c21cb7299250615c877559aa997bca4405393dcee49cf71aa8713a5dd564eea6349aa775d813af58fd04910836a87755c056eed)
(br 125
(k 7 12 0x2b5aa64c6ced11f5d96e12f4e9aabb1334e9aab776c64439354b96e26c649a45ba34c3a3861aecb776c542dc5098347968bb2bde22dc5695e5b8ad2dd1e26c8f24cb75ccb424d5ef10af49849ab68f1b80860adc3056e4e899a4d3b21cc34787721d498dd1c2ed1e8d8c960893324b780cde2a4c424d72051ab91e64a4d5a5bc04499421829316e694e852926bb78c65ef1d)
(br 123
(k 7 12 0x2e4b72b4ab156531f426d725b89155a2c2364a4952d16e55bd6822345596e9994849646bb2ddaa1565bc945b93355a663a23c672446a8ab48aec7aadddb1305da86522e4ab2dc64a863a0d629adc50aec97a04234a194a3ab92ac3c8bb2e4da3fdad320bb5098329928bb2dddb15)
(k 6 11 0xd59293261a832313261ca4ed0fa8aa4a948b749456b0e3a324a2d045355ed51aac33b428aafa08af929290af3bb558676c6d1515e49d6e24649ae4b74598676c75e701))))))
(br 120
(br 142
(br 125
(k 6 9 0x14a64aec19c17542455ea9711e7a9264dbdd4ac108da8f1543847e2aa54b8f511e23e2aa57bae43b8af43896b5457a3ea54b84dd5deeb1)
(k 7 11 0x82b04b115e4384b89bab89157ae457a46b182bcca7843a3e7e4ec51bd4af9b83d4a147ae4b114aa32be4e3244b8bb304b9478c92c4b93bd3c2e5ea508ee2ecab2ecceaf0b157588972ec23d42a50a528d825cbd6162843d54a2aca36493b1fd628b25a2d2c97ad3e2af7))
(k 7 14 0x41c57c2cd53d5250f7494fb529727594f578c97ac541d6c90fe75ac62a24aaf29e579ea93c2ca0c1c2be4aeb82a7480a0e2be1613b5295efb058ced4af73ac28d4a0dac95c95e26ceb2bd62f30699d95f0b8a88fabc57c1c5155f0b6a80a38aa958264c2dea41c42cfa92abc85bd47a92557bae0b5d1413d60e2bc4553657ac5e617657c1daa2bc4c42748d5cd6666a0c1c12e8d5c95e58bae0b2d))
(br 138
(br 96
(br 97
(k 6 8 0x26ef50ee25c77999473f946f326e23ea54b88ebd45894b373fbec5692925b0599894a0a932854707)
(k 7 11 0x295eb0b14a1eaa53f947072167b847e0a858a13ec768a1ee859f4f551d3c4a5ee85c9452972858529728d12d4d94a5cc150b8388fa9458a3a9b09382ae5e61930b475eb3311a4152958847a4c87ced4a11b2911b050a550c2d7209bd354b0b7a89309d49a6c23d4211e6749a94274b923c9ba3a6e5bccc23d4a1629d4d8752347a942a55c9fe3afb))
(br 88
(br 78
(k 7 11 0x43c2e8fef316b4dbdc13f3b95e9b7982ecda7d26def4f13648d295c9e7251272de1e44d2716eaf07d2be9b0b15f298388fae496a6c4da0e5babde73309ba78b799bac948f33b9315786f1a4af0da3fd3d3b0a6b75c8b7045ade926d0a15b936579fe3a16f1d0a14b95e5bca5d6fb)
(k 7 11 0xb907d2b5730f3ac618ad5c9d6971363cd862b572509fc2044760eb93f905878a396f0575abc3ed4a43936618ee20b4f5789b2ec30de6142eb475f6972be364b43ed061ee5345b24458fb5b8f73ed2ea120e799ee772bd726d0439567d82853d478d95641ca9c3ceb5cc165a0877d9236199420e7f7d8f399ae4ab8e8f341ceb3ec83b0d5a85))
(br 92
(br 128
(k 6 9 0x43ceb08da6992f315e458af7d90761c141b516799ee2dc6d3de9e41d862dc428da3cad3472f6a2ad3373ddf71d)
(k 7 10 0x56a643255a2bb073de3a26442d5a22ceb43cd30530cc4438fb6482dd5ead858f73cd0530c53d5f0bb0a0436891d351a53420e7bca6ba1864b0977dd3c42d2f23a69b54a10b7db253a266f30fe36c1c5869ef708d94e6e14c3390e8fa391f5b84a452830da3f94c1897e0e525697bbee3aa1))
(k 7 11 0x57adc5b94afb1eaed2160690d70b5babdf676a043d5762628e985012055e991e6544ab205ea42ca8bec8ec066e3cc47c2e4e2535183b0c408851ee9b294c355880a0eab1e67d8fb9da1e8157b14529363ac41cd29b40a023d49b0a13687da863aa55d83c93aeb0a6a3afb3b542f55b8a523a4d899474ed3cbd556c9))))
(br 96
(br 122
(k 7 11 0x2b52d30d132ba30d5b0b21e23c1b64b372e616a521e8390779a5e2b616c915a06f93a0ea3a992d2163ad0b999f661ab51e30ca9cb4859f6a0986ad5c90f4bc5bc2d3b05192528184bb7b9b47dcb4ea17693a5a755c8932dc505ee938fb969d53b1d)
(br 130
(k 7 11 0x27437986ad186b12ae09b7dc74a2a3ac383907938b9878ad4bc30aba8d30c47c745c8c35696f6575a4c4742ed27274d845c9d4a0a2c2d172723b3343d7211f2761c7c1dcbb8e8176774ec756222cfb4895310fa98938e91d58a748986f3ee3b1b4d8fb28cb72c5d641c24e0e49d0756a3d8643c752822ddf71d1164ba347588783b0d732d)
(k 6 10 0x26d7226d6252b145c9d62748f858a514a5ba0285ae49d7b85ca4e8d9ef4124e8db0e0e1075c93b2d13a5c94af726e30c2493a9b83c6df71d)))
(br 78
(br 130
(br 150
(k 7 9 0x1411a45bb5434a82b915e5da8222675b24c534887abc2ecb798cccfb6aa04648b93145db263a324c534824707459f6bb2ddaa9110a29889c3c57bccee23a9b23afb3ad2e1e675a0c9c95e9b93815685879bc43d5e43e6289ccc8ebee0e0c6af16f2ed0e43d7243cf3578bb899dd6eb1)
(k 7 12 0x2dc3ed023ed223ac7a95e75a0493a456ed506942e667d9d648b24a088ea1733504de459f6b90af939410e29196e7d22e1e75ac4162af44e0e0e2a08428e25b9bd62af0d557cc4349072dd6216f6b57c4c5c9aaf58790742c41cd26a8b71bd6285abc6abd64f39))
(k 7 12 0x3adf60b189bdcfb1225894257c2e4ad5083c8d0b11343e8243cfb8c90796addaaf50912c4a10629aa612c6832d7b84896250bde16354938b7c8e5a2c5457bd060e244a10bb1aab7488d550817453a396f1958cb5f71d16e3d576122c91225db56261514e5412a221e82bb6abd61eed))
(br 150
(br 72
(k 7 13 0x7dc1482834a3df71d20ac3102c503ac1e0a1747b9017d9d63ab920a2adda314ed8eb2480a0e315e63dd072365cbee3a2a7333ec4d99217c671864943c6c43d072de9a648c95d8fb4390791ae444cc383aae0ab10ed7ba1e05dac5f61d5871d8383b90ec32dc89187612465bac41bcc357b160ad5)
(k 7 11 0x9a8ab64962c517244d0764bd4898bb87b541eb0f55bb42e4c217255bdd42588c51aa50572611aaa11567d986b183855b24b10492b5ee7dae6031d0ab6483490e4090743e82610a9a830f3acd3015c89aa8ea78fb30c92871d657a047586f57b54439d6878fb22c91aecc383ae444caf87aad6305))
(br 72
(br 156
(k 6 10 0x3d446c2864f0b80b54648af62887a26772dd630503eb25ea1635323cab0b72165d57ae60a415ab4d0ee57852a526abedea2dd0f20ec33ee0aad1f649c6abd61eed)
(k 7 11 0x494f51ea15e50c2d1b2530f80b5430d622c4fb05082b5576192f57b8d53d41f43eabd630593d3443e0a295051ead57d893c1586ad0752c58680a16838529925bca4753145c95a5bc05f615a58c042e50631456c051f0b41e4e284939768b4cc5c96262c945b8a55dbedef1d))
(k 5 8 0x192f51015c81de1eab58c1443e0282b545882c61f333ec2c60ec382ab4828325566abd61eed)))))))))
(br 98
(br 82
(k 7 10 0x26c1c29e1eed20e3ac4899d4e14eeb26c2c859437b89d474a77d91d1875513a36d04f183c4491a3a475fa1732b26c95878b0e6e837b82e65e1e4c18ea5c7592f33a9df6504a0d2c9b8755cd0c3f6526717278922d51326092252c5cd0cd53cc760e2228eae4a714ed587bd45387aa9e1e0fd474d6b91e2a77d8b91e2609ac235223ca9e0e93)
(br 83
(k 7 10 0x78c1d26d51aa7683360f2d3c62275216c90fb64a7411183a172748893759073f5721da8891197bec48c1ca0879769ab0f7aa048fa12212669ea5d7d8b94746aa5276c0491c24504d59188176bd61e192fb53c244b99a9931f8591f1e23c572932528e86a9d4949aa9191bd60e8d)
(br 85
(k 6 9 0xf576c3c889930b11a859ef2b1ea8f88fb0cb985840ae5ee8f0879538e9dc8e97dea20499668fd33466a0426b313b90143d1d2fa35722344ad1d7aa3c335324d51a774458707)
(k 7 10 0x87a1624e0e8d3b4446168788d265118386a846933238e9daf51224ec45eebf10749a2244483a4d3242c444eef73ed923dc4753510278c8e5b0704cc8dee264c98793548e0e7720e13307949078e848d228ec1daaf50ea33532335026ac4536b9))))
(br 106
(br 92
(k 7 10 0xcd49d09276848a72bb5123a91cf5eb0f0a1a797e286570b13d87885cbd279590943e6ef31423a94a44509968bf2690b1371517e4dc251a29480a2a576229b36bdc4c9423a94a16e9129675968a12949a4b4f51ea790e63d64e9146894d744dcb452c445da3a14e61aebd4da07aa0536652345594e194551d5372d102404f32aa859b07)
(br 95
(k 7 9 0xa7091bd51153c1c8789b3d5ee9914e388b729cb24461644488a6c8e834d0d76574bb87bd5ee2453125e91a22cd1231d11d504e223b4b0754dc8d4e48d76f583a748ea2a8084ec749aa02cd858c311af51234892380b351d83876bd61ea1)
(k 7 10 0x83a643d5e6446167b88a99a591024d8387ac1d36a51ee858913c48d26a79b341551359b6541a960ea120e4c90b111669eb074e87aa224ebdc3c8d23c46d7a8811a4409c4834ec1d36bb0f742c93871668717ac1d3a424f742d07528444b30721e1231d12d44522cd3d60e9d216878918390f7aa954eb7)))
(br 102
(br 131
(br 136
(k 6 10 0x17ea32aca712d6192d5b936176f15fa6426d7622a7aaec32c757e9d0c378a941ea8eaac9ba958617452d434dcbb1524619cbaf51021865f559e2a55da84097bc5ea99ae897a6c91a8502b9)
(br 142
(k 5 8 0xb709a96e75488750ca694e8ab11e41adcb94ccb4424ca2acb99a8651868f2ad4aa1)
(k 7 10 0x5c9d51542c7990b50c2476533906c350a947a942142a509a20d427aa06720c37aa64a510b4088152a857628ca5284b979cd42fa8113246cd63e09b409965a085c7e03451031517620cf3468f308abb40cd5423c4618831766199ecaa1528bf2e44196e1776b48d7e5ca6426ca14b5722aa9cccd7e810bb4dc8350b0deb29)))
(br 133
(k 7 10 0xfb1dc205464eafc8ea6a5285cbed92a71f653878a649d5fc442e5e61934f53881445355f9352943ce2aa2a6b3f7da843254e17e812dc5d9e7111723c50153b268a44455972c9928f10f12ad92a717eb9172798bf78a866a176670f141a5c2de722acf114c6764a9d4b1f)
(br 125
(k 7 10 0x8ea5d370a54be3aa72228e89d53afc8e84da5e2252840d5c88a3a2965e971da888652963b3750aec4753a444b2a9e449d699276445d6a547888a44a53c488a754eb70f526e6a4559225a1d46549cde3a1ea9d0c94ed9479a6e474c9979ce22b9)
(k 6 9 0x4bae6569c9931f1ea8fbf48ec048fa6e4dc4d9431f5d9375b9272cb2b4dc3d6822647525669b2c7d7223cc12dcb91425ccde122e43291f5d8c95ca8602f3))))
(br 82
(br 92
(br 126
(k 5 6 0x475eaf71ea24cf58ebeca79f63263f0b0933c5760f261bd63b07)
(br 142
(k 7 10 0x43c8794e95a6ef30a13d49395936f70ceb290baba224ad264cc49cdc78cbd0f7a87a9429dbdc8898253c7aa76f73699c9ba2a87d0c3dd377893a29d8293b0bec22ab29a582284da24d293ca621b58707)
(k 7 10 0x4ac9b0f741c9dbce8626cf375a843cdf64a60e9326a2acfb29e55c1e9b1f0f71ef2f42cc30f7979076199c8fa567d9eeeb36883cbc9316e539ee3ccc94ad2eeb4ec444a5111ee83a1f4120ec312f1e683d2e235d3690743cf346878c4488a5d3af5)))
(k 7 11 0x42c7a92efb0b2a8228c75eb070f33b63e1e687a4e50e0f537aa6c879e67da0e3ed0f1495963a2971d55c1d2621eed8f8a0c1d0f3cc425e687bb487879123adaa614479506963b83c75eaa727a41cf38a9072167da0e8f20eab8e90f76a843ccfb4d9423ccfb5382857653bee3a474f723f0b23e4dbadfac9))
(br 92
(br 78
(k 7 11 0xc9246554879e68d9484cc8c50cbf9dadc11b5d838f72fc98c1df6938e8f753c9dbec43cf79dd0c508f73bbac7da4d1f648fb41cf710f49e5623b43839a47d9eec90fb8e9264add63dcfb2fc95bad3264a5e231521e2350794883a1eb721e83a644ca5e3a083a4de7650f73ed2f1d09779879a3a9732875d951d78a64789d622f5)
(k 6 9 0x4551f1368ebec5592947536f7080d3d4e5f88097f358fc2c1374f80a3a4762b070c383a1e1b497c242ac1d15799079a8fb3cc798da488f33d853937397ec1e523ed0f0f248c1e3af5))
(k 6 12 0x9b2841424dc548390f2baa094229c9b286b6b2c1cd2f58ea741d44d996028485052f4ebd5f64244ea6c4544daec814ebd61eed04bbac092d0d7653bccfb4d9d7154e824ea787a447d8bb87a6ddac9)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [105, 103] [] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
