import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1`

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

def rootR121 : Nat := 0x1002000400000000000000000000000000
def rootB121 : Nat := 0x2000000000000000000000001fff000000000000000000000000000

lemma r_bits121 : ∀ x : Fin 218, Bit rootR121 x.val → x.val = 121 ∨ x.val ∈ ([106, 132] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits121 : ∀ x : Fin 218, Bit rootB121 x.val → (108 ≤ x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed121 : ClosedState 218 (rootR121, rootB121) :=
(br 107
(br 87
(br 100
(br 98
(k 8 12 0x405130db3110151c544694715b3d9973f3dc3dd473dd2d221018aa628d0f64e436d2e622e6a78cc9b8aa45170d1014e87b5187bcd43dd741ee8f0d48880923154588d13f80a2c1237b9ee029d12b5f8bf8090120d6293172658bf20ccb48dea1ee7b838919ec9fa2ccb46e1a9136c0c83865c1c6d11e459765e41ca28db3125683a46262452341c48917317b84d9d426c9383c34499b562a925e23656234792a64a0bf91c1c46846bdc46afce32ba88ad21491a5e838fd958fd2b626a913a4ac89a2d1a61a08710e28d1133dce224cdaa92ba8508336a7662f9)
(br 128
(k 8 14 0x655347d27e1f5824bbf4304ca4db347e8fa14ea3469733d49b66829c7f8da8c53a2c9b16246bd44c93a4db2d031710a0e299ae889cfc42cbca195525c7f24e7f277e8972649b44c793e8b9136b56683364f4707a95e4f4117e66a972915b52d272f0f526caf2309b91c5c52d7e51cd51ab3085b35265a849d2336d7439a4efd4c83d9fd3ac72522666a2c69a1e493bdcb13e95d1064da8c49afcf7468a5892a528d49cf685a4c468755a88158a6d9a1647d1dc41a343e879378973ba6d3b0309740c5a8ff4b4c9134bd33097a0c6dfa44c8b46c1ee9e1ec3ca2ebf4b236bf468c107d3bac41d566b5235370d)
(br 88
(k 7 11 0x10b31ae51919af509124c979589b25c5c89738a064a25d5d28292a05ea13a8112e499b6330307b126719287d0fe9d8c95d0fa66a05eac705d968932469b25d9a4b4658c8269d4133919c53625298a466541b35eaa928e9992645440ccd1e1d51b20e36a4c20e6547aac20c773291ecb54866b04970cd1ed474723238c5430497a9aa4ad845a38c13e9dd370d)
(br 123
(k 8 12 0x8148448c97a89c45492938d84205211c4f625d97070f9b0c4c7c82ae4ef98388aa4624d2f03282859455055546921545faf995ae48586d3348d7c8899d419a811c6a2116cd3a93af912b42cf645b1c0e26d959131c5161fc9722d96a956cc432d520e254aac4bb2e52234184ca38891485163e48b1d596a93f65e2ac2628b4686d54d2e261f43094e8d31211f4b97845c54cdab9c45688b5383aa447ca2c90a5d96a90ea1d5f20fa9360bf6570d)
(k 9 15 0xf91162a440a5cc14dc345ca322a46592e4f8686d1169756c8425645cc4da435823d4ad7ca8c4d8bf8c8a91029b07f40b2d5a9d09b2a55a1665486120a7141e07251351b51a488cd54bd40e26d818711514957e61335660c2cd54ab45f9466692b7e88d28ccdb6c344b87e9e4cd59ae52644c1fab395ae42a55b3149445c7ecacda54bd412ea93f4ba11b4b51c354f290b59683faa59a31d033e47ca9d1a0cd28e075108d6386d3889329c9d3350212645c4c3f926cd54cc55a0e24ac6340b34668cd819f28d22e7ca56a75c88d22c93274c72fc5398ea30815691328d1a0c75f9468d146ad4993b2b0935f87f24c419734751c0e322b45192b5f8495032b22ebe8d14b55e563c92b194ad66aa466a6d191524d88b468a9234ad8982632bafa342363630657191229b51a9c2b6a5a0446b05462368d2457e116a91275b0c1206b69b669fe1b152a29092db08f9586261027cc14bf0a3d55fb210714848149b3419b61599357cc4d724850325a63a07150bf3356138903408ad90acc0ea913e91a4e8814855af9929052fd21159a3903a792ba8c549691346b063240c2357e668cd1255f99a611d482a335140acc93951958610fa9192be48291724d7e4e52d66b05ea22ebf09a3acb449d4b898c71fd7e8d0973a88b5392749849c4d52ad09b32d029d0c74ac93a2e7f0e2419d5ea2268b1361ed327f0f69d24d5a242935cb36630b)))))
(br 145
(br 85
(k 8 12 0xcd2e486972bd12b66aa449d3225552c70c718f3338831ce22f537251369392794bd5224a465c8463933669c44859a63863cc6669554a7413b276384e9269b5e89f2fc2265f8f35d38b1d3222e53e1a49a35730118e4057a24a7140466a54574cd38b1d3231c334afc958e955489f1f295a344764295aa572f709f2f50a368999214347b9b5729f19693a5451d321cd2a494cd49a320ee9593b1ce226666a7c950f7329273e92abd4d91304390a0ccb26690c6432c41b34caf5266274936388323d9a710831dc3bc958e9554ac41ee519b5f20f28d5e88d4f8615045ec052a3dc389f34112a899ef311261c53a7bd455210d42a7cc70c74ad0d30a544a93324cf242af43d666254932d89563aa44983ba5493389b562c5)
(br 101
(k 6 10 0x2a49d09f9999eb10b13f94e2044853eb167c14668242f52431999aa53a2a54e0298b69f204e2b90f246642a967a5c11938a64814e94e2643fa06020c6816788c91993b1c538fe38a0562b5)
(br 77
(k 8 13 0x22acd17e0e2ad19b310cd38c95ee538716787b946cf2fca3ad6029904ce42a707166a42cf4baa41f281bd481c95012553a25492c541d49d92bdc5f8637bc057a1ee82c95016785ea06f712a1266d1a57abf1255e84ec94f581c158a911198a895129b4a0c12b29b4afc2fe1a4aa352604d5ebd44b91a25e425188166c359e3e43e52145e667b93486c5529538912648d1222d4fa4a84aa4d1a4909346b36024147c92abf1f24a8f73e4952da358ac10f531692206cd92925103a3bd41b5825ad7b1917a86b3d0643440840a9cc69513354b34408a3a66817a87accca7329470917ba66634aaf48c90110248bd57a05d40d5c2aaa0a0479b3cce1acf4b89f8c6bd0962bc0c2be8ca02629b606314655e92b695f92540493a7c8693351e3212d2780af56ab1)
(k 9 15 0x14b46ca4a7132cf0b98c98a29c54ab454ae52e1294c98258972713157e18ea904a4f266acce2b90949b4c738b051a9316a33e326289912ac146a8c314cf56d1a11912e655c92a19aa911ab956a7d262f4c533c3f89333d1a24d521f30562d84172f97b88ba36024d4bd67c1c5ea02499626299ef517a274c52c62e24c28d8224cc55c9623cccc9ab3d3f19418869722a55a8cc544688d5cc04498793351a54b3d66464c50f733c7ba55828d054a359eb32322c4c1628b94b86696644d5a3352aa9244334e21ef5128aabaa31540922b9226829ee66820c4ca33dccd3e8aabdc50eae9fca52ac146a4e565b19e4d4c50b68dad9190f5465529d06327d478cac43051a464f599b145e8bd315521527aa749518c9f5888c9d5827f17a6096254a9d062a49287f8cc54a724e0f3478cc04549322b54f16d1acf59c6c2d54e405ee19a3c922b9132609052cd732919a9d22624ec782a9c5a97e66c0440cda2fc9724eb5408934f8a3a2b1949d8eb1095b1e4a31e021291e53248b1d5af7389193d43dc6f4c922ad21a8c8a38cd40a3cb38089156ad44991e1c4ad488f718e5ec0532bf3f8435825ca4ca70ad48849c358209155e5681a043cacc82a9d73151665185cacca5af6262cc935f8b32f48166c040e2992464a40e022455af74688d1e4a34140e2c73e51ac1081a4cda2fe1a0368dcf2935eac451a2640dee15aa7a567ac0c95b1c24b614c53a7aaf60a0e2c71eabd5fa458a7b))))
(br 130
(br 163
(k 9 14 0x4dc854b14e2f4f9628a5ad662be4e22cc62a2c909f29b12158aad2a2cc3a8e237a2c7b5cc9c49d7a638c52e5f252c588ea334ca5fae45c99a5f92ead90c2c315564d8c5a58bd0b155b1c4dc84b5a9631536f99383f936b13145eb3e364c4bd262c72cc6397e409722fc8326d22f985c944da968187b0916798a8b095988b192a6c31d62ab93893936b13163624e92a62bd16698982c740c98848b1e4af985bd446c2ae620dab1a4c2d8e09758c6c9897233c26a9d8218298c2c9b1ecab58d4d7a52c5c84daf56327045a5d9f1b1666085ed2e630b9082c4cf5cc9e07191726085898aab18298c2d8e10b8aab48a99eb92928a99ec5465251568585898b53a5cc57a3145c88d5698b4b0bf97a4a52e630b7cc4c4953a334bf5684ec2c275667c9c47bd0424af9859257b94f2121631c957bcc5321f4ad2544691585b1c1138aab47d498954eaf4569ea38936cf2628a9033d82daf59ec54885ea9c7106f53bd47b84d9bd4e1bd26950da44d1a24c6f4ab1582156950fa1947d5ec641f4a74957a0b6398dac14aa6c17e932ad8e2624bafcc14a9c424d8e1b52a24c7b5eb15622b4558b639af498b343052a4086f53bf4454c14c61617a40a4caf83ca4d7acf2d8b519e5b59a345585f92e2da4d02574455f2aea344b9f28aab4fd1ee6785f16d26cd458971e42da34cd599c44a84a96c33cde915eb15732b)
(k 9 15 0x4fca73dc49d670b232c11ee6789529c2f55b1522a2b4f52e5f298c2c569723e64a98bdc5c9eacf488f52e4c51ee2361695609743e4e253890accf924f31859254c5ee2ccf91ee67d0467927859ef311ee85c85720c7a685364ec798856b1cb97cc2c2f55a5cc545255a292f94557253495a96f992a62f712b8ab1426e4e7a8bd98a2617ac517a62a2c5ea6e56cf48921216f5217191724a9ee678912554e1b48d2558b2b609bc3d51997931464a59372532e4e4bd258d9272932b07114e8d95ae489a4e11ab995cc481825d72cf2beaca9e57198a881c64a1c9531116183033797f2b09d7c9727a856d7c4b89d37d4e632708ca5eae16ab3a5895ae42e45cb3d16bd296b3116c70b94b94e494f54ebe6fb2f8590b49c9894b97a87250b94c64e12e25d16b922a5f8b94bd24336a7318589d7ecadee810c55ae4a4a5153dc4951a182f962a334b9785ea427cab4952423295ab919e2444aac652f54645894b679033e5ef25939252433118e116a5cc4a5c664253d253d5f32f11615a7ba2e425994f81d0e1624ec706f5690b97be418aab8acfe2626c2db1462b04122bd2da42b9095334c1242b9a18589b4cf3e4c1628256aeb97eca413962972c1272a4be6ae172b30de5fbe4254de5fb069f0b05ea455a0e2916290b13fa2838a7cbd13e9ca06ae5b28c524fa5685f5ea4573150cf19e71928308815fbe4c14a898a6494a455a25c5b234a19c422a60dbe86a48f93069e3e4c1abc2c4a6626095753df2fd5cbde5693))
(br 140
(k 9 15 0x31d5625d969d1215e97e25b2f44c4bc84309131c53abf598a5c4c498c22cd3abf98c2c37a964bd2e51d7e44c25d965ec8499a96bf83c0452e8e14759c4cde0de328899bd4b38acc3c9021ee42ad5a865c852ecf1968391324265a5c25d96b3858c7086cbd96790ab63c4e2a1e50708389cc58a2cc26e5e90840c84408f32f65a5d9ea91025e94d909134842069b2f8582045d4bc84405664acb322e2b1310659a8d4e153470bd98c2d8a51ca6a04418a6a04f32f132296b346c4c1ed323f516418991b481102791025d4bc859e2ccfd10a40af497a1633e425d0a9434e2808bd2670da0883408b325ccf909e4a3040c55015eafd26b90811023d57a9753845b3c20516a742d0620409a974091acf315361c47d25c2057a4f98e834988b20c4d95345a5c29c9326825d4e41cb54d3ac2c1029720c9a20ceacf07e9d47d4bc064222a8127c59a643fa0267a16a389a905268d1024690133d3e52d26838983a93221b1540ad44d90620c7d6788186545cd60220d0d629668d518993145998e1851540a4d7ec113125d3e25d5242d7a10d97c55070bd41b3c8aa160bd2a5069d26c4be2a83a3c963f266938cf97c6c678da8695219e1954f275e897b3c5485b3d57b3342cba97ac92112e6089733cf21ecab42c344d92e12e4ea0c9b819b44797e41956c719e31cc141956a92361761667890897a989781c2c963d899d9c4ba3d3626c6290a5496a8f55af68e1f4a70f68f1155392f6789cc0d1722f2f8590723665a7c8399e9d18267a6e6642c7b0e254a7467a6e8e8321645441cda60c0d36bf2362f5038592b42c38d1cf62f50d28f030daa74da5d022570d0cabd0e29d0e26d06d17f2b40e2a52e0e0da1b4cabd4bc945f93e4ac55ccd275e97d26b1)
(br 95
(k 9 16 0xc1264264f6559c44ace28d11a4c4f9558914c4ad3dc2c4a885a541670b4aa35822f44557a9b15a2b57a46d8e7b4888590380a6c0cd52e62ad3d61645d3f46d4b809ed327f0fe959363d5311ea838587aa047c8bd40e0242dea8d28c4057a40a6c3f48d1ea5d418bd3e53631cf9184deab4888d404101a592cee53cdf0b202a32624c5f2ab4ca742b62a11b4b8581c64a7a95af913685c0c1c55685b1c2b6d21b43e9844550b7c9648197d1abd48886a6250e4a8987ec84496d2309c656f70e212e819c6d23e5315187f24a7130ca43d9370128e2cc639f29093395a9f552632d308329024bc943f4bd32cc4a7bd6d30b4c84dc34f510b011365052995889a6295cb6169504a9672b86a028d6087c9c41f27195a343e656fd040cad4b7c87cd3e070b5ca4c4684557a9b3781c6568da16c72261eb3f9aaf4f642c3d50b368be1e6d2bd31d2624444d0b4ad2a9318e4a8931ece2254c73e6168d60b14958f628e1b51549b1d5646c389ecfe28ebd45c2054f92c0c8a8baab17a639ec4b4c19597a454616388ac954f81a4e1610abd2448da1625a6d41d569508aa4abdb4a4d8a485030811fc90a57554b52a4b57a24a36cb6064b1023157a4ada536b1)
(k 9 14 0x334cb19666bd430a1642e42ad1ee669c486824e66cd3881447199b34f7988ad12585b34538de4fb2c56b3e42a919e7b92a0eaf729c56b3d969114e3359e216757a8a74ab047a8f6958f58592b4c5250baf519e12a3894f2ba3c3536b112a242f56391509b86bdc3dd37015e89d26219a7186bdc262839c58f014c86698e99a7466bdc51ce231d2130838b3441e664ab1d270d548cd1274a926c721a668651f57a9b0972546399a7186aa56211a2452154bdc4fac45e891458cd3892b3e48692b485ef071ee66c5552935c8511847121a89838c347bcc5137c87925424c6f86899a2cba712760ea9023e8e49c34e27aac58a254f51523368f311222a4c231ccd388910a983d1c669852af712a1c5215497a244951527163a4c63891099b3553314a890aa44cce248b1c4c66685b2dea9d0cb4d854995ea31c9b2630b4a854b344c926c738ac40de499c60e1071b68ef79880b6bd4786d4d93141d2b4713f36a4d62c596aac33d7a588cf25a9113e51d8e40ac4e2244908e226c83a2a7f48982f707b1bc8160a9c38982cf09f3888141e9617b474dac61a1c50b0e252e0ef7102205961ed66cf10222a8b1ee7b6399e915692143493a050b1512271540846d2d66a7095bde1a1bc8193913256cd9a9032cc56c8459c4c9389f2268d9ac1c3366a22cb346cae96cf5c81c4fd6396631cb38697b471724d8bd4e8cd31d03434e22e5666f1664b92720f134897335071329351972783a045e8cb408910973f3048a9828d1164f9c451e4eb32991740c9aaf467a1a669c4378a3409fcca25c93a2e97a3a8151c44d1a4e84f91640bdcff3583d2e02b5))))))
(br 99
(br 101
(k 9 15 0x7eaad8a19afb56838a461c66aab12e335f61eefd55af421c93a053a24637cbcf75388711d408decd4bad602892020df0562832bec97a5d4e1ee8598a6f0f25bccd37bec4e87f20a719492f85a5d5a10142e5e97599192426689aa629d9491321a79809ee71056a5a4c59b2f37c2c3787d434ad3c89f17d3ac55587111938ccc1fd5a44c2c56912f724649c9d2f50225e874bc056a990c57d94e1e4539bc57d2f85a5d5a247211274e89892f7ac9e524bd138a90d09389a76027b9c41e4929eb2d97c2d564dcfb26a83a16454919f7354e89aa257b010973fc344e893a9e52859ee21e2aad5aa4448e5e62a2a29c9fca466c540eb0d4965e2752942e421ac714a438c5498c2d9b2d1234ea1629b0b4565f194b84a92e2448925cba0ba899aa461cc791f266919a89dd272f14f24a86a32614991225e71254897b84966295629bc45513448899ac8362a7d5615b0b3dc4892ea72256a2ac3e51e18a894553f1308f8aa16cd7daa42760248d2f8a8934c44ea06662cc62c8c9b8c54664683828ff1190c2488895499479ac8894093f19a99d7e468f03dc8ec63c9064dc3fcfc3fc9cb6107591072399a7df646454c54892b699c8c2a64648893c8d12a75a862cfc8c86d224ba31459905464db2517a3e8714e91936d44cd49a472f12735883232939aeb2106613ed2791a7d56b1)
(br 122
(k 9 16 0x8da0d831919afb22e3466a28e367dafc2432748871485522fd2f24da2ab0973059215f7da3d461524ea5a972ae421572d0ab7c982c90978dc665ea71f62fc4d64eab48893aac2ad1abf6889f0d155cb4fb5495b09564acc234fd49e5e3357eab12b6482465b2f55aa5261569124e2ae5a82b447daa49394f51a0a25aa90da54bf52797b254f291194b91b5f87f4ad1b6494123359325f646464927272a5562a47d956939745f8bf55a4c68a861c4d12564e33552c99483da5c53bec988beab0973c8fb47c64324832fcfb112ab39860a0cab4e92b3ec2e88f86c643d957274b9c42fcaaa6e93a32978d88c92c8d8a7939edf67f2323044b906b3648a6c65375587f23cab7daa68eb11665e8a325e4ba7582588b112e5064e9d3344e92744bf44e963195585e93b3511b4ebf43053b195f87f49ccd11949cfa12f2766ac593010b16084b5a359079a09191c5522252d68cbc44926b1558892a4608913466aa3252a3ac5f64c446956d112249ac4488834eb060a1266d2ac2ae369d3043d9f626f358da4448926b15fb1432449ce705538cd5587da54ad2c4255928ca0ab320a0ad3db251915a58c9d2e49d7cfe56456c147d9924bac51e234ad9667c8c1127a4ac52f2d08925c53acd52292975898319156126b14b8ab7c8b1598599bd830515a2a4ad11aada9caeac52e2a4ad7c8a7608ab11a4a9bc4651b20931404da9759b265e25c911374b8929825d49ac44888d274919c99aab08d2549d9789d13b7b13a3451b39a3acd7f0b)
(br 94
(k 9 14 0x10d183192546095230633210bf8c92a9d09323c46a9d5213e55a4453b04fa2455a15246c351915298b34bf16a5f8a9558a94d498c9df613ec18cc4d1315046c960a0f645c356a15a7b5f83e95a9106f9baa556f716a1224bab60a25d0544e322329712209f3746498a333544aac96a0a8ca4e5e2d44aa622049156c144b9531910282bed1e2b4932ad7f0b095246ad224f64c6362ad252567d95731938559f68321a5a9562be20ea30d7da25522245a898a4b47829f68f26e49531a3afc5692a4b5125faac829255fa4e160ad4b9e422a7d9568e131535152ad1e168f17e7f93e51d337da0c4b97e85a4c13e6d2a51225ca93caae32b109f5f9f60c3412265fcc5560a78297e17f374191661226274459860a5fcc5323ec4991344aad5212b3788b56c141ad3efb13ebf4883da4c4fbec48d1e0ee490db2549afc0c29f24cb64648dafe6e831124a86d1e436afd26ab58b1446d3a27d622c51b24242d63194b91309fa4e8989a7c47906b17d87b1fa7da24910916294724e16b15f849b14912262fe1646d3f49c4592e1b49732cdc308e646d2e4c53f93d045f94d97c65fa89558972744e8834b87b47ac4479073e97e9107b9627b478653ed06990f7a8a3285856e5e6f205fa19a8b1621be26ab93893a47490cd9bc749f97f357da256b01)
(br 129
(k 8 14 0xbf9ac0425d5f4d56a15a6f25d9226a62c057f3307f5885fa44b19285fcd60222ebf62cdc649294b5255a87ba0244ad66a0ca4484366e9768ac48289764ab4334f75691280889344ada1ad4fe23c56c5448d5af74680dead9bc158a7b07fc656229f2529e20e8f198a89f26e56d3751afd8a0b52c6329f23228c9f62afe031b08d5f838afc4f91e4b92606b5fb0547334e8b32d4ad14666aa4bf8a85686498268afd468d2a5ee16a5f992939c45a992a91473c9a248c24ce31547c65620ff60a8c489a258983051223c8da4b496a0a6d38a6e1254ea6e9124649b444aa929bb0546bf62cac56919498931621932556a5c92a32224b59baccfe256a387b9bc14a91a2495010ba40c652eb1112809254048096268cdcf6b547844cdc2d41848d9aa2446912939bacd7f0b)
(br 73
(br 85
(k 8 15 0x2027d1c4950fa911154a4e21c58a4aaa466892c15415ccee2a4a49c4c59592d838798cac4a498a464c52a47ed26a2315f289089859fa49d5d3898a1b4a72568c9c43e8a920a8cac4db490fa35d5ea20db270ee97119b2a5aa99284493ac57cb4444a0e1a2979091548c8941dee22a71255016681c52ac908925c821257ca1a713c9074a99a99097184e24064e91242388c54c5194964e1950d4951930aa41b4614a8391c53a2249d6281b6ca96c9552d19784e99a71314344daa922a66a323458b690f22a4d61a2809d5254a8c53460a4059b27a79bc3453a448b118ad1404da2c4225a258b14e6309013162a232809b4464da809cc8c8fd0e29d235a280a1a610c598a32868b1a4a0238c56a209d30acc3152a469054b5224c8732ba95985626d1221f56315928fd2347e91af74549bc2c448e22349d68b15f22659abf)
(k 9 13 0x29c7f8fa4a8732253e539662547bb45532b0d1588b329c66aa4b195849e56b112b549630d19a182a3334b186a242572558b465a9704bd138aaa4c114e8a86d274b2a5b2558a5e5614ec12a497ac4182b324aa997a36171918a4a848d1ad113742cda911a224483628734ab054e12185a644ab04d1598194d162d6c1b58b2b166293194bc2d630503592a6f5384ccdf0d3444aaae34495378a8871989a26d19b2d47cac1ae324a9a30b5488d216a925612a8b85915a79bc859fd660d154a332b25b0b0713c93a41d521ed9a8f0d1859fd62c908098a0e630ac72558c8ca198b0709d2c64a808b1629013166e999aeb63044b89792b44fd22b19182244368e6d130672292c18ab1492aae668c18aacc8a9494b64a12e1f62b258c81f4da114ee734558ab1959134644cc952f4dc254da4e868c9555a3dec25d15928770e244a5d15a4ac616bf))
(br 150
(k 9 15 0x41cfb1f6d121a2acfb4ac25cab95aa5190a4a4aa37d89555c9e8eb1060a8cab449191c53a0f64391a91568959ac4fcff43bec38aad52122ad15a86a243d9567158c545f947455165496217e4fcff2fdf74725617efb17e7b91d6d4609d989521b56268d1c3995241d2f688bf2465f58d6d56c50a31928b56962548893141452a6293144aa41cccd4c9154489d225527112362ac556f708d19a6f324972a4244554bac4abaf80ba975895659d1d7e2b4d1156599634bc94689631997c2c7f885aa454ac41fea9998a97ba17314a8fd1ee3ed2b5392f1fc7dbfd62a9868970c95992ea910b64cc425d5232617211273c90b6495614798a93271930b4bac55a106a72563fdf6a3162ab628f71ee4895260c343dc829ee5fc2e62ad1ee4488d53b45f23dc64c2c85c8442e4212795a5caba489723e1ab16689513264cc42d4b34c992710895596a9107ea8d12c112f559ee2ac9753b44538d155b15166914356c45c4c89beda20e2ad21a8911244ca3b366244ccd38aa45493a2749f2a44351a54a32a344b062a3444c4716489d68ab42552ea926226295649122fc5fa25a2ab8584a9311c55ac913a5a87356b45ee11aad09f9ceb6ab0bfad8bfa3b045188725556a96292b2ac919fe1fe8efb0654792a2acfb4483fd1247d1e5668aa456a4a949491124acc47da5725a3c9c95847cae8f1911e4f8fb4188327e7fbed462468925556c50bf4b8b9ab73713a5a92b473251e12abf55c2d625b)
(k 8 13 0x7d40c6546c11052fd22ad0438e2fb2ae8244c7f8caa48297e1129955844afd5a1021034d97a24fb54c2c26632204995f89717e99598890da3aa6557010cd123158287ea8d7e26444aa556f717e11548afd5a5492349c48cf29917ea79239f9399789593b445065ea955b141f46d335f646462bed06454a1d6c828953455150d277d81ee56ad8cd1d0b4b859c8d2b42c216b3368834ace47312315097c6d2b8c86d1752f85a5d7e1479384ac8d8b3f04bc168e3de472f10b4aafd56b1)))))))
(br 90
(br 129
(br 128
(k 8 13 0x4fccf48c21d9e41d1ec310e119a5a2c8ca1d9eb308ca6a85a0d7abf1121fe4622483a3d862427f59859c2c1febe8da1656d0b9aa357e9d03594349deecbaf93526af72c67e26a6523693a4689345196794b46d0b5fa5c8c84683aa35734b2d92311d17a8ec96971949c29ecf41e4a09746afeb73535848d62a599b4f41c1ad7267c64f63048119b4f26a6505ccd697071825cc65169f0b3205238e9250fe6799430499204d6bf14b4dd16899a843d3c93b3c449928d13e4797e454fe9d09d91a4e99c7632a326e3069e46d1d9f8b30d64fb050724e9bc9411f236890d649d6421fc8f5185e825eb2bd4793e7512e64a472558860cd48ea4f4113e474ea4fe4b237b89ba7f5917a86a3a46c8c9ba7e244991ee8d91c957e48c9b92737a8e2f6468913f59b259a9b)
(br 103
(k 9 13 0x12f4910e4bb2ca489738996a9196910a9438a5aa5162b4a9478a0a05234d53e20a7b2422360a8b4bae445893d247b4b8a4c9ca3a46a951b44388358b6a9246926583994b45aa49097e66cd5722a5a30717226a9f2c29726a49ec299045d8696a9388ad49d0b14b54c549d4083ecac9699491c1ca591e4bab485afd2249c7158835a5ca30af9752351aa5271670b68c9496a4628e5628f2b32c5c99638838caccb23d041352551997235485c88b3351341146c19ac3432d1e194ad4c97208d45a5c596469f11da59335fa429908b1d6421174b43aa4e251cacccd4112e828975f9468927424b4b568e215b415cc55022fc5fa741d48b5c92341a7c22ce220a438d68b5c906970a397d1217cfa41a8d8210ea9087236caa30e2b28526574710f333aa5c5fa4a28eac90333418bf38a75a2146891467d1c499a1683133418d11f5472529e93b2d6319)
(k 9 15 0x1072452513651892a357ed12424860e122ad1c64a1967109ac18c82472546a8c4b91a4650e9b68ccc14757d0254d857211e6697eb983851a3428e82a90cd38a6e1a17e282b951a045f88b4d8bf3fd46c18c82f583194e87105f1c61a15aa32fe4a810bf9284dafe1a913fc54929211364b93ac18c8c1224b368893ab54f1662ce43191253d92559b44fe24a91484d1478345254e8ff4f01bd669d6889d60cdd7f0b044d2502908a949ec24545492ecb28d721295260a565479688d91a6c5fa8da2244a4c846199650516b93460e04fb0ca335897257152251623c9765aa4688a0cac60cccde0f68f0967f060db6566fa388ea5696a24a09d5fe9b0c19492b8a88b44cd61a49cb9186a91525cc8425ca33a93a811522f5364e8ad41c3aa5e4e1fc9d468919ad729108d4e89ba7e7b1fe970f64fd5f46c8d361ec91a35292469d51b464af704bc2c9b5f8a325c25ccb5ea3c919368aa7cea27c9b17a8f13e246bd2466d4d9467d01f92e4f9b57e2464baa4919fe6d4d9c64a07f44a8c8ab2c518a332e66a3c649ba7e919332b6977f86d1211eea6bda389764a6e1a1b49703fd125b9fa46224b49c4754b8978c94756c3f92f538689f9ed2325e4a9b136137253f92547a8da2b1)))
(br 101
(k 9 12 0x41c67a0f531533f0a723c4951947b3d5226c23d9f1906b449629f8a767c057a4fccf044ac63229c91a6e02bd2ccff2714e41c89998649c44fca78688756a462a1139a8c399c549aa67071124e8ff21cff3f80848a9c1c66a4863224a809ac8193a6421a819790d2e43f48199c6642a967a2c808cd0c9276bf2199885a035f93892a329d10d6486f54a9c959670b10d458a9a6a895e92759c065e2a64951990aa48c912bd0a926a40c665e4d52193a2c434e24097a2532154cad9e4943fc54334ea44840b34ff011255490e2e4809952b2b642cf9fa5c2b53f41ccf938c92e52e26b15264b93244794e27e7f3f52e818690533cb1122589370d24e07f93a266a4cd2f0912e8992266a14e4bcd4fd40c9e83015e8970de8b11e112814bae44b99e23c40a5d732511e1172f4ae2a1be0e0eb3f0eb2f4ad2e26e8f10299a569767c3552f7)
(br 94
(br 104
(k 8 14 0x12144ccf14e1ad3e4d86099f193ec4e94e67c843053e09ea767d2d173307f599564f87f22d4e2ac9b27c234d6a707f4eafc4dac45393e45b3e7226c379fe678fe45a9d0a20258a6c48e029f2aea714ecf39c6c4147d2966b6784de6680a8ec126ecf5387f27c26ecf45a9d660a717d127313a4488953a2d563052324b0b1f691a430107d9194748d12b14dc9c48d3e4ac95a46855394b49c7d26e1a696a74592311260a47274dbdc5f89d4854e0fe9113e9a8564c7230c7352363f48da59be5e6b07f40afe020814189a44c149592311b35979254064e6b04f9028ca4b4b41afd9e46c4286792cff3a94720d031949c4352b448ff3aa6d6248c7ea6b2b2422364a29e4e8b26a8688d13f919d64a12cbf0d23a87531bfc9184d226d26f95a6dee97)
(k 9 14 0xab26d0b29c49d3e5395648d054dbdc2fd2b4bb3c5593e49d373ec7bc8d36b115233ca925c44a9d0229289c543f92f0b0fa8588b1ad2199a9c4f826481978811d66e99a0d2e112970fa44a2d4ecf6089f26c0fe89539561f48924a7f4dc9c5387f99c7f4d88a99e7d4fc6c318ab18ea62ae5620d2d13352d1f25216a685597e5a25a832668f92d4c5385f968a5a3e4b2b32a5d63192426091329c811362fcfe91226c18a89b13e4cd367f08f9589b9f89b466662ac9b44a5d62162fb4ac3e9128b0b14ad2e112cd45ccc5988b09a97448b153c6d9e1ec54962ab2fc60a9c559f429d163f48d55a24998a797a56244b12265a2c47b15195a24c19ba6def0d0f74789f5f892bdd3629e83a7c4ba2a35a0eab0d648e427ba6cfa27c9712eb313a4b87d45a9c4e8492b29aa2cd69092748dee9b6089b0ff1313e20f2747845b0523247214d96623cb34b9ac4dd4b459370d7234dbdc26e7e5987b26dee164fe216654bafd3229cbf092a7cbf8d91942d2e83216ab07592839a64ca27266a2b1b3dc92c9cfa9b5892f25f594e499a3633c66cfe4e19e8b2cc93d4c4ceb717378b340d049988b2cd479383dd36632ce4608fa0c9e2e0c6972ac7d8cd3de469b9fc548d8f725d1a13f5fc6c33559a888da0c8d364bc9ba5e4deb244cbf1374bb36831b7ec3446cf79791b3de6e26d170fe7ea164dd4e6628233eb35316633cb3ac8632ce4749938b323645a5cab1fe91a6e7f1d0cf4586f18d2e1667f06b93a2e2619e7d8632cd3f46a5d7e11a93a6c48c9eab09da5a6e8b7bcd51301))
(br 66
(k 9 16 0xa733d6d06f25e1629d9eb312b7b92b53895a2d9ea912b53883c84c119e11a7ecad4e814584bc2c53b3d6642c2ce56a70ab95a0ef708145b3d534909f6087d10227c8b60cd52b8a825d66810b9a6c8425d661bd16c1858a92669f58c6440889ab98227d192a56226c60a2c9728c43a2651a9c5f9467f2c62a22d3313e5194e2cc8b4489f5fc6c4592b18244a2e672d0e227cfe2fd1a22c44835c8d2b53a8d521125fc6dfb576784dccc2a6972f26a4766e2249b13721998652249b979511133595d5c48552489632d7bc34518c1112cf459591bc8c9363fc8c838fa5fa5c814f8cf13e538514b932c117e1faa36799a89598a319ea726c4d99a7e83d916cf9aa7c2fe6a26c7f112678d6539368b07f438d65fa5c8c936a38e89b2fdfa26d1d66acc19e9f29cca1fab3448a327c44acd7e4d497d1cff48d370dabc044d49a4045193ef713ecf13f48d46b10b38584d679ee80a36da0754d84d53c2c3ab3c0f7474b91951ac489bde9a1670b1594d4815983ad64814bc0493a5689bdc14e8b93a367d88d9029f28e26cf7e828f2b11b2f1ef23a28f712395b3c8913e48d4649c2fc8d1b019adb45899e48d27838f742e261370b8cd341fd664bcbf27c648d6a3a6a97809ee22497216b35389714945c9d1b3ed9efd2027b99e24347aa9332574748ea2a68b133e7233cf722451c066b0dab821c9f99a9c29cbe4589597ecaf703da56a32f8b329d16cf0a726dee891272fac65ad1)
(k 8 12 0x9733c4d99b0d1ee5899e538b13dd37251ee6794e4b93651ab44b8a925e4260acc548f7276421c6321224dbdc8a982a715260b3e1a0cf45546c144a2c33d467b889256a72c4cf4b84ba9c4d92b4bbdc5192ecf03f9b47b4d87f33d2eb19284d92ef712e448be49cfea715224f47538894bb3d16d113e598256974dac4cf548454cf4f966c113eb18c9212cc8599ea922a33d5291568a312260a2c5fa662cc9fa59fc1f6970ff44a8d52b1242608a958b3c389154893ef786897227271163988d27d2b4bccc06d22552a30fb9fa569799ac50b0a94588d26a35ce47324a45aa494c9d461173724693c949aa46834bb3c33d3e33ca326e4e2472524ea5a2c2748933e6b2b4bbdda25b)))))
(br 102
(br 88
(k 9 16 0x48e4a7aa6c49af47a833e93234d8f53fa7c494f5818a4bd4feb31253fa164d8859233fc0dea830ee5497a494f51264dc34fe1943ba6c435127aaa546fb1ea448ee4cc4c5f7471479fa5e20c7925e71969dd362b43d449ab4b995c9d3e0939fcb44ce5b250fb4983ed2b44a8c1c4ba3aa6e5b0d2569f9261472f28f3f7d84f4ac518ff3f1129f91bd5521374928ef51272313f1fd36a19494a44ae934793a172d5987f13140a6c1d447682811475059e3f933479239f9953701132498cf4089fd1c40ccc92b3df62cc51d3333cea0cb470cb3340a6e46f51523fa162663f0da99cfc4b6668f1fc7da8282a5acf4da24598f62a695b3e16b95ea5c4b851c93a4e7e975984792eb93d44b9270b0fa9b5e9313d4a48ad989337ac8c9b4f89323c4392e49897479c41c52e51bd552ab14626698bd41fe7e77868204fe9b8190309747903103999c5370d02791f330c1329fd364fcc151bd55229e9b901939fc819013d49bc0cfe9b25a2e501436ae1fdea9707f939521ea814da8d66c9)
(br 128
(k 7 11 0x234fd4b8fd26d7ebd1033f94611b1b49d0d1973f4b89b2369fa5ca327e9bc0d7eb317a26d662f4a493f3f94627e06b3469f62347ea165250346acd7ec1016e068d0937eafd3e3ecfd519212cccb1fa1ad2324d1abd55ae4254499fab91024aa06bf51895282f5559212425f88b9fa4c3f9460fe8d24e3fa567ef511a4d8859414964e7f4ac0d66c9)
(br 92
(k 8 13 0x45a7c828b35e89f65a5ca31213247c89f984beab4583f656c14852e32498c9cfd2a54627cbf818731822cc9f98a5c4aeae818b327e4e5b0e606f38aad1627d2e24b233ed533317e64854656a4be481938812ac7d99552a38aa4c325662f44d4f9485169355890a5644cbd2e5fc2c20e95a34b605b95a3495bf60a1439592b7ea16935f9960de2357a510937c893549c4505f211654be5263e447aa59648d415e98556f72569985b4f96624e7ea7e0a7d849a06234e69f5f8850ee2b7314347ecdc9385b46cad3e4cd214ac1c666fb54a4c2366a9192b10226636cd51d3f512fb54af52ecf)
(k 9 15 0xcf7a8c248ccf98af41fcf58283fbd60642cfd263274b8bf454cf51acc5f8cb4b86599e9706d49afce2ad07ab3d6624e7f28c7bb2cfb12b67a1642c7f7b91345546bf56a043e5ee3c837bdd564a438bdd0b4b87f1033f838be52e930f91fb0d7baac1fa939484dc3446936f567a8d7e3d45f89b91b3c2fe1af75ea641fc67a8d6624c4d9ea137a0b3cf513367cc512bd2424967e486528ab2c42ce233e621c413f28cc512bd999462b52933c33e4b0b90cb52e0ca7f27e9704fd12971128f9990b11e2928937ccd3612540a6c4b88b2667ea5e628967af5f63d4485268a9253d616b355aa4255264c53a4941ee3dce2a949c342632d9993185896cc5ee1b5211317b9c52695095988a91f27149bd55626290aa40e27f86c5440c7f4a90322c9712540a627f7ac2d662a44593f548939fd666125a8192d40e669d2624c50d498a8c9607150e61266f4593126292c852e2fc9724e3d492c0e9eb33fc2c26abf95a1a22c7f2a6624c65a81bdd5ac91171dc9309719ea396896a5cfb49aa428d7e82a5285acc1bd365988ac153e0ff0b13f3309acf4baf42a65a32451afe5225ab3859ee959888904d52e8912e7f8aacc20536224bf325261364b50344afd9ea312617a8967838c5413512cf968a31fc93040d24499c536cf7d89364aa61a1bca32aa9693e9726abf1f6649050fec92fd670b20a13e8920cbf51b3deac1))))
(br 96
(br 95
(k 9 14 0x25cf7039cadfa4ad1a21a8920455ce63b8e235a352e930b63588d49c0c8c8f76290b25a9b3152a12f191363de169590a2e10a9712a282f74f926c5099bd50246c3f92efb4aa6e1a12e4f8c71912b0b13e4152d4ab143d61662a4c629ea868f512a3692c4a90136da4929b81ac4275ea0b67ecac8a8f99a915406327ed2c4662a8091511b01a49eb1b1ea484fda5c2d2e4348cc544de324d93546c0453e5690c2e06b307d8c895266024adee2249111248a7c996282cc9f4491b152327ca1a2564fa249d235a2cf12a2548d688cf2475b06b44907334fb165a22b0d1334561a68c644b52a2548d86886a3b5712b2d68a2ac50d1ad93327e46666d17d9150891f4d14bbf4456af191573592a4dda28d9597c11b2b68846ca5158687bcadfa4ac89a56734558af94991727c8c868a6e46cf08da0d3e2669f488f94cb143f5324a93b017a85c92a44cac454cf3de1a80a344e840c35ee80a6c2693668859a349d24e2a274a6a6a8d8091b0fb2b67c649a92b20d2a1dc6b4892b46c9b9ad121dc9b93a832327d4c86b2924a9f32b4989ac05191fe9a9273746b1606a3)
(br 100
(k 7 12 0x2c45884dd754d80acc3dc5f1ee6f9595d9f8b38c8a322c4b88b9face0214e58a5cf70a94aa8e1a93099a2d5224c548daa72c61a49c13a58a6e43332570b14e58c352b2d10b599465884ad46f71520e24a8faff4dac61a09b4d67ea380c0c4a8f922d173f8f91371722e5e2549792ab30fd9794f1352aa78584d52aa310a48d2ab38084d87f599f41d5522cca74acb44d93f4b93f3f87f99c3562f5)
(br 75
(br 140
(k 8 14 0x2572d2cd0305f3290b0d2d6bd0834fa5e1072f5e92b28c24cbd318bd24d172f538a940cbd10d5191b17afb41a7d633317a1525989f24d725896c5e96653926ae08b8697b2f10e5890d3ed065ca7e66434fe25b2b13f490813b8ff4bd270d0937fc0d471504ec853e1fb4b0fda4c6d6611a9310e85688136969f818a4a6a6b2965b2b29accca682eaa689acbf44cc8431ac57b01137598a92f6be2e44d4b690aa4b309a2053531af65f0b11241890cbd2b1fa909631b3b859da34b3ec979a290a4e99a2c38972484d1538891f5472b4989f0b199c35ea55cfd14920eae29c9b20e6620444aa7597e97420d3209aa720c4f40c8440853cad130510259d123aac57a2e42e642a92c4808d13e88141a8e06cf)
(k 9 16 0x2a4b92c44d53e54a0c3451aa32cc818d1434f519f035489f4ccf740c2f4f54f99f679a9014345251a4d48d80880a361ad11ee8089ac0567070b39799ef5a59ac4050db0846bdda2405ea7b19e5e897c54cf869032f602404cf6884d53f33405eb1b1ee454cf146f79a92116c8a99e8ea8d5208934546cf054db57251bdd1b2b11a58867ac5ea33d3340480c847f99eb13dd7a4fc8a8f5436672f1ea1eab12457acfb38b11124e8ff58c0c1fd6267bd413367bd5624352b538f74cd2a524a6a6a24489a4df48d80af4922745ea9df29b1fa7c89f5c8fd2e4499fb0d5490d1120c733282fd53bd5015e85159e99aa47c9a32742c3d5526883a93af5344894057afd35885bd41fe63102fd53af52a3d49890b26e0226693d05eabd0654dc35624047e886a251a68a4c436829f93ef551bec42c1fcfd93a257a046a7d6595a4c38a1646c0d7211a9320626ea75eb3c4857af7688951363faf4256a793b3d0b7ac14589495989f8a795a8cb1548652569fc157a17aa727e999274ce92b12630b4a8a32cc2cc9b9788951c54af84dc8445d2dfe2245ea6e5ea725e5187dcbd12cf12f0777f99f5f4dac61a254b30eaa914e2a49f58ccc4496253b3c549621fd670b7a835a7ca7166519074e94f290a3268a34186322c9aa4f2b53b3da32d))
(k 9 16 0x9f0635e8754fac42a5ea27c4fcbd7a29c5ea7cd68b07a97aa726c1fa990bd27a75664d8bd53a2e5e26459a9ebd166b13f8b1162f52f43f54d97c045ec553f1b22a46e8e12fa3d2d33968a794b97c044f87f27d53337aa8c0d649c042d93645ccd3e08b99a7ca367c0c2e5524d89b46c7f40c8197a2f5a241c5eb44d62dab9256560d7014dbdd3e2025b1fd664c44499f0d12b4fb146299ed109f4484aa7e5627da29318a13f1531441b3e1a33c8d8d69f80c0d462cc7fa7c17a9f8d867aa48099e2f49399a7c7eacd172f0cf5489d24c7f59845c553f130ff628a5cd4a3cad9e2564fa247d3452618a80a7c8abfc448873e8be80906cf81a8e328d08b0b624d170309549af53e13a499fe8b1a27f5984ab1462b4427d1212af926e5f68a4c7b99e62a330351851b4444e7e345ef3107f27d7b1913f91a161a30b8dbd48599e33e33034187bae490a3252d0b7a89529f0b456563e4fe344bd3d636095959f21fb2b68a4cbd7ba9c22a8b2327a9fe4e1a30b81accdf0504a8cf58a6c0df0d7a9012a45365f190de67bf57a0f54a89998c80bf57a524a4bd5f26f93a9c629623b8d114d4ce3246c04955e89d2c497b15ea0bd8aa44fd08da497a13a7e8ca952c5eb3393a7ce612713093bd5f2a702ea7c4fa4c4f89fbd5366586ac4fe06f8598a678c54aa6c67a668988d5c9150938992735c057a9f11b7a89f33d7a21495933408cfa3bd44649599af4caa74591551c8ad344fe2a99895344a91a32727e49d3ec5918d11a32f12a2c61a6890d3458b3fa391914e46c345489546b15ff2d0fa4a8ff17c17e7e9f4484be669f92951d4d9397da2932461533f27254a7c4f89f9192f2c5026599bd546fb))))
(br 84
(br 123
(k 9 13 0x24cbd04865693242234d7035c8b94949b5e868a6c434d17e931858951c4d10ea7740d36c309b909124855abd048a625d3a867cdd2f37890c357a09637927211264a4de9156b2e5a9703bd04712543ba269224a7125e4c4f941cde950ee899684b4fd44cc496c945886d25e5e4bcde47c35960c258897908b244d130d5e8893e49f9f29313f498decb1f244af4908f921a89428be97596115434de914857a21af90617ca3c434bd458bd7c9bd27412423e50a4752650492a45215ec8d724749acfc9a93565cc43f5965ebe42c50a5ec8c8e92b869494dd7a23a6f6583bc35461dcbd32c97889af4cb37be5fb412624fd317e93145523518a3a473127e4fac4db2d62aac559071faab28d8a688ad09795916d12564588f55c35264ac8b20ea7be445836a0c710ea7ca55570d13f12351cad073a916c526242d2b22e42ad116d1968c525645c360607722e434d1f32d06f1fd26242f9458989fd214bab498a0e1bc7ca3e261fc918ab1418b3f0753bcbd2b4884991f3f0939f91f313686f24e0e1bc4991648cbc7f0c22674162a3df24cc36cbd2b254ad4bc3596c9)
(k 9 13 0x24df65ea24f91ea5c9965ea5c3d5567da32344f54658664a741f6f56188b3ed72116933d593292627a9313d459b44658f91268b5c8b368cdd5603f9d45257a8b93cc4977d8d164c2c5188ccbd5628f3134428c7fa3bec28ec225aa368b267e28e510939fbec28f314fd46505294fd16ab4483792741093226cba0b25f2c521a3fc7517b1b1665ca2c538935c840cbca59658dc857a48596978c825f19344ea9703ad258626d7b1b232449194a45e91949cbd7246d3f236d162a2df6cf19e33c7f598868d192b3d462e43fe2ac32cc4956621d72cf16616c891a292acd9ea30b38589f21ca38a868a2aa36285192c931968f24648e2a9f11b8abfd62838c84d92ac32464aa42cb19661927291196199624d721feb9438890ad49a32b951c5490a330b04dc3424a8f4dc648cbd57ab11215ca4a28ccb16265cb61a2244ad12b115b251c4438791b48190ae4cb8cb3d2e25cb316693121569a29d12ac52969095a2b44952e83b453a3e44855ab385851c6451c362a254a36283298a535a3193d41c4d13ac342e93b25589fc68851c650d8a90d21a59b456221a546464962aa362bfd9303))
(br 81
(k 9 13 0x505724ac288f32362aac4ad8b050d14ad8abf0b982822486ac53ec55587717262cacd164898a032124689b449ba270d26a4c58a3153568cad7e1a2c52e50517221a7ca3c44a7d8aab21a5c848cad0d6284d8f72344c62a6b2b68afe92850972ad722e4ad3450d24e3451b2b6483265735086b26560abb249d9acada28d5fa4c2548912748ab5860851852a4dd2186a657e262ad15a46c359212e30a3495c9c4b91364b0c4dac40614690a4ecae6a235234ad36bf6885f8912c53f2b0915f8610e73112245c55930d0e616e4e2364651d350d23dc8d7e4ad312267b22695c8d92d162cb49598619ed104dc8c6d5893f4dda21a2b195c158a257053157218b0d091b15ff2b6491518a9ac8c20491346472524292cdc4dd3f489a21014dcaed146892a75022472527e91c05329b1254c886b25513451a345363244fa449ba4aa4b458b2b5fc0c6884cc34f92563e626d15f88ca4ed16289f9124ad2e9f2423ee7e8b1194ad2ed117ef95c81448d449264adee12b2b4842370d42b3c3693542927014cafc09721657057bae4938f942a0208dcc5fe49afd221f689244488f923b3f49cf29309f1ec935fa15a2c5a48c3025666435ee5f0cf3de1af94cafcc90a76185f5f99e0952153595afdeed121a1565fc3662648cf21abf4885f88955d1c4fc852fa4cc968b165a33c404cf68b0c6792933c8da2f014c93122f0133da2bf1222acbf68b145398a80901315a22649fa4e56e5f0159b25eafd)
(k 8 13 0x12d34468b14c9192cb0489bdf281848c0d8a659214b868cb50309892e7f90b2d92ad20640d96648c968ac46489ab2c62b252a1bcc9315f22147ca5ac54faac2ad3e688324da42cbe952624d55af913685b45262acb149442c9b58cac9aa569f095c84e2254ad98be424e164db465a1c44a8e2679270b0713692a9b4048592d48d36d107f1153e64b0b49ab606bf04d91aab48897588510a2ab17e9911a1ad7e916289b2344fc27f73a0bf48d44aac3588d5592349536bf8084d84acac4dc965a9724a4ad0b4992d4dafda2bd))))))))
(br 95
(br 104
(br 93
(br 78
(k 9 15 0x77a392f2326a90c1c17e5e838970bf2f7fc6441cf74fcbe20f234c5f31308d3088f314b33c8ff244e32526a8389f21d4d8c94e20e731f47ba6e388678bf133ea44909358389b1c4b30f2c59287910e8392e63d6462c9632ff4991918a8790ea7126326161e4c9628c54951a913bcec3ba2e50cc509f62c4dee2ac81214278c59fa4e0e2248111940a154e224810ee9f984999076296441d0aa74385b45ca393f9b9137ba2f6d08124e6e24c49c4dee8b93ca74d84fcdcf718b0745c7b90727c7cb1ce2931314ee261ef0b929dd232d0639eef9a189362862acc3fd1a40a5caf98af74d943555374388b8c59ba6c3164691808c507149a44878389dc1c9dab2a6cdca2a5aa68978ba6c870879d9519bbfe33030791f4cf4d845c63839cc970f72f92e24af767a6d020cf18e6a7e9f53e2769fbdc7bb3c17d1938c1c974984d64a7d9373ee3a8925c9b922cf19eff0638cc1d0ecb10711b173991731cde3148d3b8499dc126cbaa9f4629367922e83889c5d374da349e0e64290e5105f3b8934285943cb43589b388b28db6862a14314c221ec528a1c8d5387109b399748399e26df27913741d264389f24c8799cb439929277353588bd7d077c87767a3522f5)
(br 70
(k 9 15 0x3ec7dd9ca789f3990e7fc055114e1fe514f89b28a8759b1444df218a91929dc3249a628871ce1e182ab0f28714e913b84c5439fd945aa2483b14b309528ce6438a1a7f5b898b3a7c3c7ba1648ca7c3df62ac43a9e0ef934cb426cc626d66244730e6ff4f8279fe970974dc9e63a8c32880a5dfeb30551feb53186b63a9cd2062b05229f086a5d22a73bcec0d3234be021c45d19572554653169241cb31ec63bfc399844d8d2b52624b61a62a464a41d0b18b130fba3c6c58e0e7bc8c979ee83cb5f23dc4063307194638b53e9727b0974f966639014950d5abfc4d87d5187133cc14fa4676930d648cff3883fe8b51598b90fe35a44875589bc64404d69151833a8c4bad4379ee8b93c998c1215461ee4bc8d6b6d2662256aff10d6092e914dc0c3d88728ca73088548453aa30f12e67a4687bf40ee55a8a0220e4bd0c8b9ad0d3ee52915c848a5c3d8951ac9b4ba8c41c83ca52220e6b434c2a709787a2e4060eb36493548c44e2e9ba8c43a9c7c936518f6791365194e8514e3da458af5)
(br 62
(k 8 14 0x28e4bc8c90c1d0d1fe838690deff0e65f19062cfe631314791933869473de26267478c8c5324b54660e5f0f731519518953150e3153e588b9226b51721a56a4d1367ea24c514741df62d4c18c97d2612e6092b1912ac515151e363f6264bc60cde325f3bd2413f35316468e93526c82c2c30a52588a362a0b5d899470a32d66e83a3a7b1475abfe3251c77245130a38cae61b3b1214747f3160e4cd07159534c1b6cdc9da6eff8cc0c24cab27cc94883d89b984be9319e9b588c911b85d74fd4abd443926409364a41566a26e8ba47514cdfab94f8fd27c41cf72fa4c67a6d62cb)
(k 9 16 0x13648847a867d9c41ce86558732453e614a88599439a549b58839a1442c854992eb11262869727ca743ad42150e1a42c68e7321df6951f629d0a12e7cd0cb33ed6a9b26844ac47ca9c4890f609c44887c88787d0c8f20efb4a84fc1cfb5acd411e7b33d6229d0e0beab262a748c2c988b57c87d8f2b1449176083cac59e9b2e89f26c309369509b9ed3e911361a52a4d62cb44b883a674342d262168f26cba27c9b0ba4d90732a4d6a30426cbab109314e4bb2ea232c2fa4e02b54090b1748593655206b91f6c11032aa0e7db1485ad51220e24df68911e7dc04c528628d8a7db052a25cc713685d9c25e52195052d513432522d6a30716a2d51f0112f41e9227d96fb07b5193b4b53ec548c744d851e329322e9b5a8518b63ca6c4dac4318feb5408b50a796b046096a7f2063065a24d035aa6c818ac9565ac54485d0baa707b65926b50794b4c92ea6c498f621d4e25a7a9953ec548817e1e99a7cb52e421d4e29c872456a589fc608cb1cc4b9265f58829d03512c573191f6678935a894a1c815ca6c5183ba1d4e43c29d37a7ccc8913b32a5a914fb150b0d06525e4bc69a4ad5262c491a2e3ee6a9ba66b56581a4aac50be87b047da1ab5968f50f72d0f745c9f969741dd260ee8753917558f52250126260b153e651124f88765926b5489470c59b97cf924c62a627da1e7ccb4308fb44962cb08f8b95926347267232673587bd52a28c98a1c9308743df67b85180a7c5189f21df61229f67ad44b9263dae44b966c909f9887b29c7aa7e4659b144f92e49817e469524cf67fac50afd))))
(br 99
(br 129
(k 8 13 0x2745893b2914af7156294cb1ae52295ee12eb115626e7d64a949da89fc494d612325a3c83d54b350ca1a562ad2b4ee0e4ad3b9ba4e5206b9295195a949da56a37ba348392e32d4a15665a94874e93747499a6e9590e9d80c6480a5621c47a86a510eb3929438b8a3266a1a9449cadee21c2750ea511b52a4c5554343aac4988f1f53a44a8c4e89d4696a44ace6f0b0859bc9bc8ca78c195a6e93518838e63e87d1ccda93588389b4892168f1fc49437cadee4ee16495174bcd6a313b4692d97a6e4349dc6448c95fe935288d2563e5239b85f839f4a19cca1a2e978449bc7724c7f9b89322e8d40533a7a9556c5)
(br 75
(k 8 12 0x1ea6b3ec8d9f67f0f64b4d249c64399ea10e39cad1b49bf421b3b3d87dcb56211a6b11a7b2c49d7a84ec644ee5a8686b4eda4a30733fe4a56c6b9da3526254910e2a50499c54a43a75973309d6489332cfb5a8ada369da56934687b4eccb3ec2953a969c449a3686234308e2a511ab514a16a30ced1aa711230865a94e29d9aca47d8276327ea666b2327ecad1b4987e9ad1b7a8498fb438fb40ad41b49d8ca959701)
(br 156
(k 9 15 0xfb1ee28d8a730fe7b8a385844a8d8aa514a296167b891538891e491628529b5624a4918872961ec53dc2c9023690e226a348c2e5a0c2c51063994a4eac42953ab31ee0f691296161ed8aa308d488e6a79d9dc859fa8c8589b4631fcc528e9f9cc62a442aa6d8586d8c98aa525919277130b17e98a1961687244589567311b3fa320d69dcbd1b6282c9b48ca766124616a53b852c64fd09d306322632d4889da5b2b4dd1352c2c12d2c9b54a4b5222aa96cad1339b154612955a17130c15196b3b089a746d2c8f91ff2524a91885c96be8ccecc2a524a44d2591a5a3e5259ba44959fe4952b7b89dbde267346a4c236614693a0611b54a4e9fc4894e2373f4ea365280855946951564fc49cdd46911374681c9b43e8c9554da61aea5aa50fb235564bd374fd464bd474fd669d858792aa96a949694a912268d89bcfe521e48d985f28d62bd4858735396a254499b4498fd4a9cc27df67d5888742c7f0ab2f90e8c9dc9f9fefb4e84ec644884b21c773ecda1dc2254e634ec2d4acb)
(k 9 16 0x1465386962a5424cf2368933eac4858aba390224c91b2cfa9d08d4d65209b964da3fa4c4d53acb7b94309d6592b49bdc92a2695d1c4e9ee2759737858478fe3b8d32d3d47f83e92448cda691666e9362a9453893469373fa0251d431563d92665cde162946914af526e9362a445294e29e9a3fc8ca1d131255584ec947e8ff46d46564643e4b34ec951385d94a2a4a4648ccd452967254e90b286244a585c9519a689ba351986ced262c49d8a585a4c5288353d3ab37a8a70fa254dab11237ea329d090d36165350d8ca9596274b11ee496164958aa50c518ab35288d1ed4e3dc48c2c46922c5519a47c84ac98a86a7aaea323416ca1559aca43e889a4a71125358f68d2267f52bdc2bea592c2e769311b8084f94b1b62836c9616f513a3f4494db0b5884e92536c2d4acbae9843154a4750d5384ed2a44a9c4788f255f6b104b5895652b165a0c587aadea4ad474fc62cec4a450e77354665a29e1a2c5fa20f2d62da441d13287254669a4661a7e98424b3b2260fc4d13c4b95d1c1932b929ad4a24ac555a35261124aa9c3f52a2330749ac41032d9aa32a5658658c29522451e5a544fe7eac4466661967da94959ac044b6b614b0d1435292b2d14a8d9d84aac4a565bdc1338cc1d13499ea2330d21e83c767626b4353d3f14f3b21f4796b170226a2ad1b0714a4aa9c24cfd1359d996a74a844d1a690ff2d12544e764d55195a4c49b2d4af7095a46fd4ac049294796a463f865cad317eac45886d528a529ca3146528a39b4a587cb4d22952314653cecee44c4685296d472b27695bfcb48ab46c1d267ab16ba73))))
(br 96
(br 129
(k 7 12 0x127293dc3584367693949071470d6790d7b8979ac4dd264b9570d80a344b5ea436524de02485012530d7ba6c26f4d8082770749a9441a74a367c649f9198b823536559661f5469d12243a4e6e7bc2c20e6d4987b89b1bc939ba35462448d11a9b19e4687aa1a8cc6d373ba4c3ba6e4b5558b9ee835284dd069d07383a248c9375186799a3556c5)
(k 9 14 0x2950b3f29652c617a8a726d0b1714a558b31065995677a3851d01559dc4dace6e53885296f58b8628a514b57679dc256c52033b7fa9c4354e8089d405eb1739c6c539662949d2d8a519e6288599e62a94b739968a51fa4c616a714acf3144d4c542d4a205664e5569d7a89f06b4ea16a50869fd4e7b09f4eacd0b0f04891b014a43d6370b9b84bd8b5728e314ef3f2524b58a3d51b85cdcc24a47ac2c538c53d62e4b11785a52a3c4c2168153cec1f6323e65a14b2d7a90128ec5172a79d9869633d0b14ac52028c84de5aa5629dc4668e3145f9ba4c3149bc2e5af59c889a7f4708153a031739a8c21a814d90d3d896a0493958a53d4933184da144093ef50d6959f6934e8a52573526c4354352a9c7ca764ad079aa4e5259c7acfc96cac8da5626eb3c3496cad375f13a277674de1a0b75759cf94ee573509d7a89326df6fd09b408811f438ced262949d3bc659e21b5f1264e93b86cd44ec642971746d237a89d49bf42cc9b428fb46d264347fa9b1920e5992b86cd6768d80a5c4b886a054e08d39a6c4861a975289712b46d754626a6283ecd48d8987f3148d86cecee12b9a84699f359da16a514e09a8d529ec257554159e155959ad0d3151a9b4289da34a587f2349b86a17291134da160fb35435059dc843f69626a710fa1679ac04d68d9d835c0423626734dc8c3e85acd53a5b50b0b5278617c8bf354688d1572da6f35869052d4aaa0a5f292f97ecad26f7))
(br 90
(br 129
(k 8 11 0x20ecf24a86bdc8691b499551457ba949735c042945291a43a741ad1a93948a512ecb242958348da25cd68d92a4def4309792892da562435251633745e524dcaac5e0208da2a9323404998da1b46bb386baa84bd64a53fe87252b294a9b0d7ba6c8394a20e6b26d2e24652c5d074e90745c24e0f1d8093b2b6970871029d0d6939dc1d9f1909d1fe4a4067e2b29d09149966879b9018b8419265189d8de8f29a2873b969ad4a23449a244b4d6a54dc95ef0b)
(br 75
(k 8 16 0x12910d9bb3c9d936f710d8ba5627e4b21efb5894317c0fd4d6aa8d50e564ae1a9b7b92b3ed9e21b674ac9fa56475f651d5186ac450c8d92a56256a32361af712b8cb3e7669236359f60fd80c6c31cacfb2f90133d0e2334d0fb9aa868ccb429d1a2ccff0d9d8632cc3f5627b7f92b43446a1af71fa86c0536850f69582573b8ca0d9e0d701488cf2cdfe10d8ba56a71f6b11f6cf0814d62e7fc04e62249d12512cfb44ac426afb4491b0121a0d231a248d928851f434a3656f74daf4135123dcd24082377386a8617df73f2ccfe07344934449b4494d68d9297d93b17e56694683ecdab11062f8fa810634ae6659c26cad9e698c8851ee7d2448d93f7da568902f9fef7959a5fa931fa4d849ca4919f701126f71021cc719a9facf9f9014cc1eca54dbdccf95840ccc26e66a710d52903010964dbde2ecb)
(k 9 14 0x19c08f67a75963e5251b4496167e96d26f717a6581a64af7499fc9d853af45399ecb8790b33c9319e499f4b919e498a713ba89fa85cdd1269518a28fea514a7b14a33d3acb135958fd04ebe68a34a3646436521fccf0d28d2e64a937b93c4d853b2e1e1224daf44de369327ecb3f90b33c9ba4c89a6e67936bd51ce4a38cb4fe0e2f62e44c4057b175189322e67af636276a709f6789d19e8953af4678cf4e848b3d4ecb879cc67a0e9f8a526e2e45c9ba2e7f2ae33d3e1fa86c05366705ecac8c9fa73b390119f2baa923534cf4ee1aa78d833eab2d4343ec7e9ed9e9f0f6469134359ea7879014dc898a5448bd3f50d80c5c4647ecaece40467caeaa4a4252694dc8ccf86a9d460d63da9c2c9014acd64ad01aa86b86a9491a26809294fe1a9b0894188d5388d3f52629536b905565a86a0c468fe935287b4fb3c9d923809214d5290ff0d89882a6a96d6c4d5126995a8dee85)))
(br 81
(br 123
(k 9 14 0x9d29462a5418b3b42d4a7712b42d4a5ca4c9b8c5968959f435a6cc591af4a6a1a2b67b42c29452b16b6204a54a96e5a24689cec469fb2b2270b4981eccf62cb4359133e98b235e89a9fb2b42c899352570b21695b154b2d0952766a256694683ea541a656a5858529dc4ad1a6962cec3598a18b2b3eaf6ba61091af536495679d85ec8c4d67626e5a23d7a0b72d246bd62c96b61f496b145ae5a9b11a435319a87b2ba9898c9f62cee264d4fd31418e6a7ea4c4a94a6920a4d4fd31646bd959cc202bdad95108d30886a94aa489375ecd67626e9fa2f2d2468baf53621b3b26ebd034a36764ee5a48c5b4dd7b351359687d5444dd23355ea6c235924988d0d6910be795ebf6569722e3f4c51ac316b618c7baaa6e4622e9b07f26f353161f3b8685ecd4651e49d92d4d93715b9fcb6173108d3d92d4dc341448d3266213f859bcc9968ad9927b91b162648c256aa5266e7d294288b2268c9348694dc52d550da8a3496a0a2346991955a888b8af2326eaa90d96b3e6a9b15d8289f889ada6c17eaaa596c2c3787b1be8e9a85f49992595555755191bf4aa8cf0e66f9687b64959136399449a9a4c991b16568519209d37c8d368581bd7a0df3746993454b58a23448eaa9b3160214d48d2b4ecd68d0274bd35c8ece256b69b49daaa6c2e4a5276aa4dc5299f4f47c2c44922246950de915e899a9e9bc2d3b09b9bc8d1a11246cac9152b164a26c9babe62cee1b03)
(k 8 15 0x1174dc33c67af68e1230109f24d22c50c57a9866f5d0cfa392b8b84dd9c62aba7a97c648bd348c91a58a3f8694dd466e8504dcbc4dcde029709119285226026290b9b99e12b5392f2f0915e897485eb371660b39abd4234d2bd8089130d8b17a891726ec533df34b2ce2cea725e5e4ac49992918dc4b90a95959324319eb23b3a6c4ad7a7a89348d0a4b97e6e26e64d342f602235929703597c34a6d7a26c5f25deb238bccc0f642a243ed124e53a30cc245d3742cb44eaf49ba4c9b8858bbd61622f4f1cc5ea6c44d9c3ed0a8b886966859b8934b97e020ee610ee85226ac89126c5f8ea4642cdca4a5a4b4bd9c89f1ec6f3250b17629130915e834a6d0b371064da5d9f3f19e8586962898a9d0b2322766286b3c3992a48d0a48d22c55e88b9ec91a74235664d6630b19291b1491b3deb0f))
(k 8 13 0xfab126a2aacf8589db3d8aa5089a961642c529640e2a592b1676770e612b67cd435a3419f5595c2d4a850fa49492d0c1233b92b144b5554ac9192c2d4b0310b988d64ed171129f6293b14f1342a0611253b1427e4a6b5eb0c3e6260a520691469ae4a14b252262442066b46a964b430494d68d1fc489fe7152cd6764942964a8d0308b28d0b64b9c54b353f65626e8187f8987f40e4aa585a4c89a5618a4f14327c9445c964d59f2b5280cf95a946e7ea350a5a444d25b2a62a54992333c958a198a5192da4516468d0953165692cb57a14b2524291aaa4ae5a4b155316028d81a6c7f99224b4314d98c2c4ad25b4a624b87383cd5021fa7d2624c59e9b58849492b3ebe9b0ce24a95a0d073192d38cd4358ee4aeb611f2581c2d4acb))))))
(br 128
(br 99
(br 102
(k 5 8 0x14b0313acb2f4254b54999627d7afd1f627ecb40eab0b22a36a4223d5a4ea1624dfac9)
(br 47
(k 8 15 0x6d4a8ff4bac4568b22ed1b868b1295f6891193f5823f55d25cf22ccda992166990b22a9cc6c9fa6ebb62a4413ebb18aab99a562ec69cadee55d330d6629675b13535d3e2e274226174d16a529194d50b4e852a6a913255a6b2cc146a527d22c50bb2acfe6989162c366f030735887f032ce5fa166869855a7b4c8559fd0b34c216ad3db152218aa32cc1fe6262aad3aaf2327e93f4f8999acfb4e82053a5698426a9d12efd9fbed1213afb2462470d3ee7e7f42c5a87b56b4d2206d8e9334fd3b55038d053a0fe6d56cc44fcff0d10d9fbed32cb062a44da2942cd62957e84b9e43fa16598d6c90c59ba829156855d1d0b157352c44d58aa0a4459a053af50834e89d4a82d4613dabd321fa3f9a6611fefb4482bc9f81b4c41b148598b132163ec7da167b62cfd22bd)
(br 146
(k 8 14 0xf540d0b13781c6481b144fc8ccbd96275ea29b2f4de076310d132c5819ea48d1965d3c2571965bfc81a464de1626f032f58a126710711b46b49b149bb4c1c4d3316464d45eb14d39b92ec643491cd481b4c48c35a96061b57ac5a78bd32dfe9125697a7e21642d2269cde064bd9642c3dc64d37aa1c91ab64365648c95c1c55cbe064bd077a856a24979a6b1658314a25aa443f9a63ee323ed6a895e9cc388a50e2930f2389ed8a41da61e49d2628689546479629b56221a7f16671196274e241cfe85d5491a0ed311e51d67194c8ad27592af)
(br 168
(k 8 12 0x11e499b44d5ea32bf44388723dea0c28f57ab457a74868da4e97a16647a1b0324c47a1acb52886a4c59a1b0321a7db2d0e4ad230cb390da4ec0c1fcda1c53b150ca1c53a5e8b356a1a6157a645e93a32c2ac0c32d3a32c4ec0e3a32dfa24d0386d3c4ea1aff5285296a9311e26717aaa627db2c8b90d30c0d0e3f465ad42ae063ed96ad1315592b3ed4e3ed6abd39a24368353d53a1ad5a7d9032f432cc48f0af1774f91881c6cbb9bc34fb3f8873ee1648d072068904ca5d5a792669ba3a2265632e468f6985140caf294438f53d8819eabb52ab44986b3ecbb9aa747aa06499033c879349b407b41cfc8f28af58a91)
(br 36
(k 8 14 0x4de9ab33ed552624dd3f8e9374669a47537aac2c4c53a4bd37174aad1c9786b2ce6e2ce56933250e03d966919dd33395783ed629512b49a24e6fd1969c90d3f4a3a46ad9888ea735710f4f1317ed1e5623a1267986a447e96a879bb4c23ab1498af11d4c4a3d2582734a9321ec934351527ea4c7522c50973c9021fa56b2c7ea1a932f5120dab12044c59240a744e5fa99578991f659ab4aa9f69d095a4d12256934c92b4ebf4a39264ec2c20737588fb4cb4d0e3ec3cb4c9c8831dc7b30692c548df45e90e7a897a6f498e85dcbd37a69194a49ba448ea9a8785829d12246b14a9cc2549d7a9968712a4eabdfa454bd137589234dd5a5ed344bbf44b8c14a9123fc43cdd230d69847562930935788caaac139a54a4a644c5492891d608bd3da458b67)
(k 9 16 0x25cff26e1fc81a7c0c4ebd47f8891c5193f69ecb0a5389021b45295acb0fb4c54e4b956bd449cc3992b53c4c94a5693b378189d7a95753d2f65a1c4e9021943f9b46998532af1963b8ab2ecfe7da160f6af1354ebd49bc0c1ce468a8f6bd628c12246b19640e6e8f69a443d919409030ba9cbd54a0f6c534d22062c0d463d5763f596a519617a831ed8a69a469e2549d09d65a94629a6917f84cd7afb1a62257b2b0fd448d348b2ce61231b42c859a7031193f4c534e36f5256999fa859a6cb4387e9a6cb043a543da458b1b5789512e4ea045193a5dbfc0d297196993d86d275025a519206a3274b544a942c52e3052a3ecd34092340c52b2c5aaf5127312a1846718c770c27b4cabc359961dd76959f61ea819ac4e9374e69b1b4acfb25ebb8c85dcbc4bd771b4adfa13ac12658a254996990332e16871f64dc9ba1e162947317a43a0c2be7e949ec43a067aaed8a2c4611ac8910da096b2969a443b67))))))
(br 129
(br 123
(k 9 15 0x64a8c4793b86abc909212aeaa869554349dc84aac8c9ba462745a93a9325d0d5567725358c90a3258af558a3485768f1564857624737325466b24295c36a28d1225e90208966c8c1236f91d451e204954751713a5ac8c475174082d6669dc754a20646b9066c8d3b35b06aa13b8e88992d3d2b4de1a9b15f5bd4b15b3748992234af0cf92ad42ec2251a9badc8d411224dcdd1e0ee408e64d91761a7461ad4176af28d1a1dc518d68d1fd3ac90da4e91aae92e18c39a428d11a9b35b06aa4cc33cc18ea4b4f182a0cac4ad833786cd49a892a3c24d9e19f0d92d3c4b92625c939288124e43679d84a535569366b296a0c3433cb6a78e6113694da3e561832916a5352629a919ac940d6913066b219b8bb12212335569ac2e51e2e6aa9b91b4c8a848d642753243522a513a48cd64a14a60857946c9306b7358b92b2d33b13a41ccf29522214830d69160d2c2946f4a90b558e8bb192a309aa8d92274852548d609cc4696211b3564abc58885235829b2920d6bd9286b2b66a56535545498ea4646c5)
(br 131
(k 9 16 0xbb01ce76935a893579771914595b4c2557611a995799a11b334fd8226c449366d112815a8952644da749da6a27592448fc4e8cd44b0c2355e5a8b510e4daed3a66a04b35513a4685693a8727c46a6d022342ac9baa9b58249545554b6a6c4dd23a085290eaa9b456a04bd9dc646791b355a8528894f9568d1334eeaa9b6684697a990da5eac425291498932f52ead699ac1fc961fd5624d3621c9b26a2e6329517226cba5691a815d8732ec929ac4ec73a59724ed255b44cd4b35d551b351379286d15a812f677190b9369355e88d1b4bd92a6d6a26c1ac5b569675acac30d5a5acdda634c4cd1a9b1366984da06a2b966a3c9183f92146aec4688d64b36a21acbb1769b1fc9d976cf10e9d9366095e4ed768d9a92316a5dcdc4d8b62d4d63f843d9d7614ab567cee32b304692b499b59226d222148d1fcc9245760db2b4d5376988ea1417d3b9aa3582c5)
(k 9 16 0x334234c5608a5669dc2cd5585a6a8716a59d1e4d61a970d64d89b6685263635b14cd15e484915da162bc48aed8b673b90b2a29ad050e43424b0b5993586dccab8932be6b4693685cac57d7685d9d2f2f05d9474d8c85ad1451d36166988d16a90cd50b33466b4eaa48c2d52f5f28248cbd92a9b191595154d4496b0b02b69a89305262b4569b4bd4bb4c5a9a61229f2f52e2b54d3354a0774ecd583790614689b5053a2169aa356a4d582121468c92e5375f42d9a69d54d648c4b89b91a449a8811366d122bd92ad45694d44856aec2ba6e46d305e8bd69c9512cd4788d112cd16b3524a2b4bd9a821d1abba6c6424acd4496b0b598c924a9a94a910ad48b4cae8518ee9d14648a366ac16286b2acb51929b0a6a44469857751122276932de4d8a3319ad822c6915dcd464877295220ee91d24246bb2914648cd582c50935895a122932c49b1626b2ed2e1220d6914bab4a089348ac49f26e4627c9b13f3511a5aa4d82d386cdc2bd3223cbb4885d857cd6b68f3162a099206b68f11a5a93b554b85da656610e9d0af62a35821a71525c4e8814b93360d548cacc515921769126caf9188323582c5248b530460a744d86d206b61729b2b5a66b16a55582b311a9f94fa29226991955426e6a8d60b14be2cc4d89d23592c518ad3122122a540889294a7936224a535a349daa848a051e454a56293759aeea234ccb56c65ccc4763225da66b14a598a3609a6294c94bc2c08135d3d462051e14a630a53b9024b4b852a42489dc489bd5e26f0b2831934d0ebbb39514fc91d04a0d3c11e5995f34e9b2344d241ac3692a7f2048f91a7e30c529126b21656d368199d5457c44a6c7f42cd3a6cdd9b17)))
(br 94
(br 105
(k 9 13 0x1ac9b0fb3bc6c28cce25d1f2b0893193e4c44da248f0a323cce2263767a386b0b3d36631b22a4488c9b52667cecee0c66b266fb4bbfc23d2233d6a33d4611ecf958891126d4f848ac49b1321ecc266a8c44a7cce244b10cf24d229f05148932a33b88918cfd27c48d323f5621fb2b5c9353f5126b0f64d885244993586b26d128f10246885588cd3f5122568d936fd48c352f3708912f1d4866e25c4492f2506b46c866626c1dcd662d6c14c39d6cf612e51d6cd7679184bcec628d64492510b0d67dac4486b31646fd0d6264818a92e2e49126c69679128f95bdc26e6219b33478479ec4b9ac45692a0862abe6b33b38adabd3716248d5f3331842dac244b59299a8f95c1c5a8fe314b946846a5cb5448c50c54d9fc6b0fe315370712226ca3359622c499334ff31262a6a1a89b584ba04358fe8392e8aa642d61a892681fc6b4896226c9f44d344487f8689b628a32ae9b35c8dfb17)
(k 9 14 0x15112e4dcfb9f97c1fcda0fe6d9c92342a6c236cfa3b0c48c7d84bcbe62654653245caea9b374650ab9055c8e2e9b89797833c939fa37370c51ae471725e820be1accfb39651a910d6478ca2651a628fd3144d4fd10ac54c994918979a8591ad228d9b842b1433d23428c58aa6cb908d5592a4553762a46822568d1361868d244899a8897e9ac4da3c45522c54ebdc20c33cf6a33dc9721a2ca2e7f0fe2147f519157ba6d323dc599fc858fe468813fd3531a5c7b89f98d2e05135a5d1a06397a7e977da6c26ca745e361fa7fcac25a1a3f5357dcfd174b9cd121367327e8b9fc359363fbdc26c49a5e5e3fa2522b50a312b45cd649a6c3dd27414287b890cfd2e51a6d0233c6799c4d956f7136974684fbf4235471fb3733a6c26f0d4dbdc3696aaf93f27f574cc46ad5364ccb5858b307397ad5fa9710d4b88d599fd12cd0fd0591dd1a22f234dcc48f4e8ad20e5949883cfc8691e2cc5cfe1a47b14b34a3d3f0de3d89b1ea7b91944418f61dc9b3d6468d04f0939fc54614e92345deb416287ea32a3232931fa7b22a4e9268f0ca30c7b4683f9fa7b26e463f5170b29da0cc41fc8da589b91c341dd0b318771bd1a18526b34c96942c4c646fd0d31912242b156206336a2f0b032a4dfa1b49329d372325e1b47ba58911032349a343d51a435374146572af))
(br 89
(k 9 14 0x33a144d8852548d43b04295fa64b340c635a4d1209a852550d1ea4da747abf44d4d28d608f516a64d443d67f0b08d6489344bf59a9719a097469a48699285b36764344ca6c52bf443549528fd64b350a18266cbc4693f4c982246c966c5deaa3086a5e5e434cd41e7e4fc5696a7e89746cdc46c1c529dc9096a2692f45ca898b378692f4ddfa26c7fa1cc146a14236a226e5065e897eb369242c8710da0cbc6292eff21a1a4f64d44e95b19315ff3708d2b632192c59f8792351911a7f2d66b079d89909ac867e91c1c4d696192cd9fc5deabb24652cc61dc718c9fa2af2b0919dc974b46d1a8582ae83ab63261498a5c1c46c5c3ca323fd1b2108d97bf5760c29320e42c7fd5430c650e952167ea32991478d8a6cbd2b4d6ae2770745c7fc6eaa07f51d5c5368e8bc6c8ba5e9faee462d421ac52499b170b59ac1e968d608cd0da991fa42cfd668c586a9414b479266d1e58a55c8745c30c1cfead0c28a99a3b8bb438bb4b89bab8bb7f8a5a4c7f2ee0e1fc9faeca59770d8ba3592af)
(br 79
(k 9 19 0x1dc4ed0a7a9267fa9c7e936468d6628c52349b86d5d170fd19e469370d42ad44d846b04897eb34868d64346b4d51a08d909acfb8c82e6321ad1a935a99a12661c6c4dd572af310c1abc35272b0939fbeccb7ea5c276324dc9d629fa0a54499efd3350a09d8c98b57135464fd9797755dfe970c19a8c12e632629fb374991b18a8cd5d3f1fa4fe6b370c1628d7177aa8c4b92111b3f83891a7e478a3629f71d0fb4d89162c344b8992466e8bbf4314e6378874c8991c5828d3343fd2e83a4c21ccda5a2e44d1b9b8a8a4448b167e77a483fd3b1904e91b677fa6e4748d11a9d83cd43fd379a89ba458b0d9d89d20e8ba6c45d3b19112515225ca66fd6589f96f89848bf4cd1229d90cdc99a430705d4891a4e8a2b14fd1fa25ca546ccece14a2766a91a88953059b177aaec4b97611ac139986668bb2aa4348d6088d4e8915dcd42762a24646244609ce56c59d8cd1472b1fa2458a7b26c628bb468b111ac13999a48c60a3537491766794624286aed1a26286b3d3648c679471d1823fd229bc358b3b428c1176679c44a9824ed135d848a1a90ced2b35a3452466d5e56435311765f262cd89bf45ae7e1ac4699b31090cee270daf846b04988c186b36ae9b49bdc4b8cf6697625ccd2ee923153524621c9bab8a32d4919dc350a3150d182cd09e23692214cdaba6d26485ea2764dc35210e62353690c8c428852d8c1668c1398854dcadee0fb8aa333b1eeab997231265dcdc19b3749997212964dd5732e4655caba4e66122532469524690b06770d7f91b4aca7aec29c9e2ed2e52d2b7b91b19a3990f2b26eae8516248b2e2ed3)
(br 74
(k 9 15 0x3de47351ee83ccc6097657a3a7e99b3f083ccd37318a32ecaf9f857cfd9a334f734c498fd5393b7ba8c466768dabc4e99a4dcf77eaeece59091b4d0b0c65da0e9b93b7bcd6ba1365dbdc9d3242bd828da68b942cd3216c966937137a38af91bddfb310f55d885899c6469d2e0eaf0d383bd64a26ebb3dc7f8912e5eed39d83dbf4d366a3c4fcf71ee934d83dd26b96693b13628c53946f79db041fc913b85f59d0abb9a88528264cec46b04244ee3050abb628f725c8d891264be224915d8289dd83492924dca0a52f749b35fa12f330ef2309b59e66f71769d85194e43a14278be4394e93b387b94f3b2ec24ca79d98643c6cef3769836a34c5156408fd328ab2ec9b3c853d351b2310ea6d04486762ec9b91bfc3f4c52ac9b998a5cc626f757c341dc42926a710d42a5c23526a36089742cfd6689329c9d04dd5e46a3030a8e76192a342b14308e64e893668cda4bf5ee2c4428c67ea9c4648d60a4c4096219b3b3185394723132539dc963783993666c8cc149bdd076988d34d1d33453bf41ef35ae99a10a66d04a0bddfb311a634e4a66a3c7b957505364d51a505fa69c344394a474fd505195891d1451923582c557cac628917e87325ca3608ad08736922b11fa85a56a769843502919257634cab1faa728c29da6256d351d5c3147b7b88729da610e775d89918a535a75751d9d0a14d27662c103b8f6294e64f25ecebb7a869c3448ceec509ad7469ab49d07faea366214195bf491a6c91b4e1a48c85183396297c1c453a351914661b14a0aaefd14ed395891bf4d314a91b163608d6094a3b5dd9d5e2145d88d60abc478c998bd59b17)
(k 9 15 0x591ac3598d19b386ba8a8c4686b51ad4b3a62aab4ccd11d5d99a29d1a294b53354608d528358f69156aec5895ad3334ef491722c44d9a6b9ae836976b94693a1fc8d42c3fb4c3f9a7152ed5a1fd9a294b51fc2eece8d2aa2168322a9b2f8711065da36ce9d136cd2c846aeccd47abc29c47c644e9729b2670b578cd09b4e92e274ef357b89d2d41dd3a5a98c47c649fc2c4ea6c4db3576132539ac4c92f551553699a56cc5a6cb13ab38ad23442eba9d9891e28c9d66bd44299628d762e5135789332caf1ef135a8569933b32c53a2ebb0a333e764993f65ad47ba2eaf0cb7b8bb28c2b47349ad4cb2be7e2e6af8bd44fe2766907f296f725d26b527625cf749aec2e69a4be421ec9713b1eebe6d64abd1a1724ca14a79355067e64a2ebb1571ee9332d72cd2d25191a0be851b572af4d8b3cec998cb1a656f72460d3231260d29329e771bb38589a6573709b29eae1fcbb5789765c5da6042a64c97b92f5d982a314b578a4992a514a915d93b60852aec9bb342ed4a91266a27f097af956123495d92b192618f74b46c8d9567f2ed5e8d26e648a4a94f713248a8d8211ac1236958f79da444786d5291ac957845c43cbece11a498f66094b3b9ba4576c508d14b493994b4adee4b844a959a0a548889608c125ca530d3349518cb0978659ba952229b1b45ca5cbd13495d8bb48c5894e7bcac29b31918b1266831b57bf49d8ab9accb0b1349822b59e12325485ef3b7f85dd3c1fe46306722e4ad3066b4b122cb4ae2e2e4c10259773b5c89360a9c3c91a1fc694494b126972ed22ad1262e52e1e46d194852ed22b19bb4cef0d)))))))
(br 134
(br 88
(br 105
(k 9 14 0x137126529fe2962f310914dcef2309363c1c83848523039b84db2e2e32c9ba4287994fb4f891c5c3e92e49881c8d23373baec4de620fe9525c9b8382074325c1eb213660c0c60a632f18298c3c40cc7a190331e6e55c81d4657074986d27695b1c6121e83becb952865ab537254254a72bccb8b9039b9dc4de060731dcc2bb24d2ab991ca4578635390e32c955d8bd4b8a7cb441d267f897256464114a838af91c646393e1952624cff4a84fcb64a27c9325d7b31308a714a870a54394d4bcbc4bd4d529415352624cbd4d90f0718eff7d8911e436abc48b2c850853d9264392e951224d83cc1d264baf57333052a0cb94093e4b8634ac9f538892958e2066d31c32cda5a98f2f292a6ccc43cae0e25c4f8b94b93723172a58b893102b522e4fccc7d88752b1dff1512b40d0e1dc855389d977032af2b3fc10a36a52b93b8a8ae57b374b92d2f53610a408fa529362148143cbc5d8bb3e94a4dcdd3ecf13614b294b69618f291732129b0f0bb32e6317a194b09f1de06bb32c81a6e6e12e9b05f49936cb9989325d410a54193e4b91d505265f1414dd274f0927e8cbaaa5aa09cca08912046d1e57267a6e560da5aa6ca52564dc8381a4436a5481a2498bfc60a9a8a8c125c8232ca524c6393eff98984255824492e27c3c8da60a4cfa30531488c1455fe772628a83cc84911b52e40d4ab904de42774ad2e2f5364dc9ba04a54fb3e76f7)
(br 98
(k 8 13 0x42926a755d3e3b849acc50539a3a2a773fc6c0952dd1eae126872468225a8352c43a16cb0f20e233573ba6f0303bcee624de9212277a0bdc1063da457a0da4b10e559852a32432992a528e95061a3a1c489ecab3babc8aa0612ac108aa0cca910a74a919499b426f0359a0e919e4961b446e6e910ab919e416d8221cda48857cac9f39106538c148d5629e56730a55998291c0c488a529cdb153b879247514e45e92332cc49c899a8937acc647b94e5e9ea10e9557d04c21e47f22a872444891227f474a9cdf6c7)
(br 126
(k 8 12 0x1cc973dc967d99ebd28e254fe4b89597dee16c9493c3e984978781dd5f5552a979684accc3e9414ad1deac10878692326da392b7b92d2a12e792546d5c92b48d0f0a09ee361729925557470a0cc656f73babc32c9b97c65c3cfa15f234b52a24d121ea4c53726313499f44b4da4b9414b4e61b46110e3da5c55a567d9cc563fa543b9f689a38cb0fe25b31368c25552d39a5439a25eec70b325233c97a39dcb94282ecb51228e5f122af0a0922779bbd499a4698b2cfa46555030d368e4ce82f51ee99b2ca395926691a8f5587cb52abb)
(k 9 16 0x598ee256670f17a81996258897dad4195022073b32d2a51ccb2aceeaf1294cd1512230c955645523658979dc2098464a0f1551e7632df6c70ba454b53e9031dca3b1cca45c6094a449dcb314a49b1e2665889126ad126b326e4dc20c3e8e770658ee414893244b1cbe1929722531131309077dccc429079d8c94b64a22e5998428982498967787d1d2abb1265646494a6318e939d90f2073b258954953b3d93f15b154c596f720611242a947da4d6643d1714a5249315d23373b9960ab32cee7d0c23b9955e177472949fa822066d9b92c53e360b38ac6cab2eccb9191b4c48da066d9b9dc3e89348cca12665209843b9ea65bed8e3ec52b3c3ed8e7d17a895ad448183da561e10e338e64bcccc6166455267d0ee8907d98e66953f893126bd40c4987325d7a81a256a1e4529843ba14204c23b9f4408ee0f733318dab904f52d1b0b72b499562e4295071d9866695578971233992efb09383a46254a51d9845be767dd1c368a717cfa1b51315638448fa9f0cb879dc3c9123eb1c1861e2146199a544495a1dc1f66eb331cbe0f2ad65843d3ba39852a7f10f26291c5c448933e90a214ef37a88b92b47d2829514a49a26664cc65cbe2a635dc6433d661f6422e48ba7e6620efb1f4a8ae41e5729f0e695488652544aa068c9b441cf2554a39ee79464dab957896d1c96cbc57832cbd7681903555ef4328f1913f3f81fd2a2447fa4c1d7604d29e8e59e66811337aa552efb04b9772d12ef5408dacf609293dc2374744af45d8975ebed6a9b))))
(br 96
(br 98
(k 9 14 0x29c774652629d1751cae9473dc9e81cdd060b2731850e6d030aec7a8f53289dcb4d2a33d94726ca52664d94aa3418c71262daed0e31c773fa642ed0e2ed034d836a1e93558cf0bb3ba1d3e1cc6951a245194a26e35a4c49a9caf036cb4d632a958e264932bc2890613d032ee6ea525219451528a55da9cee26ea326f030e6f50aa29c9bca4da930bb2f8f79b8bb539dd3e910a73b8ff10f0f24c9b598699ef57176910fba4a6e418d32ed4f331222acbb43c3d3e8513e24c41abd8e2ac99a8e3b98e8b9177bd243dd3e63c4ec61fe9f1767706141abd0e21c3b8d69106d4daac4992981a8c818691246196835b1c93253031debaa59b85da1c51d469b09b52caea96499485d92461a3abd668d10e578d343cbb277571f887a774b9894f17612527670da1b51b3bae87da775726f4f0732ed261855e1850b31165a7a9221e831b9993515e8d10a57d05ee1ec870f6378e6368c2a514e29546294875d9dc638b33f9465d85929c31e76a339a4c851761cc6d215261841bcc2b34694b46c5b0c2bb43abe8e95)
(br 138
(k 9 14 0x6516a5189728cca5ca045a8ca5ca142ed3229d46146bb2d5267d09f2d98e1132dd0455d9b2d5196a890ca2369dd24be264ab295060b2af1dd4e040995ef5f8985794e810a59db1cb314a9d97626489559dcfba19fc4f9668187f3b87f2ed5e0c741c8c5792689d2cfa10343a0d1325a5f44825caa932ed7231d4b3ec4faec2e5272b0af2d696f7a18518f757a0449a7c24ca3408934f8ef630ee46cab81889c6c7da365f498ab46d5f4d15ec9afa347b9032bc2355e45cf751d247bc4c428a357a9c4688516e82b940842a9c3ed0a9691759c8bd8d22bb3dc448915cc0d3e2267d12326833d5e268959a6c176a50b557a9d023ec3f9dd0a1263ba348516a2d94612f51cb651d9d76815c8af20f032cc17ca73f8af55d3b3fd467714a4994ec73e92f59c51a3681a04518a33b93e6393426d2e173575198e40cc783903126b394ea331dfe6314e7f8811fe0ebb44c64102b54f83fcf7449dc3dcfa3dd72935185aa4c2d526890b549a043f96a855383ea4c40ae440a0c638538ff1740d254ad3)
(br 123
(k 8 15 0x5dcc45392b35172648832e4d61fac953cac9994134e5614ad39dc8434e5612afd1029b4ee421932b2665065614a5251ad39dc86ca4d0a5abd3b468ab131468632366aaf8b87d12651a5464a6e8d282fd2825e676d395984107033688326a854f869a449a9a6852645295657a34ee26e931b47e8a32bcab46b1c3f8a74ddfa2ad1a773e829e961b46129c9ca8e565d969235369307f235559a8932948d69cec469a64dc0c9a9fa4d89b2ed1aaf4a86b2ec24d1a3690a9b13743d26fd0951dd26d35cca45a88d3088d3999a157412d50a0775da3452c9b9bc7426a7eaecab234ef17a48b51fc3296a9b08127e56d31355565295a36761a7410c64deab35136699379aca45a8b54dc760689)
(br 103
(k 8 13 0x851365189bd55495352e1cc9710ad353a0425c9691d368c8a53bd1c28c319a6a7408535a7372e469a9c95a0d3e096a8d1a14e933d632810bb529de8e610934f906036cd5329f5c87d18cfd10ad35386d10a13319529dc4c8d3428a512139ae51a9f26d945189b4c89f428775286d1dcfa2144f8da8d3f49b0a536b4d7329051d4634d4e691464b97614661334732ec95a5e669314703408d33b89da5c7eaec8cc0c4d45d1dd7634e068710355e565d9fa55d4f5253769b345da6d3e89)
(k 9 14 0x991729109b39a5434d3e850959368da54e62552e1a69f4283f92e324e6951551f72d464e6137174ad2e8112626cd34f89b136d340a16f24d1264c8854f8af28c7a954294f67f0fb43d0720d359d98c42a5a9d83b2ce6b282fb7ab4d020e63b0737abed2a61276638639a66112a639cc974989b27d0a8927e8b9262e4a79da5a2ce9b5789b8193723269ae418d5ea73089340d1211ab910226c91a9a26ecafb4285cde51a4d10229d0a469849b937499198190a894f92f4eca4c5d4d22e8d87f1ed2e22e7f14e731cd94398af45cfe29eb3cd67e3f48d1fd46611021f69f2650a21d2681a252a126772148c9fa950e6579663ba341174dcb44dabe32810852349a21497a428d5989f9cc7b1dc91a5a4b68628e324d4ad944092d4a8591f421c93bca566a10a772cc958c857acc57a551a1ddfa6110a498934088524d662acfd081a4c6455a34ee89a3aec46863234be31e263f49b0fe7718e81a343191a7ea8e6e43ccd13e2acee5f44c469367e836b34b569cdd1231caf05b87a0e19aa39bcd4638fb878a39bbf48195e9b0c24dd46d34a89b3f48195e1dd2e8d039c1d2a3bb4d72097879473b0af87d2c6487752c43cee6a7f09557a6c4ba9625cc72970f498a0cad5efd10a4ed0e52830a548949b4d4e40caf1a61053b44d1a7714e2649b5989b14e9bb4d3e850fe2bdfa46881cdd13599f49690a16d3b40cca468cd44d662263f4d39b887539748d3ba242353e34c20a34eeb913f8392da3a6e1cc8d0ee4289ba7f314995e7fa190f26c7f15e206a30ee81a466e0c6469dc4dcc2932be1f7922e9b8894c4fe5543ecdd365b9a84fa142769f9b9dd032ce83a6e30a4da63e50f21eaf7ea557729)))))
(br 72
(br 98
(k 9 14 0x94cdca5a1f4725e4ac8c2ba673f0d23b97a1867e12b3f4282d9933b8a8c94de06f703dcde964dc9bd44f73b9078183fcd2771ee9548d4621c94a46775387bcd49ba5e933fc8b94e9bc8d3e0b72d0a77a93749a7c8392b4ed377bc0d4ad3136325ee16d071365f0d229725839157b9ed7a30c2d9bc2da9452e0e52a1d2a0dea394b7f93b64cc52310f152568d8879d94616c9db2586a528e06152cedee7b3babc438f62769bbfc3d8de8526e9326f03137949370e637a9e66f54f864a8caf27ca707b5194e40d3b4fcdc44897d253752887dc50310e9b8af295932f2f89f2952a3251548c468a264a954f673baec518a30caa529d2626f234550628ca714e9ba94d612d5293e7320c4c626931a649a1c5e92614f4ecd6a52775181cde56107230d6a524c9f94b3940c4990f158d8a528df612657d745e95f1506157a1c8dbd49697a296369dcdcf61ec872941be6f0313732a4c8392d52bd576c7)
(br 93
(k 9 14 0xb253c541ed5a52a54263297a92622aad65b1c2b54a28ead499dc204c240d120ee639843ba268e0f652a54295ea3b9260f6ad65b1e5215e652b4a714a7729a32d0e64b1e2b4310725d265789ba4cf54f89b9f4653d58e26f29454ee325377b89f13f2910e64c54b890a579653b8b981bde868d1925c92a2e49893148eda9aca45cc54894fa6c4b54a0959694d7a917659848926e3d4cb8b8cb87ca4a4a5af74f88b85f9b92d32caf87ca496a264b62e9bbdceefd0cb8b9174a84a984894f87f22e7321c659ec4a90f46937569dc32e2e4c4979ba7e52117569dc9f14a3d93e95276204a527e6f037bb4c2353b5c89fae4568fa328bf494989b22e7f5789185b1862ed31fd963dca0a47070c33781832913492925266e20e9bdc572930d33289b1f572cb08d5cbd483a6f034f8378d70308d295ea26e654993f0871ed5b37659fd8e0fad312e4eca72bca681a342f937498931eda64dc81bdd1aad0ca194fe46a94ef51)
(k 9 15 0x1f246cdcb5083c0d1a4dabc4dc25e6ead8193e030d749740e6ead3bb4c3e859468b569b1c5a87f6389710e498f532c7ab1cd6616989f7e8f52d4186773f65665936af13b958cb3fb1c4f8cb26f3b22f4bbc92d4ed86296a545d0714a83c84b890a9d9973795b4e52a712e5798e20e6531d9209364b1c419464be564be36af5389740c9f8b90be92cb60e53abd362149340c81935838838baf4498f64d9071062fc5d7a30ccb3babc5295665951504fba689315acb438ab64b1cff15103519030ee81d0c81a6f51498af1a5032a2a31379aaa293958ad15a53184f62b4b513e530b26913e4b9155185952c0cd652c33cdc4dcc28ad7c908c714b039bd455625c95abc658d61dc95a6ef949ca42357a4fcf9969844a956897e8cb25d1512ebd27665c0c45e9645e2a2accb81abc4dd56658cb8a8ab26ecb81b1cfe25d1512f03097539122f62a15759d5f9dc548981a8c2929bda51240d3eb54d8b91721b50729c9fa594352c5cced2b3990a10249ae52f510f9a5832d2aa52b4e62e50a14a951dc9f4bca4a5a7629656136bd4b84aae44acde3d9dd0a8912b4f8811023ba4d7223c9d99696ca55a2572d0db3b0b23292acb5298411a49ab52e26aa6881a8ab60e0da1b4c2652544dcd6309648952c0da6f7)))
(br 64
(br 138
(k 8 15 0x13b26c9da57032767f1ee4b92f40d46172f71035c9cc5ca5c8199ea34d85ea8c40c7744a9444cee44d26ad3fb34468a32e4818c997a340b62cda5325ca6c17d3220e615cc65261726d051b265e8d06d28e7659e3695c645c9929b538c93e43de2618d4f3b14e8bc6c9b3fabc2f97225d0324ccf29ca5a56f70b94999e53c64c614e3dc974995e81ae51a2b42f96421cf7498899655ef93fad40f745cb699206a32d6925392f40d72324a3206b546896d1cb69732f15e539922cf415cccc9790a81a8d3628e0c64dcce0f4916aa725ea3881d8e0e2665b0aa25d0aa32d6ceb98c84cd1c92a2653cbc5690a0be599f92581993071437c94f173faec24c53abd6a4bc7bcec1ef033696a51d444d94e0a37fd9e3217db3cee5e1b4b581d0572d3)
(k 9 16 0x859083d8ba26c6463147368f52ea6d73510a541e561195c95a633d9966115eb512e7a95e42b4c20e90b4d7246446b244ba7681a3216c8bb2d3b69ae4c22866998483bec3094334c31c652e2d60e9312e9b8a09860f034484b4af46b244dae43fa326129216b194983b9fc9b1362aa631996a268e48c57997171965388794e638c8a517c5399661224fe32caf45c4295ea74da648ba3a2424dd1d1723690cec4db2ca6242ff1a70f097579971710f8ea4a90c1ee243c91a770745c42a7657d1c909468b8cb4ee1e778c93b0c66998491bfc2da430781ae6a2bb09b2ec3c90ad35c88caec5392ed33087f4648c89996a065512f1fd039a883aaea7a5e29e7771505478cad44ccfe12d39cbc7f4db344b97ad3448518e61ec894ba342f45b8d9463991b4ed2b32d2f19112659fc25ca34d8fecd089a4a062b59627681a349da8f1907a8ca6d72bb25646d230bd91a771914e7713b8ccad035cb4ea2cf11a33e6a25690ae5a62bd3512b5292b4c5215cb4cc229c5d95e51a6c32d9a5a9fc1a656f9126579215d899b35311971707aaf4d83bcec3bc7498c5c45ee20da51986772b69890d0469c7606b9a88951fc8d09796a6d0322e1724ba8e56d325a18606bb1174ada6206b94d84dcb4ad3fb3425cd2334fe4952b81ad512f7))
(br 48
(k 9 16 0xc734cbb83a945d86951b1422aab639a6bd0c33d54e28f31263516299e4c41643bb166e4aa9444d379db0dee28cf714627ca3679eefd13756881d462a67854596ad2adee7f66895bf432d4aa707f6687f43c5420ca39d89bcecf655996f70d25e93781b158e27665ab4254c7454fe8ca4c659864c5197a88d46642a72620959d96c81c84fe1ed1af7578952147b1fc1fd2a4dd12cd07c9fd2a59abc40cff4f93728f1359859d1d2a8706383d4a9fc8d3f6523d4cb31c20e93294fe959989332c852bdee27e3d62e7f31c256323d58ab3a3cc451cc73f89328ef57e897ccc4ad1e33210c7314a79d887266ff0873fd133781846a32b35787f65d45769918a4b8af4983e8c72ecb2fd4654a0ff1518ea70ee6695ef70b332aec59976c50c7539763f5ef214c881bdc24c2cbdca7314da40d1531566af07d0af90d1d66bb0bb819262371557894a9c3dbdc52a06bb90b1d1ac919e49893518a75792f2a2a3283335d84c427c842b95e77a391721c632622aa7e6610a529dea2bb8c8cf3dc538bd7ba8c255ea65aedfa19e438f75ea5ca310ea70fa14156a248a9ee7d3b8448af42d04795ea4c33cf736a949b9578389329449ccd761bc51a4ca57ba55a6b9)
(k 9 15 0xa32eccd2d429d6a3dccf66af45e8bd6788aaf48a8de455fe8540dee1fc40d36f710ecf5a8f729c87638b318c31a6c8713e315665f1ff3b1664d90e9b851a152b0310e4db2c7e8aa628fd94bd5761562acfef7065b1cfa3e4338ff234aaec7ab3c9d84d96c67cdd7a4de068966a6426d0310344bdccf6696a28c4690344bdccf29da606b448cb3e91a9f0aa28cfa469dcae8d366a5576b90737b873698314f7559cd8e3dd2e155762f4679ef2d17a5166851c3bcdd0ac509542bdc197152ab1c49abc8a9124548996b345787d668ff3d459a4ccb2a8a30c5545fe37a7c1ac5f8786f51acd0abb09ba8e856293b2563fe76857b89d996f714e21ca53fc54c56385e9967f0ab3b852d3f9a9fd96f717acf6685f4ec19e262facc9d8fb28eca950cd216522158af50fe42b2d76514c8bd112cd0bd53912a30fda489565aed7219af70639f5324692abb18e578bb24c9b07d4c8a27f66ca41966d4c91b150699d95e5db1593311075798e13f2696663d1c26bf5761facd2ed9e2bc4d26c95bf5ee31c81bdccf19646aec679766518e40c977b9233fd3b51c46a7c81acd764da887f01e55ac73f8bb469045798e41cc75390325dee1e48507d19a59639fc7a95e42a35774313749a4633c57aeccd2cbf65231c4bdfabb13f4cc5292f2b7ebdc1fca73688d639762ed9a0b29915e5da35fb2964859d07b2842c64fd0857e841469de8ebb19a4657669b3c369766994329afd34c9af708d1c8f733cbb4c849a5cbb0d325cbb4690a4cb3c83511515d88519e5d9e46d4d9230a32eebb377e82959e6d17625ca567887a55267969ca57321))))))
(br 122
(br 88
(k 9 17 0x51c98c2d4928633c43c9a38cb63212a977ec847e8fe4649b3f459c2d2e42d4d12aa6d2c7ea169787c5c8c99e10a48cb58a4b617031363e883d0d194e9677e8a3a168f1f43d9964d93329b314b616818b96714385a5c478773e98b172864098b0781862a173f03baae461270b06340a6d2f2f0f6274619885d136629ee47171360f3454c58b075eabc295238b852d4452c2e6e2863ecdd071fa3f50f9190f2ba4cd377ed454b1709a388fa282714e8294fb377ec853e20e1c477a3d0d1914191bf4504913ea0f03099c64fd2630bb391925aa6c2e1f174a90b51c466430f0791f6420fb49254ff07030a55495299291c5d66bb13a40cbb3b89515aaec84c20f7254a5f60c3174ec96a6e7dc940fb388f2970f28f20a9156882d25211235d3e9315e89740d3b513f89d13b1ed1b2ecfb4b840a75821f72d52ccc14a3c9ad3b46cfb4b84792aad29a7d27577478c93722e9bca43eaba25d315e83e9ce4218498aec989ccfb4ad1dfa2927317a96c0c2965e4ed179889351e5b5d6293f52456e7615d499849797a2e0be9da26bb9f91c1eca4aba9352896a4d824dd252554928635a4c9d9ed2e5d117126bb3d8bb10f0352492a2e2465f5d52b2e16c7)
(br 98
(k 9 12 0x45c5ecc44c50a5e879185f281b4c41e4648e2e0c3350c3230c24e9c49acc53e41c309fa51a1f174c566bb04698483c0c38a6224d31568711851af957848cc2f90fd4c5322266146acd76c910f11b30cdda607d3d95d98cdc46c1c56e462352d52c5d762eccf29441d769f11741d5e6d8192324717081cde46d32261ed318b91383836a6c839ee46af5e89322e24e367b03dc5c349271b13f3d9270bae8aecd5773104faee6a44d270705da766a23731ae81cc7bb89265aa563a44919a68d8a32ec83ccd0f968ab26ea346c358e23baed3a28c429224eaee2e5248bbf445d467d0931b6ba2ed0f96a144f8de41c77499238b88b97ca3c4e6a9d5992326e8d85f8bcd49bc6456e0e214918bcb6062375d0d238cb4898c24b6728711b9c9394b6060c32f10f1727298c6eba2067110e691866a9d14a24cfa40d394e8a596a458e21c834e49c87f26ea34c9f49191b48e7209f9bc6c2ed4f239a91717723a0a75f2c1)
(br 103
(k 8 14 0x98af4b326f2117a911134e8a313146af44da7c9aa17034c89f2529740d72cd16748890a3490883c8c38a743593b212524ecc66a99035a34fd90887d9c13b6799c1ca89319487d4ecde6a914f890a6b0f41c9a91990d1d6610790a3483a8e9913a43d4f13646cfd3e917caec87a420fb4beca94cd532484989319098423d5a485233b92548d374fa44488c21852e4dae57a53c52d9c9194b07818bd1370daa71029f308cd94a6490a52b97cb4c1ec42aec6b3084dd0738aed3a205650715da764213b2d13b217c84f838d553b0734d0b46606c1)
(br 93
(k 9 14 0x2746693a27491a362f2914741ca0a63176693f40c5699b0715a7e9414c59b17948a714b3715a478ad27f473fc1c258f9294ff1728e7ca6252a1cc29519a19b214d4c245d350bf214e84bc849a8cd26e47171319ac1e529f12183a2e262234c34513a988c30f0852745790e6146c868eb32a22464ba34a50c2958b8711849a894d064652c5d078187119a617c8a89dc9f25207769a54c2ad13e25e2efd10a1dc9f468651647e9a6614ab3642b90b331c13528b365295988528a1ca52b033e44a52a2a27952b1ce21354688da8acc11b496bb5152b1c5451af930b24528ad274a8a966e0af296528d117a8ab42c8e229e899651a9d7c82766a8715a7e9ec7ea9441e5a50d5a4ebe45288783c0c2b4fd1849d438fd216ad3d94342cfd52c5d2a0f652c5d070fd909849a94145d0790a745b54d81897294a1be62e13b4326c7c94d9aa360f292362949d90846c849bcd61e4944ec860e2345d27438a962f514f8a52165d1567d1073e54e4b54a8d26a5281dcd5214688751ca51fc7ca349fc2c41e5b359492910e485353dd05050559a861908a77ca36a2ad1264b54a0f9379c4771f2839ad1a0b238be6169d63a441f69f4292129a96c5d2a3e43e5214d59a9541c4c9222469ab352a254fb17b2842a7c4f932b3132f9053d4387cb5f28193351c3ec1d379a89aa9a96a94878ba54c2254b3071908489c66a1cc4853583a4c30a1d2b3303ea1d2a59c2d3ac1)
(br 133
(k 9 14 0x19a57accf908f24a7ea4d4a3e51ac71f2b9117334d38184fe524bea2af2525c94ad37c84b9ec52a4d8e711a62bc1fc93579857a11b176688bb365219af9106658b320e8e49af53a12643d4ef90e245cfecd2ba4a95a4689566b1d933110a69897638972ccf927e8b9f27f668254feb326e8ba8c59a0629df23e61e0f9b0a627f8babc4de067cb4c28ca2a72b31f2a714ead64b1cc21466d23466ab4579465391729ccd14ec756b2440cf96999ab9a88b3043ceeaf25d97170cb8bc0ca7853d1463c96c218e4f18ea798be53a8122e4fc9722632cee196ad8ef3187be44bc0c53d132751e204a5276860a29d98c5d5e26e771849714e0c30f3bbe4528a59bc0da60c9aecc45595a2b54a2f4a54994f510939f89ba9c934b9174de07290ad295962b4f65186d15e7d15ebd11aa54998414a7c976ba26ef98193f2bb319c89ccc438a95969d63a44538912558e1fe2e14a51c5c4bb1c4a89ccb502b325a819662bca563a4c25d8e8ba9c9a25aa51471731c4aacc96a065991327669a558e93236968a34c62e2558ea73091b4b44bacc8cc0c4b5192e92d46672c71699aa62103450b3b4cd63296c5d3ac1)
(k 8 12 0x24430b046093f2115ebd132649221929b32c5ecc55e26cfd60c5ca892130825ea3356487d9346160b1c484cd4f8af262cd5e93515f43466061075ea2eaf09b32e0f032429c8a0c1e06c748828e6a9f146558cd4dc5c3083ea6d1951c0c4d4d67d956c760a749b9030c2b32a2f91f281c1d5e264b91667c8a30ff039b9859a26e83c844b81b4d6919b8ad264b983c0c1b5325c8a32e59af9698529841ed4a710fa3694a9163846df2af2420da9913e917cb4c0c23ed233564b1d4e2ccf91f227c590a3319ab3445d66fd04dbe55e13665c1e061acfb32d3926e528ab32e0f0363a453b29))))))
(br 140
(br 96
(k 9 16 0x3f451a74a69fa9694b25c8d9ccee4b4fd99ac425cc64b61f0b1260ef47a69fa1c42693a5996aecb6a5a4b4af7e8499f6660872966ed313b49a8c97abd8a25ad385cac2eece21c50d0aa72e61e0954eaee0e4b45a8b61ad46ff41e2a176879dcaaa4d9e13b570dad30c2468ee0c3074dcb6bb04ecbcee9ba8c43c3d8a1266b097ab947151a614b57519fe28c42cce6ec509749a5acf958850fd4b49abb2c4398a34aa741646b26b3e429f0fa18b3748462a2b49216978d8629dd4621c49c2c85c861e13a1c51a24c773ecec468714dcb44e84ed952d4a8fb211fa092c5468a3a0e46a4c28e5e773ed257621e959844a87d21e9530aec1fcbb3ec5441c288c2874a830cd54946b155eb318a0fdb1d1d7634cbb18b330ab34d8a4766757428999775521e1cc9b99885858ada1d76952cc28d2a308da1a7472ecee26d0ac59682554f0b07d40896d94969852abb10b4aac44687ed1d0b0eebb4ab155f171f621e162262a1cc890e66d6289713514b479cb1414f3b9a93b14b1ba4c54ee314a4c2ca4c54b2c3c2692a3e8a49ae6627238a949c8c27d8586d11a736284d314a49f62b3b4982689a9f449a54c30b2c446935524fb1507d21d4a4b4fd4a82f907355252d46b155ec70c79a877276b3a1c1027dada5d9e59d3528229aa331e929ac8c4b94618a3ecd481ab95b24c4e8c5468fa6b63cee2a02d9464ba6d3a26d8a0fb415dccca68a797e6a96c2e2e4d52d26a4752d67a2b3b176628acada5f4e83ed04b698a468813ecd62a45d3b96cce0e4d52d4cc095aca6c879695b5b44498b699a8a31a6a5a6c2e6f03)
(br 88
(k 9 17 0x1f44b9fe83abc3696a25d3741c4bb3c1fe9ba5cda429dc9fb5937318af26e838ee9327c2e4d6266b97da5cf2d30fa1fc9796d5ab3067136975e86d474fd3fc4b85b2d62a25dfebd5786d2d4fd4dc9ba5419c979788525e6ebd69cac25c53a174d09a36865a949741cc32d3f491a0e4c52341e962e52ebd578494fa9327c14a83cb4fd30a5412ba3a166d3f52a06b3c96536ae4955ea5da63f49192e4b60e3ba7429b65b3847cb60e6109a7e8714e8931dcfa9f0ff4e92a1dcfa1e4615252d56acd77210bd4b87b26c3e973330be87a970b05b26c87aae8e20e6685a543b8fa26d7262af55e12e17a96a5d0232c9b918fd4752d52ccc9690f4a89b0b935a5d7b471474a9022052e4b49552c2da65244769215a8165d4413ea56594f0f75b96c3d7717242368978b825cda32d025ecce0e16c6d41c1b54a438fa10ea58bc2c3eb3c2f4f24dcb614b373f93b4b492a5b3736b15a60ad9dd9c1fe7650e670715199c5c2d8fe909214e9211fc875683face1699cdd760d48ba0e6b23c097433689b5ea2426e0e7d05d8d73b83b3d6b032562968e4adf612aaba769313aaf32ca689d9f5262469d5789d254ad65c84c228e95184858a398a6da49dcfb9c89097a4bcb5a49aca49671b12a56a933b1fa3f50e24d4a5bce612c529ada72b07b1ce5aa4bec274894997a2b4bd7dccc4865a1f6691de925252624d0f0b4b821d4acb24a8989d3892a43d470ff38a743fe46ad9d83d9fe719689d25443ab597210b52683d1324b869479555a0aa773ed25762b4566767d23c56a9447af42b47d9d86d7fd262a1595464b2353464a1c4ed5a92a5aa6a944b8976494d5294d91c5c0fb519b8af9981f62a930933e94a6b2ee7707050e4a9dd6d8a0d73b0fabb8abfe06c7)
(br 92
(k 7 10 0xaf27c1f55ebd2060c24c57aa75788915e32d13170a59bc0c44af5a70b036a9c20e8149b4d7a2d4a309740a4c9a89a8b59da05270781c545964225c40c1e062b4972f5a6cf02a9c4614999618446871185fa9f908448892491d3f6a2770c24aabc27c9599881a8b2e2e45d37033cccb54091741d3790a341dcc220e6140ab499881a8c7606bb)
(br 100
(k 8 13 0x14e42d3a42c83c54c58190f45c3e95a6106156c54234da42851ee29aa34ad30b1566af0c5184fa1851a0932bd1a61049d9c631dd3a9590856e1f2d12acb8b83e8b3469212553a62cdcadaa3171023e93a12b3312b2146c1e06bb2761ce5a0f66157852a5c98aa26d04854a9340c56d66af4690356986162948d0fe308a740ab62a090984faa525a167219d87181a34955d9230fb311238195e5110620e2ee47213e984499460fb035da053ac7)
(k 9 15 0x1315458b2b0851858b1748445cbd1078aa1667c0c42c83c54cf81ab5021669732c45e1641e2a67c0ce2b52569084da14cb8b824d7a5395a97098cb62e8197a8922e81a961629c83c0c7fa0ebd8a8772624550290af45aa0f03679234c44c50a30c5c42a7d030c34284dd468598af58ad322e1969721642308a32accb20f032f53a2f425d3ab30979085ea75670f2622945eaa331538974c438acd3b17858204b51855a2367124a2d4e32b4eacc65830c9471499434ee0f038aabc9b93b32cfb4b8c246cfb1262067157aac368d27d8c238b2d3a2944eacc4ecc42262f0314a1eca532d4e25a714989332d3a10e8124d12970894e8cb2bd5a61858819858a21ca50714ea4ccb1514c4da27502af2f457cd417e6a15665abe669787b24c3d9267d0f649a96770709d538a79892d2f4cb2f8811c45196653871499b69224c4e98a49c6ccb81bfe2ac72624b4b6275962748a90f98cec878b72d0b687abc16cfd2d4e22b50349598838a3c1e5a7e9844d8fa9f1faa88fd096d1d0757ab4c22bca3ab6ff4eace42255212044d95b87cb41c5661852aaf0ad2748ed4502474ad4ab2e2e13a8aa05212b69889d9084b0c28ea5a7b121adbfe766907e9c692276429316a1c54a8e8714e8a51f698a2a8756b2d8e04bd6d8f2312e45462d6d8f3b062bfd3a1fe6156840c2d5b96cdc99ab60d656c8481476a3170c24cd1523b513886b2b6424ec9693b335451540c1e06bb)))))
(br 125
(br 99
(k 9 16 0x19a48aed0b0e269a16b12262168aa74aaa34fd2165db34ee4547caecfd34c529139fc2e5a216408bb9aa749a94acd65885a44539cccd5e95d13a5890b8990f5386099b1506d85ac6927716242d4ebd0a726a9d09d3366abb27f154c84f9569d0de7fc55224555d4fd62cb3e8fd34cbb11a69ccc5387ec3d972927632cbd6693b1629fcb61f0b4acc451d7669a160ff4734d0b5890f0891fe2a5dcfc255a6878bb2767f9fac4ee0a72ec9a90b40a74fa990cd9893342d028920e69a16911fe9fac5962649111a698cd85a2469ac57b2510f9491329d258a844cc48ec3e1609194a9c576630b14d57662b13488921621d15216cd0b6bb4c9c433616334f98aa048a840c3d764a49d42cbb34a449191595aba2ab3f85848d75a6b1968911230b29c69ac57a14ab1252f91124092298cd422b359dc1c48a6aff26a455334e9625d9290913790f153f848cb5554c6173f65ab414629ce691aea3a5752347451a5487a9c8a8912c67f250a3488e6234918a97618248c55ff493b87f87b28cbb34a441b416cdb151474a9ce7e25491ae9151cc8abfe92b112a9fa9224469ae88d15d4fe769539b065a264224e6b10f6358a3a173f15b42e7f1551a457ac5)
(k 9 14 0xcd14e4ccfd42d2e3150b51b043054e25d47588c162858a9297858c510eb124e0ed30b95a8fd10799a543f52eb914e51b158214a6099e525254ba4da6172b518a59d9e24a62a450f53b4c4ba5a21d9632c4b9ff494884bd0f4bb2d724b4cb21e5a996b90c5969969183aee6a9f0e228d2d858bb3355127696c2cfd988bb2c40e3075da4d5192896aec9d8839fc83aed2696b058a1fa85a5ca395892ad43f4e296aec28e839c576c99a8c519eb53348aa1628ea362b04589fe10a58a1ca8a5e5e1253e8cd609fca32d68e4d458d460ebba4acc29d7210b3f52491a458a19e25e2a12e9b44a441519fa6d2eb15a8a309785855c39ccd029767ae59a2b4b92624d52b83a242268e4bc2c09f44a464a04bcad23255688f25ca389795a6d72cf0c241d22c50ee26e0e0db250c6b92552e41c51c8a85a5e56b169af42d4c18d8a4c6d760875acada62e4c11254bad49297256aee7e2e4c1334a48fec5216972a22e51324b4b8587724d8aa324a858b9948932f58ad30971dd1a224951dd9a4965a24b2d33485a52a8ab596bb9782529195b4c968969c4812467e2c72d32e46bb8392d26a32e52b913a2042aa95a3a261632c51e172d5d89f69cc46989360b161ef9))
(br 131
(br 98
(k 9 13 0x27cf9123031124d922bd123498610e2989b5257c86111e49ab4494c20da931ece28d5981b46196a54bcaf56226c9508d4d85b2065f4992b114f6bd48abc578912c44392d58abe5615e4aa44495264d92d4aac6062bdf22064945b57a444ad264dac57ad304d662850b6cd65a914f88aa3a92a6b3b0b687cb41fd1a21e711865ac95983f9927108d4fa4606071a2a4a40cc28d21ea2903308e29d7caec2ec39c0d1a2469aa4b032f4c2103568bb24d3a494576c32d2a9c45dcc48197a614c8af0e636a4c968da4ac0c30af56211a398389cc29ce73b25a4c40c730e29b9374b55192cac5754f3b499ac4997a578bd2beba2bc718a9ec9aa3a9687f27e062349d49aed22c7166639f2818952444f96681a1430903679f6ba2cc2ed2a59a14598bb7c98e932ab034e82bd8e599b45d8b326cbb57a541ccbb498732ed5ef907f59c54598bb2cd0a34cc72ec6389f255773b498369c438b1c4d976952964d976b35789d9c42fdb60735468c713e59a145998f3b1661cc31ce65dd6cf74aabcb484289b1cd2b5731eab038e8932ac9b07326e0610e428873091b355da7c2ed0e2ed362355eb3276574fe44835cd42ce76558d75d46b1c2ce7621c73958959cd034d899a7e81cec5566b0f5da565ac1)
(br 92
(k 9 14 0xbb27cf912647577032062bd261f218452e626d31abd4e19a60c0d9e334579971711f0308f8e8930f2cb3ea7c3e498a7cb613ecd2b6664c642635dcd44b88a96a9333e061272b2adee103514a45ec5418e564a4633da9d5e29c0e69da450f0989cecb214f87318df2932a24852a545f2af123b696d9aa2a48c8f92c0d768d14e11560a4cb18188d4551d2d4988bd91b35ee484f922a8ec0c8aaf440cda2866d5eac4ab9f2484855ea9d5e2bc99b2c0cacd90a549093165a7c2bd1a66be48aac248d15b6a4a4d4816688150c33c8e3b035da6c32d62136af53839abc99b2d764ac65892a4e56f7094d9d9659529578af8baec658bb2bc99b2e2e1f656b14a8f74a4bb18c4b8b53ecac23576af1764adeecb7c92925f150977b8876785451d505ee8acad264bc43cdd767d19e498b64d897a6e815da3c5885ac55267b91d1358aa3a815dd0e060c23ca4c4988aa4a894dbdc3c936cf0af32d060bf2b498793d86d4dac57ad3)
(br 86
(k 9 16 0x40e669d33cada66185263249d1926153abc32d3a102cb1926153b1c1ecc21cc7926267a746140aec5791529d8e32d0325ac72bdee05996cf643a64915d89d18e2cca724d5f2916698c5424cb231cd627cc798bdc204d6266aa254c79884c95e7b24c8759aeed22ec930f72eeab0312a63966af3084fbdc49966bb0bb59843b34b5aac0d9e27457a9c6395e4c902bb09524c49c0dee2069329d5e25af940cb35d92c166bb49a06325315798686711f28ba060cd8b8cd90ccc9098e81bdc7ca072922e81c56d22cccd31c4cabcbd22e2be424860755308408c72f523792cc4a464a764219a8927503551553265232dee8acc440c9493a9512998b1cb33889d263154084ee2b4917a32d8f3148da49d99a4ed035d859cec4c532489ecbb579845e9664ee06cf9a8bb176498cd2ed965555ef9064b34af368af32c47a86aaaed03030f65d9558e93b15525aec276aaab818479ed5e1f53107d2bc5d92c614cd5596c708781838ca51d4c5499d8c957acea27f09149848ca5158185e93b2ae06f74558e18e599ec649229306195863984f6a710612264a4e562f48a95530b1cf6f757840922f90c62a294cc58e59cec9312a599f2af08715f234c90248c0d768d12b8a8c32be8207136c0c6595ec7a885d8bb33e0663d44668af5d98e33e0729908bb254bd0cb7ba2ac7988a8aec0c32b7b9175da54bd1967bb1c4752306d35c95ee5d86d4959f03488cb22e25c7395996951152567365b1c2926b1f49612ccf494e7030f240d2220691498ff4baf562d3)
(br 146
(k 9 13 0x5da04295765587d4999648d5ec707d5da0657acc262f70fabb4c8a72ec4aa759233430b1cbb448912644a4f798a546399a5d89640cbd30a24fe2064cd5e9d0c38189157bdc275262546693ab357843d54b324606bb388bd33438ad4206714c922bb67cd41f52233cf70b357a06bb908af33c52d2652d5ef70c90fa9149830acd5ebb98808935ad59f0331c3586b90a62f7031cedf231d261233b81aeebe2d4bb0fa64b1c3d95624638aed66af09d19293578d62cd5648cc92457703a8a3440922206952f56217a59a5c5ebdc488bd58c0d6a17b3317af71ee27593036683249194a2a930faa7103489929d17a81ac55e13a46a24469f4274e22629d40be46788d448fa9f12324258d54fa3343ea7662950894084b56a99324e227562b35da6c0615d8f72ecfb2125624caf7c85a95e6d8198e710631b5f25e83eb2d8f314c8a514b0325424d4a32d4e2666157b1c44af52225a95a0695262358613eb1c9889b3eaf562d3)
(k 9 16 0x244c13dcbb286599437b8bb3051a890fa598bb25af7a194712c7d69ac47c84d91a9f22ab360846a7c1a5824eacc24d1a0b72d4ebe57605dcb54af96984d5969d17649a358e2ccc70815dc5c3dccf3fbe48513a52b2d9a31c67a2ad35e8aa992c713b3258e2bcc78a8af7b8b327c1fc9165b1d773519a579ee27cb35da6c7c8b119715638b15eb4c608b1388b314a58b1cbd3f8f9162c72f5a6611f226abb598d35eb3c2522cd76c912945566c1498c729c63bdc59aec63c555e123155ea34fa2bc95b4c3091a2369a24c9b4e8af6681861ef927e5893a34cc3210c266c5e5abb22e2c487a74cd22ebba1890aec8925a5eac5a7331364994d026eaea724e6b5d2355e1974d274539275d1fc8d63853d748d6989a9f44d90f9aa74498c157a357615e4d596bb66ca43269a18f3b15e66cae5a5352d5d891a5a9d3344e92d66be425b4748d3b214d85da4c60abd1a25a65a9496ac5a657465976b4ca4891843052657a34609923265230912cd14b578c9658932bc64b2ed29d9abdd2b31)))))
(br 137
(br 98
(k 9 13 0x3249f3e444922bd2b62f68e0bda3a6662488919924fa1430a92bd042a549f4c9933110a4f89fac73512b67a4739283155ea45eea311a2aa8d3086d98856d1d1759896a947b9318baf5223f49194af745c244c2bd58abc4e9fa8b826b3142a649b9ee8ba453e293472933715f170a4cdd174c88d4b5933159aec5793b7b8af8b93545c5d89dc8c9dcd5ee87a14934f834a8c9a93796947a492d8baec9ac3c0c2874a82bd1d1746abd660c659d7433ce61fe1e21d761f54646a4caa8a0bf52a21c59d1ca4c5c18e56f746abdf2c11261857a096aecd2275265ecc5322bc8daf41ce762955e56d0b4557aa30a5216a39c898a96ba8aa4c2747d49aed221265797a15e832d29336c54288388ca933694a73048d575d57898a0d7a6158820cc35d15d348e72d122244a543841c6d0b10e3f84f4193f39aad1aaf1063e87d2ba96a1e7c9a4469b6721c62a4fd473e49691b3b39a4d82c7)
(br 152
(k 9 14 0x4544a53e4a5670f19e51c2f4b3a38897eb3e1ecd26a49a2a2659e17a9fcdc409125ec5e1604fcdd0f9aca5151668bc2d822244e8a5be5130b7ea8c8a95743d4e2c47ed5c3f5630fa3866ca43092d4e9630b8babc4fe8e4dd3e4fd0f29c568af6693a14652b34fd2b49d3bd1df24fd0f12115c999d90f5790b58e934725aa4cdd6642cf9112cd4b45f4f94d55507f66cb6173f8baec495561cdfa494b293b24d13353f57611264b34658cd9b9472bb3b0e2cb0e2bb87cd652165574cb9fcd62a2935b58d174dc48849c162a12705554c22aa649f45960aaa8c13252b3925aaab2d3a25aaa8fb392aacb5889d99b2d09366d55133f85b1c588bb448cb2b4659f53a0fe891363fa759a214af2444b522bb15e244995d9846089b2aa96c2cfd5dac45898264a7485a6a15f4728e5f7e8fd66cac8589d10aa3136af2f8af1ccab96c6d1fd9b174a8558276427724d768d1215d99a9b3f44545d99a89a495556c6099a4ed7e77354f8859fa89252449cc468fd235266109346865a25fabb0919484aa34c2af17228ea59fcb99487ea64b93087f44b341768d29ac93b83eb25260fb412343eb255e9d7c8c909d49852a4d1abb32c498ab57a7619a4ea64910bb336c6aaa2597351623693a66824d9b3f96837aed5d3366f0b1821cc7d5892d17666a4ccb44bf58ef7)
(k 9 16 0x4d11a669fa89176b114b608a5c5cb1579371f3175d8c1182890eeb1122bb63c2c919227c947205823045d98266d0d124ed232474d4b562f722a5d88b8f95d98f2913b38817cf938a7642948639c65af718e1c5f315a192d14b8babc485f28b9214b566bb2529093f2768f96bdc252f94fe0a14abb112cd23cb396b1e1607159aec1c491a1bdc31d230b07d639662ecc711ea1bdd023dcc748c5431c1e616b35dac69226a89147668f95db3cf711a2be6a17657cd4c22bcc71f2bb38ca42cd762ed8eb115e184cd7b8f912d40963171ee3e62e2c67f215d88122444b344fd9661176b163c2eaaad17643d4e484bb162af1021028f1dd7657be457af4276995257621e7157ace8e10238922bb11528e8aac556455964b44689338a64a3d2577430fa59943162b396c2d8e2c44896228cc72d463ac6aa7d0915e9f2484919a8bd0af2d6aaf90b1a3b1e168f2422f4c725b391f2bb12d32cc25dc85221ccbb16abd21665976c758d0def251257b9215d860b3c4a89332d3ebb9a94b2bc8baec95a4292bde162c49f15e679eef97e849a16a31f23f51758abc4f85790b3f4ef477c8cd14d859faf98baec9292326f217ebdd1e22eaf1368b89b16b297c8c1908b592bdc7b8f74fa2e1254093ef72763f491a49dc8b8817bb2df2bba190f21667b3443d9ec128c45d62af26e4dd3e43c578fd3bd1df21dc20616cb1027cabe2ebb24a2c4195768d9085dc84668569c48d5dbe68645d2115e5d99af985860cac1ccbb185f3217ebdeaab9)))
(k 9 15 0xc70c740aec13b314c93144bdc5ab3c4dc9bb3ccd2669ba6a26a89a1bdd7a2ecf77c825c4bd450264d0c5dcdc9f848cd66e15e9915e81112b1a1bde062ed15286b10b12465212c87a8cdc10290d0c8acc53225c614a456aeca8c55224c491d0d632f0cd18666184913366ef7639fc102bb4b8bb538bb7f99e2420fa9581aee6e40c3fe869509116248a3d7a1025886f48d0d314ada4cf081a059a40cda5eae5ee9b0318eef95d882a1c9092223c2d60a7d40a5e062ec2454a2959a5ac0e6e2bc57d0cbd878b12443093a4b93b5dc8433d6a2059abd0c2186562056a50d76f914f47881aa8aad3c4794a4bd9e664d4449bcbd2c43349d2d5127ca0496a96862c4619bc0dee2ef2b15f43169186de11235899254913da0448a4c3ba96bf3b03dabe870f14a98843861489ad315684c92caf13258c14fa091969dc6144cbc0f6910dab1264fa2ee760c298a6440d1256a4481ac50f3763c2c12f5115a619087d22a6d18e31d5a619883ddf33144856ca4819691858e31e1e08943b1c6397a7c98452c0e6f0b13ebb0ee0c2a54a8ad06d30a958e0794bab57af7488a50ff36cc47bcac90a7c9787d9b87d7bc0c4c66e22a7d7baf44c52248c39a9436cc52a137359dd1212643d0d371ee8a9dcfac7588bb0da2c4bb4a97a4b85ec55fe2f61f67061859762470358cdc2964229606295f21e49b23c975ebdd72d3)))))))))
(br 101
(br 123
(br 100
(br 134
(k 9 14 0x25b0f021ea59dd230752cd425e879dc2630f3ba0ea748b1452bf44791553894b452e1a297454fe20495c0410e714bb466a344f929452aec4047568a5dfab507d2ed222b44ba2a912d448aec45445902979588b5684c94a589b481a44ef43389072b4454ee56d0cfe122f90b13ba9445cee95a5dfa23c368c21851e4c4b118516a50a59ca5a4547741d8614b2ecea7715b55e2a14e966d98a458aaf02ee0ec548897206910913aa1e9555883a9d6a2543f8ee9309183a9d6222c45ac27fa1c30a3c262a725cda1b4c51851f2b1224b89543c1d4a0ee39a2a9311529516a72424bcda3fa5d5ad30c33fc73488ff45868b0d2e296486b32b0dad147897c1cad04b9d6832b5793b15e4851e652b42949112e734784bd055f2b1264a4a54793f43d2ed11225049120d5e43cfe5cc7c8e72b25252b451e2b4348da4a4ead14bdfc9624c34a2c43c6f839a2911263446548856b0d167f15a3e52b194ad4587120e6548abc958836892156a5ca0933245212e8da4854a2953f1032b07e2595e52dccca295a28f30834507489bc45922ff10761838b0cde970ab11556a5ce61f29dc1c4a9a297488652b4d1619fc94a5e242a5b985898a91162a51ce563fc971b4a568a3c3d8da4b88311eab0e2539bc37a5e5606f95a5e7183915162a5123073287b22c9756abea60da8f2427e8c525e1ea50973e4fe34d5f9086d294977e8ad31507294479266d25e1e7320e1b46558841e5b6106d8ad045d86d47cc58a910979fea7489fa4bd3f9084b9418acbcfec306d3e5073f9294adfa12f41204b112e458b136cc61e06d98b148aa0e65488a0abf2f2b73b1634390abceea9)
(k 9 13 0x93ad4319fa2949d5a8a554a3c1b5523e56aa70e211eb57e95297087d355223d3a2ec245f2af3e857c9c485f2fd5c9312549fa2a23e62a93e58a314b526287aa45498a3149d116a998abd5a274bb0de3684c5226faf93187a9da3131034d64e94a4229ad35c87f13b3521ed315a3f9a6f925e378970e677878fe29c87a5c37b0c37abd5aa99884be42a90faaa87f98c9c3fa624ed0f54cb404f4bad4fa25c4992ea95685f1024bc3c4990e5a887539fd3b35688a0aa4548a92ed2a0879fd53314e923350912bc7f54a072d62c1c9889a98cfd4e8fd4787134c2bcee95bf52e0b54b9f4162713155e6d0a562a7451535528579dd2b4bbf45a8c5579274d52e69ab43b83f9dcfa4fd4d29b43328651f5a61625287f4e9dc52996aa1fcd356c851615aaf15e2bd5a9915e4d58a454fe9d0da4e849cdb074ac3f9dcfa28669d1469d34a1cd55a97818fd2ec4d4c67e9273fa74938fe26ab57ea5da301))
(br 105
(k 9 15 0x1b4c70974caf499a1e224a563aa42a436ae5f207d5595a9914f3695a52aa58f311311855a14d5298425cc2ad5485e95a294ada6985732115a23d7a1b4952a43ca5a4bc44a3ed2bd4b8c522445a0663ab54a17256c844baf422552c71125496a5287b2946f56c0e9a15b2112d54b1e622e52d1f45c8979ad12bd7ca4490a0640dfe4bc15a8b52c854e112bd0ff44c0cfe131454fa44a4c4be2a0fa56ced2f98bfc4495aa563ac437849481a6ebf373f87d1022457a5489122d8ead1214bae4909f25485894a7d2b58f311f23e5353f8f94387f14a73122a722d8ec59787ca9c574c224d4f54837cc49356ce6c787c1c29d6a41c26cfe2552e47aac314ca31497aee0ea514e1ac814283fc1ca581883a9d76b5052b14a5a5b293984b54ea5308839fe061bd76185294bab52226c26d020de910a532a0e936392f2f030a94f941c7749883a4d4f0f0f65287b204cd18aa59d890cbc3bc3c90cace64da3c1849b1dd1eff5488b1cc4097c45a942c7074981ccca9322d4ac705f41d262b307408c52e6ac9c54a870a545839c1d260e707539074c4ef0f17d98a2a1224dd644da04a5a4e0e7f1264384dcbe2a1524289b7e9de62ff5885b60e931029b0f25aa94205314dbfc9986d2823cc8494a465e9721e2042d5f2931512896aa59592b3fca0a6240cbd368f5cc343153631d4e131399371713140a065e848aacb5122ad63d3cde11629f254857a63cccfe093a457aab14195a0612ba0af556b92d51e18e4352149d26b10b12e61a5e85c96b438ba6c63ab5ff01)
(br 90
(br 134
(k 9 17 0x25b151fa23d5225da2a5095d052e3f447aa56212f334dc25d4f2ba8a044aea248481097d062a50d359494b25337a89c532103454973294b569fc839152869baed8e7112f8a9764ba6d2224ca5a9ca501c67e7f43a5c5d86f2952e9b68da47e92ba88569fca0a6c1775140951639c5324d4b0d0c538fe819761fc7126e2a2f52f4118e3f4713a8972eea337038d45770f488a19fa815889ba4c42a9c81a9420e7e1ee6e9b0d281891205fa4b536976889b122a71029712240a3cad095d64ff3d9418a94a7114d3d92e23d4ad114e3f865344408e2cd0ca68a951e24481122ad14a3ab452f7f5492c688af23ca714e5da56a525cd10d653883a9c9768cd4e21942466b071164894b40ab452d4e26a874bb44fe244a512b40896a048768a5dfa122a715a6884fd227f9d87161a5c7c84b4b8b16694a14ab1958a568a3d535312e529fa23d52544753f5414dae4204d14b84dd0f38a6414a439c52ed19a8d17e820e7161a2c5ca4c30ce29713752a3d52cf)
(k 9 17 0x24e8aa4454a4e8148490903550c73e45399e33cde3faa6c22ab2990c4c23d527c8f91facf90849aa4af1f60eb91224083fa0440b1c858b1244fe2c536bd448408894888958c0c4b96223c7f52d12bd2a28a94e4b8ab12e3f8912951f4b44aa64e15a7ca0452e067c97a912c448859cd69156aa59e204f94842046b4b91d3344aca5a25026d47aa573251364fcf9a18a53e4fa638a53e54e4d4fd1279ad2c4994a13a872c46f294aa14ab140cb505478a924e295528f6792f13693a3c93b3d2e0b243cd63ecd41ac7d9a84b94e7f2965b2783827e6fa1a1c4b4de87a9c0d6a949b3c5384dcfcf9a19273e9fe2629c49b3c8789325d9e6b093a9c9752812f2733d5a47439721f23dab4974dd542ed0e3f94e3fc7f9fcbb4d93f26d2e224a529c449fc97a5e4e0da975cd0c529361b65a0973aa6d7a25c85b3ca5c9d3a8f92b449a8711124b93b3512efd408971bc939b493a0425d9f358194322b353f58e14f352867f07f25ccd44bf40de8947a6d7a27e23d2f8ac9cfd1133524e9a8a727e9712e52a6a8f7ea04529025c82263a56b3e6b0311e18c7f12ecd30d1212e5b3eaf421d2792821d2e52c9c1f55acf9a8cf7eb469701))
(br 130
(k 7 13 0x971be620974d9b59ea908954836aa45d98e2b4184de6d54be6620c2ad0ada1a74b929a534c225d3a5c8cf274a69855aa99087c98e4e936bb0f94aabc3fa6231cbb7cab4121319855e4dae47ca62679215c88f1fd0f06d1fe07514c512a9408932243fd8f3133d622c449ab43fcf29b15ac70892e8ff25ccf5684ad264b9cca896267a6c33d361bd121dd2ec336aa5a325)
(br 85
(k 9 15 0x3bc950131426cc592a1e950fe62af49889b1353889a9c4ee7f8688f113405317e9bc7ca4d7223c7ec3424c263374d92f4dd267f869b43e91ebd58b341c5325c98a1370d31606405311353fc344550786ac44bae4ee2aa9b3f4c526262cd48598aa54aabc4950d9b931263412b4838ca4555a9124a8091598a2489aaa8088a9b4ad27489b3662283150fecd2461a719a887a6f2526e24ca596cc61627f0d4c498a25fa14a890f24b498c3ce61bc98cb44c4ef0f52a658ac719a23c7ed557223caf43c49ae4638fe4d61e8904ecd6821299ac3c4ea26aa1bd4d96c1e621f34126b3121e25a732bd8e2749b3fc1d8a484911635ae7e48a428f186629fca7b1c26f213b93114ac52258e4c45c9128f23a9ab167f0f11e2c5314498b2d9286195e0b19fb1d9a7c9c49fc8444c899bebe4ac30cee4da0e7f163669368f2a64ad073089b30cee5c9be7e26d2158c12cf938a4359136934d65e48497a435918b3557d04294ee1fe261d425cee7f6188f2067f4dcdc4b91e25c8fbf9132bc89a4c3a8e2970c5528c539a2657d84ee266c730c99a96af83c3e1aa9)
(k 9 16 0x12154d54afcc44c9120d698ab52211f714c49fa067f2562b4a523e062874d9fa446186156c85532505d95e714c9433f42f4de9b136af489370fe3e475489fa7108130c9a1ccc32bcc294c85530d14a5e89356849d5a910de40a6d762444fccf9d8e69310d9a92f33d4a25f0d37b0d52d1052ac5a21630d668fd314ad639070ff86ab4c30b18685ca95a28f21a6882259b251ff0d49b1d5206f98aa4548912a66335102286a99083daa58f251720e2838caa558840be4204b145c1ca554883ac430cadac9fe40985230d578a9045c8553550a990ae4c5344549724d5a226b2d62c1c50d5e23d7a058a251f3f0c23b95a5cc85522245295f0b1354895d58b14224e65287b57aa58e23da32511e10749ac4ad63852b157622c0c26563897a94ee0e6772e60e1c483ae59e93061344f6099399ddf28f548ad13248902f906f5498a244819ac1c1dc714cb3ca88a96784aaa4c25898aa557c34f22e4484ee3faf42bcee22d3750e420610da895c95a7330e7ea90b90cf4eb0d52d109dcc44eb466a1319f9a261262688e6579dca0ae5530715e56972276bb2bca899ead9a8fe0af3ba44b9345fa19e83830c1d2a19f5109510252cbcc267d84cac30a8d34a1c84ca1dce2af102529262949383ae44a52225b29398751855ead06f399725283aa0c9b99e650cf9a9c586d154c352f0f))))))
(br 99
(br 88
(br 105
(k 8 13 0x4544891657c1c2bc9f23286cbe2a1f4950d686a448b122554caa712aaf83d6444a3242e6229caf83883912a727e02810fe4a91622d4e4f8771565397c30a067f0c293a7d220fa99093c04fa62a443f8ee9557c8c86a321853e9386d2265e1f46d225190ef0d879151cc56d6339a4f2f07386c3e0e931314f93141d2620e3ccbc49c8eb648d278083e9160ca449b47d43a6431489438fb504fa9f24e2aff11d87a5e4be5215aff4be2a18a4495a5f99873131568e69122449e5e87a2d4e41d190fa4493c8c8650c31986c3c4362aff4982563287578c50c27d08b368f2ad15b0d24e11249d5a7b14e66fb0873693949c44aa6661c4898ac653ea5)
(br 90
(k 8 11 0x20f513ed0b27e5254a8a94983c9c85aa642c3fcdd0f9390f4fc3fbfdf6891431ad2648d152951e22b593fc57c8c4394d3f51ea538887294529ac52a3c529fefb44c641c51952824c97a3ccaa93f447897a3ce3192588f41c2961e7fc65f70d12f3fe2a7e9730d6ab93893115a1bfc8ea9632126cd1fa8ca3c2d94f555493e8466aa8147c9e463fc328fd44cfdf70108953843d027f927919f53a5648948d1e4fd69113274982267229a8b93a9c534819532d0e30d99881c2ca90d7278ea3d4ad1)
(k 9 14 0xff2543faccaf89522491204afa961e554a57fa9c1fe7e177277fa1c3f887266a53686318a14b49939ad221ac891023da95529f0a53999a3d50d345193084569280c9c52c2d222cd234544b62a9191d5293366d2452c3c9193352cdc4ce5a8999b3f54a3c4993704749cbc8cbfd66464d111e49b16463148590b568ad628a944c94495522062e15f0b316ba90bd45488f24d8a2b48b23c66a4ce30d13e47b4427c8b5285f294bd14aad11e49c2e4222c8f0e652a4e1b1987894a7c4fd074f8871668f25d647aa0227da227d5a8106297d1643899c653ea51194585dd7cfe57d1e2947d4fc8c1170d919192a4c52869f9fe4a96bfdf6791fa21a6888ba05597accd5215b5d15d5455b0d3d58a0d154857c8ca8bfd8b2510f2cd5262bd60a1334a66e83a1f590a999a04688fe4fa0e1fe7f231513f9524952d62bfdf611e4e95333206205524be2b59103adade276672310e93095308b354a0680a2aff8ca0c1f6aac9c4aaa4c58389d2462a244a91fd1217caf27449c732be0e9524a868fb8090b1f72756a444fca97d89193a2412b1907faac9cc58390d27efb315198a887a5e8321d664bac92713a5f1f693a7c388a941b3454a44262869c4f64051931483d6d334195b3babc0adaea427d4e90d334c50ee33503839f40bf51262a4c9d9aad4c90344880a1a65224196a24c64ead489fe462cc45531389313d5253e94f59c9c39a665264f070ee40525328b368a0f3f18a3443995293bd468c66a218a6d10d32a449ba0a7d232829ce4a2cd9b2f10b2a64a8c9ea29e7ad758a0db191dd0786c3d26ab)))
(br 104
(k 9 15 0x13548c932b4528730e7274aaac0e2a535849a4493a964282ad4818f227c874b92707f93c841fd2783a4a4b68621e332f5592724f2113549e0e0e2a58ccbd6a0d69754a7412753aad4a122ab0fe38aaa1c65a82a5d5a2cc9725a4bd133892d3faad3a25420e6b4ba1f2d10f4b92705548939133faac3892735a947da1c24743435221c52752a9c25cfe4fd5293a4d6b290a9829052944eacdf611248a9c4ea0a4090e25ea72748c925979ad4a8f26e93a4d6a2269103a9b4894a83ecdc96bed224fd3b5913729d2223a914489f97c874ecd41226d2747d9787344e7e9312125b139f895878369194e9dc4ea1e5ea555c2c528f24bd13122793f5560439b49d55a9421d2e25e973589759ab63224ead13f5593f5694b137d84088159a1c1ad02a504b97a2623c9393c8c3f64e89bed6b010915687b4e893a447d4f84aab4a98289d13a8712a9f7d849d223f50e9f1222326f27e97cd50ead090d54793e90e9d4b88f25c9d21a9ba0e9126f050915392e44d3a811223ea4c1f6894e8914fc9ba332f4ba1d6abb)
(br 72
(k 9 15 0x5698b3740434dfe9bc34404895a90d5d98a1773f3fca78f64b9fd5afb13a4365224a86a5c4bbed7604b9fc8f9b93550e1f258586f1e42bca79194a2be0ed362852a52a70869e61e48d292a5f6bb05d94f417d95d2f452a0f0d69b1426e8f69852c953187c2ece950ad8084b49d761438a8a5224ad85c9494bd494a2a5dc365a0e30d0e254bd44950d54ca498a4a86aec1bd5a2b4af3c8ad294797ac2c2b4af2ba7aa4a86a94f2c58781fd5e93c1c49e0e26b274352380a16790714e8fa86886cb6b32909d7aa0221e6286892cb485c3cd6a55584dea2bb0d62f64e3e86b56c949487f2866b8ac3420f279a8ad2f62a8683c9fc9a9c52791c056a49452c3452bd41ea869747a9ad4a3d45496b0d49ca4528fa1fc52a3d124c55a0f247d34f94c43591ea57ac2c24e549b662919291e60e0df2d1e48714e3d51e6b52b15a72f21a7a8d3528929eb0324a7a92398c9c92ad53a16a5484ba47430ee569632be0ed353c341274349d5669bd65225ed32863e8774e95b0f8592515af54344b64a21f51869ea21b2956a5c41cad928388cb5186ad576194792d41855f434d450e3b2705f2be0e7f823cd6bd2b64ed380c842b58a10e4faec18b274f8ad43a168099443d5a4b50f54854aec7f8a8bb1fe024558a2ec56cfe166f7d87f0e74307f569eb272a449c86a6256cb4fb39c547da861ae4e27e1d64f4124efb3fc044fdf69bc2d564345383fa6576ad21a1fcab21d5b1542c8a8ab938478ff279193f7dc056b13)
(br 84
(k 9 16 0x43d2f1c497a7f2112e4a9bc98855a76433512e4cc9753882a5d3a8112f699218792f2430f8c84ba760a9302b663058a91925498c158aff1f63ecde0e27f314bb0569be0a69a9d320de69a9c41d3162aad2a262c5224454c54c66a9926221ebb90a0a7b0c22ee4241495989bd1e4bd0f0de8f20a9aca44165e879057a86b25e8f8c905989f70b038c36828c91982c552e34c974fcff2323146d7ac3c41c898793f2862265262c3d5643da624a8c86b98a530f4b9dc86a3225c2f5ea869e61e484a0a332f6991921e4c57af58298441cb58791531487cc5564a5074c5156991920a35bd5314bc9d267323a929ea0ee35a248f8c80d64d968974ec6425d3af51270d38886c66622ed022ecc52cf314a90b454810932255731899191eb2912e99855ccdea9d13a2661a5aaee42a5082ab49523e162b4950814792ad3538b321699c3c4166683082cc4e24c52aab4e80ff48d3130a7e0a8323c20f410ef3155a558aaf26220a879ac55a0a619288324e97262ab7a87f23df649455bd44b95682cc4504c298931449057aa4e524147d9231272d5461a710ad11e25d267186d041c4ab9688f1fc9fa9e6f7da0b318a84bbec4b55608987a5df73112e0f7314a92f2630f44c94598955584b1bc4fdf6814b8712ac38c14408971be630f49bd616cd)
(br 76
(k 9 16 0x1e45ab34938cd98bec5a898c9c9ba5ead82c949081fe7ead1f648d6a7166c342743cab64282897ab49bc350f191a62acd330869986424943093736c660a4c456a0a20e86ab56a0972255acd7d9fc5699a335f65461a710612255a5a921528974c444c750d2b50f195d88919a49e0b311313fab47d905989c4978579c64282c653b33166a19f61f6839fcd30d349e42415f62ec3cc9e2671aaa4a097a5cee83861569fc4b8ab25d260aafb10e9710eb55d9c61a12755c4c56c141fd5682b366329082ab50d464c234c55c4c50556156569fdf6cd0ad7fc16622d42b5fe1770d2b65f1921a1fd5afb2621bd5a558875ac4c7f855c9cff56a3305156839f60ab2ee6afb41662176fb0a8cfcfeab1513fad61acd38c544b5552d44bdf259c14408409fc4b67e6fb0bed5a4b49f8972ad9afb0953ba561bd5b059888f26252d7c559a6af20a57c6f6690f3704ba065a1d43b95b518293169cbc5848940905112cd98856d0e430f928872271709d4ee430f14a1cc874ba2a5466225c9d2f51e2ed672f8cc2c24cff5983f8e72f44d5669843e1b2f10f512a87121c8ac4d5a1a72f06139c4e625243e5497da335108cc56b2499274652b7fd049697a3093b3182b14559275a857c1da62f4ad8c8ad0ad3b94386c8cd3041e6b1948d5a2872386cbcf21fc8f2f50d07f57ab44fd23ae8732327f56aac9a8799fbee262b45d9c4869fc479664192e454b33155b1934c9a90d24ead44e7e7fbed0f01)
(k 8 12 0xb5216ad0ad4ddf6929253d5311563c9dc13e7d1cd7a619781e55afb2168aaacb5898972d45690b52bed9a3fc5594a282ab3ed5a34c970ada7aad6b271359383c9f4a5918558ab43a743990e59ab4a58c87329423e32870fa5294143c9d6b2f0fd378a59192f4d43fc8c9ad8d3f09e2f93e48c5696b353fc9d564d421d3a5694b3f7dc4c2f64e2944392607f7eaaa8124e4e975a893bfc21d6a4e95a4cc93d254b3f7db360289))))))
(br 103
(br 90
(k 9 14 0x15524444c7f42d02f90af21d0b15e4dd0f274cacc839f64896641d2644cfb5392ea9097549f21fa8716727898599c449aa60eb90898d6895492f4149d85856aa6a241c8121c97be4bd0ad35a26a94882cd3aad9081f64f0308922d4ebd14ea958c947e89d15e43ab532818991fa8b26e2964e8f25d522a24146b44af4a5a1e9390721d76b310e82c0d02166bd2b44b9264591e2b6a2a915a7eae64211ea914e47af447c0d631912732a56839277e821d0297091c9c479b532117072968752821d126d4bc742829aa050e4bab6061121ac2a8e236a1d331d3f42ec43abd32ad59844a4489853d19479672735a641cd4eb15ec041164650ea524c8c88ca0642975c92f44c83951569fc4565e25e43194c84591e4b9c44b8e661d05132aaac8a51164b9c6524cc9baec9fa5c9dc3ea321549192648b23c46516a758c340ad4991e23c9d2baee6e116a5116a91fe081569fd2222d3abb05995aa95da4e0e152295668b0fe1acb3338ad1f4b323a4c3993a1ad4a23273256a558a3e4e296ad22c1cc8e4651e59c9c9389d8cc0c023d44d27f15126b297da455a1fa8cbed3abb4394b48d3720a466467e8691664f11e6323249519a8a52246026ba586b4144722692a92aa899c951334a334b39c9c20a734486b4893514b9392d54c95190d658c35170f5390d23293849e467524c93a32a5979ac3e8e64ae4f0526a7e9354665e4d43ac64fd9b9374ac8085691e576793a1d2ed1)
(k 9 15 0x1191170d21e117278c822c8f8cc9e07050b144e7e162899dca787bec49d0f8c84b4d7252830d9792513681a1f0d24e87c6642224c32b424f197eae41bd8656b460a971074f92140cab89f2960f0d5883e60e9123227e1ab10ad27cb39387f3e4a5a4f212e4939559abd4c58382b493a969d59c863216283aa45c919589529f15b5493b48ea215a38aa60e99869e61e0814fac440936b924e22d669888b62aa60a1190f2ad90a641e53e10f909b4fd40ae41e52143e32a90f287a0a7d11997a0a2e49d2b6422b5f23f4b92b55331054c8e4213fadaa61e26c264815cc64878b61e51943ce22b51990aa65f0d4babc9aa1a345199389ac645ebd44e8814d53ed123215c77a8c366e1fcb912790871484919abd45e89956a6b1913a2e4911f53ed12769a9331633b8c9334dd3ba8c360e4bc87059a74bd8cc9c26cb15e84daa43cae64226d1315b1907ea1eb926d526f68cde0a4a5351523c9633f0e6488a91e61f2f065979351327c9a30b9fa1c24443e52a989854c14344a994c4c478775489f2a4913fac4ca0b943e6a2b4fe571fe8991cf22e47eacc7ec34588915693ad143cdc4f9223f8735489ad2c3455b334387f588ad2973512f39aa41fd0f9790d2f4ad99c64f3077d890a447c92f86ae413a714c91926c90bf5728b136819f22e61a8114a224f510f194c8f52027ac9d1924efd5ca7c0f2993e8f51519ba161e46b93ab522485054daf43e89bbf4939f49b5c8828f243cdc388f243cd51926c9bacf275689b136874eb452ebb))
(br 87
(br 131
(k 9 16 0x19a5ac345aa440f266c3556a909186b24264b38c9a66682d50e9895a34cfa99324cd3fc04484e21f5313f848e067f489922acc92cc3355664cc55249531207198a881b245596a8c9c49b03ec0d565a87d649fe0220c649f4484e29f0e2242c94da04952822ae4229b21156cd98aa6669d041a053e3d5524cd2a1033326c7f1024ab4cfa34ca90a9ad8c93f8c9998fc54a3226da681868ab34cc923248c95246a95589b2a495698a964cce62b115226d1921a94aa6422a5294a89121ab15a89b3e4455292c662a91224a64252d0e26d630d13243acd9221c9503e50e6d4c94a549624a9212555b311f24a9f4488a99092a2450e4c48158c35a6a72529389f205299a90d8c8b31f50da884fa4487ae44c53e59c9c9b0815cc652e1224b9f226a91869dc26d3a18c9b3e89b86a0421d32b30f59693a242990ee9186aa592122b908721ab1489dc80a6245cfa4d54b10e1dcce1a8113248aa4484b1aa92f98a1a102671fc8799a55a6bb1624884ce82950774e899cc5364cd2aa91524f9334aac5562a4b121c2a56291133388875c8a0a5a8748886a5a7114b86a1d629569852d4e999b458a6c369529d0da162a59de1a25ab154a4592c5)
(br 147
(k 9 14 0xc926a90c8cb0a945a992b30c95dae4c5193310c555a0a15a62cfcb327e2752d2b4aba9cc5930b0a9559925ac543ca0a2429f2a5a6131276427d64854aac98b4c54b258a19a5393a970a72c5a62b58aa520a64cc666256970c24e96262a94324ad2427753d5331102878815a92e25d92b3858d33262b2516221d5a4e84153aa96289d13a6291d3f562a52061fa4ed56432315a7ecc66620a58cae2b1914a2cca913197a0a6d6492109169cd469a94c95d812a915d94e970be4b94a3faac98a0690b4c489fa1fe063f566244b12b4fd54b26522c4a4858c0e9f230c95690290962a50a92554e11ea94ea5c2c55669993319989726b0f1030515281b4c9f8a8a0497598b198b2616f514e274fd3c99a14a6d205218c8484b1336466d18a4e8991223ca74cd0fe98ac6469f558ad2e4b10fe538919c4919f5628b0fe15b235389d2aab129e2e0ff2381a040e24792e9d4cacd6a48c1772381a044c95a6693158a7da60b1a09139ac8c29cda4ecc47ea5c5a8da29cc5569fa2b450e469fbf6428b15a4e8aa98b3536c0c21c1fe435d3e8977e89756acd9301)
(br 139
(k 9 16 0x56b244b592c5156314ad0ee56cc5930b0714a52a5a848a1da6252a9122d344c1c69669a1d922b643e86335fa4da5c52d5b488a9b089125d36c91229792a668a90974d95aa8a0429a5e9126695b3b4d7612a99aac4ab4c6995621f413cae421da6910a91e51e44c794590e44c36a1d22c96285aa628abfc5ccca5a853cada6a52565c8ab34cef2311e2668b9593614b2913648c54eec958c3454854ccd4e50c9b3f57685854a6685a743f4a94ce46b11235c92358b15562a4a70e254ac41c4a8aa4f2bb0913c8ae9532329562c504ccc59a295630b879314b51310e89a9c544e254a26bb08b23d312965e898988c2a5439130da8748b14ae952408a9988a957454cc54ab164bd426295242a908f2965e90b254e14ea525d310f24765e274ad90d4576534a88954b9028f2cc5454d87cc440a63130975695b534ad5383d94ea93253b218584a92354887649853162840c8cada1611f3311f0b40a945354a42d332fcc56319091a1a42668c54d489a426687758c8d562429718a5992eb914a36902b18c80ca8158da485936b95a85da449721c2469a50e4698c844bb3410a48a6277919230fa3699b3140ac5a613b311a76707ea95161c45398c9b4088f204831315a869fa2958a5d83b98c9b3153a7915a5a8da135a5a9cc6294977e852a2ca5acd8a69a1c459025c8fd2746d3bac59301)
(k 8 15 0x94931adb150b1312466494b0d588ad494295930d26a1f4ad276427c856c85ea14a7986d45761ea8ca63353e4648f22952a2a323295630d6282a4b390c6616772661214e9dcb38587e8e2f52a27ec35195da5c898974a815b4385c94f505292e952ce1719908192c597a66f57c84ba44998ad94b249507722d92b186a9c53a1a326322c4790b191b4c91a62c91a62c593250ee5397221d924356319192828a98c848da6b186d458a48cd31579aa071910e324649fc26d9229632b1ab848d2cb553c362a26a276435708729e1a59ad443859c664229c3b9fc52d0ec526e1ac90913b915485234fb4e02ff))))
(br 127
(k 9 15 0x3443449b90c34329362a49d6891259c945c859c361f1905497a89112b3928c92d441566fb6886891259af6332716a2c493a6e98c8633171a28c9193461a464d1829311f42f6631926f0d6985ca3252512244464be7968c9c5c87948c1df69f16626a34e42b9839074dc7d8b1225a69f07d648a569c0c6496ab39283f62e814863213248c1c41d6241d4ad320e598a541d02b586858becc92d441d9249d197da75a2871522a5a217a8917a657d90d20a26eb341d0ed15a88cc844c5074eb4592a714e4145899282d46060915389f2cc9143bed05232928a91664392b0d98b240d69f21df6648b32f43faa60b515d852c34529254c50d10f9bd6d528f0b191a0a2a45ea1ab1988bb414872a49126e818774c4a586ac6b69f69b142c63224e2c4a93fbed9a4350715afb20e2f64a8cc9c4650f035a88c8589fc5398a9186b242c64a2c6322968786ad41624d50f079f83f92298cd42c53e16ab343cfe4efb5d881a1ab5294818458da9b86ac45e92754a3c3ec43cc5764bd053355249d193ed0d58a7da71507f2f64e21c839fc24d0e246d1297211f68723ab115a409cd4e2f47da0ed110e66accff275a81965ea71665e848a7c8768c9c46696408819390d3ec8694b8ba0483b448c9277dacd0e107409a28753ad493ace48d3109da6a062e8696610e4da75a2c95d8b505da6e2e86ac417b275aa3c48532668cd5e8cd56915435210ef232462ee63172432758a7da701)
(br 131
(br 79
(k 7 12 0x30d152c4c5152809622643e855642194ad1f6932791ac4fe1fc99aa5154052e263352a5332c61ecd1223083ed44ee1f4464bf0d5c9253d44a53b2117ad193891068c9d226b12295099d243fb464eb1040cd6663f893cd52211999a053568a1c8c9192f9194387d1229d2f499b464e797d81fc96a450f9d90f3517243c6421e909f43eb353243d21335723ec5edb5222e49d25a91266bd68c9d2ebb)
(k 9 16 0x127488be4cc43a449f2f10e7f0f9344ba899353452a90c3c204952a49d153210be1f43ecc454c34d121ac527a465e2a468a743b8c6910c5489354ea561e152991f248487869a2910f624286a44a259a54fec91233ee5e3ec7c97a54d4c43a2cd13f8484b33ed172f1525e9a2599fe4e22657e427f0bd3ea1a1fc87598911168115259d45f72f5d824297d4502731bc869a24a642435628b0d194ace1eb505d9fd0f21b290fe5499243c529bd22c54a89898b1712a2ec1fc6f4ab14a987f4aca5230d16a3ed3114940c357662be42a66b49c6f4886f4d8499024f18a6f39aa65e11610f86ca522ad102b50952b5321fcadc3d22bb21a1364caeea221b0f94aa642202988fb211024c4c597c5c458c6af881136a9296a9a9aa48a25aa2e5e4c4adcbd371173387c3562d31293f864cbe2a0b38a89ab44b3809fc5293a29da22a46493b5492d93b46522e49ac35198a94117a5d1165e9a26b07f4650eb380cbc3e9518686b6887d3453a434544fe1cd525564ed194852424c9f4b939271c5662447135cbd3f0c96897a21d667f80c856a08b5697b210955697a7f08b56864a5458d2749aa6521728b2f4a28daa98acbda624287aa44097a21f313ed533312f448fe2e43faa4e3150b32f4b9919a70166895484cd1225aa1d27242488bd5a840c849564a6c4097a5985aa5a64a1da2102b58c83f24c2f88b2cd0f1907d3eda259c9ce2244c90f9486c7310951dd925c840d6e6a8cc353645cb1a2c40d14388fa2f45cc34f25450321245a72f1210fa86cbe06264fb096a1d26d117a2428768ad67e24ccd10264a1d667f2a29984a52a66cd5199d859a5321102d193c3d7697))
(br 135
(k 9 14 0x2c4628b186ca43d552435622b48903f9ec98a255aa92e486ac652cd1222627dc640c2a53355a3bc356224ea908948a550508cc5d4ab162b4c414d31ea92a1a792f8a98988c88969cec9ac4c3ba966e8b8a53442cca51133592a3214b517a9a279232485ead393aec3d62e5e8569eb3f1eb17548c32d5a243492921869a2b521acd948f5121929218cad47c9022aab34fe622253128721928112bd54cc45c87f1d498a249d59a05eacd858929334fdeb0b21a68bf417b258590d346663e4d1436ee5f2420fe1227f90d445c99afd8682961b218ccec254cd7a891928cd9884ac662e42cf546642544649d481135205725e94325b3148a7da3275da5c24459b0c733784661a68ac5924152e29489be4314a9898d1829bc4864a4be1a689191224cc36763464e9703bc864a2ccf962917486327a8a50a935a649987744d8a918687ea1a9110248a75a21eaa6863969338698a9124268a752ac95d87cbec488ad90c9449e2e3264245d63190ad948a92042992956a44d658c34a88a515956d5186a449693b456a06d98aa43d5254892998a55171275687d2b54a2b4a58c9eb21102548f52b44a6c66b489299093b1b43d4ad48a952a4c5191223994aad58c34204649029586890aecc57abe5a6a7)
(k 8 12 0x90a5c52e5e4552380a321a24da1a43632a5cbd2e1a3131625588aa2c9797c0447825d1f5580c664eb509b909199788cc848c8df131029b889294f95bcde4652f2f5a91321c52a2a5be2634501909bc5be6e5bcde49c86a6d2f2f64aec13136b25350b5aa9fa8180895484de29aa1a953114ac515216a8712e81648428da5aa956215aa525664ca5230d97b4c2c5198192e2e50107d91ac44e844bf6029766824266c8deb2710f195d852aec98a4617c7e95b5152ac429562c515231522137230ad4648730a95630d0bd2b6422b59a4c48109b3ba4f2358c05a69f))))))))
(br 103
(br 125
(br 99
(k 9 16 0x8cb44b31a2a92524362a8cab456898c556620c7353c4c41c652261a534448e30d8c90d21b195988694a8b11d4891945a9d8a42cc514ed3036a9e1b19568399528f23a20e327ea5da2b111d56b34548a9568a71154c9a216d52b3898fd22b1921a32aa434e1a22c6d2a452a5e32a70651e61625e320e69769ab445848a0d4e29d52c513a549194bb456229486a4aa91323c92e205513f84b9c4815489785ab59a2944792e4651d43aa4c50b11e4cd528c3162a511a3f4f2870929951e4688d44b3552b3046922a98288328ed31a6294ff8ca5d62a7a49dc44a6e828d34643fd2e5490d464e68958820a6699662a92042eca9898204b6a966a242a632334a944ac56633466a24898d2a90fe54a0a42c9fa1ea98984cc2c47aa59a812169292582887a626989a4451cb695a1a2bb374fe161b47315da3a6e97245a6b1568828d2910a982b040ee39a454e14a875987324506245151cc3c8b6a545ac58a0894bad42698aad2949da1e43c9aa913e56953050f24084b9345f1fa833988b52ac42ec732453b9f89da1c9f13e8387c4da32d0a9225863987d8287d147448a6d1e327358835a343ca7c549228f1221e6328304b984815489bd45230512e29a969e4e625e161251ce8e7fa5da6b1568106732453e29e8c9cd16b162af42cc60a9c1764fce72548ab60a2b49b8831ce8ea709d68acc489a2bb8991311323d02ad668b32ec3165a316522ee32792529294720632496ba4a52528f1928f133999a8324a7e839a9e1621a1554f478ca5d62f5)
(br 105
(k 9 16 0xc560a4cf516a609494b563370bb2d4c54385aa9cad3165f351722e4a08771b52d48b150e2e4ad08749b165e0c240ae59a163251871913e538ab9dd86ad0c120a914993e495074dd3630c8296291538a712671151abc74a08a558cb50ec514e2af2f4388723b2f29e43c142d65e60b3526b995aa40e2b52aec5548871c443ad434926ad07949899aae8724e82c52827a94a4a541071a0aa52616755c791766693133a0bd502b913653854ae44d8baa74989b29cc518a2148b539754ac19789d952ad07aa05363d52e07526671a0aa49593397a0526b96681dd5a9f1573b97297094cde5a41d371ff573ba6c22d4a4dc548b5465173bac84bd64ee22444a0e2d55795d650aa758c343d50508943922b51057ab054e12655d2f86aa58a2634509ba684da061b2f28f05334978814154ef510d14e4ba341e96a3ea1c4696a5d9792b10e4dcbe0a4ad1566a4d72f9035a4c9b20a9f0912a536b1629370f227c9b54922184914bcbc495230513e137a9bfc98a4a4de56914bac55a41411c8f54a4c116cd9b8b116298b360e9b08f929052c6328d845232f5959337f88091b49512cd24a26d3b95ac66e0fd8ca04408ba618e7471373597a5d72bd)
(br 93
(k 9 15 0x6083bd1d3f2667ecdd630d226f918244d2224b3f4cd62bd10e4d9263b8879dc9fa1e43d024fd228754848c95f20e220b2544d22f97a81bd229b048cde7e8f10f5489b589052268d1e5227720226d620d63bc950148a5d7aad1363f51626697a6df219d0721d5241c43aa4336670d0cd99a0ef9102297074f89b7c8fd0eb37297071fa8754d252626a9f15a469222464af97aae444e1e080ad6932f2923f9495acfc4ca5a7ac3d0e2a4b11364b552412264b42361ef543a648c9360878691aa919a3eac4fe21d6b49a393121ab119a2e4a9a28b121aa93f90b545015a951405fb490794c962bd9b94b147878a8d248796b35a5a1ccd06699692b183acc10f338c9059193f1525a84f4ed1e26182588935a9f44d8b58284dcbc9bc16362d63226e9f28aa9136912d6268d065548654889bd2d6b1d03ba6e26475139b81d4eea90ee49a34b516a9797bf6922a4b10c321cca2d4a926c892c69230c56a1c9bb69341dc8726d161fa85a1cc387cdc5a8794e89b5897c4d44d8ef0b9bc4e5a048a3652b925221d3751e269d25a948fd91ac5ea20e4bd2446d1d9aa173716a48891274be0799aa7d8625d372f12e2f897a490b3f444a6e6f0511e4f92e2049ba32754dac426e6e234b2a6c4da449bbf50f3bc4d7ad1)
(br 102
(k 8 14 0xfd9f8ee9710721c7905b38a5e668b10799898a56a4a4b334baf44987f4d92e1c424c9b398fe817c90f26c2a32543a4c9754ab42d55a2ae8799c8da6687a1d521f24cd3f55e5e6092f3053f7a9075ea2d361eafd102205ea9b26aa8a368abe41fb494091d4ad15389574cc9996b513f512a91317e881262a0829ccea2895485350291ccc5c6674706f214810a68d999237e83d24b7136cfc1948d399012c4da46c9a9fb3340cbd36bd4bae40ae6d5c88358871194b53f55226c404b94d953572d4526ca1373780bf42ae935499e3616244a743f90e27489234ee4951d49aa61eb3)
(k 9 14 0x2c519136619630d0c30ee9b11256e1a878d8b130c8ca1e1eb308b9893f25e43a0a8b25e89c3d264c57ab91264d85e926589d6360e6439c4912c5160cb2f44cb187b1458843ccd162ae67149a39de362e41c50ec310eb38787709b2d30c9dae52ed104652e4b438c6516b186843c34917c843a4c49c64438459a5630d5490107d45847c64e6b15e82a65f514047c93f4360243422d4e4ba34fd4090d3f48e9fa9154a4d7212ea904b94ea948cb42061a245f21cca8a1c92925a893fb0a45529356886a142a50d2b4b93c852ea2545528aa4c86a150e8110e1e442a1e370159845906850fa39af451d572f636215138784a61e8543acc43841972671e433c143f9528799852c59aa6ae678da4c2327ea0c692a27ea141076711e664dd671ff19a5a4d0e2935125afd1fe5ec660a23c13b34a1f2d0e6bd8c8969cdfa8358a5da2b5046a2cf90dea94987ebd53e13e7ca0c3d53e7c8fd549ac7cc152e226a521ea907f22e6e83a7d8a1193146b5283ba35529325214a7f22e6e1870f83a7c9d8a982a5da22c41634955cee2a66f1b099a7e346aea52a4ba2e60a10d3bcfd628b0549f2b92ea0a46459e670d58a5d360b597d2497d5c97be4869334be929889d8caf47c89330c4b5eb1386c3c1eabd828215eb0d1fabd5890d8790f25a7e9747c97b0532886bf41f57b195aa2c7c9523f57a0818c845d1d497ec3485be44da1652632225497eaf4ba02ea26327aaf4f9828388fd44c348c844ccd36225fabd58a5d4ec1)))))
(br 104
(br 90
(br 89
(k 8 14 0x9ba4c29e569bc1427c932023393517a81c64b2a032783d2cf24ae0a1275ea7c41d7663a4e2617b131015ecdc9399d467d11e0d682a2d4e524a592741d528b26e1e64e83aed262468b23e06b9276297032a84284d34a2e8e126c78984350b0f40c819134993542e5a87b1c44e4641e968e895c4e5b2735842e5a42cdc44d37a693744c4ecae5a1a63b2751a942ed4608ba3934ff5482a50141e969ba2c29c54936564a62680a8c1fa3e91b13a4a0ebb276ad93b8990d4b60f0f42854a2c54b1c54aed2649d0b27e2930b23437aa65705464859018cd2e0687)
(k 9 15 0x556170343a8c4988d42d0a81bdcc70e24ec484479d8931a50f4702427523d1e06ff8ca5c42c9aa172b9694b9d89327ca32c87ba4c51af43fd7a28cf79da5c853e89328c4f94f4ed4685162439fe46490bf4589469087f1a5ef519da5e1b3712607bcb512a324e1a0fd428bd93a8c939ee930bd24e6a1fa93a8c91a7e92bb3e82cf4943aa49f09aaf64e215eea323653567939672772d03ecd6cf4b7b9272a58e933584fd0a3390ea312508d358fb353f526256a327d0af7126c741c4c2968321452d273eaf53e40c2e5ee2e4ad0b6459f64e15f7b97c478183ebde9649c8c8911cd5b0306940d5a3dd3f4b35a342b641c0d5a22d4b3e9fc5c8439ee39ab4d6a9498b913e7d07f4993a1f53e5f09122c9aa1d524f9ad77071762ecca42cf65292249cff4ec7b18e96a92bb498911770d4289f24ea3232bb25c12f015da457a31d370f79da5d270a307a5953b8c96e4e2526d0daa52e552932da968a33de1a8524e2452ebd146a38ff4b84b5070b7b85b23254a4d8e24ca3a4a5969280a8e4f03958732a4bb2145d81ace7216394b2ed271fc5caa5ee9324e0fa9f5daf42ec6b978739092d9392914ab148d4b5494b2c6330383a3c89a561174b42c93caeaa25ca98687329a8b1528588b25e3249ece6b095a5c8e9fa8b589194ad47551fa07158947193f52e22d530d9d91312b358a322eda1172128eaa8d12b4792baacb49b86b89bf48d87b26e8b878adc3d4621ea93f65a16243a2c7b1aca3abc350a29ac728c4a4b241d2b3490e49d374ad475518e8f097a593b44d2b63831e274d15795c86362cf4b10f2b939ac1cc6946cd6439470d49885a021ae3228e1a42c3591f191630dad89ca329ac3d27899cd7aa7))
(br 130
(k 9 12 0x7baf493b04494dea90a94982a58e60a4c60af63243d4f216c77aa9c08746c955225e93c642a51b255d8792c481ab44391a49a4aa963acc26d625984daa448b1d8a5e854b1c236a2bb182628c715a46aecc5a4a4c608792cc46a6d76bd8c8912c485898c9d3662b042f64e8587d23444af536bb7acdc9393612e9b5e85ec9d036286924c6290a49a6c6297249c494de8759c0d52081a1d1a21d8aa310e2a527518bd7b8bd4ba6c315162a4bd518bd4ba9d821fe1ea49d26c548a9c3cacc1f51e1ea81b150649d2eb1031506a329e3168e8f25e06ad043a3e0621d26a963cac18a933aa1e25ac509b9ba4e2154ebd5189f2a4a71ea5e887cc449b151aa3608bd12759cb42f53626d5a27e9bd252d549bc167274dd2629b6726f4991843a6c56949549dc7a9455e8a3a4ace8e8d5d846aa4236625998b2d11af50a713753a458a1b48d0b31ae927554a4d8f13)
(br 135
(k 9 13 0x13e464c542d4ac106916e764ed62c7085b165a216c17a85f5e87e98ab10fd4bb048693ebd9da8c25d8221b3b08d3589758bd58e11a2a48d86cec852f44698af55184bb041ec839d9212c5eac72764297a23498c2cc57aa8e6ea710e087adbd5462955b11a16e324366f3b24a236b6f56381dc87adc649697b370b94dc8243a3576b317a234c5618c354852845b0c5c90f4b4f94e8360854d1497962f508b3dd1a1eead2c5073b638a91725ea7c438fa59a741dc9b9733b548774e8f74bc9d9dc6b4f85ccec8759a3577070bb0f6b34e8c70b3968b3cd57abb4f92d1667b2443e966bd5189db0cc513b628b314eb114ebd7ea8c3f4f54b4bd4f94b5391917b4b51b047a91913afd14ec59db1d062f461966a915220c6b4fb047a82a4d6a79db1c21c2458af731ca79d95b7a84729cf75ea8c2a44b4f563a8c7aa7cd62a49d2beb395f56d67919029f3b8a9877adaca4128f0759aed1b13)
(br 140
(k 9 15 0xb12f44997a43852cdc1cd02bd51895a94a381b048187340d5a1273916243c0d3ac714b2cb275e9030d63b94ec3083d2c8728e06b35483ba94a914a54a4c418ee35a7c899334591322e4e9b0bd40d0649d36a3608a310e1372121e8e28c7ed9e4eb3052d524e9de8e59c5eace4f130bd4f84ecb451af53625a691721ba4c5193a3caf5661fb132a3212934b3bcdc3fcf213b5c96cbd4f8398d2933fd5230c874ec1d760d249cdc5364629d2616c832ce076715248ca38ff91d6d662a4bf96641c0c54a06ff49e56246bb838931dc870eec31a66f2111e59861a9c54586a913abb3b896a94d205d9da95272f15b968a79d95b1cc53ced271363a3460962518c3276b125e6b638a30f6b11023a8bd2c4d29b18e8317a2f5363b9f42ec2c4d2c79d8b1968588f2bb5ea3c4d8bb26cf220d0e29c8326d4655c3bd452d2f5630d9b8a52e41a55a2b4a92c51e25a1473b869a54ec710e1f546538bd4d9034b4bd35b065697)
(k 9 14 0x9b1078186b7b8a7458908b70359aa4959361a62653913137370d2a712b4d8349ac9b89bdd7a49d0359a8c116359ef0744d4a2266b5490744c44c9dcacd6f74f87726e93c851318a2f62695bdd360f789a0c7ba4e9b51b041526940d468d895a26a30a590a2640d3b51accb6146b345b1c5197228cd225e436422f5497bcdd3626f2128c908939a547495992f48439bdc2e65e3fe4249c737ba3c90922568914f9ac34a5e90ace0e24e7ba7c43567549314e93f3dd3e770b3bdc9e3dd3e1d53f13b9894d3f6ce12331a4bdcee9b1724d8a934ace26bb0c786886b04c79183494ea93dc7bbfc4fd4611a236da9aaf5ee9b26a29d521a46b4fd3623ca79382da6cbd7bcb65614ea30b15387eac51e8b1ee1ef3b7ea0cadaec1dc69524f55d90d234f70d2a36081bc6346a8c4d4a218c771f51af75e87e9a41e5763d5fa7758a6c4d8b1958b11254da4ef7478f798858a94c31dc95a9c83008ba3db4dab12f5ee9b86cb66e97)))))
(br 98
(br 105
(k 9 15 0x5492758af422a93ac4f75ec04182589532f439ef0d122609521330b2370124e24582f5639f211621c7154845a94856088b2156206b3889b43aa42a50e42b0442ac6b72f86a9c4b552304b12a58e136a32e428d36a90a94dac57a126c70852e49aa453613691518a9aba9b58af6024bca33e424ea3488a560b1c3c891a4546bd7a84dae44594e2354620c45a6d4ac113e528855387925a5e93d36b110e4595b4ed1e14e45a8c589ef334daa61b370b16382248758cb5522e482aa44dac57a2c421d62c7162bd80887415ea10ac1244a52a4808c20c2c74884198539608c11831954a8c5e93e21d8e3b83bb1d0d2a4855384f0a59697aa94dac41deae3065a7a87723d7b4b9b82460260a8c5497ab102349137af57305182588a9aa94aa706ba58b914e912a60a1a421ca554c65468f93860a4caf15258af49b8932bd0e162a74dd462bc8710e9b1524a50aa7ab8af21d8f0d0bd4c8bd1b572488a729582f59784b6728a90aa327c7714a5c8ad2e6028f26225aa09b4795898227c50516368b942922bd80a6def2b1525785788b434244c1accae5aa94389321c2f5224994a25624696935484b4f548b1d4e6b1825492d0a560922f553a2c2bdf2548915ea6e5e264912941ac7b47916a9048aa65a4049aa457a9b7b821e56a710d53a2c0db2d8691526ea95ea6d6307)
(k 9 14 0x133015ea8c898f79590781907137135e8b310726cb33ccbc16d7a59c4c5ebdd72af1462f5318991348b1c9593620663d747bcd60e3dc4d8d63de77351ef4915ec7898a52bc57a6d130c74dd064da8e1ac125e2f62606959a8c59c4d8e5249ba0f3515e51a26c740c4dd264d95e51c3582162bd06d288c23c83cc34bd58abc9a8b12bc15e8b296aea3868a32be06c1034947818794057aa30b65ec4c874c87a95e81a8d8206d25ab46b4dc9bc8c40cf24ed1540d462f54e5250d2f533470a79da56ff58b1d0719048af54614645a770d60858bd53b63858af5350b15e9f2244b163bd45191631ca910ac118eb118e46a8eb70d5383cabc434f53cb1c17b193d53243552a32327a952294adcb40f287adc34f563ac56624435b1c52d16c10b945bdc22d8e24ca5acc86922435728b579e60e09335aa458922244d649b1c21d465792631d62b30bd518b317a91578b3166990f535a458e25a6b18e7ca1a9360a3427cb32f54621cf7578f54d4f96086092251d23123353084c93e5e94eb1244e73b63a0e270f01e57aaf20617a8f3cb1d6217ab12e463cdc4dd2ba0895af6626f54857cad0360848a2d0b2cc40d222f5632b2565389158b1c31c44cae5a0c79ba0c639f2a74eb05ea2f426d0f2d8a726d7a3e526a91f2c11f25994e1369f0914daa42354e24536bd07154ace4e2a458922bd152b3a3abc439262358225a5ea3c91a0d6206f5e86fa4ab435bd45e9477aa0c1eaa72a4d69348b1e2705))
(br 89
(br 90
(k 9 13 0x33a923f51990a4c4668e27c939388d53abc21ccd408af40ce249c544fe81087818a59ed5e7119a21cd221e0649aa55a2ec2bcf243d2c8ac4c5489ad2d5e21e067115a54c863220671204a6a3a7915e2bcb62044d50e714588d0e2875dcbc0f62da355f1324a126a4a2cbb296afa6a3b211514094b54b3573071525c8b930c8717654c4c51b35122b4b915f1919a3ebf440d0e2a4bb8986940d4614181aa4fd66a245c85c94e89d055229d2f8cc548d976495198795e214af519231523fcdd9b51408852bd03021d534142843d060651c9957cbc9d95f130a0c0d52cd3883ac647e9038cae495a0e464428d24990f5b3a858676819c6524ad37524878931a66f3ba8aa6430d11d4de4e42c8190e57a3491a9649d2311db3d2d5e71958bd15e7120652d5e8d8388e9fa474fd38abc1ed5ebd8c8a594b43c0c4685b9387921e329187b21e96af5692729d0712b2431941d160cf075da4c93a32505192334b83c0c19a8d48c49ca746d2e5648c1be6b4b8391d40d3548632af5c87d21a56d492aea4cddfaa510d24f4952b34338a48d727978c72ee262ed0e66a4cbd13b4d60e14a6b9794649d9a4d48ea0ea3c6485a6b4b43c0d1301)
(br 130
(k 6 9 0x87b343f692bb08d988938b69348d4738902af24e2630f66885a4ecd11329e4e9d4088d2ec40a42cd5c8899fd0f2ecc71235d98f4920d62f5)
(br 135
(k 8 13 0x3b97acd2ecb0a32af165a590e52c52e27191518cae4f21193c962235533b638a90bd44acb352624c66b3b6689909d2b52d2f627192e43e5122a490d555a8ca4a51d5126b3b5ca35770710a5e838830d6d1a9911a3cae55e23608d57986b61c5391fa20e324698676990777eac58e4d41dc932f66e172932f4afadc640de874c87741d728d5d8b91725895b44bf59a4ecb915a276c751ec31312150434a43519dcdc24cce2249363836a4c52a64ee2247743849b1c56a1c135327757d6c4395e10e57d6c5dc1e42224438ee57ab6268d54c3449e269883ca74ada16cd4095b01beca8da588dada16af147898a3a360e14789ab68d43aed3210e8d11a79035c851abb335720bb4cd6c66a0d62f5)
(k 9 17 0x9396c938ae3f4eebb2269098e1212dab55e206cd08996d5ead5483cabcbb0494b7514a55e81b3573071218190725655e0f2144d5e41cfd44c26e6e2e60f215d92115e5dc4c294af90a26a9638bb4bc63c0c6394aa951c3449e629089b28e8b5791324e83c8576242af242bb5cbd44354b1fb130b649c854d92b41d17211164da8c13583a4c97a6cf2b95789a9fb3706915ece2bc7a95c24d2627270fe0d69990c1d761165d90757ae59b0112717b37297075d880c9c2f66e5240f637a8e02bd1ea34c864e4bd134860e1bd0ebb1165d9214be1ac720244d0183897a2690a1a5b045cd6db4ba39217f846d364554b2d9dc2f8e251e028b9190149ca5c1c0f301a5901898adc0c4b4b256984bb90d1cdeaf4c92710e52e266d06f3a9210b6a5c1d26790aa1028696c93a8e83a6f213caed7248490d2c2dab489b1ca5857a069252d2390aec92c0c9b8c32be5e29ca8cde430d090a4d7621b21819134855eb954851e261026d1850e3cabc4e515107404f3034c8309a4f507d9d91f0358b1d0719))))
(br 92
(br 131
(k 9 14 0x5490d4fb04cd2bc6684c59abd4355e9b07d4355e4c429aa5ee4847d15f3166a2c4f99a28b493d6424cd21868504b690a3e06bb1036083caf50322a909525ecc40db214689322c9b3cc355e4cc99aa5032670d0a940d1e86c85771908d668930794f9c42f50d3da355e24c66a26434f27b548869e47b8f28d11ac114e2c9210a67986aa51626a9f2a48c9530d152458f54f860ca551484f92ba4eea30d3ba35770f1264960629a93206958a68b9384188d49a7e6a54923081a599b350791766a932966682ea4e4ef907b90e81498711ecbb4fc0cfa2a42ecf74f8bb3dd5293066cd4e21b44d6028aa051a50444a2b4b54a3303478a72ec29d1a8b176a90bb909ee930f7a0c0c1ef514688b8cabe1ab510e948cd25ea3a835d909418a87c97b475264a2bc2be5e8d2b448536cd12249936bd9a8a705d9799aaf0b13349157879256a0bdc8749c0c19a7b57af4fa3340a695a350e7b84d926ad053579513ba364211aaf66aa42147ba4c4852fa8a52af468af66be41ed2b57921122b11524590acd4daf6620a5a1d213dccd549253dccd7cd24f519a5485b1ec90a5ebb5694b031522a52f2d2a0bdccd4daf51e24c3dd4a498b153a2c1deb61de6e22c8f24e5e23c9322e66bb0c19a843a4cc32bea204f909ee43a4c49abe832b19a2f4a4a065e3d44ad02af36866c8c98caeae4ac206932f232468773ccdc4acef419087a82e9e55e4ad0a8110a5055ea915242af47a97a8b99a6e1ad3)
(br 137
(k 8 12 0x7ea6d7a30552f7098af50d4dabc3b8909dd524faec46d82153471372720d5e48490aa5771907ea4cbd548910fda39ea51d2737be57607ecfe62a90fd988fd3ebe42173f49e62bd57c145393e0bd3d51a9f668bd0f73b94e935484351a27dea775d8548ea94a828d244469ec21a8d3da9c469fa2361a5e87b21cf74fa0d5f0f1764794e3f431831d264e7ebe43f5ee11990c9cf7b283062b271faf7a4a7c43d4e1adee1fa66c86ca1234114e4564e5d9ee81a4aa52621a871fa85bdc858c686a9d5eb5)
(k 9 16 0x1a6774644295e9b15d468b534e3a2d59b2b1ee5d92e12146b044ba42cd1215dc649b819b259dcde4225d273de56b549891a332b57a7c334af46a3215e873dc42ece9724e7b8630da8d4ba3d6a10e7b8f73b9f46b127102f756a3da70323213f4ad2e9b6687ea5c4b95f2b1ee8f09198937909374ad9a11f2b7ba6da6bd097abe3222c77266f76981de4258a5c4d962af0b14b8832c420c979090e58d6d5f192d449897608974855248456a3287232b157c3c5888b0ba93136af0d62bd375b97b4d4e34c4b8d34794e890c13352e2667e93c8b69a6c46d2e5d9a62a4d329225ca92eea31926e423f4a934c9b668d313e8326dee93182669ee3361e11990b04cd3dd2e4648cc84fd43d762c4f743c3fd1a3dd29a0875a8c848d9217bd242c54e3dccd4dd5da6771ee26d9a121359069711a4cc3ac855220475459333f50a9b69af66e1363358297077609212a52f031362c4b6236420f29b25e8dababc40d821b49712e25c831e6af2f1034186f4bc855f190a7ab88b25cf749841a1cf725e063dc9710ea757ad41628524eae242975e88192657a1c90a5cb2a9c4d52e528790dd654a5362d4af2528553d5e5e0813bcec40cc1aa899aa68293262506ca9b7bb4e570d09b43cb22469b242588972c52f8ccae1a3f50d1fa4652186a5d056084853e86cdd7622cbb2428691e97093a7caf8288f4bcac9588b11258af4abcad2e48457844be4bd2052f2b82a6d9a06b53df206badcbe1aa719a13647cbd21335f21facd12e66a3d7a14e4b9375b334adaa222e532186cdc2f460aaacd4d849d0325e428d2b43e536cd12e25d36bd359032068d12ead13626d2ebd1211026d4bd36cd47830a5ccd2ae506432f86cada6f5)))
(br 86
(br 131
(k 9 14 0x44cb19db1c18e669ec639ad3e1ed5e31cbd1ac775d848abc4fb3446676c741c3c6183d93699041937235ea4453aa55e1065b08129d52489ac9ba567b9ed8e2644dd4b23c619ad02a915213c631dd7a0c28f1de0663c8c7a8a8a42a92a2913bc3d768d2064058e0e223e0303121406065790391a7c334f6485760e30d4190147b1d3211f032bd222ec9f11ec714e69073468fe932323e8f9aaa1aaf09d4566a11f494964e21d218c83c9766b11a3fa3e03034084fb0c47aec4897620492a4421d764f9c4d7030e62064796d0e14b399ae422ce819ad229354ad419a8f8197a0b535b0caf0c33351ebb15e5d8f2bd03babe56c74c8831ec1ccadcbdea6b047c9e021acc21dc1e6928908d90c0576bd24a3dc7925ebb3e87b0817ba5ebb4785ae9aa2a825f2d44954940642a5a3c97aecd703488909dc46922af04b6432518e90d24e62a34925b254899a8f091256c335a9c4355e5e92d2f5ee13143502af6688154455423c35027515f2990a6d5214940d22bd18ea706d1e4ee122bb5ea6d62d3)
(k 9 13 0x31c5eaec8329d2b0a0a457a9b1362265b26d5e40c26e6e89af5768d0bd5d881a3c8184baf4af40e568363c644f90d5791911248a5cf731c369324888d40a3e06b51273dd7a31d4e0669760f29b4bac4ef0d31c1ac47bdd320da9b588632ec8f48af66e1dcaf12e6692657a7c4b95ec718e297291e5ee3dcee14793c84cd3dd1f030977b94628c975886323d22bd95b4c2450623452cef4749e26538914d841c4c44d0258c144d93e2c656976689b92943d0d899dc244909e42350548a6e6e0ee790ae3ba3626bd5d8859769109189889c2d1e879e41771329d228d122448b128c6b958910f6b153a5c4dd134ae0a26b3744e1e11e39a0608f90a1a6125697ac8972768eb18ca0d8e09ac9d8ea33340c24fcdd2b9087727cbd3c92b40d9a990185469788f90cdc1866e3ba4e20d0120a894bcad7a0d75b06993a5e2b66b90cdc8284b97927518a8913270c281d3cd72b63a45a6f5))
(k 9 15 0x9b90566af42f52e1023eaf40eb232257a0895e91723868772668b246bd95a5d9ab10b10cd9ba8c2266f27828b13e44cd630d091cc444c3562bd102274506669fc35624354a10d40912b15ecad2ec112382923416ae33513a3823c14aac4e4e102c117a1e4aba327186ac52e3360eaf20a2f68e4142649146af64e09d236627ec8c226992452146a7c1dd630d04c64691468910eab1091d250d58a252ebd9b90d1332183aec57827d332141d7624e4cd019ba8c8390db2a958209966d1c8284db39019889128d1f272422259a54448c05473719b075eb4c4657a43458af55e146bd1fa8689b464fd5ea5d822c4bd4ac9583ec652630d2b5ea5d8e474fd2369f2370d0fd23a7ea46422261a1f4911ac8dc4d2163a4c2444ad16b163a1aaf11942cfa21426a938988b319f58222c7311b42ce71344af56a146c724244ad49589b9f58e24e1a1327724e42c107d2bd8e12e7723695a161ab169825e1ab1162bd1320a346a657a12b4bc344baf562af0812257a42c262a35e9162c497962af2aea386c645e919909f21475b22e1b0f41887d6c879dc85be43593626ca5a1efd3b84dc8c409131921b0f0894dcdcc6bd2167e8fa52858ccd368b15718d7a28c505633386831af64f2b4bb04609222273b162fd03ea74896083f47d40985631941891468c11fab106b609630b10f06b9dc650b608a50d687bf4a4c2d635b2ae2c632232b19d886b058620ac12c64f2b4bb1c27d3249c908db2b0c74865a485fb3105d25e909346d7c90b10236a42a5639ac294d649d4649df27d0c2466ca9090a2725d12b9ca8d130d60b4deaa7)))))))
(br 99
(br 104
(br 122
(br 125
(k 8 13 0x2da53d4793c4c408de04ecfd0f51b0d4a2267f274890ff2709bd651293c3d560c251a940fe37cfe269d5990f21eab21ea3226b30e24aa3d530b089a349aa755627c59a1d524b49aa5221e6b96c4d4a304a90c23986f54cfc9ac3c9492d4a54a2ae6b2751b14252accfc46d1217e53371299ba6a64c9d464dc9bc9e0a113594a44489f3f4bf1b09f9aa8e64c9d2a13e8d272948779aa744fd47a495913a2453f3513b4762a245493ab389aec0ff1b216a3c9e624cc938659f95987c2c23c4b9565f938652867b87d1e5a254972745d2942a61a3eb2652b1)
(k 9 14 0x14a4491ac515227e4e2c531434c52fc1c90913a78b13150b979dc4e87f3f6022a5622c42590f2f44d8a830952c6622c61a2344e91b132c58aa71124e89d5d883aa4b329cbb949254ed433f495a53275893313789852ace5f0b2661672f85a7489852c4c4ac1cb3459f32912e989278396617459d1cbeb12262c51320f2f458b124e9ba9f132fb15572d11e1572f838ab49c3daa456e5e8d539272a4ad859aae4e26283262ab25dfa14e7b2cd53475886521a41d3a791072ce428d0959a92dacccc25dfa1c4fd44d3a12e713f5622cd5229c53967211671346d1d762673725b5b10610f5b59883ab68d5393729d572f0a596ac496829cb346cd42ccab122a746ce68f13628a52a4b150cad8a32555b46a9c236b6a192f92ace170f1762ed272630b53859c2d820ee5991e5385391e73499b4166bb166a7a39312274d11f3f256a7acd268d5493124e8f15285acc599f5620b336a341b5521b5222cd1b2d62c14369662349bc342cd074fcda38cb5521434dd1ea9226ab14a28d1346ace16296022544aa8c9b89583aa444d1ab35d84b9d45192f49869479b41d61a2e85187535aa50b36a443688b89a949b8a8cdd27af85f2ce9e4c54529e2fa775b87859a8c948c3afa1e6b97894a6f2f43e268d107548859b66224e4c6166d47a554e14a2ecb418527a69f4184fe0eb2954c34958fa96bf562c9))
(br 129
(k 9 14 0x30462c8e5e2d4a9162977f85f15223301559bc24cb19d9567f0f6978de4990555b166e83052cbc52bde4a296321ee62ab4a789d43aa443ad4414b5a790eb10868838cac4f7232c53dcec3e60a10e7b5ac2c4490d30c4b16a811bd2e4648d3149191aee6e13aa92c4c542cf716225d4a29452a4d6b690b12a526184a9315ef2395a3c202ab938499294693b21192b14166e465014ad1705898b3b3d862a4e562c505314875d90585cdd1e10620d1f1926e21e32bb11a58a0ac5a785dd0cc51374ee525d89bb0c5aa1e172525248d056290585cac8592791c065e10d41c64928a8a349d8caec2360ac57facc1e461315195687b9ed525887b9ed6a4cc5686b5ac0439ac52e0f7479924b8c935aa41fd92b11062051e2528d35ad5261acc540464ac56616647c8c1ec9147926b51263fb24254b1af92321ac9244c397a5d764048c97c2fb144a435ccc48c04ff212c4a8892a3b51a79234b64e1926b61cbd5707)
(br 73
(br 150
(k 8 12 0x1270d65ac4c2269d5d925549dc4cd564ed52830da12e6d175122770d94a9c2a4a782b142acb1314a94185d9625593b54c4cee10b49cdab125285aa485a52b50795893b54b156605b54cac5a93a3898a2b26d54c94f947a1c2a4b12d46296a112b558cad1e257275393f8984aca4c51564bac40d68d54bde0e7322613d6660823dee44e533b548368e2b120eada263de6e92aa59244d0b166a9217270a99b8f749e4a21d664bcb153d1c469255492544e4e6b5a85992f4fe270b21b2914629d07979071ae26c555858a9d2ea5)
(k 9 15 0xdf2710d4191d3f494c35668721a7e94d85c4c2268d9a842cfb13a690b8e9271f31321dfb492167e8fdb489dc849d976f71663ec4d1a47421e02fd93ad4529523c9461cca558892a0e51927909273f4a90fac5899bc2ee269aa4e7e9521073c9f58b2f5583e8e6fd1665391ea90fd80a27275a8a7256538a983a548393949d8a2cd772f20e5d90d13f0794c845985dcbc2ecde4acbb27d1d8a27e5313034aa5060d2a9538254699daa483aed1ef746c8c0712a65687419274bd4e2032712995a028759894a467349e0e53448d530d1f259bf62642c9fcac4b976234e7072562ecab83c9c166bb1fb2b077528b33e8fe5e2ec1b4e72b47c8c10d52cbd2753927958b12ac3eaee0f5fb2853a0e2167b952772a27ea164f9bcbc2c60e4dd667f20e938a541ebe1632b15258c1c83bde4614a58984438d2a949cbb9ba3e76c916f27e26166b125cbb9d858d3c6289758cecb7885dbe9b135285d94a8f2574f43822e8e9dbf42cd774d10159a571d938b11139aa666b22637aac5951a3eaec267672670d58a273b838ab2cc598b32eeca9d2d4898b51960e2c5668b20e609662ed2f3b1522d4836092e1f44b90b549b4b559a1c55d3a2764a4042cc8f29d6b0ba68ab14e978e89731453d94b586a965e21aa71312ce768da0c274b159aec97906c509d4b8b35ac05ff192626295b398738c862cec4690e234fb2f49d25598b318a91166879b8b50dab125c7e931314da46aa4589528f0c25492e30531315222632712eff39a9c3f52e469520fb6593ace560feb106b4c47c9f4b3979659fc2c1826b4c4b3468fb2927651c9dd765251e623e4b3a49319fb162705))
(br 150
(br 52
(k 8 14 0xfb23c52952b3017d82fb518a55996a09593bed1355a244161e26286a864d2252e20f3b5491324e5493493a2616295211529509daa65e2a5470d0a99da16459571394a9c5388989aad29ce60f6a712941a3c839071ed4f0f54bdc5492220ea7469073ed2a29cb512ead2a4839f654a549a048ab4955584bab56a2264acd51b070a344cf9568a94abee522acfb226b544aec17c832cd924492a24e7ecfd2f4b856a5c790649ec974a84aa6ec952aa51e0fb2ce4e5f1fc8f458a322c9712e9b92a4f11e42d27518ac8fba3c652e25c8f549949b9473f454abb0b7da0e1dca3bee867b1164b95b08f226b70d44d0728e85d0ce6a787ac47d9062cc93976a329d1a2354a166539620defb5292b29d5727156bb459230a9152b337a1c1ccbb518bb53a344151346889cfd3148d074a94eab07da26a34691355a961ec5)
(k 9 13 0x2c487aa49ba0e87aec23e1e2560e73156439461fc8f5887f89a949d986a18c52ee6e50cbb08f2cc6b52cbc62a560e24e9fa6ea341487ac5f649c35d0c93bec52acc2a506b111a528a54fa1ec51072cd1a31512bb89ca421ca59782255614aab62cfcbe29452cdc43843a94b12fcfc588b14385f255470f7d843cf6a92b47dac431489548fb5d88158a1c0f6b59b8c52c6562c5f6a547c2c16a58a3c9e4e54a2958611341e5262ab44191eb13989f41c43a6e83a3d76f71f6254a9268a94493a2868748ca19672724e7e8972942aace321b473295530f1279f9193f452aa61efb58937163071565dcbc5885da1cde2c54b0f0872964a1bc59aae4e918ab26e2a5668729455ac61e4fc528a558c3df7476282ee872f0a7548b162c3c30c56cd6a5978a72a454aecc54a89729563071562ecde978a7cd42ed530d2ce1f131523e64e2c462c167e294c510e48aecb187bee520ab39c3c87acc4665e152a5166871ce1f4320a21e1e43e33370ab52854a1c55a9566166c91624e912ab9fc4c4392a58a0a15c5284a995625f1be262949509544d641ceb64aac61efb858c314e1b48758ce43155a53887a2d0b589cc1ed0b9288d20c89a0ec99d821e6e89a8e1ea910e828912a49d1f261a9d1a0bf131230764aedee77))
(br 59
(k 9 14 0x2ec9f9feb114e5da42898a72edee8d14e5d96209d5d9528d7b85288354bdc2a51abb054d6d2e3cac4399222c52e4851aa7869353f4a91e453a36270f07faa5062b4fd59c36c352e15a4e9629713aa8a357610e832358a25e87a3617190975385755262a0c972ce4a314b129c4ba4659aee6e29c39ac458a16a92ee270520e5492f43d4e1535b1fca71374590e3f519119495fe87aa4f747588a744cb3858a714f070a387c4c9ba0e89aa5ee21b0f10d9b84a91b0f89dd43d83da349d53d7c5483aaa47d4892a122a7252a8aa51a0c6914ec1d76c907b2529390d8cd1d622c452acca3a1ea362889cfc4ac3e16fb0fd2c68e1fcfd3160249c9fc4e16162bb07d5da024bd8aab09197854d3626628bb176a7176a97ba3646166a914e5586d25d4a25d5b010ab808970f35156952bb12f5588e9546d0db2f3fd2eb114e2966e1fb2f3fd66c58c8c54953117654acc5898b3713f85885cfd77138282a64f3f0a7a7e9555893c754b010954155649c93d3c93cfd46c509faad2a1d552bb0fa2166da688f29493d3cff8eac5f749)
(k 8 13 0x8b28c51bec12afb569528f09b9f67f52952b30c95296a28c3a8fe20c7b30a3d5a20c91937649230c2c941a3d52f702fbec835181cd068f5684688d93a8c28d1aa5598831068f54b143fcc91272f96aa5458c918a1cdfa54a0d4612ba4c8d370871ecc254a0c21aae9fa7b2e8ad2334d434fda3bec938834dcc20e241c3552c9478a510f3fdf7330fb29b195685991ea98689b9f68323dfb474bac43d91d11e4bab438a356623c8d2a458a5c4b88f46992958382fa4626bb18a82a3246458c3ce654935294ff28e7fc14a394a7f9139a845946612a61b0f0ff1fea94197643cff45c8d1a484b13fc8e9552361b0f414998a69fa0f6519b61ab1a3c652e1768d25c48e262c6334d0fe87a5f1d1fea1aaafd058a5c9646c356a4c495a2745107a88c33511a36a0f5d2268cd34aa92e89a32fd1217b8a94653599c3592a7))))))
(br 98
(br 125
(k 9 15 0x29c43aa4275665388321d527115a43cff53a4429e0a1125f3fd46c110d9fa1e28ea7116a53f88cc35feb10b321a92ac67e414a7a7eb13f8a521ab187854c14b10b192a8c4191aa77f8a92ec60891528c12454658c9ca39525d8529771d3f64f4f0c12ed465890b2ed4a24ea3378ab14760922a320248a1c1962ab1ac8a915291073123153eac60b3f12258982224a526443aa5662548d53bfe927703ba1d521e5130539ce930507743a2682aa4e21ff0521e7fa8c879497f90521e7fa8ec269488a52461dcde0df3f3986b27e879dd4a51c5f254a77fa8c53e461951952c4ca78519cca95867e4adff056094f09397e9e2a4b33061e9fd1c57549292256ba5fa7a7e4fc8c4590e1945b9f8691165b3f8a70b68b0652da1e1e4fa94548e6194838a8a714ea31528aa0cd220c36a2444acc41913152dbfd632d1468985189fa0c7143d45521131062fa8cdf3f41cad92989a95222749f09cd1d16a501fe8eab08b939bd3a48c14244de52a8d820894f9745487b48d1c2a50b1174796a52a558bd40aaa31cd3254839a64495330509544d6d147614c913413081f4659f9237fa8e0228c51cfca3c3c41889a09271f6469f09f41bfd6206f569628b22a29e5f9192544ca3c9c49cbba78bb9fc8c0ee9d9fc54de48d157fa8c5d9124a88aa0e6f35a7d22bd)
(br 105
(k 9 13 0x146559ef4f1228aabc21c9f1bc935489f448992a494ac62a1bc43a7d820f560a8c48ab49889360ac44989d9eb0f4393ea99ba0c2b4a54c8f728c319323d4de206f73dab43dabc819eaa54890d5648c9eb2f10e3dbdc1ec61ad8f70f6619d931296320f73b42deb3710e1c62a16e4641449cbcf798828a330d1ef2d52cad528f182588b18c88b12245ac48d0a54c94748ca558c66764dc6f1472595637d3c9dc3cee244c10ee32ac460c0454849cdaa55887d60c65262448d87195a16b157846a8d050da56e1aa50a3498937caa41d46d499221166b52b05eaa712624c7aa9cd6294a7458790a54683fa95126b55846a4c9687349aa4304a949a9c4bd321cd52ab0ab54abd2a264912942f4d64b4f6a90bd56a2c548a948a9c206a5a7838cb4e6ab7b81cd2aab22a939150bf275ea2c55922af01e6869b9de1a12caf95a4d6307)
(br 85
(k 9 14 0x40cf597acc81a4e398be18473359ef0721e5e8f50e293a0c4c167013c8f741c2265b83d044151316caa3dc3fc4d4b3196913049cf30797a0a43c3c8ff27899c44e8b341cf301498b312a7bc1c8a92b9187bab60e1e5670181a644492d52897d46321ea389cc7a926870c238abc1dc933d50f374183892aa51fa1dc93869ea87598499dc988e6890e66b12d3995e7125a3995ef712d399411dd5e958387ca1e932f41f29194506af10f528d24fd0f4997a2328357cc626a915e4bd053dce23dc528fa43cdc4ec66021cc8725ef52bc818a91f48297dea1dc54bd427a4d0f37418499f42a526aca1c7ac1566137415324e9dc52a0a9308b52a0af55387140439d6ca712d9488d529acf7838870d6a526a9194a690839c48c9f439a244acea4493e5e465073fa1e9307549835a1c8b528a0a6b2724e54d3c9f4e53a17d0f0d70b28217e4f4744bd44194a1167128e7b84fa786711e5621e328346abe26c10f59b8bd24ef520eafa0860cbd0717a7a91341d5f412067acdc9ba0e305071ea5fa795e1164ac1c46516c1116b39792eb24650d0f2398d212e1b2d40c4c5153e92a44af42ccc145bd4254ee0be9589abe8e22a29e4e13f1330af5030b63b82fc4d7a819cca787744d0745849d192fc4c770be3bc1d2aaf9183b94e5992725a73838731eb510f32527cbc3ea2624e7d598819f60e7f0929b69e49e0eaf0b33d6ba2cca709e548e6778690d83c3d26b1)
(br 130
(k 8 13 0x4acad12b98af4858c24ea9cb32462bd662f52b0c28398aa43fc935992b454b313736a4c9bc8c40d66ff41ac44e8fd4a89340caf4191ac10f99b96612b47926a71c487a0e6207b37cac8314e2ec38caca737907314887b24c54926b3588418a720cdaa90da9116626e8741a7582f5037d1d155e8b3498918de6924c184e6bd988bd24c7ca2a59abc256bd4795e4b4b325a6b438969a4af2f42beae7117a6141cc5522166f24d2329315053a4caf2f4de4182a4da9311545a16af32837af55b31488b31155e8bd25a0c1b62a25a7e9e47d59a4c2575d15b456ae9fd25072358834cb493093a3abc4989da3bd44996648d4724c24e575d57a358313)
(k 9 14 0x264913044c9224dcb360a8c598b38d8c14c541958915dcbc6087322c4c922bb978af1228b26248aedef0715e266624ac538ca8383dcbebd56a2cbb48895a9eaf15eb360c4c2f66229cb340cc241c57c4c2b6a325491c4d5eb360851a021855a28d4e53c34cbc81bfd669912351d1b578aba372f44c3fe5a1cd7aa39887f9a415797cc5ea8713143abcc2a909f4388186f7ad3c21e6e9f5184fbd493898870a3274a943bd49397824d4789a348ba8e9557b0454a062cd159793b0959b6623587eaa5158dcbd26206a31ccaf918259267f103309528f22a348e624d0f2f2be8e15281cac5487d81acdfeb141c64a1a76ad8915da327a8f514645af454a4caf15e224a55da44434bd4588b478a524cd6b1898b107a97aad2bd22434bd58a2c52848af51e29489a4526bb83886cbc7a9ff510af3d50e24f1349d0421687969ea2768d8a9adc3526b15990725ef517b131661a57629c97acd139d886a3341147315ea645197628dea48c4995e6510d2f55d98ab4f5898899ee8b0772f5ee14f3d66a6b89aee0e91096a8c932be2625507139a38a3adc3424d5f1359b051a24c26e915e8b157a2c5e8b357c6c30922608c11feb32256256cff979353fdef3b16615e28cc446d5b43926b3548a956c7f926b3588870a943a4c58952af60c64438a9162a70898695a91182588b1399532d348c12c4a94988cac44b4ca8cb0424e36a9578466633b1f31b0914e84498456912b12dd6d7b131824dc3067225849aa4a735d6e5e112911262a68ec18984bd529321a5eaba25ab3225534758bd5070f)))))
(br 89
(br 128
(k 8 15 0x294cd558992c47ea94cd7dcfc48c66d05561327d294ad8ccbc15a978c8a52c4cd7dbfc3f5565a895bf4cd648b19f632898b53247ec650e334ab20eb53243f693199384acf2668793366eaa8b121ccda0aac3c893a250e49d9ab52167ea4e668319e4872c436a9452b34ee16a7d83b267e1e4b13342752f190f24399ab57fa4c3264e10e66ad51e0f29183f9e682ab0cd85a4eb52863f8c385a4ec997c0c97a4e49d621572709d9c8c12745693b27558c12c52f2f8c88f2541b54a24e7f3352b650816694a4fc8c9872f09723c7fa0c9d5a1b4cd4a91d92f5038a3291856a8e49c8e4e995a83f64e66a4c7e8fd257438690d24efd91a64464da7ea1a0f2939189366a948588f3fab592af)
(br 122
(k 9 14 0x14940c97081a78814484b91efba4c9c648934193b46d2e4bd1308989c9d560811f4cda4c9df67f1924148693b194188cc352e2272f559492933f7d8811ec21e1a66a0e1ea907da5430a359221f0521f2154927192465274b9277d9fc23df687aa56243c4fe0a21df641e1ea912e49df687ac47e8cd469521f562c9a8aec969f643498bed055495b50c20912a0aad0515252bed622aa5db34669444695a3ed5216497c34ada09840fafd8692a25552b164ca42a49d2250260893a25622c52f558b108940aa255861204c12c52f2f8c9274fc4e89754a0427e6f4a8971bd3ac108eb18282626d93a3c4aa2617c95a552f3f0b16693136a5a23d138ccbc978931468999a8d37abd923e549102065a3d25628f098a54daa484498258cb6273f7d892aa451b245387b2346f14e56ca79c9126d15b46abd522a4ad2341d4da9512acd64cc43a8955393a0ca92aa4950a3256b6a72767228c87254cd44a040bf394e9124fc4bbf52ac11124b53149d2a11c8920ac61f0b)
(br 134
(k 9 15 0x13297234c90a9468895a9a42a4e244cb44aabc09e4b8c2fd1568192e714c8469044698497a264ba0671648891f48d1433ec844491b1311a21d9295608649c40eec92d6764bd56958a7aad3b87a1c6491aaf548a92259a931193ed522349364840caf46a32991f6334a744e828caa433513549134695ac9308fb3fc1572d464c943cbc3ed322bd9225f2d12657d0553130a56488f25c64a4d52cd388464fa56d3b1fc9315b96a326b46cbc3e92324d1a48cfb44c4d831510743d2f528a325ca524d9a0a7a6e874686153ca7bfe33030e226e874b96a934c8b51270f292fb15130843ad4fb3887119642a55488d294334e32d03eca642308cd38a4c6692f46642334e30364aec4ecff7d891926ab0ad126819f4eec921e648c943c64c0cc219287294558aba5b4764b34ee71a18c943c4ae8efb03092a9355836a4e1e3fdf6103958ee6d25592870649dd2643cfb4488f24c19287a4cc21bd1ccacd112293477d849c1d92a554848ca50fac93b8794b43eb2444889ada9f0f49ca5fa3fc4a95a1e421c7d49a06613ec7a194a596821d527908724d922a5f6a536d1c14b3b978a57fc5632b1)
(k 9 14 0x448e256a94649f42b54a43d232d4b296ac93ec844b992b1192cd03051a649f6265886491a9321eaf4a99a152649841f526818c9579c454ac64a0c64b5032bce2992a44b91a5aaec52992b156ca444d4956815e718999a2ac66aa563250ab8999a49d62ad96820e765d9571325e7fac633152164550b9887f454478ff0b26293a16b15691523ab18c889a0a66a4a3fe331507f3f662929478cac48995a4661f0b152858a3538a95d8bb4fcff335121f51915151d9a1fd0b3ecfc1fcfa66bfd63493b88589fa1f0b0de7fc55522171303fd1e4e85b35133110b216892ed0e27f0b454bb0de1fd4a42cbb43aa62642c3f93a53aa60a0ff3faa4bb42d9a710ad54a328299a1d49d22666a26163fc8715a93c4d051254495acd8aa044ab0493a1651c134a7a3c9cfd14b0b28e19b4793a1725448a90ff549a52a4a498a4a4ad1c87c2d5a43ca7a1ea50a516ca49a68eff8cac65afb))))
(br 86
(br 125
(br 122
(k 8 12 0xab93a4426a9f61aa4a094624ef92a60a2a48966ccc49c25c899a8939a5f30f5184c5f3278289141c4493e83aa44793f2794a9c334e2234389126f5484690e89cd45451a449054bd1c3e60a226266f2bea548aec938f9224335137cc9cfe0a8be60a89c9d1e22471262950c9308e248ca43249136913139f8309274092d49522a30e240d64204c998b361f0b0a525e1e25ca54f8c94951327e8da1b513f9292ba9fd1e4e29499a1b0f14a4bd1e322635d23c92a5a4b531aec3c1ed924bcfe16b1)
(k 9 14 0x24e9112264a9c56e7e4955b29dfe102cd3fc544c5153e4fe255139f891233593361f0b19a859a634c87c2d2a3fc92a635d4fca89a70d3f9271ff158cac46194628e661c4910a344d031915d89cc62a28c9ba267f0c240848912a39b92a89a3e1608cc9d4682a268f0813254689c3c82946ff53885c748aa9a544d342ebb3129b191154a5513f86d11f158c90f3fda70d589a44e9133351213fa3c5437c2c4e9a55221c2163fe2b3154c1458487c35125293f8584f9533f8ac4c05b3fa649faa62a265760ef3f43e16cd3888299a99aec7c91e3361e414cd113139fc2c16d522a48343854cc60a50d4f02daa6c22a6633f8993f3fc8f08b38a4a899fd9b154085861f29226112a387c2c414a39f8a37fc548a92927f0bb0915989f210daca26892761e694888f24e85cfc464d3a393f0ba206635d85c3c4c495938978c9a68abfc2635d4fc8c9a70d3f82ad750d28e93a168cceccd4784c68f27464d37f8859a68cd4c98d7469c361e6910b2bb27479274f8a3c64939a60e73185d750d8792742e7e5b58cb45491a0e68111e879fe4de0a89aa54e14ea3152449221131340a3e160de47912a9112610a323c8954a04217138a9252552e44d12915d89128c4891944c4e0228f314043fcda12eff2ac6422473a68911e51f0b1462a6aea5dfe1ccff4fb4d62bd))
(br 131
(br 93
(k 8 12 0x23254a3c1ff2124696a948a94180af52217a96c84cd4c891d0c2ab2996a47270309dd4b1958a5c11277388a7162772f438bd61e2c51927e264489a47796a062ab270ba52d0dea712f9130beb11313490d33606992824bd21819ea2c51349e5a913faac40922484812465a0919099a7f0913d9214c9028f81ad41c52148cff4c843d239da5a7a9ccc3548908a5899fcff43c524d644deaa72461eb51879dd228d)
(k 9 15 0x69a3c245161eaa5558bd282f535cbc309522445e9eaa935a56185572113b3d8cd558cd30c8319a49642aaaae060c9669ec486063259a18552835781ed530f122ab7aa749d95e19b234b96a122f555820c909ed5e61648869c455a444b854c4d1a5a92f64cec4696a69895c8592af09155835aa5a62266112a7164bd54f29091d0c7a8f635c9d2e0fef50ff031eb275580c27fa1a4e7b0fe3d64eab6490d25f036988b11952a467f8bd45a5c4ecbd13f038ca0c25d4e3d51e4652d40cf541b240e6a7c0cfe8c8f51ea5f1ea6b93aac1272faac975eb4e66b10b64882da3c40a0cab648d312596a442769781b24d610645c64ab08f4c50655b26262a21fe62c9668ff24e296329712796a32ab1310ee8cc352e1a52d47b247f89925c8b96a065eb4d631517a9584bac4818b14b9ac57a2e3219a7b1226b0f623d32af5a824f2b4b91ef50f6af648538cd2c49799b4314aa0a32649ae0612f44e4f4112ec97a9c43c99a1227929448c843eac4cd818b12457a1e43ca274124ec97a9fd561ac7a95e8f2661226f3fcd76704897cfe538b5324d60d6913251e7f92b57c84454bd40cfe7fac5a70115e23c3085954abcf617a614584d5073b2bc20e764ecbd2bcf6a913b3988b1ecc248898cec579ed528d878912a2808e2cd15e6190111e8111e913dc0c358911a4f6a95a8c31cc86873186a998cec435313d87b23439aa65a8f06f4ed061bd4313a47aa4919fc50e42a885998a34f6af6492d14f378c34fc0c8192d3992d89864c0ea27f2064c53240d228d558c353c4c4b18a8c35485591f5b4ace72d1224551647af4264913787b47c0da6f7))
(k 9 14 0x5886e35994a186e35d04a18d6790799ba82ab12f3fe861ad1f1912747847c9e9e7fb4c11e48c54418994794f235a89d20c48d1641c4c3da168f2267b88f51a9d9212a51a9da6af03c94b5f53d5614aab28c97a5c4eabd922bda648d1934c4369e57c9f0fa86d3cbe4650f37418588b141c64ad9198a87b2ee46b524226e7b7bb4d1f0312b23ca1aed2249d62216b1282915582ac9736ac420cab58a26898c94f2bc1fc9f9ba0c48a3da6bd0ab25e97588465124b94b2f0b1829933f2be1612f191274b8d6c912ed380882aa429e6b20b3154ccc648ab43cc9a18959921fe8e978cac48c9a6081c65134319a69993319bc050621e20e321ed92b107b649a70123251c8d0de46cce1ebb232262952c61e1ed930b1069984668f3b58a021526f23448962975d834e024fcc2c920a69a4464ac4489622f52e46861a8da68985cdc08398ccd52012caa9799c65620891552f1934e022c4978c94164f314fe172b478891275594ab10912c55664ca4122f982992244b155c2c50ca55589aa95930189883234898d380a2442e0a49da6176f9252974689749c9ba0abb21b135590f11a8692996a1eab25e4a642d352a442047111e613d89123df228c98c6451df298c15061848910f34be51a146896989792c868e66f4baa4245564bd0f15b3f88f2ad1ca54bac44352e12725e97949c449ea281097b392b49d1e28d2f98c04da49c45a2658a94958399aeb628cb186a5cc2073a8a5cf90eaa8a533154b254ef5)))
(br 122
(br 88
(k 8 12 0x12a5ec9e8e73047cc68ea928c1f63eb06320fba3b05fa2f42bcca9321e7dd645798244d1d528311921f0b0952268efd3987d2548924460a4e4eab0a5aa8a598907869f621683d64999079da94154fd2a42a4f7279585255d939edf7474787f1fb312568f12d7e8a58cc365e2b685cb4a39f647af4a385f4eeb6fd0fd2a68f0d87a5c1825d0c1ae9f451d824bbf50225c23ebb0b29b274a83591e4d3f55225c4b8a525e52fd0ca4aaa61ac9)
(k 9 14 0x2352d20a859f69d14689855626ab34e02891060fb7ca35760fa7dc4c358debb55846a422361a49d0b96aac2357685c3c4a50b89bec174869ae5e43642d352a440de6bada564be1612a1bd47312628327645d2fad851a3e16978c907254aca9e9d959ada8c8990790aec11aa3adc2e1e54421e6bada5c1b4a8a34822a26d11e9d38be44e90f14639c2d024ec328e70b4a5262568f4a4bba3cc60a4c4aa97d4689528e1b1b2769592c24e1a53d2b56d1a6b10d95a364b497a34d7291f2989121033123cda21e37a8c37a3c4c4f9979ad1b0b6988f2264a5866f27c4ed023e66b2741c5466a206b24aa270f08d7c839be41ee4e39cc60a4ad1df6a908986886b4d414b42949dadc64d625a4ea5c52a4eab24ed390881564a53ec1f68e4b54ad34a89795b87a5c49e1efb07d4365e434a987a4ed35183ed532d152bd2724b9525f55593a760a28c1f46b8ccbc226ce28eb70f24e89aac1be5e8789d98c144de1e59c95a327d2ba7ecc65ed310593a1efb8587ec84938fd49eab1304b90638a74953592b20cab3ec644ab4e02c109123c8b528f930c8b4683e50d309222167711f5336a944a4fd3a89336aa47ca0e528989b5868d3583eb048f2028b11ea925285a4485848be5075da36261747d12d4c616949b421e6b3ec8f4c4daa982813533609d4253319789787840cc51e6d0c12e847a630b4a4da9110d4ac8786b97d6d2e7c87c9454be1694906628d5183aa4449d82479761074c552bb3a854cc45483e9bda63ec86cecfec126ccc03aa3cdb5d9881ae5a4d44d830b1273893154886a569741ca525eab1564350749da66f48ca422634e366da6c052ac9))
(k 9 14 0x1072628ca1b5f2264a89554919435628f11241c58a2689868b18cc3c06554a8c54a32b186bfc83898a64a911283a4444919938a98388943519a3ac51e20e56512a3c344095351d6319878a341451e3220c95a0e8ca2ce2b17fcb449e928295d4343194b49588c30fa44a0a4ac9cde42c1cd2a1530d58d1c4aa2628f0d58cee1e5741cce32d1530d0c632552828a532563157f9dc3fe328987d2330f3fd464a882d44879fe89c355244d12414879fe82a271922495408879ff1941513255822249f11251e330f1274563243e167d08954a32ff58af46083ec64939872f236ff4b8b112a58bfdf60fe53ca7a5e953dcda991133fac4978a5388992aa3f5138c9f4a53fb055630c49cdec124eb11634f69808b3ec665e2c5197fa5c7b92193871a78fd1fb375041b54a304fb1997aac5894f27d82d31fa869624352a3f50d5286112a58c9cfac90838ca449ced20c19ac4cb114958a431d0c1224e652bf64eb549824d824843f50d459c50b58ad452840ad44cb04388caa57e845bdca3116b1368b51274993c93ac4fa44cf728d3ac90995192341d2a4ad0b58b4d5e1f44e5828acac2269a1f62b1b1762ec6b23c2a9827d8ca5c7e8fd4a9ee26a7ecdc9aa4eb19fb41466261fa8ca247d6081167d224ff133f562ab107454fa0924b88aa6b13459f58208b2ad63270ab89a167344ad48998616244d128f27e4e2ec637fbed7b01))))))
(br 105
(br 98
(br 131
(k 9 15 0xd7032f43b9f24557a24a2965ab181a6c4ae3a1630d26a26cde1de1ea99684dc341ac99a6e5aa97fa1c4b556254912e61a14b17c369c5564bd72f57c83dcef0d4ac9790d38972f5548992e4a906d55952711ee4a8f7254559b573011521872f3dd5a52a46062a627ae4a91525c92b310f75cc044a94b3c82a50337a6dee915ea3c95a522ac95bdc3fa1e879a8a921e958e8b14a61a18254cac38982f908552d821b48558922254b1abc352622c7bc3c244a947cac1fd0e53c4590e48d2e5e22c649dd631706d18643c3d5222c0e6c9348de95116a5ab2870a598cd23bbdd2222c52a5487608949dc3bd3c3fd2c499934114f369221dcff5958c365a3e4a5c3452d221828b141609926d7c8ad4b44893343d0f0d54cbdeaa70da64838a3d521f21568f549c49105e8ee29aac5e9527b478bd48d2cf20714688d5cbe45da4a3b81b491a5a3d7256c87aac86aece23245d53aa50e0bda396c4c45dd04c287030aac8b8eebb43899c352d9884ce830d21f2d38aa41dd7612c6f294bb388a0a86a3aecb621a96cac86aed0e914a86d2060ea92cb6569504dc0d2b96aa44b559545411f95155c50666a8d2e630d1264daf562af)
(br 123
(k 8 12 0xef3b30c2955a9f077518a50c13990e774fcac2a66258982978777f898a2ab10eec13f84d5374ad82489dc6093148a353e9b17a25aa0ccca08a59ba8c7c94b0f548f91bc4dbfca55c81b47154cb59215a6f13eff0bb2153e3789f7f99331206a548a3c4692b6491508b58922a596935454f926ac106d4565ac93b85197258c54988e25cbe4c142a9c29e1a29c8f13695a550a1568f1fe3069e53d4e454c195c5c4d5318b88f95c34ee2c43f6625da4491a4e9d89123656c109111ac14d92330656854f848d629b0915692355a3c9188326d6248846a6d829f818910992453e8aa6c28c51c8d7212b40d365148a3d7b01)
(k 9 16 0x8714a7c8892a47ab04b141cdc24487868b15287a94b37608449ea60a8c7acbdf2fb087206a54183066a52cbc91ac53717054bd6623d5821773524c3bae429e938da76a90a936b24244a9518914ac8c25522a510a2a4da1b494a76776494a28627d67a0a767791ac4458ee1b477498b14294f12654d6d0e28c2a6b6877ab061a14677126428a33bc342466d5491b48cc26088d0549b6bb314365e82bd5f251c435833521a51963230549b6626089513143aa491a4443b049194ab186cb443a561731510ec19a89b919152aac148e024b47ec8c1768796b0632858ba9c5ea1a48c14a914a8adc6d630d0eea78b92a5eaf953836be49b1225889147a07431464a962828b127ca98a843aa4a7529057ccae4e1633112258c3448d6301192255764d8a52c6322469580a9c5890db3a5e12a7712a58a9e462e4a91e52f2c42f57232562a38a8b129d4a20c95282a77ccae2eaf15214ab10b1adaa53e1359baf5030915ec0443828ea33b2674b1535b13e54aee6f0d4780a34c8a354cdd7b311274dd3e7ea2e81ac48b93ec109f2be2e2c57b0101164677ab93b4cd0e55d3312d43d3e2e40c99a06c39bc353614959e831522b0d1524888714a60cde1a163155ea7df6ff)))
(br 92
(br 87
(k 8 13 0x93909ff011019090d87aec16753d771786881c9c9099aa7c5e029b1154c6020a38ac042f4cd9891548cfa136c986ac62f2b1463f56290887be5ea21c4d8f932656a30814dac45dc3e1aa70cd4848124347818a6b357a2574329b3309b9083cd74cd95d1d2a0bd253213d89545537672969794328686ca643030f20be6128aa5c052a16b1597850e3a55e1b2990cad262532f1524a61b2106d2a50d90a6d4e26c4999a24cfb0329a9528aa68ab1ec933e91529b331564d8f74798af40dac99489507917cf617c5d4da06670d588632a34b0ba4690f670813c94d28f5d308948ea40a359a2664f11a3554c841d921548398ee3b4ac5c2e73125e90a3d1a535352e73166be458a5e2c4319512fcbd220cd478fb4708e504bb4390c0ca7831cbeb62049143d21a188ba46962a43e8f23aa5417e9217c768199c357707)
(br 83
(k 8 12 0x1071070de64bde1b4f0c97bc3c21cf783840d3c97c1e2e2247bc1df2232a32c52f15743963071162052f232b19dc3c839399593b1dc13e5e9b41c7eaaf2b40840a3440ad54af786a14a18d61f4be1d4588c27d27a1e1ee4bd0f23e43075488903ecadef077c897a1d210ab4643d45ac422cab3069e2ae0e1f25594160d3e5653c6314356a0e8b05fabcae5ef707722e5222c305ee779dc3e1a93049c5d7ccbdf62532f86899a8294c364241cc10da46be4a0a326094d4e4428da45d065f0d15245c861ef5)
(k 9 15 0x1265f485171154dc0c14677959410bf4312681cdc428811dc428f25acad261032f81d3d370d0f90df0d4287d25e87c352622a3e8ab2ba40a6e1b2f81c1c1335d877808931de2a21425f7ba7836c56864eeb70322a609ddef0d4d84cd7629427a251549c35f6214bb2424cd1586a4e0eff04292b498bd40d372f8685ea4301136f717a2864849186c0c4daf5ee1565f3ed2608b86a4c8e845936f786c0c938be20536bd588930a62f85f3e9490bf4386c0d772f8384ecef2111635936bd17a24e021dc90c0dee2c4818eef7202243037bcdd370d17a4991708b98af50d58977070bb2c455d1693868a314666c04524f23683fa9ac57afb7fa5c2ce9321a4cd275ebec153519b90d7daec3b8b392f3b8684ba6c4a9378ca8d7b017f89799b032f4909232044aa434722606484cd5ec044a9154cd0f54881a96ab3c96a406429308b19a4aa045492a7c8b52a6429319a909de9243448a02953340baad3c8a946c85ea51c3c96a1e4b527c8440a4251c815ab344c8615492a5451540cbe06bb83852a242f4d625e935dab42048b40e5e9b0977f84994b3b3fd5a4a481cbc874ec81bfd120eeff40d37371fe529023b89b2ad264557a2951581d3c204c9294939d89dd4444d057a24c8123a184daa581cac48440992499157fc36761694d923559440da90cad2e8d257415e89712640c54a3a6f2381c047c86f2047710a3c9525aa4e924754148d4714993aaca3a6c92d3c24d3624c2e926572a65b5585d24c8aa3a86a05772f818a4a9aa09015069eab081a46d2204489126f24e829b5ec1dee8f)))
(br 83
(k 9 14 0x95a2e2ed2a30d2b26c47aed5224226cfe87b2443cf748aecef2d12b549210ef0d1532b64a4c2ed52122bb4a90d2d52926c4886354aee42af0bb3052a3e50d152b530cc123214ac186a142670d6084890d60a2d6a939784cd2d97c35620c383aa421d224ed865d93b6485192b3b2772960849b042533b49b25630d0c12ec619832986be61efb11e2ec9390836b243b9272112642845676c91269db06570d1825d8c14350a4982149386b06569f7b89927c1bd22bb1eea58de10e58c369e1bd3ec112a24683a056a2aa6d0b121cf7aa8fb4d4744f90e2c6470d60a162e4c491c84bb41c2ed321768721aa364836b25622cebb4ac5d5f0108597695be59206d4cbe451e627caa498836aa61a27293a44a926e96851d752d98c2df2c907d3ec359f72d7c95b26aa0a5456c45a8d124ace4ad92a85089135464aaa61a1b496be616c11526092a282958692d12d35a6286a55057c8a5304295226088d54d6e42bb8792943c92be494c34435523e44acd6a96487d3ec0c2549acc64d549505170d60cbc3e824656c91f2bb478bb4a5f63046189164ca61a951322530d548951169124686aa5762672d1f50d60c860ef5)
(k 9 14 0x19b010918299a90aec578952f466abe022428f242668913344c95321a3abd77070cd1d4778589112e9b5d8bb87848d15a1a629b12140e86456568f09b818892c57a24266a6d5f1710d06986b244496248af52e0dab12bc435925ea5d360c92ee421de1b3b0cd3babc3691248af51eff206192ff4b93e07766a7e56334bd1358aa470307958a7c5ea5d36484b510d64cec2256b032468a8da44922bd47bde02049c045da5c8a9de1a1228093e8924e20a892c53f15099c953143562119a9ac602975ebfdf640c58922bd11540d7a9b0c3324bd3362a123033242a69290922bd7b8c3192f5132369021226b51d87030f736922bd8086122c969ea910813b9eb0d0958686121e77908931a477a48308d3217aaa4485523dd0148af449c612a6423352f2a3214088180880c84f74bd23035da3c3fcee21a90a2c2465a7aa54588b111e17cc29548c0d761ee435632d3d40fa35c860248d2710135c85ee588a91b65f03649153dc4485f7ba442ba6b7f9ee448bb23d23010fe2f82ea475f07f2f4d84d8d7531365dc5c8b7fac57a970791034cb362a192930a3a967f819e495136cd808b3a069511e7912acd1013c929103014aa44242731ed1e28f21254eea95dabe0ead))))
(br 93
(br 131
(br 90
(k 9 14 0x80a1480af410f47978a8c644c9530d908a710e66a3c449fc1f6964399a16e271507d336935140921294cd12e2429dbfd0e692143252e43821d1f479099b033891d0ce930f23586b43c0cbd12e64b3602b315259821d2214e8d90aa445d4e0cd8aa3cb6819688924447a049086943acc2ccfb43aa5261224097c59a5c4882da242dc5502264b311a8180a3e06ad0a725d6617ca7152388a72a5028fa4847aa4b312f4399a81b68a924217d0259a5c0ba81549012a2b2c85668f0799a91d2267d435229087d2cd0d22b4940a7d2611d4087d04f459667197a5c3c886d05233884d66e8cabe4f90840d04b6c8dee1c48166a3c5b51e5985f14cfa8ea1a4951d4364223c93a867d435ee2059a9f81ae41ac9dbfd0e1723dcfa531f640c8b0e24f909ee5897c2ac87324e24ec4b468fe879ac388d23592f0d23893c1c65e3f994ff43acd2e08d498a6c9c358ce8d5e9f45491ab94f89121cf711a1fe8da6a1a0ca8713e9196a143c9622c4589f4b33f92f0e65cc843ebdd1a05d929cc2eae552932427ba4e49d2249d19119a3cdd0e434515ef234657303101938b1484f724e5f404fabd478899ee8ea2c8eacc9a91a3deaa0ba8ba190f59cb41365a1ef3b8688f1ac43d5435acc9dc351a852f54ed1)
(br 100
(k 9 14 0x1627721a3fa5454a3c5888d7c952af04392246be48691a89aa47ca2e86a55eaa712a14e578917aa347a93511b3157b35f24d50f0774b91e9326a1229594bd426c8d0ea4da44ee46466a6d02af86816d4d85fa1cbe1a9719a4d4fa16da0a6a9186abe06b91227b88d15e15f2d7ba461a15e53a3492a75f223c9d9315061a52e5a870309dca7439354343dcee3dd139fcb51f0f25e43852cbc38a1e1a7f10e899ee0e23ba1c96bde1a915490d0879227786ced03051ca33f45e6214f0f14a7f3888f29d232d4ab144bd2a3fd9a1e49511a4ab351e11a790f94d51acd578f50614394ac525457487529623ed2a7d2021eb014a91949430b1460a54819659ac065e8d15e978a71c43051b6d438711267d588fb277294ac340ee712961a7a8a510d40ce2b1928a5809294052acd3f88d0fa9740c26c8cbfd294acb429e3212e7d928a78690d3357248ca1a7ea5a3452d1acd80abe4210a7d3349729c495ea29ef5464c59693b0c32d3d61a87054934c543461438c52e43dc94f266abc4aa6a90857d349dd74fa10a956692d135accec66abe1b290b93c90e909ea0f243cd5213ed461eb304342544d3bcb61ea912f3b8c52f84a98b2d87a74ff4384847fa687f86a5ab10f23d522ab091869ea11a3d9cc4bd5987a1c9196aa421e489de760b76d1ec9196a751e254b109790e7f43c7fc851ab312143dee9d4b88d0be4bd3a868fe5f49d10f0d879dc4850f1fd1a45c31a2ec54884692a4ec3c4e90f46a44ef2d113489134685491a8f4abd54ed1)
(br 85
(k 9 15 0x43583494fa144b50d609dc2269107d434fec1459130714ec853e2450f13f272352af507a9fd82bd05b8b848a1c8f81890830ac493a451f0314e24e7947bd5162070107f9087f8688f12e7f81ac4ee08f3fac44551e17cb490193a3cfe915eab423ca0a4280abd1a0b140cf52fa5ca70e21c490c66061c5ea8f0fa8699a1f430c363219b6d46abd1610d46abc66951869f28f0a5a355e7c88cabc46a3d4381d1428eaf46c84435eb0f3b893d0494a34938af1cd1a3d503b6c8c336a2175192355e24266d0e06335eb354f8819ea9f1511dd1a2e877176621d48d0c29521e5b6825d86abc2561a4c52146848d4454682af16d506a3032ea3d52b91ea5e88f09340d1e950c32da067aa7d320f9435164f84fcb7414aabc86bd47bc0d7217243a4640cba9f12d438f55ca3c1851e2e4ee266878ef414a87f25b330ef0f38abd5213a226f545a9c21c439ee8d3babc578d6438578e6f71ae46234f540cba9f60b1430cee22c778786b162773f84a9943caf4939dc97c0c93cfcbe07f2e92a62a2c4865a3f947879dc3f82768e7787bd43faf54e2344689561cb42365e16d2a1fd6223643031034b4bd2e90e23b033d52d1193eaf562551625255a4a8f5243033d8939868d0fa2f9fc4aa96c55e9e45c83d9750ea92460ca3cd2dea24e795e9350e254d1c50d4f2e8a94aca65a9147848d35a8a347d2861ad8644c5f2aaa1a5652234872558a24e7ca1f293bcb42670f24f2144e6a2c450e4f2144e46f5023643014ccfa49c8d4882248d3b8f33561af53ed1)
(br 75
(br 140
(k 8 13 0x2f45ec84435829517a43457c84bd4c9210ef0d11f032f562ad21e43e5e43d0e13a7129c5389d38d1e4209d3ec84234e2871fe23536438751855e95455823fc4d9ff2111d434ad388614a9fd0f5888192fb1a962f6de7f126409fe52e6b4511a5693a1f57a7fc8602b328a43c43d6687266959a9332be2e2c6060934f95e05f49d054997ccc99ab621cb1a8c3e1a15e8793e91d1427cb34995e42d34818a2c0cc2ad1268190b0d90ae42e4c39085950d49a5a30d7b2108d2743eaf6ca968bd86cce5e24c59a1cfe090d1c96234bd0f29d9ad944095a5c9625ec361e4b4bd12a3ba5a8124d3e0b1ace8e7f03ea7d17a5d141f4b34987d1665950a695ec85fed1)
(br 135
(k 7 11 0x434bd15b90bd41c5622c52a1ea57a54a1aa25456277868a721a458ee71255f2112912c57aad0993066a038a1e1b2d4841c55e2250f35a389d93b4395e991eab1a8acc9a88d7c8a8a361a1f286a2c772cc9f0f92cc9f436a25b6528d5784f9c444aa290a35eab91232065a3f8c30b396aa24b25a9da05234684a52a26e917bcec29dee274f22747d98c8d4ab0c2e566879a93513baaca47ad464ed1)
(k 9 16 0x304d6a1af42bd2790bd47c97a2ab210ff2be428b26290a02bd4c83d6432717a3b9fd6229c97a427c95186962770afa1a54808afa18a0c064e0d70146af522ad1f23b88d11a8118e0611f034850d0f24a99b35ad87723c938be9f06390abe86b903dc6b48a7e6a23c9f035a453f3b469431ac99a4248a3c17a9135a7e4e13e31d6c428631228d5e9adfed1040abd2a1c4c12a280a059a4d551a285be862e5019aabcff13e7fc9e42093609f4545fe0c690c064ecd3facc0cd80af423602c12c5660fabd2928197ab1568c117a9111e57abeb17a88b04d579fe6325e909dca50f23bac416d5e1671d43606815ca6c908cd13a44b04910915249581a4286ac53604db052a3059a5b0953358221a71255627f086dbc1c6deafa3a6b21598438b3334f79894390a6426e42254bd1267faccfeb1086ca4612c52a12a6b14340cfe50cf25f5e824f25258f68f50c58a2a7bcc4aca870d3ba455a2769130c245ee4bd21459f3430953de764389d27d87351ee3f84fbdd232768cb42e4d143897a6d274a8bd12f3fd02b366868d0c7c9a35129735a281c48d2b5262b49b969eb0d0b9a48ad26e5a23c9f7abe43195a1fec110244ac536bd24618c7a97a9f93b46661ea9527e7725a7abe4d112a58af47a8bd3d52d68a7d221ea951dc538773d55af927c608f5434a8d2562b309f4a90d58b44fefb)))
(br 70
(br 135
(k 9 15 0xb92b4d10a5629212455a25aa90c19aa75a27717a10e77242f52f5a2254f9276812f43b83d9de765eb455a4ec873d443843a56767ab4486a6a4d5a2545eab95492324c43d443c92a594bd0b91f642f58999a43d1d668f07ca6a86b14535f29aa1ab91024661a9ab46760c39a93548982c513b7b9132548730c919a89191902d196848b14618fa1f646d15e866ccd517aa7c087a8a44ee0ef0d2f47c87786b058a1cc7ba2c1ce6a9f1ee1ec86a6a7adb68e9489a9447ba89dd72334458c13f91c770c1328d230a1c2555260973290b93cd4566af1524a9192e4c5233414c551978bd05d54a2c3d512b314798ca6262a4bd7b861a765e85d21d5f2f17a96a76f7868bd2b6af0ee26b299d97a7ac4c62a1a2baa8cee62f77c8c329ef7129a79432f34f9ac4c18a98aaa59a14a3a4669ae8911ee8586894c4c43bde6b3b28ebd226f568868b0ca18a8d0d5b97843acc4895277a3abc549a2bd06b2b66a2cc7da3bd642a7)
(br 125
(k 7 12 0x204f52f6669f0b934468a5456cfcb3478d10bd99a553e28e5d294a78913465a7acd40893f95aa92465aff43d2c869721729f68810ed13f9235111e5454e27da333a48a93e44793e2054f3310e598b32b5027f3048695a62a446185d43b465a4cc122d199a7c99a9d7b2f0bd478fecd)
(k 9 19 0x4dca49a29a9499b8925793f131354795e2cd492a50e1fe876888babc9f2f4934b0a51525e84f68a2e8f17a9f1724a8a54d50eafa5ccc6882f602ad12a89acc13c778696681ae43fe9697b451e2a4c521ab925e43696b3578991320d73560b149a92f4ce1a81ae49992630d3b40835d2dfed14f96c45d0d40c89a0481c055a0bd7fa6486b058a4bca58818aaa2a9202525358992ac1598ff0e69509f3ecbc4fc4c2973b7fa1da27f13e17a8f2bcff0c2a95684e9528f137b1bfc184969d49da5abc2bcff4cd4427e6a7fa5f01598278ce2a503202b32da3c13d2613e069f28ea585168f732dabd724d47f14e4e89d1ca6a1cd268f07d1cd269f09f498695ebfda32105eb142f532548c2ad0ee4cd213dcf540d52b92de3082e525526a280cbd130fa95334b62a2a91f4cd3f87ac4c3e99a95404b92032f3fe42b31521fe5b15295a5840ea25b4ce5e13b457b8569f4549ccb90d2bd2921a57aff90b451e2441eacd3dedab91033592a3d448cd4f92f626304611f28197b4526a917bb14545325468a13e422947d3facc909331dd721dc3bb042ce929d9eab92d8770d6c148b453e182c50f7a28f748a42b90c25498a40c775ca3c485325c877488b92f4a260a6c5c94b608792553212aa9061194634ab04fe4bd13a28254b9a18855149d8cd1c5cd44a18bda5c0642b3578d115ea906b2cd0a18a913465a11631be4b357859abc26a9d998b33f9ad7b2f0af7c8926888b93e992a48126b013f8772bc7c9fc429ea9f48c4c5e9f2688af27c6893f490ee318d6f948bdc435221a4d1428ad3465a13c772868b2ccad98c50d16598ad56cc7735789f2bc435221a4af549fdea13a9906357aa4d15ec854f23)))
(k 9 13 0xb13b8772a65a434f9254a8aa5ea1dd275ea3c4647145861548c6232388c699063a8a44be3babc57a4e9a8714d4a922643c648c89d1dd52afa38868e33b3d42a64aafa8acc57843abce25e83d4bd4ca3c54a1c31926438ee59abe821dcaf15ebd48b142a46294154a3caeab69f868b32a486a7dea4d50d1664f9c486b144d4b3a082ea3cf6a957ae43153a549454d4adc745693a1ed632d1525893af50fe628ee93af51e1dc4e96221cc330a4e2a4913bcb4919519abd43e8be9388f61af53ed1149599a2152b1081245f25497aad10f1267f5889354b442a47f588874a99ab347897a970d25ef90a92e891439334ad24a590f4abd44a84da5666bd53868ac4489622c62a1a28599d2497891a596621d8a10e7f2b70f08143ccc4498a9168cb44c9a21fc9118268ccd2a246d10fe87c3562f5058a6c7d99af53e0e25c95aa92cca4b444d8f5568ad7c8b93d5522a2992a266a04589fc464712590f0f598a92542c4a9a4bfc9168856954a95ea3c435623d5151eb515990d52486bd5720b18ed24f51ea17e5a24e8c97d7b3368a7cf2fb))))))
(br 123
(k 9 14 0x21e7b3e481a5c3d92d11b032f52e2d4439ec97a195c828914b8ad2f56b490bd15a5e9be0a43c871a51ac51121e448be44697a96a260a10ea1be42f51e895a8ff1032f4ae8f4c497848c8cb5a4a062469d484910d237ad65a0deb55ed0d2e9b0ff48d1a5a89709191a1e8d3b88d2d49728662c8e5a234970894dad57aa709f7f8b5549fa1029340c57c3c12e7757b26863250f0fd4bcdc8787b17a81a5e6e57688b912d2f5127cc3c1dcd19695ec9628499418181d6069712f2d68ad5362766897ab50fd122c557b243159210268ad50a5ecdc122a56288d47446b16762d48d31462b450a18ad15e8c923464b155f0f53c34569a2314d1648c516aad18aa4b46462350d40c5e83dc0cbd46ab45e88d81846c8e92d119240cbd34646c59b9031a2629fa9f112294c14f95f43292525a224606244d15e84897321122bd06f5eb46869709f8197a06f5ea5c7e85ea5e872368ad53628721292d11fa3f686bd1a22444d9a2851a269a48a1a6d7a15b2157a3427c779b97aab1024f9a2136895ead4688ee4850d57b254f0115e5e92a558bd5a840abd92122af23cab2d55a21ea71128f086a361e434469faf96488f27c1fa899b95f91aae92770c93ba1e43c86ad53e21a891928a88da0be51e9304c52946be61e1527eaac086f93b8f94d88abe55a8d91821a91234eef964abd723e448af4305369f057cc5f25e85ea44f30f1fa27ca9968a9578894057aab25a2630d3e47e90d48aa55ec962842d14b92446904d9232d2f448d24d63e842a6c6b62a7c0ef2d5498a15a4e8bd4f9dc449357ca46a746c3c87a9225a5e9bc91c3d4e17aa726c7d1235e9ad3eb510f3e4ee3f44b53ac52f85f0fd4361e7721e27495314bf2d53b25a313)
(br 127
(br 125
(k 9 13 0x9531462aa427d7254cd4599334386691958acd2f0d246234b55749d12b4d93b4425d221e48d10e9b28f19868a8a3c8aa1d52112a91829f62893b344bd14434cd1f5627f5984392e7d105598b33053e4ba349b90e4bc75a2314a8a2a46aa44392e538896292325f334da330d11b439190fe655393525f194b85899a7f1012c4fa315014699aa393acc18a9f0feb13e8c110eb325d1ad142d242458a22a8708924b1543b14a754937232a713f4550e2a489244c14fb161a2a4c52c453c64988b192a6a30460b1432ac489a4c9cba858a1d3262c3c1625199b4993c55672d08d26da22258a292236a25491248b148c933988914ce92d1938b3123688a926d123449b59cdc9f816e92b12930159919255374044896259d25a3274789aaa26520a66a4e9aa246087558a6c43d272fa024ac64809622033548ab44750d999051629ba887911a87a566a20b310f24a963499392f49c86a6aa4d1e32d14b90525426351454c61bd66a30c5a8840a8e2aa9131465498292a891125493328d3606320692a38cb054ebd)
(k 9 15 0x97a8c648911a5a89f8ca4c5451a11b518cc0c8c89323246af55b011238c844a353e3245464698c65522a50120a9120a895eb1480893a7c436a28089fada1423552569a67616a5f0f25a96282a245a93a51d62975e93313a46d44a898b0d1519188d4bc6606d12464cc5a9925452f039b8c90c986cdd8a1219d8975ecde02464b5324406760c14fa3447912b50fa4692a2260a1a498a1a7558a5d7a20a8921c2b49daa88d1f6322c4a8c861a9781cdda29b1522a57a147192a48b2bc48992c58683198a44a345691b1913a1ec977e98a2361a8511a095ada5e325a931315254de0abd6888d12ac911ad109f3451a5aa14af0c64d8a34851a4548925e325aaf602a70b957829d7a5ca34c9988c930828e924aa35824145ecb582a3482a4c82a1ebd08d828485054b90e8d27606234b529c5aa6d7b51043d0e7982b14438a497a9f45c3e9fa8789d9a51a8722e971493150a5ea9c82a9a7e98aa488d818c55ecdea212ead23462890a36928510e4ba4c3794d9b93929b374bc0c37a1e538792c43c9635b4baf68f196885a94e8b9bc5e8a353c8c4ed0e2f54f0f206242af64825e8f2145c4bcbe3229ca8a5e4651cc524ca899abd0c23c8c53295a06153cbe32af87d6c87935314242974987f162974297b19243032425e9199698b0fa3919314172a32c6ea346430f27f49121b192187a4cbd11b03a8cde1a24f3b09b57b242b490b451e5794e6496a4d4486a29aa5eb72327691a2e45c5796a53cbc438b73b051a34b553c8c4551a4ecbd5ac9ecf191358c98a4d64e49c56c6451a4266a328da49272c7191469099a8d19ab55ecde02b3))
(br 135
(br 83
(k 9 15 0xa50619a97264accc10b346894a34ee2a45688b46be446acc9a8ad54ca55e232b30ad57be454af58b13172244573151a12a56d0ec56485498248b165a29448982c516a44ca31731946ced0a0ba62853c97d6e326159a342358a11930acc30922c543b255e2bcc55ec3428e77868ad7c8ad464214fa39cc498aa44668225439c4e628926244a04868c38cb057afb2b2475021668d9a8fd648c91f21a4449de625955d598b31a58a8d89862b2421caa48a34102a321d6a3e52325e90d6d1a858689a8de515648124230d462d50e62c343049aacd2394c4c112ab1127ca344e98ac94390d25d227712e91966448b3628b38c8b3246c5899a65a13a4a912ab1137c91344ad410244d454798982304f91474aa5e8689b0d7ad1182166a9909137c8c52f5a2297312244aa9482a42c1098c2d2b4f060c36327e98b5b17a3f61a688d162c4d5628ec1224a3a6446551909311593eb057a12244a55335461a1fb474d5a33712a5981be32c15e84abf5a35b4b9051a27cc4c488b354c843452a908b389cd4484c548a942cd3156e1a688f92cc8915130aa4911667c89b9bd23a28874eeb6d15190d2829abe496a6ad1898872467c89918567134dc599a254d6cadd46437d0c24888954921245f2ad46899b042cd312627ea329544e8f0d0c238859843ace169998852a551348cd42a3354c63693846ac32789be5f6304544c260acc59860aa546167a69d52b1714f968a3c4d1af90ee23566548a94d6262452a152a31827da56661c498a458b0d0fd087628eb0d1f25d4892a53d5b52d671457c9671346b4592f5)
(k 9 15 0x4dc9712e11a3c92f73a3858a5c79a8abc9887745c874de1ac51474b93121a979b861a5c56d129884eb0d2f379689392f250f64492728e3797c51a66a8b0d2f375eb4417eda3464a4a90d26a44c5ca8a428bcfd2320a46be5720b148a54388b127493ccd2ad1216a88b1459a22352ab94b93b2e4c50deac9273311642c5361b334a8915e820d444feb28bccda2979bbd4469524893549c1de6a4d4f9938549ecf90c154a1a07b26a35f277a3abd726887cc9c7c8952f4bf470d193a6e9f62c4c3f44dcb99d97b518689baf5a214a43a358a21c1bda2588795cd45ea2b650c87968b92323f652266a3371928e9194c8c13451d10e9932d6e762642fd44cd5ec342e686ad849c8da3a54126851e489a195146ae42c4b9a8d6c82494b91730b56d32f54b8791823ca54a08c518a9895b27948654648c95ac5a3c4c648f2324c2324ca19afd4b83c99a4ad3c3c92a66d6e2e0771bc7b3c9c41e4cd3b96c25cf25f11a6495244c21d1a95609943052e21cee26290d0cc5b095a324a944ccda78b912e958c9868f0d1414384ca54c18584a99254cc41d49d4683aa35720f65b195532106f12a8746921549722e5926110a5491321d324ab068e061438f2c9242b9a8bd55eb30c16284495b2c2a548982c524e4c4811829130e6ed19685491248b1449d37378b39ab457a4d52526b371f20f999d9e6a3154a8726b277a89909ba253258886ac44961693a259b2d25a2fa4a2c4811f66219b314951217c958caf4255824fd4758925087a3ab64d4cbd49393512738be50d7a8895eab428f19869f2245519aae428ea9bf4be9390e26ea3a558621c952c425667357a83e9864d15151d465897caca6a4668e955eb452efb))
(br 139
(br 83
(k 9 15 0x26a52d2c89a43231278ca5c3f5215c8fd688a51fa8960aac5a98a2acb586844d12a7aac44ad60212389ad5a216654502b9404d11325c982ab246069689bcb95994a8d0d15192a978ca14998c162864d3c21e6e1dca3a7d2c5a87321c9b16b4f378c19b8855592f2f868d115664b16272d13148cab62840a6a9712a898c346582ab2d490a265a8e6305372380890c8c26a692063208197c65369712a11234cd586ab1024492325c894dad5a2bd095808c540480d2480ab62644cada96b32942e6424ac8e3212b014b852d0f0d4044e86f48dfa96c4d92af1662267f448b32266a2248994690accde5287f136404d12469ea326e26cafadc842e6822524ea64a99089f21a629fd22315a2243192544c9fe031391890921136953f8bd2544ab0d1f372421a3213f95f5b4b84ad3c2451e344fe4f8689fc9aa7eb7210fd2449e264d114a7ca44a3b04fe112529824f1165e9a27fa58629fc9f1228f938d12442552268a24a518ac13e6df135590d30454529a7acc18259d3cfe950c10c13fd6ebe12a1fd1ab3a7a8c599f247891bf49157c4d92f5)
(k 9 13 0x11912f2d2f44b50238ad42f503469032f6325ac0489a3226c46acccd81ae48692d2f6262945ecc45cc8c4db06320aab946501061a250a2257b1355b14898818c84da354d91848ea3193b89b2cd133e65a23226e6e4dd7d80859a9b01899bc59a5a2d513244c326e6e1644d944798ccd49ba0259835b162623537235eb443786f598c526cb352866d0c296421459a9b2422e59ab31a20a34a8fe314d1a2d8e52293274fe031391893c8d2e48c90d0c2b6893066a316471355bd4919921fab98c91918a5699b23116c9808ab25c5892a66c8cc97a8c524266c8c334c180860b35eac919248cc98092321a4359ac97aa5d36294c107b10d721f2ad4785130537230f911a306427e9dd72ab1f2122f95c8f962b262619a2865cc845cb34957a846b36021bc2d8df6f0b6771213f6cea79019f95e272322656d212df13378809736715bb7c4c95918a098280d1491c86960952f603674bc64335ea0e25c9e4cd869214344d9eacd8092108b2bc8c7e9bc25262a028d4d88d2651e5b89b2566af))
(k 8 12 0x17264982b32322f6466494f243193253624721538fd12a66a347ea43192427e92166b256701246648974aa0632490c8d52203235e8c90a964b044157a90c8c246b15ea5d3653846992cd0c2809e43060a335927f19afd046c05439195151e0b2159bd45693624257538f512a60ae4ee1eaa707f1a4de4706f3b96c3f9fa3d642575984096c7eaf459a03218c8c52cc2458abd24a988c1245ea4c58af9828911f260c84fd08d334f9306421ecf97e9dcb48f97eb15560fd62aa41227ea3d315c98af92427eacd9313))))))
(br 123
(k 9 15 0x2762b65ac5206609035a85162a6c4ee1e558ad15a3bcecaf64a9c3fe0a07f9dd530543c26e5e8ba864ee1e4ed930d538bd40c9d09fb165a1be06a92065ea5c1533b4189da9c1fd529b4b8a764c366ed10af538770c18698a5aaf48698a5ac0e6f01192046c355ec9568a718250546649dc504de87af5723e4bd13ea31314287f5eaa4af0a92f5127c857c34f928e9a956a998c3c2a55a0a998ab55ec9628a91e42a50e4f94e8d18a5294e0d6539854622d532d1525194e8513e53af443d5243d4ec968c4c25a9f33422c812a65a818204d7034f95eb515e2bd1a2bd530f1522a53a2a54e11a549ed5ec95682f5530d02f5526f86d042830d81ad4c91528697b0f5c8a72a40f33514e8d4e829e6b3b4b845cb42366a25c8d96ced530f14e1bd0f0de879ad52c96888b05ea06894faacc9036a7c5ec3d5621f2d276a764aa443d41558852349164abd8b07)
(br 87
(k 8 15 0x23d9287c2c5a8869dd1308b8ba3d9301232648c923c38a324cd52834ec1c4a95a415ea0c98bc362a22f0f85881c1c3fc9c0af2b2b64f4b0b6a593a1c4939d56a1c52e2348e9fa3fa5583190fd93a068ba428696a52d5a1031fb2790dcc90a5d4b4c866a94fec980acc21a55c97ccc1072b54c855ac916686c3e0e20c42d2a8ca5c28d1385b2464c1d0f7a8bd2ccc109d2b4e61b490917a5a356686b2602a70939fe615992f44e628384aacc2cc59a2e8f1341e1e25e4a9dd13113388775052b075585986f29e27273fe0a0ada394b1341d05489014347c917418a9234a528c910a352c04ef2b1527ca9c8b898a7438ab5f229d531325a7ea1a0f230a3d5a1e54a2027910e53cbc53c4d1ab308f559331ec5b43cab43816d1ab3122a989c1d92c5)
(k 9 15 0x4042e62a2062ce32c10b381ad60262cd4404c58c96aa51ea10afb26f33688324812259a4c41d4614a97244d0d82b30b5304305ea4953144b3566fb858fb62c3c2cd2e2e58240c9744d6a0c14baccfb6690f3245697ab524e87a06206ad8a8f5157031061ad56d199a7c0bac12266633454982955984ab053368a5d3a4bcb320640e329f20625d0364b344b859a7c569722ac9b2be6b9799a8f81ad60262c1c2cc2b59b0724e12744a5d9a56972fb8a8b33eccd0b34b893b35f63356abd808a962bfc3f90d3d4fb4b864b15fe3ed0d464d1262f587852dea8ca5c52deac93fc2f50d7dc3d464bc42dea52d0b8c90d20285c665e970f53f9013d642898d11a2a597aac25ca31464a90d9b9fdeac909f559f604ac36672f4bc1c2f45ec6c868655ea8df66484abed2d2027daf52eff21a15685cb5a23ed074644d6530d2aa4b90b9689dca61ad1428a1a16d15e87b0ecab20a831ad072627d96745e6f0b7ac3d82a7))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 121 (by decide) [106, 132] [] (by decide) OMA.W315FirstRed.r_bits121 OMA.W315FirstRed.b_bits121
      OMA.W315FirstRed.closed121 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
