import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H1`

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

def rootR113 : Nat := 0x400020100000000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000001f410000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val ∈ ([104, 130] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([100, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 102
(br 115
(br 131
(br 135
(br 101
(k 6 10 0x7312e771729f1322649f2e94a1294b87b4fd8c58cb622a914e4b93e53d4b338a7ccca7a93139685398cc38dcd44b52106798a5b634f92d52d2eef0a4932a39dd5623498a654ed3)
(br 85
(k 7 13 0xc346d243fa9c2d8993fae44fe42222b923b49969c418ca59dc9f3483ba5c3ba349f5c85652e711fe7e1592e4e29728c7f9682da34439fc4b9c4f223c631727157cd49f95e47d213893f2bd320b1a7a872d058a3ce2af88aa44795a445524849fcc5325b4264a9b6ccc9fd6c3fc4e52c50755c9464843b9af493896515a53ca52229c7f1313eabc6b9dd321dc92915a49359095994d4d1e17451d0d0ed3)
(k 7 10 0x528a93bd32af07113e31cd4c52424f94a4cbbd5e6b0ef2872d0e33f538ef698a725c53a34ef2428893f9aaa5867b05397238d666a30c2c5868d2a45188957b4c5788f618c33884fab471a28a36bcd6921a6a1d645498a69d1c5c9af35908a72bc29d868d314578ad61aa451b4e531b)))
(br 141
(br 79
(k 7 10 0x912e4b511a8b0972484bae563908992144a5199dc2c8d226a951b2c4293242d435256a265722b4b50f6b94b890af4b545946d7099224d609a85224961070b4643198a54ab4c25c8852767d155435062e4fa44c2d46af)
(k 7 13 0xa123aa52a44693f5095a6f14a44cd758848562d75c99611f48a9586970ad1625cb5e3e37a8c1627316242ca950a1b3b11d39b0e7ea714645d4e14a53a451d2b5868f07111e5092cb928c54d55060c6970c68f28dae23c21506a35e91d11e45ab5860716bd644486ba25a654d24162a34188523c8b6bc654a474ad1219fa7694b5d32af))
(br 105
(br 120
(k 6 8 0xab09990abc4a5465c95e8316511f295e8a75c95691025e3e2fae55603ac8532ab57b5c23cba4094a32d1345d254a532ad)
(k 7 10 0x42c2e546539569129224652245731d08b07145a5d62226a7a5c2fa3d56ad162578529727b51823e92694a44692948ae556d70a35e8a32d4a50ee51a663a16aab13f8c851a2692a56b8a4847a0652ab26294a229956c545895e5385cbfcaf55851af44b94665a16b141811f475ea8ca70ffa3aad22172ab14653869559728d14e5c8ff5595e998e8b115e990712e4fa11f473fd22174a1c44ff4caadaf21))
(br 120
(br 87
(k 6 8 0x5693b6b98a4a5df1307122d3b9f84cab43898ad7a5c946294355862a7c4cb5e97210b9968892664227c4fa14992b6530b)
(k 7 10 0x544a711356aaa21de6ab1de5a97a2b5864d47f0ad27cf6c5558ad538b529c6285fa7890b15aeab1564a55ac39fa2c529863bd962b4f347c9f558b9314a714ac31723f82fd1cf323ed73898aab9fa5c3be5235c8907f4f87d46ca56a3b54926496a67295e8a5cd4ef122558ef1fc894fcb572a3))
(br 138
(br 87
(k 6 10 0xa58c952833bc4d50b3bcd22963220cd71de85a7d12a3292295ae7121677854a2cab4ec4c5db0b4fa649ba6a216990fe22e229aaa6621de992a4548a91a4d79ad2c54cee9210e2dcd49ac2e52ad)
(k 7 10 0xad4fb2c9f99627f3556aaaab13211e4cb0d2218aab15277b0d5a18aab0a9a9b2d3e29c7f8716baac2a53256b0e7e8b15a53852a22ad6584f95b331533f558c5122a961a5c528d72943f9de54a7d6a3bc488fb2946427ec69fa657aa3))
(br 87
(k 7 12 0x539528b11699116ab0ef464a9b58a31a61642d7a285560d244af477a16b12a6aa831123bc859de754cc740a18c98a54d4c4493254d2d160fa995584cae4419733f11214319429334785a7c8581bce2fb13f0b5890b5e84792e7155897c641c5574342d32d7)
(k 7 11 0xcb1e6ab17a2844892f3bde6a961955538990be7fd1cf355820cef508f354b0c928a11e6a92e9192a4d73885d3fd32ab1fe8e89f4757a58a9e7e8b196444ff55855a44f31e632ec71111622d8613f5155bfe66147588f6a70a9459f6c30716b933266a5a6462a3a6b9c5feab9fa5c22c9f3be962c4e64750e51d1d27c4faae9e1192a6a6858969fb184fd56b92329aac5aea3)))))))
(br 138
(br 101
(br 86
(br 76
(k 6 8 0x11b34d291de69d24699de25c8b528f723e95b4d263bcd37fda43fd167b895a636b3fda75321e21f3123f7b548a9ac71f4ada711)
(k 7 10 0x21c4461e9b21e8f8d288a5c43c779fd3626ca945b0c2b6513c8831de9723e7f34931153493a8d37f843cf27f21e9b2628fb4c8f8839baa6229f1314dd351d469848a10eb3147d521ee5192e3f9a49a9de859f469a367594a4c698a31364c51f699de9713347da677a2e12a5))
(k 7 10 0x44447a94930ea4994a1fc4d9d6229f21e21e7f25d56464ef43d4222c87a6cef5284b91f3fcac4c8a5cae230f54b0c948a3b08ef58487a9c45933584fe69a7d1246445a254a4ac7f28c3f946831a651c3c256d33f9163b5469f4caf411ea5292b0a4e5623ca0a92715861eb5))
(br 136
(br 86
(k 7 11 0x2569331c4598e4ad5e6315e7b9374ae521f737848c33c9fc2c7170b24c8f30f9889498427d5e7915e4fc266e5263e9b0f73f92b57a5218e972c68b4cb14879498f94b0766bd2656d308da6d8e579a6236314fb9ba56af4990f47c2bec622d0f2b11b5794663cdd3e20c1fcba9b15e3fa4c4dd2bb6937bda641fe6e8fa2d86a9)
(k 7 10 0x21ec32bc9b3146195e6989f2568f62a12a51318792b6988f8971fc9f9584fd24388ce9787aad8a9911b31cc59ba3e13655d244d899d254f5585f29e962aeb7318787b14b4d55e63a3c57a3e5088362852956af31d1f490c74194e21ec313ec73d8a5a92d318e9f47cc656a9))
(br 141
(k 7 11 0x2d4a90af31c24d52618c8a514aaf2a5f6831a65484896d4d8ca9c2566bd2457c654a29d195e9c420d3e2328491e2ab0952512a557854a7d6a1a7494657aa31134f9134989f24c750a34f9a4548d2a7a49330a749cdc8989318e519ae9f9bcd6122569f18a69a6a26ca9316269394ab43166e89a3e0ee51c4e5213f41d5476a7d2b8c86f1866395e9311f6198e770a56191d57bec57a8e9299)
(k 7 12 0x2d44d9a677ca45298ea91af1904da0662145863fd3526b3114e0eaa798a4d5234cef156ff156379134d862cde96314ef34e569394ab48caaa2961e4c55a2acaf958c331dde22677ab489c3c44cac539a62a58e4ac8ca6d5f7f1a8af0f734d4e4ad5e5b15a47854ab55e63a2caa95a87a6c4987f34caf43cba52aaea63dc459eec30c58ea1eab089c3d52c73b90f106d331c87abd4699))))
(br 82
(br 132
(br 86
(br 88
(k 5 8 0x5192f4311627d4621c8b63c2cab94e9b04bd0e4aef0834f9533bd171069f5191b4b92547d16d3)
(k 7 10 0x3f9a69990b34e6224c57d0e4a23caf22c8b95523d43929fe6a1368123c9a9a68523e8da2c9b9438e899d0e2e8f9fef2610d33be66223371a677cce9a3bd43a494342e6218e31eb71b1a64b8ff179a9d44de3623ec728ca1cce3a44d172268b8cb408e66247cac8b22bd0228c7f25cd34308b1fea623e871fc8f518e44d8fe16d0a4c5594591e29d26216afa19864b51))
(br 121
(k 6 8 0xf711f0f23a25c8f92ad4ab11e4c47123d520e32d11f2558b1c4966689863a4a7dcfc8f8d92d113254c61ec3)
(k 7 12 0x40d0f42d12af10f555063bcd31070b4fac440e6641863ac53e10e2da244dac61e8f09fb0caf4189fc961e2d469abd3e27c6993e1acfb41abd464d48790338c951f1b0a3588ea2bc51ac53e163250ea58cc61f1113358a328d899b4c1aeae69844ee32544441d34caa331d3e1df3308992ad4c78e90b24aa4ccca48afae289a1cb4a1a4b3526a26d4334ca5a8655cd4b62d34385cc61ecb)))
(br 140
(k 7 12 0x8f35cb111ec511e23d8a731166987535c2154323e672b57c4431e8e9588f928af31c23c7b99a7e2225e99a0c58cad96f712e53945478af11f5711f3311e6195f453a8a728c28e7e4f17ca29466f1528f0e20ea49925514284d2c546af41847b1c37830d451ec3488a725ca30a8a1506265161628351abdae15e99a14478af429249110ac715e34ca958a8d3f1b)
(br 84
(k 7 10 0x43c3162686883107317b89b3154918b3187a6447dee1d48925b494c61ecb062cb53187bcc26c879dd8e5788343c9f5188343c3aa7d962568321e959c51e1c43ecbe4f87147d6ca198a4788f13ea31de3f4da4c6c4c61e1dc8da6caf3a89f4ac5263f0f76887a8c3fd0f3b93ecb19620cd23cd0f4ace28f588799073326223e5703282a6ab2a4c6c478f338cb4a488398c3d8b11)
(br 76
(br 120
(k 6 11 0x459ee47d17476a2186f70e2afa18c7778832bda72f25644c9b42e6231c6198e7728e3af30ee518619dca3a0c6c31de66b91276863bccd71e68795e893b6d325)
(k 7 12 0x2bc226622b62e31ca8cc63a86cbc769692ad8a2acc520c3b8af51c74ad14657b5ea3250d71c55e6988b62c443cccb8f817ca756997318b831de7513164a18663b1622f71962d2c59285195e893165e4bc2bc896998b25a486294969cad258889b3bca196d0b2243bb16630f0d7a88519246bd45362be162bca36983bb0cc762828c92a8a6c51b4c1dd8663b169215ed31164bb16231b))
(br 68
(k 7 10 0x18669ccc4fbdc5395f0329234cafb48af438af2dc3c24aaf1a6a70ea2bdaeac8d7246927147c6c43d1b6b834a7c0e3498db5d6243c20e0640e1642e1f250e2aca931b57a8c8d81bc8f629de8b1167f61bcc4f8b528c5196b498d91f20c6196b317b834d47691a65a617310d31c4e651d261ecb)
(k 7 11 0x1ee818af23e1f2507115e6ba8c50d46ada88c72458b1b04f95b518db2c4ccafa18af6990346c3f98f2d1164951e4f88f57ccd8b110d74354e1c51e2bd4616d8a2368fd448da3ec579bc445d1347d5a23ea308b31d8af378831e562c64a8f1066ba8c638931ad5e69ab6062571125af332c6988f6296c2bcab629c61e50d510cba89868d11e2c4e211eaf2c69ad311e6393e57b163749))))))
(br 75
(br 141
(br 159
(k 7 11 0xad6997c9b07d1d52642932af0af4c86b3cd3ed70b142932c323e6b91915b492f8fb4184ca12b128c35d628d928a316a1edae8d5388d24c46936b13b5734d13654853a34a95185ca349b428a8ced591868d0c324cbe4190d53aa4c50d7589722e55ed34cc8435d6a15a8fcecd70deaf4c90d424d73cc569e66bced6217c95a3a56abd262a479ac58671)
(br 166
(k 7 11 0x992c4c30a946557314be2d446ae5ae46469c4c5a88d5cb5ede9f23295893265f60d318d0ab15cabc59d4996884a7e6a10a51a7e3211b3528662a4ced928549625ad25191dab913e57c46575f18a5a95a09395d8c5683b37ced625246b95b590d758c264a15311424569af49898b52b5961a6692349927c4cb5c4cbb44491a42ac5731f)
(k 6 9 0xd75a8d74c89b0c6d758844ac5868f08c9f46991154c3456b14be18c58b4d5f89831946d315ac56ba7c469135498a2c5370f)))
(br 101
(br 135
(k 6 9 0x6907537bbc2248177ae488aa47787bc4552991295a83dda44d9474d5e6895ca3488902445520ea9ba18468b940ca4759aaac44552c3)
(k 7 10 0x57c90bbc9595a31c3fccc1bd72d3788f30fe6983ac45529f84c4c8e95a34d3327e42088ccceaad84c5c5c8ce3bd514f86584884a7cb50eaa92b58e1d41ad729f3ccad998534beab4743f8ea4c8755585a6870949ab5a71f099a5b1f54972256935a92b1a6548693fc7c958d38fa655af7))
(br 121
(k 6 9 0x2128d2e4b10ef959093be261ac7b87b1c43d62c309f89a669f85f2e4485352f8933c4e226b215ccfe3e2a42693f389734308d206523acd61eab)
(br 136
(br 135
(k 7 10 0x55a663169610955ac68725058ce34358949548a92922acd733a658b2b2866b8ab628a91634b556c595d6c5c9524d8c514e929724fd0d560c6af29cc32ae9616745d629b08727e86ab09955b16b61fc5ca3496aa41ae674cb165731)
(k 6 10 0x9f13e95c5c27cd71625cb4e3e13226562c523e22c677faa45498aaf1625cb4e57211f635c558f69f8989f8b815b3355d0c5689f55b4e3f0915a8f8af27c3155e69ab666f7))
(br 146
(br 86
(k 6 9 0x3c458c247b93f52cf7378f123f09256f749858c25ff6910f0e30958a8c3dd09948426867126c42b4d62b9)
(k 7 11 0x50e7e4cda6b92bc50cd355a2e1a73b4cdfe3fe57210af95bdc1ed4e5787fac4388ee3cb15570f087a655e31cd75a8792649109962c3c40ad5564acd71564da624d4ed0aba1bfed29089b26aab84c3d628f04db5d62126d35c9564b5218b92d13e27daf09898b9136b110958884ac484ae48d9aaae1ea3))
(k 6 8 0x1e253cac7fc7426c9ab4dee2ae131721234d3f1562c54671a49de1a66b26d731f0b9359325883ca13350628e36995bfd570f))))))
(br 68
(br 101
(br 152
(k 7 11 0x27cb5485090a37791d0a12a5df2b23e5ea7cf33fccc539064cd210fe90af53ed30a94ae3e8bbdc779460967f28e9aae437ac53e1df4714d2f1862f49f266c67f17a4bd624cb4e4206f589729b28ca1ab225eb12f66aa72d8b51fca3147968bdb4a9c5e94653da626b4f51c2f4ff43b1a7e170f)
(k 7 11 0x1093dcfea913e28c23d53498d823d1f54d25ee28d1b13ed3908699469f3ce12b11211fd361fd3e0a92e8a932a7d46b925634cf74d8f734d4e518f35892b3cc8dc7526b51e24752545e127b82d4d32a6568f26651a7e361364fcb41c51e42d3f2b16285c961f5b))
(br 121
(k 5 7 0x4797a5893f1b27e5c89b58a8c22e42588873bc3dd0f2e9fd52c3)
(br 141
(k 7 12 0xbd87932a70bd42a7c12cd7538259aea730ce28f0778781c5aeb14793ea310b34cbd539362bd26216af4f98627cc304297c6f39a9c359215c9f6af4c824ce227e6eaf2a5473f11e6b93e1721dd3f47d62d723c35da65ca7d4623c479ae8d10a4795535d46b11324f93f27e8627daeb9538a761895a4c9f0589c5f68f1ae4993ea311d27cd74da1669a655f4d)
(k 7 11 0x5cb4c485167ba1ec31a64752b27e98c3cfea7024e87217d8b64591d0ea544d77dc850f4d82dcada6af1ae49869a65721ae26e1e99579210fb90b5c8984b98c3d62a3090af53e6188ea57030f64dc3c26e1ef7172d35389599c35a7d5e21eb530c22d3e3dcd39587b16e1ea725687abd1e43c9310f6993eb925e7793e26d0b87ac4aa842616938e84c6130b4f858a6d0b87abd4725))))
(br 61
(br 159
(br 121
(k 6 9 0x316369f28c315ae314be5185f26cfe58c2eaa5434d50b87aac2368b1bc2870f569feb224294a843faa66ac3077a8c9f5c89906162a7d5a26a9f2428da4d52c7)
(br 86
(k 7 14 0x1490b998c5c95c3c4194138a530d06f6987f6184a5fe4c9094a45ca04a4a52849725d4d9fd5635d460ba4c9fca3538a334cf717285c3d3f430f24c972096f740ea2424c235e521858b2518e4984db1d860791858e9b0ea94aa4d33153f1b)
(k 7 12 0x31cd75a8c75ca6c6997a9f1594a57a2356a5ca9c14f0331e3a87877cacfb90863aa4ab29e1a18ea929dee07f76986a710362aac949dab9928c331c5e9729f06f5ca9e369911d3ee422529b879ae0592654ebd25276ae4878ed4faa446972d78d83893e87846d25aeb5132949dabd1ae30a5276ae64aa3)))
(br 166
(br 98
(k 6 8 0x4f9a431cf746d22990694fad42b499698ad15a3a8b245a6606ab1a612b88aac88b1e06267117b8c723c2226163a7e36a9)
(br 118
(k 4 7 0x1194ad1146d8ea9236b9)
(br 58
(k 6 10 0x568ad88a7c1dead84877c85528b0b92a6422a4ad84b1c5a90931d5b030ab25e9b5c9354bd3356b4c4255a88a32f71364994e2d51e2d463ae53f1b)
(k 7 11 0x42431d967995a2b622a90770fa48c5cef51896a1293638932448d69ae4568a92b58e991e624c8d0d784c956a2a4691f69956d4446c79bdc27d9679a2223c9f8db1d524244f8f746d86a91a6a483fa4c9f849a55a0d34f9a490aa56a14f3bc9f84a8c84b1c4892f49b4c4fc6d7261))))
(br 135
(k 7 12 0x5193430946a707f5594e4d89b4fae4308d35c8b92a4d3518811bd332f0724c8b93095b42d3394c94549861029aa7d56f30a12a51e102d330c21572bd4d81fcd330ab43caf4a91523fae53e14e5596a591e4b926aa9468b91e454bdc5cb4d32cb0ab285861fc2194681863b2ec69b07f4fb4d5a18e5f32ca707d658fe53ca465984639d55208d54ca455863d8d360fe874f9d57311)
(k 7 11 0x1172269f3bc889e629dde5192532d113cc79bbcff3310b5690b5c8a912f5ca664227cb52a48bab612c72be979de4453e2643bd469115651b5c88a7c3f9264c9094cd3ead8b84fb2e16d30ad23c5ca3a6b95b4f3be4a26ea1ab48f18b4f888b50ba40a22ab116a8a9c5c895c4552c797c0c31e22222c7658cb5a8cb49430e5e929971707f6198e5153331c7f65c455a1523f8a988ab54ef7))))
(br 54
(br 159
(br 121
(k 5 8 0x569622c495a36a949b1c548ad37b0c42cef589526ba8c17cc542d1651909264a91368124cfeab)
(br 86
(k 7 12 0x29c3490925a8c538a4a52d337a6c94a4a42caf4585f10f3dcfb97a365715e699bd36990fe4191622c43e863de5e8da6cde22dfec311622d4e42481212ff3faaca887f34d0b988f7b491b4c55226d1d47d1ba4834d6386a17031365394369bdc57a171b949294751b1de4d8d738c961293)
(k 7 12 0xbd5389357c645794f09081a1e9b5395e43c7fb0caf5587da4c8b11d819530cc579bcc38794743dee9b1fe578ff58aae5e1869315235d629b0e6a71367dabe36991498e931525292ae1e1570f3bc6bbee4216249a9c41abc698de46562468ed14e6f4c9274508358926a98d85897a55a0c9b0d74c84dc3d7a51d0f21ed7588d749d7e4aa3)))
(br 101
(k 7 11 0x15a7912b3f9de51951638ad69a64519162a49969c8409357cff1345c3f89369c7d5a152c779c242569330d52256935a86f1dc97d1d6222e8fa6c1bd3249b4c8f899889fd5af7053a348f0ea1a66f222379dd629b3c840aac4dac6122b45591b115484d98e136753f9e431c7745d36f715a58b4d330f)
(br 121
(k 5 8 0x26e1e137117bb0c84a662224ca1a314ba7787aac28c935888f11f1124d52c7)
(br 136
(k 7 12 0x44d5ed71574d893549a6ad0c7549560a795cbd62314d356851ac4a921254ab453a322b5a69957c0c578c534c69834ca797da4c7a59174beaea2a6d5af7146538a32bcd630c52532af15269a9e562da5250357a6434d5a34cce40d46b1286c34d89916c3155a54a1d570f)
(br 86
(k 7 14 0x12709156b58f740d276909b34d0b8488f1a685dae075309394885a04b184a8c3158e698162792d27d94e99a8a6c49aa455b14589694c8994a526d3818d322e9b30c69952937b8ab0c3206d251a6e1f2f10e1a687a6ca3378ab3f8995787b9a63f96987a6c69a4ca313743d32af1d84989957c0cf710b37c3d4f43)
(k 7 10 0x1e50929caf22e8190951c8187aac40e3a15f036b89b29caf0eeab8786b89b29da72114e5598e14e7557c0ca3bdc1dd5628e8d1dd370f97a6469a96464a91625794e77a6642544af20c89d1c948ef29d331d8184ca6c4caae1e0ef2be0687ca44ce3a6b84db4caf87a64206d758c264aa3))))))
(br 101
(br 135
(k 7 10 0x2c4a91520eaab2c4f2428b90855caf4698e6b140a6c53d47858d32f4b1429529f0f728ad32c8a715653ac4f21d4b127c3faad7214e9a94bb69a71154a343f9521d43f8b75f162ef42cf222e9b2a5ee99)
(k 7 11 0x15f464a93bc778ab8f9fc5496216254c85322c499a16b92a53ec705ca363a07f1e51aab2a43ca9e560fa42ac53e2ac84a4c446669f56b4c4be8e798d31fc3f91145cbca9c7d175688f0ba53a348ca643f8a95aa4e56f7))
(br 121
(k 5 8 0x4d84ca2c4c9fd5ac309f58845b144fc2d5ac718a1744c8994a5092ecfcfe42c911322e9fe1eab)
(br 136
(k 7 9 0x26c9f0f743d4e21e9f69ac445cf713662c3d6221eb108363a35528f0ab6295e15f477b86395f5f07f55b161e9921e7b8a5bdd032b681c3d36264755487b9169921ea962840aac97a4c55e6687a7da6ad)
(br 86
(k 6 9 0x156812647910256d4b499325b26681a1e872969f90b84a6642da618a992124ca4e0753055c3d034d9a685ae4698af34c172816998aab818af2068ba6c45b0dee16c319869b18a69aae1f2f)
(k 7 11 0x17a5921eb117a54476b4d569115e55a04439e421f4b2f53e538b52c53640c3cc3d568d15e1af4b45d0b90857bbe662acaf27f1d35e067b86b2b6b5a6c62aac33c2e1e0c555c0c30d360fec555c3cf724287abe5e99))))))))))))
(br 97
(br 99
(br 76
(br 136
(k 6 9 0x21b2f3ec8687f7d841bdcfbbdaa40f683bdd621fc69948a13ec5d8acd425ebb395ef19098cbd1f43c98ab56248c8fa1f31268fb47d0f14241cae2afd)
(br 73
(k 5 9 0x1def13dc2862a16caf295e27bcbd1b0970daa1236839586d1d63afd07d2d8b141a36e5)
(br 82
(k 4 6 0x4ec3fabc4790746cee8fa5c3cd0a398eea1)
(br 145
(k 6 9 0x1ca7b2369f2368f13620d62555314354e851fa5889726d525255b1f0f75386d0efa98b14699e5e0ce36cc4398f23e8cf197e8673ee36a10fa0e67d23ca73c8fd117533ed42af)
(k 7 10 0x23e7d943491334dc45cbe422bca72a69307077c847e86d7792b33d2543151e63d850aeca70ea53abe0e3ec830ef90a33371de8cccc8ccecbb5912b43d1f7e9e60e63b8bb3ea862a27c8b11e4195745542bb15a87abc878a15da9e0e10b494ecf60ef4911e4fceca11520c6a15dc7d2f35)))))
(br 86
(br 84
(k 5 6 0xb69b24427cd257a2283036945060d22ec550ea1)
(br 132
(k 5 6 0x3ca7c3a8753ca6c1e55e3f4ef34a3c4786f45a943beb620cd2a1)
(k 7 13 0x11e20f2111e48c8c48c6cde3bd421fb231df074183794335142fd1231bd1e20c8750bbe926925a2c66a0ea9b91858bf487a5e9b8884453677c8c2848f77c1c1fd36b31fa48dde691fa7793675047c8ddeb1a49111ec284af859363facd0724642d663bd0b839a421536511de48d1f7e93675ac9e4091a3dde694187f10a48c2c4891eef3789b08b79c2c2965e1768323c5886f1b54a8b83bbd4329)))
(br 84
(k 7 10 0x25f010a4a356698c3c43d2e244973dc1c8d94b46e5e284939187724cf623e972223bd267b08750891cfd26679589723443a861e41c8d22aa14fbf44b838a5c12e7196acc0fb2d76a0cd20ba8d21c973b88d07187a5c9f8889f10f4397542f3)
(br 82
(k 7 11 0xa4a32910809dd1643d2e1de774882365ee543e227b21e728f727d0f839490539651a85937290971bd2227f5924dca4fc66368511a389de8c90f395018884adde87c264a1bc42a348489fa3e91395018c9c6368f25a43d1ba4846acca123e5227c971423da2c38a1e77a3e12f3)
(br 88
(k 6 10 0x7e9dc3950f3dc4459a14232851e6363da3c4fc4bd3f91c65fa4a519428ef47a8476a2246d1121f079a9018c91127f19425fa972221ca7110a47a363648d1b10619e324fe132b11f27f0946c75fa93)
(k 7 11 0x8511e11a8583a9c2349723e3625c8d839e6b32523bc8ca360e26c2cdef19888a71191a576ef4784bd2b33acc49897c1cce6911e4fc24e2a59cbc97a7f2333c643492b1673f33c25fa3f483a3447bbc25e8710a6f26acde6a1))))))
(br 123
(br 101
(br 75
(k 6 9 0x1330f08cb9532af11f3f88d87872abc72c7c53caf0f21e7f8891f49aa48d8e50b254c069e404e5578e58f8a91c4a1c5e1ea5)
(br 87
(k 5 8 0x41912a922a44834c1c3f51677c555aa11de4d5430feef879ca9911622487bbc34943192a506a5)
(k 7 12 0x9312641aa4459ca4c506a513622c998a9124683acbc889b42665f15225061162a52622d33311de3a8a91a5261d5163bd3315569fc23ef35884bd1f0f3179888b8aa6c54e3efd07998a2a7f12f4a49329272cd62aef56a1c4bcff3c8fd378fe21c1be86892344bd127f809311bc36899214b72f131979fdca2863fa6445e628507131a2e8912f2671798a361ea7)))
(br 86
(br 63
(k 7 11 0x791d49312688a644c92526f29498135331110693989b44286f3ed2611679266227b15250ca4c44f22bc54a4cea1f69327cd25244f9171120d33150fb3295916caf13f1104d9f7598f9d4693cacc4dc5b244a5a7669949353cc4dcef29cde32d0c499066924a7184932a5)
(br 87
(k 6 10 0xfd3bc454d20d2c55293b15262c6d3e830c53bc6b3ed4287166778697e836a0d529313e16dde991373c932948abcdc314da7ec8d331531bb8899a28992a65e8b)
(br 79
(k 6 8 0x832147922c0f34545bbc3493226516c510e0d31124d0620c8b50aa44590a4449bc8c5089988c543aaccf29b)
(k 7 11 0x45cd44591147d31a98599171f44692fd1322a67d9e488a2d42c51064dc8350aa421e8fca49911f7991722f0f47e2279a288ac44223493cacc1e6231797a6c25a7b91850ca52d83848cb41a692a124e2a1171f72bbc1265b0f27ba1888cc5fa2228324d521644890e42927437784c4f25b24c3ca1536a7))))
(br 76
(br 121
(k 6 8 0x47c98c3c878bb2963e4451f7fa5c4951147d4a7f2629289723e50aec44af66a23ebb7f89717662c1e229f)
(br 114
(k 5 9 0x5785b3b85b53d0c5dc7d0d15efb0718f90d5387d4351f4fc6c14e9748e5250d0d5891f50e2b11)
(br 135
(k 7 10 0xbd14e77a84988a5246ef15e6b9286397d2c8fa62918bd928bd2865e9b26248cacd0e4a8388ba9c9f21a98a1e5ebb08d4b8975793548d3f1b26e3d97625ca1c9507157a5a5f31318a74962e4551b1fa4698abb24620c798aa6d3f11)
(k 7 11 0x25c47d2ea508352cd64d85792e8acd48ac46369f23e07d8fa6f117f841cbd0e05f215114d9e49ba8a41d237ea847ea5d3e464fd3bd5e1742d9fb35033a34a14fc8cff2a64f9ff11088966860b7194dd421231986dfd4ebb))))
(br 121
(k 7 11 0x4688d3b8d2a9252565092f53b9292928662c24a988a3ea508d1e56221eb35091f1430f23e8791a43d425d1378f87b26e1f1154a1c18a46aee0e18a4893787aec26e6ebd44847d0f2e93788a6c8885ecd5113c9231b598488893fd643baa418a449fe4b090834587f4da154a9f0fd508713fc94a03115481c545a1c7c2874992a3eff589254b43fc4420c9b9483bc950f84a148d90988a5a8f9c54a97)
(br 126
(k 7 13 0x8aa128ca840cf23848858cac44bd2648c9333aa48c84b92f47cff495988aa374916642c654e0baa1123439a49311f4391f3fd8d5291059d2e5e26e46495498d8111a4cbd6641833c66469b22ca492f48e331b42a7c27ca1548a110a4bccea72d88891aa714ea4a84f608d59d263614226297c456279424a94dc3c29d1a10a97588a74892f47d0908341c851ee5e91c6542bb)
(br 131
(k 7 11 0x2ec43e22106ef1df0f50a1c404de44454a861e971422f437d0cb30da2dbbe02142ef5d8ef17a50a228d2a61ea71761253e29441a861e294bb1769f13e52a46321769f0a4c6d19aa9760d3492375987a9d1a21e29c58a86474909643cde52ca4489771977a1425d4a29c294de9712e117115494aaf808970a711ab3a4c6e1e71)
(k 7 12 0xd35912e4fa9a3ee4624d2359d248f8a7a1a4659ca42ed5e294b314a494f8971664ba7d2319046a9c9b1fe9758834a32971367f52899cbc4cd2eff12e7f548a71fea15d87fa343fa947f8973faa5ca50c2f54e8d1434ba94a10975297a50a6c3f90e2852ea98789f4247925335166137295284dcc61e2349b5d853ac5cb43136248fe163455d95772c650b11)))))))
(br 135
(br 75
(br 136
(k 7 12 0x9b0d284bf420343349432ca12a51661015268a26c8f29e919c556790651c55709a192b4c5097eac42528aaacfa454f3a1813682a4cac3e87d57cc5fa990e5bd8533b6562daed406361c53650d311da7d14ea13d8b3166711372ba027d558a5ca51540596a911e156a9388ab1576346d32c5)
(br 101
(k 5 7 0x9aa64348ea91aa49a952e514e48d528d1ca948549c602a5)
(k 7 11 0x10ab110938a948d1497fa3e57a64808c5215da47c76a151a264296924d5da8572c6c8083dac4c52a5da4d4a92aea64b42cce24c9565d9a42edda8546c1c7696249552212715285d95652a64295361bd35559c63e2248d2ccb1136a5429131375350bccac8988e2af548aaac4a184834a84768af3aaa6925044ad422a49957d2458c26a629284a151afd)))
(br 83
(br 101
(k 6 9 0x2a43fa641c49b918fd838848f2fd98a14388719a9fa8f1fe4ae46838bd294c2071a19bc1e66a21271a1bfcf1b49ca890de3c494d2478cc507338fe8d)
(br 136
(k 6 10 0x2964daa459cd42148d3484da1459d0491a0e713c8a58489b235524cd0c8a8992bd0912355a960cebd10e3b959e662fd)
(br 126
(k 6 10 0x1350f33127e1e66259d25090d246898a1433a34f220c7923532bd2624c5524fc9ac1c3c92b4d4d24cc54b3a493584a843c8855087928532af)
(k 7 11 0xa515f230ce54a86ff0a53483ca13232950a23d5e2144c952af97ab43491e4c4a4cfd2d163093b50a1a45da24769e42367e3ca657a23c9957c942252925254bb67e15f25524ed2b22b6930191c6c558af1e422499789c66a13f1b2365b13242aed1a54899935a1aeddf07))))
(br 87
(k 7 12 0x10aa1156284da8f2623be2a990618d89f659328903cc555a1b542528a12950a14acb448890f2509cc454f2559fd3337059a85fa1e48a90b59a855a2ecab478389df2325677c553287032d5a2ed0a690cb569e53e3f4871fa77a154214377aeca9aad1e196ef44865a7c8921d52071a4bf49aab265bbd3307)
(br 79
(br 131
(k 5 7 0x8d1497ea4450aa42a4c219d1b1b0852369e9bb2c448a123479478a1244779e5323bca12350abb)
(k 7 12 0x2229914aad13655bcc2b488aa62acb13242aec8d9cc80a4a568a14c92f4951b4288523d0188997170ad8a8a48ab9bbcc0d2ad3cc456645488acce62228f214995da1c6597a8883cab45ea6488996a909b4289b4394646142ad3f4292ad2f4f226d52525374cc44cb8a892b2c79a3611b574dd96bd448ad215111223c912bd1367e9119ba856667))
(k 6 11 0xcb1154dab4a50f683879a0e42a8499588f34b4425faa154896c8d073955a87085568ef509564392525711286cb0a592996ef8b8692841a55a52942469671b17aab27e4cc96a434377aee0e8f)))))
(br 87
(br 131
(br 126
(k 6 9 0x4792eb10fa42a8425d6220c4d4cf4950847d255a6916219cb18e8348d6a14f86908f22e9275569e421d5a3b4c5065a5cce754faa42acfa5087fa7f1f1feb18e89a96c2d917233ed5a1164b3ed7699)
(k 7 12 0x4d499bbc8c9dea1202a90d23bd4244a3c21c8f348ef1df493c84d4ea8b54ab49a9534fdf64d5de9915227e322b44b91e44a94a911eb128a6f809197dc6c25a9290127e47612168513e5dcd6ae246efa2bc4778ef2a59642cef25d321f4892144b956991423bd624495283aa841aa4991de2a4717d9a55a13242c64c51334dd423fd06ef5d81bce2891de998e84652eb108f34ab4349567faa60321))
(br 119
(k 6 9 0x48c3fe2a919b453a945894a18aa556a422949978c9416c839884caec41cae2a91bf42568945436a672343931454a5ab848d162469f44aa43e8ee78a641a41aa1c998aa841ca4741a966ecb)
(br 127
(k 7 11 0x1dd3729c1de6e53c543bb944485da5d3255e13250ab528c52ce422cc95a961247c80d0c1dc7d9ba662b1107daa6468a87da94b32124c9167114a2af0948526c505141921454b345aa66e2ed4ead256203579193709f2b647578482b5161fd214f8991214faa6c73705d405521dd3256d5e2acb1152ccee1672b538ab266bb2669fcad2efd)
(k 6 9 0xbb394ad22a56c4456c6c8d890a859672bb44c9764f9151f6b31c448eaf250a156b2d0e1c4cb47404334a8596445329f07d4caed2efd))))
(br 119
(br 93
(k 7 12 0x4866ef344a7c0ba42cde421ddfaa125e899fe033c85128aa7e6e4562e991320db1747ab40a18aa4272cbd3222a69212855683da641ed3351425faa71fa3d90a484ba418bd2b44548a20e42a1478449322632d4682ea35449ec99215425b27e2153599a7683539154b442ccc143219b99c116a10ce8d22a79238216428d9bd5d3f07)
(k 7 10 0x1fa1363dcdde62d73765aa4929151edfaa71373d86916c9ab2e2aad15a469094bcf341a946595a246cb4f8b11caad0ad65c8d0e1e6ed3fc7e9961ede6a91e6418f39ba94ee28456a1caba7c50906404833cd52529de0e15255ca15699c15b6b50c1c528a51fa83a0eaa41c7eac63a3b441aa4a5799de7e8b))
(br 127
(br 75
(br 126
(k 6 9 0x2a4b145cac4ca9225711157493c888ac4959e6a94591f2b72b84ccc425423cc8b2aeae2aa79a3a7711e59a36933f2920fb2b88a3e5452146434d2434c2542bb)
(k 7 11 0x2c45da34628bbaba3e992ae5dc24549332ed428f89ad251f4c95122cab10a3ed433f2326291abb90c1c214a147c8f9433527e5083b9c63ea990933214a184bcc18abb4c95213207d5da658a3cd53633964209f9ba574b8481c4f31ed5262d8c3d8bb4cc543cc9fa187b62c266711))
(k 7 10 0xd69f0404bd47c462e14a8f264eeab1322cd43428fd5e915287090f626556e588a9c2aeae156fd0ab7ecfe0e0f399cdc2a6662a42851a54cfe424cdfb074fa2c44a2a494fd918fd4cc236433f839114962e1111e4a14cc544864a4dde68918a18aa127e8d909337ec1d3e12183a8492846cfe0ebd20e8aa33112222657a2566750bf54ebb))
(br 131
(br 75
(k 7 11 0x4552d3f52158c7e923446876f1237ec7c909fa9f202294b122c79aac88aed1e19655bcc22dfabb8f888a640fb115494acb4fccc2a5e63cc2863a4fbf4de18af152862c9454c549da3e20d424fbf5db3f0a18c9015498a13f19525fa1626f13e1c602a50de406be4fbb4ee1fb351626f0a780a948f93b32e025d93eed4692d47c918752454a37d25f71b)
(br 93
(k 6 9 0x3f462ab4ab921314fdb79219faac46a841db3f1e29fa3d1a7ea9c5589924632067449332124676a451a28478a428926491628aca448d2461a692a126a46d5191a65fa9f)
(br 141
(k 7 10 0x13f106405124689dcfd226f0a7488a52863a3f4c55688d1de0229c42ab48e906a133871474ad20d0145a3c469325488351452d5c923150190899488379da9ad7c42943237e844af491106fd10a55d968d458914d4ed242489fa6f092488a1549fa244fd46c8cce9f)
(k 6 9 0x2032314a830fdaa9e680aac214cb4698a20d232787995721ab891b2cabaadfa9f18a7e8e23f50623afd1c5563c4859e7210a1379535588385bf53f3f))))
(k 6 10 0x1533748c545019199e3649485265115d84254aad0a972c44369222450191891bc4e64bcb71b24a8d8999a81ed1b1b91a22bb538f108d47852a153f1b11b52b2c1531b80c452f17))))))))
(br 85
(br 131
(br 87
(br 76
(br 62
(k 6 10 0x17e3255e62fd1732124255dfa1fa5f10b8aa42cbaaa7c4be7e31921172fd4faec699197e93f2e452e5e9f9c642d71437884fa47317e9a70f09fc2d378c8b932e42e5)
(k 7 11 0x7f06f18c9a44ccb21e5d93e4d3f87e8bb4749b3744d16a11158ea1e0ea8b6b9c422b1d21a4fa5f0f0ba9ab94fe3956222a69c7469b5c3f47f1c68669c3c9a10d728ff8e89998d3e7f2865488ec56168b3a9dc54ca9b691d43cbb2c64a4742db4334e42495fad743ce28f))
(br 71
(k 6 10 0x34c928128440471529431927e496a616b494048a7914229b4929a83494789c501529a49795543ce5404d2a91522a61e0e319202a9908a90ea38c65fab1)
(br 56
(k 5 9 0x2e4a9ac4a516235d721fa750ea58c05528b0b914a3f5216ba1f53348a58e91d35d0143d6297)
(k 7 13 0x691e4a90d23c902b9172b10f22a45d962b93e9029f05d1a481a4a840fd9aa7c94d1cd21a5620ba6107ec3ce5a98349fd3e8711134a2d72216629a54a0698aa0c20cd28b508a51fb4921669ca434cfa32ae502a310b34d4a0c6835091d1ca2a4eb534b8fd0fe8590f4cdfa7d0791f5fab1232465faa11fe588fd3a8754baa53ecb))))
(br 105
(br 127
(k 7 11 0x11f110f64fe522b68f9790108fadc442b52e4051f4999c5497a7e1224c91c4891a245736532e92fd046af67e23ccb9188897b2f17b3fa58a9244489c45d95a4c9223e95280a3c2e4d2469013b8468fabb162564d2ad88a5e6721)
(k 7 10 0x1625295a8b10f2cce24c5968d0d2912642b51d8f90e28f3f89891c051f2668aa428bb2e9e970d25e8454e2bd4386944487976bd2f92d44499a86a3a7e27f29a7af6028f04851ebd9f89110f91a8e8d968235722349134cb40ae8b25d5a4c861134755cc7de211ab512e469594887d1c4774c92f50d0b0c226d4d731f090d952247af5fad7))
(br 135
(br 114
(k 4 6 0xb9202d711a524b932cff351321674f21e22a9)
(k 7 13 0x4d42b4b14566b492624c686081a99629727c8d9aae41fc5aa36a62a7372274762ca4a4a6211392a5f4928f317e98a52d573ccf144415a7f4f9534b94f21c469431333a874923f599a8d70713b9668f0be9fc39e4ac9523f57a2843faf44fbce9e52626405214a4508fd5ecbdaf3f0b9a78a7ac5521474f0e29a98a54c8dda29e9f50c94b144f8bdac50e89aa5e72d))
(br 93
(br 126
(k 6 8 0x92d242063eb925f190a15884b98c770a12a949284ce9f348a147c8f9429f4cd442266ba84bd9788ca85fe0a123cd3491231ff4b33ae63e8b)
(br 98
(k 5 6 0x5089f4cbfc508ff4cc84ac83ba04aba7e6928652f1)
(k 7 14 0x8b90a64508794ca9c9703eb95329f23e2e4ad4b50e9d84ecff23f5934974409feb5102564d2ad1da535fea10e57f8f139676242ff8fa66a23fc285fe4ee7e7b21a5acbc5c9421f49dcfc3eb95329f9a9fc889114c88f27ca49724cc5c4cc4c5cc7c438b63bc95e227c8f1fc349728704ca86a2ff90a344fc97a7e997f89f4bc284f6172692f4a14fbfc3fd3e998a888a8447a5e4fa65cb19)))
(br 81
(br 159
(k 6 9 0x1f4812263f4e540676691725293258952770fa44c7ececd20fe99132a93b87ea448d5ea7c484715e8c5284bda78fd1c5019da3c1a4772f8691dd3e294b1284629a51ed7)
(k 7 12 0x8fd44e51e28a8fd3c515a8897d24b92a65a729dc96852cbd478f854cbcb12ee2432fa79a51e8b2a21a448c7c5c952cb122bd7e89110b3e91abd7891f32c9799c888915ea2e2a32dca1a41fe16b908ac44d2a996a7c969171dc8bcb42b9621e7770af4f34a2ce5478408811a65a97113b881d9a4bd439fd3f331ca45ca9b5e3e394fe54d173951e4d5114542366a628b93165af107f0d2409357258b953f57))
(br 75
(br 159
(k 6 10 0x9097d3b13ed714a1ff29252815a87ea357227c7ea3552276c54c86b8712a5ff213f562771476b890ac5fe2a65a23aa797cd78f8fd1155ca034d10156acc4b5ae8e919809c67669)
(k 7 10 0x11f4ec9abfc445357fc845467610e1728d6bcc4a8cee3e2b49f65bf45ca3a23e8751d1a2a56207f34ab53f2d1018b93e7f90115a9f19632d3efdba87fc451f4581a4fd4fcec3fd32569e71f13ecba8858c0458ab4f30ee2c572889960fe6956a7e5b33))
(br 69
(k 7 11 0xf3404ad02eaa622e529e1c4ad404fd111569fe5e284bd287117fa9c799ca25e5b1a47eaf4be1a4bd0b15498a37a787f2a47b1525e9a42a642b17fa3c3f5fe44c56a1c5e9428fbfcfe1faad1fa5f44c889425ebfeae9f11d968fd202715e8f322a9094f0ba78a117a2a5429f898b107eac642a10e21c5199095923a8ca42677eaf5fe16b2f25a8fbc41432f54e3262c84469421c5215e9538fbf5af3f)
(k 7 10 0x1ff1f284cb13e799549d9fe56847af6023fd3e3fde73f1223f4f15693b444cb809e626b1322aff1ff372cc809964d55a45531465faa8a1d3e7925e0b978cbd5a53d134ee0227de72d1fe9da22478a49a55a2657227d96e5))))))))
(br 107
(br 126
(br 159
(k 7 11 0x28c1164bd95265ecaca9a76979474be328abec2e6ca1dcb9a49210ba3491b195e85cd945c867468ef492333b4b92569bfc1325f498a124d4616a772f5a62d46924d2e4d50957c4c7f8af2f5492e9495a83ca5f49426cb0f05f698995785f12b4c9b5460be990be8d1a41b5462643eae5e65727d164748d01ca34815c9214c81cae4d3650393a9025648134ad4265da40a7d2f1f)
(br 135
(k 5 9 0x1092d4525358f8bd9286725e561a74997acca4c5452c992e50b2e8b914940a82ac9e56b31)
(br 87
(k 6 8 0x11e8110b47ec647eae991424dd1342c3bc7d326d04cd5e261436983aa7eae998fa5c292a1348b53c8691e4a4a057315)
(k 7 9 0x26e466762136595bfc212b9b2884a04459a56a2ae994fc7c979152a284a5e3ea30b19bcfb9791112b88a5c5cc55fe2648d1162e523150b94084d4c856973650fa56ad4d2978faec1ee264c49a89937c4e5e0971ee3292cec8a9672f7f88d2644091a5f2925cc544686748acc3492b4eeca4fa5e3ed3))))
(br 121
(k 6 10 0x36d0c5aa128d0938496ac521296884a4246a4c0d2b52e4e21c6431f0b53891a58cb67e97212485094fe6a47c44d2b9fc258aa3)
(br 136
(k 7 10 0x25efb1239091f8aabc132c5908c584850b162abb051a7e2e8f81624ca5e77217fb4c69a86b48714dd4a5993724b438b8d30f296a5f43808282a4a5d8b2b0628b131613254bd0dfe1334312da1c06470f)
(br 146
(k 7 10 0x15a42d1f1165d8771ec6d69bfd332115b090a36292f0af4ccfda625a9faec4cb4e2e12ec514a3cb4c9911a4b94aa38fbc44892e9684bd0c8d11ac534d46294b54b4338f22447969af458838cd5433150252abd1e0c5339a6772bd330f)
(k 7 14 0x4fc596624756591c3c5992e0f3411c6925cc7c9fbec2ae8fc252e8783692349425a6ff1192333f36913091234a19fa1e5d2044654296cd4f68a8770e2af3154a28c242a162aec18b4950c3c8f92614b1f24de2d3568d31f6518c55d9a627e6d57c845d95e47da6f114257c3d332f)))))
(br 127
(br 75
(br 136
(br 88
(k 7 10 0x2870f1095691f3329255e86256fd286928d312693091258fa572123869ab4484ea40b14b34f8712a487a12c5a7da4ab9fa4a427c4fc268619d0962c961e154a9314fd34c9a85ba4c26663f486aa41ec8f2aa12c534e435b)
(k 7 12 0xa9204a50992b4ea43e021639ba3ea191c9ad3e2a3f43891ea914922e59ccda6adb29a41f50d4c8fb1f43ea034d17680c557248490b4d09629ec999e687a020474c9f48f5d88f59895964d31330f0b30962a347e8fd40875548fd3151a0fe7e9a6695690f29a26bf43e8ea26c8450e6f1521e43c37c86c669b15329f))
(br 126
(k 7 9 0x14323c468ce2a4ea18a994f8aa9329f9d9dca39659b9a619c8e92147692f39f890bcc58ab6ae930fa162c53886b13e7d5c83aa6467232928712663b433b92547abc1e4694f96215a692429aa4ab1b48b1474f32961f44d4ca7cee2643ccbb92a3c5896a71468f31e64fa64a4ab4a58a6cdd35ab99d731f)
(k 7 10 0x1a69f9a62a84a4c849731f03ba3d5e0d28d0d2ad18a464d35c91f4689f3ba66422c42ecd28d21e770d2ad84c944fe3a055998fb9fa6ea9909474cc54cfe4a48d294749b9350e28d2a67f21092d94b14767f09499355463ef3)))
(br 83
(br 126
(k 7 10 0x142bb0bd23284a857687c8c22d42488bb8c89bc0cf21e4915c833aed33151422446d8185ac0cbd284fe2f48197aa4d0c8f1623da85173f0a12f63a0eb092e4849fe661e42ea460622250e92794261eb3)
(k 7 11 0x4cc3cc3c489625287942433cfd1b03125818a8a2a72a8503207255da64498a488b8494922a9f9cb29424ff03a1ab4a18e5213433f856c243fb9451d1633c660622b43296426867f879155dc443f91a1327f23606cb))
(br 67
(br 138
(k 6 10 0x314d3202a91015487f315422a54a7b1493f8a49e5090ea34ae442606459c6862127f2ed8aad09f9d94b978b98f8912844993e791231914987aa49091d27e92b99bbf42955ecb)
(k 7 11 0x22c7e8ad23622bb1fa2e62265b4d030ad5d8cb578cb698f32b61e17657cdc27e4a9bc24ab95e69c65fb230ad1d5fa424fd21272ab4fe2f4a18691ec21976b6a7c461e22c753948f21238ab45c8912b66efd8185491a47c44fd69acc11ea9889112b4cb81834e2257aa61e21f371e68d0c5569e665c7612a5))
(br 87
(k 6 8 0xcb22c27c4453e673ea6420d2650937659234fd47054c967e77478a11ca7d1373e9254799c475962c67e774c9b42032520287b2c729518ea64eea5)
(br 71
(k 7 11 0xbb34c3948d69976284466923888d92c0c929fabd9f9b4a0a5e47cbf1510324ad35a90145865c5479a022d64b3f3690f0d387c052559854c0c849fc80a2d4a770e540622109a1a6acb257110ee4d57a18a6d338599e4b725878a1a76ab859a46a2525519fc960620690c957717)
(k 6 11 0x55dfa672f4cb1760fead698c58887eaed4234d963b9ec3b8a1ae4c50bb9ba66222ec4ca2c7709ad24b9ab8a4c3c5caee6e677e826f57349427f142265fa8b34d5a65c54889e622f095683fab5a6b3))))))
(br 135
(br 75
(br 126
(k 7 11 0x28f250991a6922e6631f25698c445cb2c1de9288898934774453e2e596792caa395952479ad731162549729b293138fcfc62858a0498d1d238f89f48e221d5970922632e664dd251525c87d4ca7c40ad6a62c492996a9264711023eae646af)
(k 7 12 0x1a4a49731f1da50c408f2c5123478c544d32ed8f8b92a4ed9683cac4a52a49957c94918a922e2be474380b2c525255b5524b45493363628b92925c88b9a4b92c48d3c92357d0ca7894a4b4724b1732ec657aa603110b922284a5a714383a8fe2d4cb46d8c56972871418f94765a5b139a867162792e42dcb4589dc58a471132d3623e969c416e3e1dab13bc94929731132d52f3))
(br 83
(k 7 12 0x2c4692f48190392a64529433490b34c2e49998d0ca581ab44693208f468e2794250e9a83ca13434c53623c9969c44468859a6991011a685cc4be89a3446a6cf2265153fb2c234915c9324944c91b311234745696331a1ab28710313e91c4446962cb98a6c50c4cf2444cb28612fd)
(br 87
(k 7 11 0x11e4c99c2053e1728126d9651854d1d1e42c1627da3aaefd4ccc4339235085895291a6d962853f518a109fbb64a24b473b5237eaa51e07da0bf5310fa0e28f33c8d326d0a12e4a9888a96585a94279102b911e0ae9b36aa5fa2225ca92fd0a1338fd13f111fa26ab6d4e22573ecdc47c7ecdcfa3f5434bccb369dd33150714782a64a38a3c85a8654a64ee28d0ea5)
(br 89
(k 6 10 0x444911020b17987588a6cd304da4a6efd3c8f33f52267084cdc5097a88a1217572877e869285115691f0f28e8b1cb511948338ef630ca3bd2e9218b1184cdde67f)
(br 138
(k 6 9 0x32c45ec62a4c509933a6e6e136b92a50f11131524be2272f42cee4fc7928247cc52869218b538899e6e0a988a6b4929288ae50efd)
(k 7 10 0x69a4232e16672225e9a65da1c6590b09951b15e60792a6225ea1c519dc9fa962f5119b9112f454b2e8e184752c4c5ab99dfb3124a65a222b426537110fa4daf44d89ba4888a6e6e89a843aa461fd02cb338a9152d32ec34d024ca8cee2f45097a5d4443f51169c8d0e7b))))))
(br 139
(k 7 10 0x4095a4c8b92666b2f04cbb64223c7778c9476897455461ed1525da6cb0f6162629eccb4b89715262c5546314974557622a792a490a2a9922b0169c4444456cfd2e08f46c44ad26576244932229912ecb6988f1227291123c6f0df135da64cb2aa45424d373f2968626cd314a4c9fe6247ab606a7)
(br 126
(br 75
(k 6 10 0x2ba642d4b9bb9a45aac4549534c962658524e33f0e289d5ccba39d41d562424b9408754cc7423d621f532bb054a265c9a4fa2c4f21f4b94083e902b9658a192b51d23ab9f5329f)
(k 7 10 0xbb1023ea7c1327d4f8ea571dc5d93e87206173534beceab840cfa994742a7633e9029f9ba8e6713e4c51d4ac95cbc40a7cce264672ec3e86740a7e6e15c670f2409321e43e8ea991728133cc68e5f116264a92b8993b90e28443aa491a6299109589154cc74ce136a90ee1dc9a993a8a11164dcfa47a65766d))
(k 6 9 0x26e5f1b4a51e2974948a9e22aef1929214549194af197a64132f1978da8aa3a265154fa8c8e8974f8b92645ac8c485a65c8755aa5de2cb)))))))
(br 94
(br 87
(br 76
(br 105
(k 6 10 0x4adde2ee1e872464f9235d8a510f2387d5c778939f867919213f51b4bc7790f3be62674490f52d1c8592f9f90b4494a91b5c91847aedfe35e1707)
(k 7 10 0xa525f2341c7f92625f0b2167ea1e6d988d727c8f176a7918a70ee53d544f8ef5d9f62a35cff21c9f839e441e4641cfd7f89b136fb3389b87853cbc8a92f3f512ff0fa4dcf74d94f235d840dfa90cc5236b8fd2364c65e9b1161fc895d9152243ec8d373721e7fa3635e4646c8b83c853e6f))
(br 81
(k 6 8 0xfb20c1fa834060f3b23a77a4c8a96620d4a20e0e29441a163245443acc486030720e835cc2c41d061dc1a50d41c1cb3428691deb90ef2530b3490b5cc1cfa9f)
(br 71
(k 5 8 0xbb112a50f24054aff11b445022c63235cb33c87fbf4ef1fb1d2370135d1293)
(br 66
(k 7 9 0x2cca525e24d63232323ca7c1e4b998858c64b9919660aeff1bc419ae931669085d0eeb4946629f44bf44f844a7d4a0fd44a7d0b9f89794e6f24c1f4b37b8896ba7e471b0b337901438ff08941cbd0b528bb176b30fd45a3685a0c778bb22dfa85a253f07)
(k 6 13 0x3fd0b59a24a50389b4b34980ca675ca4d0250cd726c419ae931fe48cde1626f4d86b0ff46d235d9bc54d2f48d768da1695b4d3e4dc98d1c919494c656ef35cff4999d12fd)))))
(br 83
(br 123
(br 127
(k 6 10 0xbb2a20fe89b48f22a29da7ebb46846aed332511623577110bb449668aa2222aa5b5c97aec1b5632b8cbf4232a8c050f528bb4062acb)
(br 79
(k 6 9 0x10a7ecbd231294660e11a4dc8d3248dfa1948d22a7988d148ca224462e41c23d6b25137113f647592229984a60e855a894a03073f915445fb3b)
(br 107
(k 5 7 0x11146c27e8f21e99928a1c3e232304caec8b4384296c8b4991b21e990f31123288bf4f72f)
(k 7 11 0x45c3d83f4be9333cbc979fb2309b3795924a88d249b19626d4992a23174bcf6094a23451113f647592c9ec97a6d0f0f2229594392892a244da1492a228d918838b4ca54b2fa788512f44ad483a227f9dc042244293b47c8cde1cd2f11a7ec8c7e91e77cecf61fa8911187996164b341d0a1b47947a3450e4643e2e97a650ebb))))
(br 135
(br 60
(k 7 12 0x3b4ef46c2ed3e0e27793f4f0ef98c4cf62ed0f0729298931928779ecbb83a36992467fb2c26a7b0f7472d323169a18cf0b9883dcbc33c2e820c619cf72f0b665bfe923fc10e5b98c8eb2fd0f627c21e63237e9ff11)
(k 7 11 0xd71129b0891de78a64f71707b39885234894d9669f252226630b3fc26d0b4c8979ee0e1174caec779ec9b92885cc43d9ff49262a499c91d65fb3f0bb8399632c50e0277c1d0a2e43bd1e65a264a2e6232d1fa9a9ae4d8671ccaca92854bd3e1327b0f66ba343da6e2e4d4fd11a565fb4f35c2248d378f64fa6e461413dae480ca6171b))
(br 141
(k 6 9 0x5645650a4cbc4236925c88d26d13010a3379174792108f19d1ab510a458cefd4fc1c0f72f1bc9f428232b5a89c444c851e10a4796c8ca166d11942885448bb1cd3321768112b33799c9f42dfad7)
(br 129
(k 7 11 0x4452f438debb11947676929554ac1ecde4994b1d2ee5e49616ef12b2a28322a672d841bf51619d9627e4fd332526ecb4444c9664dd12fd5dbfc9fa224fc464de0fe7b3ca7f3b42c2b3374ed664ee2a9fbfdfad7)
(br 93
(k 7 10 0x4ce5e9f88d4b47943921132f10a13491233bf53f0727e26511918998a90778c5c2662a9282d9eca5a7e0e7ebbc48d2532ea208d4cc9446c1e7e4443cb2c3caa29f92faaa662a5644be476f0d2565128b24623491a6489a599dfaff)
(k 7 11 0x65a7c4ed3e97bbc83a23170fda88f2ff07ea7c484fd4f8214fd98c4e173f83813e46d2e0f2112146523ac88d27e864841b5631949bf483a225248ed65fb337fa2c9f90e2033f8582367f018b855d3f3dcbc8ac5c8ac2ddea3))))))
(br 107
(br 79
(k 7 13 0x54e0e2649b79c845c883908f39bbf40b24ca6d0b2025191a2a2156614a83bb483bf424319769fb2f1da52bcc5cc2d171b16a0f24c86f42d141be369110ab531835a642cd0ab54688d2648b21437a4442ad53623e95bcca587b9dc1cfe20e8fa2a8c8b392d2c49519839bc8da7e8acddfaf7048d32f74864a246f74552188885132911225250b018d885cc5150f2b311f46e9289a25fad3)
(br 77
(k 7 12 0x2cad46d1ee87a942032f8c912117a4a327105a91b3f91a2f0147c6c4043f9ee5212f91c6c97a46f78cc445d9a681892a5ed38793f29447873244df238d892cec5287b9fcbc3391e37c8dee9905a9157bcbe3240d0f4fd3223f3b23e7da820df0f9889323e87a3667a4cbc8da1f0b44bf44c833a6423f5927e3ec8d97a3f4933a26362469911e37a461c43f8df498fa25eef3)
(k 7 9 0x87a1c8923c9790f919077fa0c468fe8891e106ff2466f23c839fd322651909b491498a88b83bfdfaa108b07f22e0e79ad4444f63b48942b4d4a4d4248f31107f7bbcc4bcff8c83c8ec0def3338f64da4bf542b3)))
(br 79
(br 105
(br 123
(k 6 8 0x11f136ef1364487b2943fd76b30f23fd668947c941648ca9249428b3454f2455331122a12b8ad25120ff44d2566fd)
(br 139
(k 6 9 0x10a3e91b1db2559a8c2ccf311119428f221d2144b2c7787b658cb0fa2c922429ecee3b5234553624a7f2151299)
(k 7 11 0x5d28e91a1444b2cacc9511226224855663609159a8c26d128f928a2a92851e6221ec894cbb459912246cb266220eecb11e4d8ee9916643a16899887b454b3166286bb4ad0e89a4bf42257622444aec48513254c8b34562250c44a2c52512bb7e8872428929443c5596ff11225e4c5fa8922a91914ce0abbf62687cc5153b84d8f6fd22a91b2d0eef)))
(br 93
(br 68
(k 7 11 0xff3dc43de64bccb3cd0725e659e7517f9fc8b89b9bdee9b1079088f06718642cb9283fe42674ca347b858cff338cb3cc54f79bbbc2265d3fef251c33bfe921fc259fe9199d1a1dc4bec67f99ca4bdcdefd)
(br 76
(k 6 10 0x3fcdcf70b1cbe2aef0f78c8fe1ee87c1c97a0f15779e42447f19e0e8d0ef3c91a8f24243e6e8b9ee46a6c9183f9163dcdc77c5c1e69277bde2a22c889e49a9da7f921889fe0ea1)
(k 7 13 0x2d50a1ee6f488cb41d421f44d9de911ee83a14a3a6a88a467f87b9fe8528d668d2cca423c59ad52223cb34287f20eef06783bf54204de534715fb19379dd6496919ff0707bca50a1ef2992883d64ff80acd1a690f73788f2cd1a2362219437a448d7e859bfd073f4809db1b08f2ccff26e46246b583bdd0b1908abbe928c8ef2e88f2ce4a3dc4796698c3d0a11b0f1fe2279)))
(br 101
(k 7 11 0x246fd13b4dc9da0e0e7f13622e0f1b033bc4a5455de2143e9bc21a691650a1a4b93e91b4ca0c264fa8d83a8c1e477a164da250a26483a14fd1070b03e9860e8d518a11133fcee1e67f99c799ba2453e1650dff1511379c1cff0f)
(k 7 10 0x2221fb3f42c358fe46d2e0ea31721729b3388d5190183c6c26cacbf522284851fa795889b172aca8225753a4bf5121faad9ed0b1fa79a6cff0f01e66b773fcc61ecfe2151a25f632932b0e71b7e89495948e3291222a123536f7))))
(br 119
(k 7 13 0x910875291f251233d9474990efd25621e5e24a9b4ae2ea308bc3cf7509033dcd3529150fd5894ad34990310b3cc1fd1325968f348ccf0f0ce3ba2e43b4c4565e4ce2e87bdd362870f22a45da69320620e2a41ca5968ce41c2662b1769a1d46cb1fe1074c8455077f99dfa1538abfd9628289a630f799fc32d078b88bc548ac1dfe79a3d42224994940ce9998912f34d87722a3dc5c2666283bcd46bb)
(br 123
(k 7 11 0x8f12387c44fd08f48cbc43cf34d880c5d0f1353f51922e7fc3d431521e79844a6e024063243da6a547b2c7e91a50923112f34d92322e26c5f23e4622e0e9943aec14a4dcbcf63f5267f951224aca2244692a126de62ec1ed370f1a650c1c4bd360cf4950bf50e1e4798ca1e6714a448c656a0f72569a9422292a36464445ac962e4a5492ec914065e2921b51a8979a6d1eb3)
(k 6 9 0x7990f10e9114687bcce246d3b34e02b3080a35e611746a8d0ebb2468a94a21eb121ea120634e1ea5478fd34c699fb231a70711a7ea3c22e8965a85763f443cd352a3d66ff)))))))
(br 88
(br 127
(br 101
(k 7 10 0x10324af708f92c249584fbbd7669c84495522a495bf484d0d4e4fc3c88aae27687699570e246a9c69906af81894a34d311ea908f3a945809374ad07197b82d9093887116d528f27c54abe1ea509f7e94b55cb0aaf212aefd57890a7c586427ea1da6213171a69f2bc2a48d2da9e1f2308b4f827d33193bca9578af6989bc85fb07)
(br 93
(br 126
(k 6 9 0x20e99151919215460e871de2970733a3c6988ccdd42598a183a7c1b53228444c7cad212426428ca147bb791926b0911f849a657c84a248c57a232b1214251950cdc9bc7cce97)
(k 7 10 0x11109f83a142cd038888592a3ca892f446d2818419430790a644c842c8d074391e1e683a145991f114ba347988f9f88f2d246c84848852851f90bcd2e097478670ce8f1ca975095f2183bbc25e224cd071669f429111063d9a484a155a23e20daf2507d91847e426735c8744cbc9988725caf90c1d32d3))
(br 89
(br 105
(k 6 10 0x10f11a4047183822c6d2a4f7112154a8709dc444ed33889e4f6267112667eced0a9f1fa4cd073f50a14388a2c84a155a97)
(br 75
(k 6 9 0x18a424c5a1ab427c62ab61251480ccdee87c443ee430714528a5b7ba1e215210b6f743d1a1267ba1e7154bcc4fc84ab492a7ef34585cc7c87c46564fe76fd)
(k 7 10 0x42a34a123c7e90139622a70fd53cfc4451a549117e87ea845391e10e539ae7b39c46570f14e50dae234a91caa710f46b5cf64743dc3c2da3a87a9dfa21d5a43cfd494458e52da9d1f030933c9193f50a2b4fd39842a3cb6214a1222819e47e93756e227311e3f54e5b3d879a23451013cd1a6d16c4663e88bf516f7)))
(br 87
(k 7 12 0x24cd312145c8c69a460d69f4b90f126b525ca547c944650a3ed433898a4791934c62a3220d528f52c4427e7643e5646447c848ccec43c83b4a12908a120cda4bcae7e2aa23e3a8b08f92aaa8ca432b91bf4107491a71199885264711ca1c506fb1ca1327527d018c8284974b292a2c8dde27d528b908832ae4755590a2dfb07)
(br 83
(br 69
(k 5 8 0x42542fd08f928215432183d245692b4753f7ec0c164f74681d4ad404f7334ba0f11)
(k 7 12 0x9dc9511276fd19c9712e9304292681c951120650a22fd959cc7b8f743c87a068f92884a14a5a56978890f1ef2307ba4e56977e96c728479af3b525079084ae433b7e907293253f44ae131199943284fd0a19ae5b95892d0cfd2a6b711878218b72f05ba49339dc942133b92a32fd28a9985b9d88cd148b95333adc45ee50cfd11988a94398fd9bcfe067b))
(k 7 11 0x62c84f7112264ad4591110f24e5e1de4a35c8788d6cb191143911909fb3b3d89aa93092121ee6690c9427e999ec7d9171f90c1c47d258488b1ac418715693e56e027b998fb47cd703b9ee675b0d6459333dc1e4311119446868f84458a71277213d9574451f35bf52ed3))))))
(br 121
(br 107
(k 7 10 0x26c8fa7ea3126c709b9f92b0c5898c595cfd4623d3f09f9192324e7ec542d8f0912e5993f51a1629439a7c5254a10644d269a9fa8d8a2469f47d3f28c88a466727e8fa5d371b04b96c1ed1e49b1d1a1ec14323444e69f628398b7230b54793f1b0792664a504e2166790ee338339e49e6d2d497a4c7d36f7)
(br 99
(br 119
(k 6 10 0x93a4c75291272309789923246cb98bf44c5231acbb1ee922628f65c3c6587b2769732dda4986597c28516871264bcee47210d2508a125d021dca132d4a4ec56e7643cac98c4d2709)
(br 84
(k 7 11 0x5190e2368311b3dcda529dc328e2b349cbc4b876c94f6166438769dd2f259688725c83889970f0993b51124c91a22cb418fa9f24a0ee2d9c43d8b725968929dc419a6764ad230b71b11ab324a38a95260f6f70f70788887c8c87a95968f)
(k 7 11 0x8532c4cd2d4ee0e8f1217690a509273f2524ccbc08f25a4e9223c5f4c897236935c91124e135f0cb226939884ee7f214444bd4248cfa49cc5320939fc843c8cb3e93f49cc57224b3b13f3714249cfc368cb3e93f49cc612fd0a39685aa4e5e495318784c5da499e452a853f0b07ba1e49cc5324fc96c3e524fc89cbc91bdc35a370fa48a113e50c8c9889fa4c4443d0e47916a51311c5259fa4e12c5)))
(br 119
(k 6 8 0x27c7721c4f84c68e6747c3c4d841e97212430f478fd4241e4ef0f2260ce9f8fa5d0209f7ecc5251324bc85dabb)
(k 7 12 0x1e488a46cb0873c9fabb23628a889db414d81e65a51509a1a6c88a12fd5da5c8797643d3e4fd2143c87aed2f07085439421fb2f47c315494dc3c50c9ba284dd24c5879fa8f126889369f3c88b16c88bf48725a5163e88a6d2e0b680a3c4ca1c508ad4080f2ad9696c4793ea19190f09f3c92f4588a6c88a3e47e6292bf5762a27ec7c7e90f3d90f4490921ea952a3d96f7))))
(br 79
(br 126
(br 131
(k 7 11 0x47d3b0ceaf18e0cf4787b2c65a16518af32ea617685216af21ecbb4a242eeae55d3b3d94e9903c9f4ee1f55e15e339f4831da1f68a7965ae4217235788365aa40a7509064ba38a132c5c952af918a747ccb2168d996af37c84579962bd1f32c25cafa3cecde55d1f2bccb4bc57997537691f113aba768514e29d13aba84b688b1acbbababc3a8a142b2e4719)
(br 145
(br 140
(k 6 9 0x2aa643d996479e4852767d176265722bcd365c7c5786729c7d69bbc09b9ba8493ab92b8f931888832655ef7)
(k 7 13 0x34caf15e1e596a90ce55cd34c84cb1d0f23ed3428c73dd2622469aae991124d99d5e3bc3c9a70f65da43392618e796583ccad5757ae49b9521067d5c865932d377c843de9aa2895c7c698f65dacef728b0f98c4455cce6592b4dc3399647c7d8e1973519634c9432ee3318783dae22af2b29cc44995e4288f34c95ef09))
(br 89
(k 4 5 0x8492f88c3c9a92614b3ccbe22f7)
(br 75
(k 6 10 0x46c88bdc4c5095da363dc3ca595734e3618e5618d771f02335757cadde7b91187892a2cd32ec28e625ccae3f531378d92b34e3e2ec7b7791146def3b)
(k 7 11 0x23f4b23e7b8f241cac3c8798f8a91e61ecb069c7e96444af24e572f0af32dde4acd38f8bb4adef5318e34e3e28f0f65c2c9d9190fa62cde9a4de1628cbb34dde2c69bc644be63117b842d9688cc61e7b0af879515361234cef90869c8434eaf130a30decb28e671dda71f06f0ced38fbdc47e8a4dd962bccb858af97c3e6289)))))
(br 123
(br 136
(k 7 11 0xa59e48d977450b33ca135b14a4b8f73b236d7059a147ba28792145dc1ca51ed8f1912e4191e43c41b1cf6a910612e91a0e36212c7458d731cf6c50f29194a1e566284a90b3268b3249312ce1e793da6c4d9164c8491670f42891a5e691e43cccc9794948d2fa283bc352540666490774392559c3cf6d3)
(br 86
(k 5 7 0x498d750a6ca4a12c513645d230f32fa28690963da76859987b26e1ed3)
(k 7 14 0x3d91f25cd445d366998e879bca2a32514958f6c743e63230f229506127633786f8b82130f2d576770c677a1495a4e8e24c8591889296762247b45d3b15e20c7742d1c3495e42c8d332529a5989dd245dcc691c650a12e37d348cc8d331b050c8d3b8d916276ef5d863a2c319debb4c837d25291532a66363c644591943d76ef42919232a11de54d2454cb45a8a963cecf707)))
(br 119
(k 7 12 0x2151f699772f1135d95f071a64b8d34cc8b91799d3428d2645e6a34d4b57658d328e5292f332d453531a3a16a392c24978d3658bb1da49b4cf60debb28c4595e5188fd1d1765b4d1245d2e15e224549f5a6cb91845b2cbb246af83c842bc2be46690d32bed2ed9287b15ebb8394722e24a7955c7b0f6d3a3cc457c1c4dd0b579a6a512169c8d970f)
(br 118
(br 135
(k 6 9 0x44c8526411e49a08b0a66431b0a9a4c1c42885a24a923e8208fb4a24b28d325ed2999089b2a451932c5132d3a4c944c8f20f6791f55252499629a711)
(k 7 11 0x44b2c44dae32e2ea31a6858a942e0e0f2a988b942bdae25c69cbd371124b9a72532e3e42c85a8cbb25c1f532d317669b2e2f210378c7419a645d2e91c85322830b26d7218f414843c8fb11548264856bc848388334d2f6ba8c42a2225d07b1b1e331b))
(k 7 11 0x16a48cf31b0a4949889e6371722265c3c3e90a24685444f222e9192383a164319063c1e5a35cc72bc32c42abcdf07908a78a39d92157c1cc709dc650ad78d8af246cb87c2c639462bca583841c1c52c3d9608f63c6cad87d50e8b0f88aa465921498a4ab4cb9194528b3388859a8c1674991ab40fb4f50e46cb4461e0f31b214205118da8daed3)))))
(br 73
(br 107
(k 7 11 0x6737c0cf714611aa309fbed46d372818b3f7da8c7dabc22417cdafb51b4e42136699b4ad7bcbc5c869c5d0b90a128184ae469d96c425a60de9b4c9b447b1def25117698fb31caf23ed390a122ccc70cf4f14a8f14aaf8192f1a7230b391a6c91bec31cf62bc97a3ed3369454bcedef11)
(br 99
(k 7 12 0x26f3f1ec7eacc779ee1667123ca17ec8c81909929096583da3432e324dd3f849b426851424b946865c649fc24da677ec744bd3f48e362471b246af0da11e62c6cf72f27657a273f7e8fd46c659b411f47556767b7b84784c6073b3dc944b8670ce6d25e562133b3dbf44ae6291b2dde831de85911256cb7b96344d0b11e57aa637010ef236525c8831b5322128d8891f44c8d42e36e5)
(br 123
(k 7 12 0x22e53e5ea710947dfab3262cb1237e91b16b2f3f6564bda646c1c54a8f2362334d48d3195bf55e4ad968310d34cb32be2216c52a46af0b6b34786d12f36d3597010b38d92f2773125e91abc97ace22e512e658918daef24698bf54e4253110a38c8c266626d0be9d8328e343a28717ea5da6ad)
(k 7 10 0x42d46698a9243231522cc8fa4cfe37010a942d3f51a0616c978d9434353169b944ba925c83690b4accefd8e869a2434e92712e51172abc459012b4e542489cfd461477ea0ce52b60655ca314795a172140c4fcb525d238e93b48c40e8f2b41bf55e40c95a5f212563965ea314a919214bab415b1784b2c8c8978f833d1c8713144a9c9795853919a399cad91bf5a6ef))))
(br 133
(br 87
(k 7 12 0x33bf451d572630f4db2c35e468390952a147ea1e34e0e10f98d1d2f91a6472865cc61e2644da24ce3947e94a98c3e6e11d4251343285315385094652a1443e6232ca791a658e236996b8a51faa1106728851f602405218ca52a32423a9ae72a660e6f08910620e5ea55188f8a3a9f0387cc433c8dfa48c81903485de8908381a12a5658a323297c8490bf60e87)
(br 99
(k 7 10 0x35d0a3da3432c98872cecde7b4c88527696a067b32d1aa7087c0d1a2b501252e510384a3432d1a879ca9937a8c898ef50a5a44e3e41d2f242ad20e44d4656cb4de8b10f51a5e21e2ce3e7310950c8dfa2959687)
(k 7 11 0x6743c19d0943a8c43d4240c1cd330f4db5c0ce6f8d8cb1bd2f6992f8184c885569466f9f84b53f37a8c4fc67276a7a8cdf1b098bf59696b4e0e25b2f10ad340dae28c1bc9998a4a1bca556c0dde25a65d052910e5082ce4b418187b2d26f65d3c285fa65c247e86f65cc61ea7)))
(br 139
(br 67
(br 101
(k 5 7 0x2ecc740c808a1a12a377b4c698bb4492b222ad11f4d91ebb9883aa8b194254af7)
(k 7 13 0xf30f40d0909b2d9665dbdc4d97634cc71ee69a6c7b912bb4c85d9bced43d034b405bb4a251a77952e512d6b9ded351cbc0b6c72ec77b4e425252d878bb8183dc3c5cab41129b4651e2249b23d32bb7bc94819a6424d340dae40d2d39509639310f6a7a92a2bb4549a65d4d3a494334e8b01878fb18e4050f5985b0a9adc3d4e7b10f3394e28b0f69a6c1727d26d3247aedef110fb518fb6988f34d7707))
(br 61
(br 71
(k 6 9 0x88a4b0310321f1115a5b7bacc5a89a9532d2da9c568a9928712b435ce33b349258183ccd4c54643dd1b80aa622c7119809090b6f777aec4b50963a1e16c3bcb638c3deecb)
(br 75
(k 6 11 0x56aec27f2124af729e4dc6e9246cf7107a29ef3f9d869c1d25968f72034f889bc4b454a6a4dd26360ee76d264a514a2d0d352a4a29da9b88c3c34ca2bde768390f4864aef)
(br 83
(k 7 11 0x76a8c518d763cdc5b04caa48d2d8ed5188d638b511a5b7b97c19ca38d93f818992358e28b01395ee6f2ae7bbbc425319a899549352a4e61968915277a6442a068d99688a369e4d492a228d6b839b2d370f)
(k 7 12 0x176a306711137c0c36a428da4a4be223bb4c284774c9491e6230f4d890cfc53636234d39f93c8891a69a6a34cef0f10a468d32148d96884a36225f51b5c849523146ba148790a88a4a389112fa3546c7))))
(br 55
(br 77
(k 6 9 0x81a3687b5c246599e5ae1434321f1146d2ead10343dae2cc97167415da3c43dde53a8c8da068790f778388bba6a248c90f84a95eecb)
(k 7 11 0x6995a3dd3223434ce69911a2cc9d96da6858d87b891a625f87a347b9a687a2596a72363ec529ad8e46cfb5986740c80bdc4054ac728677c3d962cd768f2760ad96b1c90b4df64ec486772522669c45764ec599c4a78ee5265a53e22406768d12da7a76d38da5c56d03658a7c845ccb5f61cd638d84698ac729c65bbed61debb21269b2ea611aa708d72b1c84a3e76a3))
(k 7 9 0x1330f6ba6c26d3243d9621ecb44a9c1a72d7da362cc8db4cbb428d32ec5f176ef0a72ee230f4c89a9a677a155a9705296d4e1014bc6c4d8b6f724a88911526364dc3d660b73b212405531b2429686bd2636fb638c705b52bdc98877c845b4487152c3d968f))))
(br 145
(br 67
(br 101
(k 4 8 0x1a7071fac70569428b3f58e3f55e3f5a6ef)
(br 126
(k 7 11 0x10f10f88942f71ee879ded30d38391f119a2a63117baec779a62b450cadee42498c461ea711f1ed2e2ae8cc7c17c83a3a5687c45320d30923e88a64a9478298ce47c6447c2542c71068e877945879ac87a8a4b958837d9160fa9923d76af)
(br 131
(k 6 8 0x4cd0f1f6f721e21e7b22deea70f6404e543e22404e543d0ad321e1ef1f1a70f4c91ebb0ef7b890a1eef359f65d880c6472bbc99202729c516af)
(k 7 11 0x57c850f2322d2a2cad0f98bdc2b70f18ed77b896a122ed5f0f17631cbb2d90a57bdd1f2518e87859d25091429b099b492da494384b15ee12197b1ddead1093958e31cd36b9435143d8afa1c061e2a4848af1a6bb394d79894334c6bc668b5309db5e4a8f909516861af458cd7413254cc53bb493bae94715b0e3433dc3cae89babb5e120716ba1f43a2d25ef11))))
(br 55
(br 83
(k 6 9 0x31cd32026bbdc23dee1ee77a3e965b0fd4b58e1fa5b8785b35c6ba033b7b9ec0b70f8895e9b2325550f35dee464af2873b445fa0b72d444af0794690f69a16031b0fd6394f13184bf61ecb)
(br 87
(k 6 9 0x9b06b20e8b4b90f4d9c47b97225ce22845da5e327e87ea5da68511650936cb04d9b4909f47226c7d18da699)
(k 7 10 0x87c1cf71fa53d3b8d86b46c9b8789b1370f5d9213f45155a8893b7ebdc9692d8992da7c1da69707ba168a9084290f4c95a9723d762367b87b87c443dcd35696c4bca2c45ee524569333746636a14d8d346c3d95a34d0b0f59b5c215325989940477a5ead1962b499508e41c532569ed1607145c1c96c6c9d901888c5969ed2e101a4a14848ce80c44a124a253079a884bdd8b2d0fd87b2d1ec7)))
(k 7 12 0x177070b628a969e45b59bdc1faef69a5c8d93105b97a3dee3f533276f7779092a695c44cb13646c9b4b911399df210a139acca19433bca9a48f73f4efa288dd852da7a265b87a9c285364b816deea72f89a91aa70e29712e50a6c2151a4d8a750ace1e284879ee3de565b47b5c1fa8b0fd42cfcbe152a7149888a7429968d25e1e0fd3952f3b242cb7792d28aa4a022a6762a65a6912d87b2d1ec7)))
(br 67
(br 157
(k 7 11 0x97a8cc734e42d70fd9788f6bc0c2564bbf55e146e5424508f2fd109519fa9763c7c3f452b2d5e0f6fd32d8e15e4bbf4cb6984db4cc71faaf81bbc979296592911e5d8ef56c264a31cd712ebb11252b2e3e4bccb1f6979ec4d9a62bcc72b61254a9457a3e9788bdc222af998bb2bc20c7557977197e87307141abc4055ecb11a7eaedef07)
(br 123
(br 61
(k 6 9 0x10d0c765c645d9fa69c3c4c61e8ccd44b4cb94a3240d52a510f16c8b53996106995d9316383684f1b5528d2847e936819e46bb4d6711)
(k 7 12 0x51c2cca798cd442a9441e8b2d14b0311e4cabc63a8acb06595a8b52811a69c468a8b838ad4cc26cd388d14c7222fd59dacab98e196a51970714a59c469e2cca519707a28a123c52a145d842aedae14f4b56e1e95a640db4b4ad06256995db2e626308cb2d4a15e8b32e0e14e79234d31faa111a508ca35da7115985d9971f0a3a66a27ec64639fa132bbab865a34d3a2c466353))
(k 7 9 0x18ee516657bf45d9572ec96b4daefb0cb639a6ef0fb2a74b518e51cafb32d5e22290a34fd5d92d444af32da7071963f5125994a256a916698bf58e0de52c74d30f6c70ad9088b34e3acb77c0c809117e8d31a6bb83a624061a11e54a9c3954e2852d6b9a6a32ec4c6565dabd130f)))
(br 99
(k 7 10 0x3f4ef0f746cde8b166518ef53c728de77cec8d9117bb5d4e444cb4ed528d0e24ecb64ecd79b8713c88358cd78790323a90d3c5d9cb3b77903197631ee81a374f35c88ade3ececde991164656a4b4f24049a86940dda88a0cb1c3d528f)
(k 7 12 0x8951aec16dee08cad506404b687bdd9611a7ebdc90bbd768f1464cc2867eaba8c418de2da43037793720c8c96c3689bc056a464b6a51fa40cce2d9bc2ce0211b3b2a5cb117b8672a498cd488bf44fe8a98a6c4c5fb1387a9c3952d7d883242fb9f88d4857628cfb6988d2cc9b34cbb2d4418774fdf669a8e3628c1125b5388d51977434d451a6cd38785b26c4caec699112d91187acdeed7))))))))))
(br 118
(br 79
(br 87
(br 76
(k 7 10 0x42c7ec1c83bfc46d8e46c3fb2e0e32c3eaec9b9b90785c54358cb42cee26291d5c87c54be792166590f2e84dcbd1b1fe485decb448659f4659de5d176459360ea11964850b0f1484ce9b0ff3bb2d12d324a83889a46fd41d161377ebfc3ec3c7e9fe1f647075d8b934c5cc8e363bd9697)
(br 101
(k 7 10 0x4da16525fa7f91f42d2377a241fb2377a5c18eae998f1455333f949465fb072623f60e4b9151de85840cc5fb0723e48dde973e8ff41c919233ca6cef2af0b12544c4ba6f1fa485d98bf512b908324933348ef34d12a5)
(k 7 10 0x69c2d1b119224baa12364d84d9125d509234baa43c923205761f48122636b90898d91b2ed0b4660e42c55e3235da71b52a144083b90659d2d1b42cd2083629a74b18a69c6c47da641c2d121271b0de41d070b166812163f50b41a2572a3)))
(br 93
(br 80
(k 7 12 0x46c72a2a2664311136cb17726e6e46cfd3ce270f07ed362644d2e2a6fd32e2aef09bc3c12e999bc85e64859611533d2433c65faff0ce3f879879331de911fcfdb194b48cb31191e49998ab256487d26ee3cec737399150fb29465fe11b3126f2921e468653f9fb491fa8b94d3ec662707)
(k 7 9 0x58d59968a3599a48d87b25da623679a0f5910b2996a44468535dea3968970fd33a34798891b3f4779114c5fa7d18e3f9fa41d1722f134ba3596b9286989360be4853177a5cfa0d33d87d3152f1743c1f5cb078883c9a67b1fe8b9a63cc54358fa0fe7d3cc1c45c469139ac1cef3ea5d9699))
(br 89
(k 7 11 0x136a112214942a6ca4bf5430f0de469294654210a5c9bc8d20e7ea861e7305c8d2429bc42d0a8d216444f61ed4e3f4f3a4a861e7f18a5c8692e4de20e6b887879a51aa31468390f798a3958fd28c44a32858da5c22e6ba8e5a4963e35c4a54987c94fd1596ba3f1b4288788da14a38ba9622d3)
(br 92
(k 7 10 0x11b03c9ee230f08d47dfa3f52e132975149113288bf63627e8da0c3f656222fd8da5d46d70549ed0b838a38f8a926d1523e97a464c656fd22a2a4f64bc6e2247d1746c3f5e626e3626e9f9bcf1859ed26c703f60f33458fe2620fe6f20cfb07518729fc46e8efd45c2662a47d1948dfaef4b8fd106992164c5fa7d0fd918fd1f60e790799885f53d6383a34205fa17c6b46a5d8ecb)
(k 5 8 0x1e480a5c8308d9e51e4d9071112e41a4c24d060ff3bc951b13687c45a6c5)))))
(br 82
(br 87
(k 7 11 0x264cb196ff1a64c88fa46d7499257f8ff65d4c47d2643dfe1ae93518ff65d048d9f6237192a64616cd34488720c3948343a25464645390635d12d342854a32e535c53b4d32394d365cbc4951246e32494729071920272906895188720c80a25964646bcc5330b)
(k 7 11 0x43c88a5af314f3d9271b079a1f2547a348d89769b143950f46ce24ee0221e819a68f7f848c6cd33fc246370711e2368d34d0b4290b3dc3d4e3cd1b0f60f74942c3c0df1b42b4c8d9a64be1e34d0f439e6a36b834bcc8d9e688a928c9943cd0f62a1608583b9497a771b8c9bc4a5198d8718391916447aa64a35c8d9530f2dae58892d2a443d23349534979a358eb3))
(br 76
(br 87
(k 7 12 0x13f6ba4c6394e698d74990e35c8731917231769192532c7e9cb07258bb49507176cba9bfc729262ec3bd96e535d0f9190f246bb08f5dc9407d9bc5576cb7f95c35d0f4d8bb3951643ce5083b2d23508fa47aedfe31ca71367d9a6d749840c83b2cfa47aec18e6a54a3269b950f2f23298a424861e48d0725e9fc6450d1f65c85ca48d3114e92c85af0b)
(br 93
(br 61
(k 7 11 0x10f1062fb1c97a1ed70fa81bbc47a1e1fa977f8fd0fb1543c4be32e51169f92f3cc79bfdcb217782399c9fc5c7d0fa42a0c3f50f9ba424d6ba843bd3f9890f6b88d1e231ea2439534ed43207512d95427f212687ea1ed750e4a852c8ef19691cbc65a06ff3189f9fe479373fc5c8d93b9f9ff193f483a2e97a7e87d0c40d3f7f9219dbbcdaa7)
(br 151
(k 6 10 0xa704395537ced4e50c547990f0713627ea726e98c54de31de640d1510a88c1d0f651de638870fea731e2a29c8783b2c44c87b5c8727e31bfd4f23)
(k 7 13 0x87c8c23d0f4d98a698cb77c5c9f98e879def321e40c47a1f111decb8b90f798919e6a132dff5321e43dae29c24b5348c819a69fa373b539be2e11f1741d0f438ef79865a0e7f23c97206839fa0f27f65a9dfe6908f8b9de3fcf39f91b31cd743c3f54eff9188da9c8522e87c4477b2d2e0fe47bcc87a1c7ebfe0e8d)))
(k 7 13 0x12e1232b91a97a1d0b14e3a885a374743cee29f2f496064ad0f889ec47887d24ee23e22f31e64192e9363aa44b9ae23ef10939fa3e97c644990f7987b97bf44bd26ef1e298c2c396468a88d3da6d8e3fc9d926206553d9192073185cfc40e5ee50de97a1e28d116bc6d4eb9)))
(k 7 15 0x2c66d46d23091bf50311f1b36a0c23e3647dfa1258da3e468d2227e9e68da5d8ea90819fefd28d4e1fe9fbf43c5154fce23f93f7ea8dae1532306f9f93f194752347d14e4dcc4d7978f31e6fd779ec888d77e88bb95967991f8da5d8eb913b53e361169708b7e9cb037f82352e25dfb3f6b8469e6911e6b900d636cfe4a9bbcd1aa963acc48490bf5ae0d73e8ef35d12a35c836a3d52af))))
(br 121
(br 79
(br 89
(br 123
(k 7 11 0x43d230fe629ec3f91a4248fd25fa62cac2225ca92fd2928d14948b14be23456692fd6bc6c2d4a17e91114242bfd1a2458abb23647d1105f3c8cf1b9b87725284a92850f31126e17692a18786746c3c90a50aee469b)
(k 7 10 0x13f4b87f11b2114242bf450cfe6ebb13b85897a5848c811223f975e33b242ff5dc1c4ed4b1fb1b4b8f142484a348fa22fd11246c6d46d70c517367438a59acbb4b9492ee0e0897ec6c439febb044bc50f0b142488a1449113a9633f879215769b06728cd228cbb3b846d468d88b166f0f))
(br 93
(br 127
(k 7 12 0x2244852e994448f9134451f4c88d478ef3f5721fc485ca84bbc9b92e7bbf425e427b8977ec7d122248fbdcb52128d629a44a56a3bc47d2f514c91e3f4f71214ba6512850fd5c833c1cfd43d1acb25248cf71de62cdcf6246fd484729091de46c84bcbf4cf370fd9bbdd1223e89cd4fd3bd2e0993f8cb9a9371cb3377c860ea1)
(br 131
(k 7 9 0x79142ef3145a93b44d4221c96ced132ecd45c93b508a1224898f79dca4b946869226a162c8c3954225b0f778a12e49287391cec7892d87c4d1a0d28d2858a810793f9724ec26a263d9fd421215cdb4509215cd5d1a2858b11)
(br 145
(k 6 10 0x21296a1c2851a143377e8a162b1c42489284b9265fa11f3b132a4a1d1a1cc87125524d33b6289916a8528536f7)
(k 7 12 0x7912243cef3f502b910a6590f88a643166e1bd377b9de0b9286633721e1e7b14d44d21ab89993ba6c7e6e26a26cde3bcdc3ca1e1e28a489fb3723613662a463e6f07943c3dee892763f4ef8988997250cdcef3dc4de270f113a0c7e6a43c8d1ee225518fbf4879094b626ef4087ebdc43c3e2297))))
(br 99
(br 92
(k 6 8 0x83d6435a0e4a4f7350731d8f7231fa548751ad1b1112e4fc3ebf484a36a93da4c4690f859377e8879e43ac2552cb)
(br 84
(k 6 10 0x7b20e89907350761d4613dc8ca50754b897314d64051e07b62cdd071124625c89c1e22a11421ed069307b2220c30991a0e6e8386b184899d61ecb)
(k 7 11 0x45a64690f6611e40d307ac9021a54a242691e495c249ba7e83ca66a7f09f9e4429966f3d9210df292421e65b598384b5432907f50c254b0b10a32d119889b9bc9bc452e32c4c4eb112124deb26191bf44c87b20cd21ac95a167322d42c51514a4fa5687b48d8a1f46b0c53da0e7610d34d640fa699a87d85ca44191f494288312e3d9f43da3d2620e52d4c5298542b5)))
(br 101
(k 6 9 0x11110c7b20cff070793951383c3c54872c8d337783bca994b961e97022cc5351594d513373c9074581be4248c8199bbc2af633bca99496344c3d2eb9)
(k 7 11 0x2851b3f48b096a3e6f23ea17b9fca30fa3c87b9e44ba4709429291ef531297b98542234c503f9ec569ae7e972464592f1b0fd1fc91b14f6495493590d49491cdd06f72b24fd0725e6a52a8cd2b512e46a161659f9ec8f9494465690a5c46d2e4591b51a25fab9)))))
(br 82
(br 99
(k 7 11 0x4598c25ce27b4bc8489942469a89fc23cd21292ca5d9632c97a2d42ef109888d21494a65e8b50b149690e42894a12a12132d45c2c24c7f50892a6b2924a4addf0947ad43c58a8088dd440be8d8da1ec5a48a89fc1a5268d1e229e6996b149fa1f0b948a49a55127f0b11a1fce21163fcdcd2c584acc25ce226e8d1de87a5cee24c7f21d6625c65ad44b9a465cbc4b51ba8a524a5de65a351ea9)
(k 7 10 0xf728c8d8468f7297b82f91f1b51ad443c87bbd2e0b72942447dee87a5d6acb27e879fe11234cfc2f88d379471b6b91f4bc4697c24444a530f46a1c18a5b3487b5a84dc3d1b10c5a96d1a8f10f4be5a1a48d8f852e528d889fdeeb3))
(br 93
(k 7 11 0x13f0c647c1c4382867e31cd48d3f52eff11f7f91e18c26e5e8b43bdc23c4c5fa628ff11072c1cfecb5684ba826f23c97a7e3c49ac860e7f50b1c47489a5c2a2a189a3f317e8852848eab2989e61e19cff07b1b51e4d5071379f88d3960eff3fa842c72f47cce23f3719e7e639bc47ca17fa5e42ef)
(k 7 11 0xf728c4b93f2f9fe37ae41fdee12b3fbdd0f10f72bbd2e3dc395de975cb2c4191a4b92910bb69313d93475378be21e909bc26a5dde0fe378e577a5c48d317e98b110949b5163f47f116ef4ba8441cfe485de1fc90bbd2ecb5688f12e7718a3f91f110f747b2c3b90647a4d52c7))))
(br 101
(k 7 13 0x3dc84b4c0ee8bc0c849a70f0758c883959094a61e0e2a924b1980bdd1e4248c8da46602f743d4eb51a6418b627d0107137d0ca910ed3a296a25f012b49fab8712a49ba5680895d4d07197b8d3232a19bc69ab49ba0e062b42d6871d27e1250cd32a61eaf)
(br 87
(k 7 10 0x9da1f0107d9a67514269b965e990ea1072f27e52466021d434a5ee54c895b941a5528317752d530147c4428697359151a71122b494c84c86b34da43f9de699865226e95cd462c94185167d8811ee614f89734d0e12ad202568fb8e93e264a90459a49f99d25cb07)
(k 7 12 0xf7126212ad88884ab48493354c453e5ab4c212f79d9294650981a0ea71a67b92b0b669a460640e1e1ee72ca421e6fa1c24a1a1235e92d356822b4972ccc4ce92d38382855a7293f091528b1524ae12234a972c0c28647c2656424f70f1294648d2a4f62028d45bdc6b93e40e32266a2d0e520f68723c9f848879ec8f54b4e22b3))))))))))
(br 90
(br 82
(br 116
(br 135
(br 133
(k 6 8 0x1cd4e52ca4c7dce5655f57cf45457a4dd5e4f41a6a2bd538a8af444a353d73cc412c6f15945e7a85a88accf5410ee578fb29ae87d4f62ad7)
(br 89
(k 6 9 0x53cf4539af490ab1ca7b7fc0caf11235d3613e7f9dd170ff3fa9c1ed0ad7a8af45165e14f3d27a8d988a922a22c8f9eb4e5642423d129b08ba8a128d1ae84b4e4ae7)
(br 155
(k 5 8 0xff3cc7b17aab0855391f559968d1fe2ac7132cfa5e855b5d1b43196a9)
(k 7 13 0x1fe73abc8b9ceab0ee17dce1e69739d96a91564f89ecc5ce2ace76ba6c25cee4c53d738ff39c8f9ceab6b8739e69765a345593e44c5f32c8926c8f73b4c26caf32dfe23e58adb410afb6ca4fa5444b9fe13daf2946895d147f9562ae3e658f17395f414a44da3e4fd43738ff658ff2ad5f518686bca43f9465784f6bd457a2ace70cb7995351d568b9251571f73c244253639caf558af65bfe7a71))))
(br 114
(br 107
(k 6 9 0x11347c8fb4c44abc8fa2e698ab5793c7f9569712f1b15e2be969fa36f115e47a2e50c8fa6dfe23c9fa172911e4887116e7e2466f1945c4dc7d6f03)
(k 7 10 0x8f3bc2c069cc69a2c5311233b9ec0d4f171268f853d26269d91957c1c9d94645c97509963ed3b11aa30e6a4996d3058cf612978f90712225cfb1f57886ca4a0a7a4bc46ac663171961633d84a631f81adc11fae91f549fe6647d2e4ac22cee448b73e8e31f07d9ac4d5e2acaf286a7058cc62e5354129a7b26e3e2bb0d94ade06ff))
(br 129
(br 107
(k 7 10 0x13f46cd307b3f9665392529d1e23d5f0b02a9ed660ae3dc64b4a528d4593f4dbfc518a1acc25a7aaf95869937692c41b48db4cf64a50d0b22ad398b9c4d90628c9b1464dcaa219ec39c8d0eeb19d93b2c4f65b9f885a0d5e2d28912b47ed28d10b9ea45a6b7)
(k 7 12 0x57bfc98b9c5751a4be7ab71ce11b9ec249eb4d4e0e68f5b8e7156ff27e84add2e34c9b93f989099ec5c98a5257abe8cbfd06234464b7a2c345bca42adfe4ecd34256e4bd0b57cf5234709babc23d56977f83785f5588f2d9073f11e2a506d3106af0859633d8495f1f08d4f4aa5793d84bfd6e23ca191eb30891125f9fadc3f89dcf51ed32bdcf2b))
(br 120
(k 7 10 0x4b93f0711b8b9e6a709722d562cd2247c9fc951b7991b4fb9c226e72352e3cc9f51adc8592b435221ce7f1c41c652455cf0b2dd3eaf11747c47dce8b5182363eab1438fa56e711f7992545446c7dce8b9f88fa867139c2261ab7578868869a51b5113e4ed1b3512e518a09f42a2719ac34fe0a79aa4b0d4d93546b9e36d7)
(k 7 12 0x22ea72bc9f122958a29c53ee7037a9caf0fa38a7c27f0da8a7ae742b5c12c259f53d7384ad313e8719eb9d3e16d739b48f95e25713739f408f36a9dcf3d6bc5439c46adc47ce7698ff47c89a3ee74b95f47073b4c8d2688b9ced31378fabcfa9f24a73bce9a10b4884b8ff492bd3e1fc5b2bd4932e56b71468d89f29da627e57170b79992e57bfc69a3614969c7d1b1498fa37634f81cd3f1b79b9e7b09)))))
(br 146
(br 132
(br 142
(k 7 11 0x3bc8da66e719e51d334fdde7f885a074b14d77ccdce5103fe06595398e73a4c31ce681873b4ca239c2cb1d2639c930f669a7d4652d031de9765891224b1a664b8f9a5a07595bc7c39cf140c6390b7393d1e1a6e751acc12e8f32dde40dfe5348f997635244fdde7fc0d6e234819d45be063ad242670344d64a485b9fd45cf43)
(br 150
(k 6 8 0x2a64f96985bbc87b9c739de85a8642d66f303dadede16f2b10b59bce964ae0628c8343c51a1e7bbcd1a891064f887d0de6b1)
(k 7 15 0x47a0c42d1f39d6e33c739751e75a391f2e2e70e7479d4b14f8ff3dc63a4c99b2c99b9c7f98e7b9ceb31fe739ef4379d34278e60f72dec69f39d0b42a0654843dce81944a90a216cb2934690f3cd0b1e687b9cda3cd0f1e6930cb7f877779ee1dccb40d6f63a1855a3c5b90b47a449f8639a68f0feb7b1a7c0cb2baa4975599e1ecab42dcf0f8f840dee43dce8f10f73a8c4290f73bcd673d)))
(br 120
(k 7 11 0x35e367bae416e79c7e262dc83166f3406766b9b479a021064fd8c73c3e6216f6343c2a56f1f8990331c5b9e62ce033f089202a95bc6c798a91e6895bbde7620634ca4b96ba3439cb7899030895456f134ed523cd632cdf30d0afc0d9e23ecf206d7518a8c7de640d6e39c639668f15e77a8c30912b77c8e728d731d)
(br 129
(k 7 12 0x85abccf1fe8f27a50eba9692d4490605957652bd4b51eb704a61ab7119779ee73a3e768985ba862debb29143aec65ff2b1fe10b779197fa3d4e1f267a3d8e23cb311f497391f11f7cd0d6f1d0b37388f94842dcf3196c3c1437fca47fa2f1947826e92e7518a19064d88369ca469c656ed7)
(br 123
(k 7 13 0xcb39c6394ef312dad93623eb745ec632c1eca334ab72da38a9172e787cc444972565f25655227c2dd432a4ef47c052b2868fbced21363fbcc4acf39788fbccff29aecec4b8b732d524a4479671916e8faa40da8f1dd52cba881e65b9d9970d47c79acca3a5627cf332e863cd6719aebfc47929464f64ed1911942af53e465fe04fd4632bd4b5e6d7)
(br 135
(k 7 10 0x59945431438e9ce890f389aa48f99632dfe116cb3fd53291ae58838c4d12196799ce89ac861225015c9134c5532d10b2cdce798cf39d0b2cc8f4493150cd714b519e6b316689a4a5210d38c4c65bfd5351)
(k 7 10 0x27c9b0f939eb28f13b47a4c248b74891f35ed226c932327ca3cc34b03fa32f39da26405ae8523a8689127e3e25af36ba5c23de6a92565593e0e6a4cac9f7389f16e41a568913eb17c9492e5ae45d0b2cc9d87c91e61293518e8b96bb9e36d3))))))
(br 66
(br 121
(br 132
(k 6 11 0x39e364dcff3de334d0f73bc95a26cf3e89b2d04f9667f6787f8cb89b3d2e46c50cef42cb3adc3d4e46d191fe7f5b90f46dce465ef3d)
(br 123
(k 7 12 0x69acc348d92d91c044366a46d0da2be44d9525756d2473d15d3fa5f0d9d82debb3d2bb0d7fca48f891cf4b11374ad234f97a8f9634523e46e6e97d45ae32c48e523496345059cf64632e6e1975d97d45ff19)
(k 7 11 0x17c54d3c9786b25aa11f6ea46453d44daa4c4c948a14dd3da492f8ccec4b4b9a492f8cb5c8f92e9988fa2686a5c498f6c79f8d745886adccf39c4ad494366ad78dbc44f49ea5b13a4832d2e5388b63c4c65bfe530f)))
(br 141
(br 107
(k 5 7 0x73db57335173010b926a7b491475ba461f65e4bd237ba0319)
(k 7 15 0x80b3c4065a679ce0b7979624f96729091bdd3f190b744c04e70fa28e9327d66f957d1442ce7578f9639195253d5b84d5f2f726ea4a1af14f8f711986a7a751ce7ca447b9e252537435f28ca7e8e2a22e4a99ea8af780cec202c7498f10c79bbe53e4a426f472d32b3ebe41372f63c056e1f50d6783eaa21a67d9aa1af973c4c07d9bb9c679cf631356793573d1e9a28eb7256a3b3c578af4f95987b9e7b09))
(br 101
(k 7 12 0x7f95e4f5a645c94bfd07031fe3e62e5354510657bfe32f70f91de3e5cf156990b1a620d5eb733c57bfe06224b911e41aa4a2a2b2906996e57c368af90b7a2ac6579ff197b85b99e590692c5de7f8ff3dceb3d84cac579171517fc6495a762f52d1525ccf65f157bc0423dfe12e8d678b92635927b097391733ce707b9a68f2be52ff0e79ec24e245ccf14e57bfe6e25b311439ec26170f)
(br 131
(k 7 11 0x1011f294841cc485abe8e39ca4cb5aed318e25254a7d0135d164a4f91f294c2d5ef102be334727d01a2846adc5796f470a9459f69f9891513e5bca494d1d019d89193f196bbdc19e8b1ee9219e699528b1ee530f)
(br 91
(br 151
(k 7 10 0x40444cc79f90d57bc49ea624f50644e8e262a49ec41abe57031ae3e65a24431cac94a925a51598a0e06d31fe4c5362a4f94a4ad9de419ff19b1919a3854a8a1f62b2910da2be6564a42a67aa8bfc7cd1602f7)
(br 166
(k 7 10 0x98949699ee78a244fde25252d819a61de41cc5eea91a6216af34e062468fa7d471ff2b7bc6447c9a9e88c91f81cf44f51a858af40cf73ed628310b3ec9a9ea468e0a27f2c43d936859497d9340a38fd8e3244d1f3fcf53f09)
(k 6 11 0x404af35c27a7b4b4af48a56525196bc0c3e62e739fe465aed30b64a51938919232710d6efb184dbfc91a2b3b80bdc135224dcef22a7da163f9353e4ad1529c40e162167318c6b95bbe7b09)))
(k 6 8 0x11642d5ef109f8b9ced315e42c57679cf0f0b9a287da7d0f4ae6212969cad019dbdc435e27b8f739da6d7))))))
(br 56
(br 101
(br 75
(k 7 12 0x1011cf1b23b03202678a92e549739292532d23b5179c3c9d9ce4ede6f7046d1fa0aa529466764a63a3dc476530f7985251b132531d67b9419e839e8cf87867cf5ca21e7b798afcf4f373843de6738a2cad3d2662de8715779f63b09)
(k 7 12 0x2067b90384adcc71033dd6e830b72be3e40cd33dd1f1ad7a891a64a5ee465296387fa3a7296c7b9caa48ff94986061a64a5cab739a341cc612f51231c7fc3ca583e9854b97bdd1502cd0dff039491523a4adff03030cad172568ac05fef78c841b4c80bdc699013cc837bbfd5210343ce58f85bd152d959f43fce74549e3995219e8bb951d818c715245c9f452ac959cb033e8f336cf6128f))
(br 121
(k 7 12 0x971fea31b6bbc47894ef714e1ec734f88d06b3d9f52ec71ee548c7398d71ef2921e77c252e1094b90947b1c25f296ba12f72dcb441d46232732a56e2933f46d2e3945bccd3f1356bc6de2094a92a8c4d1d55a5e1e3c4b70c2464b94b9e2d77bc7c4f51d4b61e7b82347d6bc6c97a5646e6b0d1598daa29fc75e212f3d0fb132921f66e27c1eca79aa5e7b1b0fa08f539cc979ec7612e71127886bc65eebd)
(br 131
(k 7 12 0x6ba031b16e738d78a91d2521224691f4973b5e5ad315635caf2f60207b2ac4bb5e5a545158ed25cf0f13b54a022a33b282aeaa2a2abe325b4aea9a9693692e504f9295babe8a48c8ca7dae2a5010f64f9015bca676f721a0e521a9fa891f31e833b54873a3f415c872a368d2f6920de63ced1f2bc2bd224faf652f1)
(br 91
(br 141
(k 7 11 0x6b84049b157b886a4446d26060fe5191ad71ce81c75e28920223e80cedee4bd1f78857bdc7dcbd1f818f123f036bca49da3e404f75797a3942488d30922d781c642449f73881d1ca4b95019daa4a495e534a4cf63e5351d14972cf6064f49111a9ea7c9bc75cf09)
(br 151
(k 6 12 0x1292a43b95e4a4c254b94808d739da71520247d15948bd8c8959ed52f71ee5789dc355244d1f94bc421a9111e43506a9a08276a2a3cb241cac913945b4faa1c76524ed134769303)
(br 161
(k 7 11 0x54a8c96a5c4792e8cabc6b95ef125a45c4fbfe2ad30a91153d93f299d929a282d95e5ebfe32f707b9df2b23294a448ca52e59d8e54ad191452c92272ca5fe23e4549ed15ff29145575cb191ca48d263a25a8ed248e8fbb6ca45a51e46923196bc0c489ca12e8a9353e2444549a9f96881c7ce70e635956ef3ec4893f159e878c7c519dc77abc77a929fb9c535593e8a6de5599ec0e3b09)
(k 7 11 0x3c481a5a8f9ca23e17e1b03959e2a91ca35e2a78913474d781d2457823aab4790648abc48b4e064acaf7bc648e881a0c8fa068f1ca1f703419b41ce3e81a367a25d032466b12240dca4fc7c4b848c7e06fb2689ec0c750fb3bd5e22aef7393d81c743989dbbd0b3ed5e0d69723e899cc7f73a7cfb09))))
(k 7 11 0x45c1dd56ef1564fabc8188357b3cf72925261e226a980b9c728e7879ee39e2a1dce52bcf778b5c25d036b89740c9daa58e5791d35d1f2162534342e3a6bc0d9e1291af197bc5494a330319ef15e91d1e2d72a48e9af49029e2f1d43c9f9ec25ce2bcd71ae5797a9f09f9ba2e40d2e23ef140daecf15e4788f2c84b87826a7a4f62b0911f494f91514381a2b4912f8690d9aa92f16bb9d471b)))))
(br 166
(br 101
(k 7 11 0x989314de33031725493111eff8cbdc8d9a64c457bfe062e47faa4185125c9533115e7fc65ef2b063ae5a60eeef2dd59525198189993312f031a7618f899bbe6e7d0d23bcff1ff033e8ef368779a4349cd4b40cbb3d84c7439cef4b847bbd8e0a71528f7fc65eef30cf207493487b91777935125c89723cb7262cf54833c8f9ec5c5bc7c999a642e3e2073d8ebbe12e5)
(br 91
(br 46
(k 6 9 0x2a28a8af7b92b45420e2a9181c64518e73991d2348f20e0640d4223c39ce6a71039ea0d23090ee3bd1ea9)
(br 36
(k 7 10 0x204819094b9ec39e3a9b039c0caf77a3c4f50d4088ba5ca92bcea23284952425630325aaf36a0c4ae8246cf72165050b959ae8ec0e3242ce704f28c6b77c7473bcc9e86b4b9469f849f41dee7518489ae95b9da639dee23b093dcf1578a4a63471de679464b662a4cac51b5c3ec760689)
(k 6 11 0x799ee24607190fa409220f639a4481a34b309077468f33eaa48e8474d73fc6c6ba8caf788d7698a73bdee28c734743d8e637a4431b5e0689)))
(br 121
(k 7 11 0x25ca91269dc646793f4ce0e5392e2e58ee50b98fbdc639ee2b295a92d78d863cec958d78db9e1a1334493f5cb9e3af112e25ca777859a8c17516a725a97679197b8a71428b07d46a3a152ef4fe16930499627d9ba7a1673b8c9ec77a3d8e1f43e93752d3f4ce7b1d0a78983f974a39b8539cc979ec6dcf09)
(k 7 14 0x236d70fe4b952e531c54bdc73859917156b98ed314e475de3c4d3a489f20ce554a322a49d9af1920635dcf5b524830354351284a32a78da3c678ef0af78b3cf7958cf206ef2125c903424ef448b2e78e8d315ef11a654bdc1091dcd25c9fca934c8d8db9d3e1de85abc23a899ddde1e28983aac54883accd20e64d44b3dca46ce51cf153dc26e928cc0c8d89b8a972236e744bc5aea3))))
(br 46
(br 176
(br 132
(k 6 7 0x1ce9bc7473cf434e3a4f636b713b4de3a1ce5a29cb739c6391b739ce7af326e1f65a26c5ba8422c83779a67acb)
(k 7 15 0x20e65ae52911347e525c9291e6b99fb949688fbe44dccb48cc329ae8b71971fa5bdc739298389e9a426d42a5ca5e62e446ca431d3646cdd970f2a239ce55467a1f47726c2dccf18ef335c4d91a5bd2e5229c9b5c8f3475f25b1f337308e71ce59b4c33e525cb94e71b19620e9badcf716e3dcd365bfe522dc979a71d7cc54519e60c2a32dc31e3af37c8f328d72f1))
(br 186
(br 121
(k 7 12 0x5742a24d46919424fb3510946d0f9b91f39e669f88498f3ba8c74a4a0284cb44ed3f2d83fb3ca723eb7196c772845b2ca18788ca6e617b8b742444d3b8db1d0f232f7a5865adcc726e65bdd5212650db4839ee4ed8e6b9f5e329)
(br 101
(k 6 9 0x11b3dc3aa2c8f20c39cc78d929819ee135ca0c32987a341ee935c8e5405522071d848e526e85c3c54bdc7f99e4dd6e85c0e527d)
(k 7 11 0x24c26a2c78a0c6d113679ee739ae8d151405528c8cf35cf7949f480966406162bcf716647b3c879375253ee71e230b5d471b0d7788a78da1e7b9a64753b638548a959a2c830d259a348c89f548f1949f54627685919a593c2c922732527c984f1202a947c1c184a94687b9ec25b013d8e68f0e6a720d220efae9851b3dd03061728617b8490e59d98607291430910147aa4fab7)))
(br 101
(k 6 10 0x8eb9d033dca4a530f1ee525291364591ea987d446991641854cf51e0a8cbe264de3af910147916a93ec544190b87881cf63b0911a47854a072f20683b3cb623e16e5)
(br 131
(k 6 10 0x26a48d1b0c7b1a1e6bca6daf1045aa5311639d89fabca6daa4c555109daa6827c91da487f9af158c86b9f48790b6bd5c879af490b731caf35de27bcee535d)
(k 7 10 0xcf0cf2be1f371038e91d44e1ee722af70e78a9e2d715e8a9e2848a76992339c576325b7b848c545386f2347723ddf1d818af15d8cbdc9195d89a3af111e54923150918a9434f5498ec0e5eb719e738cf4ed6627aa71af0185878966cf3dcd721e0fb374f89bbc5aee7518e5405091ce4065f1d2068a9e2d720240daf0b136819e24f6126bcdd6f1b)))))
(br 176
(br 36
(br 91
(k 7 9 0x2048f109899f46587d1b65a830969b50644884c4c831e67289720e56cb3e8811ee7b2568f1961b65a831ee7ca127d17d8c4087b48839596814783b45d2d418e53dc7bbe42568bcf597093e96c1f6124255e2127d63a3612d474e7849f496a254737)
(k 7 10 0xd731c27ed78a9062ce3677a3c878b37b98e25cf71297bb5d3677bcc43dce6b83490244d8c4d90644cddde2248f11b73d2c6b90f27cd773c55a6a315e7b98e0b6f70f37ba1ee70f37ba1e9711d43dcec74d8849ee3de2a3cc96b9e1f6308b4d86f2bd124748ecb507377788b23a9307d4987d4db1caf0e72da3da6cb))
(br 91
(k 6 10 0x12d47e52e518e23a6bca4f92d8f99bc6c539f244bdc4351d44bc439c79a367a244891de9b9663b09)
(br 81
(k 6 10 0x8112d9ba24879e66b96669212178891a5662243090f35cd27d9bd0c349ce11d79b9e121a5e28d034cddae9b0bd21e84cf52d21f1db190f47496a3b4347e6eef23639c43dcf072789f35cc2d3)
(k 7 13 0x43cf73c48ea5b511e28d09363966d321e7ba12475e229c78acea20b373c3c49a5ac7468f70b2974dbcc4250f7982ca34b38d91d4b487a348ea5296a9224d2d53a02f31e64a5ae3e602165671ba890f166f723af10a2224c63085b46a9e8641c8ea36a7699de8f))))
(br 62
(br 148
(k 6 10 0x3dcc71068f12e7b89b6b8f783a8c8f91f7fa7643e268e91b43c9dbdeda3dca90a963c2e5af318e3dcc7548c785b2c849ca12b97b2dee1cb41474728cb8e9072f42e06b7)
(k 7 10 0x236ae8f34768b191ca96a3b315042a636988f346cf740e32466ba42469a07198e9d416e79cb6121965bcac78c750f1465bb5e8243d1d1ee879a7071cecb23ab798a24978cb8ba363947bbce321ef19ae97a464799de658ef9dc263b51))
(k 7 12 0x43d1b1af19142878b77ba06548f749ca41364ba7cd73d840daf29418b7488d721f5d52c6bc0c2172b3cd6e731965b9e66f448833ccd71ae35cf3458ef34c4dd62b716e6bc2d064d36cb4282ef4485b8ef47abce71462256f0321e50e064a636cb20640e324b503949b6db1d13647a92136a332c1cd22b723e524acd70af35e930f0f39d9aef71965bc0d12bd)))))))))
(br 91
(br 107
(br 129
(br 103
(k 6 9 0x42c91216a7216831092535f2123cd252227e8927e5b5387f4a88faae9f96ca492a254913fd0c1f5128c8b184d35427b296234e641871214832d9474fc4fc8f5f2ae1f67e5b15b9fa0cf6a3)
(br 68
(br 166
(k 6 10 0x8e93784a5a20cee7da844b52bb491aa7058cecfb42d06af11e7f86f8fa7e4fc9e1bc3a5626d57a6c8f91f968e95267e4fd1f848772055ea3)
(k 7 11 0x2833723caf47c9b8e33f121538bd9b84d95e51cdc3ba54921f4bd13158cb50a2128d1454256246cb44d922bd27f1d38d0c4de425652d476920f72d27f2b2b23ecde8228e8594496d042ed0b5391d47d3651d6662fd0b11ed41958d34fd159491345d1509b4696b20c2fd7cf73f9696311a51cdc57c2e62e9))
(br 138
(k 7 10 0x1ff431464d90b505421ec9fa3f1b216af488a126ca33ec64a08989227b47541a1826e62512827d7e9e412a408e31d42c1c6be7ba181c8e728cb41223907b4a9365173cde9b091171f51e1cf3f47d364a89fca45798485cf5222448ba3c9fa6cea0f615ce74a4fa4b6129525698a3ca2e9)
(br 61
(br 159
(k 7 11 0x34c4a96c184afa925d5694e17a91509413a438ca42d92938c252a7f10962a92518e74dd422570924b294a9364f212748811765225a5b538b48e23ca1230a354623ee90c58da57094a52a5f0fe5d962419a622e45dd294d84929420cd4e594249d895afac4b68f)
(k 7 9 0x9ba444dd1aa722e3f66ea10a7a3a2e8f045d4e9bd0e8a50c46cdeaeff15a509371f11f34e3234c8b87f8f91f58cb5d224b43125a1a3e4d09e3fd1f9887f13e6e7526e8f84ac7ec647eaf3d23e47ac6134d))
(k 7 9 0x92a2f4911a519254dc245193658c644791aa2a123eca44ad4641883258d320d776b0b174a92136710fa5b94945536333b15e424835083790b41a9d1a17685a9d1e0f284bfd4d10b848f32513b47d3f468ff2bd06e94d8398bb47ab4234b65da9c46a8cbf31)))))
(br 105
(br 138
(k 7 12 0x810fa794241f5094281dca7988fda4944833c88547c3bd24e71e4a6c25029f15a204389f63239e1212d4ace27d7492b4ec3894e5150d010a27d3ca3ca085ed147e8fd5ec76920931d9491f46c8e8f74384836a123e945d2950fa4252a538772054689)
(br 68
(k 7 11 0x2f653010e694891a4b9c1c636858b12bdf658471534216a798a15ce0b189a3f5d11b4b0eebb74cb45895e29b4b738955ec8446891ba65a39c46cc4739622ed1b2da6c242f6624fe5a42d5e28caf8d8a6a8caca12958f8af2f642fd)
(br 131
(k 6 9 0x7702d9865a7387ec650aa329625abb15e969867e24aa4cfd5a8f07f2d8e61d3171ce42cfcf64fc6f23d561573f1dd5e9128254461406924fc4b4bd9f8eebb948588ab308b15dcb5d295)
(k 7 10 0x850ba910b142c242463e45e5ae92923fe528c92d7491927674c5c3a4fd9dc7c1ddd22f477215fb130ee5e9014289f73c6cf73f0f60a30b478a689f56c244fbf50247c8fbf422e6174cb43997709468569ec468ad3d9842e8ad3daed2211f42cf28cbf49e87b17d1a408a72889f29d630942cc496853cfc9f90a9f2be3648442c25fe27c7708d8fc2458a965dcb5d323))))
(br 93
(br 159
(k 6 9 0x5e8ba42a33010ee1dd1f3d87797ba423e7b11f3eac5d30908cc1d233a4ee8f891ba542e512a469362443f88e97cf69526e3e0ea40cbc849131d0952585d489ed42f1)
(br 143
(k 6 9 0x3c4fd1122567b0c67f56a442ad174ad12a308bcdd133d87b504fea10abc8c89a4a4a9b0ce3f87ea248a9cae923a2251a53563091e8e54568295)
(k 7 11 0x224fb0f644c5d07236839151e284dbe2e8f1fa8a8f121296bf62624a96bf4f124696b960e3c515293098bd7c42aae28448cb5d25448bd8c89a2ea1789512ae7d99c06fa0a931344cb5fa45c3a52a7723274a85ca48c2f633151e24ad497ea26372f1fa849191e4465d2fd394a5c25420c72f089a8bf57aff)))
(br 87
(br 120
(k 6 9 0x4744da36ad2862ae26476464dd2310248cfc73944cf8dc2448891898489760ee910244d1b7e83acfc435433bc6e3a89)
(k 7 12 0x1472b22b1b058a6c9e9593f3714b4f9622c62645616e921609f359574b898224e73f02fa7c639b93d9fc5636e7081176328490774b94428732149fa77193a60e2549167921474852564ae16734489108da565b2ae5e4fa0427e32a490b26f1ba0889cc54108f26e6349289e4488a2e9075338a226f413ea262afd))
(br 81
(k 7 12 0x41c83840c563e1e272a2a5d2065e771094287e9fccf508ab8fcac3a4f13960e1e473c262a9f1ca13f1f22b2b84d5c8e9ce11584a169e2165e28258d2ce74ae3e4ad9e3c5070f226eabb9e13154fc6c3988f9ec9f8a8854551b738509ce7313d95a15e620e4f25a8f942737284acac7704f3da848ca121f656852762341f6764f839e60fb6512b1d8f96dfb3f)
(br 57
(k 7 10 0x4d21442a3c488b14297a23d3f73a9c4297a08d2c4ef492f67e4553f8fa6c7e8f148c0c6e784c548e96207f9bc25cf3f9e93f2271f3b8752c5caa10e594841d2247d373ebf632395153c92328491a2b4947c1f51d8ab9e129f)
(k 7 11 0x454f12569fb9c8522a78906951224294923f098a9e22924abc59e07b4be7a729bd06a10898a909429e24bd3f41a9c788bd39e2a979158fa6c39e1211d566928c912fd308890e73d8e79f99f094288913f1913e47d374fdcf098a88e85b48ca4890f6a49428f84f9ed3f73c25e27f)))))))
(br 87
(br 124
(br 142
(br 46
(k 6 11 0x8f3ec41c0c8fbc4819f43ecef107234a8ef5186b4f91b0c284cac84bed268108349903455367921278a068d841c0e562367ed249ba5697d362aa11034565633e361853642503455f691)
(k 7 11 0x23e7da4a950fa9124a7e9e48908f8fb4d496124954d8187909e959f5fa0fa931f69569ac4206a6a54c229a6148897a36930de1b527610de1b5274d3f51240c81d845262a81bf4f2451962248f558d34545362b2b35847aac97c6cee1b46992f8aa07614948a9e28192f8dd34c247d0716c83a6f1b0a4a9b2f51d272b25eab51884cdd2f2a2ad12b2563e9b90397d35f681))
(br 132
(k 6 11 0x1fa7913147d37289f48da461e6165d09140d3626a8fa6e92d34fd8d92d49617470ba4965a53c4b8e74708942881224e7497ecac136479e4a8a52912e8a6c54fb14749b3d02ad)
(br 162
(k 7 10 0x91bc48ca46f72330323286a6f1b236236855ea443a4faa68f74d89bc55f61f496a1a5ea141f5634d163378da7c44a5242a2a455ce2460658486a1427c6f18cfb4d7bcac23696a14fa3dc25e4542c6e1b01)
(k 7 12 0x254792041e50656a4d010f112afd40d2b41842d02fd4fa025515a819e242c9f2b5fb5910a56a9aa88b1a7d01ae92b1424dab49faa2a0c062a534a0a52ad818cf136456169f12fa0a6aad1699aa832b7e9f48a9fa1bc5d26e630fa8fa4e3621af11e2938587d47c449033e9bd561bc45175369112b7ba0632c9fc2c97196859cc569230303eb148951cadfa27c1dec6912b5e331))))
(br 68
(br 142
(k 7 10 0x27e8a8e78d9c491a3e958e78dd844dd497d93377d344094b3ac943792624d061c4778ef499b43be8692af49642d4d28671213253ac0c254ce1c5255347a494eaf108a1cc9740d09588551099599d0251d4d4254125e33cfb49d243ecab2793f81d64eafd)
(k 7 14 0x4f3f481a2a19d263dcdebd2124c6063bd0349898c0d7a5643f60731425023dc98c0d223dd03424a69f41dc4f788831c51381c342264fb484f40d9e2aceefd3ad1c73858903317e840c2c7eac6122169310d425313ecbe338deb11fa42eb24b54d3f66284a05060deab24d225154d2baa69f47388324e0624def0d21224ed24c5f6fd3acac7b9f6484f73e88ab9c35bdd7a3c61b01))
(br 116
(k 7 11 0x58a170915b0316227b0985b9420c30a7d6215a4f944f240d2948cc412b84a7ca093ee53e9629712210b4f9f44f9e4917e89178848974b1465cb0714228479568711e53e20c97dc43ecbf29488950e2212953c91f42d6312a39d377d86b8990985cacfa9f0f24dd133eab4a315)
(br 132
(br 88
(k 6 9 0x851272523a47dcb4d10a51c1cdfb2b3e8834ace536cc40eefd394e627c7dcad0b2333c7d89ec6c8dbf68e50d2524b2d106339023abf656534fd728929b47529a8d9c63a97)
(br 142
(k 7 10 0x792844892a1231f3fea262c8c236a1a54e23c87d97d23150931037da0d22cf05f9187911e489c62a1ad2e24493679d447847c954d4994b3c64627ee52362ae7f3d3ed2e26ee70fb2adfe77d0c8f8fb7f90b77d362a81)
(k 7 12 0x25d1f123031232310a4b92211e4bcf4ea102977ecac0e31f9e84b8fb81c7d23a689592b9fa5dfae51de077c56ae7ecace5288e527e8a8752b490b969aef368175069167c2c2624bcf4ea10a818939f9b44de371525d5ae72767da56394fb25a0f74d9f685534fa7e946460d6810e256a9a5f1ee7793d8d88dc7cfba69462a1d42046b9ecac0517ed1ce79ec6c4188d9c47535bed2e9f)))
(br 60
(br 103
(k 5 5 0x12a49c6c4195a48c0c4752a475262931540d22fd)
(k 7 11 0x3a8ad4769247633031ee4bd2523a56d0e0634c92a5e21656f712f42bf44d95948c0cbf311018d8ff69892a7c3595c5893e717b89f15c517ec8c8e8858d94547480a3a56c85a6504b10fb1274ba2a769f7b89309f98a14b8a32737ec1c8e95a1269f2e91d11e4dab4da39c7ec742451d2ed044886b4fa04be4c4b087d389fa9f1214fab427cfa27d5b0112a47a024b45d2f4fd4f88f2169b28a9f56d24a315))
(br 140
(br 88
(k 4 6 0x121242d3083a2a62f70618ec0c3e8eafd)
(k 7 11 0x1364f89f4752e712840c72f42c9f2089e911ca4ace58593e0a6a559f038e881c74e23f467cac9f0cf81c754220c5590649c1c47a3e40e6227df65f1264550341b3d225d07d80a3a4f9311263795d2ec1c15ce24f4bb1533d22bd20612295cbc9f7e90320e80c5491a7e83b94244ae1253efd9d891256455234114b2ae2b2f1f69f7f90329a65bdc86b944fbf66224aa6c0c5460e4bbf63a81))
(br 28
(k 7 11 0x73a5e8ec6caebdce525a728e520c9167c0c394da23a811d437a460e67dd423a834a867a0d4241c498fe41b3d225d04bcad011364bb94fa22a9526c978e84f2f43ee2a8399e5d489c47b9ca9199e39ce54b8e55144192685b3e0641de210b309f433cfb2ea444bcb3c1d433099e41d377dc762aad)
(k 7 10 0x20e67c74a2a36a5b4c98a4667b9413b4fd760e1f4832144f9fe27e8a7191891d0c4ed3f070752c68b1b4bbdc175315155a19e915e88db3e3af128a42c718e820c5f498fb2f50e6223b4309173a3b1b4b87720c399065591d49d8c8e9227142d9f03))))))))
(br 77
(br 132
(br 129
(br 159
(k 7 11 0x7504b96a9a42e7a5d04f42a768d10b748858eb1fa6d1c9283aa148d1f69a534b123676bb14d3d91f29a6d4a6164688d1d2a69b562e51318b8f6131b8a525d16e1617c8aa525b7391b4954d7cab45684b39ce28d93b4f51947e9a2cae724e4b1d)
(k 7 11 0x4ed4351c7b0eae7296a191fa388f3fcef9da3446a5ab12ae85949a393b51dde52d577fcc44f4ba5d8e71df0b5691b1ff438ec5450d25af891474a5a9246e8ead8fbe49b89ec5c4ce2f5f4791d42ce7174276972c91d44a345d94436ac5de11d2c63277d1c398b67ca3b5f18eabc2e3e1ec72a34e7475ff4d))
(br 75
(k 7 11 0x9a912243da141def939de6511de7f8e58f8f68e91347d1b4fc4fe8a55cf463bedce75106388e7448a6934a139ceab11ee77a2e60c50e2eab48c7f8a68e5233b1763bcd63bd174fc7f9234d9d9363e24692a327fa3f3f0eb170519d9e6ef42847e36c72268fbbc23b438f91f8dcfdce8d)
(br 93
(k 6 11 0x10a9f2c43c90a1fa9f474ea5883e92d3f50a9f14d3eac4216be9f9fe8fa34a32323a27c3c92b1d2e842a7ca3150a10fa7ea46a6b2d6246a2411b318b933778a6a348528492cb67e2563ef9)
(br 99
(k 6 8 0x4de1691dc446c644892a2897115b453a91f48c8fa46e927e7792644dcf4d46bc42e8e2255710e2755682ea463b15)
(k 7 14 0x13e27a92c749bbce7ee70f94895a4f9cb1f0928a19bcfdce4fcf9214729f2f14563e6722e3963e22b1d394f39f91d394f377a8c91824d1b2327892a2e8f964512242351f45ee3312ca4fa9673cfc1252fa7cf346c8c8fbe50a4fcf932d1714d24c5b46c8c4f88d56c7de2174f953424451a6a7c738434f8951f7712eab62af7)))))
(br 142
(br 129
(k 7 11 0x7f8e5988ff4be2b294647fa3e979173bd1f8a9e413e62292ef47d2f968a3bbca4cbce71de7fa5e4f3c92f8da244b496a668f8ba3e52caed0d454b4a4c6c98945456c2a49e65ef92367e898bf5121841fb152d91b3f61650ce279a48e71cf0b1ce71092434e32f46c2d9272594871535250f2fd8c92f25efd0da2e91f30d3425e794996df33f)
(k 7 12 0x47c729e28abbd4b0b2448f247dcb3f0e79f8ff1fe2852d77ccd3f7e8ff4fdca971174bd1f17a8fcfdf2448f906724a248fa5e798a897be47fa3e2f65e897e9190f39f9e5cabb0fb8a8f17c8545f2accfdce0c2f90677cd242f4cef10bd448a132c308ce31af5f2bb97c6c4c48dcfc39e3644e5f15948fd8c83d9771b0f6fd3c8911e4184fa488bb0c2fd3c9748f9fa1ce618da35f2c7))
(br 127
(k 7 11 0xbd2248ccfc791592247d11a236967488d4499d76fd0e94bb9408db49b4755d9314fc46aecf24c411a5b53662e947c86ca5cb0324690a965da2a4845dc96062073128b23ac91f243254c44951f90bcc434e24364301449230fa174493a93f48d154296c9f91f2f6468a9c486a3f2194824c852f4bf4b23e9f87d9791f284bd91aecf327e24cbd91897a1c0632f7)
(br 152
(br 114
(k 6 10 0x206592528c88f9ee06911ee5d87b819e42065d9ea1aa6881c65230cb3dc7dfa2071747dd2750fd23f292c881ab4fd3c8788cb4ba07171971f74a343f4f247dd2b1)
(br 93
(k 7 11 0x2b93e3a65f151de2c69fbe62e8f9291d4911f28d2265ef11194edde4663e1544291a4488523477a2696b199e5efd12d1e5de286224fa8b88d3cd8e5e4952f11a2dcee7f0327e13b77a343791e77ac49f11a9fa86f98b94d9186348d3b8f92128a1d4790c685244369f28d2d95711345a6dc410a511983eb2c96225299d84d214cb46d8e5ef7)
(br 163
(k 7 10 0x1e5190750a2545f2852827c8c528d2d8e2331f4bbf4a2a3258d21978f9284e732d2e2ae65c6696f707989a423a4911223e451569e52d8f82c717b6a32e923efd25e7ec2e7e0f2fd1fa911123ca428ca0ddf03)
(br 177
(k 7 11 0x9e9d48fa2e8d28cfd23244d0b47d2f7e8949d2751224bd1f45dd225f1325f1f45cb28d78b1c469ce45c85c963e05f749127c9549e9fa79979254bdde07574cfc14427a365e7956c0c1f4fd3a84be3294cf4ba12681a3e3f5df1922e8fbe51a3c4a4a528c9f28527a7ec553e1648ba2a25f03524cb28ab2790cb8fbe55af7)
(k 6 8 0x3a452ca5cb63e42e7efd074c2e7e45d1f2aea5cbcf3030a732cb2235f21f222e9193d1a5b3c88ca468fd2c97c553ef7)))))
(br 129
(k 6 9 0x4fcef47d2f25e7791b1e53f27e8fa5cea1f27925e7ccfc4492e7cc6d23472920a2a0cb5d247d2f9483ec6c58e82797cab43e4ee1e4979d4be25a4fd153ccecdebb)
(k 7 12 0x39ca7a7e8f8bb97be4749f28091f3bc3e4e9b1a032f5dc541f6321d67e58d1528c7cb1c449f2bb9786392e4bd76e91464b976558a331cbb97be63e2f2890bb44d242852f1912fb1a969f8915647d99be5defd2b2a28bb40445d1f4bdf22358e2352f632a846aed4b20246ccc8b9de4a53d5163e224e928af997d8cce3e479a0242a34748f93a6c680b1c9b88d2869abb9f8acc7c33cbe36f1))))))
(br 72
(br 127
(br 129
(br 61
(k 7 12 0x286249699290b29464a6a4b091e4869fa424e5a6ba4ac943494852b6522d28ad3469bf6324954d84a0492a868c85f29a718487717c8354862a86711ee72ab5190ad9294d38c249e25295cfce5425d23ca34989292b7319f9094555da19152528d396823a438c2472a3284b3d31213159e93148469c64e92764a91f50e4a9bc269a5d)
(k 7 9 0x41cac5396c4790653aeca68d3252e5a0aac94a323c8bb7b873a3b4d84c545588f1dcea890fe4191f24b2b2d8830fe494b7410fe494b71d55b3c4f4e5a09ce4a51924b098e9252147bc648ec25023f4e90be39ab4559c51a97))
(br 123
(k 6 12 0xa6a5c830894992c4b96c17c5b478632851f4b906bb1091655a418449094a55a4a9075712584a533b4289e9754222e4fc944669a958f8ad2430d23e4264a95d35ce7b)
(br 105
(k 5 7 0x13ebb2ac4269a186433108f24d5654c1c7e8bb908a6a148faee1214d848e790975527b17a89)
(k 7 11 0x98aa48fa56e9152508a98fb94429ce448951374969aa93d8a1679695362b0923ea88932867e3f51d0e24783b50cf4428ef20d2673a047787317d5a0f6558b71f39ce28d84841a4c7792b1f15a3a5433f72a5c464e9a88bd27b3f17a798a87b12a9f07b4a88d4b96c9f8f64f53e469255363e8527a2ea8612bb))))
(br 137
(br 105
(k 6 9 0x549773f1fa4c47d435f2852f49f8749ecf997c0c4bcfe3e53e5587723699a7c2a65f033db9c5d93f40d56448a9212acbf494ba4f71f)
(br 93
(br 155
(k 6 9 0xc547c9fa3f1d04b3f8753b896ac71537cbc37a7e4555746ca0c0e5e2163e7b1fa4b93f4be62628978fa34848a12f5e2464a9425fa0baa11ddd29f)
(k 7 12 0x14123696a7e6f23e1be5f15077a0a923a54996c1c4bc8da28a1a091fa4be428e99a5a9f4fe0e24af18b88312cab3cdde1fc7ca7cab15227b031f29fafa2e7b3ce3e10a8f9ec4f97c3d8ba2fa0c2faac456524563244855af51f285f26f97d8c57e5a13e3e4bb098b8434ee17542f13a4f99f89fc55030be37c6d2d978a4bf4e913e46c242f8de2e91a46cc23bbe63f4d))
(br 129
(k 7 11 0x97c548912f3bccf4193f19e791f30949cac49a7e224f924e5e3e47ca4e3e4fd470c72392e9367c6ca69d246d2d425ce4ece99f92b47462d8c0fb2b9fac64ee5a4f9784bc24378fe4bc6e3e424a92841869a7ea5d9e7b0cf3792f33cf64ad1d4b44f66274a3f6323f093f92d23e74c252eab)
(k 7 12 0x95bf49d9cf091094292b9b909739ec7397aab09dcfc8fa7efd13b4ae66b1c24f61e2a5a4ce755a5c224f942893292a17889f7384fa8a4a9ee3e2851f23e936782ec54f941c8390d2851f7c8a167a4c62a3e509ecfe2327d314a12120ee7f4fb9c26ef93fc7c8fb3ce625a50b3ce71e6a292b1f4bc6c84874cfe2a24c41927159587ccfc96c542853f092128aa4e164fd2f10a50be4285f24b8a167a4e36c7))))
(br 132
(br 157
(br 75
(k 6 9 0x3ea4b1d3f43bcfa478e33d05b39e4a77893419373bcfa23a5b39d2a8129a7785f5687313f73a3e77aace28d)
(k 7 12 0x56a04a191da8a92a69745da3a394bb3ed3e1cc5b1a6525ee932ad1a1748ba344693e73a0529988e911e8f9f63ed034d8a97c8ea241f67a4963a2ecf77e87913d4a55a4f468ab24a31d039b9ce3cab4a6a2a95409370c79b84d38c8c23f514a52a388fda496592cfc3a90259d433ec73a3c255525dc7c734d286476a2a4949a6c54ba7b))
(br 167
(br 85
(k 3 5 0x23e499ce97152d3)
(br 61
(k 6 11 0x2fa4c4cdf6e709f1a67b97ccf498228e226ab44699f258f899bedcf710d31cec77da374512d4789321492c7d5a0ea4d509fc214e7408e73dc7b85b34e3f3d152525718abecba95)
(k 7 11 0x1f68507cb4d0a5088fa14a18d89ea9285284d3859cc33cba4c4fb46942830f933c85c7e363e5ee0fb408ea46c8c8ea568d9f6634b8f96996c398cf539123bcfa3ecbe08d95a367da5c2351d8db3c9582dc7e367d97ee23dc7c91b2b1ee69bec17d1a7cc6e8a12f370eaa11f4830ad95a367d97cfe93)))
(br 57
(br 177
(k 7 9 0x9731c9bc5c45e8625e3f0319e1ce978fd2c0f62ed26865aca4a4a7b0fef98faec16c7cd263e12e8a9129377a2f2b26ea49ce12e8d27ce7292f98f91f4dd9f1b26273a7e494893e63e3e5de23f4b4fd9f0b)
(k 7 11 0x7723c45ce7a49765f20cef08db9cf67123625d65474f98f9de2ed1b8b9ce5b28634d1ba391f45477be4cfab8ef48c8339e7f0b1423a54d81892a8f0367881cad0b7793340c3887ea5cb72b28e1ca7b3e47ca7e6f1b26e2b54d819a70b05b4dd4db88e93be8a5243dcdcfebb8f87b08d4766e2364b1b29a8ec2dcf77))
(br 47
(br 187
(k 6 10 0x2af2b7b9f6851474692956a3a4fd37a6c0c5484aa14f140c2eaa4f61ed1d0f6ad28ea4a7afd072408637cd357616d571f08fc6cf647d5647df6e7)
(k 7 10 0x8da4c81aac9fa3ebb046c7e9645eae52d2346ca4caebe1fa92be48dc748db9e7e5b0e73d8e740d56711337b881aad1b8b855c5d1b23b0339e7e0bb250f640d568d8fd349e99e9f9f213d56a044c537a8841a4e7a5d2c89e93f8e9d48d9f649a06738ab8f976520c58194d4fc63a06cf549ec2b47d958c529a7cc7e36931267388fd34e981aad1b63))
(br 177
(k 7 12 0x47ca28ad3f6932b1de41cc4739261ec9733cb68111223a5b4b88923d251ce713d99e751567c8a1b9d17081a849a928e24f4f927b154ac7c81cfcf60a938c0c932ad9e5d0832e9171f7371ee50d318bd347bc543a62e39dee39d4d3a52581cfcf61bc8f3bd122569b89520d259f9bc7ba2e4c5259f88524b039b9fc0f6952ea7c5dbbdf23ed1b31c4c69a92c0d9e4b)
(k 6 8 0x4dccf3bc4fa7e679de1f32b7bd2427df634e161159b9ee36e70f71cf3f15f56a9b373f9de29b3f51d9f03))))))
(br 124
(br 177
(k 6 8 0x17a892848a85d20e9a46cd340dfa7d10334e9a7ea548183bbc5038fc94739fa4a5e23ec5d9762a4a4a4c5606ad)
(k 7 13 0xeebb17a73c6cd30ab3793f3fc0c2ee3e34dce34d7a4fcfb47e062ec34d1ba48a70fa6124e7e24e965b12d47d7663a0639c7dd263645d3f69d37165f15a41d1f23f334ac3baed0334ca4c6e9a1431b9b8456067920e67c6c8ba7ed32d9cc2ac5b9f91f0b6977e8fb63833cbaa4a84bd8d9a74f))
(br 140
(k 5 7 0xa14fc678a124d2e5d89fc1d1f69bf433dca12e2fc7c9fb3dfb03)
(br 148
(k 7 11 0x72a5c8fa2abb121456c29295ac711f9f92d83b4c0922cab526509ce22a83a7d7a39cbd4ac6c9f99e8f85f4fccf8d92112b6312d2dac6ad22a679c65e27ef192c0c67a0e8f8d349867b1c8399f1b5088ab1cd373897c541c4e747d253d8712fcfc58e5ea3a7e90b3e065d)
(k 7 10 0x18e699ccbb40c639a646ce65da065f18e1751b3f606cf17a4947946c7ecfcbd81a244851b639a6394fd1fad327e3960e67c6ce65d8753153113d2eb3e061cc5689fc6d432ec0c56aee2a17afd1631fb3f27c0d1349)))))))
(br 62
(br 127
(br 129
(br 114
(k 5 7 0x22e8faa44991a47d533127a98a3b0912e4de62e904787b4b9c495a19d329)
(k 7 11 0xab2848f1ee84a4c3a67e7b8e984a5c4781751a7f5582e9fcb14987ba12931092daac89937279ed2e5911a204b1368f7424f65347f6792e8309f9a7415488332e524fdd239c8d84ab4286cf25e520e32929a7ec667e24c4a9265b08da0ab2ab3c9196993d07b389298ad0c9ed36131d11a4181845b54a34a6a54f628aabcc4a2a822a5099ec54549d33f1ee47da6476134d478145d33f3dca6c252ebb))
(br 123
(k 7 11 0x80c8490a46a59014b8974ed072b0e50bf2b40526504e72352e5b119b188512e2dced1f15290b9e562a5ca276aba14e7809ec47d2a2147b10a5e97d3e4042da551e47d2e25ea141aec40642978f38f9434062e2a47b2626d14b98a0e56cb)
(br 105
(k 6 9 0x424224774fd568f1ca45602425015895a930bb2c63284a543d9622ed3f47856a032146aa41c6123ec4297abb2f885286534719dc2458aa4f69f)
(k 7 10 0x5b10709142e51ce5e854c251aab11f3387b2ac5b9f92b2767982dd96573f12b52d26c51ceab8490921274a8474a3e4248fba5274b72a5c4a44ba2465aa4ce1745727cf23a44b89f2690a2a4e9225422a4896599dfa29a9525c5353e4d13e2e9628509fd84f39e8811469aa111e4ab2e1225c4b9341461274a85cabb))))
(br 137
(br 132
(k 7 13 0xfe9f2068d1ce46a5c4ddd247d1706717d633f12eefa6aec3e48a93d3db9e361ee16236858f69f0f673a5c8192e9309749a355a11a7ebbd175dd8c2b60628a9abe5ce0f50315663a065dbbc9aa6299b9e9a59c464aba6a173f4d5fa25c4faec98c5d0327673cd42065dac69a38a173f74d1c9f898ba62e32d9e224f925ddf2b1f23e5ce3e5de4f458a172d9f83f92ea11f29332d9ef3)
(br 129
(k 7 12 0x1569dcfcd325f1b14246d264fd1b4b9d41a6e90fe69be65e679de0feab24c535f26794d77a8c6788d2adde972c83faa4a127e930f6973acac505525152d4c5417492f46e52115b1d048ad35f2ad0de225313a529978519bd621fc6f25d1a4c51f12e2565ee93daeca68cf47ca6bbe82534fd1fa79ac92f9487794d9fbf63228ea2d8446cd3a3a7efd09569d35f31d)
(br 126
(k 7 13 0x1414f944b12462359f59169b68bb0bb5092f674ac4b8a15dbbef212f1d4ac55e5e25cab77aee62891426587517665a34b198aa447d2f5d9314d44c6173fa3896c1c2857663cbc8aa631f0ee50cfec64fd2f95ba45d93e1ecb14291b0b195a6eb1cfd2641c95851a367baecbcef4fd431926225f1b4985198f630d63da6ea6a173f46d4222b1b2b4f34763e2ad1b31cd312b8da5d96f9)
(k 7 9 0xcf0a9464d69714d4dd4b215264bbe43a4a9968a9216f93a67e25f294048ebe63641c449532f0892a51997bbc2865e4fba577151d239d520a983c048abe4456562c576e94a87cc745ecac83c054622ae70518aba45e858a2b1b73be53ed3))))
(br 167
(br 101
(k 5 9 0x7f1568f08ecf4e56998e3e50b3fa4c454968e9e672a547c87cb3e5633e3a475ca97)
(k 7 11 0x12b3ec7da143de56931f6e712b4752e8f89f13eb14283ed3f1525dce711e642d9e8b92b7ba0c7992e428fb28d1b1e68db1d2613e513e4b10798eca27f5084fa8dcf371ce8fa463f51d1eef37c87b9a6b142858c8d521294f5ca512052e39c73a9b712ae96cac5363e73c762a9522e475158588aa8c96a761ac5b4989355a5cf33f656ef))
(br 157
(k 7 10 0x117103a1b9c4787f4f89f5192f1f04690358ba62e7ba0c4553e4f48acadee27e2e1fb2b9f89729a8eaec9192ee58fa548b858cadee0b15dda4569764bcf4e58fb2c8188ed348ec54fe28cbb0f68ab1c8ea5e3e18e5dc8c5198e5d9ec8d85174a9b152367d946974fcdca684991a4f97e6223b032ed124ace527ce7474569faa6a352eef)
(br 57
(br 177
(k 6 10 0x45d2b10a81842d3ee98f885a373d47dce7112b8ba0c2849718e938fb2c5d9963a62e27c8fbe4cf8d83da849715a93819e73711f5d9962868ba4e561134323e98a7a8cd34c70ada6c0e16ef)
(k 7 11 0x2071747ce722e7396d0b14d8b99e832063a63e27d4347dce7113d11f438b91d12ee58fb2c8ea2e3945b1cacb2ee3e22a7cd7cfd1f35722a7195895d5caca9b3f85bbc26303678cb40e6e1e685cf53123a7993f377392b11f0b09f51ce58d9773711e40d2ecb8f9030f355d470b12e819fa798633cd0babcaddf77))
(br 47
(br 177
(k 6 11 0x13f0f7998ab8bcc48dcf47ba2e9fcac4f87b2ae9a3e4e93f44f9774d4a8bb2ac5dd35de24c9765c7c3ecf396842a8c7f2ec4b53d469624fba47cc6e3e46dce11a73ba60737)
(k 7 12 0x11b1263bd0b2b1fa2addf1f12baf8afbdc959d31f39e963944f6bf2bab91d2c48eb9e7e5b14628d9e32e461deab0e7469ad2e39c0f73d73c6e7e71039e7f1b23b179e8a3c5e621f246ab4699f68da7cbb29699a7f1d8fd343ec2e87b16ca358cadee7792b4c4a6cde063dd9608ecfe373d13e3fcddce23b5911d5dd1c2edfa8ed448ed1446e7e0a258a14cb16e573d13781a36206ad2ec9f99d363f77))
(br 177
(k 7 10 0x236e726295895a1c5ccf25620673a548385cfc9ea621470ba1885d0cfd95bbc4b895a5cf613e72cf51d13e5dd352a28cbb778e729b0b65c7c8d92b7b9314ac4552b438b88a9037c9fc22b1b73a7e6e10b74c5cf7216e70e2a69d3039f89ba6295a24f90a2a6c55de3bc8bcc52b11b4988551cdd9e4b)
(k 6 9 0x11b42d073f19f37256ef1de7bb2c90a3a4dd3d8d88ecde2ae7296a3a7e5649fd866e1fcefa19312328acde9b03))))))))
(br 132
(br 70
(k 6 10 0x1dc8e9e681a248f0e23bc55e16cf4189339c3a5070344a8c3891d3cc3bd272b44a5c5d8e52ed1e24d2b2ecf3448799b48941aa47c8e9418929451e6289738a7c07f40cbe934084d40cf225ce2ad)
(br 86
(k 6 11 0x1e4a1479265d11e1e49fb488f24c24c8f36c2c9f1ec1ad032c882979e90b25c8ea4d9e750fe4f87f33c32dfed31f285c0d2681)
(br 126
(k 7 9 0x1628f25c7fa56474bb8fa244f92e50a0423c933c93113f1f4090b7113e479231633f33d2623c67a4c50a5cea2629f2c42c5427b42848cee9f25c3ba4ca140c6423a858f73f508509eccf23ef9428a70eaa14088fc748fcad127f)
(br 142
(k 6 8 0x23c9709f4787cc9526791253b89ea86a7498834ba0406b430ee47c954e196cf4b9251dc77a3ee724d46891611074d2c4da3a8834648a9f2a6c0cbaa1)
(br 150
(k 6 10 0x10b0e22e89777889858891b56214e51a15257ccac299153e4fe0fe8526a7c47df222a9f3e5debb11e3e5424b9ce102973e5de42d9ef3)
(k 7 11 0x4b33c85a0c25c9358b9490a3223c47a4e4af30e52ed52395262045d906855184d4f9035097419e933c850a4c50a5cea3cc5d9e6a328450a7c539427519eb1428e727c7383f9448d91fa6a053f1509f539421c51e7b11e49b3cba20c5090b7782d92650a5d3f7fcac32d2e4989fa4d42e512e2173f5093f49bccdb3d))))))
(k 7 11 0x2a48911e4f9e47495254450cfd2e234448ab6313e508a144d4576fd152508e92842851f5491f74d2d2e1d2a15db947291224293568ad11e2360256c84e5548bb23a7b4fb4c0ea46ba52e15274c35199f88310da0a333f142478fd4488f224b222507313c89888d94b4c3d91a79568972528ccfcd314e508fd49526798e8cf23ea91fa45cfd53553314a441a82aca2e8fa521ed1f98ba5cb03)))))))
(br 103
(br 107
(br 126
(br 129
(k 7 12 0x40837c6d22af0b607316eb34f85852e4a9891b9ed652d05d87d0d1653c87d0d470b73f3da9ca191e2b34128f1d8d84588cd1ca3d66366f3fd1a1592dc95314084093f46d2d486b2691478d8819fc647f902b93da5c0f33dac88b46e8e4c44c5434f41c4833ccfcbb590699e92d48473473d9590d32513f2dcc502a3)
(br 87
(br 141
(k 6 10 0x89292aca549106f51d594883498d2e75056947374d6822cc7718c8c9e242a2e5e03798d2a4588548d250985a044288526a5e475ac974819b89ac54857d92e9f)
(k 7 11 0x4bd4c9789734dad0711da193710b2f0e2215159b9a6d70f0ce78a861a4811164f976ae0d2f1456c68389abc43bab2449734387897a7f1525e26ab0a9c851d9ba5efb2ae2544d6ae9f398790e2b98a94f117434bc9788ba1c3c1069fa4a1222d0940d5d0b0b))
(br 81
(k 6 8 0x115989e487a37092268788b27e36690893d91a10f849ed0a27e8da1f592374734cb4ac85b4694b25cd21e27d0f13ea348514baca54ba2be6927ea596d031f)
(br 75
(k 7 11 0xff43d1b22621469878aca347b0a240d1c4693e851a6374913f8986f878a4a345268e698dcb45595345816d02ab069458753ddae7e1ac2a669234ce8b27e12134d651da195a204909a4ceaba5884a042151a22cd22e5093dd1d350ad4693e3dd66371f)
(k 7 12 0x156fb13e1e27b19d571f0b309bd66928b085468d32d095224e62251545af54e2053504ad64d22557a4243ad650b371479693551d7afb12d2f5572e9022e66a7f0d25e9091f50a8b4fc6c292b91a4910c27891fa5a341728d3b883c7d15292f134a2d561cc2ce163d9590ba4095934d252d45a141e69219d494c51252498a247945af54f0f)))))
(br 129
(k 7 11 0x42c8ca12425fe2067e9728e39c8daca1607b38d1c40b1438c648c80e6e70f25bacd5e16a747c6c62a8625d193168e50cba464c55894d252712b284878d65098d9751a46425ce73da4b4340a8c848a723e1625ca36290b2cc40a8ca0a4224469a49470694b90c3792ee5948975c9ee86ad)
(br 135
(k 7 11 0x1163194248abc4588b4688b85a9c918e79aa5c12271459660a4d2d1a4895e4d543459c5570715e538e7558424ea558f62867b37b9d2ead18aa18348bb4307d1a6868dac845b9c85092954697390a2b3253fd44a4834a16b3434085794252d1b73ca42061a3e91a890e792c266aa3)
(br 141
(br 120
(k 7 11 0x36a044088515e51976b21a47b0f651b9c28dcf1d38d0c5650a86838a7c252af39ce28117225ce2753e8a309bb9e125ca7cbb3505ca16921169f25c17c69aca8e3e1cc8b10aa727ea1852612ac9ae6a970449e63dcd4fa34a8dce8d0f60ba693981a6b2e74589a902acb9d2e578a127c16cfa8d28e26f2bac9a546c5)
(k 6 10 0x21442a929709f56abc2b45da4885d249a9359ed5d0af309bab50227e8525d1a1165653f378583d94e519cc3d88b45d4e85102428a33e8851468156c5427a415251a31a5e6ae725ae5))
(k 6 11 0x23535a5a2685b9c10b2b51816c8b9b827a2c5b25a6b95d2c39e6a4b51b3f4bbcc2be0ee50a1aac2ed2e0e23e9a8c52ea7c38ad691840a3656977982ae3e3ce575720e07d2eb142f8ce8d8fd2d46f1)))))
(br 87
(br 126
(br 101
(k 6 9 0x21e81cc49190fa1a2ca388190a45d1d621133140a8c2263a0d28c9733d225022331d58a542247d3493743d3513355e6235d1c8ca13233a88323ee526284c3d0297)
(br 125
(k 5 7 0x205590b99888da5e1222b31b1a7c22ab99889325e12ad05d9b88ca5497919074dd271d)
(br 133
(k 7 11 0xa4972aca12711155c8679888fd5e12810ee3e96641a145250906978d64ad2166e262f90ad408bb4983a440d6c7899598ea5440a6a04191cd3493e44082791cd3594266ea323a4fcacc3e6208987cc458c7686a7)
(br 141
(k 7 10 0x3e4ad27a48e2a9f1222a2f918b415655a0c635d261e1231f0e64bb14819222452e6ba3c4c4993e43d4742856be487ac4244d69f4bc24a184acdeb222c969ac9086fa4a07432064bb168e5650991892d1cc741c56cdd271d)
(k 7 12 0x25c8ed0ca3119a1bfd0711da1c3c23f0946531ab91d83c8c40c911d68e5748fa469740dca147310b14bc261f6b2864f8ae27c2563b433b91d3c60e2b255e130f1233fe871d4b84762b3741d4644c4a9231f1261a51d4a95748c5443d228ebc4aba8691a262e61e29289a125c92a38a047d99a5cceab)))))
(br 101
(k 6 11 0x72a1e8126e7f8878ea58d144a92e1bd2344c742561eff38d0c2af2b789ca1ca78a04729e275a0a5e3c5f2514ff425633501d69b478188172c641bc811621f502895190320e8320685509134752b0b)
(br 86
(k 7 12 0x43c43e8697d2c1267d286127cc6c1e4b94253e46c6b39503a19c410940b9e1e838b6049c0dcf4395903425f61723e4e784a044266a9f0b9425ce938d9fc4f922244973fe1e048ca5ce9381849c6e12c510639498c5429e63031421ce8540d47094090f39494a463c9727cc5439e3620ce7abc253f0b)
(br 81
(k 7 11 0x54ce51ceab06f3ed1509069258de1bcab22c55a263b4307c93e284971b9b90343c4fc6dce2628150c930ab879cb35839fc72c644dd258489ba0e7d78b144ad0f9892524b598e91d1373ea7c102b373c96130b)
(k 7 10 0x1452e43ec2422c63739094f945a19c4409422cd222cd3e499fc5389ec3e130b21e7d8934d63627d013c6162cc80a3a43d1da1a1a8b05ed161e72a3a950fa8e9561bd7a911e246cab1ae260973548e8a8ea7ce307)))))
(br 127
(br 129
(k 7 11 0x4248b02da9cba5ea44173435594e2625c94394838ca5ca316127b17234aad2ead0a747887a7e72a9c4c5ca973d84795479394a72328e9ca975591549425c44a3e3a2ce1f3127e53471a3c648ea8f2145bf41e4ee4a88ec5d1e21e8b21ea19cd4ecb)
(k 7 9 0x20ea12ac799963cdca127572f42ae3e0d2a75eccdfa8b23e3ec7da4c1a4b18ca85e61a442434c85428fbcdca26f4b045c250b5715623aab23a8ba5c7dfa970b35088b2f5fa152a117a8b7982a4ce8d22a42863a59522151527a869faa9458fd2a42a663372634b1162a6a34339a9d970f))
(br 92
(br 126
(br 137
(k 6 9 0x10331c08da499e1e81aac157498791f8d98e9f10f0f70398a9c798f3358ad23e6755896c3cadcfd033d92d28f031224fa123cdf31f8d896a371d07ba4a130f3cd9697)
(br 167
(k 7 10 0xb3056a8f1b33a0e63a4c6388d98e7b454d20c29ea2b1b236c749a7c42a7e08545c8d8e4b4428ba96ace364748dd1e06a7096c8c3d9271d7d84fd333d93f48dc43d9971d8f890d1c49c7606565231269f12691c74399034b53d254f64b53d35d1e3697)
(br 177
(k 6 10 0x46acc47d1611f339a4cb131469de1e81aac23f592ae3da3f4734855a163dc3c8a8f71b3ba7c19e3e47d8e818a4cdc839499bc763693)
(k 7 10 0x4cc27d8e2ce1e4754743d17311478d98e2a73d87c248fa7e4fd1f4f8f927e8e1ec53c2c85a7e1e13f1f4fc9e89fa4c3c4b93e46d2747848a724637a5c454d29f14b838c740c96c6e8e9b91b9fa4e3a7311f4f88ba3833aac9727c54a2e1e43c8532c5593e4bc7e1232ca591ba1a6632e6e9fd648f89729e0665d1e3b77))))
(br 86
(k 7 10 0xe63fcd44f9cea949c6c4f48f91373ca51a971ce538548fee74f83f9526915973898cad9639a352f0f09aa1654c7c54b9d3e3cc54a6b1b4bb1c286e717473a34fe539434b88daa40e6978da4225ec7433bd2703)
(br 101
(k 5 8 0x8996344cfe8d87a06ab07d24ca23bc789f48c9df1d3490246d0326a3d9e6404a989c3d1a97)
(br 121
(k 7 9 0x15349232235529315d2a53e4bb9c3be3b2129227c4588d358f6978f83d85d39a7c234f635a5dcf0f045c7cfa48d1f46891b1d1ba791f14e4f92e49b9e3af10b35392e14f1b24678952c707d89a5d260e64a53d40a7c234a98da4c3e89ac4cd67da5dcf09)
(k 6 8 0xc72eacc19cc727ae754a4c40835a031346a5c39a9e4254f59a9c8d8a722a78a369323e49a7d8e2342eaa47116645a1426a7b4f96611a6755b9e1f07)))))
(br 132
(br 57
(br 101
(k 5 7 0x3949890f4591ea70e52b502a31f23d87d224de3cd0297073c7e964763693)
(br 121
(k 6 9 0x314c71de971de27c977d89f629a49b94623d4e851578d93f8987d236c53ee6e9327a24c973587142cef2373726b133e8a3a7b1b4793323a9e9c44cd1f4911d4fcddf6e7)
(br 126
(k 7 10 0x4ba0455d3785a7c28e6ea391b43d4e46d0b48c87a9eae8514748df6858a32169f878972169f89cb413f3dd1d4652c7d8918d8f7472163da04abc8d3e46d4b10291d5c7d8698da44348de409ed2f1f09bd2e3e4fcc7918a331e262e32526a3786b4b9f74928e569494953e53d5c8ecde3693)
(k 7 10 0x8ec0c63c2cad89f43d1da5957296e74de16a311f40c69629de55d0f40cc785ab4468ba8f8a78192529d2626b494944d50b4fcf5ce27c4f5cb0318a3e9ca8ea4c4de3a47d3723d3ee751853d1c53c3c599f61f6ae2165d24e3e23447cf44d66e4d50b9e9f5ce9f4293755c2053e4bc7c315357ca4c24d2e53c0d5b1b))))
(br 72
(br 121
(k 6 9 0x4dc87a469ba7c4de36930a145a9c4f8b3878933f9494dd253c4a4a6ea945b9c858899aca11373db9c3d8ba9354b1c7785b1eca4a5a739ae2697)
(k 7 10 0x47cc51ac548ab4b99c2bf1f4ba067b0e740e3a5688539c73c0cba8f0c53a8fa2842a666e72e87d1668d09354a173d428a710339e2640ce71bcf6970f640d02b31ce40c974695262a4d5b1b14e29e364788fc3cce3ec3fc6c4f94f0f428fb2164fd57918348ba678fa2c8fa9a9e8a751e931b25a989599e869176930f548a5c7c35beca4a3f1b1564cd0f3d93d0d7498dc4d2efd))
(br 101
(k 6 8 0x819ecb154a3c40a6e3bca98b90f73a8c3bd46226e70e747637373fa4c7791b43e6a1fca9236fd22e95bbe9e1c4a921e9bbcc25b4b4cecea9bf62697)
(br 121
(k 6 9 0xef1e2a314650d1c22d3e49842d0a54cb54737152c71294ac468d63dcb6269726642c949358d9c446e6a5f3be7a55d1d1471b9b81ed0aa324c3da5e26e7)
(k 7 10 0x27b4f12e1fd0a47ce751cdc27c3da5e3e28c97818970969f23d1f1634fcddce7111e26ae74f87f4991f40d465f09325e3e81851947498ada7cf73573c4cab8a32793109faca8f3d13e8991387cb55212689a468da7c1ec9bd5d3f0f4292346d1f07b8f90f96c4d2efd)))))
(br 137
(br 72
(k 7 9 0x40c878a78198f2f18e2ae1f0718e12e7b87bcc8f98a1754253840d1a234de6b2064648fa34de409ed2e4642b5531f0a93d8a92e95aa1315271b1074de3618b1b4f88fc3d035594e23e5b2acf315b9fa66396067b1592b23ce92f98fc6d2efd)
(br 126
(k 6 8 0x7f40c8f99619e8e2a6cb83a8c549f263863d64a996a7c0ef1b9b91b8398e930549ec8d9e6f98f898b951b8194d4dc5b224a99693743d473944de1ea3d04a3a3a79be59697)
(k 7 11 0x1070bd39d461ceab838976587b28c738f665a5de70f0e7519970312640d464b60e24c83a8c976589ba0ea3126c71968ca5de6e52069ba0e7382f47b518e737142c71352a6527cb9d3e39cc749835ab451d1acb07535dac47cd6f30a9738a9464c5819ec46a3262a4d2f1b)))
(br 86
(k 6 9 0xf911f4b9a48f9422ccab73c3c4ba2a62a3e5084ba2a7b73b1c2ae868d8a1a3669237293e68f0311f9f9498d87cc6e0693)
(k 7 13 0x39cbd163acc0c12e53c0ca4b9cea40ca18c7a4b9cba5ec6c1ecab87c1c1a4bd14e3c5421e29f73976b214e4b9a4a12f6460f6484bac718b1b49bcc1c8d246c3dc0df22f50305592e6987a3625e074923681be68e25e4617a1ccee9f2ac96a06a703dd3cb646c671ecd297ac846d2e7b0a78d99d26fd))))))))
(br 94
(br 107
(br 116
(k 7 12 0x15ee7176ff12d51531449424fd2341d2b4307fa2d4e48d0722d568d0ab91c2c9687b25292bfe7e1c4acc956618430a1489988670e65dcb4a586f399775191a6c2848d2689f1ec8da1e43dfeb3a883d9564dc3cbb308176ab96a82690ab3fe1e578ab3fd773144bf44a52d5388bcb5362ec92a6c4db9c565367b9f8bb22c7b42c448f69b9888921644a843da6c0b66f53a356703)
(br 126
(k 7 12 0x2db4113e3fd4f3111e3fc8f5588f4f93113f4f984f629cab27d675907313e613d89f83839935665ae2a27c27e9f26cc25d9ec5593f070955795626caf2aed62bcab12a9f9ac54d3490f62ac9f8388511a3959855dac4bc69a8a62ff8ac641a54e1bd3610f25a6c87a9caf858f726cb37983493c4769298ab30f0718aabc48a6244d1facb4c8fa1e47aed561a44766f590a7478a733cc5fe89)
(br 121
(k 5 7 0x9ac1c0e34b35c8c91a9c0f6855394b2153eb32320feb3224524ce4fc8d0a9b)
(k 7 12 0x1211510e285a46530f2630309109f489c646f7085a2448cde59a455e25e878fe7b9ece74d88c9ed0b39d4e293152cc0871991bdd3e2067b08ba6e0253a244f8d33989f429772312f80a524744f9ce85a469213e91202389f6331547c6c2ac59822ce33555b9e1e0e22151a4a66a1c458a16329f7b873abc8a890a5a611ff153881f4ef1547aada707))))
(br 87
(br 116
(k 6 10 0x1fa3c60e831313c8b1428b310b94c1de29f0ff4da161164dbfd0b2ad12136ff59a0e1fe8b112ab151739fe308fa44a6c2ec2e630f)
(br 126
(k 7 12 0x41c245564fc5491d6423c953393e0678aaac98a2a9f2f90f4749109a8aa7d6679126544ce216620ff34a7c3393e44e46499437fa462a106489bcab23a9322a9f8391d2449f59c6434898a0c4a89549c7439a2a9f3c92b2629f42833c5522f9131878ff29248eb2ab0ab24cff25a3e3a3fcac91eab2b2429bc934889b4c50b0492563a9313195bfcce89)
(br 131
(k 7 9 0x48a4c51d23388359c6769f1353bd3e149a9a2dce1c41c48fa4bbd570f12228c8da3dce28c8da44de23a404e2952448aa3d56245010fa47c7526d312a4893e2144f8e72ae867113f0b9487d244853bdf2f1)
(k 7 10 0x911669f43c245263e4b34fbdc26cd37cb9c499493e5ce1ff470bae711d73c0c3c8ab44c3c3e4e7ac8ff48bde4a8f21e1f5ce43d033c41de94c2e1f259889f42ce701c839389f6528ccbe2a27c1a48e9e64ae75984f9747b9bc859a6931ee1bc9f73c6c7bc95f2a3))))
(br 127
(br 116
(k 7 11 0xd29f112226624d5311135134aeca29454496627e59a6e5223c4dcd2a7136559773f13e26c42a2c732ed4f23136398a75dacea227c9b1124693f370e65dace630f22e2cdce252112fd98c3c34aed4f03)
(br 126
(k 7 10 0x8e9228913e2ec43d965da3c81a1e5d8bb33a9d133104f8cb19c4f9e54e5f9889f5988f0a7879773111e17681cc53f53c751359122988d30d2bb83883a7c4fcceaca3c19d362c51e34cbb4f8bb53cc4be454699ee5dd456719)
(k 7 11 0x112732ec53966558b3225365dc3c449665d8bb48bdc989214485da3a9b24567030338d29f8c89f23dde11547aada707069598a74489b1128caec1a64214e8511ebb8cacdeef311e5382ed128f0e74dc55a648c544d38aca44790a929211368598a261e22e8f2868ca9e061014dc845d8bb404fa34c55eecb)))
(br 77
(br 142
(k 6 9 0x2b2fd45c818f98d871115564d2fd0617ea261ea72065192379848e4b0f40c8bb4d9648d1517669be45390f2ecce897ebbc8da1e4948dbe5a61669f9c42ce1e81c96b2166a321e8db4c51c0e8ee7)
(k 7 10 0xa7103929960bb34d3f1f48dfaef39c175ce0b2e723e4a0d244bbc42925252852c912e7658539a4897e8b3025cfc104db5122616a70c23e842d4433984f1258b337b9dd30f091d65fa799d28b8a33cdde3c42edfa79bbc2261a32c9793e8519689988558f73f4c44586196aa32374c3d4e46d03202d31250b244b2cb1ba6628ac3dcf13))
(k 7 10 0xb320e7391710392b9c8a9770747aac69a4a79891aee0e3e5157ea7c41cf3558f93cc7cc1d4634c7f1e69121e12c46aacfe34cdea37387d22c83a2a78a8c7ea0e46cf33a474c1cfabb2361edfad34f94f13)))))
(br 88
(br 107
(br 116
(br 132
(k 7 10 0x3aa0c4ba1492a3e2549726cde0de97918971069b9e9b4388539468969853946d31e68ba469b36cb426f1345c37c7e9a46495bfd359f9454d45dd352d919f416c9b1a6ab1cea3a58d328d0a29c8f1bcff81896c8c9ebfd2e8d)
(br 129
(k 5 7 0x11e57a630b0895791ee71454487b26e6250d2e6f286464f65d898b9536ff)
(k 7 12 0xf72f39c9f1bc9a8df1f07237c5c235570707b4d87d2153f230f64f9234b8246854f9f63229c974683dcfc51c1c4d896a153f2369c6c47d174d89da3e7b6984b9dd1a13ed325d351bc23693238d8544f7171515a51246cd426289268da31c97469bc4f95627ce64b87b23d772396b944b8ab8388d9888525a3b9429b17642b4ca29c414e47cf6a30b9188d26dff0f)))
(br 121
(k 6 9 0x8591a7c9712e91c844f94b214628e642cfd46638a1a041373f2365b233fd2f091231ed4e1fe919ed3e0d27b4b897205461ec508b72323e7fa5d36f7)
(br 131
(k 6 11 0x878348eed34a942bb232972163dd8a156bb39d1a8f0f734e8e1f48d9aa8c558a327ce628ca49a6ab1ee9fa587ba7cab3fc1a556e74b9c4b4a928591a46c3dbde3228da685)
(k 7 10 0x94c3c0b7233fd1af70a1ca44bc65ff03081bfce746c24818739cc53c0cbb4490f4252e31c5d92e77284af9189f1a6890d34913e4b8972bc3ea7e47190d373c250b1b25e55909738f740c34e36e725843d0944b9c5350d4491f468fa429ee6a525691ef5142427def1915643d1b24b0973a347b89f8db4d02a3))))
(br 87
(br 126
(br 75
(k 7 10 0x425192144d99c50e467c91b2144ae8e1acfb919c61251dd29f10f848673488f3a8e51d5120cf1911e339de87c2502ab11227c7da0d0a932a219e42484e506790caed21a63223c6291e26c9f2aeaba19c4a98951c55654e5667848ab23e5b13e4d956710ce428d238cadd2ff)
(k 7 11 0x11d07fcad1d448938cc8c1971f8ebe4838f941e8e11e224cf1f41d2611274c1c9892af98588ca7c4f9263e5094a90f4d99c255268f9188f41c29e564ad96ae8e94aa25fe730de1126f7f926212a142cff3a83de466f1122470928eabcc4ce931214c512ff95891c261e1072b3ec4c6321dc7d97e132341c9a92b9d9258487bced2b42e62f94fa14a0a420b4bbd57470efa3a4c476a6ff98947475f303))
(br 116
(k 6 10 0x11b1270723284bfc2549369a0631cff84cac89a3e06163a0e7d8d87d0e29784a7c558ab839074c4962ac38d150928b074c50b378c513d38a6d317fc3c4a8e23fc9336849cb41ff5134c3512e5)
(br 101
(k 6 8 0x80b1c4db4d0f10f9190940df220684be4df0b21241e1e0a6a2663473e606ab14243d364488ec24538ef0f91a0eff)
(br 131
(k 6 9 0x1cb0d21e7d0e5499571d0e61df0f09344b9696a3072ced45968395fe695161a2ac9f3e8d3292e58e9c44f8931de9f7b8ef87896a5473a8c8d92d80a4da685)
(k 7 9 0x12ee727c4fc8c3de460fb45425f2631ce53839cfaf94f8c7212e749b4c07d7cb1cf749909256f9738878f9818933fe131d92a3c4990f7390f10af722653907031ee2170f20cdb25988ab1de7ba4c10b96cc61ee74484fa56f71ee1266d84c9473c6df2a3)))))
(br 127
(br 101
(k 6 9 0x4c498c0c26dee0a59de629b87b9c3f51d0ee8bc8c549fa2a643318792b49443cee8bcc6061f443dfa25687bf4fb317ba3c2a5362a47b4587ecc4e643d1d1167ea568e8fd22e1f3181887cc5eea7)
(br 93
(k 6 11 0x7e9d27d254839d2107338f67d255fa690fd838f6a1087ba491bf5073ea1474884bcdde112511428f99dfa23efd3a53697081c953640c54a14fa1d4839cc2d9f5fa8f)
(k 7 14 0x79ba4e50a99f849d2d3f034cae7e4acf3849cb3b4bbf4398e973c3c24250a76697ebdc24ca923a4764223e6289090d1e6287a3a4c5ca4d91d349edfa26c3f4f645c3ca19fa1ed36e574c0c749ca13f1f7e8e93cce51ca8f9433a44ad1da5c7cd2fd4b82f89733ba61e0a73d8e51a52efd0d2478f61d4e51a52ee981aac739fa4d89899c98a144ecd2498ee429ed3ed3)))
(br 77
(br 115
(k 6 8 0x46d0343c3a53e24aa314b37b2c368dee987cc434c977493e32c25e7a25e5a1be62e9878a925de709)
(br 123
(k 6 8 0x12f37a8c23c7b4f92634c87a9c8f1ee46fd28e1771737926cb00df4d5dc5d962ec49d1c87977237e85dc8de709)
(k 7 11 0xde40d9640c84a62e574854b4cbb4fc5c69a620ab9de12fd1421f4eee9918a910948d31749dc3a4df030d322d1d4264648ce998b2d4e3cc3f4e9559bc50c8d2f0f23a8492f5191d43d097988bcc412c6f98c3c1be630322f09658cb40c4b93f351f24b9bc539962626732da72306769a4dfaef)))
(br 132
(br 57
(k 7 13 0x749237e81f526e98ba7c4f469a7ce574842e8e91ba48587791bf61ea71963ec47cf647cec8fa4c09534a7c8f09a3ea4cf70b0a13384a9a45352b1f24cf64953f43d1f237e87b24c395273b08f3da6a23c8d378e549c5c298ce16c934785b1a4933dc8dd22843499650a04349432324de6c7047ba54e1a64bba53e04ba393185ba4cb8789723c85a9c9ea4a812169fa4de6e7)
(k 7 11 0x3cc43e2e79b2c5588f42cab24d9679bbc2ac54896a3879e6e70e74594639c7787ca9a91a15eefd1238b9cee969891bcc3dcf63de46fd3a5769f0e2535960f6bb7989191f27cf6bb7e865c8c9f40c1ec8f9188f9ed234faedd2c7))
(k 6 8 0x176fd0e921ea369b9c5492374874c3c459355dc1dfa08573c6c8c9f2fd22e73ba5a69f0a145842c6c7cbf52634d073cc41e1e314d341e36e91190cee9919192a491ba60e19c857cbf53ec7))))))
(br 85
(br 87
(br 116
(k 7 14 0x1fa91035d12d322b0f96878c1c971ca25e1e81892d0c9378a261a3e50721e2566a499af1525c959ca3fe1e4acf126b156ba25fa2127888b1472b8ab5c83b944bd1c1535ae6f158789f839156b92b394d743c2969f38d1d2e6f24c43ce54bbfcfa69041a7b0f1e329489033c89aa7c912d70f21e26d0b48b9c3c922d78a816cd2951e2879154a46123c8b6b8f14f9ca7d10f309297887e9af6b8aa460e5d)
(br 126
(br 75
(k 7 13 0x47909388a0d0c47687591fe8f2a61de8ecb449d414784a3b438f91d839594261e51c6f6b884ad3437f84a9f4ce21e890ee7d659a4628fa4a9723943e9d59617c51cbf4d1fe5b4787fcad0f0d2d727c8c97244c743ac24e281)
(br 138
(k 7 11 0x27cff43c87840cc50f3fccf570d23c9027f96b4bcff1fe6748a561a498ae477d24a4be63a28633d24b987cdc0ce7998931878692a69fa2434ae63b07069a18ce29269292792e84a9a428cd2899a834d2497c64b914647a2502d7)
(k 7 10 0x23a47d1d6b89128f5927f1d35cea8923af913d31475a3849ab27fcdc4fe3a23e821d6420d2ef98d1d12245f30310f9891f0c533cc68e6b834cc4d75c8b98382463f5741df243ca08752bd1c48a1f072268fb5d12f1)))
(br 101
(k 6 11 0xf90da7c9f440cf22047991a2a7ca3c0ee339a62a475f2952060d3a6c0e8e34c9b881a1f3148e8eef3fcee8910247c879ca7d4ac1c40840e86f13a8e583891a6e1e0fa690fa919d42125bbba05de97)
(br 131
(k 7 11 0x2026ba3a35c478e31d9698411d40a251e2eb94409494a4ba39c5d314ef2925c9c6963bc94972349c52f0f1de698d7a684b61e8e9fe690fa5463a81388d714973c3cbb151721c45c97442e52087a8e5269388879436b90cb92edb4a39af4d3e8713e61af1)
(k 7 10 0x3e43ba2440cf1449f30d21e81a126d10b3092e39e063e5e20f91de971ec746d84a0443d031ce81c24da5d0d23c830a630f40cda1ce692062a3c4934d443dce3c4d36ba05121a6e77c879095369f2449a478a1e43dce42443dcf03368f17ca064aa3)))))
(br 107
(br 115
(br 105
(k 6 9 0x11f3108f3d9121dc8f83cb45187723e0e1131f41c8397441cbb0f74d7447d464255a2268fc25d20d22e85d47c860f4b2525182f93f3ba548f838349f483975d315)
(k 7 10 0x3a4f322aa323e9702363f351598fb15e631474a360e13550de611b3550dd31f24292a6a40c1d2e50c41e968d51bc44b93550d464fc9aa5c4bacc4da6b2f09fbc4f6599093fd2f4356840a3494b14468409c48d4b9535183c6a6a59c5173583859a34599165d098a5297a36a2a1bfdd30f))
(br 143
(br 126
(br 52
(k 7 12 0x4c51541c8384f44827cf6314be44cfde28aa2c9f90722696789352062aa311a3d9538386f4487fc1c37a2696205353fe2ad30774a84a9ed071074a97d1628d12bb27e52c45cfe8e184894095343ca9d2cde52dfe97)
(k 7 11 0x9fc264a24692750f216d2228cd32ed725d0bb16c6f4891905d48d24b916d1627e8399d1a2922da352e390794689153478cfcf622ca5b4d6634ca30eabb448890e4a5bfc52d3f74912754bd642134b4b9095d867699460aa848cebb12a27e7b42d2fa4b4ca30ffa581fcee7e84a5cb681))
(k 7 10 0x2b50905cc555ad30892e51a27e972868b3894320e8d0fac55181ca34c527ea4a1225c8d5cd0d5af114308d38cd4469022e871314d28b9fbcc119348ff46a5cbb84891a345192f430459c445a367f35789432470b879230890f68d309772d11254d770914934c55a6e9))
(br 150
(k 7 9 0x1171e68588997a2f3548c8385d92e87a25fa749dc0c2fd518614561e12a46ae483ba5a643c46cd48389174b4c83bf5765d21e22444a0ee969889a0ea311274a0ed3a588792f69ba62a26b3f3f43f4de91c3d2e4bcad0952448969ba444a0e87bf57669)
(k 7 11 0xad1073fe7efd08a92efd9fa8c569d2729e20c695bfdfabb0bb90a2a15a3ec55d21bd0b0f6ff7eb4c2264c525465ff3f7e84d67efd5184fde272c1ce93f5763a48587522461455fefd699090ba40a8c235ca2968d78a1e235a7070f142484b4c41cb325a470f46ba427e0e14622cd328e8f139f94b28ca5aee5e2cd312628acd437a6a19d032f87bf69277))))
(br 127
(br 129
(br 101
(k 3 5 0xaba8e8ba3c56a12a7)
(k 7 12 0x2e9ce9122e948abcc4975c93d3144bd5c738eb4d8481f469ca4b93fb9ca79784554e4bae47393f538912e4729a52f2911e23a369fdce22aa6964456c2a69742ca9a6953862a523a9640e24f3d9a52f09a1ab41128f3b81e489ac9ec2e4f644d0cb32328f53941123194745c8d28b23ae54bbf45042da362e038acd1a91112598a19fb333d9a54e26295aa4224ff43315ce1ec1c51e3da342b6863d9a52ee9))
(br 105
(k 6 9 0x21e9faae771094563e49ab40d27b4563e47c44d1c2329f30d5ceefd0a5a2a9347c1c4051d3b880a3a2a4894561e7747b2c404404e34b23b1583883c555a23b090a998c3c4d8ee47c5596e7)
(br 135
(k 6 8 0x8d4548aa3c1dc22696a798a2a7f24284825e8709568a595331455962cc95a4a972a2496864c52946dd425e7a2bb5146ccc4687daeb15d2e7)
(br 93
(k 6 10 0x394fd0fd4bab453ba4568e98489f41c05f9b9f4953491e670fa19d72212459f43e92a6734a5dfb1f)
(k 7 12 0x394454ce3ba0e2b4e93f6131f1d2e71577ea3e73a2c73847e86690949a4388b2279d686e7569e639c8f9ce8d1234ad1fa5a66697484ec9fd5cd2ad3a5ca15a33cad374fc2b51a19c31a7ead34d5c9f89f4ac3ea866984923485cb3b08baca12a8959544d20ea9595a8d09a55d4341cd29f2131da5c7dfa97)))))
(br 92
(br 115
(k 7 11 0x32c54a8c4a4f3468f340a5c2133511d7995b3f4b90951bc415307469312cd361e22fcc41753623512cb227073f87b1133fa2546235430fa56884c94ad46cd42867184a052f0f0fe77a1e2861024dd0e62213437c9fc9756c0c40490c74ae9530f838989130f2028ea1e7f658819eca5c1d5ad3)
(br 119
(k 7 11 0x8ea1e8913e9721e69c1c4bbcc40869448891e25f8b89a9fc6f24e0e08189a243f4d22e97cee1e644dfa69109799fa814ba8c15d1729e2a28c96a3ebb7c83f8df2d27e69a4e0e0e28d0fe28cfa694bab45185f123a190f98a25a61f244cdc988d343e9e9dc1cfe08ea6290bf4ad729a48d10343e5a3f51d7291d84a052ecb)
(br 83
(k 6 8 0x69cc65e13e8703042e6259bf65a44d594c4a1a62ad81c3c4b69e9d83c8ce2ebf40bf577e9a6ad9894f4ed6707)
(k 7 9 0x4688d9fbc4a78819f95ae526289872cfe76fd0e5659e656902227072868ea26f32c696b2d1a425592624253189a0444e9248e62697ec3c22a692054622afd0b309ba3cc5fb2d06725de62cd23146abcc491903157ec7e1e3f48788d7885d8fe5d729157e9dc729e27e88121f358a9a60e9f))))
(br 77
(br 135
(br 115
(k 6 10 0x16626b3d1d28d4bc2419de64559645496c2446cc5d24b15a6583bcc5d242432ce9789533123ab3454ce153091d28ec545693d748ef65cc4fe5d)
(k 7 13 0x6725c4543aa623d9663a62a674f8e953848e3a2ce12f30defd25ae94b9a498a1219c7b25c8a9e42e87517662a91521a52f097e9154c47b2cc97749dc25d47568a3ab31d28f317e9312a6a3a5dd303112848d31fe6211a69c8c2263a74c5434d1a44cc54e084c84d26f48d2ecb))
(k 7 9 0x7492e3a474a7da628651e62ad10928f3156ba6071711e79996474ad28e8f12eaca8ecb8194723a47bf48aab44c62ecb69bbc4fe1252c174fea3ba4424fea3ab6061d31523a908a984a2b1f1d2548a9848e94be2b13147748479b54756c0da6e7))
(br 72
(br 137
(k 6 10 0x749fa34a0e9f1f27e9e608b3e5fa69ab60e40c49c1c81c3dd2a71d28f834bcce913734bf61e4b493838f323e3eab5de970e93ce123a41fdd241ce35112d4c60eef87a061ec7c8bae91de87c1da6e7)
(k 7 11 0x81be55b170978f8fd81c3c81844a9c970b68f7e8a1c549722af9568bb21e9779bbc43cd314ebb13b37a8e91a5cd214ed349c1c3e55a799073ccad4a442cef79d661e1dead81881ab43e4c30769b9c25c6985d23e062352ee98b8a71d247dfa978781a4934ba2aad1127c84fd4b8fced2efd12ef37784b90f42d0312e81d0e528aab48791f499152eba48594312f2587bcdcf09))
(br 137
(br 115
(k 6 9 0x42d464b99c3f9de3a6668b1357489779c240fec574c0c3a52e32c77bcc9889762ba6c61170710215394c1e6a9738c3c748449f283a34fe4553ed3)
(k 7 10 0x96927070ba22a84aee9a2ece543e0e0be50513477e9dc8a9de1e2e98b8fd3a4ee3c478bcc3d9f2fd21ee98f872a8caba7ebb1d28a9522a5290d2e95dcb60e9f099a7ef11479f92d4fbf454a3274b960e26acb1079aa3e65bcc37a46e9196246e94251a42502116849c49acdcd2fd878ad045a12693891f4b53551bf496bcdde97))
(k 7 10 0x6989734ba44de3e3b8e93f417dd226e697ec7d2e45d970f22a7c9371a71765887aa444aedfa25aa92ede624c47e2e9d9a48fa568ba1ecb21e2af2b9dbf465a56f34bbbc25ce225dde47cef23e3bd2ead12f0f6584fc5c4fa8f1f0979ea630f7489fc2c4b8f11de979ec3de6e7))))))))
(br 79
(br 124
(br 87
(br 126
(k 7 11 0xc51d4a6339472b069268692058a1dceb1b08a92713476372f0ea4285098b1b1728b26e6e54567231ee47cc5028e931f7bc56c64bd0755c74a2a628eb1b0698a98aa39b8a341d673b2ba9b8b9ab8792849b9727d1ad8e0fa6913498b143b9d60f0b)
(br 116
(k 4 8 0xfa1634dcfa612c65466e8563c6c348bb15)
(br 86
(k 6 9 0xb347cef42cc512fa58ef316563bcc526e76f710b3bcc540885ae4eaf11ee85c5445509059c54d3513f84266a91c55362e4c74261607f8a9a478a058b1b)
(k 7 10 0x10b3dc84a5a26e57404699bc859a634a4c84a265d3e92b24473b4e1b1b12a4294d1bc3de36315293de0e933e89508386a1420f359d94d8583166f611ce7bd35267d3487da0cb32144ed0b8f9f645484c758a9520e50485a2e367d2e883c2c9dbdcd3216ef42502a3))))
(br 92
(k 6 10 0xf107d499ce24d1f26ae7788ef18e8db9e122768d1092ea6deef32125352a3ea8c8d9ce1ce757888aa6dee2344d62a6911a3f936e763ab44b4fa2f2bb3bcc73dc4898f1f3088f9497ba062afd)
(br 132
(k 7 10 0x11f1eeb342ca302e90b498ba3e2351d07d6988546d35cf1b1ee8d8be63846c5cef31ce639cfb1f6750b28d4d873c6cf7091a6deeb3073a77353f92ec734ab424d1a525f631456942fb9b88d08d4dc95ee2edde08d9bc6c29e6a92a531326e8dbedcef309712f3715a47c7d8e226d313b89a3ebb778b328e9b4ed1f0b34dcbe9d8bb12a854dc8deefd)
(k 7 11 0xba39d1b1b34c46cbb839defd1d211685bcde22623cea24c6c70b2c6a39e658e168b7e8ad3a441926611d2971269d9cf151fa3fa163645cc718e8506121451cc34d8db9da61e6f10429f58e8c82ecba42b1d1b1b34c83bf523131fa29e361477ebbc8dc5d761d317236e7698f1494e9276919374be264bcb1cc616fd1d28a97651c9dd6493428a139c938ec6d8e2a225e4fa59e2ad23e52d5191bf5ee9b))))
(br 115
(br 131
(k 6 9 0x44cb91d254d168dabc4597242c4ed0b3e9a42630b3eae442cfa4ec3ec2e521353ecee36e957845a368d236c515e22e7e2bc8ba583e9c56d8dcd5aef1)
(br 116
(br 138
(k 7 11 0x26c7d25628e168dabc3eb1431c7d8985127634e167d97f898ad8d9a6121467d884d5e1642489a6e7d8d9445192b7d93f5bd63213578587d2b44597c978d9a55e15a8515a7510b46e125d25a9e87b1fd5a6907b6995e0aeada7f9b8e31b789f5af3511b578adc5d1f13d4de6b1b8488d9d44d95e3e9442e8fa569a62693)
(k 7 10 0x45c58cf71307d4bc6c8987b1363d91452d36b342e6209b92a56b37fc3c87897899312631342d1b578af22f3f1354bc6daef10d2495661ec1cd1ab30fb46d1a97268b31743c83d4287335d1a25cfa510f13d846c3d664951f45c9ac6d2e699e87d936c715a1f6c734e9a26a7fcfd1b9e9ec1af1b9aa5c9a90f92acceb09))
(br 121
(k 7 10 0xc51f709152b923611b62d653578b5c5c9ee236d7236b97889ea146f0a98da4c2149a1af2544c2ec6ceb3584d341ae2646d250d7133ee1207d234d67dcd57207d2e637350abcd637096ba5c137092164dae61e26a4dc25eeb3)
(br 141
(k 7 11 0x639e2b91e22b53d54c2478b5c8e9ae3c5720af9750a4d126144d72e9d6134d2120f7355c8630c662ab55e4d41ec81a18569ee6b096ba5ca28ad4ecd226a57929524d24a4faad89913127498e88e8ad9ad2456ca5ae4dc214d33d15a859a6810ad9ba5293051cdcfa0ba0d2af42b5e7a174579ae8115e2bca39b87d1aca18983f92f496b9f66956cd61315)
(k 7 10 0xa9989fe579730f22e879297f92957972f71a61d5521d44d0ea7152d663fd2f0913669937ab86bc851e1730f1fef71213c8ad34b4c6b972f10d31a69fb5d0a4d5e3093d852e12d706b46ae4a34b890b4c4d95e1edfe5cc3c4d9fef72864d9a67b88f7f94b1375b878a310a39c3c4690a478ead385c256725)))))
(br 107
(br 80
(k 6 12 0x424f104fe133d428c27893f55e460699ebc5671b20ec70629ee4683966f711b3dc9a46cabc24ea04d849ecfe46c1d4fa26c24f78c81449a3ac25fa97)
(br 66
(k 7 10 0x839752312e20c34d24f71b0972ce3227e792444ba7e69a4bf42373548c4d61a1fb1b9ed64d24fca89599ac6dd2f11fa4d88348c9ebc4d21fb5914d41e6a2349b919a6920de419664bd35070f64dc8e32f701065d9ed5e3626c7f9f8f728d661fe4d166419d52e0ea973de4709)
(k 7 10 0xe71b28c8da5c37a4641d233084911ab94bbdc7b82566a83a472d398f70b39a86b20cc71ce472da58b305d9f9675909f9ee368393f8fcd41ed8e1f5ef237893f46c9fa36f12369fbf4908814d63691bdc9f93f7e8ff4d49aab33f277517b8b1cd4789fb598dc7c1f474934abca4619a8269c48d91cb52e69)))
(br 127
(k 7 11 0x10750a2d0f2765088b4eca191bdc1ec4990a9b7bacc7e8b97b93712f3d1d2e518a9ea4af718a4ba46fd12325dfa24a485724ad34a8b15ef1f34854a32fd2522cd238cbdc5364a2ce7b094291d4353d21a9ebdc74b95092128cbf542bb)
(br 92
(k 6 9 0x10720e4feb225d3f41e6a0f67d27efb91b1c242bb91bdc7b9634ed2e29a7ed6483cd43dc8ca69fa41cba4d5dc7c17d072cdee1f50725c5494f7e9ed8e93)
(br 132
(k 7 11 0x48c971364dd3d508a725e5ab30a140926ef0bb2a53b9f8c54ee6a2043ee524fe77354b8e9314fb0fb399761cb373dcee461cc13f359a55a975081ce7e7b1d29fa5d26c709711b239d8c52cc9dcd5230fa59a14932f85dc8c91acd36f7)
(k 7 12 0x8fa768c859c3cfda4a04638978fd648c85998b0fa4c8c1a6462ccbaa113f25d0763a4c48d7643d4e9b07d3bd2e09b429430f53896aecf109a9f5770f83878a2cbb1760e27ea92692a49aba67e2469aa852d87a5c5d87d7889aba51972c1d8f13)))))))
(br 73
(br 87
(br 86
(k 7 13 0xa5c1ca2a0f1b11b2372b9492b74c543e494c54fef70b397a36a197217d45169514db3f25c85acc4da37159493112234c55d2244b4b15f3031362cd07859d244d1d7c842e62752167d5cbc489881a1731216b3928b310b59c951da193726af925c3e90a36943858fb3fcfe3709)
(k 7 10 0x10b34c4f61210d7cb4e561f47cc35231b23a42616224f947656217014760e12b8aa0e292a6cbd477cc76368f10327e8ac26167790b46da629644de30725f1580a8c8d889788d32af0b8a88691434cbe5997522e9))
(br 127
(k 5 8 0x7495a212ad3a5670315a2b490cac4255a242a995d344d55b1565bdc40d155691f4252145596d3)
(br 132
(k 7 11 0xb346a6e96ba4478a314e8f8d91346c5493669c7dd34708da069b92839c954646c69c7d971d23e34e3640d0b2cccb22ad3a78d323642cef34c2fae63ecbb191b0fecb89847c0cf71fc4562e197314563ed34dab407363cfe1631e2631e36f3)
(br 92
(k 7 9 0x25cb31def312f1b18e3ccad31e7e1fd1d8dbc45184d8bf3f46d5b0315223617e3ecbb18ad32c2faa69e1f298b2cad4dbdc8381f4c252e428dc75464ad0125a41e431d65865bdd0323e85a36819eca78be8dc1d5ad3)
(k 6 10 0x207470cb7b846a4a65c7d1725f0369ab4798a734d5a25ecb0a71fd5b0311546d96c71258d9034555a46c8fc5596d34dc741fc8ea6ca78d89b3be061e2f31e21371d8ab2c4d89748ba58f13)))))
(br 127
(k 7 11 0x74c3c929d3030f6449031ed5ad308b25d5a74845a5250c7b84ab46bba6060f645ab445ba61e0f6ad7ba9c3dc84c3d368390f2530312e40c9792c255a25284c0ca8850ea29b92a570f74acc2a22a643318788925629c45aa61e56cc5eecb)
(br 107
(br 81
(k 7 12 0x22483d2c8522e839851b12546e9257c1ee873f9494774c0c16644a63512583da6234913493a6d61d33f224972ceb2524a593f8dca4899ac3c26e1e22507a5a2e2967f43d1625c4d62e898dbc42cc89b5aa64fde64fc81a24b32b9171551f1668ba6b0f13514e814ba073f3d94b0ff0346c8d892d7e073f27e59c3c9709)
(k 7 11 0x4fc4483d99e7ef18d892a3e062131f40c9fc6da62628f0ce59ab42cc89acba61e9b03c67e8b8d93f02147b98d65d28b8791b2b42d916e98188f25ead06d9889894c8f4490343d66e969a9c8391f4fe364951b25a37ba60644ca19d31f28e9aa3e9fc6e1223683cd61e97))
(br 77
(br 55
(k 7 11 0x10f0f743d1b5690943dd29710f8188ec0e7e164da27e597c8819de9fa1e594ba8c22ead3a4f34b8569e73f78a063cc34a8c399ec96a12e987acc7b825d4e3d9d33187b2c659d232ce9ae90946cf7a58e92b606d3)
(br 154
(k 6 7 0x46cf723674c25010978d91747dee2148da5e12ad2127bbcc3d925849662a2cb1e2a5c9497976630f)
(br 163
(k 7 12 0xbe33d2c731d256c0c4ec6b8d9ee818e98795150c731ac6784a5c13f84c6c749e70f4b8e98195c32ce963aba236c74b8ad3a6067b0f98d9313e5211f31b6991b7b8b310aa5cc61e52c53a16124751b21ee914e47ab6065d1a623c4c61ee9a58d325ef727f1b16632c29e7ee998c3d0a13174b1c74a3e064b)
(k 7 9 0xb94247897284cfc1e35b1e2a8cbc369a61f311eeb313f788f384847c76367bbe423e8dbc55a46d031968db1d3f8e8f780909474818f7312ce1e2373f0c78d9ee24ac781a3cef0e99f96650d4b32ca5a064f5e2e998c3c9759))))
(k 7 13 0x2cc1bd5a2b566971a6798839f28b56a9c7c91b1de87bcc2046f78a1ecb4b8259073e4ded35190f08b839d2d353c4c09143dd21133e9c48f798899ac3da455a97638a9518a1ab4f33a54e14656c948b81ceb3254b61ee9054b1e164d61ef359c240dead0def33584255b353d88dbc4398d64b5633dc3c2fa56f7658424f743de697598ad206879ec69a1e79acd4eb9))))))))))))
(br 114
(br 91
(br 82
(br 84
(br 70
(k 7 11 0x65922196d312a3e8ff3bc0cb60fa731ad4625a950ff7d8fb9d89bcee36770be5352b033f97445d1f8199640d62e907f12a6b0d6ed2886b28cb21967d0d340cfa5b055cdcfa4a9fcc3110e63b85928cd6174fe85)
(br 62
(k 7 10 0x209fc5193f2d85b5785b18c573fdec15c249fe232d27e679417f90d9791140cfe1fe5b13f9a861a5cbc424b70b5787f16d46ab276989fe10673a2821e22610d6859994611e4ac7cff22e7fa3f4127e839418fc2c4185d35881a1cea4c51130cbcb6d311f2b93e11fb1b2cf640cfe518ff25aa58b28fd048b92d9fb0cb697)
(br 118
(k 7 9 0x771fd2a6114f4a8ee4a441cbc53d2b1f578734360611f3bcf697cee22750fe5190d81839a1b034b8ff6994f1079f90d978978fcec8f8732530d81bfcb67127646c4be767fc350625e83020e1b2f94bfda685)
(k 7 11 0x34e7a85131554ee3591e2565a1dc849fe8f0eea31333babc578d6478993b9fd5625a16caf9e9c442ae44cd1ecb10e32cf6956997440c5b1dcea12f59b4d0a0ee7517485809962a33b0879d9114a5fed31037f94565a5ce20809632fa28fb16294cbe762bd1112997c0dfe710ff3dd2f889964bd5e4ed2f25697bfe06752324ee0655cfe40dfe23294cec88a52ff29b3197a15070d))))
(br 75
(br 116
(k 7 10 0x10747d2b095a8ccb8fd5c8b831a4709212fb28acb8fb4c48dfe8391d0c648ccb958914fc263f4b12b36a6e3fd1d2d88ecac8ec1d5e186710e26b07f2458658d427b26c79a2e5a461a3b719196e3f3f26209ba39970907d65cc63e23e7b16995a2e4de3e732568fc35ff03)
(br 76
(k 6 9 0x3ec7e8a27f2b46c8695a16c6b3ec7e761adfe571723e86d508915155e3bd1f0b68d9cc7fc360640c81a2a40ea26d31d971d06391f9f96cfa32cdac3)
(br 92
(k 7 13 0x2d8d67f0cba6a040c25b8f84f9855a7d15f7ba0e1da8cb1c4388da7c18a8cc73dd140e73b1d8613d89f359fc474ada187f48e5a3e96e3e28b1f1de7f94123e7f9ed3b3fd0e060f71f3bc40e3e5b0d63e89f5063ec7659c4208c7308b225ac71ee7f6191b2b50329e8fcb56285)
(br 132
(br 44
(k 5 9 0x11f1470322281a0c30eae8fa2281cdc39a060ab95c451f40d1a285038ebbc6191f31e3acb)
(k 7 13 0x14447c40d1b31c81d5cae7d14635d0ce32913d07b8f91d3e86b28e8729389341b4fb9b9179591746e7a8f8ff47c56a5456cdc3d8d6efa1ac42b51a32c77a3e65ab4f640d3f3e87b1f456a9a9e9b43e88d1ed5a2b52a6596eae47c95c44cb63984474c49233d3895a1b491a6871254ad2d94329b4555d5e50d4d818ad1c4779875731d9639))
(k 7 13 0x48c7c3d87b30ab44fcf10c4a1a444fe865b8f84d88fa1a7b26dfe9dd0e06474c3579967105b2bc2368acb308af48c64aba363dcef4765a0f7a1d153710aef8f87fa3a7146e0615b1f1038f9ee5b31d961ee8f9df3b3fc779fe7b20653e5ab130e2240c8eb2c658ef4fe764fd868527661c463259)))))
(br 87
(br 116
(k 7 10 0x1f469a3c37a467f0b0659b4a79965b4090723a94c2c9f4b23a9d85b4ec41cadfe196a111ed38f8a5c7c8c86f34c833fcfe16732164351d23b3b23b0b8fbc48e93e1bcd3958c327e760da2d9f59627c9dc760e0fb1f30c9f7d8abcdd2f0fe48a7c9ba5e426af2b2ae5194348cfe17150fb32e3e434a2b2e5e47cd78590d10d419b56303)
(br 76
(k 7 11 0x4652947c516565163e7887b93f8fcee2a4dc6f47e065702bcecde254716983de7715276f135945658f140d572f039c65299fa064bd072074320e7d8a9af0b30c3983fd24a4d0c7d8a8d31438fa5e4bd966f25eab8191f1372563e77d0de31d)
(br 132
(k 6 10 0x41c2eaeef06156c448591f3be7a1243f9334787f1bc8f48974698de718e8fb30d0b56d0c3bc7dccc7f9f7378e8a1a926193eff9189112a39996a11964789f40d434ab4e3f4d)
(k 7 12 0x25483106911a643906ad1a621a91419c452cf110e479070397a222175721a34e3e4ee172f21b119693732c4452f42e9642a068310ba5a06ab3e8ad10a7d0fe951a64750b55a3e8649157444fe4790248851c2cd320d0a21b3b474e21069112224506711c93b2770720eef25efb20e85cfc20e961f691a575d1874ba2bdc0de559971da1c0c9319))))
(br 81
(br 66
(k 7 14 0x93191de4a51a9796456d3750c7d2b68192d4f55d1ac579796652216469cca8c3486a7a9f8c93f47c419fc358af2f4ccec27e86cbc9fa1a8d0e29f8cb5c1acfa2e93f47c9ed3e163ec4f49ecc5299dbdc4b6025267a5752d94d3e5e06f26cb562b91591df431f6ba45458c0e9a47cef09a9f1fc41c0e7b09)
(br 129
(k 7 13 0x2c9ae831067323e5589113274a54de26c95109189c51a33c4353d4c4b32f4195c97886d5ce98f8a69d297a1c9510b43a7642d3b4da04de25e875592f25f3125efb27e4c53b97c3467b5c9fba50610691535111379da32a4a127127e8fba51a4d08d84841a649d9c4de7f109524e9438493a47d9ae869c4849d26d41838ca5093a51ab1)
(br 136
(k 6 9 0x46d2f41cef12f949da4a4e9425634b2961029b1f45893e83236761de8d849cc10747e769f7486d4ca1315)
(k 7 10 0x46e9e67a7e3c4a5a2b6197ca458a7e23b0746ebe8594b1ef153c65eb90813a4de2e474a044ab4e2a1029b1228ca1274a34e61c48ec24e92e5e220474a345c9093a51a7325e2447d9d8f7150912356663bc4b71f23655874c343d47e963bc86cfce939874a04849d2424e935d06710ba8ea64918a847cb9424e9269c4424e24ed325d2127490d23b1f4c9b5e277))))
(br 99
(br 66
(k 7 11 0x2366f96ca4ada921666f590571423e9fd324fc4566e34e7a4bd5b86cb44c9f65223497b4d1b4fd158ccec1347691a6114497a2e4bcfa498c88d4bc9ec64b3312468fa5a56498b2c8b8fb3b25f2d379a6b9)
(br 57
(k 6 10 0x4a52341d1b49107534b72d172a6c7c4248cbce6e232f3a4810f2b8ea16f32134d77a8421dde42d1e2168706195a168f379a60e31946b2c34c8d94846cce324c8ad12b77a361311)
(k 7 12 0x11911a69c244448591b3b476321f4469a72d949334b11132d1e32d3b4c8a79968f21da61328ca6d431523e2851f84932f112d115184f73b0e278a34ee50a4422250d3e3683911285ee0b688a345ca1216e9e16e7688b4ca1308b92771123e8885ccb69e29e2e96d119db4ca18a847e1261c2c6991f424b9264b650cede27f)))
(br 105
(br 66
(k 7 12 0x7b0879d9ff2f2129d9fe9f13e358f625ed722eff41d5c3fc8da0696cbc8ba5e7fccc9e4ec859624352397da67e11f1f1039892d6ba772f1179fa1281bfeae5b09dcbcff9493b25e9f92fabb5e3227b17206ff849326d0b217d664bd0b4788ba5e5b1cd4e3fd174bd2941a447f89f13ed7151869334fcee320d74945ca4bfe124c8a7cbca7c2d727f)
(br 72
(k 6 8 0x1cc47929969494b4e60ada487f424e94ac7de25b22e8f90d3a9da21a96cbc4a8e253d0e521fe871cc849d27f0e9979fe832690d0e99fc5c8bbfc74873a491d23ca19ed2b1f0e986cbcb703)
(k 7 12 0x12442e0e53e5eb9078c2d2a3a499133490fab91728ca121ff411ed1d4ee2a2350942ca78bb3b78a54b71f074a7e2a4ed0745c9dbfce630c444b5318b884cedfe12974c365e3a499133490fab90f61ae7f96c8c9d2849727b2ea563f03)))
(br 129
(k 7 13 0x8ba3e3746c3dd0c4c61294d5ce90ff47e522b612749fc3d8de0b3269ec6f09a7f559061d23f9c49d9fe6b8e955a546b9fea714e38a3c45eae3fa0cb65d1d22aca720e528f86f16c836b8a1ca494ba5ff0d11a3d88c9ecb64a51941bdc9b93746847c2cde11f172171f3fcb610623f1d2da644682dcf63a85c269a4748ba3e2366f098d86f2348fc2dd273)
(k 7 10 0x1667b1373da848310a3cd1f95878c5e765b08d20d0afb0e950aac268b32ea1a10a71378b31dd1a212868ba85419095084a51a7722f3b4b4a1232176931f39c6c11a41ca461c650a5082563e4ee5b29186455428fc64b6f7))))))))
(br 92
(br 66
(br 88
(k 7 10 0x1ec69a4c3d91b47d66a323e84a0653d1f8da5c838f61a65f2cd2635ca79af0710e37acc8bcc5462372948431d211e8b3add3d314bcb431cf616d2647cad92b2112d9da9ec74bab41075b4bc950f230a5e4247c41a4c81a5e62fd)
(br 76
(k 5 8 0x63cf490c1c34e7ab30b325e424645992f218a92f12ec39491b233152cc46586979e9f42ce32fd)
(br 64
(k 6 10 0xa69fb234548cc1c499462bca705b3f5a6932fcbc6998e3f55e1ae1fd5756c262a4660f0b07f3f52613d4c4bed34894e4d9314f49ea9a5d3f5467b12347e7a47e5a4ec9b1367fbf4f697)
(k 7 11 0x1a63d966a70f29b0a3858d321697abc3ca6c51a5e35d5985c1c4fd3355e7a61894abca728e5f312f8650b63fc6d0305f48b4ca726c9895b9e93f27ed78093194a8cf64c47529a96c0431ca33c8de2368fa8da73d2162baa397ca5665d))))
(br 86
(br 75
(k 7 10 0x4ac65a0717039a0c6c3e922123412ca659ec731f0f21e68246c1e58ecb4f82549b1f3f4a4a6265b1c48dde8f96cf6512461f45990a3e1972120616e3e91a08cb4fa641852a31c5b1272138827657359360dcf73f40cf2b1)
(br 87
(k 6 11 0x40c7c2069a7e8f11865e29652cb72f42c39a64439069506141a7ca3230e6309310fe39d263e90c1c488654c855e164325e20d3e6110691408498814a96c0c2834fb1ca315)
(k 7 12 0x9b1fc409cc7b1ee46d072e87b3dc2062a7f8f96c8fa0e3d89797dee9310b4be2a1f6a1931409348ba2aab20c455de4565e455318f96cf7030958d895658731fcf749824ca31512a175267b81aa420c269ecf2174fe20665c55321c4204be3d9fd260ba9322e8190397cc417d268fc1c4984fde24d8f93147e067b48b4c254911e2a489b989e422a7f1ed2a4d96e3e204289027926c1e63e951153fa6596c7)))
(br 62
(br 75
(br 76
(k 6 10 0xb0cf63e5b32c8195751521658cc818f747d967f23e47c8da436d22e8aa3e8dcf68245d3f3fd1f618a0a5291107b2c863a930a0c7d2157996474626b)
(k 7 12 0x2831f1262b8c32d0c31d2368f91b2363d8b7079694430bb44549fc7d1b23e8dc1e822323dca1bbc57c7cff94da432e827908fcf43fd1f4fca6c309289190579d9fe8c8933fc51cee8369425027111b4f93d466ca4b51b4643dc7c0af458fa33652889f1659dc65dafd))
(br 76
(k 7 11 0x83abc3f55e2169dc652122e8da42aea3b4183966731470314128832e9e146767f63818b1c25f3b53e524ed3da0da497a768ec855e48442cab578652169796c5597d274f0de1dc8f9ee5b358511565f49ced4611d8f8cc2fa8d2315)
(br 81
(k 6 10 0x6f0ed839674b08f97522730f659c0c0de81146c221ce315041a7e2a6b039953072ccba2072f27c83c2ca27f2063d857ca3611c62a46c732ca145db4b09f96ec238c560e93)
(k 7 10 0x2d9faa9085b4cab8a919484b0d060eaf18e4bc979fb230e3151567d8a7cfe16484c7a5c1d5e9311f69906126d31fb03558d3206ab5991f1bcfd0d3499061bd570757a44398ee0f2f74995220e41a4c1460e41cf2cb638399bc3f6468a89dd8d3332d0b0c34b83a0d5e9f))))
(br 74
(br 126
(k 5 7 0x32d032a454c8ca48a98f9af0716240caf7d84f8f65127a812c63e97)
(k 7 13 0x40ca91ae5b48c1863b0711b47de21465d818a19171032f359af2d23e6998e579031d0d61be3e6bbb62a24c8eabc378b669c7c1742dbb5464b51d4855ed78391f05ba1a3e47d032d3b52f6111522a83abc8aa8e3a1471576a647da0e1226f34e3612307a581447a2eabc3ed1f57c1cc234c269da9113240a8c288913a9024cabe2a1418aa368fbb43d8d68f975522c47f2052f4d))
(k 7 10 0xc72bc2d8ab195261945f57a442bd223dd1b34d26a90931255e1ecb31e4d3206ab48835d22246625f0d349869c7c55c0d227b12254897a369181accbb3d1074c89b24c78a658e26c63a4c995787d98e69a4c639a71f23e7da2a3ecab83abc558ab3ee2a52c5d98855cbd670348c74399e257816e3647d2f81a4d520fb2ce36930b61353d8d98f1f20e8aabc559418a96698c0d22ed)))))
(br 132
(br 88
(br 54
(k 7 9 0x21cd72146788fba67e731ae255fed310e24ce6c710a48c6bcfd260e9a5a0d3620d4220c7ec8d2aaf0958f9fe47c41b3c7791f67a1c9fa3e77a6c534e99f99e73519113a4698d38fd355f0312b14b95bfd3f45eca14955656ff2871722e8da073739847d427323e50a6caf15e2b471399370313657a568e97)
(br 70
(k 7 12 0x8534cc726e4cd03778672163e34c77aecc71de7f91f51c0e622eca331e7e7b11f5198eb308540d4663b3c9da3e12a5b8188f1c4956191747c2dc0d36970ff35da64b91f0957ebfcd75d8bb27e8fb0d8f2304bbfc81cfe564fd1713388bfd03988e911b51b5ccf11112f432dbfe920975198f498f83daec9727e67a3ea323e50b1c9891fa6c0e6e73)
(k 7 11 0x1769b1d29714d5d81cdd2a16395e28ae94bc7428473638a15d92333d5e5493726f474bbf447caf0cf519ce0622e15c838da8dae7ea143f50a548e92bc6998e2155efd9188512131e9a74c748da568f93747e46fd4ba5455d0a214933984191e509cd8e2047921448d2a7b5d885246438e67113618e4d399e52ead)))
(br 86
(br 70
(k 7 13 0x18e22ed309b8fb1c39c0e6247c7fa2e5263f3111f2e9174dcef0fe63c7ce74d11f6997663c8cf61fe7790a3fcef88de448e8a1de9f9ce9b1f4b817cd795a635718f4912e63c7c98c0d9e611f631e4655d3b0cf98c0e2e12afd5363f5111b4984bbfcef888ef24c5992f432a63e1525b2445d12e3f922549ce0729)
(k 7 12 0x31caf48c1de91819a63bd5e32d8f1510348b3c3c8c7246af36837a543790691196798ab0c1e4be9f12a488713bc8f12254a54b634d260b6a91264a9fc9e93747e9a91818d331d967b07f6b8e61e25b0ef2d9a68540d2246c63c7c6392957cfc63c8c6391f4a52b57b3c6998e207373bc63cfc2d8ef41d5d5f15858730be3db5c4451f39b1c9da161af232fabd3e81))
(br 74
(br 145
(k 7 12 0x214e94442d8d3488afa2a223cd8f5d085abca234cbb31c18f374cdf6af2ed3415e63cdc5798e5d92f1fa68bb29647e7e9726e8fb1dd231c9ba86af2e8bb2bc8fa44a6b1d031d08726caf9b8bb4adfe061de68a755440b73f4b95e3efd0a9699113f5763a49fbf48fc452e126c31d23f4e98fa6d8e8d)
(br 138
(k 7 10 0x26f5d2864dec274c7465cf44ee3e2174f32c9f9b8ab99d348e857c2c95a665e5519da3f1da793b53450c938f8e99dc744b9f53e8109f23ecb4283da1661d34da13794d744fcf4fa511379490b1861a71f40cf75f2868dcee7a14f9ea931b13357855a054648d0ce98e874c5c244a337c7c5198e419573710655cce9a5d)
(br 75
(k 7 9 0x12b45c9493b7e84fa044f9467b1f11d1ec9f408c3289170c32891d4094f27ca946c7e7652ca58af26cc365c7c61c6e6f4d1438b8579c4e995871534e98f84da3440a3e57a7655c769e45d1b1869dc7d3f3f)
(k 7 9 0x4ec3edfe77ccc50a3a57c9f8dcdc3a848c0cde245a62eca946c7c5785188357c2cc3288c7468c728c8e8fd3a616af2e853576754a4428a33891fa692b47dd3652524a4a22ecea9f10a206a3388850de41957034892916cab54974f73f))))
(br 84
(k 7 10 0xb333c8d9319185093f4bc7c67c6e7a7503f94e38a4e7a2063c9a73d429740af9ec2c7b488834f8912362bd1f9fbf52e1e4ab19620651bbd567b19655b3cba7d23e918ef948617e8ef1df1f1de8f9869a1374cd318ba46e90ff99966146ef05f99c5e6291c46da16d2f906e92463fcef98c448890612f1f77bf4fa8d)
(br 70
(k 6 9 0x8fa8cc70c73e9d4678399ed762227326d2333d8e611761fc77bf48f93377a7ea307fd36b2913d88fa8c39b1d6618ee92159e4d)
(br 58
(k 7 11 0x14d26627cfe8512e1cd8e56522e910b7491f48c7b1e70ba69b42ed4e77a6e2069a28a1eca29cc9b9fa5cbb28a21c8b9ccfec774c745d98e23b374b9f457873638a6a463e9ae7b5d91d27e7b2468da7d2efd)
(k 7 11 0x9733c7b0af1e67321cfe2be661cd46511651fcd728bf425cae4f5ae23c8342d5e097a1a6c3d8b0cf44b98e3fd363a859cc5453d8e93f40e16af409b4889d2ae9fa3084cd3e2bcc55d8a857c2c4ba7c79a0c40e3e67b2e7a33c6d0e68ab1c222ef8a91540d0b67a8c454f6bb11d36a5d027d)))))))
(br 107
(br 87
(k 7 11 0x9119e91924455239693f33e3a712071112a24cdab10e2408fb40d2f42d22ad1113f66e1d46d215071920e678da20d621f49125e9ba055a0abcac41cde2b0b0914762a1bd9f1f22a5063e4fe3a27c489745dac65b074aba44eda62c4525a71d818f19193b5154b176a5c84a5921474bb6992155cfe0e99)
(br 93
(br 76
(k 5 7 0x8f1fc732143ea3b030479b5421b52142c8c20d4248490cfd0b07)
(k 7 10 0x81ba4a4a06791d245d033ca9c30cf29b05b9482d9ecf28d0ff4fd3626c832228d2628551ac44464621495a07111214b60f7b1494855a88c8cf207b0f3378ac0c8e8b196c1c8e8f22827b69c7c248b13691f2c4b72374a549fa462560e3fd070da750dab1a4841c1c839cd238c91f23a8fcfc8fc544752d4a83e87d8ecfd070727eabc8dd2a1))
(br 105
(br 76
(k 6 8 0x9311d49c7c46ce70321490a8a9e8f13686d42c8c237354fce647de21fb354fd0b071013ba06236a74050ab3)
(k 7 12 0x456368fa8c78a069127e1c485b288fc1d15a791f4553e919e44fe2e8aa464b60e4547f24478a2aa38fba411b3112647de22ce069194830a3440c5b98a048b88b97d268f8b342c7b81a45d24c4445034793d4f94429e628d04791f46cc606e9053cc50b5907b27c85a468f2892b46c4fc7d2346d24f2ad08d9493d11f81d144194f311462153e1b527493c9d2b1))
(br 81
(br 129
(k 6 8 0xa13d92946cdc475321fd424748ed444c89174ca51a1d28d58cfc5989526eb13d84c8b346d243d8b6958e93798c7c8c838ca52a2528d20d62cf)
(k 7 12 0x475212ac3a62b3b27e13d4223b2fa49493a65a475159dd2c8a84cd6d0a456762851574c5c22b2bafa6e0e926963371622c50a284711351b490ee26481176821763a4693e95a5c7c9084fc1e9627ca18abec8a846d3c4462a9f3c8a4a528d21562525195081fd42733c459a15331b))
(k 6 11 0x1fc734c9dc525295696c2cc1073da49cc7f4ca143f69211a738ca84a0ab24fccf2caa0c7c56c56928c85d2361bcf68591b46ab6521668d26e59c2c27e8f96c6f2528d56875509edd22cd3303)))))
(br 97
(br 75
(br 76
(k 6 11 0x236f73fc476320da3a97c234b671a2c7c47d5e8f09dc350a830ff2b8833f82fa37170bf3f27eff49891bfd5e48c5dc5c2ee6e95bfe2216c46d4b4fcb7378f9f47b88fbde2ecb)
(k 7 9 0x5793f8f9c48fc442463f19076c850a11b37889967912d8b88e9d42be8a512463ee911f28b1194898a148b9ff1128b1f0e242a23493c89fc5c12396d147ec752b1f74ac48f9967691f20dfa444ff47d1a3ece90749fb2da29231f4a91b27e7f92d8f96caf22e8fb2cfaa9))
(br 84
(br 89
(k 5 6 0x47c498fe1fe3f1b0fd2447f4293107f46a4526f7)
(k 7 11 0x83041bdd0a9310a659fe8f8659fc8fbf5ee8d09f1fa93328f22ec4aac47e9d50616c7ebdd1a133a4db48d9553a6667ed649687ba0dfa20c8d99cc41fe830fd469dd7620d5f4528c8c2155a10aad988654889f0bb2d842a0cfe993ec5498996234ff47cb64bca2c7e3620c7fa3e5b48c4fc99bbcff1df1f2d91f3bdfa8d5d84a9272312a49bec3bdfa48a0dee7b))
(br 72
(k 6 8 0xde3c85d74a543a4ba4cab4456922b65274897a1477a4caf4c9b411b291e28a91f269e463ba55a7b08526f1f8d8468f31f63893214a4c7deeb3)
(br 87
(k 5 10 0x52c851c5262153e51106e92c407d88946468a8514563211d2ec55d2950c78a842c8de299)
(br 93
(k 7 11 0x8505d3ca6c2c8f28d1d2464e99188fab4853a41d251b68fa8ec544f8ea4451b233ca5411a3fd1f3bca1d24f26d4d84fe3a8f88316e46e94aac4438fe234791f46d0a5bfcef3ec562205fac9497fc8c222ff3ec550a99)
(k 7 11 0x11521442c6430ba426e467908d9482363e617488d13f48e8a98c7c26ea4d16461cc26d2e63113c859262565494c4a27942ab4428a5ba52a23ee916636a3a3be627949ac4a590a475e2126f11fa16dd2889cc436da0ea5fac8573ea164624cf123e730be855986d5b4498839d9f447cb649c762a99))))))
(br 127
(br 84
(br 72
(k 7 10 0x49a5c50bdcaf14d989430ba3ad3683032662cc79a5e5b9f92f81ca44989327e85698509edee16cab57c8c9888d286667b846cc6064c50b1716633cb325e562cdf616669cbc2ed0469a068d2d83a91b033dc9712ad33dc7c4f5325685360657aacba4a5db15)
(br 62
(k 7 11 0x994fc47cae21ceb031767b94125e8fd460610a79ca420e63174567e7f156418bb1070334cf633c5d957153f91748c436524451798a3f030ea2e92f4cc54b7570e95095e12e5952c59a531145d1f81d1421e8217d3e33cb3468a1234f61d4358b62f966991667487b2ce228d3b85d9e44ab4c3fa068d19e5991f214f65b2e8a113217dd30319eaf12a4c9072cd1b1155ccc5153b0eb57988ef8f8a2cc622fd)
(br 87
(k 6 10 0x25c83a29c491891d163e58a5407fa49462a02e9ae667ed260e67850cdcef20e6285222ac8832aa6275)
(br 67
(k 7 10 0x1145d2547510a1d68a214759890d2acbc5091f4a841a8a99c34fd3a8a1429ec14f3142885769317eac445d1f43417e624c63e7f81883c5ca4c8d111295264641e235920e569234351fa69072ce234502fc46da223295683fa14558ab110aa8329e1b319992347dfa8d)
(k 6 9 0x24c81a0c769114c5faa109912e7b8192620d42ad11f768a4bb55920731998fe10358cc5fa851765143dccc47e9a88c0cb64a49ac5d1f1ee2151f8185dcde67313f92314598c7dfa8d)))))
(br 76
(br 75
(k 7 12 0x48442bf43cab416d0339a343589fa9681a34b605f36ac44ad0d47e068d4395f451fa3693e23e90bf562206b346954446569490d44456de73b909373be3e3bc2425b9d9571105b94a3f03469212ec9194b8f87f9d9ad3e7d13b90a564ad5e8185b0b7038f85b2151a4fa4436895d2c58cfd26579155149bd2e3e1771f29a7ecae071d)
(br 93
(k 7 10 0x4a52145c7d15e81a931d12a20c9b1fa979f50a2926d50894a42950fb0157c8c16d36cbcaa2969ba7c9a93d4289f8fcbcfa0ba6723ea49b52f8ec548890a15a3691b111068528aaca3aa13988ac4477906a113e853e8ad4bc39ac49f25e1ac634f9f49b88f9fc755f07)
(k 7 11 0x11541a144be2a0da3ec54b622a8342bdc5062e5263a0b655ca51f1571d59883292ab8ac0c0b399c050a25e8fa231540c80a14fa2934b23e486033b39859cec8540d22d324240c90a52a8a92738e8b110a399b6462967322290a160e1f455a452f1f69f0d64d895525f655c762aaf)))
(br 116
(k 7 10 0xa1020e627b8b91f4a61b031422863a4de3e1232304d92275a4c767e0da3e8b186cad170b62556b3d9371f81a5c678da20d5a4cc4bc7c4fd4b2ec752a11d39a1a6d58abc578f23e9364b84d9d5624ad3347d23040cfd5f1d4a886caca28fb1f2969987d2926d9fc744cd51514e63ec8d42bb)
(br 60
(k 7 11 0x4bc443b45dd6ca798a143dc0c48a04a0a4288921768a2c46028d23e80a2223e47d2b88a42972a84f936bb0be10b21419de9798ac4508fd2869b9f8ad2469f99c8aa4288c057627c932b4956987e95a7314249a5c126fd50e3b0327a8e8ba56c5523491038ea2242890a1425e4291bf5114a88124285083a36420f6bb99c455b59)
(k 7 11 0x17647d114b92f0bb1d578bb19eaf24825e512350abb07d242571ec2f893216428d2ca5ca093f4565e4f92eaf56881a2242aec27e933699eaf28a49a220da4dd0e06975886995f4b2147b95f150478b7438ac0ca1a3e9709baae062b8d325cf620c43606ab206d3978a5a4c25a968521b0346ab52329)))))
(br 87
(br 142
(br 76
(k 7 11 0x1fd19859cc77aec4a9de47d43a4c0c909e2979fa1ccbb36c8c13ea331d2a5253732cef0ce47c28e3f4321a54ba3a4fa3ec40e82a8903a4c7d2f282a492b48c85d0d56ef36c543e92240cda7e87d1b59648d1f27e9dc0dde9713ba883a8fa36aec979081d6169d9cc1ae7697276bb9f89094985cdd2f0c724692a8cee2b07)
(k 6 10 0x1f71523ecf055b3d072e87520e4ba05fb1921623e611f685a462a27f0b678ac9860e45450e2b0740ba474a844fcda6784fd074bd06a113f4b94b42d9e4b53f1774583a55d2b1))
(br 152
(k 6 9 0x3e8da76c444f8cb97a14368ea9793efd26e27d962049ba44724bd3725e9122a9ba05d2ad2c44bcfd428779f4979a6852e87d13efd3a8fd1d562a9)
(br 162
(k 7 12 0x91c441cab4889fa092fd1d54248c643091f569070cf94aca1853f1f4aba4297071df1f3e8439c48fa4695288cf23307222869fb2310e3f52b1f3aaa48187da766593732e824fc7d2e1e31f18e95bdc1c47d9773732cfa9f2923a9499e8f12eea32f91899a6e9d9f46d2771f09f9b4adb5c84a591f9d87591a7c3a8ed1d5522b5e20d62d8c62f9f46d1d5772f83a642a48fba65a7e8a93a8838878fba4dab1)
(br 131
(k 7 9 0xa09413e9231f1763592258c8c2a922504fb1524610b332a923ac91123f413e8a8a93150868fd0522a925a2563e5450b1513e9229f8aba45492a3f6b252c284834fccc1c53e5b6173f3e9334fc4c90a2ebb4fd4352319)
(br 145
(k 5 8 0xfa992a4ab2af1909155e86a6a5454835922534c83585710d0a994a9113f6329f0a65b52ab1)
(k 7 14 0x1032528c9d30b09574c7c266423f63281929485ee0ed909529f9f44aa32918fa5c859ee26442aa4e99784aba49792f3692f76a64a92a9290b4c2e5e8f89f56942e909f8f9514854127dee4dccb05bb4a422f8da6f34cab97a644f92ea93e854a871f1494ca52f70de2d9565483ecde5247e332f041c2e5e4bc9f8fba52315))))))
(br 142
(br 72
(br 76
(k 7 9 0xd31e69da96971a67f1072cd1a3689fc7de24bcc747c8d98f490be779f62a7707d4b91b22e972f89fa5c4bd263e25c4bb1dde9323222a59ca417d67499792926c368499b67a24ccb498f8ab2865b0aba1c549da5ddf03)
(k 7 9 0x4fcbb290ea7709794a331f0ef33e868f929188ef47c8fcfccf19f192ec0c838ba27d232533b1a6753b8a30b6978fba48d8ef8188a8e71b40c8191b40d3f49bf692146818eafd8c89b87b26e7e97133acb1c518a4d2c6119e1cd664d63a35d2a1))
(br 77
(k 7 11 0x13f8f9d281a341d33f4563e3be069911a47ccf2324cbbcdaa10248f3039f8e93bd1f8a99e950794a88fa54be1154cc7c4cbbca69d21d31f1dea14ccfcdabb12165a322c4b22c4a1206fd3c91f74a5ca4a3245c65c7dd246d1907547dfa7904b984798fba52a3a48facc284cb5d8cb23ee9789b44dcefad88f99d2a3e91747ca136c5532c7)
(k 7 9 0x639764bba4164e94694d0f2fd3a52e5251925a1d56667a2ae963a844b503b08499481cc9763830a55772d1773374ac4819030fe7d8a8e932c81cbd0769859bc4658fa24ccb36c558e2469540c282a89f51736b2d76256ef28a8a976a5c7c90877c851a454dacb0cb8f93b77c0d2e99)))
(k 7 11 0x3d93e7523447dfa40d1f7691b490ea4693723ef323ecb3bd0a0eb0d234ed8882693e1ed971f0da25cea46bbdfb190f740c31d0365c7e5247c7b98e819ec9f0f791911176cb8b94918ecb8fa068d3c816d8f1747d0374ab48b91fa594b368ef47c8f9de6d81881ca41ef1722eef88a923be067922e8fa06e94b89fa3e791fa751de8d27e5263e22ef7779b576b1)))))))))
(br 97
(br 75
(br 126
(br 143
(k 7 11 0x1a43a8a19c4531768f32cd2af048c65515245dc4d5e1234959a6474a12296ab91c3da6e2607ba2a87230a2c8e5ae94aac43b4ee1dcea1ec9b2227d8989ec2476a7f492227d388ff1458cc8d114a88d212989d596a91199199632c7b264fa3fc9924298ac50ab9)
(k 7 11 0x2cc42ae43ed319d92644ce996ac44b6262c5498db3c1734f8db5c50d3b4fabe4f69e4ed3d15f191733191bdc1725899c7b067216969f9882e66357262af919210a92c6234b0d73d8a92cc85a495f3f95bfc2a5963b51396a462bccb0955789565c241a4b9379fe5967e59d242c5321f55284c46561e434a143e8ea3d8919d596a919648cb142ae6630f))
(br 101
(k 7 11 0x44c7484693d38ba54a11ae954c6c1b5458d86d16c71ab81f52dab96d520faa957c7c5c89e8cf2dba54a33d531717252836a94a9a78a93f8a52a62e264b92a4368b92646da2a963ef70578d246d0e2229c46aad321f57248c287153ea469903fa64fa46c45522e45910a6908534a3416cfa0c27d88aa4548a929826cf50d3484f8cca5a56a199e9193e8a4a9c54b0f)
(br 116
(br 143
(k 7 10 0x2648c84fcb67d1b532af25a46d1a4f46bcb4da4b484a344b51a425366dab89348c8d9dd350da4b52a9ba289354446cd58eb102d923190952dd0c9ba58234fa5b0b63dd0c7f0d21b4e242a6e7e1b4436be5b23246a444fa1ad78da948682347dabd2cafc6cb63f88d26522a9)
(k 7 13 0x236a72cc4b4deb113558cfc15e48d3596cfe2614a2dd248891154846953494b5115883690a5e49acf4e3494454b378db3c4d65a889352967e48d3505894a9b236469ad252d19e50e9f118db5c5281c67b1b4984d51aa926a4998eb19682c6829ac6e23172568b9579188bac49b2ec1366d236462349b8ed2454abe7eff))
(br 136
(k 7 12 0xf6d70d211f4946d0d1921a0f745424da9a83fcce47d0f19e8fc6cf66d4d87f91e89263291214487fdb5313cd244d5437fc251ab10968fa86a6d0a18f1f3fc76c3cf645c8bcb51b0e30f4783ecd5192c91711b4384a9414a7136890a52710ab3fcd5193e91b16246d661fca1bfd4ef7286b6c3d1a9922e8f82dd2dfe1edee3b44ca344c9f61ea9)
(br 121
(k 7 11 0x13f33cf724289bfc389324f89aa643ea1a719f90d7bcec528c73dc891eea9a693f14af714b0f38cb44f88d23689cd67e236a5678a57b894a624c6924c65aa58788790fabca52b05cdb66ea4c85fe8514a5c8b92a69a2e457d2946487d25daa928626ea28c8a1cfe92a53887fac4b92a2a1a32a4972a5428a53fd331f)
(k 7 13 0x4b6469a9dab109134a9413f234681fc9f34b5c3f93ef79d83fbdd261525ca267d24c86a963e990b1a19362e45265a10d909a4b94268646ac4de2e446ac52676896ae49921e286a7cb5ee44e3f291434d5af494249b9ae27e3e7bc654a85))))))
(br 87
(br 101
(k 6 10 0x29c5292a0ee891f4f154cdc5287ea1d2b1f24626f1548d2a4542ea25235482227d9bc55234c9372ad4aef0990faa91533133ca59b8449bd4f0f089548464df154a9324644487d435528ca0d4af7)
(br 116
(k 7 9 0x9ac5425e9537cfc4566efb106a59375592f12f48a7f371192e83baac8352d5e16cf1122a4992266a4994b21c296952968a52d233737c7c4c87d048d2cdf4338873214bb3f91102eaae7f1347d5219f1347dfaff)
(br 126
(k 6 9 0x1463221cc784c8c34b3c3b43699e732ecd2ad1234a8a714e8342ac40bf23a89569910a051ab9317ba0e465999ea9)
(k 7 12 0x23a86a944990b5290b546467d10d7b91d435e2650339f66e2a4eeab10aa5976216163c43c4b73b2ecfb126348a731d4b0b94885bc53208b7b9944c4a283548932449926e53845c8d15246b37b9944592a48887c254e14a717b9be86ad07d528529a55a296322947d0faad0a595a468f7787d1ef0d0a2ad5487d2c487838a95ef43464294d24246921271a1ab4de3bc295157f86d2967d77a655711))))
(br 99
(br 82
(k 7 10 0x2644b516f3094cb50a25a8f13b8ca16362444feb28510b3b1221fca4c2cef34cb5e61a4429ef19126214ad4591eef889bc3c485948ad11f44d499489bd64938ca16361c415a9f34cec1c4ad34cb49da324a56fa492996a15e62148f4d44291eef0da5910a52c428f652d1f3330c641b47377c26228d)
(br 86
(br 66
(k 7 12 0x8a9ee9b27c47ac43d9668d0d23a51b46d643f4ef02bc6ce941a6cd220c77a3d624bc26962e946c8c24698a35d22464ce628d2c4f227ca4bf498a46678b394a2a9b11eef34c447783dae56227c4f9c4ef1fcd227e91984912b24be627916669469bc2447d0fb3b4c6524c443d23bd9a69211a791f685a1e26ecf8d9a6b2ed)
(br 136
(k 7 11 0x77a54748e248d154c92f3bc7f1de679cc611b4d2831de2966112f43cc27b988611ccbb919668d246678b333c91bf45254591bbce611efd2349b28a98ab24d95977c8c40536b311f7e9de405594db3e9648d7679)
(k 7 11 0x2b21de512c646951d23c4f28d2465989b6792223c9b368fd26a33eb2f33989f23c9b123418de918a877a3c8d0f29b5d9230f339dbc36836a6e4659d2c4c91a4daec244fe46d37159d9a4255d22cccf17639cd498bb485a62749317ec8cf22cccf0e65dcd42d91622c7b30976424a4ba4e72316fa4bb51b1f)))
(br 88
(k 7 10 0x1fa748b31ee228d088a1a98a35d25ca143f45cbb5113d87ec44e967884bf45152d7eba646951452cd1a3bc46ace2222c8f1fa889cc47dfabb11a77a164699037bf4ef36898bf44c5faef4281eddf1104ac7e12fd0fd9891f84ba51a93)
(k 6 10 0x11e7e9d32306523646991fa464794788d9bc30a35d20474b66d49cfd154ca9c4291b2373f4be764bcfd8f88d8892f47d26b30bb05d4d966858d89f2cde624298a7c9509b264f626c9959a15fab9))))
(br 93
(br 107
(k 6 9 0x2ac9b889d27ea540db11468e94dac43fa3e7e88d28a90a2523888891363fcfd2342a64254993f9fa04788fa19a4f226e69379b53621247c8fcfcb67e9ed1aad)
(br 123
(k 6 8 0x152fd07b0f6fd3ce3e28a991faa997a1cb69724feb22b4994468a7f8ad98a9c2425d12a46c45124850a214485233e9e48d4c84a9724cc8dfa9f)
(k 7 11 0x8544a469911b11222a710a8b8f33a4fd08acdd324a91b1111a4a889549fa854f8f33f4e910d549314684cab48d9a9fb1153bfc538abc851f0ce53a268fcfc42a3f155685b15a23e894fcdc5353f8f889bb489976ae771314850aa7798549dc54932a70ff54cc5fa4dc34a8aacd5c478993e88bc85454269a890fa4688d23c8958cc4849521f4694255a0d2ad26e7d4cc5622ef)))
(br 69
(br 123
(br 101
(k 4 7 0x7f8a87f98ab40fb1556446cc4fea9266a5)
(br 86
(k 7 11 0x48d1f0f254c444c61e8fbcca28a998cbc469321faa1d648fa87452888d1fa17c834dd5251988a905154cc62a52a7c46c937892f14a4cd0c37c6e2a7f1359b94b8f88aa630f2925cc7e862924c94b94a365e2228f93446a1636d7)
(k 7 11 0x434652e48f852b5d0b1b0ef5888d26a8ca0c87bbc25489379ec9952898a147d10a83059a1e1e3fa35531116210a88cc55243c7f59869214789fd4af30999191f4c56210687cc48c88311a8798c8d522643f94946aa566fd)))
(br 107
(k 6 10 0xb642ab45699e2965b21566fd115568809498ad0d4b1123e5c91514959a2b1f1e253e2a5b2b246a155a2248f2b452d5d8fba447932831d256a34f125e36aae87a154b1b)
(br 135
(k 7 12 0x8f26255a7c54b3c7985295b150ad1f4aea988845622a96591132c568ad88997150454f254c4485568b92b4a565cc53e07d54c4454a14cb67cdc184349cc989578faa42a52f98a15fa10b3108554b3de6157918798aab421552cf056c54a2c8ed679bbe2287)
(k 7 13 0x8f1e65b54388cdc770ee2aeb126291aa5fa2a420ceea57983f92343c7c3390e855687927c98ab21de46a923e8aa46ad26ea565bbc8f82daa50e0799d277469965b1fe88a46b1106a50eeabab87b11f44552f30429dd4a16c850ba919dd52e90fa1dcba4694acb9b82d9dca50b691ac432c850773791ae952846ba5624442dba4255d23eb2c850e92151a7754cde36cf))))
(br 84
(br 123
(br 63
(k 6 11 0x419ac1a4f24dc8fa2287a1493469ec7e8ad1f622224a53f4f341a6c0fb11215121262833752cede2106a521e4b5119baceb31b15a10b598d898c7d1b7ebec2b47d8a849a0c8792688a3662cb)
(k 7 11 0x111266cb13191bf4799fa43cfd2625d3fd0a498469543f50f4287b46cc6224c4fd08d98c3d96a7123292246b2858d87d2362211b11295e64bc1ae6687c8c3c85141c555a20d3b1069b3ec8c8ef2e48398c8dfa9f1f624d5a43c9ac7de61f4ad0fa8307b87a36224bc98c4498c3c236631f09b2348398c8dfa87))
(br 135
(k 7 11 0x1964553188cdd171113f91132d561fc65c5d36cf26e2b4ce26c7114338c5c0fe794d8339f5573788885a365713646d126742888c54cf10a0bacf4689b9748d4499d969f0428ad2db3de612377cc44d949468b6cf7e89b2accf292a2a2a1f43da3662ef88a1c4c5fa2cd3188867d64565da889650d1e67e89ed64ed8da22b31e62c5fa2345d88cc50a12a16d1acf1120827f2225b46cc596a7)
(k 7 12 0x7488d27e23170fd0eee926f1126ecb898e94462ecf1d28a88342a3e14e5b11b3720c3e91aab88bfc5685b20dfa47de64dd96ef0e996a22224ce22427a8374a94fe2227f109749264f489ac94f8896d4e0ee9f45c9b8b6a71222aefd2aef14983a6ae930b6a74699c2da2e4b4a4a5a9e9da8532c2b5367915a748ee429968d9b9fd9f1b)))
(br 123
(k 7 9 0xf10ca4191a8516652a2a24de229c3291ab32b294a32a542c6c539661fc8d4654af30968998f9cc8559bf4498ff1bd3623eb33f50e265152954e2951521dde46c5994a851265292946d66f10b33fca5a18b38dc54fead)
(k 7 11 0xe952c5c295e68bb3c454cf5694aef12b8f8a714a8342bfc10646a954e07490a7746a941667f9ba2ead0b33a4b6a76786786f42a9c47d32b31365391e1a48547cde1bc8fbb4fead25a8f9494650aa56bc6c1cc4dc555a24652a2aad2d89f0b37ea1c2cdfad78f81bcd221ccf46ab4235aeb31aea510b9790b799317e93d16652d252d8da9d0b0f))))))))
(br 88
(br 92
(br 126
(k 7 11 0x63c8c97a2c7c31e4624e0e1274f1ee8fcec8fbfd2f21176638a714b4fb1c3fe7634e3e9740cf33112628723578d30ff338f6978f847ce6c71febb176af0aa30a5e429508fa5cb39e88315f2318e53885c1c50d5595c8d5e6f1075398e48d0720c34a5d5e930af29eaaff908871bc439e63788b7fa9c7983dc3c57d0e461a65799d437fa5c6998e17c7b92e419a6895789da5e7918422c8f1353a4e6285)
(br 86
(k 7 11 0x818ef42a9c24d0321685538857784fd0daea32ec4292d47c853188b116611214b60e7314e858588547ddec7085838a324dae23e8b20e22d4a1aea33da158ed31fe48cff6b88390ad7121839ae46d8e639a83d984919e61bd233fe86794d9231649193b90d0d1f77917098a5a858b8938fa8c96a3e91b1c77a3e7f87149c85a697)
(k 7 12 0xc712ed70d31a72f42a8c558714b90b3bc48dde9742bcc858c72ec97698e2124715194342c6bb4c6994e34d8e34c6314e53d2e6f6bc6c4852635e6a1aeaf0f235d4937b1e1642c18e87c8daf014c5a70742cb424e3642cd33bd4618f0b08b25ca35288798f494852ad315e43d214b9215dbbe0e1465d92e9b18f0b18e5d863946a54bbbde71d18e3cd2e18f0b3bc71518bb18ef32652aed)))
(br 99
(br 132
(k 7 11 0x12667c4488926294932569d9ce161265092ea577bcc5684a9848fa5c4bb5c6b92619f132de9fc8c50927179a9cd1a27c7b48d5d09f24e4647cf67323e9769ba495a46254933089f0f72324d2e11b1f5d95e09f50a2257cdc578f31ee773f06723e462555e4ae230f0ea23c5099d5a5151a1ed2b1f0da4aa4ce6fd)
(br 107
(br 116
(k 7 10 0x2924db6cb48dab49884bc8caa30824d2d91a5ca49819690f22e91cb66285186be44c49c7c214f717093a588525cf723a8a3452c7325d1a41c4bc8d2a41c27d4bc0c8c8fa2e91cc50a22e919ee7e48e1e28c9712e42a7e36d3)
(k 7 10 0x2524d11b4cbb4428919ed2e1329731ab452507145a4c44f22235f9485dcbd1b445328d0854c8a4a16364b54110a90a6427c93a592d4282b4f32d39d260f0b0978da0e4c5458884b9eca31da2565a8510aad20e8891141d1b4295a79a4a5210b2f41c4b91142c6d32d3))
(k 7 11 0x1113cc5148fa5d3220e62fd15a2466792f514685d99e48d2f2d12e3b907317e88525da6e909942c4bbbde67e86125a2563e4c61efd25e4b61ed374c7444e1625dde2143dab5a63bc8d34c46a1669c6c24c9da5ddef311a779a71194a94428ed8888f1c434d0b9690b76a160e34c779a711948698d3979fb231164ec8ec2ce642c1d32126699b42972f4ed270725a7eb3dd2af)))
(br 93
(br 107
(k 7 12 0x76a144bab49192997a124bd0355c184793d91f45426220f3112142868a8ea64da4bcab088bde5e8751a3416d37ab4e99185191e898b898d5c36ba5fe9b036c452e4a889212954289f9b49b0369ec87a391d0f72d91a55d226c559217fa5d5a2522be7a4a4d28e9b41b60657d140cf2f47c83bfcd257c8532d3)
(br 87
(k 7 12 0x2a4d3069c34ed428699de9936c448ea123fd4548488a3e8e8ff90a6419cea3fd0b094b8ef112671b40de97a253e7fa16624c48f2627f99c98aa4a28ff476429923e4a91e34cff42c2646fd04abf53e12efd1317e9b5fee91da475de3a4996983ac34ed548851568e9ff21282a911d90a644c6268eba5fb07)
(br 127
(br 67
(k 7 11 0x2b484a141368a848b31ed0723ebf1111e12e677984ccda6774a6c7688f0898896d1aa91662349890b0d8888583b4c0972ce2281a6446a147611f90a6442a068fba48f90b092888d22446a5444b4c213238fa6cce2548523552fd)
(k 7 10 0x2230111146aa444a0eef08d88a6c3391f7b88547e0efd0d25089b34d2a1a7334850a1a439a8490a0e9524683a62857ea7c4848579a2208ead9e683c855a243076991f1de4192a5b15774aa284cdc214de1b498a1513217e890a3488bcc0de8933bf433ba4348da3cab53697))
(k 6 9 0x7ea7c09596ba5fb1d839ee8711f23c8fbf488a46f306f23e4650e2e79ab5ee112fd213171124bbcdde9b))))
(br 103
(br 87
(k 6 10 0xa914b4490b429530710b40cda42d0aa304761e23b0f4bd0ce211f44d466d4d90d5491d06d2963b0f2568ec2616e911fb4a4221662222989d4855486712e6d216858488fa269723a9523e85a15d2fd)
(br 81
(br 82
(k 7 9 0x42c45d3677c44859de6ba15030a1d2d1174909216e942917819bc35c6bd2c45dd2732a63e11b6bba48bc250a21cd781a343895244d1f359113cce9424a99582cab4712a6360e31f0db1123e969a53697)
(k 7 10 0x54cac95c3c3f6634b262959fa3bc7b88c0c14281a368f1d29647c77cad2e429528188593751dfb1f1474ddfb112230339c2429c87a59293a51d22f09213114b88e84da2c7ca14693f2134b0f234a6245e129756a6c5690a46d112b53640c98a12811d284cd51ad7))
(br 75
(br 126
(k 6 9 0x3a4748f71323a89854cc41ecad89ba63e2b51388a6c10b3188877cc5378f8449533181bfc43887cc62210e23ce64dd2c4f53739c6e3f09)
(br 116
(k 7 11 0x7fc8c96c4c368b64dc7c4d86b12d47dae399ec1c63e1ee5a9b3683fd236b92d39a34a911e79a6cb73f02dd266a1b49a96ca95289695a389b48b96d3616c0f69b1c6866d6bc6c475fe6b8a89cc871438f91da492396b5d1a45d4314536cb486a7a4768671095308da34ab536424ff295530f)
(k 7 9 0x21e81838c0d0f34bfc21e7b81b5c4a5092a54a4d93526daf1b2264d89b6b8a98688da6cef36835e86710697f94a84bbc34a1247d2343d1b3ca6d5b110ef1ce121df29424a95288f90a8d0569a67eef2a5fe2a52d2223895b0f10d54c6d36f3)))
(k 7 10 0x11b090858688726285255fa3a453a151b0f052c362208d98bfdfb030a97988d749363f479a6ca513652ba63a4444690a88942f308d8da3e4744d9b4a4a361ee92224de3efd8483890a2848587bcc26c55aa61b1115255d4947d1a2928d2a61ee923e81bf5fe8b))))
(br 107
(k 6 9 0x1ed1b1120699206ad14e4f8a5236a736843a94a787a147f87fc0c2ae870f8889a8ad215a69f8d887a34d324242c049da36718392312b81bfc4fc6c52471918ab7fc3dd29710a1a72f4388db4d3ea3)
(br 127
(k 7 13 0xfd4448f1d27ea3e50a2273083a34fd4391153a1411ee93cd43a4846d76230f0f32bb1146873215faf71d24d8879d2a7a189ba1c8ea9dfb0307325f0320e80a150ed308d878fd7b87521e853b48d10a46bf50e3dc7316d0f53aa479a223dd031e683cfcda3cd113a4698a1b4cdaada284dbcd0710183b4e4208ed2686e94444dbce1e4451f4ed0f34d030a191a86ad8a1a851140e569d9cc23b4338a6dfa97)
(k 6 9 0x41c34d0b748e97ec3ca38e991888a5de61fa799d2978e82a5fa56c8c2b64654bcdee9b0a787846a8cd32a60e2a5eea50569fa8524644556445e69710b8e9fa798fd88a9e1f09)))))))
(br 103
(br 89
(br 84
(k 6 10 0x5f0e946957370ad1e6569fb378f89bc461e9b1d22b47550abc889474dd5a10ef323687ba51a10e559d48fa35fb09091ba448e930707b2d9571120e1ecab889fe66579113f6062571114f433ce1eff)
(br 82
(k 7 13 0x1de93437485b2ae0e79c3c10a0c6856b9fd421c4ad1ae851cd1b1b15b030a71e246d261e29d1e42c4263641e664261e8d428454ff110fe4d90f46d25d28b0859c60e42d5a43c87a6646697071379f91d4be1f0b74abc8d846a17494660e11648d2c46a1448d294acd28e89bc2616f179b1c47d360fe4dd366921221e3a713791b087b5cd244cb4839ae84839a96ad0d2849124da4a6f1f11b6bc0d1aa3)
(br 86
(k 6 9 0xa310f0f31c1ec8787a06ff1374da1628d034698f091437f8ba4a5da236361fe2e9ec932868da528d8189b10f4da849f09b87a06870ed879498d8ed8f94781a3546d704d89ba19a52621485a1d42af)
(k 7 9 0xd726e91444116639a612f3088cdd363b47d6b8b0cdd114388726cd74251aa322a49833c544db1cea1e28b31c1be126ba8d1ae911a7683d91aff2228da9211b5974b5c9a8d70a3378591b092688735c7fa354e85))))
(br 99
(k 7 12 0x2348b91f48dfa4446947d1774a6c4da228085b1a4a113711ac88d1fa42e3e5090b3591b4d9a6923cd2f16c854451f9489f25c7f10efd0a124487358872da344093e28d1b3489aa8d1b46a6dd31311a48ca54b8971367b27e220ef34a5c408ef34c554309232858a188919838284d29b42d5a2b5fa0fd26e26832566f10f4dab447d139a92b52e32103134da85d2af)
(br 87
(br 84
(k 6 8 0x10f48ca10fd91a5c868892468b2d87d5091f40d0f1538f95791bf52e7505b43cfaa51d27e8fe0fe424ee5d44891bf434a6f1112ea52124a9374d974faab)
(br 80
(k 6 10 0x26c44dda7f13640e17592064281a51d27c7d3685a243f93655d3785c243690388c64206324d89bd2c4395733898a8cdc9b8784f6575743e16e9)
(k 7 12 0xed4748142c7123a4906b47dfb1928a3f4558df430fd4b8df1f8ea241bc978e88ed0cd610b33a866f286978f90b3e9330fb3712f1f7e9a4a291d87a161fa970d240aae26e9081cc5022168725485a7c9ba6c97348692064d93e8184ab4226e928a43d2f4338881c448fba440d2e718c9572130f40e16a5)))
(k 7 12 0x2528d0b2970978fa2e25c4b8baa987a6c2349b98885262399e6b221c22b074de628f9a69254d0b2ac8d94852936610fe40d1a590fd439365251a79129469174d93d21ea3a6f317e9a52e06746a7c4dd1a9712e9b54c4c1fd3e49843d5ca72b254c8ac2c9f3e9533710699a07175185493643c4faa7374f5fa47c446ef2b779a52f09))))
(br 85
(br 93
(br 107
(k 7 9 0x74a841f642990ffabab444483ba542142578db3f4cc64839079f8890ba8888f4c9b65e0b707445fe8d12d4aa224fd2f25b077491120eaf4c8468d32d25e485ff1156b4c24289978972254706f44cbe2623a89a76af0ee24365226972f83844d213da0e44a8425e899ba621136f95c45fefd)
(br 127
(br 87
(k 6 10 0x254a914248d2a2a51efd1135492ae91121fa6d3387d3a491bf52e2228a9fa86cbd230ea368a0db50d3ec84a5c760e99)
(k 7 11 0x26a7f4cc1c4bab48390e48d214bbf4e91322a5d22631d7ec0c1d552164890f641d1ea94689713423d5241c97468974c96cfa1124788f4ba34456da25dfa7d0873e8839f51ea911e779fa951154c836c5c77c1d1e3f50e454526762366e9591c958fd9bd952ead34c4427c8f2384714b77a3c9f8387e91a9f339070a93bcfd3d8a91fcef242fd83a7cfaa1))
(br 87
(k 6 9 0x9912efd0955c9523bc8ea54a947889aa4349132ea3a9574836a232f069458319f53f2325f1311225cfa3fcec90a7ea5c753307)
(k 7 11 0x11110988a1c4c95ab927e11a549fa6926b111353f9faa14f855d529f16f7e9a71d4392f2767f05d226fd9681fcba4c9f4fd9da7d730712e799fa1463dc5e22224571dc1ecee9892f110ee4ed2efd0fd263574fcee4bbcc4eef22244c9fc972dc1e261467e91356cb49f8957e8974c89756cec4c95a7ec0d72ef))))
(br 92
(br 86
(k 7 11 0x10f1268b22e839ae20ef1037c1d261f4796590734c55dea3090bc496c560e24d4e1172d08a9025f1be0e936bb4c21dde22a52a632f14a3dd0d4f030ef3ea063bd96050596ef2c9f54a194659f5323bc7f9fc699de45cff26290c1cfe310fa3f9848b898a56cb8789f83883bf50f919037f9e4d297)
(br 126
(k 7 10 0xff0ee43bbc4252144abc7dc1c3ed0241d0f3fcd29721e8ea122968941c9790b5c3bc4fc1cd7518779aed3309073fcef12377b2c44abd520cb1ee62ef8190715f2346441d0f989078ca3a8123a839fe224a3b2e1e5963241cff909a44893b90a652e7d)
(br 101
(k 7 11 0x10f1528b8549f60ea301f69ed383a1e9702eaa4839fda61fc20e4c9f4be7720e1254a8751884a4228d4b4d016e9f1540c8ec3c505354769e52e77213ea652eef2628a8264fa774492e12e50e466b0ed8aa4622662751128aa4643d214b9f5de1da504779a654cc4ba25b0b34ec2505214c9f60eaf)
(br 121
(k 4 6 0x7f9de8b08977a8c4ca5c2275741d463bd2e93)
(k 7 12 0x35c6b9f4778ef35cf6449748b85d3b903439aea51a635d460feef8182e9353e9ae8957a6427cff43d1612b4d16d0f4b825e26439af2d6993b474fb35c0fe77d34d20d2ef44a943b90235d2aed14a499da2950b34ec27d096c2cd308bcc51396bbde24b49f54975461dea314676849a8cfb1509da8cfaf112127ea5cecfa971da12f1948412f21b6a3b413eabd3307)))))
(br 89
(k 7 10 0x50a44488889d28b1d29152a9c51d23749fa4b5e62b456c262297087a2c7f14ed352c1c8787ea1c475faa781856c5429d1a475fb034590769888c1c3f911878e93f6064050769a1d5205920679469434fd0320ed334ab434d0f34a7634c69888a1ca51d81a652eff0e93f4ed338ad246e93f65a0bb2f1d30b3f51612180c1c2468d88c3c83846c461ead4b825d3256cec56cb410f97a962a132ff4bc45a6d7)
(br 87
(br 131
(k 6 9 0x690fa7ea32951fa8ca8442cfd22aef508ef34d4a890da76a3a868972771521a91a42f13ea643f898bf50d3a8989751248c968b69bd2c8882d9ac7f4c8ba7ecd4faa9)
(k 7 11 0xa9153230e9509521f49bc75331526285a464c68e2541fb312eaa4ee8921654874c2c4c9d2a93ba947e83f4d27d1d52354a5c1a62a1093bd0d124ec34c8d2e1f4454ae6d0789d4ae8950897534fd22248dfa751090ef31449755222a4bc75324251d1573e8da0fa973493751e3b2b28b2323a9bc3c51a1e0af09abc2d4aef))
(k 6 9 0x77a6c7f22a8388777a8c6987d34ca58387f3f43fcd5092942c8f22530345cd29b8783088aaef2b12643caf1734c25de97)))))
(br 82
(br 89
(br 127
(k 7 11 0x1030e93f91521e8540ce2af1361da3690a56d24889e70923ae93fa84748a1d261e7b843652e9819113a48529c79a230f3dc94a2274c0d164448890f40cba42a1c8f54a342530310a45c55ae21cd79788722a2068ad0cfe43d1542b5e2247d112e4216668ad260ed3)
(br 121
(k 6 8 0x5463b3f51c1c10aa108746a8d3e05d2151a8b53c3c214f12a51a50bdc8591a2324ee5284a349e2324b51b312364a67f3b4293b0fe69474277293490f84a348e87f2533f9dc2de2c7)
(k 7 9 0x1492e47721ca2cdd0f0279198a9294650b3b8d90b0859da341ee76d397b1ca28246c7a4a351998854a3252e16af0990e242a4cde5251946b1e77070e21c69285a1e28cd315a4c90b0f978d308591c3e221fc31e928d2769fc644b58f0b838d31221bd0b231161bcad3f90b0b085698d351a7e36d7)))
(br 92
(k 7 13 0x8342a9c3bc87a7d16cb11983915779aea31e622d1b13b1cd2645c1c9da1677a8c4650b5bd0a2372f42c859df1d4983d93f85a4c2530b1c526a325e8ca1676f30ed8ca16276959cca322ddecb37b1c879412327b27e360f62dcfc4b5317793b26632ed83842c3c24d3e27e322767b07b9dc75dec77989194663bbc779ee0714f8f7290714f8f73d14338c761ef365a5c45d1f22a7dc1d2ed3)
(br 99
(k 7 12 0x2b69ba92691174691769b2ca48d38f88ba6c95a46d388b5c0ef3da5d3242d1f48e92544d33be533b07f3bd2e2341ac7346a7c8f21e9da2697a48889fd3244c77a162446146d2c30aa277a5c44e16f1948508694bcd44452bb7a3478c2c508cb4bbbe12f321620f191192660e65c2cde27685cbc85b2da6af)
(k 6 9 0x41ca714e4253e8b20e77a8c1ecc23bcb23bc4a61ef3348ef4ca129712f4393e13397a1c9f8389f6991f48c8f94591a7dde4b616af))))
(br 118
(br 79
(br 92
(br 101
(k 7 10 0x454988fb0722e454f10f1a2c7c7e8fd56cc60ea322e089cd4f27d83aec1be3e42c96a966f1153ea0e0eaf11f53e4629e792827d839358a891a2e791fa7d1d662c714647d8e3fa3212398c1c8c8ab9f6631f7e91f28b171317ec8dde97)
(k 7 11 0x6ba1e98bf44b88db5d4612f075d9dc0de2b49a8b6b8a5b5d465154f1fb312360f7317e94f4c60e796389f9528cbecf30a795398b1df646456cc696fd15a7e9528c9e71b4bc7c8d8fd2b52e3ec1e65f4b518859e48ba3e8da1635e467b11b3891b7ea5d8e931f6456162ecb32171523245616654c896a2b0b08b9aa329983812f1f7d9235dcc42ecca48d2f197e915061409f6456170725d5aaf))
(br 89
(k 6 9 0x428a1a5e839a55a1235dc1d32af09b34c973494234c972bc909fa5090757aed32ff10b5791f5191f42da609788a644ba8636d7)
(br 93
(k 7 9 0x1191432f03ea668b2383abc4c8699ee221a7336587b1329777857a55311354c945235527d25e919311fb193ea860f132924c87d11f49548fd12b075789184ccdc9790bcc4cdde293333f88554c1c25e4291bf542ff)
(k 7 10 0xa325c519314b9f60f13132254a12662a1bca2a62a134d1234cfd4b88acc50b28b237784a849509a43f54289266a2a660eaf22e3c88dd6485a47491295253134c7c918698dc45ae28d0710b4550734ab48a90b83a655ec7))))
(br 73
(br 92
(k 7 12 0x77907598ef56a5c2cd2228c910e29756a9c3f52e0f1979c4839fc25e3efd51b5c1fd1942d320a9918a942e2b2f56897cc497c65fa1528cd2c4187ea332f1194c95a69504b73b1fa3f632fb11f9f9358aa5b0b83abc2cd3206f838a79be2a1c4fd3bd2ea304cc2e0e7eabcfa454a0a3e42daf071ed2ac7)
(k 6 9 0x1174bc4c85a46839150ef7ea5f231234565f0b13b85c1d32c704c953075790725e7e8fb83abc979fb037f87e85b52e0e9712f42d32af20e97b1daeb3))
(br 92
(k 7 10 0x23ec710e85abc1fd8e3ba0665a0c518399198aced8e5d8c7658ff1fb231235dcbc41e970b1fe41e1697c555e6f11718f1f4d8af1235798f3d85851b5cc724623e7585abe6af10cb21cf3188f332cae3d8af32cfd3bd5a97)
(br 87
(k 7 12 0x455971f41c34e227ea0e31d962eccb43890a1e99a8b110ef63bf4639decb2bc8c7e8fd1770734bfc34d965d85dacc5dc1c54c8c81a2a699771322a3ed0334d6683ced0e1a73b3ec868d391aedff2f11541e7618f2f2328ac1c297434be42d759897a6a0fac79dc55970b)
(k 7 12 0x4b8d2c708783825de67d778284fe69a0e9fc5c4fcd250c8c10ea3348a74292350cbdae246f341d2f12f438d74354e8540c97a2a26e4625d2308f25e7e91bcd2f90a85febb20640cd33ba6e8388d25f0f40c2347ecbd0a81aecd343897c0cbb5390727e87bcd2e41c2870f8890f8388d1ee37230c743c871bc53b4d0a48cd321c6f5dcbc878730de53a158e1cc8da15a70b0fd4b91f699215dbfdaeb3)))))
(br 79
(br 92
(k 7 11 0x9723a2e8a93bcfa7eaec7e883c2c98bf6b2252ad27e839f66a2ec1e49a3a87d309ee46c712e1f47bbf4839de5d5d9dc5193b3fd2e27e3fe671d12a5d06f248a93bcba4c9f44847fa552efd5dc7c4b84bacdee226839f441ce31920f0b12efd63a4c43c568fb07458484fb075d87e89990bbc91ac6262fd14b3ecd6270f4b83ec8c3e95b310fb0710744cfa8c90f7ea5d8ecb)
(br 89
(k 5 8 0x2ec889430926c1430f3dc979192691090bed2e1fa8527e1f49b9087d7ea8576ff)
(br 93
(k 7 12 0x4bd1f41c65a642228d8381fb239ba7ec70a9ab833a8cc7a5911a28a93a67f073ec4c889969f94277c243dd129b099a26220fe779f41fd128d3f446aa4779fa95348890ef949f4779fa9510d94912a94287d27e7f1debdccc3f8ef34936468849349520eef3ec844dd4d448694b90991bf542ff)
(k 6 10 0x83a2c5652987889c3e12971d2a2a621e6b22146125cd21a4993a442997293e839c8c3c8c27b0878cb89a37354452334a5e12c7))))
(k 7 12 0x970cb7885b32d2ec720e7785467ec727eef8989744453a1412f29569a44767e1de8f29e667e91f48d1d1f6a225d510d23ea2642a17faec43d4e2767724c8763854c3c54bdc9586917c90a3b499fa1e970fd4394ebb7facc1faff5d9de1fa85539230bb3e8eb07037cf4fd42acd8e4653d4a5133fc838fd9f88c9fab38f8cb879fe47dde7d12665ab52eb9)))))))))
(br 84
(br 82
(br 105
(br 135
(k 7 14 0xff1fee71ee73acc157093fe22262e926dce1ce83aac1f5cea35c82667b117532ac97d6dff1125f031434c52b88a0e3fd3197b9d66870718687142cfa28c849ff1113174b9d8a9f0ab42ce74790b27ce725687748e7216875988f41d96af0b33d93e4450e7683dcc427b093dc6c4f61232c7b98c45cec7)
(br 79
(br 99
(k 5 7 0x3b489a5e44e367d2368886124ce292a3c8d9133b6229b0e23e91f4ccf6cb)
(k 7 15 0x1ee7f92d73ccc7f9ee445ce8f0fa8b89173ba4106690e2938b9094edeea312d8b9097f91b4cc3ecb5cecb01769a472165f0be25b5789b9cf61ed1e44495a363dcff39eb74d42c99947133e83b50a5798c731127b38813b3ee8b2f3fcf71ff572490b0ae7151a14859f67fabc5367655e16958b128e36e74192d111425fe74d14419133dccd96b7))
(br 72
(k 7 10 0x12646dce9708739d1e74abc7f8f72562fb9d1e39c92a1d5eb30a0bc64a2be3611f1b73b1c15dfe3b4be47840e5e8f10992bfc1ec58ce25747c7cb60a32fa247fa0c2da168f4288cbfc2ccf6418839597c44896974c28f738870e22d838cbcc68f20d5eb7)
(br 149
(k 7 11 0x18b1124ccb4b888a8d0eef0b3748cb4b89db151ee711b0dae973abc1c48f49877c448acbd0e25c8724ceac70e611f2b9f52e4bd0e3dce71c5250c639b2d1e1ce971035165e873a88ab9c73cfc8f22a45503a2cbcaba8a2247573abd06b7)
(k 7 11 0x425453da0eff3bc739fe65a5c59996af25e0fa978f876bc48fc0d5eb72222be364bd1ba29e22de12c704c9d247b15ce236e7579172068f2067385b9da173f28a40e6239c8bb2c5896c9e8da859dcbc18d0397abd6e24c445077fa5c8f21646dd265abc40d1e39d0b57ade8e83)))))
(br 123
(br 70
(br 101
(k 5 9 0x97106b723c2a258a0d6e4b9b4a312f0f21e2a29da3de6c7)
(br 91
(k 6 10 0x831068087f3fe966b2031b10687202b31224954d41c0c518e63d9660e72b46c809ee9a46c7b88b9c598734784acfe6d418a8a0c20c4196652f3404d685)
(k 7 9 0x4790a88c3c88b9c2a296cc50943bcc03f9ed170f8891179bfc1ed112161e13f117384b64a5ccc43da5709131588b92544fcde521f6a33b79b1c22280accfe0d26b0fe774f8c703fd35cef312e1cef33f98e1fc4aa5e1f113d8f324452cd649b1c799067f0fe3ba7d0ac3)))
(br 75
(k 7 12 0x23c8fa1e23e96c941865a8fd35e61fc9bc3e2212287c1c50e228f95d3e91f0ff3b86a5af33888a93ba8c0488c3c3ebcd32c3083619f6106b121a7b8188093e6b07dac5066d2455e2368311b388999c6220b23693c4890680a568f95e9a7b73adc7393b39c7b0d6418f66d5b8f30fb0123e6d21a564fa96c3d86cb)
(br 65
(br 97
(k 6 10 0xcb2dc850854f95e444852dc6590aaf99a1e15c4f6368525ab712d88bccfe7d0e24287da14fe3ec8532d5e29a97ae2af1fd6e6d0854f96e1964290143ce32f57824636852dc9687136bccff0d)
(k 7 12 0x1ff11092cc4da43e1a28c9d9feaec34a693b38cb51e57b2c25692cec32d3e9a2667328c2b8f3969fcfa3fc546767f92b578ff4c5972f1967b125446baa68f34ad0915f3196ac48c9119e91198a56e73692f25f033cd2b25e3ccfe7887f4be5a146f181903a8ceca8bfe1ab7))
(br 50
(k 7 10 0x27c13f239db1c13e6b57adc4f8993b8c7265260d6b721e9957b0c5793e265860f7030d6af5bbec8d888cc62a27cf326499a5e59c46ba1975d869311e6809743cd019d8f3aca12712b24069e98c465a09f3dc451b11e618931ec8f63bcc46c5ccace64049f3dadc8d89f23c8fade76a308f3694624c8f63b2e9ae7)
(k 6 8 0x9f18665c3c2dd3e2dccb9590979d3432d3ba08b32dccb9e8cb4ac84bce9a6d2228c93b16e5f7887765c347993116698c3c62bce232d)))))
(br 129
(br 135
(k 6 12 0x27a7f74b9c972167fa3c1665a4b546b9146cf0ab4399e44417cb645cbdceb315122698cb64a19e0f6e798cb622c711e6792e63b2c9284b516e72ae22116e742c9eaadd202ad2cee4baad96af)
(br 72
(k 7 11 0x3a4cf0ab7f88f28d9e4344793f2f90d57ba5ceb311a23467a5e4a23467a5e36c711a16d38a4b417685b25ae70b641bb4308ca8d3994d4941fe7e9695e3a506ed4483ecff2d234063514b438c24fe0e7a6a3d5eab13b3f89ebfd2a1cf3b24a8abfc859cf094796cba4bc23c8d97dce97cec73a5f133fc4492f41abe1ab7)
(br 65
(k 7 13 0x51b9c1ddde3a5cec51ce0dae774abc2bdfecb1ce579de1d21de8d22ae7aacec73c6c468e9738ff58cac74931256e99f8abb9d1e579df0b398518fe8d1f674bb5122bc1b66284bbcff658a2c6d2d095a1e8aaf12da393f2bc88cb656e73fe1ab7)
(k 7 11 0xe92dc5789363994439322dccb57aac8d9d21ed6e65a5c1958e5b8c72bc398f6b7738e721caf32c424fe57add5631c3985b86adc5b99ecb4b88710ecf16667b9c6299e65a5c1cd0d9f88f8d84790e5b28ca09ce58a5e5a1468d84adc84b1cb32b))))
(br 120
(br 87
(k 7 13 0x15731c4550b44d2b46cfe63a7c44d1b44a2a9109f4047733e0e0e2ab20c448d69f12532c056f2d101618e733e362ac9a90a8798ec333e0e44c8343dd27d20e8d91f46c74cad0f388751870f9292f46ce91223aade261d2e71d242c1cb74192546c8dade030d0c79284360e83428e731d320d6891068524a898ab8fa160b66b8d9d56eed)
(br 99
(k 7 12 0x1132032311a76a1a1db0127ea244d311da80c34429ce2dade7e5252927c85a270196cbc9d98a768ea80a1e13b44d472d4252623cb33b50a4050f2dc944f825cd625cf7630f70f4043d90a9f2a8c512f290d69f06b89c065b07076c3e929d9ce24b4939d132273ba881dd8689d24e70ed4a45b928c58989f91cee7e13785a4ca68aec954d9fcece7849070fb3743480c8d2521a3e89f4bd3f358a362c4e5af3)
(br 91
(k 7 12 0x27689c04f32767393b44d0a8f91f79cfc8091f79cb479c2479a3e44c1d49f3d87555c7dce9710a2024fc5e7625f13738f38f8ef1dea58894290b8fa442ea1a35a3e9f227012168fbce5a106799b47997612a30da1952220279a34833f89f20d4628c809fc6b10d5190d3fa0d0a2123b67633d1fb1a44a788d8fbcc25e859dc04b62aa8f91e86a4451e1a8312d8fa1af30ea3fa7dcf1b)
(br 97
(k 7 11 0x10b0700ee7f74c6e2e8784cd068543c8b83a7c017693378d9dde6234937482367779a1e5b42b3c0cf8acce0e7984f3cc91116cf8da1e1750d21a42c6c46e56e921e44c96cdc418e30d8dbccfee709f43e0e43ccf0fa46e1ae77988db3c93113999358d87195b9dd297)
(k 7 10 0x146ef07f44de6e721225e3e3cc98ba5cf0f13343de61f5d21e72d518929d31f4b612cf12e1fe02878e743d4621ee779826e368521e4592ef367ae48790f7991b28e023a48fa8d0746d010ed429078fc3c22e0e3ba1621d1af36790722e8fa02a33cc74c3dceb3)))))
(br 99
(br 132
(k 7 12 0x46c94236571132c3892b11a9f88bec27e768989f85844d2e7d43d9624423c3d9c67b0f0751ec7f2e87d4f4e29f8d84b53d2e91a9f27b0f88b9c0ef9dc9495a471132c7d4b9ce0f72346ccb26e4c6268db9e9a07b23cca3eac4c59692913f27f3b2cc8f49c9495a47114b439cfa3bd1e46c3ec4d25a883bb3cef2468f58d351af3)
(br 141
(k 7 11 0x913b8fe4fb0ca7824e829110d9fbce7613ef38989f16e4ac9f2230f38bb48887196c0496a1a3e8eef361a5c24442a7d860c38793f110b39da15da53c3f8f63bb0c167299287f27e6f3b0a793f29544d62dcef1379a347690f9e9512e87186849b0c9b2bc4d8f3244af38c34579369f0eacba289ba928ca1a910f69f08698a7f23e32f39d8cf47d0f1264d97487b2c878933a9221d6230d27e26e7)
(k 7 12 0x40476a7e0e6590127e22972262be5629e1f6270197880cb5964c495abe22e71e68f9964bdce30e225053141cf31ce79b2c7687b0f6cb46c468a12579a351f25ee712e11ef346b2ea210a8d13e618f683c7c4d9e6e79f865c4c61c1c89a9298bcc3ccb64c4f66593d3b498ac51b250d661865b9c58a36631196847c455f0f)))
(k 7 10 0x2dccb05d7488f30d6e91058cac28c2d6e24a889b45bcad9644461ba428adccb7fa0c175d25b8ff25d969f0399070b44e9a4cc5bc4e2242c4fc65137489ba9a9ea8e832449f8db9c7fa3623e22494739573d7483a5073725d970f))))))
(br 86
(br 97
(br 123
(br 70
(k 7 13 0x25e2228fa1f574be966b07f56eae97a2c3f8a78b916cb0859090f31e5a48443cc5fa1ac9356c429268b2fc8c1746121d223bd3f29c3aa46877e8e70d653a158e47d0f3ece71099b959425cf4d0932f8e753997313f9ec65aa225e4f29e4221ca7878871de10a7b27add220eb592b3491265bcc5fa069968be831ed8f0714b46d261166b4387b1ad8e1646552480a367d9a417d6e7fa14328d22fa4cfeb3)
(br 80
(k 6 9 0x3bd225d2369188722a9f9b8511b5066594c20d6e4390725a909453f5b2422e890974fa524ef48890cdc8332e632f1224988aa46af27d0612f9bc54833bd0e69)
(br 65
(k 7 11 0x1967d10d4c6f6629d41f46b4c6464c515888839ad0d4c65a27c9fa6d8a690c234a1e29cb799888a1ca77e9224ec77c443aa148889ee7639ec3cd5b848989fa7789521c93bd98b1126284c8cff349b44b4d61a61a4b44fd7b96ca49d89f9fab3217d891915889a58a48d1556c216e279a1f2d13e57b166251)
(br 60
(k 7 11 0x8b2548890a9f1214b6b229c5f98a1c32d3639c9f13197abc32e624462a7f4597423e91d249adc6121969b15e3fa2e6232c29a16b27513e27c29c9e3bd2f21a1c8893197a36c70da45cbe0f396cdd219f966445352b6ff8a9fd36691667399652551484d220278cf465d44fa48488bf6b22bd111112bce7b18e74461e5f17639d36a732e6299)
(k 7 9 0x4a531126459594c50e56487cc4f72d0da1fe7b24c873488722d571172f98c543487f1ed2a1ed322153e25eaca46af07b3fb9d1641c7dcc45f17b98a126d15e91262fd0696593739cf6598b37d9fd2665)))))
(br 99
(br 80
(k 6 11 0x3a8731ad1a9f048d3f133bcfa0ce7d3aa6c3bc5d23e7791342cef979d41ad5e518a92f4dd6643c798a63a52f3ccb7371d24cd0f979e71325eef67a1c7e91ba2a5a46d2d9191b2162a1a4919d4da83)
(br 115
(k 6 8 0x3ec67c6c3ec5b8aadc368998aa0c8a9222b9093a8fb47c8fa7f1b5b9ec679e64b6227885d848889f68316e2a871099aa268f9098893f3c433c3e5e26ecf15167a2a5d27e67c36369b)
(br 87
(k 6 8 0x7d13e12afb3f9948399e1ac359d52a227310e653c8d072cd32790754f875369073a4fb0d6749077da7ca283)
(br 66
(k 7 10 0x11b47d2d1e27ea37590692b92927c692354e4fd1b3ac8c46846cb44fc6e521f6690d31b8ac4420d3e5d8ea1fc46cbe751e2969ad1ab711a0d248a34ce24a7f29c5393e5f0d217e76838d87524646d258391b67decf2ed)
(k 7 11 0x98a0e8d13346c243d932438fd4bd1b4d8599fc7ea1287469213f49091f2272f10f237e9e44550620d1b1b08346c262225e5d2541fc538be7b20c67a1c7220c6b1f6528d9696c4f83f93153a649f0a62fa1c3be124b61e4050f9791347d0f14e87c8dfa23ecf2cc96c8e369b3c8a726a88a4633d0776a7c444ed90a123ce5a48dfa8746877c8ced1234563643cef84c449a887cc5074562215ca791cb50669)))))
(br 93
(br 87
(k 6 10 0x7f88787cc49b94e20d6e08328c3d0f230951327f0a2830ae8b9b84c9e483538989451f4392b0fe41cfcef5bc5420299254e626a691d5061e411ed2754587920d0f07)
(k 7 11 0x8782369b099b9ec7f82e9e6231521c2e90721f234689fc1cef20e9190f98cb4d23fc90bbc8a9454268626e630f11b36a0c969fa84a36223bcff10f0f20c838ff91a1a8d42a9c4bc20ef146cfc424f641bbc4fe2a84c7cb608da7f458a944778ef84a350a44c9b88eef09fc55097f90977a0d42b7))
(br 120
(br 87
(k 6 9 0x44ce743c24c433a8ef39d0f2e897cc489a1f4528c5448848d2ca6996a1d15de1168787c8c439ceb3045d14ea2168727e8b218751450b07)
(k 7 11 0x16f173bc8ba2ae71da9f897c55232468741dde29a97a2a7f4fdce8b12648ca11da8524e0e246852129312624d3f075393f10d4994233a7d2f1098b880a35667f5b84597c23a1a2e85d2b30d9f9098a9fdcf1b05b5385668686a9dda50819e469f0f646a9d9622a7f25e19e5641d168dbb5cf0f))
(br 126
(br 87
(k 6 11 0x13126a7f9df150ea7fc8ccf0b6919f6779231454c4a315142b38799e87106a70a23ecea16c839f8991f67528a21483989462a14484a627591adc1ad3e4387545865d4d424189520df707)
(k 7 9 0x4dbfc77a1c445fea71fe2ce3eb71de10691a7e9f83a2c445491fc3ecff1f5b89fa9c499da3b523458ce9f8393f27c525414d5270709f4fd1aa767c6c455234f88d678a091665a7e0e213230679e48ba4bb48a9237799f11438a4a12989a4566923fe628525a8da5698877c8d312dc4484a623485b46b2d4f0f))
(k 5 7 0x5b843cdd9efb08b3c94241bfc4445b8b7abb2e2aef1377da26878cf8d91343c45c6cbae7))))))
(br 103
(br 132
(br 70
(k 6 9 0xb323e1fd0ab71464f63693092ae5267f89305d3f9ec5350e5b1cd6f031663d9033588990e5cb9e6a14e7b28c94a1c732e823cd27391817cf691d1494cb4a140d6ec7)
(br 52
(k 6 10 0x3ecf3206bd9e6e715e46cf345c8f1e6873c91b3cd42c514629ca139d36498f327c7b1fb2324d2ecb09b4b83bdce8f26c88a5cf623c974f9232567dc444ae2291bcd0ec7)
(k 7 11 0x24c3d93615e81c2d0e4f9e4ad89321e06a10fe05f47936c73d92631d0343b9c5783f9966395e9b3c826b1b63a6c57a4dce26c39e2226c6b63a1c29a2665abd42515032266b14540cd640cf68712644606730d6af0afa99ce9b103898e654d3657b2d2e75)))
(br 126
(br 87
(k 6 8 0x9f20e5b9315666e930733a8639a5314d81447563a6ccb4f9e41a49f8f83c9269f8d93627c47d5348eb254d03989d59697)
(br 127
(k 5 6 0x43d031accb1033d936659e43484d8d6693ca7e97)
(k 7 11 0x4f8ea246c734875659e41a62a0693ca6ccb8f88d8d88da5c3d93e27c87349e622049a348da7e27b1ba3a5e3f4909998e9b0a29f3c8cb4b4a4c6d2f11a7834a5c25c91a6cd27910b32c6b8fa3662b913e11b3ab1d3628c63a6d0e0d6c70d61ee06b72365ca4c28cb73eb2d1a23eed48c96a371125a9f9412e636930ce8d96c46d1f3891f0751a4f3319bb2d2f13)))
(br 129
(k 7 12 0x4abece72929294e65cc4498971ce935788708788a5c43abc4691f57c63a3e9712d58ecafb3dadc8d8e7578fb428fb8fa4e8a31ce721c46a9c1ee2276a5c46cb6909f64951146d2e73a4e9eb910e24c88a5e87508ed093a5add1a0f6b7444524f688a4a47e36ed4b897a4c5c9ec49c6dcf131262345ca5cd619ca0a62889e421a3e4a53147e2a1e642973d8a72bd96ff)
(k 7 13 0x34cb44452f879e4908752de2a39c4f90efb1077dc849583acbd370f12f29e86d04e74d8144f29b4fc6e8aaf0799ac889ec97a6e8a13e29c9727d4f3d9410ed2390a7b27c4fb9d37458d846a142dd1a5b1117da1626dde6905d1a5f6af9089f236978aae4234872d85d35850923174f32f4d827dd273cd5232de2a0974693e6b142738739e4a14fa6e3713))))
(br 91
(br 87
(br 75
(k 6 10 0x430b61fb452565665c7c4ae8a438ff47cc61ff4b0e71f4986591b78c7cae28a7ea067d3ad043883586ba2944f20fd35a64fa19648cff35d14ea9f0937d8638d8b6e7)
(br 131
(k 7 12 0x46cfd12220d72f10ead32669fa360a22ec5696638cc5d9a6484fd0835d9965cbc6ce9f93b106cb0ba6b63cbc498d6698c224d727784c9cc6b63c2c20c8da4da6e72360fef1a58e6358752427e945261d431d213f65e46cfba2945069f)
(br 138
(k 7 11 0x530ca5093e2620ca127c86750f21224be62a29b4b64c47d244ca990fe23cfa50ccb4be623bc9f126e78487f24d225d1ce4a65e24c9ba3f4108720c865052989cbce71263ed069fa2839a144790a5f10f1332c638ff44d0b1fb034be828398841a543aa4d7251)
(k 7 13 0x5d1f4910d389a424ee3e8dd142e9cf0907fa3f03a087da1a65c0cf73f65e20d13738d30c74fee3093f41d50703859030fd3c4d32b8f134d3f1f3dc789fa4ad0d2eccb8192b485ef2f1fa818fd97c2c3de5685b9cbf31093b892a3f4f1a289fbf439b1cef8589998e1d5fb711323eca3454f8f731c7e9e25f0fd5c9213c68a989465f23))))
(br 92
(br 75
(k 7 10 0x11540c88bf49289339e364ed1b8fbc422a94c7cf60d3a2a4c789ee6b3887793ecb39cf25103fb9cf61fcef47c8da5a849ccb61defd31cd33dc46cf79d9fd960a5a3ef7329fc3dd01329cd2611f3fd3f7ea4c31e3e8bb2cd68d)
(br 61
(k 7 11 0x32c5b39c1ff2b46bf42d846a145b39cfe4bc8a9379f93f1f7ec6c7791f3bc489faff33898cbc98c7cef2d85d0b28f85d0ba5998a34ff031f68f9224f91b0d6214cb3a97c4fdfa9094f96a1248481d15093abbc2d9f67393739d967f46b1c17d8e3ed1f1ad2a0eb4520623e5f9f96d262062f97522d3)
(k 7 10 0x859cec70a74688549b4c4989339e5624cd61fc9365bdc20c7332d1a234e716d0b49c0c10efd7b89f639a608d42926f713ec708fa5f2d51526d32fc8c20c931269f3a84fa0c872064bdee69a4ca3151fa27c29e8fdc5e27f8d87d9968363893106cb7b87da0c48a421cc5fa2a4da707)))
(br 132
(br 70
(br 89
(k 5 6 0x10e751ac730f21fcb247ce7a88929665247d4939c55666a4c0cea5f)
(k 7 13 0xf740c24ce722e5b3f85b81cec639ee6993f3fe062dcaca798e1ce070b1ee63945428a29cd2634cc72dc8c8b8fe0f18b9ee7faf8c722e7fa79134963e40d457f863a3ca298f1f3fe460be2995ca88599485f30a44a2a06738572d9f67e1ee69a0673a443bd0e5b1062f85f3998416c7320687a29d69a7b0611ce06245ce0d6610c2914982fa44870c2779ccb697))
(k 7 11 0x479b4b703142c711ed30be9f047c5d3f1264792921d2b1f22aa6bbcb625303509ec02dced4d8aa527b48b9c39d031ce35c4d2e1de3fa065924c32cef2ca5c49c2c418594ba7ce625c1fdee3be06a142d0e75))
(br 127
(br 105
(k 5 8 0x13110a1c52665a074511a0db3b52d26235972107b23c9f19673a662a909f49497623e7b3ee4291)
(k 7 10 0x791433f08d429135091f1e4485433f4b88d455235dbf425e8a4a44bd04fa2849720c909fa8d98841d143da5c50d1f3dc56c64c4f211a730e64b129a2a623e8591845d489ec8a922bb9fc0c97846a14a191827d0a6590c30a450624c6b1ed2e23f11091a4c844f888a475b46a5f317e901135809f456d4bb8cc42ea462af7))
(k 7 10 0x5092e63976f112625c35b1d42fd050c5531978bb8f87b77c0c25c508e74bc558e08d9887523682a112ecb7e87391a5f11a7b1de658f69781873a7e1ac7b8fa5c968e78aa7da67d097216c72163dcfc3bcf6bb7887b25cbb7e88d24c9788d3fa844bc7c8698ee78d84b85d234f67f1064b87b738934697c285064b8f6ef818819ec7388d4297da691)))))
(br 115
(br 73
(k 6 10 0x4dcc498bc47fb4c7b9fe11f03122f784931223453dcf1103a2c550957acc455ee3dcd34db2c28caf46de24fc972be0632c3fa5dee237071ec3da5da6b9)
(br 79
(k 7 11 0x1151daf112e3d93620d5e7fb4c7b88dbb5e2b91721d43ac4c1ee1e9b21e43e2aff69b2c65a224440eb1ba2a5ab908dcd5113ac24f642476ae52e08fc4d098d9a44d9d421e26848fe5d3b45787584c462ac7)
(k 7 11 0x10f05d3f8ed2dc0cf6a710f1fd727fb2c21cb93d8439727b172cb4bb1c21f112f848c250f7facc32cba21e65b4c7b92f47da715888cb22243d154db1e2621697a0f2943d111da88c548d84dc466213776a229b8a966c75790303db4d6665c55fe99)))
(br 118
(k 7 10 0x21e77aec5d897698164f6bb12eb381bfc9191548cd241cc72ce5e10734d76690b36995dfe2ce16af1fa78966699070b983bc4d31411a4ea9757a4c0fd3ea5d5e1072341d8e222fd14757e3641d3f7ea2a46cfd45622c70f24babd729f)
(k 6 12 0x14e65bdc5d91b444cb63c4c7e84bacccb7bbfc7b8970a73da0e2e52f0f6583f54265cd51148c1f73b9aa466588788887a36899a4cb197234452f0911b9aa461ed0725e2248d0965ae58e9f))))))
(br 70
(br 97
(br 126
(br 135
(k 7 11 0xcf1073e94e67076b3cf633cb119e6b29cce5b0ef2ccb99887b18e6792e952ce931f0a73d891a0e8729ccea109f8387f7b88327d8e439590f68399e56567491fe67a47091579e9633153a1414ea7ab33d918831de53cf420d0e53ac6622e495a9d6711083a2d9e41d3e33d3116c3d8be7f538691d5234452ecb)
(br 123
(k 7 13 0x459f6672de5f310b1cc65e7b236498735bc1c4bc9e4fc8b2f9df23085ac8a73be463bc599fd2627e7796693236a15b8870ef20d4220cb349adc7fb1a449d9f63bc832e429e7a13ca7aa9165f918b94b93116e7583a7c3fd060fb90a232f0ef1f9892f28698c7c8fcee0e29c4f10f1f27c27e3e50bfe46bb1259a96e88931196978f94956ccb4451916665c944bc7dfef3)
(br 99
(k 7 13 0x41c84c8c9f8a2c8e5f1b13b8f9f614f238582fc8ccf20e360ba2856e611418da16ed83a7c91a3607e4f8ce9313e1f9312fadc85bb44f8692fc8e7e2225bcc47b25b237784f5725927e3f2b2629187b7787b48e3e4bc9f47e0ebb2562cc59bb65e12eb724aa4bb67ef3)
(br 93
(k 6 8 0x48c98a471f0a120c91c256e4254eff0ce1dc84a9c84adcf6ef16e8f9fe1db2d1fe9799dde19c61133a4bb53f07)
(k 7 10 0x11f0b795bfc29cf6ef0f655996cf03ccf67721dde21c3fced799dd9e4cc870eecf042bb6669f83a2c0fe4fd54284cf2b16624a24572b33fc7d6e2dc3e8933a896a3f59505da9f8387d1e64f9dc3b8ed4fc1c919e6524cbaaa9d9f1b2369188d94d3e226ed799252e49f3cccb2369fa5632de64fade3e0b78dc7c76a7e0e4cd3f4451f07d1a54b8893f49cadfe97)))))
(br 123
(br 101
(k 6 10 0xa725c1172f3bcff8091f3fde72112f3bcffb692e1fef3989b44866225c348fa5cd36021a47d16e889517fcc5e67f03fcc54e45c994452f0f)
(br 91
(k 7 11 0xb32663fdec4f9e65dc2420e36799772113e1e74f3fcb47da363db9c48d1b4bcce3f8c72367dc853e1fe0220c3facd22930ef3d86b4f9e61cc7b5d8f318e1cc7d90a7c1f642bb88a842edde5c87b2ed4e3cd660da3f0917f9de672627f03fc24b1d4521aa97d0685)
(br 121
(k 6 10 0xa721e871667f23e47d324b51f10ae72590f0e7638fe7b2cc4fa1e3fa24bb351074fa3e4b5094c61f110849fc4b9a6225084ba2c12f21ad9ecee14e7b2cd0aff)
(k 7 11 0x25a9da62a6c8c5d284276c73bd22930ef63a021dec75d8848872ceba50cb34c65a3f2861f1112243d6621e908be9da7e46484c71fc484c791a7c638dabb10991a630f88813d8e4fa4e0e851fe41d3e21c9f0ff42a22a75d89aa46889a483a467f9dce78087fa141f6bb111168db9e1e99))))
(br 120
(br 135
(k 5 8 0x39d252647391b538ba0feb320e8da9dda85053c1ccf24a979a8a725e4622c7f0ce3fa7cbacb)
(br 99
(k 6 10 0x2472f098c2ec628576b70ed27ec61322e96f2f0a15bbbc9f5dc1c45ec64f656e90fe4a66a1fd6e21a85495daf3)
(k 7 10 0x39cef1d25bc5cf30ed4dde677879b3d3f8391327f0713f3fbcdce8b20e799d2658cb5b90727d2b16ef39fa5c48d3e12e1da8548a7e0e13f631962cc04f35b879cfca6ab23a50d799fdce3cc509ce27b0949ba44f57253a144dd2bacb2d9f1b076cfc4ca7e0e7788325e7790d42477a5f319289f41ca4cfc98a12ef28a98cbe9a771074fa5e7788391744ee33f4bcefa6a856ebb)))
(br 99
(br 132
(k 6 9 0xef0f61de7b888cf2ebcc262ef9289f47cef888ef1de46d134967ef3a6adc79841a4e2e7391b12650cdd3e2843b8f737236e76793513e5d13f2327695ade7e2dd2b27e3ee9)
(br 135
(k 5 7 0x11b08576c1c39d2d9a9daf30d677af64ac7bb183dace362cc7996b3dcc65b11)
(br 141
(k 7 12 0x771ec8fa644193f3f93e8513f1102ea1b2f47d3f3d92e67b9c53e222cc96a3f254456e17c7705f59a1aa71f64461a8342bb42b2b395825d652309eb3eb2930831deb2ed4888524c41a853ee929e4f83bbb65e0b39a8b35b93b769fc9f9f8a897496bb59ef3)
(k 6 10 0xbb3d9df111f61f677a449fb18ef5d8fb39c2f9333dbbe56b712641957445f613efbb18ef5dc1c4f99e41dde14959bb65e0bb35292ed0fe3bade7ef3))))
(k 6 10 0x1373f9eddf110a77fbcc1fe223fe4a3fe4624699a228fbfc3dbbe9a29aef3ce7eb722e2244c90b074f842c1d0e284f3109285313dc449910d3d9113ce629188783a154f0f)))))
(br 92
(br 91
(br 126
(k 7 13 0x40c7790d54b31f416cbe3b8fb1f2465567e830ff2ccaacfe120ce5d0ce65a4cac1fe9f9ad2ef30734990a20648d8e7b97cff41863c8c35996974f835c7cb3167090a33111f2cc6b289232cc46573d0ef2632f47cff499114c44ba471f6586b1cc67195061fc1ad969706749bdd3e23e7307349996970734987fcad96f779a24928f38f84fccf1fa4863a4d1f8c879ace22ed)
(br 99
(br 118
(k 3 4 0x125444a2c0c47e4af1)
(k 7 11 0x8fd3525077929074712d88a4a26259bde9b2b1def32422cd0992895c252341c97ace220cf48e3e59c9443a0e59c46ba0726734c4951335bc433de71b0ee1ac95499ce88c244ed2b398b34999642bde9a7523646e2206b20a15119092516691c461258c8fb4c738cf79c6c88a4b09166f7ae85d3ec42a234727e5b292122065999f2f16667c6d0a48d09a687b51c9f28e95ace4a21296cc47bc8c95ace233d))
(br 105
(k 6 11 0x53cbe7fc0442a0c97a7e47e8e39d3f0cb2fcbd1f95a032127e959073fe025b0f63b8b324b3110745d0a3ed2673d3c0eb494c459ca50b2f29a3a85d55525948f79ec7cbe29b21495292133d405fe91)
(br 123
(k 7 10 0x41a14cb10e418d62072b2073b3990a39cfb25c7f8be6723273498671fe830ef9d901a7a5d97210832cd0a19c2f9cd269125a277111f873739070594ba0f2123647e574d1feb349895965071f6b342898cad967f)
(k 7 12 0x8ba27011ce65a7e32c8991f9d9013ccb73f92a5c19725214e69088f99c8f9cd2219f3d3b48fbcc33e9f012d91f0576833b2c90b013fc6c9f921a38224cf3392f2111f2f8ef27aff2225f9892e47d2f3fd664959e5b0ff8491f969fe5616d949310b6cf25e8dace7a8527e2ce5e8f9fe21296d947367c952303)))))
(br 101
(k 6 10 0x31d0f0ff33bf41fa6720e7f87a06699033f50f4baac4fa368792e2230f25da61fc3f90f88a5dee25d8ee711f48e668d85d879473fe060a4c4d2e45c3caba7dfacf)
(br 121
(k 7 10 0x2253f0f13e8f85d2161e43dce08587a1c3b52e46d267367bc4598930bb84a77110baff4fbdc17622498ef25c0bb2197a1eb3738426525d12b84a3693679112771b24af176b1c4b8977f82e9dc19d9e4b9ee931de4b93f1144925277190a22e93f09fa5e3ecf33d2463a1e77c45dafd)
(k 7 11 0xc705b69a1eab21e63b3c4b8cf8da1e175a6e70405ded305d96ddf0302ca1dde1664bd75ff0f5590f0fe87a9c2dacc2ce1ed307543d66c773c445398e10797a467fa9c53e46c73381947777aec4b9138393d05da4bb5fe675593d3b476c3c24e7a768ed4f85d48cff0b689292ed8799d9efd0446067b41d4e3dcc714f0f41d6610394a02b310f7ebfc3c478cf463ca5018da4d9e85))))
(br 127
(br 93
(br 126
(k 6 9 0x91d153128a98a1c91a0e6916e448cb839f40cb3ec1d3e41c91a0e9520642acd0e53a2c798a73d834a1ca747841a1c8948cce3bc89293311258fc8d6f09087588894f9314bd1f2972b27a50c8d6ef7)
(br 132
(k 6 11 0x2ac2cd1e23c43aacf71115f88853906398fa29c733f883489ec398fe89a6adc2468cd35422cd0a225312ce22f3)
(k 7 12 0x24a8f41c20e0e4f91f11222b716ecb14e9282cd0e53a15e61668b34e2229c9f65c3c8689896687098913570b1216a30f43a3e4a21a47a1c113312cd0eb18899621c20e9a534fa29a83489ec3f90e895bc0c9092544485438a8a1487a3c3d8cb31a9c44a7de610a8726248d0a48c32c85479435b398fb210834287b50a456ef7)))
(br 91
(br 123
(k 7 10 0x10652d2523283254d665bcc358b31f4fe24c8532e4301042a4b093687d24b093f87d073a4bcd2505d398cb3ed36422b6849cc659f5fb2b1060da832cc965248fcf4a11f48312924c5959c94738fa509072b404f691)
(br 105
(k 4 7 0x5263e8494990884ace4a9120e4ee4a2669b01)
(k 7 11 0x55acc9f14d98a4a8fbcc0fa67425428f90988cac424b64988496de697059cecb612e3facc835594d4a447e9a7d1298ca3f3d1d24256641c94f615bb6a8a7325c1cd1256531514be2b2a296cb27910aa68912628c9cdfb3f2b6a5a922447d2269a29c832644492a43d368a5949e9f4ada7b312628cd14989223ed35fa67048d94b62e9312cce626311b6c265703)))
(k 7 11 0xf343c4c498c3dfb03043e628f29ccf8190f6984acf390a1e7ecc5eecb1221cf0780847c9411eab43c4488b9e1e3a4929d32b08729e5e46525425d29107b2ac589568f9294522cd388858c95d30f8190f10f47c940fb5b87c444590112f45c3e22e72224288b4cbcdee10392a3ecf3dc4388f4b94e7bcac1f5eef314125eaccc6064ac9baae2233c1750eaba4c3dfab3)))
(br 132
(br 91
(br 57
(br 121
(k 6 9 0x9f9188395bdc4491342e62e728a256834dc44c944bc4cff3f10b63a7e4492eef2160ee47d2636cf)
(k 7 11 0x285fb1923644dfa77d146787d778bf0310347a7e4ed0b77885cc5234fcefaaa0c7791b9f91b678e941839c7ba14ea5f599131fcef5087f0e97397c81b3c7ebbcfa910c7494e93f61646c63c2e464ba7c6391f81885cfc2cc894bc7dfa106fd167257b903207113f49295f4ed655c5fb3f77cac77942478fd4fc8f9df4d449253f4f747e46bb))
(br 67
(k 7 13 0x34c5396631cd33ba446783f512671d6923bcb333e672b12548d4d8faec7b8f78f9172be8ba76f7162525fb1f03392f2b81a4a888c73ddfaef9884790331dde8fd1c3be2e8fd548faee9a44d0326efb42d2b67dd44adee1ad9e25c67b1ddef3)
(br 72
(k 7 13 0x1eeef4fc4943bd363e9f8f724a7ecfdde7b23eb30671de7b1fd4219c7f5392d3bcfa41d3c0fe7b1f4772ce6e23e779294e4187720c8198e7b0ee3dcfc9777cec499063b91f3bcf64b8338f63fa847d1033d9dd9f130fd77a9e9187ecc4e99f94f27f553a69a28c3aa4d4e31c9f18f233b88fc95510f6428ef3d0f792ca4738937b8cf4fdd2755994d1dc7e96cfa5f)
(k 6 10 0xb31ec96a2273d3c4fcec5da9a1d4bb9f8753cd2e9520c5d9463f45b02dcee9ac73d82dced2e67bbc7b8776392e1471112d749fa5b9593e16d065f1763f8e73cd460d641d34e96385d9ddfb13))))
(br 99
(k 7 13 0x3b9250f6fd3a423d0e39bcc74c0e8e17621e1e7719c3bbcc3bba44965a21cee8f9184a9ec2551ef31664788f8192a8788827f2347bcd26b129a29224e330b44d1b14d3d975e614641966fb166439ee2228cb31334fe324fe3efb46c87883308933a9edd2e70ba12b43a3e4a12d51c4d23494928e6930fa1f62623ce61f4772850e5d798438e67713d2ea466924dfa27c438e63948c3997446e2639a4dd2cf)
(k 6 11 0x1fb47067438fb0f3cc3f4e922f1122287879563dde643c489114b61ee911187bcdce21448a1f2521ee912387bf443bcd9eb311e2230f28cfd438ef55843a24a70fd4793e21e1ef73bde6bb)))
(br 99
(k 7 9 0x14687091a7de24c47d7e8772852d32e1ef31e65199613ecb4bb9c41877cc4d647d7641c49976770be77a0d2232c65c1c2363b738d61e66b65a5cfab71e61add22de0616e519f5fa174b728c518a12b2e949a4636cf)
(br 93
(k 6 10 0x3cc41c7755833bf5e6ef087448fd044d461ef31113e87e9f542ed83a7c819410cf311de7b25b077e881cbc1ee071f4384392f21b3fa691f6993147dfa7707b9b92f27c7fa69faa11de3fc0d22b7)
(k 7 12 0x20665cc4519f5facf1454c5461432d20f4b03b9427b96ccc3b9424bcfc73a1a8f89f9ed0750c6d2228d330a309f83c6d4213e97659f4998cfb18ab4ac95a8c97968ab0ef50a8c979f96723283a851f8da45fa4bc27d467d1ce47cee91698fd23e7799e8706734e8a19dde1ed9e4bc519faef33cfb2b26221a772167e0f72f12e3dcfcfe0fa7b8f84bd8dde1427b0978fc6cab67a4606b7)))))))
(br 118
(br 97
(br 126
(br 66
(k 6 8 0xf314f0f18e292cf7986919e7d4f89ec44538d749879e441d0f578af20ebb5b911525de2ed0f53a843a4879ed4e454508fb3f5b92322a91cbd0f1d27dcfd8e25ae94647dd260e83)
(br 62
(k 7 11 0x2bc4590f4d8672dc88c8c338e2cf117074f9e43bd0e21e0e1debb3b90719d5eab0b721ec741e5a888b731d5e831074f844e83075788399c439edde20ebb5ba8453e46899078da3e2770747eaa27f1f7991f23eff9588991b5792b0d3131363dd3e5b4123e95c461e97)
(k 7 11 0x20c3da1c25cafa0a44498a0c1d162bca0c3d0e5d12f4ac9fc7e9244c83a7f1b4ae822369714e638cf43d2e43c8b439ec3c8fb4b91329cef5099cd22bccf2ac3b88dc7ce29724241cff2bd0f27aa727eefa0a8522750af7d8b71ed423ccbb20eb231c4395e21e7b53a84831e6973488312e69106b7175722ac4394e1ed6ea10ba5babc485598fa5a43ca7c7e3657a5d2295)))
(br 120
(k 7 11 0x1cf3f31d0f23663a1ecf19e46c694f91b31e02879c44352e1233f4cd3e8789f9dc7d6392d0fa3a9372ea859ef3048c6c5dc4e5e1433f46caca8a1dd22af8391b73adc0ee53827eaf599bb3c1fc53b3e56e78d8af33c639164cc918da7e0e31c86a36cf7984493e67d5c33eaea719ee719ef30e7525168dc1e1e85)
(br 99
(k 7 11 0x5da56851f65992eb710633c43549348ef3f4bbcc14faa8fb42a0e0e12a3ea5c22355839f6835b83ea5c8387da2a0dd31511f2cd0a2ee0e4443ecb5e70f1261d33b418aa9e73b0e31f4b8e9738578e973a0c5b8693887574a5cfa2ecf325a2ed643d8b71ed2e41d3d2a0cf4d9262b2afa465f4f9e413e5f10f2ba9e7b3e94f27df627dd239d1186a0d0b1b)
(k 6 10 0xa18985090713778a17fadc509d22bcef1429f3e8ff3bd112dce91565d4a83ea848327d0b07087839113d8872868687b50a9c2869288c1d0b0f))))
(br 127
(br 126
(k 7 12 0xcf083818819f52eb713e1f52e878b125658d0606ab0a09f487b3d8a19e955c89f25d035b9e40c53da5c936796640ca127cf312e81cad6e504b32067d0fab955cfc255722c4851d5668b2060fab727d422ac4fa8516bb15633c58aae8e0b91d4ce2eaad3e24b4119e55d261e26ea4a0eb720c319072e8ea36aad76af)
(br 129
(k 7 10 0x2ec525a6b319e1ed562156225c434f6bb0754b9a62ed0fa8acd33250a8cde429e88f967219294d29b1f4346788521c911f69b219590d069a447da69ec1f66ea4c5576b722e2ac59c3c428dabb928bb02fc35664356f2b47e8ae9)
(k 7 9 0x1e4af0b357c9450bcca889f5095ee90ab10a50a7e0e1f4a12527d92f8ca92855bc545d8bb908af166e7878af0b159a14628af5984f89f2a922c547c864a47c8fd35252ec1f6669dc043e87d10b2f5dc556ed3)))
(br 137
(br 93
(k 7 10 0x29caf2c457a1c12d3d9f4ee162993a50757aac10a8890f3bb4c1f61ea13d8e92144bdde7d8a88a885879f43f52357aac3ea860e9f0772150d9788311542a8483a555e34c831153a8af3689b9d4853da852234c20cd3979de1df039f9ec9695f0707920dde34c8397c54fab7)
(br 91
(br 105
(k 6 9 0x4bc1b50627d1220d014aabc2161a7487712e958fa448f9ce4bd1f818e927f2b0c68592e3da7c53e9b0196873a7e2a7d)
(k 7 12 0xa120cab0854195627ccf142ef47e962e4559427d9fa8c4f89f5c87d419115049f137a0a45431b0911f54297041d1c50906b889720e8e9f8d88385956af1464b84bc7c4f4ba94a852223e7f2557247c39e9645485cfe3e7510620d2220e1635a155ef1106504e75584bc7ccf3d8af12f9ea8294a442bd0655839bf4f675a39150ce5267e8acbc559064b87d21c730fa6750bbc508930b27b4b87d55b3e5703))
(k 7 11 0x20615e7783dbf63eab0972adfacf4a8970ef2bdfaab1facf3eae427d0f1f60e0fa97818779f5fa122a30439a536499564bbf59e42c9327c83aaccf19e818ab33e1ee95791139c245ce972bc4b4f6578e90f71b73a7da6c5)))
(br 92
(br 58
(k 6 9 0x1de7399f0321e08349d16368ab1c2ee2a33cab878932ac33e8621eab8f9ede307088d161e126c733de2f31ce27e8a8a91f24a0b7638fb1c2ac9fc963eaf083578af1fe771b788a0a931551606b7)
(k 7 11 0x3f478bcc1e2f329efd4b9ec41cf3638f37881a52f1f2bd1919e418af4bc45fa9f20645491a3e5055996bc60e799072b31f465117eaac4ba2a0bb414460613f117eadc63873a8cfd55841c550311fa0bc4419e6fd5b835b1c7e9e6cf0af9291181aac8a88fc95e247c8fd24419e7117eade9e95))
(br 162
(br 66
(k 6 9 0x177372f8b777883add0613e67c3c67c6e027d0938d8e75989bc7ca5c3c53a024f9cf1b678fd46c5990f0f91cf412f43c3d4e43d1b808932dd070d)
(k 7 11 0x77a7cab1568f096a6f0f47d5620d0e20c8aa1e18e37374fba48dab288a4239c83aacbe25f0f46c8dc1e02991762ec177378d9f69f2f91b3ec7ec1d0647dde80adc679564bc9f12143d66e74c87ea22892370114d27e3eef2068389f39e3641d1597a0d6e75))
(k 7 12 0x7d399563586b85adc06d49b1d1e428a6a0e8db9d0b0aa564ea22afd3ed556e8315634c3eb9cc74c82b8ba7d11f55926419b4224a624cfb2f9d425c8373a174708363a0624a75789197e937254838ad556e9108d91b83adde3011075591b26f1521a1e27e90e8258c1d6ebb))))))
(br 98
(br 97
(br 126
(k 7 10 0x11115eff13e57926ef126cf09f116f3678af7f8ff116559771f779dc3899e2bdde4c4cf48c48e12524833be631187a1c27ce20e29f67850a969f95f2b7f9094c42ad5eff1331187a5c46d9e24d235792e24c559428b1f65088b55abc49a5d3e0ee50a7c22cbaaf5d93187c1c4f8af0eef33c8ff07b3b95f23098a64be36897a1cf711418ff2bc4fa1f114b8ff10e7b13e4397542f7)
(k 7 11 0x1fe6d17421e7483ec5532ab2853e213113cc4462a9977822c87263078a9755ebb19e4b97643ce243cba41c9a8a12eb3c3f91b43e6a46d0f2eb9de641c9682ec6d26cf0baaf07f236f32eb9dd2f10da0da835d8bb0974f911879c60e12e489dce72ec8891b445cf0f4c90d0839acb427e5a36c440f70d1b506772842cc3f9ee6a21c989fcba88b9de6f7))
(br 127
(br 126
(k 7 12 0x673de62bb12e26c1272b3393e1ac9b3aa5c91a628357ac48789b27e246067b0d633c3d2ecf21e4b8f3069a4c3c3bc0c979f89727c4acba4fa1c4ae2219e7b2c6067d24a5967e40cbe839674ad0e678bb43c87cfd3e69338959a49f2930f0ce43aec3aa1e4fa5e120b6b11a44ba7c34a3c26e8250467d94d24fccf55d475890725d3e6708f5da1e4ad0f2ee5e10c87a6e8241c894f9755eab)
(k 7 12 0x33cb110940d0f5597487a123499e6d2062e94d434b33dcbb13e4389143dced397a640d35599e55869374ac95d34fa2ec6795627ad34f88ba3cab9ed765d13234d5622e8f5d8bb26243e7ad34f9f62a26251e56ab0bb5593e679ec27c27e66ab9ed5608f99cad0f67cf613110993e9112e87d24457aeda70704f8339b562af84857ac44f43d92f513eaae06e91eef3))
(br 132
(br 103
(k 7 12 0x2853e5d0ba126a336c94a398e4acc777c449687513e5d3b89788831cf66d498339f4499b4878ab4f9755ee9142498fa49424c87368fac796bcc2bc7b45937498998939fd243dcdd3e4b491c3c23c873495f470f679a4cf20ee28cd20e285a475757a7c579474dc2929297523ababd164dc3d560579c4889267b3ad1c2bce248d4b15f1b8888d9d5269f24613f4988c3d2efd)
(br 85
(k 7 11 0x74923889237e83ec4488bf5123f52f0f04f9743e8bb0f7493f25ca39d4bb0e2224ba9f1492af31a39254c6470f7eabc1b52d25a4b88f0d24f90ea398851cdd178a9f6227988927c4fd1c5da1e772bc578a3cc61e8721e4fa5dfaef)
(k 7 13 0x3bc91bdc3db1c1de8724e4a106f70faef10f0f044896a62f73bcf6d33ea7e2243c42e1eaf0a3a468724cda27d233eb1dd21269692d3eb1de63dc4f833cfd2627d5d23e46af1261e64f927310e23d91f2341923126734bb1dfab1)))
(br 137
(br 103
(k 6 9 0x2ba96ba474c544d83aa45271b09151c0c10e639a4af4d9261370f15e9f5588dabc4f91b48a4d2efd)
(k 7 11 0x1429f31c13196bf47d6384b53e87ba43889333bf55eb110387851cf325b0734bc441cd2fd4f869a7c88a5c28dfa41c45a5afd8790f69a1dde43c4544fc1ca0a630f2eba42c4e224d113388719c44a7c9b2ebf55eab1e6131879f5d23a60616227cbae95791107d5790f5592d4fba44452e4fa65a611546cfa9f09136a4cf305d8aa658ee7))
(br 87
(k 7 12 0xe90f18385dc55d248488cad230d227eb31f177077eaac7b8f7479d22468327dfab105f1b487a4a779755643d621261d53e670774dd258f9de52557147b1aae9b87974cf055c449333ac5fa1153f49e9fb0f55855bf53e5d036a0e064b61e20c7d7eac5d331)
(k 6 10 0x99444fd8793ef7096ba44fbf61eab22227deef328e0be5d8784fbdd0325b0f888d323ef11070305f2e9115ae5b0f74887bdde6e70a321ee90ea3e90f2ebcde21d50b09fcdcf2f30792ec3dfacf))))))
(br 74
(br 126
(br 97
(br 58
(k 7 15 0x15eff1075792b46d1f4848fc3d8e3fd2f4f1267f9cc2be5629caf5d8bb4ae4323246465497fbdc6787fc1c95c8ccf5792ecb086438f610e8b2bd564192323eff2dd2e7d0af55891a1ca72bc21dee21d5eb75087b95eff2dd2e911fe8f85389347d8e7b2de7e21e95a3eff196b74b857bdcff28a2bcc72deab1f23e65c3e4709)
(k 7 11 0x32c849e65dadc21ccf5597433c97659a45592e12e57adc91b1c8da46f7418c729c53c8c1a5113d996970cb4bb3e1e3dc43d1f88c8d773d14e3bd0731cf711b2bd8f2b0cba08c73de230f4191f22c2de463ec691f4baaf1211f46950906f75d88fd2429c87508872bd565d48c5421e1e5d95e1ecf34b857adc1ee7ec741c29f418394f7b863cfe12fb18e839fe84ba47b923638f72bd6e2dcaf839f506b1))
(br 88
(k 7 11 0x246bb0d20c62fadcfa83083a228cadc4ae332341883b2c4ae332355d14438cf8c89734a3e20cbb43ccf748af15eb71235788799d9eab3ec4c479964fcf75b92341d5e19e8b19643d9e6703a9dca399d9eaf558339a52eff0f73be9a2de7e32caf0be7f95eb70be5793f4788f87b1e46176ef246af558799cc20c7557add2f09)
(br 91
(k 7 11 0xab2852d0ab2e87b0ceab20c973a9f45045d508ab25d598fa441132b123031153eaeec62467e2827d13d50a45eeff11248d3f14248d3f2d8cb4bddcea28cc785c248aa8a2ec559d4fa1567548848c548913b7d89733cc73e9d68256491147918759fc2616af11f3ee5e4bcfb419e6156913ccbab9)
(k 7 11 0x425de11684a1dfe22a48d16691762ecba43bbc975c83fe2a1323acbc23f578a9a6461dd12bb10f20e2a1dd1248d0725c5052e7d424eacb57aac3a8ab2441ad1f12e7d659d55e0973d833975570f1264bbcd72cf))))
(br 62
(br 103
(k 5 7 0xa30f343b0c791231d636971115c8b74462614d95adc2ae5295b2dff0307565972f1)
(br 91
(br 75
(k 6 8 0x30d091138d94d848cb39da61ec8496ccb81d142574f47cff1d8a0d34b8cf67f150c357909658d31cf09282f7a6a235d)
(br 61
(k 7 11 0x10950956571ee55894c24ff2da4501226849157f9a640cff29b0955aec2851f9f8e94454d8487f96c2dc7c534b7098188dcfd0920d8e7b91503389f4d73997451ce65d7447e122b34d7f96da6750857ba0663884904b647d133fda6b1)
(k 7 11 0x34c991e4266566995e47cff1fe44d5f2f5daac31cff44d3283074a0d8e222837b87f93f3fd0a57a0cab5d8b169c8c698634fd063fc69956bb3cd326d0ba6583aa842ba0d8e202af44c5dc5453ce74055e196bb405ff2116280cb5a61412c5073b05f41b0def07)))
(k 7 12 0x7faecaf10625cea25e1e32d0742415ecb2030769d3481c457210920e5d22684c44eeef1d279a0e40c45e2b1141d1eff115889d248c4550f4865ea09760eaf5daac10721dfebb2bc57b1d0621cc720e91abc83bfda61cf0911e819a6ff20eaf55ac47784393274c542e88787c1d5e45420d331b1061c52f0712ef31623a8ba91a2ae96385da6443a8431cf683a467f87f88a0c388ff7999688a5deec3)))
(br 54
(br 97
(k 7 10 0xe932c48adc3fd9648d6e74cad0f1d25783dc45de15f1141dfe3a4fb247452456e15e77c44ff87aec5356e888a2aec917483c95e96c461e3a479907112dc5d1017d9d3238d888a9ab712257656e90efa6bce12c70a1bce5a20c79a22a1176fbb6883c8cff2dd2243cb732c88a9a25c6b92bce12f7)
(br 132
(k 6 9 0x79b1c7faac21c9348dd221de653457c8d96b1162798e929ae742c88835c2e9a3a5074713f8592358cad5e0f67397416e4a23d1fa68e522b7)
(br 127
(k 6 8 0x43ccf10f699eeb10ba0afa6d16562425d698f30f6917badc1e6870d22ea3d5624683abd623ec81a2a550af8a94d81d147ba456ebb)
(k 7 10 0x65ac483996ab1623a83b95cb15d85b21ca69d522b712626451e9a88b2d56445ce41ce932d9e504c71d273b4c2c5121d597035bd14126c7739560738d31b49b1d9e34c43d0343911579545da1e79c7c34d032470fa2ba562176f140cd32063a6565dabc1ecba1ce79d2469d0478a068dca63e74a456f13))))
(br 46
(br 97
(k 6 10 0x5ba450f0e93ccb78485ba84fb3a45b8af74a448d9d25bc262abb15e2374d1227d9d31533dce0eeb71092462ae919ef350b1c47de63ecca2dd0743c2dcf6bb3cd42f7)
(br 103
(k 4 5 0x1d221d42c73fc819e240d56b9)
(br 91
(k 7 11 0x40cf7202d3206206e969c4c3a97634cc73ce17091562ae1673873cfd150a19fcf45594273d34f607b698d355c7c3da86260f68a9159ec0cf70b67d91ed37fa448494d48d152170995897a836d565095d88a9074550eab48abc9183da4448cd67dc065a11f73c241fe3ef70f60f6678f90135b4e9ab9)
(k 6 9 0x11f69d353f1a7075c85c9ed8ee7041e2a877f8f31e651a0eef0d383a1d720ee1dd96891d265c543c448c557687c1d5eab))))
(k 6 9 0x87976af172cf0f642ce7959e65d92f39d0b1ce426172b2ed5eb71ee3dde61d2b75d923097a1c461ec319e3a441cec40ca1c3e2220c83aec67c3dd345196889d3095787b212fb18e6b0c784ba586b1)))))
(br 88
(br 65
(k 6 12 0x22298adc1cd6f0912341c7d3ed313a53e4993f0c7235babc7b8a79183de632f888f710774b1d263ec7d4c56ec313d41d1e48d073e88b4fcaf247097490343cbb077446daf72aea9abe62ff)
(k 7 11 0xc33fc2dd23a29860af919f62620657d15ff190a767857d568a187232cc7fb3cfb1114e2dc31d0f55d969f3e8f314f0f618b4bcd3f40c4aedaf70cbb88b329ccbb4c3dfe196448ee9f222259577fc3d5f311de7b891dc5fe618f71ef2305fb8cfd6e3fd662aa28e62f323651a7c3daae7f93153c3d9e43c5b97c5bcfc27e679585f32d3e32e1f230a7878cb4fb3d5f09))
(br 97
(br 58
(k 6 9 0x67c6c31d3646d4f0f0be17d4e21ca710ef731d367912356e1224531b89233fcb728a843dc639acfb34863cfc8b2bcf7988a72dc43e6224aff43cfb9f8fb91bde1283)
(k 7 12 0x10f093338fb06597cae3dd4f2311b53b3d3e10e5f1eccf19e4c9ac67966a7879e42eca2a10ff5b8ff7b8ff0bb7fadc91b1c7fbdcbe16e7ba4c6394e6936849b1cb73da0c20e8b8785398f2b16e9a90b98a469f0ce4d55e45c3c489764fbecca2dca715e4394f0f13608b899de6595cfa1a54e9f3c84f9767d2443d967314442dd454c57651508a741cc72927da62f72643a4fbb6849b1cb7a28f7989450715))
(k 7 12 0x2cc26d1263a7c24d721727b15e9f15e510af4f9a4ca2247fa2a87172f318e9f21227e621498992f98a6d8e21ca717c53c2566753cb3c0fa489497f85b98c56e215e3ca26b24fcf73ccbb1769f0a14f97641913091e65da1c284894f84fa857641abca215f234c4b32624c5fe8315e20d2220cfb154c89f976284837bbfc41abc5147f5090b27d06216a14384fa16a120d5f0905d50a44eab7)))))))))
(br 120
(br 87
(br 82
(br 91
(br 133
(k 7 12 0xe6c71464bc28e6f1b4a6aa83081359066384a9ac8a95797a52833f838a148fa1a810ba28889a628fd8e5a8951a7c9fa92a084b20c3b989314a6b228c77aae86504f94a484d1e5a9106b8fa469684a50691252c72585b1cc6b0b63993f31cd72930ab44ca53010ef4dc4898e3bcfd3284a360ef4fd56911dea3a188fa6f5d12948cfdd31d)
(br 141
(k 7 14 0x1cc4f89f6b9ac8306f808a7a766b4f9ae419328486b096833888095a4f942730ee839b9fc249f22b51d84901475325b0508ecde3b83bcdcc60ba869867f25e772d85a4f94a6da4b1f2449dd06910e76b89135c9ba0e0625e830b6911062db5cee3e48ec244367620c961492487b4d35a253ea3)
(br 85
(k 6 10 0x41c6bc4c489af1f12248daef924a81844cb626e728625238a457a2021ddae893e65a35c80a461b2f059e8b2fb1a969fa462874728b3f09144cbe063a4929fc44a8c1d52a449415855938a463f1d)
(br 157
(k 7 12 0x212e7929250de51d0e3b030a2946894f8a33a5cf0723a1c5a61129f51c7c89a46264429c4891844b62627e3e919238e9268a1073de9a9f20c41d3ee73f909638711ce97d34204894fc7c4fbdc4fc1d466b24639c1dd22c3838ed1d2d70aead28674c763e5b)
(k 6 9 0x494a6a4a9491d30c44b9e5b131ae7c824ba44084944d1d3e4963b1f1258389f8f8c78ecbc2b4d74749f24c8c3a47cc960e4bd1d8f8f91f2d7476465b)))))
(br 116
(k 7 12 0x11f1af1b12b46d3e46dae28d0f35c94a46867121e8d855a5e4f99f292368989f8f92f39cab87d457a0919b88b73c6d867f34c244a38e92b475ce8784752337257570a4c552948c1d8623e87d446793741d4620eae87ca57b0b033c924dd469f089d747b0f3e88da268302a9a6630f5e8e711573a455ac5)
(br 141
(br 81
(k 6 9 0x993e51f50c67acc2f53e50dce679c473b4c27e0e8e9074dd670b1074987ccecd74253e26e2db5d9ec5)
(k 7 12 0x21e7d2f47f1ced720284a3a149a3a4484c3c48c1e1642c710896bb150973812ce30f61a3c43e162767f4f90b678978b34fa172910648be57a20c2b2a4a530785a44599294bce285c3c29cde12c77419fd868512f475263153e859073dd8639e120967126e1fe0f0b0b63fb15f2ad21620248a3a9323b0b0ad246828eb9d7a26a739fd8699))
(br 131
(br 133
(k 6 10 0x2b67f3148c2bb414a8a8ab6931f086a8e911469fac858d469f24501448a8ab5f32d09f245124cc5418e5190a9f25a91b1a0258c51aa75713e37cfd5b29)
(br 85
(k 5 10 0x24a5b6bd5d0f47c7cd2c69929778448d2d762a8c990bd8084928dae2db2943494af61e71)
(k 7 13 0x7125a8fa47591ce1db4959a2491a5e73a644968e18b2573a5e1674524646f91f24d4c797869678d71fc7cb15ce5b0d27c8c34c92f33ce73f863a1ea2b0dde14b43ea6a31f2ad62a2cbc9f29482a943248c271246efa28ad39c9f3f8ef315221bd8e2a262a7d4652c62a44388ef5ed14a18fe62a8c4fb1c9635c56a026b9c4349f243915739fc948e76b8498fef956b14b73b)))
(br 146
(k 7 12 0x14324cc30c51c5870907162be473a1e21c80b9c328e293639133dc55bbc15b69a1c3d869905b1f2c74980c5b792e77034ac80a870f73895bbc59c3d8612bab9aec543d568f1de1c5a643d2b4ec43d9e7f34d6613e8942469126f90d24be2684cb58aa3)
(br 151
(k 7 12 0x9da573710f4351f35e6a1ef29a19c41af3b2ae26d313e20c9f949f2226f963c2c87915858bd9b89f2467626e38c7d0f6b93721cd731e26c511f4c69647e763dcc3a18c7698911258a43ca31475731e1616c713141ac5b28d8f0b7cab48ea1e8085b129489c4405ee87b0e8621ec32f66a18f1f0b65594713698c312b4069a569da44d0186b1e1699)
(k 6 10 0x11d1459dc7d232463bdeec30a5a44a355ddf0b11f9da4610f404d62dcadce1ac5b2cd538592b48d86990e71170f3dd8709)))))))
(br 94
(br 131
(br 72
(br 148
(k 6 10 0x1c4ad0ab2767f20cba11e59d3d4338943286bb0e2ab42c8aceeee4321628a7155c7c53e1669a14388ab5b9a62b49fced8a6f)
(k 7 13 0xfd2144283be2a832e87137dac90a034748c2e8d34284d40496b14e218667bb4c57ed645b93e485ce4dd661c59e29685c843895b230d33f50b2dccf26c7c54ccfb58cf5bc56927925e2865bc551f48e8a04da29c537406420fa3bcdd133be62992164bd2314fa0cb41564591e9f21a19211ce85cb5235993b157451568ad263e4ec8b1db0b21642d163f5574743e62b9083216620ab85c7c98c8ecaf9))
(br 76
(k 6 8 0x77b9c61c6c30dfa30e868b236859161f43e9e41be525535a7c1fc7e8fe799885b4eca1a2e8aad0acc8e6a1dca394845d3e4301145918fd9d8794f82d9fc795b816cfa3ccd586bb)
(br 66
(k 7 11 0x749f2ad404519261fcb722afd3bd5a45477ca53e524b927f2980cec7393e1dafd61c6c404d2618979ce61c3c38a7d019a84f9a45cc55fa8b034ca6aa525290f25ccc55a1a49aae6023a4f913b259da690d3310d241ca53f0b)
(k 7 12 0x42d0e37c04931de28e169f08fa4cc22e494d6421c9322d732f1fc22d734538839d0b51a2c8f1da3f8c29f3cab42e9fa147315684b55ae7ac8389faa32d2aca3e8f34889924710379f492ad948fd25e46dce27f3185ab4bb43dd2810fe27cab42cfa8f843e5f410fa629d32d0e937ca62609faec6d1f09f918bb27e3735173152b22e6c274cb42ecad2d8713f87d51ca6761d2610f25cc5474ca68a95))))
(br 116
(k 6 8 0x73c2c73c4c558815ba1628c930fa9f9bc7c5589b738991f4852d697a06170f11d858206630b26295b9e1eb314b4f8fd2de3a13e95cc51d8591d8d89592c5194e4dcc4958a19be3a9513651a061ecf)
(br 126
(br 103
(k 5 6 0x4750b46c8788116e9185cc44f9025151d4a898c2d1b1368d9bd231f)
(br 124
(k 6 8 0x11b3153110b130a9a4e2a10b318988f3153191bbc89a7696837a54a8956712b2912a2798e8852441355a629e6631f)
(br 89
(k 5 9 0x2630b30c98c8c27e9221691a449327e6e51428e628e923a2cdd3212643a649127d731f)
(k 7 10 0x911da851225193e7909176ae42ed0b8fa1e2688593f1f76a648f98a3143598a5f3c8a2de5311598f90f9897d3212d8fd948fa62ed5cc8c5592a43c9f42830ccf6b4889327c4ed3eb713e5b97cf22275128a23e958ede49b8b74742fcde3e77d5442cbe53a26135df314c931246ef1565bc7caa90f988b78f97c4c92a2469f0ce9310b46d3eb73c9457315))))
(br 141
(k 7 11 0x1ee851e489a3a47d2bb4a647b8ad0fe9f5bae427d597b85269e1c6b33d87c8c246268e92b0912b4fa62cddee1f4c51324798b2b2a30d0fa62cddce24d0b2dc2456e6f8fbe4244389729ba7e7627d0b14ec387842932c37bacc4895924ce2474915b8a714e4053d5cd3d0acf)
(br 151
(br 124
(k 6 10 0x10b11f42d3e950de42d3e851a685a4437a4627cbba89a685a649188e9c6a262a16ad08e98411f458e9c52a474ad3c88e9ac9b42cbb4c89b2630b42838a6c38aac8fa26bb22698c2d22b7)
(br 103
(k 4 7 0x4ac49a3a7131454cd29b26e53c2c24616b7)
(br 138
(k 7 12 0x7d5690a1c485122308e2ad2dc87290fa488913890a42c4d9a6859455a42c4fc7c569456eb910f3de869a96e3dd1348d430a75da033542c80adcb616e9544da610a930f248c932dd447b8bb8fcd42d8795dadc2dcb70b2f8e72469f05dd15ef4321e809760b95a6c71f4c53f3534c56a02204795dadc4c53e87c2ca299)
(k 6 8 0x2441725d48adc3c8b742d72ad1728512644d0fa8a6a5b89114f210bb0f85a642eca24b42de8a5156834e8a5123e28a9528add720932da6c5dadc98c2c98a1e28779a290b90931b49453323))))
(k 6 9 0x4750b23b2313685b3c8ea8a1ef454c9455c9232dd0b2165b931475454c8b742d72518a8a292485b9c30ce2f70f7808915166e990e7ac8a2a64a39b8a3a49e566ad))))))
(br 86
(br 91
(br 124
(k 7 11 0x1fc3fa644b448d1398bf447d0b848f67a8121235d7235c952d98e0c547e966b8f4fe710a112eb9ab832cdf3d408a28524697a5a8e885b1c8dbf4960c59292d97b1c32e264be175708fc4d236595927f3185bf67a790bb42e7ea5a5a2168dcdcaacbe2a2268fa4697a6c24697974de3caec55d6397c2e7a1c49e9765291)
(br 75
(k 6 9 0x48ae4790e24286315c8db9c35a7cf2510838e7a1d151d248a2aae498486b184a29fb3d3c9d4438ea48831cf4f299)
(br 131
(k 7 10 0xd69fac9e499244249d2515322435924296d14f2264455d294975224b08174838a45336928a48863a3c911c9593c8a598c9f25ec705b9d9776727685cfdd26111f35d2a0b67f1cd320ca7f20d3e13f1f28a2fd2d26b9)
(br 138
(k 7 10 0x46c9f23e91a16c71332123e32d4b91bbc1230b7497220440ba448a646bae69b3f0c2488910c2750ef85a868184885a449da264fe16817484f9d57227e914c90c3c8e9264b390b9f93e79988991438fa46899e68a1364f9e57251)
(k 7 10 0x18e4f89f9093b9fc7c0cbaba7cc286a7f1327e27efd7693f97c2c85830a04851e536214814985c974811022eca5221e5330312231c914fe121225d1573f6b2a4a04f2244429d5721e43ca453212a77d14a289526c0d73d7ea7eb2792641d5264b5454a8794fae4a323)))))
(br 97
(k 7 12 0x1460e59a4ca28eb233b43888f24cc2488e417ceb091ce1225d83ba451477974eda486fac885a3c3bd0b3aa7cbe42cc51ee7f59843a3c979237e9de9f289e40de9f1fa93388c71de83bf4f241cfd1072ebbd221ee932362ea4446cba793fbe41e90b978fe2168dacd07ac8ef42c46dee85d2d2613d97c2c8385b22d8efd0cb29bbe4699)
(br 115
(k 7 11 0xa5be4b31670f1732b136628c5878b385ba444d254b53b2968b6292985c1c20f0f1fd8b1b08387d7cc4ca5cc4924892b5144ae864261691598971def9217070faa1c6d7293125818d38389b8783b62a918590b226f922697c5440e4ab36392b25ea2c7469937250de4dc6d7299)
(br 118
(k 7 9 0x31da654dfb231fa176fd43cbc90a7a489722969fc1ca38b99786f8391565b1e630b18a47d0b4c8a9a5efd1414c60f0b5ca4c629a641c42e0ecb10b83d64f226c2fc2c46cfab310b12ed38f90b83b2d3248c328f2fd22a2c70798c2d729f)
(k 7 11 0x41e9695a36c52568dbf431ea246dfa06f899f58b2f1022e897b1d367788da3e8123f3d1271527a757e84bd064b9c48162cec3f68e2b33720cc52e6ae0e23c8fe7ed048fa5a9497357839372528a9bc5c88198cbd8f0b05cd5dfa26ccb115859fa753158f23)))))
(br 98
(br 72
(k 7 10 0x20ea3052d0ba99a5469f126479d2e712d34883d65fa1de34c8c92bb51e41dd2c3097a36d756456636677e8fd205d209b2d3f48fa1e8dbb546cf25210baca6dfa42c41e768993185bf5d2112fd3a8cf22492ca5dab7)
(br 80
(k 6 8 0x1de174ed87b0c2ea0e43c8335d9ea321a225da12f6bb3c51be498a4251a24bab712e262ab262b74485b9542acf44ad0b33923abcc5f2fd)
(br 74
(k 7 13 0x2467caac1f29f16d6ba1eab33ce22accf9687976c1c0faf94f82e8d307558ab1a59ea312527c83aec838f992c4c3c9127cb5eda1e6b24b612b722a839ce67873c540f53f0733e5ae91ae09219caaf94f90726c44a1f1f2467c8771f28725e3e2ee0f3b107348717c912d7558a09f25d93e24296a24f96b9556e43c55ab31f2b24bc6d9efd)
(br 62
(k 5 8 0x2ac2ed0f98bbc678d7558933b4559753ea30a34f88fa76ef44d564dd9efd21e27e0e9ba26e9)
(k 7 11 0xc31da2ecd7839d220f3b35dfaab1da7ea7c26efd5d8ed3f53e2425d3f5aeb707f4f892aad1e748cf2aced518a8a8276a7c8fa0e899136baaccf7e9a47494628cb7868b71d25b8b751d34ba0d727caab728dda35c519da9f11e494ef3a9432eaac519564da16cf0d72ec9b27caa47d0b2e92f27c9fc2ceab77ecc509)))))
(br 74
(br 91
(br 142
(k 7 12 0x23e914844cd148fbf48fa16e911f929d21d5fa97126b3a7e4bce9a593fa189fcbc9da7efd28a4dd29a5a7ee9899374fe162444ca8cfd8dc54389fa4484fe871f4961234c9149450d225d5c9434fcacbf46593649b1d214cc8c26e8f87fa1ab2612457242d1b9490b748891899790b40e868da4ab93ab3c206a32465e14648d2e4a44c9fc7dfa1558a85d30cde36f9)
(br 126
(k 6 9 0x65a164da7c91a166b0bb91d148391f41c8997883a46164fd0748c83a3f154fcec22a9f5c94225e89455d222a2ee469f42e3f1327e83a06454893e6262e4a0c1c5cb3c9da5ea0a2636d7)
(br 118
(k 6 8 0x42c4bcd71b2831f2368f848c7e7e8a94183cec839075088aa7cb0a52918fc4c2e62a9fa261731533e362447396c2dd060ed7)
(br 150
(k 7 13 0x1af251433c976928797490a173012ec4550748ec2928b942442ca63e9f071585129190746d3ed71ae5d91541d3ee91e944748e9ac8f93a52227c74aee128124a748f948d072131f284e94f83f955095d9292847ca3c8aa0e67ba441e7684d0d221d2848e948c5497b3c9789b4fc8c94891749730712392be5ae5d)
(k 6 8 0x48c73c6c7c932a112f8a99e91d0c204f9488993e5771f24a8da46d7039d0b28c262a35d9e4952f28c2ee2620e17570d792a45f25d)))))
(br 103
(k 6 9 0x21638c1ca323e8eba448d1d3c9d206917556675cbf495a425552b3f88fa469f7e826cfa691d491bf68a3f50f0fd8f85d3a4fd9bd641d31f7ed1c448fd5cc8e3acb)
(br 85
(k 7 12 0x24683b4c6b89f3b60e9913f47d0769ba4256a1c3c4cc7e2a4ee0e23e83a664623f237c86926512fd02ec1da615469a172f0fb074c847e4667246519a41da9f0ce83c8cfa44a642260e5d7eae48a89ad5cabbf5f24749b242d30818e93e1e4eafd4b88fa56476471511f7eaaef910291a5dde1433bc54474fd91a5e1e16d211c496c2c96bbc4eeaaa3bf4d31de7ec3e0ecb)
(k 7 11 0xa323a51c9496a3b1b41c85a460fa50cb60e52d574b51d8fb2c89a46176859d60e474bb1128a92eb98f9aefd21e8385cc3cbb1a70135e4640616203072463f60ed7498cb26c65a36fd20f0b14626cbb7e91525d963f50b83c4c8db5d3eed04d9a7137484fa8c27c853e9af0712546df2236909f4d783a6572e7))))
(br 118
(br 92
(k 7 12 0x27c27c921af1b0bb1f0cf226072548adc4fa5e738e7a184f9566a27d6e0ab3545483a7e8acc616990ab51887c553243d1b13ecb24632e3e8da666a24c979154b60e9f13ecb1661566a25e9fa7c4be7e919890f8aa6616048c7c8a85aac93055c7d23a986bc6cbb97898a46169921e0ba22aaccb8f8bb32e262ec1a571abb2e4647d3741c9fcc6164b45992e67cf5358da7dfa7d)
(br 76
(k 7 12 0x49da433a025511f13f2983d64918bb9793b22cbb8396e41d1f48d9745226838b742cbe4ba447e936859760ef135b8ab2dc9f42d973113e4d98e4059627d6613ecb20e8daccd217c9713e41dce85acd228521e35ce78da0e42d2f41c739368da16b32469793ebb9b843cbc9f8990b4bd078090b404bb090a3691cd50b34c54e6b158f87f22b0b83a7d967d)
(k 6 7 0x5d8493f53ecb03fb3d961e448a256e20e98d25fa750fe5b8b71865ba5c4d96ecf3c8c31fa65a7c94add1285)))
(k 6 9 0x2cc4093d2ea844486b975f21369f2448db5d321744d92f8da16911328db5d72b71d241cef7c89748c77cac358ba2cc970f4cb0c4989326cba35cd2cf)))))))
(br 93
(br 94
(br 97
(k 7 10 0x26411a79568988f3350f3234ca9c22a97a7d3248d5b1710146823e468d538fd3147e9354ca353f070f929de611a4da7c3c92fa2a9d3220e3165e8756bdc5646f4bd5a265153e5fa27c9123c9911e5d11a4ccd60eef)
(br 137
(k 7 11 0x2628acdc4c8997e9d2871db171234c8917e8749f58b0725e41d1a0f64ccc52341dfa4bcf31332345d36a70ba5689f4c9151ecf97e87b2b2264fa9f83bbc1b5063bd3f1463a4db2f40830be44c9b51a524992b2a4a5e9ebe498a0e57d17a482e93f2f948834c88fd65177cd8c948834c83160f593ccdd2241c8ba2a7c8ab48eaf1f05f13e661d24fb192322ef9abcbd0eb7)
(k 7 11 0x3a4f332d1715a4c8992b62ea725e8bbbc4091a3089797cb1be52247c264cbb1cbcdab709b21d32749377ea2e1234cd0c4cbf4e915a4bd33171d21b5234c88da662e9b5384fcbc7cbf49b778993e44c9437cc5c1852b1f1023a4f93083388d9fa64da9b0479b45f4c84fcbd1b9491747c1ce86ef7ca456f1d)))
(br 97
(br 80
(k 7 12 0x1073f43cadc639ae0de4bd0f1d6929bb5d3622c831072ea3c6f7789f9214ddde7b0da9787b41dde830a2c1dde8f5bab44b9597785d798d71def97e88b568d745c7e93583bbd1e4bd071337c914a695a7e9d41b5064c509449756ec51fa7996e94877add3216e77ca48792309264f623c7b9de6746cf321298a4223d3f4bcef36add120899fa6723e92692922ea243bcb32925248cb736a660e8d)
(k 7 9 0x7d1de3bc9f8385d7987eb5cef25aa73d84ba0f3506b4fc8d328d09f92397a44ee14d4b4d28f03ca3e0e8d5587996e74a242356e9129a969223cc48c1d1a694fb1448c48e5e77974f206f1fd6e2ddde5d488b70795bc1c2e65e37c8d1aad))
(br 91
(br 107
(br 80
(k 7 11 0x12f27e1d26d8e891a6c8f9793d0e637a448f1fdf20c24fe7a913dab423d1f212209233f3d9291fa899785d2b4b1a7e989b48fa5efd7cb144c9613a4f63a62a27e7b1fb2f4b60e25e8f975f20ea611d2774f6469512948848c24f627e97c4c48c7d237c88da268fbf512224969615367ef92068b91d8d87f9fa64da8d)
(k 7 12 0xb23ca3446a462ead22e91a5462826a444883fa34990fe9126c5c4d87b1fd233f5687f2465b11a50cfe1fc5c3d85b3fcfd2b1f05f5186d26d1a47ca348897c4c4ed2db08f992c5c0b690cfd570725e4bd372313b2d9a6918f920479225571f4a9dc9fa3e4488f36857d3b46a6d8a05b8fbe41b6ca44cfd2a4746d12a4fd1e47d4d29b3f489ec55c84a5a918f87f1227b0f65b9fbe55b03))
(br 77
(br 70
(k 7 12 0x97c0d231f23e4ee3e5424ed2f81c5c79a5e81c7c1429f8b8c51dc9ba9aa19f87732c2a9453f4ce1b6ae48a865e4c47712da6a85de19c974ecf355c918fc4c3c850cfd3240ccb2851220665cbcef47df31d1237b847d0c4793f4d8b937244c722e5b9f94d77a3f09)
(k 7 13 0x4ccbc09a8125e4f9d5224fc44a7c47e6289be43e6632f50b143be262448fcc68220c79244309224fc67132f7369173ccc65e1e4409223c89936cf4409863a2044085b2ea448b88ba465b9f9de8f95f8191d979e44893f47c9ecbe6227e97a3f3d8e9b5f2ad07716e7e1dccb0d674c765e16dde454f948c971f30909fa64b64bc763e95))
(br 72
(br 80
(k 6 10 0xe93e44dc833bcbaad1f28d1d22e98a1f23d9755a3bcf946c2441d1f3bec641e6e4fe9a1034fcef3d93e5d2128d9685265b0725a84d362f13)
(k 7 11 0x899ec8725e5f25e4c4c58b9314363a849fc9da268ebbc25c7f21d2a0ab34cbe9b9ec454739b9fc969ee236128756c7c7c9d23e4ef45d3f8184fe6e4fddead13f7493f50df2958f83dd23929d22ea544edde50e2e3a4bba3a25d23468957cd0e3ead8496c7ca2623f2584827e5b1323f1d7498a77))
(k 7 12 0x13e50a34478a146ab48b898a1a8d262ad25477132cb978c51594691740c338f3454cab4a28aa156a296a563e11e23e5f0310344c7c0cf1f0cf034c9174bc6391b1f1f3033cab41865e454a8a5af98fa563a1568d22e8fa54255f218e3f9ecf908f81a3e8d3cab61287))))
(br 85
(br 107
(k 7 12 0x5bd8b1715a2b5d227650b142da360f3f02e4ba74cb4ad698a5c1dfa3f440c5ca5c1c28e2f350999f8d3abc8d1a1467e9a490869519faa162cbc3f52a6291a1234d65e83a348395ac525efd50c3c968990b6e969840a245d7e899204489324bb4d5a254b912a92a8c990b650d0e48d2ead20e4b93241c975c89744847225f2fd468928baa30f95093144bf44b91a50ab58b1f)
(k 7 10 0x10f12eef08d314fd87883b14771077ea853e2644c912fd25b0777c4c5384fc1dfa41da611f89a7699146839fa952264248e41cbaad77a44212ad8b889bf47e91aad212c58788d3f4d33160e8714656a3e2341f50efd8788d13e89cb53b11a56c7e0e22e53a6444d3b46c1c3b8971ed1afd14e4bab5deb9))
(br 79
(br 118
(k 6 7 0xc58389b1f4ee0fa8d658991ed1711a7e98b0750c4c0fb077e90707d2360efd3b84d4fa1fb132c73146c1d96b9)
(k 7 12 0x89c7c3bc33c1d1f7eae47ea8431d3641cef47d72cb13250a5e65896bbc8d47ca120ecbb192541ccb4391341c9192f1f7ea547e8fd2862649612c50fa5c9234d8f948dfa226fd21e84883ceccb0bb1f5ccd421eab9fa5d5c83f5725d20e63a3e993489b4248398e3393313508a8c4c9b2e597234690f2b211b514fd2d919431321e24b237bc258af3))
(k 6 9 0x18e45e0665ae48791753c4c9183fc6d3f8b8878df2313136c5d42d71ee6389b50818f513fc4cb90f27ba6d9621cb944d0715a5cbde3ef3))))))
(br 99
(br 82
(br 121
(br 133
(k 6 9 0x97ca51d12f94a3a8b23a39d4998c3c13e49cc62615aabb0c3ecee524a41dd325cb9e3b3f25633d0f4fe5227f378ec2462a9241c61a773726e97c4e524ddf2316132d)
(k 7 11 0x12b496126125a5cbb456871849f24a44a61e22e46b33484993284c94ada771d0d6458849ac509ce8b56c4cff5111a8789688545ace4630c993e61b3523a44dce25261cec9688d9dc8cb612da7a7f1335adc9d92650913968e74b53b34845c8c49c95137c889a5692d74ad24689cb612c5))
(br 131
(k 7 11 0x4b46ba4c5cb3cb70b77c9ac2b6c6878ad5c92d6196334dae2922b49196b0c34e923e46905b919a6b996b5eb67b04b5f2ad2e65e2b50f4064643cb96792d0d25ca34404ada49012b65aef61a2c2b65a3b49f23e50ab4524b9568b94fd8e6210a50ab50189c2c7b8859dec3252b7b18859a4f92e53e1ec478fe5b2a25ccb46196ef7568b916656ca494a7e7bcd47c837926711fd662358751315af3b)
(br 146
(k 7 12 0x4756f1f11d5bc0c618cf518855696e5140447a4c7398651830a5ae75688f9ce81a6c2349f308774889f28a5b3b5bc24389261dead3a8c20da4fe2ead62be425b1f4d9a61850142880a6cd35190345c475a71f3b43f90a754056eb923e818c31ce9b186ef0b640536b79f8e74589318649ca5017b9011cead35ea211e8f9d49dbb423cb381a3f1d1cead23e81b5da699)
(br 151
(br 76
(k 6 10 0x9b1263d9364d4b72d886cee173f0e7809ae1364329e2e9fd5b5110135e9a1ec9b1313f96d5a4061af7076ae63e2029b3bdce8b12240ce747e3a6b85bc7c478f616c5d1b53645b9d5ad3)
(k 7 11 0x11f44d1d07b42d224fcb5015b9031ee80a5a5b284c28fa4dd1f44e5a4956ca42445086d4dc756e1b47390a2dcfc29e62f70a13ea2ca8cb55af90ef42e5a3bdee6992d136f734d0a4b43ea5b1f459311a71f04c5ee6b56a156e35d1f4d4ef42c4b6168b1def72628f95a6bb4d46b9))
(k 6 9 0x85a4498ab5012061de7e44da71d0d344dce9690142ae49885093f3b48d0307350a064749f3fc2e6e24450ab4234d650a7e2709)))))
(br 86
(br 97
(br 115
(k 5 8 0x769593b4f65aced59a3497913ac9da9b11e4565eef097a6e26b7)
(br 80
(k 7 10 0x9b25f0b3bc9b93783949979fa3e5de22cb3469bc3bc4f91f0b8386f59d641332f4d845c1d1a2a2993e5fa41c4ccbddf2310b107139f8f93a62e42c9f9b8838384a6b66d08fadbe49d90707778432524c9b65eb7)
(k 6 11 0x25e792ea6c2dc3a52f35d4f233ca34288ea3a4afa17074681ec614d9441e536751727483cba4b996a36465bc3ca34859de510e9468a3594ec29ca21e51b2d378ac9e4f9136b95b8ac9e5da85)))
(br 91
(br 92
(k 7 10 0x5b1234b52ecb12d91a6c92a428ba2b5525e85a2e4b52f899ac4d9324689b1964d93e510f61659645d2f3589f4bd368d3c84d8f6e74887509a3c8b28d42cc42b2a4c1e1621c972d834d327f27c0f3594b4e69765846a7c14676973583c90a9725423a4417d2a135221d53d42a34f62443dc6746a14504519891d919e5371f)
(br 77
(k 7 11 0xc5284e92a296a7e7c86111a794bd644c9d24fd233cd1425c8d8f8674b5ce1f28d429429121632e3e314751862e42c97c4c16ca10f27ca151b1710a2d876c9433cbc9a55c3c9ed971fb1cc45651f39e7e244812365a106911d436a6430a34ce262a89355912fa8a7af923e73ba4f31d0a1368a1489233e4f212a81cf48b985024fc950f34529b033a92d2554529a4c54d9dc0c91923a68f51b09)
(k 7 11 0x27c32cea970ea8f11740e76536168d216214a1358565f29192f1f0f32f658e9264f925c4c9b42da1640cf6798e90322a3d87b46ced0b0754bb2e12870a123ce610a5f1b436a2a83db4ef419660fe47846a861273858acc7c85b9c34c972363e4ed0b73c24f691)))
(br 79
(k 7 11 0x7d0faf926c40a4622eac9e5da276fd5448ba469b7cb5c6b90907d85c4cd726df2a11323c8fd0ff517c885be6120fd1fdf3134250e42c0ea793fc7d2f48c34c798fbb5365652307f2ea2a3abe49187926291bf63e85bb572cb0be6983c97e1622a74b4c22dd2c58983e4fe813b50e3a5250c274d64ed4d876a6c1e67998c2d72e7)
(k 7 12 0x4f4bee90f332d2f131593b4f28707d79929424f622df24ec7b4b82f89e7b3cd66910a995c8f929d297896a5ef9125599f298a06d643d1f21e898958fba6b245d1f76a6cac9da3cccb3b52eb909a928871fa7b6b88b5c8b9818b96591311345b5c2627f43972cb798d307f5151622aef0cba89fc8d8ea1c3d91345a448a86d27b158e89ec74979ee43d97314087976a6c4bae5ce99))))
(br 92
(br 70
(br 118
(k 6 9 0xd75a53110b3dcbc4f9323da170724635c4c8ce9f8f90319e4fc7e1efd2762772349bcc4c62e1369127e3eb70a7a629f91891a0e0cf6398a7e3ecb)
(k 7 13 0x39c7ccbc858678f93f23a4fa5f0b3bd0f61833c741ee7b0f27d9efd1ae6793f0707b8789ebe53ecb10a4592e4983d9168524d4e48ce732c678cf9ea4d3ef32428ea7a16c8332e6232e3e24a97cc492867cbe7b1f092c7d22494f31d4d91741d2523f3d125488f31d126f35989722685a3ee713d3cb2d3eb7))
(k 7 11 0x9b8fadc2dc939f8ce45a6423ecb4f9464c82b32d839969f2661611f49a8c25e3e48cb1c7d2648d1f65a7dfa7d0935390f4d84c4d2a726d9e28c51bcd6e4acd743cb709af34ca144d8ed4c865c2c9b1236588fa46cb35ddafd4f885bf48fa6d9e12f3f0ea28c54cf1221fc919e47b4f961494fd22a998ec7d6e95))
(br 91
(br 74
(k 6 8 0x991d2197154cc7509216424f69123e628792663a1132771f9fa47258491f13f1312f4fe261e4972465b8fc75d29b)
(k 7 12 0x1f2166c326c914ca142444d98648966523cd1d2449ea9a45c9f93db1c4d3e8ea6df2244f38491720f134241fd6626d9f1d74845c6726a4432de642d2227d37132168b89fc2de6c31668b89db0cb617cb3859960aa7322e6d09a7913f4bdce3e5238fa06674dc75328d09f849364244fa6d4225274d8c858368e9468e93ad8d371327a26d0b2073b46c2522c5))
(k 7 11 0xea4ca141d2cf1e67e9d24c9b474a15428d10230c0de9f9a73b1fb1f6bbb5321af0723a679866bba433c7f48a12619aef321e207251421bdce91bce3a4acf31cf0f618fd2770730c4ecdef36ba651a3a5091d284a458ab3)))))
(br 105
(br 91
(br 107
(br 82
(k 7 10 0x13b13b8982dcfe36e715f9d898cee2e9fc0ca78e7a5871112b316e771f0749ee3e44c3dc7d1b738e907f8fca4b69101ed3f1346dce1664f9ec7f8fa8c46ca24bd324b48da3e92a5ae725b2f2357209a92cb491a5e9f913a5c35f285)
(br 86
(k 7 11 0xf6952349f11e23cf7032ae20f2f13f1fa2b9c4fe0641d13ad89fb9e9640c4696c8f93e2e67ee78d8930f28d0e724cf62548fa34b64112617d1a4c92c8a8f6b99d9fc27ee74bd2311e27ab33fcecb647ce709fa04be93558b323f3f45c948c3031664a6069fb9c8f8ed8ba7e932922af1f4fcbe45cfe4d3da4425e16e474511b312463f663593c88b9ed1b84848cbe8d13f469ed7285)
(k 7 14 0xba1ad1b4ca1423efd026a7a5f8fa455628c7f13f8f9ac1de3eab1722ccaa2cd231b4ca3427b2f27a46c7c24c8e8a264da4bd2547d232d8ed9091341d0313f1f7e88fd2c4f91f4fdcf1b4ecfe27a5ca647ea7d0a1129f16c1d4ee7b1231363e73aad224544ed3e97c4c475094fc7c3bc1c55a369dc5d4695)))
(br 92
(br 143
(k 7 10 0x2344c8fd4a84b9312faac3b8be3f87f17e7ab34685049a9e9ec4f5565f27ab35ea44559664c891a7eab1223facc55996974684cc552a0e23a9fd4b1d0852541362e8185f9fa44f61cc7b0be85498932544688d2fcc4a7c1c4a9331510b4aa94fe2071b0beab32d2ead)
(br 151
(k 6 9 0x11310a4883fd3d3d0d71356d9c8e87b15a4a90a5f9ed540f76356a9e2b6768ed0c5e91a5288d0bebd4888d2963a0be912155b31)
(k 7 12 0x15b313dd1711b10135a6313af9018389dc95ee4cc3dd0c98cee2e7f11a42931658429464f2027f5e9664edee41d0b44dce25a9551446a167f0d6a289155955475013faf62f4f09316c2faacad46856d0d2a4048312646dcead4b88313db8ab298ab4998b645e8b01428ad2f42ecc410b014697ab30ee429ce2ad7a6f48943217715545ae0e8ba3689a765561659c0446d0b73c74ff3f)))
(br 82
(br 72
(k 7 11 0x42408f9dc95ee4c4e94348696e5f03246113498390321b3b44e5e3e4898ba144bd0794af4849039d90b8e9098d92f27e26e708e9d6127487b2ac5692a5b1563d93e2ac9d9eec64fe3a7114392acc96c2e520f655d8ca4acc96c2d131f)
(k 7 13 0x1da8508f429462f4e713b2165f0310a5ec5eaa831031098197b1720697a7ee712a22e9fced0b25c7cfe17b1747d471d11a3891f13b7b823e06b3cedce2169da563f09309690738f91f8991747e777f4c87b23f030c2e74b88fc250aad10d3a6261d31307f74c7e761844751f749fe1623ea38d87f5e81255b090c238be44965a7697186a250a9f))
(br 72
(k 7 11 0x7cc0c2cd324b5d22f5f3171259fa5e3e50d8d874cfe16e71d22cc94ab64a4a4e94ac7c5e929568e745c85cfc7390a20d7b2f98a1a4bc27d2a7712d4a90356b9dd20e31b0e958d2a45d63569ec4b9632f9234a912ab29696a623a67f0b8fc4c8b8fe39d1e7488ec8e3e4c440cf6f712981966e708b97d563da162ad2e9192559c7d5b09)
(k 5 7 0x13e8123663171264f92e25cb346c7c41e028484cc0c25e995ec5e3a87)))))
(br 94
(br 79
(k 6 9 0x4741fc98d5e26e709b339232950e24d353b47ca962e7bcbc564a58e9153e4184ac9fdf31306138a95cf1b0878e94721e26fd)
(br 115
(k 7 11 0x83acc44d222e59611e912942e91a52ae55aab0fe48a3a8d842ae59628b2f23a97a3698a448da3c8e91d8a91d0c2b952a627f56a6c32e3e3bccb10f152cc8dbe63a3e49795b310fe405593786f7c9f441cde9125e83a1e2646c3791e912b43bd327cc754a41c44e0eef0a597a1c32e0e13496a426197a366f1074c55a3e497a963a809fd72a3)
(k 7 12 0x4bd5a12f4d88aab47cb2e7693097c559683a1d72f720e2443dcfead32c43bf53611d3d8196595ccad134750f2f172296564d92b26d0f17518b932c4387f659fb1d07f83c04295073fab4568877e91383a4556ef)))
(br 92
(br 115
(br 86
(k 6 9 0x20ea70de9706f4ba642f8f60f683974fe4baac35cf60ba912626b9fcbe58c8fb5d2e9305b5386151853d1f968571bd0a45cef4ccf6614b84d90a7524a8992d9da3a98883cb51dac984fea5)
(k 7 9 0x23e6ba8c1754625d96ab101474d751a642cc4bd1c25e36979bd3240448acc1fe020be916baae0e23e9723e80a3a7f23e9b65a3425dae2561d63a6b9fd321d42ce0e25e36d74287f0c31d11b45cfe13c7f8fb5d46a5))
(k 7 13 0x853dc51bbd0701350b2d83896cbd46d709356846c0447d2ead838a312280c1c25c8e9fd1acb091cf42ea5522fd22a4b60e1fc795390324ccb4bab5de4fc244a3968a309197e8b0749cbc4882da360e17422a7d2247196a3aa551897a2c52a8c379232fa444694326a5d5a174ad093b28792e9128d7ec7daeab))
(br 89
(k 7 10 0x3dc963ed70c53b62e7b91f2b5ae9f0e92b62e8391f026d242dc963ead6baac3a63a41d1f6b98a15647a449f89f8b9494963e9b11f4882fa451a47d324fb5d5ae702163674a7e2e8389f7b8a31469f20e9294642ab43a53e47ca1a772547a45ce40d0715a92c7c495ce39cda10f07a2a142f93e9122e7f07f8b93e73a8daea5)
(k 7 14 0x12e4f87f25c9f4cb9c1029f1438fa4dcf090b3c4d1b0ed8a8b1d4e631f73a6c0b28ba4dae27c47dd23ca269b2941246d246523cb5dce08777895ba5ce28ce74f84bb9c9b56c4c3f8ad77c248383887184bbce756a941ce8fa5a6d4848f93f47dce972624a91a7983836c7c908da971e55a4b5131131f7e90713f170e24a8b71f51b5d56c5)))))
(br 81
(br 92
(br 82
(k 7 12 0x10f27c2b6863f93623e4fc1e161847993e8984a36e71ce4fbdc83a120e225cc2ad96bbc45e0e8f89f8d82ae3e8d93e861ef3b45c47e861945d8db9cfed707f4c865174f724a2ecb51212d769c435e064744f87b1adaf2d73a24922f4ef23f031ef010ee8fbcc42d1b1edce1dd7a9f2268b92f3b93e8185b8db5cc246c25e5b6bcb480af50ab7)
(br 94
(br 89
(k 4 5 0x853dc859fa9f1da8589b79b9c1e5224050ab7)
(br 131
(k 6 10 0x1154d489cb53f0b049de65aef15a8792f1fe763bc4a90a1ec6f48adc4c90aa7a7d0c42c7f7384ee92a2a5afd29e9dcd53e2369f5bc7c7e8795b92d779e642cef10a214f2b7b18fd3be1f31)
(k 7 10 0x2161ea70853f936e71faef0ef7e89142adc1fb0f53842b2dde09a45cba912156e5f2167ea2e42c8dc5d4e4bc6712f43cde499e5de24dee13e7ba5445cce8d9ee911228e93e7910680a156f1514e25b1f1fc8da6dce2767f26dee58c979fb2d3ddde0f730a5497a363be86988ab8fa44aaa7a9890679a156ef9)))
(br 86
(k 5 7 0xd721677b9c1cf0b1f2ef65a7c43dae174fe20ee78590721ed77e883975deab)
(br 74
(k 7 9 0xe70e73fb5c7387f6ba64769078591b6b88fb9dde23f0725a8db5dfa9f12f43dae1a4fd26483975deab1da40c3cbbe3a2148b9de7bc5492a7a89a86f9358969fa4b63af941c4fa3b158f91347d0723f5712d7cc0c97a5a838518ac6daeb7)
(k 6 10 0x43c87bf41fa85c1e5a14583bf63e23e8dcd5969f13114380a1f073f91b13f2d85b9c13e8627ce73f89ac7d2d7eb5c879ae564488f96bcb48fa5e16d2f6bc6d6e85)))))
(br 94
(br 137
(k 7 10 0x454a545c3ea167e92d62c1c8388709f98c1cf2ef1f25290714ae985896c1dde54c4da17150fb07136f965b9c73a5e77a1e43cef8a8ef7c88b4b60e3a4979e622e1f314da9c1b515236f98e83a4f28a8797cc75014386f20c24cb4799061f2714fc6d4a20f291fa83a2a4f5f23e6ae7910d3793e8fc6d22b7)
(br 142
(br 91
(k 6 10 0x13e67c2c7cc7c26cab2cc9f3be3e3e44da644dba62f3323e47df21de8726cce0cf77a1cf3031f24dd4f6784c9f32f11acf4d89bbe497a654b1b)
(k 7 13 0xe73bc8b8ef0de46c6cfda39433bcfdacb3c4bce98b8459fa85a9d15216b3878cb3a4659667cd0d0b73855932fd0f315196f977961071a19df2f065c7df2fd216e967a1c87873ca4e9409171f259b9ca5a2e879378db3eb29b0990fe4dbe4e97388dca4e9679dea5))
(k 7 10 0x11710373a2c32e3e8b99c77a3e20c678bd8c978e74de3ef319e50dce8b846a9c65b9cce42cf314ecf1292149997b9d170f23e20e2e798e92661e3cc30be65a39c4dd8a85c1c41cd24c9d30f458949f28dc1c1e6718f8f996a36e722e8fa5a27d010fe998dadc94bde76a5)))
(br 91
(br 82
(br 123
(k 4 5 0x25e8bd6c8fc2448a0217c83818894253f3b)
(br 132
(k 6 8 0x42eaeef286a68c5468f923ee728f0b96a4473bcc3084492ae72ea7c0ff373bdce50e0627d153a44ba463f1d)
(br 141
(k 6 11 0x47c4f873bcc83a1a83bca24aaa1a489e6436029909f7398a4be1a12e9f8fc4c8ba5a4be0657d2f2873773c741063b89ba7d1f4bdce20d0a891294dcfe8fa5e99bc8b6d7)
(k 7 12 0x1331797cec9d90b10d41c5eae8509f4bcef89b9c55de6435ae8ec7c25e8f9dcef40ce21665b215032488f90b4fa0279c4c57d2f89a2e8fa06d70ee23f1d35e0642ca41e8f31663bb5c79913a6a7c8ebbdce20cd78188342de51220c9f3cc5463e3be8679c748f92581b5df32d))))
(br 98
(k 6 9 0xf308fbce629b1124a89f3cd1b0911a1e4f914b40cba890f28d9886d1154a9125d22e16d5f33e064de368d84b5c3c86d949173cc388b23bd033c9d3131033c84a59e5b8db5c81a764fc251a91)
(br 74
(k 7 9 0x3cd1f3a50925e678e7359d225e3f1d05d948a147df27485d22a7cc7ce9898892048f877d0e2a5d84a44454f927e2606b4fc4c7c93f1f09f3ca5a48c1e9639c39c94c262a4759f792125b8d816e3ef933e06d7)
(k 7 12 0x9b0f27cb5d092527ca367ba129120640e3a3bc3de06a72cd2224479cc481c753639c2ce971f40d1b6b8f31e63e4e98ea1c79a6c166520ef33a371d44df247ccf74859c7cef33e12910cf47e068b91f45cce1d31f848b345c33e125b8db5d428d))))
(br 98
(k 7 14 0x59425ae9f27641d0f2131f4f834a5af37b89f3e5aea521e40c969a54a4888192596a949b90fa3a2e8d84b3c4f90f27d2e43ca3a0e87bbd0e43c33dd31721e87848f306996a064255aef22ecf22684c3d4a25b4f26252cbd131429d89f5665b072571f22627e0e1153e4892b47129469a4cae3f57076a24ee4254220f353491f52c3daeab)
(br 89
(br 82
(k 7 13 0x79a033b42c4ee3642c3fc6e0e47e1e9f1e6f72061fd0f8b8f746d3e0ff2d3dc3f9374fc6c46e6e2dc7de6d711a234137469a5af1b45c46c1c8ba0f0b969254750910f46d1ad78f91711ad781b3c4ed0a43dae2b448c753b35e864cd0309f9dc5ca1a4aa5c7c4fbdc849d244c3d1a4950311ef71514264b0f4d874c748fc250315b98c3e16e7)
(k 6 10 0xf36b88f89f8da1ed776a6439e1e27c48b3c43d361172940522e78e846d0f79b3e121ee8da7c46e3ef321ee710f73874c3c3fc6d9ea16ba341bd3628b591bced43874a4aa1c3dae39d3ead))
(k 6 10 0x2ac3e60e9f1f285b9c2ac55be60e2b2793e43e4f28d42dce3e63a8726c10eef55849bbc9b23e4b8a1c7df277a1dcf09))))))
(br 91
(br 141
(br 92
(k 7 10 0x81a648f8cb4fa546590a2169e39e7e264fe1accb24d3e40c114e63e69e631269f8fab44f89f3f9060f631ab50aa516647c9f35a4247d1d3cc42c04b633c24d3e44de71f7e8591e49f0bf1d25a07f3b42c04fe26c33d37430feb32064953d76c7d228d)
(k 7 14 0x3a91aad0ad8f8ad84839d1aad29e9f99e958ea6c62942738f921a7695b692827e8fd4fcf44da363e33c46b9e3a27a952b43f87381a36129109120d012b4f64693e15a4fc7e268e91f5648189f2446173c75f244d321e66133c7392227ce730ab51d13e48a3612a513d7683b53ea10fe76a458a202a49d49127c20dcf69528c52651ac3))
(br 129
(br 142
(k 7 9 0x196872449b1de3f5259f8894f63e0beab0b29b3cae41231fb093f9291f7ea542e49baf9258b8308ea9b2e67e172a6cec265224d9733f778b91415caac9b32e3ead1de8f8911dead53447d0f2539a1aa5)
(k 7 10 0xab42447cf6a52123bd365c8cf52a0c849131f221b3f74a12a53d81c45f5ca34a521244a555618a8111f3bcf650dce7527e779253a63e8d4da441f274a362e32e3e24b1f4ed4a3bca524447e1aab0f69da1a9b0ce96936cb8981ee2f3f3bc988388f365559364c4f90f3410ce969ed971f5c88711e1b63e7326cab1de252ef45d1a73cec7cb2e12ad))
(br 123
(k 7 12 0x1424f52a91133488ef438e6ad30d5b07791a8756859d173bd5a8d4898615a8d073bccda0f6615691b092654a1e6808f335a347391a22e8fa34e727cd6ad5ccec2844aa164225485928ad15a48a349f9de852864615a5c82f9de914051a852862e286951492e68a4aab411ab9a28a0d152af38fa6c0e69d87cbbe670913b8fae55acb)
(br 153
(br 101
(k 5 7 0x952b40f63cab447cd68d5ca7c3e63e12b1d4da122028ea348fab572ef)
(br 77
(k 6 8 0x214be214714051e67c5c24b234690a3f430ab542ef18a4a9da494e9468a51fa74a563a10ab92768ea55e645cef1b4849721f309b498c950a246acd5b1f)
(k 7 10 0x30e0f2927e9923e47e7e41e5ab922e929e70915a23477a3f1d43846c254a47c77a3ee71ce3cd0146a15726b15a47c84bbc679dea143874c7c50c4c8b9de9dc25226192d3bc4290656be42b63ee908fc5cefb5c254a0779355b1f20e778ad8fb9c8b9de52a15727b20e2b62e11a59ab42549a911e64886d1855aa511d3cc968f2ad26ae63e23e952b459a34a52268fae5ceab)))
(br 77
(k 6 9 0xa110a50bbc9d9431315a468f92028d428ad475431711a528752cc6d5691d3ccc5294468eaad5588e9e68d294a19417986d2ce469dab68a1d4ad0b6929d27ec7444bcd2b1f)
(k 7 11 0x8fd8d4a5c850a451d0b98fab4e6618528e9618855cc5c38c4eb67b15a0b6ad46909059a34958496d223b4c5235864244c8e74748d849ac4c91f8496d4a4c4b347c2162e3f63e6b20e10af3244358fe7692aad8f96d733b12673a2e2b4b1a563e15b1f84963899073cc244adb185f23b3b2dc7c17e3ee7528991c47923e950f338a948ba468985719c3f9acb197c5b8fa3572ab))))))
(br 92
(br 126
(k 7 11 0x236d709346dae2470f65a7c43cd7348995685693f071232b67eef22624c8916e3ed71970f46aac44c850de42c6dae48ccb87b0c3489f6583792669428cb3cc4d82daadae0e6671f1af0307237a470f23a27e9e4f49f6bc6d1acf08d91b65a7c47d5646d96ad8384f89b79c7ca7c6d9e09392c1c0f66924d3f1307b0b68d5599e4fc7c619475652d4fc6dae19e2a67d24713565571f40e1eed)
(br 86
(k 6 9 0x49b9ced1dad71ce87b2c2154a43d569b0d75289b21e8db5c43d1a49b2dce1fc6b87f73cfc6bc7ca78a581830a95ce65a470f55d0c10e4b69e9d92d91d0d5639d96ef)
(br 70
(k 7 12 0xa3b9c91b0c39ca39af1f43caaab1031af0f2abb46b93e3dcd7619ce10f53dae7399f3d4050b1b04cbb5666b89fa36d71269f11b73c3d8635d014cc76a3f0f55c1c24e423b61e43c87bb4998b61db1f27ae787c942acd74f4878b6ed8f86f73a64aa1563db9c771bc4f63f2323eed0723d8f746ce293488930e7599ae46d9f01236879273d42bcc679de2ca3a808f779a1e4d4929258fbb43fc6c37c3d3ecb)
(k 6 12 0xcb1ec9f1e665aac08561a6ad78d8d707f6b9f60e1371d79a940e755c3c55b5c4f9ec998385593f1f43de639d0747d1b658ab32d2a29536ed))))
(br 89
(k 7 11 0x7ea6461847d0343d1b6bbf532851ce3b52239d860ab8fcfd031ce55c3c9d848c7de661c6dae8d046daefd4f8ed55843b9cfd026c7d0324dfad74c840e1e245cf1d0a1a45cf091e6559ce7687ba4526d746ab48490f27c87a347490776a4586c5)
(br 97
(br 82
(br 116
(k 6 8 0x4fc679af1b13e6b9228d11b4f84fc6e0e13e235231b6791348c3e91b1b6bd5c262914762e9592b3cd1d998d74748e9cca19519fc3636e7)
(k 7 13 0x1cf0f21e25a696b9ce434830f733e86912a27b99e9f2121f652a4c3c7695196a92d742c6c4786f4d4e22350a1b4ed11e8da490f1226f23c879ae2450f379c443ce246a16521293ddae711aec57cc1c213378d87689f89a1a7ca533f6b892a533f8383993b86c6ca8cfdce3b54942442a93298780f67726c719289f1fe373b1378dcb5eef310f79a6a43d1b3dcfe99))
(k 5 6 0x21efd264265fa8510f65a348b9ce87a4643d073a443e0e74a358aab))
(k 7 13 0x132769267f3f4839ee8793343c851e5ce8d3bc4688d739ee77881bbe3a8710f558ab24cfe39cab77c24768ef2470f55a6c3b493295ce184a107d24b9d3e1cead21e7e87d1ce4fa1e8d748739e49b20e40ce7749f55b13087a35d243d5b0910f839d227ef94246156a94093294da3ca871f5689f23ef939c8f9b44edce5b4860e1131f7e87e95b1f1298395ae787b5d56c5))))))))))
(br 126
(br 93
(br 97
(br 131
(br 157
(k 7 12 0x8f1dc730eeab11e3e8ee18d0a97236969ee3a55e830e6418ee3bcfa3be5a47dee1dd5e5b09f3bcfa1424a922e92e65a12b1f8d91f3bc9f7b858933691422dd622dd223e50a7757d343e89fab89f05d2153f579687755d5e1323babd1f27dee8705b4a83b8e719778b723cef27d1a23c3babc2663a8cbbd0763)
(br 161
(k 6 10 0x98a428547c5590f5387da655e47eb25d1318aa364be32ed11f4c8d247c4cd249223e8d9a4e93e4c248425e362e63e61ac92198cd43e48fc75594a8772328d5390f12f1f27d7323)
(br 153
(k 7 12 0x29c5ba0c8714591a5c5592e9f0a2be4e9030aac979a9a52a488975892f48ca28b7b1be44a94e89ba417b459a85542d2542770ad23e27d0b49348ef48d2f8c9414c45650b2109727e3e910ff27d0a25e3f514ca34216624c51fa284695b1f21692b9)
(k 7 11 0x57949afcb43e6c2a484fa1461accd4989fe23d6b46e6b1f0b9ab93108598842a66b22b29512e85157ac9fe8d3489910ae93ed466a4b4585319ad5d5ba2c8c8ea42484ba7b9492a2a4dbe262d7519195113574a932d3deb6506c72f))))
(br 75
(br 123
(k 6 9 0x2b2a195eaf96f496771b1422653e14345a1499579ff23131a59319192548c88a9331a1c3c09a3aa15424c8b12664a5c8ff1627b2969dadd2b1f)
(k 7 9 0x444468fab7085888852347d5bd94266220fa3aa556e9f0855c88f1ed2a23c99579250b6955bc8c76846c44ed23888a653e058cb50ab91165793188a644a88fa54f6515314b54342c26470f2662154d959131421f55f331322e51a3ec7c2858a468a12bcfb2b2384ad4c5085f42a3f4b099216660be7d2163f574f88b11684a843e9162548584c7c2161223cd24cabe46ff))
(br 124
(k 7 11 0x6742cd45093342adc55d4e284855bcac3784f55a9114ea11429f27a98abe46f715a27d0a0736b8ef7bab52213e9521cd75589a8def731c22cded70d742adc639ae5bc4c3b8de9a96eef1ee6b8919dc7b5ba55431f)
(br 145
(k 7 11 0x2bc8895e9925ae913188a5a0a31950b1c43919266ae27d2d2bc4ac256e2544c9721ee128d116a163c7c2153e57833af4af5391f212a127a41abd6eff09957a122e4990f70953896ab44b50ab913188a6447d2a50c258f0f09b2455a2548d2445099c509ec7fa8a144b198a1632214a196e9512a5f14e509ee1212a4694e43ab426cbe855c91f07baccf447e7a4f5fea2c652115e4f96787cc532f7)
(br 138
(k 7 13 0xd7459ec36a3c36ab487a3e7fa545392a56a1447d0f3de867fa445392a1ee6396e951f4479fe550a285508559ed231915150a36244a10a163855975ae5ba563ee903fd567b4a89b42ae488a2644d6e142c7142b78f889a9c89b1c4bd06b7779314d498c461e13f2f27a21692989733312f33a9c52cda41addfe1498f9199786d2166247d2f3ee42a121e97a0dee99)
(k 7 13 0x2ae8db5cb715f9995795a5eef0abac667508b710977a9e6619e56ff0d711ab7508ef11648b5d571f13253bdc3090a4892dafaae55c96d7e5629d337f84685942a9c265ae53a1e1e3fc50c7c4394f0f398a725e8fa848fa1e997b87d26427cde16e9905ba665ef741a14be44c53bfc6394e43c3c568ff43d1f509cc47d113fd5af723ee921e2dcd714e8d7f8ff1df1f43ce64bc77c7d0f7ba64db31))))))
(br 91
(br 132
(br 124
(k 6 8 0x28e4b4af91bdc08d98d1c1cebe3dcce2625b5f51e56ef2be35c95a394710a46cf44295a46d2451e7a51e5a95958ad055d8e7a99a55231f)
(br 145
(k 6 10 0x27c63a564f8a129c9da7ebe10ab124a4aa7ca2cad5ef71555156216285b48b128450b2cc22851aff15a46815e752052b1d0d34aa7c4aa3427c974291a2345b26caf4aac47b1f)
(br 152
(k 6 8 0x3fcef07350b1440ab444ca23fa322443aa858a9f08f25cc24ac95bdc4acfaef13eff42ac427e6e7b858e8e24497afc4dde4cd2b0fb3b7f93b27c7787d638ee7b25677a9230a263e8d)
(k 7 12 0x1ff3b0408faaf7b88d2147d7fcaca5857d1e562148d1a63da54469f6771f13e3bcd73d88fb4c8f9de7b588779ec894691f44cff4ec42abc18e3e911de1863ecb3dc7b9de4cdfe2463e7b0ef8991b9b89f13b4f89b244c6972ac8d8fa252b4d))))
(br 72
(br 150
(k 6 8 0x10348498d9d7a2b683af692890ba246ad2464fa5e83b1502e90a5c1ca4c7e3a2961bcab236924ac7daef9)
(br 62
(k 6 10 0xf72fcbe621df318f89597d3d5791f2bd030ef8f8d346e064f55e97aca644565e6b897255a6256ff7b8318de392655f1912f89a468f9154751fb191f6991906f97c551d09f9bc7d5ee9)
(br 172
(k 6 11 0x1ce3f1d23e329a69f1fe15b318f9ec34c857fa3e7b95e970bd2bdfe12b193a63f2304ca7d0a264595ea3e1d27757c1c8195e8f98a34c6f2ad7a891ae98a36998af918ad235330ab4acf63ef9)
(k 7 10 0x469f31f08fbfcd715e8dc76923fd1d35e3337206579d23dc4091a9f3be3252c89a3a89a481be3f1335df32f13240d5a46444d2457d2f47d23a8be57a264afaae91951979513de3ef946cc4314d7a092b40d2347e6223a8fcc47da368fc1c4ac97c7dfe3148daf63a89a486995f1d11f8392b91bfcd723a4f8f746cc632062c7d5f2f1a657c75d20899788d2563f1d0958fb5df36f))))
(br 107
(br 68
(k 7 11 0x11315f37277072762866eff08da35424c57b2f0d397a768391d23b2f7da3e47c4d94ea4cbe366303f95f3b83855a563e15695226a1979dc1ff319d9318f8550faaf07d509ec47e628d9bc0ca0a8a8e8d32be6210a5e94257cbc50bfcce2bc8ed7c4ac7e5a24299284fb2b)
(k 6 8 0x26d0a4689b915959cd431915a25f1541d4212f8a8c25d4aba42a90a103a8c7481a34da15e69a366383a641424cabe8e4b4af95a5e25655a643088589a8452cce1366196aa28d2563ef9))
(br 87
(br 68
(k 7 13 0x2a2a4a8244dd241c91a7cf9ac93721e8a5508faacee2a32f2a31f7dc7488a927c892a268da5769a093b222a0c4cfaac84dd432f3e41bcfe2aa7e620972290f51292524ba408777c9263ac5141988fb8e837c7492bd2224ec2893b37c44fa0fe4aa7eb225f113e68a1fcf91a63797a1031d8ef3750cbc9ba5e81ac66285)
(br 76
(k 7 10 0x1951ebd23a988ca3a8979f331474daad23a06319e2a811fcaa5151d36a541ada64d92325c456925503ba8d1440c26a7e6e899de47d374bc773150a1498a821cd0a83895918889f63b2469525688c4cef3687ba5e4c5239b9bcab2f840c773744c8ebbc35a7d2e7d)
(k 6 10 0x9b09b3ea3a42a5412e91a0e8112a428fa5124a8442ac43e87d4541552a174fb075084a954988c52c60e4940ba46286d4a8a891f99c748eb149eab50248d474bd59143451425e87758cc50af9)))
(br 127
(br 62
(k 7 11 0x28682893a4508a11df1f23b034c91f48dd35108d589422544bc0ccb246a174855c4503214919b42291a9193e974c84ca3426e8da8a8512671968fa564ad3248d2f1432b8cbdc4a9121134fa148fc0d32d3)
(br 51
(k 6 9 0x42a644ca34214f623a98d6c46d1512a10ad2252e22491ba52a11291cbd1d10ab111298a468d4ca1c42885246994189196491a651a1633725c8329297a068d3dd129b)
(k 7 11 0xbd254438e68d2628510b5915650850d260e284504e6998a840d1a8925e9189f2363e4dd2f81a648fa46e90974c8c52148d44d66a2550974c9454c51225e9189795c6495a247648c25e931f29290cac91a5e95c644c95a106994294932d1b3128898c851f09f42c8eb2f716226297c0d3227c4fa64e6d3)))
(br 77
(br 151
(k 7 10 0x464e93e428485338aa081d0511339bcfa8948c2466d4c88d1b44912a2f51a617c92d5445ec85131d08d1f420d13632a88d48c4297a2f4a1236ae23ea1214bdb1890a355111b6381a24ce11a5b292485dea11424ca15ef31)
(k 6 9 0xf7065921475133111d44cee0625b3b0a17c8339bc40d128398d1e26ef22a48dd217b597c8568615ebe4b1119b5899465e60c21b512675ea366226430a24246674cc5430ba63b1f))
(br 137
(br 62
(k 7 12 0x13e951464fac44f92327e5e77a8462847d2f46d454289157959de4c63e0bf2f3bd1f26231819311232265e8f94d7799c88a331b0819be5e8f8974f9df515084fcc44be626746c40e5e7782f9bc974fd4424698a7e3e40c9f97b4d0a990a18389aa629199d2d12ad38f84cc0c770551b461a8a865ee9)
(k 6 10 0x12a4c91240ea215a4a91303214ce1324ac0c852f5a63a65b2f1324a82651a4a95422499254ab59a88ad254ce292893a65b1f))
(k 6 9 0x69a5b072923e54996874a047da64968ce895e817b5198a928908f44be6072f08928d7a5895a3cd2a4dc378f91b51b63067a4d45331f))))))))
(br 85
(br 107
(br 68
(k 7 11 0x4ed5f072de55df604f2bedf3525a629be272f25610e9bd6e5a098af4df431f45254137cb51197c3c4b8492457a4b428cbf3744d8a25c578af978af9a9dc17523590ee3d8bb2d4ac7cac92f24269cecc60fb0995916ff)
(br 46
(k 6 10 0x42490a12ff0e94252a489731f04cb145ca363e19c7b0f68d7fcc47f897a549174c54488509dc8b2548da48a109230a54917488b15f214c83395e631dd7307)
(k 7 11 0x10743ca991a2e4993d9f241e8e254992362237c7c26e9599d2a4888b4c86d4693b4acf6ff1322841ecde911224588b628fa9926a8889741e8e8d8f81ec8d9ddec236968b0cf2b7f91c41d1a3e54241c839f31f4c8455075091a2848d11eada49a4f920e87a3e99368990df2f25f0743c838ad408ad37c7c1a55a5ebfd2365)))
(br 127
(br 51
(k 7 12 0x25440d2a5ea044aa1274ac44a9624c84dc494fa649a424535374fa66222c44bba44ba66061d307509f43a5094a891a55621b5422c4954cabc4f89f5088f2857a25c87095da52f6521323568888c37b20e8aa7c2c6122a31f30a7b234a8a8d244314e48d1e6d12a97469a427c973e8579f49182a9a4818ac7d2a29284a5d1ab9)
(br 62
(k 6 11 0xf30fe3d85522eae9f2bc47845a853e133692e55f071e68395a1b481a2cf60b181a0c2bcaa9547a1c8483d9324d09dbbda684916698f8d30d3098884c9724723e062655e97)
(k 7 11 0x10725c8905eba54e4397440d4e4ba64538914b8e94250ead08fbcd12568f62072f48c50c254e2be0e244b917284c4469132af4bdbc4a891a55022557215f0718a974c8749078fa5457b151210e13e29a257a23d2a25d5a692e4c22b4bd48c5ea247b20623d5e970955797a0f647916952b48d8fc1d2359)))
(br 87
(k 7 11 0x9108747a2408751e4a8f4488f50b147c93e22440be4ee48d4708133a7d2e1749721d169506d2266e4b93b51d1eef11e4ca8e316622244a82ea5522e906f3e92e998a8a9d64a3c249991c3c4493e5256b2e9312de226cf139a8908448e9589dcb98ed0c588679ac4e8e565193e45e8a8be52a255726709f22d2a9991847892772e43a4f91f33511eb13b87d5cd5e7707)
(br 119
(k 7 12 0x449dc9dc1c4c912970f64487b098b14ee89a39134ed2f0920eac932449f251d372f937b18992249741cf99d8972327d15944cb62625d3751e129112e47cee264489ed1a25d1f23e475688a8f657112184f67741c899099da5cfab9)
(k 7 12 0x26e07d4b97e1229c3ea5d7222b370ad5c94274a9c40cfa1f51648e5a51d2384a5e260bb4923e818a3d0e924c65a8923e5e9a696ba42f5121eda71311a3e95a2465a69ae43d8798f695315124bc250f0f0be9d94748d3b4f88b34c97cb42268e91af53b14b45c7d0e13545cbc12374a1d170f17a488a8916a13e94922448ba65a9f8992d1dc43a771f11644d3b96a7d7307)))))
(br 79
(br 127
(br 94
(k 7 11 0x2147b9196988b2348528c8c0de694292222d420de670fe4590a514cc54244458ce6946c1c1cd32468f7145594294956522b3122989073dca221cf7b787b9bcd3ac89892b48c69cccd32121c8a897a3e88a3aaba666198cdcce89)
(br 66
(k 6 9 0x74a84284b3a488d25eae9911923291c254258d510a9db55998a46f74cbcc34cd2398870a62fa5ede1a6951099b89790a242aa12a13389199c339ee48cae6f24698b4cfab1)
(k 7 11 0x25ca10975c89920ee9508a12e5967d2461560e0cf1f6981f63e47cd2509571555e670912e63e508d27b4ba540f73719c44bdcd334891578f7247090d21a4c22a99d42c511f222b9338245ee2452f1f4c89924630a2411c3d4ca5d0734919424a4833cdcaa892cd075082a8ce8929691c1d968d)))
(br 94
(k 7 12 0x899eed31234c8f930835c1e268d0992162a47df251d238e81325519cde234890ee33a15a619e6eef1514c8893090b0f98a6c20f470f9a3a6e6f48e3a08798c3d0789a444c90a449371fcb3214910913b8a2d4cce131a1a153787891515ee893787c8d28524421d2a59a641df3133a25a6af)
(br 118
(k 6 8 0x4dc97a47074c897a470798abc4b91a3bc65c1caf12d32e0e8d98ae49692d9184ddd27d8a8a69ec19d43152a29695e4b5e697778851ec3a65b232925265e91a34246e93ea860f13)
(br 121
(k 7 12 0xcb0993ec4c62888997234a89750c24b92265ccbd1f1422651a2653148e3a26aac90f3148e262228d5c889a5c2152e87286b32633784c3c0fa8989a125c9111bc50922c5067899724da36621028d1bdf24ec2e69b134bbbc48887d254209126a651a12a4eebe2858b238493b23e9d84ccee4688a3572f7)
(br 88
(k 7 12 0x41cf9424918f92aabc23e67779ee3ddf247cf791b4c3d91f1ed7223e1031fa991f9199d5e9713141d110ae83c8c8791b545326f28e91b4cfa4bc89a8b2314591a5c0be7d988a2c8e321bd1248df32b10f98a0ee912e466467c8289f43bd2f33a2662d35784bba44bb4ca382268ed357bbc98aa61dc972cc8791c3c57831abd422bcde47d2550c48cfa5769bde1285)
(br 145
(k 5 6 0x132851ee9511f4d9728d0b92bdee2e60eb30974a88ea271f31d1a87)
(k 7 11 0x2b29714246b1c898978fac6ef061544912e51a12a912e4af4bc1c4698a4d52a46d250df1f09b468d34acd559b191547d0ef715e4891d44c89cd51a3dcaf6985ca34c537cbc52cd34a844d1f9ea850a0b983c6c19d4265c4c5c9231f46850abd090af26c9150c4c309224b9a69523e2255ec50f747c69a15365c8b917289c1d1f48a369a254d31ee277132971d838978fa350f47)))))))
(br 94
(br 127
(br 51
(k 7 10 0x53a2c53a348714e4dd3643b2c5f14b5142fd454e1a4995789b2650f230155432f8c92f26e54e67493492f4745790f534cc543a52a12d321a54214e691628746c1c0c26908b9b906d750898c846bcdd361368d474a89519b89bd44f7909a54e51c9b9bd5e0da98ac50e89)
(br 172
(k 5 8 0x34ca715e53c8c23c7f6994e1a55f071167b86f0de9157a24475324295348883a1ca723d1ab3)
(k 7 11 0x9aba44c84c967519bc644bd32455073484595f378e90725e99acd23490996b8895793352c97d454e2248d11a234aa992450f31059a0ed73f95e2a29915e7ba24919237ba354e262a713359a4651d5798a643a499918234da994484ca35672f32c4694969c1d0f6f1a641c8ca92f74788b1ee4dd2145a84a2acdae20e950f737a655e51)))
(k 7 14 0x51cc4f979bbcf71124c9ee4c417c514b467226621bdf2ef3dde69b0891863a98874c4ca88c31d9188125b3b1a7230e996c4e0e7ba1c429123e52229ca2bdd322cc5d1f2f708ebed534c91d2492289145838ca45c8c489ee83ced0eaf0de2448d1f2f756841174f70697b91249106610de915085450a309130f25659bdd4e2bf033dd071ee83a3d1f22a3e5ee06144c3cf753819d126f1128d59cbd0ed7))
(br 88
(br 127
(br 75
(k 7 10 0x26421cdaad0b934cf75688f055349727b4a8871ed03468e923f09429442b42e64259a14de23e84ab44a8d659a150e2e4f76f0849129b23e81ae51a21cb90da6956874a3e8923f234a9371064a9a44aa1c5553d4d63e2ae3b1ee8b98ae50a67)
(k 7 10 0x10710a4abdc20dee7d157919122860e6726e1bc8307319d4241cdd0a32c47bdcab99e4683abc4c865c8d074a848d968199d360fa42a641b55a19cfa9b3781f50a9920e956986116c989671106744c0c5c912cb0b94ca151a87))
(br 121
(k 5 7 0x10f47c4c52384a3c4244da34eeef21e3e6264b5118497250b1c8f9132e496c261e4448526dde97)
(k 7 14 0x2e43793643c8f84265a7b87ae52e11e23d1a2771f4ac2413b42a64deb96387b89769a155f2310925caf8f8a292b1f7b84babe0e10947bdc2327ca265ca128d6384c4ceb9425ef1f2262b434d728598847d2a7b12a8f84c3c25d0a19c8334cfb4aabe460b959896c751391b1c4aabc8895a578469a6855cbde5e87)))
(br 121
(k 7 10 0x598872e445c4d2f0f10f898276b342cbd0f5cb1c5391f2863a2626f25d7231ca70ce45a5e26ef14e2630f0874bc7c8f90a6f5cbdc2151153842a1d6606956bdc8890aa70b629d0ab337821567510d242a2c888aeaa28d08d2b49a5cd4e3ef74b8891ee8f1217baa2a70ef3ea5d42ff)
(k 7 12 0x1070d759949839130da2a90a69a0e87b5cf622290b5d312ecbc63a1e41d5f231a6163469a612e43a347ba4acd0a2a224c6521136398d349119485ae34a2d42167252631524a98a5622cac99e6f218183e90a972af232669184b91f23a99a44652191cbd5eff))))))))
(br 87
(br 66
(br 88
(br 135
(k 7 11 0xa2c8c8d9fecf25a67837b3e8a7fba448e0ea187db588781957186ef1fe6190ea708791ae6563a4c333cff1125cc8d036585cb1d37044cb4dea70e937906698d3539a4b4aa32f089a3c0e17310c342e6230d2e0e243d5cab97253d0c12e8612ccf2b46c53c2c3b94ecb91845a9c8da5d9f09)
(br 79
(br 132
(k 6 11 0x3dcde339313e4c62248fa625f25cac69c6d0b0f74acbefb16e55cd3919de11255c87237fb2c6592e3ed06cf)
(br 152
(k 7 13 0x1f4a120c1bd12508c73dd0741cec2245b9f626778c72dd072b26e448ee16e83c4d372247737942224776990741c2c4fe0e4fd2f2f9633a66efb0ed8f9fe919233fe560ff3e94237c7c37cacabc8c7f8e92263ed3bb8cf3fe86cb)
(k 7 11 0x26489142f9143191d225d2a4488cbec83ba506691f28391634ce985869a7af9658f9958919ee95be52146444c46767f9f433e3e5554341e4644491c66763e44ba4719958cf26e2f92f1905199f374ac63b4cfaf912e51e0e67ba63603ecde362849b8e27d91be477a4683c659745)))
(br 65
(k 7 12 0x3fce71948c91b2c23d264f51941d6f1b20e98c2c7f99e1ac8f3a526710de7f87d67a2c7d93b8c8fb42e461bc931ee8392e6320eb78d8631f517550f737891b1d864dc465094c6bf572634731c919f298bdd2629cf725dfe2e49fa470929b190d60be9328cfa47be56f2b)
(k 7 11 0xe71b0a739c2ca19aca1a2c1e6d2515317ca32cb0e64592e0e643a8425986a725ede196a129c97a18f928429ca2a25263fce63e519425432311f7c9124fe466f12a5383bdf345424539133149b4c84844add235c8b77789090e6b7fa5ccf2b))))
(br 97
(br 135
(k 7 11 0x13125c5692a538d61ad0632d2f4917a1aca78891122b2b4bd2d23695a2696d1531a48cb23c76a548daf6b27909aa84962cdfe166539424bcf43bca75092e621e497053cc54995c5622990f213ecf348974a83a9454309)
(br 86
(k 6 8 0x3a448c932dd0641c456768dbdcdef914e16e9f1f622e462de2a5728909144f9117593a9e411e4f8ae461c5f63dced126638937b8ff153790729d0669)
(br 149
(k 6 9 0x2f966992f47c8672887799d32465093e4eaa113d538a15b83aa858e6f2c62542fa656e22a950e69fa658efb0f95b98e831321352a2dc93488ea1333d1d5fe97)
(k 7 12 0x498d31514e83af4a10f24f449c54a218e22b0b3ee0e931f64b95cd248c8d9bc38bec835e9231662f8cafb25d3222d711f24b88aadc77c8cff2895c4ca327ca127550a7c3785ba4649a5e3609529cde41c2c1a52a41bec524f98a8eb1baa82931f32bec41e327c9bc67a0ec691))))
(br 103
(br 92
(k 6 9 0x9111649b5c4d89522c8aa6e1e1cca722c4bdf6936b9e465a1e4f5ae538d74991b24d226f23643cd74090f35cd2970f942cba3ed0b5e87da4cd283)
(br 94
(k 7 10 0x7da0c3792141bb43ec8b378d71ae8b42c8abed074910608b3790f495066976ba441be443cd727cca27d5a3a424daefb14e4aa2dda09f8d9f74515b318a9e4116794f8a2a62791bdae3a53135c8b123a2a62fb42d0620d2289)
(k 7 11 0x24c69244448d274c3c26cfb3c9d2515969f089859f2d712e27c693c84dcbc4ba7c9b9374fd473792ef98d92326284a04b720c519226f8585727c4fd6426eb26907324e6e41ba5097d898a7c27e62486b21ac33ab31f1da8acc443e627fd0e92691232053f090fa47e1255d0398be596ad)))
(br 91
(br 43
(br 124
(k 6 10 0x890d699254a106b5ca5c1f4a18d8a148d961f4a1958a185a7c28e3611346ed691a5d3685a4426889a46cb42c9192f2b9e84f4fb138aab42846f226d3959371bc97b4e16d7)
(k 7 13 0x109122990a12489fc2d324acfb4bc2b4f20e76340d3f4c839926d75cc2cbf310a184856944f2244859f64da7c35cad325cc8c07d4f9ae952b4a209b2882f9cc9b3ea7c244fb2b4c9731504999e565652224d3e1a72b44d030de69a6f1b23624e6e97bec7da36263378194769c2dae891454c8993a9225693e97))
(br 124
(br 30
(k 7 12 0xad10629f2f4dd2635c54289324d0b9426aa1f5094f85d1bd22890975c86bb4c830fa418d320e5e91a4c409ae2a1ae5112699268848831bd73492121746f5cd85132b15a25d72cb27e95895de46b0df1f89a1226e731ac6f25697b4c81a0daf0b)
(k 7 10 0x16912b4bae45c93e568974890b6bc541bd224ad0b4f90b6ba24899961127320c269124b1a64b9069395915136419424d25e2448312e8e95a24244832e8be47a4e360ff3741caea9e98cbc0e6799b8de51d2b4bda641b5e178f))
(br 133
(k 7 13 0x83d24568be28cc427d3f56d648aa0e9087531c39a7d2b4fc92a6f03989ae990fa48ab21224fa3e97d8d3f0a397cac4890703989491a64de07316ba241265f8a91212715132896bae4489239589f4ada64c5af09)
(k 7 10 0x4c4d72843a92628c9b24d029104d24ca22f9e426d2217e561f7076ba644f44093249c54beb91064889b4fc359061bc838d9f6776b8a320c41a4e56892b2146923a895498499f4bd136910864b8a2a18c8810a32311b3ec9a3aa5e122843ecac268be4bc6c3b8befb0be9b4c85f1bc5188325cac445ae519271b0ee2f92642506fb32c2f92333a6d129f))))
(br 94
(br 68
(k 7 11 0x41cd3348aeff131878f948850d233b0ce48cadfe6f13b4ad0654cf94892f42cf96ba4c9293b298ff7690744d1b6b88b20e46dae83348a49947cd54749237d9a68a34d2224c6f0ee6ba0e831ae19d3b4acfbb196685b4c12e56859167d996629f)
(k 7 11 0x1a4348791a4bf3113234c8c8793e24c6f6baccf9034a0c85b5c9793e35e165f989199190f216d75987f90e691f72f27c9f9d220e930b83bb4539131f3450d3359172f15b3b43853cc421e93070f23e4792e4c6d785855483489492e55b3b26dfe1aed30d2830a19a52a388716989517cf2574f8911e44bdae48be4699063cae52715))
(k 7 11 0x2170f08da426f59b5c15c839667dcbc59c2dae931232471b3ec266630b2f874a92a11077da3642d1b8790b6ba65661074553148d4334ab498a0ea16589794683cec516469dc6d0b0fa24683276859bd5a4553d50b1c8f84d1579e9d5155694512c4263f3d50b2df29f))))))
(br 75
(br 86
(k 7 13 0xef41c45c8c45bfc3486948a4c2e68e3dd0746c1f5728b0eacb91891bed1b172cb76891b2ced3ca7c4c8246f99e9dab9090ae4d6993e86b3a899368b90933ebe4994891b47412b213592b3bd965727af909a7d99648c76c84d69f3cadc0eb1348d6e1e46913e2467934ae5f60c6791f248a4c1ac633c9d41d52618cf29f8d8379f4379c4a39da919a47ca127515348cd26d0989be062466b4f9e596cf)
(br 98
(br 88
(k 7 11 0x9f1d2810ff2de3a8908f2dc47d0c7fa568d95667849d423a9e9c47511ba399df215681748242ab4796e7511641d1d3fd565ba7c67a564d99d12550ea256f93a6da2dca7849cad126798851c1ecad6e8343c4ce8e8794f1268995a3667849b4478ab2dc3be56679891b4ec8d8b7236673ad1c3190e0d6b73a8ff1de7fd4ccf2b25619d570f8487c96e830c31d956678ee670cf339d63a79)
(br 72
(k 5 7 0x7da7c8d91d0ea475271b33b3c16cfb3ab0c958cf8d91340c89a37414753627cc30959bc75f6b7)
(k 7 11 0x1f2ab30c7ca129f0cf27df27487cb3c8eadc95a767d90619d569f24a043a8d74759e1d586282831872b0cf3ee9f1d5b9e40ce75618493e509081338ea795ba846b8a999c46dda494f82053e205ae474553a9c411d3591d278af433aa3d560ea46d3e50509879ae1574346e3a710ea40926475f6676790328241d1c40ccea09f32b0fb23681b3ceb1d0ca46d2612b889f64935a7d6e89)))
(br 74
(br 91
(k 7 13 0x11b30cb11453fe668d879466774112146d126192319f1b7ca444de36224cb8989b236837c88d8d636a0d63470ea448b91ee50a3e19cae35cf4897c875618750ea36a0d632b0fa46d9e3ec9da4715225021b46758891b3c16d038fbeceb1d050a0e3620d96276837d889076914fa145121f4ea4913551e3695a6614646909e4d69f)
(k 7 12 0x1ac47e7647e4644ddacb1021a481918849d43ac741c66669a7c48d3eef1334fa3b0710991c3d96ab15621e95a4255919feb110f2868d9f69f388b1123589ac47d3e6ba3afb23e8991d232b191aacce03ea8a493ad1c51e261c4359563e9f0a3a6f13a09234fc3c37a471d65b3c3ed1b4fa5627a912c42d8ff249d4e223a7541c95bfc3aa22959570f478389d44fc1cf70758489f2132b34c3d96c3))
(k 6 10 0x74996c31224fadc879ae3ecab4fa6443cd734848a64cba9854d3333aac91bed1b11348d3398b2d3eb912219cf227d3275))))
(br 129
(br 103
(k 7 12 0xb735c4756e6ba4d12c50d713185a0d021ae9344af41e5963ed26ad0b78e9ae3e42de3a891ae691f2879ae55378cb42cd725efb4191d23e5899ccb055658659a4b933d1c8e91da3add5611d43ca7b5e5a6f25ec707356959878c7216b78e90b6bc7cf29511f439ae5b8bb8938f91f8591c85c3c0ba49b5e7e9788724cb78fbecf216f0b25efb418a33ed1b16f0b3780df1f4aadd5691)
(br 91
(br 124
(k 6 9 0x2b426ccb4c55a26ca11bcab4884d9e4526566f17aab8ec7c245495463a1a69328a98a0c4d90655c748f8b95ea45132f0f26984b379361261e53641cde16d7)
(br 68
(k 7 10 0x4848593665957310b94c65e4dd134c68e8318a3e97252541a288398cac379564ac95c7df628f3127f590752b885cfc7b49629414fc36cc57b1d2929885d1bc26e5e8599c8fa4f1228e9fc750baca82911362573f127372f6824fc49cac419f73b8e895a63472628acde16d7)
(k 7 11 0x2648591d4cd249593685ba48e96319172204795685693679216734c8a32ac9b4889124c9b21658ba4859f6559374da64489424c97456b2c5696250885cdc9b9bc56b4d327336cc4285d25c897a16ad131524db1d4c885a5e9b25e85cac85ab4a0a16d72931d3c83eae440ba44ca322b5d2485495cd94506324c895749752315)))
(br 85
(k 7 11 0x8ebfc4a9324bd130f04a972bd8a91f256ff4bc47c3c91449f20955ec745ca4498a76ef2630fbba1c225fe3fe5626250ca32e62a7c912bd48819ccb7fc542265f3187cdc5e99627f1908ca84b198b14cb3692b47c1b58a48d341de8f08358a8d8a1de8f5ecc51347)
(br 94
(k 7 11 0x26231cacfb4ec4be6e464106b13683699d133109137be68e2447c9b43e66e9f9e49b286a79bc23a6d2266247df3476ba4c4de62087408589e4b92268f31879414c4a086723e628111e7cd1c98a8e9ba3e936bc2caa88b26ea2a98e94667e29c9b15a4dd233b8a89b2628e92c4c6566709bcc5d233a0caca451225f3729d66ff)
(k 6 9 0xb356cbc59bfc6381ce8ec798c2c172910e959ab66e63a4c28c9362996136ff24e7e13133820e63474989bcc5fec544831d3749b15f2b1)))))
(br 138
(br 72
(br 124
(k 6 8 0x6711ec30de2168d9bcabbbadc409263bd1f3dd86137775bab4256d7378d747d6e1ae8fadca2c8c95a366f338831ae6f1374ecde55c7d26bd)
(br 116
(k 6 7 0x2058acf01752a878f84597493133b8856d4cd2ed83b0ca886792b7da54ba2b5324bc9f257614c44fe3a4fe164fd2502b7)
(br 140
(k 7 10 0x679f6a999d431865b932534378ae4fd55727d1022772f1369f5b8b761a54618f71064dcbc9f5bb1454cd79b82dcffb1d2676156690de9fb791b54d2f3fca2c8cce2ac6f26d2623c4a8ffa4c7c9b97241cff4aaac26e6e5c9413887b8bb634a9be86bd)
(k 7 14 0x2563ecb39bc8477a1e53cc4b195a5ea42b9047af5563ed0b4cd1b679073dc21d070b0a30bb4319d7aab0d75193350c831bd5a27e6f3383caf4bacf0d241cce2eb0ed633cc51632371d35e6e2bed7959362ae3e276f737af52630c9ba1e26ebd37d0c67a6ca190658cdf3b0675eaadfe11f9da56810ba892647da364ad1b3ed1fb591f26dfe4fd37858ab4ad0b256fbbb99c959f6628794d8ab8fa4d6f49))))
(br 60
(br 86
(br 91
(k 6 10 0x23c9927c5dd2332d2a4f88ebe43997d32265366709b27e6226c9fa289186b20e6226c571ae929f5c94408335a7ca244d327d)
(k 7 10 0x65935197237ca7c4a91648cb78b3a1ced0e5845ccd6164edfe1495c9ac1aca2952923fec27c9353ebd13232c95a170f3bd0e21e22cdf133160e20c9f254992468da868b7b94323c9953b0c2473f26a91c2cfb23ecb4a93748c919319ac2c9bbec76a46cb4f898a047529c40b5d36cf))
(br 94
(k 7 11 0x1728ea4c5263a41a8c5245d42e623163a8f14e49835adc671753e89061a1731879454c4b34f891accff2a22de931f8e887a3a4fc7c4749f3bcdcef29eaa992562ae1e46d3b4ac959571f156fb4f819e5e959bd1f6b89f042cd67d9453e6badc27c97cacd67d92f6b99d720cf9bc6c4ac9633907359f624c672ddae6f2a216f3b1267f96f37a4c7e3a95)
(br 98
(k 6 9 0x35d2302ec74964185d6ba248e8811034f6bb3c1bcce4ab0c2629b418525125d2063a174950ba4c47d28a25aeb7)
(k 7 14 0xc32dc20dae1753e7d2642ab314453eb90899f2cb4f89199c8fa1e7f9334ee0ecb5589f3ecab10b5061e28b3548d3ecb67887a3e9920e8f12b5261e41d3ecb6193f1f63ea6c2e5263e87cd14cf2b09b1acfba282fa6447d373ec91cae8a9d944fa1234aec28c895d7d3ba4945729f10bb09f244897c6c319272b4ed3ed726e95a763e5512d695a77498fc756e95))))
(br 54
(br 76
(k 6 13 0xb730c37af431d8634c9ba669d912919dc8fa8c8393b4ad518fbed6e2467f8ce6f5ec74136959bd7a619570f0873791f31d8611e3fa84d313f4d9bc4fd2ba29cd6ead)
(k 7 11 0x13641a8c859fe55a3c19f2f6bc640cb41b3c41b0c9191f43d96ab34a5409b5ba046f7c84fd36498fb32c9b31d06cf30cd2ad12332cd232cd77c88322c91be4e961840be440ba56ea108f91da1a543fc51cc61e1f33b2a2b4a232f6bb15562566b8758ea544c6563e5aec55b82deab45256879af3112648cff2dcde266b755c757a89))
(br 74
(br 107
(k 5 9 0x9f081418decf0b94f912ab0558b651a06567488327d7219d12b7)
(br 79
(k 6 10 0x651bc8328643144379da25745918cb7fc64558de2892320c6f348b740be4418d228c4d906b740ae426cfa3583eadda60d643b0d427d90755a640d6b74188723f5741c32d0e505113bd0d5689)
(k 7 12 0x1f23e5212265eb723eab15607734902ab448ae8c7aac85511865596e7fd253230ccf2ddd2545f22466f1517caac4093244adccf33c745246f5e99e2658632c9ba245c9232268a3a5498ed0c7d1d25c99d570f0ff3388955851618690ceb9678b923a95a256e83)))
(k 7 11 0x2053e7d0fa1377d955559f53e9906930e32095b5d6e817c83b87fc3c963fd064ed1d282a4bfca34f9431f5aeab0d7508d755828a7c9b41add12c511e0f51d20cd74d895a0cd78c828e1e9b5c8b721c878ce4f9bd32bd)))))
(br 57
(br 183
(br 60
(k 7 14 0x19e9f13275126106b733c9358835df2b71f2c350b145b9de225fe23e2265685a1c1c5264ccdcb71fe2e6468da167d99e3a4187c99eb14f88dadc8db3c4cc2daebd0fb2f53e619121270b30e0e24c6f27c4f8eac37c91d35c48d8efb32c83a6e639af0b67a5442d7a48cb311b268eaf94f89906b91a7c8589af95b8991a44a9344ca9c919693ee0e7c966756187da7c4092126b0b3aa559ead)
(br 54
(k 6 10 0xca990de8906f58a544a93230cb7509d430d420d2c34a874a257a28c5ba8465a55628311b5b99e2f4a12547696e37a6616d719e619d21fe9fa0e91b0ccf3484a9bdf22164b3ec751f261cf532ad)
(k 7 12 0x4fa6416e8913e6bbe542c501bea258c749f216d74caf4264899187dac4c38386bb4c4f9ae6f7c8349ae6f1f685a0d9e951ae2e4994f859c2cea22483912a16286ba247c966448de2cc8e9ae8932a657a08d97cde8119e8323c48d07698de93186a10d31bcfa328f92ccea995689330ccf186a109321cd744a0e48d0735df2d31863ed0b67a0d2a49)))
(br 174
(br 74
(k 6 10 0xb11d24cb0c5891d2c5262c5fe2c4bd85a2427c44c757a2649319c891b5621e49961c8c858792e53e1747526587071ae174758e8812e489378890ce49418474d78d9f685af44fa16811d4f2cf)
(k 7 12 0x20e679e51912185a6424d9e4ad1d26e95b5d6e1f28ea12b7212475f2c35089f11d7c849cfe13713b44adfe33c6d8492333c679e63b1958b146b8b348e3a7497210f35d662f9746d34c6ba46599953209335e3a65029c965b9bc83126d78e9b51223a9327c4f97c8e9aef923a8793e6bacc5184d4f926cf032c74d749a24f2bd))
(br 54
(k 6 9 0x14649c64e921e3a8a341ac410669618299bc3a5968358a5474863a0e831d58620d6ea11de4a87d8785ec2cb76b8ea9910b33d02315d219e817c84a926c312a49b3cd21873d1d532ad)
(br 42
(k 6 10 0xb116642c83a469f3ea6416ef950b14518d74d82fc8cf91ee6bacd32bd0994f98627c3a52137ac44fa1e41b0e0e21c55e56316369da469f106c37c86921e339ae6f133348f940a0d9e95)
(k 7 10 0x2e4486164fa643e9d450b142ccca33d02bd0b7408b94264630ce92e4768ea99838bd27c4cb0d660fa3a9bdf20ea832043a9029b0a39be369367ab45898627cb121e4191f4edf6c383891a7ca3a4cc316c1734748d3e61a0df2474d70cb26e66919377da0d9e95)))))
(br 94
(k 7 12 0x3a44908367ae4136cf6b824c1c24c8e3a81037d153e125ae27eab1ae329bc1bd3620d263e5566d8ea245888f20e5b88948d1e4b0654990733d234a99e3a19e956b85ba8a485115ca3a892c53e791070fb8facc62b3e922163b9f73f0fb37c1c4194137b3c2429f504bb594491d12f83c85722cc8f8c537c1c418decf1863163b238c89b09355c7c8d91b449bdf291)
(br 98
(k 7 11 0xc327c476321c45b94613230b70eac33cc1c475233cb3c47632848554251d7ca8426d6e35d56505214f8fa19e6bc2cf927e1214224c9b3c8deb713e498791bcba254933ab3c23f3329284cfcba24c90a13433aaae3a8912333dfe4fd2313791cac7c99e151929c647478484fc5bcde122de332323e8dbe44a8ab448f2cf8eac437a3220ec3126b72125b8fb1bccecf3a8e9136b70ce74b3d0291)
(br 74
(br 103
(k 6 11 0x9135c3ac74162e92e44da263a6b8c3489bc2dd221d43b8ceb18e88925eb96baac338fa7d9ae2671949458c75d283044a7ca227c4fb2d02474ea79)
(k 7 10 0xb111d7fa3e6baac475f625e676badc849aea794f5b88590b749aeb744cfc408c32889f474b74488eadc28a7c1248f98e7928b0cb18c83ee3a3ed3eb70ea1ef434fca2c30a2338b718e6736ac613230fb0de9f42c3ac7440891768793a8d31bd13415b848bb45a4fb3c9d58707))
(k 2 3 0x912c4b9)))))))))
(br 105
(br 94
(br 107
(br 79
(k 7 10 0x7d9cc612140c242d262690a243c9224288524418696186de792f88fd2c850c242c4d13311122924d224f2174734888942acc1163dd1c22cc242cbe26123254c616f9098a2d12256f94a8ad25e953c84adf35f20c1a66a9dd250b15)
(k 7 11 0x4a91e7907b4890710b1549ae43986b24e7e83897c2df240c8544a6447d03499157fa6c10e22cdf0321673112854c92f0494e31926489a1a5eff4dacc5c9f22ccf91b6962562a12ab93e4c245447d2d122556517421f2b0bf1fa297298a24f21125f20e7c9bc9098522ab))
(br 127
(k 7 11 0xad0ee2448aab5ee47498a2a8b22a8543a6c438878793141c1fcd240cf28f33847c1d5a41d22ab0f7474ad2451e4c51d1569143acc1e4952663a26441c49c54fe24d0ab9568569673b20630aad22b716e4387926519918871a427f5990a441e4919090f314489ad14694c4b72324ee92f70ce0f289a1a1e2a2dcab12242a6d669f)
(br 92
(k 7 10 0x3e51526d3b1465992287a1c24c3090a874d826c7b4565e87518439e48795a7f10e9155bbc98859d2cfe4c4b3a78b39f8fb2b47ccadee2648aa62ad1267913256a141154297e5659a8c4c51291978ab28c30c741fd2a21526ad131308ab44a463eb7)
(k 7 12 0x2266228cab1edde9f12a519034ca1e2ac0cba3be4c28aa8dde102a313315156196f9519860f1d07ca7cab77a0e3ecb31671f5947da0e5263e4d1f2615b843aac3ba7c4be624c63eb789a448994748e6202168e97a469f9899c48c2469642cc489be68e7710a87779ee9b))))
(br 91
(br 107
(br 66
(k 7 10 0x22a9f0a2892368fc2427e162ae9f89be427e7b26240cbcf95193f40d1b25f0b53ae40fb4fcc44fe635909f23ca249531acd24f220e8ad253113f3da0e8d5c92b42cb384ab4488fa29e624fd2f8389f445314491f2369f10e378d633cbd6611f33acc8fcc61607f81cac92a5697c2df299)
(k 7 12 0xb32166d216732928f8526171f444e60fe39cfc59c7e0629c40d4e7907b3e48face7a915ca34a882ec1cf924296a3e893b93f0899fc1cf94993b4b49e2368991d8fcfc4993f8fa5b07216f9308931463ccec0bb1d518e91e53f1f8a84c9225d23e8981a541267340874a34368f74f27cc25c8399b5322649f22b1111e2cd322cd1b033c8730e65b05f95a0e4851f9fa4c1d27b9f87f59c0d22ad))
(br 92
(br 86
(k 6 11 0x854990348842cb142a4c81a44bf310c247ce610b95a7e931ed0b2329618442d26659cc9fa1662a4c1c205264cc54a78959315250a65d3d3f3fc3e90b1f228992c64297)
(br 66
(k 6 9 0x2252f08917e5e7fd548c8f9308f73fd1f23e7face7a4c46f1f229e625d44a4424698a773f53dee1668d1330b2c63e52412731538b1175465f29229e62891324889933ace5f2b)
(k 7 9 0x10309e47e072b1cc6591f3fcce9712e2252323e973384b93149ac63a7912e8187fc0d6609a978f87d12e81cc4979237facc17d2e0f6399347759c7e7a9123e40c47d1349978791625192e618e8b11ac49a06fb4184bc7d2295)))
(br 72
(k 7 11 0x24c4c4f9256558f6e989c0c7ca62850739f82dbe65a0b22fcfd264fc8589c1c48d2b42bdc74a120ee4d0be1025f308730812f9668d26ab69213e91c643aba4224974f90b91c252a12a19d5a4d2124ca140eb5d4f9327789c7c4667e989662ccb613b84ab4f6134930b34ca3244c0d56ff)
(br 127
(k 6 9 0x224972149fac447d034c8974ac7421439ac4959d8919e5969f10a49ab684903418998989f6595b27f4b0f24c88d2c6133b32ce6ad)
(k 7 15 0x1330312b0704c92b0312a859786127e8511910b97be50a9f0cb83a5e22a4bc763e4641ee3e65ba4f94fa540f23fc0c1f2989127f958892af2b4ed0b4fa165e8384492e9f4763e9913e749034cab4fb1317132d3e12ecb5681853f2323a28c7b4fa5d2a25c9f05f46a4652566166752c52ead3992b47c539068514620d3e7d24613f233e65643a54419964ec1d4b14b9672b25692a3f2339ab5ef09)))))
(br 88
(br 127
(k 6 11 0x3aaac9b0951d59681888a0665aac6590f476069b24cf242a1c48cad3c898b2d0a9f09515a4f9c4f6438aba7ea7a0c8199c3cab53627c47e1250cf242ab5660ce952148fa628890347c9390ab57297)
(br 92
(k 7 11 0x29cc708724cab7787b41d8e444931268199d4e7912691891c7cce9721e126677787b0ce9363848e3e674ba54538ef43891bbd1f49897b1d060a398b1c4c54659a1c4bd0e85a9e1e8510a214f798a0e2630710a45c8c519ed8e3bc3dd1f41d0a6f23eab1218393b7b94f2433b77a4d2ead)
(k 7 10 0x10743c9d99681bbc28d8e246cb3bc32e462774732df2c74f90313e8541c42a06ef43d0f130a7878ad18a9f25dee11b3177a6c4a86712a734987d246954f8934b821e573b15b2347c54d3b9584592ec591923494958fa7dee166a70e665843a5646c70c22cce62cd0a9f878ab11f4990b4712627c933c90a4bceddf09)))
(br 85
(br 98
(k 7 12 0x47444c4c44c2489c1c4b844d1c9784843e128943bbc4c87743d1219c8e9dc873c8894744cab4224993ba7d2eff23e4fc49cbc839131fa5a2a10743d1f27cd29512f4fe2687a3e89265460d2952645d11f3b91549a24f241c2249f9dbfc14938955322649344c7d2ed7)
(k 7 9 0xf2ff3bc91a9d0710977a5c4d8977f83bc7c143469363e976b90722a47d2ed756acc43cfe43c673c84394f03488ff23e7fa452e19c224f24f0898f9fe976b86124443bbc7fa5c8a8ba26512d74a88a9de4c60ea720e41cc222e2ad70b2b5e3e47c65cec90c8dde2343c8c2697fa5d5ab9))
(k 6 10 0x1aeb309732c1971f4fb1c24d2e22a91a7d96ff08dc444c6b23ec7d3e2629f24c49a5d8ad756820642a1c974cbfc3fc87c443989f4bc7c21e5e4951b4f91f7f887d2616854cb5d66ed)))))
(br 99
(br 92
(br 66
(br 88
(k 7 10 0x27e91826a66627b2cc6787b2163da8c57d4796a9c91a5e630f07b5192629c35a623d966934689fa4d2ef324241c969ec969bd4604d1a65b315385ba472d4bab446d2f4fc126630f3d8c30fb23088d3d3f4c656b72f88b2627dcb59e83)
(br 103
(k 6 9 0x25a0f70f3ed069b2aa44425a9b3491b3187846a2c888b3a4c6de6a713625a694b82de3e44df219d2d98cf51aad)
(k 7 10 0x37a4ca70989ae6f3d92e43c4fd1b9e9bd664d15f15d2e4c85f1ec611554cc550625c3d9368107b0f2979ea355a29e9facc9fa5c9fa36f979adc539f2256455069915a87a6c236626ba9cbe13d46a9c87a6c4690f41a64f623406f6b87b87cf51aa70a746a6566236d743c47e5687c8d2ec3)))
(br 70
(br 60
(k 7 11 0x33c4659f4b1363ccb733d074f9cd0307b679372933f79817e33372232d2932b5ba5c32d2e1ecb30f697618569ecb3196358f6975b8ad12e5740c59a3f4967cf441d3e33d3695907262cf53847e9298b3d0727887a6c9191f48d9e42e0e9f39a062dccb1ec35e63070d783a5616e65a7cb7ab2ad8f87b87d252eed0b3a5a063cc338f71d498f32dc90a227b22281ab52eb1)
(k 6 9 0x107589326589929c67a7cff4b16f030f62ccb74c8cf43d3619e909a44d4f9cc67a1e799ae1870f35cf327d3227cf35b835a7d9697))
(br 74
(k 7 11 0x8b30ccf2dc444fe9f0b75186932d3e4ec6ba4ccb309bc33d26819961864fc9dbdd6f15206cf358679a5037d9ae83083bb53e1ed8648c76c1d6e16e3da6c888ce3da7d9e7915a6185696d2332d6e0f6810ed3cc443d8909ecaa6906b8f9e676b2d3e3ed1f4b56297)
(br 86
(k 7 11 0x1063ea7c81a641dacb4f9214244fa472d589320d63b5969f33c42596b73ea5c21e83659361154fb2d1613e5b9f52e610858f73148ccf32d3e30c349da9f11f32d3eb11361a4514fc8c1cc8b1a4589dacb4fc1c20e2211fa4a228125a694db3e968187b2dc11cb7889969f1da1ac9b11f46e6e909ed9e6905bcb63e8192d88ac52e79)
(k 6 8 0x4bd374ad26d71324fd4635d2f3b0f33c92e20d4658d324b452cf228c7b4ad2f1f1573c843a5e3e8ab2d3f31)))))
(br 97
(br 86
(br 66
(k 7 12 0x27644e3e2de5b3126a4b6daa28a720e631114e838ea4ed3f1373128829c9b9897c7b23e4b51f9fb3c98c1cd3592628888dac95925e96d1476cc4a241c7b5648ac448a9bc27e7e4acceed34d248393520f598d86f899593b63e4f44f6e35146d2d13db688326e8aaccfe46e923e2848da0e6a5b91325a9dc6cde565310ea539a646f9)
(br 138
(k 5 7 0x1324a8379067d3f84a9bcda690d2458e9308749f28322cdaa1)
(br 165
(k 7 13 0x74c8c4c942b323ea4b3c3488fba646679848893211e45c6d1347c8fc8dd26d0b744444d0b3de5a8888f0e6b78f97e621632d47d111d2889b48fa5a8894646134a1598919a497c445253e439115651f1f679e491a5a246899e5422465b9e63ef9)
(k 7 10 0x4443fa5420e2234a7c08d8fd8d2334a3c13f48e126d41a8456cef5095f53e5a43e564b491bbc91bde7619e8d1dea18f89d90f9584691f2d919a4424419e49991c44424e94688f264953cc7ca49de41d2341a86de73))))
(br 88
(k 7 13 0x1e44993d4ee1223a933c847dd26d11d4993279a5895a3a933095b464e924c48d1f4ae8a9939849a3f1d3cc4265a88c3d2e8d11d20dd223e4ae7e87c8e12424e911f74d2d1647c934447ba7e8fc6483a3ee90da4fd1f43cf709398e925a8f83dc8e1f094ba547da769793f22c7cbde464453b8d85720c1f45f5ba4619e6288a649f8ef33c648d9239fa3ee995898cfced445e629c9594e5153188a661e85)
(br 80
(k 7 11 0x1667320e611d284884adce62dcc26d0e63a4993692e11d424ea79915419b44f8ea975ba54748974c9f21d49791112f46dae879be924d21e37a9d6613e798831ce56991323386128c6442d3e79be56e85)
(k 7 11 0xe94744ba7c91a3a26c97127074f9e424e123c84b3489712e691e5ae1e43cc74d774a9c222974695925c338f243def313a48792ed74292f09b1f44412ed78f87991f6b9344c5599fa3e752f82fd24a493488a9e1e85598b31cc9706d8aa54839f68d891bec2fc2c3ec6d634f8ef2373f7984b9f44c67e830beb395a156e99))))
(br 107
(k 7 12 0x111042d3b52ea28dcbcde850f321d0a1cc7988b97a164ee36853792eed4cacc3992e1427308b46e2297798a5889d650b310de88a5c4b9313c84b9e62242d1b0f27b1168da5c496b30742bb4898458971f0f242cbcf3a589712e790f27ba1676214358e61353d1d50a7985be53ead)
(br 132
(br 88
(br 57
(k 7 12 0xa2c7d1108f7995b87a5c9196e8c885a8c8fada841dc8f8e9e6930a1a387d1b6aaa8850d6cea1069f0b6508d28fb79114b52ead0f223c88a7683518691bd3e3e4459b5424dc9dc7c1d63f570772852d1ee465bcfd0f4b8799e47d1b526c50de1e7231966f24cda25a88c8c879b44451e49a34f627c8f9ec21e7b9187b55d3e79cb52e95)
(k 6 10 0x7912a6d11f468a110693368f27d1422851a4a85193f1f32ca11064fa4c5091e4f86d49dbcfa6112b4f95733e461ec9f2b63e4ac4a9ee1e97))
(k 7 11 0x7b0c58894323399f20cb91a1e9f9a41d4699da36f94bab40818f83ca7e2248d1f27a62cb4d27323e26e224445ae7b2d34a5d5acf048ce6513e43aa5c3683fbe4c248d2b2567f464e68d508cb0831e4ea27d02205422463d99e61469cc1963cd6432cc27d3a84d11f399366146a5d5a1372309b919844ecb65081d63e9b9183dc7d3e47d1321c9b65a5d2ab7))
(br 77
(br 91
(k 7 13 0x91a6425e827912ee914233d8a33dd2830555090a3e4f29f1320fa6d215f27489fd1462d647c9f4f2ad0794c9421de97a643090a81a350610a990617ca2aa14f87c9326d1234bdee9688333924612b21f31f4b91347c9f2268fbe50b4bd41a592f819e55b310e94a861468f93a54211a731b5323149da3e9512a33e8247dd34b25c97c0cf31d)
(k 6 11 0x2693cf248d1342ab414b3ca7d5aed088a5c8ec6c469022149734cb45252d4442af59136931fa5874c7c4c5594092334cb4b1a3623e69a5c462625d1f8e9e55acf))
(br 137
(br 62
(br 88
(k 7 12 0x81d044c6569310683a7c8389f24624ce64fda442d444291f55ce6819e6629909dadc37a4e7e0f351906b724c21517237799e08b91a0e854fc643cc83498cb14649c0eda2dc3bde69327eaef9095adccf518499bc2856e4999e8336867a8c9321e4fa846788b4fa0cc227c4f99e8312646ccb4f9bd0ae9)
(k 7 10 0x8532eb22848527a8a8eacb7ca7c4693e46d2ecf09f32c0f2934fc6424ccb4fba52a196975688d0f29f13f8ea5e4690725d3ee91151891b4fcc23cbe54229b3f1e4338f246531214939fcac428974988aced0347d471b085455460de7f39c2d32b7))
(k 7 10 0x4a98a990cb4752e0c28d215f2a114243ccf398cf8192e12d4bba52a28c9f1f2a1050c7df24b59e7311647d3b24ea296a5d8a43c98cac3a93e87ba50ab114622d3232c8b4b8f919ee942897142670cf74cb44ba2c922c4b71625bc8c55d0a47e9681be43cd1665a5c85b3cf2ad))
(k 7 12 0x4ee3e91be53e0de919a491924a592e8f87dd1e067967ab41243e60679568b34648aa3ee911fa586165be5423145463e9711fa8c544ae3e97c0d32b720624c979df3b1decb0339cc61468f24bc7c77a3f038c84b8c33712d4bc7c8f92325e5b0f749231969da971f23e97c0df2b1)))))))
(br 107
(br 91
(br 129
(k 6 8 0x2e88d44cec4951da8a5b5f33c2658a4a91d25af9509372a23e65b5f46c7c284f64ac5b7c8894a844c74449ec44942f91f2996289147489a3e8e9f43e9224d9372149b39c651b3f)
(br 159
(k 7 11 0x2124894947e32a122a23e33c5522951321263dc6542c511b29b1348430c6474a33159d890c1d139683ce568d9fc839374ee264f508b92574b11a50cdc4acc28aaac629093a4f94a8f95c96e3e7d07d4c9194688d07f9bbe47b5089dc1c9d8f71346d062e479be4b685)
(k 7 10 0x33d4753c4fa5648519979378abec2153e27e6f13024ea3499787f27e7610a46a7e5b0720e8a966256564ac44a2a95a563a2acb312b2b7c93e122b31123e52b2b46c7c4bd3224483a658a27c4f13e612921e623154a91f33cb91125c8b34ccbc455062cd074ca7d0a474266574f47c2928927cbd420b71f167111668509e13d12838730e67f59a851b1b)))
(br 98
(k 6 11 0x40d2e43926cf27c898a113f3b4b60e2249f4ae3e2268fa240fb1f44bb4449741424497493a5a2a6912e999f84cd24a0bb4a9c461eab)
(k 7 11 0xa742a068d25c8712e12f1f0be46d3f76cbd0af311a3cd1b428ed3e47956a7c43d1b42a2246c40d2e3e206062148da971f40d1acf04ba15e625c1e65e54d2f9fbb5264ec27b3b47d114bbcc4b8f2ad0f3959f60f3494b42a9493cc7e968dbb53e20e9791541c4fbe63e48434cb43092e8ad241ecba25d124fc7e7e2a7494461e950f98f81a4bf4b4543d8d2979fa1e0d2614fab556b9)))
(br 92
(br 91
(br 66
(k 6 8 0x12f599e47ca5c1ed2e45496984de9127e7b88dcad032633f3de5e8306f9587cc6cf70b14bcfe3e3e5def3)
(br 94
(k 6 9 0x838a87f20c37c7df26111541a648a8c28120e5989523e7da7e2a7923e59877a7f31262f9308818e7317684c65e6724e2a91)
(k 7 11 0x41cef40c216794f9e64ac85cfc85c0c24c8a5b48c7c9da3f1912e819039791f4bc4bcadde27cf3111119593e27d2b7b91d445de4ec8ac45033e888a7d037d94f04bcad15338f31d0ca194c20ee9d9bcaf8f79d9e62a1344249b3b4ba7c2769f4bbcc3b9215262a1573f8185b4b84fa0416e7e5daea463e95)))
(br 123
(k 5 9 0x2149f0c24b8a743c25cac9314ef342ac446d3b3ed264f9f23cd6628b2f0a4cad0e4fcee2abd)
(br 119
(k 6 9 0x15ab10673daf42f68e930c28a8bd41d153c83ca13334ba7c4c57af310f3cc4c4be44d1cee0349e62aad1153caf50e0889a4f2ad4b85ea44ad4fc98c3e0eab)
(k 7 11 0x5ea22658bd989662f41dea60f2875e9db490873cc462a084acc418df3142ac48a90b598f342e62bd53888bcc4263e96a2222688a129544996ab4bc3c2149892ead5889d841cfe17312cd7a254a9ab5562e31f115a9b2d19061348ed25c6145596ad0fa2ae3e7da54488488f2ed0673cac6962544c6e243d2cc2244798aaf53f07))))
(br 132
(br 91
(k 7 11 0x12b33cef12b33c7c9592b2463e1847352ddea10734392e498611e4833e91f3bd3f3e436a5d421574b1269744922c509da16611231f9f850a3ef9a5879bdc47c9a9f1de9b0818fa452e951de418b32be379067d0c2954f83e53f95bbc53e56f77987ca552285)
(k 7 12 0x1117998a3cdeeb310f4b81127cd2d0e4bbbd8aab0c5214a71e655a5e1e14727a1c9732dde18a7325c79a15eeb1044d0b4f9137988787cb4439f50a47c3988742cdc4de262161e43cef888a296b21cfb37067a59574725e3eb114e23e879a52e21c40962731a43090a2a6694b9f66ecb568349565665a224b188927370d24b511589574706f8fa2249a5d8acf))
(br 137
(br 91
(br 72
(k 7 12 0x4f9de7b1de9b25b2b2ac4f99e3147ca85de27c4a956f98fd2c22a7ccbd424ad8a3e63f1b18a18b492a2f99792b4bc98d1dde8fc0c18a44cecac9f2933e9562be93106af9ec499425eaaec60859dc64f91f2a147c55a76e91d28c932c5a695f23ef39b847dd27c9f6173f)
(br 62
(k 7 11 0xef131778591e59f030a12167e224afbe60616433a7e99206988ab889e42c4ce3cc64f977cac3b85927e2c9e5264acf90c33f2327cbbd42262991df1927e8fa5ef981c744c9f225cc21f2b12c69fa369942820e93a592d3b42cf29f03ccc52b1132d77a3618a4cd648fbe67ef3)
(k 6 9 0x1dcef0c577cac8f8ab77d2c9795f4be562932f47c3bd2f47cf2bd8ec0c9f85ae62a177836a648917a629644a8a1468e93e57a6111f4a98a798e84bcfde69b)))
(br 103
(k 7 12 0x2071fa8be48f88740c43a2a9f989e43a63e65a06262f93a55a3a50a32c5051b0313e0e941a7d0b3714781a1c26b5365c1cfab126e4fce953820caa1070313e614690b313a48793e1636f4195a8f9d279438f91064dcc522bd0e927af922281ac4fa2ad2a21e4f92eab4488710e6912e43c7c932f42c4aba3c0cf22b24de92690f210e79a49378caf522c5)
(k 6 8 0x7d839f29f0839f487a153eb11074f89f4b90f0f251d1225a89a5bbd0ec50611e52d2460e2327c8c527cf2877791d3bc79c3d4ebd)))
(br 142
(br 91
(br 72
(k 7 10 0x2cd2e4d1df03232749f2a10e927d02142f9224ba950958f9de2559e2842faceca524994649a1064f8e6f9308672649ba3ef98aaf41474fe07593c8399e6320df071667325e77a3f1511f2f9df030938fa5d32c5)
(k 7 11 0x10712e8a8c31f12d95956ef0778392b8fd2c285124c8893091f1dcb33bcf2c511f3989904d339e62a3a4f9308f926412d6679a5af426299256f95265e4bdde3bd498f87ccbc51cf2ef1431f5ec0c4fc674c9122c87791f3be06992424fcf981964818ef50a24aa23f03206ef08d2f4a116df24490b74cfcc21671f0958fcfcef23e77c0cf29b))
(k 7 10 0x13eb30a113e77a1e8962aac51d0e3bce9568a5c1cef62ac4438f31ec6f22a4b6168753879a6c1574781a2a7ca1dde22a9f08c9f24f186968783af423e8190365d1d6232c8fa067956832d0b30881b2c7ba3a34a5a1651e06795e83091f3cab447ccba3ac41bcc221e8d9bc61a3af5362b2a3926c52068791b9b827c974b8392620c6f296819e48dd2481c64398c2f9a3af522cf))
(k 6 12 0x2cc779eeb10408bb0b3ce1e3cddebd1224b53f1667956859ab53f859e62f45897b3f10eb387b3c818857b91f40cf7aa9033bc5256699ac69f8a4d1d0b8196b77c7c8fbdd223bcf74fde6b7))))))))))
(br 132
(br 93
(br 86
(br 91
(br 124
(k 7 10 0x1fcc7137030fea1136cb0f72bf1f4fe4a798c31038ba3ed727e8fa6e865b1479290347ccba19e6871de8b9493bd42236a1c5cf70ba2f8df3f8189f9ee779755e4f51b13f379ee234e74d2924a9632be5b77d0e3e911238f92b4fc95a47438b865c7c5248339c5cfe2048d4896b2075f48c9198c4a92e47846906733fc5c658e64abbe6685)
(k 7 13 0x3fd1f4fcba910f2c313d488c22142e9e5860792d92b42a3c9b5897c2d87796d1a3fcef0efa6dd5422345d32c4ed2b4fc43987437b8c37796c4ab1cf24fd210a134cfeff050d875f4ecb6ef4285b21448c4f5873f5365a53477d0e2a5d1258f9fe2bf4377a35227b1961e50e1863a09e5b0f28702dbdc63c8cc23ca6c428de3dd1f3bcb6914687fa14514ea3ca6d6297))
(br 97
(k 7 12 0x7fa6cc53bc3a87f314ef14e48d8e7ba6cf21fe4fdee9b3bd0a5f063c7cf33fcfe27e2872d4461e10f438fbdc8fa22ff468f7628f31ef430859aa231511a508a73dd0b4d779ec26d8e091a1b5cc78f88fd0c62c8e2e4fd1f315ee31c4a96c50cba47cde91215def9)
(k 7 12 0x4dc8c3990e25c47c8c873cd3669bdc21cf346b1c21c21f2d469a6971458fa1e9b1368f91b5c25e22798b322e3ca5d3625da6ff1113ccff4bbbc81a224449787846c44a11114bb4c4bb15fe0ff4b848c7df28d21e2463e445fed311fa1a22c56b83dcdc7cc5c34922a70697fa5ddeab)))
(br 70
(br 91
(br 124
(k 6 9 0x3bd1715491214a49de4d9176b8ef5254d48a847983be6317a68ef0b6f792cb410f338b9ee26ca6b5e7f031de438956b85592a870fed73d9231f)
(k 7 11 0x4449ba3f4d1ee9f8857fc84222a6bdd1e8f9fe5b0f3b0a9a47e22c72be8f9257f839a8c910fac7778ff919611de8546ca18c32c65b259f83bd42852469a7b2223fcef4fe4aa68a71752544421c9b8189b445426190855b149f85555f9b956221ce9aa13f91f29a5353639bbd3f51a24495ee7791b0b6552454d18e77c963e5344882dced3725818793144aa1c4ab0c3debe8f94b7f9de9b8890a97))
(br 121
(k 7 12 0x88a7c9d8c52c65a1549150cfc9684b8b1a3a472d92891cb453a84ba25ca742859cdc4d986970e661b1c4c586a788c3c137494785d2142ea22c72453e28f2d1865d25a8509b5396261c461ef71861dca74492e22463cd51151e26ef0891ec910ba55509474ec5392f330f62c735314ef33cde2227c4bac50aff)
(k 7 11 0x7faac12d8798f237b9feb1156a311747d3e47d871b045eda8f11e35c958f887292d7879edee26dde12e59a3c3e8b67b7f8ef07d7f9ae9728c8985c9e44c48bd6cb6557f9ed5622e45d2eff3bc3fcb14ba14878b1cdc4deb717315fe4dc3ca9c53bdc9bc3cc7779ed8711)))
(br 98
(k 7 11 0x254a112aa30774b44b4d2913788798e5d50bcc7f94626eef4b62221cef3fde615e1750f0f23aff748ff28c9ea5b111fef30af25e1e475fee94a942ab0890f695888892ac7ba85e62549112eff74b0c9687f11f3bcbaa326ee90aa3f947258e83bc742bcab9183ea7c8e9d52e0bb1d7c9841d63a9692d92851749e52a0ea4d1ae256863fde65d50816d2e749f44b9d291c7522b7)
(br 91
(br 142
(k 7 11 0xef1247fc8c8b92b778a38fbe423e7d97c5b4088fbecea3e45791f919969703d40a24c34d0ea3c8c21025b48cf92a9232244d95e6ba046ba3ef91ec947d9374fd337f8890c2319623aa5cac8971dcfb40830a5d623d8fba4418b644942106f930857aac57a0c1fdf23d96c3da85225d)
(br 62
(k 7 10 0x21442ac4318d69f0794f8e9215625f1fe50e7e2224289f9ac7f28cf2514fc5450dde50d3d9f91119c409848fa2279a76a327aa6849889d23a9ad3e971465885705ba6ac50a1df431ff4d1fe8fba5227b)
(br 150
(k 7 9 0x16240a1461962495f2610d73d91558d374f9e43e49f40a446992e1d2af2889bc448523ee96194322e8fd347ba3e6bc95f23a46ba15623d10a1d27b488a14f8af0ee3da8586214419847f28c45da641a45f25d)
(k 7 9 0x5132c408a29f1a6508f2205227b08fa453e3bd961025b28c1ee3e917ba5c928cb4965629b338b9330f4a1a463ef912227c4f986518a834e2e8fd0c41c94f37c8c33e48a93347df222aa13da448a9f235c913d9170f69122f3369844b0c7b2368ba66f941a169a5d))))
(k 7 11 0x146f747d1b09777a2ecb26e4d49b8789b2324dc8dee535231fc9b26e91c65fe1138893b4cdfe9777bcc3bde6658d325dd225c4b52f1118e1edae7fba4aa3fc57a1e630faef13e43e467fb4d0ab11de8d8ef23c779ee2243c9abdc50bbc5392eff7987f4fcd71238ec7c57936ff748579fc831f277a84bac31fe7481f5fee98c828ed78f88ea5b2387ba5a627c5d28c1e4f651c444de2212f1396bcddeab)))))
(br 105
(br 86
(br 91
(br 127
(k 6 11 0x55ce740c8fa474b16622a7f1e4529b4309254a606910da0bf4d2ccfe853dcec52d3b50e0625c91c75265ecb340dceab22213f1548676514952e63efb14a2142c676919b52620c7f1e43fa153ecb)
(br 115
(k 7 12 0x63cc4b392a2b0b03f95e4f984855292e8ac6c8a8ba6595e25ae9a783d92e53e2a7d35d3f130fe4b8cb4291312ecb3e83d92f13488975c8529846bc5497246931f0d714a3eced1e46c4945d5291f3baf93b51d5f03)
(br 123
(k 7 10 0x48d331971f22f4f10352cec8fa077707f528959fcc7398b91ccf212e2fa4ca592f1f2be8fc0d2212ba293b8196c2f85f2ce3e911639daee4ed1f45e9a7f42a349189597e9e2549325e3eb10f6418be049a28fe855288fcec92cace69f)
(k 6 10 0x23c9f2bc25b157dd3c3d9312f891444488da9339840a4e2a24495c452e4b607170a52bd3e2bca54a87b25d7225ca52441850225cf2488914697c31c7f4b51a40d224bc4c5792252a55d31f))))
(br 115
(br 89
(k 6 9 0x27a45693331154cd4ba4c7c8784b8972fd3c9f8bba4474f225c87d6c9a10a9f2bc4292ea4c7ce3431ee8f89d9571f4b854d333aa7ca50d242d0f6bac50a53e0725)
(br 101
(k 7 10 0x8508b13e791266da591713343cbe9f09f24cbeb142cc414b8f87b99a2cc21de8ba8c89a2e37a1ea723617eae1bd4617c7b998471c50b87a7d0aa50751fe694f94f46d1f49841a8c29699d35538fa2c4c533b893334a154b1504d4eb170eb1f559262629da66a1c5d1b15f98acf1307b9981c87d34d34a1d8c71368a342c7d4a97)
(k 6 8 0x45d03206429ec26cfe3dc37a8c9289ba1a36a742a941854a28c3791f35d0d6222e9b7ba5c2268b23d4a1ec1fd3646d1ea58186f2c4a52761f6369f4b91b4449991f8da962ac7)))
(br 85
(k 6 9 0x11743c87b5c8b91124dae117a1a4c5c95792c0c4fc452e22e7965bfc32d4a197178a94324c49b14276bb9f65617d3b8f893184792ae758bb2d2eef)
(k 7 13 0xa1a22aba660f67f42a5c5786d06d9286ba19c52ec508f27deeb315ecb0a1a62ff48d365180cb98c5d2337bdd0f3bd4e0e68b638cb1967d0cb45c8c639ec63a943fd9647ca5c4566790a58b9fe1ff1728692bdcd759a153e48c246858d9f69f29e4fc5c48c95c5cde4fbdc215112953e3a64635d271f1111ec9b8bbbc909311ccda21499a766d928855143dccc499666da1bfd2eb1))))
(br 82
(br 91
(br 142
(k 6 9 0xe912e309221853e8187319697245d31f0b63ed4b3f92e50d5e50e0665bfc9e839d254f85823ebf43819fe0cb4b8fe9f14d9db1e3ee7)
(br 79
(k 7 12 0x3ec41cf4e2970e28f87173a8c388718891f739fc3f9124a8518fb3f93622113494f73b0fa38c6c28e930b7388d9f6859f55e0f697659845995e23489a3e85cb5ce9127a20c631ee665348bcf52255d4d2443dd1747cfaa38c83dd1f3ee5a4d12229cb232d3b51c8bcace33d0892488b97d467da28891f6712162169dcb53d9592b418e7899f4fe85)
(k 7 9 0x8f95eb142c42a3631e4a31e3ee711a32df23a4b11464ba363e32cb10b62150392a35ef2b25640dce25c5169e851f27f8b9177fa0c598b62cd0a276ff2ef1f8193d4b5178592d40d177c93d0b342a06f722e81bfc2f8ff1f4688d2b240e874d2268fcb5ce91)))
(br 101
(k 7 10 0x855187b91d77a8c854383ea8c8b638f920c77c752eb90da22e1e39c95a3aef3fd0e4750f5391d43d8e0fa6107d30a8c29c71878e7968e711f73a2ea31cf0f3ea153eb108eaac4ba3e9f77a1e475feaf)
(k 7 12 0xef3fcf7147206ff7b86d25a8ea44ad94785aa70f73acc216af73b1c25cc77793b7b847cc24bb1c1b69e27e3e8790f42acdcea321e8b84b89ea0d0f42ae5cf1b07b23cda63892a66e7a69451666d31e7a14658bbe560fee7172ff4182ccf67315650dfe286b373d7456d4e1373d7381ef5b9ebfcadb9d66858783de5ac5099cf5fe73acd3f11042a9e1e13eb38b812325a3a3b0b45c5764a8ec3dcee9)))
(br 98
(k 6 10 0x7784ba35fe6b8ef35d4610f9894728e56ef28f2d12e21c439b49777a36221471712a4451257c3dd2ab13e0dad74b824dde7b9af2544424dae975191724657c3c4b9262467d4fb1dd2b1)
(br 74
(br 91
(br 107
(k 6 10 0x40c2168bcb49e144b1819b4409624b512851fe46e9e52ca6cf63e15e51ba65628c9f23e7ba1c5445d039594706da3c2d0392be449a3e4890a4b55f23)
(k 7 13 0x25ca6abc3a8e991a2a2bdf32b29a74851e3685b9d5e830fe32e9e455d22bd0b14357c0dce48c51c543aa5c8a92eb90718a9034babe3e2671548dff1d085918810f246d433a54d3f95f519462a214f7236e77c844c5f8db9c28ca2850759e88330b2d2e46d0b1f6ff246534408a2718a8634bc7d5e9f1ce40c50cfb47cba890c623f1d40a5e9a23aff23ee991881d0c4ad0a81bdc89b9df291))
(k 6 10 0x65a7c51996b909704bcadde7fa1eaf65aac13e9706d23e7b3987b4bc8dd210f919fe8b2bc4f92387a1492a9a748e73dd1f256ef499fe2bcc7919b596b1))
(k 7 11 0x26c4d90f4cd668512e3caac47e562365f4886ba141674f2fa447c9667f5391f10348bfd56b714e6b90f1b52325cb318e2ae1e3fc5b43cc76b9ee223dce747cef43c87b5d460856bc3c438e624c4bc8daec7748429d24adee42dcf4f23a5192f1f0978ebfc53cb6246851b52651b5d6eb1)))))
(br 99
(br 86
(br 129
(br 91
(k 7 12 0x39c9b1368d12a47937151eccf1423787346a943987b65a5c4ac952768f3781ece79da3c9d8f9afa8e77a6d0629a9ba0c7d1cc4c5ce7ca6ca55087b0f67c962731f2cb4b9b42a2abaab3b51e6223d1f5999e11b496bf372629ba7b5751df2792569b9579d88fa348ab9dd223e95a7657e6e4722a67976364dc92a6f5f0de4d88f33d065d10b7c9cc4d9f69dbde9a91)
(k 7 10 0x45c1fcaf9b92537c2c0dec58b86f3bc8f85ac40f67c92d4b9667913659951b5a8e9146846d25afa3446d25afa6c47a6e4b64b0b24aef52b9c5acf685862d255553e560b11ee56ef8893d2be62d1e36cf))
(br 138
(br 91
(k 6 9 0x7c9ce9709db9d1e13fb8b9d3681081294fea11364789527673a3cde1ce8f15e65a7c2ba55060733f9d4a55087313346dcea54b9841867ca0d5e2165d5089ba66fb4ed0b46dce91)
(k 7 11 0x50c5c85b2c9f1132be6a2be164453645d332162a71f77b2c4d91e9b89bc2d353ec6d4ae709b1b5f61377d9fc244d2c51538ba262849987320c8f9f9a6469b74853a3c3ea5c2267d1fd420fe3ecddce9b06f579424ddce918db3c4a8e70fe4dba4ea0ff175281a50623d429b256ef3685d1372329522c3))
(br 75
(br 91
(k 6 11 0x3dba44d9f695cb43d92b399364b4f2294528e6b136c443d8ea3893b4b562136fb46cef45d1f3096c0e675294fe1dea52c68aa123e1f6361ee7647d13a7b9c9e8388733d0f661528ef39ceacb)
(k 7 11 0x43d1345cc33524a6f1f7110ea30873a36a2234739d43e9ce619a98a9f10e4d9238f83ca344d9de69968ad91744d367dd3dce1cc9b1de6988b3c13e67cd4c53be2246cef739350dac58b87dcd4c596ac48f9ce39cc211f65b9d3632c44e7665bcc3d9223f93665b9ea23cc3da9ee79a89bc44f9628cf39c95a7645bcc7991f73b2ddea5))
(br 57
(br 183
(k 7 13 0xc50f27b1e6f919612d858911a58a6f04ad3e47c44c28d13ea179a9423c7b1e4f3468f747c3d91f231d29f2468888f52bcd8a27c8f32c47bce16b111f7d91f4ec79d7d1a3cce91d2799e66a27ef3858f94d511142a577b0c3be7a588799a58a57a22cf09ba3e799fc9b8e98fd167614aef246e90da1bc5b2854af39585b2bc4dde6a185996b7)
(k 7 11 0x798deb1246c303d91adc469ec3bcfb19650bcc37895c451f468f6b232c50bccfaa50de3ed063ecf33a51acf1865b8c32c4b791846c95f22dd664459e1024451ab70d21a67ac3222cf22265ac47a1865b90b67cf4c50ca2dd4f888c579ac65a790919a4fb9ba1e284699f9de142b729445ac4fa2173d31479a165bac65a6d))
(k 7 11 0x79a7c3790665adc27cf746845ba646c311148d861069524473a1661a3d6e6d16223d862456e1a4cb39d3e7b06b16d1e1259da26e71f67992b3ee22c33f88f244444e73fa34f60df2342c4addec32669ba563164665942f31133f9137788995f2585b9d16a511e27c8f1868350899a3dce42c314b741bed5ecf)))))
(br 82
(br 121
(br 75
(k 6 10 0x13d0e691ac5510fa4b5873503ecec932866e08fb7cec9f73c6495a764ace6ef15746cfb0da9ea5b2b889370d7130d6953bd4246dceb71de27ce73bd6ecb)
(br 57
(br 174
(k 7 11 0x2548b24c739f439cfa8d24a91a562576f24d1b493149ba56659377396f39d3f3be771d0de508e70ef4fe56a18e8fb0b7268baa13165a2844ad238891e50dbc58cb51a5512625685adc5d5093b4ddce9122211eb730cde444629dc934692d495ce2dc4a61695a3d426d)
(k 7 11 0x13d4747d23492a3a23c9524cde1f48f468f41cf25ac93743d3f8e91a21677cf4afac4c5969544fd518e93f49523a69374fcfb4ad0f9e8afa16b116285b165a6d137495234cc929b69a4cc24d8b251f61fe6e223373ed1a2be8d2d8df2b9e87dcdd2b27e77cec9988f9db9e3a4f44ad6e4954d1427d92547d2616b12164694958b165b6f))
(k 7 11 0x9523dcea312618b2d0b2934692d1673723692cedce6d12673a444ad374589bb9cfe22c872768f368fb284255ce5098a5d1426593773c76b216ea132c0f7378ca3ae73e84f9deb14984465691a4a6d0a19b86d9286d91d3418b2b379433d26e9981fe7b11959110f74d918e724e4a8d0a19b8a116c939d885cdd330f73b73c76de61)))
(br 101
(k 6 9 0x4fbe44fadc1ce76878b795bbc4f89f5888ac749f5ba8412b5ad3b77c743da7d6e9712d4b88ca165bcf45ba167d3092d30625cf73d8789711e398a6ccd1b4bade3ae7)
(br 91
(br 72
(k 6 10 0x1dd0313b18b37819bce720673a5c819ce39e765661623e918f76f23e9723a8fc0c2ea5b157dd344b8a139c509ce970bb03aca2f1b)
(k 7 11 0x2845bcda1f48f39b9c9720688a5a508445de5927ab130d2e40c18606a30d69746cac5095e1760622b377388abec8593b81bbc7390b3ed17137739f62a47c4eddf0311a234fae73d9869a2bc1863e8d25d0306d2c87b30b9e4b1d096a5c8d889115089722b2d0d63f90b39a3492c75ce03dd35f697035cad1b112bca688d88a842bf1b3591346c576322364b0bab91d1f69da161ae367d8a87d3db9cc29f))
(k 7 13 0x12d24cda398c28d25c67c0c8fa068782e93f5d28e9d9cd0385b9c8591a4ed0b7381b58b2d122932342b64f1861e2350b4f922e7ae92e23e73c7473a4606a31f6544c5a78914f873964236064b9ce9112657a2a4b87d1548d25d1573a7d471b0ef9591730ce71cea3061469ce779ee1e0de9b91b7385d4b5f73525ac52353f11))))
(br 98
(br 88
(k 7 11 0x4f9c449a5a4f439cb49338bcc4a88725c4b95e6b8e6933c91a2068d20c9516e971e63cdae9336c9425e5a12a499cc49c0c6ba5cda12a79a06730da4bb5d1b1119e28c9f19eaf30a061267d03dc8cde95081a8c9336a34e61b447d033a9cd2ee9)
(k 7 11 0x5188d488e957b3c08357d764620e2a23a7527d2e1cc33e3b031bc26c7381926974886d4741d4e6f34441f273799754225c9b0f3509cc28e064b90e0b395a7703398919f281c75367915d518e98190e0ce41c0c88a7c48e22a1399111257ca63034d984508f34948fba6ba0f6e91d28da4d2e2625999f25166e981a451ab7))
(br 74
(br 91
(br 75
(k 6 9 0x9f9de5702dc7ce76183a63b1f3bd3675136618f626e065084d9d5ce912764edde9fa4665bcc244c37488fb9e7623e1acbee78d848d34e9187117d8e913b35ae5969f)
(k 7 12 0x8781ac4910f3498fa46d2b0f34acb673cee9e7b8e942c749e72bb7cfc2bdee32d4d2351d106799b447e9a8887da0c9f4adee2849332de75d30c8ca68fa39cc336857a0c85986a19584dcdd4f46c0831c974c240d3430902e98e873c6d110af26cb09d215e65a768311b9ba7699b9e9a7d289853e1474d3a41769a205d2832852315))
(k 7 12 0x1e665a229f4b88e93e27e2246c8da7dd31557b9c22aaf8d89b3be2212ea77991b45c3d9158dcdcaf74b0c47433a34c23cc46ba4e624a8886f235d2733d849a223ecd738a321273f859def332c0f67307b39c8d1ae9369250d7469df1125a8c9def30731863da5ad746ba52eb1))
(br 88
(k 7 12 0x29c8fa4c3cd26790d72aa8c539ce3a5421d2a33e874b0cd749888a9c3a5866ba4ede612222cdd211d216d747c95110dae907b47bcd263a55b222499e6d719e444f24b49336867ba5112ad7546731114787374823ce6935b8cf1b47496667cac92c7546126e928c8f6bc0c889d2444e90fb4ad0374adcea2dcafcb4937991b44446d864b646e90939fbcdae97)
(k 7 10 0xf3236e90e68199eb30fe36826e6ecf3e5221d3191fcc24654d2571124659ba4e626c48d348facc53522f933e06b71ce13539923888cf49a7c3e879498f6977994723a7909327892be4ef81a444988fc8c85be4e69f13e79835a7cf32a90339c9348a5d6eb9))))))
(br 87
(br 86
(br 91
(br 82
(k 7 9 0x206830fb3e50e9710341a04a28859ccfe29a85a0e06a11030d6319fd420c395d148325ce28508f508850d67f0fe95378491968d86b99c74e74b98418c7498a1c8f7819b47d9c44fcef4ad2d8a92d819750691)
(br 64
(k 7 10 0x184911064549f1df0b3c90b40c99923157397c6ba067d93f23f033be1640ca79ef1511b42d034d88596d273f739b4cf09124c7a35ce62540c72b379fc92aaed7429133ed0b1de7dccc142733fc6e2a26c4adee9bb2c9ba7ea3a4e06f9)
(br 58
(k 6 8 0x1843886f39cc2222aca7cf25f12685b3c46cf21967d9253e2268d9248d96dce97097a19261fd035086750cf26d)
(k 7 12 0x1259ecac4b9435707340d26206874b9426d2364967a9109b24d9e23c9b08fab8fef910642cf94db3cf242c27a948f5f24b43d67d2c5351b7c885a0d9f0310639cbe3a51b42d9e7cc55222e2831427314248c77c2c9ec74e71c8e79489323c911264f1cdf34b0b39df4b29b3f46d2259d2b3bc55636a1a9b3f9993f4ad711df0b142f9252e7abc5485841a6c93738a1244937cc0cda5d))))
(br 97
(br 66
(k 6 9 0x47d0f26eff39c7b9ce8f8e75991b47c8dcadf61eea5a19c40be679a47d9d47ba95063dccb379fc1e4659a62a24df22854aef)
(br 138
(k 6 9 0x629de83116a111e418f739d162867514e7b9cea53f98433a864cc4f9fcba1de95216629de8723c7f349e4ab8e78d8c59194342cef2e9ee91)
(k 7 11 0x3dc539ee46dce6d11b48926cf08b7b83fc6dcea50e25086794b371fe77a9c7788ba1996f7308cf2167798a69286a29d4f2730ef41839a4ce222d423bc7bb14418ef539ee4a5ce0a752d0cde3d4883f98af909f8598a3fb3c0f6a21434891e3d9e89123d8a69077a3cce2ce86753c8750ea968459be8642d266d07f48926cf1264594e32c459df437b8ef73a94c34b)))
(br 103
(k 7 12 0x11b32c4f9263e5963e4e7598931271b7d87da15ae5147ccac73c6c7cb2cc632c46df69f1378dbe44fb9cff351ce1f6e7ab9460f29f3e4e78d91f053d2ea6ff65a6c1674b40dce037acca13fcdce78d91b43d3f2b33774850d5d970b13e20c972464a244791261cd0e697489124c3aa5e36c5)
(k 6 11 0x21677b2c8d9967918a8d90b216ef65834937508e34310643a86184e950d25358974dc9bd0d577db14348e220c8777b2dfea512e46df243c9290f4ee867110f4fa6c11ea5489035188587c2d66e7))))
(br 98
(br 116
(k 7 11 0x952acb116e4b9125894b1d0974a92d475129f08327cfa24a29656833684b94b338ebfc4193e1b426f1395cb451a671d449474ad4acf13e2ba4ba25564b4679f44a8954b9b56252c3c28c6767847cf44b8b71ec754a91)
(br 91
(br 72
(k 5 6 0x8ed2c8ec0c7fa7e67d746192546e3a9727a256c342e5a46c1ec963aa5)
(br 54
(k 6 10 0x12544488aae136b142ceb4721648d864f5f2174859d5120eb611f3754454242c61a0d4a24c950de8906b44a5c495127509515fa5a7f039287fa92a3c0e228358cac48d62255f2d7)
(k 7 10 0x3e47ca844fa9430cb1959ae24a58a54a54fcb4418f96b91106b99a42974f9f42ad124b855bfcef5289bb5e361f2952567fa9455946566668992c7424ab13e68e0fa89115859864f5f2950fab1958f96b8970b167c6c174b17cc963a79)))
(k 6 11 0x10f20eae4b96225d4a12d91a54892944494a5d1fe448ef3fd0f529b557251621b5563bd0f61c441747d4f84d1f435d266d588879ae6d14a27cd78a8ef43cd736c455623a50c6d9ea3)))
(br 82
(br 91
(br 72
(k 6 10 0x26e47d2b74a4b6f18673d0c125acb9c50a7cbb4d04197477d0e166193f3d18673855d1e172d2167f93340df623c55c7e4a1f6e78d8970e289455d239ca312a4785d3885d44aae871d)
(br 79
(k 6 10 0x3eca1106389433d11f3ece32d0ba42ce632cc61bd467d0d60fe51c541fce24a9ef2b3792e2547f508859ac1df4d35996a10e635a5cfa61)
(k 7 13 0x10b2161b4d61b556e70c342cda42e7b2b14d1f6aa1745898e5624b3b24a74cdc40dd24ee228dcf4619ce464e958d343e489a36e71df0bab90b74d1c19f578593d4b5862221fe81ba64b6f1d2889f481cf52d58cacda83092caeb22544ccbaab32e863e873a3c27a24999463fa549611e50d0c2ad0e4b13d3ece29593f52c7da4b337f8fb266ff74a0cdb1d)))
(br 101
(k 7 13 0x277578cbfc8cbdc4ddfe55e16ef0ef42cda156ef42e7a3fc5552d1f4da4b8b143bbc7fbdd072b2161c42850a6321c38a5e3e0e27d093577f83e9428525dde9f08725e3e1b5fe14336aac9713e61ccddf1d091d0ce21779bb0dde216170f)
(k 7 11 0x7f98c7d8ff959fc96c3c1c53e1c61f4314243d2b41bbc8799e73c6c29dde2adfe8790f7387143d0b5990f25687bbe2239e368f21621e48b9d66a30c342c31a163faaa9f0a1906738f6170f9e885b9c11e3d85c3c4acfb8c8cf85a0cda42c8ebfc22a718eb9c44d1947c99a3f15a68858e32b9e84bc7ce78eb0d22e9)))
(br 91
(br 142
(k 7 14 0xab46c739fe30a3d2ae3f4b1f68fc0c3fd568d8245574335d1fa683c9574347e4a061379571f42dd24948d9de50dfe819d25d1d2b136cfc4cd4b1626d7fc8c8d88db9d1fa591f24ae781be48189f9c6868d81c9b4ff23e40df691a691f50c36cce4a3fcfb74a5c81a361d45192281a694b4cccb46c286ab489d4813891b13fa6ccc77a3ea1a36a314650c33a874d999b48f9337da36a1a44ba42c40c7dd315)
(br 107
(k 6 9 0x55e171529eabc8c9fa2a4fd158f8b181a16e922681a3605d36c6e7e2070b44c22428e6a5d9ba7f1b8ab9c8f885dbc1e85d36a5b4b0832ec0e4af9)
(br 149
(k 7 11 0x17cf909f3e68a971b4488e315051a7ca258a15112422d8be2443f92251a7d0b8a8910d69f4b8a340c5b27f0b051a5a36c31ee3ee469fac4db5d0ba13eef24af74fd2e13eef3de2a52c85d5d257ccf422a2052e9f2c5d22173f13e26b5785c5492be5de2469f2c492be5ef2d)
(br 163
(k 6 11 0xe72268d9ee779ac81ba4a5a0655c7c40c1ad3f1b7384dccdee971de2330b0fab3c6dcf3f13723136297258589ba4a8fd3636f9)
(k 7 12 0xe93ec99a0c7f861244790c229e9fa6f5d3c9462a2668fd35f214d30a0c6b4b9f439e2691897455238f89f9159b9f54347e16445437dcb48a90308344a141067f28d333089b99d4348c569a42cf9085288889e62a42d1b535f20926b4ba7ca692e535f2913e87c97499a463a4b644488bece99ba1627e77b0c4dd3f8da66e73e48da46b1a6a0cdb55)))))
(k 7 11 0xb12ac27dcf1b13e55a8c8790fa1915778e78d8175f2ef12eff21ee711d175cf1b21f114791b4ac95bfc2ea44969fe9f10b9fa2a4b8fb739330b138cfdff1d74b0c42df23fe463e4974744dd5736bfc4542da5e5625e3aef43d563dc36bbc7f91577cac779ff1d43d863fc1c4c21f50b23111779ff1514b25685455def921e2051177a5d3ecb)))))
(br 91
(k 7 12 0x10aef40cfb22e556073b06f8b84d9f69da5c7da77158f89b7789293b9f9bc7dc7c46bbe069123e14a4a92225d115362b1f9da7c4fbcc81a2a4ed2e22450a1c27d2a7d2458a4b4b5a773d16c37c0d4a40c16cc216c934b93b819c51a3bc469de29cde9112a9f4289727f032067ca7e59a164a14a7325c17e7ea7a15e72b)
(k 7 9 0x77c5c1bd4ae70fe4f91721ee752ae440c15d3697568429fc4ad0a8d4f8f315a8791e4fb9d4ab313ec51e61ce8ba0d963cd8a3cd1a3cd2b2cc9f1661be86469de8511a7798a2cd174da5c4686f4d98a77c0d5ab1))))))
(br 138
(br 105
(br 82
(br 48
(br 86
(k 7 10 0x6b83fb5dff431ff070e74d91ec522ec7087bfd0acb08b658d71eecb2de5a25e58e9e9fc1ccb498f70fed71eecb23a9793eb7a1ca42da161f66bcb47b9ae83a4c1fcb77b9de1fdff4394851aac5b92e41c2ac8f433fbfe92b9)
(br 107
(k 7 10 0x2e451c6c639495c9495ec1c53a7a12938af6861124faf693111f24bd3f50cb922e91a5ef92d8f92255e52d3f2531b2527c8893dd0c4ed13113f8b925e870ba174fe950739f23dcb4e243a2425a763da7d46b7)
(k 7 11 0x5cb2c39e7694972b707cc5cf731d460f743af4c7659642dc5bb1c73a8e921961c57b0731c3fe86b7948a309731dde7388725cc78bb2c4bd0eb77cc7439e0e39cff888b94a47f9cf4965c3c0f963a8c438f963b2d5e1123fce3110fa4aa8c4591739d46cb5e83ea1444d3ba6b9ccb11f290fe23e531ed468925e1f4718ebe56e9f)))
(br 66
(br 86
(k 5 9 0x639ae50ccb8bbb435e86839075990765bfc6396e3edff291ae07b99a5dfe5bae4525ae45dcee9)
(br 107
(k 7 12 0xa788838cbd0729e323b6924f4a490b98bb5d20b2e97cacc4fa9283a22bd12f4fa4627d2f50ca34087f13e3da8d1245d2328a51cbdf2b70ff3da160a37bc665e1fe7b15b4edef2f8881ef3d51cbdf2b9)
(k 7 13 0x1eeb925e3e62e0c6993eadc8391b41c51cbdce264895baf44bdde29e2e2f421d7acb7b98e22274acdce42ce71ee4f511738f90db6997a0d6f2b0748e90bea3a4c5cf71d2e729d663bc226922aacb7cc5c8db9c51bdd7a25b2912f89be4263691ff110f6a3b8a256e0cb7c9f4196f938add8e9f1961d331222ff59873a25114a48ba0f495e87ba1c43bfd730f)))
(br 107
(k 6 11 0x4443d9465b84b916ff5691c4b60e8dd3d230962b4b77d8b74bd460f73fe867b2872f88ca44be0e5b92f39d4719011e7157cbd6ef91160c4af22e8fa8d6ee9)
(br 86
(k 7 13 0xab2dc88996e712ea1a0e5b996ff1fe258b77d91747c7fd0d1b4bc87a3e779fecb9e8f744ca70b685aa6cb98899bfc4bdfe9da63698885bbfc35a9e22d96e7a4a643ed6e444fb7fca44ecfe5792e1ec8b23d6610b39cfe27e95d3c7357a656ee9)
(k 7 11 0xc51ce83af48badc12ecb77a2e7b91b444e932dce222e76388bc2ce71177c8e9979110dee973a0d6f2b0c7838c76596e28c5ec1c7dade5239cc712f77a2ecb03ea867d92ce2b77c873af4839ce53accc7029e2e97a1c7d9fc96b74c8b31961f5ce1324b8faddd31d19688a5221caf29c47936bd20e88b1c4798e57b2d3208b45dceb307d73abdd30f)))))
(br 94
(br 66
(br 92
(k 6 10 0x1ecaf10f5784f4ff015ba6425e858f6b735d5a57a4c4be2e24dee25f0f43a6c45dde2569da4c9da5e877b8a7c056ea3)
(br 107
(k 5 6 0x3e526af12a11e69a4ab488a363e65e9b25e8da224449dc6cfe9f)
(k 7 11 0x45c97bbc65b9c10e3e4faa37382327c9f65e8739d3e03fc053246c515f32f4f87ca7d01519f56f1307d5da027389b599291362cd1e695687f292948fb5b87f43d97432528ccbc9da6a94a5e4c5499995350e1e112bb0ce97a6cff114fbfc7f8ef4bd0e1434fbfc3694f55666224993e68a4ac7ca7d472f5b894ab44acac1f6261c68b1b73856d4c255772f39c56c2e0eaf)))
(br 60
(br 86
(k 6 10 0xfb41e420e6b723c97a8665a7e6227c8388fa19a692ff1fe27ca1a556e525ceaf095a93114794511da1d252ad70af35c85a42a0add2ab9)
(br 76
(k 6 9 0x739df2f16e77a5f0716f1317610e3a2ed6609a3ec440867d5dcbc3e87d21b2d3eff1ce39c4bdf2b7097078ea1e1de7d25e8da54b34f87d09f5ba5576af)
(k 7 12 0x475262e4955b835d267147abc35d2a5c81f31d6ba54b9a190f2ec4a972d78390f65aac448899f42bcd78da862bc18c92d7b0a556e1f27d3fd969f05b8b74f9f6262dc9327c5d57865bbc95bdd72a31ae2bc3e926ff1fea4972d75587bae54612f6b87b32d0f3108f6b9de659f53f11)))
(br 48
(k 7 10 0x4060eb920e8b0b965a6c7c87f1ae35d6e26c8722d973144a7c2249f25e8e972955babc5793e4a8b712ad70e74dcc652242af08391cf7409fc7ba6c8396e458932dcfe955cab420c56abc9b408691371d4a8fa2a70712f838cb53e2eef101a7adc978ad9dbdd72a3)
(k 7 12 0x1ae77cbc6bc1d1147aac88a6c4750e39d3641cb739d5ea301de7d88aedfe6b877a025153188a3d5e444cb4da2435cff479263dc8db5ce74d8579ae8f15e475ae931ae73a6e52ad1465b82b4bb3eade264bcf71138795a2b636e74d901073a6cfe47ab4b711e1f56e54d2f43aedfe3fd451f31d16e738e73fe0f490ad16ebb97a0f132222ee0eef20e73c055e99))))
(br 86
(br 91
(br 92
(k 5 8 0x484409fc418fe9525c65880a865b4082d9eca24b9e424d0285)
(k 7 13 0x53dce1853ee90e736a64226659b53232c4f9e4474da9939bfc31cc21264f92f27f1d42c97a169327d024a985d2073899973125647e0612ca8cf67e90c746586b899f5320a6359b4cb242730e950e3a951219fa168f0ae8e86b73a5c20e663fa429f3cabc498175264a93e7f3089305f23c9527cfe617487f1218e9410f64f9468a9528a2049da0695a4251b4943a4a3cf2d7))
(br 85
(k 7 12 0x4c93ee71d297025f114f5ce794c832d267f23c610fe4a8b34f91e7911f1e6220f31159a5cd2ff0a69a5ce39d9632cc21d4694b897b9c73b14538b1a1f3173b2cf29b1291fe6936823a34d0e9274c7c839d2e72b627e9225d77113cb5c539ae2552e29c41e42d720e91a227fa5cf2b9)
(k 7 11 0x53a6cff2bc7f949292e96b898abca490ad7638af3fd969f24c8d8ff65865ca4888ff659a4c22cc2bd1363985d24d4ff25711088a1f314d9317fb2cf226cff35c47cfe0ff297fb2d26166790cb7f8ff3c9f42627f659116380ff6316e62cb2ccf29b2024458e4cd2b2570f3cabd32e7)))
(br 74
(br 91
(br 92
(k 5 7 0x10b3e43ac742063a7921653df2292813e63b4d2647c889a9ef99587bbe6023e5ae85)
(br 107
(k 6 8 0x28c51924a4a42a2a241031db089ea8d0a7912b4291740e8639e5ef907d474fe1f4a2c74f239c2eabcda4fc39e7f072771722f2b07b27cfa8ec7d46e9)
(br 87
(k 7 11 0x4fa0299276e91d24bce79d8bb2869f7fdb48c9014c9f22ed2b7487920236a644f976e99d8997f9f4448289f5324bc3a65e7394f4bdf2176514f9f4f21cf2b2ecdb450e94a419c9363d243ed8e81a7f4111f81a7e63d45214c8479f6a19742ea3697be4a1a7e9994663ba4c21c43ecda7ca6412e9e4fba4f31d)
(k 6 11 0x25e991849792f749010e780a6473c6465830a369f53d2f73be4474bb4c91d27cf227cc2e93ec4c4bd322663a1ce4f9194291d36a64faff))))
(k 6 10 0xbb11b3a495a3643cb59271d74a655ee70ed3fd76049a149963c6ccb12b18f1b738d776ba55e9f1ce172d75191d35cbb0fa8f9aeb983887c4c1e4af879471d1aebb7489721e3fd0e3bd2e83abd96ab))
(k 7 10 0xb709f8ba1e77aec13e7d5bc4c5d89f5bbfc1de7fb2cc742aaa50e1e3fc08727cfb678994f2f5dabc6b8a34f82ee0e519b4749fe3fdde21ee928e267d0717387188946d75590f1367fc743e8e74daad32c5)))))
(br 99
(br 82
(br 72
(k 7 10 0x3e51918a4c929116778d785be55a6f1133bdf2a11da2e8f94a55a62839e269da4e325551d35e171b096c2c42d86efa48c315b0b25c618d7859bc314de4ba4e525346bbb63307276898fb8e93b406323ece745c46cee3ed5e73c0532113568b38ec6df2b7)
(br 48
(k 7 13 0x2327cabc858e28090135c9f13b42c714fae54609a768f93ea7d011dad742c6c1748da6cef61873b14ef579da1deed94c4442d294655e3b44790b2910a6ba03196186ba8c7121573071da3bd2e1da9f3bd0b57b2c6197212f290faf98e889a531b3dc65ae497857cdd4f25f133e8586367d8ebe53e23a39cfaf92e602b710157a360cb4d8ef458b716ecb4b9f6521966f1298da5d72ad)
(br 66
(k 7 12 0x59942992e48c964284fb0deed948fb39ced8c857b2c53d3b44cfb1b7ca7c3de6265a0e25a9b186ef88c3c598fa4bc97b9d5e3e4e70fb968fab9a785b9ac678975b8b7739f627011da01feae7d61c6c3ed87078c9727cb5c7792e05ba16cb98a76899f4779f69da272d9488b25d720b95baa31b4bc0df5197a373b02bed33d5465e8dc4df2ad)
(br 86
(k 7 10 0x8db9c5090b11145bbc888f74fe5e8da6dce222e715efb262f75ba6440caf1dea13e8899078ebbcfb96ca47788b89a764745b9cf131473b8d862d44d70459bea3130a31bea31d1ae9d9515b69f2d14228ccb1ae8b37cf65ef9)
(k 6 11 0x264ef2dc3be623bcc59491b32e325920e6596e2de5246ccb2ddf211b73a6c73c2c7395eef22e284fb25add331d20e6592988897b9cef42d330f038b3ce7579111f28f2a29961c0483a22d7)))))
(br 86
(br 91
(br 72
(k 6 11 0x15f291ce21643c4d423ed5e23e7d89b2ee5e8dc7473c4df24a437a7689d4473cfc7d93b41936af749744190a172748fb7ca0d5e42cfb3e4e973a0425f1d46cf78189b186fb7395e99)
(k 7 12 0x47abd1d1ce11d4c65e9b30d42490509f6260af47936818ebe44d847b0caf50ba41fc9b2bca895e7ba1e6244c873e8439366709b5089b73cfc4dc6c188e7a89f6af8ea643e9f2136815ca148e8ce1458626c9523d5e39c9728450abcfa27e9b0a19fb0c12b28a7cfa4c45ae7f1d40abdd21bc7da0c57a6c106811065157a7c28a5d7261))
(br 97
(k 7 10 0x8f22c34a1441857a448d9a4de46dda1a40b6e93a8d2619a9fc1232d34a223e4fb25ee942891444ed1ee1a4e930cd5ce244949f244dd3234453550a6c3b4f9379430b1da5c9322646f116a183834a84284af34d1622ef)
(br 103
(k 7 11 0x1113a474c744bd1b9482153648c6df21fc48b149fa5a8da6dd31318a4da161da408de9111b3ed3662a16699489b21440a45f20614f942489fc2053e48b14309029b74abc4b93627c9b57857a369b42857a0522b9)
(k 7 9 0x24688bbc45c4c77abc2ea4688a6c46e065450b9d95e22cfb42c4188b20cba22cdf6b262ed73a446b89b42d5e1d33514d74a6c1f48174abdce1138dcd51115e4dba4578e96bbb44d5233481fcfb3542e266bbe50a9f))))
(br 98
(k 6 9 0x3a52209348ba55ee7041a3a24c8148ba55ecf1323a49f2855e1424ccacbb89820d5ee98e842e3a49113a6c643ec73cfe3a8995ee912b8991b206739f494aa246e924d8ea6522b7)
(br 74
(br 91
(br 92
(k 5 8 0x20ced0fb4465a48442933293e9db2b1f62bc9695f4f12f133ec042bcc31d)
(br 142
(k 6 9 0x24a0426caf308af1bc8db9d22244872bd425d0fb53e362bd962bd1b3ee92236e720efb948e7176fba8a641ce3bd252948830a6c40a6e914a67e1969908326cba912924fe52409855ee9)
(k 7 11 0x4fba4808da991d2464993a656464e948cec124fa7685d0ba28a142ea46322ec750af959844ecba39c779fa5a3ed2b57a45d20be7d1b532c30bb042a0eae57c048db9cfa2845d92b739f65208339cfb2b1cf014c81066157cacbb0ce1433f2bcfa96a45d313)))
(k 7 10 0x77a76b91724fb5c4749f8da2243d01236889b53243d1d23a930fe4da7dd2e708342cd20a189a8e3227c95a4c4665620d3713475d2136855cb3c8583e927192e50a10b0b142ef838692e6221745d9f457897a22ef509b53209f474990fb2ea455e7f26dd2c3))
(k 5 8 0x1bd2287abc2dc579bd221969f10b4fa8c4c857a7c935192b5ba44fab9)))))
(br 93
(br 94
(br 60
(br 91
(k 7 12 0x13250ddf490efa1be48fa0e97a1c10b193ec4c3bd13133454ee821dcf79787da663a244779f44ca2295222894f92f7cabc8e89e8ab889f65e12f42949b09448b89097cfa9922e4dc258c74b3ec453eff112585420fb48d24ba428a72547fd255a57d1f1ed2f8891f4bdf2d7)
(br 119
(k 6 8 0x83c4caf11d4bd5a12c429de0e47c7bcbd3711e4dc5b4ccc622c30ce538694bc8f26e8ba7d964d52f4c499a2f49839171073ecbc2255e4fcde22ff)
(k 7 10 0x10729c524994f94ef720e265eeaf13227e228389f65bfc26b07578ad6b8d77c89941c3eaa2cb0af988aa32cfb117f9fc35cff5390720eff4f94613e8391397abc7ba0ec309da7e0e07f18d3e7b9f65eff4cc648394620eff4c8f7149b588f91b5caaa62a4bfd5ac5)))
(br 72
(k 7 12 0x8bbbcf70fb949f2d708b9bc55a7dde7b8ef1def7246f9568ef21d171017fbdc834ccbc8b89b9866f7b8830ada1a326f6bc6c1deab40830e52ef465da15eef465ff0710a12cfb2e8abb483bd039bcbc6ba3a89cb41ee6f9784ddf65d448899bc927d0ab4aa6e77d0e5220e324748ba3e9bc6c8987b9f5012fcbc9f886834c81bdde8d93d97c751323e2145d97b5df2b7)
(br 66
(k 6 8 0xd24c512a71de658c316eaf44a7ca3053cbcb75789f32d2f7f8658ef97bfd133ea645789b6b8d723307222ef618890a7839a4997f9312267fa656e83)
(br 76
(k 6 9 0xc311e3fbfc7f8ff22698a3aef23a8f4dadc4da2e7b963475137792314e7bcbd5e3bd1110e538873dd360faf78c9df2f7f83eabd130879e9f651c756e6f)
(k 7 10 0x23c7b9069b13644c5b9ee9b5189dd0c2dcef8eca55a15a694650641c77ca51955a045b888b2cba931476c25153188906b74d8c5222ef0fa4fdae57add56891366b88f618cb7f87d23a893e56e1de9b30cd73fc4c497c75127cadec23fc545ae5b9df293e55a25eff25ed730e22a1)))))
(br 91
(br 72
(br 86
(k 7 10 0x5b2bca190750d034907bbed02474d707b1ca84af2eca44ad0397a3e44d3b4f67e5248ea5f714a55e4bd1f16c97abd02e925e778ef8f92f47e264fc4aa271f4bdaef92864dcef2d816cbb3f46c7cbde062033f1de9fd0c439942b8c69724650e3e7b9bd5e99)
(k 7 11 0x9691f8e8db49286968ff3eca4206322266ba05f34d0f631a5a40a1415f1d7d8899aea31fefb9486ba0df25d26e1f52d89840cb41f45d89c0e5e0b640cb43ecbaaf838a89f45263b4311340cb63ee90a12141ec39509765214249216323ed3b25f0325e4fabd324fc9d95f072ce9f87789899176072f74bb48c8af7487d0fa4d40d32c5))
(br 66
(k 7 11 0x3fcfa61ca43ec64778af10e4d86f57b2e5e2bc1bca34bc4b3ec4c3e9f6ff4fa6444cff30ced4c9f230c50c4c4667a88899a7d177dbfcd7b6835cf2369447f95e50d8636a668a2267fca418c57289e423288a0c2fa7dfe1e4838984195c871fc4fd065f61a64fa95035cc651262813c9f2ad)
(br 60
(br 86
(k 7 9 0x21c7ca6c2b9f2af1173bd32c314225f1d4392f23af94d8a16192b40c90a8af7145485324dcbd5e6f15e525861fc8f26c95258b8a935f4dc264956196e7b3f103206a74792f45d3f27ec33e53624247cb657c8d2ad7)
(br 74
(k 7 11 0x1333d1d32d1d2a4bb41d33b57897a65117f8993a42ac4586445af6d0af288d7222c3a18f944427d5e45d86999ed144ecc335e2213f1313ec335dd24dd232ad3f4ec5095e8f93d9fb0c9fbfc33a03134c9f445cb1c7c51cbdf223e57a7c7fa0641d5e8fbeca34c92f15f07145b084ddeca3a4c7dd31d)
(k 6 10 0x7d02266f3eb2e5e15e7fa267d4fa64145d21dc4dabcba58498a3a5d509312067d08f3bd2f619361dea38f89b81c7532c5)))
(k 7 12 0x559dc3ea62af28a3a4fb0af559763a951ae578af3a4f94dab4475ae4d98635c4ab0e863e89b35e324c5123148eab5f226caf23ec31da1d43b9752ad774a841133786f659f65e21c6195f451567d1565188fabdf71d4a8c31eea089b21e5e61cc44adeea08f732e5e285867d08199d1b2be7a47caf7dc755a99))))
(br 97
(br 86
(k 7 11 0x57898c3d4e790f2445354c92244517539fe2443b511a19e5ae7f10f3fd4e11642922a123e7f8889ff492e9170d33f919e5ae4bc48931444ff3c90aa706721cf21428b37b5dee9b0f723cd223d422bc91b5c3486f4d932f73fcf23dc579af233fd22c50ce539ee0f73ccd43cbb51da188523c3fcd24cabe0e12a692643dcd2852421fe6e1ccf7a29e622ef)
(br 98
(k 5 7 0x2e8ef88a84142ef838a1226228f12a4889183ba441c975092299)
(k 7 11 0x4643ba22ef1de8f048c1e324d919445de851453186326daee92e42bca15388547caf27aa17b8d71ee6b8fb3e4ba76a145383ca7caf7ba66362642e86976a14428857f831a15db1914247932172ff07d8cbb50aef838ff1e4264f27f1ee7f93e29c4fbdd329b1453d9124c899132834287d23c7b22e9bbfcf2ef8893513531c1c4db5dd295)))
(br 85
(k 7 11 0x8c9d29104466e839de7d57a6488ae43a55e7f89dc1c53a0eff8c9133fc899ff0715e2643e9e5ff1177a547f829cf2872e48391fa1a44348baff3f9632e51307d1a4f248bfddead2263a55e19c34847d327d3cc1c44c45fe44423cd20d3233cab5aec5)
(k 7 11 0xaf44c15e2bd968797c1c89bbc77973171de318a11de853d9370f21fca70a23e95e6e8bd4c778fe7b6588cc8c52d6355ca241c81a1cfacb97bfc9d9173be3a4ee6a32cb944d1d26e466288526e83a643bcfab90a1838b98bcc4748659427f8392f77c4c57942122a10fb3f9497787f24632858387d2844a97245d327965bfdda9f)))))
(br 87
(br 123
(br 94
(br 60
(k 7 14 0x838c388a2d2b10746d0a54d4324c49a1511518951f438967434c8224d71b4ac49bed6e7f89920e7114338a8cb79da7c28d1b41d0f283433887fc64b726ea4d0cef4ca444f91e42b5c9b9dea285727d724d4c52dca2a765cd0e42277071871b27622dff43a492f314ef2ddf2ad)
(k 7 13 0x1330116e912527cab4a48ad1468b1b1014c8691365ba655a13eb72024fa8c3489da467fd0cb75cab4c228d0f256909468792c51a861a4fe5bab40f938a8e76224994644dc718d9f444bee8a9f2464665ed74288193251a6cc5136b74644053226f291ff492e55a5bd0c5ba32405430f9569329b464b7b189b50d199b8a4a033b35ca1d14e31b0e26296e8cc1d226f))
(br 86
(k 7 10 0xf927c4bd3662b9c7da86658794f8f92647945879598489e4f962816e874b2a61a479a1b2ddec3145308958ec6f488818e7959214f9bcf23bd2b2429f06f4bce7959b4959de914c83c9232b1324992281cbc908f29f5c91b4adf2b7)
(br 82
(k 7 10 0x23ca31fe61b2c224f9808174d651a253eb71f2106b73e841b0c1be023e506b73f89f20ce7518619972987a146196e4ad0135e322dc5bb2df239cb71970f2cf014c9b48394639cc34c894a327ca0d6e91)
(k 7 13 0xe708d9fd3e0b5c45de8b8791b4891b3ec1f4f3012863ec3d321f43ea8650ddf0f65b0c289f22e8f93e86d0ba515ce29a8553df283959433ec4bc42ced732d050e5761264f2061a2caca2c6df27d8087c9322031b4ac95a46b923695a648dbe4fb450a34c9723cced3e0fa712364b502851f68c87d5c91f46c41cadf34d083449f25d48adc519864c47d4ac1f53144a7c8ca456ec5))))
(br 91
(br 72
(br 68
(k 7 11 0x62a3e7115644d314d94644df25d2e226f554ae527ca14378a135cfb2e9464ed0b4d8a09f33747d271b1f617b4125cfb4986f4d83fe524ecff12b1dc49745e8ef8e9c5574307f9cea51f66b94a5da491f35df34d17176841a54ba50d4ae9)
(k 7 12 0x51926559c485136ad17b1910a4bd5ab925e4bd0aa695af918a35d5ae90ad7c91f4c89b8ab89a64b99790b26c8c8715e9724caae861f4ed2b5d36515626cab28ccf9787db9e3646c73d36323c89b2ad3247d1335c8fa3b1b13689cbdf225220c9b73cec4db5dd25d))
(br 107
(k 6 10 0x1375f4fc1e52aa09f212a52a0e173709b28e7615a4aa4e56112a1254a51f229495748f3454842e94aa39b8611274508952a8e7ee7)
(br 86
(k 6 10 0x3e432e6625e8325d7239dd2612164cd214d8e642d96791f6858f27c9d21ce7da645d4987c932445433cd945d4d8e93e4e62169925e8ebe5966d)
(k 7 11 0x74a8498a24225ce3e4e92e498a265e61137889d2113374c45d3a65e790fa2e57a52a145ea167c8a32ac750a574a0e5e061214fa52d34b4a433b25f3114d3694a254995ed15cf2b0a538881285f22f5124c4f95247d8ce51d4497c853219695294949021758a5e87f28d4a890835eae41334ad363e4fc4ad35ce2ac55c7d2b32e5ef93081dea344974448e2951727caf44aa64f31d))))
(br 101
(k 6 9 0x42c2b4831066d43dfe85a949b90f06d8ea1eff4a84b9a47121e9923a879854aab0a1bfd2a50d0b5690b4654acf)
(br 116
(k 5 8 0x85a945690b52b9c43d5643c2b4da4c4a6a5f4f48a4c5689e9f61e48a95cec5)
(br 136
(k 6 9 0x1e4fe55bfc7f8b9679570f19ed70ff5e95673a6c2b5fe6b8369ae1855a69225cec50ff5590f2b5ceef)
(k 7 12 0x76c2c528795ebfc95849ae5f685b3c29d375e94a7687caf49b7390f2ac5e9da55d0c5e90f768bd73a6d0b4c84c9f23c9fcb942c6289b42dda7ccdc458bd4d8b985a9ca5a7606176af5364a4b48813cbe58ae756cbc85885ab43155a9729ed7678893e489a7a9bd449bc2c959ae4dd231909156b15cf1b))))))
(k 7 12 0x122b7202879ce3e55a598912b6959129f2564a5224fa033b5ba9420c9f2b53b5293b4449327c9794325eefa789593f439d9bd7a4b49589924cbe47c93b19f44ae5f4f0fa4889f95e020df1f4fcec429064fa944893e53c95a024fcecdebd5bae4d7)))))
(br 144
(br 105
(br 72
(br 91
(br 94
(k 7 10 0x29f0712b6b9fe89057d1d4383a46b907fa3eb34c95a7308397d261ae6f17c5c9751213f0b39cff3986b855b5e568925e7f9ceb930d2c15e8915eb9266624bd1f3fd67030616b8891f5fe112ff4f836bfd311ff230c62ec1d5e568479b532bb)
(k 7 10 0x59a0ee711f818bb40cb32d94b40ceeff0e623e7face0639c2fa4d2eb914e92839b9d035992eed15e5c8d72bcda23c73d0c83bee3a47cbb107a5b9c839124a576af40cba1f68fbfc5db5dda951761732f1af1f3fe0635c405725f47c5c9079486d4cbfd261725d0634ba655ead))
(br 94
(k 7 12 0xe713ed71ce579316b88197689202b37fc9448d7627cf63dc2e9dae71dad723e4051eff09f6bc6c21e060c69f0d6875dcbd669913130a8c57859bfdee1fe6d1767b07b5dc8c769feb36bab44bc7b6b9461c55e2aca306f55b5c55a3c21c5f1bdae5195e61a5823e46d7156af15e21d3247bfd7707)
(k 7 10 0xa32b431c975695e40caf5d8ff0d71fe9792c7d032022164f9d64aaf59a6457827e8e495017f91d24aff6284ba072576a656612e4bcff5989783a3572e712e25d037686b9ff071da995d83fe3e0be37975af07043aec7fa5e0e8d5c820e8d7fa5c7790725dfe3b5aebb093838d75da063bc81926ff4bae55aab)))
(br 54
(br 107
(k 7 12 0x14638aac41c83aed5609f9763a40ce3292256e9504aaecd21e5290af94a5494a4d6ead0977688b9fe8895eed5d84b2ed032b439976ed5ba64518732ed3208976926a3628bb15e9909922576b74a82de061ed76992547fa5c9356ac41568f156b744893568b32dc4fd4338a0228f31929cc4c64b0301fc874d9134926847cc64a4fd3b80aed32bd)
(br 127
(br 86
(k 5 8 0x10722220ebb34a3c444d2970e623e59c450734ac426493578809a51ebd0af23a93948731f532b7)
(k 7 10 0x2ac0af5dc1ccb5587dc7457aed6e950bb0ce808d28d5588932d36bd12e2bc62a5cbb8388d24c5da556e17a9309b3c9128d20e9565ac43b90e5789712f012064ba5eed598955b865c3c39c057a1968726c69092a3cd265bb44388741d5e1f71d5ba5415f311a51221d364051ebd20265898b2dda23eb7163074a9f57699))
(k 7 10 0xbd25e12a974be0e879deb10ef5897a5ba645190f1debb3b4bd65881af45e9dabb4c8f756832d62ef0995eb9e3a9b0bb5583b596ab282515ce8eadd2a4a55a16e895e830a8c48d074ab2c4752ab758880af480a1eed2b456a5ca2a3a98c0c919564c4fb5baed32af)))
(br 86
(br 92
(k 5 8 0x2bc8394e6b8ef20688bfc779fe694baac4a92eb713647c91bbc88bfd2eb1)
(k 7 11 0x1ec7794eb127cab12e41d7a18f232cc974f92341c83a5d6eaf039a7d324b9561ec9f3ed7a5b8bb2ae5dcc498a8b232469776b5c559574f9962356e32cb722234996bb1ae5bc0cf62bc5bb2e462dc23d7abb25e5bc0d6605ea3c5eb5d565bd2c23d7a0d28f5593f2bd6ebb839032bc69131818d28d0d257c1c1a60e4cd3b5b94558c452eff))
(br 94
(k 7 11 0x39cb741c196ab28dce5bae4112cb41d56265661331d5b888a3c9516e2c60e4bc8f59a65762ec2ed1f25444b726226646cb4fbfc2f84f976b744881976995991d09641d2c4caee0eaf0af07155a560e24c88aac44a7d1e0af44a4c9f12341ce292a556e1ccbb1ec2c57707125a8925588bb26acd32d7)
(br 118
(k 5 7 0x9977aec558995d9962656eff1624a83aa5d32af07d589252dd2a1cc4a8f6bb0e78da5d32d7)
(k 7 12 0x7f9ae3eaac8e873a6cd755a641fe6ba64fa4bc979fe77a663ab116e0b75dc1d3241cab0bb83a644cade3a9516e18ae78385da6458b2c588b373c753641c4f8ea41e029912e0973ea65761332523a5dc1d8a65aac838b32ec974c8bb65ac44a83eaec83c7465c0532b77f8972ace70972ed57070935890325d56cb23e1ce88a244b926b195881ac63a24a9780add728d))))))
(br 99
(br 66
(br 92
(k 7 12 0x12ee730ccf0be1eccf2eadc778419f56eb126a859de48d114d50b3bd9e1ed6e18c37c2c4fd2353d2eb71463792eef58ab44c8ef888bb839ce67877a65e629c61848a6d6e5f1e6738ad5b9ec24de6738995baccacb3cea1f641cf39aa161ed0777b0c4bcf359b9c1ed3624d663cd2e1655ab7136538b756b3e5253c779e7232dc59a9c9f9167b8ef2629196e5f338bb2de2e9909dcbcef79a4d628d)
(br 107
(k 7 11 0x26a85ab411148d367956b0c266168cac45d95e1367925c3cb0d5a079a4c2c9f8f3919664b8f398c6562236b1136af0af2ee462be165f1634fc4fc6e3248e161fd767b162970c625f19023d2e5f0b37acd32ed)
(br 97
(br 86
(k 6 9 0x831bcfaac88d48ca41ee6a3eced4d9de48c779663be0f110ce56636ed46833a5a8d2367b9fc97a0f0b3bcde690c63b5365b5315b9de1de691632da4883a34631e676c2c889da9b0a23aadeb279)
(k 7 11 0x3c8d32d0f620c512ecb18d8792656e798ef091aa97679ade0e7d23241c97a8b4912719588418eeb111b879071edde4c5e6a725629e1e79acc8392e1dd664acbeb74ca343cd0f46c971e54e5796e43cf352479c6562ed))
(k 6 11 0x4bd762ae679e55aed04bca27956827ec6ed4cadc32cfa20c3993694ab56e2c4997690b39c4c5da9f23665a62b101d68e992b662b72f8b78381be169939d660513c876a6d0b34ab59eaf))))
(br 72
(br 86
(k 6 10 0x47d032bcf30349ec46acea248c6f11ab38586908b509770777b0c7782e9872950a061865d5782bcc33f937512b291c2c25e5a8191f2972d61bbcd2cf02eca54219e5d2655eb7)
(br 98
(k 5 8 0xcf067abd46ed08190397b9d6699079469da4c8ed5782cd073aca54d11b73a663ab7)
(k 7 11 0xd7166af1e6768af678af2331b1da859def30a115e6f8582ea85df076184b87aa6c7415e738cf50c7652106af5c974ed5ba5428c768f34bced73a65660b3206cf948733bd030be77b9d331d5b85d166b714e48d6639d6e99618c31de3b87b42d2f46dce990a3acdce4ed26f31ce8191f4d8f7598933a8e724d4b25d0394add728d)))
(br 86
(br 97
(k 7 10 0x1233cc67c444588b23c8623caca2cbb0707da76639a89fc1e1648c4fe170733dde16c41d2347932af2856e7304dc0488bbe4626efb405662223d26a77d14809e63cddf2d67d2c79898cd4b723eef3d897a6c97ade4622c47a3488bbc50ade0ebb)
(k 7 10 0x3bc8596e25ddef323e978cb4f9034bccb2071d5b8286371d67a6c4f8514a3230e7075b84d4b7a2d2c7340d9eaf18a1ce167989b1db0b4f881a644bb1562d7222175968588d18c4fc2c4bbbd623ed1123e1755f3542c4b936ef6784f9034d9d48d2c56eb9))
(k 7 12 0x5787d6ba641de5bbcd322dcbb4d8f31764c5e7491770747439d6611e3bac4e627cb74b88f26ca75da658632cf3444538f624c88a6d6e751e61def34987b2dd2eb15ca3424a88a7ccf5c8cf578495115388ec1d5e8f15e711235da658641ced09b46ae420f5db093296849a7c2daed1a25ddac31331d5ba544c897976991065d85d27e994be3ab74d8b7107496628eac55e09892ea312e9976ac5aec5))))
(br 93
(br 123
(br 97
(br 66
(k 6 11 0x41c83af51923e29c978793e4bc4bbcdfe9b1364b8918df2f1318b90e37c3d4e2845652383a9d3e0f691a9c977fa34468ba378a1c1e22ef0595389941877ca55a20c3ea22973ed2ab7)
(br 54
(k 6 9 0x29ca112a050cdd4eff46bcc4fe5221cd221c91a7e6f3c98a1bddead11a445de990992d8ef508ad264af2865e284509224cab68a3bd1f3fc248f22bd124cd152ab7)
(k 7 11 0x7d5b932c50f32de4a13f078889b2dc35a7ca74ca344694e29cf618c8d31532bd12f4d897a869b25e4a95eb73145b97e4629cc52dcef3d8acb149fadcacbbe0ead08d7991f314bd4c8951428d5b843b14ef0e641adc2e98a779295b9ed5a91)))
(br 91
(k 7 10 0x4c9b65ead1191de993686d5088f973979b5968d1192651a851060fa954ba462648928e97c1c5690627cb115d2b23a2897932ad98abc9d88d0da5b9f850cfc62a1a80a633b0c246a9b2b418a11193ea1450ab42665ebd0995e84ca1c1b63280a6c9142a36461224a9b44452a7d0f658932ad0da4288548a352eff)
(br 94
(k 7 12 0x10709b12242c668b2308d53836a3479823d2f369beb69b12547b151223c4c86947a349bc44368c518cf210e8d42cbc1e53e53bcd6626cc506f4d86d2451a62a644d842d2480a651a1a47d1b49113e58a1632f391bfc1e4629ec6f9783ccbc8c98a7b09b2665e6f9181bd369949462c45fed7)
(k 7 13 0x53cbc53a3429c9146ae45688b29c8facc4b94e2028759a149885311cd26d2451aff1362e41353248859a650aff46a7c77865bfcda00973197a76919e50e1b4de166995244392e6d7fa6d5a264519323bd966d0975689742ae44c8da428cb2151e3cc9b10ab94bbfd1ab1))))
(br 129
(br 91
(k 7 10 0x42922ff35c3be3a6b846cdc338ab20d5f4d7fa240b19da3aef57842d64910f2578793ec444ad333395f4d7fa5c468992c50a224b11fe9936826d62891fe3fdae23536991324bd366ba14ce968ef08d77836ac65e9b35c26d1a14e4caf48da8bfcf21df1d2c42f87d9b5320a2bd44cbd5f31)
(k 7 12 0x6b9deb12f422256ae5de1df472655eab1de17a19d1a42a24c53bd3216644af48bac42c4f25cab45e91a545165788d18a46cc4b33c8bd16677bb50a3bc8d117a8a445e897a9c8f469df3136a664a2f4c51374b89758bbe220db3726eef136778ef0da9b06d43a3662b126e22519044a154f5198af596ff))
(br 127
(k 7 12 0x79af43cd7a65a2caf15b9b95e494f39fa1444586791253ce7e54d2357879a849b9e692af51132c92a02af3ccd42b6bd989373e859d24af0dabd8083c89b3691ebd27e23d661664da64b111ebdada164a0da8d21a92a9246a142ce6e2147953af5e609b1fe6291af44f86d2466953a3597510795685e9e532c5)
(br 119
(k 6 9 0x2c49f172263432655eab03ca6d434fe3a1dc8510a8b1624751a795cbcc53a2e4c64a8893129de626a29288a3cafb584695a79acd0e0ec3)
(k 7 10 0x2acbd17a91abc2360ec318621448cde995eb5c918ad08da152f596184d9462f46956a445887f26d8685136629e446c284ff3f8b83ca6cc591a65aeed087468a2a3b43244855c898a9c970bd5392e7f20e26b31538ed4452e8d6185e9bc8d2143b90e4a9da7924615a7998a9c8e88561a5d36f3)))))
(br 123
(br 87
(br 94
(k 7 10 0x3fce6818c340c85bb9e44892b50d0a97b9c2225b8c5569e4e627c22cf2ad3089314338a7cb713e6b95a790ada1a5e2866b9c5198d96e6f42c8c4f86baba714d4c52dcc235c589129f1bc4f89aa326f61c6c6ba325bbed0b07)
(k 7 11 0x970418df073e8dab10f24b9f64c89120d2321e48c1d0a1f50f65b0c4b5221844189b20ca28510b0725cfa2c50328a750ea9136adc6188f2764fa8d622244c5128321a48c95cc50679136915bb142e52e40e5e05f136519186b4b9e53e1de5b98a7912a11679b798416e513c8ef34a1586ad))
(k 6 8 0xe71e66287956ac44b947819036290ab70a7a0e5d5b825ddeb1569432dc7993e73873a156eb35eae4569325c93526c4ed0e4fb1562d7))
(br 103
(k 7 13 0x3c8e748af4c525676b2c1da1fe979763a36a258a35c831b57a28697c743ee3a6d4a84197497a8eed1f63792f41af522b717a43cd739c5e9c6868582aafb4c5072f3fd6e8523a2de8a1752235c6b8e34342cd24bc38d0cc52dd0b3c90b0f23ed064badd72ad)
(br 89
(k 5 7 0x10f85a6442d32e7088a5eff3c8d70f2ad3786b8c548c95cebd)
(k 7 12 0x39ced3148e88335d0a3b44ad2a5d48adc2acb128d8a13685922990a1b9d0b879af255e95a658569e41ca9a2e65e91077a45da990fa26c7728cba28e91768850ba915ea2458a320a31cb1497a4abd1ae20e56b144873a5f3715a6bc94ef32d326d5bcc42acb16299612b51dce51d62831de739fe28a98b9e8e7507d779fe1f50d739da914748f9fe8eab56e97)))))))
(br 150
(br 105
(br 72
(br 116
(k 7 10 0x62a7c1ec975689b25c932bd8a13e87a3566e71ae21d1f15f070bad720e6bab576ab06f7c82d95f5905b30976819f7292e8611078ea27294089f8b659ca48ea26810e694894936260e65f1ecb36ba355ab7)
(br 91
(br 124
(k 7 10 0x22453a1444c949197a2f66222e378b32fa3455af69eb905b5297a4bca1a9707388a19f695a6c7420e97a15255e88525e839c52552abca6881a964a05b8bdbc732ed0337883a0685c969641d231764bdf65254d95c5c2be0e97c2d0ad7)
(br 92
(k 7 9 0x17c7da154d10b16e0e4c4bead08940e8241d3f27f039487320f4b2630356974988b39e90725c47d2eb3949074fc970f73face028d20247d234c4be2144fe5250d3f809ee61838e742c30a06ab44966bd)
(k 7 11 0x899ae27c5253e18556d70e7a48e7acabd7a06f81d0440e8285839a073173d6418d1742dae184730df0373d254a8927e23c8ec7c854091d44c91a0e9f93f81b5cba4bc4fb5d231af3f12a42977072cd7a13efb07dcbd7a3ed5f4b15e9725f032c685a154a1ce8398c91b1c83a3e85cfc8fa5e9fc0c6bacd5b29)))
(br 86
(k 7 10 0x83bbcf70efa39234bd0b83abca49032ee525cb5c5c8b983889aec83ae5deab14b62898d2cc712eb323a89c04a589323606c5a483dd0c8da5d0725e83ace520934287f4c6067b081428aba5c1c94a5d72e7)
(br 131
(k 7 12 0xb342a9d1ab9044d24398af35d0af959a9412e8d5c86b91e955daac1bc7f559493e5595791e4054639cb594f52eb21c5de870de3e55938b5c2266f73855bbd0ea303eaadce9787751e16525594a4f938abcc22e5132cc46d237c8fb979ce85abd0a2bc47aad76bd)
(k 7 12 0x1dac52ac779ce2627cb9d5e52455be5aebd10398847dce7b9aec51de7b8c52ccaf73a26b221687b9cd7a48e73dc7baccc735df2a518a15ec72cd4a15ee714ad75e8578a52cc9f6baf4e718e21aaf2e5cef942c6c13e438893e5ce855998a5c87ca1659b9c94a4a528ef39e62435257c98445cf7a48f739e5239d312cd7239cf77ca157aa3)))))
(br 92
(br 91
(k 7 11 0x1466f1f283a62af11a8596214b31738af2474f7ccac3d87b14f2f96d264a42f8f6935e9494c4268b33d4a51a4f5295283d8be388c25b12ec72624958ab4a2885cfe2641c63c8e9f0120239eb2234e788852c5df229ca50f9589c43e5235894a612d8b1149589f2952224bd237ca949209eb117546d7)
(br 115
(k 7 11 0x2233d4953113125d961de57cc6232b0f6598a32ce0e41e222b685996a319632d7a9b22283996a598c3c47d2e838b116789d6d078882fa048d136bd27a30a944994e4bac662ad15a42e0e45df21074b90f59a340de40cb33dd6e7a44a9622d710b9290f6590f26b1342c938392b44d5b41e2301)
(k 7 11 0x8308983b5c809764c61e1f7172032310e2b49251bdd2e4c4b343d4e43d5e4ac43c3d0114a3d92ead6385192f8dbec0c69356a0f31107859262bca7c1e470112383be463a1e4ac51cbd0f1892f43c93116bac43e52629f0109b59c3d0e13188a6c8b92f43a8dde10f571f34712624ca385c1d5e40485885c1cf949abdaebd)))
(br 107
(br 124
(k 6 8 0xaa898b8a29245b91adc4c64a24e2e41e461f53112b8ba47455bac49281369292c1d6625f172ae4fd572dc8c28c5b308a79c563255ba940a530c956e24649abc44a960ebd)
(k 7 14 0x13e615e9da54483c04216bd92bb448d074a89f24c63a632356ac692691455656e4454910b3f8fb4bce751add4a2da44507988a2ade03691571b426a8d6f4958852cbca4c6c52c1c29569979625a47f4fc457a8914721ee720e9fc5c5386f4b92631d3f2322e43e47310a7738988c743c97a9eaf96e46a714531e4697378a33d8a30f6c74f8f44b88dc8c7b4f97648ca32469f59ab562e9))
(br 82
(k 7 10 0x15124aed0ed2c61e3b53e56d245b839d0b95add061df3b0e75bc4c8592559cc48b96f494f842e62a4af439e62b387a244bd6e8391b3ec77cec77c4d3e878691ee77ced1356ca42f4af2dd0613b8bb2d2f2165a677251ce9dc6d3ef9)
(k 7 11 0xcb8f8e92261ee7043e4a88a7dde47d0f73af474874a7d5a5b8e728cb710f91a621df1113173a6d129f5e8971a44fa24638c74f90f2ec9f43ba563130e73e53e28a893e56e27cb75694923e7dca4a2be47387ae91454c5124fd3174bb56248cb341c5693f4510e4c5ce42ce7839a44f888a7eae4c68e73873a173f4c56e24e0e8925e83be57aaf)))))
(br 99
(br 72
(br 129
(k 7 10 0x579663e4a898b6b2374756b9c28d0b7c8a8a16f9979293e636a52169288d42cc58d8f90f685cbc5796644d1a8598b1b56b3c76a62496b20e646b16923dd1f16667cbe52027cbd1ab3166cf4c57223e92cc44bd5b1d7c84bc4dd2b7)
(br 123
(k 7 11 0xa51ce234ef1bd86ad14ac52927ca52b720e2527ca95e639c469de4db0d5a1429b166935b93c738af9dec38388d315e62944ac9b2cd1ab95b9cca48c348e5230c234be59add721e694a3452856b5d1b51186ef12f4d95140636b77ca1413677ab5860871bd317cb0d6ebb)
(br 135
(k 7 11 0x5c9292e53685a14bb0e708d56b0cf25cc94769ce30ccf4288d3152e246c35dc6c4f99e176ef61c1c5698a234bb176c58985998b4911a5092f29528544d3494a45dbbc9fc2d86f313e22673ab51a15ecf27d8ae9)
(br 93
(k 5 6 0x15f544c52467c87f15a8da889b3b48dafb0cac907a4a5230df2b7)
(br 75
(k 6 9 0x91b3c2cc61c7ced46d7c1c54a598cf1e67389d9fdf2a556d443b6b2a49071871f2cc719484d23446bb5722b446ae4c37cadc35dda27cad739d2c5)
(k 7 12 0x13e618af39ca15ba543e56e2dd728d0af408d72cd1ac50712846f948b742d517ca9430d5a528ed294569da8daf9295b9494a4f9858b333d494a4e9628768ed46d7cb711f2b65223438a9473ab6921668d166c37487399e5b91f61ab5f3510c335e9247e5233d72295f30b166678cf48e922cccf48e5227dd2c527d2c54501a49723b4618d7166c3468d3517489da2661d765218751405f285))))))
(br 60
(br 86
(br 129
(k 5 8 0x88a1c88a6c98ae46b8d72e6be62a16b123a5c9667c828abc92c7e62b70b75790b2dd72cf)
(br 123
(k 7 10 0xa5b9c92adc4d87c9cd6eaf162137230e7075bae44449da46f94693657cc558b5c469de5b8512923593153a34b14285c8d7ac96226d4f2311ab3236f9a593106b3dd250710eb7276ef11a3492f43a6d76c3)
(k 7 11 0x9b0814db3cc32dc5bac448d86293236ba345898611ac3598b7838af2e446b0c406929b678c37cd2c4699e5b846b3cb74d826d1acf2dc1ad6eb15c8c527dae9716e48d86bb162216f320eef61874a34c542c9b678b1216cf1e648ddec3b782e4f659b9c469114db3c288ef88b0c5cac50a11146b9c21d1a46d114db3c6b972b14b84693677b0d770f)))
(br 98
(k 5 8 0xe733c1f48d8988d9888d8eadc898976b9134744bd4679b5e92b111d599135b8b733d5ee9)
(br 74
(k 7 11 0x5ca4c44572798d776a7c8190a889d21368544572cf2161c50b2163611eef494851c60e1aea77989199e3da6cef8886ba9cbb74b0c749013a474c753620e9f47480a3b5d40d5e5a423e030748c5dbdd8614488a34ed10a4bc0572b7)
(k 7 10 0x515074c4988e27d30cd714624c9f25d6eb910f3ccbb1e65dd25861e683be549053a8c8f98c9411e9314e55a4a1498a57116b827dda21563070ed4f962cb23a25cf74fadc13ecb21e7b2de622dc879af5f3be4627d0f83c45728d))))
(br 92
(k 7 11 0x83a63113e4678495b8e798859adc3bdce5bcc4cf88852cbcb73bd0b7ccf433c89a3eb7568e7879772901de4dda61ea57391b678815bc048da1e15b4f8f8bb59a62222f76b8bb11a31ab4d743e6a29298cac328e2188920c52ead0fb44c93015b90f20e8db5e16b1)
(br 116
(k 6 9 0x1fc76a6c1596ba3586a106193e69204fe3e48db3c48cd2c34d87399f1335c34b0d1aad10315ac32da48e6226241a8b5d1ab1)
(br 124
(k 7 9 0x2a2f758b5c9296e33cb75787796e512c48d9a58611a4dc8c1fcdec315142e62b16bab45655a80857e63237988d203356b8569ae8d25e6fa892535e064a44d276b129c5469e26f519dab49ba765469ef340636a5)
(k 7 11 0x2be858f3a89da30c76859bce7aa52b435d5a11b6b9be16b1a49a48195a79867a0f5113e569255e3ccb71ce5896f6948c5bc1c8d8af2b49e53b3c809e6a5898a12b479ac446d5a87897285e6a50f752a1e79891d455a246ad5d9a58729))))))
(br 123
(br 87
(br 66
(br 124
(k 6 9 0x41ccb1071b11b4fa6c6192b404d7528c355c9b28c619fd5b3513b9293128b0791bbc4891b1072ba785265655d6757e031b2570da29234ae62b7)
(k 7 11 0xbd4f9773b35c2dcef4f9af3116e5e856b0cbd348c32dcbd44d64569ae126d71ae9f839070bd3ee4698a7d6e1af074c42ee8a98c8cb75885baec34ab4778713be0e98c3d87490a2d0cde589433bd860e29f5b86f2c40e33b4fadc348ad43d43388ad2ec915b93b77b0e0f2912f3be0e58931738974bce72c56eb9))
(br 72
(k 6 10 0x28b49314debd12ec3062a95ce8f18a2f4e781a8c12f91a0e26df26f5e8b32627c8f9819fc9b315ce2b2949f34b0989a58abb61ab44b856cc69217b4956512174ad2f57253df225c7cc0c56aee52b7)
(k 7 12 0x4ed3e65b0c808e28fa4a888c32769f83861c04bb27c5dd16467cadc989ae619312ed6ec50bb1233898ad7838436769f2ecd792852e0e59a7cbb04fa2483ac4e2d788af43e50e738b33e43faf53e27c4ed3f0725e5153f2313f313e56e525451175916f310695666a37c1cb30ef2dce65dbe586ad)))
(br 93
(br 97
(k 7 11 0x18aa111a77c445e9114698af308d2224468a952dadc8785ba5453a345396e37a6cb625e87a627ca6d0ead16e7788d17c9f222ef262b7ab83c9728d09627e229b20e88bbc1ac6d3086d4487ca54f2b7a29492e41728d918ef83d1422292c8d074688dc8d375915746a873187a14468f614e4b93e9b3bd0a20e62a1c4a5362623d9a58a779f26f5682b51b4905b46d64894a43bc6f47d3156be56e91)
(k 6 11 0x18af322221cf356ac4628b13e55a2b48d48848be50ab70ad21562b91461ee2229248d3b37a6d5a1f25ca350a49485136ad04465e5b111539b4914698a7b07988a0e3e49118a7956a1d7ad7))
(k 7 11 0x21e569e6b11e6b70e75996e2dc8544842acc818b656d0ab77c8b12b425638a0d0a40e52b79da9439d0a06f5e9cf4f4ece221c42b9d360f2bd77888cec5b2f42d8b35ea44418f9958592c477d3d3b80a156eb910a4b8855297262888a34c50f946a1562d7)))
(br 93
(br 135
(br 66
(k 6 10 0x74abc7491a2844dba5db130f34693e27c4fcc55e3cc91a0e8727e98a4683a7e2645c4dcbce96baf441d5e898989728d6bac44b88d8392341c4d9e5da2233115f539374fc1ddec3)
(br 60
(k 7 10 0x41c47b0c4f986f311a4c45790761bbd7a5d2261debd3166211a77af6b3250b13b5724c42552e779ec43a3d860f657cab51a35af11226579ae26cd75884d4fe629df1335d564c52311a629df0761ab426d2a2b457b155618b1313eaf35d7ae9)
(k 6 9 0xed3bc137255e98a8f09f5e956a309b9753e2345d8e892a8c2353e77976262242f6b2769a44497586f31de579ae0ff1335c3ce26ef55898a0e919a477ae586ad12a3b58a2b556e9)))
(k 7 11 0x4451ad715e779176baf4489723a55e226a3172ad17257c45deab0b1448af1314962ed77c92f3a497a3a872b69f8ef98a3a9b162778e99fa627cabc8ba622545692b41748e922f257cb5cf211798c9492d654927f290fb5a4854957a8925ee915e254ad8e9250df1f6bbe522b7))
(br 72
(k 7 14 0xe719ef910b315ce35c8703c913593e64ae75e9568f14a09b92b9d7a24ccf62a8c0df293e57a1368598b49126a192e59ca4b91518dbe5ce286e706f6bc2ca48d744e52c567ab4226e762956e9125988ed4b99e055c7c6f529255ed0423f4d8e87da3685a0c8f8deab52d2439d0ba6a4b594489733c9ba17315c84365e85a94476173f12f7da3685b3e523144ed3644cbc4c502e77488fc754d3a52546df2b7)
(br 60
(k 7 13 0xe73bd0b27e679f23e68a98adc739de3e45ccc56e85af474b145e96e16eb9314bd18ab17399e8305eb9d4631444ac2bd5bc7442d7a4c4479d298a246598a975599f0f16246d1107f73ba57a2f44dcfccf3e56ed710b39e62315661af0b7c8873150b6793f09b73cc4cf3e56ead)
(k 7 10 0x33c589f2b742c5b97a30b9c236545d2bd7399e262bd1ce5c9f32b5ba0c85898af4b9098a6d7ae97399f0f12f42cf95e99e166bd33cf917ae90f95eae5ce39cb93e56ead1d2589f26788daf4888bd74d0c7c88787f37af5d35173a16262e7162b910b92be56ed7)))))))
(br 123
(br 94
(k 7 9 0x83839add66b90c2127072dc7cc0cf21f32f26e9187121a857cc6c8cc1cdeaf123948959cd4b253035b929252435f285172949f3039788583b4c41d1e7994615e519bd0a0ff4f95e4d17d321a6ff48c469a677ca55a10e37abd6ebb)
(br 86
(k 7 10 0x4d91ac32dc46879aed366989740c8f95ebb5ba6422e937398640c2f92e8d48d175bae447d763fc937386f13677c8c91a36af11a77aed8646d1747cb9036c7c49ace7a995bd2439cd3132b78692f8b857b0e3701049a5cc72cdce294b33bd861671b11b235b897adc5bc6e0611a77b0c23e5b46add7729)
(br 70
(k 7 10 0x10728c7fa6442bcc46dce24de6b9052a163679a0ec310a246c311f839f223e4d216469f1bc404a779bfd32bb1ce818498b73d5c9590962bca44dbe42ce7ab942845d1f98a3280ae69a2e416d2e5d9342ed4e4186d4d88f97d668523e86b9c5c8bb7fc0d32b7)
(k 7 10 0xb91e6bb08cd360e79b0c2167a15e712464bcf48cd34eab71a65b8b78c869acc2768ba663679b0c215f24c903106851e68dc6441a6481be49ab79e8a1a3269acc1c63646cf38cb0c4295981959405328c8af25e857cade1aa5))))
(br 129
(br 91
(br 105
(k 6 10 0x11b5791946e7ed72329883aabcb2cfe560e31b50e52e7263171179889547652ff0e24a972173778da9a1edd31f0ad3d87b59894972749ec17e573123ab3b28e986874a1aa52f5132f)
(br 87
(k 7 10 0x3b49733c74a3e5363a294cf28e9bbe6377b132264a6a5e5f9894d3a52e2ad9e7cd94136379f65e25ea69d2ed0ab97af63e1db4125e9bbe6362f41f32f7d8a5a19c54d8ea245052f5651244d328c8ed295d30d)
(k 7 10 0xa6c7c44cbc97a3f431124cc5c4691d13317b28bd448e986cfc449f258c974fcf94c9d25521a449f22b47ca6686749e44661a2f5131b1293e4266636597913748f92771947c948f24c9f32f226e9a88b3172cf26e678cf8fdec8cc3636c7)))
(k 7 12 0xbb264b922e3fce733e3b491ce7fa3f291fe7789b3bc679da52d458e1cebd1cead292949324a4e3430449f26f5e9561cead49a6d5e0f957966bd166ed166a50ab2f47397e62172e731cf62ace7599494354aad69cbc18ea52f62e2bc2e5dac7498b90993e4a55eabc2655a5790d52b1dce29294ab4b946439d5a50ce21cebd8cabd9f1b12610ea1232e752852b9da621aff15e7faad7615eed24d8ee9))
(br 135
(k 7 12 0xa4c6cf31e68db9c739da1ceed8d8ed74a6c6185694ae779bbc2acc33fd5a3fd7a3cce950c27e36972cc97c1dda1da9f15ac31e6bd4d83b60e2e5e6404ed8da1421d076197aad1da83859d45e62ce368f8ff5ea651a0bd2bd5661c1c429315ebcddebb1ce46d7a39c83a36a514a4a4e973accb912b97a0e8daf50a3a448d5eed13235d5a83af576d3)
(br 105
(k 7 11 0x13b2bd66a514a5786b9ec9f59976ed13e24707578919bc7b07176a7daebd149a7a3e4bca69671f5c92f6b852cbd5e35d1f0e259ca5da2ec4ba4c166b9468d74fa1483abe020e68d24c89a145ca26bd14a2ec855eabdf2b714a2955e3e47ca1417d3e3e61a9714a735b894a14529cd7a05e91d0a4b8bd39ca572e7)
(br 91
(k 7 11 0x8d294469f28cd34294ee4995e712644688fc34ee4a4f95093d4a4ed3e55e3e5ce0ceb91c494bb5274b0fa3e5423b52647c9f23f0d73a5c3e542bb03dd6501528a594894a357211a86a7b194a4ed4042facd322528d435f285)
(k 7 10 0x1864cab4ed1cea515a134349cead52a5c769864faec4f891b0d5a33c8325dda9b1ce769493e456bb4524e77da3f29af8994a4f914e47d6639d5a9710d48d8623e992153ebba8a3433c73a7c73d643890a930992153e67c8d1a097388f342cf50d0b3428e2934054b19))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [104, 130] [100, 106] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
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
