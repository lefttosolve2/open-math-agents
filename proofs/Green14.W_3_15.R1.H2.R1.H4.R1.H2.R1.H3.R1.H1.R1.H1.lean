import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H1.R1.H1`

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

def rootR115 : Nat := 0x80140000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000007f000000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val ∈ ([102, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 118
(br 101
(br 79
(br 117
(br 131
(k 6 12 0x2c4988634c64ab914621d623fcf15e9131471f5c84e973132aa789313cd4cc73509d3fc4fd4627e8fa8ccf295f9130868f896a529ac4d3147cfe6320d728d27e998ff5884ac7d7319)
(br 127
(k 7 11 0x5c98c50d831d1275f9278a84c8a0d0d6731ae41dc8369af637252469385e97263a184e4556529cc6cc6bd69c7c2149d1544e9ae4610a995880f293abc6d2726a1544ca54754e4d63fd0c0d6433a8ca2648d98c48c869a9d53a3fd545d49924e369cc7d7319)
(k 7 10 0x235273043493213295c9cf2b1047caebe48e862728d504919e64eb90b140969264b88fa2f687492865fca53a1414b48db89ac0c727a3a665c4d64cd274b4ff435cc4c34e224563245457e22f546636295158f92323e5ca345cc642f6528db4e2e2f4c10c12c68a8114d4d5625ec6c60857d36255a7315ebc40ff33516c64d531a8865235356084d68e8f98c938dae626f9)))
(br 105
(br 96
(k 7 10 0x26489a18ab29dd3131238aa3629e2e3c4a1ccc78a9e26f9236788f13c846d1e8520652226a74c92924e47e668f05ba0a431b23ef144c1496878caca3c96b22043c4f2a71e289988851e47f23690851c15e2898f88da9c19546837491522aab46cf150c2c9291baaa864e521525121272322a93a431f09392a3f1b47892bc51b454234653fc8542ff)
(br 94
(k 7 10 0x50c7d236263338b8a1a623ec6c256623ebc626f91314287b25d3252899a3c90c6d1305048a26365143ea448d8798a8918cd6c8644c3d5f31b454224fb21a38f9227153f8a50f2113494e4ff150fe454fb218fbfc4489d4c4f14c91f4c4454fea18c83b9223f9647a9f444c7c78cc6730b)
(k 7 10 0x94c4c4a53346cf189be48d91b3c533051278d91f1333178c2c8d91b4882454b193a88da4652828f90fe894cbfc429254491b132ab132aa8fa9d8a88121d4a0a69e4998aaac485128cc6e0a4650524652c8455a0a4cc55fe45c559ff1528a1f50a51c6df2b1)))
(br 141
(br 99
(k 6 10 0x8d1e42e51a5ba322acb94dbe41f4b72c4b92f96349cb70f59c82ac9662b94494b0b0998a94b05162112931127ca0d6e252891eaf95c94aff)
(br 81
(k 6 11 0x8520a8d2b6a1a0eef0c13e5317a8838c8c107d85af5de2167d8388520a8120a890bd858bd2e489829f63f630e9494bfcc444c7e16305254651f82c9c224c13e507318af8e9a39de324151b13)
(br 75
(k 5 8 0x1132e52712689829ccd1320a935ca3441d7a41d72ef07cc7e260be939ac7d0925ccc50641526b7)
(k 7 10 0x44c631130b0c6499074e9243188641d3a2f4b7428b12e527450b72f5123fd0552c8447e26224f94990750c0d6ef4650b83c8d7a112ff246499354651fb18f189be5075ca44899fe9391a3e5de41c6b224225fe7ca0e9120aa55b95320e631fe9913224e33055883a6a654d6e54e32ff07d5ba331326c48dfe82c9d7a8b))))
(br 147
(br 133
(k 7 10 0x9ba64e91e21d28fa757a204ff5887d47c174f3315ca242e62620ce92866e8fb048fa620f2894988ad543ccc66691b1c639d23a54a23ec711f4e9256393178afc4e5ea9294d3c5398fa62b944844cc4e9105449213c53932c7d82a3)
(br 130
(k 7 11 0x8131d625ea2c4cc7f509331526629b2b9087fac4bd05d3c9e218c47cc76398ae4fe2c4b18aab951a24498348b18cd4d4663a942e5262f4ab11f3cae6662f48fa62b989a5c23e8d3be6644c77ccd161a4b926489a861563e89518f120444cc692a86bd0833c94247d32ab095ae2b1cc6268fae4fec1)
(k 6 7 0x17258c8c608c1a388925cfa2e4504fec1a181fd3abd74c4c529828c8a530519a18e91df15162528a563c6646ff)))
(br 120
(k 6 9 0x2f6322332363bfc23e7f23eb713596955ac97f1999c1c4c48d465462a27f24b1912d4b916b799c4c41c98b062612d99c1c8fb054648c8c8b9989ec4fd632c7398fa258f0b)
(k 7 11 0xc199c4c5591f49474912a50cac12ad4614a8726c8f895266624654b6363c2c5184587f60cac2ae3f6399885a6434a958f0523242d2363bfc21d6247cb14e88344d563fc41e325b9de4649d89ccd1611383af489922b72ad2e3bc41e3223c43a75df3326a8cc4c53e728c9d2464e91063b8fa9955c2d4620b1f48cff1367fc2d8f15))))))
(br 72
(br 91
(br 131
(k 6 9 0x54c1fd1f42de33f0e6949562328f8ff3f22c8fcb5e3330a9c7d5629531026d66a71f538a523ea745861c7d2f1b)
(br 133
(k 7 10 0x7377c6cf71dec708fa7e738d8969273f69a9c3a9ea24cda3fc98c6cc78aa649fa36929ea27f1b3a91f119aacfcda34c3a9a73f3d92746c24e324cb1e2aab09f9de2663e738d841bfdee1573f1bd1f3fda62ad8ea5)
(br 127
(k 6 12 0xf912715024d438ccfcf94558e6984fd271511f0be7d49be636ab09fc65157b849a2c54e3ea19ce36a723e2767320e323ece91d2f747cce4741ec837bc6686a5)
(k 7 10 0x21463aac558c38d98ea526649855cccc78f8779f48f119a6c7e364c51f04ccc497a9cac26353478a9919b19b4a9a663f1b7b877916650ef54e5a4ca3c99b1c99a364cd8eab7dc545c95612d95a5d157a855ccc69bc4979638fc6df225cf90c63a4e74f13512f4594c7def13))))
(br 92
(k 6 10 0x75c64ff182232ff1fdd6931ee8d87f1f31f8981de6f98c6c1fe62f711ac785a6c96837a541bdd6f55e87ca1665216f549a8c8587f83824b0b44cfec11177da5e4e3043abe43ed1f49a5e36ab)
(br 85
(br 99
(k 6 9 0x45d1b12712d8ccccbe22b3549caa8874ac663e267153fbec10e2a45495a628c97e7e24a6d11b8ca963f0b22a8d9212568d8958ca0ec647d2b14b1b498f94fd2746e86ff)
(k 7 10 0x4adfe9f91fa98c33fc1d586f947c6c8f91945c8fbe51ea31132369aa331f7c88d465f611a8cc7e0e9709fc5df226a45e7249e628f91f3a5199f97e164fdfed31131830b41e663e44667eff0f64b5830b698970f549616c1939071f73f1073ee6a5be17330ff8ca524c5294cc9e2a7f))
(br 94
(k 6 11 0x1fe85a0e7f0ef3dd079489299e331508f3d87f4ba541f2d34b825af98dbbc071aac6df60cf1b7f9337bc648cb4d1ea5107948f17c8970f5409e26f1193d6363e5197da3cd641c83ca4994653aa3)
(br 96
(k 7 10 0x42d0749483a4e7788785c5441d866503ecb532f51f21c5ee6988fc6e161357b98c8dc2dfe46cf71290c7257b87f75bfc31c1d863fd0744d4323651c2c4b616d34ca9c29cef34d323ed071a6ff13f47cf723ed353c2e72454469defb23aff10e34d4f0b7488d1411ae2aef22e89b4df2a5)
(k 7 11 0x11e8fc6c36a26f7232469251b40c7358da32f9455ee0ea7f234958ee9fc65d6ff08f98c8d8d88fc6495a7e8d75c1c1d6ff3de322347d81cc6f8fc6e0f193be76045ba62aef1ee3fc9e46cff23cee45c64eaa5))))))
(br 142
(br 82
(br 99
(k 5 10 0x3bd1909cc9c99a4e9cc64ef5f84b917335bbec3996e55926ff05946499559391269d28d7f0b)
(k 7 12 0x28dde2ada71511f23d8244d195fbac4d847b4c2f8de47a35822ad6e77c6c75a3646c5fbae868c8bf22c49c5e4e2768b5b92746ddefb0c357c9fadcef8d939465d707049d7eab518b722e1667e8faada60df3f3be370b0c3939391865b9d45ba643b8ceab8d88f116b7698a8d0c938ee9d24e4688f69b04273193ab0dd6ff))
(br 85
(k 7 12 0x1fd1b34cc71353f9a65189963cfc1469d285d218f3f18e51afd331503a9fd321d572235d2c123e989824e41fd42e90fe5264e20d8e998abec398a13f899698996389ca74a10c77da662a2974346c508b21dd32d360bfc518c30ceff8dc1c4d8f111e7fc6d1a1137888d8d88f699d53213f8da669734c4797e8fa8d2af9)
(br 91
(k 6 8 0x31c699364ba54859e218f0b3c4aa0c7969562a4a93f25caac6c939f6999a7151310ff3f85bc4ea99)
(k 7 11 0x4cc7f8ff2703fd451983831a748b7fbac4e9127c894a549d618c718f0b28a4fe53073e4e9468e94553221683cd48da1725216508934e9331560a8c147073fc4ea65d6224752863ae268583fc2da61a685bc4ea9960826d123fd1a3ac6c46427e594ea360e0ea46a744a51a305393a9fdfeeb61a9c63a4e25cc742e3625c6092f2712e4c89749c6c85a7e42cff91b1d3a2744b9127c99446df29526546b9))))
(br 65
(br 149
(br 133
(k 6 9 0x16e14b335fbdcd31722e4ff26d621727fa656e58c4fc2cb06b2b188d2843a8b2999893193ccd567f)
(k 7 11 0x48452c9cf712358956c7155588bf30c43a354a50bac23521528b1758a54856e2c4ab63c6c3be6625c7f162eb258ab0ef3e91eb1308465275fa9431d32b72625b8fe2658e31c43294eb47ac5ef1508a91f338d9d623cb72ac31c8f75ac5eb1122a699214566648447c64c73fe4e2865fccc52963157b89731cff14a4648d50852c64da8f8dc144568a3f8b78d8b70ab3fafc58a6250bbe661fdd707))
(br 156
(br 133
(k 7 11 0x558ef5b84d94ab72accf1b2a6294da2fe66f71622956ed31fe5c83eceeb74c8bf4e93645454e6327559fc83a9e1fcbfa984c9fcbf3b91b1951510e4cb0474af4454feab2e45c91555afe7e1325e90e9d46ddea3)
(br 131
(k 6 9 0x9d9fc55a8c978fe4657e1567f13a51afc5193aef8accc19d561fe4edde990ff45a956e4b86f1625ebbd471b07fc654a173190999d9fd46eb)
(k 7 12 0xf924ab12747caaca513a18f235883fcfcc75589975846dd321047965163bbad4a18e9aae43289942ac42c96e58a95f7191ea18e8dac5de1625bc6dee236ab23277ac48ca95fe29463aac4ccc74cadc53cfa5bd4f3fd3f8c9373f8c75b8c728ddeb17dc54758ab2dc4792746d23a1ae5ea2c4a51d67f28a529ea31ebe8d46445a36295ee63addf711)))
(br 170
(br 138
(k 7 12 0x638399747d155823e4690552b93a995ea8c23cb6369463fdd64649b3bd8620e85a8d7e1f2275463a4f999bbd82a518e3a4534bdb78ce690bf39a254a5153325c3b9cc7f1fe7db1d32b713f3990b49cfe27f0b133275188c9fe9d13f1fdf67fa658eab13224efb3bd2516e77c1e92174a50e22ca74998c91b46499a36ef26e998ef1fe7e4dd3f8dbedf2b1)
(br 141
(k 7 10 0x6386d3aede294eb14a6daf88ca9494b060a8f1d64660b2f0b1294e24e9352dc619d71983851c66173f16e588b1946bd2c4458994bade0e132b717aa385bbc949f22f4b92c5d6465252dc4e932b12ad8eff)
(k 7 9 0x2de664d5d707099bde4a1e3313a4448a31fea72593c2c162eb9790742e5a20e85bc485bdc5c8f1838b17fbae7e294979d2fb0fe5f9de50e7f0b0a1265e3079982c58eef15618c3fcfd7250ce963bec528fe63849ae45fa94b175bfe4f19)))
(br 119
(k 6 11 0x7f8a33fe17211fe304bd262b1232a582c9c14a24e8f5896e8b09d589fe666984793abd11eb15184cac58f15)
(br 99
(k 6 9 0xf73ed053fd32b904ac45053a47dc5532b711b49c8aa642662a7f7d9157faac156f588a0a3d44c9194ebee2a2adfeb1)
(br 159
(k 6 11 0xf502de4b337b8b77ac442ae4aff07f95721748e998c2c2e4b72acbf859ff192221567f8a8b126ab9074c54feab8cbec339164b8b1132ab3f84ca3315518a37593116e46c9498c64da115559fd4307)
(k 7 13 0xb92c4ab8d99cf725c8da4ea307dc55074e982939ee7f098c1562d321623e36698bf758fb13a50962f734ceb3f98c2e4b12acfe7f8eb1fe4b9a67b9d7252367b8f7859ff43266295ee699d7312c83f8f75fc2c7ba36ff749270db1b12e2acff333ac2ae4e8da8df677047ac447adcbf7b85b962f73d622266b72c423e331b8291511b8caf44551eb1236b77d8bf46c5f8feeb83861a948c8eb90ac5fe8b)))))))
(br 149
(br 51
(br 85
(k 6 12 0x11f4fc47e0a0b12e60a88cc4a4c548588f47e0aa4a7244d72c13fc9c7f8732423fcf936a4e3e24236b0d1f1b0a539882c7cff49b1c49a1642cfe4786094a1e51936c163ed3)
(br 88
(k 7 12 0x1074ea1c47c7d4e9428b20a23282bfc829f2efa190b23675be5058f91f4c4eb5c8ff4c48aa0b1f4490b3fd0550a4c20b45484eb8f9de1ee75ae4fe9b08ac158e0a58cc14f98d88920aa53e44152618ea7157b8f93fc57deb111ee232937cc5dd68f)
(k 7 11 0x8f2f48711e4463e9322611ef58888d82a6c8d8f75c91f3bd8eb710593860c15ee2a307758eb61831d4c47b4cff41d0b2425152111e63a9a8661c157aa11a649dfe30c938d88f4552711e5fbdc23d8649c6eae454ff41ca4c147b88f8d88f8abe68a24e8dbfc8d88923da7059085f8c347be430e32ff7584d912732162c70539afd8ea5)))
(br 58
(br 85
(k 7 10 0x1feb726641e7e47849e0b4520a235f3338fa5c42d139991f2c7112762a172414f54ccc45453315222262b982b064e7f21616499ba4749f27d2f81b52f058f8c1445154791323f153fb4c829e23fe361d2952169d2662ac7)
(br 83
(k 7 10 0x9b1fd3f182d327e69bc49ca321f28fab93913234d832911af9a2c6c1b52646505a1847ce7171f3435e8d31a71720b4328a36a4d8212a4c91a4e98c9322e829318aa32735fbdc459193988b1297b9e23c5f29b2267f5e8d34458207f8cbfc46c1d86eb)
(k 7 12 0x2228f0fe6387f75a4c93a363e42fe8a638ff317b83fc4d1175a6c63a2a416361cc8f0dab931dee20f291eb1146483a630512e5f90b0bf0549c5532b723646cc73ae22069ce4a298f498f91e7499434cef42ea693d562a34d1b49c69d260a1ee24e375716e4151e5fccc7f89b1ee8f5fbae32a5)))
(br 63
(br 85
(k 6 10 0x45532c70b91f532509114e85c91a83afc8ca6b1f21987331055f8c1454c661826583791733189c9c454c18f85093331132c145616d3)
(k 7 10 0x215110f782a2a99060c16b21d713456524fd158caf485a2688898c2c4cc4d36b90c65f89d4691322a2644c98ea6f71293e626eb5e8eb61a9c25c89cc53f0c7272268ca0af70e69f9f2d34cadc1eb0b4467e24296c14f598a0e7c92d1ef3911ef98a93520e23df31520e88bd5d6b1))
(br 83
(k 7 10 0x9fa5c14a712358616e5898d164451f23caca86ff39c6c2368a514e65149aa0aa2af48d789130b7a99ccdaf71e24784cc148bbe68a0a5264e705909314851120a88d6423d3258c64a2a2af936b4c8a88511e7134c961cc39afc8f232ffa9907888bf0f67fb0d1aeb)
(br 75
(k 6 12 0xd32341cd32b71198288f1eea15e869a948d55882c841ea6d1e48f9ce631b11f69a272d25282bdd6e1e4758b73be672d3dd72571562e5ee3be0e9d)
(br 71
(k 6 12 0xc317a5b9325894a7310561c9c93905618a51eb111621851952c14e733090a32486b2a582b4c11a9d5c919186f95283cbe41ce32ff58bac2c60ac714a16ceb3188ca94b7266b1398bd2dda6f7)
(k 7 10 0x3bc9b0e64daac3ac0aea5399152e4a589bdd3624275a66c310590a2a9945afc3fc57272416428918e90a951611f39c6c172bf39bdc3dcef39b1d36b70399d6bf5084eb0c69a6d6213339afd4a0528db3f85b4d5687)))))))
(br 156
(br 51
(br 82
(k 7 11 0x46dd663a3f111a71708da8cb750e3ef922e1643ad831746a4e5b95346cab10ec71566196632fb24a23ed38a854d1e43926710e622d863696632ff1ee8d8b72ada61bd1f2fd4647c55bfc22546bf63c2c28e3617e61c65d707)
(k 7 10 0x10b2e42f6a6304bd22287a191b31e463ed1b49a742223ae0e494f185a35825c883a7477a16815ea8c8587f9f72708141d471b5c91b20e85b051a22b0b18231e2afb237074eaac1a71f8a91b032a4ca38ac7df22367591543a4c8d9f28aaadfe12644d7c4d9252631549844c9515519b6162ac236364648d75a8e0eb1))
(br 82
(k 6 9 0x23eb4a8311045ccd6e1cc39b1e1647da71523649cd326e50dfea9bded234cf7ab8971ee7723c7bafe661cc46d2e45b0dd719)
(br 85
(k 6 10 0x20f1918e69c7c8ca224c617270ff23d8241ca73993322f454b8ff63c6c3ed0747d2e3f98e42cff6987d9fc7dc7cbf99849c6c85a33331f6c734d3315)
(k 7 11 0x91a3c7b8fe63a4c7581fd26eb7b8f71fcc785a6c42c22d3f46cd3aac6417df6839eb110c70fa73a990b9987da5c794991f69c5532b71234b9e2305a64444c51f9dc54a19a7172630b7b9153d44e93246d163641cf522283b04286f93fe3e83af5d6a7))))
(br 85
(k 6 9 0x23c731076191f8985f99a5c23f054788aa3dfed31298993f8fa3223ed31f61dede5fccc999a6998a86098c45531a98991829d31c4e4e7f24e8d89d25499a662ac7)
(br 83
(k 5 8 0x899869710b5bb4c69bc43a62a8c8d31cc8bab8f9a2c6c8a8c14551b3d6263d6224c47330e0eeb)
(k 7 10 0x11118e1b4c78d943263137b846be51175a6c2e64e2326d8d85c9b5ee6385fa2c45c4c459153f98e631ee4fe3642c47dbc829f62a731124152e1ea8f11e3e9ce2ad34cadc24f315260a2fc459a63998eb788863a6c338ef399a663a3c5b9a638a5c18eb734c9998eef9ba2e2a26ef749d1b08f7b87fb4c8b93824a3e375712e0d3aea151e5fcce32a5)))))))))
(br 81
(br 107
(br 125
(br 141
(k 7 9 0x224319064c55b3bac45896eb907120c9e5ccfc50e2e418ab5ca3c29a4cc648c8639cc5562224990b9ab883589134d5bbbc4d91577844bbd19528b12e4894156e464b95593312a571273bd19289ad32af)
(k 7 11 0x4445494a82c84292b1319de162a93be67152428a88ba76578c87ca3251273172655e2348c9f2932421c632995fa747c94a26d322941c54af91394451aa90714ea657e5bd140e32d266389551e14d4e62b1927327578b72a43d8fa3890c22b33388a989d84b08712a673355faac8ba322628982911465d6b9))
(br 141
(br 130
(k 6 8 0x27d231922483a424be7e99232226895294d494a74cabc4c90727e7311e185063ea7e32b11199f84fc9d194b89f5342dc7d124d45bca4479628fc660eb9)
(k 7 9 0x2944cae44e54ab7044ac49990850e5a992de7226446adc4c952b188bd455942266324d4a909f9ac65721531511b3129a4c88f1dc9f558850e28f31c65624a48d12a229451f11d9c9538c8912249594c3c5c9321ad2a1ad12af1124c98f47d3f94a7d6f07))
(br 117
(k 7 11 0x53c5d1f0712765f1909d97c4c56d498792725e91a3e8bd8c40cfe22f52624e4468cb3f4b6224d4a8aa62a2a69d22aab8cc1c9f88d2ac9993a4623f1113251623137c94528a630ae8f8459aca44e51928a942a6529f08d9491f8c85754aac2b91d496a22747fa1952216329983afc1419ac4c58c65117c9294b5452968cc94319624652d55cd60eb9)
(br 105
(k 6 10 0x2ae1ef511220489bc4ab4cc149187aa329912aab87895272ef8b8810f69d3c44d4faab89be42655622eef44c9d21e89aadf2b1032a24f98993b87882c7c1acfa3bc3d562244b5494492f7cc4de2b7)
(br 137
(br 120
(k 6 8 0x8292a9927c92aac939f21fc42c660ebf0858c8a514b4ecf7073fabc528a525f4d14b44d260a266a5c944892b2907fa5cb60e12f5292a6712aaf0e2a6a2df2b7)
(k 7 11 0x5f96f292321528b5f8a94faac4ec92a5aaba4854e6aab8c8b726aab94c3c2e45ca22275d2af358b713abf459115581ee52b71d22d8ef3dabc50e6aab8784eba4bf2c494adc74aae2af925216f2904f9df5b35ae44a57e5792e52aae4e089adae44095625e895cd244c95e244995bca61f05))
(k 0 0 0x0))))))
(br 79
(br 137
(br 95
(k 7 10 0xb79570b49cad8f9a392185bac2e4f9305022148d10b4ce0e7ca54c242c8aca496ae41743d9956e41e16f144cc48589690ba3bae224c4f1454a4a2eb8a172d1e333839f44550b7588b274c19383e91267306c642e3b1f)
(br 85
(k 6 9 0x40a54859f44a860a04993f840b053a25c8a8caf9589dc454f93a4c2184f6185310cae960a0c4a9624c891264b93d88d1f52e26a74c3d270fa2a91b1b7c89917285a0491235826b)
(br 91
(k 7 11 0x11a6b096982891128b083cb52a7b32ca47ca1630450529829ee1eb92168f8304ca8920a8d14d44a949535bc44a9123d49aa82a6be4fa47d270fa8fc3cee07b309f506092950494a94a58c644692af912e7c8fab91ea182651748aa0a49bca24829ea8aa64d71b)
(k 7 12 0x2743ea0b1b07ca628f9dc831f636bd20a20a5d1a432cc4e941831c6ceb11d43e66a39d27b3bb04448fa3f860a04951292d8f616c42c7b8299662195d2892364652946ce9329f5de0f6991f21958281102952163c69693a1e0ab5b51e362c4b9329f43c63a175de2a9174a477a170532a24d61e28b28e304f95eaa71b13a129536671b779a67b2868c97274c2d06af))))
(br 133
(br 119
(k 6 9 0x6520cbf2728c939748999339cc55635fa749c90560ae41326b398812247d1414487aa2a7d224ca6b0e95ea0d5f1b)
(k 7 11 0x63c94449d69524e49d8275ae4528b9759dc25a9c9f5560eba9a368992852912af4a810f159f9d6ab1e2224e98dabd063ac7894c466361d72d233353e91b3ae62835cc1c2062a47de224a9d156495193a53b153c69e262c112a5cc7ce918e13244a9f313a4449831fa9c964e132454998ca7424b1930aac4abc43d65a888958c8952048992ae5d6bf))
(br 117
(k 7 12 0xf543c111a19dc3ba22d37a8b10812a895309ddf31f04a8431325c9adeb2712a7ac7e22bf0b1478eea388c952778f892d2d431eab920cfe4a4a94642563a1846b8cd0c232b19192924aca6872d52c788cf391573f1cc7d7f07)
(k 7 10 0xf50c1558c147c163e1d32745cadc3c21e8fca48f60c15ded320a24ef57c82e622f516e5cbe41828f2264a5cc163e4e458d6e0fa41c655ef97781f50635adc419625c82d9dc831326b5b9cc448328fb33778472dcef4184a912b70fa4ac644194316e5a8c9174a4caef35abe0f1b))))
(br 135
(br 119
(br 141
(k 7 11 0x7caf4b10632f6c63e49aa52a0974a0a5289898894d93f2530723e3088508e915389935be4e6b72be9487cadca526536c712a4490748c891559aa72f958895204850ce7d23d7a1ec4a92d285ea674c8890e9466168323d4aaf)
(br 133
(k 5 7 0x3a44569f3911550e7274a7460822cd44cbd672b90992264a1cc4ca6c58a1c4cabe72c7)
(br 77
(k 5 6 0x1131130313294c8c2b6d391ce46982de2b2948e06e9)
(k 7 11 0xf93a53915e1f2bd61a7489ae481b1c48e2a50ce996a3a3a6526989d2e4515d3298988ea52af04c9be4e5895ed30b12653a415722de531335d6c5ca5213d485294c9f45293249529408891e9ac4e972949ed5e08131e832518e4e9832106b928224f6af74ca6061f2609f443a2494a9c3e53a539391432524b13949ec9c9397ca0a4e41153a1f502c1949ad874b))))
(br 131
(br 85
(k 7 10 0x19c8716e26a94d4cfe6b15e3fa0c4e6367588d4649ca32710f51c6731b2521c66aeba9a3c20e72163192a4b750ce6475254a43a4b1a1cb4359190f4fa4a51950cd62625b434644e57a5ccd5d67723a1d2832c28f1ad43968b792a5303)
(k 7 12 0x237352a62f49911c5898e37190ee4a4949aea652c96a3a94cee0612d4d5f28ca734313b3bc7c44cee7d09c9167e46529a99ae36b706b23ce2234895388c8e26b488891194a88ea6af94e51938a3c9a9254d63294a7250e7ea78d92925a1c4a79cd0c9c9e23c4c64a51b35252a908f8f8d64a55353c65d6c3))
(br 137
(br 129
(k 6 9 0xf10eea53e41bc853d87d2853675cbc2d2a53ae86275432516e358b73b8b753b043064292a5a2bcc12de52e9)
(k 7 12 0x15e9b11a30522a717a619562bc3fa6ac126c7ca52495e222636a731d9c338de3f84cabcb73e84cabd421e246df2b78f8af748b71fc55a844a56ee94187f182c30c6af1254494a60844b05ea2531f7cadcd61aca13a49d91a2dd124898d4f5320a3e5624947cc6d7a1d3291f260ae43d982f114a609294d5f31b5b882a6ac11454d5f22ec6ca184aae4998f943252827cba55677))
(br 143
(br 99
(k 5 7 0x7ca924aa4ac32222e6724e52544871222954954a91c2c225369f8246b32d4e44cae5f31b)
(br 59
(k 6 10 0x4ec48912529f2122f94d93f9dadc245725591227678956b752c2c8ca16264bd12ab913a3da1bac46cb144a2a24eab1233b608216999caf5d6d3)
(k 7 12 0x82ac4609724baac948fec31a646cc6252892e48da1661a567eb715b75860aaceb1d615f5665a9a9c5f31b61855a0ac12728daf5a68f1866988a896a6a4ac6df2c331a6c236c3a984491b0516e3faf4879f8bd2c4859d67f16e41562415328916e61a347a2364a51b82b0d22a7)))
(br 83
(k 6 10 0xd31430b3ac819a675835ae6174f15e9fa46264c3609d74324626672508d31a6eb2229cc2e9ef51a60b1256aa4ee6af98d8c3759153ae17190895790b5e96ee9)
(k 7 13 0xc346cab156eb063cecd30e24ab0df230cab75c6407f9caad821625e9871b2adf20fec30feab75bd4858579325cc0c5cc2e4a2bd0b748f131c2bc8fa9a362bde242d8e891d6b90c7859d630c2f53ad37cc6446d8e2be467591b34c6198f2d7cbd45b9033e52363ba6869b))))))
(br 72
(br 119
(k 7 11 0x44c94c1444d1b7c92923e0abd12108b32c0e525c83e6828cc4c4a82ecb5eab9216296aa29d0b9884ca4d0b3e90b8f9cc4e512225f2b88f59499636b706589874a73157d92908794cce0e4752528ee91827488ad6e0e22c9d92ca6063ec44a328f0c132ca60ac31868291b13315415f61132d274236524cc6e062de16c7)
(br 143
(br 99
(k 6 10 0x24a1528c9c5252e637051478da723a42dcab8ace455c6ce22dcab4a972fb09fce525939318d9121c4954954b0b)
(br 91
(k 6 9 0x2e47d94c458891b6369b1a68d837c6e7ea721633a661e28b2172d3064e9f878c150b6982b9bc528d27c9943e84d95c5b36d54378a7217251cce63677)
(k 7 11 0x42c264ee47c1426c609dc8f828eb4e616bd08d34cd646cd30f938b041ae3675ae51eab04dc6d4e46e263a519135295558d9c4466369524e3e637137d8aa8e24692954871254a78cc6c494a79c9351533f9489fca632eb8388da9c4fe3646e327111938d8e0ac3)))
(br 71
(k 6 10 0x60d0e370514326e4b0303ae36b93055641463c6415e369561bec5491b3ae320bb1b3ae6a254a71f29ca3a045969e282c6e6a71071998a77585729c858dc658707)
(k 7 11 0x40d0b236153153ac53c6d870717225586fb17240d4e30cb789853b0ceb8391b2745caddf72f13a40d4e51c2badcc31318da9e2640ceb83824e364eb0df640d0b206306174311925586fb20615ca78d82a4712b9dc6b1d68da9d87079f9031730b10b5bc4c40ca71ac8cbad870713a5c89520c8ca0ab963bee9e6f))))
(br 65
(br 156
(br 125
(k 6 10 0x1df1b085a048c96f1b529612e51b06544c5562af058d7e2a50dd69392722d1e2373545490a4e9aa2a7f9f893a74b157aac429ea144b1215358c8b12662ac7)
(k 7 12 0x12346deb11039ac6ef0895b8bd77abe360659f93fa19fc0aa60d9c3fa2e761f46b9f87b2533fa1afdd70705ccc4e99f853abd3fa18afa79251e25cc648a9ea7d0ab3d67f4301acaa99559e25ccc42f53a55ba57e1d67f1d6bf2362251611315a9abc5c88cabe364c4e95562b3f8389d0739f8b1102bd57c6ddf0b))
(br 142
(k 7 12 0xc7226838e98593b24b2981afc26d7e578449f28c90b74abc74afe76a517222444cc606838c77d9d20ef8dc1c2bcef3dc0e52b715e63a1c8987d9df6b236819f73b1e30b5b90342c81915859ace95f877c0cfb63a64819253a6163a4f940e264d4155828f1f25c93346dd2af7d8eb40c57c6e0eab)
(br 170
(br 131
(k 6 8 0x2dd199988c9d33385c549495b2ad3b929292ac578a937cee2b0313b50d3f3f90b13254c5455c64a1a07295fbac2c6264e6ef5b845a7f0b1545e962ef0614a96244add5f1b)
(k 7 12 0x236ef057a7f438dc1493a5e9f8ab31ceb15e2bd56195052e8e691c6e3224ec10275df61276c799a46e915e2a457953239f83e57a4cc8ddf1b8abec15e63c9482bec53bbe36074afd362fd6f250ab74863ced6efb25e929d2a788798bbe2b0322a27f4d8c850d5f190732be32ef8d94f115a9a06af1125c88ad4cd6bf236ef9283bd5f1b16e274ab5fc55d30b))
(br 125
(k 5 7 0x22a8c92716260c54fe294c147aac1531116e55ba62a23e36c7)
(br 131
(k 6 8 0xab99c4c4e8a93a5561195fccde30b25a5165222caf2ae222dc94cec54aae2b0311e17a52c64550d6464fa44add5f1b25a94a4a8a846cc57eeb)
(k 7 12 0x11b07d3a62a2bcef99874a6c8b939d61d23eabe371308cd0e3625f151df330b94d916305572715f1b89c1490a622be861d246e5eb70ab3f8e92c47b4d87c9727d3a474a256eaf899151134bd318aa436b77c0c93a2a0ab3c54a8aa66424862227f4d44457c6e322648a9568dc6475a4eb99287f4fca1a26af2c6559318aa4ebf7484ca3274a75df0b))))))
(br 142
(br 51
(br 125
(k 7 13 0x13a770ab528872ad1a8f13a4e58e8922aa108128556650a12655626489638a9264a115e2fd8e89ad9345b8529dc32c0d8618c9920693aad7e71102328654e8b72be362fd1f2373555c4c3a4a91d2a5a284694a4cafc9cabd3a132af8d8a51129963bbc22477a04cab900a2ef498ef4cabe362dc995c9171212ba658e3a53531c93c7d5695)
(br 131
(k 6 7 0x42c1ad331b035d2e0618c4aca49493a9975afc56e06286894a5d62bc8f8db0c5f91e4c885abe3650e064d4255324e5d30b12a89aa62aab)
(k 7 10 0x2fdd34303892abf75c7cef0a1d15e28a8af1ac773be37130b94d89489935d6d7e15e2be6230d429b1ac2b8febf8983798e4dcbc4ca5263937250935b88122450a655f1b77c0c12a99578b731e3e3c4ab89939464e93c492b1c4958e990e24aa26929d2ab5f8e91d2bf050a044da64afa6a4da255f1b27211a52d7d125490e26c9523e23662894cb1ddf0b)))
(br 131
(k 6 8 0x44d0b28e2dcae52cfe2bcc32acd7030de778950ef5296e895787113557d868d3bd1f1b06f29c978a7a1a3d860894698c2551b292ad7eeb)
(k 7 12 0x8da9cbf1863044aafca775c7c8dbbc4e9828d8de2dcc18f8b74d88d4551b5385bc6dde5fc4c31e3e31d362dd4e24b39464e92e4f127292b1c78c5d7e0a2952848d294b71125bae492a72c777c2c47929102b91e2895f84d9fc4bd4224c7fa1afe262368914a46d135f21c4485bc6e2a92ca5df03)))
(br 125
(k 7 12 0x2a43ea6489186456c224e8123465a281f6c71f45d561944c953156383eaa4890f53e891c558e9926d248f88fc6d6e18c4ea6475a4eab5f9114649fc6d861871b0994d90e45e9f15639c48d84990ea9274998abbc329eab9)
(k 7 11 0x14f237431731f24649d1b45e8646c4d55623cbf38bae3e13f51d1f91c545895f1b77be44955e63a9e1f463a246395b3acee31d36710a53acee63c963e0fa992243ae328f9c449ea663c957e2bc50d1557a741327d0a232a255f1b24a7aa2ac777c2c13abf17eab11f2fce2f18588f11ec30993e8b147912af8d8589728f1624491938b0c1ea7d4c91a4951511b2944afdd707))))))))
(br 91
(br 105
(br 107
(br 133
(k 6 10 0x22c98a7c3d9395291239cb4126b1294953f8889d4bd4fc548795e1dc95242832ae489ec8a9cd3f1b05493321a6919054cf50721528a5254a6aa62aff074a9e959889310f74a562a22d4aab)
(br 127
(k 6 9 0x1132ac449197ca6492a3a8ca949da264ee7e44cab52c289533b52c8492a764153b3d82564b3f55c3c0f2ab4a8935894a15553150953d84169b13272f5448a9152958a8894e44fc654b1b)
(k 7 10 0x23607b8dcfd1587bd4558a5254ab8a92f7881ad4e29d1f2b11a4a922ab87be44c88994844a7e99295e20be9127e992955614aab4ec55a2a4494b2b878991224cca487aac225321168952bc6261563da4448a9452a649492b90a263705)))
(br 83
(br 135
(k 6 9 0x8a9f32b04aba6760e6a995ca4206a514ac19d8f930e568f0c3122731ea899f94a256c344d824aca1c4df31b0a1a3e899fd322951a4a8a53e48f8b27f23d22ab)
(br 133
(k 6 8 0xf10da4885597c24662739b82448d2caae573f1212455614b1978d3c0993fa4556246424849f27e918d8911223fce5e31f)
(k 7 10 0x12b27c9d8f14893e45448c86570522227c918f9454a429499a2c5656f711a27c42d148ea566d245f250c3993e555231f0be398479b49161cae0b1b1522a64247e361b47f3e5e248a3a53d2f95825265969e28b4fc4c4892f4fe3a22cab74a2611d311f2590fe28675a292246d112ccfcb0a2a90a224ecc397a3e5703)))
(br 71
(br 149
(k 6 9 0xa2bdc529eb112225164e24f1bb5c14488499cd325490a4c4f9304ab2a47ba94b3030992a62a4ed032b22a6930552835c9cc3608264d6730d72730df30f)
(k 7 10 0x3e4ff2428a93b419230307aa4a495274fc16363e53913e9cc9460c7446df249d1b3dd4b197f84c9571d81855b047f95f5b4644c875558ab7cbd61f4311b3de22236912369f097ad927455571d7f92746c8d95649516912369f82852ced1b15360aae1f1f))
(br 65
(k 7 10 0x4f95ef92b69dbfc1fd321153fcedd303092d54b24e48ac64fa0fea514aaf07f5ea7c3fa66621327f24e9f14aaf74c2c458a79bc949e27f2ce81abe8e0eaa52a47fa16998e929286ff1827c8ef1b878a1bfcf126e8b0fe7f9e30b09bdc6661f68e87c6d3f13052933157b8a53e61e3e44f8fe9fc2d039b82a62af70fe54c0c4f9530f948934bc0b64449289ccdf282a7c23c3e372b)
(k 7 12 0x549ec81aad1d0fe1fd572b0749ed121ccff23e99c6cfa9f15e2ac559fe563e4ff8e8a526455a561e0ab958973aa644ba7295a1e8910b3fcea8ea1e958f9ac266724f91508da76998ace455a2b1d7f8990c14ca448da7e0a2549109948a3a6d23678a423c672898590b46c8a9823051a4aaae1e156992a454a444a9523e5151fd331d1433a5524c892a649555c3ca3a1e39915858911230f3da7e2677)))))
(br 97
(br 72
(br 77
(k 6 10 0x10304bc14f712ef98f92b87c6c82a063ed0f46d2e8f2263e61ef111e12f058f91540dde23e77be61ec7)
(k 7 11 0x22c41e731b4ac3b92d46d1e41bec7b895d64e98192d23f598392740cf731df73b1379c9151f67fc75d223c778c9d445890cdd1bac8ff2567db1c8fc6cf78cc143fc4bb1df625287905639ec83a2dde41489c0c81a370718efb3b887a37070a595852c6636ff23663bec3e852c6eab0541aa412983c3c4566e4dd073be77032d8f726e3fd05a187fd4e56732b643e8643e0e1ee87d4c778f96e36a7))
(br 135
(k 7 11 0x1de83982830ef1ad12237073bc358ce3fcad06a525641c182753e98b2b41a5c31dde35895b1c83c6d069511b1e41d8972d9591b4a92b286416571b12b418e277ced4a8f04f6371f50ce64ed2b3f9290f71b4a8194ff3f41d1a4ec968f260cac52c6d1ea712a47d2b8d91b4ad1e3e4a57883bcb244a958e9b)
(br 142
(k 7 9 0x206a7136c52341e5fe22636226522bcc7418790495798e893a4ea9510740cb25048d8c77d8898184598e89a0d7c44a7274a3278dc4eaa51154a92b46c74dc4ea456523bc598190328b1b8388925424c4e63693dc4eaff112254898ab1df6a9)
(br 149
(br 99
(k 6 10 0x115778eafb40c7fa0a1f682a0d2eb1095224937784a444d3636ff1eb1123688a9b051f71541aa48a9fe2249b23e062a60aa5)
(k 7 11 0x153450a99491e970a52a60a20dfe0be9fbfd2f211fe1de479fea5083839fea9458ff4bccc1fe6e2428cc15ff2725225489252a98a854a2cc19088b11246a9c9b116a92c84692622b2144aa43fd12a526ccf0305494aff26c52a3d1620c8f91e3149ecfdfea73982c9f6890ea8f23e9b25e2c51e2a533127217fa0d2e1265f1fe8326ccf1b))
(br 156
(k 6 9 0x106ff15e14b151d5170723e4fd3383cec2771557a4e7b84ed131563bec2a444a95f650c7ccdc57a8a2c4a736c1c3fcaf288973198efb4188fbfc5288d54c1ca294d908a963beceb1b)
(k 7 10 0x99c642a4b1838c715f079d863cdc31e9b277dc547c907948f92a68a4dc9f9fe1855f07998fb2c4a963c6c7b878cfc11f1545cce0e3dc78cce2631df6515214fcc727e6397c4b98e8f26e226262526d83abe362fc8d8f10a97aca5ef1311b11254b1e2afb0a989846bbe424dc4dbbd133ee2b0322a11715998449161e51f1581825caf3d553298dc1ceb47))))))
(br 129
(br 77
(br 135
(k 6 8 0x5798ee91e20bd8e47c94214734c91274a9444cef3e91e3bc55a53134add31512da18245d32989a56f9)
(br 72
(k 6 9 0x26e891ecae12598ae4bf2f090a3a8abed2521925455ee8f031dd25cd9474a4a7324a82a26622828924b2926497a8e94ba62aef)
(br 142
(k 6 8 0x1e4b93e43c9f2952945c9e222b619092563a2431d2d3c54a484469e23cd5e620b63ccadf215731dde7dd54a29e62a99)
(k 7 12 0x36c942255e77c6c3a676224999b877b1e5f150559726d484e957874c84c7779154c48da5228b31888891499ba62993a62a6d0fb888992262ac715e748893a5df213ad1c82873528798a87319c92a229492946e62264891e4678ad5cda1de97a37311d2a5236f91624c8f315a287791e8b1de5f95667115295de24d7e739087957c3ccbca694a21673226628abbd8f2b))))
(br 85
(br 57
(k 7 11 0xfa99234910fa3a91a48c1c879dc878629d29897e8e27e5f9590b216ff152af0434c9227f9b9154750f2bc264b27f83a0c7f92d20ea1a573f256ff13f41cf9a1c3d32262b948a9c1d666498908c538c751abf)
(br 46
(k 7 10 0x9311d3b91d5f92647aa4475299590f9283f9666243d1d8384190d828d0c14a41e58283c758a256c14c60a4c5079287da563ed2b4deaa7519c838aa64196aa305312631311efb8287b27e5f41e4a29c8f20e95a26e93ee2a91)
(br 178
(k 7 13 0x5f2fc828989252c7119f9fd1a0febf29d16479644a88b23d4a0ee478bf592a433ae44c53f88a4a59468771fc3b87f5f99d331d0998983fa354e47c3c3fd26578a9265160e299132549d28d4f488a0e929b4862341f62aa90ce1fcaa99b082a6222627f74a3421f2b338553fa64b21523ca548d2658e8320e3e5130fe89d0c295323053f5cc95072e2e94191e24a74a354e91)
(k 6 8 0x1073715efb0ff5397f2b0778795f070a919c29cb28b9583aa543b8ea990b263a363a19cc706d4aabd0614eff09e4587521a3d2247))))
(br 73
(br 142
(k 6 10 0x15f017341779217dabd12172fb549d444875315222555e44c8abbd53291313ee2a20d2a17479628ef4c4793c4ea99)
(k 7 12 0x9bbec2664b0b115548da152ef63c6c4fcff5392f20aff899f650d3f20aa9265de910c5306423062229c9f97c1528318aa794a42ff18e3aa3e361125c9d49129ab1113978755fa66624fc264a9a6c844fdfe536ee90833d3627290264e77731e5315778b912144ac490a7e58d138a85f2fcff23d8244d2798a64aa9f647aa60b2b))
(br 69
(br 72
(k 7 10 0x10509a3a9dc3aa3c1cc8f60b144492522ae93b8f929a8926437899779fe593a50624a5924e7b9bd1ea52264dce64ad137f87315ce9778a545495c151ea92261d45d98a4a1a4753b93b2527c99474bfd1aa7)
(br 142
(k 6 9 0x752528d1f24a512950eaa50a52c9f6254a547aa44b6761dc838d9070ea4498aef398794792b44c2cbbdfe44de299)
(k 7 11 0x1df3b25e4c67699898d4c3fcee6f1514a549331b0952249b9dea52664b0b226525318a87388a523be421fc52952af0893f911454db0712747bec5162a948a2a534d90bbd074707f4194e153297784696477a94ca29c4494a2533348552515292a54eef12153afce629cf70ff6322a1fca790cec8dc9d1e14f1b237254144c905548e9528a760c85ff2b)))
(k 6 10 0x4a8ea2ee9db1c9da3e2a4551111ec182aa44b4fe224f78d9154451ea51273dcb63bcb93387ca62b93f88924ef92771563a648d91e4752aaf)))))
(br 125
(br 65
(br 123
(k 6 12 0x4bc8c89251672af0534991d52e1d54b538c92f8892b14f95a77538aa3c4bd33304a9cc62254c82a5e324144152f1995ae420a4ccc6324c622152af4ae2ac7)
(br 141
(k 7 12 0x24e49d2e1b58e8f11e54c5f3384497d2f2f27244943505351f28ace4456734514b2133921232aa8f7394b8f91747c8a92662b391394ca258eff090a24516e255541454ff36ce6a6273530ca1753947957334586b1152252b3363abc4dc455275f22a7fdbcce4bc90a62891ff394b87c9528ea72932325ea9a3e51d12739afccd5e1ac3e6ce4543fd32f9afccd8eef)
(br 147
(k 6 9 0x14a7f1d29cabc95a3222ce98aa3c9c89ad35393f95eab11e464fe4647f95ae44b9393b8f9272a6a5e56474e90ba44d3456d2e4654a7cce516ff0997ca0a15e2ed3462ce6322be2ac7)
(k 7 11 0x6d1534509ca2e6e7f2863fe762228b3bd05139459fe6f2101e886d74789cc55fe4849dce4586434f2e49c95123a9ca2e42ff4b95f22282cdcab29aff1829d9ae588b1306be535397fc54fe27232939478a955a2c3293947bbc4551e2a5562ae3a22a8f22aff0b254aae732157ccc1313fcad37b194d9987fa5a2a49557cce2ac7))))
(br 73
(br 107
(k 4 5 0x8b26e5c9172704ccc64249d134ce2aaf)
(br 72
(k 6 9 0x2e4415fe17cb94e4fe3fcb94bccc2565f1ddfe0be4b98c609054bcad732704c4bf2b82bdc264be4d8aaa725f8f84ad2e5f1ddfe26c4ba65df1b)
(k 7 11 0x8aabcf749c22515548af3fd325c89977c6c909318c8af1315cbdc2e55f1b8881df3346dfea92668d93346dfe998a9d4183159987fa2c8a8b982b064e25e36262b97b8ff17250dff273dc3e5fe26ddf1b33cac4555249c97045672ff44972af057ce51211260abd72225531b3a81d582a1c9c4a915304eb331f24a972455531b5588db149524e8a8798d9d5331d)))
(br 85
(k 7 12 0x5d8fc6c6387f93863bfe37431ae29a8b9388b08b4897637130fe9b97225c4b916a51164dc712e4868d14a1fd8a990c7889d2958e88e8992e8719ca2c4c88b4a98c4692e4589722caf4790cea095579155f91b7fa2dae18c3197c5331c4a8957f91e8b1392f9fd2333)
(k 7 14 0x1fe6386bc6cf7479c49526e3fdde12a6318a998e86531c5f95271152ef15229499224a98e8bf294a99c94c5f952633a874bbc3fcee3bd1e990a547aa5220ef52994296422a62aff1157792a8f6bccc9995e2451d1de2428957b5e361af2123a464992a5af1b7fc4c7791d2324c9f29189943478488989f2912249731c6c48a56f75c877c6c88a3657d0d8e9b))))
(br 133
(br 73
(br 130
(k 6 8 0x1fc9f9638f9de91122304f254889bc51222492cc41d682c15ca7c49d56262f75c8ef63cac2e64ed7)
(br 85
(k 6 8 0x88a431f237191322655e3f91b4fd2212a7924431e5648a64db310f22bdd2273313a5225491b2ca2bcbfa9cc533151ea264a90eab93a63a27ea7116bf47e7226a8fc9e56c1)
(k 7 11 0x77b1c2a5df390bf7b8fe4fc7fa36ef57a0c5cb5c8d9394447ba37199f91d608b93dc2453e5789177c6e622bd33266ef272ff26e2a498a45df1b1dec78a91b31c3c4b97b8918dc645c9ee4648fce637110a27892a3a4328a28962c842bd3331dde8dc569a751223a896ce4f10ea4ae7f214485ca367897c2aa918d98e789b4419ae519891d4943fe73692372d3c5822724fd3377bfc54ddf1b31e2a99)))
(br 85
(br 65
(k 6 10 0x3fc41d439f9cc4ae4235ce99984ca7f214cd7e8b13241ede455fe46495c8474c567e44d2b445254e49ba562e899cdd2b9ccc64e7f0750eb3f4a8a945abca18af455ae58c7f14a8a9ce570f)
(k 7 9 0x13f3044db1c1fcaf8389909c94cea8b5f84557e7fa2daf330a7488bf1156b88a8dad75fccd160fa8b57c4c29c6baa5161dc8b21e6390f959f53223ec70be899727512552c3cd74685c97c2f972d718e9b23613fa1a56a587a9d2273))
(k 7 12 0x27243c9144bbc3dd0f418af89bc44adee20d5eb922a908a9b5c9ba7c1252e6a73148c7c1335345522abbbe364adee23e8ca4b534acef4561e730a58fa1e43c87cad3726226563a6c7ca6a1e8abbce6c7)))
(br 137
(br 85
(br 135
(k 6 9 0x2a44169290a6448932f923a90a4a96ba4529821ad2e57d3c2be0e1154b692996097445494c1c2448d9abe6a645474be454a5b079587ca347ca2a52a64ee73)
(k 7 13 0x3fc54d231f23e7fc84165322bab0b04f98e86320d223fcbf9594f29e7fcad2e47c74854955aeff20a839062c9aebf45ccc95a3e0da609f2bf458914ac959ea5d3fc9c909293d4f9489ae1524c9228b12229c53b5d165d1438e88d244996b94b57e56737fc6c1f5324a9164d899a5454a2d062549b20c8b8e899a547ca4c3e66690a2daeaf))
(br 135
(k 6 9 0x23522670f93e912af0e9b1a42972528c8c54d541515f31b14a3a62a08d2466b1b4a5f27323e54e8624b1f4b91f50df2b904bc963e4a5214958a11d3398ca53e686f1)
(k 7 11 0xb9242af12247caf5cc9c25c9f9395ef12562e53e4acda27d1f48844a9a8a8e625c7348ca425d22b97a8791de4fa3428aef95a3a6d126a18fa5063e917cc6c469e25c8b93c8af27e8e27cbf9592915f1b2ceb91292e57f2b3689ac7c98a2a7c97278a7d22f7)))
(br 57
(k 6 12 0x7fa9c8293326d5f3720a878a77fcac9fa1e4fd157fb5c6b92208d6b8ee41ccc469aca77f899578469ac8329e1f0709099e7226ca795883a6483a35ae2e441d72d726c9fa9d2226c839f2b929e1f1f)
(br 156
(k 6 10 0x1168f1521e4629f47f8af839d53224e50cea8f26cb910fa9a9d22631fe41d273fd163fd8e1073aa955e831314691f7c86088f36cac1dc8f494a736c7dfe93)
(k 7 9 0x21f4335c35e1e7fcac4ba1e57c1c25c99244c614eff49c7c1f5324a92247447a452b116d7998829f27fcad261fe6731c172513e8f546499c1cea4dc5cc1cdaaf4191c8f8834acd79f8d75788fa56c187943286d71af1f083369832b7f8418ff35e668b11e4cabe0e5d)))))))))
(br 96
(br 85
(br 143
(br 105
(k 7 12 0x9f10f416566b105a58ebad8eb4850f899dc48891538ee4853e3fc913ad0f9c94c7fa262731109cd75498ebfc4c93f05054a349982c3cee10f485330553d0c264792164a60a915388d2641c5ff390977fa7c469330f3bc6c2053e29cea132a7133258784cd27a1c74204c217cea9f0a7397f88789948d945390f92d3c3aa7e0a8f)
(br 135
(k 6 10 0x8746c2827529c61103653bbad330fe0fe4c91a5d3b8c52a48d2867f4fc4c17d2e3f87f538eb2921c5f36507f95ce51ec3)
(br 117
(k 7 11 0x9f9cc4c91a619dc46e268b0a61fd321dd1a29c5341d1615253c6d26234c526a41d8a7922c17d26619fd1e2827fa4c4c8774691f4333ce417cfe46d0750ca19730b5394330d1e911264687fa0e8b5f87320e871268993f399fd4250461a6611b3508d9bd7549a1bfcee3150b41c1fc859ce7e274993bd0d4e3148d266a191c92a7a62ce51f1d24e3f82e5253b90b53d0ce6152938ce3fbd6269f)
(k 7 10 0x24262c4ca18c57d89385cfc89a0e2a4c5479352a4c541c8f4b91350c8f41cff3318624450a7e26479390751c51ec313f134b819df6931f63b8f90b248d9488ce51ec32864886b4fc4cff2718a47839b154e12661ce431516a723c186499c4a79ca5cea126a187385a9c9386b46a5d222c67fccd131221aca11dd1a1dd521dca7629cd3f1b))))
(br 154
(br 137
(k 7 12 0x121a7a5c539075fa2c75a428d0a190a6619e4e286362748d75a0c41ceba49721333fa35d21d68d7cc7429dfe5f94f2fe6649cff2b08da9dfe3e43a8a7229cc34dd25d3fa444184ed0ca13b88d2bc97358915388d24433a84bb0f1053a8a13c84a4ba3aa9c35ae5221730b1fc174fe6b315021a6989d27718a74a0ca1236939494a4f9879ad1a9f)
(br 131
(k 7 10 0x13e50906af4cc0752f90715998a711e35907334ae1ec32664898629c977f939478489cd3e1dc9f23c9998697878a123c47ae42e4a93aa0d5f1b10f9684c51ab952423cc546ce64a5263a286474c41851a408ea8f31420d525c9f652eb)
(k 7 11 0x50d378dc142664e5d71d9289294f438dbfc6985ca344ea9c3e8b93abd6870f24e8d9d6245392e434d1b48ba54e49499ba42be42495d7435fc2c05c953414a53f1b8284b8c51729153c6dfe49cd38584e69292973330468bac33fa0c1c53a1747548a9e1f2b)))
(br 44
(br 156
(br 125
(k 6 9 0x2428d9d647457c451599aa527041a2d5f0b17e578eb4c9334bb144451775a4e256aa88f1ce6e41cce2a7f)
(k 7 10 0x236d314f2b8bbe43a41c4d63fbd68606b698fe8f0c569a9e570f03fd0c3ad1ba1a9e4a14f1b95bfc4f95e3f9d61fe5645469cac879d61fc7969c954e24e75a0c95ccc75d0d7f0b03bc555222aa912e4f95ec58d8af13e57c6c8aa4b338587aa4b0b23aa9125999254cd06a19fc4952d4cb15d707))
(br 116
(k 6 9 0x62959a2a1f1d1517fa1687a07250d32ab332172bb0a622565b2567f246a315039328a528c8444cfe5487d6290f11f0344da72d)
(br 124
(k 6 9 0x87ccd274ac3ed139394d34c3fd465715113788529223fd0cd3aa98b1d12b3ec87d0ce23ecfe1fc1cd4aa73d5a72d)
(br 92
(k 5 7 0x12d41525125416269383fc144fc96173112d758f593a161d55311)
(br 84
(k 6 8 0x13710342d072b26e42c7f95bec629477aa5a50c4c49d7e46e6e4b60e475f64851d1ea82a5a9f8984793343c7f41d665711)
(k 7 12 0x2051126288a3a1fcd33164a41cfb42c93c15235920e485157d9254162623a90bec7a8f575a1e4750f78c4e8611e418d6552267f938399fc25afb22b133f9f43d9164dd133fafc458e622ceb5f89fa2b0721f433fa0c3d91b3ace63fa9e1621eaccb481a1f6926e9288329e5614d4f68e87da6264adf7216280eb033fe6e8f11d27d0f3bc4c3fa9da699))))))
(br 165
(br 95
(k 6 10 0x41caf20ea19fc9f2866722a94a621ce42958c58e8469424858a8b4fc4c4961649438c760e1cd1d24a9f89bac838ce41d5f2a50b071554ea92d0c83aae33b163b03)
(br 83
(k 6 12 0x7f18aff1264c9d66992e9f90b1214cb15fe50cfe75074cfda64748ea430b7f875c4d4341cfe9108b8d91324b0b758991d30b69a7c9ea4a226619fe862658b0f)
(k 7 14 0x90a1e3f90f578991454569e3fcac912528ac3c4c8992363a87b14a12f850c4bba5ff1d13a4692f0f3b8c5152699dc49505468a6c14f993a161d27ca344b8fe99629ad3f1312e142c55793e28f5f139a390f1d666a92267f24a9685ca7e628e87d9cc2c879038ea72c52f87f23681a3457c2c578fe495398787ca344ba653ec53583ae3aff26675a7c50e72998c592c3cef07)))
(br 176
(br 33
(k 7 11 0x2671504ddf6eb8e8fb8abfc41433b16568a9438ec0c9c83166f054f8a1a3ca77fc6c8d9d6958af7d81d55e3fccc8e8cf033ad7f0b0a9c2e2a0919ca3c4ba7e36246064a48598b2518b1d75c1c484e9a185cc14c52661c54ed317274c2e564749991da1b160f0f)
(br 22
(k 6 12 0x11d43cbf23c23ce23aaa4488af4cc2a49933c0ceb5f8995387520a92a4572264b92a48da2a9092b87ba5070b1d225a715484fc6c3ac0c409070f4cb14236752450f53892bfc3ac0c2047595c3d1ed3)
(br 135
(k 6 8 0x34c909d34320699857a731d4b6870711a1dc835484c93a7727da71318a698d325e668589d2454f2b)
(k 7 11 0x90bed1315e455fe838972be27330779b8c50771c6871d8382363abf27e26eb27214e7325c917f83aaa55e1acc52a53f1b1724886720c476aa75548834ac3893250c758b03048a3e06495fe3fc53a7e26d30677f84accf0318a0fa9933bad7e1325c9d42a6428357820c92750832e8ea990b999a053f0b))))
(br 33
(br 187
(k 7 11 0x11b15f0b15f0323646e0a7f88dbfe868f09f3fe3681a9c20d1d10633a87398589b99c8ed0e06bf23614e47c6e0a2fe1610b33afe060ce53c0d1b11f277f8c51fc4e64e4e5a68f87cac455214792162a164cd03748eb23c133218eabe864ac45a3e36fb09cc2e2a27e3621662c94548fe62ca51d7588eafcaf81a1f07)
(k 7 11 0x3ec838ff0af41c55f620e7f106af85ccc53b4c47a2e13992afe1645df628b2909127e661fc8d31673250c59cc760eeb12147915484a7c95063fc69a3d2218b07267258e8495154869e8f24253bfc9b88d2a50b11e7519e9ebf95c0c8394e1d4911077594334dff394793741c9bd8c83a86ff20eeb4fc6c699213a4388f21d7491d73947c96862b29cc2c7f272a195b69a3c23da6a1a9e564749cb160f0f))
(k 7 12 0x7321c670b6339d6bf23c439433ed064788323cd63ecbf1268f38c9c5c845cc5214e44e932675f90322ceb22a92a454e2e423ce48195e87ba5070b0bf389423d5052843abec8187587ba50647aa41d4912268da7d4e3fc3a8d70f47b4c4850f7494208b5f9c436a3c8188dc853985a0a83548475065d1d532c5)))))))
(br 97
(br 83
(br 72
(k 6 10 0x3dc87925415ee819c4878a1d2e2643e567f1292d85b81bbc4ae1e8191f23c95ca60ad30ea8287541686495050eb353191340c94c15a71b2a6819fe83895c3cfe4ada6eb)
(br 135
(k 7 11 0x2248f0b69d0f14492b47925165515f32b4e9fc12e631e2479fd123fcf123c7f429134ac3a84b16c7b5e9c441e7620c898da56634ecd48d88fc6c7abac214d23a94b2b4794347c49686eb0eb2b1071b4eb4c085698ff2b24644a733b4787ca526b20e5b1ed3aef0f626a7aa0a8911f3aa5e364ac977f8711ea7b2824e529aa9d53aa9)
(k 7 12 0x50c4860634e375922282aa481a0e88bac4e91241d034394a2748925c749584ae42ffa590744d5e44c94c15a634c7f7b82433d95b4c4551d4a6aaa98184e85b48513351f223e0682b4c90939283574851250ce92431f49aa63626b1f40c54c1dd67511357895c4da644dee4143889fbe50569888bd50554d1482c86364ac54c1dd683)))
(br 84
(k 7 11 0x24c8d88995a5c8b094bad0e4ac4e61e4e4eb1b4b93919d17070ff3a889579051d52efb04ecac4ec3d0e4ac485153e9d516ef23645875c1c8fa4247cfb8abfe7223675c1c39bec7d8a09d5261d516ff8e9dc3ae0e414fb0ef999d70739882a2683875485f62a7134ae1e971f66f1f63d4a52523ee427524abe3611b4ae1e75c1c4e4a288bd41d52e3fbed3a83)
(br 87
(k 5 7 0x20c9b9f68f11e1071341d42631fc4552143d0645494c3d42ef)
(k 7 13 0x7720c959f68f11b83a2625c8323e1f3520689895a3e1ed311521e062528f87bbc7792e1267110549a343de267d9fc41d039b9feef3b897a1e37c9c74a3437b4c7d9fc7cbbd0612b43e0a8d10595a36758339c47f87d0c3a474a732b7f838c7c454cb2b7ca0645490c0df682c9ca4a7240dd28f874c0c5ebe43988f0595b4c1fe2a3e505939a60eae98194925af987bbd1ea5))))
(br 105
(br 83
(br 79
(k 7 10 0x9192d3c6268b0f98aa2623e1e514f12ae17d1f53829574850f88cac4c5154b4a6328e94e9392275778c2cab9113e68647c41c3d1eeb1f2828224b6792ae87a148588f82a44be20a4de225b1177ca0b4520b2112b82a44e61336b18c4890a4b8990b226f90ea4cbd5d71b)
(br 82
(k 7 10 0x8991795be495c1440c95a730b2988b20ccb37256aa903748899aeae2565b2068b979110b635c0c2c8caf9a1a744ae224ec3e50f2b3ae1e22d2b15d4c4b73b8190f4ec8882dd4d114ccae0a8f1134190b8ebc49d841927214c837cedd24b5f23a64641477a1647d2b82a229909181ba477a269ba56f939895be6731b)
(br 76
(k 7 12 0x1b98c8a83a9df2181a0a4fd1f889cc8a92f23cef81a0a23e1e45447c150f20687cf447a1f119596c88a3e54ca9c1511958ef11f2b8189488f95a1e1e274f1899ac8f93a415e30b26e959de28a752463e3bd1f10f7790543e3e579d8ef0ef0f89c6c8989ccdcf146e164949fa5683272a29d6222748f91f37c6c7aa3e1eeb)
(k 5 8 0x2574328697ca48fbc44182fcad1f3a90342cacc15222573f2231f75c6c3acea8f))))
(br 79
(br 71
(k 6 9 0x1230ffa1c3c20aef99899bfd058fa2c7ba222f494a2290aa60a18c4393a448c25b87cac82a1e1eb112568fc14e620b452464e494ef7fc6c8892b47e1eeb)
(k 7 11 0xc52f43988926694984f6a121e8da0a0f7214551b7f88a8738dbfd42ef1372f6361fe879ec8796f4cd1f7fc6dde10f949f24a4f521f0554c6c1ea7cc6d7aeb1f23293a7885520a75275527b899dc41511958b5cae1e26e7887f6b50c788a3d15332530fad8f53c4f7759ee2644c1fc93cced64ccf737858999d6f941499c3c7ca173721eef10fad8f999887a43432a43d542eba3c4e3683))
(k 6 8 0x44cff132498f741656415de1f43ea3626a9039c16363dd111ef0547890a0a8b22246dfe829ae3e1fe6b25ea79ee83899153fc4188f95c15dea5)))
(br 95
(br 117
(br 79
(k 6 10 0x47c31c9447dee083a1c8d1f08f41c9deb1128a18e4a234831ee524d5f218ca97ac4c25333399064743aca552286263454d62747042a6b29abcccc70709d3c62644e0e495133d87aa4ab93c5070b)
(k 7 9 0x832b21a4c58e90740c839ff1d94a841ecea44d0741aa462a228592b898c52a5164952b0ea629eaa910b3f95262a9d0699057c972b0eb1d478ff11195c1c54c0d0e18a994450b44cf624b0342c62c4c4694588c1d06a5))
(k 7 9 0x509727f2863a85cc16564fbdc486863a63aaf2665483a98b1d216629532b4c83fd8a92c74295061c453b1452a3ceb2b49c0c828ea485055488f23a293338a8ef44e42ff2753240d2723a314479fd4a1727f272c5579d526fb))
(k 7 10 0x4e47d2e45c8e92e4c58ea726b2363a4c51d63aa71339b83a667378d9e2286f50f5a1a62751f57283062c4cef90933484bd41a3a090b16271d49c0c1d45098aa58e915173170fe5498a479727514a11b54a24b93a88962c7526152f5214c518a5548eae55275414416363bca91fe2a11681cec549d63a20446d8a590eaa99ca9477af506fb)))))
(br 116
(br 85
(br 129
(br 135
(k 6 10 0xaf50d3d4ae4215e48d3c50626539694d9ce4aa514396a52f9256106a90f69b89c5450ca7b165a3165307)
(k 7 11 0xa1a2683ca41fe6253c7f23d4b2118e3f91f1512931e3642e4a1fc83afcc78a86294aaf31c83ca44f54b21152217375098f15a3a0c26cfe53846e6ed34789b2428abed8e9110b9f9fe4558e1ac52a6c50d4a83062c4df28a99c7b18b073f87f34c494febd20e7cb151e0e63f8cea5046b15f252c45071251fea24ed53151314548aa632133c2d7f2b))
(br 135
(k 7 11 0x4ceb697286a50c5959193163e2729b27c7729e86f913b8c919579394a58b0709d0e7191072110647c9fd0d2b39b14af528d78ac2c3f9365763246422a61998832565aa91f29b5788d5a4a525307252f962c4c44e2a5284ab5c4ac4c0ee9ca6e864a62626c8f95b15f2d3)
(br 141
(br 99
(k 6 8 0x25c9b122c38f84a93a8357bec4e5f6272fb4bbfc2444d52246ce5f62731f4d84e5fefb15e4fcdd06f9)
(br 87
(k 6 12 0x791f47da045090726afb4a8fb479371d061275365498a0c231a849d314288f6a90ca2ca96664c4a590a0c4d88abd4a2be6261026b18b4583a7c267152961644c832168c9ac1f5525093a4a9860ed7)
(k 7 10 0x106fb35c35d16484ce4649b4bc7c4594e3392eff0a520f354592e8f1f244e0e9f20e7d8972454e12e7512e918f8fb3e44b8cf0720e233597da451e11f4592e770ce8f12a19d1e6113f48a9dfec314e7d8fb61861c1cfb2f9454ac5389b339074bce63e28e8327ea72866727e90a3a1ae56977f8f926619d870747885cc4f9085a36af071328b20e0fa5f1ae269727e83aa53ec5)))
(br 138
(k 7 11 0x2a4ea524593f841c1c35e0e8b85ccc245f23e6262a48c953338387f7d87f47da6c308c953338384ab5c54e8ef525a8c8959a8d7998ff078991335c9b8fe35d13ab99c5f9366b9067b0fe20e670785854ccc1653a1f55339157908fe42d3599c75f6af026495244e62bd07530fa1ed2a4fd22c307d5492a17d224d5193dccdf6c7)
(k 7 11 0x122973e48981dcaf528c50ef332bd2f137f863a54992441fd6f63a66515352cb2b4e67e7b13a9f89fb151657a949c862c66568ea5df61a66708b9f89d2655e699ec3d84194f3f458a76986557a961721)))))
(br 97
(br 82
(br 94
(k 5 7 0x11b2072512b819ff2126e15e45c9cf77f87dc863719)
(br 58
(k 7 10 0x1550478df070e2ff8dc74236478f4518188da9b4127e45a36517fc8428869a3c49df65b152779a63f8ef1fcd347cdeaa22c47b4c7b9f67f32c54698f79b9070b690bec48bde361f63ed2e23d2b45c9c2da431b1168dbddff19)
(k 7 11 0x8b2068aa3a9ca047ba563ee423ed079c8fb8ec6c0ff398c88dce52b908419163bc6e3aff206838c53bdf640e560f645bdd0313957bec3fcae6e40d1e4845783395efb1172b939ef197fd345791620669a3e5646c11f2157bec23caf8dc1c8abdd06236a723d233b)))
(br 84
(k 7 10 0xf704395f378abec95a221233717f2b8ac0c95a661233b446070708945457af82462af740c5395f079d847e2af70494bbec26f558ac0c4eeaa8e9514e5558cc1ceb1b11b3a92ba691b1229525648b14939ee2e3358d9d6320a78da0e6327e25e4e17c831dca78d9d63aff12a47d2b4643a92b1d7f8a6cae06256f51069588895c0c4d906f709120d0e2aa513abee2ac7)
(br 83
(k 7 9 0xd33dc94a2a90c0c515214b89550ce62248d9cc6c699ee3fc89234a2a42a18da0c6989518a46c1c5091aff8dc743fdee4b46b26e064548f91ef913f6991a62c0c47cc66291b070e21f3433186d25d8a46bfe3691)
(k 7 11 0x1034847fa4e20e6326e368304851a24287779370333afc7d8bd2764dd0723e3613b7dc550708924c924dcc31baaa5434cf69d8638d84663707aaa85063fd071fe839f63bd073ec96951157d91b83a863aaf))))
(br 105
(br 87
(k 7 12 0x35c28f1b28e7b4fc4c07b4ed6c9fc6d330f29613eef1373fa7699b5e2e23c7b1192954e295ae295df3b878a2c3c8ba944a50f3da7e262648cbbc51d3f1322e499324fcde36f926e4863646c8aa433b528779ec9b1214953b3da961f032364f86d19d4a40cf622a90a7e2621e499331b5393103dc5e2b371213da740f717529314cc6daf0b)
(k 7 10 0x43c9727c42d3f1b2068f13240d2244d0f10f7c89924a90a96074309f89a0614b3b878999494ce64e51d2444ee469ca3445d03488e6a528e8e9223bce6294f987a64132f939a7e3646c8d8a59dc3c87a36234a59dc0d1ea7))
(br 87
(br 125
(k 7 10 0x15350e2e932668988f2c92122a4aa6d321df1b08f99a1c8dc5c265271124cc6dde18aa1c6e2e6749c7450c8dd552a549431df3340d0e2169dc5499c6499a362762cbbe4e146431d143146428a8598cce54a46c4ec657a83)
(k 7 12 0x3dd1d1538a9f2252f95ec3c254998a88d9e5f213315236f90f2309ed029f22a4e931456360a9b5d1333c9c3bdff21099cdcf654d3733c5453863418418ce51098d5452cf63a4fc5c9977c6d270b1f2206628a8f60954993b290932947b85c9442e6e52c56aa3e477a1715252227297caf61f03))
(k 7 10 0x9d8789f2829cc3e370b0ef9192b8892b8a91514f22428c8e568abbd260eb234fc236c51d52e2671d49d3b8aa64484ea47d8a8aa6df6c71264e8ff2751613a3a93e937b9214551d13a2748f4caa44e9457b91563a6c0e2f73aa4df642c25e9b52c542350a495154d862c4441c55521ee4ea4c146429b52cae06bf)))))
(br 131
(br 97
(br 135
(br 71
(k 7 11 0x7910552939589cc5599c95939a189530894cec48962ebb4850a742747a50abea62f4972a6a70ce273533caace33503cd2562157395283cbac27aa695a5d4e8d2767588d50e3615f3b3aca391b1b318ebb393b12539a731b14eeba9c64578ab928af4a848cb494a329cc6caf23254e727953b1450d5e2c4a529e560f24ea5a529cc4e89d3088707e9d35abe76ef)
(br 56
(k 7 9 0x139628eb20d6220b534455297091399034acce23f531f254e72c522618b6d9993944499a73359597d2eab13a2749c966aa13c8d9533bd3a5b12a4e919a98952762273a18a1cfc8dd4ca1a729aa232b8f83cbe446d2246ce58aa7)
(k 7 11 0x1193bca503e92a19d43292b89d4baa418e321e45925d1a54aac525295083ea74a18c850a228354899a4a9a8830aaca6c29c9ae769d77abc236a9aa888aa54225a8c9df691353bcb68d44686a7119234c54b8952843e8d62846b31c644a4d6ef031a5e3635b155e2728ca52ef0794ea34789194e6364ad1b10eeb94b154e85)))
(br 117
(br 84
(k 6 8 0x4fc50a929cc54b0a922ea731d13f5393715ca79cc6427e9d41c449c88388847d3f8dd5452ce63271)
(br 140
(k 6 9 0x29453a8438ac49d23e25c8f9d88b3a838a3d5654d3f53a445284e94a47d56719fc7423d2227e915389722c54d1e9112247d2e710d653a154a11e791534799d6339)
(k 7 9 0x2449523c47ac4928a72963a4b62229cb123aa59c9c48e911113395291158847ca53955895c943cc75110973d90b2912e488f33953a34226622464a8e88ea4aa511e8f9479282ca363aab091928918ea9e7223a8b19c284b247aac478751a52227e8d9649fa369142a9e52c5)))
(br 129
(k 6 10 0x14e558af54ca44795315116142549650e222469654e3bd1e152870ab368efa2a3ccf2b14a5594e5141255f29778ab29c4691f4562961444459c5531d0aca52a7628a529dde3bd5291)
(br 141
(br 71
(k 6 11 0x15f29465390a127652275f29c88ebe53938878a628ebe457ca5396295720d398c92429d1a4a53927267629b44e5565389caaca529e32272ab29ce247ca9a9d8a91)
(k 7 9 0x4e48552933245527711628f4533aacbd8839c8a52a5fe46458a34c54282ae6af9123191223154a1d47a945525fd633938a5c9f89520ce23150a11a62a1462a3e714b9053147ca331f18a8548a9c448632a5064fd4e4cc465069c98c9cb150aaf))
(k 6 9 0x3ba567daa4558c595bc4488f195a2c23e767d81d6af19272c578abc77891549193bd1e17e47aaca578862a7277214559c45893955a3d2e4d441aa4ef23220d3977a3d5f33)))))
(br 85
(br 129
(k 7 11 0x87cb429d7f1d12b8891196955948990f64cabc3aae63a4a43c9322449994c5495c942c8fb2bd32265731da89fca7abe8791e22232d15253f89487f88cac3c8219d671a8c757e21f2558a342c68e1c4998e90f474a3cb452a2b2b888af2fc2ea3e52a90599484b622992224cafc8f9582a69f2d4a61e11e23c770f2a74c96c5493b7c9c63ac5)
(br 117
(br 137
(k 6 9 0x2629485d45a3a7f2a6152585324a4b22a4799ad1d16bf12d4666a3153594c3c549295e8a742c7f5c84b8ce3fae496ac5329f)
(br 153
(k 7 10 0x464549857e1c4993fa0c3b8ff4fcbe2e4752224ca0cfe22d2920d7f472522a57e0795fdc57210cb14787f1ea20e2ab11164eafd329f18a1c5521ee320fe299068f3c89727c4ba3e360995ca7c0868d7a98a58a3c8cafea3390918f93e0be8b5f9114644590e3b92f1f04745823a2c8ca233f39afce218cc525c8b0e2629350e3192a4c5b790d1ed7)
(br 161
(k 7 11 0x29c8719c43d39a9a3c47cce879dc17f3f1529f21885cfcce4d51d4a452cb5313fa0c8f8833f82558b3f538c53b85cbd4950a75c9ed3e7304cca51d43c4a9494cc7cee1324a93a675f8b90ea7a92a994f91f172434788327296ae4fe63)
(k 7 10 0x1374ed1b26e0ef1507145ce6767f07f4c88e9fce33f2322cb31496163ec593f8f5455624642fca487c958a21e6bc646bc94e218b2505f62ca42c53e5fcc42fd0f9a862c3c45afe727109f173398da3cc753))))
(br 141
(br 87
(k 6 8 0x1527d284284c20494f985528310b0fb334fae44588a9f4b2589294e4955484a8d62fd4c4ccbeb985a649990f18a54a33332e94306387d4c49454a0ea65ccce728f)
(br 71
(k 5 8 0x10f2de87b5c33a0c9c9ae2449a89594a72ff272d733d0c9d8b11aec5458712e52f33)
(br 79
(k 6 9 0x2331314254b1450ce67f853d0ca9898976bae42a8ba3e87525c1af57859cd7235c4a94e73151aba1e4592f1312e44cb68797d8a99)
(k 7 10 0x31438ccce6d70be4b8ce1d46714e913985f19c971732b2449ca32716bc7c9f9162448b5393f1629fa648b3b8629ed134b848cd45cca5392562466b1333bfc44d4e254993b846539a1906d744cce0e299b5d134b89ca347aa4a991434653217c9723ea19dca738ae47ca7235c9faa65f1dca74cb14e70f))))
(br 135
(k 6 10 0x50c92c6423249baa4ab083eaa49d0fea15783bd1c5729c7f5ccd4589254e919578c5287492771996a648c84c92e79125465629da489ad265a71)
(k 7 11 0x12e711fd0b9f84fa730b57d4c4c9525a44c54ba3a3a9957c4c1071957896a7c62b5c96a4b4b89bc43f91e3887f948bf2be7213e6bd25392929ca263fafc4e5f6af54835d7e8b1067f2bc28e994f9af138c8ff27c8ca7254932bf1194e4e20ba831069cafd327f13e4189f4cabe1618abf18a97172264712c9fc27e324648344c9aa0ab93fc2de333)))))
(br 117
(br 95
(br 79
(k 7 10 0x92c2c2a5727b1322e45cc2ca93dc4c5c93350d0a2e55224b2b13a268f123c9d92ccc4ec4d16630552648f548b923c993c88d428a917246952992167e8314354c216a694cce3247c94ccc85468898b9999ed5273)
(k 7 11 0x9547a84a9088cad1d43846ce519429254451d276a9ce51ea51136b95195a7e44c50d5195a7e7352888cac75548888a1316272b539ec4698a8e9530c54cccc5e933136b94e13a47a65528b0992a29ca354e0f59c9ec9ca65523c53913b1924a8ca344ec454a83))
(k 6 12 0x11146525a9a267320c9ca3241a14a4a269292a45906991ec94af4318ea8594d05592a7492c2d32216994184feea7f27296c2cf6b9))
(k 6 10 0x314ef0b177a0d1d15211b513144cbbc46a9c88aa6568eafc8186bccd0354842d331d09999b5c8d84799a1621c7b5491510aa53fa0d5efb))))
(br 136
(br 71
(br 105
(k 7 9 0x22c818a590a1f2b09927ce6294996bc6c43d32265ea8190f7caac0fa9f9183ea652e40c8fa570552aa41650f958973e4a2a0a598d9d610f7aa855612b7caac3992b87c154ac3156a18f5919051679bbd63647606af)
(br 97
(k 7 15 0x7ac6cfb0b111b55a95f7391d663a4e1ea8ac6ceb12740cc73c91949d16416363d5d6b123646516a51f2929ea49e2a52a74b23ac758eb43a0ab1142ab206206939a60aa533cac7c8a71f6af438eb40c4654af955c7440d36759ea8c8ab46ceb8f855be45293a7abae8641494a2a7c9d6a7292a50f5294957caae570f)
(br 117
(br 95
(k 6 10 0x11913b2347c54d4b2b11f2a4b99c8ab48daef5067529525c8529c4a1a563a22d23117336b8a92a64cce6a52e656fb24a284a9296570307ad0e460c63ac66660ea9f2a441a9672f7)
(k 7 9 0x12d28a7922afb079548a49c53653bd4b90fb8a8a1c3c54933293273cb5dea0f2752552527223e8dce51a43c93a3f393cbd572ab1433ee7240cf5958fb4ad061ea7907981899a4e797acac7d8b9abe8d7ace5723dc8e89541bec4ad393c88346bd552c7))
(k 7 12 0x22a9f15e4ba622a62af52724d93957be42955e5584dabcab8e8a52465894a2db1554b1c3166229ea98a8629fd4f7caae570312e2be5f25c8aa2d1b22a3e57303558d71f25289b8ec0c9cbdd7e2ac1329b2a636930fe265365c9d48c952831194588aaa49b81c744d8a545552d7578a50ea4ad39528388c2a5548f50f59c9d5729b0f925d155891554a0d8efb))))
(br 61
(br 95
(k 7 11 0x42cfb2162a43aaac85a7e668b21644c5493355bed0b90abc13254c561648c2a4af3accdf6c718e31df66193e30c2a4a563bee72f71728989faa44fc4dea12da1a3254b1c95ae4a38a39d666ab7d894aa452953392664ce861029b2a6269f7b91353d3f26625686c725a9fae616eb)
(br 87
(k 7 13 0x91855bd63681aa449a6681c2c2ae3685a06c509f7aa1681b4ca1887bd446deb37698f54861650d1d81a6c8d89fa4e1681a9c3594e40d3646d332172114b03418f91a62ad8b038e87a83eb4c9b7cc6cf74853f130c512663a6cbe5c8a931490cfcc7418a546490c2c52942c58ebec8989b236c57d852c6d218583aa0a832264da64184578d92185a85a6d7)
(br 97
(k 7 11 0xb33918e87c14638fb9f8fe2569b87aac3dceb418eb40cf72c895d0e1ea70837b897a7e837a91d8993f12a62c74758eb9f89fa758e837d8c70973acc74194f3f2367598f2f1fe562569b256a1a9e1ea9)
(br 92
(k 6 9 0x1362a6269f07f42e7f030fe50d134fbac4d88326e560a792bae870f1d62564fbac3ae56a1a63034d89b7db1c50c85a7d5687885aac85a7dd6d7)
(k 7 11 0x9b13f1329c46d0b40c39903339062cbec8d91b69b5e7e27efb1f6166264dc0cfe21648626d309b12ed744d3244d531b4faac50cc54184fc6c0794aa7d0fa1c2c1f34387c0d364cc58e173f1374d9fdf6075bd68662a0c1c6569b9062072b6290b18b19041a7dd6f5a1a6c9f8e213f3aaad2a3dc7f4d8f74cc6f0bf3f41bed52c7)))))
(br 76
(br 85
(br 141
(k 7 10 0x4e52b3ec62a0ad714e31ca19a739338b912b4db1cea3acf50db056bc7c1dca7a187ca6e561cc9b3ae3e3adaf0f2262e51d7d9053d4a5255aeaf05b7a87ab5d134b863cac93c7e2a454f5758d350d2b28b1329d1f28aa6b15f29f)
(br 51
(k 7 11 0x95a7e6d11f9091f878c795a949ba571512b5292e216c78abec1b41fe56a523e4fa5c6bad2a2be64f131ae898954563e35d1f44c87a3f437a8456a6bf23ec7859174fc8cc7df6eb02feaf1d8984c6af1d7d84d8be7f1273f8a585afe570323e3b92b2570f1f275a7c89abd1f4d9213ac75c3c3eabdaed3)
(br 161
(k 6 10 0xaf07729cb21dca73a8d36bcfc4ae06315a6f90a7398fe5f87f1dd8e1ad5ea5106083254f2630b16b9cd3e0aa4a9cd4e0ba2d8f5494b29d3b8a523a4fa1f250f269bd4feeb)
(br 41
(k 6 8 0x13e27d2e57c9c4fd2e485335798efb13f4593f8790f1d49f63c2c4ccf24583ace4d78fa1e4648cbed0b9fbac6b9213ae3e8783ea5d3e0d7899f55ed3)
(k 7 10 0x11f24ef53ec4ac9f35e4e3d5d71311329d0f0ff2b2c8a93152741c0c1f29f8990f6bb4c3ae16819034d97e2bc7c8bf81c76261cc8b1fc638fe579d5f63ac1ce66fb42c5fc4dae12e408fa458fb23b133f964698f90f23ebae269f1d62be2625ca71ada621ec5216879d6b139b5c7f57)))))
(br 105
(k 7 11 0x9591f44cd78da5c43c531f252d0ce6214971268f93e879ce36a70d727e263ae3e12d455234fbe46d9b91f1ae6f20b0f0f93ad066ba9c419ae970c57c841a5e0a9f8d89f20d3ab110b2266b6b889a866b10335a3646e165907a8e6858db5d4e48d151ae8987527cd79bbe536af)
(br 99
(k 6 9 0xbf95c0c2e491aa6562bc5c95f232565fa951585a6ca181e5529b95841d0d315f8bf1525ca6e3eeb0af4583acfea90fe3aae43a8954563aaf4d84ba2a8298ab12a506fb)
(k 7 12 0x29c4d9d61ea53bac75a6e36b110b29dd6b9085a9c90b5d262e44dd1b4a9171d126d77d8fb42c369eaa2c6c8ec0c9087ace47dc74b68783ddf685d5c8ca9cdb2314ef90aba07378591d7dc5536af24e7b8f71fcb91ee3a9ae938588c8feaf35c7ba6c4ea2df6274b925224d3a1f27f5ccae0614a810b21ac7d14e95d0d069d27251d2b4eae5d6bf))))
(br 87
(k 6 11 0x35d270b1139384194f1b8c88da0d0f62b0c1b4a58587c98652a0c85a7e2646d390d6a1c3d4e42c4f94b1b6bb4c3e53e9b13624cb12950625ca524daefb)
(br 88
(k 6 10 0x7da0c4e4631fc8db150541b0c4b94e0a73ae7f2b18d054193343ca53ac2763247e7220dd6f74144194e314a2c5c8d98e26f94fb4c2267320ca77588d9d69f23705137958a775be5a6d7)
(k 7 11 0x4e4f9207291f243e731b46b4c0c72c9f29b95a1e2323fbed0643e0a46d213ac699ee758a18eb6998b3f8da0c4ea0a46c91caceb94c3d4ec31ee818d727c90b0d4209f3c8b29d13ea1758d731c7b9d627d8f190c78584dbdceb136c77dce54abf))))))
(br 141
(br 76
(br 85
(br 79
(k 7 13 0x9998e48c2c359ae4f53613622daf0b3fd056298e20b1942d727b0ff8f890b14b92a669c15ae1dc9398a6b89a5c2a8ba3e8516a7135788363c54465ae465253fcf5a1869a86ff11949521a19a70b8fa26eb26e2352d1e686536321f439ae446b16568f94351462c74464fa2e4ea62d3626f9)
(br 156
(k 7 10 0x12b47c3ad4e14ad75793f48434ceeeb1d64db1e3f0b27e35d1f3c54a1af0b494539a71f7591f7c8eb3e5eb0f075c94f529e8623ca79591514a3ab1c75ae63e6bbfc5288cbad8a8aa3e2e51e24c7d18e9b2e55e17c1d58e7111563a0c7aae5fefb)
(br 57
(k 7 11 0x23b374acfb20ad71d69590b414eb6bc7c4853f538a79592b4848ca433f6bbfc485199f91350c9dc652975895a3f297cc3c314ff418f98793f3ad316bac4959ae465f635c829ea918f8a1bac53a26a1a3ef987ae440e6e4750f899f642d053ec829f73f1f685cc5aeaf)
(k 7 10 0x3ecd7119a1a56485196bc3c465ae4644bcad4eff1ae13d4e43c69b5cef1f1f6232d36babc479ae2953f548675c8ff13695c7d8e26e899f67535d5e472aa928f517c6babe62464879ff2523e988d78c9f67fb1494bd5d623ec72be2a5d))))
(br 87
(k 7 13 0x455552cbbe3a0af21233336bbec8c8ce1d5de2a4ef152757d863bbc54bee3a9322642d218c892a2ac7155464ea7aa2afb9c94540c4c555285df0b1553a92a24e2afb8e8988f9a2a43134f86d48c416430b6b894c4c92c8cf987a6c929039b90f207374d8f54747ac3d4e24e9e9ad1d43c9f898ff2521ee669f08f284b24dc749fa72a9a7b0f77891a430f232898a723e4b050e64c4d60773d3dc2daed3)
(br 99
(k 6 9 0xfb1f68311f7f91f75a4c42dde8f877a1e4fc2e327da6c7d88f49862a2a82bed06b11f623282bed063bd26139aa9d482a4536b9)
(br 105
(k 7 11 0x8f26e77a269f113829197fa5c87885a0a879cd4a0e7054b8878938fc2dd643d314e51925c28a327321e797ca9c47cde4790f50890a0c7aa852e1154785b1d65d1ea92a2a593b85d22a59155069d4faf41ce0a3e61e1d6831d67cc3c8787382b5d4e3bd050ef41919485aeff4b8eb35c8ca4a8abfc8a98af912e8cc153eb1)
(k 6 9 0x3d61e277190e73947e1617a5cc2d3eeb08f7594e19c878a17793e732423be32fb1f685bad7a26243e467318a0f3317abad629b)))))
(br 71
(br 97
(br 125
(k 6 9 0x17c7112b90a0a3c8a54749144d6431936474e2f9256909d614741ac58e0baab12a1cce2a548c640b3193a962578ac8ea912c55739)
(br 124
(k 6 9 0x2447592226a42a9e1e21eb17ad0d3707129d22287392541cea6a787c7c1c539489612141ce327116d4ea6e38ce54a19c730c6eb272a2a6b0f589571a66d28669a44948eaeb282a1a8aa9c3d4f2b)
(k 7 13 0x12b1129cbd457a322cf290b1294e21ed3b393d414e9143d4a2c4a775c66864845294f39061559394654a53a463e4e4a08939cc642c4a59c86744d6c5594e3892962852a46334d12e4654a58bae56ff23a294a729a98d64558732454f2995c0c94853a463225715099a2aa6cae32a53990f162485595294325cd353cad1305)))
(br 85
(k 7 10 0x2327da947dbad1511f2e522f90a98a91f3edd62bc389b4a6a45f3912067d8a97fa622444cc8348c64a98a87ad0c14f438ca3eff1195cbedd65d2622a62a119a18d38fbfdd61d73317a3cd0cd37ca7c50d4a75869b5c999a71f14b2b1d7437f8a908aa0dd6b12623d5d6b97d887b14bd0fa3c94e418799b9333ad0f38ac5f339)
(br 105
(k 7 10 0x2944a5fe82a7c52852cee062960aa71033e63a3e6721377ca0687cec16632754154aaf1de6b8ef4e505256f9529294150f21ef94d83da6f47099bbdff390f977c3cd757852bfc9b9eaf90a57f9277ca7499a253ebd)
(k 7 11 0x8c972bd172588637dbac7588ea7263263034d87ca75264f81c54a9b3ac81a0a935481f28ac9d0541bec4189f20df27dbad62c718a4d89d2963a18e9094b1d779390ef358ea830a941ac41df196baf43e49b153178e84d953179ca4df6af))))
(br 87
(k 7 12 0x1a6a1a9c8ca6c8c88929686464f99b894a334d294f989a0c699471f333898ff3e50b7787b224f94da7c09ba4d8e5ec2d362430b538a1bfc315270b778c526c315265891952a0df73918a13a4a94263316262947cc4c7cbbda6129ada24f907cc4ecea1af5370f1195e9594e45289b5ec65f62622ae9f296330b41482a728cc3da6d7)
(br 97
(k 7 12 0x87844a32a1087c4d2ec50633152efb41ac44647dce4ee414a11398cbed0646495a731f11f63c3d36a50eb7f88fca4f9464ea50d1f9c86292f2cc0c4fcb21ce3f050e24fcf9628c54b87123439b15d6ff9590323f0511a4658aff488eb44d25464909e2aca727c8a51ecb343284759f31f03aa76eb8ca527cb161ea7)
(k 7 10 0xeb2529c90f4e5f2d30f969a7c3e6569ca4c8c841a5da61197fa0a47cd785898c4cef7cb4d3e10f8cc2ceb53af442c85a7dd61de931d67da0d8e3e5391fe315317ca728320ad70f9a29d6464f9879056ba9c1ae53bacff8ca0a464a29f4c57ca7da6b1)))))
(br 76
(br 146
(br 105
(k 7 10 0x4dd4a4b9d67320675a3c3f89f35cf61dcff75890bfd2e3acd743cf2ab08f7ba0a1acd73adfe40d0f21e529cc81a1e21e6d52a3d364548f21675bfc1ecee1d6594191547a753ebd0da8190342e6e25d3a1b50b40c8ac3d5620cd72169f2adfeb110b40e3a26d3e3bc85a9c949569b24640eb68f87849d3647c149fa470f1424a8d63dc2daeaf)
(br 85
(br 129
(k 6 9 0x8f20c1c67e29d1323cbf758a5c2e631d13d0d727a68a49c67e8acac1c52142d36456563162642d3f0ff3f94e85bae870f)
(k 7 12 0x50c276769b92631666524675449d14f3fa1bfc52d154855e4752b27c3153e970d75f98a8b13e6babe661696ba5705939477585898a671e49d2be1f1318e31c54ccf27988af256c7095a735333c9c6395f0f5292b44c8ca73570ee7b8a93343c2a69fb4cc46298f2107929cd72fc5f99ea7392a68989f43c87d4d21a196dd70b))
(k 7 11 0x13e31656f71e27a8b690a3a50e1eaf1ee1392870fa9abd022bd722629187ba1abc98a8691ae58e1437bafc4d9216babc48b1d270b17248d314d95b4ac788f1529728ea6c5387f52a0d7e1366743d5f0304faf44e53eb98590b6388cc8c51d2b7bc4c18d3e11a93885a19acc541bfc6b89b19d431727b4f8b941c2c35a3a3c4a1a9cb941c0d7eeb)))
(br 105
(k 6 9 0xff05d47a6c18e766b936a70ff44d0615c7f21e8f3c44550f3fa8536bd1feb110f5390f1e3136b878c64409e3133d536af)
(k 7 12 0x43c4563a204b90b6f187abc2e42e4b6bf9583147fbbe3a1fe56bf458ab9df1d1523c9163389323b3d2e4ff2b2bc549722468aaa4b977b1d370312705cc753703091c85fe4ea2d7e1731911991a26819032c88c9d526485371d0f54989390b5d5efb0b18790325641ac48cae58e46454c551318a314b23163a6b8fb40c47ceaff54a2c5ca2a4551d4ae262263f8af1d81a6c3d6260af197f92b81a0d7eeb)))
(br 129
(k 7 11 0xc322a5caac2acb234972830a52c4a744850b0dd69194f4ed5f14e55ca62b2b2629184eb0c8775826d3abf5282c9d6c35383da743da1ca557933079a1bad562bc9197e57a6cab5cc741ed5e22b2b618a0a531517294c8c57d6d36759150b9a1bad570f)
(br 117
(k 6 9 0x232a51720f55cd0cd355895a52a72ad870f11925694a9d8623aa11191a506a5119438c69f5f84319c8b0b99c8c350d338ea1e7910f62b4d56ff)
(k 7 10 0x25c4e632a54564e2748b2bd1d99848ccc93cae0a1199695eab0bd4dc8c4ea5a2f52991a2b2b87b0c9d9299588a9195293ebd13b8aa3aaf1278ca2aab7f8c5122ab2bc44af49089135e7620c9f99a56a582882a948a94ac32bc1129f296561c494a7259252a9a2536bd2ae1ed3))))))))))))
(br 130
(br 98
(br 121
(br 85
(br 135
(k 7 13 0x54a94f91f221725a78f527e4f8fe2d85f69cc419cd33694b25ada6c53d49468991b4f9152a5306aa3053e2526d12946932c16986d3e44c4da52b4d36294a48e2f947c7c638992f89f234997c87f5289aa7d83132227c92544e62087a7d6c4fc4e5307)
(br 129
(k 6 8 0x4a442d062a3299bcc43694a3d92f4fc9b9fd360f34d25299cc51e2946d5fc943e4a51379fa8e9b3f836cc499a94f947931216a53e442d3341b057f2b)
(br 141
(k 7 11 0x49c103374593617d27590d24d51111f471e69222711549294749595b4cdf7599f9ec17e7331eb2535520d79f97e58e3f7b1338f9335f9ce92a50fb2671f3b92b47d134f8a94a57ec112f7d92f8985fa4c6d9b86d31c4f91eb5ad92b0735f9354fc4e5211f2b3ee66524a48a09dce73313e47ad63ef9)
(k 7 10 0x35c3f9832b07f529831f08d949521fd330720e8fa563f88fb5d6a494568e2929313fc7e6611a52c941dc389fe7e0f25f99c7da60a55fcac2fa5b1363bc44fd324fc5d53cf22b2792a492ab24c51154a533f3688f93347a2c7f125b4a623fa648fa62a9529594a447cbe4fcccd32567d87717e3e899fd824ad37047a2c9f2d66f1f2de4f893638472d49f3fc4df327))))
(br 99
(k 7 10 0x991628b16e2b5162fcb1236a9499b48d8832fc8d917134f88d8ef44d1649df6b74c88f27c779f613f273c6268b56be45f9de4fc348bf38cb656899138d8a48f798a6477a26f945a9446d7e3ed1127d5a1bd1117e445069f11e419de93548f746d2b3ecef086d8d3b8dafd4a7b)
(br 91
(br 69
(k 6 9 0x56a7e83983292922b2f198a0e609e41039bcc54a12741ca51b60a644c66e4dd139490d7b9373be0613ed7306362449b0fe99a95e28925227e6e8191f7b899c7d137884fb0636f9)
(br 77
(k 6 9 0x790f30f0799888dcadf2f713f8192b2b70f40e1a5242a33f44ad444a46361e44fe3681a244fcda44a45e26727e225ae47c8dcadee4b5314954f44c9fc7e1e4dc9ba7f254ae0673)
(k 7 11 0x10f3de1a9911b3992b3fa3c48840ce65450d3c4fe891354de361fe56f95288dbe49d8f7959fd3e21649e57032b6859830f21af71ae60c6d328312b3ee4e35c4a5df0b25a5f9de938ef1fdaf2b81881867ada245a91339be44fb063693)))
(br 95
(k 7 13 0xa51362950656cf63689f09fa4a95224fcf927d6a27c892a4499420d2b52453e54cfc4cca6133a4d34d2a514af90f9252a149933252914fb04e71b0225329b2623f93760a4d425491d4949bc6c929258dd4533048a4c9fa0e630b52c0c95836c9495a173121a8daa50611b2f9ec304f98da56734f92b27e1fd33250f1a4a4a2447f9bc7c2369a528b57cc6d36f7)
(br 97
(k 7 11 0x20e991ee3f87934c3e61a789fd3605d789e52920e990fe4cbe5160f2d313799a2c4c8f622c9b9e5f27f47ab49490f8688324e94bbd074590343c7ba1f0d46d36a90f13f86b26ef747c8d9e3330839b9e27f4584dcd346eb68fa4496a4e4de067f43c43d1b398ef4acfe1eda60ff3745ccd1ea5)
(k 7 11 0x2c4a53fc9c494912d51e2d4b1294ff030892963e47c6c2b4b58f856be4c103a8fa40be55a5aa2e4e1cc9127eb58da7c489323e4a4c6d292524fe1a8da4d6a21a835488f91f87ca51b262449f30d5883fcad2524aa8ab70d0f146d0fa4c7d4a43c3dd5b87a369b16a3dc3f8cf5b4d8732a47f25278a36c141cac26eb66084497c44c942a51252d24a71f2168f9e22d64e2d636d708b8f929938c187bbd3ed3))))))
(br 105
(br 96
(br 85
(k 7 12 0x21e1a55a4fc944c8d23c94f38cac4681a53238d0c5693e87c6eb62664a43c9f1c443c9f2b4d23c8694cc951f1f07f9dd324b84c9dcad92852a1c39a9e7fa5c7ca34e227e8d11b0f12ead2f87fd9456a1f4f47c1c4694f4b93f131293a8d24d469174f222c4790e1d4872cc644565687be54a21e79276899fd32a7)
(k 7 10 0xea8f1fe8d9ac7fa37190f73f8ef99be44c87152aa447cea52ab48d91b47cf94651e11b95a0c41c4c24343949217fbbd521138d8a8c6e322a489a868d92652750a1bbd1394a055a9f11b54846e52694880ea738daa42568f9ce36914991f0e71b23e95bc424475122738dc6443e567888f126718dbe54a4ec81a4240eae839cc48a1e8f91f39c6c1ac5b2a92b46d3b3aa3d32a7))
(br 86
(br 131
(k 6 8 0x47917191294bac47fa3653a641bd224ac94891acc6d1e4cd16c312d538a9a0469232ac9e51e1c4589e52e55c3c8ff4bccc7f43d32ab)
(br 75
(k 6 13 0x1291133ecb48c87594c9c8f9293fca5256930be7f879b4aae4e5ee2a7b9b44ca2a788b1265ee7f11e7f94a911133bdfe295e2077a1c7cb4a231355ccc4ad1347e922bcff8c9195661a20c89ccd3f1b)
(br 82
(k 6 11 0x1fc9111b4994f4791b4fd243fcab3f88f2ad16991064783dd034cd1e6111e69264fe0b6611322caad0d4588da9d2319)
(k 7 11 0x1f424e5e8104797481559e44d9161029b5892921a50d2f94c0cf14988109b23cba409e5561568b0869bd861fd569b10b37894cae5e464b1ca5273c68647caf29e36939f9b492878c5c86c0d1b4d850d2949c0c4c93f1b6b8a6a6c55a643c69a9f899293c5de7b0549328f8f8ab4a4549328f9581a5864ca3cff1024cca4479ae1e46d5389989aae5e14e4991e2a53f33149292814f91f49ad63715))))
(br 76
(br 85
(k 7 10 0x9714f1947c3fc4c29e43072262964a1fc1fc7353c860f1d0d61cc79539111372f41cfe1c483c9429507909d51f2b14e9287b25e229f12e93a5a0a78d91b4edfe1f63e9790b5c4443f8ee39cc60e1cdf21fd4b0f)
(k 7 10 0x47cff1278e88fc865648a1e8f25e8392641c9788895906485ae9727e361066b8d735a5dfeb112b88a0e23c41a271141e521de48533839edfe0ee41a5c4da3c8f9364188389a7e36a912e489073993352d3b0a9a964a14aa3a9673838529cca90ea9788cad1e4850f14a911866ba3c2964229522879ce36a7))
(br 71
(k 7 10 0x256af2a44993e2f8e2b512246a9cad933959590e7498f89f35c918c88fd364235d1f2827ca9247d33accace2a523699887aaeb62bc7caace20a990a1ea57788d294a91d452a454f0711235d6a1e4224794d93eb512b43c87b5cf2ab4696909fad91b4ce9b491228793e89093a066f34c654b25027cbe495a92746d3313e8791b6b9495665669528529c4296568312b52c3c47d2b52a7d5311)
(k 6 12 0x9f020d53334fc4c46d4a2268da7d6ad7044a955e0793e51b1d0f91e51ad755835cf95891154a5c2c2accad0f35d1235d2eaf25a8d89178a9c43d5245888aa52e1e4f946aace307)))))
(br 97
(br 86
(br 123
(k 5 6 0x46c46d171f13b46d22a71e243e369b0fe20e32fb)
(br 69
(k 6 9 0x41d2b44c83a26f11de958753e4a54ae272722283a52174309192ecdd1e23d13253075591378ccc1e26b17e264ac3f91199cdd1e3c52977c0c2f9335793347a3f1b)
(br 87
(k 5 9 0x13321c4a5330fb7fc54998db1b3484a4db034cd1546d52931421fd0f297333494b4ccf28f)
(k 7 10 0xf29b1523c9568709b23cf21bcb714aa723d2303126478ff23d2226c9323c26f29498a547a46062ad298799c40d0f98878addf23bcfb4ac95c3c1edde95ccc499fe2972d88c0c8e2ac4947dcbe062ac8f93d443fdf620d1595a1e26c8f8199c5590f21ef14d899cdd1e792e93127e96aa2a53e4969299faa30314a7cc3e1a7f))))
(br 91
(br 72
(k 6 8 0x11b3dc3cd8489d3489a3436a0ea7033a367724aa6a2d122b66722cf7256b1c6e32a507311e8b838730b67108b1dcb6755288323d2e99)
(br 135
(k 5 7 0x47a5c3ca6c1c5f2a51493ca528d03b9594a25d36891fe47853e1d033988325e8f4b86b4acfe99)
(k 7 10 0x1df331eefb0938c3193eeae3ed5b36c6c3a9214d91a40d333e4711165915e485163fa254a4cc7d92e45c9c4d8ef45c0c7da4299c6d331d0e694897ad92921b2716994c0ca095ba48b1236531b3691f14e94c0c5293244c54fe4dc4b9168dc7c25c833bd124451a22c974cca6422bc7f1cc468551cd332927e3c88957bfc4792e5791939c6e672b)))
(br 76
(br 135
(k 6 8 0x39c6ca920eab1134ad2e8abfc3992e4d91e1fd5629c9b20c8f8da94106a73991f4acfe0e72b46c38aad2f11)
(k 7 10 0x4b917271f6999373ee431b2429987dbfd259389f99c24cce3fc52aacff2f8189b24ca7039a9e0e7dc85338dc7446cce398934b88d9cc8fa2c49a3e4fd1b53a5e420a54791b539cc5f91e8b11e20dfe979991540c14f3f7f94b25115338538f73f454b3113fcac7f84b9ee25e36ff53893a067bc3449d033387da5e7e7bbfc45a3c3fd1f3b9061cd4e20d7e47c6d4a91))
(br 71
(k 7 10 0x2572716248a568eccc224798e896aa2a548c0c58a6252c3c95852a46662872b14e77cee1f071624854252895a9450ca61f11242368924555b162529133325244c86564cd218e85894af9878a71121c48f9a6b28ca95231b)
(k 7 11 0xfe5929c56e36998491b62a90a84348b2a51364cd7e538af46d06a924225c8b29c2354f218d80e2a74b8bf1ad173f1164852e2354f1b0bf4592e5788b2bc9738cce562668b2a43887745a94a748846aae1f07)))))
(br 85
(br 129
(br 96
(k 7 11 0x232fb14f1309b9b486495192c8a9584284998c9668e8315753894cce4a26690a0df64c53389c7429e8b5391ead04989bccd4a1a5428357897a2c3fce699538398ce8d0a73a8ce4ccb28b06d8583f99a0d7e445212674f47cac0cf2b418b2cad1f0f)
(br 86
(k 7 13 0x9b05b3e51eb507729c63a265397d3218f474d9255353724a5b479e4538a1da5154d9f64bd2523286d0cfba89314543fe5652e264566f2925244d2b3ee2b6326e26e9b959f73f092a5e9b9b9f64be2751339291a499968868ba9925686a4a8f05da3a6cf27f226479494a4f922769227332527cad65e17c53cacfb9f897a9c53a3e9e8b)
(br 91
(k 6 10 0xa49e440be42c8f24a5191194a4db2b9f91914e2f9e6621c5f28d08f13673116598c9f2a510644cce20c678a92b27e97873abc750f7c95117447a2c4d94e419cd4a99)
(k 7 11 0x8b2342855e830af4182c9527f152af4d83f9654f2b12b5a91943c1ee9a29f33528a98acae220f3312964a8f07b2964a25f3109fc6ca6c44ea7b23298a4226d06a5a3863c4c909f614ac789cbc3d95152c963a29f1110229c7f23e222673f7f9ec49be429ce6458753f91111f4742ccea5958528bf1314b110ce52c961e99))))
(br 141
(br 137
(k 7 10 0x22c9712eff25629d16bf129a396251d154dabc51d11a68f91ec97a48304d6812da7c578c62fd1d2b5162bcbf9584b94d60c448d4fccc3fcaf3d8358b3293e56e22c9756911292205f2ad4fad47c92e608992944cbe4c1a0856932f9a4c3c7c91a5289f126f92942fa5d3223e9b22c971f24ba7d5ac7)
(br 65
(k 7 12 0x14a4a5827cabc5289f2fd82731822fa761b8b70accdd3e5fb04e63e47d8a595cd4b157ccc1fe45a644ace2a9528a9264469323ee7e2357e7314254abd83211524adf24ad830f111548a9a692b8a849cdc57bedf2c711e5482fcfc8f2fd164448d304e62a49b2c55e2b58e6d)
(br 73
(k 6 9 0x12131d32a52528ca42c11363e4b547897132a5132f91213894ec13acac23e6e38873538f9868ff2436126df6294c192c7429d1658cff4b8f91a56aad)
(br 57
(k 7 10 0x7ca5c8d14e4ac9f9985f94f2b14e9f29a8ab5e227b12e2569722d4a464f913641dae2f9e51ab70fb5791d1d57e2a52e0eabf4688126e2fa353ec11fe35c6b26ca74f888a7cff0d7388be53c7e420be591f695bfd1f27e66295073e61e99)
(k 7 12 0x17caf0994bb5c26a9da3caf838af609744795e2b4994b89aab5f30d12e3e51eb513b4d60e60a7c5792e494a74f84b9829f908a95249da6af98789f14e8f11a38902975a8f920e7c99c83982af1021e64a35caf3884cc3438ad54e9731d0c2343ca658e4ad1d27c47cfb2fd8c838ad8fced162762f9feb520e9f4b87525c9f0ea5aa3d5f33)))))
(br 137
(br 135
(k 6 10 0x12e3e54a4a52d1e51ab7252205f2b192996817662a492f7ca6cb1a5cf2ad0971fe5e50531234ce22b491634bd04ba8b64bec7313c8972dc98a92a596a6425c83a788d20c838a59aeaea1a053ec1)
(k 7 10 0xa556b1c7c96e3055f4b2564f96e4ac9f6084b9176956ccc7c8b53c8c74c82c9413e529a5d5d8230445ccc56b1e5e1334b2564644cca53f3383c54639f21fd4a27cd74b8c715e5fcad6e22c264714594f47cf2970be7f1f24ba7d5a13541a2c3fab45fcac25e663fa7d8327))
(br 125
(k 7 10 0x35c33a4c8312641abcc7132535821524ca0cad888ad4660f33152838a55b849906a96088335c8e9064bccc88b1d33210fe99a4246499be4388f93fd0d5a09790a6441c640e31d35cad49906f95b845ccc486c2930f9484fe2856157a0d8327)
(k 6 9 0x10f1ec45a944598ead0a518e8d8c89b22a9327e87a34f2116a54cadc4ae4213ea716e92afe662fe4e24c18454c9e568357895a0e1ec104a5592e9029f9992913e870e299a2d5f07)))))
(br 125
(br 91
(br 73
(k 6 8 0x609f3271127cabc8aa2290c0c3e64e81c34578af30666183338a8774ae4eff0972f9138f8915f92b25dfe036a0d13550f924303305131d0717cab55f1b)
(k 7 12 0x14a569951b14d3f95e77b1c2be9286844a949da666f031ae869154b511638af2fe371326e25e63d2431e8f378190d23aa391948c6c2b55e8fb1e269b07f99888a432f22aef1fe062955e49c95bdc5654b038686725c55dee99abe3649c2bd131b12e57ccdfe2bc9124296a4e8da66972ee4cdf249d2b4ed334ba658e83))
(k 7 11 0x264ad142529528388cc6c2271b39848c6d429360844e1a8da6c40a2d32bf1066ba0e216d726e3de36830e24191b20d523fd1b0bb2144a4d820498c9337ca0c6093f237153055249cff46d138c92f434b0a6a5aa660b65aa06a31b7ca4d5aaf14a17e8b17e9b4c84d9333dcac2a532831134588a92e9941ab622c7))
(br 129
(br 77
(br 91
(br 146
(k 6 9 0x2648e9e440859488c73c9ec48894cfe324fcb2564ad9268f21ec73c4f26d0731b4c78c932a51228e92195a1e89)
(k 7 13 0x13f43c672bc859cc90a4f4d44448891486366386d244ab98e5d1216b922739bc6435c48d0d06132488f343538d7263479b90fadc345f88d98e61204992528da2457a1e5f936920da236869b4c75696146d4d44abc488dabf41849a3c3990b33afc204798a94d369f24854d44abe6e22c7353cac8795e4ec8aabe362534752463d465e28f31526220915f8b557c6cf107957b1e9b13))
(k 7 10 0x20c7554abc57b5c8c91517f5b14a31d1b4d958a56b854cad0f11a5894ad78883cad42255e6ba4cb117e6ba964a8f0a597a220e6a76b92b14b254448b14a88aa4915fa64434da1f26d408409fc3f9f29913f3f95e93295ae07b97d1c3fc443fa958ead))
(br 73
(br 99
(k 5 7 0x20c4764a8d93145492a96568f1625485fa454a990af06d57a3e562be26265deb7)
(br 91
(k 7 11 0x1124cd0c42e1a8dcfc7c8891fe99a6891accdc1de95c555a3c8831d4512d5124adf235cef46c5f87377c2c488e72b4cd8426e95abc57ab51e21aff538ff2be26234ad11e2f9fe99112af6bd2c06d3e48957cad065682bcda2d8513fa432b42daeb1)
(k 7 11 0x3ca3cad1171105b7f91ec111b5288b14a914c8911cc0d27348a9c22dae1a522a160afc29e562a5066b892d2c29441aa6232b11d4ad6b1b478830eb4b113211066b94b959b58252c45a9652e567f2aaa88ffa685949294f6994946964348b42cde6d14934ad55aaf)))
(k 7 12 0x14f3bd823bcf647a9452d1e4cd21608f956962af1295092b35c47aa532bf0488918c8f27ca3d5a0b23b8591de6e6b93747c649bbe44de9a20e4a89528752443c88f2fe32236533b1de2357f1308f9d9111fe6e21a7f9f92977b5d4e55c246768f10d3f92747cad13038a451e3e4893fb5c225024ecd747afc455219b8a39aec194bbd32b7)))
(br 133
(k 7 11 0x31c2457e224a56bc6c878a95791363ab443c5fa1f1b0bf8dd8d0643c869e2f727eaf09f7b88957a1e73a1878abc93a2ac789adc568939193c69a8b0f21e371449216ba32af11f3bc994669ac75b8f117f2710220489a4a899489493595d5de2af6088ca7c8c9831f23ec714e9babc18e914c8af60afe3693)
(k 7 11 0x4b5518691622c918d88aaa43aa958e992527c8818a8814f9153e47ca2a991154b4fea563ab4949e2117292570d3c64e257194a54915a2fe566d0bfad894a924997ad4a489f8ca4636113694c4f91417cc6cadbc425f6331ca61e464f91f27915ba6a5ef125e56cf98fc6c92a5e496b70f0fa409224cc558eb7))))))))
(br 123
(br 101
(br 121
(br 143
(k 7 12 0xad2d4c32942a469a951e3b0a52a52e2b4a68368fead2d6c6d311e44aa5264f0b12a4da0f116a8fa8a5b5b2b634ec6a9cc5122645ea6df26316a2a697225313f898ae4f1999352dc568755ba5cc12968a25cc12a73126260bc64f2b15a4c527368a9d45275a88f4dc5696ef1998a9cc45895356be4fe05f40ab44c95a5aa5c4ca968a8b)
(k 7 11 0x7f2fc1722c91e9b2851216af115b2925e87ae52e2ceb7133b3936b921e4dcfe2dd8ead18e43eceb19885f96b3731d4b251299792d4a61e5289b50d2909b94cbc16a5289b58d165e294995fcadf21fd2d1455fcac34d5a5c96230d521729ba2cbc549865288f588c75bc3e630d))
(br 86
(br 73
(k 7 14 0xee1dcd23290d36d0c60bec8da67550da86d8c21ec72b163699531f2369294b86836a53639590b15398ae494c945c91542e532ba786d28b1b1e260ccc609e32b8f97c4a6161b4a7d1c36a1b639785a8db638f9bc29436b068622a608db198d94d30656ff13342e62495276090d26ea990d3bd0c60beca281943bb1ca62b2b97846583434adfe50d3358cb18bf5322c7c9822872978cae3e7f)
(k 7 10 0x232264fe539112952e1f27f0f695a5c97a9e4ae3e8b5bccc4b88b31c878b13fcad362669da64998fb9da2c97a1e3f9ff2b5ba0c9594e22a3dadc99295162567f0da8aac4a54d886a56751e25ca6436a952ed30789fd3243886cbd1f43c3c65e7f4d8514cb1f1f31b14b330de3a8a599dc516c3))
(br 135
(br 97
(k 5 8 0x11b494f54491aa721a78a369b075a1943b38a1c362e97)
(br 105
(k 6 8 0x256990895483a8c32b52a3c3991ea728a3e61a5c9179d87c94b4511f3b0bd2951e3303a902b13f92e569b)
(br 161
(k 7 10 0x5e982a1112a91f2b10b64347ccace2a5039cc439be5320f941cad4ab7047cecff318b129498a6498a24e6a729e2dd062e4e69717a5b945528a2ac485ae66218795d15f24ad0616e435633117a0b7308eb455a94558be4c69b)
(k 7 11 0x10d47d3126a52858cd51e4b9153e497294a913185a656f2b24a4953185a762e4b113260aa49d8a91f454a8a639733123ec6b795a0c528735488d172a94b8a91e27b11223d625291a4b5384951ec74ad6f33))))
(br 149
(br 65
(k 6 10 0x12714a60c6d151625c8b9514c75b8a91d4612c45bc551f4f17223c3fa6ca518e454fe93589155b96325223e6263c55532f11952bfc469f2448b74c8b75481826d8c952752254abf)
(br 58
(k 7 12 0x29c5390b5295212e4cadca50a54d92ea9b19cc2dcff5388f2fd3623f6911e5fd5c5896e133193e54b4539d0c29ca9232a52de3e14a735fccc3e9154365e29c97232a517294ade3e2e4b52dca547b4c17e8f9cc8f3fd821c48f09b36afd4a5a5275b8ff1fec114938b1d522624d1f47cc356a30417f454dbe410cbf1fd362a50b2fcc57293)
(br 44
(k 7 10 0x28446a9de20a7206867f4c98c284a5a281854a58c64da29de22d2b72a4b92162c633532524496228b1f3fcff434c9cc478f62c46142ce60e7435363e22c7b14a735fccc78878a9c5394a8725e5e25c788e6a78f846a9c1b5629b16e993f854a6454932b715330a951ed3)
(k 7 10 0xb1514c71165893145443b054223d4a4bd4c4391e16af929536284fe47cff1fe6d3c51223c7c94a1b63e3fa6d634312e4d8a547b4c34d6a609722e4a11726096a8fa78b72e4989f2a6ad436b04891313e4895abc63e53450b05fe93))))
(br 65
(k 7 11 0x24c8f12e47a944c86d52afc3051a4dae446d521f65494b3345adc4ee8a23e6617c1265e6f3fcda1b4893e5153fac47ca2a5c942233153e5621338ca233145552c71024691250836a4c499a49b9d48d8758c8b78a9c41b48d1d6334d11a3ed3346d26c1549192a67dc54425f62d32f2a7274ce32750bf92a254a2941fd36328da529243e6368a8f929632710f929632851123691952c956355)
(k 6 8 0xb9136b114988a6294aa488854d05498d87326293a4e2afb06d4d9314c8e60b58dbe485cc5270d045a656e1b47da167f1725fccd5225c8f2dc498e6bf528698fe9b23d6319))))))
(br 121
(br 95
(br 143
(k 6 9 0x53cb995a4ca4972298b1a24989b4449f2910895a9225bad8992968a2644dd12bd0615ea94a4cacfe9b)
(k 7 11 0x4d84d86d41cfe17291374dc6c4ce16078c25299fa6cda2d4a13d8992668589b30c254a4ec9fa6c3dccd1b0a54193650c99d3d270b44c94498835b854db4e62249a9841d4617cd15360f952cd4112b941adc26506a91123e4c25b525b481d68af928a2dcc5729b868869729b3c4419733114f9989b29e939fca6172b))
(br 143
(br 97
(k 5 7 0xa516254c6c2a4768b15a5094a6b0b79d824a5cf98d93f07f549135b2d61225badbe61a9b)
(k 7 12 0x2dcac928e28b0992e68a6094913271459ac4b963448b1d25f22b30d11a5a922f1122b90f22636344972970b12e682958b9185225bad82f9335b0da244589e52f492564bae68a9b11629415a5f959724494a5b14da48e28b478ad2e4266925c8a525d4fadadcd629424d1252ad4206928686d2051149652b127e9593f449454bae536d3))
(br 149
(k 6 10 0x129172478834f893126f92941c5f2bd2527cac4a78879f91eb94dc341ec8354a16c7094c2cbe28b6717d3b49d3e183294369e0b93987938c354f07cd16cebfa7e9f4d92728b7f0b9a2d3d1eb7)
(k 7 10 0x162c71356389dc0d6e8f2168792920687bc68646c5b88952bc5864a4f120687a7eb969a6c549861fca92dc9db4d1e43c87d3c9b9254a67e8d8892a5299794f87b0c9f94f0c23bd6d254a61e2e45cd3d5b97b4d370d))))
(br 105
(br 149
(br 91
(k 7 11 0x1734d2328a8a91524f9848d9485f43d7243d2f24b3f49c7c9124bae61a8311248952468a924444875489336914a4a52222a354cd14e63e44a5199fa62245f24b15244836a448939da61a1221cc5f42be41d5221cd32c111f43c96895ca9c308b49723321a8a8a587dace64551f29a516d74f126a28b72f2f86b16c3aac25cd3525938a72e43a9134122b491828aca6768f)
(k 7 14 0x1fc674dae45c84d9264bae4b52951f251724c90d22a27f4327e9336ca4b95894a4782f91e932954e11f1fe8697a4c1272f50e521fd72b14b9254fab422aa54188aa951e50c409268f4f8489ccf123c5ca6447d721b51e930f97886147a954ec1))
(br 143
(k 6 10 0x2d916b71376313b276a75b85396d829f03b91ec19d9370f04f8a752a3cb630c2952e305265b9874b35853cbc52963254585c99c8f4bc14b1797cec789024b88f52d0d36ad)
(k 7 11 0x2b41fe7b81adc304c2448225ff253da7c868949e25cab456a1e8f928869e25cc9421e8f5a9625cc441321b52652bc64a0fe4fa1e8312f8c9c4b986ab6869b16e60842e32216891129f2169192adc2964a8cb06aa29e9da3c52932f110ba796e4c962b910b26d7247c649d84b94a9aa6317a193b56c458b74f97c355a217250b7a1c361ea7)))
(br 97
(br 86
(k 7 11 0x378a957c6c3fcf1a18f13f881bc51b5b8ff1231b8c83dcfd2f1f250e1f3b2327cc6e1aa721e4a65e1fe4a132a5125a7a5ec729e928a797c360621b2f43e369b0c73585b9ac8b0ae63a6e7605b37a449322c4891663a6e371f0fe24d524649bc448ccbe1a5142be6a97c663627e8f87f9bc4457c6d8efb)
(k 7 12 0x92cecfb2767db044656256519529f250c97bed6e4dcfb60c6c4d9f6528833ec9b14a54afc4da9e360938d8d67d906a523e8d91b8ca9d8227ea7838ac71b31e3e9b1063891b47ec6bf1032d943165254351f8da9c38a9241a1a63bed6e910990d6c12dc3c529929ec86cec16e38c7df31b538b746d370f))
(br 125
(br 91
(k 7 12 0x63a367105791cbf1228f38c0c46c8f12eb93189111946cc7a6a2a711159591548d24b981a6c3a91b4884c8a2c66567521a9129a46e2aad389451228ac6e9209144d3450e57312669892253caf4c43ac6656c15ca4c17263c466640cb901d54a60a3e074393881a3c8ca06b92070d9782fcbc8c9334beaaaf8d855e328aa9e8f1694c61a8d8b1464892e69a2b319ababc4495798a368ccbe5683)
(k 7 11 0x24c5288cc55271b10b4c5728cb0438a2a549622a454c654a88915464859528ccac8c8a98a83ac6656a560a0c9b9034d849cea8ac243ac650625f31233451099bd34456379110d38972424b9a68a906d54cdcb998d0c3f952388a99b9190ea40cc572c149ab44c8a52e5154d8a52e45ca2a9149a222bca0a62a2ae4509729160afc295364189b15223d6283054c547b41ab622c7))
(br 129
(br 77
(br 91
(k 7 11 0xda27e9d975132548afc93a629488f1733113f85ca63208f3d85d44a442947b47ab64b431314365e4552522b2f47879172612627c92418479a288349545436d26d0c24c972c71493aad55e112164e65a8db690ce399245296a5c98446d4d7c88b448a2ad25b29a7336a457f2b)
(k 6 10 0x4ac0da41abc24526bf8c852a3c2d5f28aabc2651510a4cd3526bf95c6c4889fa4c2bd135918ea595c949b89ba867557c448a9113d93145495a867f0c2b51028691e6d4991111e3fa958ead))
(br 73
(br 149
(k 7 11 0x1531b3048c94f8586d549192a51ead07cc6d0a3e48c9f27129a979fca9569828311ec70be535fe51c306b2928c7a6d9d5e21a9797c23a1aff538f930515172751f2a696349cb6ad47adc2348a959529c6362b298a9f43123611193a9228560898a14ff07542a656ebf)
(k 6 8 0x8da86ad0f6608a2cde36830af41b1c1ecf956adc46d5e488a69ec5b0da5491b8c886d3e16af56a9c29492abe362dc464f9306869bc6d22bf))
(k 6 8 0x14a8303fa966ead2364c95b2b056c95fe2ceff25e7fa4e8f1fea795adc2a56e236990c2469524cade56bf)))
(k 7 10 0x95ab450e56c131ca793e3f88157a1a30572b71439f89112b5ca1a5fa7855d832b256a1a1a98ab55ea7119456360915cd3c465225ca7c48898ad30d2e656995b9312327527c788855ccac8d90250d315ca4582bf21e2457e638af09149906bf8d94314398a2a9331d5a4ac95925435314aee68328e9fa9e53656932562537f43d3e46427c449bd225a8db299fd0d6e9b)))))))
(br 133
(br 68
(br 91
(br 120
(br 58
(k 6 9 0x7793e9b23e9323e47ccb3be1e7313779a36998933ce4e8b28644ca1a62ef49abc5366249caf116bf86c0c899294860e282914863ed3)
(k 7 11 0xca42a7c518a360a0424536116f334d3e41c93afcef5197451a1e1a6c14fa348791f44de647d3184a94869de49e8249d0398a422b70d41eaa1de81d0c818ef51d6c81cc440d3377d363a1471f1de81cc61e47c81afc45a6c83a1ab39162fe06990eeb387f45a06a5798505463f9743f85f428af22ca334cba9920ead8fea3a9a53682a510724e99c4cd64a43bcbb418f96798b053f79))
(br 148
(br 96
(k 6 11 0x4f9522a516f321e9588b6b895a0d1f106d74f8d75393154b4c58c739fa9e57a2627caf6b8d38fa4a93107494659896309a92c76861963ea3)
(br 146
(k 4 6 0x7993f332a2a5ab70343d2b)
(br 76
(k 6 10 0x43ca309f40e4e21e733b9033bd46491634f9ae40de687da450e0f21206578ef1e73f43cd71df03399694845fccd16750a1cfed2879698a822ca63fcfe432b)
(br 66
(k 6 8 0x52d2743c95a873f41c34d4e4f8b1519fc79a4e0db1f41e3634ca387d6c26de6136f37780ce939fd0e5703)
(k 7 12 0x29c46d2246a4c90a1e9b15d0720e46962a30cb106d34f91b40c73286af4d8731df0323ed32bd26106a9204419deb1518698ea9113649abc58a8ec249093a66cb34cfe458d322d4e40c79a2d36126b9578486c68ea362d35b7992183ae5461e68b0775c90f539dea30f39891b8fa1a9315b69898a86aaa13333fb2d525d)))))
(br 92
(br 144
(k 6 9 0x99107b1a7d967f08da659646d034d926730d749abc1cc935382a8ea734c91f41d5257b4c4f9323ec7727c3ed0732aa4baa3)
(k 7 11 0x34d1b1a651a0628e1ec12568fcfc122d312254a8eb627c489a6d74ae9a12647da647d465d60cb4959ae8192547c3fcae4e50d1f4ad2587da4489ae958832bcd313e41a8e4e1e73310679a8c92da60627d3f40c32ce651bbc1cd9669cac69a8679a4b6924a1475b14761a1cb61f310af4d93e1a6a729aaa87334e62a910677abc77a7e6609b399a731878a927cfe27e7786b4fd7ef306b5fa7c2ea0d4709))
(k 7 12 0xa34cc51a67310fb4594647cfb3f8fb609ae1e6a34fe632724e496630306096a9326d5e24b332d5163f8f34945f906c15186babd031555663a79ccc8e9e6a339c241e687946c1116d78f8539af1f2c628d826bc1e42305251af1f84c6c6b84dd6cd78d895da495cfe0649c5a94627ef3496d303989071466995e26e7e27ed328e0e7113f2990335d3faba0c8194669a9c41d6995c96430d))))
(br 101
(br 135
(k 6 8 0x2c4b92c6a19fc2c5de24a20662b13ba8c47c99cc65278a9c6088fb063626aa3788a1b043ccc421331999067f1de92a3e98a8d729f)
(k 7 12 0x1e6a10bf78a9c6090278855662a6c25729f040cad362048f8a6c7ec6b94fc9c5f883c853f1b1254c57e3c5de4251f22ebf10999bbe3a204f109dc25638fa0f1b22a838a524cca40ac447c8d7888fa62552ae8d4096323f4723e8132b0423ec19389aa3ec19095749ca1a628fd8e5a23f638d832a4d3584ae53ea323e5192b53860a044ee3f1b2628fbc53ed3))
(br 87
(k 7 11 0x26cd324c3bd3e26e835290326f091de9f49a8c16f928f59fa4c2df4d92a8e8624c4193ea30a341c0e6e6bc6c17321418a510252a0c3bcd61fd7141a7d461474cd3faaa0c5654a4ccac95a624852d4cb5da70708db5cfb4590f04089665a185d0cb434185d0cb0710f2e898974a1a04caef35a7d4644d2b0ce51cc40ea474194e5f85cc8657432125ca56fb28644d372432babb5d26c1)
(br 95
(k 7 11 0x78906f320e8b09b3398226e78a1aa50fe2d278a94ce9b17221aa527a4de70310609f4fde68199d3626d0d4990316ab1a4d171b163469555286d1e28b236789a4788a98da95220aa812c68a9e25d23449636a524a8d87147d22938e85ca1327129484f1b1c1c9290734ae258eb71b055174409966246cb1c2686475638fb053e41cfb23eadc6c49c0c4254ab19267dcfde6a3)
(k 7 12 0x45bcc589731b236a721e4f87f2068daf44360619e36b579a6c21c2e5067f838f3172126f3589de3e21a40bcd1b1e68daf4798f1899aec14f8a30b127c9328c998f8996bc6c4c5630711f8d94735d3249b054ed3)))))
(br 73
(br 96
(br 92
(br 58
(k 6 10 0x11f1316597e7d8b714d8fb2e4e7f14f539ae46479cc57f032566b879a374153478a43358fb4c95899a42a727e90a0c42666909ae86133484d7439888ec2495c85f649d57485aeaf)
(k 7 14 0x121489748d12b49d3328c9f25a93b5c4090a49cfeada0a42214790fe51a66819884ad1f93d0454cd350e3f2d2568fc8412299428f240cc6ca4d0af428a30f651909466aeaf1027f56984244855390640d279891b2365f8f8912348514657ab4d634c819cc7f2bdaf29))
(br 148
(k 7 9 0x2b64d32c99c9419c939fd565789f2bdae830f1959521a657cad3246c39d0d3147d2234c996ba9c338e6458bf4891d3cd4614649cfecb1463ccfebf35d1a1e6bf35cdaa10fe69898a0c6b578af5389115f576b8a316754e66939fd96ad)
(k 7 12 0xaf0d332e12ad0832b6b21ae65ab61213365a846b8d7818d784a9ce7371967988ca9cfb9f84650956b2c833f9210ad6594ed3197278f84ca32912064cd038c9d45194f81bcd7e0d254a0d5eab057c264a159a1abc65d8e320ea51a7cf32b28ca446594ead8fc6ca18579aca195850a6435c2626103090ea2fde649d06999882b5972746c65b4c7993e56a8e3ef1)))
(br 138
(k 6 10 0x1af192323e9ae7311956919489524ad133ed32ab2261f5dec70ad9b97f1b1099ba524a64e27c27e125587d94ab5464ada68d8264eabf2568ebbc54a7d8ecb)
(br 82
(k 7 12 0x27e128690978abc18e58c0e3215f0d2065195eab122c74c89f2b613250af2fe1229cbf2a45fa661a17e4f9524c95b594263e2fc63a6c2b54e5fabc5fd8e331b0c73c51b5f84fd463c49fc36064dd474fd8e4fe36bf4c8c75484fd4681a36bf1317793189b1e12f304fc9c2ad5b09518992a48fc245693f198d91f2ac90a4f0d6984ad1fb199d274b48fa331b26e4dde64fc258ecb)
(br 61
(br 159
(k 6 9 0x5cc648696b292525cc24f10b9958c78c90d3c43fae44754656ca45c81bae50677abe86b72522bc50d5e63a6e32121a1abc9b86c6c28d7ef3)
(k 7 11 0xf1173210f335d730915e2be062fe362b5e263d4457a1226eaf232bf8d98e0a3090fb4aeb234c85724dc57cac96c4de2610af31c578fe63ccc2e45cab55e63cde129093744c57cade215e5fc6636750a331cd3968af34ca3b1e12264f115e69ae465b1e4231c488c22bceab916e2b55f430b3ab4fe63b2c6384f9857213e56dc653250c75c97ef399826d6eef0b914e4187f5cab6862e49992abe0731))
(br 152
(br 47
(k 7 11 0x35cad15e670912a481a6556265e22bc8f921a7b4d722525cb4c77ccc2466f0392adc49d0334d6e34d5a58869956b184881afc1ce06b74c87312242b4d72f3256435292e6c625a849fe66252b10feb92a5a6cb)
(k 7 11 0x212af206485035589b44c95a12ef639e21df3317e1ccd777c0c959224752b4c95b3f1034fd365690d41abe86b70a895f37948569af2717e56c0d320af40ab61325056c266615a3c6567f938ad69b2c0feab26669b2d6227e7f07381bbd6e0b184bbd8e4fc28e7e9918e3fc257ef3))
(k 7 10 0x12984abc9ba568c8c72c6ab8f839a1a84c644d9e28488357ca457c8686b70bf0e69b2bc57ab632505214661a127aaa4453ab63f1b132848ad1e48f8b72fe569923e46e1aa9a085fbc50d0ba3890d4caae4228450d6eef0995bbd426cbf81c3652f3))))))
(br 88
(br 82
(k 6 10 0x3cca310d41adc41b2c81a1a2dccb10d28d06af35c54916276d3429469f8d856a8c43b2d8f1904fa8d9615539adc3fbcc27d46cb9b8cb28665c946594669c7e362b421d5aa30ef27cf343b2d8f09)
(br 131
(k 7 10 0x51ae499a7f2913209f35cad9aaae3228c56cd42b5468107d4cade53151565b95e9986f2bca88b7b1a7d4613e8113e5794735146b794c6c658996986bb4d5e27d3521a20d73475188d15e2fa644f9af355591b08332ec6a7ca46989f51ae56f21)
(br 138
(k 5 8 0x6b9ccc70ad1469f9b89f6bc6c87a3628d331bd0e1374f9944d9cc3aaad06236639bc63add32cb)
(br 54
(k 7 9 0x121868569be331b094a05563bd2b63bcc5484cc364250d2b4365234ca326e32b70c7568568c787a8f2551851b1c4c90940aade618f09103331566390940c9c51d570f659334fd270e70314628e8679ca4a889990a4f0d0f351b1d6f31)
(k 6 9 0x13ed326427da6b71a66389921e31d0f56a055612969a7c9b5bbcc5c881559090794fc9d8e2ac90a7da62576334c1a633a05574f0b9264e747878ab31c4fa044fade66cb)))))
(br 83
(br 105
(br 96
(k 7 10 0x55c4a4759a92b4c483a371faca442535948adc46cf14295946d2948a7c1d4872451b8c92547d3184a94928b93c65653d3f43cd653c20c9139cfc5ba7c559730f9890f25a8ba4432ea694972789fe3e21e8fc6c1bd223fae5ae99)
(k 7 10 0xcb13f4693f48adc2b5564c92124278d3d0f048c7e373f5b9b45495a2dd33151592b5221295690d54a2ca5a9e4b43aaa67e915b929252b513f53c8598ae51a27e2b63eb90d6af0488da739fadd330715a6588b2450d46e3229e22e3eb732e122bc732ac56bc532a5))
(br 81
(k 7 10 0x83907a393187a148487b41e362fc65949e28d22a41c3f906c14548a9be3a2bd153061e1ec96a7e2fe3657c1c48906c123715a3a645c9324355222b574feaa1528d2663a2525ca148d22a60a661e22d1b22b3f2868c932549b4949724cb0522b7)
(br 101
(k 5 8 0x1292ac73132968f28489f60bc51b1829988aa64e70f)
(br 85
(k 7 12 0x5fa2c3f8bf459c48da0e43d0746e8e52a64878a1a0e790a5a1c24fe56516ad0959fe668d82ccae061225b1fe1e05f9650f3fa644c51f2368fd0ce6910911a6b22457e8ba3845ab4998738da1e919a848c0c849fc4ae7e8fa2c4cc3d4ac1039cfcfe17f334584893239d0e1e50ca684c9ce872b1161173f48afca1c3e06b7)
(k 6 7 0x35cad1ae2bcef52b0495a1a5f8733c5de6badc578af5690f21e2fd163bd0f39c0d6e22a52a2caf0b79fa2a529ce369b)))))
(br 58
(br 91
(br 76
(br 82
(k 5 8 0x10d226f131cee8b0bf3f91622ceeab0bf429213bd169b1167d92b3ec90c34a6cc64e83)
(k 7 13 0x46d1318efb236579131e33345857ccc5ccfd296985fa2c45cfc55abd1b26653caf9fb4c87070fe1f689a064850341c5fa0f3f799fc81a7e40d7273558733cc19d4d98c0d3607d9f9cc9f9fd065f02faac8b56879a07373bd1331c5f3b90346d3f20640d0f4fde66710d81afc878af9fd0d366d17208b98c9cb93ed06c1))
(br 77
(k 6 11 0x50415eab4360623417ce6918dc6440e2a2073750e7e87903639154c56a19d432367898e510e655a06a1a054b090f306d9fd0d2250d5b2915e8187309fa1abcf6b9)
(k 7 11 0x595bc99cdd0d46c2b5de1648141c2483899cdd133b93344d7e4cc41cef2977890aa3072b54d0ab7db0506a90e68d8d35c8cb6385f9947da0d824644269b3110f98b042e5832955a3434c5f8ee38a2d521525f1333fa0644d16bf05497ce635c5f2fcf6b955a4427f0729435e4e5cb050614b0f266939727f0a6c76584a6b6d744c52b2c959ae86a0da69f)))
(br 82
(k 6 9 0x1ae56b4c79883a1c8360aac1de8b1f6ab79b1c304125af1b2867dc2460aa506af099a074355a0e2648ca6e360ab90b1c2666290c0c90c6de6bf21e15a9f6984c5569911f43c258ecb)
(br 85
(br 154
(k 6 10 0x2869f17256869ae4ad21e3ee7f8924234d34f6f318e878236c70f3d8bf43c54a7e2acb13e08b99a36bf48877226bf32c831c55246caf05f48b4d7246d5b0717e0e6578d69f5c9064cd0720d5ac1)
(k 7 12 0x5ccc4cb18e3f93ead10d948a98bf36bce628aa642e662244b92b46995e9994c1c2e6622e65213227d73311322448da7d734117e568912869f5cca71ec10da8a91f0ff435694117231cbf4ccc5e6069c6533150454863c9fe6606d4c9fe4e87cc59615b192a4b927e1ce36698b49194c521a997c484beb957a660e17ccb286832bc2e4d634d9621287d0d069f10750cf349cfe5791b45afd8347))
(k 7 10 0xbf32cc10f3236cb5ca6c1273f90363ab463ae5364fd1b24e8188b26e366392746cc7a3aa57e41cc11a64ddac41da62331b4dd1d5e991968aa0e4dc2e5973117329608f34550703fb2cd35683fb2d72c14091b182d313330499ae4fe4545497331638c169b2e8e41c1f4f62fcc7548639ed72f303db1c7f5cb2c5798e2630f2667f2628ab1d96455a6ad1061a6815684ccfecb5cb066a9f))))
(br 138
(k 7 9 0x12b256b3c4c89b1c488a5849523ed333716e6985f8731950737518abcac508a1abc4cbf2124269afb55b042ad424d8692a499a853e157585564b58f4726e63add32cb1a65189f19651a64133a9cc547199b81755227eb72d3474ccc44c68e264b227ead9ac6556146811ae204659f53e27eab56cd49fade5307)
(br 148
(br 96
(k 7 12 0xbf34c2b4d6418f32357ea30d63cd7e50d062b432afc28c89a7d5a6b40819d073cd425f0f327d1a489ac8310220cbaad9aaac20441cd441a6434a85561df0f2b5464ec1a4ca2873349d735915a50cd443c2a66b98ccd2756a053ecb13e2f8d66b879aaca35f88d264469326b35d06b7)
(k 7 11 0xab17e51906b718e2ac54902995f8ad2656ef3146558a35b828d5b4b1599b8d75bc0c5196f330a3a5c3e4a58c27e133315b272830f658a910f65ab4998ab2667ebf13213f55a44818839fa64beb779cc456a420a320e872157879aac20ec6a39f8ad27cab1221750679afcaf2de57a7eb7999330af4197256cfda707))
(br 168
(br 96
(k 6 11 0x197271e627d061954627d9737079afc46932cb24a18c691768650d334fe0e7da0e422fd1314679c7cb09e6fb11fa991f4fb2e4eab2868f841a7cf2142f320d32f1)
(br 131
(k 5 8 0x1a54a548af4c8296b2690e2a915e9955c843c85fbcc69ab42fde62bcd356cb532f1)
(br 82
(k 6 11 0x10915e5f8bf5588199d8e9921a40d0963a86ad226212ab1330d5f84fa8cd38f9aeb710d5f8d3113558e686adc78a1abf1de4c626c74c8c74355218ebf3bc98c4e12f3)
(k 7 12 0x17e579569917e5685d1022ea6556f30815591a4cd32cb1522ad22226ad0bf9fbcc83266cb4cadc6582fd46bd2aca97995a28ca95b83badccb35c5b93655933659a6ad0ee4d8bf31ebef34c8832b428d7e5b909558b71064daad522fc55936a94cbce7e6d0812ad5a08156c264a136bd2fca97984fccd96494f31a6cb4c85bc0c2bdf64d9965faac4dece3cc99989f6c71de26626f1a68b70ef90bce7e7b))))
(br 48
(br 132
(k 7 10 0x156b732c2f498aade66595a2356e6d0bf7989f5b8779ae9f5684ce9a9f659ec27d6e1a69f568b708ecdd317da26c724abf79a9432d422268fa62f12e44195b375186599469a0477a264c596f1196b94f8a120c409942053ead21e4193e56c9556c1)
(k 7 11 0x4098e9f102608ad10649d3365b06b2ab0835ba0e2acc779841aad8211b2765aa42dda60f685518cb4d849d02c14fae45298e558419def31570726296b2d521227b1565193f075cc8483996285822b420d3ec13c834e0eab1a660a8c9b0af839829f5cbc42e60e19cd36589f32cc72e56e2b439ade0719))
(br 38
(br 178
(br 76
(k 7 11 0x1e68fc9d565cb0423ec1a08c10a33ceb30796bc45592b3ed1f23eb9608b92acaccfc35cafacac74783c84a18569729b172a32a6afb58f1304c7060ccd9651ae451abc43d96838659e65f304baabac860a8c51936af31c43e868390732cba4ac79de472ab28628cd383ae68e256d34cd2743d0320e41cfd6f31)
(k 6 9 0x31d3e205573118227d6e19683ab4c120e609755759051a057a509830914627d9614355a44779ae65a7d82096aad22f14860eb9))
(k 7 13 0x27c78a1eab2dc2f53650899ae53e43d2d34d32cb0795697a2f443cbeab2dd32f31e22de12034e3e6397f2d788c790a6489a630979a942b5462ad421aeb920c2bde25c84868ea0bcd564721e79906cb4c85188332e4f37102ab14626693d053165ae53ec1132264306b24caac4f857d65474cae64213321041d1c51bccad4ccb5e307))
(k 7 12 0xad83cb42456e1522fcb74cbce7e1e7373c46b922b960d044ad7225677bce7e49446ae58227e57aac34d3251ae60f210c12b5560c179aac9ba2665add5224f371969b95951cf3a9aac1de0693c3492996242ab2dde6c7122878ab0eeb779879a0e5f25a69b2d5af14c83e8aa991568d2457331046bcd56235463cd3709)))))))))))
(br 88
(br 138
(br 101
(br 86
(k 7 11 0x1ff0f1564f84faad36d331c24cca7f92b55895b0c96c4e1e24c96ca484a5a49aae6626489a7d8e11f4d926ab1564f926ff699fc44d333e8613a91947e36186a9c9c38b4dfe0fe47cc7532321456e77ccc4d4a52d81f4a2b79b8e31363a2c4387f20c84a1cd218eef1171f10efb3888324c3bd8e8b1f6873689a9df293e47789f5593563c24faa3)
(br 135
(k 6 10 0x559f5320aba4a649b2568f389e44cd2b44ce32d13527c95a6c264fab7949fe26a88a6c93a65561619acacef47d8c4a4444faab4d9613fd1214922331559f4399567fd5532d3)
(br 79
(k 6 8 0x44c88957331fe8b2264993345c6c889614455644d1f7f87d47e36d313223c51e3e65448a92ac77a3d113ea8c1fd42528ca3a8a49278fa274d264fac7)
(br 149
(k 6 9 0x8f11eef222466a6a2893779fc559214451923288ac28b47c9c8f9275551f1b0539264f979de09ea7126678f849ca41b4932663eab3fb4c43873478994590619d26c7)
(k 7 11 0x2a69b23c4651e73226999fcc718e998c738a2c5551f1f4fe4483fc7cef4d916d3063a3e3612d22cff3346c98b4e0e7788b137999fc459dea32363bd4623cef99b1df6126528b734e0f3302de9b33848c714a8f3fd16fb0939c632978717fc6eaa83)))))
(br 86
(br 105
(k 6 11 0x116ff2ae3e292ab4a6571121244c24e566b96e521de89a2dfe0da38cad1f12f131264bb5c49a9d572f07f55889a9e3fce2ab4b8238e22faacff4a5170712e23e6b9e45b23e6ba8d3f1b)
(k 7 11 0x43d1b18e26c9891e8b5bc0c23c7f2369711e8d9417fa2d6e23c88a36972228da2d8efb03bd16c78993731df68da8c213357d92925226e9f1397827e273513f99c660e2224da7e36ab10e21d8e18eef4587f2229b1feef0f23fcc70f28f45adeca116ef0fe6388f47cef26ec745cac5198efb0b746494bbd163bd47072385bb1c7793594a32a30b7838a347956129779b5fe226b725eef63a2e9ec3))
(br 91
(br 125
(k 6 10 0x13727695c0d1326c4b8fec307f9ba3626489a674f63903116578ff3746cc79584266e28c9963d342bd131baaa0c4d81b66eaf49946d7)
(br 105
(k 6 8 0x7d27e37130d622caac6d0687c1c8793e7fa371f14e24c9f264fa41c4ca228329e5212e499ac27cfa8329e372b11b51841c6d3e4ad26d7)
(k 7 11 0x41d1f1022329f41912d710f8f846d32a6a7d0f3e91b6b92943c3ed342bcfa27e3f1b4dc4c44cef418ef4789b20e628784985a95c88a1e734d9f4499369da3e5611e88a36464fa9b09b9b91195a4daf032768d8ef44e1e31c32c7c53899419135523c4d87519c834c9f656c3)))
(br 131
(k 7 12 0x548aaaa51938a0c27e766b88cb5e3635df6a30e2948ff5487128e323fc970a9466668f1069915e6ba8df6464a92326b9c47fa6626ab0a911e45bbe5623ca93be1ec311246d4e22c6b1027f8d68dd552b256d74b92b2564b5ae975595b46d0f1568db5d462567346c45906ff2560ee7d87aad32d3)
(br 136
(k 6 10 0x9f35e361af4929c3894e9969c7c5596d49d861567d6981e4a515e6394aa9b6c0c9aa4ec347cac152a341823d52836395f15f6d1499a88354a3e562362133781a6c84a8daefb)
(k 7 12 0x459571343c9da26d71a6137131fed3226aba3863957318783ea4e56991334f98626d2713654ca4514b54d95349958a4cac8335df68c8fb1f28ccac5ab5ce23ec44cb1a27498fa7c27c4dcdd55848448fa630ae31a3e9b0898fb4e921f49f8cb5d46143133ec419f46987fbed075529249cac698d37fa7d331b))))))
(br 153
(br 121
(br 91
(k 7 12 0x444a49971f0b628df62627ca127f6589f47c93a04164751854a7ca3d1737121958778ff217db1c498933c89f24ce64fd091de8fa4d2e1acfb5182fcad1f69ae487a6e959217792183ca43e63e959f71b)
(br 105
(k 6 9 0xb92ac25cbe3f8a54448132d3f2b09f65a36126771265f0be9755824cbe975cc7c1ac8b32e2225d025c838a051155c1c485265144295b29408a325d72ef)
(br 101
(k 6 10 0x54a7c449f252a3c730e627d02294ef0a99894b2747a2c43d1a54840a2c93779f249c9088b84bbc1cd1ea952b1c04b98a24f9478a8c1d5628696cc4f914398c25024a4849b4f94995f2566d41e227f)
(k 7 11 0x1fc839f68fcb441e4a8111b7da3e930ee47a1e0ee71398b91c52e0ee47d8cff430fe41888cfd1f3b92e29eb6c460ea91061fc932f92b1731f3ed2e7cc9c418ee2f8832868f4b897106a98389b9cd1b2a293a860ea34a2dde8f52b0c939168d91b479312a5279591b48423d53117d87dcc5250a335c3c52c85dec7))))
(br 86
(br 101
(k 6 10 0xab31e127f0d355c3c4a4969271f43cfe24da65f1464583fa648b69c1c6391b458713bd464b48fa27093fbe41029f09b99612875185ba05162128722d8ea5)
(br 105
(k 6 10 0x8dd251953c4729e2fcc45594645c1c45a944a43886b428f2b93feca0d6b93fc8f8be7faae9e9716e05f89aad1b4b8ff46d4a9f)
(k 7 11 0x25645adc3f91b3fcef4b8ff458974991146c88a368363bec27e267d9dea30a8a867f53c1fe8611e333f369430fe934d5f228c7f838791094f9fca79c52eab16e28cc718e8b77820c5f3f96f3141c5bbe6ca2ac8f16c5b91ec714aa324e7796e8ba78c714a7f212a323e3e5de83a2c8ec3)))
(br 135
(br 101
(k 7 10 0x494b7172558ab51cb79285593ed31566d88cc48892b27d6e0e74b9a9de132ab69c1c0965b4f8a19a64b096a310225a7d0a26a8f12b47a9c96a6aa33887330d32f911b23cb6524a49474531c7794995a3ce2a5)
(br 85
(k 6 9 0x4bc69c6c3b8a74ba627cd0c3e4ee0b31112e6b8fa8c263434b9437ca3c9a935519114c828cc257cd4f90a7a7a931138871265a707)
(k 7 11 0x3bc97a0e31d2992c4c898f98f92906357d260f1b14e445253585bc1e764a4a18a547c444194e3e51e1f27135adc2a6523bea707958970428e32b50ce6a720c4adf22de0ea1a3e36c314e20e8da9c9f42883c44ff4c82d9dc8d8b995a0c539326b5b8b74453b23e83c6d46d3)))
(br 79
(k 7 12 0x544af22c4a4c792a230915e3195220e6b5bc6c2054646c2a60eff4caac53a863fd320f955c4cef518ff5b83ec4d1f8db4c464a92dd8e205a61522b66577a8c4d4b75c9027f34d1b44885534d31a71b7c877a8c7f83888a041a51e408a9212ef32a8c40b4c8c96e54b1d4acb)
(br 149
(br 101
(k 5 7 0x46d16116a563c7c232a53e6368f0c749d1669bbc29a889663e12cc324dde7f)
(br 91
(k 6 9 0x4fcaf14e779fe3e51e8b26e8d9fe498ef53cff1f2af2368941bec29c8f259163584788f4b92c6b11e8b2c857c6d06c32360fea724c41a5d72d3)
(k 7 10 0x8315eab116578ff4bb0c7ca4288b4c4b8c334d4e30c81abcd318669c1c34d5f1b41a1429da625c5f41d5620eab7f853b4c539fec30971fe227faacb246c4b8c331cbf113fd06991115781fd192a6228308388b1df625cf913557c1d5614b1141c529f244c6d868f)))
(br 65
(k 7 10 0x4ec4449badd17030b7409fe9db4c89a0eab0be3987ccdd131a634d470757c6c8391b638b922688b1d1b5bbec2f88b31d1e41cfe77b2c3fe4a5b8479fe55a2e0e41da624c69a941cd1669c1d96213192862be5e0a584b2cb7a68b716eff0e2af83c85f617cff1191cdf28f0611a6a38387f94a3e512717dabe3755)
(k 5 8 0x2dc4dd6efb2364c8485fe9983aac236992de267784b8774caac7fa2c3fe426b83b4c45a36cb)))))))
(br 143
(br 105
(br 131
(k 6 10 0x16335c6588155bcc1fe632b0972adae17cbda22ab2c6cb7984c899559fc8b0d75ca5c3aa9e57210a795853cad9629e6728c712229955c3c1e485538c30eed75192b2b4b0b5d2e28a90a5dff1b)
(br 75
(br 144
(k 6 11 0x2368935cb72363594e4f8ef29e561acab46dae99112224be0932263655a1b7f3891b929de2243b8d7430e23ba4d72f3)
(k 7 11 0xff1e6ab1267f86b5b8ad27ca1b5e222e5e7450ad52cd6205361dd56a312b5b894a143593650d567f5683890aad13655b5d461ac77525251493f97ca49c5e72d16e2ac9f568b91ae56ca456aad470908a554e227c3b35c0b942ab41d9af79ad914afa2254a32399c44fd368a0933bbcc86912d714d3ba7d471b))
(br 82
(k 6 8 0x90a1ecb1962b44dc3e9213ead32e12811e654a330d09f65bfc429122254e146894f8658ce51a253627d271b)
(br 68
(k 7 10 0x879aea310fad89f45890a7d0f35e7643c5cc8656b707f49d219588149d094853e56c51ae61ecb24224c6bad50f13e16daea3ad92b1469f05b51b5e9b1b11b5189f0e2a34085ca6226ccbb1c851b4992d43d1b0fe6bc856ef3)
(k 7 12 0x27c4993ead12195adc1fd5a49d2195a1ecb0814d887a053e2e526f30799ce8a49c539464dc3e5228c93a1ead1213fb2c8789390bcd5628650d5699286ad24a43cd788a8ca1a1a94adc4586b51926222499c4814348890249ca53612748622499dc5f0a924cee7155bcc538775187717c569bd361dcad49c6e7e6d)))))
(br 141
(br 81
(k 7 13 0x5147c945282a4cb6b75f089a269284a0e7ca7f4313fa094e30cd41dc8f528f9089aa4ee9755835cfc3bd6d6ef30a28a7a8c6429ea2f986845c1c544e24dbe596ad132266323e48926b07318771f4895496e9f14d52622234814b9495450916e9ad349aa9a5b4491911349528b952418cb75cd160ed7)
(br 99
(k 4 5 0x44c89aac44df2cb14a4fa4c23df2c3)
(br 97
(k 5 7 0x10706f56b2c369e6730a979a5c232a7398a74b8b779c8429c529f28f398a72868f26d2f0f)
(k 7 14 0x5150f89a6c56a4c2d49b3392e24c9b29497a2bcc224a5338714bb5c22299398ad4990f04997d1eb57c88b11a3fd327383853a64712b44c95a4d8e2548b62646b9c486ab4db451073887fc64a924d434cc84446862b66b0f092a04754790938ad52eab15a4f8ad27e2649827cace615a95a6c529f28f27c549127ca4cce2129dbe5130ab7c9ce1ecb))))
(br 135
(k 7 11 0x12f4356aac2965a848a9c264aa314a5156e2ae4a27e529fca1a5ca19ce220a2a9ce72b14339aae0ec30969acefad95b4d89b6187107736947485412c7114b9f3431f32755bcc4d5f227c6731c584c64d5f27f8985589ad0df27f61840a7c295115053e6720e102ef989314b5f27f7992b18e57d3595d8c53a4b1316ef312d7cd0ce6485314a5350a53e686674b4a1c2546cb)
(br 147
(k 7 11 0x56892a5a849adaea322251888a1a9aa5cf956aac51bec1c56e2945b91e8b10e2dd1647b1c22d4a424daa356b0c1b65627c22e42586632b44895a2c4255aa352b2c5191628c408f92951e8b3f83ed466511651a3d861029b136a36b8a514b4511e4ac40d4e627f65865a64485328b116518e21276992894a4cb499ca932e626d13222353898b53884099c90cfc795ca5c49be556f3)
(k 6 11 0xd7186970b7618a50974db5c3593626d46253493bd16b701dd52a3368a1952499c4b94baade73f024d4acb95b1c61a7e2ac52b2c618a565ab492b5d461969f1f6618a365ab58f09)))))
(br 163
(br 101
(br 135
(br 105
(k 6 8 0xa52524eddef925255a360d72989c1c5c9562ac9bb393e4a44dae5de2ac3fd9c9f3bec6132ab0a344ae64331)
(k 7 13 0x494548efa4a943cd133f89aaaca73992d4d4ef51c1c9a889c6c4d4fa83a1b639484dbcc27deb4396be41dc779bd4626c8f2ace6226b94a4fe1366389b77bcc319562ae2626cab79d8cce44c89877bcd133398e3ccb4d0c863991426cb398e77a3de6f5099899133384f98c83638e7633c8a308f63bcc86d0e5b31))
(k 7 12 0x2570703be62d3959fe34e0f210b9908949727f11633973210ee2ad0d0eec73f8c7779b4898f33baa6959de1f441aa52d639132522658ef34597e621ff2110d88aa47fa426388f519a71952c9c0b594a926734ca3ad820ce290a22a9152226a930ab7492a2a28936388f10a9f5193b58e4319528ff1fe338a951a7e0e126899a65191363cbc2567319d6a6387151a3c6989344d8e464d351a7df31b))
(br 105
(br 131
(k 6 9 0x8b15e6baad2b494948712629955c3c1fc9729c4cabe5614e733fd160faa311a4b9c4579aea79557fa655721146559133fcaf418595391313244abc4852e55bfcd60714852eff12e1ad3244abdaf1b)
(br 119
(k 4 6 0x12f3fcb928c52ab4067a59ae4e2e536f3)
(br 137
(k 6 10 0xd64dca451936b92ac0e699296225688b5bc0c4b9365184fab55612f11494ad94c2498a5e92c3c18c714494a16a44abc225ae9fa690f09b28cfaaf0b20b528c974d3ea7df31b)
(k 7 9 0x2b51b21e2bc9f8dc944c55a8787327cadc9636a71118193b40c2152e52c6e324bc90bfc1cc3b9069f4b94b1b92b5c0e6b70db118186d13e9b15ea725e25c89578634fb5e361fc46d122bc8da4ad729cda9912946d06538975cade432b))))
(br 121
(br 99
(k 6 8 0x8b20c2dcbe46c8dd7c45c9d1f2b098d46128787f29e771ac3e97e4f1313f8da5a4c64efb1f23ed464ad263e50948516ef)
(k 7 11 0x11b47a5c23d2993852c850d819fc44c90cecfba893f425034d88f8d88dc244dcc5132364c572fb9384dc843ed270977a8c22e4e40ca7c9ca1c3c49df66bcfcda838a1c844d9531b12d49439cc6870f2261c56b274baac09b22e7f2b90889ca451ae44ad2545a3e4e1cc4dc34224a547cac5288998bbe0617cd708b25d6a8f8d88da0c1de26839de6b22614f338f28925e8277a6e1eb7))
(br 129
(br 91
(k 7 11 0x31c27ed78d8837da8c3e4890fe1b55ed7958d77da4c263134ad064c54e7791b7d8b5479111c453c861a8b21e43ce65a8af43c2b8de3190d33cbc9f95f1b26e8dd351210f39ced4a2567315f3728688ca435d5f1b21e2233157c34da9b)
(k 7 11 0x86a6cc72ac2334d528c77c84188349abd0a4342429b57a2463be5331b1265389b29cd74c847a2c6ba4c9b52c444353621a7f14e1fdf73f558ab63ab455839be4a52250d8d857cc4a588a1e4c4a53e55a4244667e52c44525195295e9fc6daea3))
(br 125
(k 6 10 0x14663c644b94663c44435560daab31d5a2b4559724b61ad751851ae4418833f94645c3441946c75bc9c6b95639835d3256aacb73684db5cb75a8ad15b3b8c62250747a7ed7518a313f86a0d8f1b)
(br 137
(k 7 10 0x6babc224f9408831dd8e8b17286886adca357a6c3f95e2f8a30f2ad4baac494d61e492abd3649456cc50755c3c4dd295b84fa5d564bcad0655c956262831ad8f4d252528af27e63110d738a9b2551c24978b54f8778784cbe55e434ad2322d6a3075583e61a6f26b0f1ae20df218e0eaf0a941889154b73586b2dc636ba7d471b)
(k 7 10 0x4b5ae24e5616a8f27d4da1a5c9a9458c9522be870711956c8489f8cd34f9a184da9451441d44e24d8af23c9f8cbe66e4648cd344fd6c1f6333f6b8a2c3c35a7cab0d650ce25b9632dc9f8cabc1ad5e18d3e4a4468e34947b5e0ea3)))))))
(br 131
(k 7 11 0x44d63156d727ef30d32dde62bc5bb4e572112d9d93b798a32dc5bcad860ad89cd5562269dcb45496f6365889aaca2a9ecb1322dd522a54f2b69c3c618a331952515432bd3f698d3408cb12ec314e3793ea30d72f4a7519a6611466988553abe6a2a454b2c4ad1a54b0c569aed37f890b4c5454536a4223e1ec321e12c7d1ad3e27d3f6ba8d6f1b)
(br 124
(br 91
(k 6 8 0x699872b0ad8495728b2f87c4c6b94395c0c9388b4262644c0ca6ba5a7eef87bcc4f9e614542b2e321e6879aca589f2668a7d15f4fd0e261841ac8f29d0a4cd16571b)
(k 7 12 0x81cbc87b2c8989927cad8cc6c44c6b9ded346d461dea30feab1469b146d379828da70f658879e6a334ccb4289b0f344daea31133faac43cfecb56a041fe0640e5e6586b9df09213137994313e56c644fc4c2bd368c9a72b8da4c0ab9fe570f6584fc6456c4c30cae3735))
(br 75
(k 7 12 0x222444b787cac569fe95b4c569ae156569af11938d72b61249456d063595b4dade1f130a7958d328dae27c84c944fbd4544592845b9ad3e2de1f1308f54cac2b5456991122692a0546d7adc6c4292b3bc87d6c7fc7834e56d7256ef4992b44c27e272743c49daf3f88890cac1ae1f1313f87bbd6ef3)
(br 68
(k 7 12 0x44c2dde644d97271ae7989db5d2b5bc0c4ed461a6b1ced2b5b84dadde616c3fd8cb4952d32970965c3c619a65186bb4d0321e50cd390cad6e4acd78d8959ae932764da361163f9272195adde73f2261a6f3848cb9385bbce0629cb71a64952b3d4ce458699ae9f23cb7571e66bad444d3e6ba8e3619634d2551a04ff1e646d466984dc4d2bb1ade1f5b)
(br 152
(k 7 12 0xa58ad1def336c4c1464cb5c4fab4cb8984fa7f112dc52e7e9332de7271460aba1cfc20d133f94e49cbd5a08335cfe77a4de63cc57a7f2b256d7888ef146538a341cec8b26c97a7f2b5bc0c56932929e64ae2207769a6444eb69da8c9b5b8c334c44cce849a6cb1de69bccbf0f)
(k 7 10 0x10f0b787cac95a1ed304994e991064d94eb79592b50c9594eab2a30d5684d926ad222a3126b76bc0c4865626ca36bc6c558d7519360d351b5c69a6e2231cd31a69b3bc265a695b5d263bc4dd0c519364ad26d74356ef3))))))))))
(br 138
(br 73
(br 141
(br 140
(br 86
(k 6 11 0xd330ca70fb5b88b619a647d464acfb5794e470915b88b24586699335786f47caf29c8f51974699469f0ce4bd1f4b838ccd1647cff36946cb)
(k 7 12 0x294a12645558214ec11f68fb2d521f6731368f8decb08f2fcaf4d9458fcad3275054b1d320ab2bdf647aaa751758225c50b1d968314a508549d5829f0ab5f955638b191358ce2bf5184d9f493c7c5fa3e7da8d6e0baa10defb0a338ac71f07129cea20ca72ed558291))
(br 125
(k 7 10 0x4d596b517e2b55e710ad2655e9b0ad65856a8d862b55ea913254848afcaf7c95584adc2fc4cabd36256c326695abd52731220717cab54606595f7956d055115a186579d4de84d555224454a12449d56ec1)
(br 143
(k 6 8 0x1490da639615256a526567516a5496e4cd829f0a3146b7a48a8d8d277ca4469865de55212e992267faa4f94254ead)
(k 7 11 0x535352a4938b5305a624eb5245455553607152d145b99634d2747ad6c2f908f29d6e23caf29c5b97e579cd3627ca2abc8f69d246985b9a6756096d4c8aa91ea92dc3591ed38e8b715e526be9b4d6c729182568af38856abd361129f3fd6e2dc5ba7c3aa64174a35ba447ca1226cb794ab4fa3046095b350c74f97e9b19619c912e98232d5a4faa54313))))
(br 101
(br 149
(k 6 10 0xa90fa8fadca796e8ca6a4463e23c734a5df331528c91e5587f23d83271618f9de4bc1fceb1f55a520eab547b4c4654a509324b552c7)
(k 7 13 0xa4c749f2b414a1cd525a9d483137a6a7c1fe1294ab447612c7779412ab093e493ac660a229f2b63f3307f998ab938a8a64a96385198f518e854b1d3e47ca12533329a38a5c1fcfa1b47f329fe8b1423e8e2a356c4c938c199933418ef0ff5496f4b1df3326e305325493784c9e3a13349cfeab3fd5afb))
(br 96
(k 7 10 0x12256c7c156a70fe51847ab6675b8fb4c4a5330d7a6cde330311e15a53c7c56a3da61528ccdca5ca56181cac2a4b72aed78189135cad296731ae35d5a81518a12672f1435728c8c8fead55c4c7c8ad2fc23cfeaf1617c8a69fe12ab1226b89bbe55aa3938479472715a2acea37d5e321d4832b45690711548af2acff132548ff449d56efb)
(br 136
(k 6 10 0xd72b5a71f15a5b9522bd6d0795a932b70af31e621215798f6d47aa6064a48f9ae670d794adc97abe8fa4e8f69cac5f9035b8992a454ade560815bc242bd1e4ddfea9568ad2ddaefb)
(br 151
(k 7 10 0x47c5b91e2658f2b23e156992b477a3d2995b4c2dcad4d8c723cef15634d1ea71120d5320ce57a6cd33bd5b2995c0c1fc8b5f88b558ab4ac1f6569b578ab22d1d4ad8e264819fe22c9b94a24d75b8f91432905fb1d1655a445f95e55b5d4616e26d5e7d284d71fe559aea7045adcaf3e9426bca55b13)
(k 7 11 0x12256c7c10953d2e3ed30e64798e14453a65a72b232464d79b82fec24d98e7d152449f21cc894ca3cd795c0c122652b63e2b445bfc51aac4cb1c4f922733e8ab245af1307caad22424f9568af3fd32fb))))))
(br 83
(br 105
(br 85
(k 6 10 0x8f3c88f23294a22591e4ea23cd2ad08b23cad849f221c8f388870d78c9f288a5a8f2c88fa0e96a3cd2a5088a5c79478cb41ca523eb723e98c44fe99)
(k 7 12 0x14b4ed2b41d4ac132c22d52b720e65a569920e2d8c1449072631112b41d12b75486f2dd1120e734cca44c84fa9439a65064ac9593f1f0b528d6ed744c6c4495a2675346d3221e752d43a8c334ab4a59968da761bd47a98a5d4d1f88a646185b22ccb46c8fa363ba9a76a5b781c51243cd2a515a999684ae52b706a1bea688a65528f))
(br 129
(k 7 10 0x2a49b2ad2b11eef15214a54a3cad15a48946998cc6c4ad86534a9d5c910ad244dea38c9293fddec1153111de22e5622445a4448912652227312244532ab98861d6c61bbd2b47838a2c3e516a5136792444aed246d3651a25aeb7)
(br 97
(k 7 10 0x47c9aa7f070a38ec4c305222dcef8e8ab23c3bd1eaf28d5b33094cecb71299daa60e779352dcff2ae270f16e2a62232cc14446598288cccfe26ac1153114b852a64ad0e6c14448f57cac56837aa426ca948c7c48c66aa0a94b9352a4b739d14445526d0b739a46571b)
(k 7 12 0xbf25647d6e11648932bf8cccc95848932bf8c9375311947d3247d6ea307347e3628e878e69911d43cd74488d9752221e734cadd461c4992b446c4b8ff3343e6a122bf8cb041e51648932b755c4c95826656738d8ab2564b86314a0ca5b4fd4d171b089609299689954c3e2643cad12b47d13559fc2fc4592ec15292b27d321fd5b192224448f4faa41fc734c8258ea734489f2b516b79993546487a6546cb))))
(br 63
(br 101
(br 76
(k 7 14 0xa923c20d5ac715a959415261eab0609cd462527d1d55249d0f2a67da4e699d5562ac55b4d5a26ca31467323cc704346666638a9519214ae4e4ada6ab2ed1c2b626304e608b56c4d8e6f13147c43cc798cac56bed524ae4e156ad69c4443ce64ad861cc15696ab898419868f25a73086ab9985592b39c7c94957136981f53f1363adc31d062b6a60b1c8507277d88b43e262ac27e96b725e2a73b8fab5a6ff)
(br 86
(k 6 9 0x1feb728c9b0b27c86554888aacff3ca7c4d441a849755869c4447e22ab31cff4f9a46184ae1e8faad3631c1da2641d1f69aad2e21c444b799cdc34e22ab26622d0989b1c89bfd3e75)
(k 7 11 0x1074faf44b9461a70f1a72b12b698d34d9e556b515142484b05561df4924f6123237a6a7fb057aa121e4790625687ccca326cba4447344c89a6cea1f68308b3accd135b83fcba3ac741ccaba698288cac60c3d8644489adc89bfcab26689b1d3ea9)))
(br 125
(br 96
(k 6 11 0x5d45932af0832b4d752a8c2262623d0620546b70e62b5fe28c34ab4a547b0c2a51999a4e2653f2ae88aa441c9920e7e99c647cc9cb230ca30b7999473744e3e106a9cc5615545085d56d3612ab)
(k 7 11 0x17445a12a51164195691186418a31c51320cba990f95694a55946b50a52666e106a5265fe890b75a909528ab11ec316d4b54d4d66f095682ccac732dd322dc98adb2b16e61ab499a6e95a0d531117e464a90e699578485497f96f26aff41ccca35b93f27ea315554a3216e912b63e2d438aa49120cad9a9192cccd5707))
(br 105
(br 131
(k 6 9 0x4497aa315b52d2b47ab44788f8c9533fd12a51465e95a23c0baad35d2c478e72b57889d6d4b2532b5ba64878ff56a969584cc3cad15b4b15a2d4af47cae9221cffad88b26626ab)
(k 7 11 0x2ac4ad1ea5232ad0d78988f958792945591ead2244ed2b38a26998fadcad855a6440ab536156265194a55a9b0992dcfa8f95851a0c2b5022b5569b89860a94b508f61ab5df2f0a5d241749f5696a2b49f4cd6e3e2a6ad0ab5691f4915b291364183e8e74947a665711))
(br 97
(k 7 13 0x11f11e8fcac8fc4c3bd522951287895a256e15ec725689aac9b9de9592b44d1f5592b63a94b7226ff4c877a56471fe3bd1347d2b6391f4ad135592b3bd37479755b2f0ab1568f2b44c922569122251f5b8f88308b8f95b47ab5de20c52a3e562b47fa2626c115b568a910fb688393a665711)
(br 129
(k 6 9 0xab0a556a6c2fc63a6cab4c8a8aad47130995fbbc9b88b2247d898c79592b478a36badc0a9b6aac31cbf4c96d55a6e5711)
(k 7 10 0x20532af052ded32c721e4195a1ac7d20ea6ced3e1df1d5f8c1295ae2fc7720d1f2526b0e67d112d75ba8c4ad7e638834d5465689b28d6a1f51f2d4358912b63f4d5b909146ab91c244ca2feae730813fc83aba7d822a5512628caa259149b3942526961f4b3aa7294c4a187cd60eab))))))
(br 101
(k 7 10 0x1473fc51afc518879bcff54b0c8788b25e4e0db1b43d3643dde2c29b5aaf49993346d522a535518ef236d35e86992954d1c47cd469bfd829f11e4d8b543d5243ce6266c3458bf27c4fc6c7d8b577a3d4623c7f91eb569a94256c344e4e3ed131326d226b58d87fc4c25ca9266527fd8e1e27c731524b9332946e6620c4cc3c9f23694cada6b7)
(br 91
(br 141
(k 7 10 0x2d4914ac2d4913083ed9c48c7e269b0918392952656292918fb0c4f8838389f8fa566bb4c84a82a492b4de062671d244d7899361b44ba458626a52666ff266af41bec56d3e2b69f35897d6dae0d66bd260e35c4d6b6244d7a4afdf63e54927ca4b5e3ea3)
(br 125
(k 5 8 0xaf40c4193629b0329b33458b510733578c123e7799547371134589120e66ff)
(k 7 12 0xfa8fd8c715353714b56e6256d2f306f20f660d6d3b6b9331f51f35e6ea32265865620d2b1529135e6e3bcd717e4187b6bcdd4614789ca495aaa19e8e1f48f35e9b374dc0c9b91d43c831ae66047d6d1635ccd0f8f8555068b2535b26f3b839373fe2624287a64a4a4299cdc549825a5332995b0c3fe3e35c1f4d7a6bfe262d50f4a65628f294cc6bd2c94cae0ed3)))
(br 96
(k 6 8 0x1f6af1de21eef579351f6ff17552c311f3a889c6d3ed31a66191b30cba1a677d1d3213e6ba067dbbc4fb4d02a3)
(k 7 9 0xbf08fa2dfec30a3c4d36af1a62fc5793b1ed7ea58993723d86a31f640d3616b2b6984dcdd8614ac32fcaf4c84fabc50afc4fb5c2955e292a55f8a524586fb0d72649f5f9871f51c6c2a55e1deaf26a7d8a98dafd4646d0f28c22d4a4ad5e51bbc948af8d94d7f88da9546a9618bd14ac32965255527ed78d89995abda707)))))))
(br 83
(br 148
(br 141
(br 122
(k 6 9 0x85136992a45088f958f941eaa831365b952398b569a7c47d2623d6a558a35f88f1a651a0e7ca7f1f5ba4422457a65a6d7)
(br 144
(k 6 9 0x16e69d844284b9a6b94cdb46195269b0413297b0861946b707527c934496148b4d831f11f5b95e1cd96234b73fd5620d0f4aca1c7586264488ba612bda707)
(br 45
(k 7 11 0x156b513661b2c4d4ff2c8ff4790f8f8a36ba244f9fe359ae50cd7928b72a4a2b4e562dc21489bcb4e3e04cc7e8b2b35e32c11a6a18d344c89c651f4985d304852b66a4ad6ef90912a461a341bd8657b4eb230cab27c5aa366a2acc37f92b4cd3b122559a651d0d6f07)
(k 7 10 0x8b28c30d1230d962ad6a971064fa1e34dae8f90f152699b41b48569d165610a991326d28e32c11e2184993068a23449a868509b34e8e5ba66262b6322363ef91561525b9b50f6190f23caf698b72648d51861aa4475468d11a4cb4c8b07))))
(br 129
(br 96
(k 7 10 0x2ae865d10a489cc558a12649121656471262b52b61aa435d3243cff61bbc6b8a38de9977a1e43d1e13149cad1397837cec932ae86d30734ed062ab3714395c8424d524ad325b3a8752ac928939593b3fe865b48845a4445a25aeb7)
(br 136
(k 6 9 0x2fca9132116ad54abc57836cae5e4ae1ed30ea569af0916e2646b95a9330c6badcab3686bd0c6bc64f73f)
(k 7 11 0x9b23a6ba1269cc4899aef94fc849a60da9957826e1a932ac7f90e7b9f85bcfdf2ad25650d2b868992ac619a63d8ad4d9bc10caf34d3206d57aa4d356a4c69a6e4acb6b7988b7132568ab22d6f137ccbc7f96e20c69a44d72970f1a6419ae34d5a9327652e5e87845ab4d79bade62146910f636ab4d70f62ae86ff2566bade7f25)))
(br 105
(br 135
(k 6 9 0x264b726c608992448783a26ab0b797cec27f11112b716eabb0444922468c31ccaf4cc1eb20ba5bc1d1154cac4688d22639a660e234997c890add122ac8986f9da6582cb)
(k 7 12 0x264ad0b990b045689916d8230460d0e5a16e124453f0ea286889d6566b82e8ea91266c24bc368eb43aab06431f1825b855d1cb7a18ad16e609eb4735e1215a88a5c2dc996bb065b1318623a992b49fa455651d2d8989109155d1c55ab6662b49916e2a6222a58230caf4cc865707))
(k 7 11 0x4c95a5b8b760cccaf14ba392635d6ea30b73044bab5562b424c8da5b5d470916e2dd3655c3c2971d8986095f072b45b9ff1d998c10feaf1074452e4455e2a5534458321958ef41c609352dc4c839822a4c19a8c15bcec889112dc4c95aaf1de5bb06b20cac154cae1ec3097a585fa5a50d827f25a45adc3a8329fd3f092565693f079991321a9990789cb411e99112c354b061ecb))))
(br 143
(br 105
(br 68
(k 7 11 0xb69127c5a86096b6190cac2d93b65c3c6ba1e41c9dade430d0d74982d9370f35d324ad6eb913232d6e2dc6ba4d82f10b7264c19093b14a174a590d654748829523599582db053e485070c75b28230eb2c1878b7305af1b)
(br 58
(k 7 10 0x1111331b23646e9ab70932ad5a9719628a48c6e320b71b3c45bc853246c88a9b3328e2ac8f8ecbe12a52969582e68af113321c592b4851b4ceee51ca3c850fa78ab4ad1b61c1c2a4b929aa2c441c45b24e8b198d8b916e498b67aa3a99789332674d8488b2128f24c55a369111e8d94345d562574528b1b49a64a912249ae642c1)
(br 168
(k 7 10 0x50ca09ea9dc6c479434b5562d41dce68cb06374714a1e4691569960a7c4ca122949978c745293f2644ca956e132f11331b60b5c478995585b07f22d4aab84899788911e44250aa51224291e499a43ba6636ad)
(br 48
(k 7 10 0x1965ba347895630c49956ad23254ade7e6d10a2e522116ad17234a45560d29161853d56b530d1b0711e2b52627c569ae9342b043c4c132c8f2b54934842c6e323048f43c5ba7c4cd0a27cfe1b47f45ab612a5)
(k 7 11 0x1164988b25cf2ad126236c14fa144590942a942c95a6b835e427f215722427f558ad236d778a643c8b724d722444895a6bbc4569ae48ae5320b72acf2ad083c8572911567888f0fe48add728d1e2908ab18655c1cc111e559e26d488f12e435b05ae2e44b8daf156a647365)))))
(br 141
(br 81
(k 5 10 0x93112b72a218d12c30f94696f4706196e852448d3084da648d2dd130f08f61ab4225322251ad7)
(k 7 12 0xad458c125cf21f25b856ccc938ca2c2dd22733084b8499c44c9f273aaa44d72264bab6a21164b98d131cc244e6bf122304e62d52f431f21cd829f92e933aaac29461224e616a9716a4668b2b3a9334f89316e528a91c5268b569331cc4d5f31387b2c448a90e290a6ea8d0ce6242752428928a909213a87123321489ce56568244e6610992a6422a68252442922f99a9d4399352d85b60a261ec3))
(k 7 11 0x50cc319709060bc6262b596a32573f16e518c1182ab424304ad55c741fd832b618ab3c43fa7c184895554d9b8b778c74559e32b65ccc3056e4d860d0c3fadd560b795c1d1127641d1120f2d306568f0a9839437cc34569822b4a53e5070a5389329704cd94fec1a1aad8623488a1aa90c33f92b39adc44d333c8ab23c78a2583351125292d425f20c33faacf160d0d970f)))
(br 101
(k 7 11 0xd309f9b846b4d5713142398d355c1c6996e2de4a5442249960d0c265564fb4c46a4c2663a22d5a1fd3eb789bc489a324741cd872b4792b116755f9534ec4485b428f2d34fc6c2dcf234cc1444f54789923c61a6a7f2dc47b4c88a62968f94c5a68d5587511a3e51e61186898d8959c48da3430d133523684adde30f)
(br 105
(br 141
(k 6 10 0x13b09320cbac31564988d24449a14d65f2272f04891cea2448d3093552541425130f0655b9430652d9571360a7c11c95a25868f11e0f942cad264c8832248523d4aaf)
(k 7 12 0x41ca790e9d888d4e570f16e2d90f35821d1f074441754f54cd62bc8f41cc69924c12e1eb795ae451c4ca2ead83822d82a50d6b789844c1c4cae44c972ad08ea782dd5d3e09649da512c195bc42b54f08b2ccbc9f898b511e7525698aaa4ad1e911163f91ead838989644c8771ad315ba3491182872123a91141c2950f2530a3e1eab))
(br 97
(br 135
(k 7 10 0x2847796e2ea145ba6483a4a2acba7f84ca8c98a356e2dc7f8c1425574388d94959ea52911425822151b7c9110ab2ea9e2a491294e735838ef0c17895743446626109fadcb4ab42632bb4b06868390952636751131832b213257f9090b65a4f6c17889abe50950454e0e84d263689)
(k 7 10 0x49507232c10891ce0e8cc6c2ae42496120e67508f304e66115e898da0c55a36464ef46c8e213251571911e286a323c6eaaad043a691960a4a3e5258d925a59191425291a051ade37711fe8dd65132584c749b9562bcac952c17f93f1fe464c2c1494478b311819071354b89913247224fec17882f2ff2fcafa328f309cc8c8759a919428a944abe372b))
(br 85
(br 141
(k 6 12 0x992349105f9ff252ab074ad139a87fa26595b8bf2848f27c5f982478ca2cbb9fe23c7fd0d6a971fe122710eac19a89f09160afe322941d572912656e73)
(k 7 11 0x4c9cc9f3fb04389824c95b510b245adc4f88b1fd5b091825b8ad2652d4243b87f4fb06870f084a94ff4441ccf95ca643fab448b068644420c752457e53d1ec18c93124b3721e3045910656c25ff4304c964e6304597fcac319063d8fe43ce698839d0cbf2cc4d6f03))
(k 7 10 0x7b5bc3d370b787ae41327cc7460c3d6ef111a4981760f3baaa3a226934891d25e4ed7f5543d6e0e2ad284892f49957c6c3d83dae4ba8893b1de2e61e7b5b84195a7b15f4b111428ff5b85cafc5bbfd82233254447f88915231b05734357cad2649452ab477b04304ea2b6331126e479137882264b557fadd1703)))))))
(br 143
(br 68
(br 105
(br 91
(k 7 9 0x27cadbcd0f12e49d0f47cac8da5628dae4b296959e6244f33b8711e725479075247125aa6c4dae8b0f149eb61c5492e6562b6a3878b946c1fca3618a3a7d6de60e6712e4a50f3ada968da8dae6b0f10ff2179a1e132b92432946e564854d21f5b1e27f9fd3ecb)
(br 92
(k 6 9 0x1e687aa454a4c972763bc6b799ae13f8dbccd749a8c8790f658cb4991b21ecb5e89599c4087f37c3d32159536eb1b06fadc3ca6a5f211021749937cfde69b)
(k 7 13 0x28c379def31e63f8518ec959e68b47a944b9860eacb4991b4f815e8e9911e3ccd732cae3c4968d27c6b9e6198cb2591b15312ec6cb4fa041aeb627e3665a4d46c112b22c19e4287b2d1e4bccb21e90bcd1b4d88f30445a1af31371b266b18c190b2d3ebd10f3cd4a1d4f34991b32c9fbcc379961bd1e8d1e6868799be36a511e1d59624e8f79a4d3635c8111e35caea524d46b5)))
(br 101
(br 135
(k 6 10 0x11ea525623d4ab50712349727cada6e36bd0bd2652e264899e6bd4d94644c2dbcca34fae47882c6ef79a5eb625a992429f3fadc06546aa52e1de3ce6a5496d3e4d461bbd46c1)
(br 141
(k 6 9 0x282b511e5b927458a92dcc31864996f6349d2e2a4b5136bd294b714d5aa4ccf2b172839829988d2e4c12a5469f)
(br 147
(k 7 13 0x12630ca3319334589330c78ccc61972a377c74084c75fe475734344cfe50e422a4ac90249ae432b045c9834151a669f2f2408b50fe5a89990a3ec20ce935c88b30424d83217f8b92d5e32b17a5a96e242b90815a94c694b890a5d820c150af4b51324593e95adcfef3)
(k 6 9 0x2dcb927c4fc24528ce788f10ff2d424277633290249b053ea31e63045b8812dd3e799fe6e182f3212519093fa7d7228c1fd829f2dde333))))
(br 97
(k 7 11 0xb7077d8d22a312b0b7252ef45bce420d64d9f677bcd473f1461fd4a22e6e22d2b425ff3323a60838cac95a5c7fa4a60a2d6e4948b305631f71d5188b4a4459468f79c9c4592e2945f8c6a31469b146a90e2526c652656b748826d4a5496e8b1525ba5c4b97e4785d294b73ba8de71b152529460e72b1fd6e2dc51a3d820be971468f0a529a6e370f)
(br 81
(k 7 10 0x16d1a49b04294c12e64ef314a6089aa7d731b13e30449a44d7939f64ecf114b3f798aaac654a943b88d2a49e9fbcc1dd4a46b5c1ad1a305529f8dafc78a66244d79394925b41494c18782930fad9ac359826ba2c9f9ae9b798489deb97d83bbcc9f11649cee4fd7c3baa52f0d6244eec124222c9f32949a0b5e36b7)
(k 7 12 0xbd458a524e52636bd4dbcc246363050713644d27245271b7d814a4f89927eb2b199d371b79afc93827c9722eb6918d867878a6a6e8d91b89a2c24284bfd2e4ac56cce4ba4636937d84ccd67da5cb185f4b9831b2b65446106d9fb5e3643ce60b98dd6d2e9b129a4929778389d5e23c666226f10651e4a6295f66089b6bcde4e27cc18da2de6b7)))))
(br 141
(br 96
(k 7 12 0xab32c1dc6b5c996d319611e735ccac09e8d226a9147273b85f5b85c9cd7e49cad84d5c9dda6f30ab5c8710a3294e677232a1a88519dc358eeb9286529111a5b88d0eaa9659091214ce128f69a7c28c973898628c976587f8ba7727c1b4be38b2da6ad)
(br 124
(k 7 10 0xb702353ea35f98ea518e49cb727d46b91964f94d22693d05e616e4dd6419d97630675cc9e56b517226d8e61846a8c5ca64564c2186a3a89c57e0ee2fc643b87331d37510b9b19ea3d627295ba442d4ea2d49719638a8ea22d4c317289adc51b2e52ad)
(k 7 11 0xa35f92917d6e910775485f5b9d426da65f85f5bbccaca52ad1526196e2dd6a27c849221ac5b97e7f295c8751dc5aca55a2d45ca7c7524e49c5a9476394ab4568eb4d65a5c34ca915b0913e56c64c231c518e2214718c932bf232548cb34cd29f17ef32b6a232c31d329b29265b4c31d3665aa45f9c4eaa5)))
(br 105
(br 96
(k 7 11 0x8c9433cc5f4965224b53849ac1e325a58b7146569aeb624b1d0929a686ad04b6525fadbcd56771561d4ad27eb627ca924ead1527195a3c569462b440a8e9645d3f2449f826c84eef30a19dce20ee47ccd02ad0338ff433ccee1e3454cd21479d5560ad4b96e6b0ea56a3e56b90d60cf2b2129f47878a1275232909e32b2562e642f33887f1e26d1025c9e3332a66b24e78a32849c55acb)
(k 7 13 0x12f3cc3fb2d02ad16e65aa4568245574b25239cad6e28a90a6c9496339aade6234812671d3ccad65ae42b56a2934b2cf5b4ad6e65879ad4798771be86ad1ae2b4a92fade7e6d0d72b498bcc244d71aef32b6b61f4651024d558f32b4ef15ad795d9435cca95891484d7295c8a923a3c4b2ccc3ec85e6b924e0d2851d652ad65a5c4795a23c42ab596a5))
(br 147
(br 101
(k 7 10 0x549732b0ada18b92a694ab45cd34ca1729f4745cbcca9a52ada08b50ceb92b4284f25487919d73651d6569710a31c673888b308ad15b413fea222ceaa5286798f3908f323a7995a8b1429f05f3f8e21d6ab53a09fe1845c9341b5561c572ad12e05f5c9d4fe3b0adbcbc656c1)
(k 7 11 0x17eb73047cc74ad04badcad304e277cac2dd3e1f2b7156c1488b7252253437c982ab5685c9826b1828b146ab6bc4c5f895ccd562b546146770f94895a8b1732b5bbec959365c854a525ccc45ca5c4ac9bbecfef9172c15b87f4fc4ad3f4c97c9712954532f927e7cad43f856aaa909de6e89b042c6595820e3652d67e5f4bae556f3))
(br 153
(k 7 9 0x16e609432dd5aab1825c9f31d17e15a975bbec3b97e358b728e3a9595ac3182848a52a4f13a8a907f84ae44b8fec14f884a1c78a5c7c9fc3fb055acb1635b8cb6096325cb1cfd3107f9bb0556305722e4bf0fecb05cb2d2e58df21dcb960adde2f3)
(k 7 10 0x2dca53e42dd21a0922c115a2456efb1f2608545f27f3c55a2e4c14fb2c7d92b6185496ea1cad9635cfb23a2a4cacb84a5c28df62564dadc3065226d5258cd726d32ab0ab35d2eb90715596e2dd16f179cfc0c23aa944bbc596265252c64b9f2b712e7cb2ca3c2626c7))))))
(br 141
(br 124
(k 7 12 0x4516c6597e6996e61885265362645ca155f451355f8b6ade5f6319632d1e18624536995f93e264855785ca7cbf93828d2211d32122993eafc60932428a356b2ec7190b73b9360caa3238730caa35f8b72b45b13226ace56abcd62d4ab2dc28d32bf2bc42a7c84ab4fb1311e23cbf79885204699a53e2125d15e84a15721a6b92ac4da26b72fd222bcb724532f5)
(k 7 11 0x9f16e17d6a4fc4cb18ad1aca18ca4a27deacb0b6618b77f8bf11eb7b18bf92851936bf17e244fa35ade2619651ae4b513eb77aa245f9961225193ebf10a25c732f24558ceacb8c8698ff65a7caf16ebf0e657a3e562acb7142bf27e26c109b4757e2fe322bc4c982bf2beb086991a8326edb219585485f5b8af4dcac79afdeb3f))
(br 129
(br 96
(k 6 8 0x56c942bd5647cdc8e91d156918cafc5186996f25a5b5c17c835b86b5797e2bdaf1308920d6e152b72ad1e08f3cd428d02d9d46d4cadd7e106b711e41aa55f2b)
(br 124
(k 5 7 0x35c35cfe35d1e26d7eb709b5b8af28c95adc5796ead89cbc5c95a34e56f3)
(br 152
(k 7 11 0x7796e6734c56abc28d725696a1373f23cef5b9111226ba8cb73cd7f5b06195e7b9b85cab4b723aaf16e1ed5f374d8af89892abc47a7e57addaf4b1254788323e6e2be26264f35f8ad23c43696b73cc545e65bafc5bc4cbeab147578af3bd6e2e4107435785c97da6ad21a9f912b79785f96eef34c9f9a70d79857d1c34eaf2f4fe232b)
(k 6 11 0x2fc5fbcc92ac69badc15ad32dc92abc4355a79cdd3624b1d3cd7e1e75b778ab15ac30833d9321f43bcdb4316936c355aaf1e6bf041c44fa9bade5628cb92bc1b55ead232244891226d9baddaf3f))))
(br 137
(br 147
(k 7 14 0xd66bd2c7995a6b8992b61aab1e64f90d56b2c4c9465686b5b8b744d6c35d4615645cbd5a5b845c3435c9f2fd1635c9f8495f53889e63cc0b6ac38f5fec67f22cbead097569729f65cc45594627cd75b8ab26c2ac9b3396d84d0d5a13eb70feab79be4578d74dd161aca1558a1a6250a7cf304bcc4a13fab596c1)
(k 7 11 0x2dd462b463add2f5b18e2a677a8cc73388d296b73bd1657cc455833b2cf35a85d214995b95e4ccaf56be47993352e8628d1a4cd4b5bb041fd960fe7ba586ba8c518c77995a97ad89728caf13e579aca107fa5b5d8219660a7c5198ef30a3a1ab4518b7a5b5df2196c72b665d5c544a8a7d973306bd7cfe35cb74f8d757d2e6309))
(k 7 13 0xd31725495a50d2e2133398b2c2b64a2b5de24ac10b9a5b5cef698c165bfc1a6ad778888ef5bcfcc190cac35ea20c755afccb35d1a5493632cbf31dde27e9b24a98a1acb35cef69856b4c34cef26c5b972d79f8d3172d760c86561366b996f513165bbe4ef3)))))))))))
(br 124
(br 98
(br 85
(br 138
(br 86
(br 137
(k 6 8 0x5348791f75ce47f93f1b23e7f91f3fd2e25c9322cbe237350ce814f8204a59c99c35adcff4b16e4bd4a7f84bccc97bae6a7b)
(k 7 11 0x11f4ac8b2570f0c31369318e839b893a3c9f958b531d4918649cdca78fc6c9b9ae14d2f46c53a3c46d4e9307947a36c38fbac8c8a59b87f1268f126a795c0c4e90e3f824e8da7e6749bfc7f38863bfc1b4711a48e7f4189318649c7cff22e10649d5c408d2672389b3d9fe6efb))
(br 91
(k 7 11 0x16a95294264951f6270f23e1269b2fe56236937d92b8189b16b1d11b9a97e1f4794dcac2054a4cce6266714f5791640d0f20699a1e7322c7f1552ab1d32139a9c4c8da4efb0ff2b206bf52a0c99a26d7)
(br 96
(k 6 9 0x4ad0f21e1fd3e4d5065113943e828121e22941b58fb44efa0fe8349941888fb2270f2269f7fa648991f26efb8e81cd7e5907f32a32679588dd15331fd060fe41c4e1ea5)
(br 116
(k 7 11 0x24c34d1b44e57350478d72b499e49d23e28845144834752646c34d3e1268f944cf2b1613cc766a9511d20d2699093339552388e9e44ad54e64f8679ca049ba367d87d9963a22e8f2fc1fec6a299c5a4cf4f17e739587104b95a3e899f6659c895c5c8999e1ea5)
(k 7 11 0x14f4351f07f69cac9cc4c40d2b44cce9308b2c9034ad1333a948ea1eff13713f1f9c838a9440ad6564ad3911f29493958a59c99c3c9262fd4a7fa0c14f1944d1f7fa7d331b23646c419af374cdf61945114eb5958d346c8dc7c3296b2b4792b0698cf2ba69449c91f87d053311)))))
(br 141
(br 143
(k 7 12 0x3cd2b4a44fa6e27d0f53cc45a87113ea744d5546ce426d6a26c7779818e8d23ce4e229c75a1e776084d926670fa9d25c408e28b1394b86717d367956838c3c2d8c6564beb547889ce49f25c4a9cc8993e1c4e70f272eb15ac70a7478ff44d637487d204479e55ab529cd42d52f22653cee72079568e2a79a8b71023ca3c4dd13408f2ad2649d9c6830d)
(br 153
(k 7 11 0xfb57cac8996b0f1f6f325e2cf113ed5e1c49d2361f39113409fe2bf1388a7c7f89f43e622d458d139ca344e51a5ad3622f50e923e8615f6307d47c3c27cb54787353bfe564acad0f629d8256a7c53c3e0e4bc5f15aff0ea4e506af7d84b95f2b43caf9829f13ead15e9595a878ad4f94e27352869b88f3fc2bd0653c46564444fa36260ee20d8eff12a41abdf71d)
(br 173
(br 134
(k 6 12 0x30ceb4bc31c5aa4ceb9c8d324e3a26de6116b59797c3b9070f10649abc4e87b2b5024ca7c2d8d33cceb043408f2b5272799b66e2c4e28f)
(k 7 12 0x11112995d142bd0647c74389e65691e24c8b15e8325656a3eaf35033c1c2648d45afca0abe8a758a0cbd8e504792748d474f587ce43fc818e85b9a88b2bc5794e1ca768a08da2a3a9d8791363a7c538ee29c777f83d8ce8d1e69522c3395a932f88ea543a4f23e8f69b5787984690267899ac45a9d3e1e66994f2b13569c1c88cdd1eb5))
(br 148
(k 7 11 0x8992b10f46c4d6e5704697c835f88116e9a9fe9520e5626a958389f16a63cd4b70f146bfe266b11d3cc835f8bf0e65aa54839588e9cc578beb517f393c6269327e1168d5b85aa5c737f88d15a609d4459a66aa7)
(k 7 12 0x5396b2b09f4aa2653cc4898e253c341ac93898eb388794ad4f1d14e12b53cfce64f8a724cb644c89a4c89a9dd61ac2657e4be269363883a2653cd4ff15a8110223ce93ca4d6a530bf23c83528fb23cbf20d6e29b3110252c34839f62d48d89c7434e0e7dcd4d615b0d11639adc56a0f355392b3cd350732d5f71d0bf4c88f3895b0d49d5c568c18ca722c4a51c44993747ab61a6d)))))
(br 135
(br 143
(k 7 10 0xa79a87760d0c5684e4e2978393547b0ca09394c49cc3498a731dad963060a34409e5d31d4d69213a5b26a8e99c475553b9cd2af326a13e8126a792767219c7f1cd395b87f0ce4ea7de6292236ba9cc75d227d8313)
(br 153
(k 7 12 0x8cb4ca196e0f54d622af304888c12566ad347cac22345699354ac1c47b5c3c9821cd3a15b4313a4acf3076187f0714391a47c443c9833569a9c5691d7487f25c9f608c74f51d5b82555eb70814eab44fb066b13)
(br 173
(k 7 11 0x11d5391f0da1ab4c106716eaf0c14096cd63ad064e4839392fd2cb126cff130fe528a54e63a41c3fc4cb794847a267f08f2661a9c96e7998bcc44dd23a4c14e49ccf65223c7186877132749837d8e860a1c95a3c9ca1a7f529fe49c4c9e731136a0a729ecae22d3)
(k 7 13 0xe90d38692a2063fdd67f41d0c69b5c358d33892a1ac7f41cac5b8971029d0e657adc9cb044d53e63bccd6305393cc79a0c9b272979e65f3fc4c699d6446062630306d1a63260bac60a6a88b4e863041ce8660add2f89847c443cab4c12de56a70749832b15e608799d260d2ccf133583cc3ccc13a69667358f33a537133f8959a689c1c89bcc95a26c19a889b0451626e97f8f34ac3f83fd8cc13ec4d6f29))))
(br 129
(k 7 11 0x978e9296b794899a52e98ccac88bcc7984c69ab7304ad898c1137238ff09e2f8ce47a4e9ead8c817e7346cae233d0ad3cd267f899234815b91360879444308f2b713a2fce2f39e92b3ec8891195982a70794c95a5b98313998ff0651e65ead0794c8622352f23853cac2369b1339adc26c7120cfe1cc7f5fbcc898a744e6650cfb44dd6c10bf2d846c4ca73fc1ea31d)
(br 117
(br 121
(k 6 10 0x24cf598b5c9f93d9cc7c0ef3f499393f94b4e51e1414d4bead2649a9c5398fc348f85f6397e0e686d143048f2711a52ce4ff13)
(k 7 11 0x232d747424ca589ce41e6661e63e0b5102799cc762e24d331ff438c8ff11e20cff270a0dfce253c7c1067f24e4e2a2938b94314f3b8fce61a1fc9a96b2f11f868b51e63a22c8fa5e799ace626ad1337d849c7cfb8b82348e39c743fc798ea6aad8c822ce71d0fe5292624c8d9ace626c1))
(br 120
(k 6 9 0x34c638ff3179c5c79939465a70720e0e32b6981c5a72b47de70d0e207146ce56e52d821fc9c8e2c77993918ef309f46b0427e4e9988163ab67a2dc93ab61b13)
(br 121
(k 6 9 0x3d4fb31c959f67f1ae9594d475459b814ed25b1b4b52927f8fc44b793e17c9f6392916e88bd43048e236724fcf42825f1dcd4ff13)
(k 7 11 0x4752b12b21b433fab43fa661e48d2d431d07192870d5b87fc7441c64638a1a0cff0d56855c7f4990699c7582fb08f8892b60b4c9c84fda50d514459573f91fa08d346ce62222cc7116671ac1ad5e5fcacd75b89ace40d68d9aa7d8222c9c9fc5ba5ec727c24d2e20d8e5448fce4ff0d18e19d3e0ecfe97cd55b13))))))))
(br 97
(br 86
(br 63
(k 7 12 0x11f0f0f789a1f3511e4ec5449ceb4cc348b89ea532b878ff23c818ad541750244d0d456a24347106f20a067341086976a22c88f348f711e7bba47f93a49e1a7bd0c9319075a4c923ad271d3151d63ade70da88eb16240c5493a1e21dd70d9c9948a850d36819b91d7f88bd64818eb45e2b374791544d1721e49e3b433cc9928679a053a79075206268c9134ac38d0c95bce1af1)
(br 117
(k 6 8 0x8fa2c8fa1c7f91b42887a1c7b4ea9c9c86722e6e538671339ba2d064551922b1f2747fa328fd348e91b8acdcf28f)
(br 135
(k 5 7 0x4ea0c4ad3a870670f29d2bcd68da3c5386716cf20f31b8ca069b)
(k 7 11 0x56e367bc343bd171512b52d5e21a9323c5362a86a2e4e1ff15435ee11f1581889c54898f38f9de3ecef57c9c22caf89879a2e3ef71e294c0cb76906d478930854ea9c8f818429194ea9dee3ec6b3c4f7454145271b0839f6872053a3ec40c54f12529ac6d265b578578af2fc4d071294ae2aef23d175714e4784ea9dee47c83a3e5f20e2de2aef23d161028da4c444f68da0e9d23d5f33))))
(br 91
(br 121
(k 6 9 0x46dee8791e2266b4acfb3f87796c7945a6446d1e2266b3ed2b3f95528a9999489bc516a524e8d90d46dee81a1e9b)
(br 76
(k 6 9 0x8b0fb819fc4b9163fcac93a068d85fd145f9fe56672661f67f22e4e3fd0d7b89fa47450bf9385fcad1d889f7578da0c1543599c339e65619c794d91d0a7a2d4e370f)
(k 7 12 0x9b22a8da1e95086cac9c953436562332b4c41ea8b390f28ccd6375f5887b8af8da0c4d935476370f4a98c1ee2fc248a2af8da0d2a25c8d99c27f2b4ce2a2be368358d344993622a2be36832370f4a889c6c818a69b6372b11b32ce44194e4dc3d6329)))
(br 88
(k 7 11 0x831069729c87a3c8ca644188c9f6830ff17e8b134b87525293538fb1dca71d71f12b539554ad06ff1061e54f0f4c92b0ce19d07552724647fd5656eb2322532ba2c3d1f1b11614d190e253d152e4e5454788b23e0625c8f1324291b1e51ea787c1c52840a1a7f4d92743d1b28a651e51ef3)
(br 82
(br 121
(k 6 10 0x47cd48fa2e1cc4ddd687a3e3a07319e6e8f8dd5475a363ac24f513fc7421b2b4dcfe4ed151e5148eccd166511e4593111e458ff398691b43e6af1)
(k 7 13 0x7110687cec86c5c23c7f95a1f1108f25e2e15e47cdc714e51940c22e8a9abc4ea87c1c44c7bc551b4181fe2b2b2371d8b9192333d2268da33352328dc74eae927224695a661cc7f9bc55070672567da0e2a8ec6eaa2571110d41a571b22a3ae1b3943e8228a8387528aaeaaa838d924479fe839472a72b8dd463299))
(br 83
(k 7 10 0xf723a0f28f87c1c8eba48787112e1ff4d3ca3c1ce6a1e63ae93ac6c4391e1ee833d830a22838d90f83a7441a3a4742d8f30f8392b1ee838884b8919ff45474f2750ff3b8ff0e73f88a0c436a688c3e3699)
(k 7 12 0x973ec3fc7da6f354a93a4a52683232ad9171b66e51d5b24d574cca590a6d43e568f1f64188d92b99a0cf647846ca28316943e568f4ac44515330d70f4e8479d4257359987135c3d2b0722645c10a83999452611f2746d3323a7ba2a55535204938da0d2ae9))))))
(br 105
(br 83
(br 76
(k 7 11 0x6ba3c53d13879238e9ae9d0de4751945d4a43c9f3bc4553e8f91cec16c93478630872c9ae6b4e847c0d1541c87c44e72b08185187d0ce69b23a43e32eb2661372f23e8a1cc798e8734f91326ca39ce1e23c91c3dd71b)
(br 96
(k 6 8 0x50d1b1063fa365105b3aa36950f1898f18b89d23e1e2b65b43e368522e4d63645c259d71b42a4c45a5675919475358d88b3ad2b4391d4548189d87a37199da2ea5)
(k 7 13 0x4345291b394744d90343eb6958f14ac94c3c87ac60e28e3ac9b1de4b9592f3be724d41c6724b87a343aa4c348ee3995b2f82f8e66949a7e368521e35c8b21f2b8883a90f9d9d68d1063aa949d85a984e69f8da3c087a2a694aa7c21f439da94e60308e33d87a3a8d27643cc29f4e90f22c8188d87ced1e43d3928e9ccd44bd5b4ec741c48d418eaa51063bcea930953988d4e9350d34542a7e36e9)))
(br 87
(k 7 10 0x3bc99a7c95895aab1777a4c9486d2d4ea52a3c8d89395841a7e262d44fa1536295ae0eab52951f111193c48713935a671752c1c0b58aa36ef33894a6f0346d0605acae2a4ae1eef12a4e903131271b4f85650647cec7791b35c5d4ae9)
(br 90
(k 7 10 0x58c448dba47aa569b91b2c61af30ea7991d23b111eb0f46a3c4dc86d6d368983bccc31d6c937785b1de4aab66147842a6c959712066e8f8892b1030d07bab68586a6cef79889a2b374a48aa3c26eb644cf54de8e49c6dd29f)
(k 7 10 0x8dc1c249173fc4cef22ad712f23cef45e8a998711944c9acff2b115779ae2772743c9dc4c9d9e72b13b1b4191946d3b27695a365b43d1e9f1ae1ff13139a2bbe36444ff46d323bcff838d720c990e61073744c24e8aef42c6c88a3625656e368335e1af34f88ca267f1cd1b03fc5d119581fcba7986bcd36b1))))
(br 117
(k 7 11 0x8b87986bcc3c48a9e69224d0321af39bab4458f21ee8627b0344c8b20c39a648f91e9360a9c499e620c9311f9ca3c1f67fc6d069904de468da3e1a89bcd622267fa0c1fdf62949989a2c1ee6e435068f1134092320c7f123869e5329b56b1c7982763699538831d48a92f4ea644d4d720e321063a90e738eb048993923ef186bcd4abf)
(br 121
(br 91
(br 77
(k 6 9 0x16b1f89c9c2556a2b69f4fc468cebfa2c6c0e69f2fe8a46c1ce2745888a2c6c5a8811e6d32b86bdc88a3b030e61e43c96c8fa2673a08899cdd30f)
(k 7 11 0x3dd0f1450e70d7b83fc76072b3ec868c754e1e4791326e734f8529ccab8db135f8c715789ca53377c6c44e4e4ae0623e7799c77b1c2fe568f9de27e26738da4c9592b6b8f18389b91f2b11f1f40cf71f68fc6e2223f1b23ef7868a2a043eca44fb1c4f89f63bc44a51f77c6c38bde268b))
(k 7 11 0x12707f58c0c4351345856cac8326c568ad88a2e4e9f10d46e6e23649d4f459ae261138da7c1f44fc6cf789a2c0d68b89a0623d133be36935889b9de8f2228790f86a36434939ee8dc4d3e831f61ef378689f49cf12629abde268b56b1c038a4c9bd1e8a73126c78d9112233d126a28fe63c7606444898419371388d1431e273504acfe9b2568da0de30d7b839c6c26a8189bdc255264f89f33a067ba6d6abf))
(br 125
(br 91
(k 7 10 0x4551b2365160663a6c26693a4dfe24e81a6d8e26c7f8977793357a0c778aaabd0609299abc77ad55a938dd344cd2e26d8e31e060ff56a4c41a5c8fa6e36630ff998ff20c435267f22a86a2e4e0ff158186726c77a0c2da2e3649c9b0de4cd273f9de49d337fa0d8e99)
(k 7 13 0x206ad1d240d1b2369352afc40d365288d932835887fc6c455fe992ae13348d13b791333a662a8da2c2271523a93c0cfe9b56b1c10ee930440ab48191940d1bada2a2228cd651b99a0d4a22e9d3fc97c348ca2ee92328bb0451622204ad3063b030a220c4e90267749176081b69aff2748ba055b1509295a3a4d51522ab508e9b9df335691d1244e4aaccc934d3a88acad391371d8bc6d26af))
(br 129
(br 77
(br 116
(k 6 8 0xb729c20ca75bc3c2dd5ac70ea4c94a44d5525e8ccac4a9024c94b0f5bd142957ea78b716b2f89841afca2ade5715)
(k 7 10 0x474c7a1ab4a291d5a8b55891d2657e2b58f1b053d16322fca74691d2c56b1126295878c4e5e515154749bc649b9158dcaebe28b2b09fcdce64dcce3cc553222c7899c458da33cac89a3b432264ae8a8ec6e5231c31d5a11b4531e3b1335c578bf338a287b18d6aaf8d8b52fce635cad47cae9ab7))
(br 73
(br 107
(k 6 9 0x998e82b657152971d0b195c669ab708f2bcff13d2dd5e3a27b578ab04398ce4dd2b60899459191455f11)
(k 7 12 0x46e26af0e94455e29a94a22af3d844d624dd5ec718e57d5636832862666e3fe264f44791b41cdc948359467b1357ab4304b75f98e46cc1222af23652e524cadc5bb1e271d07f29dfe3fd1e44478cbc8ea36889d42c506464f1182792d4ea0897f9e24ea0c6095aa728d34b491278a7a16e74d14c13c5692884b5aca55e13a57a0c4198c7496e60ca44e8fe9906b4794d8d9d57f2b))
(k 6 9 0x1063a81d33b41cdd4aaf0a720e6e29e260a7a2c760e0fe8329c2d55e93a3e562b4a7256631574acfe996badc5b83fb5d32bf)))
(br 91
(br 99
(k 6 10 0x1314e52f08a9e28d945120af56945023a51b290fa4488e974f20733e90a9f2b4a20e69f3a51b4d11b43cc64590f3988d338f299)
(k 7 11 0x56abcf11e222e532721af712fa6a531b051579e209f28abc5fa2e4e116bf0f24aca2af0671cca246a7e362be63264234e678d35ef4515e78a4e7b8398338e69f0e72ba694424cce39ca4afa3e9798e36b52a6398e914f1b21a78dc4c619c7928aa99cd322148d54c9792f4e55e8d9f6530f))
(k 7 10 0x1645a9d4b116a9f0b524e363dc4478a363c92f40897c9d1b49ab4289022064e8d8514a31b2053ee90fe2d5ee46d32bf08d8d91b2349f5a93220c9f1123a92f43d1a0a3450f746ca27d2353eb5748750fe81294339153f8e93ca655ac7)))))))))
(br 123
(br 101
(br 86
(br 91
(k 7 10 0x4d51f1870d08b9ec4c9589525c3ea2e260b93c67b1323e22dfe63c54a34d23222e3e9692d52886cac95c4e2a99083a98850852463335456c64ad3350c8fb0cb60fb152571947c1a50a3e8f112234ad4653fc4e9b292564c5290ff358989322c949e226b59869fe3ef3)
(br 77
(k 7 10 0x22a8731c538c75296261c3c8a92b46e328988dc6513988b544cc317278bce3e464a5c7c3ceb68ccfc79cbe1a5f12a9a90d8a92e24d225a8f323f13459bca188fd0c3a96a8acad266188793f8f93f546570d7994321a639e4b527aa6bc6267f)
(br 63
(k 7 11 0x21a4aa2a9921a21c819aa2a4c8813fd2a44c408cb1f45b0c27a196523ac25514d63e50c9ac7e264a4949944c5e247d29aa9d4b5032ca63f5126e95a26438b579cd61a194690951968622a6595a66872649aaaa988658f95d55551869d63293)
(k 7 9 0x12e539271f4b425e754b9270d10d4b9622448722d8623e86a1cf349cd40ea1d61aa54b93344d4e24475a66870de1963e3adfe8b6187522c999d685032a1eaa9a8658aa44358f18f8eb868de4f535117157f9c52719))))
(br 82
(br 140
(k 7 12 0x710db374cc9990e2c4c12fcea83147a29173091728f374cd2d117a1a370da88a3cdd33434ea26e54d325ec6d138aa444292e2f51e50c539364b9070d3fe7e11ec1266bd3b847ccca1c362e63c3c479456089b23c9320d7e435458b85fd4d322148ab050e0e64b0bf23d53a29d57b2b)
(br 134
(k 6 10 0x4ba5ac311e0ca9124c43e5a8fa5d86107551072d58d0c16cea4084cd0cc320c17f5f30962f3968750ea9312f444ea514c2f35aa6c5e91f11e41ac5e6b7126439064596e26c8f5e8a723d6ad3)
(k 7 13 0x9ac6c79a1f1726f1508dcb53587839a34d346c11ef324c4797e734684797ef34d9a7458b8398b547a6cb70732c8b72d5d24ec6147b4e2b2b26a5b93526c48a1e8d22ab739917264754989696e9143d864b50f27b1179c7c2d42fde68d989412367a34e2a2fcb50c743d1a4dd6b3b10263bce6b13)))
(br 88
(br 77
(k 6 9 0x1a64188d34e1e43e5735119aa913434a3c641cd4e69c468a0e6a7232d34ae6a7507f9592b3e92f0ff2baa91b8f91e4bcc30ef4786c5443e564ad0f8d92b3cd1e4461ab5)
(k 7 12 0x106b786a14435164651e21a835bd141dc8323e32698835bc5498a1a8f8a797c8cc7cff1fc4647f4296a8f95847c5432a2a5550b190a1a567f1e48a1fcca2a69925e95ca50b0d4194547d1312b4be8a28ab712b41951329fc97b4d0a23d6b0d79a4c236221867f235fe4cd134366a10e6d2649a9fe759588d0851d4e62dc4b99a3e1ea7))
(br 83
(br 72
(k 7 11 0x3aa2a6f28a8abfc4d62626aff5aa34329e2869357f89ac6c9aa32ff60889a1b310e2469369ac6d7e932261e3132a70d9889314d3098c3183298c9939d4e36b71398986f2669499494a2e851fe758c90f9693f0c71b44c948f13a8c70f9a88dba4329fe8dc7e2a1265b9394a5fe990758dbc61ac3)
(k 7 10 0x7f30c4cb04235febd1451b4c122a86ad5264650d7f8b52366a1124350abd07fa168a44d1b5aa345ba64b32b22296a6a28a9ec64d34c84f4a4630ff9fa5244c96cac3fd0cc69510a8aa656e4ac8c87b23c735bccc379fe5bc4c3fe7a9689986d0d7a2f4890ea992524d6367fa55870f))
(br 90
(k 7 10 0x4351321a898b98fa4c499e64d5433ce1e8991b74a228d21e24e562f4b1ca54d8992b47c94c4de6b725628b798790f448ea3c50d28a8d29a25295d14c2b789894c3d1122a89a1abd6987f08da2a3c1fe264de1a11f151730d959d426e758694d89a2e1d5178da45262231f129a2c4c115262f4c228e933ac35e69b)
(br 91
(k 7 10 0x10f95a14959290f13398e1e9522a898852548dc54c691044c3e8624626bd0812368a8f9458992922496a5244cfe1ef309ec3c1f6520be7b131363593d41c64488ff4192b44ecaa2c350a464514ff0f0789fd4589bcd2a23c54e568312b49a462a99)
(k 7 11 0x47c4468278c348fa3286d548ba2624e322061e4ad0f9687f0b63fa364ba8ebd1069386a143ce2695a3e12c6f8792b06f69c3e5a9513189a328888121a934291708d98c4d111e30d12688a8e2fd4795c64eb45)))))))
(br 105
(br 83
(k 7 11 0x95ae458a6e4e97216a9f86887b0cb94c91f1126691a1e43dd64d4879ac4fd0e2612715039a94b29722a2961e6b95b0487913458994c487a2a8f132a6ae52908594c3656b709243d1e22e8a91552ced8243489a2d6e22e48c3586e9)
(br 137
(k 6 8 0x52962970b574a6c8ba9a26d320f67726d6a1370d749433a5829f0449ed3e0e28b252a6cad060ff9ca5687a64d6b7)
(k 7 11 0xf388a943cd629f03abae325e9722228aba56a4356e8f1722c49bad487ae62245c1c54a97af41c54ab11318ba5eb912fad9729bad5e643486ad5d29b22a5c84fbcd622e486ba4515625a97227c52a8ab12d497ae61af34d91521e4351552af486ae44f9154348aa7dd2b547854d3294c3ca283fa4e531507f4b93e52c342961a26493a7e2a14a7387a3d6f2b)))
(br 97
(br 77
(k 7 15 0x2fc232c75294f0f11b4188fc6e1f111450de918d90d28b1b52ba48982fd1663c4d1b4184cafc8698f1f48852932c787adc44c115a6a7694c4e9e6f13a45c7ed21bd2225a98a274f12d14479ada331f639031e31311363d0cfe287172268cb1e1ead22e8d8b7294274f33514b45899291229d46c4fd2b0f8f84894c47cb75b14f2fa1e5fd147896247d3722ef1529fe1af3)
(br 83
(br 91
(k 5 8 0x569235b15a3fcaaafd134352244e1e0e631a463f1b)
(k 7 11 0x46d22e9226c112347e7a3a65a3ad2d0a587c6e1a434c11d7111fe86ba40df531de76141249dcf13a8892743c4ea91254c71b9a9c423e87d0c50d358fb048ba2a50e1ae99d91343c8b886c5e86ad3d827f1fa1c34c111fa1c45d67f1825690f0b644d433fab4f626410f354a61ec11354e89ad0e1a0ff437fab5d6132428ff2fd1faaa443c93a42922ad1114d686a9c3e3719))
(br 95
(k 5 7 0x418fe990714887f41ba48dbccaf11b4186b3f9163cd4ab7)
(br 137
(k 7 11 0x1264b9071b2369907fa2bcc388f33f879a2cd60fee90e31b0e23fce43fbccee1165512e71276799fd06a52369c91b8789a9f50d2363dc4424e36c111b4a94ae941abc4d5372751650c9ec347993346e323ccd4e245c3da4c1d4fa464f1339e68b3fab4498f621e18d5e2658f1b162214e28b418ad0ff4a55a95116a50fe419451e34d45a64d6b7)
(k 6 11 0x1c47f0e246c8dc56324eceb3fab48c93b3acf33fa9474838a2cc78dabc799391ac488d7431231b12e4346b3fbcd4a07f4649a389433cd2a6b24c358718d84a9ade68b5685292af30f345ab56f1f)))))
(br 121
(br 95
(k 7 12 0x8d2d411349c6c6b226eb46a7c96a6a0639b67a44e8a44e6a9322683468266a21766a834451713b98c4c49c7cfea5008a7f52c3656435138d886a272b2271b49adc489450b6955b89522e4c6268891186d15720e24466e3c6274525a7588da2a7426f0d9691327298c5de27f5288b9d289ca488cd44466e4de372d1121f4752986126e75a29113fc356a9b)
(k 7 10 0xad2c41ac7b3ae868f26a3f9262343595b354fc4c2fe27d3f418b920e9f0d9590d12a8b8f91b0b54f9ac958afaae9f43e368315a4a91f38a2e2628a94c3d2b2b626b0f4ac7c949e210af14a61e2551b9a86f2be9f43e8b132562d4a61e4b516eb644c0e25f9fa9f2ba2c3536b7))
(br 117
(k 7 9 0x86a224ca0caa935436728f1324788f4f84793f1b13f114dae44f91e23c9f1134fc4536b523291a8650c3dc651e1fe26465134188aa0d230811e47f29b154fc4d36ad13e071419d54a11a4dd148c8aa48d37151064da9532294a1a4614a4ac4cf69f22624e8344e8e1fca59ca6622234a72268ca7c58c998ca9582bf)
(br 129
(br 77
(k 7 14 0x28b1920c0ea5ea1499a296b2b57824656995fc6c3d8ea63c440a26d2d52663ab456e9a2fe365168607da28ad0fb47a6a87294c62646c5f85791f4d8c8592fc58e532f8dd14a687d9791f1595adc4195a16a912372b5f844e2a5aca44888117a6195d156e122b52b58ee9)
(k 7 10 0x465130b789d2c0831d632af9b84c88d74a457e2fc20d5f4715e5b8af9bc56271b24e106e9041d150b4d8c9153a43a9331b5f8b52143a453a168b2925a0b71ba2a642fe527f8479fe858c842963452d6374d17e57857a0cbf3e8832fdd247c556f2b074a95060e25ac6ce99586d2d47f11f19568994442d656e95f8bf15a38c4c465fe17b45454e23fc7fa9c4cafc4650a8fa6cad6e8b))
(br 91
(br 166
(k 6 10 0x5ca36952531508fc56365c9e2911169c922172588b2af262bf958950c2854fd14a395a959e2b510aa38ad2334757929a788ad6e3ec7)
(k 7 12 0x444a2a6b1b1358dd1c4a58f0f21a5c94b948bf8dcac95a1e6382d4914a91b8cca66a3a48fc6e2a26a94a72889f494932afa7227e23312be9aa5343040a54bd30ba68b630a0c345f95e39d1439af656434b921eafc6cc62658e4518e868505231b31e2a9a89117f3917a5797f2b0bd95c3e8a71))
(k 7 10 0x27c9a97a0a29f1d526af14a31e2a0fa49abc434eabfa2a642647b3a8991ed3e1fcb50fe13e75a2a657e27c9963c444c9263c5113d85a9d49916a938d83a8818aa7ca563ab44f894c545ed14b53d9154d44f93a4c97b450924997ab58d81353c9d53ead029984fa3f9493a89151d2646ad58ee9))))))))
(br 138
(br 91
(br 73
(br 85
(k 7 13 0x1dc6b339e489a041b48f84fd5e513590267958711a63ee36790fb8d9a43ed5e5196a818e8a315f3315f1334dae9512a41a647d91f6583e8cb13272fb40844dfe4d57e7d27e5fc34fb2c6536ab1f8da449988b07145ccdf622e260fb44d16ff2568fcfe364bcff4fe06ad)
(br 76
(k 7 11 0x236771ac44bec3698e9b2544fcf24b8fe32d8e830f28f91318ecb46e1a7d9033ec8d87331d973f0e2a32e8fb32c182817d9974b26c65b1c28e3e6386317e971b3ea4432cfe3bc51458779f7331777d96d5e29aff32d2ead)
(br 148
(k 7 12 0x890c765a061dea38da44998d736841184fa256892eac45690332d1b489120899974b32a44b0935749031df1b44c5a95f2ba6a5495996ad34873174959de6d20644d2b3be367d58826ec7132064bda72b05d8dbd50263051994659066b9f5620af899029f5a8af0af89851c4e369f0af46e6b2b20695a26d74a8971028b2bd5a51)
(br 49
(k 7 10 0xb51fe951397fab45a9220ca910f2952b4b58e9a49cac41393ea0c97b5d623fc44cef3ee3b1b4a8c725c63bbc7f9df1b489144ce261f4973be563ecd325e95c0d1e16a4492313638cb13356bedfe4b51911f2b0af3fcfb131624a95a4487d51bbc778ad7fbec27c914484aa7c9151c7e374d)
(k 6 10 0x18e368a319c733291b10344dae7331cfab1112133899f53eb51a620c44d4628cca9f8d8d77fa541de8f9b4b58d87dabc99a2dfead)))))
(br 83
(k 7 10 0x48c89a8c6582892d39b0e561e6270f1161ec39cad8617a94cb4399459643c45c4d57332564ad1e22c44e529b15aab748479fe8b26daf0308f91a2644d1644c4ca530f6590d21b2d9590f35d56d30796984c8bf52a0ce614a8327c388f244ca2ad4588b1cc618df2d13214a7355afd2215543532831de868998fa45471b)
(br 88
(br 76
(k 7 9 0x23ccb1138f91330cd33e88dd550d4d99c226a334c358f23fb2cba28cd30fecb3ea7c28eaa868a31fdf61cc7f1e4fa830aaa5a5512e3fa0df640d0f4d89991363a2c899fd960ee3595536a2c7f1fe479e586ad)
(br 148
(k 6 9 0x12ed330c195066ba8c96a6c4aeaa479138689b6ba242667f4f841a1e22d1b4fc4c899398dbbcd751889a5e8dc642b8e6512d5367d)
(k 7 11 0x46cfb9ca2420e36970838d9a69f1f6979394d555516369b21e9595a46d1313647cacb1a9efb9c83ee673915f1ba39611df1b11e28dae7dce64613665c3cf5978d340d1308b4d946fb1361b47d25d0625d5a1f4894fc6ebe6313625c8f3c851c7c1ea5d195f68335c4ccd328e3634ccb32a7d1230c419aea308335ce62d51e9b1a611f9ba667331e2634c8f9dea38da7cfb4d)))
(br 68
(br 76
(k 7 12 0x32c3bd1f518d3958c334cd6257553a50d47cc74586f21e639453609b30eaa6d1fcc711358cf59ca8df6670506271b518899fc976583fb2da69f2563bd131a72b1471b359291473713665b1dd244d2b0bf51c6e1a25ca30aac71fdf683)
(br 94
(k 6 9 0x236b51134dc89c6d370304dc0d1e474910675a9229b15e838dbec99a1e4b95526c99a7c8fcac8f8db2c43c86a7e262948da7e560e72b1adaed3)
(k 7 11 0xb1a8e373521e9b93574a72b513646ce958d461fe24636953885112f899f669955525398dd7dea63032a441f4bf51936b58984dad65632c519976111351ce44593e206899ed46e99b826ca35ace4659a6518b589ba451975eb290a33288985719e368198e9b0bf899f6a32e8489942267dcdc7da3f1b5188fa7c51b5e66514a89728c959456b4d)))
(br 125
(k 6 10 0x691225d12a511462be5b0d34d5698c1c46720d4a25c8f5693318522ab0ba95889a8cc79c85f9744d2acc31374b69699b2d223fd132acc322699b2d5a31d0699)
(k 7 11 0x2b6254d71f11e2563f2b10f6ba56d30488b1aad06e99b817517376b8d795c0c27d2a27d3221a99ad85f9ae953d87b0814c9ad8620c7d1ec4a9326b6983bc34e947c5e8a2d715a4f9f44090d4cafd1613933a644ca0c47ccead1224c9f44c922bf55c4c3a44f97a4c9571f998c32c71f9585ea529529a1f6525597a910512a9160fb0f3c87d69a6626cb))))))
(br 105
(br 116
(br 90
(k 6 8 0xeaa7057caea245e72891364794a43d4eab0ef3c834a544789b779e4899593712747cac8d91eef3aa4c4d9378d847cad1b778ef3f88f46d4e9f)
(br 96
(k 5 7 0x2046ba4c4f88ec6d26a714655a743f9263295316449a1d3b2ae32a5)
(k 7 12 0x11310651d2324cea23d1d4aa9c3bd262367353833c4c95bbc77c5cfea51133bd362222ecacef4792644847c3d4e169409fca72061566707222a3e5626f1d8da4d2a2de2ad2629e2f550994ecab3f8992ad27195292b08f959fc8c8991f48da4cf34508f2c906294ab6bccc3ea5a2ac9b978d73bc9b3d91f0f13735c49bbe5a8ca8d3aaf)))
(br 101
(k 7 10 0x21e4fa9c7f92624d460de751654e9912b43d1e46526a507323e8e0fa9f7f88f1fe47a7d12bd08f4494621c8f2723591e895288f2227f9fd562aa3388f3abbd0d11b2f8fe1d51e0ea8f77cad26b510f1364c9fc3c8fe9f1364981fe6e654fbbc4393e51cff2bb38ff46c49a528d9feef14e4f8875293222c931fc8e24cab3ecaeaa4e50f14646d268327e1ab1)
(br 96
(k 7 9 0x1edae47a7424d063bcd624dae4b4959fc95a4d1ea50878fe7d8989c9272b47aac4184e4d63e9fe2644c44d1b4188f4fa75de0a57789f89a75aea30754791b4f875445562369f0758da4d2a1746b25a8caaa5912a444933aa3d320b2359af6b2aa22daf2f2568f46d4aa7)
(br 136
(k 6 8 0x2bca7047abe6e9d26eb509f1fd62055559fd5e2c5061568d9ad4e2aca525a24d3a52abc1d5263d55653ad51f2b)
(br 141
(k 7 10 0x12b13e27e262be56779f48c8b14188c8b2af9584e962774fd9c9b853abe562bddf5510610d41a9c41abc1f5629f9b8af0fa4487d58a7e2629a7d17a5ace51d08358d55dea30b50a34eaf44e96a9f9b8a526428d3abd049cdcea534a74fad5de2941b52618666af2f419ea60ea932acc21613a9569393ad6568f)
(k 7 10 0x4dc9194a58b5cad81feaa6bd2e2e14e9b23aa29ac3589d3e8bd47d6c19562d791bbc4185aa049d2acb22043f86357a74ab3ea1a294288cab16bc4c23d1d20e6e1628329e260834eaf4b17789d12644a9455676a58389f4838ca2677ac5ae1fe479fc47a7426f553a8409fcb21654e0fa49a1f2b47abc2c94e778ff41855cacefaaac5332f))))))
(br 119
(br 101
(br 88
(k 6 8 0x16a8f24c1e51f0f09f25293999fc8d8fb0b549c6dfe4cd1e8b10658c44b0c4266687328891398d89f20e127d47a8c2664647899a1d4620d26c7)
(k 7 11 0x91a644baf422ca36187328c7db1d7ea51238d92e266e952ad430d4630e5613ebd2d461ab6667f1325188db1c31e468da8d7e14d8da241f6879f98e09528d344dc5e36670399371b8ba4423e6619c7325e36184a7a13331371b639d56a3ec7f10ea314642667291f6ff122122ff4592e51c6d5a93))
(br 97
(br 116
(k 6 12 0x910934c92b3ec47a0d2aaf14720440cac4c8ea3289945d02fb9b9139484b66e93bed13638fb4cc94a2c28a8c40abd26ad2a63aa2e11657a4c7d9328b9fe6ea50a29ee66a7)
(k 7 11 0x1334ac4cd2b3f88f45828a2d8f1f18e57893458834acff55126164fe274969fd8efb04c94e0fb4558c8eaa266a59fc1bc659b8654e98f5b8f88126448a4c48a2440ac42df6356e5a288ca144652ca75f6a31134acfb4a8812444e4eaa6a3d5a23c6b3ed4a2b51313756bed462668f0fe4cd16ad15a3586f3e91e272912b5f6a34e823e667b09d23cfe57cad4ec1))
(br 125
(k 7 12 0x24e36bf07fa66661ee269185ac6ce94d858ccc7f4182d4ea14440ad55a4cc6c54d35339062055ae949abc2c5327492d46483266899fc44d1b48d16b156b1c9aa46225261fc9d2ae16a8f2566e938e8b12950622e28a4d5a0939ca745291d4e89949c6d7e475472948ea8e52a745348756ac58e2461966eb1305aea3)
(k 7 11 0x31c8d98ead16a2642896a9357ba415e994084e55e7d3a44a9824988158b5e522b6a2944e90939489f1ec9328b5cbf4e84e48b4ea649305119672b163856aaab11325293e27ca54495348d1935891a654e2949522e28a7c2e9278b8c74ca4526bf14a4f87b13e29507334e89f0fa8358939474448514653a9f358995385a92a21295aac740c239944fa9f0e2408a2ad49abe36a3))))
(br 77
(br 101
(br 140
(k 6 8 0x7328c51c8c56b1c47d2f5895aeb2b6aa9d30f0ea4f8a35689f30cab4889fa5f0d1471f1d68f588489cceb31d271b)
(br 154
(k 6 9 0x236c34aa9ca523663a3e0ea7f86ab447cc746d26b518e24448a4e364ad1387aac87a2646c87aae3e2d4419e61ab1)
(br 168
(k 7 10 0x5e9fc588fea30ab8fa473f0ad126b5898a52b4b591b1c958e663824e472b478bf8696318f1324c63c8e3eeb08f91eb55e85fa8cc72d54a27c4c8b55e8a361d1c86c8c4b8e65aa954e5550d2de8f16b1f58823d6a670915f85d244755a9cc558915ab1d271b)
(k 6 10 0x264244baa7126ab2b486a9411f1b5187f4bdd6b10a72ad320e686bac51c6d62569448695a07da2c6c4ad1e86bad6246c93559e446c33847c6ceb47588752928952856bac244e633c6d26b5))))
(br 116
(k 7 13 0x9f89846e26935ab1c409125440f32b8182ec6479899fc8da9d3213a5696a632645a98e5124e49e2efb25228f1995a5f0349abc2369314a717d8a725e93256a581afc9f98e31ca70b55798e938d91b126af126c78987f25e932571129606ab1561f6899fd5a0ff1952851c8d0309951c6d4ec3)
(br 136
(k 7 12 0x5aa6f1b1aeeb079478791455e3ad7e1fc87a3d8615e6d2067f43d562ac55a3d6b2b056ac6b528e362ac91b1dd628c288f2ad61c7c2561fcc74aeda995787f4fc951374ad3f3fa655630c5b65abf528a31fc49abc3fb1d5a08f3f946af08f3f9d6ab1464b4eb47b5d62156932c56afb)
(br 141
(k 7 12 0xa3cad1f15e0ea935597c578b12ae061226731d862d4ab49cdc5f95e40c93559c423a6f4e8915388bafd4a1414657e9115e8329d7a2bd1347c53a0d62a318612333906a35f8fb44c33a8d5e24651abd622fcc710d3ecf28c86d16eaa43436becce63abd2617eeb244730f2af122a353a648f83ca3d1f61847a8c4d5d6ab588c32bd264ad13434499871f2bd4ead)
(k 7 9 0x47d8e47d2b87b0c8f98e48daeeb15e63857a4e6e1fceb2bcc741bec3ad0f5587f43cb5578ab16a7f63c4c56e3e45d232fc3f88bac5af1f758619fc5f828b5d627120df616aaf03fc368ebf15e26a514ec3c63c7e26a30810f30d227035781647589abd8e2942bd029355848daeeb14f031035a849c355e1fd8f135682763e26e41ac5aeeb23e8689d204409f50d578a563c4d472f)))))
(br 140
(br 101
(br 88
(k 7 11 0x5393e479d44991e7909f7591b3aceb4d1164994713b75cac99c3d1e711463f88721a7f9d4639c51627cf2ad016e360aa8f7588363d45165187da27513f91b1fe47bad0f3c82ecb4499462b58f51266879e48e99)
(br 63
(k 6 8 0x3ad3361a9c499feab13e23e7fb0d4e47d7a9514e20d4663887a8d13379262adfe992523ec87ceceb86819c933acd55644d8e19c9326e97badfead)
(k 7 11 0x992444a8c748aac3a956256ab608bf2ac51b04c723a94434ff1231b4cd1647d2e46d1347d4646d0d47c45bfdd6ad0599589987826636bf2ad222367f9ac8d9fe55c7c22ceb499470d5683a51f27d2a568265472d24d231b12a28d3248c3cc630c48a1e7312a256c34895aeb14a5e93346ceb3fd5a8b039a64c348858e3e8756a8c8ea7)))
(br 116
(k 7 10 0x11b5f846cdf475798e931063f92746d7e26a9357bec24428ab52612691afd32126af2fd4aa30ea4a87f5693b4bd1f4d497a6a67206bf5291340caaa8a9ac6d26ab08d9d54a1f74f47d5a2fc25676b1c7c558ad63bec2ec4cfe44c569230320651d1f31c6d4ec3)
(br 141
(br 86
(k 6 9 0x1f68b2bc9f1feab1f6434fb4191f47b0c545161c5065588b20c3ca3d86b121a2391f6193557a4c294933fd562bd8675831b0d46a7)
(k 7 12 0x4fafcaf1064ad1ec304fb06c613ec12fe56ab0712ac995f847b0c2c94aaf1226194a1c532bfa382aa0c14b71358fb1347c8983ea64aabf4fa8c122a35f95e2fc8f558ab08ebf2bd322641c57e4fa8c3a94a4cabcaa8bf23caf95aad829310618e834c8555f68315675cac9f47ac4618774c88f1325918691609462bc95b0c30922c1264a3238eb25648aac48a8ce2a7))
(k 7 10 0xfa9d0fac7162d715aab17e0836ba8d6211c49b5c89b1d5aeb17e0a29d24ca56b8a72ae9317e6ba8e0628c49abdf63fc28e4e4ae0647256898a37d9fc1f6260fe49cad1e4ad552568f538a324c2c9fdf7576191324e49bed031f67f8ff2ca6b574bd56c1))))
(br 147
(br 97
(k 7 12 0xc6fb47c17e89254917da3ea3137293477da3e27475ac6568f25689847a74937d87723e3ead0fe07fb09ad1e28c43d2a8f0d64787f4aab63f110239fd1e89828cab3589da5695479fe3e25caf28c0de51d348e20cba7f7db042247d90695578655284363e9590d8985454d2ecdc4891ec77d9fd5ae9)
(br 85
(k 6 8 0x6b93256c4c8f88e4f8239fc95a3a937db0428e3f11226264ad8685797ea37da3e15b353ec4fa571f5892b47c8f91347d2b238af869c5271b)
(k 7 12 0xc72fc57b045f95ee90b1568ad304e957a0c08f8e95ae915a958daa2c6d5e9308f2d47da263ed06ad638958fea50fe4fa657eeb057a0c38afc892c4939b82553ebf8f82563e9f07120d62d775874a366b1622c55ac721a4891b4fafc275825281025145b052658b5e2627413a516ba4c246bf4c8835e912588bf49c6c578932957e5aba5f6a3)))
(br 154
(br 63
(br 137
(k 7 10 0x2743ead43eaac4e4b555cbc499411e586504b55188f99c7b28d562ae5ead07d19c7b4bca355b0424d5e63879618afccd4b1ec674bc1f56aa355ba44a55a2b5860f2ad4f8930f29f58849ab43ca4556cb)
(k 7 11 0xad9563a4799dc7c444c187cac2c6ab16a0f2ab43c56b1ed33b8f856aac58d5661c3e56cb0ab8f861c7d464ac5592651853ce5871f5684ac9561a9c1d61aad2560fa3a8c33c91e3eb165bac4191f518bf126af0d79ba8c43b0c58e3e4de3a9591f2c73756aae220af9b98ec313b516661ec6728ec6ab748b5126ad12656ac45893f4891f56aad96fb))
(br 49
(br 85
(k 7 10 0x2d4ad079569830f15a4887495b134ad1f5ac6c608e91aea332d2a0fb391f68fc7447cad6a4bd1f3fc4bcff47cd2b556a4c9592b8d87d9498f939899f54628d0f6587956ac47d83fe3697c4d1f3ed5a44d8212b1f3ec9ca821acbf28c4d469d)
(k 7 10 0x2fd3b133ac53b2c2fc2896b4d899d67d8a3146b50917591f51ab596931ae2b5f615e8da5f133ec759f6d751847ad4478794fbad0f13ec71493ea8d96b108f25a3cab48fa26a34e91b11ead28ccb5891323f1b2365fcad4ec3))
(k 7 11 0x41a3d7eeb10ea332c1f6af196ad28857bec6398256b2d0e9318e15ac7758fb1f66b9454631c8f15a95a1c459473b65ac41462b52e4ec9163cce3e093569471f758539970d02fd4691b1c7e360a78f91e58d7e57c6e5617e4e55ea311e658ad35d46b11ae12e33bfd5a1aea35f8a357a4df63a418e6749b2c4993946cd74113a608cb13a45ab6d25112a4e926589e626ab)))
(br 101
(k 6 10 0x24c61cfca3a8cc70bd2b54615a8b4ad86eb056a64b1a38a323cc72ae3efb097dac930bda096a2c4cb475183caf4ad0f232ac5d6126b509fa3ab58f130b563897ac5d6ff)
(k 7 14 0x6b853b0e3eeb1263ac8361bec3ed5e3ed8e75c4c2fcd7076538ab38c7dd6162205567120d1f055a0547b1987377d81752fe1a6bd2ceba3ca51f89a8c8f98e28ea35f9552b48f818ab2b42fe3ea389cbc958a38f8af2968f881294caa38984a91749932af0956189520d32a327eb0a3eab7db048fa5615694a8cc7898a3b0c57a4df625656a4ca52acbf26e44e52294ab95b0c56b1e06e9)))))))))
(br 88
(br 158
(br 101
(br 135
(br 122
(k 6 10 0x9b1fc3f9541dc834f94e8513e1f5463d0fe429441cca39f8a32acce8d0f34696e2e2710732aa6448d464fa16872d14e1fcef4f821d0c47cd55629d3679)
(br 82
(k 5 7 0x8316c518e6d311e3d0734d96e10b0d69cb4519061c51f191de3b98e28cd331e2e31de68d)
(k 7 11 0xc67f4f8289fc94b4d36252d3518812343e9024696c715587d1e455a348b3509b23ce6095a6ec65511e4ad3667155479370913e46536d33f846a9c9aa7c4ae6a29cd3868d3a2a6c4f94e20488a6aab43537633c9d434d064785b0fec32325b9cc39a1ad353863a0c434ff69a8a3fcfe1fe47d0e325b4f84b0a2848719691b434d4ef09da275750cde2f497190961bd724d5232469d92e1a40b4d4685)))
(br 117
(k 7 15 0x27e1c53950dff2b48d1f0759c9441c54a42cb426b2b3f91f4d9e427e5627e46d30d31c54a4ad3923ef34684da669ca8a753d4f3110ce24de64fc671ea3ce8a794d92b3cc2161a9f69c5c4e4de5154e1e7454e4fe2667f0f5214f3454fc4c63a467f8a69d44192d4cd1e854f8711d424eae538517fa149a9e55b19)
(k 6 10 0xa504993ef342c3452840a7d0b170f33f8ef09f899fe6607152ab539077ab49f8b8a58fd554644c4f8a69f5e6f507f4f9d421c8b569e6a563821652ff0ea7993f170ab4fc4da709)))
(br 121
(br 105
(k 6 9 0x26c3f8eb27c419fe2213f429fc4f8afa0cfeeb86cac214a58b8832acb91732b888a5035d6c839689f75a161ad713b26e1e294852e42049342ca612ef)
(br 91
(k 6 10 0x1de7d8ef3ec9e95a1423e77c3eaa2047112b47d0223c9b3896c95a0e5a43d0909e95c451aa503ecff27848779ad5b26e1ef5)
(br 99
(k 6 8 0x43c5c906f53ac88a1b3728649cf20feeb07f7ac250f46c4c8987f44c294ff0993bec459f616c6b8789d916f529612ef)
(br 97
(k 6 11 0x8fa5c445d68f12b3ee2e8fa2647c879d699a3c87a0d13a19fc3fa0651e1e9b09d23c8142913a28a2a6f2d52c9c28c2962e206527f848409fc3ca3e1eef)
(k 7 11 0x932dc9c20cfeeb03d4ff099385b1fe060a53395b171070d0f296c45d69b0888518bdb53644d034251a26e7ac251393846c5c7ac25dea307921f5513646c44ea45d130711f4792062f270fe9391707f49c9ce30907140c3c75a1e43d0946c45eaab)))))
(br 91
(k 7 11 0x2bd0f424146128b14515f2b93a1e9b21a31e2615b138488f3bc9b0971e897968a2514f32b87b0c63a324b4429e61a3fc31ab451b5e12fb14b6b87727229d3e8b89913039a65ae214a54188514a7353c3e56d311335c2394e43c63478936bcacfb4294b03)
(br 136
(br 105
(k 6 9 0x1ae95a1e750af0ee9f89875c4c8791a96cad0650c75a56b911775c354e4b52325b2b13e22f0d2e54eeb6ba1489a1e0832e5d685295aea3)
(k 7 10 0x21ec30ea43deaab3ac2ae267da1e23ca775cd48187acae1e35dd69b0c31066b94eeb3ed0a26d4b2d08375847946837d87508329e1ef555903055cb47947bac81884a3df61cc8f75956a36ba3456847a6dae2b4156a323cc2214f2d775855c0c29d1e5c88f29d8655bae1f19))
(br 86
(k 7 11 0x5543acd71f689906c3938fb77a1448d0e24c6ba8cc38ba9443dd63ad46226a33ad8e26675a273555cbc4d87d2046d518851d4899133bdf6a30eaeb638a54cc5290d84a8c464ff4294a29612c709b2748f3fc3c439061e51e53bad8640d0f554aaa32ff226106899e61e2d31384cd55743)
(k 7 11 0xfb2ac95c0c8b8d78982da9cab2469b87b4c28b133eceb4294aaa886b4ca71a64d8ee26d4f138785290ad321a84bec87a262262eeb6b8236267d9d61d68321eef21ad708335d1b1369a14759f644cd31a69b3acfb8ba9672a3))))))
(br 143
(br 150
(br 121
(k 6 8 0x26e1aeb1369390d43cfec311a24ce226426eb2717a849e72815aaac56e1eb711e4f9563f847a350f435d6cb)
(br 101
(k 6 11 0x28e869f043b1d4aad13e15a4fd553529546638675ac6c4d89a9c45aa6c4e4859a9fe1a10a9f0fe428f2ad8cbac75a8e26c992ace60e68f2ac7f6188dd1c4294b1950d3551a470f)
(k 7 12 0x6524ec729c38856954a39a90f7a92728d6aab07f2ac55946c756bec21e4f932ab8d8c72ad5a23c272712e4ca1954353b5d46eb2724c93941c479371b26aab38885071479323d538a32569b8a331c47bac938eba193d2bada1455cd4a51d63acfe51a9d5ac3)))
(br 154
(k 7 12 0x30d2b07913a1fcf32b6188f29d135591914e7f0ce58cf2ab65c3c53939478ff1162acf2a75688b5181e4fe0f2288ea439fc8f3943d96eb0eb6589761849b2cc37f8136319d56a87b2c1e61ec33ac8c95aa35384bab4cb2665aa3c2d51e56bfc3c91a22c8f3aa9d571b)
(k 7 11 0x21e75a4e5b99475a1f5519632cf35bad438887b0ceb538b71fca36587f52819546cb1970f16f1b09626c7151baeaa2acf328c4db2c8999646de6b75ace41434fd970f031a768530c6eaa2ab1ba8c6435e664fc61c244fa571ba18f331c79a56ab35e4e28c79c9c49de6eb28e1e6b55b909aac6e521e651d452710f799469b2dc558d7518f33f8eb4da4e4251b5bcdc758b78da9c79bbe62f5)))
(br 153
(br 122
(br 136
(k 6 10 0x55cac4dd4f4ad56f335c29f0f659af4511b1e68a2368f08f659e66bd151a32c6ba56eb424ff4307527d0f19623d572b3c8cb2ad1b351377994643c9bbcc7991f2b558eb15e13eeb3caadaf27)
(k 7 13 0x1964f9ae205230afa3dd6659df311972d79c5c65a6b131353bc9aaad864b5463bca1cb5e650c51bbc53947a1cb4539573565c3c4784794e6112b3cd1e50e1f2d11e87cc51a29c559131570731abe6a22620c87ad55ea31264ed3ecb77c6c2ad1e0e2ab0e2479de2ae1ec383877c6c898ab839358dc3c8da7cd75188d9433fa7c9ac3d962ac35ccb8bd4494d0c53471559af272360ca9394bbde709))
(br 154
(br 149
(k 6 9 0x8dadceb20e0faaf8d91b2044bae56ed307183830c6d114794d4a56e22c7f56b0c89a3687b2c578978785a87d2d55f1b4790f658972267f11e4e88f32cfe4bc3d5aab)
(k 7 10 0x28d970f15f1b1fe15aab3fe222bc55bfe36fb156918cb0e2ab878c32ac7daaa55abe36196752873955432d570f156d769c1c7d9ae658579d4715381d572856989dd1cad1a70f3c8aa9d68315675a7cd704d8da9c274b942b4cc31903fab5562aceb27256a1e6b23655d0c55b5d4e3ac3aa722ae1e6b0d62acef4303f8ef0f5189d2ad3e7d13e838ab276559f5465bb5da713))
(br 162
(br 140
(k 6 10 0x22d3b5190f6195621479658ab32da70708f0ea89abe8e2be560a34293247b2e1e06330a153f1b0a5196699d53e46c478a71c48f3aaac4c91a22e6547b2e1e13e47badaf11)
(br 136
(k 6 8 0x34c69aac968a73c9a6eb0655596e08755c3da707071559964e5a634c5b9a665419272dc3c8ea28ccb328fad34f8eb2bc75b4daf13)
(br 152
(k 7 11 0xab8389b9fc8d172d33bde613ed365c5c5192b0fa8b5b89f65c4c3bcd3838d31a6ef7986b16d6e4b45b9de790f2d365c3c8790721e27ebf135b8b52bd0f0ee9f6985793ed30b54291aaa8ca16a6115f393ea8cb1b2ddf1b)
(k 6 8 0x46c6c3cd238b851b2e1eef11ba1851b2dde13451995556994d5bc1c8d846bfd321f46551840b4d96234b51956f1321e35c7f50c2be36b713220cd74291b08e65c3d2338b4e0f2d))))
(br 90
(k 5 7 0x10aa76989592d970f0b723e3683a7c5b8ab839f621cb72227f23d96f3)
(br 82
(k 6 8 0x3ed1941d1b0cb8ca1e83887a566bb4e228726e838c3959ae4659641ccb35da71719641ea226e63c468643d1b5b90735da6f3)
(k 7 10 0x28da65b9241aea36996e8dd343fab48da1e3ee127112b5b88dcc4d769a8632c65a568327cad172d78c83f8c732e1f4312b818cb4ae1eb722e8783fbcc8383883ae5376bb4eca3cc35da687cacfb1375b86b4dd1b69c1c2e5a6759f6838419849f8d84991e832b49f65c66aa85))))))
(br 163
(br 122
(br 117
(k 6 9 0x435063ed86539331b1866b94e35d331103fc4d8e6bbcc4d8794f8fe4a44f94f358992f4fc5393f1b8889aa9c3fa7e1ecb)
(k 7 11 0x2de2683b0c6b96e63bec1fd2e4bd8ef316e07f22e1ab77d87f11644cfeb71f68888b89b1de7270b726de64b49b619350f3312761fc9ba19e64ccb5970f0a72868f619963cc106af5b896c3536c30be2c8ae3989b27ccecba289b10650d1e53936c332e1e0fa7d88f79adc26ccecb5a841adc0ee868f10689bcc4588f41bec49b2d8f1b))
(br 134
(br 117
(k 6 9 0x7f0f33fa0c8da9c27e261ac8b24c7fa0ce2444f33fb1c4b5464b62279b5c4f93538852cb4792d5364a52b0428cb4387cb4fecb)
(br 141
(k 7 10 0x978a331eb72d28650e5a712dc4d8e2214751c633551365bad4b196341a2612d466185aa6ccb30cab94ea3319199dcd444ca75187720c95a3ca761935658a31074ae32c30a31468f24e32cb388992269bbcd6e14b2d0ea1d4e24cc647903a8faaf89a6e1f47565ad53745)
(k 7 10 0x2d547130d75198efb1366189ba26b55b8b763bcc5a936137434ad13618c308f41b1c20cfe63916b72323288cb1d064b4656ba8df727032ce4d62b689adde60a3539ad8616b133cd36232731fc2c743399433ccff2d136671364649dcd4ee790b893938cb686277579a9438ca8d970f)))
(br 150
(k 7 11 0xf3206798b975c445a8d71e67f236eb2d6232b16e3cd8e146b907f79b1e4e8d84acc7352d4993ce22fb063d0d96286185970f8d88da9606236a331df71916e5a9f643c8b798af4ec35b5c22d6ef321e16e831ad5f1b02b8c6b96bbed4646d451f68da8c538a38dc3d8627c4f838a371951c3d9621e57c6c53a2c5294653b2c534f3264e618657d6e5243caf8d8972bd3a6b09d5792e51b5da707)
(br 154
(k 7 13 0x14b5198e35d2f2e435d472969c4c7d8b729a94a8d2b1295b8d71f546d389c9c7da5612f27c6369a8cad2becb89bac119a1a0f3b6193b699d60798ccec9da2655ec669ca5970f16a758d32d4a307d69d160e144eb0ff27eb74329657a8a6b045b2cb731ca3468eb31cf234c9b24c69a8d6a7d8992f2b75f7d90f31c31ca3898519f46194779a2986331b)
(br 140
(k 6 14 0x27c959950308b26e2622c9b81c449d86b14a23cea8b81c1c9db2c04dd5ed33ea0ca74286b1f5324783ec4c4ccac1f55e47cdce62bc8f9180c27d89a8c3eb4d3e085bc9ac87a3d971b)
(k 7 11 0xf330cd332e1e0d6d38dc1c26846a8ccb2dc85328b5234fa4e446ceb46a66db130a31394687726d6ab73cc2be0e97c0c13ed3519e62be8d16a9b34d96eb898c316e77bccd31e69b3ac1e6be19c797787969b2e1f312461373ec6c6bc9e2649c4c9e6d311a4d8d769bae6311))))))
(br 122
(k 7 13 0x6b89b49a465b8b789bcc2de2648c214ad8fe5d4fc655191363a7d960fe31e87752277d27e35e4e20ccb226ef63a4d23196a5adde7091e635ccb1365450291bce2e32c3fbce26eb1352debe978a3778b73bc5ba8e0e3bdfe0cb29e6a63146ef26c31d9641c32bbd46b74f8b7514558a76596ceb1365bad6562dc4fc4ca289363bbde71b)
(br 154
(br 141
(k 6 11 0x6395b51d54519a70f14543d86554ad27256db4a75195729c8d5585194f5569c1c1f5439c8a78795b1310faa8eb43d1a32ca715649a3d6b2b08f2e8a324c87a3c49a0ca71466992653a7d0b19)
(k 7 8 0x21f0d15e6994f13095c3d8689ab49592b43da634c69c9d0f89adc4289cbae1a898d348c34cff138493946446aac4491a42a9c3be7689a567f87b2c558a3658a1ce4d72726bcb5a630cd3226ab1234ed462248d53b2e1f07))
(br 162
(br 91
(k 6 8 0x8dce48dd3428cd332cf38394d89ad41fe8d9592b87865c3c5e6b653c6e0e19465d0c19c93329ac8d9f62613f1b21ecb08f81cae3285)
(k 7 11 0x1a70f20e26ceb9790f65c4c2be0e27e267789f43eb61868553c6c778d3839965a90719651c4e7232c6b23d0a812324ac699def3146d78b8d713932a8c8db2c990fe469de27ccb8ca1626931de89a0e1a75509b6994e65a348dc65322342370f77a0f552371942c8c11eab29cd33be36234d3838851a629c9346c6c69c3d96ff))
(br 134
(br 90
(k 6 7 0x4e62629da6a309b69bcc79a1e10a93698754db2c8792b1dc95a9da644d2b43d962264d9970943de6b7)
(k 7 11 0x5bc3c79996eb1462dc3ae6ea344b4c34e467f87f196d33ac69c3eaa7516e4ad0f13e87b2c87c1c4f9d696a1ef36987990965994839e72d3f84ad6ef33ac56e0e41cb753b4c43ca1bfcfe43d6e0833f9d69327ca369b2eea1967f1862dd970f232eb0ff24d0625687add4e0fe9f28ceb2770f65b4eaa85))
(k 5 8 0xb71438d96e65a1425e1e3f8b7518b7464799866586b69d550a32c1ad4653b4c79add6b07)))))))))
(br 83
(br 153
(br 105
(br 135
(k 7 12 0x23d2f0a34e91ee917250d824a60e4a56e4c43b47cac4a56a44457c8d32529295b9430f547c4507252b7959ac5a96e17d3b47b2c46828e8d288ea4b16a5b98e2611a4c94aef11a5293f139d88323c995789d264264751da3d871b182658a29d4f511a47ad622122b50791c612955b838a3c60a1c7f52895244cb13a48b043f8f23d5433aa3e6aab)
(br 139
(k 6 9 0x474d72bc60a7c6b93e0ab3fb054a32ce95a90c22345554ea0ba74a356a21d4a591461fc956099709186236af5292b4f424e8b553a877c6c32eaa95cb52246caab053e13e49b0449ae5ae85)
(k 7 10 0x196f50aa9d49f7ac6c9b93e3a9ae214418b54f9844f9d2215359589f7aa748ea8a7a92b3d5d6579d6371126a8888b4ac6195f1b41821d172d0a5968ab9ac6477c6d224251151446d863a48f55cd4eb0708b528f1618c132d3e1d26bcd55613e46d874713f11157351064bdae1953eb7288ef46ccb0ee4faae86264ab0af92cab60a7dd713)))
(br 117
(k 7 10 0x7fc74a2c444ae3630cab88a27352862871f23f1726b13608bd4d59644d2b0a555c7c61856c7d5735889fc2d51e2d62244c3c63e47ad5968d26a8d88e95ac38888f29e8f91e50c3aaad3e4709930c8faae227f6088da94911454d6568e8a52147f4fb0478ab59719)
(br 101
(br 91
(k 5 6 0x4651f1171315a0a2953fc245151d1569139c6c3ba9e6191330cfe224912aa9ea64e70f)
(k 7 12 0x28a7588c6c23c9161c3c8e8ab5689ac1d137888f47c0eb3fa2c644987561957358d8bd0738d9e24ad1ec312d52a22ab25a294f19e852a168b192761d58623c398f2952455735879c448c4b8d8214969728e1e44c22e972f91f1b0a6219470f5aa34555458ca6a1831d8991f44489cd6121e29f2643c496bd1455e9323a945446329ab0c30e222b48d9aaae1e7f))
(br 97
(br 141
(k 6 10 0x11f47488d145551f44e76504f13a89712b4a9cd561ea9d24448ab451874d0c88cace628ce944a54c73510a8f87348e8a0e6952273b0694a90b2914a4a95aab2a63b9d66b19031a4499294e643d46b7)
(br 85
(k 6 10 0x4e484a2223f1d04f52c244b54b118790f4451f14b093fd0c52c6441d11388fe12a4b5095293a7114b111431ed3a52b043fab61f35)
(k 7 11 0x3bc89c0c4653583a86182f123a9d77c3caa88f2dca38e913424849fcaf9c87893a56a8c475deaf0898e878c4e727f3dd6c8f90706383c3e6a26a43e8b073a63211ec141c4793511f4528b2d83c3ddf3b26a3fcf1a187f0d62c9ec8b90f9ca3c81d5c8b93587d0d824d44d61eef838512652940d6e4d6232b)))
(br 85
(k 7 12 0xad30424d16b712a529ea5ba6b091d28c860a96861cd6e35e6b0f1fe29495398713fcb905f3fcf60ea9747ad51a2f495295458c8912b41d55a1d4f54e8399c54ac110f3fe5689875479d2244791d55ab59a9392c647dfe47e268b13221eb52953547d22735bc6c5552b25a88c3c569831da181ccb2a58c895bfd130832454a7323a4465689ad56f03)
(k 6 10 0x2f4930f6126f145adc7793556842bbd7a4c91f2aa488254ca5ac4e3aef11226a89399452533589c3d6f1b14a46a86304a322c52875254a588a0eaf8c87f9ec47a264adfe2228ccfcff6ba2d6f03))))))
(br 143
(br 117
(br 141
(k 6 9 0x294ab1563aa4c3c8eac318655a5a24cab075a8b0d2d8c839cec932761dceac312a3a92256aae6a711260eead55a6c89891519268d)
(k 7 11 0x2ae6a1353fb0e1b3f10d619572d13f8c86193555c3e86c101ccea61d0e1a1224f95a4cc365a253350bd788c3294750fe38af49986d0e1ecb21a58c38aae6a26446932b911d265869d2ae86274a1aae1f11182558c1146bd182c32ae862b4a357d4310d659475b35c1e55aab4d9431964a5475b35cab468658889ccab60d0c3c4ab6093565c4c46a8c3c93d60875182a5a8843974a50f2759ab0cff39))
(br 141
(br 81
(k 6 10 0x9aa54b710abd26412e5a9aa344286f21eb74a8b7129378ee31b0c8d9a88d0c694addea910854d586ad)
(k 7 13 0xad1554d9d4f505296f0d2263192612e75294b7a991b356587fa4c9ac4c544e23aa5c529ea304539a9cd562be25ea225e330d0e25b8c64bcd5869103a94a49a6c18ea639adc488ea8d658b70933aa5c0c691658915b9cd56b50b544c5e8635b9cd964d496a6b4326b130e29a96e735594110b19159a9cb45bbd41a652274448f2953184e9e556226b1d0c3b3acd5870f))
(k 7 12 0x146c32465b83fad456a8e8624c4d56b2350de2cb11a5b93626b431434e4633fadd5650ca189d0fec12a6799a886c1e320b6c177cec444889fec641c968f2b739cac2b44b91e3fb066a1fc73a1aad861c42aa52c661a28c7f1ce6b6327a9aa5a4d5872b060ca66b2321a9e96e3066b131820f23a96c5a8759a9fc4b5227355860a7f1d15735788488f2ab10a7f0bd4288f52cf43ca127586d0d970f)))
(br 148
(br 117
(k 7 10 0x26a69a2f0d0992357f1310a146bf468bf4d8619264c91f2b10a4c9564fc4da71b1224c913468879fd8644d0f07591a6c7a842d14f589a357a44d0d43cd308f8ba1e89a356acb26a4d5222468da866f0eb354a8934290f1fea1c642ae6b133f86b93587c6413e85a28ab9ac4da6c1)
(br 141
(br 122
(k 6 9 0x659a68d1de4d9a755262132d33592d478d3235d20e946afcb751a0c34cb634d6a9f1a626cd35a844cdea311349932ef26d7e4c56e91)
(br 154
(k 7 11 0x3fd2655a448d0306325b5693a3c458dd3194891a750515b83aa458624448a8d0f1726096eaa24cc32dd5a850c22bc42ab49f2489f2b4b65183992f753c52d182bf4892d196559a6519461e95055bfe5632ca30ab39946b716e55b4e0e2fc55bfc5f93f5f43e26b5)
(br 162
(k 7 11 0x30c931a6498d3619bcb7146478c334cde9d09f24da65bad4918cb379267792324da63a42bd2646646994d9d41d586779a65b89f26436b048793e7796e610d36196e91378919b4911965b92324dd2614da5428d31489559c8bf255328d11a69986256d304f91b7996c668e46469bbe467f8af23457c6495a32d33bd261224c8a2932f2b1d0d6e85)
(k 7 11 0x6f05fa8c74a6cd3a39fe1228b286a35bc74a1a32851073bd2226c6f4a91941cef48c8c887c1d6f634288d1de28d1a3bcbf24cbad0d6e910779be8628c9b20ed3a39fe2448b28d6e950d336a1e34c9b4889b50cff2d9d63b5528e498cb09689a8d1a234936984fd1351afc930ee244e657d463fcb7435b8819462867328d6e0de8d69c1e5ab5))))
(br 129
(k 7 10 0x51cff1574320e74a3428cad9790f74a6c378933fd0a30456982650c139a469515e7fa16aa0e66f48c4593a2452a122c342ba68b1925611eb525642b0c95a64ab8389313f48b0c2ad2287ad5d21d4379ae95106852443598655c3d82d30ff4595654656a28ad1164da56d72452a26c8ca2687d6c50e8b2b428ad25b0f22626e871d4ad6ab7)
(k 7 11 0x11741d5f2b20f23042a8c9ca6d5f130ff50d9632e4635c77abe2709246264a33062e10a1bd3265885608855bd1626186558ef91c1d179688d0752269f60a148e93e2dcc16ba543a93eb584b4c5b9364d4b755841e3241cc177a4620f2d9acec7fa6a5bcad862473545c2d4959a96f0910a9ab048c90d9a88d4d6472d6589d8852d597471822728d2ad9735226609d24ae0e2d5972319695adda70f))))
(br 117
(br 101
(k 6 8 0x2541ce7ea518644d0d5e88f609d444d7a3c5829f0f243519528750ea52a3d824c50d1e27f838a161b435ec3c0f3197f875294691e61aad)
(k 7 10 0x7f89d0f27f13a3cc661ec3a1ab44ae86254a58c90f45d2b295a64aca523446a8d7e21475235731109acae1e8ba2645c6ba87133f875043a947595c3d1715652c4da61e249b5c4fa549b83c6870f9a943919d42c9ae4791345d37ab821e1e8f2061661e9d21eaba1a9632c1))
(br 129
(k 7 12 0x69b04b718622d6e55ab46092b5bb5c6188d6996e4465622260a64bd1318990f3fe56b74183fcf18cb0cb75684d93b26d325ec642885cc4532d32348ca4643cff95addae8517e579a650d5a4ac95b4c91c65820e69b9fe5164719748ad1eca2d0ca091ad304cabcaba2c6622751a64de320e6ab2b48ca564652b55b06864c498cae5e50c6bb4d2d23448eb6459360e65955c6622444399691074591c65d2a5)
(br 135
(br 101
(k 7 12 0x30c2dd3561cac0b778cc50d28c4c9ac8c30d2e07892d7a85294860e23fb0c8695663b189a9a4bd2648d5190d2ac4a8ea3c55a790ad25aa586c24254997891ec12d8691d49916ea512a429091e4eabd39d0c4c98229556d3)
(k 7 11 0x4bcb717a4696e4da76a31356096eab10da18ab8983caac2333548cb69d1de28b192ac77a329da1b06761fd4326ac108525aa5a1a6b112de56c316e21c8d08f60972992de4612344532b94d8a514ae91864c94ac19d86197311035a947547b041ac734c8c6b795823d4ac111a4aadd56d3))
(k 6 12 0x21b2b19651c8c5149ca8c49d5d5f13117658ab91aa389c241d6460ea4c81bd332f30497adca22ac918de9923475a1d162614a51623231ae0b35795c5e5a32ca3a722dcab6bc4e12d3)))))))
(br 78
(br 143
(br 85
(br 154
(k 6 8 0x46c87b0c0727f1d6bf38bcc88a7243cf335ce22547148a8c23a721ac5f4388d97c7110fa0c4d8ead26e46cf32f88dbfc3bc3ce246d2743e26c1)
(br 122
(k 6 9 0x1c43cce33d0eb43de69b0815198211b2d38d441ddd69b8eb43e26468e94453621f3d21e63ce52d38d0c5198279879d062327)
(k 7 13 0x1e70d26c9b8ad8993331d0f38d0c44e8660a2279c9c4454643d27798879aea30e2f33a4ad968ad21e759c44449338902a38ea54244fe1468dd24d63cc798f39e90f3ae3ac10c240a8c1d4fe993b8f34d951182519434fd514e5e6f12929ca348499428cf33f98663c343ad0f8c90f28cf346cf48d9e63ccc383cb4e2a5)))
(br 97
(k 7 10 0x31d371b41c47666638c78d91b475d6232713be1e8f11e4d84e63a6521e8bcb4fef314a2f52a4647f254ca0e277a942c69ac6cde954884d8bd479c5130de953be1e0ff510bfa0cd48992b2721eef79a8c9ca1a1dec1081968793a8ca7fb2883cb4879d74f09b879d7234a83a90e21de7411e651a361229b879bc6391e439e66aad)
(k 7 13 0x1270bd2e5e6eb26c29487cd626195d627c933cc4fbad72a312627d4628d5ac712713649c6df626de64749908ea94e6c114a25aa54dbcdd611a9127a32886a6b1b3ae6e2369aa44d747496bcce20653fc351d4d626a526a46d3e46d139c846c6de63adaef51ae79888bad1b4f9473cc49ceb48ce31d5ea5546bf)))
(br 153
(br 87
(br 105
(k 7 12 0x1eb1b2372b03da0cfa46cd71304ae5a8c9ac428859a9f636ef10607b55c3c8c9d488a0cfa4ad3926a1336946479a28992ae5b0f35c1c8d91b779390add154f96c3e0e294f551496c1c3a94a7ac46568f28a2ae5a8e8f52aca587906e9055c6513978a544c52c5dd22ae0ed7)
(br 119
(k 5 8 0x749ac419ec43d375265a515358cc6c1ac879eece0b5d14f695c3e0ec3146748831ec3aa4e36fb)
(k 7 12 0x1073ec84c4c46e5612b38aac9d8ea558792564ad5b2d31b0e0e2227b46c3cc1ca0a8c3e895c1ce220d46ab10755b5e2623aab23a569fc09e8355c6df7350445868f959ae2ac505393a4d66ba8e260ad41cbc8ea8df72727a4f51d4a91d4f47493d38a0d4a44cfb07152ba46b852aae1f0717a528fb3ac6e8a30c1d58655a262ae567dc6e6b19)))
(br 85
(br 107
(k 2 3 0x10f294ff)
(br 125
(k 5 7 0x49c976091b1ecf36397c17d2e11b1d3b856a731b15b1d63bfc445132be7fc76ca212c12b48e7f)
(br 137
(k 7 10 0x7d13e9ca1e31d06254a53bd0c698ada184b93f433a52a0b27731d4b1d0839d25f23a4fa1e77a58993a4a3232c12c87d3a44fa8d8f451fe849391829f88bd421ec727d461fc959411ed3e832721653e0f7431f61e7760817cfa35d9c31c7f3582ca8c553bd0d5b35)
(k 6 10 0x8d92788bd4e913e44488bccff2b1a643d4a21f4308712a5f1de1ed31064ac668a0fe87d0c88b4dea0d313969d6cfa5f1c48327e7f88787b0e6b07))))
(br 97
(k 7 9 0x56cac21ea33fc4c9fa1e4bc1c7988b0fa1ee867f31d5a15a43cfa870f3359fd46ef26e34d0f839de1fc88a1f3541c9ac644b51db28799abbd5a2370f0ca45d111a70f9ecac9a8f343e5b0721e4652b43e0e25a6579bbd4a8f)
(br 99
(k 6 9 0x7d89f899df654d4758eb046a3e86f37a88da4c4fa8e260f62369384bcdde28a99236889e67b28df6b9)
(k 7 12 0x1170d645c2479a26eb1de8ba0e29452c3e062944fa1f4513f358987f3bdf60517dbbc991de5153589a7d72a30d70ca594f844487cb4ca464ea9f4793721ed71ae43c1c294fe0ca830ba3d9dd3f1321eb1a4e6b83da7e26ef5188f2362363d9dc60a0e8620cf36b91b28679a370f47a7c3b8d641d1ea35e9072228da0e47cac1acefa191f1d047c465683bcc83b5c1fe26838931fc877791e6ba8d72d3)))))
(br 122
(k 6 9 0x55c1c28c57ba4f389c9c273135188d08363ae440aade7092261a6b92ac5cc5c5597f1379bac2f424d46bf30cab3286195669c1e5a2e479b1c799d61ac61122652265951afc4f9fe28c995faad1b1b)
(br 154
(br 85
(k 6 10 0xd327287b0c1ad4335e268690f44cf6f3079a367d21e958389f17e354e626a310f799272730f899198dab4958569ac8d9f60e2323f9f4879ae26c1)
(k 7 10 0xd49521e27e26d7232798eb1e627dd6a36b89369ae449de663ab4305d63ad1b798f344c24d2b1b51afc4e54669889a56779acd3226938dabc43cd69591e4348f2247d3d88f8d93712b0711926e1f1309cd2e1e79bbc3cc8abf51877a0486851a060f2d20e8dc655ac3))
(br 162
(br 140
(k 6 9 0x51c490bd24a3c57855926475fa648518655851b0cab249234c8af21ec342c1c3297e618652e5a60a2329bd462fc8355b045e95e20618e452f4758dbfd56e9)
(k 7 10 0xb979c5d0343c23c854d849a3da71b20687ba434c93bce2e2e4bf2bcff8d87488da8d82d33cc79b0e1eef2062fcab468f3256c37795b46cb9035e475b96abcab69c1c28c55bcc579863fd570f0bf7987f34d82ebb48f3304d30f35193260db430502e9a0851af451afc5fb0cab328b910a4cb1c4c982ab146bf1321d6f360b5d1b13))
(br 178
(k 7 11 0x12aa340ceb15ed30e941d0d3aaac8789cd0cf389879bbc77c3cada06a1c1e5a2063b7d21a1d2d3136699def33ae2e4ae0650c79a6c434d7569e72721293bbe2693146759e24e6268188f28ce93ce1e34cef41e5a1e69b15e83b4c69b5e1b23089a0eab30cfe779a6ff)
(k 7 10 0x12b3bc61c1d1323295879c5c4ede70f778c32bc5195e470ada19ae273d079ae5a675a270d06b9e7273ae2e20627e4f431e6d7898c11def3878ef127190d330cde79c1e5a46cf323679bbc78c4d073a41d693182c337c663a95)))))))
(br 73
(br 143
(br 117
(br 140
(k 6 9 0x46c4a8cb52b0429582ab09f6384a90a3ad8c488954f8eb55658a36bae41d43ab055646d86475355442548528cf4329d596ad)
(k 7 9 0x60ae4b50f347982ab14a3cc8f558cb5c8c144c65c355a7f04ab2d72568ad07986b2d6a9b1464457211eb5638a51fe86ab58628cc10ea56c6c569334fe3a6bc441dd4f89bcd572716a21a7fb2d5a2b43aa56b916a56bfe9a1638db2c65ad4a3948a313eb91115a90d5693f5cb2de61d4d7182ad1725abcc2b4c189a4423a776091b56bfd5735))
(br 141
(br 122
(k 6 9 0x31c2e6524c88d79a8c79ad41453e488919492b245320caa32b64aad419eb69179adc4091a4c82e6a2b5959517985c863cd50d38d4489973294886d17e9131c5cd54eaab)
(k 7 13 0x24411522245722456a568a2122cb31cb52b4ea2d49116a56bfe52504ada442831351afde60309e2a8a5656b512e23d6a639d429495519135abcc518811d56aad0be6598e30489ac62b9c57e32cbf31ca69155cd4a0a32122b712256a945f986639d5327989a84515b35a8ad44d8e2a52a2aaa822d4910e2f19a9d5570d))
(br 147
(k 7 13 0x122b70c13aa942dd1695ab41ae4a61260a8cd605acd5d24c8c7a6a8c2d6724e5ea3d532194c7a6add161d227d6ec74d94d1825296a3a93548ce4d721a5066a4a5355aab557131325694628d7e2b45c98c4892a7aa656e2b4294f560833916b55b91351ce556fb0949e28b5b89aa2d56172b712b9a81c8eb650eb4d7aaae22f3)
(br 132
(k 7 10 0x1465b8a356b0c15aab2de66518a52dd8f13146559332ad6efb0891d56a18e7152899d5425653630755cd353e2d45aa9697252a89dea30ab9eccd5a1119fad42542b4ca71a19dea3032913435a94ac70953f8ad0eab57785a9722aa755455a7f15a58572ef32cce3acb)
(k 6 10 0x10a3a8545465bce61a28c5455733048d0d466096f4b8ec4c52e3a254639d41d6961c4952d6a31d898ab2d4545474b0ab489321d56ac786b2c2dc8b0b5659fe1a2ae66f3)))))
(br 90
(br 137
(k 7 12 0x1d2c72fc7495aaf0f3639965f8e915b1b57cd42b5565797e2635115b09659fc799d228ce95588da8d7e3c47f97f1b65a3449cce8489f196bf8d8ad24ee957a6c46e5646de646e3a2727d3a4b6c245797e1f5ff1b1021f50a9c9d34520627cbf8d85d98c76c64351d9b85d11b4f9e656944748f33e884a7caf3595a69a689b17e8b13eaf14f79c247f93e57c6deab7)
(k 7 11 0x17e65c6c29665adc53d1ed3137277985597e65936f38b88f09b79afc26cff48b2e36f5047936b72b6063acd38b8bf15e9b34c4797e2dcd357c0c5b95e5f996ff8dcac2fc9b7984bde695a3c79a6da60a7a7ed34dbcdd622e918691a68179c2469bad970d))
(br 122
(k 7 10 0x48c69c9ceb0ab79865ae5d71717e5585599c5fa2d6e578ab75c4c5b996146b7798b71334fb2c69a6663946f35cc247987d2aa65489322451a09128d1abf558a31fe9911a20c55932cbaa97d0fa8d89a456e2655e5348492e4289f2145d0ba42d0d228d4b44d89128caf77855a45fe84d55731b)
(br 74
(br 132
(k 5 7 0x16e9abcc28d33658ad2b6a3798a1d5636ef28e799656b8ad788a346879c9c7b2366b13)
(br 137
(k 7 10 0xb92ac93a06b71033c56e3a4f35595a8b1de5b81ece651afc658a34fade8a156733ac5f9dea39ac6c27e4e8e846d6ef3a284fc6e6ac115a609ae7486badd2f1aee98192f788124c11829fa084193e858cd14183478ccd636af)
(k 7 10 0xeb1a6939d719065a145f997358c8a2adc5596e57cd65677c6c2dc69abe562dc2bd6e2dde60a278abd372b8e834ab48d91b57a0c5f9bc15f458d8af74a6e33032363ac7f2148e9e66ba8d72236bf5587f1966746d5a196ad145475966ba8d824bc4b5a681ba434e5677c6d5f17)))
(br 66
(k 7 12 0x23665884a2ecb46c86bcda623269b2cef1def351ae4479fe77a1232d1b13647c0e3211c7f9ac3c53228d944d9063fcd60ca28a331b3ed143fcef8dcd62642489c9e1ab70d34d91b7789b21a7527e264ac556571b30506af2061ad0d4d62626af310d44de6692064d626515b9132dc9b212ef6183f9de3fe6b091199ac6d96ad)
(br 58
(k 7 15 0x2367598ef31d63fb2c75b04698aaa4636244d37983fc2448c6d969b0555355fc6d96122f3236cb5c84ad13436822a303aa9e27f1d6819558da6cd32363ad0346d37194c91708f46aaa9ac6c23636e92369ac64468fe1fde63fcbf9ac4d82ab09b40cd32268c816e56b93beab1b4c89ac4c40d1b5cc6582af08b2be26869137887f2be063bd1945c659df090af77c6c619ae57c0eaa46e6aad)
(k 7 9 0x212465827d11351860c651b0f360c4d568d23611346d7e7d5190d07d60c4c5fc6d56910c12be2644cf332c44cfe81848af28c156ff8ca4636ad079c6e2644d1b778a3558cb1df1b2368688d27e274b12746e26f35b846aac759093f87f55b2ca2adc77891a2a8d724cc32ddf091866b8d75bc0c77c6d5a65)))))))
(br 81
(br 91
(k 7 10 0x10f24e78927a8a124252721a7a92b0f4d8b5424f145c4c8785a9417a92d4fd2b0f4d916f31e684beca0ac6426aa879294883b9df5b25a9aa55e61c4f524e9a913868657ad6c48cbc43e5a2466a95af85fd6c87a55871b)
(k 6 10 0x49de675b5c3cceb6b8ef16377a544acd5969f27243dd221d4ab526a4a9234c89c9d2b5212954693f13e86c6c4fc248e9ae9945c75a36f352afc3cd2a5049912d1963b170919687f32bcd4ac3))
(br 97
(k 5 7 0x953d61e991d6639364ccc73ac5b4581170d758ef87bccfea5)
(br 101
(k 7 10 0x10f3ad1b2368484ca561e3bc2d92b3512a9726619d094d6267f4fae4779363acc75fa941cc75bccaf9de533a51a43d1b21e8d4d887a3cef07563a369b52ad43ce6644d8e16b1d2669f8484acd63625cad92a9b132236954d9c61eb7)
(k 7 11 0x5e94a46d3331d32266489e25ac9c4ac6de6b70f35fbac1554cc6c74ad58e46ce905299d6a1730d75bcd7e0fb5ac242462679c9c0bd3199c4abcd6a48c6c28248c6c848918dcbe26c718e389ea19d1b4a8b19eb5b1e28d96346d2e9579c3d6e9b)))))))))))
(br 122
(br 88
(br 121
(br 117
(br 136
(k 7 12 0x1291432741c1753e8311b49d3e5063e9b14394a66145504f2b98fa3c25c7f20c4cce28fa1b0c2f87f15f3fcad064a53347b1c4389b266a94f88bd152708da2cf45151a274799383e8e23c8cb451a553334792b27f292bf3309ba386594c9cfecb09b9092129327338ab23f450aba4c9cf226c8f24e85a7e3620c93a8c4f9413fa6e7ed7)
(br 148
(k 6 9 0x8332d5123e968d79fa6c0fecb9faa42648596b1422d173f93e102498fe9f6585f28e499fc2ea7d8f130fe6283faacba156c5545030723e408831069f2e98e26c930832ea7daf0b)
(k 7 12 0x11f13e47b2c558c563c4c6389f6bc2c8394787d240e31f31c62936d732cf2544428bb2d4481e58b454b53226d0b5cc34a3a2e4d8ab22499629475488faae1e152c323eab8384ca6c8331c1fd361753ed785854c3447c3d973113a2e849c7c11acb2acff474c886a24b923e44d0fa3a66820999b9731f43c558fe54c1eb321)))
(br 75
(br 91
(k 6 10 0x11144c9f9df1b13647833d05df0f0fb3fc242425f86a0e3f9274251b4788f1ac9b87d1c9589fcae1a84a268391b2369da970977ca488a0e4464e26e1e4c6371f)
(br 107
(k 6 8 0xe28dc3455a1a4cd478d88307f26e7f25126ef94c244d89b9fa122529b23e9593eab9392713e8faa63711)
(k 7 10 0x87a343fa1e49df628f0f8391b2230f223278f9dc234be21347282a1a571193a3ca3a564350243d2723f1711f8dcae229b10f9290a21a8513384a1e8fa39291370f129448899fe1b094089fa1e8faa48fa7e23e1223e9b87d0e22c3049d1f119583bcbd0f8988f204a3a67117d92943c49c25dec7)))
(br 131
(k 6 9 0x242c30fe4a642b704a642ef61921558cb05daca2244612ab3fccc7d9565b8ef2b61fcb73bcd73f2b20cb11549df3384a8c28cd66189f658c50bd1ccee4943297a773fd1c98c45570f)
(br 68
(br 99
(k 7 11 0x659f677c85291967dc2487a5286dd487c942132743eca24d0a92cc4949251528328e1e1264a4bb75496135b045ca52d89a163ec94c4e3613e3bd465d22624e6b4c59649c4f195de93226938fb262ef8dade134d)
(k 7 11 0x5daca46678da6c48d1b868ef46d3d5948dd344194d77ca612a313f869330fe195dea3848a928c8f8d84d9fc8f87b0c89898a06160ef99a2c409fe1223e1ecb041a2e7e898a31fc23f3f94a630b9392725285a8e1223e94c844d88f3994d45ad44fa3e535294c5dea38d8b51955b1465d1214c61b6517286d061eb7))
(k 7 11 0xcb084aaccb3fccc889094455610949adc8492b88aac849734ae22cb3fc9c4f8ab45885a3eab156d728a6badce71b1360f31f5587f1029f0ef99a8e8f07f9387985aad970f1f643d964acfb0fe62a3cef5085bb2d3ec7136518ef21288c9c7784313177ccd3f0f6590946c27d064dc3c8d97d6f23)))))
(br 107
(br 117
(br 136
(k 7 11 0x4187953a1455936548f20a91e666ab2f891927494cce21e49f41891a5657e66791531b53a3c5092742c85c6d064cd1b0e75f2370b538509fc469cc47a1a8d9e53625c7319c85a5e9393159d4945e667955a6454e4e1570f4551f0fa419173fca6c6524a747c1fd2748d0653ca67e2a51510653ca453c7e36a3)
(k 6 11 0x43c5261e8aa8cb794e99a9a4f533aca5210b53d650a21a7dc8437a460f29f85cc44fca5325249ac7d154a5471b08fa48854187d20c7110699a3d561032915b5b48394cd54707))
(br 81
(k 7 12 0x53549888811f477a0e5223eb71528fd6455a3f3504c9f4835491a20d6f2983885092c2652810c64269a2353294c8c4290946cd44d8e2549321c4a746c452e20f3b0bb1710f41e768bcd498899cd4468bb171de6384d341de65a689994e41d35552ea0f2944c6c5363625e9fc6d2e13590c1ca6a6b1b1562ad1b4bc466650448e365bd3446d3f54c462afb)
(k 7 11 0x21f1b10f399094a5150e68957adc455275ba4c214548fe85c1c3ac44b757857add262dc478634b91557c6d36fb1338d90f0792a6231b4c899c6e2a0a4a3c7199c442d666445331b4b885abd0f0ce26294a64e612e399c6862a6672bd071b017e9292a3c889c52e264486b225e6a25e227157cce0eab)))
(br 135
(br 101
(br 68
(k 6 8 0x28c4d5466b1ee28e468f1212b697cc6b24f50952485cc66b1b1252153e5049da17594d546c71498a93d45642ff)
(br 117
(k 6 10 0x22a7f1eea18fe9b11aa704ca74792e64e56d3654893a8741286b0cd5113fa7c0c76191871ac87946d619a9170f2758884cc8ca98a9350739d9594d51131d0dee8f)
(k 7 12 0x13655cd44cc2c4d5113de562ae16831113fa36c313e49cef4783cc9c469330b222a955ccc13f338b97a4cd0b4c8a3a7cce26c2e53e8328c8c2ad36246ef47879a494925e99a476111f11548288f3650fe3c821a5a5d2747d4189d1e4eb410ea3e92742cf3114cc545394728b115484c9cd6e77889a7ca707f55cce6b07)))
(br 97
(br 136
(k 6 8 0x152eb115959d64ad3653c5c9592b41ef6106973ae86990a717e624ae2a20ca7286a4cae0e14f3550dd6ab)
(k 7 11 0x44c4c51595a269908f359233fc91a2a8f9587fa6a8f4c51555825e468f246a34dc948483ad1f43ac88329c53a8c47e6275a3e6b1b0834c9362662a4ec494e63f94f2b26c4794e8fc6d124ac8d84ccb6568f2569b4badc4eceb28662aaeca2633b1df33030a0e367588d55d1eb24ac4b91e41838aa4bd18d4f1b07953bac3c94614f0938aae6b07))
(k 7 11 0x11548e26992365c889398b915e39a244cc5477a5e26b73ac848bd91a6a25c4ca2682143a0cb5099d8ef29ca19de9aa242bdde88a6b3320e98a6a88c7e360c7929354c63689859d6a311b054c4637334c9112668f28c9a933134b849d3285c95118a9130834c91f1b11f4794f11759314bc24313b2d1c4c6875922a98c4420d5e75a268f888a127199cd60eab)))
(br 79
(br 101
(br 117
(k 7 10 0x5c92726c7f949743fa52852521fca91e68e9903ed34850de504f299a29414b6e24b5351332925a99a6a0cb4794d8494d34ff1308319652548812e66b0713a2e469a085ca747f10647aa4ca46d3348c8acac18ebe4cd1cf311)
(br 99
(k 6 10 0x1533342c94899d35178491b4252d4ce262633385a2420cea109aa9754d23689add0b3e8835491320c54ccd1315)
(k 7 11 0x10aa39274512648d07a3c849189ac8e424548489986a232344e4e2528aa0f4526251e461ff4783c8636222a920eef99a2c4456324c98d4d132167f8b92062689938a3a231510e9d93b77c1e667f0b24c89fa9f0b15632c9cef3e8b1cb44191526a77ccc46e530b3ed549d90b9fa664846a65839330d7131730b20c838548ff29848ef2a62a17d24ea254ca5098599512a3)))
(br 117
(k 5 8 0x1068f1474caac1532b478a726c93a368328c8fa3d57111474453307)
(br 85
(k 6 8 0x12728c8a9470b0a34ba2b1101e6229928e622d488aa43fe5288a64a38ac6c5184461690a64a399890a649aa8e3707)
(k 7 10 0x14f1b26231e122d42d4c7a6a365194adc1fe168d85c9d4991ee4851622b2157c4cb55ba6c838929ad090d62de7715b8889a3e8398c41aa444bbc454ee4188ac4cef09fca6b707b891f3bc94929ada3f07aaade363bc32a0c9495e2527d20e2b070d66385c975061071b2528ac1d2518e20d6f4d32a2616a3))))
(br 149
(br 101
(k 7 11 0x9918f0b445232421f6264c498bde16890a78dc1c1de9998a9211b54a4e8f4c6220837badc5acfc5496f2f16e2d5528f07d498a924c995ba227f3be5315094c3453c467e222879791341c3291a83973113f8ba8794cabf0d06527a8d9083fa34795cc451eeb)
(br 91
(k 7 9 0x2bd3f8aca43fa6446dde4b48aa47212d55e3dcab96aaf85a6c918972228aabd36498c7242222a98aabc4b98e57c6c86a2af741bec639119f8af839074452e07594a5c948feaf152c78a9110e72913288a532112941b1e36c3)
(br 131
(k 7 11 0x4cd0b152858fe831fe4855e2a2ff054c4521388754cabe660ce8f12e33bfc62952124b5484e22a532af8daac52447ca63623c8b2227fa5c9a8492149994a22af99877a2c919fe23622970549de992aeb28889994abe422049fc448fa5ca72522528d316b229e6a88a3dd6c3)
(k 7 10 0x4fcaf454f73ac94a16619155591f251064995e31441d647fca58621b3129294c5449886d652961bad1e2634d1213ae1a7fd64498ab7fca5331b1292a55e938c72d63631c194b554aac62b0c5087961890a8556998a890a2a9998efb14e0eb3347aac638851c48d90b0d2e24c831062e48349a3c4a50611a8307f41d0d3247b0dd711))))
(br 163
(br 65
(br 117
(k 5 6 0x539331b1321fd563ed8f110fe4bc54cfd870727e45845c5431917113f9154458ecb)
(br 101
(k 6 10 0x8aa0f4520f210778aa7e7323611193c8d1b9088aa3cef99a2c42d122dc8f5162af72224c4f785a0e1f7271f6f71f6859df338a9fc88877a744eaa62ac7)
(k 7 12 0x89a2cfb1138aaac425863de2685c947d92342d131155598efb2f8fb4bc444b8ff4c8974795612962b0c54a868f578fb23d8f1b013cff3bc849de8f99a2c0c7333bca945abc57847c24e246921265531b618ff23c90871849fc1c666af07157c6d57071de4554157863c4cf70c72f82fc4d3741d5f1b618ef1fe1621a2630d7b9fc8891b4bb1df6b7)))
(br 101
(k 6 8 0x22c98bdc41e5288c6c338892668f399334588f6387330c22c9b94c4c549df333fc544fc7f4d846ce73f22c899fd4eeb)
(k 7 10 0x47b1ceb23625c94d144b95f215ba6c456364452125f1522b1b0a788bad32226af2270915f2124223e13331fe5794347c6c264be53bae0eab22a3dc4a69b1525e1fcc7a6c256e48426663a3e9b0911f5384ca2627298d90922b331338487729c8f94c6c99a265163611e57ccd1b55c8411b3f53bae0ec3)))
(br 131
(k 6 10 0x99c8c264fb1feab15228dde3fb2e672126628d336585bcedf62672985c5422d9611e7fca47fccd86242ff5593316e54beca9aad5e23c25bbcaf51c6c90a2a858258ab2ed665246c3188545ca66aeb)
(k 7 12 0x115057c55093de4626e63c55f629a94bdc5cc9c77c5616b712727f237584c66a2acc72269b2726723848194ff4c4ff27262f78585d27685adc4cbfc1749945c8c549234ce536113a548f794cbc23e124cd2349e929f88f31ddf4d8ab2c4c47da5ceb0fb4269a94c551e05bc5533a6c2428d970b9fa5e2174321285cdc534bd9193355cbd9abed5e12365ca5157f90b2528590b98884d35298ab2ddf1b))))))))
(br 94
(br 123
(br 101
(k 6 11 0x9710b5654187875c4e5284894a82eb86a6c28f2948869a3d1221f330ff134bad44892b1299f90943d134344d364ac87d0cd329e87c4d2eb71358d9353fe264365624ae91330d11e86cd61ea7)
(k 7 14 0x122b709f4c94326aa6c4dd21232344c8aa471b246e95f827d3f85d0c2ce84ae422d7e4fa57293c617232523a68a2bc45d16729588b184b54f91f116bf4885c9e3234d4869734187c4d6e9b13e45672eb11346cc1136679c847e6aa726e1ec313e8792b27e2a1134b91e4550f4d8eb47c9b23d3f254c889a5c9a8ff4d51f3b884a2b3b22b2b47a7d821123ea7c23f2b4c9ac4589fa191595a3d6ed3))
(br 83
(br 117
(k 6 8 0xcb21e4a60e8d10d43d969b08fc3d8224b0f65895a7e46ca4619471f83cd4418831298db5d32518a3a469ace5830b)
(br 135
(k 7 12 0x2dce913547c3bc46d656e9acf636a31365b8c19a8e9304b74d626ab1fe265362568dc94a30791a47147a3f070a199a3ec19a847c944ad1e78b048488f9aa2b0777b0c4fd3148d154d8735b8c1183339ab2c4c5d260931658c10f1749318da6c46e62cb28851cd62f0b)
(br 141
(k 7 12 0xe92661d2ff2fe264b8e6ab25e4797e7f92e304952165b9fe8939b2c4b93623ca3ba51ac30bf7485f9fe8b558112e94b93360cd58628450a6494a1a85a2b5551a0c18223597352dc44a6c99c2d169f1de5796a16f1525d56d7)
(k 6 11 0x4d646cb226304831832b6191348d96971d23bd1322b2b61abca309ab044e51ae95589aabc455de9aa12c13a4304e989a0e4d4ef84a0d862344fa2684cd5960f683ba47f8fec126acb28e1733))))
(br 78
(br 138
(k 7 12 0x13241ccb3cd243068e4cdaf09156619a6658ef4ed0b48d463c86bc2cd30ffaab2ca228d43390ff48c619a651a867284dc448d4648cff65869c1c26e6e42d2377906a324e779a642e467fb2eaa1a68f246418d32fd239ca8d43290d34c89921642e4739518c30d7b7b4d8234c9b0fb9390f69a17471f6359a628c9b85c8d9741)
(br 148
(br 117
(k 6 8 0x44cc335c0b28389a16bf0ee5f91342d064948dc4cbf4fa8c5593e2fcc334d325549f51c1c3f83d8d63fd0d3e26b5583849d3f5b24e839fe1acb)
(k 7 10 0xaf30cd323684b2c618859a69f6590b3dcfc5598644c7fc6da612c814351365a5c06b69a3e367489b3bd4624e8b07b4fb4ca30f634d3e77a5d972307b9988d1ee360d7332ab1b6593311f1b2368d3bd862350b0cb90a660eecb21657a0cef8dd5450cefac93f4ce6a4d50b3be47395194304d546599c932f10de4b91e1ec8f578af6bc6da707))
(br 133
(k 6 10 0xe91075ccd4749d74111b83ce41564fbccd7759698791b2470f748cb2bc20d5651b05072e235caf87c8e73251824fc5599651b0465947239c8518a3b8c8e4a11291b2c27d966bb066b09)
(br 143
(k 7 9 0x26aa38384dbcc3fa8c90a65d6bf04d9df0f479821d70f51b0c7592512a38d0c46e73358387f2121c6b23a6829a9dd82ab13548e1e48d3583875c3e82156c11724cbad13182ff26b079089c97238bcc83a3c75a8e1ad3)
(k 7 11 0x1391359cc1c9ca6b130ff48c20eab508ab6bcd6722ac839434ad1e1eddec30ab2bc9a9ee72d30b274b2eb30f0d37f8ff4d4a0a6aeb8987f4bcf31d63ccd7acb4c27caf449733583c847792f45c619970f35d02182c324af3a3a4613d8ba4af308f619468d186495e665bbeb21fd0f35c2accb878ab32cbf799af25057c6e0e2fccb35e473911e778831aca155845d1b2d946ef1e27f6588b6bb066b09)))))
(br 133
(br 63
(br 91
(k 6 9 0x55a0c55bcc98982a324e34c26507279887b41c5f94bc498c3c9892a1dc79afc83518f14fc245193222434d96992189f35e1315)
(k 7 12 0x1e665a6caf1963ad3179aac26ccb879e6a322a146e9988cb3a6537d0f335ccb4d8eb182d321a24f3178972cb4f874a6d5e050bae7274c943c90f74cc460c2441939839971555d1c4d83c582d303dccd075c93334de2cb4f8f332c879ec9cbac759a70710650b05560f14dba4c1578e94e42353f2912a5089cca51b7951cd483874893a8672c15590f49c8d24e8aa7d96ff))
(k 7 13 0xef399161159c9d27387adc878749e52a4d4ff2dd1a2fd162e422d7f3919634d6f2948aac4d5d60e64e5565ccd5e61298d9a65ca459613941c3c78972915b898c3dd21d284a55829f0273234549cc3d029b2556e60abc43dae3ac2e4ff87b2c304ca32dfed34f89b0ef17227292c2515a9c3d367313e8b13ed35b84f8d74cb4c282835b90946dd2106b7b4892ba4b946e1e4dd1b5aa6d5e89))
(br 138
(br 63
(k 7 10 0xcb3bc83a5ed314621ea375855b04a361895a1f2f25684a530769a04559d6264c161843e4a8f156c108f5795707698d327c44e4e69aad97470ab618c127655a3c4e5570769848aac69a7d96ff17e3e95643d094ad5311684c4d960d74ad1e812544fa2432d3e41a65a6b7)
(k 7 10 0xff4fb2c2648f5789f65bbc4c8d72be3628eb565a6c43cd74790f23cff6588726c970ce6b92b43e4a4ac9b77a3d4223c4acce87a655e1828d996ff1163ca3d3ed321a3e90f2891b2bd0f5a84ca2c89906972463fd4141abdf609f7fa2c4c9cc919238da5d9613e4a52f2115f0f2d5a6b7))
(k 6 9 0x3cc272eb2b31b79a6c49d1b7992712e7dc24909595ac6c19de6566370f4dadc479824c835e4287a656e23ceb1d6488f31b22d3e43c87a640cf415c95b2e61af34db4c34d1b3ade63061ec3))))))
(br 136
(br 98
(br 76
(br 80
(k 6 10 0x19c799fc8993e6ba2c1066b8c14fc6c41c3ce60ab330c12ec8516107b2954feab11b1fd5625d864ac39c6c42d1b39a7c10b1b39b5da6a7)
(k 7 11 0x7ba1ec30ee4ad064db4c87898a0deeb710f3dd864ac4c4e69f0e6d769a9c257216984193e799fcd3998799fe4e4ad3187aac4ad864ac9f0e6d71d5a648479c9ca384d906fb30e72f71870f5b92b22b3307590b4c8a8f36092f2710b34e2a4b8d33cd830f55d0461897698799870f3dc7f1ee8d9cc8b186975b88da1f311a634e1f071398d85927e422b71b87a5d568d))
(br 84
(k 7 10 0x10f46c195133d87b47b4c698c78da4c1ae8b9991f35c47cada609fb4b064e23c41b061e304419af158daac8d87f95a1e79b0c918f631de608b32b0420e6e196267b6981ec8db05164b9946087b4d91613693c4cd34bda5561f6699ecc1063bced327079d3479d14c732c6d2675)
(br 116
(k 6 9 0x2ac8113626de627e423ce1e7b89f43d4e095a1ed383c85568d0854f86995642a7cd21a68da7c26ca72ada70f24e8dbcd1ab5)
(br 52
(k 6 7 0x8dbcc46de6214899eda6b5129698c323641d1ed346a9c4f91a60aac83ad229cab4791b3dcf646d82a1)
(k 7 11 0x4d93a55a3455ad491a0e41de63d87b90a8435c9325d6a35c5fbccc311e3cd0646d1540aad420931e65952e34cf347aad02b51e63cd2620c8d9ed560c6c33cc3d8ba8a90f83aad02a19c92407183982ab4e8d33cc3d8f35fb0c242af22c7f1b4f622c8360aad4226cc31ecf30f722c9731d36b701ee73134b88b43c1fe72d383aad1a59)))))
(br 78
(br 70
(br 95
(k 6 10 0x267393cc99a8e79c84a307f999470714e1728513e419835ca5253b2c33a668e2cb2915b5ccf499a36abcd4a1a668fd15e6eb)
(k 7 12 0x4bb2c20d1e1e68f65bac389963cdd6ab1f67988327c499072b11ef3758f323e479d6a728a3cd2390a1e47c47cad0f3cdd69b6990f10f999a64cde64cd0fada5c9089f9989f87c8d071673ecbe5161e3f899bcd2b47832a2e79a57334fbad96b90eb0f6a13ed061a625e6687c1ceb55875a0d4ec3))
(br 76
(k 7 11 0x196c13ac65c9c454eb5f8a760c2c4f8c14183ad4eb92bcead3156116bf338859e6ab32cd34f8cb34ca72ad0620c49d0f3ad06ab2bc559064f9e6bf1a641a9ed2511a6548f70ea45672799fc4f90679bad7e14e7527d5e79)
(br 58
(br 85
(k 6 11 0x4ccf679838ccd9769236859a60af99bed0b34cf64cc4990649e66c734d9715020ce33334d0b57c1c79894bcd7eeb1332c9270ca7f26b0b8487720c7da668595d8f99552c1)
(k 7 13 0x799d63ad064d9153ad96c718e6984cd1ed3918cb34d820fe47b2c4ad1e8fb1dd6b911e34c7daa4f6af18e2e4bf79847ae420c8f5c88b20d52bf75843cc785ae422b451fe4e8da1e4558e2d3297588b1f43dd0e66a96588faa441abda69f))
(br 46
(k 7 14 0x8aabc304eb5c885c8c74c555e830d3ad97e2e582f30ebad8d35786594620dd75b0cb1e5d67f5c8592e5829f09b1e459878f7164839c8539370f8b93379b0c4a4e91f749a394987a563ed0b34e72216af083578fe146578fe839c8af959e73334ca193969c3e0e12742cca50c242867259608a4a6a4fa1e49d332668fcd5e6794a5d6ab)
(k 6 10 0xeb7993ebf1067d9a64d8c33ec94b4d0b9f89b1a64d9eca39184d666c342cd3838671264d9a67b142a38aabc6598207b9accc1ee6a69a3f0f83879758e92932b0d374c3c9f4e62aab)))))
(br 83
(br 58
(br 105
(k 6 9 0xa09b446d26af047cca9320e8b1ae8d5baa411eeb3c847a3e6b92b29aa2c7dd6794c88b24c8d88b32b5d52c116e43d0d47c8f9188f83849c7c8f6088fa4c9923e8d23dd6b9)
(k 7 11 0x2424cabd1b17e5b972f711b3dd0f5b97e1fd0f5c898bdc3da373349c2c998793061e2644ba3636ab2365b8b74c8f7089da5ee87add5210f46d330b2a582cb08d136859e4869fd3246d1f435521570b11fa38938daa5822ac47a3572eb))
(br 107
(k 7 11 0x1320f6b7469571b2662ae1e2349908b5aaae370b0855a88523c85a36c124cab508c110645add522ac2ae7a94c6c16b292ae36b7468559830f15e0a9a7e573ccf5831b4cb4c23ea346a1623cab11e5588f94a35a60e647da685a6582eb)
(br 79
(k 7 11 0x5c85abdd1b1833349c2c426161ecc187885a84952648d8daac99a361fe1ecb0f25097218242c2cd21eccb23d522a45597239c2d321569923ccb46bac4c88d0e686a52535298d86975a14b71568d8799592b75a3d6a0ca46cab2ea84851d68d9561cceb47a6582d3)
(k 7 11 0x284a98bb0c50aac5588745cab9e8d32dcc330a346089ea530d548ab26a23c5d69b0d422dc9b09b8d9d75f21e8d8f643d1b6090d4fdd70b21e4d8b930616272879e461a86362533f7588dcc4a10ba8f95b4d321d247aa44594641da67ba3675ca51a83))))
(br 123
(br 79
(k 7 10 0xb65ac8c48cc1898c70a23dad4c15f82d4f6af1725a90f4cadc50cf6c74dc2c4d97223d5216a7b304990631cebe1527b948692a6e26118210d899ed52755fbac4191e0fe8323d6e1dc9b0eb30a3d6ad3)
(br 135
(k 5 7 0xd330c31d6e246b9699869b0ea5a847a355226c6317223497549d4318759fa656ecb)
(br 156
(k 7 11 0x23417e7d9374127e3fa3532b71861fd32a118e32c18efb46b0cfea91422a51a30c54afc48d15a091ab74ca0c918991a68d7586990d859537d9961973f19669d4d1a995b84dae454c8b7d88b4da655e106bf15e6588321a98b2d8e930659f683b4adc5f8fb5b85c9fceb106c765a355275)
(k 7 13 0x18ea911b85abc534499972954b0c4a894da552b714231c65ca5528d0619fd525c8a091b452164bdf67f5ba64919d60ff49972cb04fd154ccfe37b2d26c70eb46afd521527b0794ca6d5e34cb48b498e8354bec31c93a536954b2c899692482e6128d5a4da63a6d6e75))))
(br 73
(br 138
(br 107
(k 5 6 0x216af246b710b5fa8434d6e2167d86569adceaa9)
(k 7 12 0x204a904db4e6ea10a9bed5e47cfb5b8ab2bcba9908b1e556578791a68590b7dabc7da1669add3226c5bbec7d90b3a4fba3b2d527516e42d5e2dd3231d422168dcdc479d2cb2369fbed528313231c3ca65561e44d92a26cea995794246c1b55e9b32c8f31c479563298e8311f5b88dbed5e32d8e755489532c205a68f26ca95acac15e5198f0b46d6e508eb1362057f0b11ed35a841936659d5529f))
(br 148
(br 117
(k 6 8 0x32e3661aa411e8fa3672549392a52b1531f69ae423de61dc9b2368f638f36589fbcc4d91f2b32da6b5)
(br 141
(k 6 9 0x579215b87b25d1f5c8659d552651460e72325d7244c2dcef1f262cb26291a3d528d18e13651bcd7ea113fa1a3e1a75b23e34cbe47d365623446d142892b34d353e4fd1323d1f2fde6b5)
(br 132
(k 6 10 0x5b8f71323ed308f18eb94696a44c8350ce43d8af28cb72662fe7e7b8591f6984092eb965a7c1ee16d716e6992e28cc7a78a5a8cc75f8d718e51afc54b2e7ef3)
(k 7 10 0x2bccb3cc5ab4c2dcd7859a60d726d6e26d6b3f799b42fd161966bcfda61524cda4b557c8c7988b2be266b832aa4b92d5969705496e8b2be264188d1f59613631cb734e56f325611a9779b2e7e32c35ccb9f99c5fa2c254b54dabc6bb4e4721))))
(br 133
(k 7 12 0x2a4264feb72bc4f8ea143372e6726bc8c262cb5496a2721d662a91fe47c75a0a656e1361ad6e7535d5e6d2723cc831d55632dfe5cb045598e2bd0627b371823dae4c718d3e2fcb72bcab6b8c73045598f314fde62dcaf182ab2e4c73ac242f9362359615f334186396a2d67b4d2466098d3e1831f2fde617e57ccc3db1ceb1b16a5c80ef3979c7d56639aeeb)
(br 58
(k 5 7 0x2a582ab0da6086991b4a9b5524cadc34d8246cc107947b1c4db4dd6b9)
(k 7 10 0xb709b26572d30b9939318daac608995c8eb638afa347da3669a656e4acd3172971a6c111a4c97256cb969bad57391d634ca21a6ebaf8eb8ba7c8d8a926c3bae5d62a58246d7e27e459832713f468b59586132c6d6e264479362f92575ad446c8dcdceec10469ad2e60846d945a8ab46cf5d6b969bcc30460c9de62643e942c1699d6d7)))))
(br 133
(br 58
(br 85
(k 7 12 0x5066687b044fbac1d67b418772261c666bf07f3896e4c58275a0d1632c879ec3d9971511b3dbad36a90af1e43cc3c458f2ebb48e90bf45a3657aa4798a91513e879ee12951678a9d6131799fc4dabc4551b99841cc53975afcf2990c716e65c3e62838992e5694e5d68d)
(k 7 12 0xa1c3cbf1d6c700f68da35d6831d68b5f936a9032bad7e6387931c638c13fb2d729f0f61fd0621e8db2c87b4c8d93d879a6834683fa0d1634d070fe87a0d3e106458c169c9c959ae659070f08b34cda8da1e8d4c836a2c2e4e70f12ac74dadc848a945932265a618e5c9ec84972b722a2e61e43d1b3ca6536af))
(br 138
(k 6 9 0x9515234e6e2a495399fe6389b13651a55029f13e4d8cb20d524dc639372b20d42ab12b578bf5089ca8c95b4cce282b7256ab41855c1c9b32d3e99)
(k 7 11 0x4d9324fb2ca33cc578a35b86720cf35588f996a31375bbce7e6d0b9518f327d963cd4d4d49593e799076555b045596e2ac559468d368c735c9f4a458d334fcc42fde73f3d8409729f2ad830923e17c9b20ccb9888335c2e53ecb10665aad830f18e28c4c539869391e73f94a657e27d723cc79ccd0f0a140889c9d1f4a53246ce556eb)))
(k 7 12 0x1564f9333aaa41e49b49d565ba645f92b57811747999d451e66830579d5532b55895264a347d2b5bbec20d7e20c990833caa556eb13243d1f106fb0f232cad52c308f559364f89ba56ab5090f1565b95b57c1c5b87527d571f11e47d6e19c8f32c9b55cad32d3)))))))
(br 76
(br 148
(br 91
(br 138
(k 7 10 0x42c77c6cd3244859a63be36830d346cea932564d90b7799c3dd963fda61d48314ed31a64bb2e461ee9115e7b9a64dd4f3bd47398589719c911ee8318abf1461d9f6274111b44cee9591b0cb46eab274187312e3fb2c53b4d3e5129e9b9de0faa38985b20e85a267f0fa176aaa3418cb34c659fca34f8a59f4898f71fd963be1651975232d)
(br 131
(k 5 7 0x30e566590b78cfc2e656538a742de227f0b96b4c28d122ad8a122d313141a8d4f1b)
(br 133
(k 7 11 0x8310629d3e5b0fe13f419e6659fe4e27e918d84fa57311973f7b97c4e6a6127393ce7e29c7994649bbc8d8d93927f2b7b8ef29c49cfc498ef4fd3653a45e26d0d7398af22c931e66bb4cda10620deecb34cfe0ef7993e8d20d4689)
(k 7 10 0xda90a248f9de971966bc8c126f39f92b3cccb35e469384ad2ecb7bc34958a3116959967f9c869bc428d3645c9c369471bad86b2428b08ba58cb22e4e28d39536369324e2ae36c509165bdd2e24c24de2a32bcd30af49c9c958832fd161224fd9d2b4dbde4713))))
(br 87
(k 7 12 0x8ac2c455dec32167ba6c5c8b989a16d3055a747f1369389851a74938d88389ba9a7e2247f77a8e1646c8d9a6b99599c34d4e4d88ac4c8ab4e822371342c69c1de2751338587f899073bd4646da622b130ff0b4da7c34e0e2671b49e16d7)
(br 95
(br 117
(k 7 11 0x1b89e19d3a50cfe1bd5207fa9aaca762c1ca18a7276461fd023dca715645a768e18c339575328e8b62c4c29d3654889b2d073ccfe54c9fa5af362c344e51ba98f39f835ce44f9ef534fcba07f22c6755d4cb913aa31e3594092546e470b)
(k 7 10 0x32c32d074ec4c409270b11565c9c8a862cce0e49e2641e168b2468987b48e16216f183886943131270b14e4ec8e2aa30c32ad8a2ad3a226c51534fe670b4587786746c1c48d06a71e69351c6c123488fe9b8584563739618a91ec54c5596f7))
(br 92
(k 7 10 0x4b4fe4b54e4350b49bac3ad2626d4f1b11396a361231b8587f246a325c27c7f8987f86bad3a07f86badeecb13aaa87f272a32ac3bd679ca569711f75a9e262ce9f83aceef38fa8c8da9e162244b91e9d29e0ed3)
(k 7 11 0x26ceb34c48ceb42c48c1da6a70f399a4e45429ce6899ae7fc1da612f130a744d3e8fc1cb3846a5e5690bfe362a7072a713107a39d48309997e0ed712f47cee41ca9c4cfe25b0d47bcdd6ab11a1d4839188349847c1c4e58a81558eb152779a7231a69323691a0d4e1ee8d13a4ccd346d8aab27e7ba363dd1b41a9dfec3)))))
(br 166
(br 138
(br 156
(k 7 11 0x48cb71860ff0b3ed5e42c8fb4d6f3718629da63ed5e30c96bec2e8ead35ba3c28d8229ca961854942519f7235f8a35786d0832ea8c1f5472d5bc6ca390b4981dcba3e99c83236a09d56eab08dafcaf85857b0dde5048dd548dbed1f5b8830891fcfa6703fd551f5b8ef579d5a6ff)
(k 7 10 0xb715f0b1f68f216ab1563a8eb1fca32e8ab12eb7488ab196ff0d342ce647add3f410d36086720d864acfb5792b34d6e32ca72567dabc95a464ada620cf74b5f6b7478489064fcb6363154712b8ba4c89a3695add561a69f28e34d3e7912720e65b4c8637d55ff49))
(br 133
(k 7 11 0x959af271eee916e47e3627d722bc51adde21d71b1265baad8b2d1d67b8a7146c11063ae4649946bf146af0ea51ade360d73b906eb2574727a1ae41bad8a3aa4c0913ad4d2b93a36b755841a8c3aa9c22e9127c7251ceabf09f51abc29c833bd468d83acdccb93adde331)
(k 6 8 0x1a70726696c4c2e451ade5a16e69c1e631f22e3fc95a82b90af95bc427d5e1fd6f2d89bdc34d4e778a73be36186698b755c1c46d6e55c4e5ac5)))
(br 138
(br 91
(k 7 11 0x11f3bc9b0ef26e9b8584d8d6a31a677898a31dc8b15f537dce426cab89853a8cab26e869569b8587f116f77d8a9a267f12e7ba4d969107f3dd9632e461367d21e7bc344db162618a989753f1ef0d3be1610249d3b47bddf6830811ccd6204734d8730de39a8e1623e7f0e6a76988b25c899fd969f12349c8648d274b8459eecbab8c348c93a1f1311e8fb4e5e1a689a475321e47da677045c8d5e7bbee7275)
(br 101
(k 5 7 0x3e89f20cba9d10b4eafc4fa1e28d7e073499d5a6a728e7f89120d261367f09b3fa4cff859a6ab)
(k 7 13 0xef226a7a6e99c2c9321677dac77c8c77b0c26681858ef91afc41a1e44d0b1234da7d5e42c559469111e8314675a7d7f2509b1a675618a33ad7e136d3579273143ab4d572f1f60ba4fc4d5613e879f6ab628879fec37788b13755cea4fa1eaf24e99a1e51cffabaac87877974559ca8e1623c6b42c3a93e29e1eab226778774f889a168141a8da6c1)))
(br 133
(k 7 10 0x24f3721e2dc3ab2e4eab1561fca321eaf748ab6592743d6ef114648d5e15e4fd6f2b7b8f375c34272959aec1172eb938b70b92ad833d1727fa245c95635d5e9d87c94269124e8892764628c6bbad263c4ab4f4558c15bb148a14e4197278b046b9d61726b29c8360a7453972106459fca35b89b3bcfb27cd757a24bb2d)
(br 134
(k 6 10 0x43cb727e30c9fade1e75c7c5f95e2fcaf30d3632cfb04fa1e8996c4c5a5f61d5972b5bbdc12b61a267dadd2e3cc5bb0c4baae1e16efb0b79cb0dee25a8faadd6c5)
(br 135
(k 7 11 0x35e4660b4c4c5a648cef0ab60adc9886f6088f2e47591b4e7aa70a726d721133ccfe29da6c1558ab1d58627695956d31862b66b69936895bc7c136b9659860eb47b0453936b96988911f35936c32563fc5caa72b35b4c9692b98b2d6ef7047b05a675898936f312ec35b92d017c8a8196b04a394796bac4b82ecbc8bbccf234cf360cc556c5)
(k 7 10 0x4fbdcc50d349ceb8f8830a74ea44699d69f7b82752295ccc699d62ac55bade71f1a6578cb5c8971064fa256ef713a5b8d325ceb55b165a13e578d31829da38af3bd267fccc5596e2bb39156f360869ce4f375c7c34ceb5396e28e8fb04eb55b164313)))))))
(br 70
(br 148
(br 131
(br 117
(k 6 9 0xc31531473f272429d57f0b1565c88151c42c84abcd44294665cfd7e9d09ba26a15f844cb33935c9a9022e93520672f355b149f8ba20d3e27cde1067b0c335b2e8e28c4193e95a3ccb11e62cde6aa7)
(k 7 13 0x2dccb14e1529d45b0c5f822cb2c518ae91d30b3cd5609723d8aab29d8617ea717253a5c5f9fd97330558596593b2ae12bf4e94e85a8c5b8e925d4e19d3a11e3dab73313e4ba9c4fc4d8a2742d49135a9d9611355b1455a74549d2a7618c306b4f9aeb716335d7e9d17e48a9d471b16e46d4613f8da5ab7858b94e899ab69b92b89aad8a46c512a42158623ce95ba0c96a454ed3))
(br 133
(br 91
(br 159
(k 6 9 0x214e910298865cc5236310a34c9ba69d32b18e3f87328662b1d362d477b1c7f1b5261ada629c8351ce43f8c71fca34484dd34daf3)
(k 7 11 0x1fc0da3fccf39499e6c716ad313e77a8c699534ad6a34cfe1de4fa4c4acce39a6d8e27cef5192b0d77fc6cab98e51bbcf74d04f9e64ddaed384895d454b7b8bf122255e634daf1f2de28cf3a5bbe36244e9091b09d22f26d31c3f98e5fa6d4e4f311365f8bf3fc48bbe362869f2fc789675fa6dee35c9f29da62fc9f3bd4723))
(k 7 10 0x23ea71725a8c74d85320dd6bf2365a87b46d562469f88333c6c3d8b54dbdd7ee91a644c19d52ef63863cc429e5d4994f18b1f9abad561de7b46c558ab3db1c5c9521fc9d4083f93aab2a66aeb5fbcc638f309379cfd2307f4fde68d9ec23e9fa9e3679a72eb5fa8c55952918d313954bdcf628c9f0a22cce42d8f327d8e3fae49fa5679ad512cb))
(br 137
(br 117
(k 5 7 0x31ca70f6bf17ea316a5488fa4c3fb155613654d56c55fbcc27d722d4fa13abf27e86cb)
(br 145
(k 6 8 0x32cf33a50908b5b85ca7cbf65c9c0b54fa6d6ef714e65865a7ca75bb4c2dccb2fd264e841ce54ea3)
(br 75
(k 7 14 0xa714ea309ace41fe5978d3556e926aa38911729f49828635214c759e8e959fc6f27ed2cb0ab2e53a24ecb0d6c749bcc619367991b23665a24849f45c9ad2659c9f29f2b09fb394f95da5ee2ac8fa6d8ab7)
(k 7 11 0x34ca705d63bcc5a8fe11f33a6d8e69adc619395ba8c31d365382366749b1de626c9f29d9625679ad4619961d26756d2f4db1c659fd6e30c9c9e6b7518cb28cd30ef5b97e2dcab6294f1b16a32d7e51d2b5bbdcf74d))))
(k 7 11 0x2d48f9aeb712b5489753b0c29dd21ee9aab1527b93a5389d29ca216cc72d512cb0a3246b7618b50d75aa8c5363e29cd791adda628c51a7477877adcea2fcef418d34fa4c6196e2fcef418d34fa9c5a853b4d6e27427e6d1ed6ea751b5e364fc55972970a35fc8c4d8479ded35c8ef6389b35c4dc8d1b5b8b9254ef1fc9f8ef3da8cc75fa4de709))))
(br 98
(k 6 11 0xd221ec334e0e20ed374a9c21f31272eb798959e6879e446c7f3d875a2c9738a263cce60e2272d0d383c842564f96e0f1b74aac4d8c34b897558d226c61a5d124fd0b18e7bc4dd2b7)
(br 123
(k 6 8 0x3a498a7244dd2cb0c774889a368313165c3d4ec32366590b46c48c8c639edd2bf07b144c23c420d524fb1c9dc3d123a463c24eab7)
(br 133
(k 7 10 0x4c4eb0f651996a91223cd273f8f36389d156639093a5398d9ed462a43ace5d6bf14e34e0e1a663c25e6224b8a74ab1fc4fa86f165ae4749e21d284d34f33090f46c93ba421f1b3d90f91c24ea0cb549e2c712743d96699e67f035a7d0f9d8a979a8d12b7)
(k 7 10 0x30c8f32c8b8f38487f22e79a8e0e75afc3ede63ad7e3cda644c79c3d1765ae4758518e2bf83aac89835cb635d471b848b72e61e21ea312b618eb5fc6c28ceb5f8a123d870721ecb226839fe4191b5fba666a71fe3cc2e5e6eb093adcc744ba451ce6262ac6998655c6c44a8cf30d344ade1e1a651adc5ca74759462ada61570f61a9e0f1f)))))
(br 148
(br 58
(br 91
(br 84
(k 7 10 0x3b94ed329253869cfd1b83a2c34d1b3b94e9325c85a0e7b92325d0790869a361959747554d78a9249f98e6984bc4d0b938638fe25ddf5584884b2dee1ae915142ddf484d563642c9f9a7153dc4aa2677c6c934d1ee85893db61a41e3e0af89a1727196f710ba192724e8b106d30833fbde1a3dcd38f946d223691c2495a468dc545791b3bd070b05f32c831dca769c1eab39)
(br 92
(k 6 10 0x32cd32aa9cc6c7b8a18d6f7859558d82bd8e8984d34699e684a3620caf1366d85cfc4250b8d8b3a562fe269b7b9a62169b34d5f231a707)
(br 72
(k 7 10 0x1151e242d138ab1c48e2a41de614d45bc6173f04ba6cab17e8b898ab17e2fd368b85c9c3797e78853662a711350de29b8590b44d96f70a7499076595614e77a6c53aac7fa1683b2eaa21683d54659374d78c6c86a268590b44de25591b4354ed3)
(k 6 9 0x5798f1318f0b024d8e9b8985798e9b85c9c89c8431d3e4b9371b15e4b86bc550922a35cf3849130af4d9a72b7bda69a42c83c85151511862685bdc85bc5d295))))
(br 85
(k 7 12 0x2e45498a69875da451122f19a825cee5cccc2549d3b972d30ee5cc6dfe2e51f0718a44d0b41c2447b85d3420d5248973399a939408b923d263ac91122b92ebcc24f0b42454c6e6229b134252e15285c6cd38389d13644d33938ff85a443f92646cd3106517faa62acb1a6103154e885c6cd321669bc522e9)
(br 97
(k 6 8 0x3148f12a1ec854ec1c23c4d8fecb3a52a4ea9c9194d0a7b4ce5fe4d4459362264b3dd1de645429e46195263ddff4d0eb22686bded21df23aace596a9)
(k 7 10 0xcb09b48c6c14d78a1636c50833bd8e1070d55426c83226aa5165aa4478d31d63bd52c7798f746d09274425de8da1aa913986bad96b917244889a24b942abc1064dabd0a13554afe0e74875afc41b1c0bb0b75889bad0b63ae5e6127095a4419444cd1b31c43672eb54afc10b3dc258e247558d87f5353975ae5969f))))
(br 91
(br 98
(k 6 7 0x15e63c4c2d55e4e58f0b10b63939578ef15093122838589b2ae2679c9cab8f363889a6d2220eab44d6b1b)
(br 123
(k 5 7 0x12b41abc2e50644d229b22a2fc9198e48a6e1644da69f)
(k 7 11 0x2ac83a7ca31a6519e6950d35a92b150fe30cf363878c94e925a84bccd751879a8d2513e79c244d90b51ce57225c799aea35aa244ac9f35d5e3f91346d094558e3ccd751893c2c48e4f132267fc6c49c2fe971346d571548889a169f93991c9c91a7e7fa271b1e691c257221b132372b32c912264e525858bf23c5f44c518da7c898a31973f84bcd6a93)))
(br 85
(k 7 11 0x32cf341c518a179bac34e0e0a189ce5464e49174c545c9962370b1e70998824922e91aea38a88f23e1fe2686bcdd6931e66591334c5f8ef0b2265f9aea38a8d70bf2ebcdd64ac28d5f390f35f8ee7f0af32e66758ee4e4bf51c2cd383a743c44913e47ce60e0b524a72eb799d2c5)
(br 97
(k 6 8 0x75bcc79a8c91a0e26aa3898c58d90720e89ba46998b1b41847c6c2153a0cf390d68562c1c62ba656af)
(k 7 12 0x3f98ef31ae42c6d024a84f70979a8c24596212bf32cd379ad41d669bcd363ac75ce4425de23cef69bcd46b911b7791e22685ba50642daeaf0a34993a6290707b8a84d9fe1669ba48984e5de898d86b20c74a5616a3578eb0bf85a8c62bcc8d9e6d35a824e367582fe733f212226732341ceb85a8c2171b3ac63c2526f30c728c973ad2627f0941ceb3fb2d729f)))))
(br 98
(k 6 10 0xf34e49ca5eada2e21ec3187398398213f1774abc4f885a2612513393a53630460c2c60c6d0f26de6b720e10f38a2650c1e7274885a2687ce582ab)
(br 123
(k 5 8 0xe917e4d8a19c91e30d3174889b0d82af125448659a6f184878c25d20eae9488c334d82b7)
(br 133
(k 7 11 0x20c0de35ced174fb2c1833b0c14fc5c609d6f351afc1a65fbcd463cca314641cfecb0a31fd96c14fae4225d235ca3608748d760a4e2eaf1a648889304e94985cb042464ee94f9093a4f14d88930460b4c9b03065a87a0d12a39d841a2507044cb546c179adc849d22e45c9d44cca3146af9ca760e2753907f1d672b97583ea4c751e28f94384a7582ab)
(k 7 12 0x565494e4bf2bca4850c1e72ab1ae618c15f8c328d5e32c1f6af22f57388f7070ee41a260473b8d67f6597eab8f6c155c24619a6304eb5f8e921e34d46895b89d30421e89b048da1e69c1d3b39182e95585ba6c5ba8cd3086bcdd69ca4d731f))))))))))
(br 120
(br 148
(br 76
(br 146
(br 127
(k 7 10 0x186698b765bdc1ac831dd562fc699ac8f57a742fd43958b716750cb68d8d895bdc61a470f6590f4cc4b8e71b14339c0d5612ba1a35d6a70a11ae568f9ae4ad2344cd3106569af0315b1b9e869c6ccb2aceb0c79f98275a54ee93)
(k 7 11 0x20ea332dde9d136f715e1de75a761e1565f95e9d1966186f698a35f8d375a9e0f4704dabdee18669ab469946af4e8ef34c51abc3ae060e645489063be1ec31de6593669ab54f230ad35c5d15e4f6566b9145689fc74569af139e9478f08f699ae579df2381a4c4fcd346c61c3c9b8832b50f1831d2dc0d4e40d4d7b84c51d2dc0d26b7))
(br 162
(k 7 12 0x35c3dd0c2555f2b0bf2dcaf989d71325640ceb48d2b256cb8c84ab4c4abaccb8f9192de26ff10f4192b34cf34a85696f0f658bf1234d98669996ad24e48d36af0cb98a4626c2c9ac75a6ade26f70c134cda0a1bfcfe2de1e75b042dd3626d8612e60c4d96f71864dabc818a1adc659d66f83b4cea256cb1d6286c37f9fc3fd868d087b0caf91a6c81895c8e0ed329640d361a70765add0aa7)
(br 74
(br 142
(k 7 11 0x8996ea725e8d8a33ae8626cab5b869cac4d96f13236ef465270318229dd6ff15e6083fafcaf0af449d660a8f1e2bca315e2bcd328d4f59378bf0e944abc57946c14993f304eb7f89f9b48f9d221f75596622bc799d28b9fa248fb056f0b)
(k 7 11 0x46cf327e91bfc539ae8993f3068697856a4c6ba9e3679c0c3cccb7b889cbc4d92351c6d4f0f27e24d824acada18a31ff0f5563617e930f789adde70b15a7987b912b70fead2868db5cf3818eb1965ba369f2b43ae3ef3858af2dc42d6e7f0eb4fa9e0f2d))
(br 66
(k 7 10 0x23227cf38fc2c408a34994d5bc4c8390b1470716ef326d947794d3ae160834e8fea31a6a711240d4eb783d54658cb29a6b5ba5646ccb34dfe2dc69a9c46d5e50c5953cac24cff5f84c637555ba0cf38184dabc65986a70ef359063dd366589b30ccb53ade1e2f428d0220cf3499febf13f43c9f748ef8d982af0754486b1065b43d821fc87bbc60c7eca23731aaade173d)
(br 170
(k 7 11 0x1315bc2c81986ff28e4c4c15b8f32de1e3be0611b77d34c13adfe772329ba3e77c9c32cef8d8ef698c111946eb69b9de9311260a62a7818ab20cef0c14eb2c30606a7878659e7311565f95eff09398ade173d)
(k 7 10 0xa70c13ba060da2f9de16b72068589793ab425d6e14e6f1de90a4cb71e72325e5bc4e0630ccb1bc9c9e665c8c539de1ee97658ceb787844d566732c5798f431315595a57982930c75695f231de22c7f5f87487f3063e3949860d5c8f9dec7a1ade173d))))))
(br 94
(br 83
(br 96
(k 6 8 0x15523eaacd430ccb9aa8443d467588598450d35249d596950cb7481fd8643d976d206858cb3ae1f3d0cb83a1e81d54d285)
(br 66
(k 7 9 0x43c8793e491554193e2473d87ba45b903217552370f518a1aab07106e96195527cacc3d96555d66921e83887b2ceba383a67b6521e8195f459194532ceb7f8a323646e0ec320eeb0f795a1e42d0f41eaacb9a90f40c87b2c85a3687a8d6e59)
(k 7 11 0x32c9ac1c1fca383adc8394665a842d4d220e65a5ca320e32e56b52c8aab2c20f5520f35659653a11b61a068f0b58ea8c0b32b27ccacb50d3420f35659461868f0feb732c5aa6aa34688f0caa314532b2d433911a091c3e7a8d5a88190325e873d274ea10725d5621e9765946692462aca3839852ae9)))
(br 123
(k 6 9 0x26cc30bf4d986e90a6c4d36b712b47d134f986c109b2de168789ba68464e9999870f16f134b88799d82cb)
(br 78
(k 7 11 0x20e3f8cb878c141d46e910b43d1f44d9660a0e12aab21ecb74d9432c74bfd2e32dd61decb1df033fd822045199628d0a5983d540b2851eceb8d90b0594ba4675c3d09658ab10f419dec321ecb6090919632d42478e432e7223c8314755429660f35)
(k 7 10 0xc115e55946e932c5196a4adf465bfc2acd3838ab609073bd464ccd31a67b0a15597c2553ec165cd410a835193e4884fc1c4fb052ab7083bacd30671fcd39ab2d3e41cc1578c1182ff28669845c1c7b74869c1c7b659833555848aac5fa7c749829505fa873db2aaa0cf0f40caf3d8bf2fa6d6e75))))
(br 70
(br 91
(br 98
(k 6 9 0x3cd57070ab12e9b30e3630cf333c3c3da3607ba6b5d163ccd743d3644c79c1d57031192371fb1a72879077989b10a3bce71b0594d99c2c8d28b3067a3cc3991663a7e5b0b)
(br 83
(k 6 9 0x27d0f35c4590f51ba42470f65a26498d743d460ab92c750f06945b5e06b51261167b9a640e874528725369434b60e91)
(k 7 11 0x13ecb0d33589549636a324a87a6cb28d332cab28c9b9a83b88f93f3d4dc4c4db2d6a34c44a8c1fde60c244d963ae94ac2c6593e14d79c947b24489865a26b585ba536f711e4f9364490a928ca3a48f11374881c74f392a256a424ff35c81cdc8590b9887fa272591ba485913206d751b052a93)))
(br 90
(k 7 14 0x206e911ef30c54d9463a487a0648e26a353b5c308b25191f127137983cd131e689d34b234b142c91ea783826de6591a42c875a065947a9c79a4e4a11340d0f539ec1d53f53a2687a5c3cd8a53c1dd2ab12b51cf34b87b91b75a9dfe0f34bbdc2668da575f4d6629fa4675a9e1e0a247dd6a78388941c95a1f310f73d8a344ba51d0e93d939146e944cf616cb)
(br 85
(br 98
(k 7 11 0x11333925408d235d250d33fce4b30721647e1e1eceb8994d4d4ad90f89a044cd0fb69743d8ce4788b1cc7f19e6a19e8f2583bcc3ceb68f8ff40d0f9286b89843d072b47c92c1c3cd3f1334b0440cff3d889c3d2e51cf32420b29722e663fcd60e3cc7f1e7332269ec3d82e9)
(k 6 9 0x4d907509972511e43d9674a9c12713799d226b0b65b1ca283ce3e8397c83a1e85a0c838a1878418fa7f85b2e6a51cff1027720c33a4e4ac1))
(k 7 12 0x3a4fb3523a4fa1e11e4521e6b86bc1d0fa39953a285272519632c84b5d263cc9f21687b2c49a6ad744a5440c918964ad4734c1d0a1a51e24448d23071222733542c2dd20ff95a0e8f23aa307f7fa0ecb26a62ce441e8a41e6a20ec534a1413aeb7f88f23675a15060eb65bfe3a27e83a46165d69d8791b1a68da8c3fd0f75b2d232510a9a9031ee8dbfe4a46d3910769a369162ba586a7))))
(br 58
(br 91
(br 133
(k 7 12 0xc2ad15a5a8e94acfc4592611649ab56a3a52a1d33f29a749dd233109b9f916aa9555a8e94aa242cae94ab045a874a6c45a9cc10ef498e94db151217cef32cab08b46eb68c9d277a6ca18aaa628949a9d2241c8cb0469891458fee94acd4658c14a87b3a474a25361829527e8f95e9ba188b27c458f722d035aa6c955f8950fe3691f2bd6aad0ff2bd1f5a877abd8a74a24448f3227574ab05273d)
(br 73
(k 6 10 0x34c91c6477a3f1b0d3246a1b2c5ac6e3f0909b56d1b8c9217488ed6c74a6c8ec6ddf030ad4e55e60a4226e890d6315133918a852b43166ec19e8894c44ab063a26235ad4652b41134781b169b13)
(k 7 12 0xcb34c44cf387a6c998cb8788b8d8a2c1da616c7b2ac7f8a5d351b6ba2c5a922918ef45a6e0632d1b0ab83b4c26c952455703a19131824c60f1b0c18ec0d7ea7186418f640d134d8a998f31658cb12e4893713a6840d3665c64699971f2dbdc3fd0744d5646d0743d8647d13117077987b2ac3397e8b1238ca269b12a2545fa2d4e55c7b3a4a74dcf606c5)))
(br 85
(br 154
(k 6 9 0x87cc4eb53447c48cc616f321e2627b85b2c32ca74892a32d3b070978d84a9227b85834d4e911e669a560ee914ec1)
(k 7 14 0x30444d833d2260679fa36ad12a89bcce93061e2560ec52627598232c50e62ad3a4c19ec2c56a322b5a60eb8191987a0f554e84acad131d2569830f12b0762d1c44d5a7492b44d821a71f44e1247cad1d33113f56e3eeb18ac185a4c75a9a839076585918a85a333f2269741d5a13b3d23262a174d18a9741dd214f550d38fd1582ff))
(br 97
(k 7 10 0x12b47a0e9d126c1041cb28520e41dd68f26acb4e834d0b071eecb26a699eee9488698fee90ff4d547aa91e9d1de69a2582a710f0899b4def718b234d8a1abc1ae46d32469b5387fa2683d9460a0f554e87b9967f1ee6d0f7749eca2c8c7f9133f92b69b0526ad)
(br 79
(k 7 10 0x3a4cb1a6c518a43c7f6590b75846e7b0911b9ec2da6c118a8389531582af2268390b7491321683afcd779ad4919231829385885b1de607fa4ec13fa4c3fe4e43dde8c891c3c7f31e173d515961fe9728b232120c5abcf6167fb05a6ad)
(k 7 11 0x226e910329b138d9d2bf03fc2d094db2c2d4c54283d9317bc2c2257f0334dd23dc85ad5962aa9eb4c34b148ca161cd8a23d2f2371f698d374a544d53d8590969a2582a70c5428c518b135a84752a55c6b9e98b0b60abc819311135ac0c46cbe3d83167b5760c2d5e3144254ec169830472ff16a1ecc13fc2c608c30909708fb4dfe89a167f6092596ad)))))
(br 64
(br 98
(br 131
(k 7 9 0x2668b2fc79adc4596e1ec6743d5e13aaf1a657a3c33a5aa2a2d5ac32b68992a2b68f89d255e6779688f1425687f4e9651f0959753af39289d1e63053a1829dad97c27cf374a549998643c4a93aeb79c966aab)
(br 133
(k 6 9 0x89d5cc71e6bf0918ef3dcf55a4f50f74827b13aba4d82af089bae722e9315687b7491360aac89a3e2bc559371f15eef9a8832ac9b0f3429829f08b36ab67ab7)
(k 7 12 0x1d24b267254f4559d63acee3ae7a3ac9f9d660aae6b1b1a6638f33057e4bc8bba46bc951b578af2b58608f22c938dab489a6d6e1e61d6f35fc944c4c19ecac7495a759831355c0c579e62369b5b88f2dc53e622be46ad61840d13928b51ce360ce73799d3311d297047c7de6eb09f89b05570f)))
(br 73
(br 133
(k 7 10 0xad0c15f8b2cf55a852268f8ad3067a2bc75a8c98a7eb72b44c55ee90a38f8b72bca374b063a950b74a8952bcbf428bf2bdd21e6bf32c831e695a558335079a36958f89fbcd7e4f44c63ab72b4f38983f9ec19ca39ca2596b5)
(br 132
(k 6 10 0x5555a850f34287b569829524679851c6ddf3511d65a26b5196799ae1af0315a6bc4c1ed7ef315a99a264bd3f79b2cfe2bd3628caf2b5de1e7313046bc8c35e06798b565cdd6f25)
(k 7 11 0xb52b5967f15e9b2dc778a1cfcc1658c1699d61d660aaccb0c18fadcd33be3612ac13bc32d1d4f6c69bade26ff11d4fd23568f30898eadcad26291ba45bb052a3cc9192374ab50a16f135a9434fceb15e9b1235691b57bbc8e9ae9bade4b03)))
(br 78
(k 7 11 0x659a69514621e41d46ef1fd9669ab412ac141ceb85afc9190b839a6af0839ac77a6a594282bc7f77936ad0d62c88aa392b0c07d83a3ec19a899c1d0f01ecbea110f44d82839ac3fe0e759dc8a7f26e4aab)
(k 7 11 0x651a6952fc34c9b136a34a8cb24aa35aadc12ae95788ea8c4acd5822d45786b518d32bca3608a374a556e20e65ab441d5a1829f9ea1457879946cb608a31d2cb5ba54519e68393d65ad45584ac1d6e0d34aadcaf74834ccb4fa5583353fc2c44d5e5f84dafde6698af13f48d36ad6184d97e25d972512a6989765c7c4b92a1d2954d89b097659373db1c4c4a93d89c2d6ef7))))
(k 6 10 0x14642d3e558a71464b9956e91216539560fe56c7b5199526a10bf499461fe85a4d9604b926cb3cc53c0e4a895bad453892cfc92bad2610b74a2434d4e85cfd6e95))))))
(br 142
(br 133
(br 82
(br 116
(k 7 10 0x286a72344e8fe770ce29cef3983baacfe48c9bbcd274cd16b70f349cfebf12749abc1d45b95e6b236261373aadc4eabd060eab72354ed30ca0ee7797f652691f1dc32bbc1df6538afd2617e4d1945796745cef5f9c53a0cef310643d1b4dd3577abc41a6ead93377afd12a3)
(br 121
(k 6 8 0xb726d2b2724c8992256e4e5a71f0895b89f63c4c4ddd61ed8e21a9918e89424fe40ceb09149b1c898ab759fcee23e7f21a9d23e98a2546bf)
(br 91
(k 6 8 0x17e31e869b34c44da61cc8b31d374d13647e121d632bd0d2848a89c45654e611a4758caac5f8d3898a334e3e236775389b1de63a8d1234c8b15644d167749cea99)
(k 7 10 0x77abc86afc5f86b20c137314dd12bf778418e2bf17f0d15b5f8bf38c7c248af2fd322628bafd13139ca8c55d2655da65182acff13113558309fd3651d0d8ead02fd4739898ab14ed317ea38f889906ab2bc50cc2a72fc275065fa8e32c1))))
(br 90
(k 7 12 0x1729328c11a671d526cb0939c8bf79877c24538594dce56e234136f39f9fc7529a9ca12936589b2ac84a4d5a6d21a28caf0eb0d9ca121968d136499e624d96755c9ec2b4ab2fca79cbac1df39498bf7983fa9ca30ce1d492936580ce9b28dde34d345f936f313d778499cc8b53838a9a9ccf44fcc756e730d4d9d56e89)
(br 74
(br 116
(k 6 9 0x27ecb28cf691af417eca1b4c21fc3da2c9fb4cea1fc3a9334ca2c79932a344adc1329313298a8d12af14624d5e3ccbd1d56e1a6755386103fcd53f3aa9c4697a224814fa8d96c1)
(br 96
(k 5 8 0x992e44cd515197313146508a32bca70eabf146cba1c641e653c3d963cda622c9f45d471f)
(k 7 11 0x91a7e9907f5e8639e5093a9ec518ea24c33a8d32890ab31d320eac73d8af31ca3919d6ad146112a32464c54344a655e287231724ccc424cea22ca34ca256f1b0ad1a6999f90f34c4ccfe398936386f69cfcf60eaad266462e43aadc639469944b2c5f96e2e44cd64acc7e7e0eab91725ba24449462e4bf378b9146bf4988917d6e999884cafdd6f3)))
(br 154
(k 7 11 0x912848d1e6659829d0a7468cb08d3fb05422bcb74485eb2c32d565f94ec14e954136913d83bd0f286c7b8a6d122dc86a12ab2b643cc798ae5e60d38ca4491a7446cd34887f48d3ab912289658459a6b72ac5393e1fd36bd748bf08d558671fc894fb2ca708332cbf2aca774cf58275)
(br 58
(br 170
(k 7 13 0x6587f2bd5a74a4c5699674d1c5699674bfc48adc2dce94889356849a9c7faac39936559166986b49add3207f65ae4e90bf24d724656e2ddd291045966322746d2867f5c9d2ad12617731e86ab7fa64f73f0ad245d22ac63afcaf0a732e7a26cee0fe49cccbeb74c8af46d733104fb2d72578f356c1ce1e63c7c2453345ba56e890bf4c95aeb)
(br 116
(k 5 8 0xab32c5f94e7b19653b045b8c15f853aacbf9fa2c4d8c1558ff29c9f2dc4fb05970f0cb29d82d3)
(k 7 13 0x63ae4758c7989de156c78fce447cef5693148a121366d26240cc72be867b5c8815c5124c463a0623f3f5591647d26699b4ab98e49916894cadc6395618eb92657e11f4c5326d132895bbcc639a618e2b4ff4377863c8ca88d31fc48b1e733f8f831d333f8681ce7e224cf0f15a448551573f4c84d9273f5cb1e62cb1565f84fb4d0f658eb34d4ec1)))
(k 5 7 0xcb28d725ba2432c3cd6ee956912810e95093abd))))))
(br 143
(br 132
(k 6 11 0x1260b93aa4d120975e83aa5d57431565bccc55855d0cea939f88117a952664cd2675608bd0b7b296a7591b2c918b752855a4c55a969d9fc7514b49c5d82d3)
(br 135
(k 7 10 0xc12742c6895ba6c6096e3053aab13f4d89ab0556f30a1b048ca7556eb0ea4c91a2341fd1abd264759f8991d5821324fae43ce7e1cc67b1adc4fb051211a4fae4ab0ea264e64e64675af49f8bd9ab053acb)
(br 127
(k 6 9 0xc74c9d2a53046089313e58d272363b2c4c95a5b9962ac576322b6727508b2ae669d60b4c2fd32568a193a2728c9dd26ab13ed36085a91956a4cbd11a93a6596eb)
(k 7 10 0x2dd1291852a6c44add8f1316e4d8b92755605aa24e2b745bcc18f4b9194348c9d1564e4b93a8754c85ca5de6939fb2c2e4b72f6462f424d5a75040926cb9fa752e13f55add4ad3044a8e720a35fa664a112bf7988c96a932f43aa6596eb))))
(br 83
(br 153
(br 132
(k 7 10 0xbd23429ab7234a592c0c77a2ed3091ab72546855636226b6e93bcea1dd2507f3dd6c92c6d4ac30c125cea529359e8752542b62e81a96324fc4a96a819a440cc2a592aac5a89f4a85ba46955e891ba4eacb)
(k 7 10 0x995bc6c2ddae294b789aac4fd32304a52de2618252aae324fddec32b212e864fe324fd6e183199ab2c1dd3fa18b94e4e99288d2e6562dce924ac1898890c13b9df39256929de9908d4b93f304fee96191b1332575bfc9289928c5cab4c1a184697aa32b44a8f652a4a9977852b04234999194b258c850cea5e9ec44cefa697a8ca2c1ce864c4c189aad6f03))
(br 129
(k 7 12 0x952d4a3304ab16a4a956b71725a8b5518ab5ba345196e60af45a893425195688ca12ad17e4997c4fd4d49909a19ec895b8b742519609d434c6f112ff0e636a4c36912b748c8cb04ea12f4d9a64996f3109b77a333f237233052a27e91c664a99)
(br 135
(k 7 12 0x39cc4378fe2acbd1d43aa64e73f17a4c87561b049a84aa643a8755e932cb13292b0c4d662609353fd2eaba19df1b037a644cade6260c4c4c9674d48dbbd46272bd1de9961874af4752ce9fa653565c8c1d45a8f29fabe8d9c815a75a1b0e32eb)
(k 6 14 0x13649a655ead32ca32dcd3272eb16a0af49a6cb74d4d33aceb1b0ad26469ba4ea5ac8c1dea35a877a8cab348952d57a3bc6d2d4eb090c3246cb9f84fe8648c39cfd96b58d8ad272cb465d6ff))))
(k 7 11 0x2fc6084cc9572d317e3bd1ec311360913273254c84b8ff4374aac3bd8644d560a5a964a9914aa30b992bcc938a58cb057f031193a58250d1935d5644c47946ef6189cc945e94355ba425e7e3066b190995c9235ebbd970f046b054614ac114aa3051c954af35f8e914b2535d5656c52c9537146bf15aef6183ccff2526a91c645ebbd9709))))
(br 94
(br 123
(br 134
(k 7 10 0x9b26e7f79afcb720661a9c42e3295b2c5b9e629d860be5cbcda62849d5145393a851d44bd2b79ad48790a5a89396c873a90f4ecd5969710344d3646ce9619a614543c38a269b9fd36c31094d91ed30614dafde6a5)
(k 7 11 0x3a50b0f32dd2e244e93ce464e54b13065bcd6a898cb34e3e1d29f09f1fe2652bce5a30ccb17e65bce6b0916e3a491a6b1b20653427c9191cd616b74d85389b52c6c4d8eae909ac3d4ec161844d2b4b88f4fb0447adda61ff5503aa9d834518212e60a9cea21e9725630e1ec14ecd59719))
(br 133
(br 154
(br 58
(k 7 11 0x538a50d3a7c1c53bae1b390af34c5f89f8385fa6c9f79bae1ab916e65c2469899a2d1b2bc57b4e0e2668b0e64595e87a6c83b4d6e29c41b4d8246d0f13ed365c644f83fafd3627d961e699a2c22c45a9dfe5f8c14fc6d56e9)
(k 7 11 0xab32c65ccc4fa1ea320e65b4c47e724c52774bcc748ab8384fccd9632da60ab27dd7077996c578f330556658cb69cac0734dadc75a8ccb19651b061e1fc8b16e733ad3e0a33d982435d68529506a70a1c1d2b47c28e0e65c36723aca311f5fbcc69947070a383b2d72236cb848389a707139918858384e5635f9c54aa320e43cd33db2c6989551b06329d))
(br 134
(k 6 10 0xea8394775d541965ba6465a0e79ae491ba50a196838eb79ae481ba4eb6520e29dd641d2374ad45b94620d3229c4f8a341a748da06757490716ef33a6caa5)
(k 7 13 0xebb2ae499075b28cb29d6ae924e8d8899ed6a49c2dccb9f8a334d831fb2c2416e32c4dadceb4daac64107a390779a8c32e8e9f0cb0c19ea0d32518834fadd0a30484a04659074f90979add2a0d24cd440cb130cb1f9cd954a246146ef27d6e85254a55392b27c57d0c519d71f0c184a32950cb5ca32839d7552128ca953b2d)))
(br 83
(br 158
(k 7 11 0xa3c4c3a89f9ac6c899350b19d66a978d8a332d1b918cb75c34232a19d7473a92f1832312342add0703156246e910a9ac6d8646d9675bfc26b2b658559371b32eb62ac4d636c326acb9f899565414d66212b6188d84b30e871965cd58230c42a724c9d29b075a18c19ab2e4646c3ca72cb305d70f)
(k 7 9 0x4ae7f033fd0f0b729523419074fcb446cef466121feab29e50b2c554ea51b0c90bae0e2ac41cc18cb0c8cb2e1f3511b518b7304868ff2c70f9ac6d5643535242999333fa7c9a897869d4918b1a469d9ac3d96075a1a470d071839825190d65cd5d71f))
(br 143
(k 7 11 0x65c3c30597091960a34aaac8cb2c5cab2d383cb4658eb1d63ade691b2c7993ed342a823ac799d2ab0799fd2e1e67f75a46cb34eca3ad131e67483fba4e2ab34d4b0d1e641dd630460a0e75a8cf35582e5e651c34a79fe758c15594707698999e61d69769947070fe51850cfeb975c345c8f21cca38cc3d9735)
(k 6 9 0x247192cb090f35f89f3ce121e76513274a335583cb41dec313f3d982cb878bf03dd0e1ecb09f0f61ed830f65bbe122e5494843cd5620c8f618a165c2427cbf559866995565c660f35)))))
(br 82
(br 133
(br 154
(br 116
(k 7 10 0x7322cbf12224e753f819e568713f1757a4c579175f88fcec41abc144699da2ebf44a8c2dcaf838b720e95abd060d258c22d6f4f3ad344f9231753b4c408c538a5617e4d3152b41922083cfd068b0ee5fc6c4a94f53b4ceaab05f47c7f5583fcdc83c8469a4f1f5b85a922f722e999fc44a8d7ef3)
(k 7 10 0x41b14839823bc6b51c5c2bcc195aac23f0da891f09320d22bf62bcca688fadc8fa56bf79a2422543284c5838b728cab56c24a9e3e28cf31a6518a33ceb62bcfe4986ce42aa9f43c758dc2409151afcc14e857b4c1cc8b20d56b712a3a85141b058b19))
(br 134
(k 7 12 0x2dc3890b0718aad17e5596e2acc583838b15e6690559e67f5b95e0fef35f891538934ac910a35fa0c5b8931fd7ef326879906bf4ea641c49d9cba42b5322062deb68917e998d93b21cb718e5b9469917e5795a34d6e2b68951926721d4918d38fadc4194e95abc4994641afdd341)
(br 172
(k 7 10 0xef13b070af2fcef20e2fde67f29d333117e555de17ef39585b97e57a8c5596e45d2b57b4c34bce0e6b083a72a35f8a3608910a748aad6e34c1c4fe53aac9956869adc75afc6979c7c569822acb7256c10eb8fbccd2c5)
(k 7 10 0x15a41c1d2b3bc44d122448315ead8c8ad84d0c308ad4c8f322677a8c51abc2893277add133127244de64e489bccca4ac7596e57c1c5bbbeaa4650907f22d5e99569ac9c8511a632c516e2452b23ead4c88ba8662c4c2ad1789c7e7341))))
(br 123
(br 121
(k 7 12 0x12b3158e25e9ba6d8647d6e4dc50d513f98a8da0d7f0d05fba64a2fcc74e41fcb774c962616e5f9fc45b1c23d8e2258644c9b5b83d8619ac7ba19fcb72069b5fc96134d0b72fcc529695ab6b1a245b87f5fce46196e26c7f5fba61a2dd3707f0ff376196e9b0f62b6e98bafe1335)
(br 105
(k 7 9 0x14d8cab414e34d35358cba49283fa6c3fc4c8ba5ea7568378fe9b21a8ba9d1374b0c29c20dd29f898ada574d4d63214f3584b0429aa7928ada9e328688b15a6b8f8b39c50d4b422d0659c8b35d3626b7)
(k 7 12 0x993a40e30d9c9d24cadc5689f5b84fa2e95cc4c55fd349596a20cfe6392b119a6c6d7e1d2929094669a7f226b74593b2dc264e94ed7f2b0991458ead4dc0c45e869b85fbfd1713326e5fced0656c244dc3e4a03dd6d4e4d89b81a374d13321f1b3acd6320832b50f4d8835fcec2fd2287c6e1a2dc4951b86a1e990b7b398a1acc5968992de1b3921ae916e224c5928c59c830c243aa64e9232c556d3626c3)))
(br 98
(br 134
(k 6 9 0x11b3acd30c734c7fadbccb085d83881aad6e20c3fb5c8ba44e21744992271799a4a08c334e4a2b6c3839031229ca1ec35b93f43cadce5e6890619a63f9166118669a455a4e66b19)
(br 140
(k 7 11 0x3a460830e766f1a71fa2c1c759a6116adb4c6194eeb37861cac559271b34c56a56eb15b4eda6759bcc77f869045ab483a78ad26cc791d6c4ec8b3798f4781d343a9ae4e4d77593951d336189ca8e75266d7698d71d483236adb0c2b68fc6d1e35d82d323e60badfe1cc833ac99b0e1f35)
(k 7 11 0x22695b0ceb3cc1c454d56619a6819ac1c8b9e6ac88b95ed311748b0cab2462ac8b8fbce0e1478dd346baac99c0c23c8da6675cd5570f29af3929a4838b73cc699e69cc1e5a40d0f41c40d0f61adc838c387bce4a891a634e2681a821336189169c1e6a46c20e36ab15b4ce5679c0c55c3e4ae9)))
(br 143
(k 7 11 0x34e33071a60489c556a33cc132ad53b4e0f2d236799a63ad3a34d4f0d04ec6c55bacd392844d367589d55c961e21e519d67f0a1a64a3758c743e269b10f46d4655adc558459d46bced12d386d04226760eaff09139890bfc86d8ceaa714660a755629c8931c5588f86a0e51afc7f90743c83a1f1953b05d60ab4ec1c558ea8693b44adda60bf44bacd343c28d124dd7e5bc35e735)
(br 78
(k 7 9 0x1194243ac83a1eab34e33350e9419a66bc9444cef35843e13432124c9ad4e212f30713be1243d178ccd4a6838c25e64cc951ec3226778aca8e0e84a3241c388716ba6435ce279ba44f9e7099288c93b1571951c1c79c266abf)
(k 7 9 0x8b304d32928cab216e912b4d781cb4448898d9498392b2b4d781c942b44f8559855b25a6c242ae4a2add20611d582d311b464ef3ab0e121568bb0e1e0ea60b4c21275a6869a462ec321eaca3243e121d67220c7574aae0f35))))))
(br 76
(br 166
(k 7 11 0x20f2d123838418ee5f9aeab7fc9496923262b79285bcb52523235e4b3d81846ddf3d23646ccb42c6435e068d895a36c309fa893aab3ae67257fa9c4ad392de2616f031fe91b0c3da564db4ccb0c12de2681996858c8cb4ac65c6c34d5b031a61ad5a0d665d9e8e2e44dabce995c4e4af71965b8608f75f85f3056e8327e3213a7d1075796f55968e909340dde3bdd2b716e1b4499fe7baac64eb0b)
(br 146
(k 7 10 0x1af030ef91a870f18e32cfe2253625c28d3e79a256e2fc91926b926c6395b437591b112918d727d82d33adfe44d233ac6396e891276592755a761f1f0933fd7e43d862264990343e469b136cb0a789a2ed35c89f5793921a81bcc4dc3c86a065b089a1e6b799a625d3f659156ef7)
(br 134
(k 7 13 0x8f8cb7b9230f35cc7c5cbdd3632c9f96575afcaf8591b1231327ef335c1fecb0b0f36593613f55d4598bccd642c89a5d06f710f46e6221f6591a9c8590bb2a256e8528643e264c60650e468d83fb2c50d2eab27e91a6c63a1e3ce7e8dadc46c5cbcd3631cbf29caba1bae3e50c579729b0cb3ce3e8daddee4fc9fcc42acbf79bac65c8c4ed639f8bf75d561675)
(k 6 9 0x29d0b91cf49c9863a55e5c9395b9e610a4895a46daea71e6f78185d4fc34cfec123eeb03050743778f38fd943da4627cf36091227ca1ab4f3b2a56172d))))
(br 70
(br 133
(k 7 11 0x20ccb08965ad40758787563a6c4ccfe4c58e9f65ae48394674996a711f799194c59648453a56629edd21c4b920c1d632cb60832c833f8eac10c13fae43a8eb0bed3339e619d3ec583aac4d93d184894f83a67a9f288ef2329b6288934c1cd129b10641d1f44a8e76236ef32cd308b499a6a71d29ca1e2ae48a1f19b8a6cea3fca7a873f27a4fd0f3a98a60c651f18a1fcd33ac1d5648474c7c90c1de6b7)
(br 123
(k 5 7 0xcb3a50f61a9c34c246e94dbce123cc44b2e1eb7)
(br 98
(k 7 14 0x24a4add2ab23612e60c6d5675c64608a1982ab75846636a72dd862dcab79c3c4e49cba5a62369592b6982c8f33975a1ea76186bd64ad91b19c973ad0f3894e3ac799a67599e4a3cc19dd7253cce4878d743e3656ca743cd775c644e52b27e366993379ba55707)
(k 7 11 0x77b5c6b9970f21e6ba2e79c1c658cb4960eab1a643d96b924615661ccc999a625e77ad546d78d83a4c34bc6ceb7f92b284699d64ad3961d0c485a661ba60e0ab8db0c50e32cb24a65bac6b95610e55c9455c1d8613f61c65973387a9c30453bad9630449582eb558286ff27636ab146999e6cb14eeb1725b956d38387599632ceb55a9e1f1f))))
(br 133
(k 7 10 0xcb196b50b579875bcd3e4ec224c14fc5c60bcd46bf1de272ef51a0e608830d328e768ba7dd2af12786845a6d2774832da69f1129b12a1d29544a8e761d28941c51b05e6b726223ef375838d660e848cb3ac2bca34e84cd3a5f62c1e72425821ec488eb07305d2ab)
(br 123
(k 5 6 0x1123dbcc4257e65ad45fabc3ce1e1d29b24acb848cb34c4bbce1ab7)
(k 7 11 0x3bd966bc241830f1826bc264a4e41ff5584b0484c960eab035e4ac184892aac3ccd78b93b3ccd792a8e0ebf21e5f8935a8cb21ad321e83bcd6e1d660a75571f0e9558c312e6088fa3dd6ab878b73acd315b43d5ec31d29c827586799d73992aae0e41cb716e55bcc5ba0e16b1b34ceb79d648f91b28ef347e7e1a6f3ad91f56c55bcc46caba3ab6c334e0e75ce61ac5)))))))))
(br 116
(br 123
(br 136
(br 121
(br 95
(k 6 8 0x24ca2a6c4d83fa66625f07525ac55489f26d6a7b1692d8a92748d937659ce661d4935a892c3461cdcfe09b628753f93b690e24dad68aa5)
(k 7 11 0x17e6ead1529b0be528f623d0d4dad44a48f4992e1263ac348f52b2c10622e26c55687b262cb54b1c628fe16c629b4409fd360ff353155213745b1486a6e7f52b0c14a8b8f90b0e285a2e2608d3996a5f16a868952d4c527e75a29b4971456290d2d4eaa54d87527a514ea6d12a1f48d5a90d0794c96b453aa5c9e90d24e8f3aa9596b7))
(br 135
(k 5 8 0x2dc42d4e47d434db4c8a94334c69a956a50c6322ac709b28a713a8c71cd3285cfd6ecb)
(br 86
(br 97
(k 6 11 0xfe8131eca9510ea68a19e5294cd1428a2d8fe639a4813dcd44d88b1fd32c50ca4dc7d9365b1b47d9fd020fefb23e9b63c543155e53516264fea5)
(k 7 11 0x14e9320c204994dc4c4c5154987f3154b03028a0662a69378a9154c87f3154afb25222c4091e9b8182d6269316a9b8589322cb1d148f7dadc48d1308f3a932837d829ea1cc52f3da4703247134db1c49c839b88b1ae3e2748f58d4e116b703ad14ca0f3454093a9f8984cd144fad536d3))
(br 79
(k 6 8 0xa296ab7096a8ac591b1c899434d8b529c9b5b89b9fe43536b55fc2c2748f5381d54a8323c1d54aa75b86513791a3d6ad3)
(k 7 10 0x659154cb1c22a7f31d323fc3fa654ac307f52afc8da1642d4a61abc20465ca4659f6c74a91a5354a12e39ccc3991e7f1f665b1d32b708ab2c9b63889a6cd31364554d0fe47cdc3fc2d26cb5a84d926b51f61cd96a55f8d318e49bec52952264c642d339f92f2658ecb14a3ed130f303a2881d14da2270d5a92363a6d6e75)))))
(br 94
(br 101
(k 7 11 0x2649712eb5232a5061c95454d5425291912e52c3656671355393526b4552a122745aa5c61a961a75133529194b83fe4a86d0d0b0de50d33ac93f7f89fa2e7352c654e4652928a2961b4344d3625697256a51299989b29c44a94e73f5bc3c43e8a9b892a3c52cdc2964a9d8489b12b3f96e9724a8f84b9175f3a8654ea961af3)
(k 7 10 0x21a4785293f094357ef30a74961642e464960646d454242964b0d79881a268cd1481a27292061d48979a270d5b881c949aa9b1306189c3c226269f57a6c4d84dc640fe714dc3486a9cea10d3fa948d8a28fea586a6de6c3))
(br 82
(br 134
(br 160
(k 6 8 0x8344c4acbf3a8bf2dd070311324cce2fc9316f133a84aceab741b2c23e1e4f88920c41cec8fa56755bb4c4bd370fea28db393a93b44ca2c6d06c3)
(k 7 11 0x20c4657e931064ad6e20d3b5fc0c495365384ad073b5bb4c4ca7614ead14e918bb0c2452610f9ead5a622e916185fc2d3b41b2c136224bf9fd072b47d6e0fe9b0ff1f61895a0c3fcdc858a19fd0bb4c957e47d2f2fc8f9ac9d65bcc41a260ea8310648afc1d526b56583aa32224b4a0ca2b70d6b5699191433b0ad3f923176186196e5f89365d7c4acfe424a2508a2cad13b4a0de735))
(br 138
(k 7 11 0x7d87f41abcbf32c49851458fec30fb1f6bf918cb2dcaf2fe562bcbf32c9db0e6e7313e20d8216c916587da0d5e106cb5fa745b883256b7256bf819174ac93256836589ec0c3689dab4b7534ac95ad5a68f1a64ed862fd961d43eccb8c9a42fdf6699468a20c106517dadcbf22ec305110667a29134dcfed3408bf0b54993b41b2c2d8fe5ab4d1e2768ba843ac6465ad63735)
(br 146
(k 7 10 0x43c48a1ec112287b2c81afcaf09d505a67989d18a4ed362615e5fcacf381d144ed0627da6658cb30cbf7985fcac4ed7ef3818a7106af1e6bf0835fb2e17370489e6bf2be062bc4d9e6bf8584999661c5d03a08f322e79c2e6b1b16e2168325627c9985afd2620c99535862dc50d6e8308b5bc4c48a4ca6b0d96ff)
(br 132
(k 6 10 0x6592785a1c65a6e8fcec9bbccad94e65c5c9b8c33cc7f8f39bc0e4e34ccb8f8a71e6cb8bd34898fb32d1e11341bec5387541b4c3ab0ccb1965f86197e5b1fd06f39b9192fc3ab0c186758cb2dff35)
(k 7 12 0x11b40d0b13f171970f15346cff51d064f8cb87d046194e5f9f643895a6469996870cb3ed6e1a47112539618fb5f824b2c659865fbed8275a0d144ea6e42ca9b2dfe4e45fcac818bf7dc8c2fe56315864ad96ffa2d340d2c51d68a1d51e17e619d63608b46ceac31395a5453ab2dff35)))))
(br 76
(br 138
(k 7 10 0x29c4fabc95adc5b856abc41addf62dd96256b70fe36ab5a68f17e57a744665620689a6cfb32e8e40c89906fb30d5ac70488fec356889c9d5e26c3f98f512457e19643e272d2060b69b9592b6593f85c656f29)
(k 7 11 0x21e20d6e53b152d09fa893a43cb76290f0974792b32ce6b73a848a4c6f12b32ceab718665cfc95c8e534511340cfb4ad6e1cc2bdf68f18665bfcc74a88f274ff2062b5f6c762d348593e42de65389f43d5e20662d3487913a6b1c878499972ba6bfc2da169e90344c5b42d1b295bc9427d5e5b9131e6c30755bb2d2e09b5fc0c20c92a6d7e1d5255bbcc1d56ecb28e568b779b0e7f0d))
(br 70
(k 7 10 0x3cd7f1b09f2dd8f13196272a761bfc8d8c332dfe2dca963c646188f5b96a2fc69ad66e2fc53b0dfe152c3246fb07b5487b5f835a7e26f363c249a879c0c3fc9b91c2e4a244bf53896a5427c4fcacf38990343cb65755114e91126c185c956e43c9f3cc87a7f750ff8993e79d4463a456b29)
(br 64
(k 7 11 0x4fc546989b61ab449d0b8a8c360abc227154d99648cc10d395c54b6183252265f891255371585adc1fde611560a7cc703fc24f60be9b2267f8a87f60b0d5a20ca1a6c2361fcf69f4dc4c56bec4558a6095ac3578c5089c5536912d28587db1c7527cf384889b4c89a6cfb8aa5489a1a34d133ed0b8aab56f35)
(k 7 10 0x4d99645616932740cb48c6526c10ff1831948b0c4653e6383fa4c3fa9c48ca21fe329b61ab4216bf12b47b4c3fb2e2a22ad34fad425c8ca44818c789ad5362d48aa45961372b32d0d0d395997152d848c3427e265f94e6588ca44b54dc5616b7)))))))
(br 98
(br 129
(br 136
(br 121
(k 7 10 0x4b4a92d4a5126c71361fd1e2d28f52952c312b47a9e9f88f53c5f9890f2567f2d28f5282361e3f85f53d1f2d83aac13f9ba8aa54185aaac8b4ad1e4b53f4d8ab22e0eb70ab26c9d2f82648d96aae0e0e7694f49f93a8dd154abf)
(br 86
(k 6 9 0xa50d2b514d9b931536d224d6b1513f34caf288c313aab1529332834a645b95675296320d2930eaab5ad1461956498c324c4e916ab4089d2ca7f31d332d)
(br 135
(k 6 8 0x13246a9c4c839944409b56e34d4a9b13626c8f4ae2a24a9b0e6515254dd0d2b5282048f2369f2d0b553d1e2bc734ad160eab)
(k 7 11 0xc71324694aa729a28a9bd354aaf0e657adc9b84e95e63cf4f62bc3fbee2a4f4af0fe9b52aac242ab29d1a1a6a705fb1a9e9b5a8b727e33aac558b553b4e8a7508f2a58607549aa58e08b26c28a0d32a91264da957e22c459fea518e9b5b828906930ffa6a955e2bc4d9fcb54c419cd64d91e2bd074d2669ea95071364191e9892131c59a7c55572b))))
(br 148
(k 7 10 0xa70ad2454ec324202dc653691a2adc60aac24cc1578c12b49b5b839c544eb05568109b6383da0cad20e91c3c455073ba454e12639c2c455266196c4fce69b20e44a5a41e328b5b88385d8ad4483c85569924248c916397e42cc322c9fa5aa892390a6d6e4ad133fd3f4c507106879e6c15588343c48d3f08b83cb4ae4ea454e8d)
(br 82
(k 7 12 0x2767348c23cbf91d1485853964ada163d48820d5e5fc2e565a5e725041aac2bd062ac9315e8395bfca22fc48616831692880b26755bfd1b2b17e55bce4a4dcab144a4a564ad499b883559962a0c32acee2aca72bcf645d3c48a5685a8e7314e579562bd162dca72fcaf419644e9fe24c8b3fc45a3d5a34cafa39bc4787f1cd564ea6e334d)
(k 7 10 0x30c4d906bf07b8c92b8a82fe57230a3474db1c90906274ff48a9c465159f9de2451e48441c65fe20c9b63adc9085f9153f96483a2a679587b1475b8bb1541aac17d1e7f85b1fd562ac919fe7b6382ea3ca788b2eaac5587f4db1e2aad))))
(br 125
(br 138
(br 136
(k 6 8 0xb71fcaf049abcc733d3c5b896ccd56638c34cd5f1d13f6189f9fd565b8439374fd567357a0c618c72bcab15e9330e6e1fcc72bd06ad)
(k 7 11 0x8b91b1c1a45d45adc998b751d8eab17e24c83106732755e10619c831fe56af4cd56a515e26c93569560a240abd1b12e1a5163f83fcad5eab52cd45288125d1b6184592e815b8930e61cca20ff371de45d14caa51863052620c4ab0c93a28c324cfe99a055e135529fc288d240d5c5fc6c9a89712aaf5bccd5620440aac08b7797f23aa96196a658f1d))
(br 144
(k 7 9 0xab18e5596e31cab2de5625cc709795aae9a99256a28c3266ab2561df0b41abe9a2c6ff2bd1b272ab9aa941fe6e1c4837f8ab96c44236a55f98e0994bbfc25d32c75b85292e60cccc755824c9512639a2477a0ca21573332a955f1d)
(k 7 11 0x15e61906ff132c7097618ff5b89312e24d82810448e2ff49881619193fd06a55785ba5d2363c7431c47e8aa5a08a518e1254aab9a8a51cd2315679ad44b94b354b46397e25d3f5584baacc72bd5a24652afde7458887f883bfcea3fd4a971394b8bda5dfeab12e54956c71071175b55afc56d268b8a512e499064598f5b14b3355abe3b1b)))
(br 121
(br 136
(k 7 12 0x12b02f9fc8f55c1c534a5458ad2a445a95860da9b23ca2a7ca911f4d93e4ad1ea52d5a62668b63c9c14a7323e2a6b652b4d3627e39c7c92892da63ea509d15b43cfe8a21e5b0755c3c274adaa4b54f91f23d8611f2a53e23e9f39cc4a555847cdd13638b514539c8c1cd53312957f1b)
(k 7 12 0x24ad315626d7f1b11e5483fa05570710b2949b5b8a5558c1216a514a9b31c5298229536b720e608adad71f13f130ee56e7f07077469134fb05023056e4f41648ba06728d286839395263e7752aae3b0f))
(br 127
(br 97
(k 7 9 0x25655cfc41e7e44e96475135593f95a5c099a0ca32b52abc2bcd629452abc2bca547a5e5727052c944ad4b21a092124a90aae6a4854527eab888264e648a9caf2b65225c57a241cd4f3f48cb088d909454849194c1e3b1b)
(k 7 11 0x5f860ca63610ea590abc5fa0e0999ae569708352abcc78984fe86734acc10c18ec4e1e2948fc843aca44fa7f110a79f94b3d13f306520ee8352c9427c811d52e83881235822f667106959cd4b3514e44d2e2357b2569f9cd4a0ee25d4f434ac4f91b136091383c7636ab))
(br 131
(br 105
(br 85
(k 7 9 0x4851504b8aa941d48da38c14e5032910295823e8f213a8454be8f56cd444e5613240cb55a15e4e96a39d161f110819684592d112968d9de8a26425a268d0e2ada2681111b8a5689c54fe2949913f8587fa3a3642286774fe1f1d)
(k 7 13 0x1234d51d257111de1ae26ad14747e8a0d7538a93547636a526a88825a1e38a74a5a3c4b91f1b8e89992323e5a43c919491111f1da59ac8ac2c51ce61ce3b1b4c8a99ac474d69d2167322c4791a39c6d4aa710e485194749648519a993746622af15e568af23c23d4e4a55e6bad8a5266ad4583bd5a8f08f1ad0252abe564d42354e57ca41cd4e5787747c7636c3))
(br 97
(k 7 11 0x1acbf95a2c959525292b558a6c4529103355692b0eaab4bccc11ead9d8949b65611ead99a42af23e12e47a94ad11aa7102af1392b67eacaae6a234952b43a8e6a72be5225cbf14a246b68f2bc578771233f39a9e3b1b)
(k 6 11 0x17f3316a99a42af04c91a4a9cd592065227c8f2668b4ec29e3e5f8812353e730e240abe6a4ec5f9cc4aabe3b1b027c7f40cd51d13e57c869625e971fcaf9991d15d8e8a79aa7e360814fc761f13)))
(k 5 7 0x26f1d4d5298aabc22ea51212893d8bc7434ca55f1b))))))
(br 133
(br 138
(br 82
(br 136
(k 6 10 0x16a5f9035794e28f4d2645fa1cfe1cd031035ba2cd33acdd1b2744dd3135d0f4aed22bc839fd424acd743d6aab)
(br 154
(k 5 7 0x34c5189f3fabc4e45ad462f1b4345f85fa8cd38ba045f95e3b9462fc41abdf6ab)
(k 7 12 0x8b34c3bd03a3a8c459d43ed06698ad519fc5a97e1477757a4c051a0d5f03a38b7106af779cc20d5e32c388caa35fa7481899a56699164897e7e1337ddbc58df73f3f8a3257035f92b35c288d28357aac145466987d946af3981fd46bf10e8babcca146bf2c29083fa8d7f554e8aaa8c126a3aaa7aef8d8a30fe5f8abcad1757bed571d)))
(br 76
(k 7 11 0x4e9261469d2ae8e948fb1365185149bbc79252a18e94f29c53c1c24e56fb88abc28e462bca3a3947558a31229348e520a151d1c93147238e8831fc40e56a3da4a188afc20e06475de1e41fc933cc45028692b07598da43589fa0c911a675a387f56d34838f31d5590f2fc69c1c1474f26d1657bbc3694619c4da2c4348c6652b7)
(br 136
(k 6 10 0x2bc2b433cacd72a695bed5e5fa4c13695073548ad4993e22d2b373a8652b4a689326ceab594adc20e6e5f8a7a6cbf9593f0b732e667f28e5fa7ea30aba0e56af7d8a334c4eabe0eab)
(br 142
(k 7 12 0xad17e7508b895275dea35797e8108ba049d57824546bf09ba529c9955a4cc28a8d2a19ca30caad34abdde9307e4087322cd33a8ef12624d2a28d226594adc57a261fda60fe5fa05461965b9fc5fa8c22f5740abdf6ab)
(k 7 11 0x51afc3bd461e526af136698d328e76b717e5789f15a509fe0eab16a2b4b54984fad493558d314e22d5a1225acfd370309b488913993345bbd6e0a1a98833bd465857d20e24ddf5530982af1075587f5089f51afc14765093b2ab539146c1077a9e4349a44ca26c931a657a547789b20d1691aaadd0329)))))
(br 146
(br 129
(br 107
(k 6 9 0x12943532af132b717e579fe2bca0d461aa50a55f95e9d1292dd1a2dd3248cb73fd7a2bd0d3fc5e95e9d52a9c1822b2f34ea957e09b94a3495262995b8990994ea955e93)
(br 121
(k 6 8 0x52aac879370a528e6e8977adc4d9465589b28c94a369344855cdd0d15686a36932a24250286a36892ee26759536aa1031146a754abf)
(k 7 12 0x1272977adc369020bf29275321469d52afc7785394aff126ef5b844af428e6e4cc77a8d3aa5578bd2645193b230a34c97a8907fd36121fc5b13d1b2866721291a8d3aa55fa0c5584dbbd6e12944a6c8897a4dc5dd26ff52a0d5e2ac9b14a5ba0c29556295294d99d7f2b0a53fd2957853937295b89d4c453b05570f)))
(br 127
(k 6 10 0x13e2954f1b044d0c9ea73235e8c11cd235394348d6f0f1161093f93b3313b1b1434ec3d4a43c53ccd82ab212182ab2fc4cadc41abe66132b714a5fabe4e2d44cafc2654a60abc3b8a760aae3693)
(k 7 11 0x13334c84a365e9295b85fccd1b43d573109f5e884a8d1b5f8814ad6e890815b97e8693334d0f5589b0ab84a36bf498b51279ba1ab7236bf4487f35c40aac8dafd3aa515e2bd4a17a52a745b8a5578abc744750e79a94bd51cde120a523b235ea7457823502a360ca61e28cb52bc44af428c9b5ec8c35d6a5f88ea4d5ea50a727caf51b0636ef)))
(br 134
(br 129
(k 7 11 0xd74c828e46995fa14225fe9f853a6448cfd7e7504da473d14f293aad45a8af1ae3aa9cb544841946bf91af4116519085a4b56bc9d2315e5fcac24ca313a835f95f19ac835d6b3d88890a468323691ab42fe46d715e5f8bf4dcae82a5)
(k 6 11 0x3aadcbf32cb579cfc122d35b95e2bc42a8d7a444bd5ac1c0bf41a26f3519131114189fa8e8351c1d5e3cda6a516e5f997270a55589f6b97e27451957392f45e8ea28d4b1d03aa455651cd60f1b))
(br 142
(br 82
(br 141
(k 6 9 0x2fc50512ef09f24d964fc7755857a4c4493aa377d0c5f82bd124ea8ddf370af6995515557a2547071ae2b6a35f865aadfe146bd146bf2bddf3d)
(br 127
(k 6 9 0x2acb70555583a94eab5ba2c558674993d41abc4dd560a755add162ac7da0c289569357c245b8af418af499972709fd0d4e13a918e73d09d4188639d0d970f)
(k 7 12 0x24cb722c3bd1249abc5b95e6594ed30ca9e8771952606577abcbf44a8c44875225032709f6594e146cb5e8930cb3be4293a8d7e3bc9334c26e6577a8d5e9d0d32f89d5f89fa0ca72df133f84a906fb578af07722cd238c851726f3f22e2fd46579379fa744fcfe758489fc7c4eb2e1eab)))
(br 74
(k 7 12 0xb71375bcfc95841a7ccb28e6ec113afb1f624d6e65bfc6b8cb7f8bd1314988951abdde2bcd308957a8e0f1b0b70a35796eef988b716eef3fe7e32cff608778cb7fcfc5b9e655cc6bb0f0ff5e93f27eef41c3053f3f93545bfd6e264fb41c49bfd5e2dc7b16e57c1d57210ff3be66146af4487fadc3aaae7e08b7fade4616e51a358309)
(k 7 10 0x5e98441e432908130a52930a911a49a8d7e2a4a35b8bd57a2428d123da0e3fc51c8d7a9d122244608fe8156855cf51a3fc1833d46aac5597a3fd1aa71465ba24ab3511b4d8a76082361e43d1b4faf59622d272ab1b5f84dcff45ccc2aa8b9b8cb20c60a4dff271e67fc3d6e0b7988cb3fe7e1fd83331821ff5583c6c989830f55883adc1069f56b05a675)))
(br 154
(br 132
(k 7 12 0x34c77a8c5eabc698d75788b0ad3053ed3196699fc69917498feaf1823bc772fccb3f8f344a8d03370c16b846902a35f88d0b54d93e5395e51af4578ad8b97a3a9e6a577c6c5794e137799ecc126e20de6a53f820d173f1a68da7c3ce7e7f3aaac14a8b5b849ceab71aebf4984993f1b1fd964cc11683529831b5584f95a9312746c1a67b1952a0d5eff)
(br 144
(k 7 11 0x2dcbf16e5fcfc51b045b98257bbc1132ba354669c1c6b860a8d7e22e3a9ae79a95de83c6c0bd1de7552a2d6e0eab71aec14991b6585297a8314a9357bfc34d1b468ea0f3469fc698fb9f9d4f60cb44de68d2265f94e419d5820839f9fcaf0fb35e665791327e99a373d41bfc44cfef30ff3ee661fe8b419d54a0aaccdfe83266234a1a5c4c3f93e48a9c2358217f334584fb5cff8d85f29c95699d60eab)
(k 5 7 0xa53fc5f9562ad4a4cca35e85fccc17f0755a44ea2945fbce231b)))
(br 82
(br 136
(k 6 8 0x17e9d2123cd472c73f90aac48c7995b3f81cdc1972b8785acae061c45fa0c4fd5649a9ccb90bfc2fd325585aafde71b)
(br 132
(k 6 10 0x3aaac3ac8487c7c2bdde2fcaf4e87990651106799c49988b9f871144fe8f9d420e428f9a5562664fa8f2112665c9dff4d13a2671749e6e26f1947d5643c9f45cab3ce3759)
(k 7 12 0x9b55937398ff91c0c26d061ccd3429161c53a4985fbbcea27454a64abacc6ca690348e8248e361c432ca720ca229c83348f33887120ca73ad344183f95e87a0ce214e5fc0d1b3ad05561deaf03abbca75ba2c20d5e931ae40c933887322d1b5394d057944e36541aac87b2dff21)))
(k 7 12 0x2bd32146bf46ca44c91a48d3f5fc443053a9490229e4627c91a9c48d3ecb7faf43fc22dfeb79090f46c5bc86822367fa7c48cb78190932dfea710203fa0ecb215b9feab5e9031825bc3c116bf3054e5589fa0cc12469fa656f219488d85f81afc2f87faa4f6b7889d415665bfc8d956196897fc257a3fccb9491b07549865a6c22dfea7469b440e6e8d84f9d4a732c937f8a70a7459367514e8d559ee22b5)))))))
(br 138
(br 125
(br 136
(k 7 11 0xab0c74c94f2671d51d56a9056996b52fcc632cc32564186556abd522fc5fc6c8ba56af4d92b12a4cc7447d2e819d40a33757ab56e931566196e2fcb70cbb191e49936b53a820d495596e61d8e5619733152c32dc9995f95abc5495e61b1e3a0c363a5495a7e8316e264a322e9320d5e11c5d61cdd5a7f)
(br 142
(br 73
(k 7 10 0x30cb711e5b92d9a93744dde4d4b7a5a8c658ef5f875264ab5bccc0a551a3d8628d7e204329d4968f2995bc9c2574b16f33af8ab1e452e6e519a9450d24c9036122d17939174dc484a39ba8b270a24cccddeaf051b2cc347935132a922e9b5792709139a6d7e14628932af1323aafddf1b)
(br 63
(k 7 12 0x2fc958a9145168b8a11948714517778a31cd32af14a2bce62648b8caa547860c9c3bec2ad26e4dddea304ccdddeaf40b0c61831933330ea4cb0d1e28cc340adc9a881294b714252cd55e212b715f51ec33599aac558654b56e25ab7898ad2a44b55a8105d1455e96a6586c7)
(k 7 11 0x2963629546bf0ef2a4549de831dea352abc23cef518a90205475b9bbbd5e2a5358db0c4b95e998a926499abc7786932a8e6eb7099579522644ccb457952655bb1c28d7e49c51bbd5e152c712751afcaf4c852aa5569d)))
(k 7 11 0x31c49abc4ecfe0ba7fa3926ab093579560ba7f63ab43f95619c831fd8eb70ab3f8b715a6195659d035b9fede2329d1fd7e49cef1dec3048a3d16b70e627e9151afe4649cef8ba942669f9fd562bd2a2ac83508af0ea7f56851b0c51adc8dafc8d841cce56af11e20473578735f919618af152578915fccc9c9225685141cfd567f1865f9560a32b20cad5785f9d51711e5f95eab8da4d4b35)))
(br 129
(br 136
(k 7 11 0x1570f2b4d721e5f9ae2bcab53e575f0c73a832a4cc730d5a2ae1e30c49d3ca7d7e56256936baa42ad4a2ad32264e615a6ba2d6a15e8308357ab4206bf2b15e5489ba566556b5d262944d9d4ad2b6d70792d4ea56aad4eb727e23e1e15e830af0fec34788b2ad4ead9b84cadc8795aab2742ae1e186ab56a9e0e0b24d9fc4d8c32b51e934c65629c29d16b712b57a4daed3)
(br 148
(br 76
(k 6 12 0xbf12629c48afd3630cbf2bdde2bda7530c75694724d563bd7e7712287a8c1068b26c2ad3b41cee5f9fca70b6a292bb1a4eaa2b4919688329c7f1d424d165593b2da4632b7)
(k 7 10 0xab2bc48afc2b55e244ad61bbc57982d309da0c45b5d464d85d254913f8910ba96ab4308d760a5416c2d568ab4899526b70778ef8ca4d861226f1a624632935384db4d6a09d3f96b470b54797e935580b7194d88f2fd3f55a44499562326722d369508f24cfe0b66145a32ad048cc4ad4589369ad56e75))
(br 76
(k 6 11 0x17f3b048e333b58d7e2267f29d865ba445f95e5588f3bd6e48c3fadc9363cac4795e20c9b5b8830ce9695e9b638af0ba7f2c6a7a272f55d1c3f8d35393a2267f14e3fadd5613b2e9fd8ead)
(k 7 11 0x233474ac2dd16518c31aea33f9260839dd1c5fcace7371093f9de4bd3b0b53acf5a6126d716e5f9d472025a0e12b730c6195e9d8fd1734a3c519a61fca357877a8c958a9166aa9b5fa742a4bf9d8a92967f2dd221134dcba7f5689b9fc4e922339133fcbe8e4f656ab))))
(br 131
(br 105
(k 7 12 0x1567f09d23c9512b35558955b84a95ab712b44cfeab40ca412cea2e83ba75026189729c952a56f1d0ab5a856a2cc307956aad4e4ec4428e520f29d28e3a4ac9d1ac56a9e22222a76188b23b4b252399132b0eaab5ba6416a7519c3f94e5112b3faae6a2aa7521c539463a2bc9729cab8b855a9d1716a1a41d672569454f35a994b117a593b1d0ab3486bad51335518a2ccd2b28453ad622a5)
(k 7 11 0x25ab714b1fd1d4a56e810519da941be528e91d22d6e9926a8e8bf4c85acd49d52c6c40a3a1c4639a857a943f96f2916f1d12e4593e2bc2b4ee45dbc1de5e15a77b7cccff3589aac29499a8c99881073a3a64a595abdde11657946a554895cfc9a89994ccd6e0a557cec9aa220eb353bcb794957330a59ac6d4ec3))
(k 6 8 0x63c4c2b5271b26a8b9964d49bc5da6898a32d4ad8da9431c3dcdd86152932dc45e6ea5658a3146a50cb0a2a3aa9559e8a318c75a4a4e371d))))
(br 83
(br 129
(br 148
(k 7 11 0x20c4ab5c5aab4699365b84dafd06568550da44a54b76b84657e8548a641de4dd550a0de2256e9b2ae1e2dc369129b6baf45fa1e488d74a855b4c9eb5c915a9233fc8d8ff91a449f9a70f08b1ed6e5ab5e4a8d092309822aa2dcd35ac8e425d426c9d22cd3918ab22cd383d542dd164fd0769ad61a5045120e0f65bcfc5bc1ce624c512fe471916e69ad68a75)
(br 158
(br 82
(k 7 10 0x2ac5b9de2ae32731567f2328888f09e931fe42d31238690d1fe9fc8e321fe77c8e42242c1123484e6b72be8e8312548c60cec86a6da634c699194467e2666260d0d570f22248e1a434428b494517238cab410d37a365b246868b58d9ada6282a6c85194451646c8dc3536d7)
(k 7 9 0x35e4a243234c4ea4845bc969a9916e55885418b5568992dc23d1ab56b839a7e3d84d9174591adc6b936a18a2c8da6b53ac44619362467fa1426e467f9d48ca4347418869ec4ea1a9b26260aae1e27e7fadc224de5b8778de7391a6daebd))
(k 6 8 0x3d9d54d0eea521e6baf45550f35d7b2d0ab528a52f5061feab87845a94bd6bc943a8ff27496aad5a2ae1e22daf11)))
(br 127
(br 101
(k 5 7 0x123119236521d67a47494a3ac127a4a6873f39c6c9f93fa1a4648e530f)
(k 7 11 0x973b88d2dc35cad289273545ccc60c3c4b89ec75119f88b16a97469254f63241cc14fc6095b2df07998c189a2c528633a97a0ea8d0ea715aa5e6b1b15e8494d2651d23a7523b4b0ea4693f304feab1110c63ac74f62b44a8ea3bc769625d57099991f2520c6759aa3b070719fd0c48a3a2444648d94decb620c911199a93d8e9d4e24a51313548c7e429717a4d4c64fe7a94abe36c3))
(br 131
(br 105
(k 7 9 0x1213aa3614f90a327555cd4568ea4e90f55c443a93a8683aa95164448693b1da5a3621aa515a484eb3521f1112d3fa1e4b6971d55c7c468992365a25ab74588ea1e952d48e8aa9fe86879d55623a75047cd4eaab28a992363729)
(k 7 11 0x11121f2926a4753223a9aca57b1b045cbc5be6a7f99896ca61e14b5947446ca423c5f2fe668992e27cbf39cd636ab0a323288abc734a418284cd4eaab998bd11a5e8ea272752b63f354741d63246ca636c3))
(k 5 7 0x30c22e9dcf55352b4c5e8bd4f66a2f4a517a52cf63b1b))))
(br 78
(br 148
(k 7 11 0x43d13468ef5697e2ad82f312e60897306362ac93a368790f91af4938ab27e3687b0596ff09326d7e1feab156bd24aa6abcf6234af15ebd44823e4a8d092a8d1abf0933fcbd2064aab60c0c40d7e5784657e9910311d216ab1b5fa3481a3646d7ebd518554eb03041c6d03aaa3417a3fceb458d84192b550eb4581c65560eaab2bda707)
(br 143
(k 7 11 0x974cb2c931f651ab4196fb63a0eab08daaca383afc11aa311acb2ac83b4e3ac10d74d87fa1287a243fcf34fb047d9e697658f332c4cdfe43de6c126679c1d564649524a65b0546bd043ce68f22ca31de4da5d9626c3f9c5563cc9ca3a879e6ab34c84a3a4651d3fc8ec251ecb608799f647612a30a37dc9c888fba0c6d7ea5)
(br 82
(k 7 10 0x2330320ed327a475f647612232fb42428c2063a9784bbd7acb10f79887109b29fd0624a90a3271125879192c91d84843d1b1d79b04eeab0d3878fb8e9036b895a0eab34c9095584a228cc0c50632888ef8ebed06af1e646479c441cd9677c75f628c65a0c469433beaa3bcb2a228d9ea4af38481651b4d50479c2479c44a2c642ad064465648c91a8dae3bd552228d79c9606bf)
(k 7 12 0x819fe15703a6923246fb8c90392a64779960a963892a357ef332c46902ab8488915e9717e28e7555b043bd8e3bd7f237d8bf2bc20c41b1ca93d88d60aadff1d0f611ef3498514f6f365945568515f617de617cffa6b1c255f63cd969741d5640cfb41d5e1e7075fc44579072fd463ec3f88177c2596243551ff252067fa13510fe5783bc3cfb4b87f60a0e495ff4314583c6556bd))))
(br 73
(br 148
(k 7 12 0x16a25e5a2fe3619689ad469847ad56e5fc8e424861af30b5658b52be2611b1360a4615b2308b2d64660b2e4e234ef1972323224aab46b0636ff15e6996e468af8681d5222455ab72bc579a6b51465b8d7578755aa269a24a4a9194cadc5faacad112569452b4d74cabcb598839adcb50d75bbfc4856eef09135d465091b5aafe46254559d44acd746c958303)
(k 7 11 0x1562968ab56984bade4e2fe3614b1b86bcc609866591d15a52932474eb2b14a47582cb9382ae6ac10754f632928cb2ae6aa513d1d54b118dbfc88860ce4f3998295ff191822dca5305ff1d938568754f54b4111952cd43a9e656c4636fb07527cada68c727cad35e22284ab18e609d4698ad2dcab9998e951171d58628d33659a655a963b09))
(k 7 13 0x11b4cc9f43d7a4ccb731e3acb34c14b33266a331e3ac312e14b394ac4ae4f1d45852cd5258d9090c38ec9c529254793f1b65bfc9a93328c9ac6d864d45b94b0d69c1c2b72923a92a6c2de4ad323a242b794b2e1e58c4dc3c295871b0815b94ad386bcc12eb75e94a17ea52f4b730d074e48dbce6a2f6124cca3186518c37fc9c1d5525bb1e3afb))))))))
(br 132
(br 88
(br 121
(br 146
(br 105
(k 7 12 0x7f5196e498b74453f3108b3f8694fa948790d4a481cdcfe2253e9b126444f224cda27e4625e9327d1252b2c949294599605f1fd428b08b5090f3ba3557070ab978fe2149748d3ed7025e6649d363641c8951c8da4e52ef)
(br 94
(k 6 10 0x3f9de1fe9b6b5644dcfe7784499c971b47f4dd1c4dd1341c41cce41d1e8d12e9fa6e8e51e16ab077cccf713a479fe9a23d02aca46cb15625d36d7)
(br 50
(k 7 11 0x6b46d0b2669f85cd95591df29a5899bbe36a311e1fe2677853526ef85b1c25c7f89a0e20e6b4787f52ddec321e638a5c4cfe21e3fc4c2367ed73693310f3bc4c3893346b5d2e56481a360eab1ee27e1631dde24c8941cfecb)
(br 182
(k 7 10 0x63a244b9866ba1431e5232cc7b293a09f41b5d0a5112e41c2acc72fc44ba35c63a2485b2cb431cda26d2e1a463956659b4fe20463a244da5d232aa8425c7f409074cd1b478ef1fc4b8fe8f5b92f23d3f11e972623591f0755897c4c8f216ef63855ccc4d9566d1fc28a8c5189faae66976ba3446885136839744d8cb2acc7359ae1fd426da685b997292ac7788965b1ecab5)
(k 6 9 0x46d073bc9f9de81a6c4bd3677b0c8da1e4fc9fa5d360ee8d83aac13a7f9989f8789b1dc7f7bb2c3591b5189f25c8d5586d25d36d712723a0e30dde1313fccc4fc3c3f96ef76588da8c4baadae4f)))))
(br 134
(k 7 11 0xb507f20e91adcd34289b0e2971ae1c53665cfd235a8a926c9b9fcc726eb725e25b2f7bb2c32e7ad352d643883ed13619967f065c3e5a51e4291adc96a5e91b4d0b6519641cfe41d2369883a47553a8cb22683996b720e41d96d3428d3136974fd230ab6996e65c1d6b29)
(br 158
(br 82
(k 6 10 0x13746c0ee9fa4e7f7d88f77b0c4bd1687b2c1feae23c0e2c3ab9fdf61c55908f5a87146d35dec7236d3)
(k 7 12 0x3bc779a635d6f4d0e21ae8d34e2225d6f6509ba3727234a6bbd4608f4b8fefb3bd86204144fe93658971de6b93d6e46c4092946d26ef69a146585f1c5566389b778c718eef0d734d3659529518c749d6c11ea331e8e34c1a5dec74991b44cef5bd351223d2f0ab38cfc4d8ab31cd631cbe6bc4c63bbd2eb5))
(k 7 10 0xab32d0b038b1e4e31e4685bec69a8e94c1c42e6e196a196f298987f30cb728c977d9370cb5b9a72983a144fc5b9569712ec77d8cb29a8885f22c8fa3aac6988f559972983ad4988d6568ca63a162dccb34e0e1fc2f8ff571940e235c9e928586599b1df6a5))))
(br 86
(br 82
(k 7 11 0x7f08f3fea677a5c5347e464ea536068b12e9b1034cd1e11ea321a1951e7f22e761fc8b3a886a369326c8f8bb0c2af0d7b9fe0db0d2ae99a04ff4586f21a8708732bbd46cb1de2167f2768ba066e23e50bbe362073b13717868779973b7fb4c61877a3c1c48f9de85995f6875183bdf74d21c811d516c7)
(br 138
(br 166
(k 7 11 0x1defb0fe51b0c3bc3f87f77dbd864cc7f0b624cfe51d4d969d0791d5861fc3f9d596116b707f5bbec518fe45b0d1e0fec30933fb2cd30fb218659f68736a8ccb372268382dd9669a175521665a85df2908f19c8b25eae3be663bd190931f4c68ba85471b20e509074788b11ea325c5566e659fdf6ab20623685a8cc3146cb778a30fe77a2c41a3c22d426d25df6c7)
(br 154
(k 7 13 0xab999868b34c1f542a30d234c284fecb28c65b1c65aacfa21cab3c855a2c348c67f186838797da1c23df72d19669946639567d2a88b1fc339e4ea43089b0c4eb2dee6985b458c321a7f8a194956cb1164993655b4cfe3bcab07145b2d8e5f0ab34cf2388fb34cea97)
(k 7 11 0x49cd322e3ed561f6793adb40c347869c0d56799887daae5b690968d328d3150db450d444be2634e4a34e0e77da4658659a70d7fa0e08b24e6ed318e51c2ddf552e8559967f25c8d996778d383d54eb29)))
(br 154
(k 7 11 0x21e63c4c4965218f3744def2321e2ac2ae66cb3f8275296598655ccd160feab0cb5087f55d5ca751865a8c51a668b69c1c8987155899b5cc72ac4368e998711d5ae63957573fdf646c2acaa7912946dde4edfe850fe999d5a697)
(k 7 13 0x435a697196619a69492996c1c2f877b4d2e83d348da4650c3ed0b1b4b91f4b60e077a147569a5c69c1e521dec332c77a9cd312e7d9d4838fb4b9969b552524a64625255a849d95628cab26cd394974da10f6194669d6432dde2148b69ca60e44cab0ab4a48ad34b92d1de20c7f69a846199630c8dc654e46cb969a143f8f71334f90649b4c7f31cbe28c872366595693368d34b9969b25))))
(br 107
(br 81
(br 125
(k 7 9 0x86aca91a224dc5bc6e9a850ab46c4bc467a86ad40c655cce0e0c71b0e2ab4b90d46c8d956970a25588da5d0731d1c438c68d87155cceaf350779571b22686a37399a93713f3bcfb1ba691b27e36cde2315)
(k 7 9 0x2e492a2aadca49b97252c8ad6e52d30b54969a10325949332528b8c75b0c623652979a81f4c73526b1726292aab298ac6c88a3641d0d11ba6a233d5a8b94dd23049cfcef3691b83ca64a2526b2229b0894fcefa6c6e2b03))
(k 7 12 0x4d5112167da4c579fe4b877a9c919129f09299a5e36d30495118aa6e065353545428eb5a68b55ea2a9b12eab04d666ab4b8af40e2b117da3c214279d4bd9a9358a9a60e335133143999c52e04bcd6667157bec99b4d57071290368fb1594c2c42a2afb49824b2985a4c9f698af1de8abec9292307385d35295a91105b19c731b66f4d0da4956b298ac0d36b7))
(br 135
(k 7 11 0x89adc26d6ec3085a9d6ed308f619a6ff26a85894b0d6e28cd3094a173151852a15a7358d8d346c27f1b5198669ca42631b4a4c751c2e4aef1298d9860a38dca5a707041c2e6a25e9da95238685e957431a72308391c2e4a49492a244790d4a53731136435064ed1ea57b84d91e23d4b5910b29069266a59fe53252162173141d7a2e52969cd5decb)
(br 79
(k 7 12 0x22aaf16af70b5214ef0779450a1f56b29115578b97ba6d6f0b2ac5c86594892a945567292a6e94c56164a48a889294d6af8da8c89a3e7f84ce6aa6bbe3646d4644d1f2770d106ff5bb4c909230858cc851641cfe20d432724a64b23639231424f506a50ff15699430b650c1969b6390c6c9d893c565219507454ff33133839571954a2751922e24e52658aa8c408894565253531295158d9157fb4ddecb)
(br 65
(br 170
(br 131
(k 6 8 0x4a438aac486362528b25255bfe66c30ff458ff8db4c699461472999b2c25d865b94611b9aabc55bfe66266b75362afb)
(k 7 11 0x2767fb0c7d986057cce9aef698ef14d5791563956fb47c6c22b298d915236a5858329570b48c91c551b7da8c858d342dfe15e51c2dde25c8d9dea50754b91b42d3352bfc9d8c7a6c55f6b727626a52c96661424e94b2585844cd5232461466a8529431e466516f53c38a163fcfe9b157d8948eb3124e34e668d843a8e16a52531577892cfd232762770d3be531508b9389f9de45d5d219aa95fecb))
(br 163
(br 146
(k 5 9 0x55a36c342cd304dadd86698b785bdc0b723e668b20f3b619076989ba8e16ef)
(br 138
(k 7 11 0xd31f6ab0fe3ecef618444fefb0ff035598e8f11340d3b42e6214b034789326cfa40e1a22c970c63a939869fc5352ec77dadc44e5e16e5d1c60e4dc1fd431327655c1e9a88828b1c3f91eab7d91340cfb42ddea3)
(k 7 9 0x23c31df686adc2ddf63ee7a40d1b16efb8690344d0716e16f0383c345bbeeca8513b839f61f7111f71b9e8fb20f6586a943ec3ed468da151246d130abadcea2dd0afb4b8fb29cff1ded35285b666c31333f8976196e2ad46fb34e0f35)))
(br 125
(k 7 10 0x86a224ce9a2233d3feca852162de7a868ca7fa947b85f11b57c1c97998a49338cd4c48e66c7436ae32c5b957337fcd4233335787f30c3faac88b1d1e3dc999fcc765816d5e4bd5c5792f3326e23e667f31d6e1f45d0bb190922acbb2d29a9aa4651222919954715)
(k 7 10 0x1135bb4c4c56f0b216ab98e99b2c11f5b46d866995630c8db4e0e41d1527e55d5c92b1d96ff0cb46d0b3fd0a46c97099a8e37079a93b0a183ca50b9285b9471332c535536583ecd52951c6c51c2e2aef))))
(br 58
(br 163
(k 7 11 0x12e53b4c3b94ec32064d899bed03559433ed868f11e29da610d38a2c38a5c1ad0d42a9c90a668f6187f2347fa1a9710d3b94e8b025c7f8abee666190d81a3d570724631a263bc869dc8f21aa78188b0ef45a24970c77d9dea1a3ca7619a644cef1164bbecb296a868869b43ea1ab58ac0d36b7)
(k 7 11 0x53b4cc30a725c8b699570e333618af045cd666ff55c1c638a191520e8acd666fb55877cccc761a3c4566623e461523ec56263bcab96b1306344d23ab9238abed363ec779f63fa33550fba6a533d18f0d618a525c86a9da6b711624689a2cd3226f7ab93141c30d137b89b69c54fe29c8a9fc3f9de8b0f232a3e6622c1ccca3ca3d8e0715494e8b2461ccab3be668f26d6acb))
(k 7 11 0xb723c22cab69c1c50d2393855926b58d85aa4cab6991f23f1b0934488752d0d2363b2c26d6e618b7699132168ba27571262968622e26c765bdc8a84a526b7858b931c8aca49290756e6a4d5298ac6c2d46544894d54a18ac2d4631c8aa0f296189b97256d07456524c50756c40927158da8da623e8ba53431364d5464c51549c6c1297f90ec74991551c2d96ef))))))))
(br 94
(br 123
(br 121
(k 7 10 0x4dd4a4ecb49b8509fd3b350fe0fe5aa674d448bf14acb4e887889206d29b5c89b30c1fc6d2d536bf13a5088f52b2e6f251a656d362b69b6584d6b69b9789f15b2d5129b1969726e8989d12e459ad96a5968970c22fcfea512e4f9694d84bed29b9ba244d8cb3fa764b0d)
(k 7 12 0x13ed30af2848ca9e7224a1ff439aa9e1e25c8f91e9f69b0420691bed134e42d6269f43d3613f1313e8f69adc465139a91742c4d4a58c9d6ae9991f4a444d434b94b2d11e50d3a276273507318d139aa165c830d4e47d0dfe4fe53250c34d8a70ee1dd029b23d4a10a3f8ea4d53b434bc361ecb))
(br 83
(br 129
(k 7 11 0x4f50d0c19ea944796e51983150b73066211e4c48fa6adcc19e90720eb78690da19d414a91c951e25f2551d23519194948f4345a9124967e83830aad4b435b91960c741ff3d23e361ff0b6088f236ff098c6d3f77a6d6ed7)
(k 7 10 0x21eb710f50b048fa86479831b11e41c87d0d196088d46636c308b8d93d039c2e87254361ecb0a5042c6442d12b539ade3643c3d9722e66a5bc2c4291a5092526694a1735878a12363b1b518c107b23e0e1133960abca303db053a41cc194c3d86ef))
(br 78
(br 121
(k 7 10 0x2ca1f6619972d52bbc5597e18c7f8384f50747b0c3993d4b8fecb28ddf3520e5f8bf35d1a196a119661d0cd73f8d707b47b0c25d4acb77c9452a267d89f1427f659031fc819463fa957e27c7b305af0b)
(br 101
(k 7 10 0x2328b1fc3f8939273fcd563998a551bbc49cfe24e7f28c464a19accddf390ef8aa16908a1bfcfe29460a041954aef51825c23ccaa352bbe671d0496869f8596521694c94859432848f99cd4a18730e74323e668fa95df0f)
(k 7 11 0xbf15e6ba6cc315e6b8d77d9154853343c9c8819df338ea1f2561a3c7d93340d5645447c744b90347a43472733343d87070a120cfb5593744c9aa2a99c1c45c7c8ebec87bbd86c114a8a90720e41ca55fc963a1ac99a370711f1511ea520645636204a585afc4d8cec37788a832a969a60c75f6a3)))
(br 133
(br 58
(k 7 11 0x2d66aef6ba6c12afb57956c101ccb99ab5d3e294989833555bcc4588b226779f6832554a47c1f4e65cbcd3e44c8327e0d69a60a34456c22be9a955587322c465df030fbb4a32af13177c3c81a2627a1127398c6ddeb54dadc5588796aef4d89a8ab3fe7b0f34c7f9fd3ecb)
(k 7 11 0x252509721b5314550292bbc8f9ae35e06b71dec113e4d460a05462849f7fb2c519361254d662a31829f142a59b82f93731136a514a3597eab850a964f1355bcc1aeb54d87dabd821fc6ba7c8189b8dafde620c8b1133ed1610f39bbc57bed06a50ff69a7c9287322cafab91b4964212539bbe1e1de735aa6d6e0419cd6ea52360feef87a6c46dde1fd1d7fa7d9689))
(br 138
(k 7 11 0x30c9393ecb0a52bd861cca50735aa5c9f65bbc4960665a6c5a94735c368d75aa6e0616b1d35c4cd5e4ba0c0a2b523e9a9b7d819d6a8b1cc9b27c8e93e9765adc4f8a1368af35c23dfe9f998b726c579373916ed75ab4c28c77b058623e6badc4e51d8f9ae8f0d7a4aa62ad492544791737a5c1c2849f609461ec6bd2d1eef69823ad3508d34fbfd9611eb70835b94655c1c1476183c745bb5e067f)
(k 6 7 0x8eadc3ed6e9b21e1fd4ac312e5b91b22d3e23d36d3142528ef5a9334fa1e1fd0f09777ccc7f93377ad63acb))))))
(br 82
(br 123
(br 121
(k 7 10 0x1335fa742d5961367f6183da17332d4619363d9fd7f3711616b433d8ada167b5f996c725a9a8c326abf9b81acfec31352d8febf4e85fa4c8b1166d63c4c4d939659372fc97897adb2c839690f1a72f929252fc69b2d1321e89a0e6b0d)
(br 101
(k 7 10 0x3fd3b1fe5fc2c92ccc8b8da233533ed0654e662329322f1312f499714bd6e7563ce44b5254453540869c5c2dcd61a11f4669a6d7f889a2d8ead0e64d92e274b7418ee6384fc999de3289cd4ea227359d80b64bd0d8669c362f0f)
(br 136
(k 6 9 0x10f21d0328656b0c7f89f9bb4c56845a3c9b69c7c4d54d4f4759b84dafc41b0d3a0ea9b63c4c5b98630cb74184191eb73a81966e7f30cb75683d9d444d164dab58efb)
(br 91
(k 6 9 0x830837dcd486a4a49443506fb0b50e27f8698f139acec31e26434c77d9d44949dc7da622a837d841c94359871f7f892a6c8fbec0a26b4589f4dc4d8f4d)
(k 7 11 0xd31fe28641bfc8f8193d08aa0ea655d173507f47d35f64dc879173fc34ff0a1c362f5911647dff4d6189ac4c21e069b1164db0d8ead1065f84fafe1620cbf7d843e6b1313a9ba0c3fc9d92a3244cff4de6aa729afb6186b085a7e6e830e6a709fa684193f259da3da6c1)))))
(br 133
(br 121
(br 99
(k 7 10 0x891774ecca1c46110e893dafc2fcdb1313a3789ba26ad0ca5095a38aac2f9ecfe0feab28c7b5fbec2866517e7b928afc844e8afcc51344cb41ee6624c8b1eebf25a68a18f7339a93711235a8c7d9254dcca8b27a9b8bb9ce86930895f9ee3aef)
(k 7 11 0x1a6cb0fe0fb44d132d49434e6a8e9123fcdd0208baa96a4f5254c512ef8dadc3f81de7b999fc47512a33283066e7da8c92c0d3a1366728c4dc9636bf0fb2fa1e1312864f132661de4e49e7efb3f87da26a322626f03929fd7eab))
(br 125
(k 7 12 0x77a8c47546bf0fe3a84cc833a87510651a6a2dfeb7077d35fe1463047fadea6304a39fa0e7228cef8e83fa1c750ea810ef499574cd06ff56abc578af099bfc7f41a2d6e1fc8b08acfcfe4755e83609960e33f0fe4e9dc2fcef1d07722b3f3fa0d4616f3328ca988aa0e7e7f56aac2d4ea040afcaf2267267518475134d2ac255164d9d56e21c5b94689146558bf43c759650cab286329d55ac7)
(br 119
(k 7 10 0x4998ead3044d89ba688e82d4a27331e9a9b3aadc2aaaf31e4a2bc92b1e3a51d1d23b1b23a1ad3e20d5e9d112c7a688331d0e4dc57c6e2ea31060774996f1d398752761e27c2757f1d0e627d3b4d0b555637171124ea1d4623a890a19de9a9316a56a1c499d58ecb)
(k 7 10 0x11b2b46096e3042fd4e3aadd062acc756d3463c745f844d34ab5b8ab4455a46cc7051a757eab8ec9455c7f5b8ad26a24e9ac114355add4e5f8d331c63c744187569a1e24d8f35658b723a5692643d0355a9c55afc4d455c76368784fa24936384fa4da6cb92869cf44855646d9610e49b2d8e13ecb69d340e64395d49b2d8e69c763eff))))
(br 138
(br 142
(br 125
(k 7 11 0x65a4d6a25e6611ec3186b73f83fcdd3346c8dc9d46770fe0b53aaa5962663faa55e2773348c75106ab5ba2c2fd9626ccb9184b56f49618328a28951b1c4f549549334f4638ff495bc0c18f37146618a349c9cb883db1e9b33658519449b93d5566616acb499d636ef)
(k 6 9 0xd308b6991b0a7aaa92ab81c1c5b9a62e227473a6cdc288933a90ec76592f8189ba921ac49a2e8f9ead4a4a844987545e6628c14546939bd5636ef))
(br 136
(k 6 9 0xa955b0ccb0a183856a2c3a95aab196938fb4c41d5b0316e2d44db1cb73a838a4c1966e28ce24cd067f0715a9d6721379a9fd5afb)
(br 154
(k 6 9 0x10d23283b0c2a67f83b4c34cb634d6a4358ecb09d31e26305a6266cb1465ac6d3e1a68da3c3fa855aef18e8d8c3838a32fccb041bfcfeb710e3ab1c51d5b8da270d9c919284439572d19655a4d5afb)
(br 125
(k 6 9 0xe31911b31d12b718e5aa0e08f3faad826582d491b1cce895b9d428e323f9de3bc7f61857947193bc7f6081fdfe895ba0c9b96f55889ce58e30dfe27e938feff3bd26ad)
(k 7 10 0x13315a9320c3f95241d1f5bb0c2dcabc64b58d85aa2e4e48c9363b2c4196754c3395a6b8f856d4e0e65b4c839074783fc1c3fa8c83afc549a6c12dd0634c5b834a3da6a7041c7e69479fd5b03206619a632d1b41851c6c1fd82d332d3e40c47b4c308d2c31fe8da9c65a4d5aef)))))
(br 143
(k 7 11 0x30c276768bb2c304ad9da2ed318e8d8ad6199627c65ab5a74d0b79d9a60739985aa25473727449943c1a76c734d971d0b731cea56851a7465b1e3a16a5f8a36188b558a3112cb63c74cafb03a95b1b558b72b586126c7658752b465a7da632cc3196d38889998ec31232469363b2c2d596d31f69988f32da663aae3aff)
(br 83
(k 7 12 0x8f87b0cd321e23c39b044ed1eb569c6c61861873a1c3d96ff16e464b58da2246d2511e3bcd36088f0e6595bd35114184ed1b5798655a3c3be7655adc2aeab8cb063a15686c751156c0c5690f20cad928a196e512ac2ae6b076183047fadeaa831fe226b744556ad0595557fd0d56286ab8cc7606276832b51d10e9d825abc931825a9ae36d322e0ea6b9d83aa1f073047b4e91d7fb0ddf33)
(br 125
(k 6 10 0x31ccb29a1fd5607b8ccd42c87fc1cafae255c6e6b5557a0c47877abcbf5198223c63afc5fbbd971d0be658ab63935194cb10e49bbd7ef3)
(k 7 10 0x24a20e0f5524b1d17e11a558eac383bfc2868f32d8629e236ce6b2de63d0d7e5554317f2516faa8f73583bcc0f647636af11d27e36bf518329ec22e8dd5c28e4a6535afde611e3dc3c752768388b60a0c24a7f3581851a329ed1ef3618751ecc313e22ea31ce3a79afc328f69a88b28d3e45d358786b4f4458f73579b0596ef)))))))
(br 136
(br 138
(br 125
(br 58
(k 6 8 0xff56aa56acb12a5495a42d6aaf0fe2555e42c329fd82274952b58e0e2a90cb49cd465c2d6aab26e35ca22166ba54f225cb78fa8f26c3fc55d3d9622d0315aaf9ba4d6ab7)
(k 7 12 0x2a42fd3654a744d53a4d55a549fc2a58657854ad4c32fc4e9524aabe3a13a4a982af418408d26199687568bf2bdae930fe498d725c935a91d35d2a0fe8f24d5a16a5698d02b71461973314699cde3a0aaa14189a9a49a9365d568a120460a0c2056a3291b4cd2a53e071d2662a67ed70c12e87f2dd3534ab52618e8325442cca31c96a6a7f569753aab))
(k 7 11 0xa7c2cb72163fd3e0d3478d342d4e659a4859a67ba065d568a3a66d30a10baad49c0daf25055ab58665856adc9f142ab1425688f32d6a936984f85a9d55ad37bc7c5b822d56ad285a62743aaac23d56d30479d51611e7555ade0707))
(br 123
(br 146
(k 7 13 0x5093ac334c5796f0b16e284b53d84a646b713a1ad6a509ec4a91a50b061611ac12d5a69f085996692164d996819484db0ca1b2d0ead0874a64626d8629c9b6984badd970f1024798e1368d5c80f6814db0cb707f40b2c8f0f6c75689b10234d72639ac4b88d3da3d6a31c69ad49187f3dafd4232c3db1cb92fd3af3)
(br 154
(k 6 11 0x4991a5b9027f2d40fecb9493a9705696c4a881568bf509fc27e62b5948af30d3a7b0d34f96d9984688d50ca465a74fec131c6392e31cf6fb)
(k 7 12 0x9d254b52b42b4b72f92e254b53da7c5b98e5abcc2750656bec2fcc322679adc60b4d020febf2dca74689f43cad3cc878b731de68d4a84c51f4f92f0ff659f669c7d6e7918e17263c4c26d8efb5ba34ea0ad2dd264d8f71315afb1023a92687b2c2e44fa0662d33cd6b3d)))
(br 133
(br 125
(k 6 9 0x950ad3d8459373d5aaac5b8b5559468d0f3659560f39faad1627eab2b49f97ef35191d35c8716aab57a4c3d9829aa745b93155860aac7fadd1607b4a936b72869ba7e98aad8e4d491c755e75)
(k 7 9 0x143638bf998d7698a1069a4dae8d60c944a8ea5a8bf4f463983431362ac5d53ab42e54e29d6e1736513760cf4508b746ca526d792c0c998bf3f827cab3fb041069f608c14c57ea331e26252b52e4ab0a151afc5fb1ca793e5f82eab4bf3fcc64af3))
(br 83
(k 6 8 0x18eb649483cd5568db0ccb0b53a93f16f3341e3a1562ec94948ab1d67ab5568d326c11b47b4d6a8d2ddaf03)
(br 78
(k 7 11 0xf32870715e5488e9d5561dc47b1cbf46bec304ea31e3a30ccb7fc7c6387f2fd823d887bcc2e45f86b50d5623d876d79cce0e2bc8d1968387f8bec72bcf6ab7dcd45795a20cbf5590f6582eab60620e7f21e9b1075f9568d186558569fd965fccde725)
(k 6 11 0x4d5030b72bcea569ae35cc70c16598e6b9fc63d3c0f7355198ebf79c4c35e6611a4db5e064cc5fc0c4dd6f3f79c94182ab2dcea569338e91b3ec92b05ff1f))))))
(br 142
(br 58
(br 96
(k 6 10 0x16e69a2a8f91f4ccaf15ec307f4e94723e99a4d52ab23eb77dd547d8ab30cd38fa343ecd38f8a71563eccb4ed56660af7da561719)
(br 86
(br 90
(k 5 8 0xd340c77877c547b4d93f0b156698ab81a9c6594e32e3e11f1525dde12eef2acaf0fe4bb2df693)
(k 7 12 0x61883b0d4e48e167912e8387dccc91c2e6b1915731e1624cfb99877ccc77c2c40d4e22c8324cab859b67e1f70b47e461ded332c879def33ed2e196619a62de06a747e0f55045c2d1b23624e66cb7791b1264dd3377b2df640c9bb4cc38386984ceaa9365865d5586ef13349becca20669c1c61bbc61becf315))
(br 91
(br 90
(k 6 9 0x4ba2aef047c0e2a40d4f0721626d0315333266938abec7d9de21679926ef9f8156937dcccd31f7038acf48f94f0d)
(k 7 11 0x13e4fd2311a3c9ed370b0f62bd129313f41e0669a9c34e3e224a6cf61629b3d4354e35cfb8a85ca4c89534458b92ad264b9c6aaa92467783ca9e0e18e890725c8c7448ab2bc9734d5485c669a41c9fa2a455f68f87f8392f5514e5361719249153ed1f0c340cd353c1cab23e9712e8d1567fc64e295))
(k 7 11 0x7d91530d3aaf2e43ec1a7378abbd26b51a63ec53c0cd355838aac8aa3ea9206388952351ea761c1c3bcfb638fb41d5634c49b1cab5c96af307db1c7f88abed8e9d5589f21a8fa4c8c95723e7f4cc53a3f0faab0d520ce47d8e3fa7c99899bbcfe47c0cb0b3dbbd8e935c89711f8689711f44a2a4bcf48a92f55778455de8daa4977da4d6acb))))
(br 70
(br 83
(k 6 9 0x10334c81a3646eb691b0c30e4a30c8f1872946ddea323628c51c6dde2d6061ff0b30cab1292ae4b039f88f116ff4ee46b71a628e2e96f5516f252d60707)
(br 133
(k 7 10 0x31c5f92518eef49d345a8930fe7b5fcfc3ec3d89519512ef12731d1291c957ea31f67783f94626d8e95206639fe26ca377ad5121363cd4627aaabcd26ef9f8a391adc3ed2a126d72fc5faac2ad466bc0e4ac1)
(k 7 11 0xa31825b8ef51b0c5196e17e5bbcc28d7e5bc6d2a0b777c6c25e5e2fcb735e7ef30ab2dcb5a685bb5e7e2fcd760c0e4a30c60b4c60bee3e931f625d333ede611b47d46bf838c19a8b907b79b1c40d4612335ccde6bf044a0ebf51b0c30636266c141e0679aae4a9d)))
(br 64
(br 138
(k 6 9 0x3fade0640da70718627f0781a162dc479422dcad22eb5aaa4e36ef236569820ef2ca8cc11dead618c7093568a324d6a635b8c717ea3103839fc15f378da4d56fb)
(k 7 12 0x146c316a32d1b27ef327f03928957792312e6393f5aa66246c77fb2c60b4c5a982fb8fa4c2b5de1864cd5755107559862aa864a3bd0715e559c499a3e12399a8d5e23f3f41d562463da8ccb50c9491a0ead196618d747cfb23f2d51b052a9d0651deaf12a92afd4632cf35a84a96a10eb56595a2e4ad2d5e62545aaaaf35bbbe7e32ca33ec518fb65a1e464b5830b))
(br 73
(k 7 12 0x49432aa4519e6658a34d4368cb3f87b51c957e49582a124a1fc1fe5297328ef03fb2dde7d9962aad01df3f39916cb1de3bd3ea35f9151de7da8d5e0ff9198c8aaacf35b881a167dabca356a547990353846e5285bfd9632ca786a3e25c5b99679a24142a32b6362c3332ab1b65c55de12f3d1e642d965356e8915e2ad6e3fc8da66ef65c55f6b5)
(k 7 10 0xad0f6a130465881c1c65bed56056a3e070732c559965abed6f1515e608a325a95079beccb4b8929df0b51ad56e8915a4a96a69822c8f8aaa4ad085a36a332d12b508f6988db5d46955b82d6871b16e56983330c17f8955bc0d56a7)))))
(br 148
(br 70
(br 146
(br 121
(k 7 11 0xbf2dc8904db4d6a26d6e26d7ef718e26c6b284c755851c8c142ab4ed47075fa74156731566d1fc478f6c70da3d91ea35f8d3156274559cd7e6bccc3db1d72214970fe1dea7cc5234fcda955b89b17e6b08136a3d6a93)
(k 7 13 0xd3216ab3bcf741c30d4e1ff035589b2ad6e13abf51855adca36393f18e51c8d07306722745bbde8e8304cc35bdcc791adc7b97ec1858bf518c155823dfeb71ee49b05a69f15629c26d4e55a758629cf7698ef85c3c5582ad6e93698b777848c91afd469d16ea706d5197228d8229c9b17e7f9df0b5ba4e06d7))
(br 154
(k 7 12 0x28c859fc9c8c7a68d3608bf16e5597c56e722dca331e9a8910a970ab4f97e2acf73f8bf51a1ec115611b49a8cf75f9ede71317e5183f9ec3da8c6b98e69ae5e646ca7116639470b5b879a36a330c5b84eafd470b60bbc28d7e56cb6b05861feb6b05562acc334d4f07)
(k 7 10 0x69adcc10b55b9820b760a54b579c4c5f849aa5e61e6955b861aa49f2dca360bbc1035f8a361957554e8aac0d4f070d324d6a51828d26bf0639d526b90d736ad5e62736514ea78f37b8c71467995d129523e4c47ba074d89ad56e1264b94eb9236c309f8d87b79afc778ef9f87f14f03989133bd2eb74283ac0c4f96f0b47c3de8e27ca3499035b90b130c3548d34f84fc2d6e51bbd833d)))
(br 58
(br 90
(k 7 12 0x44c1eda626c81c4cd3498a189b24e270355ab41aed31432b5366bc0e6e34c2b68650daf035389b22a29c2ca6c7da694d569af0389adc24e1a12ead097afa66937bb2c3681a69b36a4e1af31e6658a76988f29d5707)
(br 170
(k 7 11 0x236b713e42d6ef3123a196e0c734d725bc8de643c275ff151072365c34608a73fc4b982d35b89329ab73fd971f1966998632d1b49828c2d6e152f3152cb1334990b4a952b798856b2cb74b8cb30c6990361a9d822b461b043fd5acb2068d8ad2a616b78abbc658f30a78db4c4ab2d6e0ef5788354a744edde51cb781a9d8640c6996e40d5aa72668d854c3de681a755707)
(k 7 11 0x2ac25556f309555972cb1031e683cd5154aadc27e1640d6e44d079ab0425455936b97983cd3aab07f4fae59651c3fa4cd30d383cd58229c86a6ab91033cd35454923cc81b5d0747e9a4d582955b9440a961c1ccb15230ddec107f898c332dde83ab62a65)))
(br 90
(k 6 10 0x3cccb0cb4b94689085a2ab741da6559e620ef3659fc6585b8b792c2d1b4f90334d1f16f130b71fd317bb2d5a4fc1ee6abf23c5f9234fd970d10d36c4de693)
(br 138
(k 7 12 0x30cab15e55a3c1272513b3908da553ebf77a8c929254f87f6badc51849abcab1dea34188d89899616a307f77b4d3e1dea36bb041567f0ab2dcd39b9ae3de262bdde930a34989328cd32acfe652ea6aad)
(br 146
(br 80
(k 6 9 0x61bdc08a7f839070f69b13343ca383bbd869d1963cd5635c5187b3fbcd7e930935595e35c3f88951bcd7f0b)
(br 170
(k 7 10 0x15a2dd130b079a544d92b0b5b8c332c9b56bdc5c95a2243bcd7519ec4cd968da06c12164d96e16f0b26d5e16ef351c8d2a3bc1fd5a0fead579470b32a4c778c148d075f8cb5689b1dec324683a8d5e32cc141d569d)
(k 7 10 0xf71969d103499eead0f7275863dc9d65a170f216d71721fd565b83fab43faacb727849ab4b913aab3dbcc2e4c18592632c9b3bd3a216b732dee136c313acb14665c2e1e2acb7126b97985196e9315e55a75ae51)))
(br 154
(k 7 11 0x34c3fb2c03fd0cf7135698226260ab596f7113ad87b8589c93e938d81fd3eb96589524d6e568cb146c304aa7cad51c2d82ef0b92e95b3bc91c4e720a13dafcb742869a149d1fc44cd7196ef4e93f3f9ed5a0fe43edb133bd82f31e612a3fab435b059610aaf12aa30efad8474aab4c161899bfc17de6899fd5707)
(k 6 12 0x60a7c60bdc56a4c87869996c14fd9432c91a3e25ddeb741cf31e68521e2870b32cd34f9e6c12b65a951de659725698217265bdc26cef61a744f9e632cef56a4d0a12e60bbc4ec1d2b55)))))))
(br 70
(br 123
(k 5 8 0x7d90b4ed197f9133ed8eb718669b046389d31e26f3)
(k 7 13 0x2367f972d70ff8dafc83aac839dec315641d7efb1566197e5c838aaeda2e5f6236bf2e5de2fc7b92bcc4e97216b3d8d90730dfea717e31cef518890c218eef1066bbfd134d27204d9ce3663bbc6b8a2ffa69d498aad6e2e469aac28c28ddf575b8a3639a68907f5588d956a35f85a97255becef639ede609f51c4c79afc79b5c5b879a049d51bbd830b))
(br 123
(k 6 9 0x3ccaf0bf79996b522661b04978f344ccb2f8c322665c5c26e7f6198ef33d8d332d82ad0f35f8569e72565879ad55331e262b5f6b7)
(br 133
(k 6 11 0x5bb5c60b2cab115568872d4512371751889659151133b5b88ba8d82ef1561264d9d4ab5b9961567b56bec878fe639a62745f9725aa4cab3d85192ab72d51212d4f946ef0bf51c4d82f3)
(k 7 11 0x18e7b77b2c46d46146ef65b0413f1b51afc7dabc5fa263ce0e1ec579470710e51b05dec30ad1edf643c7f3ec3f8c251a3692d5c7b3fe0eab1a630c568ad55b4e0e31c9c98256b0c5a87f6089356b4c284b52b5271b7786bc1c518ab508a32ac935ace424e3683ab5f715))))))))))
(br 123
(br 136
(br 117
(br 121
(k 6 8 0x5cc7c24c2f94341a7e26c70a93bb0c2c4fe2968f1264dcfe2e1262829b4384cab4b13fcfe3ecb0fe286a2a7ca54d9521334b0fe9b12d52a0e16bf)
(br 86
(k 6 9 0x44c830494fe998990649c4f47c93bfc3a9fd26cb13e2731f273273a91f32e2ed31965391f43814e9da1c9532c3)
(k 7 12 0x1729b20cc30b1126b50f249d26b93ab2c4a45494a9d252754cafc17e53a153214e49ae4ea22e9325c8723d35031ca73fa65068503fa6c8f21d9625da67558841cf45f9d465906b152ce41729b23c83a1841a6626139afa9c830f647ad5a607bafd0c57cf7132262a49da1a0ca183a90b4ed0d062149d28a7589a657e9f)))
(br 82
(br 121
(k 6 10 0x11f18b2517f2d0da63865a28bf26c83514899135fa3e7f24ce44e88326d8a2fcc71fc5f98ec5508639341ed0b26d7e7f17e9d0fe1fd866387f5fb165a990b59a8419fe622d47f11e65b1e5aa9)
(br 156
(k 7 12 0x11718e991325f8fe638bf31c5f9fd270b226498754185154fa9a26835b9135f91363bec4e88316e6d3a826d3abf10e8bac4b7a284cc4c3aa4d8ecb15a65883071a28fec54cb0c539456592744ca2b2cab8ff0b4184da267b23d8ad3)
(k 7 11 0x9d31633692a45b97e2de8a2fcc33fa642dcbf32e3218e5f96f0b10626d8e5bc0c4bd6e5fbec5a93736b2ed2750754987b4190e89862c64a969a7c498d38b8348eb6910b3ed266189b29da66598632063c4c63c0cc362da532ad)))
(br 75
(k 7 9 0x588ea5aadc56849ce4ea1072f44d6efb04cb15f68984cc6c10a7f4cbed06c30b9418ea2643f8794668a75568755ab2c5893e0793aab432ceb393f87536b4c1361ac9ba2c7c1375b8fc4d6e058a6eb71f6983b9fc515725496b1707f2d67e2d2ad2e4b5a2c7d96f3)
(br 152
(br 54
(k 7 10 0x2e4a92c4899f68590b578fb42d6e2e4b12a4b5659d458824d5e5bbec58b2cea142c362ce442e5224e2e30ccb4393222c42d061eca7818af89a6c5aa4c4d93249b2ceaad0b1638a9618ad2a4b11d59646d1342d6ef3)
(br 61
(k 6 9 0x810813f8c73a9643cd3e27cea790af314922fcc53fa844f8753cad42d42d6169327c873aaa492853afcaf42854b1caf22685afcea2a479afc42b0d8a99)
(k 7 12 0xa12a4b10857da169910b499133ed0b4d996750b163a8a10b4c952931f689a6ccb3a91330cd362ce418e99136b7898abac4b72d5a69f05796e9b29e0624e2626ca744d1b61894cdd13699451323a9fcc72d596ad0ea5b87956885a7c9b5c8c70f3451967f5885fdb489a36b70bf3f98f0b03fc4d6e5fb1532f3)))
(k 7 10 0xcb2fc81a16b71291529956b0c5b9245f96e2dcea4f8a73ec3a932cb569fc658ad7db1c5693eb51861fca92d59642d7ef30cb30c61b167214e9340cfb1367db0c539291d536d3049a1c99a2a4a1a7453ab2d5a1171f056d152692b2c16f4f928b516f410b9a28fe566b6d38fa6de66d)))))
(br 148
(br 117
(k 7 12 0x9b1fd7e0fe24d36c75ca645c842a0d62106a9106b16398609b40a7c4289b1fe4a995fbcc4e4ea1524e9d57210a755a89caa58625ca7040afc40c3ee29b136539427f5e84e5428b1e69329c1bcea40a6c3495350e328f075ba90fb08428eb75798851944d9d6727f07d8a88f3283fa6c8f3a89326ea1a3d0a83588a91fc509361232d284fe286918caca851262c27fa39377fc5429cb93fc9532cb)
(br 138
(br 101
(k 7 12 0x2a4b516a34d553fab4275375487f56b0c2a49185adc4893a43c9150af426e1e22c499fd5a0ee3fa74549f41fd36479d6ea21e638a1274fe26ca9284873b1473082f9fea72b41ac41164d8feb11363fab4bf226a9a38ad21675498abc2c29ea22a4ef137f893c4c2dd4d6e99)
(k 6 9 0x34c24e1626d258189b4bd869904c98e9b898c7819136187549426e6e53cbda6ad1a6818d395a2653c54eaea7c4c9da9e95c9616b7))
(br 152
(br 101
(k 6 10 0x1510992c5420b92ecad438cdd41fd5a58cd43cd0f5c95a588568555bda53215a8118543251438c85a56e51b2854da5199a9d45692643d622dcafa4ceab5)
(k 7 11 0x30c4dca7618b56990b0ea5a98e9b34c9ab0e86ad1a64acb60bf3fa4cc70a726c833ada44dad616b710f51d325b98615e9326cb7819a62b61725042a0c9b58841aa454a6449ac58e27e87a6d8629617e565b0b4cfd064dc2d6e27ca1172549d4ba8ea2a2a5c2cb72967f92a657ef3))
(k 7 12 0xc316ed31136192b44d6ef310f2457a4c9430d240d2d139296a44c5696b6321ceacb1860a1a4a6d58b4c50d0653a4ac35684296b2b0a73fce56e1372e536b509741936b1106c7136c3136b72162a4b70ea5aa6e062dc92a64febf798ad0fec32dcb515a30d525b96a7513b618a1698a12d6c6bd0ea92a645e8ea3ce1e1d4bd1023ad942b4a93a97b35494fe5aa5d973f))))
(br 94
(br 156
(br 117
(k 6 10 0xbf03b9731f4b9170ea448ef354d98626d7ef30b94d9421d54e2849aa6ca714e45a8aa5afb2c3cd363f8bf29d8649c9b24a8a9fd9699)
(k 7 12 0xb71152953242d355056f130a2a6c45c7b4c9fd4a0995290f44a6d6ef32b60a74b91325233150a726e1e2fd22a54c889a5c5147f0fe9952a6de6c322a23e9712f1fcaca6b5b448b94b92f45d4a9b7996ed309d284918a84eae52e2849d21e5150fad9251d6d29712f798e249cea34cf3ab89d3cc2c917249d68a0ee9b25c9d87922a5af81ad6e971fe5bc541cd3a275e6187192326b48a9532cb))
(br 140
(k 6 8 0x69adc818a50e24c923154d90f245871b21e12315122a538869a5c9589d4f61e48a950a2870f0c352a4532cb)
(k 7 12 0x34cb7097799967f29cb10d32dccb4b95caf0a75b8eb16e976595e79049536d32fde65b8c334c6197ef3136b72b91b10f4dadd5e890b72be4a698cb34c27596245a7254b84f8811bc42afd36f30814db2dd6b91e6658cb75a8a2d28925c544fe85936eb9290b26cc321ecb8a842d969152848a1e9b21ecb3cd6e99)))
(br 88
(br 156
(br 154
(k 7 10 0x18ca761d6c8f056cff156188344c3ca9c3fa943a8753fa5da6ad09b8987513653ced8609795a0c4ed06afa9da618eaba0c89c55f6b708745c352b4f24ed173e895afe833a85b43cc7119a2a1e8352b2c20c8bc4c388f2a75695f27624ebe3ed434ad0e4745d96eb)
(br 172
(k 7 12 0xd318ec321e63bcc7998669a5c5b8837999631c799a6619f6659fd0a1a6799fcc762cfc8798e34c87bcd0b928c762cc40feb731df63ec5b95b3b45d86106b76988b1b42746d97a0c4188336aa5961975318e195967779a943151e29d8620cc303ca9e768bb4d5a31c8f54cb97989323c69a144391e4191654a9596eb)
(br 117
(k 6 8 0x41b1cc329c41986991068f17269986f307f51526428838a8a706f4ca3c40a6cea26cd3464a920d4acb)
(k 7 11 0x186659948798e755142285bb0cd33ccbb251f669986798f330cfb5bb1430cd3a28c387a5c34d0b5b88316e9298a9b798f30f34999475495973f1866991e11325b0c41b4cfb5b87528a67116439266d1f63b86d54a0d96a51f646cfb619a6478d342c38a171311341bed6e10e670f2548a99bd32750ff858779da0d9715))))
(br 140
(k 7 13 0xd31d6c31a620dd7351367da16b702e4754dab5a67dcbc638c740d1615a4ccc41f68329d6e5693315498318eab722a994d8c743d86133410c329cc33575c6c42a622151775896cbc8715b175291514a7114a850eb3aa2a99a082b62a2a6ad759e66acb)
(br 152
(br 121
(k 6 9 0xb71069ba2665aa42dcf2b90932a6b74c83aa6c49b4c20c8f42a4ab75c953410c713e5b98f2b418a90c2c521eb7478c5495362e47921f252959759)
(k 7 10 0x892e4acb1413541926c78da3c28e754d9261f68324d8e4bd0f61a64495a620c3fb0d3234d72ad136136992e48a186992e4b620c55d072b0f25cab5f626c831d463a6616b721e5691516e850b73c9d5320ea9b0eb42a4d7212f55d36750ea4ccac3b91e4cc3d52cb))
(br 121
(k 6 9 0x7732c792645a98aa91a6b912e43d8624d8e1c50b5ba2418e5ccad061c4994944ca4a7724ab94d85aaa449536b965cfc4791b419a66184793679264a9658cb34d72eb)
(k 7 14 0x10f27c259f6758c69d90e8327e75861d6ceb448eb3cd64a91a6b922a7d9d68f10f8a8933ec47906eb639251d50f61a64419f625cf226c43c963a9c43ac2c4bd06fb44841c2c87a5622a837d9c5521d434e7f255c93f1f7154cadc4ae5e2e64a43c8311e41aa54a43c4ed06a98a90f0f28309b22cea41aa44dae44192b3aa65d6cb)))))
(br 82
(br 160
(br 101
(k 7 11 0x9b42cd31174db0c456761c50b3aadc20e7634e2e6921e1867113d278da493a85f9250648849906bf0eac39cc648b848a4ebe4186d0e24652f9cd7c9c8e2833aaa450d6e26c27a4d7e1d62dce44bc3d8607fac71949afc548a71de32c311e53add221dcbf12b9eadd0699)
(br 91
(k 6 12 0x22c9b43c9f2364bd397da0c20c5144838a0d520a76992cfb9ccec9c90316907f1dce4a97da0c5a65e3ee72c3256d3389194ad39859d405b95c0d361f73943d862172b2725a54595bed0699)
(k 7 9 0x20d0334c26d8634843d36c310685abd120e25f986758c90313675906bf0eaaf47c6c499361192a636935783aa5681a6c46d22930eb8da0d7e2448314331522419dc4190f4d9f72f08cce4ea26e1e0eea74890f41c6d8699)))
(br 172
(br 140
(k 6 8 0x32c61ab41229365a1c69943618c303da5da654526ad65c5c13b4365820d7f1b122cb858cb30e5e99)
(br 156
(k 7 11 0x7f02658a44add06fb04ca0d7eeb16e26cad2de761f6adcb48fa367dcbd323acbf3ec3395a8da6c8da9e2ec30c556820d133b5bb4c32942106999e851506bf2768bb0d3acb1964f47f03fcad06895b91747c8f9fc1fd3641a744d92f41a258613b4524a4ae6e419fd7e07f2ab0c47cfeb731c26e553fafc6196e256835f9949787f5fa858af3)
(k 6 8 0xd330c4d98685c6c85adc5a4b72d23fafd064958af310b20d6e79996a918e619e66586385fbccff5150849b2cc32370318e5f86b65bce5a99)))
(br 140
(k 6 8 0x4195e61a140e2c334d0b3aadc3eceb4191b45d8645da6ad22e0ad69986752b8bf2369cb0cad21d0646c5a5453a93b430bf30d3a3ace6becb)
(k 7 17 0x1f6699456e6584d996c32dcbf16e5f945e7691e65aaa42dcc340ae21d615e4b94e419c586699963f196699871721c22506164619c58af307f89ab6658c332e2e438cb25eada0cad87f56e26c579a065a2b4cb42c899a62b58685997171968715b1fd8af3508bf17e97b2c4b936458fe44adc5f875225575ba0ca339))))
(br 76
(br 98
(k 6 8 0x3eceb3cc2e9fec31f66183bc948375854cc420d52eb79afc43cff61a9c8a92e31e1626c63a0df642d1b18e897987d9c420e2a4b96d86b7)
(br 138
(k 7 9 0x3ed0344c28eb1a4ceacb1228790612e756589124c97bfd4ec30a7858a9126a78d8b1a9c830ff58d4e7565afc89a1624df62271b42e8e879134fabc899f6126456591f46d2f3a8cb42cfb4191b32d0b2171308389bee724f8c307d89b2e1eb7)
(k 7 12 0x75afc5f996b92bc9886b32c9ea0d2e44adc25ca7619310f354bad7e32c26d96eb5c887cc49746d5e21731224975b9d41e7513f8b94d96e09365c648cb0c2fd3609398a6d963cc20c5b1bd36cb75ae48dabc9591b32e623ccfb0e2cb4badceb450911a8ee1373f1363ce16eb5f89b27d5e0c7a1baccb11275c2ca8851d0f6395e5d44a6d7240cf34c4b2a5c1a96985a256f25)))
(k 6 9 0x2d4af2b4494712d52eb715e5a93b3ccb55b83a9e6b756cc42dd2e75a621e6bf2bcad1e6b73cd6443cb55ba243accb22a75b0d5a226ad57862a5c26e2715042cf2758aab43fa256f39)))))))
(br 121
(br 98
(br 117
(br 148
(k 6 10 0x4ea04992d4639861bcbf23c2fcc3269dc834caa4339a620c8f6189fa0c1a45d9ba3d8eb11261264d974ea07b5096a09d17a84bb5114339408419748f588bf26c8f0d43a8a099c8b2e8814e9dd32ab)
(br 156
(k 7 11 0x2b649aa41dd5227a34cee792d447cd502ab0fe077638835fd05520408ea2e9dc6f4155a6420c8f2fd5323e77ac871194590fea3ab68fb0c154653fafc2c8e3359683fa3eab2fc4dd5b3bc7542a51ae2f89ec5cfe27b174787911f3d8f82ad1f1f54e82b1)
(k 7 12 0x8eaaca918e6197e0ea2e9dd56991325485f22e7f1378da5a08ac73ca3eb2b1047ab586204ada2e85a3e26e8fad2ad2168fad325409e55656d1f30c3f91e931262e8e277548a8a3c4da24175ae46c47c7d5605dac9268f639e43887147aa56226e9fa36a92c454491da51e3bb1c8f91ec311f3f85f6b92d46d0f47d1e1ae9bcfd0f47ceeab1693c91f3f89fa369b20d5251c40c2d1f55afd3341)))
(br 135
(k 6 7 0x58a2423d62a923a9911f5291f1565bd6e3b3906d549234c8c30d64fadc5ba6d134116e618b72b640962d34d9312a6adc1d5729)
(br 129
(k 7 12 0x494990ab26cc73c95224a7f11ec7acac4548774f463943514cc7450845cb54a0c7969244fe4a56d0b98885a2cab0ff2b1567b96da53208f2fe474510b41cc43d87f31d4b2d54c4418634cc75464698cdd074786186d55da41fd5707978492a4b52c4549625ab5c5a536c30b4d4441aa4feab11635d265585f4dade7e26c8593f4dadc9b8fe4db0c284b59f93a9307f83aad7f29)
(br 141
(k 7 11 0xc74d45ac74ada6e17d6a63a6a4dd5b8ecfc638acb1e5a2444dceec750a941063bcdd8e24c63d6d0b52a6a216ada442b6895293d1dd32c78ecc44489f5489f48c5f9af3f3485ad449116e4fd56794e4894088b24c9b4c426c8f3c953232ae5a89f24d8e89588b72fc7717e5b1865ba44898b12dcab2fcbec74cd0427ca1294c2124c74c87b1b431d42a59c91f07720eb69f106bf2468f8d3ada3d5311)
(k 6 9 0x26e83ca55a4e52955a0426e468389f44ac4548891c557244ada3e249fd359c84796c7f1246910647aa622a5)))))
(br 133
(br 117
(br 95
(k 7 11 0x812741ed722a5067514248849622949753a1399aa525d07b26d524ec44eaab09b4489f26ca302ea0e829d5c84fd0a338fe9b27ca39caf44b48a14251d44aa449291574125aa0c453a28c892829d4281729bb5d04a0c44ea990852769fa6506113599291b4fd2d88841aac890a1196a29f889969fe72a5)
(k 7 12 0x56c58858d6cb98f9ac26e7f58a0c9f1393f87f588871bd6a2b68990685272a526a4e54abd2d42a839d56364d53a3c96ab94fb5c53cbe136670e24d96287172778f80ee671755c974ad9a8a91e4b5889d45aac53e4d4a526a52ce43aac4feab096d5d3ec7))
(br 129
(k 7 11 0x13f29556052a63373f83a912a52fcfd6e8309bcfcfe0754897d6e9b0fe5bb5c1d57217a89928bd2649486d21532931654c97a89132759b889132449fc2a4ea428754c9b444a8c51ad67e4749b844a14994189d1a44b6628992d645a53254c454abf)
(br 141
(k 6 8 0x2dc51a7c244b59f89116a9f55a6c26d6244855d654b1f1064d93709929512a314ac798afc244bf9884196a9f2fd4ad7)
(k 7 12 0x4896acb4c42456e5e89d28d6307083a8c852d5625ea240fe51a260e225ae2a59616e58d649ba7f1141a945f8bf9894783827e26658cb157475fa958e32cd741c4ed4b1f6983fa64bd17e2a49926c4c9fd6e264b9559d45897a8ed544d8755c89365ad44c8bf2aeb231cab388d3418ab10ed365a967f21))))
(br 88
(br 148
(k 7 11 0xc740c8992d4fd064b53f65bacaa96a8386bcfd078185d1d5d75121e43caabacea1b4752256a9b21e32dd61ae65c8c32e1e32dd7553a822546d70676ba6c8f32d6aa920e41d1e16a8b26e7e4b45b8790720f0327e7520f5520eb590adc918ab32e0e126837582f93e4bc8c4badc879d7553a8cb1470740c65c3c25e0e6589727c9fc449341bad0a27e839fc91c3e4a35c444da48cea9b32c51c1d6ad3)
(br 143
(br 105
(k 7 11 0x14aa92e428eb64b94a45dd6838b52952590d6426d721d4b50ee3f9b45a8b59689b87d6d124b42fa4a2dce25cd15214ba460f29c972852d5d74114a2968a2b26d29445c1e422833f4843c9525cd14afce5d711)
(k 7 10 0x276a19967f0da4ca6c25d566ba6e65aa41b68222d372e4cbaca76b712e2d5599f94a222751aeb52955235ca0d145a94588d6d6f1b0ab32d5226c92b0cab0fecbac8a9224cb4fd2324626e7eb7a0c3c61956272cb2b21d683513f8658795ad642bf395ac445c8891ae795ad0536195391ae27c8f65947411414d91e27c8f65c4552eb))
(br 163
(br 91
(k 6 9 0x9b48c4787135c833fcac1cc975a98e35e7f1b20e246c71170346d1e236d719654ab25ccac45c1e7f212464fd2d46e7213665cb4259964d9e66241c9fb2e430f)
(k 7 11 0x31c0eeab87a5c32e1e2958e8f21e9695990865c3ceb9c93f1599fcac5655665c1c838c395c0c83996898c395baea27f05ccae7e1599f9865f2464b94a8f8d8b529606226959fdd632c266422d672bd1253c972225256186727e7f3ad974187a6c4991e32d41aa8559972143c65baeca0c74492e75a47411213fc44ea4b46b9972113720ccb9091b9ca5b5908396c454a12ed70ce6ba6c8f0fe47b2d6aa9))
(k 7 12 0x88cfd3148c91a22acbac91a22752d49ca944467e44ccb1d66275939528eb296a27f0cb918970f2eb888759e4d732d6a20c87a362575f88ce54a9b10f4b90f9892b9f94f4fd0f919212371120687a37413a865cfd235a9594e54ab71366b8a5418eb658a5215594483ae6e658a541d6420ccb7594b119c84867e5f4bd0f1d572d3))))
(br 143
(br 117
(k 7 13 0x9b0714daf4b905725c9f5eb4c29546495132e536bf1522727f52b0c888a95f9115c832ceaa961854c442eca5562fc8892e5c9865f9574303bd04eaa94c84d952bf5284dd1c50d335909f2acf234c9b5c933415ea744c9521291e5361bc8f54b2c2f937479394452965b4d6a27eab1454a4eaa928a46d3f245564fdaf352722ea75948378ef3f28a1d49da0d6d5f88b4d7293)
(k 7 11 0x17e619512655615699659fc5e94a369329b0933a87132d4aa90974c88b1733b44adc2d4cb9489748c5aa257a15bacd7d075284b93b1110744af4226b224e22a590b4c1733516e69c445ea752e264565a65fa4d4a2d4a54d45e8b928cb74cd05131b069a825ca7d96618409414ca5d562ac4bb2c9b5e939528ad9ac9b136c30a5ad85ed6cb94db4d130f))
(k 7 11 0xb92fcc30d38383fafdd6ab055c3e6a26cd31d641e1f3561842a6aeb5fa041d73f5597e3ae8654a640cb54a5d23639a615735196d387955818bf30cb926a8887f4caadd6750ad2e50a3a96a16e85113639a6750d33aad64231cd305f9fadc4fc9fad5a65ba6c4fd6ed713f5b8928fe5acfd36bf81827e833aaa427ecb4d89d05313d073f5483a90b3f69ae4659524d8cb69ad5d693)))))
(br 129
(br 148
(br 131
(br 83
(k 6 11 0x27eab0ea2ad3258d4415a4c9d4579865ea16aa51e2b190918de7561aa45883aa3c568ea850ea9161856a2c8f1113fa6556c50ad58956d3156122ab4ace66193f106569232d54676b7)
(k 7 10 0x1327f04ccdd574715222d224c93b44adc28c51a657e1193da8d5e28e7527ed32a5861ac889fc57d1d569d0a8d1e2a27645abc90925a8aacfe107472d5522bc8b2ada64aca8a428b5bac45088b57890a656e2b52b21e57cec5796f3f05f458ad2c51e1ad5f4761815a5fa3a2c3b8772d3253fa6458a3d56c5))
(br 146
(br 91
(k 6 12 0x50d2b4cda491545231224cc544c8449629b0da3fa6441a4ca7958ff5455a26ca324c36a65ae27e9331462a64bd48cdc8a8996b8d757891132d75f824ea255e83230992466e9dc55ff0b)
(br 76
(k 7 10 0x57da4475133ad26ac9374acd77fd442bd3fa18579ae5fc8caf8bf19e6e4767e57a4ea29b033a6d8e7f8ad4ad5e28c8326e7f99d7e5a5233adaf0b18e6197e07b7f9d73f5389fcad0f5590b0ce56cdd42c5)
(k 7 10 0x13f16a4e8af509ecd71ae3484998aab0b562abd0248ca74557a225628f0938ea1e6b88ea74a714e75af4b14d8bd17f1d85a8c4e98a538c544d1127eff55891944459a648ea26d588a1cbca89a657cdc7fc8c9b89d899377fc546b8b58ecfd26ad)))
(br 136
(k 7 13 0x5d17e5c94f3f3ac2e4991d6b12de7e24cb12de8e830af2dca72fe7e759d420d325896956824d53693ad942c5ae23c58a6c6995e3ad1e2dd0b2a516a727e29d374ada617c7b57a4ceab50558ea408ad35d3369988a717f5713645adc6b94b484da8f918c7242af041abd52750a1a9c27e9b20ca7b1cdd13b4ab42d67e19c8b2bc12650abd061654f3fb4a432b1024cb5cf6c5)
(br 151
(k 7 12 0x538eb69034d62a142dd48e8b129d6e29d5ab513213291ae89bab4751134dcce45a66d2c502896ab915e6998a5ba0e56214b516ec55f82ac3d9576956d0c5696f2b53cfc205474d851d0648cdc4da8f13112588a598e7554ac32b5b8499473fd526293b3fd6f3716e62a56a72823168f134c81fe9dadc308b53ab4d1e34c9dadd0615f632dd373718a6988b5ba56a70b7a995758ca724e823149ba3c4d5b15)
(k 7 10 0x5d264ba9d48509b57ad49689b57b141d6ea5a4af62826e9b3aabd6b3109b24e1618a8329cb595cfc2ad1e57caf4d97215e9b898639a6579d45b956c54188f2bcff5385ca6c5596eb28b72ad8a830af4996e7fa9e7e0ff5b95e9313689906c515ea70b55c8c54187f28cb553cfcf6ad)))))
(br 136
(br 133
(br 107
(k 6 8 0x26c569622e50a2a58a15eb93aa4c27b5d2a4ea43a94242935788c875b49fe622dcbf2bd4a2fdd699)
(k 7 11 0xc5295561b42ad8a3a9ec4385928d56a557852aac5287f2f9417fa656e8301d56a7b3f82b64a1e4ea99132a563862a64755b89946cb72da264b11d682132672de566d1561e4b53a8754c9ed5e9b14a4c8ab07f55a644ca96562ac991564ca950617224d5e7b1feb70792bed275a64ea52d571573f5752d286eb56a9c2954648ceb14e50506a54c819e46992629fadc4c84ca6cce5ba9656bf))
(br 98
(br 76
(k 7 10 0x156539ec2d9578994f3117e6ba4220d8e4854f230b63f893a2695da5164745b1fd8629ca922c4c6d229c7b969fdaf5b0ce2ad16388c32dca724923157075a6425145b94e55cc4a1464838ab35cf620cd752cb4fe23cab0fe338be89a6c98a0d8f47)
(k 7 10 0x7b5098c2850718ea5a3aac9b8ab0ad9b9d67e918b718c7528a06d9ba949b9d6d2aba386316e23c9b57945539d6b7190b4d1c16d4ead498579ae52a4ebe23d3102ca2c9b15e63a0cf62950747d1d56a9))
(k 7 11 0x2d442a64a185cc8da634cb716ea95a89896b91d14eb8c9d434c7b22c9b17e579331b2ad573ae32a50b595846536756b92b232afb5dd60a720daf19528759162a4b546536750eb6b8ea9915e9f8752d60e2d47575aae8eb1)))
(br 88
(br 160
(k 6 10 0x4c43aa94ad052a9e1e256a79193f16e2d537232968e2269b10687aa62b2f0ea36857b5d6a16e57a0c549d4d72b54a15f5b2c64ccdd132b4578af20d1e51b5e2b1b15a2e5af25)
(k 7 13 0x26483c648383160e5b9e42e60f2315243c55d1cf32f98d94559f6214c52963629c9d9f66511236b149da956e0a75ba144ed6ea58388f10662a4a991fe1268329c5aa6cda4493b52adc116b711ec30a190abe8f079592f25e30ceb2ae0f478788f051cec993694aaf217251214652d51c1daf59))
(br 94
(k 7 11 0x2653648c215aea58cc6c44875136d72323c9128342842a6d32b70a75b84ae4ad341c6266224aaf29c9ba0add1214e9b106878833f88353add3215e71106990834ca9d078cc548e828cce29506bf13ad74c8484b54d8a5539aeaf048a6d3229546bf8d852afcd7057ae536750a5265062fcaf4da2427e834757e7fa9d6f0b)
(br 142
(k 7 11 0x5bad499050526a94655a27f43465322b4a905b484da99116895b9d42ad6e568b72a3194ca9431cb55c94e1319f9d431d213a96a891194ca956e1d44fd4e5fad45397e2fca74ca963628c7594699246b91464ccc64b0b1072b5522aeb241c51551528ab3ac57922a55384891655a9e0ead8c83ac5696ec7a89e4a114f2115131cb7419313ad4e2dca783c6532c5)
(br 82
(br 160
(k 7 12 0x214449ae1c506b7136419ae8d89b2ac8da0cd75ba642bd32ad13744d6e56828e1f135490f2dc9b15243d371329d3220cd716e579ae548af8c9c42bd4ead16e29e32998d8b707f16ea756a1e9992c542bcff4c95a0a357cdc57a9c2149941afcd78d895a2441a566ba664b0b)
(k 6 10 0x57b5e771b41d2f4948ca6435e76839195b8e29291925e2dcbf418cf2b13b0df478ca4428a32d74cb1441a429593b07141aac29cbf48a64d78d84ccac2fcaf4cb5e4b0b))
(k 7 12 0x35d6e8513148d6e48e5e485458d9d5251d62bcbf35e363ac91a7698c6cea1d68314ead0ff4b6460ce89b4cac5f95e989d6d792c2c0ba7f24c7516ea756889ade1e21e8985f95a57a6d4ea90ab1469b53ade5e09b20d2620ceab72bc5b95efb15f13049a6d1358d06bf226518a32fd064dd132bd5a464bf48a9e3715)))))))
(br 125
(br 138
(br 156
(br 154
(k 7 11 0x4796e5f07f2bd46710eacb1d657e361648957a0d1303fc1ceb46d561d7072b5861fcc32fd4628d1b5b8619265b126b5186899fc44d12a357a0457d071267120d1e186eb226c756857c4d6e27e2ad5ed744c1af3f5fe764395657a0d460c72ac879fa0c43916479d596b1)
(k 7 10 0x2be16a332c2a55eb70cb9fc6485cb4af838d7d174de8a316c689c6c2acc3226c75688ca16249528351841a8c96916c70c344ceaaf46d6e1374fec69d9fe8365ac49b875658eb31d1b41856abca7cb51b8993720d131063ab2ce699))
(br 101
(k 6 9 0x2b420e8208d9c6828358aa43888b14738a0d6208da3d3a519c57a1ff2346c294759fcd55b190915e875c8c54c6c85aae8da44759fe42ca91fe7e2a4b78da0c25cc71fe7e7fab68299)
(k 7 10 0x38c646b95a548931235b20c58926710b141ab633350a36b83aaa6c211eab2dcaf083478a357b5ce2047ac50719568639c51318f3709330e6e89ab4629318ca4431cb72f8de2dd1e834cd0415e51c2d195e8c320c162716b88356c666b07)))
(br 98
(br 117
(k 6 10 0x11930c1fe32ab08344d566398614ac7226ab12d194ab38906c33fce46189351d56226995fc6c1fc1fe735b51d562b68725d8707)
(br 141
(k 6 8 0x23a6bc8c49cfc55a3a2acd71566babd6235cc72fd335115631c4cb0c2f986ab9f91118e9944d7f4712e6396e1af3f558c72dc3696a63aacbe12e223392731d499d4889ae2d4c79caad5f5b)
(k 7 11 0x2c44496211644abcc752adc41c55cfe1622c18e9faae167b54c4424d562dcab4b88990b9f88b9192e41c458e991865593948490aad2e4851629452a5f1d0b14b8264feab0cac331c4989a92506af52ce55a2b620d4a2663b1903acd457c752e116af52ce56f27)))
(br 133
(k 7 9 0x3f97e0bf52ce67ea3222588754c8ab2dca3122cb52b1c27e83529390991d647575b89f9d4b50ab508e21d506a58889922252a86ab28c21c9faad4a5ea0e0eaf041abd4a24d312956e1328926ab10caa55185897b31147231469ca959727)
(br 163
(k 7 10 0x18e3fb2c52c645a87f28cc722d4a9ace430cab4b8a0d54a5368854d4a5156ad2469f8ab47b5d46295231873f6389fa0f395ac6c8383a9fd9646e8246d2d888c72acd71fc6b8fea52d435c7f23cd672eb)
(k 7 11 0xb72726bc44cb159568ad35e5e2967248d312953914aad65c9c296b6988bd2b4d7918d716b312aa9c8a36bd6e5e1555196a63d64d79f8112712dca93a8b72a54a8310651b5d5f1b2361af114784fe229cb5d462361fc8f3fd07194e55a2325483abfe72831197f8753fab596eb)))))
(br 127
(br 117
(br 101
(br 88
(k 7 11 0xf24ea0c399868f13e871868b0851e6c695a4c498f25c9320ce3ca3c3ca4c8b9c895a3c338f236a4c30cea8b8c9c43996b11624f714f53f3b41894a7499618792652926b1108a144799ace5267f11e30d16499152944f9d4638994fd1d06a90839c95a4a48fa537524e465299da0d3ed3)
(k 7 12 0x56a6434d3ebd17a4c83198691a651e2b50e1d4992f44cc8cd34f8992f62a1d4bf106106754fae4c306320cd34f89f194a13faf6529d0b5889392890e474549395cc44ea2b5324642b552998a8619d43f9521d53a275a6b908169952b594a4c1118cab43aaa52608aa7a8b56c654a2a48aab53250ca19fd7a2147f13351085246533f0ea5e85d67e759483daa495a7f194ca7586a7))
(br 131
(k 7 9 0x18c2754a7309cced4750e1683162454fe51d2185858ce429e731d1395891d62c644e67f29a1aac2731f3889ac7d15133295489fca49cac49fa9e324ad1d23b1925610a26522a79fca58ac311d4549cc7c58ca58601c4ef3f62c7458ce42b7358c8b19cab556d3)
(br 136
(k 6 10 0x135588b161cac1c4b949829a4c4e45cd8d268f5588f2b5861729727c55ab43a9865ca3da71f14341847b0c49e16834eafc1324293b296194313ac38f93911da1cfe16a7)
(k 7 12 0xc331d8a85a0ca713252a161355598663a0d8a27a85a0d6230d0f23a13a48aae6b3f53c641a6639d61647c30e3b3d53869c7c53cd62a106ab0fe1c516c334d63390c555862aad02528559e4b94e55a0a71fea24ed0d27455290835594e18c835fc2c504ad618835f89f8ef4127f295392910fb489d3bd047955b153325))))
(br 105
(br 138
(k 7 11 0x6b8894a64a252812a44b912bd10635c6b20d12a523e52d3b6b8ada2e26b19cadc8c91320ca510689cd6724941d6733704ea045a9d67297c4e52ad17a297399a8b715b3f94c1c27c93568935289f2757a13e56c644f93b418309fd5b2914b3587f56ce562cb)
(k 7 10 0x88b150b0ad14ab785855b151f3709f5b89dce525169a5c452e27244adc4ee7288a3d4b1f1629185889f85ce54acb11f44cd788852c7c20d4b0b27224daeb15b89cc7c5596e20cab14a48ade7f0b8389f246932741453abd2944fac59721113948ad629230a54fac5970f))
(br 101
(br 135
(k 6 8 0x4fc8c618e6919394654a48e52a70a913d41c654a265214a646b114a1fd7a0f29f23d6230ca52528c952b12f53a49c247413cadc1e49da0aa53315)
(k 7 9 0xa714795ac449986466471504ea6441ac6462c41dd522ae16935289d2a44eab444d3a2a526a523220d5220e52b103ad46262b6460d4546267794a662ac7099222b2a4c8b588c742c2750620cea26449d8517299181de7e1dc6b4ea4c498a958a2d4a0ff1927e9b83f9173b4198613756ac28b91ca62b27))
(br 97
(k 7 11 0x316225bc4c53a72316224bd2514b1141d5e63907252b7106c5142153074452ea79fcac2453231d5a9285696ec789c5426b3918b2523e1069762c4657271295384f5154cd042de2b390b7a5ca6264e413369a1a72a70a79fa7292ca6570f)
(k 7 10 0x1329fc44b70af56929252995bc544458e5f888a656f27041abcc752a0e2222731141a964e495078a9112dc55ca73156e28ec788a945898a53854a42c552c3c878c59793912e4590b63ca55a0a526672c70af4a5330f5bc5626ab)))))
(br 148
(br 105
(k 6 10 0x69042a73354454e7520423cea23cb940aac4b9561dc5c9066f13a4e502509fd46bd1352486ba249a8ea832ea220de2ea24751065ca06721d48129d9614653c3c51837b0d4e53c7f4bce50ab1)
(br 97
(k 6 7 0x55a744188347ac4a710f58c648aa6a4d46f3aaa43a9322655225c9ba3d622648f5583aa3c852654ec5)
(k 7 13 0x1351d4852d5435c9cc215628329c09d5cd0ce62a50613a635e86320d32bf13e1321d632bf2f53a5388ca6a41a7d62cb2163f95505fd44ff25454a3902c523ea6314628cf3918a3b8539624ecd4b54fcb45a98a2663b3fa1aac5a8815f8b91029d559150fe929478aafd322aca742ca1896a149d9a9fd7a18c8a9fc41aa48793e216325488545454676a9cd4fecb16a275539ab5d62a3)))
(br 136
(k 6 11 0x4b4233394d49d29d4629c53aae86464b12329d618c328a25e72b1286a5a7e2c672ab69c7c588834f843cfd4e4b43a963390ea5289f5acfd5625b4752c539073f09928d4e1d49d41d0d7f0b)
(br 154
(k 7 13 0x10b29cc52c5562f4b1699e428d7e2c5a661a2454ccb28d62a917a1e562b911214a5ea8cc334c34ca35e9fc69a9e2a17aa707f5ea8c6ba7c2f4a53f95334c832e4eaab85823d02ab2958a34c65d4c69ae4a3186659724550b47d46471861c51f42d471758ce46288f93f85aac29e3ec33a861186699d49d2730b18656c54ad8ad53b154a1ae69c7c2aca327e5b0b15b1523e28e168bce56319)
(br 142
(k 6 9 0x22451a867f16a52aa40eaa59c93ad306f3a9392754b1914e51853ce56a13a44a8d7f0b08fa7e7755822d5a47a9c23cba23eadce50252aada62726513214e779ca848f939adc6586c5)
(br 94
(k 6 9 0x1472b2273598fb4c14e892e46ba66ca27ca728c53a245393e51ae46ba666228d8f1562fd060ff152c54747296730b)
(k 7 11 0xa918630d3b1934c4658669c5d150735f95669850ce51961853b4c8f93947b0e2ec50ad539561ec6320c4893e41a8d7f0b2728c8d3465398ba16214549a68ca94295522b48514ea58c9a71f0ad61b148c9392b5a634d0a2b4619a73952853b4c4b91ec362c5c2b5a62153e20c9f21441a954620c4590ec555c2eb2b1))))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [102, 104] [] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
