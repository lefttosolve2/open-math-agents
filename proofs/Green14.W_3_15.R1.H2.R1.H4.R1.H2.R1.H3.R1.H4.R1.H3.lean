import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H4.R1.H3`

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

def rootR115 : Nat := 0x80800000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000007f750000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([102, 104, 106, 100, 105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 96
(br 126
(br 94
(br 93
(br 116
(br 78
(k 7 11 0x1259583799e8b1dea78d845a8465859191bc0df1b45994a1999cc928893790f3fc449bd161854f031593d82a8be97408ff0ab031ea32ad67fcccdeb30ba40a3e204f5928a545861538a2a92a3ab2a097454e3224b5382a06124648c9194b6d71f1ea5283fb596b2ac3c3b9253d69242541496a64cd3b24b2977c6c0ab278cc0cde83)
(br 80
(k 7 12 0x9ac7c22e3f0b0fe47d1647c8fc2ce737092d0e8e9a8950e6835bca4a08771072f0967fa388b29cc35152f3bc319094cc967f9a87f2ca8b52838a6e7aa2c4846d1c6323b9ea831419b9ea8937c6c539094ccfe21239d4cb326b031358da5e0718d9bc6795b0c2ae9797c4965e8d9bc67a9ccd16ff)
(br 74
(k 6 10 0x18c811fc409063fd0f43acc4ce6a8182ecd55e15f3520eff5987fc0d4a8b2661cca9ccd1b5790b2168112d99bfd67091fe818ff2052ea711b5292946d5ac3)
(k 7 10 0x44bd44cd121bd5a419d44043acd6621378dcd61242c20e3f65a290b3fc8f8ff99cd5ea651021de7323681d5535236f50ff81c1512a726681a02538144ea40ab44bcea40a0c9b99642d1b19f3741a026545a948d899d3dfe5943ab2c9987553bfd4a564af2b21d463a18cb1b2665993353bfd12196830de8928685a9c466a626292d4cff858308aa6594acd0297))))
(br 74
(br 132
(br 57
(k 6 10 0xaf14246c7c3fd47328ee28e651de5251c85a37353fd1331135266ff51cca3bc9423465ac885a4e579966b01141aca8e49d0b46e6af5)
(k 7 11 0x2b29aca49aa8f1b1123be52811f6194ff206161d52922637530839eb41194a12e84bd0440a346544ccc4cd0b46d6e18cca22452512af409470be50d3354e1e46ddf352053a830f60f69d113299a9311decb29298a250225e83ccdfeb32f646c50535839357aa74bac3))
(br 124
(k 6 9 0x4e88aa3b473991d7fcac30d1d4ea5307083d1cb74e947398597fc94564b74953a1ac32a1cc31cdff1f)
(br 148
(k 6 9 0xa721e77acca7b0c2b59e1cc812dd5e0e71b45dde29c4bb0dff610b398885d3c91458989554e2631b22f2b22e87a0f4f61cd4538a72654254c8b14317265064153511a32d64ff59897ab2651cd871f)
(k 7 10 0x65a0453986ff2567a9cd0122e539f65663e46cff7a85babd1b11b539cc53bfc7d831a5d4e8198a02890ce3f8893d4e6294f51ea738f8859cc7fa363fd1b39964408611fe8b3285d39c7e62564ac9ce0299))))
(br 130
(br 86
(k 6 9 0x1ec7fa2c8726e3690e468ff4a52247153ac9fe408810c37f902918c9f3652862348159b2c424c64a541464de409fe89)
(br 80
(k 7 11 0x3e45861213a69256839b41ccd2849965325112113092a695a64e6424897f9032cc5728677aa6959cc4c8ef29d126594cc41cca2264a7a18959cd035b94a23f2b25681cdc7d8aa32ca454555514da8e9069d2769b95340ede47e871b3791b4ac44c0c45a344dccb45d4dff19)
(k 7 10 0x29c8d2943994e54d2759a641bd66295069d06f106b3166813fd2e4dcef54c779039b9fe2bea6654c8859f681cdca19cc40e6e7d99428f6b81bfd4e102378ff59a5c7f9023990932a648b9228e94384a743ee0620465a1a9e3289)))
(br 67
(k 7 13 0xa508352859529a9a64a70c340eb29d19ea98cf81a94cb1914e5494a4d5194e80df25ac959187099aa744ca94cb0103feaa8ca9cea1524e9bca78a89d262a732a244c9529b832a32a58d832ccc8b91ba9867ccd1b90a0c54c2ec5eb253b0d3a4cc44932b37fbd45989ac6c8161837a6a7f98c4cdfeb3102c3979291258dd4c838898d953235ff33065949feb3065949150cb658db0eb2ad)
(br 144
(br 80
(k 7 10 0x32a2a52a6b2f1f6959013d49acdd29a79bc46eaa7a8835b94a2751b2a5299ac7c1ea6f2a4989866745bfc1de3645ea640e9e084d94a58cc6c5bbee5e2867313a8330ca518630ec630e37358f8426a67f206618a5494f5a9a2dfe4f)
(br 68
(k 6 8 0x2a4a7204399027fd55352aa0de9d3fe331504dd4384cd6023ecff1064b94f35989941f6a716e993289ac7ccf2869b883a99bd3a0a79ac7c32abe3654c95acca9ccdfef5)
(k 7 10 0x274405524894a4941bd2211f1bc9e8352c653a710b2aa4972ca990f684a7441a963229414b3741a64458a541a7602650ff194d223f1b548693fd2e3fd223fc3eccf13d1b419953229c379337facc565474d63e42499678eb3ed3326b1b37a0d3af5)))
(k 7 11 0xa541c1c4e94e52859a64155069d29ca532c641074f4e88d2dce701038a2d8659ab44ce2a4c49ac04ca892aa7fa2a54c5494f353281d612516534911b8fa2a1d4654565331508224619966a9d4a6025d))))))
(br 97
(br 83
(br 75
(k 7 10 0xfb0f24cc144acfb9791f2872982846e3f69252fb90a85012de5491b23246e12809765e47d2b3ecff05d8fc6e42f51318d8b38f894a030f40c398f71fa7890d24f928729959592668dc25ea95266818a5243190c28fbd636e9)
(k 7 12 0x3d5192566598441521509314a9d213f43a8458652959592f59d2b0754a51554cfe321d3554648cc551f7a8929d28cca44e92a3a5063c8cb3f1eb170951e6d32b3fc6c958a98d92b1e465a588aa55960877aa7465a368a9014a696952dc3c4788f7d93f33e361e4872d81966292d2cfb2331b25a54cace703))
(br 103
(k 6 8 0x7aa3c3c93219445c1e529511b25dd2a908ca750646d2a194e929274a55163d481c0482c6425e66938978dba51ea52062449532e361fd1ead)
(br 78
(br 74
(k 6 10 0x13349cfb16a16a35cac388ea37c1c6592a032913580847e3622e66978384956a9aa83337ac248392b41e4af9)
(k 7 10 0x99be482ca4494a59091f82852cbc49e3f0532c64458832e8b51524664e23e06719090f010975991e2a48aacc54a0c8f0ff46d1e3ed06979090ef507b4b87ac248ac651628e8f0f5349153d4ba8b1527f87220845c1c2fbd4d29790820f353fe4b291194587b4bc7e0a4648d8a4c7d166f07acce1210734c946594cd50ea1))
(k 6 9 0x106a929452a548d887416ca095acc6cff65ab43a4ea4c9474d542206e9083c8519819ac7f5289aaa481a8e32e6aa113221ce95087f4aad65301))))
(br 89
(br 78
(br 116
(k 6 9 0x4bcac496b30321e81c044582f8de8b938e63fd2e1555981ccc40c974f8971493dade1e073a1a5dff0b)
(k 7 11 0x464564bb0121e1ad2f2b1ea1bc5d80bac47c9e3cd338a91f42dd616e9abd442ce63d5d66b1968593e4e4951911301818a1224f54bc840e32942e4a47c8a8cb8fc9d038cc141ff0b47c99a3ef507bacc05122252b1164bc1c44c0448c96521154ce5683c95f23cc4f9033323e0971f39bac92893d0443e97357ac2e1295))
(br 83
(k 7 12 0x4b8bccc75c7c4c9d30b216424953a4c22331f42d2e8aa0440873448959d652e16730e985c0ed213c98ab303081a58329131facbacc33721e52caf8590b2b2617589299480a62898188ca050108196185a574b3ace6a116a89101448989ce5695b4ca425e5bccd1642d2e24b3b1d28cdac20516b70b685d0e06ff)
(br 68
(k 7 11 0x98a129721e24f3157c2c998d67593340e2a22c40895ac8ad9abae3e135205d2af85cdc8b8978f88b43c56440d2e3e99a5d964c44a86f5ac06062b2b52b29512b350734a92f5ac05d643c9720a74abc485428296a194b598a133513eb785ca48aa0622e6612f211160631cd2b434bba616ff)
(k 6 11 0x12e4a509399848b0b7204f22061206598a55252b6534b08b25dff210ce399161cd3e0b54fcd4812664cd252d686ff4bba48c919084a17352dd1a1dd6a8c9ac4c9424a95e5301))))
(br 101
(br 83
(k 7 11 0x252a39fe3a59e85c6c3a552308a98791f4fc8fbac4aa0a7493f13f4d512cf31a171b39d0c87a2e948af99f3b12e427487f25c1fd0e74984484e9458792052ecf298cf26a8bdac45d9f0b39ccc2567f09bc659e8b9982036190c7dd6f3)
(br 75
(br 121
(k 5 5 0x9522616811217a8692260222c8488199c86329d)
(br 153
(k 7 10 0x10f67bd48f82991b5aa248dab6b28714a479022b3094e90b10b4491b42e5227612b539a54528a92d4950dea13f9350658da7c37902b50de204baa9448f52545496a8967884a54871357a974509a4810caa54ec84808a29948da959e54d6b4e8a554c29cae16e9)
(k 6 10 0x10b22a84c6c33e3608dd2512b528e9aa863e0e95ac9e1624b1f3ec85c9c7da4a495098f90985c6d075306f749471bd424048db3c949094a52a0cd131f42d6a2b30921667bed0743)))
(k 7 12 0x9a9498d887998a3ccdd2730633f83a616414e9a390b8d9351be66b539899c550145a841172774833d0193a2a8b41a947a87322c8599f1b0de7acce42404cf26a7a94b3374aa41071b52c93d0e4a27441c6e1214c548c2652766633c4e88fcee4e8da0c22a6b4153af311543927454404ca3caa643334582a6430106367c6c414c254a75d69f)))
(br 117
(br 83
(br 57
(k 7 12 0x893ed2b252424a392b2b3ee42a111f42d2943a428290b47d2b46c40cca95ca52a42d1f12a40e0b2916a5652a2566b1b44cc44153a4088728f2114f4ae530550847d0b4a6874f4ad2b252168190b0f3acc7d1d207294a8952841bd2a8919e7d99643012362131b21298bcd2a3ce9623e67bce42f5)
(k 6 9 0x3f98430bcc4fe029b85092a44bec92b3e53030284f58dc8552131404ca7aaa5e640457cdc678cf3d96f2981a2c7a90128440a2492a02653d64212981c960a83))
(k 7 12 0x4aa0d252061532141c042b495224548c27a90992a0e16224ad67c6c25662929ea032ca64a1e4994a6627aa559e12a65809cc153218084c953217a9353d505448818c283082c95f2405253d612734aa74206952628990844a0ca9095496530367921103449034aca602af2661ec416627aa2481a561609d1cca7a667d99513212527987b81a5602b7))
(br 121
(br 69
(br 128
(k 5 9 0x3ec3f99e35a7ca732c844496e95044adc20dea21283329154d5129f9085bd645bc252a9d)
(k 7 11 0x10593cdc54c6c25ea91135946637151318292a226430b08f91f4fc85ea1ea8a8f5454a541a0a9f8ca748c8ad4c484bd519a284a9f7339b915115ab882c668eaf22a27cbc2bb591eaa990c7e36a723614e7326449ca72a66e195352563689988a709bc9d0352829643331531b23703539944beaa4de0a898c88ccbc95093c653a9bc85eacf))
(k 7 11 0x22a8099e953991514b0b33e36212954ea7c4496f4a895184fe8192b40c3beb24665b1b4ba9c46c995390542d1544abc27ca7818cf29c7ac2ce619e25512af26681a9d0224282c9d0329c7a9098084ccec99bee32974e844d240f2a919495455133122a9785392f1f90bd44ea2a25efb53c663683))
(br 125
(br 65
(k 7 11 0xf50bb1999a9c0a52ec652e57c044252e29484a055ecf20227c4052944abcde16e1955f0142e129513a0cb0135a16032a94d7010ca42d028957811999d854a97095294ca3d49522502af6784c4ca8aa2452852ceec28dc642a49ba375999bd54e454224658089f85c9d1b112af1014494f035bc8457a164653a262890a1ca60719538971538c912af09493b3f8cc0d9f05)
(k 7 12 0x10246e8ea7105908f54062e25636cf42c8582a4c6890de31a559f5314e6787ac244e94f192a7019784f95e5094e5d0ca50a942d53740512236f50638dc648da254f5920240512b79086f4252b3308cac28dabc95ac96e20b194e91546c44c848dc64a3919ac96f295388914a6b26ea725244a560256414a6553c6501131406424c60a892559f03))
(br 103
(k 6 8 0x11b2645aa0f29242486a625505949598da244f94e27f05949f253d074ac9446cca49515294a3c6e4227453c6e0b1914ab092a065539075aa565301)
(br 83
(k 7 9 0x2529549494c0410652e92c2549122a482a266229e44cc5d220a5652b314642dd2aac92b2b697259489095992a333712b2980da48087b2f8acc948dcc5013a53e8787cc94113598d96f311258dba5fe61)
(k 7 11 0x9fac87954cc45feb3191299288ac844496f058c93374a7412a56ca64a2a44f9052556e7f8ce54a266224a691414ea953174c2c2748c8a5329ac8aa6a4d55932a264226252c2dd20a5479ac9aab29486f9ba2441e529506f0d33544ba55e2168911e44ba48386f44a556f01))))))))))
(br 82
(br 129
(br 79
(br 73
(k 6 10 0x3160a5b28c7c85f9be328092d464495f28cc158a415d29d2321d34b18b2b1d30b3aa0aff26e41e4a3a63220ac595bc48c90b217051d6cf9285b538cf415f628e2eb9)
(br 69
(k 7 11 0xf399a0c47b3c33e424560a9ea9c8c9074651e1ac792b290c645191ea932c04808531942e71b4dcca83859190b245e373d53ba48c8a632a842373d4149e9e4e953ab48c9119682ccb4a111b2c93b35c6480a3645e6e65908f926e8bc660ac5)
(k 7 10 0x1013144e9730b29c1ad72858f12e602eb19e42c6b31427a74de1ac464d6c520a9d33df620248572650f24ecf44cc53e764ee6e4f79c654e831e23ed1e1f7592a63a5199da3c92bc4465219dae4d63a40b3490d7595a9f701159808fb8c8875cccd3a24a6b27492a32f10531ad1992c6d9ea3)))
(br 90
(k 6 9 0x4051e2745cb3d2ec32925c859748274b2274e91594eae66a778083ea059ea30a48b29d29e425086b27b370ee9d142484ca992b2798087790b4781d51f3535c043ea7429821ddf1b9ea9dd28b)
(br 46
(br 92
(k 7 12 0xbb0970ee932368ba1e6a8ea628c98490a32a4a7446506475191fe67c853149b14b4a2229e6797f1d9884cd2b1d1de21c8325d9f21ac8a79f48b9177891746d666b012368b9318292145df22a424cce4b9de223e69645d194146792653c44f979821d76679f45d94649c5c33d2e33d26c329e6b3d)
(br 78
(k 6 10 0x2fca71465399414749117592c9324654e1328b9dca95fc04282bb3791653ba48c8f63e5494845f94f194188cc1433e3282c8516c5)
(br 127
(k 6 9 0x24c3a519499493a51945a9c5f92a132959891b05e4cb4f4aceb2174aec3d92120a1dd333146526c5)
(k 7 12 0x4c4e90bf17e6b51c042bd16c50af45a9c628c5456625660222a4867a8b74aec4646189dbbd060aeaf29a43bbd173d538bf0ef2fcb22fd433d4c49d8879a87521e8282ba57644445a0f4910745cc445c659e2628ca0c4ad31485195791177832cc51967a2d8b1b26246dd24c43ec659e2b31945d1d15274cd6025251910545cc58af1))))
(br 167
(br 92
(k 7 10 0xcf09f0b5f8f353a0c1dd9e9301acda4aa3e0223c3c92a976789716d4ec308321cda3b8ef51c774744385b3b8f73502b9d9e66b0a25fa1e9380a8c5f87720465908710ee614386725c931ec772221f4711175f9848687bb89dc8432c944ee432d242f903dd465b112c851c3c519d24b4a190ced171263b9063597ecf1013e94e0b6f114487994bf30a1e6abb)
(br 127
(k 7 11 0xa32fce929c51890a0b196191949c542fc5064ae949c2c8297ec504acc525465460fb250ca9509ea11263db142827d28471314df19908932624de322564a875f85061725142b489da8e8321282a3c65d2bb)
(br 120
(k 6 10 0x5fc64e929c2fd598c88b4962e2a4aca563a2fca90c329e2ee99ac0498a4a45c619171d808a32fe32cf0bf41888a5492a630545b141c6328092a49454cd546133a9a0c8ca4a80a1d7e465d2bb)
(br 155
(k 7 11 0x3d88f35c043db145493536a4c578f3418578b66d498af2163da3d16a71e68584e96d0b0b69549afc1e7194e87b21c3692a3d9ac5f95c358b7af7352b86ba98e92a5268f121466b29d80a8c19cae3d8748e93a815e42654c9edde20c9321d7e21c45cd24ec35d06325493243c8454afc2048b9d8933a95743ba4debb)
(k 7 12 0x1593e490b149688f2fc46ab2a3348909952d4c9530104f418b65f8bf4981acdf2121cbf5d8439076b24d3b3cd471920a2827d518bf19424e326f5dba46798a1f32524331242e95d85064a74a4c045d067a9590a32cf1261bd16c512185a2e24cc30d674a2cde1a4a93a66b01478f90711f68390b1496a422a66a49521acc0428ca0aec8b9286590ba480a661d69318a8b0d61f50e7497ebb3788b79c653b53)))))
(br 178
(br 24
(k 7 10 0x20c8b18af908362a64b91e25c8ad404b922d4e3e4ad2e5015da1c7c85b194775c8592b4b95d99e0caa92e602a309eae41dd73254050e2eccf11f015185cc95062645698af92e526bf121277255d93526e9593b9ec843fceb25b4917495e20ff9088b8daec90a7682e9)
(br 116
(k 6 9 0x830594e890a4b4b4ad26237410df3b237355d9dc21d7649aa40faff3c4a23fc20e329d2c90116e9d24a9ea569baecca8b)
(k 7 12 0x11b2329d14eb909914e67c6419516c58d867b1429c837799f194e8c518a53c65fe25c9320d73210b9498568ca8b5391941c95a332126e8d9733d5da1c4c8ff7c8cf1fe1dc5b4e8cf19e9d41966323bcf1808f9568ff176ef5ca8c24c99789fe0fa388832cc653a24c8baed72256a1a1ca320d52bf)))
(br 81
(k 6 9 0x5b0b6b90ff494b6e9032c8525778754957e1729bafe7abb11b9eb3c778c223d86475f6535352b33d8b877d664b01)
(k 7 11 0xaf29c4794ec31d23b9052543e9224aba4f617283d245ccf45c8bf7cc944f64a506428aba50ebb1d21d335808404e937aecee26abb838c533c21ce936a9c7489092174a76a64d44cb3d721ee6ebb9e842e4e9bbac5c9e29b9012daacc96a6bb5fa0c9e92b4f50e4dc16c6795bfcf10ceb94a8ad05147cf49b9e27fcadd21845b1dc404e98b8ff909b57e93)))))))
(br 121
(br 120
(k 7 12 0x10107b29e3eb90a7a2e2a5ca628c88fa2d8a1171d08b8a8eb0fa32a2e3f3580aa44a97e23675a9e3e0934aaa62a222931054f94e8b62cac315498a9152e45389528cbf8ad2422e2ac58f845cbc97c5428cbf29dd71f1161171f51a5f338cbe45262a22ca30a7a4bae3e4bca32564e94f338c88b3ac525f288cac459d7196284a9ec9a87f61a2e0317)
(br 92
(k 7 12 0x16e1069d33d3e27c835384ad1733a54a913d8f9338ca569f49bac4cd3e216958b58fa7b214653a539314648f9f63ba329ec84889338cbbd9e13f350c3266cb548fb4fc844cd96ef80a5c415197c849e0b1f485194e9350d721127173be02a3)
(br 78
(k 7 13 0x11524e4ba642667da0d3e65aa44f60af91214c9212fd530115208351c9c5faa62e27b270f6458838d997594141022ca0e4ea37781327da8cc327d060ca8b65c9c3bc9f8d88b27c3bb2e669710665a9aa990813e8b28d0662c9c2e8d61ad2e3bc8329d1620d473314e1c44fa0e4e54badf319)
(br 64
(k 7 10 0x3891777a7ca49f2950f54199627c953fc2c8aa3624e8dbbe224f4f5908cb11665bbe32cf1ea45d3746e7a292f5909372b31b9889bcf5f22373d05bccd164153d759849709f8dc5632a71d65b95e2a5112228abe457c644ddf3054587cc1483054a1e323e60a8b4f84f63282a2d96c5)
(k 7 12 0x24e54a0c29df254bac7ca4214e67bae3248696314486327ca7e4e404c554a2ca58ef9386727c7d9fd5244477c659ea312b8893d908464f54f54e62a0dde18a83548c533ca714e67c8453c64254a19e882c458a1fcc5079aca9dea8c974b5458952b445b14679595398b194f8a73141667aef13d4a9de992a5210c5ac91533c41a9cc518aa94fcc40cf4b93ea7908978a6a0caea2e7aa7146cf77c64cb1b)))))
(br 97
(br 93
(br 119
(k 6 10 0xe91177a8a6a6a7d1528380890a5e82a0e329d0fea5a66ff22e455190ce3f8eea33a6664144be2ae995bc4408775189aa2f331114d5218088d9e97446d94feb9)
(k 7 12 0x28c329fe8da548a8658fa36e911b1325495188bfc7fba4444feb94acac3d47d106a94e91f4f4464fa509d254d963602f946929289597d428b23695a55fe0ee1b45d9686d50a0a955cc844e9724f63649519828f5404a92e8a92e54646c404ee404feb94ac5c839fe24307465321471f8b845a330f153107175cc7e763c4499054b88fd94feb90953abfe56f9))
(br 103
(br 119
(k 5 7 0x2749991993a3d96a313d8b823d97278c878ba43c5ea74c5c4ea822754165c66668b)
(k 7 11 0xfb2e451c6c0eecb256368b1d21c47f2368f232748e94651ecb51847a8d2a3d493c051911ee90cb525ea8c88ca3dd33323220c41a93337a94b4d60249d4b4d4a4ccdd2f115b27acb74c6d171720246dd246d462374915b8dba5014588b28c0e23ba5c9e8ee8b8dba59628c98a0e4867a8b4a89d9967d82d8a73d27a778da5d72a9))
(br 128
(k 7 10 0x1e28b32c74cec7d9162971f49ca94e8a95cc84254fe0fe172fb47a554611e9d21e7f0174bf2f3a5e23a51f3345c5c35835cecfb3f92711993a748ca1ef10953a6c246461233152a53a0a98aa332f22ee978ccd1622efb07f8b87889d65c5e9a3a4655341dd97179accd46ef)
(br 138
(k 7 10 0x9529ca48ef8c895bbc22e67177493b22f2b7ca3c3587c9d516ff22e778ef45c8bba51645e760f945d2d0511611eef3fba656f10a0a2e42778a37c93b2a47ca423e4ef519f6321498ba2cef2a5ea9d1d21fd490953fba62e1064a9fd531b)
(k 7 10 0x10745ccc1fd2a54ae4909f21def12a5ea28cef2a572103170d651be419717519e2ef2a63252c9712e54bd4b914b3286541572f9041a2df27792e2568d9972154c663e9d0f94a8f1256f91de8ba048da54fe2364cdf2524f995a552ea7)))))
(br 81
(br 125
(k 6 11 0x22e46cb92364ce32b7119338fe3377aec77a422043bc9f389173bcfa6913a59a4888bd432a773154882a77212361660aef8cc541733b0994e9731d90911778b907f5cdcc5d8b93dbbe2f01)
(br 117
(k 7 10 0x9ec84f941c9e8a9cf4ff172324663626410681908a4a05e2f50fa2a481b08b21f4710e247b2ea7198bb3c172f19a84a972991528b496422049d0ca88a32b924a7a95a5c9372b33b8cbc62e23299494788654ec5df31f23e4d5521529922c4c97693c964301)
(br 141
(br 103
(k 6 9 0x24ae92621c6321d41973532a2dd2a908b748e229654a2d2b210999283fa3c4792a0ae6565a2dd3170959e82993332cd49988f29d05d223ca09f632283193a55aef)
(k 7 11 0x7a95a3e869ac8a4d06320cab574bbc92a921dc812d420cca9f74c5c4a88cd04fa106779942e9f49545878bd4e98baa45ca4211578bd4b90815262ae98b87a972f13a4a6c65de9d061998990fe4caa6421eb0f1525c9fc54afe2e1193ed048cd343d8ff171117a88c9f4b9b2a65debb))
(br 101
(k 7 11 0xf923e47d0133e1e7d20267ad41730f3bd761026720c8f67c5c90874a7e2a22e8f24a8ba7ca9808a93e44051987c5d760cae91165ac8447aa449cae92a4095d06274ce13d74a332747c5d9f3b2025c847b3d521524eb3c4f9171f9091f7c91f13b0f77847a4c879debb0f5525190aee9408a4bd49eba51947b3c166025c8165de40d642cd06323bc565df1574a762f33)
(k 6 9 0xff3a4b92a69911f43ea63baa443d1f466a63bbe420d525644cbc52a0aa655c8b9568b940c5c4192e0fb1528319095468f941c5cce45c3e6a6a6a2f1f1d25ccd4fe54c4ec5ceeef)))))
(br 73
(br 117
(k 7 12 0x45c0cf4f8b91195a649f026e9ec14da4ab162ef92a440482c653e10562aedf254a748b92b8291722f1f1173faec8bb3d2a232cf45d524d488b3c4a8f3170f99ec153eb920a41d1f4ad5210f1f7c82a95b2f0f962c143151f95a562e41c8fa2e954153ef1)
(br 101
(k 6 9 0x2e45cc5c8bbe4a91522167da669f2a5729724254a32749fe8b242749520c29522ea95c81bc517490e82cadfebb)
(br 125
(k 5 7 0x54abc25e4224e4bc653e54a745d829c9c974f81e642cf45d52b9)
(br 133
(k 6 10 0x2ec0ce995d893a64e947830aed732b1322bdd22ed731704a942142bb74c85fe8b1162548f2e6568baa474a4225c8ba685fd24a913a7fc84e93a8b912522e56e91732182893ae48b2be2e9f)
(k 7 11 0x953a43b8ff45c847f8879dc8b43932f91724f4b9254aa254b956c5c415425683b49487265f25487b0f930c1c3099d2a2b5051055086d568e2f92a4185f27492523b314ca55e23145f9c47d4e85fa0b170ce1fcc29510e8baa5732b)))))
(br 65
(br 93
(br 119
(k 7 11 0x749f51706f8c90f28292c6517408e94ecec5062a7ca320bb013c519979170f932a5a8ca76423c48fa64f94a8f11e31513b0f09d9da82275f31974ccc5050590905465024153afb119266a69792a22ea0a222c7419ee0ca19ec8c8ee2a5199ecee4215d4954165892c64a0a4a7713b3db2cedd31b)
(br 139
(k 6 10 0x254464a9a7699c857210e4a97f3378d74255327ca3227a955cc143160a908cb4a890bd53d54c6c5c9216589eae4cb4392a81)
(k 7 14 0x74d047aa0274ccc78a361e33312f3ac6dd28b1721eb537d953065a9c7d322168dd05333ec992821d48710e6f9991b4c9f7535490b4ec8f8e967ccc7dcdc4b519999337d8e9206175327ab29314665e277731d265d8c3d6d296a3282922464ca74d4e3f1b45c8487a3e13b78c7dd611974c3c45c1c788e9a9c7e66f9)))
(br 117
(k 7 12 0x26442e42464f99ea9c8c9175cb3c2828c9331b4dcb9909f2c51168b88f2e4f95f8cf173012428297e9d4fc9c404a75c882a9c4ab3c92a32c58b8c517f1f7cbc44f8ea232bf4e91f0ea99cd4a3c8602242af23685afd8aa9)
(br 101
(k 7 12 0x778e98bc3c23321454a93a66622f3d1279da372124e48637056292720a8ac648aba445dd2a94e91507a98a80a33211154793ae99dc9d9e8b10b3a90b23f5323c2429f7dae477832a7c929f627cd73f06b9dbbd1f90c6d8a266ef1197788b90a047dae59e2a48c9d282bbc13c9dbbcfa4cc466771b19f5345c853a97)
(k 7 10 0x80a168b45cef0ef808953bc8162abc8098a40482b149d45819643613fa7c4648cccdde26e8b2bc4793b3390c54b0aa618b536792a1accf27433e861725d1ae67614f882d845393a67965de970b93f98a3152aa9))))
(br 153
(br 93
(k 6 9 0x771f23b9521dca92e8909d2ef204a9b29fc1fe5c903210ee40ba5de9726e7c87fd3ccb065286367f9764226e8d9ff2126a1f69aef196779d43eb3dd28b)
(k 7 12 0x2a48aa32ef25e478cf8d8358ee3bccac55b90b14f47c04c533ca7211012549f939373d4c540495548a72552f78bac1ad3e3bcf91f277952e94787904049d9dbbc9f35c8433d5277ba52e1f27913a8b99f210f93aa2e67ba43d49d9e89d1531b908a72748d952cf74ced16054c6d8a4dd1b5399e8b08f9df216293d48477ba59e1d2cf24243b15023bc0c29f3bd0ec51d21e642cf5ca5ca6cb))
(k 4 7 0xfe3b9721730523648ba5de2fc8d54902bb))))))))
(br 70
(br 124
(br 93
(br 146
(k 7 13 0xb3329425bd535fa74438d22b63af1033ccd464397eff126439664eae4319265991747dd61fe9520e7fa1c77a8e664d482a7a6f8191c20d3a0969d4a4ff252b91733d5981c48157acd2a40c40d269d2527facd7e13b5920e81cd44cd6645606ff43d3c514b9a98bf3fd661729913a870b350a8c8f8b37f9473fd295660e95999171671f759cc3592a4394210f1f10eff59867c5c329031f3fd46cb)
(br 140
(k 6 8 0x12b253170cf28aef51ccc7f9724ce2a82c7c419662b4b99e8cb1c4b9196ad438ad40c831c4b95f85ad72991965cc5e0a6f)
(br 92
(k 6 8 0x1331058bc1c414954c8a8a52954162f2b0879a9292a3170e6994a92b82c7c1671f23f114c8eb848438b321eaa651329510254d2b3792b49c162f3d)
(k 7 10 0x12eb31dcbf1337fc1ca991d458af15e818b9332b099c7d168b88accc24e9717a2a133d2562671f11d4a97f2b7f84253583a8c1351595afc1ff1d83a3e84a569211795d15099ea843fe124cd160a4a7b1599bc422c8799bfc8e27b5b2524ae2b493bc1ff1d458ff84a569e23e9588799a2c94c5d96ad))))
(br 103
(k 7 11 0x1ac8b46452d261034b13b83cd5472523e1473b122578b5a8cfa8b8cbcc5697227c81abc298819c57e27c8132a8c5192681ab64a05ade68351994519f4ad0d65f90345e0ab98cbac11f45e7a9511649a2e87ba5521d693266975683c63e4660f3314b83c944a8ca23d2626e3ecf52940c5d46cb)
(br 78
(k 6 10 0x8fc9c749730f1d3332665ca0a22d1922e1846f22e66e98a8aba9649a7c439d227d473313b3793bacc564b0302dd22658c91746535213055cbcc5c9334163227a97a3eb321c32a8c8fafe4aeb)
(br 73
(k 7 11 0x29f0f2bc5ca4a970953a6668b855d3e6f52e4b030958ba32f3103928a341632eb20e1d3338782b6969528c51a1ee98bb2c3c5162e52e12a92ca5170734a946749d45ca1f056585ccd499a4e95415e612b2912a92bc44a4f315b174aae5d71f08bc150243c748f18f8ad8bccd964cc4169f2b24b293fca694b3a65282847d2e2f378181f52a813c49ec7c9792f99c65e715)
(k 5 6 0x24aa323e21d5a13b78c7d4733077d2c3ea8b3d9992b4f62ef3)))))
(br 154
(br 116
(br 133
(k 7 9 0x13e5f9d44b933266975493ecb12a4595212e45c9d3e2a49f2528b08b9988f93c5d5e15e7f8b75fa2c5797f2515e5fc5e06930754f8752d41d53e495fe73818ff458949734f07599bfd2e4246f22c195063d8a139a255eb3)
(br 129
(k 5 7 0x9fa5c5c565315192b22e8f29e1ec8b8bcdd27151330b63da2456546570f645a4e2f01)
(k 7 11 0x27cb52c69bc5c77ccc5493e4a8b09d5de8911713e77c24ea45e762fe4a27d16cf040a4e2ab311b20d5246d2a778a311622cfe35cce0249c59a521fc8f8bccd263bc951dead0f1458ad254b922e36a967b0c2856b4ae2a254a127c33d16a909f9d8f199a8e3e4cc99a2c4cd12499334ed9ea38b93313b54b0c45d465aa2413d45b0d5222c8ba4a630a929cecc351b3e36cb)))
(br 128
(br 95
(k 7 10 0x13a94acc54a524e8a15cc5c4595e598a913ab35dc2c42ea621227572739991f41d0b217092256613393d5c85a124a6666554bac858b32a5d6f3125988eb14257489255245793f5911665349292d47991e5dc5d1245c8b548bb177172d57303)
(br 81
(k 7 10 0xacc1c45a8420a0e95081b0d2a4f903459942b8712760e1f62a0c340d1759329a45d84de4f3d1164cd5b52e2e657990775c2443d332ccfa1e665bbcb35a85d996a5ca4879379dd662e2963dbcceb84a243a94b0d21a4faf123e2a0f33eccc4f9373f99e8b28a9bc5c8f976678fec31e675c24caa9)
(br 74
(br 92
(k 6 11 0x1cd12b30d649c0c0de2dacd1235873498f6f31035792723ef34f884a2566eb2121ec7741cfabb126358fe28576c3)
(k 7 14 0x7716707039abcb33e8b345a2e5acf4859075dd9c59d2c9890b22e85a0ebbb38b3a5ab2390ca2ce162bc73195e67590720e731957709045d2e0624c33cee29f31424ca8b799075988b20f5711665425d63c4848ee22e0e73212655d841e668199e3ce965d9cd86a92522ecb38b83ad0b398733dacd6a15f0b2eceb17675ca61289))
(k 7 11 0x1e24ea2c25dde548b959aec59916f312659bac172c33cc5cc0d3a1152b2b54253a891e625e7ab9598b94f9ac45861ae4186b922606bb4e9424f89752c50cf439c24b90f12e52e8959875cbc459665d90761d5c7983ed2d865dc555287))))
(br 132
(k 7 11 0xadbcceb2aa5c8759e68912746de675ae67a17e83966eb92a74988892b5de2b456a7e4a051aa636ad618a946c45a36ef799d6cf11724a5ca44ff8393d146913fdde45dd60ea7f8ca194ff83aa44a867d2512568a3146a19ee7aef8daec194ff4a88322d7e49c933ad3e52d27598bf15a5fbac52d0e1d60a9e86b569293fc9d5face4b0b)
(br 148
(br 146
(br 92
(k 6 9 0x49a7d2ecb03597e734fbacc329643cd649acc45cc34a89521d0559aec2cd6a6184eb0d9e254bf49836afd7703)
(k 7 11 0x28cb327aa5ab44a93e59a8424cbb5695721f331dce3591035195a196bb42d6642d3f310a327d7e28d4b1074e927052965dafd6628c5d84f59c145989381976bf508519665d95c8156a44598b32ec9350903568ad27cb31032cd5abb439032cc65986cf25665933859d681a96930aa0e6af2ccfabb4a92428c51aedde126eb15a5fc2d3e27c519429d1461cd7e932ee0669))
(br 158
(k 7 10 0x2548d8a181aec124facf065508679cd2b0b21e2aeb38584abac8fbcc418411f52b0b45d3c2cd120a367c0cb3568248b32aa252a27d032cd72b51493bccb568932ed4240ccf0cb67867c6ce6a94a8a92069321ecf07e87942bb5cb0cac8b327cbf28d12509592567d4a8a143d7317)
(br 152
(k 7 11 0x65ab441d26678af2cc83aa4e612596951763ad2b52ccf2ec43d2752d662dcf341d530b4a90b17e4aaed5b4f0a32cd1228d030cb44acd5ab50bb508a3328b532d5a0e6a92069308b28cb59d9968db3ca592b39aed2ac3)
(br 164
(k 7 12 0x44bbd073ea8c59afc598a92cd76274bb6196a5fae430d76778bb2ccc3ac8cb46c4cd1b43eb3070815d912ef5190753c5cc5cb55fab430c87c2d1bac97e2e461917166659863ec3d261267d30d7643c878938b986bb5cd2e5645cc322e99987670cb30c61aeeceb908b0b3c3c545988b5dbfe664ce2e32ccf0e6bb61d660e95)
(k 6 9 0x146bb17e82cac5998646d4646d7e32cb524e5db0e0b1f0c39d8b3879072dc83c3c67895c5cc35dd9d2a40cb316681976c38290316aeb0a18baed7eb9)))))
(br 152
(k 7 12 0x42cbb2165da845d8a324d3ead085d3ccb568659e7152ed0b33c7fa1615c63206875d90b21679a071567d3d2a0be65ab414b8d9fe7f8a8454e71b3fd764546593d39c6d9e9561aa485861c0d9e12ac35d865b3c1959e2a4a15db0e7ab90a1a5d968184ac5433e36ef5193b146959d71f42d6689)
(br 120
(k 7 12 0x9d0e2bb23e5da2aa122a196598934591b8b867b2cb32ecf33ec552a12667a54254875d87318d9e7d9eaa42667d23eb517717a4a244e92a828679768711295a48bb12a4fb3c4f9669d9291b1267589f7987d0d644ad4eb59c7c8785493ecb8d8a961b3c8f9574ae6640cb3928a961aee7ab9)
(k 6 9 0x28cbf2b44762a95a4a7aa91178f8f345e7a2d48dbce92891864159625de67587312e87accf33ad12206bf4f6162a244c5d052fc30d4f5091787cf576b9)))))))
(br 130
(br 74
(br 132
(k 4 7 0x11f42c16e5195b3713732c9ddebb)
(br 116
(k 5 9 0x9359849cad9661849cc607151174ad9661c7c45d9661b3c22d262769bd662e4c6070b)
(k 7 10 0x4ccf5250bb19eb51be7ab91125d895a64890bb9eae63f111038a8b52b30385878c0d9e32ca323e85acc85c0c9bbed1224ef342c4ae3ebb4c8858c35dcac33d6a2ed873d1762cd6a7da2573311263ccc31668921f0b12559986bb0732ed867d8879bd4b92a4e562247db3c9592b929867daedde5745667a33cc32a2fb98893929be0729)))
(br 64
(k 7 11 0x59ca5090a367859a8ccb5d88ba069333ce31922e23f11ac8ef849033bc28d771742632424147617795115e8ed855581bee6289103989173beb2206b5206585defb1de5989381c965224e9322ecf45467c0c7da2ebb8c85dbbe12ad1038592949484acc85c5c8b9f703499193bc8ca6292c0d9e2068babcb35dae43f9256784f55f17858a3658a5a4c22d271521ea5c2d661669d42ca5a4e06e9)
(br 54
(k 7 11 0x49e3eb3146cf0b337aec24e528488ba06cf8c9c48f91740e3a84884acc5dbbd03988b31debb088cde06445defb2231716677c267a892624443bd77314c9033bc5995d81cf440d3a5d8b340d272594865a371f0b36591f77aee323be12a119642e2e77893a970b59849c94c329627a98a529337c2e06e9)
(k 7 11 0x27cac8b33be1215e51a7c2dc939bace3289049c96523be122371f10394a4c22cb39baee32a11762edde33c659f675a06934f857a4c4ee529eaed66b90b394a122cc98a4b0324aef1df0956825d671f33cbb24a9d206778bb24a9359ca57227c28d96ef216b3098ace164c52549c0dd20deb30a34f8cb59a2451881a4ccb4f857a4d66e91661254f9672949849a7d9e252b35dae6ba45))))
(br 136
(br 74
(br 143
(k 7 11 0x14661c6c338fecb14649bac85a1e9986b266872fd7632c45bcc22493949e2eb9facc07739aec22d092667a44a8e364f5e6ef08b799965d85ccf5d7171293ae7a8e839a1f291e661c6c99bfe625d44c9865acf47996645d260e69945cc35dd55732b)
(k 7 11 0x1d703206fb073989732b0931e2b330e5624cef127177d9290e646e3a8981c54474949ff3116649ae6560ff4485d94cc6070b073859f675822d7eaccdc5b8f62256b2981c047d8112fb9883dc6e7aef5da17091035f8abcad1740e7a23645d334adf7494f4948bf8dcc62a17f3125681cf6162fc992a45f8cb3710b3ee623e8fb42d3d2fe8b2914d4491740d7e9eae602f3))
(br 138
(k 7 10 0x4044fa24599de22602452025095a146ef27cb344d244c451d255a22e77a3e79a8d12810448f347d5aa3236959f6bfa4933266891123bc99c5e8a1867f2ecfa6f1375d93765a5630e371f9e8a321cbf09a2fa6e65ab421cde7986f3cdf689988fb3cc2ee067dcde02a9)
(br 90
(k 5 8 0x28c9599675acc4f456d24892e606224b959c2c1dcb31f489948ef40d1e3bc9f2cd7301)
(br 58
(k 7 12 0x4c42cd035fc045993146506658bb77844a8e024c5191670122d740fa56a2e061125da3ea3778a2cf45190b81afd3e11f42cfa84a8a2fd227323e8592f2fd76ff59d242133d17755449b4569122ed0e27a524ef849febb13d569494f55544c7c3ece61e74532c054610646cffa49179baec116ffa4c2caa90b3acfb1d67d9e665a2c057ea9)
(k 6 7 0x3c9465fa4cbb1f6212a35dbbc28d3e45cf35492b3ad66858a31f628de6ef1e7031461f7455faa60265)))))
(br 142
(br 129
(br 74
(k 6 12 0x10b33c1124cbfe162b31b679bcf306f4959ef11262665a9f68911e61b3ca1873a5a4e6245cc32d4fba48cf24e4a26661cc5e7291722dcf116e49ae5e651d4352c5f95c3c93254a3c44bc4df01)
(k 7 12 0x4041be02b5133b08df251295c86b24cfba4867ad42a4b34495b159889342ccf928b51729f112789721729f3cacc8aaa6034b20ea48ff2d42b4892690638c56628c96114299a747faeccf928891b4a980a8c5c9152d69250c2b6866f21622c7349d2e4a12ba4ca4ff19e999434ccdf258c8678ea1bc49d2e53252d4568ad54c56624fc4ed5429e6f99a7ea5c94aea92b50a999c5602bf))
(br 139
(br 116
(k 5 8 0x99a86af22a67a8c93a6624e87a2c44abe16b30e624d521268b5989351b2c3f99e4cd26c3)
(br 74
(k 7 12 0x11f11f5da04799666f1f6a5a560ef4b8aa4ca1851d2ceb8f839966891e6619fc57aec27cb9a5a4e57610a5a05764ad2725172ac8cf2ee4af110b3ae3f0922a0e6b324e161bdf61bc399e2937993324d8701)
(k 7 10 0x425494644f9165992f2fd762a547010bb1e5662244053ab315259aee5e15ef315eb31194555227566bb5f9bc2ed46618bb598b32b52510b59987015a9018ad642a4f22b456a7c8aaa546217271ccbb0f33ee03155fa4c3c949293150ad94c9492c654681)))
(br 149
(k 7 10 0x2d51526292972f1049ab62a24d3e59ca45da2a24c98c551f2325ca4abb59cbc4988b0c6bb548525255d9cc496329d59afc42c4c986bb5c8f30c661aee36132bb7f84c5525c932bb7889fbcc59a2432cb33ce670b0e6598a5bfd86bb1575d8eb978ffa5a4e529524e16e95998454750ea9399aa59645493c2c37895b084ea5dff335992945586e9)
(k 7 12 0x1494c5191465f99679c0465986e9099ba596117311e30179931236e961c5423f31405d61271f659153a5091731f61846e2b311265bc05e69523e1d30f2971f2ee764051547de621e1132743c8fa12bb4ad64839124585ca1d761255c93d154bd2c3fc9d5dafc4de2a84a4ae9858a5b2c80bac8a9d27fccc2fe02f323232ceba597e22b3312aebacc7e7eb3))))
(br 148
(br 74
(br 132
(k 5 8 0x75acc24e7a24e03171f6125ac994ff27a56a4b1b125ac9025b92532bed76ef)
(br 121
(k 7 9 0x40c9ebbd9f1b0b98092b27a80d14959f4284e633ae5271720240e624ad722bcb3409032072b49899cac49917035bc2c28b4b2562a4ee448735fbee921674b53c7d986811867d97f471167da4c2fcc2459867d8fb22cc3a5ade6315)
(br 143
(k 6 10 0x22c7fa66568baec5da0c21f4f958bb3ae2e9305864b1b778eb8ba8c4990f9592743e16256937588b9fe875dacc3be768d846d4b39aee56c3)
(br 55
(k 7 10 0xcb1ccc30af8a8e9172af85a1e9323665986ef19632ceb398b1abccb13e57bad061d6af196ad49c5c4ce563ae0225665a2caf3ad261d6af22c7fa5c449ce16b30e61ae022cc16eb39996a7dcc5122628b2b461ad441d1641abd9e2a4af22457a7c30d523ed2b579cd2703)
(k 7 11 0xef1defb4ac3bd4661c6c224bb598ef61c3c8797f0b0a35d851a245caeeb21047d0ceb949c5c659d661899c1c2ee670f08ad64ff9994b92c2d662cc1ff3359c2c85a2a9321e30dfebb958cb2ec87a368b12b8ab0dde2e432d46cf0fa5caec748675ca4c859967588328cc36785d19483c545c9ed7642ccb30ceb49d662f61)))))
(br 84
(k 7 10 0xbb2cc67a02a317245e02bf17e7f8b7147018487fa1c508fa568ca7fa8c4c6b63fe921348b99602bfa29d4a58ef21cbf51c0d2a321dde24e6f6156856a2cc33ec77a066f0de79d14619f65d8c32ecde3bde67d8c8439a45193432ca3268730f377a8cbf7da244dc831f661bbd465f994a78bf28c8b30e9240cfb9b8a365ab66315)
(br 64
(k 7 11 0xaf2ec2ed728a96ab315a2b566194b54f9ac6792624e4a5a85ab3d5a7923256832e7a8910367ab56a3bc9b9df610ef7d84ce970356cc47d9033bde7198a88191740cb35d9267d20e24ccf0e6bbb09c46597623665b3cbb7796627e06ad92a8c40d3e5791740d462445524d66041d255f1728c2768ba254615b4b49c0c37a7622456a4e96097a5a4e565645524616b322e7795a59b0e2ae9)
(br 54
(k 7 10 0x21289059cf5420b35bcf57227c8c976b310e51bbccb451862367da8cbb778498e6bf126274935bd2c579426f8190b0de28c37c0dfe2e4e95ba742e4de206bf7faec93598a597efb0bf3990649bac32a8c564b724dd6b319e3a5262dc93a590b1d29337c0d3f25)
(br 34
(br 89
(k 7 10 0x9e4b9ac74c2c4ba2497aec2e6925f9d29d2065a90b47c7799715448b91de1ad6ae94953a0df150e237c9577590b912b4b9ac5d978bb5f84f8df0322caf74a4c12e9395a1645474c2e064645197f255d945454749264e8388fa870fabf5dc9692ff)
(k 7 10 0x1463a636bf1f449ab419ec35a85794613ae95aafcad45c0c5d95a57845c5525074a327d2262b471335d9258d916ff51bbc5c8ad458b93a596206bf12581ba52622a89145a39267fab48b8b58d996e90ca24ce224cff56c95469f))
(k 7 11 0x579475907d19e5f95f0128517031425787f96e651f72551bbc4387d9d6730ca8b5f88f05d2de0265225469f2022bca344851bfd761acbf49acc2d6b221c5aafc8aa4a2fd6a8b81850aec61976b72bc3fcea3fe4aa37788707128516bf0e244a8d3e2bca30a32fd6e7f9d45fc544e976499732517244ad56749))))))
(k 7 10 0x8b895a488dbbc5da3685c5e7b0907fa561e2e4892563640d9e2ec4ab0c449860e6955dbbc3fd76b38f87f8b32ee5646e069585cc42cc5dbbe3e0955da17091665d9be2f011f6818fb3ad036788dbbca90654397e6f5d8c307f8caef51c6c46dde95aec54bae3f19)))))))
(br 76
(br 98
(br 93
(br 129
(k 6 9 0x20b0f12e20b212429ec44b2ef0f60ba811652e112818292aff25298a2241926bf13a27424652ef0d627bfe4248537274ff11281828a922d7e6f)
(br 119
(k 7 10 0x23646cb93fcb799c850510548656999218d85ccad2158d0f4ccde6312b8294153c4dec6a9bee221947fc8490a7b412968fca44849550c46367312a8b9212563e26f11122acc85f62dd1125288c7e3683)
(br 124
(k 5 8 0x11f0813fcc625526254a73986323e7307f4aa4d732b2524ad19a990f41e8a54dfe25490a057333)
(k 7 12 0x3fcb90b92225cbfcce931054a4a7a67118f9cc7f9722e51f3f88f92b41e8e47e2241d2b7fa84e620afb0bf47e165cc48d2d637d89796efb41e672907a974e63295716d7dcbd3a42d1f1956f53065399062f9254ce3e5fc6d17212364e888c6c3dae52a20c418caa740c5c29c834392a1fc835f840a1c1cd0ea7254bf9584594c204ff3798c50465539cc9313a42c88d4ce6465023291f8da0e42a9))))
(br 117
(k 7 14 0x3ba32a90e64ac65243198188f9cc41451d1f3ced27dc747dca4e72b4a8652328fa36792172120c15c533ca4d52a71330df03459035a82e8df332630310337a0d52bf01bce60e66f93a2e424ac08b97cce4f197c847a4c3791e12194ccc4c66f0b5fa2e06b7)
(br 121
(k 6 10 0x9f2de4e152838d9fc12b4a92b42e0a9f2de4e3bc20d0288a7c7aade367312a828a7c154e2233d4142789f3be0aa7216b72fd0633cbf49c0c21d054f9052548fbe4a38de4fc0c8f9298dbbd6e8b)
(br 129
(k 7 12 0x9f242415218ca9cb71522e482bfc9e8ff959058c9cd4e42cfb5b97e930f24a9215a853d373291b98a3a2226b48c85054f9014c5372a6196160d698c2e228f15935a0a9d2624dc5988c6d7e52c4793e4a5df2126249537242ef2093126f1948c148d91e950d29884ea433342e520ca9121632cc66e26f0b8dafd6e8b)
(k 6 11 0x9522c4baa423721398a95396e0a72a50246e23214b8970794852ea94991b09ba375990839d2e5288ad409194c864eb71264f91b5faa516fb)))))
(br 90
(br 89
(k 7 9 0x1ec8b2527f8399ed732b1e294a22eb03fe424863b337a87b5ca74a48f12e44aca4de22c4ec0ceb1163b895474d65dac8819ec79937819ac4a972eb88c04406b24a49d292b93789515e4bae50209580ca42fe4e4053181cdc1949744ae62225d0f11292c0dff0b)
(br 97
(k 5 8 0xef10e90a057240c4f6372111f8dc4440e8e88ca52acf19e77903484a1458b92225bca52b01)
(br 81
(k 7 8 0x11b1d717045c4636ef11645d031059ebbd122923fe429f3bd729d11620445a36ef4486b1ec22e22f31253d62eeb0f635888d452539c6d2acf116818448cab77d83f9752a3ec7dc844ec0e3a0818e73779a562301)
(k 7 11 0x14240c9d222cf5ca7c33c7f4fa541425c87ab3d2a734f90b404af1720cb598096e7381bac2532725e664045095357c2c4492acf39867c5dd61de8095e4bc84a10de3f99e5ba55e62fc0955b97e8998a4b0b12acf1122de622fd2217e4aca44497e4acde2212af18ec06068b))))
(br 74
(br 93
(br 132
(k 7 13 0x81444ff0809119ebee6e23a82a4d474457250d4f1f73d4065215e730a27f2229795e8b2aa7a96758c57dbd699e8f544d1e364a54720e98a4b3342dff2118644481bd846e0f3d236f50cb012ec5c2b28bcde822de524c5257f9294f489252a3902657d81fc8b20ca2564cb3d3d636ef06524aaac1c32cf666f9)
(br 143
(br 57
(k 6 9 0x11b0ef3d6223d4bb6d2522034d3e529564ba28d537f99450d2ba3893929338ff2b498a9cadfe2373d242f51ea5d48dd565e8291b9ecae22a1)
(k 7 10 0x7d076812a67f2a66b1de8b9ec5c8839ea8b7f86b07f7fa2cba1ac7b1fe8ba7b0c5c9fe7ca2e0fef10f12e5425f1e2409421ed726795a4c1950e24c8b2f8f15645cc4481256933385ae561ea83ccdfe87194d62e4654acf6b314f1d6222e4ba4087cbc433a0459ae6da1724099cf61deb7098dad592dcce27974ca83))
(br 165
(k 7 10 0x40c5c7f1f2779ac77a2e7b0ef4acd63fcf62571b05f959217abfd16c311622c6b4385f1de6740acc1fcff22ebf2b8f91ff2120e504f94152987cacbe484a0c5c7887f5ccac95bfcce930872e88da17317f83fa4c7ca5677d1c53d073d64295bfd4273)
(k 7 10 0x40ca12ce5fcb6373126224d475c832cc5ff2124a43d17485eb411459e91741e4af92022e551959121cc3fae446d2b5c882519e8f10f645cfeb95f84ce2f591e33d27b217ac4442c42e567328e85a2662222554c47890f9892b88ae67b05))))
(br 128
(br 136
(k 6 8 0x1947345bcc39c2c3bce61cd52fb0e62e566eb26e5c8bf1124f8894f4e72929e448ca5fcdcde42c564ca39ca4196ba9e8ebaaae5e703)
(br 142
(k 6 10 0x45c485463d88953c733c516f3039ace4f0b1525564e0de891dce6127278bbec398733c67e0deaca8e7390bac1dcbf79873379550d65d24cb75c845afde303)
(k 7 10 0x10b5cc84242b975c7c8585cc85f63dc5c799f6485d68191720678a248f94273498b311642d5ef324e57bec4f8e70309f53ca39ce4227e06eb379033cc819e73b24e81bec90a12eb2061ae5b0b5b8ab8b737a2c818b72cd16f31430b11651bec598a19090b81bacbb29)))
(br 133
(br 129
(k 7 10 0xff4a51d093578e6b9253251662ccce2fcb74589f3fce6284a699441afc5cc14b24f4479ff4f1661cd5e5ba24a0a525d69a22cba6508f3fd1649afc2fd279b9592de53053784f6365cc451d24f290734f84199d7e57c15e731)
(k 7 10 0x24e8315e7310629ce63d62eeb23e46e621cc94c9e7a3d62e4cd2795bcc57893abea64584f4f282abca915e5cc9e5620aaf8ba4c52d0213193ca454a1eff45881293292e5d62a422de727579270ba84dac44d649991f75a4f113fce6b3))
(br 103
(k 7 10 0x49498a4a59242176523bd2188c7c28e76a5847d533d41e36c314e1cd5254c54a4d5efb0b93c63e15239c8636525251e2f58bbac5fa0e4751198a7a24e4a24a730e6c32628b0ba40a8c495e29497293a583c662930e6a7116af37c0c0bf43ca63a243490ee4497f310bb3d8d8a93ec46dde46e073115eb91f63be3646e073d3d622f3)
(br 83
(br 158
(k 6 8 0x21e94b0c5195ef315e13788c84a5c5d46fb2227887315ef315e4acfb399be530320a414f13f87f1415368e194a1889cd861ac819e27b103a39511d4a1889cd471b)
(k 7 9 0x1471f039a8e420e72981cc479a0645c78a531f75d3c5181be530347dd6206a4ca5f68912605d98ca4e61cc82bacc21293ea3b492363ac82bce53318881bcf339ca5f72b0f388835c6d4628c737d83cce71175873222eb212908eb46e2278a8e3ef5))
(k 7 11 0x15e2fd0f496970315b9fa06f315e6185995e6f819032229e972af79cac28507a488192b79c45074266253e4aeb117a590545e4e2bce6548579be06fb0b7798ef22c7b05fd749e39911535df1b0653c622eb518399ec8b25288bad661e28b0ff4587395b0c3da563c516f32427c8fe2e4f159bad271f))))))
(br 78
(br 122
(k 6 10 0x4f899a8d0317049d175f9ff4999a16b30539667325e66678bf0de7facd77212162fc80a66b39f92f9585397687102a3236bf8b88b33c7f88b3ad1b2eeb3331e675c06431d)
(br 130
(k 7 11 0x186b71f2257278facc519d64ba06a7106154ff59aecac8ef8491b3ac45cef51967271669740c8e9172ccef84aee32892122169f0972ee3e85ace4229f2947c2eecb2511f24cb76191f1063dc9de65e6065dcf5f2b9)
(br 146
(k 7 11 0x22e28cbf81c74618935b824d7f033bd763e5033bc550aa83206bf5184996b378bb25dfe5b9aca3216758935dafd667d0a35f8ee4f88e9aca359919232ff2dc464d6465465f955f2b90ff05f90351adeca6d948bb1fea340c85ace423ac99a06bb2fab318651a065dbfc61976758c381addf265)
(k 7 15 0x1293e5010a34f8a30fabf59851bcc5fbacbb7cc6477899d2440e933d598b37c94709f410bba396f659094624c54a0d7e2cd192422a4b38ed560275059ca483be42ecb390d5572206598ff518b34d2a48d81bd768313e3fd66a7a08798732a5d681966565766f103519774716649d464ce0628d76b7b2c8428e8af98c8909522ec90c0cde40d215bd360265))))
(k 7 9 0x1cceb2bc13cf15399ea3051bae021f6832367db0c328c6a35388728c3c6227fafd76a907b8894e28c44547370a79ec6de61fea36188d9ff211fe27b118da8d76ef2165045da171122e49d1f88c068a2244ae233d405e20ea44ccd0b11123b2199aedfeb3)))))
(br 64
(br 90
(br 97
(k 7 10 0x2b4a4a529511da489ea54f524ead84881a1ca31c44ba06476569ea929502f8b71740d0e23f6140d46ad94a741f5315192a2b61225d722544bae622206a31f4b914628e06ad20e8b9313ed078188da5ca39aa5652cf)
(br 103
(br 81
(k 6 9 0x4851111b40d13310f24843be371144d6414c65c1cfa2b6624c51211f8da2623491de1ce2e7989ec5dd624b27112978dc2445d03568ad22e81a267a12a56c0e621d71713b1845b56c0e4b29)
(k 7 11 0x99c4444c144a4fa41492a629ea0f2962921415130304f95e4bae4f590a0641477b14f545bcc7981567ab9398539ce2e27b290952e6233120a94c9606eb08b45d4e44505111a1847d7335446664f4f579c852ecb))
(br 91
(k 6 10 0x82d658a415130308909fa9e5214f294c60ac521642e529581bac1dec52243bd8a485eaa745bcc2529d3e82cd250914f294a91b12a53bec29e7b031e68d9117dbbd12a3)
(k 7 13 0x69a492a4a5f6a32924abcc5987f166819ad5a4a9730b1467a82cca399c2495a0e13395accf326683baec2a4ca52a42426761799664246951ca55a9d12a7a8f54f4fe4f606598849eaf315b0345895116ad212f52e44a9055cca4399314255a7a8b35ccf5d6a725225282d66060d64f573110b9958b99e95927b1745ca5e6c5))))
(br 98
(br 79
(br 121
(k 6 10 0x1f71b42c2762af94448d87cd64564f54755b172a516870e657a545790353877d64934584fe528ccadf705)
(k 7 11 0x1444592f052528b94e4ad0b45ca782832a332124a8c92b499198bc15170320640e524a52a26ea99724cd0337c442a682106a928c764240c586528c921465728312e0b7b0ca51912e39ae64e2e414cb723b43b0ca44194e5cc66069382bec242484ba3c50e5324e6621d0513d2710e82bc4a945824e0a277217d88799ae52ecb))
(br 91
(k 6 8 0x5d9072108b81907051f21f70581a4c4a576798de20c937da547c87324d03948f9255e61def30ee7dc0e0a9d13320d763e5d63bde62544fdd679161949f21cd7213b3f8cc1606a7)
(br 73
(br 83
(k 6 11 0x40c82abc1217db3d163ec11e56f35793f4ac299e3177588285d94cf43ed3d2e65252e3a2e60b2b20b19819e433cb2298c6242fb42c4f51994c0cba05d9592b29c0e0a97)
(k 7 10 0x12b2945c8b9f2871f645c14818f94388b0cb5dc5c2f99f0382ab45d8879e59617ccf4bc797d88921c7945aa425656484a08f3178590b1e31775921254798180ba511e62f2f22258653217d8791f695798890f2b9089464b98b8486869bd8606fb2c279a2e0aaf))
(k 6 9 0x4850313390b2d529712981895759e62441cdf61e60679aa516af0651e66612f214191722ef9758971f2736588b1d71f236ef799213e4398bb291599293d0e7439488b98c1606a7))))
(br 86
(br 79
(br 81
(k 7 9 0x2067896c3c5032d892c0ccb22e41606fb49ca48b9164450526692cd6360b69d24d963e53575c7c1a4c2459e64cd250d68b14e3646416ec329252829a5f7151354648da07293e64a1974520a693d62e46c659258d91f7599612cf)
(k 7 10 0x13d2547dc14930792548799b2c33e0a42cfb4991542d66af14e8b89d42d6612a748fb8296d270311f2cd0e23f111e31d0b630cd52a2127514ef90953094f359e8939254c606cf06184c2e0aeb0f23c4cb439293a47da1665c15261ea79216424bf05082bc67a3c53a8591d29278cf5118aa1de64d50509329d0b82c76068b))
(br 97
(br 101
(k 5 6 0xb31e446e9646de287095985273fa547fa3e3bd3a23ef945d4e1df2921254cd48f94b94be59ea3)
(br 35
(k 7 10 0x2364f6065b4e91b3fa1c359173fa9c958fe0cf3d3a6069310e4a4873a52627a41cf199a0647c8fcbd3d8da1d3a8b22e2530345d261f71740cef53884a33174a478a06f94e90320643e6a47d257cd2c43d259ac6d9ea3)
(k 7 9 0x8b2ed0f1522a9ec448f93a454955dc7440d263f88ba06937493d1d478c54b09e28ca750e21e77aed1f08dd066acf5192a5b1157c8b90aca1c67a3ea392be6ca1d509147614c47ca125ccf45d91f45d1b67ba66a65)))
(br 103
(k 7 12 0x4ac0cf31f623e93be5177582da1c951722dc16069313a4a90e3a45b49912bb1f2445352262e778ef07d4248ef979823cfa1961253cd4213494d4ea92bbc1ed2523913178d93512593a3ef924a8cc5dd61132925214f0548c6407da591df32524a53cc606a310e538672ed262668dbbc8392909f538fbe44cc691f49133c5d46cb)
(k 7 11 0x23eeb0be8b1d67da8c21e1e7f8e91164a8f94d5d3332faec28ce9459297dabc0e99997cce10e3e5198290326b337497d1643d461d2519e68b12981bed5e470bb4385c99e1e25341495fe1768722e5d9293e517052fb2c4543acf5661f50e3ec5c90e47c0d4617c5987d95aed0b26a17e2b03749093ec2f9852a0fb8aabc47de28aacc3ee562262ebb10e27f2545cbe47c0e0a5b))))
(br 78
(br 130
(k 7 12 0x7ca12b3041d669589f81d864a29c7589ed656181c95f212612679d86be41cf612952b21e67dbbe128921247d15598cf5388ba071d24e4b9770944c645191729d963bd7611637cad0b5991722c5b9bc9ea9e06e9)
(br 140
(k 7 10 0x1665b8a722e22606bb4381456f651d5467d166266ef5d899bbd176585b9f51549606e90f514e5dc5c939762eace5e2673f23e5d8a799c5c92c0d4645c4cd772b74c748a8aa9785dd151523b255189290653c0c19f334194ebb748456424ed2b4393b51b0c5394628cb7146cf928a38ac0c1cd464f62af316e51bacfaf9)
(br 116
(k 6 11 0x10f25c5bccd6622f296583e92a92ca606206b70978392725deab38582f9d43e8deb75d99f4122e2ecb3958ef2ec77b2c95acc92c0e52f1)
(br 122
(k 6 8 0x28c74439e6678a30912e8aa921065994b51c5c79a172784d048fa2e46c5199f17a49520eb8bd663af1)
(k 7 12 0x1e33513584941948b7107a0a8df208ea34a420e4751be5e22527c84face0e6b067a0c849f25183a8ce3251122675508daec45e0f33aacd483a7b41848958972ee0f6120e37a7a048a3a9f81d8459a066f92d0652256c33cc95bac4ad86bb0751de0612e61c3c9ec0c87a2ebb9584bb0c92c0c9ea4abb83d05f20fb072528ea2440e82146599f67a22eb32ec7da4be5e295)))))
(br 74
(br 83
(k 7 11 0xb7bac75996619fc61a5c65a624c60a791318e9111224563a79a48505969723a48a622633db09e6521d681da54921e8ba0a25cfb3d7ccac398cb4ba245790933d2e3a5e20eb79d24619d63ae2e22b4979c74f2f504fcc60a3d512584584ab3d166619761f6a1bbd03518b340dd73194832e6ac3848bb3ad0328c25cbb84cf5f265)
(br 89
(k 6 9 0x970eb839cc21c6f99a2e3ac4bc2e12890eb4f8a8a523d62a450be613385b4242d9f55e931072d844c24ce17cc2bb)
(br 81
(br 103
(k 5 7 0xbb4dc83c94f51f23a4aa489eb17222749077c9f43a447d96f932a0e3a5eac3)
(k 7 12 0x45c3d62ef3252fb2428b9eac322e415297d8f342465c5e3e8911765917758f97983a8f93a4a28ba0b030fa7cbccfb8a90313d81d2c8ba12eb1861d27741ca28bb2c9ea2e81bee529307c972749dca2266e91334a482cf6125d13d8487d3ee524cddf4f2256e18d291de8f9dc909f29711f41c47df33d2e929a79448b9f29499586bb))
(k 7 11 0xf30ff0b24a8b8f37db3c1e4e620e613fa4c1fd26b7084882bed1744a0e161ea758224de79c45297da0d9e4ac283293ebcc78bac74a12212949d3413ec2c44a0a9492939a2a81bed2620e5c9d229eb71e335949f4fb082a250654d1749c2576af))))
(k 5 9 0x1153a5263a59eaf2323ccb348487449d2a722a2dd123ac79bbd9ea30a34488728d4ea9))))))
(br 124
(br 98
(br 121
(k 7 11 0xaf12a13b1945a9c8b94e2562220699a0c5ca54de4453d415169f25641832a329d45adc9ba664164e3ae5e20a938a12b6668b15a53bae3e11d4a9bc7d27a82a9c21d5a5f9052553e2555e3acaf53bc44f97e9d14e3acde578af3eae65693)
(br 101
(k 6 12 0x266a704aae4255e2255727f15a54a2e669f08b1cd4e0bb45154692e42e4bb2110f95a0e8b8a645d2c5d9d687c15422e495a529090f45e7a7923e955487f8ff47de2874155a93)
(br 117
(k 6 10 0xa92bc8f84a9be06a715a4749499e82c96061545c93b050b2a590ead25e2e55f2b8b83eab4af15eb910581a9e321731715acf13d78a9e3e931334153a11ea120a5fa7492a5606b7)
(k 7 11 0x274a909d8e8bf34a7c4153ab714e28627ea7c16b7253d90524af14a5374588b973211054e88b5081d516bf23a34c155b25a58bf121a3890bfe3a751163e93d53d344f54e2aebf52e4b2924a474b953c16569327a50e4a41c4e89d56a1c95998712b4175e2494e6a120a2fc87a48829a64a1bd21116bf38a7447516950379dd3a45d055092ab9958931169d1258187893a5d99a556ebb))))
(br 78
(br 97
(br 149
(k 7 13 0x8aa6aad1772526ab9125509729a823e87d94a234ab487ae4d62e4bb3d0bb50a2a144871fe7592c8423e7b41cb7459153f8871ed7611d37a2c43aec97a78650ca0e46123a59509d4e645cb72664b5358fae426a872668b9fd733d2ea5424e51576ef8c93f92a7a20729093938e624e7352d2f1f0874aaed7305)
(br 140
(k 6 9 0x33c9edae4e8181d67a6b21c929dea399a2c22ca30b237a1e66bb02c9d48a8eb2107db288a87176a7c14de194b923e2e67a51dac51d1cbb3b)
(br 131
(k 6 8 0x9e93d4a8f192a2c4388712acf45a2ebb11d4866a2429ea2c3a93321f3543aed2a24d334fe4b031464f5250d6519a49e9695664a879a92543c8ea4b0337845d1f9ea5423f3543ae4bb3b)
(k 7 11 0x11726aa4ab432a2a2e4ad8285b22cbb20a9acee1e1962f3d0f65c821e76276b93d9752a26b0507b22d42415733d3284b4eaa326a874145d8f345d3d5b1f2661f42c942751a60627e0f651d66971f45c7f83aa548728e3f332769fa2f033293f52d1726a37c9c2ed2a438ff51ccc33c8f499fe4ed2737c0d5b25))))
(br 117
(k 7 11 0x1054744f456a7a95415271715a2b284a7c7895a28612934aa6b1f2065d97e096652fc93a06ad518829cc8facc0ca4b8fa8d3326a4ccdf034f8a351c289ac28e2ead13d8b841b3e0695c15264156f25082a9cba2fc81c14de4cc5fa0a6f1274ce8a2e4a7829753e1423e95a359d427f2935c945c8836792f5dc152649493853cdd3f81c156f19)
(br 121
(k 7 10 0x45c8a84594e99a7e3b2b23a8aa0b1f22e8f9174ce56b90a73d916155091164266aad2128bae53e0fa5ccad2647c99cac8b5bcf424c8ba7cb728c28d9e4f96e8b938cf09f33d4f0513e95c560621c6b13e5ba2c4f9475151545a8e6719)
(br 129
(br 73
(k 7 11 0x7d45d1d25ae9037a44e217f1d568bf28cfb1907d908558ba3a9512915acf83cd49b8a7a86561bc35a2c959f63315232177198b89bba51945c142288c9150e8b88bc542aebf95a97292885da848c9466b1d29709f0df4f9e94622c83aed7ead3a8970fa37ab59e4a42ae3dae4c22ecde45b3e0b25)
(k 6 10 0x6b4cc1fe519287fab32599a8c6f1063da9c1963229dd24950556a2c4584388337aec8aa0a8b8c845c144f88b2ecea3dcd42fcad5d9be4acf07d598289f4a7494f61ed7651c92c1516b7))
(k 7 12 0xff23f270d61d515748552e47d4aa0b0f125748712e4ba82a5c4cd2e9f1059387b22c7d4161eb70ad2542b4954161f4115a474554a89527b055cc5c5f9ff254984a9d28315a8713d28d42257354957220e5f2e52528d5a49487232cf1258c86f5095a7574856cb4228baf10eaa105f21e561165f839452a93093508774aade66bb)))))
(br 86
(br 73
(br 58
(k 6 11 0x74a96c3115a5b2c8a8e91d34b94c0c21e8ed2e564bc9528ce999aec4397e40cf323eeb27acb3e8999e6759971f266416569bd845fc6440d4b9492f998eb32e3f258ebc49589599e06285d68f)
(k 7 12 0x3bae41258ebc461ae60a2fcc32a9c428d863c60a6d206578bb28d8647516950819d6cf928f1659034d65211f033cccb8a9f42e60a08745d4640d7f250cb2e4e305b284abc44aae6a21c4819435d8bb95afd4b3a452d2b38c1452d86415e61b45f9c4955dd3c4969625e0acb949143ccbb27c4f54b87b2e5217681997299288f3fe2a23c94ae60a69))
(k 7 12 0x1333cc79a0675a9c23eca3c4ff658a93c4cb2762a4f195895658b70f0b70313f81a6611f9aae48f9d8ff65a8d4e1bcb93fc4a52238a2c5c92b7f832bfcea950ca195728890f47cde875db0c3accb51812e653dbcc43b0c4a86f43aec4aa8e0f64f90e659ab2e5215e4bbcc43aec4bb2c4a50e2ec7f4ab0d7227c4ee4e0d66781b0c81bad1ecf))
(br 103
(k 7 10 0xb921c475e275043ae4a35d8972ec5d9db0ca794b3993e28c92bc44fca4b983c0c5c8a31528b8fbcc28ca7789722867340caf07539a8c9f92bac7597619546878b09726514654a5228ca929de25ccf63e28c27c7551cce0ecb)
(br 73
(br 149
(k 7 12 0x1150a72bcfa2bc7928505b69698eca4948bb839058b9053ce2b45266197298788eca6060aa6116ec35dbfca7a8e53a0a27e5229dd6659868f059ccc2ec5ca7a48a5ca5159285395e43e8a751767a45c5dc949e93da288aa782bc421cf399a2e1fd8622e6130d7622e61944174c261a8461c1652b9)
(k 6 10 0x2ee6645dd622f1513f2941607250ea5c8ff5d82ee52789733d658659cc99bc4b9798a90a1949cc9ebc44f6129483ecf5e68bae5d71f094aa5168199617294c0c45de245d72426527fccd7707))
(k 7 10 0x78c7d473316ef3099d853d51b0c0e648ace0620624b1d78cac819e33d7590f40ceb23e95bcd6e47d250a340e4a65117a290f40e533d2064a4ff4b9331ff0339cad86a711777a0e3be5620e7553c87a0e39cd65240d2b21c3091f21e7a5d5c851a0f330f72b7f88fa567b0418ef331ff2b31d3c959e240c41e9333949756ebb))))))
(br 130
(br 74
(br 58
(br 132
(k 6 9 0x10f45d1b27a928fb46ceb538eb3ed27291de3be52186ef9eaec8dc7c9a8bb15e8f15e73499212cd6f0b)
(br 116
(k 6 8 0x42c53b2c499debb08bcae2a5d837c9d0f85acc8a97627e16538a72dd230319e2068f46e2a46e3e3fcb71439894f48cd481a4e52c3)
(br 148
(k 7 12 0x166929bc888defb20640cf3225d6a701cd4e7dcae8a4d4878b32bd161cd4e52df72b0af37a4a1e489539f703988a70bb40e576114b53e565bd575b6073114b95a06fb14b95a07258ea4c58481a5731085cc491a0a242ce163bde74f45820cf45192b75d3c8953877a073d29677a07317d8b340e4ab70ef40d2b53881a87319a88da56a1c94a1cc5fe22ca35b8399772b40d26c3)
(k 6 9 0x25648442ce64fc0d1f3123a32cb3217030cf2def233c7f8e693a0a2c90a067f9034ade2a73ee6289))))
(br 46
(br 116
(k 6 9 0x1069f2ec29d770316e5d94e40d2b8a844c0c45ade16b31178583791545accaf2ee560af989732b81a4c236959863e46e2ac3)
(br 92
(k 6 9 0x659771f3bc83a3e628eb2ce161ed9eb511f2130b4f87b4ad27170c5252cf24f0b4f90b5b837c1d1740c4c6165a56d94cad26fb0771763fcac6122e90a763e22f1f19e56577310a15dc467ac3)
(k 7 13 0x4443ed06579e214f037fcc43eca7ac8a73eeda1bcfb1e615e8b29cfb49cac22d267dc0e3a16a2254e24c897d9545b8b77d8b724d4e419e887cac49c0c29687cac57c0d26166b725693a7a2c67ad440d6e4ad2615d12a716e49893a7cb77785b9be06fb98ca446e3e42d299885dc5c799f65dbbe7b09)))
(br 73
(k 6 9 0x3c422e9e40c5dcad862073d7d895d2d0392ca48b85dc765681ba44a43ed7e9ea764e5dc243153d33874c5d2b3f91724e78cac94a7b033c874c5c74c0c7894f94cacc2b9)
(k 7 11 0xb92b481ad474a8c568b95aa1c2431f3fc5c9bd3a207293a4b92066f173116789d17311256ff5db0c24a848f15c9ed3a20d8a12b61ba5095dadc819664194647d0b0f641cf612146f106f3ed07295c903206b962849636a31f70317274cd47dc459e32c7da0c84bcc849d25ca8cfe9f))))
(br 86
(br 154
(k 7 10 0x146f3173030ff4a445a2e53ba48bae6063a4949d2849d5669308f28c4a50ea71fcbb7788b2d412516cb14e47ddee925267977093ab0c7489d5c8e925274cc4758af8da17093a84e972f30fe212f34bb2c4253aa30972be16758a72532581a4cd29f)
(br 54
(k 6 9 0x28cbb253031033be5228d0353894c0d9e122ef5db0c889fe33ca232c4ea8cd29f0511a45d92978ace563a50923cf18b898ba5190de1f6694f8fb44ca60693)
(k 7 9 0xb91466589724576ef0bb779664a4bb45b0c749293a6063a4949c566931295c8a324a933489314640d266911b8fa170921681ba4ea127458ff4b88b24e072912e49ae4e29f0cb2edde33c3f976ef2cc8b618cb3c43fceab308f3fcf17497303498791d2849d43ccfe4b87f25d9640c7f25d2622249c5d03519a53e59)))
(br 78
(br 79
(k 7 11 0x9ac2426acb519a41665f9461228cd3250652264e8185d0ca512c88a8eb3ee4e33e06911d693c26431908324df6659193bde61617da4b2914f1981b148588ba8d964ac1ce4f0b598a7244539a606e924a9e93d78a12125789a49291f4acaba069fc965245b8883cf4a72968d9077594b4fc8381c949e8cb3cd1b8fbc492c266a206a72d416efbb0ca47daaa28c93929a642b9)
(br 89
(k 6 9 0x4a440e53250909be4e81c643dae4398ee3d92740c85ba51622c37a9d12b72124943ac25422073d494cb206718c90b0591c4df2b11637c0dd21757293)
(br 119
(k 6 8 0xb545c5dbec629728cbcc9093f8cc0c46444cdd46112a31ec208e91f71948a2e064648918a8b79adc949428c972c3)
(k 7 10 0x29ccb20ca31d22170932d4293232c3093628c30bf8da1709929272ec7d8b79397691177098cc845c8b95d892ca490c64e924ab949894c956e27a0a1349ce4b2906f498fb5b94f190de5b94ee93685ba249e8750bf399a64b292b29e883288cf369371378aa8e67a4643190915bba51703))))
(br 90
(k 6 11 0xcf19e799f625d9661bbc098c0d4e79628989d51220648b14518eb53a256e61a2cb30ea4247f166459d6a7509032cc539670b748257294f60675a9c245d6cf5c834c0c5cbcd8a9f)
(k 7 11 0x22c7d8fb77916b711212140e6e8945a4c77a060fb94a325cc0d6e2325cc0d26a7176418a71ecbb1f68336844aedde253210ba2425d459191f653ca4db0349a8422cba3a8af22cef12645c0cd2236fb32c49917038c8690e64b975720654acbf948a78cc0c1bcb794a325cbcc3ee3242cfb2564ad4b929f7039497293488cb197171e63bc98922574d33781a2c24234d64ca1272912f215cbed129f)))))
(br 136
(br 58
(br 79
(br 144
(k 6 9 0x13d524b30a73ee9223f4948847dd63ace64bcf6129523623c737d853c6dd6f523e29c8b8191b0f5549cdf6c5)
(k 7 11 0x44a5446d3333d5a4c452666f522e3ad4f351666f23680a165266624652f30f585c252b6711612b1b23699bed4611701116c52167da560612a46e92cf095989eb0b1f65ac05d6bf11254884a1c3acaaf111646cfb51a3d5a525095a92912b46cf23c512f523630851c6d2e1d68da9d0b39c252b3d))
(br 103
(k 7 10 0x18b2115a44a3278c0c46d1240d4e23d5a524f340c4486d5255b1b51bbc288ad146bf8d9e22fd31242f52368ba07493c8519ccbb08b1cd5e53857195471b1eaf144a545f90b3ac651e67dafd2a224bf27a5fa543cd16519966e10ea313d484bf45b1447e929e89e97e7398a56361e665b15e2a9)
(br 91
(k 7 12 0x2254628de6ef1feb31165f8a49071b51aa4142bb40e425fb14518fb7789ea42a713d484ef44a02a345ad43c87d1f6f554a122565f9ea4acbf3cd24958fa3c4fb7aaa509bd823eff4a5672b12b498246628b59c2c5797651bec27b35949e2eb08b3ac9e9965278bce9e3cc45c2ceb3ec28caf1b3fc5182fe2a81a028b48879a2cfb7a9947abc51295)
(k 7 11 0xa717ead2425f85f8da78cf55b03055d16bf56acc7fa422ed0e2eceb4f4a356aa4948f532d5228aeb40d4e5190b1129e9eafb28e94cad5e4acf340c94bed7e0e6a10e70322e819e42fce665ca509478f532d0b0e65488b1f5772b0bf98c0dfe0b28ecac75bd5e295))))
(br 46
(br 74
(br 73
(k 7 13 0x2bca90ee2ed039e97ea1045cf612949521f6bf2a45f9379ec243b90b3ad033ee7a2ba7da5f319592b3ed7f29509cc3d4b35d9963d6162a44495294aee56224bf4ae06ff0a999a2e17e5995e7d16457a24a99593d4551719e8ba25eaf112b3791730cfb23f2baa830e570f2889ecad17788a30de3b91f9e8fb5f86f30e567319d42b9)
(k 7 12 0x176206bf45aa4194e6a72063cd7225c4f6364a5d67308994c0d4e1e25923678a25467b08aa7aa78d9157f88dcf4bb8492b08733e373d405524ad174f42a67acf0f67d977015cb0c6798a3f94e4c5010799cd4ea116a3ad4e8f8fb0e633cc53dad4194e6a779926521d6a7848cb46c518fb33cf3579943d62ef1448759e6b53ec9e8fb809fc3ce128b9f68905a9cde6c507325c47ce6eb5a8f37db3d729f))
(k 7 11 0xc30ff49c8451986ef0f149acc25c910a7489493ea2d9e2445f8653cc0451a064843d8d6bf48ae4819d61e681c8516a14fad4539520f145a2481a8436881aed0b3eccb11737ae512a949824c81a2d7e2e642a108b819f67999645cfb5ca253ec5))
(k 7 11 0x1dea32422ecc377a846585da2c79a5c78916a311578a1d86a90a98a9ea23c2ee6a7aa2a87618a949867a8c1468f7ad6450cf53ead03bc6c46d46cf146c377833d462dd4ef524220677a8c90a9d6e89285161d679a9cad2e479845c854ea14fad44f827b1b22d3ef313e45b2cbb43849c0c458831428b81a7c4faa57ec5)))
(br 142
(br 58
(br 79
(br 116
(k 4 5 0x4ad3acb07393c2c0ad9ab3d471b)
(br 144
(k 6 10 0x3eca962849a8e794243ed421bcf3294a9cc0fb4a9cc8b81873759468f062cae0612ec585bfc41cbf16495808592a5ea9d)
(k 7 11 0x4ce12eb1d6578e6f310b39acc15a938b8899a85692b3109394c944ec644ec06061172a62b1b1198ba6b33b3a8c41e02404a15a98a2cc7fa1c9a92640ccb7fa8d5a13a932cc79966872921bc613ee5252509839cd2b4b02b467a75265b0e6fb8188196b4b16b1b20212b494ebed4612a9d3ec23e9294ad5d60a999bacfb0b72a6670b1014e98a56c0d16bf)))
(br 91
(br 74
(k 7 10 0x121242a49d29d3c41fea9908c374921848e454a123a542788c31865dbfc418bb61c6cf12388f2163a666ff3c69f7110b1e6923c51252415e6646e2a85cc55241e122573312659c2dd3411079085fcc507818ff2fca195885a9652e7eb30b3859f72115e5dcae9e29c59a06573c51329)
(k 6 10 0xf353ad474a029d028d2153a2d6a02cc8692a11465fc05194ec0c232593a4a14eacc8d9fe3d47497e7d0e949a853aa9))
(br 73
(br 74
(br 148
(k 6 10 0x81a56f117e8794608e2dafd7628d1e13352e168b28c95aedff4f0a4a4a51a592b74b2c2fd163ce7e8b8fb41cbf818858af29d8a92da4a5bee5673)
(k 7 14 0x1174ac1e64242dd24c445dd6799f7213a5091c8fb42e83370af95a06103399e69245e1232d0b74a3c28a8210761c855241c8b907a0ab61245c5dcadd29d10b40e921215dccd0b848398b34acc30b166908512861695aedd2ff12b406064fc75c5c80c0c97cad524add2f1))
(k 7 10 0x28c5197e74ab4145465f8cb28c8cafce956a743c52914b7f9e2a30a37f965495e2bf5692540416546908ad5fd25194ec0c176bf176e956919424809eb211165dafc42e92908bb25e56e94eacc256a73fcf24acff978a714eff90853bc45d92b78cbc819fea312b7fba55a12b486aaa108ca932f56a1c45d962b6162b4b312ecb95ba53aa9))
(br 97
(k 7 10 0x11ead274808a320f01464f54e88ca929d56a2c4648c95b094a4809eb214eacc7f8cb2ec3a66a87568809477ac843e94233d5a874eaa4958e910181d1c74cd51e20747284839ea41e02a923e83c253a0f349262a9424525618a99ee98d8cb2567324220f2140c53a3f2b25839cad0337d1e521774923f0913f2ce664cd2b5dba44cd6690a0695ca5fe95)
(k 6 11 0xa9659e6950eb3cd2b211194e92a22d5303028dd31b9084a96a569468f12af12329d81d1c276061e685a5498c6c81a3c7abc51284846d2aa37485d88dc0cf3458bf3985fbc47351a5451ab55335)))))
(k 7 11 0x284c52422425faeca14996e9d03cd3af59096eb515a6284493a8b5a90117ea12e44a5465fab422d7ec549844ad42254628c9322d7e9d5bc0c8a9ea12b14e79a5895a6e8b256bb3acfb97a4d8aa910e5f9465c8e98a8e92fc5fa8e4a17f3324c29e425fbcc2da8dea3cccb24c7a8fb8a89d92a8d5a1e651ab453a84518519e7217a8a3569210fb3fa8d729d5a8acbcc7d8fb4584fcabd2e528b81afd8a9f))
(br 91
(br 74
(k 7 16 0x40d2b0e4a93a42cca92bcef2fd163bde62ccdf412623bc85cc6c23fc49c3e563a445d846f83ccc81a560833d32a9c83a561be0677bec83901908fb77c243eceb838a5b0d2b0defb256f38a877a56bb0ef4ae96c387895a4c45bcc24f31459d6b385859c2c83bacfb84d3c46dd6518eb1f6af988a3488fb46ceb84a7c3eca715c538def11f653916659887b131404ca8b48a1289)
(k 7 9 0x13e9095301206779662fd527d0ee28dde5989354a8477a160cb0b5983e9173329d2581ba477877a464240c7dc854e1274b484bf242ef50848c844588b81afd3ec51864e9462743e912a314674a9c3e98a3a54e40d0b3ee0321458e928490b153eb5))
(br 73
(br 74
(k 7 12 0xbf24a823ed4130ca2196ad29c65aa5e2096cb27c959ccf21772b749152b48345166135839ad5e07750aeca3749f442ce64fc87cac4791515f0b39c0e8211f39cfc85a1e3ee2b2b07da971542ce7033c8bb28c8f1e67da0695a3e32cbb3acfb8394b859cd423accb1e73522a87cac87c0de33115e4c6822428b889a9cf47d8d661c065a24e5d9533d2887741d4309)
(k 7 11 0xa9484a32fd1917f251164f5192fd667d0bf5988754a8422c9f818a159ba4748bb5f9967887fa8cbf1497fa6ae926a4593536a26064bc84d2c870368c2ff5dafca4a6ae9598496067d85165a8cbf11729e0685ba53e256bb29298d2c81a173d0bb32dfea354ab44f457c844954256afe0648481afd3e0a795cc46586909a73539e45da1d52c5))
(br 97
(k 7 14 0x13ab33bce91b4a94844ad073991b43d969520628dde569523ed1b40c77a07611f68da073d177071454c5532b099bbd2b8ad3c8f91b959decb4a890a2d6b4710780901788ca10ea9508989d2654b483a3695976a12969694245d0774d3c29ece4c6962867a74b2d2a1bce90cb51931212cb4a9d2652855a0fa56a2c909d2b35acd41768b569211dea34e91b41d2b17695d3c95b2d2aff)
(k 7 12 0x39a8a48a547591618b3139922bf16681ba448a132113d25439afc830a5c55dea37d8953a44cd2777a8d9610184a54b5758749467dc5490a967db1474a42b518a3a5215a97424516759be074714614665809171bca74c453a4429e7a8d9964f50775a17094a8f312e57acc9eb2c32a8c53ba55a0a3929c4e9166a11e659946ad5acd4569960f650d5785c0d6612a4951916ae94ec6c494e98d909a5b2d46ff)))))))))))))
(br 122
(br 141
(br 94
(br 93
(br 144
(br 91
(k 4 6 0x2bd1f3fca1c94a38a1398a395d0691c24fb)
(br 84
(k 6 11 0x14726661cd5232460d2a10539064f9f95e659ac2420d2357bec286838b87113a832469aa9d870f0e2658a4cccfe438731fc8b21d4eff)
(k 7 10 0xc31870545c9988961bfc8f89d8795e26425a5482ac4a3a46a110661a94ff4314229c84a85d24268a29ca561850c834e89d50b0ce225c09228c252aaf29c3a90f3fd86a131cd44fe0a0a728d4d597f8af99852c14ff187358f943494284ea1ac63195124ec24928a761bfe8f19)))
(br 116
(k 7 11 0x10542429e0a6d041c66b220ec39a853c2c53c14da99c7c26a85a2eba9289584831a0f351170b99abc998998c658c83ccd17358585392a52b0e0a51d2314e54857994514a94335849fc1fca9d154e48e4a1528b25c449514a9fd864951d1433599bfc54d0610b41d4d23929238490b3fd2328654a3359476670f)
(br 132
(k 7 10 0x1f63221e9d32a1c48c5bcf45255e4ecd4a23bc5394557cd4ca51cb721e3fc8d3521e5b9de3fd654295077d154912b3528841bbc579df330ee4d5070f1354a9fcca06557c8c2252e48cd632b10579069143e729e88fc650b2de8a30e6b05)
(br 140
(k 6 7 0x89544546a6ff0ae21d3a48c8920d322252eb105398ea64968615e8fd4c539327dcfd060993fc7d8705)
(k 7 11 0x2169906921679a491242d3226461a1d534b1173c90b07920e1eef2dd3221d533d2861ce2e1952a4b9273bd0b4c8ff48d52b10ef1e8779e4da28499d0cefae832c3c36bfea24ce2b59077c2c91c3c48e4a1530f61d2c43ea243e8677d64f221e858a97f9e49aa166543844a9d251ccaea4a8310692d0c3fb0e0b39)))))
(br 97
(br 63
(k 7 11 0x2129526a849213a4957f8ad2960b1f262909fe8486523f059a8529e4ff1d305a8a32a726a196a25a8972a6428c844a6a54c84a8cc5197f8e94660a414a912e54c644ce324cccb3584ac42c495a8a3315)
(k 7 10 0x143151168aaa49c93325c25e3f214145663e99a1e32119419428754a744cd1f399470e3334784cd5b9a98c43d06a94bac44250539884ccd3d4b88fa2a731d23e8409f75931a5e3211243cf48f9fe73075848e90b631c85fe4f47907ab187a5d52a7))
(br 101
(k 7 9 0x153091530f13548e129f15277a5c4cd529c9238484493b598cc544c8319fc735a93320a74c9432c253e26b0f1099aa7c849099ebbd2f0b2661f49922ab53f95920b470fb3542cff39893c9509044aa612eb4fac49aa3243e664d51913f0b27e116e987ccca60b1425527f109ad93545d4cc6212a91f682c6431933416a735119a9a2aff26a7fc2ce6a7)
(br 117
(k 7 9 0x42454a129d2123ec54c8454c2506b127a20d6241672224524e69517d9ea0a8384c2c849520899c9533d106226730585abc0c3094aa0ab710642c47e165be6b093090b11f8589fcf56f09399094144fa1ea9a0b0b9c93108fc2e6284a1c3987384ac47992351c91c3cfb418329430939c8552a7)
(br 121
(k 7 13 0xb11061d33545c2c1424acd616589cc4a84cc151526e22ea9df5594d67b09232fb41a74424fe2544153f0b20b1f45adc449094a88922c2948974a0a83859173ec48865204eb0958abc27937217574f93d7784f47c84bbd2e18cef1213aa255e3a43a4ea50c2447eb284c14fe25c8fa2e7f2ce95a2eaf0becf612ef3d890c7c9ea0a8a9058f9fc4264242dd247e0a9f1524f5059a9158c97f85abd16a7)
(k 5 7 0x27499a422a55eb112121290a0d5245422c731166397cce32a7))))))
(br 119
(br 88
(br 81
(k 7 10 0x49420e7b170771767ab516a8b93290887266321031722f3584a748ba124ce324cc92a134321c9998d1778ab4a4a2a4f4ff908ff4563222a9ed64b7103171492e96f4d267358485366f490f12debaa6c7c5a95e164a94193278cf6227d)
(k 7 10 0xfa4ed644ea9b1915e4c94e3ec442e8fa4ec242762e1f69a111418c67d3f83ac244ce12ad2753ecb0a52642b30932a544c895319f431ab4fe2650915a56456cd4c7334b895294529322652a5d0fe278f14a9227d22e24a90a2b17ac9099aa7506bb))
(br 136
(k 7 11 0xb514d4a85aa7ca59ec544dd2a2547d2d67b0b16a9eb141b6621f6725152a908991325121244932651573d916792d67aa7052a64b58598acb16a4f43d9f5322b43eadc5a95a26f17529fe2a0ea5262a2d67a7d15b0f2f39ea654ea30759092a5183ccf4a327b175287d1466d4842889c9f4953c8a30ba9578cf532bb)
(k 7 10 0x2dd3a4f54f0932c5390946443a2ef14ea8c4f4fe5a98a25a84a549c9e284cf5762628cbfcada9c7faed46990979e8af3d899ad25ad65162668b8c8c52330b65841cf4264f1aca547fc85763c51923315266534997f8328f67f8baed46a5)))
(br 84
(br 88
(br 78
(k 6 10 0x4d4b7212bf2127584f53584bac4de42fb4fa0c14a9196c738b9321328ba0d3ecb095918e610f91c8490c5d3541aec4a884a550e0e7214b891c251910fb2c85172124389ec3e768bcd506c3)
(br 62
(k 7 11 0xb71094469aa72421fc9ec85f62133f29a45e7a91abc9aa7e8ba9dd6830872d90f3fc1e4653c67a16465a6c44fec310618c27a0e1e15d4b49e959fe990e641a54febb21e24288a64fe3ac319fc7353827b0f91c5c3f90f2d98c13e4243e2e831328b9cd1ecb08f1fe22243497f87fc85358fa2a11e87a3f114248bc569a2673545e5a4b4f126b0926b210f1439328bc467aa3)
(k 6 10 0x4ca2f112220c3879d71784d3416d1e5d91148432c5d0616c97618f139a548ba2290a9445d063cd17398af2ec79a2e5b10661c3d0a62841c5d4a43e9a3ec53b2c4392ec32428b90f43aec47a8c7b2d)))
(br 82
(k 7 13 0x12a41bcc466667d825934259f62ea30a33a4fa4452ac31d28b81fd2af3459970b0fb1d6bf418e9659869d1f627cf3459171e596c5061a54fe3a44ab0d1608723438750f119496a6b234a9fc87518a321d3d20ee91114c8439b51d27451c56b24c5119e9d33f2464f61e576227dc842a24f19515ac857195119e85709e9d26a6590c5d06bb)
(br 76
(k 7 10 0xa72ec485763a9f430ccb28d4e1e2951f57662cf420cc312acb039a55973d28d4e2fc96a5420d7e518bf3a9f41f6133d5d82fd7665c8cff4458b4d087b0ca39ea1629c3ca421e4f19e9f4b493d90a5a78a55763c4246fb14ec39e8ff99c853a2ec792fc75996222835dc858b1d)
(k 7 11 0xc52166293d28d4e7d196518a761ab45397e425e66582261278a328761a7490874c2de60838b94f0b758e965875518f3146a7146319e6fb5b9074541e33d539215dc3c7493390bfc2b4fe21c9728d4e4ea05871d11222cf35381d62aa3568872fd8a2ec3aafc5d94ea3116485093ed061f546955b87d2b49511f51a243e95a28d02a70fa56aed8711))))
(br 79
(br 81
(k 6 8 0x204ff2dd114d4223513fc54243338e89bd760a4947fa13339aa747da2e5a882dbc3fa4f1713384cd53a50d2709799cd55ab1)
(br 101
(k 6 8 0x10b22a8598b5941499a162420b32199a2d8aa508b29878cd482ab4c531a9ca6a764d4ea1e25b1e55a20d3a0fe430fe8327a5698dd6b1)
(br 117
(k 7 10 0x8ca1282a7427b35848833cc399e7511e7191e6b7888f382a9c5292a9e9192757e29c89107190e641c260a1a55923a8115d4b6b2994262f0b2922165ad251e2d49d3885b99471134b5538f12172d2d4990a1a929d9ac252a4d4214c6424f13fcf48ba432d1323ee320e3210c33584a7506b1)
(br 121
(k 7 11 0x1170ff352221fe3b1516a4c87f2d49988c7cae957398af1426d2b49d2fe1249e2f0b2224467a5f9112733582b148894e1d4a7848588b1849d30b3144a9622c5d27f8b8a716eb19083fba48cc848ca13354ea0c475118a8a5284891d2ad27a23b3774c5e16217172325bc8484a4247e0a748859ecd54e4748ca13352164d54f054e83290234cd440a931127229d6f45e233d15d9ac158a8b)
(k 5 8 0x4cc4764254e0ac51152c4fe62899a9c4eac44451d4ca0a8bb164283)))))
(br 139
(br 64
(k 6 10 0xa330d4a7f1864cc8a9fd469d1966195e0f199cd49ec9d4613ac315aa33fac4ac8a330cf2448e93c4518c33fcf66aa715e09e57a0c3ca2d4e29d96c521e5f883262f3579970b)
(k 7 12 0x4d42bcbf8598a99149519760f353976790d24f623493a6a229cbb3a66a2eca7177593a616079539975905d419653cccb3cd258aa50bb82a220eaa70eabb9a8e926aa714648cfebb5285d49d3207493d2e9fd5e8326653b2c1ce6a5443a4b641cd4fec310f106af3184264688c9d35544febb5881755e8307347b2c0ff59318e6bb2b220c418e65dd64ba27a5d84a642ece941a961695))
(br 74
(k 7 13 0x3ac53b2cbb17693a6414ecb5883e9f6b112788a65766308fc456ef323aa1a6a16a7f2ed6e0bb2c686294b1146a27f1153f976b788852a0abb1053fac5d2c31fe88a0a52962132a320a9d1d6658829fd86b111d17e2bc453258923528e227a2868e992c4c6bba187faec4e9095387529576c314e29d965d986b19a9092641fd86b10419fc8b619471f0539f661c15122c50584851c7c88a3b3d4caed6f21)
(k 6 10 0xa523abb13a3a5391d2bb52cd415330d769d828f30835198699a741869d82aed4b191054e882a8cf353882a7441506a5106995dadc8284dd1fae9f70527643ccd4a47465a3f0517e8ec4532c5)))))))
(br 120
(br 117
(br 139
(k 7 11 0x88a5454a944aac415aa7256224d60e9790723254a9a4655b1158ccc294a9153358387d0a33ea9c7f0b13eaa48c952ad88c7c294da4e858c24899a882a7ca491d41511ada8e4e14a1f49d40a8c27502b18cb3c5296220c44a4e0ac5)
(k 7 13 0xb19ac1c2ecc649c141cc3c932933f8bb132b131c442c6329391183a0a0b133d4f2347c8fc45050b199c1c162cf91c266a9f026647018c8b18491f41c28d6253c3c5887d4ce47099a8296661a4999fc063a23ebb08729a833eac44663e91a9c29cda0ea319334394eb13ecd42554e08f999f5632b88aa45393a5053249d0f8e88fa9c4caee2221eb749e0a43c2a6228ccac4d5531f0998889982c9d62b3))
(br 101
(br 119
(k 7 12 0x19ea32124061e990a327c873f8ea9598a5d84bad4a367c44938c387c1448d3e48d099984d54d3e9354ea3e1e12b4a9fc4ea0d7609d2661f252232716b8aa5e1f66b332668889d14da49f4a98a81f692549d49987c8d46b1)
(k 7 10 0xc312b1112a9903e9fe4629c9387ac49f9fe2c5498788112a9910f9993f43e46b15489f09d1f61eb193acc28e461630799853a145da5482a7491a4e2547d2761eb15987493e619d48113a48d270c329e7a99c3cfab154cd45d84c9622a49588aedfe22267ccc678a958932bb8382a4cf4ac44498b39ec142a67a990c6498c313a93548770ee378ce9359ac61f2b))
(br 93
(br 149
(k 7 9 0x41c8718b0504eac632b3088cf5322649eb0e0a1129758bbc52a3a8883ea94568fa1f67b11438a574887a227d58aa40b3114d4c64443fc1526115749529352874984749527d5890f23f0544488aa487a0a88bbd3295)
(br 145
(k 7 12 0x294b144535186888c352827506c31f56229c88a869527a834c8a6a944a94711083a6a5ab18b87507d439d24aa944e87f10fa1aae83a1c43a8c87a0cfab19aaa40fa4aaa53221e7d1495693b1906f3fd0f3eaa562b3)
(k 7 14 0x10f3bc2c4415069d9a83fa1eef146a952c5c4651547d4a58a3a18a3e95a9ea1c9ea54bf0ff3eac62230c3e9464a97e74a944a91f4e91f3eac66a2228ca648889d1f55223e879fe7d9aac56621cb12fc43cbf54a8c58865549414ad0c588a89fcc52628aaa54a2a4b19ac1c14e7d256ba22537524a70a52c4fe9556c462e21f413fc4a83f8ee41c5d3551a9428e1e495fe13b351134d8bac5df33)))
(br 97
(br 119
(k 6 8 0x8acac4c94a23d6223c4c94b2f45ccc1026b8a84586b58c5440852d35171799a8ca591195835d2c458fa4ecee022c4994ec23d6253cae7a264a50a69ad4a9aa8c21cce4ac7f4786b51ac6670f)
(k 7 11 0x5694e58c3ca5a66a315a528cf4063213b332023a666a59aa2c18d2e4666612b58c644eade1eb322e27ab14748094f358790745c8089aa753d58c3e7643c222a33f89d979118392f28e1e3a5ff33458b1454445ff330498ff118a89d1f56253c3e56a9))
(k 7 10 0xb72a42dd4e49c4424c9d8b851a7676810a5a8dde2dc80a22ef35a645184c94d2dc3ca3a586b16c26b0f3195243dde970a93ea8e76b10994e91d12b1112a9941526265055383fe66970ad49895274ad4b893254a72dc3d632b)))))
(br 117
(br 78
(br 124
(br 130
(k 6 10 0x424c546453cac90a3a8cbed170b7308b7429435dc3c27c4cade862ec9f41833c9fb0aa7254987d9173d116cf13e27d1620d3301518979014c954458deb759867a2c1674580a65e727)
(br 140
(k 6 9 0xbf14e7da2ebb146589171770f0835197f27b2b3c20ca7b08a39bc7c2ce5e3592f439633325e9187d29ebe48d0e2ecbf28cb124e9f9d93b54d2f292aec8d3248d2f25e5889951c9c4fccde701)
(k 7 12 0xee9f93f2305f96e8b27eae22c9f3d85b93e955ec9c51eba2863a28f27928f39aa5b1f0a979a4a2a4b74ce4613e519fca98fc241672f17667a54b119ea39388ea42f35498b171062dd6649d4631501146cf97841aecb30654ca8e870f)))
(br 132
(k 7 12 0x4650b217170732ee325bc8419f210a74394717a08f342c51b3e33350a189383cd4b745d2a1e6083b7d0687212468bcd53e3cd1726b0b24297add660659190b8cdf455c65918479965f652468bcd552b121e24ab385a2f052864d51f1674fc8c4389f4a95382c961627c87548f310f42d67250bb4a92f35c8d6ebd)
(br 140
(k 7 10 0x4bc59afc2fe1621ca32fe3a8108fa8e2e59a422a459cbc8ba8c9fafe3a9910a204a38b8a32fc80c85274f8bf54a940c28bc2cfb4f91f26b0b4056645c25f337dd948bcd552b11460e649946cf20267c851645c41c2c50d5392a03274f90142d6705)
(br 128
(k 7 9 0x52a0a4ca2c828b74c90a4164e292692266a9f162475324753585834c7505242995bacc32865588a7294692663aa9292918599bc4164e8b29e6a2d4a19e69bcfc2a67f338e87f2664a2cc8b1e6a714e5ba245ba644c94e45aa642bd)
(k 6 11 0xc52a45b98a24ca32cca9a2e4e16eb3429255d9434bd530f0735896e5d87f4d45dadcd2204bd448b7315322645ec5c5ecd47dc755307029de6cf448b7314a187f27d9692c9d3305)))))
(br 71
(br 124
(k 7 11 0x1fc4aaa448d6e205533d1272a49a28b1142488a4693c5cfa2b5090a918cfa56c4493a5a32cfa56c5e66b112629c65a8248d4f3d878b127a93266a709354813e435d4154a58b2e2ec523215b1915a58b162e2c4ad147174464ecf25a28c9f294da28d434ce3a126b728cfa50c53d4e1e29c3e95427e66539326b10e5898a21ca30cab13ed764701)
(br 139
(k 7 10 0x15311081445533d1194091154a5a5692729a4a94a41d090be87c44faa99eac4588a9538b141596c50e64266a2dea31ce32629194464ecf082a7c992c4e62944fc1427e9ab14180e7094a952a727d270b)
(k 7 11 0x92ccc84c8ca791d119829b42dab6ae2b51db7c2c476028581b6a70b82c9c29e3a42cc540901529112470946562a910f9e89392a54c456243d8a4151167cac2a62216e54c3c54c467a1527d12a14f0f41d1154cf56212a26aa93eac435a94294db0528613f2799c76020a53fa32fb10536a3b2767881294990fa528409f66a8eaa58b21)))
(br 64
(br 162
(k 7 12 0x14f052d48c9f2c521227c3ca9c3ca54b52a622254c57c92b2171749e0b3d132588c52c6825a84cafc67a8c49ac63216e54c44f99e9f428c67afe3242c8ca4c28e2ecf88845e2279093ccd3f19588958a38bb3c93a2f0b82ab44c9214252a4d484adc296611ce124153d9cc2c32cf390aa54ebd)
(br 169
(k 7 11 0x29c89828bf8cb3c4497e4660b0b0a52fca78c88ca9e0ac521242e223164233cc542e8214f3317f0b8c9f488a2e8c91958882a4d8a1278cbe451c5d9e27cbf1271709cc152617c6b4face16ad10943d46588a52c4659e6a73f91116b0f4241447587a9d6e2cd178588b24c908938ba9d8a0bf45946651f2889e5533d1660b791c24425531743d4e415096788ba4aa71395395282a2c14f398792557ace16bd)
(k 6 9 0x3164215b51232628a754c85f31716249d2114e49c5d8a1125ec845295b1967c14999234659e3e4bd8f9172dca99ec248488ea4f495e884bce2f0b)))
(br 57
(br 162
(br 94
(k 6 7 0x33c54be458a2f0509f284fe5b858994a154c24509665b891b3d1f538792a482962994e432905419424d5234ac253f0b)
(k 7 10 0x29ca1254368faa91014f4b52553e5d059a9c858a79e90b49e029f42885c252b05142202a11235b8c567a9c4f54e80a7d0a29c80a7c49e228bb3d2af910b4a8ea3e60262850967012d42ed42445019395285a54da2a425f11548b759c04c53ea64484a93e50a29cc54988bc2ca94a8b30b320c5ba9cf942a7c42d324d61245df2952e829e225b9669924c849f25aa54fab1))
(k 7 10 0x90862a16cf82a9c992028589ea1709828a349d0b4c90120b214256295101484ea17e7542d6e404486031d4c9092424d54d8ca127d58aa424d621fc932c445d2acf5191912a7f0a136b143ce42146799f5621b526a9538852c449c90bccfb01132c55bbe420e16405050ff094a8875486f12a7f509050894c9430142d6e1bc44a13350f348e12a910991adc4d5232de129cc2d4ebd))
(k 7 11 0x264aea94539465b9324154b2124222f0542d01ac8b184a544190152890a0c8ca42849f562a90a94191682a1222d6e21c33de67b20c9507f5296e8b106a9538528a92dd33012c447d1749cbacf51be44259e8088ba0e1642d6e42c184f72311f1532145bcc9aa164855283539011f68bc14266629cc2c3f84a9fc8720e1654c2576bd)))))
(br 135
(br 127
(br 133
(k 6 8 0x930c288aec658b116274cad26a90929fc87918539988f65af42f499267114a84b916bd7486f06fa1a5d62b3)
(k 7 10 0xb628e2ab72a52b1523e4b32a4bd80854a2c1fca958cae66c31662867d215f223ca722c5894e7f5e8b324ca312691b0d5246461aa62a29c9362b2c4b5f25e8995985e91d2f64230df3150b126552186a7cb5f22dd355ec064624a61a5a24a930eac34e8c35ed46561497c8524f28754a8e66bb))
(br 78
(br 97
(br 149
(k 6 8 0xa91325ea0b392422a4bb58c645393999a2a14ea92dc9cbbe7a0fe9529d9ef90cf7c8cf26a7ccce7212c255f28b54822cf935add7753)
(br 157
(k 7 11 0xbd16251a0451976459198b845ce44850645aed7a4fd5324282a2c5dc6412a7b20d77437c9c4b0a861964f5e816e864f7ca2e4549ace5167f1125249513301459051ec80a2d66b70a9d5d075d9014f44cd1fb0cfd1723a255f258accb62dccb202871f29545aa49aa5a48d3520b2d808b18c82ee6b6126a7ccf64223f5948480c1672ef)
(k 7 12 0x1fca90ef82a6b0112a5eb3c549195e919286456022ee33598b881254b3232bda0a3a464a91528733c5d8852a597171662a516659075daf66a2cc779ac3bd462a60e8b083a193583946bb7cccc14a4c97a7cbbcb309547d01a18bd5996c2cd6e779ae964045eb3c2f59f3512613cfea911e2f4feef65867a86952f4b710641d4343aa57723)))
(br 101
(br 73
(k 5 9 0x8e8fab35bc9a9d44ab3c4748ec644bc2d6654a644097609533d84a3172422ed0b8ba5705)
(k 7 11 0x22c58bbc74af4589325e854a94992f52e152bd538975dc8c4c877a5c54a668b52917132ef5889aa46bd26a91ac490a46991524cd4377a957683162529321330a1ab77d41b3e4e818b840ccd054d5232928ca949977a8c42c5f41840aa4ee2327526625e168114e56576859ec2e90b4087725dbd7a42c85a04858ee1dc6b4bc8d32b3))
(br 93
(k 7 9 0x2a9526f163351177ca0aa9a4c778bd15299a9882c5cefa19261626f24c7b59c2c58837af5d211785a0e8650462be4439626797b358384393253be4ef51ccc254a9588872c4b718a997c8871ec8325d7a2cc4853224c8358aa4a18779398a106875496ef9b085297a4ca0c1328354a1c93a8c5eadea723)
(k 7 11 0x117099358f6518a32f46b1edde1625b548bd14b4c899519acad8a79d97a5b5b8931ec74962a9a4a53c647c93258aa44a84ac7e824564a53ade562f4b10df4320a749ec7490982840c15320f640c2484a730512e91ba57a10293152835899c5ea0a498953a50545ade16b3))))
(br 71
(br 101
(k 7 10 0x1f2a916a12a3ebe54ec310b3156a254c554a6445d33548f912aef2a67a45cf90c641946a90f2548a9a6bbcfab115249d150c641aa5622664b4f54ebd14e3bca9528e922ea9588a90957ca2f3345454c2c4c88b52b163a22a62854c8d63211323154a0b651aa563170a38089ecd54e13354cf49ea67355889ea2ab162be4fb61)
(k 7 10 0x2c2af0e995a541625b53a2e2c65674aa4778ef9d93925e563bd4b0ef1def9a5cad62254f92f451bbc4a94b4adf252c7d2b5de5eac66622e9ad2c9d86da5be44e6761f4359b696ef16e2dc7f5284b54af999a2cbd8084cd2b7c97b191f2b729695bbe2ac3))
(br 169
(k 6 8 0x11f56c5894e578a745cac258465f2ad1473d358a327ab7146cf45b0c45d055796e2549920c9317aaf13255ce95e9525ba2d670b)
(k 7 10 0x24e8899ead2f456ab62b482cf65616f3d12e45af54e1747d1dead0b6bd12e2dcad622925893982cf482962ad1623094e29d160c3434baf616b313b4449dbe67a44451ac4cf568b10963da9c539194bb3d7ac303c8a38cac428e2ecf4155a24c9c8ef3152e162c554c447787d5498af91665a96253c167a25cb112ecf27a99933458999fca94ba9d7acb)))))
(br 132
(br 78
(br 93
(k 7 13 0x48e3285acc99877c843be2f35598a1a465bc8483cd45068717106ef4a9232476520f3554ac47d8b327254e4a2de86ef85c1428e4e22f4313267c9c4996241d0ea90952c6d62c4c3a1946ef9993f16f1f10e4cafe46f91277d85ba44244ea3dacc9aa0e1626483282ac8a1c85525bcfc3a559a2c7c48506cf9183a63220e4e41e6a5505f3a46f4191643aa420d6251d5924b354abbe66bd)
(br 81
(k 7 11 0x3e51726aef0b34c8b35891516f1f7cc8c9ea0248eb625ef98a88b99891a2e7f33cb72424d62eefa58679ec3f9de4f88367a2e4ef31338c8b324f1722eef588919331964e7526717093a2f4146502cf9aa0acb20a1264153f272ddf2fb)
(br 147
(k 7 11 0x7b22e254bf2649aac43a53ebd24b0559c2c598f622e4f66a9f2ce164f4598b790a649ebe42de9e2de7a505359baf453c27e6b3785c1516f305052f3cd272158a0a2668293d79a7c45addf220a909cc8b2dd7afb0b34c8b31264f9fd622828596681165908ff2312e45cd57a33c2cc9f9ac2e0acb)
(k 7 11 0x1528b92f8abcc2972114b77a428ccbde61532f7d85eb2c7c865af4fe9a8cb54d2e4616ab385a5c9a841af5f64d4f9388b332cfb5489f2cc6796633d3f3585859c2c9ab2dde45c2f61649bcc2a56224df2fb1de35b0ca09235e84f952b1246bd9ab2cfe42c8b91979cd41e6c31e687548f377be41fe1654af51733))))
(br 71
(k 7 11 0x4d4ef45ccc808bd17b1517b019189f3e4a93bc4585b0fa652d5471722e2a47f91af666cb099c467a6784de7ab133d150b154ccc49851d3563277c88aabc9796254ccd275ebec4f82c4814155e938b8b177849517531de3f83fac4e9414b593b2d7b0b)
(br 64
(br 133
(k 7 10 0x10511722f33539662bd274cc93c152a3bd175acf44592e45c779358bcf55e7d09aa7d276592617f35415161197497f351de8bc155ead0fe19ea74588b2cc32ddf334b88b13341d4c8ca2e20a8393bcc4aa0a4cd4574acd5ebd)
(k 7 10 0x2de3e4662a7d15ead2f45697a67877a8c3bd466b0a95e88cc7cef56a2e66c322e678ef8a891a2a4f515a5a8cd633d153d84657b331de8c87d2f64ecf26697c5516f30a38ba4e0ff231471707d2b54623293ab4bd3fac66603ecd5472313e51c9c5a8fa28d5a25d7b3367b2c5f9621522dd27a0cf64214e2dd274acf45899e7d24e8aab5f22c49096e8ca9c4bb3d7afb))
(br 57
(br 155
(br 94
(k 6 10 0x41c9e169f29c2c64e538a957becc332c3d9965b890a668b5492327b4507d19563331f691c85324887f196a72bd2a0bb0b3ec484de3fc8c91add42bb)
(k 7 11 0x29c7da7c589f2a90ef27e0a24c7da7d6214efb32df32d1f2285de3ed3e5d053d2de6659f6416166d0f342ccb77ad485a222ec4fc2c85a0a42e7b113a8931f6a77c91f4050b0ef5d88bc2e7a42e025d4c90b1274f90b4f55efb32c968ce65aed62951de255262a4ea24ccf7c92742cf921665976a91964cd0b5dbbd321f624d965da547d9965d89951aa5627d))
(br 94
(k 6 8 0x266c30a7a58a745bcc99b2c5499efb1de3bd6626492a46955788bbcc67a2c77acccb99c2c0a1a1c5e667d899244a3a6a952861624258a64a126aa1a5646bb)
(k 7 11 0x9527a4abe4428bb42d2ab11213e4a9538f922e8fc14499f258cb52a7516e26b0b3ed3e16ea77c879a16a7285de484ef5a901196b122ebb1628091748d77351965dbbc77896a7a992c62f0b4a974404cf799967d87f2a49914ef999820b174cabe166d1de498b733cea24ccf7c8cf2ed0b16e549f285cf48bc0532266cb117998a925646bb15259c2d627d)))
(k 7 10 0x14e4fbcc4fb2c32d2ac309f7d8a77989911199aa5868b11654abc1f27d9189e9b47c9de549f6220b17991565bbc67962f922a952ea8c4853224251a6465946b177851ac552051bbcba91a6419c77b2d06b14aaec4f98665885bec80a668594ef330d162a55e286515070b3ec28677c5cde45eb2a3ccc5094e20d522649557857a54a13fc8d76bd)))))
(br 127
(br 153
(k 6 11 0xbd45b0c2f5162c4f951bec21d7a588bd7d843926459e4a1888529633f3e546bb176c50b1445670b216458152f9a6a2d862c5761413e4ea3e69ac314d52aed46ef)
(k 7 10 0x7d9662a4464a99fbed86972422a5622a5197c859c6429596a9196f91961d54da5bbe46444464ea9d93a48e3b210ea9f88eaa66e27c92ac676f97da8c2c4f951a1611d90aa458acc5398651be485843d64b18caf64623a1527518d2a45c8431be491af5f6bb))
(br 78
(br 124
(br 121
(k 7 11 0x13ea9314ef2dc549dea5a5c598b33ea2e0fe9f7d8cf2dc748b727e7a7f2448ca822de7a52d47b0c845996f4545c9c0b14f6c2fb4f8c549d19498a93bd8627c4aaa4358a743b144bec2a7c644f8becf54aef45ccc8f8cf27c509067f47e4e49d1f5b8a748c07f32cf6971705bad97d4b67b33778a0c9d2f4eca0967a2cce32a3)
(k 7 12 0x2a4ef4b9193bcb751c8c0df6b28d170b1b5946ef9992117a8fccc74a325498a5b97f451525ba9e46bb0ef99899976ef2ae679fe560bb1feaea92dcef91b0c5d8afa3e664ce4e5b85496e5133e724ccbb19e83176c3ab9270bf27e4e4ecabc8e327514a4fc5d46fb))
(br 94
(k 7 12 0x2dc79aa519232778fb54859bbc61aa69697045a0ca728586658b330ccb77a16162fb8cccc117197984495321504b5465965251959c9c99a462dc41942a990891adcef42e7206f91c842ae8337ac632bb)
(k 7 13 0x5aa42f3123659862a4ef79a5c22e8379835bbca965986126f330cfe1df1730c549def31d30b45ccc7793354aec8b8f31e65977a8c7da1616e6293b33e32fb42d168bd0490901778ef2cc93a1677966921e6fb405524ecf31770b1337994654bee321772b2cc85c5dd2b122e22e99a946954a72256f32cc799fca34cc9994717749334ac54c8c4ad6e54bcc83aae9c8a154bee431d)))
(br 155
(br 125
(k 7 12 0xa514a27b41535629527c4f6828ea04294a3458af4cca34f90b2dd2b111768596ebd14a4764339052903218e89194e5dc857a14a1f6427925447ac4204b13e95a1fc9f3aa2ea388aa429a9312665cccfe27ccf2dc9318b33459332d64791733d028314da5a669357827d4a29a634989f18d63270a524cfe2951e4faa431add46f9)
(k 7 11 0x11708f7ca22ef111958295f2ef99a2c5484ecfe8b48df22a62e48ddea31de2a4ef58a3a3bc8e8faa98888c943235eaec77893c8c8bccd5218a8c92315a52a2ddf3312677899bbe46a37cb2c2f49f998748952a623331d31749874a542c6228baa458bbc4aa9658af5770b))
(br 162
(br 94
(k 6 11 0x9ece5192320bbac9e552fb176658a12cc77b2cc3958a730c4aaee4632ca7255e649c53aa5f6f9052d5eb38585792ecf1192a52e2dd16a77da041f33d485061522c49637ccc4ba4f23658919fd868f)
(br 124
(k 7 13 0x751233ed4227ca12562de7aa7428fb27a95bbd2a16ea7117619e67da54539e6c54097451851bbd9624cb77d8cb4ac61c8c28ca92dc5bbbe9629ca92dd162a5962c4b795bcc61879c652749bece616f23146c315e24d46fb14e22d8a5ba4e4cd278c8c53bcb79ebcd027d)
(k 6 8 0x1de5d0fa56a0442d2377ce41747d0f342d02ad3cd243a87d9334594681568813eaa4909de5992a409111de79167193a449d1e4ec8f51aa4fa11951a055ab1)))
(k 6 9 0x45d230a52f477be62e2a5173bc99a3293af41fcef99946f991b2c8e9967788cccd7b0b1274ce3a52d272a62e24e8bac491c857a1474b48c3f8a524d47270b13e8a7568b15eccdf2fb))))))))))
(br 120
(br 98
(br 93
(br 82
(k 7 11 0x56492a22b910e43d119588324641a1cfa14d87a0f3345aa499bbc2552626aa6cce0214c9513149865465072f87c5c14eaec7c95a3283ccd0e22f2312f43cce2a254bf1d425646255d7172463fd0799a1e4af925a45e6a24a8ba0c92a2e935fc0c20d7b3acb9103398b9de117495272b7c8a745c9cc960705)
(br 70
(k 7 12 0x94a1e88a0aaf10543d1643d0520b43928ff43e66ef26a13a57cd46f9e89c9732582c0c95a0625441c37c4519aca8a5ccf43186377831bbd1715998508874e9a457d14b992be413a830f94d4ba939790e0de9a98d0320c9d131564b9959254c5d693828f92e44d42d8ce9395abd2b17)
(k 7 11 0x7d2a49d10f2fd3b1721e4cd5226675c1d0f8b89aa5499925abafe072912b25e9eccd522b62e2fe071109c97325819592e498c0c20c95ac972eb8bc144e95a15b0f416562a495a329d2b44e95b3d9990f40c17ccb2567b334585fa0a6d10e82a74b6ab64a082cad434d24a1732b8297e9d2b62ef9092c1482bbc41be5424cc53c0cf94a9030d64abe481c153ab7)))
(br 101
(br 124
(k 7 12 0x127332262352e9f11943e9a1264f8932ecce7a21f2f44c5352622244515acccd9f3d458faa908aa34879f4534de1e67f3ea4c9ba9a36a7e66b12b244d0f3ad261270f2b23eccd2e0878accc4ce2a4110f21f15499f516ad24608722cdb3d13e438d258c544fc4e6644dd60fab10fa5687d9ea4e1ea7)
(k 7 12 0x41420a7346ad4166221e60aa712653ac43fe524ccff588939fc22a96d64fe45cce2214c6349c971598da4e8b8292529c83ccc82a5c82a2e6a9f10744e5a43e7a4f89fa2d0f4d50219e8b44c49a562243c43e567d236758319273d87a9d62a90b180a2214d3eac61e16b2743e0aef))
(br 117
(br 124
(k 7 11 0x14f0f0b74593953c4c24cfa1e697abcb7458b70f3534da930f3ac8fa8148d4f190cf2954e29d625f89ea9e1f350a7358a55f89529c4a95a938b89ca3d1f232b711a8c94d2367a24ca556abc52afe272514e8b85b94a8b272a789829caf9e95a5fc4e4b05)
(br 129
(k 7 12 0x29c952fc8c90f2067a2a48125492cf55e14f3d6789ea84a727a9527a2fd3a815b8b715d45d254aabd1b292265f9074a9132fe4a2fe6aa5093538a78c84192653c666a24c4aa9e5ab125616eb50815792987a9e264c62e0d20f2ad9b54b3913a2bcb746ae43691a4eca64b05)
(k 6 9 0x12909394c3c33d133cd5e495260739e9e54f050a749a0e588a741c29d63019aaa429d0610256c95262949aa5a938388b19e8308141a9c9c9122e54e14f311732b67a4e0b17)))
(br 121
(br 69
(br 130
(k 6 8 0x15a89be50313e2555f2b12b2034f4f94e6d23ea08aea7c4aabca795893c7d137c9fc40c4fcaeb21134ad3daca7cd2b5)
(k 7 10 0x2dc9ea7c40e7a40e6a810a2abe2e16b3d8186b404b712aaf9aa344ad03ac9175362a13354a33019aa942b53e4ad4e41d2b4a93312a53cac5396b039e91789c442560e8c84beba56ccc97c64296ada492a53cac4ae8a93c4e2a13799d644eadc2f9064aa26af111103152d71999a9e7af9))
(k 7 10 0xa922a94a55010bf2b29595c44a592b8a89f2dca79ebe45b86b16a7b266257055a9cd3f270a94196e1fd4e4b53d44c5a9cc3f8349735913d34973355ac153f1b1178d9170faa294e49c7ca4f458b9134151145cb72b49882a7c82a2e8c89f89be4f6af09ea7c8cafe6613f1b5384f4acc156a9f20aa73d85f9ac0e7115fcac8ca9c3dc5d2703))
(br 69
(k 7 12 0x49453cf492a6a7cafc898f9056c6ebb299e8a70f95fab4a59296c928cf102bf838bf9a8aca269f33df233c56afe2212d4fc4d4a11e77c4c88afd6f3309544e4a0af83b3c53ade7b0f0bf09f2de262044f96e695fc944685fc6d023e84f9acbf34cf6520fa27cd33d88ad4538a72b45e65698a4aa52d898a4c4955b9ca9492ade1e4c429d9e17f1b4f9a56b05)
(br 149
(k 7 11 0x12e254df1109588cb45fcd41d45f8b14fd7c4a97ecf888952c45b4b6bf17ecf9a83ca94b115e5b53ef9a68b11a47d0af5f9636d948532e55b157b6ca60b2529a5c9351634d4b6224a51126a9486da6c3e7a1e4956790f222879b60aa7)
(k 7 11 0x12d4a44f6520799ec4e0aa714f17105b689f33c94afeae25282cf494ab54f2517e17e2fccf1cc67a5d5cff9283686d29cf5190f94a511898f9297299ea0aad539ac9e93d92892c4c810a79ea54b620aad45c4140b7474dd3f139ea9cda7b)))))))
(br 130
(br 119
(br 129
(k 7 12 0x16d0f0d256e12a312a9682053a4252a56d2e4a0dac39592d07b16e973d4ac225465661e9d2b652a712a5686b187294add213b3d27a9514ead92ac45192b2e53d8894b4ae4acf0b9254ad9e8b91729ea54ad95884a54ad9282549d9ecac95931a1c961ebb)
(br 101
(k 7 11 0x21e3ea304ccb44ccf44b53292a349d2b63e22c4ea6656bb16212eb34687f4e8b330d5a0e69713a3990133d16c32cd6a47c4693a4255ab133d47271768093a13a832cca35893b2d65aa4b4346828d133d234ad13d404b99aa75870f)
(br 97
(k 7 10 0x13a5295abb01726549d3b358089ea74ad94c3c27512274ad224f6263150ff44ca6962945893aa314a4ea2e4e2631513a56ca61f1319e1d2b58a894a2a7f15aa787856c541a54252b3d162848aa9445ab445a75772b)
(br 93
(k 5 7 0x29ca514aad13258892a84b94695a6325a4e892a548bae492a851a73)
(k 7 11 0x2e4774f48493d5aa2426456e128d040a3612ad4485ca64adc253a539ec22463ad82964f152829ec7ed68b23e4c62a2b4892e67a2c49d4f489a993d16e5a92d4f53146a245390958ab496254ad15a1030946a24426522b64a224b99ea744e95aa73dd2c4952743d3a2c4212a1a5696a79e884ac55a12911b3151d2c5196a4588d274f72713d9ca865bc3d12b3)))))
(br 124
(br 86
(k 7 12 0x4b94628e3e930a745c65b0e2622e7b3cceb08fc2526cb14a45d0949aec87b0e867f1158b89ec4e12146b120647e86bb92a3422e2344ea2a7b84a8c4e852a8d268b89859946b1819091461265053f133fa2de67580f3138a9fd8727)
(br 92
(k 6 10 0xfe22f2b4951abb24a3ae2e3ccc32ec92bad3a20675c951acf0a5add274e88d05bcf53587a75667988d658a510f59a35771f)
(br 146
(k 7 10 0x12724eeb3f96e9d2064ad035d85d996532126541d4633dd68d11f1d6cf46852d2751c4cc319f0312767bad3a71157126599474b658cb06d2349d51d2c4ec9e2618c8d176b726a24d1a1274b5bca436946cf81844d6e9d26a44d6ea71352de7e8baec93b3dd695)
(k 7 8 0x1fc3f91a5ba2c2aa3a2cccb58976990f3287133f88189f75c4d6ea7146598a347c8d1663d917270a73d97b459d6b789c24679269a96e4554a1272721224d327f176b708b29cfe5ba748f8cf2ec934591384a367aa1))))
(br 129
(br 103
(k 6 9 0x5adb4a70da30cadad4a79ea8429c45ad67a9508d24e46cf56a61ae4173355a91d4a887a2e892e48ba045aa551b31075ae53a2e495318951b4a19099aa74e20ef29424255262741c9273d9aae51b25)
(br 93
(k 6 9 0x27a5d224b11d24e843cee2649fabf099ec952ab70a12267a4a9721124ac5d099889f947091663b8db3913d84a5494a12ad2229aae64a8d)
(br 148
(k 7 12 0x50a9c8e9272de7a890555892b1c475c9d2607b22e7aa702dcf6964f52575a4d6e9510944a4a30dd216684a24a10abcf613313a474942958759c4ef2549a346196e15775adc424b530d1a5ba244696ea19e89308d5ba842dc51a4cee2dc935f9c64a24a5aa34b774a7453a4a84828d5784a4e4e0a384a4d1aad)
(k 6 9 0x449134fd0f4e849bac7b16c8b4aadc0b789a242564e2556e11aad92c267a1471b0815b91a2064e4ad27878631868d8dcf5d2b1))))
(br 139
(k 7 11 0x12a4e95a7f0ad225d28d2862551a93c040b0a366b377484d66e23a95a1ba52567c6c57a4e09393c5656b321e2b4234ad294fee910f1fe6b0116a0194728d9aba54acf45b0c24a9591da1a548da86ad3f91b24a224994a859c7d732b46aec2b4408994aa36621fc5692a8d9289312b311355cc959eeb)
(br 89
(br 154
(k 7 11 0x448b745974425626d12a4494eb5061b2e1e758b9187011d661c94e23cc92bad6e9d0458a32ee77154960e12549abc92bac92aee561d315404eb939314952b4044ae4a9314392aee1e4052509d5c90f44ad63e8d)
(k 7 10 0xb70c31b480a2cb593824d1a5ba2e3ef324aa184ec956e16f258390193bac8f89d16a972bcbb15eeb0d68f9764989392c3c4990f8f8398f69549577434688796a891865ac545a89ead63e9d0da12a6732e1e75ac64f2b))
(br 149
(k 7 12 0x8b2962b2a13a4b98dcd44593d2b467ae56b271250cf929fc8b93b2c24a930b59ebcd9e94bac10f3fac4cf14387a9cc60feb129ce624a264fe45c3d264f449b3c2c4c613eb129ce649ca5d611f50d3292a34928176da8ec7d324951a9324a264a7a192529e6a635d89911233d72b51d743296758274cfacad4a714a8b8dcd433d1624cb14c85893f1f1d3151733d5ac9de695)
(k 6 11 0x5a90946ba4b913b2511f4954610717284cf484973253fd4c92a8e36cb0cf8d8808b94ec960eeb13b8a852ccb84cf5019393d8d844a2c284894596b27142a094e3a4b95ac6e3ef3)))))))
(br 90
(br 142
(br 129
(k 7 11 0x2e52925313051916bf9c85bafe122de5325061ae51a2556f3d1254f66a2244acf56ea70a79e92a30d72146954d6621f4a193d9aa1c9aa8c9aafc9592b3c147092966a30c9928c952fe4e0e5092645989d33cf610ec30f34faccd6b910e8992a51a251a13ea3116bf2556f01)
(k 6 8 0xeb202f327a30dff2b022517017990f44c4d52779c05464951526292b3c3b9130161c5c2750130e6a24a87a75019389da1f1f1729d04b9ad724fd3544c051ab3))
(br 138
(br 89
(k 5 8 0x77a041c5d24e8af0b641cf335874cd5969721e8ba22404f310ecb9aa8d128d)
(k 7 10 0x13a9527a8088d74bcc445161128d2c59661cac12b35838953a501046cd602a314a40456ba51a8b7981fd46ad080a8cfe404ad4687f74a2d871705290e7d2b682a6898a249e84acf6220959ecd51a1f49ea928958c263628c4e8b615a8151d2c3fcac4065e749119594189a2d860a4c451274a342751e3a42c9f4524fa8951ac596ef))
(br 89
(k 5 8 0xe99aa3441e9284a524c8712e4e946a743ad02a7)
(br 129
(k 7 11 0x458876188b5f8bf524b9425473518646895116bf5bca4888b79e822cd2b794a9c748b917135ba51a4d4b726474a36530111a235d25388d8d7352349ea66ef3e874a349d0ef519f586b102fd3a811025898e6a14645afd3d93935444c32c2a3779350b1619dd1acf)
(k 7 11 0x4d5621cccf46b2c4e95a7f899a525fa74cf84a26099a469d33e122945ca36033575a7c19f078d8a733dd62c501146cf61c5c888a72c69a274b115aff13d9ac26360a39ac3d0911a28cfab133c4266b016189aa22cf099c251e43d0914d87899cd6127d51ac4146b19ac0596ef)))))
(br 86
(br 138
(br 124
(br 81
(k 7 13 0x12530c13a8b77854c7d1903f8cf094698652bbd7647cacbbd97330cb77a323be4b2311648cfa5388b29e3ef314b998234f7270f6ef84879a4d161fc53666ef618619ec2a4ef3e9874b24a61cee4611a1946f090468ca7fa5846c24a593852c96668b4f84f87549aa424d163ea359713)
(br 135
(k 6 7 0x22e930fab122e498a791a66bb07d26689a2d1a5451949b2c4cdde2b3119586594db6cacaca6691bbe7a5044092691cf43f89345c9e26c3)
(k 7 10 0xcb11979abc46646bb0ab94ebb91a261df232963be4f2b1163cc4d862574b08b8fcfc45d094f92644d1661c9de67f08ca9d162c48b599132bf2b3bc8989d7791e79a2d8623e8b0938f94d899fcacc6421eb258bbd9647c8faa452c6425d62212ac98d1a52bbd7733)))
(br 119
(k 7 11 0x109125a5a128d246b1294469490fb415894a09bd26228d0c622e5b40ac6131b10221e7b46962b303aa8e22222a3468b30593ea12a358b2c0c6b1295464243fd2e103090fe3b9f546b1146a599aec205620ba40a8c8b8984be668b2eca5a4622e66a37f8a6c8c23e9252d0440ca42c48795c461ec3)
(br 139
(k 6 11 0x9599aec45902c3212255d22967f28e92f30f33f88dc1d46102c387d4425e83aecf323aa34985dc1d1d4083fb0c4dc953fa8c9312abb4692b52622a907f256929d28b618499630f5991b4954727)
(br 149
(k 6 10 0x1331276594e4a85d2fd527f0bb30d4a2a40fe8b30eda30ebe8d94899aa44999622de67f88c1c4ec8d5994a2a69a2a4658bb2c492a4d6661a365232c5651ab31765992661aa6230f)
(k 7 10 0x1264fa2c29845ccd26bb095498971e68b46b2c1fca73c90f41d11439d2c305dccc5dc8cf34093343c4a9e69311652cfa84aed1a25d274656209549aa487a0e79a22810c387a664997628d0f177333ce228d1764ee1e5193b32e4e25ca346ac692b3)))))
(br 146
(br 88
(br 93
(k 6 9 0x1294ac5c84be48b9494a5098192952509599090fe5322e84d0df28d07d424408daa58183e8da930f2971028d5993b4fc99a95f3190953f840cf933a35462127518c6f2952eef)
(k 7 10 0x4696c11b4b7c94148c4a5fe84c6dde08f3e98c23d028d236ef81a8c0c68f12640c648d8192728c99a4e7f7c83f92c5396c43a8ddec30b624e5646443bbc8d8182d9073fe663fe8b3b1fe878ab2b4b8812348711a7d51acc12995a4e1e27c4fbbc89a12f93f88c91af91024693343bbd46cb))
(br 93
(k 7 10 0x12394a2317091ca633033bc43884a2e711fe1c50e5fc648fa123fca32fe327549be4949097c888a3b1712384be4fe1f2a317e938c9de810254ff514662e4660645c99c65f229a889e4f977a944252b45c4aa7b038e8b922e77cbe22204a31470329611546b314751bbc2ce3e3be12959484cc9397a96425467529614c91c2547291033790384cf5f28d)
(br 83
(k 6 10 0x45c9489f28c43c441d687408eb88cf428d03298cc0c519967593f08b9ec0c10f3f91bac8999621dd7338cbe451852c3d0328d86ef)
(k 7 11 0x45c5199693be4919173e626226425468d8190f22f1303891b1351be42067227caf9ac9528d1b03a582fe322551ab323a2048db6c0e56254b31468cbe5972911981903186ef949090bf28e07191093f90f40e32146c377ca50220699acceb116a320651a3209f899d51793a4c49c8c9de879987f266ef51b0df29d))))
(br 124
(br 93
(k 6 9 0x30c538a1a4e2e950b0c5ea2a50cb498b3094d0e128ba4d2a0a743ccca1c5d4b1f1964ceca1d51714e99a1d4b19)
(k 7 10 0x1971346437a2e84a5432cea798eb32c659d4f3999291d61228ca8bae2f1f2324290945d2a11981933799bc8b4f84ad0e8561a745192b4f452c4cfe1d68726713075a1d2661cf4518cb89933b0865d867a750da389613aa555222cf330ca326651b2c99a7aeb1166593d758f313d75a1d2661a140f33375a9632a7))
(k 7 11 0x3cccb212bb0eb32e1e7f8872561293126539095db0c21e84c7d0a22c46c252ab313d8f84668abb16628aa95dccdff2b05dd0e6614eeb2ee323ae3e14ec33ac5292a8caee1f172b69595750d391534b8992b3cc51d0d2a4a45f92aa90c354c4c4ce2617e8540c653a28c4c44fc4c61946459d73d3aaa41d73d3a94b1953829d533d1465f94f19232a52557703))))
(br 82
(br 138
(br 121
(k 7 11 0x1471914ee99aa7c1167f808a30fa4a9fe92262a891d12a8d1167d9aa4e7f24e1fe6aa374c5c46d064048dc5d464fd2b28c405133a4fe83618a31d27f2741fdd233ca39867f809f44999e4ccfe9545aa424c8b958459fd4222c45c9c3ea8c29d2f45cce32f9)
(br 97
(k 7 11 0x4044d4fa50d244594626b333fba44cc4cca38bcd602226a10a33b88b959f69248d2b44e3213545ccdd2ef09d9d89dc64fa50be458877a2eb144e0274841aec3e6268b1f24ee6aa31467788b28e2f011de22e2e1473583ba4faa9)
(k 7 11 0x1f4a0a9a8b0919f64af920e98a324cdd25241f69b197789daa5358bc6c45d463e4a90f943e2e959589ac5cac8f28c93574bbc4d48bc044eba50611a8b4a88b22e43a228322e77a8cfaa91423be4a4bca38cbe66622e74a5492a32f91d24a8e9405193eaa646bb)))
(br 128
(k 7 11 0x3ac45bcc7488c9733379845bcc0fa875d89328c8b79ccc3eb0d533526624e4a9ec3fa628b7983ea4e99a2d8652d335dc5c4587928cda2e52a2545da8d5216e79a86792647996eb929aa19868ba9ea93b93513b4cd3f1326aa38c8499465dc5c1b633250bb54a657f03)
(br 93
(k 6 8 0x11f1195ccd4ff12612661ae5532b0b93ba4a4ce33171338f83bccc8bcad72266ff45e4a0ea439338b9c491836a1e66b98cbe44d5722e495152bf9887c8f99aafe4a59438a8c99afc545335f9be3303)
(k 7 11 0x53c508e24a9732b206758f345c6428df2187132fca30a37ca067d8c844d52c3125464da7c88c9853ea35c9d29d0bf4ea2e4fc4acac116a799899ae546f97985397ef91f2a11465f94f1975c7c5c92b8c8c31d661c5e1e0b699986b90e24a845a5553312722fd73251163ad7e1d67151c6606cf))))
(br 81
(k 7 12 0x2c494a348ca024051648c29f2780a32f30389d6331b8492948c4051999cec46bcd673509f8d90220f1b3f91b20c8da7cb32051b172928091b8c8c327a1d6331b8491b2934b09ad36670f11b92c265226b0940491ba489a366582cd24e9466467d58bbc5f8f32dcef11a5b986a19e893834aeddf330ef3e89f3fcb7328691f4ee5fc4c77c8e4a0f7133cd234ee32f9)
(br 135
(k 7 10 0x45d1a5b88329d5323080aa51997a0e5bccc2c450a267492a935481f646b177b2c9290732e668b87496d135b8a6a0e475d3334951746874d646f45c77837a0d527d58acc20444a34a4c4c3eac56621d29080d64b2564fab17792b2322673583a5687202176833eac477a57135491309eab33b2af133ec65f2c3)
(br 63
(k 6 8 0x4048ca03354ac80c5c45a662fd424ce32f913e425264694e13599bbc77a54779f562cb1191168bc05522c5de0b13ec65f2c3)
(br 153
(br 45
(k 6 10 0x838ca02a92dc234b1549decb09fc6501549dec3152779864696e12af91d2811d28d2c52eb308d5991947d1711a58a2f013fc94c1d52255197c96b30ddebb)
(k 7 11 0x16630e36659cc6195741d6611ab32267492aa93bd96972327491320f3d2fce9408619963a5e6a917eb78e861a84b31ad1319659ba51a2dcc33cdf28b07758a324696e41c7712a5fa2c58ace6a9590716246c062e0b74acf525465f223441ac458b0ddebb))
(k 5 8 0xcb30cf3067c24a7548a9799871b25611a59c048cbe646bb))))))))))
(br 116
(br 138
(br 78
(br 124
(br 93
(k 5 9 0x12340c2cd4233d275496e5adde4a633331262de063bc6794b192de668b10348d6ea7)
(br 121
(k 6 9 0x818fe20277d2d4717206a71194991f1df3d4654733166519335b89f077cf506a512b47e9e99adcca5693d10695d153b28b4f29ea2cce328b)
(k 7 10 0x13307b77a327d29c4996e294b73295a4ee328b1178784996e8b29e2628ca721e51c5e4646493a329312b4b91651a3452d2b22e52b799acc267571ed6618546459331333794eb313b3e94ea30472352252a2e322349311a4996c52a2d524cc415272b14e7b09182a2d6f03)))
(br 130
(k 7 12 0xb516e8b1965985ba55e617665a4d133cc2de8ab3ae84abcc9391ab35acac20e4e49d661665a9472765819e1eb385c5c2ce160f72727229d093da8e2625e8fa56b52562de7e8b0a54588b5ac9c8fa4ea379bbc23420d033d4585296e8b2d8b71175990245a352229e1e17e8b212b725aef14a5393784c6546045cde7b0b3bc4ad3d45add6b03)
(br 142
(k 6 8 0x48d52cb44c48c3accd6e4cd1ab345c22f2b5988b45e170716e424236028b5488b4ce561174b49d339091b42c4f9472708151a362ef3)
(br 148
(k 7 11 0x184cf13359a344ce32f31e65d8bb2670b9084cd1b2b0bf99c2d663cd1b42e2f071462a89dc94a74cd0224c8c96ab120616116a315999ac5de1df250bb3b8a34a917332d417677256665aac4564de5f828eba7d8ca056e13e22d462b34b2c4f31122a9bd664524a2fe668ba051b03)
(br 88
(k 7 12 0x32cf31e72b20e48d0b849e6b3099a0d764cd669193320c46506bb266b385827e12832cc1ae668da8de6ef08caec96a8c51a1cf391837aec464faa39d85daa4ef42c5d87d51cec17f3346e121dea33ebceb21947721e4b48d999bc5d8ef519f69a5ac0c42d264cc2dc3d6646d4624d1b1270f12377a8d9717)
(k 7 12 0x2a5170bb85bbc45c858349ad6f214587b20c9090199a2ca3778830fa41a2d52f31165a91a165460a377d3c4cdde22d533d216bf466df03065bce560a33296af38b828e2ecb48c95a670b0a2a7a652d45aa33334594641bcdde4ec4987d2d5461e6ef45ccc459225a8ef51c6e0759))))))
(br 86
(br 141
(k 7 12 0x9aa7c3fc5c3fa9cb523a40a6a5294e474474ea46cd445cfe53a9442e3a814f90514f35296068b067c2dde81aec8486790f0716a1527584a7e6a26b0713741e6b058b9192a4589373597653cd6060b126645cfe67a349f84cd5dea320a22c7f8b91d08b28e6b075484d4a943aeca723246a3e06c3)
(br 148
(br 64
(k 7 11 0xa749c22e45a4e061464596de62bca31e68b5981468fafc0d868d1667c8a781848c0c99c4e5629d77190b61171f4b74b5196640d863cd1640d76ef15e27c57a1f170af46c0d262bd663bca75d9052ae49e8a9f10740ca793ef349a35170b)
(k 7 11 0x24d1b033bc29de64f85ac1507599131165dc2dde1168f81cd430e561668d08b61977358390549de624449a36062ccc311a8b186bb778bb08b4696ab320a9385a549998629c5d96645ccc23cd21763f9a522c39a89cc4c0fe7727e262da4fa36068f4983f947171467d1465da9c778953fb0e46f9))
(br 155
(k 7 10 0x33d770b26a1165db0e561473589895a2e93176b385c1428ca55d89f28d6228c51a4c468a39aa9461946b112a22c91116b5116a39ac151e46422eae11b3b1268b51cd48491628d5f0540c0c4588b5982351e9313549a2c3e926464a953a8e0619c8f22c9984148e8b939fc5291e3bd034e5021fcef91a8d86f9)
(k 7 10 0x61a271d464619138ccd45997645c2c0b645aa50b8e88b11329d5f199abcc79a5622d67050a32ed621165dc2e6a2ecaf82bbc21f17828ef116f9518b10a79a9ac9aa2c28e6a235197c90f28e0a9381882bbc48d463fbe435a56458f922e32204954690577c0d868f))))
(br 90
(k 7 11 0x27c6193e22e06b70a32cc6f2687f11eef618ef40d6e116b730cbb050a38190b40cef2060fec332dde7d478f342c9f40c1f5e665946ef8da94047cd636ef3e84b8fe5ba5447bbd8611e51bbd96b11355993e2bd2b4a842d670712af32162544aa8caf039481adde4a8754ee6b031de1fd2b0d7074ab0c77b2d1e22c48c9e9173551bbc9f1059589728caf448c383a56368d)
(br 82
(br 141
(k 6 10 0x2328b08b9ec5c33e3226af34683e9fd331e7599ebbc2a66619e99cd41628da88678fe8d9ac5d4645c22d9ea961c1c1fd2bac94e6188e89546a8e2f052923bca99e91a1f477aed4703)
(k 7 13 0xf318679be5050a779a0b1d1867ca161527799445c65e67d20a146c37c93d236062ec5d845c5c99bbd87010a34588ba2c1fd1a9561c140998fa7f9ea2d8623546f9054aecb74591a2345d9f5470332cdc4f87c9de7d22d461f277ccc679f4a707cccdde8b08d7c8a6ccddf0f0a93e491bbcfaa3658133328a28b3fc5c8bc150726682bbc518653fbe5861527c8a3828ef2a4fb3d06716d2624c6b51a36068f))
(k 7 12 0x47d274ac424c393cdc95a067796e30d0794913147034ae6e22e61a46372d1f28b8c32ce5645e163e52b5bc748199640d461fc81a8d8616e42d5f57226a30a325693798953bcb385d3c77a0659b0e5230c59a2c8b966af0c322d262c42fd029348c0c22c8c8caf98988b98645cd4b70f68b9168121245a4e06a39b89f45c1fd5e8b30c20f35276818ba8e368d)))))
(br 130
(br 129
(br 133
(br 90
(k 6 11 0x23694a7caf17a5288916e4f4895e94a8f9b85fcdc5797f3d8d8ad224bf948bf28294cac9597f250bfaf91713f592fcdb3d4ea2c4497227b274953a4d446d6652b3)
(br 135
(k 5 8 0x2e413a812e67b2713a5ccac4996e53ca4172b32525ca4d1a4a57a49d2b53d3b25)
(br 54
(k 7 12 0x494499162049d538938b844a3e4e29c9d11914d3e5797e9314e5f93abb92d4ca8a725356d4682751709939271269589d5fc9519ae884a4c849765389f2bd267b0bf92adef606930a7c459265bc2414d4e5b93d14f4f4997725126185165d88f1854f19abcdc2329ea2d3e4949bc6451ed33d57846a2d7f1b08d4889f13a2fd1a91928ad2b249d5d4f29)
(k 7 11 0x92a7cbb14a2b49ea4a9d20a2c4592a46845a7d3a83176458214714ec94bb13a8b2089ea129f4a5191de4fa332541814a834f97f1b12546ae6d25b05fa4c949635d0b94f929599173517e2fc835796281468a7127174255a13745c9c5fa5729464958818c8815fc953a91))))
(br 93
(k 6 9 0x27451c9c4e97a15ead2f4c71b2525c9de5b85bca54e16f2b17a5296f3d92c3c29cda2133729c6194a40bbd5a1fe5294e5b0813fd4e6d5e88b06fac94a48c941bc810de6daca9c40881a3c253b19)
(br 148
(k 7 11 0x16e878d2234b74885193e57c4d0f49a2c0d6a34697a204ff2b6b7232778915ba2c599bd3a12b22d6e9d10fa5889d5d0f95a35272511e2b5222b5461374adfe8d232ad49b0c1471343e5a0f645add3a16e8b43d7a12319116ef56a9c51851a36861be4e22d6e2249a9fe5bb0d6227a4495b352dd4eb5)
(k 7 10 0x10f5b820a769d77c942d96b172d6546771906d16d7a1b55a20ca32b215e8b5e94a6d8cc6c13b92a7424e2e8ccdcb61273713b272d3191de93c3cd6958c30ad3191aa38d8424b598a571325719044ad4a751c6e8eb1))))
(br 141
(br 94
(br 93
(k 6 9 0xa11639aa0c20c92887539b63215e87a0e16254a129cc7530fe274a12964a1fd0f84857a1f530c73f53d0c2550e28431a54a720e8a20ca529cda29c9ba94fec3)
(k 7 9 0x19e3790b33e6a2d54a9f19eaf11685844a7a7321638a2e6aa719e529622c50b5a841a74cf1067f4f8a9a74cf2125ac2d2e33c42d17398c743085cf4508df1939d4d4ecb12e23c41a5d6227a38cd5190ff9fa2e7f538ad05b1b66aa71274d4da56535a292ea11513fa959ec3))
(k 7 11 0x2bccb13550cc6bb23e2948b1fd9e49c36cd576c32326584593d8496b0b0a545b3c9e95aa707f418dacb0ad5886d2128d2b59ea39aa7c2b4a7519860951dc7f45b0c22c7f52881a19254f64e1b48d0c6ad9aa8d9e1ce1717))
(br 135
(k 7 11 0x96a729d4a429e72f91f27794e5aa0216f2995acc50dde24cb392aec80893234b9a184e86d4aa4c5dace5650c8d7c89d13b2cd3abd146b114341946a577b2c274568db454982b4b92752a2349d2b49e95a8540a4e2e06327a92a0d03535e82b52b49686bb094af492a75768377925282a789ea049d92bbc24d721539ca4c8b4ec5c458bb22d025a4234b7acce5454e8932349d5ccad670b)
(k 7 11 0x49d170bb5e841cf45d9468977c7c17a13a51cf5decf93bcca5851ab5172f46192715a4ed1d46ef679170b72044e9032751bbe3f1324a8fa3a1669285ec66af3523292bbc49c5d5e1b444a7a2253d49a3449916ad16a568810ea7336acc598894588b0e6275166d112b5a9af498a7b17938a291fa9af42f49d9287313a838fbbd770b))))
(br 94
(br 129
(br 146
(br 93
(k 7 10 0xff2328107910b194f54e4f506a524250e16166651f6528d9191deb31f5fe9708719dfe1f4a595a540df0f94a3626a8b7fa84859de4b4a1208ef2de7a1bc2dc7b87d64a5958538df590ef20d4353a9499c26329d)
(k 7 11 0x7fa9498a12528a541a7c4b8a535c04858815ba7499a1608131cd4b79e91b4a452a6a54ed65bccc8490b3d8ca9c27d624654e1b4b548cb720616464539b5330975894f0f2d6522c44ad4f50ce64592f0b7f9190d699cac2d4459967a4cd0b959a446617094eacc16aa5478d62669758850cf4ef4654ec3))
(br 154
(br 93
(k 6 9 0x1290a72d88b27aa7368ef1de5f4a667191193fe67090a725c9ea36a52544b898a54a526e8daa51665578509314aa2c9706d8ca9dff21)
(br 128
(k 6 8 0x5395e8916a8b16b0b06b4f90b1ad166199453a6620e95195166188d224c30fa8b5aca43296a3a94f2428bcf54e41c4f94b0b12a1056a63358a50ea22d12a112e45ad5868f)
(k 7 12 0x45c7d2624c47d8ca2cb512712b1b3fd3745c24458419944250673109109abc653741a2d3e16a9f3bc849165abfd667512e216ff8485aa3d86b1236999171171b8588b0b53a9421b45788f2bd3f31ad5171b9e885a14751314594385a2485d3c284e62dc630c73745cc3478512d55ea7cf64222c618754a447ccd17530b385847c86764cd3f4a53745890a6e8330c9b88716e7e8b8dcf632a7)))
(k 7 12 0x2245651699a745493abb0b322cc380897275761a4f94a54e0bb5483ea9d6f21077a5d7610677c253a23cb73bcff53ccc5988b5384bbfc9d5dc3eca752b28487faccc3588f9808117539991b9ec643fd16a91feef5391b1195392eff2323fe422a66f25cef87a75768525216661a34ef116b79987d4260249cef14e3ea12b75da54599624a6023bc2253d45add4eb5)))
(br 132
(br 93
(br 154
(k 6 10 0x10b24745246286919fd4585cdc0ca50c0646285492dc459430749666ff162266ef568891dd072bc4cccaad4a88c9de75538466668b5493741c7f217334f48910b99a423f9d5431b)
(k 7 9 0x99bfc7f93a85085232754b9194e83f9d5434524e85850c8d6e950731de5ba745b8752dddeff998ff276472d085a04ff4b8859de654a8652dc3b8834cccaef10b5990b2b33377c653a3bc610c64cc7f779947fa3699a423f9a54325))
(br 101
(k 6 11 0x504fe54dac8ca4e275df5907523d5293c8cff10a4a8cf4cd0ba290b7fc7493a168c8ff77c942c6660a12a51e4fc6d2704489ead4eb1b77a5e16116a912ea727c47a36a1679134cc5096b273fe0335)
(br 97
(k 6 9 0x11e539fc19e5b202ffa5a5c24e9aad4a126aa9808a967a2c25d25588a16781e942569338c8a19ecd54f1b)
(k 7 12 0x2bcb79993593c2c0ea9f1de4f8fe4b84b9d53d50a9e6b1b13d1fd4e1030b2029ea169d19e29cb59ec6d2e14f1b579ec0c63fcd63626aa79989d8082849b9942867a569131b4f82335744c6d5f358588dd95450a7a2893994a79b89ea6ea78dcd59e8b14b58892a74ff80877d2c8b998578a5a6735779cc8795e14592bbd2e812748ea4a4dd164748b87bfe16b3))))
(br 135
(k 7 12 0x4952eb10f924b01ad8838ce4b0c23796c8b116b799a74779027fa9c25d024e8328a72522dff0b11e2d45a9d49d204a54b87784ebbe4b29808b11424b94f297c90124b0b2cc478fe45a9dfecb26691a3612ef93bd3a54d2329e95ccdfe48c27aa196e8cccd3af9266ff8e8a72dc4f506a50ef94c0454e3221c529fc3e8c29795bfe4abb)
(k 7 11 0x4b8fe53a66bb24652a324653513d41a9577250a78f8a79e820d3e57a2c2bc1f6aeef41852abc52b3d16a78c829516cf2bc4dd168b91752a7e3af31624648eaa59e20c858af9aa2c1c454c866b33090cd63e67b0d770711d4654e42d6a2744fac4a79288b117350fe4bac42871d0a131cd51256a32a7618a74cc2548ca9e42c31964a8a9c654e29d862a6672d1339aa171d26a7786d48cc38cc9576ff))))
(br 90
(br 146
(k 7 12 0x10f2165bc0c2562ccee46d7e9d1670b818b3167032162126b81c066a8d2163be022dc7d08f6191613542e7a8f2e4d70127aa71de5b88f29e162b33351a7606a51de61846d0f4790951bbd9611e6b277330fa3bd1f3d04ea3cd63be367711b25cb74a8998d6772569547b0e06b1)
(k 6 9 0x80a7c2fd073898630d6f0309f2cc4251e5cc0c16c7b22c89a1e6b81ca6028d1964d48d2dd3b07d9a9ad1b12e2551e5bb0e06b1))
(k 7 11 0x485173fc29d961434650e4653b335dbe4152bb7f91730c28d52458cf61aee0e41d170a74f89ea7caf8b97ef385c6c1358bb3d46152cf618c35d8bb7f84fa2e27d16f385842dfeb345c2669d5984994b335dbe61e3cc8d916c30eabb1861d57611b3a91b4fb3de61d41d53e45bce17350ff85acc4cde61173385c5e12ad)))))
(br 124
(br 98
(br 117
(br 130
(br 78
(k 6 9 0x23afb0eeb9206418e652afc4989939881afc2fce71d206a545adc398cf55d3f14a8319e7308f52a2e06a7037a4c4c97e3ba0e4e8b8bf81a1ebb)
(br 92
(k 4 6 0x254398fe9914f3d132ba92744d172beba8d)
(k 7 12 0x8ca9d3d14a8d0a545926ad01ec5c1ecad260e727a1892a34ad818538935094a6d19639a344e4da45ab6a68f22e2b436a7aa58ca42093509b48ba342354211e419271752cf45391e4588149ab45f95b1d9c8b105fc756e9917e2dc93478b732a841a4da8ea9c1ac8346840d1e7b14e8327a8ca4cda11f1912f8999516a5aecdc284a73481cd26a1266da3cc930ee7312aaf08b29673aea84aea9e3b29)))
(br 142
(br 78
(k 6 9 0x143611dd192b445c6b3b92a12a41c5d0ebb0899e6459ae3224297ca495a64f33badc3d8e656881266919e687117138ca9c13baec0d1640e4a22df6bf)
(br 71
(k 6 9 0xbf2462fe062fc9ba2e275d0a590b45898b70d667afc5fc9e07250ee2b45ba2e2655e0632e573315a24d5e13c95a3227aa597171338ba1e486064e48cd7440a6b4512640a1626a7)
(k 7 10 0x9322c4aabc49aa44aa9c4bcee132b71f651d16bf50844d9e6583bcbdf6935495d27a8ccdc9fd149e8998cb3d4e7315e2154e29d3212b4cadc9597eaf079a4e7a51656a72b4f23ccad15a40d7eaf468529265b065a8679d154e8713d2671353cde3281)))
(br 146
(br 137
(k 6 12 0x932dc43a94234a54797240abc51ede8f99e40a9c28a74678b90f246a055f2b12f5b8815399e24ca523455e7a46a055f19051d1a735094a22d3abf10e49d394793aad)
(k 7 12 0x2ec29a9cbf13aae85fa764e1274994a6b2745c93b2f172408b74ec843993abf7dc645d89d5745794e812b526046cf577450819e88723d5b39576471715e5394a14b3d2b4f24a80826d4988c9426d5294d5ba3c529724f502af172cf276422045094a56a3c2950645a757f03))
(br 154
(k 7 11 0xbb2fc21cb132a9c294da29cfa4e89d32c0c4854e2766627458a9c5c8fb23ae8af295212c445afc4eeae90962a781c644ad2616f2145852cf4ad19e9da092b15ab10ca8fa332116e65aae10ebb20e873d53c3c4ac21d4a4e86349d04fa0f34eadc8c95a2051aaf2fd16574a9a073d2b436887cacad2894526f5d8c8871ec8b32d3433e565be32f3087a1cca56ce54f13)
(br 140
(k 7 11 0x81103378a12a4ad4593f29a79c0d4f370de4594e9d16255d42548bb1e6b74e91350cf3152409745b90e9d53d144e95223d5e49828a756e20445adc39a064590293539f44788f2a4815391a27481902a75b83b95229d025d1024e94e6b49ae4a1a5e1dc8b14f039d90e20c54eba938b84ea2c91a675d49c5fc0de6a5)
(k 7 11 0xa92768240d3953c3c2dc937d8af2dd161cca943d034e54f131e6408af2eca79189c9f4979e7452bab949c5c2e54e50ccb23d620bb395352609d285f65389d29cfa5cc0c2ea9b135b9172262048f8bce423cea43d0d4b21))))))
(br 129
(br 93
(k 7 11 0x4845fa0a9ec6438a43251052aebf348950da56a4c92a36da4849c88797f612e85d90a063b2914a4cd0f4c8b74a85bc7445c4c9ae32a59088ca4b3f43e0a1194954a830a59086faba4d7e9d23a1326b9e88325c932664248449c3e0ab91218ea324864aff)
(br 69
(br 78
(k 6 10 0x14b1923252a9c9506505d9dc65334f8b787c4c2dc7d1328ba9633210b724e524c9196786b33c9390afc3484fc654a495195848c96e3a474a590a1f05)
(k 7 12 0x13d414998db250fa2967b2121e9084f642a53684c96e3d16e7d2b6c28f04ae9a46c4cabafd0521f3d34829e7acf15e2fd5a9312a9094eb73e95d16e15eb789ccd0f15dab95253899a053e5b96c4995da38a59756f218eca43e95d2af3d529254548aa0b4d06d47d745653e5796e29422f39529b51f3d2089c905ab9e6a520a3ce7a52a9c4154a4853eb73284ed173ce7a4e62682a955a55c932dd7f37))
(br 73
(br 125
(k 7 12 0xf69f2bc4cc6d9287d9084f90557cf4ad9ba0482a7a1ce9a162568d23edb4a3c74b64766654d4315e7d296a1c76432911325521243054f9194851d255056783e96d7e9d15e4693a25412e9fa1c863a55c4ec860ab9)
(br 149
(k 7 12 0x5b4853512a9bc5423c9d8a9599ea3a3fccf2d6798d6af3eccc4cd218ea648e87d2d888a7a731052da3caf9b87d0facf0fb3d4765223b117f890c74484ba25cd62147d2dcf572a70bf3993a0aa951feb115e7f9e42e529579ae661d463414ff27256d4b536d20bf39db6af2936882a3cff2d2318b9254ea1ac952c65211d9493a5cd5e0a9f082cf6ae2527db4afc5693a5cb3cb65364325)
(k 7 11 0x1170b12fc82ab4de15b292e4a7251295f99e2fccf8a9fe7d0ad538ce23d075788a9f4990bf33eae2752933e2b25a59aca785393a4fc967a8c84295a92a2e82a7c29e7a952d9054f519056d2e5252e6e7fc94da15f1722e9bc96427b)))
(k 5 9 0x2bca717e0b73b8c8b70b92741f67a6553b3c4f66e2953a2431d243055ca7c29abdf683))))
(br 135
(br 101
(k 7 9 0x116a1116a50633f891c85069911a51499a950220aa51338ea7a995ca5c2a53250d2344d335288d113a688996e7a7d58a3c91845a951e265fe2b4948a1a6719a2cf51d40a9c9185511d5494f454092b27a8ec5c7f478bb7f89711d8baa57293)
(k 7 10 0xa7264a945c4f4b93790e4f4c74328a1dc6f4e9fe22e5d53d729320e4050714e962750723b1997887087255269d09549a5e83ae67b330de53845cee8fa569d2b62a8e8419bd172524ea648b93297a0eb925e275295ba9e7b23))
(br 93
(k 7 9 0x14e45d272b0c693829643274188bd142fe9690ca4ff49bec90a5229c9fbedfe081468bf4ec949ea9c528bf46bee8b23126438ef2bd1a1751d22e2555e8d4087dc74ad0af3be9697a365223e9ecbc5288b5b9ac9525e874e8fb08d809f66306346bbdff33)
(br 101
(k 6 10 0xba539cc226a54792352e5297091cdd3e27a4695a9f295164b8a297450c747d09549a9cb13988b08d589fd1f33)
(br 121
(k 7 12 0x53cf52f32a32958b68b12bb087d88314a6b45a7c45ade4e7f0954f4fe14e77cf45394b358a74392b6145ccc4f84acfa5b256735786794f2b44d164ac4a8499f562fb0a7bbe968b99ca44f87dadc9594b1cdf69f27a4ac5bd2afb49cccfe0ee5d2541967a89a7c4ce7a27d334acefa5832a7e26b7043a049d9ea9d1622c3d8bf388bf227194acb68107d2544aa365612a2551afb11a3ed2b2b2d9cd5f45)
(k 7 10 0xb70b79b93a514e69f16252a5c46902af11713f294146796f333f89987da5ca49d3fd2e1cc9499e55e0a8157a4c27c8ba0aa524eb71213d9cec622f4b04ed5e0b2728a0ba3eca49d90dcd260f65ba0b4b49c3193a2b66f5789831ade668b)))))))
(br 138
(br 86
(br 127
(br 81
(k 7 9 0x26efb05dc0e4a1c48b176637dce4586273508d29c9314e61b2e264e5294cc18cfe49cddf6a90fe11f61d2e461394d5293fd2e2613ac3077588534f8c6fb05318cfe3ec5330ccebb99bbc5ac9f459964de0655d3f9181f5632529e760593dcfdf719)
(k 6 10 0x30c7da5c7f16661823c6789b0c77bed1733053b2cc389c3c2a422d268d8987b2268b8cc0c4bcb399899c0e4a0a631a35de0fe48c8c48c0e321522c46377ccdf6bb))
(br 155
(br 81
(k 7 11 0xef22f3b0f69dc8c0d653cee330310930e96233570fa61d2cd60ca46c24c329cf62bc9d85313ed624e9a7f09354ce4294ca4e9269f45c4c3f83f95c8c9df3332b2c2a8d215caf081849635f468b5a04a511e57a4d2308d49a4a9f938a586193e658488495f34ccd1db09fd5213347ac494a9a318a52055e29523999fddefb)
(k 7 12 0x918f249a66c323277b2c619f6052b0cfe49d5e2649c5988f619973d0194cec332cfe4793f1399a2c296262af5120b2749882a0566af13a23d864589a94a8b5383391945d25260af49a352206749916a94666703))
(br 148
(br 140
(k 6 10 0x32e5e6f11e28d26c309f48c9351bec7995728e4643c3ccc3678cf57d5d3395933246a37d9f43ccb319ec312f29ef340a4e564cd2b24aabc0d760af79d3df66593f0fa4997ef355e4691)
(br 146
(k 5 6 0x28c45c4c27d46599768126652c51a7c4fa062652d3328e46ef)
(k 7 14 0x2eccb3cc65c8c8b87f61a662eccb266f320ac3678af1228b2ed0f166659e73345d1b2b0713bd2251d23518ef998a31df33b0beca889faf845d1d237783f8a322ddf474d43eea29aa4c1f4a752cfb519164d5274997424d163f8a0a968b28efb5188b24e669f07da4cc33f92755d4b51a1f2314b51a668782bd1cfe9ab2ec250445a7c61c8c87b2e9313)))
(br 78
(br 176
(br 81
(k 6 9 0x4cc5389f45c4c7986b91891994a1899f67f24a27c7d30c4fa2e2624c810aa9f7dc9c27df611d233ecfb1925e9388b8f88b26a9cb0e267d8b12049f21c45902c39983db0e46ef)
(k 7 12 0x9330c24c8b9392b3ee7ef3116599136188cc0c93c4c599862d9763f8bb93c8e9224f058ed5c8c9f612658a5d664648c9fd861e69f28244d528c90977b0d1610ea912f49c9d193bd77332564588ba0a935993348c95a32935d8ef07daccac10eef2d87f3d87d45c4d870f))
(k 6 8 0x7d21e8b14e92a8c44d3b22e330324a0cea91fe264e42049e975173377b0c1aca70a145c4cfe22c3f9467b778a722d338cbcc4598649d2624e6649c93a66ef13e77c944093e49c6546fb))
(k 6 9 0x11aaf8788992aa9234b69309348cb624e933fa66fb02a4fb4b22e264e51713e49c9d332ae8bc8df6a311622e1e4cd3948d464cd4d1e4fec3)))))
(br 78
(br 140
(br 125
(k 7 14 0x24258a0c8b09320e0a24d7e22cbf2485362679a2c8324e4217e8b4888317e82a4c3eb0c5894241bccff2707d2d93b9095748c0c8297e296425b8a72fc91a0eaebb15f4795f5b8b7588b7174b1ab89e9ac41ac5e7332469984f95482a943a9f6c21f562102c30419d4aa9f29a82a4c478ae82a94b248c51dde4fc9c4f54577ccde6a3)
(br 93
(k 6 10 0xa112659a4a53882a85872b27e496560bf28e4a53bfe7616d210f70f2469f0302350757929864f4a353c8c52a7a9790e25e71186599956229d4733)
(br 149
(k 6 9 0x1251f433cbf3e85fa34cf48a2c53a66f309e3597e2c4fa538a7abe5fc0e4a2c666b3105529625389159913414552454224e87a66abc4d212c4fac3)
(br 157
(k 6 9 0x7d08daba946791a911164cd3e22ca71f606a30b19987b14e5d8785899d5711a7b8188d27d46b31063e94f4594e29c8328e66f31461ed66065418fa8b3f845907573cd52c3)
(k 7 13 0x28c61a1e51c4c899470310e5188297b4157c49d35374cd2f10a8782e9d4bd9985126a4d5223ed350551dae2605927e7ea314689cce064bd03166122b320cba5187f24427e2682d14514ba4fa8ed7271455185293ea34193d35ccde68b)))))
(br 128
(br 95
(k 5 6 0xa316e8bc0c8baec4696e81a2c9397624cb74592723493add46fb)
(br 59
(k 6 10 0x5296e8b03eac46b28e66b31665196f0314622c8d999051168da2bcc8188710e38a36660a577c5e8abb0b0ccde65d9271e7335b81953f272dc349233a8a52ebbd46fb)
(k 7 12 0x8d1fc8f1de3f96428cc2950c32ccf3969f42ccf65d9f6a116e20ab713e837d84fa0c4f4834f8a7c9d1f44d335ba2de63ec3da543bd4a5ba2c7d91614afb41a7d4648d0312a2dd1643ccc2a54a835d88b93d0d2a3459fc44d053cd16b71061e71345aa4939e69184a9ac41aec2dca59e843cd5468b99bbd8665)))
(br 146
(br 119
(k 6 11 0xa521ca34599428cee235291d4cf30ccabb18652d47231460c399995160cac30ca2dd42a3a5c4c29451d84ca16f3325a50a8ceefb17605ba56666517645a85872b)
(k 7 11 0x5fc0c81aec5facc17e8b50a8c4cd76266654ad8624cbd0cac317e678e617e8b4fa8e260fec327c3283288ea53b8529953ea31262949351afdf7271466197614622c9f99bed0314681916c30bf27c4fc4c5fc0d4614681a548b61d7ca240c3ee6628e262c4bf17ea381d7e5228459a557ab7))
(br 80
(k 7 11 0x5bc4c899f67796ea312661a4e5b90e30e272b1664597609345c4c5bbed46bf16661926106bd106c321e935d83ba4d4625645bccfb3f899a1eb309ebb1163fafc1338999516a346849accb5aaec312630c93abbec7da46256669092f87aed5210f61cac51bec30e567daed6f3d)
(br 164
(k 5 6 0x2267dc9c3b893a46fb5fadc247575f828d7efb3f895d356f2d)
(k 7 13 0x1de12c7d5bbccab94699a067dcdc55d867d92713ea294481798abb0d522ecfb2aec307bb7bcdde1465dcbd4d23e99a8af35bde44f9265d946146abb0cfb2def33f8c328cbb17655df679986657796444cf34cd2b59986518c35d822e2695b0c4ae4ef33f8932ecabb0d521768198651206bd0c322e270514645bcd6e266b32ec53a2e99916f30f34ae0a2670932b0ddf61))))))
(br 94
(br 127
(k 6 8 0xc332c808b72352a2dcef50aec778ef236025094c2dd6612a7f6190f659dc6199622df6818a727697a857719)
(br 71
(k 7 11 0x27ab70d65399f190ef99892aaf3d0fa53e4361090ccec3198184cd3e5394b192a451d3353add16fb0919fd2a3bc95a667f5384a9fd4a33c48a1f193bd42c31de404458ff193be664f50127aef14e4ccde52c661ecb)
(k 7 13 0x24e2edde3ecbb5ba844cdde44d6f250fa5846f50c647d8fb176ef508284951f666ef9287d8c81f63291a06a5a56b31274a942c31331f4b5aae955794efb1193be66cb9b84fbec42a9c4f94f2512e44c25ca72be56f314efb8c9f4658ef7d8fe24b2311a93cac4891afb256ef5da843ed5f468f31e73d1767d9872593895a47252ae9799629de73d77a568a73)))
(br 82
(br 127
(k 6 7 0x25aa918651a5aef226819f696c64819965d83ee5a24b6d3ec65473b1193e91981901495195d892a8d9687)
(br 71
(k 7 11 0x4948b2767d1052d91622e92a351951c0c3aa061d5058983fc9d331622bc999fe7b3724e99d850612a7f24f17415262349ea545493d778a927d1b0107d3aa0b1951bec878fe8e87f3e87db088b113415164a9fc3ea8e6ec31193be6622e8d246404a2cf666ef465464f446cac46c04ef4661ecb)
(k 6 10 0x46c645da3a22ebb1173ecfef346a544654661919799f41f5460fe51a558616e53a2ccb0899134ce7a7f45b0c61917031867da4a1f4cb8c86191799841bbc9f7dcf4818ef27df72d80a8ccb37)))
(k 7 11 0x3cd0313e5199451849abca338bec899e649c5789351a3c57947377dc0489a327d84588b32cfb51cdcca3ec48946931377d9fc4ad297daece632d0f40c659f6a347a848e9de4a53745c40e6f094691324ef324e2be6efb8090332c3be56939139792b4bd2779d147d8a72ccb7458b732cc33f8abbed5e81884c4d0316efb51cde7a95)))))
(br 130
(br 117
(br 128
(br 125
(k 6 10 0x14326eb72865b9439bc749fc6410639a7cbba18b727d26172a50bf38a343291e5f8a8aba65495614fa7547270732165e25e8d9c847a349d0ba9cadc2c51a4eafc8ca7a51d3a9ca7e4f13)
(k 7 12 0x14216e654e8a517e9da78a396f431265bd3c50d613b97f1d059add1a54ca2daca9a875d4ec65320ca4a94aa32cc50d6e2354654d4a8f04facd1ab90b7a190627d2623c4cafc194c29f518bf59a764b27143538af2dc20e865ba9c96a5293a4e9f0f0b79b8a127cbd2764e4bc54e8b2724e4996f29127aece5321434eca48ccdd0f4e54f13))
(br 140
(k 7 9 0x2349d2b432c83529f624a9d24e1be2eb95d9253ec9bd144fd6f0353cf45d881c942c67efb4991d514515265ba842273516279add22650de2dd3240d27598abc0c4ecdf274fae53b2914628cca27d7224c939bd4229c2454e651465d8bb49a84499760ba7b24c9fa4e834fae53a1225cc0c244b98bc9d5acf)
(br 146
(k 7 9 0x143226b708d2dd3a49c8d5caec2f54e4253a23481a766a127031268d14ebd09597f574fe069d5bca49c8b9259023788d274ad13aa5a73139a85fa7a951729f172a112628cb29025ca4ca6ad09f5c95a194ad5186f5fa764ecf)
(k 7 12 0x89a9c46a4f172268e8bb2c49d93bec0e72f26a40d6f2989c2423d9e14ebd234b7949294ac4a48f2759e13afb5da344e9764ac4ec754eb7176679131167dd153b279ea845d88ba1313049a763afb6788793989a2e7f2563ed1e2128bb3e6e8d13a9bc9e7aad09aa4ead26a93a748ba359e2127da343b8ca4aa765245c13546b3e1253c4e7ab9))))
(br 129
(br 140
(k 7 10 0x275372e47d852a9c51906fba3ac45687dab5260daad5384fdf6a32453b29053cfcbf4ea524f56510a4e91a475caec48929508a89c494a847dae51a2a294a442d92948ae55a1165dd64143929c6ae51c741f76f928c38994e22d06910fb4fae53acf)
(br 92
(k 6 9 0x1094752d091849f68d212619f6ad13e49d26494c39a8771f6929ed6e9d09f568639a96ea7031cac51c964e4951abb1264e892ab49d9a8929ecbb4ae4e1430b73549c9494bed1acf)
(br 146
(k 7 9 0xb486d56c24569375ba9cbb11a1b4a35ba7446835a8d5a4d456c9c4f5468d47828ce3430e3351063696f48a422ec9c93f5b51c9d3acf09d409262c4cf24d1a109388bb50a343693ead9a88e8a350a4cbd21224d3e9523a27cbf5187148a756f29)
(k 7 12 0x2d3132570f13a94c7455ca3938abca458c9e270908d94853cdc2ed1a4251d5ba74498cf4682fc8f33e13274753aa343e7aa124e27ab10a346b3d1e4753a27ab19b82869f4e6124d5871324e14e58926a3a1bee52ad))))
(br 135
(br 101
(k 6 8 0x4ac3f9628f26b2913594a84424c39a93549ab40e290a951f010976789930c49986ad3f9de12b5dc5d1ab9)
(br 137
(k 7 9 0x27a9d09d5089d4a55a5ca025d09d80894c2494a9d5b3913a2c49d848b916e9d53acc938b72e92916e9d50849e3e0b67f9ea7436ac249ca55a2b52924e0ba952ce973d5c85d294bd2521166593a7602c3)
(k 7 11 0x50c4ea4c4ea844ea52ad093a6450e7b1749ae4538a72b5024f53a2dc8d08d4c96e9d5cacc11d4eab44e8ef56ae63e4d4528a5568a712abb5cbbe7a0fe5d2f432a0e25b6b2e9070e23f9392edde459966a9d2422d32d5c90728a9ca5a654ea9602107a2a744ea841df3d4e93994ab44d53a2ec9796a521de5b8a1a54fe5d9eae656c3)))
(br 125
(k 7 9 0x27a4a55aa315a2b49354e7aaf1295c88d17651bbcb792851bbcb79ecbc9e93d9285e8932867a3bd5b4b94c4c568ad28450a8e7a1469512ab90a3b0ab526097126731fe7a95146ad58828d3aa12864eab44a9023186392ae57727)
(k 7 12 0x254b92b5771f15a9e8cf13a22d5a5ccf64ef327a3bccb9495e49428e4acf03bc953a5e87f23424cfea10fe49a567a1864f9967f3bd5b2912232cfe2e5251424a91b3d27aad51c7e96061deca39ea5424d3ab904e9fd464692ead12a13f29569250fe30cb9285473d186ad4e8a12e46189d51ab59e7b12a5685b9433d13ead4ea2e4f13)))))
(br 94
(br 146
(br 117
(k 5 8 0x65274426521fd3b472b4113a3a553a275665dc9c9ea5240d761ae02226a3a553ab7)
(k 7 11 0x3bd2715a939dec311a25caf30dde5bbec9e95a4cddecb039bbcb716f4349df649ca18e64e9fe8d1473fd2aef12ab7998ad2de46bb035838b0d621c59e8f0a51bd869d9386b1669d0ff59ac4cf0b14e89721dfebb4689d0654eb3d0113a1768711e4e9acdf3d2671311e7f81c667593fe5a16c9d30c7faeebab11624e85399e8f1229d378bb529ff218c8a72ed6f03))
(br 142
(k 7 12 0x529fec332d1327a89c0c599867599e5d8275d74728a5d91e4f53b2318665976ff3a8ff2ed4aa10c3479031034cd0ebb7fab414e5b4293a948a74a43ba75d7010eb3f90f3ad035b88f08f81d1d9e0e65bca440d1a5bbfd7620f0f0bb2dceeeb0c33f96f3d4e8b72752913a16e9d3bbae0295)
(br 128
(k 6 7 0x5289158c6429632a7a0f2116e247298fbac256520835da953a2eccb7f8ff1949da86a505dd0e9e83a55870f)
(k 7 11 0x4696f1f21e3ae3e770c387cac4b97687c1c23f4349c50d76ef1e675976b7848cb2ccef1de83891a7686c38785da3453976b781cf481a1221ec347891c3ca1a0f03949fead14e4cd7612b5393a852b265294ff618b14a4ff65838906b12ec328faa7058cde8e7f9d467929242ff53d543cd4e1c4ff5da960719))))
(br 86
(br 146
(br 117
(k 7 10 0x2e489a06a1887093428812e6073d8ca9c9da2e438498539ea3572bb15e53926519134650e14f81cd44397e51c64255264f56551c9d1e28c8ca4e939b9032eccb26649e2681a7c81a268c91393a4d72cf0899451793a322074320699c65274f8bb24c8182ac0eca4fa8d9e9d)
(br 129
(br 103
(k 7 11 0x44c8d09116d024cc9116d724ecd48997f1917f27122338b623c9d2463223e4ec308ca4c1231958cd53a254bf5c8849c42da3502bb04696c6b4791910e27cea154651c4f7354e8849c4424e32708e48c6494a3502a3)
(br 93
(k 5 6 0x28c7fac40de554e86321c8d5ccf43fe329a93517f439c85faa6abc664729)
(k 7 11 0x2269f2fc7da8c4267a1b45b4ad7ea58ff27e273513f7dc6424eae27d4618649d5c49a8e321274652645a7c938878cb0c4f9fea399a7451889ca43a8cb3d9a848d47291f62e4c73d8ca9c4653a9988d4665216c236ae23523291194e9094f9ff335984e9bcff0c68f618812748cca44e8a540a7c999338c9174693b2befb31a3c99bfd46b1)))
(k 7 12 0x14b4cc58845bbd274e93316227e522749f3bd9f4b16267c9d471314619f3948e964e43f9df4b13a77a2e6633e4ec31de24e66046a7d47430a34fbbe5225c7f93f52e52a35899efb0cf5182c6873f23e67a534b172948b94a66b333f851b3ddecb0ef0c694d0d277d8a5a87299186519e8d26aa19df29102194ea2551ab90b1a1a4e28dde9d0aca1c9528cb19a8b177bfe66bb)))
(br 117
(k 5 7 0x9a89521526cf22e59454cf54e27ab2a4d9f371491339ad84a25093710e850a799cd6329d)
(br 135
(k 6 13 0xa751854a9ccf6184bb3d9623429d1730d0e30d4630d2b511522163246cf576b93fc32d2644d2b2911981a2646576206a32ed9e33d294f4969431f1431314644d0a22d0313d9da66bb9ac65869d)
(k 7 10 0x32ccf2ec285469193d556671f27a4a44f99e1769528d1b33aabec998fb51a72172fb466ca29aa1bed2a3ed134648c92b291298c8b954cf54e146212879e89321d7eb9232ff5d85b30ca30c32ee66176873682a526752269ea14b6b967851a932d28422d3daba6616d460d689ccd0a55c53a8c51a27339ac653b03))))
(k 7 13 0x274466662e63ec314ecb14213b338c88ca6441d1f4f676c30878cccd175caec14e519f4bf8c829c8f1169f28e325b234bf8084f88f27d471929c519865b879a4d1b010a1a1ca341e1e4d57ebb5c892a32bb7fc0c27b378c97610f194f44ce6e0eafb4cc992a90311a8cbec6593f3335c051e26629ca32fcfb190a329c9f8c821e4a7b3b9255fc053aeb))))))
(br 129
(br 142
(k 7 10 0x8d1a4a910b998bf7596a1e4b51f642992260ee99908a911669083aba657e9d0ee55d07898bb3cc5a9434fdd6abc1d2a2a45bbac4f9e65bccc45ad45a85ba2c1bd1634a76bb575f85fa4c5aadc4f8ee5fa0e9990ca44cc4f96cb54a89f41e2609f3a9334f03aa7ca62ecef4341e42b9)
(br 150
(k 7 10 0x222445293b92983a545ba0e41c2dd234d4c84ed354b210a59a89f948fb22e222e51111650d272983c4c123293a869444b69333ecb548ca51a11145976914c849a3c41a754abf05793e652fc9994e7dca48f419192fc8a94e4ca3c999f653ca526b1)
(br 154
(k 7 12 0x8b2bb2908b4f88c97f294988ca3d4a19ea724d626d089a9c955b8af2e52623cb9528a723c93589f444c75afe324e519232eb47892afcb5093588911765793e459a57e17e8b4e445c1e275d949135ca34488d25c845a4444d17459a57e2e51908b4fc4c41afd4a9d)
(k 6 10 0x2951112b292c45f8bf49a225284665293589b420f292e52a23c3689ba166faeca57e0da0915fca6ba9358a341beba2fd322fd4a9d08d17f119b8594845fd353b15))))
(br 117
(k 7 9 0xb9494589f45796e3b87b5fbec3ca52a714e13d1e5c9072e5762ec96a3aa739a642756e8e8a72849d828968738eadd322753952a2c4646522c8c88b32ccd4a1f432a32a75885fccd192964ce5e5fcfc498fb5283ba0e6f2fc794cc863aa9)
(br 135
(k 6 9 0x22d1713a96aa446820d529d1527794d8bae54a20e952a496bbd322746582aec99a0a226a590888a4c9991623c938ba9453e429912d47ac55224282a64829724151ea52c5decb)
(k 7 10 0x13e54cdc9d0ff2753e54a4c469192fc659b91e10ea50d3054ea2c46a2e778b154849e6a9f3bc52aa452a3245c82bbc99d84d254a2d3af304153b21528a52c5de08b52a0a9d4f91113a2269d45a94b154b2c2669d5289d8b92a0c652ccdde08310f334ea9552bb)))))))))
(br 120
(br 98
(br 93
(br 91
(br 124
(k 7 12 0x4cd3a4a9445392f5692a48d2f254554eca42752125666ab1d681c14998ed4ccc61065d908a73b52a40e0aa124629495276664582e94a4ec850561a2429cc39e90f769034ce9a1862354e29d5b3d43440d4e61a674d12aed28829b3d3690f76a843ad36ad1da953184960e4f61e29d254563f33558eb24292c0e0a79)
(br 129
(k 7 9 0x8b29c4ee1ec31bc3f42e93b3540883a448988919266891254ce9a7952c84494ac9a4899a8ac9a45aa26220f3072244da9c9e9121ee0e4dad652950c322652908b54848da729124246d4e7925a0bf1b5a93b61a261a486620eb4896426cdaa6840ab49b9894a4ed292529b759e64b05)
(k 7 11 0x4cc489120f28352c6c2048b2d652295053c9112668b1fab54487fa1e7976a5443d8602549176c86a70f758a514d48bb4245da0f2ed988769e54a2d513531121063ba260ac38d888a32810955a87761a245294e7991c341071f43cc39d8a529a236531543e660eb350869e48941a941ac95538952256b1113d2b4f553ca636ef)))
(br 101
(k 7 11 0x10f4151108b5096a1053cbfd0f5398c75882a74e6419192e47991c3422c795688299c4aa0a8b5088b0ab84dcfe8a87c8cc67953be4255055093a4bbbc56879548fa2a487bbc4f4f2f99989515aef0794fd42f99287ca2282c7c88a0aef121948f24a8a182c3c41e52486221fa569d4877cccd1627f0d13f3fc1c8386d1e45095b2b7cbfdda93)
(br 86
(br 124
(br 82
(k 5 8 0x1d7250dabf2c645c1433916891034960a5f88b36a044ce2e8c92f86a2a40cc382899a1e4a79)
(k 7 10 0x9997cef0f3251123c93d6192624c83b0d0f6d23e1db4310577a4c4353d368793fb0e5624c8d22a9ea04871e66622a869bca70f2c391d643b6861e4879990f45c549da45a1c45e06bf12522d030549876a4a672bc8b12531881a6725299334590314348e1e4f66663539e51a414448fd54a1c4f66614f3d879e58731))
(br 84
(k 6 9 0x22c8710f41d0e930ef7fa368390325f0f41e7a4adfa811334997e1bc8b20e43d079e86f22a5d97b0d0f1122286887839073ac8390d75a1d26ed)
(br 119
(k 6 9 0x12943443d034694943487a1b415654a790ab448891126312eab296861033921e22b638ba25262948aa52489153c8671fc7744cad860c344c452d1872912252c960705)
(br 129
(k 6 8 0xf2c32344da0511102204898887f24d4abf22e538911e64a495262529106d989e4378be896190d49487a1a8b10d4e4f26d5292922f31079988937593952c950305)
(k 7 10 0x8297e14b39488bf44a4c17f114494b33027cbd4a09f2f88848964792260ac30a592875bb65e24cc33b49198725838c320e75a1dfa4fd3113922686631125253975a4e0a8108dd4cc348e4a186892f8871e4e243d1b20a415129310e82843cbf0544b0d1624a415d69321e4bd0743e568db0c888797681e50f2f5288ca1c79acc8d030d)))))
(br 126
(br 61
(k 7 12 0x22d0d1f229d022527ca231f4acac23e25572a58b9173be3683112445722fd1f958818b812b1729d031f7c9112231b77895be440a3717236ef52d0c2562e2949d1dea109d3bae4778779dd730515ebf1424ea5656930810fea58b80b95293e2f2f09d90bfc8aa222760aef9591725f0d8db0c20461c44175424ebe4218f9224dea59092a45c3bd42c31729c91744a960b03)
(br 51
(br 82
(k 7 12 0x812241dcb98b90d3bc496a6a1c5e36830772562e3bc76a54779dc4162e76ae6569317e2a6a910246d11549128b9090712a43c7df21bc4ac7c8386f8ccbe2e22b2f1527c8935cc85df3321a22d522327ca0453d161dc7d2eaa499ae6424e4f92e60ac3037cce424454d5f92b4c52524a5c903392260b03)
(br 97
(k 6 8 0x1212e421df21df1541c83be5029d07c974752064220c3e4ba3bcd28b82a8453d16172f94bcba1f31741d0ea9)
(k 7 11 0xba7fa2245df276a54419113b4f945a8412a45cae227c90776aa47f9254cc8b8fa0e868ff08b99c7df241e2e1ff251113b6427110d7ca5656811425492a12a29c5c8b409031425492b3388895cbc97a2c284892e65f172568b91687102778ef45a55f248475c5c7fcadda45c4a8691df293e539508ef448955ccac8bc0e0a93)))
(br 82
(k 6 11 0x22eb930c0a68924243ce5598ba04950419271729b3344899c8572ef12b46e8246e2e7691127441c6e662372161aa422f1f7585590e8ba4e564bc41e429d99be41dc431527c9be4244492c5d7f03)
(k 7 11 0xa93fc90952c322e90a0e930eb8b91b77a062374b4849292661cbe561271740c53d43b6c860e81121998939588babc9988b95aad1246c61c34a1bbc8da5f2b40d2f1110754a428bbb425f633fc813b48fa2276d0e562744463e87a0e8b998af1165493a4ad5f2f1da41d16951da45952871424ea06bf49986f9))))
(br 131
(br 56
(br 118
(k 6 8 0x16a55ca450849afd0215649ca52b170f2295730d11a4a94b43c3cccc3c97f45509234cc49d2d4af90fe45888d0c88ccd2330d0e0fe4a535879dc97c4526a9)
(k 7 12 0x2a44a9532d095aad2a54881c953a2d4a9077998952fd26485869d9a88ba4cc386a042fc8ba555e45d5228443aa58625ec32425fa4c969269505fa2e9a96ccd57111356195e40a064461a0af8b96b294aa342a4a621a98c5d26254bf117908935fcd60621f0d1023b9532161a949989d6189320614a7922e6640d5e8d1869d92892a2e9322f2330e1af9))
(k 7 10 0xc34ac18691c950140c5c30d19408f230d1214ac35cc344e939515422f8c313b23928ed13b232424eb0d72f90b53b42ae2e17eab7698e862964622eb922e1d73f76a849d49a5445a2e16a959e8af1729aa964303))
(k 7 11 0xda908955aaaca513f4b52a7c93f4b4ab295df4311245ced50882bbd5e9325e7f882a944fe0aa177b0c7c8952a95f230b5398b53b48b90a2e3b4a72d4b1aac8b91791a94449224154ac38694377c6c45c50b0c2265a86a96422d44aa9c2e92aa19e844a048b91622cdaa116a48942449252d5728d09bbbc3696b3f50b0c5c91744a960b03))))))
(br 117
(br 84
(br 118
(k 7 11 0x9ac64558ab8ca14282aca6d9e1c431a5457a0d135591718ca521ccf2ad1f0d21ead11e45936434998954050a38cd445ce3295591925644ce32923e95c3527070ab23e2e4ae3612624e7a791168da7e872fe3208b47c642668f8cc5c5289da8f1f55c6e42fd)
(br 88
(k 7 9 0x27b0f0735396b0d1ea156b529a67906a786a142425d9e93d11eab22e9342c1c214fa45cba11eb51199b87324e56a786bcc5a94d3794d4990d11b86ad487a268d9f51e21f3d0ea11f236792b79c343783fc8d3643486cad1e21f3f49d354ecb)
(br 82
(k 7 9 0x1170d12622e9338c1c4ce021f27d5343e8f98b9c48b8f9535165d8a88994c565132ea2e1af31062ae662332f233591199793390a3d16053acd2420eb226759a4c5497c64499595348f41c862e4cc9320d01106499c682fd)
(br 124
(k 7 10 0x4794e45d3610d3894c8f4593347c4650317558bfa3e97a2c90a3ea713752d1e4ac95c665f1749bf44aa2e2268b173175791f25456c4d4e0b929dfb190a722e3e254a795c5429e570d6781f62b1f4651323f0d55bcc9e9fa1319e9e6821e53f5384a9339ec7c9ea9b1313da6c3d1608b8fc550d12e5391625e8b49c3d9ecb)
(k 7 11 0xf327acb0256f341d168b974cb49bf4174718385d7993d65845aac29d96791014bd3d45917558cb3ccb6c5d265d13680917478a71571b20e8b38a1dfa0a72fe1a851264290d24ce30710119e33d4f0d4390d5fbcc27a932eb2e6a81)))))
(br 124
(br 87
(br 121
(k 7 11 0x459158ccbca88a3c943c9624aa9c9ea2e1a22c22e9ea7147469265294f52d03258acac24a6309b2ce93928b153cae2a12b2512aa786c8c4983dcad4e28a93127479284694a49cbc234812867a569134745c4c4989324a86d2cf2205192b495c36262353f1274b3f498c35154a89cc356317)
(k 7 10 0x2e4a5a7a319154ac8c2af3d42a97131025294f26d4b46c0c40cf60f7134587922e929db133188b52882cbc9788acbe2e82a0526ad12f3b526496461163da7f2581897a3256c9425456a14c6ed29a5368e464ad1da8997a2e26b710620b374ac58e572f4989b9eca72fc9da6ea3c8412acf92c5e06fd))
(br 78
(k 7 11 0x2559eb904aa4d721ec3da054e12b82a9cbf5285f116cf2fc0ce8167c5c4566619e2f1f55bf424aa55f92512a438953bc7c3ba323d8e25f13f1c64abf558790d68f1c48b156951054f5fa3889ea6b5942a054ef3079a267d4087d49ab42fc82a3e4a07b92c0cde40d135393343c82c0c82bcc569053cd125fc4d16b7)
(k 6 9 0x2ac33d1f538cf10a9312f99a871f55bf4508cf1134154d29a34f25cb2c44dda2c4aa24643a6c7b226ab1da633c8819273d09387c1443d272f1258f88f9e48997c4d16ad)))
(br 129
(br 88
(k 5 7 0x12a8f25a8696a4351945d5ef310d4b54e1cd6ab721a9692ead)
(br 82
(k 6 9 0x1e6bf2dc8c9024a8f2a72322dcf22dd722dcbf3b8f32fcb740a74839fa56a5c829fa7993524292c14f624d2aaf1177e82de429116e79a6883913219a886d65e643444e72b73f4f30d23cc960a8b)
(br 130
(k 7 10 0x9b40abcb91295a9355cb3c1034b57a4c07b5395e819288ba9d26fd12b5a8a392622d9f2b53bcc29e8e14f39408409233922526ad22644d4e22422d1327227295a85fa449d09b4a52259116499364e89b4a522792e64ab7)
(k 7 10 0x1e6b91729505f9a55e2be0e29c49abcbf79a0416a2764a952fd02b7090bf4f320e7ec5c4f4cf40883a551b255788d1422bd033d0cf40bf433c8d3c92af35384f5e68d5a82fd365785fa053b2517e1fa894955e2265fa053a8b24a969fa4689ea053aa717e1ec8b89ad56f29))))
(br 134
(br 69
(k 7 12 0xf316a8720e5bafc8d24a2b4218d653ad6722b45b8a72bcb746ce5222745594eb515e913488388d79abcab11348adc839968982ed65e6ad3c91b0af49c1c55bcc51e26b744c145788297f395a913568ab20eaf226ad3c820ca0c4d571b0af49c1c89add1209cc1526ad0534eb21a994d89add22ed11e2b5262dc8b91f3c855ce512ad89829cf35912b9c8959e69b13122524d229f2d494f244c15e6a5)
(br 64
(br 90
(k 6 8 0x2acb711b53b2c4a93af33f44893a15e911569d25cb3490e2839e62ad5a7ea2425c8da9ce6256a77988d95f4117e28e7b57c162739)
(br 87
(k 6 11 0xfd3cc9a8419264dbcc525e6691e60b251fa20a838d841c6d131053dcade6a708f929fa1632320e362729383939505352829cac5e71722e44c91a26ad9288318c4dab48ca163627e8ba4e0eed)
(k 7 10 0x494272ed65ac432ddaad0f237adc3cd253f482a2e79ce4f23f491adc91b2e7e20c738da9c89867c6dda588414f2cb3f482c6d4e9714a2dcde28213f52cbef39aaae2e5045b997354144f5350a53ccaeb28cbcd4e9d)))
(k 7 10 0x488b945c6f4ec145ba2e2e64a24ab94b841afd22a515a5c8ad2dd22ed0bf76865d4e0ab50659e6b55c8b91e62be2f5952889a9ccb1270701c66b1b5abcc26cf21272b1e649c1d7325828b7214cb3cc24e0e2bde7170f332e923cc214d31bacad5622e4578853c8ab2dd124f4b75cc6c49c1c2454e5a9625cb2dda95)))
(br 139
(br 69
(k 7 11 0xed14a8f126ad0565e6813b48f5582551a255213b6a69357c1c29c8f9e6ab408a715357a4cab7688c8934ccf3a4cbc23d0649c8453919408f33cd654afd094a34ed57c4c44c57a4e0e20c57a4dfa2ad131122ca4d5b05)
(k 7 12 0x1629b236798937ea9c24a8cbf417d270744c4d4bef3558fd3cd4e9d13320ef344d56b520a4163624d131270556876c4c3b6a61142f8e23746a4e0e4a458c5535798f324c414ed49d4c2c67b19d062b72f49b3dfaaf09d49889ae60a8d9e62ac49abe0e05aa055649ca4419270510757bb5fa95))
(br 74
(k 7 10 0xb97ea9483ac48da021f48b8387d29c489d5fb290399268b838b992c14828ab23c4991348ade1e47c137593c9131b7ebb43b529478b12e44996a58ca59613344973351623ccb15aca494bb60e7e8af0cf8dad4589cc928b165c4c57a4c4d8b94e9161c49d5384699e8b24d5e2bcb1116cf5abce0b2b)
(k 7 11 0xab2dc2272d534fd5ba446589d5b89d2273d838ab20eb77e89d1965bc3c093b6d4d3355c1e6a81083a4d5e5382da71a9c1d565bc1424c24d96915395e11f44bf55623680a0a87a26915bbb499a2644e0e284491e4897e8a0879a6c4d6ea5)))))))
(br 129
(br 69
(br 130
(br 91
(k 5 9 0x1254c4792529115a05994ab5223c9ec3ca941e64af925a4e96a89)
(br 86
(k 5 8 0x12940893449f4910f244a52112b540cc43f4fa1270f3f662f9087ce4f244889a2f39495f2a5)
(k 7 12 0x24222522af0fa5092233cd244ad45a8f94f853d4b40ad59e5289f112a514e07d9ea1a812256acf8d8c30912256acf296228f12623c4e9ed4e1131b0f69333d5e1ec3db0c92a62cf5a847d3d3922492d4453d1d4afd14e29a38cac9292b86a441147195a4afd578299ec89093cf54f92894a927d149408d35995b3d6af3)))
(br 124
(k 7 12 0x88afc83c848996e2b5194849516e2755a4ed5e10f2eb0d53138382a58653cac579527526629e56cf8885395f1979cf4568811c4234e2370f241cad8987d9e97e7f4855e12a57e273316f214ec9413a8109357952799e854b3ca52dd2a0959c45f4f99ea928e67926af28ea52de42152c3092a533f4ae0e932329ea62cf2dd7efd)
(br 136
(k 7 11 0x41ccf15e5aa244ad9e20e9115e892a4ea33c892d44ad2e8399ea92e8892a54b2116a11aaf2b5224b53d15f4d4485aabc24e4eef57d2e27ab528eaf266a9838569531752c4c2c8d22dca544895b3ca554a542467e2d45ab0c939581a45d61aa66615ac324cb7448a121a4f60e1c49595aa59ebf)
(br 82
(k 6 10 0x8bc6c8bc1c86bcc909e64662efd23686a4a8b853c35e641c3cab4b7048abca98395b17898892a50708f3bd01a79334062efd2de434d152ac8a3c6d072de4335)
(br 148
(k 7 12 0x7eabcb52fc9097e911072eaa43f55256b0c3d87ea7aa9839e63f4a956a4c242fd488b544adc0ba3884ceda714ec1d7e16a5b89d838276a70756c4c27ead2dcda2b499a760e2759ebf928b719e5a89d5b8b556c6c5a95a2b627073cc3d92e2d49d8399f259e89d15e6196e679e48393d67c85fa8100e3453cabcb57982d4f64b8912045a94724d225983c4c8392e79568899ec4ac1d6e8d)
(k 5 8 0x16a33cb719f1b22e2759f079091b2dccf133908e245d3a0e2a967c1d7e81))))))
(br 97
(br 84
(k 6 8 0x1631b06733c3cbf50795a4c4ad1b0ba2e495c8496797ea5c41cf31f252bf4f2588435e621622294f97e99c3e5fa25a86cdd01799fd7e9b)
(br 75
(k 7 10 0x3e4b91fa236a74085d8889d09d3dae5f20fda3cac9b46d4b21107529f22363dbfe23132b69d83c9ee564da364ac9b14253d5b5c9ee222e44da949dcc45293d4a54e5ccadfb0510f4ee0e24acf8d8610c24b2425a8cf25c6c0f34dada6d1eb1)
(k 7 13 0x7997224b2920f135b84ae4241cf32de5a929e44acfe47ae54a0f6a70f326cf2a52b44f49b3c912b78292b4153516e569733d09b528931ed4223d73257c9b47e8b721ead14e48d5a44c4dafd6f2514e41d6efd949073cc2dca79ebf44d94e26d6e2dd7f257c826d6ebf9aa043d94211394a0a7b4e87b20a509631b20a9d478b11b536b5)))
(br 77
(br 90
(k 5 8 0x2fc509524f4d311143052222260ab7234494fe25d0722443636a94792541c6d2256eb1)
(br 83
(k 5 9 0x970ad82a7482a441f2ad3cd1a25d4a5b9e456aa418d5ab1)
(k 7 11 0x41d02af2a4b1123838a926eaf88d6c528f358c04528ad9848118c308c61fcdaad588ad1f2414f937adc0bf37add02a54e8811e413b298392f2b162445298392e9120a4f5210fb05409ec3c8589f4a2ca43ed6cb3a521beb69395890a04793dbe55f250bf2c48d9f49d14a41d632d12652bf55225481414f91025492b11091205fa2e92a82a7c4aa347c9e623492d352d83ac55f17)))
(br 73
(br 149
(k 7 11 0x2b44b59ea90f33f54a15af93ea74678fd82962414b156882ae49aa0a949f2bf4e9352c47926a48622b92ce536d6f90b988a6b510b98894d48df35b08f879fa534469c68a1ed232957c947e9e612a6d888ad3f5f267882bf4ad079415de679ed2e20aad12143cfd7c94a8f1457cbcc409ed5ea7)
(k 6 10 0x1252dcad2e48b94ea90b92b53a3f49a8f948491a5c1c83c944795aa7579ac5685c9f53a20a2b711415729f1298994b56e7a82a055e2b444626828ad3f50540abe2e3bc82cfc40abd4e7b))
(k 6 11 0x9ea0a14b1b5381e4f99287f8ba957e9d12529e36af1055c841e5288a5413b599589ea525ccae224443ea0495d6637055a8950fe9d5389ea04257254f8a7256b527b2540c155e7b)))))
(br 101
(br 75
(br 124
(br 135
(k 6 9 0x4cd4e8115a1e54e8d13326689a2d524c53d44d0556882a268b0539e99e7953a4c4f4f25c85d1274d0fa33cbb2129a45c4d52c3093b18a7a18a789881618951e4899c666ab)
(k 7 12 0x49c54276ed3f50e1faed50e7a4f4fd16354d56ed90c7c499869dc1c76a8a2b62a86c8c5692515b1591843a2c2e5da1b47d154b99e9211173d7ec44468cf5495a0f27d55c563e24c4f986a913e27d0eb92423b63e1db1fa0aae0e2b52b11f5593c49aa29f093568444eb3d54a2e2733))
(br 130
(k 7 10 0x243290ed869de791de8911277a1aad1134092b111a1bbd12b50ab16a8d4a88d24dde21b134fae416355a56561e61a24c0fa891e686ab77895126ef5cc3c29c8fa0e47e5689aac0e65d5587346ae52a29c4e4b2b5156790ab4aae61a2b444e4a76ae53f1b)
(br 118
(k 6 8 0x159558ab5cc1d13043ae60e89a7c99844aae364cd2344e032114e4e56a21d1948889aacf22269f0f65593e9f8ab8da55730d)
(br 136
(k 7 11 0x409cd9e952261cc6129d2a242899de7d30d12ab22621dde86ab41fa959489515646bbd12b50b57787d4f85ab3c5aaad2a16a9516aef2669f46ae48693f7e8ea0e6cf4a867c8c44d574122c27b1b4ad1355ad419e8b9e88fc85fb3322625e9ecfd0f5592b67b0cbaa9)
(k 7 11 0x89a7cef0fd43e7a4aa26a92264e9de1214ec1dea41c5492a4e8bb0f9e91f061c6d0f9ecacef133838ab2d4a730e37217e92f13b2116a48553070ab09333d525d90899aad2b0f14e5a887b0d530d9aa0443d2a43dde30ca721e77a1ab524a4350f7793e41d0f4aae66a8d)))))
(br 84
(br 88
(k 7 12 0x8ad355120283a233f22683a232d2264acf588839a3c9b5a911435872715613e7f83907446661354359e731233fa6c48e7a7a8cf86a3d6a0ea27e67c34fe9b6181f6232907f86d3447b3d4f1b1154dac223ca71869308f26c9330cbb610fa30c90a56999ccaa48461cad333388948ccf8dc467a22691a6ab519ea707f4d926c38683e8731fd6a2567f61a6c5a8fa8f10a48d1ea714e1fc9fa566761a4e9b0f)
(br 124
(k 7 12 0x44c4f9264acfc3f5267903f99e9330e562552f79812acf7ea7a1facf90c1c499e61a48f9759f152424a8cf9ec44222759ec4e668b0795391644d5615b130a2679e43bcce33d3d3cccc3ca9c67825e5d67a9b3d99897cf54d89a2d26126672768b117131fa4859e0fe9b22c6786d1769a939e9e5870f)
(k 7 10 0x13d838ad878937e9e49521f130ff09fa2cbb0720e22c9387ab67a41c45b3c6791b4ce0f217e9292ac4eb3c678cf458ff093918c367c3c9188b99c1e425d9aa04558fd67933898674cc4786749c3c4d93e498ff3f0ab5a89b61c6c49d0f1fa9eccd266184f5871b3cc3f6429eccd9e8b2e8a722c1cd6aab12b878739985aaae362669345b3d2b11)))
(br 90
(br 69
(k 6 10 0x23467bb433ddaa12623cd0513b2983894a2276a0aa1236999e6a767a04414cf29c6727e67d661a10550b0dde6913540913889da12777b0e0a204fa89)
(br 119
(k 5 8 0x8db3d72275128f09d089a1c3c67844c7ccf4695919e9588c6ce6ab)
(k 7 11 0x1629b41c5586311b3199d6e89156b91e620ab123ccf2ae4e0c69b08f82ac45c912870897f91f3fcceab33e3629c48d629b1724a4b9224e6ab87cac5890213a12acf5594e8114e488acc6d234d92ab12c88299e9d09d3fdbc3b93667030d3a4d9fede0ee9510f4aa6ccf491364e826e3e67186539367f14ecf8dd64d2067c6d1a1da674aaad730d)))
(k 6 9 0xcf92c3cfd186539ea41dfb21099bf63630e1eef1163bd0d6190f21ec35590d19f0f53cd430e1a09eca61ec377894add168d0fa6191622667c948b29cc38d8c329c33d027d11267bd461ae61f05))))
(br 121
(br 87
(br 124
(br 126
(k 5 8 0x11692c34b1c6422e3213c45a77154164b272322fe4b1721a8881e526a7aba4f2b)
(br 63
(k 7 10 0x44d234ac82a272713e7d1479589f3d82fcf7070a62dab13ecae7e4ac9b20489a963ea7e4f25256a715b9f89391b2b125435027ba5c5c45c92c1c92cae9621b2b41d2a21a8acae0a20e4a48d959254c5295694d1f67a15a4491b4d8ad2e268b)
(br 45
(k 7 10 0x27c9b25693a4c48e0e8984aaaf15506567d1492565624d47576268b12a4091641e7e27a81938a52050d1272317e9ec1c206568693d8988183d2c2c62a51e2727a2c94126a5102b12561a4555b24cfa254ad9e449ac51b17)
(k 7 9 0x4647b256a71362988d8b92b5389b1ec4d84f626813d924fa44ca707d0928d89ae42e8faa924a5389326cfab1a68bf44c2ed3488a2e45e564be0e1ec8b41e268d14b2983dcbe0e14746c4c951514694a7995c34e345))))
(br 134
(k 7 12 0x1a48294a790938399eb908d2ad6a2ac938ba245c9121131129626494b58289110a3fc5cb558a7c26ede8097e1054fa567b26cde0c217e7f52d645fcd45fa2652489adc462e46c414f27b19e9b538389130512b8aa0e44aad6a8112667911222b1156a58b94ea911b1131388853a9629eb2791129515a888692a45694e792269b135292b22683a02910fe5a907405226914a296b223522792260a8b)
(br 139
(k 6 10 0x56c1024aa34b9a2a4c8a8a52c48d9f9fc5894a102a54e8409e4b12551b010591128b2a65a25aa90fa81588815f8a2c54204b9a2a342aa372d4ac4440a222a4bf2554afd)
(k 7 12 0x2b3154a48a94afd20e16d4a46d9e1742ad6a7114afd8ac14ab9252d515469579e845a265a11689295fb11049cfd4b839014949dc1c5bcb967c6e0a27b1122a949fa4d5154b4fd27e8dcf62295088a2ab52eac4204f644a2a2b33f55e525045ca532549838a2c2e4f6b52532567c16569f26a1567d2268b8384b67f0744c2b62a2c4bf44e5b2b888a546d1122252cadfaa9))))
(br 69
(br 84
(k 7 12 0x2551341c5692b22480b3dfa33c43c1d0d9aa0453d3f95a0e4cc4da1a95cfd9e11b86b3d2a41e271110d1fcfd8f84ac3656938959990d4cc5591967bf65e1864f8ff0da5a26f91112230d19efd4aa26574954795d22aae9fca695d9fd14808f98aa23332b28889b9ba024abf4baa5)
(br 90
(k 7 14 0x11120a8d1056790583a0419e83cd502454acb3c2b5022b28195cfc4ae7e8392746d2b67ce60a59083c5d1a5091141515256cf13d9fc1c56a2a44e0f1740ca44560a4ce0e09fa4f598293f889ec1f5594fc5499c1c88827e9394eb29f82b3e564fc2575988c55078b84dab3152b282b3c35a0aa4ab33f869a486886c4c9588a0a89)
(k 7 10 0xfd14b5653f7ec5c8a8ab33d3f86a0f3520283a3240533246528d23e8d925839122aca7958911a48986c14436b24d50244c86c14d244a948f9154f50d2d250c94da41d1f4acfe45c9ea0b1f7e91327a8ca4a6d15a7f0a52dcd64aa0afd9388fa571541c538a797c6429e2a14e6b8ccf666f9)))
(br 141
(br 84
(k 7 11 0xbf0a72c461afc21c55edabfa69f4ad95c5433c3e986bf95a272d05aaac3fb0ccf4089511267afe2245cc352bf421ccf0feb153822622b10ceab5a85395b33cbc20e8e5bccebf33c5f88788937588bf529fd870d)
(k 7 13 0xab12526aa782a7d1722e2044094a7f5384397e678bf3fcd5870d24a02eac53623d5667cad2a13582a227b0a9ac71f8281294f67f5982a227b26a88869446b294c5656734f85b9a45ca342469226eb2b10f61fd624f5729f09f5f8cf9c8ab4485593e5915669aca061ab5))
(k 7 11 0xab40a0a9f03ec944be4b1941513559131fa92987055cbe45590508fcae0a9d4fad41f4b52c5364fc4fc54f92d55661aa48b8b712b89902c37c84da54274f69f5a895a2e9326c80b0d52061d64bf8b83ecf48c92b8ad65f29d12661aa6667f))))
(br 97
(br 84
(br 86
(k 7 11 0x13f88a1c446361da9ea23332d8875392610e931239ea9d370f0813b51111343531a5be4b6204ed44443cf2f94d848d368109b40c44ed8d9fc21f2f1128ac6c9797e9ea270740817f6d4f6670705b69a8bcce0e5d8891325244d1195a1b07768fd21e99c1df28b)
(br 126
(k 7 11 0x1171de8c89722cbb2726243a7a22e5f0f13a21e762147c9069d21c20f3f3e8ee484e29755825ccf2965e6727a5fa423b50a45d2138c1d17330bf21e7e459da3bca71fc8b7c90f13a7f21e41e42970bf83a2ce21da871de5c88badcbc445724551177cf4a497277c84bf33cac17e717f85f20c439c5022fc4b92b8a99e871164d90d10e5ccad2e5d8892f2cb21106bf12e7152843c1c25ce221d7253caddb1b)
(k 7 11 0x4d9572713619e570f26689a2c7f85aa1ccf2fe1a204bf24645d2b8a90d67a1c86976220a786a45624ad190ab29e32ff043a46462451226c8767c35db1b1564d876a1c9b8d9113b45f83d57f1199a375b23687c4d160cf76c6c930ed3988787aac0de99c3e5643d3355890cd6369708786875949f24ad138893321f2b46c889f31376a2ce307)))
(br 75
(k 7 12 0x47a0489a24479423888da0e812c912b519e3f5423ca94414b151d2b83889c44fd939073f4679128b87819eab29cb229e328120a4395b33d568911a19f21528a582ae467a324494d33d7233c245727747ac6370d12313d5c90e1728558cad138890f14a5883190f2b0e2ab5ccce0e07955ccc1c5055287953899c85055ccadfaf9)
(br 90
(br 69
(k 7 10 0x319358b95667a0433e0a768ed5091533c8b9562433567c1d0259242509113f48da27072222760e19ef541dfa56c5d03290b726a82a53074e8bf4d88da670722efd509a483a22444ed89877adc389df2b24f130be22645eb675478fe13a7167c6e0a0e289c1c89c357e89)
(k 6 8 0x21c559628f08947931454cf55c3c7f09d2ad0210eed26a9d2ae1e2ac9b2c44393a33d56818dc34285fa5696e2e4891cc44ab49d47956ef))
(br 69
(k 6 10 0x1c43dbf47ea0e44ddead1deb706797eab8393b5bcd48396e8d2363f5562255a5bc142dd02414d2227072dd12a511743c99c4c99c955a17f2b4cdfa17e82c4d6e2fc4957f2b2270f27a89cce0ef9)
(k 7 12 0x2b4b741c4adfa5696f2705c99c5ca3e561f55a5b8712e49ec4e0f0f0a57e95a1f252bf4ad9384ecab0d6559272b7c94afd12616cab7cab44993b35ade1eef16e1de5287f7cbf64e0cef905f1f23e6566755c1c97a0e779150cf3d7cab435a764dade1e50467cd421cce2b4bf3fc5e3681)))))
(br 85
(br 137
(br 87
(k 7 11 0x11a76be445cf938c1c44a0e3b5f2b7147a08815a88aa04a5102f992844c3482912ef29a76a4af95b9051da5ac5d2127a768a9a4c8b27d6f92be60f4b1124ad0d3bc40be64a41d218b8f924317768812256ab109745450643075889722490c1e222227d45ca5893ab8a5a4e43257c9070f644c3441e6252e4af912e44512495117cc85da85)
(br 75
(k 7 10 0xf912d95ac425656435de21ab11fe2264286bb50b1b042ccdfe4ae4227b1b7788dae4a911f8da261a23eed11f76917337cc4421666294ed2a61e2148da5ab1908ed2724eccdf3070791da898687fca50516b112528294a7914eb1778ed0795391676c3c958c6225163b4b14fccdf2ad)
(k 7 11 0x10595a1a4f9df1b0a5868852dc3eab5f22b4b777c3c7c895bb60e16c889cc83bb636a905ba742b45c953079599e1e2a64f911778539154fa165611177add12839cc41ea620e953fc54a3e56678dad4868f9938b63e4a5909072945696ef99988941c40a0e5bbe4a587847bb4a51337cc440f976cf45beda9ec4666256ed87c1d5215b1541c266ed83aa48896e47a256a8b)))
(br 84
(br 118
(k 6 9 0xb6c852b464216568cbfc448956791f0d16d2e67a3fc6794b6d909218c95b2549eae656fd10a26a94a54e216a672bc4a52a73a189e8338e7595ca1cb109ed05290bb5939a566707)
(br 90
(k 6 10 0x10d12a41cba1c447cbe50d2b47ce287255fb2912b7ea7a22a5cd8c4563e99d650e2565d0bb3d4352b1109ea1a734a90d107339f51eb1)
(k 7 11 0x10708352bf443cfd678f541cfd9994c4a6568a824307a196c9ec3c25ca59587377bf6823fc4b8e70722aa6a5a9e9eb11010cbb595054a4642192f2b27b1f88bf6667d10711e42cd5020bb33528a0c850f1eb338888f99e99a041ce8213d5b4ba7d1a4f599c4441a95fa8b)))
(br 90
(k 7 13 0x859ac348690d3be7b1141412b8fd64f5888b3491da3b60e10f353b61a434f58886794e7350e0b390338b641c11e3e539ece695958b69fb2b0a197edb071532fbd64221c8f1ea638bca49484a9a50ab121a22f0d3889a9da3d90b2b1fe9a9db3112b436da3b662634a89aa227326a88d0dde890368c71177895bf53d0e7052353e414ed23e7fac7110a19ee0a3f5da49ccf889cd2ab9)
(br 87
(k 6 11 0x838cf878459023ec1c41d9e76a1642215fa3bc95a198c3f53e778cf45841d723f6536d4c458902cf50e4a12b212b30d769cc908898689d2543b5fa9f3bcd683)
(k 7 13 0x45d2145a048684094afd45a0c21a8a99e22d2512b3383cd422d25839fb294087ea2d2516ea7829cc5390d4adda41c27e4a768ad8292510aed29e1a6d0ed42c8431c3c4a64a224679de79a083c9132176bf6a619f2b0e72529c7e9353f4ff9287f9e4b153bbe864f559085449723feb26327a4a97258a7c7f89aa04b1294ff8385b5125cc4444bb4a57ec866697)))))
(k 0 0 0x0))))))))
(br 90
(br 93
(br 129
(br 126
(br 141
(k 6 12 0x2628926a94c1ca513d0b9829d24ad1e564f4a59294d14db3a76abca662ff14d12b299894abf11222289468892b2974cbbc5f89ecee0e26a954368e112810b943aa43f90e3da56aecf)
(br 78
(k 7 10 0x1ee7b0f2028395795ca44c94a4a53d41502132b32549ea0a81ab8b920f2999c944a42957f019c8892fc4a97f0799c5c51957958812564a17f3380c74868e99989d9de024ec51ccc2f8de3da656613252ba444bbe9a838b912e7128ca19ed9f21)
(k 6 11 0x4a42fe03170bf48492a036b4c8e95289097e9967887cf40fb0f95a6f053a428e9ecadfea799f213d9472949e9216794b4117e909d33528f298393712a254ef2a50144c856e8b)))
(br 142
(k 7 13 0x254255121fc8d5ccf413725af84ac94224959ec6dde1bc449725f9fc9b21c22490ae52e4d9252e5014398c4a9ee869908d3bc9b928ff14abf1524ab3c9ebbe364f4a3c35012be48e9f2584a8c4d81bd1b1b548a92e50920a1fc7b4a87f5fa668613d44a340df4382a65dead1120be9927aa11d6a1a260a0f6a1225460eb2867b40c24949a494aa48884b1ec3498e86891164da652ab7)
(br 134
(k 7 9 0x1332374874a9451ac63688aa44ee4284a3648e1e3a5050feb120b6d9fadca3853516b79da4a2823a55988cf636ef02e6233d113053d9091124dc5cd5e7a2da84b3e8f1b51882a5484962425119ea0a895b875202a51478dac5d335)
(br 130
(k 7 12 0xa1c94284892e66b3d11226b3d5ca341124a9732b46e7a4f4bf12a9b92a64848bf3fccf8da8c1ec4cbae4a4a4b6a1298cf54244adc49612265364ad1b17294c951a1433d8da75c956e11711495dead08b2873f9e9431ee1e22d3f16f0f9487d2745b897588b9425333d9293d1599f94b4314a4a4fa25d3f9ecd636e9)
(k 7 13 0x9528cb107b889ff0911a5286d14a46cdaa35886d444a54ca6c589320da84a82990dab1b585697f294084ea64e9528ad4f49eba42067b0988d0c7487fa669a14ae915a99a08749333d88bbc5f84a9422228d5ccf4f64a53d0d221ccf9c877949729d14f57e7a5f8409f4bf67c25461f4750dab1295d3350a54e89b4c846c249d5190909e97d0241d3d34ca445a652a0da955889d0da9b08b4ccf5d2b7)))))
(br 119
(br 141
(br 81
(br 103
(k 5 8 0x20612650813ecf44f5317e888a6a671945290231aa23ad061a89)
(br 82
(k 6 9 0x98a24970a93e9171ea4be1a98d35121fa505495461a894099c4c9724088e9eb331124dcc5527f1313d52528274c36a62255677)
(k 7 12 0x7fa644353d27af588855bf5099a83a8634c9573d8e90d15735266206871d9882667aff13755e7b1111d989ea4d5314de1a152a19cc6b0b2368c66723a779eade9a89088a9a89318f526b0d21b4d58867172634c8a1a244493d3e9ac0a741408e9889dd56971112048e9d5121dc4490297558ad0fe33aa49a93d88a251a1427f1dc4d61a890b19d5173394d3f9f56315)))
(br 153
(k 6 9 0x4f5093f4172a533dfb2116e5284267a891217eae5326b112409094d51a3fc8b4ca54454fd52ba4849fe8a9eab1)
(k 7 11 0x970998688d17244512999e9ac4b99e4491a2253d8887f4ca544cba48489716e89869eab119e8a8224cf9aa34436824467a994a9d22ac43512224959ea04255128d0a0cf66212a74c3488cf512991357eb3ea6730b17a8958e827a8958bd62227a633a44bac61233c970cf22289264c6953a5fb43)))
(br 149
(k 7 11 0x2b4cb1d2264b14d5970f22aa984c92a58bd6863d444cf4ad3a5871105ca5c33a24c622b631167494c445124bd0d5623a4f6228914388a5d3215274c55861425cb0c9991561c84e952bf44f5325581114492f3db199c9da98a533d3f51c18d2e2b4999f8ab4ecf68606d4c91144cf42255a112670ce8b74c558705)
(br 153
(k 7 12 0x44a34b11d24d5faa51ea9913592c24a0a6a4264b0f0992cc7ab3c51a95fb171fa25484a251a03ea2d524499c44adc4493aa33a54a27509112b732c33a124eba5631502b516ff1965b93301978679729d32cb708b7fa66421968d2dc404b73fd16994a901112ff081404ff338ee9d518224cf458812652f2f0893196e4ca544694d56d12598632652e67a8e131d)
(k 6 9 0x2622669a4b9672512a518b72644c89528d12639ec7451867a8cc71f0459366d23a87a24c610d4163e20b1f43d169906f45a35662249b04d99d4afd2b45bc3d873b))))
(br 89
(br 70
(br 81
(k 5 7 0x7129c446a29292520e92c8d9e7f899a866312386a6a4f1ce1f09)
(br 130
(k 6 9 0x15b0f116286872866f4c93b1024ca2c449729d2873f286458b94ec3cf72b1fe22d1510ea1d4437d2e3e50c3b8f69d22e1ecb)
(k 7 12 0x44972cb24656656990b93d8b9107869c49ea1a894c88924437aa55a41cff434445358f9ff3f1fe8b65a1c7f916568aba86992567b88839a647b22dfa1294c93b445294d67e2647184a1c4c89995a2c4c9729185ca12eda59ee0e0f70721b1f3fd0f10d41cff4390f4bcfc67a2d9695)))
(br 76
(br 126
(k 6 10 0x37c5c47d074e91619c5463e8722e2f3306725c6f449054086741d1610fa8d0c1da949c6c621a71494b9a8c1c4f4948ba88a5482ae63e67438ff22282c7c276870f0ceabafcf72b)
(k 7 11 0x9d2b42fe2e4465690bb45697e405094447b4aa568ba431d1234451222d7e22cde45ca9a870f24a8ea1b1f11f33a1250e7e49487c36a32326e3a47f9db0727e87aa3114a83892a56ca55192cad0e9b0674092b3a495c1c86a3acb458569237497c3b60e1a46d88a54808ad8e8889db07869c50ea9))
(br 82
(k 7 10 0x26a9d2fca68a6d461a2e5da8738c1c43512439362468399d52a326a20e5461e2a62b4d2750d9587b13586a248a867404338ab5186a1e46e91174eca19599da1e3e3a47497245d1267033a8d1274a745491274a2e6621c33aa421cbf38a2423e6743ae421c7b87ba656fd)
(k 7 10 0x4152343d2acb10242512a322241dda04ed260eed1074a85fc1d3a19c9d2470951cd502710434e288843646959c5da8783996a912a0ba76a5441ccea94384ed4b33c7c9dc3c2252a27a98a4a6751ccd02fd))))
(br 84
(br 141
(br 126
(k 7 11 0x535333d0994a90f2910e2f96e4c50210e631cc398cea346a24958ab234ce26b1f2fe6625f631dd1721a8b9fd462622fcbd87150e24f68228c51a366a0e287156952fc3ba2ea39489510eb976c1c5f89aba4bf9983fba5861dd17131a98ee434b98b9fd46a508d4f52a1dc7f0719aa1d724742fc31a8d124acd66221c1d53b339353fa8e1acf)
(br 134
(k 7 11 0x2fc65b3c4388d16eb144a62679595b4891333133ce75304451a4ca545b9964cac4fe12a9907f4cac5364553d15a26431ab61e67d450f2315a4c962444544fea509b5894b3574b0c22e6d19e634388f9da4c523a8c3c2b90ecf3981b5627694b0f3b89ac7cbf2ae3b5411124a8e335a9a2ecf3384687752941449415894d8a9db6d131a99234c4cf3194d4ecee4c5378bd447488121ea538cd4fea3)
(k 7 11 0x4bce947d1715a74cfc98bfc2554d2b6524f4a330c52ba66b0702eab50e2b4a1936a38b8719aa424853f7fa571d0b6946ad27a9526ab983bb414674c554a0fb15485620bf2868756a64439463fd2a8d9482267a254a346d4448ca5226ba112b12fe9a4ae7b43888994aca1c5c43aa229511a1cfe3af5)))
(br 145
(br 132
(k 6 10 0x56bd4ed11d808ad535ea22b4d74cfc6596e2e4a12544a9c60e74cd42c59628cb11624c91f43d2e0e0ee4da8cad32cb72665e28f4d265d30d)
(k 7 10 0x41cf50992b50e74c34869013b64241c8bc049ac36961da8a8ed32ce986db45b996435d335b199c809d2568ad4042b50e07139a1d2b07769010e2cb4ae3a22274c7c65b3c3a50f0f86d444bd36254a8a7a1db0d9787ac468687568a19fd6e12a3d5627f6589ec4426d6252c5421d6221c9b52838a1c7f4cc35d33f))
(br 149
(k 7 12 0x47e7e8ac449885599e2afd11a255321988893d76a54b91c50f070a8bd6223a4cb868a532d4b43c677ed4c29443957113b60e0b1a8a7b1115aed8784391f55c1dfb430b13f91131832e7a74c443b87143c1caa2227e98c12a56bd6221da95839fa871114aaacce0bf33bf4528a588ba4cb27a748e955c1d173312f5688a9217f99dfa7487726c2f899252719091174a2c40a6a768713a476ab6925ca1e0ec3)
(br 153
(k 7 11 0x8ac3ce91015b996889d233ca51125289567a2dfb1f07f2ce87186778488899e7107d88ba51707115889fe83813dfb113fc61c1d1721222748cb197010a1a1cb188bd44462ae98788eb2ce9156474f5399431d2b731c463e223290e94492a294a692a8d3f8712b50e29a56c453d23517152522562aed83cfc80822546f588931222f556889294cf0ce8b7e88b0ed38932731114d4ed84a8e0f17)
(k 7 11 0x2563a639fc3c3f50d3fd0f3188f9fe6751886cbc4be2a67bf49f9170f0e9458e99f886a2b2f4d62e94c1d873b22e010f3131cfe3b0f13f31c7e8643c3d6221ea98c3e3b3f22f533987713b18e3e8723e0715366a8bd2e1e47d1727c2546eb)))))
(br 134
(br 145
(br 91
(k 6 9 0x8112ab1056a550225563090a54892ae914a5387151a224a8e91467527e294a31475b28d34ee205112c4c68910151844a6c809fd2a99)
(k 7 10 0x65ac43b94ae926421d1a28d1209b38912a57487f28c46b2d62112a30a32b6122b51144888a24ad4c9fd02196b12b28e9da21e871da7f4da6446e3a2e48da0e997685cc7e228d4ad444a887254e212a812c5962c4494679c50309067ad8c64d833e12810eea538a2452ae5461fc3ea6c31a544049fa9f5138a95d335))
(br 97
(k 7 10 0x74a4b3f1fa9a838b3c7f40c5c7e88980951388ad102769c4569015ba2438a029945c3c978ad3f61e4fccf0e2449325cc3e0f2b0b74490e264a5748fd2b4031b3d46719a95b5ba25023a414ae93f9365bcfc519d22357238852ae5fa5bcbc58b3cef1b)
(br 81
(k 7 11 0x83a04132951fa9ca262e24ab70eea9cd61e1394d6c71126a4684e66a88d8cc6818fbac5596e475354451a26ca8c44b74c8424fe5bd4c388ff1712f43e624262a4553107d8fa1e3fd6d121643ec244d612b6a259e63408891c4fd136224feb1071448fd1fd72a50a55b55b44adcef1b)
(k 7 12 0x107172cb088a2502fd3a447dfaa8a648a9fa1d3358f97e2749aa549967c6c65a622a29ad644cdb45b5322c56e8911a4c89976cc44089565932cf8d826ea27ec5dd60fd97996aba1f2b22eeb13274972264978994abb662162e926446932fd4b83d60a88d44a0a22fd1d33512a58add12204cb67c6cc753))))
(br 139
(br 74
(br 81
(k 6 9 0x9abb4e23f8897ea0422467d0ce241c892e5faab109568cf1fe0e475292c28da13351eb1144a34a1907a89364cdfa4741fe62ed84a3699)
(k 7 12 0x3b5327f07f4ca6c958eda188d10248d114d51a2c633e6749769c60e4a4ed22413cbf95a867b06799bac8d88199b3dfa1ea27e8daa32392a34a1c7495a0eed1da267517593367bf5327308d95a465768676911125918f588a34206871d262ed4c83dc4499cbd1b23a222997aa0a1eddb43568999eb114d44bcce99a37150ceeb266a1b3dfa63))
(k 7 12 0x26467c6c24b518d899294cf7ed4c284897e95a3d433dea80bf53333056cbc9ac1c9e2b456912993f8fd67b0c83882a8d07a48a72848e9da839c662038d6e6a3b5359ca86a320a1c5db078081c587070fa4688397e714ea8c999291d3b414725619fc61a0a21e82a1331495468d5688928430d4a244a330d5b49286294cf61821c71a893aeb19f1b51c945299e83856d46890ff0799c05fa81))
(br 144
(br 69
(k 7 11 0x889da4c5074cbf43a66a3d56e264bf33c4c5322559e677ec6c19dfa414fd132ff659351eab70993b6624b94a47d9efd8dd4c4056e0f652cce83bf65625e50bf42256e3893274a6e36c30718390112980c1d6e29219d124cc445bbfc4094a504cf4cc1c225325299e4b97319f7733907294cfb1c6dfb33)
(k 7 11 0x26cb720a7fa0e20f4308aaaec6fd958b719e83bf4558c65bcfe66474ed4d49b23ab79199c83883d0d564d91f41c4ce0ecf7e9235ba74919233b532162f52bb112231d13633cc7053b6869a898a0ea30ff4467a8e9da635b876cc44a5414cc1c518ee2253d31b3dfb1b))
(br 49
(k 7 12 0x749fa9fc1432c7b50cbf3aea213d7ad0e7f1115a658cb949323f5d30f1113fd0f979968b0a1c7c456c699bf6224d5153f4a1cfe0a4cc4be3a88cfdfe671fe3b42c5eb1123a76bfea20674499ecb3a66a0ce892e4878894c5fe58c98d4e3eab0ce98a65fa25276c147e8accfe0b1f2630f0cb82b3e871b)
(k 7 11 0x266a27f0fe1fd329b1364688d8290e1125cc44444ed839c42062a26b0f1353b61f07a1898ca4e920eb933bf55608d83ca426e7b112224451b2513d4d95f50d1b0509b889ff1d14348d079e90541e62ed0a9bfe36878671db438395175bf53273)))))))))
(br 103
(br 101
(br 119
(k 7 10 0x445328f0c34cd1e7f23a49e1a9588ec26668b127a188ec266611d9fc0410e7f0d91a5c8f92782a2207da0a6a8ec266612733c043a9025893b0d91a8c358449cd0e5891d49444cf5462b31d040cf5125ccd45c93d4ac449e9524d51144a8dfa135a99cc4bd3d4bc8c1d4b1204959e854ac49927a8132a8e1b1b)
(br 84
(k 7 11 0xba5192a22c5d1d4959ec4420f614a845a8e028d1564253f80ac405d9aa433187a121233891aa31173f486031d27e8d93d4743cd1631883c54e73546883a1e27a99c3c8aa67074583ecf420513318dcd5461a44a6028190bf44c859a3a8d0e6994a83acd49aa048fa4eeb081266121d48d33c8c468ea11a3acd6a62043aa7b1145c6d460b71b12a7329c19cfaa324e1dd2b8da3d630d)
(br 89
(k 7 11 0x2749925505046c1c2560efd99905222691054ea048d20286a664e8b04ed17274d64250c089a19ee224d4fd4099c4c91a8b4a846a2c254ce24a7a9cd3b4382c3c3b5123f60e1c64610776a1a31cd49ea1b2709aa533383a4e1359d99e1efd4093222d1aa3)
(br 134
(k 7 11 0x12723493c1449e22829da494fd2cd24478c3256f34b8f35388730cf34e8eb0fa9ec6d473910e07183a7b3551c24478a33f819d5653946594692ab11232352e1e646a5cab4aae4439624a94621cb1254a3468619468b0e651a564e99)
(k 7 11 0x10110794a8498a028914210579a84f63b50240533271013d5022667993346d468144bf479a363cd1b829230b99ed0e1e8384fc88ccd2e519171f41c2e92522cd24092522cc60c68151c6dfa12e7590544516f31d605599c7fa1c6e0a8798e5695)))))
(br 121
(br 134
(br 84
(k 6 13 0x2cca34ac5441033551d374ed2f25a249bafd471b08f4dd625f891c2431c6d46eb0456b27d29d0e47d2f46d462352a8b)
(k 7 12 0x2c4992fc8da5645a24589232963a2568123e95aa2a525646ea34782a34404e20d65197f392c829ce2872464f636a32fe1212e3d91675cfc1c5024a895147b6c15171b1024148da8d1a28cb322d4b3909c96f22ce31b40c251224a7b13e752942bd664aa357335242222266b28b044a066a22d3f88bae3e27e8122e5e27b5917e990d64a89f5fae45185cc452a444a545a2636fd))
(br 128
(k 7 11 0xfd0a32fe3f3911a47d0740ca427b2740c243dae428c4be12eb09546a2e6a26b2f1171f7e89da8ceb22d3f8eaa49f95e518a32be962971d112fd45c8433a1223a8911b099393b20e7b579070999e91d44c9d16b30a0cf64e4a4b913d40c266a27b3514b9ac1d1a1133b7e8a325453e6a93c242a4899da2c4aa7a5fcfe3b03)
(br 146
(br 89
(k 5 8 0x1093f44091b071173f21252c5ccae0b27252a189eae49ed7d434693d4fdfa13240cf64f03)
(k 7 11 0x9924ea11723f5323ad1b1328b95a5424f054465620e82ce4204fa2fd0748ca4388a59ed43090759d488974f6b99aa7c4fa1249d3a23c5087ea1cfa2757e81618469fa41cfe93a741f4a19aa4f0946d4610523573352871125241d3a0b64e9f67a813d8a3414a71329509aa3a82cf64ea104d612819e8fd949f51703))
(k 7 10 0x12b0bf254a92530395c742a49595857a560e4aca69c47f1159a91b46a560a0f73f0f65197f1b22dfb4903d9325f29e0629d6641457c0d0913782c9c40cf628c27e5705459fd422650726b111273491144c1445bf52b3d04aa5caf95a121ed3311b3d818444f69f2cdfa12b4b9ec4448da3e1767b353da7c27b2b57ace0ab9))))
(br 117
(br 126
(k 7 11 0x4950124b1b1471f13d2fe36b920222e7e2c6a30aba1cfe3e4a45ccd43ea8c4a4e622c730eaa39acc636a911b3982736340cd49cc4440935445164ec9c4c889505025294749e231b51c343d5050f599a54c6044692f599a54e6494564b30d2a48699489132505492a6a5ca502f551c5c3a91224e8b4fe02147179284a97e5349d51c9e1b03)
(br 81
(k 7 12 0x12511f48e73010a110976a2662928954944aa9292a23277ac5c46d3927249613354093710b351da9ace51144892a3709084a05058d88ba0672892b29c93244445ce513273888dc244f4f540ce4991054d5179ca251b0d23a8092313b278689d2970950c3893b2792c0c84881c76622c68b07191c260249c112348ca57458a0a6a76d4ce60fa4acf454d834f6b68931c6e1aa9)
(k 7 10 0x12324e11b292e53a84c0c5484f53f352a6120c72b8288d1624a98c2fce6a92468f86c6c958f58ba06254b12fe1a9909f5c886bd52a2e476a54f54348692a43495448972ac3da549f5ccd4c645d2b40c24f038292b0d3885591647cf422e062c49591c355311)))
(br 97
(br 141
(br 134
(k 7 10 0x8489ecd4faa32fc1fd462b2594251eb11273f57e992a2a3853a485f9468b9b83fa3c8b0c63fac426a8eb60ee45c142988dada8ce2890972fc873bae49e9125c9621328b5f91510258a229bcf49ed6cbf0ed294e29b86718c8bada2546a9)
(k 7 12 0x54d5b5197f250bf928fd9089491249d430595a2c2064a285310a3408a35889d17e46ca4e22fca32c53d14658ca5432510e4bae66a2524a5024cc949eae5fb0314640e6241c9710776a2ca3508873b483bf572a9))
(br 129
(k 7 13 0x9d38c3445c0422516ef27a5c851a5645cf5de0f73f24e8b86c4428c719a88b54c1c829294094a07d519224a5428b14617e7194a7423d3ab920e4fd5b52d7f099a88b09d22d1e27a5fc25475b1164ecae4e1324ea128f13345a8ddf250b9405321327b9f8b30fa811330d166b94e8409293893325032c9eb62a4999ec3428d025485917f4b4cc0516fd)
(k 7 12 0x45c3413325458809ea8b7e8812724d51654c04328817abf5471721a1eb172a43d6728b518525ea8127a45aa4b90999eacdfb0f08b87c1c14244a8e124c4fd094a8c997ebd62e116f52a4b38781c4a951aac24a719a9fa54a2e0f330b6264d649493c34a9296ef51c8c8790d1235052959c3e4a2cca91fc9721e43e4e4fdde8b888a911a4f55226aa89c4a987a2e0f2b)))
(br 89
(br 129
(k 7 10 0x11d3bd0107b22e4e26a719dc341ee861ac8b242409ee4e22dde2749a91a77a2c77a4f0951c944764a49e1a4355224e44a7a8b77c44252a4a12814e884973354688d116a986c1c9f840a8c496d73f3585b1ac2648135a8e764f480a4b6b16b52d3b3588121ce2a32964a677074589eae48904ecd57214687cd5128d2644f4899aa0a41c2dcf65281444f6fd)
(k 7 10 0x3bd1115f07081236022a60e928988ed4950d40952679d877a049924eaf09cbb5024c94b46c24d6a3038d052987844a54712a4435528b10d38abe22234a910e359565484ec149512a3ea34388ed4aaa5170f12a8287b46abe0f2b))
(br 85
(br 81
(k 7 10 0x8177904b254c348b8811c41c4a64f6b6a98690d3f511779f44c83e8bd524a4992a60e952864f418dfb3154a2e1164144be135b8b9c4950e618eae1d4951c682a98689ad5c4467afd26a4467a55c90a5e97a0c35de89)
(k 7 11 0x10d20a588b1869f47781c4ef359627386a2427a73778838999ebf6421330d13efd358234e69f82ae48e9da24a10a38a5caf95d0e0a3b61a19c22d525ccf499a8642916897e8ef2247ecf4908e298c1c1df3d7e899224444f6428a94ccf61a83dcc8e9da2160a50477a249091177cf5fa45d3183d0ce695))
(br 81
(br 141
(br 134
(br 84
(k 7 10 0x27b6b7794c1c495ab8719d9519bdcc1d67a204a52c5135b0a3c0cb59511636391bbca614a8f0ea7d102588ea52a26b65b0fa329354c53b8389511a3a9623f502889f67a2557e3b1120ea7d2544094a89a0881294ca294ed8a8ed1d4204cb3d2254e8b)
(k 7 12 0xef1c41f67a8397e690bf4e45ed639e97f599a87d5660a59042cf4bf9a9db090fa29c92a6a7d318ac9651a42484a9c9e9f5deb109ec44ed4aa6411a7ea9c9894a8f833a2f3522f41849c50222e711fc8d1314091a634a93529c479355398c9a8b27f458b1aa6abcf4a4831cbe822067b5b05b12c29e92a098eb64c51d4267a7509ac251dba89ac24abc767b5110252a2dde89))
(k 7 11 0x4d44d5db07089829fa414b6bf60f4907e9f484c1d52474254d2fd9096d81cf42549a8a78baa4388a19752b038e91741dda4d4a53b42a7354094aa914a40c0c94a3a224a99a9da957ecc438a0a7e831ac471848fd9087eafc236624a4b1266db078b9490593eca45f87183c245fd0c4a60e4cbf428456cfa819e97f2781c9498a4a5b444c767a4752510244cf61213295081296624d5119ea25faef))
(k 7 11 0x2547318c41c994a8714489521a899388909aa05133b7e9ac508713f5127b2521c4fd868349fc81929252d89ac341f503253da741ed238684ce6a2844f5027d2fe4f5b1de1f4bf9ad2e4b090478fa389132786a228384851144cf44c935204a544cc44464f0d13516e4e909311f65252d3b8ec05fa4a50929c4d5099e9f493afc778d21099aa7502a127a7792a5fa664a8b))
(k 7 13 0x3a94a4f49ea57052fd02254bf23a9dbbd328f25651e1a21b4713d8490d54912859a8991329512a1392cd6e4a0e24aa261b0510242932bf9384ccf5df1b27a17f279284f5521ed133549e1a4950d152479333d77c444f52110938afe6b070828995f9c64a11e3e9524ccf4bf868496529ea652a4a441e528120e47aa452e424a9595ad7e9980921255052fd12fd))))))))
(br 101
(br 119
(br 88
(k 7 12 0x24648c638aa3c043adc36469b074c3499bd64618e2a1ea3d50d21a3f234dc3c2366391886c6c43ca23a90d361b4535361653b15224246a92466d4dc3ca6a2a84ccd867f11f849ea2749ac24a08e92130d9a844bd622495ff1b8a90f0449d23ed8cce8d8693a53b1514d2c8439a6b20eb4d548752b23e94487748774cc343e94d44bd646a3)
(br 128
(k 7 11 0xf547d094341569d9ca1244859224b9097224ce25e7e2667145ba51b3527e09945acc5c54743133239382e53a549468d27a30d467509d5c912870fe48d2e4592351a66671d04bacc9088940d0e4e13a44acc98d0e1f05)
(k 7 10 0x42491a860e7434a9470f0637493d40a3a4853d88bf4a9a861414bc9c1be870f5986727b0951c1487a1a28cb304ca8e1f238e84693d4cace0a26a2e49925448d32a38ec3c564b730e3b0999a7422556424a93a83fb0c2a4fe5bc8c47ca355c6e2209d2228b44b0e0a2a49d12e3f93527b1114674d3505338e94e8559cc5598c9aa22a38da251b15)))
(br 89
(br 118
(k 5 7 0x4b85cc7d57351338fbf49f94610e4ea7f1f758489331f3fd168d)
(br 83
(k 5 8 0x1fb1f0d23f49740c3c47d3f0d637c3d2e0d643c7c37c3dd65190f3fd168d)
(k 7 11 0x2042e4e99fa349f90d4fe4e99105474fd4093212f0f23b3f4688d8a80e31d3f5029713f8ea644152e1ac4452e879fa363e8913b3cd2940849d130513d8f89997c4d4e27e99e1e20a869c42263efd4ba055625690c74404be48e1e11705102978fc9d3220a414b71f1ac2962cd65231125ccd4d67f9dc5c90d8991f8290521f297497d1a9d)))
(br 84
(br 88
(k 7 10 0x5743ea124ec39aad2b3d26a848a726e7f012128da560ee33a6c9da9a799fe7ee910a5949495711535120ab88a537d2220fe9b9fd34fa41d1524e1ce1e75c44948738da4653cfd1af511309b9fc8cfe44c4db0c33c8e1e41c3b8fe1451f235189ea3e7330c23cce23d46534f51eb3d3fc8c1cd564d5361fd470707f11ea39d94111e8fcd55628c48e7e7f0b23ea3e9b158d84ace6a726c1473b8da3dd70d)
(k 7 12 0x25e7f1d44c22c979aba447e3a1dc87a3e979aa8c5b93f22c8ec4ca3408e94688fa470d24248cf326e7f1d4c869146749d42ea267492ab7031a54e910d31a8e363a49528d16111619e6e99fa362a7f07fb0d46748fd44c404fd9aa8d0212e1cd569513f7a91546e6ae911f3195333a8d1a890630ff3f87a3675889bac89a04749d51608b31a548d916e92a611335318eb45a8d1aa7))
(br 134
(br 88
(k 7 12 0x55c548993f919fcac8fa26a7d09b2ad2b598aa0e2ac8f2dc8fa6cce26d0712b1322ac30e912a4dd649ea667f233fc6c4d54e564b789986254264fe8f29c9b91c3c3b50710f4d8a8a6b0f3fc8ceea314e478a7099424c68f21e3cd238fa6d2aeb)
(br 118
(k 7 10 0x21d3910f0910e8991341d868b25475a7a839275688daacc320ea311f51bae7249c2b6367f27e93aae12810874687592e3fa352ab906b21c958d846e631348cfe27e83d4c0ff2798c4d160d68d0d69187f47e27274b92311e5bc4dd647c98a0e919fd4699)
(k 7 10 0x3cd16b716e9913920a9995851cd4519330583845add5a818fa747a88d489391d6ad1311d63ed24d22de133d40a9c82845ba48792e4eae51a26c8992f43c3fcfe46774c8a3264879054be261470926646774f50301)))
(br 144
(k 7 12 0x1029dc7dfa4c88f99d6e890a1c3e7e224978d844c6d6ea70711fe25c8941e3efd4088ec4cf35ba7447cff44844c6d135b932ed0f5918b71662a4f4ed4489b83ac41fc34a6d12112818086927e4d60e814e8fd4f49b04dcc5fe891130176840a9c409d29d0814e9da47c82a749ea62ed2888ea75053b602895b83d60a41d6e9d23b0105bbfe6280bb5328b)
(k 7 13 0x8e87321e3ad0f3cc879ce3e9b4681cd2f1f55a248284d61f3320a525297ec7d029d1021fa814b9050e7118787f22cf346a9c25c8b4f6521fc8ba484b91b9eca549448975c83991f4bca423a88cfe868911f39ae5564fd0711f4dbac8b1fd32ed10708d55936678d89b14e449ce1e41c74c544da24fe18c8d29c82a2287a6dd6b1))))))
(br 97
(br 118
(br 134
(k 7 10 0x48c1532b83cfc22444afd169c8a90f61126b45c4e5e44d2b1128b88c9c54893a2e262b4a34ae7226c20289459ae5e48e0f0f0b2388812c612164714d828c8784a055a116b703fc4cee45c9c4dd133f8a32c445c16b6674488f21ca31fd72162439472f43c28d125c88738887569fd531b)
(k 7 11 0x4adff3113d2fd6f13222525faa11125b9fb012265196e83a2212efd14645c4c4d917075081fe56fd28d722929ea2c3f897c544397e44e2a88c1d172b568b7247073f602a90710a95fcce0e41d2e087a191383ccc44d4956972809ae1eb3))
(br 88
(br 119
(k 7 8 0x6b23c95a468aa6c4d96e47c0c2068913a545324ce13254785454a8f13b86a9a81a6dd27f28e998f543449e1b09ad9512749b5292508984cbc4e8a129a8984cce2a224ad844c36a24e9aca8886d442ca74fe1d30d0e9a893b15ada6e46a3)
(br 84
(k 7 9 0x7d42497a125b9e70109fc2484a3512405364fd1b3eba453495c451222ae925711468e9236a33ebd493a364381fe36a33e825c87a8e9b1b1d2799465b10f51aad123a487a8c51cdc7f0de3fd6c48dd279c05370d)
(k 7 12 0x1564790751c9446bd44e42cc6c8dc251e11e5196f392371144913137232473f12356c809fcce26d5b0b6558aba6c4e13272b656e6a51d1a04d47d6d3651c33d6d6e2945f44cff1b3bc340b789a267a0db3f15b8dcf5d22dc1f67b1b2930909d508fa8111b5196e3a43e9d329405366d928849d3350a323d5b8d89774c9c3a69223eb69b1124dadc3f83b8c71b47d1c91c061b03)))
(br 128
(br 69
(br 153
(k 6 9 0xfd0a57ed04928b341dfb29117ad8f307f54bf41dd1ae98a8a509d51a7a0d74f7ea0474a360f3514a448895b9322664a29f157989797e98a647797e3faa5fb1d)
(k 7 11 0x1fc749fb15074d6d1e5f8235d315294fe3f45994ae977c9c434d69c9fa3f62a83c3c4bd0787886cbc86ba64f1308f1fe2a15c8a9666b09b8a9fe4ef31d2a08e99a8994a456d4b94a12234a574cd64a24f411d24094b3520e5f90787ca5fa29693a644867693a96fd13644bce3b03))
(br 78
(k 6 13 0x41c2fd3d4d573252644497e43c449fc3587ea86f52261e3f86b1fd7ea38b88916e83afe06811fa5b88ec8cab4c844a9444c542e499359372351bbc7e9e643cf625c879ed32b3)
(br 132
(k 6 10 0x9aa04992064f4891fc4d8839c489519ae6a8d14640de6136e914625d0374a247f089519ad1a48d330d22e778a5c3646434146892fd03172cde64cd4b48cadbce071d)
(br 168
(k 7 10 0x28d0723af33a446a3a11e7ec3c1ed327f11a295fa23c7f2fe3aa340c5c1326b87acc4c84cba64e264b709943bf61e22ea54749e89b8ec8d46ef1023bd4a89877ba6464ed2511a4c89714b3b89b779fd4ae99393b48e1f0d)
(k 6 10 0x59886a2e77a8eb72743c4c8991234c8a344c5d0228d52265de43d674b0ef74a0a41d0f1021533552c5cef40dfa3f4f312740d4a1373591ba61a26c415d25b0ef518b33d8a52ccef4d99d1363)))))
(br 78
(br 153
(k 7 11 0x2e51308d1e647947355c86b4cc943f55a21e5f8fea37a8ad3f410735a8d7e28d5b2581a043fcb74c883bf54212983bf42de271d568a12528eab441d02529f44d60ebf14a4cc864a4bd07292204a526642fd7aa2c458d65fa0e5689910719d025c9252e533212fdfab30b61253d5328f2dcd6172449ad464951d0a57e9ea6915b0911d295468900db09a6ab64a7aa6516ef)
(k 7 11 0x8395a5f947250fe51bd43f5423f5ea4947ebd47e9eb594d62e8b0b74c8a341cb710283bf54216f0520efd5685fadc50cd45b8d24c9b41ecb728d4256850add7e8192c0c3fe2640c92c3cd607b92cd46f286ff82883a2d7eb30a37e95a0ad43bf45fa8c7f8b8a49f4ad1098695a910d225281252697ea842dd5a89458f3102fd59847bf4b712b82ab44492f89a8ddf15))
(br 68
(k 7 10 0x95c44435468290d5fc6c52874a3474946a554879c14bf3a5663a5110b71fdd2a512b2b9174aeb63a4ff054593425d1a3f96e15a7f458b714a88ba5525f11b3b83bade82236774ad525987f0a33a54aa921ab745c4c82889a66672668b425460ce84a8c8b5b8a310521cce415172b88851916a54444f54d4fd1689c15d2ef)
(k 7 10 0x22ea57488d56a2c56847a2dd2ef0a38497e25ca37a851ca477c255a81052c6c1a5469b7a8458f59da56fd3cc295462fc9ba8dea89c6cfa079a2cfa4da9422cfa4dc45d21172b1de8992b44e527508d97d16811168da355aa9))))))
(br 95
(br 117
(br 88
(k 5 7 0x93a7c4251b4291b1eb1147aa48690d3d493c053eb70f34a907444f35488fbce1a436069b)
(br 118
(k 6 8 0x23f072e483847e0e8b9faa450d1114a4cbf63e4a421e931f83acc8884a9729f2cdfa2265ca7c44d1639aa4529114cace0f2b0a393822e27278891f27695aa60e08951c9c24f4d45c4d6f0d)
(br 78
(k 6 12 0x12512594a125cc1c84a025cbce6a71172fd24a8687eacd1240d0d5ca9459892acd034364e40c8ea4ab3435fa9910992a0228cf344e1a4744751733040c063a2548b1168192ca606b7)
(k 7 9 0x4248894afd1132e6223cca320e799fab352c3489a1a524599e644e830d52c54495321d42a4ea40ade7a3cc79cd4849324fde7038e8246529f09b2068b8eaa454a948e89fc7606997e9354745bc4c5990520444a949935c9c929fa26420489a8a7ea579c7e1b01))))
(br 89
(k 6 10 0xa508ec9c8e88bacbf606991363f5163f6022a23f55f151d279a3a40dfb0152a24488f31e64264aa3408a301ae029b51a2445512e95287e9ac37841e666f7ea2d329d20e2a626ed)
(br 121
(k 7 11 0x43602af115588132954494b1f0255133f2961ab10b758895a1ab15493f158d9214943fa0e44ca4839120da7f52c06069b09b838839fa9d4f840a745491b1ad031515246e1a81a256e2072547c54c544d435add0254c054aa3)
(br 129
(k 7 9 0x26b070811ae4aa512149532494fd2de3a8b1324d874a2d6e2dd1228c9b3f44953b45936b783ca41b64a26ae92dc5ba244a89592c1e7ab1107409321fa8e8b99aa754a41c47512b724a83a048e931475fa994587ea3a9920eb109aba4da474fd54a953701)
(k 6 9 0xa58aa02116b74e9da4044f94a24e7f3dbb62e14a7f2a4454fe4e8849ec8b44ade1a13252bf47e94b3514b0d13221ab727e0e434749729f52a748688110d3fa2ea9528814fc5636a3)))))
(br 85
(br 118
(k 7 10 0x41c105b19cc7b19dfb0f038a8d3383a624364e1cca19ec2a612a38fbac4ce224455245e864464f1311f49e26518871ac95bf447cea4351735c9c12e6b46947354f88749cfd0e65191f31a242bcc621f131cd1a4c5fa6b4a88723c869fe1dc7387a3ea3089519d5531b)
(k 7 10 0x51a94fd27e7591b226eb86c44216367984a9667b7e818e1a77c6d47352264fde71d12e51a26798399467d50c958dc14469d64cd0f20aeb5981cc46a5e7b1b77a9c3a61a0b34b95f3513e59bf4a97990528282c344692782cd5d701))
(br 89
(br 118
(k 6 8 0x4d444cf611b1f75a57111324f8f6438875492b0e6414e2eb1ed1b07026512a38f90520aeb10e20a673dc3e56fd)
(k 7 11 0x7b067889e6445fa24688c3ca33d9d69903be1a7e99d46a50a3828f33f47b075bf63ea3528771fa75a24879467b4c90724ae91fa838eb798f71f46a7410aeb52835cf47b0f6fd2065791f75bcc40d239eba51aa714e4e89e9ed1d20b070579ec6b9aba4938972be3a13e6b0d6973ac3a4f6af9abcd1a234fd1253cd1a779fa6b12782bad3205b3b8d6154f70307799d124ea8c82bad4b01))
(br 81
(k 7 10 0xf68d9d67507f3be4682a749381d64f0d2622a60e1d6c7358d92713a3acd5d6ed08d9d711869de40c75a7cef4e877c8c7ea2e868fd819eceb809072541ec8fc6c8fbae4f0d76a64544f33aca0c6e1a16d5246ceb27c8dbbc7e9253f53e77ccd3a089799d70d1527799c40cee1fd3e77a760246c46cff0d10d8daa5daa5)
(k 6 9 0x20b358d89fc164e9d8f83593b2709752bf6029f11326b0d27afd41482a9c1ee6a49e0b0110583895c6c82a27074c9132273347843637133dbb53eeb)))))))))
(br 92
(br 118
(br 89
(br 81
(k 6 12 0x24b191f2fd2c432c8fbae6a4cdfa9f106415254c8659d699c64fd4f90549487bad6e9d133266fd4f88fa1e7b5ba54113493e49dc64a9098a66969ad12418f6b7899192a64620d2d13b41c7dd6a5)
(br 87
(k 4 6 0x92a36267b092a36264360a3f52a99)
(br 93
(k 7 10 0x4e8aa8d163191624aa0a25646464959ee1f1114a3d925465321dc99871a884ac8e128787899a1dfe2749514a4aa0a8767c1c0ce9520e33a1e663fc4ec3e56fd04452b334ad9e4fc4392acf9189924c8d0da48a1dfecb)
(k 7 11 0x294254cefd2dc958934ec2dcac4d60a7b8380b67b2726795c15fa2661ee4b135ba749a896c962620efd27e87a360a3f4b74a90520a26b0538c1c41c83c960afd22627e3ecb24a20b258792589add3a2dd52eb12b3ae4a4963244c44d0538cec44d0538cac58a0a414e2eb8393b21e4a91f0cf0f82caceb7e905464998954163efd2664ccde919331be2644c4d4fd5667e8725a9fa55058fa359697))))
(br 84
(br 117
(k 7 10 0x27c934d48ca1aa5041afd4afd08ba36222fe6a2fd4a26aab256934aa3c1d43aa5526ad2661c66a27f333b85fcd486a6a753992f0f24452b2744d26b70ab9e87913b5061b1b24697c24ea11f869e51b5288bc244a89f3ac6e6aa3)
(br 93
(k 6 8 0x439d45f90f3510d4991b43a9421e365292b26a95c6d2afd0954690e2469592b439d441e56146469549ab425461a373583886a6a75256462328dc5c8dc354aa3)
(k 7 10 0x9f2944352d52cec4a90726a9f3a88fc354b1b21a898972b4fd2dc9aa8e76294ad0878794afd95841dfa8728c5696e43546752265b946a58db0c4f52b87895c3e0e4cd4624e99be44cc99c7df31122e96a5707898a309ac3d1f51a5451a9423d2acf0955b883cd44d63f0d519d636ab)))
(br 124
(br 93
(br 74
(k 6 9 0x4990f0712b8892365887838a515a87a19fc41c56a0f232972bba91141cda2473d4b53515e839ff252aa3413b338384ecae1e23a96caca5c962efd)
(br 49
(k 6 9 0xa1c5c264919fc943f62e2c60e3f443c1e6a27e9695f2f21c83a2eb192a3424c99978995f8434d497c254675)
(k 7 12 0x26286a3299246a1a323fd1751c9446a7a4cd238c8a595c447fb2c0fe991c54a2671992820d0e8d14638a766b0721e46428c9d21e672583a2e4bcbf09d399868795bf45294346848e7e99c9449cbc8ba1f435683fc5d0f51846ac59624c9aa345693a52a1c56ac44661e294fea38384be672514b95843a5ea599c5c4ec3dfa77)))
(br 117
(br 81
(k 6 10 0x4250d4648c8672761b27075286959894b92a5e2943199c92a764f1321a4d4778cc3c96a5e295fa4b427dfb4b92c5c3a8e231ac684845d4a71969250ea4954a4c9dc51d4b92a7d3b1f)
(k 7 12 0x56a4cb7099c64b7aaa4b1309f8c96e9aac43f53e286ad5590d44d6e9515a979250ad29acb4f95655156a5898ad588558f7112b4cb3f52a971135b9fa45c45d3e5ba54bf047a7e4e2668f5bc4e4a9d12f4947ea562e0999796263256460ea4acbc8cc9626af))
(br 101
(k 6 9 0x11f4ac43c8c9784543ccc8c91b13133469337ea5441e6a568871dc6327cca52c9f0ce8498c33891a3f4b4ce127f3a889a467f20e8fbf52aa3)
(k 7 9 0x4947112a4eadc879432de1213b1f12b09939ec1ecee4f898c1c4ec94fe1947b5bd2c8787fa884953b338ccec1b54a3a92a49c8886d5ba5612267512671923e92c9d2e49ca594b93c955eab1fa929134450727695bf52e44d251563f677071137f8ff999134264e770ff999079d98d46c3))))
(br 79
(br 117
(br 154
(k 6 9 0x12a82b2c46eb20c6cb2dd621270746e0a9116eaf1965b9177e8b7589075f88da0c83a4e0a9d0829753a58e2e58e3e47c1dd56828eb5328e8fd8e364350147e46a3)
(br 134
(k 7 11 0x44ca5a732b47c8b856c9626146ad8d8cb28d3d28e9fab6462549d959171272b2969ec8c95a4b1346d44958a352c6432cf244d054f6362271b12acb4881d4ba319e41b6729ec6d464953b27082a4c9d0f2a3938730c635a8e360eb4d46c1e55a5fc944ec9e26b7)
(k 7 9 0x44488a344f63624622fd22632d1b9388d9cc937e83dc9c49bf52249ca4bf53b0524a1fa458292a4c52541c4960f193f55e2330720afd29649e0a5452789c953a4c5250a59cc6492c9c96a328f94b92bf54717)))
(k 7 10 0x3f50524e7ea54246a70d1337ecd48c90d93c4c4c9fa24e7b89abc436465362620e3641c41d9f359989accc7ea1a2366b3d246951358dc148289293d5160b2786c4d2ecb11f8392707f2750ea68652ae3896ceb359191949ca594b5b87b32c57c4498c964f0d899311fb25075568758c83acf64e0ea83224829e56f0d0c244844a3cfa11cb74e94d2dc713a9194351fb1cd636a3))
(br 74
(br 149
(k 7 11 0x1260eb7e882baccf1fa82944fe9365a7410f89a343fd1f33e36633f556235969719626636a1c3fd5a9720e879cc3b8ce93468870a5a1c44838bfa190f46c58c4507a8a6486a46434416873f20f5149ab48287324e0e7fb2cfe2b4992ac4c556730fe5f9fe87a4dfabb)
(br 139
(k 6 9 0xfd083cd492bf5561267f0ad49a3449bf55eeb0939a8eb3f88f93552e4aeb7ea8c5188321c43c1c879d67b126ad469112629287ba1ab457cbfa1c1cfe15119e3fd2dd72527699a929287b9ac1dfabb)
(k 7 11 0xaf087c4d1a33cc61070757c6c1ec639395b4c56e49e464d4991fc4bc7f9891f1fe0eb78da8c88a0e9a95743c3b95a7f147358daec1fd46147230a3244da4b99f1b3b8bb28c46a5d5a28d23146468fe5bc6e0ecb23633c999291b2373127e48d13a38ad9bc951a41c4b95e559471b4966a19656a5c3f8633ca36a31965689392a764e20e93a4c4c5224ec4c92a4e8da8d6eeb)))
(k 7 10 0x226b710f898588b152c6d86234552370565855c4d05226a575a5c5f893c4d6e48d1b20a9712782bad969d14a14b1913a8d14a7183858919978eb67a75960fe75a1e8d12652c655abb16e16e9d9a8711e51b24e759351fe367d1357596e9d8285bd2c21d44919d69d0fe899d70910f388fe43cadc7c44a632f5bc6cea1257593b5887fa5d4449e2616e93c95d69d054e331f388fe4bd1f5bc6d4aa3))))))
(br 130
(br 93
(br 119
(k 7 11 0x4853227424e124ca567a13a994484ca5c4cbe55b1f07f4c9873b0759e87530e6e21aa1ab4fd8e8519334790c0c6589d24d030997e997212ae968899fc468e51453932275862b4cb49c3c0f70f4692b119e80fe9527532730ad8b85927e338fe954ca4e3f2b)
(br 126
(k 7 10 0x11730c4891251c29e5b1f0a78fcf51a529030f6a1a3e95c5d3af911f9693d5791f5292545c29c9995c7d3ab313a05d8daac7ca4ca53086122443d1195a373d04499c7f0c2449ce571f4c87b033ace5a4ec7e2e95)
(k 7 9 0x13f23f094b55af90ba56a2e24e124aca332cfa41cad2368fafd3723a47e5b214ca5486851c5c9ec24518a3488ab2c4aa7d0a53a4c214aa332cfa7f4a93b3511f56a0e6591730d1122e61a06ad32cee22256c5c40d5b090e64960620c319fc7325711a1a652a2071111f88a0e23e5d1bc8fc46869923e2872587b2d668d)))
(br 78
(br 89
(br 117
(k 4 5 0x1214ac4cc9c93892add4f3d1079283bc964f01)
(k 7 12 0x9ec9c67c0c1de7b519274961e7987ecf40b627c95facf81d6c5784996f3d0afade4b1f878b75191328c4959e80c9de6125879fb3d04f4f6fd92b3e074b14643e7a132af28d0f8087e932971fa5ba8e3f3b07d30cfd13ea311f4c8cf61c864e4d449c9c266765064e92c04cf126848932dd331f87b2c1edd247de64850f6592743c87c7ce229ca3a3e910539eccb9ea3f0f4682652e87c7dfb2b))
(br 79
(k 7 12 0x1facf1f23e64e778f9818b71259ac7e36a30909f31f12624cf6cf93893a568db3d010ba389471f9a8cf2371f7e849e0246e3ea35bbcc6790733e3626af344c4ad1392a4d1b4b93b26b0751b2c939135b844e4ab73f5279e9271e72b1e646dfa23ccb1ecf393c959e44c4853228cf31e6519975392c9e02eb)
(k 7 12 0xa319ec312667b2c6788da5c3f59f037981ee4ef90a1d2cf6ef1f2f340c5b91f52c6d46132b7081c950d7983dc968640dfacf759352dccf12e67bbd96771963bc7ebcd0332ceb498fd1faf31e612b49c9e4a0e6937ebac9290f3ad26cb6788190975a4c84a8d6e95)))
(br 87
(k 7 10 0xf93ac5582da35e6212851269975a547995675877a36ab1262dcb6f310aeb4a8f346c44c87d2c1e4f72b10f37bad1ab353cf459824e56f309379a7c49de616d2524b3d95acd1a1fa214c71b40c9ea864f5faeb049c95d6f34ab3c2de1a59893acc86a4295798b31214c8f32dd4392a55d701)
(br 81
(k 7 13 0x12d77ab48d91b3bcfa24b0d24ef910993bbd5a24e973ad0d10993be493bbe7ab114b425f23e56e27a4264af99392d4f44ca1296a242acee2eb4144a5aa512d4f54944917529097cab5de484f97981df0944a541f30977ab5962545290944a7e371f16e242eb4f966778ef2dc779e44949975cb52b01)
(br 75
(br 128
(k 5 8 0x498b72546a4ef31de4f90f59b2c87a4249e1aeb)
(k 7 11 0x7b4ae06ef10f21eeb3f50ab30c68687f56886aac3ce4e41dd6b34683f9dead0f93bd5616c8d9fd8640c79c9d0f3ad668d9eac477a4e162951629f8d895c45071122648d53bf566112b3112504aaf908d598fd4f8994488d58cfc4a93e7ec6de62344fab44f89911b0f59a25971f1f230d0319679be4ef0937992565a7d1a3cd0330c9f528a1c948db2c09a98e366192bac92c0c92bcd2acf))
(k 5 6 0x1668d2b427d1a15725156fd4ab3c495661de1a4952b01))))))
(br 126
(br 82
(br 93
(br 78
(k 6 9 0x8720c51bbc24af94750e41c83c84bf9ac0c5186728e6626b033e64a236831de930ef32a8e2e77067998838b986a91de264d64951d7492545c994cd46b3)
(br 141
(k 6 7 0x2552514d4d4da1dc951873530c34235de1863912e613b953651074ad0d8b9354a8328de33c5d5289)
(br 168
(k 7 9 0x99a1c518feef0fe53c434388710ebf3a66b030a321cc29290740d860e23dafc870da194c2a38b9dc4ad5930837cac99d64ce0c2890da4ccc287519d2b311d0ce2a8ff1f4c8339467721c4ce3e8b9fcc295)
(k 7 12 0xbf3a49513b818eb8fa0247c4391f4d52a6107ca663e4ecf98b92f1df2199a248f877c849525e77cee2f01b199c54881a9cc33687f25c4ce068714640d3390855be5264cd0e77098ccd0eb328e4d6661ff334ae3e9530847d669929c525f31726a909f228c4c94633c8566524994a86754ccd124d49ac7c9ac0e032d))))
(br 78
(br 97
(k 5 9 0x3bd0717f2b33c5185fcd607010ca1078da57214b92b4991940506a925616e42b3)
(k 7 12 0xbb9df3319e1328bd643ea2f35092be51da59014966b3351c0c27d2e24c4cd7e2fe6a2fca724c7bacc04cf818436028f9dc8fa669f51bcc29d0621a932dcee549251174993f19f4722f3b0bb3341c853e4cc79c94995f80fe2e771259da6a9f03ecd6064d53f0151bac14e8bd648b93b2664274ccccf818ef47c9dccd4645c37c849ac0451ab29ac7dd6b3))
(k 7 10 0x2acb31d693103598eb55986cf1214d5d61fc9361c044f9d640cf35385340c35a36f3242eb23681952c3678999339fbcc9dc0c8194f868a69e481cb642eb80a5c4951727dd645ca8ccc8bbac4cc6d122644ca4a0566ba7cec4d6a21e4d7171261e4d61ac4f9947b30bcc90a1a23c81a2e7f36952c310d4c86792bae02a3)))
(br 124
(br 78
(k 7 13 0x2dc9321c9911f9ebcc46666485279eb0c264d651bac476661bc96a3a938ba54759e640ceb67903256f353821d7679c7c7990f2b1665dc1e660a8a668787cad072570d61cd4998cf20f3361867c9d4b27b337986193e1469f30e6a5b926257217fccc599864845d3d926cf8181752f8cccc5fc7c9792a5fb3c24d9f17758c345c22e818ee5d498eb287033db3c41c5fc0e6a499fe870ff9ea657725)
(br 93
(k 6 11 0x9317e43a644cc944bea21be7a4f4a79a90726b0392a34338cf11f474cf3349933558af5443bd26618b931514909073fd039687357cf55114645d267fd2c3f87f2a847656933fd1133c7d3295)
(k 7 10 0x16e4fb2cab13215733799969712e2553e55932eb1568b888bad32a30854b84a957336589fa669728de62b459a14a31469575a4c51857cf64a27b033acaf468c33cc9ec0c81a8c1328bcfe4251bac819e6af42a9c184ab4a93509330cba43a14818cb33a55523cd0315685266759e681a552e27a852549792af311742903113174abad5ecf)))
(br 76
(k 7 13 0x207111265d88193e59c748da2e1fe5bc0c74ace3a6d166758bb3acb32f96f214e8b340cbba2994275e628cbb12e2fcda67a760620674a7567252024e99e28c9d0f70133c519d667c460608fc4636a319eab30dde4cc99caceb146406431d1034ae7a4aca33ae3e67c4566851d68d9032ce0208988b3d5e45d2b1de4c4b395c7c1672b46c90a56eb8fc457695)
(br 136
(k 7 11 0x12eb327a3e90a4a9495153f5462eeb1353e8eb8ba2430dde5492f1668d8b340cf34b95e2ac57bcdd73d46a9c4bc449d614e559ac879ecd51a0875988d2add73d13544c5d2abb1522cceb1d699aacc32e82253d2eccc1765d44c5d2acf)
(br 142
(k 7 11 0x67c0c67c8433e06799969f2a44fe6632d0307b9fbce0335126678cb25ccf4fc9432cab266a3778cf54a14498f38f8a325caf0f65b9270380844a4d7622ebb3cc2ed270367a542ee663be362ed0181861c0c92acc98a02a92ee960978099ef3202c32ec619355dbbe5e0cf5493acb08db3d52c319e80acdd22249715e81c044cd964b95ecf0ce3eaed2a8d)
(br 139
(k 5 8 0x40461a7483966bb0cf57859ab27b5da5433c67a7586579d620f333ad772f23633d5ee9)
(k 7 12 0x8fb3c2ce3ebb196759764f5661e659a5cbb3e84eace1e156cf274bb8dccc799d606b3a5669720659abe0211b4fa5c759e681966af6789540cb35d89f2cd3b250f3958eb8f8b340e1e2ecab13e54bce36a71034e97613a67c0c95aee1a167514044e9de2769d5988754cf61e41c43952a707b41d0ebb09d81821e1f3d54b3e36c3)))))))
(br 134
(br 82
(br 93
(k 7 12 0x1450ceeb8b9870712aad0b18189ba2ead093a59234ae3e994a8531471711b74b0cee7f059d2d2f2fc91845ea26d439c60e43c45cc396a367f518b30ee4a95429cc33f9b5d3351464ca060eb8895a51c5c51b0cee1630723ea359c646191b24697a9a88a367d07f44b0d46077a893b2346c8d9f43ab0dd2a90e98189903da262e4ca8e36ef)
(br 81
(k 7 11 0x1dd1b929867f3bc496963bd1749492a1f4107d56ba6267991709d3b93e7104e9dd322762e7f2a5d63bc4f8ef250a0a74ee77a66371f2a2749864ece949606495d650474c5ca69d2c35483b93a9930d6e40ddf01)
(k 7 11 0xeb1d6b32ac930eb798ab30dd301156256e959849cbcbf3a586cf0c38d88396d134ac276b780b0e1e1863d8bf929d216d2179c0416e0e4ad211865b79a36cf81889a7c41cf34f8995fa0c27de683a4c4956e1331f8391f79acdd69d19e12b92b3ca7798b13cca71e63cd26cf758f3152931e70133d561b47f1523bc04958772a6421dd624ad1b74b3d8697)))
(br 74
(br 93
(k 7 10 0xad1d3351d2a9206ef1de26a77cf433d52779d4fb1122e20e56c8e12f90ee8399609356985353f8cb77ac45687cab6123ea3457875c7caf8888da564fe4627f2340d0e40d2345e6f1124641c5195a4cfe2b31b24c5188981c45de99)
(br 103
(k 5 8 0xef1967f11b55996a912565a5c444e941d66558235272b46de6af1326589979a4a2a622eb)
(k 7 11 0x3cc88932eb0f9445565b87f3bc8dadd32a31d6444f341c3d9e6f921f233ad46931967985ba8ceb3cdf29d226818a90deb7798f33a51a49c91bbc599d6b715675abd330111788a3632e6a5b8eb24649b2c65bbc599d6798deb74e8f308d839e6b32363bc46d1d3584aad2e3cc7ca0eab2363f8f341d1a5bbad5eb1)))
(br 78
(br 154
(k 7 11 0xb328ccb16ef31867986b1e6659768713e3ba8e46196619e72f1e6bf679d428d7641d86758af16ea323eeb79be4619d68d996425e632c46caf8494ef330e5e29cbb32c8097643d9ec343a34598c3478eb1873b236759867f236ef5192503bc8cfe77c2419f0f59b0d961471b144759d46f0fe3ab0d6eb1)
(br 146
(k 6 9 0x14d12627c7791ac49597f1d18651c899138ed46562c60e474b117675d1c879d6933ba34618a34f966226cb28cc3256b3a391d1d6f949c9c1dd466199659891a06759de0213e3ba8c83ace3eb7)
(k 7 12 0x2dca924e7796e464ef2dd634d0c324dde5b8b724e7e40c79a4d9f1d075b3cbb1233b96f414c8819e73f1468f824d5aa91dd77230c38d9e630d96cf8e8cb2345183b93323659867f246ef109659463bd86b7588f37cd9432d9e7c8618cb67c74f95485bbac2de82cb16ea33b8cf2dc3cd6ef914e879d68d0ef9d96e2dc6596f55879d651a646590f3ad1a32dde132775bac56685)))
(k 7 11 0x2bca3264f921446d867595e3bd467501df1353aac878a9659e6934b808d4fc4d2e54a4dd612692be448ca77ca2248d1121253be5267551c7c1fe8e214eb0ef42aad2e23d1f3e42d8f2751137cc944f94747c7531c6421d0a3a9fc47d56819968d8cb46e46ef51ac417e9924cea24a77468162993685fa4cee758c843887468870c391ba526755484c91a499d5debb))))
(br 86
(br 146
(k 7 11 0x87a0e1fe22bb13a57a7c10f91d45771712648cb76188ea233d538c3097318a525cfea3588a513246a5452afc8893212b1146cf44b895528972ca8726e439fcdab15dc0c4f52e425275182ae7a972bca35382072d8c9092072d16cab93a8d6215e81a4c5b85b9ac4fc4c9549bac5883ec9d3ea32069387f99b0d3a4cc21e7b0327e18c8fc8e128b884cf6074327e4fd623fd23163039e8b199c6576f9)
(br 93
(k 7 14 0x1d4a51b40ea52a8c8a264a536bbc21c3fcef51a2443a3484a2e4bd0e48d464add2933aaa44986d4c8931267711a0ef338fe8fa8d262cb4343aa44c90e6d274ea12e2a28fd0d0e6d52be477843d3349bbca19df034c91b1f3438b903175a1be455932113331f34349bbe1295)
(k 7 9 0x51c0c85254499463be467509f51986f90619466d818c32ac91a8dde25caf20699a8df228c95891912758db0d52a7079be55621e84a4c87a74549de127337ca5d961561d596ef14b8b849b2e1253be5471f)))
(br 93
(k 7 11 0x11f43a423be5e6d0872fcda2fc4ae4a8da86953f8b38c91b25499cbdde992064948fd0df24d447e66f940e323e492c0cfe46d170fe3b926c35487fccd1b77a8c5993f1264ecad0f2429fc05520eb332670f11f1e49d99c05dee9)
(br 81
(k 7 10 0x21eb30f38c86b92c0c3292f8ca4af91d28dbbc79a2e048e86993d9570f7792752c8b933514b4798bf92a75f31f1e61f5861e7330fa44b0e424cc7f2a62e09d3fc942fd6ef38189ab0c61ccd032addf01)
(k 7 9 0xab30c61a4c3ce07010e95991b558ab24d86cf0b799a3615277ccc5b85bccdd2b387861c4c61afd1b2dc908c32d86196e021ac47b0e66f381a744c8a709381b3d01798a929ccf40556484f919e74aa58697))))))))
(br 88
(br 118
(br 101
(br 93
(k 7 9 0x1072472f043a7491a4cef3f13248e1a4fd421222ac945451991a571556be412284c667e83848d0f25454958368de8d9dc65feb30aca349b2de5e22a86a132325648df3073f92316648df32510748cf93fcadfe95)
(br 81
(k 7 11 0x232494fa44cd40ca7f839234ed27109329fc31c7dd611f272128ccbd2312346cff073b93526b2707d3fc1c3f8ad1f4c64cc8c9a8ad938658cbad3f0d11f3fe3224b2d3fd1ab3086c24fe4351a4549ac1d134944d9099ac34fa11f86a15150f32556856a4632f9)
(k 7 11 0xf90ad598852b5f31926a47d670108d9a859ab62a26b532724fc9c8d4287ca13354ac344249f0ee4791f4d96f0d8d84162a9189320e0e9f2464ed1304fa0e0f5348cc38dc34fe4148294986a12950568ad2661b513f90d41c90c4d6e4d6329f08d8facdd69d)))
(br 93
(br 86
(k 7 12 0x26441c3f8534da969292891a9632525254ac5c2927f26d4a849253b89348d2a0ff1b5b852c8d378cc348790f9590f928292559fc9491c251a14b4922b3721e7fc9632b323248d2b123a4c341e69319529194ae2a4cd230554be2b2b4a8ab95441d17a5a66790999dcaa9d26621ca1a327748891c548ba46553fcfe4af9)
(k 7 12 0x32943252a43292b8284d9f48d92acc8da0296888c8c21c7f95c1c4ae0f1b9e841e567c9665592a54599f24548a917529f41b47d8a94a2ccf932a0e3212f468fe8315246cfe4248dc661e7d8690f1fd0d142f91237face4a48c496462728152c5ca6a2ea91feb380a8c24aa17c8eb0a541c6e1a46d072367720e2430d8da0d2ab7))
(br 97
(k 7 9 0x56be424a9b5696eb32367c8445077cc6444919226370d42a5c919194e67626c7f18e36227514254b0b744e5e3fc6cee4cd2329c7fc941fcee2770f31c4df2a30a54493b41c55c444561b1b3e844c6d6e14f1b2ac28ca78d95621f1b3ec644bd078790f4ec872ac53a1e9d956898dc350aa9)
(k 6 9 0x1f24450754abc167135b89f4348cace0e578b710a23c993e890c4d1f4ad2b1113f4d63247d358092b8689dc7c88cad154ac1d52eb))))
(br 122
(br 93
(k 7 12 0x1871b4ac3e8b74ec8c3e8ad1f4994d84ce0e7f92691cb4ad3f89acad1b0cf9a8752656f2386a549990d4264624b234d83b9069d8cacc2368961891c244cc352a13f27b2341a653a20e32ca38acec9d90e4cc8c8aa1e1973f43e474d14d99a465353d95c444ce3e296361ff3b9193326653236a383cd4faa9)
(k 7 11 0x28e2a4b93545552ab10f1094689b0b64da053aa367acc95a3628f1b8693311b151fccf1151fe370d518a30ab838a38bccc11b3f0fb692d85599c46a5e6608342c34888a59a9f453a34fe51c6d52c308493243d9f238684696e246a0b3cc24cc3d66213272128893d4ce464cd3b13329e7f2311b118ac6c95966918449671199899a467d8ac3d5227ccf043d2740c8d9f0d13a3fd0f46acd46cb))
(br 130
(k 7 12 0x16f2724567032bc26c9d12a50d028d14e26cfa2868d26e2e4fa8e3609d2bd370d2cde6cf029e7a8d8192b598ad92e52c0c2964e89bbd46c310d3bd9e43d663bd46cb0cb3e87f4c852cac30cfe4d56d4dc6e1a4ad662b4954a4a18994acac2552e448c352c6c5996e25cb34a85f9b54b258189d4ec4ea1e1669d2964b0314a32ca53e94130c6199d5a4ecaddebb)
(br 134
(br 93
(k 7 14 0x4240419969b2dcee54c8e1275033d472384c549196e77c943f8b3146631fe3240c245864ca13235b88ac6ddead12206d1fe060fe6791d153241c2899e9b282ef19e6590733ccf353e9351358dc0c26c3bade8a0a33f3f95187c8e12952461fe362364ea6cef07f46e0640c83339032991b51aa4fa544a893a8da6c81adc9da36ef928cf3bc256a94492336d442447fa6a7667cfc67c6d86a5)
(k 7 11 0x11b22a4d9522a4a557bcc0af92a96030309d08d26d3aa39190f274478ef4d8449371722e929f54aa38d89d0a52553697136af0a58da8de6cf09d96c9b3f82d9367f81a3640c819e695cfc7999f1b4b9234548a9fc19e46ef06d2969d9dea21fc469524db3e36a551b0c48d1507d39b3e36125426a32312367d061e123518fe2cd22992824569a7d166146cf8d9e60cf8d9fc8c936a30ee33d370f91c253acb))
(k 7 12 0x45de651833a8d6611a77a8c194da236654687f2768da8cfaa961861aa4ef0ef619b446c21c8399cfd2b549de7d5d8848fe48ddea31095990977aed5a48cf317665ccc919e70910f9d90f09b84b3e46247099facc2ccbb2b23eb2e1f2b2464cc99b2c534fb2387899aee12ef1525987f798a3146b367c5d3b15)))))
(br 93
(br 119
(k 7 13 0x3a967292364b51b88c34264a38d8b5902379262256f0f0954c9613abfc3a8994ac26671d21e4088146c40cae3a88c5430c9921f29818931228ea64888a1224918ab0e570511f8291b86861cad1b23f338e841436c45872b4ce2aa5)
(br 129
(k 7 9 0x119151a292b23145a896f4104cc8ea229e32a50ea1d4a514aa78c9235b87526e919373ad14514f244a96a31112a528a5879312963629c952047594bf4a19367e96e3f6561367e96f0f94852d4452a6c52bf63705)
(br 134
(k 6 10 0x1669930d527ea6e152932a2994acac3f532519513f5871b10230d522a45392a815b853a7eb78889fadc44d454a2a4b728a488ff3716e3d552a707f5b87fa8a553323)
(k 7 9 0xfd0fd49a2c24729545363fca523e4a61e937ea6499a462133348e3a3fc48e2a7ac458630d331372322291bd53230c22e2a7a987111fa41d0f475117aa6656a907fc75325288ea2a814147ea948e9fa8ca0e2561e99958a521e152a1a333f7aa6646b3))))
(k 7 11 0x4094a86a8c498459ea994153ab3093578a951bcc94c0c8889fc6e3a0893f9171d23a2b71b22e22f5998266ef49a2c45a3627e8d97d1a27e5b26c79a2c4d9171b409fc4582369245e6f1b1172b3fc462a52c56e0b030ea82bbc4097e52454903373fa1a4a5232133377c543d51540a1a4160625299c54474eb2377a9d46c3))))))
(br 116
(br 90
(br 129
(br 93
(br 94
(br 127
(k 6 9 0x12513d94a4a2a47f1368b27643570893f87ea8453cc5164d8a73bc508fb254b94c2549fa5a84a24fe13644cc516b71211c68e14258a6e4a087a9c2e621362429750c9448e42a73be7b1b)
(k 7 11 0x45c84284f7090b34c93f508b34d8a12550f839070972e96f5f4fc918fdac89b5bc3ccb291254c490cf54a83850c149ec967e42ddf1b0b14a93622c3796e9b11297208b324280a94ae1125f162950fe949c60e217232dc9e87f389628087b1df3f46cc35916e91c242253d90a02a54cc341ac5b9bd1217c38adc6f4590e2dc449844956e7e8fd2fa8444c04379c4f69d))
(br 88
(br 78
(k 4 7 0x22a52a0e5192e7721687)
(br 134
(k 7 11 0x2dca51de9a8775bc540e3074d9de1dd6e431124b897298a909fd6d4f43cd60e21c890da9b0fe43aa54612a25499449fc488da9b5bcb41363b0a5549c430a2225a54fe1fc43aa49b5f93f0fb5b26b1577c6c4d6369387f20277132a6a564709)
(k 7 11 0x425471507716e5192a7d12a445352de4a2de2a6d9f81c536329b40da449fd6e1fc3bade0e9596ca416f2b36a4a2542549b889b65aff24a26e7f3be2a4549f9fe5f84c57f0b928bf3be2a6dae92503f9363b82a4a6d17ea922aef9e8bf3fe5b1b)))
(br 82
(br 134
(k 7 10 0x3ba2b7111b8a8b71c53b5912b17e77c6dfb410f64f50b458b71ec1dc3fa39c4994e87b17e77c6e83211de5b9124d52723745484ea224458531eec68d9d61648d5d23645c867b1108baca6a3f5351fb5726aa326a7b438fd4853301)
(k 7 11 0x26b1520a26a7f0fe77c167ab927a1b4bf1167d06d888298f65ba2e433d92bfc778da3b97e42e0a4d4a92fcef8a92110b988ef88c54a089b88c167b1b2b2a09418090b2174d909018aa0a9d0a0c84929330a61956e3dcf642ff459254e493d2541283011fe4edde1665fa6471a0c853a2164ec3b952879acc4459472ba0f211163bcee1953d54d0636fd))
(br 76
(br 134
(k 6 9 0x29a85896c9cfd94a442768e9e8b317eb994c848596925a3be3661ac8b7236ef849734116e91c041fcbe5b86f17c9fc05299394f06f59912bf1459bbfe1622c89245de3bd7311)
(br 126
(k 5 8 0xa094d2ce429d2e49289ed3642ff107968438f6ff1bd661bcb7242ff45ca44c57e77894cc5ff1b)
(k 7 12 0x7fc8427495236ef1deb990891ae60341246136b70de1fd6f4390ca42fc9b2565226f5f0b39ebbdfe1c46312b270feef5cc447f8bf9487f8ef1549b2e4bab39e8952e45c8ef7face5a4f49b2e485abe2dd0baeca4949114c5217fd34da2fc4586f3dacd3b2516e2bb2b495de12a7b252b325226e22989b4ae2b44bbbc1ee7ab35c93b05)))
(k 7 11 0x1fd230ff351bcff07b7f972439250fa2269a4392d94cd4a6a2aef34c44af8ad4553d49c7f26e7e4f4fd26dfe77c14448911229d3b92113a7114e914588b2544d9295365aff1361124dcb5fe26c7fa244da461a7588894a2a98a547fa6c9d22a0ee7b4ea444ad274e89d4a67e2762aa11fe4ea260ab7)))))
(br 97
(br 88
(k 7 12 0x253051298285bca64a4ac91a5747137298684a9fc3faa4254feb726c86bbe2b3f02549e8f0ff4a91e7f21a7f94749d5f47a5e562dca325cb64d41fd2a8f0daa3358bf17f0d0bd4ba3ca3bfc28e1a7f91548cbd479fd372d12e1122f495ada3cd6246ff2470d4dc242629e8772de5792a6dfe26d7e25c5188651d2f3549d1e1f48f1dc47c4c949c444a5695098ced2a4a51592a6cff1b)
(br 128
(br 63
(k 6 8 0x14a5b1234c94a6b12a26b3d25572449ec448a532843512a547a2c4b4fd1b4992f6522774717a52c9e1a9b)
(k 7 11 0x2b66347a2c46c5447a22949294453212e8f4a57b2d132529614a51126425cfabd969595c4990e63daf6122f4a545c34969fa48e1a48d174852d13709086a95de5f90d2451e8b9a84d92f0d08b4490950a3d7a0973d848cd4b74592341d368f1362dd16bf949d45291a7e84491aa32528897a9b08fa3a4688a665a43438a3cb9264bd8486f23444af446c4488a648690d122fd47a95166b))
(k 6 9 0x489427526c4354aa926a88a343d93613782a2252a3d16b70ea46835a3c9aa228b9ba1aef14a8287994847a964208f2e96f0511b3ba952211e23d228b2a423eb64fe56b726e47bbe227f)))
(br 94
(br 89
(k 7 10 0x9b1843da84a188b83923564afa4ea1d1cf6711de485fa22ce3330a644889948ef9ea9c438f61fea727ce624298bfd1625286a255e495231121cd433724a90bfe121cc7b123399162bcf7411162bcf7214ec2c4d696858449fb3113250956520d6710af22eb2529274d4ef84a261a1c438a2c38a2483936212af449ed3b01)
(br 77
(br 128
(k 7 11 0x45c96c8c8486b9690b9892112584c2d2e0e26b25a8945d4c2470996884c8ca592a749fa4650c83bf44ccf40eb074786d508a9c1ce36d2a8894fc11f3d494db231534ee6b073e88913243d12fd98ca44a4aca6a5ba13272533f449590f69fcd457ceb474b92549d4a4d53d51ca58c241266470d)
(br 133
(k 7 11 0x4a4ef236515394e89d1fe13252524d61224f094a4a1c952e139516372542646b111b23684cd4b744857cd52e46c8dbf48dc344ec954a26525426474109d13aa5a1a1a48c972252a2947fcf457c354e1fe9713a50a964b2116e4247e9c5254788b2be521d48924692c25fe5bd170ef3ac24224757fbf458c963731)
(k 7 10 0x11252c6d234c443cff4b91b918af4349d3fd132110d9389fc36369189fa631b48d4e11e505598da12971674fe3723929432470925a8492e838a0d150991c368eb12421cc9716e9190d4228aac9ed231fa868a9a8721b6a8b07388951317fa462e92f25588b727a3ea87214c4a1857989c48d91b9a8ffa1ac54f29)))
(br 69
(k 7 10 0x225075b9075f9c4a120e5bccc9a8fd4d4ff298b74d4fd4485ba265226290adc45e624254216e892a643359ea9c4b8b7448a7528b72249714ea59084f54e97092a433d53a9489508a51d4952fc5483aa3d3d20a9c478e28998c2c4c50747884c1d315f87d23ca75485fcc44a5fa9ac1ce214f35509311fb592945286342d2e0c68f98cd48992d4d66e94add1301)
(k 5 6 0x23e433509f112af9a853c854b0b26e4953a42e1b01))))
(br 95
(br 88
(k 6 9 0x86a52533f9b436a5a4a51b14aa7cac96cc62a710b72527115b42d5e8d21c8aa16949fcdb250758692d435522750d27e91a0e98ca4db01)
(br 128
(k 7 10 0x1161b5074da164b485c36220aa98a2d6e7509b4786b1468986972274af262a30e657a6c41d228b9490b26c8b88a34889fa4349d1fa3f53a869ad6625a7eca50d4d89d43441d223f6632921b1145a645053a13a5b26a7e9ad4627f0d27536a5)
(k 7 11 0x4245356f2145a6490a944696e4d84ca245bc1d1624e7ea6448d228d59ca44c44c517111361c517055b84d89d45a443f44d916b79487f9acc428cd64d9168dc451a2744e87f44636a32361c53a9b52c5414c993f85291a4ec54fd3884e8a53f9b64a1113a8755b91b2751b152361c44ccdd6e894588b1e637892a64ee45a75670b)))
(k 7 11 0x202296169f15e4fa9c3aa020f7273bcfd0389dd013da753207f3c8fd4ec054aa30939fa9907b48a365221c46ca446888a34f73d5383d93d779fa9906b1de1a7e93aa503a9dcb6274a743c53abcf621e7713a3ca133d35a36021fa8713d1ac7b53a343f4f69f132445054f51b0913246abc4689939880a34ee0ee4f105ac8caaf3da7616b3)))))
(br 126
(br 97
(br 93
(k 7 11 0x17a3ba96a60851fea2a57784c94b0d2ad171f21b070b920e76a54949077fa2e421ff1f0ef075e8a5455df3311616f31968a5869298a90d2e494a671f05f1c5161cd2a5cbfe0f2b0e24884c9da17d4b21458a4a2a5d3fc3fe0e990ff95bb52a20eed0ed38972a55481fd4a7120e4ba54528f64ba857b1b)
(k 7 11 0x1de9152c3529152295231b03fa945292f1fa585988f11e6b08b869727f52cee4e0ff175048396622eb9116ab52cd483956bd08b83ca667010ff90a2a117338381733b549dea327e2accb99a5c20f299f890ca69699a2e3e23ecb26225c488e6572627f95a5414238a5d079a84fe13072968290aa44b921528529c6622547183af636ed))
(br 89
(br 133
(k 7 10 0x2e5214a4234ed5c89d5f898af45ea5dff3303ac249d4f8bd1330d2757f271724e92129b0d4a53226e939bced0912661a4ea957e4ad21242a50e2bd7faec949fe5288d1494ea95963b49927a294ed3bd242653a4e5db2b5c89d256ed19650e4a94a62ff5ec3c13b274c94a1da9914e8d5c890bb4790ce398f68907b529c57aaf)
(k 7 10 0x4a61f5921eed0a0a9aa9c2642ff09d8a8a4a761ea520e4a4ff87af48297a22d4a49c274bd295df338b886aedfe22a0df3394a3422602948ab99af42768253976177279d88acecb92ae66a587b2c3fc52c547fccd3a45cff25c5287b07b489ad730f7682e6a26f0b987bb490a1eff21e4b5febd1722e61e0e30d0de438f70f7fa95772b))
(br 101
(br 94
(k 7 12 0x42c85a368910f94844ca6163b6373123e11f8da25162257627e9883bd3654c6cae890898f90947e169739d4c43d125594e2257649d0f4fc4d94f310a79f90142e6223687cc4ae8909aa863e85a5ce74314e558878509ce2e13a47bbe124ad1f90d3443d6e2b2849cd573f11e5390f55cc5124848797c1bd123aaa485a364d612a14b87712e2a4973bc6c2248722c978d94d4b33)
(k 7 11 0x77c1447d4628c9777bb477952112eda9877bb666b711b5484499c7f22cc611b76889112ab31bbc4ea2c1df311573344a5442e6222602a93987f3b4971de8951a3446c9dc5c46c752752e5d91545c9d4dc9dc6d16ef11746d1625c8b3a91b5daa66621f012ec7f9011172bc85128b1122ecee2ed498d90f46c23d124ec5e66ef055cce2a8fa365053121b013a8675daa546a5))
(br 93
(br 94
(k 7 10 0x12b216174ed8dcc44b90d43c988c629c2cad9de4c5331b44d4c4ea520972e8ab52c7d0f858529dc18d2e8394b1f28298c3c44bbe374311f43cff4a87fa3629a852e52a0e22d1b2a6ff09717d16404eeab0ef878ef4861251ca9bfc53ade627325243d561c52156d317f8ff0d284cd5318d98d1333)
(br 119
(k 6 9 0x24487a2a454978dbb48a91299adc184e60ff3b6567f5c91b4143fe12868ff90d35121ff3328c50636634ba6455844d06361523bd05463fcb914198c6c46d123ba8e66a5)
(k 7 11 0x7fa6442d1b4c94b531da17e53512ff4c91b0fa53bfc44aad4b331225b88a90f55cadda11285d35071122dced05b97e66ff9884c4c2ff20e17e62ed39cad329512250451c1d4d14d25ea68b4c87152c34256ab83886a3695851bfe9a76c1d324cd2b22c3f8ee1727f13525f412fa2e6626a7f19c504e27751c6d4aa9)))
(br 133
(k 7 10 0x309fc9727e3607fcc6368911e7f95ea4a5cc643d272245783aa8692972367f889a9cc4e6bd14e2bc97254a97690f25c4492e630e24b8ff43c9ba8680a62af449cc3fcaf838959c4775292b50c5ba0f4125683c85011da5b9ff3144ccd7aab)
(k 7 11 0x10529420e989cc974f8614a952ed1313992e225334e83992f430972b2989851333538a54c4a91437784bc7d43908973fc8f2bc57bbe628914a4cc671ce627176af44c93e27c3aaa54a264a513e4c52a54bb572a3))))))
(br 135
(br 93
(br 94
(br 145
(k 7 10 0x24298bd4848ed4b6420e24d8fcb7a9a744860f29196202871fe161fc44a1d521fc4b6a26f1512665e6598d361cc9e9fd6eff09b9290928721769090ef311db217ac6c3889b265520ab015b90912eb125b019391b1ec4b8974cbfc154974cc06a30d)
(k 7 10 0x9b16ea6a243fcef4053612d8dbfcb74490b46d2e632b24154a7689755882d64ed12eab318acc147ad3442e8a8dcc4e7431fe2dd298086d1fe97216a5929094a483a55da3fd09236254895592b7fcc5eb33132416b221699769593b65217c771bc859ed3a2a32b86843c2dfeb3))
(br 89
(k 7 11 0x1ec85886a126531a5c1fe86c8d3625e3d490bb64695bfc534186a2ed91c35524a4b93fc90bb6168714982888cc602405da42e524052b42c4ae5aa97f87140434a1677c853a42cef5c8ef1532b24e3b5015455323869bc486165485520a851da875c92149ca886f54cac5490115307a8c8e1a1163b8f6910eda1c844c92782c053aa5)
(br 119
(k 6 10 0x2865d11b4b94625e871112eed089559da1134382adc82a222e46d9882dd5705435123b455d0ca31568698d2e99076c6d0d31888c6d46b10b9829da999331fc8d9dd46a5)
(br 84
(k 7 10 0x41d152eaac32e56809410e7234460e4c43691b56c45ea0be13656d469b2386a644fd1b88a128a8ab266ff1ea54d237fcae5a28d2386ac42ac576231b7a8a0c6c1dd472386a944c90e8a8b946c39cae0e46cb95288da1c8da6c4da9421d5a0a2438de3b0da634da6646ed)
(k 7 11 0xff0b750dea96aac445ea3d51196a648a91b275ea48c88c1cff96ac42ae8650ce705107a18ab8885bd46528a951087398c6b12acb796bb4256eda694a3fc85a86ab1ea16f5350c2e6a32396a645189b91a562da9fc6caba1bb52b212365894a938992c4ed2956e14a255db1b5184ad7299294589514ca6c5288498c659dd63271015289d24431a55624cade470d)))))
(br 101
(br 94
(k 7 12 0x10524659a0a8fa669d0496867343491c867a2ce0a48c98ccdeaa714a59a467f8224e6b7294b382892a1291d043fcfe46d13317ac2c564c61ff3f0a723cab7a90b7fcc4e61de8f0863fa6e46b126659a4616f4148c918a759bfc91ca65a0ab98d0d1313a24e94d64a53fd12b38291311e47d3626cfe4bc8e1b01)
(br 88
(k 7 10 0x9b2ac7f1127315639c5c898a55195114635c9e470d08fa66ab808ab8a88d98c2366215733a6a2a7308b99d4aa37a91311b52a8c8d93646d472386aa422a10e1b234784ec54ad8ff0d4d95620aa5444565410c74586c8d46ef)
(br 82
(k 6 9 0x4cc4ea0245627211567aaa47f81de032545493a9238c153ab312e809014e859c050b2760a0cf2328cab11799a469d8abbc2447545dde3be3e2cd4e22c1ae4e8fa8c49e0aa0c4c4f6a2a0c8e030d)
(br 76
(k 6 9 0x105044add167793359a74224e65492325c4c4e7057789d1bc4ea5d670b166222a924688acc5ba4648e22ef968ef15b27489ae89da4ace0a0439e96e4d87f519414bc8e1b01)
(k 7 9 0x10d14342d2a5985d77c144851250c894a8950e2975987554c44458a911e55bbe224342762a1cd12ef82adc166a78690d21ab380851c5d0d10b988a380bbc0e7014e9feb382839a2451c5c80a16ef055cce028594eb30ab80a2a157157aaa6228d)))))
(br 94
(br 89
(k 6 8 0x38ccc26e4699c042475b4d9deed11a77a9c202674e87a9cc9d9193122c973d5fe10152613234ac3fcab9e84a99e560f69d28a73a1c85db0b)
(k 7 11 0x13112e46d4d7698c7f92b256a1c85da2dcff989cc4adfe5149ca751b7788dcc4588b1a9c25ea202516930928a398388ee4a9ccaa11f494ba372176c8c4cd3a26cef12f43538731fe77a5d0758841ce2a93bc225621df09a0a43437694326282a2444bfc48512ed092a033354ca6a585858cac5b9fe4051f868af828b74a52d28309485da890a92de6616e54cb52976c1e26ab))
(k 6 9 0xef0ef2a5db1b1de2a602236ef2a5daa520241616216951134bbbc1ce0e4baa5daab1334694e1ec9ebbc358f6a52ac8d80905156a9246ef09791a568d7688d2744267a4687b4ec144264695bb616b3))))
(br 132
(br 93
(br 94
(k 7 11 0x82c7c1eb41564b78f8b74d60e3bc41d522256f210ef4b967257fccca1935448ff4b890bfd670b14e4c87f5080ee7a98d2ab10a6618a1994c6a14b89ea7f05435353bd123fd3583c6c5093226ca1264768a1225eb373989b1dc285eb3f8d90b26c44add3a41c7907f1bd36a91523f936b11525b93fa883d8ff0193a661a10b4b8fe6525a9aa249ac1c92a969fa6dff23)
(br 119
(k 6 9 0x44c2d3330ca18ed8daac18e1628c4d61a7698c50ca33baae362364ec548925e66b127a2672d435121654328c858ed8d98d2e1fe76ccc92c2d6699)
(br 89
(k 5 8 0x173110753b642ff1019690120e3fe9b518693f26c3a8751bdfe1d45f39aa5db231da5f9ff0b)
(br 84
(k 7 10 0x9684a917072eaac9e90748e5a05f93683d469b2386a642ad2346e0e2474d0ab8dcf441cff99a472d9f93513251e9b2386ac4162439573f8d8ab4541fc2550f419f8ab27e879ac6e0e1224d9d44a8634dac41dcbe9091b8684a9445f0bf439fa1c4a95a3fd0d4da6646ed)
(k 6 9 0x12d18641d1b42d568b123968ff46d0b45a64859434c6362664642c2ac4da66631b45bb45883fcfc4ccbdda26c43a544493a4b9361fc4da1c17cae3d692634aac45469a76a66470d)))))
(br 94
(br 88
(br 101
(k 5 8 0x98a3c26c8f9189b4489aa24539373f39c6c7f92a46c18d318dcd5121dd279191b3fc4dc8e7e7f)
(k 7 10 0x1cc8f8928c7539394323f4923e7fd4cef8da5c7fa4e3d5258dc8c9388921a3be7a92a5e3646e46f3089899253cc47d333b9533bd1283c4d2e0e6af41c255133b889112ed3d4c64d4ed2873d77a5e36ab11e2249b9383bbfc436469b26689a3eab4b850a1c46a4e8f26c449cc4a9fc44e6a23e7a839252553612351d1e97d244d8ff3f7aa5e36c3))
(br 128
(br 84
(k 5 7 0x891967f131448c383a2c4d9214358648c3ac35961f46508fd2d332e9d55697)
(k 7 12 0xaf2168ba4f3d24626cb73bd2715f652885ba4f533be832d136167272be2628eaf45c77cbd2379c344581cd56f344d5e42d0d18685bfc31a162346389aad2e26d0d4de4f3508f65876ccd163cd0b5783bcd6b332d0b4b891cb5250c326ccb1ac619fe470d93a6442d279e88b2468590b7fa5c1128b9bc9e6a07559c9c8593a7fa5e4aa1))
(br 80
(k 7 10 0x4cd969d1168d9662668dcf596a704de4e8dcd51232e465987524293a468f1dea3a469d0fe4fa3e4d5df1b24a59bfd2f0b27e91889b0d1632d0b44c65937234b84592e25ce6cb30e4e0e69395344d3d4bb2c49d2e25d3622c9754b0e36ed)
(br 144
(k 7 11 0x1fec316eab32c32d6e9d0f312ecb27a0c679cf66b1b4483d6663fe7acb54a9c2ce8e28689a266a32c6591b98a25257fc2c22d27658951453fe16b3127458fe4bb2d321962dd573311385abca18cb858a9935a5cc5434dc6c4d8559fe8d9461697137275972744844936c311344aad52ed)
(br 152
(k 7 11 0x23626cef7fb0c77a465b9fecb2ac8993d4cd964f4f58da9c3d53d479363d53d2a54e2a4ea24eb716f0515e50c32c8ba9bfe3623e4f3544c2c478a745826acb06758ce6ef8da6d12116b312745b2d3229c46d1e52d2aab16653885a366311b65bbd2e49c45a2e32ea677c6d3645c4b95357c4c77c6d568924e2970b5988da4e7312e46c3d48939d4e4e8f65a64a2ed)
(k 6 9 0x12ec332cab2463a8b748c55a6e50d378dcd5130b27a5490b1573348c42e0a8688b3be7b1b44a9c559330ef4bc4c4b9372349c26cea1fc9b42d171b44845936c311b44aad52ed))))))
(br 101
(br 118
(k 7 11 0x619fc4c8f6509cc55a8c42d569714d18d864391346cff4ca2c2252739889265461134cd1f2745c5c4d52e1de4e0979dd6315132978d89f9dc25cef3526c1fd621fd332791c3425cab9aa16b30898f88993a160b94bc7c1d5864cc9c51c5e6626c18d1236a8c44854d367328e624c488cf52e99099449464baae36ef)
(k 7 10 0x152a724e9ec2c3f96e5591b77c54619661131f42ddf0520a1ff2d779271de970fe3bd2f3d858b324eef09791c36024845bc34415124852eef2cd3a9923649c1fe4677868869364351f2713145455cfe7a86c6c88a6a1fc545338ba3e4648d0d7fa8d5209accd1e4d9fc4483e8db3526b338aa8ddeb1))
(br 97
(br 118
(k 7 11 0x1210ca5c8ef55d2c5c845d7c569134d86c9c0fe97a5880d2d3621d2a12786a6d5226d6723044a8dde5982e546ef3582a63e4bdde7323cff4588b1feb307522e3ea955ccc448fe4d8558ff430ae9b4a8ab25c9b0ea7f12247c7f38a2c589352b8513fa561a4fc9fa42a0850dff350e24b9173fb89d44be1a9a92f504568731b4714a973719fa1c7f82fa25079faad531b)
(br 88
(k 7 9 0x46c9b9fe4d91345c96cfd562fcbebd44fd1744cf636a911e4d82aca944a346d51bbc559369181fd131313654c8c3f88d4a92347d521d53697a58a325c8bc8e4e17ea0a6aa914747d2e3d49b3fa56370d)
(k 7 10 0x484ef1568dbd50503bc9722e968dd05330d2364891346e0a2a454a4f1713d4de37353bc8d91e46d2a46d52779fe2315097a585c91f5b938ab28ea308fadc9d120e2a3358892e4fe2e42ccea44aae664353301)))
(k 7 10 0x13585a7c1ec3d9d42a4eb1b7690d0f67fa469d0f64c49749e36ed4ca8c29657a354e1ac998087b11b4b12f237684953d469da9711a76abe16b310d13335cd60208d59a5d4e15e26a779ad2f1304f9ce2e0e2978683ba5dde54c6ddaab088a0a8d265460d6a32a5e621a1ac35a8cf346c043cd1a9d10d46886d2ca94cbb44ec2d66bf)))))
(br 119
(k 5 8 0x58c34284915b962558ab61c14829115596613a8da941de364eac6670b)
(br 134
(k 7 9 0x23e85a46ac90b0b338cd60e30c4fd0e2ceb32380a941365392b0b5483b94659a94e248d0b0ef0748bb4255da1da9ac6d460959fc1c2560f2b46d865244a83e9dc49cb79fa5692f527e18c879ac0646b1)
(k 7 11 0x10b10b55cccc32463993a6190b559da46cab42c21cab588b761c1c888ed58896a373549cb761c16569513f5890b2570776848d630142e6e14a58bd4438a35293b76c1e36404809f417cfab108b4fe0e2630795a3685c44ed55aa442d3ab3)))))))
(br 93
(br 94
(br 126
(br 80
(br 141
(k 6 10 0x82d047acd441861cd5ea1372507584a3b2128aa0a869d28e9abd6d297083659414ccc3b293344a944a861419094cc4593541bfcce0ae8340cfe21e3d63e8310661a54ef07)
(br 78
(k 6 9 0x76cac929daf911f50c76d350785a0c22df2232f91da30c1d07331fe76877a1eed3d85f216a73b4778aa2f8cf09408ff4acdeb30ff458b71ed4e4144ce33450f934c94df03)
(br 132
(k 6 9 0x1031f49c2a9fe2a71f49e9a1030f3fd670b2a67a8ff9a8a9bfd2e077328eaed20492bfd661ff21149559de0f33)
(br 69
(k 7 9 0x9ba53032034f4bc8ca4a97933544eda28ed94c3c296c642ccb296a61024f49c2f9532b618f5156a54d6671f2a2948da2ccc23b50b1871f2428e92183ccca212585d4cc315192c0ca98c283cccce3d552ff)
(k 7 11 0x1cc7723230c30cce3e8309acce3e7f1337f9293fe064860e20e80a423fcc3338f84087cadc61949fe9930c8cbb6c66703b687293692e3fc7fc0c25dff0b15392a671f3390f10719106106ff4bc7cab51)))))
(br 64
(br 89
(k 7 11 0x26616cf3bc17c77ced321db192ad8c196809bcaca025f87876a6651267597f883ccc19d4b0b67a2c99a1614f394848c95395956ca1b482a82559489b41e0241d0b76abc484828e92b24f0312f0b1064bc1e824ad2747495c960a3b420d9e4bcdf338ca7454c778c6a9d06664844d8cb2526ea9c9e1709)
(br 103
(k 6 11 0x1092131f43c448952b476aa4c626c5139c6c109145364b98ea6266860a533a2c99425070b12a2b4c622c44a94ad2982aa94a08ef54e329d41ccc22d098f933838928ba2a46186a6c86ab636c3)
(br 131
(k 6 10 0x15e4abb430a64530998f82be768b1fe611de368314a5692a485061da30a0c533bccc9493243cc30304593e3e2671f2f84bcadfec3)
(br 152
(k 7 11 0x774ac2bd2e9b057c2e8629ca525e666193342d0181d3c80899bfc458419375357c2ddb3913253857c2c76c6d360ab9597d2a731010ef8dbb54a25d4e22d52cb20a4246511684c14c2194848cb3515e8da662666745a955289)
(k 7 11 0x424a0a127523a506126514e84a830510e20b034e90b21649d1f282a2c6d07531478d94526b0985d0c48636c315f03b4a5c8d88b506662831b20325153a0c860647d2146d8613554a726527281c1432c898dd06b646c8fa1ea191f49d25858928ef76b2ca0c34898da0c2268249d192831b4868e496030311fb29da8088fa5f0d8db0ed2a5)))))
(br 56
(br 78
(k 7 10 0x12b3d8ff3b4558cb337c84c91b769959e7314e3d916224df0304c9db730f6ef3290f4647fcac49cf70337acc4c92115f412e8a77f899b3ca75283e61e7714152a6ca69f3192930720ecf768a514a6514a893d47c99f191368cc0c52c6cde83)
(br 82
(k 7 11 0x21b413b501089328830ab8cbb4c3b199c9589ba3e95c34a2186671b455328831b4448da20661bfcab4299c868ff76956335104ae830d2ad12af165618c33b4ca19751594893b63219ca1a1461aa4ed13356d524cd0324a26831b)
(k 7 12 0x4cdfe40e366f2ad0a46dea8920661a36768f92cdfe11b37d047fa36a744a6c5063640c67c6c3fe0622636a71fe33e36c3236ed4d8cf20e67c6cc30505131b329331755642d337fcc516a904598d5e565353b496bfc26731438949ff31459317699566224612143d933449f2731fe1ee3e8da0ec355a544a46f08cacea2ff25aed2a92a2366f3fdea19f511da7f9b48590f3784c65aa89bdfe612a4ca99)))
(br 84
(br 128
(k 5 7 0x6fa09da33d074c66a850de23a895b88e93798a2e6a6504ca0c87a2ccaa5)
(k 7 10 0x8315a851de46cfe20f1b418832b5167511609ba2e3735848ab43437c6d4a8910733c7f20c37a24ca41c4d59f1d3a9843d4a532d36538411948fbe43a93a3d4c30741867cdca0a1241e66830a54e9fe13337b3e36cb29d13210145fe9b0f933cc21871f1070b15b3328a2cea26b1b061419de20699a2e6e6521242d09a9a064b666ff0418bea0c2c174bf3345aad1331))
(br 76
(br 48
(k 7 10 0x7aa0c1bd5b1b20220e82a38f537c34779f22256e43c76cad0b599cc1bd662aa82c1cf541a74435f221b2d5992520e953d642254a990a4acb45687f4a9450598bfc24285b3cf941d061ed5a43c94c0c15ba2cae1e85bb496a4221b2da8bfd660e68b26240df283a0d6e65)
(k 7 11 0x44a141ecca1da8339842ce6ed1557fa250a53c731fe938738dbb48d9fe8928cc43296510733e374729433e36ed0eda9bfd0a12e8920c67937599953b212064a6625990b6788353c528da42a6c4ea26a701))
(br 128
(k 5 8 0x47486d0559103ac818666ab5ba543993355cd4a5052a630b40d16296664ce1265)
(br 48
(k 6 8 0x194ab2635912a65d3c9aab243d6e1069d37d044c53726b43858a3a828328e9ad0e37090ff4a8ff5689507796906b7558b74eccc7a933106a1a671b1374c5ff039691b237431fe8dc0e0aa7)
(k 7 9 0x1091cc77aac4cd164ce121bca58d92484881a154e1ea8290aa7398a75588b26b0928cc420d3a296362949d9989b2949d2823fcab9994465a823fc4eade672d458b31fe9712a65a6cab276124cd1b40c556334323681cb54f21))))))))
(br 132
(br 153
(br 78
(k 6 9 0x19566ed494f5119b2a8a2c4a124e19e47417a9544499e1dd0733e8a24250c8deaa91064488ea4a76a0d9e09ed15031d0ca206332559bbc83912b7)
(br 80
(k 7 12 0x10776a543fd2e59c943fbd4b2a8276d14b289512aef8e87f7a8558cf8d9fe631fe7f2de4a16e83bfc61c6e6a48ccf4d418d2eef2dc8399e54535919fe8a611dea29070cb33d07459966a23655a25eaa9095167657794723620ea7237a92346491d14ab3fc1ff0b3d52e67c6e6a55)
(br 84
(k 6 9 0x33ca70be83a7a8314e40d3d54cbe67d1417c43ea69f99646f51fe514f5243358399e8b10a2ac989deff9691b0beab25aff9a8652adea89)
(br 76
(k 7 9 0x119233250ed428ef329190c2651e64a194919e491955eb3709576a4a0ab192a70b7a898a7aed495df1b15333e8e919473b52333e162c48123b3d24683984cf3f8815bd144491d5152585951495de4b4511074a9e56eff)
(br 74
(k 7 11 0x2ac77cb4a18ab80cd4809da2a880c742abb68281165a09537a84bc6e6a1fc779692523692cd52d42ac441e6a448e61df1d243354090b2dd5624a48e6ab13291b28af515641e37350be568b744c768220f353bc41ade5a6116e16f65474692467696f41308ab2891d13185bb50279)
(k 7 10 0x10b40acc5ba6a3bc77cb455cd50a46dea891353d51221489588185019aa249a8ad2ccef42912b17f8551354498d560cb3507b251961de7932d140fe53538a994332c96ef2a63be8a6359a148e8eda28a1a7a83d042f9de6594f199a9550297))))))
(br 145
(br 162
(br 80
(k 5 8 0x3fcd4a9a7ef51eaa4a069a8dc51deb2124281a6b07041984c6106614d883548a1cfcfeed)
(br 88
(k 6 8 0x41c2c838f541ca27f10e464a941a74a1a0e50e168c8a1a0e95292ad3fa5c658ed4b44a9469219d0633d0f1fe0e9b08598506194735450b8786133cfe99)
(k 7 11 0xc2ad0a2952165ba74678852888720d3aa915128876aa32107a9cc6b5393651a990b54451678b724343242a0c2c14536568ed2a49b32d44c2992ca464b34b94342ca08a197cf2b74a8b716650d0a5499e75242a09853604ac1e829b4653a1fca7c2ca906f3fc65b3c7f3a94387a6dda81)))
(br 135
(k 6 8 0x3b485bd4195da9689fa6e4aff20226c8505f4ad0dda13a42a6e4a2365ba75eb531324fc4ad0502282853d5524056e938954944ad06a30d)
(br 144
(k 7 9 0x3fca3a8626ca9a7aa28502fa15da2a4b79691915142a6c4eadc1064114e4fd065142aa61b650ff4a88953841a0eff16e42a05364dd422849b10285080aa2ff2caa8c6d366554cd429ea12a4a19529d7699ef5)
(k 7 10 0x1029509529c9b4485ba545ba6d030d05526a9fa152e204854dbfca0a02588953b5254084d96e81868b12067e9d0950aaa19a93f7a83b5eb3f8d83bd2c589364cb3c548ad26cf5a49062a5333f869514d481cdc5a6cf4b061a896980cfdfe7f))))
(br 129
(k 7 11 0x13540c344dbfc20e62262813da864d67e286b31ee6e0b7a1c2e4a28e2bc929741e37452860812868f359f84c9427b2266e50c7fcfe4a1ec82a6a891130d939050975895250aa33512f0b10b4b91283d1e367f216a39477f8950baa7a5c5994f83a6c9b8af8d8b746dfe8920ea10655351283aa66b21)
(br 141
(br 144
(k 6 10 0x4dca8a6b3f097cc4cf7693133e6b631363191267d4c3f8a18c8854db0ca38a19a9db431359f841d1d358399ea9)
(k 7 12 0x2644bd1f4d8f53191f859de9741c275024c8c350b3c216b12844fcefaca6b430b14db0d2e50e0e26c26d86a1679249aa6e85854b3c83a0ec612b070f531a5c3da0ea12a420b594d52e12a81284f745a18a7083255629720a8ea6a8933d867f25e4144fe0b593b686216831628598c7a8839ea2442e9292b3ea70f))
(k 7 11 0x813b47f1121ee8a90c7c3d96e102509ecacace8b0f1254d6a64d68650cf5243350ffa99474d686970e655876a0c495de90d0d3a7ba688fd14878ef49ec6830fea29458794590d0c8f8951944a9e457a1457aa64353988731274de0a8126f35145399219a93521f0540d4d9e4747f9032528aa99da7fc3c9a842c3dda7fc85670b)))))
(br 129
(br 78
(br 146
(k 7 9 0x3bc50923294cb0b0b308283778a15bcf425cc219c715988b07b349bd432b123408a1966419bce25149197c90a6669508b320d6319102204a10cf2143d162dd2321f5910b4b9667c86d91d14c2204691f291d1438a94de9b)
(k 7 10 0x14e5b4e45283dd64a0a96a30f04d94f4f21e1bca757d054b2129e4654e24291d4c61a0d1499838d044a906b12db01878388a71bd365b9a6422462ddf2a0a426116653df291a42a09c421e834c88337ac68b2d21e1bd450de6d43d161070f4c90f0b787cb51b139368a1a2c654f05))
(br 84
(k 7 11 0x4fd3746c53bfc22d0210331504ea58d1501041a04ce102a54c50745a36106a513141d1665578a7c8ca7a95317fc8490a362c5310a78cbe44d90653c85ff2d0851063f8a0a0cbf454c8411f5121fca09073d83945136505075140487986a78379074157c854b0d)
(br 144
(br 66
(k 6 9 0x8129f0d2aeff1238689acc50224654662929239ec6dfea728242d414090da391b262819aabc4d8e22be36594a9d444d8e244cd53d7f93b48d4729e53ca23cd943f8e257d061aa5)
(k 7 10 0xb74c94253d145856e20e7d86a5429cdea516e7f8ffa78a127aa537c94264ca46c85a04a8951379514dbfe4a2bc7f86557a6c4c512a711b3fa9e46cbf99dfea10fa26cb73286526ce207f4099c8b46c458ceff50a966a6d))
(k 7 11 0x2c5010b120632102a78dc143fd6620d622328153901528196a2ff27a814dc94838a0ab261204acac5014b9251131b5382bea27120493c054b0d0a2abcef8d8388c341091d14c22cce3514044b8973fa1eb1868266333111246cc248cf9389675112a4bac5fe0ef30994599deff07d5b966414309955a99086c9e467f8655856e9528e919192dcae16e2552538d4477843d0b3d8c96f317fa9cf32d))))
(br 84
(br 122
(k 6 11 0x3e6ba7698d3f42c574ed8d8cb4ecec11241a8441ac6320a576c6e435304ec8532485db431f28e832d4b1b3fe633311b9888dbb64323)
(k 7 11 0x1f2554c491a671d1237c9234cdff2d08348d337f89ebfe3a2a3238684aeb2f9202cf76a14a9a4646e3a2a220d3253c8e1a4b5db5510e3b53646ced434a63fc91923a0c34389028684ec8e0248c9ec6e42ed41a944f55306320d324354f234cdfe50d3348e0e10653d0c20d3253c8c458852627109d418cb459965b337c8ef0a541a562ae8dd46470d11b9ea5641a860e6409e441a751b91c85db45))
(br 78
(br 89
(k 7 11 0x137232468c8770ed496466f4dcbc565239294e1cc834c8409cc409dc1c4ee8c8997aa0dda24b532027aa8b2337d0c3b9234d8718cc1c388ff8c8730f548532831de1625ddecb0ed4061628680a04aa25af924b01145a1a16ed38876c2dde7b)
(br 145
(k 6 10 0x1ea6f28aed202a706f04095506ed3bc9c539da28a90bb6863b6030b080a5c6f9294e50d394b5011eb210833794314b014b4ee7120e41a15da9b0ee29cf6b7)
(k 7 10 0x11b0ef2ddf32b20a4bdda404eda68ed6784abb5f34313b3b44fddb193be36484ed4061604cbd5123bd2e5452152c6ea63d477d646f2323be7aa70e2204a5859de9914a908a541e36eda1a0c3d512678a19c4ef2ddf2464f550c52bbc8090250954296722964a8e8f946507a29497a8f922507969c50733)))
(br 144
(br 66
(k 6 8 0x810ab41966a51014c94f230cba785994b5392bfc85852a171ba988d956a53e6865989ea9c41a948da6e46ed)
(k 7 11 0x29c4c9944d94e508cb4cd1446e7aa52468d8a9d45fef508dd4dff252168d9537f865166991168da868a46c919238da85ea15f0b08ba9a46ff14391c6d4aed1233fcb74c8a73a8a794f232dca7bfd2a4f50b29f0d52885d4e4a0faa1a8495a5446d434192b50e46a57693b2cd5311b76d0ca194376c8dea79))
(br 150
(k 7 10 0x11b1daab236438e3530ab7cab22adda7fccc389624ae1a4ad337facc8d90114e40533518684dd45ff2310e59891a54d21f3534cc7facd23a2832a4a991de95388a2a0a779bc4abb453c8c1cc654c9534cd234aade824cd2346c5baac99bfe6279)
(k 6 9 0x11921a42e0a89266918b64388dbbc2c64a80d4e163bc82a0353434ff59a5c559fe86a0214cb34088940459bb4e2a51fe8687fc950d21a8dbb4e249446e86ed405029b))))))))
(br 86
(br 129
(br 130
(k 7 12 0x2e48caa29d16f2d232a888998bf44550228a8aa7e81232859fb1b1727fcc45bcb6d6a716e49d1b1632d428a29670b0f949a6ca2add3a12d87bfc9d12727494abe1e8ca042554b1b7ed0486a3613f86a3751488b91e45ca465a7e8488b24a8db3746e2ac305f1d57213a40cde2a1034726a40cfc22a919a9391468940cde324d41ec6f488b24aa742652e3dae43d96644a064e25d150813fa263709)
(br 138
(br 64
(k 7 12 0x1192333b3e4a7819d072eaa4b799a463be361e43ac24ef18684aa4b28793a89fabf3328ade6f112be18d7e4cca21379d90ec315248a2cca0914598616f5f84cdc3abbc2bd4f28a9e322bc8b46c61cdd0950cd45b845a4c22d26ef2de66539352dd190bf5f27e9bbbd8729)
(k 6 10 0x2841166194e9194be49a83bcee51868a18da95111de3bd3a086d3cda3b09ace5293293aef3e9370fe95252ef6193711b9abbca6a5612b1))
(br 126
(k 7 10 0x309d4952d293896acd0730d14184a93acc4465fe49c9cc65020ef2b868125030d092898da9415e93a061a10e284ea44a9637351fe98898922ff968ff1fea78cbe428249284ea0b3b2d14954c89510f83c3432ce50329)
(k 6 9 0x87a285baa4eb11075a283ad141d6e3099aa5281129489418492349ca99724650b30d043092a0fea93ac468a99122a50145875128b1b488a2d053a0ec48a54b996891d34a495b83cd612b1))))
(br 126
(br 149
(br 97
(k 6 9 0xa094a8123e58dfef920e8691d22dfe1d48726636a91fe07583bfd1b54d24475fe5052d8687f1ed0d8da54558a22a2932290746d0eb92324742ad292048b197ca2aef)
(br 89
(k 6 10 0x95948de1bdfef90c218542750328a25f45a041d54217d2243c2fbfd02ed03bbb5221ff3750902a513732830d061a0df412453a12785abc2455e4ec3d024cc96c3dfe99)
(br 73
(k 7 12 0x3b54123aff2a64750f7fbe455a52a991d43dfe2829d23aff548185fe87d061a5f034a7542275293fd221d515415021ff07455534910229481a091554cdc3b5523b5f2b9282549514c833bfdda4092921f41475050ff44cc47f8a0bfd125061b0730a5482850a752e135458daa12454a12999a831928294c3c999431d7c83e916a11228e92953cfa8114240bb62aef)
(k 6 9 0x2044b90598a64ed12243be42adf25c8a5778779723790299262122ab7cbb4c7431f2528f94c956204ed3e437929474f97f8f925dda991fe2fa6e22dde156894aadcc733))))
(br 119
(k 7 10 0x119434436c71f1661d51f6787c8ff59a863a475292cca50a14ea52f987827502f98c8619272913a1164ea4e52a10cfa2a6e94a062b3323a409da25d32264224a3a0a042329126481b2bb59e2833328d4b1b)
(k 7 11 0x3fd1b0378eacf8dbb48a9338f907454cf8589db3c898da042061e7fa529a88120a5299e40cdc3a86f4c9fe142752653a4752714282ce5034985acc237414c88ca454a47c94a830b018d5621c9532b0e6a2a6cf296831b40c341425510e8b8f81dc2fa2d562853a5cc7c12aed2de5210e8b55941244a14e92d5cc3c8f9318ebfe66f9)))
(br 132
(br 119
(k 6 9 0x166678b333d3550850a24b340c74164b12652e132815989d2059eed19e8f94343c5999f338e8588cf40cce2b0b115318ed2671d4c876d0c2871d3ba8d563b49a89776ccc88a6a8e88176a8d9f1b)
(br 134
(k 7 11 0x5051d2824de32264cf93bb46787f2458633d4735141054d04ea50526cf245da544a89fc76a453228aa3c753528293a325c66aed4089aa1c6333c5b8c2488ea5c9dc93a324dacc4d96e489275461e1952d3fa556323)
(k 7 10 0x1eb112471d132438be67a361427521c3fa649bb3e46ed07fa3711284ea2329105f7f99ea17690720eed2371512376b3d03351197684d693458391d4d5fe152ed1ea991ea21e810ee4391540aa5db49122122ed7f8b8bb44dddacf40cd64625440923373fc1d5da8290f415027fd2616b3)))
(br 138
(br 119
(k 6 9 0x8b252204a2a44589229d82bb448a52245567cb0c498812c493a46533346cb1888cad164ddda4dd293b5661265299ea126a3b87f67a043393a8dac6670b)
(k 7 11 0x24c46d223ca462c526ed067a6c94ade0e2c45ba460ac3088ccc99a56c313561c6e0e24c9b9334ae0e8112b67c6ddaa9292414a520a814588c9530f25307149a284e9bcbf2be6f0b76acc5398622cc34092342c95a367ab0d624650b2568da4685a448c885598ee2b2914aac5db0d052526ed156c395893a325ba75299988cbb4a712aa48812458627e31a454f0d1da12a48cfd8653ca646f9))
(br 84
(k 6 9 0x5994591d044a97226646f9099acdfe2cdde173337cc74888937c9311238dc4532f511b88951868145261335191c360e1dc4368a75205663fcb921a5ca732b10da8c8df2172f91453a90a4ac359eed)
(k 7 11 0xff3bc7794a3bdda3b50246cef58c34459da539def92227ca0a2228ca52ef3e5da24e77bb43bddb451537684abb4b324e5691d461a910a4c748ea32ed0ed85c156647476c15de41482d45f23b44a9729312ab32a32386a7458893828265ea8290558a74ff5985994191a65052a65989991ac61a254b92a68b16613522154b74e9729914e1ea7927533234cdf250d332ccab24cb7445df2d))))))
(br 92
(br 126
(br 82
(k 6 11 0x76c9c2867a80c7c41459a06a19e9070a199bbc9ac0e022571d7699c4944ccc377c7d2132925133211868f946d24951f0da33c85435126a4d67ab29da594ed50a0b1b24a809251669990a0a9d)
(br 74
(br 131
(k 6 8 0x40c4b5f3334240c32d7c92b46e0ac314d9092b4063a4b6521849586149d4501a28959860a9912d475f246e6a13118649d84baff43e56ed)
(k 7 11 0x40c242e8e6992368e9f242d1b9abb484b0c32d024161247d1b6190b43c67c6ddb61043c75fe3e63e878cf2ce1621ef981d3c6793511b61cc42671b9ab3d028281761f3323e81b0df24c48dcd5da771f2998b310f99be52612d1267f99df26124250ca47c8734369b514c87ca6290aa32d0ff8ea0a94c6d8642c96c3c98c6ddb2b))
(br 78
(k 6 9 0x3e4ed1257c89288795be499a56ef768ef3e448ace0a930ca19606414679f265778959014850b2d41425a4b6570f496a21de932aaff909956699)
(k 7 12 0x11b4ad2e67bbc4b899b3d075592530c6796709328ab5083fd2b4cacc25d56679014c532ef8e93126267bbc4261624a84a067ab3828132a19ec7d2102cd035399661989070ff4cc0e432d25643d07998a120f219eabc5594e47d863fc96c3d1f2570d4cd45f285))))
(br 118
(br 132
(k 7 10 0xee1547791cd49d24e28c9d3b9d41fe464d60e9509f851869d4ee5f89f9d49fa54508ab21d2a48d1b3acd60e2449d107918918d9d59ea910f0eaa94d66627e75067a44eb3512a41ceaa991895123879d53585acc3d8b323b0f12e67c9e660eab38584baac98a7a990ea4eb3e36ef)
(k 7 11 0x12aef0430ef2d7c9660ff2b4a81f2933ad147c9672d77a443e4ee95825b43a2be4e207b41656b38584b68665126774adde9d095c3449cb48889d0534ad272d7c891a574186d14ea15651cb52a11b4390649d14a7a0e959074ad1b86d441de468da8c3c94d4aa9))
(k 7 13 0x2172111b1e67aef2a477a743e50b2a4ef33cea40c81acc36c2c9ebbd321dd0b3bd621864b563031de30cb181891ac612770a94d6062a53584c1d2a03cd0642ef0a320ca892b4ea366fa0aa48093a54890a370b3bc9d27643986a9a08a210e7d29cf30352c341269d95850e5a953f89d04ccad3ab38592d275de0409fe7b3913261cb44994a859de9d8190b049c9d3b0323a42cee2649323eb14ebbe1305)))
(br 138
(br 118
(br 119
(k 5 7 0x415024e9572b262958b9a4c839b881276670b21628d571b)
(br 134
(k 7 10 0x10f95a36147519192b1dca8a12639384eafcaf85994388654885113641cec85a1cda24e85a0485acc388ba49d0b329dd3a1239fa5e879dd274ad5446ce22cc8d9dd2226ca3146913e90f246a34e897244a3216918ee51a1cab21e489473b4288da768329f3732cdb19)
(k 7 11 0x3fc1d0b43c8d9571149c8d82bcfb1985855ccd1b8391b246464518dbd413a4aaae6614451a0e37079f84ea6c969f446ca29595aa483a168293543d2b48c4152b4ec2e8a194bf0873797f0b9bacc8c85ba76562048511943a7646f9)))
(br 78
(k 7 10 0x24e5bbe4ef24685acc858879d6464dc5fd5e521075753e770316616727464b77c8a9464b78194d33c419272977ccc49880c8c83a573354891cb51986885a4ca325333778931bc85152779294149c9533b3699c0ae6d16d26b716e27719879dea3819f4599238693326e536670b7783797f230672dca39bc160709)
(br 82
(k 7 11 0x30c9c8af549f481877a0725206c336836c0cef20628ccaa93ecdc77a4a40d86206779b428ccaa93ec6c429030caa3548aca72a88af545226592829e7791a56819de670912a69a1227728e7667cfc548a92463267c6d870d)
(k 7 9 0xf91234ed0bac8a961c3448832a5b1b2ac9ba3655cac61a1621261d36470d549f49693540c174b7488f53fc8e1a156498e72b41448c3bc0e5b0d3e84dd6e8d9b44167e176367d12b55a362e9295bcb495a069789b2a60e2b2a9213358d89107748cb5095bc358695))))
(br 132
(br 118
(k 7 10 0x4b5199fccc2ca854192a254872ae6b1b2a22f88c89d7aa0c4a9467f230ee4a8854d60e2a42a50e9d1523194f21cee850fe87a56470d12a12b1b4bbbc15277c3d199993343c9d85886bd49f9fe87a545fa1e5147fcd50d4390d4ca1646b3)
(k 7 13 0x4b48184de3293c0c92a4f0b59a74a0a062cc54a1c43d523b883d45667528a87b3e4613644a0f1b0ee3fd361527517cb70ef518390749ca926cb74885119428a6c4ca25073f9275461f234ac344b443a76462468d9348da46839f66a4fd07041c7c8396f473b87f20e244775bc7d2b238689543499a1621e379d4cf91a7566f5))
(br 129
(k 7 11 0x1866550461a820679196741a2aa4516a216683a643fb0d52174b748cb48c8c348858d1b2be8a2bcdf4113f46e8a0653f8df3b0ff4da8b0d52a5048acca52a3239283e9222ce8a998c83696699133654a65a25c3793620acc2bcdea5a0a746192a27a1b4fa42e1b3911b3fa1e7fcb50a2cc1f4da28c9159a643e442d4a7d0695994a6f9c87fa5c7facca5a8c953b05)
(br 118
(br 84
(k 6 11 0x4ad1b0afa2956256f58dc445053a54646505238dc3427f1b4184ed3a8da95df1904f5194adfe4eacd0a4ad2a10a4abe442acd237aa372d)
(k 7 11 0x107519dcf912e51bbc868a59facc939663fcab7ccb420d013b832a0df21f5de1fe86a156624751106f92cc92a568dbbe8a2acb72cc418ab4abe65a911268290748c9796849cad23868328b750c914a887276777acb441c65f24b49da0a9b050e56a28fe4b0b24b19598127514e4cb2527719415de9d))
(k 7 10 0x4ae5a851f22656677a743e849a165a19f251263ecb53a0cf9290b127194c925524de9d5982650b2d2322665a9d7c8852648c9f44cdf29d0b37fa46a689d1064ea65f32d54bd44b5514a94a3d448e5b2719719236ef4288da5a3bc51a96827d25a2bd1ba292d7aa65521669924e8c9de7d49432d0749849a646f59cac77c6c9384cc9e5a15299a8c8d3b0d))))))))
(br 126
(br 84
(br 94
(br 97
(k 7 11 0x1fe65ccd0312f1b0b2a2e7632c8b9995514984a6238cd4658e2a507726c8e9c5160e32108b2587152d0426e12813ad9636cf11d4c4ea1372720f33173039a87f1023a8ca8b52c048f852972979582963e4660e8b99a4e1170725c45b3c90a9636ed)
(br 101
(k 7 11 0x20c4c6a68ba128904b9ce86a713125e12425318784ba630929e370b23e8b88b938a587c0429e160828b1351d44d6ca8b8d9cea646d1708539a9e86cf0e64489d3f84e9130f558cf19e6f4789f9fc989f23099e735388110b40984679bc98a3a84898c2e8e237099a9d485bd4a54b87aa046f10237dac25e3f351f2b7073b59211c66acf13a67a951733)
(k 7 13 0x14f1b044a3d168795e3b4a78d98c9889726acfa494e28465809cc47d31878679394125ca0a94116893b66b0714144cc63683131565354584b9555654144845a0d4b334e8754d4970759ac1c90a95da4cc972948388b5292e7509ac6e2e20498898d4d035d14b4114a98ccd16262f526280a6f3584a244b94aed85aac8b94e22ea580898a9c26a8998844cc54b0b1379888ba4e6552c051703)))
(br 92
(k 7 13 0x214236a15390b24ecb1871b6790b28c67b0d5b35084a2f0b49885acd4e6793a45d0b27ecb8082630985a4c22eaf8593125e36a719622e59abe1630e36cf24e65927166af85833c5e07019aa34618c3538b34e827b3324e1ecb67be44f5262acb31179eb2c8db0d9e4e9331971712140d173cb0e02a52362bd1b46826b1b83a56ab10f95acc8e9358fa564ad0733e36c34a842e72814054aed)
(k 7 12 0x26a7c91b519151db2b0991d5170b59afc19f3b5185f26b1523e4cd1f54c5f83bb5168183e5171f04767e8b95bb5fe14e67a0448be5418689a8be810818aa9c2344d8329d54653a066acf26a2f9414a91f4fd2b8a8b0a054114f3f67bb636c3)))
(br 87
(br 94
(br 129
(k 7 11 0xa99bd171032508137ccc136711363da04b994a9c52881294255129b4c88922ea1a6d4e4c456a948ba9c52a628945c2c53899204d6295120de710ca83a049ba1a94a25160de9d2648b8de5b8b79aa2414f85a1a8b9394f90a2e92a053701)
(k 7 11 0x4cc4192a5c86b40842a0c989cd12ed1da2249d11222d534ba050629c8911754d2b44d343b6c629ceda1889a9cc42648b40b3ce627445c98d4e121cd168909b22f074091748512ed55c2c999414c4388a722d1335127868a72653aa52661123c9cc974c88941d1655d3353a04998b92064a12550cca8190bb616b3))
(br 92
(k 7 12 0x2542668d379329d14e7684293e0e7074ab3d571b042a041ce0e95679da41c9722e85082a160e951093b662494ed4152e45ced83a7d2621445d0533d0a8126645c67cd6120733d99499c1cde55d3353a344a905242654e9212630542a64928999ce2eed59c2c808b723459a653a106415294d4f68d538f90814062e82925196527b099496532b08d9493224a8107119686b314f3182c2d2703)
(k 5 8 0x10b0994589906545a4527031261154a5229395886a349985acc4492229532132218cf274cd02cf)))
(br 92
(k 7 11 0x1f252c7c1fd4b013b483880a962e295de41d1f29c4b60eed7cccc43c87ccdf2528810c38fa1e1e4938ba96022421962ea54e9271f31f01de96957c9394cc49d2c80c9d4b1776b2c20456a0e95ad84b67af92b54e4d49907f9da2ea5808654149492d8b9334f64292a0af924280a953b0307b3fc32a0b074c9215289e95a81538ad13e3694a14a7f83c5c4ba6252bbddb1b)
(k 6 13 0x4694a8693e2944a5169381afc33c1ea616791b8ad250246d4e0816791c40a674f4a84fd9e5389ab3e3681868cf21a9529c4a94f337c89545440a9e06244a105b7c99e8aa048ac0ddec3))))
(br 129
(br 84
(br 94
(br 154
(k 7 10 0x8ca2c8d82d8db1b84848e367fa6c4b91b98a2e433d2828b94e053539d612236a725c53a6d86b12329883aa7c972261245c508ea7fc2446d3e579fea74d8a725c908a7c86624c55b4de12892324c53d90a95170b084a7caf2fe1612d4392e5b618848539b6462128190d4c8487f91c353621283a62529fc41ca547ccc1966283c851701)
(k 7 11 0x8b11b6196b3fcb72d68d9fe5bcf5161ff4312390c6d36a7097236a76187f9fd0f14e29c83a3d1536b1186243470fe4ec8d365ac328aab745c049089b9190921451d0683883106754bd156221f4125c4dc8c93a42a580848d4e147a2a5ca2c8ca5a0a6c514ff4b94152a2e170d))
(br 138
(k 7 9 0x11712384a2e2ce669d1024690e2368d5184dcca7f05f3fa04f911711b093f93385c4516ad12d46c5bc24fe0653fcdc9f92b48c4dceccf0d0953fc6d4a1fd0d14e3fc6c4994e26e651168d3fa0446c4989bcccfe8b40c444fc498fe8b40be55ac3)
(k 6 9 0x50448e8b1114559c2c29e22276c352ae442d6620259d054a2574512e2d8b73fcb44dc243fc6c8d93f46e8a1dc9724e8d96c670578c91a1b4ca7fa8a9586b1)))
(br 94
(br 78
(k 7 10 0x11b14b0b12585832c960225a92c04fe24b0ba28712770142e427b10637892cce56464ef3592106fa2ca490a5a92c04f6103254cd0f1034524a2969b2185acc1025bc94c210190a550521e90c9438a4b45378929b43dc3d215154e4b5054944956345486129b)
(br 132
(k 6 10 0x145308db0507b59a42854cc82a8e2cc36a8b3111ab99a88290a414da51e8b313f91b4dc98c15130b24a434b99a93536925121a3c34869733542c04496165148d925a29b536b1)
(k 7 12 0x4c60a86a2430898c150d449259986122e819ea9c85ac48ba6e4961b0113d3c83d91e8dcf44667a46e8e79289293887b22c8da6cc24d60258cb498832a0c32a2d4a29e8b0ca6d1850d449251733529452a8e2e66a858082148953e168ca04214f64650b59d1c8ca1a1fd0b9ea9411719409194f54a4488b1e6b31ed0b3510da3a6a26b3140a6d4f21)))
(k 7 11 0x1266d04da462a05d1bd363cd27151270536a7411a85c54da43485c5526a52160d685a04b320a9a88123e2244a2ca58a851484a46170509d489191173542d031549ab41073ea4ca715a8110b4ba644aac4499668d868234b35393b3d0a7488f92cd3b2909346884a342450949ab66214e84a349d59c2e0ab9)))
(br 94
(br 121
(br 103
(k 6 8 0x1022e4819ac2c4d6161028da59ec869274cd0b40a2c1032156e5e49492a764e9b044973359f89d4868e22490a9d1620aa727e46521a3c95371b)
(br 88
(k 6 9 0x1eb5951c989317a88151e4b0b24a54e4e0c7471748122451e4a6d8da6c23624d1d0bab8398fb4742e8a49666ab)
(k 7 11 0x5baac4d62e3d5211eb318d8f526a8b99a9c30a6290846ae66a1367a984414c2414da22c7b2cd0b3d408a295b8dcc4fe166611de28b3959a053a26277c148da4e8bbd444d1626c8b40845a14ada6261559318dcd5130b21a204b7055a256f2d25f0d4a84fd133fc34b99a90b09b4ec9c55cce4b01)))
(br 133
(k 7 11 0x8933eaea3c6c8d91b4fa2f4308dd6d061cc938b18d98d2e2366d9893520431c6d9f530ed2c6622748da6690aa747061215633504298e6689bb52e11345a1e4abb50522ef52a62ae5fa1a2699cd512ab20a7aa8a92a423d8b99a93309999c5d1913b217685f0e699a1e4745050b21496ae3f12a4b9453d493c15254e99c90a1ea29ed02b3)
(k 7 10 0x10729c4490750e8e4d666b104943c6d27e98c86a61b50721e89a19351fc44aa4ef99bb4cf0469ed9e808429023dbbdda11283907a2a66b126b0112e25446642859892d4cd3583890a1f531de6144bb55713)))
(br 92
(k 7 10 0x11b12af321619e85c75e6ad059bce7a3cc3cd1ab36786792717262ef049c3d1a4eace1705098a6b4b49cf62347b41d661942a66b075589f3bc549de46830c1d2aab8d8ef45c3e8ef3292aab0ca3dace16ed)
(k 7 10 0x10d2a51b153b4b313746e2e1db37275670b10b3d9662cd0d49bcc56d0256e1a9b9352a44d50d3da36262748294b4ce6a8185b3c4cdea76a1a22ef53b55222a8dc5e1613f7aaa48dc35e614689a17053d47aa7ca92364bd1b79c359eb1)))))))
(br 98
(br 126
(br 84
(br 144
(br 101
(br 82
(k 7 11 0x11b478811c47d23d5627e96a362e48faacf29729ccc46e2e11b2b99d2a25cf2830eb8ba4c2673f33c968f31f0be8f87767c6d2ec30408df3323ec35e840ccc49cdc1947940d4c99c6e2e0de328f29321a1dc798db0d9e8b)
(br 94
(k 7 13 0xa727efb2871727e1bdd68399e85d04a0b0ca1a6633d1f8d89ba3e99a2cde2376727e8f97c8f8c399a2d0223c9712920f3347d2e4788f215168108fa5dd625c8f22e666f3c822df68d9cd4311f4b916c320e8c9171868baacccbb5918629cc38d88d9cd3330d314584b9bc31a9c31a2c8db0cf347186ff)
(br 64
(k 7 14 0x266b955cfc45b3c08ba9994ab1f68fb0e7e30e0e75832a2d9f291294b899a5cce33d16f9129619571d04530e7e839d60cab9679317c9e45a9073ae021364984cd1f55a5cfa24c47d56975ccfc45972cf88853a6622d871f3fc99c1c24dd64cd17177c875a744a51749a673f26661c6e3a5d)
(k 6 10 0x2842567d91f99a5d561fc8f9f697285273f0999864da3e9755c6c475266199e8b08b4f9115588fa0e8c9073fe62791fe476522e507678eb8b97526f9))))
(br 97
(br 141
(br 103
(k 5 8 0x770ea95102889da871724a96138a5c464e64ba9c254fe9b0991769214a88c7c854a907389368b)
(k 7 11 0x959eabd1422ec449ebb43fd7a8ecc48f8b9a385f47d0226dff07222769113b65e292757f83f9fe4463e812c25b656ed3888e91d889db3f147959372f20e95bfc22e231f2e8aca8e88cfc2ccbc174eaff28e7f88baca231f4ca5c4587720c4fe928f97c7da322e656671ea25c7f95a3e71b28a08ff3f4bcbf47e1a26c8c8be979197fa3e970be8fa2c4a8e25c9fcbaa5))
(br 51
(k 6 8 0x4999e4ad173f25625d1507f9da95f72722e959f67f92b83aec157438b838a2cb9838ab2ed2b7fccc22cfa3fd424d8cf2569326cf25f8cf2fe0f03)
(k 7 11 0xbe538559ff2b21a83bece2971765590e4992b3ed2e1febd3b50a1cc40d2b83c34ab25e83bfd332d0cf558fe3ec838f98faac949fe55a652e3ed3b1732b26c4dc1e0679077bfe667da5606f8ccec37cae062527cc7c5dc5e862563ed2b4ca5c2f94abb97838a57331370310ebb83a749492981897294cf0e32917a2e94a95c365e2533306f38cae0e8b)))
(br 129
(br 73
(k 6 9 0x8b9444c4ce750ff96a941ff1d3a93719e8b29c53c5df2529e44e95e8b840ca51113b1d7d8f92bd4e21a4ae525319c8e92b4cd4794c1d165d13a464679951622c7fcb52a474a50ff7ca6cf299)
(k 7 13 0xf94a47940a2c33d167f9f20fa20495a0f29276a3c6e3a29c83ca5377c8329f6228b2ea7c3ed0623d161f622e666f3fd7e14e9b0f9a38989c475cdca7aca2cbabd14e4191b2364127c88afd160be41e5a41e367f0ff5fa0c0debf2fa2d760f27fbe4565473cbad369915e7d87f09693a8da657e835d820cce3ca64fb26e40a37174d89d8cf371330d065203192ea3c8bc6d16a5))
(br 117
(br 73
(k 6 11 0x8b45c7dcfc8f9418bd8c2329e9fe2f5303b994a99f6ab4586f1327d96354cb929b3cf22145d0be994e876a155f2f08b3ed41408a5bee3a5283bc049513a5f4cc1c299da7c93a3e55e8f)
(br 118
(k 7 11 0x8350c9f9cc26cf25789b2be5e1175329a04b1aa62848321c2fccf7da165b63e792be86ab0e6558972920c719a9a051657a3c4788faac559c4a72984aa6c8c9438faacc613f2bd5689418990a23ca32cf19e8faace71b)
(br 82
(k 5 8 0x47aac86a364788f8084b84f43aace25c94c8b9f6a087dcdd1b2168dc353217e651bd1e83)
(br 163
(k 6 8 0x46c81107a0aac2ac6f9991b5393354d0726642c6cb18ab46e6652501a994d16bd1559789b2ac54e1673276868384d98c830ab26ca7aa89ba09ce3699)
(k 7 12 0x14fa093f4bd1b4c91d2334153d1e83050bee528e883db50ba0d0c9795d2368387f2eccf29bee527c90742e835311f559173ec47a3333504b288bbe4bacf408bb2aca708197840cce0e4cd1f8da2c2bcde7d94e4bd072671b45a157a156810328ba5f5590b4d841e6767399e441c85d9ce69d10db188cb3c83c2ea64648ca3d0799a2c214e61cc8c90a8faac54cfe9b2ec6d3359)))))
(br 93
(br 141
(k 6 7 0x111106bd0ff9991d4c8a7265335ecc42665f4097a2543f8c64597d330708f9fc8b99851204b4a827109e5f8279d46586a6506a5)
(br 51
(k 7 10 0x41c632f47caac989f252d4c529db431163e53276a4c8a8ff2028124e0e20d4a29417ea67fa64b598c2c3bed22f4a511d295de938a845a04a524e0efb2622227fa04bd8a849bbcb97c877d047ca63192632d52840a2c52a54b90c25cbfe0f33)
(k 7 10 0x58c5fc9c4462a8592b4cddf571de7d92999cbc10329b1a670717a262933b498af453e8699a94e21567f88386a94949fe4a68699c1d332d23a4cc2fa4e0e172937c841a67153e5075e883528833e439927074ca74418813e5163ec4c5165d5e881262753e5261fc8324d4a29445a047da4e0e222fb3b4a990799a2c76a0c3a9da7ca4c53af50aaf)))
(br 125
(br 73
(k 7 10 0x4da067e14d9e839fc17c33c542db3f2fc1c328651e666cf40852cfd3377a2c44515295de129ac9728a845cbd9e8397502af029a0f3f43879338459e5321e499a9633ea68b1078ea7444494c751628683c74eaaf0a9aaca5a0a22142b994cfcba97)
(br 65
(k 5 9 0xbd26455a6653885266ab266221598da7c2db1b99aaca776cfc5657b150fe2be1627cab45666a5)
(br 85
(k 7 11 0x5f881579cc29427c46869715350d5f0b076d4ca5458206867357941102529db5311d505da94d0e36cf236839494b845974855e8670cf8d8439fa5c388e6af20e67a2d0225c8b10e4590d4a25c22d9e54c528bb599fd84ac88b8a88b67a16221194b96d8dcfc4b95745a320ef6d8db3ddb33)
(k 6 10 0x10b236cf046d7a0827140d64ed2959f5320e8d93720e1759f1b5e91541c4494ecf4089913d0cb618db3e2213f1b1024f5198db3dda52ccc4fd028d91b318bd264564eda9b3ce69b))))
(br 133
(k 7 12 0xce27c45b3ce72713e5eabc6794a8fa624a8cf538a54c5071b19e2625f33c9894a831599894a67a0f334592714aacd0c458ed3ca5a4f99e41dff334b8cf29531262564ff2952a5cc1c528a54c9115a8a576c7e36444a515383c5c296e695a0e8b3b55eab08ea6252a0e9f458ed22c671fe994b91712b8e94a9886f839d483a2d5e93)
(br 153
(k 7 11 0xacd0d2b26e389cc678e25c94c2e67e11f43679da7f90c2047d318b92990627e4adfe9741ca1b3c29906a53384ec8b5e9ff312530725288cace3610889db3f44a628399e8508b3fd7a20c4594d4a565da536231f)
(k 7 11 0x23e992f48f99e8116a5ea83471ea8fc440fa955b63eed14733cefa0a2e768475112ea5d6a2236f51ccf1294456b1f3b4c74310217ccf4c91d4456a20f6f12e83d1c408ea8eb3e825bc9bd1d1f23acf769cc294ed2b93f2968e2941f67e52bb63e83)))))))))
(br 95
(br 124
(k 6 8 0x952647310745b0c8b8ab95bcc17a8b50a2226cbb2528b9889592998a0e8b61c0c266561cc839385ad3331819433ce3eeb)
(br 136
(br 129
(k 6 7 0x2169b11e456168b11b195169916b11f5b9884cd5e36cf23645cfb4d8af1ff2d22f1b5da9446d1515b8db3d16c3)
(k 7 12 0x127256266a596aec42e4e4548933e668b22a988ab52abc2a68b19e7328aab30df6156af79cfc678834d83aa568ba95761f67322e830733089f3e86919e2f9751621c8322c734ae3e0e68bb3d0b335589fb3ca514a0ff0d4ca0c99a2e21df64494aab7993f2142633f4ad0f151364fd0e0ca38a64989a51743516cf09b3d4713fa95871b))
(br 128
(k 7 11 0x24f41156399869893145af42add71d067987038e90733c4e916eb4c8f30cf45c0cfb0834e92f45bad7a6f23a22c1e72986bad3210745c2cf3116fb136398994191f22a8fcbca9c1d16eb5ed1c818f3559761d640c86bae4e99207174190361a9445df62961612747d0755cfdd6ed)
(k 7 12 0x45876bad1e3b1f675a365f12f15647ccd1bb38ea236872f944759fe52a443ae3a30c8b5e9daa10a55d831a64a53b5d62644cd16bd296061331b14a4cbade7370a58d9d623699186623ac81a36bd17675a952283))))
(br 74
(br 136
(br 77
(k 7 10 0xf340c6596c730cf3487f33d32176a565cb4528f367a2c2ee5622d0f8593f7d8f91173f798a50a2998199c9899e3ed56af12e45d0d678679cc970fa76abc3ec753b52e2899d561fc3f99efb3b48b9972d05761d054a19c7f33d331b)
(br 68
(k 5 8 0x8b176a510b3ed5e22d7619c8b65a4c2d4e21da5ac6c8b8f91b22c39abd0a2bde6ab)
(k 7 10 0xab15e4cd0333aec10a735581cd0e8561c6c87a7e0e71f99a36cb12623c33a1d560d2ab1765595e517c853cc48db0c5ca62ab3683b53330e3eab4b8f324cc315e23cab3391661d0430ccb9ecb54b2b2064b8cb23d1610633ce6ab12f9691627e8726445b3e36c34285290b4cd16bb30c4cced0e6b5558529c49fa565d265871b8f85599c55c6c52a2c8d88b9fd9de677)))
(br 124
(k 7 11 0x4544592b578f31d0ed5587961ca43b5562564ae971d197294f586a1028b0e563be2e08b65b0e0e3ce2a25ef30e6499e643d3f61cae1b4108f2e4ff998ab30c8ba59033fe7e3acf32ae264e61e541498eb2bde661cad2786899a2c4994a4cc0c998a74ccf224d16cb12b398a5ca5964f516c38784ace6c318699b2c32cbb2ae66670e655a2e3f31)
(k 7 11 0x1daa119e5a837b2c0f29765b0d4b3113630e0e1d6930eb40d26cf0673989f97556758e821a7994a3aeb1d64595653d2622c734db3c55a53074c9154352d0ce1755647c744790726d5626d0743587415291f42c7d9d7291de9fc75db01)))
(br 67
(br 136
(br 141
(k 7 12 0x156ef113171362b49b20c4b9c58655cfc4d8975583f92f3f61d9c5597611f0bb193d52f3f6197c0d238ad67e2ac2d67ec32f94a11999cfcef18699c7d2e1dd191e61a61a9b67a2c20d3355852d4d7623f312571523e4da5c98a3222e1acf61cbc6790620d365d89f97c5c94c8326c4192b99a3c8aa15560284bb3f2fcc417d1650c5422ca19fa1e4ca5c5391686b3d873d)
(k 7 11 0x25a0935165e28aab99bee7e9725a1292acb99ecad870f0714b87aa332f2567323eab99a1612f4083890b3f55ccdf647c2d519409573379a2c339f24cd164c48b0be7c99e7a4ac3e6677516a7c94a7da668b4b65ebb))
(br 124
(k 7 10 0x11f08b87bb42e61ea5cac95a628c91976ab22e60f330b929c24cc3a59167195883232b91568b2329d99aec0ab38c7d2b053c66b33313722aef95d2d16f32320a679a2c4653b333b63e13d465032f13a8f1424351940bce2eeb)
(br 128
(k 6 11 0x8bc1d17333cc4667efb08cccd4a83aec10b199fbac8b89b22cbb1da5d9cc93858679cc9322abb26df64348f8ab24e3b3f7589f94a67a2ceb79825d331f43c40c5d874b)
(br 140
(k 7 12 0x8d8fb3ad1b52d047591b3ad027fca43ae2eed19e4ccfb4b8cf266fb3cd163cc9b2622668129682ab09733d0276b0e3645c499073f7586724441cebb1a37410c38dcc5772f08b999e6172558a0906559173f40ccdf641c97bec83ccd7647c14e41ccd03171563b441a054f3f758a5083529da5117a52cc430dda910a7759562145d619418689799efb29c53a2c94a6697a3e1759ec35ea063759)
(k 6 9 0x256b576c6c7da569704ae36c32edda9123633c973c833a5c1c52ec32ed6a8115619d86236c34ba84474257338ead556798a55d86721e8daf4838818d94b95c758731)))))
(br 60
(br 128
(k 7 12 0x9945ccc2955e102cf0baa545bcc126af5299e09b94c35199fbec499368cbac6184dcc48bbd52618665cc455986973ac45d963391747b3d020ea0eb0367a4cab05f33e06c38e8c315707186971863ed26558c34db3c23c474ef3f5593f40d360533aca49fc7526eb4c84ccc34b8f345aac61a2e2e63a43e829310f4998681a6d4a26c75a4cab30ddb4b)
(br 124
(br 152
(k 6 8 0x52ca5a2c9b08b29d5ea5bcc4dca78c92786bac29e563fe323ad3352e3e4ed434cc9988b49d2e1ecb0a732e324ad3b2527fb2e1e05f1c5ff1d0e247d2965c3e96c3)
(k 7 9 0x139a5a3222ecb2acc39ea8429d1749899c7c23d03177589dc3c24dd7171033365853cad0732c34a85863ac38a4c9b0ef79aac47d164566622c40a4e2ecb12965887b2e562528b77b0e976127a839338ca56093b1cacacccc43d0d95d2d9615f0d11657c65e627a932570d13797c65d741))
(k 7 11 0x4b8cf3ad0720f7147a04619073ecc33b5562aceb12f4b5ea845398616aab30e3a32cab0cb8787132d2ec35284baaca70cb4bb0d7b310d232ced5c86732d4a5090332d4d132619033ad4e1867565ca6623ac52c6c93a66266a575c5e822564da7467bcc4ebec476925cbac5c8eb8e8ab22d7aa1053abc4c94f1b7992b14f1b619d7311293fc6794f1b618cf4fdf633de614aab33c989069375d065f19)))
(br 97
(k 6 12 0x1de808e24053a8121446d3277080a74e6a70ce9b256339112236327576932328881f48121937190e3119f93a0e3118da5c508775144657b5314d32a830d80846cee959c6228b)
(br 121
(k 6 7 0x26c399371b1195591b2829d27f014dbac33e6e538a77c8eb136a50819496acf80a2c23286be68222c45ac68da9e62af)
(k 7 11 0x98932a0a6719099504e699c444452e19e73429014d8cf20288ccd16505014444ba74294cf80a228b1418c9174660222e233f04ad2e7188abd26fb0f94c84e9dd561cd5e405363e47ccac1c5f35322241ca580ccd1628250972f9282ef40452a0efb21e4449d378508b9b1c442e6c731339310e31157cad26bb1267ca321560be8149c6682264a9a2c45a4e621cc8b4fe02eb))))))))
(br 124
(br 93
(br 78
(br 80
(k 7 10 0x4cc2589e2fa9cff020e0a6f33881a2c832e94340cf6bd2568187399adc4ad2194a2e5f85d829172548ec14bf20b031172eccd169317223a1de6734a2c83828398ff09f1f3dcac47cf6399432fc1d2ac3)
(k 7 9 0x103207172428cccc998a541d0417f1923f05309051072f22e5fa2e820b238a96429912a4650e38821cc31941642b90ef41c5863b2b61899c1c498ff8392f8b8388ee9387cae821864860648441cbe666b11775a5656666878c91728292a3a1dc692c31d49cac92c0e0a81))
(br 87
(k 6 9 0x10d24238a2e10a9599aac4ac4accd56a12a620a4aa4e564bc5549242a545ba0f21998954850581a047690525526b9)
(br 69
(k 7 10 0x1265f88396e9599aac1c4b79484a8e25fcae1a2252b41d050a58f9df21126bf55a644ad038284191765a944ac9eab908619272b15a838a732e3232ccb3343a044c9564289310755a54399113b55681afce24a42fe5699aae42a1)
(br 168
(br 76
(k 7 11 0x21a21cc60ff5cc8426a1d026110e8512a25699a562225502102ab25699bfcb99092f4848715628a550a465315150d25612b2b818954848799bfc408734aaac4aae4c26726695a5e3889ea0e959558faac19d560ff2b47d6e514a9292ae0a4ad7e43454d06813fd0e55)
(k 6 10 0xcf337fa94529260b730a5666ab0ab5289b3584d865ab5271729e0a0c336ab4a543855a2e7699d2a81089102850f645ced33a5556156449ac9521d4ab9))
(br 177
(br 42
(k 7 11 0x14a559844149552ae42555621c8bc154a8109792a5fcac30c64938c317a0919256a9c7e622832b27299cbe22991114c89cc7e66204b98b92b23e9923e41b0c19d565cc5e0a0ee39b0c3f906399852a2ad7ea1)
(k 7 12 0x617fa9421a95559052548752a0445ced4a890995194154ab90812acb98b919485da1de7f97321618c32550a242ff2e41cd2aab30a8425482a06622672f888a9cc455877cf5fea52e6422e4872229517321428ff090a3f3d465fe86a948ba3345081a9839c7d5686cc42552f4166227aff90ae4c299))
(k 7 10 0x4aa0a43a942e4de30a2424893255564848724243c6454d0681c154a8122e4ad0398887409032333388882a326320499c44920e6516863fcef61cac88a333340cc21037fcc423281a99034cdfea50c2b990a64618da4a97e29b052fc62255331c4c21ff311fea514a2eae642a1))))))
(br 87
(br 121
(k 7 11 0x11945c45cc4998a8cae2a2832f8693949d0d3be2e714444aa0ab90a211145c93555a44352b4e90b414a89b22c13b1997a56a725e2967b173c892cec8ca4b2f1254d9253e9172724e29e2b2b82a043ad2b5b94a22d56a1)
(k 7 10 0x81454a710540881ad9ec3c8792e6425f8b5a9f2529c6f82cac4462e27d4241490a0b2529c47a0f1740a6c2de5216e52c845fc4471479424dc8396f2111e4dd6f0540a2c21556204ab9985091540cf442ae440b3d0645490a14b920a1e50a81498b72748f2841ecb724e42b924a07b538d7199e81e5268f14a679ecb79083e91623d4f192769b89b9fc952b82a0606eb))
(br 78
(br 129
(k 6 9 0xa114e79414bf4745fc84205213c85ba05218289325282adcbf50c942dca7408a116e4fd3d33d4e8182852a9c99ade422657f19)
(k 7 11 0xbb192ac26d7a5f88155820633335b9cc102cf558995fa0c408de28516485329314b928a129e5b97e53cae2a16e1732fa898445a845592b5b94e818c8b729cbf86bcc2fd323885cc6642232264f2ab25648632a7408bf29cab24d431f0ab29d060fea709397d02ab7982f99eab2e52717))
(k 6 8 0x19eab04ab3d56790992059e8b132132ab21ab933899aad0d45814e66a1aacf31f090a04ad2e59f03))))
(br 92
(br 93
(br 74
(k 7 12 0x22e9590aaf1114c5daa122246ca120a9d3db0c3683bddb3123f112a88143475a0f1715e24dfe4145aca45ac463f2b3390148430d2e44c450aab1114867a11f33aa3111425ac86563bc7b0ce2acae624add62061feb595cc45ac8442c45122848fd45012060ee57310be3f8ff24ccf2183a643b662888a120b1107f1860a50c86361fc2a9ec88a42cb9692145c142ef8b921242a8c46569320a88c0ccea5)
(br 119
(k 7 9 0x14a46d33311325298681c4455a662949d618b193b01444b1a37312ecbc24d42267314087b224a8a5a4e90323e638da5d3226681994999862ac9927cb4a152c844889913240a5cb1902890ce96a9622224970ce1dd3aa590891224619dc58d3219d6a76a066305)
(k 7 10 0x2a31107f5089357c1c90921416c620a9357bac9093920e0a43a9421c9330d4a4a44295e538874c94b192c66189788ad5030d14a14e4451d5095e8105d4c5fe990fe7fa9642097296363386757a060b03)))
(br 87
(br 94
(k 6 9 0x48d85011224fcca123592dd132113a2460a2dc4ba06431911b98a32465053dbcc243034e8f340d2215951e43034b882a44652621be428941bac48495214818b840a5c957d9daab)
(br 130
(k 7 10 0x40d2624cde4c495c45e69522290931486160949464b2b8189127e67c444186f49c85f6127112253133de69f0b53b5172428ba4e1620c939259fa4df620c97758cf131858a79589fb3df693232246422569321bae06445313ac93bbc758eb488cf5387b5ac0de681)
(k 7 12 0x45c13e2e5aaac41897499074bc77a56671ece6fb0c64190d4bbac19c909edd61f61ed4e7949c0c479264365e22f2740c734abcc4052a41c7d9e72f12620efb2d5572140c7445d3355885818fb97813c8555beccf1263ecb5559425d90879bec959f6930b53ec39cad0a225e6ab4ac44559264f92a3eddeed)))
(br 90
(br 97
(k 7 10 0x21e41ccf8d9428121e41ccf16c7f8da5405d256369998886c6c4c903036790383a3c0e6814c83d90f8388dc859e734aaac21d114084cc160646d1d26290c144084ad1f90c6cbb111314463696bb52a97)
(k 7 12 0x2051181a7c40a062530345d4eeb10d3bc445de4151190a052ecb132132730c69777890932974f810b118d88599a5ceb09990a0276867a1495c7e227313f88bcd2a2150f08923695cc487c1c90b3d2a24298c6d3e7304f8bbac85a4233886445218d9294448dbbc9f90544477c763721a18952232199a5d02ab))
(k 7 12 0x1da18c7b5e9050fe934cadc2070540a9c8b93220290a945bc160624293242b74a8732068088d87ba396e7320e42a75ea7415705296422961a0f24cb3c67a942059f058193b2970b4bd0525f0111f3ba1a416562aea633e07290fb94a5e19e0a13a29c94659bc20b2b40cf6a725a8d87320d3a99a38991bcab23681a9eb21ed3340c8352c857a97))))
(br 128
(br 76
(br 93
(k 7 12 0x1072045293626d170d22e8694f7daa6bd06b30d4a8390222c4594afb8684da32fb20f171f70d12e26c9c99519529d7535e84354a4352f4f77cbc81aa67d9313ad07339074e85b94a670a7c354a5bcb416efba68f553dd683a757a21aa699ca6a75de434ac9db5312e122655286525df74d41d17211d63d830c34eb4d8ab83a5441d168b8a53eceb86883a2e06bf)
(k 7 11 0x1cc9712e67a2c4b88b67bec8899ef31de4860e67849df70d4bb0c33ca59ec976187b25c4aa42cf41c83837ca59ebf45848653074dc0c13a1bce63ee6e13c328f27394adcab4588ea04952524e94d0f3292756f2105a9315bca516bf81865254a588593a3e4eaac3ed0b1370390adc1de52206770de8fa6eb2b510647de610b4596b2981afe1a17eb725229e1a970735b90324e835fa757aeb))
(br 80
(k 7 13 0x27eeb0a5819de79083a0516294fb57883a05761293baedde0ba9d25c54c99a767222f6322c9d94aed7b2f11f5d8f22ec47d7aeb9485d88b16ebb81ca60e95186579762d424cb794c748ac44a58183987340e529d5eafc9b855a6e813c8ab529195e8205d67917675c65da2bc7dcfc24e1624df681903a38fb76a5c819770714f206a73ed0203d9966f47d7a8b29e8e29cfb5b89176bae5321)
(br 94
(k 6 9 0x2fc4a52a20640ce694a6d7eb70a0a32815284190ea51bcb74eaec1f7290cf4ee067dc6642565294a83dbed7eaf)
(br 82
(k 6 11 0x12145c0c9092a22f4153440a1b593c8818c97efb12a5fbcc276a9c64794592146492a424ee33598183ccf3595061aeb13b21e1a8184097f418b941a485fc5cd24ed1740e32bb)
(k 7 11 0x8b5a95e32d3f470195f7212fd5e9317e4a95e2fc26d17212069575adc1e6424a8679f72140d4e32cc33ac970ee29a0f035a8f33ac81b3c40d9e40d6e484f6fb5784aadd768107d9973f33c9740e525d8fb136952fd5f1104abed5e5d8bb778cb30c2c6a1b3df6af2ec6795e5bbae42ed)))))
(br 136
(br 76
(br 93
(br 119
(k 7 10 0x4a4ff2ac499fe284b539956891fe55a94559fe972a2968ab436aeb189ecad2f117214b54a4bd2efb26e4a895bfc2966e98a060a1fe8925c4dd3d7fa1aa590c0c166a6214599795713d0308fa0d4b6312e2948927d0e4227a7b2948f8ab42a252b1b)
(br 74
(k 6 12 0x10322e2fd0b86a06039a36a12496b1f17e854c6567b09395a1a3fe06136492567340d6a08e278bf1f55a2420cce45881a5630e367f106869fe674d88b1871b4351720a434c3b4cae3ea5)
(k 7 9 0x97beca892633cac4863e2632b159515f75397c6ca48b5ac8a11433330c50a0b5b52c5c53c50a964225c4de7aa54c60b032362051246d372368352937414bf818872ae7d86b10a5f8dcbc46d0398afe1a2ad0d46c7b29e8f9ea97142284914191f2fa96428b)))
(k 7 12 0x8b0e64cd0a4b8731164acfd36fb12a2433345890d0c90ccd2e0718d87a9c517212370d236ef13f4492b9891b2371f67a54e6ab08d97e4d9fc4f9de2ac9b4a9cc55a0a4a905255128b9f88b67bcc2544ac9579a368b3d8fb2ac434ee4ac6c8da2d9e4352ec312a33c7b242976183da55365653126240c144499e950ef4b91b67c848d8a4a3d1b4351246d0d67afd1703))
(br 87
(k 6 9 0x1053bc9510209540bed063bc9509cc1606815d8f320679c5d16a520611685975f63ce0a4aa7c20a6d20a818b845cadde214f34a9173b533024a046d216722871d44bee42ab)
(k 7 14 0x3da548d936415212fd169f04a516694a88f0e68710e90a2c9740b0c40894cad6329244c6dde14b1b115272a5b1a04529f622c22c89246929cd8e56ef0da8d8591b5fe252fb4e4b54dd030382852c0d7e1dd03126458f72b2fc24445a96565f9644ad178f8591a6a22dd23294a92946c7fa36970948f555a2cba40c545b90222d56890ce45a362048b9c88dbbc811178d9568b44a9642bb)))
(k 7 12 0x8fa9c539571714a9087d9254eadc4e916a7829292949d22d7f031e6214a7758851db2122e79a95160737d9e7054f8bf4744192145a944d8a53ae4a2dc9f13641a05f61479ba951653c1606af10322d4a2628b768f54c432a2c47e6f632748fa5f1b3fd7a1f6658cb8da9432ca9bad03172367d89161a0e4ae62bd022503374a51b3f8812dd5e225ff038289913252c0d7ebb))))))
(br 117
(br 124
(br 84
(br 101
(br 60
(k 7 11 0x25247931a2a431710a568a6a73295061e1cc39902a722c9323e2616252926650ba56a04589268f8bcf424cba25d7a22e67a4e6e2f65229a7d22e9347c548f9515153f9191f48d3245411e4dc8d3223c711dc9590f3ba65274b0714b92b5389947c4e8248df61029b1028b13967a1e9fa4c4c96249a3e2f0d)
(k 7 11 0x26c19e8129906971329313608167bec41a652e2c49999e86a651e3ed1726428a54b1498408fe93102529328f0a74c8994793c23e263ee2a24c8f8b8932468ba3e1ab121d4422ecf1fd361fc199cd4e45c7729b212549e87f86ac5273f22e8784f6c70fa2894d8e2a43d15434a14a8bd19e8129427b610ae39d34ba9390848515514ba37af4a51378e850a425d9e95a21f4186a4e268b))
(br 121
(br 138
(k 6 10 0x27447aac17e89c344daf6826f09d41879275364bd2b20d5e559f415f2f20c954d92f4351f55c5c9599e4a92b89841abc4d9267958a9c8fa564a8f50a14acad1929f019788111eab29e268b)
(k 7 10 0xbf4645389d2b5171317e576325442b6a3314a44c50e58d162ef51314992a5f9394fd4b04f5595f2f2562e08b9c499a2d462629c5597e992265fa6653d148997f5d80c744991612341afd32504b111f41afeba2fc33d4f53a832b026e8ebf4c94f53c8ca085593649ac6a317a29412c44cafc588f22fe832b17e53916ae8bf2be831310e44ca73c87958c5e730d))
(k 7 9 0x1174645faf49d23e1e6420f31744c5b4f3019482ad44abd7632ed2424ad194c5019f898a273911980a267328b23a8c7443887a193797821abf3fa644ea1a875d8812268f21e99a272f4588123c9b840d061a2bca147c4c3b61e4e62e8a88f22a9d4389d0a2af89cbd26ad)))
(br 78
(br 121
(br 138
(k 7 12 0x7722c8bd442dd174112a2569599905458ab0f2af8b88d16e26c83579e4bf9283cd650523e1e62e95cf54e2b42bcad3cc5c5b8e220b354ec35cf55aa7a88bf17f0316e4ed7e7712f8ca0a8b808a710e5faac93a26b722e3e916ada0a045584dabcb72fcde1064ad844d9562ac94c24ed41095d84bb3d20cab1039e947959cd4e2b42e90ea72ad16a1)
(k 7 11 0x45d0d21a899135cd04898bf2268b4cc040ba8d8b8959861a8c8a597f0d2321cd7f13a08bf4351917f1380a043890526a8ea1a713097214f2b4648c8ef0144cbf0bfa5c3408b30a963249e3b054c8ab2dc2acf65b94e41532610e24c90544d6e1c54e7314e11d53cf4f229e0a5fc0d0351))
(br 91
(br 144
(k 6 9 0x40499c64399272b24649bec26d76558bd44c226bf033d87d4cc82a9c8ea64e74307f1ec2fa4df65392b2ed3224c82a26735cd3495aa6a1919998bf8994d4160725)
(k 7 10 0x99cbcbf46424e4e91c344065f0f11d494f21028b5fc0c8087b24cab07f3daf54207381c6497cacbf408bf2051713089a2e821138291355cbd024cc53c3d9265d7d839c0d2b53d349192b899292f6072550c542f487aac5fa663a4a4538734cc760a23a89ccc99a1e102ad89a2c8ca0a89bec24d2320295a26738ea665e4750d1013b9cc39ae69b51))
(k 7 11 0x57632a52e42252b11295a0576205565fc74808ab7a8ab24c52972bb82c84898bb2fe03450bf679261ac7719e950ba5287749c857222f2f19e8cc4c89a06bf1562e5262fd4a41513a3c85332508b5085d156498ab2fd172f40824e3a990ab8ea0a24d13454475f6bb97a06a2ad)))
(br 138
(br 87
(br 121
(k 7 11 0x2c42562e459630d0a52dd42133308fa6358a3c22e5e998499e4b18baac948ad497020a745eda8d9c889a9d17a89254e43d51a2ecf42e9eb1d03da9e562362f0d13645ab4f222649936a72268b4285e65697a6c46bd40b641a3cfa29c952e92528a8e9ea5d46d8499a2eab24629e565048d8bc34c281)
(k 6 9 0x91a3455a9445cab529231371746a0450a1a226851373d93626d4e459e502ad116126fb588b18681ed426d0fa5098c8b4793311313558631f646ca47da064e6270508989aad02b7))
(k 6 8 0xab0b155a1aad05e9cc8f50b2c2aca72b5024a45baad42103634292529d0d09b379f64cd2353adc2f65286b2cf2bb))
(br 144
(k 7 11 0xa12e4790b94983da854aaf172558ab157253c855bb48e9db3f23a20345768ed929e57699125a59051567d3b4bd9c9334960620a416729298450a9a92c0cda1da5c98c5cd34bd226ab42849aac55a2492a044c93d4750255a1429e7a25255bee3a2ae4a464a1c3dda795dadc11f3c9cd4219e810e647889bb502795385299d7223a76a04b90a12a6a5409726d22e295da94840c5c5297b0fa29e576cb)
(k 6 10 0x813ca9cad2c487a0208129d4c6311e8b89aac4fcd62650e1179e9da8ea0487aac58d030d3caec28313558632dcab5086b126318f5799e48689ba867a28450b3d5b13409172568bc3562af)))))
(br 128
(br 84
(br 101
(k 7 9 0x1294cc348ea6a5ecbc86a6a8e90d5351d4c94d2671d52897246a722c1cd3a4d5165d5ec844097a4653254d2e4787d9323c98d262531d43486a64a52f5171311e5344991e4dc34f221a930a9cd4e64992386a9e7eb1)
(br 121
(k 7 11 0x272bd2665897b15067a5499afe061574b4bcbf9fc7467a7e4a88ca2c32a3257ccc4e97b4108f40ad65e2bc57a0e8ca2e2609d55cccb55fcd48ea52252bf2c4ca25226d62a723e277518ea52993c9230af53ac51317a48d3923f45247514cafe822048ea6494ac56b0d)
(k 7 12 0x22c9d5443b6328ecfc3ee3a10294db44f11e535231976c84252bf4597649899c853f1554584b9f45fa268ba096b3508b9a9294767eed5591d13645af4a99352328ecfd56ed42890a951d16a24d3a22699aac935793344ca545cd44595eed4792948449a4281c742fcab9fbb53307)))
(br 94
(br 78
(k 7 10 0x1ed293cc21d76cb045afcd20bf819bc2fe068b94adc8aa4a32e9214e37adccb94a84658819ec484ca3b9cd6eb921a177278290320d7e0eea529ea725ea7a0ebb11335adc41afe5a20c6b1dc1cd96a712329f2f329ea83aec5d8f51dc6539916b72fe4299)
(k 7 12 0x2e45cb2c50c54434aac842de1b2d4c833c8483cb458a5a41e42af5ca1448d134948d416720b19ca6c485ea5f9052fd36b713617e9b5ba666e24aaf136cb09557840e72bf4dadc2dc7726c5bafe722948297eb796a661a1369932c50d13828992069b22d7e15e4cd542ec9b1ce8705286422bc952864aa6c40d36bf96ade5232c24a496427b50adc899e644d2183abd7291))
(br 129
(br 76
(k 7 10 0x16b29534536421068122d7e9d08507747a449da685ac1c22d7e2869122e424aade532d0911625fad6522743cc869a0a74f1dc3c96a9b08b4888b4e96abf9284e8bf5aca5e70d24242889adc45afd3a2dc459770726c4fd0745afd6b1d)
(k 7 11 0x252b909d5ca9407ea699e9152afc5797213abb252af2d49aae51a1228f274b952c1c2528ea054e24a8ea0493578af2d4b94a8a112548a94b55fbcc535222448b528914351d275024650713994886aba9aa369a8b8988e9e44889d2d503591214b523290f6b94a8205225aa6c13a8d206528b5fadc21b39535225a92d0b9579f44b652b58391525a2049326d5ea70478bb294dad5e6b1))
(br 134
(br 121
(k 6 10 0x2fc8b2968297e774ca748f8a720ab7294b12665a29cb1116af0eebf17f1314e2fd4a58c7e720bf92a94b18aa445892d4c813d4e47d3f5594c652fd021398291394a3467a3e89a6516b5)
(br 101
(k 6 9 0x8523e4687990a4453ad45296a8b0795d88fa2739488995a8a729444d6e9945994469da1275d9e48b4c9629b2525c9214ca0a16e528a55d85ba653a5acfe464845ac161e77)
(k 7 11 0x14ea691ae4488774e8bb2d48b0d64788b29d3c2d49d559dc1e5761bd6a9b04dc2d6abfa984d97eb54b646990ee4581dd224ec161e7da1642c13994a46430f04da45da4a97e58c9ea617e18d36951224e96a2d49d4c9de4622c4a851e729945afe26b7)))
(k 7 10 0x2e44bcf2990769e5762532d252ed489054eadc1f65224d33495724cc1c204a5838a5658ed2950714a40b2c1f7372760a27483a9a7594953073372272976add2223e4293aab25211e4d9e429995da4eadd328b)))))
(br 118
(br 84
(k 7 11 0x44d5638c1c2a2817d858c2c4389ca0d630d14e44d568525e2ac39a9d6289a663617e9923686a1d1311397a4d5a055d04919ac4e0f191197d88317a679ccaf1f667a6c5790f7a8af33df6ab10f5895614f1985a3c8f89b7d9ea26c51d5954e1af53c89b0e6a78ca663721)
(k 7 11 0x196bb24a294ab214998d9968b22e23cad32c56997174884c90b1b0834296eaf1392547da14998d96e11940a36fb2330d65a4642b117a089c1d5ebd25e32d6211eaf8284c96f05196b186883abd7b3948832d2e5dca432d0794c5c8384c99e9765c356ab9))
(br 84
(k 7 10 0xbd1f4b50fa83a1a8f3cc5ea1a9922a2d61acb0998d899132a7798933ee5e1e68129446c41bce1a995f84293210aa7265e624c4ca3c42a9d970d58c6422ea51029a962850a98792fe474786a66361628f252ac926990635e8e65d9173ed335590d1f71d499c60e21a8ea643ca945392e458811c452a8e4350f91a644c9bcf2bd27a236a7868a75eac59721)
(k 5 9 0x29c79c5c32d6a2824ade6122f394c5479996b5868cb1053ee3683c364208da5d3265c857ab1)))))
(br 129
(br 124
(br 84
(br 121
(k 6 8 0x1112fc98a02445014a9515a440587455fc7438888a2cc34a9112c54e29e324cc4a97e9d079a59625fd160315)
(br 131
(k 7 10 0xa2ca490db423e229488f90a54959862744ed15214a51713176b92564d9762b49d485f644c33e6721458ad4fc33d264d99c428bf56a2c9092a22d7e9d61cd445849a3c499869d3c8c34a81028b30eae9d5f85f9c45f88b89ca6721264597a712273917eb0893508a524cc3266029da288ba6c4caec52e2e8b049d0e525cbec4993645849916714eb0e431d)
(k 7 10 0x30d150995d88161cf45d986bf071204a19c9f626f3117aa12a6814589315387a2d871314e7fa6e5c9f630c4786514f19a2a2e26144c32644c9168f4a84dd347d9368ccf5622ec8b116ad22e264cf45a3d7f11)))
(br 93
(k 7 11 0x5f96e2fc82ade521423cc95ff1505d2f46d5b88516e7916eaf0a583945415295b9b43c8af42c750213d3cc9449656b77f88ea64529b4af5cc848285868a815f8bf3fe42272a8a0449afc6191d40c155a136a749445542952ae87c148c861a54a795a864164b215b82f9e4a10f25cd441ec935091da8a541c49949afc4093230c80a84998e899528995cc860e9d)
(br 78
(k 6 8 0x90a6df6b705ba05262dc4856ea14dc9445c3eb3d0222e81404a117b214dc1c4090651492c14f61fc3cd1536f3)
(br 144
(k 6 9 0x1450a3caf458942a50a2368f2931377d8b93d8512851f1116221467a527b4081b4a245c7d3ca4d1e5cc1c20b25959372bf2b20a5ed2d534d882a04794589b254a110794a0a812e5f6b7)
(k 7 10 0xa11264697a8f045c1c9bab62622f379ea041e72b49ac42c4a13688b09b589b5e6136b703894f2ba2bcce60f224a889b66ead136415160f329415f6b709b1c68af34089b0b1799844d8931ec9b22de67929a88c3c136a19288d515e611695889b51f15)))))
(br 84
(br 121
(k 6 7 0x30d2919e33d2661c746193221a8b67845a3cb952a549193b26e2a30c9b52e5ab108ba9616618c31173fa9536bf)
(k 7 13 0x23c8c91945c4c4c9860cf4ccb5f623d36b122a5899e0cf4596b0d0cb2d4c82b72767a2d1ebf18633c9919e27503350a29752d899332672d5fc444e89d5fa421d448a665b2912954e2611e33e53355faf41e696276cf5f92989a431d458bd0bd909622c56a17a52c84bf2c62e8f24694a228ea65364a452935475024cc844cafd7707))
(br 90
(br 76
(k 6 9 0x2742fc67bcc4b99f399485d9373f2268b88c3412a89a43079488997f0d0f69588cb433c94a8b07458bb26cbf9f94b117132fe5a176bf0f65d91640c1d3a17645c1e431d)
(k 7 13 0x1e479a0e2fd6e3cc22d7eb746ca4116bf468bf86c44889298ea8479822e8b83c4cbf446722dcf244425576458f6486c2b73cc79afc2758626a9dc4c9dafd16484bf5dc1e5281026a7b83a3d8623a4a9ede6b912e0979c8f28f0b64a4e63cadd36b1))
(br 93
(k 7 11 0x4444e936b72522f5294e84ccb5730713a5284ecd51d2f4a1ca50229572275294744893a13b4d3ca9494a320f69d50af56e0f24ea944ed344349d52a46b713a5cc1d332104ea34a513a818384093aa50934ec1d32bf)
(k 7 11 0x14f11658c64bf11a4097a58a6c2e445d26b14285897e9326c8f1ed231128a9493a489723d85ea5288a44b14d91d2352910247a4517070464f6fb20e8b898535f6912e4949078ea04a51365caf64222a49bec7da6d62b70a51b48ea04f62951641c5ea6d2a17a234bd36a6d7e083a287396c2ca2a2a36a6d62f3)))))
(br 93
(br 138
(br 124
(br 101
(k 6 7 0xc63ed7a2f6521b4550c65e9e5fea108922cba0e699a2cf2528fb1f68694445a667dca486c5d26a9)
(br 91
(k 7 9 0x29c92a4c4ea22243294081ed2a9d50b0c284811e49d6189330e4efb2523ec398954ea857b231fe485564a43592aab40836c8495509212424aa8455a053a4a44994eff14e49a7445895538af7daacf333)
(k 7 10 0x48cfb2a445e4627e8745df681053cfe66ff08fc748d12b3d061c752b2b11d4abed0aab10f8ba4a19d577d91f1432510e9290f50a232b0813fcda3f8ffabbed860a797c352914e4fe4aff9187908161a752910e10f593cbfc3c845cba934ea527fcbe66ad)))
(k 7 10 0x5597623213bcbd093242cb5284cd231fe949e642cb5e82d50a56a1cbf88aa47785ecce0e48452a547dc1491a66bd5b886a3486a941166b21d3abd6588ea948104ecce0e65c5c658b799bbc9982553b234cd6e20d96bd5082f45597f1199c1c4ec4ec5d4a1ff215eb2d5301))
(br 124
(br 144
(k 7 10 0x2f45e9c53b2361c1c2873d2f49d3b6562e497cfc839e421c931cc6b83a76469907aa75861da79276861b49d3b5262f46d14e8e9e453a029d91adc4c926132811e44cae68614e8bcf44cd444a4ff9e9e646cb)
(br 84
(k 7 10 0xb9a8a1c4192a9918643a8655c4ed0e7aad0ed95886a6646126ed29a76a6b331da0e69d4cc8e9618642933232e4769321e495a1586959ec1c4588b768ed0ed43c450a5744ace691d148ca7a0e6ed9589ebfc83a574591d44399069d4c84c94c4c894d450e6315e4e90e9356cbc458774992a1262975191c34998f591898d34f549cf4f2cb)
(k 7 9 0x2bc408f54c9ac30cca4ca1c15a87408f50b799c74ed55849cae1a792021031d8ca5630c61d0c49cbd5a0a2c06668b0e61025f49a64a2a3a204952e67a82b0e0e4bd430519ea0ac31329314e29d7a4bc934cc8c97a3a06b53a0439926a19eccd6e9d)))
(br 128
(k 7 10 0x1da52d2f9aaa521040cd4ed484bd83a14434a1bbc4eaf52e4b445a742989da1c2c97ccd4a2552121a4dcbe46444bd4860e991328389d5297a3bd0b8288122c1da7941c2c30d4a4353213a995ec8e42b711a52891c3532294a92470d2f65e2869193b350794b6462e69a991265368645e46a52862650d4a646bd9089d24c20d325cd0e0acb)
(k 7 14 0x41c5eb2c7f91b91891c6e3a9954c847788b1438d916999091b2648dc85531112a415de14b2b2871b48e42132b546448d3246441a956f21509234644ac4351941820cbe3cbd6471b90a64ad11b9089fc6c85485eb112230754810739a54ef5aa6572ed))))
(br 128
(k 7 11 0xb7264889114b99e22d2189aac2748692377a64d626425d5307559362645bc54cf22690c1d16c31321868b8b91307726d324bc8e1a1732112f052c5de2267509744d3f22e6a4d61a8122644e1a990da26e1a23c9b96ac552cb)
(k 7 12 0x1dec31022ac9777916cb065a058648d3258aa461996242994588da64ab132c3778ab1335588b2ad1b61a1c18c7365986b154c44254a98893320f13089a5ccf54c843d51221695c844b8e6ef255325c8b10b14852f0b54c45560ab26c8b2b553071525bc841732b4a8f55492377c4586ed))))))
(br 118
(br 90
(br 132
(br 101
(br 119
(br 141
(k 7 10 0x9707f4c8bd2647aa1d2e531624d8b13f9762ee86630ab54e1a25ebd21cab7a89712aab5c8bd50955111a6bd50d1ea4a972485133d1124a91753642a596397cc5327312e4c59e27a99a24449426d5893d3d5311114867a98a24cf0da3ba5d32a3)
(k 7 11 0xabb09ff4b44c7c5588951c9cbb42c5193a40493bd4b715ac315acf488bb0cf61a2c3287921d127310222586a35091723a8bdac4ba4e262599cca38bd4c4852f0b4c8bb22e226a6a35881b50ea30eb2712e43b3c54d0b3988751a657333))
(br 134
(k 7 12 0x20a0f1b3ac5d8be5992e7586b1fe0f5312344cfe4d98644d6e772a6618c3918772b6272717623c8725c40a8ce22462b636c33f89733c8f99eab93ae42ee4623eeb177234d8eb44d6e26273262a312f4b8bd67c4c1ad2e2632f5d83f9dd472393a641dc8f1fe4e07f4a93f4bcef150e25b8fe4d9b454cff078d8214c6a32ec1dcbe1dea27f26c3fc9e4629ca323cb726dd6b1)
(br 94
(br 80
(k 7 13 0xeb1fa9749c3ad2744c4c7e8fd40c1c31a0e3fc8f2a6734d81fd765709b93a3c3196e18e9e4bcb14d9ce9a16e5db085d92f0b0e6b717639a6c44d124dc9d321d699a96a9c7c54e971b24282c9dfb3113211339a66627f84d1b432936839766a0ba32c85fb010eb02ecd55345e629f9d71b3989b42d2e45c1e4ba3aa0f1b5d898a9a46e7e7313f8db0c1fe9a67c4e4f3d)
(br 128
(k 6 9 0x3bc4cf5136479fe4d2662749b7589b27eab9390b10efd4ba245391e4dac44d9135b8bb85822e26318979127acc4e75327a89ca64e99)
(k 7 10 0x4843acc63f936b113649d5615345e729b5880bf27479fc45a6c278e6b74ccc441d629e8973ac3bccc4095707176a8ac43f9162cc8b3987f5da66629522a48d5345e9654cb728698c9e5e48e4226c919fc4d82fd351f275885dc8c5da6c27e738dadc8dc2c22cbb318b1484a185f2dea73139c9d32f5)))
(br 89
(k 5 10 0x11f3fc8fbacbb1d625cab04a602a391a26cf38cd483861957333ae3efd1770b)
(k 7 13 0xb71273188549d867f0f61ed427307f4ca8c7f9ea3daec7a94297132225863d42dc51bfd33318d893abe892dc0e62251f3da6a629989a2ca89222a2509cca32ed320e71b13d47936eb2ed622ac15344c9d9e33d4e7314eeb1d65399ebb24e41d4b3ad272467ec7c1134338a4e7ecfc9e2152747831a84fd101285127a9013d4cb2767a8d021d75323c4c66689c9c264a1998a151b3d1717)))))
(br 117
(br 134
(k 7 10 0x11747c132b9a594b8e8a9c3ccf16740ae62e2a63ea3087135a5a54bf5984697e4a61ebb11e4f88f1d48fa0552b951c1c4b8e62b4b96781ce2651ae66a2653621c95283132c4224a082ace6c27167a8d531b0a5ca61e8d8a5cc444c6e26b7)
(br 139
(k 6 10 0x9b09b98c6d073f49a9fa146a12b552cf0a32cc9b978b31464f838952a5077aaec28dfa28cb383840a8c51ace7212a89aac9ea0e89a7c7e9134cacc7ea8ce64bca341d762b42ae268f11e4fa8d52b9)
(br 94
(k 6 9 0x12324753202a9031ac51213699988a97ac6c26cab54c1c09b97c6e621471672fa4c7e02fd21e3d4a1256362649125448a621ce028915339a8626b7)
(k 7 11 0x9190789ae428d2a5697209f51ae467ab6262532308f67cbcb7253071378ebf60220e8712aab22c2ae0e284f54050a4c96e7312991a3617323808b94751b12a5cca60e15a50b3cb98fa8e7ea904a50f3f83901879292932f42ca4c3d3223451a0e812522a63e15285a0692995f88fbf4a321e8f88fbf50ba4a6572b3))))
(br 93
(br 141
(br 119
(k 6 8 0xc6b12ac5c92a990f25092a254ad9993151c544c53d4c9211733d9989951a5c205325087956946cf)
(br 134
(k 7 11 0x1869741c53851244b1246994a8266a2ad5c8b90872ad2aa92c415aa991a64bf3f12a4d95a5c96226c3892a56c545f548912c56e2e4951525f4ccbc30ca32652e282a9147358389927f5109548963350954295a38932a991c3c28d524f572cf)
(k 7 11 0x27a995c95a81146cf04da6517211fe4bcb9936ff4c84c9fe2e951322652abd146508875c81ccbea94a85194228c9e9cd2a28c875caa67e27e9512ab91425cb3e2f07121878264b13f84cd0cb790a545baf48a895838b72c48712a992faa67ef5)))
(br 145
(k 7 11 0x4daf44dac6b31365e89b599530110f2cd370d0a12e5662cc3b936a9152265672f808a97a83b936a90b3255369986a8c8b850e529509939aa5eb1119e265662cca97a92724499071b0a82a986ab40e34521e67ae56612b293fcb92f44892a50a0221d72b39a82a546cf035a049e284952a4febf8b8bf1fc5894b38cd41c562255329b071a8941b1858cd541a5aa61b07)
(br 133
(k 5 6 0x90a2f43223151de971017e95a4745fc5d1126280c8532b3)
(k 7 11 0x7e946b33d49092f146b380bfc7a946102a3678fd1ea5fa642049143ab4878995f99ea359c5c4b8cf1424bd729712ab37e8cf2545992f2f5696e2849d14256a044b966ff2e546ef0ab21d7294a2a2b494a8443ae4558a325e7394a567e5e84aa344c901254b943aa53513a455025cd256628c509614a52a21ca32ce0221d732f1424a8a35c9fc4c8a94383340972bf0b33887f5cb3e2f07))))
(br 97
(br 141
(br 134
(k 6 9 0x11a3ba1c28a544388f2b52a0eb2751ae4458488cfa0ab50e4545c90f448ad67d05465044594643956571fd2aa920e4d87f18c9b2a44dadd122a4f526c3b953073884b8fe850fe8f2dd2ab1)
(k 7 10 0x1fa4da84f50f5a19313d50a4c47ec7d134ba5421512568a12b59e4f422e670f146cf83889a249514650b3cf5908951469ea8451ae445ab45c92a588959ec1c5b8575082ba1d5a21ce215d2af59faa4549351fc58a6e62163314a849e624dd368f12afd509eabd))
(br 153
(k 7 11 0x1725687fa8cb73baa4bd2cc4555a5b88907521d12b951bbc59844972ef519ac5196e41c83a5421d66ad4887119eef16647d074ebf54216e4053d5260e730e2508b341d5a2b4a344a04112ef41e7a41e02ff54a2c7e97a2b44aa025cbf5663f444a8c1c4a34493f0bf0f4ac1d52ab)
(k 6 9 0x1ed4b21e9b0adc9c9b41e1a1fe86a6d52a3055aa515778ab22e1e0eb0d21a7b222ab2a68690d5b886a928956a228b938ef08b4eade9713)))
(br 89
(k 7 11 0xa321e234b9519ec5c99e172a3a18a30a89ad46bf2e51a54d2c4c886a65462657a9b05ca5c7b22d3233d5a234ef2a6224d4bf33c5242e6973567a3455aa60f1315e01ae7b571ed5e3be1eb98893110fa58af90c04bf11f4b87b57ae5fb0b)
(br 85
(br 137
(k 6 9 0x25423d52215de890b0cc448d3512b7087a25530710d11e51aa44d5418dbbd123bd5acf1122a4939530d0afa0bbe3611267c9c8d82b6928933e4eef8889721ea945e0eb9)
(k 7 11 0xa6a2498890a2602fd1fa8b9deb914e3bca77a8a714321562ef448891cc2626342ac52a2a490a7a4f546ef2b454a42112a9112ef51c359e3bd270953d86b4c9cc77a5ca910d20f1706b4cbbce74b4148b9278687524e890ee44a5dde1127554a8d731b))
(br 81
(k 7 11 0x1291293dc84458f7171330d2960f7278693e77952cf24e41e960e34b49c13e71a5a4f17434f6b9038c9e1a4c44c64e9cc35de2261d4817789c9c5210eb4186a240b631c4d0244c3a9030d38ab55224e83c5c26662ef09ad5626838a70c7139eaa54249c93c341d662449114bbbc50cda1c60e938714ba7c3aaa5731b)
(k 5 9 0x534e6a1a4607393cc4a9c05fa242589de8928426562265420e6994acc4589230e7314cbd636bd))))))))
(br 117
(br 128
(br 134
(k 7 10 0x43d270aa5c8948639daa4b1cd63e204949e4679c64ea32462733526e3e1621c5473993b2c146afa17394fe3e146a99184dc14b12fc53e0a5897e7313f5fc8c4c972544f233ce2a30f245a922fcb9a2c4e4f11)
(br 94
(k 7 11 0x5b85666b1f7ea2491a26399669914387a26112549631f25b13838449594ac7dfaab16e14e4d89b2b297a25662cd7f1f7ecdc4be1e91865c9c399964ccb627532a69f92f2bb135b8599371f0a9a465b136584e4e2b316e54c4e0e27f432b248acdfb29)
(k 7 13 0x8991f7e89d51ae44e51f43d462dd07a8841e268fa66732041c546cf45883a1c47511a196e21e0eab2668b097d148ecf4998891d7e843afcab838bf5b9cc4464e8fa5e48c508e345409562847112b1d12a553d65227d72a39faa4264814d48e88794cfe0e204275332d1074cca61e2224a60e7ea2441ca340a52a920e20f0b4090b3f53a995f887a3e9926aa35c89fc749ac4c525fa224b99ac7d96b3)))
(br 136
(br 134
(k 7 10 0x4fd390de4ad375109595a26b72268da730b05da544ac8d7e23ef551845c2e2727099918b79fa364ad1b2368fa8c5f996639c8a323c9f2369f96e526a29593ac4938ad087519627116e2fa567e44d9e47c226a72713f56c8c93c4c2dca39fa557ea92568da468f8a35484f95e5fc8c9cc7c4795e8f92b1b858479133d9be4eb9)
(br 84
(k 7 11 0x11647bec23d1b50d5429c5f4091e29d134488d9a51d5088d9a51d4acf49c9fa1468123d42264b723cab4752a20f4523d5b491624690e254879495607140a533f5fbd47e95a33cab47818e7efb25f071567ec7d46b9)
(k 7 11 0x204f52a68da52a10e2415fa49cfd3dae433e4e7e96e2256224f1325249d966309b94aec5d9cd3227c67a5cbb5ca5423c58aed2a7a88da54bb4d89513632e0a5194958bd64e524a4a85fa1cd270c625482a7a9f3992d4fd2f47d46fd5cc5c12b5523e4da86859fb31136859fb49216f54c8914148992d9586f83a350b067959391473f8fbf572b3)))
(k 7 11 0x4acb38990710246d1485cb4598e685ce465947278b92728ccb0b346a17070734aa264d5471b8689927c9aa16b37e84be366588951c5c102a39cc3446d3e43d6624f3986c141470d55882aad662753925d3e12a4f9cc9c87748913a8acd1a1469f0a09dc2ba3d46ab54c1c518a359882a7a5190595a7c55946a98d859d2c59cbc41ea250a8d3d8bbf652b9)))
(br 126
(br 128
(br 133
(k 6 9 0x579075dd0c9093d32e2e98a0f3310739899afca541d162f44d997214b85fa957753137438bb4a8bb2be422245da657e47d0f21e57c5d72b3)
(br 125
(k 6 8 0x52d9ea90c3b4a6267c842264e14698ae666ef1722ec9fcbddf1108b9f88b5d8cb1727b2c622d7658d5ecf398b927e21d7289112409525ca954717)
(k 7 13 0x9722ea512f3b97e4a49d2e61eb305ccbc5cafe2f070a3243278f883af4ef10794972b387890a5c77a9487acc5c8b3949358fc1e66c324216645ccc7788959d2c296814489a89d29729a4a2566a32525084bacc1544140a8c51d0ca99573344c863e4fca5c7cbd83894972bb044a2d673313f13b47427f4990a736d40d2c4e50247a7e77ccd1221c4cd0e815ca8e2ecb)))
(br 92
(br 136
(k 7 10 0x51bec2ec7311b4494a9fa8df71711f4a9521564ba5596255761ccbb176972a5872b12e398738d92f12e52cac9e92b1b5d8ab2ec97658fb27a98c6d460bb52cad86ef065c7e662be164fcbb082d0c8633c3e56b3)
(br 152
(k 6 10 0x4b8e6ab236bb1761fe36c30972be164d6360e31b51a7c2ee3a2bc7309799b2c4c8d62652abb1321025319489b3942a38dbbc19cbb95851cfd338f8bb2be16b3)
(k 7 10 0x11f43ce6ab12e1ecab83aec4fd073988da1e7b5d88f1ed2ec30a8c1d464d4a37da7c2569fc1d8641cb0cacbb13f4ad0ec309fd84a183a8e36a91074f63609539aad960fecf267075d850912fb13f7d996142a98dc1d471705d9973311f4b9773b8391f2a28baec82843439174c8f60f699122ab33c3e56b3)))
(k 7 11 0x1864b9a51d1f661956950cf284d252cf44851646dde59917176ef176b35681df1f519f6cf26267aec475315dacd2a11b6789fc7692950bb28d023ed1e2ecc323aa38dab5520bb30e5627f3d7dca49116622cc318681a4a944aeaa4de931d0bb2523cb0d2a42d664ac97bed1b77cc54311)))
(br 135
(br 128
(k 7 11 0x5c88b67acc2a67e1533d598bd434a92cc86a6e46bb0599531367844952cf6183b9e459a64b9136294eea95d8b319ec30ef618b31363baa5763bca95cc8e72a311242d1330d4ab70f514b175d851a86bb59894972bb91891bbe1711033ce28b6192d22c94cfd760e254aacbb045ce4e2c35e81ecb2274ab38ce4277394e92d55a248989d91a6422691113489c66a48d37290ab67976a907b9aae56707)
(br 136
(k 7 12 0x159a1a55762558650d6612aab85cac256bb15695b0d5212b94a5426d422ecab54d256707142568ab61bbc26491aa42553254aac2c4a1a652a27250e429977890c8d531b5d8a1a5495bbc40853656958d92b55aa586f517661a2e28d5241c4b51a54cad0b59859c2ddeb9)
(k 7 11 0x54c6c86aec254a956b0c4e61a43552a3146b30c3246bb8692b12eab2eca89515da3566236c3146bb13346d461dc389ccb099e26ab54c1c559493bc48d32955d85ba54ef1de5bd25860895b889c74a1256373d146044a2d2ac344d6e8dc344ecb7618b75d84c946255873f08526577238dbd55321)))
(k 6 9 0x77c6c4adde409499ba367924e5bca47aa1a12b0d3d56e1865ba8440ab49593f99a362dcab9089fa357ef588aa42556e262b09fcf50a3388b30d255963bc54bd45592b3bca98da5622b1)))))
(br 117
(br 92
(br 84
(br 81
(br 82
(k 6 7 0x13991a3f0124e8d93f46e3e21f1f3c92346c8da7f1fa0c445753949d1b2191704f9cd8cae9fb3f46e3f19)
(k 7 11 0x1412dc9f2b48ca827c96e4642aa128dd05560772a9449f56cd49a883a362f2ec3c95e5225c5729a778f94d2527f5b8771fc4fe227949a5446483a9b014467e446364a44352c5360335a883b91141a7c13e3bc1e5241e0229e2293a290f47c43d2f3b8a0c1cfe9311327e3fc1e524fe361dc9397adc3b8f241a7e1275))
(br 74
(k 6 10 0x15149a37294045592709202fd14a679335592b49c440ff1149ab444cee59880c9d112af292521547988cad26b7)
(k 7 13 0x9f24c888939790711b11899115fa3c43511289560e71146926b712688ab45d966234ad4991911a234cf2ae368f17a1cc932f4a25591ab708bc1ca0cbe12ad8984fc64fd08da89fa8f2b44493a46956b75fcd446545899455f8ab1cc89a32244934be124d52f8097424e2279089c051139afd6e14588a4d5a750bb2ac933ca32465fa40511106bf4788f2cd6ea5)))
(br 78
(br 132
(k 7 14 0xb144d0d4f91f2c45bc4d67550234b7899ddf211fa5a8cbf1615bc9738c4c8bac53e19642d325bc4c4c96ea320eb1598839967f17efd2dd7b451665e859adca5a7d4627c770b327cbd8088c914654892f4d0974fab6262dc44ce69f2f57e27c83a32b320e1953f172f56335236898cb26a5bcbc5bd5d9b9355765f195997b0520e6592e2b6164048fa4c599963daf5fa16649ca56e95)
(br 124
(k 6 9 0x4068a4065a2c4ad33e6a4d6332f21a4652b2568ccbe1e2541969b3529a94a1b4589adc2dd7e8b83b97f27899192330196c9496850a5456a8e4a14a93a3ea32fe32fd)
(br 128
(k 7 11 0x44d6f2920e44d6e65855519d48592d89a4f0512a2de1e3f63e21e97a3ea32c5058c889a3ecb25e8991343ce6b79aacc8384f9fd9649c25f35899cd6e20c92c2c2fe6b1f7eaf421620e4e9f0a3a89dc13f2751afe4b0d)
(k 7 12 0xc2afa4e9f09f6596ebd2369292589a5f174340b74966b134f84fb2c3d8e6b75e90f59a1b05286176919a8b326aaea1a599cd6e26a929355197e9f146b31265ba56a30712510592af439cae3612e9f12a82acc419664baf60e4d4518a3a5c945e87b48942958bbf425c9a946912168bac48ba4a8595d838a32c61b5120afd4f8b7096a669ad762613e834b55d519630741447d4682bf56719))))
(br 126
(br 81
(k 7 12 0x12594a631b47c4a53541c9ac7c52c66c6415454d5253887125a9ad9c4654b514953e20f51494a123f112a2489428fc252b170a50e3258b96323288cfd2d048d2d2b098fbe4528bb928a50a5c94d69f8b830a549292a3e4ca9f09e1567230a963eb3)
(br 93
(k 6 10 0x444126af9795342420c93246736382833abc95c443fc252b17052afe322562ef9082a655e52535464338992349157c5e5eb3)
(br 87
(k 5 7 0x1315ec6c4149541c5c9e893829054f90b107175e92f415673911b5e9f210549c1d6697)
(k 7 12 0x45cbd16e19433974195324f59cbc4655620f39045399272b20e84cd441d268d4f84f29622e95a0f719c9f566262ab2564ace69f24ab35ec145b8612b32711e734f844c9c610c244a0c339cd5619cab2dc39a7d66950633c883a36731113ca4e0a4251b4166a4cd2b4a84bd318da1285ccc42497cc63685d4d7a25b1f1334ac25f212b071272f25a4050932c6735884956674ac7d6697))))
(br 132
(br 93
(k 6 11 0x82ab424c9928e5e65c649ac1c4a54628e2e45d964d60f0d26a21ea326b2f3a9114bd1af90a35890b465322168ca64ea25e9946acc15a8d9790b88996434469633fc5e0e95)
(br 75
(k 6 9 0x1f259a341493cab57b0b21647ca8c4df26511b5ec148697a434b346a169512f13f1b518bd6589f0b146acc58af49991a3fa560e1fc2823dc4d3e7111b227074f97a6111a7c92a5ea455b35)
(br 81
(k 7 11 0x3fa8e19697130eb2313927b472286156c6c3aa322b5391c66a54d5b2321966a714fc5c29b4b21e8da2f392b66a4d483a36b73ac341948f9c6865b92315a2469a97c4e6af909f9aa3221e979456e25f190c241a7c44942b73aacc15691186ba1334d0ca508c35d286838512869b4b3f8a112989d2c2ce268d9856e95)
(k 7 12 0x44cb303bab626f90b78683fb2df27516e598b716e23e0eab15f5b99613e0e9f0b72ac9ead8989f32cb71025eab56335056c667246d170b79ac4d3e1139aadd662dd7b0507b0ae98cfecb4f889c1cad15b0b5596618430c6c558f7132cd6e950838d88d0f6b78991910620c7b899668d2dcda41cad04f89ade961628d1665e9944893e5e967059c84aa3c85a642657a4f89f25526ad1f20f7135eadcc2af))))
(br 72
(br 150
(br 74
(k 6 8 0x4145dc1cf920f0120e478f941d967f0ab4799651c9c47c2c44d07948b30df1380a2244d0ba59112571328e4eb7)
(k 7 13 0x5b9466d1467511941d0b8bc9489a3285889c660e16e83c4ca6a8e033503dcac8d2c841e27019ac1442cb72268d928226519627d8cc1c6596f019a8a5c9444ca3838cb28e03353a8859074687d5b9642de033582acc80a324451928e4a232992dc6596eb120292a3e8ca8cca4648cabc938653891f8ca8ceaf90cb2de0232c89adc44d6f553a883d2e4a41c42e0f012165bc960abd))
(k 7 13 0xb30b313e7da8c4f90759ac63211f8c8aaa38685bac42aa8e033522e24e1a5e883a7d0d2cd47250a9c64a32a95a126ad4691918c419262b6b9cd5465508357a3417c7f2bd2618d46ad15a2b546778691b2bc49e1a18e57751074993551954398b749a353e2bc8688bc65465520e711079fadc4650d13f070e649ade7e57a35662cc20d5e1c5561c567072b45583fcace659add7b05))
(k 4 6 0x4460a9728c98a021772b88a54bd))))))
(br 94
(br 128
(br 126
(k 6 9 0x99859a76a70704eafe4e1fc5faac2869e28465a1a76430b1564a42252a22642ab488734bd21156bf548ab10a2fe4e4b9528312590a7e2a66a73132525214d51250acd3b1f)
(br 101
(k 6 9 0x9713986a145089b4bc24898b326d0244d1f24e7726e1a9112f4d62620e49cb732a6426cb749d4a89968f5142691ea49cb732a6449e0a3f96e4da264224641d2f89cd6129d)
(br 91
(k 7 12 0x264a110d4ca1444d16398bf21566125399fd4214b1322697c243d936598e697c85129d13a21eb34a89faad2927e732161de1eb3828ab057a249b55d0c55cccb312d3e9127a8f55084493343829ce421132d25a8512a17561215123bd752789a445f889286422fc73116ab28626a9)
(k 7 10 0xbb1764ec9c96a1220abb246af90a6ca9085c150a9695112e6722c93cdc42d0b0d90827cb382d4459c84bf1fd3b251290e258a0aab4881c4894a522ab968216264daac9aca6120e242a2485a649ac253a21427f394d5571f0bf38ca55307))))
(br 124
(k 7 12 0xa128b311525161e2a612f513a44e4e4dc9424f1542556167392a61aad10d44cfe2a691a3f091230d4db2c0a192cce2a49e1a284ad2549784ad0e42f512b0d8784a8e614156927a3c561a55a441c61a434a13988955aa4455421c49186850d164a9d89adc2864a122ab2742452b098f8712b490a56a103595a9159c962efd)
(br 132
(br 80
(k 6 8 0x13185976992362ecfe4dc914d88b54ab457e262ee862449d4db2c7a913558e6548735d83bc4cf54eadc8f91b0cb4541662fd)
(br 84
(k 6 11 0x1562c4419135587939d0636850b20b141a27414493220e0e48422637135bc34237213c96ef510d4589b22691c36822fc4cd13459e502ad)
(br 72
(k 7 10 0x5b8fd2dce6558b716e8520afd4a87920a8120a2fa26ab56cc42555a1dc59c1c3bb2c9b9964aa26ad9a88332c954d90f12b1b44d6f0d041a6d3226c9ac344da04a9aad5a236919fc4a87f27d629b6588dc84951438dc156ef5)
(k 7 11 0x10540ab44a855215365bc342731b4a60a09b57977432364bca2b790bd4868650f225c44cc28b32ab68a214aea5a610ca2dcf2bb4a94342cb721665216797a854d3685c5d1382cc425e7a09531cd60e11b4acc44dc344da16f54c8f50fe48d36bb6583caac8592e4d9233faed5ab1))))
(k 6 9 0xfb2dc4556ea10712250a1cd135bc3414e798d90f50c509cd6ef52628681ce630513af510b2a49b8689b2a5eb1b4c8bb263054344352213e714ebd596b1))))
(br 101
(br 78
(k 7 9 0xca4dc344152a5990524e994fbd4485274f967012a25445f8b88f97d6622ef54148522e82c9c2b50e82c553f1926a4662e27f0d45d2a12f47e325f2dd6620b3521a8f9ea839fc83a36b71177aa0a429358ac653f09)
(br 72
(k 7 11 0x1190b2996327ac5c7aa028cc848bc247a884c650124693a2ef54f9f225af91eb094aa3c22e952ce1215a4acc4107518abd42b54d8ac65f3371ea14d264cb1921226642f54f84dc5d210a298aab094ac6c15b51465f21e49906542c66422b48d8ce8d11b3e95b1511a8ca1446a32a50812ccce3c8b724e8cd548ca2f359f89f8d996724d43290259ab45196e8ca14176639aa56130d)
(k 7 11 0x809eb2145442c243c88ca16428a88f4fd1f84c34909538492349d1747810a6584cd498a327ac8636485395451908532c243d64e546327986a7c8489926b09a289f23284c7e1ab3085908f584a2a45c2867a32c4e8a0c723213132627aa33174788fc5491a3f0986be480a123d4857c90512b099b9191f68089b4660b2124626d198bc25020be2564224c991323fa149584cfe1abb)))
(br 93
(br 134
(k 6 9 0x857c98c4890b4650ab30fe9393f24e8c9e50987a8c548938f995a4d2ab7105256859c851cfd2b0bf3c87aa0c959fc9d522147a9e50590c444fc4e5154193f1c5673b8ca5707)
(br 124
(k 6 9 0x9d04ec648cc065ea30b349d0a2845092a8540899a4ef51428512da18ce9555c442553ab721242515559154653aad)
(br 89
(k 6 8 0x11909d8cc25011014661ea326e4e90f45e12ad11a152f54050a4650123305425031129254a022a5494d517849174045fc653b07)
(k 7 10 0x851c5114e632a32721e6222329bce443cbe12ad1420fead286128cc1c8884065e9913ab7909112dc12639d4e5e83c5e129510788a122ac519548115641d0222f074e9c63241c264fa468214f32155c45ea21ea32dca28ab9389928e461027d15d4293251a0e333f1465bc8602a9))))
(k 7 12 0xad0b790a129527c2ac998896e56be4b315a1014153e7307d21616b35b822b494d56686c2421499a771559c660e9d232464f5436120e75713d41808f5534872043193f43c348fa4eab1061ea8355a644cc86c8d2bb38a525695a89234bd274adf28f8893f4ad0d12a4551f7aa1b092224fd358fc041ce7e2133525e9dc550319838869ea214c60714fa143fa668fa69cd6ea9)))))
(br 93
(br 92
(br 126
(br 124
(br 149
(k 6 10 0x2343382453246acc934ecbc87a4a469254e89119c9d328930c233acd4a871631564e95273468ad27526bf21e8bac6073a5c1c52ea3170b311338874e8cb4c430cf6914465a95)
(k 7 10 0x3be1e43e0e2940ce9559947070951469196c5d973b11a27432a4a99294929765e244812743bd0f329257fa954620f25156425222ab09569254e994879198b9fea54392503ba7aa38787f1dd3d8bbbc28448cb64a4b53d8bc1d2b33))
(br 119
(k 7 11 0x8d166a512e4991a2cc98974ca2671d46d1733e6a2754b2f12643c3bc25022cd311262cd3140d14ca12eab24e6a4743dc45192668dcc54aa30a1939194c67644497a4f197d82752697222a54c65705099ace2e4ae1e25ccf8d9290f72d26a9ec5c33e6b1d809334ac3b9962ace651c6e6246d2b12d829662209959ccc099a6d0cf64bc6e1295)
(br 89
(k 6 10 0x3fc12b4b67c5c1432f92a6a21c8ca0e9928e1e26a43c1d097f88ca1c4665e6f33c4aabe2f3313196a124c53545d2a82c2c2c6672765e20b197f8954b482a761f2b)
(k 7 12 0x43c9714230922a8c1c5f90f2fc97294b3111333fd11338ab968c34be37310a3278fe4155e09157cbc49849ab52305678b1c148710f43832ce4fea3529114044aec68d8bf999338093384c1c2a85988a941ed2288a02cf4ac5c2368767833a8509404cf4a91912a67236a34ad4aa9))))
(br 132
(br 74
(k 7 10 0x77cce5e3be369913d2cc9777861d3499446460f6a08ef0d3be36a30a1bbdf24b931858147433dbbc619470d8d91708d8dc3646ad24e859fe3e4fe2669377b2c8d8bf2b66622e9accc8ba6b232be5f89148df3433f8b19fd0f2cc794687f97e8daac3fa4c46ab55307)
(br 130
(k 3 4 0x4c4cf216b3216ef)
(br 58
(k 7 9 0x11b1decb0b32a50f0722224d5a4c89965cf4247317c90d46846ab55246dde0c654a4c870ef4eb2c46ab66b2f20e0ff070a277869234344cc3bc8cff077c9193e47f887278513fc1d52598195263f8cb3b9673346ddea3)
(br 50
(k 6 10 0x3f9467b196cf13348e8b0719612343d633583acc48d5a0b12fe468d056a1e473583be412f2f568b33e54603ccce5e51a4c992c5964cc33d5b4528e36ef)
(k 7 11 0x23428e370d3e485acc56946a90b12759622f3346c9d51899a5ccf56bbc21cb34693a2a4b323458a74e23bca90930eeab87954589669d518a32c4519625510e22eb358a759610ea91629d23477a1aaa88746a32910ab2c52e11938a8cbf0c6b149855a8cb148848df2b1469555b35)))))
(br 84
(k 6 9 0x1e48710f3511b4b50ea504d60e876193f2bc4ea1ca0a229549ab421e8a24cab4a90720e80a333f0758c93348e0f2d46e6a52c711dc3ca5a8da1d4aa3)
(k 7 12 0xa312a51bbc928cf82883a345195451907569dc30e0e519b61a28c4fd473515b057793549446c15664050d11146a16b3222ef256889352360ef9a28a341cef20e4bd054c946b316651a565a9123238893568a52c546147014a8b12332f28c404f638a330759919232992b426a5d2c51a2c34514aa328a96ac4e3077c8a346dde9d))))
(br 88
(br 132
(br 141
(br 119
(k 6 11 0x264a12862648541a5413a428e373869377a8918c9314648ba9af59982a4a3190a245c830d51c544a933568f52566215b398c887a14991328328e1a97)
(br 134
(k 7 11 0x2144d55a3ea1c3eaac83c5c5687d518569fc8d248515b8ad2449d2f85351742a0c91d6e1e7712e3f87f1ea9143d36bd05f8c84c97dea43c710719abd60e1c43ea8e2aa905b9452290842a0e91cd61e95)
(k 7 9 0x50c1c878fe8aa622bc9e943989fe0e1221dc653d50b3190a541468513215735838a31473f8a9f6322333f26b070fe57848a149fa64be214991c61f237aaa49a8a1246ad32dea13699132951224d92e3fab43fa866225c7d1053d506992b41dd3a4d92250b2e32bd)))
(br 145
(br 131
(k 6 9 0x26692b31eaf92f41024f1957f1704b532957c8a48957ca1d66465355ebfc5491a2352211a54bfd463f88d11a9128c8b97a1c5523b92a7fa58a5cd456d0a56cca4ad461f0d)
(k 7 10 0xf90f9484cef512a254b37a90d17a17d531951486a565e9913713f43d665ed16865151905f48a1f0d97ab48b92f1fe32809ea21ef5a28a915a87a1c9986901464992020cab38cce5fea322e5ea8a27e5e97d3a2f48cace6e1225f0a27f24e246324dcbe1a3e4952cc4aa644daf5fecb))
(k 7 13 0x7cc5c408f95353a3bc445eaf911997ace1e27a56855c44cb7abe48c919378773d519878ad5f8249427c99ddeb38b82ce032f7f919202275ea4acfc204a952535a29feb3232bd12a88be4318832bd3a2b4a12fcf92f4388714051a1c4631fd428113a39a02a9a2c5e0f330cb5e9de3bc77c452e266ef4444cddeb71decb8a84ce2f3146499a3287d0d1122e90833867418deef99b2d670b)))
(br 138
(br 124
(k 7 11 0x2ac55bd48ca1a48d337a87aa323d5433f3fc99bbe4aa312b22f230a324ddf334e893bec8792f48cad23868ef0ef99c9499cbdfead031a4c2553ac39589d3fe66b701fe473f1223ccbe1a0959f9665ec8c28c9e2328559cedfecb)
(br 140
(br 141
(k 6 9 0x38906659b44295a910cb9fa8c42892a455a26ca165af416f373e87aa14a3419331fe86a7ea338aa42a50a1576336885488bd99854d3546ef)
(k 7 11 0x2cc3b90b4ed070d054cfdf613aa9999c4246711f5fe3fd663ed23869dea325685a7642c4ecad33778711f552b726e7f8ab2c69fbfd7a4dc7aa74911e61a0ab12287a75272b4cddead17a779051eabd08324e16ef4e84fd0691af4918879dacdfe2cc9328c13b48e7e67529b4194ad9fa4421cbd10651cee7e42dde9d1239f97a779e61acb))
(k 7 10 0x7dc941a49b9fe869e5de4a90d3d552b70fb9b8671eb3f7f85986832943254347f9def54e8ef4c4859ff253d49f97a77c34f2cb1421e55a5252a1499bc2d66146ab1ea51c6dde2ac99a6e4fe361467d2548d55bd55311)))
(br 144
(k 7 12 0x4f43e5572b156f5031986972964a868ef2a5ea30ca68a99fa0e331b0f9958ff4349d59a46494ab276860b39292b2b97841a5c255eb238da640ee4d4ca52c04f591854c342a67f19494295eaef8da8c256ff4a8829f49586877a8c5cd438da0d4a255f2b7)
(br 124
(k 7 10 0x5b923419df0d4042de56194388ca858084ae1a851e55b3914aa28b70913fd06857a87aa8a793892aa9145329013d66a14583c8ca292b2b8681c54a7ad46329d16e2760e0ca529c632166388ca41cb74accc7fc8e0210a214991c53a2147155c1deb2d)
(br 140
(k 7 10 0x10d2f492a36ef25e4ae4ab30fa10a3bd5a914b886cee0e2b47fa142b4a3216769d59895c34868a37f93ab352ce44953241d0a1253d5329d59cb43e8e24283fd06b7236a3528aa9c5351064d55686cec86a6b1b838ff27566a9)
(k 6 9 0x102b33bc2ccab11791c6deaa9132434ef3c8b31dea32dc779075e966851465b9232f60e9d9c8a30b341e8b2f1472714683c8d521b50729455932bd12f28dfe28c994eace5b01))))))
(br 132
(br 80
(k 7 11 0x1191fc91a0e254879def50ca4fdeb458da6432a2a3bdea1df33137239791b82ab449d21a68830efa18308f2ef419ec41c1e361d441c543e507455069599adc1d5221964220e56a7a32d148cc54f22447f3bd074a850e63211fe0acb242232b32173182893a373122e8dc1d2afd)
(br 76
(k 7 13 0x48ea63be363ec6448506486470d091bfcfa8c8cb010989e4989955a1e43ca146509b428cb2386d1442d237f891c3446d0d428fe7ecc52d289212667ecc499a362acf4612032d3294916e46e423fcc4f295087998fe194c212a7f3c91980922032c654391b2c1ee8648e331b90bd4242b30cb3f6a6a2cc61625e3705)
(k 7 11 0x48e0f014283ea2d6e119439073ca055aa909d91a868c9fa434839f459a628d8b32ae0e95428f520282a6c999433d91b839f4558518d91b20e7aaad06955b83d52ab321a1e42ec85ea4aa759650c50e632f2b24d4f5a1891c365e157434ad044c62a187314a82ae874b7a9e410e851338dc565f19236a1c155a91)))
(br 124
(k 7 12 0x21caaff4dc050d46421a919cab43c92a15a79256864650125666b725243494c0672434a1a284ac065b07079508ab24697c347dbfd223ec1fe915692a2749550ccd6e119979df0d1f6ff0fb398911e5fea165c545593a15707969074c89113338a1d218c848a1d5a03fe0f2d928ab98a452a24a8b24a9d0ce20f254ea547fc8542fd)
(br 128
(k 7 10 0x25291274a913348952b70ffa6859a1c959989d0ff435372f41e46990fb15359cce3254d334c89493554d3b0f45cba0ee55a530f20e4cd4a59c5d0e06567832e666b52c5ca78cb0b908509a48ba0e41d432914f0ca96a6ea64b50794a652afd)
(k 7 10 0x8d91b4fd6f211224e9252b52f3c8ad82c542462a19c8b46d4a1f6659b450c41d8cda670fb9792b7fa2c9d46e0afd20e2dc45922ad8a9fa214529ea992b410f419c60e56c54236a538bf50e43421632869237ac6c20d4a4650d3d62ab722a50bf642a9))))))
(br 126
(br 92
(br 81
(br 141
(k 7 11 0x20483a4a7124a9142449ccb31083adc84a22ab4a94aa924a27c7f2a250c260f1716e408ad2849ec25319a84fce6264c27b224a2a128c86d88a5d313293d1431f23e2067b0929a5567e5363f1107b288f232899284b73b913314a89faa22a69b1908925e8e986ce5bcc54aef)
(br 125
(k 6 10 0x2a499a2214b338cbbc404ca8c97e52c938bfa5a7c5fa545693e2fd2b3f3d9054d49544882c660e58511139254a99d94b92c054b17)
(br 101
(k 7 12 0x3bcb3212488c20814ac2696f91093e63e24c438f94fc7e7f171df2708ccfe3e232ff0a5338619fc7df22948708ca9430a1e7f1f23e2f3b13f3f9194f84393eb3119368ca27c4f18827944aa9961225443a94b0994c210e4f27d22f98f83e50f1f7788f0957cbbc4fd1259a0e0c2657ca7c405194f91e464f9778f98fa962f33)
(k 5 9 0x4fe3e83a549da22a510f47e9643c254653bc7c35bfd5627f1f43e76f92620952890f4b7c94aef))))
(k 7 11 0x7d986256c387a36872fc21d2221cbf80a3410f1142d2607149a5c88c6d5642d6640495c44bf61a944986721288c6d562528899d661fc3fadd869520a103052559e2f488a62953582fe635303dafe0298cd41ee0283c5c4f84ac062e9312a82ace164cc2f467a060a73131405195e89f12249e62bd8285b9accf26a8926a98c1d2a8312a24f054f8955488ba4f0577a4df6af))
(k 7 12 0x9295a4aa44f9404b315a4151212750d5659a24999664cafe030b05fa4229a242dc5344aae66254bf26c908bfc0921aca62893991925e8287b2dc4a8ca8590a2506fb0bf80909484294e20e2a590c6452a422957f01558504a751c8317e5592141cce2a112ab20d4b1927e4b88b6794b017d85fa94464ce25f194862aa10cf17f073a94b01087ca48399f1b4384adfef917f0745ab586a9))
(br 94
(k 7 12 0x11b16e4344b99f19123318da0f530b7448b12466283d0c5890a8393256c8c82a868a93d15344c869a12a48895245723bc99a8e8b44d362622a42c6418d0aa9266b7838ef20c20c895b90a9521a1f63313041a264222a4792142a2626a910f8c8fa3bc9ea0e634a9120c70712a972268947ac406d3acf477c4d05478950e635a256eb98daac3d505255362025f92a9b8386120489a455ab3)
(br 92
(br 89
(k 4 5 0x28c2354b3dc4c898f70b)
(br 85
(k 7 9 0xa5bbcea0d6894ad344a8a5a7e6a8bc1c938a98b94d4b53106d518a32dc9ddf110893691e3d898bbd6f0b1424689aa7c51bbcca27e0a20a634344c9469f06b9e86b89844d6d46ef2a4ea1b49708b9ad465ba244696e54c1d2b1b)
(k 6 10 0x1055ba7c2a687170f64155a12a894c56eef0f94464e77a9616ea5a4e9f065a1a4e0db4da5bbcf641d192b43fa0f170b73a8b74ac34289423c8ca8c8653d82dcd69544bbe36a3)))
(k 3 4 0x45c8bc4626ab)))))))
(br 94
(br 124
(br 117
(br 91
(br 93
(k 6 11 0x84a2aa10f54c882a6d220a7829ea65449153d505079909954218c3dc0d2b29080c3ce64f4f540484c96462844ac052581a741125f9383d6134387aac9393f0f248c96470d)
(br 78
(br 128
(k 6 9 0x6b2fe5aa51272a2a6c0e5a9521e90bd449c73a1927898545414cc9de70526e9992329f270d73379889a2d3397c54254bf2862a54d3340e4325)
(k 7 11 0x40ca910ab0a4a611033d8e6a117244c7dc0d2a27b0312a50973134360a425ea213230a1a2c4c4fe0b0392ca422691d252a1e6f505ba3c94e228313166f521afd091d061a2564aec2619ebcd1214f2b0aa2ea9b3d12b79bd40e72b24eb3a3c954315115a484251530a24b92867a12a9116635ae455a864b33))
(k 7 12 0x712b49b83895b1386a449b922a10f5099a2e6ea93988495e4bd3345c4d56116710f328313a3a461a890ab2e50a12a4357f2d15686c54455394b4fa3cd1650df705226449057a88b5f9fd221cc868a0c4d565f897c74ca8b2265f9fd530107944cfe4251327a79399150ca7ac841febe87c4d16a7)))
(br 126
(br 134
(k 6 8 0xab13a274918faccac852922b3123598fa1c265764885dd445da462e166712463e47de69511533e4e16679a463ebf)
(k 7 12 0x4e9771745451ce6415154ea84ad14e4a62eb9172829038ea13310af5384b95eb96792924484a8576133529364557ea3a0a7113351e42b9097cccde3ce8ea14ec945f88b2b53154884a552594829a8679a242869292a95562448aa84255225ac9751d43254e92f13a29cb33789d52c844a85997e9d92c25731f))
(br 101
(k 7 11 0x115173010a8c35325092d247095c9fc9b08bbd562425421234c96250c2453962509e652052a64f35186aec5096612a8a9eab14d81bd76588ad3fd442348aa732d58a6e1a1234f9672d5ca44227155092111ab17a8b106f425ea8aa9e6e28e91bd6525c8bb091ab6633d0fe6781e68ecf4b9092c238a627928e8b53c4c48d060ca732354e18c834f8654dac61aa9)
(br 121
(br 84
(k 6 9 0xa733e6f312265fc04174ab80c5426f1f9093158899c8e122c2a2a7499aae2a22ab12fe02f5089116a0c04a2a72cf24695c562623e8ad0509080a7506995f81f6731f0ca39caca2899a8c8d630d)
(br 78
(k 7 12 0x2ea84b905d508b34cbd42e85d2653f011ea929014960a2ac455058090592848ec2afc85057aa7e4e7109925480a1a9ea253e57850cf49ea0b011134de0a4cd454e5f9fc4487a9c491404d620c735f86f29c86912545ea792c4bfa38a8a9c4c94e6b2c426506bf91a348aa12a88a590909455ea4252d2831586848d278ad06024550122b0d06f808a3c851538c952211533afc33e4219f278a97542425629b)
(k 7 11 0x212425eab104dd062a48e1233d014c92d26491c25630d2ac84ae444d9e808a8cae2a2469b589565cabc4047aa0ab14d95615e84b3c0decf90c157227296923a8ac48f92396c044b63e9591a48ca515e4d97e6fa8c561a91)))
(br 86
(k 6 9 0x127544f22ecafa15622cc3fc544dac4296a2bb4891354c348f96250d761769152aac4889184952b9)
(k 7 10 0x2cc978fae442a1e26cba9194b012024e8bb2764625a9d52c742cc9b227475892b09b39cc5760a57dc8417e599bea29d80c145784064329488cf136b18492354859c9ca2a34a94ebd449c9b6790d287295d82fd721672786cb41fd73218085f8f6419fc5fa8e829c448420ce25d4f976121a394a7159852a0cb35fc9d3b25))))))
(br 93
(br 126
(br 80
(k 7 10 0x92ca4ff15720f3392a74558a396f254e833d542073b109a9ccccf257fc840ab4351c19e06b79495625e47ed6a39ec4249192974b74ec1445e528a894890ccdfe613390f4952b41d1f1968392133bfd1628e5b8b71213099dff338490728e5b9ff2b212a39fe5bc953a95)
(br 72
(k 7 10 0x9d22eaf13a4cd037fcb455837cce5e2acff90c64295fe558559037fc848741632892c6598c31ff2b43c342acff998a53fd0e186ab82ab43985d2dc2ea0a5bc953a266b755861a2f2b8684551f485165111f15b0930ea61872b40ca7a565ba0f3330cb5fe95)
(k 7 12 0x8ca742066192ca50d1fe9595a4163212b2b86d440873292affa887f96e95416520b37f8ff39a54256570d30cc44944ea94e20c2ff4ac84418a543845cc48786898bfd5aa91331852a21c2594a7fa1a9525686986a22530714b2b25e82c650da085d1fe103329854a8721225a84aaaff0674cdfe732664296eab30a5455c166216f33053cceaaff1564ad037fc664289)))
(br 129
(k 7 10 0x54ab4484ca4252a91c1c14265909154841fe0e92c252a224912860ab70914863214b21388952844a94b010712965a28471a2c642c5218c937258388928429e324560292c848ca4b05116425253da556e9d090cc519242425433d5b8b14844867b1910958ab42452a90ade4aff)
(br 132
(br 145
(k 6 9 0x11516e65a0e954c44b5157fab424343658e62dd3af505ba54a2ac45496f4b83848a545bd151597c344b522a182752a912856f25)
(k 7 12 0xf52847ac3d2924a90a8605353f56a464a90d4c48a8a90d0e5e1bc61ab4434ab41ade4efb077c943be4a6f0ef41d2a0b14abbe4aff4c9153d4a19df250b146aac54858c552577bfd5a4a4ef06f7aaa5961df3d454a12b44849d50c941e4a17f88aa5a89559251533bd42ff2629e88544a4aab41a556f33))
(br 138
(k 7 11 0x28497a443c94a61aac58922245864be470d097c66462c29eaa40a6b14b8b13fbbe66ff1f6275253ec509521ccf24bd212546b4ea9e46465011569e835aac9d80a2422c917f89155ab4909213c93aa103ca9c48a2dfe2443c922895593a9599adc2a4a1999f63bd193d4912322c5eaa99487da4641aa492a2e7da461a08b29e32b313f5454f2308321d519fbedfecb)
(br 101
(k 6 9 0x988992867a1bca7266a3431eb332472915214a7924566546470d01e4df3b59879101418fe21a7953d4646ff)
(k 7 10 0x21a6f21aa53fc3fe6280a1b231ea4a50d82858c350a4355221a7fcac7fc8d2f50e5aad0a5599592948694b2b6182a4ba1c49d52cb66627454c36470712d3c92a829211e496a5505318ab276864347aa745495d4e9312433d434f2a72023c92a13af540642999184665a2867a7904898c8396a5666b7))))))
(br 87
(br 129
(br 92
(k 5 5 0x1192dc67c1c838a7276cf7eacc4189712b67c14f6f3)
(k 7 12 0x1124abf425536b7246b59fa29c49536b179822c9b8aa256e7315a117194893d13745c65123cc2572179c6479aa438a42fd53892a6d62254548854dc1cf309b2dd232580a3c7986141c3f8c22dc9b90bcd124151522a8294b2120a9112d5160e414a5264a726dfa4cc9913b82a9de6718c858a6cb71072fd06245661bcb14d9c64a0f62c490a5536f311a2c49dc86325b83796e914dc96029d))
(k 7 12 0x1254cca7454b1092a0a45a34ef4c95a4cc9d55c4c26c58bbe4a246a9839332756efb0ef9ea4a7a845ccd4e13b3d3d44cc3fc34ab449844e92f48e1a918a80ba9b7aa7489c340f72593a0ab96785d2ac274732ea464c525246a3bd64e9b58bcc4cd3a45cb95388ca742b65622d33256a78c89d9292b08d48cbe1b151722e64a117054be3286b3de6fd))
(br 129
(k 7 10 0x3ec7e85b8385cbcc5cbf52e3cd4ec314e11e3fa2af380856a9d154050e1e71507f9194a475151fde7015f88ca02f3455629b20e33e6241cf38c95a1e683c84bf80844d6ea71e6cf1e65bc063a232808a756adc8ca02f38a8ad19f310cf26f15908cf5fc65fa8b)
(k 6 11 0x115aca1c5394233ca55cc84bf22a67853c7ccf4542966222a7f29ccf8c84bb3d733390b2c22c90a763208b2ac9d8c973212fe3e4c422e67194359e1864584ec8667194362af3)))))
(br 132
(br 93
(br 91
(k 7 10 0x9fc850542c7d9051ce163be376304aa431b449d7530fa41c9950899448992243ae52a12e855cc494bac989d6a113f4192975a64399564ea260a2845a9431b2ac1853224556834ad0c20d420a2918693a0e6910e6a12a4808b59495227f2950d84308894ea02284b594a664323)
(br 101
(k 7 10 0x2629289720e4e99244275de33d36b10ef4c95213616a9b2eca5635926e8d9058795312287d0c3bd3254cce2e6f1521f459a54a90871d45d41a756250451133378a2b113a28228d253339d2c2a6834cce61753b2148cd4489622c4a92529986830a0226e429909990aa43f8cf4d932b132854962464a94ccfc418ee3dc3c58b3d3b23)
(br 76
(k 7 13 0x42c938eb92dac398be3fd0d071131b133067d4ed70b9286711f45d0f6b7e82032547dd67312541a7490ab329a1917266a1ca60e50cfd2164a5de970924ea26365d22e1218bbf5d650cfd4cd277d8ef26629cc677a5c909215389d419de898d9bc1e53f0a1d4eea732764a2743f9530d838a11063fac454a868cc842556246642af028d9cb10a35385c3e3723)
(k 7 10 0x13526a46c9d91a44a1a6aa126a13b33ac9594d6421128754846d079ac854223eeb0eb9085ac9d2a9126a46e42a13dbf44590e48c31a962260b1b1332ce968295c99a0aab4883f9df1b2ac92a862263705508ab077a5d574321a4d5570720e2ad124d45d27e9a9df3321f234bc6d62ad))))
(br 117
(br 84
(k 6 10 0x2fd01090a46bf41a7448c9f418654dac41cc8348d0f8d8b1266a3c85e6a70f25fa1a2fc9b40ab422c406467f5fadc132655389f1294ca7445ea61bde691a9cf207f91a6562cb)
(br 72
(br 91
(k 6 9 0x1cc4a64297827281a9cbe1e2749087f5f9ce470124648d7e97c54278fe3ccb3a589b8e71b167298288b1fd7f0b)
(br 154
(k 6 9 0x10110142d662755617f0b33cf6fd08dc14bf859234860224a9d67bcc52c7358b2c8d9562cc9b25cab5899ead)
(br 145
(k 5 7 0x10339102971cc4c95a948659fe028fd0c208a0a055b0b)
(k 7 11 0x5895c9d1cc4da1a55ab480a6645e3e1cd9e4048bc7ccf7e84f9367324a9d8589f132568af1fccf79a6c8d91ba9c2c2b89f39889558734e8b52759efda3974798f354ce633c9d32ea21cc9da185795c679cc4f89f39a75fa6f15a3cc8aab51a0d63cd7e2b5634119f054d8658b3a59cc8fc0445cad1e62ea6e5e90b3dfa3f49ca82414c28aab44164a8bbce1681))))
(br 88
(k 5 8 0x9753445c4bd36164d9743993acb246136735a8832cd3a2370b4ba6486956ad)
(br 80
(k 6 9 0x2ea6c52d4f50e5246e8efd16e6788bbf4b753ad448523246909ec4d97427e5d4dc95e61674b25c51e427b0bf26ce651d2e5d7e894a5e92acc97a422fc41929cd6e9d)
(k 7 12 0x2ebcccb2dc578b75ace49789712f0790a3efd2166786d8090117e82c2cc21cc5fb3ca9929279290b797d4ce7015a88f99e44a5280bf48d9030b4b88d04cce717a0892a0cb30827328699a8e97908a9c9602fd28e24b0540a470b12f599160b220ca50139add3a99)))))
(br 87
(br 121
(br 88
(k 6 10 0x1478da3c1dea9a06164fd478dc94464ef8d8398918dd36165d0464bacf9790d9184e903259f95393923048d35592ea5c3bc671769a898da6c1df47a6877a064a10b51e3693a6c8d94793bbcbaab)
(k 7 12 0xfd90aac5587f3bc77a4e9513626d3b2f1173fafe2a2548b1127b2cc9392798c14bf8587b1d4418bf4d8f69d26622433a564eab8088326c415064da759e9111b4cd4e15398d1ca0a0a8111639ade1626c459e4459372167a02990ab8088b53856c550b3c84fe2b5115141a757ea9))
(k 7 10 0x4cd229d40441ea62a666b115a1ac9b4cacc8d917a19052c48933ea62a64cac6462c4ef20c2d563253f4b7558ad13d2fd0540a65670b067a169919e85bf4e62644c95aa909d225faab998cf42e461528f13a2059e4d52942d52fd2dd06fb))
(br 90
(br 141
(k 7 13 0x91a4425d9681136a10cb3cd2250c549084d88f26d97232669192579c552211579a469b08b4db0d429d1e6142873bc4ca55363bd56265864a53d12348c545bc2d968912365817516f350a9c524c6a9a164950b9189755873292971fd8614d9e8671fc93a3e9223c9f4fcef92c54778a49df4d47a2425e2268e40a3e929f93e205de97798449cc50d2ec34c9071de892048ad6423cce2a5273fc8d96b1)
(br 121
(k 7 11 0x27c891fc97c04cf2422744e96232d9e8108d808ef8a8ef67d2e5e50e46971962049f08165cfc40bbc65957214b90b454204d7171532145ccc4b8974c845cdc809de4096eab44852e4701454fe50492a2b2f4152122a9fcf53a22cb308b4c8992052ecb6784ba6c4baad6327)
(k 7 12 0x6b93936992dc2ad1e1017ea2d321327f2a49b91b0c588b14d932174ab10f33e96b37e9235bc2c7e9212642c5524dc1c67a161868194bf52e42d532164ca0e24b4719e817eccd16fb24e4061e25d277d84e963252a659c9e163f4a93bc458fe3bd0b3984cace4e3bd0b4b8a7224b154a047e897859de2c5536b1de2c553599989ca7487a4e7f0fe4da1654a5e46cb)))
(k 6 11 0x14e20ca78db0c4cd4efb055a5e02f326a80a52cb42c2acc332d3a32c4fe52fb53931859e429d337d9358585095b3329d0161a1c3ce0230c7d88b61c1d3abf)))))
(br 117
(br 128
(br 78
(k 7 13 0x5d4d8fef332c496428aadcfd2c4485235b859659fb4916e32cb79f84594ecb267079088b2174127e42ea6b5285fb2916a4565e22ab710671838b716e5d242829c5964fc82d4515169554e3217991d4551f0ca4756a950b34ce3a8acbc418cb05dd66aa7199c85fa8908b5f96e65aa48ea4a4944397f1d7e891a5c48e4e830fe7ea4e5b94493879d65fa5496e6516e5855d93c164299)
(br 85
(k 6 8 0x2d4a1a66af071449528b07d1128b488b108b38a256a22d52f315e3e879a251621e93a72895a85fa2d52b716a3395e29c4863e0972eccd4197a2516fd)
(k 7 10 0x4d94f391275994e4e45fa0b2745ad45b9964d887c8516a913654a722a6421cd0b16a54a7e57c8d6e4fc8b0c69f85faa5171f073a597f0b7e89ca429b242b708fcfd3623a8926516b516226c835f916a979cdc4595e41c5fadea617f074167e54885a0f5320e48d6f3f5a8b732c2ee865b857a0c8b549352a667079082a57f070a12a440ad67f1f1669a8b75fc2c4cc992a4ca50c85fb29)))
(br 88
(k 7 10 0x834e95248c4f9cd6a8ac6c998992d426c8338aa68a22e838ac1c41d1709f7dd453a0de91c5d5248ca726d6a49e2acb0834e89d5d87d98c7da0d335481e69226eb25d13a712a5e610224a447da7426d4e21a4e9c53ea96585d8734893b4312e32d222cc834ec9c94907a390f91aa53321)
(k 7 13 0x2868d84cd16ab8fa247d85fc6e669d2ec0839dccd5348e36a709b2ad121f699a0d3a3ec4eccd770711f8b9074549d9991f1e50d53bcc20f3310f9dc7d0620e835f936276a98fda3a471b23ef35384d907075da6422e2a5d88d9cc79a2d4eb704ba044c9cc3f5539a9e68b5393f5d84fa744caec408de1be4679a9cf2cb)))
(br 126
(br 128
(br 93
(k 6 10 0x4eccc54c8b27666990899996661d2c9487b2dd4211747d07ac92933ccd124a5329504ec7e7626a94c1e6721)
(k 7 13 0x25333047ea68b99a649488bc8512cb043c8f44aac10267a9a52b3a597f0b11f2fd2117ea19c87f25c67a2d3225c8ea542d35511749938cb2ae672144bcc27f3b52ca72dd162668fa2d5622d8645c9ac1c4e88b29d033f6588b21e22e66c34381bd3583a2c45c2cf35faa420c738b96605ac9d12ab05264eab44932951524cafde6af))
(br 84
(br 144
(br 93
(k 6 9 0x7f91f3fec6830ff99a2c30d161f71541d069d037a24837dabc20d4a28e8383837abc99bfc5395399c7d131b13a4ccce3fc99c7e3687)
(k 7 11 0x2dc45c9aaaa4deb33345bcc26e38aae662bc672dd0620c45d47a4aade658cf307922d1e55ccd9622c83434c311623cff3cb2cff15107998831561bd0652a6b337d81f6839fccc3ed0715798fb1f679c549a89f309173365841c6199932832661367f22e7e2668b839c44592e3fb2d869d22a4fc9791e8b998259f7336593323e9709d9995f157991b0798da5d86a7))
(k 5 7 0x10250a747da9c46e62bb1f6186a14e8f327efb53cbc2671b3ec99b0d3abf))
(k 4 7 0x28e7fa2e45ecaa0c84bf)))
(br 93
(br 138
(k 6 9 0xe24ccb72769989d9189d247393cb2e42a90a93fc9d5b854a46ff65c0499848c6c4391a494929df334b8ff48d23295685aa54466463996a9b26641936a91192a5065aa7596b1)
(k 7 10 0x56aa446d32568a927596b112320e466369914348d3646d32132834eb2d6214e38adc41ca548d1f8da649d91b2768626646cb54c8448e0e48d6e6593f2dc2433b59a46cb7f92341c48646b704ca0e7691841a660a58b2d3b01))
(k 6 8 0x30c1e4fe48d4ecb050e364da658641d1533c539372365ac420ab78589c91254c1c4d9169961890a2439a64b11214486758aac90bfd9701))))))
(k 0 0 0x0)))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [107] [102, 104, 106, 100, 105] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e6)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5) h3 h15
