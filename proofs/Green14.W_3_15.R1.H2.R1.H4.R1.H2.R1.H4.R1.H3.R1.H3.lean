import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3`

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

def rootR116 : Nat := 0x100800000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000020020ff280000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 116 ∨ x.val ∈ ([107] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 ≤ x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([105, 103, 133, 121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 97
(br 123
(br 90
(br 118
(br 145
(k 8 14 0x46cab136ff1510ea55c24e248894c6c9b5084bc6c6aa6cab90a7c4b4675591b12d524e23aaad2e2ac4fd5709a58b90914467eab26c2466a52c9b46cae5c9fe2ab30f65d8889c420c778f9fe8d5588aa348a9fc13b8aa1cb60ff153d977434a91522b4b0e2ab4f87122a5dc84848bb8891138d2536c709f22688a0e7aa54e225c953fcc73f92948484a429511163d2536bd02fac45ed46320835d9576110a50d440753bd85233514258d262a35463a6c17d0a3fd36418c743aec389222f6a2ab84855af4559ea5cd2420c5ca1d76465573f88826d76c72764db547fc6c84a269f93e20c777faae42a915628c6aa6c4dceca2a5a14ca354aae2227c585726b0ea525aa9b0ea444d64d5493b87751aae2aef)
(br 137
(k 8 13 0x3b9966ac844588941d56bd1970d0cb8690d5c88b6a9fc4590e2e52e10741aa6765e8a93f53546556434458bb54b54be04bacd969dae454b54ff3f0fd5594149ca0cd61a116a1142a5112ab065508cb44a5d7a28c908979a897a0c6c9a849869728b0973b890d055f11651cd512ab54c7c9692d25b3f8c81575d65c652d11b2ae5a2859735598d515aab2ae2ae5a1dc7f65acc568ee2247755a54a68c65054d3a8851dd56a9908a94d43bb2e1a112599dc7f1428b23629a5d7aff25a26a750a19aca4bd0913a8911c6525e9ae9628c94c1d1623f3525a86941909d44550796a432920ebd8d83b8ea970c24891941ce2b355a7c15289a085319e96535330bb3bcc4afcb53b5c94b29aafa2c225173b6a895224224b65d8fc4494c2629aa5a7744a8d56ef)
(br 141
(k 8 14 0x890de950951c4de8b27c8ca5c5d859bf6964b5522247913b8a9074668213b41a6cab9898423f4183883a7c4f9fa7faae627122ab1131968838cc46bac726232c835993194855d5354c6424f2d94a7e0e1fe32e7ab341c1668341ce3317e818e6e8ccbd1f151308954887518d2950a7e2b35286296822a66e29e97acca7a32a54c5fa27ab34c4ad9962b6972963f410bd2b8ab6583ad4d4741c65ff2111226c9f3892a03b936913acbd9609f9bd448cc8490cbdea4bd4f15293cdc97c66224653515218d2e575458387146438aa54b418f88b28307162a8c56770d)
(br 157
(k 7 11 0x57653411aa5592a17255cfd524dcab5e883d443fa6c8fa7e1072d83aa58e1aa890dea50a94494a832ad2d15645a9a98844a2d4b3777c44515de0c35f20f519495f054d051252bbc4d94a52d23458f85291311136888a544523450f64dcbf52a0f51938890ef2a5122a52f52d0452cde430d08b9b89bb54b95488fa5e94aa2910cb54493d24eeb14861a11a3fa44309627e8fe950f59b97655aa43fa6d8f15)
(k 8 13 0x2ba26d7aff25e3be3e3fd0a4be4f090ef2ccbd308ef136bd93c44598d52c221d4d44cdddf1525a2ac9faa6bd13655b1c42952ef1366a87facd5626c4db1cd5112ab548ab4bc845c9ab27848bd26a65865a857b29106598839c57a47d3f54aac2ae0ec78c8a9242852420be77a24ce20e9b14b4da94a938af4184b114133a2454a7e718cbd42f84da45211462a4a355937413a8910a283854c1ce22a5474145c7c2452e2a2909c4912c54a1368b6ab2e1a21acb24e116b931d534d2f4ab20ea18b92ad532d12e22e4e22cab54cdc4dd7a26e1a63833c34bd27ea95590d12ebd65c662333)))))
(br 127
(br 129
(k 8 13 0xcb22e830d059c36832d0612c4913061b291e23c486d04ea58c94197298689527a96b2e3e47d330b14a4da4a97b239285ecb48fca521065cfd3394c346a97a48e5248c90a84a09c4ea1d45164699a7f2927ebd58c96da9b242197219e9ea505218685eabf3d19626cbb32e7a3ad3423475a693226ccbafd064a184751fc632b25f2f465d34659376d04db54b151890a243b8feb365d7e5aa908f91f48e4a9b2968bab95b2274b2469b3d899a3e92a469b2ed462435b4c51f44cabc96361dca30ea47cde9b1133b8bd44a2c1d4b13685ea2d12599fd97350c931878a365257c573a97a46c45dfc9497af51299fc34a9a962f6369fcb4e21ecbb22e6e27e1ec50a2e972d8983dcfc28c7b25d773717611b572f5372327aa7c6e4a132771fc224eea31521fd7a9b1662ccea4b4bd44a2d9719)
(br 134
(k 7 11 0xea1d4ee528639bc419dd1208938838cb4ea970ea7759aac505fa23f415486a97aa9448752b654a24ce51a2c378ee405169293f1dd620debd308428e2973a896a227117a88c05253388525d469b0ad9b88b152ab152bba08a8ca69615ba2cd44cd560a6ab2ed329bd4622296535e953044aad462acf73f2ce5a0f6458a93f9941624b4c35f0c2ab9f929a59dd9713)
(br 94
(k 8 12 0x8ccfcb32324de228b25a9a84dc9455937218488b0b355925405372d88ccc32e6aa58cb077558cb45a24a18a6971561fd96b3968449dc92a6a96a429728665a2c162ab3b8fe285164fcb1305214bd7c225164ba66331304d5525dc654b528949199ad2d821dc7f17e8559880cb4928c12d8286272d4656735169968998cc852f1b13e0c2548fe9f26a90a5e36077449c426ab1404ee33a34448ce3baa5565d81d4b184c94848b12ee4a80cd480c853723)
(br 144
(k 7 13 0xa518d29067ada648925a8f9d43494a6a92d3c5323aa6c3a854cb512ab1eb2307d8c9aa2247507522552ab23226552bb1561fd3254b2e5a464a0a64a088b3ab25fb13132948fa5684bd0431cd491a6d190f50cb378ce3baad4a3d53229426a5d236aaa67a3244293148d524b92325d76991665d94753d2f2996865d0429f2da0a644292ec929ea0ca5fb1b)
(k 8 14 0x48c3d647191254b667111413aa320fecb9692d156cb7ec4c196d52c64a4b5258992d3d4a0a9acb8c892a5a990894962699d3496aae22a90634f92d3f47ea5aa9418f625a7ea657623519262fd4592346455c442ae4a7ea5b139f8225571112d949250fd98c7d111672d4c8b125a892cd571b24a0bb41a6444aae5b13aeb1c3f4ea9484d9572346414238a94c10611fe82b37e8bb24652982851523face4b1bab901464598b38cc6c368752652e2acbb63875264ab5487b46d67139687ea1489a46bb0c125a8ca5e369f02f8df235d913559198daa63e4651f0fd4654b1b2323b9131307f8d87f89acd961192266ea929a466ba568cb2ecab96c4c49566504f145889cb557330b396c6e2335)))))
(br 136
(br 119
(k 8 12 0x4552d2f4b910e5eb5497bc4438536d65b1be4e089a693245976a310ecb9bc0c4f946439125ac894588310d41a64bd5d8bb2cc28e6a96a2557130612c5064b662534bd0f13b9414dea249d45809630d121a0a6f3d5293d25f0d1456a9215154d86cdc27aa2cbe1af10b6176c73784c8d28b9b826576c7355061526f4bd572d44cec17a4ccf53e17233c550e234995186a885a1a7c354a2cf53e6b9d8992f48d08d9ea4af10895eb553628aa8a433d2a2788b154553251464bca354cb41f49fd64439063bd8c7e2554946c555723)
(br 94
(br 145
(k 6 8 0x3d449d198187b1527ac6ea66513e5d854977254db1c4d9258c9510fb25112f554aac4f846a24a94b87122536d5)
(k 8 14 0x1ed076ac9c0df0793c0c2ce928093538c6c049448c3459a87b44c25d9733a884dc1d8e13e4dc1c5493689065ccd12976a8529bc59afc8f91f44cca1136948551868ada25aa978d9332368984bc7e675128a23f45426661c48fa26273555d042fcab4491b44d2e4cd3b44e0e2a71b0a9cbd2f3344ea21c4892b67d40426e6627cbf9dc1c4fa7f139a8379ec25cfecb0de4fc1c405123d95b83ced1312e59c6e4e22c7f08750897cfd364f96c53d2f448d531e0e6f07f27e36225aa971aa8dafe872d0894b8fe4b56125a890c24bafc5d92ef5a188da5c44aec3ea7a2969e4491b5fc0e6a12f15d16a5055984fa9706b439562ad2e1bd2f15d1689548448894b9bc4a94a4b82ba2d3b449fc9f0b38d8f6bf93cdc2d97e55935237030ab9fcce6e2ad039283fc9c2ad12a90de9fc0c976586384f55cfe2719))
(br 134
(br 140
(k 5 8 0x18c872d69926c4bd061be6eab08b2a54a59b2c32d1a224992ad4a14b3759c6c4ba6e17d9703)
(k 8 12 0x4cc5de669d8c244c8499a2641e772d0fe5fc6c29532558b32c4892963626ea59dcbc2ee368188fa26264ed3313e9dc6de227f1327e13f5b83cee5a16652c0478a3681a7640cf11fa248d8632f9613c5379dac68b350bba68a95283ba8c4c9ec3da96821524f97f2d8389dad632eef1f08b2ad5265cdcbba765fcb4a797ef19993f16b3b93b54d6b1175b449539bc7e2618cab1aa2251a235322d2b5a6f1f27d56970a79c47722c9fa089f9ba94a797eb38dd442fd015454a46d6620699a6f6925f5b4491f20e6f2fc46a6f5115b44de20fe6e890cb78a6eb1a68bf17f1b13f130fe5f93f37162978a951cfe4f97ef14c889cb4bb166cb9489f11a4fa0c5f9ec9f8979beb68917e2c4892fde29ba94418a4aaa7797a3e22cde0b6614f89f5fc1e7727))
(br 154
(k 8 12 0x13b40c4b97681ca489aac40d0959a62c7054a945face660eca912e7d08bb5a76bf81bc4234bb2ac2a49f9e98e368181f53f3d1524fafc4688d54ab67614983a6e9ecec0ba912cc9f9ec6de315122548c7448712241c489789b4818ab4f9f6ba26e6326f2926299aaca884fc1de213f159bcee7a18e4f86d4ed533756b5481a364558e20644e36652265db1d3244c45c0c89b1e9a22b1b4cc454972ee8777097659775314f378599857e2552e53cbf3489f3e87b1035facc9748dae5226e26e83b1cdf4f4fc4de2a1860e9f09f2a4ca6aafe760a9a7ccc3793f3b44d572d)
(br 129
(k 7 10 0x12148c918875343f93e5fcee6f150fe4dd3e3c57f2528e9ba9e31e9a0fec74c83593683a7c5cafe772d15a4dcbf9283d91227cda83cec27cca5ca6427c6f4a93736a0f2996c9c8999653e36638c721c63a65520faf113d78aa64b19)
(br 99
(k 8 12 0x49497cb5573324a25e8927b079692d4bd378acec4c65a8ac6c9784dc953d9fc8c4c84ca0f2d5488da7c990f58d8875daa49692991a6cda246a4a6c9da368992d356467f5689b0615986144aad130a9559372325a1fe2a4ddeb3b25a7aa2b1b46d441fd3e1675d25aa913baec56362644695d16244923153fa54f61e27f4588f8c247d13730891867f234d94d1424fd332d12d4c87aa0d0ea923e47e469b5dd0c20d13ae91346d253d55319)
(k 8 13 0x8b32c9ea5a4ed238aae4536462772f4cc2929b2ee9a9ec8dea4f4991235d9374d13344c53537232e8cb46d964af126e2ed0e4b5239db5499a46227514f4b19289e91b238a93327c998fd1996aac5c54d3f95225a4949591a6ccb9486b0a93fb2d7248c99a46f507f26cda1b4a6a7a5d23553257888d4649ea2a2477b96aa5562e448d52ab13d2e9231527f46bc48d9e23c552f51295ae3627cbf2a494a9a7f17e8d91c5692b30858d84bcb491c55722362b6769f6a92346c969664faac9d93ed54d9152ec4297648deb1b04292f2d454feb90de448fe5354f2fd66f10fe3249d9853ed5a18535e33b1372317e78c944fb564e3d49e836cf5ea14b3b8abc44f54ab913d5289da473d454ba27aa5a8aac9688709a91aac9194b3b9eb555321)))))))
(br 106
(br 145
(k 8 14 0x2da34388789223896d1a6b09194901456762026d4c9fc9688aced1b3f91540537211494b8e23f935468712bf25405360f1404fe2fd1aa31123f87b388f146a5c78894db6029b3686b27a1acfa569fc258ad2d9154946d0f1afd2440676949333535a345b4ea46e4a2353d80a6d3f0313e2b4fe41cad2922266aab4688f93c9f22a81a027f4db1c2b64225e4f498cb53f218394d2141764dcfe9b1f29a1d4e290cb6122761dd573529a9d87755cfd218a85f1bc4d8d69f13b534d64d9fe06a90ab2b642486068083c922289466b13f4d0f244a9a58d21534ea9b11a3e9062a2a5a449ea152d378a5224a33baae2aef0a181937152388714dc1d1390855a249b4861226a9b136a10f63fa64137099aa2602bd)
(k 8 12 0x11b4844baf431c8b90c1c5e89a92196aa4c72f667092864d53e4ec418ad9b8ab65cd52154841cd464ced8e21ddf151964b83aaa556224754d935294c94587718cbb09b1ded27516d96a2480c5465a9636203154849388977b26770d0cb4b66a32d921fc9b276a53242862a5552d25a78cee0e4dc8a9434b20f2d89cd53e47c9ac4c648f19ac1c4891a4d9431563890c4ca3a6b075e9072f4cb14a2462b1313e41c48c566a49d151564fc1d920fe9f1768a9dd4b3b86878a954713e27c65a5cde4351541d923c54a1bc92a3e4861aa54dd7c06f89dac4bb2e9a12e71294c983c9c1854226f154b522555379091b2930778cd60729))
(k 6 8 0x10740c4f8ab5998e1fc358b99da7e0677c0446606f50952e60625b51122755991b1e25cced3e15a952369da7d8e17278acd0307f4fb1d1b15)))))
(br 96
(br 100
(k 8 15 0x13313546c4d1b0c783cec4d53e7ca9423b354fa067c89ac6c4f88d63cec819661139aa924aa358e46c46e6aa331d3e1264a875a4acc1d54e4ab1cff231464ecfe1fd8ef956c54225464f93b4694b0ff3b4991f32cff2964993315b4b8f87765be44e5278ea8a488fe5387f568af96d473b4a81ee2624e779ee968dc7c8cc0c1dd46498774bb2c27ca324e4e4cca34683bbc4fe22b393bd277cced4b0d18e26b1d5995b46c469274b08ab1e3a08d63c56be27c93a5ced5a0a18da769f3bc3a99645676f952bf43190d9da3231dfa2cc8cc0e4646d1d07d81c6499c35fef5)
(br 120
(k 6 11 0x14d8cbd44eca1548a12273b6389da161a4ec1dc9b9daa42b4368b63f9467705b58a029b9dc354a2a4c70ea2673f54966093549d49b63bfc4385497c42ac4a599842ac4a59dc35eb1d)
(br 145
(k 8 12 0x13e77ca450a773d13d5c9fe2853b9a84f936a1909192853b7cc74afa765c98e27c7f3be521d53b24c9da36a91feb31362cc9b3b89b42b1c5993e8d8757f8870ee379352da349b63a863aad22a1671d0a9153218e9d4529453ad35fef528a1ec2d9372f0f71341c8c9cd1b8e890aa42eebe2ee3b192323e63a465217a8810b6852929f9fe4a9b7f88cd2d1b2029b0b14dc9425c739ba361ad1b26a4967e9b7f8932a4ad27c9b63c751a1942327b28abb4063a732968d88e98536c71352271d8c87713e7325e3625c0ecde33a4d760ee33a4c4066a8e984894dbfd42bd)
(k 8 13 0x126cb2ee6a24ccb92af45e8ad8abe46389f2f64e1154fc6e6a22a9f3d437af418c935eaec49b2d531d18e294f5868b31ad7a31c2f51a539070d4d89bcfcb314b0d0be2690a4493f1fb533a91a1cd42bd658235968107f13754e7e9740af45eb1e2623a7e825dfacb19737436be1faa140c2052ecb94a9463849d2c9b126bb94ab423e791ccc74982a6fd659d44a5fa651970d4baf5f20eaf511d3a8f94d652ad206869fa8e8fd1297cc7542a523a146cb19737868cb7ea344742dcd51226c81aeccb4989f26c659375f1971d4689a9771324b1b4baf5ff19))))
(br 84
(br 145
(br 94
(k 8 12 0x5c9aa2e4d55390e1731117301368b93fc849ead53f8809b5215f9ac2850e2026d4852e1ea90a5dfe4843f8da2246d5092e531ea3d5214b92d3e4dcf548436a429f5fc6c0bf370be33bfc979fe475354947137b1d26bb0f5485fe1fd216a836a7c278ceff112d50ee43b1d424844052152bfd7e9b0898ea264d60e4d525a890744e5a2fc1bc735fd9c4066a24a7a94497a49dc1423b1ae5e1ac778f8895fd4c84cfe6625c8913e4d92f650979a9aa619084690ea10ce4d4c29b053378ef39a258eab)
(br 106
(br 85
(k 7 11 0x8326c7712e63828912c712e1852b213b8909dcf5243114549f2f03f28cee1cc4b4e27763c7c5092a448a4c754d546421dca19a93d284f51dc41d42c7af93325a918f9bc4690a44839a85225188393483a849b10a2b92d444de89638509ea751da8590a7c1dd461db514b5218884291a44b1c469da910893ba8e2aef)
(k 8 13 0x1229f28c8d146147033d51a511213ba064b47acf51d788839eb2d4851547542242485ea7727b0320650d3f5253d7abc48a9ea8ea84a29b0ee4486f4d86f49aec4fa064d4ef40e960a2a4c24346128acd4ef03f3f87ac7c4fc254703469030fe78bd44fd213ba064fcd121283a4cf524b03789d5361bc44bd41bd370310941e5e05f909d5fe935dd3420f2f3fcef4991b4251341e5a23690cf50913f077a892cb53d27aad819034b881bd427e07090f1345eb1b46a6481883a6c6b0d75f4f892a6e7e26dde1ea5314a68a0c20e9f9a89f819de6b4681d53e77a6d433b))
(k 8 13 0x1e33b1e34d1de90aac46e761df3b7881f9774d1e2752423c4bf9f9df3b5c91f146771468555c741748d9d88d1de4267ef1a681d572bf7c89dc5496cc49dc441b5214f8812427551afc89921498b29d53b4293b4fcef8abc4518a39d90e4d8931d576a18eab49091b4860e2fcd10bb4ede33f040afcf14c957218888d0f1293218e9d49083ad35e2991214cb448e84d976992ae5ab17fbd49b8511d5fe2b477444bf5c8d11a27531d3631c7f9372e49aa7a488da51bfceaa15d87fa84f525a509ea90a1e360bf9f9deb931d1b9d89512b2d11a4a9dc9abd44fcff2fce64ccc728cee244ce20e9537a142fc99946779f83b97f157c847ceea377ae556ed)))
(br 120
(k 8 12 0x1038c8b10ea4694b358dbd44867654426e76b1868851219dc555a2368512f9d85994b358da344fe667d0995366622446c5676ad7ac448d865cfc9719617d0ab39989b46d1322693058cfe264de37111464d8459467724c28cee5fa15733b1358d84d99ca39dbd54a20443a7685037a1493898da26e37c4d127506d09ab31fe88a266643636f513f26f219d9374fc9fa433b89c555b1d0a6b2c32cdb25848acd344f66b1b036a0d8e4c67e2b6433b8a9034843464a0eb312265b1314a40cf54852d4b8969964f5ea9998c6dfe2249b9ea8d146428974dcba3d48acdd1b3d1334d976456368720e9ea2a25e77a243fc548f3b27a4691b0df3344cef44aae2208b4994227e9b1468b7abfc55a7e31d3f44c44449314de2b3b2621fe894566b1b0ef4fcea484ef4fe2a2ecab116559973f1562ae76ef44c4e3ad5)
(br 95
(k 8 13 0x5ecdcb914aab17a2c5eb0d03d5022154aa38a8a34861a22ca383cec484ea4ed4a2c5ea242757e87ea5c7ea944d86f45c1d7b1b0fa4cd1b4690326cab46c8691b436aa207159bced4a0fc8aa2c46dea9926eaa9ea13e45cde2b3b569211254b4fe90c0c8e9214b84d9fd4b1b0614584d957354492e26d4b335ec444dc45ae49bc550d5683f91652c751141d0d5e85cab42e64abd81be44587ad5ca38f88d1d41d516ad11a4c935474ea58bd440d3655a94112674d87522516bd999352942cca53abf4589194b4eaf50f50eb214b89b52af636ff11a51883a12810a23a97b0d2e42f52d44966ff458429255ec353607742acc86a22a525a8cc1d563e455946a515628d731511625b3328d5622d730724e19d0799a422354151c3676ed)
(br 85
(br 106
(k 8 14 0x544979da214f552c8476c243b5357c89fc753544c4c26751379334b9337c846c7d1b0871be3f3342513110f9444ca0c248a2265418989231f2633b32c8dc45121225d234ed07f1d50c548f8ed63a4223f514862231e0e1970d4fc436232f12e1bc87435094488712a509be0e20e51a1e7e21288a250763c7e662949a98e890ee3a88fd6d124854b0d11d63a43078d8c7116bd3b43ba95070de9994627c88c7c88a3f353bd8e8989d044462a31c8aa224898e9f8380df5b4c5131118f150de31ddb078d8f911f44c249f88997c44566228f94747c5b6232f37c1e660c74fc1c3789126a88a8cc74f8a377a26272d)
(k 8 13 0x1079d8a38f997410b196a2665bfc839461bcff65be42241be770796c44266f914199a4311868cb3bc7799451a433d243418ea94fd20e8a8c725d152671988863cb42ce5b337fbd4434fd4554647d2d83888cb5190a58891983abe6f0f91f9195192d4660f1f0f53391fa0a5aff9990720ea10ce8512e838ce4648acb5467789891484c712131e829ac7c9f2422ce6aff8dbb490a3a8881be669098f1daa831e3b1b0ff3892f809973318f139a8909fe889c4cb7a88e9d5130eafd090cb5fe8887d1dc9b3391165ccd2e1db19475112828090d769fe25f41112a8c66233311144e823fe33211da3b682fd52851cdf2d44c96cec31e5a8991912f9acb667112364cc9ac4e32226852273596bb60e25b0723a9298e7e9411fe76cde4313232215252963e41c4b912cb11196a334f0ce1dd975f3786710a26e4b2d7fccdf2bd))
(br 140
(k 8 12 0x13731c4b966528a565c347e8a527ebd9b98f131335461a55437cd55a4cc12e87266bb1b7a8f529463c1c8d8f541e66975ec448ea1a31d375684db1c32e1a975ebe4235662227ccdc3bd664b9065ec351620cc74d94d4853513f5dcde26234a510750a5a4d63e7a9d42862a3787d4192e8712544d074baf636ed17a2b44c88d58bd43e5424b996bd818ad042a2cbb32ceafd12d10aa1458a15dbb4285165d8a165af6263b44b9067512e991214baf636ff)
(br 80
(k 8 12 0x236ad3ac7443c4456be49d883a54755cbb483a0689877ccd3640c8e9ff132069b20689b2ebe444f908a43907151164d93f31d07079db5447d1d4444d51249aed8e4d50707590a5e3626c928eb1b2964bcfc1373392be5fe2271d2429713388be40c32145937076aaf42447d9d9f227c8b2ee3a47445677117a9110c6ff15b1322b3b12e59848b462b1b06325e9f97cef8aaedda25c25d2251848c444fc758f152420c71147512445137c85b50f354bd1d0bf3b8aa2c4b5f21d62acb6a91140c4d4f588c6c1be22cb0e63d5355d8d53d490cd5164747ac44226428b23a1be22cb4bd6c17d125d8a725d973f1216a837a5c77a4c8b65be57b37)
(k 7 10 0xf923a7cbf47fbd45ca268dbb4889da1b47d2a90d0498ec6c4488dc8536ff3a8cb1ff4d0f980a228d8978ff1165cdccabd2224bd0740c88d0e421fe752f4888757fc0d3644497a6a1323acbe1a88ccc57e3e88c0d9640c9e9124dc448ea6a7fa64226221dc9b90af636d5)))))))
(br 93
(br 120
(k 7 9 0x63ac41373b3d418c9b58c461a2264bd219dc341b56222cb189c75dea510d888f57f923206a74d897a9515093869394fc459261bd4b3b89c75dead0d131d031ea18c8981a966a46cc71238a9fed12463789ea4b237fc0d36d5)
(br 85
(k 7 9 0x3b43b98e85122d514a83af413248b54ada0ebd8d98c63863a15da18f2344d5a2844fcff899e4898909c646855ec64868ed4a9f23b452bfcf95687a92f83a54811072268fbe516a15ebf48685054b210955697b2d888ed29447512bd1223b5115697b1911156821622895ecb626ef)
(k 8 14 0x42ac4a51fa3f496bb52a21aa51a24abd448df26887f9452d4abb562294ed1f2fd5c8a1ae418e06991f2688d11f241cf590a94e212990a9537236a9231b4425363444a9124dac65a1ff091027ca22588d12c5fe858cd1429e32464409aa7fc8d37210a78cbf57a970da3bd7248cef4863a11d42b1c7fb45ea12b1d3e4d17e8ef1fa22b1377ae43a8839358ac6cc64551b246ff4d845653137791b4edfad176857e0691881a2cd131e6e89c643b5a2639f2fd07f9d52991a6c266227c894c4e324566eef56876994ff1267f96c41e3277b1c839ea93846ed27ca46ff8c89703fdeb5b4fe6b3720e48dea7111b7f880bfe469b36c843b68a4758e465fe28a639549b91c24639f2226ff4b889c1cf98cbf57aa1)))
(br 99
(br 120
(k 8 11 0x53b249d9fe4750a1497faac20e233b46ac427749469fe1564dccc4fddf131df3b1564d8ab778aea928d26e77151365584dd25379dbd6223fc91c550d2469b16621646216271904dc464614645aae2626d0d157139dbbe3aad04c9ec9b91868912ef8993348c44437c1e66286473512383a268d115446462642caba8989bbd5644489a234312d8494388949293238aa268d14e9b04b556894a455c8e26297290d19689b2ad43238a93b276225572388bbd5ad5)
(br 100
(k 8 13 0x445de41dda2548891a445dead6a846c1c94c0dea791de055cd4959cc1c8f832cd495515219dc35da3e51b11377aadaa910afce51a44e3225b3b08955c4dde22444c4c2265b072463e496a2626ef6a88d8ab8cbfc2733b83c75117a9192ac9d863465564ecab96c1dda850b14ed0a29ca16a8ed0ab4491621cab42ab63229c919358d85cbb686950a1cec8511ba888ba19b53e26f1108b88d0d2aad3f93b2a2a12361ec5197e76b115f1ab3b53a2229d0240d4223629ca324e76ed589b44d494d2422e77115694e29c2f94ead589290db3b2929ac6c8b509841071b14f3b76a451b1511d2973556883a2aab3fc2b516a581f6729aa8556f94287aa7cab0ff50acc3fc4f5572f59a144a52f50c56361077ca843d51546a9c11f51be50ab9051956858392111aed8a840cd4751431517283a26857cab676fd)
(br 85
(br 106
(k 7 10 0x10914291c544ee2a769158894912584af647510a1488f941d1525b1122b2342a6c4482352350c54c22647b25a4451526e96c4d4289429234b42267d2b5f28392d44a852335122216220bd42be42165a8989842a8c90c0442c441cc7b488418e691214a350c5646ef)
(k 8 14 0x214266ff42bd42a2958492d445224b446d237fa349fc640fb1591bbd0aed15f8ea1a48e1211342ac48da26ff4465a23e4fcdd1b44c44d1f9a83dc7e93238a848a2295122a70a742890a15da47e2b234d9353d4850f991c542a9ea8a88ac8cf942a9d138c91125b1303ba8d0a2152d8888d28ca111d514a2508a13ea5a85034ab27b7ca462b237787f9db1b0b34563a7cc4dfaad22691830c1cf97e888cb43e49f1922284bbc3b60e285f2fd3c87f93388a263fc77c76b6892324488ea26261df2d88c8c48e3a908b11c65a44e32276ed7ec1c779fa4cd234dbe50abd))
(k 8 13 0x2055a1857a226ad58c7441d6268885568ad6a8791c4b10a72c50b115ecb43b52d2073514ed5568bd4dc24204610f691568428ee8713b308913b95f0f73b42ab5631510a1264ca142650a488918da356224491bbd351da2c50e852127ebd515568fd24683a157b192224248ea15621f2b97e89f1398ea2a779fb3b25a8a9158c9fb1b0ef44e324251522b113e66e8b1159184a42b8ce758ac8dde9b56823277cb4b6459e4839234dc24839f2fd5e8f922240df283cb442a364dc8c1029aa34ef9b85b3bc9b91c55aaa1))))
(br 81
(br 106
(br 119
(k 6 11 0x4d95b1509a9db13af8f9207159b8ad26e46a10ad45476a22899688a91114315429de46ab206294445295696c438a53baae261425292d40d4d4a4b59d55a7b03bc56be9b04c94a8522b5f3baae46f1)
(br 77
(k 5 8 0x1033f9037fc8c688ad819fef10813443e436c8e06990eaa19288b1423c46d52c0e02bf)
(k 8 14 0x2ac8aa8410d9ca069112d7ca0685103afc563e10a44d22894fb247fbc445844d6e063c486a068aa1676bf2be27e7ca2a631f32d50840ebe9727677648c94f8446b703142528f14c91242cec8da763e4d127677a3868ced0908ab26770d030c85f303af9557f2705ccb6362e495658456768dc34485159dbe44291552b441f2812949aa2ebf035f91d11147e06223033450b2d0d14a88fc0d5a48c86cec47d2f1b12acb15a2550152973033684f6771125b0342c841035f9b436b454a46d23040cde6b0356c559207d5295b2109a9f54a4452948d5b0322a89b45e27f25a84835afcad035ced7ec98a889788bf2152d13b64c550986844bc432488cdc40c8e2a8485978ab4184919ad222448b1b65a0db2322d1b048cd66e2db37525933b8a88b84afe064351322686a232d12989bc40bf3c8db4d91c25a28d)))
(br 86
(k 8 13 0x8b1ff032369f23a88bbcd122240830cd53e4752d455de68c8c458ee3e47e91b48ddad126e8b2f84dbe5fe11594c648acdc0da652062a4a5372377a847aa3a2be9da165a154ad90d9da367f9088b2344ecee4dd1b8c91b1f0c29f0f99b845cde768d82c4da40c0c9da369f919fe2a27c9489f9ddcc3e62621a5c97c9f21a479dd7dfac910d345033f91132488a3a8d4f826e53037f913454ad93723088d6d1326e471d77bc41f303ad8869447f9d5034587ebfd1d13e81ca63626f0d1dab91f22e4f186a067f040c56064de1a8d9dafc89845afc428619aa7d1a1da77116bf3fc9f0773fe661dc64a7e76f97e878a5a8714a475119fa5a789dc214f1047408b3154384e63a96a14f10f9294288c2edafa8f153bc8ddeab)
(br 100
(k 8 13 0x4fa6a911a21dcbf18c2e67691a367f368f11238da5303468f11567893b32e4f210b99d956f98e8cb4ec4e677150f993a429c91f24f3b8aa442fe22f186a9423e8d81888b444b5ff0342868c8e2a40c68a1aa511b86a0668a35e2f50d12268cbe44aa8b0d488a728493a56421230d17e3f8b98fbe457d3b8f84fa466a3fa54244b186a362a2768db448a9febf09f89889be632ab42bb43fcbf4289eae54a4fa1a6889108b226a9a76773fd4247483a7aa18618e82f8ff3b8ad7d2d5ca143fd1f65a95f2fd)
(k 7 12 0xab0952fe3a12707156852fdf2fd091bbd561f3153f57e3bc1568577c741de8588c35e2a510e4a8ea918586bf1532d237792e14b1f25a0654391f3bc5646ef5593b3f49dc357eed1ea4251511b8ca5c465da7faac5287f88bc61a08550896a328555bb5f22464dbc448d56ed77ac42352311abf7a9155288681366d9dc557ea512a5fbf5f246c970978dc64515158f93e285df232529d8436768552afddad1))))
(k 7 11 0xab2841f66a3f8226366d0ff8d9fc65ccc8da1a6887fc6e06a746b248e8252ffa4c6d1a23442cce1a09b46d1aff81ac43d51d9088d26cff8182531b7fbd5a23d42686d58c461aa51425282966b1b4f89b46c1371b3fa96063fc1eaff8da9c4a6068aa95a2d5)))))))
(br 129
(br 93
(br 130
(br 143
(br 90
(k 7 13 0x4b9165e92b271fe52bbc4c92ab70ff2dd12464754b9844a91212a4da658e15b4910e56a6573311fa18f152247b18e5c92a97296be3f424916ad12e9190d354de9b2969226d320f63fbfcd55ba4446c5bcb61a2243da549b7f83da558eb116b54cde1ea4597c4f5166f1367ea5dfe236976387b0f69714a919dd72a1)
(k 8 15 0xbd0c2b906916b3fa66a222523afb44254feb104a9b563151aa2c52a1fd7b09172589aa52a44afa324db04255825cbf45286d212610da48d0ad10d5a8a3645923224a4b5612915692d15b0910956a456217a56d5cfd0ef56a44244852254e569366d609bc6a97a5687fab632304ad4d832ab44ab556e0c152bbc5694a9b1fe529aab72e8529946892d6087f5ebfc5e89156b55122f456b545697b1915a60895344c1355469b1825295a28a96a55aab7919e43f4f63685cc54fa1fa7b5e9270f6ef18e8da6c305feb728a2e692a6bf4ba1b45146d5e99484a8a96bfd12344c72f451a6ca285f7fade46a1))
(br 119
(k 7 12 0x157183272528c85aa3e7e13960ca45aa526387d1e5731595d7c4a5820b54a4c78ad7c8aa9a60d5e563044a582455364e6f0f6448b51224adac12a5aadd3616aff2e5475f9fa765b1a24654a1fc529427b1428f5e81b4c137c9c9f94a60c655a29a4267ead0848ea37a3d12b50de5aa944794a51b067a4b4f1146c1948b70be3fa8c5691e2967a294935c8d126aad2d4a551d7e2b37)
(br 127
(k 8 12 0x12f251224956b190b79284896b3f8ccdc4266a26eb55b9fb2b078cd4f54bc6c788b58c8529e46d214a727e96c95362b42851e4dad4d15bc8c4b4a512396ab5222943d6460db235bab5e24344a9b48c936ad2f58225c56cde4babf2b15baea5b372ae2568b230fe8c93615f28932951ea9b8b66d5bcfd6a7eca41eb574b9250a31b486d6dea9709125c8926cda4352a26c7f5e96e7e0ea354a53c8fa35486944dab71a22c4a55e9fc214c15ec666e26cd5112688b3cb50d4da54264f2428b13f8854daf64751)
(br 159
(k 8 12 0x4dc972a21b67b2313548e7ab514a0ae7d1ab3d5a8a12d57b1911121aa50ae6aa528aad6322845897a5ca5c25c9ea52a127af12fad66a63086a4b3545486d4443d4d2e2545392a929f49eaa27915a5a92a87918568da57c6d5ac8c354bd1b4b591c951e9b0655695152844c442555a5457b23136a53c84b52ab12e4d5162bd1625c9e2a54b93723222b35bba5c5ca4a8a895a552594c8c4a85eac51e6a9722473d78d7d6a7f129137a8a7b23569234dc96b04a51234dd1e48de2ad091d150926e9156b54f21ea78c8c4492a5f05d4895a1eaad36a3d4208f3c4db2326e48c3ec94ee2f87d4b4589330d4a8958764dc8cdb290da4dcfa57d371426d478916ac556ab7)
(k 8 12 0xb536932788d12c44465aad2d69a17b519885cad436bc54b370f93048a29e9a4b9450912d5322d4db3d918bd0b5a698291c9c48d6a7f0ad6892a2468aa54d529a98a468aab4c13688aa54509b56ab79ba3c3062a182bd0c7246a27d212246a2164d18a982ad16a2d4fa5ea3e322844893d369234556a8f5b8689624655a4267b4d1e2a503692aad2f6a32315a5c86d255622b5a3153f8d52f4b916e91ab4a518e6a884cf572970972957225b2394ad47c912608c1509351752e56d6a0bd2b6a3371513066e2d4c15ccf6468f24a2b7093066e059919833749513a8913949be4f5f)))))
(br 90
(br 127
(k 8 14 0x47d1396ac44f642d51652244cd1ba08459f66f3d0fd2833d90d7d4a25c1f49b5292f3d13d88a1a8ca2492a3212f3d90d7daa6326a254974f499a24d21424dcf486a254a23c484f33d28284a3278a25ab4d1419e89ba69218684da2dfa4f50d0db2d58838a6c4d8a0c3457e832d44aa5aa751163f89557cf62dc7b1de5ba3c4349ea2c86c26b2549196a83a91144d365a7f9b94d4f436b550d2561c666113218fcb48fa7b191334f516fd4b87f24a9b09b3f87b2fc7c3f9364d4da54cf6469902fa651248d2a2633746d160969c5126f48d36224448fa532331b4b83acc4a12c44486f26e90a66754ba464b13137c448c9234d9df3d47af48d9e29687191abe2466d0daf527f0d27e91cb56e4b50d2ba96af6324e4f10b1295e27d4344b91b4d9164f5114851ebd26e4667e91cb66a4c43c5418da5a970b945a95fb29)
(br 136
(k 8 12 0x13525b2708912d36916699a8d55bcdc17a6fa3a6e0e2bd12d435325ecde3212f5d4b5539392322c9515a4c9b56e8f12e9a91b26a8ccb5239d87912f2d9293745896a641f8aebd26e25e5b35162439325ec651e3545ea4e8ca2c5ea331b038b1e76a69251c450913015ecb4df4f17a969e21aa3ebc483cb52e4a47f9b89b93796ca64e4b4d5434a3a7aa90549425f3e8f22ba4de5b2938af6324b50d3c4d5112568a9254be47cdc252718695223c9b369294352b235bcfc8a88928f4d2f53b2d8f117a8f3788b2dc2247f2dcc64b50d4ca8c289325ea3e6eef)
(k 8 13 0x49d371375b8a694b379a8a694a6f93dbc5b8b79b9274d4b796a331f2329b8bd294b7a091978cfc5e8bd0d25e9f4ad17a96a666a26c973786d112a311348ab56e22c789b54b5f13d4a501938a53f90d294e2294a35b878c94949c44f4f3014d89125242438a432dafa5c1c51e2b4fe99080d3d1fb2a6d8e29f2113f94bc5013685f1bc1e2a544922495360bead4c9fd5221280890a027147a64405129709980a6d7b23)))
(br 120
(k 8 10 0x992c4534b109936ca5ea88ab41373f162972a26f868549354a4daf5135a89314ad334d4ea4ad1b94bf5fea51120da7f91897137237f86d2228c90106d9fca5362643798c1de7f299a9f54a12d0db51083d7cbb3d91a6c4467a1bc9dc4446513a6bfe5a895491b4844fca5a3c649b93f2d8a537c442dede2dc83c645bc4ebe9fca43786f5496e2dc6f23c7f9b83fa4c5ba3c99268d11fc2046d47adc4f52d3fd26a92fc8d5ad5)
(br 80
(k 8 12 0x3bd2311e779299185f3bc8f9bab454923848254ef3cb1c49cef3c85536a3e5abd1fa57d13568a911ec111e94bf57a14f90a3c5cc7c175728505ba546d4798ef506f4788f1bd8ead06d3f51e47c7ea3d8ebd9683682dd2b2d1b51ef50ea949eaad11f4958e4844db051ebd91be430494c849098254c8c47d294dd5b1926e23e75609632d7a84252160cd4494cea904f4ce93549254dc8c3d4f246c675492147cacd452528e94cd58319091d152504dc466691dfcce13723242978d8790ef26e66c11b51f2d5e8990851d656254858fbe44a51612e8f3aaf42054a47df251d7a94c65faff)
(k 7 11 0x96ac4051cb52aff608c14b4969fe8558bd4609722e5f2fd1f23f5fe3043f937151830d91a9444a4e4da3231c4d8aa8f9684da324865a7ea3c7e8a7a3e852c65ac77c921424848f5495829b26a7e93626d632d0f24850a295827e90910b213f533197faf45346d264fe0ee1e52a7f242715281e652a52f536048cd4c6b926a9386d5ca649b9687d29632d5)))))
(br 90
(br 88
(br 127
(k 8 11 0x14cb70eea309fa544aa256e0e297112608f54b92d1e12d449fc8f12e7751cac3895251c714651e17e969c51928e8faa52e25b1311f25254ff1b0da2532d4484f529919fd460e75b1fc5ecf44b57a5292d435834747b2c92a3e60892a561212f1f11f4b9c44a9fe6a25c4bc7cc78c86d0ada566d94a556e7b04366723304973b85125d7a4352524a4f552414db1b5292d232f517a3ac347aa5a4461a92ccc1fcb616dde2b65b92cf67e1828dc94afa6a4693f27ea5a8ec186b2c2d96d4950d4b4e26d0cb2d8da4b9251c582bd06d0f6972491b0dac1929230519f9825b5ba56529b)
(br 130
(k 8 13 0x14f2fd3f0de5f8cb3f95c32cfe142b79f97e731364b8fe2de7e4952746cb75fbc4468fa1ac9a0f6529f4294d64d9291748d961cc7f2be975ea3c508adc8d3725cc147b1c9194a44860a7e4fe46f14d8919451e09b47cfcfaef2ae2253dada6e25a7f11f27b787f11291cb44894a37b06be5f88ca1c9b2b6b715fad8ae21a514b4d68f06b4788d9b5365bafc9283b9b444536bd3885723c12e56b74a9fe7f2903fbbcc721295468899de4aa3c2b8b723d2a63cb44d89dd24953fc6cfa2fc4a97e8d1967f0bf8da6c256522566eb73bcdb1517e448cb9188d91b92cd465bbd2a3bd355085b0c142463cb6be509ec254a154ca0aa7279697f1b4b83e942325126d0e27794a649dd462472d304949929a86d52c6c4fca58d92560c35364fcc112a26cdb2d05b2be6d9684a96d830d099369cd6f1f)
(br 136
(k 8 13 0x4bc945fa6e465372469bcf48cca425cee5489b25cdaf192891d1c8cccc8cd7426ca53f89b2d92ef108f77891b2cac8b73b5b90e1a3bc77cde2b3f26e4b97e27b3f26e78d6ca2c8e1a0fe3193d1f553378ac6c26f15a683695277cde7a56d374957b091234d89519648d366d5b89b4b8c726c973787b0dacb13732cdaa32529b25c32d12254cb36adcfe18f4f41c8a913370bd50a5c89a6e839231124bd4d3b80897a3c9c2f66e4cd474bc644aadd1e2dc8f26c388b780a24ada5d7f2d)
(k 8 14 0x16f290cb4d899a6d6f0d07b638c7a68a6b061a2349b2dc4b9365bca4c796c7c22b3fa689528cb71e2cb46e1a2bf0d06d256be8fca494b1e5a7f0b70ee4fd0ec186bbc4953632d6e495e2232cb28c494aa57d8296a6c39adcc78f878a6c494d6949e2a325278adc1019ea9492a5a3d4659e97b234dc6cfe0454ba9b27a36a94ff1b10e4dadd7e0f7590d61c48d658468ba4f1fd372304f1fe4a1fdeaa50feb71635298232e2a32d1396cd4454ba2364626e7b305079a83f9ed6e9522a2ea461ec6b9ab1ca387f24a6b9183d982739aaf51f17))))
(br 128
(br 136
(k 7 12 0x91a3c91bbc4b8b79ba467f127276efae86b1fc91bbe7a7921a4ed4f45e6a7786ad749aaf50d93886da411b359dc566e8b1153f82fd37a2c364f1b0fe08926e8ea79fd7a26ea798e7f4c8bf1fd6e56c4497f372774f29e2e48f2fe77079a88f2fc48d1e137232cd074f8995f9ac51d7a28f5b283234c96126cbf9d9fe4e48c9b8659fc659ae469909b47891a3d96bd08947ceddf2d)
(br 139
(k 8 12 0x46ca507f3cc8eda9b14a31c9b46e472707f22516b729e9e8b723d3652c9b5f94b8f8649e449d4a8b3589b2b6a58d54d9e42feb6a5a2c529665f817a529f6db234dc6cff2523608b4951b5288d4f6469b2129baddaa1aa8da3593151924c84de2a83a2cc13e89b88f60a9448b567a48cf157441ccb358f13fa2c41c7f225ab093051a1fc4588b6a98f0732c528891c5162849ba26122967560a3d7b350b622ebe2369f22a8fa59294d5152cca55f8a514a649e441cb39a99252a2cd60ba64acca5972788bf8da94fefd)
(k 8 14 0x1e51b4342fe4e07f44c4c45c36beb326e478b78f836db53d3c90d17a9ea2686c9d1649e375b09b2dd3d3c89eadc78cd51614537c9e370709921c65a5c65a6c4f912c146e1a1324a936551f51b1320f2754db1c27d1f3f9deb90c72e43ea6c9faf8a9cd4b70639f6da9b8fca65a277154d43686d277498a9099aa349489b3a9214c8779ac7f03fced291d5365916e779363fc84f20ea9b03c93349939fe373d1278d8938cb26ebe9984c344c86f27c7f8d84d9fc8984af5ab23)))
(br 138
(br 63
(k 8 11 0x86cfd1b18e86cb5212464592d57c27d6f371365c8b72a59677c8d22d511e26daa23c64ae45bb551611b3526ea5236c9988a508b52a3c4dc4aca4d5adadc529931b48c5c3c8612fcad2b32d1293cbf6921cc8f31cda3bc9526c4ec8b9b88f8997222cb74ad7c3e9364fd1b9d8d523d16116772556f4948c1448d378489dcde3626f4d45c6a9725fcee5a25665c8c958a9adafc479124ac8d4a88d1a4adb555a0db2d426f7375b8b953c4ec8ba7a2f050891860a28cd255cb4cb6762445c92305112328fa694592d0ae54865488d28b0d3095bcde6a2566586932d17371964da7e96c8ddf11)
(k 7 13 0x2dc4d86d5b8b74d42b6a5a6e5f9ab051a0b747cdc47a631b5284696e5f64c5c778b73bca915a18c8b3ecd542d51aa4785fa3f1b23e6a5b88f2b2d5778bf4649b12a8fa6eb73bcae05f44cb0bbc5bcdd168f1de50b56be1de5ba3c4d9de5ba84db0513b83a9e1b43498e6e11a7323c5f93657828bf54923116bf14614a8f2fd17375b9471aa9fc149e94f96a7f230a323cd621c8f6594d45cdddf11))
(k 8 14 0x194c74b42de7e254ef136c7969830d0b77aa6a2dcad9973516ef59498f17065c6516305212436d11a4c97b197a83d8e24c97b0916e4697ac10c92945fa656e0e290d34c151a2e1a25caf8daa326c46ca32d8a33d9964da344b919519365bb244d8469fd965363213611d174d779219aa641522f8fecb459294daf65aff1de658e209b638ef3515a96aa44baf542252899de910ef0c72adb65b4186826e46196a97f96e0ef0d38d0612d514618c6f4b865a5c29aff0eea5a0a623fcc960a8cbe18243a8c4b8710b6ef519dc3bd826d3a8bd0f66598c51bbc77a6d420f625c773abfca515a8689b5e8a2529bc2fa2e23665cd4ef7f865c6527196ef379cc5092a17c9526e360c19acb5462f44dd7a96cc4a130596574582ba549b32c3b8a537899398773bc9898248934cb2ba2d6f05))))
(br 96
(br 130
(br 88
(k 8 12 0x1265b0b6ad126bd04dcb52a568ff3bc59d7d1a910ee4695aa30915692306b37d7cef0d6ff46b1c2361a9183dcdcde12ab726c26cd64dd268d7f8a5ce52312a5286b46c35de6d09b9bcef5686f23c4dd1ec73bc9546c54ad94e28c0d7351372a8c29346b1d1e1e34f063a7abe9110a1ac26a4d1ac71261268d14a9ba79b4de10a639222949b246a7369bc28de23c448f030d31cda8d77cf446a364d49ac6cda17a9709b4696c16d3616e73499b6ae15a771365ba5416dde4685b4d89526c735b9b5222b48d51849848a626d3da544aa5c4aa358f1f)
(br 83
(k 8 13 0xa52b477a1426cef56a442157a26d5ac7122508f2294b64bbf463929528fd31c44b2431df23fda27956842b1c63ca57b7518e05b9ea44378b6fd5290d1a24da445b93686a8c4db1c4dbf52a1293cbf442b1d7a5711b48d2956bc43466e2a71b43428cfda5bfc77936c79680a3779d4b7a596928ea2ff31e62434c71963da847e9be6a16cd126cbd2943f59226d3b3266a8dab6522140c777c8d5a529e42964e4a5fa5ba848d91ba98fd26c63c36761e34f2dc1e247d9cceef0f64dc9cc7919be7a6d)
(k 8 15 0x146572343988d4788f77ab4ab9754b46d5089f22d5a5b92d052d6e5796b243fddead12a4f88716e7f97cda8d51c7c63936378a331e6e26a8d46446adc0d7379dc9d3e15b192dc23e6a378b363a34518a16393756d3e31d6b56cdf27af8a52f4ad26a8d139ad90d46697231fa28cfda0851833a358e31cdb5f9ccac5750d3446d4688d11a8caf4adab947377f8b94c42558e23d5f262fd5cd3c23caea7c4f8c747cd49511e13e6b25435a3d8f5f46cde2a2e40be7b468c75ea840a7d44da8d3f5fe0da958695704b9ee7afd5ca9424557468ff2e5faad127369fa15138c34fd528fd5684490d2f9b51aa31120b66d1a24dcda735097216cfd21a15eb615e9650656a31577f8f5869b52ab71572ddfe868a163a6e3e93)))
(br 100
(k 7 12 0x11a1f31923427e6aa346c29e7e4fca48c898c5d1a4db1d5b1514e7788aa52a727c9296f1f1621f602ef4a89b1364b9deb109b3ea9c4fa4d4a04dca52a52a9c4a8950ee36a9652b17fc3445dfe25c31e326f266ff588a32dc4db1c86c8d178a93f2949998e2b547190c77c844d35fe15aa30f2c78ba6c1d50d518538ea95224dab78fbd423e495152b478a953f174983c529499224ba9452e2e94ab54efd)
(br 124
(k 6 10 0x1190cb26d4e4b562f514efd25a498cb5384dc95194b562bd0ad16e1d5fe638b723cc78abd44a4ea1d494a9632fd23e5492d938ff47e327eaf5264d5193f43fc6d7a97a465fa7b1197eb2d4ea1)
(k 8 13 0x23eb19289f13e47cd602bd1268f93324d4b15092bf51f4989998ebd58c6424d5a08f9bcd44a526fd4689f23c5c89b47a4c7a9faa752831e3e26d1e931961eccb94a36639193f51ea70399b53e1366d478acac68f11ec79a847cd66f015ea847a89494aa70939a84f96d4b017ebc44d51a7a854936975e85361a7ea342361a3f542434fd8ca944baf411a4dc952d24a63c657a0ce28d8f2314a97868f114b4ad4a92c65fb29498974a47e8949292dbf5e22330d3f52ea51358d9963f51946c99a6d2ebd5383ac6447cb447937250a5949335ec34528a59482549b8fcb5ea4d4f51372523e999524dcb5195ea5c2672d7abc562ff))))
(br 84
(br 106
(k 8 13 0x25c8c85ea865af921a848a1968425a28d06d4650da8a5a2361275a693225c792857b230be7794d4b5965452d25a3442f9ae9b0991851c3432e9a32d7b0926e534e22f4f965c642d9366594d7f89b2becb7ccb52e26e146a2d35de1474d17b4565c64ac851b2df27acb5428905f24c5c9fc6b32c9b99649937244cb3fd441fe77119185d0db2d444224752d9361fc89242689d69b234b9232b32d0c74cc88a449d90f5996974378be4f9de1bd16ad2342a9022232d2e92d29b233aa4d4315)
(br 124
(k 6 9 0x96bd4224b9959164d9372e596bd09694d44bd43992663c555a0ff9eb2c485eb1f18e5c8b992c057aa10a2a5a7d065a2af562494a507596ae602294244fe5cab62abf)
(br 136
(k 7 11 0x11a12e4ed1b5457e0b65fcede2a5588a525a8d2fe030d23244936495964b48d93f48d96a113665a5e7a25c4d92ebf58892c8c1fd4abf24a18f07508550fe654b8b5ccc7f5fcb602bd045d263fae445cff1b4689dcdc3fae43fc6d7e0be4ce6e77845cdd26a11021945d045c249a8d9728d3fafd5b15)
(k 8 13 0xa732c5e91f2c5eb3731c203350cb8f96280c957a47cb146dea46c80a9429636b18ac8c26f1556822e2a9f1971f4691b32d011971f5ea84405fa4fc46a5ab17abc404d2dcfe1fe362dd728d2962a09aa2e0e8daf602096c6cfef5136bd58afc3d4bd918bd5092e234a514252bd43d6ae4b6364b596bd4481eb179a87a9accba6a3410d27af5919ad1a4ba642665b0ce6b91844c6c4d512cb5089b09acf6427ac6d2ebd538972329c819d7f5fa8a945fa324f5e2234afa243a87f46acc974d65af502d8d7235397e19c494b67ac6c9b4baf562ff))))
(br 99
(br 88
(k 8 14 0x8caf50d41448c23df216dfe975e83fb24ff0a125e3e8cbe5ea23cff09391d7c2cd1a3fd5f4b9fc37a472716b7c8469ee4626a93dad23123b5d7d2f1f82cb423677b261a1fcef25a8dab43fe360f66f24659bfc3da371f96a360a910539be0a29d922be0ad3dd451b4ac145451b4a80db2d45ea29556b24fe1f464942ad8c836853e466756c15de1931748c5191e53d1f0fa4a91f373dc148ba4653ca79df4957c6d8299c8ba2245c3191f4f24629f35b5c7c4a8de8f91f5f82cb482a2e445170fe53c169e8fc6d1b150ff5e8ad1fe91af542232ff1354957a86a2b234683d9b4244dead06d47d2ebd12e0f65559895bbcda11f373bc9b88f95d7e2a2d67b12b4b52eff12b4b4f7238fa360b0910910993a56971093dacc14f513da5a33c8e7a10b1111a4a5513f92912933c8ddf055682354e1ed0747c5c8cbfdeaf1)
(br 83
(k 8 13 0x45496a2a8492378cf44a51a7888a8a19e96c970f19ea360afd050be5fa1faa1828a0bfcf51660f7233fd32948ff48e3f0546853523848ef5465a4c5fa94898bf4ef8ac152ad112945447e9a46e52344fd0cef10ce8dc562ef54689112d3c81fc7b8fcb5a305082c7c51c5ea2f511a4dc552ac91ea8a9090b688c564642515214910953690a4251b489bc8f91123ea5bfe627c88fa6e7b27a9b1de4b63e5b919e60a3fc20426d0246bfdeb29444948779ec94a6e470578849cef1a29b4a4f53ccb413723829177abc4fd11a4091b11746d44c2103353f4db1564ab44289ec944f6223885b1ecf32d42646123428da8d26e234933686d2d83696e461adf223e934444f5de8fc8cf679828449e4339b41b6471b5088490525b23a783f8f9ec8292d4169e8f85b7fc6c8f91b7fa6d2ebd)
(k 7 11 0x4a9dec90f2368fe1b4469e5ded503ca360a4143ca35fab912d11e359e53e3bc6d20efd50af40f72d07b46c260a263057e81acf29f126a15e86ac24a108596b255b1f0ef6a88da344452a7f648ef3f488850a4e0a8d5c937464ef22e1864688a342628d86da8c7d462148d9b53ec9048c8d054451a46c68d4436a5a0db518da7c9b649fd5b150a16a89b2364da857b01)))
(br 81
(k 8 12 0xf323779fe94a9c7786d84ac46886d5883fc6d0186a942965226a4d92d46ca59245c8b9fc4b94aff58bd48caa27786d968ef2334b4588d465ea252f508f53ea214fa8c8ddf05538529df111fe94bd436923425df0558ab4116a52b4fe2942252745ab53e5f856d352311a3ca95de089a6c5c4251b2311a48c4d9123fc5e9aa580b54469f223e8aa4e0a3c4bf4a478a945392e5fbe4254a58f94e126852962b055c85fcd47897f291e2a51319494a5fbfc479fe0915ca4d7ef914e1f22e5171f1171549c155a1a240ab45290ab920a25ab97c882ae62a17ea50daad94a4c8a84a5ea6d25dfe103153e55aa722a13e3fd2c3ca36bf52c0592fd)
(k 7 11 0x8b8386d23566d50da7a9a222c46cadaa7ea9411ab311b3fa95ab0108d82846c15a224a7aa35921b51b26c94a1a82b454aa71368884d9b4368fe27e1ec9b27ea796dfe6d539268d828434fe850fe24c7f8291b7fa35eab1)))))))
(br 120
(br 127
(br 93
(k 8 13 0x4ae3a88aa447666226fd08b5cc754288bbc52895aa432b4499bbd2631c639361b56ed1113147373aaa41867e4a62628a8929666ef5084a5dea514aa17e88da469492349b4488a26ef82ab4415de3f491c158e5493d26ac724a20b3f95bbca988ad46393d26c895482326f56b44c7266958834c844d8e95a2491a57073aaa52631c9e91b4ad12a941622d505b9fb295687eca56a27f1103ab066a1129b2c67f1d04cd4d3f8e84ccfe7b230d54fc41cd4ea559474fd350fa4d4fd2d5073d4cc6c1bc929fd3613d3f4eb1b41d1641d262371d44488cdd132b548b52b6ad0ad88856d12a98eccd8e2364d9faa1182a923a2a64627b358da6446c4ccea9e9131d54b55a2f5)
(br 128
(k 6 8 0x77935a5a36c11173bd468d94b1833346e3aa520a46e7a46d96b512145c91bbd46143172ce361334da858ed5)
(br 88
(k 8 14 0x26646c60ccd46f511a5684d5493fc6c4b53f27e9a87fa4c6d1af54bacc11d99c8cc151bbc8d893446661571127ecb5a93f13f2ad178888bb044d92f3f8eccc2966a4649fc949f94b35468971fc0fa4690b25b493591cce3a1568bcce5a1665a907519342d9333f9ec6deaa913f0db2d9e94b8992d4fc50ca6562848512377c155a2ad6a0faa920e8d10752433c5d1aab0a98e88da480f65559a349792cadeac7)
(k 8 12 0x24a4d4b3344c782b0427cd160a947e8fd3bc46a327ed2d46ad1ea6aa528986abbd462973d13da5b44ad03dcfe0ad544d8e1aab308d3f5ead11fa7a89fa42756aaa4609a3298d80ea855498ead08d1d67e6888510b1b5991d778c12962efd1a24b5de1dea315ac73584fc6363cb48bc453611d5093d88a5aa98db54608d53056626a7e93546c6c8eb05a22cd3f44451c5c4688bb548bcd4ea4f49a9d5331b5493128c26d5a1d43aa6d5226d831d1571163bd666a7))))
(br 119
(br 93
(k 7 12 0x4552d0a152bf5112225a911222a5948a10671b6be9baae9327eb186d50c4455c24479afd24ee13736ab622a51224588922e223f4459746d1f542b58ac14a6a7e116758a94a27ea512f86ad622126968a124e2b4d1224996c989314492f8aad44492f25f15a6a960b13)
(br 99
(k 7 10 0x3b93b5ac348a842a12b112b84c555b1d13b8694e21e2a4556b1116227e60ac44455a4991110ea124d6315958c12b42d4de2e927158985191eb11015a9622966713715569fc58a4c4f5724fd2d6881e46d9fc444f5512da155aa791c1415a9ec8d4e22695a862a2844991d50c8e02d5)
(br 81
(k 8 14 0x8ac75110fe49c148ea2347024e9b1512624d5a16aa124d124b496a24d13582d66a89126ad2dd6c2b4b5354b69b14a3f542454d596d2e2f330849823065305588abc7449a3afd15b110cb55d6a52a2214a43589494b5113588d10a4b15b112969ba94fe55c23d7c286af3749c162b2b1aa05b99c35114750558860cac5b2ac2dc9c52d2e520931274d959294b69693c162b130a58a888996b5294a599667305624b4cb0b9969967f0671fe9265ac415a6896e5a11ad150a9c27e5244468cb62a17260c54b165c9e0a196c1126a510d529421fc60c9d96b5126508b565b560323)
(k 8 12 0x2b4d51fa29e0ac10cb80ad48a88acad3b32e3a889aa21a4edfb1725a295019d848d1a9f65c158204db04cb91c3426cc19dc144ae2e829056590988c54136c19d93b0752660b2365c056a12696a7665c7413b52b049dad458b2e1b2322a5454a6a85889b52c34fd4256a13b2dab4a515a5a90d52a6d8317999fc16b1144c88865ad60a29aad3f4b58bc9c3f63a16a50cd4b729452a4e2f338a8224a55a8a54d50560cec09abf49dc358317528a52856a6acce028b))))
(br 131
(br 93
(k 7 11 0xa91527a92f1633f86a94528a98a8a97aab44bc1b45d8acfd52152f56392f27f2b2c6a8c8c3b8996387126c20d32a92de7e13526a65173386ad45b91b48ea22467ead4ad6384fd6ead68c1424ebe294ad9784d67688ad4ad63823c935bab5a209da0cab9fc44524ee4f4899de5a48c268da83112ab88cbd52d5)
(br 88
(k 7 11 0x28c5a91b11e16aab26e23334b88d9334d846c5d028f51c342352eb3019e67118688dc349da2e958979f92712f3f86c456a28c95947117aaa442895a7655c462a4441573388c356a11e56c9c559113592b11f3b49a360a0fb3322a28e5a4fc47a7f49958ab1571799a349a92612f9da568d88aa5eac7)
(k 8 13 0xfa8b256b36a89f52a5c235a220ac129493ab53e2947eab57ea320a7a9aac7055a5ca368888c9c52add16156d56381bd1711548a331ca3c6c529aa2a6233309aa52c74696e35499a7f1154d6cbe14a6a96b3f16a6ab1c5a86aaa4b58ba0b1b0c95a94a27a46ad62225c3797e8b31dab334182a67e94a2c2a4ab97b1c599a305898105899729f2fe4e8b06acbe664450595a5c2af2b4ed3e4ed2b5fa8c46a221134ed728d8289daa5aac749c548d8a514b1b31dfa097cec52c6ca17ec5d6a48c96a772745c46d6ab331e0a1428b24259a5c5a8ab2469b50b1dab01)))
(br 93
(k 7 11 0xde50adcfd093548932de1aa509fadc2a46d9fd454a13f5b96f1321fcb72254b3fa8c356b110779f8294ef3f5b84cab456bf58e1267f27eb768c1426488ab519638414fe24d6ead6892d25b2f44552d5)
(k 8 13 0x852955b0d14afd0852955b110d17ec74444cb3f94663b545981fe96a346c13e37a34ad96c9da24bc11b2d2b5a32763ca4222b528c889524464ec7236294b58b825c8632cb73f16b1b889fc3f96e3256a27e608b67f52828e76a92de3a2144b94d44ad425e7e8da96233386893b1e0ab114b4696e5198e12e5198e45c8432cff2b18f2f081234a5214cb3fcfe3a156a928cc7049a2d522a58f2f6a852d26a312d32cff271163fbf48da4e25c9196e529fe7eb306095b2f2473f46a4e4bdfac714a56897a4dfa5b82eab4a48a39da94fed182c542c452ca386b060a0a98ec84939338e8c12968b13352cee49a8dfb1709f5188d9fc60a2ca311760d24ee22f3349d270d5290d01fd4a777ec5c49e2e1dd8e07f93b2e1b055a87f07f3b9128b0772862ea331dab01)))))
(br 126
(br 127
(br 93
(br 90
(k 8 16 0x2e4c723e96a5447ca145c4c4c834caca91db219686383bcc74ac8ba6d2cbe9918e4ac163e46deb31050bb453529969ea999084b656ed4a8b928499050d4533130999a8ed25a99909eb1b63a5c908f523f0520a1ecab76cb65620c8da56ed549294d49083ac352196ccc90c4c9e899415732b458a1254b926a214a1a0c6c20d331363c1c47cf5232a5a26a12e6422831b47cf554826c831fea245c7ca177a944d9294c4614c8479170707fa5906a53888313333916a5069418a9a568f3aa5d42bd)
(k 8 14 0x21445a9642a13d489a364adead1095a54a9226c78384ca14ad0ea5ccadf205363f2b4abe4549074ad2a75608479164cca3c6d07072561b47347892a266545b057a095be5328512934a541f253656754ab0448489a0e8313632a0e8da26486567550af52e0634adf28514d959134ae0e950348ea95132c78384890b337cab441d2a5484793341c1d42bd55cb45e84b4673a90af90bd33a9452b05429282854b5114268bb44b5da29485a8af6260c1b2a94c72a476b44558a54184cbd52ebd8dc6456982638c15e8c1545a2284488a531c25cfa3da5542b9142bd1564b8a5d3542d114a4a97a58c5e9294ad2d42c1958c131c428c150b4460af63705))
(br 118
(br 99
(k 6 8 0xa920a47d56ad0a282ae42151f568975cb244c63eb516a41d564852ebd1053f828cc44c56b190952b5a3058f8b92a65a156214a941c1c4092d90a5d7b1b)
(k 8 13 0x119232a59192972d89a5c474aba08bd96ccc16652cccea42852af6322f65b1b2262429aa564b4bd1fe7f134b896acc9ea569725a9aa424b4bd9592b3f85492f2d45c4c4b52e26290d2c4d60e4bcb5171f9982bd2c38a5c8392152847d07214ba7c1fe628391f4b5214ba54244a139841a14fe2849aa432d4bacc9aa428c852d5caba08acace5aa92622856615319094a6257458ff4b52830a852ebd8dad410a508d6ab16a1ad56cb898cb196b510a548cb218649528535aac5ca923fa5e560cb8c8952e4215f2c98e8b504ac157222d6b31192f98fcac4b9564d53182890aad5a10af9649471fc98a431f5ac4e962549724296aacbf0ef2a65a12f2d90931256972434b8fad410aad7cb26662d4971964c63eab06d2969641d563252e9f1922968b25a955ac8496a964b90755aa636a3))
(k 8 11 0x142bd2952925aa90b9306564c450be425e0ab9105468f9415424bb063ea317a3e4a5b049750a32284a5ae44684acad42c182846ae44ba0abd94b1c1ea8b256736091d2f4f954845966c12a420f2b50af52e5fccc25c55882cc4c1a5b1e26136972ac3092e51b2666262192f52f4c24c45cacd0a4a5051058fb443d51ac91eabd4bb1c8f91f3787317a63d2d4252d92254a50752565abd4bb0425d7a8caa636a7)))
(br 137
(br 118
(br 90
(k 7 13 0x54a2c4a99696a3e5ea5cbb13e1fd6613e529fc975e994af84bd04246c2416622ed09a0945214a93e10a50a2cbb778bb1093aa5d7a8f13347d1627cef5189126a909c52e1c55212a712a4d612a5482fcfddea30bd51e7e23ca0a6b3f99a3e97308214e29511ebd2a48a94aef5daac50aa213e6932cb323e294eeef988711de59cec45c7ccb0d25da866a3bcb312e59cd44b9662ee0e9512f598bb83aa65ab9)
(k 8 11 0x5b4143e67e8f9de204614faac4ed058d91f23e9513f25b1f30a8556d10ab25d2a0e248a7cafa9219542ef82ae4568cb214206960f31f4fd56ad7c8ab23655c7da20ab3091f3cab53ec912e0ba955c88b27e97a7625d7b1b8c91f0ce4fcfc13f3f9697a8fa5c3bd1fa5a7ea313e8fc6d56a90a52a57a2e4bd4b88f46c29a955c97b2d508bd344294a177ae60a15a5ea3c849169680c2bd344f72db792d10a8babbbd56bb))
(k 8 14 0x970d14b98f1d05cbe54663b24568f91f34b5185ebe497142c163c1446e3241482c6c3a9f282a5d822331d3e445cf956b2505518609a31d3244c4c13255a12e8d0b64ba15a30563a9c6088d2158e1828f2ac56b1c23c852a286956ad518ad63b25f23243c92250ae4d1045cc572b504fa567ca4c3bcf98fa76659fd722769a9fe36c1182344c10ce3ea854e2e427d1ac149b1e0b1508daad5226a9714ac960883cb407597a5e5abd6383fa4e638c10ab23cea3fa9696b51275a92708f52d2d4663b262f010569a23a8c74d57aa110a9a8ea2a6614d57aab96a322aeef055ab4bdaf8bd14a45982a12a2ab77c65f21a220ea13458f2f29a558f963bbc31c2858ed1978d116a2da84c177c5422d725e8910a1304a53b95ab977822cbaab688b52b44be6aa1142d163c7e0abb))
(br 119
(br 149
(k 8 12 0x23282a8cc71465596a14ac114a49a8cc782c548c956232a507f22d73155a8d108f4a632a11422848f6893128573050a5c5572b50d64268e0ef5f51e3e16a611422d596431ac2a4951de8e4650543c7e7eab51856c14c92d40c2ad324bd3d8a98aaad8eed15a182b9528455da23c5ed1460ca5f31918e454a55c9823e4c10a49f4855cc56c60a51f62a76ae4c1a6c15424645cc545282e6c6a18ac156a0b598c6450c5484a5b1d0b52f6622442eac6a18a845a849152c1455c52d8e0a153578c8ed96be556bb)
(k 7 11 0xeda5a0aa345c64a2e32652828b576c9c4f5013b464a0a80b041fd4a609dab59390520b290f98c8c93045c9429382c7c2f4ad2a4b58c898c163eed638948f9295db192d44a5f252983050428a8c354af98c82dec68b16f558b563d445cb060b1f5dcec769f28b87cab4a523a435f276aa423ea17caec142bd17650a95f2c18c8a5a9486a2ea7648a097a6489aab34b5054b011155cbb56b33))
(br 93
(k 7 12 0x12a639a24aca931cea31c36a3d7a2e4d12f52e2e4a934425af5572d4640bd47c6d6a256952f450956d12d65a236d18cbb427699a3d1f21a2157299a5c999338faae5a15641cee32f905c9571f7c8832ada22d4b93448fa6a47cbd49a858e16b5f4bc16a4b9829594849a858e4b55621cab0c12ea5d731f9585e98e1dc9768c7e3705)
(br 118
(k 8 13 0x21656bf204b91414591f9d85666b1f46666ab13e4ecbd47e32156d11595593f3596c6c47c8aa3f3b459292e425c8b5ccae4e11f55aa48cacc4791f55af6664b4b0a6296c7c969164b92d9aa7cb3276968ab2952d4ee82a910a5488f33884a84614baf636b5084a84858ea3e1928293e8f97f5311f82ae64e4a4b923c469425a9291925aae4b60ef394548c96aa92145ac7d573f9d87c9a31913555a331f1562ada2bf9991f12d193358fa7c8fa5aa912d12d4ac7d56d18da8c5e8bd559415a8bd34447c46a4e62b98282d6c71f4744b926b9648a90a35c8d10b67956c142f4a99fa3eab09b23c50481344d68fa155ac90611c4a935a3eb59d92d15c2ac839da5a12ad182c7e36c7)
(k 7 12 0xf9464c9415154a53b2326492913e5295a4aae60a464c9173059db048c9925f9f23e4971f319325833305cc7d2964827d731f828c922ad12e57e173050b94fb267612ef9324bf99a8c25e3a7ca3264860942bd14260ae60a08d82ae450af4c99485c983058a8a932493c14829055c9050c2a15e993290b911ac182993159db1c4b454af63615214abd5ad04c71925fc6e2f01))))))
(br 99
(br 141
(br 127
(br 118
(k 8 13 0x5a9d43b92199976ab16b0515a589522a4972864bca4a1a6aab24294d2d6a64838ad45acd60a2d5310a92d4e241c1e331f04ba454e215564d5055c93513542aad6226b292ac20c9555a143fa322aa712c66a9712a4daed6a09ab12ed532d15a26aab588558b196a159241d195489726290aac90ca4162831c495a8c156af510a2255216285828790969c60e44a144d90120d12a95582a4da9f123389210c2909c43ac05129b0fe22536955a8b1136204b19aa325496cf50a991a5a204698cc852ebd)
(br 93
(k 8 11 0x96af468c140cf235ea844c9aa2860a3d4a5a467113d4069619e47215ead424b235e8f5558bd090a6d7b2d3d56aa9162222994a65a4b5ea3441ea6d4dad60a12d4cc144163e88a5ab56a894a62f512f0524298cb412154cf50625a7148537235ed444b57a09b27a83a0e46bd508418a996af5562728515a918290524682a851f20b1125691838d5e0f2d12e91850a5c298c226a2642224e2bd5acd4143051627d1624d5332d5a81c52eb507d8f9214c65a996a8d524683c1498bd55a13213d33ad47921506891164f507070c67a89e9a46390a5d7b19)
(k 8 13 0xc91214ba644852f291564b9521c498ad225ca94d529b6c865abd0711525ea0e32d52429482a57a838c92996bd4264c90ff05099242752427f4b9532d5a83f888d7536b56a8264975a9fc6084b6aa94d2c90a5d6a9b1259184b9fc8996aa57b0110a34468a348890a8fab60a4244163e9689750a4496890cb6328291950a144f6321431796aa5aa34482956ad3244d60ac12a5ea232890f23093d428831428096d53230549bd42c11092a4c12d89b2a53506f1a463bbcb519909ea975ea9c304854685452a7f12d5392d3fa3e8d82882a32853044491aab084a6a82a5a7f464b6975e846a6aab0a3648bd4bb05ea06f1dd2a710ee8d0a1a027f9e8f546895574464b64a4e335968831fc3f96c254fef55ea5d6a08fc4d572d2325585b4baf42f63226a4753599a8eab96bd552b1)))
(k 8 17 0x86ad4182a98eaf444b5412e60a9e5e26b2f1113fcfd76183278093504896b35b09a2972b2648b19ab063e2344fe5f271429dc640b1adcbe5a544accfe7607f5adae3f358ac148e84a53f2d6a82aeb71d45d9220ab509f50b5448e3a96a0abd8082a5564bcfc9691d64a0a91a668f5880911c50ac92e424e719aad4b105b4faa65a2529acb4569625ac15ea247094b4504e2b5097a0a46a95ed6c16648d2e559be9e9fccdda0ed8c8f582cfc82a468f5d9194b412b0940552648469361dd52ab0e21847541a7c4fa5d6a4a535968a92d44d4d525d525a9c45486aaa4b5a9a0e32ed25a1376b4d576244850b59aa0c975892d4544d93e27d2eb576c163f07))
(br 132
(br 137
(k 7 9 0x86855c066abd055ac4bb5a92d25abb5ec445a956132b52ad760995ead602d51374fd2305191cbd7a15a6125c4c4c2ef2d7271debb8f848942b50da23cfe3446d25f2d77a54489162ac6f7786f3f8b150ab44898226a9196d625092b1728b49a362b05)
(br 145
(k 8 15 0x939531d137355e8bd6ac04588b156855aa57a4356a1125e886a256a9712b4cd5649aa5ab1f080cbd1f5e8524ea80aa32f0a9a4a1b1f6aaec588bb5a8b547c47d6a9b16a2a496ad65ebba68a9176b509b54c7cea0f254c7d562d51916a9b16a184eaa95ebb42d4ad5897a2f5364ac5a8a1ac51aab0346928d82886ac56a2d5aa2ac9b5ea5c5a89b1e57a2b4b52f5ab391aa354bd4d8b52f556a98f82829996ad4d51124daf60212eb51d456c14163054689f5a92f2b0f25aa6c1dd1a5691f5aaac4daf4498933a97a095288ea794d8bd0eb1f55aa5da13705172ed12d4c952d50ab8f942ad21a2a49b9690550ad4539063f89928429c83a9a255220c7f0ea2d512674daf576ff)
(br 149
(k 8 12 0xd52c46aaec235ea47c4fd1f4aac4e2ed1115897647cf523e7511f389eaab2f5dab523a26a9712a38aadda1415487ad056a5c96238bb6be47c8ad7e2f2d1195e9aa8281834396a55122ac4b51955ab45592e8caf42735f2c71f46c1417a734a87b21a714bad56220aad3544163e26b2d8889750ad49292a82a32bd5d8b112ab94641d63eb5292ab4148caf5daff162176ab28512157118a84d576a10e65883da5576ab5e8bd044af5762ae2b115a85e92624ca38fac43daec5895a244955a8b9304b1468932c4b52b42c5268d50c560a454ad115568912548d58c148a858a3c9b8289b3a9310ee88c550e26d7ab512a56845512ad2d4ee0f6950e6895eaaddaef)
(k 8 13 0x2ac2ed2e55cb44b5765e927190b54650617d571711a2ed5a2257a2edaa2c41e4895eaed6a2acb11214d56a1e57abb96c4453535097389524d84dc7cea2a49b5ed056a8c80713aaa6828cc7d56ed04c9625da855a176a15e826e3eb576bbc76876a1a8d166449773556826cab449630d12e1d53622556ed222bb5a8970ea50811a715a9d43a91290af52e9b15a5a97a5566a1214d51226a7158ad4bd4b827e7758ad419ceaed11a44af552ab054942bd25e33ad5122d4bd4d52e0ea50aa53583aee5aff))))
(br 138
(br 119
(k 8 11 0x25b131522ad232316a234b50919faae46ed0b56ac046a8bb44d232260ea9b91b5542085588a16a853cfd2d08895e7e9156c8d56f9043a455a5c844516915a82addb3f589820ba22c912155a4bc3a8da8f19d6abb1aa93509590c13465b4d26b3f11647d836b17641956284b149cbe26544f90eab50a756b4488922b90769ecaba891108d3d9471f9fac45a8a319d6226d26234ab53a840eb2d4a8a15687f46b064705)
(br 131
(k 8 13 0x18249a3455ac45c952608ab3d5621eab146c7411a54ccd6b1116a222b54885f20c2ae6b1324d4217c83157132ec9da4d1154b5499846ac48ea229993f9daa55615333136444b154ced6aed11e25b5b44d12156896a851cedda0de1bebf2b1da24cab3b9395b2be3595f2bf512a9832b14624c49d7cce1271128491146b19686b1265b60ced1a1da498ea950b51da910eec14a9073b07596ccd36c925e27f2f89849a8464ad4a99d8519562c49faa5073b76c64284a6d7d2a182954d82cd8293166b14683050a2cd222e516ad1424f8b128459962952ac9c768839ac645a9422559260a6c28d620ceb1106378b6c149a367612d97a7f27277190b113ec149a362705)
(k 7 11 0x35449d1964829e7e7d5091924e4fcbb54855cfcb12ee32a11191bc9faac8ecdd0a2a2892ab255af91a25a95a11eb1304d113f47cfeb527e1bcfead9a82856a7d0fead8c8b51625a9426d16a4fc8b509f4ad0b9aed5b9788b0ba5ad752bb5cb64e2b44d522b92848fa5e4bcce23e97cd65a2d5239fac43f9261169d9fd1f25e939ab051b05)))
(br 131
(k 7 10 0x2a556bd1fe88992b50f5888b564cac7a9aa25c95a857a9313226d9226aa913554cb496ad57a1239e97ab56ac046a8d5548a12445e9aa7126c5e8d555aa65a8c83c87f99c5f54af42ad52d5919110a926c4b883548834dcb666ff04d99d7a2f441aa4524ea9b6a93350ca90ba97894d5dfe9b96c8d6abb)
(k 8 13 0x14255a321d64abd0a14657a56b543052d5e96a1ddab011da1db3b15b136a891b54b580888a4648dda1da53c8daaab2466a9232acb376982c91aa8891f0ce59cec3383aa6d1f2376ad61aef0b92f576152bd4d844a6c5697abb5084dab44daf47697aa955829daa2b48576a6c6a9da56bbd9226cab1aa9a94296860a6d7b010754d956ed0968cebd445124b44b5372f4baed6a3245e9aa4056b4b20253aac56854af4d5156ad968bd8c8bd0bd2665a89232975aaee26064a54bd3d42acf6b544c7c4b8a9558bd8c87b5aaec558ef6496a2acb549632ed9586495a28425cf60ea974dcf5aa4bd7aa719226c96a6aa95e9aa1564a536bd5ac045681fc9b4ccb56a25c96ad5aa4d4a926d191372f1564d5422849b5a99d7abb08564855a155a144969d4ab5496a2a4b509329cbb4296b195ebb646ff)))))
(br 96
(br 141
(br 127
(k 8 13 0x2850132450992ad1624a4b196ad423a973254e4b535295760fe5ac5d62f510112aa707137aec809624cc9f2029b3fad42d84dc05664d44a8c634a6c3aaa64297968469fc3d6669709b4a52ea707f469214b84ba9c5a9fe5a26e4b0113526a9b50aee4625a7aa4a9712ea8aec659623f94e5d92e7a8979ac7c1f6ba9294b2ec9796ca632bd0975e8d12f54e0da95464539163f8f54baf453b4437858a347aaf52f358f856b441be321b5360a736d44febd5d93925a1fe7225c7fa1af60305)
(k 7 13 0x3248697a4be5223b2b02b25d3fa7d2f96cd45694ad18a89709f4be4f0d808468ff592942b6a30d2b252b440fe8b0fe9f9b88d4b845d843faf49f41cd63f0502a4df2d5ea0a2d48a9eac912e2b4f564c752313e6892d4a84baf60204daf4ad37a2ca321a6893e0de495ea5e3f0544854a0c47c8ca3096bd447a5abd8e8b31ea2a30d8fa548faf60a975881628323ea5869a247c8f5ec157707))
(br 138
(k 8 12 0x10d47419477648752843fc64c9528bb146c956be42b64e0ee7f2944d4b79bcb41f323294fead095a544f91651cd66e8d328ad2345bc7451a7c56be51e04fd7e4e2556f2b09f3f89f56cd4f95cc149984b91aa38ea322b50d6489aa7e8b13f9497223517345473b093519166888f8988b23e9708f49a8d2a08d4fc9d732b0b9af92e2b5a2bb82c1c1fe1a5085cb2c58c2452847e469b32d630d5a8cb12956a85f22dc7f44c5a853c8ce64b491b2cff27053cb51fafa8c5289ba849b9bc5c8b71356aee0aef)
(k 7 13 0x2b42ee46bd045ccd7a1630d0fe99af51a2f5422f50126e26ca3296b786ac56b1716223e498b145e5b3346933176a15684b602485231124593677a6b335da843463e8091948d760a149537232565d895195372d99a5d7a12ebd04d5164dccd7b0125a4cd1f32e1a13695a5d7ab15abfc23cbb958bd15ab90a72ecb739972ef1a23bd2b518bd25a5e8deef5dbfe3f05)))
(br 93
(br 132
(br 119
(k 8 12 0x4492d999374462a0a2a267e8ac7556ad099c7499bfd420f64451d44d1556bd17a2f54d26f155085c97b3112a5ecb456955515655097a2c4bd98885146a14462b2b55bb4256ed1da4548ac74ed95ae44563ad14a828b1f446b6890a124e6f1529a8a8b7aad1313568ab1ec4fe3a3f8ab89a257b0525a88896a649582895a544f6228f5e8bd28c95a55da25a56a44b115aa1136588952c255a465a14d89a568f2e53750bb49b94955c462a26aa6cb495af48fa5a2aca144d7b0513256869264ab969372ad135ec4512b5)
(br 127
(k 8 11 0x41cb111d68c141572b4a8955c899cb442c8d52ed07568851a2448cbeed549114b496c65560be8d9238fb460aad1524648b254d14b82455ad182b5426b3396a226a8a17691f86820ab74d6572d12d95bb42c63f0d4a8264d51334d86c7c8393141e561bc75156b1256ed12b8fa029991cb44fd351572b96c4552b511256d07508a95589b4649b9fd214b84a942972b64aa25075a8a908954822537214ae96b504b912a120e2550144ad5361365593541c1c5a94216a5f405168954cb66627b350fe0ff5127b3544c144ba0e4d53d29d2590c66361ab2128a768a720ea2550ed5467e959fc419214b841985421014c99c691d46f5aa6c9095617c3f8de9b5a8932b44191216d026750aa646bd)
(k 8 14 0x7f2dcd50455ab5f3fab5a211e8cad46a91b23ea27f5ec14284ab5a95a2ac1c4eeb58685c9620e30d5a9dc2ad62509272be7f2dd6b2b16aad4a850cfd2f1fc1aab52aca19f97c2c56a0ef3f558ab50c55524642b4b1828655a84aac4b54b9fc97aa57aed1ea568957688b0e2956a97a2f44abb45e93f4ce228fb5552434bd1522acd55ec442e50e55a1a4bd5226ca95ebb56a2acbd095a5455aa56a26c54aad7b111724d5560ea4fd5f1d56ab916aab548ab5ebb4344458612fcd417e66a955897a1a8b0ba5b8ee76a22a9222bd5ab565a13347d525a95a26b335eb5486858942b55ebb6323552b172568ab6a82adaa775ac347685cbb56a2d4ab6a8d54363ea915a2adaad11562a4b5868972a44b96a9b6a91909b6aad5338f87716b272029b47af64707)))
(br 119
(k 8 13 0xed0ad12b5ccb5f2a1096ae5da4b55a3e626ab14296a22b51373c84996f37488ab4a42466a36d14318919a8a3444db37508915144dd464dd2924e88a3d4255a541e68a558850d2889e4919bab5a20daa1122ab588a10ed50873889e41d4a176a45722449ba843a9623791112a36a866e8f0a51be221f447bb542b922223cb124692ab5a853562142455aa3c28cb59f8b11dad1abaac2b4ed488524ee7d16aed50ae62705)
(k 8 11 0x16ad53b41dc54916a1afa3e2e47695aab152a19f8429435f1566acfc116a1afa7ead8cbe41fe4e2d4a12c56e57c6ac7c5c9ab3f7c88516ea12365585746cfe1e5295ba5494a3655850cdd6ead355a3050ab5896a6a8b186836ac476a363b652a12ada209f9d572ed0b97693110f116aad44fe226a89576aad524345590d41aa4d105a92250a0e7e03ba45073b86850a0c6aa7f1368bb6322525cd7c589729727eab02c51e952a8d51568da552f3192923cd55bb460b07)))
(br 118
(br 119
(k 7 11 0x9b850a3c54bfcb9af88555cac15250ae6be55c4c2ad124fc8aa62454a99faac5c81d4ee8955d2e2622b5f22aab15f0ea38d25573f0ff2e60a3fcea08928915224ea7755d2e56a311326f2b3690d44c9c10d23d1259d0447d1c4dbfcfe5043ad34b721c11e89a0d7c2a61a2a4599d5732f14d8f92d3192d47ceaff458435134154c536974708a9d57286d7c2d875033a24eb4da5bfd4733)
(br 127
(k 7 12 0x2432325632c5492a5061b1f91886c7c908e2aacad2f4b0a1152bd32c65a8c1dc8dafa323fa5e5616c7b32e473f0ab59a1a4dc9ba561d5572d14d2b8b33aa864229a09a5112e6320e71a0a2c28cb745c841fc97afcae3e08945aa43a92d45a6c959164d9fd7b330b348491a3250aa6ae0aba08978cc863e0ae3fa543facd961433fc8c4a9374b16225d422859719041cfe9656c7f91aa57b1b)
(br 131
(k 7 11 0x2a4714f97e57e3f2b08ca5aab4b857e5b5b1ad1628f2d14645d7c548a35bd06573f1521d6568690d5ec9c5487aa3f0d4d896a82879590d1525c9aa5061a8725a4791fa0854a1a6f11e5e75458a0a1b1f16638a325045f54cfd5626c22556a911e2a556975eccc2a68e8f9475e8a9284548714661b1f24e26d2e1bc4ba7d52bda085ea7e471b)
(k 8 12 0x55aa447a3e4f95a2cd5224e9f122ad1aaa9358bd434509945051154b54222a98f85f9faac8f44a2c2435752d274f882abf2716250c54436be1c55685296af88955aa67e24f0d246a5abe2429fa2556a98fa8c558a4a3e718695223c659c4a19585591f338c90d2f4ca2ac55a3f0d2a4939272a4ee959338caf56243459a1a5e99419638cce7eab21a5ea3c9092786c7d129712a57e56166cb9a89f236975e89189749e9a25ebecb2f61a32c8b12b32ebe9508958af51e1669f111459118daa5aa0cbaf9444ba7c8f9970d12eb30a49d4ee4ad4d88aa5727f))))
(k 8 13 0x7ac4493a7f05082c45162a4f54145bc34d551c5c6a95244642355051ab338b87f2368b23695a42975e8d52f4970c618c8da097a6acce1aff051a1a992f5fe888a349e0aef1176a8b3045d25227f24e518feef82855c5c4acac44851cdc32c34a8e6e7f95bbe231511f246cb86848e6b2d2464ce3e65c344d6662670d8fa35fe1135948c478fe93cd48f8fe08f9aa24549327f99a36ff5e83fcd44c8ff09b1de97238f9970d1353fcfe11393cd512bd6ac042f60a13f55aa455af60e49c23e4d8fe54c8c4dade1aa317e91c6e2e23c2f51f0d222828b786a8dde132829568b95f4bcb451bbc9f895a8c95a2f3328e2ae673f96aa44fe8e919555066611a51c8d338f93f65c344fc8f4d8ab23c4d91e6727e2251e7f8d90d54cad9339bcac9b84dcccb73f4baf5feb1)))))))))
(br 117
(br 106
(br 91
(br 138
(br 129
(k 8 14 0x1093f8a926c9bc5c28c9d4089354c26be24d3377c8c3bc2e95aa9037bbc7f948ef91a74af9989d1fcf915f3fd244e8ff2311e57831967612b4ff378ba8409d4f8a49e46f57cac5893a2048d56cde122e43fa452311e578ad3fcde2f0501353a7f1264d916af99a4a13b490ff254de2ec91114d9164ed4b48c91a773711145d7d1e1c438ac53e22e771b4b1578458c61e4912c68f2b4dc96abf1125a5893b2377ad4378a1102548db23929294452d13d4ee228b0ae2451636a7436952b111e968911b53abb5a8a5abeadcf44e93d2b43194645a26b6584ad3fcde2f0f)
(br 132
(k 6 9 0x999662ae261dc5aa7e4735088aa6462b4b119651e269d2ce0a2c4a95acac4895227d6a55c341fcaf518969969d2acf1598af116b5222a4bc66609186cb51132e4717)
(br 124
(k 8 11 0x4e9267d1964dcfe4ec5c1f43b95e6f4e8499f43fc5c3b95e6f48c14246528287f24d5e14e91a45960fe22d2626d4e919691750c5393d8bc8e228d09d1169196877c8d0f4989d5784b52fa1c3c2b5265d8ee3348d54c8e22ab0934688b568cd448889968924a45a4d222268b122a495f174eb24468fa2b47d1df3313e930fa99a2e7f29d221e55244d5e4ad3321d052924df031710e55a2ea924a5262e771292ae66292698bacd3aa1)
(k 8 12 0x2970f25a4b56699c5c4999614e9196c8c4e966538a51969d222ad45911297290a932e7b237793116657cdc98cee2ef1037a5eb39991921b0f12f4464250c54cce6af145888aa50d5a82748b78a5b3304ccdef14e8c909da4bc4feb38bc1c1bd3a5786f458910fab15a8a4a2d660f32b13b2317225eab1bd3a8b04653aa18989127646a716b98a860f2a318e562be2632d110a7479234991ad5de019d2d538ff494884087f3bd253b230fa3b9421fd5e142751427d0ee3f9e6921dea49dc48962af3691113aa126295a6eaf40a8c5c962508a4c743b997314eace2f05))))
(br 93
(k 8 13 0x14a40d3a3ed04918cd27653250cb48d11548955ec241dc95902bd282425225890940c0d3a17a9d13b2504095a4ad1e062a2952a29d5ec24f30510f41c4899b0d21e898ad1de4686c252a2b4cd2751314f0f7c81f43bc24f295274a09093c8a0c3ca0c253a895e889a1ef941c23a774a8f5444bd44c2552ab26643d4e41c4e8a79fc3c2bccb4451d11d888ef239fc255212647ab447a742566e11e48cee9d2529587c9499a8e2b54709526d5a4ecfe470914a548891dc92c15234e9be06f111e23e22448e2252a8c8d2242484b2c449079e887a1d5a86c455226c246913b8489dc5194a54c4428d123bca50e48d373f1120ef2943c3c9d93f918489e29d9491113b293693d54a3e064fc8793f91c2425731425129d20e21282c8c37a471144a6d7ab5)
(br 88
(k 8 12 0x849170b689c365a4b50981a448b9de1024abd56624f471673d81a74416068b83dc5d2a207331290e234cb4ff1759a848b90309b4ac5e5a1de4b62f0512d99a0b034eb2424694c0d3a25a465520df294ec0e6641477c3d4e44d231034e9533384853d3488ab44d94729d3e4acb48eaa48e89f96a8c4092aaf1668e8952ce5a4b66627cb31ea9594a762ef10a33e91251c6f252af4d884a1b231429693a849cc4ea7b031234d87353a442be0a84947819f53e4f50d13d47c0c4353d47b2d5209b99c0c1f67b11089369233e8890b27d9ec14998a991c35deb5)
(br 83
(k 8 13 0x91d44e248a22b519a4e8cd8c88ca754212d8ba749fa264b62ecd55be427556af8a92f4788cb54cfe462f448a22f113a5eaac44889479522257ab58bc244344eace0a0739faa47cb34f1152669112456b0d0ef48844af56a3bd3b05918669232d19a5495650bd41ea9d9189196890a75420c29d33556f906128448cb53a13e5ec8d6b058b923204911665e9172846f54bd48b9de17a40c5cef4e8ef246bd5ac1424556508892a4414ab57e46a9a44a1aa62f6469d37be44e92354953445239082a6471177bc61f3d03e65aab1f2a10a177c3c48e5a8689324689cb5df0548896877cb5135589e9eb2144d42f925a50c3c2f67e285de14296bbe268789f2ce4f054e87aa5a89be4309230f1eaab66844af56a45c4fe2ecd12377c149092a275662849377c3de329)
(br 78
(br 153
(k 7 10 0x121afaac66b24a2c6448542648bd2867a131779cc64956cd96c5c15eab90878a54bd23278ace521e3214642ccc2668e61bc952cde32d8bc1c3c44a9dec99086d8c839c8444e42c9253197c84dbc478993210733264223c7f1164dcfde32d142408cd96c662e0db191fc2a51e779cc77a4c9289ec85de9b91c0c59a425ea3a2a4bd08d3fc0e462acb50f238902f14741cd0338857aacc22cc9578cb62f09)
(br 129
(k 8 11 0x10513790b244f67e9bbc44859250849d0790b253e3251644c5f524a4a6f6f21f5b13e1dcbd3d93659d1cdf4128a2f4c9a881ce1e1bc9b91d44e243d220c237bbc5ed4487d75420b291cfd372329ec3de3252a2969379087f46891137216487f29289d1c839ea950be378febd2cd42525254dc26cdf5b137379fc1dcb3298730f53faccdf4778c5cae97a22d49574bd3882c88b1dc635d488a3d2443af5422ba31071a4a2c9f08f458a9a776f51cee59136449b5e2b5)
(k 7 11 0x119485561674148542122a8bd4a08e248cb4908b31ce5aab0c228cb32be42a18bbe42465a544612451a50496c5cf208649984af50865a2d1727665926b312549bbde30f246a88ef16a7748877c4c7ca7e77c8d0f3992b2a2f924aef077a4e1e3be275d3083c88b2ccde50be64e24643d16ef78c143c6421cc934f9170c278a4d2a21e559171324c5ac9ccd5e878a2c3892d30861508a1a4f49789bd6707)))
(k 7 10 0x879427d90841e426112a4b57303579e45788d45bc477a067886d0db33308f943486c14165df0f15650993213e88d21e2ba7d81b2516910f23bd220912564b03308c91f2819e4fa0466be9bbbe06c909bbbe06f12ad16cd))))))
(br 85
(br 119
(br 123
(k 7 12 0x90a5af927b2325b1325a1269194c3448c869239ed0642122a796c4494a22a3a5e91c544742263a612c429e832d429254e89cc74379372554af48d846cdea94b442953238889ea922a64b238a8284b125a89428a1225534148e26c712d7c9538ea460589131d42d062653d2d27a22e5a8524622c90a8a5a23647a44b1a4c8e2a1131b4bc8d8a9436c68328c9295f96c4c8a95228a8510a3e912975ec8e22b5)
(k 8 12 0x5a9230d13b05030c456a48c6c4e96b1715f48c88ad4915c868ad468a757b0f09cc5c24ca7a497b2316a2d662154af9c9398b89fa442157ab529678a764747828852468baa445d238dad61ab10af3092e1730d9090f27b051132e54f2d0a709e9661e935cc352248c1f526c901f67a9364c3de244c24d923457b0f030a9e8a96889b261e26496b1c1cc9753af647054eca411249c445793b1d12e25c774ec8d922f45e9933914f21192346463262f2d25a63891a5ad125b1764a75f20892c672852a2a90a9a096253ae4929214c92d2454ec72460a3a8c8c91aba57637114491148d62b586c7c91a221a2f946c4c60a4165f13093868a7344b596a36524f94ec8d8e45c0f323a7a4c8da464348d10a2347548cb4a60e69156a9d7315))
(br 84
(br 123
(k 8 14 0x8f93589a2a28e1bebf132e651aa7098e8a9c265f370bd47e121471f06fafc4df22f4af15f1b47c8fc2449aa7070a16397a9a889afc4e3a4bca8c94588531bca126cea18e66a841dd9a8330814d8e4356a8326b1344a1c3363a33499d74277338fd461a7108344e3a134a523d7626d7a0e30d28e9dabf3d5cc8623410bd908a344c226bb53334378aea262644d26bd8e8991bdf2277212c73f06f2e67b5388c3c8792188a664c8a8c44a4c564a0eea4c556a0ef1d274b906f4991f3bb1c44936525253baf61323)
(br 93
(k 8 12 0x418eeaf27491a3a88cfc9184ac7c2eabe3ad10f11a323888d14443467a4ec8e1ef5119979114349990d27507198f823e991bea30d25ebd22a9d91820cab512bc41a7486a661ef900ef47a19471f8e88fc744488fa92f1465413ba7444d12bd978449263d4bd4197c5c935435126f13a1f89d979474fd1d519dc5461a8f91c244fe8e20cd19d886c666651c4fe2251ceed14263a15e6315e5e9134ce233f31c27484a568642515899de5f07)
(k 8 13 0x111222b320e8d92384b1c9ea1a3e48d43486a13231a25a8d14263a574b58691b1120e1de125d63888d1486a62f93d49191748e6212f3744e821ea8344e23095ec7c66891a1ef941d723450725f0920eaf63883a12b91f2839230c34184af44257277057984997c9512be0e3c5231d612c78fa4c1be0e878f96688ea43072464853389a1ef90ee3094199c257a22645d1348e2af906f24e330723e47d1d45e322bc388ef1fa09330ef1f91c258e9d10d889112bc93849ea22ef52322762a86a3a5453388c1c4a91241891c348ba469d388f53ac258e07188d148bbd41950626e6526e9197d1344c257ab1)))
(br 140
(br 93
(k 7 9 0x4456a831c4928cd19a992b4c6f90fa5a891a5d5a1f28525e9326a869f284c7d3222771484f92427cc8d3ac70154faf14c83cc344b9f56a1233ca5c91a3c9924d5a2a68491f44df26f1f283a4c7cc8d3ad1)
(k 8 14 0x1152d4869f245c83cd44456b0d3e63ec710564917598cd1848fa467121371638c722ec990933113ac91f91b1c284a0917419863e116a11066199b25f23e487bc425a5795e5e919237cc544feb2649075088ba0d5f330e622af99bc7da29d16a2762e5989d13a4156a78a13710851063ead4f18393384cd42247d5a90b0d6384792eb50c24ba2a99a3e9d23f0968ac41169d116cd7c84961ecd59844d1f7c84549797ace0e9d6884ee0eaf2124cc8383a272f0e2418f93e90d4c9376892f48e131f63a4c2853a23f095a87aacc99be59a4151144c0f9508f9429be9e19b112167f2306f3393d3dc5c1a323848853349d7cc7d8ea7))
(br 77
(k 8 13 0x16278c242f53a16abd588a7a7ebd53c1418f094e85ecfc6399a4256a9f5385253f5ac142d49d5ec2407da8a12bd5ac35621115ab44538714965ec78ac8c5a871638c92f4b31f333266af4e89d0d1888a8c157ab510642666af588bd0b52757a6f0b52449ea16369f53c5c63857b1d2631cbd1665e9bc22f336397aaf4e89f2cc25b094e8975aaf5630711731de229d9a0911c54ecd8682d57a2758f43135968af8bcce0e45d1114f2322248d1158891ad491a75a2bd143a0889274ba498893c62229c86a228927646c78489d2224e51527646c71154eb243b98e45d3a48d4ecd7cc7c088ad438b367f335e91f46c49cbc49a8e47caf9a810a711e56b4188ccd8e16a1c59a5252584af41495ac453e45429d9b118fb1e46f7)
(br 70
(k 8 12 0x84af441d117891744523849098ab1c84888c34bd20e84b463eb51094152363847e46c77c93347c5460a18613471098fa67235e91314796c1d0f1071235ec24bf3320e8487cd4491c257a63c7da29d08b4249108b8a99af95c866c3d66214a8a7487b35095e87d4243ec7caf6390d424849e31341c2758f1f68a4c45c9f2ce1222a917c8f51667abe59a21e9d11f44612b568848df25460a9d2d49e9eacd0c245c4bc8da3095e93f23691a269f067275f27a868c8e131f63a9c888a8ad49144444515489154459af95c849c542d5071121288c8c889f251c9316b1186d444f4893d5074188941e273563844cd466a845a838ad61a24b2384d444292d495358487112e895a93d1238fd453566c457af7)
(br 154
(br 56
(k 8 12 0x21ab512d3c58e0ef0d2f56b1f1e21dcd131d1317264c1e2a334669dc78b1e3e930b931c8fb35f23461223ec77aa9c1860e2bc3eb1e2a11e4bb443eb1cbd5a8af222b521a2e8613eb1e12b1066cfe1a455518488aa5b0d1e3118f8c725ed13e62619a613c44467e31b44bd0956894344d6a77111af91f0ef2d4465ec783aec265f24b52a4252d212b16389145592445215e889c1c3eb1c88c3444af56a5044b6234f222f511130c1d9af7)
(k 8 12 0x969e2c72d42460ec9091638852459231de25ac7c898f183868a9ef9425131e234593078a866d04455f283b243092268cb463bc63e93042cb62a245ea05f97a5c96c56121f44a8fb0711223f073eb1de2b121a53c6897b2f848449e3110309228391c363e095788d196d0c788952434111241cb65f3383aec3e92a242bb33420ecd4192a614c8649f41f5921f495669844aaed220852458e832129512384a2a27d6a7d588f92541f5224cb1c44e12bd27248a2ac921a5ead512f7))
(k 8 13 0x22a8fb441a31f5d8bb13abd07754576d187bd42a323445765982ec7cf528f2d4444565a23e774ec8d8e25a51e3a51d1f9190f4b622bb25ab50af8ea5ab12b2a387aa3f599785d9dcf513e3bc7e469d68c2411258ad454d3f94a757b0502d4c78fcb5a25e88aa5259b44a0a4299a52bd23e8aa52c74e84e96abd13a185155791d4452ed122a9492d88b1d624445aaf4318a3a5220e5e9d254ee18c96a5622d125a8aa5225622c75dc1c44d0f4e913068a449d96c3d76274cd097546472d8f87d334638ee47c7768a762af9)))))))
(br 139
(br 88
(br 90
(k 8 12 0xa8aa4830e254a1c40e663598c1ae067b206848637790954b2c13d81c64f61a27b3bc77a329e9a26341abc8c952464a93984257a8946444612d1418cb438892f4d13da9c38a4e44ca78c90940c649f4a121271212a939844612d12222f55307206275094b63f1911982a0e81cf5069f2324f896c64214a39f66b096893d435520fa42937448859ea3e6321ddea32729386399927456461cc838382be7a6327c41a46bd8289687d57a22d124648d1141af6122671947c3a90665cf6069b)
(k 8 13 0x11509536d444dabc5458e911664d9232d6b363a742bcde22291cf5520919eb2dde13a6f2f45ea6c8abbe0a1473918f090d148e12346a29d052c346d1ea9da893548e12a98ca0c6889ec151527a27ca3a3a332d4285e9ec63841cff6b599bd3aa10256066d378951b622544839eb694466a13e1ed4ef52ce4e26a991069f2a2a72863216641c454d47552f105251b5195f3d8283190ea12bc20d5e2bdea9f20647deaa39689f06d3193e09b9fea26d0db2d81a8c0da634194610736a0d3e4dabe2a1f53d14d4f4c64dc54638891fd3e32c3fa7d2a0de954dcb5223bc444fa96a6c1fd3ec707d4f936af13e1135147cc647d36a378840e32a326c77a06cb1034d9bc41881d463277a7d3ac9))
(br 83
(k 8 15 0x5ea751509909f47aa58e2a5722a5055ea0c5e842cb4a912d59b345182bd966f59c3c334ce19abd4ec8df243c88a1ea91672d043d1b98a23235e90f59b35ea46423d063d9722829d2a57b23848b92445ea7448d8e599731582a34578579733d4b50a488c72f53a18e912e5522a4419664fb1c0e237a0c7354af45e966cd7a8465279ca142f6a29d07d2357227d8f1582a8437a127a9111424f91af56684c91ab327c08d8fc8d5a7b63bc4545524488910e47913413082f4a544937513886f489274b6227885ea0ca312750912b317a4fc8c779365188d1c489598ef27e471582888a3c8c9366f2223449f91888cfd1316596a9ad13dc7c47848d367b68c5612b5)
(br 78
(k 8 14 0x142232a326d92ad136bd17a688c73463228dde344f140d36b50898832848d81b2d5e48caf5e88c8af4dc0c174af4dc54418d1848918c72bebe9b1a31981c7d6a7b20626683a06a12d5055e841a06b52a58e1a31944c2f4c981a6cafa322f4d15aa0d5e0839eb51689cc839ea61142cd119b5c0c3454a41ed6f121e78a0a5f547468b53c54a4dcb520ef1416d71520e528b525a8ca8483bc6d733599bc818659a36b2be3220e66acde2107036488cc0d6a0b365c1493bc4389deb50fec98a8bd054b1d07193c48c9deb510720eb541896c64f951b263e9f)
(br 138
(k 8 12 0xcb26ea1212f108d18d463c4a13258ead1095488f28484aa58e1bd11262a8c7d0323e8311f81b2c3790eef4d841d8c4695337206c91a254a1c5454743bbd46b518e87866a848695166a949ba1e78996a9378c93353e2d4a120acb77acc2a4a515252bc4408de52a841bd0750b35660b62cc59cdd1aad212246446670978aa481a462069f5791b54841d1a669bc2d640cdebe8759a858e13645b1c819a24f51f2f86d1e6923e46895131c0e6ea310750852a6ef90a138c1d9a57d3b26b372069f13b878899b98d46b329e9a88da889111aa1068cf5229b3781c60eb320e83106a34fabd9241441b24286666f08d509ec5284699a6f50acc8284599a7b508a8cdc91d7d92a31f29189108d409e60a3e5050c30764a7d727f)
(k 6 10 0x1e25eaa44351a9e90988884a072d434e2659deb517a1233c50963a0c4660684b2d529f086d459a2a24abe4ef9692d78a122951134496c0c86c256aa3)))))
(br 145
(br 79
(br 123
(k 8 11 0x46a9c5c8cd2a48d5ed045c97b2517a54b4454a5620ca968ad46898e2429724572548a766868a5ca914e3d450a6e4acd5e89b3bc5467aa912908d4b89b42d7e5ad10851ed36bd5ac444ad723e4c719a63a854e2a4c96889b2932b2bea6bbc244718fac22147d58cd47793d4d451bbebe4953d27b35222ef4189d2b45690491136535de214e27da4b456b150b65352629a73568a1c848d29aa95c89b4d4a6aa421442cb6be0e246cb51fa6b456a1eb41444d12d48f8d1928a99584a95a3e9a273a1a5d7b09)
(br 138
(k 7 11 0x10565ac48d894bbca4a1a819fcf2b913a544f95cc9413ac7142b97c8c782a9cd120a222973c4a6a3424c83afa9a82ac4524b64b91aad6381fcda3e95a9715224d228d5cc248da5a1a28326c7d1c612524d13bc77c0d3a29b094154eb5)
(k 8 12 0x10316b0d12d2769e3bc9b5ac14639a250cfe4d8a6ad45aaf5530912d2d61a13a7d147419deb581877996f11064d83ea75deb5828cd3d4f111b5ac344889b5a8bd4ec154f3d0f21e43be06a129d9a09f9de61496a3054e8972448692581b348294266a9d724b481a0a9d0a36583ecf5196383eb2d3af15883e8e22f5370540c1e31981a7417a9b82a9d6b29066af67e335394b5f22d43c96b2d868bd0f12183be82bd3c93a7d0795e8a8af53b25162163191df2d1515ec953a991194ead6063c4514ad106a9308ad8890d534ad46b1c95a1a46ae4689624ead4504889e5525a9311a34d152f5141309a29d46af6131f)))
(br 73
(br 99
(k 8 11 0x49cef05381a741fe221fd1f3be06cd0f9425058caec84909a7a3e77a9c848f149c78a131910d4669f053790915457e7682a1481a1282a751e1f49910d99d7c32e0b4f424fe2062d7275160a9d14229e0b1529a9ea0af177ac4a88f20796594f3b11f4ce2286af4997c829a9e6f47cef0cd156be265de8f81939484496a290c446891b157b8614448d1d4299974f1fc3887726c7e90cbc57d2e46c7c436a23c48da688dafa3e12a9)
(k 8 12 0x68a7440e3ea31de10aa3275a24344ade2a91e2489524ebbd96b119a08f9dd2f09868852a29112a31b35f21e52519a994260605953a445390d4b532509413ca8c2854653b35de3e50324b1510d77a9c27aef53bdcaf8ad2369b0954ae412150a0a84a6d3a1ee7784e9bc7f3be06a10a09430f435dea7668495ef110f777a9c3d62286a1e84b2d52bd1f281899938a09bcaf8bd436a3092655213a9293243612a909793a7784897aa4cd275f281c65061030923241c0c276522044198d32f926a32e4ebd15a274e2275098cb452e2075113b2507f206065ec260a06d2553523f194193703081d36a22570f24292c0d3a23292c0d3211f95c749d84aa41375f1371f8184da74a984b45e2bb))
(br 55
(br 93
(k 8 13 0x639a271084cdd12bd2063dd2d425a24dd7ab10b5638895ea9c658f120665c258e6897a2f55329ec753884a0a4b60686b1c8490638af56a99048ca466a65f220c790ef5181a94689f281884b1c3bb44bd40ce20f582be4388d11f2545a27147907038ca74a78868cb66a9482a75f22227a8b520e12b1265a247c5887f4f29ecb20e064249d0b14ec1482865a248384ad57a9b109435034d9034e8793dc23c9b84c749daf90d1ee1de129b10620e069d20658a3e9a2131d11f8490332ea30d11e41a753213a8309b84ad57aa9)
(k 8 12 0xef086d4552b11ee5490d3bcf758b1c5493a25a849cd622f45a9531565a5c212f7549054e87111f81b2c96a1a8abbc4257a47c68af6069d111689115e91177bdd6a222f70e241c0c81bbc426063bd6a42552cb1054253a3bd52434a3c1441c256abd58a6c5a841cf42a5f284c7d7a1093dda2b5152b91ea2a61a5152d49e0a848b52749b2a6be2529e9ee1ebda98434eaa6a0ab50da669291d499414e6b909ec1444c356a46cf75490f0e30d6690f4153abd7785ebe4a8c145ec247ca128885ac4485829054257a7b0a4d460a2f51584b2c4250d4165a0e2b5889054257a2a296c15096588897b091a2849494f622f741d7c41496c344295311af833af4e621a2760abd3dbbd8ea7))
(br 93
(k 7 12 0x16b3f099788589e3035ac7c23d2e2f50d09bca53d2ac0d6b270f22949d7895f43d1f4b84fd1f2235f84b1c47e6b032f44bb456a7109913a8316a5294e40d3b3d0cd4c93b299f8b113f78ab432d11639a21c606b518e7c89fc0da29d47878a129916a3e4d14e8b53c5094c8fc17c97818f94258f5f8fc6440c5e8ad81d4463cb420751569e53215b032a29509912b5123e88d0d5ac70a70c2ad4baf6127f)
(k 8 12 0x86a06b50d15aa8c1e225cc27f849a2147095c832d36c75ac544d8973bc4252f1f638789b440e3ec711f8491926e06d15a882a129b5ea744258e25d7a23447909454714963e9b222bd11147b1d6af713a5a8990975ec2427b034eb4440da213d7ab54d82127f5cc0cef0b5284978fa1e464be77b45462127f2131f1ee8f63ac45c92a0da4299ab97c9092bef7051d0b5f5361278cfda20c2468cd509fc87d4c1025052530c251a2859a42446937055acfd7a08a9b52e66ae47b868aa30f13da8c153a43d0d66af5de1093c512b517a6593a42a344693f425e27f16aa787896a4ec1488c26be8f1f21a2972d48d8493f78c7c2b4992748da5b0d4b915468389022a2bd30a760a292b178bbd8ea7)))))
(br 79
(br 151
(k 8 13 0x11a2ce4e8cc1c59a86939de64c1415d9392f2d464f183824e714eaf448ae60a9310689854b1cbd848908b511abd84a0d134e8f144c578bd638bd2bcc768c1c31de28cc25271f15a598cb1cc3455e3bcd15aa0c2127cc65a2b34e8c707164b442bc57c9457b4632f91e22a4ad8cc243e4ef5c845ae6ba31e130549c54788f125a44de341097969e2990835792d42841c653a54b44445191a31526b2d41ad60e15e4ea4c18e7d2f50a4653b4128e99136464ef41ad60a47c2a496b450620d36b54142453620ccb54bc45792665a3f1984ac4454ae99b1117a418bd2c4c697a1943455091353452d8a896b4612345351353465b4388a0d6a0b541c44a196b1512d2d6223462a711225abbd92f7)
(br 157
(br 65
(k 7 11 0x86a868cc141a277c456a16aef64bdc888ef868668186baef5ac45927889918ea72d6331f2324644653a66bbe528ac0c8c9e23c4cd17a9d2a532173153dd161ee852329d2a44ebc44293a5984eb24f14655e54c55a20e3294648f91547ce254ac49a86146830a34a988bdd6b07)
(k 8 13 0x324f188a1a22ca782c9c78c7c459193c496a2ac968c1c275a25aacc64a1a7c85ac9e0aa309114ecd88a2a2a49d3351522a548a766a86322449d4560a414589670740de24350740d051ee58c456a252455197ca1a504a714659ad60b271263c4b551c7c1728b0c764b45262d5670705793ac994a2a2e43257315459152c56b0323d7c192f745911464c96896a22c58ad6062e50720a8cc948c89182a9c8c9e24450764b452629cd114e42ad5665b059b45f22d61a29d251725aa8cb38290d1f2a38f919454f13448aace0e24a5ac5477ca6074b))
(br 163
(k 8 14 0x172598f743459c1d035e9bc47d7b092122ce0e4a4b181a6420c935e91b09338c1d66d10d17c8929a2f788866a6446b460e2c4bd26606a108d898598cd41cb60e2c60610e1cc8fa36835eac48da4ef70819c562236a1a0def2d88ad413ad1838234ef89bdc276424c96b0305c9fe424ea2a668b6cb56b07949150a320da2f703fb462a7b89ea5ab558a1c3dd6a1eeb5afa5b298883ec0c4953b130ad68c55f2c90a70ad29d8e5a8779ed627522a2d56253a1e2229ccd16213ad1335665ac1c3354a4e87d3bd622bcb14c96b0394bc41f4b9489513bcb30ef308991415764e6f3886fa8af4488e2b54e8912d49d44c598b531d071b538578f2b929c8992b5cc24939deb58a91340c2546f20e3751172659418994f2708327509a181f4f53796a9d939c44892740d6a9b0b52be5616a9d93bbd6305)
(k 8 13 0x16a78a9e2229e0b1b233031e25ac1c788b1939192d61a2bc9d13a57c4c4b96a6493a1bc4656b1153c6c2827922d26538c92ccbd4e89d29d6b278289d2bc0e2b558cfc4e972275622329d5ac9e06136b50c72bcfaf10bd2351935a7449d194e93549e42162c7345e29383ca433466af442a4ed188893c452e11b1324e630bd938afc4c344e32796c456a1df1d242938b51a32d94866c4c518f62d4c727afc4592f7))))
(br 73
(br 151
(k 8 14 0xef1a250cb4568cd59976578a52b5a31916657b2496992f70cd8ca5a19b197a8cd25c7c9166898e77b25ee2c4af16257b1de311115649158cc4c57c89c9d8e0c6d126abd162c71339aacd2e3448a9354865a4555eb309796a2a4552d5895157b1d921a2bb15126b2d5888ad45525455ec778896a42b322a9690689b1c20e42274ad2c689d362a166972b65ad18cc1c267079a88d454cb1526892ebb0bb4e86d2749723e8d54962c78c82b5a22571154c7754aec5351d29a8d548a946562c778c242ccc78a8bd31d368c8bb13237a4a9d06f5d89d5987d29e44eba6f58b1c1bd76f99384eacc48ae444de2a893ab1142569625cc55df0516620f294f57a132bb7c88aa12b319a256af7baf51a212b315e25a995dbe63224a496a2bb0bb92c545e9214c895c86824ae4af7256a984dea72124b2b7bc25530f)
(br 157
(br 135
(k 7 11 0x40cf908557af4214f157bbc3ba062bd1a3e4cd2ee321fc4e4853c8aeca592af77d3c42848ca442c5572454b92cc8aa52af648b92f48eaa5968b106414f2086d45213c942f98f8ef2a43c8cb77c75ee3e50d40c86c9c3361b19162598aeb255eef94a6417a8d458a95989117aa911a50b35dea7)
(k 8 12 0x32c41d6629cd154b1c59b34638a9335de2ecaf7c8bb2bcd116658bbe0634457b1e0e8318e7c8f73be224a51126f153be0622a93b1e0e32c81b347c88f81a0e2530377b1e32a10d18f85695ed17b91f19af50af7c8af638af68927215def78892d454b30275a315588275a31557b1e0e1729496263894b35667f066ace52ef1454e490a0f5d2332d9489ba2d2509d2b632d18aabe06c9054aec58b1e3e166ef1665d95e19ab32bddf191df118182075f3fa3ebb1525896647a3ec709963935465a2af83bc48a88ab1ea28c88aa348ac660640d0d20686d7c5d84eac58e8f938589224ec9c1849131d5e4652958c0ddf05))
(k 8 13 0x7cc7c59c1c4c9a217b1f7c8b92f6230311f7c9a220f115ea34958b9242992f6062ce0e43507133038fcd431cbd1625697ad12ce1a26488b46072705c97a63bbdf22a4f98983f9df29818f94448f9f288c0d0796a84454688af63c45ee47c93a662bda31544df23444d65a2531557ace0e454a092d68c7c8a82c4de68d7e5a57c443356641cfe8f868ce55f298184e55f1d3e47bc450377b2407f3bd8e5d9661f4993455f030fe578af1fd670794894c0c59895aecc7548b331cff5f25663c7caf3be22f111322a84cac84a5a44c9994c0ebe22a7fa882cd725e896a9c53caab1638b35d8c72cc89a4abd2ed3a6f16644d8e43513819fe4e14648848ca65a2e4f24ec9c8acac162af9c8c77893a8ac4ddf05)))
(br 151
(k 8 12 0x82af4689095e9de3bd3a1a2713bc837bad44e84ba2af71117baf56acb1527ca2a23ea91118aad6122324556b0941454c4d3a3244d8a941a128aad5eec70b53c5191c47aaa47bbbd063bd962f4d117a68a74a9105779a24144bc457ab54dac43bd075a92d68865a5e12133054244665a3462a232d184a5c87aa562b3133839e23442252f114256a1670716252c3cf121214b075997a14396c45a2b538909212d11094b5a2b52b490a7e3446fa8a1231c83b44f996a649d0cb7ca9632083888b38385e9a292cb612b511f32e127cc6468a0ef11325ac153613af94243dd098897a4949934488c24f30f27e2233f8ca1e21e41c45157b843e22ad2f612b503bc263e15ab588bc552bb)
(k 8 13 0x14659cdc599762ec8a962c951c0c0b164a8c1931568acc445e2bb818b383d7c2c58e5d88cc0e0e7ba3c86a0a445ee088bc4b55dace0e2cc4ade24656abb81905177030b52a40eea594c65770720ef741cfc8c96a2a44cc344cbe48885e9528383ad43460ef15d85a864bdda311434132bb8c992f951c7c09d589ee836388dad44156a835390359bbc2357a22d6a1de3bda2b513d7793a4f552bd4183454a1eed188ad47b9625a8f70798a93aad2868cac5a2c951868ac4469522859a5aa9d662949d0813c88ca050699152a708ca044f553113c9191eea941b440eea51a3118c95d0f33d54ad5770f))))))))
(br 124
(br 85
(br 139
(br 138
(k 7 11 0x57a347eab44bcfd4e87ea758ed1056d252613d49bf41cd4e3f4ef49ab522434fd2355211a9357ae44cd2f4e8ad24699a756e4ecaf10a2955f370a651c7c2255e2bd4a56a4c518e69d7eb249b84b56eb328eb62de668f85bab54e4bc8f1372e4a65191ea923e4791f4bc8f2a95b5125e3263efd14f2a854a3e964dadd26cd)
(k 8 14 0x1ea7eab47e8fd428574a6f554af415e530eea37e8857ab245e8f5488ef428854b54b27a57a5ab910ac90c942b1dfa0af29af5523d45328cc71368c94b7e99d9a1de7eaf48c9197e93643d6e47b36529325a242a89fa7796e730b74aa4a615e8bd09b87a4c26e42f566913344a9246cd1060cd3465a93b18fd506261df2d91af4668ef929fac98f8c72464689b1ea71a88f55486f2d655295fabd23a8c9fac90de97b34969fa8699a3354ab799a742b442bf5722a254d3348d36415fa778f520a615baf53a2744291a48d367eab4275367eaf58e10a52cf499aa2f5129a99294f64699a6c4f50a529337ac6423e668fbf49895a4454a4a5eab766a9c09346cb60a7a8ef0c78ccb50a465050d139bd412a614d98e689932d4e829bd47a8f529af552b1))
(br 145
(br 102
(k 8 12 0x524714053b1f0c61bd8e9313a18cc74985293a832e5761c48f26d194d5ee0f54ec7c47cc647d8e9328a9abdcfb410b726c6331d263d4889458cd45760c61d55138aec3891a54a763e44d191118ca5a9ad05ee9913d465ee107195d81fc7c418e227e838c96ebb05f9f84d984716396e9d8688f2746131e2a0b92aabd29aa497a7e63a6c27a7eb780ccc6389aa2a45632c738853eaa5567a7aaf48ab1d1a4fd1f262bd4d8f50f63cab49f83ca5662bd5ba9c4666631e3e47c26c8a9c63ec74987aa344451f3a89d8ab1d4e23e04fa1a549d8a915a89c42a2554c9514555a4ec6576d1)
(k 8 14 0x254688ad0f729ddebd4b87b8ef53af412f2d4154ead6392d115539a2ad2a229d215baf576790637a95a1de3bd622428aa6c96a2aef53ab58e15b2d0c629d1b15096a9e2aef5c925162809ee7d6484b54e9b1014f54e405774312d538978c753cb602494a0a032d8f92512588853b1e032d7bbbd7a8511a23414e8d5c9932d8283eb24d17a846cb44aae452b461a4cc4b576990b75d90563a9cd1031a4d72638a7a1eb73bcc7539a31556a443e9512561a7a88f9774120207e25c552996f5186ccc5d8ef7bc957aa915a3bc49c1486a0aad639054959208fa5d8f0d6889b266b71eeef08fcc4ef9291f68a674b13647e8629dde851a214e8094cd14d8a721ed177a5d7a202bd15a515a31913229c6f5eadd76267453d42a30d99a4abd54824d8e232c799ac48c96e284b726e4ac90c72fc9f47e3231d3677b462a9d))
(br 137
(k 8 15 0x99a2aaf3bc336530f0bd1920614e976b75ec843dc7b8b744ccd7aa98e85ba745eaa61a06f4fd7a64a74bb1336497af713564c7dfa09bab572a717264ccc4d5762669d64b462a2329abdc2669d3dcbb329a2bd116809767bc4426b4126ac94593f1f66d7c908688ef242b75ea744661ecd948a70a92dd7b3f43e021922a4ef5ec750d17a2e5322f682fd14198a5223e6a2154511f118cb35ef531222f552494282bd16ebba8c153a2a254672931014ccd1a2a748ca72bb66846541346a2bb26f1f7e9254cd1f0ee2944fa763214a4eb2512af11949863cde3e2329d57b462b2f)
(br 135
(k 8 14 0x21aa5274274224f24ea5abba18215772d13b29a9af44993a08152ca4f7a9859a7686cd0975e877af50a5493a23e9d16e8ca4cf76689692d808bd33652152bd1528cb35ef530ae8fd0c25ac92f4cda99535ba4e9e7d1ee8a8429530d0b749c55722947a9f47ba2aad22a779155ba759213b4304a6de614eadc475ee1eb438faa57a8b09d2a6a1ab576435721368ca4c5d9271f119a9bdd9a991154b4732de8621496a2aad5c85dbbca1adc2a72d77a148ea0a4693625a9ed0ca57794354d6e9d5e96309b16f3d5ed0c26cb75ed4c50d1a50c718c96eb366a9c5397623ef5488296528fc34f511f4b8ef5dcb53a4651f11fa1966a72ed9a1673b26c22e722565a274cd19a1dd3a719d84ea265f433be2ad1)
(br 143
(k 8 14 0x434fd2e488b35323354f631922e4cd4ca823f4325fa15f639a9df1568a8c3d6423365a295fa18e669720857e95a89275928b0ad3358ea71223c93a1c51677852a24c613a9f3bd46d18ad0c5647ea95115e8675c85693b153f59222a8109d8ab248a88329d9b111525699b3563ccc31e9622b2d4644565a1fac9336328b12d5e9153f5932522ad11fa991324564a83b192d3f44dcc7334b90fd2b5124eb25160834eb264a12a56cb411cef4e8ef4494da315a1941464b917a4b572464fd64a2c465ea464b4ad668cb62ac799cbc14aa95190d1a2fd06327a5f95a8b5c99a6382798f4328da3159b87a853a94a8bd59b1105328d530da08cd26e38c5492a660aa9d68bf5921922eda2fd14e18e9d29da31522a31d2624ce2132bb418c753b36333b)
(k 7 11 0x14a92c644b57a26b414b51966c446698e2cd1692c542a57a14c8f6682f67e57bf5350df5f868c915a5ecb4a913596845992639bebecd888274578299bebe388af4bd06857eb2442a5a20ca788b363333))))))
(br 91
(br 95
(k 7 10 0x10d414335ea92a0b2314a0e76b48e0b0f1315e8fd52890d05ea5ad2382891cde4b0304da76461fc9d45821e469d92c542762a2760a21e731528ac8dea27532b10c15284cc3c22b2d92c8d034e92340c8a91581a2d9a29445aa48290392a757b01)
(br 100
(k 7 11 0x51916871265195f1722e57ae445a542e516ad13715ab9998ad0fea315a21a4c81a229694b49ae62ecd17a44d0351515093a291699a559b0115e12d4a8faf548827b173ebd582b10fa23289ccd0e5e84ce2f2d17a8bc752a40c80af64a48c98a5a25a93a4e7b172269185e9268b4964f0182837a1c48d0f2509340e0a8b09310f49cad33a49211bcb15c90314257a8c58a4c8b9bc5e2a9d)
(br 80
(k 8 14 0xad101399134150f0653d4264ca79909fb295daf44157a2551e2f491c16021eabd09e9b54a8f539291faa52f576c110129c8094ec18291714a82a9dfa45c24ca746a44a908d48cb43f8659fd1aaf8aae40b39ba1eb98a889a07334382cc778aae481b0652173253d4469232ccde256299673707b23b08b358c562e28e918b3af8772ce3a14f3d36b04498f622a45174ee1dc7f1bd66b982887bd505094a3b0f0b39ec9d1327b2382882c8d0f7aa9c47424e6ef594c5c1be0a4a6964766e25aa2d1cef91c948e90396a8a4dd2392ccd7a9d)
(br 70
(k 8 12 0x14b170cd53c0c275822759b330fd295822944990353bd59b291331acef66c540fd94a4c38a029d5e82c5019692d11749abe2a91058c9d1796a060ca918aa757224b031169311d49ac489c058305081a95053d44760a7aa4e2e3344ec1466bd54e122b913abd16241526c10c24892a52b365225b0d053a565acd0774881cd732d4e98305808091829bd728b20a94abea711132d660ff37818cb26cb149c5e2b0f0405298287f24ca78aae52254515548954d4f52523be664dc7f24e2f150a5a083ca6e670126e2d9ea22a7947972a76684aa7c4b5039284daf6670112681ac5822062f65b25053d457a818c12c4264e6b996c140912062e53ca59af522e20649a44b15cc553b23)
(k 8 12 0x53c04bb0af2eca786a94ad04aa9c2cd4a4aa76522525692a9929d76bd024e2e102934c94e9514ea59489d25418c8752d049494aa780b3453a2e18c932d6a70204ef4da4d2288c5d9b1509d4de062ed0129c53a9582304a70ad4c94ebb05dcc51d30a757a15e48c919dcaf4eae43d48bc0d6280923040cf54f03528b348c49d6614f3d91bd4256be4953db5a47034eb042657612380a5582147544c280c4c112611c6bf03080c9d66116614062621f294f6076b0e2a898249e0222577234eaf4df05)))))
(br 79
(br 145
(br 78
(k 8 14 0x324bf1fc5ebdc5c97f1f17a2e51a21c992f5535717a809298a92529e0b4324a828a2c957a20ab94ccbc4c9a253868c55ee8f17e8c9455e919868bd7a88a952b914530af482a322fcf5464c2c192832a2a7aa3e2e2c482ae492a0a32858d1d1f7aaf53241460c6460bd54e21b3d17a7aca4f717f1568a0c609725e864ac43be0ab93e8b91debd928304b1948a93be2a8f8b88d2c4ad1debd68a4c14b0d494f5608b90d177af52e202113017792938a8a0e230a9ea2bd02665b4f9385a69f015142c6931577ae4494de3d51920d4ec18288ea4a829f48ab45927b0b91dec1928c12e4c98b85fae5323248aafda2a3)
(k 8 14 0x11531c9117aa9101504d15f91764b340c95eb1d0a4150d488c717eb11255ec047aa9d52434c7404a766cfc5c8bd22ab928cc73688094e56b1d0a10d7aac42c47f2360ab948831d0d3463e80af4ad22a80ae463a9d9b2d17e29d5a43442a4282b1c68952668854958f1f18e3d46166ca57a7917e2a5723455a4a4b924a42b1ca95e8c72e49b2645f9455e9455cd045e97ed166bdc4060a7a9291df0d31d7a3d466ca4b18b90d20a2949cc149ca1a63af6022f5ef2521a294cd94823e7b0558c5cde19b2919af768827a8586a940f32952886cf50acd1364649b3893d7a8bd40426deb3d3c91926cf541c147a882d14c75ea854ec1))
(br 139
(k 8 12 0x304bd2e449c653f4f549893b18ad32e06c7060a0e1a10b7363a061ea833342958213f7a94ac141c3441860a0deac78f8b113a52d2714f0352b04498a77a94acd94c645c849e7683608bd2e41bc837e936c181881b049688510a836087f3bd3a9325a22641c9cef4e8819966f60d1d620c2235221deb15853ab98ac145e95a7a9721fa8ea9420dfb2524aa34e8608ef4ec1449d0a60bd5622bea5a8c5788d2b51615130922fd2353ab90af2e52681b1e2ac9)
(br 151
(k 7 14 0x31c99344b120a9d063982fd33632f7083639058090520b01107154e84ea644293ad15883d4fd4545e95b2d63a242e44c9a2c796ac42e52e4557e18f1541a763e222bd22256ae488a2ac918e3350692c65ef4311124a68c54bd648b130463a53638c845c560a931725e9194e92d334af202c11298ca0a9d3792d404f720a9d4c9192524b5194ec55a2b31159291568868c56320715e9829d2c5014560b13)
(br 157
(k 8 15 0x16f2e59228d7ef70a7119539ec8a853c167a3dd0586860a9c4eac6328f02c58e5cc565a182a78c8b914ec182d0d0631c4a583192023462ac909d5c8bd2c58e5052511938a9d830549966344b1106c11165cc142e5164549d68b24294cd809ee43515584349ea594eafd47271064351521b41519151fa8aae46688b3462ac764852b0464a2a9d0cd30506345470d12650506c78cc7c639015f99218ebd12d80b36221821070563a9c274a5608a766ca63217e1f5055c87b63d3e2b03)
(k 8 13 0x1156895a13ad15890d5e9155c894af4c122ab922a44515a1b1d432718e33572284d12865389768b1e2a1a3731725e96268d8e1b1f07d0ca995e8bd265720655eca4b917a8a9ea65b1d430322a2e628e5b0d20258c44294cd274a368c564e09d4ca0c8ad0c4ea8e3ebf13a4049d5e833572630b98fa063f52589af4de19a3358e4ec7c9089aae47ab1e3f0328a9aa4b133e847d274ec542b58e3f457c553b1368b248187924449a06c712d5ca8ca0a4a81926a18bf518c928681ae4bd3da74518de50d4ec19382757207b93a757a60d7424ea19273daf4b94e983414962705)))))
(br 73
(br 100
(br 139
(k 7 11 0xef294af0a5608a54e92d3044b67a0fa52cf6a29d8289ea3c42b1c31e4e2b632c17aac48e85cbf54a274ef13a6393d5cbf64a089578c158b1deb1f1a25895e1228d27468ab4b32bc2447f598ad11a8f11e9d57bf66e334ad23451c9c428fe5183fcdc6f4593a2454920ea22146f57bf5722345453ab911a23d3ab109b4e87ad44fd46abd8f15)
(k 8 13 0x22b0324e4553781915414908b38ac0cdf4f14d8a87ec84275a31581935029c0e66928bd68bf626af04eaf66688a0a10a9cabc5e99ac789bbc819de4e8fd455255c85cc94d111392af58f1f1661a2ad51866acc8fa1ea30857e91556abd0243c87a8c3f5157ba1eaf47856cb49115b1504850aaf8abf4cd5c91523c4949bb462a7ec7d0f115959150d18abf43462b198187d3446177abd3a274b1068c556213a68c555f033dc1a2b12be2b1f63cec5c97a2e44e9debd9288f20a9d182cb0ef8297ac73e89d1154eab4bd68c8c2e53a3348aa74de4d5253d4fa15e56c55a21828aab4598ad99b34a22bcb308ccccd18ab1c6695a519d8a0a66cd2c468ab4478593453aa543849d3a66ae4ad19a3f4cd409723358eb33a896c8c8b4960a1de7e99ab90939fac1508fd57b1ca2a4a82a757b2f))
(br 94
(br 130
(k 7 10 0xc73bc57942a0ca4939debb1764b5621724bd8f2d808a08c2bb2c4919232ee5b0177a1448c809be9e4061e44c5a6032d9785dc054577881a267122c778ef4bd2341a641666249d2f5ac837ac5ea29d25e43d2f48d17a8845d2337d3c45cae45d3b0f0ad2846f398a1136599bc8ba0d3a2858f2f93b04133130a14ec968e2831313b2597a52fd)
(k 8 13 0x103206fd0d1868a7a2a4b271fa216071f0ef88cbc23f17929178e91f939177784ec5c7bb1c52a4b1f7e9474441fe531722231e2f2f18e81a5e18efd8bc7c88a2eef96a84609034e945485524b50d93855294a925a86a36a218e9b49c5c99646d44fe24ac72a31323a96a4b01978cd31c96a7427ac760ad231e72a925a14a9786d463e4b44b50ac705cc368a96a744758ea8865c368aa921a29e026891d4b51acd77c8c4e9313c89d468ae9bc4caec2ba9e4e23e5321a5cb2d5221a5ca145454586aa4a0932434b953b349d778cd25c15273434b9274df41151548cd2a4e65c93a990a9778cd2a4e62a572a7919453d494a7a7ad74a29eb4197860c34b9086aa6aab110d3bcf228496a54a54e927608c11de7966ca62f0f))
(br 88
(k 8 13 0x3043453a15d8bc64153198ba3582a50c18b877cccd11df2325aa8c5c4ed52608aeb062ea58c832a74a54b8a8a5a87cec9683198f3360c8c4e85461e8ca95822149596c5d1b0d18e4b463894a75df230874e8c7978c732e7719998c753897a744ea5c49c9dc64ef4ea85a227419d2d6598e8d0b931d3aa18bc542358e277191a24ed1763cb50a23221b5187b2c22e53a34419f632c74891943465a3552152993449694f4bc41c5e32c74e840c5c31e3e9784798e851f49d8bc6582f512748d8e10b2d032a9f2712fa8c658e20cbb77a75323bccb12d2bd1ac706d37b054e3bc15e4ebbe2ab914742823cca9ec551a0fe1347144cfa4187d106f547d453ac725a938a527465a3411e6309ac74293a294da839eb062f05)
(k 8 12 0x48815f1597a0d3ad109da524e932bb07f8b917779290e268a765eb38c827532bb12f4e94e435292762eb387b349aa4a4049d8ea1a49cfd5088b89b32c839495c1dd1722f2f41a748b8cd40e524bd17418819b5428f8c8a7474f5046cee9e08354cee830d12724f0d232cd94c5e1e2ec1bd7643d27808631dc8b40e525706f45d069d10137845e4e6d53a3e0ac10549830d0a92751a50c564622ea92528bb042a6762862f15879013f40c4ef80a748b916538bb37b060ab9))))
(br 139
(br 88
(br 100
(k 6 10 0x4b4c114a9d25a4752d608a34e852b0451a767b0526628e6e2cc832668f2458e2a69b11e63c9c2449b1968f99c6582f51360cb11a6598ea3375188d2e55e15e47a34ad638a326d3b15)
(k 8 12 0xc109d9eaf452860b2cca26e5b0d07f60857b2cc154bd44e8ef2a5965cc545650a13f19733aeb04575830d5284293ac710a528b331d3a40837daca5ae8aea04c78fb05eb1918e6093a166bd0a9658af32d82a58e89cabc9d21e556462bc9cb2d4ac11822eb594292b2d86865c649d059a159663cb5ea2bc47b1c48cce9695ecb8aa34047906a398c8ca7aa39bd8ef5059b1dea9d96849e5a2cd5ac70b31ed7263a762aa112396891b1d221bc9188348d8f514e883136539bd230cb19681a6cde53a958231c63a4f2d18e9124e06f4d9ec41b1ea29d1de578b33f8af3bd061dea713ab307ac9e1a9b37b068e294af1462cd3a57ae448c59907274e881166819bd2346b1e2b05))
(k 8 14 0x14315274cb03c94e4ec3d66cd10346886a0a92c8d0611f81a0d4632d031193f5964f4f67927aa113a46440e7afd9ba5249c8ca161a8353b0420ab34e90510650b054eb91420dea120a2467b2a691a068f8f5999bd429b0f641abc5ac3be5a7accd4282acd3a0f642cb4a90c79e9eacd0d1929ea9d13a5483bcf69d3c8853d51a1bc950f2a594c3c4ddfa778cb549723bca9254299a32509ea826f93952f54e92d494f563a844b50a4c4a1247514e8274de9b13aef60c154ebd022d42474a5689fc33431a8cfeb30a57e828d027f46abc1fd422355e1a2459fd5ac71665188d57852accdeb98a88aa2c48e3e8188ac8d5a4bca99bd7a9b20a7e9374f62a4dabc3462a60a8d3ac9))
(br 145
(br 94
(br 67
(k 7 10 0x2c4cd1ee58a5c57c6126536bb1522a5760e343142a913d8295266bbd4e731762ed824ccd129d9a1015fd5d530d2027b9764345d901435375f21aef9985daa64ac7020e1aa9494d15f88199a8d0a67aaa441430a34a643da2ef539764048321b3311aa70a92ed0360c942161e86b45369d)
(k 8 12 0x58899345257b832a4ab94ea5c6687f2c582638a118487a1ad14ea6c49c639fd3268aec6693a639361724e8791329d818792758e9713aa13f92d0209e65ac73344d9a266871a8a751a1723ccb482888a032d42b1c50b0480a1acd0a1a291d08568cb53d8784acb5258093d0c2971e48d86880a7b2d24e30a7b4512e30d460a9d77a9c4355228ec723f034e8b12742a602cb4b860a1aa507f3992163a8438a7427506a95d882aec6690f41583291522ecb160c34a490640c77c36664b481d164a3d51d4b47bd1492c350368a753609d4690d3d5522a4b924f0d28a93c169e0a99093a9713b0587d4c4d95220b5127a7aa0b274ec0c88a1a8286683da365b1143505a7b1c5499a608cd08582b04e63357220a7b638a2c4c8e8d196868cf68b0f0e2809830d25aa8a8a4f64f054ebbd4e6f))
(br 100
(k 6 8 0xb120a9d5048093b2505198f155884dc553ad10c1528bf4e8b13084db04cd15ac71254da74fa2c4081afe8a9b8aa75a287)
(k 8 12 0x4b94622a6d2754eb90949251fe1b0120640c8d43a0a9d4d89d2024ec942353ad151882c0c42bbc7aa7a79172a119633503419428709b2789d26e0641486a144f61e86b35de6f53b044348fa22444c681b368223e28b117bb35322a44e443aa503808a940d3ac19284899af71034d89b43a75a2bf0fe20d0e23b212a49d1194189d4b88127488c357ecd4c836c54a9434389529d23a828bf4148329e6386b045061a1c465a6ea617ea7a7a4da060617e4d90665a044d941419970d31b34debb0cb3053615a7a87aaecc742cb4a9085868bb1033db1e0a7aa75323d50315ac709941aec31d1acb063a762a31c46b2e1a4b49d32cc17a9be6615b15152cb15ac71ea0f54a9014f50b0537b054e2ecc70f78a90d31e5a85042d161a1323d90f2d7a8bf11e41aec286529b18e7b17e4d9de878aa75a2b1)))
(br 67
(k 8 15 0x19ab313a65b04bf1332a699b049d37aec08952b34a9152c7809110d159c3dee0df055d89697f2544d050de26d4b0f4eaf42946099ab3808284a51fa52d75334591568acdee0d18a9154dab44150f4daf4bf4eb2417e96c457a7aa0a13a7a89d31e2ac914a8a9eb19998bb31c3de2a31e5a8525a7a8ef8aa75a2b1053b3468c3d66041b461ea31038ca0a40c8387a9d8221b1f19a8693253c3c538df055d91519b0111a54a7447d034caed7e1bd110f52070560a9c31c4eaeccb8cccc5190a2fd3ad1588c74146695281afc548a540c5493a835390350c54a0d76435670f5e88b2cc3dd160a89163c9ee7f56c55a2a3142335660fead49456b4546811468f1062b48fc9443c8ecdcb18ab45469d041c7cf7509034eb1d933b)
(k 7 11 0xb9136c110160abc66a02bf17e54c4668689ca5053782fd02cd2747eae532bb15e18266a96022bdee26c89a0aaf4eb2415e4dc3dee25c6098e9b2be0243d055d896c945299305176345370f4e83889d82aee26bd20a8a82f4f542cb431c5d95f4782a75321ea89a743bc7aa5a7b98d2e2750689c55a2b1))))))))
(br 100
(br 139
(br 88
(br 122
(k 8 13 0x9f3451f1a2af11a93b1c25255d24cb3e8ab235664d48d26a49e927d6387354c8d8b727e53274aa44638af31d1a31d274289516e5d0a6ca5028d48c549a91a13e7da68b31495864e959692d102ad25a46d028d5187d09320d1a815787d49c4a93e4787d499fc5995e12a6723d268d63bc4214714793b276854188324e5bd24fa1069f2ad8e28c545468d25a4f61ea8a6da21069f0ce4a69a96a6cb719619d365ba352ab518e4647da693118e9bcd5195688fa14ad1e2b32a693b1c39aa646e4e95968b749d1f4ce3a46cb310a8113e49b1e7ac1)
(k 8 14 0x13e27d8e831cc68a8c8caac28c9f2de5227d8f03063cb49d14ac183c745466e254ada48b317278a36a32bc559a22cd8ead0b73994626c8d41ad44189f51852ae4834a52624c81468954d8a324d6e9d8382bd1a1513699547372e49498e31d5eb51513197227d8ead09f345465453119507469294d84dca56e9d81c5426b1b569279695d1f52d488a316e950969fd46ad78898cb45bc749ca3aa51354f8a312b2d3f93677ab58220c9513e559366596e7d09f8d95663cb56a078ade92a8cb40ff51818cb4b64f314e8939de96a14968ef52b040b949c9d8e085419fc0e691d46925c996b74f8931972777a744293648c733e86326d0613655c8c837788f20d8eb59e88f1bc47b1d1d18e28d6a13e599471b12af1529b4429023688127cc21fd8ead27a51898a4ccb938954d847a7c950954de62815ba762b05))
(br 78
(br 130
(k 5 7 0x9ea6cfd0b7988af2dde31d16e2dccb49cbca88cb05cbc657497e8f11bd6e9f)
(br 126
(k 8 15 0xcb17a730e624d3e0a320e929f6591d2e57b4b3c49f95e4fc0c296cb499e22bca4a4a9f81a9441841947493b95e658735e86f2bc41a7e06b501bd165e8bd779cd6e559963bccb3442dcab2be832115e5b830b2d16688cb1563bd6e735ec74ca2bcab428af17aab1de57b2d4a0733c5de770ee65a0678a2c26d82bd156d15accc48606788ab13e8328c4693f033c56a21424260a0d3e5589f32d2651d2c9bc0c24d3626cd155946f192c7c9da6e26e6d46832d26b9126ad0deb725e8faad1624d03639491e35929281adc2263eab10620cdeaf40893475a223e2e67657c78a534b2ae9265a8c5684f6e721256f15c85cd2d96930b9908af4091f27707789a28340d3f15)
(k 7 10 0x93474af1494ed4611d56a573b525271514616e952f439ad65a3351f8e89f1065195e5ca344192a9b2924a8a324d3eb78ac1c4289b2dd2a2a69b12ab75e93347d6a27e48ea29b15d5a95e4fc643451a4dc7e4a28c9f26c9bae29884f996afa8a3426e62369024fade2b03)))
(br 138
(br 73
(k 8 13 0xa53344d8fe57ab45286f23d560fe613455a2e4a52b55efd1665792a2acaf5295a2dd9a294568559729bd8d02cd172c71725295aaf7ecbc31d2a15e789b4106af78972fd528b71fab96684595ef156a7c558ab2dd2a52896bc49b9e28b56878ab55f1d05b89f5cb34ad8195116e57d512055f2915157b1dea146638c745a842ce6e5c8b94dd5e911165995e22cb39b822a457263d45fa1464dadc448794facc45ab48398e408fd4fabde28d)
(br 63
(k 8 12 0x45a8c40d1b3c451bf54aaf03f66ea368ab410ef1518870875699aa11469523678a95662b4509e268a955e2556f1d040cdc45bc54612aa35b850a54b918e3796f0309181942fd0dea5a3663bd47ea5a1724ad3e2228c957abc56618e830f152acc51adc2cc8323c78bf4ba15b0326efd9c98d5e8d20e668794b54612b2d09dd2cf296a8de2414a8bd49dbf636125599463c5068d20e519353f63624a9dacca378a955e254f15b8256e691c6c9192af1568459fa83b34a52b5729f)
(k 8 13 0x2acaf26c063a891f375195e28d3b4cd3d1473755996fd08fbf5560cd4d96f0716e5595efd998c72bc55c144d96ef518e27a837a8a557bf5672f1662cd8e0fd78ab47eaacb7518fd2b47ea955f1d1662ccb751837acd8e28c51a6e7306f59c6c8f0674db1c33bc56a20ccb146b757a34308f23d4fd4899a49cfd1fa9133636254a59064aa8de212af1206cd5b88b56851a54ad3f556214ad63881966710fd94b2c7e94a46a0d5e9f)))
(br 143
(k 8 15 0x2d5562f4b541947350c75a8bd146cd9ac0c568f11969f579461945195ef15292925226ca39abc4c75a8af2149110710689cbd5ea5041ccc9ac4e5eb50ee8e93ea355bf4335515a95e51851bf43f54737328cd3050226c41abc544c6a37882f4c14fa0d8e4b4519514dbc4429e21e35199878d454b51bf556f5060cd57a19b351365c89b5ec960610ac72ac40d8ec118e55b3452d3608d96abe6a11aaf26288ab6a2f17a88d2e4a331c911825198428d1a106b94fc0c578af63844abd564f572850a35c897d455660b342a244a355e2155654572f10c75e8f1579514f57225f6355c944758e5195a214a8bc55e3348510a8955856bc53ef5137336522bc5e8eecd559720a39aa4a22d1b5115f2f4746092f28d5e9f78a95fa93)
(k 7 11 0x81892c0d82bd092a6c2356e59c644d8b78ca7e06cd09f11aaf8188d27cab2dc1129bcb51aaf7889f4cd511665b845add3f0366bd43c55e2e45cb34489953e52c9bc0c1f69681b343344fb0696bd928b1a048b1169f12227d9ab319aab11a235e2af06d15461508812859a4dd5ebd7a92740cf12ac55a8c3c8672f5decd0ae1c53e27d96c126e9293720e062929f78abd4afd)))))
(br 145
(br 104
(k 7 8 0x3bd368ec7c23e9b4ec542668fa764a126ad23e5fa745a95a1ed3a9b8ac0c5a9564984daacb58a91512788a2a96ad562f524e27dde27d7a28c51c3dea2745293abf08718d4609a8329a714fad42aab62af7)
(br 90
(k 8 14 0x17af5051b366a7aa5b0312d829e2638c781c542dc8aa7c4db1c4d96e4faf4ef828939365bc3c9f4cd1f16f1581a7443d054d96e1ea26b4f35871a3c153e51d8e214cb1966b08555997477788fa5c4b63e77a1c99a1e77adc9686b9d96e9f81ac43592d8f89d08fcb66aa309d3b88fcd49543a6cb722a66a5a2dd3a9f8184793e63089968ab669c482a7a0949de3e759691f40d3a29247a3e7566a6d8e1f44aa744ec1403ba75e2b70852baac93a7e0b3d27acd09d6393513a954d96e4f94b0ae8547d572d7784ebbc8d2247b0ef8d827a8966cbd8e4e8c713d0f12d63c7cf69b13640d3ab712e4d8b73bd3a1de99a3f2d44aac4193f4b49d46cd69f5ec0444456c54f651915464bd0974465aef5586697a77c4411b41bbe7a4b66b0109e95b512c5019ac553ef7)
(br 76
(k 7 11 0xf52f48790f16eef81b3446499cb499c960609f5bc0cc715696bbca8af60a9d1de2f5ea17b2d24a9d1462f4b915d263d5354b4a324a9d4fb36071f01732d77a747798ef18284289f9a98f211de5f926125779853e5b87f2de4249505a8a757b0113a0854f926c725a9d5e9ea044af48cdad3e55c4c286bf2b51963c459af7)
(br 62
(k 7 12 0x27cef2b4445217b9218089f40c49a4301638638a54d8735bc0582bd09f0ef4dadc499254fc7c948b92de4a9d819117b855a14136ab42af455a669504faf50b3d09f5e89f2dcaba78ab0d63faf5372580b344f83de22cd5e84fc7c60ac606f51e2488f102de8e9596a45622f424d0ac71de63bc60225223293a4d8e8182e4b13d8e69f0e6b70aeab28a4a65a9377d3d3b05)
(k 8 11 0x45409d8aaad9b013bc7a84e8ef4dadd9b03093276064b45596e77c753580af42dd1a528b76682ca0ab717e5ba053a0b981a758e202cd2ac26d82a51361034db356e25b0155a75de206cd30424c5b9de7f6683fa6d830109b2dc4193d23496d4d36ef8084dd44ef2de069d5e88d0b78185b973034988180b346389b20a4f902b781881a6d052adde9d026c9f8fc0d9a60821536c11422368d2153e2348121536cd8084fd365b88eda55177c04515de5baa3034eaf4c325)))))
(br 130
(br 128
(k 7 11 0x5590f49af463bc42529377a74a98b72a6bd87860af63617a9f2dc275de4b57b0f24e13ebd9dc6eba8b06393e7f2dc2a72d87bbd3a31c13b2987bbde299049ea6bd3bd0a21e0c29390a9f8daf5820934b53695788b749cc721eef4ec941b47d838969f6260aeab1572f1369f59896c4c8da6c4453f2763863cb496c4c4d96f0f12f4dc6c5b93f275e858823e5aaba9c3ddeb5)
(br 138
(k 6 8 0x97cd45b9272b173030ab07f48add2a24cab0fd49cbd4a2dcc71375bc0d3b5d16e4bc88aad6621e9b95e061fa5ba7c4fa26c713e2556e26cb798c0d3a26cb712d276569f0b79693b0309d41b1d62b5)
(k 8 13 0x44d6e8c8f11cdfa9f07b2ad360ee95c4d6e08330855c94e71b7e95393af425e3693a26c70e627e4e8782bde32589bbc4fd6b03ed261e2bd0f5a93f4ed77929ed6e16b192769fc953f0318e4890f57887bbd3a4ac8ecdc8e93f2724e275de4756f0f1df2f24e54e1f4f4589518ebd244368faf12064ad7afd12b5ba4e49d8e16f65819511235d3c5de9d4c843d7ac10ef8e8faf10a9bbe1e4ed5327e069d13781bf64a9308d926af2753e1226310f49d3a93778730ef4ea4d8e818b703da556f030833693a0fcf52765bc0c5b8e2af3ea7c438630af3e9c53e46556c7127319362a6733e90620d8e24e6320ddf3d1365b9270e20c2399f5371b257134f84aadc3ea5a89a7e0646d1349d8e49d1377d1d6ab1)))
(br 136
(br 123
(k 8 14 0xef1de63a1449c89bbd4b2104f98e55a166a25c25cea156974a9e4579661deb931d2646cc74f83ec05130faef55a165abd3d44f98e31cb39795612f36a9463ab5a31518e09aa5e36b30839db1d0e57cf522b4d14344e6a6387d68cb4bd22a20cc28d25a31e3e0d196d0c9e915185a3354663623cb19398c106479865aef4f88a841d4fae9c57b35236978b309587861aed4d1396bbd56b50831134798d6a44d560739a893469433fa7c3e92a24ce2ab5e86124c46a7c1849797e719aaad6616a56966872be5e966932a6a18b9142bda087f4c846a0d6a9f026a64914191f4fc4d44ce2132488e3358caad8ecd)
(br 128
(k 8 12 0x126b913344926ab093579564fb1c9aa071526a11f49ebe9f23525ae8b331cef9e82ae3e93d4452c957a2f46393b77a1c4d4fa2069b0fb353bcd69f07d5e851d534d9f60613ebd398ef47adc63a6a0c27d5e91b4bddeab96ad44596a1568b136af93e55ad67e27c54cfa1372d45a5445a9487a3626c9f2ae5ab521f255e8b713e2d42d6be955bca45b9274552516b2d4fae6062842157a9f0614daac54c754dad58ecd)
(k 8 11 0x2d44aa6a52bc4344c715163aad6a1469f16a55b1de2f51258190796893bc5ea4acb317a5993ef521f03668f50ab63b345699a31deaf18fa4c15a8b4ad2a11a5aced662ccc716663ad463956d1838f1236789fc126b316a9f78cac4ecabae89f3f8ab2bd26c71665796a55b45ea24c4f99a46857a345aa7d7227d8f3b15f43d6ab781c547884ee06d18a91504d55e7d4f9335984192b3363bc4d17a86898f0740c4f8ab6898e07d4fca44fb1e072d07da495d5352a2558e43c8d13e55d0d2768bd56ab1)))
(br 128
(br 94
(k 8 12 0x5bccc8b26461063a4d5e1df1b31d3e1c49b3bd56850b78389d13a9f2de4e19657a5e932acb799c849a94a429534ec4eadc3bd3a619985b95e639942bcca428b799c841369f639853249c47eba0734ed564e652948d93f2675f5587baae762ab3397a1516093249534e89f9de9d30a6c4eafe4afd09f2adee3be362369f2ad0a5286109d979de7ba4c7baacb79988fa363da7c215faab0fd26c7114eab2f12ab74593f13f2713f1b92b3411b44a7d0a4a89b09d9795e2858e932de6618e9bad32746e4ac1)
(k 7 12 0x55b1c6095e16178cd5661e2af7789f0991073b4f8ef31d26af04f926999789320676b30308bfa9b1ca63ddde2428950aad0a2dcab27c49556c71265b92555bbd3afd03f5568b908ab3c56609755bf45792555a7446d5ef177a94558955b8ab2de662369fccc1e2955b9568b49566126b308fa74c222c937eaad8e24a9f0ce299ee932dddecd))
(br 123
(k 8 13 0x166872f477aac0a143acc9baf65e9d890a244dd194298556fd10e3183f642a39d890bf5571513a2f4bf26aab6692906142d25fa41cfd90a645183f55e335df131df3b49854e728530490982a512659af44854a9d2360e216685a4d4e0e214f53be56fd13a264b34299a4d521529350c744bf466bbd7b134f82257b1333466c641850a52bbc7793f4ee0e1844850a0a68b5ea242857a90a7626fd55d049a89d335de08daf4c266cd55624c335660c290a7f135eaadfb33)
(k 8 11 0x2de2a8b22ab3057ced265884eaae3eef0ab528a58a8bf2bc4daad3ad11a28f89d956d18abd44298221449e52c14992d26a5998ec158890a94c70c152af53a48452a74cd13a6389d31cab66c7d324849d14a24c7f56824e767f4ec55a30715624aab1565bc4d7a24c928af89aada20c278addde3bc2f6823049752c1c8ca92959de304f15285e9e31b92a76522f4c72ba9f1136397a44ddeab0bd55b442f4c7509e224ac760845ab456abda29309dbbe669293324ca315713495a29d8f85793b2129223f5d788ad26f3390a2c4ed0e4f95622caf498af4ecab1374389327caf9d88fced57494eb462afd)))))))
(br 130
(br 88
(br 139
(br 138
(k 8 12 0x1564996e7d156ad1668d09f3bd5aa3163319de5b8830c64d4ef9ca4d1aaf2ba126b324649a7e4e2cc98a92937786f126b3126955ba741df3746d1a28c9bc0d5e2dc8f46d6a2cc4aa6c4985f5993f270835292b4993d4de46ef2464dd3181966b74eb2c4791124e0e24d232473d4e9235686d11e4f4c67d2b66a4ac96ad459ab45995527a20e628f49a764e23c57995070fe13a8532cdeb30c64f4de26e7b578814449dcd51f0303dd3d4e47c8ca58a7a7a8398d553784192b553f8b9d455e57ca113b3b0b99966e9ea0f5147a4d1ac7)
(br 163
(br 96
(k 8 13 0x9cc341ec9b57818d06af3f84d92a41abc839bc4ea1a4b5e25f49a345e83fcdd0d9c89188d37d3d379689511a49af439a069d0ad32d1ac798d445691b5e94b575039e89f26c2d683a0d7a56a4cc22d546215032f4cb22665906af0de2b49520cfe21a832555e9346cd42f88d20c4a906933f84dad49893d528cb46dea834f8f52548da7c86a6c2f4f58dacc2f6629e8bd3d4a586a9cdf2716649d2a1ea7f12aaf9b889abc93bd61a2d4a710246acc378fe2d8f649a55e2b71063c5275987b20d5e20c899067b5e857a050d49d96ef)
(k 8 14 0xf110977a145b877aad5a424ef0feb346a445b818e1af10813d906215273946abc3f95e3c44a86f59cb56e2cc1bc8396a7e4e77a74106ef9c81fc42a366e185729311aab08d9b9ed1b8489b262ef49c4b4a64de3620cab2bc37a6cf7514e923272a893a8da0c4f9cc4f88d5790d275367b041c6ce22349b3daad6abd1de26a77ce55e2bc2be5a9889f93d453a21a8d9bcef06f20d2a31abd6acb041abcf613a368af1bd0b2d658950f6bd142ad2741ed4e6582be6e7b32cca56865cc44aa1b2d7aa36a224c1fd222f526531e28488d0af46a0ee623483b196b18e067b1671b11a9c96acb9a83f83dcb51b37a9c48a5a227514e89d3fa4c8d8852b4b5318b51069d38a7e4ec7))
(br 96
(k 7 10 0x28c9b32cb30b7599fc2ccbe1028f2ce6e23d969315b32cef478ef4d8c716e7353ad44f92656cef32c934789317aef4d89b206b5a7442a4d662061b4e6b510a26af4a5539bc4e94e0854e9fc3aa9cde2361fc8d63dcc18d8f039a815ca73ddcc8ca4e2bca77787f4fced035285e93e639fca79186d26e36a34a511e1044d63a14368b226a752683)
(k 8 14 0x31c77abc29d1124d2363849a46c793cb42dd5e2ce5a1267d2b4579232a29396a358e9108516610a8157a357226f0306d216d6935e919206499fc399661ec9aa3e06102369ed2f5ac8f49a358f092a29689b4669621a8308f41b1cb9106cb93a06106571fc41a061727f12d3fa15666f0cb464ef546125447f26e5a31c20d8e20d975193a4ed61672740d4a26c7f49c24c9f65d464625b230cb938e637acc5cc0d6e9d13a1063ea6c91aa68f275de2229aa0c4ec0c1ccab53c8d7a29d27081a9d1b110af46a073508d53c8d8eb5))))
(br 90
(br 91
(k 7 12 0x28e275772307b5dc4c57a560f59faee470d08f27491a26739587ac8e1a9f11e3d8fa1368691e631367128e4a5366f13a3c45dd7e5227e8e7b4a82249b5b1133715ecb29c43d3b1512a4489b5f89d2848926c955dca48487b26cde4f84d9ed5f4736c0c9589da6f194560611ebb89843843478874eb2e46ef)
(br 79
(k 8 14 0x11311ba9a5e9b0639daa72724eef046e7a852bd0324e41e261c636bda987d0c641cf4af2272d2f65e127253074194671232ef0de639dcd48189d1066d0f6428a323693a0e770d60a94a183e9cea681a1a18c3590344d4e716386d09b309f431a1493a3629f450ab1ccfb5d94aa2715ec444a9065f92d1eb1b106c19383ecacbf41c4e91540e520e641af637431064acf52fe3620d821ea7b20d3b273892724e81ca4ab1039587b93c345585e97f53399071b4d92744c89b05df4704ab04bd3594f182f52fe8e232a7a027a97e5e9ac47a327aa9ca788d93abda1d1ce21069d146c17786d4348193d7ab048d9560e2a70fa544e34739af53723)
(k 8 13 0x2ecbf1965da545d97ebd08f2fe06c73bc26d965d9de46c8dcd48d8bf39c4426c8315e4b97f1b17e73889ec1365d9cea61cc9d899bd7a4d51124e25cc7531de3be562ee331363cbc29e1e28ecb3797e2067b1ea81a6c9590353887a9d474db2c434c643d0d4daed2a097a3afc274de2fc870e64e9be8e9b0c613a6f4daec1bce6a75e94717e938830cb3d8cb37a3ca18caec658cba789f91f193da9d8e086cb25c60a9c2f5824ea6ca390d2f54e8777c8c778a1c44446a605d98e5f11a1c3c26d439f810b5337d6c57d1cc71b0578bf3f9ac4c2a30f11a4dcfd4e5dc8c51d2f89842d1e46ef5e889c452327a4bd4f91a262267183cd49da2229e47192329785391bbd8eab)))
(br 132
(br 163
(k 8 12 0x5b9766316ea31e28a97a638a11bd7693077b1c77bc65615a6331c579de5baee2b0317a23455a5ebd4487f0fe5ba7c4b84baf4c74696e2448577cbd5a2f497cd455d264fbbc3791ab795c4c18c2fd5b354f8c12a631a7c4eaad662344f95e7acd58e17e3da344ba6c4d88310a6f26a9731a7c53d494dea2a18972be6aab5ec6c5b9722ec1853a5cadd2a2ec4fade061ec5591140cf64ad268d6391b50c17e629caa28d17620c954ea6d7b23)
(k 8 13 0x5e96f131662b58e16f134a97b2f09fa5ead2758e1fc9b5ec8c25c6f95a3617b1b5592b2564de32b5c0d6e106c70ad4890a2dd3a5d8a62349d37acc2ee224984e92e9b15e4292f358daf42ec97318c70debb25d26ef97cf41df13049a44a35c9434ecad6e44c4acac4b93a5dacc2b4abc6626c7056a5c9d4999624d8e2567d2b465a7576ef9783c6bebb09d95a7c5c86312a8f2fcbb9bc0c9587f5693a29ca12568c92b23e9e9346b1e4715))
(br 83
(k 8 12 0x49a44af778ab46c9159a3448d1577ab45995ecb12d9195657af441841cee068984ed0a838d82362a8cced1311a789224ec9f23e5b2749848c6d56056bc491a88ad96d7c55cfc4985467af13dbbc24f3d40455a465a2b4184f6558ef23d268d8a81eddead0f68d78d3e46c716e2dc9505bc3535a7a7cc73be4627c81881c8dde2146d4fa9427c87a4e761fcef21e31ddf7991af5061350d21a8e8ef2470d40d36135ea95036c8e1a7788ca7a6d09b36c3606a5086cee4e2ce3687815652811ccc791af4dec1)
(br 76
(k 8 14 0x8d23646cb9434c73f8bd246c7468bb46d0d2e495a9e59b1e4f4713e0ab46c44932dd661fc83923a3a358e9124627c81a02930831fd7b2309da4d8e598bf2569197e5f5e8bd4fd1e4e8c89f2cd6e51c5ec8c59a462cc91af503a3d0c4f8b331d2618e4fd86462cc91b1c9f8085faf43d93b49b1cb306117b6938a7e8f270de5f93e24d66b79685f93f03226938932de324a52786996ef16e49acc8192746c65c4e8e46497c4c3bc7f0df3b86c9d2652493c3481956499974f91b1c262654185da0e4651d235faf6a29d25e27f0d9189310388a3631c959398c13acb4f891ab58e7f0af658af63a3413b2744d238692748e06b724e959279aa824fe3aefa3923196b31de9d1235d92763a560210763a342dc6d818b7598cb77a7440c9ba2695d75762343f91b0763a5652f1)
(br 62
(k 8 12 0xbd22693a37471276394724e935ecb43bd3e27d963bc9f57897bbd762ac9a8fe9f2a29363bc42de0617e711967f17eb74f8a8c6420d3e2855149c9d8e9d1de42996789474049ea8f39049a565677a07150ef558cb4fbc55e1569540c9f1564995eef2464fa06bf488932dc2dcde5fa7c5bc346589f5fc0c5188aca52645478c8d96ef4e81bcc69f2ac1eccb4f8215df4755c8ca8a762529d8c840ea29d24e429232d918af2770723449cef9491e9d8aa4d8f4f)
(k 7 13 0x63c6c869132862fd1d7aaf16649ca3a358e25c9ea4ca1a4f472ed7b2d18e15f0d52854495a1b3b49b1d1af113e4354a4bd47294934683f93b42a7c31e4e86a1e935eb042de06206832fcb9206b74f8a9c3d1340c2ee5b432064fc9ca992949d1381d457a1c440d5146433afe2f60f279da4cab4bc8392da1913a892f93d1ca4a06b7599032068da275128aa8c642a2592f55d498934fc9d8e9d)))))))
(br 94
(br 128
(br 96
(k 8 13 0x43d1b16e06fa9a7e362de3b5d1532cd3e285269b90654cde0de9f8d8932de1e2dc4e8c29f0a53f8c74993f0deef4e86f5da6e47252a654e1e54e361cc77aa69d10ac791846d4a4e84fc9d1b44cec63a7e77829537254fc8d062a677c8cb716e3be467331d42a72368788da6c9d2965e1bc9d0de6b073438f6a791889c3444e4e9d12f8989d29e46735b90714b1b20f130830e663a6d4e4349d16e4a91a7335c8d3eb5)
(br 90
(k 8 12 0xef2dd3a26d7646c9f0e6b7ae98444c832ce4e15e3627d232dce628e37a468d09f91bbc3badd3a26d775118e4bcc75d8871ecb74ea849187b1564fa4683308aca8eab27d23246b7398b71239894a9f9389b2fd0725e184734fc6c5bc4c2757e13e730f69d4dc8cd61cd2316e54e1e27e360f637d4c94a369f91a6d4e710b32ee1e8d91109da99de6f13aa59783da369b0ef379434d4ef439cc9f86f77a764622691a7443d2f89a46735b91b25f1348c4b62611a97d452d91838d463641246aea1e8d8248ef309f65a48d2fa8c455689)
(k 8 12 0x2bc46cc73fa7cab127638ab2a691932c72e4c624e97d06269323687838b1e4622626a70c754c614c956bb09327e4e4bc77aae1e2ac9f25eaf29c97a2e262ac9f13f278d8ef292a993e9f9de26cef63a9e473910e1c55646c20d3f27a3877acd4354cafc4cde2a70f2831309986837d0499a9c9c43d2f4cbbd26077d24d2a71de05353bbec2999190f44c2c29991a267317244d239fc9c505424caed6e2dc9309949d4c939562965e4bd275bc3c399060e2ab1069fac8b354cde13f2752c6c96a6206f24ca5a0a7e4e9792f282868df275bc4c4f6b22a677cb50d4f4d212e5d9a64a03da9cbb34cb5310a7468973b97f254cc8ea29d)))
(br 93
(br 168
(k 8 12 0x18288ca52514113a7b778298f61e49d1ee8eef5594127e779ec1fc6f9ba535f5bc4c24e1a4ea52112569113dd4d560ee792534114396a4a44d73949ed6f0f282a98c12d49d26e2266f4fd3b415bc9c40cc754cde1a4264a1848632dd6a4e9ee7e21a5593a7b13621c6f15663a18f75387c8c5a84fd6f431254dd4e1e037d4d122aceefd2123c93a274f621241a2556ef2521866e2246f0de774e8a115e8955ade2613b250ab318ab5b936b50ab2756e31c9d4dc26472f)
(br 148
(k 7 12 0x11116e1ee22a71564992711349bbd420caa15bd0410f30a0ca7102505426f9388110325713a0903969844fd4ea15b844d6ea7495de9d14e4c9533bc77a74c292bf4448b73c831937231fa4dcbcab0a1a572f4492f26d32b73087b25e274f6b750ad45285ba6c5ba75122dd1d508a51fa77a74951fa778655ba848790f97a469b9281bd3723089819423cadd4ec1)
(br 158
(k 7 10 0x53a0455849d049196ea73c8a7505432d21e9285bc3d271365bc8d4e9d12f2de1e26ca52845b9de9d928b715387a7f2353b042dd3a49d2d13a55cc426ce63bd57114487b25e48d3ab750ad420526818a9cbcafa962752fa1ade1f09)
(k 8 14 0x24e779e4fd0ef2dd022232b50c241bd26c11252d463c26620ab98adcf23f44be269589b91a4a1e56f09409092d45b9e5424948484da054f2360d944955e0aba09e4a196850cb5fa26c968879fa0c4c9e463a856a1429340c4bd26142ef558ab5bc4c4bd365bc8e122549b29ca1609842569b9cca0c34ab96855d0450626af7e85b9de979cc2de7e77aad6a246a7608af284918b7978b70f713779cc95837ade2626cb791a0477aae1289092c8cde1dc9795f2b05f91cfd035b8264813d96e5f1134965e6f9390311344cac426264ae4a495092f8505431337cbc4752540abdfa12549cac3d926978a13064a4945b8f70998c4c49c9dde9d))))
(br 148
(br 78
(br 96
(k 7 11 0xa705ac8d3640d270a1a98c293bbd4e7b13640cef53a1c49e3a46a4a1366149c599370337a4c22ca741861234715a8b31de612068909348cc22a70793a06711664937a7c508c24587b53895c8c91a1f033791313f231cc4fd0f3d8e64dc0d6ab7)
(br 168
(k 8 13 0x3bd5391a9d251270f3035ba469925e878b73be269186f24d234b845a4ca99de7b2de4e29d4149606a1153918a3a7cab16f0f0ef5593e4996f130f64693f233985b93ea70f215349d2cca0ee9327d065fa6444d6e20d4b31d3eb51de4c6a6869be4e2e65fa6427e275d226499275bd0491c96067113e55903041a7e871b0c73bd564fc4e8e54c830aea7ce214e7b77c4c1de7b4fc0cde057525329c53e77c4c818ee7792f4dc3d260ee77a4d030ee2be9f818931eddf135b90f27c9fa1a1969f1eddf4f10f4fc554f6ef53dac34c964661)
(k 8 13 0x206b749c0f66191891a06a714ea125e91cc6860f2a19cc27e6250e569f98443cf64fa83035b95b44ca9d3c54cde4985ba9cf644ca740dc454e9e24c9f2de274105056f6b81923a9cc64e4f48796f31112a177d1449c389bca1a4f4706193a4c39a4e8191340cc2b7a095340c49cde3f92749a2ca1a4e5bad440e8693923778ef40d6ea750cb42dc27e8695893a9a5e0e2cd532a627cf2731255593e618d8b73bc4f9275393a06fd)))
(k 8 13 0x435033bc4461a31c91a5ddf4f1272de26a491343e1a44e0644d0377d0420e95a852e578af4c897a5c6149d1692bf48795393a061cd0331c57a3441d2f32d3e5794a6f25e24f1d63a851643d033f64ac108d3bd26558ef5789ec9c55a46ef639fa49c3ca241ecab4693e5b8ab24681add126121e2bd0f818b727ce62068da4640d1b7aa7d8e27d1313f231370f559c44f96e27d8ea15a90f40c8186f93a1e9322620d3b54e362d479284831124dd4d3b0b386a275f93a7c2ce1a878a50f65acaf0f81a26b70ef4d8ef43863bbcf611250bbc9307977a1c6fa984db1c734fc8d82a7))
(k 8 13 0x286b725b3b212608ef92a5b530858789b55859ced534fc6c2747a9664eb044e8b33bd833b4f8b507959b056f2708563855a24a15a8a094240c9c50d453a0af1b20427e4e77a744fb1d8208d63cb509085868939e50226d8ec14985b9de142b793a7446ad498909889028524e2249d778735bb056621242a4c9b0b33c96a4e87360bbea717127a389f49443d113ccb6762d67321ac124e9d5b8812e44d83c9027b32d1ac707b27cda1432d10637b064e5aca50f64fadea29d8bc0c444a16389fa041e6232d4288d16e55a24a15a8ef2dc1ecb777d844fcc4a109f30943514e95f4fd0f1fc21cf231d06ef1de26cef31cde439a42de7f1d0e626d8e3bcb74ea7d8323))))
(br 91
(br 96
(k 8 12 0x43477c3c2856649c5c28486bd4934fc8c3a90222c811b4f643cf1a0886cec274db1709ba389b9fc8d3f0321a4ac5a8df0d3bcee2cc30bbd4243481102204c243cdf250861bcae8b21a21e7b27cda27d2ab581887c0c95a5486a6a81a345952f4752a46a2d264d4919270d24648d42ef10226d2a2d4a5a0852a04529b44da54f64ec274e6498b54dc8d3f0353ca414137a06064bc424ee7b205de2066f206a75291d091c0de3091de1ee06a74aaec53a4a16a5d226919668d9a88d1421e29596c8dde24d3b16649c9c5396b1314a46895538939e2775ac8e1b01)
(br 92
(k 8 15 0x4fcb4fa4e516913f41165994d2204f9de9313745c0c8ba063aacd1a919ea9c28d032cd2a116ad212953d88b25691c24a58de91c5d3e2049f2ccaf22659a068b4689f12b3c8fa40abcad0818b93520612257091024fc5d5e2570918358d0344d233545a35261022cd2344d039aa3440ab54f151de86891bbe2a1164ca1a951268d7889a9df2d4355d12d4992344e1a1cc9314f237788b0f2a759a352301246599425048d284b5a46f18187eaba952cc164e60a72664689cb4fd30913aebbc48c345f8953d8459651a48cbf4f83c8c259a0c0e523c52d28491bbc8983bbc64613e590ee6f93c36022b28d06f22cf63c445e6248d17789d53f492128ba562a9d)
(k 8 13 0x10316681a74818f144cef09d28ef1204f30353878c0c475e24b4f2efa0848de24084ad0347a0c0c51ca1958a3cb41e68f2ba0a3a1571397bbe12bb22e48dde21ea3a6e578190d11a3d83887778c3cbf2b8714fc0c4aa2e0da4ac8dde0a14c61e7b1221c4da8d27e07154e92322627e470d10d11a4ebc646ef8090d2462548b87c0d4e28c4e91e7b13b2f0789dd121dd2244e830d04892b3f3b90fa08255e2252952fcfc7886d2553b0f24e878952d73d9f894a56be8f3dc0c0ef0348881a268f22695886cb52b22a26821571397bbd76b5)))
(k 8 12 0x91a267793f3f51546d1327e13a78a2a7b77c8d4ec724687a3225efd638a9cb496a8e4b4792765e0850e75188cbe131377aec1df232b8ef0d335ad9353f421646efa39014541232f8aacd13236899fa77d1c4da32455df234e9531deb313e59c6c77c4c4648d26e9e9f8452346977c8d4e464464fd97b1ca19112232da986903bcc4d34789848cb4850623b92b1197bbd76b514e5d8f11225acb41e28d80859cbe2a931174589fa35664fa9cbb9a88a94eb3059cf54f177e92d24648e5ab508b15f39489fa25b0f808578af46c5c4bcbe2a932524a4ad89a2e25c1a65a4fad646a70ad4f529a987ea534725a3b95b2f89aeddeb9))))
(br 94
(br 139
(br 88
(k 8 12 0x6384dd961a9ac24f50a93061a0f6832cc938482069348d069d10632d26a97ac3c26c26c9384c7426c4dd0612f54ea842f88d26a96a555e424ef4288d096a55370928246843d1a73a8bd4ef4e88ea6b070a64283a90a8344c9ea0e5f9ac2405f46c266e43d5138bd552ab20627a4c53d63c0e5a2ac9b13748e3629ca96384f5456348d1327b3355cd6120af4693654a0c4194e19d5627cab32d5204f9ea0c9986fa99cc46c8d370908d8cf234d89f1568928e99a6c186364299633cf506ef8692949c5493386a62949bc262949ee0623527212a9418469530939d1c185272a5064cd2743ce71110957d3632d5293c8deab5)
(br 83
(br 90
(k 8 12 0xb3060cf646506669b1828891b2de828927a9a98e26cd113a1ed8f3d07b2dd372992c0c345367796e112c111ad1868d19a93511a9a9524cd035bcfca38ef8887340d6e7911a8d9033db467b0904ce8271266c14d96515534871306b32d0c2b08691ed833526f292c681a1a294779bc39956b799d05121ed3368bf49892340e8211a86d053128311999510de528fa235a257ca8c45129b283272a487888cfe461b46f1ec84841989ce06b79e89b0f7272dc19cd21ecc22667320ce288d442268207ba3d04e24cc8350bf652f5)
(k 8 13 0x27a31c1aea29d92c0c4ebd42a468a161a9a89d7ac2424cce4ed238d88685540b0477a74f6112438f67f11b43926a90895990e274f62830d49bbc2760684adcf209d40a23030b324d0b091525453a46d9af546852cf44dc946688360bbe530f0c72565a4f454a064a11d4ea561224f1b24a9d31c0deb324e9e554a931ca5448730e6cd0f69d68cddfa33490a129d0ce3d9295b84ea34a92de12475330e65b830b1d263dca5fb371021ecb74ea370f7aa840f67a9e49b84896c7dfa1367793d5b8ef428ef2dd2b0911a5b90f2dce6f512a9291f4b5413990afd4e83cc443cc3c235a227f33a0bf59aab))
(br 78
(k 8 13 0x77c345ba0e8e826c39adcef96d96120ef4d9bc4de3a55682930e6073b0c766e4de82b77e9eaa10ef4d898bd460a830d2b2a093657bf4de284398979ce82fd2830d5bad416f41868852d4af26c42aa44352a5aade124bc54abdea2a4968b7a09027325a8e8671ccf5a09bc5050aaf7eaaca8a1a849ea23afd12547429bd446a3afd49b1c9b50826e830d494869fa6124648cef3f53e730929ed367ec0d6a3d45a9ea4fc4ab453652dde3d5530915299c1cb08c2399529688d26673a5bf5571f0610c2aba89820ab2d56f2d3360e03d9fcb7aaa8426d6ea8c96062aca11375b957210831cc93b44b59856a81d45ea20e9507f2666f5b83dadc154efb29ea933081fd6ef581cdc9b881286963d6825952530aac598ab13e8313e154deb3308b70de5bd047116ea1137acb04e61c437a84a5a6e92a0ec181ad5fb29)
(k 8 11 0x63a7c63a8420c7b578fd12a1ed0677c3491b1d36b51093d4ef3c9130799cabdfa26cef242fd42868bf4849fa7b267075a9093f4f51eb2f2670754aac32d521530963866ae44960647612425ea40c8ecddfac75083c8c2af21215f217ea143c8f5345facd11aa090997a0ea955840c77a06af969e437953578954941866ef550bf404966e738e94afd50b048793d26c494bafd26ef5508408f23d54228682fd55b365293))))
(br 145
(br 90
(k 8 13 0x10316e4b9331326b4dd4c26dee9f12e40d36b104dcf5ee254a707166c04ef968a949c4aa92f729deb1b1258492519a8184f9c6a677cb60206f4d9094fac421cb7a9887588f6bb16e3d93ea77a9cc4b64e778bb17725848336a277c9429cbb388bb1ec9f4d9df2d8088711a7b0669853e77a6deec714e5d96227f251622be85334bb388cd9fcb6024f45259a449629b24aa97b8bb0a9a9a2452552b17a844cb497a5af777aac99a8e5d94e16ebb47c539635f07b5d963277a85bcfc13e7d3365b5f0b127e5b2713610e668fa9ba087d1551a2949b14a89264f6236714fd46021364b93e549122dc9f35c0426e9222506a70fa25c1bc87298cea7a2ac5df0d)
(br 102
(k 7 9 0x43c9f21a496522848d9ea9c31d42bb09f9491f11b3d1273cca54e2ad76f513614e99a6d2a0d71b29d4a2ea13681b4cfc4d956509732d28e9fa1a0e233a858e24c9f9ac9f9fd735192c045263a194bf26e8a10a52a9e7a1573350455a9dea1365fd4494972545573f0814d97ec7928a129c8d88d94a6c26e3639a7da2f7)
(k 8 13 0x7b4b83f9ec8d3bc1ee9e77b1e06a70a7778aa92b5328268a4aef4bbdc29d8e559eebb0af9ed2e1df3d2c4bb81858c34ab2a677ae45897e3bd560e277aad4ec705f63956bb808bb11ac714e494a7558a0aad2eef7ba1431c1ee9f0d538a77a8a1a1427c557a89f3f8d129d36977b8a09a2f71423cbd5772124a49606514f5162afccc929eb1f055d253651686f75452e0f6155363d56ea116e50e8a92a042868a92936c7112929ea4aaad770911b31cab7b85268b1f848234aa52d442c4a777d161a4248185c90e022ee127bd464a4cc9793e1334f27f3358d147b8b1a2a36224b155c25eaa9)))
(br 135
(k 8 13 0xb52a445a062a506a70a766acc40aec6691fa2879336521eecd5ca4c0e6f55a8cd4b602286af07b19a63a1a6c31aa63459a46d6ab37b87bd0d29084c950239d4d76152b919b291073d6ba928bb84d4d272f0b5a98730a19e87940d4d7609566ae6022065dcb4468f2cd0264712b8e701a987b27a92d4e06b594adc9d9de19a11b30bbca95ac043367697a4ec61ee46cbc3de5e57cf746ad4809eecd598f529c7795e429524b56ab1212485ea57ddebb077a14b596c06862a4b516a7aa9c4495a2a455214b5143259e921495eabb4a43364a2ecb50e2cd96c04668f54b56a47497bd55216b2d77bdea6ab)
(br 150
(br 85
(k 7 13 0x11b0b1979df0915f428a8abe712dd6a12e852d65e2a626e8e97a14a3a5eb514e5abbe3701038b1ccd09744ad60226a855884492f9989338cd44252a5aadd77070fa899074a90144d124ccafc4cb5226cd38897d4c6696a2d6be15e5f984713366b3320e8d8929849ab34448e2b597accafc4d1a19a5acbd1b24a33457a16be1c5010e32597ccd362cc5a9671b44ddef7)
(k 8 12 0x939266d04fa9e067916e4265e1b4afa5e51d2f779e58ebb22653976839531263d93e37a55257b86f1264fb1c3792f63c9602cd21a1ec8d81a0e4044acf703938b124f0111a2e4c6346361a2b393bdc41d095891b8094341c399671b7bd1d3e31cbb13363c1c63877a4d7266c04a99331013bd0eb38d865a024ad4cef398b1042acea6935cbde5e9709f42840d8e9f336020e74311a2159ab37bafc8698e31c818b383cd67e4057e236a777883aec50d8e46c77d4d2ef719b0121241d763360212e63d0dee7b978938e240d375b0831c607470a1ca53d81a9c51ce2264a39c58e136b123626e1a399c4fa66c0486a7a46e8612e389ee2625ccd4349390a1052e1e59b1b59bdd3e089818c27d33450932731130d0e61ce4e0e6ef81a9c4d93226c9986889bbd2f39aed6eb5))
(br 95
(k 7 10 0x23aa29c45496a84a0c1566a47dea27cab42899d150325e55c25524bc84a369f5aac447d274ce6a296a22072546d0d5a92716f0310d5a94b1b66c0439873a1866c6d66484b309b42861668a54d5533355bdc0838da4ef55a9272a71b40c0e7532ce4e0d73b2de068dad602214a912746d66b511b54aadef55)
(k 8 12 0x2a229ddf0d17653b1c166f7406362027aa0c80a5c404f5af9094052e8763cbc8d8f58f820c7da3c250d24ef5589274fc8fc351b809271358dd0c344713dc4c21430a5e36b37ba7c809034ad3386adc2d489a77458f91f8d80e35199ad41e6a23ab35ea26ab11475892f5dc4c5a9eb1f84857916a94244296a4fd2154a128927e8f8af9993326b3f5a84cd134b9533584ac42a535a2842abe422dc418fa44cd6129faee0e11f9aabc2dc3e917079acfc8fd451b21a92a6654636b510d8f92516f139f9512a636cd8087d084c4d0a5aa2441d765756a53cf5669c49a829ccc9ac4c97acd6a31d1f0e33566a3457871494a74250a0c3335a92f08530ccd9a9b2364d4e64bd264745ac340fb012993638cd666475250a647d1b4493f83cd4869079ad7e26a925e92a1246d2f5abbdeeab))))))
(br 102
(k 8 13 0x45d4f41cf522e45d1b0f08d81afc4a94f8a9232530f08bc564687bd51a48d0f5592545c4fa2c991ea9578a4c2d8de0a99ecfe462472909591c348692339a7c4fe468f5a854a3cb92771512a5a89546ca61e49c45e525493e9fc8c59a7f0f7a9174fcb322e8b04dc8e7f0316a4fd36459664653e43d2a54c9f9331712b237aca44fe062ce1f3d78a9c5596a2673f7884fe261333f91bc61a2544c92a8f15392a043a86f4c95a1bd4a4cd254abc44a838c8e1a1224acfde21b49947ad606bb2ca8a929929258188d14e4951ab304dd4e4a54d4e4951b0387887acc1e52d14f3f91c355627c91037d04eaa90dea55f94511a28b492a4eb030afcb51349d233ac356b01)
(br 90
(k 8 13 0x94cad1710f65c0c87a46ef0ef1353ac0c2aceaa99e855c551a0e6ef11a57c992fceb039689993f51e5a7544c224a99ad7f2709fa4e7727ca93a84a93f272a4d72386c043d51e7892a1e28d54947123479e33f2470f8191340caf8f54a88d54c8e1aa720647a5278853646951e24bd2b45d2339aa5ea0fa8f25423d2b039692d23c3c41ae464f4a88f54cfcaf14554646ef2460e70380afe1ab121e4788795a871628f0faab13d9fbc55225a9521ef115a3692d4c9628f81843de255c9447935255572d778a9963270b191d3c2449b3a895588b12d9135594111e449222254a7b08723d523d52ab191cfc89bbe1abb)
(k 7 11 0x2ac1773358bc48aa1248c84afd522470d13f549668d78bd41730f173238a8bf21e919238ac04b15484591b1523a4ce1ab178a942468e9eaf1548bf1eaf1589091265891b0f2ac549032e5161532384afc29e99a2ca7909de2c62ef18a8247153d51e2131540a84424ea7a9153d64214f2386a0643d2f77bc430861848f18691377aad76ad))))))))
(br 129
(br 127
(br 93
(br 106
(br 140
(br 158
(k 8 12 0x44b34b5246d103489d2cac43e8d2f15a85a9524ec8da228ca68f148646b50428aaa92d49d91b46fe830de4c8812cc635f84ea42994b840ab49d15a40966990dea978a823c44baf420d1220d4aa91463c4f6b35a82a5324ea0c4e89d3c4b5569067b21e972cda3370a5549162d68307f31caa4e99af143d32274991327b1524da944e952484f14cacc58a2278a256acb03ea65e2668bd07c9350655102a5548970419ecb34c8b15285ea652e434b56a13b1a89ba0cb2b34fc2d4c721c8c6888390be53b25)
(br 168
(k 7 11 0x8586885688855e92536ac48690d494da1bc8b66a944b5e21a29dc3422612bd41aa4929522246d0da87aa5e22f46d5884586f22e9a848a91b4bd92d4ce22cc929b441aa4f93084b9073f107233e49fa47250419e43d9c47f4d68a7468952909461f4fe658689ec8698506344bd9284b53b90946bfa0c41b2c95a469fc947e097accdd3b24b3f25af926e92d361e99)
(k 8 13 0x9bc245289d2a6120f34d05f5991ca2937a6a6a969bd322b49d68bc4344f60993f91e1c447439b4389a27b9f89b2743d87b184de995987b1bc448e28752ad428a96a6468d366e13af116a6d264e2971463f89d3368229496dac9fd4c2649d5994b3b19a4e89d63871369ed6a4dd4d146a98c23dcfe1229b3927e7ca9a9d68a0ca08d10cd4c9a2671e41ac5f5697b0928268a768a2d4d12f6721c44dd3984a043a8834ec8425d6a4eb469a283214b5f31f)))
(br 91
(k 7 10 0x1524f54b250f52255258cb44f6824344b513119993d92886a7aa2aa5a279084ac522212ad2129d3cc149e88989a4226c4e9ec4da964a8f92513656c245493d56b4646f124a8888f20c9b9189b5284de5b110be31a4654d5596c351229410544a0c6e3fc8c122831ec87a99474d8f896a1a2bf2d88a3e890a988a42a50fe1d5065e89b68c8e7ab5)
(br 84
(k 8 11 0x4ec8416636b442a996a325137496a20de4cc8c899ecb450444c465a484a0941446bf2d9e96110ec722c2964286a4a9924a8690ed119621a92c8d1e6fa89e492a22505114240fd0ea6cb51222c8327a6f13d96a4a87a1d662830d1064391b3f9114851b37cf54a1414867a6897c1c4834ca3c8f83cc867a8d95a7f17a9088323c9b928a09561a56847a37251968dc867a6f91ad41519192c3689b52d4e4a22248e1345569212a23449b4ec969a09d35a648113240a6b2110221c90a64f2b32267a4fc4387920d3237acc498ea57cde3dd5105f51c7cacaa33d4cc8e5af1)
(br 77
(k 8 12 0xb1162bd14a4849dc953a424850719093b47d1b92a768207159a64b196afc8692b8888fa7b5f9090d2fe7132e5a222688e2b312258a5e4ab50cb9589ed46362cc2467f51928755444a95b92a5e3f0504ad453d9584e86d58a5c5893ab32964a4ac4ecce424ec40cf49da7b350a53e93a494db518d8632242764aa58fbc42829696a75868d11664ebc64a0b53a8bd588a34ec95ee415250b196a722c61226a997899c7886f5ab2c849624c89931a8e3e2c4d1196f10b53450665c8478cd4589a23456a205e36d9e85e9f434b44488f29917a6f25a8281b5332d20a9d2f64a86ddc2661a5e8d14e8fea323)
(k 8 13 0x27a32c845ec24308de5897a2e4894ccb42c2379e6420f29912a5e8dab196c3c225324b4911255ec2563051664c89524a969b5623d51152bc4494994894d2b4bd0ad1fe7a99908bd122ad8483090e8524418522ad212b1162bd0c2449167c832c8448c36a29996896ac466a94424428fb214c840912cd1b55a48419e42a0946cd5298d7e12242512a30973186d59a642e9253686d3eac45a4e21c6a2588bf9092b2fc8988a95e22c4a526428d6265116446373d09098532ad12d8691b8493b22e22890f60db1b1ed0e25a66d0422ccda78cd5fc84b111b84a2532113110f66d529c4484611213dcf5321228317e7106d4cae4ad4b8715953d529090c2389230d0bd4b94b114498d6b35)))))
(br 88
(br 90
(k 8 15 0x21a711bc9e8a9099a3ef5a9a565a2dd0586a1c5e8bd4b50d3893d6592a7f03f07e98cb46f4191b4b426e5b3124a12b5d51e0a8689b24a82a867a32ca312ab796cfcfe1467d20c4b5964b64a9b12992911968b78291b9aa5420c7125653231369aa0a0651c6b3192b2a9ade5b31439b40db05ae8688db059e851535849bc875e887232f723291c261a0e23695220d8e6f1068d91e658a951a1c20d520ca8720cdab796a241365ba0c7f21cda21c3f8de43cf50d54a943886d24a1b65b5fbe8870e2c70a6518871c6366d0878d91e21d36bd9a90d17e969b454e5abd142418e2c78c8751bdde9712d389534452a2544b5324b52a716382950e7d1299fa632d13ad112e4eb1e321424e9b425b1194a556e7b)
(br 130
(k 8 14 0x29478982ad27478912529f44b55d4884c58e36967511663792eef2dd3a2b49d1b4338fe36a55e29914a3e88c9df3d42a5a0994d94a6d0da529f5e247c9e86728e7296c8c36a369f8a391d444fd23a8c649c93fa8bbc3d942b74e89d26c8c93697136bf1de2f46d4d9bd832534426e5a14237a368cd1c51646449831f568b32dc9e8c18fbbc4c4cb48c8340c653a4fd471233789b126ef4bd14c715f56e7a5ad1ba389722523a89fd7b09)
(k 8 13 0x9b1369d28294a4aa5a88919d44e952a58c84dc8c254fe4dcb42650a2129d3a94b194b84b64a3054a9b18221ca89bd4aa95fc340ca44cb49da8898cb52554849a1484aa43e64a9d8c868a1292a6c32a4b0f28a84a6a3048592c6420d0a1d61292832c9492c24fe495372d4b843d2d4dc948c8979284b951919566b0950af426c9d284c19184e9829b09d1f64a48e1aa95f8a8cc4283514e98325878c123625c952cea2489fc25d2a9b2dc449f2266c13e57ea99683e65a9103dc94835997a9d3044c89ba7e5ed464aa98c82dc7f4ca54c146c4aa37290b72a53a2a4fb250a93e87d92c65e2f5)))
(br 94
(br 124
(k 8 12 0x29c495829b25614e6112ac18fbf488a4a137258fa844c8c1345362672127a8fcb52550c8c2dca8aa445aa3217a8cb0a732e9e106a9106b799cc44194e285973d96894cac99933259334ed2930cc5fb0f27a9f8cba78a8bf4cd1faa5246898a16596b41d144e93b27642f54c8a114225ca1a29b42991e831fa44441d4c41cee5a485115ae7a851234f5067ea942845763e83a9bd54e13d91a0c5449d98bf5a24fd2914290cf64b19)
(br 52
(br 169
(k 8 13 0x60a132515b116c19ac844c5098f909928fd2de42b51217a84256a9b9284dc85090c1266a799e4284a8418cb726e42b59ac8c16f3d90860adcfd0f35192c3ca898224a9b3bc60bf52e16f210977e936136755bcc56a26b232424863e496a34d0759a8a8a6e4ac150cb422d4a21c98a2c4c523908e268a6d6a47d514fc4dc8d421b46696a42a2451d3d544da9b1519188544a649fa46a11394c56a57525908a8cc5faa541921243512120da6790cd46396a53642535432d262fd4bc64a8a624c4a1969250da63c644c4deef4e92313b318481bd366d43d824e5350834dcf426e7ad1083315a9354e4a524ac112d44aa22d5254ecc5fb05)
(k 8 12 0x7e99c94c3c94929a3889216a3052d616b3130451e369731cb4496725b9211b5339ac8c9b96a87892a8437a46b54d882bf52d20a96c6c415fa674b92c14a4da15060c6851de4d93331b052e12a8324642a6c26cde5ba2c975a89d1126095a8f0895aa6c9b8b50ef60cb6669725d947e8b592897284b59690f1237aa4aa124a5b9fab54b652243554b47ea429b91b212b791a842249b90ad66a183394fc3f89b378fd4b907470a6459063f8c73f54e2253a0c71f495234dd460a26c790fd5393a4dc145b92a4e88792d5ba2536b521e4d6464a5514c483828891369d96a5eca610d14288ca14798789b2629d8292d42496a33214b9353bd192dc12e5332e3220ccb4d89d5bc844db456b3d))
(k 8 16 0xa92cc4867a9b8a91e68ea513a23c83548712a49e9e54a14f96aa5830f079598811e583050f2464714e952136715991908326d5226ea3da4e32152ad48c8a1928a105b119683f642b543c3d5099ba7f190b588884a0c77a84b5a6cb48c91badc1512284889422dd5190c3c494fd4186f20e428891f2a26f50c654a04d9129d37c1482905929254850f1deaccce5aa160850ccc5b6433d0831b60b5105acf5ea92aa449542242875a9214248495506b70935096a2433d544da2433d4c89098ea2d44688d190cf507199184da844591e4dad4548c74e86d0da9d8284c91954a0d3711e4d9b56b310fd9085bc856a0811c479aea4b212a2fd083669faa12621e62207541d1ce250ad6323f41e66250ad60a22210a464f271286a3254861ea52a227479828494f293119485354b4a8c94de3aa3c8b50b04af53)))
(br 82
(br 124
(k 5 9 0x1e64243c4ec6582f512b14195ca61e44ca7276c18cbf411123ea89c4ce49a0e3211f7ea657ecd)
(br 160
(k 8 12 0x3c49d3bc3bcbf4293a54c341e6424a48dc7cf578ab490a1e3d45fc3505b484b97f0d5c82fe1a7d51b047783da2cfa2dd3a2dcef4d55d1367796e2e4c63dc867a868a6d943bd1b2bcf50d54ad41c4812fe4a2de7a2fcb55185ba044997e718885099c444de45a4cf616f2128c9ac452acd049cdc5fc86a251e364851946d332325f98351a985fd449d46c53c972fcfac12d5464650f17f2117f1b17e22d42cd1665f85148490c6d1211b90a2d42b506f8daa67afd)
(br 61
(k 7 12 0x444f509990a52fd1514a5fa3bd9b250c19a89aa52cd50c8c5b850ca5fb0f1227e9354a58212229c9988a0c9ea9a9493d4a66aa166c64147352b5ea444538df2912b4446fa8a5325232a7a4b356691948408b32ae63e1d4898dcd5297ebc47e9e21def127afd5c85ca2c5ca9d830526a2dd19459192dc508fd78a2cfab5)
(br 169
(k 8 13 0x8fbf4546470d17e5a99a7ec847897e6685b953215ac947a9fa5aa4a2d67a0ce65cdd3119b511fa4859b3d3784092260d7490aa33d4c63f1912509792c8433643235087ec7c306660cecd4cc851b0a16695260c957e1fb311ee45c856a2d48d91650b34c18c836bd4544a49a63e2d636fd1125fa32cd78cd43a85ba2c6d21ea99e89bad45ac661a16ab71171966c447893109b4ec958226cef27a635a8b54651b0ce5fc949327a4493a6f7e829c8ba8b04445319ead4af05)
(k 8 11 0x1ea7e99b0f0fa204a992afc0ca8b204b97e89ad3cbf66bc48c93d948592a5359889a9c4a9789470e248bdc236919e9728b0e24ecf34d13645ca6424f4779f4a6aa438b3622b524a48cbf08b66bc66a0fab517ecd1169ba1efd948fd2d60a19b25060cd5e2fd13305135908fd98ad5460ad319df0517e828a12d4bf94bf5721363e97f4d15d5ac1417ef19ab362208b2e5e2fd17e031afe6b1178b348c89ea0c7f27a6f5989dc8535236659bc277219ea22b7458bf2227d31ad6ca69)))))
(br 90
(k 8 14 0xd13e8f30509d2f9d478a624488720c4195e4625a890c641c8c1d4791b67a57a68225319e9b496912988ad4c6667588d4c23d32152994189e8614a52a999182498c969fa7527e4593a8493d47e5a9944d046892d368830f53f5094869a3c5214266a2124ce434d96a249fa9a43d2d989b4668da2565b234c83367e0b5294f531969b4a6a2622690aa9895a26a751634b66e9d82d4d4569d67f298884aa44d123e9ea84488a13687d689d4a093148e8a2b50d9f89528451d35418f850b446d9e9460a7b)
(k 7 11 0x1027c942fd3d4212a33d9690f2a3a087b1166511f424f6a14ec1450a0a3c436c14a09f282bf52ad107b8282551228a96a9cd129a9ec24f7053c83f513410a2a1305689ecf950ab4a08959487b8892d7c8f925496a32346467ca650622c44a46a715ad115a9aa0456c444a47ad3535448d1254449ea4f5a28391a65e2cd))))))
(br 88
(br 90
(br 101
(br 61
(k 6 9 0x27486a6c10d6f3d27f47136f70fe1fcf7468f5538f707f91ca5362465b1fd1f5ba5446a7a21c8d8c8f721a8cd1c21d0527a95362467f0aa9889d2960b3d5b9b40b67a9551ac7)
(k 8 13 0x1350878ccb44d88c85b88cb49ac950ef707f5b9192b32d43cf4418838f843a0c4b68e7b9dd4627a8ca1d4e494b725a874dcc47a91b4260a4acf523705ae894bd5051299f9ee84cd57a22f0911f1b1ea84cc4548da23c875ecfe7a0757b919a39c44c8da5ac8f2b91f5b98f3196a240af3d147471197aa6a92a1af73b87ba8c45e7a5b548a326c8309e9ef694c5464e5312da1cdaa5112464de4650e46412b473dcb68d3bd1e0f713986a5b47439b4448f721b47439dd4626a9290d4668e1bc779492c86a328fd4d36c11466388326eb6414bd1464d8965b8f55489b5e9449f9b4fe0fe6f2f4c710e14cfe6d538c716e13d375b18ea725a4948d4f50d4b4a27f948b70510a66d5b9fc4d9bc8490d6095f96a1e3f23))
(br 77
(br 34
(k 7 11 0x11929a364f50d6893d5bcfc5ea5a20b1b11f09ad87aa353d1ea4260abd25694c345ecb67e892327a894d7495a524ece61aa503892b29829ea0ef334e49dcd4258719dca61a0e73323c435199dca65ac11ea2f49aa8b1f82898bdd2947e5a4a4ef8691b0d18da9c9cbbe7b23)
(br 190
(k 8 15 0x2b652816f5b54e0a6d05d23eb6971a27b9fc944167e52941415a31b1de53a5a0fe9faf482b46363bd3b2303066b058dd1c8da22869410bd4babf3f46c8da633b0a0d5e372392bdc849254166291925414f72754b1f2363dcadc6d4a46e622543b92db6c342971b36af4a1882a1f4530a72d19f9571b4496364baf455edaafa72d19183892b050fa1f52a5e88721e7736c94aeaaead85e9f54e1ed2a56d6d38c358329)
(k 8 12 0x13522e8d8ae9b438af6522f48ddb63f0515d98a52f52368493a46d2377cf49891fb689ea633b4194e0b6b74acb44a4f65b836cb5235393950488cb5232949698329388a2c8ddf0d17a9ea1a2fd0f988389df333de4624af760843d7b3113d4b50d4f8da23c6f2ae8727d7b2308ddb60a9a95b86816e766d2f54e434bd5764ac19490924a82cc48d933848a2c95ef236888d89dc6def2512560892cedef5d1ea51e0a0f73b964949b491b464a9d0fe24ad14ecf47b93960c354a2b)))
(k 6 10 0x2673f2948913a4349d3b84ec14899194194f2d25a464b79fc34dac910d388bec952d4d48ca9c5b88994f2d43a24da4944d65a4d61a71112b73b905435dec1)))
(br 96
(br 130
(k 7 12 0x10f31c46a4c24c9b28d4a254da1dccb0caa316e8ca4c35836986b61bd269b4e97a2cc9b1461235b4d95c519365f9ac4e67655d0f4da569346c944d8c251a9c2d91b63877c4d1b17a1bcdb195385693a5e8db198483b91a235461c48d4996c8c89128c3892ac7469ec5198e28c98b1d1acb0b69b8bd1c13a972fce24688d5b8a711aad518710da4e96cc729c46a8d96093abc94378b65192536a95371f)
(k 8 12 0x9b109599334d87d65a348ba124252f3516616c998db2343d3611a8cacc94a1e9b4bc942f4a5549de8c92525295232a54d892a4432cdea505b2450f4d9467d11948d0e5ec251a12b94a768d2dc4a64ab30a592a6d7e0266abcecb7294d9f44d8116529b4e92946c941475d4da95930d10d17b250a33acb5528c92513392a1c99a4abd4d93324a9aa5a8c96e9314a103253ea6d7e19651c64b7133568494cea1cccfa1f54a9b649350a34d82da8c4dccd414ec945498e99cb5e2f5))
(br 84
(k 8 13 0x32c97125465a24c8eab316648d96951361bd96107194e426c5bb2d45a2a5092a1ab38783453b314951916b4192e45d664edf32d12e4b566f16382dcec9ea5b1b0fa6890d4f54a9b5f92545c8ca2e494599f2991f2a3c5e5a8d09959a46f165bd413b259ea1a32e5a4249d4b51f2464fcd12756645cd152cf63242428e4659b1c919664b6122cd32cb7888dc946f0a395a37092649ea1ad14bb54989127a9174950922e84d2e320b6a7468a74b92509919e7b1914e9724a4ba3d3624a1eaf94ca1319112495f248c6b53a3596bd)
(br 99
(br 101
(k 6 9 0x4249d828852529d8ca0c5992d6a9235e88c8feb34ea8416698c1453bd65a4887a89982acd3a8d25a598a71472aacd1a43dea48c968999eacdaaf1)
(k 8 14 0x1053c448a5a788971297abe53b4b1054b49d9890543482a749499e4623296bd5f33b082a54da448d52f531a1cac1e24c523968d184a360a15b78a124d345aa11a913c5ea43c7aa34949a3192a291ab61df5b94c153a7b14e2762625c7a94282a74e207b4ec143c49d91b55de12d27509989090fa848ec830b6a791c147c8f9969e2f546a8c958f6109329ed1b1513d93b51ca314e7b96853a46364acada568dd1e128d82853a3445c539365a851171ec8bcb4f746bc5ea2448989948cb496bc5093bd5a2272d0aa96bc43fa33096a886a3407b68bd51b0f03da128d86c8c44d293f894bd51b2d0d56885464af594c6494a7244e324edde15b8b95b919ec5188b9ecde2327b4cceca7ab656e471ba8c153ab3))
(k 8 12 0x10d354508f546b2c4b5ea86b247a8a0afe4a3e4972cc5992e2cd7e719692519659c34f54690d28b250bd92c8c49491c257b2d4d820ccb3ac3484c945e8a5106b365bd6329d17e11a8c8b9a1cac7a905569ab1b5984b51a4a55ac94d86491a46d4b0525246846ace5a091cb51ab365bd4929364b53d2cd9616636cb56ed55181965bc8c8bace5a26c6596f2325c22e6d4da9499ace4ad505b9284ee4a237574ce52b35f846532b365bd45193e4092a9f8b727acb4fcda4b8a326d4a3bccb0de4cca48d89991894d75511be1f3d59c153af1)))))
(br 123
(br 106
(k 8 12 0x22244516bf04bc951145ad432c4b52e4b592a35c8cb25d7a2232d1464bc956a7f04ba8466a9431a2c4ad3252a8d7e28c44512cb5acd427d7248c8b32d7a4ac8b1259c87c9848b14248a665a84a8d7e26a688cb86d044d4d1a0bc451c244b94629597115aa345e923638b54589712b91b1c96a7a308eab5518f93c45292d44ad596a9068c8c789090ead191ab58e27492a5c2a49d92c8d7a0f922542c70574c94aa30f93a9255ea757e25b112433d21290c7c5b4eb0d03ac8e129092d88875869c45291144b2c5297a1ed239e92346c346861eebe973a89da94689ec6897b234ec956a9b)
(br 94
(br 101
(k 6 11 0x3349d14ea93049aa4a1526698284cd440c96322ccf996a8429d82c909b6088722c9b3492d23c2863288921529128ba98b307d96a244db051ab5)
(k 8 14 0x12d1f284c8c6888d53871344c135c643e5425fcec424c746919234f927492d0d7f2b0a53e5426484798d6a44466a844b50d4451966b242854ab54f896a425aaa52e2a4711522d51a9725a90919a288d4644ee42a992be57e8b08d918971fc25c7f06d4b8fe5aa364b1904ca5e3343958444e34316b3524a9692d889112d66a4d52d84a3412c25c992864b09b5c65162fcb5cb44585acb5254f6d71908d92a329ac8e36b313a0d63093b2501b64695a7e6b2764b196084ecb48da5a3049d91c954246492c8c8d09fc64afc8e4af94b89d25a7aaa414a9f3e5521a41b5a28d1a290be53b255f8d11c4c10ae46cc649491c84c24967a69252849258c84ec958218496a26228d1660b6715298224b1b91a7d6a9b))
(br 100
(k 8 13 0xb332c5999645846a252a1c45b46cb31ec44b2c44a2cdb4322290a6226290a8c52e9aa74588911a6d0daa76595f4a448dac4c90e184da7b59c648882b622f90f63f83dc451b46ace5a29cbf13e29516538a72d65ab38cb3460a721a2b514659b06522d4b39691f4acb305368a9d3355a52894cfd374ad6a8b0a530436a9c95a6eb35ab2e330d03fcb44c56a1b49596a35464a459cb456a522ce5b438d8b5868a314e910a759b3429a6d53b04388c22258229d6611271245160832fa8ca71228b65ad632f5)
(k 8 14 0x1115f88b8cb3420ccb146345366594ec112b6091923546132a3549254dafe1a152f132c1369d2a5a2bf0daa18c6548a78c9350c741519960fa86d449d4db05ea28c9b27a50e524a536d10cb9e836b2e3213d4a4f7436885b18c68ca536a728228c8b1ec9b32e9a1464d8f72127c8d8d13dd067a7523216ca322ccb1a27ba18304d13d93c50da2574da743c44d226324842764319a084db449ec8652f51463451624a8f28d3623353505960b30ea9b688ec689827d3dc356a46453ad429d6acb22211b291353da6f115a846d0446ca5112373578a4622d1b0aecb13716d1616485688a6a2468a227513516687295a9ee32b32361a25b49afd9aa5))))
(br 83
(br 94
(br 101
(k 8 12 0xb51fac14147c83699ea646c643065a2d48d16afd11aa9c16634b16a609050c6b5448414da5ad4c5aa36333708d368cd2d4fe16a4698d8f231422858e4d450c6382bf464a6d1960850d37b295d6a336221f244bf49d22249542cd0619888988ad51b291f206316e476911631c3d1a18c8924a9a8b7233e5422228d0aa52a859a10f2fa467c912790a8c150f4b6627c83e6a261206468d082a7e467ca858e09b2dd12224c653d4343e62572b61b67e104899884467f3745831a258f53089309434d51920831e5a8988a356b3d)
(br 77
(k 7 11 0x21e891fa8ca5a4ebe42471b19cda3e53a8d32446a5cb29313d5f209f9fcf4f98c92ea90ce879333e52e13f2921e184d23d5257c8318893799c92adea73364b0443c44a6268a3f5318e2352e25b3d8798c8fa52c1a1925344631119f9093d431c84a9c45121124592f5368cf41c4c725cc618471346462247d60ca6362254b2530f060ca67699a46235294f67e5b0fa449cd6eb5)
(br 69
(k 8 14 0x979ec948ba3e47bd44bcb454c4b9f33d41c643e50b0f2325b8c941426ef541535a9c64b73689bb24977e8509928cbf4a5c3e523f48525ca105718dfa2256ec999b049ea524f66a96a3609fa5c6c36a34529f2948a522442be67a838c94313e46d2c2996f3329e449297aa331f64b34a1843ca6889a28d2b9353187ea2498b456e50c989a26093f692341b498a0e32154a5cc56e4bd4e3e1a3431a2b7233112365246ca59318f85727d1e2966d27e4f8c6838dc642a454a7d1e18ca913ea18dcd40ba42c64822a4898890f25ca5a7d421a442a35a3430898882b8d2899888d121a5a948968ade7ab5)
(k 7 10 0x11a10a417c99c2853e48d1a7cb345093e4c51a23296cc5f2a913e285197cb04549820a99ec65054f89a9eaa93351b4b14b8c8670ce8d669824658e4b9ac27c8d30427488cb51a4fad4a63056e1928cdacc1359234648d3047ea868891ab511a0a6889a28d5acf636b3))))
(br 100
(br 148
(k 8 14 0x10d26d829529426c40a8d829d1334fd3626cd1a192d8c860a2ca1acdfab51127787aa2d6ecd15a7a8b3668b35a9720b54da330d15a5abd45687518d6afd1122ccc13ab35474119a1a3435a87a98e60ab43f58263a7459b34598c148c4eb4536b530836d0cef31c968fa4b686b5336222b572434f50dab50c78c8954da74a186d30632ad16e224751b632cd11226d3a286895a82a99ac156bf5467b0a57e84da54a5608951124a96c3d9fc2b5ea52a2d9a639191ea8ca2c3f4b630a229b5aa7c7a831ea2f57890d494a50811b4b3518b363bd5fa46489063c6d66f5668f134468a5b4309ba7f0dae830c449196c648fa321c4f12c8711669186bf56a8d)
(br 143
(k 8 14 0x2dc4e9823d6a2494f59c8952d491ab4f5968a6bf43a932f51233065a2329d98c16967b11a989193f5831b0638ca4a3bd1910ec18681d5827ccb477c352514b19668b512d495827514b170c13a94a484d15ad35fa131a9a6e4b531a5adc60c6460a2e4e52da6bf5ea183370b5a696b54d832d06d6096a568a8dad3b3182a2c3f49d12ead7884b5213c4fd3d9d47abe58e20a951ea82ab45693afd21a7e93aa56083e91b250c72d16e892466098437a463da747e941869531ee424344bc95a2755aa6c4642554636c144b60a52bf58215c7ebc444a544492d8c9b56acb)
(k 7 9 0x11225acd469bcb706d2cd1aa5a8c336d63f5466b0fd8b8ef146fd3a8519650e0a56099a12e752256a59318b51fa668889a56a893445a99a7cab56e8b07518e4213a692364a087a8cc72d495ea4947ca2e92a42637e8c108760a8c0e631a256a2d49560ade1a9b)))
(br 82
(k 8 15 0x9aa2dfa56ae447d1646c7b20a4866a778a5c84a17ea2e7a02d9bd1b1b13da19ec4f48d5ba8623482a833d8d9434ea6c10e3187b82cf5298c9de11b290ea3692134cf56e5344bca494a7b05a1a2da211a6d26e8c89b436824c4a18293f1fa4866b370ea8b9311faa182d2ca6931486830f9e8a5a1e5095e528b65ad427a94a0c689214a53544bc44a422c6d48cf51acb5b83c93a5b22c469118c8b7235a32911b489a224491b4427cb222d1b16512838c9432dc35ceccb8788b1fd433d5991b07f949eccb0f19a94b45e82485414466623652e9b2144421d067a057a5cf47894319106a5a32a1b46528b5ab347aa868c9057e9193bcb7458fd20a869fa414db196586f3f45b20a7ebc4b507b82a5d364d4fd1de2d4f1505fa5ba2c3f50d4961e3f5e20fa43a756a9b998414f143dfa9b2e652c1)
(k 8 13 0x3048cb3408b2ce0ab94e8fd11ad13d4344f5469f28b32d521e250bf4f5116136612d89b5183da853b05608f9095949ec4aa7acb1f2948a9266328312a0893051627eef2b4f665ca4ea4cbc436a6a9494b519f24d56648c893444a9a3293d94b27c77c651652c78cd48cc7c7e9234889587ca5968d6683c67acb05f224989a27b8f8d19ed0426b5b459362a426b37a99b59622c9b99c4450428d16b6224c1a189f07f98a3444982344f741a58289e28911a6d27e1ec8d45b467b0527623495a58890cd3a9113491ad120ac14593f305361ec890751a5128b65ca56ab7))))
(br 78
(br 148
(br 91
(k 8 13 0x24c334f5a59ec9b32c0b2a318293958933d88d3c596081519234ad3b46b0537250ad9eccb668c1255fa0f665b35ea334958952d936fd9987ca8cb316c508868f9ec59846b34f6cb040c14bd60a6e4a6103d5f2bf3259a24c102c99294a9b609f427cf95196623466bc596990916691f24a82a6d82166102f57cb344c481928a0c7e0ac15f84a94b3db3421aef3292a17f1f26e4a1ec9f82b059208294a4ad2c9b2971f7eb041ec9f82b249994d908b21ea89304a5a58a58fb35e28b182254b612b4b47cf62242946944bc43da441b662711311124ac16964c5058fb05161426d0d246b047b0f64351a2357a710f6954d9232f42b8d246a2416cee45a9410cee1e2c94a9ed96b5)
(br 94
(k 7 13 0x17e8b13345d251163fad4969b1162fe6648459936c15a81c52d4ed368902cb449d9c536a51213456ab30308e21c6769b5ab04af650fd908c20831fd66b538897116c9166b560a7c2fd2da19fa284d18c966465161ea92a8536f926632cb3508b36889b132cb6387e9c43d672d15a89313e45b2c398d62565b1ac8b46cdeb320a1c56a92a6d828d)
(k 8 13 0xbf7eb042cd1acd13626d1a1a3191a2f11227886f165a28d668489a2cd5f90513ebf5c85fa4c829fa4684fbf57ea322e45b2c3bd2522c81b29960713791668a361a1bc8b82a6d820de5b143689ec2fc9f1ece2788771ed82a30fd6094368a2c10d3b9c4c18c8913051a0aea318248a2c2bacdfacb1967887b11abf388770eecb0ee71608b6a1a710773881f9c51a097a19c4f72568a6d6aa50ef3f5725686093efd2357e658c12d45a9fc4957e3061a5aa345c96aa68f12e4bf52852a3e8b2d4508ef2560bf54624a37b04a5068ad54a0deb529449502528955ad9582571256094a4950d24ad15aa343455a20c19506659dc1de4ad105db685d196be955a9ed36c9)))
(br 143
(br 94
(k 7 12 0x24682ae417ef930497639ac64972233211fb314183696b6b344a691227cb9534b8d4e624c5f2fd5f83052ac92d43f662bf5ba2c1fc98a2d6e1828d32430a4246662834fb2ca688d4b8b59896526212f591a65b5324a8d608952a7257c91920a1bd92c107190ad54a0de91ad5a29b)
(br 82
(k 7 11 0x3c4b9087869fa4b9e2c10f17e88692392a6d82c913e2d87e96d261fa711e2484a324e8291c9536bf1aa4c6821c4c14869a918389dc6a9b4f645c609a22de434d2325bd05160d543a8c98a9aa0a2d964f53121a928f741106658833dc8536b5027e9229efd57516f15c8516e33121aae9e3415a892d44a8cc44589322d465ad058305)
(k 8 14 0x1fab924a22deabf125669ea5a844a2c5ab2d324942362e2fd32f57c898ae445898a35961fcf6b52563f52b4984a99cf64d98524a96d0c4697337297312d6ab96b4145b060ab704dd4ca69ee42514609f28b6685b946c10f668936b59284dab4b92dc918a98f7213469ab51463bca6c4d0ec1868971ec5b832c97a98911f4f7213456b4d08687b90d356a19654d163dd7c26cbf43d9428ccb1eebe9bd664ac108b1829b92be5fa0b53da44a11465bd442de5af126e28c9b4de4a2444ad665ac11de4d88b1ed6f3182b24324bf2d6422fcb5928ad2dca0ad60a13e5ba56a315a6497e5b96a324bf2d5a29b16acb0c727c6d18e8cc84d15a9ee9a1ac5bb2c5b86d1332b16e5a9ed460feb7659345b8bf2dd462fcb52dd360feb7659e42fcb54db4646152c714634536bf10e518f64daddf2d5)))
(br 106
(k 7 10 0x2828bacc5e8a15996e18f5187be4116b72ce26f116e518974ed662d8bf2ccd61665bc3d164dc944496691859a5c59a46bf091a6da2b517e5b89b26566f192c24285662cc2957e34566f10a592ad53631d5231c51ad4b377852a7695a8c498feb31925a97e8b0a55aa6d6f21)
(br 94
(k 7 11 0x2fc5f95c59484d66464b9828d1318792b96be43493924b314243f6723d66284d947ea5a1272b1ae4b594690f4b5f2b30fe7e92d468fd2628d5f860ad498afd6e8b1fa3061a294c1928aaa5abf242b50c125b242fc38ad4c9908c1192a592d4cae255251924856b651fa7aa1a25ac192d4cd222efd4250d16691849c8c84d355960c951a2630f48d211313892b2d495f29b)
(k 8 12 0x1093f50d116b508d29abf2d5169919af917e7e8f123426d7e26d1b0d608aa9e321668b322c9b5a8136d15a88ba6d82f511a2fd521034b2cc8b5b85a9c5370d05f96aa322e9b1368b60bf6827ca94868c17e88916a7ea1a92b047ebe56e294f921a8d1214959a3061ab705ad3512242b924abf52843c345a9172149582304b92caad495f2fd5185ba54ef06990c943be421827c8eb534ee4afd16e4b8d1528b72543ba9a46c947792a8760c3536c9)))))
(br 73
(br 148
(k 8 13 0x4583ca9572a303f5f2a127d7ac711a1e51715a26a755ca2d7e11250a7c3f916b35e8b92549f3444a9a2f9125346473b0aa5f8b3264f32b2b6928fa689ec224b37888ba3e7abe57e8b5b80a63d9bcf2464298ad9bcf6f145acc3cafd4acd09295a75255fa3f48d6688d0ea21f2b26e4a3c4a14abf4459a24ac9b0ee5992a8b15d48b451b050755f84fc94959a29546b356e27c4f9e4971fa929254fa84828adbf62e48c26cab0d999a23448798f2b26e4a8d5e850a0a7883698d7f3521e3350d51c6422cd18289597e999a26d2325fd761a2fcd166a3486845ab4a5c64a0a4b2b4f94b4ad7efd092957689b51a1a28d33a6d4ac1)
(k 8 14 0x1a297a689b1ee467cb542b59a31ccd11a25cf995a8daa286cd0d5a8a56a352afc6681d61266c8c54be5aa20a28c8b7ebc4a952ae46a8ad2467c9a28d1f25361268b555217e8b257232324ac265ea8b5fbe59ab72124c51a4b90922c9b508a1116bf668a94ac548a18488924af97ea6d8ebd0f58b8cd24afd3a8285ea66be44d5256692526e5fcd5fa8d12b518da7e84b6964dc5c26c245f8ee4aa2cd1136ab92b51d051b055b88b494aea9a54bd44686b5f941536330d2327884f96d7efd0fd3a90d3f4689168da8c141f24fda6a24690d3f48d254ce9b5287925c45936a1095959573f4b7458fd4da357ac1))
(br 101
(k 7 11 0x53612d5304294992344cbc59ab709942506918fd4b509508a52429f14a6aa859a20a8484d9fb0545a7d8248c4e5fa6a9239a8d596c5c4c6ca6ac2552bd1464589b1192b91a4dcb429aa995ca345bf592096bf6a69184f31cc69b5e9054b50925a84a8daa42454d064ccb478a628b2ba988a1829fd6eb5)
(k 8 15 0xc12d4236838c838c642f8e241bf5928286d4cc7119282bf5825496abd19213e7caa57abf09aafd7a1054faf495608992b43bea2a513e4c9294d54af11324ab24154ad9aafd9a0aea9096dae8226a7ecc6a6991de82a956ab7096a36848ef50af58e3548b9167787ecb51742506bd5484151a325054aadc7e9a2345de4aaf582116c9142d508da2c45d4e4250af4b712d5e8b2adafd1932d234bd3a831af51622d6e71031a2d7a5ba5418c75648c11354b6a71b5e91b6a96eef5aa6c2fd9a236bf5287a96a3f4b5468792d45a86d0f69584a360ac10f12d4bf45b356e14afd1454c916cd1fa22d9ab7137464fd45ab42dd0d4a88b09b96c5dea22e0ac11163f6364150d05745bf5822da9b898a2d0626c154f64dadd2a5796ad59225a78a121850954b1c78a5a84adc4249941afc5365a8d9378492d5090978ad5aaa3))))))))
(br 139
(br 106
(br 88
(br 101
(k 7 11 0x232829926d13aa506d829422459315084c650626b1527542c725a5452d25af523ea8c2632a9036c650e47c1b65a849bd3610ca92f422523b69232d0c72f4f64954a9d2668ac251e26a6313a639ec31a944c86f4d9b55e13a454a557d1c4f51ea913a2bd1f4d9b56eb5)
(k 8 14 0xde7f0f62765b3fadc425321fd4248c82dac831a47b4eb1c78aa413a84a047d20d6e106adc3c8f27e7612d275927f2a45356a09f44cb59263358324d6632a45a92d274ad649fe36274b713aa115b3196ef11064493a29a9693b192da57a5a84adda2b53da8c64852b249986d8f93337add3a22b053c42446d5ba0c9689d8ab248a8dabf578f15487517415e84ade3e9a9f43a884d7c8aa476d3eb4415f1f5b9b4a6a6aae8af2762a9692d1d448e8e99a3eb7849c43c65218d3b8a84ee7296a13478c93545432cb60e275098f88d9f45d2744e95f3b9ea0c2dcfa4257a0ee9d8a891af67b0116e4441563eb73d88f9f46d06d2acfc9ca745b63f2d09f1fedb1b91896adc4eb243693a8dc8e2a03e96c2dca32d9b6bb3f0da2a46d3fc6c7885b9c94b57eba9d52c956a9b))
(br 78
(br 91
(k 8 14 0xa1254448af508fe0afb6a26a1112b58f9ec4667e57859454fe2249516e673b12a46a6611a811c4a9252f13f8879dca3242406663c48a7f9d837bc4a343c4942b6b6a5ca5e27f3dacc405e26496a1925fc844a5e30f112b50bf90929878712256a43ad85aa447109156bc42d522408b538c545a94d78c04fe112c91125986f83847c1c892264249aada6bc48a8914795a44ad444a9a25af116644c0515b696b84a76bf99a2ca38b189ec8e4f210e292ad6b6484648c92d4bf488b3509032503bd246d4856a718a84ee42c924a8aad4496b6f10bd5a88f2feb723809214252d11b154649509ed0440d557e205e2235150de3c96a40cf647019985a97f3f1927899c94abe3e9b021a676d8789143c8aa3333468af509920e6892426d27e080db4873f29a52a2aafa39dc0ea2ea028aa66914796d87a2d6acb)
(br 61
(k 7 11 0x8ca0ca111536a3596af0a10f53fa1ef1688f1142a30de2bca3a467f50c843f9421851a4a5e256cdf0f66acc878878feb32429b5088d24287a0d5ebd04dc14f208157967194182a2f93090268acd1ac70da5e884a8da220c77224d11a2a3a3e7106f17438a95667fa1831e7b01938f11971f8c8d105d57a0c389424a515495a26f07168a943f8244713aa4a50ca51e8fc8d36b5)
(k 8 13 0x15281324a507f6488a8d144b24a55aa8c31c52c656acb17a5a992324b54ecb6276b547d0631cc90813fa957e9b2669384f6d75b3e51541cfe11a7f07f91ab613d839fed66b22a41d43be94a17f3317e7f25a2fe6707b5a2c5442d6db3d1e28aa028d3f92393c6d6614794c1c669055e97d0fea55f8af6491541ca523d6a4b129838bf15ec97c8b552d4c1fd9a5f8a95e8bd13c80c9d6b234d9bc9d8d614ac93f8c92d48f88090323324a5134d6bf469213c42025b3f90106b40a8d1acd21252ad5662d6bf12252ad456b25162bca9153232cca50c738c145995e48d8e8d325969f)))
(br 128
(br 90
(k 8 12 0x3f8d68d3345286d48ca5519974f24e5bafcb697a2947b17b233f866adaa50da5ec8cd69b0b707191a6e924e426e4664d251a26c48d367f13b4d9ad9a0c9519fc9b0772fc9b92a34b7aec54518509bc5d2953b598592f42e4a5b6acd1a14b2148d3b050acc89378a12254a07f3c96444af6476d4d8225373b5b82f537232941366b52c841fe468783fa146694a9b4f8ad9ec48d9a52c6cdeb393cf4368f6285661f53b2853628c7b294b307ba59e3074589da6ccb2dc5191a9e87dae955090fa8b448468995ec24368fa5e94aaf0a5ad8a518e2a83a2cd735)
(k 8 13 0x9f14abf0f245a12b729e4d4b79e846a04bd12222e2ab78794d7891b08d4598d7e3c45288b46c559232cf11325297abf0a59a89b3eb24d6af15e26410e559ea85662fca15eb1c0fef13255e2849f5f8a1658a13243d992b90c94686b27e4ebf5188949c7897e2549da7d9227c8b29642a0e449ed427f05b4f9461cc84a8d1220e8b2fc9f43c4f97ea3358849ac35cec8b115448a19e9ecfe8d59878a767f1e29da8c44889788a35fa2c87b2d6e17a44adc1ccdeb30fe5ea844f8de1fd5e5bbc44f8de578895bb245e840add22102bd2443ca94d61bcfe2a3150fe8d9173d44afd36cd))
(br 138
(br 63
(br 77
(k 6 11 0x3d8de91b35050cd5094abf1a25099a4394a25ad129511223239290625a4b12d37a463349652da47725a66c44e2b50b52e95a04b379c44894a40c959ac9)
(k 8 12 0x46ae464b34649722e4e2b511a32440a359a13ba1a6b113456aa50f66389ac6c7b5a89a9ed9aa116a5093b4246b46d1aa915a41448a349aa85721bd7e1b45d0ba5ba345cab59215ab7548ad0b32bd0256cdc5796650d5a5bb242455a204839bd42bf66883a444faa482884c455b4311e44636444a12455b3515ab75aa2c5a852d6d7e2d459a34ad11a569a2a56489698c5096a7b25a8b6689f152a8c6c4d56a7b2be2d4c99aa2d722dcbf3244697e26a8b64c44468b9294cd5f88b64a0419a5a97e64cd516a10b53db46da2345bafcb495b96a922dda2b5848879064f47d50ae426f3550b349a96e16eaf9089bcd622b50b30dab9a79120c73756b244b66a4d56ebf1026488dad54a5bb4676a3))
(k 7 10 0x2cca3a8b241b49128ea2bf17e5993665a8428566284c9040c25468d56b1c17d37518a328596388cb28d1a32c8b5b8369c48fb2d36b516e59911658c72dacb335421bcc72dc5296ecb878d11359b8a59edc453e7b111364596e65d856aa9))
(k 6 10 0x549925f96a544a8a13414d42d4bf64cb4c66b1e22b72d5b816f4d84b456a7b18e2f5523c5095a8cd2a45e9416691ab538833546b74aa6c63848a846394719425525345bcfd2d4145bc256acb)))))
(br 94
(br 73
(br 99
(k 8 12 0x1ea893047c95960ca4928a19ec048c8da4492d7c90507d47a3582b112d468aa155521558220f2d464f599896aa49d0838c91ac158cec47838a7cb15f87a99a56dfaaf10ab12a51223c2aa4a7ad2c7eb24214fd5393a4e42aa75630515e5887121c554eafdf24cd4b1353f55ec92322be6a7eafe0e6b27a23c4293a9f2bc1b5824ebd4204c157956963d4711622aa5319202fd87820582550f31f2329ba7a3d6b641ac60a10694abc104f236a120da408c33d57a9c4e9054658256e12b1469ec21e5fd548f9988ca0c83afe3e21ea10f9479077eafc7c9829a9357eb26021f34317e0c240b34c14690724ac16488f13b0719cc150d6e529b)
(br 102
(k 8 12 0xb911ea1088a34a1479730f21e2cabf4251921ef92824c51a7cbd53b330679197e1925097e8b9b8af1fc5fc853a5cc7ca8836d464a15f252973d26e1e14b3d13752e7a4dc954214a6093725648530a5509128f2dc5b88ba9c949ba82fd5fc042863264a464c4f95fa1e09f48cfe7ea847ab250f11e5bafeb61fa3fa847ab241e5fa3f96ebf102688f599a1e7ea36962bcfd1830f14b87892c3e02a110f2bd1a194609853ec90af92afd3729)
(br 96
(k 7 12 0x15f431424f95e7b1424f95eb7058c14c9578f508316d633d8788d1fb051ea4db263e8105505546505b78b78796e7a10a8291a5b43d6226ea143e028f0834f8829bd36284c99084aadc9b3d666494831eaa1136c9415fa4f4f50ce80a6e1e9d26a296421935914264a95fa27a56d6c7ed2c92a6e1f29)
(k 8 13 0xfe87c944c61e58c14899a2478c92fc8d0f6b15c88f2e5293ccb41550226d014a61e0854fcd480c95921730706d7ca3d7f2126a11a6d7a9353d57e15336cc60b090879ecb341cf94292a2fc5f9b464c849e9314dc3e4a242831254dafd0f7a8b1137311fd0f82a7446864a326b1f29b4e864d6c810f6415369d2e63e28640dac46a82485415fa1f5b94846907a0afc928a54f90729682c980bf4408f54f4f910ab14787e94a9b4e93310258d2c8b0a7405372d88f101479b53335c8d1a2622a9ea5b93a5b07ca154e80a2c9b87841e824f9f25b22c41cf94e90147a6d42a9))))
(br 101
(br 78
(k 8 13 0xc126658a3eb531c424b15a98f3d02d46da994b1f41a469b18223c5f224c15a931096c148d8e8d025992b5449015054a25296a826110753192aca3582fd0a190823c9bad86722eb28d1362354ecd878a17e8a725253a3e5f0e27e91a4da3d6a08d8f88d87a9c5a8ba29e468f639ec5088b4684053187a359a10e1c51e5b22c87a9a1eb414046d9f85f22662730a147cda7b5aadc64a0a90841b0505106c97e8a3a0c60c148288346c8d8e9f)
(br 88
(k 7 9 0x8f13e4150f4da0c06e6f43d368d0465eb3343d1e4faa410e8f27e5a1561229c465069f2358226a929197aa3c9f54b1c2d8f643c6f3988d2244491a7b6381bd83294d8a926c16e5a26e1243a242d82dc649b37b044a5ea639ed1eb5)
(k 8 13 0x32a6a82845d65fa9f09b50b349baa43789b9cd6eb505d1433548d3ec709f2858223c9f54836a7d8e14a4db04cd31e1e27d922dc8b2629f9829b46c508992a4d62a4b72c3352729aa5246e82fd44a3c4c9524db1d6b0127a3f5272de522527946c3699c8b4690f46c8f0f673508205366d43cfd1fa1ed29879e48789f1be361bce60ab193f52747a848f8951fa8926c4dd4cde1e48b4fb258210146cb645a349289f9aa855243d1b0891982628917e7eb7112609bea64a4f67305bc8e821314fce6b7a992306d5bcfd1a0a19e9b4f68f5a91948c2335347b044d56a16b3d4d4f5549fa89131429ea50a0af91f21433d2da340b7234683696d429f02acf41567b053c86d5a8992a296cf46d469ed8ea7)))
(br 77
(br 128
(k 8 13 0x1331830f07b27e4652a843a87f5286f204750fea54790a5bafc90a5252c4496652d05238d8871ed8eb508f13ec960907305232aaa585b91ec191ca56a21260a469f0ea7b63cd43253a43c8dc8cf92955246cc929e94c3d821b4a10da94a36bf242c90a7949531ed3b0f668f93044fc8c7b63860ac4459ac1ec86294b34c5161ed5e60ca4599825291e5b891cc4a53da7460891b04f6c70b35f8599837d379920af6d0fe2dd054a0b627d8e27cb13fdb6471b5ac94508b71ec37acd072528da4a32a9682495352a63051a4a4c74fd2c2bccd5994b416492931c9f94fa0a964b0754593a63959368c916ab74494b535f83d840a76a72505bd4c7badca61efd)
(br 78
(k 8 12 0x5aa542d8c72946d5f8a514a98ca61e4a494aa31b91c942798e83a3633a0c2336f9d8a54947eb24b5416a63e4b11c525918b541430bf43f5a220a8960a9c4a60e829fa9523e94c948a16ad11f27e94b1f0c14e460ad49624eb591ca6fa6f0950712565a7edbe663f5238f8bf2d46688d5ac8e522d4f52545aa9c3f498ad6522d63f25a9adc7e8af14efd31c4a6b653c3d1a2528fc9542484fd15b94c3c7ea0a5652987abc1c48157b1d063d50524a3454f3d0d1af9253ac7cb6a327e8a595f91c85ea29430adc9cabf232ba57e725d92ca56a7b)
(k 8 11 0x57952f5414fd083255fa6099a12457254328ae3d96e835aca44a96a0f6837eb1c414c960816d830513e344f62bcae27caf24ad6363f487992cd14a27d5364b0415e6f48e365b8609cc43e22af3dad65220a832d460b252315e222af469115a9ed8ea709a91b23dea92afd5249492c641bc5b8d91f0512594c3d824c4f54947a87b09f2d8ff239ec6c3d460d6511a987ad64a5cd44f65b113d87341c608c192a3c5d64b1b91ca56ab1)))
(br 69
(br 128
(k 7 10 0x49535135a7bf4608af495297ec3c6099a2ccaf112b70cd448656091b52a7dfac91fa2242e66b073e55213e8f21444adc36c94379524fbf59abf0b75487b1528f29637c6c5496f3d16ebf928a52fc14b37b2c853911e2aa37410896688952ca5fa52c448c12256e224f73714b3d9310e26b4fa3e6ab5)
(k 8 13 0x10716a7b2fc0e23f9527ecdcca9f20a5a937414ca3250540adc7ea1e43d1a43c4fa248896ef95485b3f44096f0f1294f51e3f452c653e830479ec9f9a94aa121e4f88fa05295bb25820f61faa54fa845c8b71ea9f94b259a1ecb708f5bccc5b89a9ec549120fa5b60add1e0fe7b14a60a7e373d131294c14f893bd535142a513544c44f622498b056f295aa9c878c106960add6a1665bc3c6497e3fb3452bf452d6e296b720e2a9077aa626f3887a9ec599bd421faa54c582b59488117e64c843244fc1582fd0c14f89f838f6484c1242989c56eb58f90f0ce838b5466d6b320e2c298dac8f1fb0737afc6487ed957e30471182fd5aade669d))
(k 8 12 0x25a84a427ec6c3f60a8785cc3cfd468a5c3cfd949ec5f84fb24bf7ec044f8449cc4fc6d4243c9f5882de7a7b10f3dca49aa4e5789f2bdfb1b53b048789f6497e13e3d9fd420d62848d3dca446ae411ac97ec6d4ecd0154e62355e7b948f507b3f8af2224946cf636143a58c12bcf72924a277214a5417ec6e02b50fe14f9ea0e7f0fe5ba589391a7eabc839072d9fe7623457c9c1c56a7f14180bf63648480bf452d1b948fd80ad53e1fc4f8ff3b5b8f54b5050b71fd43210fe8091940529040abe7a7fa588d2dcb127b0124b29adc3c50a02fd044d864e2d76f8ca0213e56cde5b11a2367aaf14a48d1249ce2689427f94ad4f69d)))))
(br 100
(br 138
(br 70
(k 8 15 0x28c6695e930fd0cb511274b4ed466b1ea5f95a27cc112639abca6338a715a5fa4c9f13ea589f9d995460a740bd4ad5ba2c2bd12328af7ab2c499462a22ca6a588912c696a33585bb344fabcb529c39a724fa4d1614ecd2d42d52a2fd0f5886743d26c1112538913f50f49abd3607322e1eb52625893ec10fd4f94e58abd97290b71069f9d8d616ea10d6bf498b52dc5bafd1616a40c1c45902b716a5784b458c140ca5360dab715e9f65a7421e7eabd262d4d62b4538ad4989f6694c670bf66add1613aaf65ae415d460c6a31ea6d5785797e4fa8d9a2ab294ec2d54e3f856cdd5e63a18ad3044da0e4c55ab53366a2fd4b4a5352a25466b377ec6c41c304c2bf49841e5a60acc276c13094ea32d90728c1625fd454655030afd469d126673585797e571aca70fe53cf55390eb38d8612d49d18241d5e9329d36c7)
(br 88
(k 6 8 0x2d56e2d5365d09332cca3458e46c8db2d6a6d10e4a94626d82ad16e294d146c496be9190f49ca5369d)
(br 124
(k 7 9 0x16e65abc4edfaa30a3358409fc5f88156bf456add16cd15e3454624a4ee6ea37e82b66e8b5b8a327eb74da74a889bd453a1269d2b55e1ac7e96e8b66ae42ccfe4e5371422752651cedfa33453ab468a7536c7)
(k 8 15 0x6393a6b06b318a8cddfa3445756a7e89aaa3375698cff1b172578af638a331caf35a4c5a89d12113b397eae41fcda6691b7e93ab55185ca36cd23624d72fd57a2c04498e6ea32bdfacb15a1bdfa48c931bd3a3f58e9b15e26a7ea8cd63f4519827ea947a94eb51fa112815bb3453ab5166583698230432a8dfaa518222d46ad0fd358a1224a72b51620495286a74db34a59164d89b53ad6522944ab0453a6a4dad42d54e3fab412348a9d36cd09bcd51214b6928cb53f84d916cd106b553bf6362b449abc3f88322ce2969fa56ad41fd461fa6b4981fcda532dcad45b357215a669fa8912a7e99a9312d3f56a2d4af6695a9b638224ad2e4a646d6aa315a2b56a8b0b68d8418d65b9d82dced26224bf2b4b94588322c912bcc165bf449834a251665add3a9f))))
(br 128
(k 8 14 0xcb16e9d1825189d1828d65d3c6094a46c52bc51a2953a9b1465996e29423546c1a788b11ab324e46a8c0d28b4eadd7e2369f0574a8954f89346acc4f91ac113a78a36a54db349d8529ad264d8608892149d5fd54b529a5fa96a621459ad4a8a9aa54f8a30de87a6c225660fa9b83d048d16683a7c4989b32c8b18c93a08cb21e9b2fcada93412b91a19a45d64275976d4fa965213e46a6c3351abf16a27d3a24c9b46b0432e7e29e5fc6eb229c7f13a6b4f84eb2c5aa6cbfa0a964a13eaf2e478845996b919649112f15794b4dcf160a3444889172b33051a4fad44f8519966e13ea35c89b1128d14645d04304b69f78a966afd)
(br 88
(k 8 11 0x9d46c41e528da6c3689d13a6d8cb2c08d579dd96574a9a74aeb04878fe4fc8d36344cb1e24ea6e3f25056cb58e12d56a8de22ba5b32d2d0b64dab58246c9b06d57b2d6a24e96a628ca8ccb14a9b4e896a8c274369132d519ac275351472d78a6c5a92d4eb2e3f05236428a32cc234a335a458e26c2b496a3566c72364a55a1344face5aa37892d01669b2978a369b23694b2d6a465350f14d93365d3420536ad23646d962551b4dcb582f5)
(br 143
(br 101
(k 5 10 0x6f528ca40a255e29d82fd0fd19512b516e26e4a26cb7828b524a4b60ac12dc4158252a7dfa9d)
(br 77
(k 7 10 0x304cd3f42bc52b05fa49460a54a76685195d6b2914a578ad24a9ab344fbf582334a513ec153828e5af50a396c14236522349f9abf45385bcb446cd52acd44bc43f48d3355e0f556be4c1538fd2d426afd41bd512c70b75a8609e2a57e84a982305f32d095a8cc60a15efd1fac10fd6096a51a964a9d)
(k 8 13 0x1023ba743f53a9f25a669fa7c8794b51a1e463cb478ad466afd123f4cd11a8c925295fa9d4f9ac6087aa0a9288d96a8c7aa4a4f92546b05e24944fc153a3d4829eac1638cd0bf66833d6cb9252789724e9f2bf7ea8c3f4cd4693a5cb1c5699a3d5058c896a529aa24f97eabcd69315a528b9172a57e8fd3d4ad2527887ebc55aa55789f5acf915aa566856a046695a2b5faf16085ac64f51ea305fa811354155ab90a5299055693513efd2ddeaf1538fd2d45aa0a669354a5fa651ea20a7aab5fa16ef566a040d22b93ecd9a896adc5bcd5ea0fb354b60a29ca30a594d4c9aa7dfaf14488c96eb517e5b8b75ac9478a324fcf95bc142a2aca9b054489f5292525a92c158224b057cbf53a8b)))
(br 148
(br 79
(k 7 10 0xc12327a8a53d51615a5292ac107f486ff234db343d5163052314b114dad40dac706d6395b51bc5ea2b460c94f509b60a95fa1439a94a8b1463f860c95fa5bd2c254655b8af306869b66a4c4656a1465bafc5298319928409232514630516244c165a95fa9d)
(k 8 11 0x950cb8c8c14d96eb513628ccb26d3a10f1bd4e48d269b66c945a95e31c96abc5fb3526f524a32c9b1bd4a0369028957bd45f95e26c8aa549bf426c8c9365ba764a0935f845254814dc959a0ad51bc42cd8e254b322546cd1965bad5ea3048387d6086f1668718d4eb508124d6644bd456d2632c8b29cada4caea57ed043456a2d4a5136c192907295257e8196b38c8d192ad4459124db34668b75a82b9e2b59f8cb57bd41965c98d4a49435bd566fd5384d4ada97255f8bf2bd36cd112638af788b7146bf2bd9af515e2bd66494895292560889ad83d55e9b83bf5268d))
(k 7 10 0x464b716e8c9363c66acd1166589f982b5116a5788f95cbf46589a9fac14089b6389fcb4a8cc5e2f510a136b74a865936b7183195a8535122dcaf0dabf83845afd835505bd36426889b8388b60ad4788c18c95317e8388b32eeb411e2a9d34f990a95fa9d))))))
(br 124
(br 102
(k 8 12 0x26c1ee5213638dd5154eacccb1262754b24cf624ca722a9d4d8a765adc32dea304852532d3d46394628d664d8c12e4c765c56464a44499626c47a4d8243d3724687a75673d09e9fd3a26c4da4d824a61f155289312996a54196891164da74a79ea942763e296a313a53a4652f5296659294d8379eccb26e47155ba3426e02136931371f1164dc04ea22c26e52937a89d8d6a30f246a4c7e91a8b26e2a052d028b9493702ea2c9b48903294ebd40f29d2b450d4994a05261bc5366f1f13a3f93749d2d164dc556e1fd290d6a306b9e8a1c548abf66e52e52932021fc1e6eb0194a6d4abf)
(br 126
(k 7 11 0x9d1024db1c8295a297294894e24449916bf2763d917054eb044aa2a22c935f865c7c65c560ab912a5c849ae55e2e55226f1f41499a6f151729529d8204a9ec9b5089bc557e56492a7a1ec8b9ba460ac11055090523516b94eadc518bf2a48297e9d5c93717eb915e5f8bfb294b4fca4142cb9ea5228572a7045a7d0626c838792509326cde2e49f41cf60a2529b5fa7582a5)
(br 130
(k 8 12 0x8ab445f88d45596b10935889d5ba2ab909d56824e5a85037accaa24cfa9d0de2329d0ce2751e8d499ac4295a27b274653a06f5991e552d6af11e9d469ec2627acb51546b2d62c711a5b9022dd72638ad0a59b97263a362a08b8f9c4519168d0b6519164da942e67a9b89109bade6daca26a38fadd3a1b44da444db1c4593d65936a514a4eadd4e28c4694a930934693d8ccec5293a12a4e95af5294de494912951a7b047d1ea69b13d7a94a26ea546b2d62c1)
(k 8 13 0x51972234a95f8bf136a11664d97e23d8e5ca35622e45994657c91ae4f648d36a107b22c9b46881ac845a35730f0b9458814dafd6e30463a845cafc48c951473746859a358eb101fe6e5cafd1657add5a2e451b042865bcdd82a11965c84da74206b33d136ad60c3c1263fced464dafd4b150914551a285a22744e936b15f92d4544dac48aa324de5a06791a6f1516e1bcb747cb51acb54820c8d8c832d1a4ec3c2352665c655211b0f126bf8a8a311a7b0fa4e84e88f549226b13a489ed1a9314754831aa4a4a9f6b51d1acb96ac58e204c70b79b98f15232639195288123ca52856ea70838c827ebb192fd4a24d1f0da598baa15ba744de5a26cc753463cb43d9369d8c896a4c9b5fac582f5))))
(br 91
(br 130
(k 8 13 0x32d1e4ead43d847ad49d4fb044695e196895a82351215e8d499ec49a2d82116c15c846b44b525a7eb042bc8d6895a13ea0cb4fd0a1688953f5368d60a4c4f84c5825aa35364b47eb04b53da25e2098dbd96b511a255262544fa8cf61bd4123412e7e9f45936c10ee4a8a517ec145996b94ec7c32d315a88d60852845a4d1ac11963448d27ce6b59b811b3165ad4ada6e4a902117372051a4dd3b56cada2d3ec14e8a52b49d15e6093a9f0328e28b498339169360a35731514a5c93a4d887a759609311e4a96d1b371263d9369d60857b2cad93765a3c4d86d51d1f0873694a4c4f76f65a756a13a4dcf5609ec25aa33d93f4dc7de2b1)
(k 7 10 0xcb9bac4b911aa911a10f5ca351657ab4456624b652788f19d915458b122a29e5b293c5361378aa249ba1e1b4a52351ea71098a82a4e6891ec6d96ac596b50f626e47ad51643cbf2d5151167f8084da3425536f108d8aafd2626ccb119659728d1164d99626a849538cb2d1eb509f4dbc54ecd))
(br 101
(k 7 12 0x14a6d27436a1f1521e4a94a294da27d0f4e9394f45791f310dea546b0427ac1428f54a9194e88fc8c98ce43da7444447c8c6fa7a624c43791e57d3e6b1509598b051ac714e5792a21ea72bcc60a5454c6af8d9234541f5368ca4e9a91b52cf43d9828aa551e11949d1f230af36a953a49c46cd49388f9acf4f54658eb5)
(k 8 15 0x234d11b4f65fabc3684aabd1a232ad2329d3c48d2db0446a2a11a673689d2358208f46c54d62547d08356e4e23e329d1ea09d3067b3b0df5b2689d1944ecf41bcaf96a12f5b58f54f54b13b3b13b5b479a28d3db1c46c9111a5b43d822333b17e3fdac5f8689fcdf1b04c64e9527424ea8abf6b344aa39a34de2b49d11ad13f9ed8eb30b32953a5684792d4f636b56887d2ccad1238ca744991b918d1369661272d274b5c2468c3c41abcf68d638465069d2b4448893688f4ead4204ca2067a23e8e0da409ee3e2b48f49a3582a308f5a8a3ac2212296d33d8dad5a20811b67aa3d4c2948d2764af115b14aa79e86d92c6d829b)))))))
(br 145
(br 106
(br 93
(br 91
(br 90
(k 7 12 0x10d2a48095b2f89b97d06a314d4a43f9f877569092b48354a44176761c44353d49c7e879be9a4f448511a3a7a6f5e86d1bc43cde1b49fa12d13a90c17da27b56a3c938da1dc5b1e46d0f26faf8631dc6f8f83e9124f0771e471218512d8da8f9fa6c51d9680882a524a6033f20b1fa4865c3e423c447a1f213687b1bc38a3d7a9d)
(k 8 12 0xa92b49d4944ac894e95a6f15a7d1464b52ad11623d4751a26d2f5521bd4a12d54954548fa7914a54d047ac9421a9e95552d187a0c25aa89bd3a1074717a1fcf22b49d37d7c4e9362f5073f1221bd631f848309470912d4a884a3c9b569e484a5a1bd5a9168c142556225a9523c935681b4952064a5b4e95b2441451ea9112a526c55d0f479369d37882d1c2a4a399a950f2ad3f8df5f0772d9062b4c228cfc2b4fe2b49d82c7e121371f27e47e5a2267aa9037904554251e4f43dca5224dab5a2f1))
(br 55
(br 84
(k 7 12 0x264bd17a27a994ed7c266a24e9451fe131f12232c1c512bd4d89b0c29ea0d3214f49e1a4867a1355a36a64b392144488cf4be92af51eb513d4c84867b4d2a29ea669e4b53d8f8a69514268aad2743ba232d0514789965cf6bef12820aa7aa3e7a9c85e95b45196a513d41892a64bd47956a204867a7aa0d32cb0b1a68894f4ad5e886a4b511eb3d4ca3e5a49412e8a4f5ea2aa3d3b0f)
(br 77
(k 7 11 0x1b4446ae2327119a4cc064ebf1a280a5692880a7509494d13386d479975f1ee1c5253c8752f5054953a1b484af4d13386d2945ead5971f0cda68b1274b53a932274abd957f389094b4529c4b32764a14a4c96a632f60216abd8d836ad5974f)
(br 140
(k 7 12 0x15f17ab50b54261a3697a10a368ab5142526b10bd9b8368756897b37478611b4671550949ab41b55a1b54f4f4ad7886d6692129f1b5a90d2b43fa044dcf558af4b384a643c4f2a893311279546be2d4f194846e7aa8c848fa9ef14ca942cd2647d0623c4097c2cc6ba7c9468902832a8a2b4541102544688ee40d16be28ad14869a751f249cafd15a3291a2534f590a6441af4e29d)
(k 8 13 0x8292e48ac45e8da99132488892429926ab42256636a945a8948c65ea5d6225c9156866d7ca8a367f1518f9252d6bea798d4a1454257f37044ad4ad84d7c3c5514b6b2a2c7c789338494932c669c65a4f6a34f4ccd4828f51c65a405222fc97848cd42426c849117e8f084c16b69306b2a9214249131a5d5a15a9706746cfebf5286b162489a32d2130520220490a1296b452e24d7e714e8388d699236970b60f2bd3589938a3c568ad1dd012a8bd1dce27b5a8b524c9716a828e29d0f25a93a16a7b2aa656727))))
(br 73
(k 8 13 0x7f47c2e44796655548fa23d330f20a8480da713453b1921213ad126509a3aa51e1f4994244ca13058f8994142752d25a554caa61e830fa9293241e12232991524db4468a0a2c4ad26c68aa4ca27499132a93cd7d1e26c831a2770554c8998c8655497c568fa1e532849fe3e2a61ef104ccb44cbc495907198f84e9f44b49d2fa661e2f4ad1f41f4ad788ad96a64829624c95a28e2b6bf075ec24fe970f29682bc653a2c49d928972b44ea044ec14fa1b41f2618caa29d1ee0db4d0af0d3c93b210aa3c98e1e4da435254847940b342c5211c58e598b148438984db2d4c8ad09d2b47f4d1030519a4e9075985995c6320e5f40a661248436cb4428dab125a4d80febe771091f97c578ca75a2bf)
(k 8 12 0x5697b091123c509568a4a6e3c52aad3ca642f55f8492d484a8c25322123eac4a503f8f8be4788f3fa65e224a28cbf1f1220da8f4c83f0da3bd7d2e71065224ad9f8554b509a7855426be7f5acd4545092a29ea030f4c94143c2b4fe4849d47a642a8ad3fc252e4f50117c4a6c2a0a221dcbd5885ecf5358086d12186a029924284a74e28f11241e524867a43447abf3d809fd6b270849a2975888f1a2975684bbc54a1b4812c4a7b1c5ec244b9067d0b64941f9c52e07e51cfd06d14e8358fe4850947a4a274e207163a429d65a5c344c7a899a18f1f84a4283065cf53f278be31c6d4f51e2b4cb3fbc5320a32744f5e2992fcfc344714b8713c4d12fc7c4b8cb4c9fc2c6124441b532f117ab11294f55a1853ad12a83e93b45454335321f53a266134738a3d6b19))))
(br 73
(br 99
(k 8 12 0x16254a332534441c9d508ef1066d588a111e83264d1548cd142790d17ca744c962689b57e3bd66119af9df25344b73b1665897a13a66a12bd212b346847ac4bf0bf8ac9632345091a31522b4f43c8489568c7d5224a4c945245a2a92d69487d6888947ac5df2b1123882aa647f43c3c52d2a290a7532ef5982752da7a8227c8f84c9c275094f868a751f191fc48a2a1f5e224b053253a4549d68bbd627b12d334f23453a13aa15e8bf3bd663bc2246d8fbc468a85529b)
(br 102
(k 8 13 0x4dafc50af41ee3ca7d722b47ba7c815f86498c792756e07f3ca7c3d8f23fa857a090a84879e652b30d63d8a920277a8536bd37d0443d6643d6e2fc2057ea33588f11e879deb72fe7613ab715759877a857a6f4dccc454f718d294f8a30a326d226d2057e0db291df3b1df2b1de7b1de9b5b89d2a433915404ff3b0f23bcff295989d2a48083fa6d42ef1ee80a057b251922f5361fc40a8d7e9908aa024ac9b8fadc3facc27dee8f84dc9602bd4691f2cde226c5698c9923e7b88180af57f09)
(k 7 12 0x379dea14daf49386d2f4d14dafc568ef5c899494d11ac68a12495099acad7ea3026e4a9d0993691ab30d151890a0a7d3453aad64877cb468a346d0f521e7b23e9b9291f84a756ef10a7c54de4ec2e91b2511a3ac25721a2a108cd7d0f3be7643cef0eb1f929074ac46c7e1215b1f3bda25b5b88f9ef25090cadee58c2484adc8fa122252550a6d7aa9)))
(br 91
(br 78
(k 7 12 0x7f9286f999474fe125b07f928f1849ec234a12547d2d92542444ad4f6a323e1d5292f49ebc47d99933266ef12a36a7f1f9285fa04bd13f99a3ef1848af92b9f8afc84e3472be9fc051f0b20f2a590bbc4a56247c92ca5e2909b43bd4238a02bd5aa6c1fc46b344d8ee3f8771ecc2f19289288f99a3ef1848252771b43daf51e5b03a8d243a4a42484da0d3215e9fd6acb)
(k 8 13 0x1632525ad142411a7f28e2a20d6225a8350509125424ff1527a49509a6925424a086d92a134d41ac596a924a84892a12a965822a8caa4fecb0fe12a7928d374109b8fc25121e509294424fe9527684a8c52b2c28c911e6668483c9470944a6e02cd202588834048fb451228309115485de7922a66a7a8697b3f23e47ce2426021b4d121a5e8bd9ec04414bd534a39fc7dde890da0b62a9f41df4747e9a6d1df0d9f848c346d96a12b14d8bd2848912d4a51e27ac423496a468e202bd509fd96b5))
(br 79
(br 101
(k 7 10 0x849414259a4258ebd1725350954c54848854258e495092e450af59b012124c861424995986142438a4280a657a9d109368fa3bc849323e9fd3a2140827f96bc4911258ca741fe0b09639254241b64a8486d4cbc552b1)
(k 8 12 0xb92c44e9ee274f75f9625cd040c28ca757e19a7f2a57220c7d2e4c958c942750112d46bdd7e5c8832e562990f72c42263e7baa58e265055c88fa74f72021328d7b9ad7f090ef888f1484ef4e9214f535212889e28d242ef13b90aa5ee165090f284c347bcd4ef80962b503fc042053a274ff250ea17a8d80c259a444a113214b2938a742749ec6c3ca126b46879275de2751b424ff015aacc425627b8f7508792034f202990a97bc947b95a4057b09639092131517a848bd92bdc2ccbda08911fe4a2f613016693f1e50946c3889117a4f0f25b928713bc8dc94fe27ab6a0cef23677c94eaf724e2d899848bd264917b93b09393e7649e52cd3c9292653b252cd06550af4fe17b2509fa4636506125b4f30d16d8d9ee334f33d3ac041f5920db5927a92d14368fe8d9ee7d203095eac56a9b))
(br 55
(br 89
(k 8 11 0x284509a2b5142cd0eaa9152234a16691b4256a7f099638ef1364c9e5095a889077d0512951513fa842d4ea107999e51250551424fe9b66c041fc264d31b036ca4ff2d12e4c95451cbf4cc258e34452d34689d44258e68a6552b10ce29e779ed8e19c77c6c77a1e938ef639eeb616c9497a97358c713663b442d49e4b98f4f3be8e1ac33525528811e4ea142cd9497a9b9986690980d5438a948d8794d9d50518e0f6a16683dd7d275aca438a02266a166af4fe9d)
(k 8 13 0x202b51225a8b6a125126421af552b1109455521525ea2484c056a970a11d44e54548542bd4e836bc45553a25d6224aa17baf5521123f93a27542bf0aaa527f50841e66a14eaf59a1a23bcf21c45eb2e1247c7132cef8aa24a3912358bd3f8891d4369fcf22644d512bd84c04415a2948d14a57a17441996b6a4abd10665a4a6d96880af612b11250711252e7524e8fca5a24047120355145afada93ca48fb457a9d0da5e9352af6d8f85ec1c5e9eebe27a92d9c4c97b1b77bdd6a9b))
(k 8 16 0x2c449d35808c72f56227b2717b194ead417a4d4aa84c04939279091f404da5ea756a970ef1fc849a29d6383fb3468a757a0c91b4fa849a29d5883697ab11296897a9d3dc31d211b41fb443899692ca53a2bed107332e8ebd58875335251e53f28e4957b0918e3697a9d808406db477ba3c92a2a1c5257b93d336021e501a78f7454b113f8699b01368cb4f441ce292ca457e4af7135a7abf015e9fc3b86d0fd2e13a58a036d17aa11624ec949e1973d3fc7d6a9b0fe68850a027f0a1204fe9d0ff09669011deb112d4852577a747f6384c91a4dc042f4d12fa1e9d136508a126e0224e71285014e9fd6ab3192848c91929d68899344849a3152124cc05660789f49977b1c77b45623bc509fd7211f8c9eed123e43d1f2a84ec7d36772321eed14697c4d901599fd6aa3))))))
(br 100
(br 73
(br 102
(k 8 13 0x56adc3fcec6b07fab91f28a9abbd6e9b0bf43c4dbbe5217263d3ca7a6e0227c4eb1c6096e23536818a810a4699c9d5e8795ba6e3e172c71159da529f11a80a52b31665c9368113a40894a6ddebd30c944087b0e663a7d7a2747b2fc3da7d722832918c949ee9f5690f3bd0113a3fc7c21b0f3bc779cd37330734dc956e7d0be08fa8e56b923e25536b72b8c728cb7a090f18eef3dcf6990b71ac3998e7b0e62dcc73ca6d3e26c4a662569294dade1e29a94adc8c9ac1e56e1e2952f4ce63a6e3e1ee3c4a0c34f25b0b99d936670f67316b404f73db1ddea7)
(k 8 11 0x56bd48aa745288d11ab17a88d0f6ef5688fcb44696ef525b0d1ea539a2ad518939de4d96f0d0b792c153af10553bde23c886bc5151665894e68cb60a1deb928ab117207b94c9563051362e4bf928bf68c553a0ef539e44953e850b91de619287b4ca757ac717e5689b26aad869354357a17ead2f5ea087add2a52c345b90d8790d5fbd4fa464434c78ad3c31d3a2748aa961abf21a5e8bd146bf4696e21a4eadc6717ac74dc7c5c569868c79597e21a4e89d5e99d363c50d2da9d5bc3e4a15a8697b192dc4352a5697a63a6c2b4bd4d90d21af52f56f0f10d5295a31c735ea7d4ec1))
(br 91
(br 90
(k 8 14 0x2030d22a5891a4059a29cb12770186cfc46a1ac1083a3e2c51f7a99a7b9487f22468a1e8fa9c44ac61b2d0694aa747790f21f0d10d87c048685596c7c0f30d80bbd1243cef27c2ba1e8f83e9cd3f290ae468d24f9595855b8789f28e3e0e6890f30177c348fa02609294067ef1539290e67d129495152e8fb4d13e43c3ea7d1f94cb48aa0a27ca3a3f059689f41582305df0d58899c344ac5499c950121a928958a82b8f6952f6521dcbd80c3d1f0b639bbd3a9b0869fe024d84f2523c4564ff0d9f82d8da3fc365a955884fdea4fd370d27ef15387b14e2fa3e7796c57cbd1b4a63d9fd3acb)
(k 8 13 0x12d53c1405f136894ac7e5af512a4ca4a136a71372582a747a84e97a9b9984352a46ac40c329555369d9287b23e4a4f10ce43d1f518b70d4a895455054e89d5ea6d4ec110128c9d0757792a4691f51a9cb613b250a3282929fe7e15b154a61e19ddea73d828e3e0c2a31ce66891011f666102c11ee4a9d10d4952a5e82da028a84696e52952f61e0711e43e8f32533a54bd8f93e2541cea645234224e6434f34108d254733c9294893b2577a9d36cd))
(br 79
(k 8 13 0xb114f80b34cb19a3042d94617a9b3fb36020faf13056208f9ad7e8d17f190fe77a32cb4ec946685fc945f9971f4e8bd2760212d5199af57ba640fe299ac3bc8d2dc6c778e63f9ed9a3c5152f41eb1b96a1a5292d5697ac10c1ab87331cf612d404b6639e45697a738db35361364354a5e93ac165a9c23329538f54552d1de4a4fecd7b896a341fe1a7719b07808b111a9d1598a91b274b996bdc9d9294ee5a4345ccb66b0151894a1b3f4b51b0f13088ccfc5b64a14d9b1f27666c9e5231c60c351b8aa9c3e91b122c186882c349dca65ab121a4b40d6c1aba370d9d8bd2af0d4b51b92894cb51b12d63a1a7966c0536b5)
(br 61
(br 83
(k 7 11 0x11ab366a8c8ca6ab513a7891917a59d0525669272326d21a80a4af15a92d25af10da2e49d6698f1519a3c49d5ac069e7f0954e9e2304ae9382349d2f53725a8c3c4656a2b45a9ea182c72e55b3506d5a9154ec6546434b516a4349d2b4fef1092d2c3c55aa31fb1d371f04b55a5e9e4f163892a0ac74e9250ad274aa4a94b0d04a93a9b63c15820f13fa34950e68911a4ab1c31e4a31d2580a6d9aef)
(k 8 16 0x3045c97a9d1721de0249d194ead44e866c043098e68a757a0c768a755a20a43c7f92a740fb0f92b05621fca39194953a4b5252568699a9297b3f3f92d43486a4a9d87ca415e528693a878c73fc5422a31e5b5b8790d0f29d33466b1cb6a1a92a6aafaf4ff0107d2b4bda287f96858a5c7f868ad1829fc35e212a5eabf0f17a689d5254e90f13a969d44ec958f1f5aa6c569824059a0f28da5a7f1362be83a548697a66a6cff01078a9457cbd2f99a953fbdd6ab31016688fa6d3a2e53213aad10a4553ab16890d1fc878fe43c7f9691949c589fc184ee9b4eca46084a9a29b4ec542a8f2609191368cd653a3d41551258c34b91369d96c7ca293a23678a35ea47d1b2765af719a9693a1de1a4fc7f04dc34eb2d93860c342f91f1fd732d9ac056aa3))
(br 77
(k 7 12 0x4695ab115aa32748a85ec94d14eb1c0cb2917aa54e8868a392a7480af4c22742dac4fa13a5b28d4ec113a28c4ec94c23e93246ca353b343bc75868f166a5a43cef27ef1095345e31f4a54e334869a460a362a07d96b04c7254d115986a2a2f4d196a343c5214b61a92a3e8a9a53a2be7787d4a6424acb48dc3486a5b350f14363e4361e46dde8d80828d3a32ca3a8e1a772361fd969521a4eb4562b5)
(k 8 11 0x404b11627bcac5691a29d8229d9a234348afa0f2d469fcef5a9ac9a8f72c4a78c85aa033f2fd1a2f453b344b602b577c6c2d4a725286a35199f90118e4ea1b5b29e1e2e4b12d4fe264b50b18695a669448699a4653b5922a8f925346a23dd1f9acb6561355a858c653553cfe36a313a4551909d529464654f1f14a4e962ef6090d25b1f29e455019f82acfc869732d146c18fcd48f858cfd1f2364e93f86c56b31904ec7c16636cb51b014bbbd6acb))))))
(br 124
(br 102
(k 8 14 0x14594acc4ea6c9929c499314a44794f3d5d8cb54af42829594a7a4cc0814da4d2a6594f2913abba29333462ab717a5b93f47e324f51f232bb4c86f0deb328a94aeca29014467a98852cf49fd1632bd1262521e68b0f4d87f6592910f3cd1576b79989d304f716e5dcfc7ac7c1029b2a67a24e54cc57a51452cf4f55bc3e82454b310f5389d5daf42630f5388f5dadda2830196bd30b1cb9538f70df0129eaa2cc5ba9cd1528f72749ea9c5ca52951723465263d565a0935bc7cf70ce7ba9e6a4a49ea524eaf424ca7948a74eaddea2e46089d5bccc1726b26ccb4f848ca56ea78aa3447d3a23c812e49d28cc74997626c4eaee9e24c465352dd2647d472b02663e9f519ac3d63e7ba029b14537aee821ee26ca39e89326e2aa52dda2bf)
(br 94
(k 8 14 0x26c0e26b8c9454dc941327996953514f5043d6e6f969e437a151e08f4c9a2931ea4f60a6f1a241a0a4988f37a6c908d129c38925af893a79be8b1920a29c6f50add3abb049d4ebb32cf224e992ec9b4e92713253aeccb14e9b42899196b12ec2c4a79e65aa717653a760a4b4285369d92b1c4d9965d90a4e8a732d7243d4f21ea7a3f6b41c4c94e9b04c6d70f53cdebb23e43cbad3cdecb63865ccc26ccb9ea9c4c80cb6b53e630f3794ebba28a711e5dc845d88f53a674504da9c8ccce8a29d3390a75ea26632d7247d8f2d22253d3f99d164aa9176808694e955948cb136a76384eaec4f51e4ea9c53a3e55667197a90f1364a42ed6f3d4793d4e9b44db1c8f88f5389ea3d76d18292908f4d9664fa348c89b466669723e94c148c91f4db1e4ac1)
(br 86
(k 6 10 0x2c44e84eadd4e68aec1766313e9b53b042c44da9d8214e4ca7576f51366397609b5888cccd26c131cb93e8a318e9b1295baed4e26ca52dda315)
(k 8 15 0x23596a92ecd10cb9e828d27254cd1a28c28cd649a668d94b04304a93e849b051ab911914626cde8d6089b2cc51936bf6888d051d7d1a28c838c94ec14f89b09b2be973294226ca3126bf2e4c746848afcc72ee33251524a4bb4d971566333316d5083791e832fe32d15892b1ec9b14ebb0f64d976875ba7449419715338a329e7b32e5ac711e4c9199291f166478fb4f233253d9192dd255da75621295baeda213d46c7c369712db2925b1f46ac4bb23e295368c91f5ba7416d0f16e4d9b54a26c9f06dac9764dadd3aa711f46847a4d4ad160c14275360de47a359605490a8f96ac421e6651454a4e8ccccde2a53226da29d5d87d0a72ed6e4b563530a52c465aa43eade7b371522fd054d896ccc8ca0b25588a94f9055ba7582f5))))
(br 130
(br 88
(br 90
(br 93
(k 7 11 0xa332c8f11f5188947db45f89ba4a4aca67e28e3f351eb1923e0bd9ea3e4e8c84492b2d3f9ec49d7e2f61226d3a08f2750727969bc13d9fbc4da1dc951b61a23c8691f3f424fa3d48f12a3694948c365a32c1f4f61f54b4907d47cf69512a3e9b53ab7)
(k 8 14 0x94a546d2750d21a3690d4a51b252b74acb424b1f298c10c10e32d949cc1febe9d3d83ea7e360de3ebbc609454e531a39c51ebd07da2894a1a478aa7b28a94a1ab79fa3607da3a3e1227eaf9ec94a1ab724a4a54938a3e5ad111b928831a349496528a89d16e8d9b48d9a4bdad90d274b78fafc478b0c365a15428a1c2ba1ab71f51b23e47c2411f5f4da4e4a418c356f2d68a8c5b94747a1226c77a1ca386d3fadd3a23c872dd1b10e47b05092888f13549d1f1b11e8fc24939de5ba74fa53c94c7c638258aa8f3fd7c31e3f350c73f898a1b4717b3d47c9ca387faf8a4ab6af9fe1e1458693a7f8fade5acb))
(br 93
(k 8 13 0x8f8fe23c7f15c6f9396f2d0fe2556ef10de8c96e9d0b74e8bf09b4997e6f608a51b49fa3e7d06d3e86f4ea6c368f54f53ab77891f21ab79687f4fd0f13a9e90d16d4abc437a75371f13abfa8c945b9270f54aadc5ec668e26cb712a16e953e9494dd5a5457a7f0c7568c74e92d233450cb23c639ee6f515e9bebe26ca3c65511e2b712a5e9361856e8f292254fa5455a5e9fe7e2329d07731d3b515f8ad18ebd06f4e89578a6c4097b191e24eade3f090de0de6d16e958a84d96f4515aa331e12d1)
(br 96
(k 7 12 0x28c672fc9689b5f9ac2349b2dd1e4f8de26d7f5b0b74f8a323246b1d1e5f951a7894a6cb729f5187a4c2dd265f99627e52c344a93a52bc5294dc7c2b4f54f5e2294bd418b706d4d9bcce0df270f14aa6cb79686d43c53d8e15cb7879eca78bd1b6325b96c3c4b614b1f3690d3c61e9b49a9c2366e0f6464b74f9314e51e934b68e4b5191e29b2de3f09)
(k 8 14 0x46acc2127f43d669d0a7424ef5689cbbd3aa30b93d43f8da991f5094eb2c87868a128d8f89d779094f877a65093448d9bd6611a8ca9c96c9446b4423ca32a8850daa3968ce2649cc953b3b078ca64a6888f8494f495099a909496321e363272a2a75df2b4981f4d125b0946c7c9f13aef1254e8fe053cb51a4a945424b5d453a6fa7a1e24a9d77acc428ef78a12689095e8a706778a5b2534447a3f09468276efb5a643be7227d3153ea3254253a933d846a9c2d69949437a9e5a850a79fe5a29c6729e8fcb51af117b0908f3d9094fa7596c7))))
(br 94
(k 8 12 0x4dc240f61ec9f659e65a32e12a711f061a88e29f6589f4992542493a321c536a73da744d8431371f4253a1370f344234ce0ce8d5b9094f90963c7d2627d0f0f621526c713e1ec4dd4e1e13e9b63a0c1bd363d8cb21e1c49d639eea6274509cc65936c74f9b54ec107b1de38adce6658bf153509835f1533d93f2724a2dd971f4e88727c399ec1ec9f2dce61c43db053a1829f63a6c12da7d4d1f36b2d4eb50de2849d1828724e3221c6089d425126f4d8b511b4d9843698e8796b5309ba8884c6430d46ca212276a31926ea66f348afa1f2705293a5523ebe1b4b59f909544849a3458fc6431d325a823d3351849fc6088f8496a1b525424b54eadcf6bb)
(k 8 12 0xa714a29c96c7d1ad10519eccb0f665c7d729d10f10d4a5371f468a310f2ba6c87a4c498f64dc7d3a26e8d0811b5264ac7c4dd024a94d8fa76121368d04f4da9689527b254dc7d1a936889f05b2953e9b10f28d3a7b53b04688c14262a1ed4e2347b27d3a1de4ac7c27e523061a3049ecfde2a712a5fa75361427f06d43d1e78a9c43d473b92a0ee711e27f4690f0fe6d254f69d65ad42123ecfc538fb0f4a837c3d3a07d9fa1e95688912641f4a2950fad15a84ec240de509b53a4aa9c3c93a4fd5b7889d204f184ab44892a2461a12b11292912851e4fde2524cb1b4954ead41f478cb52a4349fbc49fa5a8f5a88aa12812b6f10f1244b54267e4b61e8f56b44f6bb)))
(br 94
(br 102
(k 7 11 0x5ba9c99a4a5a94e9b0a14da4c8c8f22dc80a7a9b5a8479bd42bb21e2d50f9e8bf7b85bcfc9ec3d7612637936a11525bad4498614dafe03411012ec4f61ea741893232a72ec409fd424653d2522de7abb1664dbdc4a9254d89b50c056a7b14e7b8b5808a714eb59e82a4d6499370129c59936f792a3449446e6e2cccb26e9e32c9b9fcf54e1534129d25152b5808b327a92a6dee9f)
(k 8 13 0x1ee588b1142589bc3d962994988dbbc53d273cb2c9b53cb4a39ee92c243d89292a42843d6e79216a658a3c2c50a12537a84938f6a73cb1e5a16f4531d2584aec2c5366597631cb95acf72ec4053da78cb468b94fa9eaa13f3d13d63aec5f94f29ccb9e88383ac68a23446c04bb0bf25e8ab1868cb26c9689f65937013dc5449ba9aec6393e4692eb192aa4589764041ee8a65ac4bb218bb3c8c707b57d3677d15ee849473dca993f0111ebb176b70b14d880996b1162bb478bb63d7c94a622a67b11ba7941b09f48d8bba9cc603272362a69b196c72b6a794f4393f1b80847a6deeef9689b10c5546c0f69b3ecb43d93e4ce3226ddea712757eb241d1b1eccba2ac45ba8249c3c933193d86f58aee1ab5))
(k 8 12 0x5891595858a9596a910d3c54a11ea14349fbc55abb0a786877a9e5a4b562848ef404849098a894b465a86ac494a1aa74d88094f3f1e30f3bc469df1514e58a532d0fe0a98c9373f539453bc4f2b2a29fc93abf2d58c35960fa1d4da8f27af106d2c51e56c543686d0da992c51f2d2a65895315a529ecac82d9d46db0ac67f0d5dad492a1211aa927d9632c9b1964dd0465c9465936b58092b24a689ed091094f97e4b5411332587a6d2643c4696a1a256c3eb67b08d0e69f9f82b91b293c61e9b1e25a88d1193fad67e3c61ecb538a50956884aa3c49a02813cc3c1d5254c95a2b49b5290d25a84c1d254abc426c8f3c88f26e7e4a4694a88f68ad576cd))))))
(br 91
(br 130
(br 93
(br 106
(k 8 13 0x849e29503cc548fbc5a21bc255128a9e612ad08978a2a106d136ac41f49f9b64a115379f4a3a3e8aab61213faeca444a532d1293d9f225a8fa569b9be2aad68a441ee4a3e47d08ccfd2747d128ac24f22449e927568ee81103150ad48be4ad9024890978a24de9d09d589a248868a8c94a443b97a9d09b6889d26d626d9f8ad26c1f4dab11093e89b3cb4405b20e7e8fd24ee0baad68a462a1b49126c4186344cb6a9a96a7a5f0c625a84934af9f4bf3720da210ea6a6f3f0d12acb4daa30da3d8f137a7512b5)
(br 88
(k 7 11 0x29486cb64a9121a3690d37b044a95b090893065a369414255a09b36c954af103b8f6f54ed092d86d14528c9dc3cfa7b5083ba946d05bcfa81af9ec0f71fa491f0f70f929df6b113494ee43d25408db3b37a749688aa3cfa1ec891d47d1132d8683f8ee9525b0d0b5c7c1567b299fbc4da07d244eea50fa868148633f47c30c3e924a9ec26d0e21c7b4a91510e3ddbc879df3b3e9b53ab5)
(br 124
(k 6 9 0x6895f227475e95a8f1a214e5d528509a26d1e468a455a43c4e455508a130bf41954ac15eca45e81ee3f5f29d4224e89a8b4109150c954710215a44c7c53a930fb7dacde9d)
(br 61
(k 8 11 0x13a409e48f91fb5bc43c8fd10230c3d3a204a28a5879e5e3410f22453a47de257ca129a8a9bc5b40c243c6125388b29caea732923ef114f0d5285396c84a8436889409bd3ac1262204a17e8af969a39e49ba8a8184840a9c53a9494a858221ea7424282fd43d126f24a43e8284a853abd0a31fa8122a8f12d489832910f94828ca32d28efd8fbc52a07ecdd02a727e4a582a15e8fd4241e4919bc547e994454ba86a3c969318fa52f156b441eb3f5093f29522224d12461a57d0f14b1f1222b5124a5433f7893b51c8913f9da8ed10de9ba1e49d0fb58f10f341a388a8ba9125a84b46bead25a27a913d67e51d1584a851e17a6124e3b92a91292368f54a85f0bf3f5ea853ab5)
(k 8 12 0x22a952f49fa6e1dc4a9a2798aad44d82d9473f4dc4b5a24fd4392c3d2a2044961e6f4eb04204611e57a1e55a4e88f2547891e9912a3ba756a3f48fbc41bdfa3c86f4e84088a6f78ab4142652128f3c9317e8989bd3abd0615e9323184eaf4de0ee378c28f0de9d3c48ab54489ecdc2bca437a749488b8fbc44e9e2275fab552847de32d1eb0d21efd1124082aa9cf220c8f50af4204b6508fd43cde9d079538fd0f30f458fd37a958341)))))
(br 90
(br 138
(k 8 13 0x2c53665abc9f0da4a9a2324368fad14582c6765b5743eb45373f1fa095afd74fd95c3c2254a65852a247d45cdc8487b688d14a5364a4792bd964fd0f068c3cf6468579f56329b59cc9ba1eaf88929eca4f93643c3b92b4ad1d964ac95d1ca49a33b0614b68ecb58a3c588f64f8da4a9491b44a562950b13692b3b4d82b8891c6be4ab05161843d91a71284a392a2df4736ac5969d0891e4919e8aca744e87d458c6ba284710911c5167f07b3eac69215a28c9b44c442127d5194747c57ced36b13683fa441fcfa4b48b25b0944a8c424fa4a52d4ecda44a6da2d5)
(br 143
(k 8 13 0xae8918252a741169d52912cb11a1b4c12953a2d86f112734d84d8e6896581e2511d46f15e828945e0c196a55882b9e28b0e6789aacb4498c878a51b53a2628494a60ac46088d3694a9d2d860c341b4711d582f10a51ce1a115e24f54125b0d282f12ba24505125288d1122c8e34160a75160da9d13aa515e458e61cc8b4e828cc5e2275aa8965dac3695e60852dfa28e5a892ba96ac4ae344c10a32b90689182b1868c12c428a8689788a124451a25aa5653152493d0452452d04a6a93318793f0db4d19731a5dbd3a1a260c34733c428d0d2b8af2f4e6145e226c68a8daa8914632cfe27cd11066d57ac44a9964fa768e0a196d6cc108b2bda260c342b53da18a2f1068cb50951b543565a1b6120916ad355e12af11370d60ac4a2a825289128450d043b93eb1a68565476f60a76be7b)
(br 148
(k 8 13 0x14a989832b0da255125287760cec9fa1e4f8da4a9ec2c86ac4d124fc89295222247b10d5b17e78cc4e2254891c5828b02b9aa5fcfd27c19251830d43e769b0fa9e94a0f644c3e62cb089ada6201d9fe560ee3b20c5b9d9b43f9ee7e0da89608afa961f46d2d97f3f0b60b70d9da4e2744357e1f5b13e2745b61a439f93157983474d93115ea565ac427e7ba58ad9829f4d99649c11e7b11e571a28d45cfc4fd4b45898a25970fb587a9a33f43c87a6c478c14f88f15d4b0ae839f88d1825787a2e76a7)
(k 8 13 0x1ec4ea1a9b32c22c86a8a7b8c8cb1ee4f6b222879823061a136458f6c14ecec49d099592b49c96a4a93d6d365bc7f24f5b3d8631b436a959621b3f14e41c9c93b2ed621e21d6ca70da1b55e4e90f60a8e762324487d1c4890da83688b73b2b689a4e3549d8c9ec3e87f2bcef44cac44519a293a49d196a857cad271399fcb4c186a6c24e52a7486cb51e274fe778899dc7b13b3129495a4e8994a276626d57b2e8eb1))))
(br 96
(br 83
(k 7 10 0x24c368b6275467b17a0db1f49e1a1bd3a9b12aa096202dc7d0f4ea8cf607ccd6528acfc94c3c1e6821929d295df1f45dac3694606d3f5169f9b92913d5293b1913b152d89b3786d3f50d252bd4192d17b2909d8a8a513a4ad96527b09d9682aa549d29653412c61f3b)
(br 88
(k 6 9 0x43c4686f5ad3b4e84da765756c87a4e5220c7b14a8686d94a6e3f251e21ec930939e936f14689316623d265b0de7b26d3b09)
(k 8 13 0x252d14248d11a12a8d084d7d1ad13d90917a235de25af14ab45365ac7b21b411364faf5171f1a23462a146134b636c243f5e28697257a2c3f5e2d18f83cc3426cc22551668ca57a43c5fa1e8b3442e53784c541e2a12e67a5f8f14a5362e4954584092a45ae49e936f184895a24424e2308da950e6565e2a103896ebe9b68c7d1a9307b28c9b21e93049d2d464d9844ed366f077b59261476b3d9371f9284da442049baf96c9b895206bea317e204b64ac7b11a3c4f65cdad464dc7e1252c24b4b2be0d5b0bf1bd0fad8fd43caf3b10f37dac254b98797e9313baba131514a5c8a19ec934889b9284b44e1211a5fae4a5a08c91bc6490f3790e48a543886125286a827c994469f27192afc194714688d1d57eb9b5c7d169d)))
(k 8 14 0x7b32ca79384fd627b2ce4b3d1316583db24d52c4cb87ca43d87bb58a54d8a507b22592295736b4593165c7c1ecf953a4a24ca7099489429d5c83e503150898fa35a22e44c53a6a88d68ca46a8b34e94ab108b275926a896bd46ad15a25ac68bf42da3464a76623454b1f78a8c5adfa21f6b7c8f9276324d5a5a8c52c3ec3c6f929ec4a8f992a6ccb4e88d2b41e4b9849a2254ad2e6d7310d52e6d62e5477ebe422cfd1029bc257a12a932823f5f28b12a9b0fd5e94a7b68a242592649509142379925e8bd5cdacf64d8a132464cc4a565a763e274236121b4a54e89d235272b07d3c4328a11f5469d928d5849a27b126344f98f86ac268e9b262529477888f9b612cb58846ae4c903ccacad27448a35721231f197371624ecadab0912a5284d95c8129512255265888b0419b536b1122936ab462aaf))))
(br 124
(br 93
(k 8 15 0x7aa6447da329252ad1454951ebd1255ea74274bd8994e13f47af59614acd13f6583f4c15299652bd06d2f5523354ad541c64a69fa7a899668b5899196813cb344653d998969bed6bda291514a202cda29eb414e9452669512afd1a315133378954c9a2cd12a2a855a288fa5429c6f3cd159a254a514aa17ea2b6b948d12541568a6528a2565a14134513453cb344e8cd254a541bf4f5a98a925421e8a9d0bd54a0c52913568a541a2c5685352d4f50644aa441a94ad11e9d99866a9456aa49da09bc4b52a56b45ab0f)
(br 102
(k 8 13 0xf64cd362653365a2494a3e9ba4c459323551599a744a51623d96a704d9966ac7d122bd1f49845a3d2953a0c4e929498a09a2892cca09329395901344a73d92920299a74194959489512b1f449334e81e51239cce022754f534d895264b5879a0932890f294a9d970f0f58f8b93546aa2426daa9d11f4590f1ab1f4dc068208122ad54595323ed54da24579372e4d58fa1e930872f5262553645a76661194567e8fa2c9fa1e4ea6d4ec9094c7d26264d12cc8fa4e5609d8fa034134536405151025ca2a26e932d69d7ac7d16bf)
(k 8 13 0x23e994eafc4548ac3d2ad11154953ac917a4549d6a8a5354bd418499e49d1a22e5264ebf4f512968c5415b15459961e5261ed3ad5878d13d49d13ad526c6ab2d4208b2e62aad1264da74344ad8a94d4993ad513abd64abc3569a5e8b113a58acc47d4287a4e5647cd51453d57a223156ac3c809253d5154eafd16112d520253af45287aa9d7a266896ac646a8f5454d5b5c3d96a92525384b5194dccc28ebe4594e43cc999d349b8918ca1e22d7f294e91522a26f1f92ca49492987a544a49b52a9c26753137474388aa4aa12fe529d7e88a9f423f533eac49fa3e2a6818788b9ba9c22d7e9d7a894c94f511e29652a70c94664a7aa757ac1)))
(br 136
(br 93
(br 90
(br 106
(k 7 12 0x107276a526e4de2a83a3c17a36d1c18d52ad96816cf69da3e0e212ad0a32b4ff2d8a93d0f2cd52d7c568ad96a0e574ad8a8cd22d4b0f03c8e2448c236a1d1e0dad10da77119689f42fa268090d21a6d4193d9ba25461dc66a1a36a0c459f486a254a54c8f4d88f2be5f5251312247cdd5b3f)
(k 8 13 0x1374b45891537a5b5f0fa5e8831f59a54d159b836a8458a544f1069b97e5b3f15d3683ed7e2a5e87966856ebb3b0db5396c3c4c875a38890ea4c57b472c2448bd1d6633ba08d128487ab444889a394542542bd3d83d87ba3854936772d588a3a4e87a6f2d0bd264759689a9a2752f4f61372d49441a6f3536cfc968ad3d93d27a571ecdb4d2120f238af46d4194d0aa36af65a2f52d9bcc6a68f25a9d9371624dd473dd3507479de22415c969150615e6f5312217c92224ad479ec8ca6e2445b1b65ab19fc345287b1a60e4f4488d3299f8ef0839dcfe1a1a4418ef4dac44f67e7b1164649b9fa964af1))
(k 8 13 0x1134513199d4d52bd0689b499c1ca554b544c9aa15f0d52b342055a2a62a68f969e57a4fc8f204a0cec52d4c5296554d2a0f6951d51532d1e12952b2d02796688acb496a4b3f4cc17b2d44d4c589524552d44cec3352a32c99a2465912555484593468a555a22c8a9f4449bd4a796ac3c2c55a1e4a90791b45547cb432c899bc257aa106f52837a6f45266a556935494569ec56841d95322cb3328f094ac1c4a525b28af4fe1aa566854844cfc84c1d2b2d0a5ae9b4213074a88b4954acd2820de899994784ab5aaf1))
(br 90
(br 88
(k 7 11 0x9f25a57b44869aa4b5159b92d22b2915f0d1de44b56bf2b1aa8684f9a27b0d5263373f87d4f8d5879b65a11a355066d2247b57cec528da15f57c3e2a0afafd746d6a9193c42246dafabe1a0fb3515b83c349507d154f61cc5544b4494a1a6a9b65a9b03693e7e779295783c4b63fcfc868daaf07f2bd123d87f2bcdb2da38af252194fe9512a4b4fe89078a1a6a9fe7e6d0a99f86d57a96becb)
(k 8 14 0x65a3c96a1e12a9b22ebf290f60d2ef2b5162bd973708b8788b9b9471373b96b549b8f64d4d59da124dc2b4ca6f26f3526ed50c9234d556d7d16659fc334b0a6b2d14a44c34d59d86f4d4890a52a9071eca53a9135f14a335154b535989de19483d84aecd4d53f8aec3496af4d544ced16334b4af50d0bd838f72d1aa968adcb61a22c98cb57a894d8ef2661ecd521cfd0f22a3d9fc11b5d6a97a07b47d7c778df5396a25970113f43c9ecd5164a4ef25286883a9cfc56e530f4d93f43c27e52778bd25b29436c223cef13e4c4ad47cde6a8b19a8aa623be1a9b9d87b0c6464f68f11e869e33f1319b88ca524267b379fd4d96a7))
(k 8 12 0x10958b5406564c857a6a92d80864a1278b55624dc3452b4edab0f06d4ed1a22cd156b262aaf17a12d41b5562494d18a901454d512d3c5aab12d85f95a6ac56562f4224bf5ec041bdaa5fc551629478a2ad51338ca1e80af596a92761173364a1e494d121f3110d27ebe5f92587acc9284fa2d3b5f93b11a9b256235372587c5526146598fa37cec2349112a7949a6c52b2c35566244a54d8a0d6d3354c59ced16bf0d54544dc951a26c8b4ab260227c3a94b0d32c4349f9d936c91364fc9ed1d96f10734da7665c3d4ecd)))
(br 90
(k 8 14 0x345010771b67e2bd06b11152948f9ecee9d25a9f9e24fda227455344f68912241ca580866a1aa52b5120b291266219c441ce24495448ab53a8b20e2be91284a3c8436c7c509e28fc945286f2fe0e51e2a7120f014e8869073f1194367e4ea948c9e296c1ca595d96851d76be106773468f1524a388af419b5622fc8fa0d0144a6c509365887128e8790f9f9dcafaf53a43c8b202bd448a5d1e2a2745713f5889d57d1c8b52b2c908c2155e2688431ec78a9243e267710f89a6e8b4891541c83d7d1f1414b6761b6e641953afcfd360fa369a33f1e40dad196868a0d374067e895191541d1f23278ae73f1273da7e4850183a2b5f20e4ed218ac3c8aa0e45507389128b1e2589b423ce244af53a2331f083a09e33f0cd3ca7e23e939bd3b5f071484f22db154ec3c789b43f8de87a2d4abb)
(br 93
(k 7 10 0x19aa516222c6d122cd52841cc2224de2ba6d3ea74574fa458a99dcdea51160ef418992aad3cc3c3694a06d4e95b3f13b07308890eea537895274418ee3c912a527e4866e44e1ead4589fa0f2d07b0bb0748ab5a2f1)
(k 8 13 0x794b461096c7d12d122c59a762ccf617f534ed362cd960b63dacc59b2cc25ac90a1e7b23e99a6cde4cc9386faf8afccddf132670714a54e0f2114a83912224710aead9669a9e84ac1cb34989156c3d169d0d18a8f63c46495b154584894315658ad1a29108b87c1c1168d2b4d164c552620e36b243e8c9368509f46d68c5492bc562234f10eec9284518f6659841ed421ed927d17a369bd3aaf0f22f512166790254f31f4d90f65a24de087984f144a8ca58b387a4c2cd262cd3a5b2321229d224de9b0793c53acb9982ccf21df1548a4c1ecb330887acde221e771649548a764a13a1079098428a455abf15a9f966405128ab242453a2cd262ba77c4d1213b3383bc516cd))))))
(br 79
(br 124
(br 157
(k 8 14 0x8b54ae43f44948b498f553c843f6ba56c566ec118223d0796936c71522c53a44c49a2a830b341a9d9a24b292c422e2a41a740cd2967a8acdc7eca506a7608f53543d64ab104eac4c192c544189b7aa9d8f1913a3f457c557215a49a74a7232b113653c558e24a932c4ab8937ec543f4c73c915464b63f459c649b379193f49b41a9d83051ea12590b5493a5a1ab4f90b3602222cd096ae4ad45b55ee1aaaf2b4102cd2769e2bb2156ae411ac12be6e5c88d6a88d638831fab94ec94234ad5c9192327ecdd3a63a9e2ac913a6085e9e43552549a74c123246526cd9488b35448516cd80827526c718231ca34ec9455c54a3ca33594f49a2e2a3544d916cd07126dab2113b150b94695228d4a136c718ea95e85093248b1c9d6ac95eebf)
(k 8 14 0x2b4c7324c13346698e6319a609d46399a60ca418e7ea7583051194e820a7e9254a2a4826b1423049d388cd276327e9ed26192cd2a4c14d896aa4c73050165af4518cd20a64abca5b1c6a99a5ca8cd60c94155e7110557bf4a33d8c933441b1d3633466af496aa49699282abc82ac5967d0d62f46ab1ccd3d8a931ccd4d81e65abd1aaaf2a4cd65a647aa0a06d9aa4293a322e5fac131cf6106c74d8cd22a8c9928290594b042f5420f296af4c182b1d96a7))
(br 130
(br 163
(k 8 14 0xb30792bd7a608b32a21c4c137af53b4108d1c58249d4346566b504cabd924257a425820fd5ab244c57a4c572324b93eb2d3a15ec90f6b92f4c10c73057b0949c7c284ad639722e6124ec3f5829d07528488cecfed55ac5407988cec94a36a15a89310a9b32c6585b2d653751962d46f2328d96e7624d426d05aca4c79da0d8231c46c9b3989b6384e984b6c10f68da764dad592a71463bd3a6489d6589d0f64db2426e12bd0a5428a54e818cdf15264dacb579130f6cb07d8a8455318c8de7b25d3a12e9d2566d849c46598d8e0cb46ea23a96c31b1c1ccda4eccb638499361b5968dd44529d463cecb6a71de568713bc9b248a33ac2582274464e214a7147b042366d5e87125494a364b61b3b60a6d6ab1)
(br 157
(k 7 13 0x2d48ca4e2d50d4d9de63b046393a224b3788a55a842a4c9286d5396a9b3bd82b1064bf55e0fd92b2546638fd31c55d268b1fa55dde26d6249c940c6649b5162d936325fa26d8ea7608c11826f2948cb2438942609664d8b326d92a714a1c5920da64cfca50e236b0536b15aca42bd923f57227582162c71353f5728ba784d922639fac1538c71fa5698e7f27464a22d511b23cd54dac56b15)
(k 8 14 0x46426d8226a4dad67f1b0b54d87b0da60b2cef26e4a4fc9b32e321829b8dac42623883696a7ea2d82bdac94a22ccb13f92bf4ef64864a7465936f118e26e4ac10e256c4a90692cfd36b55895b305261164d88b26d22c109b60b1c3066a465921933f4dad54f2918e608af3040f27ad6ce27eb1cf60f644a045ca4c5288325d8e6096ab10fd4e89d5a89d92b2546514fd0714ead41949d11a38926ae2756a7eb04609fa172b553838b04f13f5122d4a78bf92bf53ac9458852126d3f4588fd44b245e94ec7135324a558ad41bd121ccc74986122463a9d9224449a6a529b452ad562c14d83f53ac92e4bd18e1b4a5578c92953ab118e1fa8b5651231cfd2953a4d4a558925232a764b05971f)))
(br 136
(br 94
(k 8 12 0xf72c43dcf31924a485ee80b2483901988f7196a73ca4225b473de12c71968d8a2cfd318c93f41c20f41a2d1c972fd622428b26dee22cbf0973e8c75ccb602a90c79282966f3d324368ea528c70b38dd1c63cee7b195388391b8c87b2ce6ea111919516c9276bf7b93d4b445afc9689b92b2602cd11b14a989673b8c8529c5364649b27e52c6d37137472322ce5a2ce6f3b9e88ccfd0720f3b57c1b52741e5a41ebf291aa968833d88383d1d6224e92a6c35936af0b34de7b1b0a5549274d4d64d54e5a438d76768b28e49c9ba990726cfa41c9b284a966cb60250c9ba27354643dc9d1b0823e854a967a8397f3b06546636b314a838b657cbf9da6deeb5)
(br 106
(k 8 12 0xc73346399a750cb3255e788b92bd9a7d18e2c5e30910e94897454ea5891b2370159936101599fc809069b3dad46585fb344d9271ad168dad60226ab51ed1b075938b5afa2dee192af334f119a2c5e3251164d9373588b7b89b58ad653530a93c56215ecd809ee19a0f26b31c30abd1ac92fe2a16241d26c928c7ba2acd3e8f10fea12028a8f74555ac919a0469ad9a1fd5b1564ae41371566afd161072d1359e95b371de4563624a8da0c8acdcfe10c9b15f3535c044567a4555a8397e324b92a5462fd36f714a1f4bf4dac56b3b)
(k 8 12 0x77bde423dd2216b3da36458a59dbdde30d065578af31d5b1523254c8ca5b3b4d92d25b3b0fa96ca56224ead9eca9c6c8b0f652a0f3b0b38d87131cf64a5161dcad173079dcb5ee57422c9b939278d84dd16770d0f64d89ba98459365731cb9af9311f4b0a0eb99dcb6022344697c9b14d2b4ca14e3fcd57263cee2ab524a2b45296b1916a52a6d4e4944dc639355cd7d6a2e4c7929fc31e76a78a8930b53d8652e6767f27622a5cced16456368d07b5aaa6af8b516a659da6e0246c329725f96a4d51a8b086a2a6545cedeecd)))
(br 90
(k 7 11 0x8d1ee58cd48c91ac907935962a520e3585fa0e714e91b20e711e283a35ee8b06d41ca558a6c15ecd3f8ad3351a284a593d8dc04808c238a756628475162830f2578a2d063633697014dd1c5749b3dc64ac61a3c4b18c87f46535232404b19a9929b839593253526a58a8c3896264a6e2a26c6b1722e88d649fca3ab29d59857cd45fa0f2715f3ca6c468e24dbdc83a32284714d9fc38a744f50d4dac54b3b)
(k 8 13 0x4b44fc7bc1d9abf1722e5461230d4859a2772126f1557b243243fb355e5fbc44865a4d57e0db21244cd27592163350af8fb24598972c4b365d1c59a0f3b78864a329d13a48cb45f99228632cd0bf5196613ab12cd96f1b5a6409364c855e5350763863838d157b1904860e639c52652afc46a32c94e8a3a744eacc4eac451afc4aa36908ad1f4839fd215793a51b241f5134491f4b89b83b1de2242c91463fcfc3be1a5f88b1169351d7a89089095a29e4dea524213a7b32cfeb366d0428aaf2c5925f8c9162a8c653a18ebf325198a850c6452a2a5c966c914a4fd159dafd9a4fc9719aa512e28d4abf13a3695b46d2e28d4ab109d66acde325)))))
(br 73
(br 124
(br 163
(br 100
(k 7 12 0x2e4cd17258b1c9b89d082ac4bd3db1cdf4f1a229d9a608b129c4eb458f1f1ea31e2a274cd15a4e89d68c548c8ad2362af50fa1231568b569a4d51114b21464fd26e28ad14e89d63973150fa4648cc55a2d59d9114851911147d2726f193450b2d23efd3d57a1fa96c7c5e8da1b5fa0db199d936a70d5969fa2b4fd8ab460aaf)
(br 130
(k 7 11 0x53c657a4552d29e9d58b1c3f41bdfa41c65321fa8f68aec63841c651ec1182448913055a68a565d9fa17a638bb2f4b1a2a74294851066d539a2c117afd8c8b12e49da9c4dea2296327eb462aaf0d52744c9a2fd2e55e0994eac45ae5a4c4a77eaf58e0c708348b54b9968b97ea64969fad15d87e85e9c452bf4f64da9c52b45831f)
(k 8 13 0x13354b54639831529e4851f5ebf4152c76a853aa4fd05d9e58e1012a9bca754c451f5e89d2528fbd45c86f3441b63e995db545da42214d5578a70a76397285172d58faf52f2d043ccc3eb453a1069d0fa4eb1c41b05ea13abb11e3f652c126e2bcc115ea73465247caf41b354a2742a49957b342655257b1c388a91b4cd13268a7506bb6a863d2c63cdc5387aaec53aa46a9ea9d14a7ab054212d274bac713268aed068f14e1ec8f9bd3c7e8a720d8e3f54a27453b1dea4b521345ab1f0cd7a8716a8f527468b552e13a23c3f6827b63a147ea941ed8e47bd4a09a2d541abd7b19)))
(br 135
(k 8 12 0x1fabb1657e9154148aa52fd47846c54fd4153ac107f234a98a860c1460a34a17eae43c97e5388f07159a74decd232464c114f8cb1cfa5384eaec8a8a71f65ac705d96b05ea094c9c5dd453a9907aa358e4f582a782ac44b58e4e99a2265ca75fa808305fa66a0445a747eae42354ec78ab243d505378ad20a994787aa0c82a658e31c5f1328329eb11525c83ccc50563a9e7a4f45ca0f2d18e4e95b190fd4e8f563cc66611e23e6e5ccb60215e2658e551374f64e8cb346393a60c1460a329ba562db0598bf652bd13d93a3222ac7548c724e4a440cf5158cabcfa2fc56a02c90f2bb176a9458792ec80d0c21438b1cf32718e66977190bb41aa532d5)
(br 95
(k 7 10 0x1eed59690125af766c4453d416a93794864a74bd1aacd808274a1b1e4abd18e9a925968a527682d57bc84669aa4944e99ad51254e982b19e882a8a9d1a32d3049bb3653191376a8af047c653ac71aaf79289b50c5894a33452d44fe1029d294cd8ccdda241457c6422d826688f57cdc2bcfa45ae4276862751ec728615a8b66976465215787d122d163b569f15)
(k 8 13 0x2a64a93a0e8f172639156a94b4789d31cdf4f0bd5498228a929eabd3546ac558f370de142c79b90752c66982639766f0bd2c58e60cdc0ea42a9d275e8c72ea0d1e41c4a64a8acdc3f49b9a2cd52842a4ac724a68a757a12d4eb4468cddaa835793719a63a9c3053a304c72bce253ccc6098f1514e1828f1be6631e2aa1a7c641a2b1639761295e962c72ecc1478949bc588c73f65229c7eb462b375785c9823558f15a7c141a2c78a8cd26ec71014553a2428ca2aa709d8aac58e6fa79011731541cf71254664e3f496b560e830d519b0115a9285693b1913afd68c547f370cd7b88d8a8fd137152f5054e9bd5ec9))))
(br 130
(br 163
(br 88
(k 8 13 0x2ccc90912268fbc43e91b15a893b1a32b1670d1a3150854b8a7344da3dc7e5a1b425c838f846cf4f5346b67b0aea54da3e97a1ec8f46cae1222a89a3f510831bcf6599094bc9c8991547c644c92b2727b84bbd3ac71517888f1bd0d0de25cfe36c7e5a46459bbd3a4652d25af113137a768207f428869fcdb2d68889454638555e9ec44a3c3447b45459dbd5a2cd315e9fc1bc4a9fcf62f52e1226f44c7c1fc6f5687f31d7a4ebbe12bb11a5e8d53694a18ef118e9110963a745398e5d9a2849b69a0db114e4911329d12a4697a4e88331cdb09988c70c71b6961b676a718e5dc24324dad18aabc4658e23e5b14621495638da7b26c23d06232c737ced4e27463a344e8c72764e2551349d1e578bd1b4958f92612c1)
(k 8 14 0xa9c24da0de5723e4e8f2849ee8b3107b8fda4a09313463efd0a798b1c1fad1378a507959d94ae0793facc5994a57a0863a7498bf496aa23c93a465fb411de2bdfad10aa31dde2cca13fc24f6bb05dc65293783da9c7eaed1e3f4c7578379422bd1a6d3f450b1e3ec10af15ead6882755aa3172c729a8aa62af17ac18f83d936af04eab5461ed8e25a7b12d276d626da331578369ec9b60c7ea6c901ed09344fe77acd8e091648951b49168d3478acc12b40ae6120ef36922ad68c555e2242fa5cb32e4418d1244de9b15a49c56c7d2e345668a9fc4c841a061268c6576d5))
(k 8 12 0x1ec98a4e8ca642ccc18cb442b6a1c3e5a93d044dd0d9389ba1b273791922477a1eb313b314c9a2b121e4364e8cb545d9314e90d31c53c3d822244e9e2b36a859892aecc748cb44c4da21e495debb5994a9d06d63877aed1227477a652559bc487a4a21a639bd4ec158cf435436922b15d8a3162bb528fd06f3bd3a648d16ab1c31cce264a709d5e9926f3dc3d6615af121efd9887ec642c51b0d14e68837a9cd186c9c8685292b2a9366f5e93d0b137c349b3f54f0f60ca45693a3045c95aaf29c5798ed13d8b907b10d1ec718229e8d4658ea715ed1588c715e8b12d6389157b45ab15))
(br 106
(br 157
(br 136
(k 8 11 0x2c434506a933417315548a7acd9a22ad163a84454fe2b492916a7acd9a1a277ac58e484cd19a80acd070d19b89b53cad15ad1afc555ec905da945da4a45acebe2ed1e1627ba9507578c777bc4598a98a83caec64abc9ea2a96aa60e1e20e23fa94f2bb22aaf3e85e992af0bd5794a54aed170f0bb31c8515af10af308ad45b35661f4d15284588568cb43e8ad45bc60e2bc7ba5b2515e7d11a428871465699a639aa2c96b462abf)
(k 8 13 0x3bcbf1762ede249cef66c3c2ba86b44ad10f4352136afd5e0f30f0dabf5d8569a2af0ad576eebf21e43eeebb788bb2bd0f2fc20d5e1b57f7766a94878ad5f84c9e58e19321578578c777c64bf0bf1e5330f4e8af31c5797e77c849ec3c5f921578c777a1f7778877c94508adaf95e5f9de8b66acc63863afc9695e63c3d22068abd071905da28d196afc16250c668a96abb0f4e847aec47b1caf1a2bf1765758f0f78c1c878b1186322bebf4664a2b50f0ad64abc20f35aeafd1606157a74a106d2749157b2464a5a0d69d8cafda315))
(k 8 11 0xcd176f115f5b15f07176638c72ede22f459aecc74e83f87b3c95eb3669bc478cd3f95e0feb32be3231c8f22aef0b919a6b64abe5633464abd3643466a2b19232f15dccc5e98e24f0d5d9423348692b26e4266abd922f45da74cd8c857b1c57acc4e8da3fa32bb78a6457838aec57c64c936829a839f592af48890a3ebb28426d5ec922a25c83a298e5dc653a0ef3d98eaf0fe1fd5eb315e3f89d8caede2d117225ac75989b19a324b36394f4b9df2b43859b1c8cabc9b18e464294dac957b465233466a842a51957a5d7a0ad2a4bd41c54b465a66c641526faf8794b6660eb2d84bc57711))
(k 8 14 0x32abc5ca344dc732e55ead077acd8e578579dead1293bd5ea590895a76af4888394af704a94ab13f9de57d1de30d15e878a29ec3dc36522e50d80852abcbf7b8b931c5c98e7b1355c8f753cbf63a362a0c7599bc5c9667f132a6a2a22a8d294855981c5327b36abe8ecd1ee43441d7e87ae6022fd6221f3d3dc1ee8b293c85994abf252c9908a543c1427947cb5760aa43c3ccf6620e24a9e4a12c49983cb58e1df2d41c99aa3191721de89a2c3d524dd0f2024a51ab308f2be326497e4f61e1ee8f1925fc3682a51024f5298c89b929406beaf2524a58e6f64901879ed9a4241a27f3db340949b4f7355792b26c3f8a2cdd5e7b66b242ecb1a290d1ee57cd42951e3dc792bcf74566c6416d4e073539ec3c8d13facd9a1628326a2e50ac957853d19539627b4c58e2c46394d41d1ea15d8c72ec21562234f6af4bcb68ebd))))
(br 106
(br 93
(k 8 14 0x2222a49d30932205a33f27e9b88aa044dc46be2333f41c141a2b3294fea78889fc3fa941f62307af9134645495b1109b3e9a25b1529aa32839fbc42cca53fa9e4d5191074d9118c892bc494c666a839f90523241d154fd1e3fcd44f4fea51355194a4b5154f5521373f1125698e4d9e44da2c519372d3f87126c8aaa51f11afad42a2a590a5a1e488cb415a798894b513f88116a56c444c9165aa96320ad4584555a79689154f48acb56b1154c3c246222d66a0db192328120e7ccd5324e87f1c48c9213c4919aa6494a320db1b9aad54a0d14e96b594d47ca94529014fd075ac4536bf)
(k 8 13 0x345625e95207f22542bd668d120d8e22b254044a4fe9f88acfe4a2235f809de5b1194e90d4651277a0d6a9b0b12e45289d8a9eeb5478c913a464a958a024d49ad7deeb59f88a94ab52e43462a449255888ab455a45572c907ba2aa15c9154d43462b112956a11b3456a8929eb916a2c529455a2ad64cdcfe252b51725a98f1540496a3254ac61ea316a25aa141422d9ac919288ad4688a54456b3716b0f3f83c5373f88b77a1ecd04dd7cfe1fe1e77ad60221e77b1ca958acc295354056a6384e88ac95013fb34c7058913119f98e12d8aa03113fad5362b4a10a12466ab50a14d89b0d7355ac048a84d9760e7ca7516bf))
(br 124
(k 8 13 0x87b3451ae44648d4e820e1e9d4d8455297ec144dc3d4ec10f52868cb34fd19a798786f43e0abb0465052da75823459a12966a6576bf05d94f63c64638c231cfa539a30f18263976bf8a8275822ed7f1913a3e9a22ecde465024554b0f7a89292d68aecc182ac46095263841a74b30834ea9cc70c7274de9faee321faa731c7e8831a26f8caee0a0c12a602949052953a9b31c82854a029d528a931e22bb87901202cd31d7ebd07f404b13dd46166cd0a75691566a8d0214efd07f5191553b357243cbf2321212b5164951568d7cfe0ad99bf61ea3099d3c92d7e4224b338c93f57e2a5f8d122b010a77ecce1e9b4e83462a9b09d68a8d8ec9)
(br 130
(k 8 13 0x3fa8c9b10f5a90f60a9c14e9d5198e274c75a87f29cd130429d724ead4c73dc5407b5090f60ad53646c98a748f0839fa1f2916a7ea1e3bd0f9eb054e0b598982fd0b59b9fc5994a1bd835f09d8c84e9b50646c8f5acfc13b4323d360df2d4a5fb0f5daf45f85b05b539b50f608d129436b052913b1513a86a37470bf3bd3f608ef4796c5ea5a4b61a7893a8d9fd6a2149112242a64d11293794ec15988cad45aa3283112528a760a3c21ad15a868ad66e7f11a455292272d3fa86326a30f5185994aaf9fd0f26a8c91e4b61e830a53f915af8409e24ed0e1e6f0995693a52afc4a8b6cfd0f4d88908f8ad7cbf1365fcfe6a57c8f2fd3f8cad576b1)
(k 8 13 0x1630d1e23462aad11556b1c0ff355190d25a8d26aa321a9b8083facc9aa8c31cd29b17263a362a3bc9693f8c9df0d14f2b66a77ae54e4b477abf0d0da9687f86a8d62b51726389b11a4d8feb314abf809ee1362ce330d21eb953b3420ebf21e5f9629b54843d4a9b0fe1fd7e87acc4dbdc64899d3d3f23e3287a9d9a26e87a9c20e95494469bcef7b88791e8dd756908f3688f4490f3dcb60227eb4c650f23609f298390f3d91f2d58a6c8da7e879de4351b80acd6a23c47aa4cd15214f2d2a4f30f0344ff370ff5f43cae29e87cc58e0712254f1926ca947ad576bd))))))))))
(br 101
(br 127
(br 123
(br 85
(k 8 12 0x324cd2d466b1c5899a264955ac4c1fb135a88cbb40df5d8da26b56385891ab554889b1ca904696e7eb55ea24274b53361a24c49b34b55e889c949911328e3b4108344ad552a508ccadda10e3ba14c97e889af58e28252c34fd12b44e4abd548fd43c96c4463c7c3b5272b0fd3b4ca3ba568cc4d9af9046532b52c4f6232913f4769192359ac72d50e1da8511acd07896c42a72c7589fa9d11a4c88d78ad42c6124c96aa93b87ecac66c649909fb3632a723210a7766bb44490e1fa9a953410f12da34eeb58988517a7ea74234c24649ad05da4d54ecd0993f4aea3444cd4ee43ad4264b53baa636b3)
(br 100
(k 7 10 0x3f47eb049b906464fd89ad4528224c2bd5a90d08cd4ce61cc8cce4c6bd60a9c7a9da8e91914afd908b1294c1868fd29c21562ed7ca8c4ac23533437a9fa24444d1b3abf4857689560843a8c46d063da641331995853a248d23299a1d7495bc44b4fd95a2621e3690887294998ca156ab3)
(br 90
(br 94
(k 7 12 0x44854a94c18c88ca22a53066e0858cabe2a444d761e9b112294896691129488a24c1aea9e866323288a4223c8718c22c5b438349aa46a9c8f319b67e2328b1a54a18c8f60c4c2be87a64ee1775f11396842c6687374385709531a34feb3)
(k 8 14 0x262571ee335326296a122a72d90a5444cf70d28607ba1c6506c704198e36899139b843916472368326e7b8cacc3f6a6282fd898459768328c3bc4e1a4650f0cd16c4f2ecf626abb4dd0f13083a990131c6c1c6328888cbb535428a6c65114a52b2233566d0d660505fa86aeea683232448ae925a6c3e5e46857dfa8921a20dfabba098c4d838c6d0d07ed0676a9c850646d2b11b7ea1b414dc506570f5192b46d665754a941831308c98546609de1a21a9fa0c9884b5254d4fe339b45f9fa8d5244c54a0d8eb10a7a9a2628c31a64a5a6c8994e4d9ec468ee4da961a087d0d134ca2c3d847ebe7898d12a72361ec7898e869b6388318c22ca395a7a29a752c4db3113b9684193151c451a8910d4190d4854626c9ea0c8931a9552d5))
(br 120
(k 5 8 0xc12a429e7e60b1c43e568dacc27536588a72ec5d8a718e7e6d1136391631d4e5352b84a2552d5)
(br 80
(k 8 14 0x898bb7ebe58208dcd54eb366a9429572589f213ab112d89a36053cfcdaa54d632cd59bb44749ea5af954b54119608fd0a796a4aa9305f3431f21b521212fd9b854be453b0633533987c8a72ecc19ba335327229d820828c912a75488ca1ea766d0cc606344a324664a76cfc5d952f906353b06263f454cf245b34495fa46443cc22abf5762329bc9552f91195389bc75358491992b052622c931199aa4a1fe12c11164ad26bb0e643cfe4b4a9c66c24952b849190ff379ab3566bd)
(k 8 13 0x2451ab30a71228b20d6660a94528c74353a13ac7768f908742876a1e72b313959a74c1099091aaa7e87769517ab1caf859bd532a946ac4888a75884e95266a9d122a5f25988dacd82bd11d226958de4ad2725548f9177297e83192646acd9a26c932344ad266f0c6a7608f92a4548771514ccac4990651ced1b0d16663925548b31669d21a92a5aa946bd56218f43234458a5265462944cbe52624c498931ea4498d4ec74680c79ebe5333b1f34341aa5aa23c54a2c638f931a9c445215298229452d75f293099319431dc7f49acc29cc62a4a7448b1202cd222a97c849c9582304cd59a357b0f))))))
(br 93
(br 120
(k 8 12 0x8b132a913f41bbc48d2a77b34608c7919663bd3a0c148cfaa90fac713ab37a8c73bc5490689cfc4f58f235aac44c93a4ad2a091a6d46991362324d9b48c9061239ac6512cd4cad444c9ec8cfeb163841d4d1313aa8a7e6d11b9a9139f89314da988dd4e7a6f95a2452e3a29c6f2569996892a752da888929cb503c934652fa667b23548b12548d9622c52a194b51548d9b5333519a5892d544328ab3d0de4aea26d4c93b2a29ea653b19045cf50227a6f425261bc4b6568cd440df1b474cb3d4caa566d5)
(br 90
(br 145
(k 8 12 0x354b72f48c9361a5315e83f9064da65aac70d5599190ae9b0ae484de224fe4db542a51941ac58e20290a6c76a4b5127e3b6431923292a7b355ec6c2c57a242af8959bc4f65e63a8af5362a26f24227b2108f20d330da8b5496a1ab115f9e8485066f1aa63a8af5522f4319533d0951ec9b31cad6f0f0d23d87f20c9b2327b6392b46566414a95b84193699132b3132a96a8c721a96aa562224a92842f8c637a646909b266a280b544d53f25ac45989b3188941d4d7b09)
(br 141
(k 8 12 0x20d8f3105777a32b31314c89b2624493626a8941a658e1b552119438a9464de2329acf4ed31a6566d512b4fd5215283639deb1106a5a1e44c22d4e4d90753989530df1321e6315b0e2add4cde43a0d120c67f1328708ca0c3f6a68b508ef4c9bd66bd0a9152b3059262bd33bbd062f48c9fab34387ec4ca9af42835341aa4ef1162a5353be763bc828a9a0bf6a6b3378599bc2cc33bbca9a0a0c2a4d559c3cc6a5)
(k 8 12 0xd52f419ddea52324657a6aacc4c50625b19599315e87b20c263194cacdaac70a94182631f44d4c50aa6b35e819e42106677795319151a9a830d52bf4153119f8d563858cfd461ec869bcbd090cf5522433d8cb55670f0993d8c708752bf40dea58c69998c26a6354b1295464247e87e9526f87a940fea1098d4e329984a1e7eaf43b5325489aaa2998487b1be1ed559cac22d4a4c93f5e8a5116995b8d5638589aaa91626a84b5ec64398fe4586d3dade1e13134af42cd0e24269505163da95fb13)))
(br 80
(k 8 12 0xb33bc7cbf47e923909194d4fd425667790912b213bd32cd2dc4e9da166ed84ac41831d8780de9ac6d2159c643b6328dbbd9a1666f236ed29c89a328b0939291b7691343d0545ae4499514a516c17ea94495f291891cd4929daa3c659a0de59cb48cc8c609195989d2ce472506d8cbb636232a71195987ccb51d91d3c2ce5624d19898b72a49b91c961e4b5191670f2a71b16689a9ca99130de9bd4d8246d1d599f32509ba2ea644ca9c6d6644df2ed7e92d23a8dd1535257050c62426f18ea641526c11538c8878df193f42c66a8e9fe56b31dab6905a88a2a571f3b63211e4d92626c894199c349627f9ac8e12bd)
(br 130
(k 7 11 0xbd2c458acc0df255eb0458860ac57a246bd4d83caf56f0f091a564eacc4eb1c95588b31624eb1daa2a689304a993595acc1632b3f98e2a71926c4dac5da2c6a3235ec242054a60808376d4d4a59a0452b057afd)
(k 8 12 0x215da9910e4ca749293abd0d52f53a4948b16f9d94d38bb54a3e41bd16a50c776c8d32cd08b3e54a54cf90a554d02ed5ebf47699a21a8fa7ea927eb3132c76a8c71db3f0ed9098f535ec243bc76acd4a09d63bb5620ed5293a4cacc4e92d3b49d33532c76a8849db311db232cc3f516928fd76a957b1b059a64bd24aa0a94c607ccb57a7a99a27aa9465aa9907aac45489d8cb5567419d880cb46a89b86d44a8852c344b49d9eb5553411527a8bd4dc94225aa0cb515ec2646254f9101233292e61a3e4b766a942949e9a6ca4453d24a48e7aa922691ade5e294a925a48cb39e85ae472da8a648993191a9df2bd13b5996e2243786f4cacc379214cc8d5222c9d808b3125a6a4d1b0a545921465333b05498e23df259a66777317a3e8a937892a56166419eaa53323a8b54f30f)))))
(br 99
(br 118
(k 8 14 0x9cac4cd2428489320490a648d4e849a748d6688513a3d4f242c844e90a715e891a8c9cacc4889ccfd3a830ca275ab0958c6429d0991898966fd5c84d2329d04c92a6f42acc8da470958c1420c6b4683bacd3a272256a24d4fc891054b49a4667eb34284acc53f2cc59c6c8cd0c8cc8e1210691a24b110a225faf95e9431194e88d46522b31199dbe4488f9388908e2992463246c8d9aab015e32990f69b08d8da9ea64c42ac52d3610d638ca64f613196a64ab44c84136589b66219a99030933532b90e9b2ad131b41813b539888955c649884c512bd2c49923eab398892ac9966c245395611f10d568941c6e8645c266570912b55818677194cc8414731a153214e8d55c6d660f6ab17aa70952659b0914e5585ea6c46aac46a9e721fc3f936a7428ab11aa766c6e46b5)
(br 88
(k 8 14 0x3054e418837a81333f54a0dab1904ea85ab231522744656685166a97aaaca8a324653a096a34de23556855988d60c14918919fca648c44a0d56b5053ad65a2d491ce45ad0c60859946c1274b59cca4126bd92853ad4919669d3061a1f49ecc60a434bd3e5eb51468bd13ad52d45aca6322f4b51129188d35566126bd1127c89d0a7a8a3566f5354b5268a716aab9fcf5530f24625691a760a43c9fc65050fe464ab54c8d7a6a88348c2f4aba19cc44a462252355aa56b091237789324a5399c4c94f2d12396accc146923246ab08d91c156a4744191353cfc28c5b8ea5a4ec994167b232568e93b968879552d0a94ccfe7ab36a8a8a5ab308d29d673f0b58cb05eaf1)
(br 128
(k 8 12 0x78a2226e0a1132d16644cbc7b4c84091d598757caa59aab23649535848c14fd1346c27cfe2254e49c8e5a2151b1530908ea24f9428f954cb55629c2472549aa4a19251f29329e469b8780d3513be469d142c182887d0c1071b48d3622c4465a9aa254f5310f9892d448a710f31a6d8210e9b0dea791cbd6abd06d7888dc153a2428d9fc78a25422857a112992744e90d2748dcf532b31424893544a9c226361e290a647b91a6d6ad5)
(br 143
(k 7 12 0x33411b313e6322064622731126474ea4c96353c8de20c6849e28948c318f13da9d6ad52861431910960c15260b57ea6c89a9c9f0a29827ca8428583057ea4e96415193e44263246c7ed2c98cb56a89418cd13e49aa48c89354d8e46bd0a742490a1298cb5124b5f22a64629c9d1d48114ef114ef966878c8c4694348cf69d0992365a1e28d7ea256aab)
(k 8 14 0x3e52210a2ac653248c9a8918daccf946aac4891a44512b504453126a7e224c6a91120de358c6a959c6d1a2042061ef90c68da2433447502a9878549be36b35084498c2a636b31ed6a0c61ee7f0f026c853f8ca0b2378b543e526153313e61e226364651b11a47511448b517c5aa26622843ccc5f30fa18cd16a9b262a910214d4244c6c102a9508f2354695ac8646bd1826688d1c46103bacebb1b0c2fd48450d23af889235e2a711a245660aa997c891a1f253d5194e891142fd07b4c9231907946d663c51b919f28d53b355648ca71423354ef91ea3d53a22f1943dfa2859a3d441bf4a75aa245089b5a83087e9862e43e4aa14985aa334353b057b29)))))
(br 135
(br 128
(k 8 13 0x9ea429d59b5464a0a1265191610b234d91754c354a1427f2a43f94e18e86285269b04c527178284dc8c4dd0e4a8d5eb04262d5a18c93564206f1edaa7f08b53925354fe29e2e0c66a9feba8d598a52461c4a796a2eb15484493626e4a1cc226868b2ce7b5b106a195c3564618d160db3f39a9c96871495626a8d5909fd7a2946a982a30d53facc505214a4ff1320a26e9654c8e1ab50ab29c8ba4d7a1bc1555d9ea9c929256a9fd6611a4954a29c3b913176aacc55be44b5253f9564f4895387ccb52549af68611ab33e496923928895aaf42cc8ba4cde5aa9552224a52cc2254e5ac4c2f49d1f2a93f884a4c1ed3a4696e2e4252516d67230a75256629c7f5257a14e49c962e7cd0d6ecd)
(br 148
(k 8 13 0x32458bc426e1a136812554e09b4a92326c9328cb346c356222c4693651ac4a724d4a2c49b2cca70792344da84c2935eb046094a1eca52dd162dc26cf65bb252a5983490c7f0e6575e91316e45d0d64a5478acc48cb346af54e41517246136a31cc609fcef0d09b9190639af562b50a5599f2444c15e8f913a29c9352acc4fd422cc9329d82bd8c8bd0a15e851a9582937e87ca64b31115e8952249159a9c4089544917528f145ca759a756ecd)
(k 7 11 0x59bc42cdaaa90daa1923354f9235520f93c91b112862a47f91a857a16e284aa5b28c6a9473b17a3c4ab4317a28491235571b59b3486ac6324d5a192306f9191744b55522621ce7f4311a6a8ff235e8a507ea26c237b2446af4b08459ed0a37b5566b50d59f89faa44ca750513f54b55660ff2322e9f88bcc4259573f3992b23ca54fd461fc45caea391aa49f8ab3989b0967f91af56ab1)))
(br 141
(br 96
(k 7 11 0x10511622d6a9d20a8ca9c48d1a5a94e1fa9696a1fe0b4b8f84965aa10599dea995e5ab508b468734d8ff0580af44fa462548127d235188e97b4346451bf54e1faa38f89f08d5aacc96bbc09b5a9f65a8e92326e4abd80b2448d7a09539966f56487f788a72341b6a69b11aa326a1bd7a7f8288b9cc51bbc9189b39af56ab1)
(br 102
(k 7 11 0x17aa70a329d6aed1aa464b55ea2453845a85da0a344c04559163bd46ed116a75aa943bd6a404ed5e82d5530112a5ebb5562a45a91a16a89234c6bd53854c04ed29d472315616c6f48c26a919eaad4e057549aa2857ab5276f148c46aae022f45e91a28c8d242a5a0ad45286f468459bd421532bdbd4741c6453c8c8e86b0d73546aaddab3)
(k 8 12 0xb113ad5039d4c635394b0c705449015987f91af4264ab77858d4d4b17aa5cfcda1564ca5454e32bd282a5bbd1214e3faf6460c650af4b7a64ab59bb42aca508d215dab3648bd548a9152156ef64854e62572528f819e3f5398a0d7a891922ae520612baf42ca3446aaddab317a7788b15333946577694e29c98a7a3bd21a094117b31146a9c84aeed42952a55abf422480bbca908d4e84d67a6953acd6a0ef4eaac469fab312a778469faa759ad59240448ca380bbca92462748913a5a89d132b577cf602b36a8f515277ad43d552106ef2a56b3f0354b59ecfd5228c92ad5df230ef6a894bd51a132d55483d51a54aac7f4eacd62f1)))
(k 8 12 0x27c2cdda53a843bdda53ad43b542404989318c89995bb56b090b594841a94a10a78c82ad0e2e4645510b3189ad5dafd0c12d652474b5044ace26d580bc476820566d5508b31da9923e3bddaa55a849be55609aa064659a8476aacc123e2b89d15289558a19314cbb491c05aa48cef07515d1f91aa562b5848ab29c5c8ab5a8b32ac90ad45a9568564bb44f8931da60c144e9dab5528f911694b0422e9d609da9f648b522e2f93e7cc7c7793e325f2ed55d2dfa48cc903fc8d66d509f9196677ac4156b59891f1629f1aaa904ec15625abbe461deb160d2de2a3))))))
(br 123
(br 85
(br 124
(br 102
(k 8 12 0x43463c451513d5058f1f0771fac749c3c57a2a8793276cac2c295bf5da18f350ee95bf68225c4b8de6528277af84c9daaf1524693248d7e331307554a3e47d5f2768eaa4a0bf5358683bd7e2611d4f4dea91063791b5f135468731e46118f1f4d8185ab0d14b3d4d55341135468c72be4d4953569e6f548adcbd5f4dcb6221d4279846b25e6f0c74d8a50b335a5c6ab1d535f0ee4f4309debefd878544ed429c4a892e578f2a5076a158e991111bced4d58e910710e24d378ea2347530aa63333)
(k 8 12 0x3543266a8c818d93354663eed14a4b4fa8f84a9861e7688f1dc4288518e3eed64bf4ef16225a85266c97e93344c44dfab91192331342b25da528913bc9993589bb420d2b77985aaaf22a42877c3d1311a45444c4e6a77a85aa1123f4ef4991a7910f499199991989a157ac71519593358887c750d22a7d5284a94a6f185257e84990d3f6563f627412c689c9437aa60e31d23c89a4a10a738e9bed64b51d1fb19496b2186221533f5266f52ccd7a11b1521e9921f2b0931be5a0ea911c4611be1a090cf58e612be4f50d2632da99be233326aafc4daaa9))
(br 118
(k 8 14 0x1eb419987b8984b912fda98fd5047b45676b532415e2a454cd212b59a88fad5fb2b1922c6323253a1aa97454a55784d62699a76af57c99cfc9f9159da556b0d2128c8a9c7dfa136425fa2154b3304cc9f3f4484f52c4d6a2a7191ed9a464a9bf52ebd2a62d495c242a71f5ebf512334b5276b18ab1c3348ebf42656b1989acc528912d6224742d6630923b159584b9661664bad62205198ad4a0a94b323a977ed4e36ef)
(k 8 13 0x468f6790e23c933448b3308ef0c28d4bad48994a1354fd5399a352e1c45ac6487a3566cd26a7a827ccd6a0774fd478e9213d53f97aa7334b87d226b5141219273352aa42961a2cdea5e8b32f45997b19097a98899dbbd6a0a577abca30a77e9de9d8eb242d61a21ecd08980ad45ac457a4351522b116385ac348499a5aaf444a2a46d3388b1d36162b51097899a9511325c84a2289a256abd2a61e3114244896a9fc4d12113138ab1e6a24b634cc24c611d6661bcb552c349aa6643d13090b5b992b424b5b1c5428d334b92127a4ed054a21e6f27e95c25131d12d4de2a20ca512d98a256a54c29506b58d896a7e898986f13c4dcca23e7b534fc9e96aa518e23e7e8999c4552484b51212d54b0d0aea5a895ac4449c3c28d0f3c43c65f252d62b2b0b54185aa967628cb523a648b588a244e96aa5a9c6dded5)))
(br 73
(br 100
(k 6 11 0x14b0d1da7ebe572a324286810b3b4ce42a53b5de454455db0d3bd62294ed5ea749584aac44ba944aa9e1a5989dd04464fd379662566f50ccc9da9d7a454bd17a52bf45e92a454973f51952c35f2c1)
(br 106
(k 7 12 0x2a488af48894a17a4ee5a89aa5f222c9daa451c29d533b9bb1e2aa10bb7c8b16397a13abd468f922a2628a9dcf59087717a4ca2cc77cd0ca690936890a12794ccad5231cef0f94caa4529de295154444592d4cbe5527922a7c9de25a5ebe552a117211154be57a8d9dc3c43d11425122872f4ee2a084a266f988a1cbd3b8aaa57643c3d92f43cdac73bc4ed8e77c5562f1)
(k 8 13 0x137668cd59a84a18cd9dc3c898a910d54a36665dc9aa8b6910d54cce5e11a549df2d19b19a9a5c54831c545d9824c8a930448843b0666cd97c64868a72659a21ab10ae2351ec10bb2148b7e952b99dc3d4a12154cbc574555952554854e3aa915311969faa10a14b8bb25d3244c2a5fa77cccde214bb304a93349797c644298266955295523f452972a9334669fa5490ac7ae8791763f58ea117263a1aa92a858a14bb33437932a97794310ac730431e86cd23a52aa65f0f5ebe45c8a5212b30ef96a267ebe4598b09133777824572ef9584eac47cae67715508f931c9493a63acc4e98eb10ef669334baf632ed)))
(br 151
(k 8 13 0xa159b3466a5c2ed1250d4a4b93725d66b5088af65a14ec1266cd19abd8cbe45292e7ca2a245661deb926650af4b196848acc59942bd17663ac63212f3310d31e324665618e36b30c731937598bd3bcc726e4597663ace2231c7798e8310ab38ad0d6aed0bd22ac750877ac5e225c88a1a11309136988bd3bd1252c44639df15a198c21a8a93c97779114d4222894d9b58e835ab5446486bbd3a2c4611f4a76081da435aa9777a0d6a26a8a89712f3588ad566c9084a849731c515375092e31e1ecd1663298eb5a184883ea0d82a514387b3450866d0e3228a63d0e1ebd7c859a847c98e59c644e98e31d062ec9d50ac4668cd276124baf426f112330da990d04f4cc65662228aa54bd0bd4ea2a88acc6693788a2ac7a1ad5da1cc578e7531ea5a97a2bddb4314a769821950d5aacd927b)
(k 7 12 0xa5162ed17263b546091166af4b98c7af877a966e14b0d4544d8a5868afcfd7a639df116a8a51435e84da0d8e18e27a0ddf1112a4fd7b1315f3bd4b0d0c79bc55dab50c73bd6231c639df115abc42f5fa778529f43f90d455f2a76082562aed22a6aa1a5e9df115a87f1159ac347e9aa22ab976be546c9))))
(br 119
(br 118
(br 126
(k 8 12 0x2ba84c92f4b910557a7c19282abd3e2d444abc2256ac7558af9985b956b50b555b1c1076355abe771f050aed2604bc1546b94f8b515350aed6e22a8e88d213415aa8c8ca125ab1d572b14612f29578214ae4baf4c9071245319aad556046a156a4dd9ab3044966b563aae771b0bd236b35085095cb71668d49c319568a94a0a1439162ad534495c80a35671b5a855ae455ad5461922951555c6c1a48d5a8f964ccd5f17)
(br 132
(k 7 11 0xb34f96e24d76a116e5d98f0506b8daac2ed0a267172ed4247d172ecc782844c7c44a2f1b09d95b1d56b112e5b84ea5c1ce5625e36ab63af44e8b74c92e1265997a24d772f1465797a4cd671750b348d9334b9434cd8e4cc5794689266a5acc4d966bd15e51ac62e2bcbb1152ed3a2972f39ad611273a9ccd6e0a0b1ca344c7c057449cd8e51cac3994152d121cd664b8598f34b8bc6d56b5)
(k 8 12 0x82ac458836ac60a932dc25cb34ed6a2cd561569d24eada962c448b56a2a2ad646041a67554bad42649ca1d6b231415a8d50aeb591aae0213ab32761e6468093aab0d54050e1e448b54122d591c0556b590827646b9048c8d56b516a2d46311a8713f46be6460fa19477a29f323558256a249d3b2382ac62ac7048c64355464b98e10e975cc8e2a47c167534fc6c25d3b8da2eb50a18d81471b4f99425e36d55c812f37cce36975e84f4b2c854a26ca125d7b1b5ac8e02cd)))
(br 106
(br 120
(k 8 11 0x4ea9ab108b94acc8fa3a948892cc939daac22e3a5ac4eca6662d44a53a8b9dadc5b91d55855ad62a2dcb316392932a94992524a932d4485325a87792aac1de4a5aadd3a1467d15251c74518991bd533d07d8a87d2663a4764a9d58c8c638559235bc3d3a2dcaf06d1466344ad63e2744ad565b89d91ad62a43c918b748e1e9d1562765619c4fa7646a306d598499b4256a2b19f646c722aaf58c1412eb34993e0b799a6c5b96a898f84e89d99adc459625596f3b878ab1571d1564f5673b09e92eab5acbe3625cc71254e8a30dac74cacc4953ab727e1f5460aba79f4994eac4266365b87d4fc3ea7b1b0775192e9d55ad64701)
(br 102
(k 7 10 0x4b84a52f339189ea832387a4c17a4c88d1e6765b859c8cb794a4e1e48c5ba473345e2af923646d4b8b8a3126519665ea84237414cd7213337c6d7a971461362f52f1b3796eb5918276529dadc24aa15e837ccd255983ca756e23c972dd6b2309d5b89d5989d578b551c5e1f01)
(k 8 13 0x8fa251582adc14aa3589434ce2a28c0fb3d14689add0c418d644acc4c5155bcce031715625d3a1470d5884b9bcb72ae2a0de6d0599bd2ebd27a28c37a5ea30d0b72ac214d63f8de999ec8603230a986a022d4ab48c12f5ad055616a9712215d0a4e84d93a575aaae47018d84eac44caa44068620cb31f24ca4e76ab00869722556b58082f53948602ab4e8599bc1dd3a2756a54aad6225c852cc42af44e50ab124e428bd4ba7499aa52723878a141495aac46d335a8a92c52611b41ad5572f0935089d558932ad522ac284df33157255884496220d3aab5ac8e2ac7)))
(br 124
(k 8 12 0x9d982a58688bb060a2ac5481be66a991a4c1bc379e65a2a56ebb16211eb18bb057b0f1055298e4148d2469f22e22e8f10e3aa5c8b8faa391a95831505bccd170b799c8e2a404a502a4a537c041865243454cb602935ec8c8085c99cba97a7949c5c45d1a528a55148bc551219d260f224495296bf330f2995dade1ecd0b7998af8b8b745e2a276287158bc3c21f1712ebd548bd0b73cc3d9b334993b41445c3c8f86f2861ebd0a199add76fd)
(br 130
(br 145
(k 7 11 0x4ba7455c544b53946c04a29458693a23c7755ac406f3f93abd22e5a82da3ca58b69b37ac61ec112e15616ec92c64a4ca761e06d2529921f254eac54610112e9d87aac46adc93841adcab28e1eb15abc43c9154e8ab13a935e81f55649d3949a74c12d44e96b151320ab4b254b1aa27d928ab5abc562c7)
(k 8 14 0x16ef13f45ec245e9fa78a2a3c4fd424ca25cfd45455bc4fa162af16ebb109589826541cf42d5fa2c45156e51556b57885bad4b12f6128911f28e127ec5c274bd5d8fd162f1498fd212c14f8fd8bc9c1ec8b5acaf0f127562bb2d56e183012b69d2c4938bc3c15693abc5a956c78f8b75d858aecc7192c115e5a8af31cb558c9de2182b116abb0f1275622ac5b957312028fa956a2c582830b5808c158976b30c94584eac58e282bd0369953ab15da4e1f3b0c7274c17e8c17885bad4c10ab5abf42dd6a6089d304c75ec240c6895a8ab2bcb564bc63e0ab51ad4c10559473d5a98e60c24274b551e9a28d82f15884e9fa8490958a4c7e85aa7612b75d83895e275e2b50af2ed6ab70ab57976212c7498b51831751ac62b2b))
(k 8 14 0xbb15e2c450d2396c042c6471587895c24f143d76b505ac2494bf41ccb30ab3996759295235ac06363343995659ad4c11822ac9194a669ec578088d476669d1365996ab1141285012667366a4e1e049a652554b1c8085b88d55cb61eb5092aae3e2c56a284b516a87add770988af48b858c364645c13f2545e36bd13a0b14dc3c2d53a9791c358248c5b4b3011621324b83fa6cab58c8d6a46c5bccc9985360299a6e4a46cb72ad6b234ec35e211b4ce02af05b956f1928b799a742cc8d94ba994145a960229b332953a14a5aa2420d4a9d5785093e52c049d60c5dfac9)))))
(br 135
(br 91
(br 124
(k 7 12 0x245731522aa914a3f4a927ea1133969e43cca41c5523cc357a0f2a51169993317a8b3caa5aabb12a48899294d522f1544846ccc991fc468ff2d19c3e9324562e794988948d431aa7d0f2a1c5c4da8a2cca6a2ea98a9aa2bd4b33808bd254529bc9f93d4a4f2995d83f91733a344a90d22a8094348e7aab529e54ecd)
(k 8 13 0x52c04948295029d13a8d80b345393348e02b5048e1a9d7888a9fb3322a5e9157a80c67f3bc35e3235ab2411a8b94aa925abd5a8a916a52af44894a0eeb09e51ab366858ad459b349d8aba1a46156952a59b151525e9235aaedea0b13688abd51a90ad429d66cd78c44434bd5d93322e4f6772114a44d233bc3448d4245d5d44af56a274a507752c345391222e894eaf44688d0fe1de2e794eacd9a2cc54c8c9da46bb7a93d27abb22a92a329eccc4551a574db111065589dc7d3336c744569a2263a29e7b230b129d524ec4cc5b3fc8c22e77294eacc0ba4ecdb15549294a93b48d3b2178b542ce1a45d0d5789d3550d1fa8487b1dc1ec9998caca14eaf57622a5dc4c5dc8c1aa4ea2c35516a7a1a471714a2743093b012ec29e871713a0f69d5dcae621ab17256bb91af4898b10bb3b91713528bb91c356b05))
(br 139
(br 128
(k 8 14 0x166b510d60ac4414a8c354a0af468a54d899cfcaf54aad9af920a22a8d8688d18c4951ab31595751b0d5a840ccc2cd4b410c19993b598571ac5796aa7319268d7eb24106a54c44dc8c46acd6a2cc46a9c9b668a50fd44a9c29e469b6089b2868348c5a94b33246a7548b350c5396a668a763c8cf610a48d3a9b3f42469b2350a26c8d4eb34266897e8529135b4c5330f658c8d3619d1ab527a44a464c4b529666a95582748d22c8291a8586b0491a8650929468e6cd08515265869fa1374392a0ac749af41948aa258e2bb155a8a766853c8cb30a16399a2cc2251653d0d235a98e4e22c5594e4eaf45786f208ee1cd12b3156539461ad331dca71bd6657b351ad5)
(br 88
(k 8 12 0x88926892cd52224b324c234892cd52ab99a2ac713a0614ea4d522cc42a2a6324d92c115651855ccd2a156731363988955ccd235ead4968ab13348e5a9354824e6685024cab4346c5450c4b51e46cccde2f499a3446cb526a97a854cdc9ba531d25263af44291d4a95f4655152c342b8c7998c74993d4090d64bd582f9123247511261269d91c9d8e2945e92763c8d6a14a630a39194a8d2469b14a4293a1851a5181b4828d63a4d821564ed0d2308d24e954793ac113d49a4648c154c14693a9393b1e2b05)
(br 138
(k 7 11 0x59a462249d25686b505c95248a4d9a334828869e42294645a345cc1526c152be44d84daac8d7a886be582116b90eeab11ab511a234f9488b33e542af0f922c8d27526c17eb24544e213a539b51a2858e334668cd53aa5f2d5)
(k 8 14 0x2f4c129632cd14a294c16483354252b057afd0930e34111a3348eaa5573115263b0440840d054a14246b0526fd14ac924652b56669d12312350d56cd7c882b04234797a8c182b1c6099ab30c77cd0c2358e30446b34a97a842a0ac77cc8d7a136f508d7aad4a1926409667cbf59212791a749191ab5037acd2354bd44892354891a359af96a898936cd055acd92fd94849902891415aa9449b04638c746898b3439ad4c13781c48d33888a24e6b522238b3556f51661cd56608b311d2356647582f515e60a3aa57eb246695233556d51514c50a3d552234a96a9fa1eabd29464a058208d3f57a968a5579826f0e64665a4c48cbd4f2ab66be666a7))))
(br 85
(br 124
(k 8 11 0x28d273329c9192d29c1f5524b51546ccdea14e8d46423646465269909911a86a5b3349aa5aa1fa54a4c2a2934291f549f4429012c44b45537a4d533308d3c86f0679da4c4dc8d0aa75eb1c1fa799492d3e82325763c7d3225cc718e790918ccb666244930fa8d12699a6c3a94f1d4fa06f3acb43a94a792be66a98091912ea52548d09b42a6442891a6c8d4658e9111522252cf6864053d44c445664458f33af804d98cf52688b1e7627a7aa349b919e54ecd)
(k 8 13 0xe223666b527acd2a45a952b112d5a88d16a52aa59b010b19189b80803ea54774e96b2386a6de27eb2419a4ebc5665e9013d4486032304aa4d9a5ec458e0b3868cd5ec0463bc51a0cd2751195a425c52163bc6321c44486f59a46b11332d62a1746f24e3a22459ac45ac562247c8a8932767b2b48646f154b542cc58c35e20892b86358c54546470d226a19430b1a4d4646bd11ab35a8b32f5fa0b58a8b559cec9e8a75e8a75a8b12d61b23025d3a25e7153c8d6a9b0b35abf58f05))
(br 145
(br 124
(k 8 12 0x264f5152a51529495102a9bea2a986af4539321bc5ea9c3fa66a24b47909e9ea99968993c9bd52d522a2ec29d0a8d26c16d4e1e4555d84ca6650ecb2d02aaeea299d1526a95e8992f48d09ea672d538bd27a995d853cec99af48691f4f65a9949aa5aac714e29d053d56225c931265d9bc4d9152ecc6a7528b129c5d92e82ca41be661524da5d4f0d1265890525d4ec75eb04609664c89b2354e264a71668d0dea96a84c8c7a1a4c26ca98089b5d9bc354554d546b1e6220294a349309b2a65a2a5826f4ba9d7acd)
(k 8 14 0x136b52ec2ee92b32a224a9d7884da9d8226c775ac3449a623e8f1868a710a78a4ebe24ca72d64ec712d5a99a3348daedea4a408137a6d4f0d0b14ad1e142308e3514ad3a544a7038d44f701292a2a4ea8ac61ab523e5893d49c9b538c114f5126d2749b1c436a2264b593909256869bd36bb82af42961a4357a14f0d828b32f40c72753c35ea2e49d3d44b50594af4b312e454974d87aa9cb14064f0d5a9154ac4694e1269d5c846b0492a7453c9d625ac344a90d468a75aacde2c915f2becd1e2b53f976202cd2ed7a1e2bb0b378a365614e59c044cbc44e93d2f602b514d80901544fe3d480c264ebb9093d1dc968f25355184c9c3c966cd2a225c9eacca89de02b5868bb16b1503bd3643010599014f5769929cb12d61b270b529de28d639330f237aec5da4253492cf52149bc552d5))
(br 151
(k 8 15 0x2ec579830d2cc46b1c15e59a9d9a608bb30562f9102528c111182ad5624144f582f9538cd0a766be41bd112956a60c160218c7c9c576bd10d14ebd2ce0a3e50124a5a94eb36085ac850d78b245d860a149d25a4e9828d638f509d4d88d4c58e26d2b60c157a2c441516c1648202975e966cd0e28c93d2752154aec808975d846a329753884a24a893b155884bccc1b6a2f14255249d51266f5243012030959b1daa1439692d5450d54af4968a58c92d0de7954b5405546ccdea0f5539e4a8a142a84053253d0ca28ab33969eaa95e8bd232a1079a183c94f439ea2a1e45599aa5aac70994b8a929d8e2ec265ab4316631d533396b344651620abd639432ec22d4b29a08bd0a54598e8d14a5eaa463a6c8698ef514a2ab0d31d7b1999b05f293)
(k 8 12 0x63853b1cb366bd4474b12cde23d521272255e30d60b24608bb176b317629d830d0da428994e86d06daec54c146b1d623f49d0a77eb1c31cde29e1ac15ec1482901414f20f2b34059a2a44a51626642b3788a92347916254bc4575668a91b0563b542f5523f496ac4266560c250bf6523f4a91527986af44c89907e2baa4f2d55d8b92ecb314633a34598a526576796688d0ae479332a88b29e0abd14e172bb378455fa5491a5711546ae516a50c242a2a3f50211a614561ac96084b4338ab15468faf504286766a341f50a669e54e11ac1588c13f5055083ca64508f2a727a2a2f59887acccaa6f54af42f51a508671e450a9c9954b558ef9))))))
(br 126
(br 118
(k 8 11 0x8ba56194bbb08650ca9596a843e55eab13e8b92b45d67050b750af44f97a2be2e24c8d8a157a7cb712511ea550af6320739facca323ea3859ccc464d653cfebe9712a408953e6828cabd56cd09f5c89f035cfd0af955842aac49ebe20a97a98974548295685a3a7c938ab42c5d5ec912a5991f4fc7f2ed7a4ec5293b532a64fe5695142528a1478bb2a72724f3f4eaf56e50437a672b12ebd13b25e7eb3558529673349c51852adc631ed173f0b7234ab4494a59abe2eb5)
(k 8 11 0x8aa7c8aa02b311f4baf40898fa840f73f80a3eb54585a82fa3b4b55a240de895ac058e3043051e9d13aaf14a6089d156a3102af44c7c2833f4588b6089f13e5b2ac214a54fd2d464fc8549d5f0164c5ca38bd5b831d565bad62a05dd4d82bd0b555b1c25b4b60c5c1264fb04a9cc57a8ba263f050b78c8af6495613532a8451b242f58f050a564a0aa7142829172bd92898f831e3282a7c50a0ab719aab09327cab518a757b262a20abd2dd76f9))
(br 120
(k 7 12 0xb10bb05d9de7e57ac61ab521a59b345a9011664b92733247271165a95eb786b24434b331d6a13a275154fc9c93acc59a462bd1a16ac116b2393c34a3a4615e979dd1a246599828d27e4ec758847e1b2764849d3a1dd6b0d5bc145b8c747c6395d534ab54c565e152c70a6ac58e27f4d54c56460afa3a4eb31622cd26c782893a7e48d12b324693b1e02d5)
(br 132
(k 8 13 0x8954aac5b8c79aad49a96e2dc52c899ac5c5d9662ed7a2ad8f235ab5431d6216a3fc8c2d56f2f5e89f2dc304b59a84acfa4e89336ac58f2f8a8c7112bd8fc144f96e2dd562151722ea1232ab588b76a8509c51907f4a966285626a919065509fd7b2309faf542b75d83f8f6bd12f5ea4c3fa7c45cbb2cd2618c7f4f87f4d57aa112b9a96e2ccbd8caad9a0bb59a1a9924ebd1164652e166715da1c3f843aec5dac52a043cfd76995981ecfe970653faed7b2308c9ec639f8d52c4875195e29c539ee4f1715f2bc3b9133f9aa32ab091a588f35493a744793a52daaaf84ea26a7210f68ac351624e5da3c47a64a119a2747fa587311654ce73793a257a2ad0d0fe1ed772b156894aadd6aed)
(k 8 11 0x123192c112345d6a49c4566aab15691ad5aac70a95a84b622b55e85baac919565bad5aa234b745cbd12315532a8444ad57b2706ac8d425587b2acb75ac85dacd1568ca4a2a4a1232bd6a89495f17b3f76c8c49919538a3232af76aad9a0ed66aac669763548d638c19282ad7297142bb76c8c46b2460814e8d50b1daa768b72ac2bcc74689155a9c388b72ad22ed66c662af90ab5991f1925396b2f202928793254e9f6085ab5476ac47cadc5294e5ab046a850b54b15384bd2343ac451d5eab5ab1e2b05))))))))
(br 93
(br 127
(br 141
(br 94
(br 145
(k 8 14 0x90a12830610c309345664053d9f92d30492c26a623a7694499cb642970599bd3a8492560a849c8839e93d9f93d1db2f909251db3140420c6990cf6a6b51121452d224f541831e3a89559251334f63af55092525a9289b98d4c97c856aa927a58895242996a8ed4b4356433d29e32c955216aed4b454e5b01069769aa29e0a4bc8296b53356033d1626aaa7254dd44608b3125849075452560a6c84a7a304cd4952d8e82892168b34c14b4d26a98d2e1099098cc70e31d2c4a95586396631c1c5499b3d495423b4a8c24338c725c1c18c9b356433d0b14d9a3255acd44a5655a8b154d65769512432f2a2d5151a99aa6d538d52c4589b64a1a305495290a8d9d3f588b2c84c7978c7139b3d46a6ed18e90cf50719)
(br 140
(k 8 14 0x1de16b3f368414da6f608a721c529826f09ea9cda29d4a60c3c438a7356424ca5cc7530a5978979aa632ae97a76c79893b838ed444439573d9f85a9aa6325ea52524867b07b18ed2d443cfc275321c48b21c635a88b848879fa24356422d44e9fa5aa650e97098bf5129c931444a128e3f525a89da715aa96a68304ccc58e1bd162d50e4b8ed41d5641c60a7eb1354964fe225445abb425ddb310ae4392ec1a9c4c1be9ea384bbbca709976a0e5e1de6f25c8358853907516a8cd2d6221a4d12c4993546ac9418e5e6aa9cb2962ef9e84c889264715aa1c458ed1de92d453d36838ad5471fa98d453d4c9bc4c4d2589aa21d313f5329704e9c45aa65da0b137a14769fa929c48796a7ea66a20de8521e9096a999ea0ea6b3)
(br 130
(k 7 10 0x1090898496a60d4c849825aacc9f897224a524ac1a98348da9715380a4a6f598b19ea8318313222b33fd44589075a86321c41a241a56ab3848599bd83351691a230c1d061824b11283982618993513a9729489a4ac1a98b2cec6893549502a8d4d66fd)
(br 135
(k 8 13 0x2428493d5a98c4b96a306929fccc378978c14252d8ea5cb531acc9292d24296a12a12121a4891f44c9128390ad67a80d4c529ea4494926292a3b3f9986aa3a89899012244d8b541a943d52531b06a6a913b9685ddea8326d2b2aca4a572d9983565a4b4df3b0186cb73969aa635983464ab124aa98988b23c449cc4498c4494a831219e82cd6b3d80895d74ed445ea2d64a16a5fe4ab324ac196a6ea7511294b531349319781653098d67498e91d2922ccc199c9425692acea260cb6a6fd)
(k 8 14 0x54c6d152779294c5fa4a4769eb3148498bf483cd498bbcc21aaa9243353be7a151404e23694a2bcc6a68326a5441fcd3212b2a9cc5fb1306341894bb66a54c3995c6324a24a8b116299c6666f6087f20ca89de9a81d6a2b2a53452ca949551d7e9bd66095ccd8f59083639df3b1164393621c439b5067ed4c484fd10e90cd5070710e2a6fd41897899a9bf4deb35a92b2cc59aa69b2a659cd49590e2671d1a642598992845a9a499a4ac1a9bf41123cd4d6625bbc305de9a90e2a27e9079accc5a9829a91d1a4c17ed4e421b4b53f44cc74608ef329a4d55998d2e2c5332671d1fa77a5c2c66a3b5337ec1d572d)))))
(br 106
(br 140
(k 8 12 0x4ec96a7a44c4ca0dda853d476a6a3b453cf64296856ad4cd8889d0dea8b34277213354f3d26a264ca9ebb50a2745386d4cd1ced7aacc599114b49294ef57889ea5b1127a0e2b376a156a3d44449a42cf44ccb47abb506a91124b95a242834153a1daa920a9d408379069d25d6228c334ed38a4ab344c3d53a2a4695aa0d0e2e3510b39ec8498cb453a5a4b68e20ca79e84f64296a0dda8514625a4ecc5071f4cb1c5895256827a833dced3a2a276a7a8547d32d1)
(k 8 12 0x525ea88bc421d3a2fd324056ac72223c5ead11ea444d13c892a7a96bd5e22156aa912d4a9054f4ed1724aa932d59848d33052ba9094e10790a0d32b563882ac478a65a22542227a9b52d78acc2cc835a9232fc48ddab54cb1c4cb45362773d16695a632d27b110a5087296a72510e29cd19dcc506f5041ceca5c7d119e84ee7b2176883933214ae5ab51119e892a7443cf5ea4ae5af154d447aa5a29459a6442459cb5329b5f9074f448e433b47c44d1f4ccb4439559dc456a2445496681112a512a4456611283934f554a1c599a2344b554cec9ea5a4ac638f8b3344a97aa65e335))
(br 88
(k 8 13 0x12d25af525a55bb45096a4b9573517e3d4de3d47a94296a0aeda890524af51ea5088325c6f42bb6324147893396bd41bd8284ab450a1296bb66ab31ea4b505768829b441bb56a25aed25a76ad4969424b484c8e0a2549ea5aa15a9fe6a1234ec1492bd49196625a853d506ed07d20e4bcb6260db2d132ed1327f41ad632c702ccfe4dc16123d476c653a13b19082a54fa20e7a7f1ea9b5ab44438de14a47d3b36a142a691a1c7f05742a0d8e21cab95cb56a0578ccec9192a41ad483aadda4c5254b49f9324fddb1912d91aa62156621d8ebf075146873e848cfb354cbc443852c4452c967a969dab513328e5620ca363aadeaa9050bc63a47c991073b12eab5a85a95685285daef)
(br 82
(k 8 14 0xf5475e23c47a9dab5a9a6c11283b35e3352a64d53b89855a14a9a2655a868211294a84a9bd5e2fd0fa5043193353335064ec76d9627190c14d850b047aa3af111155831c7d117890750b366a1125cbc4f50b995a85fa95076c856a594f50db05121214a13d56aed336a21ea9d071429ea48542ed226ad076ced0a4f54288b3632222445e213b8ca9c48e76949bd42cd27a4ec18e7a37a851166ad41bc444e2b566afe6a414b52fcf50f64ed3d50549283354187b878a0c845855182a833520a2e653493785a9327b5fa85fab304ee82fd23220c2ba6e42ed17e505571d42a220e288ad44f415d060ae838cbb56b53475eaa91463048f95350b36324c427a839dc84165909a67650c64214a17ea33354445992514721404c61569da14a17ed056a4ad192243ea824a54166c9428d539aa7654d2b4a542fd26a88c75e2ef)
(br 85
(k 8 14 0x4ce0ecd1076688fac7414b56a6326a76c6499941899076681a66aa0a64ed5a834cd51d5cbf4768f51db0766876a56b50ad3d52e91876cb44ccd2f183b34c64754123a96a826323e3344c8d2a0ad54641535474635ccadfa9510a4152d489138c881224a0c4dfa41482a5a993b4106631c50a2452d34a233513220e98a6506fd5a93f29696c1c20e0e5694241ce32307b41c90a6b234c94176c6452d1983bf59ac71da3c523246952459a5a81227d78bd4ed10548ab428646cd0d288ad4c60ad34ad4143234ca22cd3b63241441e76691354754183a843da3af57eb445065a889fa7a817d43077682fa843a91242bf444a46f58eaa4688add051d5684b4be4b52e690857e89796d05115a9daef)
(k 7 11 0x2430f4147788ca6b51598a5cc4b348e42b51de66898a42951724c52141b1cef26a44e3277acd6b2d25a25c838c82a6430f27719415a21ec97a0e3dcec31e469b10196a4248d2d98a549da5a2327ecb4f6b35aa140f6b5256424b418d2eb57788cb3426e1e46647216889aab46d21411669378832b896cd4f6b559a8454e324d52a0838cad56619b3568919232b547552f5))))))
(br 137
(br 126
(br 94
(k 8 12 0xb329445a84509564b9072dd1669133459a21a220dda45cee32f92624e5426090f688a5304a12668912e5095641526d1a8cbc508449428b12e449828f348409824b5129708f41d0238899a2d12ab1a222666a18e822d1268cc4a38ed49677197c92c10645a860e2dc225573130482a5b0734882cc4b330482b442ae6260add078e94920a4eb4482cc44c498c3d056890f4149acb5135112ec1978c134468a6731285f261112529661135114a44c1492840a7452aa5db191194eb450624cc1204a8a65250ad30902ed23a92a7213a6f978b32b63282b452e0d24bd6652829517197cbb4419164743ac650549b454225a28d4441b453116620c7152914224de5b88943825a248722c534b88925ca5419a56b53)
(br 85
(k 8 14 0x15b411da42a1a9a866d051d1513b59a1a56aa3105474c2296a276ae656951ee25b0776a56a90cd5a4b99585ca945c8b520eb934cd4ed0d25699a52d04569335cc76420f6a0a64a586a2c4b8969edda504ed5689925b4112e695a81bd728b52bbca090766826a6134a656ac71058f94218e930c783a84ce4747b20a2b495a084a9863a9328447d2a5a9a5165044b8f6ed12e83a3e50c753ad126224c29a14a199a566892f042a2ddb3b8c8cd2b4a510219d9a54a144a9a256a4c52a667ba8682f9)
(k 8 12 0x2a2b92b4d11de4c5214aad416705688b35aa143d84b95a8b90845a5dde12da24b566465f2a11de4656613ad125a22c8132ae459916ad4b8b32b425d5ad1828779f22b5664d5a265065345079aa5428a5f5496616737689d4535de5988b68c1542931322b4997786912a56a4da209347d32cd4189912a10689779a2695a890c1cef1daa914d33b443a8953460ac13e542b70ef3c43dc148285cbbde22e445bbd6b3b3485150420ea69dc650508921d163dad50a11665464599df05256549214596654ca3266b977bc5261ee8108133982ef0ed95a0e951267bacc594a892176cecae3d9212650549a2d42a5)))
(br 120
(k 8 13 0x19a5ab1c668ad2763ad12a425c7b688448f29fa5b4111f3d8a0a26ae31e7f1d5691123e224d3055abbc6389d7787d23a3e8c1569254ebbe0a232c72a495a4aef5aac4335660b192ace324444ac89889271d549292228cc941f46d238ba4491f5696b0507922e8a9f91f24e671d77a942d6222d48e92641e2214a832ac9345b364214258c1455a0aad11d494d253526cd11f82ad5de1264fd431d0938e96a2851f56c143484a9831d49b35a2b713f8889d498932658e24da229c49a2c56b456e1bd2d1131d18e68c7c8ea3e1be5a5b112568ea4592b0ea4ec853215a8cd344ec951d68a4d52d5)
(br 123
(k 8 13 0x12d19aab19a5ea84519429697ab50bd55886a9b1f116639626acb5112f56a89097354bd5ab4458860c754a294b11632d5a888be47ca959a07b34ad466be4ab8b509742ac65ab312650b45da1627c93f3e62225a37a84b5a9d5c558aa5a84bd746689796a42ed13f9692358ad6a62d6228f5ec6424dda146a50658ea5ad50449e5aa1e5da9312647af61e2945292b215f2ed11ebd5583a95a599f255bb44951ebd508a512d47af41354ecda87ae821d4b5d869da24a8f5e88720c2250ea30bd2fa3e5ab10de48498cb50e4b50a2c290a228f5eb556aa9)
(br 135
(k 8 14 0xb520a126a386a941672d588b15a9a2ed1a247af4529624bd530a525ea7255e8a52d47cb34bd94810b2d5884ec85aa2859ab31aa66be42650a59542d124a3e52649565908a12c65a3e439d4d9abd04ccb44ca1490a85661a4a9a5e7115337a84b15ead5db1916a4b49d13196ad56208b49c351d5283e4f2931272d6a892d44a8925406a64055130cbc574b5496a222492c64968f5e851d4451c843c9432513f90ab450b44093216a32f599654ad2f7c8d5494b59fc6430972288da2ad462ce332d76aa416a45c84d1768d52d44495a95a565a0cd354f32b22d262d4ed1db2b2a4f923a3e5dad1508a5a2c9f868d2d164b09fa84da3550547512285821a283106651e4a17c9843461a92a0246441a943ca3251642f976d4d7ab7)
(k 8 13 0x2ae88d052d8eab44ca22444d2b505ac1e6a41d5249632bd0bd1069d8cb545a899aac31c8b5597a6aad60e0bd838f6ab688459324454a5ea84528996a97ab53f8a513ad509d6aaf46394a24df2494f95ed445a957428972ce5a22cb34988b2cd422d4f95ebb63207b96a5ca12d42cd2e8ca4c7ca827696aa5778bd17aed27e4e92b27488cfc83cb52a4fda224d1612a6122c9d5eaac12d4fc67418f69515677a2cd22644fd06459a4d55ead56ecd)))))
(br 145
(br 132
(br 94
(br 91
(k 7 12 0x4045356a26d433325a1e483a29339a899274792864a13b51828832656a143334063a06344ad4796ada42249b9f92b414f227f2d495054d4692031d559254d5052ca929339a9a44c88334c75426104aea30f3c91f40499a8a17d2b1d2673549542051a892d4d603734c56b53)
(k 8 16 0x30896a1838d12b45ab545596a0895395a972ac668aaa11a86895a971a244aac3e906a130cbc55834ccd430731cd42890a2148e9aa929259aaa265151a2a4a224819a8c12be9aa063a4d52558853a05ab692022030f4958258cb52e43ca5c7c5884ccbcc351828c10fe3e9848307f184ab014954229f214d4266d32f08326b01449014cb54b10d21326f2664c98e5e4784498c8333d4d6a9b0ca448a29aa893c883a0c8923d5612641d152528a928288ab531866b2f05f30451a982899cad30c754211263162871124d89b6a92c23ca720ee6132d52c663535aaa420485419514c84bb063a265aa4dca5a7e834956220cb124af747ca7a976509fa0e5f511a82c66ef714f4b1626acfc9647ca8acb2125ec71254d91e4cad4b2973a893131d458fa0ea719))
(br 106
(k 7 12 0xb334459afd0519a0d192a74cd434ea2e459a7478aa69a828d113231afc790eaa6bc505a4a4c265365b85893335639661e293092bc5274d0b324e669954cb42d5522a4b5119409529986825e671d0b5a9d345bc15a226461152a309320d524dd4d8f1f)
(k 8 13 0x3342d4ad15a83b34c69507108330a859ac715a5a942d10cd6391f68c648eaa456847d6a2571f66a644051f6691f56c75054a8ad2d5520ad2563f1d12b8fc15a2b71666391f6891f18e256a310b5354cb56a2a43fa3254a14558ab4a95a932324c86392aa9558975ac7e1a27463c7e0ab115a17e4ca0ab35885fac487aad522c44859a639321324ab1cb358cd410b5f5890721556a996851899319052a2993fcac2149aad532b312a9aaa5422b4b912b5096215a66962ab19aa19a936950fa4a83acd5724d43fa559ac72922e4cd2b49b4665e142ad2e60eb30ea07f50c1d2a0be7556aa526ed)))
(br 120
(k 8 13 0x5c96b2b18c12d4cc1c92c659a27a4f4d3355ab1c12f4cb351d8cb448eaa47a96a2651d6688eab4b554882ad49f93f82ab41a49394a3a47cf54cb35a2b712a2a2954960a12a9aa32b323a2653a4b5350ce479471d3eaa5ea1eaa920a1fca92867ac75aac4569356689b284f514b8fcae3a09d5aa6c928a6bddeb1916a8e91941d9a7bcd566028e972b8fc74a684ca675328e3af554a943e8f5539321329b958991332d14a589354f532f527637890d5d3293598a70e2972541c66a991625b1625a93527b3b23ea8a7b2d4c9a45196246499a4b354ca4d8e0b5318de9d841cd52b4cc7c5067a20f3524a96cac9ec853293166928755392d0f2ad09624c26a0ea61e5471d1069d09a4ecf532f55489b08ca6a991ed4e4d89b5bc7c4c9364749d4f5525bbd447552569194ea4da2d5)
(br 123
(k 8 14 0x2d45aaf45299a1eaa119aab4a8cd5997a2f4a09253b542cd17ac131c742d57a49458bd49084cc856a68962ed13d494de3b497c952e12f9093c80a426327a6f5aaf61e2c463b5452b043193f4e54592942bd8ea6c9a9252d57a2433d0a123e7aed0284ab4acadda2c4bd5a9211073d4adab2d023e7aed3564216a76ac4d596bd4284d17692d589aa5ec961e3b4854b4f51aa294997a9255e9e47a8a352932bf126429ea5e92d3d5daab1564957aa18eaa46095a5a8f91f2a5668b1162a97a8b32c4991f2ab1a263aa22b4a590856be4d131cb3aba4c3459a2a4d1a88429373d2af3590a84908266a7212c552f576945142264a19ab44544b2c866e54539484e2ed2a64f4b5aff457c9395148f8e89caa33d97a9c23b39515024e5511f258d152f250432cc63a98d1545212665e4d5255454558ad57b19)
(br 135
(br 91
(k 8 12 0x435254847ca032d08ed257a3552d3d4bd868997c92517b5168da47a936544c1335a240642334d53d5f26117a50a4aa88bd8084a9532d284f55185497b2509b5ec04c20991ea50a9df216af5548b55e8f5106a168dce7b3f0cd19a6a9e526495420b15a942a9345ea07d60a6c4eaa27313d318b9d44e67924280892d44225330139880aa29b31ad425aa1345219e8558089edcea2835ed4c5e886d452a1eaf92a4bd2a2954c86ad44c11aa79688f52f4a8a556a294bd3445eca45a9aa5ed464b2b)
(br 84
(k 8 13 0x284852d42f556509395a9547a8b53d54a294a124c90bd5da24c68bd5aa2853112f76c857a7917a24abd354929253d4f2ed142a09a2156d121b41285db4515776c847e2c4d52023b64298af51e9d14a21a7accd255eb043d4b558931435aa1f3315e85aac4bd13224ab1484588834ca8ebed59e8b124a5aaf6021eb494ac3e4d51f82acf49b09ec85aa7c962f54ad1e13d90b54494f54196ab151d7ddb2d162157265f2a514a5a851a14d6b18690d1332d1562d532528fc24a96ac50a6b0b1428831e526557689e92b9693b2661a8527a928479561a27b211da379330d18e1be57253ca4daa2aed5106abbe44f60220d573561a551626a93d18441a64a77ccc57b51)
(k 8 13 0x4342d60a2cc60a4e1aa5080acd6a3e428c7b42acd62ed05aace4207b42926b3868a50f296a65f2d507c9626116a89ab87ccf51ebd04ac84d1069a8880c8495a565ab54c921202b51518690129df2c152876be4b33443460a3e5da24e1b515889693a5a830c94d1608fc4e87149501608b15aa3c9096a2144850197aa6b5968ed344969bcb50d14850109e7137cbc8f4e8d1092cbe66809847d24aa1252416026f60db425753969f214986a4b53ab87140460c94406a6b54792d26325106378c1276b70597d457a9b)))
(k 8 11 0x354bd41c9e8b534460cce0f351f22cdaa5e8a53e4d51f26aaf67a2949aa7a99274d113ab313d7c93597af5db19099204474c295266bd0bda8a7ed15584a932bd5aadc4655a27b19668995a86896a8503dc64a942aac215524a9194e99a93768ad2743c90a24d3a9b26a41ebe4ca5c4ed014cad42649d768b553c65aa1376d54476c64868ed8cd5c548b54d85cd06ed8ccbc1264da84973e896cd6661fc9b5ac1d7ac7)))))
(br 153
(br 120
(br 106
(k 8 12 0x2c425623490998f89588b1cd125a59883b1cd18fa4231cd112b2d14a59a4c63833d4ca34a89d68bd63a254c715a5aace229b12a4456a24cf520f1f4c87ab1d624451d4fc8b52851c745a96252c456735107308a524d16474b52b5a2b70a38ea0e146418b73129420e7b078f88391259c244acbe529664248b44c75264845364b0f09f9b4b3224962267a1e5471d7a8b513d31a5623a96cdd3d9fa248ea942d92d41c1c24cc69d8a31070743ace22a9)
(k 8 12 0x23ad118e688634a91f18f1124288897319a60ecd23e33434a2c34b1e22b5087d051d9591d20f2145907475a2fd0f54456a3d4898eaa48e8ef4758241c508959086d6888977c755a4fc839268b0998f926d1056d26898ebbd9a41ca147c54c456ab708b7e9414d5ea3f4a0a4af58787a9fa66cd63e17e4daa4b3152f51665b85ba0e8b9ab36223d51109b9f8a395a54b314624d72a9031d96d25c84eae52628e3eef8ea941de9711154a964a2cc4e966ef11124d52599dea58e91126c4aa4a4b44ac74feb331c9287d888529827d8eaa5eab1))
(br 135
(br 91
(k 8 13 0x2f4b517a4b5112f42b622d53c896af5422f45096298cb4929aa2f65b115acfc58a3a25a9ead4836a82d622d50b13565a88a56561ab1168a1a4343c90955c743c96ad52025686ac452b98cb57a890b554a1a080ad5366327e835ea94528a92957a2a4d11264247f26cc6bd50b0466a2213a715e838af4ad968184a95ecfc8b17a669ab2d418d51a24358298af46a8953559b1117a5685e9649b4a9ab2d3c91d17a56cb495bf542f9)
(br 126
(k 7 10 0x1432f49acc968a149be428ca9a083d513415361a3b51d6889d1265090a8b15b2d7caac2e4306825aa8e561834186965504a17ca941a3259781132d98be4961f2531a286cbcc224ac11a2a8982652d48e859c24c192a84a48a125ea20d218cea9760cb6a6bd)
(br 84
(k 8 11 0x2ac3b4b5969eab11364ad12bd14a2249b5e8895598c888a52f6a68311d15188b54599f32d9e8bd17a6acb61a354bd0d16aacc5e8ca524bd137113c9115aa945eb064b2f0f54ad7a4fd2b6a89faf49fb54da12da296a7aaf449b55122f58212a42bb44f63a4f5314ae8abd12b49906f506f96b55f28f0b17a9da222796a8a53b44456ab12227ab564a18e9f9e5093063a0ab7a96ab1089438b325689262855a9410b33e50f113cb565aa3)
(k 7 12 0x16628e1a7ca9476a1a7c8ed68966b11a2172f996b54449a23e4b1958792d53d16b1147af42d4f94c90d13a769eaf916ad12cd621469d21ab50f54bca386b054a4b480892a0ed23291d27249c9501509010a647cc45990a4789729d465a9d1319692559925474b11948ea4aa12caacaa64ad53afcb52f090b33792d24a96cbcc63d52550b04969254c4a647896c050d0b32947f2597ad57a9b))))
(br 126
(k 8 13 0x1669323a44953065a9a664210d59994ad23a195f289308610c6950530d24b45a748960af45357a2dc19e4260a9495a42182a92724243ab06c293a9af63a2643bd827cadc5363e928c12b831aa6c134895242838389592b21137908950976096675b0d4e3abd96a8415252a844e8b945c84d18e8bbaae8b424459a24b88b3460e2a4a35292b215f30d242959a31da091d23a8b21a4752ab92a42571d4350a1229098c428ea48a428b56be483a1a4c5f247414d16f92591d0d30721a21b554ad3144be4c2bd96aac2ce3a15ab31424753ad14982434183ab483ae4a934556282b352afc7682249790cb477c7ca8a824bc34548a6c85552432d2434145c1cb34c9215045352fa593b3d6830d5289092196cbc4b463909a4225073492c1072d8398425a974c63e097a6d2d2d86d4d7ab5)
(br 132
(br 90
(k 8 14 0x1da992c4558112ef34adc9786354cd2ed4c85995254c7698d325bc85aa2a5632d039bbea621a4c5deb7a092d435624ac2b6635331c21c97a9b45ab1f0b766935335aa1076388941d52b125622552ab09595f4ae628941d5241c894aade5b1108954886a4ab1778895b89e931a9c7c2a72f4d9524c56f21a580c72f54d129b112b720ea914d349aa15ea731089a9c044d53d34863978972cea6a11072255249536b12a6284ea1525f5893144c465abd)
(k 8 13 0x132cd15f4aac458838b344ca2e6ad50c624ac10eab14d931305debd0ef44962132b3167217682dcef8ed14305de5bc9441d06808b33064a0eaa9b05522548322495aa6c15b8c129e449671d18325778c141d1152488cae6b2d5ea8441cb9768895692b668652b52b2247695a1a59a5ec1e5a43488a544ab34d104d4d3072ca444614aa6a8996af56e2c4ed058c1ca290a9aa265abd54aac668b2aa4ad5882b52658a0e2b567352a5da126c72cc2255a4c98c2cd6218e874ea6daabf))
(k 7 12 0x4c859a6cad2757e2cc9710a34a656ad513a41d521fc9b4b9510634ba624d60f2d5aaf45e8695a92d5047abe552ab1aa5e942294bd116d55a88f9075a8d52ad7e8b3040c6bd18e458399165f25cc6ab83cb66a284b508b5aa95de08b52d045e841a55f32d0bd4585e9170796ad56ecd)))))
(br 81
(br 90
(k 7 10 0x5fa94496324db544c91122242d4c8fa23415288921e87172856a93f14b2558aa4848879edda43ccd21eed348889a55643c87adc0befd3daad32950fd3c54a1093f63e96a22895b8478b14bc2488bc556ef)
(k 8 13 0x7a87b66a3aab0bf7e90d3d61e3d47ac75e2a50f578ac48ca1e78b5458854bdcfd1fa4449377952f1528f73c5aa3f4c709766a547ebbc52aa5574119a3f425d02cd3e5563f50f3c47e9e23c47ac3d827d528ab0fb0f13a52bc5621522dca9a8c3c54bdc54bc5ab251ee788bf07baa2674aaadfa3c5623dc929530f12a4d89554bc5aa2327eafca11fa28271639411fb1d4a8957caad9a991055090d3f49a8474d295205fa77ab41c58e4ab35562cd0d166639dead58859bc4bf25a7ba324da5dab09077c659a1422ae5b1d415197e855d044b9572d1564bc65ee17e82d242e4b12552e3bca919a9555cb41ed654092a5489583966a1848952a4354ad2e58e25d513f52a54d34485513f52a1e552a50d52657e2c542b319a7e92d544fd4a8fd5cbe61eed))
(br 89
(k 8 12 0x4b57a589aa25c6f1625e8fe4b1923a889512a454c7519589192a3116abc4545195892d445aa15154d6592c657b091423d48ea854a144a99f28ecb57afd1258c85097a2f64b197b8d51425a953374145097b1984892bb4869516a8b5285daa91da6a866c44bd92c661e212a1232828cd2e61e9317e22d42a50934656f4b8379442a65f4b95137a4e1ebd7ecbc849fa424fd4ba0a3f57e08b548e2d5788972d4f11e254613114a8b141443ad4f11099a9fa975cc1c588f1528f70b54c8ad588996ac266a21e7b9e28890f3dd7ea512d4e90943cf7569dab121ed519a3b450a5a9d588f1334879eebf5282c5e2a51ea3b55196a64344be4b4e29d6ac96322d4848c25ca845f8cd5089292b0f41572930f1285265fa95fa7b)
(br 73
(br 135
(k 7 11 0x112796a8a9a964a26c5f3e4a176aa4769aa92c64505255289949460aa3095e8bd12250a94a8942f976bf44963215a3e572ed7e9ec172ed7c8b11dafd4a95122319142fd5e892af4224f2d50f24a972ed54a3c284f65443cd6c7125512254ad264508cd354f2a49534abb5f228582b7)
(br 120
(k 6 10 0x82b45fa4459b2f0fd5699b410ad2e52e44c741827f31c256124ebbe0a20e957aac492925474fd5ca22a50d14da3211668a1288a24a541d52d5)
(k 8 14 0xb73bc22d4a5e9aa769f31915277a32c717a1da3b65b1d50814b634cd04a0be5070ba93a612e69696c75563e4d12948ebb57e17a52b04528a8a64d15eda47c867529565bd2eef15358df2294bd60c963224a76ae45093130af45e95a514abb19632929b92b4b45b445e88eaf5a2c182bf44d57a558d55f85ebbc4757afd828bd3b46aafc4a9722f8bd2d93b05989691625157aef105768b4c65aa7b232142bd7e8ed415df2f4b882ac41be0a1454d65e92da47ea435350af5823b49514717d114aaf4971fa968a92dcfda5aac7e8c7769aabf83c242ac60c7498983099a9253b447aad5204257b694b63aa12fc97a827c8212bd2966e92da47c94ab98eaadfa14b4d23a588c10fd4d65e975e850a2c5497a9952da45894a097b1cbd7a30c9632f7)))
(k 8 14 0xbd264b1111548a958bc4319193f4f62a46947cf54456e2a5aa2a49513d54bc5620633bd32895ead43191926efd3d92f15cf95e9195888fc1430c651120a5ec256ea1162bf27a3c6224469a20a5ec24978f5a0a9afd23e969ea2d622f1448993344c8998cbf5f2ab10f4d9de464a926daa1f31911ea91e287a6d622127b89b7e9bc1da90a134b4d9094847cbf51ea114b98ad47cc3d7a0efa5a6efd1fa84ad4448d52f4a17cc3d6e1191edfa84a8452ad452bc4484fd4c8fd52afc355e22425aaf6129725a8c85aaa5aa1fa8c9195aa5d7a4d45fbf45ec654af712e2a5f210ea96a82ba9cd95db190a19e845a14a176bf44bd52255ab515287e8df2f15197a6c7eaa2871258c860aa32d7ea5d7a12a692f425b112f5122249b52ad47c9da84936a15bc3cc753))))))))
(br 91
(br 137
(br 130
(br 120
(k 8 12 0x95116c10a09171f44ad422e82ad0de13a52a2d822955a09fd063e97a248fa024e91f0515293b23a8ac56a771164488b424ee22d4a2853a47437a94424ee9d5885063e890489d4a51465e4349d589dd6a11d44a9a52d0497c255aef0ba1b436944489765a28e3a92d44d052f1563bcf71f7e91559c51d438abbc21cef3f8e89512a770f6a15a8ef03ca54913dcfc1ed22af0f6a112f459de931234a8a12ad26489dd5a0af4fe3a96a542bc9fc7d294a86f1ec949dd2249ab5aad1)
(br 132
(k 8 13 0x16aad3f45a982588af97c545a956ed15a5a84aac4b522aada2897ab5564bcb5304254f6b14ebbcb0a6e558ab9784456b476a8ab2d42d622792045a8c24ea84f61566116a990ad256953d9e420ce63c96a559aa891023d8d544a7662225650f3511426127411e51a8cbc444f24493ad59184ea8582bd1622f456ac4419fa5e95b2f4085097a812c72f16ab19b84a96a48a7e2d4bd44cbc1dd2a569111857a7b5583faf4af09528cfc91a7f1f0775a89156c55aad1)
(br 126
(k 7 10 0x50ad4768ab5a89d60bbc56be4a88b516a51449372754222d6527502204a14dc4088b44aac2568998a0e285f29d308a728582bd0bd448ef2bce617a569065acc44985120543150bd50b066e1df570f64ad130f1de2455f470f911657a26ae594b515e89b1cbd56d1)
(k 8 14 0xef434d50ab4a951569aad11125746ad7d5b83937509a29887d4c523a8af43564a21ab1768ad354ed1321b47b769ab2d68a447c87b769aa3bc779f2a1588812621dea2792a2406ba1e4959be82890eda2a857a9d162508226022927b48896d842cd749dd45627786886a24b17790d3543d9626a848cb652a89dca16886f27e95985072943688939894974513b8d14acdf2f0614489d508ab689ec2253ad55ead421a8352a4a2f54e2532d142bd68b042c5da284b15a8a77c8a70774881bcee9d58bb43b94227562b5778912c48ea522bc51a4ea19b83bc3ca315e51a45569514215e50cdcf21dc932bc9b97522ad16255ad4568775a8569dcaf48b55a315))))
(br 124
(k 8 13 0x1224c94acd1aa225fabd1294ea462945ea75faa123e1ab413b67e2bd2f048ab449b35a3238a94b4cd2f0772af5197d05faab1da6894a12a52b043452aaf668254912a6be12329a9abdaa264a5065869aaa95e8a5129569a31515a68c342435356bb41de024c89126457a54a212aed26526cd1298e92928b21768ed0a341304d186af4688ed49921116485db4d14a4e88b5692b2957856d05333457ad53c8fd0f24e90d3f5158f8911229d49ab44e8d1106951de3e498a52555ecd1da2b5161a2792763e2749557b5430830a559a3b48b0c22bcde8954830ccd513b44ab3476c84f210d5286f1868a4c5aa894eaf5562a494b04ad29499a744a93afd14e68c548a9459089557929514f248494c55454ebb5430f)
(br 118
(k 8 12 0x4546a97b091a25ebf46885ea3c9d1a25ecddfa13a5167e83af612a127e0af68c1e2a2bc3b9315e95f4715f0722aef12b1dd2a2855a0ee57a542455ea96a9210f250d157b3f848549a25ed7c1dd5368abca08bda591d506aeef7eaac3483ba3c1de133f22a7e8ab84cad2a354354ab83c24fd5484be12778681163fa9507af898cde5efd13234820e7ea13d89d0f2ab83c257a17a3b8ab8ac2455aa6fd77ad425aab4bc1de1b3b25e40509a9af44ad2a1de1a2b4b177884a857b4d3d84eda2fd8a845835cecef212a4ef12180af424458ad4809e67657854d45215ec354a2acd54a45a85acee8a5593b4b52b6aaa44268a1e4a14ac95ad652bd11d558ab28652254916ab460f0f)
(k 8 12 0x6990ad50112327e90a66ab5e99a2f44cd515ea3c1e4895eaad6b0916a2559a0dea50a53bb34152489d411f513aac4ee5453316122a5e3d87799d633f44ad4545561dcaf3796a2acb59f8a5089595573f99ab61af11522f454b444a6425e9a279878549a3150af2f4914467f091525e895245a30f5591112d8aa22a90772532d48b443c9095493abd5a8295164ac84bd03ca548b2127786844b349d5ec3c0ab9f93b87c34ee2249d5ead6022b48496a770ab84abc56c448394e5482b61e83ca51145c844b5231131d5492924694cb49493f8f95f1d4a84a837ca52277122af1569356b45e2d5))))
(br 119
(br 149
(k 8 12 0x1310a152c3c50c542d6622d4ab8ac2426f155082462aad2a287af5562248f1128aaad6b1128a306524953a14b198a8bd2b44e994a51da68c55560d18a9daab4cca32522ac49ca5fa127297688b07950bb449ca62b6b044b468a0de68d15fa1a3456684acb450a7496852a868a7976d4e1ef925a5a9824c4734e83d9633ba284eaf4b1498ed4b49d304b5518a09f21857a1127caada2930ab4a9825aa8dfa22227562ed058d22ad256860f248d8d2623a9551b44244a1157439789d58ad62a2ac9d15a2257a5a9cc5aa8c2c52a2256a113635e8572247b2c53b31146275621433cd1497962915692f2c56b150a14eb061305)
(k 7 12 0x162989b5150a19493a2bc41af61aa51158c90d09d5162b4d0a1a689d4c89d5ec742883cb36020f2cd2c5272913a19a811e47e9da4ea852d13abda286694476c052d94d7c3049d7e8a2af4952765a2763a28abd23e95295064652d12a52c74a48cd2765a2757b453cd4e1ef9))
(br 135
(br 145
(br 124
(k 8 12 0x14525aab28a9d13a2ad2acd25a6697a4eb548693a56863668a126c9d182835e87120c9d6a84b55260af4d50c152b34a29aa7aa76826f0829ea4acb55a0e24a642791453d506a911e9d5e84a9eb2d09596aac4a9e59a9919a27a792757a3d6c20915696c82af4a0bd61a4b49d6a8ad0d25e9e4a11822f4f24ea942b49d5597ad506b9ebd6a60f255b3482af441b5448852a2b4f474f2ad17a6a942f59fa9c6082447982aae5a142488f3155682528f50b057a2542ad1f2b65a916a915095888955ecfcc10ad8a821e3eab4a52b2d27e55bd59ad1)
(br 106
(k 7 11 0x1073d47aa9d0913a414f2544a2aa27984cac3d65a4ea1227ab523ea714e41bd67e95aa49faa284884a565a425260f27d424418e24ee02b53b92d283097ac344b509a98b59f8829e45aa9cad2a51e2a4790f309498794a871254771123d91e3bcfc2d6035316a9292b2b4eaf4419534fd4e1055e94eb52c4ad1569d9eaa947838c7d2d3d5221e33f20a7923e5ec244152948cb52ad1)
(k 8 12 0x424cd20e7aa12b54ac1e33d4b56a12a8abc55a2d44f56af1425eaa91295a99a27a8f425ead1079424f64753fa2a522d423e7a1ce12f5a9af484929274b15a8a72c43d54ec11ea252a8a450108325501b0aa2b13bad61a4243ba742d48fc268a94cfc5aa12a2a532b1830d5e9514244ccb41ed5af10ad1f4bda8a5a77182a88accf55196c34849822549292b6521ab196cac479225e82bd94b14a8b5252bd1515656a2d57b0d43815cb15a9e33d7acfda305)))
(br 149
(br 124
(k 7 11 0xa6dac5085e93a892b4a139d4c769324495a3b5429314a4e97a6681568abd0c649b34a506399926d53c8bd25aa2bb542710cd19a9d2b4a53c8bd29444477a1aa6ad55856c5505156a550d246a88b3b556434d5284ab9988b284345aa5461a769e6a63f46a97a274bd2b5568b156334f2993b526354993b43b4f23348955b454695)
(k 8 11 0x934a46897a12aab6684aca49da12ab5a8792d499a55aa14d2956b5335445909af8a9424cd6a84aa245496aa5a9aadeb1104252aa30a15e8931aa5aa8d2b4d3d8a114658a22f58a8bd22c459fa6328d4a222ab3543ec342a488af526519c494a8a2f56a275425055749141559aa444a11e5265dc5ad05469583bb42930721331142c15e87b2b4d52c4c14a8ab274398ad0f68a9f556d10a5559ab2515a609626a83da8297aacd531a56861626a8439f4ada24a15ab44a092d424f6609411ed6a6aa554705))
(br 124
(k 8 14 0xf2508ab284e21c49927ea141af40934d956912b49d6692943456ce226437aa507455e9944a4ab2052225288956a756894a843894e80aad3b150c18e9fa66866c06524040e2bd54a0e1a2f53a2f51118c335073f13a7722d56a512615a6697b2923a978c12a69b0d318635089f9174517a7693f669fb2927e458ee2648bb5c35060ee2f4ad45ce48e97a7ea250d55a54968af0a94a9232d1e4c61cc479c423ce24a9e48f8cd4a888bb54a2bd52254a95ea0e7e14a4a95b111569312a56abc418debd45b5427a835e8bd4b51f11f6695b4651f5e9c49689927aa95ea0c5ec04ca152834048e87976854c7c54af4af869c48f8f29d52871204434fd8f8d1969aca109366a3e54527869e476a3e15e3bd861a834a89d0e69125a4ea248f94f96a327115b3891f8086b4a9e44f65a2a6328fa0dab53)
(k 8 12 0x53c55e2ad0f18aa5ab53342559a19a755ab442d54a5160ebd15e788898e86d27a890b6ad1064a8e3078889489588c1d7a041aae7f2d4a44192b1113f8fbc5a208b57a948917a578d12c54196871256530786b542d423d6b2f16ab125a20c952ba7188b560e28a28479274b5949299fc1c0e2579483ca0d564ea957a0839789520d0e1e46aaace307688688b5588b52c458d24932f4a3071a26a9626d1622c602404712c692354b14055e16b015ea961aed))))
(k 8 15 0x934793aed0a2ab4d512651a55a22f4a4b446093a1a31f51a55fb0509b6a83f60a6ad24e604a67e7b4abb46887b4ac1546b50ad2f4ed3554b84876a0b6f7e84ac54888ed354634ac26861a2668ed84cfd46ab052b35f2435da2f4a52a5aa3e4252d18aa12ed5092d4342128f54847a0d7a1625ec261aed11f4ed11548a96889b20d7ad55a8568d15a869668265a24ab3425612bd97cb45ed049f85784aad4a90b52faf67f09a0bb447d2f7ebe4458af25a88aa4d18a8af0c62bd172f17a1c4a3a565b1184b55562d445b346693f5293f4a8cd458979633f0ab97a2d6b0d25a4585a96c9311660d3b2ae7f11548ad68b55e3330ab999322ada24acbd344d55a87a97b450d12f68ab52ac5e9562223baa44451ed11364eaf56ad5849094b45a8b56ac8488c345452d97896aa423c9ead6ab45e323))))
(br 85
(br 119
(br 124
(k 8 12 0x6892d264d1828a312d9dd0c9c8a12f49da289d1d45c922950e28596d4ddb0f14324d5a9289d6885310a4b672a376c548787b95b191535e94b0fa0a4a14256c642857a50c23cde42a4e770f7684d4ed96d4c2b4df4325a5693aa322a4bd1f8ca4da2fd0ad242a534415aa74ec148fa530d25694a42ed8790d2b48ca825164abd28a5493b90bb5ee14368a7468ab426aa39f8b923ca395a86ed1a32f8a849a6a5295a5ed7450c945e9ef4126a5968623ca395898c66a64753548447282f79dbb447d2a57856cd45ebb4aa273534ec978a5bb677194eb45fb13)
(br 118
(k 8 15 0x9da6d4cf654d4b0f0bd25c948a3a0a961e1a3318ca3afd0b92b5460b1afa8d2e12a5aae42d622b198c243d888d7d6215268cb63b1513a90a023f6622825abf44847106f428f3415aa0d4a276888e28ca4480a749ac242f4b5389194b53b310854c95e4b63a9705a9c45ea761e16b0f465417ea96a71b0955a8775889512a4eaf4b57e834494af68a9d4b496bdc4c52d9fa1f090bd3465a98bf42f4d196921868a2af4ad7b94b0d12edbd0f15af77ecec146a2cac88c845ecc61217b4b3ddfb473d87e93184d24bd16a5e9a32d21e3f6ae499bc5c95a5aa3a2570958d7d2e1219dc34b51525a93b4654190bdc92a421ee628e8712a682fd528b114387c741ecab95eb18c87b15eb182d1e2b13)
(br 130
(br 137
(k 8 13 0x9117a68cb444ad4564f62d5129d2942449d344f6282bd2c4d10deb54494b3b1352956a1857a688d19d8d14d4932965e2d52526a2265a2544c95e8998b44448f73b1125289897ca5b1cbe3e2d45793a7b16a5e8af68a244ea968efd0891024ba756212696a24971eda212688a8e8911197a5cd15686925e971451be3e4be22895a8ad0eeb552bc492a6225c2857a68a62892b2889ee3e09e8912615a9988a5d3f978b52f49d0952b4bd4e858a769a7b1a25a91f29b115693f4c57a89a3c242c458ab6123c4b15a85196a450f34d6895d13a5c8f156c2478ad42e95a5ab465f15)
(k 8 13 0x9894b4313a2bd2d274b54b8af264d12d5122d54b530b523ad1448d11a31d4b8bd0954c912b50af44b46621128115e45a849152bf41ec978f96247454e3f2d6893a4fc4750f4492e9fd044bb455a1464e92e4d46f44c7d115a81a512224eeb552bc444a6251452cde971265193b318f89f92f4324e5e27e7b146b7a7e89a3c244293a2e94a13ab114234a3a50d622c34324e5ead84897c44b114397bc56a50d2d24d110818ea8ca194624526ad28651ad5a315))
(k 6 9 0x2d50f0a525d6a15f8e92e3dcb447962b589bdc2558e2a7258789723d6a4de3625c98ab689112c7112b54b62709))))
(br 137
(br 84
(k 8 13 0x10724696c2423a8941ca0a96426396af703462b0f4ea5a08f9fcb6461a31529468c8c8fa263a8883b91f232564948b2d4eea5212889418e88f9a8771bebe897b8f114d4e97a96c244fe5b1521f2313212d8a9dda31d1e24b6127bc460ed511e23c3b84a9dd465f9f88f7b82fa8c5188f289dcd18795f096ac4d53bcfc8ebf4428d18e8850f743cee955884651e8511e7710a48abdaa518a857bf41dd5ef723295923474d53bc3d4a16b092464fd1516afdafa3c5068eaf12d9591d1dc2c65a8ecfc8acae761a2774ae470f83bb48793a3dc2652a52c3e1a43d1524298a463de828ca75aa4944368292bdc869592966619493242a9a94d5aec3d7a22c57ccd19077ac94a295ef417e8a1247193f414c8f2be8226b212448f9fbdcb0886cee669095f958a888f1e49da29dd0791c3ddaf9)
(br 126
(br 124
(k 7 13 0xaf08b68c7c4ccee2658e184a11267110a52ae42e4ca3a8ee37ab5161314653b596888522d2b23af776c3c2aeafa0a1e1314d5a3058fd4c9a9da8f8ed09d294ee45ccc7694a8acac459510c3315e91568a261e07722ddb3b4d5417bd7c87a664651547ec62f49521468a24255a315579412f48cb453a02257a5694b0f45d753315a1857b412825050544b46a32f)
(k 8 11 0x12f2368495f4708fa5f3125d6ac70b5426a629c4e9130913184c7d0254ca541d4223e97a248f8a9c7d2f44cc50730af44561e22457959459ee3e12dacc3c2d5313d8b54b92d15f350eb3144c7ea625ca9a247b0e64497aafa38bd22a5e974254d248ad496849a2e3e849351bd6a505315457a8997b445a9418783da82b52bc4546f2bcf7afa2e421c44b94a83890a9438c1cef4121ea38c27b14a1ed021eca538d4d7a454256d213b473b87b25ea6af04e9dc8b4b63a22d2b45676a9c3da2ed))
(k 8 13 0x17a17a78a258e1dc8b2f41de5ec783891c3c878254ef2f51d5f0768b548384e8cd4a9dda2ed0ed19a4eb462a0d14ec74bd1154eb54838a4c55a2cd0d18e868c564690bb61ef90b516a8941dee4543bc24669214597a24417e5b092bda24bd8f0714a5aa562450921a5ead5122d4af83bddaa12b1de127b87baf60e8f0a1848cd21ab53ba0e41d7a68cfdda1db151a23de82cd7ccd42d6a69d9ee2d4ad0b52b5124560a48c9acbe0ed56383da744c8a3a46772bc934ec1c84a2b05057c560e4ee1eed68921444ed4149aa464bd2307b4e91248ea33f828b5083a16ca5ad7d2354ddb0920e9f907afa461ec47cfd23a98294e24fd42cd27e1c6a6b588bdd7a354b2bb45ebdc3b5aa0e2ed5ec84999da8787148c45d7deecd14a4cced3549da4697b453a117333b4d1568529c4910934e922d166c55f319)))
(br 123
(br 145
(k 8 12 0x23c10ab15fb1c83866cbe1219b0938832a443e90741a64405094c96a8922a4b612839c58ed516a3b4b58392f84af48a92d3b5aa56876c1d9af927e214ad3357e0e25096b115e8ad2f41c53220dda28b112f54ecd7cc64589094963a24abd7c88909d4191e20d130f25623e7a7a8c723e0e9921e8ac9414a48c5490c467a20c8aa0e8f2265a5ead432895a144a9dcf52f4a20ef0f23e0e54495c3d13096a88cd5c509212d4ef3f12b4667e424848858ccfca28f11d2943b91ef99e86b4265627b214adea2132b25af983c3c18e8558afddaa9)
(k 8 11 0x1528c87a98d35add4c436a63c5532a6af1132f31852c3486c5463c740de5ac3513111ea3ba2a10d41ad51283cd552d510f3f53515f47419464641dc7aa0e1e7ea32a54c6a6ed17a244f141c3c65f094a884a2b6958c4be13533884494a6320e8aa4c52912a99471d54845483c3d5243dfa9317e7ea322fd0f21f1517ea554a8c4266a8c90f7ed4dda25a4899b0d45476896a8e1a8a8a354ced87aa487824e5f0d14b0fa0a4a2fc47946284951c6a70f76bf45ec65f32b))
(br 131
(br 145
(k 8 14 0x12125a8db349792f6887d254d16abc42f97e76c2496868b35f212e4b61f09213213e4bd0f18f97e12a7787b448889d9089d84a9a2d4274953bb465ac76a828b11639114b5a2515390ab2d7cc3dda33463a363345ab1c0771ea565ad1788a8b447717ec784b54434c784bb66a7103ba3e9d788d511e354bebd848425aa769c413ad51094c93acd5fa0d8f1912d878f58487aa65f212b4797f092125252b434ae4352d046cee95aac2495a1b4521296bd56212ad109d2f92ac78e8256235127435cb5f30f76896bc5090ee84c7c2d41de5ad17891f8497c2248f84d2a2768fe5a951a27697a63a0c76a12932f8b5096d452ad112d4992aed3bc3c9ea121e43ccac7787a3daaa9)
(br 153
(br 124
(k 7 10 0x3549aa32cd25a354ed2f4cd2746a97a7699a718c852c34f510d52830cb622d52f621a838cbb5530f0a588742a2e1e21c77285198f92d23221456973359695e6326a772aa55545b5ab24654a9aa2e5efd)
(k 8 14 0x42484ac40b5aecb61e2833584cbc22a96b4449b1c90af65e254d1334bd4b6223348492b78b44bd0cd4b4bd454b6a8278c465e8b11f28b2d19b1197b1c78884d048aa121cc8312e7166cb488bc65e639a92131c4eb44bd12d275a24452f6397a7122224c4d4e288cbd8e444715e83ebc449cbd1168db63226b194549aab32d1e33d2424353584984879475653596ae48c8bd879e218e879c48707117c2fa26bb2f0739fd1e5b1154b548a95d15186a5a2aaaeaa30da0c6c1c4a22f9116ac555221e7121e16ab13567e838c868c3dfa4b54111e5f9c44257a13a38c55a31927e5f95e2aa8ca5b3f2f896cfc4eabc4b51e57b562aa90afa0bf68eed))
(k 8 14 0x505aa769c4345aaf108698e716a9db091f2454a5c249ea22f143daa2130f76aa45c86168821572990c2d17c8a0d7cbf43ddafd0b528ed17e8d17c85f95f84a1ea90a93457e2eeafcee1efd76a8c8483eb44569a2f92765fbb5fa1f4d51115f8b187bb5521093c622d50d17ebe41a2a34457e4253b87bb4e243c78a6a47e3b090f54b4fd264d187be443c5a96968c7dfb05096b55524252d19af11eaa8a2b0f38c444461225a18ca384d04aea2a9696584c443895215d461dcc73b87bb52a1154a4ed7ea543b59a3b5faf9087ad5096a8bf13b6ac3ddaa95cd0c2fe6a23f3512a548d10e254c84b53bd1e860d1a1c7c48abc41c64639435e8af28c51ceda2fd8287eabc23e76a3041b455e8781dda2afa3d0ddb1b)))
(br 84
(br 124
(k 8 15 0xb9081a98b9a1a2c4aa64478554a93b4452d5cbb45e9aa3544ec74ae9192abd4fda9a5e3f48ea748e837d56620838c92bad9be8abd25a8c91937837cb662d511622454531449c4466a68337bd6d63f41c46196b54465ea0d547cc6b6bd0c2a1a5e29a76b211e3c9160e24d96b544488928a716a88922deabd88842a0c57545318a6155067113a86b5445ae54a2572d464968838cbd4476ca0c54f8894f9688ca0c957ad7c4b67aa78436fe838cceddb3317a2f48fcb49d6a8bd1aa266d5868555ed4423d7a06b4c5127accdab2d03f1ab4141a74de13a0e24ecc65ad50a2cc65af54c91521450e8a9e8bdaaa822e4832545fa5671a895412a776a9ea792742e4aa0809067a8535cb5db23)
(k 8 13 0x125112b5294588aea36a5a9a46f50d14494a17a8927aa58890d49490a6486c2486a7a2a68fa565a20c894eb464614aaf2569315b44c448a94a3d51146d131d03ca0c8f0ba899e847d2a50512d14844792b3f8e8951ea68a0c894ec8de2d51119986ad0ca321b339d92b10d4863624286c6d2ba0a3a4ad216acec3d4a64fd46445513f656444bd1dc5abf44a95b50d06f58dd4d4a2d454cf24ea36a509512ab5356865f88f0453e92aa395853e922d4d52148da5686772fc4a89558caca3090714e94a2745165628c244ac514acb4d622279257094b42548f84a5a512a90d0839ec846887717d1d1064ab5643438dbd646ed))
(br 126
(k 8 11 0x52912bd047cbdadd4d12d11725e8992d4d1519414be865346897a63296a72b0a5456762d58e24aa195a8cd4c53438a96a72b5e89cd4d1568bb414a42d45724c4184989c526bd3344a8e2a5a089d54c57a05a22e4568e25c891204719ccedda2f45ea4c5c97aed0e2a510a3b5a224ca1a1d5a184d10c2a110a24caa989c57a8b122508989c4a15e8a10e359276ed68a745e92a1c54a0894ad1938af4b942abc4c4a11c57a2455a0e24c4c2bd06f2a90a48ab52617248ab4d1ac8d176cb666f9)
(br 140
(k 7 10 0xb505a95ac716a5691d4bd3b4eb45e2d522a12238a953b869156394d5e89784bb43b4a5354bd0f54c922294aacd1024994a4edda9d0ad4889166a9c5292d6a86acb5da2fe5393b98a157a1473b0a61dd475f4bd3a23c4c9224e94a831224e94aa7669c666f9)
(k 8 12 0x4951d454f113145676296a691bd4243234458e13a44c8d7a68895a543364625622c724648e3ad17881f52a639a25ec444b49d68c8dead517a689ea95abe9d888a432ba68275eabd5282c52a40cee2a16a589ab0916a6ac846a962254b512ad51021dd2ab184b1c5891b275eabd091274f6254a2d191bb47a8b9264a5135aa07791a7622b237ab44276d18a84c9a32396b553a12a44cb410e8b1bca796a149191d1272d99a757a4b42a9032b1454b522428f23453a4092d25b452ac8dda1a276c8d3307568a42242ed344caa0a748ea668091d7691112ad18a9e43b5114be664c44c9a29791cb59af9))))))))
(br 145
(br 106
(br 55
(br 123
(k 8 12 0xeed10ee5aaf4539f22d45e96aa76885ea9c2145ea252eb129416abd84a666a630934c93a19aa519a990ee5fa75f20ed4bac4991260971da4e4e9d6884493a4cad57a7115f8aa221a4770f14e95a930a30916b1168909202b55ea6c495261de12889098f91126c4551368a4293af8968ef094444550942a235f29a4cc7c22612bd5a885264bd1321cd7a8f07abb52d2433d276bea689ea142873d90bd53283121af83d5e32b28321a697a23cad4ca4e1ea9)
(k 8 13 0x1325ec9c8abe468c14264bd5a8bd3460b0923254bc42058e14a4e932b33d64216a972449d265a22746687aa765a997c8f924c3ca647aa757a29cad10949acc969264f57b0d132568ad3c856af45698c3cacea2f93f829ea27aa02bd0a712e4cace0a7ab441da79275eb2117a7aa5b0d14a4c95a8897a29c48ab459a665a0d196a643189959a949e88fada26ad3c88f1325e931969ea714ebe64e2b52b0ee51132b303295b2d4c855112569e49d5ebe495a424ae3e4849ecae22f107e15a932cc484f94c93a84a0e8621a5ed4c4b532ed4f52b4788688390a64bd8dbd5530f))
(br 73
(br 135
(k 8 12 0x4e8f2951624e92554d32c709d848a576884accc74cc8415e761db2123e63cb532f92f4768ed3c8bd286b3849091332d4141dd4a599e61a1e43ca6421479768631e533517c9fc868997c97a1c53a2a2f93b65a2f476a032125b0d84884c34528714e89d4cbe57e2746397a7d21a5ec242961a12a0fceea5275f263bb41c49523df25e87163966993cc9c3d53a96a4a20e7aa7490bdc195f21860e7a90d3e4ab2d4c8839ea9d1f290bdc286f5909073d5f32d768bd25e839ea0c32d2f4cb21055a081dcab41a8c3612092d353d95a42997894d2f43e6765e984484f93f863276a68fcee0da3f47bb43f86d47a64f2a9)
(k 8 12 0x1fe130518e68a3254bc42752e0999c4ae9d5f92f18f1f12f5982fa74ad6891f17caf9fd7a13a3f63a5c319a206e93a65662a23e93a9963afe1213a639f44b66a90a64549660eb2d5358f091194e91f54b45e3071da4c84253a71688555e8bd3463e2131f25f2131c424909065f23d32a911f38936455090f31f22a8f54b45e214a5693aed20e99115424484ae9b4e88aa13355884e9369ac2532c7096a146d58895cb521287154249b4eb457ef7))
(k 8 12 0xb51a25ac5411f191fe0a132b3344202993faf56b090809328ccfd6668bc44c9da1c4b35a84c89d689011324e9c56ac79082658ebf8d8992cc2a2975a91f4cb1c4651e8fb45e2254969ea8fd34688ad23e9d63d7c3d4852d56647d8e9907f4b87f5aaf613070a725c5ead4c625ce22f4689e22f56a71478639a2f12d43452e2f56a718f831a02991091c532c712d389095186d58932d15fbdc12b2d3d69a9d91f3d5322767aa7495264ae2549d264a714e7c89d1632d6898e97af89d5e951434bd0aa264f2f91124aaccfe1ea80af45e8f53c8bd3d53a2f6132103bad4769e6761333d96c342a32d27496a8a2a32da78bd4b4f5a09e5320f55693a3d5327976be64f0f)))
(br 94
(br 135
(br 84
(k 8 11 0x3d5214fc2669ebd51f5327a5aa027ac6c29dee80a8a5aa4ac71061451e294512b45f0f28f499454248395a5f236a5a08ad144809b4a50da5294513aa5418c74351b5aa1c4ea5a8482aa3cf22134550a4e5e424f513647ad562ed21a17ea66383198e834c8552843d51e7976830a64a294531caaed09929c47bb68a505518683b95aed639e50e154f525a4e5434f63a4e5ea9d262b5841cb68611e97855a1cb6aac72829685529557a8c341c4a723cf22a2712c4a14e98226c89a568f2262af51869ea4ce7a832a84198e478cb2d2669d98d14def9)
(br 77
(k 8 12 0x3b53a7731c60884861768fd3a183293f90913a36bb51ea121220b434b64a809053e90d688812c5da09930c2431dda7cb3429cd182b04769f21a2f960a75063d436a3c54602c710d2aa364c9213490d58bb44c92f309623455134c156a871ea3d4f76692d3dc7ac6d6a5151b848f51ee8db349491e868b6c0636b51621b51e2cce29d0b1a28a17a8995ac25da1328691f2d2daa8c6c2cd2ba283e9127315444986a7092562cc40984929b6a686b044947e106a1304ba3050147a760a33447b0441a8618238d1505979051c50147a75f26f)
(br 147
(k 8 12 0x13af920a7d02cd0af94165a23cc73c93a99424142568fc2b4aa8fa984e9543b9c65e0e29d077529e49693aa17c863cb49d21b0958bb4908a73b5f23b50509d76be6522d46316ab386850d0d82d444ea1a82c04154508ab091062aa74eeeda992d105539e482c243b5052aa74212276025576a0ab5639ec11f537a8b50aa9d10d5ac2486a124ebd5da23a58c3480881a189d15189a0277286d13d4ab5382827b4531c2cd3268c350b2d0d186882a84ad6391e7904b94e852961a47b0452877a29ea4b4f5988a12cc9690580a3c304ca7a9a2832aa75f26f)
(k 7 11 0x3dc351b84bb49491e8d8c116a3eac61b0520a9696b1ec8fa28a72655714e56ad67914e52b061af914240860c163a2d4c10e676c2562264a17c8b31bc76a1e363dc66a047ac6c29e5a6688712a4c9ed6ac714e24c8e9eaa29bd3a0654c94f2d63be42d532509454083e68a772a67b29eb69397a8812c449906f9a29bd3a16a9929c514f69d6389927458a1c4e951485326f8dbb4e343))))
(br 123
(k 8 12 0x1da88cbc37a3c84cdc4e91ea8a5a10247b349db49b426e121a22aa324da048f88883a329d23df3450849a276acc40a9cc634484a026f4dc844ea3e19b1128b0910226b218d909a2cbd1f3186694e76a3ce227484d1492a12c726e41d09a293a5f0daa2909639452fc7c44519768cd3450928a66a0e84bb65e8f498a9242a2c2489be4969253d59a8483d6a6cda288cc958e2be36a94f590c44dea108714e4a9ec4965e9b6389e8f558aa2a92a7191bc8c9ed1e1a4b11523896223255222713dcfc136c78889d136c784cbc848a920e979c44acf54d5192fac50e25a713da3ddab5)
(k 7 12 0x6fa2be49f91d3b5f321058a3d1f4bd3f11eb505197b1c5148f588a8cdc9fa3cf67f828772b45ac64978a147837a3d6aa900aa5aa3d333f3d9fddb090b5638a113b33344b514f4ca665ab1e428d88f23ec70b513654d14a0962204b14b96b0d9791b0a9a09630d3f858ad4930fe7b47824f2f4b96a7b63bb61307)))
(br 118
(br 73
(br 135
(k 8 13 0xb313af904eacdf2102a11bea6cd212a48a8c552d7cae45f8792927ca757210a4ed150958b1c3e57210a4ac347c9132550586ab4599091e61a7cae6a27f151424414ee9d153a8ab44ea12b1868ad0bf2b4f52ad4c0ca3f25a554e95a589dc5692d5898df217e80a74a99f23894140450465455f2714eae44292d27509388bf2a90d82ac58f2709d7ca1a3e44e902b307e47b1d9a0b34ea849556a6c2c53aa085cbdc42c24a218e852e65a12a51256a53c83f25417e567c9d4454f54eaa603097ceb09a2ab542a9)
(k 8 11 0x3464ef91455465e2ccd182c5454871142a997c24274b92fd6628a2f8fe47a855225e971625cafe1a1722e53abf63c1c5c86522a9d688b16384d952a1478d13e52113a3e56266b1c5c84ec65662c45893a7168a5c1c57226da22e5520a940cd48ab4521af8cd19a6d4ca865e274ad0a29c53a50b348a945287154653a29440a759af91722329d2228558b1c428a2a859a1628514538a760e3346d038b35f29d063428dab18ab457ef7))
(br 88
(k 8 12 0x3b9446f16a8707f5986f68c1410e778687f21d2f5981dd0eb554c2417eb30ee7ac34222995a8995fb1c2a68a8d8972d477266f586a1e130723228a4ea84b52f92d1425aa665e31c63ad51e222969199fa5c1ea8f5498eb5439110c784d345aa129909d7c881275a22328363d7cde2649b0a28f0da5a85a90a99639ed7ef721a599f2274952647fa192d27484c34414aa132554165a2d4958493ac79387c9324e8f93fd0c274ee1452d275f223c9d688830e28f63c9c6889d7c8f586a6c20d0a478f50f541966854caa4de2cc4ac34f91a2275f22d61a9b084a04b946d66275a27c8992129563d0c254a5888ee2751b7a84ebd4a293a51612426a296a157e5142ab1c3d6130d21b1b5aaa50f0f)
(br 82
(k 7 12 0x24ef9166172a17cc550704ec9c15c7b3bd461a50c2e6a255101a8887486871b1369d5984a4f2cd2e40df43389369d7c81e622870853d4ae5c8a8c347ac8636b554c3c9091907aa23199f89b90ad4a1232bf59842a22cd2e4a111166972bf7c85fc445cad552f7)
(k 8 14 0x49c256a109acacf6b54a9191195acbd6654c242d4bf63a362a45facd0d21a2d4bf5985ac458e7b84c1c7a8b92cc7aa5ad14b890b441b5a2cd508570ca7b2365ccbc8f07184a221ea7b8c84e973091731197acc8489b88b1c63863a7f112baa56a28af90a941b1d090b5599a22d4850715ac458e7b5fbdc256b52e4f67c8c73e4485f24458ecd090a227b598256ca418bf3dc458eb5079889ead11f27fa187ac34568f5668cd31be4a8a5a4eb441a51ea185ad252121456c44f6c7938f919a36b44b31213c8790f2856899a4bc143a8d2521639a56a874d89fab495145569bc6384d4788d98e4d2bad43c8de10d4aa1d6a850de1be5a4b441944689e4b09458891b90ad4ae7cbd5530f))))
(k 8 14 0x1b47f4a98ef121a63c3c8c859a1a9b87c948783b9fc9b13a18c9b0954d9dea30f8686f41d0f63ad4274ad43d661f48ca74ad43d8f0921e1370f5a90f8a84dc3e12d10a14664a1191ecea43a75a210e9d15f968874ebd456854a3d3a6f082ab454bd65a17f053d47112d7aaa53a991518a893a165a21a4b63a7a9c428d0e50a6d3ad1878a91429b28b190a1b6919a2b445b5a2ad7b853c5490c1c20254b061a4e8c12750d978a1a049d305453d454982304a955ea30da089b2027b09b4e97343539210e29d2a45f8f24eb35330f1063184093acd4c89d2e45cc74cd538b92334592bdd4af9))))
(br 73
(br 137
(br 118
(br 151
(k 8 11 0xd19686a8e6f98c82e54593aaeef82c54778b097a3bbbc8aaa5422caef1de48aa4bd8c85144bae4b625d22ef82c241c4a9212815e8b2a75a24b883af4d113b1923245656569a3375081bd662853177ae441d4242502bd15e40b460afd20e86945455f22f4f98c883a32b320ebd4345151550c8ac653aa8be4e215a17572b3166808e24092d2750950af428a9d50be5fa20f493e4424ef0d12b839f2791f284a85530f)
(k 8 12 0x77bf441e2a23c22cb33f91f377e91523dee0ce296aefd3dddea10b358841d72b320ebd1373f95ed13bdfb05107599f2909212427c87986d44fe2428a99a274796abe6320a15691d5cacc20a50d4e5a8caf427542f97e84852da19dd1941c839457c85c9be2aa10774ad4a1ab194adf23e4d5839e55205ea853a5ccb52117258a321bd5a2b5191bcf6b31ee23a8c9c482ac5214e8795c83dd45454861aa50b1274ee274ca544b2a76322e494a42f7242a2a75422754513acd3cbe5df0f))
(br 106
(k 7 10 0x22af94243e5528c846532f93c8a52cc5e9f222af93c9c47cc647caa65f0f0b33c8fe0fed18a8bd1667f1a25ec645e8bd59cbe13051666392f1bcb3166af6888b28eb331c36966d13f8b30da3e92f4cb1c4bd3a56b46322be9dbdc378ea9dc444262a4258e2250768cbd52f1)
(k 8 13 0xa146463863c263221af1086d45e22b613473f81f68292bc51512f56859ce44bcbd3b097787f282ef1de3f98e31cef97c24608d1a8909344c11124ecc44c512508c2609a351979091429d2124c909449a33141ca98a195b068efd5ec143bdfa8a82bcef4ec54668ef4ea944c83be8b257b89918f25908ef13a4cb1c970c11551e638d14953aa17eaf68e13a5458e52bf42453a52c565e2f4549de336327eccc0dea58686128437a95fb4113a2a61a669fa99054a33338e9330a5a0aa61a22e2a504464652854b337ecbe1e2f47f3bd1517224a31c9d4c9a3475ebf60af9)))
(br 149
(br 119
(k 7 13 0x52c542a6a2954de52bf44a49d7e89d8aa5e322744cbf4cd87be42231542542294f94548a8c714dabaa29ca74b9951576a6f77ea12978c8791ee3ca947ba5a4e8a5334f2f987bb414b0f09d07925d73638a8ad84cbdda2744c53230902688611326893a274c2f950bf43f5428792e98c257a04bd8ddb15115b193af10b61034515a914b89763889a3c256305)
(br 135
(k 8 12 0x31cf2f50a17e982274c10ee30bf6823c45989d3057a6f13a9958c145e9721726f14237af68221b5113a50bf4668a17ed24334f29521a669fab94cbe44657e12a5ca947ca0ea911588a0a7d09a388574aa64f2d50fd5c84da75621f2cd1194eab40e2c72cd0a2325f1f2714eac41c53ab95f9153f447cb4569028b0a5454f97e952f70a92f88aac4e22c4fd2a52a9d12d455f23f840be5fa54ae5421524d1f2528f9669aa7114a2a5aa3e59a95107294fe38952b93cbb418284af457982fd8282e5fb4523266a0a514a57ed05f23c492bdd15464296a64e8a8d15093caa5aa2a4fd22a90a321c525255362855228aa17ea748a8951c642285528c83e68aa17ebdc8a9fa152a15682e62a3e53a7126ca9ac9252e47c8db831fa7cd4e8b51028502bd1fb0520a99598b93544aa6c50aa432942fd83c25db2f)
(k 7 11 0x3e42e6beed1f2769aa970d56892f7694917a5f0615e9da952e45265e5ca5dfb050954c9112a457a3f3b0d12d8714bcbdaaf1141345f218eb14bc63c24fd04eb1e2a7eae5da1e284cd468c9c7890915af188a4f4912f4586384ae5aabf17a434b94b8bd17b2f8c868c55192b492a957e2bc949157c8f941c45a4a68c5676bf20e4ec92cbe2af16a87e95212f258ccbc7ca0e1f2b917293d55378aafddaf7)))
(br 135
(br 124
(k 8 12 0x1de531da6a8ed464fd5998f07152638154dea92c5de8f25a23cb960829af47ea3277bb53aa107794c8f668ef0ae63c1c6386f77a3d7a0af271064a8e21c49588aa42a49d1849941c65aa79096a33154e9155691d0b13063aacd549ea1a8892d1e4a1a4d157a334fd4b4669522e5fb551fa9c8e686d142be1a8cc55da2023f6a2652021e4715787122d830d08b60ae43890d136549fb3d202bd328838c81dd7a713ca754a1e44b6867125a4552d444f2a91524e95538c65ab2f)
(k 7 12 0x41d2f25f4925a7ad4c4ec839e2a912e59d4d8e22c202389955e536123c952426332f86b5441d7a17e4a4f2356bb07639512cc2c64e20e33071aa46563158690d0a69d2cdde424a93f44d925549fa9d1527eae4848a5223072ce8a26c1865a50bf6523f49d2948cacea6bd12d598a92329d12d4e9534983945254d5095a4acc9784b1c2c5014e8631669b4648c9013caa55e1671984c365eed))
(k 8 12 0x8aa127ec64f10a3a5e4bb34a3c54a2ac28f85153abd37857b3497af506294bd4bbf632f918e4ba3212e20e32fd7c9154645c8b313ac758afc4d62a4b813ad138a5cb0a528698e838c9350b184c347eb44425625cb1d7f2f7681fd674310959cd4346126382fc24b91724c9c66b2f2da063c26da719790d3444365f0931d07191163c8d19690d3452f51e321a21325698d16435672f8485893b2f63afc31d7e8f85face8e0ad5fa2c8c952c797bc5ab07))))
(br 67
(br 157
(br 106
(k 8 13 0x76c54b503fb462b051a28c952f116a5f886bb4d11a3051664442c5db1954ad42d56668afe2a041c456aa91065a88b2d4fe264b55facc3f89d8c9529ab45e307146086d063ea931d062be9bcd49693f76aa6264d483a5e519069b22a89856ad622a978bdc2d54e204ed4c8f95290d3e5430f245c4ca31028894a768a53b6a2b33f8b51f2810d13e5465396b110f13d5668688b29df2a521a434c72cdea2143ca94ad08e11d069d7cbb6322363e53a7b94a29cd18891927e86c1c8ea3290a5a8d9dc8ca5a43450d67214fe36f576a0c41cf94088b52820e8559a2c7b93383b46220ad2f972a30593b90b131212333f2c8f963a0dda791e22e94a15a9ebc441c1e22295151070776ad5530f)
(br 118
(k 8 12 0x7f58c145e840af44cb460a13a5cd7c5ea3c95cbd6afd1f28691e048c3563159f88dac4fd82843563153f56a2a4b326643566b15fc1c25e6318e838d8fd2f4a90a554d0423d52b189bdc2d5528c85aa54d131cf623aa94345f906d1838ad0c73d919484d2b5598953d4857c846c81a1c84214389dea28cc3438871244ca236cd408fd5cacc27f1b2b8a35caa4568a95cbe54a0715496b3309d2947caa4f246507152775ac4c8394e3e5361c479528fd103194e89788d95ce2a511b23e830708f8698ef954a0c7e84c9850646c995aacd7a44cb320c4e92d18eb554d7c3e50d9996610d5acad2d1671b3f851c3489c542ce567ccb49f883966f520eb586c6d53512927c8c7274b995d0c245151f23e5ea9d418bd31c46d070d5ac65630f)
(k 7 12 0xb53443462a4acc72cde3131a25990d2ccd14dc3c689ee13ad11be1e037c4dfb052fc2e4a9ae8f51530d33441bf682132a91e6670f52be47ea0e08f20ea989bdd6a152f5047aa5ea83047cb60223e0e11215d4a3d96259c6deab509d4444cd3aa541be61e11f0c2609a35189bf48d8b58986f2d56616ab316a60a0d361326110681304d17ec3e0abd)))
(br 137
(k 7 10 0x444f926a52a2296b54849f21ab156896aed05abb61e16b47354ed84af4879091630f10959a1ab576826612b516a52bc5aa0b576c3d7a7117a3548c8f2ed8788aa1ed50bd879112f612ed5a8879dd1178aa4416928f8d111b2e56654ad5da2a26f2943794b192324b88d93a615abb4274613d830cc425cb384a04c1102d1a9c157afd)
(br 141
(k 7 13 0x3f566162b320e32086c6622b35a89fa1b330a988a943d8b11114cad4c6b387bb45493518e4447754a0d6a7892d4449692b88d451987b547ea32294972cd6a2cc42501a990131a5c3060a832d4829db510635a852bb506a90b376c6476bf61ebd)
(k 8 13 0x1da167096aafc7ec14445496abc44957a13759bb56a23e6378bdc345f26a8630a2a126342acdda2c48c878cf50954b54545661ab0716a6aace12ed8886aab2356126312a514d531d0c516866aacd7b0f0fd052bf507197c82f65ab50889c52e2f507190a93465a88afdda26c0bf11a19154246129eb6d766a6312e0e2b34d884a0d52b51664d911554569332d31afc1a2bfb68aca5b1525a2b3355ec2507190a5319a225a5b1071154bc5aa4442e622a514a4288c9533f0b5548b3a4c2445aa23cbe622166d118e59ad45a8e659842b1cc6b196bb47c9191f2a976844b1cd13e4639a27cc644fde24fe0e7caa622d5065464554d537cb5f2154793343560e51454b55f32d42496a0eb5888fd1c43e506a9086a8b071367ea5ca541dac7e95231d36331f22d65241cf9a28a94261a6376af61f33))))
(br 94
(k 8 13 0x2cd6382bf43b632f71fa84a0aef0b50ee9d425da3b6324141bc7759909a1bb5fb0f12e25dda2d566106132b559bb454ca99013bacddafd878b34241b48cb1cfd418465faa159bb5df1b11966896bb416e7f0584841e4eed22276c256a20e568ee594b58cbb43794a25aa8a748cb3419b2d54602b5769c61e14b0f13a284d11dc4e986a24081865b519a951528b1a0c9716d3704bd4c8496a77b78b53be4e9da3c14275024c8991848c932408c29d418af4b88b46c5254193aa2a2a7430a8b2d09d10f25eca6515c25420ee524de9d29283a8498a4e995abb5fb13)
(k 8 12 0x5aa32f70b5888b5425428c868a142cea284a85fb0f23220cb35a93f16ab30d159bf61e4b47ea85df1b21217268c149719a688955ca85fa1fa8c95ab33e50d2327eb461e3f50d2324661e284b97eacd6b131de7b8a1d061e24a8cc542e60afd1fa45932434fda0c3e261668cc3cf70b3879eefd0fd90841c661a3dcfd59c6c1c61e869194356a5045461ea0a85052d5fb1311b1658dbf48cbdd423f60aef76a9444cd18a84eb461e1671318c28292c4de20b65693b1384bbe0a4245aa32f7212426330f084ace1f1b12e5a9091514ea130f12ab538c4c425422270982bbddab1))))))))
(br 137
(br 85
(br 123
(br 100
(br 119
(k 8 13 0x23af13f48e8bd2b444922d56384a94b1d23a7cb553aa717a529aa23a96af47c896a258ed542886a944c9215287d63b55e2112852941f50af97ed0425e5a2764bc34d50b32250a4bcb622b526a5e8fd3287ca45aa22490923310891de76f942891a5698d142565a24298a168a4c52d6aa24509215152d428509232915e3bcc4fd14248cb69623a94d152d276a3c84c27b1312c68a90a5d3a26252e82589aa8910ab31625652da0a5d6aed)
(br 126
(k 8 12 0x5253526b011356698ea72be242975e967331664e907224b342822c6398512654d418512855e92113abd52d04a8a92868752954e17a9729414a9d90c76664345950a4bc856a334b516a42a5c86a424296a8916ab321aa5a0bfc5ae6e9a88b9d845a9222d3fb0c3c0a6af0af45a8d0a47d2e66d7c428c2284a6c853a29c751859aff9981c46142af42850a1020aaa124cc319a2a745792e53916a50614e8a1a28a113e1847750d950a9a897529f682f908544a2a15b1d1f52e20442a2b4922b2120e4495a5a8fa1f59b354f92d122852929ab356619b2b54d2d16b2115e2859b355e8851422850b1d10b2108522c4e942772428129220546ad9dc54428555695e66cd5f2ed)
(k 8 11 0x1aa31d7a27dda8521a25496a7dda9117a868978890d4b551768ed8aad43a8c27696a9588f09930abe0ecd1da488d523abd9c823f2311f44d7d46ed8a891af4ed0afa44af76c556a48caf1f31f57c16dda23e664447522a615a9dc57cac245da2be67076698c4ea2a11d4cd12c714296a757a11196af56a0b52caccc703ea7e233508524c8b3888b50af429622085a89c461a087d99be59a4b4a3a821f2af9a95396a142ca8590a74578f94e84fa8d231512d9a87b2cc9f9097ab516610a917c8a15eb35db19)))
(br 94
(br 84
(k 8 13 0xfa1266f32875214d51df253bbe4a514a3b51da392d7792d424379171d6aa244f85ac452e5553511ab510a9a96aed18e879de91b5512475194841126f7ed0412e6f446bf332228ca42ed2468cc95f2530fa2824866aed2665aa4296c44a0c751215390857a2477a0bb51121ea0c754b1b1253b5f22c52e077a08932a6578cbb54a1fb1d25a476aa851fe4251d909fb3509e4647e9f288d0516a53542ee90a1299d04b17688d7f86388ad5128f2424ce6a4cd2131cb5968998a5a0bf5f224688cb444cd5aa4645acb45a9417ecd5db07)
(br 90
(k 7 11 0x11e3d8718390944cd41dc979093e0eeb309e891844b53544c051a0b68925d62ff0f62887b23212e517e897185df414484facca51ec288f652c842a8aca244590ab3208855299b413889754477c244495142c6562ed0e25892d4484bac48941ebe0c3071094bac418c6113eba2128d4ba266a294b325c8d94591830a34d596a25de11acd13e8512da99e41ec9e4b6a68902d8ab514bac63311)
(k 8 12 0x12a89145a9a5d0788cb44b622769124b5214660e7ca1483912469de4d5db091261bd121dcb90a590a243da05dafd1193bcf249429a9d0a1de6a9e48ebf4779fe3be224d4ef91a1512215193f60e12377a14509122154ea0a4afd7cb1c25dfe848a1243250b12852192bfc84a42ed8c84fe4b192844494b211420c33b3d93e4852da98408e27727e6124296d4e82ed141309191274138942f97e9234948c9454664af91fa2c523a283da865aed77a744b93f3e4ee8382cdfe7cccc7cb1ea2284839c459a0f3320ec79a83ba94b30e2a0be49a89525c93a0bb5fa3b44594e9294b11046bfc2168af9a888b3a88522dda4e9c4398ed3fd164ea8632cd)))
(br 102
(k 8 13 0xa921a549fa972564a5112961a122a09d43d9842a54a3dc466ab511d54a6a2af1946b1c4f9114d434ccc5093a54d04ee3f4c723aa0a6b1b1ed1623496935889d56a53acc9a8b57e91910a50bf4508915acd53e4fc3b9269712d8ac1c504eeb512e83abd5219c7b0fd08550c66a625a67129a5a0f49afc3c8c8a120459232a08a196a15353bbfc214a17e91a28491085509228d96a7d66ed07b295070613b877122634fad41860ec79a831d43230a12be6a88c1c5051157a9552d5095264959c6820af76c54458ed43cee83d7c95a0f3546814c8f99a1e7724c87acc3bb1c57e661f58e4c48ea6698d7e1eaf5493131c9d840ae4a7614ac9a90248ab43b50248a630f0ee126af95d05fa3fc7f8ff63a143fd8f11071528a926a7dafabe32f9)
(br 92
(k 8 14 0x4340eeb30ef0d5abb4f91071fe25d1576c356b5f1115a84ae830d4754a282506570d7c92329486be43791d45c1daa16625ca62c30f2d4ce4251f519dc4fe5b071232349729446acc91be4ee4b60e4b49324a8aa86575176aa486a2a282f9052a1682a314a294f9a0aa488ad5aa4548484acb4b0a3e58c8e2aa3097a29238aa5a910a58e9159184b9de5a4544bcb656a90a4c8e2a0a2779893b48e5a12f2d48e22b576bbc184b38e94a0eeb512db091525ca595aa498a5aef16ab376915054bb6771d27630cc48a89f51850a14519da65b086f2165656cddf2fd)
(k 8 12 0x892cc8c91d0774cacdfaad1623f49a9fa9926a6915286ac4435353b84f418c68d4488d08d4288d54cb43490d4d51946c4566b51de8c9194d49abbd152a6226764ed37b5bf55af90f93b887c8e0e223092d5124b49f8772b63f231422355256be4222610c646aba85142a94f93b57c1c214a910a54cb5114f9414b5238fa266a48c4c9524e95af9111969e225af14c88dcb488bc54e0a996c456a25a852d48eaa49685d8e8faf1a0a25ded5)))))
(br 99
(br 138
(k 8 12 0x1354644e95a061a4a75a2fd0ef15e77a7495a328d849924d4ef0509851a4bddf0956883a7c8c9de91122c91497e9de539a44d5228d038cd4ef3e8af48c57cd51ab15a87d3f4ef25a0734f9f562b50b177ab5a3051a209daecbe0e25f07468af4243c52d97c1d522843bad41a2892c65b079a92f0346df4d29a4ceb33f97c1c848499f5a3058c89792d91c342c56a68c15ded51194e93f2754e33477a75a20c94e89d589dc324a16aa247e9254cd3a4cd9b1923214689458fd2354ead19a5691f43cfd2af194e8cd2b443dfa24d238ca7546d19d86495a850ad9994ea119a569a3511926695a8b089234b64664a464cd2b4c94591f3f4ef14249c65a299a74274ee24c4ecce324489d68abe5ef9)
(br 128
(k 7 9 0x1073fc4296a2160ebd192889f2cd0669e34d83b541f507489075e8bd3556a15e5a97ad584cd41632d5a91d10f3abe59a4252d2668bd544863a96a142250784cd4b55eaa49b92fa089352e0e194a0a142d4854bc27e97358391d4853544c5d92fd)
(br 88
(k 7 13 0x3fcf90bd435fe7c84893a5ac8cff82d44435fe435f2a91aa7c9ff190f9246a382bbc88a0e3bc9693a49552bd0979293305399a5d0796ad5fe2d442acc83ab64d63e9782c6c4d473222a96a89c8bd354e74748c4eacc498ef8fa5e0b091193bd0d5684bbfd0d5a8972cd071462b52e59bbe0a4741f4b254c6451e7e57bbdaaf1)
(br 143
(k 8 16 0x19a8e9926abc47e88d3f55a415351fefd688ff20a345feef16a569fefd20a84c8d3a5f097bbc68bf5922f4d117a5a84c88dc94fd2473546b3446ad5a24d4ef3f55aa72422432d7ea75fe0817ea744e89d53af43e8eeb526a3c4617e92f7793aad0fd5692d46926d182a5c669523bca98690d6aa0a3344e9de9ab56422f4c917aa13446886491a752150556a9c5394249592284815692568a75faf90ef788f9095274a292af177b261a434a6a8286bfd6a4448dbfc90be5095e89cbe509152475def16a94d4b54b26a68842cd62ec92628e92122e90d3531969211171d78bfc3fcc9428a8ab4d19abe5fa89)
(k 8 12 0x44a32d508cb361ef9088ad4389667cb366a222b53345abc51aff121465aa23a86a348692d8e8894b57aa97f94323a92c65f29d17a245aa0bd7c9ded5908879de59b55e22324687d4b966ff3e59a43c9099af91111232d5697a2f425e37115a9191a28d66bfc414ad25ad548bbc232cd7f896a34ad828ef6abc54e16a66bfd051aa1a28d7f9f34309782905335fe276ff87c64356423e429947050a391a76d587bbd3b29)))))
(br 102
(br 118
(br 135
(k 7 14 0x3dad4eeb70b55b9fb2b1421cd5e584573fcb71cca0ad4ee1f45b96a77466422468a92f5f2d4b795aa45251a234ee282206928d28242692fd276a0c650a274a75092b4654325c4aeca9199d26b3109a0825e82fd959298384b92684d0632bd2765863a256b79084e9dc4650a5ebfc908af2f633533988ea2a8d17aa991be44e91a96942146399dd6e2329d12a7325d7a474a0bf44abe55ed1)
(br 87
(k 7 11 0x54c844b66a2f535346320c335232d18ac1c8c9a2504c91353ec6642f90579f91a242775b9155481ae2f2d838bd2a42ba8633090955c93212b415495f4dd414084ad05a22845e92a2a4548caa1b0cdca38a92867f410fa2a543191324ab44ae121344f99ba2c9b9214c4d13e6af5345d26fd)
(br 141
(k 7 11 0x17a5ad045ec651f1524553595a334711a0ef3f54c044f8a3a842ba8ebd0b3a096b3b9f93b4d63efd1294d5194b53f071214d6960e250cd507968a125ca50a75084b6ef3351ca1d5cee14750aae7742ace822d43b8712450a50acc83af632ff)
(k 8 12 0x55cabbe4b714a7ca3c8a94a345410eec914cb77cc7c468775b83b96f2152a0e0a64787724d6f217cbfc7c8b70bd5b9928cbe4428ee40bfe422ca6ac5c5b96559c8453ad6122f43e57a424ee23d0b331424d57a4295c4650aa71174ee971f7ecfc1ad339691f7c854a32f90d1548938c93f52c47e5aa9464eeff909574845c8b346ccc469322cce22347554ad6120d69f14e49bfc7c9a31f2be22e3e126711e449a2dff3316a35838d250a8f8512a4792057b3f7ea5c5b91f12ac97c838952b523e25526b77f8a123c9f23ef98a91f1fe8b05cbe4ee339161dcd116a8b8f93f4b16a2d6761c44fb250a1ec57508b58fcfdfa22f1f099254ee12a54cb5235c8712a4755acfc5ca7e12a3))))
(br 128
(k 8 12 0x28c4467e8b5bc34a9054a96665a9fabd057916b7998b715ea987be44cebe12ebd17af954845cfcaf5b8af22ec97e845adc22d6f0d222a92662a56a7eaf42de1e17aa913a45ade66f9b09942955e2d6221265ea5c45845a350ab312e8b916a527e4bad5fe27e99a1e5aadc99a2efd64887a3451d1f9fa1eb76a91523e21aa915e4eade670f7c9dc9f845b55112f56a84911116d53e66615ed53e46a97a7ca34a911684a1e21e57ca4d53e666b74e8f92f45e9f2a9084cfd4623a7ccfd5eb73f4d707)
(k 8 13 0x146579170d3444852eff045a5dfe11657c5d92fd26a2ae8b1a2af0ce4b856b249745d2dfa283530613c9de1ef9020646a325c5ba330f7f83fd1657adc8cc3df3291166892f12e7922c8cabc2dca557b45f31504a61eb36a88bb2443e521cc8b22eaf99b560e344bd23687a3487adc5e878accd18e89292b8e9a2b34691d2f55212d45acd6f331213454a4bc7dfe47c3263b330995b83baa4568eeb73463e07147e3b434641ce7e3b966b799c3c326be57d6e51632465a3157ca74649aa2f48fa2d177e8a54349f12ebd0e64b93e3f516ad21f191664a61e14b3316652c6d16235112f45ecfcb34bb45fe1a3151fa8c83f50ab93245bb445b9faad11139c65173308fadd5a2f63212ebd16f1f68c3df2a7)))
(br 120
(k 8 12 0x54c0477946ad8e8a77ebfc41d1a5692a598af5b9157e84b858a5d5b1f0b18494e5ac55df0523a2cdfa08d2953a7ec7d6a044c7d1a5284fe3e892955eb70695789fa368d3f63e0d2fd0678d8694591b4fcb68d53ad60ad110f4e89d29c94abc22a9d2ba89a189d415df1f5a82363ed111d8faa423f3f5493324d3b5991f77a7424e1e2751124e668b117112d18f844a5b1f25b1523e9d77a8c498954eabd6ed50a32be2e0898fa8c28e3aa5354b568844c344ab54ad07529c47d1657a261ab511628caf8b843cee7b11645d5e8986a756e093879054b858b54a557ca482a3a2249f91d87a75160f69d13aa50b5868b582a255e49487c7450e1e9fc149fa370d4bc7dde097276a54588925da29d1a2484d18ec54908a3242af8bc041129fa2c41512af23a9777823b334fd16a58b897112b523a9d68c7dfac9)
(br 126
(br 100
(br 87
(k 7 10 0x3e4d114a5a8b54b8bd4849fc5cafa2ef942a247c88b5296b152425e8b5112858bc0410a892962e1cc97102857c842c5e0245cf911224aa17ca143e51268a5e3e27c92be447e3ad18aa749fa8e4d60e1f5f24cc68cb5214d5123e49f14782b44bd081344fa44a7444ad52e1f20ef1f68a762a0ee974545ec1c4f97a27c2aa2e428912215d424854144be50aed)
(k 8 11 0x1fe692ccd111744af41dc90af4d17fa74525a31521e2728aa74489a245e42894590d4849a97a525a3054bc7d0125aa08b31228b11f48a7e6a08248a2c48a5e42112730aa8b112975ebb4484d12963a21a89295fe21442a929dc3c0ca929dd0aff7c8275a31d13f2770f9984fd0f9da75a2f98a89f0b52167e4fc5e022248aa2c52e7e4762a56b44508795691514249d2d3af916a4e8b596a7c4fd1612599bfca491247491b2cfc8aa3b0f7c9474fa15da1128abb49c8ad4d49ca05131722f0d0ed5a8ed5693f4ea7c5689ca0b1715a8b448224c2224ad45ccd254e89dc55254d5daf91265a9254551727e44a2b1d0a4c74af9562af94eb463ea3))
(br 94
(k 8 13 0xa525a46942ff2628792ef90a521ef94592e25c8b9f28b44c7c9f9338394152c047ca8227f413e4e613fa0c249ac1cf9089a0a95162248f4bbb413530a4298a244bb443494b25d3912f21b2ab29d7f889098a251608d4be62894bbfc9892e25da24d53144c163e808598f60df5350454e830f449cc2a953988f227e4c63f530af9de67414484ce828954a2c54d129776ad4528d17c8f9344829f268a749f93f9690f7c87cd447c92ed14c60a898f85ccfc2367e03b8de39adee68999d06023e468851344ee7911e3da043e4de214d628347399414cca0a8f1b283013b88da5b4125ad112e428e73112a328851954b21a9a2440ae5daaf)
(k 8 12 0x12a52e0a894554611282c555eb70af075ac8d251c271bcb757c7c0f64492f590a3a5e92698fa9e0ab51152261e47ca5a0a8aa84a921e4994b2a63e8d27e8790f8fa5546454992a4548a944a555e11424ca18e9d446e4a8d59bb441445a1e544612b5465788fa1e8b23e87a8c95abe2af949856c154e27e7b2949512d3d92d8ebbcf909596a7c0aea17c92e494b0c551a2847705796c1d2a52aa48a92e549f226b153e44ba0e7ca4d1a3e48bc1d2aaf15a27cb626b013b89f5794e0a39dcd52d0f71f30ad5dab9)))
(br 90
(br 132
(k 7 12 0x11b014493a1352fa3562af09758c442a5622be2a4345ba6abd80b544b95e0699fabd7a11258af40ea9711a4bac457a26865bb4444858af488b452f4bbbe3e29257b462b0511245888a255227cef47c47d1a8a8469455277097af8772be6a4ac43ca2775483893e46a5dde6b15aa75c8511ec8c82be834b5b83995e1452f4177a2411623d2f4144aa4398852255e1de951528c89ad7dde894bac57aed)
(k 8 12 0x404ef0d12f6522a4d116668ca62a28d157785bc34bd80b5408b53cee1a434a7968989a3331a2a721b0112eb15ebfc1131f5e8a7097a9a471f68841e02226a2bd14e5463ed14681ce3e80c342263e53af48f8bd53b456e293232c25684bac5a24552d5046acc5131f77c1454882a5b41485de28c91a5290d252d166549498691a58ccc4556e90952485df1f3b8ef4282256f0d25a90bbd5e485012424856e8c9ec38952838ef2a5122027712e61998a916e549de898f839add1953d0486a5a8cac57aed))
(k 7 11 0x8a9a30516e25d15779521de97153074a91541d1aed1355888d20ea976901048c1d52ed1074aa756ed51338386a91a5bcce2e8884ed5d3f21f1f8284293a7b15257d0f77a329716e8ca6b07087a15524b456d119692d16e634543dde255055ba25dabd)))))))
(br 89
(br 118
(br 102
(br 135
(k 7 13 0x4696c839ac2a85097a7f4086aac2897782863268a9e5e7b09da14b6518518ff3b3d86b11246a9c4492d8ca5c28e76771bc7b94e7b648a108d1ee572d2333b6a87f4ac7ea331b5ebfc2bcf615e7b4488d25289a583d9fc648c928465b09123e4ef8c99c8c846a0512af9d8fd57c7e9ed2f95a4c236563b9265e84b51a7f10646a8c51a7676b7)
(br 100
(k 7 9 0x244af13b57c1c3bcaf7c89da8c25516b77fc844f93b7f84ae7eff4b92f172ef0859f8b799bfd160f72f45c49ced5efd1474a442af53e252a14b53b12a5393e4652ebd7fc6c5097a2849177926122630b594a34851de46d23319ed3e4b410abd96c65fef7)
(k 8 15 0x13e549232d4443fd4a22c7fa8d6e2bd273b0af13f1b448714eaf445d265b897a4c7ea5e77adc7f96f3f4592d4453b518ff27e3612242a7c96bfdee22ea95789fc243492d2d90a214ef3fc959fd26f791a341a3190d32d7f9011231911a4488d6890748cb53e48cff12d45cbd26971fa7fa76276fd328ff0f6204974993efd9588abdc454cafd6888dbfc3bc7f7f8f6bd0ff3f92e7ba4c25e561eeef3d8ef2f6369f968a313e77a560fe7fca4bd129b0bbcf6f79188a9942ae9f1edef291255ea741edeeff242d513b29425ea6bd7f8abca4bd4fc6e32a107b95e7b329291463dc85fe1bcff1179f95e14f1b7f9edaa25e8d9bc9688b97919484d2ff2367b95e7b5e8a30d63dabc949fe4a52b5cbdc46a325ec6d3eb5)))
(br 123
(k 8 12 0x13a4697a10ad15092d11954e36bd11b8c91b96b452e4542362a7ea5aa3244a99538da15922bc86a526112e1fe96bd2521fe56b90834dcc24dd0a4ad1b4b83bae438af697535aa7c8a894cb494c54a2a15925c9433bc46b44464ef3d92ebd4e8a592e1ed3abd0a4d2d2b4f9deb95a84ad26b954c8c07325cea4acb41d65afd119969494b5fa856492b3f44292650b4446e32232b150af53a4b41332b4b92142b2454d164652118434a5e36bd5a82928524d1a50b4552ff)
(k 8 12 0x9f3544ca0a8b91783a343be0a0db0512143ea6858caf4428855e87f234ef2a5722a4856a88d152b92f446a327b9785c8de6b0bd3f9ee464a52d08ca567325e5a4652142b243f92f46ca148632bd7f88d06b25e5e77a647794b3b94b26a91a2e7f83a569f0c643caf1fcf64647f5084ec648dbbd32bd84ad42760a968b75092d1074ad270f54883a4c9f578850ff4ba4cb710f7f93a466368d16e4b53ea3097415264fabda22142151240c64398d12050b051724fa5d7a10a5bc3c9f03d91b2d4eede4b52e5bc4b90f3342bfc1ee5e8b88127d2e11a2e5273b8a87b27c54c1967697d15029342abd92296a4cc41ae5e3da6445e964b6361332d95a7c5792f4ee365243b95f355c848c85fec925e27c7b328309ed3a15e5043bd45313992e4c4c32f8d93112b13319a8a632f2369f7faf56afd)))
(br 123
(k 8 12 0x4fa5c4653e0fe7b91b3426e7b4351b4fad44c9a2778f13f4a325c7ea14a717a539a2668869ec3366a25ea71b5ac453e17a464224e67b66a9cd10f13d82f59a969849699a6b4fad646c90bd0bd68b255e7784559215a4ec54a2b3632d14f827ca73462a9d2b4274f611a9f68b34688a78e877d14a2b064abd91be4609a2668a9434fd21a7ead42a6222d61ad1045cd494b4542236d122eae2d4f12531988b354a132ad21f0d5888d0c2184da90c6460a331d43411295cb51a29cb58cb342944b9d43ab1d4222d1b524438874596a68d950a18e569d44ca1442ad65afd649231826684cc64fd4b52f2b13709342a5d9a25613b5d25c8796a6b535aa2c8c818e862d6a72d099318b5266a7194b853953475822a246c952d4a42649796d4d6a6387c6d7aff)
(br 128
(br 131
(k 7 10 0x334af105579094f909918c71e2af8bd2c325fa28c6aabde23f5332661f3b1aa8286f265ff1b024e0af120ac13356e20ac13357a3343fd9a5bbc5aa8b09d3fd7a2347b2768d8f68911a7e9ad922f49d19a5e9fc8d13f270bd84cd5aab5)
(br 68
(k 8 12 0x29c5392d45ade0ac109578a1e43d1b29c8b21ab55284ecafa094e5bc3df2cd21a0b786a544351757a95e249d8e25caf2947898e8515f177e8931fe5b8f9a09bc9796e2ddfe8b0af3d8ff45a369da9c3f6771766846cecaf0871ee5e8b9cc3790ec711aff5ab242de764e96a24c45a36a14458e29d0931c7f93e424c722d275722eaea84a18a314f0f22d6f3b66b547e83dc14d5116414d58dbfc869356ac244bcde2bcf6fd5a91704bbfe668bb241ee2e7fad449d4e5aa1f05608972850f0c22be2e16e73538fd2dd16c910987b548b9fe6aad59abd)
(k 7 10 0x2bc4f909918c91aaf18bd2c7e8c91be1f3b0ff43d055e9ab1b0f1304cd5b87fc3d055e85bbc5aa1e28d1268bbf5928b07f66882c6cff20a7ea757a0f1469fa6b6492727443d1a6b13e7f6aad4335fe91866be466b561e35445b060a14acd08d5889da756f052962de76d57886abc496a66234b745b342be2efd6483fb3427582bd11a7e88d3f4d6c913a234d63fb556b61)))
(br 138
(k 8 12 0x18248c97a4d8f0913b43926d11a211a8b142d17888d13aa722cd160adc87a0a0de9d6384ec644996f3322ca7608b70af4ee32a76689d2dc1fd5a4653a5bb044eb1c9da3227657c653e5bb35a2f909f16a6894e49c3e4683890a4ca7345fa042a04b99dabc8695ac109dc3caf4994ecd0a73465e116936695ac77c8f146410a93578a52b5e263b4478857a5ad153ad60ac90d182897c1c27da3055a8b516b0710f4994ef966882a74a12768708d3244653aa1345f2116325a33b838a7424d182a4d8e0c749c142765243ca382adc2dd165a90543da33b146638b513ad187c8de2d5)
(br 148
(k 8 12 0x2466487b1a2a75ec145ebfc4bc53a7e0a162bd1624152d5ea5dfe2d4539fe25c6152d26bd1fe17aff928bd53ac45e8bd29cd182ade1ec111b7f8c111b49cde9d828ef414ad08d7fad5921273bd269d2d456a0e77c85aac71aa116ad28ea9aae0d5a5a9ec222c87a42a7ada2592142d58385ec9c112bda2c6429d4a6a852c8ccee826f29d2624d6f0f7c8a54d4ef2dc95a325bc3c2f6323445ec654f1b7fb342b4b5056bbcb749b3592126ad2d40de7f46c49c3ca352845ccd0f5bb35fe1a2294ad49b2420e8d2b58eb124e3461eb78285ba8cb531c4f91b3f98e2769357c1c26483a2d2629c63a4c9d91849b3450a769d5bc3daaf1)
(k 8 16 0x23282bfc82b0412795a36c782c244fd1b8e9231471727e8dc461a24e609fc8da5c8da4ea30ad77b1e0a28c84b1daaf108b7f8cd5b860917295e30d1feb51e27c89dcb5fecd12d8b9fe9dbf59222efd3e411d1a4b64bcb50f60896c6d9aff5e909212b51267c91b7fb344b5fe8bbc5aa324bd0bd4edfa66be4335f278b563208d45dfac9354325fa2de1ef916a31d922f47ea1b3b878a5355e2ff6890916a2bd26fd1fa145669fb1925f0f49be466a1241de242487be4f149b54669fa17b0f7c90f3c5aab70c13361e1171d788cd2d4689fa8ebc54a4b4cd24a96a7668c3c4752d8b9269d8936893b5bbc5aa12e66cb4b50fe12d1a7e96f0f5ebfd3a054c361eff1928390f7fa12d50ef6484996f0d7c82357b0f7fb0488a2e0ef2dd5b1d7f84ed46b722e4951d4b5fec76abc56333))))))
(br 91
(br 135
(br 149
(k 6 8 0x434b114d668937ea1af9093868ff3545753b055a89366ca42c52957cd17c83f942d182c54649a21129312ac966835a5484962772856aed)
(br 69
(k 7 12 0x8aa1b053e486bb414af11e252c560a76b442361a3f51509346c35f20893d93a46bbcf913a5291b0d82b043c52a1056090578c34f94e8d176b241a33b78b54689291ab017f8d50ee355130d1aad182893a2b0d485dab5)
(k 8 15 0x3fcd507fb3512ed0b53b5130d1daa91aa3c46ac548acfe0a76b442d53a7684a4909a2a51a33f76895355f3531f23345ac144eb55de22499235a3238f8345da7cd4d5e354ed112608c9304ef0d1da324eef9498ed2a4829da355053b5130d12657be43b52a35466bb4b544bbc354c94a91a354ed16b293495f2d7291db5357b46b6354ed0d576aa43e87d1da9532866a64b53b512354b1192993b4829da589aab53bc344a4f14560a6a9dad19d9ac2d5da1da1a56a182a742502891da1da82c7d6a778691f29c4859a94bb5f229c424a760c143e84ebc54ed51aa66bb5de3f478b54f91de78c143563a7c92d4ee0b15105355e2355055a99b2912966bb5a27b)))
(br 120
(k 8 11 0x3bcafc7d1741c8f91f869de8ba24a98af8ba0c4f9de3463f230d58b9a222282c34226b717939ec7f961869a21aa58bfe673b22a80846c163e41482a0e4e0a588c7cef14a2d5823f4b5334d544a4241bfe668b11f0778fc8e1a2bc5aa4a7ec7e2e1168b9de324a58fbf445a2e778a724e522528eb048bc8e3ecd7f82763f1714a449318fbfdaa23a46902af0a5329233b84acb48e94b4144c7c2d4ee1955e182652242d646778fc346a8509dcf65388fa3450a3ed5448af29a4e9ed62ef15e4f9de23aaf15e49a7c96bbe2a4b4fd22f1d0893dad44aa3a244dad523aa508bb05268d8fb460b4b)
(br 102
(k 7 10 0x1151fe8895e354ff9dbb468a76888fd3e4ef3fd263bc8abe55e115424d66924e84a4e468d10129dfe09da0e42ff76877a02896aad48a9da22d3b8088bc044065a49bb53e2028127483202769352d62e7ca255e4ec8ba2c102898bbf4a6a2e2256b08928d7d1745be63e296a70448ef4b90c7c359163b8909f28b41ccdfec9)
(k 8 13 0x14a0eeafa3ec9256a14ebe45293a4694e1de9d5a8b5295a30508d2744e91511268c7d1ac1829da23e3462b056a8234a2ac5a24ec14ed0b14f90145516257111dd5247c448fb1568b556b0922a7691f0145a3378a8b94ebe425572ed50832cdcff294449fe8d27453c544e89d32a2a1067b0c29f76ae4297154a86507b449268d103159bb460a11f689fe4ec14ed5a9371ff331fe8fce45ca1a2bd3b47d063466f1510147ced41c9c4e8a14ec49a7e2a2e449a7cff768891fe76c848bc344153af916ad18fd2d92fd))))
(br 100
(br 126
(br 127
(k 6 9 0x9da2c25a76f905ab051619b3b7ca9c4f8b5304ee3e55a1f24bab54e14b1730490a1ab544c7c6087cccd5a22d4a22cc7116f94292112f0d5abdc4ba5a11d4093f4b8b84fad64228290ab5f2ed)
(k 8 12 0x22a7bb1c2762ad124a68c1411587a75a2ed1253448cabe2b61f334e941345ee23c8ac3cb97689d1d42dab54ef918e68857b460a29c68c7ca6a0aaf7c8c72667bbe4ed21a688ad2e5f23058f1f10d45915215ee3dd1563abc08745ccca708556972ed7cc3e769313b24d5a15ad18f842a66027b828f3b47d3b2509d56b45f215ad11a31f82831ab49aae4a59218dc7c8dabc2e52e2e490ad53215ad182d4dda9f13a0ad9da7414aaadbdf2934793726e9357845a8431cec294c12d6768f08e91235cfe769f09ba4d169dabe0223c9f2d42dabc27e0e495f2b9768890af44a4c609254d539328ee10aaf18c9fa7d123c4224c64cd273756a2c294c178a6f3b105495822e45f7c8c14fd2e3f17))
(br 70
(k 8 13 0x3dcf122a21539455eef90854e5ee78b44117157c8ad345eec70f1868cd3ddf2639a243457be457a0ec710a4750d9c8afbb62af721a68bc43c61a435157c886c54cd76c3e76931da7b8c121e4b63ef1868c17c82d5aaf7096c363ef168829e2af93c4f763c8c3b4f94059a2d4ed8a88ac35017883565ad13b448d29958ad9d93a4344ee2b3535ad5ee9f099a0224b4b8fc35e3170cd6390d14ec78782b65b1731de225ad53b496c35eeff)
(k 8 13 0x2d4ed33483b1c455da1db0f66be45288dc55da1ef2d5ab441629f828ad2d62a35490a2aad638ed093539daf9668854e46895f76c54579391a276c5676930634787695ad131e3f231aa4556a25dda25aed25a8691576ad4e29f7bcd4888c73460a534cd415f202d65b0d3e61e7b9185abdc3c5aa66ca480a3f050b58695a66d1c5a9a3230b94ba461f2b966bb43454a2c56a2c4b5769c53e35443602cd0b13195e4053ef18bc9c41490bfc8abe5822c48288288727df33b48e2a9d2529984fced238aab58e1da9f0a6c85daff10f498a78a89f76be59a274ad12d4f9feb50f97f831a14b54fbb5ef19)))
(br 106
(k 8 11 0x939df05284548ef10e4f926a93c8a912691c54454a976be542f711a7894207b7fa8572cd08ca753e45446be5261de8727c3fd4e48c91bc5ee4ed238aa355a2129f3fcef0ff9693a20b3b48e2aa123248cff77bc562087bde76871e248dee9f0f1a3a76276f73be4614e8d7ca4c78a6613b91bc63e10d9dc3c53677237bbfd52c7045bb612295e224e4051f8490178c5c8a88fc5de21e28d7bb44f60ed45cfcf1088bb55213af10a9889379abdda33b438ed095a1d52f723e809010834c8f72176b35fe455012461b4fe54bb44ebc480875264b976b349388ac8dde277235495f4ec3e91b2910a1ad1b2368bdd3eb5)
(br 118
(k 8 14 0x13e0954fa5c24e2a0f293548a97fc3c4b850c55f228407da4a7c9fa1e2a9777852a7c4b9429da4d53237b8930954fa5c5491522a937c8f97fc3c3d92e528ef297174988b4fc15fa0fe4bbfc46dde45a1c49e2e7ea1e7b127869de54a9445e0225ca9888992228f9ec973892b151308e33529657a3f310c2838714bcb5fa2a438a5c4bcb495c8dee9f5aae449894a0d3e1234aa847fa5c8a92b204a93be4643ca93bcff4ba4c8aa121a46596a7d722348ca5212a4b22e42529294b51aff21e7f8b93fe2e7b12a485fe23d5212930a5430a64755ca7d6acd)
(br 88
(k 8 12 0xfa56a35831d43460860a352386c3c31e3209f2b58f1918e539a30f9d81268d6098f2513ad191c54868ef78843e1a8d1178ebc5821de4b51aad6392d21f0d5abfc28e8ba1a9f09f45e4e9192345656ef78846a1b2311751cf61f53e8dc25a2435171de3bc8ca129f2131741a7477a1216e2ead1f277a1213b47d02f18ba343494a77836cd43bc348f4fad5822847f92624d4319126ef13e8b9dead08d91e77d1c78a2a8dc7d0e23d0f15e8791f4b15e77a1f2b21f3b498f17fa358f05)
(k 8 12 0x1013dc8091d434a92d5ee3dc47d6a82a75fa27477c1480a3e256f724d5277c74a891647477d951f4ebf5e2b90b59d93b99878c5cb5808f12d5ee1e3171e27d0a98794978a2d261168dc1452e3a475fa77bc43d8f73c4fd4fad63ec10975289dc3c4fa2b057e882ab58e1326891a456329f6688aab49d1ee8aa342748d8ac644ec4b48c4692e938fa0215ad18ac1457a76919178083a9ecaf3fc87cec8693b8ab45ee1158cced1f23e8d4e87d1ee87887a2e2a8d1a29749a9582f9))))))))
(br 89
(br 141
(br 127
(br 123
(br 94
(k 8 11 0x48c18642ab1539692534647432424764a24b498792196bf47685f95e4a53c644b8f53f54e494a9a9e321397a89b2364a8e98e1e26aa712e7ab44a4a6b2591b044392d0db5124a689644065a43d2392a151a4b41cc875092529cd1469253b4d14bc8e6a0619aafc94c3dfa4d42bc9446897a9a9e32cd0ee43cab43834cb50f3f88714a92a027710e4f98c919fd0a202630a620a7c20241ac9ea8d091d464a4d64254521968a78c9a52e21c94a224b6a28d3f422ce31923225c8791cd59ab5)
(k 8 13 0x334a51ea4b5dab116a6684851996ad4ed3f50a11b497ab24465423356a3b4fd2fc76a223c5ead12329a853c6453cd5424d622cd5291d14e68bd4ed5888cbd43d632ed1ea42bf5937102866b2366868bc495a6a88b354a3b45251af51da525eb430b57699a7ac64524c7509497abf5920bf3453a2fde2f558ca410b2d5a8465494b50ac97e8d12d4c916aa116a649732d76854ac454a4678b448c9fac97aa641dab95484b5da851069d0857eb244b66a8c9497eab4418ed3baa58e0a95ccb47e993210a7186ba11a7754b1c96953355a93d13b192228d2a4969528c9fb2b1114755210ac917f417ed2429d42968f17a88c9e36325a2c68daaccf0a1841fa6150a234104891b3d2fcc2f1ad87aa347a9433d05fc94ed50a5a6191cd59aab))
(br 118
(br 102
(br 140
(k 7 11 0x17a7107eaf6a6832765ebbc5ea7655894a8441bd53b2f4af6f0e212e6d928ab2f46acecf541d1c0919e8c722d1a32546690d1468913467a859d93f4f53526b290b646aac4d51651ced4211a912762367e9aa85ea324448d142cf57aa7)
(k 8 13 0xdea89fa195dea13d47eaf44499226b43558fd14e631217e9df2911a4aca94844fcfd45cd4c24d52153aad421bcc710a5094653b2463aae7741142285de22e9aa84f5468f52b8852845e91d0ea8d55cd4202975ebbc558d57aaa666234a31ea5ea5cd632446b1ca9a7a3548727e8d5192ea112ebd11a54bd54f230a12f64a2863a84842942ab0f555ccc50a9d1a0de55a846abd55224aa0a14558ab999294ed4ea12f5fb0f06f4a8ab25cb2244716389d9575d156638ab38a54bda18910c253a84559732b1223886115d43079a86321c3b8958e91aab548a10a18ba529f085ae92510b3d9092ac912a5a942224a14baf5df2d))
(br 99
(k 8 12 0x3548d4644cad4439711aa9931b242a6822a51a1532558aac879924856a2760a2441a28d6a9569d121354d2b59c92149420daa92c655214eab48d0f1de929fac90fe928a8a44d12c67b050ab54868ac4d53f883a393f3f44e51ad153c650b3b12220ab13553a08d589569d14e55ad672264b912a468d2c93548ca6ab14b846a9c99053c8532d5075136661de91358953fb242349ab14288708726ac4378ee31a64a383bc9435a149558aad532d10a489a243d196a92d465624e40fe912c65a4e52da8a32856489104b90b514652230b256a2c4a8a728d2ac2ad632d10e204c655c6552f5)
(k 7 11 0x972840db6f25d4212f2520d0ac925a075a0aada2a90c2549fa13554d2e54bf65a26a972a54246480a32852a2f508ca5a90a450afd64921404a111948ce64ba6454e721c425c6fa9c05363f83b8fe712a6a78cc3c54d4238841a64a99c662428a9cc4c22632f4bbf57ab5)))
(br 128
(k 8 12 0xbf2841fd724b4a525a856498e3248ba35830513d2fd4a4f59214e3fa14a12bb1182854b1c909dec996ad42a33d3f91a84816aef9ea144f5429dafde22846d2745756b430855093d5a93a9b1924f56aef63b546a8564e64bccca746837d6d334d844b54fe8483992e429334752a2a7315acb448d0f4dc94ae836ce41b53725a8917496870560af49992d8389db54bd448a5324d52f45ec942d57b2d24a529aa4cd0f5e85e8bd2d557333a850c5c9996abd4485ecf45ea254f434685ac451d05b16aa3a0a95520d242b242d52ebd16a2d4f16a82da34a5215924b42152ec912eb55ecf44f59217b3d9186acf5e2254b516abd96a25decd)
(br 88
(k 8 12 0x9ca343f9de82ab44bb542360a235ea911566aa0a465ea3d52d25b0525aab4b8d513d3fa33059ca743463277919a38ef99843d197aa0a9da88ef3548b94f059c91911aa71fc8288d559492ab35b4d1c26a6b379573396a148c9111332d4b83291b3d475191063f91703b99a14de53cb5eaa913626d2e214a55490513677b544d88746bd4354ad296862b536494f546a8d9211b055cbc42352d216862fe6a27492a343f9364946f46a532d828829e26f09d92a5c92afc64a4a26c438dea9968a98ea6b337a89286f82892cce4687a345384dd6e4a5452543d2d99a5d7ac1)
(br 83
(br 158
(k 8 12 0x8d1fd0aa50d2a88f546a32c90de445212a4d142b54318de08268c650abd0879567325c3c9a2855ec242860a688345eab564bf43f50a1ea9d6896a3d43f5eab56482a5ead16abc44e89711a855a87aa722352eb564890cb468a8482905469de1a33b8ca74226224294245d3b414d2b50d618c6b9d91940932a96ab1c464ea5747ed24458b53db444f96a91cd51a464fd0fd559118ca2d4a4442d62250d0c9d8b52962250c6445d2229542fd0909d4b596bbd920c6464eb7122264911468a950c5c20e3291a1e1ac751ed8f3b6a85aa1e8d3bc3c831a264222c4fa15a250c657acd)
(k 8 12 0xd125a88ad41c6224d54f3451acd16a3f48b4459aa5077cb56a1574325a92bbd9a12566a85fac925a11a636393b6686378878c452d1e263cc512284c9276b53c5a2d525a92925848611a298a35fa2d437b243fc8c298fd378c70f09a9a51d4b4c697609234b4469a225cc74311a68c959abd17a6a86ab1c68bc43565acd4682357a23556cd3c66a4b4cd3c55219aab11a8eaf496a3ac97ebd411af514a7e851a349fa92fd7ab25e21197a8f57eb258e609111128ccb4344c746a327ebd56a46430bf43990f3084b4d28e98d2ec15e8a50bd778a14689d97a8d68c94324bd2948d29846af512235a3430f14b455cd51a7ebd44d51a28436bd592528a11e48d5ec659b29))
(k 7 11 0x8ebc48eb3496899788f52664624a7ab1c4dbc67618f1718e9937b54234ef6692547492a3b0f0d32d608a9c3c306b32d7e866cb4aebd04b51acd1a2fda08cd3f57a1ead131c309a23451acd12d66aa468bf63aab1ea3d5a23d56a1de46ce496a5c236724bad47ab458e0d163a359a0f568bc4a49a28c9decd528ab0c24bbf4468735a868a5cb54f88d11a7325c91a5a6137b0487a320de9777b357b29))))))
(br 118
(br 123
(br 85
(k 6 9 0xb5334668e253c6423283d057afd18e5caa454c8c17a88d641c5925ccb56a0a12465a0c248a862b353f59a9f25a508852a4b588842ad57a4b463aa646ef)
(k 8 13 0x1faa13d45aaf45a8bd9b877b24bd4bdac5c8c75a99a12e87ad57a631620f587a65a266896a22995a8f53f47aa327e9df296487ea1ecd1fa66b24a58678793757ad57a7b17a18e5ad454305ed06868787843b248aa845a8b52a573110876696abd77c8c8a8cd25e5a45448a2a9699b351298ad0d9225686d454309758d7a1431566cd56a3d4578a32429942897488af4eb445aaf468b363209166c644ddfa17afd66b249497ab51de7e9353d6332d9787ea842f59ac91de5ead4275a22bc85648ef4648cbf59a18485252cd5aa0c3bd7a7e85ec351117afd5a86697b6d17aef8c8ef1726897afd96a5ea62d4a13d46896a66c446696abd26a889df431a290866c1e6a77cb6469f))
(br 119
(k 8 12 0xbd2e4309a48d3544e57a324bd43c8c5288897b55294de31c5c25d7aab2461aa649ec489395a90a1aab554a1e761aa53ced11558b53243265b2316a54aa6214a92d622ab80b1c5e894cb4a1133648875aaf65e19c9b8ce87a1e762844e5122f67ab50d5ae925555362f4af2167ac98b951555290c933cec5043790e92aab334da8429e1e2246b29d6a21c9799af646cd0bd5a812e33a1d6abd9785e99b0f2964f96b5ead62e31d57090a1978c716a648cd50a1e7610f4dccaa116a4dd42cd03290aa16688527d5ec98b8b53244750ac75589d8979788c9127313e97216a62c33550456e5f3130ad419c97978a18b889284614fb357afd)
(br 135
(br 85
(k 8 12 0x3ab44489ea4ec4cd53115c88c92915ba9d05fa890a599919539c57ab511d1521c633331faa742891a5c319aa46592589fa8509141d1d35a66a9968d524458a14aead416b0999aa6222749116231a1442c5c4e93329d2242cec2a71dad8d1445170d186cee66a97ab1c8e84dc04f53f47e9beb61dc445528c9fa3f0a9639be6653880ccc4694f431ea444f599aa6461fa8c9ac4658f331faa79d86a87746ccc92a3a0b68d53888a351d99d0c9ea528ebf62ecd)
(k 8 16 0xa90c24293329c428c27f5e8a95c8856aad429e42cd2324fd52c70214a945cecad94e635a86a96a40552630a97ad6d8e1fb5b0a94667f3329d9a17afd05ebf532b50c9579ac638c717ab533632235194f466b45faa73dcbc998469bd4e2f48389ecfd21136bd808bd86d4443887484fe17a8753d0d6a4cc21d4f43668b14ec63a64668b163a1d532317a4448532418d0a9b109a186110d589a27aa16a28d6386a8c94d84c90b011c46146826cc242ced2343857ae49b15e4b57a7f3d8c931d4482a028487b356429cd0d6a2345383dd6d3649480ccca746d0d9a0f5a8b5448daa58d5431d1ad1294214f56399a870d50ada1b517aa358e2359a136c73556a635482a65a8ecec5e8af2f454cb6a6202a8cbc336028d1532d476766f1a2234a166892a351d6498c2d5721cc96a4a85688cd529295e9edfb17))
(k 6 10 0xcd0951fab95a917668549fa952e58e6f0a15e80c27b5e993177e864c5d8e7f20a41424506c93185ca023f65ab5202c9414deaf0bd5a8b5325fa4a53552d230d146a6b2d4659a9f))))
(br 106
(br 119
(k 7 11 0x4ec9ec8c446531719a8b844b36462462d556c710a25a9d97b4144b367a2a56245c5899b238ac342f5562f5112262e2ac44af6464445a9412d49ea9d572f132264b510a4ea9d5723638af7892913f3b0a764853a1ca12f56b2f14a46912788a50e29b2256a22a895093b2844dabd931727a19e7650887a9c1cca0ab29737ccc50912b55ec8d9b01)
(k 8 14 0x99c8c7b13b246f599aac31c64a221be46b5a888bb1c97c6445cde43aa5ea11b1148d1778a9c45cab5484ec5d192a5e2b1090a1a5ead45e9be463c43794a64a22b58b888923868318df234457ab54693b0a70bd5a9fe7b2302235d98a76b514e2ae66cd9ec5e87011a25799a5a95631c5a9fe762d45fb1c5a8a16388d292b52a5e27f8b84b4f1948f199d4478a67530c74c97a3c446b36532318e578f13f8f1334c7919ec0d18c8ff297899a9f0f13468e21e4649b5fbc4cd31e5248c232619490f919bc8ba461c59a22e9d9c5e2bf99aad3a48c45e929d2a44ccde1427f8b8852a556c758845d5e45d3af11098ba46b50a12be2e91b1c78a1e8e9553c62e2673d91b360307))
(br 100
(br 123
(k 8 12 0x24e4d4efa99fa9917a7a8f550d1949c668d2464cd41cd56a17a851294192eb56887aa64bd3349486b4bad6a7111de202cd305fa12f35464172975abbe220e6cd1fa9934425cd62dad53e14efd14ebd1fa63a645e8854558e22b3549d195a853a351966c44f72f0616684ca1430b35fa10ac7778b54bcbf12d5a82965ea766c647890d4b42165b535abbe22ab080a1e77a1d9a3d49a8872ae5e879decd21e2329acbcef43d9abd538bd25a78bd5322b49692d46bd4bd688992f48ca1cab2925693d7a84d653279687a98d35668971fd513357a9f25a21deb0f1014457a2f4ab96bbd6b23)
(br 128
(k 8 10 0x2d49db3496a770512d2f56a29d9b230c13c60a66c5c48e5a494c15e93d4b4bd82d445aa1a15eb52967a92bf43f532276b58283f97a4fad64627caf19b511421fd7a1aca0ccd5e2bc8e9fe76fd8bc1c9188ba95e224a8baf5822944d8ab44a1413ea52155f177e82948986953225fa08d27d5efd9ec5c868b996c8d6a4bc3594f3b0bd27d6a23446cf427cb68953c8c4593e22c8d5385e943534d82b65ba0c750d0b55e95f3d44c5d9aef)
(k 8 13 0x4f9a3050b54192a3fcec4f8fd18e57a350627d2a12ac10a137850d24a8cb6d621e763c46f254b91828331a342be6a2b4b5255827ea7cff1722e60aa227b2345de245d197a88ea1d2f0cd19a8d21e7a4748d318f54f54147557177e8918898b8244eacd122a508727e765e8c18b8f188ad67b0d0a59488919a57ca457cf62efd77a9c4560e07f8b9a2858290524f1713549e2e91455ea10aab15a7ac8c8789f0c70f8ba8de223a10b154b62f072768bc344288b94e9596c1491a0a18c4aa6c4a85f2555a7f8bbd582b1)))
(br 94
(k 8 14 0x2029f0809be1e82929044a14de5fc05fb172121bcac94b297e8a8c3e0a2461747b0ceab1ea779fa6f8b8a8c148cbd6230f538a5564779330926252c9428309379091124c9045dac88549d4afd14b052a296c4602b513e58a0214f2f12e2c5013f95153c8e1e20ab120a7ec0480909405423f5094056aef0fe3f444a7aef5383090a7f438829fb0120216dde405fa611de8537c3e2ec10579ea6f3be66084cf56a4f48727a7b87bbd4e0b6a12ac7eafc3f49b5583d96d421ccaf29c929fa6f46c3c5f86b4d94219c6f15e7b1de5744ad51180b341a2974f825dde8712e42a7c77aac27e4f0d0ab27d2e0824da7e4f4521a26f3593a9427d2e48e4ef55a93725d0f2d47b085235a2184795aa7c969ea5a8b54da3229cb51849f2fe6aab14927d0f538bf27d6a2fc216929f68c8d9af7)
(k 6 9 0x538a768ad422a80ad53a3f446b454ec722e5461e22e9d5f84e9bc0df518b9fc29e470f6391729c2b48ba14fe22e9d639bc9190f37cb41bd3aa3bd582b1))))))
(br 145
(br 123
(br 118
(br 85
(k 8 13 0x910ff22abf41d1a456321edde850ef42b248892211b3f42ab4464ef5889b163195f9093fd0f21290c64ef5ea742e45e9c53e465fe22a8d878a2a63117790f3388d1ff511ff353be5ab50bf8aa1e2fe2213e5b838ff2fd07a887c8f9afc3c1021850b495084f31ce2bf4d8838912865a9f11a4288550afc2863aff9a885284bd1229f27e3d871abbfc215112f4e250afe32cd22225ca09074f63a7c99c4b8a112a52c7496be4ceb90eec7878c7119638b93bd5dfe222c77784951a7707346bd43990f33a142851a41b357ea9)
(br 77
(k 6 11 0x10f0f3bcbf01ed02bd5f8813bd42cd2d42fd2617e935ea740f6bd4e90f2fd6a1425aa7c509022864abf43cef66ca443cef5a8bf49b1c3445faf53a10a46b458e4b92125d6a24a25ca18cb4552ff)
(br 61
(k 8 12 0x2725150a8ab443d6725148cbfd0a286854a62ac911a8c9193bd7a9d0bf25a8d6882150e2152d4ca344cafd6210a43cbf8ad2448a2a3fcef42cb592c70996390f42696252c931e2ab51925f9374a4ff5092931cff46830b244467e51c81a4a84425424997a1cc8131e2271087a4d8e949097fa368611a932844098f09142284814fc1cff9a83f96a488e73f27e4e9fef50a13993abd8c894a849eac250c3ddecd)
(k 8 13 0xa943c88bbc88a129f19a17e46bd552ff0cd2d65a5e8b919a5850941d727528b292f4b60d18ca7468972a92128c8a4b34c73445253b07af8b91192f5f29d31e5e0f53e686cd31e1e5b49d2ca1946548b98486d244b531c5c98ea997943172a9878b94248c91a9d172a931cbf08d4e98e54c3d262d4cd19a9508d6696ab90324a12d4e345a191d1425ad166b1513a5a88d6697a16b435cc2492c653e212a90cd92c6466846a32cd498933d48d2d4a154cbc3b8a9334e6274b513ecd2dd0c10b49649721ea4b54a8dff2b))))
(br 94
(k 8 12 0x9f1ed321c5a30715668c3c4051953a671d494428f51572534672163254268609729c944aa4b09345360bf09344a70d14b8b1284d18492b9cc9632ff24a29d922128d0534b9a2287254d6132b0ad9c91d05b35c951a26b094942764ad14ba6dfec11264393626a87558972844b902ab184215564d8ab26cc3119286b0e67b222879ea9a8a5234850e2ff8caad4e43c27c814dc448cbfda21ec9b2ac3451a496868c868cacab9abfe12cd04dcfe7b26e224e9191364693e4b87913671669df115583fb342d91955860a028d12a1b47718e032f4da5dfeb5)
(k 8 13 0x4cc24d115224a99c758268bd48ca3a2d454b45ea232d166a94212c7569212a5ea03ba35532d3d56a4ac84d248eaa42c953192ae29c999863a2a28d204409d417e8d5095256986133566aac28493948c111ab94f8bf5594e27da20bf4eb454a152c713ed1568872228c93d0f3fc52843d154b452c451b3d052cf54588c6556a71224d883cd51a11a854454ad166be46889918ed1568d143c1a2859c895bfe5a8a868a7cff11b0f78a8c53b05ea24c2fe6aab10f22a9fa587abc44a9cc4f65a8892ac73d81d47148c6556a76689f14b7898e8d13e56843bc51a55a142367a5598f11232145428ad639ecab88b349488d8781fc8da4bc4ab8885252b3f94346bc4ab8a8a78cbd4a5883d2c8acad720cd3891a444fe7b639fe41cef55cb56ac9)))
(br 135
(br 118
(br 102
(k 8 14 0x358fe5b28c6887f27aa4a5a5b80954053809a2839ac8396cde204204a74949838a5d569d2024982448535926ab33824c6b3392eab968bd0ceab202934e8c72ac9304890a6b558c74999c5e8f656d33558469c4a149a744b93a6393355c26da9b08107f9da56631ea359bdaa21296c1c4b5071366712b098890719dea6b5589720290b1c5252f3792e3f98f2d202528a529a74959aa97c244189b508f55599d26a908d4e8215568d848ab11240a6caa0b63d9565553896a12294de5b26c4e8ff354aa19c46a7509409ecfe101296969d1fe6ac2440509474a5be556670aa33a1227696c7156638ab1497f98f73038aa5fe559684dc044051aa54e831aaa8111d40aac95bfcd58496d2743146a582dd0c3790e4999e764d8399472d09528e5a5511226d925099c4051a50a74f6ef)
(k 8 13 0x14328d1b2d136324b125a8d268a312d28d929b3189b68a141220eb2d42b25361dc8522296aa557330a39d86d2743451a853d81568650daa8555a9c848da2e48aa5a46b252211a1eddeb1242134639689b3bccec94291525c8d3bc46b541ec97469deb94e88491b2b084b55564b50946d0c4aaaa6ac1d52931527794e958d51bc435924b46742572873586f21c3998e2c9d41bce663a249d1ac28c67318893785ec34c743ccc25269439fd3621a674249d234849366b29c4e8ff274b9242d5a18c9111284da83a92b92f6a27f3d8338bd39d0c19c7312e8d2a60f330f625d1a2a5aa6b039d0dde46a9d56b5))
(br 83
(br 85
(k 6 10 0xd52343d47ab55a29d0d14689d0f68d02c67b434293aef6ab1c6897a0e2d12f427a863db1d1a14ddeb506b1ecc71f268a5c4553d344b7434683e51a4a9e446a747ca456ecd)
(br 157
(k 7 12 0x2853b051eab11eac9129434a59fcf62149d3fcb6bd07b5e85c9fe7b648ff0ce519edaab517a3d4ef0b580ae5924c45c93a2e50aef0f2133389a26f4ea945cb25f20d6b72863248d5b96c2029495592a37f8a1946ff24c2027a954fe7b242809217aadc498f616d6eef6ab34518275aaf94146493d6abbcf6c7)
(k 8 12 0x28c66adc339463356f3d25e5196ed125e5189d12a4693acd3056ef51aa2f5825a8d5275e23c4f949cb7112ef668c13347898e86a243356ed116e64bd62a1aa9d08923592414f16a839c157ab516e354f113af9988bd354aa324a0af5decd13a589921fc5b5eb04648829df2d6ab1e7a7b18213a68a84f56a8ef20a3be1ac15e81e467648672025ec25aacd078b35925eb046ab1d2631c7ab04455eac911a778cd7ab5480901778d50fe39c156a1c4ef13d86a527f60af4f61295ec146a99a1824e8d14f4b70550bc44e8d53259a27582334c18abd56f4b)))
(br 73
(k 8 16 0x14ab14ec1484a4242552d508d92932c903d62e9511594a75f208d8ac5d098286f234869eb170a925e1a7abfc8686721a7f9e25b8ba1305588f511a4a91756bc44ac359245d2513a1848525e1a16c977fccc16c977f88b9550986c0486a0a26e4b295eb046a8d52d85b12d55be42daf43c4b6d5809154a44a5f34b080a6e524a501a599c27aa4be61a3fcf102dcf2f93267aa0c3602296b79496e2e324d516e2dc9b789df29156a597e0b6bd252869e2c94dc064a10d3e4de2ad2f2f0f9a590111af10e23cbe53652cfeb7998b717a2adab0184b341628abe53a3242d9de4e83d9bd0946ac60a101a1be4968f2404ef33b259a4044e99b29083aa5573307b939de25a86ccd52991e266952869de3365725425aac7)
(br 153
(k 8 13 0x1073d59ad509d60af4588d5524bd4eadc132b52a4ce324d50f543ac5461e2c91e2b1354ff0f9669623357a6f0cd35602588ff0fed54eadcb73b1074e8cd7f83d4de7fb05621015199a10f015a9828d3bd920f54b480ced46631bdaa294d52226aaa46aa74c11117c9110d21466916d1a6acee023543487c9a51b2d4eb356e6b0f24e9fe1f278a1c8692d4356a25a50a228766c05923fc84c347fb0486b341c494b04cd37a757a06f4e86f568957a87fa5d7ac15884e89d5eb047c9294ea222249d5eb356e9b0cd13a80ad65e3560e3244eb1c3d53a25b016488912e9d5ead43e53acd4d90d3d44b49d66be4589071a2f54eb55522742d84a91a5b3585e8912365a5b4eb356eab)
(br 63
(k 8 15 0x1aa434ff2dc4daf4d580b345e962c10b18a9921e4a91427aa75aa4548a9154693b053d42362ac90918692d829157aac410b0d80af5822eabd111095274b6a5addf2649ab1521a4e9fe5b852cf49b6487b26d7a4f54b0da78cedab0166c5c8296212b0d648b14057a3fd1517e2f537016690113ab70f546a02c90f54eb549f90da88853d5821bd3ab178c943357a0f6bd6ac241ee0221c19c349eac1789ec21d1a172853dc059220a7b21a434f7015e86f22a444bd17aa1809edaab5)
(k 8 13 0x5bb34c1344648ef6aad4137174259a234ab105559925ea6d6a17a5bb34c119b411926a9560e67b2ad7ab51ab0944c04354304cd5ea6cde1fecd1f2689ded509b5a88d3bd9abd3d868be52917b010b53552e4bc68d0ce621268b34f68d3bd560bd669e27b28c4e5151297c94149602cd1aaf13796d6e9d10951845cb6b74e909345270b74328d8e0ce2dc5d090f5a589b0ff5ea34b66f60ac47899a3355624ac11218ba4acd5b890b34f16a84b5117c9eacd494668a5355063553ad1071648f13bdaab58a88aae48bb24414f592a12c158842b244b93ad53040f24eadcb60ab7c9926aa149ec462e1371192a12cd0853bc78a1a8d6492143486a34ef6aad6026b))))))
(br 99
(k 8 12 0x90cbcbf55b54649271324a93a78a4dab2907f829331fdaa84ac43fa0a2665ab259a13a4c96b21126142b53fbc449c25ab010933f8939782ae671124d7eed0cd539260992554f2112658c55aa2acc90ab42b549316249c55da2d412aa73d936cd0f13d8992d5361e48aa7556d516aed80876c841ed62234a16a92d27557157c83db541429d6aaac27556b512619c9358bb4324d54983db545aaad4e1267b0f6a70859ec9562f182bbc4e95a29d6a266aba4c8ca9d9a2d412a7b66a9d92276a70b54dc05aa2744b6c69fcbc4edaa25a9b64a8c4b49d4d957577685896a5699aab0cd559ab010d52ac8d54853ce455a5ccd156a9969052e4d525c6aaa42365655b3526ed8482359a930a18f68d66a9c5a99a3354ec92129682851249a6e02d5096cf51a4155a1ed3b6aac5e2ff)
(br 120
(k 7 11 0x3544cdaa972024b864972b120b0151a7c829014ccb5648948b580c9c4dccdaa7f0b1648938532de66cd2d41272d9fd9a4b8a151b5602304b524e9709f14e50ade96a382bbc3d47f58a02538354d7015186a8874a5629b23a474538d14e9268d66aac7a96e2dc3d4d5a4a6b079d8f51ea5ab24d54d9fc4e9623546a8f55694ab11aa9d4da8e66ff)
(k 8 13 0x2f602d517e3589f3f89f518bd21cab99bb40ea4e8febd08d5eaae66ff0b12f42b5621254ba6d7b337f92d2c41fd1a2de5a2b4b750be62ac105e96e55be4142908e26f4b825471285366f3fb5666192293276aad455855a5e5e25c7f6accc2f5ab098089f2aca309b25daa55ccdda1aa28e5b27133949aa49c542d57a0895a89790a9c49c55aa4cc25e961ee4ea764c34769aa1da9f2f52e3b67e28c5ed2d3b21a285156aa6e66146a512e8b96abd14e8b96ac914e8b96a2d536508972d57a13d8bb24a12d676d593c05de2ac539194adda3b612a32a24e8d52f6125b8648ed2d54a6aa8e7641ca91521a3494d51b0955ccdfecd)))))
(br 123
(br 127
(br 140
(k 7 10 0x68bf4b53b4cd0cd3b4ca568cd38a84648c92a2ab3b59a3256b2d0a62c485b298251535668975a82152660d95352d65ebd0ed689823f468bb51d508b53365a0a176b34c17a8ab12d4e962970ee3f98213a8d668689d4b14b8fc21ec12d50a668752742f9dc6096268a34934bcbcb29624c85b22cb53357e284d12c42c53a994bd0d7b25)
(k 8 13 0xfd4d4b13b411a7ecbd439292196af49b9e231d56304ab2fcf14b66a2f466a4ca90a154949a0aac2846692ebd3d48528b24334f651afc558ab5c855a15925ecb5fb1d1375f8bf090aa29724cbf7ecdd7a2acc9156957a8c9152b12822a5623daaca8af65b0d25a2c5ea495214b5da17a17ab516a50aa5da16a8d1daa97acbc325ea324b976a8ea22925ebb4f50ed588459c57a26682a6cb47a846b35da2644eb4454932ed58868a35675344d89d498b525cc72f5ec96860e659d175314a4cd04293410c6284853d52d43d4d92a319a528d1292cd7683a9ea42d25927b1ea5e9723246889392af4da2f4f54c8bd24c4257b4321353a4cbdfb0f))
(k 8 13 0x11957a648c8a341d35464fda9a7c66a327eaac24c90a65fb2f10d3f8c957886a2ad10a58ac957e1825fc542757e990c925cbf86a2ad14f85ebf43462a92c6412e935e8a568c3c5e8bd579a2c9979191fb0f1fa64852bf57a66cbd56f909a3f52a08524ca17eb34bd389721fa9d232cd0a12149a3892147692a95f82d66b0d0cd8ebf5194f8a112d8a89ac559ac9137286b98aa1ab525a92c6442915425194e84d91b1542519669192848aa12715aafc142b954a324b4cd4d5194f84690acd27442a0ea95faae8e0cd2e5fa9319a5ec646687a92725638f510a7aa1c9387a341fab9498fd24b195e9522531526f190f6525270f66a842153243885122428fd26063ae527150937ec3d1966b244b90d425159b85e994c72e61e524bd1425ecdc4e98f0f3d9154649d435371fab94fad65eed))
(br 127
(br 118
(br 99
(k 7 12 0x54d046690a499eb1917232505a48ab11da4b250a274cd2e526fd2328287524caa9aabf416930917226cfd1eeb6484cd1367e952469dc152b12364a8286b7ea169209d68a6c9289d34672496a28d1625595146aa5ea424849348c91a54b547e9520e29d4251acd0a92134946ae5270f1214c8ab669aa43d623346aaa4469214ab2450e1eb1a48cd242c92a464a44a1952b1928469fa54c3d732d)
(k 8 12 0x266bd04bc9632157414dc8b97a25d572d17a2d5573f84b34284ab668a12ad5225ebd4b52e23a92b248eae546335254748eb248e8a12f6121fd6f370a38ed0421592548b0aa22e547175acb666fd14510a48c95922857224a52ae55217a9517a0bd94bf5514c8f75b0fe4cc7f968a950ae56a14149846d250b254642556e5491949c84998b7359433547aaa4a19aa852a943354ab21cfc2c28d4654650561a19615bcb45b840c96868ca745b941558a1aae9217cb71fc974997a2f4ab50c259b0f))
(k 8 14 0x25cf10f1458f14652ecd02dcc24baf58246421bf4b766c3c2e49566b1c2d45ea5dfa295e2638a119aab24c66af41858266ade1e43c7abc44b612234a987837c5c7aa6487a4de2d50bf6684259a9306898325468e24b878b52fc7cc3c515f28ea5dfabd0f992a3a3c5360476872584b3492892a3af568bc51a109a1a0ecd5483d51ad12f5faab0ab2fdfa1325e9aabf2ae120a97e97ac10bd929254b4b22f4d584b361eb799a7450e5a051d461a7aa35194e8d524a999a2f55490517b2524a86892d0deb3360886a5a43d7b3324a4a883a565a17e96cd5195689e9a28d4660a13abf25d1925aa96ab1e120f6a1c94445ea28ca18e91d92ccc50e0a6a8c17ac3c4a44cd7d1a255055687b15a25a6f46d243d9521bd1d268a18f65546c94475520df2d46a55ea12db5a7ea96ab1de2b1))
(br 135
(br 118
(br 102
(k 8 11 0x1fa26c8610c639ac9b9025c9fe7687252215096a91950c33bf450dab09438102a133a12fd3dc5c2e6868c8d511ac7275ea1fc5099dfa2a4633f42e48150c5e1293033d8c2d693097e9070ee5b1f21f293a1a3210c9310a3e5226b7e99e760cefd0204cef949d0e2e13a7709d3ba0ec712683a5c1fa93a09aa0629c9adf267afaac236662529d498c9234fe4cc33a4c6491a7fae8a5224888b61fd9295152688b984a344268290a74d6b7)
(k 8 12 0xc92e4205925cc5c688184f6a15cadc4e9562ada21f2a10a18ba768d5caa48c91a7e9521517a8b142a3464cbcf64444d9094688d54bd48890a324a89a28d7ac5c4d84890a6b46952325fb3b4395f162854b41fa839ad0b3b0b142952488d51aaa984c443244eb45362b4b113ad146842ac44ab5483a3552f55591923484a3207b50e2f0946ac43684d4288d48871515fac91aa4654312b0713b446aad55592f41d1aa909d4251a235fa54ae526c70ca50d8e1fc6b5c9aa1eac735454aa27ed6c7aa1254aa27e884c44f5c19ac7e8d67b97828516848431aea32f173430a34696342458cd751979aa871926a98c7e86a972a331cd6222bd2e4fe7b8b8fd1c4a1a0f413555b0b9354ce31cf6839ac4688d5cccd56b5))
(k 8 16 0x2dcd512633556117262bd3cb345cbf56ef922e1fb175e9aa3e4d51f26ad7d1917afd5587ca0ac105ec5df2cd5b82de0ac1334465aaf103094220582cd5e82f65e973c60a0c2c10a55962ecd7cbf527290b522e5a9a2fd04e9731734582b78283daad051e23c4b54683f5263f9ecd12d60b3b16e16e7f24dfa1467f24de31707b2ad6a3f5a212af50e2fd8b8fd4946098e3f55f1749cbd92324ab2dc6693a5c9573310d102af648af2757224c2e5268d0269728d286927aa7486b25822051109d4dadc4da6e5cb244eaad9b1714a55844b356ed17c82de0a78d6c529174ed11549c41f2789ee2e41cf15596e9d26692a4dab151ea0ab54bd5aa24c8bc9e0a04ac34f58bbe42756e4dd25455290f54eadcdf05609110c149863a4d3255c145191111549828a96ac5de2b1))
(k 8 13 0xbf1e2d53e43245a927057e8c913ad578ca43550545de2b10b53460a15e5aca40fe57c5d1af12761fc8d8bb1d9222c97334b52bc55926c76ac549687f648a15f86497e9308d5faad8e25e4fad46a98ebf848b72ac9f97f3325c4f8735fa8c6496f2fd5632526c77ebb43c5aa7c88289764bf48289d6abc6525885ac142d652294b57891763b244b8bf4e96a2fd9a24d5e17eab2be97a4d8ed58a87f28a559aabf0c91629dafd262fd56c71566685fc5c6aa1c9f2ad6b090bf4592e1fcbf27d4624d8efd769c420afd1926abc65220a0fec78bbc562058b1e2e5ac1428c57cdec78b88b9fd6ac98a92d0fec912f3792655b1c2ac9f5ac2424d8efd76a544e8126c15ba2e5ac14d522e5ab262a4142651782bc562296c90fe4fcb4648c949b1c31e5a27c7f5ac24998fe4984b94663c54b5648952d463c5e5a28cc782bf5dab9))))))
(br 85
(br 141
(br 123
(br 118
(br 145
(k 6 10 0x12d5a92d284f566a7d212323fccd9a9532c483a7d52bd12d83a2226ca9878b52f4a94645897a25a835a99a54cd5fec706396a54cf431d53378886488510a916ab1cb51aa5caa4bd4961eef)
(k 8 14 0x10d1358aa7cff10754921434ef6499a3f51541c2a4fd83abd0f3bd470a944bfd8e8310f5285a85cd05530d09b878a94a906c78385e9730d0a95c9415ea941530d57c1e8e335212a4bd17a9a952c77fccc1df3926283a15623bdaa8a907455522a4ef5c86393f0745451d0719096d1d3e20e854558efd64a8c3d438af5520b55ec3511778af1dec928abd7e825afd445de0771c5aaa9222b586ae43366a428b91fa31bbd5ec9152779fa3bcfd57a66bd4b8b53342556aef0852bd6a66972fd9883bd6a1dd1154ae454838c84ef3f454c3d1931af54a31d0d1921c56a5559b350354e3415c8a0b1e3aa90accd59247c64abd8e159a09c4a0ca57afd085638fd335395e85499a2755ec741c660f53))
(br 106
(k 8 14 0x2550d22225e5fd2646c709788a46bd088b361a12e83ccc27d6b235e94720f334443351529d214f89d4857f2363a6c4494a26741484b1282892961a8a88943d1517441d155c9075e899a258e6f2963a18e890a522531a98b918e89296666f0895ea2c5c88921aa541ad6222d51516a445256389ead6429f27a2d6430f91aa45496a4ccc92d4cd4b8cd528a513e4cd16318b52665aaa512334a922d4b5b14166822683535acc6223c454d04b54ce0e2d4a38a89bb1cbf16a9f0a9a096a3357f0791cd425d924451513d528b544b25065182a57b1d4444b62243d7a2229518d9208931c456a970b56482a58f2d25ab588cc40af8ebc49d648448ee54c456aa5a984e91527441a158ea714618428912856389ec3d53410ee5ec944de2a40676969151e24bc844de7aa98884bc45015ead646ef)
(br 127
(k 7 13 0x2156264952f53f45487ea14a941ad58e23a9accd7a8911d485fa3f5923f5356685a8809732d5490fadccd7a971726687eb264212b8eae5525ea94274cd5e85464abd5485aaf51907aa7ab55eaa6422d452525548a946458c956abd1252d57a4948cad53e141544c32563b366b23)
(k 8 13 0x5047ac3ea63d47ad4e66a928a7a854d4e66b5152668cd19b0f13554c84b5a98a90c6564f554962b51162d5353d4c6486a75b99a5c5499a3bd3556d6a136b52a6cd1129ba0254eb6a999a943be5a2431d101969eb33549490d630ccc8ca9d9a3351925a7aaa4ef5ac8c29546434bd17abf19af5888f5474cd2f64620e8aabca999a578cd1f4ada63534f878c34bd3347d8fc44335154fc8cc619ac70cd6397b238c88525ca52a651a7c41d01a08a599af420e0e20e8545546c77e897294bd12d4ba6229506b507e94aaf10ac71124b94a9da9c744e89d5e8a592f2d5ac8ddec9))))
(br 127
(br 99
(br 145
(k 7 10 0x16a92af410d7ab119a26cef24aa95ec04106b15ebb423a9d0634297aed4d85e90a1c48d66bb66a2f51d0435ea745eac44297aed54ccc5e9224e96a1de9d2f45ead6722f4c22d4378a62427931af52e2b490ad44baf47696a26c1ba257a83428388919ecd459ca12f67b192869ea32688d141a359aa7)
(br 153
(k 7 11 0xb12b4b505aac5eaa911d4d9110c629af44e9da58bd61e14ecd10aeda08ed17aa720238a74b113a569625e8b15a9533196a5c4696227476a345653554ac65a13a5a8715490aeda0c1c7a92d5e8b1768ed3d425cc6b546864bd41ac534e86342af44b4bd3b4a60e29731ad5362444b57a8510796ad66a2c5113b47ac74215db411015e9da0c6715acb55289)
(k 8 12 0x1011414e8d1589490c27119a76c060f1f0bd4467e1da8ecb5110694baf662a720e096c7512bd336022828fc1c3c8c94896a25a9f5051d42952897689c92ead12ebd12d2f52eb505ecf5112352ecd5398c5a9da4289ea9ced4059aa189d3f43b891275ea3250aed07ad2c855394b8fad4222b553d0e622c476962bd0a9215da6b2825153b1db41aea6a26aed141aea749aac6871f838fd1eaed1ea9d05d1c53a1c4f2bd0f5538ef3f5218f8774b4f504338af67214b8fbf45063eed30ad41632d3f56a47c299012333d23a9d7a232bd232a1b24b176a147a97a1dcf576858c5cb523e358c6ed42aa512830ef1fac9046ca60ecd4ea0211f7ea54ef10a21632106857eb2411b1f83b35da4944e89fa15da7106b1db1f9ca34ef1073e9074287d20eed7aaa562a3)))
(br 102
(k 7 11 0x8e8d641c975ea3496a22a092350e3a2f4d6a911d5e9072948394ad112ebd46890a7cd12f6323d50729452af5529d13e54830a7c3b9eaa94192a1214fc644fbf5923f4839431712e12a4fcb60e91cd44b60ea95c8fd25d7aed0a1446862668b222d10c69faf52e26a7ea868ca2c8fa22d11fa22e32bd528d112a4291a19d4a11a634baf646a7)
(k 8 14 0x99af442498a5b335ea745ebb41de5495a52d942565a9f5c8ed2248b0857693a9f64a8c3f4b12a44754ad14e9051dea72c57214e953443d5a2254d14ea6c2763aef1a23bcd153853a3e8b10a9f23e4967aef3453afd64bc45483bc9f3092e41d532d47dda1fb2127c4bbbd4e464a0834a9c7892f1f90bf4172ed29dfa9f1da13af14da548f91f3f5e2ef6484153546a7af112e6490782bf414af112efd8f92b45c46a95ea9d105234a54cc3f5928294a18d1af18fa2211778a34fd7aa9c1f48d82888ccdeab16888094e58d0ca509a9de43588672147325d4f2341c459310a70914f0f22d1214e690695399d4a8309fac64a2632d7e839a6ca90ee45a2442952a50fd3491a1dd629787ccd7ab5)))
(br 119
(br 118
(k 8 13 0x12a612a66b04ec3ea6bd2229d8af44517ad92e405114854a444bd918a9abc163a0a2273a992ebd84ad412da9a76b525aa32a6af5c82a67344abc97648a99cca925c4292e1ad4a20c50531a99cd12af5ebf4274b51aa852a46a95289262fd418429534116b11042cc56a5493abd08525d6a2157a54cb43250a0c242952570a0a14c75b44852d3a21512bd0bd47cc21150ab59891d4bbf44c62211495274b55784ea24975ec26a6214a91aa54c4454af40852bad4a9968a75ec0646c7)
(k 8 12 0x2960212eb147c91c0622b50b529602fd16225b234254e2a4b580b1c4445ec8e02788a7146adac51509125d6a0c258a1442a454e2c62b23083978b54562223aa1037a256abd10a2156a4e95c2f48342844af56a2f4a14ea9e470163b5454e5a13139c062e2f44bc064603aa5d4f2317a25e9d6a9115a88511d96a744292eb591c058e23e48e7ad54741f5235a8b58fc3448d1d4e91d5282465b9da3e9d2bdaa48d6b0178878a7425c894294b0116a578af52c5dfac9))
(br 131
(br 118
(br 99
(k 8 12 0x1fa54ced5e51887a142a53ebd21ef5152449193f43553a7aaa5064aabea66b17a19335578af20e5a4a4c91fac086354d04649294d4e20c966ca53541af44e60a1533987bd6a63453523aa908318d3e87a1426ca9878712a53ebd91d6c0e33b15323a7891af41dd0d4d9523344d906858ccec1535186bd61e1534109d41c653b45d5f33141466661527128654a554628657419052744166a20e32b512f09262274989c57a4c56a4c5a227a9a93542d6592fd12987848a0c718cb3442682282b5354418e3358caa6a71f)
(k 8 12 0x282a921e8caf44f89f4a9522bc57a7c2755ed16484b54180a149a89a94a7126a83a0aa57afd12a13efd09f5065a28684d063ea95c90109b4a8fd25a42682a98093150445c3ce33321f230a92a7412c61e2c461578a913e7145a0d7ab511e8fa1e2e4fd15e4652d51850c66a655c7aa8c9791cd53e22a8ea333b25a8ecac9692d47d6a1192d9855f355492d13196931122548e3517aad4509ea23d2a3d53ec9102a5854cce5aaf8b89dc752912a54cb519688fd4d42be86919ec2030f4d89cc0552262c99a87126ac97e85a99cc92749a916718cd4c466a62bd0691a7d7acd))
(br 130
(k 7 11 0x4345894380af4a1962d102d4a38ba549aa7d922c57228cbf2d49aa35a2f108ba7d922d45ac7da25e84fb2441af53afd2728a8545aa648c95ad4e3e3f47eb25469194f2fc8b90a5a8a38acd42d5062d539a9a4719588bd274b513a5ac8e02c7)
(k 8 13 0xcd3f40dec75f8a094d5f33099aa58eb1054c8d9a4a4a0ccdfb011159a99a27463c05fa13ef10bd80b342d56233602c79191515e4059a4550163a6c638c72d5633509f5793b2fc6897a409158eabc9f4e8af13a4288557a049f16a42af602fd8bb24589154058e668c74555209d4589d27d9211a8ca75a2f1136232bd4eb344662a192836685e9414663e9723280b36a6c7948b52b6c70b50d64eb34af31d3654d4c5f89d6696a16a732c55e63d0c13545b34648b19ab1d7e14184a2a96952b111a505529d57cce2e3c45e93ecd0bf99b1c7891910a71266a963ac45a99a5e89b63c0646d5)))
(br 118
(k 8 15 0x16a66d4d19042c458e4456a66884b343459aa78bd0c335024a8b53358e688ada3f535ebf4688add04548d1405faaf5e87aa5428a7145e867e8571cd52485112c4548a1a9ce657d4eb6bd5a89cc2471464255462865741a02a915e6897a1a31f2f4c24050a5051d54bf44050a4251da185ec040ae8318c6f7ac75522a4857e890d0c5ebf40a39ec85ea96aa62f5b63a24638b53348eb1d3616b1f2f4af0e280c451d54a3215e5caa4c715ed1266bd7ea5c224a95e8a928650666404539e41d602a911e429c6a6bd5a854d174daf4484bda98af8baa48b929057a9d057afd66a94243434a8539514066658a6d7a266bd1214a89b5e9a2136bd3454f436688314e2f6b6266bd80a6c4da1343638bd04baf60215deab51112bb1d5323)
(k 8 13 0x2d4cd2a4a719a2c5533316a66891ad491b351a13a2250ac711210e4652ad4a1a464cd4acd4d84ce82a554c0420602287594a494c051216a0a6a94ed05290a941a670152bf454854d4d6a12eb53354e12eb512ea958814e4bd4e5acd80c442448cad4cd53891ad5624743d5a2475514aa6de233410abd6384b646c7123a8af56a45d9a9b808d117b291ea404a7266bd52c5dfac90b12749c90a8925d8e48ca76685e98e52a469d08963ac55229c64a5423e8d253194e94ed12a5e22f4868b53357a8d80b5478852af4d15a8bd808b531c2b6b55ec4414eb568a942f56a12dadac4a763c8c8f9e222291af458b456b434682559268bc422438a22a714a0e71718d130112e29e46b15e844a4648d2eb111252a464ba9da2b512e4044052ea791b1d362f44f52da9b4463884c7d7a9d29dfb05))))))
(br 123
(br 94
(br 84
(k 8 15 0x4050f41e5af925a90a1e4860ed5077b561f1d11196a6a2963a7d080a7b358ea224850f445aa2e50117280a6e8caab1d11e9b8a580875215733d7c89ac05212431d14a7ac444753d466caf93e8aacb4388a6406ab1d4d45c912d530ccc546221f28ebfc7c8c311998f9638ef1512c5fe6aa5e1f25125638f990892a5a3358e9093d49666f93d6223bc7aac42e67a77be61e1732d4d4f583bb4b2a4a7a9aa2787f9d5253d4ee3566a1bd1f26a6a9ea8fa9935355259f96526f35354a4bd642354929448904ecfd2b929aa97879353552563c244794a1d52e0f5889c5014481ad1e5125c9ba024b5de892988507aa7e227d0e2809de6aa2484a0225ef588a3c86b5)
(k 8 14 0x24a9aa6c8d154849258c9de790ef808ef88a0e4744d8309631d77c3c76c1c3e53677c067229ced4d51990a144054e0f980a1e53928f54961212e4967e405256394c2861e3b4f9839251f32d8088ec05073b6421dcc7285211aa92cfe136d4d82c64a53d152114e92c263218f250a69292d76c3dde9d22225e664464a41cf549492cfc6a97e7ad26120c79ea4b1112b92c26a21f2524f9889116a9011da92c458e712053641d099a823c929f452a8aa73cc444e94ea114e928ea4e93331dda718cb344d8354e29b21835602444e29b4d438c64c61aa96c0452a5a10e8b117782c61280a6c809fe8d0e319044b5602efa58ef18c909a4808f588a343be2226c20bbd3580b5448632445dec90f53fd1a25307063a4a564967f0926b01293114d9258c8112d5a2c45deb14b9193244b6022929b888a68f6ed8c9c59ab5))
(br 99
(br 106
(k 8 13 0x19b114542d5e26685697e7b848ad1227b8a866c260f491e23c61206139c1d9a950a796841c1d9a29ced8abe44a851a49157c888be427692455f31f2788a8b588a144ca4aa14f842a6492a8415e0e3e4ce9d5fa6c23b1f7896a08da0a662356af1122388951c4c2cd83841cc69fbc4cd8488d2d4122b176a125511aad8acd4928c226dda4f5250ee4dbb5f24dd12244cd16144bb4419363bc962a06f47d129312a449de124f5312564c4ee5113d2aa62898783892a731da849dc254e6424ef2f0e6418ce5b4953bc3c4b53d4c6be879bc268733893141a7e0ea907cc7d2d29892d7d46274f14842767224a9578c7c42cb4f64954d4f49d4760216a851494f54e5aa4af12d69296a76aa6222747b0852989d3ddac489012c4a14e88d24553250ee41a4a1bc77b5ad4224ee274913d8b151bb62aef)
(br 118
(k 8 13 0x4548522242a9c55535848812462a8d14e9b0859088ea04918a91588bbc254c244446cb493488bf1dd193bd3a464518ee49a344992224c3e9dd46ef8a831c548393596907a88ad0e6bf8aa34a8a2b1914692a220fa7b0eea38abbd0ab110a17e552462a4548aaa27ca1632214772729325a0fb214b50a7b77b248c9191368c9df11233074289b0e258c2442a22918aad42d883a0d0a43cff2fd260bf27e0e3dd248a833d7e222160ef94d9091231523f079a87ca4c455f31f10a7cc4632cd126888774088922a4dc71888a21c48abbd1253b5892c643bc241125fcdebe2c69226eb18ec544d91247d2b11ab8890e2850ee7d5193526a8509f41ad48ea3e87a560ea9)
(k 7 14 0x9510aa710a5494b2a65ab523a47430c955229c618c92b14f1946829d0a8d3db348c8a3296a494dde2744853953a14245de2453646c555a26a710ca222a929a321bc9d839353e83890e27a153656ccc26536555528ca6b4111a21e88cc5368c888a6d5aa766be429cef5685fccd4129d1526653c659a4544d4a766c64a5bbd6ac9)))
(br 100
(k 7 12 0x9f4c9daa32d4cd07c93f397689f0fad578823cbf23e9176be42149176a7d9a25a9f5ac1c18c9512238a7c5fb35da18c42a7a3b8e29f5ac547693a5448ad647d5a99a0a78aa741da47d4e6348b35f319053c444ac3daa1aaa70f629bb53a4b496c0408f42c867a2549796c456aef)
(br 102
(k 7 10 0x354ff1ff350b5455096a8ed4d8ed8c89112d76909455aab59aa7c8e852cd57e4acf55a8a11429fccc95c3c508474cf7b95ae410719889eab576888cf50710f76a132b222b56aaa4244d249888d144b5530fa08499e49927488aa5da25c850ed8389588848bb62b5112d8783791e939988aa4c83a7b1176aa572f9)
(k 8 12 0xf91157cb544549b0ed8ac65f29d1ea2347d13a773d439883cd66687a15daa90955a888a2a4b532d525a4b62229aa2c7c3b8ea568f3498abb425e22049358ee3ad262a2221c47711b11a4c55dab5778506431d22af92424742892f2d8790721e5352d839be664ad114564a485074544867a96c456a1d441e5a8ec8496a3b2b84b544752d87875286125862a23e7714abf888b0c544991550c248a89322aa184d46560eb3d12a3a87538cb488ac24dea3157c851cb41d4a696c442988fa8cef1577bb552b9)))))
(br 99
(br 119
(br 138
(k 8 11 0x4283eab54eb127e968911a53a58ad43e92624e5ad10a12c4d127e48a9d5a126b1494a714228e5a49b453af90aa8684328cb521e86ac4fa25c4454e5aa249156848ad45a9a28916a68ac4428ad88942a79f850a9c88922b512249912d19685a94f490a72d69301146f94eb54428b149855246222143e6ca24545b0c7c48a8a8ec467e9684168e771024887c94c7b589a31f1a32d1435894368a4c968d52c4d18f8d149a8d3aed)
(br 120
(k 7 11 0x1010798f896c7dfe0f2a786ab42764be3f0d6490d88ad449896a7f2f1a22a2611e43ccb485569ed4e0fb5107d3dcfd63051a24b53f10a7b538568fb510953dcfd6229c49ca42b53f1e52a27f1d5487b13f8ea25a31f8787d2d4a4a9a9ea3b3f0fa8e9e602d5)
(k 8 14 0x15b24c215f22f4a62f4851027c9926a9315e9a29d3da9c2b496b552220a4b5f26a94c29d7a969eca34eca468905053539a2d54886ace42f4d553cb50a1a2d554856c1415cf6a70f6588a59ed926ac94d14e8d513a58c156b1f04b4f658a760a12653cb4a90f61ee4a9d5e8852f48fa75aa4142757ad55ac04589922f4f2254d524c850d58f8c949844a14ad88d152251410d494a293a89548eaa2a28ae54451d1526795489c94d435a85b6929dd441274947ca617b4b214f621547452863e545474a62f46aa031f3d88ec7d47394e864a449d2d5391f28523e49aa46897a3250a4e9227b1a2a396bb413d7f9f288a9d5a5a886a9c5094e4e96b016a8851dc68952934051110f29d0a356227b1a2444936aa8ddb21)))
(br 135
(br 84
(k 8 13 0x274932c42c50799a3e11449612b180af447caaa8b335e91f4b44563e9d1324da4d9af90f18a92d2c49d9993324b154989fc744cbe44a888a1b514b486c2512265094991d4253b078fb5413a405123fb5885162775189d838854b4438e3110adcf496d0df24b60e552b8853544449da2a5a514b535495849157c9544268a92a2a810d52986a8fe0e09584a5b5f51a5e3e0aa20d853d0ab431450708119a717c892b34a29b20e9510220c952aa2480a5d26ed)
(br 77
(k 8 12 0x3bad47cb344baf4202c95a909202b55ea243e48a9a4669053e62aa1252bd2191d20e29b24404a683af49699a8abe666254b524a8ac044b8bd324f70519a8a8ad41515334fa0e31568be63e9d21a4553a1f29d0ce855e825a5180b244ca86f966a4c4b4855692d5a86696b010936695af16491511d1232d428918aab42b4b62b62a27a80d0d0acd7c878b242462a3c4b642ab49d90ab50f6274b534488ab65f518291d4bc9719c4bc7b9887b4bc044c50af916a84aa3055ea9c309121444263e61202893987cb247cb352615d1d2028fbe4a610aa719282a4cce1225a8b53c93a4e6131f14f513d90912e80a744252aad0f24e89d246a296b2423e714047e214aeb512e21488db4aecd8389d1f2853444e926cd2d496a428a96a5e9093e59a6895425592668772f4d109e3db353a84a0410d2a1f28553ab686ed)
(k 8 16 0x14e4eb34535e2d512d5e8c93e5076685ed35ab0113a789aa12d6a92d68a743453acd7cc542d49da286a9a29d3e9114887cc7ca724d9a3361222a66c45213fc9692d6689d8abe424d9b092a89ca429d42502ed1aa29dfe0a742cb44eb5453b344e94f157c893126671126895a47cbe41a8c20d9a84884c7e72106cd25e5a49c1dda2d44ea2af91557caf424e1a345e21a29d13aa77cb5447d06076494b5425071f1065f82a9f509508328e241a165a5e9154c52d8fd6d620fa84ac52612f2f1ed4f050a320e6610656a16b61ed4e20eb149bb6a21e3251e27ca9c1a3096a829cd196b55f31f04e9271729df31515a4e96a1565a13a2aac4ad8a822a617cc7ca724d9a52456a5456ce42d926cd84bb6868d)))
(br 127
(k 8 14 0x101119ab8f651886ed16a6683096a9b1f2a95e8ada5b1d12d9abe5da10c21aa53b33099c743b6da8cbe57a12a68aa51966a4c10b6923a6497a6186a7a9a8cd2f41ed0aed8ca9c5a88d66897a6c8d5e8bd19a8d17aa94e8b52f44997a8d16a4984699d7aa9588ad11258ad48296a589512c57a4750568a5c2c56a4957b390b15a8674957aa912a6894e255254eb363e054ac65ab506125d362c45899d52bd152cd808469621d5522559b1f0a9152b1999dc388526aa4aa34922a49512a4ba359a93162bd76c2414b46a9da247ca70559e91783d4562232b110aa7568a714e5893582c7d6a12a4ba4c6891f4f66a26b1f8c8689548c9a29746a9d9af1)
(k 8 11 0x2f44b99a99a9654b5426ca9ad926324f9232d599a746496a4cd7a24d336ac045a99a40425b1f46ac60a4f5351e468cb452c9ea6b331a32d8fa4ca58a920a2a9f4ada8a5ab10f21f4cda8c05aaf109dbda668090d52454945448cd4edec418a92f9622f53a47cbf49ccc4d667016a8b12b4448714aad43292a47d5a47d6a5ece4af93e4663e9715f27cea16a4cdaa4ac7cbea904e91a7d23e952d89f5eb35db09))))
(br 135
(br 102
(br 84
(k 7 13 0x3c8a09849996be445df31512f2ddfe425213d5aa45c266831f16f337ca74528a5888972744ba4d7a24ca0c3449c54256822555599cb5f3010f91863e2b9263d4a316c3e6821862268c7c20c7316ca38f890ad5ea571f2444715ca4caa1e53f4249d2569f84d2e5f31f0a2212b92fa4d021344b6a64692d7cbd48b86ad7e564b5f2b922214445235eab53585c9ac95a4d2eed)
(br 91
(k 7 10 0x45c94a2a51a54bd22aa084892a6399851a5532292a7c562ef90b6569157a97a07388bd47abfda21f496cc4569cc47d294a8d1222ad8a9e5f2a7192444938b8d543449937174a89122a8d294338a4c54f21ae5a957c8735ec041ed928b91522b1f3d5f21f31f3d4185f2930f63e4faa34a84ce2f311364aa057a9d)
(k 8 12 0xf92f4a71f25ea74345f3151075ec046889d29c3d6a66aa4c1eb5349a54d12a8a31f284a4c9d40bb4274b976850ddb2b4a8ed24c2a8ed24c8133ae5f229ced68825cd18fa669d0e645d0933894a027d4ba4c2bf17338ff4043e4f33d3d4d14ba9d7a8d12b0f72125d2a6884790c7b25c45d3a54d17485da22ef55386749a559213af524c0e3154092a23e99a553a22a9d2560227440aa695768ad2444986750cb69553b25f225c4b895204c2ed03899ce6931423e5a238899b44999c662408813452e9d085145308e29d7c8c94ba9d7a9b)))
(br 90
(br 94
(k 7 11 0x3b41847141861136d1106719ca748290520a834690552d36b11a27a89b14c83a589b4289b20c5b87d4d91a41d2c8582a9c1073158aa413a538a958bd46ac06622549d2c45ba2458c7c4d96ea78289d3b476880d0cb74493b1f2023485ba25aaa7779cc768898087b5390147c21d7d5158853b44b1468ed2c51f54847c04ed29c29c7dde97)
(k 8 14 0x3b4c92029b13a1127380adc20273768a9bb4539624351723f53444864b8853d47715a96c44e69b1113d54e0d29d51add92952020e695146777691f2c44b602769cd924845463e4565b0d6abbc4041cca32bc4425546469ddda1471f2c41c4ee1c622ed6aaa43c5921f52d82896bbdaa25ac916e46c144349a12f0d38b5407d50e7af182bbe3e3241dd1a24b1f77b553a1df1508d6a88d82905355df1f12a415364692d3988d4b52e6912d64a0a25d1a12d449cd6ef55392d077829ea9b025cef5182a34a907d51bbd62d1))
(k 7 11 0xa327423a7aa752a0954acef8fa8c9d6893313f8ec7c932c499a3e9d54b542dd2a12a2c5470577952b91214d8ad29453a561a14a3e95a9b6891d43486a3aa523ead056a9d2a68b55de03cc352ab751892a02539013bc348e94e9523ed1080a24a724a778692ab709ec343b87b3e94f05a48d19d83dc94d10a6978fbbd3ac9)))
(k 8 12 0x1336ab4476a669faf42c5a2274a73b4469530123e53a664ce7eb15ebfc0be3aaa5da7fa8c5aa12212bd3e6664e8a927cbd7693f1db5708d5eccc53ad48c82d57b013b49354c85fe4b5092744a8bf5485cd5d3eed1da474f9152ed12a9d998811295ba54a94984ec7c0eaa98ec044f8a124d52ed84bfd46cd1aa434d127d922a4c913ecd2665ab45fe41482ae44a46896b1f8291f8689d484b580b25de1a30525a6691f99895434cd3896ec919a474cd1c48d09d1eacd8badd2a26b1f4f91d54bfc2c4d18284eadd016abbd46f1)))))
(br 127
(br 88
(k 7 12 0xf11aa76bbc9d942225ea292f14fb247a8b54f83ebd55277b042b436b552e20e4b8fa4ebd44e825a868325d0aed388850b64e49a9351b54f2d42bb41f4a79c8a791c1496bd51a3b46a943237788ca7e8525c48cb6928831ad0a8d0899ea864fe321d444a1d2ed51124b889468893049796843a34ed8cbd552c7)
(br 100
(k 8 14 0x3f5731f16a5cbdc3f572ed1825a93a475ee262b576a541727b22c9f26e5a3ddaa26dda668c1334f709f5abb6322d48fa9466b04bf0a52d5258f8b57b9da9f7ec8488a5a7a90a1ea8d4a92d3d5e248c80afd9a41453cb4f5609113d482a3a7ab048e9eaf126653b36861ea60a9c2060eed7ec5c609aa7a9da334f53b4c1468d51eef53b438b3686274f73b4368ad6099aa78c8a73b4768f553cfc76c1c7b89753b05fac7)
(k 8 11 0x12e82a7c9192ead091c852a48c8d549de26441aa4714fad4668cd5092e3bc7b5a883a62b50cd2a56a3bc38cd52f2d4fae4548a91de717691f4045063ea93bd1219a3ddfa9f0cd809eea95f854bdc87a0afd23a475ee4151d13efd3bd3af15c90517e78c74505525abdc2fd3e4151d02dd25e2fd3d62e77a7582a50c64693e40421d42ed29dde08fc850650bb4a754854a9c84bb4285da538a791b3414b0f48d52f75c83dd3e8d101789ee9b5f8a5a468d28476a5c274276624cbdd1a27536bf1237b83d4634b942810c62d9312333f12e637aa354e4648ca5a97119428ef2376aa58ed5)))
(br 79
(k 8 14 0x304b50a5609fc63852ad5827105ac059a22a23ea908307d8acde76d188ad48a88acee22bf17e688d14043bda3115ac8deed5101a99019d87ed4c639fb3b82a46203530ff3b203235a91f07f47677152c5a22c48aa028d05295aaf3d5827f101292968ae35c551a27a96c149d90a57c54f53fd449d95e1833b214af3f8a52d4ad58cd420c9da747f8a93b80bf62e4544d4fd9d883c9cfd4cc7450d0e456524c9a21315aca45aa66a63453116a4b4ad68c5677111ea25b355a896bd51568c8deec916a25b156492e12d5aa0ab925a2e5fac91924056acd838b904ca160e2bd9b19141839ee4050766ad41fb1f4b88516a57a64335ea57ca60ec90e246a722353a5a8b912268abdfb05a989699ab525a12acd7ab262e08ba6ab12a65ac707aaa4ef5ab3496972638f5689353be2a31cef88bde46ed)
(br 139
(k 8 13 0x20c8d3d4af40b04d124e14f2351d1546b1c284a57e858c141ea91a868d1eaa958c3d8e21e5ca859a1eca51de15277a8721878a93bd4acd5abb499a523c5622d4c7336022d5da3c4459a2b531ea22fcb50f5538f576b1d1a2c4112c77abb5522d44561a14aaf10eb580b35ded51fa2f91e48cfe3d53d20a66c047abb47a8f5608f5788f563d447a912528a13d582fd8785f0fd809da8f1827f18278ac4af07acf5624f453a4acd8087aad4cd7685a983053d47abc6a20f55396a892948099ac17ec3cc6c9)
(k 7 10 0x304c70a987843d52b56690f63bb443d0d2a5ee2a59a43d8ed5052d0d193f61e3f4f720ac145476c1e1a2c4ed21e7e9828abdd8ec910f6890f638cd344286b187b1dda14ec718e11146b457ef76a9013dced21f0d2a243de216a6311abf7bb443b480d0e1e1a2bf7bb1d9233463972d5778c7058bddde3bd9a143588b154c3cef63bb4669ea3b4f763b250f23))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [107] [105, 103, 133, 121] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4
        · exact e5) h3 h15
