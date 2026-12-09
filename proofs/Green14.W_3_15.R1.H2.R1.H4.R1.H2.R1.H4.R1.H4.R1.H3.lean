import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H4.R1.H4.R1.H3`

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

def rootR116 : Nat := 0x100100000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000000ffea0000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 116 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 ≤ x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([105, 103, 107, 101, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 117
(br 97
(br 98
(br 127
(br 87
(k 7 12 0x2129092b7ed94296127e974f70a53e9fa4245363efd8ea5c2a66e2f57612b0912a4bbf43baa63aab24a8da42226aa1625286320d7a97958792247ea5c44aa63a2952948afc2f6122f642157450933cc8455812526795ec263afb0972949ea3a91908970c68b93daf8838ca45fac90ba9487ea464a20c419234d2b54a22f2564841a1442a5d7af1)
(br 75
(br 94
(k 6 9 0x7b94e8517e41a5624683a9d7617c5399c998e9e44c96222ea72ed1d4ae46fd256474859b8bb4ad350b33cc75f64ae47091215390695976f1)
(br 129
(k 5 7 0x29448992325e284a345488d296421d48d78895ac6133d11f3c8a72cdf25883cacd92fd)
(k 7 13 0x4d478891669fb17424909fac903fbee361d6131d0fd4ca123f62e2048d2644659a7e9d49e8f77eb256658a14839097d8fd4753202c9c63684bec46d097d9dc45e6e95a0d4a1fa83588596b63f6331753846c651d0ea4d5228ea931b23b0959a4c64a3a099539214654a9115284c743f556c93b8fd2444de131d1fac98b838b35092c41d4e25faa6571f)))
(br 102
(k 7 10 0x19cad23afb0a57891d7d9567f0ad2963206749a06a57887f0bb9bc0c45c773fc7d568f03ba3c8f86781a454a2949954823a773c8ce992068d55afc0f3177888e9e448a3abf11b52bc6922648d1325dc944f5f217e91132792369b191762fc33a352329818a3a3a9112aab0ee3fa8e8ea363ea7)
(k 7 10 0x9abc48f29a9ea3a41afcad0f13251e4743bc0c1ddfa995facc8188fa068d8c8464ef1f11aa69299e9fb035f89fc0d3527a0cf0346ca5e2a72127891e2068f558266065eaacf153aec494991331d5584951d4caac0ef098ebecf13f8f153852a4420ca39ddfa236778ea657ea9))))
(br 95
(br 121
(k 7 11 0x40c7893d849074263aa50ee78a124b60e53496ca606a725a1932d8f8f70c92f50b3717af18584c992489293250b2d3c60e0c242cdc494da46a951d26e42af612a310740c3ba0683a6556049606671de6f0b08d94a3b075190724b0352b3484a322664a236156779fcdd074263aa9)
(br 142
(k 7 13 0x22445c7c3bd1f579234c9e40b7994489de93158f8a34b51b9392d2bddefb0af48877132a30ef4dcee4dd46ab46d5266c2c5e94e578992f446b254647c21d9214f3940abd22272f51373288b55abd5214f1f66c1c11f459d552192ab15623e7746d525d12e47d53234c891a6457b2522fd0972bd12077548ab57a24915289da451a1e57b09)
(k 7 12 0xfd10348a94ab13210a3bc55f64b6067ea8c548a729455aa411ea557851d7a8d5199e72156992944caa442447c54fd5897a52abd0615e810cd9aa640b73b9a82be2b373c69aa514646c675393b47d03528a557ca52210647a945289eca522af0f5454da469faa364c2c4ac833e8a314d4bac44a4c94ba94da25c25e8e997e851956990838aa328f86781a959af9)))
(br 119
(br 100
(k 6 9 0x485254f51d0f18583ca3e0ebb1292b7372ae3a4951d11d48ca4ab15721252f1858914852d13947bf4839f692a5a7ebc62eaf)
(br 120
(k 6 10 0x2f4af14b1515a48cb44894a55952294bd518bd454245032d57bec15aa35e88d146bd9ac2451bf427ea72be520cd4697aa70cd48a9452842ca57aaf9a857a962b0b)
(br 85
(k 7 11 0x14a772f44685ecd41a4ee43c8cf2ad07f8b91585840ce41e52a52c24a38ba58902fd08f4094b158eabc1124acde122bc4dd2a777d8af13240cb60e7c857c545ec2616bb115a68a59ea2e2828713948c9fcde16839f614a2ecde12770fb20f4152abe3aa9)
(k 6 9 0x3350315a5d82b66e655195e1467909956cb42ec32aa42f4caa39bc2456c5f4cb159babe3a4b457947150915188aa726557ca42959a0f31512b3957a062efb))))
(br 123
(k 6 9 0x4b48d8f99babc4248499b0b9ba3453840ace36465f29712e5792f1fa969ea7f26aaf8dbec20e2b4f98acdd461f6a33f90702365a7ac6e2eb34b80ee45c566f0b097106fb8dc5d5ec9)
(br 87
(br 139
(br 100
(k 7 11 0x26e7dc749ea142151d8391b2adf72126e2ae072d01de6eb3818ab0f2428da8f2365188529a6d47cddf2085aa97c5451e4ed513b8892b6852fcde0e2148ea243c90a9329494a3640a45f71507dc6d2620d2e4f4ab25d1e23c4b9064f5497dc6d22fd20e7d89cc1cfb1769a16d56d13079692d5689324a9ca45faf1)
(k 7 13 0x2c481294f94a48e891819fa4a47ec6c7ea057a4f483588b10faa51397ea06329701e4ff352529a92996a3a9ca4c4b95e361625ecd45d17a8ea4ca53291d2b491122174f31512a4b922fd1372c896a448594ce502fb038ac4a5839f6455090fd47c7c9ca5a5ce6e4a89723eb7070814b94a4abee3a3e452c24fb41aac0fb9a9f4fd4895a20c419234d2b54a12f074dc4992f2b25aad1099ba567da0d7af1))
(br 131
(k 7 10 0xfd17abb0919a8ad529215ebc4909e27a8ad8a9217eb249baa694861244b128e3287940af65a2b656e6e650c2254f248a05f6129969fa710974091f5b0f222b3b48cdd924b4478613eac4a514aa928e8597622cbb324e24b5372a6fb10237d6c54cf2c92fa24184799792da38815da55571d)
(k 6 9 0xbd464fd40cf91f2424fd216232a5849fa778eaac204ab8a92b0ab4a52a4253b4be6e778ebec8a88f7e83b84ecef3747c5447bf5f22427e9de16c9)))
(br 83
(br 143
(k 7 10 0xf348d0910796a448eb341fa84a333912d94a462e1e445e0f2d4263a972127e9098e83e4d2ad11d3e5fa4252d30884af51d3ca544551d4b4f2995d90341cfd1f33925a234993cc7448df2206791fd32bb1f24383f9a47947ab59aab)
(k 7 11 0x247093351e8d02465a8146e9e3e5033d51e97206849fa2348f25c4c91a529fd9aab08d478a50a52351e2467f65ad8528973351a8f26a4094a7f9b8812944baf43c9ea4952d81a369ef123a4899a11f2d12d4084e49140cb51f174b896c744767e47aec1ea47cd4978ba3acd5589117a26a9726b394695a5f0974895a46a3c468de214f5479352f45dbd67f0b17a28e379228d96bcde307))
(br 71
(k 7 12 0x10b373343f56252a3a9715a22e79cdd4af123e8e84566a8fa16ad1e2f31eb1d51828e6aad15b47e5a94bcc8fc759a1ea96bcc3bc7576ab0f52155b5192e3c51d23afd1572d389214748ec5455cb52a47428cbb9dc547891d8abd40698ba3b5b518ab5dcb66ec9)
(k 6 10 0x4d54a5ebc52d12d949e24f3245889aaacb13a8f53f4adcb456e5ab16497c96992325571f2127a9262ce5a4240cb099baf4f514724d6256c3baed572d9792d12d66ca44aa86adaae3f1d))))))))
(br 102
(br 123
(br 95
(br 121
(k 5 9 0x1291290ff3785c945288327e161554de4a8fa94fe47d530d030a353e508949fd4a4955311)
(k 7 10 0x42d1246a9c42d7aa11420ff0b0ff0d5ea948d8ff539521f297529d42644cc45522367ccec428ff1152a0c9aa525394a5088c9d44666a92a648c91b297f82662a1e519554eaa723ea57ca4486a360c28d2a622494338a5a86694650b29286a0841cecbdaaa323d4bdadc6e1621a88844a149992885266334322249ca3c96168c99ca0892af6aa264758cc6dfe9f))
(br 125
(k 4 6 0x3bc5297a9ac6c59b1c5484a9067f5697711)
(br 80
(k 7 11 0x10d4647f90d42d7642c09f8ba9e4aff4690b0837fc6427e170d52d047e90b26eff9290b3ce1abd22a46829d4a9127cbb8c89f15f378f59f93e7fa9e160ce4fa725d8a58ac2ddf29079c1ca79389f47e462cc4a90aa72b44caee3311)
(k 7 9 0x13f1b14b2927e18d3e4dddef93fc5395b2d132548995155a4a54b111116394a3bd3e47c88b1d4e1dc41a4c41a94b32728891163a9c41d119498e106b314f1f7fa7e328d139529064460e46c96a3f0d4451711744632ff5388d10af90894f911225e6bd4656697))))
(br 83
(br 127
(br 120
(k 7 9 0x2a91a27ca299d4b2947429642928a527a92a365226e752863b651220ee27e4f2952d249ea3292833a44bb94c0c45d1b9a883cd433a373d9083a8d2a51433fa648d20e8da8a42d1b9ea165214c6712e4c91b4313546cf63abd)
(br 140
(k 6 9 0x42c8e88e99d4b3d08d9fca44dd3f85a7a0eabb94c0c12aab9f8ab45e7a2144292abb94c444a53d4d522568691d43ca6576282a59c8c126aa29e63b1f)
(br 95
(k 6 9 0x52a445ea222070d3a89925e3a5511f7ca4a8889e914551d63a790bd8ea22819354944f52581a44495215ea228585842bbc5ea2281a36526717a2151147e824953d526ab1b)
(k 7 10 0x94c2d4b0d11a85c949f9524688d24e2567e6f2ac745ea068f91f2f44cc0cfe123291423bc75258583c90333c9419d7a1e63f1d468a108fcd4aa9911f4c9d40ce773fa944b903338f28da0aac3f57a1e63e1f28e9e47ec0cbd559250ab2905541af40ab9e99e16495dea512a2a833c2cef52c75421425ea073d23e23f359ebf440e522448319c81ca6c62ac33af6732514226f334f57a8fc751b23))))
(br 139
(br 120
(k 6 9 0x232fd0a547c3452a6b0720eef12226a7aa342dbbe0f290f52168e3bd264754a26ea79de21479234ab4faf44fbd66b0b)
(k 7 11 0x4a52313583a46c711e3f63e4448ec7e3208fa360f1d0857ca465a971fa8397a5294b4dc8f47cef1dea58e820f2977a9522083ca52a4294b191fb234fa842949111f4a94af92224cd299a94b078c827e6a7927e3ca1c8fa46162449f27a8f0751e51e8cc7dfa1399aa467511f7ea5c9109ac1ca0bd5113ca7d1a2227ad6c469ec14a9aa22ad34a3cfeab))
(br 133
(br 120
(k 6 8 0x9aa649aaf41de3a93a945954a7a86f0df3f11a9f13246bd42367e5f88d2153ebd9ac1c24cc118285948855e89fa963a060a1653570f294af66aef)
(k 7 12 0x14a88cfc9f2360e2148d77c64295de294850859fa331f8692947e360995da3b1f9ba84338910893a899419540ed0a4899e1a0892467e6f1124692277091214b69f1379a94a5ea224ddea838dafc468fe4883c93e26e8cdd4994767f430953983b8de950959fa6a9f3c93527d23570f2469231b8f93f11d9fcdc5289fc7e6a12b3f88c660eab))
(k 7 14 0x4564e7783ac663efd26a9497a15246a866e3bc8d968752944a94a4fd0d3ac7e33070912b5562b49ea52858c84acb45da3b1926a22b433f9fa1d4569234a5764fa3a952c68ea9632ab8f9237788a87f8fa6421b1f40d1b3a886a371f3be2a9120647e32a55fbe43e64e4d52314a4ac64f58f846d0d271355d8c751442c363e94c660f11))))
(br 93
(br 119
(k 6 9 0xf924cff0c718f157c89923c938e837c7546fb07da64ff8e91d28c5ea7e16f117a26f25949158589908133a7c85885cdcfb409dc2a97a6f26e7f9fa7d8831f68f4cb1e3aa1)
(k 7 10 0x96cd40e28196c7c102778fbcc9a92f96a33110f19a82052aab0fd40a863a466228f12e25556254851294acd44ac463242de29f0f24193741d564a511475193f5421f6950c6266327ea852e23c284850998f90a958cc1d3eff1e2083c4506990fb7f91988a5556444ff3c47c8834c87f4a893be441c451efb0f98a8699a888a0d32444fd4aaad5a4a4264ab1d25b11094bfd33190818ebf542c7))
(br 133
(br 95
(br 68
(k 6 11 0x9aa4aff20e8b1de495fe855ea7c8f91aa924a8a87721c4ca2e3a475151328ec94cea10f33b8774885727c3c65e77428bd40cce3cc4dd7a673fa944de764dd258f89bbce06a3)
(k 7 9 0x1274dd023c532a309986aa44bece24419cee99a3834a448d2064747abccee9908e99d1abd9baac3c68e3c64e0bd8e9e73f9b8475e3471e3271297991d4a57b3733a941c49b99c338ee9908d9b93538a455624420cef42af53e09a9bc7d0311b4de6af5549372ac3c4e2778779b9fc42a7c42a0d4a75))
(k 7 10 0x1e20bd929fd56236abc648dbc5fe284ab8f84aaac8317a15a528855e9d506f183a7c4a50e474a3294ad09320d4b2909320d4a5693eff8c833a4c3ba4aff22a8e91d0ef1519d273750842a3a9f26aa32b42326f3b84d23294d55060fe8ca6e778ea95e2ef))
(br 138
(k 7 10 0xab11d7dc1c445421f288906fb5691d445522cd1f0f9488834cbed56c724e549f614b277c8fb13247d4af915252c44febf1f608150afc15a798f84cab65a4e545508794b526fb8e8a525a26e654989352bec52afdf2ef)
(k 7 12 0x3e4f11e2b331c2348325c41cdd4a13d4dc8ba372546bc44f8ea4dd2241c6566ff0a111646493aaef133a95fe11a6728606ef09f0a9294ee977f8776385494aff1fa7fa844b63a4b55afb7784fbfc54a5c838a2a1a8ecdd257f88ebfddea11357f9f23fcc73be3afb20e7f9f20e2ff8e854bcc45bfc295e7039b87f14b0314a5493eff92afd131f))))))
(br 94
(br 120
(br 93
(k 5 8 0x4d6530b1077e90720c4ca9e6aff1320ca24ceaa12044c9424bd3e53bfc3a8999ac2e3aef)
(br 83
(k 6 10 0x10a529ea9ac5c9086746dfa1d63aff135475fe77b04799ff3d07794646cd60e15f0713f1b1831d7fca42fd0a474bf7a91d4d4f51263bd063fa942529f2d9064f61a8560881264a517e41a155f0b)
(k 7 9 0x304af7dc5c3892e2373557bfc9389cabc608e29f9ac1c8e91d57bbc10a933fc4a5821eb353ac1d3e2ae83a7c4fa8c84c75de23b3749d7e2fc4c9291063bc754b37139948a58ebbc8b91d20e6e16d370f530a0e0e4a51d77a4d5f0b)))
(br 96
(k 7 11 0x77a7c1271f2ec8fc8d3e23e495fe0e71f23a92bfe6f0b2368685da3a957fbf54e4b43de2e859ff2577a8406138c1d3e425de1feb309f3a8c30709f20e4aef8584fc1c42e4aef5d892bbc77a0e9f0ea2470b24aef50a1c3f9250e63fbd6162172577a254eab13e3fc11b1d93ca4af498ff2bcef5d9eefb)
(br 126
(k 7 11 0x1f69f29c5088eaaddeb10ab5fc2c7c8ef919f627d7ef70855f8f77dabc1d54245c81a46ff12d8ec7d4e1ea3a9665f24645e7247cf51d63aa720e7da548b9fe8358850afc8b83aafdff390fb3b8ff598ff5f92a9f7ba5c8f9078ea467f91d1ef2314eff5082852d53c7c1865b070958fbbd56081a3bbdf6bb)
(br 132
(br 119
(k 6 8 0x798fc74bf10b44962ab17e7d9568ba1612658cde3aa311d9b92512a50c7444a232d5585092f7bc441dc67a38950ce899bc75f6bb)
(k 7 11 0x23abf1f61374aabc9f55842a7c977faec7d8f34dcff5fbdc166f37b93729d564749b9eef35f9fc2fc8526e9287542acdee20e9525e7facc2f9359bafd6212a47e4b1d24a5fbcc8e9e70d2ac4d442c966e91bfd4e13f1f2fc4763e23e552161aa726e86bdd468d14e0ff28576a72be6e294184859ba8d7f0b))
(br 66
(k 7 11 0x7f8a58588d14f350c646bfc5194b0b86afc3fd4e47c3895af71febb7d83a8ff4f9e6f71e615f357fa9c1eea3c96367f92529e1b0b5fc840a786c7c3f88fbcd4f172221e6b317679a9e1af7017d7711318b11e6a746c1d2e2ec5da7c94a86af09f0bebb0e34388bddf620c9f26a88946f35f8f917627cbb94c45df2d)
(k 7 10 0xf940d0708fa55f23ce061571d83a9c46cad12ef388bdc2ca77a0477aae0e3dd07102ef081d1d0777aae22bb07dc450b7b97e41c4d479a5e22f717f0b8d883a9c8884a8c73583aec5fa0f0b5585fbdc474aaa70569566aaf24612b357daedfe2fc5f95e4bc6c3edee5f9cc25d4e5da1692bfcdb21))))))
(br 122
(br 70
(br 99
(k 6 9 0x3c88ea22fb54c7c54bdc21254bcd1d9b89f47483bce5a45de2a70a141992325e63ce1210a832b641b243ecc31d7e89aa228ebed52b1)
(k 7 11 0xfb0fd425624fc1cbf0fd26ef18e8bf79a9c42d2d3f592f703caacbf8f8c93cc3262efd0bf79c25621e70712d79c7c424fd5584b788fd8e840cb5e7175393917e9f1fac97ba5c2169f8392302f8ff354749f8bbc54e2371d26ea70a74de1a139299d5570b5f92526a88c6c4d5115fc35eea9))
(br 82
(k 7 10 0x2c4f70c9428a778982711155f8f76491722ef71e6bf22ac94298222a2670d4754f17789fc29a2662abf26ec95789cafc17f379e92912957cde72c94288eafc8a864cde2e9481ecde3aaf7888fa9c53cdc23d4eab10d4754e4d53983bc5830b1ee2bd5622f1523b1f222f77d820d5e4fc5c27e0f0b788475e24f94703bc7533373fc2cb121a88bdd7ea9)
(br 74
(k 7 11 0x1e442d158eaa4539ee4945dc55291825391557c7616a109f23a1d48ea844baadfb1f539ef2311d838fe1378bc24588a72c43caed57079a895ac42ec30a5d631d7ecb42a47526a7ea7e3e0feaf2a62a23a475fa970fd8b8a93f63aaf1fa8888aaa4fd8eb1d6215e832229f7b88fa8f073e44d4a9838a97bc4576fb21645c475770796883c2e2ac9)
(br 66
(k 7 10 0x6492eb12227f0af5d92d3c4fe6084199317425633514e23ca717641abe6e15e2cdee83c559204ccd61b07788c91d478a64b15fc2c2bc78a9d0b4c875293150611d5ee5da859212e48c57bed07172162bc9712e41a3c9ab1e2ec958bf45f9e25883cd62bf3ee22a9)
(k 7 12 0x2bc8eaac0f13fafd463f48f2169f13ef75d85da168a9e42ed565f91d455f664bf44762a9490785bc55e9923a3dd060f1839062ee6eaf26ebf85a844197e0bb559076491d7d97f5b18e837eac4509e248c5d9eefb1117bafc5d8bf85bc53241cfb2fd62a9)))))
(br 126
(br 74
(br 125
(k 6 9 0x26b1526af7106b11de638c75881c46f57ac5450ea2b32d424af58b1e3e3bc7946c8f8b1839398babe2b1d)
(br 145
(k 7 10 0xff5d8c78acac40c997fa2e31cffa1a9c23c977f8b11423bc758e27cbb2c42ec91558972a51b351fe0c2bb24556f903ab1d1a2654227e910f2c725d571d53c7c63848956f9055984758f88fa862b1d538f97b8ab11f8eb1d62ef)
(k 7 12 0x135106b104c86155c7d4e5d863cac57c1c5798e23cc74b88392c6155c7d631d22e29c53a5e3606125d4e5dc7d56f90f72ec2ee3eb17f8ef162102610aa2e8c2b163852d2b49ceb4d4e5fe12e1524b0a647984ff55ac68b1f8e849e8a55bbc8dc7ca9bdc4c45d94e95a4f4d8fbfdf319)))
(br 66
(br 124
(k 7 9 0x7fa9c3be46499fead12345d3b63ac45987fc6523538b31ee7fa0ca2a3245e5aa758a5c5d91b5154e45d6229c8f9ee6f2048f8b329deeff8c87b89cb1e2a50632a2bbe46a1058c5cff95915123173fc93a2e25e363fc96a6b1b48bdd66142c715e58a3e3e3dcbb28ab145ddec9)
(br 100
(k 7 10 0x2ecb1236bf13e8f97ef707bc6562ef08d9fc3ec833fabe2a0af7dc6c2bdf659b1dee15f1b09aa2afb57a3c4992e2bd1f4551e15efb41d06c758c5c578af5f820cc23ac65662849eabd761df1f11f106f7508f74bc651758bfc2cd3e41d1e0b1839bca1a0e83578b11d478a657f0b)
(br 88
(k 6 9 0x18ead139b28fba38a73be46a114e478b329c8f3aa5c2be1a4d52315efb8d91911e7b95efb63a0c53841c348f5fc2c4789ca854e4b82bca750895acd2e4ad1741d96322644ca0c46cf74b9d57eff)
(k 7 10 0x10d5548d4f427c754cbdc8b9ee2ec5fbdd32ff07fa654e15553a65e20ea7fa657f0b07d863bed5a2fdfef7063c7e467888f9d5fea71e25fc2d1a4547dbdc4b91578a9c5fbfc0be7f95ea7788a723f1b3c4ff5fc2d3335))))
(br 86
(br 138
(k 6 9 0x28421d42a30833bdf735063a85de31caf13950bbdf615ec7286ef78c7429c5598eef91be48391f7b9451f641c6cf15787f52495a0e3e523474558f97c3dd4257a0d8ec9)
(br 154
(k 6 9 0x18e2a4c78fa9c8fbbc8387722e83cb54e2c4bb7789c976a70ef29d772d8faac6395e3dd061571777bec2c60e7b9395791b45c8fac58ec9)
(k 7 12 0x41c8eaec64bdc142b123e58b25fe324ef29c59532bb08750ac63b451ee5397628503258f7106c71ee63a06a7206ef91863976a114f037f841be52664864bfc5d891aac77bee3f1da291d1f214f1f8eb044760e475de7b8284ce60a3dfebb0c98f858becf18b8833bc46a9e468eb1eca75)))
(br 146
(k 5 8 0x2adfe23eab0675091b549d57f0b166142ff5fbdc2a646788c7152ff42e8224ca10ab91c7e3aa7)
(k 7 12 0x20cef24c50992f722e7f9de16677c5cff7b8bf8590d12eab3fc4750391b1d4e3dc8fc750b156508c725d6619d7e47bfc3061631cff7ba0c7b8612a562ef0f18b91f7f87fa3e9728286b1e463fcc718f1f8ea9eca750938587dd5496d0dee1632d192162c77d91e1564d5fc7c63a4eb618eb1778753c53b12e48a3b2d23a25c7f98ea991c7d4f35)))))
(br 86
(br 138
(br 119
(br 120
(k 5 8 0x15f0b2941fc939ba7a284757d89313748a9424c7f9ba8a9ea06131d)
(k 7 12 0x24caf3e448d454089346523478296174d0af858b184c7449be66e424b5a8e91be51163a8415f379a8a1588931d45d91e1dc8f2be6e2c58ea2a863a11e63cae2217657d4c3f8930f27f5189357cdc91a6e4c8bb50922c77cbec3490e1f28ecdc3ca5b173f8a1444459858e4444b51f8e9f241e22795d92d1fd0b11650c742173745cfe0d32d53be522ab))
(br 83
(k 5 8 0x41c63be48f84b4ff1707f7cc7d220f9489fd8eab0af85a3af1)
(br 99
(k 6 9 0x7d9fc93ac4195f7351424b4a1839e247caf08f2a952a17dc749b937465421067f558bb0ca9b93551d067f7dbe4549561324a9fca97dc443ed2a1f67ca151e7b8f711e4aa224ee3afb08547be4fec9)
(k 7 9 0x3245099288c9d190ee2c5424d6324dd9278c2c1fdf63c4fb548fb32478aa60e9f117222a13263e2a53e3e4fb324fef71f24449baed423e423c81194ff177d852c5c081294ff3785c75e242c4de16f707dc5e3678847902f91517d9f3179b9fd92af))))
(br 134
(br 83
(k 6 12 0x551822bc5548a94549d4588ea85146295221fe75548c72168b9ff5f22e5b12db2a6b370a98892d4262e7fa0d0a1fe910aaa92128591a3440cea40caf52bc44c91a5d834a958229522ab)
(k 7 13 0x45d0731c4460e4d63ef70b1af86090a54c5cc72228fbdc4f8932c6bf078ca84f10bb83a3eab0f33fca17b8235625f1e2559fd8e14b0b2855e10ab115646542bb10a1fe8d608a523a52abde30b47cdc3049f839fe22e2160f193c55e2843f91a855889ba4ec70af8588588c1c42a122858e57bfd761ff3713fad93515f0b4460e3ccff9bc65ee83))
(br 88
(k 5 6 0x11a50956ef1fe3ecab285debb08f7d9561cc8f9851a08330bbd42c7)
(br 133
(k 7 13 0xa711f53849aa41d46124d1b097795e0a9304834995f3911a47ceb097fc64528a913747b04eaa132450a4247c1d66eef8487f9d453c7d82ab01d51ea17f91703bc5d4b375787f982752bd4e212a513b849d5def1)
(k 7 11 0x15efb42454c1c548a95091aff25a548438eafb84bbc84a8a63909122ff9e90723e23e951d58f0912221291c7d52ff468778aa790738fa4408f3ac663ec1558753fde2a7212788fb10796aac2ae5a4c9e66a3fc81a28ff0fb3c5df470a725aef55c7cc24ad1f3bc47d8e77bec8c9df070f140bfeca9e83eca147d8e47c8f1e293285df090ab11efb8fc1c3f94e3c52649cef106c750bfceabb)))))
(br 82
(br 138
(br 119
(k 7 11 0xf90915f9f678ca47886d216f1579527d09bc2d5e2fcf11f6af368bf2ac2bc3a9069385bc5534d0f97d8488f957a057e245573d0448fe91aa4ee194329fd5e4449babd7e26f0913732956a906549a442ac659ba2eaf7d9372467d88924e6e915088b26f092849aa2e3ee560eea19babde31d)
(br 84
(k 6 9 0x475111f64bbdc2231b7d8fb41de29f15645c8b9571d7d823a779ba4a1f5071778abc1e29bcecaf9a8f740c4cabe9a277091f611355839551966eaf03babe6ef18e88da7c7ba0e22bf)
(br 87
(k 7 11 0x2fcc93c420d2240c9bbe4f75f9177d809aab7ccdc7dc5c32bdd924dc7d906a8c5de27f09f324918f91f7bc6410a8314e9122f1d50842a0c48c1e3211e6d21426b1b7ba0e1de6e915f8f711e55c1c2ad172e90a8e86523cdb3764853c1c489921dd35147178ecdde30b)
(br 75
(k 6 11 0xf716253911106c97bc9c47c5f90d4f63ef77cc64032a44c98fa06f9213115f878a9e2e47d17445ee7f)
(k 7 11 0x2acf10dac927c0da7764bdc264853f8f11928544afc2c6f1112a123ac985859bc4c9236fb1f67891b64c1d3e2067f41d1f11785a848fc6442c7f8bbc54e11986a84fb13d3fb25ee0f77c8a78e9549d99214e4793e75508f752428e76553b93781c2c9ea3e43486be49bc74ee192849f337819fd7e91)))))
(br 134
(br 83
(k 7 16 0x1e70347c799173cd039ca14232ff818a1a331d8fc24f117e272858c856d3741c5de2af11d15640e6e4a6430b508ff474f30cf29055a2e79c7d0322e8ea433b9e881bcd170ce3faaea240cbf94cdc7f91f84c8d1a2763ceb30914b9da3e81a4247672550b2c1e167f8f93cd1d8fa535d8c89fa0645d5f0b78a442167641d1757840e32915592910b190691b5061e72942c2d4222e93c2de2c1)
(br 123
(k 6 9 0x14223e972723fc7f79cdcee5993728511094c2e0e9babd07190d2a28549d4913ccfe0ea852a48c8fe9112e1dca34287f488268ee7f54bce6e234a911954c443f9528cabd06bf)
(k 7 10 0x214f1085a8428526c1478830a941ac52eff0838c860c2e6e224757885490a41a4cf14f884ac52f07047d52895588310745d069308bce50620d52b18c88314246d07370ab26a9cc5d2144c1de2af12215f4754a4e24479aa66e24a9ca14a3a4e41a6e9115e1fca32328eabe6ef112792883112770f39fa367f2be6ea9858418f384a14578f34b927444af41aa562bf)))
(br 133
(br 120
(k 6 8 0x912bd4f170af3b83babd4f4304895f579d8af9f89daae7714e42512afa1bbc3a8fe778ef2fc60a9d423bd265949dca4a724c19c7f3ba255f37)
(k 7 13 0xef2fcaf047afd5f09047a849b9ddfe8389fa36a15395e1dca12bd7e12750afc839dec9908af23ca748c579de7fc640eaa153aac29d56bf84a4424c3a926772bc3bbfe3221277112af558ab0fe2ad13112367f82e94689559dc112779ba0eaf5faa42bc1d5431f47a0e27a93a854ec1))
(br 83
(k 6 12 0xff142f11fe4662e4663f0921278abc13794a3e8d46450c85fe11b374660e02ad9652a12bde2464ef08d9ba333d2331f84a448395647d07252ff1297fc9d4212794bfde2c1)
(k 7 10 0x1073bc465fe4660e3edde91093c65fe4660e22e4fc9df6c115e779270afa5c6457bbdfef102ad5efb1162255eff54846bfc0fe39a7e4efb60847a349bc648c89d9cdf6ef07fbecab2be92a6ebf548772843b93b39bedde8984c7c3ed19578419f657c635fd1d2e088a0dfe971f6af1114b8831c48957afd52b1)))))
(k 0 0 0x0))))))))
(br 100
(br 99
(br 126
(br 123
(k 7 12 0x4989ba1d6650d072f05112659846ad5068797c6420d3e47c41cdcef49c6c4fc4c043c650689a75760838aa7423d0e4f89ca8aef49935234fb41a15620ca8a8ea8f08fc4c42bbd168711544d069f56823d769d1069f22677a4d6b2302650abf132b309942a0e32ff11e56858a3d13498ad0694f926b52bc24d6257bd457c4c4ecf54f95efb418b126443a8457a4c49bd56717)
(br 93
(k 7 12 0xab2c497a3e1331f918997f8aa48e5a851474be262263e47c551260ee4d9a4551f63f514b6464651f7fad42d22ac564e4be2624a558f89785fd966f1912f418bf9bc541de5f132ca8aa2692c7e4647c95a424963f037f8499952509310e559266132a4b1f27627caba4c563a9d)
(br 88
(br 138
(k 5 8 0x8922e155f285236475160a12a9d469a8ab45f91e47cbe41a2e2868344c41cdc557ca3a9d)
(k 7 11 0x127232462cd3b7fa143bd267fc6c214b54989f2acaf7d8750d257926b51f69ba15062156616a42a4c4dee6832cdeb171353d506127234d6264d455bec9a9f64d6262be6e4ac57cddea838b8ab0c21851af58ed1c28a5a8ea97226859192312e9184ed1606ef3d83aab423a6140e8a9d1354f512b555845d23478f93ea1442bd41a512246ef3ead5271f))
(br 138
(k 7 10 0x2cc8babc5789b069a8c5c9ba26f944ad420669155f227c2aaacb38eab42265143d956caad11397a3eab08355afe4626eab2bc5f83dcdd5e51556557c8ad276ab137aaabc8b93e5f93b4dd5e2fd3b55d263a9d)
(k 7 13 0x10aaf2ac1fe91a1c40d0e31c5d3648c1a4ee1c47b4dcbc29be556b51234383bdfe13615d1d4391d3dbbe474556903578ff25f131254d8771ed2f231253dc0d6a1df1d495131f23bd258ed0c8e925919214951d89a5c48d2fa2830d664b0355a7423b45137254e842a755e49513057234fa34bbc47c5c1dcd226b13232ef3ebe56a93)))))
(br 122
(k 7 13 0x8ea529345d5e41c899271f55855c7576912c4899661269ac5d5e25e7c87f4fc54f713ebb5089a824d6689c5e4f2d58a143ed114f88faec9791d24e3e9b5588bcb5629508bbdd6658a344f8b17984faec3cd2a44c3e8ba834fac447a4e4e27f11127174d818e2e9b15183a06445178fa4c88bdc45e5a08f4992f17a8ac51ab5)
(br 90
(br 138
(k 6 9 0x1273b2ac2744ea7df627dee1274ed14569a447c5d969234ec47c9d3a917c98c27cd215efb40c4fbdd22712468b91703dc953b2f818978931747548a75f29b)
(k 7 10 0x9d2c4bb40cf709d25ebb2c60e7bbcc47a2653caf1364a6272f8188ccce0e1e70709f4289f5dc4dee126f777c448191723d625d917465ee126f7778932ac22537178fbe49687fa069b4691f3bc0ea8ba6df281a35262267789b3bd278fbe45793699a3eff12f4d8af3fcef9987f9ee3f034e88fa74267454e9e71104dcbd1f3bd3b031193bc8f8ea9b4ebfd7725))
(br 86
(k 7 10 0x12a3bd270a199a3e21c632addeffa2a7423c6d117479074fa14c60857ca0e970be7da2caa1f28727c7cc648ba06155f29b4e847cab237b87da1c9f1f683aac5589ba3eab15e50d3a2acedf71d13e55be41a60e99850becf91f687142ab598988d35181c5cff15)
(k 7 11 0xf912f579563ee2f030875895e223030475065588c1c2863a9bbed57431237c88f20cfb41d623ec5f8872abe577270ab488aa1542aaecbf7b91f106bf8195348c9bcec5788355a444bd0e0ba871ee762fc7720d56557cc648b891a3b1f559171265f95e25415e9f2544d572f819230aeaa2a29565e49aec24e2eaf1498ea2e50d5b4951397aadf29b)))))
(br 87
(br 98
(br 127
(br 126
(k 7 10 0x25c9d214890f63183da173d4192b4de067d0c6438419bc7ba6a441dc3b91e6310248ace6e4dc7725e1fcbb9bcf42153a4b92f48bdd07191222569bd4d7650c4dcc7530c67cccd2f1d0974288ba6c5e90e55a5d12224774cc4298c166b2a2a3a8328b034e83bced17042d96328ea1d2325)
(k 7 12 0x9f8b33be3687ca4598a8a74544bab541c644883b91e632ce6e7793b2947b42d0721063778bb0927c98506106610634e922bb09159c3e431d10a489e21365d5a8ef1dc5f9dea198c5d90a18c7b4b8ee9bccc358811ed174d8bf4dcef3bc0c97a163d85dae90a18d2e4acef4dd7645de245c858f73781a0d3b25))
(br 139
(br 85
(k 7 12 0x96bc415672fd1391f5fab10d23ea943ee7a8e851c1d0396827261519071d1762a0fb2d7882e9417a8978e9e44e546557ea24419262e89b23dfa05f1dd4647bf51227a33a6c970ee31a3cfab52261dc7da0d6a20c89a24a61fc5aa0c418573ba25464cd130ee4dc0c475f685a0cba9d)
(br 73
(br 120
(k 6 8 0x697ed049d907a58fd9bc2c4b49bbf419a6f07a090711f3744e16a309bbf5664952d899158389cbf5df530bd9a83ea3f397e89bd4e2afb)
(br 156
(k 6 11 0x839f2256837eaa68f11512491214be15f81d3425e91be891a6bf47ec74ca41cf91628ca5efd47cdc8391d7c9f71b0ef25d378391d7d92d4960729)
(k 7 13 0x207213f441cfb40e4241c26ea7039680be47df65b37242fb1217d8fb2ce6f0312da98b33be7a977e8911e44a5f6851941ac9b48a049ba3c3591e165369d8ad3c3690a81894c0e5a2166d8a877a5c7da14069a8c566e652049b90a8f7ea244b90396841a3d1b10a3e93a9740dfa545291517e95a650f242cda8f1313ca762ab5)))
(br 81
(k 7 11 0x2941399bc549d3c51e26e774883591e855898c4885ea148ea465217a851fa91788850ee9112b4dd6a455ee834e9bc8aa724e65221e455397c9b43690aad4784b5ee8523a4ddf3154e8a3a3e3fd047e9a5e287)
(k 7 11 0x23c9ba746f1f28711e3f5de23e6e4b13a7883fa172f9b9dc7e9f22c49cbe50b9b88f2748777cf4474949e2874886f4ebec7ea2a9c9e23c485438870da3f57a814b83f5ee4767263097ce69a2a72d2692f7e8654e63a874889e87dce63a91087a9a16f152acc44d0227299aae56e363c4fd47a04c620453e06898812247da9bc43f4fb25a92bc62647d4f81a74de9b))))
(br 133
(br 123
(k 5 8 0x9089ba0e2b3b08551890bf5224652126f153f51e484fd15398931465719bc553a63242bd)
(br 131
(k 7 10 0x3f47ea44f123c24d15ae86f8e93b291464e8fd2424de72492a65f49af42f5e28e91d7e88f0c6519dc4989337acc2449d23cf609d2624432a4c9d37d4e2b3b1fa8a8a3448ef498f547451939a9bf51eab)
(br 155
(k 7 11 0x28cef0deb3236831224e88951878bbd2617e9d5599c7e89377840d12a35f9665713a20cb328c7b13a5198e76224a50a3318de4e5153c4f69122a4f5e29d948a32757a2d4fd1fa8aa7556770ef4989ca2b5f15d1907aa167278a2b713183d4fab53f5568f)
(k 6 8 0x50c788deb30f151926318ab18cef1f24a18c932ae724f5e2ef17a1370f0aebf8d87798cbd4e83d8ef49d7c8fcec4e8ef49af5e20a34493abf1363bc7c475254ebbd5747))))
(br 124
(k 7 11 0x46c9d3bc13747e2a11da9a6f1587a3c2ee1e47c519263dd07378aa750f3b09722a8f2897a2f52622a87a3c7ea1e20e2a89a750f2f1125289a40d2f3bc408fa57d131f7e91f1e4878fd4d63e7d5a8408c31923f2521e779fb1d23e23e77978a320c3b8f6899bc553aab)
(br 126
(k 6 9 0xa9c1cef08f439de23c9d2729383cec9d89d5e89bc1c4ea5c5dbec9cd4d2624448a048f0775da750f2f2721079c9247d58889a0f3948441e724b9e5120ef44aec24a5d3aab)
(k 7 9 0x12d1570f0a9aae1f150939b95613743ce52243d2f4dc55bbc2ee1f214e91f23e49cdc4e63e137aea253987aae2afb09d8987921e9da442eca995b51c56769d43896af4a3aa6456769114717e428aa7526146894843b84e4c289a9c5428d1290898d9c4c513538aa755707))))))
(br 126
(br 133
(br 155
(k 7 11 0x16a7ac7d170bf23c5d9de3e112f107f2256651a163623c44bc62f350bb4e8ad9a8ab112bd7ac744497a429034ec945991e1a5121ecab24d2218c9924d5a18d3b264598b1418b30ca8323d27174288bd44474c68ba0655d253b15)
(k 7 11 0x12513d788ef1f24a27a6b13d28cd644ceef18f831932852f442a2a18e4a9d5fd1c449250b537ace9e0a39abc63e2149cbc6271723645e7a46d7e4544ec868689bdc8d8ab9c84793a8590a3a23c9da741dd124eaae2a2d42f5ea5ace44eaec8ba362748f90a16820a324e3f394845e9762147d4987d44cd5e307))
(br 127
(k 7 10 0x1df254cc4e6ca2f68a92c0ca49de3c64a0f74507ba2c960623b252d4b2a4a8513792c0e669d07d45c41c656a40d1728a9e93b45d071942ac48c88ca3a9d3289990647c41cde069d9282c565496071f091b28a3d954183c8423e978b39bd967b1942aec216422d4851374298c5a90ab316a18d1742a0e32f7)
(br 139
(br 78
(k 6 10 0x8324cfab524af1099a3f2d5aa4b030f72aa4a851623ed372a89b07723c9ba4a4a23e6f77489375263b15)
(k 7 12 0x23e7a853d43ea7ab504091e939b8851514e526b5788bd11eb555a240f959947373c4fe26e78a4440be5262731d24d5a26c5191e8711e51aac5250a3c833934654886b20c9b34a4d6b1522a2149ea2a22a6324d3d42acc8abec1129ea4d0aef8d86310a9347bdc23c38aac4e556479f56a1de519071b0a3318fb27a8349a3d0ab1))
(k 7 10 0x2c4275de2760ebb1562c6c2156895e95a4953b1f10e4f92625e9bc1c9d93b8f85faae6f494ec548a84de07159782768f13778518f623d27370a34f8bd49c6c498bd97a769d022a3a524ab154e8792067d13b3ba256aab8f85acbd130488fab54b89dcb49dcd50b1b1020b39ba049da3d0a2768f5a9374f54d0ab454ec55eef9))))
(br 122
(br 133
(k 7 10 0x9eca483aac41e369b90755937949f44dd1b9e93d94a149b8f746c31cdc8d91e9bc5e7a4dd1708f8b91755cf48515f8d91724e6e949b54b150afc6d372aeba4dd174a44be6e8f22eab9e83c8fa930f64dd2655a257ab50c647d375a88947d174de3a2533d22687a6e8bc74fa264bb22e83a4d7af1)
(k 7 11 0x11d139454f194c1c4d636f70b320e363dc3fc1e5278888cd45ea6cf726b0749d1c4563a47de2083aee3a9121ef13e97a044c7d37115aaac888ab8f9ee58891214f14983ea44853c44a4f12ad5152c54fe22a7b24c499627d12655ad478af5372f13d1b62a7887ba4428d62853c66a4b42c626789f4bd1564989ea5a7d58ad53717))
(br 90
(br 138
(k 6 9 0x10e9d2ac13b1f7ca2e45dee632865584a5ee4d8b9c42adf22ae1e156f9978ad079ad906a89033eeda9d8ba6c24e6e41c49cdd1e26e8f3c67a24d5a1258ba6d13063479073722e22e839dc1d3b0b)
(k 7 10 0x1262acef8583ec6c94d15ef110b1819ee1369d0b124e53073bc89871a192f45e3221c4ea7c8da4ddef78888b91b8fa6c1672f11f177bc648f8937bbbdf32d25a26d7a0bd7cbbd2640cff1038b82eaac6f1edfe9b1fe4cdf2ef4e8ef1741fe77a9512bd266156ef0633bcdeba156efa587781a761725))
(br 94
(k 7 10 0x3e4bb0aaf72067b9fe9a93641d35496172103bd76ff08952c2e4a20e4dd137bcd50b908889f224cf977bdc83889cd449bbdef2996a149a9458e842c5d0326b07948878ef7fc75761de9b926a51462d8995d883a6e77a948549cd616f1097a2e9b09f889177cbbd0a26f0b3bca50185fe550f6499766577d163a26e8bc0c45e0621521545fe9b2064cd37545feef14a90c2e4a9d)
(br 86
(k 7 11 0x529fde30b0ef788419deffa2a748d89b4e87f3ec46d374d4ff078e87f10a40a4c9d7c8529073ed379a9fc49a6e2e3dd071177ba0e8f20e8b88ba6d1329707a9a742cdee2328383c6ca19664bd3b83a2ef1052942184854798c3ba64fe2263b91e7b20d3a22e8f04742acc31a2e8349cde1715)
(br 82
(br 138
(k 7 11 0xf122e45dee106ab7ccf43f849a3df24dc8dcf62e6d11722eab4a4839f693077839177d9fd2245d0f78c741dca383a0609b1f0ee07797c0d1744cddf225f251ee830a4cee0f1da18176769125e54676598ca742768f127298394908323cc7511ee478f72bca66e4dc47923078e84ee6e8ba3cab9e89b93751a26771123b8f74943bcdd46bf0a324c639ba3c9b888a933b8393b4a5ee8ba0d3b0b)
(k 6 9 0x3bd07858932521fe2e12644c1d570b9ca440b216642ef4ba7424dde1ff431fe28a8989926ef8f8bf1dc3bbbc518e277c7c8bc4c51ab620cb328cfe4e8ef49cde16f1))
(br 133
(k 7 11 0x18d034d8a198d7f0f0bf3189917e632acee0ab28cee2ac6333afe073714998903928839bc5c1bc83252635f8419dc47906639b9314a626f7156a48591bc8c88f2866e85ae86f03fa3337ae98c1551da482ea0ca3aeaacee44c2ae922ae267725257676834f84a632a324c17e9623e6e5f98c224be474eeaba98ada6ea324c4fa0e2f07)
(k 7 10 0x8fd1d07194559544f8ba13e83448ca106891945d48841974ab1713e55a4a2ad0626efb0a3438775587720d3f078ed0ca9a769792f4ed224dd2f1371750f3b2ac642a6a3c3d563e455c0e5e224495f22c5464992f81d3e2e9b)))))))))
(br 95
(br 78
(br 138
(br 133
(k 7 15 0x1431565325e3de86831ee286631ee6f9ba8c20c8f0991bc633c9022aa8ee228cfe50d3755d24418995193616537a8c31d24aa4f431a8d4952a144a5461ee28e6e5520f1d3182a9dc23a772a923370aa48c1d56a127a037cc4bea32629ea0dee524215465f1293193e8383c4498a5e1fca31466f0aa52aac4187f558591bc52a1546570b1459061bd461712aa63555599e6f03)
(br 85
(k 6 9 0x3e48ea47491f3250a1a1e761dc9b918f1a3c3c14c3ba0df247dfa20c20cce314ef2581cbc8fa3a0fea112f3fa3e777c8672ae518cf2381cdc4193ea9a2307)
(k 7 11 0x24e737da0f1d08f398a6419492c61e8f881a3e5328e8f98cc51fe6ef912545a66418fd2a69b81cbc26ea147dfa0a7495bc3b94950cdc26d43457c91f24a4dcbca694d7ecde0723246788a4bdd07a9820e22f729241be68a1ef238c923475fa9f)))
(br 126
(k 7 10 0x46c4f91f55c6447d3e51c7dccc3b9e31f55c742f5563dc999332ed56a110a4bc7e321374950f331455664b1f81c8c1767bc650a1d4872ac3de328e98d424951d5e8c511631cdc998c691c963e26ebb10e55ccc9b98b191495155992c7e06ff0aa3a91f40d321557a23f472665190707558bd3163a47cff156551561550a1dd77471565e82ad4607370ea524c64dd418191d5ec9e4b0b)
(br 98
(k 7 12 0x91923558bd0778ccdde70f10f948ab909531de32ff0419466f0fa63294bd0eeab90c2c137a9c3c559460ae46c666f0379cb410ebb0ce31c7c4daf415d465592d157655d9dde611f3bc8c8f8670ae831465d9de6ef381844af441c0c770c68f89b20e06bb20647ceeab7f83ba64bd0893baae17251565e9493bdf6106559dc328923caf5fe42c55bfc839febd90a5b1d)
(k 7 9 0x1defb23e49cef3bbfc7fa163fd0b88c8414737859374963ef12061ee77c44f342827e16f10fb3fe4e77d147793224e85c8512a58e877aa23ce6648cf38fc0ca8933939337791f23a91ccd36ff28e9ba4e4d893a0c49ea28952c2e4abd))))
(br 98
(br 81
(k 7 12 0x4dc8c9458abdc08fcde46fd4c91d23e47e468ebf512ab103948929ea8d2f50a2148f4a5032f45eaae4214a6d1eb1d8a89908ea64bd9b9948f081cdcaa47d12ab7e93d3f4bd78c2c5e91a1bc7b11b8c9ea81a352247c4c922428f7119a995d1b0f23e8cc1e5a43c96c1de2f3)
(k 7 11 0x26efd4cc2c40c857e936ff10796bcc454799fe3dcb320e173d368f30cf2946d214690f4ec83a1739237158ea944890a1e72d2167fbf5323cc20d5340cce45483cb4f29955aec41881598f93d842bf4a591847d034890310abd59c84f12064291d5e90358bf5fe97))
(br 94
(k 6 9 0x1292ae4208531cdc2166e572adfa3d48526aa578c2c4f92d799fe48cff7e84dd0b210aa4450b2d11b85bf546f7)
(br 82
(k 6 8 0x85bc45594678899112ab85a444a4ab1d5221230b7b851c75e2f523a48cda2247ba14264f7859b5464741ee5e559fc13f1991bdc2ae3a0679baae7a7bc2d2315)
(br 122
(k 7 11 0x7f559ee912c41570b7e9e22ac9f48aec3f49f7b8b30f79e88aa65faa38583f4f64b5153f53f2310f41e7243d0796bcc9ba528a9fb0b5d8969fa9f0f3969fa9758a14518a37e87ec8c4a54649d1b7ec2dee3f5628d)
(k 6 10 0xa33dc81ac47b962ff0b33a89ba4b1f40d470b22a2be19532a32369f7b84ccdd2d3dd7625d62142f713e2849f265eebb23e27c8f9ee978cac5fe1fe09f93d25eebb02bc6cf14ca8e1685))))))
(br 93
(br 119
(br 126
(k 6 11 0x9f07797aac5a92f4ed3b1913e558224c32d6293313b3089917a9d9dcca62a4c7da8a5163e9f0eeab4ec7441c8ca5caa26c9924a8e90aa127cce2072110650a3e81c648f8bd99c753aff)
(br 98
(k 6 10 0x12783a4e3a0ae3dc951d7f8127573bca5211269091f25476169d27a8ea5a27b0b7892d5a887be496c74484b4a432585896c1c14ea70f8e9dd3aab)
(k 7 10 0x23cab859ff3d1197c9037f89d85d558ea7785a744ed3a479f20fa8f274f94f81de1ef955cb42ae22097a9aac27ce624c54cbe9f4e8552d55711968ab2145589f859feb514544df2445fe133989de169d9284aaac1e4974a833a553ef105f3c83ca55e22545513e65a2a763abd)))
(br 123
(br 126
(k 7 11 0x1dcfb0ef3713a2049d43c7c274717d945276269f23e3ed1fa28879b85090b4528aa9bed1f10f378ca3c47848d1e8512325e8395a768a11f47c8c4793b2f8c92328a9f89be459a2641d3747c2c0b320d0aa147e32ff)
(k 7 12 0x15348cf912a54cee9f12f4395423ca2c7e47190778984887798cdd1f0b087246524791f11f3ba7c91c650b4e9071e623ef94393e3ce329d0a9bce328f96ad44f889967119390b07d4f8e7119aaf49396a2228aa1e87089ca4e29f23e4615d368fa8f85bd41fe975985ec3c2f9e685cdc798f33e50e8f518879fe85c848995379cb447cf621df285c553ac5))
(br 127
(br 126
(k 6 10 0x5aa1c4c9364652e5524a8ca462848f9b823aa2a7e4b23137038f9338399c83a3e47e0626e83a3e6323e8ea0f2b09b909214963f034b93e2328f91f8ecac42a7d1e9d)
(k 7 11 0x8f26c27c874d9744451e40d369d0f24d92a7885f2548342c9b4e823b2742e6e830854f9514bacc27e7e21e91a1d5119d6a1bc75204874ea6e4abd11f21cbd4d92e1069bc6443c851f2f53a0599e52ebd01bc97a0537034b91f47a764a48420c33a42875ea763ac5))
(br 131
(k 7 10 0x4ec744ea5a18a4a98c4e9de3aab0bd5593a1fabd156c51fa44c9362a763b2f20659847de3355e9eaf313a31462a763a18a3153b1d438fd3165e2d4fd3155613b15111456baf522a2ad8a4553b1d0ce4ebf6164645589bc665ac52525a91f96bd5e68f0ab5e8113969f652715a93a252913f455896ca522952f47ea763a2ac3ebc51d0f10bf294ec5494915559e2f51562267d7892f4ebf6169f)
(k 7 9 0xfb4650b0319dd3a92a5ab525a3ee8a4296a42d3a78af45e891a3b2742d1e2d40e34342cee795591d23f0b78bd45e91d314559e2bd3c8f326c62a042d5e68f0fa5e83b8fb195a98aab968a189b3164647626f916a62a4a3149b8ac0c255361ec8f5a89b92bcd3a97)))))
(br 123
(br 90
(k 7 10 0x444af2f05f8dc5c96bcc79896a2b2f94a1c4190a122fd4b6be4f456c5446cb448bf62e5e89112271236529f1faff23218b1714b0b8a90b45c4891743a142fa4dfa4bc97838d4e331711af39682f9071742dea8f)
(br 72
(k 6 11 0x22e85cf43fa5a4a51a4552907f94a3616f524242e2a42dea21e8746ca9a3cf396b144bd0a27c27a8d24cfe0ff494fc6c27d0a8f8b87aa3c9f85821c9faa919b2a15fefd)
(k 7 12 0x7abf456c8317b498da6e85046a158a215ea7ea3c62847a15ea314ad8a88f7ea1c215fa7a89bbf57a454f53f51f0b2424dd0a4b58af307f2155a2148d7a9450c2855e8bd28a8508d2162ef57ea7c1a4557c91b8b840a1488cd57a11b23e5b173fd8a11b23d0a3162b177a88dcbc23d0a6288246caa2931b7ac5c0aa858cbfdfa97)))
(br 127
(k 6 9 0x83c850a92bf42223ba3e4ab51fab11fa4f51d3f4854384da1422e8dccd0b42a3d6a4743f4f252636851174bc909e5fb03165474f246de24951d7eaf52ec5)
(br 131
(k 7 11 0x7f8bc544de2e79b148e841c555a629ea1bdfb0b14a474fd3d6163cd0b1e685cdd8a911fa45526629153d4fd85ad43d4bd2d6523f48da9478a363c4fead2d62a08356c54f50f578af4fd1ea44c857ea4494a36b585a7c5a8126532d2062a83f9550a7abf5623f49691b7ead43f42a935349fe2e8eab62a12624e5b2f10f3caac7ea2aa891581951968a89be260a8ca65e46cb51d38c5d8a97)
(k 7 11 0x1e296bd4fd07aa15fab1046df6915296a0ff1b3ed5a1fcad2d5fb15115569fa3f4f17a87abc57a10a78bd442bf52213d8dbd4fd5ac2c45d1d234a54896a294bd11b52a44fe10a78bd40f19ea15ea912d6161ea855888b956b51e255ab425a857aac412d7ac755623b15157033c48d8b5559e2f58bb152f0f))))))))
(br 94
(br 95
(br 121
(br 78
(br 98
(k 6 9 0x10f26e8da46f527b0915984cb44de0628e97cc42e94539d061e858ac98428e73b29e613250ff1123cc24e71d)
(br 133
(k 7 10 0x48511066d066e8f855334a590c348fa8247e2229c519073798bd48889bb349bbc54b1d25e54ca513d506a6cd8782b93f0f53820e1e4d98443e12850fe8790f2b91b33b368e40c40c24408ab28c83a3b3484aa2a59b89bc244db35ef25)
(br 77
(k 6 12 0x20d3347c236ba4299a4ce4a50d2b11f485ea96d6c97a5b6d10daaa3f252bd1ca39474cd0647e4a971039984c606578787ca83038fa9c28b114265a4cca7868ff515330da6f26651509a195e4af7)
(br 70
(k 7 11 0xab4dca716a2d66683022a0cce3b88fc952e7b9cc4464a99888c95eecd111968a748cf7909653d6124b44465a90a133d1573325af72f8f766d7c42492a127ac368e0ab9b94f0d21225e0725918266379b82995733b2c95ff51)
(k 7 12 0x102ab10f9e91d19b1199a0c1dd563e4574754e4f9cc559ee0f14b6830d484b2c75112a8a723f37257473dce6425213e51d23af15288fa9c4c50f4250d28297c96b252cdc96a4a4961223f413e4b186d1ea27f)))))
(br 102
(k 7 10 0x1371c492a6c21a8924278a1a7f11325a38485070d2acf1838295068912551840a6a8d559fe6f0b03f934f62353e26b1b0889fc894b93f2d07f5288d4b90b2353f2559805738cf62242e4b1b0891026192c3536f7)
(br 90
(k 7 10 0x24a9b12e2231b3fc41c3536b110a449230f74724692bfc4b50a40d131f4d88f83b29909077513486f81c348492541bfd1aa7030a8c38a7c42912979a84b9470d12eff4689ac441848d2264aff042c7d1b4cd4e234751472ba264b0d4dbdc4d6364dc1ed4f1f868f728e7bc6c5188952cde4b0b)
(br 81
(k 7 10 0x909e3071254d485848a54d5e3372a24d66e234a8a6a79214f18f90921a8509ccde128126af185a9c3e50da8a6a4d5451b4619088124a95c344d51b378495f4d492a430b22249616445214e5099a9850af72064288d8399e4619ba344d66e858489aa15e2c5)
(k 7 10 0x11a3fc90a5a78c7d36a704093746bd446a1612b109b4d61a1fc55053d044dd661a1665f88a165a294435113fd668d21a7fa6c47d377fcd64213742cb44acf62cd1a48d474dc9495a462cc7b9bcd612f7)))))
(br 133
(br 79
(br 81
(k 5 9 0x184850f149e3a51d27929ea428328c2832159a2154a9d)
(br 78
(k 6 13 0xd6388cd5598c0a592d0e1e9f9434390f4fd4e46c66d0e8e4f484c94265ea2164b479787ecc438a377393852a233f49e0e830929ea7749e5e3392524a856681ea2492a154ab3)
(k 7 12 0xab156632cc329328324a919068b1253bc753dcc6434ff107aa8ff3c67a869d446d3d496b634a9d06106891d566852923dc3abfd0d24ef13183087e9d53d4295c83ca41f4c229cf214b25388a1cd53d28f2542bfc24f0742c3441e520e230c9ee6f1418850f246d0a339d566b5)))
(br 142
(k 7 11 0xf3093f44d94b3914a2954ef126a5298a2ac5398b37848572ac91b15fa4d4a526aa778a8c53a0e6293784831c1cfd93823a1af51064383facc86a0dea3ad1c1333a99ecaff1295050238a95e29d0832ce7e08952a0c26ef152accce166a1106a70eaab3c892a843fceaab1fe7887555a9d164453520478a94a7518793c4672467f9233ad547fc94b0a42486aaa087178a953acd)
(br 135
(br 122
(k 6 10 0x811569ba8c18636b523628d0220c75102889fd56cd10e4193d6688728f510a39b8a353906cd988cd2235d14aa3d464a26e6320c576226184a749e94720662f1)
(br 146
(k 7 11 0x51dfe296728511220d0a4dd470914a1eea59485295e3614e8b14a831ee338674394354d032ba6dfeb5111aea4ea590a28321546062a30303a984810c28199d36ff9888549ca8c0d4a16f57622610c62ccce41a16129d1562c67f29e527f8a72acf229e362cc9b7b8631365195c992e2a0a223193750d477fa0d3acd)
(k 5 8 0x14b21424f10a5908f184a744253a789569194aa30ff2965213aff29642146570ff5aa0e22cd)))
(br 65
(br 170
(br 78
(k 7 10 0x28e40dff2712f9386781c8c9393791bd47f893d449394af17aca42951249e47212364a60e19b2928f217f82adc47a99a52ca64f0d2cea3a6e4c5472a32329452b35de4a55d214578cf0310acd7f8a50b5b8bfe4f2527eaea9621e06434f5938ff0612ac364311)
(k 7 11 0x14e8529421b079084966e572adfa295e2a31e246e8e9394608d222854e636573c42a8d214c6740e62ff538949c48d9d48d8574283d33a254ab51465594a0ff4690a6110a2cca54e02ae6b1b116ff46a9ca3a4e9b21a8da94ea08b40dfea710a3f90d3fcce8da9512cd))
(k 7 11 0x9b1fe408f1087b8ab615e06ff5a89fa4f3548c45bfd9aa719a1c492a1a895aa9446d2983a4e2966ea314a43525429e20ae434f13fa943c956338fea7668ff434f105724a8699d12a521a9b5a93d4d52126f2558d2351849d6a49d2362cc490a124459b3d26257622f527a91a4e90c3410f6f918859b8518ceaba5c953b47))
(k 7 10 0x59912a5085a3a6c4394a1fe86d1d3653ad44594a434573c53653846a9d5622440a844a5253f82b9fd2f44a9566cd0ab508668cd4de8e5714762aad1a1c54a3d52540a8c21a55538f13fca70ce31c9d3626c81a1d4a3dc2cd0e4da9422ca6a71023c916ab668a72cc2b89299dfe0cf2586a6c0ce875994e0ce8d55833c6d0d2ad36cd066a1c863183398421bc4cd5587710a672424859a7f59a768e75)))))
(br 127
(br 98
(k 7 11 0xa995c8d47478a9441a3a20e12b1236878798e88d21612b3033a24812153621e90a148497492a3a476427ea2506af1364bc4a4f148e5e7cc6c9292595c2506296794a433a532125697c24a9851cc63d9790946c961e26c8920c48d0659c9c468ca2ccf297083224713291a242a2a969994c673c9ce3a9d)
(br 123
(k 7 9 0x588ae31a5c2cd2e18d36214cd9c9d4929251c636234fd0c6436aa91a2c31a469b33cac43450d1659c951a0276cb439298d370f087c968626b213f46693a428e343398928b538c6ca1c3d6642492c6e469f)
(br 88
(k 7 10 0x971566a42c240ef554aa32d163a9d1424e51d555160e68d22e6a4c439a5cea555470e71f42bf44cdfa0ce4450d3accd030534385319d4f234d89b2228da133510946e8e99bf4e65a545247091370d24646d0da3bf506b5)
(br 83
(br 65
(k 7 9 0x90a4b6521a9296a2ab2144488c959a8d19a335de45c744753a66877c75e24344f9c56a26a86a06b524acd46ca4554f12064fad5360cecd0c233ad434a151a234f919b1d1f28ea2c46d6a9f1f3033880e2b5214cd4fc6c3ca121e59a78c75df3d)
(k 7 9 0x13aab11a878cd3c63a8b08b3a8f122c45aae3b3316a4b8f943d1d27d16184cd55c8c458ce2529b87c0c3e6721f27126e1e284f11e47e88977b34408f23bca6294e29d8e84d8e28b038cf6363f471a1a153e73))
(br 78
(k 7 11 0x4d92377d1426e1e81d4424a9b94d214694b0d2aa09f8da0dde4848da1f2546b3426d273be8a26c2cee727908529c4a1bbde31d0b51cc71958714953e0e638a6e78d0c2361224a977ec8e3b1f16590a4a0aa8d8692515146c34469de83a3887286838ef2369ba995c31a365620c1d5fab31e29b1fa4693626c7377a1c15e77388a61dea13c4ce630ee33aae3b33)
(k 5 7 0x3f48e9c4475422d52e2851d45957370973983aad4c65584d99d1d27e4725))))))
(br 124
(br 85
(k 5 7 0x8f88f9ce3a1df451ea52d4491b161e9d21e4763e46d0f1ea52c7d4ecd)
(br 79
(k 7 11 0x77bdc3de1afd0e64a646236869f5621671b14659c35eeb507321a39c8d4e1671b435eecd12d5150d0e70fa18738d8f722252c9d4606793acc779fa3395ba1945389cc4951aa3a38832ce5e335513f52f252a394e1df117bd16469d)
(k 7 11 0x4363eb5039c3d0353b341072723f1140c399070fa190323f0f29a74106b55898a5155320c51d070f40d3b2f14e1633721ca37e83bd0e21d364b50d26e7b4bac43f4e620e1aa71faf75a84d8889ed4af709b8686f1de8739a9d9a20c7bcaca2c7496a8a49c5328f458684b99a534bca394f4587853a3f0f81a1d3b23)))
(br 123
(k 7 10 0x334669eca19df0f1663d54652838d0d091de92cb4e66689d4248d90d93a4a91b36e23bd272cc1ce774324e3be5b5313d4b535a9c6eb60e648d3b2716a2cd230e7434e9c40fa308eacd91a6c18546214a34ebbe8a9f)
(br 78
(k 7 14 0x12729d1f24e77d1c87a5e19c8798443e4a73125554f53365e81a0d1a43c496467d887985ea2aa83496072f4d88310f318e64bd459193341bd487a670393896ca449d0639d1dde8720e21266c7e3a103538f54963f43878f543c19af546d7c496ba11af566d0e8e43c87ca44765b4777aac7a8b328e0e8f88323f2529c3d4e671a18a747c0611c6435594a3ef59380cb4596ca484cf5de9f)
(k 6 10 0x23a87a062d5063bd0f39887b350940cef9187aa35564a43be8b231de733353ea713e09f7a8551968a9713e85849234bc97cac4a50f0f14e21b234d8e626c9741d1c4d839bd4e277a7d6ab1)))))))
(br 87
(br 120
(br 133
(br 142
(k 7 10 0x13b370ff24d3aef05b4ccd489a6e44ca3296938f8b320c4e94e8187bd4519060a3779866a0ce52d0f51d948990651ce5020ce837f9133bcaba971f047779073749a5477a3e425399b89ca04539a6ca50c49cdd1f9489da043bd1f9d9c53aa5)
(k 7 11 0x2147fc8455842bfd072907f954699089d31662fd0a590a2e272a58fc34102a087909333a06cb391033d8f851e0627d0349c7c17d514189b2ce1f1798889a3e83a7c49aec8ba0e52f529641d5624cb62cc7797316e0e934f9074dd1f1de4996d763bc30c1ca3a9c0ef2983a6e4e5638b96d0735))
(br 127
(k 6 11 0x4090a8fa436511b0e27dc1d3e4bc38a7e3e24c9ea0d4e6286947d77351216289cc0c9ca8a98a4e3efd0ef498ef50c9acf54e0939bbbc599064d67b6743d760fb4f5de067a2bbece45a4e3f1d)
(k 7 11 0x1ecad47428d3e1dea38ea741f6ef96a1a3d5fa12fa8cac4d9de7da7e6a26cef272fd8ea4c4984fcd4fe3ed1d4d48e93e95bd53620d1d29c9692d7da4ddf29093568b328cada784292a4b12a6f0f2932067214649c1c5186959cac9592b7da0e6a1294ebed471072b26228e830f7a8ad15b4f4841c481acce5fac5)))
(br 90
(br 133
(k 7 11 0x7fd2c59947372ac5590d2acffa58b39ba4c08992aadde214948a524e1b39839291de83aad0d0a794bfe961fa86d44f90854993b252668da522249d1864a49607550fd1ff0d7c89392ce66e830b14287d4a4b19c9290f794a3f0d13a7bc96969f11b9c84e976620c35d8889b0ae20dfea70ab889037fa242235d3088781a764b0f)
(br 127
(k 6 8 0x4ad1f23e95a1e9b0a7063a1bdd3677c9426cef4989f7b94e22c4cce29b1de930a3c45de38a0d63350a749a562c506fd)
(br 139
(k 7 11 0x2730d4a4ab51ac4fb0a32cd3ef7272818fb25c94a4a84ce636153449bc589127b10a9386840c9ace4fab1225561ec378f681c3c1ea6140cf618526834ea6c20e8e22458a165623e89156b19cbf42552612a938d8934e88347d56ef)
(k 7 9 0x43c20d3b2f21e8f90f58aac3ed07588a31acb37ba7c4f842c6dee1629f11f4490358aae1e9b05153e55ac60e44cb326c309c5ef350f72753e0fa41ac556ef14ea38674bcab27e3e0858da1a9f7b855a6f1f7e84fc3d1b2addef9))))
(br 85
(br 78
(br 93
(k 6 7 0x14712a7ac1c7fbf48784766e837fb148f833a0c409de6e4860f0b23e949558e8499ff37928a3c465aef)
(k 7 11 0x12d4968f1722e86a4b0b10747cef96a7c98a1a15384c2e4b0f1fe83a5a42c9b316131d1458391d7f87fd548bcb53623b55083286a9a6e1f25858aa8ff32d144990610288c2e1f251f32d7790b3e47cc3caaa5b1d6298422414c937d91f3bb149b3be3a1de7fd0d1387a5c85a2e3d507a0a5a20f1707aca5259bc2eaa314839433168e8325aef111a3a6c90c2e1f03))
(br 96
(k 5 8 0xa513641a4c8f9fe136779072513641bd61689112bb)
(br 126
(k 6 9 0xf2930a1a5ca63ed3e20e168911d20cfb4b52ab108185a2e0f296a8339102448893ca5e3a3fc9cc5d06c510b474fb505120ef0b1de41bfd2abb)
(k 7 9 0x4fa247faed0b0fb8ea1e40cfb41a1641c4ce3afb7fb143bd127c90728eef3e576474fb1070362cb4216899288323e5dbbc7788992c2cca22e8343d1d2167fa3a8962892aed0f47441e8e778ef21ea3b162f2d4a84abbc3f9debb07712a44a0e6e4949577c2c87a162ed0f7f8a291f3be5a958eb14f309))))
(br 125
(br 127
(k 6 9 0x909829b106195261455d9e612ef08541d762ee13351291947c9e63a1e53504bacc8309724a4cf31d848574bc32887176933cc7642c5)
(k 7 10 0x13e9d2ec4fbdc7b89f5dcd43dc3deaa25dea9d97a6c46d2627493126f79dbbc3be5a23a96bbd3af912142815e5321129499eec10837a92d8ea75361ee1ef114e88549cb5de1bc93126204934ecb47a94a282f54e8932955a2961e0934ba763b216289a92b4bbdc9595a24cad908898eb15fb17))
(br 135
(br 60
(k 7 9 0x3d4ef3148d83d53e714e84b45dd153a9f77c447b8f7778a309d37acd8b17053c2539929254748ea12819b84196747204858d82ccc7250f623b3731d2c41966bb40d3b0b14e24b0b23a9091d84b1506031c95ef43099274274c64bcee8592c2c425254753a3e4ad95b1d4bb1566ff)
(k 7 11 0x4a4a1821461a3a7dde9d16921b511df2d4ebe45893a4d842a75de2049d62c5ca888558881a74a1a154e5d9254752125eb2a3b0962bfc12a32c24494f540ce4858d94314792bbd3a06730a72a1c742069d14e9ca1687257f84094ac124a8ec2440cff9291d84a766f0b0b13dc3da762e2548512a2ec57428632053b257f91777859c5c18d36419093e51d59bfd8a97))
(k 6 10 0x4bc9b1134f936f73bc13f1b47dfa77be4215262554e10a934495358841d1d1d4e8a999c5893a7b4d87b14e8304fa16b69377894c0c7715916649c75fa2761281d4d8b17))))))
(br 93
(br 127
(br 83
(k 7 9 0x1e70324e7e90925433c9616a112e4d9061570327cce27de72311d496a6496060c53cc9462c75e70f0f393a3e3f44190f0b9b8f38784f99cf391ad47e8fd4d63e21e14c4199e173d948fd31441cf34acd64209b299d4a9a54254759abce3af1)
(br 75
(br 119
(k 6 8 0x44414ccd8e899a5f1d84bec4e8a2cad1f13b338ebc44e5fa1a64a13db1aa634c9612113531092fa4c58ccaa98951f4899994c2c50999a0e3b37)
(br 77
(k 6 9 0x79bdc59a570929e95a7484aa23dd513389d8f84bcc709a7c8c4753a0b3a3cd612fb11f7e88520e1a2cc9d48e4ab521e8f91f8489d2563af1)
(k 7 12 0x599e7373c441c88a3a1e6422545f41e12fb12b4dd6a8312125f097d84cc75e2b331cd41f63ce1e4d6a2793de4220e7da84879eeb366827e1a3edf28e97c7db348e883869553a0634199d6b2710d23af148c8e92f8489d81cdd06212830b195cce0e3dd09474f159bf43c5231239789d8ecdd0626b090794853a1e6131d7d92f4760e475091f28ea130f3c566c5)))
(br 79
(k 6 8 0x49c1c2d5372316a24e790b5b3cbcf359c3c7e85aa1d365985ce3a677783e9e659cd60ef103292a9d3064e24e67778439e50916a78a126741e6afb)
(k 7 13 0x424678e86792a84126678f84994337266b999e3af1136598339849790b314ce9d09d859e507558cd23a9d19a4753a31612650c54e9e5f62748e8fd23a7e98a9d9ba0c2758afb095a0ece9b1364d51d4cacc7ea6b0778858a0cb3097a13357d8fd83a542f883c2c98bf5069d1663ed1fab9351ee84a147121f25978fb33a6d6a87))))
(br 119
(br 133
(k 7 12 0x13f4e509212424ff250790a39bc249d8e89d1824ea8415d4e9b8630732ba9c5c68e88a7d3a7992c3c49853c958228f1d1430a33bd4e8f250a192828d534092725147353bcde12ab1094de6a27d0f14e29e1234aac27556519273792ad40ab94e814eb16521562554e4fca66a10626d0219c77499d4988a79c83bcdd262669fcc42582acab651477540ce68e9509328cee1434a9d54e4fcd63af1)
(k 7 11 0x9493a931458ebec60879274de49aac306524b44a879a2c753a04bd4cdf2d55c3c1253ca74a293efb84825d26810974fca43ec974995305197e8efb095a9a5d3e9d9689f0734fa756a1129e89527aa394e4b9553b2d11f53a0e4952d25a0af0f92a768f0911fa2a1247d479292f13a9793f4796ad55711))
(br 123
(br 133
(k 5 6 0x494a70f624acd4353ea10b397a1e5390d22683ca53eb5)
(k 7 11 0x7729d46b523e9314e0df139389d28ab14dc8c274797d9432756a0b39a98c59a6d2f2f0d683850d6b2743d667d84ebec5993a50d2786ad4e219aa121ab54da7c3f41bc9fa2c9646136287459189b50e5a9d888970fd26d3eb586888a474525e4a495a874591a6cc587be4629421c49b21aa75a90721b1f02aa76232721247c15e8b0f4e892d1d1f86a6d2ef3))
(br 131
(k 7 11 0xb525e9321e7d8869c56a870b58692d2843ead6529f16a66a5a4f9453d4fe19a6311d5067ea719a16a7d2554689a7e6aab135789425a89a9dc96a3a4eb147f55878c7c2763f270ab334f13c91d43cf14d61212a814452725f35969fd2e26b0d26aab0e2f14fbcc4e9022749a99b3f0874ea7d5621a94a7d6a47d212049fcd498a429484a9847527f299aa7de30b)
(br 135
(br 83
(br 121
(k 7 10 0x96a3a5513a5a8f24f9cc514f13491d2a8ab434f1a89fc5a88eaa72d3050223a554ec9c8e8b5156409e44f840a8e79284be9d92c2c5a886a2481274de9b10223a812128e8e66f4e9e24248ecb43b91d40a7556c5)
(k 7 10 0x286871ecab3d44dc24434f25a8214b586d0d3e1cc9d13e37a6c4eb16462867f31556f91293c646888f14258a4dc41a8691943263234abc63a1e4571479b85085315cf347206a7099281033dd1e6e9d246ab23a91bc5eb0b))
(k 7 13 0x93bec149a3a1679a2247428fe1f2889e4858e2b543acc1113c93a2744ebe68e71a18868c12d6520a3a29e4b54ebe44ebce4e12a5aa74a19e6ab11d4abc44e9e2b3859dc88a4679a523ce1a78a6c3c897bed232470d2ae5a48c2acbc9b15651646c54e8a9cb5094a4599369d2ae221372764e4343ccdcf1276a2770aa434f1a8831a764eb30ae788a3c25021bc4aa04318ae854ea6de697))
(k 7 11 0xab48d0925a136629fa9d1fb0d9192d18b2355be47aa4613e9d4356a13f27ce743137504ee506231340c40cf639c8d5616a55a1c4a838ad47943c8c2731d4a98a8113e48ceb3578c2c8689b4e885a74858ab0d508a2d048598a9d1ea2266ac10fe9a98b2d55893c0d0b44499c356a12a62cb4154fe4d8551d66b0d0759ac2de2f3))))))
(br 123
(br 135
(br 127
(k 6 11 0x11a94884a5d8b3d04ba6ef390a530d12e0c1334d3650a51a4fe31cbe860c634a5c4393eb54d8b5304cd025d668618359a89b49946818e5e97629093041dc87aead436b361725)
(k 7 10 0x12d0c6a9a531125250e5a9791b4a48d93b2f0f546d4e229f04b4451a3f92910a5aa4a95c350f17139097a3c861a12c26d434ec4462a065a08134aa27f13e9b0963f90288a34c592bcc949ea21c5aa952913e52c6c4fa7413a3ccde1266a064b0b))
(br 125
(k 5 8 0x43cbc16a51cd6264d6362d49d97a7c3f5294393525e34cb47abf53f17)
(k 7 12 0xff1715b2f22e1fc92a36229f11b2748142888a268497cca204aa11a5f4f89ac265ef325e19a938b95a222cd4f84b99a8dc95e60cdaa94a92c2c4352156bfc0c1348aa6694a7f8690942c86a16cd92bce6ea126e4bd2e45e5621a21612757f8ff212435fe97798791c438a341d6364a44f4c31b96a141e48d216369488d10d46cc28596d7c184fd4291a970972353a107274e28d0e2a3a149786d2d3eb5)))
(br 127
(br 120
(k 6 10 0x718da7d1d23a3053e13ecd3fc2c27e527e89f1fca58ea7411b42e7a859491b10b0b2369f236f39a89ac2dfa27a4f68a551434ea963aa7094c3e7a2b48785f56a352ec5)
(br 125
(k 5 7 0x3048e9554fa7414742cd612b1029c742b4ae2763b2123697a6a234798ec252ec5)
(br 135
(k 7 13 0xfe9713ab111b4189d3063a4bc46d9a0e666d0d2f4e9de4a07960c74608fe27ca126284ad4eb2543c2c28b251331d11b8ec84978512364a4f5434de3b094bb1427b0d13e54ce20e229b34694698a3044e55d29c2617250c54253a0f271669831da186916a7307385b3450e3a9287325d8aab0fe494cd469be3608d42842a353a235275acf48eb15e6a7)
(k 7 10 0x11d3ac2cc12744ea16a104e551a39d616b510679846d763a1d4f36088b0798ea748d66884c94669831d182753cd4249483c9c0e242c947e83a0cf35aa9c545210754690d7c8538eccd3a1d4154a71d1214248546a3af35389d11d9ac248b8ad1d63afd588fd2748ec258a97))))
(br 83
(br 135
(br 133
(k 6 8 0x84a434729494a37110559e29d52c74304f18e888c6c40bc662f513a8d860aac87408812131b046c253e9d1e60d2b584aae8e27c814a44256a66aae2325)
(k 7 12 0x4ea529f0b546aac9ba5250e1a50d1b4ed3e1c48d31556f909d9e9e24f5ea3d4a50f137a36a22747cc34f112d4350a5290d5aca64e20684a7498bc4870f14084099d651753aab62c5c2165a274b50d245d2d475472a94a7f1824749f4e9e3270b512c409e24e9be8e88a367a2828e91d5284ba39413e51d37a758af3))
(br 139
(k 7 11 0xb53c4ab12e5a9e219d57391571d16a4d5e219d56f31e22d4f19392d27228e8e79ad4f1469fa1024baac034a35472d79bc58a6f1e614a7521c52a5af35091d21c62bcde22749c9e2c10cd296723063b0708e954a54e99c25a81174a527a969553a4d582f3559fc1cc859fa9ab0446b35560cf0b15660ca56a4c49ca62b5214930d2a510b35042cd60e2d4617aca5e29f)
(k 5 7 0x252b524cab0b53c6529f3cc304cd559292529f5a8f31e67f13566a7de30b)))
(br 79
(br 133
(k 7 10 0x3345293a499250ce3b9070d4a696b51ea2ea6a3354a1fc3c90ac14991d23a94bd4a54ebc421a754a49d21b4b5a93148490a629a9849aca44a59a9d78c1c52883889112963a112c12628ea744ea945a841a759b117a91b4a48916a7504b8494a28f0988a764b0f)
(k 6 9 0x28cfd1f61fc86d1e1e8512d8b87f87a742941fc8d4ed1df225acd838cd25eb51e2c12c47a8f5788f13349299a7ad451a2d4f53ecf193a762f29))
(k 6 9 0x4bc25b353fc5cf325e26a7f8bccc4b65e25a9c9bc7f8bca4378f14387f9bb1426e2e7989b2368e3f837957173cc2ae2e445e67f0f3968f34e95184d1d620de54c409e28708d298ceaba3c5d8b0f))))))))
(br 121
(br 95
(br 82
(br 98
(br 122
(k 4 6 0x26f29236a9039cde3a9d23ac109bcd63709)
(br 129
(k 6 8 0x8c9193b8c14244893a11a7760c666e3040fe329d53cf44be168f891112aaa748fa16cd12242d9a1fd554e9de6e0818c9e246a754f25)
(k 7 10 0x4f51d27a8ea4439b04f11257bb3443d0b949374f61243c53a1285cde3a19a7bc2c5191d5493a78c264a2ce8329c3e4fe85cde324a460c7478a4a8ec3c4755278c2c8ec2692772324fe3a4e93d464574ee4e51b1d6083bc755221e1de6f1d12987c959a19b35495e31f)))
(br 102
(br 123
(k 6 8 0x8394c2d1f07f948a92568f9fe6f0d13b27c544fe69869298789f0fe94a8617250e24a5074353d418859352921a949fc328a946a764b11)
(k 7 10 0x1354748196920765545e287c941dd473720644492a6e83c0d1a4d84f48d4389bc84ef0311b119991d15246cdc43d034451a78c963e9d1124f497a1f254e92547c2767a2764b0f4389ec85114344351b44887c453b25a3878ca450c7511838559dc8ea1c28cee40cce4bd0343a2424b0333894a4b03438196b32547446ca4ee9d1423b91f9f8a8c944e8cf29819fe6f0b))
(br 122
(k 7 10 0x1c53721a436a28daa4c12124dc8d94d9bc25222ac8ecdc5466f0d46d520a39fcdd827f11d5488dc449bc344ba97295aac49093784855c2c55a352221247ea30d13646c6d6a4d44f63e9b23b0b60a9c47e3a0a987a071f928aa9fc978a787a6c90a1288a367a23425e0e09746cdc97d56075194911137aec7440d434bd4787909153519bc9481ca6169d)
(br 134
(br 83
(k 7 11 0x2349b042b06caa109e0fe4249d46a0d0a09d2ac64e73b07ba67194e842bdd6b1109b6096a2d44e836a3a4748c64e6464609ec4fa6d0a1ed2e27c8e8fe859dde31f2223f93343d1f4d91a30460aac78c7e1703)
(br 155
(k 7 10 0x244b511a1dcf6a9103469033f8544a8ca51b03998f10ef190c6818ee8d8fa742a3192a28d4e881a356a47d52b10855a982244b51f29d2c6323051a1ecaea963b8772350b3b166a13f87b2b28547d52f723260a361fd1bae8549e277a888dbc43dad4c1508a310a1dd524fd51789827b8f84ec652516a5753a60ca6070b)
(k 7 10 0x10f23240d1b0710746ccc4456a206b52a50e4f4ff51d2e2a3292aa8ccce0eb110a486230b2524d63210b7d153552d4275821fd0a34a3676232b52a485a7ea1c8622f7046a1d525a95178a164cd0b1e31f4e89d0eea9444a12530f0b5348a13fd2def25)))
(k 7 11 0x4dc46a2423c839e885ca51b3588d44bdc3fc2793e739e881a175310fa9a0685cf4da40d1aa7089888398d6a711a9781a7488899a74a95883bc24f10ff3b9429121e88a74a98ee9990f9eb054e244a92742755278a1c4893aa704ebc5091222ca7f54d24ee3c4c150cdc60a423067307858a720e8ca176313785cfc3b9379faa4494464ef3754a742a53a43c7753b045393a14f4387a1651bc63f1d)))))
(br 88
(br 90
(k 7 10 0x10913621499a17031eea2c45061424b98c8d206a99b9391034dd1446c2442a1640d1f4d9a54f0d08525e7a9191f48e1a2175194883ca43e93a4691b53c7e22f511e46d194193610b1908f21c838c92eb209b235eb0f42446c368e4250d18e53c0e4608d4194e514a2a06c738d0c50d0e4b94e5160e2147b2b234a0c7d7bc66232d)
(k 7 12 0x4a5234452d0fe46a1488a06119a2c0cea11b2d1f54511b0942a0c468fe3e8438fea1aa9232047f2a68a4b5095150b37152c518a468639f48892d246554ba3496a7a88a161241d034244265ea3a3e9b24620c8f98e718888fc0c8ec1ca3c3e5a48e134342c20cfe3883f92c52c978684b18ce68da3838a3c9b873a39fc42e528da0cbb514e92323611b0991cc491c351d1073e891a3f454c53a46c4552f5))
(br 76
(br 98
(k 7 10 0x2521771f2a30392a3a9d11f929655163aa910a275295951d5d8489464f23a2466abb14e51a160e48c8506fb2a469181cb49a83b9039190b8dcc52d2164b60f297a8ab25a51cee8fa530f1ee8fc2d03928469471f0a383cb48fa167f9de3acd)
(br 102
(br 93
(k 6 11 0x12541c92c344098e1f5563d481c951d444e34307f8696927e10a2ad951d96a8e0e1e438cfcb2cb4f788cd486a22879117ba6c7a8e24d52923e50c766e22347207373de4b0b)
(k 7 11 0x9aa4aa310344499a8e436a2773f84464a7746951518a29ea92c443f8ef1f54a7447c3aca66e5563a47c559e30714655cde6a222ab4348d91b559d420d3798a75297a886d1c206073722497a1e4387721f11a38818eeab28e6e9d92c2c42c9b9283bc9552f7))
(k 7 11 0x1212a4bb3c49b89153c0cb69118e9032ad54223333dd1f2a897223033f91123f6523f1d54d142360625d031567fa191d0ab11548a5c451f1599bc0e17251214b496891c84f1b2d04aa25a3c6824961655ac828e6e41d94fa27c54d0454854ccd1f88d968a8510325c8192f2d1364366a8592d94a1428a7586aa54e21a8eaa426c3aaa61b2108594cb5762071f1219496627d774311f88aa48ec2d3af5)))
(br 85
(br 98
(k 7 9 0x18281cf51d1032d2a440e5a20e33c0de21dcf54b63a123a8a4b031ea28b1981a05f29d20e8189ab1e1220e84cb4a38e6f5253034e8278ef3721e83cb503609414a47741c38a6e4fc763bc7c306530307985a0e87bd59a8d)
(br 102
(k 7 11 0x7aa4488902a124a9a9297aa228d0878891146903252f5489d4494f53f894bd6161c4f54b66a50aec1378190b7a9fc9b3a88fc94758e8f52662a4a3c2e4a5d216418e2758890f48d1f4dd4510b97a3e42e6ef57c88ed54859fe4a6060ef4731e232521e859f247d0b103079491b4853388bd51a9d)
(k 7 12 0x9ba3440d140879b94ea12165d9e2549dca6445030553ba9c4854281cdcce75103949034747fc46668590b2068d26ca927c8e8aa778fc9440d82548912a57607f53a44a94683b8f93fa163990b5d890931a8ca60626711549d43b860d04e24da168113e18e67266859dc73a5899aa290d0490aa3298191154a353af5)))
(br 102
(k 6 9 0xa4854a764b1f11143d36bb21e205358690d7c91f10a495429b2b6215061849d92a3492aa622f712f2f9114181070f88a751b9292947511839110b541ca41074b88c95ef0b)
(br 90
(k 7 10 0x43c7bc2c8c94b25cd30d0a7212f74286925234c963e29c434c734bde5a23e85a0f297aa343dd1a7a82354f1f11a4b51f9abde1a3dc94bd426b3b7bc3616f90972bb073892512e718f892a5b0f0e30728b1f5d84b6330f06996ca4a2c7d4e21ea741e1628b1923484a8a9b08d969f47f8ff4688d868712369b21a8d98e8d969a5ef11)
(k 6 9 0x7523e88c2ca91113aa4a4a50942a344f5114a48d53888a157641c8fa3488aa48e854c3d3f8894e83c2d3af5)))))))
(br 99
(br 88
(br 90
(k 7 11 0x10925e9487da6ab245c29d27197c80b7659ca06c5276a6903acc66120f74fd0c4f91f1949e232d10713f13a88545277cc5d072a227e531396a1214e41d1e9fa34a6c9e22f5083246a77f8931ee839fe8310aa70859ba4649a228f8c84fa0ca72b29187da6a228f5487aa225f10653bfc49a3d1b0d)
(k 7 13 0x12d11a286330914296a324691d12650c2449a227f92e1fd57452060ff51509d53a096d952e4b5391263fa0e7b9ff4541c648d42c3425493849524b5094692d2a556c521a2361211744ea21fe6e9d2a5560fe25d034692951e4e9d0a3c9d423e56946a165af5))
(br 85
(br 98
(k 7 11 0xfe24e3b092527cc0c949f2476121033d51a7f1514e5f34f8b88ed25037fa9c9c92f4761222e8da4dfe232f907f4666f2981acc9b8f9a788d474cd97a5a2349488d96d3c4e6822048d96cbdeb1309ac5dea117a09139aa365a2341e28d9acb6320c1274cd4091b2d13af59493952cf505f19a8dadcb63b07)
(br 83
(k 6 8 0x234819d450a06236225508d3a8889fcff8e884c44a7cb66aad1f21a47fd0c4b4d3198889f20688bfd1ab50f93f851ea23fd3c9f22e83d7d1af5)
(k 7 12 0xf511ab50a8cdd065992f26e831063bacd1acd08d1271d3e4fe0ff869eb4125a4363311838819d450b341dca13abd425d03206918699a12f1341dea8d2223fc978692f20e977a9211ea7f3fe060ea408ba77059174ff3ba359b4308d5ac66529d12d3d66a8c9513b87aa5a8cc4466d447a93a4656a264a166ca60ebb)))
(br 76
(k 6 9 0x1ef190f78caa459632bb12d4b9113fc3ac354e0b650c3576444a17bab41fc1fd424d5e307135868f12860e8f5db3453881a3a9d0f759cb48eaa632c5)
(k 7 13 0x11a78ab488ad43d4182834681f6321f434b364e214c146a0e2611e41a360e93083348e211949a4483906789a51aa75aca45499a11141c649aa5a8d568f908ca0e2617c69389531108f29d261f43090a969a41a622cd41a356af7078c1d9a3e449d4e8992d2332983c456abb))))
(br 93
(br 79
(br 90
(k 7 9 0x3fd0f3dccd43411e4dc3d07969131ef1f41e1ab121a42c89a3f0d7b891c344a64e175372d87be44d9664b54e495277f85994f4313b137b8f509d87d743e8758693b45047bdd36cd8f9454a44e99b274d43e92938cb60f11)
(k 7 11 0x83aad0f3c44edfe0beb329e1e4ee0e0ea7129e3f190ab3c63ea91ee78c2c5589713596aae0e11f3d434951622a4798e909889f41f28ea2327388b30f2a78583cc45529d87bd48f886a22a17b888902972ac1d41025b1a63e959abc60e41c4793a9e94944c50a56532712559c2c608938ef1d10a4abe5113c8f750a6e1ecd))
(br 88
(k 7 10 0x25a971fe83c244249d4789d5590908f9665f8c90f47d369d4bc344b52a559090710e29b87a752ef5136869fe44c4b6070710f869fe9b4b849e2294c1c465ee207114660f2d054cddfe0af377b91183c351eb5)
(br 76
(k 7 11 0x11113a9a93566bc48e92a7a92766a84a88f5314cdb48a933622ab21a11155cd42a32550c9d9a474ab628f143bfc629365990d4952d4451e50bdc41c8f26eb38c8a2a5a551e290a8a75107b293b1d4d55a23b2d2742265a28f274ec3dea44c8fa3c13b2d3c4c70766a5c7fa1e8f8558190a090a5a7934c755a43c43d0b2d15642e1e9d7a9254748ecb4a99034eaad8aa7)
(k 7 13 0x2328f19a4451d569194e9dc16a6299b294766eff02053a4755a774b8c518a5a99b2914b3b8ad334c59fc741d55a6696a4750b4ac451f0725a47c2070f3fc474ab1f3ac641d63f0b23e4761ef54e8274ee75069216778787f0fe778fc755a10b8fbe41e4891d90b50e07115a834ab447d0f96a544b50340a758aa7))))
(br 123
(br 90
(k 7 10 0x10d334282a5c3497a972549834a4e5a8d25a4b50d4991b4366af925aa2a1224eff4343885746cb4d20c2851367914b9a945939d447a359b110a72529f8688709d436969f097d2e4a8f4984fc9442c35423352708fa5cd41069f23e963fd4587c9622a5)
(k 7 13 0x12e4d52b41a1e2c66e12e9f1192350ab19682aa5c26f19a288510a8f25e5ab12164b4accae3248a7d3a29d370425394fd5d0a88a0c4e51b0f0fe879298ca854b0d0b196b14948858887f2352e4a451502f925aa2817d1a9d92c461e15142e1a7f129508515293f93b2588c3d4acd))
(br 127
(br 98
(k 6 9 0x8eaa48d8938eb350310392ad415146c0e4a8ec3c549279d8b181820d525aa4c854389e90946cec5351b0353c64276824683489d2ca9146c9466cd54af1)
(k 7 11 0x1193c488a6aab10f4dd278e887a348ec653aa52768189a8d3195288c91b0f46e22b513950a1e8c9e21194f90a09146a9e061d48d26f214bc353a25c21c978c89746a4c4f89f529112870346a9c1a53e5284ba4c81a9d1b0d5a8ab21e78a7c559112153e8d11a0eb512848ba3a8d9b92b23a7f14792a6e8d78a4d9b290a14e9092a420d0f479374ba761ab1))
(br 131
(k 7 11 0x9693a9713a96bd44893a25cab2444890f4653aa58685887f4e8a714e9746cb5ea206750d29f09f86a9424d2225c47a4c96a1ea78692d7aa356a21e78a7d9b291e21225493aa53363a2acb527e9da0c9dcdc5a8b5294cd41a7c3c54a14b19445295aa9e1a252b57ac2c9692d94a161d91d08d94cb4e2274b53c48e89d2365aab1412c65a8ec3d4ec5)
(br 135
(br 83
(k 7 11 0x15951c9692981aac9f1324b5622649f4e88127b1115658d1d1af512d3d51a217254b496a36224a49e91949c8d96c453eb521a23433a8494bc63a42c86c6481aacf11118e9ea8d4e84793b0b14940e1646ca44ec449ca7af52530d5aa9425a7aa3a9d4c8253034eaacb14085aa344953a96a64b1a388d1ea11b2981a754ac5)
(k 6 10 0x1d48d28e990a2a0547868852b69d11a4ed1deab1085444a58ca4e1ea8527562204a54444453a1d59a334912754b1d13a4456a13b1166c942350a489825a9116693147488c9c8ba4f254ebd6169f))
(br 79
(k 7 11 0x214296329d052c653a434a5c456aa7085968f1529193c53a3c53d10b2d43425cae78a34938cea724e78a22969ea9d5a82d49749cb4f166ca44e99a216322726693a8dc949f842ca442cd6af0d3d56a19a52c749ac35e30b)
(k 6 9 0x3c4fe4ea9442c909fd3a1fcaf89105d559fe9e8d96bd425cde3e44ba351e21442abe6724e33a3d4ab515616a4eaacf1379192d4f14b47896b271567896a67478f105d4eaacfec5)))))))))
(br 124
(br 85
(br 99
(br 98
(br 142
(k 6 9 0x7f9e4919ff191124ec5424e6e918af26e93ad849cdc49c6422c79274ef238fbf47f8fb48e762272f3fd261e43ca6491a748d8fb3447d364e8ff4ec3fd13aec7d1ac1)
(k 7 9 0x772bd0324c60a341553246d1acd0b17e99a19a791f447dfa46d1f669d56a47c67206c13351b39089cbc4cc7dfa44c20e3289a3e9966849a071925f130f64990e335031f4eaec8b834b36321027fc6481c8c4e66e206324e43ccf6471f7e91b44c6089ca5f1366c7e6a2a299275352062aad))
(br 90
(k 7 12 0xff27c3e906b10ff4bd364bd3741a4c274754d8919fe6746a9c4652614ecd1ff0d125435fe8daa89b1037fa36721d496a34ff2755b332be578a7a6e2e15ab31558c8937e95a8324a9b9783ece4910d2ad77c544494e3bd2614e8d11a910fa5387d4d8a7268ee3f4ef499d67226c46a9d3e4b51512248d0346a9d5b1f23e2444e9dca71fe97a0e324bc3b9131f7e9134544492249c7ddebb)
(br 102
(k 7 12 0x4d44d63e81926752268b893227358fbd424c7f328eb1509b47cea07f3c8ff8d88d9491d8f9d54e20c5f9f689a3e755d91d1262ad541557e8faee2a9910288834c543c92347d361e4fe75539134bcff1221d54f1f5dab43c91f4d8bba2919102889371d8a88fa049f2edea9d)
(k 7 11 0x9130420c8ba9c19c91a96758e93f1f7ea3423f037a91f091c963efd3d5154f87e9847e9ea970aa378419562225f2d4d832cdd237e92d14296c8ddf158e92f47c910558ac6422abf9792321c3b9563efd23e8abbd769d04e6471f7e8fd2c4bbaa896a44c10758fbf412e558fac444d1f7e92d48aee6a11f458ef2ecab23077c8e3a9d0d22eca71a64629c8c8ca7f0d2ef40a462aad))))
(br 95
(br 102
(br 83
(k 6 9 0x1fc9190348d1f3a9e48f8678191f8da44919ea47d1d2470f62887cc48a9eb1b3aa74222ff2471f9a91f40d8a47d0f7aa347f91d4a61e446460cf29818711fc8ca448d8f888a0c8d24636a5)
(k 7 10 0x56c474e31f1398fb144465e8f93abb10f6288acbcfe18a814bd764bd351c49aa0e16274c58f9dc5d98a56e2a3d51140e1642cbb315fe2869d2ec4454a56d438a9237ac2c7f94a91b161e0a526d0c3293a6294b498fa1c4c922264a51224c90352c2cfe3d51511fa18f5456170f23f1d4e90b2168fce428e3f1d0674693a399fe1dc94c0d1f52c3d8b37))
(br 78
(br 93
(k 6 10 0x25f1531491a0c4190b13b4bcaa8ec5459e32c5409dc9191f48ce649491c54f548a9c23e778c8ca20cce87)
(k 7 11 0x2971f3f4f51233fe4a47deb0312f47cce2a7370cf2f5286791c547e9ea48c21681b1cbc91bbe2a9f1fe8f9234dc9bbfc969237ec7ce64bd3727aa1a231f27a3f66e5263e5bddf238ac748687340d1f42dea294ff23f2314a19dfe91c0cf50e71d6284a61653d4cab949a1ced2f1539b8a394843994a1947199da5ea525a0e24754541d0e5f1127aa7a862ce85d0d062eea1c2e9219d4e77c8e2b0f))
(k 7 9 0x304609fcb112212581c2c8ea7214e9192c7dfa8d1378588d5389bcf4858a177a2497a862073d9b9fc33a36a78a90d0698690f4f51f8ea9d82a50998e8772bcfa1234ccdcaf25e8f932bb7e93d4743b91d8f9372732581a3582c5)))
(br 87
(k 7 11 0x4b63e7ea541f526a51193f44b5fa778f91577a7443dde3f50f8f90f1fa838584d9e43ea443f62e77a0d260de890ce3bd3745c679c91526c9bc2cef879f5624b5152943e9069f21a9690b26cef8ac3d3ab50fa8e91d0de43cfa893c87d4758209ba3f15be9ff0f5a88144d1f1399ba0caa9393c8978cc74bb7e9191032968a8e8812962b0f1f625c871de3e77aed3ac5)
(br 93
(br 119
(k 7 9 0x31412b153cab47e91f96ad444e8a9890f4b63a23a813988ca5a812aa745a91f7e91d22aad3c88fab48fad65a47d132272f10f25b11a1a26554ea5c8c915858222b596d0e1e06f488e7438f81a4919aab48c92288a7626a7)
(k 7 11 0x3149d18ab5089b14f23891340ceacd2864366681c652d19a8aa164ed570d23ad45437e8545fa25d9a950fd92a2a7aa74e22d44762a23d9a79304438f69d62c8c334b528689a74ee0c591c7c19a71206c5a9bec3c9193153b134b8ad0f54e92a7111148d9b0b13a2750223e46c553c3c998fd336060934bb142731f439334bb35f64ed3319b2347c629fa27b1f66c0d4eff))
(br 127
(k 7 10 0x8729cad3044895afd10d47440dfb2523aa5538fd28b1d4952e9d13a8690d3f6664e4771378693992a1c87a9e16b5081c3c49c753a26aad5a91d60b14244838c93a2943f91b2923b3346d4e25243e32872328da9e1646c4d5378cab49e89d516530f0f20f33749c758acd)
(k 7 10 0x1235713a5a98a9716a6299c4b63a9c9bc4e99a6089d294ce7f14a4e56a234a566a3c3a9ea1ea9d2d4cd948cd206162b48119b118aa7c5889d15a7f8a866c544e89899d9af58589d223153152e3d488c54222754eb34b51034553a66a947a8f56696a8d16a4e87aa7502454cd52b154f0f))))))
(br 79
(br 95
(br 90
(br 65
(k 6 9 0xf51ea5894f2911b28e8e8787ea765e77c541a523968a198c455254ec8e224ad270b64ed0c30a34ef9dbdc4e8cd4a4ff0f749cd30d9d8cd27e93c362251c86c9deb0b)
(k 7 13 0x22c85d24235ee5d93b251feef11a7791f2c48fa9dfe19d1b21e9d21e2762a96a375b1a447d3ac1a39cc5382753f4b5772508d4da9cef2b90d3d446a9c4ebbebe4b4cd22a9d0f566a6c8d93aef13b0ba4c8c9391a4bd478a847c9c4ecbcff5d88dc948da4b4709da4c9e16234319e48890ba49d5eeb30fa1a51a5d82ca353aa3))
(br 102
(k 7 9 0x3dc3bd22bb2743be8691888c8d4e222bb222f742d66750732ccba3a92318e6328d3251d2346488c2c51d2396bbd3b1511a47c4cc9c4dc8d7623446c8d4e2eca716628eb6539069d85bd487a2a274779cca39d90b08ca7506f729e2229e3ea5)
(br 78
(k 7 12 0x464fd0c61d5fb451824b64e8587710e4ca3b1f7ec945163288a3e42c2967347d828d11141c661aa51de8590bbe87313220cea264f24bd45328ef969de8e0ea779181e428cc6919964e28b2377c74519f6220b2634ec978a31c64e4a525526161475f1ddde6521e8fc654b1522a2c51f87887d451a4556b22b11083a18832356747071a293d525458ac8e4e21ebb25f151415994691c9e16f5)
(k 5 6 0x47c50bdd0b08d48982f523a86a164362a3dc39a9d82a5))))
(br 99
(br 90
(k 7 14 0x4947f87588a0d237b92f293235da6c46d2719a9691a7e96353633174983ac6c46c5d064ed2711941bfe861a44a50a19b49444ea9b09ba19068d91a9c5252524a9b29e8608d4dc9446a5a45d3b8ca9d2626c23537250309e4851d53624c33a6d1aa791c7c445ea5897607d2749ba4c8ca3a0e2afb13a3a88d94929a589d252f57d87ed1d392327e99e2e08d41ca441a74bb4665e0cd4dd2497a0e4713)
(k 7 9 0x29d1f1424d90653d0c479365391746c29d0b43419151fb1789c6450913226835891a2eca74e99a226fd11342ac49d01a5fa96a151aa756c8c48d7657820d3b155684b50a07f2874793a0d3ab12edeafb))
(br 93
(br 90
(k 7 10 0x44c4dc8c7a84dd14a29e59a274918bb299694748c919d61b0f25a6690b4b4cd3f51e42c8c8439866248bf53a2cc9b4ec89c2e1af708cced0b478931cc914ebbc11e1d632ef21a9b3ed269190f44446527669ee8510a28a939d6221e49d9da3d66ff)
(k 7 11 0x4781e4c1a3a472786c3c869fe0f791d1542fd08f8787bd1491bfc779fe977ea54a29471df1d23277d162a0ee5998d0b7a83f6471f1fa22b2f8cc4c97897bfe3287accef4b92728a48bbcf57da741d485255364345394577a76864bc9d3d62610a4ed0c7f93b2f23d660a34ac7c4e9ef1313ab33bd2ecd))
(br 89
(br 135
(br 133
(k 5 8 0xa51fe4694e2aeff41a144ea531513d5251122b2f2a3314e866cc636f5)
(k 7 11 0x14a838c91acd25ab5042cb4a38fef54eac4529ea1434ee7a8513ba19fc4ea364ed1e8d6696aa711a1ff2b10a5acb61a1848d5242352f9ec442222ec648d4288d5acb59af70fe275119381fd9a8123c89ab6a19194b4f54094a50e229d9780c6753c89cd6d4396c346696b290fe3d42950a3b98e4e9da3919117287474e9c4295467f13a47a9e7715))
(br 123
(br 90
(k 7 12 0x93a743cb348ba3695c3444d1b9899afd12b46d437fa5e50d3521a8d21c85af88d4b83abfc7e8e43fd5f8da5697885a198c4286188a35071912b86846d7e3611a698ba5f2d2160d283106499e4852344a52bab93549e227586883244a514a489d48d4e915444a49071742d1f4b)
(k 6 9 0x8ba1422e8586ab495a7446b3449c2954f431ff2b86897ab497a762a1d448a14a1cbc20c973a8aba868342bfdfa3fd4b09d42d7c9713a4694a3fd2f42a0d9b19))
(k 7 12 0x5687ecbc7f4e858ab5424a51a2170d12d66ca632094a76a22c451e4e9d96bd45295a1ea3d4b49da921e67a94a5a7f4ec55f624e46cb48ca9c7aa1a6689b4642b91e8d96a4c244a54e9367ec5492a5211a4ec963646e1a8c92910657c36970b5ac5c234cd8da1a49c9294e6f24e8d89da1a0e16334a2a4e9d13a29d6a13a83236a766ca44e99b0b8c9f6ff)))
(k 7 11 0x7da4c2961a7ebdc13685c34c27791f3bd461353193626b4b85c3626106851fe89863519f562276f71fb171faff23e20c9b8bc348c8838587d4dca47ea324d91b7783ea6cef7d95d2628c45656831ee8ac4c52d1589c2cfd22a52e4a96bbd3ab5)))))
(br 88
(br 90
(br 93
(k 6 11 0x93bf4ef12b499499190677bdc4a65a4e8969fb2324dee77820ceafd7fa5c4789b0c69d41afc4e87b4b91e49b1c20c9b12395a3dee23d8e23efd7f88926c3d692444f541a757e87)
(br 99
(k 6 9 0x25c23e81cdcf6a70a745891a9c2354e77a4ccf39117538ef3f5423bc3f62f37498633bcc506345d0a284eafd236aa13a42a5ca72844eabc18aaf9b91577a4e8e83)
(br 95
(k 7 11 0xc70b10b50c8c22c9b3388b1cdfe0c7373d850c8d0f2b1fa86a2227451e8a9cc3448cff9cbf542047ca745bfe72fd819d423cc6292730c63999d0e3d491c3491cb4f70f21e4560643d11455039790328ef591888c35fe1154354b51c9ca2b37b9abc4ddfb0311a063a4a63274dc874ebd61683)
(k 7 12 0x89cbc3be6f0b07d969fa86c5c86bfc9786328c7793647a4e2e1fa937f87ea241edfe23cef499f4b32b21642e6225e9ba3c23c9b3d83be8e61164fa9d8a828d038ba6e5a26e1b0f13a77895bdc8ca36ef9d88f1fa9d978ef0fa4551b40e762066f316521b4614391340cc737858534fa969fa8f216969fa1fb2b0c7378aa748c94688c362e232fd1199b8fd95c35fe83))))
(br 126
(br 95
(k 5 8 0x206c711d7f90391903284ea51c23a6321d43238aa74918ff48d8e8195ec5)
(k 7 12 0x8512645e5a21c9350bdc8e88f18a3dd0a978cbfc41abc7b895215fe232ff3bc46523a2bdd4246489a3e47c8c95a3e2067510677a14958cbfd2ebb049c8c4cbfcaac5d0a4d410653c8eaa8546883139475164ec7d0324c2b4aa628ad2cabb42c6445d4747d0b2d4b84389321c439553b1527243939919d43fc1bc634197723a2a1542c7))
(br 78
(br 95
(k 6 10 0x1233fe8a52c3422c8f508479ccbb20c8190623cbc50c8d0e294bb0fe2bd07472329ba468785c548aa8e5d8832ed0f40c8790681cbc4750f2ee5b23439471479398c87a1c20e8e21e1e9bc5616f5)
(k 7 10 0x45451cc6f528a24e2af7119a29198ebfc455de247157b8832855e4b4515ee7fc64fb43843e2b2f292a289b87c8cff4baec044e8f2750a3345868889552324648caabb1f60ab27126ef50d1c7d9233ec9ba46a1938fb08724d432377c762a23a8bcb40feb3474838bbedeac7))
(k 7 9 0x25caf1f6c70bb2be1f0d17657891d658e10ea3c3c8bb1c48e1ebb7acb47b8c52b52e20c3dd071922efb578f51dead5d87da1446506c511148c854b942ad6384b87d206419b55ec5123509034388357a957f15))))
(br 95
(br 133
(br 102
(k 6 10 0x18c3facc434fe2447f21a8ca7486a3211291aac6cee8304ecdceea347c9aa7a87c447fa6e0cea79492f4de2b03)
(k 7 10 0x8d0b33fc349d02bc0e1e11b254f6724948da6f397a8a324e8326e539073986b044ea0693843a5291aea7209192a529d7a929296831d5271833986ad4418995187523c47a84895a847857a1d3b9bcf48c8b33fc352221c2bebe9dd1c4c8a39d8a39492f4dc07b699bcec9bca4c62328343c3d3b15))
(br 127
(k 7 10 0x10d5385993b41c35eeb5039c754e49439c758ac10975749591941d152740e4a21e44506730e6494c65990727869458ea7420cef2330347d3a11b39ced1147d0353840d071907b8dcd48fc758a14e7323686a0d1f12741c45eecd)
(br 67
(k 7 10 0x3344356a4358221e8340c730e72366a9c51646232738f891c3511938971ea730a694a3ecd879192333d3d52581a742334524ec123ecd87b141dea121b194883f9033399481c659a19d6a47c464da5acbd5e495373bc9da46a3a0c41922b512743d069787791c653b15)
(k 6 11 0x5a91f4b88357c5411b539ef154891529cf75a91f31439a9cf7668c529d823dc4968a5161a194b58ad1ca2a2b1d4e84568e4566eb53344b99a60b142356a66982a704ed233d8a91166bdcf723))))
(br 89
(br 90
(k 6 8 0x11b19c8da3c8b88dbd6170f08ac3c9cc3616af19a23caf869254e83a9070d10e57c9616464858591a51b251223a8d30d53bfc4e8932be2a23c18d0a34abe1a13548a1c88a3d9af7)
(k 7 10 0x21f0d02b50287a8442e1f1957c547f9ee2347fbdd0b879f63dd0f3ec21dee4655ea18aa442bcff418ff7d90d0df150634662b0b2062be1a8ebfe1e9d0837b91d14e9118a4394349d1b539117ba0dfe7d8c521c8890ef711b4a6164389d46a9e1ecd))
(k 7 11 0xa0a74aac5410e7bcbd3b8ac64a0849aa29d2a248c56329720621d174192e48a722328745e2afb28477a16504479fe3d6284994eae91742c3445e9681b16321fe8bb15f61acef29c29c9ba0e1b0b50b04859ea2168f8a847c54fa10348903859df251de13787c2cb226f0b3bd23154e8933fd170914e9263dc934191753c645388f29c3dc4d2222f1310a8aa733741c2e1ab5))))))
(br 127
(br 88
(br 126
(br 95
(k 7 11 0x9ad55064f53f1b09f5987b8cd06a9c6427c837bc8c26745428531cd6a17697a571917657dee1d61a2ae1323b2a3aa10c58e91d998872ad06af0c722e7222e3a9988ea2cab0859ca3aa79191910ea71573739c7c98927a08750eab51378fa16324644de1b4195843ac621d5e8504b94e7521d1657ad67303)
(br 90
(k 7 11 0x1ec93095215261573312a939c99c9f10e8d877a5640e6f3d8b8f713729d172ecf632830e64988b13933a4dde10a9f24639a067553843d05271571b14195c5c3a956959df231de21caba089d8779f46943caecb1941b1c40e4e0ed034ac9b20e4655d032a33b1429da0675256838428ea24d033ea3e6e215de2569ba76611df3d41d963210e9b081cdcef9ea3c9c8ef9ed9491cd63ebb)
(br 85
(k 6 10 0x2348e88191d48e3ec75690341c23e32ef5d95431cbb508ef31e3e4651f21a8fa3365819d459cef8e840d1ebb23b1f9193b40c1cd760c33924630d163b1f8ca5446450d238fc758e0ef25c755ec5)
(br 80
(k 6 9 0xad13a7522eb28f78ca145683996645d3b41d950a4e52a3bc20d0a4a8ea8ea9e46c72ca8e81551f372325563aa0a74ea48c91a6e9dc6491a334142937246424ea4cd143ace52abb)
(k 7 10 0xa24ac7c24dde538a78f88fbbc4aa06a746b1c40c932158e2b456a1448e3a951654292a13b033aaec1d60642acc8e95a57895a1566c54b8ad3dc27606bb1034ed76951032ecea2ec57b1e764deca26e3a9398bd95ee8510a14f3b6382eacb3b57b150719)))))
(br 134
(br 90
(k 7 11 0x21c9710343a0c9b87d12e754189b8fa83858851f5520864ee12854450338a3c25cea43a6c2f8e223221d52469ec43d0c4a52f074194524709147389a54ec71374a4f7418a726e4e632838585340c4e6521ee2e18497438a8a73294d556833893340c87a9c4a68695a0d36af26691a762ec81a3439a06a99b9230ea53116849cc87c0d4e11a34cecaf26693a8b1110e99a5285c0d06bf)
(k 7 12 0x43d192fc8c820d0b195d850c658e52c2423d0621c8f8782be8a7b2cc2bc858ca06835faa42fd4a119418639665f18e83508833e9d420d7ea5a896505f20ecb1915e166a13a94b1d84927136972844b88741c6441b1c11f2787823e4e9b9ee4b9d632b32461d4459673710e4c8ea83548834dafc466064645997d4248d1f32aae8a9d))
(br 142
(k 7 11 0x751b49aa325511a12f192363e5144590e21d2e5550b1c23e754b8c711e55126ef5585595542bb294246971cc936384652a8357b144991e106af5f8bf212930fb4988941abd8aa908c9de4658e59a5c59a844d91f8c92377aac3bc419de878895ebfa28932327784b8feb3aaa845fa96129d)
(k 6 10 0x57cf431caf2060ba8357c3e7ab523e8c917418af2d4bf9595a22e8317f2b16657c3eca1175798e3e91a8313b5f98e20d5f2b2b66b09))))
(br 82
(br 95
(br 98
(br 142
(k 6 10 0x1c64284a7484a82a90834e8ce194e6cd30491a440c7454e87726c7b0ab3b9cd82274912a49710e559ce131f1222ac63a592e10eb320d52af)
(k 7 12 0x12b504938ef29107191568f95e5344a53a4a4ce8d81881a9c2a4cd81a0c419662468381a463284cf415f2b54857cad822768d4888fc848fc659b35136578a9304ea19a4e9527707319d9a0859c69ab2d553b030da42c85d053aaf4184ad2f4dd3a669830315694abe1e2342325b9db34a8919236ba275e21dd1f0ee538cf0366ca481aaa788c12bc20cdf038cd352325))
(br 142
(k 7 10 0x11f524ab2cc8daa4c1055a131f5491f4880aaab3ba0cb357a2447de28492214339ac66729288c6d9a122a125277608779e28357a9c0c7273be522a61629693c2c0aba5b351a514aba0cce2212e632ac4f8632acee52c408e3458ca4e738f885a1c3c616630f12a4ee77aac8588354acd5e9d)
(br 102
(br 123
(k 6 8 0x48c4f9074107b41c2d0f1661293ba4f3b41c344f8855992941a3f190b3129869299ea4a83a3919099a1c961f11)
(br 83
(k 6 9 0x27b0f4cc4fc8c2353a48aac9aa222a694c3c9127e324851913ea3ca5de731de23277232ef4e88ca82773bcaa1c450636efa48879dc9f8883891a9d21a92a22550ab8588d9499e0683)
(k 7 12 0x10e48aac8dacc444aa8da0c33a1a9291b9aa3e1066746e528911f90a32434438ce4f95512593a1487a4e33c0d070b2571fa08831071916641c2c908204891050633c0e4a8d13e23278a1485c0d06ef9489f13e87c94879c44692b998868cf4785a0e229d)))
(br 134
(br 83
(k 6 9 0x3a92e4d8e75313a2ac7310b49e76832a84893a42a0cab469dc275069f05a9554ea0e162ad1a27287d0d3703)
(k 7 11 0x2d4a92444895f250835496a4a5221542ac83b1aa4418832a527a8ad4eb0b0973a87525ce610a479d56604bad4a93a98c3687524666731224face4a46529046a156a54cecaf16a54c4506f70f79da3e818859dc33c0d562456615d0b11a8599c2ccab46a449f9294110a5060688a344d92104790c6781d451b29127a28af44632f710a26e938cf5581c2d069d))
(k 7 9 0x5454d2664d88f59885444a941888a5e9af716657894a7681c2d0619d1a890873b8da40d3643c3b9d4f61099dd9c888af42676ef27694909a6c0d060719e9cc834fa9c3989184a3e578832454110626e1e48ca60627c5765e8306341a26229d)))))
(br 89
(br 98
(k 7 11 0x8323b0f3eca6a6af111941a3a49e1e4989378841c64b2922f114f0f81a749a8ab10648bc64a24e3aa911d559f62b494a45e20de9aa3c3ed37908f1928a78c9de762751b49890bc52946606cd11d548a98c91d7d8489069d2b5e2af)
(br 102
(br 123
(k 6 7 0x1069b894d5e1ab524a42e530f07513e8d20d0a10b2950c64418ea8c897cf431a1609a87a1c961f11)
(br 83
(k 7 11 0x4f441c950d0d23894346ceaab26a509170a70b9287524481ad448a861a2863b3724a41d1b42c9127e528ebc49aa724fe3a474a193a8da7c46a4e91948a8a7e9da6e3f0d216ce22c8aa8f1393793e55d0c8889127e7620c9155c6e7b19125476861565524e46ca51e445194a488c2e370f)
(k 6 10 0x911228b0f14653f1b222788f194841c6442bc53e9d24a164752b66e46486a335b25243e234323307207379f8a3c0c4191948a4ca1a882149d41c64f104450b3d4189d92c3d3f0b)))
(br 142
(k 6 9 0x42414f434de16f1084c650f26ef1859192ca57bc54e910ab3b9263c55ea91f65592629e223ed5e27ca193785abde29d)
(br 134
(k 7 12 0xad08594a448595240d3aab057ce61615a50cdc2164eabe6e1de86214934451e837b83893e9d25250885c1c85d0d0640d569153c6427457aa5ee24440d1a9d94c3c274f70e234a9d1a0ab4ece2a710af7a085510b5d2a34725339858539a429d1a10a47d761729488539ef5314e7bd049ca8f0b3a89d2bc889268f2165381d44d4198c5b7ba153eb5)
(k 7 11 0x9b4648d91b4fa342450e4f95e1dc9f28e873a84de535d46c8dce54749c2c21f112150e106854f95e2372b20c0a947d36571912b8c94785cdd26f707142e9a54527217372721549d9571bb1c648ca4e4a4ab85c3e7a25244d554710394a4423729428b69f43d1aa71e281a4e40c81c3e1628246a17034454e3c53e1231942d5e9d)))))
(br 98
(k 6 10 0x29cf724c2e8b1cdcb3d0d2b7ba0c5053a153419e8972a63b0f26623aa94990925c8eaa506fb08cc0d3a54881cf61e0ef4ba74c11f622506a98eaac19c91089174ee834e83ea0e6af1)
(k 7 12 0x5392624d570d094bed271d2167789e93d8ca168306741bbd2608385ca54d0934890b23234a1737505061ed0b87cf54e13e31a0c3baac478933dd0653c645393741c2c42d0688bbd3a40d0b274931264ad43465ee10a9ca073741e168310640c4a4f68324e321070385a9e1ab5))))
(br 98
(br 142
(k 7 13 0x9d58c2a4bab28e74312e5493219b412653ab30a985c8c3f4f223699548b326e773ec31eba8d60919183412648d4e93723215ac12743cd5e6eb324690a668dbed9a930c760863d759a0811a52a2c74959d32791633aaa459d493c891b1c774ca74b38ee494691d58ec1a28652927913a4dec7197e891d243bd76639a4aea36131f182176fd4a8790f2fd30502af)
(br 70
(k 6 9 0x3c4cd19b2109d1cc6766881c3de32913a24d035a903669373c47899b41a3a1f25169545095a8abc6d9a424f130492a3e0e633a4e12b51268fb368e2d490b049dc255b35)
(k 7 11 0x2b427e57c6576f133457877aecfa4a9821e33d5a9191762bd03878bb43e4af14e81dc8f8ee9ea75e28166ca40738fa06bba68bb4955240c81c3c5f94ebb4e88fd0535047d5b4d3c8f647e6b192063ba1e24d1f14f035dc959a485192424be32bb04b498cd51cad3bd05fa99)))
(br 102
(br 93
(k 7 10 0x11f29b210eaa6c64a690b4ec94498ad25448ed218efb4aa663f3526a2549a9549a9458f926819d6322fd07206a785ca4b9a167e831bed2658c4f51e2c7357dc8d338fc742a95a4a96a1548fab4b5a082558f331324acfdf658c41d073f40e32206a741e1711)
(br 83
(k 7 10 0x1fc8dc2c155425692a12263c7ceb1d09d3b883819250ef352831f0ff290fd1563f1d63a64254b53883ad043cab4952d66a2d4754a48ec7e320994ec94569d4952d617110ee0a63b8cf1f928458ee33c7d119a86781894a22b5222bb8b32527688cd566276889238fcd49aa223d91f4450333cf43f93e46d0624d1f40d1133c94889338fc758e8d)
(k 7 11 0x4d41a522508c11ec67469332511f10f5a92b114388e9119aaa48fa22818ce3ba6414e3e81a457e750ea488958e89126aad2328ea367507520d1a0ff3725c8cb1d232959a4c1dd1d8f899c75f612585c4449a2297222466523ed198eb1d6643442cef1d075948a18ed54236a3aa48e9c4eb4526621f0b4091f31c774c8c723b1f46c957e9d)))
(br 90
(k 7 11 0x1e23c5233d14381a7424d7625c91156730d13527c4493a77858aca8294ce40a68da0cc2695393311f0b21a9290d94a9e06434a0c949d24681a9e3e122a7125608a724a9b20ccec749a3410985d55064f8a7106ef5d8a72ec50ebb0b878bb47ca2ccc9f2670b0ad539a453a0699a361b11)
(br 126
(br 142
(k 7 11 0x284285665fa7430a66bb07512550a349d598750ee9d5f95f0b246296750a124cea615d8891d43be126109787778d8d26226861dc3aa2e46c74a81cd828914b4e6ce75075a19253bca79186749b1d1a5654912363a54a4c94b8919408774cd153b1f)
(k 6 9 0x10b2ec5dab431d5a27c85d5449617414e89d26a4a85f94f414e92d7699091538a0c96160cf034953526b1f63819cea92c2ca714e1d52585c0c224a79ac7d7e8d))
(br 134
(k 7 13 0x484aa424eac712653b04424ea24e6a484c185aec90a462ee3e8884ce22998e84cd1f23f1da2a6431d66216835fa34ca29c94884c76669711f4b95214f2947e0629e46c701dca633c8545a595219e06bf17e2fc81a9e322fc81a9e16bb3a8c72eca1a7c81a3e5dd044cd362648fd05531d13743d664cca3a3b1f5fa342ee528ea2290819d7e9114ebb81c2e4a9d)
(k 6 10 0x24c7512e9d1338891928b2314550c774a8eaf18f93313348e8b1f4eb1c9fa126394529cb3a563e23d0729e1621260a4e6a23f6312e4ea4ddebb))))))))
(br 95
(br 90
(k 7 11 0x13f3d3f44a50641d3726e87a69940f7a998d0338881aee6e14a2bd1140cfb151297b90393a0e9bbd4fd41a3c26337319314450e27cbb949037e88f13e8b1039494d5744f8c75588a0c8190348e522aaaea0cef88a1e2a9d272459761165340d4e1a423e763790e31abd1124e0d355839719bbd493c0d070d)
(br 78
(k 7 11 0x14a206a5a8c34fd27a17c7ba0c91cde6224efda0898bdc439ef098890749c9f10643aee5226e93bf63af50bb51d5e1f50911ebb50881df49393e87a94819377ac8e521c4a9aba48e92652a6175deaf1de22cba4dcab91a863a24698a9b4743c22c7f2f9de49c45d0cb348ce241ca1a76f741d543f90e1fd6620f1d2921ef5da1c3c83a87554199449cf741cbe77a862315)
(k 7 12 0x1065dc344d51d6290f2edeb09086a7d0a21443c8347b1454cef3188541a955f1507d478af46c21d5e8f8e9073dc8f88357a0737868ab4240f7329f5071501c556478cb392255f1d6289aa9a55841bdc4fd34ca7d0ca91c748ea2a1d6a30d1ee86a128d7aaa43d448e823d66a8586831bd50315e830852be722be3a5dcdd1e05f7aa3421cea57b1556fd)))
(br 87
(br 90
(k 7 12 0x22e77c5445e6e55bf453a268f8a324cab83c349ea1a8990d50d137b915778478459f5564ec54fd115aa95b2ac1f66a52c66730d838fd435174a51522e9492922e2b331ea40dfa45e1a40c4253aa122f518ad1c2061749377d362a45dfa51d1786ce66e831ee43494bde2643444e1a9b8f94b0ab2762a7e82c8ca30ce61a83838ab77a7c0ba4c6235d2122ae233d7a931052a3c839bca62b0f)
(k 6 9 0x9d14d7bb144ddea22a23d531d62c3c7e8838639ba762a0c637cddeaa112a127071263dbbc4560e77a0d3a1de8343d1d1373bc958ec249ea1e0f647c5d078eaa4a0bf58aab))
(k 7 10 0x9c95a4fbdc4f8a92744e9431583827d0a88a0ca17bc64ab2128e8a52b49d8a8a9093a86834fa75eb0f10d8c90f2328f7b89d1194ec55de41c2762aef1fa09d94a3e2a4a5eaf75087e93b0722aef5590d26c9f03d50f377b87d29af53f441a6f0d83a3c26e7d47bbd6abb)))))))))
(br 99
(br 121
(br 102
(br 118
(br 85
(br 129
(k 6 11 0x48e6e8318a1268d91afc4b41dca5a86a09ae4aa94687f125a0aa44a52d7aa629b85f3fd4f92a353a3d4968ca57d1b2548acc2549d236225dcc32365229e7b29e8d30e5b07)
(k 7 11 0x9b89a7f17e48e6e5167f111267abfca794f0b3a7aa417cb3a7b16227fc6c3c894a3a952a494a3a8d9f8a7c1cb312e5991d839de5a2dc25c91a1cea0d6bf2ce4aa90b392a344fdf625b4f83a542548d83966c58884884ec9435cb51ab341deb0f))
(br 95
(k 6 9 0x12130a344852d8ba227159a7462887bd47bc45529f1114b911838770ea2ac44f644495a770313b62c3d46445031de62c3d7699)
(br 125
(k 6 8 0x62cb4468f71123a88aec93a365992146c9fc4552c30566df2d8e87ac5e424ec59c84518a3838953d52e59cb61e2cc9692e59c3e22b7)
(k 7 10 0x88a4c494ff49bbc06777bfd26832367b89dd7d2f53e064851b7facc5982a64f2b16e4ad1b54cde224b46b11635adc2dcc327e5abb83a5c0ea97418571d4f62227ac1d3e3bc9f5d88322477a5c11b3b9684ed2a83236522768312a6b0f2bb8ec1d6e12d4baa49129625aa99da35670f))))
(br 123
(br 91
(k 6 8 0xff4196c4f8d28b2cc88883c444ee0e5b419670f12a56896c1cb34691328a4b66b074cbc424d1a44c4ed0625a6945c1e2241c49c4df2b5)
(k 7 14 0x1113e478b14bb020e6e20e26c58891a11b290699691a62c460e11141cdc9dc1c2966b09b9a58a3f91a839ac4df2b507b41e22a91235a8831ad1a548f90f94c6365d8f71162afc44c22cbb9ac1c11325222948c28546acd42c318a548f1285761ec27e6a4951162aed7e99))
(br 98
(br 85
(br 124
(k 5 6 0xf529f111271311a4f622235eb0f041a64a8a36622fd2328b0f4de5303)
(br 136
(k 6 9 0x8d5949f06146afd1317e44d0611abf25afb44cbf231fe9b87f93d4d6133f7d84fe128d5f9ec25a814e8879841ecc2388611fe8f0946acc878692048d968951fe7b14f96a366707)
(k 7 11 0x43c8ba1f2d262f507787a647d8a8a360e3d6361ea498ee79184498b341dea5120e24e466984cd44c52313a58c919e2ff46ace062fcb38783d52d46ace2611346cb446bd60f2921e152b316709498254d30924659c3c264810d68dadc1e5b1d)))
(br 76
(k 6 9 0x1f25496e1139da36835188e9f28f5dc3c8d87724683cb63a46d2d88bec7f9f228aa32a62209da0e22a311e4b50ebb87891a0f1113151be606bf)
(br 91
(k 7 13 0x8ea227c887a5b1d48ab412a195131d7d9e243df2212fb0d707109598f50d72d8391741d1d12334a3b09445f74f10934cfcef0b622683cec7ad6cd628288cb5f70f46a8c223073e5095a87ca0e6b1f2bb879092531308d96c1de29f)
(k 6 10 0x475113e4a9419770f10a41d76f11298387b41e2209a9a6268b1770f13589c6df2b507ca226b2224453a2065abb8786b11b1d446121ff3547529444f92528ea123d5f27fd6e36bf))))
(br 93
(br 91
(k 7 13 0x1290ef1d103151839df2d3290f7abe484843cd2fb8e87f8be1a60eab08997d564bd1e2222212730e0e43cef899a65a9721e25a6983aae529526a1f288bec8ebc51e47441d5711157294a84a63a690794a8fb44ceb114bab488a0625e1e4b62625a9725aab10394bc60e43dde23b0743c90c45f69920e1237da0e9513e8f88896a443ca3c89a25f2b5)
(br 119
(k 5 7 0x28c8ea8425a97879f624c81a8d7e11383cd51d10f9fc954299)
(k 7 11 0x10f4a9f2ab1114957e990995fa12819117da264449f2660e2d4f11550972d3c60e24af189a64f9a89fc8da5e83878c1cfe12a56becf120ea1618b525aad2841139fa0f114a9c5562fcfb0ff5fa262273f142ff7d889cb444cfea183c848682dcb4a183bc5333522628496ad5518388993783a8456942fb6191125a49543131112532d4b8a8cd5430726a7c8a18ebed3327)))
(k 7 11 0xef236a12cc4ba4649df2b51662272f236bf11b59bfd1aab12d4a92d4b859bfd563fde23e44f9fe8323d6ab70554192e20c935497e0f7112227c9fc0ee7b1762224c8ea4a774caa4498499ff1daa85fc464a02fd3e6283c44f97aa355625c9f2ccbf07aa0675a8881c94819fe89a0ef546aae529d)))))
(br 122
(br 98
(br 135
(k 7 10 0x474d2911228d10a5a8a7acd07425462cc8954ac44697e8d8852342fa25f62248d35854a245a93af923a76b050644c6096a6b1da7cdbc889daa7459111524ec744ebe4ed5da7c0ed96a34f225aed6089ca5a8d5a876a25520c140c7498c4411b3940be53aab)
(k 7 12 0x29ca91523e56ab10c13e56a0b52fd6c4e56af923a76b04275f2bb7d83e93af9122c12b65d97cff5fa7c4488d2731d4444e66ef94e8b32529cbe56a41469226829ff4b4e58222552ab14e598b5589053e47ccdc98bfd562fd29156588b117e2faaddb2d8bc0c96855a362227ab50fa46afcfb4b5622ac989829f0fab112759a360b09))
(br 118
(br 135
(br 84
(k 7 10 0x15c96c742ed0a1068712e733a8359124bcb4fa9f09f4750e4893a20f2d3e92d25d074aaac0e72d4a90a083839132d3eac425cb3a481ac8759c96a246d1d27e8d9467216639944b0912438479ec972770739ac65a8d)
(k 6 9 0x2c48392d60aac27e0e41c83a756229d832709dcb5461ad3a25c4b525a8a756250c9112d8392e9d5589696253a1429f5b29e5a911394b4be9d59a344b4928b396b252210e3ea5c3aa4582b7))
(br 129
(k 7 10 0x12716e4696261d7d2f16226e95a5cb3549830520e28296c1ebe41c2a48d96c5e9e2cdfeab041a0eb108bcb51ab34290720eab29c22f2d46acd22c903faacb14e82ae2f2d48441d569d4688bcb446aad52bf)
(k 7 11 0x1832b7faac167432353a54afc95a4e1533f888a88833aaa44dd52ab15260ade2efb05498288cdcff55859bfd9215691122b307b479061072b187374b8c359aa429c1263d9bc8353a7d0ac18286193ebb18646acc3f91aab09fa89170bf2d4eac44746fa788d7f9622b67d4f8ff27220e6b3f61aa5f71b)))
(br 88
(br 132
(br 163
(k 7 10 0x829532d15630841a3c89549f43d8fb5985f9cd2e49d031567308f39a5caa27e59d253126e5fd3417e73a6cb5528d15217ebe9f93724efba687f2068d0fb2fe7e1f69aa93d85bcb50d1268d4bad40bf0d4b9669d)
(k 6 9 0x1314952707b828b30734b8f42de0a1fe2255469594453a23449a243887146a5d6b3d12649c93a4e0a11a8120a5f88d5491749d6a93a690f2fc7f13a96aa6b227441e922be7f9e83d2d4fba6a362333))
(br 84
(k 6 10 0x12520aa6cb44761e435074152643486c151d7f90f88ccc2750d87a3629b1746c56d2e5985397e7d9ec7da5cb3acc3e5b47)
(br 90
(k 6 10 0x96a233f41caf88b12eaba8a3411697112255164b87347aee5ab72524e887d0c4ad1e83ade5b0325a25c4e8faf912e8da8c6c4148d5352e4a4539f72d7ca0f27)
(k 7 10 0x2e9931b21a87d0ca080bb5fadc3d03b48a1103a392c9320e38b26a28d1f2a896b12e939484bc0d053ec7dc3e8e40d05034aed670f44d0764c9c43e8e25b03a187ca523ed0fa3cb64e28e3e4ba7f97c41e6e5fc0c3fc5d9383d96655d1cff46c3ea29d))))
(br 93
(k 7 13 0x83a144e96a711075087d255f63e5075a9fc4e9f212d42a849d2d6521f47ca74b59ec9c83aa4276227c87cad4fe20e7554aac2154220f0554b0c849214260e42626549294a87da2683c145092d44be56ab721e0f930e3644e5aa14281f64f0f26b1b28e5460aa6a521130fa99077ccb522167053e487d0c11f2d87adc50444d12f94b94d25af953c9d6ac9)
(br 83
(k 7 12 0xb510f6093a3056b3d0f94e894cb66aab09ec6e0a50883a532d4a83fe0a7554b0c414f923645c9d6ac905abe6364590f27b1b2062b70f9e90721f3d4a5232d08b8784f52d599f24bd4636b564857cbe7921e3e55b99883ca547103a0bfea29d28e7fabe4844bd44d2b520e41c81be4ce38a45562072d143212227faa49692f82c25868d)
(k 7 11 0x2422dc59a365a2acb3236bf64a442cc33917074688d11eb781883a2e4e0bf7c9662fd2e8d49e36b508da34839f3275a8a9153110fef90ff151879037f97e828888717df28d10303bc0ca13ad44fe4844b89744ca5bfe3610f2f0babf3fe075146ca5569d))))))
(br 97
(br 118
(k 7 11 0x25df653c140a742952b382cec152b314ec182cb49387dcfd53111062143fd1aa959841a160e4650d64bdc25e8546992192857f82a50aff7d8ad1f6851de4b89fbbdf69588c8493abe97a0e29e7fa341d56683aa48893790bbd564950d1275387511a855984aaac44922a777c859226e29e4e77cb44b84b4ff374bd66a908d5994e77b060b03)
(br 86
(k 7 11 0x88a5aab3c49a9033a8f12350b0d0a9a88ef49e5a608c14b55149de24bd274dc419569bcce1210a9bb0637050aa938c93f931469331430d083284db0584ac444612969f6425423fde220f370f948aac4cbc61a03bc6ea2a91314fe6e839df2d0ef3dc242de26f182aec5994e2a511215064b4216328344c5d9623a8c11d4bb9acdd4278846bc592f7)
(k 6 11 0x4de1224aef968c14b65222222294ace372d26a40dfef10ff99c251a14e778ff8daa4106ef368b7968ef2063f845cdcef99adc19e7aff46c256240ca909194cb49b87b77c257705)))
(br 127
(br 118
(br 129
(k 7 12 0x515929117e55848e8aaabbd9246a74234c555b0421d624e85d8bb59c3c87a467354829cb3a8a3459b245d956235670f48c94324bf9585f96653d4420ca7a2aa6462745997e39951157412aaa411ab38793964a464b0d16e235562354e43cab2468d0b748b25662ccab132a95f84cafc2554591aac5396e5d8276967b55b25df2116677825caa48967255155211b2916e7791aa0cac53cc58305)
(br 73
(k 6 9 0x1a4599de152ef29c9a98a92ace322ce0a9114e4946959841ace3211b0d4657ef725611aa7042a451ab3152ef918a912aa70854bbbc1a50ab38c846b0477a757f21)
(k 7 10 0x414c915a2de8d325661224ab254f213042dca7272b3489822c4a72fcb34e92341c7b122b354887c951d3044a8fb54c86927708b77919598a7192b39d892a1abf325197b8bf25286a32b32322361aa7059aa64b4987825c7b5faec25d764ecf6a70f729d1a14f3b8cacc7d87b2ed7e9f1de568afa351959b264285)))
(br 98
(br 73
(k 7 10 0x915994e92c645a983050b39e91d60882ad4c13e89ac6491c74609670548c6c9388ca46ab3993d58a224648dc8e3a1626d16a36c8c53b043691ab382c246089e99cc194848c942ae0e5389159cd51a16695c8c0d28da8c1c60c4e0af1)
(k 7 10 0x2d4f10f14f96658c2446c5abc44f4f7093053f051664e905475522a5620957dc244abc56e07346c241830f4251af1559dc9a91b3c6524953216b2558a147b887034ab53eb51329da282d4899ea7c9d10755a4e2628396aab39a36131108d5593258846ac49910946aac91928ab24448cb3166f1166b5305568d2660b03))
(br 130
(br 93
(k 6 11 0x1564f96e3ed0754d1483bc47d9df090ab34a06549e23ec4bbbe12ad1e2122c95384ac440bf3d58849cbf3d4fa85f64251b2c57e07d84a5dde4a60e24566b5)
(k 7 12 0x48a064ab0459a06b507d5a91341cb346bc48d8f621ab52b440ea28d558ad222b564824636a8ad455b048e95a5451af19495142427e12ad0693d90355822e766964ad67aa72ba207514695d207513e8bf083a8c4c2fe7a3ec6d035a91d091aa68798923a4a3a8d1557d9dead1313e85f9cd1a1b4971cd5b470da4b87d97e2fcaa24cbf369cd1a5acf612b1))
(br 134
(k 7 11 0x8344c8516689aec43e261ec95acd06f711a64a22464849834381a9c2fc54aacea28294a224a606ab46929475113dc5490b0f24659c0d324fd2320e7d5890323429e8b1964a743dd3e40d4127d6e3dc5389f7b9a62240c88a7481a9cf746890a9d1113a5988d50d4f0364853cec9fbdc53c0c9ec2562b5)
(k 7 9 0x424f155a9cb12ec90a1243cfb99c445889d16677c24f15da848193e5b89d13e5d8884a5229309194c0c84c451a2cc77899c0d069d09181a9d920da4e91a83212ef0712746d23612bf0a711abf849cd62b5)))))
(br 132
(br 88
(br 98
(k 7 12 0x4152323a23ca32dd2382cec9c9479393b54cb428cbf2de5a17e47c8e0b031054f56a9324e20a8312d7d91a82a8c5fa4cda24c49c9d6a4752323b3b11b1130849c742cce23e887a0cbf36cb55287126414ab27620cab88c3c1a493a3a22bf9885d16ab726e1ee0a87913558895f83dcb5f7119f95911b111271d838b508f2fd1a56c142368e2567d97f47ac895d1eca49e0b2d29256c764673)
(br 90
(br 57
(k 7 11 0x9ba1f3d24e40e6f4d0b749d124460e50d4d126a6a228d4f52e43c5f90fada5c284be4797f232567dcfc1fd4e4797e7dd368f2d29a206975368e5367a23c91c0d1b0d2325350f49c5fa1e93d1d2e49c93c4495ade7e2fc7d24f2d0b649a364705)
(k 7 14 0x8d1078ca474d24624d3f1f72320707b29131ac4797e939f747a6cb49f92791c141ed123a8da1df651de754e92320655c451a4dc49cef32a74558831ae068d1de5f9b69a4fc5ba5c2fe87231132fcfbbd897a1f5b8c85dcfd6e93d645489f9ac9fa0c3dafe8693c44899f651e3220cfb2fe8693d365a25b3f48c20683adcf44988f2fe074d868919f41ee068d1520b796a0d2e499b60a87))
(br 130
(k 7 12 0x919549dd1454cb4a29522a9f43ee46498835b9b4398831267336877aac36952833ed1c3d9494754d1532d918a4a5a551f6598f6519b44797e4fcbf7dccd0e4ac8f222fb10288926bf1f64797e2dcaa24cbf36cf49585196e5597e261fd3f7d825e4f2b142fb479514657f4739a340be47c8d1a5b87b3e8438b739a0c4596e2dce6a125cdaad)
(k 6 9 0x48c93554509d525041d1cf64b8a9103a3a36468705f20e324688d3a88c91a50954444f625a50d5545918a2c442dce72d4bcce3aad))))
(br 98
(br 136
(k 6 9 0x8e95aab15a9f0419b5465bcbf2d53e48c17c9f9fa66a3985568d15a5a86d2d51a2ec48e2620e6ef74f89d0c28d0e63ed76989673d1237d89d5fccd5687)
(br 130
(k 6 10 0x4a8599e4c1469dc18259d1d2346c0c4d4609674720643e5b234692d4a9a4488b38e8559dc9596677c0d1ab70c112d60cd52334a7c4b46d918911478997e8d6096693)
(k 7 10 0x1565b94425e83bc4919cd5677091a7cabb78fb25a9f9382cc6ba7a8c2d6769f14996aade26915628d823c56a13c91c9cf1488839829f17e77aace6930e655846adcee43c60becbf48c399772d0879cc48d2a44aee5aab16648cc199adcd20d2ab2fc608c12cd222dcab39a35271d)))
(k 7 12 0x2b413b49bc5eeb5054bdc2e817d6e6996aec5584f87b41cd244cb53d5d9cd6b1104467aab0ef9e83aa5d3d5baed5a4449314249a23334ec7449ce62065d23295081cdcfe77ab45992e8d558ef27c7793e25e3ab70f61365a1d4599a67a3ec5ba5c7b0f634cf4fab513f4bcfe0d297778ef5bab57705)))
(br 137
(br 98
(k 7 13 0x4f9de9309d926b52adf28ea0a7d0c18e90b0f03ea7d6a8c88d928a2ad622f70b53049382bc43ed3e304fa03596eb741156156792a4c143839976790e65da44d31d2d6918bb2c4ab1765595260a1cb7052466090748cc13e86f2dc839069923523298789f16e2acfa2cc7d1669194a3454d2f234695581828d919a53f057889f106990f1a0859a466a216228d11a5aac5ef2d)
(br 123
(k 6 9 0x835891a3e48d48854848c1d3e8d0872dd76c92c65ab50a91228d879922144456f45193355690f1765f2cc8793e8316226a937c893469f46491a4d4837ca456b0d)
(br 148
(k 7 11 0x10b0f0ef2de42122959683faecb77890f86ab446d5a0c9a8ac42b48d5387f3bcb716ead5da465a24d8249c49adde30510d4b49d2ee1e214a1192246a746cb48d9e293827b04a725eb346a4d22126f943c49bc44ee1f0d192305074690758cb4fab5)
(k 7 10 0x495395149dd461f0d21e1575146d6b0513a4845bc3cf18683ead47788754c3cf1828509f258ab416e2fc3e1a09383cb5927cad421f0d0d32d4886920e9f2c4fa1df2d0ef96a64b10a187a5ab756c16a2bb))))
(br 142
(br 72
(k 7 10 0x25a2cde2a715627cb75da548d92955894cb44a65a4b5deab28a286427887da0f2996add76ad266234ef509269d091cb49f16660a4e0a16e2464f9195bd14d33b06f5d9234c899a2c8398259bec34aed6f2d87b14264286c5a29a61e41d2641c12e2adde2b976b74a877adca707983aecb362c3e5aed)
(k 7 12 0x4445d93b0d24616e54a4e6e4dd2701d5524e92aab91bbe227dbb45682dcf254ab5761de549773b15277cb477953114e8a91324e95260cec3bd3a1542ccefa29d49554c444ea4e7788c9de9d32877a74ad9764fe867d8adaaddea94acb5da2b4a30ef46aac17e7d97cb34caec132bb96a229d1769691106b3bddb2d449114b566a90a996b058b0f07da5576f1))
(br 118
(k 6 9 0x4b49690a62c65072464b52e29c53a4d83052864660e608b728c30546fb1075b94e8b0b727cc9839534baee5b0f25a2dc4baee1e4951a4acbb6488d97723256973060b03)
(k 7 10 0x2521075baed257c90314e0ef7cc3d075dcb592b509913ef121e81a6a1670f232fb41e5a8d94b14839667784695a4de5b2923624d923053f3d5385bab42b6a241e5225cb39ead49ba0e4de523ecef9ecb57620e4bd672d206b725e9318248e5a49a7d8b05)))))))))
(br 127
(br 97
(br 118
(br 130
(k 7 12 0x15747c7da0e2cd5e28b078f89593f4513f517aaa429d3e2cca7488af28b1f56b0453923778b32b4bb11b598754bcad521255994e9111aad60c0c29cb30719ac1c3053e64c7e362ec9b17693263031931f91827c9b22d5a4a89b27c9712eab3e9531f12e4a8569e4a9305370318254883588c159a4e56fd)
(br 125
(k 6 11 0x11f2bc8c95e5146695335156948912a4cd9aa563e334c10ada3672a97ac6c56856c7e6a47cea11b4dd7d2942826a9cc6d2b4fd1a57ca2a97a8f547caf15a5595e3d51f54c6d2b21)
(br 100
(k 7 12 0x1663d5371b4641065994eaf8d81571f29cefa2ca50d15e3384d9675f2168b2581a441d55a494819d522136539570347c2de06914a84dab4af11bafa3246d36b342c844950a22c40d367513685568b31d51afd)
(k 7 12 0x389fa75609213f52aa707e9d582b31fab10a252495c0d1f3aaa498a420a92156246c674994f259c88329c81acc4d91659ab4ea52448c0ccd29cad94a342728510b210855492afd335263f63e3f49192f1f95856accaf139838954bc7e3719046bd6569184f95a55d25514ea4e52b237e849582669522a4cd13983a56331f3d63606746cac549831f23e95c6c598549d48da55365254e77c8e06ab))))
(br 102
(br 93
(k 7 10 0x78a9c81aac8fa327d91944556951291f6f9488fb1faab4aab441e2223ea714f194b91b232fd44453c0d5614f0378812f3590c7c90c45f6991198890749c83a9afd252ef408fb49c55d1b2f8554b9514a60f19053cf6465460efd11283bbd32a1)
(k 7 12 0x22c4256e57bec918f12bc50ace529309ea644a90a2451b298d88fc7433ca446a92819ec264752367a2365281c6e461d4a58f68d15e81a65e228423f352a9033aa648fa063aa4444632951428891b41e3e819ea1ec6791a3556a71137c8832522531b41a356620c50acc26a94c6c7b46a9e4645d1948c46acc1ea8b94c4de2f7))
(br 86
(br 130
(k 6 9 0x3c4c124660de4247098f9093c47898240d1f849d6674d0af78b24508b38188b8f8918f66112a459b612b124648e0648c45c7dfa1372311391a0ea17891f206254918f9ee12bb)
(k 7 11 0x46488a3eab324f104abecab888849546d08326e4683d1542bb1194a8919551a48c2aacd42b10ab48e3e3260610950aecf7418f789891a3481aacc953c34919927c891aaca2b263e12a4caac266464f5f2a15d8428399171f91a344595b59a8481895246550be8b8faac4691642b25623e4469358f8f923e89cd5432313d8d91f91b25eefd))
(br 122
(k 7 10 0x7bb242356223ab113ebb40e0aa92067bb0429d1a6088d12abb7dc8444c46cad6223683aec11bafa5d0ab116246d4e8d64bf420e8323a7ec4d423dd5229d0a22644d3915b284cf1d11d3d95f33b2666a722e1672989bdd1af1)
(br 126
(br 74
(k 7 11 0x3094f1d0559331d53895a733516352d4f1d3ac8c93a9624cc251454a4ea594b53c74ea07395a36a5b048da96a74fc1420c50a3e7591bdc1514cc8d422471f559232128d8691751661091d16127523654c4d90683986475182aec2be8e1ee8320ebb8c8833dc9a97625c8b11675264516c6ab8ec7e4644d2328a247458e9235dc7e0ab1)
(br 66
(k 7 11 0xac8f950891cf53229647e369f82a9c599f21f226cb33aa8499918b364bdc14e974c85453d4d64699246f950846e7aa904f5335191a0ea18288d9f220c2f8ce9b91a0ea164aec4b942958f741976142bb059d5d3252d2b8ba0e321668fcac25d4241aee0a20a8b28a832cc2cc838d8778fa5d92b1)
(k 6 10 0x15323153050c98d87581852e3b2324ea5c1448e4ac98fa9c9295514339918a72cd92f705547d56117264ab91aa419d5691992559280ee7b22c9aaae471f247033a881cac8ec7e0ab1)))
(k 6 11 0x5391f57551548a747d821f4bb176a9306060579272b8eccca681ec972ae9b330b7a2c8e3b1f8481c6529b3c5092128daa440d82b31e20f647e3b3346e12a713329248e3f1d0509ce7b2b84ac51b05))))))
(br 85
(br 129
(br 118
(br 124
(k 5 6 0xa78dcc4a1ca49cc7c46875235fa245824e44e63f411394d9457ec8d3b25)
(br 70
(k 7 12 0x11f3bc54922669290a9246a325283212a890d043d5253dc3d3a123058dacc46dfa4ecc42565554853d4522273551229593124673254e9411f4aacc5fa4a441a572566c8c1f4913887531692266accac2b25599c3c49966919287d4e54725290ab482a45dec1)
(k 7 12 0x1214951b3aaa4ad262329ea1834347e4a9d2543f4cd4a9232cd52224b34e87d2b49d609144353a3be42495fa13653b0454922609394a5251953ab387895a62fd23e53656a9122c18285dcac3169ea71fb1f14e8fbbe460f260ab43e91f494eaa907554cf46089528e8f9d55253c29e4b432871f4e9de827b0959289582891c953a49492c8c82cc5fab1)))
(br 98
(br 124
(k 5 7 0xfd3343367aad1197e93a0838ca649d66aec246fd98a524bd433f446b367b0f)
(br 88
(k 5 6 0x8d12ead27aa90ef29c839ead492895c8cb38c8a8c1662fd)
(k 7 10 0x12a599830519b112320cf318283ebc4cd30653770f21e49d8c9192d43ba7af194919888779f42cd4d56a6ca6a549e8f23f55299829ec1f4cd908b51124b982f19485acf4cd888991eaa6a6c3bc6b3ea5c5a952b315ac182cbc4e99a3d4b509d59a46cd3c4c19490910f59b3622256972567912b848ce2cc671e81ecc4f2f113db492b51e123cad42ccbf3be5644d254d8732da67226778cf3134b060a8d)))
(br 88
(k 6 8 0x11a56c142a28d82846cc5eaa921a1f3517aa7464a264ad43419192354e2473d415deb512a4e889cc68e1f2bf06156acca7246ef9e882cc492be44e8a733c8e3efd)
(br 93
(k 6 11 0xad1fa9d0795a93af52467d3347e85ac34fd448fd29c82bbd2f2f15a5a92e7a99a2a3314f5fa6913a4a85a99a4ec644ebf4829054caa5063f44cb354e415de7b05ac7dfa4a45ac659af9)
(br 83
(k 7 13 0x13da19de50e52753e4287334eb24879228d122849823248d1d46491a914e8c94a51911199a5260d0d6b0d0952456a21260c64ef5691b2a2f10b3a3c251b0513a1f29da889d0f94ed451af50ea568b5275921547919ca090f7ca7487a0ab524698a0a7cab67afd1065689e9fa991068d91816a7b9e8a19ee528d59929465f2cd)
(br 78
(k 7 12 0x19b1132444e1a7ea4a450336a2b3304ea888fd19a7e9df5519b254c891bf5932f1ea21a7aa6ca0d0cef3a84cd070d3f4ef23f254c94d8893347c99a3f0d29afd649ec8f90f99929247594245b666888b3306525512330492a26a1ace5291869fa0831ed3392acd9a485310f698ca5ea8d1fa4cc4dc7cfd9282674189a3f3943deaf9)
(k 6 9 0x1930d11a7c90d64bd47c8b564bf40eab5336822341d49146b060a3f4cd7c84ac9160c1448bd42ce3649582b509159b365293)))))))
(br 141
(br 102
(br 124
(k 7 10 0x5696b3526a7aa349d041c648d498b51d49aa34f553ca42b49124e6b1f05524441ad48fab4719a9fabb048a9c834652657a3e4d5eaed03cab52e1e5264e981055aaa3351083498ee4d63e794c84fcd4a4c751ac5)
(k 7 11 0x1da2531153d0c538af13b117dccc6294e3ee661ea88aec88a3a46a9c88b162611aa749a5c27d762358a11b1994841c65da8ec1c4f54e1f6bb11aa750846afd272312246888c743d51b294e89d23a9124a7a9111499aa22719e87b94a354e2049724c0e33d0b538cd4ea4461e275061763a8d62887a344688d46522930566730f46bd5dab3))
(br 118
(k 7 11 0x15ac12cc4ebe47d095aa6827c8c148e3a25d391debb3e832a32f912e1c56660a3522931f22a5393e92220a4d998f912e9c9f49149c7c9a98a13a9b9289132493778a90fd44952c50ca226aa3be4a9d4189f20c9c953074aabc4484ba6d2a27343286952352223a7ca6c9ca349892e5d87d23a7cd0e72fb4e8fb4749f2863ea448ea758220c474ea4e51ab30b34688d8ebec4a93e4693516725a8c1552f5)
(br 98
(br 84
(k 6 9 0x49bf53505d9ec4449849974752bdfa41c971067b27cfb05044abdfa20cfab128e415234994188875415ea3042ea255f1d)
(br 93
(k 5 6 0xa0a3a930f95a93af511d4a912112617e89524d6a69)
(br 75
(k 5 7 0x2871d2b51f11a2b56a4ec441f25344e3e0d6752931d499f42428d4e9fa608b12356af5)
(k 7 11 0x4495efd08d599f23e5127911a2ce3a7ca7423a814e91f46926c11362c4f94163e23284cd51d08d60c14d23e50518299ab71d579842b66a48c938e88fa7c9924c89246449e5fa4a5113e4a19298992691c753a14f3d1eb5b51c3e6271f26a7c9352473d8293d889856a0fa9b23a891f28ea743ba3e8d1138ea4d834b))))
(br 122
(k 7 11 0x58aa4fd105498a958882992912a464bf5767d1f2828a95890509753976a1b2454ac67a325fab5122224b125dfa4f42c4e2974e56a0ceb154a343ecea1f7394688d8884d9527e9d44e5367ea04af9fa3ed0f57e728d8e82ee53513f447d334c6228e91aa95894326c9ca35f29d)
(k 7 11 0x1de9d2ec26cef4e976a113b1104a5228d499418f8f913ab157ad44655a1629711956aee122b5821233eac48d5488d23e46a7a236ba4ba9c574a93eac41a55a20f1f24cfabb5ac144696a414c93092e48cb3284932bca189789d1d6241d2313a5a91d30a4c5a89551cc22d67a695d9353e44f56a92b24608c149c163efd)))))
(br 145
(br 143
(br 132
(k 5 8 0x92a8afd24b0d1fa468a756c141f695a28a709746c961a0ea58ab411a953ab349d2aeb1b16931d)
(br 120
(k 6 9 0x9eb145398a469314f54556c1429e4a14c5f272a79ab343a89529d3e5d9452b453a7c53aee0a64bf4a58a78285bd2c77d141e48b9c889a2bf52a28a3aa9d5a1263aa543aa9d9b1d)
(br 156
(k 6 9 0xb13b5351f258ad44699b251924685319c7d589257cd7c4b8b115a8d2f846b354e2c52b071022b4289da58a54254c28d458ad1029512a8d3c8954953b1d)
(k 7 10 0x98c9427cbb98d34959598e866a9e7a2d48eae2a69e40eec58eb0429c958ea76634b0ad27cf24e8a727d8227a3ba64c5b1895264c59588c8a14aec261045d0d61bd9de3b4516218a7352c2f8fa34a5c53b353e2247d2551326a92afc4a9f24ca9d762d59351))))
(br 73
(k 7 9 0xb511ac516e4c86746b3446bb455dda0ea46b049d62c744688d0d246c156a2358a23aa72cd9af1162434cd11b0547666334b141456eaea4c758b0917e3342c6cb2b17ebb4758a33458ce4829632b2ee7a23b4309dd2cfb0716613abb5f88e9767d83d5ddafd)
(k 7 11 0x3f41df3d7e8219829f21e8d788fd234cd84b1490a120569ecc21ece73d7e81e5324895b3d1068d66a9c29cbf9eaec415f683856c249d3b484a1ec5a49213f5390fd2b4d261212839cc9c8c53b582316428488d2b5e349539dc6684ebf5620a98699a3364a9d99848a349d27a1e53246b354e3c5092748c890a12835bab41560e242998cb348385f3e912418839ebf576a1)))
(br 137
(br 126
(k 7 11 0xaa8909d7aa5c338972253a2569d89aac46b0725c2d5623d592893e6a2bb0f98c8791f261988829632b2ec3c93aab8793060a55e831d49858e831d7a8f912a44c74589f36957b147c91d07d1e56af99c8a6be66222411b394498298c75e2545571634b1923c93152d169713e568c58eb060b1f)
(br 120
(k 7 10 0x48ca5268fa344c4c18fc742364a5341a577072ce528eb3423ac14687790fa8a354e2dc4bbbcb52b577051293e84aadd9a2242256e958e91f14e2a8cf2946bd4668cd408f54684b9f4ad20e1ea83967414c4f224d1f60a360ac5)
(k 7 12 0x1929d2345a8236a29d0bb5b88da8ad6830d2227da321d43aa64b3a091acd1f63349d1d6823ec2256a2cd9a12f514ed051af5044aed291ea9da084eccdf71d22213a66c4499a08793052533466bd51a3d4af09d7aa35111417a8a0bd4af99bee3ac505d93aa18e85d9529d0a950d3a29c695acec3e53aaf8691d4a4f96685daa4c182860c148e9827cabd8a23423b437ca745a952b12ec8eb15eb0f)))
(br 125
(br 153
(k 7 9 0xb113a46b149ab36230919a445ea2bddb0f0c5578cd8895d7a859a0c958489a92a5dbd5e31d2221a66a0f646c458a2828d2be5dc45ea768754d476912950c176854ada750f68d4ebd4a68a0b05ea57b163b21)
(k 7 11 0xcd0bb98bd42be52ed28e2a4305eaed316871d17627e87ca58af118a4156226a08d77cf622c51762cd8b059592b8e877c74c58fc245d8992348f9ed8a12aaf182f57689fb14ed0f5629da8941846a3a8883ca35eac50892443da7427687d6c7f2a93a8d7abb56721))
(br 149
(k 7 12 0x8e98a78a24669fa9e9420b74489d3dcf5ea19a34c850988a0c788d241d4221a83243077a921424a0b3623330b70d2533e91d3c462c248ebf5124750920a768697e9851183a4c3c56a6691d334f519b0f11a8e941475263362221e8d7accd3a15b091eafd5891d3352109d2dca906b5b8f68d87bd5da424476422c51d2748d84909669e29308d8792143d06f50cd9085aa349d24acd84c458ab3)
(k 6 8 0x3d45696a3d51166cd47ab14668f554888a258abf14d889921ec978482b52f05475e31f1054263e888f519b354464307)))))))
(br 93
(br 100
(br 126
(k 7 11 0x819064e53b89a85ea7d10589a4648d13459058d9074f92344c398f6b34c92326c8c9474ec3ad164a55081a5cb392bd418eca4f60a7d50a14116850d289043d46261d4871ed067d4b8f51a54e2266948c81a4641a145456e43a2536b51361d4854187c9d48710a7d8983e97ca726ca12262b6635f9361f5068591863246495f2751064d94d24a41c8cf95fa1c4b8f64bc7ba6883919f6069d)
(br 90
(k 6 9 0x244489743bc9b81a744fd074aa9a11f48a9c59a6e7a2368547c4b937033ec1493a221069d29c9b81c3420a9dcf6362076f20e7d9387d2544ba0d6e1f536f5)
(k 7 11 0x46ca6c0c4753640dde5bbc41f33d5093e2365d4d83ed4481a0e5f8fb2723a3eadd2213613f89c756e9578bd440d2a4848d859c3ede3ebd47784ac9d4e59c0d2221e8dacc25d622fd074f91b4dce45f93659c850aed0831ee0629c8340e4e1f2754d9193bc46d2e496467ca6c21c835f88353931125428cf233e53677c0dda9d)))
(br 88
(br 90
(k 7 11 0x10909d44d0613b0940d7e8714224c95284da206aea5489a7c83a8484a4cfb0517e43d1b4191b4a483c14fa4ebd48383d9f47a97c5ba1c4396f1341d062a57f0d09344c898a147e465f8388b25d031123ea4dde0f68387d8da4c92893ad8e32310f035f83d8d29307d3da744e87d509d4509071ecfa26a9ec8d074c4d3050f540e560c2b789a1d06fd)
(br 126
(k 7 10 0xad3bc2650a49acc3be063d4991192fa1d0589855ea2853d566970952268507d4ec0c59a62f58789da0695132594691ce76858c89912a349233ec0c3ea4c48cfa39a160a8312e7c88344e0e13b1316e4162683a0e4610a7359a8423283a3e854981f52659a1420ceaf58d81ccea20d32438add153d15b2f9075182a164612e85105499f4264aa339194ea1e06bf)
(k 6 10 0x4348797e7d8fe779571273b8cbb47d8438e2f55f8ed21e32475de9d0fb11942afdda2748dbec43afdea16641a147d076d45069582aa4274970b33aa855a5748fc744bab60b09)))
(br 91
(br 125
(k 6 9 0x1e282ab4b51e22471d84b143e52e48d213e51d4cb3412f095684a91309629090d3335a8752d4990691070799a559b111094b855418a6a932382a841f30f49d064a626f5)
(br 90
(k 7 11 0x48e1a81a6d1f1070713e334d31327a56903121a5c4e1a6693d2b489841a560ecd34c448192640c932843d9750640d238f9332665f1fa99a0e0e1747524c175072f07d7ea7e261fb1310949ccc1d52f0377c148f90f99879818934643dd274b0d23dd272906d21e794da1e26f9)
(br 80
(k 6 10 0x207050ef47e1212f13082cfd4d89a0c78c1dea41c41c8dfa950f9121898bf234d89941484a42754b83f4ab3523a7e9d4789fa84c1506ad)
(k 7 12 0xad1fa84b14cd19a44503568ad2658a132949db3b40c66c452a206ad2468989981b1484a2281a552f19206888ed549034453240d113b448bd54f4d854d07031f2f589c3c54479818950ed0ed77d4606835492324d032a258d5181a0dfa13377a3e9507b4192e77a3ead84c14828f58e90348c40d234cd45fa25441d2a4ed0341a659a44c9e9022560a9b629232470525247d2382c0d5af1))))
(br 118
(br 73
(k 6 9 0x41c7e89162acc4ad1b5982cdef2b12149d3a3e50719ab38dced071908da0d523bd072cdfb0514143493c741ef234ee4b1941d3abf)
(k 7 11 0x334fd12159c3d052fc1073b8c89714e7b3e61e46c8dbf60a7d8bf20c9b03dc3d21a4a9e461368cc842a4fd8297e7b2327dbe5668514e1ec9b13a3ca9cb3878692aa484fd496472f3e57e2cc2fea259815567513daa48d859d4646fd82c0c83a36485f641c435052fa0ebf20e82d26463edea9f))
(k 6 8 0x10f142fd3147d97e9d2265382758b235fb341d57e539367d850afc62a9c7ea6e461fcfd26c4a4fd42b1626b5)))))
(br 89
(br 100
(k 7 12 0x1fa78bd402ac0cf70d3f5124890313d8d8f6f546ad423685236f57eac45a8af0aa4bd23a2a844ad0e4ca15fa46cb73f489a364e5fa1ed4e8d7abdc46c3d6369b2563493206b45a365f4953721429212bc4e61e4e48d8dbd457919909ee25c92a3492a8af9159ada32a19ee36851514da861ed0f25d6e3dc7aa4b1b4851b03488958a1a768d92c0c9593222caf0ff1b4da15faed)
(br 88
(k 7 11 0x10eed05581a364950521e85768f746c43cac43c3d1d6291b3ec428929551b0f7aaa4549f6065235527b87a74369521ecb73993a08745d431d05550cd44bc155a11d3a95a9724c36a358b090959ee1e1432340c7a884c5d053dd432b09941856c65232b70f46884ab5433b3982b5428b12650cec7bc4c2b70fa8c0c46926215421255f95606234857acad0efd)
(br 91
(br 98
(k 7 12 0x3d6270f4da563d5f6970a4c24c1212cd959092131d0f54a43cc15e28487760c3d368d2067d87aa5c829f640e4624d1395a3a87a35369123a126819e5fa43c49c847691b0348a648489b3ecee12f09336224ac829ec3ca6e06ad)
(k 7 10 0x5d48b04cd0a0cad4244d0f7a826e46fd56846aa59af71268281ee4e55135aa51af58784b95b0f72546954c112f4ad32489254ad5221e95a358305818195225495b3b12223552f50c1244cd2a6767ac3df6ed))
(br 76
(k 7 12 0xfb43c9d0154f725474414f697cecaf8789295f050934895f198daa44e9524ad0a4ad1b10a62cee1e4ec4b9523dd4729c9342c6d2b8c8a92ae8d8d23da15f721236234f724e56fd13d12b48c944c5fb554684851b2b5f84dcbc5395e4e9ee1e0929ec92cbea2a924a97a5698bf60b03)
(k 7 12 0x22c48c6c8e83ab04d240c4d6728e95113bb3ce64b1b11b9a98b214890322cf70106734349506495231b66a3414195a148d608cd2568ea6d3abf1ee48441bde5613a3493b66a0c4967615566a733b4192e918dc6411a95b06060a946a463705)))))
(br 125
(br 118
(k 7 9 0x8eadc275623bc9557c6c12aaf4893a18cb760c3c215324a8953bd5a4cd6f211823bc4faa477abe362dc7125416e9564ccc2369556c8e429b16e0ef21549212a4b113122642b79d87b152b1139878a990addea2329485b9ad337cc3c4e89d5889d2a53f1b11b4f96e58d333dc855e83)
(k 7 12 0xb564878c4d6ef5132cd145255929d18206941ca441cd56a48d3308ed36664251d91a544764278c4c3e61e475113d4af909351eb2978882c8e12835bb141f4f55a91d16b05252105a8a7d5211b295abd5064745a898a3aa941bd61e246871524b9238e8979eb1425cea4f8399b55a1ec4ae8e9ea7e99a5c99cc4526672341c1612b1))
(br 129
(br 77
(br 100
(k 7 11 0x57bf492925535fa86ad43d51a0f70528afd5691b2368d20a86a4aa18af8f91b949ed6aa72668f91f0c29ca668fd0cf625c1d68b2315e20c5f5a945539ee1a3e5237ea741e51a2047c9d53a1d49517546e4285236919f2fd10d0fb214c4f67ca755a3e44293a49506879ed5e131929d48923efd15e12b2112f25a8a456eed)
(k 7 11 0x548912358305182bf08d14e7c9e61e2b4af15120cf6a982890c3caf2a57e9916a3d44ac4a656c146c148288330652b5498f50ea2525769a8d9595ab57b8f1107192527ca9a82ab444499236325a8a69e43dbf50911ac182cac7c845999053e6b70f6284b8f35b11ac106123e797e887a568d60c15dab7))
(k 7 11 0x3bc509295a8fd2d5093060a334c5252b503dabd8b0541cac3f4f50f53da36b541443a1a21dfb394190d12efd098ca45ba1d06b516a629fabf0fd98c1462a1a19dfa82c8e56b11de2568dbbd5211a915387794e910835886b20d532b8285553a834ad7eed))
(k 7 11 0x46b144291962bf4539fa87861215ee46cfd1eb0f62ad43f47ac75e2139918b5a5bf43d51a2363af1498ad1065089aa849346bf4235e2f50f9878891f27a98475a59e2b57b8b523b2114b49893415065a92efd11d3e5055791d7ac3c468af3d60af162adc7a88d214af7e90d1e2fd5a8789faad15a4861a7e9113c50d3f4f54693eb55391b43d1d0b590c34495f291bf53ac9)))))))
(br 125
(br 97
(br 118
(br 74
(br 138
(br 87
(k 6 10 0x5111994a0a0aa2e9ae764153b21cca137219bc6b55a448c8a9828ca0ee2a4d73b28ab448a7c2264e144fe263374edee83)
(k 7 13 0x81aad054a4f549c5495a489933b0b72c4a39fede1767aac469244414dea9a7905195de430fa2b4d2668912c4a32adde0c97aac4ad3f864ac49dab49daacaa2aca4c14a4c9c489073b3d5533f082d3e06889318f8a97ac6c5b95241a321ea2dca91fe76832889114343cc4f507f56cecca2768fadd92f703fac4ab11d778fea9418ab4893e33491123290b793c144f9524794f5ba1c77aad772d))
(br 126
(k 7 10 0x47c8c8ad27ccd8fa373f2321d4ad27e3e1d4ab8dcc496a3646e7e28e9ca3a7527e3e97054a0cad9da5a2b4bb81827e5b314e63f2315357a5a27e4fcae839d9354b6361ee47ab44b51ebb27e462be3a15675051566629cab41a559828ea55a7e3f07)
(k 7 11 0x11b2bd0313b8ca144745d8bba8c1636a9058a147baa5062153e4a50506988a0a559e417d56a95d894c1c55c6c5792e55c0c26f518dc15232d1358d88f95f278e83d8d2911569d95e830ab96aee3220c55aee22cd064aae3ea0866c7e9a918912b42ab267648c9f2b477cad1d88896a44ad05f9192ebb1463bd565bb260721)))
(br 86
(br 119
(k 6 10 0x1212829cbf45187547d14889231599fc7dfa7ba067b3e447e0ac110a1dc69086612bc3ab04a8a8a854793606534d4421adc8fbe52315)
(k 7 9 0x54a149f0a92de3e1e55e912063063e8d11f1fd5245460c7c908b72a62b114f83cc84819034164ec118218c7f42c551e06f57c542bc7f8acec2dd1e57921415153fc0c82a2b1f48cdc50d3f83a6e2cec19392711f07484f713f2bd2230460a14af47c567613b42c8426d0a54c562283))
(br 84
(k 7 12 0x4b4419160f3513b8cc544754721d3b96bd44f9153d65640cf55dc14578aa20c7d22420c8a918a843cac837ab349d8ee224778f87d20c778285448ece4be41c6d217aa3488a2a46490a33412c49c915a397651af817e566b2567f20e91aee0a20c919da148d883cd63e12b1bc7f3be76a0c0e4246d1f3d63a1dc7791d26e7ad1d2e518a91f49c8193f1074fcd5ea27e3f1b276a4c560a75)
(k 7 11 0xf7456768f88fa6eab156ef8187f20aef26a3be8a829f55e4542148c994e277a8c1fe5a81acc45606ab66a44578915181fc96bbd23155588fa7c40d22ab3a82ae067520696a3627e3f05469051fc9b2768293eaf42b043bd4623c474aa82a35fa1fa5f0de7122aef2327e84ecc65f8ab2425b055da5d0ab1))))
(br 123
(br 136
(k 6 9 0x9b13241aa4265062a46d4aadc51506515dea108ad352a20e9f0a94fc251af50871069b26448d350ff2db284d8ff4d8aa555a10e9528447d3f4553641a6576cd)
(k 7 12 0x83509324f87546828aef43a8447d3b2fa8c9f42bf44a8af26b3b418831fd921d49904f97c5695e7b3e859ab6b335142568851fcaf41ac48a86d2cd1a4545095e3facd0ac97e87522a9911f5b9662855a57cd59a12a509365f1294a9fc54854a34b13f95e83102112a946a7c10b357eb25eb17))
(br 93
(br 102
(k 7 11 0x2543be2a4ccb48a849e13157788aa3cef4ca841de4395715968958483cab4ea1e52d4cc7c42a2a26d4216e5f1fd3f47c288d3154a87f4fd1f27f3d11e8fa7e3fc5533110968ef8a995465591b40c224aa42cb4aa8a220e5b154c91f11f9ac6d0310677cb48f8ef96c555af9)
(br 86
(k 7 13 0x42952a2a12a108f91847a862a2b6a1838a10995bcb5de20f2d12b090b796c563f1d1fa247450a991c6c9b9238fa7e77cb491bf4da47c2563efd8385bcdc284852448f1fe6f5f0a92de6e8985bcb52b1f1094b63e938674b5099bbbc418fe5ad11778751066f21d533f8ac149691327e8324e8f94d96bbc44cef34a142868620cef96a462af9)
(br 122
(k 5 7 0x9f83aa47eac454c144b5f282a147e91b8a90916e54c562226a5496f2d4260a95)
(k 7 10 0x8fa474523e93a47511531b24e7785d2dd238f91f8dcb44b491c763f0913f424a24755247d3749c47e6a91cfc9bc6cfa26c4c67ea913ea8c9cef12747eb6146ae174a924696b796c5417d324548aa8458cb441d238485590eb196c7e3a22b1b4b45253f073bc4b53d2e90725e6a9192364c7c5460e7792d4c49697496a62b70be8389f4bcd4968e7238fa560afd))))
(br 88
(br 126
(k 7 13 0x28c8f2349a85195676850951427acd450ce4ea123b2a6aaca1410a4bc6e6a96bd44d50a4aabd0614242a3c59a2a7f2264ac7d5a0af9aa1442a8c17d468d1ea22b1b2bd0a8f64c5c2555e1314ac542128d7792b1f9589fa0cef050d8491d45319fc54426471f5688f08fceea21f66a9ea15930509ca555e3bc8aa844bbd68e13247ab49aa5a84a349c86dac88392f592a9395361257a563f1d)
(br 122
(k 5 7 0x51c4763696aa4474c94a91d15e7d5b84ac7553150a94688fa360b09)
(k 7 12 0x2474747c21c83226a30872aa54de13589a8c43a563e4442864e8c98449d0624f372aa151e25a8fa556e474c920c9912d8e8558ba54fe10a5095421d0a88cfd0977c542347f5691d5483ea5b2b16ec91525ba36106b757c7446c434792a1fc2565ab73bcda23c4a9fcef42ab62a0b736a0c1fcb79ba3f1d22295a3a4763e8d0f616e9536ab61305)))
(br 138
(br 63
(br 86
(k 7 12 0x16f290cb350ca1bc2aa665a05b40cb44cabde31d0751533b25a9da7f512e8a92444890a692647526e94cee6a06f20d225d2656f0506548885244ab1966e196262bd47778af0692664f2d28647ced06f91321a499418994a9df110b6c5c9f0b722f514ecda999b83a8d2b31b5061b52ac9)
(k 7 11 0x105152f50f5554998ea2220d1d828479331d4444ed224fc155e32432a5a64c75110c13a82ecdd174185d4888bb053e64c156e9525a5784daad32153090ab4ccb4af8e8ab12d5986755a45f20a2969069925622cd))
(k 5 7 0x11d3e5113243063a7c91d3252ab7222a912d47ca1132af8e8b32bdf2cd))
(k 4 5 0x751f29f474c92427c83ac263acd))))))
(br 118
(br 122
(br 91
(br 84
(k 6 9 0x112369ec20c39106b196a0a7d2065d87b518a9c842891758cb50541a542430f47cf68e8834f9d422546418f714641cb60e43d2122e87cb48bbdd668d)
(br 72
(k 7 12 0x157154d48aa431d075aa84fc551d32c5d051278ba0a27c20e5615e6598d4e2a4563b7120a414bb290651568bcb45d66be44b88ec3d0628c4aa5c21d1787a0e5a1d53b1474323e9d91f2cd0f2d0433dd4717329a41ef1743d6643c5193659c5d9a8d054e8b1f81a1e2cc4dd4c9d90f1fc9fa1a0626c45aa2aba9a562ac9)
(k 6 9 0xaf40c3486964a8d530af41857a0ca3329852b151464b90f4192147c25e5b0f4690f2ec5dc0c8b976a30511a62a4852d87a0d2acd1462f93628cab0b33aa5eb69b834a3a96c3d171d506c1)))
(br 85
(br 135
(k 7 12 0x21c7341c53d3b96be44ed3a3252315122c10cd1d5225b43d9f21758244a0c8a92d7c9c53a12d4ad1fa9a6614687154aa6c25c3da0e7cce53a4852d66a342875b083a0cb5121e59a25c9da3b3960b143a8a20d73d07b35cee425ad432867b11a5887b28683a54d73b04d8be835ae8e56cd717968892549993e751e48d88895554792728d04ad64a9d26f612a51a1cb63aa9)
(br 138
(k 6 11 0x9f2fc48d3c51c20e873b1935f48857c5c83ced4707d244839d90e57d0d3a7f075488bf2bd3a2bd2a8fa6c3a875254a21513e92ab11465aa9)
(k 7 13 0x25d3e2a4970ce54ca651dbe3b1711d5487ccdc9b3f84b18a45d3751d525f26d3e2be5f26e3e146972ec31aa430507272f9388a94a9669109537b3428eafb351a304cd6293928ca3cccb35497e9e4e4cd12a1831741d06a957c6c94a6ea38a0b06420cd276a3314a52115148cb62e57c9bb163f03)))
(br 79
(k 7 12 0x8792b43286bb13a454c11113aa0b6354a0c25a852744e8c542982af24228e5f0d70f183519688a9ecc1a1aa50612d58a14952344685f93a742c46996922c508962b042c50a2932d12f5127aa4a7e5f3e8972251aa951c5c45d154293a47c41b155e035c851507b35cb62e51d1b3a95b82a0d524557753)
(k 7 13 0x13a1119fa0c87acd521f4832549d07d41aa62ab116624ea30a30f6978795e8304ba0cc94292b1512d46859cb61e45454ce6214be5785f2bcf631887dad6143cb506a916615f55263512a32d41a756317))))
(br 102
(br 85
(br 87
(k 6 7 0x7f1563a9922ea98a926e1e2ab151963a0b240c55069d051206a64fd07418575061e45c3090228c544ec1e3a95)
(br 59
(k 7 10 0x8b20e9f99c790753da3a1d51aa907cc3c9bc758a2374743c9ba431d3aa64143389968a21f1daa80f74f87d4c2b88cc3cf7471062868c9eca387cec4d9531d8aa741d4bba793951cbb9f9392671d8f92d23a9dc1cb2cfc8e8a39dce44b9ce1e95)
(k 7 11 0xe27ca3a992441ac5fa985328c8aa0e7348e3a950a91968a1064da64a98a84b4e20bf3f41a6487a358a1eca7a3f1d23a5d8fc59507454622a4c504d8d6672eea63f39c3d2b1111b45d2daa89d1f2992444d087be52265a28838f67ca648d6289b071aaa5a9ba6443d061524dc3cf69d0be53d0f3d9377ca462a48c22a7522a912ecbf4f282504ea17d231f12d8892d8ac3d2b03)))
(br 91
(br 74
(k 7 11 0xbb122444af4d9773340c11b1f43e8e1ee2e22e1be766948976a321e455073bc51d330f9692145606455073dc4bc3e225055322a21f414751287579310695792d878571ec99144697bc54595394b4f78795f0722a2b72187a267683)
(k 7 11 0x9b21e77843a770f41a8c8ba1e20d3620c40df26751a3487a2e3bc8ac0d361bc651f32d2343be5a28a653163e47e2e194839d9a5469111a0a3151d5064548a954469d566a922a9583b934ef8e8713bd3621f5313647c447cc0d761f45507d4b89119d1ac55185d2761e606889d47c92e879dec522a11e77c548a9f30f969212771581915889550699))
(k 5 9 0xf62bc5c45c41c8e3a45c316220eb4f3be07233daa44762eaf27e4797e2142f93f41a8cdebb)))
(br 87
(br 85
(br 74
(k 7 12 0xb713b070a32de2a2dcfd2a60e83242818b78aa441fa185558a9147eac50622a454884dc548fbf53f311392a61e7e92123efd9888daa420d52fd8394f4ec4d4fd2dcef21a36184a939d4c5bd0643cce25b0f358912bd0c1856e54cce2b1d)
(k 7 11 0xfd23aa91398787ca46064843050722c7553451fa40d2254c141fd3e4c9824ed1d20b45488489073b47553150fd98a3a1de6123aa9155839f3030649edde65a28f926646d33419df5325217c833bea626e2f310ef8d91b1370fa18ef5189b2a6671d0649225d1927b818551fa652865d418328aafd51cee2a9d1373bc2aa0c10e2ba8e1e4fd1428a4221e834dd824dcef20dfb1d4487d22552c5))
(br 91
(br 65
(k 7 12 0x1ec82aa449d314ee2ab107b1462a3e47b154f24ec7b48ab43e55a609112524b6770f45c87a2f2722f1d4483061e8ea326948b140ab5b90a4e8e854cb48cbf49da5282c9d1d8388bc0e620d24f9633745c449624fc9c2baa4aa6b2c3c999ee448d755349551f436cc5633b0873289110ea996c762a95)
(k 6 9 0x127193151054546548848ced15779210d29123b154accc40cad7792a9b13227d6248877a24ad9de916284a51723b3b34a443ca7d2aa3))
(k 7 10 0x28cb3036bf49d2a506b1083938fe2cc4ea0dfa13a8377b24568a31ecf71124a936578787e9949509151c563a17c8f3142152a475314e88f438a93da0d6210e2c51d7ea8c4887ea4f154e91d1f25543a0c9b64c5c17c2fa54428cac55187ec1cf9304a1c542fc9c304ff314184d9cc62862a24c1153154c62e82a0ea69f)))
(br 77
(br 142
(k 6 10 0x3f4c11569d1223c93a44459a4749549d448cfd2a4c1a4b144453e4b40eeb72ad8ac11114eeaa96c561e830b72ac559445b9572d23ec98a88ac7e469507ea2aad2a64623646e467755896c556eef)
(k 7 10 0x45c3aa0a8d2140ab0355a744f88d21455a762f6d0c12153e831173f881aac909fa28e2a81ade3e10b1747d3e95088c6c2b9820eb4709d3ad4c88a433b3dc0d5612d3f52b1944451a3e306671524251e2a183478fc0d6eef0ad468bb1dead2a50e3e442b0496c8d3e3051522a60cec4a89f41cb4454c1388a34ac7c4484ac7e627c8c560c0d6f27))
(br 72
(k 7 10 0xa31037caec51c5c275f225cf9569528720628f2d4ee1e28c60a0d1a25b157cadc18a428c526d6c9551858cbf470c52f92b235d85b92aa38fa7c519661830f193155b8b3182304b3908c18aadcd218ab30955da7c224b3628a34aadc153372548abbd6e779685b9de2dc873bd8a4aa8c3be8aab15664c563f1d)
(k 7 10 0xc51457ca74a2841a5451912c596966a91668b8549df2388c8421ea39686495a62a8e3e47e625991f91bf42b4a191f3be4695458ab0ef3b9942fca4bf4eec94e87796e950a3938ab77a74559063e8bb292834aaa65b15))))))
(br 100
(br 122
(k 7 11 0x894dad47eac41f2b58a9ee214415293ead4fd5888a9f3431367ec4c8d91d4491d8a9fb535da7c5da2a255e220b3d1f56a7eaac5aa06789137e83ebf5622d4f13f57611354c1fe86a9a2e3a958a9eeb70a32adfa2ac9a9354f55144966fd58846cc4b315e2354659bc459bf5ee0feaf0feb32c4fd1563e4894dad43dc7f5a8da8ea562b17)
(br 142
(k 7 11 0xa32c4122b78aa5459936166a1cec59c5d5e4a53922afd58ab448e8a4a8a11563d843aee471f7e92708faec2aa8e4e11f4ee1f39077146a155d25fa8724e3f5460fe834f8fd1fc7ea8e2e0ba832429cbf556af0bf438a12be2e2868fa2e5555a6e2a9d)
(br 130
(k 6 8 0x6d09f5791316e4fc9d76b50da13e9126c17522af5a89b16641abd5b15081ced5e0851f53f135d89da7f514d49a9f41071722b3b42abd62fd)
(k 7 12 0x4fa4448a269b00baab2dd0659a449b8babc7c936106b70348aaf99da2e7f57ab42a9f20a32edf32748851cec465f2ab05893e833fc5d5e17ef91437c97e3dc8c98a467caac0be5795e6249df3174da748a88527e4fc544faec5994622dde1f53ef728a4d88d27cfa51434a6e2a2ac42a8cbb26c559767d9ac7e2626a8f89f28cb37bc4c4d56216a42a0cb37b8b110a690d3278aabe2efd))))
(br 124
(br 91
(br 102
(k 7 10 0x2d4568834c88b99ca3a2f2d22d2220c22cca96a4420d2e4dad513150ca4b62a4b5ea558a89519692d8aa4443a256a40c419df2d034cb5231556896cd4aa8a25a41c45b87d565b154caec266227a856d448e95a8b8f95e3d44d9471f10651abe4e23420cfe3ca66064749ba726723a790834dabe1ec5)
(k 7 11 0x4d90548aee5aad3d440dea12d41abc20e5af55882069193cb487a4e2a70f96bd576b50af9392949dea1368d60b14418ef4d95e22c9b2be2647caf49d1324e89aed2221c819138fa6c1f53e5695544abd8a4cc2465a57c9c4492229ac115641aa6af23e8b3ec4d6a1473744c0af8ba4ea1419fc51916b10fa44b14106aea24da24f4340c559171328e18257d364e833e9531770322e54e1e8396ad5eb15))
(br 85
(br 102
(k 7 10 0x40cde40a449b8a8cde7640e2ead123a291f7a8206770f11da19fc38a6c91c662a9d091274998c89aa649d3888acfc888e30f26a2f8e31faf8830ea4893a7191aec476227a95e4d63e818ad0c240a7447d768eaaa998a857c74b593b5263a9ca044c9414093d46c461ec5)
(k 7 10 0x5dcb50504eabe5ab521e818b514581a755e44457ce457c6c4e61ec18eb144a4c547e725d894c6c62c5d1f81823e814da744e53a8d18288b161ef5043e767d62877ce499c3c20cf651ced3a0b59ca1ec527650d3940877ce6469d2d69a89ca7646ad898204fe91022a85361bc96c44509395265b2377a746093a2249d57b163a304b512d879173f8814da744eb15eb15))
(br 79
(k 7 11 0x176b516a5dc1408589ad53657b144e98a18a12d3ead49d58a0cbba3bd42ed6a09da8f2d4e96ab10e289aedea1831d3d58b0f03ea0d6a1fd5a275220fe9d182c58e84e84eced8aa35785ac7c56a8423b0fa182158aad2329d51cec16a7d6295a4ec8e2616a60a0c62a8c26e263147f0d688ad50630440a74c551cec5a88d9f485274b54185a93b135dd1deb15)
(k 6 9 0x4549d37a8c2b49d1467d8a848c7f142ef8aa763a8716a31462a0e2eaf16a40d3a20c3e90b152d449d2d5991554457d6c7f1272f90f4741a762ef5))))
(br 130
(br 88
(br 132
(br 79
(k 6 9 0x13b1524bd1c730a3984faa30ad0be7da3c4c8f83e96a710818fbf43db141ccfaa99fd4c25b272b8a31ce8e255760957e9ce3f23)
(k 7 13 0x750a3309520fd47cfce65aa0c28cdaad1061f55a15aa3a397622ca30ea569ccf61667514654847d1e7e8311f36ab43f51ebb43c8c3a8755a891c74a3839d1d238fbf52a1de3bd3f2f8509ce8e28646531de9fa8e5da8c419ecfa1ed1a0fa6156aac20d1a47c41976510ad8fcb420d2a2cc41a3f2346aa50e1154a9274ccda8357903147419773111340d7640caf2850651c545d91ea78bb8fc8cfab7))
(br 122
(k 5 7 0xa3a7c0fa9f8d89f2364fd1cb796aa415627cf71ba396eb5)
(k 7 12 0x184a916e2929554cb42471f459472471f96bf45aa5a2ec549de62c749fa5a4b50aad8a91f2629da2c8bd44a393b98cfc5d8ad2ed1d8fcb5fa48ca92d42acb727e6208b98c7d470e6429775191bf40ad2ee46a343854c75475588b5b88b46d3f153ec4c4cc3e9527e96aab2a249d314762b1708e8da958a86d7e96ab7418204b73ec54429024c47d9a87d5bbf53eaf)))
(br 91
(k 7 10 0x2bc7b08b3e95e9f15a5095e899671d09f8fa4e25a1f5fa9f898ef12396a548984dc7e46fd8e899a548a94912b1f91c741427d8988f9f48fa56469f8484fc25eabb136579223d49125a9b2bd6a2548d11a916089ba5c47d2d8ea1c4f91d8fa6c83982af7e82be269f1821dd222455f1d8a83da5c8aa469f12e4fab49691f3d857b048fc8e3a305234fa548ea4425a9160893d3c9f25b1f91a3612c5)
(br 98
(k 7 10 0xc13f5151468aa7c608c1818348694f9235dcb5fa1f49f1a62b1315e4ed2d2bc9b8a4a065b1f7e8871dc609a454902af8ac74548b53048d81bd40f67d4f85da3a4fc8c7b4a89f8c18fa4648e3a773a84fab428f1d8a8fd4b64695348b32233f25a3c8c32312d34b051b09)
(k 6 10 0x27c1a5364893f4704fd1e263be3aad0ef8a9fa1531528e47e46fd0ef244d24fad4779fa5696a9789891097349f49f84ba46fd8f94777a541de694bab6122d483aa5eabb))))
(br 102
(k 7 12 0x12a4c95b6508f3d8d2b508111e485094b9d55a21296a4641c8fc8cd36521ea3a3e47e467512d408b54b4d3154a848d07b2a54909d428a5b154caec5690943c57a5a8105acce0e918b58a9a52a4b41bd17071172310f4b4ae974c8a7a1f2d20e47d2d91c251ac503aa3d5a54857a0cbb1ec45523419a44593648d06754a84784ac8cf2bb2468393b8aa1e834c859c3d1af7)
(k 7 12 0x4ac2484aec969524b4a12a46d84825a694a909779553620c7f57c545793626d1a2bd6212389a12695d82b4f6589361b43f93e77cb4ad34c24368831fd5aaf8aad42d5154d856ad40b151c3c833695a224958ec555e23a8923a9516aad1368d84b145a9294c48d2a5ee0a97ba364223e6d28e629317b9315363e8d84815f434ac74284951d6a68e9b62af5)))))))
(br 129
(br 118
(br 97
(br 100
(k 7 12 0x48a9c4dd22b315a4854e2372d25f2124296d7d668d0ee095969e4379769153c9c12b158389159adc49414f2d5464a2b62b4f2a28acae5e12a17d5b5f12212b2d3cade3e9b11f9296641d1f3e883a148fa6d5a47d074951afd24a515054952225491a0e912165a15b237e8af2ac559ec53a3442ab448898adcab3ca5642ef)
(br 85
(k 7 10 0x46a9c1747525b5f4887f4683f9d552b300f35f96aed523f4de57c1c304ea25b073051a46d36515052b5fb1f182468791153da0ea9304ea25b071154b5524c4f27b5d85524279121468fac15683dc8c57c5447e0a4ad374c62ac141d22ef)
(br 130
(k 7 13 0x11ac122a234977eac4305230ea974d88d5983e9e48d77aa453860a36b1a35662a6564ae4e11ab32a2aca9e6e136b78f854c8d1515e53b05de9109b2a65e11eb12a66e455debb123087918df455491f11a3ca63237e85b953370ceef8a8a089b989e44da149123e5d66e77a3582ad)
(k 7 9 0x5996254cac549664a54e912be14f2143676aa8a93f52aad0ee7787ed555a16c554aa669ec66a6d4e3f525599d4488fd5d9620fd3aacca76088da0e46c5fa789b29e5e8f9d55220f512564dc9c15d375f127539365b88f58aee5a97))))
(br 102
(br 85
(br 135
(k 6 12 0x6728c959eca2a52968a93f48fadcae2a69da562cb3ba1a0ca725625b474ee869b3dc541ed3a48862cb450cf69d46acc2548d888919ec585599da468d9688d94c1c4a52d1e53225b434e8a1cb522f9)
(k 7 11 0x48d3c2354348a9c48accbf08a9f27f2bd061f2992349118b4f5383fa34a794f3fa74454fe91598a09f29d2648d5fcdc8aa522a64617c8a9fd222bea787f9dcb5235d91113246afe57070f57c8c53f5230af15a3923506571f))
(k 7 13 0x4da44979de8308349aa495922b307b5495e29d1a0f2a92bd3624e9d2227c9e5762a451cef4d99c4d93b26d222252a455073e53254cb4af089968f94d862cb5668d136795bc3c29c874d89390f235d92f4ac136b3246f94eaed26bf))
(br 122
(br 85
(br 78
(k 7 13 0x8dbe5171415552b9da2f0710712d838ef0f2fc7f9d90e57d0caa9070e2b196aa45041c672f98f84b686f9143a391fa99ee1e9b1f28b92d2569c97e0e45d075f828c679cbe5078f8a39ecafa86f92a22a33b96c1e1e8d)
(k 7 14 0x4b4f910f96a3443d1a23e7b4da5429c8fa6ea63e483a3e9bd4cfa324a79ec41d6e4dd4d2a46a443891241c57083a3e87d665a47e0a7b2c4fa45507082d4479879ecea4548ac3d0521e4dd1fa987720c9dc1d632d4a91751c0f72d87acc45e5b0746aa4418a915c8987a6e122b72a4ea4852d12d87a258ac1))
(br 91
(k 7 14 0x7fafa5e8311a912ec454c19d8c128cb12a49122e242969567695ad93b2772d5d8254910fac14dd0d37a3858917489535109b4a95258cb43ab052e25a910a3cb566a946c3c25c968eab3549830512a41d1f2bcb321e089afcb63e57a6d22c9)
(k 7 12 0x10520c8a810a46d6d3b96a9e2e08d54a1d670f21e5faec2bd362cca31669b4380d6795fa3457d1ab326c51937158bb242a52216654a462e14e59a448f92e59aa422e8fb149b48a56c182826d3a4be728313abb5f88d45422e83277072fc2fea315589661fd5e8508da5a8d1fd661fc9b57a459293)))
(br 87
(br 85
(k 7 13 0x3ca64a920e779f29109198c1410737137a3bbd2226f47415292869bcee1f1526223f313e4aa8fd87c1e8a2fc64c1c8784d9545f995934909dc3e864c53b83a0c3b8a1b257e4c45d1ed07378a94f2fd0f0f65fcdd1f9291f4943d8c99291baacc488a53072aa879374c52da3c55de9d093548ef4dc94a4228e8b0f44b1426e832462a1ac9c9de832460e16251e82832466295)
(k 7 11 0xb1276304ef56c449e536b71313d96e1ecc1498b33784551b1ee6e77a4c3d9154c53b77add070516226c4298222b554e98b3b49afc9d883cedfa5b8fd598fd3bc3dc141ad7e4547b419de9d1660973b41841e368393841d0659cedfa08e8977a152624a4961e419ec1ec2c8c3154e8833bc97a2eafc950a9320a56add36c9))
(br 77
(br 152
(k 7 11 0x11f3bc23ea729e97accad46c8c599fa418871fa539ecf2304b34992f1831f0e6ef5bc1410a60a9cbb49afc47cef9180b35142acc42a2a43ab421d235d95a9d979554151505f42acc42840a8d3abf8b896c7c4bbbc8f9de795bb244b46297e9e5f8c10a791bf49292ab78f82bc6c3e91ac1091306764568e8fadc3e8913a8914a888cb4554c2184af234e9eddeab)
(k 6 8 0x2fc234f95fb247c8bb2467cab59287064d3cef918c9274c15fa4c3248d1e61e24ac97c864a0a2a69596c7d2e4144688362c3d82b7))
(k 6 8 0x274a732443d0595adc5b8a7a9cef919922dc2352ea914ec182a4c4188f20aa720e464984b60e7cc3d055b877a74a72dd92bb))))))
(br 100
(br 122
(br 124
(k 6 11 0x10a46ce45da6611a932ac3e91a9b8fad429c579462d53661956898f849cb7488b744ad57611f43d0c5dc9c41ca325ce3510fa46ad5632d08322eb31769b968af16e4dcb56b15)
(k 7 12 0x1290b5a69251664dca51af11363089b5a87f25e61adcdb15186558af2ac9693855a5441ad56e14e8fa5447d127d23e8aad536166f7186a707153a0e3dca759ca4598b33c96a8906b5996ab146cb411b511368911a25d620d6519564dd65132d8f858d462afd0da2dc3daecfa0c3538ab1ecc32dd76951665da14b19685da55e211b4b96693126978f69b17658add6b05))
(br 97
(k 7 14 0x1234a447c911b6a2939dea725e0f236add278f9debb2c65a1b51b0914d86d5bcb62b05077877a549ba8a9c4cbc60a162850a74a9fc4c87f4aadc22e553fa6e2aad14e779235d892be492858a168b231765894556c163e29c1d5367f09b3492fa2a3657a162afd)
(br 87
(k 7 12 0x8b927151173e526b10516264963ef97e82aaac55887956613da6c26d264dd13558ab24c9b9dbe420dfa50c55903314dc5e2a9d1fa828871ecb70f65ba6e2aad0f61ed2222423e889ee327e9de9d5589d29c0f7154487c9ed3aab07b8fadd363bcb74544da7416e8934c34455fa26d6f170b710a54cfa135231949e5a13b198a91547dfaf90b31ec9a07b53c7cf23f50a36858cc489a3ef93ec1526b5)
(br 137
(k 7 10 0x13b0d12f8692f96ad416e4dab44390f4bd369d8a89343ca3a4a1069d26e2b2f0878aa4b1f7ebe44d96e1564dc7e4a12d5593692c7dfb1705bc7cef16e4dcbd6a1deab096aac935a8968f2ab56a6d4e1e23bcb7968b78aa54558ef26e5e25cf95bad5762b4b52a2fd16a42cb41f2851f2b5499f56305)
(k 7 9 0x5dcb45d8bb5ac345388da5ab55dc149489d47e4a25eb513a4bd6b23868f947dfa2ec93126692532f23ef98291f13b47cf69d11f237294688f9ed3b250b53e87b3c4b556c1445d2f5688f97e1d65f174ec56629b)))))
(br 97
(br 130
(br 93
(k 7 11 0x971bc4aa3c29cfe11556c64425154a92d4251556add1f3722a4ba4608aadd1f3744c37a46a75693125c95c55234acbc428974aabe22a36a552615af9454ba0f2ad12e955b84d96f2d25a1525b93679a28a984ab49885f254a7a2bf6471f2124c92a2566225e9bd4498cb44ac262aef)
(k 7 13 0x1152ea9c77a3e5990953a344a84bd1ac11522dd223bc60adceb1f12b154988a88d8489748dfa8f11ab31fa8a88d84bbd632b1223bcde2628d06d5b85099ddf1522648e3e48ddefd0db095892d45496a128ac442a296a6c8d11a8fa788d26c60aa3559789b8f87b2aca8a5aa296ddf2322a7e913a892393915276305514b69f23779191e296a3491a2aa99b9bd4ead))
(k 7 9 0x8f9d448ceab108d3f55678bd4132a7559152ac5394255ca522cd0ab948b17e8b10993faae2aad115091c9c83c6542bb668589574533417654cdc5dbbd431556c442ed622ed42285ea22a91668fd119a791926e3e9ba264dd1f55c555af9))
(br 124
(br 85
(br 102
(k 7 11 0x3aa6497a349982fd1af52d65216ef58f88d9d62a9107e9d54e122a726eaaa5a7f8a88123e464fe4f4f2992758aad0a1a3333a288d47dea26d198a89d0793aa64464de912354e16e7d2049d0ce4e83ba47314f4f2990799ea358b0f11513ac55fa2627491043d0d3abf44e1e14e38b148ca7494a32205232de5a918383fa649124c5aa1e3ebb)
(k 7 10 0x12d82ab492a74948b78fad443c56c7dfa2b433c3d3ac510f8a85bcdc5b9fb0747d6a112fd21e7d08187a758aaf11f2dd6a15ac116eb58283058b0f1192061e9d10fb596ead8a88790597b144e65f1524a2ed0f989174be731f7ec4c11f44add6a16f1f1378a8b78f98b3918b0f3e89116eb546857e3e8122a89a6e08146d7e3e11b2947e0f392ec3789ca34c540c3d3af5))
(br 91
(k 7 12 0x2d449b345a99a18a83a0c41ad55e7b10f669131231f5a82471f829ea8d33448e3eb54985792d3352256ad5ee0b59899a25e26ad1194155e8311a33553418634bc516535389c3d8a9b10f1fa3c92305898fd1e58a23e83cb487844cb5318fa6c3c9224bd0f43c4d6a10712236c7e5ab57a841d22264f30f0839072d488794dad59abb)
(k 6 10 0x82a4c41428dfb0f9d9192d47e96b055da1c87828e6f24d0afd25a8287d8c89bd1dfab509bad50549b1506af11321caf5a835cb49da1c7b87976f5)))
(br 130
(br 88
(br 87
(k 5 9 0x16a3d656830ab8787b41cc43996a15623ca31ee760f67d1b56e839583bcfa7eaae1f15)
(k 7 13 0x8396a5c4a8957e92d56c542d697cb50a5482ee5f517eacc498a30a320d76b72ac938a9f44b9475988f8a3cb61f3111a9715125b4746acd5225ea3a0d0f21e8f96ebb1065da5d6af50479cd1a5585aa1c4bd4d9186d5aa267d276559ccef4181a58b2d1b42ce8e918ab28eb348d0e8d0ab24e2a25e8323cef3da467d95834ad42dd6a23cbf9185aa3cef3d9f57611f559cc2dce6439b55b09))
(br 91
(br 93
(k 7 9 0x9b13625cfaef0fa25a3cad5367ad044255a1dd094a91516a9724648cb54bc24fa20c3bc4c899b489a5d2210941c548fc8c971233e8f29685d12e7584ad5372f11e15a8f9b843a3c5f8f8bb9f5de47dea7b)
(br 98
(k 7 10 0x11f04bc7d3747093245df3b08fa6d2e59cac488af9596610260abd560ae49caca39271312a98a267ac7d372f23e2455e4ac9b254912b6122451f7a9ec4ac9d92713226b348877a8c8f860d1ddeab122b384817d6aab122b37a92b25689cbc89c3c58e627a96a1b4989e44c4f2519692f51ca3cc5238489160c7d368d)
(k 6 8 0x44cb302be2a830ea949092be2b2b4a84d9d43da443047a9ecba424eb2b5a877a440ef1348b043d656424849832b4d8426469b48c7d1a93)))
(br 98
(k 7 13 0x19cbf47d0f11f7ea2a3f6c624c2ac8ea2235832f23e878408f2b3102c19784cd4c595333116a8d0b5468571ae5e973ec4c2e8692ec3497c8f898d1dde4d9ec973e88f8691d65e9b5694716a17e7351cc20bf473ccc48f97f232cc24d233485f3be8ec146c241ecfa408c1498a3a5654d2f87c552aaf07d5a87890f969e41ee5687ad51af5)
(k 7 10 0x75a3a6c2bd092ea4451d2f898ef1ed2f84ab44a8912cc48b056a2cc898911229b8fb051a931fa3f61e4884dc3c6089ec64ef2ea456a1e4424b5a38792d61e9b2464b966914691728e91c7c8a92e24583131228c92f4d91f5451a22b2f77c255aa712d779fa5696a2d62a1fa77ab52e1198fad48cab42e89d9ecfa25c7b56bbe122a5eabb))))
(br 102
(k 7 10 0x2548d2d41327f1d5565ac5459936f711548e1e5693225687a5441e1e97a6556254755a8b31672d27a33a5b2b0b396c3d1ac511522a91b147541862a2a8326c8f568594f30f07787aad2a2468aa0e9511e4d9d56abb)
(k 7 10 0x2c68a07f2ecd2588eb098aab45597620c8acacab25a56aee124ac34c34ab5785787584c547791a11aef3a95af721a424899df2d34aed36b50f70d32d5a89dc54ab10656ad55e1632d2b49d9564da3612c5)))))))
(br 119
(br 97
(br 130
(br 138
(br 86
(k 7 14 0x4d4b75da841774583a0c348afa28af2de3a14242ac44285d05d48a13352dd1150aec7f9b842ac488bb50f2b14d2e8911574f9a8bb5bc4c8f8509b4855448fa221b5421f50a8b588850eb4d1324b52a4296d4f23)
(k 7 10 0x26abb06f43cac215621d47d549234ad22ed057bb5069183790655c4c96c8e3a4b48ca12a10835b88349c4d76126a910922d6224d522dd5e8311688a5a57aac3e88b0db094988e92288cb5095da865695))
(k 7 11 0x10a4989dab54f2308583a564ed2f89aec5595a649762b4bb10ac99d93f30531958c925aa923a64a9c52c64a14aa1934b45ac6471f0ad2ecc98381ceb2c13263e263190ab9f98298c7e56085589532b10ac90d28c885a8a3ead91bb44756227f1d8f87b5d83daa49d8471ee66a723a1273195ac51a05b8fcec608f73312736ac499a56bb56c242b456993130854b55b2353883c4d76f1))
(br 118
(k 7 10 0x5689155c5415256c8e22f715a4aa3a20d1f08d262832acf68acac3263e10ab111ead2a67612b1f55c8e32fd2720f79ccedfa29c9daa65a1172315210a4aa0dfb3b8c92310a29d1a56bf5920bb4ac652b25b234555707)
(br 102
(k 5 7 0x1d6471f4544dcf1449378ac248c93b96881177378ac1c5391513b42a9d322ec9a90af74555af9)
(k 7 12 0x204755d91958a0f090bb06158c25424ade2212a148e2208b589135da84ab7cc54116ad7b83aab54e1b40a28b50887498939da156223264a46b10958c8a70a99f916b191c7c23e49a2d4278c563a13928e22c837bd14a79191944d76a11135d849c8c3de8a1f5271358b248c87bb26264e43a90aa710ab10872ac9c9d5431591ab5f2fd))))
(br 85
(br 137
(br 130
(br 138
(k 6 11 0xaf15e4585f47d767d24c499772d0a943883578474bb4a93227f1d2ed475197c4ca5cfac51fa15f2b3e8a9a5e6996ad4b788725f090ee4bd428b3e88ea5e5b12f2d9a65aad)
(k 7 13 0x2d4fa974a4968fd7c896a54b5252ad4b896ab582a70a9051cfc8b544c2549f4af7e89784ac42532d2d4ad488a3594b51e243ea297c1c064d465e695aa5cfabb0af549822dd23968569531f24c34cb448c28c738fcc41a5472d2f9314bc40cb4934b9f441abdfa15b1f24d2d1318f92396846cb52e7d106af7892d16e519f48d11a49a5c25a6946b0612c5))
(k 7 11 0x5da0e4ba7412e78ad496a4a8ea763f237eb240fb41628c58784995ec51922d4c54c462c761e494594fa16a7d62ce45667e18a790ea9d9cc76471f7e91909d2bcb78ea530f0fa1f56a10e3e96d5a1393e9228ec7c51a84934ec8e2af9))
(br 145
(k 7 12 0x23efd12d53c147ebb48296220af108b155623253a25493224829d464a7536fd8f84e53a54c3c4e63e4b60afd6290711f9ca42244a996c3c498a1947395163e153439691b4dbf5da06526e3eed122a48c59fa5b0513f8f845b14c22b5222848fa9228d4296a1c5265a9b4ebe62b1d)
(k 7 11 0xb195a54e2b0515a2d4ad2767d0349f5465f0953d9ce0b09056c542d63e8aa6c25b1d8a9155a89d62abdf227696c1c8ea764e51520df222af949a6c4986b152505199ca2a93a990f3244488954a2b1d7e91514f4e68a8a9f4c57cabddb1b)))
(br 93
(k 7 12 0x17ecd2c4c90831be2625af941441e0a16a4ebe536fd649074142fe2a7ca6ccd76a4c20b2b76899c156a1064bbf4314ed8791543d634ec4987756a6e0b338e8ad15a96ad439895519154985097c7b1369799c161241c968999dc3c1e4569325acb61ef96685ac445a90f08946526b566be4254ee29b1516af9508175065aa844192e7d0ee91978911f5474986d123079dc1626b7)
(k 7 11 0x11d14ecd4ca2224526ed08a9fa8707d8a82363e877ec16461fa9d13ab513a1e3233e56a936486698af91095891109120ed6af23a48a4d8b0512a495921faf95a99a2d62a03ad8c5ab25fb234552615a669155356af97ba6d6f13))))
(br 97
(br 100
(br 126
(k 6 10 0x1eaa7454a58853d636b3106519454ec9ac4d4223617c8a9aca713f4b8fced5af920e276832cc46a9e36ed04cab48d5388526a42cee0e1628b11a42a7e260ad458ad10aa33bc4c2655a46a9e3f23)
(k 7 10 0x2269d95434a8a9891f29c53d0e767f20e9da26b71e30d050acd0a29de28a8b788bd44ed2123f4548853cecaf07ac6ce246a328513b3d51a2ed3b4a91b09f5dca53b42cb60e2cc8329cad07f989ea9548c5194e2b448a9cfe12b075bcee2aed))
(br 120
(k 4 6 0x4193e8d1365989aa6427e468d53b34ad)
(br 80
(k 7 9 0x14f3b0b3469ac8a88359c6c4a55a2cd1a9b0cd59c6419a5f4d8a719a9b4f856a6e3f2308d2a454a7cbb7a8b30a991a0e9f13641e32bb668a91194dc4090eb39ab348391f91a6f1556c4444e8a44e3244c9f93f45918913044d94f47e7626d37466271510722a3aa6b1391bf55af9)
(k 7 12 0x2c427d32f94449525a57842bf42455f157ca22ad0999fa5e4f9262651b44e5a57841e529505f5da5e46d3e9988b341268558828a15524455a11598cdc2bca3074abb4336262a441d3ecd8893115f8dacc0a7afc7e370776844d3e29c9b8fbf409c9d63e5b4d9525991f15b33a7d1153b3498a768f8a9336222373123f3b83bb6468d))))
(br 118
(k 7 10 0x8788502ac5d4e41c5592af0a98b91564bd49197e22e49b255e2dcbf048c5d268d6689592b46c5c25b1746adcbf046c5d2223636c97aacc223235f858e47112dc9310629c9b9193e5bc3c4989d937234cafd9a2a4c546c7920e9f0b12a676b72fc5b89f8db25eabb)
(br 100
(k 7 13 0x215457cbf421d175689345d6ab309f48c88add7627c91274ad16e4e95af98a8934ec5ac5cb7868932dc42976439273b13e2141b4b14286d28a9d8aab44592d87acc1de1e1de3ebb43c8c42842abd67177ec4c16ebb5a88d214fd3c47e8fd8ac6c968b17e8215fa935a889cb420ca324e5621636fd256f146ace2ef5)
(br 124
(br 137
(k 7 11 0x3149d12650c54438938c88724d1a1168724cbb50bf414d0eb50857e95a4658a18ac146843b15760856299a4655a831763f51556a84569828d08dd1d0645e32535174ee964ee1e14c6791ad5369f1fa2bc8d6682363efd3364612950c5457b161e11757c6451d5e51e524962f4b48c456530f29a26c9343aed6ab7)
(k 5 9 0xfd1765bad4274ad3153eaf10f2fd368d8b52fc9315b29c3c8ea9b5a97f2320e418b54dadd76cd))
(k 6 11 0x18b093d45691acd04dab6127a91f16b0766aeca58c52b4cd0832b48d1d489a5a46b54d8cd28448d0e334ea3352d34ad57713))))))))))
(br 97
(br 123
(br 120
(br 94
(br 121
(k 7 10 0x14aa310d5290d60a269b14ab322610b3510a4dcfecd5990d08d30cb4484ea30cd44d546c583a7c41cde5d842cd582a709ab160e4dd355292d66afc17c516333722e8d94597a9c1d4a590c4e1a1942fa2626cc226d4e859688ca2e8dafc3facc8397c459215d91b5f9673722e49ca1875adc5d214d9768da9e6a97)
(br 127
(k 6 8 0x3a9771904fa154e598bb1769762cf4539665789b4b89b5d84da5cbb90bd423697216c1538972b69b11b4b94360a9cea30425e36b32fc2ccc185cdd3e23640a9d7735)
(br 133
(k 7 12 0x91a7c4f9d451b14335662ecea2ccc1428ad10a9f1d54b0d0a727e4627b1b86851a7c1469f91aee52f514e3f8a7609465f80ce7f5fa9453b04ea0b7072cc26f57295072d8fecd0f58394aa30b61de5b28e4629c50a4e6ec14f85194e27ca750c1c53b057735)
(k 6 8 0x3facc9aa1aa73bc3da4617e9b529822849b29d2e75292ad9de46e1a28e2612f2125a25ca59aa8df69f2461df23628c518ab3578a708d16cfe51c4e1aad))))
(br 82
(br 102
(k 7 11 0x19cfe48ca4234428ce7794d5c41d373be533b28210793cee6b0d03ac0c8991381ca63248c55e530b46c4a5665fc666a424244f645c4d0310394c6e4aff0bf85a867d848a348dafc5997e217195396cfbaba7613f412869dcd61a1fc46d134ecb64ecfe9f14d44903629032071b94a464b17026cbf8ba37570bf85a373b9a89dcd61a17e6b21227c3b9fe264257f3b07f598949fc4a4fe9b5fc0e4af3)
(br 134
(k 7 13 0x27cc9090a5f414f9226498c3d62a20d0336d3445522568af64a64aa95a64a66455225356532642193211b490c55473b13e26c773787f418f540d7e7512e20cfe4f88dabd66182f50918d8b296e86af538c94e4a8a732589848a9c3d55250d1b57a0c28e77255fc5c306ca1469f2264dd133b9fc51afe761667f29c9ba369089b92afe06f3)
(br 122
(k 6 11 0x42d29103306174d152608fe1fe2a25cda75115a6a6a4fd825791b253137f88d12e57898c2c6b3ecfe1824b9b6ab4d8ba0c1fd822267f26294a2ea33e844aa48546a7c454da1f55e22ebf23546c9)
(k 7 11 0x28c858419f62eaf1173ce0657c9445c1fd0620f5b4dd3f3b146a3ca4fa13e3f94627d830b0c14188bafd222a47d4fcec4883fa0c917d8449741fd212ea7c90a2e9185abe9a1fc2fe766d6485189325e90abe9a1dea308151a42af94c2c15f439493b1f6afa6c5d5b15))))
(br 100
(k 7 9 0x2bc3f828c7f98c2d5f1507f57851c2c579fd0a06d1fe36b31514d636a72467d84fca52d8988dc5c37c2d4ea346bd47f8a391846a8e2e27657c2c28e761f55f35908ef13b4fc1c1a4854fc4c0d237a8e26f3097598912354e25c9da8e27179688babc970bf36a8c9d89d9b69a96a4451ab62ac5)
(br 70
(k 7 13 0x94885ca67a48d2db282cca77f9e741226419363cc8dbfd66236ff53ca64a1a4931e67f846eb7173cc9ba4a914f8f33facc0b356e37497f83facc41cb3428fe2cd235785a9e6acd0b34f8ff4b54e4b52e27c41e5af35189b25c5252d4f84fc5d2d4bacc8b917a4a5a123174b52ea707da7e2e2330779a8e6ac503fe43351fd52334a39c88dacc2154e26b1b599133fb343faa417c2fc5df683a8d3ef5)
(br 76
(k 7 12 0x4b9fcfa4354d3aaa4af07d9fca33ea7c4f9137faec24c90abc48c5c16e5557ca62aad12229a7a8b7134f95a43486a145d9572f95744cd49a8bb988bb94bd616010b0353c8e33452165bbd45f8a77acd444d1b4f8a744d77257f8a2ca440d6f2512d12ea15f8bb25ab783cd5e6cd)
(k 7 12 0xfac112e3bd3e1e6854d8b70972fd0ab3488236899d89f19d0f0b45c2fd12f350b345d93e4b917578579f479cb421566cd48b143a89b09b42a7c5b84b97e851133fa1642d6e6559a44418ef42d3e7990b5da8477a2616e914f8ef42c859fc891034492e91539d59a2147d8578b7b2a4617151821035395777c2d45669d55b29))))))
(br 100
(br 93
(br 126
(k 6 9 0x4b8a73bd22a116226a75508ff13f237a9f48591f9189f276af8d9fe48cff4cb1491923122f98987dc5489be41de3e4fc8e8a1f6af20e9f07cc4d2e44d3e5f1073e55e838d89cc4dfe85)
(br 98
(k 6 9 0xa3088a7c4f8e6a342cb425436d16228593d4b4ed8d8a77fc845192a47d0b4c84465aa342843a8c9536c543ce5a42c29e36ed0a776bfe425352d42e2a91)
(k 7 12 0x42e2a25a7122b0b42bd41069728d0a12e2de2a6d20e4a54577a154213ea313e7791b3ccb4ab8b7369461a43d537319e53f1525229c9f8d836adca77fc852a28c7d906b704a51b96a548583a7c1ed079a88a9f27722a12d9acde0e6342abc81a428aa5a7f8379fe530deb725ceaa72329082544fa165b0794bbd22ed)))
(br 87
(br 126
(k 7 11 0x46c8dd144bbd4a28ed2ccf99a91b5162aad07c9ff1346d174b8a28fa9f5688bc6cff48b1422e2644e764ed177d87dc5489be68a41cafacc27c931fd671726a8aa0e7d9661668ad7d3b41bb457e260c6975991341d06f98d8bf3e41fe3689acdfe85)
(br 98
(k 7 10 0x119236f910a8ba232d1da8589f13e892963626e89a25ff21042cecf908951c2c14a6da690b569966e3e4225464f94b3b0fb29cfe41c5e361b41853ead40c548a85bc551b8b9217f9374b49d94d7fc85da91)
(br 118
(k 7 11 0x272839397c92e5b863154f620c5bc4cefa2a4413e798aab441cfb2fd464553b21d221f7030fb8ca168dacc42e6ef92362449f9bc54fe22641cb38da428aa8446d661dc54e966b898b39b885bfd1b41a44c6123313e496c1dde85)
(k 7 11 0x12742c42e522070b90a8a9110a8d87f244ba0e6329fc266ba4c53d8d9074dc9928e530b3687cc9c459464cc2c8b89eced172643ba8e169186c54217295282654e8c954899f6b70659ba528d9f24351b8b9fc539218683b91622c9320676a39b93113242a96530b8aab48a8237178a9fc949370c66d8ac2d0af5))))
(br 126
(k 6 7 0x41c4295b131f62b6267c8bf47c4fc4e47451ea8591329d5b0d02fa7d5a1158ba148d5f85fc5d4f1b)
(br 138
(k 7 10 0xda950779b8255f67f1373fafcda0da7710b36afe1aa517e7d85fcecfb42c2474d5f9966e1fc9f0694a9224ca9c36afe36c51293b81de275f3ecc63f97e4ec9d863afc6c2454e7dca52aed1133ecaa1f73762840a554e034cd50ac54f81273b9b9174abecfead)
(k 7 10 0x4654520688a164f6372120e05f5fcee2241c3fa9c17e22bf8dcb44685fca61647c27e370744c07117d0abf8dc5e5af52268c8315f72115b13a291f1230712242c4c20ebf4289548bee5213f073ec47c6f57cf248a9e36ed14a0ee5fa95230d)))))
(br 125
(br 118
(br 148
(br 96
(k 6 8 0x9b9dea5554528431beaa20c1953e712de8b0701fd5aa3d754a20c51284569762bd4947d3e65a2c4c5282f90677a96aa1fc81adc2455eef3289b0913a8fa32adc51877a1a062147da4bbd4315)
(k 7 10 0x90a944a87f42a7c5082862aef1fd0aad025d075e93952a153e1de50c555aa3057a5429eb728aef8aa84da12f2112e4fa8c8392ebd1dead13641cc6a142aec4a8958f8a54f91345452c0dde41c77c542dc9f4acb44b96e16f1577c0d7622a5554a8c9542ccca7f14ab70a18abbd5e91))
(br 141
(k 6 8 0x8327224c83a0abc7aa3e244833f8a93d488dc53e6304d672a98f81bc92a93f8a918254bd53e751fa4bd761213ba5c9512aad5784bc842552efd3053ebd)
(br 64
(k 7 10 0x1135dcb427dde4ed5f1530431622142ef8ab343be2a911194551f44d2e4f897c649dc5496c4d5efd222098bbcc55dc465a49c6693e27d5f0b06d579822859aef0675293e569fc668c62ccea9da462b3709f7e85693efd8f856942968ad98bf62629452b346094a569d418e6a21e46a115a5195f3b8a8ef28cbb3362345)
(k 7 14 0x12104f95b1f7ec1c9a8ef91877c8d0e244ad2969a28caf9dc543358a12148d5aa32eddf1102a5df2d3362207aaa4b32852e122a14f9d45895a3d4cd24552334b8a454287057ab460a95de5acff4d03fab55f3b8a9232f457cee4219b1115e27cc627c4f922af858c113ebb0a216c6d2450eaf7784f94ac115a1de818fd220fd3eaf3fc54cb37))))
(br 136
(br 102
(k 6 9 0x5a58a2dcc5a2cbc7f26e5b8a522a953155e26f4d26f3d3689b0c20b6953cadc4cb168a26443933373fab42a6af3990b15e142494bcd4455324545f22b454aadc4d93215f694bb1502bb)
(br 93
(k 6 9 0xaf2dc4c9420f34d4a894c2cb70a12dd33212a4faf523640b1428c972f8a1514f210b35314508f2f5908146979aa0612bd)
(k 7 11 0x1fcb714af51624292d4a91552b144b58a1fd217a83fbd636a90fe4842de427d7a85d1f496a158a4b5454857a12a5291af508d42b144b8c24b5452aa61097a2b150abd5184851af525ac554a7c4b5de0144ef3796837af451a2a158a25440cfe4fcdca18a85150728d0ac521620d8a09530a056e50c555e1328dc5552ad)))
(br 133
(k 6 9 0x55d9a2ecaf28d7b350bb2a4cd2729f91bd42bcf26694a28caf588af0ad409e45699aa10fa2855a659ac540fec128c6095e286ef29e51d954213ea39dab62a455eb29)
(k 7 11 0xf50cda698a335df1513e6692d4e55efd0ad15aaf1494895ecd8a8555532d2f457a422352113f2d5499b357a84fa34c51d4b12f40e22c6b3a4a457e524f54f9152c55f357ec6c2be42608af146609f4285de608b757ab62a4849f28deb29))))
(br 95
(br 102
(br 121
(k 7 11 0x1451523fcdc54b1496825eb612f4b88cd5fe86c5c4453e26f1143676435371f16e4c84da16854d54242c8590b41d543fcdd4b29145598a562a1a1364b922b3295f31b1424cc52a44ff1232910343537453591b4245a54a26d7b0d252768a59d97b0b13703449111664fcdd1b0f68dbfd8a14b112168195214a48c2d673716642d1740d375554b290bd59894d549da166552c34ff25)
(br 72
(k 7 12 0x1159ac6c8ca6b0d0525fa5262a96cd636232a586c5c40d8a40d1f3164a42c81c654a2471b42c1ac7b8b93247ceafd4348daaf199abfc81839a9c81c94efa589b8d88d206b77f8a514a50d94529555bcec2364a2de2b0385ca442d3240e2a32865292819d56610d46cbb150ff3ca324ed031371baa9d54e47d551378687f2dcef8a99446e3e5153d0e35581c654af9)
(br 79
(k 6 9 0x1ff43223274dc7926f3b1524d8b8c45179d91131454926375718a314e62dd16445362e3119d84c97b111f288b1637451fe4941334391bfe161fe91a64f90b392af636fd)
(k 7 12 0x3d4a113653af40e2895ec6c468a54a542116a129446a9d7b0b1235ea3621a8daf53621a48d078c91a43512bd538930b8ccd578ca148d91999a5c859fd4a3b4f554899086a6d7ab312e24c8ca14972493b3690b3fa943b5eaa9a39d44c87fa64ed133115483fc2c12992bfe37572528d90746d2985abc5790b3f9074950d9c88dbe45ba370baacec216168d849d353b4a4922770d4dd293fc454a83))))
(br 84
(br 118
(k 7 12 0x29b3927c819ea750ea7b3cd3b2062724fa14a53d6160a23e8daa5a684de1703242f53a8a3c8499a42839d91f4842149da34aa2766d52c95e70d04da9606428234a3237a8af24690bd5064f842a3e14b25819237ace49ca8e3dc843ebf4ea267254641ee829aa669bc85e6ff)
(br 82
(k 7 10 0xf31ea1fca38ac2c8ba6a40e4a8895d4d51727b117aa2b1b232928919e890a0c909f46d235eaff05bced1b419254dcaf26ef58595d556220653bc953747c41a6f1179828e6f393fd1106ba590b9bbce060758587d1dde73720e330d)
(k 7 10 0x2c48d26a24685acc6c23475a48af86c2c5096526448d319a9d43a91941ac50aff21a8d8830cb1b8b845e427ed6dfe4348da1b0b1234f8eaff4c88ba3426cfa1fe831fd1b475890d1327d242277214fa3622f51158589927c96bce224b491bf485cd4f30fd8b9e6b113d4b5321327d4b53e79c46361317eac429b479094123f197ea65fec5)))
(br 87
(k 6 8 0xf53f48590b7691b42dfa8507b1631b4bb14485153687b4ed0b22b1b42a944ed1b2528dc5c51c2c7ca3245cfe4647f85c354a12d3dc5c8ba958a91)
(k 7 11 0xc510b369eaa508d2948185af42648d08d889da856291b21a76c2d4a3f4792761c4c58d8a585a157a9f1327c8859f33d13b7ca170d528a52651762a442264a2347f9b88510aa57694528a52c8456c86a173f9e911434c222283d150d76a142161a4ed0b9bc257a10b114648892544492c267685cdc4c6227cc6d8af3))))
(br 80
(br 155
(br 93
(br 119
(k 5 6 0x84af466a4a4a494932cd8ac2c42d8244519838631d52907549c2e2aed)
(br 83
(k 6 9 0x85bd43793e948ff4cb34858911fec112295318ff2b2242517aa14950ba3aa4552ed109ada0e3fd821126f27cff9388125a958c90930616bd)
(k 7 10 0x335153b44fc2ca90ed8c85699b1105f31bb55e2f45e99b111524286348bb4454cd859525f4fc1c7a99a79854bd4ad09f83b36221139ab049ac1c41e6a8cc450b5e8470858a98226aa1a168a2bd22630489d53ea9769dc7f915204ff15a66c442385154907454c131bb55e83)))
(br 133
(br 102
(k 7 11 0x77a0c4266a92a2a9f0a54199c0c33541abc779075795a79ccc77860abcef4195a798a73bc20e6b2326b074541cd1b694f96c92a2a25283578948a53b529aaa0d4e6d26a14e33ca54a1e72517143c55da91)
(k 7 12 0x2b456c54a717a8abbc252a5869ea848529da429b49f08576a4430ab62aaf1ea3d51588886c1c3aacc7a8f3929b47ad741b5ea1747548c55daa90753ccad2f82b62a7a9db3f419663b5de1da8311576ab55e21aa50cebd039a961a76bcd4e2f4ed1355e9da20e7a4951a294ed2f48db496c4951576a453ec1))
(br 69
(k 6 11 0xf5294ed578ed4a59a3e5299ca0c528af76a44226ed54876aa506335de9f0af2a61a4459a1df118a8ef13b8aaa5daad059bb5521536922286c1d9af3)
(br 141
(k 7 9 0xbd4444186348bb42a4ee59bcc4351197a722be8f90d97bb5224d460af448982ed79a9c8a99a568a5244ad7c83daa41868e6307718452a9cc6912b5daaf08510a61768a1bb5822449a90d485dac14687aa2b1103abd64248bb5529f)
(k 7 10 0xbd4a52f0ef60be5111196099aff21a8c99a464cd4bbcc2b55e3cc4fb04529daaf31848d074fb344353ec1468ed10776b04cd77cec41857bb522242c1798ad14a5eb04cd14a3057a7698e3229c76b04cd46886cd4ff1e7112763a89dc855a1d53b4890d24a90bfde6ed54856c44548a9334914389157bb5de7b)))))
(br 145
(br 127
(k 7 10 0x53966757cbf444cb329cea94bb450ce64b8a73395a5253ebd1417e9397a8495227a9d5daa91da5e8bd3d47ca6afd8f8bd2a290867a2bb43d4bd2666afd89aec899663f45491a265fb1323642e525eacd3e2f44ca52831fa9f0528ce8d94a445e8fd4caed4ecd)
(br 141
(k 6 9 0x7e9eb07152669229c95b5da9c445153f4f553cbc66a2a2a5061faf59287eb047eb348d1daa9538ed2f47abf44d9facd598c133466a34a904aaf6aa7a8bda287a9d4990d2bd9abf60e9f)
(k 7 10 0x9f0fd4facc7ec1c7ec7c21d3b41ca37699a3357aef17a214a2bbd5a2f4ed1f2a9bf5763bc439de832b44daec779fa4468a9f66a04489150b1204ed8abbd5a1f46d2b4bd044d0a9f4dbb57609f44c3abbd5b1524abd09f4d883d144dc55deed6085994f3f136569771f10744c914684096c61124914da7c85bbd9b29)))
(br 140
(br 127
(k 7 9 0x3aa5d2560af42cd1f2f906122a553c344b96611f4bc6c4d68f133ce42ed12e16d4522335898a5cd42154b4512952a454e0b69f2168da52830a794a4566cd17a608bd599417c8a1a7ea3977251625ece626fd)
(br 141
(br 87
(k 6 9 0x3f4cd042bf448a94ad7cd7c243355da642959b29176419220a590c4c52a9c4090ab3af9153348aa4652ed)
(k 7 11 0x1071e7131da88d3c59cbc769e62ecf34ac7c3784a5229c8bd5d92d799bebe24488aec7694af38f8b34543b5114b92d37848bb4cd19aa541d6c7997648c7e5ea7083a45217697a41cf97e88d3e4a50e63caf5820918392eed549254542dcd491167111358a842d7d664d60e26aa1c542d8b348c1e522ccfd5ebb59a9f))
(br 134
(k 7 12 0x4393ef309f858975d8bb27c4fbccd7070ea5d9e63cd6615a3accd0308560bcc25e66798a385c1c6695225ead57865214754bacc2dd035697679c7eb65f13e13f99a1697d6d6656c29612f314aacc2e0e830830f9488a533452abd06819aeb61663b5226b122428e65ba58a352c529ede65d848a14bd122a510a48b3616a7)
(k 6 9 0x1093b515113769f2fd17a3362345051bb62a0a556c545c62aed48829616ad26aa2af58226d0b2ec8396c30d144d4a556ccc528529671376a459b29))))
(br 121
(k 6 7 0x89ab426d2e0ab3526d76bd1278f9438889ac6d2989822a460eed11244d2e1530d8385f1da2451a10a5b4da7d66cd)
(br 118
(k 6 10 0x41c41d5f1b20e2be37550a74ee36166539df1516e469df0744e529110720f5511341cb357ca4bd8da7c45477c0d0744d022871540c9dc1c1b4918ac4e5225c7aa9c7e9298ac4c4188a7ac1e36bb)
(k 7 12 0xcd2f4ad05bacca7ad9369d93517a58a6b3989c34898f5122cda5ca426b5b5389727caf59c6c0a1abcd7072cd9a14559a0ecd4f82db3493a264d60e25d364a5debd5d857acc2f8aaced07071070b6b39aa8b133bd5b111172730d13e5dc6dfa3bc9da06af16e77aed5a2ed7af9))))))
(br 75
(br 145
(br 93
(k 7 10 0xed3344d8bd9787eaf53f1b19a5e84fc4c12a713153f0776994226b720c9b6691313f0729cc526dda314425469b5e8bd47dfa810cd3f56e2c5063f4ed3d4bd4d8fd33431606ed19a7ea6425e852d93733af54eff)
(br 79
(k 5 8 0x17b1317a16e4698a8166acc2a5068b0f518a7eaf60e18a7eb349098a7eaf5671b)
(k 7 14 0x46c9b09b0fa7aaa5da2a4a7468ed58826ddb0309b76bd54a2cc8da9c7fa6d7a2968d81b5da2971f7ebfd1b549dc7f8768f5669faff3d92f206a1bfe36a711b978cd2f45e9ea66c6dfeb322694a36206ed1daf57fa6ceb39296335294d8ed2051b978ed292cd1da669faf57fa0c2a4ee25b1b539362529b9f91b2065e294b71ec3b6529b8f85396654bb446d4e4a5668fb35fe91)))
(br 140
(br 121
(k 6 9 0x29d110ee539371f08394b13f5389a565a4443bc7d52ed21a40a5e7f8a32363fd76a72ccf21458fa6c41cbe28b073b94e4daed0a2042cc9b2fa14a510aa711a29e7a44c8d9fea7236b33acd582bd)
(br 141
(k 7 12 0x23f0d28e628eafd14e4c92226a9514e992955e2463ecd1660ea629dcb34f9255daf44d64209f528f914f3548c7d9a1f31f7e8a714e5b484b35ebfc42858a0c9f2b289a445196229d22bb1474192128d765117648ca65a2a43b9361d54e910ee9f8f89c86990a145dbf4cd5ebb45e8c53b55227c5eaed9b11)
(k 7 12 0x51476cdc5e9da27c9166ca41c53759876a454e41c3417b3989bfc3fc8f9fe751da3b5234b0ed7fc4cee3b43abfd4e4bc6698a3354a76876a0626af0cd3b4fda5bfd067b1fa20eaa0bd89bfe728b0bd3b4cd94875214a514ebd40e1a17a62c0dfe9b0ff6282428553bfd7a2bc57d4ccd2f466c447e9222466e45429a952055396a4652ed1da16c91668bd7ebfe26bb)))
(br 121
(k 6 11 0x2a63e888bb8387f24216f534fd4620522952a626ed04367f1323686c7d361027729c40a6d76bd0fe5d85dc1c9b5b8ed549452444d9fd66cd)
(br 93
(k 6 9 0xa72a8a31b536bd102c5095334bd8dbe46294e4d90329c5892337146489630720f292f636244bd12a48ca41469516e919499438936629fa48a0626ed)
(k 7 11 0x8d2c4bd3e405f83a8e36ed04d5eab18d8818988daaac5336222548db35f215e2a47e92a4dd0a20f477aac6bf1b76a0c6698a469322548f8b38db35f20f64dc0d13102468a72ce531b76a4418b1119a4abe45496694bb41db0744cee214669fa6559af6369f)))))
(br 70
(br 145
(br 127
(k 6 9 0x44d264948bd95355363efd14d9cbd42422164abd3b4fd4fb04898915990644c7ea0c39841a931b2dacd3e1fa9f10b46e4a8c8672924de075594a44a488b93e5b8f9ea5ece54ecd)
(k 7 11 0x17a7aa9c9f30452825489314b7174fb345694e48442c253e0caf51353d50e9dbb5521094faf4ed608832cca7216166652da7d9b372424884faf44393eed6089cadca727296a7c5289f5994e9166ca41eaa91dac114e4b60e2cca748b3419ab329e8683bf53f1b))
(br 102
(k 6 9 0x444bd4fc2c7699422c5b42d3e2ae9f398b31665299523290b330476a6b0721691166fd4fc6c4f86b13e7720d4a122a553881a4488a0c858838da7d66ff)
(k 7 10 0x85a36c53f4889da53d1f799ec42922a512946dda2f494cb4ed14e48a130d79a17070f32ba2ce9f0b76883966ed8d82cebe2cde6ed23e21566fd7f82aa9c76a230714e17c329e67f9b89344506b316641a961aa910315a295e71f869fa28c9aab4858857fa7d7ac1)))
(br 87
(br 82
(k 6 9 0x44c869fe3b4ffafa9a4362f5b10dafa528b866c44ed115569da8114566bfe274b0ed3283faaf5da694d7f9178691504999849abb36530b1da66915434ff19af93b6be336531b)
(k 7 12 0x8b9feb10b142bb4cd22a336222268dc54246523f4a2857c846d534a4fa4089ba1d2948c5428a15daad07ca14814f89b9fe59bb522c52162371325b377681466e94a36ed8a90b2528dbb60e3b4fd3348a9fa335ff1319b0b2be3352d94c6df21298dbe58295))
(br 136
(k 6 8 0x6287f7690d52aa44a666264a5a29292162ba64fe2b4990fea5978a514a490c54c9295296c2650d4a6167f4f84cd141fd454cbe42155ab3129248feb491ba2a95fecd)
(k 7 11 0x3143e460ca62aad1fefd132132a70c54a4619aa7a9f7c853c6c8d93d85ca4ff52b347e8ff5690d52852bfdda1f2ad1298aa1aa5608435db2f3fc769293b616ef5d86093252ca48d90b77be42dcad7c94a59bfd9a931621e71b768f95d92916e5395a8dbe59b2d))))))))))
(br 119
(br 120
(br 93
(br 94
(k 6 8 0x3f44d58283c6460a625383c95e9383c1424e0a1fca32529fa67071360ea8f50b066b0b212265051d6624f436a6ca12667f1d)
(br 98
(k 6 9 0x568898195e19a9f244ad15a2455e8185ca42255e27c90abc2bd133d85b2489a2a0772ea2c3a8da93548734fc7b4548aa5b074888aabc6d22a899f44de56899358396e13f1364cb51305)
(k 7 11 0x16f4f94c54848ff4267e2bc84a044c9093a87d9d6ae932520ea932bec284d1c4ddf6b78ac746081d60f6515196976260771bcdb3f8e8af0da3a8ee28d0b9b94583a4c858499d45d89ade2b0502b4a1a6c4c112a7819d6522333522653607254c9290aa3a85797c90a25333585894a8424e629f893569d49293f9aa663acd)))
(br 98
(br 87
(k 7 10 0x4b6762445ea8e5707192fd14a2962afb11341e5224a896497a1c52922e95cd44ad9b2552bfc44864a265214624489296af290fa52c866a24494a9aa58ac2c1f53e42485a967d5687d2168313e38a8c8ba2694a2a7f528abc2c19cfa1fcbb2b0fec944959134fd0fa3da0ec92952305)
(br 81
(k 7 9 0x1090ab83856d35f72d1157d93584a944ae1224683a7c83a12ad968857eaf440e52525579a8426ae9340d4a4257b0b0898197a2245ea94ce0d27d2aea50d249a3452af53e206b7206a512392896c1d166948896a56939bc3e922932a241d272465b232955b05)
(k 6 9 0x818ff40d1aa710b40d02ad045e6b093f9164a50b81a94535268183f8a548d16770a5175093f83fcec2ea2e4e931274592656891cf4a548c0e0aa9)))
(br 133
(br 102
(k 7 10 0x57a7e2b606306af2913f94a46bd0b79997a24248a9cad819d44fcea16e8b109ab97aa32122267eaf52c74508a51126092652adc529fe6614abd14a60d5d4641cc11214ca242264228c675f9292ae7f2532141a955f35)
(br 94
(k 6 8 0x4d54e4d54a7f2ae10a8f13e82b0455e5220c9f9a8abcfe3aa53fabc6094a988c12961226294a7c5293149cad238289ac8c84a963aa3)
(k 7 10 0x49884d5d4622451aac2ae6b5712244c245396e3bcfd5ea50a309140abe5228c498813fabe3a3043ba2c42833a135749a8c4dd2b3f8831469f3e889ca55a4fc9fa447f0fe4d5f7570ababa8e3aaf52c546093345a061fc45d2b3f9f55e20655d3e7d518a32ae9f93f84abe3a23aa908eaa4b799a2d03091476664ac50c76ae81a8d1a1153f9833340c5294e2135749a8c4981948594a942e94b153fabd5b05)))
(br 138
(k 7 12 0x4589f5192b57c1428caf94845a4c3a9fc24e12a3093959f6af8e8af1fc425160ff2b22e4e22d464ad5e9382ab47d91d183053ecfe415161fc1169f8295a3ec8b0a3098ea4d465341fe9a56bec15aa69fe570503fd843f91309959174dc4d62e19e569bd5d2724c7f7dc755ea5)
(k 7 10 0x96a3abd2265ba6283893ab6470511629445ab606cd1075689aa0a42c1d7a20b2b1079d9f72740d4aaf14620b4b5790520aa39185eb048b91d848cd182bd7f8ad3060a7f15a7ea6a2f5098e8499425ec74ad82a8e660af305fa4945ecf4244d62dca59aff0514919ec8d5a64c1606a7)))))
(br 102
(br 125
(br 93
(k 7 10 0x76c5484a3a15f5715eed0995b9572655ef98a91d0f2579da2bdf315a2a04848ed8a95b4c4254a3102a128933158ecdc0ad3a8a14cc563a455da1268f94d93c55f28f0af7c8ad895265f2af8e8a10ce57a664228612ff)
(br 87
(k 7 13 0x1131d26a5285fcacad0fe49a0df203f8e73728a2ea52649ba8a26517ab856d5d2621d173fa063b15044a963a089a6a9499909351331d8ac2c8b8958e8ff10e25503157c893a2e32cac90a0c84841946422046593c754ac513749e2a4567224f3b26e93a1e3aed)
(k 6 10 0xff019526f96291d13747be62aad08bc548cbb51e1271f7fa94126652862a1e6ed048ebe6776a3b15a28c523b0b06291249995f24b48f90949a5a652863b159ba8c11f2b9085b875478a943d1e2b03)))
(br 95
(br 127
(k 5 7 0x10b3b5428b0994a454bb51653c0c20e664861624c2428952b1656af)
(br 148
(k 6 11 0x2955f15076a851624e674fd2b22c999e72d518a73b452b155f071464855f0b22a52833adc5b94609b21e8aa128cceed9585186752c2de703)
(k 7 10 0x769f3151f2455db070b741c90bcddb0315e2bc95c263a7c91541c15ea58ec2503628285164ed5f0707f52942485e70376844bcc2bd121468952a3b09142146a557a071585cdc146ed83a061469aa2428d12a5848a123a76abc8ec2424d46264a357be428d4219c28e8933a8d5f0b40e2a81)))
(br 80
(br 93
(k 7 10 0x1031d047c851576c0c949298e81948e41895194852dca5db071da3b50342e5206f47b05077fc648ea42858304ff92ca4ed8191d24a9aaf6122433526b292531d09f93bb60e4a49910b424a24cc7440caf28bb62b37)
(k 7 11 0xaf1378ec2479c0c3cc28e6b099bc2c848339464c94b378592321228e17378ec543fe6e4390b5184563b093fe4e22b0b81a4c2471d4791948d030a38aa070b94852abdfea71073fc41e2a4dc8ca3a79bfe4ea5458538cf232568c92791c1d0b3cd461298c93b9bc1c47666ff26f0b57891a6e870a73193b564a2c8d374395548d3794a449084790f3792bce06ed))
(k 7 11 0x1db2742cff14e29ddafd1463b50e24b0b3156e252ff53c0c22af93b55e3e57641c5d8af8abe68a24cbb20eed17a4cd4a2be2b0b9b899bb4bb13b22caf2ee4ef915f0b9487c94b0b2f43d9f214d90c2d4aaf7f8ed0a340e1676cdc81ca4294a781bfd1b19))))
(br 126
(br 93
(br 85
(k 6 10 0x4c51522645606ed0ed4a854c14ed8a84ac4df23b58245430626eda39dc8a9f210548ab440af582a70ed9691d18aaf9588e9db2d0ed96a321de3b3b13e4b48f30caeae4b60707)
(br 127
(k 6 8 0x93be4a5c4c839f22f582a10539065b988ad26629e3e5364ea16092b4ce0f050938ce857c857a160ec9)
(k 7 11 0x1cd2a1cd7a49ea6f9047be64eed12a5160e8a91341c8ac65da11e102852f68b197ca840a1338812655f5749e2a2f489b041432bab9635368e93c55dafb18a838c528a89a0e857cb2426a769932741cb79591f49c8ca4e41c1e7624f777d820c6228ca295127609151537cc9c9da67074191f25660d5ca2c0c7c8ad60c9cde45093a15f283b251f05)))
(br 87
(br 85
(k 5 8 0x834aac420f3b28e54c4d033e9131231f2268ec1d2aed1621da9f548a3a0c39a7d2ac5)
(br 127
(k 6 8 0x42ac4ed20c20e660b641bb51618a8395c14414ad215da0f923cac9f2458ac9045c1c7698a7b99883a1448b1656bf)
(k 7 11 0x3b44189122e93a0e770508eb165621483b1676c922a5882451d4eccb1f76bec40df623afb4162a324215067d9928f58895a0cbf1f223b2b4ed1ec93ed8a56c41d27418499230723d933b22622ab78fbeddb530bd3254e5898a3ee2a21458a8462b24bf7c9310c99da9c27c832b4a92452715192b18291f2149dc141ee26c92fc4564e49c56adcafa76878fbeddb45)))
(br 81
(br 85
(k 6 8 0x45c46c8c8b9855ab11f28e9478b89f0f2ad91b144fcc156882a471f24456c0d0e17b2b25691c0e0eed)
(k 7 10 0x3ecf912615b2353c1421e464ad4b20f238297e13e2b50f7751df6ed0b15b82143395646b13b5421825e942ed7da04768f92571d093c6656ed5094b0b19a8f922b1741d2649d0776cae0a29cc524cada966f105768bd215628d1628a94d768b115aeda28a70aab13b5158ea864620a8ec548ba3ab108ac0e8e93bb5f68f))
(br 96
(k 6 9 0xf941440c9f828ab0ab81c155a1433340d7aa70a291f7fc1483aad1615222d5b050bd4fbec29a439ce8a415fea1938a929c48cea7fa847da0aad1074391e4855a21ca748aae06ed)
(k 7 10 0xbf3ec21cb741cea48d4e48e2b05107918819d57e7d83dcfd074552382bb423b1f5892362877277077691531421d473d9238390748bb606ab049c158a2330748c95c15da1311ee67053f88fac49190583bb5162645f956b1246ed15a126b795c1606ff)))))
(br 129
(br 96
(br 118
(br 85
(k 6 8 0x125105948bb9287723e2b5720a56976a322a1e6872348f3a8a752c842ba0e20e7d5788d4393d4b54e91)
(k 7 11 0x24aa32b4a50a792a2a12329969552da52c8449e565dc95159ba844894614b291763a94a8f9093723d298abec284ad438a15b95e244ad116a517648abcca0a129d227995a730a55b946578a10f344a8cad43996522b49b1424dadc5d922af05b48a9dfe2b456a564de16730a395a2426ea54893356c8d1f05))
(k 6 10 0x115026e43a84cf0b29c55aee4abd10e558ad4785e8bd4395e2356f2b0b78fbcd120de4cdfe55bcc479fe24556ad538ff2dc3b9fe5d0ab23cde4a5fead10a29d120da8947af57705))
(br 84
(br 118
(k 7 12 0x43bec5692545522454eaa1256454eabf1155688ad5d5948c141232d485425fbcc568b748cea4ac459d488a42f35f93b21df610e4556f2b1338aa46ad3ce0b451395f8a111a3aa5679afe420f652c952315b8fa474582bfc246ae51921494245451fe6f2d7991f25b1110e9bc945da566292a3ad34f61d49191891484799dd4a0fb572445166e1d491a39eca38a85dcb496c560eab)
(br 130
(k 7 12 0x3ea9424c42c8d4e2dd233aab4569e6246ad14d4695b09858a69f491051498b73aab62a2fc5fa44ad17ef36285162a224b1315e65645d315774d1e618b595dcb451509a6a464252303ea2cff112de2aad32cdc79a162462a1572e9dd760ba454fa7f1572e92d799dd8a244775290b46aac9e8a6c9cb79588d089a6c7cc57993d0da62d35765345d94e4fd233ad155aff)
(k 5 8 0xbf2ac7dab623150f3146459e7113fd7e0bb8ad345293288cf479cb556c5)))
(br 93
(br 130
(k 7 10 0x7b2240ee2456f37328895342ea9a9891337478539ec89245572d12a534a695aff2ac23895284912ecdcf62ac55b1423e6e3fcab53af5130906fab8ca08f4513f4bcdea7044d7e8ab74785895a3c9428f0c5212ad49848ab56e28491769966e122a72220f69176cdd5715)
(k 7 9 0x12908f9b88f2ddf626e969e55711222968ab7d92d64b143ee121473caac5087955c465abd1220f311102c908588a0ea120e48aae5a08f96a84ab09555cc6424a41ed5e11e8b3708f3e92228e9196aac4a66e0ea8f122ab4a537a3bee2aed))
(k 7 10 0x10b5fa5abd156484ff444915f842cb592c50a55f891558bf2acad88c54112c513dafa96122de2a1e4284f652c241ccf24dcb732c555a64864b143258a7b18a64a247d87fcf57e55a949b9295bc55230511526f051378abed5a20e9ba8426f15828a194bec2252a8390752aad221428504a4da89629292850b212523fd292ad12252fb2acf683a4592ed))))
(br 132
(br 93
(br 94
(k 7 11 0x42cff23aa28c17f8a2a265a41c8924a42e6ac19ba841d49553a0e4942d325449fc4aa8c30907276898ea2225488a25e7459b9070c583c4497a8e9b8a383bce5aab10a2d94615e478c5474f33b8adc74cf4544982fb0f24284a94298cdcf62163fcb63fe66a705b4cdff2715b4f91fa28af286673744830a548509baacfe1ff1fa28a2ab2a199a258305)
(k 7 10 0x1fd331332a715478176b3332225bc566e4dd572d0ab3fcb71ee9a564ff2de7e07f124a39ba4cb78ac740ca9f2bd158e85d12a448839dceb1d5588aa5a950f69115b4fe3a15eff23cab2ea260ac51621f620e7955c56220eaa10a79faac2c47550957070811d66e558b749df7158e8446568fcdc8f88fcde674d11e558348ea470d273152998b7489766f1527a4d62a2668f4ed1f3a9151572d2eb060aad))
(br 87
(br 130
(br 86
(k 6 9 0xa5a7e0e642a94c19bc2c9da16a70f2174da0ca9152b144f87d9fcba216691f652d33859751e2af3754ca51a4e715)
(k 7 11 0xfea53147d9173fe661574acde166d10b454ba9121642cab8a91542d4a1130b5e98a9f01fe224996f159690b0e7150e65f9573d528a50fe55a244a9132d17e0d24396e73419b58a27e296af0b314b1055d5e1699a257b2b21620e6642e7e24cb78a8449742e96f156297a24e6d47d0b1073323e99a173f05d488959f685a3c7336c554b1d))
(k 7 12 0xfb17e55c5c17e50aaa36d366e245570b04fe16838c88acad3b13328e6f0b5f844c2d15558859cc958739bc5450a77277dc74509f6222fb8aab4196224563a7f82c4a59bc745894a2463aff5f8a92c4a54b45882ecdd4b1d55b14588c12961608ed5d130b2c44b52a3cb15564cc7fce410b113fd8b2b13344c74529470b5f895b144ad8aff1579ac2c47d1293c75f6bd))
(k 6 8 0x2aca122aa507fa84ab5382ae6ea385af428d3e14d8fa9437956ad8a8448fe51cdcab8589d9ff2717a56a8d4f05)))
(br 93
(br 130
(br 85
(k 6 8 0x2ae7d4b42bd225d28b110ba0ee5d54b143b94e8386960907216a748ab425a94c4d2bab885cfe0e2466eed)
(br 71
(k 7 11 0x475453045b8eda281f66b535164e4514655ca3348fa4889116eaf09128d2aa18e83ca4e8b371274a5452283ca4c50bb4b79bccc5b8a2ade3e1265ae8b4d938b74452d24c5894248bb4488a22dd1136982ad9bbec4dcfa76837cfc5b8de49d5e3b0b)
(k 7 12 0x1271435715b65122214489f6ae9f0ee24ced838915ba4e5352d0790f236abd263ed6f1d12254932c51492e9279a8911f7452d7274986d1f7450ba915bab41e52a10b45508c12b4a116eaf48bb66e6505bab41f542eda2894c9c4f95e51cddf6257571f6255da1be3b370a39aa2276c9ea60957686f8ecde1673)))
(br 125
(br 118
(k 7 11 0x12277257450a195a3c4aaac5169a5362628424542ab85d1c55e5694adc489622ad522bc9124d5a0a23cc442be77156572dcf3571572d4a8670933e922b728e88d1423cf23395f1d50cdc284ea2869a5366e18248cb44a922af0a22ba8e1dc9fb5a865327)
(k 7 10 0x4a41b4579ba8a205455bc44949354a6264a64ef902655ea19b9375148f5b88f9e440abcb0cb43a8794b56e50cdeae0932852d4795f614a64f1d25220428d14ab8892d1e440abc3cade3a25494a8a8528a559e5f2c5))
(k 7 11 0x93be49b89194bb48888cd4d297c8b7157889110fa34923293ba3b378588f41c1f49189ca489883a465319031a7e4e18c7524f299986913e578ee7d2443ac76173776a844444b626ed839112a450a22ad0ab84ac7552770ad254f3119bbb616ab)))
(k 7 11 0x7d8eb290a6995f61f624556af28616a50fa29c4dd297d92d559fd5af902ea465a29c558832acba7f52842ce647956a7055a44ba2bd6b34855c7c32abd4a7f56c1422e6e24e51c8c4d54d22e4f377ca1620e7728caf558a72aca9122a115e8508b509318f89127d5ea511fa2946578abc9cafa89332bc2dd5e52ad8294728ea528ea6a7ca39fc2ad29488775295aa3216a692710b31829371432794abdf6ed)))))))
(br 127
(br 102
(br 93
(br 125
(k 7 12 0x449f24fe0f351823068e83c65270d27a97a464fa464634a9212558a10a474ed9388525442c84f59a98d429711224e694a88925ca11271fcc5a692176a54a226a4ba1290a555612744a4c9726a8494593834c647190a557a3c48c8798ec9c4b89544c8532af0909452a1f28f1f2935683cc75193c424ea257c8532b7)
(br 120
(k 7 13 0x1432b41c85a268384dd1e53c0cf53aca41d55a578fd50c744941fa554b94e83aaf355092b29c92c4c9ac1d5e23c4668a92a9e0602aa9e364860f3520e44d6e29c8385ca5ea991060da60cdd1e26a7ea6e831fb134b820c7d9a9fa9723c4d4fa9f83836a0c20e559aa654ebd)
(br 85
(k 7 12 0x47c8c47b044c9063e4c14799c3398a7e91b8c90b09ac6cfa2af1b4ac644ab1448eaefd4f846d2b1957c1c1fa993e9213f52a11b8c9f49191b8ca560e4dc7a97b3d12a8c98b1147a5c33a7e244489d582284958493313f237e85e91988cfc9f8d8949d4a10f63c8f93fa643c8f69524606a7)
(br 80
(k 7 9 0x10720e2273f0da4190a6753c2c49d7a265074f8a6bb4990da40906bd4b8992f54efd04c8d297418f30da992f51e0da992f54e27c266b21b4cea785cdca6a8a107abc6c28c8442bf5da16c42bf49ac85323050720e60a3ca71063c945243353ea5d7b19)
(k 6 10 0x7ca22ad0995ea9c1452a3e57aaf1ea24284b144abf53e18a9f9d48f9ea992f54e47c4451f4c97a4442f50b074aa7c20d7a18c4ad1e694a932af23e8889fa14955ea9e3297)))))
(br 83
(br 141
(br 120
(k 6 10 0x23a9eaf452848a5c2447599a966a4d53d5e875234247254685b4fd2362a4653490ad2467a92c0c04fd6e7a9913e9c9128389cd6d2e8d9a885a644e4ce4ba3652f5)
(k 7 13 0x1321117cd0d2a7319c3aa3e88a5c8e8a54fa0623a991d51740c9fa0892a42bd25262d24f540eaa25349252bd26a94bd60e4a47acd5417cafca2a3a42c8d9288d0cf0b9e88ea5c7cd442f64b3328a1e4a12364a316433d048a5d8a46ca69211b252b6060ce2da7c548ed0cf2946ce5eb232064f43090b298885b25e3e47c5792f352f425e3eed908bd15b031f31f7e84f5393ba5c4f4529674594c0d2319))
(br 129
(k 7 12 0x3d89099e16f1099234ce1668d14a993faac8c8ad88d9199cc19488d12946c6452a52f10cebf358929e4c10266473d90a32949379299e16232f930485833cf632a555a44529321e44fcfe314f29925452a4556ad)
(k 7 12 0x10913246d048b88d265ea107474e452c757af10bd78c9c3d6462943f5214269248d0d44d177a9d45093788c766624689c84a38f5469da3b63afd11d609fa939238484251a5297b391831d8b96e9609cc4e4247cbd7ed2c8897a3d445cbe31982bd11a8ec7cea48ccd56971e2054d17adc74f6bf9991923a3591d3dafc94bc6960ce1a490a9506a112144afc252674754a4cbc616af)))
(br 98
(br 87
(k 7 11 0x1fa1fa8d9452af9127424d2a51da52a5c1f32b28a99a431d449331131b0e24991e2426744cac9090b9390999a368352afc20ca2ab6522368bc948c88317e41cae4b4d257351065150227c93a0d132952bc44aa123b642166931f2958e91912e4a94b1d3c41124a9274bd2b419454b21a6890c762efb12e23c835290720c34a7d2aab)
(br 75
(br 85
(k 6 9 0x46d331359f94a19d1a4ac59a427dc76360863fa361311047cae662648d27c949233c66a758dbd48e85323e5646d3f1f)
(k 7 11 0x549174451d4257f33090c4d524245b529334257f4b1098fa227a888afd5224284c44424e241a4d4a4cd672b0995491147d4a11ab32967e295e24651d23b4914a95a3b1f93855e3a7584bec474ea3ed2312656e228fd048fa23194c8fb1061dd17388f11b46522e71a4a4ca09177da33110fb464ea465224fc7d4a3b423b171e32948a0445d3e24d228d0fb4668e48cfb465263ee9248cfb7a9d5671b))
(k 7 10 0x11d84cdc52bc452966295e2524529131f7dc9c24632788f156966558599071916652bc43b89583952ab4f8a51f27725255c1c2b7115299d7f1b16623c598674a51ea5788f919c3e48bace6e7f558912a47991924b2919d1b48a9446aad7f03)))
(br 118
(br 129
(k 4 6 0x28419d234dd1eab24e5b8a533854c85e6bf)
(br 141
(k 7 11 0x6724e32a51162f4cea10ceab04e61707918b347c41e3eab20e41af6329f152232b33a8599f679a84ae3ec3ed193aacd26242fb3f4599213f4ae20d27195e89abedea3ec2ace21d52b198fa5c1669f126838c939475f6af)
(br 147
(k 6 9 0x8caf47d84752efb498bf0755f9353cdf6978faa41072b8c9190bd8ca5df64acfb5fa9420e0e479075f91f23a90a332b3ed2ea121620c4ac75f6af)
(k 7 10 0xee28499aae6e5f96e8b11a1d5265092323e0eec13faac5bc7f0ff3f79bee2620c5097b3f8ca5c5597e2cd138c8ab1064a9445292b1d7dabc20ea12ac83afd160bd8cc4d2317e2a4b32ae473317e0eabf8f81dceaa92f43baae274b4b8bf09f9fc655efd))))
(br 133
(br 87
(k 6 10 0x3e4a50eeab13726e899dd4af112b4fd32fb16629414a9ad5e6eb37892b2cdf65fa4c474ee4191d19c0ef3307728c854a835f89caaf1d1578ec245e8958ec85f6474ab83b99e52a50a58ea65e289)
(k 7 9 0x1071420b3ab87f5ecdde3270f52af191ea20e6af11579a9e28983c6c7a926819038c91f7d8753d50378adc4f91213d38a6e24e4a9181859a449f132b71524754240d320cea127d7a892064f8a1a6707558f5549d516bf))
(br 73
(br 148
(k 7 10 0x22cc199a344688b5fadc22d5b5f88b91c9c2dd1a2457f0322608f5289759a34898999d66ab7ad85bafc194f55bc4e9640c419fc19e064ba3656f11662d8bf0ea9715e83a28b3488bf24660a7c4f88cc4c832fd22a51211d4914bacd1b1b)
(k 6 9 0x27c5691b4fa848d91b3ba5c5ba6e294e22bc9711d4cadeb614a7ed24579c44c92eb79583aa5c7ebe636bf15e16e752be124e4912b52b1824b95f1d938a926a7ca4457ab636fb))
(k 5 7 0x8b12e81c8c8ea6a2bc9f23a8b9b93340c8195f5b46e4abf0a53f927242b72a52e09593c755efb)))))))
(br 120
(br 98
(br 87
(k 7 12 0x4951724427a913e95b290959578dcf4252bb27e267d4495a48c144292b46d1e4c44fc95212267d4493d242fd48b2444a4246525486ba51495a0c42e0e89a56485297da7c2af294854524b24fa56a9495879215261fa854f85692b42a4c3ed1b42a7d661374fa152e20cad27d4abd)
(br 93
(k 6 8 0xda56ca42de2683c145395a25c9ba3c5487548a9e0a26ca764c0c899564851b4f952f503ca6f3d5687913f4da054e4f92ebd)
(k 7 12 0x1fcf50ada7e363fa4c4894f031ea818f54fa9446e7a46d3d0daf54d5020f536aa43e8a7256a93689b29ca97e9d60a0b329dfb030daf51fa856488da4ca6993033d427d26326064cc7dcfc90d75ea7d5284a636851f624b1b5994e910a7122b33d6367d9574724a498a52ce061b5eb2b08514e56e2f039291b7ab251a3ec40d4e47aac7da368311e20d6652cac19d1a212fb26b1b42a7d7a97)))
(br 93
(br 94
(k 7 12 0x9f23c23e564646d1214651f577d99c126c10be7d4f8ad047155424f55a5f1b4c147cdc055b2a866a1d5fa24c94a3c8b5781d5423ecd4fd4fc1c8c91e4188dc1c83065a29450b7352ac643d5068388b20e26fd5087a9b47a9f4479d53697041a6cea06d9ea3c318da83508551b47f20c4851948e7a794c88ca167e9d48393741e46304973acd502a7)
(k 6 9 0x8e89b82a84a92263ed13338af9b8af8389ebf52e991370cab72567d90b9b92326e89cfd6ea12be3a41c1fb2381a9c8988b27ea126f0391ade0aad))
(br 133
(k 7 12 0x304a12bc1d5821d5423ed272444ae4e5bc84a19f62429f9de2624c598ee899bd5d5ea50a7528750b69f1564dd3e7f0fea79a845a945383fa1566608711663b90620e6e7f106a752cd55ebd057af66a2645384d83abd0a23683cd423ca79ab04eafd03ac6e6a16e8b14f1b8e8a509f29e62bd17a23ca73ac75820892d8993f9f455e5244d373ec7d913578ea94294febd099428995ebf55ef5)
(br 83
(br 87
(k 4 4 0x29482a7aad2964f636bd)
(br 75
(k 7 11 0x28499a3681a3a46c14326062069942bf428e997e91d5291b4e42b6553a8ce26e7e19cad9d6371d09b9989b8186d3f636c946bd49fa0640e523049ca4285998f5294339e68d20611aa1c7490a3a41d438bcd4adbf666755589ad448ea6a754a4214b690cf44a551339062349b2b73526afd3abd636bd)
(k 6 9 0x13d4cbf48da0640e0a07fa3844d6c7f8ec6dea8d0ea8e875131424eb0323648d1b81cf60aad23a40d5a415451fd7a0a18ea94ad0fd3391b2148f3982b5569b3faf666c1)))
(k 7 9 0x4688d7a86f8ea947d88d458a1294f510ab38daf44f89f24e49cce4fc754a1d44dcff05568a1166970718da7d7ac109f117a58fb93c754a294599075bc155a25628a855988ea8afb5285296d827111b599fd7aaf)))))
(br 96
(br 126
(br 118
(k 7 10 0x2b44cd033b9d450a068d156176a120eab2f53e2049112740cbb3aa854e23489a3e47903206aba4d6640d1f539d41d542bd4bc8c27cbb176478bb4ad2e755091323c7709781acc8f92781a9d222632b27d1a23e5f1671329d5b05)
(k 7 12 0x40c971424b91d4ac6423a95adc8da7d1a1d457a7d2a2621866a8d1bd5b05091a967323e973a84fc7e0a23e81aad5a1193aa5c40aac49c4991f33398ce1d52ea15ea9c3a9270ea8f09f33a9d7a2b441d7a9f12ab7468839d45ea9d570b0754a88ca557a12af901718fa551f238e9d4544929d51e1d632bd50853ab4479422468f40af55608f2454ead028d363ea885396cea1ec81a3e754ba560abb))
(br 129
(br 118
(k 7 11 0x1e63ccbb2457594c34176b77ac845b92e484ce2dd0b23522122479d4855dc94569371372550849952b3256489769b4b9492854f231164952b33a6e57859a273324b1f07a9d6421d64aa924a9b4b90b53aac156679b92b177379395e1765b24e0e29b799773325646936914b85d9b45353793a454e23ea122691122a504dcce5679a356f05)
(k 7 10 0xeaa12acaf0b349a5c91a32a7156232a726d42bb252538932ecaf09b5da5c42a9d7a284970f32454255a9d4b0d1763e4bd50842d4ea5216bd55bd45b9222a4b7798972dc5ba44ad16e1665ba35224dd5b294990d4a43690d99bcc2ae66ad538970bd2b64e2f5368f2dc2d351368752b5222a4b70d72799a9d7705))
(br 132
(k 7 12 0xa752c342855a0a78c91a3ac7c7d8eb0b52c74559422ad233ecb28758ec663e1029b2aca1081216ca4ad1f3ac64fb5d83aa844aa344dd3e29d564dc9ba3c39a9d433514229d572585af45ea6e02ed0d375094b1d2b450a4abd5384953e8d08d4faf424e9f4a9274cd1a49c973ac743ee6ead15e5b93e16e3f92f1d27d1a28693c749f5ea2414d8bcce3a56a9c1d63a4dca7569455eaee3f05)
(br 118
(k 7 11 0x10729ca287729e6a92c7caf0718391e1ea24e4ab311d2db353d4e3074b85d8754bbd54f2309790a3a55eaa1278ea435724f1fa292115e51cfe4bc75eafb1255784f9c51307f2bd3f25ab91f0e28f2be4e55c2dd041c523350e254d1438a3caf8388f8757a97c20e757a85e5713ad163e7125627d2b948428892cc773abd66b1316617713a8c952e4949a8ada2c7c0fe750fe859abd54f05)
(k 7 11 0xfb948712349b55d0b10b50a9d4b1d2165d94e47caeca632142469275dbee3a42c4b97729216539772392af41d63a5d8a78588eaedf6f5038af483a353e5694e55cad252a8af414f35a8bd576294a713e8d2529289329cbb09fa89fe6a14ef30714994e3fa7c4a94ebba2af43a94e2eca7a2ab63f05)))))
(br 93
(br 126
(br 75
(br 145
(k 7 12 0xa11da828afa0a8f20d624ca14819ea1a4b11d63e95242265eabd17a539213d49f83c6c0ce75508a7206c90aa99628b1142c916247d0764c144194e994288f9d483a061d4698fc152a11e7520c53a42855ed44508c520a958f8a1254812157b09)
(k 7 14 0x3149502268b40d2b38ac49942881a3e99628a12bd1f11fa6c0d2a10295154855ec6429c33a848dbd4ea5448d8a78186357a458a46c27e372b11f1f041ce4ea4cc4c4e6570742b244ce3e5365617a3e92b1f29699931a9c4c578a49f5932b2381f4852fc4d3f05))
(br 100
(k 5 6 0x2845b8b79184cbd60e7d053c1c83abd22c50994f89f49c677c882abc91a7e0e85)
(br 130
(k 6 9 0x4be06a7048abd8a4a881a9cb73111e212a15b812a7b216a30353c8c958a4cad33238b622c45d349ad464648d2b15b9a949506571b4cd562369998499c9d0707)
(k 7 11 0x2de56930c5214957c89528abc83af429d2a16f2b29a8fc9ca77ca0e127418a6985274ac1c1d63a5e932212a8a560e9f0aaa88a6a3e9584adc40c9f2a4673a8854c8611b455102675ea9e46a103e98a9f8985092a7b122b78cf2311f8dbe54e19c50984a728e1164892a2f4c323aba7c31495a0abe0eab))))
(br 132
(br 94
(k 7 11 0x47a3f0548c27d1212a8993bec3151e4850b1fc55b1442a7cbe18a9f0fe2ad8a8f44cdc2160a106a12542aa047918a85918214b61fe6f0544a9c9a88d9f7458c89f2ac7962c1c6287f829191fc48c679b828a5642c53c84cd1e248ff3716caa1fca70c591a0e7d96c4d54e51533318a73f8a762cdc9aa468cc850a97)
(k 7 9 0x4dcfb47c5b94f3326e7d926578972dca6c9e3f1d0a15888fc8c7d9458fc1e3a1fca71063cadc3f83cc7d6e539ee0aad15a1133d7d844aac8384fa5ca2c8d078f9d63a16e4ce6e891334a89babd1f449231d2b60ac5))
(k 7 11 0xbd1eaa132462a1a2841426d3154f230974d89bc9d4ec97688f12a4da5c25536b704364e5b9b5da56a9e0a910f52dc7697aa79183166e8f09962922a75584cbd453532c509b50bb419d8a26e4621632bd4b85b8974d8952454eed64c845b83d88591bb44a95a48dda1b4ed0f6a1091628ed3690a6fa8c154ea9)))
(br 87
(br 126
(br 130
(k 7 9 0x4aa7c912b454456cf636a710799898cce3a2149513199a0e5664ac4192975589715248acd078d892c9c2ac6f4ac1cb70c95b87192a5e56c50ad14999b263e4fcad24ac9898970a742922b3133a0841a4ca79ac1e36ed)
(br 100
(k 6 8 0x1133d45395f76ab45984bd7dda25c4bc5d62850835690a4f8854b94d45c40d2ba6a2f1912b46d2e59d7d22c5)
(k 7 10 0x41d2ab11074abb441c974a952c51da25645d06b10b341e16ed4288ea56b16289591741ac41548da5685a1562bd11721695af50a48b16aabf12a1325ea149546d4e254958bd4ac7141a15622ac255573f097af8b325d7a55c6dda56c7c859a0c975ec6c599277c8915f8b110a40af52f2b13e1f52e51d1f4aaad8b19)))
(br 132
(br 98
(k 7 11 0xaa86d5886d52cf4ad051512a52457e7d854a244492ab1232a555c743c89b8851e433a264b2b4757e25c8da1626e90a5e56858c8428973ccd41669325cf31d7daf41062de672b4497a0f24492b0f655cde673f8e95a474694884f4d29123e1bc839eab4494b79ecacdb05)
(k 7 11 0x8c97e55844aac9395256cab85afc55cab246171923e2ae16fb8ea948c9f6ad0a78e8225f71d8f86d11d24636a727a95a3b3307da253f1f528a756c14236a72c63223a95c14fe0289fd0b191124294abf2ae8ebee16bd))
(k 7 10 0x10d52885c957a76afc76b245298a314ab2847698abf3395a434c510aed64c8476844afcf50975fb1505958539db0556aa4232464bf94833c2d92a58698a0a8a95131f29cc582885952ab12542889ca453a6f2162b2416f13a2c15da91)))
(br 129
(br 95
(k 7 9 0x41411b417e9eb0b0fd4ca0a1ad1aa7046bce0a435ea4adfab114a25d3214d4d99c4c8fd2434d33a5e5679b144b871458972928b978ad9668b5b8adc94ada9a52c842ae4b233388b2dc3a905116755ba5ca6a465290d4852e679590d2a23392f250794491a29d0a3392b4bc85e6ed)
(k 7 11 0x8d2847e9ea768ad919422b60a899dc50a0a2861624a95c15dab314a8288d11af5079a6d4b0d1664abf562464912325360a59cad8a44d2b1e71f2422acee59cdc47e72544b395c8c26cb313659bf6562cde70576a5c0fd8c9d58a27275768fd27256c8d1a1fa7aa3451525489e6ed5093126e9186d37d141bc8dadc2476a123b48da89458dbce0aa7))
(br 75
(k 7 9 0x23e1eb3f20a7ad2c8ec6d1aa714e598389171d4a891a35eab10f547e4647e3224c47646f52371f4c8f51eb2b1413892a3d4eb1d588a58758da56930959c6128dc7e0ac523a257053148989b13713ab9d4ce119414eb1f059a4d1f3ac751644c3aa867e1c482c4cb30eaa147e36ed)
(k 7 10 0xed50c8c4f94f0515b5898a2570776afc25659cce0a7f2462de0a08fadceb2320e7aafe162cc83157429eabf5890723e47e0ab710a20f1f3aafdda8b20a9183ac2cc515682bb60e23a8d46420d8a8fc154e4745741c4d5ea670f51ccea23af546a9c8f8246678ea35eab11623d63a82b157f1b))))))))
(br 121
(br 120
(br 98
(k 7 10 0x26a4d57a64a8c3f8a551a7c4494a4250b40d9a3ed030ad9f72d4694aa38badc25b1b8290323607f8bc9606a5669051125297b0914b0b0cd5297b1751afc0a95d91949d473b09bc2546bd9a893a8c89aec45af60a1568d2a4478bd4faec1a49aa7ca7206b74688f28e12eb24dca79aa144ed1e4fa357a11a5f23cbf64a8e5b07)
(br 93
(k 5 8 0x8f2de0a16f294d59a08f27e8a23c9f25ceb1909723e6690cd57b07)
(br 83
(k 6 10 0x2dc8d91b94a3a8691d2070d60a9414ac13f88551a06ad24e4b41fe873514d9a85552c3445cf62044094b174dafc55c1e661fc4b8ff3341d824344bcd4859358bafc4d4bf85c1d46bd)
(k 7 9 0x1fd82bd26acd14628e1a8e9134dd9aa519a28e1a245330a52f53f2728e0b070a126f039381fe4f0556881c9d0d4754a1f68384f9fe6f2740d9ab710d474fe81886cdc86a3a895193709a26b519ba95075e84dd4a7f10a4dd4a4dd7aa326e52c0d9abf))))
(br 102
(br 95
(br 98
(k 7 10 0x2ac8ba6ea515623a88a366ea313752888cdcce216990f59ba2e8d1373dc449ba3e88a9444be5471b094cf5258b8ab46d09112a8ca44a62f25aa82ce23171295195707968a911e2229da125b3fa9419c889fd322227f46aac948897c8990be8d88911424478514491b2552a8e6f03)
(k 7 12 0x4351b26e26e4b03117528a59b90d14aab0899bc2546226364a4ab3d50d22e46c296a32944c9494a1a1021dd4aa3448912a4a310255a642244688932d464a86a12a53fcde070b11f41c508732a2446167f5288711aab54cde06ed))
(k 7 11 0x11b55c2c21296c4546c51112230362862a3d763b44faed4224ebb4b85592b4bbb48691e254915582ace3351da9487147c9d2ebb088ccd164cd761a48d5193ec59683b4a193aec939377689fcd48f9db275da5df7071164d9077684a91f075d8a32ec0eebb1fe6e0ef378f8ed12abb47c9df6b7))
(br 96
(k 7 12 0x3d6370b051c3acd486a057abb3b52f0720a3d482c0e163d57626e82c7ddab723a25d27528a120e93cb44b92a429171334bcbd03195ea0a1379aaf45ecb43fa5af50a14b5ea294ab0f55e94a9786839cd4ed284518fe1b4e66f2ac5297a76a5e0b1f8d9194350522eab17a5095682cbc42cab43485bd66e96a321db37073aca844a87695d22236859ccda6f25c3b522ab82c7e06a7)
(br 93
(k 7 13 0x2f47a9574121b1932505055414855e842af6322b44b8debd938c92ad8b2d0ed4151e31450992f5098a8a488da8f1965a54c163eb7242768a94661a0958c96e8f1ea62b2423d8aab1da49d7a9796c1c62888bd42ae1aad156c524e25c4d68e8f27e3211eab62af60f09)
(k 7 13 0xf50f596bb44150d859da10d859de3eb723e12f053b6361053788d4bc7e1aa726e8f81fc77a8cde162949ba1b0b25a9896e4dd4b1f828a6a1b0b02dce73746c32a672546a1a96ac5ea08955a8b4d1332d6289725b072573714a2266e83aac97a7e41d4e28a9099ca2cfc55a1690a57519bc35dabf)))))
(br 87
(br 139
(br 98
(k 7 12 0x1fd2128c2a526ad04ed3936a4e2ac911552894c5502455929114a2af150958ace5021464b92a570798e95a938d8a525556cd27a8199a4b8919f89796a2a9c812f5b8ea04828812c5158ea4c4f91549b26362544fa04c955bf4488ad87b3ea466a25d2b2b43f53542a7d7a1072109f21694a0c91a697a66cd456a9b155284494b350a556c548a91548bf592f1)
(br 88
(k 4 5 0x5e895236854188aa1592fd)
(br 138
(br 63
(k 7 11 0x1e24fa64107350ee20d22c97ea14789922044791d409e42e9025b99459b266e1a506ad16e0ba3ea0c569958226b1d216a1a6b4d0a5a0e3a1034b56adca689ad2e3a5f78a94475322944d6c72b0cb1d2b66ecd05f46d0223d062225d15a8129a66a94ca95)
(k 6 12 0x2a4b7051cdd6e7d055ca32fc2ca9106b71234d78a949526a28c9595890cdc958eb34668ad255fa19a7e99452bc55210640cca1234b78ab4418fd32a556e93))
(k 7 12 0x304155594e34b5291d5e8476423fa94bd7abc420ac981864a3dfb1f12b33424c9aa259a099b2d2c20ecb570c13369620c8faba4c90a4e2435ba589ad6eae8952c74252a514152a263af5788ab3c42ccc178a4dfb0b))))
(br 147
(br 118
(k 7 11 0x2769f93f1540c568284e7155d8ada1e3a4d13b7ea0a27d4927f3b8aa0c3e69a29b15afa5f1329a20aa15d82556e41542bb3b93e1065dcfc9c9764ec8aa1e3a776689dc8607372723f6828e8cd2829abf57a25b0320e4b897b3942fd0a2d644fd066e4dd06c182c6c4a94227d225152d0652153f156093914264c8451a42c10c52a2a6aaa95238875545355ba2b25120ca959ca460729)
(br 133
(k 7 14 0x1051065353556c5458905214bd454b141bf45692a295056085569aa53148a98a4eca152c742ae52d34ba368952963a304a52ae6956c148e8679aaf61226b092569a98b1d1464ad35abc544ae3a6566cdc48983290949322649364c555a11d44a659a4d57a2f494895d355b44c74569358e85b9fe9b155281673b9e848cedfac90b34989f9aaf44ed4d334bd9aa958af1)
(br 130
(br 148
(k 5 7 0x25a4fa442b4255132d48c0c569125d838a7c38d9cb340d26c1)
(k 7 10 0x10913784848a5c96a24969b41755a5eb0636bb11e2ee3614a1cd8a5dc266f3d103a28c523c62a447eb245699313089a2a829aa56364f44fd5a46ca34f8c18ec241949ed7d4d4895a64c0e6f1f14a126951761776b4a9ce8a3e55f069175768992b4acd6362c45692a930d228d2ac50659d9fc174b710632a94fe2b526c102ecac9f5baee6f15))
(k 7 10 0x5154a2259a7ec7c78ca459c9f2ceb69490712e59d6dfa20e8166b145298a4a8a5af8f121c78a65292564fd7d6e2926523c47a641072bb0a928166827d47094844094a64a43454a49083ec854af19dc542ec8ea525db057a6287f2369488e86da6d152962aee2a2b48d88526a95a2aec4991228c4a9067f478790fe5dda503150a6a3a5140b159af9))))
(br 131
(br 133
(k 6 8 0x4caed1d1578e937769571233f5d93f0a39faad9b1511f768855882c4c595d5c62cfd56fd27e908bb4857a4859a7a8c57e87d12264b1494992ad15a27691a6a962af1)
(br 118
(k 6 8 0x20a9d956a9153b189da3f5347adc2445dc155262c6c8892d4551f0da6086548ca56e25b11272a29232962c0c9fa76195538c824eaf3b8e864d24958f86497649cd636fd)
(br 98
(k 7 9 0x5da5c851039da36931034244e63afd8f9c481a12669f233455c2425c9140bf4a993f1b8ed6c48ab63c503499153350513e48c7577370ab46d1d3f53e205221cc456228e89194a0421271a2a427eaad7695)
(k 7 11 0x8ea9495334529534859a81adc548cd40d6f1f1058da06073a9994951928dc15fa1c5039488ea0aa912a8d88f46e0afd2de2a9308ab245497a4ac75fab1135668ab2de2a3d4cd7c84dd295bc563a4a5191524dd2b5bc560a13240d94b1237150a2cae2a5263e2b3358dc15fabb))))
(br 143
(br 91
(k 7 12 0x5d8bb3b93e1829f4ac60d4c5dc444f86d246a6f94085da545292b2b0f9475775347c542b62221e3a2ecad4ae0b090a99335722b638e94920a3b6a69547bf454e2a7a8f547a5223c648c52274548ca5da324ad12d4c512910a5a29832912a2ec893b52256a3e0b03)
(br 155
(k 7 10 0x3b454c143b9514f9050ee4fc74ed5485d2b5054758b1518a8588ac4462be55a54e3acd0175768e95b055486697abb2b456c144faa6adc758a2ba9f20b3f85c2482992244ad3b5524a4f905748c158b03)
(br 75
(k 6 8 0x829daa914a425215e897aed9a76c6440882a46064151d84887242ab66b144bd5746c8f5d838cbc8f0815d895588712058b578e89f475dafd)
(k 7 10 0x135464829daa9314245dafd1529a8ed7e89f2458b49055b14ed5190397860c149cbb49abe636951226491b214812448f5d87ea3cc918a91a48811daad1053e48ac44d22acba3f502bb4ad5c7c91e4442555b156690518b1112220a88c54c556d5e121ec4a9db1520a768a9c75058ad5c56992858ab515db3f7e8952ecad3248cbe47ebb60687))))
(k 6 9 0x1e23f5622369132456d9b1d628fd1930376a1642c3d61642d1f090bb47bf46291e889219492944490a3ddb030cd858a562bc56f2f)))))
(br 95
(br 102
(k 7 11 0x2acf118b1b11b42e6a7ca4445d463c64e24c49b16371d14681a3646e7222ea346e3a0c58d9d6da5f2363e51d448f185888d1481aacf107323e9752856d2f175989911d48c5d4628c8d55c6d8a24e81d14ab769c43e5223a94a1d48da44939f288a2e7f8a88dc447523678a44939272b651c5e371d62825e4e2a6067520e41e064551d9399ddb49)
(k 7 10 0x5151b0ab4cc550b0bd123051234cc7445d234cb263655b14508a1a2956ed20a0a193a3e75768ed5584bac41221d52f5b8e92d47e0ac58d895ac4559490ea52a460a88b143a8516570755bb606a905291751c6dea10738a8d7a3242a4c98bbd4a683d4ff1b49e3aa58a8a51ea5297aa3858296924d57b27096a04a513ebd4b8bd1fac951c5d8af1))
(br 91
(br 93
(br 120
(k 4 5 0x1eb0b0ad2659a3258b2f)
(br 71
(k 7 11 0xfd3045888a9e490a2ac150bb41831f829da4ad371424152996c9c2454582c7e2a0919bc161245440e468a89f8fc14194978fd4dfa9512d82836c8d077e896c9c1e6a71f07748840e0b2d36cde2a25612ad12224d2d22b1122af95684b5ea9722a819e532cd)
(k 7 11 0x25f2d3060b03077378fe4151d182ed4f89698a56c1418c773ca5a4fc763f150ed4b52260860a7c7683292a9f96c9e2b2902465a84c7e2a08fcb52247cf31562827e0e424c1978c92852d424c18fc750b7e81de3a7c9fd071094b63a426232f0f23e65a849824cc7d9a81)))
(br 129
(k 6 10 0x152b10f14a546c509194bb49487ca2276b366e25ac5789fc3b59a3b5828f1623358a305db2f152244ad09691e7f56922f93b59a2244ba0a7525247bb5831f)
(k 7 12 0x22af1082a53154a83ba3f15528529948f76b048aa16454f91663bc2c455f28e9966e23a20df3153b51e14b0b78b341051d52a47d1752c540833aa85374a64eed608ed0930ca7f23e2b171093f50222e8947c7c3f91e26e93629da4763f2766896b15e2970952962a769fa07f8a9154b58a22e918fcdd9a04c4cf1785bd4cd09f7a844c762aa522e45d094f94a2248d64b15e2a3)))
(br 131
(br 75
(br 93
(k 7 11 0x11513e9abd418329938c1424f18caf48a9278f91b2a2ab7c8284999ad951588b3427e2a042a8d9a48c6e320958aa7e4eed23e4f8bd264b14796f12d4ac7d560ea8aa7e36095a8c8e0a14258a3cab13f1b76bf44389917a4c97e8e0e24ac7c3f53213240cb51d2f5124544863ecd23efd4252a5f5585ec243b636fd3c53ec5)
(br 118
(k 7 11 0x48aac75a3c548d81d63a4b60b1b2a61d68f155493726e94a454528e4ec1055aa67e2469aa3a6f26a572329aa5a0eaa92adea5ed1c122ab9ac7e3617a4315d1f93b343149fa3e75548b328cc1408a32ccb1479030a2ab29f8fcfd564d49520c47e6aa0cad1d0750753baace3470958fa7e36fd)
(k 7 12 0xc12a42a63acd1822a59b1f0455298ea9482a3494af582455e217ac12a5157ea4c22a9aa0a8ec6dfab10ab049c6e3a82aa5fa0ea5f08d968a33f5ea4fd7a9f7882066a2ccab8ecb47cbd49fc4446d4a1d51d55c7d9ac5)))
(br 79
(br 93
(k 7 10 0x6308dcd4c685c54304e2214f18587d54bd42a50a25450a149110ac10ab3eaa62aed1463b4f24284492b1d849e2bd25a4b51b8e90a325220eb1d11242af6122f5e2c514933905142eda292b18a5ec8de225a60d164e18a4a97a8ac748fc14558855ebb636fd)
(k 7 10 0x11f42ced18af111d415268f88ea0a9347d8a47ddb1b22a7e83abf5da4a447cb6489faed8db048da168a84aaac64c6d8a13155a8b3f12a28e958f97b1b1565e8a98d97dda216948958ac9c8922a2f5299391f3d4bd8dbb5824545ec2c529924d5297a97a93b15e2a3))
(br 93
(br 126
(k 6 11 0x5b47125e8325450d24559422acb13884b51f55d1b30aaca7a92a14a9dc7a9415155a28b7317b554a9052f4c911d7a97aab23a7690b3b52aa1a4cac588955594303)
(k 7 12 0x14251af4cd103768ca559421492b41ab4849053b62a3b59a9517a6695a156bd2b6da4fd062367722a669db3f40c4a4829db1b3ba06474ac642c4fa2c4a17697a151306ae9fcdd5a07da895479304369224a4ab3f4a8f578c2c7ca3a9a9ea16303768889da2233f9aaad9a71))
(k 7 11 0x8aa944a926ad2c49d9294ed4a7ebb411a7eab5262b4a5285da588cf1b22a7e9271565095a4abf5db03019d4a244fd55c6c7ec0ddacd1fa3f4c2416a21eaf1858f1948ad2946692264a562a335122b442b25620554e32993c0c294bd389192327148b349fada2f4c92445e90b6d388bd284c9a48ad4abf5daa3))))
(k 7 11 0x8a849a5c7f62c6c254a58a91b499122ac214ae3f84949c6d8aa31ea14abd518fd0f552a8e16294549fa0fe7d52a5c46d4aa38a83d54a25a7ac6d1a7e8fd5ea5c5297a2f65a324a514abd8da8d8af123e1eaa38591d414f58d893c2dfa1fa24e3a950a34987c855a063b473fab424251c9d2623683194f13fa962ac1)))))))))
(br 119
(br 93
(br 127
(br 129
(br 130
(br 96
(k 5 7 0xc52b447dfa629dab712e478894d84ba044ba149889716d3792a24d2bd)
(br 68
(k 6 9 0x10916e5acf46492f5b8b5589b48484bb2449d1eb111f4265e58add6a7d25692a624f41a48b2bd5658cc63efd07d1a67e4c5fa2b71f12f93cf419e7f2508f2c52f9bcc612bd)
(k 7 11 0x13248952b708f5e8849f4795bad45453f2e8b11625bcfd6a6d0992ae9a648a12444c95658a3c284ceaf9b8ab3254e29aad28a4651f7e85b849f4649373267e915b9ec3e85e9f63e1f45b9564cd04849e2325227b0ad5599254d7a690d284ac48e2f4ad05b5ec243e90afd1565b8ed3f59291b287d1575365e7525eab097d1497cf4fabd324b110a7983eaf4b1299a56a97)))
(br 118
(k 6 10 0x304b4983212423f4a930682ab098a6642bf09c857a5c7ba2a743d8854e52e91929fa1ec34a6ea0a5e42c9)
(k 7 12 0x425212fcb512e2256e5ebc44e8d25f8b77883d9229d6484f4d2b70974eb242dcda4bac56a16510ab129a694bc6425caf4eb244b84dadca725cd2b5232c15ec940ad3a932f12d56e08930543253c5195eb343169a284b51514ba3741075b28951d4b598c65624c44bc6998bc41624dd39a9d452e59583195e92123e908f74d0bd9c8b5a09512d4c50fb652f6d22d4c5a6a5d92fd)))
(br 126
(br 137
(br 75
(k 7 12 0x2c4c94143795934af434aac76a0a93139648c9768b727c812c4c98293224c2053a3eaaeaf55da44c52147e962f4939984297ac98d92c64a9a464f129ac924cea304649346924d562849316c8fa92c982905236695e98447e9632478a325152564af6364bc304b5a693b314e6af53)
(br 91
(k 6 8 0x1cc50512931ec458f628433ad5275f0d25e8609cc609ed434b14ba8a661e282a4ca12a2bd30a0c5465e8f8304c31fab8a12f49a9a696ab)
(k 7 11 0xc120c60c14f13242d4f14154b4f8b55899213182ac47cb2416a82cc53f531f293ab99c4d499509052d4a15897a23693284bd5591b19d5710a5e87d19d434b0691f69626261abaad3e3c43db24830e6274c5b4aad5f0716a78a0a0cea14c88dc6460c149ca5e98bc57a22c2bd3a81244a2a5e8915e39912489070715e7b0ea839123d99d920f1326371f1f26090544af460a321ee96488c134dbd56a7)))
(br 153
(k 7 10 0xbf4145fa0a9316a7891d82adc46d1d1273141d7e12f1b0eb313e5075a8a8a250707b24cb73182ac492a3a24e9bc251b5a825d8298c7c60c944ba631d8291d78af48e90520a62c752e13a62c769a25d1d7c857c860ec9)
(br 141
(k 7 10 0x4c89b5e94123f254f592971e25a97e3c532475411f35323253a0f3b648b53c44edf2c95e8f9559cc41d623e507649313e57a0f941ce7191257ca0ec9769319ea0c107197c87cad4bf93826aab7c93558d44ed8391d2f48cd153d4d458a4341135a89da3b67b831624647d4ed4d2e93)
(k 7 10 0x2bc5e99c8fa5c324fab749c9389f23ac98385ead4b48c2a11827caad6e2fc4657b4b4dc4f97a64c9c9b96a64adea6730bd33a6e324b12f52e424bd1f3632636f5b82c71d5097a61839073e47ca0ec927657ac43e4ce41ddabd93a0c3e4ce20a7b20a674b8989f3194156e4760e20a7cadd07b18b1be50516a2b6f98ca0a8f14176c1e4e93))))
(br 120
(br 94
(k 7 11 0x60c4c25ea7192624651b4bcf4aba668f84ce170725e361828d9f7570977dd1446d267f20e46d2eb58ccd44b83e8d29799840b042044b9f47964cc62705266274378a7106b74dcfcda4fc9ed144de8afb46c25672a2c4c2c35b3189a9f5264d49b0f23ad84ae204849d4795bccd2f1d)
(k 7 12 0x2364ea4d1394b144bc744745792e7d14e4bab627051338e8fb27f131428fccc1268eccd2989c155a47c368eb135a856ca48f8932be27056291f1269989389ca44b94d4995f1d24a4cd2657a3e9966adc47c8393d8fc156a4949e93b1f13d489254eabd8ac9))
(br 132
(br 94
(br 90
(k 6 11 0x19d274796f5311e5bccc798a719cb70cf27419474dc318d2a70e6b799a2418c690c634cf5061f52624c93a7a837d93d27636465250a74291246d273ecf5e64bcb12c26999a5c4ce6b07)
(k 7 11 0x24d0b09ed163a92bcca290b9a897266c192a8492a6a20c4ba0e9320ef33f8c125d1b20e4bbce8b19093a2493a5e6a11d23b373396e89304276368f89bd6e3a97a286730447527449828f0a144982b726a8ea5e66fb0670ff272dd121a5371fca996d2e54d8249c19cb74498220c934bd15f613f8ed1447512609374b9fde60a13396e53a2422542c125e6705))
(k 7 10 0x16ecd1567985aadc3e95a4e8695aaad8b110fb628f34cca299b1919afb5b8f341c9710b2b6f39b9f6c555c744b94d9d9119ba4e25c4bbec4466ef355824d6b3d09395a5e8fbec4ee4a8ebcc1ecba8f94d8eccd6f050f34cd2e2756a4743ead44bab60ab1))
(k 7 12 0xfaaf55bb44a5358caf43cc49a66bf0f34c8972257afb8e8255f2931f29f0b5418fb28a5abe526bd8c8fb13a50a5c9992299122839f209149be57e4d56a9f12e27c94be68a23af913a977d883c64f95aaf6364742bdf65aadc5097e2bd6e1429749bb444d2e0e735474a6a6a9bbb54222476a9a24ca147caf9aa3a977d84ba0ef35fa6642cd)))))
(br 102
(br 121
(br 94
(k 7 11 0x2670908dcde6a21683cde3a25c5a53384a073792a843e53a1bc47adced4f84ac75255089683ccde4b4128a8d96b1092fd64b79b8811e53b1d4bc3c2765a2249ba3cb711b2761e978e92d16e4bc745091b51cd612fb1124b927494449354f64e92cdc4d52f1b8490f46df2b5)
(br 91
(k 5 8 0x23b0744c41c898e92d7c8f9474479032d4bc3c224a2be65a9091d84becb5)
(k 7 11 0x2fcfb25c25e362d521858409432913750bb49ac860e17f1d8483a9072e83bcc49741d031d25a8591d4b53af90a18d9379693a12b2d27453d3796ca60e504429432960bb61e9f1da41e3a4b5f22631d3e5f60579b90f47cfc243378e85b48490cdc90c3e530750890a4b0343c4b6524ec1d7e4b49a8812765b13096ca4ed4284ed64ed92c3d2e99)))
(br 118
(br 91
(k 6 9 0x99c1d132761ef292668f4c883883899ef2923d2b19252968c126e7625a2bd3b41ca49da3d2a0f2732768f4cc3c21e40c938aa651efb)
(br 79
(k 6 11 0x25a5f86093733d4c266a6f750c5428d7f0743c3f487d4d2e3048ca5e516527ec550750c6c3f6a63de5a22aa380f6652dc5652f7233075089d0f7291822752f5387c4c8e9073049bc55422857f0b)
(k 7 10 0x464bf2667ea067ba8415e539e61e7d88aabc8195e9d5f890cfc8dc1c9bc55430b2323f50325b1350887c94508631ed3a29c3ba8451a0e371985af42fe067b9f21ef19206bf1f2fb08dbf47ec4d2e4dc9bc0c23d3251652f78aa865e04ec55f6771f62757ef723217eaf988af132a18acde1693)))
(br 124
(k 7 10 0x10b23228f4546df627685c6d6a9323689828b439da750b8793b24c9dc6c878f749c2d7e23c2f6269d89dcd6171b5aa7c7da1e12d25a997dc542665b0f2d2998c14b499abdf64551d29f2d25a9987a06a63ec2555e96c3cb521ebda2832824d2d7ba0d2b1909796c3e52b7)
(br 94
(k 7 12 0x932dc2b828e3a929dd0227f1d4a56e16f1d28e5bc94f30f1074a82266f093064a1ee1fca384cde6aa10b78e8af2de12fb083cd636b51024c5265a816e9b3a88124cb74acc420e8e2556f3f8e8b72663fa640c67f60a84750fe0c2a398841ca60e4a582952d66af1)
(k 7 9 0x15a752644ee3a47455c9957c55f6811154da762555e1264a9d4998cca4908a1906819267594895244930c12662bd069594a048392144a666a2b49f893569d4126759891f2be7e990ea4c87b1dc839fa563af1)))))
(br 87
(br 133
(br 118
(k 7 12 0xaf3798c9492a3aa921e8c86487ba757f3192a3b39042af64ac11f6648932647b4e83de62c98d83eb0557211f6828932dc23cf72dd32fb0815882876932cdd322c4994eafc4cd1e40d332466f05988990c64cc3c264934eafc49899cdd32fb8e8831dc9890f8e88148a5443c54e72a4cde3a1fd210ba91989f55715)
(br 94
(k 7 12 0x496630f24ac9007729cf74387cc64a8ea742870f2ae4a4c45b89b23e630382b043d9825b83d8955ba0e1e26f357d8478f660cdcb75585587b3c93742cc49b956890b74188955b060b090a195415d82839f5310953fc266a16ec141d092531315152cfe50e1f3182820d43879ee3af1)
(br 98
(k 6 12 0x8e9314765222b297d841c0c3c9231511f098284a95a48c15e2b7055c98c3de28aa13052e855d0778a1243e2b053e909153158e93aab1054f5e24950506d98cf51d488ab09bc0e63254753ac9)
(k 7 10 0x4c5372d87dc76ae17e6317f4723293999110c71d87ac47881b502fb4dc879f69ba648e92329049a4652f18aab44256220ef1113091073e9578ec555620d03262253578ec541751e175570927e8abc56e23b1505d8ac248abc55b05))))
(br 91
(br 118
(k 7 10 0x58c168a94c54585374a63a26e64a3c4b94248994509ce8b0f0652ac9323a838a85151e9488ea3d29a9c566648499ca450d338ac761efb142192910f660c3d2104c9426d246a7159483ea444c9224852b0f26afd55c4c92a2a4ee4243d15495211f682cc490a1f3b4784852a509b4c119228432a0cd2324f6919484a9dc45521bb9e42c9f4489ed5703)
(br 130
(br 129
(k 6 10 0x2546512a771094b9f443e5a3e88f4a4da225fa0fa3c90345568811e425c8f26d02c12257b411fa3252228a48d94849755a25c8f2257a7b1fab1)
(br 137
(k 6 10 0x42444bf51f15b1515a24cad1cc8a64d1c5e95a29a837e839914c987cec8aca43d982849fa424398f63bbf68eab066498ad3d84a97b314a44ac768e26448b14a6ab4bca5676f1)
(k 7 10 0x514418b1aad458fa7afd14324c3dab68a8ec54498bd2b4730895eaae870923e4dc9314555e3b438a93784bec589158e88a895a6c74b184915948b29f25122a7eac43f512811fa4fe1e2ca818aab46088fa25fa1cc8984af68b33)))
(k 7 9 0xf1112fd12212489245fac521243c34902fb8a881889a9c3c4a887a54f3095e91509555c258b1102565abd3161e4cd0f2a694bec94c4c0f2812adf6c58a84a97b4512aab21e989194b63b5310fa988ca1e95112bda2ccc6297a43c5eb26a655c4dfaf9)))
(br 85
(br 118
(k 7 11 0x49877a1839c744990691a9c541378a92f1da9c3c304ee54d2e4a42ccb60e053ab9dc12a77abd4c4ea0b478a90718255e0f3b13158a6b477ec4c2762a275f21f58203bc762a4d5820e6c19dbf66e0ef1309da29228789a9f5fb534b896c4cc10e60fa73176a2fd83c6c4fca0c6d2e122c12a69da3ca0c6c9d9ee6e0fd4a8f72d4a60e1458387b88cb4a292260ca412295276631513147a82454c53dc868f03)
(br 130
(k 7 11 0x4d4a71321223e897e89f0e63c95e2b370f1454fd1fab1a191e971fa1dd127c8fd83cec20644dfa774482ea44fd109244ba17d1f030ef138a8fd1faa6c4e0f4707b41c8f3e85b2ba8ea5b0f10751cd240bf52a1dc40a5c43cfd83cec84a06879137ed1d12c52062250360937183478489712e83a55e228e691073068e8113b8987725e3ea3a25fabd)
(k 6 8 0xf1089c1d3ac513a20e44a758afd20640c2a69d87cb444887d1d2a4b496a541ee5a9d62c257b11041a74958784753b0f6284b62249a762a10747e761cea71b095314779d8970ef57a9c4dfaf9)))
(br 79
(br 118
(k 6 10 0x7ea3aa2c550f0f2648fb8a8fb2858221e7e98d2f1b21e0c12462a90ca54221f4548483bf4a2a42879ed923f47b21e7d894a4ea11e60b1510ac10a63d8991fabd8da5ea713)
(k 7 10 0x50d3b0f21e07b4ec3d2f0909d1e27ec757a41c83a74fd07bd153b1162b2410fa2ced9246d2a4a464c6d7a3258a3ec929131fa87ced8ac94ebe44ec7ca0f13648fd1faf94a822444c4de2c962879305090cafd12a3e8c128f0789bc57b05))
(k 6 10 0x10520a5fbe4839078297eed26228a85275f210a62a0a23c8376a3afd838852f420e7d13a42a0e3689bb5eec917e3f60a2127ec14f15e87b90578af481b142149d7cbf59347)))))
(br 77
(br 91
(br 120
(k 6 10 0x12a4a449c762a5a9310aa36c757b0b25e23ead2f63a11f84cbe061dcb52b4bd24c5696a50830a0c815e9272f29a254bd64cee2627f1d0dab50a4c4e2aad1820aa812546d98af61705)
(br 148
(k 6 8 0xed25a1f30f2630376896be50556a4420b0343d7ac110b89a3a28491142489827d089cb522957687dcb4414a185c4d5b15)
(k 7 9 0xc943c3aa84609052130f44af44162aad1e64550f829f2b525a4563a7e8f912d8e91184a8b1556844c142a912474f354d2f091654be0ac15ea0445532508a2c5497304fa455051f23cd2e4cc87a5b538ac755a3041d52f095e8859f69354c85ccc5ea0a85c0c5e8bd798bd888ad0b67d25f6182c256a8f)))
(br 121
(k 7 11 0x3b4b5414c9304de2326915c4e8b52bb24b14b92d3242757eed1130598c0c58896b256a15c5aac49f16ac9828b1305da05796a5c47a36b510540b041bc57095a986fa2be65a1f32d9886f8ea757b0f02d53a975885a8fb3394e89142c12325a8851d51e4652d225024752d4ea5d7b09)
(br 79
(k 7 14 0x324f1044d92857cbf482878c159246c8dbf5f2b517e7e81e60a8783cc164f5321e93bec8ec2c3ed1d50c6c5151b3c88da8a94a147d50c4e2a1faa1254648c989a15f24151360bb423d6a78912236fd0c942e36b57c8f128582bd)
(br 73
(k 7 10 0xbf4ec544ea2ab516b0520a42d6a216fb414f121282a16b598af42d662c913a3ed052fdfa3ecbf7b87bc6493c14bf23a3b9317bc2e2aed28e2d49d232ed9389d46c4ea373b25a3385fc653b477e88991585c6447ad48dafdeef9)
(k 6 11 0x47a371513a5a84761e9d4244e8df152363e5154ead4ee084a626f4ec54ed2d5eeb116a76b24848c1424c9044cc636b523a20662f15391d212789475acc4f90829e287a9d0650b04aebd)))))
(br 72
(br 118
(br 137
(br 85
(k 6 11 0x27ca7157a992a9711d4a43dcb4fd839f24a5354943ecb5822527d0f67524a9aa525d8aa849696e53d2e930b725c4bd4cae4a52d414f703)
(k 7 12 0x29c970948ea799ed3a3cd2e53b242860e0ca8a8eb1922afb13ac922b053b8ad3cd2e9320a54d924152646c2a7578a98329508c1105a2a5c4b8973de522a4c582d4c25d4387bce5a9f034cee1e3cd92114c9828609430f12650bdc2b8f61a45095df682993030552b98a2848325d2a25d2132cb652b7))
(br 147
(k 6 8 0x82c0c82c1c96a5c989034ba0ec925e4162a3cd2f83919324fb7c8f34ba4c7d8fba38a119250bf50f18305a9894c1c8793782b05e69f)
(k 7 9 0x216a115683cb4274ca3c8b7508b72ae5afb1193244f96e1f29555cb6560ea4dd3ea11421949596aac55a76c98d85596f2d0b750c542ae5a977dbf40e7434f96e1159bd4d435584bbec265f6b70f97daae5a1f283aacb79d8a11dcb709fa565a97055a54c596c1de70f)))
(br 100
(k 7 12 0x13b0ea27e76fd0fd4fc14628b582bcc9698a40c4fa52f114e4b8c54f96e41cb5558b716aab8189f2dcc578cb60a29c97a5c96c1c46d3e5a849ced3a24c5bc7c9d55be5fb131138f85bc4e5a1564f96f2d1561dd6e4fc7de209f24e7655be5074e883a7ca291396adc2c33b83bf58b1d)
(br 124
(k 7 10 0xb70510f96840a55130a14ac6dfa13b7ec6d6a093a3bec23a938aafc4992d2ead53a9f11d8788dab44d55a49c4e2a08296a978f90549c4dfaab22a3ce5a7e92d3f443cfba9c542adfa2ae2a94c4d5a2ad6ab7)
(br 121
(k 6 9 0x25d07558812642860e4bade1e3ec20f2d409325bc3d8b1d0b52e8c54084b90762cb53251456cb42dc4d560953165b1d5b89781893a3ca492d348bb372044789f4766e40adc4752a23b3d56aae1305)
(br 130
(br 91
(k 7 11 0x399567d266fd1158188ac0c8a982739b87b2772f0fa56c2d562b499c55e25d2767e84b8b7654565a1cc39c555a81266859151032d1317e8a342de28ac7ec63f498a52f14267610b78a133f41c0e6812c25db1c555a266fd28699840d86c7154258b1d1159698220420c9397aac4f89320c7797a3af1b1855e531515a8ebc61713)
(k 7 10 0x1f6fd0b649ac658df685c54789fa3ed0b8aab48189340c569a61623a5d115569a450926454c1348b58195e6e12a56c2d4e0ad969a4930813e95b034bc240e689538814b86920e5d5a8c141c96982a725d5b13))
(k 5 7 0x2b41f71556ca4838a11a4992ae2a4a48ac3d8b1d))))))
(br 132
(br 94
(br 57
(k 7 11 0x1f62dd6a9f0ab2de3a8913755a1e7b0304ef4729d5651d3712a42b053e103313048ea256f0509f24d465b89aa4aa114e5baac478a72ae630523a8293328e6af13d83baac82a9c508ab2861e2ad6ab744850956255e3351379a933102a3a396f0560c2c4e882c9d0f4f84acdd5620a5594356d433723282a1ea73d83ba84a72dc2dd56c526e829f62de1f1d449352aca3bec8ca6693c1582f3)
(br 130
(k 6 9 0x2dc930de4996ea3146478615baac5aa1e9f055c2e8e23c9f9b8615b9ec5093123d3e1e43fcdc30add568916a3c53e4dd6e58d2b25f0321e97c4d5621e97aac476c6476ee93cdde697)
(br 121
(k 7 11 0x893cc7449c8da4ea39aa8449d1b9aa3a4766619479a2bec18a798ec3cb2907a2855d1d4520e8da8c4bcce6b19112628974088925c449e51e23c612dc9727e89a8c17d8a7f1124a9470c31162c3d572d11b49d134b8ab4de0e4f455a265ab5)
(k 6 10 0x27a854fbec879e42147947cb4a11423c89e95425e971469f30b165aab058a4c9f4792d1124bcf556b502dd57193ec284a1aacfe1567b305465acdc3d982f19a8879424dcb75588f78cfe3b0b))))
(br 121
(k 7 10 0xb2957075a84ea5aab62c4411283aad8b1d0959898212a56a5b4716a4a95b37558b52b56f051568392e0d2ab27d6a10f20eb555cb45b95b2dc4b6230755c758a26244cdd2725c2d66eb11124badc4a9473d83b96ec5448b54baae0a7d)
(br 130
(br 91
(k 6 9 0x14242cf244ad412675126813dab44192e4f95a0ef3340c93478b53993316a9310b2c56b031fa9da042d616739b92f42c1bc542d96a51cfc5492a509ec62a248192640a5d567d)
(k 7 12 0x9327c4fa048593e089a3a14b51125ac9d268f12a224ee3047b28e6e304ad1114a9ec254b52b6870b5389323c3fc547b09f9794640ca344cf642c8193185b1512771031b82d6072f12681a3c58a8cbe216a30ef0f40cf614624d0328ceec544cdc24ca39bac60d2a324e564be062b4b50b19a56b2f89a5cfaab))
(k 6 10 0x2dc54398969f556c505965a2075f595638a9a55627c8ad4c569a4e6b507d2b456855c54fab5888752ad4d454c58e826f4d2ad3a1779bd34ab5ac55630b))))
(br 91
(k 7 12 0x3f43250f7690f1424fa1f3b829e620afd30503450b58292d485da17a62c74908c196bb45496b05878b516b05039d5d0343ea64ad2d54982ed8a88b0aa45c142a9166084bcb4c1a9bb5faab18a0934c8673dd42ed217058a890bb58329)
(br 121
(k 6 10 0xbd0bd3163a1324f897559032d3260a1dca28992ac25556771453c93a9f96c1c55b04596425949f96a5ddb0f)
(br 85
(br 75
(k 6 8 0x3c63a1264e63ec57eb248a95925ac9788c94b5fa154349932d5a915192f13f4454f134992b597c1413f2d8789f4762a5060627dfa43c81a74c12071526a274c196bf6a6ed)
(k 7 11 0x3c4fd1ec829db15304127153f44990ba3bc60a1528a9fa6095d0b1153f5334776905444ed46c4b60a3f5da88d5c0f2c9829db0f4fc1c3c4b53f592456161fa78d5ca31ec78a241e68f1503cd1e2a25a9896496d2de251dfb07828fd21e909fa7b129a9a161e498a529da3c549692d8792942c4ed1e2a4c4309173551ca8acb3b7ec1ca3a2a9ab05da77))
(k 7 11 0xf15e9929710520ef15e89d20ab513a5aa5d9222b2f41c83a2a8287ea75927d9dc2b62a7e83abf41d633154ea5dda9309d5884853aed7b81fe0abd78c2c828b50b1a5e9741e0af15e8889e2c51e31d05ed143da0f0f0ceb578c14628f182bf59227482bf42768e8787eb250f7b9ec7ea1f0725a274ca1526f8288da1e993c91b4a5431511b7e83c93b0f10a4ec54829322653afda9a5dda9f))))))))))
(br 95
(br 121
(br 102
(br 118
(k 7 10 0x10b10a50926ff13254877529422853a29452d149d908a29ad0b1eca293a9b9295b26460adc0f64db069227676a524a52a86530f0a528c60a6e1e26c2a2a513a939bc2e4a182b71294dce61adfe2ba8d4ea964303)
(k 7 12 0x24625d4a7cc6d0308bc8484a1e81c954a0ae4bc957a1094997aa58e883932a30ff8da1e2428d81a96529d137529375e81fc9d9bc25464a4bd0bd3a8a31fc3fa049d52c742757b258793b146bd8d89ba94b717a146895b894a1cb713a519273752c96070b01a51aa38e93728d4a2949f24c528adc5cf949a8e36132b70771fe76a50d64c8735b94aa387821651927372de4aa51465bca606c5))
(k 7 12 0x14b0b1325894d4954ac50e615652c85feed11b13342d4e9d81846d4e2369320d633d20a88b15fe1a49ea94bd206ff13d5ec6c40d4a26c9791b335ea745e8a58d881a953b0b09ac1d1ac5043936974e892825ce2839ec0dfe49636b184ad412952c3c529562ac94a9617038290f263033fc40d3552a0b09629214a44a52112991a4331529217fc0ddac1))
(br 129
(br 127
(k 7 12 0x52a7442d4aaf14acd13342d7a42d4ab506090b46d4acd9482ad4aa73160a9109b21683588b17e93342caf3f57a19d2124292aa455b05db390c5126bd0a98296a24dfab13b52e25c679b8c53b462a0a7e89b5496ab1938ed13613382a2d6225d8ab5126cd10b76b056f2b13a2f5053f490bb55ec9)
(br 133
(k 7 13 0x64b14bd414ed0ed6096a1daa913a8da0ab53f92949476c851b57a943dd3a2a5561dcf71e244add460936291b5a93ab120ac9064cdd2651af44dd0648592ed5785aaf45bc54409562dde3050f74ebb537310ab5289d314b55884188d48aae0a24b2b5ec24146a9c9515409e20818a8ea52a6c3298a52a8e522dca324c84a0c13a9b878a714b3726e94add07255e88721f531073748440851cad0f4ec55dacd)
(k 7 12 0x18a4256a0c52c556af1067bad57a1ee62abd93110c916ab1438b520cb1325263c4315463c536a50c578c256e12f8a8a562aa45298a2462aaf08d62b05570512f48d3a274c19892b04994745486469d2764e9211fd56a912b43d36484734c556c1528c920c9099293043d833b4393b9b894cee0eab57897c5441e469791549851937295bcac2529b5bc3d9aed)))
(br 125
(br 81
(k 6 9 0xc54fc9d821271542d9af916a2254a6299ab70338f18ec2d3a425ee2228ea170962af44a48aa1f453054a22eab5788599d9aed)
(br 73
(k 7 9 0xff0f94e9057fc9c5ec6c42d7a48893a9499af63a24e32637177eabc25caf14ac57f91b2d48ea5c85a3aaf5e83162e85abd92f10ff76a360ff4badc1fd4b2712e5ec6cea2dc8dbe522cd0cd5b90b14a669d484a7d7a3f59229421662af335daf7)
(k 7 13 0xb51fe4fbb44e9feb10ed3155ec91e23b5fe3fd9ab7085b361e22a43ddb53398c90cd97bb417a6721d3a788bd3b5ef0b033a3abd8484eaf5e2ff1027f8b52f5e2b799876b0446d7acd0b53356e5149d7688cb357af791a6c7686497a9d7891b1db0f608992749121e6490e2248aa74ed8b9cd5eab)))
(br 133
(br 81
(k 7 11 0x30445622f71055ebc4888f15ea6c275563ddda20a10b0587bc57aaf0af2361c4814ea957b1d11a2ac52bc56e06d4093a20d0aaf10aa504ac9f42cd440c16624d51d52bc57b0909d769152dc579178789f4ebb6ca2524fa742766f0909f49c6c5a92904fa1653659a82053aa58ebc57acd)
(br 73
(k 7 9 0xbd10f373fc11d4ea94fef10915b81d5e2bd3fb348aa3a4249114a5e9fd6a66c6c5287b5e88eac48ea94bd8d846d4e83669214550711d5e91d64c6de2af212454ed5287890aa522a78c256a0834e94b15192bd13a48592ed5788da9422a919492978adc5a9193aaf48a915409154ebb59af7)
(k 7 11 0xbd3fc8b89ac257b1b16e43d4a76b042854a2942373552ad57af10978f6f1067949e228e674ec3c48ccf1b5eb34236b558992236cd0ff99c24f15eabc8da2a5e9da2dc78a36465292c8ea27646bd66bdc4553a5e8c520a76a85824243fbc52143c879222970909152e2ef113a22a5d1e28952c3e8605d4e97b178d8ed17af183a0d5eab)))
(k 6 10 0xcd4762b1716a62915528454c58ba4d9a9f04fbdccd918934f41f29d66ca423a9357b144fbde2ebd0969471d3061e052ca5e2bd3f5152122a4c17f87e9e3171faf91063c526ff1fac957b1636ab)))))
(br 129
(br 102
(k 7 12 0x4951524b0f0b5848c50b284cac44c3e4a8acdc528733a860923194688931439a343aa4a2ab4b8aa6e1f291464d95a2f529aa8bd5a89328d8af1232788a55a8b54481199ed3506a51e248d1b29538419e25ad343c8ad4591f4a4cf2349bfc4a52662892c2cc5878bd12585a956af30418a54dd14e61823ca6d1e26c2dd4d411467b0e626d828d9488aa2caf052d16428aa3df6ed)
(br 127
(br 90
(br 98
(k 4 6 0x848b157cae0a93084cf51a2350b88992ab)
(k 7 11 0x1252421929b9296c44d252360a8b24648d562d848de705266a5a4697a9516415112469b23288aae7f3d136324235e705458f118c732bc8495e9b0a6bf5920c72f1e66495e0a8b448bd12225e5e4f495d351a2be830549c7c26e3e079d75171f8293148c45c7dfa22c9b0ea4d9061b5272b212499362233f48d16f39eac44d8890da758896226c831123aaad4a1d484a0d7a225930b))
(k 7 11 0xa0a530556a4c55b1414a91122932c60a41464a24b17e895bf491122f125664aad8a4143263efd156224c564c85daaf046906b17e92b3cc2451a56a4ca727a20c7d7e9e6b18287994155c940ea52d055721256157458fc15daa91567e94d244f329e0a11a79aad8a09146a161fa75a0aac2ac9b1368d9594179c15dac1))
(br 132
(br 130
(k 7 13 0x7b18a28e9db151b37020e9a8d2b55220d5e53444927595a8930f3a6a25470b2165898281112588b1a28930f6c52c41b46141c2d5e3150b608499f44593649cbc49a343ccfab129aacc2d6a8f25e4bd822249116a752b63e0f7471825acbe2a11aa325e28e7346ad58a17a46b04af18257a4423512a305ec951227aa69762ab585aac0f7474b448c958a235471473dab63e12256cf616f1)
(k 7 11 0x55a956b250752b556106b558c54304b592af429b0b2c56a1831909b9ce9b0b5e98af30bd156c522a62ab55e5482b4d246b14568eb15089928758ac2c4f58a20cad7b85366f258584de16758aa3c13d3e95a691319ea358a17b25858750d2ad8aaad6b11))
(br 137
(br 118
(k 7 11 0x5053b54c243474ee1e51d92af20aa91150a2b26a69157826d2251bec519372b13625aa332c3d8329091a39294848f92d485152bc3c13f8fa25fac904c515a99f4ae41515294f69157893096d061f1f1054565690d1d5225248c7ca72629089194d1d82ab)
(k 7 12 0x12d2a4b515e5496a4482d47ba39cd4e8a9620f658c54528489ed8a5e8c546b065215e2b52e5387ea5b0f16ac9245131f0549ee8e2d65f1515e235825ab15564b4fd23411a89988ad4ba529308b878aba3a9c3d88b28d4a22c7b48b15e305))
(br 87
(br 118
(br 162
(k 7 12 0x2841ee2a8fc14ad8c52b45acaea52c51656c3ec55370f090ced0f4dd1f478a1294184f649ab44a4d29132bec949254d83ed26658f8731373ed266590b244991514b21a382f48a3d8a1aa71f314bd2ba2444a961e6487b11f6495c3da9522ab)
(k 6 9 0x2ac0ca8b9b9570f0838f72d878c529583290ab489932518a43c91325126088321e48aad4b2112e20a94a45f61114566efb11585c15062434742c454fa52a4556156914859331))
(k 7 12 0x16af72c41630f4c56a24d5b1510f252fb2ae2a276a2956692c56ac50f651e6221f412ac7b14a5e8ce48993318f898c7ca2c552616b3124464a767b628b53f47ecec549fa5ad1563052424de4a4652510f60ca60a078a254b050b1368b18a8ab3c60ab5041ac56a78992454f18287d2425a974c955b1455a0a7885593641a0a895aaf6630b))
(br 82
(k 7 11 0x8b2ae2ab5087b04a697a2247555ad64a152ab2d62b0b3cc27b155151258846946c542de220c46b1455a9d8222c9b039c2d22a72c61f5163c616892c56b0513722afb24251859398a748aad82ed089459627b8829cc90aadda3140db2953923216469cd8b052520e7370e6ab90bb5823ccb13dc1e68b9b895a247555c2c22c448eaab3c61658c156b3b)
(k 7 12 0x1fa7697a0bd85c15e2a30789693c6168d82836c1482c2c20e0a4492aa75e90510546aaddac10f1539ee58a2a2f45eaad15858bd3dd2d08f1f4eb158888d42c48a1ea2a2a4987d58a168f21e8fa2a1d616ab23e1130f85bc60ab5)))))))
(br 121
(br 102
(k 7 11 0xfb24d0b0ff25ca37dbb428e6e7d98b090a2c75f616a3cd153614b1d25214a7328e3a92a261627614b1d859cc5b08d294898e90b3992d94a8d8a09b29676296429293b26e5a73276295368f0a59d9211825b518c14dca5db0f)
(k 6 10 0x859cc3e58a17a82882a265b1f55c4c26ca58298a0ab234a125e531376b04858ff998a5284bd222ab8794617b330bd44869284bd52c2c828a325b0788b14e64f52e2f50b26a82b158309))
(br 125
(br 123
(k 7 12 0x85c24c53f42bd4a1068795aaf88c5413549c5616cd16a4554a1271722b1109322290a0e7644515a2bb55e4545ea2b118482be320af49d4e2aed66a3c2949115e5286512ea589b05da12d76c4c44d5a54d0f44ddaaf8aca4648c517a9ab34948af52c5616f1)
(br 87
(br 73
(k 7 10 0x3b48fa162f4ad88a3a42d1d82c2425e2e25e0a1928976bf48b8972263a47616f10f96696a3e6720cacd3c63a3e50512a66c75063b52220c8b23c813c55b1517a475fe2f4ad1154195a8f3fe0a08f8abb44ba2b057e85e994858812f63a4651d455da7ca0c7cab59b33)
(br 98
(k 7 13 0x1033325278c4c848ed4761e02bbb4f9458d70f89aac4766e454f18b9130ff8488ea8a812ae2b2b45c29556788f194c3cd619b0f1570910255c548abc6163f4cd4544548ac2d9a810a69454a84bfe668323a456169487ca3a85c547ca72444f94762b0f559e2a3)
(br 118
(k 6 8 0x48529129a299494a9415d224a61e1f44f9954b1509926ca38ea1e45443d1599a3cff41b344191d4ec456a69b28ab7aa67b0d657cb199a0d1e0d68306bb193b87c4d56fd)
(k 7 11 0x4744760b093c482bf44db3425dfa669e219aff20b3b4596343d57131fa7899aa3055d0655cabd0d46f18e899c760a2d5350a5788f220ca332c759b0b0830ba9127c99c760a154910aba0ca38ebc54a21f113e56a0abd35068110647be59b1511d12b052d612415fab1))))
(br 135
(k 6 11 0x12d89946ed02251651a95158598af122a8584593715889f2b5115859f2096a5d1594c4ddac1051b15f217a8328e1626641a3ddacd)
(k 7 11 0x23ced085c251e7fad43b53631476a171552b0415b1547616f111e78849bc61623dda26a295db2147452c25fecd1fe7e9053fe1247cc53b59a20a89a3afd42476b34f11514981d5271d78824cc182c7d1d84bfe669714a295da44c5898a768b140c75fa4150b0c145616ab8484391249c550b21681668c518a5e89126b1f2f59a294bd8ec2de2a3))))
(br 133
(br 81
(br 120
(k 7 10 0x4251ac5131244a523f09369131264f63f0946c144cd3943e6210f98c145284ab0434a962f3584af45e91f628af14a60d5c4f906bd47e6acd098a6f1557884a849346857a559a2546d26291a4d7a04b339346913750d0655abd4b1d)
(k 6 10 0x3e9daaf17a0faaf2f4ab5aa3b0f22a43cbd94bdc5a8a6ad5122f50520ab53058a4542555f0512587a6ebd408828a54158a7d23462af5570923224a8eca4204a594abcbd87887a94f92f56acd))
(br 87
(k 7 10 0x2b484c14c91feb5082ca62a66a0c2d4cd456a6112cd94c3c8a85ab3512f116a4889b18a76a3a838791d21e8ea9487af4828879cd7ab50952f4a541b161209120e3aa52d42f53d41b15e2ab1925a8bd2ac44a2ab526e55c16121ee8a994b5668bd314aba42cd20a44ad45a91d56c55e293)
(k 7 13 0xff20a8aaac84b048c96acd089c156a669053351d23b139d86495b053351d8f8cd1155ad2482a3a11b095a875244a6ab59a9399bc42b63a0ef1d5284c60af12a21dcbdb191f4453b2f48fa221de768b52905262bd0739e97aa584aad6a4ec5ec245e9da9b6087316c2365207319e7a7578af59b0f1da5e90f6696a05acf59abd788ed1e2b52325a891ad4418912d6473578b3526f7)))
(br 137
(br 85
(br 135
(k 7 12 0x1397ebe45a85ad75462775d578af4b91d235e2146399dcaf54c14968a3abe3a2d5f3151051054563ef95aa9c5e8f92f5463e56a3e5824742629c9f63ef957b145ea5a4b63e1e47747c4acb55225b1f57897122af22a5d25a9094b948912be4a8aa2582ed)
(k 7 9 0x7cc54ed16a609e31f0bd629da424fd20af1212325fb4b8f9269707ec763e4252622282c248ebf420b475ebc58a28e4b51f8e81867f1f24d22fd76a8c3f47ed8c789fa898f91d3e62a1e24161283112225fac96285068e153479f92227e9764bf5daaf))
(br 81
(k 7 11 0xbd21ef90bd87bb45387ea1e7b7692705087c545ebddf243ddb5322a3e4bd628a52f5ef2320a16305848b17e8bd7b8a512652c162a24d9a811da11a5ec144b4b5d152e8abb61e1158c8a2b051587bb5ee3e50f66ca43dd3e629fa8e8af4b44f8a58e8a146c7c4684dc3d1d5ea9c48a4c2f53e24d1a2bd333db160af1)
(k 7 11 0x2d4cd0c182c7c5a89382c546693b3361eed19a5e93b76a22f71fa7b9058a9053dc82c558221ef966a04768ed8a82f48d829db0f11576bdd821264b91af71f30f66ca45a88fac4ed4b855d2eed57bfc82a1e0b57eb2457c748792e12a8957c163e15f0520b0f948a124caf8a9eef1)))
(k 6 8 0x8ec7c47dfec54b946fd11d829fe22b1d3fd2e51bc45398a20a4f54e8aad4c1528c52a414a898fbc63b0f))))))))
(br 121
(br 93
(br 102
(br 91
(br 90
(k 7 11 0x20e5f34c7c89a16931370309b27e468392e0ff4bc4c7fbec22d2e1fe7d4f845aac43916ff4ac1cd31120e4f84fc8c1ad3f07121424d2973e82127d1e4bf6525c1a52d0d321b2c1d2a083bfcd29744af496a524d9034b51f4788697c93c4cf217c4b8d249c4d1243d1f25a93a3e8f22683a3e25b0734ca52af9)
(br 125
(k 7 10 0xbd2cb11474f1088a6a694751f211094091d4251f2704ac1e3a7c84b57a22d32ab908bd21735060d16271d78c7c8883e52a778e91d849213b4f9136136814ac7582097b2c454112a2ac893058b1d156f908f4a9824492f5396c3c505322657a8480d2954bc86222444b91262a648f926226754bab4768bd182939989c982f18fa563aff)
(br 120
(k 7 11 0x1072171f11f8789524c778984b4ca4b52a9f8388fa561642c34a164fc1c49c4ceb291137f8750974fcd226c8b09f3bcfcea9109fa6e89d14eaad13f3061e0ef3f8589fc2d0f3a9234fcd2958fc74819361fe938984bc349bcf444e528ed14449fe85cd44cd0f40cab2510b9892991912958f82dd149525a0b6958fcd60e9911e216754d93221e83cfc909078fcd483cb425cc142d0f8fc752abd)
(br 85
(k 7 9 0x13f43c1a5fe9707787c4c12b414b9822465f30491a5af98181ae7e970358ef2d4abe4c187c7c1d47aa4445a648491d9fa564248e063e43591e21d2b1d40c4752a77879292069f85690f4ac44d3650953b891255139fc74568870ef294abe65b07)
(k 7 10 0xc53e49523c1f32d47a643fd2a3e525254ee4dd1e9f01dd2ac18e9da8883ba55f29b1fe4f84fa4e2641d1f2268fbfcd64fd1f4d8bd1ea3a92b114791f04abb486af4ca3dd2940c4c2228f348951963a255f205f449944082fa0652954fc1e5a224952264363e6b0bd868952f5029b09b9f89525b37a9a3e1e97)))))
(br 79
(br 98
(br 95
(k 7 11 0x1eb1b4c48d9294b61e88d3c96a230722227a9891d4b49b0f4389691b4c4bf117b840cb51126a8e8992065a4d83d6c7fa12244428c284a5a21582878790916b117bd2448ced4461e4243bc3ece264ed13240c45ef252164763612d409ff291fe408ef1d10aed87a1225ab4a642b67d8dad62337)
(k 6 8 0x438813e4c13bc3c8892928b11132445032d87c1c47e0e0d2204ef0f13521e813bc1e52f120e1f47b945939454d6367511b5992d14b35cd60e6988887ca44d5ef1b11b34a55f2b5))
(br 77
(k 7 10 0x2cc88a2692c8c3a848e265b4abc48492946e222147921a755984ac4513435f2b521a849258f88d97c5ac95eebf03b50aa1599f212976a1495608853c4929e47cad50e424c124a4a8ed479e64e48d3113142d6c2f96617d0a2ccf95ad2420523a29db131112f4ed59913251113b4f25aa55ef0f)
(br 133
(k 6 11 0x255254fcf944c4dd6a3d4889da1963b371da88c961eb312912a428fa329032750894a23375a82f92b3578c1c7a90946d0f3de4a1eb3f0ee889eb31132a32d66ebf)
(k 7 12 0x46c3de46ff086ad5ee3fde31f1097f91f7bafc7f90d3fd42484f75f88fa529578c1c2761e3fc526530f598a4887a5b294aa5c3b52a7fa860f27113788546122d64f373c5660c18fc9c7c894a048ea52ed609dc3fd2993ace1e13590840ca4204a6ed93a8439a22769274d5020caed0ca4aa052e1351355cb47f894c9e6a25b2988ad4888c19484ac743295693cb460ca5db0f021d2b1f9abc60e7f))))
(br 95
(k 7 11 0xff1254e9fe9bc0c4da16f704dd262663061f374950f0b1113e48ea5ac140b153a42d1d1378593f83cd487a0ef948aac20f21496062073f41cf9868f120eab15671a190720ea310d41e7e7f1fe41de27b98e6a444f511b7a9c440e6229e7f21e7f3713b258585721c8d85095e1f4706d43d0b92bdd3619d371233e4ae4a43cc7476a3a9fcb60e24a6b1e50f0f1232266e05f51ca496c460f033dd8a99)
(br 123
(k 6 10 0x7892d3c449536a1478a2a4b274d52e991072d64e0da599f244ad53647cff222929454e9354b525515662cc8f5ac9c88a1a8f86f8995f4bc3abe45787a6d2ebd)
(br 127
(k 7 12 0x88cfe0eab05097a55cfcb39b878a644467eab839fc41d56c509189583a8532166fb24644a0ea12d57b270f12228ebed321f62560f3527ec555a1c4c890cdd1f44d7a264898fb318631a56abd038c75f62d51620e9b8b57dc467eab2360ea42c851b3c57ab39a88fa0e7da648385ac251d7d87dd25252a33759af64e97)
(br 131
(k 7 10 0x12d62c3cf10559a93f49d2aa113f3f93f23cf19a8ed26af94764e9716a155422849d47ced939130c118e428ea273525e4763e76c9d2ebd22617d1644cee15a773f9293e4ed09fa1c5a834c7de34f38cd42d4e23d51126f032f894c0d110f24c85b4085197cd32d4ab151eab)
(k 6 9 0x1dc3e626769c48983ecc69d93a645596626e8f0c69d13a515379eace4e2143e913495126f1134350a9283ba752a8121a8d91e44c954e9d536bd)))))))
(br 127
(br 120
(br 94
(br 142
(k 6 9 0x9b94553cf44c66e4f51e598b347d374b8612669e95417e464b9827553cd45391f44d2e9b09b2126097df654d3912e60d163e48d3f09b9f9b49ba5e7ab7)
(k 7 11 0x59a6e2054f1911e5396a26e5e1f6952d53e2ce3625c9bd9429c974dcbc29e468386322c8fa6f534b8abcf4c5599a43aa7a62a7e324c49b16a48c3aa5d074a9a44b89f839f643350a8a6cb714e4793ec59884fc8c3483e9853f1f9a89b8629a54f2314e9883f9a49b4bc7e7b05))
(k 7 10 0x14e4ba644badc4fd6ea110e4b96e9313a9e84ec7d0364ad45b91f2a49b3e8930b7a2c7e3a17e59c946d2268f9f49a89f4d8a129d1f5bcf56a2528f8a147e3ab756c144987d8f90311b9e93d3aa4c7d8b52467a699488997e83a4c53c0c48a82b713d498952d4d220e8fad4933ea7e0a26214f1f9ec148fa064ec9592c5))
(br 132
(br 94
(br 77
(k 6 8 0x5148c91a5ea3c6491a324666a48c9d92a842149759c1492842bdc44a9eb64951948e9eb514927e4e07521633474b96e25d2afb)
(br 125
(k 6 9 0x41c1445f2ccab272324148296b3d93a7c4c53d8285a98e6a25493935a397e329710ac524648e6e9e850c766614d4a9e49aa844bad4d2b7)
(k 7 13 0x4ccc5058c16625f156414b55b8ab62a249a923216b22acb53ea5c60899cdc62d6e3a43d233053e43d192d45a8fe62881aa6978cd6c18b05476663161e4c55b3f96a10a9711291983050fea111291ad6b33734a9c2dcc5559428c89793f355a9231379aa85192d4d30710547882a153e0c5429e4a12d54e4d49bc9ca3a0e9bc652eb3)))
(k 7 10 0x2e84faac9ead58b110970695baac26e555ba842ce7a9356841e7eab1337da4d8b1d2228184fd8a697d97e18b035384ed373e85995e7ab512688b153e4748ea9c9b91d99bed6f051421429b16683c6421632ad8684396e4bab60a137251034b8fb9fcf44da3291c356ab1))
(br 123
(br 118
(k 7 10 0x4fa143054ebd24243525879394863217b199b846566931218caf6269716643582244244854facc4d94e26d3e25d6f130c654cde42a118a484c5242b789895274316069153843a14c559b244961e0b348eae87a1632264a92749a9f46487b54d32304a94c5234fa1642bf)
(k 7 12 0x91c8412e7d1134b966692164260c6488809b34c84fa9709734ace32b51354c89d29d925e8c92d622c505353f27ea6a7cd31113627e4ba6d3ab15a92104e92f42c65369714e564a14d8d30f0da44d2e4beb20eab1a28b312ea724628e9fa5d0a485129b34ad57b250bf54859ac4c90bf29c9b4b966758c90f1454c96319568495370f3244bd661f583195e89f92eb7136bd14e5988fa5d6ec913f4dac56b0d))
(br 129
(br 95
(k 6 9 0x6495458aa49b10e26d2eb509d588b154bd42664214f0d48464963254e9216089bd150510f210b343c9552ed0ab24e6e122c92654ec5)
(br 83
(k 7 11 0x544a91ea889da829e47aa844893a971da8294241482c8d6ab70695b834cdc4893a998c98aab13743ea61192ba5c4ba46b54d893a4a8cad4a68a176c84d2bd17a0da957690524eed315220da3d5253cd34464d2bd1230d5a886c644492e9b3153ac9)
(br 89
(k 5 10 0x4144dad44944296a2157ac92c5362f4b18c85e9da699ba5c6489bc650556864d44a97696a87)
(k 7 12 0x46454c14c924e41632970b15a8b79184bc36322dc36a8aa916e93ad60a20a0d2b776a447a95a12eb77686d0ab3e8d2795ec845e9628c98a9d07ac3532588612c4895460a1ec82c8ddaa907d8881e682b78287d5e8a9274919279f9f562b59ba3c1dac924ab54392709d64a1c3c96a60adc6484aa4a695e8f5494b558a5e3e9b))))
(br 135
(br 94
(k 7 11 0x1193147d8aca0b5159c9c167193166e2a2b393a3c23afb938475f727464d223313232fb3e8a88816093a5f12f90a3a4c5194abec4e5212629d3068e1f6a3134da5c7d88f1169b3689fa6d6a3d51d26d82b712310a3cd6e422a2890d2b32a3235a8c526c8c8892d4974dd653a1022052e9b0ed90a0a8e9a582a7)
(br 122
(k 7 13 0x3ea7c4f942ed0b592b24b104eac52e2645a9829f538649da852d4c127458d450e9b08ea753224b5158860cdca7125829214951d544f28776aa488a628eb145991d7dc9c5a9da25d31a895126c486a2485db139f85089b3ebb582b7)
(k 7 11 0x13d5ac149b9662649590982ed19292899152b1868b349c4fa6c58aa60a166690bf549ec226974d89759b244797e4bac4629365989726ec15f8bf1e50525c94b06929f76a1458826d9225d629d09b2dd62b58682de42ad2763a0b39ea1a5893f5bd460a4948689192a742648d92e9f4285bd952a1a4b2a464b210854f96ec176a84a2a424de0a2758a2b69bc149f93f0d2b3ae9594ec956b11)))
(k 6 8 0x3ed131ea53aac8e84d50aa11f6f576a7c3ecd24d84da32fb20a8cc4c82c7d2e4643d66a8cc154ebd))))))
(br 122
(br 135
(br 91
(br 96
(k 5 6 0xfabd142ed089a3aed3ec3412ebd4492222c9e9dc3baf496bb4faab)
(k 7 12 0x26476aa20ed86a6f414767ea11f24f50d6490725dda2644bbb505262c93e91d0a12ae0e4bbb4c93e65a910a12a3054b4fa25b0776aa42f50544a0e7c88897b07272f94590726d370d64dc341c4958fa4292a3e7e48c47d0412a8f588bea26a622682c90faa087323d63050136a29108fa3a254e4abe65ab50899f60a2d43ea3d0d5889512ea10695aa257b09))
(br 79
(br 118
(k 7 12 0x26d2d093d16464b88392f4996a6493a8626e5a9509709ba0a84999087f12f2723659a6cc596a1482a721454da8723908c510a62a665a9113991a5a2148d913969f4f6a912d838475113cc1c9793a164b47b54a744847550865105a29d5220d24dc6ca0c350a2168717d3ac1)
(br 136
(k 6 8 0x2849524ebd2145098a4f4fa216795ec243eaa483a4e5143ec2d7a48c979ead43d8798390725d273e8b52167943849d3798c2c98a8a5ab14be9d)
(br 145
(k 6 8 0xab0ee9d0ef0d21a9b25a8292d2763aa924e2149394eb5305373d0bda28a78d817e72a2be4bd4e84e9f556c5)
(k 7 10 0x4b49d05f4ea5ab10f22625f4e96a26d82bd1072252242cc54e9831d09d9889d8ea5a25a9d93be442c58d450a09ec1636856085fc2d3a2ccf95ad64315274e899244a931449c974ca763a2a4b525ac5226ad937989f41f56a1f55359828939e44db044bad4314be9d5e8852449d25c8fa3a2766296a9ca285f4ec9df26f))))
(br 95
(k 7 13 0x2a417e0a91085bb45d43a74628ed07d26cae4350f3f0af1b54854cfd1b27eed908a1cf4a1bb4a0a3a76b165a29c8f25c3e58a85a1d3a991365489925d0909776d450b25a4952d76aa50a23c9b25d6a23c9726c85a1d3ab109b42c3ed44c54884d962851534cb165ac9)
(br 83
(k 7 10 0x48486aa42147954c6c504f9429da62cb431462cb443aa4f29d0f21e493a16a18484dc358249c2731b7cc2c46d129b5a8a11e4b78574758a8597c44837a256a9b4eaf45a97a0aa9d3e421d3ac18589d62aac54d8a254c51f32d4887cc9d1b2473d047c9cf22730b8d95b3e6a2bd43418a59a0e792268249c9b7ccb56ac9)
(k 7 12 0xc92c42757a4b450a745ea5ab5588b17692d64c9c648b54b556264ab9bb143b5321c49558aa4589563e4992c4c9898b344c17c34947243413ec4d7a2f4ed5883baac8f64d44fe162ed0b55e932246a39db2d58a3c475321dc7518c7158a764e1f2891f43aa543e8eb0d16a8f08f1847ca3a89378ea9d0754785786b245e88f4356a0ae714eac53697)))))
(br 131
(k 7 12 0xbfa2c8c5f82d52a38ac458bb51e2c425d629d0912d5925889d7caae3f2d07d5a93a0b5588b525d6e2c51e4e9571f96ca449d3a13a992de5224e5bd057b2116247cbfa1896ac5521825ad045aac56f0d13e1f55627d3a0c59ba467b07f5591e6927d7a05aa3cbf5481cc7d47ad56f23097a6c9d6309)
(br 95
(k 6 9 0x10513a2c52e438274da871624ea5e4a3144ea64c953c0c18a9f8289e98a4ea7c122c54fc144c61691ac61224660aac9892e91a644289692d53b1522c90b50e2874bac60737)
(k 7 12 0x142bd17a55c144e9272d460c15235e86096b0b0bec55589118ab564c0c11291a8497162b54783069a9697a5acdc2f5823689b5ac344b890a5a6d5086d50436af4b113f3686d96be56a8f0c12d50e2d4c12faae3e17aa12d42d5620fa0bb4d5acde0a112b55ea3e12b7))))
(br 132
(br 94
(br 77
(k 7 10 0x23c42a4e27489112b55385aa248292ac15b8571621d4af0d12a3e8eaf110a3aa3c42a0a4a92343444d4cb620a92d1d66812ca92a3a125aca3a811be5a9d4bc3c9290d878b14be322048f25e58a765a227350974ec95420973a9129d22651e1e97c356a12f2f18a25f439ac8de2f7)
(k 7 12 0x44c98cdc47c9c7d90551e269716a16a8f1830f7d886c3e26b70b74b8c5788975a82de5a9aa5c62a7e26f72261272f2fa4e0b53a8ab28eb558c651e4f9114d42c51e7885f558b2c661a0d2ab4be6b473f91d27c27e5f44d576525a51cd24fad56e23cf108897d1e4faad8b07060a84b59b847c9c919dc47adc51ca3d966231646a78789acdd230c591c3c9aa5a91bc5ee73))
(br 88
(k 7 9 0x26d2ef712f07136bf02fc660e26e97c65ee5b92341c4bade3aad056a6d2e4dd6e5fc149190d13a9b4b87d87d9ba3d0d5b89d13747cb40ea974dc35ee1f42e93b2513a4fe6f2d0892467da6c357e047d1e330327e23293a1e074d1453e8e610e7181c4491c360eb5)
(k 7 11 0x5bab41565d05d4fa748383f8b734c1d56274974fcb56a1ee4b60e5bad446cfa4eafc13b254b61e113254b5b2cb60eab62c440eea741c1d52e83add5a41c26e8ca5a9134afc7dadc0d3371119bcfd7e0b7969a42dd131187888cfe0eab62c7442c34b154e2042ce7ab512d918adcde22c54f846d0b3d1f44b51187891ad48925a919b8a3a6e8955b157e13f8589fc751e2d53f3714e182779b89f89c3d6f05)))
(br 137
(br 123
(br 118
(k 7 9 0xa29c49b0bd27e431913a2049d2de7e12a912dd3f2d13f3792330448c97909f492a6a4a65a914fa8418a6f4fe5a42c17e7eb790b2425426d0b651414d96f459089b2dd45948bd152a1928872dc91a7c4f96ea116e62b244da5e5b0f)
(k 7 10 0x324609195a846d2e2d53e7d90af48c9e24f96e1022153a9712af14d89f2dc4fac46484ba6d629d5a84fbc41a54e204a9a744e946f143b258b2d1e23c42e8914ea7c10e9d4dac56a21e96c6c5661ea2a744ea844ead57b2509b879e26484bcb45bc3cf1568973c4c10a3a5e1e1d5e29b5e84da5c5e90f3a9262c4fa48adc17d620be53add928716626df278a7d6b0d))
(br 135
(br 91
(k 7 11 0x284a930427e778ebc43b8ca5583ba46532d1627c9451222849796ca63a2842a50e489de0aad07d2860a2c4c93e4589f2a18680d6ab34b248689b39ac65ab525a488fa1831d0c18ecb4d2c50953b89150919475290559e4fa4fc329dd232d8384acb52e0c596a44a160bb43b8892546d9096a6085a9834507760c34828718ebc536bd)
(br 79
(k 7 12 0x1628eaa44dc14589f21f4969752382ad4828b53c6b29188da1ab53c536bd1312f966538c12748ea5282cb50228b1d0fb2d91b142f491097388fe2cd36859093a1427b5485050d4a50a5ed14c528b056081fca291cca4ba144b93a9504b9fc712a50a50d194aa44599829b0952042ad5305839274652e7d0ca55b165aed)
(k 7 11 0x789a48515a4e91d16691cb58a769e4a116a768fe16b2d3b6322a72d62aac4e8695a82a705594d32d628a2a5a9113650a75dac90ae5a88937af447e3a829059689d4c84b5369d21a96936b558855cb426e5b0543592464a39fc9099215e1a1f4951d5e220ac1408811bc869d53a9b5e89121a7d1824e95396c9c9095396c6430516408b297a96d05454ea6dda97)))
(k 7 11 0xab2f50523a8298a2d4c52753e2b53218b2d435923053148d7a4145697b1d064ad4bd868ad182bd8e8ad20a953165b5717a254772169b2460a0ea7706d514eaad2f63b3f5b85e992c503fa7ead2f662948a92dc1f53ec596c160ef1)))
(br 142
(br 135
(br 77
(k 6 9 0x78a9c0ea9292a974eac41e52a62a7c25642254c5968ad3144ba54f2255e23142da5582b704aa5d3a10305255821024e8ea972dc6089d4ba9c50c751029d4ba55e2bd)
(br 67
(br 98
(k 6 10 0x41cb32dcf25fd144fd1e5748955aa40baab04da2a663e88a744e8a2c7d56c10a72ccf254cb35f84893a60afd3e3ec4794e793056e20489274a910234b05572d)
(k 7 10 0x2a454cb44fe3ef116ec10794b552156a93a8a912f2d4abb41e64e548f130455cb52e1e44b4c12aaad4e29c772a4368ca3cc8429c958fbc44a829cf24db296208e3ba46532d5bab425caa2648144483bb4768972fd624c98e32858bf29c4c507304ee539d525255529d))
(k 7 11 0x97a29e31f09b2d17e53a7496bb429cbfa28bf29e5ac517e4b89d1a4a153aac4653a57449d2b2d768ed07d97e5a609bc348a2b04a9cb502bf62a7c949f62854e4b51e205293b827e9596c1c97305da41c3b934a727e4fe8a96c144fe3e20529968813ba555a13f224f3450f22da7e44cb440b058ab7)))
(k 6 10 0x31442d7e0959fc2c17e7e5393a29d7b0d09b2b4bd539454b53f2f41de7e0ab3bcfd0e25c2dcfd36955bc163ef1))
(br 147
(br 72
(k 7 12 0x46cbb2d08fc0c22c3d0796addf208fbe61e83cb592b51322dd0f3dd92c521625cc98189b8a14b53ec1878978972853f2983bb40b53066e7cade061f218b2d3ca9c970eda28811f2a71f2a9a3e5ac91f2b727a25483aa7379690776a7e1f05)
(k 7 11 0xb513ac9414315051257cad63eb708fa232d28b195e8ed04baf53b255084785bd1437c6e4abd08f92ac50b143968a289758a764b115abdc14516f297ccb56a27c60adc9ea5ac962881167252425a8971667cad65a60d157a51459ad4408f98fcb45eb060a51497102c1769252624b5f24b4ed4bb244a92f92892a8ac92d444a622268a6f53af53b0f))
(k 7 12 0x3c47692382890bb64b0304952ebd17ec525a608b747c160613585b1448c6f2de0685af44a95a2049504095592a75ec15e31f11127cf1628264b181a16bf76bdc23ca725abf0fa969e29f2dc9e8870bea74e84ed965ac962892a5c205213041f28948e5a9d4b828d4e9d64d14f15e8968b75697b4509f60ca45685f254a75ebc60b0f))))))))
(br 95
(br 102
(br 123
(br 77
(br 146
(k 6 9 0x13e810932850394a3440d0f94a8aed12394a1a8d9e299145889518181fe16a12369492946c0eaa4444fa861e27de2a521e0c31113ea0c3e8a204b4a24205666186941135858b1a26835b48e36bd)
(k 7 11 0x85a062dc8d0ed4f96f0fa490b2170341ca49692d42d265e9294b606f914a4ad354b57b090a54e85a94a76c3d2d948a52d416b5b4f94ac54b5358d827d0abd29413e752f4c21d4e2b5a2c448da5225b11a7899126f91f311295070d))
(br 73
(br 133
(k 6 10 0x11b26a296670d1e24ecc4710fe266a5ca6ee2d4a59da0cb49397c8f98d85abe53194cdc52c48d3d664a481832aab770db693fc351b103489699dcdd4b25)
(k 7 10 0x4cc599425296c29a8a349f2b51034243dc44f9529c47c94f3e62e2eea523ef99d9173d85ec2441c34848a55061a435f3510f986a1335959fc24aff8b89bc944de4abd0b57fcd6120f67f1feb588903444f98da344344a4ea5ad25258b860a7e761257fc5c9a96b091667cc3656b7))
(br 89
(k 7 11 0x2230b46d1a2152d11b4293b116297c46d1a4948dc458aff12244552b713e1fd1a1ec95a4a949fd424c46296e3f91b46a17250914696e3fca60611aa92141c48f3291a9d1254a537a79fe22a5145426464365626f0d4466a13b4f13e1fd2e4e97e5a0974521a1ee6e274968dd8c2166d5293b4f12e4f86b46bfe4abd)
(br 65
(k 7 10 0x1114ecff12e7c8693e58a4687f8e71154a7c27c86a645b968496169981816d6a9f1fea90febb87f9d9fe9988adc8688793d85ca5092362dc7f94c3486869848ed16ab496c7f85c967610b95c345b91a2ab772bb3d85ca4469290b59b909aaad33b85c960651529217250b73168a42cff10b4ecee4b6911b6283f4e9254f61e3fa3421b254a6ee1fe767fad622a5)
(k 6 11 0x25e4a5a9253fa8454a643f90943421285cdd0d3fc957a07f849c42243c66a7f31613259d8c525c7f88a943fd6a26e92cee16495115493b4b42d8855ac458a9f)))))
(br 98
(br 129
(br 91
(k 7 9 0x1fe763fe5685a0c1e616879fe1e52699073959293c6162530f10b5293215c84a227346cde76a307d1f27f1e53219ca30be4a4ba7f25a928c194a227346aac11b553c6629690b929314b498857a4ca42ba172587846ca52d0da5290b44c963e9b)
(br 85
(k 7 10 0xbe3fc7341ca447d0b5290b59c943e66227a8d888992342fa74c10ff4191a6794d5c29e8d5182369e8fcb4e2264a913246a8c5994a7c9fe9228c789fe4b1725a3988126496a628d2fc1c7687f0fe39a4d4a294f94e9694a5110ee0f3652fcc494a230748c1e66288a9e91be5321dc3b9e4306caa799c91a9ea3129444ba45d250bf11a79fc3b5112b9113b9cd1b37)
(k 6 10 0x5447cc6c2fa227ca754699123a2887a0f450ce23582ed3c6528481dc679ea362246c43d3b0b0849fe768d8a385885acc85a8ccf37136499463f91a1fca378c5e4aa5)))
(br 135
(br 85
(k 7 12 0x2cc46b043c4c194a94f91373b5459489f9827ca633713f5287111a7760d263a0e23ba964b1f252132b70ee59982818e899235db2d11a0772fa666254d417689913a817cbd43e8fe475455a54a26e9f13f8493c7721226f3f4969e7f13e27ce617ca5a7a8d1a474288ae43a37450ff21ce3254b552504a29941f4be475032d059184711f81c64b693ba353b11)
(k 7 11 0x41c48e364452316745e464492d3aa31fe398674d825281489ac8589d889da675986b08d41cd610a5f1ceb64de171108bd6cd685bb5469f0f94c8474d2892449909d9a65239a354620441bd46096d36b7236475f6358518b33f8e71d1464fce63fca44cd0b8e883949de761f685c752526e3e514a288192da4b481ccd33d0d32584a3622a5))
(br 141
(k 7 12 0x94bfd567723a52846aaca588cdc3b846cd51d085348b33e4e2398f63e4ef1115d4d6629f9f24fcf93bc2e6e141919268d23a990938ea942943d8d68d9e88d96c44214f524d1a4c9251271d528f57cd8c9b8ba8c51a3a528a326c9bbd61608fa7e8a264a513fa7a35461ed6b37889fe67)
(k 6 9 0x10746aae224951d13d9bc454b09216117558ab0d31d10b3489fd3d57119ba3424e2e78834a173526685c74296691651b119ba9612a3))))
(br 118
(br 129
(br 133
(k 5 7 0x1654ec844e833a62aba9c944ce22564892cd690fea7d464b37)
(br 77
(k 6 9 0x7f0ae6712d388b792c7c2ae4294890a5292db455d0d0e294c15bc3c98a5a125449832da9892a7452b065317)
(k 7 10 0x19642a50a128d7a28d3224a94d44a8cbd4a7f1821fc6b0ee935289d1fd6645c7aa770751a341448d44419c7746c954aa90a53f9460e71f166498e7373fe56264a52dadc5b9172dc92aa4ae1667f2dc92aa6822468390f60d544dd3d91a2294a941fd668383fcde62f5246274550d69899d4a59c951aab)))
(br 135
(br 133
(k 5 8 0x9caac9d222aea733752c745288fa953b210ce14a7b2ce6e295562f49ca9441acd3b25)
(br 91
(k 6 9 0x26c479fe55a6427f4588a5a1fe6b2ae4a06b9fc844fd1b254b5eaa9145909451d6527ab049289bc75211fe55c9529338949ac8e91aab9f8ab11a41c8441ca582a5)
(k 7 9 0x1823067b2114a60ca43392f51c4bccd3b2526e23456cf7377a8a588846bd64a47d114b411b49908ab96bd44e8550cf47558ab7fc96f6a90733fd4a4f89f1fe9da95061fc3fa04ff13b418fe9d5984851d22f2552a75361c49b12554a1c21c9f9dd4a839cc91a5a3d6421c46b1d63a184811ac59d1e4a6711d2cd0e24ab3a39214951d8b9fd5743)))
(k 5 9 0x14b1113b0b04da745496f3f8881eaa9284f62dd274b7fa5c8588d3d5534a62ea3)))
(br 133
(br 129
(br 155
(br 73
(k 5 7 0x8529484ad41766294bd488a528d92946d4a60c342f91213a849fd660cb3146d4b25)
(k 7 11 0x1f244a641fd6e2744ea12989fc962127f9d89d2250ea50509fd7a0ce891229d2222bb095464a9486527489989fd4ab30815e9324950d5287ca64434dea54e892adc25a9512a324a98819e4a9d24a7f2e852a747f868529dc86a22752622ce4a26325889114c4acad298909a6c954a7fa784893a60ca4f94440e3333fa950eab))
(k 7 11 0x24c3a9ea92aac4e9568684ec3e4aa50992964a4963e156949124ea94f511155832a754b2587a1c4c8b54a526558ab46d29529314a5ea2742953aa32ac296a5a8ca4a0c6e4b170f594a629284dc963e26ca52d4f54961eb7))
(br 135
(br 146
(k 6 8 0x2cc5954a8b8b2af51159cdd291322051b528a526e3e213371371b5ea242ae225e8bd44911222bd5989b21c77065b2af43287746c454a9d)
(k 7 11 0x2f42cd3b111475e96e26459a762275222444f15ead48da427ca521569b9fc9d88a94157375097a26e9f13188aac2f47f59982b73a85ec5c1fd6e2850e4d08fbc6ca9eaaa7110e1d4894c53d5ba0c27c87338a34484f99c7721d3a59555143171663bd74ff3752c744f6222ac830abb28ab3a85e932468bea31f2444beab4ecde62f5))
(k 7 12 0x51d1741c5583d5565354abd0f64ad4b119bc242633749a7641c49cdd7af120e8f8b1c1e1a58d565552511d4a62ea54e8f509f59d3592852a74898e8a6af511998f513b119fcde12435312f50713b948a58e89d0bd2953a60d96673747de2a30ee2b698c941c6aaf58b8b3304f90eea52b6930f99da266e23f47052912a3a7cdccf1b)))
(br 78
(br 153
(k 7 10 0x88a5c46a8c2227ac5d362075549444662f5468889fc8d8391d23582ab0ab3f88ba8c8ba46ab2250725d1a0f52fc5c974daf44343b92f259783c4ff1725c888e22f6aa3ec7d8ab389dde3438e9034241de07251271d03b964719e87192c451aa5)
(k 7 10 0x1553c54a41cf955c0c264a581d44156f5838ff8d852a447f28c7a8a392aae0687a3419e0629481c962e1e2a587a6c2f5114768a4754a3e50725dea22e7f2a49a1ea54c6c46d0f7a8f92358221a8e9948d52aae6e206879e2a50a54da5e4b1f))
(k 7 11 0x14a5bc0c2de1e11aa52de072511d528695b83c60f3514b1d2691b9b8992944dc3d0392a8c8891145c788b73c582ff4b94611a45cfeab26f2d14ac18182c6a7bd4be92c5c0af5b399254bbfc4f4889f2734962e9b8d8f943486b04485fe86a23331824d5f22352f1b14a2a296be4fe2945594a71237254dd1a0f18bc95361b44da24c11eaf95bc0e3e93))))))
(br 123
(br 127
(br 118
(k 7 9 0x28b2512152a343e92b9085b52c6414a9346925588b1a2852a36429b2062c48d9d8f6215360f7213e89bc845451a4eed3254654aa904d94b5552e2e87846adc93136a5908850d2235273729c9494e9ba961ac1)
(br 134
(k 7 10 0x1372561ee6f1912e08395c654a4656624a8d2c446a95369d276296561629712b4ecb6a5418bd598a92c426f4b88a94f624ab31624295281a94468a7528a6aa28d5e962974dad44dd1a4a427c3da3527370f64da9d4ac1)
(br 98
(k 6 7 0x29459c445297b09222b514a60884a228d5acd426d7a2ba78a7d4a2c48187b3ba22a55488d2c56b25)
(k 7 12 0xd29326c8d92e88a7c499664894d2cd5d25c8524d034da3427536b108dc648da352640c2c4b73b46d06126589749d1261264f81a35362234d11926d0a56d2b4bcf48fa228d3da94464b626e4229425d620db0946a6d3a4dca50d22325b46e6ab31192cd23428b37892e0ce8d28e8916691a14a2a8e224614294517cea9792a6d6abd))))
(br 132
(br 94
(k 7 13 0x1179a9ec52a6b2b085b2a6a9b09b4284da143fa961a12e55214614342a90a30cdc27d0b42bc66a4353792827d0b4511a1ed0b42cdc42bc58aa31e2434f12f834bc44f92b4ecf70d0ca479132552844c9499a4a53c345387f2147d9abc536b521614b1912b91b14e611a85cf50d24685a9c408c2b28811b56285c95369d)
(k 7 12 0x25a9dc351ab509d4f8734451ac5097399364b58a1263d84ba75372d09ba6c356ab106d479e213685c441b45d1369a26d621bd3785c0d3a48c4ec944e90b9ec0c11b254ec458a13609f1fc939bcd6575722e26c3d9371999a42137339283048525d268395d9492937030a2adf359ba422074d0b181aa45351a9d2caa392cee1aa5))
(br 82
(br 157
(br 134
(k 7 11 0x8d81a44aa91a85216aa8859274b2cb2146857e728d14690c2d929d25290832a3694d5506554a15380db51485268d2963d9fe6ec1137499061b4693d925a590b2421a6a28d26c243113a88d489fd0a4dc92a534b81ad4909394864a5452128c909ee6ea915309aa346c2ca7fa6c850641d4d9b87728e4af1)
(k 6 9 0x889e2b518288b1454887b06522a42a66f0342c8f9825493b0f90bb47ca4211a9d26e4ead49baa62211ab494690a74a909d5a66e3e652207698dad61725))
(k 6 8 0x24a9d304a93c43e53a46d823c4a91e29d92c0c1249f2f953111194291926d0b4e826e530342d82ed))
(k 4 5 0x2a4c1274f10854c98249492ac53aed))))
(br 120
(br 98
(k 7 10 0x4144156e0be9d6489d5ec0c82892a75925ec3c8f94d8198225f034e9051f49d087c14d2bd5191b0e60db053fb049d10b9b9824ea8e76a526a40c1f53e52c6c52c3e0a4b483cd4a52b296a757b0904fa94ee2f54e3244ea94bd338c1294c9414bd878bd0a9a754a224a564c942249360c1606ff)
(br 82
(br 133
(k 7 9 0x11b0ff0927684a8c8d91b3049ba0ea394a1210344a8e63050b59b8832373713a773f883a744993ac151c34126770ef1722f1b3f8449dc8f942c123e2649ca057a9d87846c931029d5ec5c276968d89d5e9273747d471d)
(k 7 10 0x3da370516abd0d23dc34594f64d9831d12f41e7610981a772f9289b9fe8ba4c3fc7dc3cc61363faad023fca197745e330f38af63a9d07fc6e0a2748d8fb46d2e51a4e3b290ff4b9462764a2367b27c3da9c53af60a4961a3ec7da5c26d3b0f0b7b19824ea8e3b1f))
(k 6 11 0x8f89749c74a6849bfe0ab51460aa972d485538b54e851c2c4296a2122132f9ea3e814ba9c988978ea753626e46c9b53a5c4da75febd)))
(br 96
(br 129
(br 118
(k 7 12 0x41441c46937398b651c3451c3e524de424dc91ca50598a944292f2354a2358a47c3494b294c60a1573729c0db514688d9ca961a14e46a144d8ab24d1aa590bfc20d52629311fe869a44e5217f93a86cbd364c50d8588326d6e2dc52946c524297a3e8ba6c86c2d2613a4dd4d4142d56f5)
(k 7 12 0x2d47f9f2c50b7628c584816a2769bd75232949a34498ab46b15ff0518a13aab7cbd49ba3e858a326d0b3fe5208d83a6e7fca50b4989b4a50b53825f3d4da9c5b9371f23698a1b0b7a84dc9746a1693262436520daf94bc8fa6e33c2e7aa7828538739bc6442e2e53cc48ba5f0927a53662f52524c69a2dca706d49cde7a14639adc6746c158aa5))
(br 135
(br 82
(k 7 11 0x1561433f45cff1d0ab9ea3af50812adea14339136978e84d93c850f64da5e1aa702dca6768f8ba91b1f8e87f2a48ea6c98a3b0b7aa74146559dc55c7e3a475eac513b515398689d2ac21aa29fcca4ecec9b89ba4bfe421377313620c7b3f9473b9484bd542acee8d2863aed)
(k 7 10 0xab2d47f96e23a5bc2d1b052527c92d2a60a10226c4da056e26d57392a63ac51364e89d858ff10a816284da16549f29d10254b15561f2a709cc7522c55bbd43a89b628971ec29d0a9b11d2528e96d42ab7f8a93150b0a742a6cb7038903394e88e9d47d54aadeaed))
(br 141
(k 7 10 0x2127fc147fad44d89b8fa16f508d488f508d2052284cdcff39b143fe0a2167ca75ea4741dd1b093d48e91a53bfd8aab13782a1a25d1d9482863a27a8e9fdeb1785849a171d216f54e88f8937f91d15227ce7059b9dc5667a272938e91d7ac5d8a1567710b1713e7f8f97a84fcf60a47e1a8e9cc4e8f547e1a8ea5d4ea5)
(k 6 8 0x14b1da5c5c4351d22f3d5287a8974ee3aa54eccc7a8f51eb3751c2c2de3a0d3371454de6aa54144e9560d2ab266739bc7546c5))))
(br 90
(br 132
(br 88
(br 141
(k 6 7 0x1ec7327e39d1c3d99c1cc9ea153e27a7381a9c20639d667b171ea8289f45ec64f5fe4ad3f27b171255ed1d3697)
(k 7 11 0x14508bd35050bf113dcdc16f17a6c349f90d35a163fc869fcf6274ff434869fd364351927e4442f4f747adc9416e9b1ee7e83cb486a8b2339c3c4b5598793f9795b52e2e4fe5626c8698d1712ba2a1b3f21a3490d2f9fe45c5ecac6339d2e8e13a86a1c1ecfb319119590d8b9cc2f656ff28a7fa1a9b99a5c4b9059d897958c535a160b73988d439ff331379d8977fcf42966f0b4189d435172b691bfd3703))
(br 98
(k 5 8 0xe71b092a5b0f46d3e13e7346c4427e9f39a0705)
(k 7 12 0x3d5112061c6228d0fe12f2f4d89b46af4468ff2227aa743d91a2366b0d5288d11a8d8e64e9ac5284498d17399ec4291a4e87fa3725435129b5e90327c43d0346d1246c4488d4ea6d2ebd07b8b81ed2f179989d1ce1e2352f8192f13539a7e36a59ea9c41452d039e926448caa50fa1fd4a44af4444f540d4a9d9b84453922e53a15039e9034453aa50893e86729d4a27a44a15034daf6370b)))
(br 129
(k 7 11 0x21b0b2165546c86a324de1609f0b53a0e9d0bd3c858c648d314538b14ba6d3a16252a9c46a3e4667a978dbfc5392d4a58a252f9858a711a2473347d369d1265bc2d7a21642d4f1b2b27c943949394a6169d5284bcb48598b1b12e4f50d4a54a4e8f925e5a25e36830fa1ced22347d7c94a1a48d25a714ba6d62f5)
(br 122
(k 7 10 0x32a94a3a2e52c6c9ea0e7c9073e56e4f551528831063da343fd1b46a6d7aa721607146a6d7a5449b2b288a730b52a7488896c14f95bb148f86292e9fcf63625d1b4fc9d9284b93612e9b4ed0e8a46c1ee3e8dc342f48d4b89d52c96a241cf92369708d4ba6ca8959549ee5ab1)
(k 6 10 0xa346c5463e94a36731624e84f9cd4f0d025e4a9b5e92941511222a512e52923246449cc974daf54e46c8689d284bd92a6c28b435460a869ed62495054458aff))))
(br 118
(k 7 11 0x24251a1a234e655274918958a791d161a1364bd142ac9b919664ac9b4b9549186b10f35a367225f050d68da8a964a133451f45593212e59c951a550a20ce6b46a9642ff123868972cc4b9cc9b26e7f93aa516619c9d52aae4a06b46a949da5eb311a4ec8e42264ab1664bac65af5)
(k 7 12 0x24ab109758bfc88a3e29a4dccd624de16a51568fa1616253d45fe07d4368a5348d436a2b121a9893784c2d4b05086c1422eab4de9a869314953aa585823e91d351a4ecc44cc5b9ff5146c950d12e59cb562f51323fcf525a9b58842e6292a743b8ff514ce4ed354ac5)))))))
(br 102
(br 123
(br 120
(k 7 12 0x5aa7cd7130692f45354a7f17a52d1492a52b58989f254948958f88d9697a6b8385ea522565b0747a2c4a52d24e264a5031324693f2d83a0c11713a2a4a85a6a24d1a1172552845a957ab312914b0d8f846a831f8182530346c7d264f52d1023ac357a9b)
(br 90
(k 7 9 0x434ff20e2a2698982947713869ac40d0d7ca221c57a8f21a434ff898f947a4c7fa5243494c0d4a20e89ca496c35f21298688b7fc4c968ea8686194c1e22831038f84b5f30343d090e31147842d12bd29444be61a9b)
(k 7 10 0x109444ad9370d44d2519494a5432a223e4bd2560e2227697a6589d142f5fe8481172796c1d137c92909f56cd621c7344d164dd16221a459a4c8393b8f96c358b3458b347cb64ae12ff46c8c4ee2614ba2c445162216e533b838972345b08d7fc449297b4b42d6651423566255f32d13f1f24a86af5370f)))
(br 118
(br 135
(br 85
(k 7 10 0x2268f91f531f71711f3f11a1ac9b23ec60fe8323e8f07f9b87f1ce3e48626779fa941dc8f8ef3f8ea5212a3bc741ccee8d96c1c474e24944b9d52d548818ef3f1532d469253d52d48acc294912ca8d908469de3a0ee8d24652c1)
(k 7 11 0x2526b12d11ac11de531313b94c1cfb073529073c93725c8193f07968a51fca344c3d6264a60e6b42e7e2264f94b2960a0c529224b94b4ee5213b3fa347da5dfe2a4a0a3a96bed1eb302db158225ca5398b34b4971e51e9b))
(k 7 10 0x4dc7c27cca47c9c93c442563a4fc1c3f91e9f92d5051342e3e126971271d183417f93711ab325230460d0642ff0735288d60862b065aa0c7c11a7f8887aa365b0781aac5591e4b489b0432957338f849a66977f83fa3e8b045c760e8f0294958fa2c938ebfe4efb))
(br 98
(br 135
(br 142
(k 6 10 0x3047d906a30791948f3f946b30fb4ecfe99a16770a53282ca0e59c251b11079305360fe5189b33cfc46b05571f1823ed46102c14d84784d13e4d96d035b5993f0eec12cd572d)
(k 7 11 0x2ad1b2d166166ab9689b8fc9447cce11ac11364199e7a1564dcfc8f99e4a96ca498883167630614696b3f4267a2ccad93655cfe8a25455a94b50ce23c9baac9b0ab3face128d9282648d55c1c28d1ab396c443051a3c9371c55649d06253034468a5149927a8d11a55cc5eaf9))
(br 129
(k 7 13 0x2d9173725b29252ff0a53e4fe1f31f4452908d3f8f3252f87f0fe8d7f849446ca49ebe63e772228339894a22691063fcb651a349ea8af99191116583a6488a365aab12311aa2c1e224dca2ca5f2b524a11ab326d07081234955582da35371f42e52f1)
(k 7 11 0x111839fe6625460a7e25b3f83a3423622a551aac445567dbfc8f855c5c4b60e8b9987dcb44a46996c1d1f22e8fa9546f111394883a232951851c748f8fe813fdf622683ca451a4683c441464dbd51f9491ef95a92d083a12b312d83a2c1a6128586983a8d1b3504fa2ca383883ced1f85ca48489ac250b9d9358fa95e327)))
(br 133
(br 135
(k 7 13 0x224c1053cfe8d24556b3112b510620ce621c9120c3b9067f55a944488322441b04b33a8b30aabed1f78875559c42acee2247f59cdc3c6862cc777d95d4fe6e83528418ab3aa94c11f62f5064da252b1d127888599063aaae62f5041cdd295281e6068326d1211a48aac559e56725)
(k 7 11 0x11f4dc2cca53fc241eaf92947c937418fc0c4351249df249d07a582953f14a9f93a0e6eb523e8491f23e7a9fe4efb083a7c7da0e7f9384de4e9f4984fc9c59a0e41c4fe6e83a0cb3939fd7a818950eeab4dc4e5374d54a60a8c05345946959a8ac92aa512ac18ec9c86c0e3ef1))
(br 143
(br 73
(k 6 11 0xa0d1626fb12d4d44a9831d7dbc4305565a9f6182ff097a2a6a5e9828ec35e33316a7887aa9a9a9e27cc4df72713626de225af95a88d50419d37233047a94396be55703)
(k 7 12 0x1a4bdada46246869a56a7887ac4d251e29509fa8296a7d5f34d6e1e6b1f287a421638bcd48bc75e2fb10740d1396889af4a50d669206f95a89726e12e9926ea59fc344ac1ca0c0de23fd371fe95078d04f993c4df68b127898b5869f67895b304950e62552ebd8789292587a34469f2b511aa0bc6069b))
(k 6 7 0x2ac972d4f10b547c0c7896a818b5888788973e56a9f89c9c93a064689716660c0d561069749d035a8b344de2ff))))))
(br 120
(br 98
(br 81
(k 7 12 0x109089a0f2d48b241acd24a5355352d415222cc830f745e9e8785145d2d8fa6e623dd05122292a0bdcd32d89891a0f2d24c81a1f0584a34918690d28488ba3e5f2cc87a3e6d98a3536bd14d3491f85859c0d1f23f3513747e0705468849a57aa5)
(k 7 11 0x2b4246521ef131564dbfe4a41c7bbfe6a24d0384a344da267fa4ac91162d845c9d2611aff24b0981c143fc9aa5a9b408871032bb1f2ea6e0a1562ae0aff16682c2440d0f98a129687bc266a2072747c4c6070f82a6d1a5343fa3e47caea630382a354ac1))
(br 123
(k 7 10 0x40d1323f3b52c349e8ff424349271313b34941819269b4689dd349f09b8f94d81a354a4ec34c4cc926a81a3e4951f9da961ab514e25cb37f889a2c598a745a1735528c123e296264a89544cea9707584889a347586ad536bd)
(br 133
(k 7 12 0x1090ff2714aa304db057a1130f10f2ae7f1f21e20c5ea3e8b3a8a727e93a0cfec11134dd7a8f89cc7d12a352c7447d031333fb04a8912a352c34081cc55b271131d4392249d1d09545c7d03528bd1030fea146a1c93a1e9b08b36845c74ea2524fa84bd3fa958247440e1e8388b40e3e8d136bd1378197a8f90344a9547050758487f425275291f44e1a44c89c7ca0a6a40e9a26c8909353936c19ec9e0ab5)
(br 83
(k 7 10 0x8fa2d03136a312243c94a1e8fa8d369507545ab41171f8ea9423e954d845bfc5588eccd16a514a4aa6d82bd0a59285ea6c5ea2e0a127828609170f86c7e26206ab046a4f058f8a527a46c16064157a8b7f9052068d09aa2cd24d54d46af493cf612b5)
(k 7 10 0x1fe8d1fe8eab48986923446c15feb515622dfe48838a26c14d8a30d28b26d2a13b519170d1162ac55a8b6322d471d5287fa0b3d034d06270d5a89b0ee4da448e9369508b8291d117054bab44daf4938ff49ea2245164150d60ad5271f)))))
(br 96
(br 123
(k 6 9 0x42411a95c264625e32ff09b40e32c5041936a594bb43fc9b5e89b29c831370f5291314e52e269314a8311f112bd4b8ff81a6d6b0d)
(br 135
(br 118
(k 7 11 0x82a5a91106f512141a94284fa41420e4e81b1522206c54d841d554552ca44a45ed162644c418ca4e51b3b5293b22c4ba729b136286762244d9067da0c842827d50c75eb0d1524b8a57d94e2844dcea972528ea35661e4a4a268d226974dbfc5154190a52968a0c845250346ca5fe5153d4e4a98a5a064b9f683214b5ea25af523446b148f9424e5ea750389dd1a50a963aab)
(k 7 11 0x7a9acfb16a829221134baf5ea8b1058984baf5eaab17a414f5436264aa6c5288ea9481a0cb326e0a093a0cab98af455cf41433955c75eb0b1034d9ea21af9207055a8f508b7aaac4e5571d09e45a070d52855916f5034aad16a51053fcab448a322d029b5ea9c40e0a11a9b0835285b4da047aaae7a09146ca411a9b81c165a1373914a53906599452725b4da04ff25a3d69610e4da34a59caae3ac5))
(br 129
(k 7 10 0x12724eed1378282861686bd5da252a309bc2e0aa526cab62cfc14aab7689b82826d6a62cb4ed21645937059382d6173704ba6d122d5262d54f0d25a3b66e2448b0ea408754899d4eab7ac7c49894ad54e0ab9baf5417a859a34234894dc7c2d682a78282cc4669a9b46c158a25248682ab04da3652535418fc15daff)
(k 6 10 0x49c5e85eaad0d3f84696abd415ff330bd3d505558b50a316b279aaf43982d53e735084194e735ec14107050839ea84b593bd66f0b1274688d8e91d27a9f2360a2949f91d45cfe8d559fec5))))
(br 90
(br 123
(br 127
(k 7 10 0x4bcac50d139d85b12e930b12961aa10b12964a3248d2c4a6a961b0395a0c81a22898b1294bd2471f47923206a553a2c918b62f525938a5ae844d0411a5592c8e0629a88acaa09d456e22436068d23e50e224691186ac424b6529a8d3aaf52e9b)
(k 7 9 0x20e47d3727041a96ba12e692c65b1312d7c91146488a072d17b254d8a2c954a2944b562294975ecac5e9112c65b0784a3c41e9629c9b27e20d4b2b29a08946cb66b07848a524c4894a244a5459274b11a5894aa90691f220cd2493588fd14419a4654592d43d1f4da5e270d))
(br 132
(br 133
(k 6 8 0x41418a739ba3c87a062f50f5587f23c47cfe6e891eaa3a0a5384fcfe45a07374788f4fcf543d56a5)
(br 88
(k 7 11 0x44d2b095d1e5b0727641c41d3f3f93e839584450587a0c87a9d17370a8bd51a4ce9a1fc839cc9709ba0e7346845c1cfb3396887a4e81a94979ea3c82881c144da567da5c20b2b419373f9ebfc9193f1370fa393341e9b0d)
(k 7 9 0x691fe55a343487fa2d1b230ff92855c957a40e1a46a949a88d8883fcd28b5ec1c81a4e8791743d271ff0352cf43fe461ce0e2344d839a3556890ab1ce5b2307315a559a65b07889372ac4dbfc9b9567fc8e0ac5)))
(br 129
(br 127
(k 6 10 0x10d1f52b459374ac99a7a8b41899cad5b27a99a2d36b1055cfd062b688a5292cfd36c50b109748d629b45c7c24679558694148fc8c8f96943505a1a9516a7)
(k 7 11 0x4dca712945c1c83a563e61620a893e5164fc53a2d4a20b1f045c141f4917ccb63f2910b2c54928b258fa3d3727087ac487b149fc2e6e2173f43d3608b5898a4fe173747842d1737086cb6b70f538418e72d31411aab9688f4588b9fca60e0a796aac48ce61b4b13167e29c829f246a24c50712d8f9224e62352eb196a6c1cd27478952c4c54d8398db0b53a2e3ef5))
(br 122
(k 7 13 0x10d3ec9b2ac26d7a528c92f4ae4e52d7c89734a2c5581a68a9ca8307272f94582ae4267055558ff15c730aaab9090596a242ae5a53d17239ea9c9ea7226ef9939530e64788b55a964b0b0544e75b1368fcfd239e8515171f868359164dc3445a3c153a8d6cd6459367396ac49e845c8d278882ad1b4111e55c165ac5)
(k 7 10 0x2c50b47c42c8f91eb1aeca4539629f85e8d2a745c3447e4a47d0717af982822e530714ef9094a9df29b96c9c28652558ab5e84fe3f45143292ae0a112ab16264a0ac503eac54225cd329968a30e64ba6c919297ca9c9692d3593645ac61b130479f7114595b14288ccd36414a51425ec8d4e4458aff)))))
(br 123
(k 6 8 0x24496a1e25697a2c244888d84b1429642488a52268ca1e9194bb45ea121219dc3d4b0d028632ff768849d47fbb41fe838ca961aa9)
(k 7 12 0x84a8ab152c342b61642e1205d9b8ea44a1b0b08d21f3ba8a8a86ac54a20ca71571f7fc142a305468a543c1b51fa6a1b058588fa1e84a3423e73468fb2d58bd4828486762ae8b0f4154a23e92a42ab045a3cab928ab0b3469548b90c3c92a8b050a3a0d1a2351e20e8d55cb5ea4949084ac842ac9682ab00fe835296737908ab92c3c13f2aacca592841cad1fa2c15feed))))))))
(br 123
(br 93
(br 118
(br 127
(br 95
(k 7 12 0x60966851f2304e61ed66a1232930854f8f94c5322c47aa6506274cd0408eb6992b045ce624c64afd183214989bc947ecac9888534c85670b0994e64a7a892a85fa133319082664aa12423f68a27c999e94955e4a851322664af58788526a274cd4989bd4cb2a6a6142d5e332313a1326d92893a74a90fac18689d284c90d285a664303)
(br 100
(k 7 11 0x2328f2cc21683578f553966206a7226b73168a9110386a162f6329d09183dd956631a163223d1329cb38591322675226955b89922644d3e26566850a78193710e3dc4cb357a458b212369b8a69f2839589ba3c5ea9e4628495af45153d91a3685598a6cdc4289162c8626fd)
(br 80
(k 7 10 0x54c34485fb131666096992892b05fb0b12e7c85bc86a627c1ee4b1b09f92c2d663f49287320c949ee42b789c3c7c8f985841cfcf99592119a4fcac10b3d92a6b1b599650f9a3a7f254d62719091336322cd137e8bd4d8a2a4ca92322f49924dfa54cdd1e18c42ce67e86366a654e1fa754a45499b49136429fa18cfd66a653f23)
(k 7 10 0x26cc50992c5ea5ec6c4d9fa18af53dc4c5983f4a693321a9c4d5e1fab31fa909671b06d668b29a6424ad377ec8c4ddfa5946990c4d7a2449594d899672108595a26fd21652ca6d4cb12de26af41c649591b5388f27a92a9e464643d97a4f96f2109954c96260f58dacc494629fb2b5e9eb23129578b77a91b2dd7b134b8974ec3da16f5119429eab12562bc90a4af589add070f))))
(br 102
(br 91
(k 5 7 0x44d1915325c4ca0e5612b2989c3c8188c92b8aa66a6fb)
(br 79
(k 7 11 0x10b2361334591a269b0c58383150b231fa2055f1b598bd1113a87d4cb16269721e12a32af5fa4a4c1102b317a17d33234d883c8c13693c550f41e472914e0ee6515eafa15664b457cd52783c6cc6a11fa0c715a981f49b3162283d14214f54dc3c50bf64624a8127616bf)
(k 7 11 0x12d46443c3d067da072f03cd156993a320f30f24e8ca7496a3d4e4dcf52327e9ed4323087a754e3ed5e26d0729d4226e92da49d5fc2c2870f2062cdf6879788f25c4d8fb4789723c85539bc275f60fd40acd2e8791843a9cfb11b3da8616bd1f62564648dbf566445197dcbd2e13b8a8fd4ae46a109d3893697bed1e2171923285bed5e1424ec54455193f54226c71093154653b230a1409434ec2d7e93)))
(br 122
(br 133
(k 7 11 0x21a92aa47d84fa757e14e46d0d318ea9164ce42f51e4189f2ddf613a9f5f84f97b3750421e9f8dc9542c104f89f3ad466e25698d4c21c9998a742628f4c8b12bc8f438914fcddf64ac95a4a9d13241cde1e1f4852741d53a9313ab114d9ba4a1e662995f9492849113e8d93b0fba9a6e6d2451e951394c66e20c59a7c8f8da159315)
(br 91
(k 6 10 0x40d0712f13094cb6262972914e479d486a5220c6f2bc8fa99b62ac925a90850cee1a304838838688347cee570f11341d2229e9114257d4c32a7e2a40d4754d1efb)
(br 145
(br 79
(k 7 13 0x1394b4284e7452421465f29c90946bf8a89ca529109d4b97e50d160f271f6648735f92d51432497a2c4e6a1217d97f151471326e88a3628e26971498ab049c98219339488bf25e8b07939c43a97a4c8bf22aa19491543d1e10a92a86369b0f25f9422850a09b3c9431b3a82661e790e62fafd3aa90652369725ac9489521944ccb496b250ac5)
(k 7 10 0x2a53a2752e45592274a958a1c5389d5e9622f44bac6be6f0bd2c4de3144da750f0f058bed07938588b138bed3612a36944992c5522644b60ec962a3c2764281a2a314a93d99228a8527562284b12742c5434e9c447a6d26bf))
(k 7 9 0x13b2d54ac42154614647a1562c90b122a8f64898a6d7e9313725c2cd22c913660842b15670f8d8b3071948b38aa450f7d848bec31522c909b2a64b0f8991543c64a1f1b21e454c564c4c8a896922c55992160beea69f))))
(br 87
(br 133
(k 7 10 0x454a1c3c14f43286838ab243687b90afc8a91504298d07076488f41d7e7dc9c0918acde324d5f626b1548593131534a93a5b89d5889512a58944287159ba1c1b4918a89a995fa27642997d831a74428634eac44953a995f831a449d0833188daa647a1523150854c9154ec859331)
(k 7 11 0xa720cb303f52e64ace6e930fd3144d8c6a113742b24429933159a7c49cc5284c997894a8b073256f0318a9881dd0ab304458b4559a1c2f95293978a9a072f22a328654188aa626d2452b295bbec5480cab342af58a18a972842458ac9a390d1824892b2913286848982650a1304fa1f523151229594d4d6f1316e1212a7295bc4e1e0da90a6d7e23c4566e3f60e8329c8396e62c0c4998a284915bc4d933b))
(br 137
(br 79
(k 7 11 0x31442acc2f49d2a4ee7909538848e6e8562a5c5150a274857e817e8a8562b2415275254f2216516468550a6c4e90a314b7328b728c456470f3c8969faa2c8c7ec1c4ca531550887cb45b88d97d8b213f592274992dcc528e3a932fd4b9f49498a32526495454d43ea461f56f2950818a974c8b325cb794d4c3250e3149d4c84aa5c9b94c8e5a91)
(k 7 11 0x42df61b49d25d7a275928721ab702c4a391a5c276460a39fa7616fb081276463f676c94384b92d48d4c86cfd6e5f0c56481368151c8d2e24c91a5c0d258cfe4627e9d85bec2c462a8e76c94384fd42c90a18a8a148ca448c356e6f0a72c4bd379414b52907e98ac9428b1968fd26d7b4503bc556248515434f23f4c564ced0e11550c852d24a5053b9097b0d25a5e89122a7d50ca56f0f))
(br 77
(k 7 9 0x115206972371909fa1c8c5b90b60881a928f1492fa7e462be6f2928f0be4aa7e2afb2165888f2469d4990b111a2c8d3ebf25e13b232dd2e2149d0812765e8316e2dcbe4fa55f62228acec8189d88c8c22a3aa4a934ec2d7f31)
(k 7 9 0x12f3e50f2d1f70312f17df64bd2e931263e441cbd0e2770b47881a1c314df0b53b2483847be6321428f21b0b21b03649297dadc8396e29c8aa1aa2c1cc620e63948fb12e7cc6c8da567dc543e4990857cd152991c1e5a9f)))))))
(br 100
(br 122
(br 133
(k 7 10 0x12b0f1299ea8c0ba3eca67a86a4413e7d14f3d98a1a94ad49ca6a27e56254994f6621f41b5324aaf652f1095264ba2647511f3714e4783aa457f1b0915abc67a86c543d93e4793593a3643423e6b270bf27e6b1b8390d4dd1b8a827cbf8dcd646fd)
(br 127
(k 6 8 0xa6a1a9110648d0353966b511f44cfa78881c7d2b22225e53135aadc48e1e27e3688b14097419f61a13f390979ccae268d811e752b8f6a127e46fd)
(br 145
(br 126
(k 5 7 0x2de2695c3c4557e0cb454fcdc9593783a2a8f25a0f6bf0fa42a7e6b1b)
(k 7 9 0x788f187a1cbf22a4a65a2f68a9f17a2f5e21f45189f9da565a4b6273517e21d1e10a2565b0710b1522a42885489295a9c53f270a3a28a721ea378895c3c539a51e2645fa8ca73d896a145365a910a6d152d3ead42e92244cfaf14fb149487da288f2272996945123298a85e9944b61e1b4a29f6221b62a8f5a93d4b444d3e8910f9ead48985f51a544aaf5e2b7))
(k 5 7 0x214629535b9b42269f4ee4e08f3ea7d8a4356eb5))))
(br 127
(br 126
(k 7 11 0x14d5fcac478635fd4c3e53d8d9194343155e3eda457d34f995a0c2f68a594f9535378c83dd349b87da0a5e4223f45089a2af454d2e7ca1673131371324b93f132fd0a28a751655fa2685508143654296a23d8a53c663e09f899ac95a6e8f27290a9d7b231225a88f1329f132af22687226908c51d5658c91b42e7a91428466b33710b39042a7c8795a3610b1991d157ab3)
(k 6 9 0x13a5ac651117e538bf29ea6216af418bf17e9f14ebd918af2f5672121640c4183aa5c539ee07191f30b4e844cfb1122659af42454e0f719106b74bc0d6b0d))
(br 87
(k 7 14 0x918c903206bf24c48ca45397e23d26990ee5f843e62812647b0f7435392710b314198e17150938a91b1073b2771342897c5427735839f22749923691106479a62a8585bf43f50a126899670b9a859a1442be68abd09f4290321c89a7d3a22644bf4277137e92b27713a2a75f23c4fd27a7ea4420dfa2fe2a4553131a747eaf616c5)
(br 137
(br 67
(k 7 10 0x5ba6abd17a16542a7428d3e8fbc65ac511f4b58a3153b15062a7ce62c48a8c52f68b0f27d020be8f8c54fd153afd02aa765a5a84fa758a0e205fa9a5cb15bad61b11062d153a13e8518a81256214bd18a9f9192b8ca75fa1fa9d2d61af9)
(k 6 10 0x314fd3dc8c62a1a1534bc356a7eadc4b45bd14f12157a4b50d5a8b513a274f191cb58a28a28933237ea7c2dd6a0f196adc3c65a9f628b707e4c94d62a7dfa16f0d27624ceafd7c90d0de4fbf61691))
(k 7 10 0xc525a4b58a52d3b1517e979194549b93a5a9379ac1cc54fbf4a98638d849a748dcb56a233452d48ca469d292a28afd266b1b7e8632973b25a9dad61af90379269d8a849c5481ad61a5544783aafe2a0eb35839f34909f83cedfb0b)))))
(br 124
(br 102
(br 91
(k 7 10 0x48ab43fd8a9912b47894a57454d5fe9522a8688325a18e3e5ea563226aff89883cb48a98a4ac7c47e2a62847d152b1112abd91a5c1ce862548f29c5ea6e464ad0654d292bc4aaf6270f10741895112489271325a49a0cca44e1a22495a0c81929899238fa9dfe11125693438792257b2325241d1f438895ec0d1eb5)
(br 94
(k 6 10 0x13d7fc6453c2c499fe1ff1943cfd8d8933fe264b483842a9c18e0e958c937451fe25632fd91a5c21566479132252e5251321a89a253622497a7685c348f232ff53894a6d193f447cb52ab5)
(k 7 11 0x2cc4292a9b14353c2c25686237495986289aa5b274ac1c31692b3918889fe51646c589a5c4c92342d3a32817d3a631269b3a895a161ce76516469d62afc29e1a4ec4292b0b8d8bf26d0b498afa5285292889d43150aa4cad0b5985f29c41d0a3da54539360c656cbe8559c6c62bfc4d98a12688accea8f9189513b8da6c42b1626b5)))
(br 127
(br 126
(k 7 10 0x95adc5945bc4d27190938c919232bd8d9312a61d5265154d5ec66262f4a5c7e46970b3959410bda2cac5ea83138c94527cb727a9927244e8abd91a844c4ea47d0e4892329d133487510620e2687588a122691c7d6e4957ab50754996a62962bf)
(k 7 10 0x10f4653b0d17e2dd82c51390a14d98b45928c111324b2b4b8a160d16322270d87af429a2eadc20c514ea9b4eac4ac847c64b7a28d210a3ad14a2c8d36bd928b324f2516e830b141c2c21c915bc4e1ab5))
(br 87
(k 6 11 0x10d0bd7ec6c5bc0c4f96ea11454e89308349cad137e913274953153e1fa950fd4ab156e3f454e57451fb135ec645b885af46297ab7a989d314bd5984edfa62a7c4a62a86ade270f216bf)
(br 137
(k 7 10 0x11522a9d0a1a2af42763e50bf40915bc555a13f154e891d157a17a6f17a2f6a6b71429f7ec644f8ad5b89b2de1a2f45ea1c50a7c5eaddfb0f043ceb0d4f8bd5b82b50d94add22574ad2f4514fd5e94709ba2c8d153f5629d0b787c350eb5)
(br 77
(k 7 12 0x5ea06b748c2dd5a7e90d4957aa1091d153a2b56e4f8b748c2764aa15ec647e893a298abf20649a1691848d3a478938dcb440e8a8dc9485c357a2468f0851d5fa254855ec6c42c353e48d0321681ca420e970d5bad41234e8186469d46e5ab110347add6a13b2312691c650b1260ea254851d676b54fc6dfb31)
(k 6 8 0x236bf18d0d091cb5195f95f25542fd10d3a87ea5b1b2ead496a3250896a47155692340c1765b294356ab7))))))
(br 127
(br 94
(br 90
(k 7 10 0x29c22d6f13088d4c94c2dea92889a9ebe89256464b726e060ac8fa4d6a65f34ade269715342c1c67af14786746cb72163498c3a8e2f127a949ea16e6942e4a6d5386d26a551623c65e9713f1b4dc8c091a366334a152e1e44d937318be854f8570e29f24a9ba4d1e0fc8f24d0eb3)
(br 120
(k 6 9 0x464479235396612147c8c81a4697102b362cf4899135b84794e6d858b313f2311391adcc590bd453926a991b4b89f23c95a6c4dd1fa2a42a79192342c90c6d6735)
(br 80
(k 7 12 0x11f271664d52560c2c11e936089359bf4929031264d6a7134b95340c3a8da4da4c9ac4d8212f92cad1b44c9f26aa759c645389b112b78989727d670f1458c80c62ddfc47a6f2fa4c244cc866a3344dc85ea4650b0d284adc1b5824ea6c539668ca16cd92925103650d24ccd5fb23)
(k 7 12 0x48c91a9c54d4e2dd3f1310b4facc0fd31c6d662524b1397ed4e261353149aa4e6e24f5921266a4e4ab314e499671b2ca3484dc956303096888b34989cbf535a9c4e325145b9455a53662c94668cd36862a7cb1a2c649b89d2c4819289b2dd5f3168a16e62c961f0904ca6e89cd4d3212aa929322b3194858a166994f88f26d622269b9455514ea2a6f1934bf64697))))
(br 88
(br 126
(k 7 11 0x10e4dad49708da573149afc5f8a99537acc6362bca0bd487cec7ada49d9eb3195a0c5a91904d6be5f20d0eb598898ad5191eb412729296995d95350d257935594bf534bc4c508b74b92b2651e5045acec6d265360d36754c458b721ea713087b284796e619d9317acad064d48f9254d5424d5ea7524a2166a995fc8c13e5f9d5420871ce82852629a8bfa09d5eab3)
(k 7 9 0x10f848a11369708c9d52e5facd3b0d21e05fc8c439033aa5cb34dd153af50b74197e4d88340d1343895a068322691a0610e6d49a6d3a20621d07310838588725d369d7a8a0c0ca0a6b1326e4d8874184d9d492a6a8789cfe1ab5))
(k 7 10 0x62c64f11ea5691924689a5c13f238f841a4e26f16692b23f23091a9d258fc0c66c4d6b2918a7a99a285fa09748b14fd2064bb36320f541cac335eb2319a7e9eb13878f523e29b254a626cd78a6427f1325d9a8789fa4f0314b868976682f33f9ac649499a3366b4b34c4d6b11)))
(br 133
(br 94
(br 90
(k 7 10 0x246598b3a4a4a8f07d4fc4c2cd0e112874e891a3335167252462cc8943cdd1e48de309043c8e1e48c94c1cb34f8368e3712469bc0c83a469547bd41e2b74d90d12a43bc54e137231139aa53070873c89bc9d1342acd3ecd)
(br 80
(k 7 9 0x26b3f5b935494fd4fc4c4de4a23c2bcdc40a4651bc66b0924a9aa1e43cf62549ba473513643d6691c953ecd0f68793f43d6e304f124b0f21a8d8e6fd4f8f141c939379aa4ac112b3984e4da495fb472f9254dc8d1ef5)
(k 7 10 0xaf4e902b392c2427d665384eace4acd123929232ce22f5028e6f358489d6688f2229d7a828e6f09057cd612fd05791efd9aa52f532bec4360e8984094735848a755495053b0453c1d232dcd59a51c934d51b2caa69469ac8c5180fd1e4fc8d072dca5eaf1)))
(br 88
(br 122
(k 7 10 0x10f3294d84a2a7d434a08419314aa3df623647c1d2310d8388f91d054211e855fbf44ac57d0cf659a2a06f2fd05297d87b20e3dabd4212548cc70f059c9d23a0bf57e9d2628d88a9f47ea1d1e10e7b4ea1a4343da75519489b9f44494b17ea3cdcfb0d10e40c953ea3e9ab5)
(k 7 13 0x7d88f50a1e29aaf0af98c3c3290a4c50949a2217d0f57bec43d5ea113657afd3b15057a75425fc344253a1315fa753629a8f13f131133e91e4ea1c17f318da6e2a13f1386ad45a820e874e91eb59d81f53f134254212b3126aa12629aa2afb0c64eafd5efd))
(k 7 12 0x2842b62a15e957e99afb19af1098bee2a12afb668a1314262fb8aab4b547841d9ab586c448a9ea232879137dc54899f6fd142455f6f51f6cda9a1a22aad3d47a9239ab35e29905087d8abecf17a87d8af44d422bde2126f13ed23155680ad1f4d31598a6c4fc4cf55a857c3c106959a853a448994e41a65eaf1083206a73aad59b29)))
(br 91
(br 125
(k 6 9 0x454f52d40f2af8a854e6abd8492f48c8b25f030af17d2a1062f9e5324bd4d9a811095a9095e83e9215ec8dea40c5aa8a0be97d16072315a0daad43836ab4ea5e86d4cd4d9a8f)
(k 7 10 0x21ab510d4ba325a8a12d4cd53d0c06d4bcb55e66c1c5a92d31447e2aad20e92af6120bd509cc5aa0e8f7a88f14543d5a2a70f4ca0c26d0241d1e9702fc7d072f51eb566c8c66866a050d4b890af50d3d5421454b45f36ac44b94da59d56b13))
(br 145
(k 7 12 0xb54d87b16a629bc9f96c4c16b254d823d2f2d62c244f8c526d2e49cf25085391e7928426cc54786f26d3b411ec18a5f4ea7e4223c1e69292a8a9d8483793e47c9c23647d25624fa6d6af50b326d2e46d4e4e9274651e2cc9710ea713793a3ea6061a2a6c26e8a9d978a728b193d91926d3ecd)
(k 7 9 0x2864da26b512e424cd7d82cd9b191669b5aa4c40d2e5a848606973ed5e05b4bcb4b50954d98afb84881c1c24df69721e4b94221c7110e9b5aacd9b2f0af4b8af3d48789b5ab35661214ecb4a10fa4dad62618b5304eb165b131361534ecb58b090713c84bb153a5abd5f69f))))))))
(br 133
(br 81
(br 122
(k 7 10 0x4ec9924a9ac5c2064f0d11749d4af122a27d6a78ca42054a2aa8ba9499419154961e24692d8c4e5414ec9d3eed1232dd1a2754a40891a37393c61e05f4ece45a859424a54ec9c4de522964ef14faf49482f93f9eca50a23d0d0bd2166b1b7e91b2648d85f369377e9da8510a36a962a0998aa141b61aa51292cd0252af5e2c9)
(br 132
(k 4 7 0xc54953508192a6aa59b852cd5e2bd)
(br 82
(k 7 13 0x2073d0adabd112aa4a66f032526d64c55250852aa4ec0d06ed10d649da4345a90b255e87697b5522ac9888aaa56ed044d556e2526f64c344351baaa6f2581c9c908f109f78af66a242c93c464903aa9e2832a33786846d29436aa21b355455d4f5559bbe4868591bc378c6854e8850ee274df031fcdac98a84ec8415d1e43c8ad553a86a0dda26f2b22e95ab73913a274db5527caaa464b3b)
(k 7 14 0x234f906f8a885275fa1329dc54fd62b243c56e102b75ea6c3b47e898a15da214484aa6f0aa6307cd253d3b4de26e5531c9c17d261325f3785f31cc62a9d1da48883245314eb159249d0f13a2770742b257aaf))))
(br 73
(br 102
(k 7 12 0x2f48da94b714a7e8b64593a3f9c44d47f5e96a46c711fd4b370c1368bd294b645a9c2d6323da364ac7b46d29265f214aff07f14a60cce869d768990ea94ad56e83232948997c89abe6360ea1e27553ca4f922a8c85f78a656e91112408bd3c93a0f242af5fa1f219519949e2b7488691113da2ab724648ca68caf40ea610ea794189dcd4839bbe56a9f)
(br 90
(br 72
(k 5 8 0x5352910d2628d94adc4692752d3a2774b2b241a6f278687fd2d277e8a50a65bc9e2af9)
(k 7 11 0x1fe4555eb110a81a2aa521252af47f8369fe93c941ff25278ff47529d42148f46e063492729693c3455677157c8869e29b5b93b1271eb158698c3d61b171515761a1f2af42493a964a2baa6a94a4abaa69f62b2b014cc28d275360c6852755e49c3fc5431a154b5558a0c588869faf91f28d7f841bd43e506ff3e87d1ea1e2759890c5b0ff7c9e4854d83c4ea5b060ca5fe5ea154a9f))
(br 78
(br 82
(k 7 14 0x41e66909e28198251d0746d033064e465fe83183370bd9c922608913fbd44a4fe465f240c5955d4f5327f64c549889bcc62a4ae4211e591243f9c672ed10a60929424b4cec76a06ff389320cab122e712651e163170fe998d91b2365b264c13a8710e3214f92325)
(k 6 8 0x1151fa8a8831d5da5ea6c64a445e93176883b250a0b3a1bb4919288c9fa83262ed06d17e6248b262aaf0be4f8b320e5f27d7a27c495235ece5daf5))
(k 7 11 0xfeb8a0c913d48a88a9157ea15eac91194293211e9ba1592ed1153689ea1a76a147688f8a9b5064349ea2a851ea264851ec8f8a9b5920653fc3522a51e2849fa2947ebd592bd10d3fd6e7a89dc341b4ea27c9186bfd4a26c42abc2c88f28a944d93706d1fe768f0eaff52cac7f94a7aa7ddac1))))
(br 89
(br 87
(k 6 10 0x8aa72634e8836689118ca6932949edfe2648f10a4c9ec3da0ddaa51fa1ed9a848424f54798c7a9ee1ebd1323d8997e8997698a3d57a3d4489e30d21a36c554ac9)
(br 102
(k 6 10 0x4e8ea5a8753f92987c4419cae19e570309d768a13d494a143c9224290dfe9f1522344acfea526c94a460611aa9245eab70fe24e675088b24a2b9fd3a1e27121f254d8890fd9391b7fa153ebd)
(k 7 11 0xed22a929da9d2d47696f030b781a6c2d53e5b83393eb55e85aa84c92dd2216b1113e27d6abd40d4b2716223c9b3c41032552a757b091da40d4a3144fbb58209181a953a03aa162220e06a55a84fa9423d4a116751c53623c854fad57aff21e0753fa956e21e8d58843e4aff7684fbb58224a4faf56a4a498a7227e4aed28e18e1e3f53eb129227c672f833ce44dc3c9f92af53af5)))
(br 77
(br 94
(k 7 10 0x10f0929ea8b91a064cc52c0cae15492c24f511e1c4cea531a748d8a7868634e871495fe4ade24ad3f14e92a9666252f5116154c64f49f4acceff9192581ad47893aada468191b3c4e248c6343c9f5390d46c48e3648e530f12342a7e4acd)
(br 91
(k 7 10 0x29452a8429d4a3c58b030419b54af52ba8a9ea10711266a124e91a52f57f9332227aa0e1a295e21074d24a7512baeca4f143606b521e1070d12941bc5ea06141ad440a441d6570d0b50ea9194bc606cd)
(br 88
(k 6 8 0x20c8a9fac508d91ec5578751f5eaa9103929ea3d5693f4de49419c7550c54f531a749286f27e360f58da0c5762a634e8aec94fd24a94bd5037f90329c7c8ce2bcf53da0e1ab5)
(k 7 10 0xcd21a3350d88942b51ea19e063d47aa06c5609110c6f50ce18cb7034e8445070d3d495c0d6a14281b04cd2225095511f2581ad5f2a519a1ea91bfd5224b0d1ea19e06ff08199dfe4ac7a8f68386b04cd0638886345dea23c6781a754a142ff3d43fd0a43deac13353eed))))
(k 6 9 0x8489f2a45e9da9d7a8b76695e0c5578af95ac43fe56bd152488912a4769332b66adc3d51557b26068b)))))
(br 125
(br 118
(k 7 10 0x304a9274648a38b9262a48bb053e7311764abc27526cd0c9304a97a8c9578529ecb724d9a4d17a528c94993e22ac1126cd40864bd44fa94af10a5794ac194859947171929324e2a451c9dea9f4e97c8b9265b93e5144996e4fca46095251ced4a11564ca4c12a48b92641d2324c2fa2ea34fa75ea123499115bd1445d665b89d49d4d9a71)
(k 7 11 0x7527ca52bc1e2a30a590a744ba52b54fa1ef51193a92d87b344cc4dd159a3361e28a4ec24071629cc5f4e89b5abd53e42454a944a56a54bd48aa66a281d51eb387b356f1109f62846d47177e82469d3c58a12718b3b4ea7e2aa35288a9fa0fe4ec54fd49c5d5e0e27ea4c4a5454548dbf6461358dbf49897af18ba8deac9))
(br 129
(br 127
(br 100
(k 3 4 0x62abc485da3c5ea8b)
(br 149
(k 7 12 0x499068d3e47cb14cd0634ed295350630492d358a24a1074d8ca4d9a11a930ea9b05aa369a8386a942529da0d6a504a52d61ab107cc659a22cb38689b1a4b2a9416e9746d36b519a242a2c65234d99e4abd25229452aa4c186862c8c5bd0642ed)
(k 7 11 0x25d1123426e4af95aadc50e969d8b5274cd8d80e3253e68625d6e3e636b54da94628b53348d949f246c6689ea4b1b46a4d4a9113b1629b5288d8a1ced1b4988d4da95ea27424a7aa2d52b71277c96e608a5a4cd655541234f94da9492ac5da11b5987aa34b13e5369d2bd7b39)))
(br 91
(k 6 10 0x22ef5334335da7cd8c2459a21aa52aaed2442448d7ab25473b13b335da335f32b0ed7a895bb4f966a2c2d6224e52b4a50d02acee1a29652c1335da514b525648b35f29b)
(br 139
(k 6 10 0x48ad49d92a2aa5126cd136276a53d450ca394a6d06ed2f42bd8a315da1314ea962a12946d1aa30c551c54988a898aa396bc5eac9)
(k 7 11 0x52b24123255a89b836d54c9a1936a58a88aa452b66be4294c1334ea28683a9426c8d52b0452b343f936af41890a2aaf64bb42d4bd146274c1136b59289b27aa38aa940da8324526cd7c8cd09d1ac5498b2b52a8c608a524e6d4e9394ad469b18249d3a9584ea35ea4ad9a2569d4da4dda17a2372d46bd59323))))
(br 89
(br 145
(br 127
(k 7 9 0xa523642b14498f92c4c950bf4528934d89f608a554bb408576a7d422132b14b1b49b342435b26ce62dc399ec589328b1622732576a6e1e2c4c98dbd44da3651521426562864b26e1e1ac314e71b4f846cd2975a91b1172b43c8da7d9abd)
(br 102
(k 7 10 0x6b56c9b39a944f826cce4f54539a9496a2a5a875a2a7e221c53713f4920d26f90f652c42d8c43d8a7e9cc11e40a530f42a6d3e1fb7758c9b49bb47c907136fd07b26e8b113a839c5d0742656142185367b1454dade1e25c854dc8f27410a4499d371b1452870fa49cd3ebd)
(k 6 10 0x1fa5abe42d4c57c89f5e85abe488bb6629b088a75da444bd93a9416a18a929cd3a9f5ec244944ed6c24e9f4e96b115e841d0f4ea34c52a427e2a5149d87a6dda0bda2d6c629fa10ac54fc6d92f5)))
(br 141
(br 127
(k 7 12 0x3144d522fd1119ab344d55e14223526b5274af9288d2529d7a925233354a49abe49a90f9ec459aa513a2741d6629abd5fab108d7a9fac92d6a989b2d47ea32cd3a8976487c9d52624a515fa52a744d4b634936b521e7eb353ebd)
(k 7 10 0x7ab2426dea26d9a9f14a5e8a2af59a16a9113a5aa949398a4d97acd4fbe45a98a5885aa4d3657915528fd0ea5aa6cc515e86a959a21e25d273c53ef50752bd36498fd0e69b4fb357a314a52bc7e8af49bd59317))
(br 127
(br 94
(k 6 9 0x4d17d251c4464e24350909facc3c358af38c664b432322bd8a13a791d61a0ea470ea2911a65928cd2d4fd3c47ec3c5799a294b52bccd92c64e28f1fa90a4a86a1225c389cc8b87a32b7)
(k 7 11 0x1197c96264bf48cbb43372219a8f9bc340f6b53354a2a4cd768cd5bc943b4cd3d96e3f50d268669fa7b9b89f1623f16a2959a7b1da52ade4aa10434d283282b2c96864f50d494c547887a32cd1070d3f462a1a43d9a7ed94f631592af1824e90a1521faa198c7b42c3dda1fa9f212b7668c91d54d264af1fb174258b49))
(k 7 11 0x14b1510693c350922a5eb344364e4551966a12a9a7c6294a5e8435229323286a4abd66adc07ed4e2a8c9292f61e9f10f5eadd9aed17a3b4bdac8d2578c9489154954a314ed988f1848a52dc8c9fa11a50d2652ed1e2ad83f1fa7b2dcbe464f13890d92af59b17))))
(k 7 11 0x18b3b49d4a24f234edea9f09f93a62135b1a7693a7deb1714a7a83153aa54f85e89f8aa94264bda98c5234bd3f4f63148d2f4fd4fbd64622afd3143f4c58aabc27e2aa51fa6297a5284bbf51a23442b14a54fbd62ec913a4d88ac5cb53155e11a9d2d4c54f8af5e849d3b252764488bc9d3b0d09f22e939384fcdd5521ac99dc554af9))))))
(br 56
(br 164
(br 93
(k 7 13 0x11509d83bd46093a5898a66bfc11ba3a7e4e40d0f4b4454b193a1e9f2adea6287721c9ac1d9af90588fd4fc1c7ea15ea3f47f87fa36b38ea458ac907d8aa8a4e9151fa878e82753e58c8d0b09f4eca507096c1e47031534f9570f7a893a744ea6483aad9a48459c3dfeed)
(br 102
(br 118
(k 6 10 0xb32ac7322c14b234396e7f891cfd035599c4995613a55c1cff458ff48c632cc4e9fe934b8ab819d426cf64383facd6e215fe1cc4e9321cd1a432064cd2d3e4c17a97a9b033d4ef67ec7d570f)
(k 7 11 0x23b1510355b150f1114753abd14a126652dc8d96e8ba1eab8a95321f451271b20687adc8d84347e1eab62be45595e46d4a2948394a4457b334e84763684a5caf23a91122b3024d1ab34badc4755e2cd3387aad8aff))
(br 120
(k 6 8 0xb50fe51a942754a09194a6aa562bfc5793a28d8a2529d7f88b28c87abc94bd616bd051c2dea7e8912958a42c8b95ec52962ac9)
(k 7 11 0x10509d5285bc3dea3d556ed0f55e90b18b1d22ef56482ad524ec75dafd1524e98a3fc2451d84c154a43d6213b0b5e8f514b1522ec50854998afd64abc43e1640c81ca56e22285c3d7ab50c58ea2a7a813e7325e36931562ae3687b148ebd5fe055a74a58abd44751552b15f221412727aaa0640c9f28cab87a94a99265b8a2c9d0f4f9030861fd370f55bd44cd364cd5659bfddac1))))
(br 173
(br 127
(k 7 13 0x11d6296b090939cc8ba5d2624e2952e932bd8a04893e4ba95271b82855a748ea4dea3d5dac115e2bc4fa5d2624c43d3352a757a12143d3355a744b8a54885ec6d3e14a9712e9d8ea4dea4844e91b5989f245272915e4bcd58af12164e9da18b1b18aaf2670f55812f0f8895ec50bd2161eed598af0f123b2146d2e7512e296369149b340ce43aacc96290f192f17a8f921c99c1d9a4847ac3ddabb)
(br 102
(k 7 11 0xab11f3d54649bc44563a3161f112065790b45d4613b2722f1b499455b8b745c83a2f1b13a4c8d24b5ea22ea3579398fc3d56f9057c752624f1d4e893c74559470f85af48185ba3e1e5d8a514a8724c87ade8a2eca3294bd11749e3a49d76934e899c1ca32ec2689d5ec3d56ed)
(br 87
(k 6 8 0x275ea233155289d62be4938e6789172ac51c2e1ebd0c522ea58a8c522ef545449c49c5d4b1d7891f41c62cbd0b1465595749c629354762b1b49c5dfac9)
(br 122
(k 7 14 0xb118278a7c78adc5e9922dd82930ed18a4e5f31b09d7c9db0f60aac0f94e89127c2fb258a76c8c7e9e30b2122ae1e819e33b838ed1929325278c2c609e29f9390f40c49e16f15b8244c927d8b1b4a427d7a314a564bc62ea31154f956156fd9182453e5592749a75f248c27d3b2940c266ab8ac1c4e88755c3ddabb)
(k 6 9 0x6296a78adc7eb242a4c53f5763049d0bb64b15231d1da5a88e8938abe4498938da070512749a1e81bb58242c5199210f8ba757b1d78a9406760aae0b09)))))
(br 182
(br 93
(k 7 14 0x93bf483bd40a3a8b1593a1e9f12983aadea6291543c96a6b0766be49191d628f12529124694a15eac909d8e849a6483aad9a10a8f4a499a062429987aac558992169328a87a7e4e49d2983a75eaed09f24d8a44499cd59a43dda3e42763ac12372324e4864699c1deaff)
(br 118
(k 6 10 0x21cb71eaab3f4879270a39dc3c1472794a1f03529fe4545b93e2731d485570f7ab041173b1164ba4c8abd42ccff473a88f26640a6c4396f450a385a74ff11aa09112f6323053f90aae1ecd)
(br 133
(k 7 9 0x2d4f1334335fe838f59f85ea74ff1922cd7af193a2c5a8bd4e8b5458c10fecd558b53351116a66af5670f0fd3357a3d4fd21ecd55a5219a529933b052a064e29592f520e2961e1a64ebd78a8c19b0755878b243362eab518bd18ac95984e9fe78c9c9112778b2526af)
(br 98
(k 6 9 0x43c7895ebd0bd24c9f8d8fd23ac155c141eb1b13f150af55c3d824e45b9570f66be4454fd57893122a378b243e4c18795e43c5721e9392f4723a87993335984f8978eb04cd2bd26ff)
(k 7 10 0x3da0a8eadc22ef152b242ad9af9082a454a5e8a515ebd7884f94a49e07056087cb343e4c957823c73a3be582a58aa4c43d9a8b8f18e8a510788a52f521e2f4a599c75fe294f512610f66c5d563d53f157ca748196a15f05325fab1)))))
(br 170
(br 127
(k 6 10 0x18a57c744ebd4609768e8c176c3c4758b091ea15e9304fa95269d8e893126c52522ce3a9d5ebc42f63a0bd93a2c59926af85849d1b2be3a9315eab628f95d8bb24c5ec3ddacd)
(br 118
(k 6 9 0x176932f494c0e4e9b093093c3e530360a9443c4ec557614b1516e55c3d82f51264ccfd12e5bc3ea61271d12715a280fcbd96c3d56cd)
(k 7 11 0x2d428e732d48e92662a8ccd8baf42bdfa1291fb1d55b15830507ab14af7e8c54548ac75e23d47abf576c917622aa56090f3145bc559af909d7a8f587a1215e5ea747a95eab7e88ea745d907578b787aad9a33466a4c51bd48eb24126f53351624d5e41d2751af5e30b)))
(br 140
(k 7 11 0x20a7e99a4e87eabc829feb5588879e31d4161626acd5d866be62a1febb22acd769f42f6162f53a1feb5589da2bc40d3a76a944d616295dacd5589d3b54617a52bc47f881c151d52b047f8a548a3a64abc858559d4a576a2acd498b53b476b35764d)
(br 167
(br 122
(k 6 10 0xc51923fd63331fc9396f0b14745e365793387a06ab13a22ec962927253178584fb04cd76a8c325fa2747ca459a20a751f29127d829303f646c92164fbb458881a4d3af99392146dfebb)
(br 98
(k 6 10 0xb357976871da9719a78adc3e4ed1db0b2ad0e3c451956cd5bc3c788c18e8b73b451aad9b1714659a5a42d5e5ea064a47ca7423b1564a0a335f31b49c9c498b324e3612eb38789344576ff)
(k 7 12 0x889f2cd17a3c54b1d3f5051e3291055a9fab119abb0ab21eff3c59a0755b9355eb342acff668bd2bde2a58e8c923a66af5fa82c2c2bd3a66893528bb14a84ad4af58857a9592126cd5bc5428c9d7e8ff12687a06a560903454ff5d90317a88a066712e819d48596e7f896af5570f0934e92d4caed9aed)))
(br 161
(br 122
(k 7 11 0x31466bb47f4cc8796f0b07f858cd14ac1768b558887bfcb123abd4ea6c918629daa922e9d529f2116c53b582ab16e27cb7938ed42c8e9927f8ba8c5b92e7fa2e3f4cd1dac13c64e931da7c8ed3e64ebb)
(br 188
(br 98
(k 7 11 0x11d33482c242ad0e5bc3c40d9b170b7518af335272715e3c526ff15e8e8b76690584851adc978791d126cd8b9232eca319a57a4e4e2bc78a4dfe1723a66905848789568719ab787846d26cd8b93b48cbb13ea315e66a4e4e2bc669e2937f8bc57a3a2dd9a2de121e255a1c66ade1e47428e76cd8b9034ec8aa132313ebb16ea328a949178d9e2939390f2bc78a4dfe41)
(k 7 10 0x4ed1d20b0921676b34859da2de2b0f0f18e9153b59b170eda29039492345e36455e32720a42d9a76bfc454ed8190f578af14a2957af18e8b184915216bd22af91564e94aed669153b43f93a76a8c7e9e23b59a931dabb939051e2bd15685b34ed23678a4dfe65))
(k 7 11 0x4ed1d334588f15bc243c4629da529f2ab4388eb14ed4556f0f1e243cc5242a9bb5156691b8ec5c11d2bd8a52c55920cd49c55f20c149c6d298289f24c39d152976c9c126af2f63a82857a1f0b668af43c669e293629daff)))
(br 122
(k 0 0 0x0)
(br 98
(k 7 10 0x1dac11923c54b271831d10e193074bd262768ec1d561272785abc82c2449a2223612665a2a94ab7c88788d81926ab76b343350f39873579762667325cbb066a1d4a5eabd660972ecaf90a36cd3c526ff)
(k 7 12 0x334334f152c74fd41414ac18297a5a93b2915e4b5055a91d7eac43e59abb045926ff2acf16683a9565eb342f5461272741d5ea58e88eaf5fa2bd0982c2c212b15a89b2bc57ac53a3c449a16af3050352824d02a2add9b150c1274fa3063a206c1529fe24c4ba065da1f5309a24cb732d1440e0e2954587aac2f49390bfd9aed))))))))))
(br 164
(br 47
(br 93
(br 127
(k 5 9 0x588b113258aa4fa2ac992c53af526659bb44c956cd09927592558b348c854f90946d26c5)
(k 7 12 0x2d442dea9d2165a89d46deab11274f9151234cb350212f27d0a99306521ea8726c4be3afd10397828d334591c9c939eb0b4ebb43f44a64e857683f5327d09f8da15ea21c8ecbc399023f49f8dc9d8a4c4515da7e9238ac9c7e90b24c33a1e2b1d4eb2419a7abb68e85884b14cd9792341499c2c578918eaa97abb40c91cc7549bf63a8490b7aa747cb360eab))
(br 118
(k 7 12 0x3162e24e4ec913a3d556a909d4d8324de49a748baad5efd15e93881aacce49c49a5c49957033a8a33f451c9d3e40ca310b599469f04e50346db50b52840a75ea20536ab87b047e95e24e4e246872dcff27e81aacce1ff213f48accc2752727157033a8b3137173fcb691d7eaae1ecd)
(br 98
(k 7 13 0x2228ec248ea128b2129723a64abc849f264c6c64c0c789037c864a74324bd51bc617270c95983c5ea8e99ab319a93a36934b840a4c9108aa1526c9578c98188d9e29f11b7e8a5245e2c951c5c0af599468bbc57a2d4216814f881a9556c112f55b35f22bc858854f8a555a8d930f13a13ebd4b88da1e24e4f1d608912dc4894ab32ad9aff)
(k 7 10 0x82a445bad4c119245d7af1052c9e3a7a878893af59aff99a7423a7f5b84e92752b049389b4f9275bad424e4e558911fd275bb35f23f457a948b9e20ab51c75fa9d64c540a152c547ca3af5608849eaa91eaa32bc57857c552764a75fa28cfd0a364bd4275922bca37aa947a95e4d4f551af5e30b01ed537cc3d6ab1))))
(br 38
(br 93
(k 7 10 0x3142653af510b46deab119a25e9327e8aed085a462a122c50878aa763a12393a4c9f3c5eac91da3f443c3c1fac98aa7443d0ec58e8f914748d0b3ec1dea3042658af966aac1629d236939f5ea2a485768ab6684ebe44fb049713e4992e43acd8aff)
(br 102
(k 7 9 0x10318b0f23a4eaf412eb7499114d42454a43d562dca5245671d62bfc49cb749845cfeab12255ade2a29423b578da061029d2661eab62be42950e4987543d02474127278ec850f7f881cac819d445d5f1d25a3c9421ec7f4cc3d56ed)
(br 87
(k 7 10 0x42cff1db390bd84855bb5fb1d07f315f22ac59946a5858c57f88742cff2167e9526294aab76c3c18a937f89d216a555a44829157a9da2ac8ba4d8a216f545448a6a8ab15e23b4c5122ab117a8a4c157158ea75fac9)
(k 7 11 0x3d556ed08ba4592399563b5523253afd04e89762bfd4a28c529ea9d5e81ed8a9129452a7592f1046d6285af6122dc43d3abd21eb17a8a32129352ad4122c58e9ea28d4a22a5bad43153e55bd48e850a4e938aa95f20ab8da1ec50c58ebd5fe2acff0ab508ab81929272ab87a95dac1))))
(br 50
(br 93
(k 6 8 0x9d23ac519aab16a2149d7aac40fd598da9162885c9cfd1274892743c753ac90fd4e8992169d7a8599272f24f0b57885305fe2ad9aed)
(k 7 12 0x16e2ad0513a939eb173b546fd0ff528a52759228c9d5ebc409d87bd5f2274b11170b5ead47f852c55f23d451a06a576b04628c5559623150b1fb1d18a85c3d7a4747e98a858c555c3dda3b476c9c8bb145e93af1085499da629454753afd64abc24e7e8915ba4e3e055a456ef98a91549cff21e7faac2ad1a40d2752922b7628fd24ea524e3aa4cb718a48515a88a17eaaddacd))
(br 80
(k 7 11 0x1825a866af4c94e9623f4cd5d91d41493bf61616e58ad458893abd929d24ea53362a3fcaf2948a9155db35db6d16a5e9da8e90b2f45a97705849fe1928ebb44555664a74b5578b521676b054a10a52bb59b3d)
(br 53
(br 98
(k 7 10 0x4253b206af0a38ea1266c3c2dcab66c5c3c57a335f276c9c23ac14989f5dbfc24d5e21c7caacb787857a4c3c59248a8e2e1469f1e2bd3b4b7938cd3044c93ebb7fbd484a7621c49a5d5e27cab1da7ca1c66ade1e3c51d14655b362e27c57946bd13e30652ed1e2b79384c93e4baec6698257a4dfe192af10e21d565bc3c87a36ff10349891325471716e5d88ec6cb74989f51c9dea29)
(br 122
(k 7 11 0x731933319b231da64c0c19287abe6632454bb606ab19227d3a3345b9570f76a8c468af859fa5b8752445a9829f93a4c41d274f891c1d562a5febb0bd4e9da2d56221f33192235db0355849d5f0b234b74989d193151922ae1eed5192713a9f09d83aac54bfd76290b13250e4f96e1113b61f330a976c0d563249d0b727e8a94bb54642c1d52e6319a8d21260add261daa93f44fc9d7641)
(br 14
(k 7 12 0x9120a5ec245ebfc1da64c553a3f57a5aabc7c97a5b94576b348191b304af4989d127a2bb546a51da4e97a5a9222c6123b5fe11576a743b5fabd2d55e4745ba4f153b54a45452bb59b550ff998cd918c98184e94aaf19a52c0d5613b150a5a2bb546244ff182a50c97eabccd498b53b4cd3fd776d)
(k 7 11 0xb58297b093fc325da193154e97a5aabc3fd0b2de1278a06a517a49cb77c8a52edfe16f535143a94aab23a90bfddacd1043b53a5e96a32522416123b5fe1da9d2f4b5578f11db035291510fa991d48e8a7fbb59b55))))
(br 59
(br 98
(k 6 11 0x81bd476b353b17687206af15e2ecfd8e905848f93b59b1f16e5d8b7518c155c3c8189dc0d26294cd2bc64a4547172069197651866be4ed3252727126ff)
(br 32
(k 7 10 0x274b115e66bb45799a40d4aab1924e8cd76a8c789825a8f13054a13a751f29166a4c4e96a2bdda66aec4e8cd768b558864a1f331db035589d07f4ce1eed51858a5c66bfc326061fe3717060a94ea488a34f99327498ab1da64c9d76f5)
(k 7 11 0x274ed16ab115e13b151d59a1fd4aab0a57689f4ea8c49d9a294a3b34ea1cca54f85aadd2264a4c193154e96a768ab66aed5513a768b558864a1f330ed87c0d563249d13387bb54625c8dbfc81a37171221daa34f993274990b2ac64c9d76f5)))
(br 98
(k 0 0 0x0)
(br 122
(k 7 11 0xc916a66be42ac5494a57accff0b0c13a92216a60c9d3e1faaf64a4c43e161272742df29d1520eb1d27d0f6088aa06939d44bd2d5ba4f0f66bb45796ab128e85885335fe0e643d1d233fc4ce2b0b8383fd0b4c93eed3264ebb)
(br 14
(k 6 10 0x2742a49d2959aed15e5aac43366657876a9476b3606ab0f945d3a295daa30f11dac15287eb255e66a4c193154e887a0e93abdda5a8992ad9abb)
(br 32
(k 7 10 0x274bd2d44ea448297b091daff08abb53a3f57a5aabc3b60678a948a97651c7f9570745c5d927272dddacd17a4e84eb245299a49ade2a14ab5126af859621929d2d4cd5d8bb304ff13aaf12781a948ba1e49e3a24cb78ab35db55)
(k 7 13 0x274bd2d49142476bfc12655aecc976876993154e8fd5e96aaf23a47464a762a76a948a9761d455c3c4caeddacd16a5e9da274c18e85ac14bd849fe0c98aa74bd2d55e1fe8596f0940d4a0ea93274bb0ea4294aed66cf555)))))))))))
(br 47
(br 182
(br 93
(k 7 10 0x2d42472742dea9d1238da0e8489321441deb0b7eac441d274f83d53e8594842c544cb350222b1d21649b34aba07271454a64ef54ebb42a7154083d523030ed42c56527887ea2a3b6072710749e2b1d4eb243b68e212c53365e3347a8f981a748892657a067d83aac7699a3392e485262d50520a8523693ab821d3a84b1499b362248466c9c58c6deaff)
(br 118
(k 7 9 0x4ea4c41d3aab13a43d56a911d4e849a7483a2eab57bf44bcff27e421ea7524e9f8a93349cfd8e89f099ce63a90a52ab87b041fc73998872ac455ea759c88b9668106351a2e43a7490bfc9f851d1d1999aae1ecd)
(br 98
(k 7 10 0x2bdfa206a923ac155c143350228d5678adc4753a57894c3c28d3f1778af443d6a4551b16e4fc9c4e6362ae1f1d6088dce50f66be47a849cbc8aa531722e97bf55e14727093578911ea8551c5de2c911d1829f8d84fa3ab30c14fa3a934b93319a60aac485ea8e8b59eace1eff)
(br 88
(k 3 4 0x27c4f9563253afd)
(br 78
(k 7 9 0x4ce1f1152b34334f199a1e252f152bd440dea43d9a46ca309f51c3c519264fc9e2af911d7890f21eff1e31d99851851c75eaf10b328e1ecd1234ce3a98bf616bd0a38591712645c8593f3b51bc62a21727475fac9)
(k 6 9 0x4f993053d4bd05abd505489930311d5ebc464860a94cd559271e3175b846d9a3364ef908557b2527150bd788215fac9126a51e2bd57828c938aa944554af5608f13fc3a87587aad9b0b))))))
(br 93
(k 7 9 0xf510e3d4cd83aac7a8f55a8f56299af9127475fa49c4ea2257c758a247070fd91c9deac9156438af3365e246f512355b360e13a872524ea4c4a49d7aa7e4eed1da669ea938cd3b4f51da6696b351927ac9cc6162f53b552267111325591b49d3ef524e78a128da4d8aff)
(br 81
(k 7 12 0xf93b43b68eab03193e9d17af14a4af0b105474f59488eb262a4144761e8192366be478a3a48deac9628879fb1d3d4cd768a5334fd3c6170717a768324de9d17af18589132526304f15b876b043d49aaf616f14fc9c18af15e8f155862af48a98a85a942255694bb61e3045ebc53e13a8a99af9489151eafd044c754a5e852c749dc553a10af562bc59317)
(br 89
(k 7 13 0x1568db3458c2419d568dbf41db475593e8592e10b314ed55b350f0f0b13b48ea3623af5444bd87b152eff0b111b43d1a8c9fa9d398913d4cd19aa52c4c93f86099aed4b91510287bb43163abd0fd49b255f1718a4e84fad4c1335f20ce9d3157a24d9258c9c788c53fc62bd58240c2358a76a5d9ab7)
(br 73
(k 6 10 0x64a743fe661ff09938f92c636b51da3fe363e445bb64e0b78ebfc3f4b749e3aed99b049384b9ff3313b2746cea18a5bbfcf948b3483a4e1662e48818b1b8bbf592af1da5b85bbe5220fd8babd9303)
(k 7 10 0x9f43e765ebfc3fe361fe41dea6698e1f5317a4bdda2c5fe5bccc5a8bd66c8c768c991a2e5bc0c3b5427a8c517aa9a669d788f51eb530f576ccd8208b62c6c11aed314e70f1db336681fac9246c7174cd5eab))))))
(br 127
(k 7 11 0x62858cd56b09062c6e0a13af509749a942bc3a96e9749b163a2cddac113a4982de3a935e855a7425cc65ba4dea24d3562bc48d88787891099448b7328a93ac751642c87bb44b922c55989751c910c61174bc9d6e236752458b1d49b347a9da668b124c9f938ed3346696b3513f27318ed54859a64ab24c84a7d8abb)
(br 102
(k 6 9 0x8ec9c51c3c2ae1f1109d46c81a4e8da4d4a2ec62c6c2053a4c9230f55be48789d8e893c7451c3e16bd0a52663a8797649d0b14ac54093915e99c74bb0af3d8e64ccb30cea143c3d56ed)
(br 87
(k 7 11 0x18a3d5358584e912fd10b49bc63abd07f42dea43d6a2d443e3285a4e8ba962a15649a758af9054aaca53f63a5d8871163390e8baae1eed0f58189da53178a814b178a9ea7f08ba963a2762a24deb0b0a324e2ec57891d12659cbc93c2c438429bd464555618b1b49c5dfac9)
(br 122
(br 62
(k 5 10 0x9f3993ab5304f111b4f8b7608c978a4c0ed45c3d82ab17a7696ea319227dda43c91c1d56bb)
(k 7 12 0x2a4398bd4ead4275f276b0427e364e956bb17a64bc42c45ea756a294b7609e21da5bb052613a48b055645c5b8f18bd3c425033c60e122f18bcec4f89127cc98b9cc4f96e76c9d4621c21d3a9f10eab5d9ac23b1b6495221ef92f56a4144f93af914aed608a312685af41ce2ec97890513af93b576324a911d5e992f11f2b520a275f2295dac120a10e9d7c8c576aeec265))
(k 7 11 0x16e58ad4649f2c50f127592fd062adcab6096b052f4ed13a3157618aab2dced609e21670f0ab628a98f962b253abb43c742450f5a87cc5449c93a4df31d24e24e938ea3681c1449a0687bb5821931509d64893a8e171d78a942d57b09))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [104] [105, 103, 107, 101, 106] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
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
