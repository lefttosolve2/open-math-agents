import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H3`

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

def rootR114 : Nat := 0x40c00000000000000000000000000
def rootB114 : Nat := 0x20000000000000000000000000bf0a2000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val ∈ ([107, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val = 217 ∨ x.val ∈ ([103, 101, 97, 115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 133
(br 85
(br 87
(br 104
(br 145
(k 7 11 0x276ba952c5191224a8774ec4c2544c9230d127869b42452a24461359f4c626436a549d3b87d26c3e8ee4d92639aba9563c045493a4c8992a52a1231312da4a02950774aac5720754ca558eed07d254e63b90643d4b0eab52c51e26491162c73d93d4149cc850f1214667a94d2d6eef)
(k 7 11 0x147369134b5da99284912742dcb12745ca5a82a4dde1431917313172b176c5444c952326b8084ab1ddaa512109d74cce322a44caec2549189bb65a25490a4e96d6489d1cb70c7349621d47d4c895c852d5ca4e0b07075478754589092a752ec26d433dac4c616a7506174a744aaec31a2e77ac50646526244948fa3d9063b517371163b53220d3a49c6410d589ec774c9224acb626eb))
(br 92
(br 88
(k 6 10 0x23d0712320e6f7ba032514d3ac96c1cde3ac96c1d2607736c06469912d8391e26496a442ea3e6b170ee48cca195d64ae0b0903d9943d9b602ed)
(br 128
(k 6 9 0x10f28650d269720a4cd0f4167a3b85bc5c5ed3d0f17b338cbe44ce5ea784bd326b10990a1e953b8a5bb5df2312118e468ca0b07)
(br 80
(k 5 7 0x839bd230de5ba468c896c8df2751077ba261d43eb3632ed)
(br 72
(k 6 11 0x6347923359d48307524dd69184bad64224dd21f46b1d52d415f33d0de9187ba0b1548cf93a8829f5272b0fd3b6124f4fd9083f2465d2de526525a82828eacbacc32d2d43087d434eb05909d307)
(k 7 11 0x1d691bdd090f74beaa9692d83be48a9f275a668796ae909976899266f966c643092e256734cd090eb3292b41e0a3ac8b8c985262124123282a5a6125caaa0a8c90519b19308eb3e48ca5b079991984a4d0a212a7a5723246650c32d21a4265683c152a0eb070b5899ed3520e1f4655d9073a9bc1f50d334c6959df2323220a7d958cd30a4d3321)))))
(br 80
(k 6 10 0x44427c0482c6409f2380a327c9d29d101484f94abb4495f24449191124a9ec8e26f93a86f4e84ca1562c70c222af7749232960222a4cca548c48cf715a3c65dacd)
(br 88
(k 6 9 0x1214a43ae5a5a9642749191a0e16a84af51e2d509335370108547884a157ae91d224c90a03234c9233ae125651d425da1cc399dc49bac80c1d8e95)
(k 7 10 0x7c9d2950c724acd3e8145f2cd25696a0abb4a9d32120a2351e0c7234152a1f41964683a558f0108aa0e8ca0dd24cceb0cd8c9941066146ba43a9da213234ad075d876c94e966a5622a92121adf2869093e4c74a8950415f2949acfabd105318d641d2a41482c8d36c7809d291)))))
(br 119
(br 99
(br 104
(k 7 10 0x294eb44c224de3d8ef2311191a4248e3661052c86261de474b0f61d7210997589544cb686730a1a271d448772844696244c448ca4dd6274b1224255132d1131124c3e8e62c49d224f2a191ce458889a2d4a4e92250c1f6722447d55e931350913272296332f50d2715)
(k 6 10 0x53a4a0f20f2b30f3234ec9489bee32a115a5085ec8c4a912939483cc94448f2ed112b588ac4a38b3162a5a1f233d887c8d21a1a5e13744d0c2262250acc4d91222477589424cc8e3701))
(br 117
(k 7 10 0x29c598e71912a28632a913a49a2223b1154891c4487a4d2223aa92928ea7542e9054c962216b231632922f1d03b9369d50c944b96b1174af4868499434f45e2a2c453d2645d7a91948a18c93d27a56cb44ed2e214a1458b74bd274f45e42b92329692624d2212719549494749dc652d13587a7296c456ad1)
(br 123
(k 5 7 0x48c244972a64b111124452e25cb591ba48ea2a246b1246919485aa9491a5e42b9)
(br 135
(k 7 9 0x12310146542167195484893d54c552368923126445668b143889cdd2b71424a5214992125c4492e9316a7682ec84ed4bace76244d127b191669192f2196ae448d628ca2226a894142e52eb18092314280a22730b5496461634588a5dd2bd)
(k 7 10 0x4b459a4721242b52aea1d3ced162808b591af453e325e9a24651134552404d110d5265ab922280af5224850125ad116644c456a2a429506d1054a95a2b525a1a280cdc90cb686b920288942b34592155c8ca474f202b53b4246e9588b5808e988af52f1b)))))
(br 135
(br 128
(k 7 11 0x12225532c72dc9e96e1f622523ae9333d4658ea10a10a7499dab16682150544a2c7da9e76a5d7226ab35a845acd6f3b084ac494a269a13d48be41f4855ca5c2449794a32894988953c2e64a334850ce9129e973e8910fae95acf646214a10f99ea456ebd03e4a5a7a456e5e83cb44893a444ac56a4d4a9967371423b55d44d145752a58d0d8e1dab1122bd4b825e87251222cd4258d159b11)
(br 104
(k 6 7 0x4d4a52dc8c8e9a185cc656677242152ed8ccb43b4a92756663a84a19fa1124ab1c4dd6658aa5db11)
(br 116
(k 6 9 0x2d67a59a461332b24b4329f3d498a7a4ca59dae419a4ec847c91695a45262664760a9d508f988adc9288512e7990942425624cc58a42b525709163259192113aa15b9552875d1525096244d1622bd)
(br 140
(k 6 8 0x1f225d0eb902f69ef95cc845e8cd3b553110f92e44eadcc7438bd2b46396efb3b4f224ca50b38dbb59aa1)
(k 7 13 0x11125288a12244b7335f2142f917b097dab490889484638ad5ea44918e65c52148cb75e98ea17ccf45e8917e8aaa153b2f4aba872d0939d97a24699a3cfd96a442a92254a85f22a258d5e121329303da5c73538e439adcf790858a4cbd17b0917a968948892b65b5548942f97dae45e84b89749ae6423ac5c92258af6122a458866a5552ed18e25d6254bde2325)))))
(br 71
(br 93
(br 136
(k 6 8 0x266ad28a839d6b51165e96a890eb3c8e9448ed3ad5a48d2ad1079569a274ac423a4d215d23b4eb235a24dc45a131344834c8d2aa9)
(k 7 11 0x90ae4b10fb424ed4ad6224297b44b10ed112b558c4cef491f21daf948d720deb9908ad435215893348c41ceb5c9dc7e9d61d65d41a466968cb448e024d45ac8d62bd096ae52a748b9908bd808b9495093a474aa56207dd5ce91b64675d4c255d6254da7712a4687696d52254da7ecada293))
(br 94
(k 6 9 0x2e49129c23280ccc99c4ce988a242c66a8887dae431c0480d2e46971d23e4a116b2116a3a64ab1918fb499133a43c92254c9622f7)
(k 7 12 0x44c444bce92c622eb068cb44b52a465d311998849d2912a474952a124dd6b720a1bca5142ed899011a290cb4a199896c84529daa10ed509233a4f942a4490ad4488f950aa5ee484d114e76a84769a2458c64152d42942910913465ab510a3452650aa5d618c29e4218d63491d61ef512c52191891484b131cb52eb9)))
(br 151
(br 55
(br 136
(k 6 9 0x34497454f91fa8dacc1a2bb3e9018685dbe4f7568a2ba5010f250c959b23236224a919aa199c642d60e86829df3199987ba84a915af9929a32d)
(br 80
(k 6 9 0xfd3ac80891c0448be64e275d6b70f97e8fd549194f449bf516b90eb8c8f77491b80b342929cbf5a28c8296477314b174960244d012b49ea9aaaa5b171154e50548e275d495f2c7)
(br 150
(k 5 9 0x12590922f904bc65f208b7da4af9489191ef070f7a8c9642b911586a42b1063c1cb37e9d6d1)
(br 73
(k 7 11 0x3e466c64e90fdaa8cd8cae414e9292ac74c88ca56bb19a84a5c4360a8c9857321121424f91f2fb117055ca44246a5a5d7220ae95d844a0a9163c0480a12212bb7d95d3eca4c260ab11d61b4ab9393690190c8d153f48cbad7612a3cc05194158ed1)
(k 7 10 0x176e9176b918e2957609e892656b0118e5d8b34bac449d662d49d7583a93a3d12a2953a4f6389d5db4444a1a8c841a26bb749192124f5f2910cd84ac48cc85723a4910895d8412448963c044490163ac43a47ecad76538ea25c894890558ae69285)))))
(br 47
(br 93
(k 7 10 0x2325cbe499ba45ec243a5251d2934c8934944151949c2573211093b89520a4bae489499334257b0114a4a896a2d5d425123a484a249554c444066692880c8ca4c1612405097dac420c8b968eb1d65d26a5ba0c25a90ac5094ac8cee08391a562240486a127ebec5493a3ad5b1912a2a4ad348615ccb45894984c1526d1)
(k 7 11 0xd107d1f67349ae4464aa56901a39093f4e94066a1131988af42124bc064645cd14260a2f4b90ca2454240491be57a732025ca2df7271fa2e448adc8ca1222da2b380c6c5088c92aa912691125465523a5194ea856e44492be456c2445e0a22612e95e88ca4a84a4d724cd17025d12bd74c256222c931524eacda2eb))
(br 39
(br 136
(k 6 10 0x42486a4b2d08d18e9524497929253a612202895ac8c54863ccd120f945ccceb31d431914a7e9d6d1)
(br 91
(k 5 6 0xeb0b945ccc245723aca7509cd23172233338094222da2b3)
(k 7 12 0x25c3ae26772028a9d67307725c34a2c5097a7380acc42a022442cc634ba157211a77688b10eed114d5ec0512454b33e543350b990a028a8b9112912c4d1758b92c499c045c8d2d1599748c8bd748f93a522434e913284a56424245eba5621223ed3326b0944af602274911ee75b344053292b1d420835d98e759dda323232488e9232b9908b931d4231cb50975c97652d6b3b2860222cb531da2a5)))
(br 99
(k 7 10 0xa744424ca750be441e4288a322327d44ca77c853d24bd4460333119509624460224c56a4448cf239a85f32529248e4a8c92324c48d12bd80c2422680a245da34953b8b316711438254da3acf27d24526d1)
(br 89
(k 5 7 0xd18099c162509a29d33bac90a027e9018d85cc85112c5d697)
(br 59
(k 7 10 0x404f92a4b9112b5044ad4e71b19a5c96af72125c8d14456aeb1d2929098096a334b558884a2484ac4185323ae4a484fd3ae12935ca5c548975c962404b17d921404b14456a254f93ac80a24929722e4b1a4a5e121447eaae8922223646499b449bada2bb)
(k 6 9 0xcebb07d49a5c34475ac5061a283498b52ed4e24cad29c58a54425223ed095887da12bd808b588a252e6306d4b888c8c7d9a293ab8931f290c8def2b)))))))
(br 167
(br 136
(k 5 8 0xf725d153e48dacc19b018d92e335d61f48322577232667488d9d6a92859b19)
(br 80
(k 6 8 0x10182adc6696646459ba491c04e71b0cd5ca2c3e5075cbdc8c87d3b5723b490a3274a756e14e5c971abc659aeb)
(k 7 12 0x2d4bb2364b8d175acc5d92f23232809d2247018da0e20b1b41cb1245722456e1d321244b1123aa8cd8c8f94255527b05489231d7095891941642b9aba142c59a2ae20b2783a2c297070617ca0b579090752d22973dc41519aba0eeb5c875c6521194e92034317274a323a47cae6425891548ceb68d5d7693)))
(br 99
(k 7 10 0x12b012420e4a4a56029922219a9344602910ad29296a564284876a0e89122ad20e958892741c91a0f1180ac4a1889256462eca72c458a249596858a24958892d1fb4741d26d10913c90142859c04e624e52c059a3dcce495192327cbeeae3f4f90730125480ac448e02cda1868934f707368ac47bc9488a5493c060ea1)
(br 93
(k 6 9 0x34501127bf8f61d2d1484b1a1d247487eae6423a56224675a4da3571f25c87bae64258899112fd68cb4549a23a4f95687cc4cf726ee94051311)
(k 7 12 0x7ea2c8090145ad44b43a5433745844917115abac75875c455249ceb509211d7111eead222a140562cd0f64b4912d60e24250d5c2b5f23da0e41cf23e47b41d9b27459092c52146468a3293232a11a2346268c8d183cb5d61295490c14242cde7a4498c7724250a2c3e65b077b83b5634920e76a4a3ae32931215aa4a76cb52eb9)))))))))
(br 89
(br 90
(br 67
(br 80
(k 7 13 0x81a72d10d253d074f5732109ec0d4b191fe8193940cf254c44308fd4f4f3012425697ae90a93f9392a432a2c738d8b93a4a9878d13a51975a9c41428bf5a274a32294465df59232a498e75c4c5eba62214afd2f49ca968793925e3681a667d80a247598e7790f25eefac88da07591d271379217f881cdc7ec3c92cb622752664be1e1d452986361d602ed)
(br 104
(k 6 10 0x14b43d2d269c4a5a1e750d240eb25552526e8794c3fab6128d0c73ad125486910552e3e675d87f0ba7f8df5781a6c5d9d6213333ad0f88a9c96a1e31d0f3b887a243d9fe06a5)
(k 7 12 0x1ff1f052c7c38bb632a90991daa92961e0fd764a4769a52eb90ee12cff5eba42f5d2264a50d2975cc842961a8c8acc351257c7fcdd5a4bcef0bd2b6073743dd3110970ee1fe06a55c884af46391f5da069b14b2ecee43e06a51fe46d0f88a065ea5d122060da89639dcbd4cc0440d1217a1bcff81a2532264b910d8888fa1f29222fd8197a894b80e74b5ea254ec1)))
(br 61
(br 116
(k 6 9 0x222bb17703105a385c94aa19b85e943270a59b8a193c0ebe7f092b451181bfc9ba0e1424ecde061bc41e034b4de4eaf0994457a253372bb3b06f5093a52cf5a30f)
(k 7 11 0x101132c11fa26c44a7606d10a5a6c57a75a25c92743d420e2c7296af43cbb10f2034b579ad33211825087f8084cc04d15d8a1344ed24e284388d699a5c055f1320240606222a11430140cfe222a113650c042e4c13467b038f91140c50c061e1a26944503206a17f9e42f4b907157a66022649b20689608a583c9fe069b6891f2bc15f3d4e603272030f03fd7d598cc0d4305))
(br 55
(k 7 10 0xe9448e9459449092168d343a5a22250f0f244a2e0329222416027492f1038ca0305608638795d87545cbc948ba5687f1312743e222927515b2981ba45d9498194f0568a34829d222c772be422258204f639dc20a758391aaf808405fa753b54299)
(br 49
(k 7 11 0x41484ba54e4044262280ba52e890fe9087f8287f3c89b21e7320c9726a7f74a843f93603b6030f3bcbc4058f1321ae944a940ed8da5ceb0e94057abb4184065e971d663c4c8790f2ee4705119405095eba5129907722602112976085da9da2304538ff3fb462617a57c04d182884c05110ff3fb45d28d)
(k 7 11 0x3450144481ba48087725dd2bd08317a81ba52e1d280c3cee9914b26c34a75d21e4419161fe693fba54240511173213a43a512404d148486a96e94594447caf808819fcaf74ca54a18220c8b68cbc609a30520288875a4e772668da4f110ff0368ba51a0afa5a46730e25c90331caf809dc2f4af6084665eaf808ed50a2c278eb8f9de7fa0d3257)))))
(br 80
(br 135
(br 104
(k 5 7 0x496b2872c41db25ac8ed4cc8476c644dcb156892d653a564ff085acc167a2bc8b2763ae9)
(br 116
(k 7 11 0x49c7447526bd045a4d7a9902963b37a79128c86f0ea933fcaea94b79ea9c8d81e43cadec34d5662a1fe1e56f618e8b78c85e87966d16233313a5c86313d3f9ec10cc69327aa7ab27fa228766890aa225e226122c4996f4b0c24eac57b25)
(br 140
(k 7 13 0x1594c97a632dca53b42de662b4bd1f526538c2448612a5da1273d1de63d64ed318c752a1c40e6a3792553d33498931ec3ea1dda22449533acc043395e3f92e50ce644887a7bb4c61fca70feed52b345c888a1c6f2de6e4ddde08952a22872226f24c77ade6625c9d1bd1113ab712e77a4e4a79)
(k 7 11 0x13d4ac555df4f3b43187698d325c8ff3cc944ccf229cedaa866aa4438b15e92b474bd3a9e64b110ed90825d26992ba52a9c90bb67a20a90d5421d165e96e29e6676cf416e735389776ae656f926a242cd76a4a46d331592dce7250735c8b966bb4af83accc993cdec48e6676be44ca468d8cd1e64a335da779e8c7334ed097c9c43c6e7a88ccd1301))))
(br 130
(k 7 12 0xb70eb4ba4c750b775c643f9fa2ddd6f903fa34871ee8e3a4f919b392748911b4f378e925ef92be77a5f3920693883ae4de77d3d268b242116242554ba4dfa2c46f1164ba4dd60def9404b103ca5cfa9363a640b97c9d26f2de4e46d279082de7af97e90124ef94658e3bc4e63a93ba4139b59bcb79b8b7a7c65d6a7206909497e849d258ed1)
(br 145
(k 7 12 0x5e8bd33c6c929a219d7a4cc0c809a276abc17a9d304ce4bcef13a6693d27399114048c94acd57ccc5e99a404d13b4992f527398993b52e19aed57c84446060e95ec6c668ea1723db357b039285bba47912a589d2464e94059b5f0ef908909bdd2564ff0a6cd80d3418d9abd998b111146666cd769fc7f8556aeb6d7cff80901465de0f2669635f9293968921232ef1213abe43a8f24ac0532c7)
(br 140
(br 117
(k 7 10 0x3bc972251115f3fa944b99aed1120ef66a96be3a874a34899d31d3b5326f0fe2e52e779d257c9783f18c6777ced9a930753cadca48ed9b83fa94ed41ebe1d48912eed97866bb4a78f837939498ea44ccc498c13ac945ba9dde87)
(br 99
(k 6 10 0x12f1123ccdc97c4c439264ec9489a9c4c8993c90e4e89321d9b011578991b668632263ca6431a948719a9322646d0e274f246d57669be660decd19a9326449a1e4aef)
(br 63
(k 7 16 0x3b4e90de31b343b50e3b6422f5d31b0832e20b9406b28744ce910ecd839bc7699a748b2a1eb337b7818ca566bb44dd0e748bd3cbe69e2aecd2223794af90d1438870fd9aedaf85726e87182669bddf330ea5e868d650e2f44f66ed1748871bc9bc944990e0ce8737d3d9b03)
(k 7 11 0x224794e99c2f53a669cc24c3b48e87978cd3786f24c9921dde8b0deaf076a1e5e378793a4877789799b0119a335124ebbc66bb63633466d3c66c7c3c9d21bd9aef818e90f63783dbbd4e4cddacd579242f53a0b7a7932ef3b4e653c5292637a36345db2f066a965e8dbbd161e51b3b52e13b253449919aa525e1eeae66bb55f21))))
(br 150
(br 124
(k 6 9 0xed4be3e184a790d543b63e4ccf241d2b49097484c74c921998af17252c7d4e76cf41d4e63ac839fcc74383fd1c972432b0fe4b8e7074a8c72f421cbd9e9fc639d4f325)
(k 7 10 0xc73ac1a479225d67e8af7682abf672d12661523fd12a73b6aa2c52f1da56c4da22bc971a27f1152c475ac8439fcb1669e4998753c821d9a7f549ce4b110b93b52e57cfd116639254bbfc56bbc4b99aed23877a649eccced10ad1b283aabe4c9945cbf4378ea53bbc9298e4f458dbccd99bfc4cbb4e721))
(br 156
(k 7 11 0x2f53a6710e37a2c689038a8bd3362217a6699c8b2be024923a225f2eb1623e444c04de3bcb143b1c47e7a574d14465e574d189bf44751b379a24451d53c528a53796f331d266a7b251d2d128856c4c68ba4b1318e93351f22280c6c1f333aba07250e9779fb1d43819a5926cb199bfcb74457a7f)
(br 136
(k 6 8 0x31d1b4cc8da2649d03ac8796693317a569a27f7491c8195e3b68a15e45ba6667e9593348da662f606e93fd3cb48a9a29fa3f64e8185e9fe664cc6f21d8e89)
(k 7 10 0x44c44c797ec747f8af3addb1503cc0e5616e7f14e9e2b3036882f6ffb0ccceb8e9330de819fc2950e3796eeb8aba4818e99393d3a4791d6638e93f87f3c91c2dc3c9bdd61e56910f593a4ff4f928af09ecce26749fc5e96eeb089104de43b1e2af92063b46f8da4e4f5254d92724e8dcf51301))))))))
(br 130
(br 104
(k 7 10 0x42a248d18e1ecfe2068fac4de31d1a9b0fe819271fb1f24e909fb2f06956879589fd7610ab92b55e234b163a4c1e543878bb40d212bcc7a382faecc72be464990f1268b24224dfabb1274bd26c7242485fa1d61eaf1fa87c0cde99)
(br 132
(k 6 8 0x15e49a64e912e2bc95a5d26b911f56a321bc974645792a4c8934bc7d73212922ec1d72f28b0f5ea5dd2b1)
(br 76
(k 7 10 0x14f15f0110377a1e57b0480a423c877b1c60abcf6232c14045d8ef4bd8e7923e97a5c97471822c4c1a28af908c13a501878c12c44bc058f23081a1e676097652cbb43c63bbcf20715cc8486a425c92f43dd2b118e87c0487972c14ba4c63812655948bb3aae642242851d6909d2bb31d622bca2a42bb11b3e8ee20e7d4995d13d93dad5ec78091927a7eae50112a3291a1131d36c35826f)
(k 7 10 0xea4644bca52606f1955e931151c5269790ae43a448526b93888980877a24448892dc9394c342be4e2f4af94c04448af4a8950deb949d3d828b17a19a43d7b0144849abc94a5d0112b097498932dcdf4f42c85720e232c644bae4949f29510a51d7a25d0f3ad26896088912940512cd31c14b5c9d285379213a4a5a1e4a5d68949a5d62a7))))
(br 135
(br 60
(br 104
(k 5 5 0x92a344695a870ee378accecf69d0738089ec064640dfe99)
(k 7 11 0x29e9316e5c9331910a252b92652709232f9084a744c9254253abd74849a5d73210ad08724e4acd5488eaa4a289592b3423a8b28b094baf5d3111de889322f5031ff2119a4bc464a2225697b2584ac47c97226438972938c84a92f1140cbd29e90a5253e329392b042c458a4c952764a1168ca144389d5bc0d110a68c86744a4e662c49527450cee8c92944a4e1231d3301))
(br 70
(k 7 10 0x94d8438c94b0be4438cd1da9938c64638ad2c295335531112f07da7a4acd8cb04264929331960825e99d563242652cd44c049497a465250a54253ab73884996f5d496022f45764acd88ba42254a22d325691925aaba07255491920725a583b90ec71324056e294ad264a943901465292ea2e5e2752909d81c95d2d1)
(br 75
(br 88
(k 6 9 0xe9404265295c8bd74a02a717288855ccb0394a020cabd74c942a489888b922602ed2225e8a2a4abd7494528a8980892a02cd126919db1f446ab09)
(k 7 11 0x19a3a4425d3114057a8907ca96938c876c652588aa446c80c942257b09202ed438e90c20ba613ec8444c04749219d892cbd0e484e94be527149ae44648949849ae4429123ec669e2a49592b043b48cc065e3f58207d49ae43bcde76a4a809724f9085eab27fa248090aed1720e25cc864a184979c4c18ca0293438a724c485017f90149af5d299))
(br 104
(k 6 8 0x1d25890ea927640e525791954a944587554876c650a991324f501464af27a49687033784dccf0307174abcf69d)
(k 7 10 0x25288a43551f2265721dab926602265d33d15229499133255c84eac4998084cd0d3d495d277066aa44cb064a2122664355212fd1322a52627b0392ca572126a916295265d2652aa94a123e67a748cd0ed4259a5180a244e829602cd44857a4ca55c89d4c88723a9e9d2295dab714a49a22cd5482f512a71522525d3e912930634297a49a658319)))))
(br 140
(br 75
(k 7 13 0x31ccd2f501126568895eba43ad263ae22a903b65e12f9dbad9a710ff0117b2149881d4436bb4849db0124a84c850eb903b50eb93a4da25ee97598e24c639da47d26871096386f24ced75cbc49a1ae93882f50e6d10ec7808bd23e4365e7792c538a76387cc7c74abd766f03a93b2f17b4f7c8bd80957779d293097a9e875dbb64299080a4d9a17b1b3f83ea4ca7af48697a9990892a4d8ec1)
(br 70
(br 104
(k 6 9 0x97827cbe668b23e1b65e0db2f76aec3786d4394f74c0c3b666818afcce2609d2966f03749fc4ec872665ec713726e6faf841d1b37ba69e8f8931bcbb126274dec70a97693e5eeb)
(k 7 10 0x152870819d66554b342a4b78195ee91d65d98e25e57aec76b1d3224d0313b4e99aeb0bda3abdd271092b35d226675cbce915abb12532b3553110731fd9a25f33425762bc5785e95f330df5797aed330119a092cd3e85da1c24cde7789357b35362b22bd9a6554857a5b13207591f481a2532c1))
(br 76
(k 7 9 0x6f1a2852f41db2f68982404ef5ec6c8fa9e1beae182ef3c8c1438ef74c0c74903a7a3e24cbd1f2769265e07e3a4de851d29312691af4ed90aec97a421d35109d3b47f215d94f4bda20de8521a3ea4d82eb)
(k 7 12 0x6091b1fcef5ea2406107e712a86134466d7d0aaf5c82e87d344539a25e9ac38b350aaf60a4c3bcea43874aec74855c927566abc779fc20f333461a7692f66bad26a9071548bb5c8bb335123e85c8cd44945162e54e0ff012e42aaa8bace2a9768eb2be8b29eaf9fc074a14a997cec819532949abda2a50610931bd5e71748579ec3a4c238a4d9a2257a252af071579ec5792f1f87f2bcea94a4da29d))))
(br 145
(br 75
(k 7 12 0x3a4549d31108966c048695752d0312b492bd0792b04425d2548e918529405215c841cf32560a4c318ea1dea2c0e522074d4a6122be6f1579783491280a4357af98ddab11215c8c12e4b192890962b916301080c6d037fba612bd1627484960684ba424abd74896a14775cac42e4793ba0f013690121280ac58e404ed1d20655dd44f95cd3e4299)
(k 7 10 0x57a54a912af90275fe4f818fee918e15a1fd2abb3355274c44274e63f840cbd3fb3484aed122bc26d5ebb4cc041fdf2868335367d1f2712062bdf29592857a6c57a644d9763f883b355f3380b044e93339897a266d5d98ed1))
(k 6 10 0x76aa44a890a655a4847192be41522a4e20bb4c9c642ff92895445dab127a0ca99868888f27ca547192b044f5f20e29327a9917a4cc84b15387c86946dff21929dab9)))))))
(br 93
(br 90
(br 145
(br 71
(k 6 10 0x1010a294b445b8f6b124257d29415a32d058c94b7948e93ac442dc757484a56e3aba44dc15a21254cba6021d286a02929bcb71ed630312174881266022c44c9630113258ba4f62a56ebd)
(k 7 11 0x948e9318a9468ad0bd80aa2894c9fc1d3514a54a1292f4e2e92c4d14e9212c5030febd4ca0c5e95a444b10ef01449211d3515c818dd31f1327497258cbc2f602ff41a5c31a22819112c495b44e9406be485013a4b13f880ac41fba50516274a0a6f0d174962b78f82f5d2b148481b442c4995ec05fe9b))
(br 117
(k 6 9 0x12523e2e6071923e1031f848775c8979dc41af43b8c71f74d442961a2528f14d84c7dd2b1226589d31106f4191110f1f5391f2066f4e8872a64b6862c4e9819bd3615b2d4449bc0d1ed1)
(br 131
(k 6 9 0xed1dab9414810d28683fa6443a86975cc8447519549494653ad115182a321071f22626506bd90ba42de864188126c5ca5c41a94ee26a8926a7fa657b0111220caac4d523a63311)
(br 82
(k 6 10 0x81ca5621039ba244d843cdd12a988c351910d7b87747d2d3dc95a7aff90ae4225623fe4288ba4544fd4491b8f844ba6063ecee3a48929e13ce9979dc1bebea7c0ed301)
(k 7 10 0x3a47491b80a24b928eaf92d444de57d4f0e9405125ccbcc743087389012e5021ff25404e958a0c22622112e980892ba50158c0c12ead2261212f0d212895887bd442649ea052f215c823e062260ab1485d21365398c26e3e96884a3a96a6e066f276292fd227098f8fd4165a23e068707488943c7d4e213034e9eda34d)))))
(br 125
(br 94
(k 6 10 0x224ad24ac10b156c244495af922666a5e4bd5214583aa50229682a268f0cd99cbd8319084a249927444a9c849fa97979231633311294bf458c251e48c92ccdff01)
(br 150
(k 7 11 0x41c97a5221c97ca6a2b91524a95a21d72f90654551e4ce5eb11264ba0a435192e42c4de5b92b49dbd1e4a416e52cf52a5cbe489c665e18c990959292b5cbe5fec1162608b183882c8c82b045694958c543796e415276f4782d834a4cdab11572d9faa92b65ed1)
(br 73
(br 171
(k 7 10 0x2e5151732529a4cc348d173051154387110e56a05723350560c641e456a1c8cb344659b513885c99a9915a5cc1502464952e582f904e88718d62798a91582860c34304f31d1722c4b932c5672305712648aa1d058cb449c9338c860cce4a1ff399183ca6491c164f01)
(k 7 11 0x139609f32721280a0b2328a41cc199c647c982688c1212d14a9454ccfd5ccac54933545722e5024cd824147968c5484a02ff119548795c9051e4ff8088d3dc951274ce561fe2a203337f9e5821b50730493a1253e667ea0b2b212ff03f9e5524ec55a24251520284d543fcda3f87f999e436c156349))
(k 7 10 0x21c80a94a913a4753548d1554b4463a1249e02275a22528e945054252ab11055c88325e6386860c344396315689f21173949c1bcb71623354a639cc8e0244c18e662de727920218d82cd226878c887424f90793187921c954cc042e9ee26cf24ab041d48aa1d5221d3a10f1941532d11a248d27808a6ccc7f25e1248d2b2132f82ac69285))))
(br 130
(br 104
(k 7 11 0x1829b23e2e50944a2a21442a0d82a705ca146d378429bc8f919232dd2a09a891238f9b53622497a0c97a0e950908feb996a3a6510637a3a6d49ac484a4211f0309293103479e62a23e9b04bcfa6d37a4c2925b0415b9b6ae63a3e4683ab405f428fab922aad498c14d85f14e4db043e93655cbf234c820e8520526b9097a46851b526b124648d07498e95ba5506af)
(br 132
(k 7 10 0xad75c64569d6e92322464bcac24df31f5cc8490a263e63e26e97bae3214f1f28a8994512f2195a32af5c897a3e47d2e4bd1fb8d149ca864566e9192e7f0af9b851626bd232af97badd28112e5697212e4bd1f91d142257a45523569fc2b66e97badd2b1)
(br 139
(k 6 10 0x57c3447d73211d626ca760c6429d124a95a15e810af4c9bd72f909526d1f2344e94e5ea3e57a0d021f250d82af3787c9834320d6f01)
(k 7 11 0x27502e915f01202c1095919f22530d6087f3ad510834b9d6b174841e4e9312757d64378fe63c8e0212781ba48fbe474d441be467586f0de7525297a4f5174ac44192a1fa655cb04378419126f4297a0df274992357c06d69911215aaf47d023ac2b55e50d2e2f506817489917a898091f15e42c04428f925cb5a0d5e815c84be866310a578992248091229a16866f0b7429324bd1f44a0d82a7))))
(br 140
(br 75
(k 7 11 0x30431ae45e85c98d5e9907140418cbd90ab53260876a9572791f21214cab495ae52649509264ed4191f0b9b49f260d3e06870579c53229c99126eb3b47c9332108557c057228b4f4944c8852654ef960b342b48f9b8eb26f03485322744e95aeb8489917a81a764a23e9798d4ee9)
(br 70
(k 7 11 0x24c2b5f2768a5809bc495f280a3c22526344b6be44ec0456bad1f2f2b21a29d112a922268ab4e641c68bb44c9da2abe41dee6eb4194753e068715245d826881fe0e75b45da145294e25691333183157c8772248f29c4c982af08999a9603130e22f54e29ca546c52927458088195e714c8328faaf23e1f27157a6d82cd)
(br 64
(k 7 9 0x4ec7c4eabcbd2224997a22e3da749357c4c4e9092663e2f499274be479e48194f6093b40e2a274bd11199bb60e1129d11e97a9eed7c84cc7c4ecbc8f75a1c8ea1a4c92f2bca72654a47caf4e82bd4599c1d7ae9)
(br 141
(k 5 6 0x29c76aa4809a29d0ed8390360a6488866a249980982a5)
(k 7 10 0x57c4ecbc9915ea511e579ec3a55e931723453a54901304511d260ca54a09e81c8c13e42f93ad326f14a0ea52ba552b714e3053617aa7448a742475b443abb5521267112641d0ed14e8335f2275d66f2026898293081b453b231f2839d6ed4c8fc4d94e4c82f5d30317af90938ea1aeb26675bb5523b4f925e669d35112f4488ea1b3374c447699b0114e4cb054a55)))))
(br 145
(br 70
(k 7 10 0x7122457952952924abe43b55a1ee89ab484a555311132869033e41f49557cad072527ca6e4ac109b9c84ad3d0706f66a6d8206f52ccc99c25120ac936634aabd33011296092925e89c253a4e5091ef29568ff4cc418833b92547bad521068540d32d1)
(br 76
(k 6 9 0x109172cd1d65e8c62070d494dae91258486323a929b492af5d2b1172c1084ba42fab69229e630c72b5cc841b5621f34f908b132890a0c499f4f301)
(k 7 11 0x2525ec044a4de49ba41c5d2608c1405295c8818f32909d185d215b450f22b6be579be527158c94808811d4bd2b5d2334ad5c8ad2e47fc942925118ebea68373ad7ae90f6334a23184490a655ec05630913d4a84050997925406be63588cd2c457c0572ed)))
(k 6 7 0x19aa744be41e438c864a255dab10a74a8a72661a1c47ca564ac110d1eea7948a73b492b05f214a63264418c62b52654c937fc9642b9))))))
(br 77
(br 90
(br 129
(br 96
(k 6 10 0x44492ca421e96244790ca999ec0431836a648d1427b478f7414a122cde4053d59ca14ed0e8902dc7b23cb244ce48894a5bca61a16d9aa4abd2529c92352e930d05d489123ccf602b1)
(br 104
(k 7 11 0x24a6f15e7fa0c96a7294929ac90521c36ac613370a61d51e1bd622c56e3fc7313a58a3e7f93c829ee4253958abcf7231593fd114785b439054e51d26f0904d379df592128ebfe9a46c399ec508ea8f91a241bdd227a479e44963ee93d9591bd114381d6468f15e7b21c8ea5291a6e969bd62eb03791eb1319198b84922c5bc7c448b738a3c3d9fe5206d58924a922294a3a96a250ea5)
(k 7 10 0x1251054a5d63aceae90eb9e90e82891a749cc142f4ea4493b1974a847b85ec8dd31110925c848bd88c8e4a15e2963f298690d4952916f0508f3d837415295bc8dd2b126a88843a2491212a5ac52e528e915eb11d423c9aa7a7b588aaa3c8f9ecb774af64701)))
(br 145
(br 87
(k 6 11 0x24ea59ec9e4bc0431e029920aa10264c701359eec10f63dd3a1ccead11214a61a509294e509264ef2124898e0216e831eda2b1)
(k 7 11 0x911d321133011d67b9ded12c449494c35821ef5f112ef68cb42034b4158e3049eb44e92c5d71f0eb3dc97589013a440562749cc972a4ea404e915d92bde5311074a241cebeb1318f72c43453ae93a9323a5014640fb01af9df391df2182a844e60212f017484bba44cc06421272a497749d44060a7b888bbd0174a247791eb1318c71013a64e3a5ee8f18e75c7cf628475ba56ebd))
(br 57
(k 7 12 0x244b10a5a0b1f6395ed13a48f9fe7787f1da88a3e4e638e923e2c50596b469a89242829d2404ff58a5c8894b416024cd2774c1c2ddd23a5224148ca0ae950a221ece96891f58bac16e6b9e87b264a717b019087b1bca72723bcde8912146d275e92757a3f01829251ff0d17a8bc0562c1)
(br 65
(k 7 11 0xaf0b13a636a515ec11173bd62eb1a241ca5588c145868bbdd67b9292843db44c11098ba3a45e52b157d2c52a0e2c507162c1578a5252a5b05ee18221da2a723e3a519445de8915e5763e4751177ac5d64f0e95e9118391b3dd4a3bdd6a9112222751a54248884c04e958919162692258297)
(br 153
(k 7 10 0xa1162eb162c10c15e85ea3c60bbc589a260abc874b212748873bcff68896b448ca6f1126e809dea15282863290a034b839191a337142589a34b7593c485013a542888a51627b9f6c13acc7270e95e9194460e3bc388d27f528ef2f5d6a9)
(k 7 10 0x2a47fa2c4460e13d82f703fe964f3db1c37bac588a13a43a57ab13d8de971822f51e1be36445011133949d8e5784891250b1c74c9c4b5058f9fe2033d2c4e977c6d2e435194944bbbc3467a8296337758f73ac2c55e638b175ce47b9d6a91223a4ea3a51247caf58a5e8663))))))
(br 96
(br 130
(k 7 13 0xef2bc578795bca447d4e1bd5ef90ef4a54e8909a2f4937ca844c84d20c953bcb729c4cabe7224c3692a6f2bca715e81ade530d1265b89957841926850ca991d68953c6453849a9d8e17a7317a50c8c3f98e9393863c7e362651948d1721a5e99b2124649c9d5f011264191b40d6e27b292644ca544349594a32832855ed1)
(br 125
(k 6 9 0x13b4a4bd17a4494e0dea93348ca5a50bbcff330b1498792c51e25c6512679284ff2714a53b1c31d1d1272527611e6349c34a19c84ad1e932f652f7)
(br 140
(k 7 9 0x4cc0cc7498549fc23c6f81a4e7a791123ac3fccdf231c9780850ccc8377893226068714e2147f24d4a29d2e27aa52f49350c84286027594f818eb40e3e404eb3f8832348bc0503578285d6999fc54a244c8bd4ba9ddecd)
(k 7 10 0x21cf713380b3488a028903bcc644cf50d538a7206b192839c845e94b3d3343c99a9310e9e99a8950cb42525eac64a3e494c343349557c948195ea5857ccc57c959b011014a56ed1469253441f4cd4998c335213e4fabd1f23be4280a654323))))
(br 91
(br 80
(k 6 8 0x3a9e449be41a3233aba48290146636233151d3230ff99be6061d28f232ef75a7448d3a1033ebe4d1829d20e94e9bced34562af)
(k 7 11 0xf909293394a459b010f24944ce07014e83be529d1d522e934422c4cce29d17a4eabdd2295a31905ebe52268bec3a4d1404e68d87ca042467cc7e12910e984ac4d1818489628f12374bbdd61094993a2b440cde9d7ca047c9d22b4e984a44d10759bdd208336ba6121066d68ac55f05))
(br 94
(br 80
(k 7 13 0x20a66c6466a0b01246f91ee8c9057c905336024152374dac8c9d27c9221c480a324d1239291665668819068b264d2126f721c8cb34fb55202fd1d2759217c8f931ceb8b87ca449710144b34fa1f280b1d331f1236688299a8925e028884cc8dd2ef1d23a51240c7d93390b1c91a6e4dd2392bddf21d3253ed2eff0e98198e1ff237b8c78b932464f97d9051f2f73a5168f)
(k 7 10 0xa93e5012c42727ca37011de3f88157ba60a0f966a2240aa4408e954abe328303dd5a917ca0212599be4579d70548dd28d0634654e46474c44334c701448e91d3191d244c45522b501488a70318f70132893a5691ba60b0912780bed6297))
(k 7 10 0x27294a131f1db2d202fb21248c4cc861a24e03050974dd23928ef2664248d694cc5292e99ce43f9339ca2602a10a9202b14b8a9266322b42b47c9c4de992c60a18c58a5c74a0231c1c4c9623f82026f39c5ced909ed42af11f8293225c96a228f2467dbfc4bc7df23ad230eb39a35a22467c9325295c8aa1c7c90e9d5088cbe4839d63ddf20ea9991a855ec7)))))
(br 73
(br 99
(br 80
(k 7 11 0x3e67a80a3333232d10f99ea3280a644e47343d2a3e5394660aa71059c844c3c41e4b238893d4e444a1ccd8087bc1c488ab3d24a7f93d4cc83c94f32311e97a3f0543df21827787d7ca1c4ba66779e429c9977b3632bd10748e66928cd14ebd888992944c92399a244cc1e0220e8fbac7793323415a2b1)
(k 7 10 0x2030f464d10c111301878f93063209ec044cb451937b060aa70954c98220e956883e92ac146abc809da848899683cc9442484d0d123cc061e0cb011498ea548ea1a80a9d090969bcf68389536a3a84b460ab1))
(br 91
(br 80
(k 7 10 0x74b460a7d8a7ba501344fb91c9c8e9221e511464e98a89e9d2bd4144ae66877c92b60c3c3a62a1fe87a1df24ad3d4658210ef94643a57b232028c9d260c3e4a48c4554982a4482b05a30321e48d0f92a0e0f33b21d058c854c65deeb)
(br 130
(k 6 10 0x3e52260c3ceb109409726884a5d2525f245529526128d48ab43a487c04f29d21e819d6b11d641880a04913051614948ab519849a2af)
(br 125
(k 5 8 0x1dd331822e4d11a3071fe5ebe4c199a2c4662a2a441a1c80af5f224a9eca5010b954c65830f)
(k 7 13 0x122e94240c295549822b5d3290f2668a974af421294aa606d11d6344c1a581b491ccddf0317aaf152eb748a93059a099c55df031823a55210240d827d5eabd07190e9548a93b8911d294ac4a9328b92a481b063215260a5484a323e4c180b349d97a13a5799a71204914569a15a9194ba51a0eb8489ebacfae94047492a277194f5d64951960aa4808eb5cac4f30f))))
(br 87
(br 130
(br 104
(k 5 9 0x7312f55cbf231071508b4ad5990a929690707132215720da992e52a2154b40d06c1)
(br 96
(k 4 5 0x2327120e53932950950d6974c875c654eb9)
(k 7 12 0x910c240923094643e9230112b41ceb40962e9038c644bab53240562cd101839017c9d6232949c4912c52e0cab125a2b6523e65622b43909c4909f2759844ad2e810913a5194b881184917c9d76b538f9232eb0eb31c1ca708b8386322d2b7c86322dd66f13248873308993184adfa730ca5398d02264852048ca524bd0750e427145a5e9e1c475c643891548871252914bab44be9a454b19c99612b9)))
(br 140
(k 7 10 0x909a21d6853598c68aa40c66140cba8106340838a032f3582e98c9990a5c242975c8a91329735809a7d29d029774af45c92b2f49597b4f3e897a5d4e688838eb9798c204fabd40c5497a4ca5cd6c117a2f438a5d7215b111f24b9c5520aa779c53229c428ea4cae427b2f3197a4c9f4538fa45c044cd4f41c0d82cd)
(k 7 11 0x3e59a711221f27166ab41231f4f52b41df223e65122ad9495750c458c72590ae42f4ca3044c8cabd3e8993355a41c5e884c855b551332d1d694a0242642655c8f9334494fa4aa0ec146c8c17c6b5c81f8ba3dae4c13e8e925284aaa4865ab91821f4bd74a3656264e93349492996a42b92355a2c41f52e4f5d6e91095489774b344a606494a7a4b212570917b011011c517294bae4cb0f)))
(br 96
(k 7 11 0xf71299284bcf6030f1271130f7d82eae443df67ea252f2d24e4b9d611280b34f77d89533443867669544059a9787a844b819d9afb07dcf4ba264712259a97879d7190485fa4a9cc9eaa64e6566f2029793894cf43465f2b0df0d7b9d624294cad3d2529ec061f05)
(br 94
(k 7 10 0x405130f3ac7c844c3ceb509cc3e4fb7b874a3289212f9879d6a9119425128090f7c887ba51a3fc4566b0f50a2c5491258921508f9284b123f215c909404ff3bdf64bc749f31f3be0a8c8b94047c972f71014495212b90a05725d2328893d4a6024451950b3447e7a48525a188cc265ee90ba2e65621294ae494a9b013295a1cc6744ac61e97)
(k 7 14 0x24294a5c80bec4a44bc255a48542226030f08994a1280c141f650d3d5260b153e47c9130f48889142f954844bdc879947ba1f050f62a5f2a13990f3bdd619a891fe87be4879ec7b8c63e4a543875bbd0f82a851612752e532f1330f1521f32f15fa1bdcc72d132484ba1d6879c52918c9966c648784d4a463ab91f43ed60cd489632912d77c854b1170fa1c152eb9))))))
(br 117
(br 91
(br 57
(k 7 12 0x23cad12581a7446481ba53b0515256a345691114f1954919609622f51113a53a444f51147ac5d2b522248df29091113b2177a0e53c5664a8ec3c4bd3b0524e9ca221de4ab5748793a52f25eef09ed4d4f52cf24cdd297c5c8790f3be963be6697a1c97c1632a1)
(k 7 9 0xa123c929d30f3bc49d6a4dd5e878a177c8c27632928912541bdd29d828ad4642b55e4eba51a4643f8e94ec95421d2a12322bdd29d1d250ac56b03056952798789d2b60a232a9222e95a9111194455229d82445d2b59989e929495d30f15a3a53b050e94ead6068b))
(br 87
(br 65
(k 7 11 0x81c25390c6a51293094e3a874c0d3a7b142207094eac4154911f9054648f11947984509d4c620a50c5c8298d62162970d658a4476a84f6b91a220e8d309191a2a53f8a9164853a8b55892543452cf42364a4a61a6541c528ead114e82c64de4143aa846516a53c64284ea24aa17bb44f6c10975c84e975052d5d2bd)
(k 7 11 0xb50d189889a32b934686344b90b989c6505839bc3b475a187690f25ceab54789711a4bc6460973058398c878ad2d4a19b92e3a45c962a120a74962b525e864f460c6442522415214cab49ea32a110982962b90f72c542d191868ad4465825cc143456ae91095c94268ac60624460a344666e96a72919197688ca0a9ece44c9a32360a84444e9346ba284b1232c121248b46969cad6267b))
(br 99
(k 7 11 0x3bd5a970ad2c52e25c96a228f5ad0c10948532ad10956ac52f23068c451a5896a25eaf963231626f508225327691f84ab484942b51098fac52e41488a3e5ead4af9de8ca854e7304bda24c92ead8c884ab60a57ca70de89139689137ccdc7cc142244ea1d5a53c6542445133448993aa11a225e2250a3c226a18c9a288bbd6a8b)
(br 65
(k 7 10 0x10d28443c96bbe221bc96bbd42b50f624296c3c909a3190df054284f62e6f46542b92529ca22494d1878b94360a47d111de5291d434cd4ca163219c8894a871058b8cd779bd42c123e11d4f52944ba61e4a450c4482ba5debd)
(k 7 12 0x2d4970fe21eb92f52f5320a25ab94bbbc42942609112856a1d30f5ea2c19a60bbe0a1decd13d3fa3e4b53977b054249d1f5a82e48f3da84b516aef45c4c25a855c9822e477af52e09996a0a8c8cd3dae48f8d141519445de4391937b0421f2140877cb622bd508ef08726c7c5890f111622c4e93d91f43a847790f74af56a73)))))
(br 69
(br 129
(k 7 10 0xc63794a7f12e3345ca3305609d44b9825e8c15a841582b52ba3c1d2b50e966a84fe2d4973a9ec122e95690521ead2a62a2a487a0aad7c8e93444451526e9eca5d30f1d25ca0268c654a2e44ae0a950ef41a1e60aa4ea3e448ba48d20214a9174ad53ab7)
(br 91
(k 6 11 0x56cb4bd1295c856a45f246529609a220e7c90768982a91a2a53489542883aa4b93e5013057b331828c901252d15287c9831934479548d14a8f91dec13444ec75549a4288ea8518254af66683)
(k 7 9 0xcd3d8814050a1f26510e3d94b1950ae43fca55087b42b0446482c250221280cd42328984a065e10f0921280cd61e0cd44c248999a87be5febd07944c9552834b041a47752b456a0913bbe444ceed1569010b52b4c68f0ad7ca02ff5e90511d45672d10893c90e41c52bbd9b1911960913010ad224f213aad43be542c7)))
(k 7 12 0x12e44a3225c8ba0a8921f194289750ae432a322030f449012033d25a82a1e80a2425acd87c650a1bc8ca9542c11de7f84a6027ccf44b90e66c661ebd053962910952867a68a32465dec11827caa4538d1548f95099c2c62e3e4a53b9fe1eb7))))))))
(br 93
(br 127
(br 126
(br 95
(k 6 8 0x44c3e52a4353144b0424d1226681a2481a5d6a11343c7c236730324d3ad12064c4c1182935193114481ad49088705f9998e627ccb54ab9)
(k 7 12 0x44b043dc511666198982908ed4863626606b9088c3447c899ee4ce6f1144cc55252c96831902972663f21089529131a50e07ba68c689133a89332fa1e3e0d2a523e812268fa2677315c813a7b8989d29c9b25e971f059ccd0e7b88729e271123e89c0da2b518201036584a5cb595c842054e2056a102b589cc5722628925447e124c512b511f2cd034b889a154eb904850a49d26568fa264ad1f81a65a305))
(br 91
(br 90
(k 7 11 0x84ab447884c35014dac45891186881bc51156aa49089b8f84c66f338884f51ea926e06d11253994623c9d2226d111479164d88b41c1c4ac4d98e3e2830d88a96664ad2547e062065ea3c404fa0ae690fcbd41a6e46e9)
(br 120
(br 129
(k 5 7 0x1231d245d095689b07b26e469568c7c4aa7a4d8a96883e5233ccf55b25)
(k 7 13 0x951cca309a40490a5454b44d28309520cc652e2e24a9520e0c67992a6ead0838394ae9888a9202295d268a6c4d946951363e52a345523a54a833489509d4794e34536475114acfc47e0268c5cb616c8313141d2a569b44a9a2c149ccc41d174a95a0a93063a8accd26fb152528a94793641c18d26fb05296cfe1a506499852a24d5a0f236a5425526a913649ab5a323))
(k 7 9 0x9530be50109da2e5ec04fac118256952d11013ca120f301255822c4919e5d2162931362b4b149c8c6089b2556222a919e55b0368c1483a2a5e962254938093348c99c5452e5b177c84a9154997b251339cc344cd265ec058226c8aaa44ce3a55e468aa4da2fb)))
(br 84
(br 90
(br 136
(k 6 9 0x227071363dea30d0ea23c20d0f0721a5ea6ce2e90e22ce6e46b4407198a1d66ad083a56e943417ae92c66644def3196856ba44cea30d0de2585192c6399cc66e89)
(k 7 14 0x17cb30891a50e10f0d74cb45280fd0753989135988b9328326e4608941d318bccc51cac27a568dacc788b38490925a2f9a6635314186ced0e34492bc42e64648e5f0910943512e931c7c4368225a91a830d74874d047486f23d6323848e9474479672578c0c56d620899893191c25d2bd))
(br 120
(br 73
(k 7 12 0x83c4cf70ed83a2248c1d6470784891c1c59c767a1a4599831d20f099282af2383bec8b98a5429b093ec37a2e622268aa3afb9ea2489a222648b16645cce3a4c4b3928b30ba8941e12e90c64943fcf5153284bcf7989c44550f4910e7bc94449331337ab451cd298843a77318a899cbca282fd2667078488f4bc8991244d3191d5e3ad1)
(br 45
(k 6 9 0x9b29644e5a29e7a891f623e8d538296262960f2d76a5421e3e81859a6c893791353ba423a2e93b3344e3e8191f4951ad1)
(k 7 11 0x1471711a631154c4f95388d68a1c44d23a28890b33e50ead3a6663a5133f9bc162959286f11296935d212b44ebe9ba34449661f9bd5b110ca41a267b85467a22e9298ccc9e8b3a4a62a34a847d0f331fda26908ea64899e84c8df2d28b0956848d332d29b0974889c75a215a9915a4ea7af906f4c895344ad43acc46b064b03)))
(k 7 12 0x28ca8a54ad12a51acc28e62890824b4848de892b662f910d4a912c1098cce1a47c4991f3384b444358248c86ccca38491568886cc48ab4498be6ae0b68713298b048a87f16ca38bbe65a21a969d447515a0a5a870798ea1ac127221e62139328f3578e865266798ab4492887266268abe4a48fe43446d266651c25262346515b0924a1125b2273398be57afb)))
(br 154
(br 90
(k 7 12 0x9893d4de4a2747f89c8474cb422691b4459a262947d91c06720a399c043894618d2e4cc85725348092e7b14a6315aa6878c6d1398a0e87265d31f1a20fad1404ad4492d10e319f421d12ad74c4413325789721630912d44c45d3030895883ea128911348caa19612998089b246404c618d4e40536892428086584a65d2bd)
(br 120
(k 7 12 0x51c04d119a5194e8903e8b284c0536206f93893345c99a2f1f40d124e49368a7445d498091f24c919338f91f8bc051223f010fa539c42066fa791199a25d2a512645ced9d8a574909126fb45d12b12a23a44692e41c95019d9250f791c04d12a2e98f8d120e1c4838fba49990791a768fc942763f014989e8e3250cd92ba60699)
(br 95
(k 7 11 0x40d0e4b4638da8749ac44387c8615cc847c9b526ad1f2589093e5269d0b99685c9d28728a9424da2528d1404a51a280a25821949d1b4919131722e405da68ced629b11251880a14892567d92599a0655676815c844902a306d40836a046174855185729356844be4c1266a0ba4309032892196ae54a63076a8d5a3ed123ec9d0c247c9dc5d3a89808226670160884a75a28d)
(br 125
(k 6 10 0x28232ae421cb18aa268bc0458b452d0ad24a89a65f25893325a28cb1329fc4399a5198d720b951963150ca46c4e0209d8ea2a8722a474ca4cac5a293089a128913684ac602bd)
(k 7 12 0x15a4cbe4c1084a253a3e48ba254a44cf74c8c113642a65470120284b447c9215c9212b488af4b123a8da0699748c11d266946b934476a126894476a120e2ad235a34d0b12e64a10258ae5da2c52168cec809d215a32ac612bd12156851be5215c9255049ec8484a0f517491d107a8a77216890780a664697)))))
(br 77
(br 168
(br 145
(k 7 11 0x294b52f4808a34e8ed27476a55f2811f62f6d68385a9c5d20dea52d5e21bc37a2ea52d45aaf6028908d2053a1a56ad103ec94468a33ec04d134846c05f22027d3ecd11bd12c1068a124b5d2571bcea4246f8b8498de89254e93460a4945aba57ab1093788c70ae7f28d061fc58a0a6d37860a02a3468e91d24850580af56a99)
(br 129
(k 6 9 0xc13a414a71748968dae95890d609551d341235a2bf1a21131f74c149e91d6891f748972cc4cb064af1)
(k 7 11 0x146c12c441d662041a4fac151afc22562495d268ad445e5a27a4aacc31a8e3e254e98889523c92c1d26f11a2608f1132c12a6b1968f94057a4ad26fb21a3063a14ae9166d114a43512598dab10d111f45d1b0134896c351d44512c15f898a5b1711296c7498867609f221e0e9e8a541dd31f1d3117886d2cc88a9434b443a4da21ae952ac4809d2990bd4b62e8e9014f4e98f8e988a256b33)))
(br 182
(br 145
(br 124
(k 5 10 0x225010de5295a4a9d271040546ed9da068130460af478a0299)
(br 128
(k 6 9 0x13920a93272bd10755d26525315045a9624cce63e4f57a491323a4b12663e3a4b15ec941463fa64b59f87f59844a34a5204b12662e1da3ea94bd2645ead4c73b)
(k 7 11 0x105819262b57ab114a4c8bd2d6624089920a6f21a8286f5ead562e911592882a4a6f98b044a9d23492640c8b93d4ccb6ce41c45d05379331f27b0324858ad44b67a999d89327a813a48bac4589da3b4b149a664af124a8a9154250542886a343c83aa3d6a82ac6061d5254142d8da8f21a82d5d26d1)))
(br 129
(k 7 11 0x24a8285ad04e288ba449499c3496ba4a0c257e1d3098292524ae95aac428299afd058688a962bf92b049b8b3306664744bc956a2372b82b442b4d14f6563a53d3e63e2042b4f240cf4599f29d12a74ac64af1)
(br 153
(k 7 12 0x17ab122ad11462f562c11015049da95d22cda214a36d4cb345c1e6227508759ced62494125668725a4b62263045a3602555414b47986ced82bf0bd5890d495d23a458af60268ad43c8d2449327489921c439333d3a63e2b458c94e9888871578ea22491d325498bf1d31f297174b474c9458a7a2c692406b31524a74c4676f1)
(k 7 13 0x14b10918236b460a1c5252548f41de29310923ef183acc589828891f445e2a31a222af13065a425015e883cad26fb1314b4c63a5010e95acc676304294b12d4bd98a5a414f12d52d43a0c7d86d78a0a404d117ae95a98ea63c50905aba56260898cede220a5fcee02692028512e5fc45463c5011e2829bc3045eba65a0d287788b512a80a260a9706f8292d4390513d789d28096a87a98879dafd671b))))
(br 145
(br 55
(k 6 11 0x242ad1093e513310a5d25094e63e0933981931abb444c962485065253138ba45f8c14c5ee17a9d748992f563252625ee72495264e53d485253e57b01)
(k 7 11 0x1d2609e22ce0e7f0da3f9252da3c2c5da3c49ec85014c88d415a267040bb444ad4d14b838ba42d5d3210895a89ec9532f11f25a8b54cc0498a4a80b04d13398c68a12345d21a258afd053c468a36921014c9a30541e761da5aac4928f174a665a1325887d60c94e93460657))
(br 129
(k 6 10 0x111075788f145509415a22fc9ebc5f31f0f98fba4588e90e94253ad13045998236ac57e12eb112e59b456a3a51f276f74f5e325)
(k 7 11 0x90a4a3c60e9327e90892c860eb30ed1827d26692224c1538974fc574a92d4464aa30938a93d4c4d18ea4afb0932f62a8e892a0252ba424d3ad10ce3a54a45d1259ac44451d449a2454b19288d80b057e23ad13a45ec24ae8895ec040f2b36891224b2d74c456a49422662929d32d27a909d2598b34393d14ae931c7c9292574c44689213a4e2222674a890c7e02263213a474accc192a4de333)))))
(br 70
(br 168
(k 7 13 0x18e13251098fc0422b2380be43e92a404950d27d51828e4a693e566c12120cd19a7181bc45ea070992828e07098691f0ca83c8e0299212888fb4544b62e3dd058fbc48bbe44997b0998852d1f51b061a1e22cd7e1396697f1f2f62e88ccc20a4c93c419471716a6319a97a0ab38f8b34986f2d497acd7b2380a2486859c94d221a8547c82c0d3214eb510345d7e43a7612d1)
(br 104
(k 5 7 0x89a771f23e22663050ad918bf1d63f092262cd7e2132b82c445f9ee292f18989d818952fe1325)
(br 128
(k 6 8 0x45c3e48b9f65aa26631311f7896a47c66c5c7dc551144859c7c93444c15fccc5f87b448a4c545fce54a4e4bd5a8999bcbf41d6723)
(k 7 11 0x47d2522225b1156941222818d24ea064a2547b9daad1135f86f4264644df68998be4424a74484b6232b25b1320a89c7c8985311353a263f49568932548a88496a53c163e14f2d47c5994a6f24e26899889511f40df2ad12a2271140d5a790e2254ad81a664af103ed46899891f23e8a9f4378bf8f8a38aace4ac1))))
(br 125
(k 4 6 0x91ac4a3132224b9255632d02564a91cfd6293)
(k 7 13 0x1471f09909631a8e3e88cdc609f24f5215c90774cb488a3eac9012259a20e599f31f9e8529131174bc447dd23a42563ed1828528b33e52b1f09558c95e3030834c8b93a49919af90e94ccb4749f33d040a8d724245ca4c6f589942f6124ca242c567074b824d66950f94a91274a94a49d244ac41c60e44a65e212e52ba451ae45ca64414bdba63e3a65a404e95ea256b23))))))))
(br 91
(br 125
(br 151
(br 94
(k 4 7 0x48c5a8f9999c63246475c255aa9038c6552c1)
(k 7 13 0xeb848b118e4f4310e4aa8c4e875c252b23091a62514a8e21d6718c901589194347518d822127eaa4a3688f90a986a0ad123618d0591c043447129c98a0d52294a760c66ae8515a0e30711938be4519232dbc5525890d14b1920e1c4ee956088cd0d3320b2325251b05a32d0c1758da196a655e5623a84b449d304255564190d32aa41a3331a357418a94e52932ac4be93))
(br 167
(k 7 12 0x4ac8c8c9621364ac8d8214715147236888ca0323aba14569310e24abe44abc55226ca3255824a4ad252955885492b1d4a51748c8ba142a4958ea5228e2e919a5a32d0588f32748cee21a9518258d265610ea91078ea5291ac42c4f2c13fa4c48c9ec1e327c84dc658230602bd)
(br 175
(br 63
(k 6 8 0x11d4551922a9ba4e2a45196277256474903cac64e2a4c112a56ac6469309556894a12ad7888aab5a24f44762ad11a2952b552404d114aad24a94a1214a5b8ea556303)
(k 7 10 0x8310691d241b64e918b11094a86da4b4482b065693038be42f90f19548cd1532360af4414cd6093a3343cbc44560ad15688ea54569a24acf55230447582202c115a519196ceb1a280ad563032028c92b49c8299a58c8e9215a8caa4465054db057a2947c9a2548ad34452c04f33d1a3050a524a91ab5e2464a560b344255a6889d80ac6066f))
(k 7 11 0x254498a92949581c9c42cdd530ad252958192941527472c6a98a9202a52527ca56071724615a415a28cc8e06455231622b458b464648e0b039b87c8cd21280a52b1918c13460b0393868c144659abd2024660a3e51966c0e2e41c772147c982bd07cd1e4ea98f94a4a3c1656931825e8c1949f23e60b03058bac54b0482a7af981c5ede8f))))
(br 129
(br 90
(k 7 11 0x82ab49e91e56aa4949239e9520f3054d9230873e9064dcfd46d10a541868a0238cfd1f0de834d854c3483b450147ac44193f3e929529161f53a1053ea473f08391c7d3615b5f20f4707ba3c141f41e44e9c633455667e2c5d7291013c828a5279569011c4b14e858d34bd54c8d1ee9)
(br 120
(br 104
(k 6 8 0x10528c23f1d60a0e26caf91a5423e958ea0e23e57a549ea3e46a925247e0a1093da54932da3a68a4a6128f26e46ad)
(k 7 13 0x27451871274a566c641298ba4a9b6694606f4d9e5623354a23c45d234796ca34ec043a8da48d5227f2921237937234e88b52ba40f948e4a771827ccf47ca1274c1cc24dc8bc1d16952324ce4a3e63e4248fd7c8e465171629e99b2525282a2f1f2d83f91f1722e29a5b849ec8ba966e1d2a50cd8fbe4de23c5899a9e8cd8c88f425d26111e4d9be46ad))
(k 7 14 0x12504aca3094aaa40a33eca61a28e4ac122e136cd28d83012128f91f51b442a5a21827d5184dc8d9a3a426d9a51b043f4a306f1c59a43ccd176088174a943450e194d1518a51f291af5d2a941c644255a2b43ad5a4ed044652747e821233ad159bab49520e1281748ad45d0908384ba5621170d2558211a9b28c4991e4d906b111e2569ba468f3c91aad13f48cf24a5098f91f23f2374a55a305)))
(br 117
(k 6 10 0x45d25464254ad8493726e43ab4a78caa41f4839c632c10958488f2560e0f30d3a48490998a229554aac0e3114796223c23e230774ad45692a13a56d04817489b3a4ad255621194dc5ca72558305)
(br 145
(k 7 12 0x58a0c8c95af11365293b0112a56a022f4ab748ad2744cd3a3349d4a8dde309041c5d052ad2a1178c92584ab4495f284a55e21337ca1295808ad15a8f15647a7499a55d26113346852a0cab749f4578a91e2ad2c51e2a51a09f2f2122add2426028f47c78abd2ad109d4f6322a55a6889b276020a92c65a2ac75888a95ea3dd2b5)
(br 153
(k 7 11 0x12f3342bd168bd2c305362768bb0486ba54a2768b45c7921ce954a0c2a4e92d88fa58a91d2a541ad44988724c951214467e8f2d88f47c93a589fcb49fa3d1f152529272f0fe1d2a52a476a567f3b0d1549015292d4ac5d06f125e2548f88856a3de22bce91d28f10da09e288a555215e1da7947aa447ab41e4699692d8892d57a55a2ab)
(k 6 8 0x12af9145a0ba4d10e9126955483a526ad0ed49a55a2ab088aa4d13a4e6b50e65589547c4a9fd071b))))))
(br 85
(br 84
(br 71
(k 7 10 0x455231725a5453f5260ba88cbd17999332d49996b4d12a789da7496e47071ee225fa48df20b583ba5621d3073e47ca26221747ca0e16e469524696926236228978c4c4bca33f4779682896251d4451be50a3f4545122f9f3791467ea1d2644c4dc45c4e62895ebec86a268c90d464b120ed1089cc5f285ab8a1a26919de921a48524677578e91d268d04448f92dc8e22eb)
(br 87
(k 6 10 0x4abc45c89ebc52af9109989a2fd2267ebdc34499ba5065c85b3f43a8ee3f51139d0c78c4c2d91145e83331a2345094e873212772dc8d2b0712a41c839ef2f0ca8c9a32304f4ac5d06254eeeb)
(br 55
(k 7 12 0x1133ac4be1a3ac899233ae5ef7748fd15791a2afb1093f65eeb68a0c2151644ceb1d6d149ae44bcd1445fa444f17c90d226fd2628cbe5d62929bcf4b1058cc57a46513abd7c2751d434fda4a5a13b191a2fd2630dab87ecc57b2f7d87da5a5acc489bc498a6e89c45ee89)
(br 47
(k 7 10 0x1e2f90445472384bac768d19189521cb112368a8d26246a3968895ebec7da5620c89256863b6264541a3114d50f333b6762249524e8f070f1444bd7c931345fa444fd09d2f6470975891d1445ad4fd282eb093319112f51733838789a29d172688a33bcb47e93f23357438f10b1174eed14ea4c0bb3144af5f72f)
(k 7 11 0x14644d113450e9517a44e22890d14397a830ed7c8b57b91348dd634495246897d9dc3f51141cfb4a83c4d127667073ed06267073dc6889595bed0e4244eb44fd2d45abdc2e4e9465258490768bac68becee09b19344bd2e4968d188a540c28388a24425e27b8f9225f63e48c9a2fd2828cc24fb759dc9f2f)))))
(br 126
(br 104
(k 7 10 0x6917e9791a4ecc422252613054b65e24c5ccb456e13115fa2444a369388ea3655e26899784a9a4b92642e57e97a265a0895fc74abc4c112bfa6c9c5c92e44d1d425132f49bec2be2623e4e23caf8b884bec4e92a4c8775c9114b5131397bac254899688ca5b133b8b90ee89116958c65f4982e4ba4ad0d3324d1e2e45ca2434905475121cc959f482a2572935f92d4242a32d4aae44aa269aa655f07)
(k 7 11 0x46429d094ce27311338cc447b95f3de2208caf627094cc3b9264c437c6d190ba32c257afb97847a5ebd4462f010658c90d3e519a093d4343ec66422941be5e8524e899ee83a4c89abe02990eb7d919838772127d889abdda952127d92f5aa243ed124a88f2fc7dcbd0a23b5f23a83d1e5a52c859d9866246c7cc4d07147839d7091d64be0f332269d883d1d5f179087dcbc20f1789abc8b91957cee02b9))
(br 70
(br 104
(k 7 11 0x4d677013b4eb20a8c8eefb1121b427a260207791d45330ef018390926a3bcb4937d907425d72f1264bd174466691919414770da937d91924a8cc1d0924b1175a3c2246d1ee022760e20ac742449a75f6bf)
(k 7 13 0x9e95027d0d1997ab428d5a8f1071277da67134249697b17988a72265fc5d098884b6331307757e2641cfb2bf13a48fb4251316b3b24e6229c96c4e332f20e8b9f6539112224f1dc88ad6268f7893b444bd2268ba94538bd5a8772f6127d93514b33424f73ec9f2f2222d46d5ea3c514937dafe02892128c9e213e02429011e2809f47892380a555e99))
(br 140
(br 49
(k 7 10 0x5288524d722030944890abd33230bf4991225e5f242af4cccc569a23e51220a7d2b482a0d323352125f090de91a2f050a517cafa1c1d72eb0933c90a4c912089789a32d172851722e59a51878ab57e9320abd2292d1322fd72852f6c6fb)
(br 35
(k 7 11 0x6f0bead05fc1ceb17e6149880c4c3bc1d5e9d0f910626748873a69e202bd16b11202a51e2404a3c1e6620ebd848bd7d97e7e3ec788f14ec4c48d3b4ec057e89121334ed7c93f24caf808af126bf83849c85d6133ab8859fa1df6b911320d2d9f8de3e50a28c9fc4d074989f9f451cfa45c1d5e99)
(k 7 10 0x1173ed2d1b4ad0a52224451323759331074116a52a260ee91d231df63a5d61bc56a4cafa0a64758ed3ec3bbae822948916a7598662b9091c1d1356891913888fb2131349ab43ed139691356a951219a3a60e2b48989a4caf4cbc457888a3c7d5a8839f69720e7da3d5a1d683abd32d1)))
(br 147
(k 7 11 0x2129910998824a797bc4463c255ab10fb41e824dc1dd1251988fb2630542562b91725893226499a3dd61ddf6d106896d21b9a8625f41998d12e4f90b62f643019186f1f32b1075c8b580c8dee3448920ab9099a09f22660a5f112415726f75868d340935889368d365e5f20a20abd809014c97210ab90be848bd808935ca25621d62c69a93689bc13349ac41e5724152ad1a6afdf663)
(k 7 10 0x8b1166d16a1f62fe0e935c9f441dd2424425625fbec3089758c1d015ca143a4ad849178084997c919013c5213eabe0e9905ecc537848f1445017b868c8d3325e5f0be5c90991a66bf838f71ef4f05f58cfc789f25261280cbc7c9a22c4bea4868cb5724551780afdf689))))))
(br 139
(br 55
(br 129
(br 128
(k 6 8 0x66ac458a643ecf1448bf26ccd91a2a1f6cd2fdf29d2321ed1258889304fb116b59e8591e478a32896687f5ac66c6d7ea5)
(br 146
(k 6 8 0x1b4f91f26898258a6c788b53c56245523232eb68a74788cd2c646759827ca644f5f21a33d75982a9)
(k 7 12 0xc10a541be47d83dc24f19b83dc251114af12529ca7af989ab415a811c466a25e23c4f61ec8f19a7117e82a0e4620c7144c89aa5d611333040a95128309d2f68a282a55f92d4cd9a717c8cd294710a55fa0a8360c642757e2c482c644e89d8ccf50646426c8f7dac4465364cc14bf9b87b13a4cbae26d1)))
(br 125
(k 7 10 0x14f6b20a8318c9e8b9a38b17694b531d652c4c20d4a20d322fd3618e93ab4a947c8c639d60894d8b154cc58244d2314ec18c84b491d16323ae62710e249c1ce4ea71d6a998a2498ab5f226c8d9254d531939b43351253891c9d32c73f602bd)
(br 117
(k 7 13 0x1a3133e425e8d549324bd3a2355e44c2a49d15e6b9793990831ad71f2be662bc7b89a0dfa14ecd44c1324e9132fb188758d6b9984e87b52c7c4eabe96837cc645c85393b136887b1072f2c4989a3134444daf612b50998c826e62bd445122bd7305)
(k 7 11 0x1013c42e44c93ad17ea0211aaf789ec1129d80844ab49d2a5e33108d2649d11ea978846abc19a8f44af450c8f5e95e9980c8c5c9118c88ca2c5fb360247de2a511f4493156a0223438a0290af410644a94a9a2c46322e48fa042253a4cc060a15e9d22257a957e22457c649c8a926690d0e3e4cd3988ab5e2f9))))
(br 61
(br 95
(k 6 10 0x123162950f991a941fd217c9e2968f107976912f9888ad4a88892a429fc7ca028d1f2fd518f1232234952259b0114b8c95e3f63e4652788be54b13)
(br 120
(k 7 11 0xaf20c41d0c254fe4451e2429d2655f2323e4789957856c7cfe15b11262809a23e55b1f24a8089956abd1a2747f4b5111324e87f0e294a034546abe331320223caf334e24948f91ed10af66c051a19b0112ad112d2522560b1f49496a5313af8a3a2252d0c84d466ead3f87f28e52c4c568529fc8f44b363303)
(br 90
(k 7 11 0x465430a5a1903277019a89d202a526632832464b453af414b0144c46263443f53d52c04ad13748d3252ae6067f040c4d3a20d4644d4a0fe52a25621f48d2064e5fa80a247e9d6a7202819097ea75a220626e41a05faa31fa81a02a55c856c2426e919fe06b917b014cc7c0994089991c057a344b1888d128268ab41c4618ca1257d3748e02992c6068f)
(br 130
(k 6 12 0x11f23c898ad4c8d14a8226bed1519fc888c1519324e84eabc40a231f7ea0c8091f2bd034091909d29d124a88fc253156be4c1206d1a385395ad18889934468ab498a029d1014cabe468d)
(k 7 11 0x992f45ea069d22281a944f5215293a18240c0d471f17a4ea3c5c8919fad14eabc60847d3a51a249515e4cab5f21468913a4cc1e0244c81a031f23da214a8311e7913752e3e26e6b23e8381a8c7ca0680b34768a38082060268a9c68ab4fe20281a74ad47899202c157c4e328d)))))
(br 67
(br 95
(k 6 9 0x1531092e66a4d8a5506322125ca545ca94ff331073e55a4e93b0c2f94ad4b13080c6c2d67f074d88f5693a1e25c92d7c889506330717280c6d4b03)
(br 125
(k 7 10 0x478ff6b10547a0c631f25c8b9588ad788ed68a8c4667f1354c205078c889a3df2264f909b40a6a8980af4a88818c9012e66a4d4b68a99acfc569465497451a0e4d69e4f4cd9fa047c9724f5418c88dd051580a94fe2d4fd1525d05acfe4a811252e6327888980cd51f03)
(br 120
(k 7 9 0x8f92d4448ca42204a5a5c7d0733044ab6224b42b5f31f0ed8388956c45520fe81296a5296ed08952cb44b4ed5295b118cc4c254a8a3f2510252c0432c4ebe14a7f46c294fea311260a3e6e4d5191074094b1f23d0703)
(br 90
(k 7 12 0x8893f52e6a05ea2499b0ceca58cc048493968a02889214051152bf41018f8d196a22133015ea0e664652d44426602bd89c1c20f1f8c90d232a988888902205119988151a271f848fd4b4205197e955206131f08f4190714efdafc45a2eb0b94066a17244a8e324dc276a39ba244dc1c8ca02a53f8465127594aa341e3e1094460e80a323323275101838d175c951f03)
(k 7 12 0x47d1151bac4066a2b47eaa622222f94054a15284d554b76c4c26aa3a3e26264c1345464dd4b030f93b662444265d71f20ebd20e2a69b51c0d02444446a28094f435db3b20688d4c2051110199ac6a59d8a5a9c7c2254a22252d4e262a4d1265d72f1f840af454c4460c0d1e830fd898d14660640c609a28d3f4ba2e49d2b481a6c2f48f47dfa40d1f4da0d0228c9b1828d044a9d82404d158a0e2305)))))
(br 95
(k 7 10 0x3c4f92340f93fa870740abc3ec4850957c1cfeb1083a35825a8406066d5ac49607430f21b5130758a6c3048912a92a034d0da2b51260cde0610336912d113781b051aa30f1406321fd7248df20fef97d8893e4225f33d1f2b907144828eda8978838a6ca0a0d825cc64468a34489ebe44d946cd40c0606a5)
(br 87
(k 5 7 0x90a9448c9b58c142c499286a8a564620a8381bc41074a93723668ad12ac12660a8d)
(br 63
(k 7 11 0x12b0308952829606f14a96c829153ac9e911828b558a242256a4051978a960737132255623c53d4854a830b51128d518ad2e4466067c93d33602335e289528f1098be54a569528d4a91f40c41be44495a4a9732d4cc8c2da0a54e7a102a32a4429029aa644aac478a0258a9606fb)
(k 7 11 0x3ec96a2214a7923280a348181a6c2c6222944d94ab181a0ca712d9b8a92945493252bad067dcbc5891a04f91c1de219d6a14a75d7c44889468b53c4ef230549326897541513374693d462c4a5162528a548d326709b589524c826ccd2340d4a4f4194f1f)))))))
(br 145
(br 55
(br 129
(br 71
(k 7 13 0x991d280ac4789a258932ad0ea5e9322a2a0a8a5e99a5fc653a3a45ea74995a9c4405124c8334e319232f117e66c04d14e90556a343c93a758bd2d925404da9b09d4c97a3c4d1494f24345ec95627b94d16a5693a991115aaf5d2a9)
(br 61
(k 6 8 0x1c6334711a335058ccdc8ca0327105568d126468c151a3dcb13a66a2644cba4609a3058cc7c4688d1c6562748d20a4956249dd29959868a344c93a7489966c65075f)
(br 141
(k 5 7 0x3c50109b808c1404838caf4849d2809253345a97b3d8ca649493a4a49bc14589d536bf)
(br 51
(br 65
(k 7 11 0x57c58a7a17e66c645899b013a6be1b4589d3331d345a985fc947b99a58c043c54a5493ae913a7494166a0b19abc7c468a95e9322a4992a899232bd408b12748ca660b3714a3453a58880d348caf4496a28ca659b4f)
(k 7 11 0x44a9438a64448e92c4e29714a56a4c4b8f141526b32be5ea9a57d4fa495f0f938d3e4a9b888c648fa7a8ab443e8e2e908d6898258c947c99b01bf863162754143b0b13061a8c90568cdc689ee5884cc659a749c4669d25f963250e92fea22664a66c06ae9b))
(k 7 12 0x2b489528ad4c8bf2b4a4a4a1f5a32b4990523258a64809d28ca943a4cd416329d1a24950d588bd74aa5064042a8b13460a834d92b16d7499b19405250a0933193c59a82868a4b4516b6d74c7c0714cc65f278a0229a4650d4c97a714950174d3c304a0ba499a52a6c054a0e2e90e24dc04d14eafc7f57)))))
(br 125
(br 94
(k 6 9 0x1313887156be489a122aea8871546672f8caa44be32c1252214ad84ac45a55120b3142463b35120e2890e28f2ae36a6d6301)
(br 73
(k 7 10 0x8c9522c4ad31cbca7858c25194165eeb172568a693338d942fe8749318ad274a92c4ef2715f8a8b13045ca92d14060af722a809622747baa4ea0b186b048ab4489bc42c4c701a690d19b191ee58c0532404c134498ac60b57)
(k 7 9 0x2022032f789821c4897ca944bd2e20a9d4191eb10c6828d14e858d7d521448098d4a2243198e68a0d321528f112202b14b98c4e9014654a4051923282a1ad14ca0eae850f15296244d0d9484dac60a3c505215332d)))
(br 123
(br 130
(k 6 8 0x28644a7a4dc043c55a13689988991129b80972b50af4b9264c89bab51a113312872b2ae8315f3740536d1)
(br 128
(k 6 10 0x892d52e2d54a4c98c19a975894a2fcd14e932274bd5a9c44e9a24c9292f4995aa347c97a4c898d5d4346cc69b)
(k 7 12 0x4992eb93a409d2a49ba4d7eda58cb917e78db6563ae3ed112e4e856bc4c146856bc4d130436ac4bd4d9532516a688b93e44eb444c91eb513a56932f13884495f2655af13451a126f13ac9691eb554c4caf8bf0b12a4e29b928b516aa5112a916a92a6dd224b292f55a26ca928729162569434b85a98d3654d7da311)))
(br 117
(k 6 9 0x2e4e944444c4c172edaf9331915f5493a4c89d2e4a1936b14b838a648690d44aa44193ad14684d8e9afc444c92e2c4e94dc7c9289b74af56b092be57a8ea884eba4b98484cba4b922258a6d6b05)
(k 7 10 0x2a49913a5a93268c1424d5a2bc8fad53a49451112755491f4c84255a265a28d82bc423c78a4d5a3c53a5e85eaa444a745e8f194ab612274a52344995f297688f89eab55ef14cbe4415623b54a57ca697a711094490968a353a4e52152c8cd5c498c74241551e59ad57a104d157c9d3301)))))
(br 73
(br 125
(br 95
(k 6 10 0x6096268a024514a5696271172232d14e9d4848e242562224b94550d608a30b9ab8fe020dab1274a368d3449d3fa19331b4589fd1e11ad151ca4305465693a1366d1fd6305)
(br 71
(k 6 10 0x9fca41c5624a4bd54a0c588fe40519344b1388b14d8bd1325ebe552790d15690126c229fc949c5622a2eb25b291312c4b6bd54994608d15693a4fc9d2f5528d)
(k 7 10 0x1525b1353191b4d2028c9523e5194255a2952e4245eaa4a53b9c4788d14e871588832ae5e99552112b1152d1518992e4b11622c69a630992c52e424ca710992f5064352d2f4caa99797c2c50122929194465094cb3480a52b1388b930494a12b126681c069a0fb192b48999a7112a518a358ca4608a3588f1569734d0b98098258c167e262b914b0114af1232ab89b8ab045690383ac6be7f)))
(br 131
(br 95
(k 6 9 0x3e51928ab90b331e773317244431e762b4c741749f4808e22661fea2ad2beb131c240389e692632bf095892b2ae635cbb425431ae55e2ae938859a98d621e449e3ae94248d1033ac653ad1)
(br 70
(k 6 9 0x791e27ca02951f2255822cd532520249519415e27d0f1404f20eaa6aa52b0907978884a5552ed0954bcf715b058f8754151ed1)
(k 7 11 0x7f0fa274bd848c71fd510ff214c9a2e9090c04f268c140e3451090bed1264e32197868ba438a33458f8792124cba43b499afac4fe224711a284c7c1c5627f63a5c4655a529523dd332f98e1e55719c970e28c9525f14a58b1e3e132711da4ca6c4caa51e0e94ca0b1f1da0f299426075f3f87518d052655ef1)))
(br 123
(k 7 12 0x8aae4e927a4dc041e32b3891a5495a2347c9d25c9c57e09b5797ec12e42bc9b6093a56bc4fb2513d1372578856aa6260da4b9949b808909370182a6415256bc64a2c4569532588854bc458972bf89bb42e55e17d1f22a88a02af38840d0144d5e7126c8a8af89aa5e222298c7c8f468404daaf0e231946c1146b9057a1a5250cc6b108d89a028aa757e11e1cc6d5fa6c47ea256a360ad1)
(br 129
(br 104
(k 5 7 0x10528c828a34151a8f20aaf09b2a4977488ca12a4a360b1f13313a6d478b10be9dab946bf)
(br 76
(k 6 10 0x1053a4cd8ca0c808b13353d929478c9253a53d4647f1e44663a658fbc451838c7dd2938b13f905166e928e3297)
(k 7 12 0x10127af10b3669d3190a52cc9d808e9304b98cafc4a8b9669621d319a78e94f4ad8f88f06d2e47eafd5d7f2505fca44652794d05015c851a5c4e8e288929a0afdd223c46a8c51afd8220b3f1461eca394a0b1f789f421a80a3295cfd4f19a7494582c7cce2bd1f3d866a34f1252bf4151e15246c7cbf222588a978cad4709)))
(k 7 11 0x32c04f10b95f9294697a4c8a92b456a65e32509d1c44e9468d80856a360ad10fe11256a3493a0abf7c8bf236022bc68c7c2251b2f78c24344812667e4fd571f2809fd190d1948eb275f8a93451a1d43fa648d2a4a4c64468d1548998ccbde2ed24a4188d8992515b1144c5497319769320ed97aa49d2642572f9a8998ca5c11f132555223d1f68a361226d192628cc260aeb)))))
(br 70
(br 104
(k 6 8 0x2a3031ee899dc8989907ea37b87bb1c599d4569464cd460b1f25a75905445ee81a3c5a88293788bdd46bf)
(k 7 11 0x274a31ee40c4ebde92838a5afad413a89254ad8485fa949d2b4af76be42256a2b47d3b4899eeb59f881a747b8ed2d62642606ad4790915a7d0fa56894bdd0544ad63e20aad57bc424af724a8cc0d013eb045e8952b4fe4d5092a26090780af51e105a8c24c13c47ba27018f91341d0d19a89c64a89e2ad07d20eb389c055e99))
(br 140
(k 7 12 0x1052f48297a819fc9f8adaf97e404f15a85fb450aa31da21a3f4a55f5aa941c55a3b54a204715a9723a48fb4457a3eb9758c117256c9456c245c95ad11a24157238ad606971126883460284c4c3a63f0710947dd30338a749f876a02833ac7f42901203075e9093ae3e25d5e17a8319a3c9d6518f14056a5f0cd5c8f1568e27f0f14056a3f8e28f12eaf1459e8d18287128a8374c7e0699)
(br 63
(k 6 11 0x8395a9713f40de23c9464a883ac4ad4bc242545cc1d7e78bb456823e0eb90718387181ab52e992027894a478ad4c844932c72ce0e1d28f13d80ae4ad1e280a2606b5)
(br 147
(k 6 9 0x11e9920e202994260640d073890757a5c206e9405322e4e9222ad2024057a991123b901838e9819c51eb5097254c7848b120eb97681c5d25ca5d6abf)
(br 154
(k 7 10 0x5a97e8916aa515e30484ac57e749072d483a0284a15a256857c0d075ca5c80a0e818f10e978c0c1f5ef018f95e9912124af73446888980a12b54e841d0140d1eb54c903068bdd5e16b075f9014967e8f8fc405ee47e0e212b116ae981d7d2e71)
(k 7 10 0x8f8ad57bc44792e294ad5fbe4132af68c0447c58abe12eb11e2655e15a7d2648f8995786d486022b622d14b8ed1624ab457e23ef1344e94042b52f115abdc2656a25e3e132f1578688e95aa5c68a557f07))))))))
(br 73
(br 151
(br 125
(br 140
(k 7 11 0x4a4632b4a906352881344b95688f252a35496c56880a945cab4c6224834cc5ecfc4c5a256972419135754a1c3451a4c4ad54a743e531ab9d617aa9418ca4b8bd26675aa4249f2a53c8bd112a512da8ab59a55d654a444a94968f110ef9abab57e71)
(k 7 13 0x1e33329a4d549839f2262a97e8a91c4b1152bd92c245884aac4d105b58a6ab9318c1182b9151828ca4eb45fa2e4d10eb58c24e23ac3c8cb0754c741c5a2808d1406ae252a59984ca5271212688d1b6a1d5230460a02a5252a97ec341dd624cc7c97b3f2627c9d65f9093e5293c8cb2725a3297b3538901304d17e8c11a29d1f2ad252a5468994a4379e21bcea3453357132949940be43cc51256af55313))
(br 137
(k 7 12 0x92a12769a25b1a26f1da3f5a28486697b0944a728311a7e84c9bc8d6885c9a2fd10268a36130527e294af418ad294de2bc6f14a15b0944d7d1a1bc418f937deca283297c8984d7d524cd090ad769a28498e5b1da99a1263a0c7c9be32f10ad4cd09172ed8c909233010ed8cbe4998ca31e2a27eab93f99a74a5266ad8cbc4e221268c043064a7688184be51a1da80ae499b044c632424c12e48982b45fabf)
(br 117
(k 5 11 0x1070992b4893f46887174c1c569330921283ae52e3f45c933091130741c643a44cc64b9a0a1305)
(k 7 11 0x1215c9a2fd11a548af11a54cfc928e2495534b2d8894bbc4504d1424ed29735388f9468b9069a4972d17eafc478b321b3f1e444a1ae94184d5199f96c2267e63a0de22333b232871723c4e94e9d43041bae55e49c44cd562224b9464e9528b13c457ba55a635fccca4a4a234a98a8242975c92168bf60af7))))
(br 157
(br 95
(br 129
(k 7 10 0x869d31114a6097256c648288cd057223a86d04518a34bc6582465e27d15a608ad5c96951686172adab8b927422622ad83a2c464e913338bc53a568519f471136956084a633614d5720da3c8fc4084d274f236d7c74a8278985632522a86a322349525ab18883c8b15cd04f14663a234951124a54936ac48cae60ad1)
(k 7 10 0x5c96268cb5410714966a15d36f124a5cc345c8952e5a3050f92e5da564e92e5a21d2789f4d1b4925a28f1344e9638f115ae910d5ca32ed99c1c3c5f2828f73e43de4a769a2f1388b918268bdc3b533aac04aabe66a494ed40492b044eb451a27eabc047cc9441d3ad110283bb63313))
(br 120
(k 6 9 0x57caf131495528ccfc898973e63244d193455e44d2522666c667f0308acac54c4d5ef72325493f3f9653dd5f070d146952162c78384aa2680a6525345ef1f)
(k 7 12 0x2e55ef741c928f95c8a33dc23ab93fac5a30304c9a2a37e8449da80cfe263345c8c21fd3268902830d151a5e06080cf5133f9e4e983c645785cabc7591f1d6af1fd727da087d2548c88cc0cf741d1f5ca02970fe8fa0d3215ef70fe469fb1305cacc830b986a5cfe3f48357c0da305)))
(br 125
(br 130
(k 6 9 0x15b2746502f90fd1fd02b91134492a46572c1095bf47f2354612e839fd5ad112a44cfe55ceb0d12b6264a9035c9fe4eb1)
(br 124
(k 7 9 0x2e59a4a97e92c243c51221cf117e71568bf0e2cd5cc542e4ad3f8713c4449e42f51256a34568bd549951e1d5574d4608db275fc4c294e22b43fc1c4fcb68f4383f17a8f668b7a3d3f518b9113aba0e874a57f19)
(k 7 12 0x3dc7917ab129aae1e4cd2c6866f0c13e8654a8a913243ac5a222c8ac0d722c60e7f0ea4c97a2c42e4d18a982a937844982cd0fe753c88a91283ac4a932a3c5c957589071723456357438d1304b93aafc17f3317f190b199c3443563030fe5ec4c206b13f97f6b2987b9626f12a40d627f2d27e88c8b98ad2666bfa189f8d1819fc60886a268d68afd46344c12e4868a32c6924352a5cd444ce2a5ec951f29)))
(br 130
(k 7 11 0x68a345c8bf68bf42dad14d921938d17ebdc7e89983886a664eeb0d12e45c9a3278694912eb98c82fc243c9093451b5f0b957a5c5687eb44b1a49be562c4ad1f4b90c13c4be4a85f5ca644a972a2947090fd2f869475090993f9fa5fa485f4a87f0be975cb463f03272468b93a64e7e93118f270ad78830ab4a344a3498c645cbf6121273c8de5f9fc569668d060972bf57bf5a313)
(br 120
(k 7 12 0x234a924a21e2227e8f1fc5291956afe670720e3a656152d18e868c7456a7a748a33a5a3298f9331a3491324a5d2718cc0c928ad494378fed19487f1038496c3a838ab4d194868d353d474f94c9bc1d4274a5a6a3b2938afe864f5312ae8fc9492c44929a31d0654a91249509568a36884253337ab437b468729548a323c750de994449286f4cbe49288981ca63313)
(k 7 10 0xf94351193a3eeb11a7e9d7070b1569d25c81c5631d0e93891b2968c0c15a44a4af989838b3460a1268c4c41d0e264264bed15184e9c5d29781c643aa521fb2986a221a2e93e468bf5338389488d6097325344609a2fd071234569735513a5697319928fd15b5584be626bf))))))
(br 151
(br 125
(k 7 11 0x8d4e94a13d53130c67e8d154a8c9993f899012e4d15191b544a34ccc621a8ca0214b199998c8687717c638ca8c7e9313acf92963313aba14434a51e3073e552226d17e82d5527113344d5a52946f127e838ad75b46332d0892b61213189aa5f21c422552818c844c6c469fb13031a067e7cc6602bd)
(br 137
(k 7 11 0x202b520216b014141bd1f528ad888ad20ed176bc6be8d1d2848691dd372ae5b1bc37888934775a8539a22b4d176cfcb75f78aa48aa5a4549ea2af9928a510252a0cbf2225ec048897af99990110280af6122fca4a77651724c911549cc9fa5a80a12b576c6484a667686f424a3b44525a2ed46911173090ded18288fae48c93344c44999724cc044493b518a3cdd524eb456a1a29d17260a957efd)
(br 117
(k 6 10 0x44b44e959c1c418d17e857d53113a60e0a5a82b3b594131c7e12b5222225fb05044566d14cdfa2c69927441a061212eb30992d6c699a0e0f19)
(k 7 12 0x152f114b54ad4fd12e234a93f56a3f57eb31662b4b60d14697aa917a9d21a3e932a54185496c4654a4b51f1db1154a0de213a444b907f19232e952874cb474af474c4552835a8468c73513a2cc6352c6452bf57f3307786a22106e99a84b946b529e32911448ee837e88298c78a0a7ea8e56f7))))
(br 95
(k 7 12 0x6896a76c04f91f3352023b5f20ed9fc04f94ec642945052d4654a6322c1a5e2689728cbb66626a276333f22e262947d1828b3b4d1111789a2295d2b559c1c2b4b18887d52888b451a41cf91018aa0e8dd645aa94304fa6896b114d89d1829b13a4da0420e44a6d6a56c444a499b04fa5aa96322b4b9172609e27d1194e841e333352984405125c8a574ad66b03)
(br 143
(k 7 9 0x20d0114ef90975989d14a7d1029941c1c34452da3137e90d40452a6b13445ee0f73a622832ce0eb51f25485aa0ca344dee1d24fd0652d673383bc46896a344b5598a32347c8a728d7268bf5ee22268bf62705)
(br 63
(br 129
(k 7 9 0x892ccad29411ad189c1426e3226c88ace4a2a4ad2c4a589bc489889a2480a6e22113130be38937195284b5d31183ad44c8b368a0a0ad88acca578888a2428ca988acc94a32a55acdc26e3292868c751927b258392d3c478c043460b0d4944dc667e1f268cb44f64af109b1fc669e97)
(k 6 9 0x88bc4b557c2e5da9759c1c14e897c8a7296021669fb45da132a711a7eb460a294a9152226222dd7de2202768a52a4b73f135808b37ecdc518a541d1620f3559d7d6b13))
(br 159
(br 47
(k 6 9 0x3a60eb520683bc488868a22a346e0620e0e1da68a0c6896cb578aa43c4809da83202b58984496b131325493a2d4ed52a0e0e34444bc44094a8325c809595853594ad60719)
(k 7 11 0x20689c148985b2d606f1016dda5ac1de2a911d416064760f511031d3075a892c0c45506808b32668392c1de3350a592eb3266435da3b56a83839013b40bd41be5013c6668920a7683888f3580ad6262d49b2222d54a40a0c344da5185cca5015aa5e0719))
(k 0 0 0x0))))))))))))
(br 117
(br 91
(br 118
(br 80
(k 7 11 0x11124228e2e9893b484a34be37190af43d49087d664a5256a7910e4bc49a561ea9889331fc93073a4a4a878cc1c1573324c8722e46e5ea38cbec55879146fb8a82acf3278c8498a7afcac56c661e2bc7f1cc988b98cccc2333f538fb3fa8e2ef9)
(k 7 10 0x8d1e55b0f2d425b318ba1e43df6f915a2d4a0c3e1a3edf22ac24d59958931575392c3e220f25a9c4444f2ad8caa4569115a9f6b10e65188ca5709498978d28b162a323287a0e21e8cd04b13ca4df643caf23c96883abe629524e838cd87a4c83894c3d2643d0757a4556b9))
(br 88
(br 125
(k 6 10 0x11e3292b0d095215492a61a22a9322a50a8d7331146498b915f91c3607091034782d4e2296999e5df034d848952654992d09d245370324d2a24c49a8d7329)
(k 7 10 0x2e509048c455a5ca124a428f2b84a5457ae426e064253a40d5ee937c141464ecde2e3a6228389d1465c88ea8dd31717274a9e0aa11031234ce067347838c444ce228487194c0d360e64a4ef81877c0d0e9b2221230d1222461b3d07139cce068f748544eb3d44542b5))
(br 83
(br 80
(k 6 10 0x11108ba1e671923a22ea38cbec8c8749ce2e1264b4e62cca31cebf0f07399947179e899a1c8bba4a38abe448956398e9598654ad195191d2e48bbe48ea2e24cb393ba48b8b393c667b05)
(k 7 11 0x8485199b118caa48b91587be44ce2e4a61ee911784896c5c74c3df210f7499a8b19a8521e1cd0a49a4572ab0436528cbf58288a1274ad43e5224a5150934896b2745dd243519608429ccb308524d22ab5cc14459de0caa92e5462a41730593a7c949195cbbc304a994c3d26fb))
(br 138
(br 80
(k 7 11 0xfb8292f99c648b9253eeb657c37d24afa38ab21e66f92469292340e2e2cd0740e66e91253a5059184ddd3171d325819f62668721e40e46e9074a327da1c14e641c87be5055990f48c16b29cdec31726e22e7ccdd2587a467d2324e49ec8df2fb519fc8ca064660e77893a46f941e4a21c3193ae920683a1e8290548dde7928cfa20b1924613e7999be5f693)
(br 92
(k 6 10 0x40cb348d3e51841e8691a7cdf050fa12303568a96686521546fb15a5183f98d9a4a477a0f41066c6507a0a130509f8289194becf21d2668ef484f26121e20f2f3192f77a455693)
(k 7 9 0x24c9d3ca0a7d0f224e0aad0714ea3222c66bec9d1f693292558fb3f8fb49a455af90334c2938c893126fb3888d07f8189db348749bed5aa915256a0a1f4b320a87a46117032ce6ead4690f2ac20aef48ab443d234688f55aa5262c303276878929de9b91a341dcc248aac1f5022b440cde7d4884ae066f38c153ae9)))
(br 78
(k 7 13 0x1234bd3b137170738bd84ab0818b9de839f61ce068750c64558e68189554c240e6b2c5e3213626e2f198192322eab206b584ba43ee12262ab09598a862e2ac24a7343a8632f91054a83ecb581c96124bc425567da55522ac468f30f1270e70f48ce215e49c3d230510f0fb050fa52ad4e24142c8fa48d0f3b936b548c0dd329)
(k 7 10 0x24291a8249d16b94243052a206a35c925425530f0e221ee94890f43477c655207da5a0b0d24b1960a3448877c64955487d0af82a122be1e6112782a121f61e915caac146915c882a6c7d2e44da55821c4434bd3cae432a5552fb))))))
(br 85
(br 88
(br 119
(k 7 9 0x11314f1528229d7a5ac445e9a20bd94ae4d18abec9e9420f7237487b568a4a628912f2909744891cf50ae95e8af2b4244f63c851ccb3142af57305113a3a765062249d414994724e46246850f2932bd730d)
(br 84
(k 5 7 0xfb445092550d1ee3de220ca8316a32a2612e9111839f6d1)
(br 77
(k 5 9 0x48cfb20a20a912d6625694222f052470912f0774af41e54224c3cc461acd)
(k 7 12 0x20eb9344ad1064242f68296c1d725bc2f9cd5a9120e41c83c25728508a90a4bcb60e17268c55f61f687a4c852d45aaf6128914256841d424a95b21266b38883ed7a892565211249b1cb56891306f27c42a3e2afb2430712648e5b0d0f7378991bd27055c84e47966a8488ab44488f7db443b626253157d8a0c860e4f52120f3182ae4ab27))))
(br 123
(br 92
(k 7 11 0x4550d44cf925e24ceda9a473124682c8489891869f211e97a4ced20b23989411270522723909548993144e5244d07928bd0de504a19190f4bc8f49b34ed8a8578ef2986aa446c8dbb6620899889348c36524b4a790bf45062a15393a770d1461bea70f12290c4e522649da1e910fb49cc497a77218291548646ef)
(k 7 12 0x26653a0e89a4a4d9137e892cbca0c6dde09b3f54311495137c87d2648924686a0e8994122c41ad4a788a342be6691a6c143238a85ac8e224b52389bbdd2c70ad92952226f9091a0a465260e1132d8992726c3cbbc1850ea992c454212392aa42863aef24307092aa4ef50c4c778731848b136cd50877c4d120c28726c8954c45d2bd))
(br 118
(k 7 10 0x9190c2445d0e2b5193cbe426719509f2cd2262a44e953138391b133193ec49896bf52b0763b447d9076692d07d30abc938994d344a1095336630719a28626f993893344a116a24d5f1314249a8c49942cd8c941344246774a8eaaf0839e682489130798cc1da2932855246d171a251c64689531434798c4dfab9)
(br 83
(k 7 12 0x45c89a2f3182af422687a2f315ebe4748e963c442269363a643e4931de82c458e910fd274cd5e8f919a3a5154f5f20de49cf60b191f2fd3bd8ea10b516b1108963c5dfad1129828f944c215f2cd27a49943058c9170a18bc4c27e5244e8f057e88791624d23290918a88b1269194c15deb9)
(br 78
(k 7 11 0xa93a489a1ef922a225f224689a4d33097a1e2af950899926a122a82a121271583a349b3bdd2c72267c89291399be5423bc112a926e1283ccdd2bd15e15315424fd59897c64fb15f094a42e93677c558ed1)
(br 73
(br 138
(k 7 10 0x21ea92844892f25e89c15073bd42c70ad4895244493be4ef50af425ea9838ef63b44899f68382a9e4989f218df6cd9384bcc6791a2a30c225f0550b3632434bd1227db355213189c14689d23ecd151c8ca0cbddeb9)
(k 7 12 0x4c877a2699749133bd22c702460b3144887a2677a25d2bd1de3bcfd3ea668482660a86c9c84a1aa93f42be0a504e955e1aef10d3c82ce7b412e90566c64c205b4860b272a4fd0fd16d218287d2261aef48ae42e612435f6d1))
(k 6 8 0xa91f23be2244cd1528f921c91a0ee950b1c43a0a06f48cf5137c93184af451d0528e624cc27a14828ef3caf5220eea31e477cb5a2b9)))))))
(br 73
(br 145
(br 99
(k 5 9 0x3dc449114150974877a4b113e50550af43e4c14689982abc86886a5e8fa0e12434e94260ab1)
(br 94
(k 7 11 0xa1125509fc60a627491140d05508749eea1929bc748a988bbc899493a4569372588838c7c92c55137c8669d32581a0a226b923ee911256cc42b55248c96121277c982425627b2132f7da7c25c8d3e846be509568549de9741572af)
(br 96
(k 6 9 0x11f12546ca49e99a4f4a33363f191193a9194c83e8b966c6652f91a2285251131532546b46221532587bdc8989398c58903af95293ca61a4f4a38cbec1732986a3208398ac5f705)
(k 7 13 0x26c71132892b420b4988a843da5e484ed508a1668ed3347c99a76a8447a5efb5487da1a2b6134d4ec8487e4d55f49cef464f7294b9293ed098287f232549de450fe77d348c8fb345de791da4a61242481a1286b46be2422a8ef22a4477ac4779197da0684b46921fd1912982a1aef4ca5c3b5521413ec55de47ced8ca85464a4434ed416328322a8182e98e12549292525d41632264d177a5d5eb9))))
(br 151
(br 125
(k 5 8 0x89a3243d1346546c104a65a918992d1524bbb63244c3f6274d51ae48e893ca6262e4912c612bd)
(br 130
(k 7 11 0x94c4d191821fa25ddf295c850accb112b38962bd1deb974d743a62a06f7bae5117e93117ae9166b9938b32f4b112e25e2ab9778b914210a971bc509f573158cd3c3e4c12ccb1508b13bd5a1deb174a3211583acc8abbc66a53195cd047ea3309)
(br 135
(k 6 8 0xc10993b5098cae44555a465822a476c6572af0b98a846653417ca1202ed04a154838a5ca18cae5dab3)
(k 7 13 0xb331dd293c1c899defd1257ca220b145566d1166e92e60e9711322622d1a3b515419154b889cc4977e8455064ba74ad84b4566252e91fa9494ad10ed4a52e9912e77a8468932af6392907d2650707142184a941bf5823343f63ea319a335523f4409755e8304f5659d932d14a48f93195bb5fa58c99848505da5d83a5d7319))))
(br 157
(br 125
(k 6 10 0x10f7caf44a51987905465de2527f2330f5180f31994a2a7b22a8ca8d074fae48c9298790f53851ca4143273d9471d0f651c648ec1d3ec1)
(br 130
(k 6 9 0x74af4586529088c9df29a0ae420ea13a57a60890bdc4f83e9c52f295ca2c9085cbbc2e44bac5df0d183199490717260c35ee9909ea52977789f0b64bbbe4e4ac74a34889d24a59a4f5295cbbe1ea7)
(br 135
(k 7 10 0x1d2bd25228d298cb041de8cabca394ae4749820ae3dd2f295ca2c19b197c9ee3a460c646082aa5d730d94a64589721d28d0b99491f88aa44457a5cbbdee334e90a38faa48d19b197ca9c2a42863ef90976694683c6572ed)
(k 7 10 0x26292be483ac441d66d10b1868d124b1581a0eb91ee3bcf788a061153de22c783a845c86097259a7c6099a5cc7df21823b5732718e28c8d152836086b1e4a35cc7dfa1decd106c1252b981841ba474b1cc12e60f19))))
(br 163
(br 130
(k 7 10 0x1f7291825cc1c304af4d8bd14ec12e5fa0f25098e66ac416c6f90ae5df2b0c1948c17e8749721626519a897dcc40e248a2c48b3572225632977c4c59898be425d4ee95e8c7262cd18e66ca414e6f2858ee95887dc348d1314a8b308994a9e1a6f285825044acdea713efb15c2ccde4ba657327)
(k 6 10 0xd13a62286c9c5c9fb1f1295cc0d0720e2f5157c874af5031df2b24b3317b0788a841fc3a97a9f608898a728e1ac11133d886c0d1351ae6522f46097b131134f8a35cc55f2fb))
(k 6 9 0x21b2740d1305cc4c5cc1dda3f5131825cc0e53192269484fe1a8ca27296091d5ebec7da262c4c120eb9119609625cca64f05)))))
(br 79
(br 145
(br 123
(k 7 10 0x5ccc448ca45aba46097a49542f948494a42d10e9639255e8ed0e256c94af906a13ed722b4a111f4b95eb968c54344ad638a14944c6be94b458215d49da329046cb6be93ba4a95a84dd24ad09b5aba41cd425495a2443aa84a94dc957b111315a898b0498ae5f705)
(br 118
(k 6 8 0x7ca221a28357896bed62c72d4579294b8489523fc4d421524bca38cc7c5496a8cabe121628ca85f6b9)
(br 88
(k 7 10 0x2d45aa7a8f9d22d61b0317a3f874d0e8e254a1ae4892b4d18f88fb456b091d22bcbd94939435312722e5d33d8b83be7a4dba56a0bda19fc9b84c144751221a8297a8914686ae6622e49ec0c988975caf65229f0328e5c95abd849332148aa85a2fb)
(k 7 12 0x17260c0c5ebe4146975c97b090a12b58e1137ca849ea257a12e668fb51d44d10ad1c5214b9053a4cd5088fa9e714182f5f2829bc56c24fb3d881485467f5cc54106af638e9089abc1d27338c7e12d15a8426628927a44ba57a9d))))
(br 125
(br 94
(k 6 8 0x162891058a962b911220b31588650a94193545a25732917224482cc512414b92b563091314483dc4d4e56517073a19133dd1e2af9)
(k 7 10 0x84a7729142b13dc224d1588ed42858c75193e542c7106a38ed2c65e07d82c547ebdcb12264cc7b963079888bc4e32ed50907051a26534720b1712d0f30d94ac606b91179ea0a1298bcb445c3dd1e7aa189896cc44d850e5a8196d131d1524b5031133b9c8a3c0e530d5892910b1d08328e3b3b11328f318ea85eec1))
(br 130
(br 123
(k 5 7 0x17288d0c88cbc5c94e5acc44464f0d1822d489888b54857307)
(br 138
(k 6 9 0x14950ac458a26c715a26309445121123bcf3113e542bd05b1c4efa38cd2bd0324e41d4f1f4a78cced021ad170fe2cce22bb133dd1cdeb9)
(k 7 13 0x224715eba45c97a1d25caf6a65984dba4838b911464286322cc8374cf63628ebd44460893be51950cf626a71d2408e9436222067b0b64b9cc8384b8df1b41c84c4e867f21a3a53944450d74b5899290e2e92e4e62e4a7265672720e49e8633566436069b0a306f9c95d2664e7b89874c9d2981bbe8eb1)))
(br 140
(br 118
(k 6 11 0x214974ccbc25e5f0707f2266150b347c84bcbe2257b1cb52265082d497389a32d2bc112b34b8611c43aa05071f2865e47caf0f266a862eb9)
(k 7 11 0x31c26497c254666884cbd2eb90fd978cd4bd3225e83106a38bb04116334fab97c899ae45cbe50997c5408fcbdfa23f2f06b979d33b83b456609da2ed141abd8e030a0e663f63ed15aa7420c27a90c7d0650d2746d66fd0c131ccd41be6760fd509cc888444e68f4f543131428898e5c82850efd60a0e2ea7))
(br 90
(br 165
(k 6 9 0x11d10668ca50323b07089cc5295c88ba9cf723b1f68bf48b8b9344e98f841ca5ee1d3171524dca5622e5db0d1291fa1cce31f688a3c7d4e11338a3ed15887e9523ac7ddb09)
(k 7 9 0xd13a43f67a74a9c3a468c760e47e1226cef86ac423f095cbb4688838391b4cc51c7e1a49c18d4218ca320da2a911a8689b5eba622f70d12e5fa3a4689d30758883ae5da44c435119da0c419844452934627270a9a8711748835ca5def2d))
(k 7 12 0x5eba459b44688689fe2a121838718ad0c86d4c68a8dee3dcfd41ddab921a435a220c4c9a3431474eda276ace0e81ac422ee98a92113268c7441937175882e62a58ba6061138ba9dfa45444dd31d7b84cd4f171ee4be3e74c55f225e41d9a2cdd3151331371724ed183ac441d252762c4c74344d8e3a507495135ebde222cc839fa8b9177cae5daa1))))))
(br 139
(br 83
(br 61
(k 7 10 0x58982fb4443bdf6bd1365ead49e9da7c8ef1db197da843f474982ef9d89eba5093f45c98263c66963044256274ad4c72bec6830835c857a0d821fab9222c15087ea843f672af5aa8c5c98217260cf60a30494af5f609bb04b97ec7c5c9f2304af8c9fb3d1195cbb5422848f1db3f1397ec7c46a327eabd6b13)
(k 7 11 0x39a84465352965a15319888f911988bf542c11d28f90557c44a3268a0d0f889393a5192a542b520a445421d305b587dcfcef26a94c3e36bd05ed1c58a3e5e91950d2c5ae327e889bf56b331622d62218263be47ca32fb50898a7b051f294bed7b5339817b5f99a9667099a856a6098e8d92c5e88ca22fd1f68cbe62658899be5d21425797b3d82dad066f))
(br 81
(k 7 11 0x7e9ec4387ea0719468fd44542c12463f4f642427bf6c61fa819ee6e464a54450eb507920c344793d87b509fd7315084c7c8ca53035aa74232833ec47caf40ad47ca32a15cbb43be0a27640d12c11293f9deb90fe77b45f63bc4e5df0d112425034d834a1d5277b456a3ec7dae49b3bd42b1)
(br 87
(k 7 9 0x3a4749425cc14509d25e9a22f5361a274a0c74af444da247c94c4c94c0dd2b53da744682a5f28ca857213d44dfab95abb44a9d223d6a508b5905919fc9b2a44256a1fe0a63418831a220c74c0d36b5284f6b1)
(k 7 12 0x4c93ab52225eab48aa8404ca535b318fefb415621daad2c62209c9d3053ecc6b150a3c508a14e9da6089d07b21df21d31f448f920ae94ea857a2527b21c41d0343cf483903389dee911f0f7036890925292c0dd29d222ed5a8cd40c94af451c4191117a89254df51609314459b051110debd9891f4461a23e833bdd22131f44447c0da2b51054456a66a85629b))))
(br 145
(br 61
(br 87
(k 6 10 0x2e4414e256882b1df25091916b0968a7420ab9435325a895ae61247c4dc24ef68ac41fd195cbb42f5f25894227a4dc94416569ea85821294d8a125ddf11455a2f7)
(k 7 11 0x7dac4828ad88bdc2c4849dead3f84253ae907f84ac63e9713a7698223e24b117ba857a34468875848832750374c7ced11f49622f75a8f7253032071f10d5a9037db0450b343dcde3f9034263e264fb77af5629b1f67685893a81c7cf75a82d4ed8cc7c7d8fb34562ef10258a124c8a1769fd72133030b53ed12b10509fc88a0aef9cbdd82a3))
(k 7 11 0x2d447ac411168bdd62830a1638d14e8b931dda40d05345621825c9dc305533d0e254b45eeaf23e88905509de8189e8ef74c7c222754a60647e12b10b1318eaf75a82be0af72064a4998693128e94c34cd82ac582304f9083234b584a0b31054c45ef2519a8296257cef7ba84778e240d3a107090efa3c15627bba57a9b))
(br 151
(k 7 10 0x3dcef1093dced56962730f75a962830fd27484ac42a622f75a8d12d434512f72c582a30a1688d13e468cb4345117e8d144468d2e12b50ef14a50a0e6684c663e25ca9425055890f04b9c553192d48ca844652e1424bc65522a447d2ea17eb45dab3)
(k 7 11 0xb58fa0c5096a7d8306331f09f0f16a1054496ca1609054457aef41a9c7d903162538a97bc3c549fb1f5a9033dc7b94f0f0d1285527c8b514f197ec7d82a31073f632689f2888a910743ca53fa8483b462a088ad63efd232f941411544c460a28df30f53883a22a114e4450768c3d055884663efd097286322849768c1c106a968c3ddab3))))))))
(br 125
(br 73
(br 96
(br 56
(br 148
(k 7 12 0x127589fc47c0c478fef71fa4bd052c67e1732f1fe66136469cc379728b0fda5a0a58a5e4e434869736122682c6458a0b3f20b27818770bd2da2480a4a86a6c86b45ee9f08682ebf6332f4b878a0a8926dee2251987a9c2e9fa3dc8a9e27f0b68791da5a5c50d2f03528829b492c7562bf17e3f8bf93848c14952c5278184ad2cbf11d5fac61eb7)
(br 123
(k 5 8 0x10d092d043f93e5fd262b23152588b9276a9a08755089da4aa978c74808a79884fcc57305)
(k 7 11 0x87a3af13e41765e22d9b1911d99ac44cd0f9887fa480bdabd059b199193f162668cd16e50afd173317e78c3dfe2f48cc4c4ee32cd29a55d0f9dafdf2173313e45e99a3fc660b1508ba491398a4a24f0d43e5e2c53317e58c9c5252558c0e468292f4163213ba4c9c4dccc5fc9429c8d9da0a2aaa2a94a7668cd5ec65f301)))
(br 166
(br 91
(k 6 9 0x40495c5486a2b4b05ca8c3fa161a17eb9146a110ad18accc509172706991a52ac8958e8a1255274f97f0312f809015c915405f2256530f)
(k 7 11 0x1014a5153dc8ea2a345ff331017fc3c4a8d12fd7250d44448953454a2fc1fc8b5fc554214b5fa548aa8444e5280a2443652d151a348aa523e5420da892556228445a24d1073998feb94f8a121f2b0551b60a8953c9c1649f8a90d0ff159388ac144a89f9dc741dc52cfc9f80c8dee454509069289f4ac74509069292a5645f8f36d095334cf4f80c8e069b105475ee808809730f1125cc3652fd))
(br 45
(br 148
(k 7 12 0x232868ff330a926c549624aadd1e26c4891926e3a89136950798cae53f0304ad13194ba672f09fa3a5e2f68618c4d88946a7c4dc0ebe2770d7ebdc1f4b93462a1fb2f0fe4d9524ac8926dfb3b869050b94f9e41f54abf1a21e572449593ea8e333f0a728e3222552112a37e89592efd14b19112a997829e967d2556f0f)
(br 130
(k 5 7 0x58ce47fc547fa5e3fd2f4b11951cfc0cd51c662b0322a4be3a26e46f7)
(br 94
(k 5 6 0x8e8ff8aa2450be427acd879238ac6426df248d1248c66cbe3301)
(k 7 11 0x27e22b5999bfc87a667ba032f08aa8c8aa7b030d14f62af79190127e234cd99c55fe21f154ccf78ed7c8aa268c83dd7e4cd3f478e87ba7e464f50f464f713d878a78cc065e40487844a2c9f998a39fc55fe752028a8ff27c97a5883a7cbf05babf1545bfe6643458a5c2a61a406324662aa39f88ca3a83a7e9f1368eafe06112b11e27c9658cc548cc061e1154fc8c7e8bf4dc75ef3b))))
(br 34
(k 7 12 0xb748854bfc4492f3b8787d19aa13f8276793e942b71a250aa54715053c650d0f282ae5fa2a486bf546434b912e51a261f291224d81e57228d431d5492544cfe4c45cca5faf713613e5bc9c5bc3d1643cfd4b88f26c7d19aa13fc044d8b2689122dcfd5c858c0d0f3dc81c14de2e48c9fa894b8b73f44ed058696482a52d11fa891fab95f81464d9dc55051eebd11982b354379)
(k 7 12 0x146a18cd1c5c9433b12b44e9681c149991317e8987f0e654a8e1b331a244d125cc0e8e1fb0d11268c667e2de1f2912580849676a38a90d05c9129f18d46234449d4bd45c5666046a8cbf98a4b1524b0187bfc18c598a88aa32a39f8bf13f8aa8e66495192de0723)))))
(br 91
(br 81
(k 7 13 0x12b212808b994c3c1a31d4646d9790d46509958589b696232ef3fc589a26d998f14a4589b61f3120a2fcd1335393c6023fc9f21a8cbbe662c49f16294a024a54d68bbe07230a92c4ca3e83cac43e92932a4432a05720ef99d3c99ce418e66466af235093327c19572bf0a12e6674f20a48e061f4a199bbda31513e5f899c55fe266a5c665e28494a55012e61ef9)
(br 129
(k 7 14 0x4150107f43d6329162344b1948cd80882a74cd2c4829629f0b9244f194895336022533d589febe4057e09194a0210548ca501b399ddf2310947563071295488b4f919404a10cd8c95ab9142d13fa0e1b55717268a2c68a66335679199dde0ad2e5632987c5427494aa68e41482dbcfe49c5ed1c954153e49d7e40454ca61ef9)
(br 135
(k 7 11 0x3c4b12023c5da3c4958feb1949ec588b92848cbc5db070b91e6021e4a9788a9286320bf45952b90a98695a5cac653150ee1b5339592d1335497266c6454ca6a64cc96a53533f8a92fcad054a9d7a94cacb615a4aaa4569335c95278a1cab1313897280af516f9)
(k 7 10 0x38c14768d18ad342869a152b113a7916282a843893abf3b90c4a99a5f82a46b153e4c62c4954f96c4f4cd548afc5507588b11b53f3310d41d094a8f96685cc55012760a1726b1014557305107297155c9e53e3c436cc507129489a227d731528ef95f8d12022b5e2548329e456afd722fda3151522b495788ad255a21fe4f9e48aa1a4fafd73071194569e0f2bd4f8bd0f3157fbe6668b))))
(br 95
(br 81
(br 104
(k 6 8 0xa54542962af722b5711347452973159d9fc86894d349d89a3451c9fcbe268ebf416c59529722ae9faad3b19)
(k 7 12 0x11346492c544fd578a95f3fa32b922a7c9295ca447e90f02a98e6b157c82a99a2dced4748c918b6ed1f24c5052fa7632a1091224a12751a244b91da07a2ad351a4ea866a27e89a1f2f7e84ed725096c1a5429d8cc041f30f4554244d1543c8a88a9ee8b89d1cfe2244ed02ad12f31a8450a7632f1))
(br 75
(br 88
(k 6 9 0x51c4748aa3ad10c682c252938d0c20e892e62a40e3a0daabd2d0384884c9497c045eae61f3513e9192910936c168e1c419489319093896e5f27)
(br 92
(k 6 10 0x1c494a2a9122a68a948c87d1e49da463da86ab9c62aa128a7e83cca4d1529151238cbb5431d13b7f82160a7ecc5ee0f34d1fe872329aceddb07)
(k 7 10 0x44c0412938c65e222a8c9c602252690d221cb4ca416eaeb4cece31968a9445509489094a44a4e28978ab48ea2a43d1d2767fc55e243c4ee8627691c9c318e343a4c55f24d491a5f273f60255d4341c3c66b3b48c31aa61fc1a54f38c3e7691bb4979fa78c0632a1)))
(br 69
(k 7 12 0x917c8898089791283ccca1a0ef72762469a1ec94cbc9acece3275ca7c3e501489011014a5fa915c931455070493f57241d3b2768aac8aa5220e8122a917c83892315122389133306398882984718cc1d720c68124e8ca25e2ad1da9993b7ba1e3de3a24eed8c912414711fe9d95f1ee99d1cffa194e2a4bd0314c87bc5f23dcbd1ef053d85ec5431bb4fd22ad10f792a2af13e48a92f99c660ea1)
(br 63
(k 7 10 0x41c4e9290db059fc9c50c8f94ccc31a7e2c46d0712b65231a948aa33079981b62a7c94a5341e073b16294a02405ee41e6640507818b910580a32a166881be5010819d5058c9f2a11039490382ac53b23)
(br 57
(k 7 13 0x4a52f129968b1284b934459a4d342f6022b652711012c65e202a12c5ff0f2022a67b0ad8ad0e5234438c0646f740c558849f2714655a3c44dc044be1f1950b34368a13462a7c9194246d3e4949f30f9786d142f947884a33651ef4940e0e9d)
(k 7 9 0x3c4b920234438c06461ed4394a4478a02569195092f202949c4fd48929142bd1f2ff25250d357ca333b4e8f120305162173153c523291e25c868c544da872948878c1d3b3b7b87c8a52b49b50e52910a5949078c89b7ca76065b))))))
(br 94
(br 128
(k 7 10 0x27a8c919449570f20648cff4be662332f879cc2129b588f9335429d14216e0a2261e1274f60b231124fcef27e47157b86f142284892da7e06911ee9387c9132f8788943dfe3dc33a5f271130f5590325f273dd3e8b1053dd0391827e8977c8e2a0b6910ca449b64e224a1087335126d8c821e5f197e818c8d46512419332f3fe1e97)
(br 124
(k 6 9 0x10513f1313f234bc50e2a50e2625e718c82854f2f25e83a7e4e8b1094665224e918aa5c508b9226829c4a124a9ea0e914fc0c5090e668711528707198b354f0f)
(k 7 12 0x8eccc878977f92782c543c93145498bf50f308fd43d2e3f492ad62265f0f2268aa1e715487b8794fc54938534fc15220ad4962af71722464b030224b991bbe0a2b62a9712f0f58ca42250748c49c89ccd0f98ca5153883991622acd21e8b539c57233487a5c3c99b3319a82c55431915a18c9892efd05b21e82a95c84ba9d0211582ae482ab5220ca7325c4952ead24e3982da1f274bae56309)))
(br 92
(br 81
(br 140
(k 6 10 0x27c55e8eef20a9189f9dcfc40c3c1da8aa0294cfc3b51540c3e762068f266456067f07ca04fe54cfc8aa7eefa381d46954843f06979abb47c8811fa639fc065e87)
(br 119
(k 6 9 0x435151fe91ccc328a396b44eae6550c7489a1a8783ed262a81887a5c651e5632912989933247038e93f0abc74ca3cd1c8ea661f479a4c8e2ad11578a93340e4701)
(k 7 12 0x4552f3fd0323a0caff8ad5c6687cbb4508cb01898809014c6767f931af9943ea862b3f1424cc68c74ca2be650caa19a8a121e4ed2e4ee2a7c99432cd50e7f12e42466c5496ca4ca1315062a7cccc329124bc75020758ac74f950894c34328f3150ca3cc75a2a92524be2620b31284d18e8f74250106548ca61efd)))
(br 85
(k 7 12 0x13b99aa43f4ef4882462a8390d52f71faa68a906f9786f83bf448bbdee879cc9783dc328ab4d9798c2eaa486a2aef48880cbc80bddfa87a5c4cc83d7cde53449cfda6ccc548897ebde5e22a7ed344365ef7778951def712f14d0754a1e1e8b)
(br 79
(br 75
(k 7 11 0x13b7eca43f6020849c4ba5b0cafd246532f24694a4e0e329819074888693b8acfd0349c93c74b6b125e4ee2a1fa534be3a29a476762771d7ecc60ef7112408a0ca501a2881cec8cc8d27129454f738d0c7bc1cfe2525d22b07489530e248ca5fb05)
(k 7 12 0xfcd141c83a667f11214e2a07e8bb319396c869fa829cd1583bdc3291283c0c948fe4a48ac4e0641c7f7baa41f211265a6c9e5e14b2f24e7b41cf20f71541c096a52713f923438ac0e0a50c2631d4494b2f13b8a8fd3b47ec74939fb0598c1dee8b))
(k 6 10 0x329f244cbe1e225157ba442242b4cd99be61e47494a25157baa47b9131ed15779fe3dc878787b99443d0e82c65428b11d77882cfdfe49cfd4347b8b194c74175fb199791925f292661e97))))
(k 6 8 0xa1112ad43c9192e25d4287c943f9de4d8979e88798c55d46ef44c749884bcac91a6ce218c8724628e0b314489728c91c0d5b090e20ff234d83f90551c8dde14f3b0fe2dc144baae4f01))))))
(br 85
(br 94
(br 128
(br 68
(k 7 12 0x11925efd3bc91a6a50a0a4d5235a93b270de4ce6b0f1235a92926a7791b565352ab2993c8c292633be471548bdc24f2f12f93d644be66879ef35319272622b7279ac4ca392f99afcf77ea2c938b5466522333d44e2e43cb5464a1a27179a89389177ac4b5a36bf13646ddef791b1c3f519a9a8621cf751d058d9191de7ec6c3989ad4cc70f9782765f2725f3f048974eb1b236544da5abde4697)
(k 7 10 0x8f23663a6cf724e4cd274d92746dde6b1f28999a12f297b86392f37359f44288f4889131c97778911227309134a12974dac44891648d8e4544e8753dd222749163c8e9224666a763217f271173316f0f136c77ca8429e5f9cc8aa46f748866a265fc9d0f25e9dcccf74581aca61ae326d09a9746d5891b35a452eb9))
(k 7 13 0x10f54cc4a1089a0b274cec2416624161248df29113184933263237c923247331222de66f950a74566621354bd0f30a2c975c866a2b1918ef950a9c4b8ef0de91c54fd48bdc4550f4b854c3c4152226d275a953310e62458e48d1543d2ead1ee24648e0a9143d2eb994854994b5414ad122247274bae612b1))
(br 80
(br 99
(k 7 11 0xef8eac408377ac67207d9a98c9b0a391bbd13150929df234756214b1d7b82fcf54922e91a262af11470d266c8c2fe47334e9173350553c644543e9fa892962e214519ee7d3342257e9b0895187bc6ca34ebbe4701082cf54e43c8741444d4927686bf09d9aa8e2a1f443a0a5fa6e02f9)
(br 91
(k 6 9 0x48c7ca0253c3c87a2a5493b332628aa4622b494e491a2af10bf43cef8ac6487a66f94e9310b9a7c5487be5daa3)
(br 95
(k 7 11 0x26691a74292fd8099a24e91202fd1db0f4cd3a7326689842bf6021fb4708ebf68e9accd3a2628cbf444c3c8c88d276a3c662a83919405133376a2c48e323454927f139a844a34fd80880a327ca353a2244490b19202989318cbf48c8577ca35daa31fa475357884699a4ec8e02f7)
(k 6 11 0x6326c879cca31463f482880c4cca21e328b20222c738cb354e1dea3588b0c4ccd043c64eaa921e44dde4fa2c549de1d632a37692320a91b34918a377c7428ddeed1dafd1de7ec05eeb9))))
(br 66
(k 7 11 0x28d2a4052254adc27495119518a326d3a89788a5292911464ed3a8980962bf0418f251a26897c877a543b6624543bd6244eaf1d9e876a963289789194148ca4ef90b11ee89318829ee9f2fd361625713a44bdddf2380b1c2de62979f225c829f2918a923414a9246ef12d8ea0afd7b83dcc72712e4351d51bbd6249cf71eefd1173327e4657ea326a8c9de5bc3e02b9)
(br 59
(br 88
(k 6 9 0x16a73202109a4a0277c8d6a971de5499aa307344a4e274475154e92ed123a28e4689246b1ceddec7)
(k 7 11 0xc776be45baa4146a563851afc51add3a2dc51afc8c90f4653228c835249544b1dda112bf20e495324d491bbd12c77bbc44e87524e91a753213aa30efa3877d349d91b1d1228cb72d6770118e44c63d25154e87322c4ea8cb7112b5077a7646c70b52dd473b808a3146bf0bfa188cced4628cbf91b1ddad1))
(k 7 11 0xd112e51ae4225050ef20ea98ed1d23989e2f70b99489578847c9c9b2a5a2b11463c489b458e13163be45b8a35fbc53a1a30f12e4fc4496f0f51ae44cd1611a6b2249d4d546bf8087e9df3108b28d7f010879de896397ef17b84d4c607ba3cfcef91a5c3464e1133d4144492768c750d77b1c54a8d633b)))))
(br 81
(br 91
(br 80
(br 138
(k 7 12 0xc6852345c9d4999f48da664dc19ddf334ad17c187719c8795c7fb583fd5c95c3d339d91d0fe4d0fe7d232216624653199bb4c74f0ef18d4e4b51d02f9ec6326a14214c67d09e81a2e8d3f8289f469464998d2f94ece43e9625243c8ef34c0477c64f94e88e9724649a8526a8d10a7d0fa464b134a74ff23)
(k 7 12 0x91c64f91827c8f98c919272c13e67aa723a4744ea5a8ebc6462731d98ac49c818e5f1b45e6225e82c6d1945d8245df20efa484eac672274751fc574284289b1bd35e31b1de31ccd0391c041e242c666243ca5c5df2ed))
(br 129
(k 6 8 0x102b910921572d105fc8d7248cb0ca582252d126eb93fc047c894be5e22951517f231023cbe6029d077996524a53627d0f3bc9b80891a52ef26c778fe83688d12724f87f9199572b1)
(br 66
(k 7 11 0x3e45c93d45d197ca9c29d521947f5c8b968c54255e24340ae3f9a54b190d254c55a2ed08a995722a48a9e50922a0db1532ae497a464567621f2d8ba0a8368ac418e2a0792c92a68d36465352f414588b168c8e3612f52c644f8792e5ff150b98aa330f9d84be9aa5048d34b97fa5f311f3191337fa0a1a479464b99dc545f85f9ac7f14f2fcd1358ff4d17275b3c8eaf01)
(br 150
(k 6 7 0x2e43e552254916088aa4572a711722ef14a88aa457222f3115252cd2a51231568bb4948b0891989952b5c86d04fa0cb98a9e5a2b1)
(k 7 10 0x1da588eda5cbc80a2b230d18a84a94ad113a9107597a52c1808335065ac04d158c6c3462a152d1769392530f21e1b4798ab45624548cbc44652978c3e0214b5c898a55e24cd0f68bb46890f4ce1ab11199988cbc61f01035a67012e5fe2e499962d13f9011f43f962d108645a1ab987c54d33b)))))
(br 127
(br 128
(k 7 10 0x11245c45c5536c10659aae445d3629440a766abf16a5f82d899a6a6c91bbd82770cd7784ea6d7e066957a69ec87329fc8dbbd72851da53825e9eb9304fe1fc891352ba66bf46846cae99afc18d1ac14d85c88d3354d60c6c1959a235825cc55dea1)
(k 7 12 0x424f91825c90a112f130489be53d50a9c21cf9508f10c67ca857e29c7d1054b496994aea5a8d98a244d8fe09e564c7491fd1aa160931142a708721512a9096a2662ef10a3347b11d98a1d427f5cc540aea15f8455174dafde24b49a82dbbe5b311de584fe1fca97ca8572ed15a455428491d099ce5367788954c3582043cc4ca8523a76a8450bbd72b1))
(br 79
(br 129
(k 7 10 0x4ebe4f126a22632276462443f48d4ea262f0112a12b291fa8cced1711b238091d154914490109ea1b2377a2562c110d8c87d435226081966a84a04fe23b617b95d4349d9358bbf602101449941950e43494ab66e7f3bd62b9)
(k 7 9 0x4a5224d512bf25e22a8991b0412f48e028913a4152344b457e851ee1124fd3b195f87ec05822a454b456209d8c9a213b1980afd0b3b0f13457e18e89609355c8246895fb44b97b8bf0895fb4444d154893f4bda2b976844b449fa5eb91a25c9fc68aa5632d))
(br 67
(br 92
(br 157
(k 7 10 0x22a89cfc8089991dda0a131cfd4f19135819ee2630f0ba40cfd4e117a5cbc4c6264e49729e333f12f0f76bf4464f9769034488c9d54ea91a210b35808b13dc92a2e8cc043448ea16a28c8cd1b66b15408b12154a4c50112ed11014c4cab1131b0a9e43d3f8ca85da7f)
(k 6 8 0x1deb1252345ee244d1769632d1628088ccc454be5daa116229654b45da0ff154049894b2a5f2ed5089aa24b10fd0da8129535809fe0717))
(k 6 9 0x47492c5d0911777c043f50d7b93a424ef23a86aa56214b2d253038b9290892a652f70f244c04224a952ac676b514211a8cc3e760f1449433b3bd62c7))
(br 61
(br 139
(k 7 13 0x2d45ad1c10328602892c5825c95c60972588850b99a9daa15397c609724e8a52d44a5357eae602405622d496942b9768b9142ed53c3c509294056a2c4b526c91a8582214688d1588fd80c0ca15c9fc40672285820ed98a028ca8572ef1a25c8fe43d3f1fc2b8fea1808b92329cb4452e323fbc4788b968cb49f90f1f28ccfcae3fa85dabf)
(k 7 11 0x3dc2c573030d14056a2f91a202893b49d8c9ee194a11622160246542b90cd26d42c13fcfc1fd4231e0220268a3357769191fc2342ba6cea3fc045c885809a246542ed9f8a10a18a844d260ad110a508891a6a2224a19ac05eebf0c7344a140d620ff6710143512588ff3f147359014488958c0c57de28a942405253453d0d18aa0b6d81bdd822853f1a23fa0258c0d72ef))
(k 7 11 0x344a15f89b9de811fca76090329573150a5609724fd7e2645c97e81508b930422502358febf81c043e4f13457e5c98e3c4d12e65a20278a321fdf2bf132b950bb4345018789ac067e11268aa5511a33596835a3c5c9fe0619a892022e62b350ae3fc8c4059a5cbb542b1))))))
(br 77
(br 129
(br 91
(k 7 10 0x17e911ec8a90584891a443be47337884f5225ac8c48c54a5809474cc508cd415228f2fdf29d26660894ccd3a4248bc04608793dca5220f28f21c3c93e7b5a8d110d48ca42b501489094a53b15094c35015aa941dea3ca61a244319e5171333c9232980b04b6b1)
(br 145
(k 7 11 0x3348913ef70a14e8cd808378914fc05eebd09f0f27b808d113ef1405eeb50e23f87ca84d14e8d17b8b52663f87f529bc1cd222456a9f80afc478b53dc404a11ef255aa3c1e49748bbc809fcf61fc4965280a4424602bd24a4352584941525251223fcf602cd21a27acd8089117a4abdd3392b04de24446ca51ee02b523a244899ea1a5b48dd653b8089b9ad3317af792b053eb1)
(k 7 10 0x8ca3ab5202465debd0a13462a58a02bf1ee8081b65291588f70899ea4a84ac44492227a8ad1c917cc057a4ec4dea67c87b0f7592967701119aca0a3de3a89086d1e52254718eac5829f17a5f892afcc13462a3c492ca45ab456210e66af46094ab507b488a55a9822259ab10f9294d63fafe0317)))
(br 145
(br 123
(k 7 10 0x12524abd05ec94a18a850cc60ac113e24a50b062af117e2c41a52e4fad60ad103a8c613f4982a857e276c1274828c6cd5889f13ea15a8b522a8f0894896a63afc50bbc456be27491779bc488399ad3220a9144a7d7b01)
(br 153
(k 6 8 0x13ab72f4bf0a15f8bf27ca15889d17e66c044fac57a730bf304de2c53e7f2022b52a30450b445097b015f8a12f53ec7)
(br 99
(k 5 7 0x27433543010bd479de17b013b57e17b013b53f4715a528b5214f62853e7f)
(k 7 10 0x7b0bd4e882ad6022136d58d1c4fc6fa38b109150afc2c4509ee8eb513a1c56227c6b80af4e6202a122e284debf10d13f190f64fa862a0cd509ec50a7e02c13fc9c2c45ba142fd632d1091df295887fa5e02bd358284bd58afc6f0c12f4de2525097ab15f8ed25a5097ab14f9ce8e11780a849ea5245d0520aa18a85fa0aa180b04ff1b))))
(br 153
(k 7 11 0x5f8ed63c64284d163c545fc1c183539691d3e48ed4d4223b535e85fc54b141e769f0294c1182bf9d9a47c9a260a147c982bd45adc608f1344b1304c78a8bf2c43062af91825f962f196814b158091b455a2b71014ab04609156891b80afd0a2c427aa5306031b262529831d16e609250ea31d244ec057e58c55421630922af90898d82fd12a18ac057aff)
(br 65
(k 6 10 0xff08aaf5ff3f1825e96e18258cb45a52980af62e1da5894eb702a69758cc602bd7fc6c3fe02769151ff015e9173fd4ec71de2d48eb053ef7)
(br 57
(k 7 13 0x465159697b6b119508b15e9ed070bd3d9831b0bd304b11425e9ee4e182a1182bd8dd0c2fc80a52c116280af6375317e639da08dcc6a61fee6bf808cd2d5622fca72d29ca6a94883c35254c4989ee8eb117eed1db5396915182a712594ac4306a64a527378bf2531b0bfb1c9cf7015ec5c416565ea7e3b5012028ad0d8e16280afc18e2a80b042a73180af636ff)
(k 6 11 0x2025fa7c9dadc971fec72767f90a2fced2c46696301509fc284bd8aa76f718e236ff20a5707faf6366b808689225096b1b22e9d95a22ef15ab1dda588ff16e46dfebd539ee63))))))
(br 69
(br 91
(br 129
(k 6 8 0x84a4456aa4489525293eb914a54b445f8b92046f4d54b0120a2b495549e220471122ad252957c8a54545fbe6029d)
(br 153
(k 7 10 0x54cf4cd182294a976cbc2530d46582172a5768a92b498ae4d18acec3c4d176868bb5015293a690ea1c50e4050d46453cb4529f24650160d5ea6152ed318b93c425e5d33632c122a52b44608c18c8bf8ac0676851f2335824e8bf13ef930602bd)
(k 6 9 0x3b45fa752d0fe5f93e4056b3b202969015ec3c1a57226843d0aa5808a92e4951a454a15da4f4cd414609525aaf54e631529d842a36a5808a92e4d104a8d73b52c3dda214bd05d87c654e83)))
(br 79
(br 94
(br 128
(k 7 10 0x7b8c13e6672f1fa8ca0a46440cf7279d88944d192663f6a6224c71b97d647b91b465159988cd4ce6235271f24ce2b193f6261338cbe4488fa3f5723f5132981d1c25f134489989181a5f1345e9a0f72798a2b351438a913456664f636ff)
(k 7 11 0x46607690c682a064d62691226c713521298aa5ff3304c4e31944a748491915b1508dc4e628911942666f9549271fe3e65f335c89998ef90f6449337ca2b195083e4caa110598a249789999513a3c6582a71fa4ba2af7))
(br 129
(k 6 9 0x274f74048ca027ba841429129602c120a9a8584a1a3c4c40c14fe2947ec5c8da1c7ec4c7eafe020a4a86b0c568e52ca5eeb9)
(k 7 12 0xf156afc16af79db444486514b192254ec10ed4ccf7979fe4cc83bde76b903289dc4d058c912a760a1418d7e2c28cc4d0530482b1cfe11a7eb04b92fe022031310e82c64a391b82b04c75382368aa3283ccd0e1944cdf23dc6626b924e99afdda06344afc474ed98a2a2a71d0c6ed83ae5eea1)))
(br 95
(k 6 11 0xff0d143a743c65a2748ac5e063dd7aad063a6b15101469fa4553351e327ca74ed438890c6819fd011f20f6f1879273fbb62e1cc76a028d18c4051a31ccdfea1)
(k 7 14 0x978897f887429053fca5139669ec319f21333183dbbe267ecc4f932852cbe328750ae450887a14778fe52a84f64cc3da14a17fb04549727c8f92e4a943e2e1f287978a92e418d130108298d130913d8aa2621e1ef97faf43c4d15a8a143cef568b50895295a53cb485043ad4a580a843e54e28602bd8b901112a7043c0542b507cc5542ad033686a715a50c55f22273580af5fec7))))
(br 91
(br 63
(k 7 11 0xed4541e495549433d14354e5a3b5019db344c5292567654c8bcc52996942b1142214a13b52a1198aa860a53ca4a0e152959e9a2852522567a8391754da32d13d78a72a158c6c1a2b12565a2c50a202952c54208560cf43450a50ac53f3312a66905152cd8a88693e509a3151a2a541d6303)
(k 6 10 0x53cb550bb450a32a7096a44a11de35aa5da1533d2b677345621533d0c13e553195381ad523e4a92d542ed27a66a9ccf0f0809a2246530f23a9d8ef91ccd6303))
(br 79
(br 99
(k 6 8 0x68ad49a93b3fe86b11128c84c9127f2033558a141e4fe7b94e4b4344ff1d58a84609423e48ac6509449294256244c4ca1242513353f491c6602bd)
(br 94
(k 5 8 0x2c50123226602c10894e8b9425622464a435c8eb2c1246b580c0c5887ec6e0297)
(k 7 12 0x7f162972464b652f71352c4fe2c52e48dee2c4a71fc58a5c8a91d3b4fd83bdd421fc9192f011293fac42535357d233f952f781ae42a5624654e20f3b48c8b844932454ee53e5ab191c6cfe096a7f233fac52e26648cd7011de48e66b181852ca48390a81c744748ed66932f23a456b20713b9a3294754b3b107525624cd494288d1531d5090781c8deec1)))
(k 7 11 0x1173fc508873fd2eb50a145d1e2123590eff1a28ba3ce20999aa86ff3f88dbfddeb110f5c8b9978b114ac18b844ae5fe10f608b163c5c3bd12152895c98eff428c111760a2497a2f195083e48987cbc44898c0443c653d8789ebe47ca022c662894658f170f99e81530f988cd8abe498c246392f06398d0e1e3be370144bfd7aa7))))))))
(br 129
(br 73
(br 95
(br 157
(br 104
(k 6 12 0x10d0b64bc667e495019389b16294a03273fefe5307f529190b6971fd5c14b117b85cc14f73fe2b430529c47f1668d88a3a456330708aa5282cfc80a5357608fe45adc2751a4a5055ba32a3)
(br 69
(k 7 10 0x56bc69a1791d27150c460e26b257cbdc234b7aba22495f24d456c45057484d69ef98cc54495224447122a9174848912ad788ad2dc43d5a711432de2a7ca457249cb760ca492a52167113e488c1e4e43d4f55ca341e323e55728c4e9425cc1e6a3056f01)
(br 62
(k 7 8 0x11921a8e85b226749c62220ef115e51b042766a4dbe64af70b6519258894128451b06324642bd37257c850c957154492c45d31509ac95221c491748579842dcb6915c851a7474a9438ab5e228c579475d25d8329)
(k 7 12 0x41c60a025cc64899114560249e1a3a60e22b015b8c1276325b1ee3e4b9808919483692e2d947190c124652b7a584e9c44e90151a04204b6a10e97ba024fe52919a87887174a747ca4448b045753a608b33fa85361fcaf3048aa0294a5d62106788b1368f9464b983a5c29a862e51983abc8c8f92dd19b089d2b4b7a58334fea120e7ca447ca766a0d2b325cc15896cc325))))
(br 127
(k 7 11 0x9ac951f1fa43468c4c504d13a8d1304f95b9fb1f2dd2c1a3138a91599a2c14960cce1a48c910589e666c19283c64b093e4e922a84a4ad124a4e5a2c11f2849a2918fa6c848b7588f916c344e23f572971417cadc789f23e612a38f96728c82d0def2b)
(br 145
(br 77
(k 7 10 0x1113a4c1182838fe41d5f01182578fe4052341232445077c9152bb29608a09c5d27d1d22747f508af588509d4bd16f29488791b54d1232960c9474a02589052f5230901232941582b73989113a36a3d5ed1)
(k 7 10 0x5ea53251257c90d6083892351749a225ca380a349485cc057b19146309a228e1247d079a9072130193d6c304e93e86f9289497b51848f74a494a8da25047ba53254266a23d57212929098fa5268a8e32274b113b2912251c2420b3f51b456f2b))
(br 91
(k 7 13 0x7887d608b14561268c7414648a1f251830d18259c7eba0da9156ca415b093452220f093e53a2c582304f91093463f051f259983292222e4e93e9070915696315849a2494b91f4d160d7cb63e494b0448973090509225cc560a1f652d151cac488e93e90712315849a21198aa527d25282a3ed1608e93e4c122a80c241232941582d139a6c4adf2608e9344c123280be64e4060e8b)
(k 4 5 0x41c9728c9b14344929608bd4760e8b)))))
(br 91
(br 130
(k 7 11 0x2cc465731501fcafb6dae3ef91e27c8b9608b98aa2c4a4569d25cc5656246ad0e2292ad48a347492a2cd72792324da0e3f0923a93a56918912cc48b04518a37788357c8e520854f646ef15791c64285df2b8a90909150c54b3172c109118248ca6b62ce923052a304b35cd2c244b1a488ed5d458c879236121228d94c8e3ed1)
(br 120
(k 7 13 0xc141c748c13e67a838a11669d8c9295696c465072b4b64047519a588cd56ca4f615b292663a51d3e63e122ad94d2c2c4b641e7a41e024fcad94cec5793a1fe9d304b63a4cd369073e48f91f94c8d229b29c9483866c955a464e925494ab6963350123e91ba49495e952b537090252ef87cf5074a8778e987ca55a8b09e9d44ac06462a4afa563a12d4f6469512a7492284ab652d1)
(br 80
(k 7 11 0x9b52cbd254608fe873a43e51d8fa8c1cd3b878f9466963e5011f28aa46e91d243c64b63a47c92374a743190e4ab049ea563be32a33eccc1d3158891f7c8e91dea38c858c447fba61e4551f21e8f9373d0f98f89d80a545493ae92c495a764eca6a391c943be3a3048aa8e321d48fcf4953a4b128e46d1)
(br 70
(k 7 10 0x60ca4a307160b341deb3949f2e9119609f23360222b113e4368913d9672974c3c13ae93363228c38b347fa1e8fba44a99a749864a19a5ebe448946e91014659a4a946c13e82b49595aa4914044ae2a809fe1229b4ae3ee984854a5494952e91dea6a8da323)
(k 7 10 0x404e92e4952cc8ca523d8b13065648c95ca5664ac2e4c194d2ca7251726089d2ccc12d9f4549d25c8a925460ae454bbe522ce028b1075ca0241dd23e894b34e92c4244a9304b194d2e4a2e440b049daa63283)))))
(br 92
(br 75
(br 145
(k 6 10 0x43c1f64a4c9a2a32cc878549de4551cac13e779fe5348899878588ef6891499519ac28e323f8e928c99146d1778849a2b14a4e27b0f7404b118cbd26a54a33299285eac50584854c7cff3bda25b)
(k 7 11 0x496332921245c1494828df274c7d3223f29688b69434b132f90a3a08a368ca63249c5ae53190d6284f93dc7c28e32122af388a4b45297ecae0b471a27c87ec365214186ca494c061e10f3be528710f3590f3bd0f3d1014a64a4c9a2a38c8fd434266c2a0962ef061a0a2b191de45632d182cec959164c9152131f82a1eff))
(k 7 11 0x19b090e250d198a9828b0fd4896248c77a331568982a3162609a2b313394a02406467f8609f494a028b51c3c549fe0a986ca5019d93b57827e962bcd615e6b66c8c878fe4f8cd57cee324a4245ff1f3f4424d157c660a831253d9074646697b252d88c8f67f10f48ccec1276a9598cd0f63f9052be82cac91a333b2f8f9439f4464fd7ca4699518f928e77c55190ef4662b051fe80c3d16a1))
(br 96
(br 104
(k 6 8 0x11923228de31d11a28d2f291464649757cec4663e5984a9bc94a328357c144a9ee23d521e505598a923454c7d461528ca0d5f231e282966ff)
(br 140
(k 7 14 0x1e50524acd91a3c3595766a0a2a54120273a39bc414e211d4f5593ca262859a5b9986b3364a285169f0974f9018782a92e79414ab8cecd9185b25e8eb30fd3e88389a0a1f451c83999c59aaf04c95542284970be51d1e5b28e4ba1cfaa3)
(br 80
(k 6 8 0x44416e7b1d41441c9b91c947c923a48669464dc8e4b1511d415e24f5070ee9e9ed2b10e82a6df31f21e1e49533446a8c66a6e4701)
(k 7 11 0x10f117050a3ae859c7666f1095ca5e24a49489b282a98ebc5059ea5424f299188d254959c428e66898787bce4939372982c341665187cc7d294a87bca4e28d91838ca61e334a91521bd364a59a9515e235467d78c943c8b6519070de9b15e1675983c9452895579474f468af24692a5c791255988951a361e0aa3e99a8921f3d26c4960e49e7a27a6f2645899b254dc8de301))))
(br 94
(br 140
(k 6 10 0x92aa420ee957a04335f244c8ab355204ed156657ca4505f291c7dd2710cd4484ba1d33010e94d86f4e8829d23cd05252652e53d0f51c8aa7d164547787b3f85b4fc8c3c89b1ecfe3394f45acd9aa1)
(k 7 11 0x9f48be4424f91c6464461f250f97b9112c52e122f92270982ab441eaa2a64a4553d21c2463f0523e89a4a247254dbddf2a1083bdc59cce22257114b81fe3f4144488a4aa12221f64a47e129791891c951112b49488ced6658ca61e4ad2748d0921e91ca43ea131f82ba493a521d25891297136449d21229b2259a8d16274892a7ae966a864701))
(br 102
(k 7 14 0x21b0507b92a02a124650909568992030944bc4588e941454c65062a487ba51a212749f2812c44aa65e2af1193884a53b3295a4ece3190658cc45521851111538c64a0a230f7490f21e19e468980886a4b2940484c1562425194041c5054e92a7921245a2456880c2512b17887f22c33a1e871158cc1542b3)
(k 7 11 0x25c2b6324a5e24b9292c60a7f0d64b9e22660aaf07f0de2fa26a18c87f15e3fca5e22bcaf9fe0a1c46d1fd2f470f2589d22f835c649b3386b0b18f96d521bc469531f4b9192a44cc155f2312e44d1f7884ad1fa1a5e0aff)))))))
(br 77
(br 88
(br 145
(br 104
(k 6 10 0x37a5c0da571bd3a57afc3694251adc4783aa3cae23cc647d571257bc6c7ba3cde3fcaf1df3323d6e56c388f34747c415094368e4fd17809ef6d15ead8a321a80abc73a3a3e405257bd7cf6b5)
(br 90
(k 7 10 0x1433d1ee949298486917b1150c948487b49c2c8e2b794c3411f4747d6e44509434e220a94cf482c7d06435de1066d1ee58d5f56e3e7b92ba445d5d16e3dc953a0de891e4489748b8ea9d9e91b1bc7b0ea0b4f2b786842506424fe48a7c9a9079e9092464a6f125ac88948925849ed7b01)
(br 76
(k 3 4 0x405e2c1142cd)
(br 55
(k 7 10 0x9116e66c7c6689bd7e4af724a9b880b34c1a6ccc4895e12301122e95f99a750f1928bf7484eafcc133603171252662463eb71de9ea0292b35e22bc36a457f290e984c143bdd22827533466a86023a448afc74a864abd)
(k 7 10 0x4fa0c4b9427b13e23e793a56e750f21e59a5f86d122651e5826317e5087b74af42457e2dcf22dde3292523c64a28c912f40db2548afdd21fc32a447916e4a59af117a4e93d0c67966a843ca82335424580c5c9289f1126380a0a06580a5d7a15e831e56e18c9f2dd7f09)))))
(br 139
(k 7 10 0xd13a4888bd336033708374c1441c41c7dd220f1f252cd3064a2941bd3ab72124a4decd80bc4948b7688a541c5b20e8fa7a83748444476b6b73d9832992852a749287b4ee6abd06f4489d21e0e13b2ea458252cf602b51a222a60ce460ca64a1429dcd49e942a51226093ab78089ea6a96c1c84922891014ea94416868f92d38a020b748bc52d929b5d2bf)
(br 127
(k 7 12 0x60afc59982f10e95e925609bc60a64828975fc24928890f638913114261a4ad2522286a4b3f295d2b51150da975f90d4749d9b60a434a0c75250adcae1a13986a7a77cfe3a1ee4a8727b0521a92ced6ad1)
(br 91
(k 7 13 0x4ec94d114194a1248894ccc3ca532560afc4a63e476661828398c7b09d748f660a0f5320f3b23a306526f92894ab4e940612f10e98f8b33068e3a6121b4a368c14494e9969370e94894b3325b47869250e30d13f369494e54ad18e8c10e93d9834747e0a0713cc34e913a9b8af418e94369a7b2021a46d1e61aa50529c61a0f30d80b0652b5)
(k 7 11 0x222a13c4bf0fe77a644b97ed11353be3a06d869df1d528afa6e7f2fcef88ad44052511150a024a64a26676cd788b330421ac13a68e994260a4941832992a76915f84a602749427b2223883aca6021d5d2475421ed070f238b064b530f683888c0582434e952ced6a9f)))))
(br 78
(br 91
(br 80
(k 7 9 0x2d53322a28c1bcb5acafe470116617f172d60e8a88b96b4722f1f0873391c641e30141d158b90522f151df2511f9296a3ea2f0191ba42468e8f8873e887998bf48c99a1e4a0e92fd2251c04519fb1f0e993838c6501a2cce2ef9)
(br 120
(k 6 9 0xb51e41ecf948e4a48dd2911222d64656e2f011461ecf941d23488749b4255f291a44de2456b1f24a83895495f2404ad4082fe0f534ed232a6919bcf24952911983c5c92c8dd333)
(k 7 10 0x1238fc1447e0a95247250504e3255fa0a4650540be4122cd9196a24645df2915fc04504a095580c5c3895580c24266917793340c964622e910b6379c60a0f940c948b9234ee2a495418f892a335150666710a55562e4cc792448191c057e092a0b1fa08a0c8e52711072962e1e47191c056ae9)))
(br 127
(k 6 10 0x1422864af923e92bc447e1210e973e4b392ba42472574af43c9e27482b32323f4174c951d1257490f095a859c94439498fc748fa2e43c24a0c557ed1)
(br 145
(k 7 13 0xa114247caf68acc11e3fc5d42bd0f780871285d23dc749ee8f1eeaf47da2b51525094108999c043fa66f128474b456647c4067a949acafa3ee9252f75a840922f913327894a94b3a092240ba4829d27ca8422666488af2962e1f28924652244eb011028d9292bcd68f9297bb457e0e2e919a41df223dd2a11422245aa46524785fa8444a4450912cdaac057a6f)
(k 7 10 0x7c916a114268ad43e54214a83ccde22d60268afc41cde20d051078c86f415f24cdd2a15e9013a426f473d9193a54ad15a93522a47df21f3254cd35839bc8c9e21c5d2204334f9278fe6f808278fe6f68a957f17))))
(br 123
(br 127
(k 6 10 0x10d0ac9d27b25ceb2509792c44295e2051c94eaa17c825e4a5a9d5d2234b5295a2bf0a112250c95f212e546472574af48690d688bd2fc54bc64a445493445ac3512c1)
(br 145
(k 7 11 0x2a478a640ea82a84de68afc4c8de0fa46a66024a45f91a630de46a664a28caf1bda20ded144b044b8911d24c9fd42234a10a180a6424438932c1468651527550c953e222a11833d1dee9056a45f2749823e47c9d5432508d4884cc1d5e224336aa7f50c04debd0897894925325889413c511749252247506f2bebe7b6882364b6d0f24c91222468ca4fb5d1333d12757d22285d22447f4c87b44af602b5)
(k 6 11 0x50af44360ac120274982b50495373fc45423bd825b454a6e2024047b44a5311af9fcef5a8a111150af421b374cb0492891224a145afc4a5e280a224350160ad53f3b)))
(br 128
(br 145
(br 63
(k 5 7 0x284af12952afc2656a5f8508a1378713dad5d2089379413da859abd)
(k 7 12 0x4cacc519a24f94a1674b334a34688d4cb04bd051c5cd152922bf11f9289eb44918b87b093959b693cf29f9d8c12457a11ebd4cad41e466a4451a856e15ed116e68a4451922a15f8a111a1bd7e50a457a28c48afc5eada1ee1ae90e9509321ecf21d27b0f30748cf56a7506f4259a344991173da8d8224509344609226f5f8bf08c9b45b4f93d0e73337b357a1427b17a1233d3a9bd6a89))
(br 139
(k 7 10 0x2f4cd16e08950b357a28ccd60c645b982f10b69b84d50e37a26961e43c933073049a935438de89112a59e8751b49ac1ca5225d2b50f22bd4248a2a204da2849128df21026d3e43c96a51a94d62846d0f946d0ea53f85a8349228f50947350a17e97b1116a51a9512bf)
(k 7 10 0xc10ef2227f50af43f87ea32893a622b50a1459a21d23c913115aafc3c4f25095e14a66bc582304cd07b66a857a244ac9379db0474c456a0489aeb2c1294509225298217a8b44c441113c9ad6a1f2609ac8945ced7e9f16a142b35f8bf336323c4488f2b52ce52b7)))
(br 68
(k 7 12 0x12250af4bf304788cd8c9051053363274a857a20e6f5a874a944666b0728d7f170bf748a52d5e22fc9cad5a24e48ebc48ec158212251afdf2ff1e2848a3415a22448ca8451b457e06faf9ded15a88c9d3515e92912a8297e1ed475123a2f63282a842af194a4decd60c8c508919fea16888b9a2a510e688489bcd1918d17fa2ea15f8a10e248d43195e92322c9d9fe9193b48e333345c9694282b458315)
(k 6 10 0x88a8482bfc464e950b3482a323e519233051238cb3542bd142528a516652a8646284528e907992c44f9344a550ced0ebf))))))
(br 89
(br 91
(br 88
(k 6 9 0x12495c3c809424a96c8d9fc2850e4187f1d29ea0cb7330794f9424e92347434ca43f9852b2515a748e92b456a55e22547f5fc241fc43c3c21a9e8ff3b87a0c8e95942a8546d1)
(k 7 13 0x14ab911b46916a91522fd4ad10c268a76234f6a1123246b9519232fd2a26651c8d4228c459a2a51d25ca54a13fc04253412770108d0febf92899a83234a505378a6c8d05848bf4a505459c5d247d0f2367f10194c2443d9a749462527b4a8ad46d3b3fc949188d9487f9dccc948e954a2de247d1d20247c8fc15f27d2b68f87b879464ecad1e31b3fc949587f9dccd429d))
(br 127
(k 7 13 0x4245f942f911b1ecf9439325253d82bc43f57e3f67a2a29782b443e54225c3da85722850568850be51120b09152d144c5417aa17c8a124709749094745fc94829331f7887f2a51524a536128d264469093f9fa7b68a74748424892d9dc4ea0c731093460a879ee8624a6b4b86f1d278c9478a0b0921e82b44fe25cf121ed15492341492bc5deb1)
(br 145
(br 61
(k 7 12 0x28cd10d15196b1f0f228d425a8cd3451a1a2a3254788f2991194cad45a9468d358cd11a849a2a31d251ad5130110550925504b516b017484a5e243cef74c95096693f2bd1f12987a3e8d68a744249993925159609469977ac45e88d20e5c8ef2b59aa192894bc48d84844c056a7f)
(br 79
(k 7 15 0xa3051ba428cf301468e29d2c44d4b19296a109448892130780a345c8714e85ec251319146efa596c60888a24b9146c18a8f90e2e90f2f14e8972d460a34790f2449834d1de93ca4106448f246cccc23e8e92e56b3b17242512bd16a465465ea66022f49da525e933350ff271293f946ef589ac8c85b788a13062a17a7f27b273bd621325ac9c3f8b593bbe031b)
(k 6 9 0x10743c2c5524147546c7cef0998c84e96c97468af25d52779ac1c4958f94123ea13c446b453a2a5632b1014a45893a50af4ff1b)))
(br 79
(br 157
(k 7 12 0x38c643096ae924a5a8418f25f9ac5b99bc4749720f67f50983150418d6334b73317250c941e4a32589735a6632232cd788448f26b11a9ac957e172770a538afc528fa4f573191d3115ac0478877bc5594d5119287792d32b1)
(k 7 10 0x89468898cc24b508aa528d3bc51a0f19a584e8cd80c648092966bc44a602b5b59ac4c8c12c4de2c47f508b10892c612cd7882327594c056a7b0b594a0a9a85c99b298c874a5c3c67b3525319b59053c44cc6480ad4f71b))
(k 6 10 0x8797f333443a6223e492c4542444a5689fc4d56a12eb507b5aa263244499a246b8788b5f8b52549716a334bf50c449b8d18797ea53f89929497445df011a225c929fe6a11168c3d521e325265deb1)))))
(br 81
(br 91
(br 88
(k 6 11 0xb521eb905293b5b4dae98ba12252652762967b010dae95a80e95861a9ec3e773320a7f68a0c688348cae940482869968658eb44f6a1)
(k 7 10 0x17eb92845c9425a9ec9288b2d6528b91916b3726ebf43e76c11098d91f424b53dc8c749521f45fa05722e452a0cbf6888b88568c6c215a27b508a11a2a5142284b9918b526ed152c6c2e5f252a2c68972509ee027f08192a3e4ee020815fbe50111f2057e3cba4fa2fcf14a8e916b1940474845cf71f8c875236adc5c29cee032322e1f63245dd315016c538fdb5458b88cccc7b20b2b3ebe5429d))
(br 127
(k 6 10 0x78a127cafc2fdf2b910d9cb044251a4b509102509fd725250d60c5414274a357e9d02764af929a4eba51a22d5116aa95c8a90fa0ea7d4a94244a3582f7142265095c9521e2992d5deb1)
(br 79
(br 95
(k 6 11 0xfd22c26eb98c8424913066b37469fa6b0c140448ba51af71373589a9ac8c9162e1354662e6b848c14648bbf516891121ad0206b40922e9469fa9d)
(k 7 12 0xf12642b477a25e2b11233e515409234ec8716e021fa911ee4662a812c60a20446482a471f84a244c86b92bdc1f436a66762767d4249991c0448e4a07fa8c8e12b14b9292324edfa2962e1fd190eaef91c056ab912a2d5722e54b3c45cc64265df2311945846c8d321fb294ed231fa3be46b95a9ae0212377c0562253053c5192321ad1b230f18085b1ee331720a78a2d12c1))
(br 139
(br 88
(k 4 6 0x101284b52362e4b5344f67f1d2225a2a9)
(k 7 13 0x28414a81749a222d42bf09da057e508a13d89aa850eb907ba18529fca92366e2d45a97e6b11a205fa20cb55c919609ee3e890225fa83246408ea1fcf6a107f508a120e32875c8fd1fa9ec644651f43cf64650e0f71f4d51a896083f83e9ed13350f7191a244a34528af1fcf6fd16c52a7a2b6899a88f90f9aa96897ea1d6a26a7f07c9fc8940a2c5a91a5354a6b5fc042944491a23f3f8c9fa7b5a97e9d))
(k 7 11 0x464fd8090f202991fa87b451258b0441444c667e1527ea24b187868c3c8a9f2a11013e9014648c9b53268a5cfeb907f4d5ee14a88c3d3f1fc22652fd11944cd60258ad45089958880880c24d18fc642244ba0ab168bbc285327f5c8ef46501141779d4892022251a8c8b13ddde991017785b477adbbd12d16084eb4480cd44fe024049d8fc656b23)))))
(br 91
(k 7 10 0xd19e8a52b5d30f08cae53e172689233756c148ba76bf16a4a8b91065c9e2cd3a41733383982bf4f8f143c6f1d33552c044557e829522330515a92902bf7c87c8f994ab483a55e212af122a7cafe023e42d47cafe2f0114a123057cca42569182c55d29d)
(br 79
(br 128
(k 7 10 0xa53363278b043f93544838a648910e66a8632bd26a22e8322e4b9ac7921ccd8cae494929ad94a2e44451e3f5726b60892919424b93a66b1783ad48da0e224c1267078891911b59205111153591529a0f359d9274d4609724e90744ccc224915e9ae2ebf)
(k 7 10 0x23274af4788e9388e948883bc666bf0e95087ca841fd43195e866a8505465820f99ba841427f9dc64778a13fc813fc1572074cd6b648a67170d6466673b5fc54508a12b507225e20ad9292583a8449542f90972d444cde22e95e88920ef11422864af90914691117a7d244e2e95f851e2a1854b290bf898ff92be572f7))
(k 7 10 0x5096a7b20e6f142255825e83fbc4a1669071ace95ac044d55a4449ccd54226aa1808508f940c647ccd53a037a44fead0631bcfea1083a1c839bc37a254301107998fe3e50743a762e2842b4de112a1318a146bdc849d27c91a7ea75febf)))))))
(br 89
(br 137
(br 85
(br 99
(k 7 11 0x3c425ea18abe422443d2f8aa85f2224992d4a180cd445646948a12fc455432f7c8509e450a248525e9980c9c78942849154993341499be53a3c4f9538890fa991a29d2860319027230d765ea17c92f68899344a111268c4602fd1d2788931269913d42a9d62ef)
(br 69
(k 7 10 0x1f329405331054cdf22328892d68ccdfa16a68c147e8b510afd8cc6d3380cbc27493c04eda38a13452634428f197688d809faa199afc5293b76868cbd2d1133b998d1112bd1013e66a76a854e17331285013c5270f1212854e285daef)
(k 7 13 0xa48892857a9d0bd1df11538978debd80ad4466765f8274b58cc0480bf65e20a88c0488bb4344ed4449f13abf8c8f122301222ed4691154d1c7e86696b1980cbce71b24e8c9fa2c450bb492a12285da99a4d5224c9994e76a148d142689de3b4a73451a9d2120de8968a6610a469ddda49aa4b64d4ed19aa7162539db2d202589334e8afa5e8953af4e70f)))
(br 127
(br 141
(k 6 10 0x4551f11258ccc95a7aa73b4222894f54e76ad46889eb45fb050831326f54858cf5def11a2889e22266a304d14051a304d17eafc68a42789313c6661529dbc5da15d44cc6030f)
(br 99
(k 6 11 0x3c50f0834e94e4994614e68c3cd6284f13448d115509e2538f168a4c5390568ac4b73b2227ecac24e6620ac1344f18a887cd6028b)
(k 7 11 0x83cb4b5276f10ed29c931d289968539532d5a88724d7e41de28b14e5a95778a0a1da58a0a78ced0612b50ccc8f92b99ad66e2d498a02909e2ed9191f0c7335fa8c4bc3b5013b97f4349901454f64bc346627b1da688fe4bd1757202bdad87c9e2a925b33242ed9584bc5759a7b5387cb34b92a5da1314e9eda25b0f1768854d62a8b121538a78a95d16b35808f14047ecc666404f176a8e770f)))
(br 145
(br 61
(k 7 10 0x404c109d3fc240895e9427f80ad4938cd305de2d8bd13b1f398ed10150ad4ff0f078b0478a64d149894b453a13ab51272360e424938ca644c8994eb46021194685f99b3b3fa849976abc769013c56a142f916a3b543019a88fbe4f117f0122250932ed20276b451a1f2849098093f425db478c8993b5dea3)
(k 7 10 0xb16386b57cac3f85a9a301274ed1a24c9ad5e47c5a8b92c5da6896cab9ad469f0a599c4a5e24a5018489ea56cd7696e1e23268a0c49da254bc4849da485015c84a8faf16083ebc456c15a25b579193448ca0e8488fbc5056896c8ccad8e93))
(br 79
(br 141
(k 6 10 0xf110734519a9a0c3d8efa9d2c688d14e962bf0ed5a911142ed8c88896a68cede21be0a3c50520a8c8f15a8acc14f168cee6e7f1fa10b2f44602769015a83f912d121268c460a3bde227468a257ea3)
(k 7 11 0x17e7b0809f3193c5079d878a0a3c64a5ad7cf67f0789c52622b193c48cccc4ead43c5263c53ad19d92f414f11074bd064cad4d61a3053c4789431513268a743460a265e25094b2973b5ac045c93250bb4f6af1013b51f1e25fd1cf613268a148d3bc8f8af35d4e962fc5a86b68c644c97ef91015a9a3051018cbc45a90168bf676a3))
(br 73
(br 157
(k 7 13 0x20f1919a5f9a283bc47792f3be327888cc1d7e8b0fd3b43e9db015c82e9f5822cb07688a93051a304d18282349520e8c9f4b6c104ec64a9418a92db45e24cc464f15293ad15fabc25ef93f4ef8c94b3460a464ef7885091545be57ec708b3d8e93e50118e9922a949e280a2eba3e5013c47ea032f1357cc1e661431923250be52117e66c042251966bc5db0f)
(k 7 12 0x60abcc71f277a2d2b15f4b0999fcef4586086568ca55e52d8ef107f222ef4585b425454e4a28b92dc9d2b0e268a3246d2d5e63c143455e4ad8e49d15057a6663d0e52f11298c88d14284c9cf64ce0f0145afc202fd182a9878bf20ac72122e4a92c4a176c3e561fb192028a9453f64f051f226719809fa3460abf054ca5153b4e2454ed509824c53d2325fa15152135b80c3d172f))
(br 151
(k 6 9 0x82a6e5fb0476a022fce6b5080a845e942735a868bb5530f11b41a6e404b113550a9ced87a8c7e850c64fd80962c726e2861e4d48797efd0a7428712657a50c660226ea12d41533b285a30f2fdda8b)
(k 7 12 0x284992a480ad4528b59987d29c29d01309e254ad6367f0ef58b1c2d4d19b8828fd8cc067e3e4539a2fd1117ead4445fb053c63e344a72327e92c5a9a2a51f229cd12d6033587a8c508f9528ef13d455430f5395f1425a9fa4694a9ac3cbf80a2c284a95a8b53f8b5284ef101237195090768c3c267190ad879fd42bf45919202b53c48c9fa548fd68c3d46ed)))))))
(br 141
(br 127
(br 128
(br 119
(k 5 7 0x25e7619b4d2764ca6d4225c7496a7f5ec8c25e764c89dce531335121624ca167af1)
(k 7 13 0x10e5e8979d84b90a871333c9d4388a316c4f25cf33ba0afc319534393225c5b1325acf4e913abf9dbc44cc144289950a761425a9fc975ec8c74866d34344fe4bcec99789530a1538fe7b11268a7a63878992f43b54259e765e9fe4627a26e735d5048fb460b431a21f5420855c8b93c9433d14a46b461e2e48b29cd18289521446b04d113a3349d8493b459a2791daa17889d424d10d14692a4ea2d7eb7))
(br 118
(k 5 9 0x132972850912e0fd9694297146b598ae450a1ed114249492aa498952a15b84cc85a2f1)
(br 138
(k 6 11 0x24ab113ad10a7509520a35097f3119a1e4694b97f2560931262975ccb4849a323212509825c91f68c14508a34c525608b12257e2a4bf415a2f1)
(br 143
(k 6 9 0x2c44ecbd88a2509172549094e884ac57f4104bae6432d0fd5c9498887f1cc85292225fa976882dd5ab1282b912ed184c14549122a4b12250e4c676242974c9413453d136669a25bd260af1)
(br 88
(k 7 9 0x105152f10f1416561332d83a4a97097928d14268625d36bf26248c66cb5422dc9b5f85699a9dd25253a5e33317a9694248d0f132a121ebd8e84ccd4ef908a31fd353bc990cd92cede2504d11a29b2de0b3d)
(k 7 9 0x1329d8509bd7ae9246508fd9db44989a2509324c42dcd3259dbc44ad42689d24445cc8437912e996925063accc42a4c6e9878a14c4d11332114244b34449a2e9788968b525e42b912196a0a2a53550ba42433b8788582b4416ea12a49996bc67aa7))))))
(br 119
(br 128
(k 7 12 0x232a10973344baacb75eca425c53b1d564656f111562f6b25289d22d6e14f593a62225cb52ac50adddb3b0c7a096a16a76cdd1216aa084cd55db1f13b21c994297a21d4228556a70b62849f2dd06334acc54df338ccbc3f8ab26635a64998ff3b428b58884ce763b69a8927e9d8574ca6cab508b516a6b13e1bd62494b5749fc44932225424d96e1627f4fccd7b23)
(k 7 12 0x252b70b14396f3b252495632325e1d28ccbc5bb067a3a4b9305238a8b94845bb063e16f3b18eab090a653342c8d62156b123eb9768ed88c3421632608b90a98ccbe6613a1bca5142b753c644be324bd13118f8c121eb90a914eb92d89914ec15ec66522845a95625f1950ae5dafd))
(br 131
(br 118
(k 6 11 0x85232a110919b194bd1c8ca5a09596aa5e22824aaa542b725a54d4750aac668f1968b133543230fe25da20a0aa4971fd72873363247c2de7b0f80821ea18cb3412aa93fadde33b)
(k 7 10 0x43c5fd1c96c548a89f4ee0224f0147cde4044b9574309f80c668e1e29d2c4459a3015bc145583fadc9f7887f13e5f92e495093fd1c27c7f78ccd6225c13a39ccd6f0f133429335097abf16e5fa0a27aae9847d13eb59d8a09bcb72fc5264e9f5e9fe0323))
(br 91
(k 7 11 0x30446b448ca846893d4a5724f5533b2749da524a63e495624a54ef11425c846aa5a247d112c4b98492949442943190a11c5378ccede2ed27a5f89529d8228ca52664ee8291a0a85255721dcbf0e7195088d25e828a51723ca8e768568850c8c459da68cede301)
(k 7 12 0x8ca6a58bc4889194454efd14a33622113117ec048c8890475cc6602ed13d7e8296765eaab3317a88a9c3794a88bf6020b9286330176cbc285114ede20a13465ea77e894af42f5fb2f1faa194b3b085468aea66897ec46020a94659aa1233110fd466033b76aac2c5e27686f08297a89379fe0323)))))
(br 145
(br 119
(br 128
(k 7 12 0x971e4b515e1ad7b4b106214c1265e23c9eca5a4e999432ba769ec99ade1f3b03587949ae52e1623ca4d8eab06697aa14f8af13ebd35866a4c4f9fcb79d86698e51cfc1fed7271474b3d85ca5cc755c64879463c4ab638ab5a855b1c3d9573f0f70f7685363e5e9ac3f8cf3b99a249f899578bd264b59381bd9a5a9425e9fc50abcb799850a4cab0f27b638a12669fbfc99add469b)
(k 7 11 0x24c4e926b724a7b126ab27e1e29b99850c845198ef18abfc5c982464e94c494b05114484852eb921e4b98ee9498979462be96b97685bcec3d96e9306f35a7688a3e0a73b49a5c24b2f1ec9363aad630d14278878c7c47cab4b94612197aac499ed8eb14c8b9465113c56b05))
(br 127
(br 99
(k 7 10 0x9309399a3446a8c44898bc4fe454ed4696241c83c94ed20ed14996c76884a363e20af142478bb468a1276a35272b13a3b515235261c43457e82a363e14a4abc44ead5053f9ec689e2416124252517b5fa0ad18a84cbc422b7b5fb45da2d45a8f250a945a9d45f9052da4c50a660213d4498c2b274a24c68d1f2749a2750a12ba6483a4e669b)
(k 7 10 0xbd2ae5b8e912580b360e27c4aadc74a34d73b242588b55ea6c1db2b49a5c80892a1aed0994dc04d6214a11db3b26cfe2dc318ea4ca6e3e1530d1e286a4a16e7d80c54404c12857e284b15ba6e66a307fab8935b868a3468adc7316a7f3d8689d22dd630d0d158cc43456e234b7518934b82dd0cff019d9250d62a47c9729749bb6570f))
(br 131
(br 128
(br 153
(k 6 10 0x57a7c9323446d349906b57af424d5e13d3ea54e913ecd13a4a8f13353e6b3fcec888bd3f8cd8f8499fcc75f866a849957a6c4f97e8790f112889424dafd8eab)
(k 7 11 0x24cab16cb5127210266131f03ea7da225cf12d5326b24e96af09926cab848a12329797e57a4c98c7e96c70a131cde4f82f6969712e5ea7cbf0b54cabcd62bca59565f95ec74985e8a52e542b520a0b66f5ea6c1d29f5acecff270989ed1a0af47ce247d1a6f359090ea829325e9c44b95e8d4987f1a2b70fe4ba4e761daa5a4d570f))
(br 118
(k 6 11 0x2dbe4358992c63e49c2454b443aa77331e27ca32549321ed722fda2af17e8885593b2ae929ea55e24c8bf6887b2ad62c70d695858b1cb9498990936399a711424c9a28d1fcf623435aa5570f)
(k 7 11 0x5f8fe71061559a3090bd4d9572109f9d9315e84daf54231d56f90fe2ae1ef115e26509638a952ccd998a10cd989c42a6629520a66ae61e27492cec990832543c953259d925255333d27644b344c88968c15e31f0de68a1293a1e6387331c7f9984ca54e90ab84d242ae1e63c95e2b1)))
(br 128
(k 7 10 0x11b1f1fc57aae2be5e6b24e132972bca18c131d125ba585317f5750e76930a36886b27a7d0469ad46d19dadc468af15e7123526141b6a1298a363e13daea648f8893fad42e66aa1bb4d19d87f49c68d0c929a35f24a68adeb67b141978939aa86344bf11168a5d1a24c74a756eab)
(br 118
(k 6 9 0x47c929ac35cac9e8a1425723364a2a61a2645cc24a918ef195a4c4c9429284a926c73890d494d1468fe7b0a13451a2550d49552ab)
(k 7 10 0xb7adb4468ca51509d4163e2831f9e87b2129316e52a5268a76620f65596e9d2c494a6684a4dd207b9482b652b78fa743f96eb10cd56a7a1522b56f29a59150cdabca656234a90f2b755a4e4af10d62e52608966a4c669bd33988276633374866a97570b74313150e966f09db68de50532849ec1f4b9499314eade3ef9))))))
(br 127
(br 135
(k 6 10 0x34468adc7ea426885b9524ba85f278a9c17a73258cd319160e93c6be5b22d263f458cb458c45462f511146a11317c9d29d12d4450eb15bccc849f2172f9485421e2f9486761425cbe65aed)
(k 7 11 0x414f1142b116a78bb47e8bd2d9361a29b58884aa490bf5da97222839115a911789072dd7e1d288cdcb53c42756e3a4ea3b4c6bf51ccc7694e182848849c5a31f3b4b15f8e92c65a0998fbf60a344712124ca544a8e289082c7d1aa72c48491f4cbb5e2c7))
(br 131
(k 7 13 0x1f284a924a97231e5e10f7cadd3a3c5052fc3e4d15f8d18288978d24132c1578994258e9521e25e0ab949c7c848a92dc4e9c5a25c892aac68a4b3b78c548792e126716390925a82a5466c95e2b107ca84d15f878a125cad48fbf43f57e9312a5caad2e01c52655d257ed112a5f956f16391143488b44889f284a5468866aa6232507ea5df284ae61eed)
(br 91
(k 6 9 0x2129d1094a9295c93a2e446b448ca854efd08b2e66626e4a8e250ccd3a2e428d2f98a0aa153be4426a215a8da0892a5622589415c9a246451be542ed)
(br 151
(k 6 9 0x94a12f90f9a09a288a121325495b609095ca4e52fd222508d1458a9142889a2fdad94e21468c44d62a4b11f2a10712a4fd4bae526ed)
(k 7 10 0x15b1ac52a231f2c414288a8dfaa7152232549ac448a9344d76d255e22e4d17ebb4a19da29ced2bdf20a7a0b04b909760973057e87b55d431da471743b4e24a94e8978a4c2bf294ec2a526334a95894f117882f92a5ca4c509529d0cd46a9df24cc4c95224d7288ca5fa1f2a12127c9e3571f32d0a13451a7e9531125a3362224ca7abd7c5c952788d17eceddaab))))))))
(br 85
(br 137
(br 99
(br 119
(k 6 12 0x22491912243230d136c168eb1105588b129de22470568ca47894229d62415a3152529192388923050cb63a4fe2291a25d22d6892945281bc6b16e8f574ed131d27f1115a44892a7a9951c8de2f7)
(br 126
(k 6 9 0x1bc8252cbd42f9112d11120a798a85f2f705ecdd0f448499195ea261224d07225a2232bd1474494aa18b88c8d114aa79ba262301)
(br 140
(k 6 8 0xf93c50907d295e23447ca862a9322a4ce0e143337ca747889322278a248a94355c52cbe7aa17ca9c126a5689325093d212bd4489d14e991174bd4ea127a4e9095ea248f01)
(br 147
(k 7 9 0x8914ad10da5291144a9c42512b11a2525424bc84c8d131515a2669327aa7509494c42f66278ca5151175096b78cf512f916217a7d4887d4c9330faa70839bed65fa4d420b65ec3cf12ba424d157527234dd1301)
(k 7 12 0x115089948a12b62af10892b65225e91a862af90912c4d18a8ad14e9926288a244ce2a43d4ea17c841d424fd131115a4c91144892afd070b5cee1e496469b98d42f92467c92d48e0e15d31a7d12e97b884a66891ee9fc8cae8bd53891224d73715e508a12ba895ec3e0335)))))
(br 94
(br 123
(k 6 9 0x2c45cc842a4ef8e85abbca958a42e905766a8991c0429cb526a8b9685a9ec5aa267e22c235d254cb60e2a444ad647110284df5f48e4e4cd255489bc44aaae5faf9)
(br 87
(k 5 7 0x1197cae49d04de4e6b3e8931268520a7ea4573010ef41dd22d602b1)
(k 7 10 0x9127603092ca3e50144ccc4c5f280a4a4061293080a253aa71198084665f017e9de3f44994e267312853af9105448a12357e3f48d4e848e5e29e7e895ac064e3f453be49882d51291318b51130946c061e7326620ea12e498a22897e843d272909348a4287c543792688ccdf21fa8ca148b9fa1ce1e2333999a849e90f8397e91266425358788dcce324452f099a165f1b20e98c9d0f7ea26028b)))
(br 95
(br 126
(k 7 10 0x2844d54249b44a4889848af688448a59cccc4eabe2e14645a262301022d12a1889f2f7045d2511808791129d6890144451a624c60288a244455398842abc1d662a32628ba3c648ca421f66a22caf2746198be5422844c5423e48949a2c50abd72ed)
(br 70
(k 6 10 0xe7012223b602a3056a4c49c54f77c89d24c6580a441169d8c8ed7b92521e51bb44c5357689d92bddf20915794699c5c49a2c8ca6aed80a84888a34981e60e8b28ddad1)
(br 140
(k 6 10 0x14b331a25095a7ca4c2157228d4a66c043c5014483c526212f151a255a080a25268b126a32bd721465708b838a344ccc459469350bb4458f1405464ed01999a228c80d1c51a4c80ccd429d)
(k 7 10 0x17258887be542ed10a14aa34482250aed50c041a5392243e9daf950bdc20ab920a7ca843b60f5f0b92862a80cbd16414f92947cae442ac55e2548926690a8494a46b91dab17b884d1cf91f2932c45c962448b12e526ed050a2492a46225c8917cbdcab27))))
(br 92
(br 119
(k 7 11 0x1232714b0f04994291214e624c851eca510f49ca516a703bc3517345463455eb120a4148b5388b126a32bda3150b5989191165195f317ebb44c6762965a08b52ced2d9480751846d459233b96cc5da3a53148646f7)
(br 126
(k 7 10 0x4c48921ef92d4285f28b21e7c96a26268a24a510f42be5173d06112d145165aa266227733276a7485f2f70a750899a16765784fa7ea3284af8bc049888918487c0487b44ee23c80c3d2614b1906f27ccb310913293130be542101939ed073e448cc55eed)
(br 84
(k 6 8 0x9166be4849f20eaf95091968bb43e5225a91d4a492be487942226660a27741e4a1dc895acc6bef7)
(k 7 11 0x15ef906b27f2357c0491a0a0fa48d9aa1809232632d7685ac8dee2463590549c042d646f725a55cb524646ed5789325a2452657bb44b6527c8ed2d646f72ac9c266cd49827d0f30a84cd5384cd0f9d9268b14242926a310a1acfaaf1162155e5093349b3602202b51265091e20e7ca853e87a2c80a12a31473d9a21844f345321947550abddb19))))
(k 7 10 0x779faaf1deb107927e93a269221c8b0f28d11a7ea262222c9d1fa9157c047e8778fd3bd168988a9c3e92a748769ee953a44994776c65e24cc4c82760f478cbb44464e3a66af750899be499bdc7b9db11119769117ba8552042a84c61eead284b64042653342a855f272a562cd)))))
(br 141
(br 123
(br 119
(k 7 12 0x4c48085096a42cee2289143150a5429418aa8c80a2353115748ed2d62216a4c9dd1113920c9b3ea86032312980953888e907d2d6931101bcb29b48a4a27a895ac0646bd02f52f5328eb228d4a76941485314545ec0646b9)
(k 7 12 0x1270809e4914fa6ca92028891112383a5ee99a888c05fac715a508b192891c450774923083d4cc62d64727112fd80af410720f4180d4cc64044b9225aa7e46246a112d4b94a86a2a83d0494a5e4bd0f5290f91cc55248494c0443e762965e76cc5fab917240449522e94690120d331d280880a864b234d8226230112999ae5fabf))
(br 119
(br 128
(k 7 11 0x13b1631107d254a726d2228c52ad49168890a5e731daa350adc28d3214e6d9dae428c8329e5e1dc2ce3aa650a57918892941dc573ec8d4216a68c8d432829b9ac20e5ea788b1c222b52228ba5e913989144429d072f6392507d29cbaa0cbc57513114b82d52ee92c448892a4448912b54b9ae46bd)
(k 6 9 0x9db1c51842ba58f2358891a82b9246b18a8b12e458c45db0d0855ca52232a10f25498ed113b98ae5dafd))
(br 131
(k 7 11 0x31c45bc445c8b5f9d24182a646e93c6669d1362859a31c9726ca974ac4a19fa5b9472dc2329da9c9e0a31ca12f4938468c6bd4b8509129b63a7c1dd6f0f09b63afe470111912a58b4498a32b9969194050a40421ce6b70951d5224583aa448b80854a1ccd8cae542ed)
(k 7 11 0x5b850add4e58bc4688a12629ea52b914299b454efd0d1445fa0cd888b950d4c6897278cee32ed1425a99a5e852afc50912bd468bf0a1d643594ea53b5733b0855f89ba868963c44554ada668744899a257ebd7e85cd6c6b2741425caf45f9a311ad8792e519346867b1e22e50a5088b214cd88a956f01))))
(br 123
(br 119
(k 7 12 0x24af10b1286825aa4ae91e3051e274c54264b5a49252c43ea655e26c8927543010a12b64a2256a225db1105ad243c8795095325888589432524a25c895ac45d20b2911365089b48c944f512b580af4988b59093d3b62a2d60a17a43e7b412d602b9)
(br 84
(k 5 7 0x111284e914243c9bc45d243c88a864abd25625d299292b988a0c962a3e499a4a5acc60eb9)
(br 77
(k 7 11 0xf13a522588911f2c750c950504aa4a9117e2bcbf4958ea17c850932af1424495ec77885aa7cbf74c1c50858ab489284489125096e92142cd09150bb4b5989332d5d217a66a44578579d58e66a84488915f96a0de7966ac64b1115e4e82862a91928912843c84464b5f37ac59a28441cfa9109f83ccc508974fd23255e89109f2bceaa1107508a1579f441c6d57a658e2bc4884f44af56b01)
(br 70
(k 7 10 0x28450c1c638c776cc42858e17ea18ac941dac72d60e1dac72d6620792860ec792bc42d45a96e9231c5f98eed2d66224463a864b110bf929413c60e142bf8a892b1cb588ba418c4893aa116a895e8a109d8792241d11999857f01)
(k 7 12 0x24aa112550912c77882697ea17c897335d30727a5760e2857e284895ec0407b50b34b5888224b1284b5268a131d24952824cc23caf48bb4b59894190ae60e1414ce7aaeae499af441e66cd0bd44ad60327)))))
(br 119
(br 128
(br 99
(k 7 11 0xa1abc4c9625094d4488326d3b490b586c44a184496a4c9a277978993b4d13d89d0ee8915e3ba64ed15ed151d6c17a910ee28d5e993e9191dd4228ca11db114a897a86730bd1c94c2f8eea3448ed26488b4537471624a9d20fa85244794494a2229512222ad134ac487ba68609993d3c3e94b4122b25127aaa42d197848939689f43ea5c274fa529dd4693)
(br 135
(k 6 9 0x8909d24d223a5422bda2b729e6885188558cf6b616f4f4f4d64983d891214d649abc979dae445cb544844a5dd22d5622c526bd)
(k 7 11 0x1112744146b48af48897ab522224468c84484f6a1ced721b40d6829f64e9fa4444ad57a970b90ed26572939fa8c1f67e2747d5090522e5aac57a2544889c9acfab5688909da9527e56e96a30923d8913a87b3685342ac44fd469307d2156e214918a8428db4d908a30e696484b5939ad72af)))
(k 7 12 0x24a5ba4c5bc54928939eac409774a8248c3d72638e9122908a3a0ae62a0934ba1e57946b97684852697126a310a36abc48511979253b4993d8995188949b1d630d1215c849b1d3231da218ee918ea114290ae463849a8caf5cb462a24caf242a312a5095ac709cae55f172d44ed1124d2e5185ca931d1b55e25c9520c3c8da9363b456305))
(br 131
(br 128
(k 7 11 0x122bd2d521090d1c489ac934d91aaf031afeba17e5898d0a2e4b166ccc4896a2e4bd3344cd9a35abc3c8d11e48935ad4b616e5f9ccaf4e8b516e9d13357b348496abd90c9c2c4995792e20a9125d7a4859a29a4eafc99926bd468a12455309d399dd6f0f1124985743c284ae2c4bf49c9caea222fc9ad3ee733318752668912a66abc4264e99afd36c7)
(k 7 10 0x232c710f2bd6e5e8cd63be42de1ef116a2f61e63892a8493844954ad99b1de2b117e13e24e4eb94b8285f268afc8490954ae61e15258ae48c909589a20fa9325572bf09578952589112671950919285312c572cd5785f99af91115699a1e52af11264a89d5fb443c5124254993ac58eed))
(br 128
(k 7 11 0x4a54114244cc5434f49d8b1284895e9149e9126896d210d628493638a15f8b117e895ecd4284e912e895e868a12a32bc92cd484d341dc6728e769d5fa345a93a1f49527453cfa934888b8953babc8b8ef3b5c95d0a35c8f274cf4930fa3ba75424444aabda2b7)
(k 6 12 0x2dc31dd2152b90bf4492a12b66aa4b75ccc499ba52612a99cc41f499a556ee94ebe42542556e9d989152a4b7748c715ab7274b192bc42228d56942689092a52a504a1425722a61a2a450b364aed)))))))
(br 137
(br 95
(br 73
(k 7 12 0x3c5ee3c68e8b08abfd056088aa2c50bb5f21053da0491849a21eec134509afa3418268bdcf91a276c06762e44052260839bdda28d9487ca032f3fc7c9fe7bcac689827f9253b5f23b6033b31cd42569dc3de210250c541e2819dbb5f20d1a3ca4769a33b80a0b1925642450bb4a5b469a22c52d42ed3aa0afd)
(br 79
(k 6 8 0x669333dd16404f79da241d4898890a8d2123e53a116892ae346769d80842a2c3aa2f4b76c64405825c87ca752247c68a1512fd)
(k 7 10 0x27688a25033345c04224a514af199bb44ed021164ce76814485cbb5fa112c108b7b84ea85daf91170146bfc5a9097c9e22227cc5dfa8a8578ff170a13a90d2228d3f512b51fa3fb460222cb51112151ad17b87ca8494a344063e3e5099f8a1345ef3528f191125c91a296a12e5faff1425c88d142fda586894b50bf5199fc5dda7b)))
(br 90
(br 61
(k 7 11 0x3fe733743d230b147ced7f9234fd4b43e027bcd44051227e8fc04f768a3451c87a7f3b15e2853b9fc5c9fc8e03192625094e28531769178083fd1144c7cf708fd2e2f016089d0a4c7e9647e733b1094e63e52e031768bf46895a44891a2ed146876c3e32f1)
(br 79
(k 5 7 0x3acc48ca62ed14b010808a97b9ae461e3013dd4ad113b22c4c91a6b27a7e9d60219562c1)
(br 67
(k 7 12 0xf73b5014c4a512d0b71f1fa0b6ff54cee622320b64f7ecee028911f4488953a562c4a722e5e27e8cc04f713f43d4b2973944bf44487f43deea90fe2a512f19db445c9015087ec04ea20495c4450a224b11b8fbfc27e52e7335809ee47dfa78ced12464b903ddde7ec44ff4ecb68911926b3d3e8ea44a854e40444bbd62c1)
(k 5 7 0x29cb13b445c0416e033f0b64066e78ccc449323dd0160844cc49ac047b93580b04c6ff))))
(br 96
(br 120
(k 7 10 0x50bfc50a4c5089945d12689ec3e8f71f315508938087d2651220a89127293dd0168a3453894cad3d498ff1fea745d1211a8714e45a4d423dda2a909921e7bb45173d90e1127bb453e1624c5131f08b448fb157fbbc3e9a221e93538934ec276933ebe62a10e49cbd231234c88d68ceca2c5e0319)
(br 80
(k 7 11 0x1011ee538f9112fd08b9f48d8cc04960a77ea24f72330188a1c7ea027b87cc7ca594b8cc062e13301132455a2f7919ec808997b87b2961ee2b610a93acad4e0a99bc443f54e236673119a46c0512ff044ccc23663157f895bdcf920299346463fcfd4842a67a8abe466c061e29cd1828a59d4f90755393245c063293)
(k 7 10 0x4550126458a03172028ab44588fd4988b1f4d18a88b264d154c3c1533b4385392a22d1268bbc8fbf60a11143a9c8b8892653e224a743c0632831ee4a8f722a9492987a4c3f527193e83fcd487d84478933ec660224d3b3fc9911f80c5d1225298c149304fcee46f71358890f8f94b49c05a28d)))
(br 92
(br 80
(k 7 9 0x3dd012028cbb43e9013de767692323305498874c5ff1507f29c938c832a9c9ea4dfa0cb351532313b52d0f1976be43348b2027ccf4fe19b018c866ac515778328809950aa77e891c04f922e91c65da7b)
(k 7 10 0x1152c48cc0446602292ef8ab44779fa464fd9d9233d8a97f8ef3f48ac64a949c3c0ed2628914f019dbf50e26290cb43b55214f317ecedfe102262898fbf60a05b4f87e9533b43bb41ed5e27c879dc063283))
(k 6 8 0x8d1daf10ed78a64404f6a12023be0a1ec2465b56bbde21da7b0f631a233508948de2ef50ac4275423c48d4f852b4465235261e3193bc5390929d128d569234044150f4984cc15fe264d191bbd62c7)))))
(br 127
(br 95
(k 6 9 0xc14241d5ee4eba5011098f9051e2749d5ee3c4e94e8a51b48d10252a76029b1424c498a25823dd72fd1e250842ae46096a7512250a7602b7)
(br 91
(k 7 10 0x8ab0478816e62f1538f176a543e8b54e891a62b5588f114b95a7b39182a95388aa62f176a849e9da82899a7a8aa9ced50ae45082e62a83828a129c98a2a52a0de250d310f33d172a53061e0b935933509f450ad64701)
(br 96
(k 7 9 0x549e30f2c4474fd508b59890f0faf12864af7053a869225c25d4b44bc6623c52392c54789425a9053c49c972b52d81d54f4926492a62f14bc7c4b87d2842da251a53425c9d96de28287d266476d4d91f48c92a629c897439492d8a1a6bc5df01)
(k 7 10 0x1e2ef12e25dd250962c71317e9523f60a3bc909fcf72770f1fb05031a9ced988b129e432d4b83f5ee769214c63e80a5ca0841c7e62a95a83fc8c3a8a9439625f13226b3d1950e0ca811414098d4e58a5c3bcfd538ed4553d3f9ed42b9))))
(br 119
(br 91
(k 6 10 0x252a70a116a2928c9d542c15388cb4498a85dafd0b5609da152b558c345a91107560cbc41ca63245d294461e182a7345174a5e22d4d11a250ccc688d1889ae4701)
(k 7 11 0x305193c4b52141d4b15ac447898e2c489222445e250a9d8225aed1daa15c8892e50d1ef112967892f015a896ae44c9011e28968b042a4f17b84ca5e02b54fcbc2c4ed8684c9a2c12e6022b468b05ee1630d16b014b5114fc8c768609dafd2665c983015088a9295153980b062317))
(br 123
(k 7 8 0x10f47de2b523ec116a26da2bf0c1a783bb0482b1e3e4d42a5824c572fd8785090f44b045caa4224a7608895cbf65e8720a60888c7d6a2d4bf1a244b051a3a4d113168c466a444449a2c10b58fae5521a282ae42057254ad4225a25cafdfa9f)
(br 91
(k 6 10 0x11947c98a333d1825cca49d131142c153bc42e612788a12e4d13c4f652bb4508a11ece61063c9ec45cbf5c8f2a54289186b609f4a766891b44246793d94a8547c918ed344b59d9dc76a85e301)
(k 7 10 0x60962f13b4305325296246a3301182fd2024051a9aa327e850a230116a5cbb476cd4949da4452980bf62e7b0b976822582f19a83054f2f17244583011720feb99dbb63214e80b048f898ced4e2624f6033b3fae5fa87)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [107, 106] [103, 101, 97, 115] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e3
        · exact e6)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4
        · exact e5) h3 h15
