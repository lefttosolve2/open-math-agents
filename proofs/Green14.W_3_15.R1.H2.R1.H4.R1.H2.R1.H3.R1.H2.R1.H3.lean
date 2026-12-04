import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H2.R1.H3`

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

def rootR115 : Nat := 0x80300000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000127f040000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val ∈ ([104, 105] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([102, 120, 117] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 138
(br 122
(br 94
(br 128
(k 7 12 0x25c955b9964e546611322ad96264ab28e0e6d0ab266aac111e839473fc6b9c86b41d2a1473940865a6c6596e3fcb792a0eab44ad428323519392643d836a665ac8cff478599df2351be64a0bb47273233fd9608728e9689d060e9d)
(br 62
(k 7 10 0x890fe9914a19c7f4c946c11411c54d264da2ad82510534f9849fd6e27261106769fd460ef20d33393e41fd066bc2582a10ab27d1e2ccab60833aac448fe9f658ed518a32cc76a0c9f4c9e40d3491af0912b6591327c89cae3697be40ba8fa3877a3ccb7f96f393f8f911e5bb5c479135b88723c9b2ad973930512b5)
(br 51
(br 123
(k 5 7 0xa32726b29685a3c266469b2922168f92acc102b3608b35b8b547cac294b59389585a56cb)
(br 151
(k 6 11 0x792dc52942c11665793693a642848da5c95abcda2cc47abcf2284b360847abc9b5aa243c929324611e60e2cd32c51864ad5e23d56265367f23e7790726c439864dbbcfea3)
(br 144
(k 5 6 0x3fca0c7c47cd77fc943f912cb0cb2ac44ccdfe4ae5307)
(k 7 13 0x11b1962048f77ccd1f26e3bd0747e667f091a5685a3e4a1666bc2d2b5b8959fc47c2d821fc7fa2596192a5224992849528c4d92a25512b5139324d7a6a3a798dcf4264f262844a3c2bcb32acf30732c47844a3d425987f939479d556c19992532c57c6c504c983996871424c9e4da10ea526c955a92b47cef32c65a0e87142559e44d9021aeb732dfe47a54fe3bd1f26e7788691ec98389b8f9fd474b))))
(br 40
(br 183
(k 7 13 0x4e92aaf12e4d95e46d3e9911f43d2346e7a1fca49f29d0f24e8d73f96b1b13b074a90f27dee325071239e9925acdc8db5e5e8f11e5081acfea14b87714a3ca3d5612a5335c286264ac6c8f4fb044a8ee3dc95478c93592f4192f16a12d0b4eca4c6cfe956badca49f211ea526e72275062ac7b92a9b25e8f87847a959244d3ecb)
(br 194
(k 7 10 0x9932c6b9928f23a2d59241cb70fec16b81fe132524a4ccc44f9ae87d06ce95079a2a12324b59890f0f2d7a087f1424d9843f87f358f3539ccbca294584a92264659e45593a4fb06822043ba645aa24998839964b3fa1e27d6a9d9cc4c4d89f929962844fa6672f7)
(k 7 9 0x9ca749515f2f2722729d2555e710c94b9365789d4fa640d74aa7d6a0d63fbe5090ba25cd73950b04284ea284892e9ee25c99106a1358611fe409fc3f87f9fdaeb54aadc9c8972acd61364aad6622761acb)))
(br 183
(br 29
(br 81
(k 6 8 0x9f324368f21927720c9c9928130bb42951e20d5e4fa745b91313e9cc7dda27d4a12c83abc8fa6d927f)
(k 7 15 0x2bc5290f35d423dc4da853a3dd6a3bd493e5391870f15ec9216d73c86bd2e0e4bc951865793e792d6368f0fe4bd9244c41cbd3a2ccc927cf29913e1253a12a35cf28f2269f9989f0ab3ca3e1e1ac9513e793f8899ee9f5ab04294af35e5e15398c1d1f0fed74a9393246b116b37badc59a720daf7aa8f22549d26e1e4f89927c9b11647a9592cb))
(k 7 12 0xb744932106a306951a3c44aad83410419de6d4796e518831f27b912771d46b096458d61a46b559fd82a10a1112cb13940a8cc223c5091e40a8c52b2c1cc8f65a64dac912a40847a04953f864b2c6badc8f44ad4598b34b93e27d562ccc927d322cc6b27a83254a5bbd1e1fc20e72ed1661ad1ec9518a321eab27d9679))
(k 7 12 0x1324bc1c3a9ae64a3c64b2c65a0e20e659fe3a2d59226707305ae9509d8396e275962cc9f0feb7608c12648793ecb3c89b27c95265924e4c927d6b132822bc6bc9e8a23c93a5ca9abe66284952749b878610c94a8f3533fcbc27d82254a11929ca3cb35b887a749b65bdc43c9f0f230b25da21eed20447d36c93f9294e44fa1eed48d3aa3))))))
(br 100
(br 90
(br 67
(k 7 11 0x4d9661c491d354e29e261af3710d53c3c86c4e7223e4aa31666b89ea6e464a4ffad8b3a592f23e57110f6948956392931cba4dca6ca495a3cc73686b1e49ca961ae906bad90d21a6ba584bd1ea724e5707042ba5319b85d4765225f5d1ac9d8979b656f747898a9ca6a4c748e2a5868a526dfecb)
(br 166
(br 73
(k 6 10 0x26ccb1469792b21acb7b8659349ba5e99a566d74d748394e2bd1e0e68f958e94d8e923d974714f91a0e8f829cda2247a4aa3e566b10a36a5e2bd461964d15e6d3c91f23d2b1b)
(k 7 11 0xe91e4b78519966b29d4a54a2c288359445d388f75486d1364f974f28f0d60e31b5186b2cc8f7b82ea6c7ba7d8a8509b0fc79136513f8d71cc3fc6c46cbe39a3d4e950d246d3b378a728cc618cce14e3a5370d2887331d1b0c6379b65a89))
(br 148
(k 5 8 0x89c1c1ad0a448812ece483a36e9057a8d0274c351d)
(br 157
(k 6 9 0x47a9c4d8a3479fc7118a3fa1423d4e4f4fe3884fb14519fd0b1b25e102a722626435473914a2e8c711e3f9765b2514a9ea1a14e3f91262df65ae9)
(k 7 11 0x44a9c5b86b528f68f0f7889d244e369f24a435d20d6a55965e29d3d88a3a930f9476361e42ecf622435d29b091cf5ee4949ec44579af1b5192a24c891266d435d228c95a3a146852248f9ec44968952ec944f62243616e902fba4954792d4351d53c6ebe63)))))
(br 84
(k 7 14 0x872544190e21c6b9969b1964d8c7979ae934291b31ca725e83a371f35d2a2148da5e99629349c90762c344784ad1f11088a3e572f11e94a1639a1b0709547c6c4ab2d2623d0746c47d354e20c167111672f32dee43a14a6a54ea29b071373d91e43c458a6d1467b845a5729898639d4a9a648528e5e2cf138d853906b71ee51a1672ed)
(br 82
(br 54
(k 7 13 0x4ee3e95cbc23f714be7aa6ba485a570732c1fc45a568f6192b57cdc51a0e32c65c269a74c341eec32ce222bcb383996ff11e44c9514e498fee928d861474d06b4292f479d453a655f1b08f8d88f2ce22c7)
(k 7 11 0x43c1c13b3f98e5d979ee4acc743a3ccb0b343a8c23e6623d463f86b23cb3638ff0d73f9471b23c26cd78d93343c7f7f91ec304f90ecb7facc4d91e5796f59b1e7a18610f2f32ea68f46c2bd1e59b1e5a85))
(br 74
(k 7 14 0x92a0e8da3c9486d4ca4a8387c9e636a31538d88ec6cf2e905f35c41cd61aea31fe364793b4a58f2d099358993f9740d2a33592617cff4d03fa85064cbb50a1866bd3435d27370d75186b29cd728c49cfd1f1ae7f24c6c1fd42ff14e49893a6986348932fa3c3591e89a36a691374b1cdab7)
(br 98
(k 6 8 0xa69b48da7a46cba991d2087ada5e5d0ba794cacc2ea9a25e749b6521746d4387b1112274d3d9b44cd0f2ea1542af)
(k 7 11 0x22692adce92723a56644d5e9912b44cd61dc832266b3985f0d6750d74d226ada5e6b9746b8e63dcbeed50899bfca6b1c39888a5e749d4be6d08797a4a4a5d2ed25e878ed4d9451d289bb4e610e4dcf421c9b9ec04ed7fa65662267553418e754a45198f4d4497449546979d289bb45b4202a3b3c4cd61db0b2261473976a026b5990f28c4dcfe5d226ed4da655e85))))))
(br 76
(br 96
(br 118
(k 6 11 0x3a8fa4ad0f2f142f7293130ef4393997a273313b21cff978cb2a72b7b949899fc525ee89c3c87a564acce23ea71f4f24ad43212267791b4183be36835287d27d3aa3)
(br 78
(k 6 9 0x43c3ec848093e8da96a388d5451a720591f5de59a8df32d1963a90b0ff13418874f8a506b53a1c43cb4599471ad967d8790f0859bcfa8327d4741)
(br 62
(k 7 10 0x1968f226778ff908fe9711b1ec754baa4958d6504ea1dcce46d131267b8ff2b41adc418753168a18a7ba0d0132d1e4044b9d5feb30ff3bd2e2dcfe5249ec043bc4cce196779fcba0fe673caac19c8340a360ce80c7d0f0a5899967f3bd56a3)
(k 6 12 0xa728cc5079558a723e956188ed04315072d52934106809ad6e46d4e4f5561d4839973722661c6c405feb314e29c833fa94a094aab998ff2ae1e0cb88aac32dfe315571d90841a95465d))))
(br 98
(k 7 10 0x53446d064f9742e92f7facc838339667d7c9392cc4e4ba59a0c55c069a25e8da0c7facc4f47733aae3a790e93287921f2d269211570f1013a68a2024fcee674d444faa922225c1ad2ea506b3f8eeab20e97accb23dc3fa1ee914f1b14e599211170f52cbd0621c54a5ae946d3e9d)
(br 89
(br 78
(k 7 11 0x4ed2b2d26d065899ee74891a565b3cd141e55280c843a51e8391165c3c378651068f5488f11e4bca337a0e5aa513e44c85cecde25683889412ae0e20c28cdf139790f1da9712b52dee3ca3c504ed89a423b5469f659f40db478983c8cb6199880a8c40646899eeb620f011ee962026b95874c3e16af)
(k 6 11 0x29c404ea27d4e810ba1aca796ca427a97ccd0f404ba1d50136bfc0eaff36952a50559fe798094d215123a9f465887d252544cce3a90f1244ae52a14b50a4b552ed))
(br 91
(k 7 10 0xa512ba58de7d12b3ec7c3e9dca0921509d4528ea36883106951d5da1d4faa91460fe7d898c32267353895cf4ed5548989b9fe7a7d1463e87376a85064c44f9f5960da87d04a12564ad0f4e6266720e89897c6d2995a0c7fc04d685)
(k 7 13 0xfa1fc752561ae0e54c1d52b2b4794b77abc3aa9c23d2624c7f33887a5e83d0490a84eaa5368419fc257073589ca1e6b77abc5087f748a51f2a0974933aa9d0a1064da4c3aa9d520fe7d0fe3bc95c1d5e6b12f359418fa9c8d87543e561df2f5286b53a3c5391b9e8a906b95a36a788a0d3ac3)))))
(br 82
(br 85
(br 84
(k 6 10 0x12b1d2c512a439d27510e5187d1d5d2d722651a3621ca39c83a945d2ed16a28a4e24d471d23e9988923e56224879ae959c45a9f47574889518389b45107d44ad50f11)
(br 96
(k 6 10 0x1f46b24f1328c13a8783a2621d963b51f390fe2233d3ac243bd2b9790f4391d1426724e9e9f62610f3eb2cef21e8f51be476907a993d11f533a8674f6568e89da8c5399695cf447d4e1ee9)
(k 7 12 0x1474d21e6bc9451c445093d88c2425b51504e212a97cac65a8e365a4d7928871de659aea321e95cf622f91113d821cb3390c787a259631cef32cd75182cc750f32cb374a7428d39146f98e92527a90c4416f9ec45122cce49ca5e888ef51be4b788b3eba61e1a44d8e2e924cce11ea727228e9a1f6228907d4488988ba5aeb5)))
(br 67
(br 96
(k 7 9 0x32d3352c4fc2c32cfb531066b88f3bd964748335d460833997474952ed4fcdc7787d6b8f92a53e4e596ff08f32ca39c89c8d797cb5f21f5d254a74859392a656314459f48ea5e6b899de4e5093e596c7)
(k 7 10 0x13a5484ece4a9839372a49d74b149588f26d461532b256ef88996c711e0cac76583e99440cb5463a4da102849f32d0e98798ea14292d54acc448a98892f7c9d20ef51996f92a63a256891338794d446565309b49859ce486cad132f1d27f33854c444eba53e29c8387d88a2488aa448e1a88ba5aeb5))
(br 58
(br 99
(k 7 10 0x1133e44d8a91ed67110ed9ca127c92f25636256af88a3c23e721ad1247cb314313848b354adc1aca18984252f3ea2dde1da8ece5093e51ec127284912141899ee8b23d661ac44cae4b86f13d267d12a7ba3d8225ef725552cb)
(br 96
(k 6 10 0x554ba3ec2489be4e90f95393921223df33d35845a9c9f898f94a88f4f447d4dd3330a77c9d232dfe29d3a3e49e83ea2ea6e947c3c25c8f9c8a9bb5d21955321)
(k 7 12 0x22643c7ccf48492b1b4792b44d218388d94e4d95347d545453d8da8448eaa9e95176a144193646daea974b0c27284a2685838f9484f7479133dc6d1f2a0a149ca75964348f1da2861a85275d23a552b30b31f4971ee8f9c844cfa7f8485093d88c244089750ba4da0d620c8f2890d44ce488c250a48441bdc25e1ae925552b7)))
(br 157
(br 40
(k 7 9 0x12a2d64a8f0d723e9211e9f848d720ca723e72c114e23ca74f89513986c4c86a262730d95bdd0648454a55aeb709f20d6e0c74b9f44a9ee8f6089b0b28b2722ca3d6acb03fb054211e6b9b41b56eedb496ae9)
(br 31
(k 7 13 0x2cc11e4da04719c9d30f0e63891d534d22d5d29f0e950a82831d228e723e4e98e86293b133dc5aba53e3b23627e120a19e8c1aeaab2f7c9210ff1310665bdc378fe44ccb30a8e7213a650fea12d5d27d2263b47f518b728ccb7b89f848951374e8fea37ccb44e98a0da834b5daa9)
(k 6 10 0x6389f5199444902b519660a73411f218ac1328cb272c1a0828e7274c3c74a7c9ca9274b5d6a7d062c4c8798ef7106a39ca12125599aea37ccb44498a224c54f8e9315ae3a5daa9)))
(br 166
(br 40
(k 7 12 0x35d112a41aeb7304c74a8b73045b9827d316274916e6096a63821a89339aeb5304d61fc8399621a7f31d6e898984d99647b1def3909e4351644d8e1aca11ee8f4350644c8691ef74fc241b552609421c412633a3e56435ae6db48930fe4588b6b93f0d2564f86b6ba3d6ae9)
(k 6 9 0x3e96662c4c1fcd7428b53884599cc33909b3f88da9c54cef8d9fd06226f74fc241b533418b54f8ce284c11ae4fad4fae90cb4adee3a58aa9))
(k 6 11 0x88a142a6224bd8e2566bc4488c844e4d72f5a92b46d868f12b44d1b1af4b31e92849213dc54d3d479ae72c107fb5e968d9494e4224d71195adc2566bcf56a4ac8dd1c95adc47b05da3063ae9))))))
(br 118
(br 96
(br 78
(k 6 10 0x7528c449f211143bbca71ee4be26835489dc3d46c30a93a4ea246e92a50e9f1961f487a3e7b32e42524f989877c3c9f518af9fc85a7d1f0f651c3dd2ab)
(k 7 11 0x1fe90a6663a7c49a1ea713349aac506420ff4b7c8ab2c31f74a84292ef20ca73c8e948542a903bd8f0f518aaa82751470f55821c7f8990677be45162641ba542106a11498988777906c32ad527d0b7508419fd0f53843a9b1118610ec796ce552142f912b9c952f70ea42ebe43ba53e85))
(br 84
(k 7 9 0x3aba43dc878889ccb5461d52d09555945d2c7050a0c7d10e7ba16220fb1d43c55a36d75185092a3915663939429443c94253539524a27574b0c7493744c83508a34a4a11450a11e512849598e55ba42ad29509494a4a2d74a95528448442c4d424f08920ca223e732ad42e91d250a54eab7)
(br 78
(k 6 10 0x1dea31368785f26e3ee91124e5212c9d2cb049956e99b9deaf01e4ea6ba9e36444f646caf479131399d9133bd570f35d46c32225192d748e965843cf6e932d56b3)
(k 7 11 0x214a33a44790f236a742897a4b0f35d462bc751b48574b0c748e93a8a5ca4f90d720e8a23d513aba4da3e50ab70e92ad8e15e55a368f1aea31562acea44d066bba58625a2ae826ba24959af2922695a1e6bbe489a6e2851e63ba44ae5227d2b43cd77ca142169da3cc77484798c6b945f2143134acd7949856e95))))
(br 124
(br 90
(br 79
(k 6 9 0x49451d512e8a7a6c6c77a8c538a69758a2754612742b14509024ac7440a758229d6f1325613b479189d974b748c3e93b47898538b429ebe9d97636e9)
(k 7 12 0x10d1df2f05d8dba423ca39b9de65c7411f4b32d0f0108da3ccba594d4a426cce879782e8b28f32dd32b1019599610135a8c3586d1f51d3fa86260972f3a51353adc2dca3534e94488f2568ea4cf2097a1c967d25e89a24978a5a3dfe59c8f889e46596e9521ee9288b73bc979d288c3c3c92b1d348898a38ecbc44c8ebbd473913a4bc4ec4e3ac110f4ad3a8ec4502ab))
(br 78
(k 7 10 0x3a48d9d252c4fc6d1363abc47a361028751b048983dc3dd251acc8d9133d89ec8cff10f1146d1e237136091340489c3c91b5d46c325e22687b1c889edd223640c4c8e8b310ea13acbc40ba5822029c9ac2c93eef35d46ab)
(br 74
(k 7 11 0x2ae972b4788f8d92b14e51c74d774b0c204fe4988791d91a3c810938e93f1b53b0414f23479fe8d8ff2971b8e835c4c3a6a72b0b4976564fa3b1baf8d711351c7652296ff1134f9378e8a71fe571ba686b9b556b7)
(k 7 11 0x28ba474acc74aac4f91b1024cd0f2ecf499a3621e1f2d53b0431cea43cc72e88da9d865349494e5d5b86d05d4fa14214ba36c442eb058a3a42bdd244cef51b0cb3126c11ae1463fb5e6e419390a223a9cc6d2b319567f89adcfaa1))))
(br 136
(br 78
(k 7 11 0xab21455a52449ee202ab3c9ec619567b9073bc8329d0ec118613739224c14387741cef55a52a3166e92024044194e4794480a1c28ca53e137393a474abcc10c19c9d28712b57ca52626c4f5129490747e72511367795e658e98ea4c4493d23ea39cc05565d1ee7493643847964a95787b90ea9609662a44dba4b3090c1e721428754b04438f274b2d5675)
(br 90
(k 7 10 0x28ca724c9f21c43cd727cfaab10e74855ba5ae3dce94fd3446ca5aacfa24d531d0aba4a7a24c6ba8c9f13e872acfa14ea314739087499491b556798ea04779962bc9b24a2f9dea13384d91e7980840d6c9e847cf5d35f4a4479099e9ee4add34d4f8e905191f3d9ca128111e4d88ea7c47b5d4e47501499e5565d)
(k 7 11 0xef4091e4dd0ea32021df213a8751761eab059bdd3e29a879754e8507b9d56e4cc87b04c730cba30c3a5aeb716e1e4e9183375597c599864256e833bcfaa105b9b455850ba4f75b9f4eaa90534baaf08f36aad1210e5389cb05565d50952c5)))
(br 142
(br 58
(k 6 7 0x3a46596e35d822acb774a542ce0e2cd964e5820cb63aacb374a746199648450a556e10ea11e5822acb330cb731dd2a9)
(k 7 13 0x1665bba425e89b058aa90e923665aa5260ab36a4ca75ba544a8ba7f93e2556e0ab83a8c55adc54b2cc149ad45a84dec2b58391314624d6a796084a93a44d6b1b059a7546257135ac1e521822ac358fa3bd426bb0cc12cd469d0a5a26ab8389f2ad825b8d725243cfc55bbd46b59c8618975b8a33c8a4a9d8295043a8d8228d664cc4b6930f23e89b1c1dd82a355a75d281))
(k 7 10 0x1d24fa541ae6d839d2c513e28c6bcbc51c1e1ab506b8d791ce54620c51b5e0e4b455b1cb374a743fd0d6187ba5e3f91363c356e049a3ce9618a14acd75b9b52a435522cd1b07b2158707166e910d3a55659b2d3a75)))))))))
(br 82
(br 116
(br 78
(br 100
(k 6 13 0x2bc8b1fc8f368cb398f623cdf3b0f94796275206990b23a9329309da073741d064d84cced4e6588329c9b2147ca8daf17)
(br 90
(k 6 9 0x2727d08f388cb5893e0af3e89b9ee2f03147076bd3493c4458939448a324a95895a727d9da3cb2f9)
(k 7 14 0x13b1d460b5e9a0b316665946838bced2735dda41e3a1827507f43ca376a4e6b9078ec5c7b550f73bc9f4389ba267793f4d055a9aa2c460f1d62851bdc4dcef28d063e8cb49e2eed2a69391335d46f96089f107a29bc578de47aa44491d49d3b41c5d666519643a7609360966712a42cd069908b1f99651ac69a196479ee54acdda08f9da7c30676d70a31066bcecab609f46ba4df319)))
(br 134
(br 90
(k 6 10 0x6b06b7bcac1f84be272b359d49f11e4bd2b28e0ed70849ad1b4acd783cd433926113079cb242cc47cdc43a2f2b938a8d7c91a5e872ae2651487d448dce49caa3171f676f9)
(br 84
(k 6 9 0xd720ca2c308361a4c5988926c83619d4519ef350c3419668c84793b41adca2ed043acc388ea83aa89328a879468332851d34874ee32b1)
(k 7 12 0x872d28b28c7f09f5193b87828a6e3f841c64512d9d43f8d751cec518513fc5d8626a97a474525e91c3c8707529e333b12f48e1e6714650c5d66852761fcb32bcc31428cac656167190fea108332a32b11455a1448cac451c1dae4ec5b8b30feb725cac4be8a9dc3c2bd669db5dda21f3b13b45e5645daec32ddf24f5455353b29a29ac349c844ed234bc6724e8a4ed1713b58cbd699ebe5926d)))
(br 85
(br 90
(k 6 10 0x41c96a9a227514ed712b2230f35d120a726c8f82cec82b5c712ecf43f822e9b073e67220e779fd534449dcf65619c5922677a2e1e44d053bc45c2dae7d)
(k 7 12 0x14e518b73fc743fab44487535c7790f82cf4ba032e7b0f82a2420a679589ec161ec53e882a22c5196938e86b8872248f59c2c54d1195c15daa90fe1f4ed1fe7222cef20a839fd5a276ed87877a1c3e6567d23e7791eed061ccd1ead43ea60fe38905474ea3ea3c10f2cc14f93a91d38a9c478f9388facb0fe87bbe7a23c879f44786577ab546c1))
(br 141
(br 90
(k 6 7 0x9b1928f20a9311e9ca5623ca30e277a6dae3e50542d3e7d0d7818cb29c53a7d2b1363e91247b5e0b3d)
(k 7 12 0x30cad14e4f84d92683ab5921f2ed1392b54e415ae5b2067c92b11f0376cdc22f0756b25868522e4edf244e0a20c8394f1d35c538a329dae5b1118188329c8f7ccdd8629d965255d053ceebb030a38ec1d926d13e41c9b20e8335d864442266d4193f054758aa90ad4760e1f5f229c27e4e27cb6938284167a8f25e66474ed1def912635d3f0509f13ed782cf4fe474f9216ed0d73f9964fc1546c1))
(br 71
(br 169
(br 118
(k 5 7 0x3aadc95b0c4ed0559903415868527659aa41f285c9cea15a8795c759d885cc60ac1)
(k 7 11 0x1d47113ea9095c14c943d0a43d52444c91c4755acf482a764165687842e6307276f764909276f909395a1f0513b7bb267a49d3b12749a0e859ef2b27683b269a6d1866582ccad0f5a860a0c9f49885917190e645ad4ea23243e0aa93058a7d2068586b1a4289f430c7bc9ca26da6853c45321928521642622649b4ea3de7618a53d3c850a385853d3d3b2db060aad))
(br 162
(br 118
(k 5 7 0x60c8d3b4ac30676f71969da570525e918759d845cde2303)
(k 7 17 0x62dbc7ba0661a46166750735b883a0677dac7b4ed6a619fc619114f64635cc9103829f264cf676a70f764b16de5496719691bbc419af0316b828f916a65c167b2b499b4ada96918c31ec83d2d230c3978a73148591c0c4ddee81ceede59cef40d2b20a64a148392b82b0526ad2565a8b5256c116a60cecc33f821656c3256c113eb549887c4495be4a93058a7d))
(br 155
(k 7 15 0x9f9dbdc30ddaa68d79dc0c16a7527c5ab5e9a35ddb0b0a5b5d3b16a28c26061475ad346089f5a9933b7b85b1fc48dae8e8c91f6766d7ccf4568b330d0a18664cf46b8ad84d2448d0b5b996618b332cc3338c332d27551036b861a86134d3691d112d75494d5ac441166d16cb57c891a9a9d9b4a927721246a6a76b57b8ed85c9c458f93dd969d93b21e16a3)
(k 6 10 0x8ecc435e0a8ecf4476232f16a90c9c8e8ef7c83ec460f330f99ec8c82893c167a4760f0b0938283ec16628e8b523a76aa6221ee7d30d0b0f7549825aa4e4f2b))))
(br 64
(k 7 10 0xc32cc5398629d671d0a14156609ab316745167397687f14e3fcdc3589f3aacd5a85083988d720e6e48cf70cef94168a5243e56f3d0a38bd549e851cee923de63532224760e21df23b5117b833ace0b452483bce67ba0c8b94f82ab4599de9bc76126d14e3f91914476a1c4f94f3b13e0e73b53c168a12eef18a25c9f76a0c6b27645a6687a9ea615a7f1ad46c1)
(br 155
(k 7 12 0xaf23276a7c9da2224e3a29c95a7683285da2bc9f3ed148c89dbdd83211665396e14e49c7440e7685a0c3da16c9579b442ca63d864abe0e13b4c51d85a0c7d5b9fc29ca11c4649b69a40e7a256af27cfab508727c62885c9dda8b6088b13e7d4755222c418b14387349abcda224930d73ea1c1f562459123bccb49d356a10e459b46bad4fe3e4649af4d1064f9ae7d1173fab46590941d0b3fc754665)
(br 118
(k 6 9 0x26c49d82ef27682c7c51d0f9da4f1307d24cf728f05608a9598899f44ee1e835bcac47c49cadee49c49cae0acb)
(k 7 10 0x3aa76f912b38c141272b8290f49d1f88a7624711196f923e87a57059e87f24c9da0c8192789b24414f74195249cae9a6d20e2de3e41c4aec305609522dc9d9239ea9c9336c7440d0516ef7958a49865bc163e4144fcec4f96e4b20b278995323b4b20aa9cae0e414a5a574d778f9182f7415967d)))))))))
(br 124
(br 146
(br 139
(k 6 11 0x8d851abe7246d3e32d9212d3d95d14609460c93fa8d361da9eb054e598f7086ce50e7520c9f14ec965cec182933de57271820d6498ff4b4ed46d7)
(br 73
(k 6 10 0x214618f75aa3ccb1da23cd74eb0435d8226c579825acad1e519233fd968709d6187f23c95c9cff60a647f927959aeab)
(br 51
(k 6 10 0x12b3bc59a5646d2b77abc81a563dd874f0b1919378d9237bc2452d1b7793d3de572709b2ae6e4cd1b77996ff0c73b50e628a7a5ea3b1cab5994186c4c608c143893a3cff5e956d7)
(k 7 12 0xa732c6196a8f18e3dd1eb31ee1bc7f89ce465a3644cf69191b1971348d7a32c7ba3c51ace769f0a323cc20732ea3d3a28e1a21acb23cea23ccb28d7ac911e4bd7a44ca3558a39db5c40c43c8e1246c8d8a34d91b538f765964519970d0a71fd2a40d0e26f1b5184fad5ee8f28e31e06b39d84f9923dc7bad6568f2ce4e277371470d2adaf2d))))
(br 141
(br 137
(k 7 11 0xc13fa847127486ce451c7428d1242b2499a724166a284c5436769f23a265426295f272ab8699c274ea25e60d1451ce24c98349958518c3615263a0fe4b292612cea39c87f2d45ea14a48b1428a0a14fe712753e7d)
(k 7 10 0x20e766493f371da968b17fb2c97827c8342ac4324fe27d1e2767f41a8e6e4bc20c9f58ced970d0855792f414960c25789b23d6b2f14930c163a1b4b126aa28e216d1f0593cac38a6e2f496b045566eb12121f64ea34f858c9e5611eb528e3aef))
(br 136
(k 5 7 0x8ba7c5191758851b5d1d9b847b5e7b2313d9b95623cb1938992ac4bd2655a1e3b2b)
(br 151
(br 134
(k 6 9 0x8307135aac276c99b9064dd23057599633b6b864d154189a8c878876484eeaa612d4ea4284791642c3c75324da1ee58ced06cb)
(br 137
(k 7 11 0x871ac3f90ea13144389937acc18e6b608b351c7459855a9d821842156650cf596750bd598bd65b2460b5c518629b4ed408997f835a2c9b638a1315566707f558438eaff2ac3ab1d96272810de43a749db1c8e9ae59e72ab5182326f59a75325147f0feb70fe4ea8c35b1c3f92b29f3935aad827d)
(k 6 9 0x832471d35c7f8ab48dae1970f9dc643f93da993d3e8ab305ae58419647986c260ad63a2ac42b2c274af9ea6425905156a19eb068b2b)))
(k 7 10 0x11d4344f89987863a7c3ec3e661f63b1304fd1cfa2d63b2b0d732e2e22e6bcf465bde560d63f8f6a12464f57a86b2c275666ba1aa30a1918c58ea1a671561566b638c32acfe16abd2ad6e15661304b56585a97a9da7c5aabc408d62ae662f68e526770f519f62739)))))
(br 130
(br 141
(br 140
(k 7 12 0x10732c53871398ff47c8f65d1c4da0e538a723c3f9064991e6d126c12e86d20c47ea68565ab43999629b2f899471274515e32e3e47d364f2b12724e8f6592718b47899279589ebfc6398b2714938854d24c5a6cee3e9f0a32e85b27695a7a309827f28d3ed7)
(k 7 12 0x9dd2418f499ec244ee92126539377b126cb84ab493a761367132d5211254cee924ec5343e9c4ad9dd24a4aab3384a7c4ec89a4b5c5491d0c2ff35e93071036b93e4c84fcf5521c4ad1335853d3ea7e1227d1d16a5398a4493b4cce34714644b5e93130cb2dd3f2d8cb6387d23d6a2d5ae474afc4c35e7ea9abe5b0618e830d7e266b9c6932b))
(br 131
(k 7 12 0x14b29225caca49338c85e95b31a9a04a494952ca5d1622518c317a52d2b29f0b56cc6a68f0a3185ae28d11305322a71f0c38fa6435d123893135e22b512d6ba3a569134744ab5ec24c6a661a488998244cc2ad35e322a688cac44d3162c3c51c7552ab132548ada493189883061a4ab666ff)
(br 136
(k 7 11 0x8ba4e21f31163849fe98cbe06ef24e4f61232c8f26c76cc423d3677997271499ebfd3e055cf4db09568ada3cff32c5161253a92264c765ab4a4c3e671f196a48af5256a1ae619fca4c3c49cd73ead51e1062f9de6710ecb0ce569da77a3c17c833bcce658578853eda4b5264a947c9ea6524ef10ecb093779961c4ef32c8f54c9d8f2b)
(br 151
(br 140
(k 6 10 0x5a53229d5a60d3cf7030ab52b2e9ee1d48365a3c3046154e566b8611b46ba276f56aacae8a6c4cce4ed1356b1c26cb332d5a485ae32c1b6d2ad35e26ff)
(k 7 13 0x5a52195a3c878a36b8af5aaac6b996ff1fe15aff8f8c78992b908ff166c71567f877a4ca7a7863caca77b90f18ead659b4878ef23cce41b06629902c6adc3e7aff8985593ba991f19647a4e8b2b9090f11332e1e41cf449c7662a90cb8e8639f55a47a620c224d469ec742ae2e514559973d99863c5e7613b63956b0d352d4f445b2ea6ad8f8c72ac22c7f63ab62709))
(br 101
(k 7 10 0x47d2b09f8f94595a3c89a5647847cadde0cf2b47451ab63eab1199589f8992b7784fa3aa92642c6771908b24e669dc263ec71792133d8f8ad27d199da26ff0ad26428e12a4c763e47463a6b4f49ca4d1e261266398290a6430d265761)
(k 7 11 0x11323b1f4ac7790647aa4898ef1aca706956a3a8f8fc2431cba3fd4528c6291ec756c642ce769390b6b8ab1325495590a134b18e425498e93f5255a2a4894f9af3b8f91f49c224998faac8f966424d6c713254912225aeff898992a45a98f4906d23caba286b2cc8f63c6656b7))))))
(br 118
(br 123
(k 7 13 0x28c98adccb2631121e95897cacad98a229911347d2b5b92b97a22a921648d8648dfe31ca71fecb23e7628c5ba9c28ccab316e51996838680ce5b9ac33a6d8f5f2652314e65cee3e18317264658a725acba98c33b95ce431e5621731216ff9c856bfd2b9791321689bfe4a4bd2718eff44d9719)
(br 127
(k 7 11 0x9f35c31d3677887cbd669922653632ad1132c56622daeb715a4fb2c2b50f8c91932e7247ccb9085baa52a2731b2dc20d6e569973b58d4c548ad1822556e4790f44c949098ecba48cb1966b8a5c863e47cd732ca26b1968715a5b996b19c88f12f63ab45993b6b92f4ee26b70da9089f21d8ecb8c9849291b8f898a32264d64dcbc58c6dde10eb10832b4c78ccbc4fc859727)
(br 129
(k 6 10 0xad29f0f14f908b358ce48795215a5bac45bc8420e6e53cbe730d0a95b98216e47d249888f9dce4c24c6232b1114bd864463a2429998bbc24b0f5b95a16e892a496524c313)
(k 7 12 0xb15b8b707f9dac66e31ca316e60c851e4b4c15389da9e88a4b210b79dac453e7286a4aa35984f93a27d8eb111e4c58253c8f27d3b2124e23e9e86847ced4f8ca8d9646cb32c42a556868892a52a4353b58addae1fcab4344fb045192b55a1b250de4349d4fb2e270b))))
(br 132
(br 123
(br 101
(k 6 9 0xa987d3ab1c1630d9da0c4ed2f868459b5fe2769b030d36768b63ab442d3b06d9eaf51e23dfe13b36d3410e479173b24e9d828ced174d36cbe1ac9)
(br 136
(k 5 6 0x2cc4194d4b53e166479d55b370a6cdcda16a6b26c8b88f649b6971f)
(k 7 12 0x11f09f63c4c20e6e8993b8fb046091f20e8a2268b23cb73058e44c89a0d473909b9b82cc9b9b94e41ab424c4ecda8b5393b419461073b47b261a28c9db1c968b4a76ad98e6da6ab4598c73585f29d3b459462966d4ed1ec98fcbc4ee1a1469b15a51acc9d93e9ca8e8f5e836a3c9f0c73589b2cc8f2b8ff434b31164db1c34a3cdaad1135b95b1470b5988f60a0e9b25)))
(br 119
(k 7 13 0x1332d69a5ec1c5391ec11629ec4429a8b46d826597a830a5a274d60a224cd960c128c3eac6ab4d12abd8da7c0559a51e7f44c3fa660f665cce3e47a5455a2e49a8e9a1362acbd479fc97a0e8da551311b47926a39a87f31c55926a388911099a2d8f4d2371758ab44f44798ecb999374bc1568f5a917aacf6371d)
(br 127
(k 7 14 0x4ccc71164788b4188cab51d325367f1061834d4751132cea304c732d56931061928e95b1f0c999c1c5355a64c36b62b4c99288522cc7658a58c7326371f18ecb9e9ac498b38898217a0d68b8e9934b8385a98e9365a1c2b4b70fec19b8c127c18293a6ab51d3263e1b48eb1d9615a64d4e0e95087598831169dacd6e3260e1926d10e326773d10e20e770d6589b22c8fa0f114d44d99646ccb9aced5ab1)
(k 7 13 0x11e3069e97a9c58a5eb304d96621c60a551e750950fe57ac56e60a0c508694a8869fd62ada685887f31e5ead648c92b6233723a4a856c6d11588a686ba9ad4329115096b4515a52d930d28a3f91d1746b5aaae5f0707d8da720ff4d5699210d4f69b39050c369aad09731d5a53b265f13))))
(br 123
(k 7 11 0x85c64a908354cac9da1e9599220ca74655b2f283250629927f43c4ed1647b1ca68a720e6a85568a72cc25771a9a7a8312b4ed06a95b89dc4d473910fa0841cc420e77419792ba689ba574d8c8ff2a62c5473b9c8a09c4ad09da266da0841cee434d4e592cb)
(br 127
(k 7 11 0x64c844ee5e9888b1629b1acab0fe58cee3244cb11628998672ad21e6b96a10b2f8c8a6cf46ba26b59c8d720c9c8836ba249cac552b713932696193212721ad934ba9c1c90a5e2156221c4ea0e724e49dac55213b4586d43ac447a7592cb)
(k 7 10 0x27697cc54d21e46d076bd0446d07a092b35e9aa91374ad0f35d6226e959aeb18d92183c643587f2266b979212c53b0e29b9061fe2620cad53cbe9a14eaf41cd716f1329e52e0e6b9214be6e8992e83391319790744c98cbc9c9855ac9))))))))
(br 132
(br 94
(br 81
(k 7 11 0x11f4aaaca7a3f0d2468f11332cde3249ca063e4f91ef7113508af8ef4f9f45095e363247916e249f44191747e0285868a120289996779f5561a431856a028534cd41e55a8097485a0e4db251e47d1341d0108f30c9b9b90eef409fc3bd4232cef3e8814187d4f8ef06d40a6c409567d5690d07d26cb32a96a83a0602b1)
(br 63
(br 71
(k 7 15 0x5d4144dbdc40a542b4ba828ad7b883a36814a810337254ef9793b7ba0aad40482b5c6b691ae2b586076ab3e87330d2a46e0a11f496769b7b9dc2b5862b4c91364652d324ef569747997a0a32dee30caf4ad4c5a8af319561df1b9a8af202ab0f2ad2e85a8f2393e4578d75087955945fe2b50147ccb29681937858518db5d6e2b477abc8da6c4de36d7408af26d933d)
(br 101
(k 6 8 0x2556ea10ab9a9535b9929721a5590e2c5051128711d8f8519b9f5fe9f12f58913b591b15a41a3b2f9a99210f391ef0132436a3b4b12a64c6dfe9b)
(br 91
(k 6 10 0x25446d2a2aca991d32696ff1ccd71f0835095e2169f46ca58a1a6c343baacfb130fa1567d508af4ac1c2b47d226261e5423fc8da052ad7)
(k 7 11 0x35c535ae9728e6b9929b23e416261f5de112b119295415ae9f15e55c1c579564ed1b2acff21ad71aec94b8ab1ec8987d7789ba8e416b63b6bc6d3e1032d284c928e649ff251358695644cef12d7bcdd020b150cdca5bbdfe64cbc4d54d8c8b150a0a64c6d36ad0ff0e68d8d73bdfea14b82554273216a59fe56e36d74f8891f443a8556c1))))
(br 90
(k 6 11 0x2ac814ac0423d423dd1312547d1cef46d3e09b967477ba3ccb4d9d45595e11f254d88f2dc872acaf11e43a6e721969b256021de8f12b0720250845aad2ab7305ae8907735d3e1de80a6d96b1)
(br 153
(k 7 11 0xab23c57956950ff2ac9f23c95809d4479057f8793047f91e77d1c4b96e47916d75089e9e5470cb4b91f0116ed7558b723d5e20ac11057fadc3bd0547b2c82a266bc6d3e8906bc6d2e35d3e1fe8b1fe9709735e369f56996b1)
(br 162
(k 6 9 0x2dc89a7c4facc9b0b345856943254da3c3fd5acb166196a19c9921fe9725e9b23d5a6b04a9066bc6d2e4f83c90a9f658850ce3e87d598ff36a2c1d485248ff36a5d5ab1)
(k 7 11 0x1071963dd5a6116e56abc5591e246859ef251af1b216cb4f9e42c52a4d95b1970b1dead95b6bc6d3e8516e659361ae7badd4249480cf4409426b202894784d8ff48d2eb113624aff4b92f1372547bdd5a20e65a2c0f7379ff2f46d5a25e9bbfd969b0d79786b2267a136ad7ba3ef66d))))))
(br 90
(br 100
(k 7 15 0x10710346cc789a0e6b47c9b9fed71ee8f0a71f2a389a0e6d08f42892a0e8f31d2a4bd0740cb483a031d09b1aeb70ea8f32c479371b11b4d8754789b65d4dff3d1468da0e12653a0426cfe54c57ced4e499e44991e4d9d6724bd3b08f4d926759284d91e751464f88b53936478af26c8f8d89b23c57a4cd679a6c3407553a4c80a3d5e12a519fca76b8255fe81a2e7f29c9321a7f91e3fe7a40e5e899d536ad)
(br 88
(br 107
(k 7 12 0x236a1092c0cef4f50d8da9c534af8da7c1cd2a55c1c236734a84a9131b5391b4f84f4fb1b435361367d22556e9031c6d422365b1ad2a46d3eb72528688709e579de89558535de6d4344d54d779f636a3)
(k 7 10 0xcb4990e57c344595641cef519f422cfa9b035996b75088b116579b48d95e43cf44395f0d538ab0fb1b434cb4d9d49d8af51a4a495960879a9f60f011de2262ab4d779f50d8d889844e72ab46dde7d51886a9c46cba8685f3ec4d6e2ad1b21a2fc4ca72369b08f9f5568dbbdd29f))
(br 73
(k 7 12 0x11b29c2b636ef10d9c87d8092f52d5b07092bdc26d5b2f32e1a15ead83ca49e9de41d1f3dce923e23c57c6ddf3d3a93747cef4f8549d4839de811de5191f7b8578af372add26956c4429ccb0ba8f3a93e4bdde27e1af923e3a5de2b64da371f3bd3e29c4d8ff34c7c40bbd5b05065c5e3e1168ba074b83843b2d0326e2beb697c6ddf1d)
(br 79
(k 7 11 0x47489c2c8987d47966222ad4dbdc0958dc14e61f273898899fe8b11351aac56a227ca3b1b779054a5330f75b1823fcf74b42c56e2294a3a2274b56e0b1b6b8e923f11222435f227b1f82c6d367f246858871cc1760a40cf442cbb1147891a16899cd6e4f50d474afc4c8ea0ad712a42a6e36a7)
(br 91
(k 6 10 0xf914f1d40411e35abd0234ab420e65c45294754244d070e6cb29d1628483a02af0e9559f51e750e9888632ad29408748d6891119ea5e74a3c5494e8b3a91f10255c4e0ad7)
(k 7 10 0x4d41de8b3e8ef202810ad414ba7d4788e9747c9f438a221d33b494d2ad4d9fc45856c4488974f24d52a304ad23d02a720e23674c14968819ec45ae8921a41ce91d2569ae83a9d1620a77b2c3fab49791f4be22e94d94b3bc808ce4951136a1c9a8ba4f5fe88a6c97a0a4467aaf10e82911749f51e75))))))
(br 86
(br 100
(br 127
(k 7 10 0x13325230e9af713b4a4ba4f4659372f1ae9527a979ee4a99c4a94b1fc069a7f05d94ac463aaa163250a98fa1b2fa283f98e9b9c93725f251366bcf6221364bac52f25f0d267079489526c4a99c26c8fa589b4ac044b91e61bde9a75)
(k 6 14 0x14f14e1453ac35372f12624e8aaf0408b10a69e4ea2ecbe1a9b9ba0e09326e6eb126e94a1b4b6b9fc25536c721a6391e0a357d347511f3b92a0f0126e8992f4444991663d363ef7))
(br 88
(br 130
(k 6 11 0x126cb2cc45877b2d260cb46e666397c51acd3e7d226156e977a3ec30cb3f91b51865a5eab3fd1b3c9293fd1b1567fb2cda9b0ab7494b97a36d7)
(br 166
(k 6 9 0x27c9328ccb1423bd366bca42549b6b89326ddf1b1364bd2626c65a4cfe1b4a113679a28a126a919e5470d14630cfe0fe77d1d1124cda1967f1868b25cf2ab13e0e4614583fa5436a2d86c7)
(k 7 12 0x4dcc72ec5c458931fc61a2cbaab13e4b8fa27c976b87f1b440956794d9d43289b35cba16686bfcef41c650d726cfea13aca45187d3f8a10aaa30ab4d9e418d2635d3e51a14860b69b13e4b52627cb68526e998b68b0955b88b5391732d2645d3625e9b32d567f0309f516c72f92e4bc7ba7c41e6663bfd6735)))
(br 130
(k 7 13 0x639fc3faac0fe8b23cf24ab0c23cfe53adc1b5fe8d96e1fc7d658d760a4c1af1b9a8cb23f1b7f899c7e221f425e8fb1cc23ca6d5623ecb498cb44c9718ea92bc42d1b44cc23cb5d6e35c97bbd131271f1364996d8675236478751fd8e2364ed967f7f84d982659fd562542acfe6387f7fa6c8f618ef47c56e3ec11de3fe3ecb499a44d93e3bc46d3ed7609662268b2bc52cbaa791b4fb5d6e81)
(br 136
(k 7 11 0x2ac478cb559fc5396e1967f559272f15653926a31865b98e1fd56e9065ca64a1969330e6e5363ef720e3c8935192327dd27ba046394e304fe116479e4a107f4dc5d8622c9b0fe45a9d561fe55b2c28eaa50b05265d0a197826d96ab1aeb73c863a6c3e9371f7b8b723e77b1dd275)
(br 142
(k 6 11 0x41c97994a10d75b8809df37619e48d88f31ddee904b91e3faac938388f9fcb71de93978935183faacb724dd2690a3838af0c399bbdd24bce99692f41ce9509011aeb70b6136a79bb0cf281)
(k 7 12 0x83abc1ad0ad704bd27073bcb61d29329c97bdc53a8c86a36749fe6ec30ab8cb1c3a9177bacc1267d558ef96b0428ca189a3618235d6e5d9783fa551328e0e3bd070b392996f71823dd866507f898cb4944d8c761cdd137ba84eb29))))))
(k 7 12 0x5343ec6e3e89adcc132c4d8fae90cb3a56210263c4d6e831135b87d11e7fa3f4d6582c68f1303fadcb13ec7e3631c6393b44d0b5b9f48998f2d74a7c3a4cb07561b0440ade3f1d2362add246c89a36a36087f86d558a48db478dc7c47c3ed1d2f8d8af55c4d6ed7))))
(br 142
(br 116
(br 78
(k 6 12 0xd7166af09b558935791310677942af6381d556a1609230379370f3d94713266a59339ba57174b56622e46e6e9587b0f6a389abd92f915e2cd111ae3050e57a05564c851ab44994287abd9307)
(br 98
(k 6 9 0xc31829f32446cc74f8f2af1073e4c2ab1f226e1e26d6655a642ac813048d843d3747559e60a5150f83ab411687a660e46ca4b1e0aa9)
(br 86
(k 6 9 0x2ce6eaf0ab5b87964b5c409662bc9b6386391e7517586061898816b9fc1e5aea75b91b2dc958ea6bb05270507f5b823d6e7f24dae2dc5ba4d5e1274528d8707)
(k 7 11 0x10ec1047a9cde2568f0af95c6d26c30c12a526c708f226c7619131272b57895a3c2da16810a330aadaeb71493c87915661b0410f55d24c20fe87aad827d16e6d5085395644d46c325255add2a182a11aea90995b855a85827d057a3cab5ba5616ed))))
(br 124
(br 137
(k 7 12 0x2cc5989d5e89b62cf43bc6c1427f5e82acfa7f29d6a26c8715eb319261b5c6b9667d0af508b53ec6c4d89b21d42599ae3ecbd3aa302acc2a11f4d74a8509fd7a2843f9f56ab703ea857a1f4a14a8950ab3f9f56acb17a14ed74a93a31ca727cab628c52549d0a34ea1c7f9fc10e9d518c56387721cd73fdbc670ab638875196113aa3768b713a76aacfe7d508a1254539424e52f62a1c5587f519f56ac1)
(k 7 12 0xd740cff2dc18a1e5667b26e8f28d3a5ac447f9173fd6acb1829782aca797a6453942c1628c10b73fa657a2bc0c2af47c6c23d5e6badccb13e5b897b5d4ec14a91b15f2f2222be368f11e9e8a135e5ec14e82be3688a3ccb1825b88f65c146588f5791132d372f5acac30d3a12f4ec4455a658a46c3fb2c48d3aa35e84392b4dcbc829565092acb28d6aef))
(br 118
(k 6 10 0x88cad130a3c862230453b0c4c8c756a6e5e264ad12956b0dde4a45b93264c6e27031de07f5bce52f8f85bca49918228e99d05521dd3264c6c2549d949924cb2e26ff)
(br 130
(br 84
(k 7 11 0x20eb71135b996c73e8b741e3e950c351cb7639fead061c1e5247a365ba9c959de83907988c132c57b1d1e2dcc718e7fb063e20e8f895479756a3bc57c1c8f29247a0f1b23eff56a4c44dfe31c98bfd299783b926ab03baae96ff8394913251d3f1341e36c5)
(br 76
(k 7 10 0x11b41cc318eaf1266190757adc41c8da8cb73faf44987f9fc933e83fbfcc7619364bd0746d5ead2268f87fcc65e3fc77156a3838b70fa62c4d078d9e411e3585b8fadca76190e1fe7f5e8b318e53a1d8ac1)
(br 148
(k 7 10 0x839dea330495a2618b138d8a712bb0a4e0eb514f51e2695895a26b728cc1978d73152b8d824cc22369351d8430982519be0e9513614630c4c49cae5e1474fb5c3086149cae361867728c5b926b530442cd79f8afa38b5499860ead)
(k 6 9 0xb0a8c4d9471b20e65823ca361c1c7f9314ae0e8dadcf2950ab24d9609334aae0e314499f49b23c5bb5e36b51473fd56498ff46c8d9fecb18f3fd3ec73089f24d6a1567fc1c5bc6cf2ad))))
(br 100
(k 5 8 0xc73fcbd13acb08f1ff3d28d5a1e423cf2875a87fcf4479968728d3b11135898a3a594b9b9ff07)
(k 7 13 0x226ad274b515a2b452cad40ad60e0b355d2c9d20658646056a6caf479d696b5889e4899072dcb33c86b3fd7a1dcc1628a3079a58ef47d4711077898439de4210e57d2d470712144dfe43b2d3a990f244d6e3fc9d2d5962d40b57f8baab1ae9316a87a58b5899dca383859a7435cea2ae96b50c7628751562cceb4b5aa1c5aa8e22a9))))))
(br 62
(br 107
(br 124
(k 6 11 0x4349d09f10f809de1fe26c34ece44ad6262c444be261e52f959564ad6244ced5352a2267f1ac28627394bd7ab712a0ab77a8d622841fd1e55a556ee9049a8d3ac1)
(br 118
(k 7 13 0x3fe321630b25e1fc7958bfe72ad0799c86d556324648cc15871b18658c448992b524f246e321392561e8ca26ab46c8992a4e47358cdc9ca430d858869e427c8b89aa453553215249d93b97a371915a27d62224b354ce5feb708da8aad0fe51ac60a12aab1330f27f1b66e2a61a23caf2930f55c2d6ee9)
(br 130
(k 7 12 0x2b5ff2f41c5896f1b4850123695c44147138d913838ef90a022acc588a24959567f85b91f2b8885acd42d48955cb45e96aa2cae0e1b4a317a8918a5897a569e44d8a31e53e47ad6374908da157a44d4525e9dbfc4b9461fd3f1b56c642568f2ad6e24c47add5a26c9f1494fc6c8f1114491158aad6ae9)
(k 7 14 0x2b4b5051a741566b0c255a7546b59cc04e907fa0ead8c8b715aff9c84ecabbe8ba2aeca13b3b2ae6ab516ab713a274a355c1e0213a2dd6a16eb5a6c0c2dca309521e6aab5ac1dd2b10368feb79b8be2b745839de2dd073bc2ae7a08751aac9b58c056a62c444b883c644289f25cf25ace5fe1134fce4c11fe1b4b555c1e02bd))))
(br 127
(br 128
(br 101
(k 6 9 0x13e55889d047959a643c8752ad52247414cac41e562153278285487f3cd05054cab4224a9829f24f53b224f9136a94e562b507f4d93e8296abd)
(br 131
(k 6 12 0x55a8f3511737082a64b10b555af6434b16a2d6222cc752dd414453222c22e223baad625e83c9124c9ac568b75496a7b08931966184569322e912792a454ad4eeab15a5e96a4485b9d4b154a2e0b33)
(k 7 10 0x89aac4b91e0f34b5587b59a6455af48993b4cc35a655a23e612144c87f42c657ab711959a6a7c840add6a06b2a4998fe79a6a6415735594f2b15685346442adcc12d57b3906d2d5de2b4c51529cad63e11e214f7050b358cdc5885aa3cb782c7e6711)))
(br 124
(k 6 10 0x11b0b565c34418b115658a743c87f50af465ad67246ccb4fbbc4da362cd8265899c6d3e15b2556e60827479599973d4ccbe1e13d59a644cd56c10991969f3c9332cb0f1fd42bd2d67313)
(br 118
(br 156
(k 7 12 0xad041cec58a174f1237b89997d6e32b31331fd5a6084cc854b132b15bcdc4e8795687958b2c2f55a1fd825b8b72f45998e99978a930499908990771fcc75696f4b16f3b7b827cc72fab499132b75889d2f43cab44fac4b4a65971f0ad156c117a55b2c993c84997a4cab65e32c55b0642156ad264525564cb2d62ef)
(k 7 10 0x22749292ad1378c8a5ab63e0fe99ab626b709941913878226575baa49b9333127644e1e63c655b2f0ef5693e27e26226ad27e620e2ad27ca3c4ca698eef8cc6c13e4c55a79b484fcc53220c4e8f29f0fe3cab692cb))
(br 130
(k 7 14 0x54ad45b932265621369da36c52c55241ccb16e995ea0c226262a454ad4ef8891f26313658629495e96b1f2b699a8f138da7c4bd970f1de65838a2665af31f41d3d3c92f54899c1c264a9388996593d77c7e2203ca658a21e7958ace6246cef2224ce9a8dc7c3f88f24c54a2e6707a48bd8bdc4cfe26c8b4ed8f2f12e45c1c44e9a1fcc738c6e32ad)
(k 6 9 0x4e53aad1139cad4568ad8399620e89adc988d6cb0f2164559e66aad9cac443cad3ca4215b2f41e3243c9b824a86267f0f24dd1344adc0f25aaac97a5c1c5a8b123c9f3cb2e72bd)))))
(br 137
(br 118
(br 116
(k 6 8 0x4ea7c859f24ee1ec10fe549562bca32ae8e0fe8b0fe9b28d5ac3142257474ed321324fbe44fc2e6e12ea12a4ad8683fcacad13b3bc3d56b7)
(k 7 12 0x256f91470fe9f2b6161fc9f7ccdc2a4ea56aac0ff2b7cc34a0881aae921fc778ff2b7cb043f855d2455be65607f558f74ed255a2aca4a74a493305434a38fe2ae66f94fb2c86945436628c8754ac2dcc12668b0f7ccbc40c819de54ab486a7e8227d4d8c86f1fcaf1331fe9aa2cac1625ed1e8a51ca31719ba567f4ce9aa0a7df31b))
(br 124
(br 91
(k 5 7 0x13f1b2ac51a0a55939a691b414588ff4d4fad42ae0203b429fd060773fc6d3ebd)
(br 96
(k 5 6 0xb525e6297ab30994ea8c46c35cbca34e84e9ad02ab)
(br 101
(k 5 5 0x4d90f51956b514643c962d4ea51d3321a559fd3ebd)
(k 7 12 0x6f4eaccab156c705589959a74b52f61e0b635ac4ab13b4f8811bd32b330c4ea1a4ed3e55ad4bd9ca8c3f8b52f65e778bd266562f4b528c51932afa382fac42c50ac50de18a49a3af44e9611fca6b150ab54fc6c13b87a8c9f1064fabcab4e89b18e31cc29f1364e89d18e614fabc30a729aaad8a4e44a93aaf0ce9b28cab0de56cf72367f9aa462bf375349da3a7d6ae9))))
(br 130
(br 141
(k 6 9 0x5a9d45a94d8c85bd7e932b12e0ba7f2bd1f4d85d32d32ad2562b4b39d2b12f48faceafadee20c52d69a2c4c538d245e96262c6438ba68e9f)
(br 99
(k 6 11 0x9527d62a915685a645b95a5487f315332f15a5a8b15487515a5b9fd32cb16e27d6a0d34d2655a067a7a5e952770f0832ad2b4729e9da8e2d69a9f13ead5894913e56cd54d0da4bd1d8ae9)
(k 7 11 0x1bd32cb09b27d62e91524cadc74a0418a9756853e6b012932b075578993fd1c2a5161c52a448774cc3e0e16244da43f93f49112254bd2b4f254cd444889264fe5d658792a4892656e2c4c50c53cab4878b795889a3ad5d2ab)))
(br 94
(k 5 10 0x15a5b89727ca128def3916e408a0ce61a20e65a826096b4946460941147355ace55701)
(br 88
(k 7 12 0x7bce451d23157353c81bd23a68599aa7455ad5462d456d356e2646393555ad44d4f254a469d65896aac28d564ecd60f0110fb589d9c92b4c5397b84e96b0313a55c1e5e292f791831d064fb145188b63845946c736ab44193e258de91a741fc6f2dc7799e563be723bd3eb5a683f9462b44198a9f6390d31d6af715a256ab5ac1e6ae9)
(k 6 8 0xad2d42d4c2156ad27421d460d6a355ad673010a356982e918e6287bb1d231bd3a1bcb70a34e89b32d8f230ee5196e8387f31c9d65d060299))))))
(br 97
(br 119
(k 7 12 0x1013e413aa3264b12f6020bd9ea8df33915a2648cab60b2f0a1162f943ca3a99019b8ed988ad0c523e93a7697012969ebe42a55b05a2c442568f2ae0b0718e2c4a92ad8a18ea907f31ca92ae5703256f976858d351112ba2bb44468b07093a5e99a574f63845ac4753b493a2c155ae9)
(br 131
(k 6 9 0x4ec3c6d13a55a8d622f643011112c58a18335146b1137a2c455ae905795b2b47888a930f05d2b69f0128b2b55a3705)
(br 149
(k 7 11 0x2c4bd44456895748ad4849515ae947bb4588bd6096e88c041e495478b79e82bd8a769b420d8a4a9fdd2f922231d5a0feab0954d906c774808330a55d254932c75b84a93249d14a2a6e3624cb71321d4ed4aaac3cab51f05)
(k 7 10 0x87c0486cbc4aba41da749d4444ed74ab51e1d2837b84e5d28f03fc6d627b8b12bdd2837c85198e9094d446068f80cdc7696e4ee1e22d5a11ead82851af4b714628d3213aa35889da8d7b39047a8d3a3dd4b11f0556c46031f))))
(br 87
(br 131
(k 6 9 0x2b4b526486ac42ad8a23cab5ac44bd15a2a72b47895c3d57051621469909d35956b1266a5c460209d35956b112b58cd4628ab5ac45d246cab126ad0febd0932acf22c49374ad60b45)
(br 119
(k 6 9 0x40491be43e4ab93893d2cf9a28559e480a62890359574b93be56b1122249c55c3c49830a051187cae0a10249cac24c49ad657277cba4a289f254a327242ac49c9114fba495c9df31b)
(br 89
(k 5 6 0x7c8994ee02a320a7c8f93b5332f13707b99d160311)
(br 149
(k 7 10 0x4ec276768374ac45baf45ac4417b4d5ba230111b31d5a184792a56e16e4f926c774863ab5111562767f24d8ee946d361123a56aab236bd18a3a56a930f2749323a8ad2d52644add1f05049ad5458d9322544093a8311b19d2ab57496e156c507f3caf446e962565e46e0a74ad51ef9)
(k 6 10 0x1034bc8789dd1c933b606e90b7276e9418444ed74ab456a6c76a2242d3b217110b79dbb5d2838193926c81a7628cb10c51fd3e49ba636837c9394460337)))))
(k 7 12 0x2c4b574bdc43c8f888952a690b2c5a8e227d97118f921445de15a4fc6e322c477ab45887549ad5d30510f27d62828b55e887ab487b14548ab44ad623011de3144ddde95ad622082a3d6b2b8d811b4fa56560eb4977ad5d2f9111818e9445ee16259bdc4c9d231d5a77c0dda10631e1e9918ead09a419df1121e254ef5a89321d8ee911e2b4908ef3696a3bcff2b13b3fc3d561fc5aa4ced63b2e0b31))))))
(br 152
(br 118
(br 86
(br 127
(k 6 8 0x1928526e2656f649e46b8d7a5a0a27e27330cb35cf232c5eb5e164bc7ba966725e65982939b92f3dccb1ae658ce79649fc136c98f90b65858a1566c7)
(k 7 12 0x196791055e9264fa144bd922f4c942d142acf765881649fc5997a64a8c30b1c428f2898609453cd26061e442d147f28c4a936c77bb0c598749fc2ccc2c7818a7146b38590b40c9f0f264c3626af0952d90a1d297d14f2524af1162dc8f46d0a23d1b3ccce16d7))
(br 94
(k 7 13 0x89828d0247a0cd797c142bc9b15eef3385b91eaf41826d32af64c0c4f8b323d5e14b2553e47c6c5092ab76bc2c3f996494993691925ec9429820f2b38c989a362ce5e9930441566284956badc648c93683490e9f324fecbb78cb1633916ed70792156ec92888f0ef8d8794bd2192a648f9aeb71564fb048d86da5b2cceff)
(br 74
(k 6 11 0x1d261840cf763ba47fb2d62216af3fd6e832363ddd26590b3fd6e9f1fe11e55ba455a362add30b11622cda428f2ff5bb5c40dd235c9ba3663ba4cb588c718ef735c4cd0a4cbfd6ec9)
(k 7 11 0x2cc43946c30e69593e3fdaeb70833984fa6c4fbfd6627d5e9909f7f986c1186266720b339a6459a6f392bc9bb0d0632caf23665bfd3e4150b1268dbfdaeb11066591330c4bdfed7509033dc7ba5eff59913166e91d289c0c4de5e59e26ff578e944c8db5c6188357c0c3a52f61bdc9da3665bfd62c9))))
(br 130
(br 86
(br 127
(k 4 7 0x2f92b1f35d07276a9b2c1e58a2147958952b3)
(br 107
(k 6 9 0x2c4a72234946449966e9024e8b2b2da168f06d2d50231488a9cf2ab0939790b8385b42c83a5e889266d10b49b0453ad50329)
(k 7 12 0x990a71fea6478bd2cc939483f9b462996790d2b555836a658f2f10f1561a526b5b1879204b159ba42b65f598ab31e3e166811268f06d3f8f2ab31e5711113949132d96620c4997ca788895a265b16e8994e16f2b47c2cb37484a9322d5268121695a3e0eaf1118fa0e09b3faac83a3ec641d1323e89b1c458993faacb6c3)))
(br 94
(k 6 10 0x1124ca6c4fbfc2dcce1124cc4c11e891fd36cb8789b1828123c65bfd06305af2f1025590f20c95a3c44aad5e2568f112ab618cb7f823cab44a5c7f91e55a55af07)
(k 7 10 0x990c1418cb878896bcbc4c86095236a2499888579528f12f87aac6d74b1443cd74491154844bbca71622ea6c47956d774ad483861a3c6ba1eab09343b1dd22a4990d755c1ca3906112ab8790f31d3ee9628af1d29b1d25904aac58e3a51155c3c10e9574a7c2228955b5d6b2d)))
(br 134
(k 7 10 0x10723683a52b525e7b859bfd0794ab42145b99683ca5395a8f70da42b0c94b5c30a329c8f2ff56ac4284a94783c912ff4956a2c49dc4c4dcbc978f222c971e562174cb3fbfc14f2f61bdd5ac910a1e51e568ad6486ba256e0b544adc43c4b9fcf2ad1131375b879193f96a8509f3c843a6c9f42b2dfebd)
(br 86
(k 7 10 0x26ec335c35caf2e96b2913229d376185b2cd362d5af1109b5a8ba26529204c7b2b242dd02126812528f64911595324a460a223065293126c912ab16b82dcd422cbb11116b110a36946c961c1c166819aa229489d96c45a77370a71fc8ba58a39d88563b2586f7)
(k 6 9 0x4d47b9de99a1e368ef20c55c3c9f96c4420e6d619365986d5390757b244f89f4d9ae12a5d04dca61e26d296b9b56214ed72bc9b11e2548f6b90f073dd92b5)))))
(br 162
(br 107
(br 118
(k 7 11 0x24a5baf43a495d260a495390b192d25fead21a92a221e4358f2bd1fe3fcf2b19c92564858c15d23a44bd37c2a1a27d0d3fc7392ac4bd7ca145797a8d86189758926ff56886a2630cb192be54614664926f974a7408b26c45b0cf2ad23e2148b89addfea9)
(br 94
(k 6 8 0xb713ac916e64cec4fcd723232648b741cf2ff0792155a1e485292951364f9c5073fc1427d0a1fd2a1453a2856e16ea127a4aa7582f9)
(br 78
(k 7 12 0x24c97a0e1ac2ad470780a5274a044655a51a0e29a712ac9ca9a15b52cd632ce66aa38090315624e530774ac4a0a7215e7b24dd22b5fe2768ba8e02c915e44d0d13e4984fc4d922bcb191c944f8409ac656187722e6b1626564ce5460eb3d4bc4f92640a8d822cc51ac4ab1464ed5ec924dd2f9)
(k 7 11 0x2227914e3aba60ab51d21f34d11ee95b86490758d358a1339ec44a4a530520a29d922548726d62e95a9b41268da156228c26ca39c9d2b1202c95ac34465620a73c84b927253ad0492a5e8ca72ff64840a2222285588949fc40a9c29e46949d442a4d930313549929444ea2156307748b709f5ba0494a5e8b8b728902a71195249f25cf2464e942ac44a50325274cacda60a4e0aad))))
(br 97
(br 86
(br 130
(k 7 10 0x1014ac49a57071de9584991e0f5509342855a548b1fe55a6cf23fcb74447f9e53226ca724d531f0ea428f220e95d3cd28f0857688b0f22d12a53d1e69b7877a567f256ed3387529d523bc45c1d1f23f1b4ad26e9)
(br 116
(k 6 11 0x8f91a669a1b65211e45cde2226c3ca9d920f34913747abddb0316216cb19a8752143ab065229a94d6c9ba2cab88c1c4bd4e9b8949bc7f898a326c8b14631d3626c6b17d165108ba5a4e3ef7)
(k 7 11 0x272f71ee28cb28caf44290727632b1162898b144dfe4e5eec90799c88fa27414c90723e2ca28e6aa6c7cf3395884de96793142645351679a5c7e2211e790f78fc443a8a5c7cf32564c047785263eff11f3cbbe9647d2b3be5e2850d8990d4dd1309b22c93a4c7deeed)))
(br 78
(k 7 10 0x4642f4b14291e51ce451b248fa3644c41c44f613953bdd8226cc9518c91e449c851eed182296ef183133d8b110d28c4e3621e9c9371329c9cbbd464ac64877c8d2b9c8ef88cf51ef90c547e2220e8322283a9d323e58226495b25111326494b88abd1e32440a9c9ca229b23d4701)
(k 7 11 0x12b8d899839794069a1272b749b40a17c8e958858ba5934d368a913958a161ac50929e56e1e5d24ad0f60882b0429ca3a5697a6e064ae0ae9548f93a486851b24a71268374ac44ad057493914e41d061aa90a93e61e3a52564a850aed076a851e11f395188f3fd054c8950d68f10620d324aac41fd3647a8d0a11e4aa8c11e7576a8582bd)))
(br 87
(br 118
(k 7 12 0x10646d5b0313a50893275d23fc74c0d1e0f2589d303163374d8992b4f9538569a4a1064cbca33a50a9959c9446d52485920f32524a97a36857c82ca1442aa4539e672058a0cad13ac99dc0dd30d059106e94e88f3a55256847c94ad5ebbc1aca1648a125eb34c96e43c59a7c42b25460f6c91ac40d92a119254c3451952b3568136571ae06c913e64a744096e64ab5d313)
(br 94
(k 7 9 0x11948cb732459a0eff2568d86b838ef41c6b25683a3cff05048dde89a8e724dc2cd471308f4ccae5e20c429072b1471310aef1de95a3e362d43f9623248bcaed29ca14388b264a7443506629663252b479e64af9)
(br 78
(k 7 10 0xb1226979fec91074c841c0d07588ef4dc5893255c1e222651b1ec4da4d92e91461e60e58889946b31674d4c87b28ca5a7695a3d920ab9bab62ae0f3316626c8f2ce6e1e4a9778599e4a92660f4b88c0458a5e8d8f60f697acd3220c649acb3518c94783ca72810f240b25d2106479df1122686a5664cbc8993e9588528d931b28e64ba4598a364ce4aaf9)
(br 86
(k 6 8 0x899399786b44dfec926e839294d50229b074c84d9fca726e95a4d92e927228d4b888959ac444f235acd322b69bc4451847cf54b3cc959301044d2b749fd3e1fc1e499959ad6e0da23d532b2d52705)
(k 7 11 0x3a56b0523641c3591f2b5b89309395addd211e5bcac23cc988c04889019288f3243251f2ba6be4415262549b24d0f58992e95a8f91d2c9023d272b7c841ba562444b18088f404e964d358a6d043d0b075899220253a2651ce4839d2b1136538979e51e5b835c4ca751858a14b724dd2f907ca8d4e1e536236793fd0147b256b0d)))))
(br 127
(br 77
(k 7 11 0xed17a76c4c1eef93256a1b4852757a08559bb427d0abd4cc946296a4e91319d7a2f5db1b0809b56a3bd014ec4427556036c96029d588c9222588b143d017c9b56a1d49d2147caaa879b57acb1250eb2f64a3207f3c8eac92f420cf2b19c8c927264a14a911f44d25648cb9c864c969279768899498f99c4296a9323e47d26a982864a723251f65ac5050c588864a6f114e63f4b09aac4999cc4e02ad)
(br 52
(br 86
(k 6 10 0xc92c5190cb3c84b93f1354925a491394bb44c92e266ef07f3d9971f4f91e2a56620ec11de83a3ecb49c145899223e47d2e2244455c1e6a0f744cf64ccd665b269a13e49b2c4f91e4bace0b01)
(k 7 9 0x65aacb1126b50aba6b148387741c64b2d6b0d2268f96630542166c1226b754847aa4b113254acd0aed12e2ad1e2c4b32dccb41855c94cb878a1648c108f45957251058f8264fe7789c6c58850a64833fb2d3ebd))
(br 67
(k 6 9 0x1dab31da5e901598b316aab47c94202b33bd6a0f6ef4ec447c87cc05de4062613eef13f13768ef2cc675eb049c8b51569d80c1c285da3257a2545e9daa1338b549844d3b58a7602cb)
(k 7 12 0x82ad42c4935a8ab2c48db258a6d0f932465ac56b0d132649135a96241c35a64c15580f2f907992a9a992c6770159899022a64559fe02b1325969d0589ee89a65661d45263e77a269f6093747c5494227c59a6432636a142c4d6e2842731f44cea9927596ed13b5993b4783c9329f608b32731f13250c4c8f8c9899ad6e0e24aa7cef0c94b91f4fc4e362645589959dbc5099d96bd))))
(br 77
(br 137
(k 7 12 0x2c49d0ad4c8ad275634725e1ed3ac913a13ab118e9956bdc3a5625e8e94bd930d06d6289ca1e2153e64c356a192e910f1bd92a34e8264a36b16a42837a8d3b47197233257af91621d26d5a97a2931f2cc5a952e956c144941429f4293ae9598851469d6489d12587992a30517c9928524a995e8e932464a744359279192a956bb45a9410ea40cd55a2b464c359701)
(k 7 12 0x24abd768b32d456a565a93ab174bdc5891f4ace95a8a92c5da23f1b5e9194aced25677919b5a22748f2b103aba56a9356c1424c4e88f5ed1c5ebb4c99285abbe2227cef20b2b8d84ad2624d3a27c933261ab574be45893213a5abe43e56a2c53a1d55ac99282ae3e0f27547ab48f9de47a762301))
(k 7 10 0x1d23a429dd2c95a864ba58a6d13513e658a751be429d46c95ac3430453906a37c95230507192cb80a74519824fa7264af4284994295228d7a2a455c3c1f26550885275d29f6083a90a214993a60a9f65859a8c4ec9459942868b133b2c27c9d58ba592ed))))))
(br 52
(br 127
(br 182
(k 7 13 0x8508f99aa602c5192b511e6b8f95a90726711629b441c26d92cb5ac344cca78ef298994913f8d835a4c9723c60aacb399ca60e13b659fc8d86b2ce5ec78c9110b383c1464c9416647c151399d346290f1fd1e465673580ab44c8b3285823046badd1b548b71aea94a889b2d4743c35d625b96719429250a93b8ff130ee3f99677d2446d2f4dd3b1dc77997533f8a963c655aed)
(br 86
(k 7 11 0x3b5052648984dcbd1333b241fccb898b10f30f2169d9fe4a47d3382d2497826e1e63cbdda2764d555979fc97b1e0b191338fc442f505a49074666a0753d862c1cb323d569dccc63bdc9b8b31326b99c4e9b01)
(br 94
(k 7 10 0x46df29ac4d2f4145b84fc4e3627c92ced96838d706da8aaa3fc665f6f24a21a77a274d7c83fcd63241c6badc47b2cc1a49444650d659198da0e41e66232d741cef97a6e670952156e4fd3316e3dd1f3b928458b4a2557338384856992ced9701)
(k 6 8 0x7ca02c50f94f99249ad425449a660a2bcb51ae80992c5a69b435d0732d6b0d03cadcc150889adcb34c859a6492ac50a192cb2bc1ae2625ea6b263e47c45c4d3b6badd2aed))))
(br 107
(br 182
(k 7 10 0x29e366d0957c9058d8af252a92ae0e88982c504a60628e0eb1325d21464fc6c10f44a8e0e74aae0ab511116b298185aca60e4ac4acf25aaac74a322d6931b29e498936096b2982ab42dd2a568a32b443ca3a8ba51142952ed)
(br 192
(k 7 10 0x314ed0a4cae0aad12b7ca02bd0ba36858c0d6a12703568c125ef95ecdc1b58a2222560e74c156a12b5bcf22556b05568ad2dc80c1d7aab1553aa222542548f6193ead292368febd82895146ad2f50b76c6c62844cfe855e876ba55a11264ba56b0d)
(k 7 10 0xc32cc3cadca90e93e66e8d9528510a608b13f8da86b148d956222ab969291039b9574d088aad132d748a6ba61ab510a11e86a7c7ca856e27c8f6088f226ab838ed293058daf4a689723c93a0a52137649378890f2d65303252a4a270774847c2dda4ac4bcf2ab1823696b29113b08e94a541ad91944ea2a4c6e0aad)))
(br 97
(br 86
(k 7 11 0x26e3e47c044dbdc23e0aef08f1fe568692b7484d8c7418fe47cae0a0ff3747dee23e8691f2580cec5884dca5ee0775189b63bddda325071ef4d808ab31c83a9a8f8292920f331ee23e0aa308f829eec774d3c8098a508814cc4d9fc3fa0a26deec7085829eea37489ba9a64a6e1b13)
(k 7 10 0x11b11f070b141ba43e506648a980a5a21482a3c20c83b2562e93688f41e1ac50b70f236ba4c150850b055221e6490d4190f53ac420e1aa942846d4e8f192a3256899f27badc2bd053dd0640cf764ba52aed1da415074188f4bc4c91f1b41cc195823ddb2541e1e23c5591f0730602bd))
(br 137
(br 87
(k 7 13 0x41ce913e5ac6c2d53f0d1325b8414c9368c942d445ad35d2204829327f56b1c3e56a41d8a8689921ab776880a0a8131c80c355b6910d6388daf4ed4c862c150156885c34809ad6e18a16e895abe48796a2c58f0542dd32710d4f992838a15b8c50ab878a14f88964ad4829da957484fa045e9930d192c7569844f9924a8ab27cc95a8809acb32030d5e880b248096686af55aa3)
(br 77
(k 7 10 0x31c4c855b1c6d74b144a5d28682eba556414f921ae94f886be592b508559bb48d8f943cc94054609f8fc1418542f910f1fdf30d40596bd29a6483d947297b881768e91db298687f2d4748389674797ca46596a1fd3f1b10247d2f3fb1e0a43602ad)
(k 6 9 0x494e94f863ba592b515227cc9404ba3a4dac509f146c95ac346490d968cb060cd5570780af4608674bd6619d9628c4c946b38790d3a49bb0486b2d3e43592ed)))
(br 87
(k 7 10 0x486070d404959212b4f986cbc769f31b19232428d670b7689917a769928f192a37c8ad2f4ab43603250c92cc64a9d6a106b1325050c9a6be58a136c94155a32485a6e86ab5dae902b622254ad74cae0a18a5eacc325d33716a314b5828c52d5d32b7c9118085696a4158b1146c5a84798f2b82ba5df27)
(k 7 12 0xc721a58bb42a51e31d0f4c8b374b14236a91e60a27dee404f72528dc14da257058783c902b15184fc150163ab43dd056589920acb2b4da2370543d0a21aed3dd0151af426b0d7b8b0ba42b6371f82925434a30da86ba5f2b5))))))
(br 42
(br 182
(br 118
(br 107
(k 5 8 0x13f0b46cff0c37496e950f2272a49e5fead236979d2518ad28cc9288a33262e9d0b746dfea9)
(k 7 11 0x2acad2c4649354a4a3c952f598b316664ba50f130b2478a9868a70b731d07377484ddd242e4a99599373be4e2dcad1d3271d22044ea6566a389abc579368695543492919978f72c4879cacede304ce1372f4e50d23c1534cc665eb354bfc15aa3c4c56bbdd226c60a72ef23c51c34252c94a95ae9b7842ab4ce20b2b12f3abbc4e50b0d15a53d3744cef3aba552c3))
(br 78
(k 7 10 0x1011964086ba049974ca48399644caf35dd2b10a31328f32e027fc44659464444edfecb1fe4d5af078089b0a383b5c4ee5e3d8d783abdd2c918a25eb34c864c4c879131ed92af0af64b5dd218e88a369cb0c4c9d2b3478ab6083266e20c6b7784face76af30c3253624ac94e55e4e587130c9928c97488ba7cc33267260b5d46f9)
(k 7 11 0x41c2acb7899867f9ac30cfe53a3c44e1ee920e4ad075b98274b5c888e94359223cc14343a55e559b5f220e889d24ccb4889d33d82b14264c96384dac499325fe32464abc22d6226ec77b8992c60e1eec764b0c3a96264b5dd2ad)))
(br 107
(k 7 10 0x2dcb196ba4649f282b142ad62434ff64ab43a5624045695e83ba59212d58956e90879193b2ae26a37ca748d9fe12f163257ca8c64ba53a46c525feb714982ba52a16223dd30b0c38c9493c92f64bfd5aed1da6089f2856e232ff3e65e23c4092aab13b014360e32476ce4416ab1952636bd)
(br 127
(br 128
(k 5 8 0x950c90d6995790713264b2d629d01fd36795893264ab45b89d4793222e0e10a9b2749da6596bd)
(k 7 11 0x434ad07f9ca0a227390ff2f7caf450539569494e444e72f95e90d47cb309992a36554c9658b347d5597a6ddb6f17a3b432e1abd9c8b70a19caf50616f1310d5eb2e1e2748d996bd17b0d4f8ed4359229225ec78cbb55a511322acb14f58a8684beaa991965595e5ba55da21b3732ca49f2142b19cbbd075e89ca82c923247d924cbb55a67))
(br 97
(k 7 12 0x10520b072032311e1ac8f11ead3d8b12b5161ad4720a76a9d5626497ab4768c956ba5370316e90a0a4165e3e5053b5d32b26e77956404efad882c4482ba65641637270ad6488f15a64c7c8c8ad64c35da4ae0a08f20d3a76c95f23243dd92ad25aed7484ece6033b2022f542236f9133056292d0c764ab451d56ed7489c9d213b39649f34f19256e7256d061b13)
(br 87
(k 7 11 0x3a6570526e25ae995be418b2b88c048d90574bbc2b59216725435da2371982820e1b2f10a4cc6c23ca34e9db257ca0215a07b41b1d3ac918a1069d64be44b52b051925389959bb5d33b09d838bd1e4998284c8b351a7428e7231636bd7c856acdda2f4ed3245b946f98688693af913a96b245265b05125a3a764ee9296bb5d313)
(k 7 11 0x994bce92747c9daab08dba58a76851ba53ab10997b89932602ad25e414f98daf4414c9628f919674ac43a562c94e8c12acb3768c94e432ca34ec057a156ed1f23a56264a74415d2c50c74059215749505daad10d51886a8e5e435964140fe4fd1cc9a4a82f98daf53713))))))
(br 97
(br 78
(k 6 10 0x8394729146b111e51b244786ba594658844ca340c1e6a1eca32568f26b07648ef23cff88c0429d2b3bd13568a76089b3bd133d9133bd4644464a572128d1eed)
(k 7 11 0x75324a110f53a3c23d2a10f50ca443d431921aa921b391033de72e942bb4324e93690a2155e5881760a64c1ce954b143fcf79ba56272ff77854ca62611f4914f83ca60a3fc7fb144c8a59e5928f80829e6e8123c47b1ca79de89c141163fc4d8ef708b4093328d1e8dc1dd2ad))
(br 127
(br 77
(k 6 10 0xcb2648db144f93227592af08576a22b30404c93fa7596b118e4e64a08dd1cc9b4ca5398987941492b2602ad1620eb2513949b2df22b41d64a9c90da6b2d92b5)
(k 7 10 0x27cc70ef4fb1446e2683996b1132549422850ab70994290762858c053ab31628288f32d9223ccb7cad43b58241d8a41c4e4c918f014eb2d6224a8f41c64b2d6a1334ee02c510a54bb566870ea5694b648ad325061ae2632464b14b58386b18a7b46dde44456b244ea6566af))
(br 87
(k 7 12 0xc904da7592e921e638c992890a3ce92ce162428326cb386bb45994f74a57050da21aa323d6af9059a8e7292864a8e1b011d23a45abe66e4448dc146288f5abe6564444eba56616af9444e946ddf2715a1ed5221c56a056a1ed3a4a5053b4748d6b14288dc14f99e87ccbc434c735adc7cc6c21c816293ae9938ef02c6729d9aa9b013e44ebb54713)
(k 7 10 0x1661d26d588a918ec14f883aa46d64b143a56232ca37c84ab2ca364ad4599521d582ed1323a562768e932c5aa8d929d1da202993a58a3a49d59865a74a35890509d23e2263c055a32d1b3a474ac4c924a5187574be56a3144150263ab48d9f2b50b331d5a414f962a642b4da4e886b2c4eba56ab10c70eb0d5a9014eb26269b)))))))))))))
(br 118
(br 96
(br 122
(br 135
(br 84
(k 7 10 0x106b71864ca9c9f0ee59bfc29c458ef3da1d861d35510f2d4fa744193e3bd0ec713b3e9054f93242d0e20a7123695a0c47c5790a0aef52a3c4493e1ec4e67688a1dde0ea875988925a4f505484aeef0b21d66b131120f2993ec7cee4e4890e24160277b151eab)
(br 156
(k 7 11 0x779069d0f243a3c3fc8f4cadc13e8146d060d6712369d97c8dd0c1326ba9a372b47a94296762f53b8f88713a992f5dea30ff10e814f84590aff4c94f3fc5ecec5e97d3ab32562029690e99296764ed1b61a9c4c9122644e9134109f699084e9124f438adc7c1dc7f3ea36ef5183bc7c80ad2b3a8695a3c5e98a4f5453ebbca73c91f0d72b11d4087b35d3c479662051f53cedd2ab)
(k 7 10 0x21cbd27c20e36a10ef43a74439234ed163e54947a94418e9478893e4995b87c9254add29f1fe995989aa5af925ae91f2749329d0f995a768f22661c6d4e850f94588fa2c23e0a74c2d3e21695a3d6e2168f23e77a7452b1d4623e6b13e14c6b43bbc8f9dca1a5650c82cae9e23e754f8ef405115252144a3d5727)))
(br 141
(br 130
(k 6 10 0xcb29c5baaa83266a2a7a9f0ab449322654a29c8323d532b0358e6a78f8cb2a68604b9a54b590be53906a995c84499465395620d2b4954a24a2fa9c19689cd6a2a29d496b14204719ea953ee9)
(br 137
(k 7 11 0x20d6e5398c1947f8fea13a8b7489dc14a08935b1556ef4b888bbd4e294a72beb7222ab3fcac2a54e32d2e7f8993e452ba4529563e4e6a13fc744d511484ca51ce91f3350eb1d28b1112e54c8542242a921456642bd3c88eba65a9f)
(k 6 11 0x29cf232d1f51ce447851539261967f13b9ca3d5626e7349d3ee90529433d3589ca948917d32a6428aa4539062b3378e93d57656a1908c327ca70eaab3c89f20d47112728ea5e32c3be724fc7e42ff)))
(br 144
(br 137
(k 7 10 0x509d4bd13b8fa644c88b1ecea5ea7c0e67f5b94e117271cd3f371963d94b3f848a027b8f9474adde1ec7325d270f6a94fa745492e35880d2d4e0cb2ca5c2249e39d2cfe0eaa91fca716949d23474f87f4ac1de96939534777969127a3a4493a7d018faac2ceae2acb7a5835da4774b952ff)
(k 7 10 0x8f2743a97a4c969558a1aae6a4e5699dc7c778ef47d160eaef1693ac7e962749910e4ca959657e5651ca3cac9c85d1d53e95c7d57110ef938992a463956911569f1322ae87018f8c71568909749d1e55a64478ef5587563aa6570515614b9cc063e30ca3a9491a7c40676ab77901598ab29596ff))
(br 123
(k 6 10 0x49d3909f32cb3a38c795863a568f2ce732513e2829f4e9ff1309f28a63cae3f0512f23d6665854d4acb11f0b4185297c85adc5994e6598e759c91f44c899399bc2d3f11)
(br 147
(k 7 11 0x55b2c28e3f0123e0ea4050eab778cb978cb101a59571f13255bbd471104f89f3ca3c2951e65b1e7a1ac63b2d462a68f04c6a68f5293ecb0369228f5b93f3774c2c5494a558489568f31c2951e23ce931d3ecb859250a32ad13412564ad3e28a7555c444f9525191155c044fba63f050bda29464dd6e32c4cd162461665cdc5098a3149d45997454f9352031f0ea48bbca0a5a9a8a38fa7d5713)
(k 7 10 0x47a8c559331f2564add20b49a4c742aa49980c144c873558b3accb3a7ecb18f2b1965391f37438851229289980c7e0a2cc9cb2d1f51c2c549014c93e27d02132b729c329029f9b854a9428e02991524c91d2575f74a7d3a07380a644893e80a2444a3e7793ea907f958a3488c54fba55713))))))
(br 127
(br 137
(br 144
(k 7 12 0x3baac3ba7c32889265573aacc265564fb14a50399fc3a844d1c476367f9a9dd564756e1dca123735294c54fd2c5bc0c62922294b307d3a9de8e314528ab629acb31de3a1acb331602970c54f8b725c62a7cbe0ea872dd661d4eea9)
(k 7 11 0x4748e9dcb70ad474ee77a5c1fc990be3bccee214594a6a929de8e17c9a8ea778ea7c16e5693f4b03ba1522cb9484baccad2ae99a8e85a7e4af715a0ad2cc77948ad98c15254895109735a94c58ec0c2cc2cd6742d16522944fb163a2cc5993e852821ecaba1c0e4a2cc1dd6e5991b4fa143baa66b0f))
(br 119
(k 6 10 0x25f1b06b4b9164f94355c148f81ad1665a9423e06aba38328fa47ceaab9c93346d3e4ed0523e0fb1f9daae0321)
(br 143
(k 7 11 0x1972f169928c76589115265ab4224a962a7c244cb5155a575454fca63705131ada4a65bdc598a52a4e22acb315659b2d634892532d1b4f859aa43596627ca5658e41f4755593e5294e722ac558992a56f3b1053d8ab29d2c1f5562ae7618a92da6168f03eccc3ad2d566b12546a0ab308d599254ed4b55b2e0321)
(k 7 12 0x1ef0b40c9787b7b88da4e81da60b4311d02650a6bacc3d0e56d0382848ce6422449721c82a067b09921c42a7eb208daca46730b7bacc2b5397ba420994fc1636cb0ab52d962ce1e15b92ace0a1529bacc12792c2d5659b2e4301))))
(br 97
(br 130
(k 7 11 0x89113010c77791e910f2748754883aa3d0143c1fdde47c3ac9d0347a4512ab11f43c39a9f2b4784ad071b74a947791f3b93344c8d98f2b3a506a92061453aba51f8da0240c244a5aca8b1b14b219588f2a447a161ea729e7b88d245561d2ef077519171f6388f9dc8310aa78d88546cb292ba7c9ca7c0d1ead)
(br 128
(k 7 12 0x23c53863cf52147c0c1562ac6b51c9e22ef0ad28c2784f9aaac55cad1e2a4358fe50d0e135aca241d6433947aac5e9254d556a377847a86ab53c3c0eaa90eaa7046d664a514eaab90844a74a5a76550acccd39559399d894cb6966551c7c94827d0d3a12d3bd0d56152470a74e94355d3e8b13)
(k 7 14 0x3b94f1f43c56a1f13256147277788314a559ac28b3d42a9c4e5354e8a59e946ef878418fa7b9fcef09d9a90b0f89be414790a94ad74838d1c474ea56890ba54a93125568c7529ae564841bc791ac774895a1574f8ea1f2512143e2248455c3e7b2b5391d06b53cbc1ad4f0f89854a1c3a54a8f0d6ab86b44cf643d2147aac2b622908489ae522428f55a9ddf03)))
(br 82
(br 137
(k 7 10 0x27c3f93f2d13e1fd1f55c845b86b558ab26e8dcbc55a36ef43d4f030e94e9451529f8889f07b4fcdc5393e9d90bdc7492b49ce62a487ba5560e28fa5c4ca9c5152e53ba4505d29f8dc148da7a24e9fa284fa4f452567793f1b9288745c3fa1eab10f55a863af9)
(br 130
(br 116
(k 5 7 0xa0c3c65c6c8bcc451506515de24b533bc98a3624e8b2b47851e168f46c23c9f8fd159727)
(k 7 11 0x11f2568fc6c778cb42d1b8f91b5165647cbf8c32b9d92b3dd2149d0398a3c3884797e3e10aad4ad962771f073479172b77b1c2acc77797f29e3e20d53958908c795a3c28b2195a0c47a3e2428f95b2c63bbe4e23cef0859cea6a71de658a9c854553cac32dde24f2124f4595a0e629911107162c851e1c63e2ac831569da3ddea9))
(br 129
(k 7 12 0x4dc2ad0e49cd67b9399b8c70932bf0b1ad8e8705955839c2c98a4c6b63c8490bde564dc95a77252433174a3c4f6424864a2372b8e8873dd21988a1c8490cc5d2a71274ed0f74863a1e2251c8da9e42ef)
(br 133
(br 116
(k 7 12 0x23cab054a733b49d1f1f0918fa62a727693b2c14e2365147ce6761214f939a9a568f12b478754fb2e4f2514e2573b4788d88fa568f32e4f41284ea29ccb4dd0e13ecb29e2e11695a3c1ce7aa732d571d)
(k 7 10 0x53e962634f9ca9c4fa3a4c672cb24e4dc54aac4c65a65b1c9b95649d0f262cb63d650e09e994e40d68f63c9c3151ea990893a3cc724e9cc95ef2b10f4ca722628f32c9dc6c4ace69c8cb11e65b1e4e6b9092712792a3c2664e9cb2d471f))
(k 6 10 0xa704ca4e6b8f93923f2765c44146ef93849927749ef2b236a71ee4ae5a8eb2c968a32ae4eef8b81566b93cac444a34f4e993bbe1ef9)))))
(br 137
(br 72
(br 85
(k 6 8 0x5641ae87293e4749590cb298090f0d7277ccd496a4e27d277c86b29e0725127283694493214e4715a53c7c569ac8fa1eb3949692b459a35d305)
(k 7 12 0x1354945eab43a4f91ef2946825d1b03978f7196978f83b93b0387acc13a46d7a77938ef4ba8c43e868d90165946a70fe214751966e14243d673b0ca8b1467b94897a1ef923f058dadc29d0211b53a145990b509d4e649d2946d251163a637050eb45328650f932cd47ba4e2cce7254e9013a4859ee93cdd2946d8a9f))
(br 62
(k 6 9 0x16f114b446d6e24296a1f013e557350ef43c7f0fe77a5d56c512e889351572b12f1d43df22cc93a8c1331f1fce6b707f3994f0f31f4b89754aae0345)
(k 7 12 0x1452a45095297acca71f2276071d0a73fc045494e24e655190224ea34ec3c9a8c23dd2e32e4e24f0518b013de9629c7f4295d185270fe859b9213dc3dd0b9a8a762cdc4b54e4adef4539859a142d91685b150212765d0ca2ba53a9f06792a8a40e3a80862913013f9457782251b0511ac50ea62862d2ca985c8482a0285c9d3e24a82d8420741928a9a296454cd61eab)))
(br 142
(k 7 12 0x938eae943c909390799cc954626e55a3446c949cac275315d30b12951846954753164301053cad8a4be4b031438782a58b2116623597170c723c94aad97278088f1014dd527d27446ba4749d424e9ca3cb34693b25166548accb66e11e792a4e955854acd8ec5858ab29d0114231c47aad1a4ec960687)
(k 7 11 0x156ef43c558ab9b8f7486562addf030cb8f8832423dca39c8992aeb274a3c2ad1e28ce94fb2e4b0b08f55877a3eaba5895a16b71437788f99596194b49d51eab908ef15594c7c8f0ab1adde4a4998f995470115616e569568f95856d168d91eb711ea31161ad7a2051b49ab4638ad2027547aae3e116ad28c23c6b9288fa1aaddf05)))))))
(br 84
(br 89
(br 116
(k 7 12 0x9cc743a98a4ad1d35ca4d3c53e1b1352c8411b2b86a1ef728e8681454b215785894a438ea95c345168f210ab62cb6270321e43d5e2ac4be1f0d89c1447a1a08395c35ee0be47cae1611a338f63795f2113a55cb6261d429c8ec2e9e95a3c3d91d1d54a08b2ccb5329d23a7b94f0d05f2664b6b73b4ad1ac713a4492120a85cad333aaae1ef5)
(br 136
(k 6 10 0x10110e2ac87a1d8a21a4353785a1ca352c74979052955f1312143e16d70aea394e8f8af47e2628c639568715699855d7657058792f20c9fa5e8fce42653a63c3deef5)
(br 91
(k 7 12 0x48503434958718fa1f0525e5194b1d0a1c860a8580c63ace6570d42dee4849dcbc42e9e18ea39dce61ef512180886c861625e95c34ab87b5c41490d368a47c829eb2f29a73948af94d8fc842b67697c3e1a2431f0ef0f55c4c99a7211f5b97882ca51381919415292268b0eb0b7b905113b5a2cab02ed35398fcec534ea23f3952c2e42ff)
(k 7 9 0x226f52270321e8e91f9081edeea524287b1632ff28a7a91394895ced8e4652112989c3dff051137a887bd5138289da9cf714b2186885a1aa521643485a76c787bd672a3119899ee5160a25e9cbfcd746913227033dd92ad))))
(br 82
(br 91
(k 7 10 0x55cac2671b82a7c82a167b885cddd23d415e0b2b15e8793f138d88ea3290c4dfe10b7493958cdca2a1e8589143c1b69b217bcae1a83095c360a40c4364f2b24f1f748837b8f713790ba448a1e1ce5705448953dc27e3227e3e526570530a3c8d91b86841cec41c6c8f0e2ab87883127485070d12a4e48974a3c2427147aae1646444d1627b0b41c85fed7)
(br 99
(k 7 8 0x20b1f0f787c644f92b1b23e2731f87a8c3dd3e4ae1e8fc4485905978a3254959274fc16363dd2b47c10f2b7ad9c8f887416570f88a3c486061ec9b4ae0a43e362ac9b24e7acad1d11228e7b4791f4dc3e22ef)
(br 97
(k 6 9 0x44c41c143dd066b95620e0b111de6ba8c20cab8884d9df21818516571b82823b133791d4acbe9b082a4e367ba0c26c838db5e1ae9)
(k 7 10 0x1ec9b033c8536ff090a0d2e1ccaf35cff12b47e428ca544fa562450f0e29f8fc151f1b2364d95621c9b1565792d5153f1311d90a8aef3d89921e6baac95a4f0513793bdc778d7b38ef4ae1e8747c44a29133bc4e47341abc9f13e9b8d89b24287bbd5608328a830f4751923a1ea82a2c4493a1e8dc151ee9))))
(br 145
(br 98
(k 7 11 0x31c479214dbfc31e72a58ff4365e43e263fdeead1367787d6ba3a7a827e263d5de7b0a142c9b6ba3e424765a3bd1321e6b88f77a1cb1a2c445892a4787aa3e6e3d54e4341e532f56b8af222f5242ff77c6c243036188f8e89f43c53c6c4fa3deae9)
(k 7 12 0xff28c3fdde7ac6c435ae43dfe476a235cff476720eb0da2ab40aa4ac7480abd1e0873a92b1d236af09724e36ff778979d28691180c9c2a92a47cad264e93ac741e4953dd5aff4db1c539ae10ef50f5958ef29e1e6ba162246cc71217ac35461eca294480a1b3b0f644d0a4aa8b29094bfd014351dae88cbde72a29d55a3d4538c777c0c53d36539217ac35d2c3))
(br 75
(br 141
(k 7 10 0x8691d30e56242af475de1cc4bceb0d2542b55e1ecab77b1627031216287792b218f8a298a4aca43153321899132546bb1632ff09b12aff30e3e2329107174b0e56264e928c27e5aa29c4868c33e98b4d89c14628996b9218f84893f1f2432b828ef1369c93e6bc7c30e665664263cae223a48f2b6d7051ce6b71f192a78692b1d21f4914cb1495906b713e39b2626f5)
(br 116
(k 6 9 0xf525628a3bc9b63cae4f0501d4a2f58f95b3de570d25a8293a2452b2568ebd521558f74861b1322e90a4e30e5615639d1497c362703)
(k 7 9 0x10d314c73dc3d63e3d61aa308fb1e0a868c72267fb15323fc9331c465fe40cf786b255b2f0f78691e3d5052563e21a21b2b0fa8faacbf4d89adc30e3e4362644e0644cc73a895b0c9495649e1b1382889adcc77a8d73bc589ef1f08f9686ba3e432b2528687ba2c4d8b11)))
(br 159
(br 61
(k 6 7 0xff40c5bc2c445213a5eb1b1d20beb7276c77a84edef0d415871f0ff62844636c55791d23624e22f50938dbfd8e414ff2230f14588c0d86ef)
(br 68
(k 7 10 0x18e4fbd4d705f29c6f95b0c4f8ff35d624143c9633961c6c4f9563d58e18e55c4429a5f0d20b1b61ba47a8d710f0f61a8c4195e257030eb0d087c6e3e12186a9e5705619fe0e99ba0c8fa1e858958da9dea43c51c6c4367655c042ae428dbfdaeb7)
(k 7 11 0xd72bc434f595b0c2c50620a4161ac3538a749c6c35d5e5594e991ea21aa73bd862370d6ba8c6390540c82c6c2454e29cf741c3586e90957a90b434959058d91d20a8d2448586b0c3992143c399272b8690d1ce36f55391b3fdae21ad720a61894a1af77acac74874bd505869ff0b0e63d50586c6d06b7)))
(br 68
(br 173
(br 150
(k 7 11 0x156c540422289b153644d5e20d866bd6421cab628b780893a2643dd25baac27e271b829f43a51b61835d2a4a6270111355c156e62a442164e61ec75189cc6c87a16c710f6baad6e44c136c7acc3dd2f5)
(k 7 9 0x43e52b70ff94c6ce918711082adc82c6e8207b87adc82c6e52910414a38d956b788bd480a1a3a4619feb73a8af3fc7f901435aeb721ac34286bc344d90e619af11628c321e63c6c8d986e921e61a8c235d20ce8d51addeb39))
(k 7 10 0x4f9ae85255051aeb70af44cd796b146ba0244501428ea22677cb58a4ad013bc4fa032d829f4434ff8d9d23a58a20b1b21a82ba58620246c3dc4e5285226750ab96a543fc95c6d0da087fc7d0d90c156e9105bc9d338885bc2c47def110ef639471b9c847d6f0b16f1346e5af5))
(k 7 11 0x40c81d1481a3c485013a6069b206ef21a8d94f8193b26d1115b050c74dc063e77b0c8c8c724533137398f8ef0ea4aade4218e9512b1f27264bbe36ff22242c9ca22f78f888cdc3c9464ac7cef8dbd42b9114e8e93aa021d45727545568908af81a1a7ac6d923d43d4772b5221dc834295c3fd064f91647c1f642ff4a922755b82530337a6cab10617d224dabc90a5a8da7d8b13)))))))
(br 144
(br 78
(br 89
(br 122
(k 6 10 0x8914348c9b2532b88a3c9488d2f672a32224464627e264e5fecb0a791a220f6ab8795f43ca52ac1ee8e9f89ba4809fe4bd114e489d2c9e14774c4d0f25687a3f11398ff4443a6ae65c4d2e99)
(k 7 11 0x57a2651848e72ff6588095444626654c90374d148084893f1314d3991f9cbfd97351964c93627c99578976b84e6b280bfc4cabc4cb5caa3a54b1ae405ff3940d232514b09989c4489a3acb23a6ba2ee90a332ce99d925a787b6bce61624a9907d9cb2dfe21a13e4a8f06b9291388a6437a8246ba606a5))
(br 82
(k 6 11 0x929de43d0346d11619434649ba4a895ea3c8f9ae49c4d9af398c8ef1aec344a8c418976b8ef63a64e92167f87fa0c38a7d7a0ff9ca0c38a7d62cb)
(br 145
(k 5 8 0x27a8c30c86b251e202c3325464cabc1df455184cbfd96b126e1aef54c880a6d13518ff3d596bd)
(k 7 12 0xc992abc7d19218657c951e30d462ad96911226189f19651a44c3216d75e8d711b7fbbc64abaa5c4c44d923bd133a8c992c0d5e7b10b3d55e29c7aa25321ae77b0c7a8d7939b54609da373952dde6babc6baf4f620286c7447492c0556ff3d5973f081abdd223e899af4515e6bc94f54c846d92af2f51e3d47aaf59697))))
(br 72
(br 89
(br 116
(k 5 7 0x28e53c3c558af94c4c43dea13e9789bdc869568bc2c28b0f3a88d628af2354b03)
(br 101
(k 5 8 0x4cc7c9f32c4c1847d32bfc7fbd45740f6ab2fa7739859fea5)
(k 7 13 0x42c55a5c406d30308752ce47fb248f8ae539ee23cff43889a1eab202ff358af18a80bfd8e12f0512eff18f0397a648288d2f4a5868c725e4a23d0d19480bd447e16a59ca8c649054c8c90ca7aca4ab02ad0b89c7c4967685bfcae9909dbfcaf05468571130524a2861ec7e0289bd57a226496174b1330312b42def395288b42c6494352d034ca72412325087ad4d3264974eab7)))
(br 91
(br 82
(k 7 10 0x2ac95b5c8190595a0c44b2c4e5255593281885a068f31ca6a730d7b8869274794f2b24a53c7c4964ed782d644a90392892c2d0540d128c865bdca34ccb420e1e8993b44c93c34cb7b8ab23c8329e0a51c86bdc7ba3c55a9e0743)
(br 75
(k 4 7 0x8f11b9292a80c7c259563fd1b41c4c86a02cb)
(k 7 11 0x8d88f55af46541495a3e405ae53a26751d22ae3e42cff9394381a5435d7a8290324a80c7cd70ef133a92a7b1fe5787aaf4759c87539875155014150b32e4e30c832768da96d71fecb3d90b41435ca782a1632dff4b106415ae42cff65c9cdb3f085a0b2740d2a20682cb57a414ab1927d2062ae4e950ae399254e556bd2f885a06bd254f61ea829cc7f9258589982c9c9ba2653c0cdb31)))
(br 101
(k 5 9 0x254859fea522627c8f08993aae1680836912ab7f9132730d405ea11e8fc2d0d3fd4abd)
(br 116
(k 5 8 0x1032067790357b1c25d032b8c9264e64783da16c957b1486862926a718aaf29606c3)
(k 7 12 0x27cc312e4dd86af2ac27caf9ca064baf44360a1ad121c46bd36329ca946187b0eac95789555855c7c8db5c4b8ff42e4e81d3424e6d7f93985a07315e94312e43c63c150b9390f81d646198f19119b4ce54b251138d95640d2725d5e1364951eaf5e88f11b53b14c752a64236ef0a577abd8e044aae4e4ba5423e3e47dae899dea561943136494da52892c052f1f44d7aa3)))))
(br 54
(br 75
(br 101
(k 4 7 0xf510d4154a4351b7aadc82a02bd1ea8ea02ab)
(br 116
(k 5 6 0x46c94a371307aca626f70b72ce5618aaf64c0c16e619d54235c47d4d95add4b0d)
(k 7 11 0x64c3423dae818c92cc59962d73bdfe990c98f94d40c588a538c36563dd0d12aff89adc898b3265fe166b723d0d958c30f55ea3c99809014150d132ff6bc942f4b17f88989a3a20ac318689adc89a66562944a94252b0cbd2c4996b8778998fbfd0d64c6c8f87a95f291eb1b89a3a30c7aa644354a265eab7958a52ccc52c5af11)))
(br 129
(k 7 12 0x15ea12941129b5595e5288925492a84a561843d4252c957a2f4a559a3c21e80a6d7a49492a6f2f24aff22292abd669914a3241fc8f95a95865993b14b0f18ac957ba43262630e563fc41abe62162ff599254354916653a642568fa2839d1e6e14f0f86ba54ab7)
(br 147
(k 7 11 0x9b92a3ccb1963a586a509b65ac49894a4c862a3e2240596ab0d7478cb7f84ab5d5635c65a2632d1f7f90f42d056ba647fac5161971f35c9b9ae42d05434f7959968f52adc9488f14ab71ae64ac61a40447d6e58b5d56a3226479363a49910647cec9b16eab16e26292d4d1f0b6b88f265113a5deaf)
(br 165
(k 7 11 0x2dcb34742956e599572b13274923958b38ec4c8f82ae62cb186b795855a6494956b71124ad3292c6daf0523a495ae14e5595ed78dc2c4c87aaad970112b5090135d6216f2b35d4a1eb1d1d43aa566ba95d264c341324ab244c84a94b13a6b5d6e32596ff)
(br 174
(k 7 13 0xcb14232cb74a94b4d06952c444aba4619ae35ce9266623d4b11961058db0d1ea72dcab3c90512ac335cf5518ab223233fc869ff0b1424a87ac8d32324829ead744c6d5e28c23cd31111d0f6d757946990cb8d8c32ccaf86ba54a4f14e5294d578af4c889a0a4c636990ea52d356e14b4d19280a65963d4b12644acd24ad32a5888b72bcb310b8e8b32de562dcb387a95d273)
(k 6 11 0x9b5e95e59a222f4af8da3c5088352841a96323fc7517af544992b70b141a023fd92cb1ae294af35c87bd6a635d0f2570516701a28cb21e809af257f8751595a56ed73263699132236a585a1ae9))))))
(br 75
(k 7 11 0x9d9569aa0ab718e659564156e9912b44d6e23eb72bd3275055c4ccb5b8c916e5558a348d95e3a4cb5588dc4c8fbfd6e9510135c6bc6d563fcd71ae8da9c7f8fa0777fc6daeab4c832606af089d1e06ab74b142acb7265fe9583ea4ab72662609ea2692c6dfe996b886bd596bd)
(br 145
(k 6 8 0x23c8d1d28da5411e8d7491b4cb1430d11508a34a8c74cabc6590d32c99a28d762ac457932518ff3d596bd)
(k 7 10 0x4e464c9442d035584fabcab4aba41929ca35625eb2c5091a40c858d655c9d2ab718a0d7a6adc6b932c5508137394fd8aab4694b575031ae81add2a2bcc30cb9fbd44cb5d7a7b065414c53e8629f45ebd4558cb4f8cb5388d25546559f85897a9f1965b8ab74cac74b5c2ad8b3905196e552f64a4a8af62b266289))))))
(br 78
(br 156
(br 89
(k 7 11 0x132f595c3c86c0c4649932dfe0ee92ab5aeb107ac7e0220292cec9dbd616202af35c4c89b5ebd42bd4f7ac2c2963286a02294bd0ee37a65eb3b87a8c24a4d94352c7445d4aaf16252a161ed56d714a2768d3183dd0cea50c929ed56f5878af81ba448c265235b08f48c2e4a07724c345294348c65961972b24b0b19647eee4dc44518757497a4cc3deaf7)
(br 82
(k 6 9 0x26c494d68f23286843e4a8f4385a52792a3dee43487a6c4dc7d46bd1627b89b47cd751b0c3de1a08f7baf44393eb1858f72c5fecb)
(br 124
(k 7 10 0x7aba449d4674bbc7490d2368f106e99b88dd9ce977886a8c8d90a13635c5e4ae964abc7783ebbd5e4d892a8daeb11237791b4291e10d8da9c87bbc2aca4cee1ed751b0c77a025161a26c9923c778ef4da8e4a21e77a8deabd)
(br 145
(k 6 11 0xef26c4db1ccb7f90b6b881a034b4bc4d94ef761ab430cf551af4618ad264cb7f9016b87fc968ab11014dd360d6c35390b405ae1eaa30f61ed36444a335d2ddeaf)
(k 7 12 0xff35c65aac519aebd0ad7790f6b906c31d21f481a366b3a5de6babc23e8cbdd5a6b91947d1146d8610646d1e74cdcd7236ef57d34489fe2457a28d86147011470d3a45190374843e0663a3c85a8ce9adc955e28c26e1ee92bc8d946c312f8d996bd7aa24136b1809ee2bcc31fc4d986c781856e4ad723249636ef0c74d8d62b5ee24b1b58c7dfe1d2ab2bc8daf5ea97)))))
(br 150
(br 116
(k 6 9 0x899176bac407b92b26061253d507373bc92b25f2af0d78b8515ae85879ee43c912be0613b39a6450ce63daac9d891948af2453243d564a5234fc4deab3)
(br 101
(k 5 8 0x11323223ea5938b38e85296f55d669f89c2c519622c43eace270107bc2c978994fc4d66f5)
(k 7 12 0x23a6ba769390a3e5eb0f44c87a068994944dea991ea898a1a26ef29d5e2f4b16b887abc97b5c3b92b43cd7a4c4d6642c49d7a57a552f14a42d66f7478f524f0f166326270b23264c0435e2ef951c9485889ca41de89abd0ac98192b4645798725186f57cc6c10621d1f37146ef5791d101578a54fc4d6612e52c6441a028925624687a8dde20ca711d51bbe864048747be58711)))
(br 162
(br 129
(k 7 11 0x1134a444e5e86a52ad029caf4c95b1394a1b1b09b142af648a721e528774895eb34c899252c30d61e5363d87991b244cacd5a3e4919f32f3dd1f250b244df22bd134c8af11ec324877abc8095ac33cc443e55e252ad113948f91ee4aaf6492b48d2912243d4a57c9457c4566e9)
(br 123
(k 6 9 0xb309f59ba44b89159b2e27291664fa564a55a16729256f98ba1f2519228df222652ac497a56b374c34588990f69f1324fbd5662b58711)
(br 135
(k 6 10 0x26448d86ad1ea0f34361c447c8b36b9ea52ba48da222bc50e7695acdd2730ef3c9d2325114a4e99194a222993a56643495a2644e1b1b4442be1ae97ca1497a227494a435130b1a1c4457ba5f327)
(k 7 10 0x15f1143448d5a86996ff111518b165889a4a56b2d2f011134c835c9f92c4d4650c47b0e222c5d2f913e74861a0c9f88a1a4940e64fa5e27297f874963373bc8981653f1392a1abd10d5894643626c301f55e858988f3a4a392853a8c6195e8f86b25f31b))))
(br 141
(k 6 13 0x3fc8192f130246ea95555ff191138189146559325132c5ff2515e619ae464e948c344950d9fa471d0cb899d2f50659af0b162ff8ca949a9194d5224ac61c4c51c363a3a50d4754a146c32f5eaf9)
(k 7 13 0x6b95a479461ae9923d2e23d4b251fe1aef989cbc86ba4859194344ac74bd2c5fe7a88692a56a46464345ebd52e42d1d163194354acb14316289acc7fa3a89c8c47c9e4a16719494428b389a56f91f2f59782cd0a94a1a92d643e43aace3292a44b7a1a92a942ce4af574c3c8e92b15b131135995b1d97913435d20f6c309b4b8f6c911d948b31e6b28f12223d5e528ff11b1359a6421eb389ba64b03)))))
(br 150
(br 72
(br 116
(k 7 12 0x4292aaf0d7928af42acc579295b8812c6afade25ecf2959895a5cb3558b716e214c527d66c97bc4c3d646192f9579562ad3f256f95b855bd4948d77c93b265ea8509da1c997ab15670f0ef578af2ad861de46e26af6289927e95c3d135b92b28656ca742c3c3995662c4d670522625f1b619135b8324be87c4d6644d564145982cd8f2564a141ad5695236618971ec9495c8164b155f03)
(br 91
(k 7 11 0x3d5031129884caad2959c4c55892aacadc6eb223e89cc53247d133d65305232272f530e1e3d52731e164c459ca626f71662370f6b894c144496653c2d018f8651eb1b2ae26a3129828a7819f25651908332ca78dbe425e3e6bca4ca2329490f46df261206a7479032528963885c64f904bc7cc63da255695)
(br 101
(k 6 8 0x4ac2c2ae628087bc9e1640626bd0f74bc9f52a022572511e63a8c479eaf78591f0852f6525597c808ab7aa7e26b3)
(br 81
(k 7 9 0xa73e50b44c46dde21e8dbbd5ec72267ca022248da872982b0c4e5025590b405133591f21e8da26325398fc94aebd1ea3de324a6260c714f3b7ac3c8ca3f0b1eb019c89b0859dc2c324f94694b0d73952b1e4ab3)
(k 7 10 0x2bd8a4c5670b23229d927ca552f0a55997af718a30cbd2bcb30a56297a89acc144788f5e95e0d67320a8f599562cc59c14f7638a71ae23e4a9b94e89abc928f587a0a8185789ace5e9914e14e579570b14e44a5264c0c2acaf10347a9d860d68f5ebe52a2acaf18af5898a5093c951e8915653a267aca60b1b)))))
(br 82
(k 7 11 0x2cc20e1689adc85a3e77b2c619671112b43d321df111df0f7cd146194e464a2a27111469d9eb39599391f29f65a042cdee4ae0613943accb713b35e32bd8593b21c92af61e1ae35d2b88892da61e8982a3c4e451c2d05146f95e87aa266b1aea3113055b844c1586106879ac7d16982b5d631b137494cb988877a93922e892647ba0a59958cb4f835a3c9b2cc26cb37aa335b11e59c9435bbe1ec7)
(br 87
(k 7 11 0x2dc59a8c649ae808c98991140c406531316228b294cc3eb66b01ad66a35e831cfaef35c879469b98e35acd327b04bd330f21ee928d9246447c9480a8d7a27cc920a87a029963a6c24b313d546538bd6ba2612a58cc46b90647adc2cd3220cd758c466f0b1127c8b77a931262c726ef942cf59c8f920a9b1eb133bd3e3bd131f24cbd61e40c26e062c5f3371d2ef11281c4d92112b1255050b74cbd5af1b)
(br 88
(k 6 9 0x9f404c913e27d67370b34c9464f89f9ba367d113419921f2a787b0c74a027c85b4042ce2224c9f264735bc2e6e21ea72629f1d244c1636d7)
(br 89
(k 6 9 0x1371034798f2521e3e88793e9921e4fa6d0227c4f93b87a64e71306b87a162062627ca744d8a136811018fa26859254e4b4ba61e734cbd42161ae8a87a64e6d7)
(k 7 10 0x7cc3c829f2d70d235e2230cd7226f58d87ac3dd23d4d725d32c51968da6232d1b8990542c8f46dae1f46491347d312b8c947a6c4d91ec351af42253e25d320be42d0f44cd29510189893a271b3e882cfd313e4e6997a90f32586112649f29522682af48591342ce60d6898da65aeb7))))))
(br 72
(br 156
(br 123
(k 7 13 0x5996e14a2ccceb7a3cc73fe4b0b0c730c1335b59bfe4b0f063b2e624a4c792c5c4ca6e4dccb639869385e932ad28641adcad8993e84cc9686b31435994354d4acb7fc641ed5a32d4a29566294b713b3d92e52ab42525eab5feb32b812e3dced295b96661ab495821f2b40e86b730e768b90ea5418a522e4ed4a1ed8649cc35eab58b0d)
(br 116
(k 7 10 0x2940c957be6370d1375790d2054a3142155ec98dc2c3d84955ec94491d063c9592f559855d645791753b14409234ac817aacd4a2862161ab31665794ec97cc3c59929568324fa32d14850c74193659c955e27693c3453b0c4dd4592a1ab352864abcb30e647a9424ec957ca58b03)
(br 81
(k 7 10 0xef22e8f9127cc048fc3419686a963f0b0bd7783caf4c917a3890653996f986852b2c448cb52c7e171b1de6b8b731cab2f5ea4951235d3b23b0b18e31e1640676f5598328bd7a90b0110120e86216b653c35f20d71f186d70f635a764951f85acd4b0f)
(k 7 10 0x29c204c762ab4b721a43477be68a3e47795f031af0b928a72bd8a7ac6c538ff31d663e4b30b331e062ce16a547886aaca565a1c0af29d922bdf31b86919434ef04bab4a58f9df1b7f8b31662dcaca9cb3adc342ddf32b87856bbc20d375694a5989353c36072f))))
(br 116
(br 129
(k 6 9 0x2bd9313414958afa18ad15a7789ca429d865785bc9e56294b387831d0a32abc57acd93250579b44dd1e53a95862272f49c4b83fd654b2b5b897c4caf1dd661d5930d)
(k 7 11 0x4a42bd922de4ef909f5996e1ce620eab713eb39284facc59ab652f70a16199216e57be64e0975693b529931f12e568c954d672b0a511e755b89da955b277bc345690d11695add4a07152b0e37051563e49da56a55b91d4a44dc941d5ef2b598c925644e5292acd0a16ea5035d6e1a5bbe64f0f))
(br 124
(k 7 11 0xe253c3421a575ec4c44d7a43d1359a6481a1e2570d7b94d07ba169a7b22cab89adc17a52932730ff59a1626cb21a8b8bd30cab2de261873b16f2b0a15e8a75b89f3fd6713167177b86b08d5991e873dc235661ee571ccab5bc4e0725131434778b765d2cf210abd0775eb2c428fa1e5066583fa84993b9030968553ade261de57c9423e4e4299653c342f4d653c4d471b)
(br 148
(k 7 10 0x11b404216623bc9f4b8977a877a5d0193c4c42a3697c3c9787aa5e3705166959de11f2543a0a2bc57a64ad12e98adc3b95a3fd2f5bace27030b7539039281ed1a51acc40c9759ab4458b33dade260f64b839c7cff59c4d96f7)
(k 7 13 0x1314041ff1b3dd0335d0fa0a0325105988f624b311ee06415014bab422695ab60a1ee81cbc2b60a3cc6e1a31444dee87a06bd1035ea9481ace4a0cb93865a5cf2ad80d647f913818a745d138287b1969711381ace02990a346c7bb2c6291b3ad361a1670f40e4a0d689bfc28e370d0b786bdc0cab34c8f714f135bc0e62c9)))))
(br 82
(br 140
(k 6 9 0x4f435d66e90ea5e8bd408b732cb34c8bd2665e32d0e58bfc479969ba1a63859c3c2cd3265b1dfef7)
(br 134
(k 7 10 0x46ca98f743efe51c945b06b4ed0f42e4a29cd78dabc2771b43dd27b89d9af1b51a0c7491f46c2cefe51c96823dc59986e90dea341944288b28b8c316f0f0d6c708785a768bba429cb3438b38bbe6be8d)
(k 7 10 0x26e65c5cf513746cc7958c73de3e28cf74dd1b0e29bb1deb1118e2a68d88763bd61e23c29dd31b0f747966c7819311966bc6c439ee74a0628ea68f13b47966c7858b391a20c8928ac42ce1e85bddff25)))
(br 122
(k 6 7 0x1252061eb321e1e4c98d8235370f5983fc6d0f53b1435e3643d5e4450b25e51c6d0f5b8ff1027fc3d6699)
(br 87
(k 7 12 0xef4650d4ec225233e58e9b18e418e96bc2c09959d2cd6276a2ca525041c2e4b313f859a64649329b63c0c6b8a30ff59a64125a2accd74c9eeb6202a39d851af4466b6b31de92b25361feb315347b5e170f17a495922251e5383e58f590e914eb192cc43d8b13a5f3459b87f43dae18f31163450a2af4c99e962ff145928791d2c998be5df1b)
(br 97
(k 6 9 0x17aa329c46d066b90e35d2e3bd462370d40c9dc3d4eb124a4edee44606316460f763a1e9b28cf6ad)
(k 7 12 0x7ca8c63a46ad08db161a21a2358ead21a3f8b363b15ee2cc64ab6073110e7b88f8fa995b84f936bd23221e4a9959864a32f71665e9920eac73c8c743d197ba6d5a42c4993e4bc7c8dbbc4393e20c9f4cb2c4f9254cacd62ff10d5690b5b90b02fa4b37436169f21a97589460e92c53f0b17a5b83264a9758bfe36097a1df2a70994492b7cadc4394e4050d20286ced462034524aff4cace1ed7)))))))))))
(br 122
(br 123
(br 96
(br 94
(k 7 12 0x2cc9f07f27e729d272ff027dfeb32568fa4895a3c7face730b09d3fe730f13a3a9fe1ccff2753e4eccb274ff87c848f8e62566b2251e11f2b32c7fa26430513e4ad0f16e9ac7d234788f91e9f2cccb7f9234944e4b247d135911222673354ec0447d235093e2cd020e69f9b9370ea808d74b23e9bcec27e6f0b14652b2d1f09)
(br 130
(k 6 8 0x27e128114ac72568fae49589f2969dc0463cae3e424c723e95ae67a5d0cb9384cc063e51454b1e5623f091024cd144ad52c79e84798e830cb938998fc04296422668a63caeba6d)
(br 136
(k 7 11 0x294aea644f54ab916e5992eff14e61939145329d0495ff43598b325c9b9fe4ea7e262746189d4fcdc27e2610143a644ea7d66ffad9ec2e8fa2cc3fcc79c9acea1525a94e930a72ccd69980d2c142479d47fa647f93a9f59823d3a9f9b82cd3a9f89c2c4e93329ca93a8750329d69624a512ca75321254ea0d0f14e1b51e25e99a728f639d54acb)
(k 7 11 0x1f49d09d4f8b327dfe9282cd3b2585885878ff0da98c2c8fc069a99099534c7958e920ccb13b390da4ecae4a0cb9093b0d72b32c2888f63c96729d15232d2b9ccf61e272c7095da539a0a744ed3a2e4ff10ec7a089f3fcc72766b218987513e36863cd6be31d599dcf4b38479972747ea64f91f63d3612a5))))
(br 101
(br 89
(br 135
(k 7 10 0x14e8d2943d94e9d1392a5114692b6498c46888aa50913a95a5f395292b649d42a51a424b5212852a54b05096a44e654892a629c8eeff4283feba428e7412ba548e7114ea6450e4297899274611324e9ce4a1e4479fe911353ba7672bd)
(k 7 12 0x4345a93b0b133848c7274639394ecd45e93a64ca626294a925291276162671115214a64a532d488754a4bd4ec2e7e5f2225150d16aa298e965150953ea6325059989aa0b0d9582f47548947272126985a3c958bd326122744e86d31d527516ac98884897c479d442a1c1d5932786cbc9489ca8a9d192b58892907d2a5225ac9e164e49c89ca768b29077a3c8626ff))
(br 94
(k 6 9 0x84d34287254853987a1b3f10d5aa7243d3f908a321e86a2c36a3e12a52264e5218692914b330a53251f274be1297)
(br 90
(k 7 9 0x4344fe03112628096f0521686a024c5010a998c3e0a4fd0f88a3486a224a4f621f2d4a511448479ff0f1531115f1b54e0daa754c3662c9216869214360a535220ce9b10d31e62a0cec429523091305878a7222436768f2128688b88a1d92a5)
(br 91
(k 7 10 0x24443d394292125d22991924c60a192829b52a1d499414c93e92944d0d1b486a2688b1c86a629fc84988f644c3d1aa921e08b87c24da44d0f18e31c98bfd0d87ce487c250a4ac479170f21e20ca282a248892b4be1a7554884d352d1393ac3522a5)
(k 7 11 0x98c1486a227f9464351143d1e8d0ea8286f5189597c9da0b0f4d90f44487c151ea510f485328892d648c92349d1466b19246a3d122648692182a228d22686b252e21a879134350f4ecb4928ff89863a8c8f87897a76220eb2f86ce44bd9287c249789d4ca7682c854ab9)))))
(br 91
(br 89
(br 84
(k 6 10 0x4a4d2a70639ff4d64a0a4c9f424483a693220e0aa520a1b4730ffa6a5283859164a4f68d02fc2d060af0d4589702fb1d1a7b10d87a2c9e75)
(br 66
(k 7 10 0x2b211280c15295c90b2531364889a1e85ae45c8a6cace701217294ccb418ea53269a17464a365218e7fc4c8787586a532b25243ceb0b4195b21b4baf91143ca2c4d0b11685bfd333914f8994d416d61926da588f29f292e61709)
(k 7 9 0x44d6b2265ea522660b2b1294151a12e51ce57a18e94a3431e9aa50a194972bd308a54bc832170f29ac936c24849094e61a41499968458f70110b94cb51a0a2c4d09a6b24993e92b129a68b99294b97c25452565251619cad9f616435293dce57a91)))
(br 83
(k 7 11 0x21b3b42c2161b2b16a2d45a9528da4933232222268b20b2b27e4e69f0b9497215244d2b42a0e1a892164351327f0b415224461e1532913254c16564b49494b86ad486aa491a9b09649b425b0b44487a3f09a9821689a575743e7220b0f96a15722b68983fa1f3995a0c912d4878b9959b61aa5)
(br 137
(k 7 10 0xa510d4a656970c244a7c4344a91b295492216b5d2053e7b1fe8689f3fd2e24486a142f93e7faa69a07f3a54d95c34ff52a0c958c92845c98ea584894a9ac907d648ea94a8484a723aa94949454a4ff9ca650a404c917a94a8463a956a6b)
(k 7 11 0x31c7f9ec4e4615288496b5d4e430aa4f73b14a2a413291a6cb42f8914494b3985854a626d2243892a1cd72a58785a9534d12e529c4b98689c90a54c2c415122a454ae54b0f122089534759ca950a20a891d27554c35072b09112264a2e961d49cc94b911a2d57a2a69b019d8b90a55cc342652a5cc144ba72a6c06564ac326970919287899808ada843aa945ca02999ca128520a8799280ad4d71f))))
(br 116
(br 89
(k 7 10 0x8311ec927c4694b0925220529111a2a5295a753f1309f84846dc51e234b5949114a53b0b2164e626244839788f959130b593c2c9a9032b4f847c9c4f91f2b08395cbd4a25a94a4497a5693ad5930d21a4e89d0852d61a4ea96820a55a9533d234a19529d8890d08d2150e4ccb5930f)
(k 7 10 0x1131371114a22c9b888c91414ec4d0b2431153b149c9924349ba1b095291143552c304349dad97c7b4f8c72629f1134d92217d3f2946887a228f24288a745061e4ec9dc85274f86b95c354a4c4c72530b44c639374794f111465295d11f4b53c3592b5))
(br 136
(br 90
(k 7 10 0x1533d01b6869b5cd744288f29d528d14626cf6918892a424e7959d151b011135391e29484ace1631c91a3d36136184d35d14d7fa1aa93da7c3143d9dd3e1dd4650c29517374782267b43a949f10ea3043d76025ca3d6623d4ec9)
(br 89
(br 78
(k 6 12 0xc71362b287d7cf25cd1417d8e7b28c859368f07b1728f3aa944a4f69f07fce6b623cff978899ed4b0d6b9246a59ce8a99)
(k 7 10 0x91d0d131454349225ea563d2d0b087a357227e1a55c2f90e3accd0f7fd6c2651a264db2103aae47d64856c82cbe7a8508527a8fa993147d2f639b54a31c8793ea32164da3c2e4ea29c9f2d9462e61e8546c241b4479f4f61f53232486cbc3db1c41a3d4a28c47c2c869217f85f639ed1aa9))
(k 7 11 0x9ba3e7b2ba4e91352a6c12e994e89d434c713750d133d8994dc8552c51064c93a90a1221480a754e44c3fe26419ec41a0218f4387a6d52c3090a9423ec7528a329eb629ca6a7aa584a14808a713252a8eb69d358a721ea323c534a547c26162143bd6c27285a1cfc27290d0e7e43d3963a941b49923cea5760287c8d36b9)))
(br 81
(br 156
(k 7 12 0x4da944e91a4c99226d4ac3096a9b1343d0b275326492f087a64d75b25a84a2686ced0b52ae48689d89889a1a8d24648e261f49d87a6489a1e86a94236124b62686b26b649d4f44e16b32b6899134e8c344cd615b8fa1e7721e86cfd3623e9dc344ee3e91c244fc4d2e24447a754a4351321a173238492343c9f4ed6c93a9e89c2d66bd)
(k 7 9 0x17a59a445997a5cc7c9d8b32e494af5230d0a5639665ec24949454b67631c53a2cb5ab6b384b242cc64a9eb70f09d23d7a2750b5985c8b959a95052f42e54a14ab98293285878b516a59a3447d7259a643da464b89d59af60325))
(br 76
(k 7 10 0x6d27487a9c4e48d42891484da12f1312ba0c3d0b4eae44886b23d3abd1053c8b94a4bd295224a4b9428bd11a5ece489c85fe13f132b61ce470f42cada16ff4eacc28eb34ae421529b17295a9c7f8b94dace1f2f)
(k 7 10 0x21e85a0aa690f91a346390595a944f9014151a2e44fc254ab509b136b52529d469234ad0b036d1e9b091130552acc0751acdb0991848a240f35d91a753e4252e07a4ba4448a125aa2426e1e85a7566bd))))))))
(br 98
(br 144
(br 96
(k 7 10 0x284639567faa43a8754f8a94384f487549d557111564491d1b5530509d13b21e26c720e43d1f89aae72126754ec4b91eab11344666870db05549134749b9574174a948989d2ad0f0e629d3a23e7355c1cffa087788b43d061753e9d02ad43392e8fb3d88a0a23c55c3d0714b53957370a7398a76ba269990f9ec6c89a6680bfe3a99)
(br 116
(k 6 9 0x4ea9429e462ad6646d4b1d11d11b354a56613f299188ec6c4eaad4b1302ad3a99a08990ee46aae3a13a8d0ab46a5e530711a5288d2949910f83aad3a43d6a03d9e9d48e93a9911d83aad5311)
(br 76
(k 7 10 0x11d8da0ea70ff4b86735c8d14b3bc760eab28a5584dc3e5e4bdfeb311b41d4e5152f3fd669104bbfd0f8d8a70fa97acc4faae2229cd71015994e43d5673156809ae9783a7489a5210e9d8888d9ff2f1de2965aab8291b4bc8da0ed7047d1d335290749aae3aa9)
(br 131
(k 7 11 0x9225d232906ba58a58d9562ae6e2943aaadde890ab828a5a72a72ad1a4dd7a791373bd4aa911a5e8d744a521d48d2942849226f593caf41014ccbf593caae720938ea227510e55a0a41622a5549ec0ea9329424425a7696bd5784151a794a54e0bd234f34b11a448f29711a5296a2f4f3395584161a21c938e9d443a0a2671155a955271)
(k 6 10 0x152a587cd4234ab3c9531d04ed65124d47fd64f2bd12e54ca47f838aa54b050a5248ab11ab52751215643a0aa5548a10921569f44a7444ad42941e8ef4993e559d49e43aa4f711)))))
(br 150
(br 116
(k 7 11 0x4ed294f9568109f9192395a3a9914e4a56655a3412f46a165225d4e252915796ac90a713aab4088eaa4914c894acc4fd22a72ad1a2bc4a4d68da9c53ad5930705794e0e73b59df5922cc4c95e59a7459aa4c1102ab8ec3c23427eb6815988f12e81538a72ad820fa9f0fa932264f94e0e27355a356a1266d2655305)
(br 130
(k 7 10 0x1af4d294112ab5a9012028dd347154c1c9487b41c17cef11a7155a256a24ca507b18ea53e8c71deab46cdb4d0de21d26529c552f316614aab14b1b54a644f8c71b54a0f336aad122ad3229420d4a31d1b499b552c1)
(br 137
(k 7 10 0x813248ea022ccaf25d9211b2911aab9c853a34a50a94b94ec93888d15e4bb250b0725253883a9c97acca54e88d2cd220e625e36c91569ba36a554a644749ca3aab409234c85391b4f90f5598f491329d8a79b89f8d87f43d5646c6b63ce54ac1)
(k 7 10 0x1565394af30a560c2c305323cd930f0c1a488d296724c8f3265920a7adbce1a0b59ca360f2f1822472914e54b249ca961a2a4b3053b267af314a9a9498eb061e4aca714ad71590d3494e5022cca74c8a735d4ac1859411523bd332313254c744751e86b2416a87d6e7294cbc9587f8e85f192a7094b255260bbe4629c5f85d660e87))))
(br 141
(br 96
(k 7 10 0x2649e9d2a50972acfa13e55c4d3af906bcf4d62949c932a70c71fe720fa971fe56ab1454ea7a9f89c4429cd7978a70774f54e9920e95aacf22949f2add231c52a5c95a9c4e5429f89c740a92268936c469a09f23d4b518e8539564f86d52ba67b05)
(br 90
(k 7 12 0x1f3512227c8f7391294e4f95391d4a477bcd2647444c44f95589b0f34091aa7649ac0f683a367229c8e9e6931e68e847a05599caadf224c4793979a6c479e6a7649e4539921ed5610d4e52942be53f1313e5753b64841d134f6728d94a22e91e66b88fa894b5386b86bd2d27a8a34891528f55819d3647d245f29d260ba3e95140be53f05)
(br 84
(k 6 11 0x2649e90f8e93986b248e87b8894a1394352e4f9ec8564828a7d4bc4533131321b6a30514a5763a8887d0a536cf452c760ae9)
(k 7 12 0x27c4fbe48113e4bc88cf5267529ac90ba3a93e1f25d4c92f1e4e90ff5924d1aa725253529435925384bcbd135e85eabca70a7294c986cbc2bc9f5e94b1323ae99ca447c93331c4d8f941c3e723e511434476728882e91a85ce6522aca74ccf4d6234bd10b43d079cc7486a3a2bc558bd57d2e72f93c89c9394f9ec27e522349f7ca144f94e998993929caf4445594a43cab46c75d29d))))
(br 135
(br 116
(k 5 8 0x16af928ac90a93067b0509da2c44528a9047acd1a9d10252aac46b1e731d)
(br 96
(k 6 9 0x11d1529ca7411e7d9ea3a4bd134eacc276720fb27227391529ca3d8ea526a18f398ea0a31c50ca943a767a9f20a5263a4d5493e67a2745fe271d2233d9c897a271d41552ab)
(k 7 12 0x8e95d98aa41669d8ece42742cd1a8508d449524e85f42a1e722a4274abada573997a0b1110a9c9395795b29d134165630ca72729aa8b134151616a3c91d4d6273920a2b699a1e22a955c1c14e8ea4ef90ab7c94b394e9113256a1529b41cada9e5e2a293be488aa60af3)))
(br 96
(k 7 10 0x13a8b20a23d6a931134e9fe42d0513945c4d8ea52a64753a13b11a29057facc748c727626244b511ec782a7c3fe3a4753d858ef4be22112222a9224db4d23e77cf51d8289a98e8097c31ceaef2229aa7e26ab)
(k 7 10 0x44c4352f598992ad2f16655933454e8a2a6477a5e52d13a2a1d055484f992871de27e274d25e82a3d6b1105abe63a8893d85863a52559b4448ef7cad60af307989b6493f4d5a8c713eb58288f274b52bc4e9525aace1613f454a42d4a94fb1c94a7626e9))))))
(br 128
(br 144
(br 94
(br 96
(k 7 10 0x1a49941d230b328e969c882a246b93d4c5192723c734fcdc26f594497d4ca744e879d1c9dd648f85f25e0f3509783c1512ab09d2669f27283aac4cc35ce63e89822e96ab83a5d121668b32c6b2969dc1532ff)
(k 7 11 0x51947565e65bc7c9d96eff20a7f946017512ab8fa456e65acc5188fced2b5b99627426e3eb979cfc459e6658cb998f31fecb35c8c2253a28c9d309321fcd74ac5193acb0a38d7294893aab9c84eacc1fe6b38abc4d4fea305f23cac8b97f9fc7aaba582665665ca4449329d25665ae4a396eab14b55bfd2f07))
(br 130
(k 7 11 0x1f45c96e8d1720e663ad447c9746ae5e64ed2b5bcfc548ff6587fa364ab311e7f85ca665a8e91d2e4895ab044c8a960894b0cb72acb99685c957438e844a4c949756a2a43fd665b8a955a64fa2ccab2e4494995cd2c5996e53aa51b07)
(br 142
(k 7 10 0x133231fe1a4995987f9724ea6646cb16e2657204bbbd32b991bcc548d223cb9116968a29d13f1313f1f59627e6e6bbcc6b96665bfd32c104badd2a27460aa4b93a8b925ca94692b16f371665cd2c598b32dcee5c91a7328e5392624d462ccb746aa4558b91d48b4e8a5bfcb746a5d3307)
(k 7 9 0x2ac9caa44e552b71e63ce4632cab83ae4585454790732dfe2dc54b2d720f70732d3a21ecb2722ec1d56b3055c1c59a4679996554a925e0e994e84ba72b724659b2c1725ba5e3ef30b32ad3a1644996e6b5a8b91327faccb74b8b32dd2b12aab146cb54c1d1b29))))
(br 132
(br 94
(k 6 10 0x4696a60c9c5a8ab8392748d962d582870928d7235b92379855c9529838652d582952521fc9120eb55b929658732ad83131079484bca446ce63e22683ca45c91e2055f2315e77c9c91a529cc7cd6a3)
(br 100
(k 6 9 0x254b514e5a9668d0b346a8c2356610b13a6846a8c9591adc2269b21ea35c9235ab2c0b528ece8f91bcc52d1a52d4711e5cd365a2344392a8988d51a166a2a442b2e5307)
(k 7 11 0x4b4951565195228a55c4d6e23d6624653626b7246f3125a5a27075ca348396e9e9074a84ac8cb341d6a057d9cda9503d2cd724acf4ea246b92cc91ad45a966a3059cda8f3bd7211f235abcc5a8b3459570709741d2a47d462cc85916598d76789add1b29)))
(br 150
(br 130
(br 96
(k 5 7 0x23cc705d24c584bab74cae4215f244ad42651e6385d0ba49c855ba657295)
(k 7 11 0x10746ae4558b9468811f25d4aadc2056621ef91223e4e624652995b88fa4c43d6b4c926cb0b32e91a11f2547d2707196838914c91a06b5188959d6c4c94e7f2eadd7285061a4e0e172799965bd351a2ccb724d32a904d9af292a5e635d6e32c8fbcc46c951208d87b2d660a296e8565c3df210aa5a9ca909fa165254adc2a6522345d5ca4c5be86a58b92268e54aae0eb5))
(br 137
(k 7 12 0x9a81acb394a14b55b84facd961392ad3a42cd4146c32cd3a4e56a42ca60e8112912eb9152c30ab87ace0e2cf2915694acc0fe97b396635ae5962e4ab47454d345a92254ca56e8d252a68a9077b3ae48790f37ace0e1bd2309d4f8deb36585cc8d822a4358fe2e52ac10b9a687f1ae52855ba64358639aca9a68b32a4b52e59616a5495f2914e42ae60ec9)
(br 81
(br 142
(k 6 9 0x438ef55c1c548c14c8839af3f7cbcc4dd3264860a64c92a67f0b0a735de63e44b9564c8b540ae45ab260e26483be5834b)
(k 7 11 0x14b5042e4204d6afad85cbbd96274648ef4cae697231394e90a2145cc8d3b648ab9a848eb6871725ad3a276464e6a69915318335a1aad3b7cc3c468f30b9ad95661c1c5ba365204dae50a30d3b411666196f294c94b64c7c53a3e659662160e19659a7483966859a859ca51a19683a3eb92cc65a0e204b759ca435d35322a42769fb2d0742ae442abd930b))
(k 7 10 0xc913a6589ca6582f90cb948599ae57a15930b1237c88564a160f94eb0431d523e56af31e6265830b0b56488d1829d15e77ae6461723e5829d1f223d92b58ec1e96870b5649f21927cc3c266ce535af0b1331f5b87cad4325af0b47de642c5cc7410aa716f4387be582324b50994792342e52b725640932af2b695a16b92164b89954aac3e56a47c49a3d7264d2e0e95))))
(br 135
(br 156
(k 7 11 0x5d4ac3fd32f92d42e8ab7c9523e513214a91e53248c60be67a7d0ab51851aac95a1e2230c2d582870f660aac2ccc39d956a37c8f9147410f96185d599e5329d1720f647ae53a4456a2ac30cb34ed65462e4b32ac5b89d59be62648c28d3a5bbe67a8d1827f84ea3d070c34e956c1438a0ab29a94156646a9a7546bd)
(k 7 12 0x1f48d046accab2f66a838bd928b911ab347d2788a74176ba5e923192192b393a46cb9e927172448a32568764895a1c82a7c95a4eab3cd76222e42ec145ca0a8d11ebd10e57cba3fd454697ac992ad465889992cb227079a8b3166cb41e0a04ea647591cf441c55acc893e91b0588aa44d451c453a17254c142ae4ef910a4164e999e89aa749ec9d7ac1))
(br 96
(k 6 9 0x9d4fbe424c89558ab28cfa2acb50baa30b54fc4d3b110994e8a4aac953c859be56b1d11f51ad2226f9156895aaf4558639730b9e9511f2b58e89913db4a257b05)
(br 90
(k 7 10 0x874dbcc409929289388a8c43b2c8ea229ea272309fce51a4f525648799973d44d7a4f52908db4c960a1265b90e55a0b5d88a2464a0a20a8f888bd49446c454620aff13a55a0a8f65acc5184e945358a2a3d261ad574b888544d6f3828a30af35ade26f9)
(k 7 12 0x35d46b711ab311ab920a226993e5053e91a8e9135ea4432d923250519311368c9032ceab32de229ec14fa2cc59c1459c4c5b8649e4a365cf51a8eaa43e51e51428a9959c4e222acb92f5e620455be4b92f44a51a4e48f93e57c4532123adce57ab351823d725588f5e87723c9f59a3b3d1661674588d2c1354468ab34fc4d969d)))))))
(br 133
(br 132
(br 94
(k 7 11 0x4f4ae8b33c8a536c944fbcc2bd1f368af4a86d89adc1e53ecb13d4796623d5644d3e50b049b9ae4f42961e4fc164a35c3ca0a9f79882a44829b4255ae47ad56e10555a3c2ad1b4e4f29f6584151eab20a26b05b78ce9f60a242bc730be3995f254a51e2bc60a7dae28c9f658c1898c120a4954d36adc1f6ba9ca8e3e7f)
(br 70
(br 89
(k 5 8 0x2d4872b279272a313920863d360a31cd631d46b713e8f855cf61f1107543d1e16b2543d56e9)
(k 7 11 0x254899ba3d52c7222748559471f35852c94951564a8fe44cdd1e2adae1e6811e6ab0852a676214a96bc6c43894c8c896ba3d4eb51563cd4e05aaae9ef348c4392a3ce0aa547ae423d355667a9683fcdd1347eee29c649113a6a71f12a74a0ad7989350d74aa27299189f16a3f87f1b44fad5d28f44c1fd1eb7b5c6b9565c8939b49493e225aeb547d3c638c74893e27c6b0d6d7a9c7e9ab7))
(br 82
(br 150
(k 6 10 0xf313747cb3a5ace31c6b89d3423cfe204715391f358a72cccb14e65cdc4aa767990e8f3089d956b732cf344d6465a6e4e6273511e29b1f5b91f60844c3d9632de705)
(br 158
(k 7 13 0x308a732cb323cc11e85d5a8b923d0a20ca5a3c5c98ef32a70f36c942cccb3258e0d6b5a486591ec74de6b270c727d1e43c9f538549829f0a99dc3d971b0c74f9461d4a91825998f5d54cae5a4c713b8daa70f324db1f)
(k 7 10 0x53c8b27cc7123a7a6e23c9f65a3f5329623edf6723e8988323d821828f27d965992747d13638f327d6a7d063a4d2220a74acf473a83aa3c5ca36a711e93b2de66d07f11e612456e29c836091347d8e26e89adc44cfec121e51b2cb326e43d2765a3e4e626c73e87507547bcc64cc479ab264cdcdb5d)))
(br 100
(k 5 6 0x25a9515d36a8c5a836bcd2b3d14e57939948eb2311e4f4eab3)
(br 130
(k 7 11 0x479af2546c244549d56f1f1564b57211f8dadcb50bab9a6a2412d215025598e955b9253a4cb5acc4429253a5123aacc4c4da0b727d2a6111fa9a265a13e46d268511e9512a429741cea627d2a27d0a8112a55839c6c674f8d747d26549d67ac1)
(k 6 9 0x854b411eab609f44a93d5a85b9b4448da59cf4eb290750a35c9769a15b49ae43aaccc19e8d717427c932ecf56a1d49ba2659a84518899d556c11e66b93e24c5d9ead4fb11))))))
(br 150
(br 78
(k 7 11 0x59865966a310755c4e6b3923679a0e2ad9632d67291139c859ce63a46c5abcc59c1c4793e21d132fb2e528d1075269615739899398e9131473b20e659ae60a1c2bcb26baac35d8263bceb244c659473b20e65946ab08f608b983895b048f27d966ba1e82a50591074986b529fd72244ab35d6635c2ccd7a4c746ba2629c832cd4621d2744cd735d058299)
(br 68
(br 130
(k 7 10 0x10714952adcb9086a9566133295b8869662de1e48d05728520e598712154d5b88f27d0f65aa419e0e6596e15652c1cb74888f46c12c73a4b2e1e1570708583a9ab76b90732c8fa9c55b5ca98d7a4a568f79ad45585ba15722ae62c1)
(k 7 13 0x1464ab042de7228c4a5473954a3415f295b8b35c8ab2e54d60a646b8a94a847d569127d3910635bcd461ae2644c89ce66a18f1313279a8c6586b19e72156a321e1e6b94979ad42acf351859c1cf343aa6b20e60d71328c7aab0658d6c78989951a144e62643d4635d0eb5a0a942e52a26463acc44d0794abc3188391f8da8e5217532b9428f32bc57c4c38a5423e769488f79a8d6ac9))
(br 83
(br 148
(k 5 7 0x47c8d9e66d1135a93f4288d264c9415530729654828d03395a89f95e9127d0ab3)
(k 7 12 0xc9264648b932499488b960d2c85051c6e62a905caccc151a27391822d4c1a4889a96722d5052355241421e72a55c8b31b49cc4d926112a10a9cb0460ae5022d442b04a9828b520ea9226b91525cacd1a18305227390c143ae54a2cc6d10313255935106d609720b942a66822e4a9828952369282e91ab32967279ad5933d))
(br 73
(k 7 11 0x65a8c5cc143252a4c8c95785bcac52c7c52b2c43a0b075ca1414acb5191f21b0714acb8282fc7c64a468f35c1cd1ecb4aaa43b8a50c95cc7c79a4b2b478474c93b8d6a325264a5454972216530583894a0a529928f1927f10e9ea533f65ad43e865a8cab2e5024f463bccab1964752b479ae87528d71966b88f32cd7a0cf53220c4191e99196a92e60ac1)
(k 7 9 0x5caacaf0998292ab70955ba946489ca9451b242967a94a656e1924cabc41d92a308383a72a55ca1432c8f3d8ab0a325652b78383ce0ea364879b24b952ad420c954f95623c61227494e4b9528b908f20cd71cd3952cf532c1)))))
(br 156
(br 135
(k 7 12 0x53ad47d2346b88f95a742744ed6d664ec31eb72724a8ed3d962b72753d3b8fa8c8d98e11a852d49d928893049d5e8a3172598b335d5f591ae91a62b52a59213a9189d3feb6b313ad71ff3f8e823cbeb30a323d971b16647d4654ae443996c716610e23cba23cd75395abc4c95614e850bac1a9b5c4e9966bbfe233d13d2754152857c6d923243aaa4c10752ad6f59a763ae9)
(br 141
(k 7 9 0x2bc9d15e910d7538ab35d5eb515e8fb1c4794e8f8c92f5962f45583ed6d3eb56b89fb2cd727f1f35cf49b85e9fe0e8f88f2b71f11e4fb2e4e32e764dc4fcd61ad0d1f4a1adc1d5ea304ec74a5608a732cd74a56a14641cd7578632773f538a74fad592e9)
(br 116
(k 5 9 0x3a94a224a548adc468a90814f91e913aacc52b045054a64a52b5051b0448946b38e8b52ce529d)
(k 7 10 0x15e47a24c115b358a66086b52c7c889922f58227d4acb10da785e9930d2e4c7ad84c9f53ab3166274b5659821831d19660af4c93c8479e62ccc765a74c10b794ad4d611260a0d1f14d5299292b2c3eacd473d13e32cc724463a1a851969d528579ac4f8a357a851f0830d6af5b8af51c35124a456d465bc34264ce31d6e27d967509f6587d51a756647c3a97a4ea7d8313))))
(br 96
(br 135
(k 5 8 0x11d17b3113b351114e89f172a52667a8504c557055e8b931e7a4453d23ae94ec9c9ea3aa9)
(br 141
(k 6 9 0x8f3a49ec149ec4474a6288a0a9f0e94f94e09353cf44f54f3114e9ec463ef309daca62275d232d07a8c742252a8285295d4f5331f538b52f4989598ea550520a8eba53ed7)
(k 7 11 0x4451d23a479af4b3a447cd7a0a6223e47d0447cc4da8ec14264819b8b55c84fb2d8f3d1414c85a86bb4d3451d76221b60a5245bd570508f27e6623cff1e6abb496b315ea24504da5e863a97513a63a13f13888ab31c9eae4e9829d4499465054a5e8cb2cca3166b9524a0ba63a09f9ba3ea344e229d)))
(br 90
(br 147
(k 7 13 0x2947724652a3c23d513688f52b2c496923ce5288888a34a574a741e647996932de0a1572b35c6b9f49d0d788c354a2622566bd362294adc79c951a32c82adcf35e89521ae921aa364895d344ad4a649495ec9435e9b2941474c36a221a5ea0b4d4945054a64ba432dd289c46ba89)
(br 141
(br 174
(k 6 9 0x13b4789523daf250d7929920cb35d4b3d82ba414669174c228ce95297a1353d1d242a2593311ae27ad75388f14a64a259711)
(k 7 13 0x2751e2954e9f1291cd1e4148d222a4a954ef31125ea1a23ca711e53aa67ac90635793e2be964f44697b31399314f50a29d52d7112528af20aa5478a56592915f05839053a5ae122529fe57a3c3251252a7e57a9c829924fe3b070d623c763bb5e96414648cb52ba44c5ae414c94760f4b3989eb25050a746ca50a53482cf4479ae82c346593f53c755351))
(k 6 8 0x13d4ad31474ada63251e61572b4c5d22945598f49159529925ecc64a23ea313ae906d1f592324ba224a952cf6235d)))
(k 7 12 0x494e90b9798bd2e4a52deb3659d32718e234a55c9295ec6c468ea82898d351d415e64f51321b05658a50cb2ce1b05749054761e20e53c742dccb829d428cb9196c7a6865a8d05429d28d11e6592a74a0aa527a8eb26363cc98a0acb13221a892754ae91124e85b8cb63c4ceb111e60a54ec75d23a43acf42cdd29d88c3c14ea34156e0ea224954154acb6389564c6ebaa9))))))
(br 83
(br 143
(br 141
(br 100
(k 6 8 0x868b996a4425d1a1868f52c240dea346aa4848a69b6522948941e724ed13434575131141cc21c49ea22a69e552b5)
(br 96
(k 7 9 0x97cb492a5a9d2133d2134d14a1572d0fe42a94ba2e4814ecd42a493908d727e9a2a4990994aa244995351d3ee99689f2d475126a521e6b9334fc267b050ea2d44fa146b9b42146d82a2675a6875132d70f2f32d42e8da1d526a59e8f327c549d53b11)
(br 90
(k 6 8 0x13e6bc25070e94f84fcbe8d11a896bc446b8f324455b5d1283c141d29f9d9e61ac4fc4e9a35c74a7e220c2f324474b5c74a7e0aa5)
(br 92
(k 6 8 0x42c14a69114152ef314d4c94d4688d82a4488888926852a51248505839d43683d23482c252d428f31e7594453aa5)
(k 7 11 0x82a549929435d054a89f52c244c86b28c35a946ba667235c9513ea584a149ca129aa524260a9111a2354611a894aaa42a60a1394694b354147a2543b9054a9328520a4c91aa915b88a7425c99ac874ce50a4ea95e62640ba5b9b60a9521254a349d10a4ea95ae424276727495335036a56120da955493b291328493524cb754c14eac3)))))
(br 132
(br 100
(k 5 7 0x1acc3a58b5236768f0814e4a95a91141c972b64a6969dacd1aa306d9d90720e8890da69b696b7)
(k 7 10 0x166750a5a35aea341c559399d88d06da69d4a691659b5e96b71ae4f89f5a93d3a85b8a9136855c9d45ba7ca9b5d1b1109f5a9462e46bad62211e55ad5d221f3b08d534b3489af4b5b93d244d727655a7c4ed33a68b72ac99a4e7a7560c1455a7623cb7828b306b1cea659aac4b51e5bc1522304b74f92f444998db4d0e92dc49b060a1b6233d434eaa5))
(br 135
(k 7 11 0x2e4791464c899618995ca7488946325e6294ab74ad4798b51829d8884dad4c1749843a4b92454a3cc61c1d3a20b073cc55c444f9562ad3b52ba56a7309912b82c1c304b98289b4cbce8221aa514ac17493d16660a762285136146d71e69b16f13ad883c3656444e94ad5b44d5609d519d31d166648e952c3677391e628e7211b393a63a41c5bba60a4e5921469b4ae22a9)
(br 144
(k 7 10 0xb1a72b725229654a74ea23460ab2a52aca0a532b79c1c2dce941c4bbcd1a0eb073a4f352c345b9324b58292851e96911262a4eb2b838264b9529835d17260a5c4c982a979c1416aa5305e64348d0a579a746089f5aa4c4e87946aa6562a69711)
(k 7 10 0x28c949ae4a5932f16a5289c8d6b564bcc35d6a2d592e91292ad3a14a8b1d2ab4ade61ac9528c4ca52e94882fad42461b4b4ad93071465b8ab6089928ca688194956b74893e11a18d6aa32dd93130a92e483ca45bba522304e94f844932b730455ba5ae2dc3a50255b0444a5222c9b2add254ad5e705)))))
(br 148
(br 132
(br 70
(k 6 9 0x4bae47cad4c91214f8b705a9ae96f3a7c8c166c95186b22cab5bc4c5a8b72d5162269755c1c478c923c89a7ebe1f3132624c6ced7979df1b)
(k 7 11 0x11b6b86d79b0c91a363cc91b5e9654adc4b8f341c47aa677a7b1b36b243a8b7126b92e859c4c24cba408ea4fc6e7a44d073ce5a07cce56f1341c97bce1a8512d2e82632f5bc6dae29f2310d97be497c1de644c44d3d2ec6d3e4b491a0e5d14da588da3c87549b432e265364683c3592b5))
(br 141
(k 7 10 0x8d12a5ca5c41c35d6e9596a440da2dadc9e1bcc351850c1d2aa91134f489a3552226b94f45c8e961a367244c77c1e5a85113226995c84a9470744d869d1ae648d7519d24f4ba0736bcfcf98284f96ef98993f1269122674b260eb5)
(k 7 10 0x1925a8937c835c25d1ac936ba6470d16a4be1a99845ba647071661d2c32ccb7418e9102cb25e57acc59add222cccb196b74f84fa5eb319674a5ca92541ccd62dd0725ecb40ad5931309d889e63cc5496a4ec46463a423672a3166b7246245664fb2e2609346ad455a5665a7455893959969708d2bc959589565aa60f21)))
(br 153
(br 141
(br 84
(k 5 7 0x13e619a482a2275088b5d824f47527586990d74797244c88cfd0f61a34468eac9)
(br 66
(k 7 12 0x9d9e642513a693b13f4d3cdf21af4d27af3888565514f4d6a527c9382ad488a0a44c1ae22d74c847c144167ae927a1d89dac825be65a6b5285f49b04414d64683aa0aaf49ae474a0a44ce91d68e4165620e1e2563b12de6445ae444afa5f4d2229d25e87a3672c3)
(br 75
(k 5 7 0xc630496c33243cd093690547477cb582a51214258623d728d11d8989cc4df22be229d)
(k 7 11 0x1e422299619729d1863e53a2546d0af52cf48d8491d32505146829d2f913e44d3b649af693cd6a27a79a6a4eb0c35d1e35cf327cfea5608a51869d08f5288f4f888a0aaf49ad4499054f83ccd6811fd4ac1ae9849e922609110579e47f2ed344093e49c756a184a31e4910be899139d90f6bad51a47489cd45a95e61be48998657c453b39))))
(br 135
(br 84
(k 4 7 0x41511264c91968d2e43a4f332e3a3a6229d)
(br 66
(k 6 9 0x979e665cf4416121ad071672f7c9d32d0c30a2a59e8f912f7ca965a0c2b530d1a8f11e5988f95888c14993ccd6b92821e7399a8f31e62648783a5f2d7c95b4ae229d)
(k 7 11 0x609d32d16a1d33b32e5a8f2e44453560830de6f996a7496864a3ce9157110cb3a67632ce955d8425b51408f23a46b32cc2f35a852ae4519e6f91971114ae922296a6441c2ebcdf274a22614ed7460879b25115a85c8f955ad63a2acb9244798cb479724451d55ad51a1471d0c12648f1f2a332e3b6125e1ad2f4794665cd44769e61bcd3b39)))
(br 132
(k 7 10 0x14af34451312f64c8c2d45ca15e68886196a8f2e646899745c9564e4c989cf482879c8df213ecb41c5591ef35290732cf364cb43a46bc450722261bcd023cc6bad53b4788f15b35bcd721393ac1c485115abcd568d)
(k 7 10 0xab1deb990bcc1af5f79c442e60a51c95a15f211ef913ac3798a6a5eb5649353e47c982f3326461730520c2acc32e51a4e9d45c98677bce4307159222a94e972475591829f5585cb05071971d324558ab95a3a64acc2763a64ba65b13))))
(br 135
(br 84
(k 6 8 0x86a36b720a889d44c50a0bf1b9c8b7415d24ac2ddae61c6e228d2224793a1236b9b41bdaec18da642dccb8681b6773148d1e0da8d1d636c9)
(br 183
(k 7 12 0x56c3e5961822e49d2ad66f997c4c1ae3256674cb51dad92d47582304609932f0c974a5f2d7c874ad4c198cec426764151105a90ad7a9a96b64d52f0b577cee624d54713252cec1dea59dcc4223536bd6d831b04bdf26d0c332c9b9ca650a132b92768db0d3a1d29ca9414a4fa6de643c451d276439361cc889b5e6c95a8c321c21cb635916a506b42a658323)
(br 150
(k 6 11 0x192b512379a36a50e92e60a850f30ba857c85c9322ccf940a160a2d5920615b996325e65d16e6591f2513a992123cdf28552d7426646087919e6b56484694f4e92b42d4df339)
(k 7 11 0xb5192196479854a4e8c908f2631b30c456b5d135849093a6227ca1448d6a24685275f22575346e2209dadc8d0d46e3b390c14250a2544365e8da94428a5368b919252c6cbab52224c85ac6d4a7ca76ba3043cd4a21cf3264ba8514a2e4f32ad1b2e889c351b8ead44291d5aa349792315f1b8892b7c865c4d2327f1b8ea767359))))
(br 141
(br 130
(k 6 9 0xda833cc9f52c24468ea2dcdaa905596ed744895bccd727d4ab513e1b5453a8996b8833cc9f16e3a93e40b5e12204930e69f13eb50ea3890236a95d2c1)
(br 136
(k 7 13 0x6d05c9fca344889368c94b8f31b54b092124c8f3265861def311a3c9d57285172285869d145484a3468793a4eaa90f23689f2e93a0daa152b04468649af6f192efa6860a7cd75583f93f6f042b5c73b3bbde6b5)
(k 7 11 0x11d324a1074946a927e91a742a51ab58e897a3b3923a90ae41b56ae95283c8f39c93b74ad5930d1821ae79b0cb94688327c978b577bcc1450a1821fd0b473a93e30435a15e7350da778c12d53e1de6d79d654a2d4979de6d25c9d9961de6d79a959309)))
(k 6 9 0x5c982294c95ac242160a446432b1de9792f3bec6a58991d67eb7864cbce93cc1531d74875889e72186c8c648ab59859a34a5272750b322e1ac99791d4464241432c9959a7c598b711acb86b265b13))))))
(br 78
(br 148
(br 131
(k 7 12 0x2ccc31265c88335d875b1ae1cd6a59aac91a26cb1562f5962f45995e6197a0eaaf49cac3be5e498b52f4beab06b2e4b34697acb9c84ccac4a966ab32d53210991749528d262726b8eeab5a9391ae975e88323d1312e6b91e9528d8628c992d423d2a51b0c9caf55f1b)
(br 137
(k 7 9 0x11b4b42d5d22bd324448151ce41ee22748bd106b94c87527d96972227489f5189f65c8c13555ce5462d5d22563a53f4528674d44518d6a19d228d43398dbe4265d23a4f6518ff27d963a47f93ecb5583a4de4c91d40cb65eb3)
(k 7 14 0x264cb0af11a1679e87577a34999cae452d1e65af4d63bcd71ae9932e4223c65d1d1d35d2b1b1d24bd23658813a4599962cdaf2318648d6af39681ac9749bccff1af2390c341531ba295b2cd2f046ae4b51deaf3587b285471b9c877996ab18609b20cf33da35725a817d1ab92d5973f1dea2c8c4c93e55ace4311)))
(br 143
(br 136
(br 85
(k 5 7 0xf661a5c7794627e26c12263dacc4498644c7b5986b1dc8997d835b21f07)
(k 7 12 0x2d4b911e3dacc4b9361370f47a9441d721ad829318259a7c27290a5c91a0e935c90f599862d4b34f98c4d982227392a5660f6b314a9b28a1ed079c9823050790a4d727513e23d8628c971d57252d2b2265c9d43da7d669907f9095211a3a54a9b0a574a7d6a4e44d92f45136294994bc844c94aa35c8ef1ac3bcb9359273ba8d82f3))
(br 94
(k 6 10 0x20e49e4b0f09a8b9acbcd0716652a8e1a28e2648c5985f60c4c9187b2ccf2a387ce4799fe9a96944d0d41c89a0f35a18c11e70d44c1e4b9266730f41eb321)
(br 142
(k 6 8 0x47b054ab911360a64304f38794b838b313555b06262ad0d173071722656663c3d473915643d82e9)
(k 7 13 0x43c28e0e89cb41465a972f39cc3435e0e183131470d9d85cc3c5cc1de72112543d1360890c1c51c3d7249492c3c27e5a4e6431359874c849f4e49c823d727511e59a6451aae4a305d30f1562add30d15b619661fc9755890cad730752d04236a54789293989accb910d9c863ce54aab5190d2e5e60b952c3c4e4b952c4d8230cb91865cbcc5985f60aae0f35))))
(br 136
(br 121
(k 5 9 0x61982236b52e4c347cdc5c87f27d8247cac2acc387c1c3c92717e425bd3f43852ad5d2cb)
(br 85
(k 5 10 0xea4fab64e5f225c7702ccbe725f27d831325e4f92717e1ecb13e7f83d97e1eb30ea2a61f07)
(k 7 13 0x13f65c750f26e899132a58220eaf0d68da3d7217c3da95662a50f659d48d89c8a2a0d5f1b9b8b93042d4b95a54a7c88760a3e56294b530460a7e2623c478f65f11ea527d6611e4fc3d130e987a4e899d48765d7c23c21d52836184bc844ad0787ce5721dc87b2c3fa1e831074accb5290e8f27d824bc8f3fc3e91f0f0f69f0d63dabd6699)))
(br 135
(k 7 12 0x575391532d0ff56672bd05d4284393221d728552d0442927a495217b13063a1d4a14247966795ed66733524e575d21ae65d6c264cb1ed56adacd2328665a5e2ccc189cd49ebbe731d08f28c5dae8f39391b3cd0a6095d097a3ca3a1a4f518e8e90b927cc32cede6115e21d724bd6685968a34bc28cc155c4ca78a318251b5eb628dde142c13a4a389c7672f9)
(br 137
(k 7 10 0x9787fc857b590ba41d7a41ce94e54a41dfe4aca596d045e946429474ac59a7d9651d2b1529f608cb304b31462cd9660aac5199628582bd9ccd4514c1a38a3a564fb066a0c155cd672f9139264cb3a54a15297b2c9925ee9598a916650ce4e9608a1d4450ce5f31d)
(k 7 12 0x90a6459a42c11f28e87cce51d778c32acbd6bc6c6b8f9799358d85297b5912f1e75996be64a2ac6b8b93a87f26aa0ce4972a55630cb91865cd65e6a504f798b32e43cd7297a0a644e5fe4e66a4bd35a19393ccd7acaf64307))))))
(br 73
(br 143
(br 132
(k 7 11 0x2ac639224f863cbc36ba4eb4d152214a3618518d68d13e6ba556e1228d10a2ae0e755c86b2449f5aca42e91a2dcc107946ae4ea2dca6a7a4dad4c14f8b7305af1116e1b5822d4c12dcef11ab94884da36b52dc8db053e305af0516e5c96a136b52e4f214d42c6c2a4853da4646cdab71525ac1d2a2346d1732312a868d7468c312ad736ca546c9)
(br 130
(br 90
(k 7 11 0x2e43b92a929734f15627cf34a972779cc4a63a156e9958e94f8ab7997c06744cadd24fde69b0c1488b70895cb06562567327e9b79c8427e225a455ae58227d2b7495b4ac5f5b8295729b2ade72711e4d93d534be4a4b92c8e94a5223048f24e5f26d3e11f2717cada9a0ba6d9fa6de71b)
(k 6 9 0x8888ea55d28daa435e4247552c30994292217c2fa5552b703a91b11548a925246a465a11b3f2950790ae45497213f2525a1ae7a8eae54a2573d1ae959b4a8c747fc844798e20f2b5ccb44fc6d2ac1))
(br 134
(k 6 8 0x139484ab0c948adc748a56391d35c75618a364aa4518d61ad36236e92f8a33a488c6e6eb50a55192f41e5a147350ea5496b118d88390788a34548ea79a9642b9)
(br 136
(k 7 10 0x8e8eac1192b52b61831da5a8c5756ae916e133a694b3d5c8225474d075a2cf55d548528bb5d19251d345c8f37786b2fcf56a1474d0f31d5733d60c6c16aef368b516b3f0b95284d17cb93ab067a2a413d52b908f1ac5597c9b79ad51b21)
(k 6 10 0x2729084aadc4c922b92a4b594c6c28ce99a8912a474ad6522a452b047491b518a94aadc94ad4608735aaac5191d3252ab99691b2a44a91ab712a2552d52b04b514a46ae64307)))))
(br 90
(k 7 11 0x24a4a9729b9431277cbcd56494952bc649f2b98d857c6e568f090c8e227490d42493c15e621511174950f94fa3b053a42e93f3e60b2b8da6c9f9f24364613d44b2509416362371d7fb2c96a3615e6b2accb0e964a3b1bb795b11a28d02ab044abd462bdd31b044a1d46cb9c92b32d1b22242c155307)
(br 66
(k 7 11 0x20f2d1970920e23683d1e124c90764abc16763cf49e91b1141d0d9c90d10d659673be3707968ef41c9ec6c91ace77a6c3bde664a8e12b9077a8e2223c9b32c8dbbe122348dcb60e4451b41e0a4161aa9)
(k 7 10 0x24e8dcf4579075bcb4839de6b9368d082a0e955b852e6e839aeb7093a3d07296d75ba56126d084a0e41e36a15b86b5ca443bd073d91e41d6e658779ecb723ccb82861bbccb5188ec6d051926bc2446865c863a46c326368f156d796c1d2aa9))))
(br 94
(br 132
(k 6 11 0x14d5c94d77a0e2cab89b5390f282a449f11b82c3e4a8f24a22c48aacba35cd6535074aadc28eacc1556c1)
(k 7 10 0x4bd130ab928b707355937298d8f31564a8d6b79390f0d70d41d139cad40f3b7aae0a2ae1e09f7fc6d0f9890743c8dc4e72c1092cc45ca5e3635d3215d2e95c92a72b5226829b56e172558b94bc144bc35e615612f598dc14566371325e9ca36ff608284c2b71fe5cacc3c8ff3fa96ab2364a8ab5ca5e0f21))
(br 150
(br 130
(k 7 10 0x25c42a941bde6a913646cf31aea35290723c810fe47a9556b522611eab92acc4c93e27e3620556c11322ac4d9572546c599570787922b905f246b6282accad131535b86890cad720bf27226a1a96959cc48a5ca9558a5d64799ae4fca636b7)
(k 7 12 0x43d56c12d49c889b1c83addd22d4598ab5ac1c548ab5a97c5586ba54ab36839aad6a54ade528d10f4795f5ba0e1474135c51aa41ae129a85bc4d07a0a455641de6a50b59c84dad5d228ce9074ad53646d5b51bce1e252a30ae12f4d36adce9898b30c394972a59298da8e0ec90b907f89a1eb74298299))
(br 134
(k 7 10 0x2ccab20ea50b73a85141d4a852221b57252c845c8912154b0905bba4ea18f111666393c879216188f63ba48898616f376ba8d1a11e30dd25195c30dd251c1d4aa9146828b71e644dd29b1028886b35d6ea3468d711e4dd7c236d774cec489ae87a430520ef352888c6c889d3271362775f51ce5920d6b71079ca04a69d30529a13dd213d079ca949c9276bc4556b5)
(br 70
(k 7 11 0x2ccacae425ca32ad6e599726d09f0d6c75b9660ab88ae4f22cc4a4ab5192ab72e4aa31cb32e49da3655adcdb0920a838a331e3628e121e4a39c88f2ccc70b33d8b92ad1e790d78d8f63bc8f35d56a38893724287aac1dd56c305f88b1dd2a90951e6a998e6b5b892a3d664e49d9ae5723d461e66f0f39c946574d882a230f20a484a94e52788bcc5b8b71c47b2fb5d56b5)
(br 158
(k 7 11 0xa32ad8235cf32dc79aad6b0513352851add3244505266a55482e9323ac45056088122282a944db256b1b099898b313255b04b5152a588c84324a55a952608b318254adca324a1fe2279a6d72222754ed8e2144154ab516e8290552aa4408ea27ca982932c18d88893152ad4c1222a955c3c3a89f2ac609d62221e6badc54e1e6baac60a7e0a53455c442ad5346e1e4fc154b09)
(k 7 11 0x43d214243a9321aeb555c450514a4f9114156e1d3051825ac45565f4dc8490fa091126642157110b555a9460a667313192518c3156b5889322ac9960bbc324752646b8eaab88890a36b710f92aae0a6d15b52d4674863c45291465baae2613e3fd6e55b0455ad60a1462657244ca35ba1428d4aa920a1f622c11115594a64ad63612ab70ab6b8ea4fc445b83a9b45d55c144f88d956b72e4c72ea96134d)))))))))))))
(br 130
(br 90
(br 128
(br 147
(br 124
(k 5 8 0xef2cc0ba93439668f226b718a3597221d1e2e4a1a4566c12562adde0922ea4d36f3)
(br 96
(k 6 10 0x92a7aa294435c872b68b110d74796e4f95632c8f49d6421c9155a24a18cb0ffa1acd0e27dae35cf31574348ca447c8f32d260e624cf28d0b3438ad479d556b9)
(k 7 11 0x49ab41630d4d9aea31366bbcc35de62bd46156d75b8931225caac55c445c8b988a8c488ab6badc3fcfa12643d7449cb572cbada242a4ee26d1e1e53e0f29b245563fc28c8f4695628cab44d642d27555ae64a2b223e8a792e4a90f29f09b1127d2e51eab88847a348701e5727547aad96b3)))
(br 144
(k 7 10 0x6bbcc4cdfe6b88d5c8ff65acc23cab2a495953298e88f28e176a6a1a96ab6b817556a91534b7f8539295592949975730707323e569484f92b3b7f90b1ff3b6b84997447d568d5c8519232909f41d1ed7156ff0ba55847d66478d6ab46ae696c1)
(br 150
(k 7 12 0x839824d8b341d5e235ae1e73f41c39b047998215b3f839863a35cb31ae89b046b91d5590b3990b0748ca492888c3448aae2623ef315707445ae8908583824583078ebe410f55c1e26a90ad308c10e63fc1cba1832b05d60c7d0b0ad3e8852962b69e614092b4fd4b1964fcef55d3cbb0749907444ad05d55b040baab609cc53a1488aa51ab9)
(k 7 12 0x2f48f95b92d4465a22838c129d2913659ae415eb795be50a222b32270754d147c8f92cd9635c899455ccac2e42eaae266bca60e15b2cd1a4395e7fccd2b8889b32cb335cada0e23566b992d74608f9a292949460d151a50cb332c27f434d9964cd67251362ba3dd0ccb598b960c7dfef7))))
(br 123
(br 149
(k 7 10 0x599f28f112a29f232e1a21a93096435624a4c743526cb98a6c65849e422a6cb98a3d0d448c723c90a1a26d8ecb5488f1e65b88565c35f2a51525988723c939bd363cd4e29c485e69b0cb339e6434c23a9319ea3d4a3e4529f2f32b44854a15a5f9890d7cb2c2b5964c54f53b0526b9)
(br 143
(k 7 12 0x2cc2dadc9b14a52c3dd8d274ee125340fa7badc45250f6c17f82934b56d1e1fe84d2cf7114da7c2235b84972294b965822d4acb9d9370f0b70752f9967d848308fa9f23c54acc8b07d49b2dfe1fea59eca1a769f27e3fc8fa5a4d3629c9b1960fecb60a4d72ad1362a54a24c24d964da9572f3)
(br 134
(k 7 10 0xf6ff25e93a4aa515ab9093c953e24b438793113f5b2e55a24af9206b979a6c43c7cbcd4a2b497bcd72a707fd0d3e1529b8784fa6c9293eff56acc9797226c93a4dfe26cff13626df21c52152cee1e12f52ae5e6cb)
(k 7 11 0x26c4f84f9665d2f5224ed032969da07294d94a8f084acd4a4ed36c709b32de6196c15688f10b599964dc3c4290e4f51ef352847b2c4ede6a721e43d0347a6c26d0b87acd1ab910313e2161e56d0d3650c3a91e224f6a52b69f0694cd3ead598ad43d96ff))))
(br 98
(br 107
(k 6 9 0x236819ec8908f98a9c9494e4dac44a5210b2254d31b3d91b0a5c4e5a0d2738d91f2264ac2c8b93ca5829f15a2b423d5b313684692b3f0d32d484f60adc9e228f24ef34483891e8912d4aca60eab)
(br 127
(k 6 9 0x90a7cad9de43d039291f8da3c475562ac9323d1d8dc1c2530f0694a51a47c755623e89ca53ec125222729093559250b392c7d372708f26ca98fa2683c6ed2ad)
(br 87
(k 6 9 0x4fc4c5985d4466246df28f13195a1e48a3b070932ae5a9389b11eab8792225a93a367d4fba43bcb340898c0c77c9d26ad)
(br 77
(k 7 9 0x4c62228ef921f310b33c9037cc764a8f2369fa067c8226d3253e64ef3236548a38691e55649cc6061e44a5266d2b29493e4a4ac9e556b393ab42b6061572d8781ecfb2d20696ca49694787b1c43c3ea7df31b8992547c98d6c8fd848f92a89ca41f53f1b15a4793e49b1e4ee9)
(k 7 10 0x1de47b043a5829f0e94facc538c14f8ad12953b052612b3bca77cbcc399f224d53070c723e5641e527cb050f1d05f569665383061e87558ad059cb55656d8ee911a63839cb52794b047c87360c6d3f13)))))
(br 88
(br 107
(k 7 12 0x14916e51ca4237474d91b5196ee904f94e4d9ccab748815184a50d46a9c955bcc41cdd227e730e67111b39a154e0578da1a1c4e6e94d9094b43995ee955842485cc4e6a75b92715b93a972927e98927adc342be4e42c6c13e96226af93aad468916e4351b51844c6e922570349c8fd155114e5193e1c5371b74a9410b39a555e1dc6752c4a4e24b5d295558ab29642c6d4707)
(br 121
(k 6 9 0x252893e42431f39a36639511968fc861a2051b31e4ea514e4d8f91f329a191b29ccb74897a4eab13d3eb1ddf09)
(br 135
(k 7 12 0xe95490b0912b14e4dd15d27fcfc5389f31c639564d99dd244c22556ef15ea721a9b5187729d6e12a2acfb093fc88a4e54a6d973114e8981f50b133bd460fb1329d6e26d962dc5788d1f5374774be431ca3778af2dc77a8cd61cc2770d748f9426368510d39add4e46d0d28d361529b0de90a2d96a508557842a04730e654aae2707)
(k 7 12 0x44aac45a945791b52a9c529f29391f40c468713ec6c3bc9dd29b16e1d265a1d56538378ff030ff1b0be77a8e8fc9c8d91f51e4e6711f4866293b2d3626c41c51e5ae94a9274d99d5e0f95794e85090c35123e54eb723e31e428da4ecb23e40e1a0fe9b2be36e952cac2147d7492b5b8ef16e0e71b74a9c1f6369b528b724ee914e9585368e7d89c6df29f))))
(br 133
(br 131
(k 7 12 0x184898af6ba24a91af0d1ae29c569229328e529715354b49984295ae89988ad07123d12d7a4ae44fe3a6bca448851ceb4f5c838c343aae5298e8b7172a50ce5794b47aadaf210e657847aac9491da4abdaf1b)
(br 107
(k 7 11 0x1ec5babc46d829f1d25ca9426b095593e12547a7d8213ee959847ae4939568d91b49d1ee9529d45256e10da6adce95782bc4fa6adcf321ee955a245356e21aa5799292e5824f4aba144f55647ea694d2e122bb2526294ba61e3cc94ba4869253a51ea52de0614a8f2dc2ad4af325223d72c19691f12547d3ec1081d5d1f2d88f43d1f35a9636a7)
(br 137
(k 5 9 0x224c72e495c940b9569fcaf3594f570b7578b93a5293ac9c3a4749d68e29d3e31cb94a55b09)
(br 101
(k 6 9 0x1570f9e84a9ce4a2dc931665363a738fc241e63aa3c7f5591f2b48924a9887349e3ec149ae425679a2490a3684a4e938f92715b63c7484a4ef306744a421d64f2b47829d56891666387395a3e1ea5)
(br 89
(k 6 11 0x109256b91462525cc3d1e23b494a44851eb913e568ad0a21cd1c3990e6f23aa547c24ea294ab2e449d1f2b0a547852a3d565cc3d13251318795e4a44f94b0d93846c9492aae12e9)
(br 83
(k 7 12 0x424af087c94f35c9253a50f11e74bce128925221c94d3ca58e71f8491f23c98a9e4754f8fa4d72c112b4750f5c8b954d0384823a87cf51f0911d47ae5824250d5b884c7e3611e1728f92a3f4915b47c25e611787aac9ea771b435d2a5)
(k 7 11 0x74abc5c9253a55e8912224eab5cb0460881d25e60c2485693aae45a64e899290f21b2774a946085ba264e31ce946c44893a3d829109f13eb7a688f25582738490f47439c2463c9c485e68d9d2225093a4308e7493890f0ea448c33b10f98a3a54e12732a624dd244c9e4a8f528938fea3146770ab4483aaac93ab58223a31e1f2546cf352a3d731f)))))))
(br 83
(br 148
(br 129
(k 6 10 0x89d1d0f09f95daee92b4f310e6ba3c89840a232f15a3063b3fa1aac26e5e304ad1831d9f92b27ead57a4c475134889dc3c45cfdaeb7)
(br 84
(k 4 6 0x1094fc4bd1187cc488acc8988da4d7307)
(k 7 12 0x2e55b1b0c156c248fa0e27cb389cb42e4d78f8adc760e156d7899138491335c8722c998c141e26ab32c304e23a489a62c1438e932d673b879130c2b92bc5ca26849078e9cc1ce7e27d82d78ddbc83a3e182d78991f2562be3b07908871d33f226f923a89c1c6b97232ce642ace1e09f39c4cd72568e9ae5b486375d18235c609af2113e569ae8ec263e182d742626424d71ae8ecfc6b89fd0cd78eb06374b)))
(br 158
(br 132
(k 7 12 0x24cb71d42c88738a945291d3ccd74391132d66810cb87843ca527e7647696738f88ecee068f112598f349860c7442c3c92bcd4ab91ae294b38fa2e2865b9971f2630f398ad474f381aac7994d6b88193ed711e8f91d4f9cd823cc9f22e4f9cc79a3a4fd2c79c0d4b1b)
(k 7 11 0x18254c7420687c34ab98a6c8eabc444b7166ab11e22d6f0346cf21668d1570f40c60c6dd2088a365a81cc512d70d73cc6b9e703292aeaa30f46d1235c32d3b479564c4e70f04f9c6760da856bc6dd2a515a43cd73cd1221e215af11598d721e6bc6c35e368f3cd4a1ae47a9498a4d82b9))
(br 143
(k 7 11 0xa923643d571321a8d8a5cc48955a6c8d996798cb3ccc2a4889c351227d0f74a945b9020a530d645ba24e9868ad112b721ee95584fb04a49d2a50aba68c6898db5c83888a148f5988f4488da14c10ea8f136484e6f3528c1244ad0eb1b0c1959e721498733cc448eaa592124b3130a3c2049196a3ac12b556b913354d432449f156d79691b236929d4479568da7c8d8b755b5e9a2ccc18e83ab055b09)
(k 7 11 0x7525698d4c43879a5687d4c61528a2cad5e8f27689913226615289357c6c52a264748bc24a793f13a583050f313e498a947c9d21fd4a43c4cc2ab23646cea0938da148f04d1865ac195830aac4c50a8d878c1213258e88ebbd2b14a498854684f43c95e62ac4c5072fa4d5ab9))))
(br 73
(br 143
(br 147
(k 7 11 0x3a411a9b4fa3c95adccb12b4796e65ab4236f34c5366d098a3cb9959222444869ab979a24558f33588dba48d972f34d92b2ac798eab92968d87555c947491da889f929113ad6d1e256f31d43ab1d96a50913b89f2451d236ad2f86b21290aad1b9292a56d2b0bf1b0ea2b4eeab5c83ab1d96c1)
(br 132
(k 6 9 0x1f4a6c946094b3d15211ae94da441ecee1f55b46d1e4f5114949ec6d369f02e25f46a534b988910eab914d19763a597d82ad0ad1734b13d659ce9a32d831d)
(k 7 11 0x24a95a3ccb25665c8458dd2164ad658cb90a6ca68b219e0e609222629b53c6593632cbf63568a694a9b10a5497e3641cc1182910b23a8596595d60cacf390ae42b69254817d5a615c82fae49b94c743057265a6624a6595d48572751829f20e60ab636ff)))
(k 6 8 0x23a872bc8d90386ae4939253a606474e98da6c578af46d215c91d23b1b485372b23a84a4e4ad1d8d9fecb2428d92b5781dd5b1b7f83bd0c95c847f88f57c6e3b07))
(br 85
(k 7 11 0x1f4a946c54c244796f2714a5c8b793cac184a949d1e21aa9185275ba44528cb1dcb7398b916e74c4eba14a8f30452b2d110ee2bade4e05717d4ae92131154c3c0b92969a8f93bcc1fe71839d241d4d3a43e95d34c45461c4e92f817c3d4b077308e76f49d6ed7)
(k 7 11 0x2cc15daea314937879947272ba6c46c87b2cf34daf44ed2795921879277987b20e659bc48a1e95893cad0f65a3d661fc8f0f335ca98d92b3cd0f47d2449e5622e1e6b8d711e8dc9cd6574d88f15c7b3cc2e4f62bb5d46a52267987d4351b6b8ff245520d73f4ac93a1a7fa2d4ab7)))))))))
(br 96
(br 98
(br 82
(br 99
(k 5 7 0xa915a8ec64ad93247552256331f15645845c6487be4d71311e4c88f549f2ef)
(br 85
(k 6 10 0x15a2b6265f043cfe3aa79fe1fd0f899ac2b6871fe5679a1e56bbc43c4752d959c4879163e4db25a7a3c53d5a87896cad0f12ead9d92b2b50f8987c984909ce3aa7)
(k 7 12 0x1cd033690356a5aa71d29f095c2d1f96a4e43d214c9f243dd248496896d3d5a4ad0f0b6ad9d9aea71528c90f74a7ea68f10744d1f3983f9064b9277b2264fe3a7353839cac53a3f3b11e48c9c4d4fe0b6735385b2fc4c57632d74fc6c548ad8c88dc653eff)))
(br 107
(k 5 7 0x25a9f2422463623f2948447c0d2648439cb42e85d39c6d32a7)
(br 127
(k 7 9 0x8ea4c7788f8ea7c4993ead0914c933133033d889a4a40e622427325e028d9dacc44901202734c8809dc8f224da1dc8f27e49eba1ac7739a663a27c9d86d93c044cc74ac91294a1c4f95d8ea0240513879a51a0da9323d5aab)
(k 6 10 0x27c468da2a44fa365a2a61eab0995990f4b552c712143d321cd4e15d5247846acd8e0ee5d093a664baca35571d03bca44fc6e3a1024d1028ea7c25c9f9498e8d59811659d3dd2c724d5a91))))
(br 86
(br 123
(k 7 11 0x24cd71f2cc47d26cb109598b35e8ff49a4429cc725692a3cc2196ff31c23cb63d8d628c9724d971f848a720685a568f11ec70d665bfe32a514ec30834b881a765b42c8ccad1e2568f9ac1ac2d9be568f4698609248c7c92c2c0be47a4f1914d42cbf31ba8850be9749e8b2b097216664ad1f3fcfe45c2fcac2fc7d27a2b2d26b9)
(br 83
(k 7 12 0x4ba06ab0f240d224b93f1098dc7c52d2b8f83ac7cabc2e1242e074f49ae45c91f42e1223e0623c85c242dc6d3ed7087a3cc20db1f44cd704991e6d55a37038c91b7484b9d445d5644e36610973a82da3c47916ab29a92c6cc31f23647a9623e070b09310336a2d5627c85a074f478a5a070b40cf6120d72390f27a5ba7a14975ca942b88f91c5d8d816cea42a4c915c956425334ac95c3d1b40d1ec3)
(br 128
(k 7 9 0x9f23c4f91e25c8f358cb49c9c1fe47af4ab24e4e910fe498a59fc938f831e3f273589dc3cacccd4b2323c8d32747b0c1ad2e24493a3d8623e35a5c49cea8f5594f23d0b18617c77b186f21477a7c7c478559de3e65c9d26b9)
(k 7 12 0x8db0c61cac61a370711b3fd275cb2c83a1295909a5a4e81b5c848779388f529090913b93f1b7f8ff46cada3695a3d86212813fdae4fc28e7f4b4ac3a8a33baac2f8d61ae9624a7755a572d1533586ba587555c247f8849fe939dcbb1b5c94549ca2aa7091567fa94388a3379633fae5971f0612071915647ba46391e31e2624d9709528ab0cb3fa4c49d2db2a9e8f5c83a91b3fa7daf0b))))
(br 94
(br 123
(k 5 7 0xa335c7c35a1227dfe4ad4a8f32c35a124650132dfeb3)
(k 7 10 0x6b922b311e6b9337fa7c848f343d8627c8f17c7309a970929de5747c9d22ab20e1cd066587347839a648da7dae1aeb31228488f46dae9f113488cb47d1384aad130b13b42dae44c90a4ed74f8c35191335d272266ba25662166b1231d0d6c313ed747834b0c24e8788f99d6586891273592d43d131e65b91f2744a45561ad3b26625d12b31433b9ae6582dccd129f08f1acd21ad224cc52e0f2144aadff01))
(br 70
(br 123
(k 7 10 0x10f27d0111e23d7252b2c23d4a1ac2964287a3d732b063b0cff2e5523fca52e51e10f12ef35ca9461a8cd608f54a940bea949ae5971f063c961243c47d1c80a1f110e6b721e4aceaa924248a5d721228793f250f632c7ba1c05feb3)
(br 128
(br 92
(k 7 10 0x47cac6b91f0b0f395a166b1960ee2fa4e3e24d1ea907f659de0fecb0fe5f242969de3e3bd1f21689a3f2d43ca290e8591f3be43273590f49c278ce3fd2c93a1e7921e484889e64e7547aac4887390a1e1524bccc939ff2143d124852743c47ce6ab23e7fa5cd6b3)
(k 7 12 0x2a4938d6b31464889328c968e6b761885a7c52e5a21e892ba8dae1ad2119727122147276b95d672912b296a36190f6ba3c2265a87a3a17c6b4887f1595151d3bc7c2971f4cd273b9ac3c91288a3d86ab2764ed32077226431f21e50e4e226666b11f25c7f9d92193a1e0c29f99a3d562431f19647ccb90a1e8f5491103ad75562baab35d0ca2b2c4ce4b0f23e99c8566ff))
(br 133
(k 7 10 0x224b33a53f130e94a5669109f47874a7e2643c548b74f9d5670910631cd61851e2628ea3d5211d27d1f1f84832e364ad1d27d1e9374a9495a2607f83adc17e0e1fd96939883faac3587f65a4e3e1fd0f156754785b8a990a127559ae42cf294c92d4248fc6d3e27d66d7)
(k 7 13 0x4fbfc262ab798ab2a61ec310f598a5a77292131b51b5c35d2e43d6643d56b920665847ae6563fc4c556b9838a36b84fbfc6ba4e4f636e909130cee2951e225ae29447aa448aacbf5b08eaacee2369f479af250a9618e9529096ba545484aaa4e952b2c9e83badc8e97c3b9d5522531d1212fbcc9124e4ccce4263a7555ae63e93))))
(br 82
(br 123
(k 7 11 0x63b2c1ad732b12b4a99653c7c41847d8e7fa4d9612b39d154e26693d6d0b32c63c951f4ad1e6d12b5c87ca04b94192b2168fa568121e4c656b95391f06d43d4e811464bae44ad1f49b1d9651d0f2a6516627ccad1f3d)
(br 83
(br 158
(k 7 10 0x11b38a5c730c229e659c52e23cb946d0b3308f25640daeb94289f2072b11740e12a2c74e65b172558611ae8525e364f91d39899132ab2e4ba7f15621cf945881818459968123c2eae50b0f1d23892b43cd74390329f0f478cb04f8fa1e8f11f849ce8a3cc45e3a79c2423cea4bde70310e81c3d5644cd723e731e66bc6428e87d4d0347c246587349ba6366d)
(k 7 11 0x4acd703fc7e3699d3485a3e6b8d75ccb44663684a1e1730f2371921e47e3b0985884d342ae125e5f25ccb42e6631d9998446509859098f92142446d133be1274ccc5ca322e6421b6131fa687340c84c7c47e12610e6b98e9d4909218d8f335d0313247cf335e331ba690f24b1b40c8d9863a07a654941564db491f35ea6993e65b51))
(br 133
(k 7 10 0x213132365cc1c8323c2e89ec6d3ed720e4186f47c9f6592b127959b4308ac9853d36c751e6ba4c899d225449ae63e6b8c720c84865d1cd74ae9a8f3690935ce920695a4e8f282b98e9130c735c7c10963c7d263a53ecb2365cb5c32d193a50936a3e7a75)
(k 6 8 0x12d47484cf41b5961d49f8d89f35d1d7f91d23a3ab2d8e951e66b8cb35cea0c2d7968638cb849d63a1d431ceacb35e7ab912d0eb3d9593e18e99984754ae3a8f))))
(br 83
(br 107
(k 6 11 0x9923a812064f61e133214250f85a3c81a1e4ac4f69685c250f16e49c0cda1443997447d265b9b4999689f43d0314681216738eca44f6125ad592dcda2dc39a7e3a18c6b0da2e9cd331b)
(k 7 11 0x6d3cc85a3f1d0ba4091f8ea7c2061e27e12127290fea2a044ad0336a3e3a870399748196844d1f9da56858e98d9ce3a23c815ba441ae5a47d3b12194cace623a87d0ce90ba1e75939c7e364050f2568d9b495c751ec3))
(br 91
(k 7 10 0x2248e9d4958a5a571d0778d9fe898f8ff23ec723e027bb0c95895a3c4b6266b809ee0ba831ac8f85879a02771ac358799dc519acbb3d10b87a56266032d01fcba6b16ebb1d8fae481927a5a562e48dd348486d90d748d9732d14b4ad72938f93b43c21f3b5ccb45cc9e0223c23cd6552e44b6520b71f8da7e16d7)
(k 7 10 0x474ea8fc04f76188f23f0920232e3aff11e8f895a3e5d0ba47ceb1d65ae40db4346e3e46e0ec349aa41e61ae034b20244c9c49e0232c8f24b1f8ea4d72035ae533010a5c7d72936b85d0de4c87f31cbb013dc1731f23e026ba4d86a3))))))))
(br 132
(br 88
(br 86
(br 75
(k 6 11 0x6baac35d4724917518ef998a1ccca9a2ea38fae497a4a1272f50e3eff0e989a3ec723e5994a46dae9f03cae4ff4d8ff5987fa6e3ef7)
(k 7 10 0xcb252559fe63a2c9991f44e8a27ca9a6e4e79126539963fd3e851ae4d89b7b95313649aacc73fd966d1024f98e44cef26cfe3fc899276587d77b1d1612745b2c65c6c4d916ff1133bc77c9d16c73691b3fc498ef5186b53ae44f94623e9fa9913126a9c7e3628d724f5fecb42a940df2740d162262adae8d0ff93a7c49ea643c5f27d5649dfe9b3c89f4a4378cb4fbfd0ab3))
(br 94
(k 6 8 0x494d73bc778f91e64fa5cb392a8c8f827d670f3ce4acb0f34b87d2cc1bd72833cd461af1b043e86b365bfd3e85)
(br 70
(k 7 11 0x2e566b70b339ba463a4a778b30c254c4d6e1cd551feb3428c774a0c46d4e56d6631c222879498eb3518770d713172a712f9da16b35b91b2acc774c3c8d91b748a5ca4ab46d4647cff23f1b14d5cc2d6ed70a79ad4e2e43fa1eaba19d228f2f6b8c70c792a4f3d0855c86b63ccc4c48988ca5def3)
(br 82
(br 54
(k 6 9 0x166b724e859fe32e362de8e8312f7488dd0e4a2dccb12559996c7968a318e59adca795339ba51b2367f98ecb9ec3c43d2f25f53126c7658458d665b1ddef3)
(k 7 10 0x2bb0f3cc748cb28d3e102a31d28b878cb18eef799547f8a3a38cb172ef7986b1728da9c831463fd163fd3ecb1fe41ace1e850b732cc713d42a4b0f898b718ecb16e31d969f8fcb44f96e08b63bbde626c8b3cc63a7d9610f27d971b196ff10ec75491347c4f9971b16677996ff0f320d4659ae50a7d))
(k 6 8 0xb732c7991b6b832df37987a1447c42b5d6e47cf965863a5dd32d1e631dd2215f27d1ae798c774831de693262ff6591f3fc65b1d6e6d)))))
(br 123
(br 143
(k 7 12 0x14a5ea8c53966b717a14d479674b12a53ced6e9f24a56cb9296222869da9452af5970f1266389b22c936196e65826cd249b0cb7368ff2dcc7126cb09130ccb7f8a963d34f61537faf4cb0ad9ac9b46ae52e2b68b2765b116a70a1d4eb62dcc310ab91fe6da59ac5c98e9b11612eb98b8a322c97a998ecb5294b0ff4694b532b61b696294cba99d566ad)
(br 140
(k 6 10 0xb9196b70b3518b342d6e31c29c9b9eae5e611e7fcf44bd8ef365a943cd362959659af45c98e25eb9538a72f4c31ec22e97a95727fa6e8608ba9a94c7085528a54bae4ff658ff06d7f9d566ad)
(k 7 11 0xa51febd15a52ae431d5a2528f286ff5e93b3cc569e7030a53fe07435ca6c0ad4894a8f5b861214245e687a341854aad5ca9c43cff10f25eceb9036bccc2c7528a50975cbcd7a126ff2e463a955acb10b4796e1fe47a2ca326656e1e8511a9127a51cea4cd03639b54a27c42c3d7a266ff0851b5fe639d55ab3)))
(br 83
(br 86
(k 6 11 0x2a4bab929681a16b7102cb05d5b9966d19697116488ab23e89a2cc223d1b429138188f40c2668faacfe6123ea5a06912158623e9e902856582ea3c972f643c5ba7a1572a5)
(br 82
(br 158
(k 7 9 0x204731d2b310f5c90b1c56e7f25c21ec34799623b1b27c44d1f43d568b5b9841c5e646d1e23d6605955a2d6e659b43a4cb8ba3e8d91b2ccb9a38c32e5e62627cadc8db0c32d0254d1eb311b56c9e77a2e59ae61e85)
(k 6 9 0x23cb732c8e9252e5e74b25c536360ea79d35728521e21e8f7499629eab46d6e23c855cc2c2dcda4f91b2cca29568dadeb74889dd745998642d435b9972d878b32e4e90e622cc2b732e3b1f))
(k 7 10 0x236c32cc3e63620725478852669721687cc497a1e99bbde62ce81cc4f923a6ba1e4889dc3d0a42d52b35bae423e87a3c4790f8f9af1b1aee924a9e85d999291122ecce6af3618910814890b2adaf312268dbe56e95)))
(br 133
(br 89
(k 6 8 0x47ccb08f5282dca587a3d7b253a45b9d22a66d0daa6adc4795242b2c9ea3ae95288f40c479b4a910f47a155a75)
(br 82
(k 6 11 0xb931c63adc29b49495164f9255e97246c1d64e39c958e8f0b75c8b72b58f130ad2dc43d7a8f11e45e1eb94284988947ae55227c8723c4793e8fa4d8ecb)
(k 7 10 0xe66b895235562548fab51eb70a92b63ec70a9468b724d0ab908d5c89f28c8f3cd7a28ed713e3990b1f5b84faf442ab5962e4ad15a234ad5cb5c0feb956b2d2731057817c4fa6aadae955b8af28d252154d16e65cb42dd528d5c89296e79996ab236799965ba7d7a89)))
(br 73
(k 7 12 0x35c15f1b40df2952b435d1a206d732d5b3124a798b9658adaa44cde6b94695aef055b5d6e23c5f3bc5b8c78ea555235c35e228d96e8d5c8cb23ac3092a8c638a931eb6cb8eae54a23d1b143a4adc55a9629a4b6b661214adaa4f60b2855294356d2eb9042ca66222c37a154a0fa3aaad290b2b94bb2d5b1f)
(k 7 11 0x2add251b0c27cd79ea5a3fcb91276baae9ab7152598a921e8f5c81e556b929a59aa56e8d0445dea9a3ca38788f2228dc3d860852464a8f28c4fb2d66242a6a2c7f956b31fe8da7d6ea51565993e2a6ab8784fa16361aeab2369f2c24289f2ae4ab35b892d252123733079a195913652d7e4a50d1b42c3d96bd))))))
(br 84
(br 98
(br 150
(br 82
(k 6 11 0x12b11e38c1c18ea4a3d0713647c7c63bbe9a38bcc41833a1e79aad1b1e6c73ea6421a832368691f5b95a0e1e6ab31dde27e2711)
(k 7 11 0x6d15a8eabc9f21c8891d7489b21de656b0c53430e3e779ede644c37b0c30cee938384993eaf44c45b0c266ab3e893a3cda878883da7c4d93141d5e28683c3483c6d8693569a48993130de620c8918e6d05b43d56639f5d2b10b34d87720e8da4d8623d1b0f659b1c34a6cc3568970b3639bc89c44fa99))
(br 144
(k 6 9 0x1664ad1f529f51d1deff25623cc33fe3f1b23e2db279592b86c4448a1a46c53c35860f655d1ca583ed2d57017f8a3aac49893559de3b07)
(k 7 10 0x46c8d847a95d30f11b4fa0249d1b79d3479a0e8dc7443e0e30c75174a579c342cd364f92746d260918d9ed86ad14a1ff1b83847e623be4f4d798a531c87c6dd224e49e3693569b421f0b529194ad1da692b4745d2870f8389da3b1b0da77c9c2ac77a2c9b6194a5d79877a27271670f14af341c20eff294fa14f072ec6d3247d191322eb1c2ad4a2963b0f27617e4e21e4f96e2641ca58ec6dd35d)))
(br 86
(br 73
(k 7 11 0x12786a365f3fc46c8f9592946e0eaf10d9891b7fb2c7794546e3e3bc8dc7c4d88dc7cbe419034ad1b53c367e28697ca52b47c86a9e621595163e3fe531b83b0c25d964a60623f3d0c32be0f298d8ef101a6c7c8691b11acb8fa5c7ba161863f3114329f1f8085f0bb1b32d0b94c1e5ab9)
(k 6 8 0x65a5c2de8ab30b715f0715e4dace8b0f42c5b86390d2e65a9b618eaf7089c1d6e4c50712241d1a4dc345461a21b514a60f1b6185b11b83b0c2345d0b74583add72a7))
(br 82
(br 88
(k 7 12 0x11121ee932c3a5663ce5689a0e65d1c839664d89365c7c49c9b95a3e83857cac9ec3c2fa7e262dc3ea7d971b20e1139ea0d6e4850f2429f65bfc778875988527c9365b1c859361d25f2b70f59885caca8c3e2625aa2cac4bd6e8d9d30f0b795bdcaea5a90c2d0625e8fcacf315174c3c4592d428fa1c47d1d49da4f0b41a7d970d)
(br 123
(k 6 10 0x8337bce1a9b11eb712b3092b44536c705bcad0644486bcd36b90ffa68b93fe5e8891107b7fadceab321a7f91f4451921f2d037c7d13215c89ea6261222a89d58ecb)
(k 7 10 0x26c4da2227c8f8d9511d596c710d79a3a1c4854767a46d213aae47991b878cb26c7989b2ae1e8f5c92120f0f1224461e8f5995d4351b21a2cebb0f1312e8b351cb432d564ac856e891e65c88f11f1d2e423d8f276588341c909d283acc4fa3a8789f93b2cea4ad0744d1b15e8392b41a270d23679a0eb912195921839d2b32361d35d87855d364221eb921eab96b2d130b)))
(br 70
(br 92
(k 7 11 0x10116ef343c4fd315b92d83a4c1bd6e79a9c16f2d9885b9d43fd1ba3a5679a26424b447d6e799963cccb34c86034d02fa0e9316683a9e522cc96c1e02851453dd6623e96ccc8fc843dd1faea5b0f4492725680cb43ce3e80d140be754fe3e83c852643d1b1139596d4f11)
(br 97
(k 7 12 0x267073dc749de3b92b3a405f5bcce57314188b043e8a835b9ff1b0eeab83ac4748a6a36b7237073a4ee23695a14e941a4c79a024048f9def3a685f256b723655c3e224cd1f74a2447e365345b1d243d1f8d8b7958ee1aa7)
(k 7 10 0x41adc74acc4986546d0d21a43acd4f1d0de2232919651c3432d6253d14539962ae0e74c3d6643d1b088a1eb358d1446c59c354e915b88881be5eb33eac58f1323617e3e7791323b1f41c5363e89a0f015b843d6e88bdc83a1eb123aa8a8a4869a88a0f015988da429321eb10b387a43010b380bdd96ff)))
(br 88
(k 6 8 0xaf0e924ce23a4dec31316594728b1b126c77488fb1d1b106af5b91b2dd0732dfe6d0de32dfe5b8b72f8ab3fe0e7d)
(br 73
(k 6 11 0x83abcc310ab91861e73f2561d4f38f8ff80d35723ce62202b93fd1b1015ccb60e5d2627f8b75788fcac8fc05866d0b9075adb1e3e1e71f9f885c844c9d32d988c31212eae60f1d)
(k 7 11 0xb729a25d2716f1f7984397487a66c30fa8eade0e20eab0e941d22574fa5cade1611f7f972b77b9d420e8f975720bb073dc0b94b5e6772ec7d8602fa463f1b15eab23eff11341c33c7cbab95ba2423d6e2647112b799d27313d0bb1f39c6d86a7)))))))
(br 144
(br 54
(br 94
(k 7 12 0x3ccb732c799971f11265c1d0114a26c32cf380aad125d11f5191f5b8b732d6652848a260e710af4494a12301314b109b24e914793165898a6cc37996e895593b162d78d826d1ec53dcb108932e77017fc946b8af11ea51ae94ade162cca53fdee35c6591f51dae6f11b41d256bbfd6212f2914b83bfe0299)
(br 98
(k 6 8 0x12946cab6181cd26af12a52aadae2bcb3266a5aadff0708d9e58622493579661593ca343a9ae89559251254a8f)
(br 82
(k 6 10 0xf320e79aac619971b1ae2768f11ec30b2b707fa589d9d4e64ba654f1f10732c75598611af1b4356f0b132434ff2656e5150d3fc7559bdc658b732e32b1)
(k 7 11 0x3fd0111155a9c404a7489014d9017facc29d221131f29d86b719643662132732668faad86126b7262cb21e80a65feb11fe1322532b1598fc6d1ea70d720eff4cac441cb19994e29c3b8be4ba2483a36ff8faad8629c8f91ec32562c60eaf017d124cc7d5642c30c7e364ad0794b5c35d620c2d78fbfd6e95))))
(br 72
(br 94
(br 131
(k 6 8 0x112ab156b916623d561561ea2616628ab0c2b907155bfe034b15617c8d9ff25628ff1732b29e7f88992aae0297)
(k 7 13 0x9b7b8f32de034316f2b202d710151893a77617993514655973593fe4a4c96f1f12546d8a3dc1c51ec595823c9f8d89f79c2dae23c47b1449d6e898fa9424ef7a1880bccb7958b7125518990d6b97996e970b9225e7278f83d956b731479c05af3f25a5b8b92ade635c44a3e2ac9f6bbce1662cc449cba3dc7fb165e4042e96e893164ab3))
(br 98
(k 5 7 0xb312586a32a511e579664654b0712e46cc75288ea3cc718ea525e83bfd6699)
(br 82
(k 7 11 0x1071e6ab1871b03f8ef47a241cde64c91ea76188dcb493c34558ab3092d434e6a75b855a1b4b49c4ece6a759c7c20caca3cd71d4aca9c47d2b35e5a86a256e21a890ea43513250e70759c2c4b50d112830e6a75b846a1b27086c9d1e7fc0d66f7)
(k 7 11 0x14ec304bc04a783adc3dc399570129e8e42d0129d6e405feb309b3d89329c53a64b74b875404ff14753cbc21f0353add662cc93085a025f5596653d4f4b07b24aab80a5e0eb91560aea3a7583c046b91e83c2d7228c7b25c12eab8088f2ad4f076190720e41d727d11f35cf629e0e14e6ba3f5d0d7a5a072d449756e95))))
(br 94
(k 7 9 0x11f0b78fb5c27d1232cd7929333123e6b9961fe62a0ccb4c92b23e5cbccd792a5c7b8f7132b13165e2c458bfd9621eff0ab1e962b935e4ab318a18b1d3cc588992ae3e85b5e961e66ba4a4cac46bb152f07)
(br 98
(k 6 8 0x2bc25d1a44aac46acc6196657856586297017fa355658c1c30cd746d4e1fe3fdae971017f87fa5daf0755883c744765e83bfd6699)
(k 7 11 0x53b0c61adc809feb328a3ce6251447e22ab31d8620f017fac42ac88a6d1285888889659e69b7b83aa3cb73cd4e2cc4d9569714e4b94349566b71664bb2c52d4e4bc1c599e665853e96a725e0e698090f09788926f326224e0e59b2c40d4e1ad2eb758ae4172558995bc1e02202b721e47cf77983fd574d1fe55c1e02c310192ae51a2562e60f0b13f798b983c063a95)))))
(br 150
(br 72
(br 98
(br 116
(k 6 9 0x7b18e4ca6c9306f47b0c4ca5c264e64788740a9c9493141d2631d3e27d02af08d258adc9c7321e89c0d02b3)
(k 7 12 0x2f4a0885a3e69ac91f42e92a517a2246bd254b1b07115f1b23eb22ccaf94c1c4488911e61d254a216a5186529c54ef3083c351b31c8f08f1e9ae9617cb393847a3663d2c4798f03a4859c9c86a270310746cbe9d8595ea5e52ad063c0d0718e8da5d5a23697538959df27045c7d1f5312e39c6cc75292f15349d1e63a956699))
(br 128
(k 7 10 0x2dc29e0e2aca72cd6eb90f30891755707619075c89741cb91568921e95a4ef95ba5447cd744cf62cd562dcf927e7c966b99286ba6449d56893e5e6217291662bcfeb90fe293130d62fd3cc2585254baae0ebd15641cb3a5883c75134b88ea26974c8899e65ba5cb316e4292f079486129a970bab490b94c1d72ad)
(br 123
(k 6 9 0x15b0d1e71f93af4435127c844a3e4eb709a11f254485b94a8993acc15aa786863a52ad2b6f38fb0c8f8bd9290b1672b5b894a5d5ab9)
(br 133
(k 7 12 0x2cc52966838b320c4d14a54d66a798a642b57a5986bc0c5e9cd3349098b5d1f15a613d96628e9fcc4731025e9860eb911f4cd3f83ca441d2b5b88f24e819740fe39cad564951f41d2b4792b86d64185af4907343d499294983acd4a56d3b4c46bc6c6b8d755bcc44d5628ea5b5d3157c1c434aba082acb32ed05720c295a490794add7a89)
(br 83
(k 7 12 0x10f4748ec6c8d87f559d3130f923ce98d8f326452a3cad3a556c3047a154ab302dcc55ab90a5448ab4c84095a46aadd215a46cadc1eb3511561cd4a890a5a8a642ad1b1a52a1b55ae961844a956620e4bab5731f05b2ad6e46cb741d7241c474dee911f41cd744cbab74a897226a790a4bc1d5b29)
(k 6 9 0x55adc47855d256e24e8f59a944d8b755907156b7b1849e3647a7c93aace21ecab4bc5cc1c5c9572559af42b58629274ab56e09725731b2ab57241c30cb98f91f778c31aeab0bb1b83ab65293))))))
(br 92
(br 128
(k 7 13 0x23e89a76b124c879ec7c9662ce8e1371f42d2725112535354b84dc3df2146b159b2c256893e4b38793356c4b9662669b2b8f8970f74d2ce262cc89d3616b721e6ba4e25cb389c44ad91fa5853858adca724cbe39c7e5614649c7d9652ccba78af28c7f24d4b42dae07f4b95f6714e59c3c87a662ce56a7ade2707)
(br 86
(k 7 11 0xa54f465cc44691f18438871164612dcf54aa712541c1fd26cb98c2c09365a049e8c2a598bdc8f8bd1852e24c6183ca449832d0b2fa4c85a8e0e11f3791f32cd7499246bc441bc9230cc54a4a51f23ed705f4c63e93a2647dae4c529a79ad2eb1)
(br 107
(k 7 12 0x1ad324d17443d4a3996461146928f92244d124615ba360413fa1f2b46c37926221270725f1ba3ac44b9462949928d6e538b325c4b946a509218c7ab758824d2d2b49895adc95c1e631f16229e3643c4908955d4b695356e1fe0e21eb70b73fc1e630b)
(br 135
(k 7 10 0x9911e4d966a5146528b34cadc8f9662cc44cc5970b14a5993144840a6c95a62a530bdc4c48dcf425ef99ea528db493130a9c44853caccb8385bcaccb263077c841a8c7ca62a75287ce0413ba19bd9697a0e92da566b1)
(k 7 9 0x14f1b0cb98c2c8da1707025ccd6e41ca54c5260fea515e5ba241fd9683cc61629e5663ecb0922cc9a1251230addee4f46107f9e8c2595390717d4f2bc5bc7cb30925c5f242ccb0c2b7988c74cc4988a0d632b)))))
(br 82
(br 124
(k 6 9 0x8123e7b0f46c32e1e43de70d0f321ecb9590f8387d41e36928cb19695bce1ab1065cac9793b65c3c32e1e95bce1af7)
(k 7 10 0x11f42c61bdc47cc7435e683a4b512366388324cf7236a79e841bdc2ce1e799aea7a8a6447c93aaf0b959ae47cf71970b878cb21659c9485da6a62269f2270f24f2b13d58a168fb5c61a27118d8f341d1112b35d6f571e66b8b341a8c2dcfe2dcb35191f3de1f59113236d78f8f385da61a89))
(br 86
(k 6 9 0x47d0b11f61bdc7b926899661df3f2cd07579863dcc72cc83966af30cd32920e25269538988a2c351b83b0d62e9)
(k 7 11 0x53acc6badc478964a4113598fc6de646dae2370f202c75784490f23ef34cb0c41e1641d1342e02af236d75ba544c859c3c9f748c73e929226c7578f93a4106e963ccd1f083a54d607d5ba650653c3c29d0774853cad072531f5bbcd862cd074acf93a45b9d30d1d31b6bac4948f94a479b0dee44c5ba0eaf35e0235cb323646dae9f08f46d3e9b10785abd122646596683ca4839ae30cd737be562bd)))))
(br 128
(k 5 6 0x2e5072dc214f35c91f10b0f167275ba345b885172977b89710255ace4ead)
(k 7 10 0x16ead15a3aae423e83c6d721df272566b9df0356ca4528b91325c9d31f4a50a1271f0e621486a5d8751127298d84c96e8d2b606a70a55991f5e853a944351f46ae449e32958a58faf5e629a5ec6495c342e5661734d53c7d6e29223e4d29d3226c5b8bf2b5ccc41ec972cc11e9b93d468612f2b0b94bc7c95c9de719095967438c859d0cf38fca55af7))))))))
(br 134
(br 98
(br 121
(br 107
(k 6 10 0xa716a549364789c9ac4f53cbc648c95384797b59559e427d5229c9b27d6ab109d5396a3c963031565394a46d4b0c94896b5b97894a341b552c91221c552a5438892946d11ab50acc8d3e49a15632d)
(br 97
(k 6 10 0x7b91ead2728793943e0e7ca9c81a1e565451561fd4a0d6a553ce65e3243e54f0f4381fd4a9b13952a9dee9d2b643d0e2b4a514aa77ba44588adcfd2f43d0e29c444de87a6deea9)
(k 7 11 0x272a74bc3e539539528701f30f46a9cbd428f748897b24b1162f7548878a78183f9ee7211badce56b3d152a287b15b5abe6732f8ea6c2728f2624c46b9ca9dee43c10f53cf52f46ce5192323dc4392d325eea79cced3a07ba7e6e9b10f439317ba3c589317ba0d52a5)))
(br 131
(k 6 10 0xb58ea8aaf35c2b7398ec0c8725a30e072f087b0cd721e61885a4daf394281c5af575150f548a124cff35d6ab10d7588a98e92b4dca1c74d79482a63a6ba3f4b2829fc2dff21)
(br 86
(br 123
(k 7 11 0xf69f2cc2a6222b3391e42cc79acad51a589594e57a9b07b0eeb325eb2276972ce7206b44e7297102899feb35ea449c95215311324da44c8ca7254a6cf6c3053d0d4d8c8a71135ea2e23ca79ddc422c6b53d6672a5)
(k 7 11 0x5a9228d15ec92c4153458893548e1e4a45992ec90d3119683c95e48a5c8fa1e2f55e48ace731309b2acb11ae8a26cab5a894ab72f15294c4cab1566b87bfc4e57a4c5396491d13b1923b291e67a0bd4d98652ce44e495a44d729978a696b13b5156e3a4be233925a2d6622bd0f9c888d154d80b242d63a2a66207b25cde7fa3523298986ba156303))
(br 71
(k 7 12 0x1a4c908d59992879e42d59287bfc0ab52d0e35c056af908d2ac9caf4f3030ff5e8ff5290b40593210a2a1d3a5487c8f980a1d6a9685393a5a9ae060eaaf152a530c52b5c85a3a649aeff90c44528939d622446561e4a98e911242a512152af5ae2bc4d8c92f55e61a741d4c93c83cb255eb5545f31b1fe2024fad42769f5abfdf21f2ff5e84ea249dce4f952893a7ca509f3256a54bfe22f7)
(br 136
(k 7 10 0x21d4ac915e3fd3e23303226f98e8af3e602121121a6c0e26af64a74206b37f95e10eab13aaf10e9f8983260644e026b3dd362069b6bad44fe1613790a6d138181a65b13808973fc4f88764cc490b0deea920244d3e6b84c536f7404d79683e536f7089937277c8b154c042c5527cb5e8a0af21d671335c579ae4688d1758635caf58c0c27eb616aaf8dbe44c4811d463a353661bde7285)
(k 6 9 0x5d24e9b390afa6b5c5655ebd0c3588a716f57e6aacabc3f94e9f8984993eb52f44f97a49abc9cb0eb6f9))))))
(br 90
(br 123
(br 54
(br 82
(k 7 10 0x5353b3e43aadc0ea8f5c94d549f2cb127339666596e1d51ee908ba76cb1f284cbd0a08797a2f5992884a14a974c3c5988726249e1249e434d65845acca711649d0ecb1fe1d64e8f8890307547c9dd2c914e1ad4f479113e53625af90a9958852a63f51153219d9171629ecbe12f3)
(k 7 10 0xf932424d934d1466493b5356f1316643c35bccc9538f924ec965888c0474c3c2a54665b26268715a5b91e15ac9598275934d1266921d96ff02a51f115981adf2f35388f06b7995aa727693a8d92b921249d3188893cacf37c837a8ce93cc7fa623a64e404933fd0af913fae97256447c0cb908f93be68a79c451a32cf34c5629b))
(br 43
(k 7 12 0x146770b93fd129893b4adf240d0b4ed4a8f21243cad326622e4ff7c845ced2b10e47b254acb1964788f5c9038488712b42d9252a3e4e32464a3c21ca964b2c23d92ad7facc0de7f985f256535748f3888f95e90f1d54a3e4a52070920295c9cd61668d5684ed1aad0f92c42162ea5a1c3c2c4f965cae629b)
(br 175
(br 89
(k 6 10 0x2b50f1f2810ad938e92b627350a732d7256c44514f66587556bfcbd1d2226cb3a61ea514a48916234a3244ee2e54e294a33a4a5b2d0ec91f24d94e1d242c2e4e2b452cf685937112ba56ba6269f)
(br 82
(k 6 9 0x1ece92dc84a4e899ac899d23a61e40c9da7de69b0f33588b5b8849d29f43c4d86945bcc2de1e425e66b42a9c17d363cc7b5b90e1ac870be1ae1e8510e498c94593d4ecb)
(k 7 10 0x14e4d8a74f926ad2dc2528d24d5a2c61e24d92cb1fe24c49bfd963243e922b70ee274fa9f89898c44849117f90f98a3484af5367b1fe5c8b789879ae54e1d30f3cd36890777490f5186b5b85cd745ca26855385c992a329d964c5254d5111254c596ff49c79a1e7f97a4fa1536f9)))
(br 32
(k 7 11 0x2b4b71928f1622b6229b0a9469622c592cb051c4cd6444e91115cbcd36136f31170f10ec965a9407774a7cb728e264ad1e11e4993c43926479845190f52a159628c3aa3c3a94620325535964ac4fc4dd27998443c754044ad72f335a1536f90c93b843d4a64ba50e3e4c913e47a34a52f4325d23262287308b93a53a32484b2c89865a1c8f1f29f93c44a8a124fa226489f52ba4eab3)
(k 7 10 0x23d0915a9b19313102136692a4b9468cb5887d64cc4206521a54b26e2243c8115aff1961ad5a1a5d3354451a4257a11e4f9f4b914b889d265a1d92b30b329d2b1471325e7fb2d0e1d43488d9898434a15361d495a14811e665a3572f9)))))
(br 128
(br 124
(k 6 10 0x5195f231135b8a32c229c7f5150a9cc4d970f049a7c4fa1d3644415693888d74b479135b8ad8af35acc21e8d2c4649626fad8bd234d69b0af35c4d4727)
(br 89
(k 7 11 0xc911a649e42971d4697a1d4a756d928711d46884a969b6488d324d61094e53e751399aa5235a3435b2626ad06bca44264b1d4688988157ce5095e80f2d7469132564a8c7f848a9c8f27287409272a4438d6b91225cca42a64f1d469095e8a928c44d0943a9d92cb15f898752acad8559d6168713a23f453ac4c46a8c32ca3469ae4e0b9428f6479d4ab07b5c9ae579ad1311d2bcf624e7547a1e0711)
(br 145
(k 7 11 0x8496c479ec579ac5c91d4d6123a9094a51d4692742489cb592ad24e87921163091e8c92431dab8b116290bfd092131db0b2c47a424863a1370327f216b89b11da7a3c4d9ae53a7e12f319223b030af35c241ae1217a8f81d650e1932d17a32697095182be07592970958c944fdae5751d93857c4c9fb5e5b11)
(k 7 11 0xaf0c92f6b2871622bd0264a8c7fa2657dae44d5eb71036b8aca6e12f315f89857c4e062dca5a3ca32be4f110d7798af15635b5d6e35c648d740abd4623a3c91d7983ca3b0388887b25469b12121d728eb2c5ba2240de6d73d83a992ad1218eb2c47536325aef304db5e062b455945564ab43b2ca393c44db3f))))
(br 133
(br 129
(k 7 10 0x4894f5793148c98c45721733d24a5cc849395ee9528bd1e63fceb111e68714ae99ba3c3cd0e4fd4f5c874cfc8e9d279d3d4a23d5ea711d484ea24e7f9d4c98895a294af74acc294ea29512588ad3a566234a51e61d2a547d3d4e2dc489ec2257a52a3d5ed7)
(k 7 11 0x11b0a732e4214e4fd961973f83c863a11f215c8a723c9f10e2ac52a9c9f58cb45b8f68384fd7c9dc7d4b216bbcc1b48956cab09f88a1d1e23cad598aca1cb16591f324d71666b8d747c441d4b12262614a549d4b1225aeb708f5c8a94fd3938c1c49d3f8e88d2f4a54888f64b2e42ff))
(br 143
(k 7 10 0xb12b62535b5182fd6d56d7111448cb588892462ae0e32596b1848c914b3dc4489adc48992cb1970790bfc274c9a2a36192b128e725364228e3a29c51cec53956276a5272c951c3c236224989b29d9224ca714f3b52c857208964a8c29e6a29d92e92465293f35ac43686b1d26d528538db5944c6c2256e156898889b29d92222ac984a952c85aef3)
(br 148
(br 88
(k 6 9 0x6d1ae2dd5f03196ff0b76b89b20689798cb7fa0e6904db2d0787a073113635d6e246811ac44b5c91a6de648c21c9b3a9021e68742be5962bc79a2c81aaca9b2e0f09)
(br 83
(k 7 10 0x21e24d0a6596e8985bc3d4674be416383cbe42276b98794b1f2918cb83a1c4da8c4e65e50e0e91a966b84bcc579ae2de262ac83a148f24683bcd0e23c579ae89a5ead3cc8ea13073585b993130916493f46b5dd303)
(k 7 10 0x4791d2e54674be42428f28c875c8c909b64cb5aef310732e4223c64a4ecb43bfc23d5e2bc8f6b97235c88a6c91a0e26eb68f4386ba341ae7b578899ed36c9748488e93ceb2d715a324913dc4c64c74479113d8ad64ae4d70309591d55a1c7fa06af1fe79a0695ae51e23cf30ad8191d425e66b3a53605f90c74ff0a3adc242ae4251ae60e20f1d49c91a0e10ef397c240f9a5c753943bfd9693)))
(br 83
(k 7 10 0x1094743690f5ca3b2313b35e4208535c5d1b84864c8490ba4ac91ba6c24da29a52c9f0910e35ce63aa50f312344d727513f46b5e2216f311e70958855adce91625b9d2889d42bc8f8888b5b835c8d1b74b5c74a12f3528af35d11212a51722b7392b70952bcc235ae52adc91a7284ab63b03)
(k 6 9 0x43d36e92dc5bb5c5b931123459564c5234dc3c0f3314db2596ff097b2e1228cab14655a243fa6c519562ad124dd6daef3)))))))
(br 82
(br 123
(br 54
(br 121
(k 7 10 0x11f8892b7c92b8c9193252345085ab5118c99232cb730df32d25a32c37a6c8f98aa4539961533b5b888a34c95c93747d8721063cbc4ed8f374790f59cad9ac8b5393722eb94d89dc3c2e6ca214979e88b10a8758cbd9709)
(br 86
(k 6 8 0x49e2f19065c64c98b91788cb46388f25e8b64893cf48c9932f11f49d933ba692f12f8c92f49d934d3a893d0d2f28697b2c32d2ec914b9786f93d362f09)
(br 100
(k 6 11 0x4ec3d90b4795242e431113b21e4227612f3d5165f093891311e58d14a9486221234522e4f53b25e3e23e4e2a49722e5f0923e47d2f58c869acb1964889db0e42e9)
(k 7 13 0x4bd2745c8ba6c15290cbe4e7fa2ecb16f031fe4454d93c2c969521632584cec14ee961849e325361254b2ce9598755ba444b496be4a6c857248493c64f904792f414e84bd3642b91514869aa9658485625c9533b11912eb9908419d5534d5b82a676b727e9791eb374cac479660eb2f0e33b5b92f4ec9d93b549c43aa2e1c67685658a0ae497c264a276b722ea0acdd30f))))
(br 65
(br 84
(k 6 9 0x4bc97ac498a2642e4251c44ae91e4bd86e909b4ad7261bcc9d93b242753ce1624481c850f4bcababb4d29ef395adc43d215893b10f9dcad27ad91727e7fd34f38c895d35171d4f30b758cee5ecb)
(br 78
(k 6 9 0x28c2f9fecb051c2d3e42c3ac9d1eb31174da164ed0b4792d10b37c9c9dce546445190858ccac4ed93390c99dc85e613c429e68f2429765ae43d95b4ede6c3)
(br 72
(k 5 8 0x81a9c899d890a5b3b27e2269f2b79adc799279db0c49d0343a2eb3)
(br 66
(k 7 12 0x4bd624497232df33b11189a563e4b965c5c3e4895b93b5887cc3d86f30ff44e2227665d0572226b312f7fa76b70b79d9e63aae4b62dc4ae82509d4889177ccf44f8a124ac68a44d3b0929db0c42d2b3a92b42e2eb93f8ff2a679d6d2b0cb8bcee1e26d2722f131121bd633b51ce422eb94d9531ecb90fe97b0cf3ad8a721f130fe87b0c93a2e46a5ab99d92f45c9da5e8bd14a30b345e869dc3d9709)
(k 5 6 0x26c9a8979792f79d6c3ab2c6492e518f32dcb91e651b24ff3b)))))
(br 175
(br 101
(k 7 11 0x10f31c639a44b88763cbcad89797cb428d2e3243aab5165512d2844bbce1228c7fb1c3a963459c8a1a77392dc9c88b45e1222e76a787a14485728782d8b132d147fa76c712e31e76f30a79dc3e722429729d929d10f4588d28c9b24d8e4baa422cbe5b89cacd0e1ec6717c5e9ad2e91)
(br 83
(k 6 9 0xfe45bccad2dc0d6c379a74911132fa5e27d2f2d92d1e7093f91727c2f8d6ad25a3f92d35bce8a4882b4d7434bcb711635ab6f323e2b4b796cee1e85)
(k 7 11 0x4f92ead0f6b705e972972de9630ca32dc79a5eb6146c91463252ead10ab7899ac748a1c5d03152c73388719c7f3a61e4f8b917a1258e5cce42857a8bc255a0fe4b4bf394842164a9bc242f91f4dc9b944fec32e5e69b1127c95a3e61e43c988ad7fb1c588a13ad16720f69f4e87543c51b255244cad24227e4ee92dd22b3)))
(br 43
(k 7 11 0x15a8b1ec3dadc8785ccac2154624451922bd4bd6e3e6b11723f3b3a61e22e611195e92b11b175c98e8556a6c5693a1d451b25524bd1f16eff48acc93859bfcf64d8b38193785843cc474c9e5649454922b715ab99da3c22c973a85192f4308b8788b56cecc205b28e12ad09b8b8719dc3d0a1d447c3c47d2e47b253a4ac26c8f1175b9dc3cc91164b9d552cb)
(k 6 11 0x2b4f93a443e266b10f6197a444f35ca6c889d2b31354ee1ecb0d62a23aba5664b4464f925d27359273ad15969113659945658f3908c9888b374a742e5e62770f32498bcd96a9)))))
(br 133
(br 144
(k 7 11 0x1d4ab08927672d71ae2cc8f35e222e4a94c5391721665538cfe0e24422c836baa56e24455aa45e90e9d9569d65bfc2dc4ed4d938c7afa3e562e464ba69e3a44588354922b76bc0c4aebe41ccb9f8afcac2e60e65cfe3a4fcafa7ecb2ba548a936c7e761529f13f5f0a79dc7daef3)
(k 7 11 0x79c6c35e364dde635dd30319611e6bbce363cd1b3a606a90c758813a7f245aef38d9590d73f98e9d0c7ac8852cc9bb1e2279a1c31d0ab1166939ae57ba6073905c89d63d646bc450e2373b0fed7588519635f0b1419973f14616e4fd65624794e65cec2dcc99e89f58b5de72d))
(br 143
(br 121
(k 7 10 0x2be9d1ae5caa43a6a29ccec4b922548a32c4e9afd149d8b9324b13a4a9a29b427739518a94e5623251d74c3c3688db0e5e224564fe5b992d7519192324e9535958cb43992e5488f23464a5cda14f07152649b45495f41d3a2e41ad224ba9cdb59618539729726e5caa42e52e6d6b8a9192411921cce913d4e14e7314e8b1fc97589b67721)
(k 6 11 0xb7236c32ac5158687a135b0854848da4586a71395886d18f1d23a64a8a9c8cb9e91d326966b06d41ccb64ac6122be36c444e89da6b2c9cc1c5b997131925b89d65cee42ff))
(br 83
(br 129
(k 6 9 0x21eb72e4a7a1e57ba42e559466767994d3ccaf9ca14282755c8c32e6220acc3cd6b979887cecd774a74568ad9794d4bcac88f26ec3a69b5e64be3b09)
(k 7 10 0x6b8ea9da2632e2e8509db2c8bce50b0f09d93b42c3d970921e3fa3a12e830b73fd6425eb71d2a92d42441d141ad1b425067f0b11ae5a1f27141c3d0a0f935a364e61e90b0c9089b2b66b87ae53a43c2dcc37c9932d0b94284f4b89793c8b878c94de3625cab12ecb46d4b8bc24af8e987c84daf3))
(br 121
(k 7 11 0x12d32c1fd5b1ae5a3e50943d9653cc3236d71127c8932d0fe65c2506850fe1fc5f1215c9adae4ed962333b35c4b93f1b40c95a3646d039d9ae7f43d2141a7446e228caa21066b996f9968c935d0f1927f90881a367f0fe9b08797b2e126d)
(k 7 11 0x4da569d9970f12f87917419176b91713e87ced972d0465670f7486bc5c6ba7327097a6c839dc3d469d09b8b90f3265e5b89dc3c27d0b1765c244255a1b46baa56e4e44e9234ed530f24e9786d21e859dc241b50e9dc8596ff1664190f15f53484ced0a54a0d6e25656e1eb327683749194e509568ad106e908541addaf03))))))
(br 78
(br 162
(br 123
(k 7 12 0xb913649d96b106f5c9865192765b24618c36483ce32c35e9ec0de32cea3dc4d92588cb5e853bcd861e6b108579af423ccb09b32e3ef346c44c95ca5c3fe2209b3ac440f3019292f32c8f3aae51a14617d5a9b09b56996ff05f20c659d622b95889109165bfcb95eacc3a4a38993621e4fc4c47bfd6644cff5e82154ef310f4d94ea361849a228f192a324a97849a14499928f95bcd72f9)
(br 128
(k 7 11 0x65ae465a0432ca95989ab2d728d0b215a5787559c9cf20cb939d5520cb9387b8187b89a3573110b96588fae45cab46ba3ef34b8569463fd96792a48f9461dd96b959ac449d4621d96054c7e9b2143c79a23033d9133cc93a428f1431ecaa0b144d37273aab445c7b24a8d21d72cb4bb2449c57c4e2249d0f519e6f9)
(k 7 12 0x27f2f48cbd246232c356c74559622e4eb111191d55a48d96ff0b14b888ae646f31394ac74b5c97c3c5c9aef34282e4c342c3d4ef909c80eaad92a5ca764b5c5196220ea32c6325489764b0c2c52e2f5113d836a5d92146bd234b13261e56432c4d9ed1b1112ec990ae5e60b3588d6ad23ccb11e838c965c85ff1f)))
(br 146
(br 92
(k 7 11 0x4e4ad996f32b23fd6289883a3483a4cff0f683b26730313b908324b1acc3c326772179c7c35e42273217f879a1c58a5b2317a58ace070b1622f5462c61e13f7991148d1e872c6064449d97aa32c65a2cc859ff4d90c044692115a97065a0eb20ea777facd6214647acc65a42975e90342cf34b6224adf2f7)
(br 142
(k 4 5 0x81accbd11381ca444e068fa1739)
(br 72
(k 6 10 0x1feb330c0f651ca58620f392066b9ff2959a3424ea3808c37bbe4939fe52d2740459bdeb240e520ff57a3c94cfc7b8d6b32b27fc1e72404519e6f77caf48f91f27ccb28d7a41c83c2d5ec9)
(k 7 9 0x80a6c4d9397fac494af44a57aaf1621ff3994b0c6190142d5ec90c34692320630e73075890f1e57a217231218fa5c28dae6195f0764d6412cff618af30e2211228e52c30d73fe52b346830d47013ddf22b481a0e8087b85abd9255))))
(br 154
(br 150
(k 7 11 0x17a20ea31471f61bcc799962b4cb588b91865ca242e64e6bacc24652649726bc8c93be54616264ab4adc44cb89c042cccb2b5222cc7b166a3166ad32e261f2a32b42a48925c5f3e53625cf953bcd86f7)
(k 7 10 0x566af013e47fa0e0f953b0cb979c3c6b9f31b0f344e1e051a9d86192a35cbce3e858ad23ccb28c599f30f8085995a91166216b3568b365bfc2cc7b569961fd471307997d36898ad4189715a9153b0def39))
(br 66
(br 92
(k 7 12 0x79b0c49cf741d2641e227521e8d8d730e5af90977b9fe7988743e0e0eab32727f123819ee79b1e227ca3479a362027bd04518f720e878787f28c28cf65990f0faad6483bfe723e47bd6483c8e5abd0f341e0641e1e556362367f106c712e20d8e6586f51acc87c1e722228da5c1dd9688acd0720e6bbe65ab1)
(k 7 11 0xbd25288c4c5897aff1233fd7aaf1e643e0e7bb0c30cb3408809fe6bacd1a1e7511aee921ea95897b5915e889f21fe7cacd1a23e4e5ef1108d9ca467f883a36b3293e58641c7bc64acbe435d663e6d641cf9ac9ff395e9541d27ccb430cff838f9a6ce5627d))
(br 58
(k 7 10 0x25287b2cf3129569e61f4b965bdc878f341ce981d445c844d5ec9206b93d8b374864bfc418e938b5d1d206b9838c9246b91865cc7429c2eae592d779c84445ee11ba0ae45ca0e65a1c3cd72b1122e9a88f341cb91ee40cf764cec639291ef1159c9c2ccb93d87b9f497ae55a0c77b962b365a0eff9c859bfcb9091ae6228f10b7fc1c4bd721625cb25aef323a6bba64355)
(k 6 9 0xb385abcc30ff10b74b5d66273111ee48d472961a3420d07618b36b89cab4cb3eac4acaa23fcacb5e4218632dff599caf47b8a3129819ee7b41e723fc85a02af20e7494679b5e42c9))))))
(br 94
(br 66
(br 123
(br 132
(k 6 9 0x9f11335a8c4da24589131e69b32cfe29a9b32d2226ccb0d66590244e6b5b51a5c4d81bd970f519134fbe42dccb9a8ad27c4f96c65a448f91e4fa8c4d996adc3eeab3)
(k 7 10 0x1f4b9172a324444966186a326c917cc3c598b93fd9628d271022eae4ff4dd7c449132e42ba444d9965ca26a34b891091948d244c4c4050f5196eb95984ed465bae479b0df32d0b116339197192564d9414bd962dcd658ae52e4e48c972750cb7fac56632c9b1466b1fe751967fac5f345))
(br 128
(k 7 11 0x26a6bd5c9103fa6cafac96f030af58c3c9da262cc35be64ea30f9519622c47ca8d5e196872c45987cc9cd63fa8d722c5ae2cd234e4b904d5735b59a46a30a335adccb89cb45b99643815f239691a9b1222b4b73fa5c2d922b3358975888facc57a3e6b11f4b9fd4709)
(k 6 9 0x172f341d090915793e51c2c1adae3e484c7e8a2e4618f96b86bc1d732d23635cf335c24fe12396bccff1e68d93123eb33e597094f8c310f5c8af9c8659fc7993f5b84be546b1)))
(br 72
(k 7 11 0x242f31863fd4b558929ad2f07107226894842bd1344cb64a24a5ba0e35de7213ac2c32cf33597284843a5c89ace7214d1ec8428e8228df32d9291316f213ac0425e4a28c553582cc9784dd47c96632d254bd14ea25c1254bae536f309759adc26e72495f24e5275988f06bada771f44c47c952ea30c2598b9166a6c4d254bab4aef7)
(k 7 12 0x1ff1f06792c2c1ac7515566173254bbdc32d3513943cf35091a96c9432cea8f9e56232cad0a7c4eb692a8c5986b484569fd2e51956024944bab44d92ecb04da364aa31132cc5992ecb9aa4a146f92cc2b4ca2cc8f32cea97a29e4a28b72b48fa5ecb3f8cb1139ad6d46515f21d41d52ecb28c3a8691844b9d66aad59955ef09)))
(br 132
(br 88
(k 7 11 0x4d52311651c1c7b916b31ee4b64a328c73aa5c48d0709b64a5cea41cb30ea9792845d234bc044b966f79a9e429b454992e22c9b276a2a5cea26c8b252a6a4c3aa5e4a6d093a69354a4ff22624d96f72f94543c35ccb499461d4aaa334d539b64622647d35a284b44d1f51ae4d74b85191665ca60e4ec65a7c4f9f4adb5d6685)
(br 123
(k 7 10 0x18e611e68110a5b99645c5bc4d1a3a9ec97113286a5c5d1a0a963a1e8d3aacc619962151a142850f39aa4a4dd133da36621fca31d52e1d44da968d59ca44ed4da287b25cb30f6c39a88f11a4591eb312fa2a5ceac9)
(k 7 10 0x75324658971072da142157265a44649b4d6192b951ca411a35d92979e8389926b1861b44695592a3226107469932597c0e52a71239284ba4646a8c3a94b929e63a45c46c4c51846d3627231133a85bc4d1a9714b44c89d6cf22ac8d35ace6a097a183acee9b1f2771d12748cf2155460d63aa5d4d89cd4b491f3f8b323e9751c959301)))
(br 84
(k 7 10 0x61a34c90b34698664cd4215862027b9a56e2dcd70f27bae491a0ec34687920345272a299592a71d230d4630dee1ee51a350a930b94993d1ae5cc2c4d97222327a5c04f225225e6a16711a28af818c911ab387c062647d0b7486922225d927d2e5ee75)
(br 72
(k 7 10 0x1010e90e983a9c83a5b0b166f71729cc066a16630cff83a1448cb341e6a2dc83b0d0b2d94a0429dd23a616166e90b3a8ce5ee24e794b496ae53914681c760241c74a2692c0c2167e4b966f710a6b85791901172f74b85ba26f7598d783cb6528d)
(k 7 13 0xc32e6523dd012cd079a859a23452e4ea06b1d56663bdd0135c74a0e7bb0c9490f25e027bae51a2ccff1fe28e0ed720ec3126838819ef2b46c28dee7fced2eb95892940457894a9c98bdd864a5013dd72812522cdd26b88f9eee920f2961929227013dd728d1d248d3107751c1d861d2f36b8276f7b2a8d0722e3de76975cac65a85)))))))))
(br 98
(br 116
(br 142
(br 131
(k 7 9 0x7314a7f244578a52bc7548ce491a7230cab2be8e94d145590e12424b255e156876085b548972a4af2cc4c894a9d1a8b48cb49c95e294b3458993249ca94af8d8a2aba51ca59ca749cb048894aa955c3c878912cca5236a93a852c3c6194a755585595e9d12629cb364a46522361bc43cfd3a47a9c294beab2be1721)
(k 6 10 0x9687b2952d5493914ec185853a445389b54c8c1568753b0414f394e88f26d5260a961ef30f22ce4e156798793344c23d0e4d847b255e22ea5599570f9c88722611f3987a9582f9))
(br 150
(br 131
(k 6 9 0x46d92ad2c43250f43acca0a52648c948a9c1fe5625d5a87aac2ad6213b4d45d296492b256b111e21c7b4eb2498a1eab88abc29c64abc9494e3251ead4289b957115489915ec94a522c3)
(br 129
(k 7 10 0x4195aa9246910af41923959e630cafb2a9ab11222c55e61a2729094a5c4c8de46a9e262051b15a9d4a536122a76189da2f7d09d9dd940c67b4ed3493ca55ec9087a4b434ac2ae7e3ccab87cc497c4d362ac4492eb116a4291b4a5121ed3ac95785388123d5a8515a79aa58711)
(k 6 9 0x26c5492b938ad29ca961c4429631e86adcc45695253b0e222ccb120417d3e5389f59cdc29cb34c8ad25ca764a7413e4b5891a88b1e26f7)))
(br 146
(br 78
(k 7 10 0x1f29b2cc56481a451a4c88327df21f2a764c4c27df215b28b4d3dc0c16a61aca8af964abc2ae061e70b28a1be560ff599c9e664c0e76091a6993032368bbe4f393851e36f927250c7ba2bdc8792243d1a132a764c0e26a5)
(k 7 10 0x9087c8c981a6c7cabd6a5d1035a95e61887abc8da6d62153a6c8487a06c1529b4598c7243112630f0b348a42193315ac0d3624455b054a0ab90c0d8640c7cc6c295825aaac2cc9f7b87b9f2b54d8b348b1e268d))
(k 7 12 0xb514b0b2266187507554922a5139246268d15e46d8689b26430701f53f3731e260b127cada298f138c8a911f226c74dad622f712741c27c0d29f4db1cab46863a6c7ba369f2acfb135a84694a2acfb1360be4529e62ba9cb04a916653c84af858c310628a9408357aa5622cc4e96683182a716279cdd4b19187298182cca514aaf30e0745888af31d0f081a4f19529031459791f0f57a74206a78cb05f33d))))
(br 124
(br 96
(br 82
(k 7 10 0xab31e275d21e8388dcecab89a34439ee21e591ec8dcecab89a7435d0e27d474cc23d3e23d8ef74691321c23d3e45d06f74ec944660640e1e1df0f4664e40c81a730f6b89f297451574e53f3727287aac43d165593943cd6c789cf44ad0e41e96257514cc4ea36a72acc7978d715663c0d0f9e8ab14e4b8754fc6c4f9570f08750843d1aab35b1e271d)
(k 7 10 0x2562cc8f80ad42ae0f0f05f4753e31c990f69f5989d23a4ec3d4e205110673593b3526b0f55843d32b3222205119e877c9c2f8ff332730f9aaacfb1301ed1b2fc4d3e474972028ea649f5990f203252962cd07979030c24bcce271d55bfc9e88f2763a13a6b4761ed7))
(br 90
(k 7 12 0x2627fc6c4acef939ff1115652cb14c6367fc1c27e3627c05fadc6d3e7d11b4da350b1311746d032364446f27de63dd1b47c9c3246388d8da7d0b134d84989323e5646cbb4d19247a755e23c5750a9b49d030b144d3e2269b23d931b7fc9415739898af09357c6e0e156ff2571140d1b0af81a224ae3683d2c49d0e4ad5e4dcbd1e15701156ef43c97a6de71d)
(br 78
(br 162
(br 76
(k 6 9 0x35c14ef38c9196bcf4598e6619ae7914e8714a0fe6b5584f93d379f48ca4e8798ea559852a1e6f53c4c4454e0f6b37f9864954af7)
(k 7 11 0xab579af2f11a11b0337c4c12d4a4755e6bd2c0938baad036b8a73dd4af316657a022bdae4e497a469c9ae2279859c45ee3bd071924fc4e367b1ae2364f5e6816196606b64c4c87c1c44d3e44d931b57828c957a8515e24abd5085eabca517a9517a52bdce24748eb0c59a3446d5ec90af8eaf4f28f))
(k 7 10 0x2654af31138d8f352cd493a1e439ae15e7f08b2ae5f0f8393331c4bcfe63c0c97c3de609b97a972b41d138dc7495a028387d09f1fe367b89832623139e91335c63abc1755e559925522e8389989a964a18e18f3d3cc0c1e6445570f9ea5eef07fa590f97c1c619564691b3d93d4448d4cc4e3b39))
(k 6 8 0x1134fc6d627d28a638a74d9ae8d11e8da621c4591268abd0f34098e35e2215eef4ae1e44423622734dd2909926d6657b1e273d))))
(br 142
(br 144
(k 7 12 0x8b23d4e3fd668d2f41fe8d389372eaac2f5222d438a451b290932aceea90af4e86126e790eea947b241ad2223d3f515373c91623c85bfd661e55648c6b986933fca8b25529916a3c95223c6b1feb30ff5987f89743d6556794686b9dc3ba9c4793e37accab10b5987355bfd32c1)
(br 137
(k 6 9 0x63a5c8facc6493254c444e956948b56487f2453254c1c88b045592e59a22514a2ca42ae86a5a9f2d8398303)
(k 7 11 0x41e06a8a7479a06b503ca64aea8a8d29c3cad446aad0e81b043cd6a13264956ad4452e5445a993254456615648a345488f31d66559e4558aba495d94ad58216a8f3cc5a9530730479a0e31d821073fa74c7a892525707a29e6061925498f2325c64c1cc10b52a5e616ac9838639a52960a1e5b4b)))
(br 150
(br 137
(br 96
(k 4 6 0x12234ca4990349327d5593f11)
(k 7 11 0x94a6a9709140acc4c98e11635d9c47d227b94c8c5593e11b3506b4eb252e25281252c915e324a93e92231ca9244d33559899324a79232931e474315231c2b53eb30c9a289b2be5263a5d0a0d645956972cd3216a7f1525a94521d3a9f10206bb3b253aaf14d9baacf71129a59c8b888bd3266a2668a222af9b8970c93d835a7622af15f0b1238786b29e9e8b9484695b350ad264fa57c455707))
(k 7 9 0x2a62260a1c4c95ab126a929e621cf326622f7192569290abb4ac60e083d150ab188abc3de3e4452e1df111eead918ab2a45e9924cc84222ab54ac60ec309f858c119294957074a907094a748f83b24949072463eb069a99908f310b94825ceea955c1d62d7))
(br 146
(k 7 11 0x6ba4e9913ac905651a5eaccc193a1c20ec95a982951075aac45e8b511159a3c5ea75366182cd329d2d41a51a1ed32c17fbdc41d1e6096207fa3d23195e80ba9d6b89d9cc977fd353216a8f0af3d8ff83a759321)
(k 7 12 0x1fe6184d9227facc97a2bdc30dee122970fa48acc63c8e27391627b8b31ee2611ab32d40f681325ee9d16289aa68b11139919eef31ae11b451924697a43a744ea2cab898c90f261a34bd09d6483caad1a2457a7b90c1c3dc4fc4e223fcd711359a442b2ff59852e0e93d6412e93d65393ec4d567907bbfd66559a51ac1))))))
(br 94
(br 128
(br 146
(br 132
(br 89
(k 6 14 0xb905aaae8e4ba2427caf41d0f21e6f48c47b2460996ff3aa1ca3081a6cb5948479b64615a65d0d337fbdc146b92ae3e1828d2449e9ee857f9ac518b93fd0ab1)
(br 71
(k 7 10 0x912d448a544b8aea7c43aad8228eab83c8427c5a8da9b919824bbdc175223dc9528d2e3dc9528d8215e9528e0e7f0da2aca3146c11034dad51a092c14a8491365196457946694288390725cd24cd43acc652d20e91ad5226b21607faacd6c12161cc4f25e3f4d06b5595f0790848aacaf2d50e2069b27dee89)
(k 7 11 0x25c65a7ca315e48d96779235c9fe6b192949fe1fe9b32eb6137033fe9a1df3708777aac55996ff6087bae4588ff35b2e4743035ae47f972f710ab14b845996ff1cd3e41cb72c44b84ba25961ad8283c855625d23162cb4d84dca41dd86ab12a3250ab951c7c3050e25c9b2acd62acb71570707b28f0b4fb052a1fc9721562d7)))
(br 92
(br 78
(k 7 11 0x4d9973f1e647996972ccac9922b28f91c0c4792b0f28c35c8f32d07438972ccf341ccb5888f266971feb37b9072cd473920e918b385883be48f91f4a86b6ba0741a79413e64e42e772d0479969717461aca7e11e5984bb25698fcec1e92f4f1e685b5c65bfe9a53cd73fe0f21)
(k 7 11 0x990a3264a3a5e7625c997fd349d9fe287170a5df52f1f3fe9a1969728d664dc7fcce0f592168c8b31669b25d0e09297588971337facdee4ed275187c8b11ae834f1f22ce17274ee5a85107ac946224971feb37b8b341c3f8d61acba7ca54a3276f79689913b3fcda1b69a1ad6683d664291))
(br 72
(br 127
(k 6 8 0x478d71943c608b54664e9508f2cd5647e761ae35b050711934932b385c8422c6b4788b59890a4e8f4d8ad2324790eb34ed96f7)
(k 7 11 0x10b20e5996947c0d2711e49d3343d5643d034e85d5ad642dd8235d6a878f92333b96860d646b91ef993a543e4ab9393b43c23df3274ea8c2ae320b341d1e35d2755c64d223c6b8de9d4c83f8d68f0b544859975329d0d22d512abacc845192e4d85199659a74a0a6a7ca3e4ef7))
(br 142
(k 5 9 0x43964a31fe99146c913a7f84e93e9521e665189521e06c103aa3c6b7ca06b5)
(k 7 12 0x324f90a323d29264c94eabc28cab6088f4eb0c589ee26642ff15e43dfe6b87fa6489909211568715a4cb0c5993ed7608f92cc5991eaf1965989b8fbfc4ab5d6a23cf92cc59956658cb438cb4dbfc59946324ff47a0eaf182167572d60626cab8790790b5c087a1dfec12c8d721e90bfd3220f21649053b591f264851a3d5e6b84795759089479594cbfe422aca335c87959908cb7bbfd8269)))))
(br 154
(br 96
(br 78
(k 5 8 0x4a55947441c8f242cb43bfc47b0c12459b6a3a166b2d70b52c9391ccabc9e5291)
(br 85
(k 6 9 0x6b3488f1ae128d21e20eff9090912e93c841ad2f3343e268910e4cd0f89857612691195991e9112250d0784a2642752120fe35c24fa1ad2244c3092247a1d12b5)
(k 7 11 0x21220c896b94946441966254c23fc24e69f10930cfea31464f84aa8d8615944a7dae28c9f12e519ac254aba86894fb5cb38489f1465748ca45991d242d712a7bc246ba253e2443f8d6c3568c351a3c277213dd6623c7ba5d5a0d74a9967f0b32428f85916659d423cbe1a461a4a253eff)))
(br 131
(br 132
(k 7 13 0xa311348848c4d562ac579ac7f51ce423d4606b4791a458feab28d6a15e1ac7f558f5234b0955695e11695558ab1fd466115a518ffa593328d21559190cb8c9d5222b45995b4b1025cb2caa970af28cd63fd6225caf2f8579acb115ea31729bc4d5a85)
(k 7 12 0x619ae2e4ab1225cab29d89ce42acd628d3a2c4a5a757215b4b8e85cd2cb16b9372e45193955ad42bc7f4087f55972910ab2bcd66b9661fd965bc7f2ce59abd0f5185f42a76272d05d03d464d69555848ce56a0ff0f6d75cdf42bcf617297658b94797d3b21))
(br 121
(k 6 8 0xf742423eb90b94eb5e42217210a35c89155c5e134d23e48a3a47d1702ea2557216b835d3b215ccfc6b922056a7def099b890b5d3a4252128d7323)
(br 101
(k 7 11 0xa32cc40a5c166a35c9130b187bfc8996215cb351ae67226c465fe9f09e9aeae3fa5c4b966a384a145c92e23e7faccd63dd123dcea9123a23d1f44d1d4d82ace5217f844c9c28cf7598b38987bacdff39488a5a272d2268c8ffadce425ccb215ca741629b08f9ca7646109ada6c56e72ab4488791e4e5fe9d0bab08879caad66b5)
(br 91
(k 7 10 0x519ee0b35ca142ccf655a46272d12f211fe3dc6b91c245c91f489467b83f946b909594a462611355a5e4225c598b92ae2661059c66161aca1bde464a43fae6268584d341fe9f0d69711259a46260fb1323eb92cd462b659bfd0911e44cff59a45ef39)
(k 7 10 0xb9035a3e9b4e9560ca9d215727b0ef23caa4890926c8fae50a97102478910b2af4e89d113ada3e855cacc06b4bae62628d4b3dc59c4d22146b924e12e6b1feb38988f25c899feb37ba467248c77a26970a33092223e463fd1714f5c9571314648c8d2f430813fd5b7ba26588910ff35a1499a1e75a1ace12ad))))))
(br 142
(br 90
(k 6 10 0xcb32479be4a5a1223e07071e6659667c828d92610d7094844e9564a91f0383d844a596798b740d4b4860e710a32543fc6b4a926520c35944ca30d6957c8731d4559ae12c1)
(k 7 10 0x9912349d4635c5cb2c4cc1e429d03e6968ca1d13608878482ae0e2cd828d05b9fec141e525cd564275083ca4f916e83ae43e556798ab2e55a6b96891adc4b8479ae46f314b3f8479472dd572d35c1e1228c7c9c45c99321172f34e82dcfe0c661a8cb735a3c4b5f29d16e4fbfd8295))
(br 90
(k 7 10 0x10b2dc799963e4b32dd5e3dd232705babd079c8cb196838895baae82275922cc55996608955ba4653131123592148de607b59a7430aae0e4a582d71665c66e22428c95919ad1e2168120e1ad8347558b32dc44b2c599ae28cd6c127281c1e5309)
(br 74
(k 7 11 0x3f9ec5c92284a5c1ad5e6b8899fc42dae8914d899ad721ae899fc35d5689488448d62acc34d84adc3e52247d8647d216b8975352384bcc40cd6206914e89d1571f5c885ae4ab07b5ca75ae4a4216b73fae435d729d29a0feb9a08d72466b94a462648c25caf28cd6458a396e6155ca61307049d3af906b5196f29489472dc35a3c6193e30d465bca612c1)
(br 66
(br 137
(k 6 10 0x2dcc9a6cdc534b341ed629acb41d9210b8391235d0425cfe28cd74d5b91f0d6af91ae4568b32be0e50d0720f5b91835c2456ae59212e8923e7f167579ad6f29)
(k 7 11 0xb11ee47c4ec6546216a35788ca527ca8cf748c9c28e3e8187c9acb18c86596f0b0b165c3e762c4129adace72a31467badc42eca47d0fb8a32cb93ae441d0e13ef358b5ca68b341c3591628d374714365a0ec91ee51ade5220e87166f72c423eb95889b2bcd6297073fa8ecb09))
(k 4 6 0x41d866b8cb5ca741a47d519aec1)))))))
(br 124
(br 123
(br 146
(k 7 10 0x2e4b30f34e94548a6c32d82ff1362754a6184dbcc1bd3665966912572d5cc5c608ff14259d15225165613ac113650852a7567454f89f05748ca4488fe2cd3e9d28a304cb2854a234a148bfe731313626d370a124eb54d9d51e23c47bfd662849b2529bb2cb3196ff14652929488b33aa3e7226c399feb3059a6f473aa3d3e4dcb932c3c87f9e899cdd125344d94b373aa3de709)
(k 4 6 0x49cb943c358f34e8f330cb932d0b19))
(br 88
(br 150
(k 7 9 0x40d1746c51e4a9b24ab30af26e3616a9b79cac06f59c3d7284b2c4be2e8784e93655c5c55c25e6d715e274579ae25a16b22bc57b5e4635d2394828c9725ae4274b94bb5c28cdec313a10a4b5cabe8f07)
(k 7 12 0x99cac8c8af26c9f8dd1c5cbcc2152981b5c35d32798c341d13518af35c599ae27ca338d153142ce451d3628d5eb51962ce6605abfd0e3fd3e4db2c37a466193657a8e7227cb315e2e5064fa8e8e6b85d1722adaf3312e5187f4dd1de709))
(br 153
(k 7 10 0x35c79cac46ddf0f0f346d2f42c644a945255721468f1e66b6186195687156956bc1c50d2f609e6306563cc52a8dde0ef1de361dca12ce72a314ac189c748d92b4e453d1e59ae428f67a28f3acb0cff2965165e2545d21eb2d783852b042594a648a3a594f27d0b45096244ba649fe52ce62725)
(k 7 10 0x147453fc48a8a3fc919cc4c3fe721fe91d15af032dea1a4a5a9032d4d641c6bb052a13989c3c83c6d43518599af2f46c59b0446d1e1ad3252d83437fc74a1a5e8d92335c8dc3dde28e51b0cb912b1d35e0f2d))))
(br 123
(br 146
(br 89
(k 7 14 0x35adccb28e5693f3728e21c9b9196e244b55289f2949714a4dd1d128f1334f9339c89ba390b48d3387ca423e46a39474a61eb921e4f80da15d225adae8691a6c4fa8f0b3a84fc2d8227c8b5b8a1c3d964a44f92e458ee6112e3bac41d85152e9ba19d55aff)
(br 71
(k 7 11 0x1fe970697f8e6c106d2d6a215a6d9ea945289194b514a5225352342ca6a173d217295685c8e64dd3523028cf4daa5799ac0f69f12251d6a1dc8b40cda9b91885a7ccb6089b535214b879a8f19284b50a14d9966724226e6e32e16510ffb393e4ec79d360743529d41acb3916cb5289d9e691a2c79c0d3626d2e51d3e89)
(k 6 9 0x1ac51a8621f2350ca45b946b909f28cee07722e9aad35c7c21f232957206d91897a1bfca1a0648eceb95680ee6fa1ae5e69b14a4b8ff30672294c18784bae5e6cb)))
(br 154
(k 7 10 0x1ec304eb37097568ad919234dde69b073479437f94f25f5b2f8759bacc294c12ce6e4bc7354c8f4dcffa194f0759ca3e66cb0b35689760887acd5b48e722cccb304e62cc27d83671834f1465689f59d342b4fe4fd0e5232c184184e7434fb066f13)
(k 7 10 0xa19e69b32cb30f34d82e65e4bd0b47a95961732f599ac21566b1087acd6e12ec943d96564612c4534d6a19672956c4c0d61ad674b5b84dcbd231458997248d2b295684a52e5986152ab4214954b88f52b25971f)))
(br 88
(br 146
(k 7 11 0xb328e46dae971ae9f23655a8c2ccc226259bfd0a41c514b5438b54d8854fbfe7224698842d0a9f59bfe1ecb0fe35d077787921445c8d071b426e868f9576ba5c28699a466d4b86942acdfead0ef1367f27e9a25c6bc1eb21564dcc455c1c6ba5e8e26c9727e46f3)
(k 6 8 0xd70fe5147f4bab44292e28eab8389f2adaef309725ea1acd5a65885166ad8384f88565a244e54628499b5d5a970a19ca1e998aba3c1ddf35))
(k 7 13 0x9f2ad8243c9f65bbc2d6724cd214fa1e2d521093d6642914e499a7dff2504aadc4aabdae15a8f05b94a569d51eb307f5b8912555ed7928cb3049e92b1f16e8d8cb1395b95a6590a609d63335042a7ca211e65a941473690b5716e42cccd6b39e8cb11eb3182d7192325966b99e43257f839a7ca327a3a89f295128f24227c2154a8f9eb2c47889558c126a894fb5de70b)))))
(br 90
(br 142
(br 128
(br 124
(k 7 11 0x6112a0d687609e63cca18fa478d659a1c43911408b335aae0f4b2225b88f798b360827d66c1166558ab4389521d3a24a9b2ad2635a3e9623424e6e8f2cc2ad2635bbd47271e65b92b4789fa1d822cc59c1cf3166c10ab5985590c4da4c2be56839ad0e8fa58ab444b73062703)
(br 96
(k 7 11 0x7949ae4569274851e44c874865220690a3c81847a3e6b0be47c0e9690a4d7213f211564fa1e12750d66b82f8de6b598d721d1e23c9388f81aac21d1e1ad57593c8b324e24e9681a3c28d1e52d566b8486b24e8f0d6b30413b9261dcfe24e819e51e44d1f23f2711f0335aad728d)
(br 131
(k 7 12 0x172649846b90ea9017cba40a1c15a614087f2eaad720cb9fa565989d35a1d934b0aeade5214e35b250e0feb92a557130811273703faacee3fc87458ab59cd42e95a9bc5e970906f23d6623d262749321d922bc2569f9d6224083fae5092ea1d560f6af2dc164fe57aae27030b9498a92e4a3a7f29558ab3892916f0352c558ab3fd525c961949744a606714690352c468b74a91e439759321)
(br 89
(k 6 10 0x559ac848939e4af15709a5a2675109469566490343846c24c9569472511e21cabac94681823e06795c9921d5531108f5c95229d923fc43cfd56cb)
(k 7 11 0x172ab15743222a31de1fc874d8174beab6bbcc28d723250ecb0f38f8f319254b2e420f31116ed7819ec4b50956881c264a1733b212751275c8479df613fd92876582e51e65a1cd708f43c0c2a4b943cb62213627c9b6ba06792a4a5aa2b90d60d68fa5c2424e4e29cd74fa7e1728d77c85e723)))))
(br 124
(k 7 11 0x28e36af21eb2979844788751a4b390652e45b982abae91b2ae731308f7994623cc19581f47721cc221c951f6c2a30fac189847bfd1392a7440cff928ab28e0e1421dc9f59b04ae8778da72a38985c95d4e5034696f2f1965196f1353851c6c23d2fa1c0c23e072b15e56d434250397c1d2729)
(k 6 11 0x35c65923305ae23cff599d51f19624e97b2de62949b819de25f03838979962ad46ef8fa4c9192908da768f52cf54f2532f8185dd5b9ebcc47c0dde12f81ca60ea7)))
(br 146
(br 124
(br 123
(k 7 10 0x9b46c04754c45296623c47c0446a7cf34dc9c27d665743aa9b2740d3665bfc5284fb1c28e4e9d4d8a7042d15e69b2cc968b346b2d731709127e9a26c9127d3a276571308d4292d2360607542a6c46ace8e23c7f91e8511f274f89b10acb09b36a5a29435a1c16e069b46a3de709)
(br 128
(k 6 9 0x14f5cc1c4d9664445d24d1eac92a41d2d1ecb70ea8f57c0c3cca34d8874b4a5a345192b56d0e9d47823d1a8728d6727)
(br 148
(k 7 11 0x7fa34989fe27d2b89d3457a762e4911bcaf1229f899137fa7444dfe2e6562744991353a352224de703058c6d0352cba24cb12274ba394b12f5391e4d9b5e61e7034e426de609b1ccd647bcd2a51a4c29c9b79ac51b09)
(k 7 11 0xef26c638a34ec4d2d09f2b3454e6267fc6c5787729c7995e6b398f34dc248387510ef34e6122e49caae262ac63835bcd570925aa511341c2846b42c6e9a41e5aaf3fd620a1bce4f1128a7fc1c3a93e958a31ed9210ec11ec5794aa39cc4d3b33))))
(br 128
(br 100
(k 7 11 0x1590ea2bacc2ce4e26c8f2b6b20eab3a2abc4d996599592ce4e41e42ff0a34e9032ceb211ab3a2b5c4d95e518a3206659ae8f9ee7e0ea35d0f5d40ca7a772d918a33fc1ed4628d974f8385d0f253a3566b91ae478af5c65a40c57d2d5a2b435a34569d566215031e69ad2e0f09)
(br 88
(k 6 8 0x8915944a4683abc2469b2428965a0eff0b6ce41e6069cd664628c4aaae0ed7136658399fe8d9186b8d755a360f09)
(br 70
(br 148
(k 6 9 0x32cb313648bdcaca8a488ac9ac9581b5c9c9394392a5153b15d1ad1f59818c12cdeeb913651843a3cd76088f254a33dc6ba3e1367147d2e4614b47a1c81bdca359a0f09)
(k 7 10 0x9f26caa48bfc2456648c1e51ec10ab3cacdfe6bd642ceb211f1ad56c10cb23e7aa5ace4e15665acc55966c141e42b906b13643a3c538d6d791828a3cd7608b93fcab5982ccd755d2e0f090ff35e8a3fd120f2b3093a668744bfc55b5eb243ca5a1c2ce0679166f73fc599ef27028aba79598b30aec9e96ab60d657311))
(k 5 8 0xf359126b921242484cf50e4244ac6b32d82b97b83dcf3451ee9387ba4c87a2ae62275))))
(br 116
(br 123
(k 6 9 0x8793ec711e63c2446a442351394894a342fac53a4448789f89a128d63a6c49d1129a2b6f39ec2479c0c3ce7a3ad151e137032de81c4c378aca830b4451e4fc9d3aa5)
(br 129
(k 7 10 0xd712f4ede630435a3cacc6daea515e1def38481fe364ea6c8787379a9d4a15ea129c91a6c1fd36a56bac487887ac4c957846c3cc9898acacc3db24275924e51aa708d5395e4dac5af292120f34c69e4ac276b2f39d89d93a3d4a256a5192a7192b3578949fcb329c5894aaf06d46835cf4a69d54a8f1921acb32b28f52a75af0b)
(k 6 11 0x10f44c4447e9a29d0f9ea9421e62a6ac423e364450b09d88a16a5939270a723693a3d4b0b6b9234442ac7346e7aa511235d1a0ab1575b9ea9aa711ecb52c2ca69de46d4a46cc791ac612f3)))
(br 88
(k 7 11 0x4d8e6f335c799fe6bd6c46cff428a6c6cb732cea31c7379a94528f3398f332d8f2d10a2074d9184f879a7b1b53a147fa2d4a3ccd74b60e5d14e4da1e0d68721ea79cc5587335c1c2ad0e1ace6cb09315687a6bbc1fe0639a6de615f0b28c8715e5b9569526dae6d0a726cea16e519564dcc50787835c1d9226c4d9de2ae0e6b798a728c91a6c83aadae8d)
(br 100
(k 6 8 0x32c56b5ca514a7511e2b6067792983a4c10f330e73d528cb8384f6968f41dde0ad578b397ca606a7)
(br 82
(k 7 10 0xa724c79bdc3dde68914e858c77b8f71eef344cb42e8b331dee3dc23c9e3592f3bcf72e9d68e42ca73dd3e21c4bd214793c6b14e65c2c4d996358938ea819b51ef779d34174710a72e86b23dde2cc484da8f7b9d69a9ca1e56c6b0d6cb16714bb3959819b51ef71ee2148b1fcba23c6d4385d21ce610f5b26681a374d35a9de73d)
(br 70
(k 7 12 0x853cc8f10779aac42ae42251e6b9592ccd77fc2c4d98e2cdfef711e6b8f3498b97b8d72ac79ae54e52c90a26a5c7d0b0a75c88712740e9a9b478535374359bdcea2b4f335c5c9aec114e7bace7a49c9b1cd0f14e4d8d61cc55a1c9b47bcd1311095b38499128f04ad9e46a735d077984da3cb311e2cd73670f35cd2dee4e4afa0ead11e97a0ef30b353b5e0729)
(k 7 12 0x1eea58d78197410e897988752dee14e24d36f335e073d1261365ca15ee11eb71234d95e83a4e06ad1266b8ab968851eea5a0693568ad29c48d4e9f15a48d073bde6932e835a8e93147499741cc36a1de74b1af131364fbdc558f68193313703799ae226b621cd7609673d10b4795652d1307b2cd36f74f92f172f749ab4eb11))))))))
(br 124
(k 7 11 0x444578a3305726121246d5e4bc95a1d72851073a55e4ac43c1d729d122578852069121eb91e6978cb1ad270983ca48d9964d8af1e69b10f52b2e561e635885658cb9490f55c248d91b4a4d619d56af83ac42e59632e1e2cc8ba1e9b74bdc40d4b2160e52e223044394707146235ef115c8b1146514b92ad663de6e2c6561e6559f44d956b9a1c464f01)
(br 128
(br 100
(k 7 12 0x2767d2bc3db5c44c89abcb9948772ce76ad1458988123cb3848932269b0da44a8c3091221d0ab35cb2c819721ad660cb439f46d0873e8f728d72891eeb3938b126685a473d6b8af1675f89c449188f849111465bcfc47a53236bbcc9490e2968f08f579972984884a8c9523c51a75ae21628d97290f665a1d7307)
(br 88
(k 7 10 0x1aef31af1115e44cfa222a33cc35adcab6b9290facb3ce12891e66592921c7d89911578a18d6b718ecb3ce123cc84ca5af231290d6870b23e90335aae2610f35057d6cd665ca49a8732be8eab848a32adaf07)
(br 136
(k 6 8 0x1071522bd467bc9ca28892a4fb131292ad3d1571346b5c1ee5f938499f4815582adae93a1cf744d1ab9)
(br 70
(k 7 10 0xa5b5c4089c9530730557131663ccab838498d65160c2444d962265160890a26ab83ae444d360899c955ae166608a72dcab83c4d222dd3913629f23479aef31666b95a28c818e6ab35b0459d161531340d57078483594355b043590e7ba26cb18243e264ac1d7329)
(k 7 10 0x3bd56a39ca0eaf0244359f60eab9cc4c5595a44d9621c2b626ab83ae41e6ad9196652d1383c241eeb341c32d6683c4d2241d5e0a77995a65c8cb322651c1e12286ad15acb156157675187f89c1d7329)))))
(br 132
(k 7 12 0xad9963263e9322279c2c157074693d41d0302ecf5def352823e0ef342c6b94b15a87aadde30487a95e73d8891347c5cc1c5c93479cf5920c997c0c458ab81c1e52a71298785c98e6b64859a46ad2941ae5e4a596c98f8c71377995a31d3f1174bdc518d75b93132596798d71e66b1574718f2313e6bcc5d23cc799973720645997290fa8790f17de628e776baae0eb1)
(k 6 8 0x10f94c4c0a34eb5e0e14ed72bcf781b24949ee3de622c4ad3250757864ccc27d92f7898892b298a3423d1b0314e1c5360fe8913e5f798ab83ac5af11))))))
(br 86
(br 142
(br 128
(br 132
(k 7 11 0x91b0c47917a1a0ec92cc4b865a5c46b04d62046b59cf46489da5ca5c1cca2970711e639566a1942ab24194ab8f91e59a364aa307f25d23304a59570724630caf3fe0e6ba18819e4a92449711ac10d6319e650e972314348eb23269707478a29454689764d64183454689741d1764d2e3e95)
(br 150
(k 7 11 0xc917230d52652063247f3e89741cc1359668f8b347c649735f0b3a1cec18248dbd4f8c972ab9ac4c349923045c95f070d66098641d721b46b1bc512a5934317264a4660a0f1fa587f29c4c8913795e6b2462de9a60c7e2695)
(k 7 10 0x13264a5c65c8c8cacc25c49a464bd0d2aa91e62ae862ad8e648a365835a44649969d4b8a59d46b28d67450619d4f25749128c4a9462ccd74546b045c9923264a0c747a55522e4ab31c1d4f22352a8f6093f2cc838579d46b59d2c2534da1a0e59c4e8b03)))
(br 116
(k 6 10 0x2746093b0f0c353861a44c15593a24430d1bae92ec14e653070972948b9de8f9d43046d52cf54f0913a9c893a444fb5c93a9582306130b)
(k 7 11 0x10314665a5c81b042a52a4bbbc32e8a2a5034a85cbcd1b51c1c1d6ba1d53d3584f1b448eba36a66612a52a25465a8c1d5973377c7c308ea519039e83aa3c51942cb182d72cc6bc0e4a0fe63a563f0b0612448b5292e42c6092f3d8c85d32e0e3248d895a1c1c2acc94aa95de20f2f06b52cf606a7)))
(br 132
(br 88
(br 89
(k 6 8 0x25d2f4dca41d516c714f27d2e45aac4b89726e2225c4da2ee22144da5c8b9484fa143a936970ea8b9d81a48d1d4f29722d56ff)
(br 75
(k 6 9 0x55c7c9b11ad7136558ff2534f48cd66b9c43bd8e23f2309b8fbdd734d13b3cc8f9de9b13ed78d835d3d7256d1b48c99a72919d43f9de8fcedfe47d8ec9)
(k 7 10 0x558ab3ccc27f1e44b46ba4de62529f24dfe8513631d161170f21e5714e6bccd0b232069488b24e1618ef729f03a686ba8c9526c35d0a9322e466d0cb2ac55c7d7222d031163fcd685618a324cab6bc1c0da8b638850c736a2c26dfe77a3e7f9d8509034d9fc3fd3e850c764a2cea0ff1b10ab90ef45b1de6a5)))
(br 100
(k 7 10 0x35c5f29452879599d4215e64f5294a8d751a4c818a31e4af8383f9166152846ca4950c2a5089a7a498d849479d52ea72962146b0854a9471f06527a7552cf28f3d8a352e0e18e5ca54a30ea91a3c7f996919ad2e2bc9b52c7f9ad6701)
(br 82
(k 7 10 0x1112ac255e65363e2ad4d15688c0c2067135bce7aa707f40d5608f4ac0cea0feac9468f29e4aa9c42b2de70b27a0f68f0d647b1c639feb332cc211f3d9d8a732c8f222b9196c77984288f36c644788f3f93726ccb08342acdfe11e509858f350ca4dcb350c44eaf7)
(br 136
(k 7 10 0xcb17435cf68d3049484b9828d9ea4c1e4ba1870725d1aa705ca6cc3798931463f92e2dcc32cd0a691720ff4b61855215368d94bdc8990725cf21032bd66a59e51385926304b332c30526b918e59a6dee75)
(k 7 11 0x25cc32e47fc2c59861982599d5fe0c25f304b363bdc30c3cae45c8d2c1478ff59c041b4c14a92626cb908b91982c37b861b04ca24c6192e60966f75086b9ec7f9aec12cc146c3839234ba9c518a34784bae452e3ec135967011226b97248d8630cff12a81b5d8293048d2d2647c43d0b679184db1c63b0cf62e52e2166b23d8206b7f8ae910ae9b59bdd1b29)))))
(br 89
(k 5 8 0x30446479589329d2441e53264abc132649ae8a5888d2c4991a44ca45eeff)
(br 143
(k 6 8 0x992c4c913a6389d64a6c2473911ac17bbfc41d234e92341c48dee994887f9561e51e8d60b0c4e69ea293f9384ea9a9748dee2474f49e5a1d41accb7ba3582b9)
(br 71
(k 6 10 0xaf30cb92443dd72939fe889929714f5c92d619ff2312da78993255e4b53940d867fc1c2aca7a4e7ba357213ef77f881ca43cc4586c1)
(k 7 13 0x2c45ccb44c9626495e4e5270f723618cb2067b09b378ee3dc8d729d132910ab5c986c110343d3616264a744ba0f3908564cb446b069e1932d13264d155e13b2341c94a22c16181bd7257a5cc19386d25c91ce4c17f8f721ecb12da690343e7e4b646235834f0993268aaf09d919822753928b0383b0c9cbfece6b))))))
(br 133
(k 7 10 0x31de681a3c2e4c179a9c438d651acc639fecb1e64385c98e9bbcca7c0e7a51c642dccb4a9471f0ea46cab908755495b32c27d173a8ff37848ab232a311e55a3429ce68d8a755cf4558738d88d9ce7a939d5823045058259c8427d066594e8cbcd3ae9)
(br 83
(k 7 12 0x4e9830f183070cb439034e65e1925091b39899d23cc264f38ca4b2f44c9cba4186f381a733d4e843919978a1899844ecab8ca722742c92b79aae073d60be42e5e6929d22e5de18660ba63e0975589db263674bbc56d173bd863bd72197170974088b5588dc5ce6e960bcca7a5e3cca7a3e3277c0e7b09)
(k 7 12 0xc74794618e6b6095d659d228ce932dde2e452cd6c127a5c98ecb0b965bbce93a8cb8b8ef22ec119651b1d570911e6b88ca650759879932b9132b33043cea29c8d760cf4d61323bcd779ae4c11828f43825d7259a64c1899370d71341c26c3f9ad72ef20e8f08f6194b5c893c6582d72268386f4ca2eb351821cb29c93959982f908f60c1dd29d))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [104, 105] [102, 120, 117] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e3
        · exact e4) h3 h15
