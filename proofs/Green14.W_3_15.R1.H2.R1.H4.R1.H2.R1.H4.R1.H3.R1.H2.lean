import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H4.R1.H3.R1.H2`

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

def rootR116 : Nat := 0x2100800000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000020000ff280000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 116 ∨ x.val ∈ ([107, 121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 ≤ x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([105, 103, 133] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 123
(br 140
(br 94
(br 90
(br 146
(k 7 10 0x68d2d2728a6389f9bc0c284d19a9431632b7f9378883fd3634b4447956b1a6a5c25f770ab38d364246c81bfd421a4819ec4bdfe9b6887fb0c9ba7e22a50a53f93551ca3a96361c5561c4a107bac94ad14e88b0da3aa5c142cb4ae6e23537af9fdfeb30f64d9099a87fa5d4552e561fcaf9ec8d95fa2a6e0723)
(br 118
(k 7 10 0x1e4992d291897a6a244792f534b345893d35124111e27c7b4c8a53c94d4b513110fe429690d35111247c24f6b11163f92341e4e5483facc9b0d28b14e899ec47b2d2ea12423da462a74b215662a65598f5d83849e9b210fe2ad0d429374cd2f47d454a71)
(br 154
(k 7 11 0x10745c84d1284c10991c4a94792e1ed4225d4d152479421ace307459342851e22ca1116609ae6e24299304a165842b44c11161ed2ea153cf425d822a6425162211b8195254d2f2104bda68b114584da3661c0ca90c3378d246cc69750a24608ab83842566d113ec1a58a107f38a6c5b4e29ba7c249fea714e4d921389428f81847a24a2c4447892d11961ed1ea10ca2cdfec14b9414455275)
(k 7 11 0x162ff26e4dd6268d65111922a6a17f840dfea1346b226f0308b25cea49c9744d4e22b305fa3a2307159aa868a74889d490a22891121ed1eb13284bd444b9d489a228913655ac4fb4d059d2e5e998549594b6972f4cc41d1622c8f55dfce20979ec7c6491b52d5f2f2233353868d642268b11304a29528185898257a5d366e2130322223ce2a5222970fe9587197acc4bb05970d))))
(br 96
(k 7 10 0xb689ba6751426ca85053a043e996650b12f86597e827ca152f450cb266a74ba9461a66849552669742832cbe811f44ea1454d4e659d68a0fa40a5c9d52c74212d14682a9fd42143370814b942a707f50b2e7a514c31f489997090be64a15121969311a9f0e664a9c95a2646d4e5150965a5ceb35)
(br 84
(k 7 12 0x23a4b51d99a429703f9d65af912e838a77c84bb2ca7869da4b5338ed54484fa848ed30c20516474eaa723a3ab2c84a2244ccb90d352e1c455c844d91355c264611e9091663aac55c4e0f352122a29b3691d0b14d9966d26f3307da6c852e4b5217cc9432cab24a2751622c9daec74aeb0d0288892ccc71a8897a6c7c9864eb2c49536bf1259786b225867caae42a5)
(br 78
(br 146
(k 6 10 0xb384a06810979c9232cc479369784ac44e5039190940d667ca842094a1623da6c59936bfa2845a5c3f9ec5f846a5f4b1ecdab31334bd2e91a6e12d116652889a56ab09b40a5e9a295f321)
(k 7 10 0x1965f84ac47ca7284b4491a0e7cc842564ba8499b46122db3334509909d4a0933344a7909da48454ddaa12c4acb465a284b18ed5429d1d3b5022fcc9688d10f238bb642a51320ab4117e3f9371d408379165fd04e212f095885f2945526c154f6c909ecdd664dafda345))
(k 6 9 0x135294ed17f25055a2a4a46cab529e4a28b192c2488a423b50d0ed3f94f1b5987144c48626ab8384bd150d242ab7ca1455942284da0ab452467cc94f211253aac4991644d57071112c52155be50ac7)))))
(br 90
(br 118
(br 99
(k 5 9 0x3caac8b0b341c95c56a22428545cb422e5e99858923158dabc48d568dc4458897a65664ae2acb)
(k 7 12 0xc32ac61855a247113a69a6a5c7fa951515e565116194b122a525c97c55970d107508ab909118691f48d374ad7e9f050bfd0d4d848a2c85236a10a58d91f55c843a9164de230d61aa489a6e4865a888a7a5f1b1214bbfd42244122ff90cb486889a4636af649234ac50a23375f95d1fe3fe4313096aa2850c35d7fcac4e88507145d75fe1c49186cbd96b3))
(br 134
(br 101
(k 6 9 0x8d0b346b24aca5288a94528b1639665f16251d11166ff469332c4b352d44588a522252a5d522832f599d44691125eb3222eb4c89125eb325c4bd231564840ca92a92f359869126e99c454a8b)
(br 136
(k 6 9 0x1174514e53d47968a7514eb9ac6c344a922d4a22c8383846962c775ccc12e9f3a85447516d66914694552a9b37)
(br 100
(k 6 8 0x16d0745425c48c55171f08ac6d061071b4ad661234b25c235231545abc61937345461ed4e46d064ad37598b312290d3448c551703)
(k 7 11 0x1a29f0ff48a3e81b0c2bd03a39037f881a1347206ffa0915156af0eba5cb4609a31f1822daa79c53761c0e6a8d23e4de061d6610979695e81a465216617c8b839d6912065991f83bc66a9926e9792d11b41abc478eb03a3881ca5feb125e4566a4d4518f153936d1163237533da7c10aa768a2e3e3055e4ac1ec608ff4b9bd34225e260cd460ca606a5))))
(br 150
(br 100
(k 6 9 0x972425892145517032422baeb21515a891545b1ca889a9a6224892f091a6bfe42b30a78192e83847a8dd618e7f4bd66d1)
(k 7 11 0x12250a7c2458703135488186533568a342a58e224ff26ab331c2251aa9619434dd031d6c715393a6e54d378db453f112ba246061166596683c8459a0ea19a8b32a48d9254dd8665c0c81952c788a64548659b47f91ea98181b6a25492c1071b40d2b8ad1cff06d81953116388da0c9b41caca22eb29a40d07a391b889eda2b1))
(br 138
(k 7 10 0x31c61c0c65845b2e4251460c6c60ca606a52baa69520cba3ca41968faccbc23c3f91f4765cad8e494a393e36ca606b12869792159850d5f2981822e5e95abc53c0d8ec913e12c789426d0c1519f4306373d52860ab5922acc723663b0457a3e65bc51b35)
(k 7 10 0xb11a2a50992c58eaf0a5548a514a46bfd6613a75a64b163b2c28e99d758e2c49e8ffaea95a3110972cd1a2665d1d42a5668d61830a523fd299e9294eacc5fc8d320f74d28aa58c7a6c8d624a4346ca4dd4b949635d048b4652346469d06d50922908ac9eda33d152489625754568a420f650cd2d178d354b03)))))
(br 118
(br 104
(k 7 12 0x4888da5d0ac311b42acc42afc4892315b0725a3fd066497eb342b1c4b56224b2b26c4e5268fa957e23452a4a90a4ca109f89cb5669d07530d2e8388b24c771269720ca108da79fc2352650bfc95afd6620c8f9118d9fec323e88afd4aa9)
(k 7 10 0x4849a93750aa42a66ebf12120f51428af8ab1c5483b96c7f6591f2a417d0a8aafc52a2a4eb2e1a12d41a74cb246478832fc32d068f2fa152512f2ac97a0e369584c69641cbd971563ac42ae2a274204b14e8a32968dabd23158683acb515096c4dfe85021a9146c6e2a46d0aaf5993505793426aae0e850ab10ab1388ab2744be968dabd062352315f1b53c558ec9))
(br 86
(br 138
(k 5 7 0x25ec94244f94663b0c31e1226a9f61c4c10aab2468d638f940c1848157a2c8191b57b1d92a7)
(k 7 12 0xf1425667c953371f22ccf954b0c4254b4fa567cb044468a11146942a99a93711a55a9c52d871342b1c788d14e8bf30d5224c7892f110c981864b452630cf188d3449bae8a206c32a5092121d552d120649b066a18e58bac559626098668be50a48461bc4818c3428d149b054a0aa0ab99be50ac712ec113a15e49954a560b254f0d))
(br 82
(br 134
(br 96
(k 6 10 0x23a57a0c41a6ccb0f949875abd0341849a0d3628c9b12737a79f44da0665b0c818a325c9b11a4ba4ce22fc7c97e939b897a669340d06d109f4995e0f7531069f8f836a666b2368326e0625d96a7)
(k 7 10 0x274a932c1eccb4888326ccb54b0c908c322c61c84619f3451871548853916912c53ac9081a74544fea93242766ef112f8da0d662149bbc49b906a96193309340d113ae668307f519522cc95a4d3a75cdd7ed1))
(k 6 8 0xcb152c31865489d7cb04549962bc4eaac4ea9d923e4819f2a76082853ec14848fbe44d5478dc0d8715))
(k 7 12 0x1327cafc3a9f251532b31457cb04133aaa0d8e25ca2a1283689960d13f82cecb090ee599031d4697ca2be50a26e3453341afc59b2ceab1055c84ea11e68d3495be68ac914e2fc86a064ad7e4ad2323d1363863cbd970908f4a6564a6061fca940d964aca1113a585b95a4c95cb450e530329e97a8ecb63c956211f22e1a7c8a3236062462865e5563a9d9315))))))
(br 84
(br 90
(br 136
(br 150
(k 7 12 0x17eb1162a313e26e9f2a2c38695147841e1a63b0e766b0b120e4baf61a53c9fc949fa07437fa6c41c974f89ba5d7a1130d3fd868b044d3e0630c972ce1a25cb3898b39bc6c4492e2cd3243459912ff6186d1068958b2c3ea9e26a9fc544fa5cb3328b34fd364d42bcfc588fc35a35124fd1353e0eab)
(br 154
(k 7 10 0x5594a1f53e4695117e4d0bf268fb1522586f11963448d9569f30d2e2fcab17e8d15a5fb0d662f48d1095eb0d1230c9da36bf0ead12254b3727e26e90af51283838af5d641ceb18e55a6e898486b0e2752cc3a8fa38bad9b41)
(k 7 12 0x47d272aaa6cdc225562accd156b9a4c8c9bc8420e6e17a3a83e97351a68669735143d0415b4da8cde3e4cc7687d2e4eb410a5a8cdc30d1252cee430d08fbc67630e4e50c47d573f91c54598c337861a94b39b9374cd56335231622c586f14d84fa94b1688619e29ba766b2667f8b11d47d2ba5d78a6c20d8e86bad7f25)))
(br 138
(k 7 11 0x639569117e55c042cd0a53d2b65bc410d78b0c78d650a486061bc8f06b478df2f65a9409163d4521428b9172c350bb437a9221d9a0659a95943a86c221a95904379da65a441069f50996cda89511870312d1072fb092ba8b2c5c90622c8361a869647d61486460973691acb78b545f946558832ad8648c31c8fa689b09683accb60623e97a0ca39fc41a3d96b1)
(br 134
(br 94
(k 7 10 0x12e11214cfa979b8a538d444da7e2249b2133f4b94a75c0429b4b4dea241c3aa5e5ab106f558389853612ca7458ed1bc969c60e136459bdd623437a247504b309f52f4128e28f4144889061339d47d4b94b21)
(br 101
(k 6 9 0x14106f7583f92c6f4b8973acb32366a991362648d0c26f256754b92b47c8f9bdd6d52c42d32f3a962a5)
(br 66
(k 6 11 0x259573f3aca50346b2a8a25079690729642d5242ed0b33ad1a688a5235e214a9f13252b0c47d4a9fa0ed516620c6b52a36a3351862ad6247d2d425aa4d4469bced838ed0d68d598b1425d741)
(k 7 12 0x25b59534186469a2ada5d3f41e5a78cd4558519ac8b0ed45aae0e20c6b11a8b1723e912ab4b86a91a6f75d04236896185fa5c7facd3249425cb53f09b4bd0425d356252868c94a39fe22497accb44b94b210de2c4611d52e186714dc8344d05aa1134140413f5fa5c5facd0726a6430912d50c378a966b03))))
(br 146
(k 7 12 0x4ed2d2a32311f4b967412822966a1367d3344d97ea55ec043c541468bd4f8cb6a8ab32d6229441ac4d568c4c589422c59626c9589b90a964ae6e9707f1ad37233ad7b090b1a6846c066a1014857b35236789aa5c88d7fd04789215e85e91a6b1d5aa58d352e1fe9959846d62d117e68a8cb317a2f5621d45e8dab16aa6e462c50129af12aaa6c854b03)
(br 150
(br 132
(k 7 11 0x7509741e023a84595665d4d12bd08b269073ab5495bb468962a084496212ceb3fac8d576846a3cc70ea44aac44b566b13058a2458a5d07478cb149459969711665cfc30d164dc1dab2717a7f98e17a9b6a880af55723)
(k 7 10 0x2dabd3545ec1c32e6a2250748d7a48daa76c4c958978f865a6461af4d589bfc32dfe5593f112872ce8211b5fa0e4d32d321869fa82890ab9b8ab27eff90a5c8d9572314155c1d7a51cff27e46cc781c8d6301))
(k 7 9 0x2072713681c8c30d4248d275ebb440cbd3a85ec24a08ab5ec4ddb2109194abd8191f284cb112bd8984587144d56bd83838a6f1f48c91c860220e91bb4a108b334896ac0c112cd6ab2c4de4e2ae4644d3748d0790af61335))))))
(br 120
(br 106
(br 99
(k 6 10 0x112cb40c5195632c65a7f1d13f3acb4da30d3f1a2a0cb5131311224cab91c24235565353b06f55c8e5a90c1c25892a5f4b4ad3b3584d1748d13f44d86895585d1b48d1270929d9715)
(k 7 11 0x40d1312b8e92e36c242570929d63150cb93840ceb4d90852a348da269da0626d966d9289f93744a4b0913f44c4c89a43079689f9d47f8ff44e7e898e83fa0ca732ca7a0e4d1426589b2b4839dc84658972accb3b90620ccb448cb3fcfe2ac3))
(k 7 11 0x12117e65849956cb95ac48e9321d5150db2530436b2d624449911e4ba8e49a22b14ac3430e222e49da7ec38a89bc246098ea726459489429374349ba769fc4cea4fc9fc4e2ac38eab42fcfa459354848544586222444fa5651145ae41f66ac11665fb4490925484ee29b254860688b0e1a1564988fa22ab26658676a33e9212baa345ae4564fac11218693f89959089899218acc50a27eb188b0e3aa5))
(br 95
(br 82
(k 7 12 0x242c333448622ed061af6020d63fb0c8db36060ed334d73748e23250999ac83035b0e066d929210c399861c0cdb25aa93908368a22afc95212ca5351192d44344c3a8cd66f0d0ff44486946d2186b13051a4fd3318721aa886ce4202889e61b3310d4050a4057a88cfc9b8af2f51199a7721af90d17aff26f114066b1d1113e48d162919f64a4ecab435211732b7691b2e58715)
(br 94
(k 7 11 0x505d630d2f0d1871d0a0bae1a24675a349bd063a41e5a850eb90a3a40411aeb37c3480c76667691b48496a6e90a671d61d54809094f8eb1237f9c484a3b014d9090852358e1d643070859087163a242153e46bad56202891570709a4da5d873515b4b888a3446b1cf955846e466d1628e87561a5c86be5364ac6310a9f11a4f93a37899921a0a74eeab21a8daaa91a6dd725)
(br 118
(k 6 9 0x25b1120e4861248d2d4de224de1a85142838cd156a18492b47e1b352664ec95a5cb3868972ce23252564d9864ad6247c8fc8c236925ccad5715)
(k 7 12 0x2c41661bd0975a36828ea14750973e496acd63251f255891c2407e8336ad22ccab63c956315091c4535758774c8428ff372e42049a3f9213a9131d1724d6371561ab49a91f929418886d31d1b23e88bad06285364744dd070d07714b35a36445d64d41cd4445d64dc9532474474ee4b533889d4889115991175c9492c54488ee4dd1b4ce222043ebe48d30891266773acd556cd))))
(br 85
(br 94
(br 117
(k 7 10 0xe3212723563e0a67521449936d5908355126f9bc348493348c6f2144991f44cded5a08509126f9bc744693f13e3ac4e820ea1c4c3414d93711f47683011518fc4c89c2513350ea4e89da0886a225263741a791b13e9fc8d3725)
(br 99
(k 6 8 0x4252523a6a8939a8fb0714f3791a42877928faf912d141379871daa91d425aa2427d4746587d30e0230e272d27e6587389c266a89)
(br 144
(k 6 10 0x23a6523c7d23a95a94f923aaaa6a891096a936959f2555354490d3553583d043c91d328fa7c9011875535489cd60e5549baaa475099fa0e89cd5132d20e41e661d43ac749ba27353561227ddb23)
(k 7 11 0x52a2630c4fa2ca09be0f1d26e4de6a44e5b1122284a1a1730d6a8299ab0d425127c81c6da84cd60e425111f31d53c57e3a894ae6e1124d93c3fe4a4766a7c9dc80a224de133f9184d602890ca86a22f92030713523a97246f980925888d5839265b33))))
(br 102
(k 7 12 0x1137cd0452a2a88bb411b11222ed3552e8390d445f2222f920e435117ccb55f331da9aa4a3e61a1962223e88bb525918ed96a4408f9de830d6a90d455f28891149566eb1154e8ea59942454fa2048ab54f92669bc443e4d58691548e13733291b45446e5a9bc469e284848fa76c5440a1276ace563e476acc8992f758753b47691b2559d04ee4442646f3b4ee4fd3388cb60ec7)
(br 106
(br 99
(k 6 10 0x3b9131d4952d1f244cd492a5a2bc951ddd64b5130d0af246777592d32d13091da2864a0513b8ca831c492a8498a268996c544fe3a24d359086f27e4615e3526250a34379de5b07)
(k 7 10 0x12290c35152430908d84a2a243074563a5444acc27c8a8c860e1849375d061a0a11de7f2312e4ce0f4176ae4b0a9e4351241d091968f9470d1f24d60f21a08891f244c351326244ca15191311241cfd231527e999221847790c1e5ac3))
(k 7 12 0x1091f65ac7059d052d24a956384b4ee88b1d870d085125969de7e4452d25a954541dd668ac958eed0b33e507a0851a664ccc390c7495c354a24605151d061a20f418ea229523a88a944fcee24ca195c941de7e95c55dab9))))
(br 80
(br 106
(k 7 11 0x484818c72f4cd91c949186186f65a5c63c8c4d98e6591f61be6068985e9869b83cb44d9374488b26cb930d2e1968914e31e46eb8988b2424db0e0f1d11a6586f29d8e21c48a7c40cf94894f639bd86256ed12b92b1e4715)
(k 7 12 0x638ff1f26f13e45cdd86ad24a46c8aa066a18e9b9963a48d3788b340fe7facd9a5c907044cfd173761bb47ca1225c4dc8c659d7378e89994e4d8cb30c3ad16939966f1d18618f1d6593626ccb0938eab288a2c4463ac332cb6aa26c4d9973f09b32d1b90a5d070ff46d3723076304974fd961133f45cde6a0cb95a5c4ae6ef948c9592b9bbac1d49d4b88113f1b91a6e4abd))
(br 75
(br 150
(k 7 12 0x2c4ed33446cff7690322c3a8a19d4ee9b6ab0c435152646f10d97a3e23f034fcfe4bd1f3783b9be42c36ab2c8e90d5366a2c511928b16a8b10cb9bc4409399c76aa92c04da26c4d8931bcc36599456937659367514e2c5364350365b54fe11d3e60207d4253e8b8991d65994458891dd8629d36750613e8849d5372509b26acb848758eb5642bd)
(k 6 9 0x52849cadda47d030ed9591575a4daab930475a224aceb49b349593529295b5525759353549fa6b010812c5aa4ec9536bd))
(k 6 10 0x76ae51b1825e9ac49572eb17aa72220ee445a31b222eb41855e121836523b677fcac26a95b56124962aeb49b1c8a89f15a254ad95bfd8ea3068c6cc7278fe0a8c25da4b63b2b24aa4c6dfeb3)))))))
(br 77
(br 120
(br 102
(k 7 11 0x4a4d526a8e9ab092122d42957e46d6b111825ac266a9f23683935042c8d3e8d8485ad2491c9622b33441fd5e287114f4389294acd491c956a0feb516a8d528a52d494a222ccb59aa5452c042656a48c8127f11598b552c953e12552afc83abc52a461ac899a88936ad5ab0315630459aae3a41c5acfcb312a5aa7e222fc9aa22b522488c1d3216a60cd4498ef1d4454b0d)
(br 106
(k 7 10 0x1355aa7c5a97e455073fcad2949f61c840da9d5889a9b56a121494fa14b254ea045a88dc96fe6d5f81fe4aa52364053d9086d1293fa964ab561c0c27413b2113b2552c0d095f89dc9447d4a919232964212eff48c9493aa592c0c92c256ad1)
(br 90
(k 7 10 0x11f0a568ced0113258c244f91a48d321b523588b127ca6b0c34a52d152c0c458c34f8589b4972fcc381967111864a88d295662c490a951106b4691b5f88da4f4940587354fc544c8b1ac92f1254ae074d5291b2ac9da0665b0c65a649d89f8fa06a59a93b27eaf97f3317f1b47e230d)
(k 6 13 0x16cfb3b58b044a49facc929820ff5f0fe8165c35629d051c358630c92afda225461c044ac544ae9a29cc31f63a4042fa6b80aa27d30cd12068fa9e6b0d60a94618b30a7a6c3486c7582ad))))
(br 145
(br 94
(br 90
(k 6 10 0x11e6ac1c9e9ab0314146e07251aa538ff4a8206d53a93ad107f1ec8d4bac64b091568dc449395647a4225ccd3fe7e818d54fd212366ac0e7a40e4a3fc4bb566b01)
(k 7 13 0x1011ab0923a07118497a2abf039292540cf912581a7f3980880ccced344a79084fd03a6c049511a25d625092d2fca129aa3a35a32584a747fa0e84897236024247d29c8d93b011fe8d2863ac102ae8a71256223546aa5612185033551b929612931b23ad50a16accc6ac249fc9602cd))
(br 102
(k 7 10 0x1a2a51099a8d509f92a96067c91149488a95a2bf10911548943354f8a50a116e528da7c9285b80892c04dad581894a3711222a568ad4344b552855cb63b525509035aca4769a25ac6d3e4549fc45093b488ad556b3)
(k 7 10 0x3b440ca2be53a688529214cc0c84b4422a81c95f224b0368a75aabf115598a512992ac435a7c35901494dad5818b12225149d13a96ac60725127216124249f86fafc9606d568ad4538a1848a75288d94a2530358ad62ac1)))
(br 150
(br 90
(br 94
(k 7 11 0x971623549d6889712f1ba08a2d1ca6bfe43030e24d6db0713a47d567f85994781d06370120ead9334ad434b94351e062c4ff51c2c52f2f92851d592547b9fa744956268b564f091215468e2bc669fcb6a5c81a0e758d14b9be82224b114ed119625d4e610cdb48b33acc271ac84b0d14b90181a342d9662cd03334e2619ac34405128392e5593f12b070cd7592f33868892cc977f8972cc86bae3711)
(br 104
(k 6 8 0x4348dc4413a9749e1251e1a49481c3622b124a9590a53458cfe4e0d2eb27e20c712da5c85868871ec4192f47125a69be06d5)
(br 89
(k 5 7 0x2e91b889da5b2ac95a3640d0d3fc2bc6d32bf2224bd5626b2f869fe818ab25c9aafe36c3)
(br 79
(k 7 10 0x21a80cd4ff44466a068d9ec50e521bd596a9da888711aa524838da866b15038b54de2346ac9c2bf0d819866a7693b50c8f2acadc3622434436d72913538b545ae5256e1b11256ed2dc1c95a1a55e364353528686c459aeb)
(k 7 10 0x43488b3425c488af38b361ad51076a848c549786b0c435321571522b0d588ff11a22e528888b4566b0d61888a659a950bf3695b4484ac44bf838bf25c2366a88c345ce7e9dca49fbfd8612f113fc21b3fac93f888ff286bf949b56226b0722497038a76424ed473fd29589b5ab03)))))
(br 102
(k 7 10 0x3549aa7d42af11b4facc6888927475c6cd550af4598949aa222eb8da8492a453e13246d432506144c04a29aa2cceb8d9c57abf1073ad324a9354fd2b4f86f4447124486a22992024d61a88ccdf21337ca0e0c33f759c57a236bd444888b7093b566ab)
(k 7 11 0x2229125ced1252530307f92acd7e9d34461ab43e50d40d5e61890a74b113af927c127034eb457ed512faa8b13190d6888f2c44c92584899a768dc04354c6889c50abf24a4047142aad5e48437c044a829a124b92ac4184f637b447ca021f2599c41fd664bac64abf1337c95590a563fc7fc9480963099faac849212027fc76aa6a9031d64bc6c4fe8f0992a853abd)))
(br 160
(br 90
(br 134
(k 7 11 0x6948446c7c65a228fd44608eb3053e598891f47b1126f13e4057f3f5e9846097e2fd863445faf68e112bd2cd568503091f44c44cb619aa2229558888ccd1b4ac37c7c42430c8545379db2f5ea5c234de2b7337fa8e3fc6aa22a3c8525af861112224713ada5099ac0c1c4895e85ea25aa12a893ad32cd)
(k 6 10 0x4b8b366c6e062f66b0127e25cb38d94546cb31638da8a9781c947685eb560e12e9aaf47f947838714bb56072109f2f5aa1664bbb6430924e9283ad3f1f558b325dfe3b44d5d659b363711))
(k 7 11 0x4e986d51011d67ca0f2126695c255e0c25153324b5f9ca430d24295c253abd1117c897222f924a1c61a24b3f80bad7a2132f13f1b59b3449562345da285091468512e7c9a29d6a8404185d72557a14808a2c0e4a9d5e8868c181a04d10eb50a7c8dacc28b11388225ab1f15575c6e0212f6922230d1486a36eb92af59abf))
(k 7 11 0x334b51824852b46d6a4111566a849984d636b54f9f23544fad6061ab2121b1b68a0c16a5e93ad5908ed888c133495c263a256ed1664a51b4fad62a7116a2d6768d90323abd99c0408568a8d4a15e855e8d5206d111b9c94790af53a3446888134606a510281a02bd22a8185e98636a1668c335450986b322281852c0daa2851158b4414b11456769593b8da7c86a220ea234c3358daf56b25)))))
(br 70
(br 154
(br 90
(br 132
(k 7 12 0x1ac2aceb20c4459a9e839235fc0426bc43c43dc0d8e41cad206c72fd669118e598751ae560f12ad86639d4789aa2ad8e6b8386a98e6b5f9c431cb6808c75785992e2ce4f015e895bc491d06062f4ab88a241ad3e25d7ac12ae21a6b96a2222d2725c26a15aa0f6a72cd7ad1)
(br 120
(k 7 10 0x45c0c8ab1c418fa9f19a8a8912692720acc29493ace224bc60c7e1a2ce2b4f1298193b868b3254cb8acac197154456632d3b4458e8191147c81a3f4f07b2ae3f6d18e61cee1a890ab63916598cd4a841a7ca4a02b32564e07d61a2cc7254618951f4d69f9d84f95791ca50d23e0d69f9d91715b6c1c8393b14e51c7e1ad1)
(br 136
(k 6 9 0x27ea327454649a244a9423c954c90718ebf1d4e26889f2cc83966ab30b3418e59d454f2b4bf9b8bf11644d8ead0a7638711564d0d6ad59d3e5a91)
(br 128
(k 5 7 0x3048391230907166bf48cb45f9662ac8944d7a47e1b51048cb497d2e1a27dab15)
(k 7 13 0x2445456968a82246061ff4118e6ab46272506193f4b9484fd073acb3a79072fc89b6984a592ea0b465a46cc13449125a9717a65d2d03b4859a5a910f659984b18ad34626971a229e6f196ff488cb52d2ea30d129a5a461f4cd2365593e226a79f58e869c42fd3e2b45697f1b2ad0d5993d41d2b25697d3c56c4d8e91a889f041a269fa5c6c0d69fa5c344fb1d8315)))))
(br 102
(br 85
(k 7 11 0xc7244998429c58e1dab331d226b18e598c72ce7a22b2f47d133b8245fe57c4c76c544b96709958915fa4c3fd161e238b1d322cd227517a639062f45fa0ec73e92a0e2c73d90717abf758a793cff27c48afd6661)
(br 89
(k 6 12 0x48cc90ed3fafceb0bf2af239491117e2253d2fcd13fc266e81096bb4d14f92d5797f1b2d232cfe458ed9688dbb459e57091228da12d1918915fbfc44ced64b1c308a54586b4ae1241c42c25a2f1)
(k 7 9 0xd111220e8b638d14dc928d184c8d3ebd0c1454689ed421ac7f24c88b454abf022daa63c1d4223e95be4bd038a64f6c75f91523620d8f1118f13649091094f96c848892960622e0e7f0f64493b83b1de2af)))
(br 96
(k 6 8 0x2fcc3186a50afb1d92919e31521230c3f926d15289988568a957e2b499986a564c34918af2ce1a30d238e8930ff5986b3fcc74fc8e12bd)
(br 120
(k 5 6 0x10ab318629eb32be1ac90a71a2a361827e0eab6388ab1d5ed5)
(br 132
(k 6 11 0x156c71035195ebf0eb1422a91127cb330a8c81966915f8a122a910598f703919858ead1aad115130a028890225b0d246d512f59cdda2184bf11330aad5e15630d0436903449d73748d8ebd)
(k 7 11 0x1012b4a1324569496891140480abd7a615445f942295a21c457c04d15e99339081a1a80afdaa0af76c35923443255e5f9a2d51294458e435a2ad96a4429d8e61863a857e1223b646c70c72ccc248afd5a2be538afa5a5facdda2fc86d7d86a327a568c243430b569e3546a984915388dacddaaf15a2b586262b32b498922af7694f222ad53b1d9315))))))
(br 147
(br 90
(k 7 11 0x125424a3a9b1527c848af32e4a0f1a4b25298a88dd0480ca480b265a3c4b911b8ad2622b3052c053e4f42cc05096a8225079490764c043682ba25074ac465a0df4116278d34789722e48f65c464b03081c6d128383e9671b9e947928b127480b561223e22bd27a1ab13928bd3561226e92a3e22d1)
(br 120
(k 6 9 0x115474534b64951d29b155c9829f0a58e888b364a22ccb29b2b187498aacc13eb914aa6abc92acd9a19265abcc36ac0c668a330daad1)
(k 7 11 0x10911d5ea7424d7a52b04819115e8c14f87f27d66cd196569aa68849a7cd540cf90ba88acd9a35434511354fecd0a1344de284d149a7483846d42cd2760288bad7b2d1031da8a87c96d9a75a7d721a29f60868b35662aa9d30459b348087b84b557b2315e4e99a7684b51357be5aa14e61acc6a9721ec2b6be8b53be62ac9)))
(br 168
(br 134
(br 90
(k 7 12 0x2fcad2ac96b4432caf94acc5995644d2b4baf4264ab6392959896a56975e8e44cd2b47e9a4b43e9731f13e4bdae8234468c4c96a9691948af12b5ea5e8e6f1159d8af32c4bc7e9a12f3715e65d2e52a523e9689752e9a4b44498222d2f1fa084bc7d2d166cb94bfc4ec59b2e562bc59b2e52ed25a1f49130844e5a4b636b341c9e97ea542933116ff58c56c4d2e1731b15665c7de311)
(k 6 10 0x1d6bd17a10a84af55e2b49f518a0a2a611e45696285638a54b522ab17a6a8b92952d42876ac62a29b252832b848499fed5295222664dda2a560afca68b98883464b4d4454af1))
(br 138
(br 124
(k 5 6 0x2bcab056b1c2465eb964a2c568c7918d531d92a7)
(br 99
(k 7 12 0x51d2307191b542b448ad4de49a47290ad91c444ad6a2c4ad91bb4268b519aed3885f304d22b491334c2c9095a45924ad6a1c4a1668c92d6ba4509158861d1d23247113b55a22276aad9a12d4f9bd232c44b60e4eccb95bb56a2da6133430bb41a54eb5649644ed7e5c99a6a89f5a8c329c34ad45886548bb5926d)
(k 7 10 0x3c4668af5aca49da462d4b936b545f96aed24655a52246b57884bd928b4243c4b964ad44b636558b55cbb6563245cbb4649db232468dc442bdda51856d0d2d2fd6b29a4acc5fa22304cd949235c8ae95a66c6cb96492309145b2451849afcc9579b5ab03)))
(br 146
(br 104
(k 5 10 0xf148d4117a2cd9b03024dfe63a5ab3669e23fd6b13075a8f375e9ab09)
(br 94
(k 6 9 0x7d18e850a6a22a3b1e6e31e4709222126eb0feb3508c714188bad56213473fc559d7115f835a7cb32ad2b13e3fd1b5986b55afe46cd1134268e212bf9193f1664bcadfe4b5234dc9bd3c75afe22b5)
(k 7 12 0x6696b134240ff65cad490b9a497f115a865956459d7110968daff2be2684cac76a234966acc5a8b3668a39fecb2bc2ad2395b362615ed584836ad45a8f691966758595597ecd88b1c918b93681ae469f14aaf14abf11b298f152acd9b03)))
(k 7 11 0x12305aaf637014248f8b32ae4622d4a48c91b1c55af56b110f931d0a40cc72ccbd345556681931b44ea6bd2ba0b39ea27535ec456b2d0da335f268866a06f919b018f861c0cd1091b34b55ec06361a2bd84b542ccc719ad1838b33462619a5acac5994963c8e121728dad491a36cd1664b60e156cd91b1e22ed))))
(br 161
(br 138
(br 99
(k 7 10 0xa4ca456be51118251d62768951970388ad45891175afc5342dca5622843d91640ab5aaf1091589e28893b9890394849bb42b4fe53cde57a2e563b53f05694f3b2be635d14ef997b241da7f10997a4c9f2d8b514976ac484ab4a73d89f3e5d723)
(k 7 11 0x2e4f12bc2d6526a849c8d729f0ed95897b25235c8cb09d245da5acac6099a246913056b49949114a52308b56d24a6cade2b305396ac95c896aaab5948bf202b56ac0c608bf4e853b2420dd6bf5c8b92fdaaf9))
(br 146
(k 7 12 0x975a8f63c4b565c0c9699a788cd0bd6acb459bc41ed4e27d062f566b568c4c5e8bf3456a4dc4b566ff1424f95e59b1c31e5a9315e345661eceb5f9859a18e59b35e311061888638c73fda2b113d2fd8e819a3115a817eb13469a1d7116384ba2dff2d0458f74d3ada33712b4e96a275d663c8d7a4ac14e9d5e96ad12fdab09)
(k 7 12 0x28231cb378a47110ff2763e898ff10ac788891d9612126345014453ebd2065e91163abc2562244d11688bd44612b3668bd253032467fc24116bd11665c0dfe5743d9970312a3ab358f115acb417ed12d65a0cb81cb5018f8569a32d89824d8e6897b2384b544b62615d63ad459896ad58ecd889230b959cac19a7b91b1e12ed)))
(br 138
(k 7 11 0x1014c51116aab1115aae44596af11725351129b1348de3490c9247115c91f0b52fe4b3b2125ac8dab0317e3355613b2529c8b5c82ae4abf116c96abe45f8c99680ee45d253964cee3e14af114a76ad4296af598af15f3b45b265f0d088afe4a25b1d4c44465a0935fbb6633b8387c9bc78a4ced029e7645ce61a9e82b4af29e775d98b265e156bf1aa0f6ad539115acf646c7)
(br 134
(br 150
(k 7 11 0x212b112a5ab24649a2d5192588c9809a2f91621bc5793a2cd0a4952e935e8956485e95509325aa22c9751c59bfc3089518cb322d2ec95ad045e95a4cd374b8c9788d126ec72dabd4292225c89166759126920622d2e7d097b4a456b11)
(k 7 10 0x11f4942c4a58e891276a5a764abf08b4e9aac91338e852c7d92c10b12e47faf63a9283ae668527f255fc244f54911681865c0c8baed063e09135afc4ba0688a82d192ad44e4266975c9823256b418f885254a58e89fa66b91662e54b4f3464af1))
(br 142
(k 7 11 0xff2e5da27cff2fd56cd0bf2e53a789821da7f22ceb66cfc4dd0227eab4ded64de462ad0909f2ce6e4cd722672522c6155b362222c1dc9755cfc6596625d56cd12ec17faf411155af65a2f53a608b32e4bf266ab66be42b50a4dde214255ccd9a49478ccd238488b2ac928bd304ad33693237f8614e42b4a12c65a3b672851425989555b360ec7)
(br 146
(k 7 12 0x16a66afc4b5aa4e9e2669415ac0c5e99a788cd2d4505665056af168c4c5e82ce074f2fc5a54a63b456a40c59b4427c9381ae45f8344fe30cfd66ff27eab2669f8ab91b1d9a07d81a7f3d15e6393f59b35e31117e1571166891afdaa17eb517ed58181ed62b516ad5688589a29f9ec8897e2d5a29715668c8d7b09)
(k 7 11 0x7c93391c44899131039cc7e0217a81c8e12d5059b44c766a12ed206345f20ed35692c70bf2d5aad1292bd8484bd4cd10ab6abe45a87b15ecb6ac0e3e2d476b342d4c250612bd1aa355e2d1898d115e14e8563af42bc68acc5e9f2ab428ab2ccaf4ab345e84baf5037f89ea6ecd1970363ad6232d)))))))))
(br 147
(br 90
(br 79
(br 63
(k 6 11 0x20e8b1671b0bd8083daf61219b612b4d1888a54051526a68c463640cc134418491819a2cd9499468892acd7a9d0a530e2a26492a945ae6b1166bc45686b51907295161071959aa12b4f6d5)
(k 7 12 0x1aa7b46c8b25a4b6522f6024b62a334bd3a9620b659c4490bb4405119f9672d456e66524a356422065ec6e0214290b562a26b6b84cf49092d89a123c62b2b1e26aa1225b1b0b14a88f30bae22d112176859af65a8a88b45494cb4ed07d3d9353b516d583844e4a84a2b5922aa54d4ed9585ec952d41c3565b091292c4208fa6196c45a271))
(br 94
(k 7 9 0xc33facc3d9620fecb61a5c578571fd671b07f4b8a711238abcf629d1607fa0a5f2559a745095e4250120284b2d2e247011130953b5412ea5abcf605ba3a9b1312f9f8b1a6c241eca505b1fa266e4bc45968f)
(br 104
(k 4 7 0x206a36aa949683f87f20cae1fc8f31cb546b1)
(br 89
(k 6 10 0x4242bc465acb111968264952bcb682133014565e24411b26a44af2d07f4ab34f6c9111a9857c565ea5034c443c62ac9294fec3)
(k 7 12 0xa50994f4ed29596d507f789722b5aac30274d5afbb6268895557e2ac903da5d961ed4a15e8da0ccb101969ed924b5620a5479013c5094852ecb0ad22592a36a8224788896a9fd96976193519b410f6a509d96b242b4de32cfec311e30cc918665d7cfe578af37b55170319644d1145440cf6a70553d85f34a8d9224a1478aa3e56cb5889715a329fd8695)))))
(br 100
(k 7 11 0x13b57c846594e80b042155e4053b2d11b418a545841d14f65e8a5227457c83fc4566cd065abe4283bb415eed908a3688c313aaf7c8969413dabe0e1861273b1ec8b57be60212d7ca9a2f8fea320290865c869a839f2af81b545293a5686aab5da6184bd5aa730d2a2bb2f29cc3598b3048d3daaaf172ad13a3d857b549d2b516a71726ab0df315)
(br 120
(k 7 10 0x146c11960933f8b6cb95ac495a426092161895ae495b063aa513e5898613e59b04c38eab440d5e40cb35282dabc4cae44962252acc2566a528d1609112970929252b45667f4fb3483a560f67f81898a64989034ba0481ac596206206a54fa8d86d5)
(br 80
(k 7 12 0x12b9f9f2d53ac121a09f3252131d5e8bd6aa7432e422f4a58eb046088f23a889fd7a3053e24a9aa228e94a7f27d66cd08a946d53b57223aa5608b366859a7446c9d8eb0459b357b23166769a2568c36a81fd3eaf1293facd9a354479aa4dcd53f859c6c83b55d6cd0b324caa29c55758b323a7c9aa933fa757b2d)
(k 6 9 0x40e3675ae4c117259b3459901424f6445018d84c9a29f75af4569aa2bc68acd9a2cccd1a29d0d16693a5b1663453a6d0b13453a7f1662ccca399aa2c47cb45014ebad7b2d)))))
(br 154
(br 63
(br 90
(br 106
(k 7 12 0x1a22853e8332c4b838a645392e80a257a2658e0834cc1cad14e89458a7294976892c4c93e27c2fe36976184baf4d113253b1c50a0e6895a9f3d98478a0227c8b8391b3361a1432540420d3ef11634894b2181853a243d996912848b0a748a7e2b3d08fa25e21159da2602107034593e44da2a3)
(br 97
(k 7 12 0x46ccb52c80a2246e962cc51a26064a51b8a95c12e4fb0446e9681a2a919e880c0d46166ed3244faf4c21c44b94a89034acc9796a4622650c93b4bd4a8c14f93f4cb1c12e59c45222fd3252a2a46e1af1)
(br 79
(k 7 12 0x115abc6c4ca0c6891b3b495a36bd5988da84654ac50c1c5eb4431d32ad3d9842655a195422b55f4dc8da2b4b45894d2d2b2b2abc6d663b460a949941cf4329e24dc653d8f127f6b4595d132ad14a8326e7b9d8bd3463711078a95a2a3)
(k 7 11 0xcb1127f996c710d68a0619b373c622a52363c478cfe2a4b61a4ed3726f1b88b24224751c48dcf4508e244c451e2558ebd024b1178b3566222cd68865a54838f6c74c866bc445b1c668a5254ca47865639ec658955991b4ac8b5195d921feb322c5995c4f51e63a367b5ed9420e8b1ecaeb2d8e41d0144459889b4a961325f1d48b7899a23d2f0d648af20663a9c9720e8b1824bb2c8da1a2bacd7b41))))
(br 100
(k 7 11 0xaf31cf71115e63c8480b04ed0af8381b57ea320e264da3eabcad81b543555e0a7a5a5453986a56081ec8b46eca61a95e30d14a1ab5f5689ea94d507b8198e45ab54e1e2a52be29d8e60ab586246ad25446d66af15e5395ac776c5422d5e3e60e2b45693252abcb3868af166ed8a8ad14abf0ad29516af2ce22cd)
(br 120
(k 6 9 0x6187d13f1d14e689870d60a9441d5e494832544292a4ae4a68acd3e11141d16af10d68afc68acd4acd14a0a333606a50f6a15f87b454a517e66c1d5ed5)
(br 95
(k 7 10 0x4c88161ab40f6af28532cd22a68841b45821bc88a1ad166a9440d460f696a6484a2a66a049156868a14913354a24c689ed42d514a205666384cc243d9d6855787b126b321aa509bc263a6a9113da859abd)
(k 7 9 0x52b048499a1670929d82bd0d16695a27c6aa646a8d584b44889a2cd5ecb43558e22aa5608264d563ab4222c74f83dc1daaaf1fe3fc814f94ab3668459970918e8d91d40432d2f099bb047f98e6a92b1ecb39191d09f959a30913f299a3119bb357aa1)))))
(br 49
(br 90
(br 120
(k 7 11 0x13e750d581a222962a44489a69b4889866484fc454a09f81a2a6114d449a2a36a9f41f4ea6184199691424b34c9924041ad2227e7b3e87d44c0c638509f53f156acf43096614f4c94b2581a12166c92948da3e9f88b34618b32fc4492e594c92b0895194e4bc7d9253d2b23ed10d2bf1864f97e7529c5f94e61a254b0d)
(br 138
(k 6 9 0xc73548991350a565f8c7226a7a448d98e896192b225922441853ea16acb45999228c47a36a517eed4f8c712250a7dab23)
(br 129
(k 7 11 0x9107b308eaa113e7d09130652304918087b3045ea5cea6513f56cf61eca592a3f4f2be8f9824fd6346d3b2128d86ae3e435b9b9012c6afc86473d13e182a31829f3a8c32b1325288525d8630460a949da6506bf07b63a1a6694a12d2f95cc764890a3c8b14e7b5e8971464b9165fc3432d1656d464bcb58650501425aa89)
(k 7 11 0x14b1f21b110849a50a3d8ea30d12bd1921ed7a8f21a2f612d505ecfceb808609ac3e9852b17ad1898a52fc47da25fa5c3452ea707d75986235d09f1a325898449c43549f96a4425d7a52b445f95e4f89f599861a142bd21a63a6425d12d5848a78d189cb44b99223c75b1d322b71b4fd0622cd))))
(br 94
(k 7 10 0x225970920691b04639662ce46cd15e2bc86a9d82222af66b242153e26493578af2cc3990a9f24621b2595a4d9abf25a215920b6bf1a32d0b6a1142215a240acc88b259a484242d1598ff53c8c53b25820614293244a7c44844a64d13289bafd2f40acdd697)
(br 102
(k 6 11 0x1261fe68a465a0d13b6369f29542444a578992b30993554227c99256937884c98495a4d92af07b4c822a5b1b5272b09f369ed4224ceb1e29921a78b454abf)
(k 7 10 0x16629d82c917e43430cbf5195f1564bb430cbf7889ea9c78b0c8a8af30de30d648f117e27de31d12630c3ea4ca76488528c9329de30d60a945092e5282254af108ad7e3ec951865bc41f5e2508a73c54a3c4898a78ad7d22c95787b1214292b8492b2075b78a8c242809a2a3428af2068aa8de2a50af31ca37888ea2aa342a857ed5))))
(br 90
(br 136
(k 7 12 0x20ea51f44f9874d0ae4798e0db030ae7faccc74c81369ec75589522cb331d862aaa1a6ebf3453f2d0c327cc2116c341c4fb452e20f698190723e8978c344b883b1d322cd4a2cc63c1d56cd0c20ae85186ba14e47a247d13e3da960623c8b25a8d9ed9abd)
(br 81
(k 6 10 0x81a943449f529f425c1b4cb034c9932d13240c1ad3ef15283d96d296063497c8f116af64c3412e956197e2fd3eed)
(br 48
(k 7 11 0x21a96a7c4b87faccc7558bf4fbb41ec57aad8e68855906411da9122a7593b44e0e252a0c1eda5461a7d4fb542ac44a9d8e29da229c97122af59b245f99a508b319a869ed5e2432d434cd81a64225561f53e080afcaa66a64f6bd)
(k 7 13 0x14a4c97a40daa2f53e6b087599562f53e75078c1d039492d116bd25b13808bd0d52f626d105292f03358f6bf07b22cab5ec1e421da66a5b138487b2ac952f45e95eb322c84a5a2ade34f1e294c1c9ba962bccba098278cac3c54e4f91f4bb461b531072257a10ec92f4358ed2f512ab4a8b323c5999a30d7a89528671b48191b30d128b4c81551b8697a8910a3fd0d5eb454e4b))))
(br 102
(br 85
(k 7 13 0x89a4c86909506268f9d41e3531666116677868778a85468278c7c969e33388d3c528a58f8b317a4cad24898f13295fe2f51e5a48a9f26157cac638bd31c4c9662658f512271196888ccc99122ed6490d2cc88b1de3070a159907127115e8996388aa233f2cd22bf)
(k 6 8 0x24c1b4bd22ac749afc12699222d15fa945097a18eed648f152acc2f43da64a55f841d8e99295e244c95c35114544c9848a8a586a2592af))
(k 7 11 0x2cde241cb329d2229d82c910d098a558f1564bb4788488a32bde30d6485097e78c744998653847ea2d11a29329de30d60a94488a56181f4d7032857e19250a9c4352d488914b483bc53245542ab63841de2c725a788a78aa1ac92062658e264c2bf57b5424d7e41ceb2467592d13f89c860ec715624d5ebf15ec9428930a786b2582bd)))))
(br 63
(br 168
(br 90
(br 134
(k 7 11 0xc35ea5c5ea644c8c75884bd65aa1129925d7a4b1414c89f25d7a4dd332b33d6a9bc18e8932d325893b4b51f32daa2cc95a5d7aff13b4295e2cc975e9214a53d4ad96ed0bf30c41a7c3549f42a8e7622cf18f8459674b3c55e1ec9f0cac35ea946387b5289712e7b5e86591b3db1d6226478a9459a5d8624a5063e9bd6c3da0e52cec4bc6d3f11)
(br 94
(k 6 8 0x97247251fe195da92c4c4b966918bf9287d2967b010ff90a4a0967b91c246196623cff46d2e1163dcfd9a31c96c6ebb11)
(k 7 11 0xa545491a22529fe7687d2b5aa0a53b54256b36569f14925ac38892b236c3769211e3152369699b11649254a47f8cd78c452b10a8ac854ab30cd4c92d5892d64901425076a907425da27cb12361ee46d516248bb448b262a3b44fb348a89927d9a6d15a7689927d9b491da4ee2b2116220f3b4fd3e1163dc1d335d88b1c589255299214d22e4307425aad1)))
(br 106
(k 7 12 0x2c4bd0af669a248491c558e484cd5ea846598622a36ac4ad6391b31da2f11a211f56cb60615e56c7df22941f606af14581ab6421870315e56be45894e29d5ac78ab244fc9dd7c578a50d699519b60621aa507b4cabc52896c0d32a37c88da9484886a4299324a581a36a3688933357a11b3da644c90d45526b121248932ad2858ebf)
(br 94
(k 7 10 0x2cced163250b1328f2264d12cd9b2d1da444c73365a1d691b1c6391151e6ecd92a84848a586899a3e95c3452c6d5e264a12467ca4d8e424599f2284f71116652c359abf12d808ff40e4212e5521452b3622c9)
(br 102
(k 6 10 0x4a4ff59a8412b76a85666091156a7c5155a092b1cf6bf21af157a642228ab1cf956888a2b033e55e3b566c90c9222f10ff50bb5661e2af19278accbf819a22ca3dafe1a10d68afdf2a5)
(k 7 11 0xfa61afc30cdac93c40cad16085f986d1305e30d03aa649691b4466eb12957e0f62fcc72592631e22b1222a5788a114a30c30cb6c758bc452afca49f228cc76190322cc753b262aad0c75f88a91542b1d6221abf689071662c4ad63c5592ed)))))
(br 138
(br 120
(k 6 9 0x5a95a8b649aa61c84256b564892a75624852b52acc445622559214e45b246194eb1568b129cad19645a85aac7)
(k 7 10 0xc32c4d503b53ecd94856ac58e12691b1daaa1186186f9528a53b4819f29d0934e89d76b1d62277030a1498f6c76aafc908b1818c327cae206b14e845c44ed30c2ea46768ae9eccb88ac58e19645c0c948a12c49196a46c76aad4599f227606958a7919214ac5ac0e5208b5ac0daa15a4ad62ed13a4aad4a722d8ec9))
(br 106
(k 6 10 0x5f997030eb9685a8f6c73e6470725a3456a12d7fa7ec778c4c96857bc4b52fe4a3ac5fa7ebd91c244f98e0a54fad4af818b5091a7d6b0113d52c0e76206b53c4c9458bd325d6192af27e4bad59721)
(br 118
(k 6 9 0x84af45789bc44256ff91c2566cd22231ccd84afcc92260f7234ae124a4bd09927d9aaeb1e2257642b5)
(br 102
(k 7 12 0x17b2d063a656a52a5b110d12cd4a3fd7b250c75a859c4592246c74dd7b41226246bd84889af64a0b32fe7f250997899248d6b45099132ad639662b4b34a9a24dcc75ecb6227b1661a3254457a4045ecb43fd664dd7b25508638bd7fc9430ca41ec56a2cca20e8b12a7b63c456a9f0b38899241c52c457ef9)
(br 146
(k 7 8 0x9768c4427c9788b0c5f87b63a648187b48d116382e9094e9eda2b122295a4281894bc503445a2a50d28487d26e91c258e256425a29d4b89d28a264a163c44638eb4ec257e12ebf2069d0f691b1c618c31a5664bbfd6abd)
(k 7 11 0x1373fcaf24240c8588842c45922cb0950b1c8fa261a545908d12fc48ecaa184a7422691b1e825888fa136b51c5998f235e90394863c0c4e98f01648bd40d097f863d7465865ac4bd3288b2f459b2dfe1eccb63c0e22b5)))))))
(br 118
(k 7 9 0xb92f42128acad2616d66bf0d15f85f3fcc92fd66cd09d22ab14993e2c4993d82fc955894f1564b1c21ca763818f15446ba7b4f85293e65a0c20d3765a1c4b61244e42274c78aa227b59890c25112230745516b5)
(br 102
(k 6 11 0x2f4b524a498935c96ac705aa647ca950642452c44639f31549afc6a830c452522ac924aa522ad58183dc448ab548ab258e4457aaf12d888932764a2d54a25b134445ac5592b3)
(br 106
(k 7 11 0x12378ca490d744857e4856a9d2f44e96a44de2127238485794a4eafc4ebc49190352ad6434d1422429d15e40d3b095f85094a3453abf7889f07b57b1cd10f645c0cbd5ac941ed5e5aa4217e5ac8c5f8935796b218385ab462617eaf17eb118e819239088b68ad6132d057a858e5c849abc63a9d9213b3b0af9d8af276562750963a4c639ed7e2bc970bf41857a74f6c71d648cf69f13e3c6b264a2d6b15)
(br 94
(k 6 7 0x3c90ac706f3fd165fa7491a4218e7b18e225fe8b88ad4968b34e8930b188abc49a757e22681a227b1fe88a2d6b25)
(k 7 11 0xf9049b1d4224ab324a8312995a4d7eb1172788f14ea9484a066189d4c868a0c68a067b589035284bb455d88923444242b94f84f8f69d59a944e85d4452363ac42ccc7a6b262a0ae7f9a263c4488b0c40d8e40dfe48503948b306565c0cc788a6432e0627c889eda206d418951b4f71163ac42bd662cdfe07b81c44525231563b265ab5))))))))))))
(br 117
(br 128
(br 90
(br 94
(br 134
(k 7 11 0x1ad3351c4d8895bcfc3586b9fa6f250b79fc4c2fe8e88838d04a54453f0635797f474d81c53737d05531b29e2dc9b9f82751a8308d30a6c4fd367b5f9094fc18536a74fc8c0de61a08a8d06221169f89fa8d05520c29f9a85065aa89f51b1f)
(br 154
(k 5 7 0x44d1f14f09246224a78989f98438a363e11b13112a984aac13e97c4eb213f133e8892a612c7)
(k 7 12 0x27e8925ec94d89f93c6c9c9399193d07d9c87d46d46365753f27e63aba7d23663ce49fcf64f0524631e224dd032360e2ab88d4d1a13f91a3eab2a65052f1674754eda54d9b1b4d82cc978d98f472831f113a0a22a79389d0899faad6f2d1564f8b74e89f3582094a71116a95388d2867a0c741aa4b75f93f13e5fa7f1b12f5067ea9a753725)))
(br 134
(br 88
(k 5 6 0x2368f85b32e469b065c264688aa496a6e8990332e46b7)
(k 7 12 0x9b2dc4d9524a48da3e9f92354c449188544c35c0e7e8fcd53e504a92469f5b9d423ef11125fc0cc627d1119647c855fd05520ce752bccb4d96e9909b3d93f44d1b14f230a32e66a4dc7d3ea51565793e22281a9c9f2be9e4b53520657ca582166af26635cfd964d4af1671126644460a133535c0d7e16178a5a14a8ba889b2fd3f3544413ebf5cd063e8d))
(br 129
(k 7 13 0x64a6cb724f1112388cf4135ad89ad6d4346ca45ae524e97e9912794ac44d89b4eb263e2fca3848cd5439fa4f2909f2c466a36be56d075ba4e8f26a264b127e4ec788cb42fd1a1ac4f9934f28296c9e221365fa345fa647893aa50a0a7536c98fc944b5234f8b9173114685ba754a4b56231c5ba759315)
(k 7 11 0x24635cb51f0852be0a46b048f91ab909f3a94a235119287d17e65a366aa912f49e7a4a4ab264c996911294c9668a3a348dca42ae8e26d272ec1492a9496a4ac924a4f525668ab96c467e27c97a4f3d4b47895624f3d41d728d9aacc4b53258844a0f2d648aecb4cd889054442760a96a642252e4eb241f49d1973d8282aa9e5ab193911057c151138a7c49e5a9907d9695ec99a84fb34992c552c7))))
(br 94
(br 130
(k 7 12 0x194ab236af07f2c4a793b1c12f45cd62631e468d8812e51b0714f94ec793ce49192324e262473f44e861cd6e27c31ed6f913e37d4ca3cfe4e26296c4c8681fc83c0c967f230de4fd3625cff1b09f26ea627d134586f24cb74b5314c9554f54e27e4b27a8a749f93789827c6f8ea7447542c793826d3e474ff5d8d88318f2346c4486393a9f418a537c9d4ec1)
(br 150
(br 78
(k 6 10 0x1fc9b192918a793864cfd363256e9524224c9fc8c49ea69fade3b550931bcbf509920b32fcd2a13f855d3cbf3889faacbf236a1236c94d90d4fd0349d6f25)
(k 7 10 0x142b7142bf12e5b994304979422151f4fb353609fa9a5e4f1b0854d93e3357e195093352f0d12e1628d15e9b4289b116711169366aac4594e9286f444556be9732424acd50d44fe3044f94e3a85393e7145a166a2c4a73241169323a7f66a864ec7))
(br 100
(k 5 7 0x48e071f11f4592f9989b16e4da764b2130488891951a0a6e364444dc7c4dc6e4acd)
(br 95
(br 132
(k 5 7 0x48d1d1378e8234fe35aa647350fe10235cbd5229ea91fc9fa76460fe970fe5ba7441aa66f25)
(k 7 12 0x23aa890d8daa447ea22a636cd0436a31baaa742dc234de5bc351daa90d4754a2bd210b93091aa99accc13f1d5490d2bb3590a64579214284190caf28e9b95191951a0c6d522dc40a6c46aa49b9fd9a2844fd474beaa91a821cc9b0c28328e8f94ef6a913f81adc4d8e23f91b23ea39bcb70b986a072346d453b25))
(br 145
(k 7 11 0x5ca1b5146c5b93f0913ecd1364fb045461a1370913e81a7f5192a744f84fc6c3064e54b1e3a21246cc73b936a92129d3364aa1020e7f25485094e8932661373f92a759a13a84a3e77109449364f27c44a3621612504f94e9bd52ab133909354351b54886d447d4cd2566890c742351f99a830d11fa8c953a4dcafc3525054a4c6b2249b97cd61297)
(k 7 10 0x2946516f252a24764e3056f3d10924a9d23a92b351a5b884a4b2f1131f2c2a7935449bd5223f3523f2527444e6b0923e2163a23f3923f510891d627099a91f92aa44fc4f6a31b3a88d26d0a27f1f92b3682ab))))))
(br 102
(br 100
(k 6 10 0x2dd37251725596e8b172294a128c9b5f89f97e9b13390a2a92a756f0317223e9b55888d1495081a7667155bbe45c956c724293a3649d1346e824f497a6c46afe4ab3)
(k 7 10 0x92acca0a4a609414957323093c9566f115223488aa64abf246435e2136f1599032065083f8d703a891f26f0344553255fa944458e2228fbe51a2cd36030cfc75a0c7c4bd663e58e93047e36998779f9d6831154aac26755455f24960613fa0c449310d2ccf94e845d7d4f4fd2b2d55892a4281ca490a1a92a94869250ee65a2e7f1d78826e06445533321a1673781c957eb7))
(br 82
(k 7 13 0xa70a74b81e5268d5355211af94e84693b255f827cfa5394f45cd5e209ec552e1f3512dd3a53d5323042c8d030a327ca79ac7e9ef113a274a9998f14cafe1a45448d1b86bc47ca1a9d82ae47885b937332fc06b45cd63e4d49b9188fa6d4e23f351365fc7666f18683fc3413b277c91b86a9e0ac11f23e429e9d81879275f3250da4e8f146a2e2ac9)
(br 130
(k 7 9 0x455f24eb2c2653ac713e9387d4356e2c49312386891c55f2b74e842acd0d11622df31506b4d56646e1af146ae42ccc7968932c47f11692be53ac911d5b87cadd3a4d42be2693add1a26c214834fa754ec1)
(k 7 11 0x2dc63891c0e12b11161fd8e2c49b1728d2de061dd0331c4d96f2516e8b7cb242dcf15c85bc2447562f16085f9741dca7a7a9f9189f5fa348a892d05e25fadc46b0453431cca5fc74639095fd055232cbf4d915246f1206bf5bac53b0d))))))
(br 138
(br 100
(br 90
(k 6 11 0x1113c4354f137857578f14bc235e2af9aacc4a88d88c5c5465a7a88d8888d57b1c88c0c78a2e6389581a745b89b2de2e11941abe0611a8f08d41abd8eb1)
(br 139
(br 78
(k 5 7 0x8d12a9b2dc579624c51a2bd362c56f0311a4d8952e656928af162579fc2bd069b2de7af9)
(k 7 10 0x31c2559a6f136ab2dc478ab28c8b2f92aad15a26ccb102639e28346abc978b72e4c77c8b9166c70f144a72af46a4c4f6a2568c72dc8d8ad639e2b30be928f10c744bd506af46846abcad7c89b28c8b15a5284a69f4b27b5f50acc9a94fa88ad4c53dafabdaa7f0fe255365b89b0feb34686d234569854623c23d5a7f08324551185ea8d638d529463861408f952a355eb1))
(br 69
(k 7 11 0x3e4de568f95b9fc4489d224de18e8d3549ea92f93fd7c3c4cd172ad908b9818ab2e5f31f063a760a2b4568af46a4c4da75f32f11a5696e25e9305746eca6a9fd6607f5995e8d0fead12a568b94ec158e2e42bebe37b560619a6f1aa7f2dc639aaaf2b4b91729d2adf34f)
(k 7 9 0x5bcac3555e4ad3af913a5b850b543e5069d57c0c2757222446a4c3e5069d578cd27556c71aa6695a126d55786d204aac853a354cd0af418b75ca75f21aa20d1a56abc908819f28346a758e610d55995e5b8b331c8198e445f2af46903668b331c31cd5a7c0c639aaf93f83b8ab63a852104d9bd5e8fc0d3b25))))
(br 88
(br 90
(k 7 10 0x889c4b716e49d1e57a544257e65aa42dca965c5c2668fa0d5223caf658f532d6f0d0d52748f106af6584e92d949c448e3e835fc0c184ba9186d4b62211e4f94f2d11e9d9395d13a20d424b26653c8e324347d09688c247aa231b5487aa3caf17e1ed5f47197231554f6127ac451ac7)
(br 139
(k 6 9 0xcb0634789523d2611e93a7b1c5b8275268d49d8e16e9d0fe4fb1e46a10be24d5e54972ab096ab5272a486a358e2dd72f1)
(br 132
(k 7 10 0x46c11154bc5962dc25d668d5c859ab4549729d5fcac266958c6bfa382a50abf91c3482a46445235fc0c96a4628f1b4ad2317e4ade252647433f9231aaf15494d09389cbd238c911133a692b88a474f105127233f82ea0c7b5786118d7f4715e7a841a468f49cbd1ac7)
(br 83
(k 6 9 0x49c788b932c9f91c3448d72f908f469730308d1ea835783e95a46d751b09f13f5faecb64e19c731fc3d8af49a468d2ae9ec7)
(k 7 11 0xbf3e43c5962a57f2b13a2dd195789d5fc0c8c87ac655e48c389964a449a3d07194eb1c7c8a13c4bf9592d464549294eafe0648cf109d91c658e13e27c46c0c57be60a78ae49189d8289b27ca978b2c23cb62be930e631a7d421268f126af46823652af55b1c7c98e548f94e8b75cafe9e7d)))))
(br 106
(br 92
(k 5 11 0x122a8a35f2818794f9255488d849172a454a7d4f230f993884a05033e51b05)
(br 99
(br 84
(k 6 11 0x20653996499565a84999653d451a275432309d419962349d9296a49d4e20c872ac81a3448d2fa8a4c20e068184c645782629aa34feaf32c979573b94d46a4e12f1)
(k 7 12 0x818286f206320de71232814688d0de14e8d20d03195788d25a4655e7155a7411a9d25e92a9e9311aa73786f12792a9e9323278a04fe0ee9d2344cdf3195591923446a9c2328d37943465027f57a843c4a1234be8993a0c28d0af40bc445a84fe2bd4ead0c63c491468ab107aea7484a1a435128ca9ce2b5))
(k 6 10 0x45d2520659ad425ea98c8959c60a46505508a97882ce8ea111a52a9c105a3c0d1a52905213194fa755e06b48a32829e28b14a3c51ab32a56acb)))
(br 102
(k 6 10 0x868712ddf24d446c5d0d25e8fbe526ab1265688893a8d5c8a912f53d26c75582e49d7cd3c275731729eab5bc8c4091a88891adcab7c88e91ab7296662351113aa592afc4354ab5)
(br 92
(k 7 10 0x13d26a2bdf281d3e0a8d08ba1a81a356aa51525b845d2388a3e57d351aad05351aa9528446128d56888a3427d462351623552a57889396e7d16ead0af539271e32f1223792b57d3d164bc27ebe9acae128d82a4c8295224c7c8f9489e3234684fad4bf17f212428684fa4d5954bc54a3c44f89f5fca45097ef92064ad277cc156e9d)
(k 7 10 0x1167f29e22f10813fa844594e8d09aa230909588984a746aac18eab998b713a88a7c2a53e5ba04888fe8d84afc82a22112af469050de91a342327182845cd51a234a949d4388a9d3e223031a49f1521528f12a45abd968d5b88f4344bd6648a74435034eafd4ab5))))))
(br 88
(br 130
(br 163
(br 132
(k 6 8 0x2dc5463695acc1fe470308324e4644c9cc6ca4c8ea2c715e4ad23af897c4c63c8d1ba891b48d362565f18ea127e8d89d91d44febd)
(k 7 12 0x24ec709d31d7e2069d31cfe4ad1b57d3c50c63c9c5f88d63a465a48d432dc2f441b1cff272062fd6649c659067f63883106bf5ed453a40c5facc46a4ec718e2bd1a5bc35e29908dacd03091a26f1a8b1cc13f91b57a9c4ad5e17c41abd2a2acaf1565392315e5fc6ea28d13d4ad3925e364ae2291a6c53c9d7a48c5f9eb5149d8eb5))
(br 148
(k 7 11 0x93b1c31e5a78a446389f5b8b731cf918f2d18f513c69e9d2224996e27c3fa4ec70c793a4cb74e90331de29908d638c778982a716e2dd2a2469b4641cd3eb7868bf2860da735bcfc4793f27819110aed3e2223d93191114f91153c9d8eb5)
(k 7 11 0xc716e9d13e24d2763bc48d8c79692748d1b1f26489363cb52213e49c7f63997514e90327c91b1de34f2322332f4992b8893726f2b5bc2448d7e46d1148c1cd1e3eadd3e48d272228d6392b13f235ead48c88198231d0396d3e4618f234de3614f91c0c60be64ea7)))
(br 134
(br 140
(br 143
(k 6 9 0xab26c52a9c2144e952f52944fad506bf0a95284f94a834e96acb04fdad0a27c504c2bf7a96a16b453e4252b54f91754d454ac1)
(k 7 10 0x5a9a33b48d170f140e462a6a5cb62ea72a6a5b2c2d4c718cb7478b75f87522e479a2853544e982a53fcdc5a98240c5fcdc5a87aa4cb7a5c5e5b290b722220d26c732cfe28b112dccb0f546906918a7ad622c7478a5196106c75ac445aadd5e02a56a8788a0c968b7296062a4637acdd7f33))
(br 91
(k 6 8 0x9d304a90254ff479189d294478fe9599bc44b5034e94a4b5234ddeabf0af4a93e123a4a6e735f8af0d654a3d96b5)
(br 84
(k 7 10 0x3d57f370cb7897f2b08d196f13f81f57b512834516a429497ac257f2311e2a27f2128f4686aabc8f5585364648e228f5a8659fc445968f788a3a6f414ad1d141308a0c255146c8ca0aa248e93115fccc468a29847d5594950446cdd7e20c87111a0c6d6a282c10a74ab2c8dad5e31f)
(br 77
(k 7 9 0xd14bcb46092f23123247471331f0a51d6da48d11296a33341afca097d11b519694a4ad33095af6835112e51d33818bd32ea32d8889504fa3c0c57d455463e9791ad45291f4a8835f8b54cc5ac7d96f1)
(k 7 11 0x9d2f52d040d064b4e84b445ea52afc49888b1cea4e94af11416093d16b41788f52d44992ba0ccc8ea573d84899a8f1714b2b15e295831f9c818e75a3c24f91261d4b53d68f41123119682f61242425d7a65c8d3a751824e9e2a50a3afd3af50ab2963e0e64bd1dea3d441abd234458e23eab29c1ea7ba3abc3d68e975ead6a28d)))))
(br 122
(br 132
(k 6 11 0x9bc5d1b16f2d12a2d49d25c4b9fd7a26c9d17e976887f2929fafd53230c70bab511a54aae2e2069b1314e87f5ea9a46aa6462f52388959153acaa63333055a6c2d57a2d51168a34b78ba373d)
(br 136
(k 6 11 0x23e999339faf64618f338caa429b234a91b5495f2468fd14468735753654cfc9fc9d1b689274f4a8a358e1571f46c63c9c4f9568dc8d7ab5)
(br 129
(k 7 10 0x11f48c48d3a48d6b2900fed14ea8412a913f841b1d5ec914218c735bad62e3e49513a28c9b29d6ad18fcb40b27ca4c4992d57506c96390211e5fa755245c4fa6e31c9f4b62e9d2d6520a93994540841a52614eafc9bb063f19)
(k 6 10 0x23a197338caa49b992c11562342de6e55b25224e8c960864c6424c7da593a42a34a392664c9d8f2d22e046b46a293ad6528e8b331c5998e2dd2b1713a4b8fe2151a93b465b07))))
(br 106
(k 7 12 0x63a2e68cb42a4b54b58e5152d68c648c88bb1e5af10faa68b59e91f09b64c5e5a2d4689921352e0c33347d069d2b46896a78a3f4d068d453a78851906d15acf40e2275067f47da32d8cc0c4ad438e8812a496926c725ad18c83f91ea926d1991881c8c2f45f1fe474d4b68f09)
(br 142
(k 6 9 0x222c72744cd8ef11a24443454288ccd8f0913e4d8954697ec113a608bf4de1215f9ba87094466628aa93041a32d83a763ebd0c15384088141b04f18b88faa5a2a5)
(k 7 11 0x63957170972fd8e14e8d55c4491a2244523247654689d12f4bd15370918e325a24cd1f0ba648539b56f293460645cb72329196f330b78bd1e122bcada7c81847cce569511a20ca7488af27c938e246a9cda28f4349d2ac71562ad1a27eab46d3693af423d1a0e241afc9fa18a74ce3229d4793b4622b5))))))
(br 83
(br 143
(br 94
(k 7 13 0x22686a7426611a54a26721868a45c9fa89be1a4351b26a4fd1622b521a046d461ab516aa98b94109d7a9a3252d607371114368a3e6723d45493b250d15a982236a30d81c8c16ad15143f91a9387cc9c8d68a76062d4c115146c4c469e44d56a4d55f4bb461b2d)
(k 6 10 0x11703c51b0d56ae426af1868f9274a17a88190386c6486bc54ac1046c3445c45a21a28d08cc6da3114f892a3278c0c22cd18c8afaa245b451a26c60c653f0d528871bc9f1514b62e4fb45aab5))
(br 148
(k 7 12 0x4e94ab320ab921a26c20d3e9d13909d4fc9df286a06a582b044e9961134365a82a44f122649e0a9d63972d50d131e221aa5bcb61a31c529aa1e31140cf546c5c6ac9cb74784662ea55782dcd64dc348ca231b2067a863cb623170910d2d18889b22281c660a444d17ac9d3eb5)
(br 158
(br 139
(k 7 9 0xa53542f65a1a23e6a2bd4e8a52b4d58ca3414a3e56ec17a84ea341cd3ab70f56387ac0d3a7f5e893c8493cb5aaa11722dc5baf53a0854fa358eab0d14654a1a3255e9411ead119657a946595ed509b30839add8213c349ea8d68af61a0b73c9a2bd8495146c8cabf334b622b5)
(br 147
(k 6 9 0xf52d4a52f42de0614ac17c98e3040da20b1cdf4f1161823c9bc7f63d7d7a15a793c49117a4696e9d2069aad481879294a7c8df2214a59ab053f05)
(k 7 11 0x1e34f11a8883faf60a0fe46c3496c169ec720a5449d3061a122689830d9684b4d242c35e29f0d526a20b354baf55e182639055e9fe6e18305294d5142bd14148e1a82830af6228d111688b54157a9b14a445053558e35427d6b1168c669f1b04857a7f17a2d51eb79b89bc942d4c152c645a9822e4b5136c14f84ed45355ec8e9f03)))
(k 7 14 0x1192331d11996b5430542558c18cbd47aa3a45cd11ea3c4b565846aa52657b1daa14f63c8c7a8a13f95f175ec24569ea45cd131d6a29f2315ea7cb57b110a55a860a95ea0de88837a36474f2bd7b0322e32cc1196b7788b71e25a8b7bfc5d1e0bd9bb1c3398e16a6097a67232304bd2d4a9235eac7378c1222bd3fc5ebe088a349b5e94ab54655e48c5b94a46bc41bd7a6aad463aae9f0d))))
(br 78
(br 143
(br 134
(k 7 12 0x17e9917ea517ebd2820d15ad0606789419692530448e522469fa0ad49296ab91417aaf42fe0678a96a28d19a304b53c54a515510d1accb42acb59f9a3415ea6c474f92357e27c609a31d3e48d9191d788f92345c8b95f9d40c2995f8bf0de45af557451725e8246b5a66a2795fc9682a911a528835f8f90bf9b8f927d06a560852ad59719)
(br 129
(k 7 11 0x1a2c91a27caf42fe522fcf13264209b64ab44fafcbd96b34648a324678a94c91529f5f868a947889b68b2468d056a17f3712e688d14d8b5a0c9b5fd045155226c9f25ea3235ec9460941264a55f8a2c8c4695e1fca8a357e34537415ebd43fa428c93627a92bc41848141c6490a321de5a12e9b92b255e48c25d432d5e8688d14dc9468c656ad5)
(k 6 11 0xf52e450890aa556bd17226d56cd0ab6a89b66b2464a3a92c4c344bd7a864c5c2d51a6a992d12f65a16b156d15ecb468afe3a16a6ac5e321e226d92cd0bda0bd426d415e8ab64b564307)))
(br 148
(br 91
(k 6 9 0x48481afd050a514abf86837a2e0ac1206c922e0d23c51a6d2542fce69f81827e06c186ad42adea8982562e256432d3d60e3241d52a9ea4af124292afe0605f3a879529ea92afe1acd)
(br 147
(k 6 11 0x23aa513f050d1528971a2345267f142669a21e317345124169e6f6a878b3478849b565a7ab453eb30c15760ab920e27e264c9aeb1e0a14a345aa8f81868cb41c633030ba68bd53eb5)
(br 140
(k 7 11 0x81acca78fe46903499561f26140d5ec71aa12e789174de06d559826f0352c357ed12062bd0382b242961a40e0ac113e8b8970af64d758e4b5a214b33868d51a2a526e52afc52d338babc418a53591738a7e06b5)
(k 7 12 0x2bcb58bc0c32643070cd55c345a868c1daa929077a891b1cc10f563ad60a1ea6124491926c1206499227ab445f8972fc9f91ae434606a5869030d53264307207051a22fd4b0d4d8c11665fb343457e60a9441c78c5d66d520ac93fd444b4f10cd968cd2fdeb2183878cac60be60a0fe7a8af6ac860743))))
(br 134
(br 91
(k 5 9 0x304116379c4a0a057aab2062057abf0c15ea82b50669961dc8b5c9d4b5a089332e3af1)
(k 7 13 0x1eabf07aa057f1d3e45f95e15e65b1cb93451a2fcb534632106c7040c0d06bf32d521528cb1cb97c8ad1965797ea98ea645591a5f8bfa08a3cb52315e5fd053607f8bdac969f226e824ad094b51b470932ad1a4dc8ebe24c5a8a91c5561bd7f4704dd3cde3f8504c28d5fc8ea2bd23a468a2be45f9e31d486be0f14d9a45797e8d246f9a88c13e632a5))
(br 132
(k 7 11 0x1ea9909b5596f1d0839696a247417a896d1c5fc8e4a17e49a84fe32c609a2508acb464b2d10392c8d36246f520623abf9b83fcfe4725548b516b37142cb25465a6e2852b1d16a12b9b9fd421372b40d7f255baf4788af12620e32a912e2bd52ab6388b07181b1c11e8d81b456a0c2409a2831fc41aa44092d68a6d7ad5)
(k 7 12 0x2ad7a57b5450a331d16e2dd7a2dcab668bd2ac2eabdab2d15e31caf55bd426c64abc7cade5a3e4a51ea1f2a13f95e5faf4579365b92792b24568918fea15e8c957b564249452bd44195a1b447b1cd15a91757b56330308d26cb796965095648b2add7b2d282f51562acaf64b564219224cab2b28363b563307)))))
(br 143
(br 68
(br 90
(k 7 10 0x8c8bd156c99686888b66bc66b070c98c828d932d336524d5e24652d6ac0c68935038cd683455ec44445325e94a4449915206137a22714daf6821355449eab136579564baf51a344a8aa49b141548a568a8dab0d)
(k 7 12 0x21a56afc2055e3e5561f2ab6ab242548d869eac12067c89abc445d46c96083c49ad125a5068a3c66b0309941c357ecd1f286842aacc9055a168297908c96094535427e8b0d21a8bcdc07155c466a514d58e89b8e33521422d565fd14d586d05521f281a1b2332481854cde1abf669031aaf914148489b452e6089766c365abd))
(br 94
(k 7 12 0x1162848d1e6a2cd2a28b91345aa422ecd116a955cdc474f5495451039287186d455225c8199c4e486a0688d15527922286d459a435832302e66aaf9098266b249b84c9a29719aa16a95607166aac308f268a5e1b2d)
(k 7 11 0x4890a6a84dc5d9a40c11a7d81b555e057cb606f1055a2e2244d177c8f135606cd56b242a48d11a27c54d454af1868235230343440d9321057d061aa96a93545c22d52516462be8b26af96489aa2c9aa7de31103bd45924fc0c0eea9559e30d66ae445cc9142649e30366881b25ea29440d1952a344292a117351a35152bc61ac1)))
(k 7 12 0x3d43c54ab325e08d96a45eac92e42332f63840d424c899909e48393ef15988693e915c9193c483a2681b24b957b54232a5868a78f12e54a49d374bd4f46a2e0ac114a20688a844fbc489a22c959935223275c847c5c2562e9b558a7a2e9f1174f89f81bc4256228184ac0d1ac92ad6ecd)))))))
(br 120
(br 138
(br 99
(br 106
(k 7 12 0x8d14e3f8a79385d0af938cb3fc745595e7d8085b09311a7f59a2c49aae0ea1065a9cc61f4e2214cb122af0faa13f9092bd1ab51092f9098993b10757d6c4890250d24297274fd17133f87b53ab424d9629c2da3c9705b4795e932aa3245c6b4ec8496a8b8c9539ec93aba27e7ecb3fac42046f235066188d5592625e9308f49cac46aac0d4779788f27c9393b2e12a9)
(br 86
(k 7 11 0x12b1163fca4204ff0527695c448280be8da49fca788b0c444a746aac53849d16539ec53b0cfe0f6af26230c8b22f07b69fc1ed5ea746b2428cab214a11725b3e92b4cd274b4a1157118b8ab13c5f2968f1fd865382ce567716655a844fd5612ab395c4612b1)
(br 90
(k 7 11 0x222712a40951f4ba7f82845a76959fe229f093a567f828449527f88b0c4494e244852a2539a4fe24486a255ec90a76590d8c8af534c922e9396cc3222579ec91895abe8e9f8a4d364ecb3f91112f5387d47b2d52b109ec14c942853a2c9e8afcf657098899628e88aac88992156731ec83a3ac4a3a224f9927f29645a9d5e8d)
(k 6 11 0x84a4c61b045095e65897a473d539864f52b84ac409384a358224e7f07d4251196a52a4a34a95887f29c3794f4594f0d2359295))))
(br 134
(br 100
(k 7 11 0x2669728c524d23b9268b12fa5a569d94b2d516af0af9d81a94a7722e9522e662d422e928d9f877266970a53b8d22b4b51fe7e8b06345c7722e3ea31254e88b5aabebe9b13a659171124e88d3fa3f3f45830e7696d2c45a3e5fccd4645cb522d5eb70de2ad1753d1626d4e14e61a5ca30ee3063e49a2c8b94eaf5287f1171f12f45b2c17d3b4688d45abd6b35)
(br 88
(k 7 10 0x1528ca4453986274a55f9fc2470930e7e9709192a7629519978918babc4268e9da8c28cc15289b4645c996b74e89b2dd2a05b61a9484a7553331173f96a22e832d4c3548a723eb530d2e5184be128ba74b557d642dc9b3b9264fd9624d2e2d44967695a667724d4613646a325acbc8b94b55cfa5acad5f4d)
(k 7 11 0x2e44f90a29cc18f8b75799611b3fceccb61ad4304b9458c151861a8c4ed466b1726096f33133609fcee08b54ae422e66c14985389395b055e30c5bae6b20a39db0c458a322cd628c8b4994eb91464585195e8d22e9f10a52d1b3bb0cfe11733498b953b066aa5)))
(br 84
(br 106
(k 5 8 0x20c9fc4ca726a8b89b2148da26779f9fc978b12467f9f8a4ac44d5233f92e9f24e4ecb)
(br 82
(k 6 10 0xc3304af22d1b350c39d89ad3d499992645d5f4d060a2e7e1825fcec9fc7e666191f8bc7445d3a0fac31123f9268d9a8c313e932be9b070419f5628e97212e5fac42692709b3f929fd8711)
(k 7 10 0xc32851f27e59916cb17212d47e67170ab16d173f5b8b745d2b56c745c88b5b822e567f29d8627c92996c308b1973f46d225c856912c384a356b112265f9332bd961967d25a578af4cc5b9fd97099f857afe2e236958368fb5d1061746d1f64b4d9fc4447846a9a7f9fb2d6ab1)))
(br 89
(br 87
(k 6 10 0x24d1ab907f8bab4234feb52945a85a9ed5a12529f173f9174994f53a9445d4e40495a77073fad51ac9102528814e92612753a8490a75962948d24c46a9d92d5)
(br 81
(k 5 9 0x234d28b1074acd2b5236a5c5d927f1118b89d234b9356125aa7c356125a8a59fe2ebf)
(br 75
(k 6 9 0x4d4588b561afc618c32d5aa196d511b5ab0cfe46c6ab2d3f27065b564a2344e95a46ac465b56123558613e619a461b243891221ccb46cfed513a404d646ccb3fa356b3f)
(k 7 10 0x4ead4355964248d2568ba7461ab58211ac927c489094694ac309d9d94227596d55a8b111a4255a4eb04354ad1928d429422344fcf622b58d9fc276b51927fa781aa6b5a9bc6088d648a561865942b56a9fe4e2246a94a5ba742745ba3582234d519634b24a55a9fe7e8b))))
(br 79
(br 154
(k 6 9 0xc3091468a352ae41463fb0d09468519ac930952e88b20c95469fca752b049e88d35846b04fe22c9ec6d4eb5)
(k 7 12 0xaf16a05b49abd720a18996a8b2924aa8d828d065a74b5588c3528cb6a85cab4b588d451909d5898630caca3b0960847612935c94d2b252c15115ac9c5b91b49d822e55e14a60a344457260c9cb75192f0b11fd428f8a52dd5e88cfd6b1708b1264b93b2752861a9430d4657c455a13aa54456a46461c9dab21))
(br 74
(k 7 9 0x9b2dc8d049a764e2d451cb72757ac428d4a5891a1178ea8c8e91a4ea2d6eb90af459334988496a9b16aaf5891d11d234fe24d46a516e2d55eb18bb042d55a26cb74e85588d56a2c4e91ab59589d11b88ad48b0a546a8e2ec9)
(k 7 12 0x3fafcb723e3fb042b47f6191f6491f6089d1363fb557ea32425187f234b726d923054a324b75684d89b3fafdaaaf061c9cb7528c35681fd87110891fd86a55a86d0a529cdab527493ab59215e5ab2c4eb25aa2e4c908d5798616ea35c849a8c0c33ecd6027f60a942227f618a52357230d92ad192d5142294c98f87d2b45694e8d578c90a1a0cfec388ad62e8b)))))))
(br 128
(br 106
(br 99
(k 7 9 0x196992849ead424d9a24a90a869a14e5a9b4839f66a710cd52441d26af458cd14e2cd42550a71c4f659abe9612244932b513d91ac597270a24485aa85662d4b13594920eaf1358b95191c0c818cd57d2cf613583849902cd59a84988b559a2e8991783abd162ba92cf42849993a26af22691ad48ea4623b3f93ac5967f)
(br 129
(k 7 12 0xa332c484fa49d2147d964a5254844a5213fc1c1fe4aa566abc469465784ec8d276594145d0927a49d3f4dc959ab309b908cd939232946d1921fc6b2754a91a6e4a4851b0fe4fc8e7a2347d27e4264623e9735912cb9aad41ac8ba367f52822e0e7d08b20f099aa348dcf56ac3125668b34e9253693b1465a9ae6a46c2964a495669d1255292559b348f93f47e4a495358b9b536bf)
(br 89
(k 7 11 0x2fc32ca15a88ba853b5245ab2d9a7f0659491424eb2ebe7f938570ff276815089d659fe7e8b2466584fb2e4e19aa10b52367b498da5c8b93e26dfe1371b0ff175fa8c0c93fcfe362748d4a451d6a9ac860e4749aa3490a74424fe5aa9290b364e27449c1de734b669927f2d62eaf)
(k 6 8 0x2fcb52bc4d89d335924d461c9d3e19aaf20eb514a83b0d17210ab648a16184da6aa35f8a122d6a116c90f65193614b409ec52d16a53fb355f17))))
(br 102
(br 100
(k 6 9 0xb716e4dad44d96e8b45c8d9164f4af5aa4a8bacc2ccab4a8af5ab1c9089d16e59a565a1474f14abf08d5994a3da6e4b0314a40c5aabebe2249d254b51659fa2d6f0d)
(k 7 11 0x2bc5a85f2256f0312a5a84dc5e4ab30af2ccb59389b559252542749f254b5819d440e4a5aa356f291360f73f11ab930484a2e92ace4e1668d12e5992a9b5589d224c107f93946b314645d5e2cd3f45a556f1d206435161fd2116f0d40e4a26cb70feaf14b3fafc57c341665f9fd428f93f50d2757c762e20644c85254356aa5))
(br 90
(br 134
(k 7 12 0x1232dc5ba942cd522cd365b8cb9184baa44dc8cb7588b310944d2e599bd232dd1b4109b2be364f49b32e460de52c6c295365bcfe3f051964960622d5e28246a2c9fb2caf24a91a3e9fc0d361370327e8b5bb2453d3f818648894689f52abe2e29427c8b52b0425c8ba993e5b4578c92d86b65d851b3f8f93f0a56098e850f6305094694b4fd3f031322c70346b2e4735)
(k 7 10 0x9d23430e6a6d22e63846cd607231354f91f548469873581a942bea525e0608d91c0d9625452c0cb364a6c819624eafc4f98e5985ca349f8939ad6691a64b181cf4919274fe3e5792308db688da4c6c57997275989ec8c2c48b5095e65c9d8f05))
(br 130
(k 6 10 0x2bc5751a91b048da4e13ab915e9913a609928b9facc2bd1b4d96e28caf12e4d55e8d15eb75c847d1b5192f57a945ba75922dc8fa94a589b8da9c46d1ac360c348392d91858cb64ec7)
(br 134
(br 82
(k 7 10 0x40d1b2bc8d95f17236c3206b9a3e2a5031333594e8b28e9e2dc61aa57eb915e2753622c3b89b8f917334fc45a8c45abe6ac9146a289d9169b5159245c99c8e9a2bc9da6f1b4fc4eeab3308b4cebf458e8a322cc31364b94647d173317e8ba4c4da9c45a6652d339191d8b9fe6ac1)
(k 6 9 0x29e8d166b7304658851d42cd7f2554865c95364956eb10775784bc9536305255bb243b855a47352dd720c65867f351365bac58216660cd4609464fd16b71464fd2e1f54560a6d9295))
(k 6 10 0x14657c5c5b9214b8b7518519173b24e9988b9fc7c45a4d52b907f4cd1613f3f93f35a2ca730c24ee3339a854a6aaf11622cff3f147274cc93c6e2ec1))))))
(br 88
(br 134
(br 153
(br 82
(k 6 10 0x46c8dc4552bf16a16d82b724c5b83fb04fa2a56aa30eeaf817c833bd44fe214b5306323056e1fca491b88a0d52c30c34b8c354854c456a12a6716cbf0953b9fd824bc934953a9b)
(k 7 10 0x232222c7a896f372465c9924b98e75182638c146a32850cb3f9365b9522fc8eb2c9b17e65aa4b7aa9231369792a746080fb3b3fb0536156c709b91982cb548c113f659fd6e9520665865aa64648d1f5b8cb26cb764826e4626d6f0303fc8d5263b2e9a1f4c7152478c641d8e6712a2443ad155223448aa58f3f46e22b5))
(br 143
(k 7 10 0x26c5ca6425536b50b560a8c2d60e2d5825290716ac10f6a5b184e92a9b24a52aa4b716eb59fabc5193641545a08cb4c89713665c8cc12954e1eccb0c94ba4652a6e4a26c9d2bcc115e9f996b75ac0c13abf26ca9192b59f8a7137252d54a14ea519252ad5831b)
(br 163
(br 91
(k 4 5 0x14b1969685ab2e4703196af)
(br 84
(k 6 9 0x1658d95e2ce4abf15ecb1960ef232cca71f58e952366388f81891a573f46e2265ad41671b5f90305b3fc6d86a5)
(k 7 12 0x84a5ca2b041ee4695b1c95a461972388ad423649afcee42469599969d11b22ec125630636c33ba94295825a83696b3f4b946304cb3f957578af4258e2469590996a069728c12dada4695c251ec70915b58e4e8a5608c320649b1e127f12d8b83d9827d2e4a542656afafa342158e31d4e594bf32d3a14ec123660b0d4a08da6b1d6b19)))
(k 6 13 0xa71370934466f2b46c29d8f233fd44b70856098e2154f1919620c47893a8cdc9fb2cfe48d6e9d18e30d0942895a3a0fa53b1e475f246b782a342fe3248d6e4f865c8c91a3491c658eb5))))
(br 130
(br 99
(k 7 10 0x4b5250fa56c4c24c81b2cfa2127b56c8c499fe3fd3f8e89fcb52b888c14fc53cb64632c84cac95c942d9093d853cb5093f853cb495c24bf23a389320f112224be8e4a41f4ef5d2932d7fc4c1fea79e83b966da2d4fa84c8ea28d24a2b47d154a6a365644d07948af2972d40c4fe4a5ccac608a791b2e7b27)
(br 129
(k 7 13 0x32c544ff2346d27222a18cb93cac59a7e2365626e970a31fd1a4eacc4893a1b56b3f928cb196819387f0bf7fa6c40c9e360da9903f8da9d5bc94a70511f4dab591cf49da7e496a22d6862d492c8d6e197374f64f29125649826583d95aa72fccb3f857b2d1a1b4cb14e5a89d92b24c124aa54d8a0b04a532d6f1f)
(k 6 10 0x16c32cc1498cb8fc9c0cb3f8c12d96aaf468b52ae8fabd1b4d896c7e4e9510930c92996a3cad1b3f8a8c249930c0ad3691b49a8c6c51e57274b92752546b3)))
(br 106
(br 129
(k 7 11 0x11f5253732d430992d63e3262e9b1972712349e9b0927a45cb54269a28f4d2665acf506535971912e598da137176489546441d5b358f7170a93ac258e23291a650965cb4529664b94f4f436966bf3f891966592526d13a99a06320a6972d45a9f44192e529669d1295f9b53616691b2d5325)
(k 6 9 0x45c9b2a46393631d532518e54c744f58f191276382ae66c78c92b45c8bb1e5b0707f598a96583d9574d0fe0ba36c947554cb44992365ccd8f09))
(k 7 13 0x2bccb9591b4f8536661b4979fc45524eccb0bf54a7a2551a5453f36c444f6222a4659b69b096389b2fc41936b72226486d3269a7b04693a9b4a8da639532311a4d8649ec9ba195226d7e97094afcda53552a581c94608c14a89728d66304a38b92d25aff0ab99c458e152c31333e9872b23651c5d4b1d))))
(br 83
(br 106
(k 6 9 0xc38bccc9682cd2ec35081eda2b58fc6c8e865c667ac709b52c47d3645c9c649661433d47d6b1b688236935127b2763c142a4d16198e26a91b1d9709)
(br 130
(br 143
(k 6 8 0x236c114614ac18dc3416e64a2e4e2b44354ab514ac18db44688ad5c93113a5a95c4d56a6915a1fd3a50d274d56a7b6486d112689c4295169b2dd8303)
(k 7 12 0x3048da4eb313a609435a93648d1b56c0c44d2349d5ac712d63846a6ac7a5856cb64e166a18da06d116a02bd728d9ac6d275991b8685696b27166568c12cd0a55ca15ac6da21515ed1b2f25e27c96a36972326a65c9d8e30cb71271ff1b48cc746ae4c10c74f91b49d865bab48d89b91923938c15bad6073d))
(br 134
(br 143
(k 7 10 0x2341a5355ab445b91ab90b551935578752be8d1a3354b81a5364b8cb3fccc2b4b5275370391b241168dcd56a5c88d95e22517350754b93a45a6d92a50b78e85aadd3564822e671d09b0d2d1a8cd54ac1)
(k 7 13 0xc12dcc9236978a2a9f0318e8591ab440e4611b1b8891b64ad440cc75696a2ac5aa6c81a2d9218ead2e418eab32d1ab518e9789b32cfec991865d1d6f57c2358e5c932619266593564cbd2e12a5ba6ac9608d122c93117111164d891a6c8ba7c0d4b33))
(k 7 10 0x26e66c126615345b063ed1045cce2225b3347caf8b81d5829368899c458ead1a2818ab27e22444af32c65a22c740c8fa06d1468cb16663c444d88b46c9d68c0d9245c9f2cc4dc0c8d84ec7d2981b454ab5))))
(br 78
(br 153
(br 134
(k 7 11 0x5f9725a9552d56e9917e5589fc7ccb3056f1d1722fcb79d8bf818a917e0fe4b8de714db04b90264eea322e3eb78ea945a97225c60a54cb08d1a56a52db536134b949411228c7f83db68222eca9532d6ec9)
(k 7 12 0x12b2d49424ad15a849536d15fb541a29b14aa95f845c843052a52c5d6f1d05b983173463a09368afccb6ac2405bb252b2d668ab2d468afdab070369a2a5928bf17e92b2490921206aa1232d9164db252a92adc204d15fa959a246529254d996b506b3f8a58c84994ad12042054b254dafdab03))
(br 143
(br 129
(k 7 11 0x4a44693208b5ba55932d1295283451a4cd0425d3668b24a55ac943f96a16eb54694a4e54126c2d6822d6b2b764c345f99619a65abc369a2bf968cb052a6da2b50a527e6d4dafe4ad50af6487f26d7e14a8b60845a3572504cb18252a2d6e27f3d24f2913e5bd056b05)
(k 7 11 0xd1928b52fdab1b25a49c4851796abdab0724e26c5ac9d2b052321a2c13251a4d8b55b85aa0f592dcc9272a55785a97e991728d2945a8b55288b64a6c2e51a505598e91d52aa42d55632c8ea765b2ad16b79f8a91728d414466b2a5326370d))
(k 7 12 0x68c74518b33f9175bb3465ad44fcaf49d9a16a8b1665f9fc90abc68c9dab070c12d52a28693ad56705064c5c6897f431664f82fd22d152c6452ade4a1463f8b790d542dd92952942fcfe5bc959a24eb58289b14a83a7e368529fc9fa6da24fad4174f6528a3b452656527378d10feb59f8cd4facc9092564996af14a4991b20f3b3f86d27ed14dafdab03)))
(br 143
(br 68
(br 90
(k 7 11 0x3243252a6885781846c0e7b2902dd5e9522e0e23426caf4c9929516e6494a8b81cd419b354f606d528a2345ba82ad4f60668c144d89b9a97e5584aa6cab20a34a2d6e0a39ab448b528af2364595e55cd4a0ada4188b46c1164bd4c8db6cfd2a9b15e45add930d)
(br 102
(k 7 11 0x3049aafc45adc8b9a228ab74a9926a8d1146bf14645adc8b8b7295164fabe6b0724213264a54a2c8682051adeca954f4408b74a9a345949aa0c9264d55194abf0cb4c88b6494aaf06f4a9160aa9965ade6b030bf19252abe6a13264abd360d1519ac579064aa6c9ba0620d379fa2d6f0d)
(k 6 9 0x5f84aa048d6094515622d6e9515ea564c3408b4ad3d922dc5ba2d822fc2072d4a91d52adc23546146955bb05a3050ab64881a8d7ed5)))
(br 129
(k 6 9 0x5c935608ad64845ae4c93054b0d1922bc5ae628b5c85ad468b08d52b4583050afa091a4a53e13eb911a36ade463244aca494cd5822fc8d24a9f52b3457857c1c9aa957ed5)
(k 7 10 0x4ac868d595a642b4c12a2a586846b04b782b4445cd16088bb055a2953522e68c744a91711669076a8a31930717256a5c45846ae6a2a50ad6496503bd8d1b5152b061b3312b16ed1828d13560e2562944a95a9f68c15832714a27e0e12b5c9829f828b93249722ec1116a8a961aaf)))
(k 7 10 0x11622d2ac118e28d822dcb309f51b051ad1046b4428e2e28d2768c7582a50d16090312760b460aad1666898e2bc598bf5595ec783863acc64abc28e32276af83afe06d50b3468a3166c79a84aa8d6e22eaf166c71fe5fccc4fc9e2211668accbf13245adcaf125598af2fc9f52a47110ea4a89b2fe6a2dc9b296bf92c5e06cd)))))))
(br 102
(br 118
(br 132
(br 90
(br 63
(k 6 10 0x13f4cc9fc8c50cac5b8ef12e50af59659832a853f3704fa862e4f64228cb32f44fa865665bfc265160d2444f69927e562469965b1c9090a27c995784cb1d96d5)
(br 53
(k 6 9 0xcb077c6d12bd1365b88917a7a945521568dcfc4d9524fc8d332118e31ebe4d96e1e45f945522649f93c44778a95e89765863d7cef49e5b011ea8899622d375b91b4fc7aaa4b331d5632daa71)
(br 43
(k 7 11 0xc728c5497a638fc41d271573f459334fd273d4156a99fc4546264548e2ab6395424e9fcacb31aa50a22a9518bd2cd5e12b4c9ec3d4e2ab63d1c22ab79995e6388b26c9f93bbc4f53e3bd415789b4fc50acd7a4f622545eb1b)
(k 7 12 0x444bd15277a8c47b1c31ce29708f2658e3bd4611195a0e714b8ef15277b1d1b0e297b790c548975998e5ed1c22ccb4c8c722c8f55841aa4ef5188f3bd362564d9c52f3312d7784bdde731de8f908af13d50e42cb63847a2ccb5b896a6a974cd2746c3dc043191b31cb7348f7212662bd3349d1e2a58e26c59bbe37415e854cb44bb2daa89))))
(br 95
(k 7 9 0xa909b5e86acac6ad2d6626ef554a5c5e8a91366ac865e2e4d58babc469493d5aa17295adc8ba568d4f8d559823557153d552a311a2f55212d4ccd457a34f61327114649a348aaa6562641dd324089338a3446a2a4cd377aaa556c7)
(br 85
(k 7 11 0xaf0a94d53f4b8a08b3308d7358d889935839849357d5c2b8a92ce3626c89a7ea94b91357c845e85bc1d162a4bd4b9170d583aa55f331174692b257235489fa54a95ba8ca194128290cb53a4d4d54c8991fe710af408772be7e2226124c91d7cf2954692b2cc2ce564460f2d1ea59cdc8897a49c8d52c7)
(k 7 11 0x444932e413f7ab554624d8eb30cb13e13f2b63a4d721494d502102f546b54935989b59454bd42a4b9a0cd57a0d6389272b133549de90abc778d554acc274c7939de9aaf65a9712a778974f8a95195e25c9b9fc9359825dde257373fa549bbd57aa1))))
(br 138
(br 136
(k 7 12 0x63a2e9faac2dc53d6eab8b8b52dc53d1aa196eab95a5463961559258b8c711a4fa3aab95aa4136ab4a8146b1cfd1a8eaac23556bf5482ad1f4b8ff3f46d3e1463fcfd1b598a92fc54a7c27cbf54aad8f23)
(k 7 11 0x1ea5785993ed5508a9266a116654abc2bd1ac707f4089d2a463a35ea2cc9f50d2d7e2b72915213f295aadc27d6a578a1598b32bd52d50914f966146912852a14657d449aa7f6154aac2453e2443b91a7155b1e5a2bc122a35b85ba8d56951725592b5253f6a9460c28d1aaa12055eb303dcb56a0fe95598bf5195e55b1d9307))
(br 141
(br 136
(k 6 9 0x1669b27e59aa42a52e59ad4598a8a5ca527eb35485aa629f93cdc27caf4b8a959cb44b85ac5c5196655b1e9e49c689eaa99f87aaa53f23)
(br 128
(k 7 12 0x5793d36acc27a57c5d6612f2d50427e2f235ea6c2bd8e0af64b1c9fad57b2716a136b54489b01d4eeab2d6833f4b8a106b4faf646598b552aa431d330c72a57b2d4b8af136bd13744acd42282872469f15e4f642a527a1134127b234d8248ae8959af56a112b508925d6a9b08d4492e15cf6af0d63551218f2d4a9421ac574dacd92ef)
(k 6 10 0x4f8ab639250d62bcb566688a125a50af49f8bd91ad49f8f591aac508b7c4e5a91ace6a50455cb4344f592c8d522e4bd12351ad40bd9ea5d929189712f6f96acddeff)))
(br 147
(k 7 13 0x579135e85ecfd421aaa50a3358a54f42b9aa89458c72bcbd3d8a12945ea5d973f5a82e54622c7b2255e4dcc425cb50815796e89458bd3dcfd9227c4fb543bd4665ae4bd31e47010bd65857854b1d7a9796831d3ebd2e6465349f25c9f89722c7b27e9b3713e2857a4ad2f2d09b5e98e26d3f235ac4427cc75796e5e8c791863ca463c040953d906c796c456a136bd31d9307)
(br 136
(k 6 10 0x4fc63ad48f895966a99faac9f8ab0a955b1d6644d2f2d1164b98e0b5659fc45868d8d4547556a9065ad516b79fcdc2acbf99895956a913e5e9665f8b5659fe7e12b32d6a7f15695aa58f23)
(k 7 13 0x1660774aadd9232cef5a9573f458b517a4faccab126558a95fc752e284b72ac12ab35bb241163da241a4a13fcae26b516e47d2b54afd462a44ad531d63bfc5e89b27caf2a454af65a25ab726c2ce5aa95587f25c9b12e51accaf508a115e9b2dc1b64a52aa57e22cc713d55cfc4b89f89cb444a7a13ea91aa7f89d2c6393f51a7a96c8d6a15e59b547b15eef16644adc5788925cd599a6d9301))))))
(br 128
(br 90
(br 106
(br 63
(k 7 10 0x91a6c59a944599691048bfe7aa110a2955ec913b059a954317a589f13ea132e47151363c8bd44c24a09099189ec5464c949183cc8e7a9baf82ccdea112548566a50a13d9169f2829ba191f484504f32377c0c28450abd16224a15189717a890de528f6a159837acc59b248197b234d89748d9727)
(k 7 12 0x970bd9ea34325462f51f32d2f27236458855193d4bbbc21a71a08719182ccdf0364a6c5e88b8191f2f429323504e24893b22ebf034d86397a972065ea6c488f29f939214544f9474f05ec8d2e32d4b3d11b40d9217b1b0f30391a6dde6b14640d361971577881c54da27b0323e48d4181bbe1a0969b24e13377a5ca089719e469b8dcf57a89))
(br 100
(k 7 10 0xab08f45966a30c783a5c5b82363697779ac25e823bd032cd1a146b3063cb60e953d9fc40cae6394a5785065a5eb1c8d4b91716f214345bc0d468922a29489908af86886a243d9fd2a4fd2746c86a36af5990d09715d0a57c6dde4ccaf113271519e8972ce5a12eef358478af3d1df2d44c6d7a1fc8d0fe579ec47c77c8d3f86893a2652246ef8d95e069b)
(br 94
(k 7 11 0x14a46e469b1565f9032471b4dc945587f41c8d956b30fe7b4dcb45052e26ca525e4a13e4688d3f8bf2829b3aa5e5aa913e3d9fe22ccb63a8497891a6cf648c8fc0c12d361666f77c6e8226e32c7b63c9c3dc8446859d043391f234d84bacc1ad3391a6ddf1b9e9030979f95e81a3cff246c71238187facea623ddf1b08daccde43459a0623ddf1b31e460e28f5bd065a89)
(k 7 12 0x4d92d93a7c49c4d92183c0d3eb713622a969d55241c22e06a95b92713626cf2549fc46c81a4e8d9e6922dd1b86893d149fa371512f2d549d53f1122e46c97225de5985c953232de060af93acc59a0e49e4641c895bc0e5232c8d91b8ac5c93a36b30fe358952a56f0388a342ae2a23e0622435c9c44bbe364bc77c6c48c0e1a27b1b11b4fc3454a4e5153d81cde221365bc8426e8627d6f03242a2c9e52a5))))
(br 100
(br 69
(br 138
(k 6 9 0x3fc0d2747c9098f2f15f6a91f49c9ed7df22349b97ccc868469aaaf818b72bcab7cd3c5c91b57855ccdf214a46abe5e2dc57c3446ae45995ed515ec72aebe142579c46a9fc57a369717)
(k 7 11 0x3bcf944c31c52be68a92c4414b4917a3a90a528af6adce7b170f98f93d25e9b928295372f3e4d5998f91f2a549457b562f21093b553f1aa869fcef59886a94a7a4c86a255e2549d28a86a256e14a7cc7c50e423f886b06666f0d586ced370313d5985712f5ea5d3615e5995c5797b1f938b90d6b32bddf1b))
(br 139
(k 6 10 0x8aabc468c749915485273facc2bd1aa31035988d519ac49d471b1155baac58d5e1aaaf908d50fe57c5666354a32526aabe4e24a9d4a44fd7e57b5606166a317a57cce369b)
(br 146
(k 6 10 0x1031de97a3e532425e98e2bcb377cf45194a0c740cefa5abcf655d3c8197a16703469035bafc2be1a13aaf12e52c7e422f4b393890af4b317a57bbe361ec4e97ea524e2848d9face069b)
(k 7 12 0x1313bcc72cc3555e355454dbe407944a6e3f031de639451dec759c6c46d5e2bcfe2ac869f2afa288dabcab6389b15f0309b579571ba79f45f96e2245b1df1b57881adc448a29aaf9434ef2dabd2611af915e60c9c7cadd460fea52fc518950e6891127ca7606b711a8688d7784ec55f23e5aaaf12db0897a994148d2d8d865254a586af5360f957837a54bd4ba6c13af98aadd5733))))
(br 95
(br 132
(k 6 8 0x18e5596f1d0504c2894d8a90fea123681a364abd10307b2ae4692af51a206b31174750d44af536d5)
(br 139
(k 7 10 0x1aaa30bd54b1c1524dd557a5289b6aabc3554610d5288d6ad2d5e08155aa58f151521468d2a4d6485252db29266a087928227a753f91b5537030e65786d518a314a6a97a4f0d581942578732bd7b555053622b11112bd15e51a95531b)
(k 7 9 0xbd2cca2966a931c91a361aa9b8fc0c5287f14aaf8687f2bd7a1526b2824551a294af6aa6e062ad8e4a4455531108dd06aabd11ad530ccc54923889236a8af136d5868bd356422f451d665ea6c2957aa98d87f24c2de765b46c528bd1b55f46846a95526b0bd308d52f46d1264e8fea5a786d1aaa58fa6e0725)))
(br 85
(k 7 10 0x13f4cc9097aaf22a4569e1f288cb60ec70a384a362bcf912ebd99a349994109799af636266f91f34157a6c22a8112e31d66758e8b32664767e96c562208126e4a3aa5d7a2672d29e9994f96c55f21461951657c845e95f1b52aa45ea5a2ba3e4b66647c2226591a82254a93e65b3f5184a9525e91f12b337ccb55eb7)
(br 80
(br 94
(k 7 11 0x4ccff196c72671b09b31c7f8ba6646d4b3d063c6d03a08c71367f8b865a5c4ba6e66d509b3be068dc9449d1b22e3a22c7f31e9e31c8189dc0cff5f49e7b3709b8e91b24cff458b312641d16c74a84eacc49a5c2cd119b9fe7f0654bb1e4b2d)
(k 6 10 0x4946087f5995e8d15e49d262ccaf3f87f2a58f1d2062a58e08181acc63abcff1107f59844ace6ea5127455de456065790311b2d98e5189396c9b3fc5c4dc949392149cfe44cdd66d5))
(br 75
(k 7 11 0x5c9526a854b1d7b1b14a14a4aa36869aa9b5eccc5997a4dc94599725491a0eaa9658cb2e5aa0cb271668d24aa926d7b0908d1de46a756624d5e0ca8d0fa849d55210a1452b094cc1df1ba0823eca8525612890f9476661fe63c24ea1949b92aa57b2d)
(k 7 12 0x2dc32d3e5b90922e84b55672713e59c6c4d83066e1ae364e9aabd1092dae53e274a524a84b54ef22e929574de129f13c425254e89ec5d25425aa7f5992509d99a1294a6c2669d2d8fecb5bc0c6aa4a35612424a56084a4ff9fa073b1038f90377a6d6ea3)))))))
(br 138
(br 100
(br 90
(k 6 9 0x22cb312ec71662bd8f512062dd5f210b31664ac4448c0e52869112b495a7e4465a972bd8e48457b1d0d40daa7f)
(br 139
(k 7 10 0xb708d22d465f103598b3528f95195e7111b40d362ccb731d169511a1828fa0657be56e1828fa06954da744a4b909d5f95ec746a5e28d0349c86972af0af93838abd1ac77ca4c14b5196645ca459b1d1a304af0525375f60c3456b1df214a50acc28566284ad57a2c528b3928af38a6daa7f)
(br 146
(k 6 10 0x12b4842ccaf46b1c5bc342357e2055e48e3f0315e5956e2fc9b2de069d0b32bd8e091b2ade1a284a517ea588d274a113681afabc284816a92943440b567eb312a4eade067f)
(br 153
(k 7 11 0x9e318af3bc3413aad2dd36558932ac4ea6d5ef915e234f935537031725695e55b1c08157cbd36284b708d20526af16e6a91aa311a9b8185c982a31124e89d4dabcab7c8a12e4ad126af2ad8e6116e46a5e2dd2f7c83052aad1424491aaf2ac86ade5a0c19a96f4f21b2fa58d52ad0d20686a0ca29566385b926c186a5490a06868b74eae6be8b)
(k 6 9 0x1bcab1fc4696e3fd2c5b87f5987f24d5e559c48da4e358afa8cb72ae3e2ac9398e6f4990d40cf93fa547c8939bc56abd26b9)))))
(br 145
(br 73
(k 7 10 0x869dea30b90f2a8b557f03156c7146434c62dc6aafe062ad8e26c63b2ddf3321a354ef998bf2e4a8b542fc9b6ac7cef8184895250b558f25060a347cafc40952ab5185256e60972f9938bf2e6061564eafd8f170c746851cac52502c78e8ab14699ae45c9565fb1e222a41fd66639c446a05ab09)
(br 63
(k 7 11 0x32c8ba12b3142ad3041e4a194893ca4c788ad411b11111469f2f516a69358b32d929274b565adc4d850acc81afe4a2fd032850d8b90323c4fc356aa519656840a34a1598a5102a15f863a125b1666909bb0a430332c77a856ad5)
(k 7 12 0x32c5296f331825f8d550c5c4b9462a48d6396e40ccb6ac2423703529610713be1b516aad47c9aa2dc63a342fe06a5152d592890c0c409564a4819ea8fbe51a50a8c558f946b1e2e4acc70c754902d584840afc5fa9440ca946adc548a963aae669d)))
(br 150
(br 106
(k 7 10 0x2b451aa49a8cb54ad427e95c24ab54cc4558ab5490d5a9c45684bd26c75590d3e57e4d4a91592a5358184d96c459370332cde7f5aa445649627cc72cc4f95e5f96645378ad498bf116b32d4568455a9fc939a8378fe5113e49d644f956144deacc1d52a1)
(k 7 10 0x2d42fd821fcc750c74293293792949891236a13066a8d018e938bafd2260be42a58e2d45a942c73fc4445c86953333a89f2cca9469177c848ca447c456ab721a1c498aa4b78e871245f24742bd2a5485798e6915e63a362f1118e998a32bcc78bbe526ab))
(br 95
(k 7 11 0x83234d516aa52dc40d4a1f2ab24aa55492b31d172524cd4b033e51a3d47c91a23547035ba743e6061f30321b17528b331c14a71292815788150c5c529174cd2540c0daa7f26692a1242459abcc797a061f246ca4a32bc7ca1a7f31e2e9310213e40c0d6e15f172668bc0d1a13340c263a40c1fd0d5791b81c5c4089d2528d81c9450a06b5528930e2409fc49985f355)
(k 6 9 0xb72528d2368688b47881a3d0d3fa945087123e062a59677890c0caf32c20e89a4e6f4f8b352a84fed5)))))
(br 78
(br 153
(br 100
(k 6 9 0x9b6acb42de42ff0419fcb703e8df2d4aa6e430704aa6cb7968ef112255362556e77cb6421372192c0cad875296da928164dec14a8893e41bd2ac15b84be42972944b4de5296ec13e5df0d)
(br 85
(k 7 9 0x48c9694ab70a94b854c754b0d14a152d596a460f94acb56f070bd4b94a2956eff1524742f4af54d05232aaa586c6c2f4d14696e25abd2461532196b560e12365aa4469368124286865b558e713452f09)
(k 7 11 0x2a4b92f424a9b32e06b714665b1c27e77af53613f5ec259624ccb196d52b44c926af2122a642609a2bd96a5c81a0e20e8b0ef49612cb212838d591a6d7aa117a14a5ec345e9ab0917a6a94b033f835c0c409a25ec251a1fe84a068daf486a06a55490308186a06a35b886a06a50d11861a8492381907388a592af536bf)))
(br 143
(k 7 11 0x32d32af28441c9722ef99688996ef9a0aac26c7ca82b75190712d6abe4a557afc4589b22e92add463bc92a6d5ec90d13260f271fe3bd2d0974dd04c986c6c9292548457b554225a92a3492aa43e65a505732b1531b068be65a3e68241a4a9b5f851cb452a2e095a2a26832125290a8a22c60a6e830d09b52c959303)
(k 7 13 0x5599252c4d07226839eb1720f431928ba0e9b1175195e265175f8af64adc45e5a508c72bd1764bbc4d8c977c6c898d132468c8e0f27059bd62e2445ba064a688af242b35085b9834145d0716eff14a83abcef1361eddf0d495921a2f50d15198f2550c90a2e21a993452545ea27f26c9093226e2e4348192add7f03)))
(br 143
(br 68
(br 129
(k 7 11 0x65adcc10af17a837aa8415cad4588315f7790d3294540a2d5e11b57a645b9022dcae8b518f912a5e8a35b95e5735536c914d4d44cd046abe4e226c26e826f1368da6506bf099236521a3591a329354458c9355463bcd54dd061a324bd2643254622d6e691411968dcd5322dc9b5e88da8c419de9b6495e42b5)
(k 7 12 0x264869febd284839fe20e1abf04d917071472de830d3fd3208b2bd6f0d3fd7a52ad483822d6ea37f82bccc4fd1677851a5457bbd374186b24344f916ad51aac983c9c4b5fe1a2bd354a889b0e6efa08a0a6d7a6a94ab52829bafca08af77b261b1b))
(k 7 10 0x22c459f260d0488b441830d96852c3592af1f22fcc925c9b992f9888a09aa97182c986ccc0b94597a116b97cb2623270d1958c14d8c1508305468d06abe692388c126af95ccac7c94a435823e4c157a6d7e17ea30f95ca1a8b10daf90d5f896a66472b0256830d608af7ca6d9303))
(k 7 11 0x12326c91adcef4443f96e55ddf1318e999139a8bf5b8a177bfc659353d4b7a587f31caf5f8c72bc9b55993171ea8988bcb445cd14fc8e232709f3fcef5b972608495174f9deb330422f357f9df2350886acca08839394b8babc6a8b72ccafa09334dd2386bbd9224660adc8d056d44fe1827c96d6f370b7a59254dc5d7f03))))))
(br 99
(br 138
(br 100
(br 70
(br 69
(k 6 8 0x5ca744e88ba5e89acd266f142538a1569fc0ba83284fe44c712e5262324bdea8352c9ea3256d7d4eaf)
(br 141
(k 6 10 0x1134c40de6194f4f8186196a53df4ed4b5eb510a3d554f4b6232714741a4a89820e8eaf21b4f1227acbd4f19)
(br 61
(k 6 8 0x2ccb10d530abc9d15e5c9eab514b40cd6095a7c0cfec30af4889695f35262a8cbc254fe52d273b83bb4938af2f6a5bd65e0de91d3e06a7)
(br 53
(k 7 10 0x14e589b458ad453d4e2fd46911262454622e97bd54e6722212db4d7d622c4c217ea31ea8ca9d222c47aa9c3b57ea32b6a25512225e835888bac4b53e4a7c0ea2214a324c5896a5cc0ebe9d0de28d861a4a7c0d6ac1)
(k 7 11 0x26260a74578ed5896a609fc8c9eaa72662c5da53a8c53acc1b54e15e5fc1dda9307321c57518b127436abcc14985fbb41dd2d76acc58857d2ab12b4fec313a608f53092d275da9325cac5a8de25e97618589542c5865ab04589daaf2768e0ed51abcae15e2d582b30c1598c156b0cfe1626094b57c5c5893b57bb5265b)))))
(br 63
(br 86
(k 6 9 0xd53e4b13b4a125430895888f56093f15f27185da46c5463640e474f2227cc9d4e7b2364b51b25b5f47893ac496c44c14ab0c28692538c14452a8b)
(br 78
(k 6 7 0xc1284579bc3b6be2bac48b95e45c47bb5629316a8b08f768ed2255e15e911a56a2bd0314b57c9d4e7b)
(k 7 12 0xaf2c47ca845395e4fc8f58bb422c7b5788b94c869844b93b49bb44795ea75889e93542d50f6445276194e29c93b0c4fd1b93bb56295026cf4a3aaf19319660ba831c516134f64ac3da568387b93cb483a4ec107b3d68f1b20e0f72796945888b130c7b7acfd2e35425ac449d5f449ed4e2234524e25683cb622910b193bd52ab5)))
(br 140
(k 7 10 0x2c65af907b5789da3d62ed1da5385894e5d50b54478ab2bd222bc38a3d6246c8b2ac55abd122bcf540c55a454eb51da30e260aa7b2ac578f545a054ead05f8f957ccc4841ee770d57bb506898ab2bc7cafe4a2366f2ac48481579ed4e9d)
(br 147
(k 7 10 0x3e4b114e57962ed12657c45d3c48abd4ed512e0f68953ad48d8973d91646c7b22d4ead0935796229cb14a829cdab16a8b1116449eaa75a896aa28dac5da710932c4a74a84b926b114244a9daa14653926b1768458f61bd26b929d3a28c9729c539ec37a2d5a142d52b4498a73da755e55)
(k 7 9 0x53a4457a144494e50b542252e0f68953ad44090a1ed1b0f645ab65f44d122368f2248b53ab42acde4594e284a76a889035c369ea75a814655a460f514c5da2bcab2c4368b129e5ad50da2c4a7a9e5ab509155bb68671)))))
(br 90
(br 88
(br 118
(k 7 11 0x2766915120a91d267e123a8c3447c66362565a851564ee0e48e9224eafa5455bbe571111918e76466361cc99a0d562771914f273dabc998af5445452741cfe964ad2f14f3b8c845d07514ee5af527e7791927451dea8d2243f9de1cc8393a555e15f274bd4e5248ca0c99c8d1ecb)
(br 136
(k 6 10 0xcb3fa54a93be9b232560f69f3be466d055d353d84a344891a2352a29c9524f59197093689115665c25532d)
(br 145
(k 7 13 0x23d3f2fc24e46cf5194793e11a855f8a140ddf1b08718d1e7784fe7a939fd3e5b08d848fa3484aa1d0a23ca7c66067b11a2a48d3bd0aab1524694e0c7493f8469535129f19213274788309ec367e4ea3ddecb)
(br 46
(k 6 10 0x24f1720e93d35292761ea8d49e9a94cb41ec7f2a4ef49e9612c95c9e5a2570907b9dc0e335907ac9ca908f3595644d254f506efa5884a3416d2e47aa52796909276948a10f73b47c0e3347)
(k 7 13 0x24f3b13d2fcf596a0a23e331b12e4791a6b23211a5b4b91ec308da584a96cfe4188718d1ecb08d4a84ad5f3f23d3a7b152778af424f546aac2a48c952972561a232832549687b84a5cda20c559ea951ea4a9528f3e85fa0c8f0f6659fd3a0b6659f423e568185f9c55f092364353a1ed5e1c612f546823cfa236a93be1a0f67f4ed2c8693f23c975484bcae4f2d12e1b5420f67f4ec66b24b)))))
(br 106
(k 7 13 0x10d24701242a90fa7689dc0d3a13e852bccb0539ecab579967d13a14f0d469a44e90548d9709a8844c342bd3e4d60e7d20665a76027114e156ad29e5a2ac55cfc808834064682c6c86846c36a32d4287b15277c6d092760614b234fe53a2c20d3aab0bf3f9ed5e13a57aac3f9ec2e90d234de76cb44b94e234a93bd572365a444e8fe46c9d8c8a49fe0a14e8b4f82b47d9aa2586a1)
(br 97
(k 6 11 0x6f6089110d1f4ad34912c19aa342b49525c8312e5995a41aa4fe23495bbd1311046a0cad256950ea45a762b4de2374920e22913fc149084ad07a8a368512a77cb52250c4a973272a495bbe22ed)
(br 85
(k 7 11 0x12f1a5de29c9d38c143889f1965798522ed01369f359693f1ec9f76896a249593f53e369112b969a5de1deed27d53110a795f0d4d47d42476bd4e248ca72a26595e4a5eaed48853a44f51493894e254ef44c26228d)
(k 7 11 0xb949c304de9187130453a2e6a8d0a727e9da567f93895c9c4ae4f593788d464538fe7b9186b1823d91b4ec508d34b45a9c468a222cd21d441cec488d28b2e9fe6b05041cba911a4ad22c208d2833f9231173b151a7c6d4f1111149d4b358f5297198d89111b7a86b46e22713d83f8f5539c453a4516ed)))))
(br 106
(br 80
(br 130
(k 6 8 0x21c5fa4c4addeab12757b2c46857778939bc813f8ef2cd268b30ca791b1664e88b7cc9e7a52c9dbe632a7)
(k 7 11 0x9d24c599268d24a379267f0912e93a14e49a46920de7f29c568fe2fd2653a466a1bcc345c92d64565570754830e862acbf92a447792f49e87817ccb4275263bd463e55615701998308bf2ad3af92a64a1562a596892c44191e9d11b599fe2e46c9d0ab9693af953c8c29d0a32e7a4e8f90a3b2e666194f30df36d2a8af234ad0ef32e6622cab53a74d229e61c0c3095e1273b22c91a66ab4ebe4fb19))
(br 84
(k 7 11 0x1df0324c32b2c44849c351d32aac16681d461248a34093359969124a53ac5314b8419129121276a4ab155cb4988a730d0986925424da46d3b76881d64f92c427e76814e88f4ad1b32d2e3b4f92369d90384a053146884c4d5719)
(br 88
(k 6 9 0x1fd2724a539daef127849da53cb4525deab25a1444999492a3624c8a76cb4febf1235592784857bbd4f05196899de10665ccc3e93b2511f098181c4c33329c32c30ced1eed4261b19)
(k 7 12 0x2be839c4125499c4818ca0c41d2b41494c64e240a5c309313889dc4d0548d028d0a7408cb0a73b6768da050607b40a9c830834094f4ace26f82abc468828f996a45de14f4addf052a27ccb4909f31938aac4987ccb5561272d414fe0af24e627115649a448146826a0459876ced2b49956718cafc1851a2fd038ca5a2bd2314f0513abf40825c8d3d9572312e5f9572d1164394e156ef4ec1522ad))))
(br 88
(br 130
(br 118
(k 6 9 0x2770727665896ced2f83896acc9395a344b66225cb932e57274642ae7e9383693acb97888996a49244b9566597e56ef)
(k 7 13 0x12332c5195e8d2fc4ad2377aac4692746455bbd3a930cb25a32d5e8ddac52e5ea3c641274b938af9789e99d2d91a374f4695aa725a98a5644c24e3b2b7791b48c4ad2665c9c24e2665c642ad0249c50cac9cc4d26ef4e92746455bbd5a40c55abc81a362ad2b3992c2ad1b0bf2b5792b8192b2ad42812924b4b64ad432323695c443d95657c9ca7aa4a86569346c24969de256ef5691b1df2b4ed1ac3))
(br 140
(br 118
(k 6 12 0x6120471558715f8ef4bd2d2bc38b2d3b24e97bd5069d1238492f7aa3425c83a38672bcbf15e839d9966312e1eb4741a566589c907a897e4bd0741c36768f)
(k 7 12 0x11e832ebe49798699c34949255f95646c23df32f1f327419f497a5224509a684a64a65d3c97a9d09498868a77ccb486c6c548f9308cb53abc86c268e8d22640c84a85de1ea8d1eaab53ab45f9567795912607d9da1c93419968f1063be46126712ac2e91a8311b41bbc86b2cc329998a7a5303252898619d91355be64a2574719723022a0e8e959968f1431974d9785095f2b15eaba3c4e129d))
(br 95
(br 118
(k 6 10 0x2742152620f3b4ad3a7f086a746d4988484b4ea4e564ac49d2c99a975f3593f1ea22e97c25277b1eb4b3d84ea2217cafafd544750a57cfd568d0a59ad1a2355608d4b67eab08d7ad2c83ced06a9)
(k 7 12 0x4251741929555263e5569d22e276933e85f56850a4a84accaaa529da56934e9fc4b4fa4948f48c2acee47cb43f8ee559252470945d07554eaa455926358ab46dea24624d23949f288c5c7cc949294b1ed1b8bbd4c21262ac7b24d2254bd4fa4743092b96d1c0c28ecaeaa9322e99a568dc443d9562ad4249c8e128d))
(br 145
(k 7 11 0x40c498f72d4ec94a707b1272b4e83dd0d2d56c249395277bb41dd3a27d52032b2d3b2529ca493f88bb5deab061424fe7792727e2b96652d5149d5f499967f12949a661f64aef4ea848482d9f430c24a7568934cc9f91e1fc8fa7c5c8992f4fe1a23e9e4351d95c253a08f53e7620c20d228532e7f5152419c8bcb51ba7832cff51585499f94977c449692b157493b88f49c25da8d)
(k 7 12 0x1697ca1459986ad1275196624f5951d9616c8f256658b67f49a7417427e4e97a4c7b4e84bd1b5b13b2b8483e5eb2715a435eb2f5388d11a2ebd5864ac2565692aa40e32b83d44a49251869595c9dda971da888489093b53b3f1272f126848fa57ddaaf4684992a2bd1a3ebd4418ee8b871848fa9d0fa4955e9fbb552ab)))))
(br 86
(k 7 10 0x1ad7f172325fa0a1ad1b0912b5fa0a8cbb43f92e5f9ec2048d3b63208150a267f29ced82a2c29e6a3d5da17c16e6b133bc8988b77c654212ac10fe9107f29d224d5828d2860ac324699a26102853d54e1842150248bb4889eaa7468f944496b0c4465b090f950a7488bb44850a88a9ddeab)
(k 7 11 0x46a74498545224ea1293054d3cef49c451aed11a24c8d76afc4e93112657a448495e4e9074ad3e445872725661bbdda0852467aa710922d22931da9d46c147c853c152a1f319083538ff054e8bf48c4752648c8ca0e363582849595a4e0b09044d074ac83a27355ca4e0a8b468f92547ca848d4643f853cb5de46c1586c1))))))
(br 118
(br 132
(br 90
(br 147
(k 6 9 0x3d5071b0b14057a889ea13f3f959ec20d2b1ac388ad3d8c3449fe7e12e9f30c44af69a4cc6b0de4f8bdaf9fe0e8b15e2254e4b8a712e895e92325d320f68f29d62cb)
(br 84
(k 5 7 0x1d42650647912bd2ce1b48392e71236a2f512d8388991820ea3378d93f112ab07f9face5711)
(k 7 11 0x256232b0ad8b8918ca567b2324adde8925a8cc1c968ef908710e307071a0d4455bbe568c81fd7a889ec3891146aae47810792260227a895888cabc8ca46cb488f514e54d56cb38871244b12828ca36f50b18dabd1b39045cae2246d1107acfe3648d491c4cb959fea2112bd24695b2e6a1375ec6c5e8ab889972b7791b4ac264e248b2e3297)))
(br 84
(k 6 11 0x7aafc0b6b30ea93918268e2d50f58cd9c499aa8cd441c526134ef1c495969d52e5fcac5e87aace331b26e1c48d6a93526ef50933d4af4192338b56a21dc933d43e92d2ff4144af4eaab)
(br 94
(k 7 10 0x6d4493af507b9389bc6d06197194ac9588365c9e624647f49e47052561fcf6bf0933c83c93b2b1131b77aac20d058da564ad1b2468d98e6a32c4a9632d27a98a57059392d257057785512b58c1465a3695bd63297)
(br 88
(k 7 12 0x46c9e84a9edeb2706d0a1c9d33aaa7597192460da7b0e6934a9ea4bd270a39f9672b46c969272382a341ea8d3d87f2344eacca18308e68d356a29395afc96a4648d3a08319c77af9244a9ea2bcf5a197caea0a7ad451a32cae954408c238a76320619fcaddeab0d541656091caeaab299495c148cb55261948da57052562220a6a9b65a46c96c9c95c65ea97)
(k 7 10 0x96a32972bc3b946498932bcf6bf1236591a196558caac468aaa34978c95e0aa9c5272b5f9212468d2431955a74408ab309052fd5e2cc4adaa9708193c143dafc24632ab7a82aa34254c27a8b7cdddeab2fc12eef9583d93c1622ad19649853c444e87325e569346895a6a8d5f92312665a373512eef26257895a5c7b4984e92e9365c9e0ab9)))))
(br 144
(br 136
(k 7 11 0xef55a545f842c8d56ad2469f8f5246855f9274baf49684f987378d97e1ea892824fd234ab4556a91234ad373d96646d2b4b91707f65cfcb348e864ec9bc6d2b548919a495945a0aacc3778c3132cb4ae4eb5)
(br 134
(k 7 12 0x3caf4bf0851234b9f96646d2e122850f6bd1aacb91ad4224d1a0855a2421532b35f89dacc44af49da5ef55a86aa4cbd17abf17ab50b5356a21dc932f4eaab91aa40999db456624ca72b4bd918b32bc0e36d91a9abd17a4cb2c2a69a1326359ced6a4bd3b1a44c9f5aa2cdeb19028a1556152970792a49191aadaa4bc57aac264d248d22d5276c35a8a7122b31dc932bd92ef)
(br 128
(k 5 7 0x77aacbf0a95faf41fe965589d0ab4295eef8db245e82ad2d5e24f2365859a14972a497bbe36b5)
(k 7 11 0xbd14ec9256b517e688bf5697a224449a4915acd4568d15592d13d56d66856486aa144b966694ad6aef0ab2fe4a4b4ab2fcb595aa44e84994eb313b345669d6a868a7431956494832656685648851ea3d52ed5548ef098d95921e5ab3b3d55a1ea8912653a6b23106918a9a8e838da56975e88913b32d4f23246264a728e838da56970539ec999d84ccec3d52e489331b31acd6b19))))
(br 84
(k 7 12 0x88cdc30d6a435014b42be1a80a233f55a2480a223fd2d232bd15177c450623b113fc8094588a25572314756cb68092d464504c258c342ac057a2a3374648cbfdea27c9bbbcaaa56556460833ad1441d466f3f88a5c57a227f82c5ff2d4b82464b2d10a215a27ac643b84eda2852bcf58cc343d6a296c451a435013d461c456a4fc88bbc09b4796bfd56b3)
(br 90
(br 128
(k 6 8 0x599843d966850bd9f888cfd22971129ea4613f112f67f271aa9f821d2297272a2a5a8941888a7296a25235589928a96a72890ab449224ccf566ef)
(k 7 11 0x25af516220d2229e460c2693d48559c6415a9127e7f9e883214b325dea1233d1672b9a89e9eb3f48e4e48c578e2b38cc14a0aa206159d7539099a89621ecb348a16762c43f9eca093958a2423522b35781c6a28c9ec3be969ca241fcef309513bca2975e841984b30b12368e97167197ac344dd2314e7a8feb3428accfd2e25e321515752d48a8a8525a97778ef26f3f48e4f11))
(br 150
(k 7 12 0x5995e7aa46a212a2a29151c7f42acdfe15f270af4e8892bca0aa6ab42bbe02c912a42842ace0ad115d4189d3444e523829b51a12f3fc7f59d74d1429113fd2e214216baff8c92393ac43fc7f95ec91deab988832ae4624eb144413f5d93c048cbfc2ae0288bbd2ebd)
(k 7 12 0x15657b243bd56435059dac44fa321deab25e1a0e2589f60a414a0aae02bd2463d477c359225c579eb350b12be7e4de472782919324465630507faad92f520a41592af9ca447a923868f58290d2f4c9058cfd063d92e59c14fe15e5e841abcfec90bd3d44197b019fa4705938c924664c34558184893dabc92af59301778589a285162f50793450a7a97a1f4419ead59cbfc59c16329d))))))
(br 128
(br 90
(br 141
(br 119
(k 6 9 0x12d12d43682990af40d2f86844d0442d4c2acae7d96b24578accf5118691155ac43284c90958a5cc19e91228296a2556bd08197b3d4b85ecf50d4488195f3d59853cf4b30835eaae46d5)
(k 7 14 0x8889761c1442836c452e9910a4bb241f67a4e55e2b248c343ecf50ad505513e7d308891f50a07b9f9fe551f52ebd027c4f96261d767aa115d64abd118283dcfd23085284af9eacdaa28eb1324b320a58992c1099324b1a4c8e5a2b2a3cf427d061ad2e3dcfc5393e3dc8cc125a895ec9c13e752462fd672d88888c343fd114b9272ae472d5884192d3ea5c96a257aa9))
(br 129
(k 6 9 0x4bb244eb54b128aaca7cc326a485de25abd3bc5e9866a92d3053f35ad9ac9289f265070ea899a92545c91a0f35a59ec598ef918c125c3dc8d7a11e77c8d622cc9ea9e77c8daacb)
(k 7 11 0x24e20f2d9aa644b9561fe964b50a1ed5ec927a86883a2d4216649cf74b5789eacc7b0993be1a2667b2365b541074b22c91b2c939ec50933352a93f26ac126a890ab6a93e3dc8c2ac3f8d74b9ac1cfabd15e21b4165893cb496a46cb5893549c9392791b2daa25c96a4a284992266a32e467f3bc47897225562252365aa44b48393760cd5160899acb52365c9d7b09)))
(br 106
(k 7 11 0x910b35095e5ea74166af13abd8287f06f59a75422bd93271425049117a91a75562bd92ef142488c917e710cb509235f925649fcef4ec0c5387c9673d2364f5972350891bbd562f49d17b355f87d2548527593210bd8d8bd6587d275562745ecd57f09)
(br 94
(br 132
(k 7 11 0x23a92c6c928552a66acb12554827f353aa4aa965cb4929350559a8934941958283cd64f2d459250ca44d2744cd49286d1fc448caa91566b2365a849b9378d94127e4bcb422542224eb3549552ab0ab5487b2ae6abf)
(br 144
(k 6 11 0xf9494918f959525475425f88543525649fc32d4264c9c5f956648a732415596a160cd4195960ea92d2d1b0cacb968c349492c6c44b2d423e50726a4d66661a255649492d2d1b1f244aad7ea9)
(k 7 11 0xa917e48c91d455213f2360cd448cbf5492332454afd3b250d63bcc93d893a5d972d1565f84f94e4bc9e0a27c7b0a74bc9c55bbe5a1927b25a929424959209f45cfd2382c9c324f64b429c832555bbd3a1de8ea8422e5ac91860828b30e4f0560850c741f4eb2d026496975fc940eb2d4bb0c30c7d9687d4baad531b)))
(k 6 10 0x1deb103bc2552ab121305dec90ab7789683a9f32d5591d40d095fac5522bd1b145494f70364a741ecc364858d752d08148d624fc7f64a745899261b064f05))))
(br 88
(br 132
(br 153
(k 7 14 0x49d7cacad424e4abf1ea929425a893abe77cdc24c77468ff2d24a77c646b4b892af4d55fcac465065fa460f58ca0c41a46b516a929eabf549592fcd517a7aaa4ef17a7ac652f1b17a6a87f3bd421df59445235ab2c445ea92a5a0b544892a5b4725b1148c5a97aff2f9cc5ace4929ea969265e8553ba5d1a48c4e96a4bb4632232f51fe32e470d2460a32d2f5fe751965e8774bc9552ab)
(br 163
(br 85
(k 7 12 0x12d15d3465ad50e64bbd444d1b48e0a25dea257414dd23868b516b252de4bbd68612d2b8bf174ad23afa344baba262af898551aa9d2d5a31912f4ae0a273052f4b592bbc2f4ea16b5112d3b97a758685e8eb2f2bdaa262531c5ea2fcbd0f54aa5c3d53a1dd2d86ace4aa9)
(br 141
(k 6 9 0x2722748d59afc4ddaa1ec3da357e970a12f64a86c8c3d52e2d5253d57e2065ec3646a920a91c9c7a8bd6a8ad354f5599053d58240e4719)
(k 7 12 0x2fe4aa93bc9685fd0e4a23503919ec7a896c35259192d1cd238288907f2dacc82c8d4210349d1e7b5a892a0a1c5aa6117a869aaa1a32732a57e23c92c644fe5a5f9268d12a47925254eea91422d49512af5619fc43453599053d450912bd355265b10e499ac96a4aa19253d43fc36a24963217a6a9ea82a3cb5939ed2f2b)))
(k 7 12 0x1fe3aa348cbbc8894286a5aad12d4668a2745357e6d0bf24e77a4cca8c8411246596a5e4abd11b5097e9389bd3493d0425e6f1146bd412688cdc475261cdff2f0f6519272b46d1a4bc979ff1b8c85e99649cbc1f4f6444934692f2b7787b32c5ac60d7e5665a4e4f0528240d1b097358cb53c9c1f64e45cba7f12eefac88332c7b2327340c95a36977f92b40c546568da5c4ad1b4ba344bbbe22b5)))
(br 129
(br 90
(k 7 12 0x15f4d0f64b982f50ef91a4e1a33b13b47c8c9730633052362bcc19594591c349391b7a8972361a4dc4bcac4bd0e223044ba86332d25a418afa332d304d648cc165ccc1ad2e1ed5e2247a9ed1e4468612f2507b91c164e25cc10c141c8dde20e8f1073067628f2330636830af3fd4e4dc3052d9ba9e7614f23929ec91982cb8ccf44b6222473b46c4795ecb9392b32d2341c4ae1a9db063329)
(br 130
(k 7 10 0x53c8d471111671b098a369f23a8853c8c7ca4698d1e4f2d0f61ed5e465274943e95a469eea222248dfe8d49e5a232ff08d7f97eb308da795192c8e369103dd4646465f2464a2c8c93a33470cb939df2907b32e3256e3611e8d1976b91d4532247394a47f8cb1fea79ee475192a742b4858c92377846bfd86c1)
(br 122
(k 7 13 0x6b8b9298dafc60b242fcc917e4192e479a2850f93e907175a29d3f88ba1b413e424ea29d21a7ca451a24c7c92f472521ed5ec99388dd1cbf54cb441883578af318a125c25b177ca0d1e25c41841a3cd623c8d65be44197ec19992d1667ca765319)
(br 106
(k 6 10 0x12d2fcc912d5f82aacd4264a74a9091969de1a32d54c349e859a0ed19695141c91a0e8f25a1b6a32927a1c69a9ca5a2fc35a5c9c8bf3fcef91a0e8ad14e8d14cc99a5d5319)
(k 7 11 0x8b8bf1475452e5fa162223c25d0710665be51e858c8f92468d25a9712ebf1234692e5faa4918835f87ca468f8ca764abd09d25552515de274af9fe850ea30d2aa99683fd3a6095f252ff96c8d1a24641a4a9d08da4751428972ce4a8d2a57e4944a53a60bbd922f468a7425ea21a2839da16330d)))))
(br 84
(k 7 12 0x5e8bf3bcee518772fd572317a8e9ea494609494ad2ef596bfc4dc4bd157a27e48d230d5a951465eb1112d92891ad6220976acb45ec45ea1ea971113d5064e49296a7ad46965744452f5112f45a0cfc55a325facc8c9ea5fb044b5a23f868a32834784b2acb35fc8e1b47)
(br 119
(k 5 7 0xb517a2ad6b2509d91c751113a6087d429aa1f43ea8aaca0d6a10723326670d)
(br 147
(k 5 7 0x16b111823e99229e4627b3f48e5227e60a0c4ae5a9748e8f05)
(br 140
(k 6 8 0x5447ada5311aa1f60b3920a0b3a3d75ea911fe1a2ff98853ea30d9190d1477fc946aa1ad159a7417f05a3a22257477f93d10a5e88525ea30d91ad4575ea2fe0a4cc99c8c20cfa5fd1e1ac1)
(br 63
(k 7 10 0x6496a5e8c94b5eaff0b57ac441ecc15f8c117a7aa5d6a2fc1ea5fcfe8e972582fd0a4bad6222d45f9662fd068527e9791c34918b348e9e48cc129e48cc15f9ec68ace8e2cc8307d48d25fe1eab507b5ad74235223ece42fcf6345664f506851450b525db57e2cc4e8da836aa5e7f05)
(k 6 10 0x2465ac9425c4bcb4bd2d44797e8591a230d0978892d12eb57fbd44b9822747a92eb5304722d6222fc7d29e5724a68a9f47085a7a9e461465995c3e9a26b0b39e9a27aa9dff05))))))))
(br 83
(br 158
(br 132
(k 7 11 0x97a0693a366893b0511a60bd44b52e4455649d1b82ab43c92e77860c6ccb0f2ab9b87924288a5ca13065a0819898246d2f358c81f6375b24f3111997a4e1163fa8636c182af446d820d2d1235115583fcd288a248d897a5d96a1127c0865c9d1b31b057ab5)
(br 129
(k 7 12 0x8ca648d0c36898305182f525a4695130424e793053e1226f6191b2d82ab44088325c44c448ca0a3bcf90f6b1cc622792865a1127ca14969fe972864246498a471b12ecb20a2063211b4f3be467b4e87aa6aa112393c1441a0a2ac648c841a760aef60af46092129b11304f61194f9dec1088cb51260b2c448d248cc288919609ed7ab5)
(br 141
(br 130
(k 6 8 0x545aa96cbca3ab6ff1424b5a2273677f8939513450a7ba7c8c25f2d4693a23448b256a34437a72a127450ad5aab315d93a323d66a215864bcaf6484295ea7d6493cb57ac1)
(k 7 10 0x9192ebd0915ab54354bd91a34489a260cd4689320c157ad59215e61345aa0fac15ec641a59235457b24bd30891b546ab25220f6bd60bbc1568525d5a2468525d7a214975ac440f6c95a8c928490ad5aa48c90986975e8f54451a17ab59a888ad4968b542b543248955af5de11146992b516a4b942264b5284106b39db450ad50459068942845d75254baf632ff))
(k 6 8 0x11949caf8c916a48b54ab77c34569235e96b111926a93b48d7a2d66a192ad354649aab57794b17a65c8c5a97a16a616a868b54bd42cee32ff))))
(br 148
(k 7 11 0x64a546491155ab486ad43be1ad51565abd4888968a17fc8c11ab56886aa7632b30834f89d2be32c1828ad3542465ac9192222b346ad5eb1b0ef6480f6ef27d3ac1182d18289da46609ec5453a1e49196927324c360c155a186ad04b5668d48b25ea11991919609ec3587aa0c6b4693749ca5a76a1bfc46a4eaf3db256b03)
(br 85
(k 5 6 0x11953d1117a7a8f59abfc7a9a248cf98c9ff2111923646355192351223268cbc569a25ebfd2f09)
(br 100
(k 6 8 0x1110973048977c343d5fe3fa6a8c82d5831977c0c25e4a4b5ea12f2d3d62225e9706f60c6441bbe1b1b)
(br 90
(k 6 8 0x1970d42460897306324488cb05ea25c869fec145925183191830d0899aa470907a9bd1246c4596bd)
(k 7 12 0xad0a12b48cb05eac324a7a94f0ea8922222ccb4492f3fd5a979684b11297a9ecb9182149d7c982274970ef81b06966b22c304977a8ef0a297106c186a231b0368dea97a92f2a8c1495422751acb8caf425d2311b4bc85fe2648daa491a3449916465962a51917aef8da5e1a15f1b2468d0bd8d92d0892057b1965a5e12d5))))))
(br 78
(br 153
(br 85
(k 6 9 0x25dab091fe1235e9ab391aa68a5e128d05ec86462f4d583925354f57c85e9ab390cb3465e9784c647a90d1eb0728a7aa4b095e88941daa48df2a9)
(br 100
(k 6 8 0xef90bfc20dab071065a8832326b6a835be64b03106358b50c13e68a2f48d5aa0e3224260a2ddf0d)
(br 106
(k 6 10 0x284bd9292d7792d548b50d6a916aef90bfc48d27071425f90623491c65462d420df3193592365c0c4985fa32bd2bca38d8f52f4a315293358b545891a5c91ad59709)
(k 7 11 0x2a45451ab92b44590912e91c3596b520e3e5072be32464b51523890737afcd624aa93bd191830d17eff8d88192d25a8cd6454c8e129765896c2484d6496bfd1612eff2cb073e42fe82434f54951a7cc0c2fca18387aa85824ac8b25ecb4bc2526bd))))
(br 129
(k 7 11 0x34525414f524a7c87aafda2d5082a655a64856967376a9fc64a4a7a82d47b32cff210f665c5dab430b52660a2473b46c91b2dab27092c1592182830e2106b348a642455e41b256a2a2f91f2a108bafd6624c8332d5e5a9c42d51e5157ed16ac6486899828689ecaf24292acdaaef)
(k 6 10 0x83b54196995a99241daa44c4b99307a19fc6a9eb271aa86bbc11996ad48cbd5fe494f52ba7f06aa852e60c649192d3556660c9e0b1b)))
(k 5 8 0xc930434583050bf2bd92f513250896a0aaf488938b32adde9920683a845fa4642d5)))))))
(br 96
(br 138
(br 90
(br 88
(k 6 9 0xaf11f8195e9b1034d996286afd1d5e8d0af95c9c26c8381886a0d5eb712924f1b2e881a0d3a29441ade1a9f13620e061fd9645d5913f81c8e3628c1f647032bc57b2e1aef)
(br 100
(k 7 10 0x1292071b22e34917658b7236069d0f60d2896185394b192029b9787f46c346191b2753640cc35b87a9ed464bcc39391a950af40cae17c26c8d4592e6f1fc2b91aaf8d93f11246cfec34bc076693fa361ab3)
(br 82
(k 6 9 0xfe53c6cb907d186653f8694bd4f0d2061fc53ade9682a7429d7225ea70af469867f8688b117031334bb2d3aef2362357240c134a5a7665419fca7868b928c8b41c77a42869ea3bc8d81a0d3a9f)
(k 7 10 0xb32dc81a7c113a5c253e27c34a246184195a694f9fe1a1ad720fe5792ab721a818569a4fe9f94a344681fe36b340cef618af15e95a064d5032bca48ca4e37a461065d29e6b1b2e4959de2dc77d663e48cd2234ef116b781a753f05))))
(br 100
(br 134
(br 70
(k 6 9 0x1fc975295e5b9bc578525375f12b4f51c5c2dc9799946254b31dccb3fb0c20ccb4e856c7caf49820e331f45caba56256668bd7cfe8b)
(k 7 9 0xfec32cca70773f8f91123fb0d16b71163d54e26cb71fd86a30c322d2a1fcaf22d4e3e5459a8535ea818cab465916538771bc51c5c8b11f81a9d3640c53a8c7c8d28b5ba748b87f2be66186a34a89d09b3fc5c58880a6cfec33b8274a718630cd27fafa6c32c6516a5))
(k 7 12 0x49d4e952946192145966ad2065291a07f61a54b322c12ab6ccd1a5898653c0d5b291274a87f2551a057a9d470356c6c1be06515f23e42dc9b8fc0d4e4844696f030afc05365389b254a7998b7a2be51629c3e4fe22d1aa304acad4645adc968a54a430a373f81a6c81b2e2e9d))
(br 130
(br 97
(k 6 9 0x24f1d2b441d222de3a5286b1fd1a40cf914681cd55b2912a468ad53ae40feb32565615e0615c59a0e6b1b)
(br 83
(k 5 9 0x3995a8da7c1165ca94ad16e20d3e9d93be42e54a22ca32bd5a07f4191f52c9ca34ebbc5c94703)
(br 132
(k 6 8 0x2e51b2dcb115e5ca3640d0258ab42aeaf9589f48e0640c40d029aa7e368d16e2dc5b88b28ebe9f958812c495addde57c831065b0b7b58b79fa44778b79fa8e069d)
(k 7 10 0x2e425335205dead0b97c8b9408b99aa347c837ae63a12b1d3bcf94e84a9df29126b946adc3e57223526254f93bcfe3bcf94ea940af5b9fc51aae0949153f575ca4d1a3e4ef2044fc6c46a4d4a1366591f106cb77a94a58b92d90337add3b5d))))
(br 95
(k 7 10 0x9ac6c46a8c46c244cd0308151c7426c40a8e2ef94eadc2069d24695c34aa846d55528cc6e124a4af46e2e13a469265bc342361a466068108d4b445c6141d553aa999ac45c9f224ca381858c0c5c91a4d946a9998af2521074b869fc434fe4ea8c999463fc6e2ea5)
(br 140
(br 82
(k 7 11 0xfaf92061fc57a05f3290c329e071b08b4cca78183bca799a5c22e6627c8b1173340d4e837ca7424d1a1fc65a4df225c7ca0c0fe9b9995eef3e84a666ef32c8fa66831de4cd067f19693458a320c971de2371f419fd86117330fe57916236af40d1f9ea0d4f0d)
(k 6 9 0x27c0a74fc0cad94a043e8858695a14e8314e99add3af91f2868ef0cb77c253a4348494ead1de3e6669d4bac427e6a7ca2630c7c902b177877c24868ef99ca416e8b48be53a8d))
(br 145
(k 7 12 0x2a50d40c34bbc1fc9d4d996f91deb112a3e4ef5684d8c70d0f531be5030f640d36ef52a9c8e8ad2744dc35630911d2564dbe53a2b53e46c53ae54aa111b4d96e0fe5893f3bd6f0d5184ea6d1b0f92053a4993f032367f2521274b137638689f1427f8da8e2e05b4fae51b0fe0feb79ac361225c3392e21a6725c9d52a6c1177cc363e295dea32c21fe1a778ef3588105b28e1a9513aef4dade668d)
(k 6 8 0x3fa7cef1df033e51b1473bd297ca745898630c81ac6364a423e9561be44bdf294ac61a3e47f42499ac53a97)))))))
(br 129
(br 130
(br 143
(br 90
(k 7 13 0x135136419163a88b5b8791857b4109f2dce62b9733d04da949f2debb291161a57a26d3e5bcb45b8ffb484d95c4a8a326cdac310d584d226eb2bd116b796a241b50e3591b41848cff96a6cf62526d3a8831065b1cd6eb12522dcbda08accf45e8ff4f96f4113e4dcda93ca6ba24e9f26c8d09facbbc45ade5a9d)
(k 7 13 0x2745b96c568cb6492d5b86d5e86494a9b11a9f2dc2346f5ba4464906a34e8a515d46ae48692a5cdad268b0975e95a518ad2dc9115a234c925d2aa3968518da87136b717a4aa5d62c309b5e94622c9b5b89b1372451ab749b448d883458ad2753616f2d2b464a75461ec8b48ca88cbaecdc458f6a113d409fe4b53d91a6e791964d9bc5289f4e8b1b5a0cdaa7))
(br 148
(k 7 11 0x2329b95c4f9ac9308b779fe13b19aea9c235fe16dde1b4ad53b0c7f94ed121a24d1a5d55a27cb724ca74e8a72548d14e9d418b724c5fb4477a9cc336d5c4f9fe7787fcdd263fcef619a24349d1de57ab54ea31365288c9c53e22d6e20c449066d255624644d9172724eaf13586a32a1bfd4eb5)
(k 6 8 0x912d53f3709f4e973271de4fc8c618b52955e29e63123a7a6d3f1b24e9ba3621aef6186b106b717f235a886bbc97246b55389d4dcff46c8d90d778977fa9c46ca2a190d3fcaf96ad68eb1)))
(br 122
(br 88
(k 7 10 0x266af47c53a124351b3fe5a4ce32970ff569511222063e99d763212e4d9664abfe5a4b4b725a8fa671986b2445c7d4d83ea6e3e464a90fa9b99afc2dcbd4ea7a23f4148c8fade1a13f2728e8fa769b08720e8e16e3eb79694d2f632b5)
(k 7 11 0xf906f4daf432453d930d57891af4c97f84d636a11275ead67aa717e2322fd6e9d7c9192330d09b9191b2369b8ca9c5a84debaf98ca754a46c28537231374993a46d4e266a74b88b1b493236a714e52a75071928222d6e24e4d96f41909595043da24a0a7632b55e8ad17a40c644d8af28c9b2bcb461946465164d89b2828b5bc3422c51d061a930f6435162cb194d6362047921aa54da9d931f))
(br 134
(br 90
(br 88
(k 6 10 0x31a5c3fe528f9474ee5a47d295052d9189747d23afa6c4a677192368f87d91bbc5f9473bcfa28c3bcda4a96d0e28c4a6766d2da27cef9d96d0626c48a7ce6b7)
(br 83
(k 6 9 0x4cc1ee333d4d4689368cca49ca7a4cc449193ecf69a48d1f9a84dbbc37a6a5b8851f5df3d2da5bc7e82bd2468f91f9a89b5b87fca42b8f71f8c84b537531120fa61bcd05dec9)
(k 7 9 0xb71465b916c9136bd24623ec32de525293d247355e9353bc45a769b2525b66a8964c049492147c2fc9f8c89b22d6f295284d96e77cf427cb78fd345bd057a05f419968d3bc458694b894a2c94cecde9b0731bd3645add929d)))
(br 100
(k 7 11 0x2745388fa4c2aa9d5b3513a49901618ef0a391a6d4e186b7274b11234da9d2205b4d848d1f4da565b5bac4a73ea5404946ccc8b4985b1b428cee4bb0d624e41dd360de4ba6ddf331334d9de8b4e822d5aef26c909223686f99c654ea5)
(k 7 13 0x51a6684c045050a52a74528424d17fadc9f0a5a88e66fab83463e94bfcce931753e8ff84ac449a529a8a8d1d4106999cd57a5884d602998ff136ef53af453a12b11264e962688ff136ef53a96469711a588106a716c84cceca8508353cd57a4d4999a24fca420e9a3453394a742666725d86b10b127d06a752c644a53546962126555192353a20c9b58ccc137294688d49b454abf)))
(br 94
(k 7 11 0x11b4043e501aa9b44d8ea187558084994eff3463f2114e5b8b732837a6c4199237a9c45adc26e3e77a5d3a16e4dc85ff3312e4d8566331b23eff5389f28f1b12e4dbfd622dc346b31909b0f6a79e8b725e67094e83be376580ad436a665aa424981cd6b3d47cff4248d87552a664dc2d4ae26e834f9871b9ec654e4844253eb50976187b22c6b0d6b54f9960335)
(k 7 9 0x22ca325c93a329f13e274a745adc0fb29808d14ea3428e421169b2b87fc7c4d9221b63329538592526d16e77c853a13639a3626c7b4e9f602c914e464b7419294d884d355909b2dcfb293687d1fe5bc252ab1)))))
(br 141
(br 128
(k 7 11 0x598b29f5dec917f1d1232d56217f1d528952d4a52bd930d13e4b829c9f398ef4bc8d6a64824e7f509334bc8e3a2467f92b1d0fe12ec390891a9ddf6515309b25ea677d94fab596af43256a2bb3d4b41feba5392d4f56a61d441051d1feba1054e4f56a4e587275e94511a42cb49198630cb55e88b29cc352d461b05)
(br 88
(k 7 12 0x2f4152ff4b97f1d17e64a3a2929b2565faa65a8c8b52fc5ec6612f517a27c4fd550a1f5ea30d4a10b6529459947234687aaa44294748dea52c64428c34a9eb2d4b8a2d4454a142147d548549f536f522ea55f92317a2fc9f3be47415a88f92e11a832955eef64c346188f895a3c9e5626e53a8e8fc6429cc352a4751868a38a78cdbc93cb44d98620c9753d457b05)
(br 83
(br 130
(k 7 11 0x1422b63e2d47f9ea7c968c30833fa7d0a14b517a8b52955e232c912ea50af8c84da5d4a8b26a9f8fc34489353fc4b4f59ea3e735a8fe214f547d861173707f9ebd54ad128a3f9355087f25ea25048c92e1925793d14a88c335458732bc97142578af27d166d1354f92e27ce61125757ad45461a9a9fe7abd)
(k 7 12 0x2d47ab0c7a8b54661aa50753d612282af13e8b13e7f8681d4f58cc2418d3d9791922e3e4b47b77c348ca5aff4b8399172d03fcf66b091354f612f550822e32ff1ea08568cd67b0913751d23a89de12e9d9bc77c8e829ac356abd17a7a8f50977acbc4ba7aaf09745c7c9e9ea3d4378f6b52955e14a8b8fc6425c835e8a092441cec8b3483eaf44ba967a20c970d28b8fbbe1ac9))
(k 7 12 0x953bc27c9b25e5abd192f5061cd51a1861a65a9707322cde578691de6f4bad57a2bc45a8c9764c345a822d5a5192f0d6188b08549d5ac34f9a21060922bc9c8345a7c41a6c37906af1864188396a5d7b0511994a3a49d192b27fc7e0a3d45fc3505528ef41447ddf0d6488310541a7c2d506970372843feaa52a2cde1bc8ea0c8b8a154c8cfe254ef4bccd7a9d))))
(br 128
(k 6 9 0xb126a8d06b4f90a57962b508b9a93349c4e8ca7f90d1ff3f0ff139aa5e5a1fc8ea1a3fe6a97919234b491826d1b3f7f9279bcd56abd)
(br 88
(br 153
(k 6 9 0x2d44689fa572d4b89fa56975aaf48b8972fd5225c578feb55ebd42f8af4684dc8cef17a4ad0a7ac652e3d495a34a926d7e2469b136bd3bd6a2d56f0d)
(k 7 10 0x15f2f1969b9df2b16b1717e15e858c96b0d1ea82856506bd5a882accef20a5aaf66f2725612a4fcea4fe8a9713f4b95eb55e93f4648cabc5ac9dea2bc93acc24e3254e4e44c4acad5ebd15eef828919232832baf84acbf4b8ca5c0f74b968972fcb595abe1b47))
(k 6 10 0x1425ac5c3bcd1828a1414b50cb45d4b1ed6a9d5ec9c22c18cef9688132e329728422463136459a61a22dfeb5116469653d5421365b9fc5ba2d6a2468c86f96a6c475239f893979decb4ba757b33))))))
(br 129
(br 90
(br 88
(br 138
(br 119
(k 5 7 0x1fe9647b0ca392b8288329a2752ba3a3e962dc870868f09e3fa7646cb)
(br 84
(k 6 9 0x2b30d3542663f8d68f65c8ca5a461967d479aa29a95d1c32eb32386c24a5886d6415e7f234457f1b1965b8bf259461fc972fe362969da0c9fa2ea3b2d1e23dab2d)
(k 7 12 0x2769493b9fd65050fe4a49712ea15fc8c3255e2fd3a1aa4eafcaf4dd7c414a71aaaf658a55fd0c4b451e76af4194e48ca55f8af65c642fe1257828eb32d0cba6c24af8684dcfc4dafcaf948439233fb2d3ab7123444a54d8399f48f20d6e9f041abd962bd1a4b55f22282a46cb12996a364eb253623c27f233f8a5a46f54ad1ecb27e4fd1f2d95e9b11e424fe57a0d6e95)))
(br 150
(br 75
(k 7 11 0x1fcaf9ff3326e23e924ad1c93883a3c6cad91b56d862a5192b71b4196c4fe468f91fa3841994d523c8daf9258c89f939ac49d2a20e9564851e5727223195e91f689ec2468faf95f9386495f88d6e7e2573f05b6b6bd80a3c5e942afa3901284618afaa725ac97421edaafc8c4e9a2c98f84acfdfe9b)
(br 61
(k 6 9 0x9e48cfe9b1fea708364abc51e4e6194e1fd369527c9187f5393d48c39c453e29a4ea0d5e2bf2315f91c041fc5baf93d4ae4e8cd1d1ebd07f5393f20c27c8d36d1)
(br 68
(k 7 11 0x28ccb0b636a6c8da0c4797e6b13653839a9d7a2fd52751fe26da20e68f136659fd7aa10a95f91b578bf23c4797e7f93c4a9a215d7a21c57369fc20c5736abd36222649fd8611e3fb4451d013faa5473b0fe4dd4620aa39b5063445f95e6d4d8478fea90e67f9b596b7)
(br 131
(k 5 8 0x8f0fe4394247a8c5b9330fe5b90d4655f4736a0c52d5b4f986519ac23e463545fca4da9b)
(br 54
(k 7 10 0x870fe4acfa35a8c5b96105bb46b70d9d89f2fcd6830564ca87109aca9a196227f5b88357b2c2dcfa1ab5f3f8cb4385ba1cb62668fa52b75f856cfe8fd1d069b0cb5393e5185b04f4389ebfcfecb5b8ff2fc1f6da5b93c41a7c5b49e8721a6a8bd32e7e949fd3723)
(k 6 10 0x1aca949d1ed11294a90e1fd4e16c3fadc3f8d62dc9c3faa51ecb09f0fa57c94d253338a3cb61293fd1a7108fb6a4e7d2784f23c5ea7ce627e4faf4fe9b))))))
(br 132
(k 7 12 0x23c973ac8c91d34ac94591bd44ba472529a7f83f91e5fabe6b91c34928a0c8e1b0117a4669a29249e9ad12565064e91af60a34424f534de82a2af5ea26f1b2322a495a0cac3f8a32dd1f2386d1c4fa1a4347fa37053684fa0c9b1473fd36538731ac4d96d1e8915e478ba889ec3d9070710649d19aca2250d01a388326dfe975e8a326ca5a6e890929fd463fd4e7b24e4de22a387b7fa5da33d)
(br 134
(br 156
(k 6 8 0x4ac4b925af93b8c8a325dde0fe6d5ba74a392b47ebe5b8a09971f7791f51e32af0972be8e649de283473be7e296a94654b1b)
(k 7 14 0x51936ef0faacadc57e7e7b15f4da3226dde9722213657c7d1ba48b794a32a51364154113665c8d6e496be4ec9b14a23c9b91b2dde27b2303694b3b418e20c2d14d99719196ef07f16d4a26ccb36add3a0cb778cb5bc7d2b23e99c655e48ca914f11f4791c6447d9291bbe3745))
(br 146
(br 82
(k 7 11 0x1ec3451e5d0d68d07b4b90e26cfe6d1de3e85b25cba368419365d1b4fe21c7b0a94797435a346d2a85b9528311ecb21cfc419963dabc07f4dafcda2528fa5c8f1179ea527f689531b1063593e23e8ca535d09b5f997393681ee3f811464d8f635ce5a29d)
(k 7 11 0x26c23d964a5454dcfc4fc9e97a7f4dc6c8896e4dcba16e7f21c6aa529b13632c873f25227c87146659fe729d14e4f5294f9014a4ff1b919b423f5d3253a52d113255e4f49babf1113668b267e09f5e9a294c6427f452a86b0d7454e87f8da6e467b0f647d3616cad9ec5f9ac48cff2ea6e7e22264a6c7b5786b1ec91a3e9b4e8565df233fc3be470127f2916951682505fe64c7e3697))
(br 130
(k 7 10 0xff49ca2a732346c779962ba6d2f6362953a29a6d2f55f19137274af8c86aa6c47b2cb5cfc3689f1b6729d9196914753e4719247278dcf45b6364e919ae91bad927127aec467e1a33d12a9d91ca4136b7948ff3d8d5324a0bfd2e04936ca54a27b1bb492904dcf4da5e84a9ed3a491a2750af3e84dcfcaf368a54eade8b1f)
(k 6 9 0x5e8ef8d8bd3be473d091a0ed14e90713a8dc8d7a0cbb195f47a68592d2bd13620d695292ed19ec64a5868a74b749e4629a91af632f5)))))))
(br 128
(br 106
(br 119
(k 6 10 0x196505371f1364f5662f4c92cc89a0c6c0999e937474d5662743f89dd2cd73d52c841128b9ac542249f0d6971fd661ad460ca44a3c97658551e49d272bd3253723)
(br 154
(k 6 11 0x2cd231159d89caf5433f136aaa8232e96af10d2f53248c2445e7e839868b24659891c3412238c8d7e17e0e8d2f6122963269f1541d166b1669f8bd849174551689)
(k 7 13 0x4e67b2309f2ce46274af9d917150f665916578bd9e97f2509fc94e2448849c4c92368fa268224a9e95450922358bf4489caf4ff1b27444a4b0991892d0492b244951a1e49d9ec8ebe9b14a3d9161ec8b57925598654f48965892b25374327e8382be7b470fe5d11a6f599692d3254257a2cca59b92564825d96599594daf64727)))
(br 94
(br 134
(k 7 11 0x5793f350e264a6c4b5094d8554de9b2127b5791f2da26e232d9fa2437992152c32da84a368e2bf2d889092daaca133f9aa5c3be6e444aca13359facc9c94790a9423ea7d85694251a53c26cc36d2db6916e4c95309a0877c6c9d4b44cc253f23)
(k 7 9 0x2dc5d2148c9f91607b47d6e13371099f87b1422969e8b06bada47099b90904d9c4f6a54e86f5055932453d3f4d89f77c8c388ca909232a5279ca96372509fa7491a228f123a0c6caa4fc54861c8430ec31144a3c4b94f91c6cfa26f3513f4ed04a0c8e132d))
(br 100
(k 7 12 0x12a7b13aa5246468a54ea6c5c8b94689b2353b15057a7e22e3e8941c254aa3ea6c77c6cae1866d0895196e4dcfcaf12a45d3c5392e46d124dbbce641c2dd121ed362360f295053b2d12e53c89578c311a4914e4ba7e57966619a830d16895b83fd7caf129494b6cb6b73f1128a94a91d3c9296e30d41235171f4d852a6c9709b5992e0af2d5a5134112e5993348d41496d21127d96a345988b52b0ddf0d)
(br 82
(k 6 9 0x1522fca75ca344894227c1fe6ec33284fc9c35a35733d2b29d23611b30e7aef2357227d3b151521ac4fa2dde2533f3bd236584d93535a344e8a92447935a7d7e23c9726e7f13577a6e8b46d870d)
(br 76
(k 7 13 0x4d49b2fc4d97e84a341099a96f379f8b959a473d2744442cd072692284cd4d68d86d4d89526a6d25cb309dcd52794c1d8647c88a6b3f0a2cfe22236468f16729109a0a75972d11f65909448b94a477d64b708d969df11065c7e8a84cd67e2235f4d45cbbccb5984d4d70926a77ae484b2e470d)
(k 7 10 0x6d96a6cb925a41e4e0da49d6651d3b83cb66ac320e0c3adc1d3eb72364d879244d64345d5c832d532d4356e4dd15127488735489aa44a93fcb5871109b4889a9ae120b7231173544572112cb5b92d23e47e5a8da130d24e5bca486a2a224839f43fa465b1111545859aa489252919685cc550784cd5868d))))))
(br 83
(br 94
(br 158
(k 7 11 0x28e7facca5d35230579bd663be47411663be471125a49d1b8485bcb4c22dc9d26a5b95d530fe579ec9196f4190877cb5411069b95c8d0fe579ee228909f4589707f4e91f416589392e6313a7f3da84598972946949cef234d64b4a512d2749f2325d36166572dd1653c3fa3f4326eb78fe4bc64f6d1)
(k 7 9 0x116659053d5193da843a8c222d121ea9711689b587a9ec7aa24f3411355054d4492e4dc9ba754b210b79694a9192e25d1649505464f6d112e529ea3bda2294974586315c6f13aa525c1148d869fe1153b234d837a952325d9733))
(br 100
(k 7 11 0x3e91a4ec944853a25c8b7fcb422e9e5789192e9b7f88d1134177c344683694b3749cf613348e1a9b223430616894b4deba122b396c65fe1ecb311b171eb2757ca412e9b32c2b94a8b488f54b44b9130d2e44d9868229a434ae890d23da5ca59089192e9b0d28b09da19eda31f0d22bc8b4688ca2eaf47e422525cd0e2315)
(k 6 10 0x22e6a88c548291f968ff919164448d08d9ba3f051052763f2323f1565adc1df2128677c467a1e490a742dd1e7fa2c43632af6582233d4a51a3dc6c3d91a0f634c661a8b11a3da75a2a5)))
(br 78
(br 138
(k 6 8 0x1c48d414468cb82adc2bcbf468bf16e1ec9fa1ca642a512a28c3492a9b12ab790b243bd222cd4226c6494b193be42d5)
(br 148
(k 7 12 0x91b4427ed191b543092268b2413e5296495488f5355054b4e207b92a94a2b55a20e2a503d92f1f41d36c91924f54ad590d0c27ce25085f95e5291ab327d2212e9b122a50c241e5ad568c643454a345056493e3441fd66cb6ac9c2349f5f871255362451625596b7)
(br 143
(k 7 12 0x9f6a8956485fc94459df0d4653952a4454c7b5e8976aa84272968d5416ba869c53e4a8659176b092a6cc20e27b26cc92de4f3f038abcf6795ed041bc496b27b4d9195283dc9492a8d920a577a6c565414dc95aad120e5b822c9b2de83071a34d5e83689726d7a68d1c1ec9b4bbfdaa3bcb726cd125b0724e7787b3c83da6da34d6496532432cbe92a7ad509b3d8d58cd354b21)
(k 7 11 0x21a99069909a2a507f12e9b09b4a996b73be429283bd4a2dcefa6c84d111668d061ac909724a8cd4d4226da2116b709b8395c2dd16224970e2a54d9a6421365bc849fa0e2fe46f50cb46923196c94d92d2fc715bc3682bd06d2f48394ad18c848d2d5351a4650ed18484dbfd071466593677c8c3467a1fc9b1c426cf2688e2efa6a9642d5))))
(br 138
(br 68
(k 6 10 0x414692228d23686a9427e2355e5794a3626cb711657c861ac90c64696e445522848d2dc8b2f8c948483c452a4a48f65857e569fa3d0d77b0c32ca908b61bbd221663bd17352a542d5)
(k 7 10 0x1a48d65adc8da9416e254ae47c1422d1ea54882560b35236a93be22c3052c449691a91949118d84589b2949157c861ac9064a469b1928b0a564abe4214b77b0c96a46cb13d4d996459bc5fa94c94884d2b44593e7d29542d5))
(br 106
(k 5 10 0x5044db45190bd508ef17e1b390519370d12ebd13651aa68226ca94894226da32d)
(br 134
(k 6 8 0x2bc25b4164a8c3d8de528713bcea9b09b5e9928b1de27f415195e27a51d055345adc28cd63d85ba54ef4d93512a2fd06364849112e3f8be379c4324a5a6bbd16c3)
(k 7 11 0x14b21122264bd508ada8c9b2dca29fe50e529928a9a8735b9febd0af12a77a6c534daa32bb26432d13252845c6468cb592284a0c857af526a9e8bda093d505fe12a4c96e0f26f2dd7b4117ad1a286d2f41b58654d7a48d846188b5b87fadd2a46d7b4108b5bb465b05))))))))
(br 84
(br 95
(br 138
(k 6 10 0x27c07f8da04f9237112e55ac31864ea9420d1923647cb4fa4ec9fc6d1a0ca7d11b1b08d9287f535870d5288f919a2c940ff3f91c24ac88da6ccc96c5d3ab1)
(br 128
(k 6 11 0x2cd4d1623793246d86a5212243314ec9bc266a50498ccd0996836a364d5519bcc47c8f936ae49bc24114d62da964a23697619232671143447d2e48cdb2521aa9cd42764a86a9536bd)
(k 7 11 0x29486857928b615d36bd08925e224452312eff9292527409d35a36a288a32a5868a524692a5a296326b25a9b7aac44844d9213e5072d0fe4ba3648d2d27537255e84da74a289b928af4e54552ac61a24a4daf4f92368c91913723a28aca9a9796ac5eb1f)))
(br 80
(k 6 9 0x3d43e60225a90c7c4266e41d73019a84b9f29d47c7c9094dc064a29c4b9f29191b9bc7deabd24a5b65a465236586194d65c65214942bc976584bccca361cb63e037cb596535dec32e62ad5)
(br 75
(br 94
(k 7 12 0x106651d65b4535420c9930ca78cbd4779fe7a8485aacb26c20f23494c290cb423482234d540c653a16c6b26d633302c475a2d061a26e4a294d508b1d6433511b53bd461879a0d163230cd5494f91aa3aa8a3093b411f292cc44194e92ac453912494d53cc865b1f28227e6a928550e64e9d4137532831b9888f849965b01)
(k 6 7 0xd513a52877c55aab913a4644653b1f247156ab2c589ea1c4cb197156a93f47c9fbfcf51f232ec6196918ab565ac3))
(br 70
(k 7 11 0x1ea86adc16684c04a786884a4ca78aae41ac209728496e0216d6e1ad4ebd20223d624cd3a1eab105954d7aac6668f29cce3d43e9eabd354fecb09ca961a30c57a5acb7a8bd3d4868f97aac44194e5b923295969d9987a9aac326a6a9517aaf46ab2e3e236205aac311e6ab2e2b19)
(k 6 10 0x52886a944954a9d65ac47f884a669693a4cd25424da4954ab165b545391e354f55784e9fc989f23e53a1f2cb58a3c6aa6252bbc24d62af99852c6c6a8f94c65a5893acb135514f54494a7ca2e3ebd)))))
(br 100
(br 78
(k 7 10 0x101136137218089b99c941df3fa28ef13f4d9de979281dd2258c643da42ef52c34809394b47cd1632106659fc7c92e9b266ef9088f9214b91927e9b7ca048f9de4ad513124b3f9489b32c518cb3692229e632d0989ed4f458fc1426d222dd463f8cb26e66484cb8b86f29caf9228d14e7f2dc308f9354de22f5553a6d0212ccb08d65c5c3f87b46a9cdb15)
(br 138
(k 7 11 0x22e1b6668d845cce1a8d0da46c8da451a26b0108b1169329d1a912c61aa50be45c17d028b3f830ca430c34b949846a2c2e4f66d0f6469368153ab42b542204a1092acd4261468811dd2226cad287170a129491516962948d2b6bf4f4584b946612448b9b5623e53b26c2451b2517256a2d26d5)
(k 7 11 0x3d4d52c429c38aa32946886a9d5a21aa75e838a35aa0bf2260258c6c58b550b2d0ef5890d8282361a10d96a3652931f252894cb51aa707b3e4fa1de5ab17a90508336cb496ca4928ef86a5ab16aa44539de5683cae452a248fa9d015e8a52564d87d24441a4e779b6521b47d80a4dab21)))
(br 95
(k 7 13 0xb14849091992a746ac5408d6a94aa34e962355514d413ab108192972544911b4e2d58ad3ca49052f4d5389731f49cac0ff015e91913a2062a22e83528a79bd667f6a9631b084a05ea24a4a62a829b53a129404da9311f0718aa034f414b3499251f46f40a744b825cb48120a9336ac5aa1b489092d66669d24a49612b1088c350a2aaa09f29d92a6a485096ac057a9b)
(br 130
(k 7 10 0x1154e86d09d36a34368fe2763e8358b2c53891425622341168d2b5229329e2a1069116ea34eae411b274df4f1f3473f9271671b3684494e6d14e970fe274da8306d4b9074758931112712c4a2a62790833f8a5a2a763ebd)
(k 7 11 0x2dcda7a92eb10de4984ca5d3a58b54435214488da260251c26e431f5388d3bc7b101a3a6d3a1ec4ea6d62bd04e840a451af514227506a506d204a128e5290283266974e8a528e6d28562d5658428a53d4f2891f228f1b4ba122cc86a948dbd4f22cc204f69721a8342a9c4089b0a553a0e3e20c9b99a74929ea49442a9d2e2149d41ac57b19))))))
(br 90
(br 118
(br 87
(k 7 12 0x9aa7f2d01ab4b3fcfe420ff3f3be5b130b796846ae4d51222dd632d1de5b889559ab21a5c5c4599629d361168da5cbc2dd964588b112ab1129b136975e88d2c458d351577ccc5889b1ed7a3bc2c5363daf53a5c9ab2710d4d4a7469de24e8c94177a240d2ef449193bd62971de8c94b4cacd7b1b)
(br 141
(br 94
(k 7 10 0xa911e33a6c55bbc509525583f9526d4fcfc3f873319562a4419fd3e23c9f25e7f91e6713e7f4dc8c459de3f877c06721fc9942acc958999f844944538fea19a847cbcff405364ac4fa7f3d93818c8f33ac4478a733a86324bc9f3fc44cfc36a3d524bc509634b1431912f9993741d05de97)
(k 6 9 0x12712b4faa44f956ef13ea10895492a4dd1927b415993f26e4f682b33f92113f2bcd49faa45993e2cc972255357508b3485272a6220ff471632f0b320cfe54cfdeac3))
(br 147
(k 7 11 0x95a542250729d164baf44592ecb0b14a9de41432e7f2d0ef5087b58d34285164b52f535ea744f94d4fc4ba7d1629cf61dea5d344f8ae2567317a653fcfd864fc5896e950c32c47b4792316f3f3faf44bbbd97371864ad3e27c0f72b2bb0d4265ae40e2a99687b30d96d5)
(br 153
(k 7 12 0x5eadc2551595b0c8b92a5e88baf6469b32c4ad865b889455de2c48d0ea5b9ac619aa9b12d9fa2a1fe962d88d5fcac449fe47aad52a303fa6b2b6186b26cab2227a9432b5489b137530ff4d98c65cfc2a6425091958a232b5e84b519979195eb2dde972225b854c1c9f9366b12d4da32975e83bd439092b9fa2495a5c88a330714288c55863bc6196f3f4544665e77a5d968b)
(br 81
(k 7 10 0x3556626a6b4fc8c2226b4f85cc55de2349aa7d7e3fcac3be5a143350d55fcb62e0992357eb32a49f918d516c17c715fa14f50b9779fe3fa86574b15b2ad4b9089a96e54c1c3f8ef2a6b71396a460daa4a1a4aa344aadc429ea0eab988942a91565cbbe573f)
(br 75
(k 7 13 0x588b94f97a4d4f75b1de2a4ef8890a5eaac17a6ac8cfe77b2c2cd0d17a7fa8855c44b9548a0b2ddf2b17209928642bd2cc9f0bd27ea32b3f90d4d4429eb2b468cb1ab2108d5facc9f132135534ad623fc959fd42bd8c84ad8622c50cad7a733547a97aab2e5520559432d89a56bd17a55b2ddf4b)
(k 6 10 0xc313f43186a93bc96996b7030d525bcb6d645c5bc86962a48d2e4156c388bbe56570895b8869734b618b7659ac0ca4ed2ca95e8a5c4d2b6192b455967f)))))))
(br 138
(k 7 11 0x25a57a444295f0114230d6615e912853e4b44bcbc2e5432b1872777c14254b33bca923556236a74f854afc46d1b3f24eef0ef47a367f61c4413ab32a5962bccb15e9f25a17596a94889f11a91acc65c3602d522e46c8d96f2b4f86acb4f54443fb2d5209754cbc354a32142591af554d1c7a9972315eb78690d020cda9d2ad0d57b2ddeb1)
(br 128
(br 94
(k 7 13 0x25e90897bbc77cdc1fca93bd124b8a88b377a24a937d0636044a36a254c6ca0aa29791c349b9379f8d523e0e2bcb32970708da5a6f3f8b89708d9fa24a5c1e26112d54de4e0896ac9c6aa4e27eab46a5e47351474d67e5989acf44ba36bf9b84da5d1b91c94a081fc891ae6b3f4589fd1c1fe7eff21a5967f2307f9568d91844cfe27354b92f26a5bc4d5e1479fa749bcd64f2d)
(k 6 10 0xaf4b44295f3504dc351b5f89b9ff2d50935578599de44d2349e6b2d12e91c3596990cb86ac4598b348d3511b4dd5e1a4355e21b3f2cd96d5))
(br 88
(br 153
(br 94
(k 6 10 0x2bc9b093d368e4353d4b5fe0e63fcdd2d88a244d8ff071522ace64fc633fc8ca58ef8d88cc6c7acad8651d114641fe88c967e256572d24a869494967f234d8579ff2b0358eb2546cfd5697)
(k 7 13 0x3d42dc9796cac969ea7f9965bc346a94d7a84ae8e919fe17e9788cfc7f99675196b79692d32cd55361aa921aef21a5194d509238881fc97a6d1d5929b11047aa48d519564950d4dc8dea123a7abe2a67ea313f4ae8e9192b88a5e5ad1))
(br 163
(br 94
(k 7 11 0x2fc44a468f11e53c9c2fe7e18e462469b939fc46ece11b31cbcffa9830cff4b49e564ac55a5a46d7e8d12b48d2d4a86d48d2d57e4a9b2a23a89b0ea8392aa44e9253d6366ac9e7e97097a568da4e8925d074d87d11a8c9cd562349b2a2a0a331b12b46d2c4953d3d67ea6c9cf6af)
(k 7 11 0x236f52228ba4f2d08d4bc3486bbc30ca386a2249c5fa0e0b6b795cfe5a27e5361a977aaa44781fa6d7e26e4e0258f6bf9fc6cfe127a6a0e7f046a1a8591a0e8f3bc415424f50d428b72a52796cfd464351b237670a14b65e7fd4c1ecaba592d4f64f2b12d469230db2d4d95246cd593cfd2ed1))
(k 7 11 0x237494343686d65bbc978ef958851368c9cc20cfe4d9de26ce73f8d91b0739ba37599392746c4ae4e8dd6426f3f95a371104d9fe7eff4baf42de7e4fe564444153677cfe365364e49c2ae7e8dc448dbfd2ed1)))
(br 83
(k 7 12 0x88accb727c49d1b8284bc6e22d11a24bd5e0b0d36968f14268a764e22caf49c68a1490942889a27308925e7fa84c6345de97242889113c89750824a14468d29768ace36bd0d155855a22d1468a912e4352d42b45aa3bc4d53d3d64e4d4ff908898888b32d4251c8d8896acd5113fcab68a5c429520c71b3984dc5cfe26ccb4bc8d7b33)
(k 5 10 0x659de9904baada2d50b744891b2c44a0e4964648c12ea72d5052e9b196b750891a6c4baada2bd))))))
(br 95
(br 94
(k 7 10 0x256930be9292554aac92a6c97a2e16c92a6c929fe5626c7f8d88ccbd1717228b3f92cac414f520b259fc6e8e09d16e569324a54aac6a9ea25e4a9b99ac49a92112554d2e5e26e6608da5cd44db562e506370107b2669b9784ed2ca926e2eed)
(k 7 10 0x1174691554bb42a41fe967b76ab413a429eb191254ea6c8da567691b15f558f5495373340a361a12f2512d4d9571521a8ba36f51174cd56ed54ac42028aa6d3a26d622967b26dda40423696ed2324dac61a3b426dda99136232818d88195a7566d5))
(br 94
(br 130
(k 6 9 0x11159c6c4ad261732b9887f237119f9271732b14b89a4e0b65597e5731236274f649d2b46d3626cef55cfe8eb12964c4459573f89845cfc26ea731939192329aacc3fcfe36ed)
(br 140
(k 7 10 0x6acc4355068111699840a2d062ccf53569612ed512ef52ce36a710252d3346c90a0c90aad0a236a71524c47b3c8331ed02837abb47a8356d69b10d514d52dd2d1b41851d3a5b28e929aa6d0b64dccd2e16c92ccd56b1)
(k 7 10 0xa29ea90d1c3563701157486263be36ed16217d514e89d46880a250722d5213f3093a955bccc93a6623dda436025142dc35624ac4ae4aa93bc2c64a9b4e89d1334dac5aa12ab70a93be2e15744bbca989bb42a64224aa999c049993392899c951a54ac5572d)))
(k 7 10 0x76a1a3b54224eef829053d44e9114ac54ed1024555333558a73b43b532266974e963191524642eaa56276aad056ab2c6a9131df1b7688d3bc3bd4f3d09d0e22451a2556e939594b0cb58c9c2451a2356224d3b2b77c5430889a368d5994b1963d8b124cb72777bb60ab9)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [107, 121] [105, 103, 133] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e3
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4) h3 h15
