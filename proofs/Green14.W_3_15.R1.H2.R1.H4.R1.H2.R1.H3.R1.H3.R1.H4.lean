import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H3.R1.H4`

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

def rootR115 : Nat := 0x80400000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000100107f141000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([102, 104, 132, 120, 96] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 84
(br 116
(br 123
(br 138
(br 137
(br 152
(k 6 10 0x4750f3cd4e5d1b44d96e63ab456a349692b43eba26d5ab5056a456e2b56a4d443c7443946ad26d8efb)
(br 144
(k 5 8 0x156c518a50abc62a6c628c523532276b716e46b2d4e11b4d5a9da910ca5a9366598aa5)
(k 7 10 0x11d2dcc723a33cb7569da328a732d1a9112b1e648d3c1f6c743ab66a3b46598e5518f1d0a73ed1a56a469229c4758efb9ca842d66a29e86bcd2b9692b14e41abc968f34ad6a9b21a96a469229c96bee72b12729aa5a5a82e8aa56cd5420c740cb463a8443ad6b20877db1e3a26ab552826ca7969746399651d6b0d1475bbb426d8e5bab52361)))
(br 142
(k 7 12 0xc71e6698c72ecd32ae56c50c7768d32acbb8f834d8f173b656830f3559a65b98e8f2464c5e66994f1312465690a64ed5d895b4c8d9a691a64ed63a6c145e626da65b82b52257cdc4c50f69cb576a715648c9128c525232b5d88f20cad4aca55b81d53b2884d50a1c4dc8d8efb27e8b8a25098a265171615ce92fb32841cac2658a77224909954a12b699e65d2229099498a232d28536cb)
(br 152
(k 7 11 0xfb1e68b91acb16a3ed6e6282ec69926671756b3d23596a5062c5d062b479aed4eaf0f3968bb4acd35a8cb31c32aec34d3e42d3b10f2f5dad44ae764ade68bcb4da3ccd3132538837daec41b1c69ad55a9b)
(k 7 11 0x1228b95c0cf3256831e61069195a6c5da9c45d067d845b147dadc485a6b547841a42c51069093276aec2f89097d76b54d88d16ab11323cd6b5112f459325ac8596a50b53b57616ad347891122bb7d815b1f0e252cad6ad3256cf091a64ed122fb1a691ad4be47c699e74f3eced1e6b538aed362ec3fbcc3ecb5264cf5d9e6a522e54c95bce5a1269945e1a46a459727))))
(br 144
(br 101
(br 82
(k 6 11 0x8362a3c29e8ea4d9e5d8ff44ccf1064dc5d8a6f09d13b3ccee32cbc3cd9e955d91144d8a8b27a8e86f5da64798791dd564f486cbd76b5)
(br 103
(k 5 8 0x96cc462c748e84c91337c758a9111d141499371323a85a234f378a7a5cab26e2eb9)
(k 7 11 0xff06f51cff4dc743086d62a444d8613152229e3fa04b75c881234994cd177a834cf34ad371d0ff474c24758a9128699bd4f73f10d4891721e50e2f4f5c84ad3f7998445ce6a79bc62a44314de4594e9b8e91145c5e93221f438bcfdea970b4d3e3a2046f13d40c5cb55c82ecf4264be37b14b54d89da2ef51025aae61e4b4c58981775344ca2a725a9e98a9909a9ead5ff31)))
(br 77
(k 7 13 0x5d99e498cf51c2c488912e52e2ed4b03122678bb2d54a33c4f8ed2558ad321a76876a554abb9392729c96a7a86ad5175c891bb5177a94d4f663431767692a2d5722d4ed176a52e6060debb1314cabc48d32cf858c70b59889340d4a4be46bb7fcac2631b5d92b4ed11699e71f0916297a1d47fa2ec5988b513e5a932c7918b93154a1727513e48a3b1718a993b59f13)
(br 83
(k 6 9 0x7b12249c2cf316a2456e2048d5c898c4c44d8af54584354d3691d4bae51385b4c2171d29eb93d67e2e4ff1daf59184a9746d11d23a6d85d3e62bb)
(br 71
(k 7 11 0x34c52c0c79a069899eab27679c7c2e45ba960631c85b3de640c57972264ed2d54b0b5588e9da6798a9121ef513a42d0f6296aa510f42cde5aae5a72b0ed5b91d2f4c557876adcc5488c71dad39182de174d2572d156c59883b5a61c46555b144e91655add4a1ed0b1a72b2ad9f13)
(k 7 11 0x284c517a6399e23acf28cab0f5295dabb4a83b5227ab4c7a8ed52aec7a92b40d4aab6291334ca7aec55c5c55852c7d76b55c9dc1ea7f986564cc8b8987a94b2b12b52c4dda1227a9ed8e4c4a514b4111d0eea59592312354e1e7fcadeaed5d895a260ed95a7d4a2268b12eed7ab4c5792b1331325689bb54aab2625287fa9682474474ff95a9414aff95bd5dabb6292b1febb13b42d6e579573345d7283)))))
(br 136
(br 150
(k 7 13 0x44df65393f65a449fae444e0653e7e9b0bb34d4e056add128b16e579ee2644d4f2e59634c4c6871b0bb2bcb9a7c0d134dd7c5c8cb9893113aad89c5c4fcfb8e8b92bc9b9888bcc626ab136818b94749b6988bcc62644cb9475f62871b13703262fb5da1c1db434d94f26cb96591d2e5f622e910c59ac74519174dab626cf)
(br 168
(k 6 10 0x47c26ed342d1e1765ac353622f0d65c9c4885396abb9ea1aff09f1766321c7daae6a8b8d33eccb4b8ed10f65c5d4a23ed3176fb13346a4e8bb2e7ef5)
(k 7 12 0x89a62ad3b426ccb93c3424ebb43a3a26abb22ecb7a8b72e45cb2d2e4bd270bb4391355cd465c5d4a11d538ab8fb4c20d1f2edeafb1277f94a5c92721f177a9338eb2e7e22e43ab45c9965d95a20ca72e4cb46cf4b103bb2d4a4d8f50b55d98e9b318cb3d51316a9b55887b2e2e2260a246a0df6c70517d93f43d4e5aaed0e899888da169b0c78e972fb23a5cb2c9895a4d5338ec4d9f5d)))
(br 134
(br 168
(k 7 13 0x1e71f04d9b6832b2563cd9e32cb74accf5c865c6c34cf35ac7c879224c817c7787aeccf768d35acad4b3b0a58f863c0c1734109152bb506bb09952b2e56ff14f9589dc7d1b538bb31c34d6e20c6d5d98f2b7689b42c95b2e2ef505cad45abb57640c2956ad34782e5a7170915da645d99eed286534a6ab5a6b54d8990ea5c92252ad448c5d9727)
(br 160
(k 7 12 0x12b196ff257130cf5c8cb106658b569cad4a0a565cadfe067b1e56ed176898e852c3d1d19e44a1c67cdc448b51970f5299f2b89d7418e8906f4d95ecf8984db1cbb32dfe14eaf0d34794e89a1c67867c4c53aecc74491b76a6e3a156b70ed5da6c1bd62cb5286f176a70a21366f679d4679848da56ed5cce431c63a1c26d0ecf89895aeccb7f92b25c89b3d732d)
(k 7 10 0x1db390cb4b8b5448538f646ce5db590cf476ba25ccfa48539969714e890af2e62ecf9ca8429c971fe4d9eb3f33e5a26c4d9ea9733e9210429d124ba44459daa59cac489a4e14a32deb3d0f397a771dae91332c67a26295971711e33d36ed11d4492ea79c8ff44c89a4434e4e7f8cf89a1c4bbd65b61)))
(br 142
(br 150
(k 7 11 0xac9ff3f293171f619f139a8ad196ff958c50fb639968925c89b3e2e25c2dcc789c8d03612567d89a98a6596e1375b63a245c840b1d372322e2be5608a76a6c76a1ca2cf89d049fa2e5b8bb256b722e7db1d121973f0cf95c4c65bfc40c5d8b31)
(br 156
(k 7 10 0x85a9c89cd4769f6c70cb52c5c3ed13b493531eb63cc32e9e29e6f0b9fdc47a98a3d47dab4a23ecca911f63fc1454f0b9f862a946298e42d96818bcc47fa6e7d88945c3084db1cb721d1262cd6274119632cfb6390b3eccb4b8bd31e4614f0b1fecb9f8cb056cd4de8bc4c63bed9ea1)
(k 7 12 0x13343d2e1971752d846390f4ba7e3ec31df65866676c4d9ea110e2ec95b2dfe28df618a6596e0837d9568726d8e8907f43d8aa513626e8e5286f449da18a872e4c21369d3b542cf89d0442d0f5d8655b855937133ed8e2267f09b89b1c859ff331a68fa26204a565c3d8b31)))
(k 6 10 0x15d05dcf4ad7da661b6bb0b13395869976539966daec3c040a0cda4688356bed8e2ba6d2359717196083a9b1e2e076a0d2395aec2633b5398e4c656d30d350d339fa568bb2e1e32cc51628948e272d))))))
(br 129
(br 92
(br 118
(k 7 11 0x2374123626c5597659cae83391de2ee0e08326d773b91887acc59976ff1665d9373b958bb26e4f5113643d664ad56144795d8bb15e9b938bb2cca52dc8396e41d766320e41d365b9667505d1b55e49c83cbd76872ae8a1de7d8bb2ae573f48c0ea935b899a86a7c3ca7d1d5615eab21c4f8ee4d90f4f5dc1c2ac9387840a1d7643c673aace5b11)
(k 7 13 0x1232ce7b21040accd79ea0b1713d8886b8d359cf642b5040cb6424444ad1b4e68251e430d09124cee41cfe41d3e21c7f99cb420f2d416821d441cea38a1c8514f3aa6e2212643acd0790cf56a2a31105f10f5120ea79d6232d7daec9092109726da65590f59cb62e4b5f6c5))
(br 107
(br 93
(br 90
(k 5 7 0x96ac54108786a7a20e8796c44a488b59c844d51111238d650e2247f22c8752843ab52315)
(k 7 11 0x3fc83abc52888a2b45484ce6f0af43caa4f54a13a8326c20a24466ae4668a50e1e90acca6a94df4127a8ca421127f20c8796855295210b32245f56c449693a9e95a4b4ad88c55164f52d167210b3b6c6487889222ada7c54df3325a2b66e4b47fc8d062cd472443090f388a3328da1c54a20d23518690729f232444e86f26c839e8830df4f86a964299))
(k 6 10 0x119274599069dc54b685ccc44ad42242a91275858ad11e4488d27502778a2c455b338aa2c27a86a6d6251616bd))
(br 82
(br 98
(k 6 11 0x9eac4458b8aa317264fb9da27154440a33324e89c5c99a6893c5c999ec842ccbb26caba283b9369e944779063b8d329ebb4d9e642ed)
(br 93
(k 7 10 0x83a568887790bb48a89dc867a1bcfb4e84869e8b24299222b586895a4f5145429e51a8c444ec3c8a32b0e220cb248d692fcf6fe2774353d2b2176a6c8aa421da4b115485da77879211330d102869418ca433b2f879a751113b211330d3793d1165ac3490bb42767a8889d8c92129a4cd461a6f7f81bd3b1929e99c5445c44a689da0a9e4593d0de9d435332105190bb55eb3)
(k 6 8 0x23d1521ab116624e49c8493c451eed0fb8a87da271544859a2cfb4e90d2334d27a7da2a86ced6211f2724e55c4483a57152562749da35664ac85dab7)))
(br 72
(br 93
(k 6 9 0xad4aced06f8a9da9b0ad8a8c22b6221071176c1c4fdda2422d49986d3ced4d9f72725a7684455a96ccced958ed06f86d3d36ff)
(br 98
(k 6 9 0x1154dab445d367dcb490bb44455a969374851376b4c0f645ccc83c5e5a5453903da2e9e8bc449da2626c930a27ba7c555a4dc4da0f2d1134dc85daaf)
(k 7 11 0x1c55b3bd3689bb423cef85856a2e2a5342c51e20a88c4d132d1138aab66644d157d84555b373bc4ee2b07242ff0449a68f959f72710796857d1e4222caf4b4a1116ad8ac4ddab707da565a86895a0cef26c434ad8d89b2b65b138a823c90bbcf67dc9cff028a56428a8389deb5242a89fe5186a6ddac7)))
(br 87
(br 162
(k 7 12 0x2b48aa3c4644ec8576b309b2b62a858b313656c540f637d1d67215d8a695a8ca4288b14569358c8ad88aed174f09b41c4dd0790a220de9d8cacd7741058bbe1e898833bd3f2825898a5dc1c1ed322058a5448150576b38c810637a0576b309db0962c52b431d3aa18a90743c83966bb0b33d91641d76ad88ccc4f5064789756936314bb8396618b1321e41829cdd76b39089b2b42ed5a792862aed)
(br 172
(k 7 10 0x12d12d5d84b566bb8798f4f12e8389b41c436a20df3d27a83cb61eb35dd043bc5dace4e2ce260816297658cb6322ed3d12b629772d88ccc2864e4b622ed132205079985dc1dda1369909d5098b333b62715)
(k 7 11 0xbb1773318a8ac5c31e2aed07991156ccd3a589211e687907170ad20e7aa690f3ce5b336290713d8c841c3e5ab35d841e1e8f26c8698a83222ad76859aec2cd768b09b589054458b1713a5891520e4195b116288cacd77330bb43cc78abb6da55)))
(br 127
(br 89
(k 7 12 0x96aecb53b43b5339688cd4495cb49d22ced418ed8784ca0a6f0b586a0a8c8814165a875dd642567326d6285826e4299628b51214669e6f2229086d2b632875d93d2172b13d5da1c959769b76d1446562858996284090d389bc5461a0e34f50632875d9392575110f3b88343e7a4d8c595c85da55)
(k 6 9 0x7788f95ccc8990d95bb48991b10f2b28dde3b5060ef0ea3894f91cae42ed4db1c9b86d514b53b425b114651213237c652191d3d36bb))
(k 7 13 0x43d66c707dce41434faccac9992d49c3cad63c5459bb44a91e1d4ad2f9de2b677bb4485dac56991145cfb0aa0eaef4ae2250cef4ae42ed638ed0b31b4df4f1f67684f911484df4f3ecedbf9c43b4fb3fa54a090d1165ac4521a7923415f62434f7697d762d422f2d588fb22f2d88a42c50c77d92d2b30d2b56b151414ed11ad921a3859cb52162bb6269b)))))))
(br 105
(br 122
(br 118
(k 7 11 0x484488a7908a8a0c9b63c6c9fa4623c9b93890a569b0879fa9c4194e95a42c50af21d064db1e371123e244c547841cfcc58dc2c8889dd74a7a8eb313f23909114b407347d1d67215bc4c5393f3d91144895a3d4a20c96a4291a9d760daa72232b0a7918aea7a8352c858a5352b276226568323d8e10f194b48c8a742ec2812849195d95c448994e2868310e955dc85670f)
(br 83
(br 144
(k 5 7 0x48d1f2468fc3479898cee3f0f0eaa3a47130758d9365b836a448e9d58a26487222919d57707)
(k 7 12 0xbb8fc342ee3e4d50d91c1c4d6668fc4c51436d76228388fae4bb8689d9428291a4391d444eab922299882a6b5115b43c44da4349cc151148aec264879891d83a0a21e22c59fc6c9694f9186592d2327a42c8b62996810ea4cd0f1142865c6c65931ad84e6631da7c2cde46c2594646ae44caec1be162ba6d9dade3e2473d1725dc7e1b0f))
(br 153
(k 7 10 0x31c1666f3a88f040a2275599bd970b1131970519711226415666f63a7496a3a2470743ec241c47ccb37c16a24150702f9bd970f9891d2cd07908ad464569970588b14879354460e14b0f21f1159896a6a90a2307132b35790f47c8788788acc414bea7b2cdebb)
(k 7 10 0x9d23c2f91f4f43c90a1e32d262cc2051159c3e16c502ce174f938a7c1e4210688cac9db2c1bd664759683d3e1ebb11b0af83cb4659670f09e9bd9651d2383c85765153144d0515d98c6c4c4b648cb41673f98c3c9b91f8988316655a3f1314acb87c858a99))))
(br 130
(br 92
(k 7 13 0x43c59aec308a2a4e2565a9b25aa2a4cea1849387b3c4aa4e24e1ec527a21f3d67976126cf28288accea5748e87595a1f2d62824dde33e57411de24c83cfc439032b96cc4c33315d04acae66879232d628b32ac48a6d9f17088a6307499112629324576b508d5999e3bc85c5e625144f61e514eacf41e3615a6115a5d93b87cf4c509b19e93a0913889d65aa7)
(br 87
(k 7 12 0x13659aec4d85f44d5a46d0f4ab3c89a4e4ae1ec52568382dd072b898931ec4391d3db15de41c17e5683a0c15a8d2559e1069d2558a5daccdf330938a9622564ae0e9b12ab35da64899621664d92b42d066f216275664cd0b419368126248c458a0bead20e9511a4aacc2b6da89a628e95148a6d9f172368789dccc20536206772d46c8dc3d8a13f0deb387d0c17d0243c1d76a7)
(br 77
(k 7 11 0x167a59759585acae9f1f0cf95c5c4ad1767895c1d1762831e82753163f1d0de888754acc767833d8f598fc4c515622ecc78e856a64a70e23695ab52571798c5462a3e8a99e2ec4fd8e48b15150751c682cf8ec6c4ad625d98a2ec77b3d1631cbb314b14c877a2a06f44523433bea2cf8b898a2a932568f996bb0a39276d4353136ac56b27)
(br 72
(k 6 9 0x41cadcc65a29cef9cb1441cb7538b744853cb56229c47b1d9e07b56ce4538a76794388cb58b1323e33cc5478892c4cf3162615acf117969398e93956b15df27)
(k 7 10 0x33c9c8b32568ab125687cc431cc5a09744498e1bc254c2c7678378ba5b13e959b44b662c762d645998e4b49d62a0429d9e11ecf99c44a08cf6389e93da1a0ea75d8a73bc8399e989025b042d5b37cfc37c5e630f095ccc87d6e8298b1d8b1d)))))
(br 131
(br 142
(br 138
(k 6 9 0x1428726d1710ea718a22e53b1453aed0e22290b1453aed377b0b3315328b8bb27ea5a5f2d2854e7317643ec250a620bb5988b6293679286434f)
(k 7 12 0x51682cf142a714ebb145a0b145c8af47d7613a1b495308eb412bb110ea91679472831f12426e461d51f3996c22eb68fa458b2d055b15de116c5132bb29e7f0f09922d2655d4b45c9924662a2d9e26c599064da657613723087abc6c1d5374b5384ab3c5d98a990b92be362bd7618a679d536a7a38cf166529234f1136299e3aa645c85d62c5c5b8a7a7e871e843a54a22e4b750a9e1721))
(br 137
(k 6 8 0x506224d51199899c459f2d1164e8a693b476281d69a2953b47678628eb4d2761721062a6457ccc3aad656878a726498a6d5b15)
(br 92
(k 7 10 0xbb2ac5dd142d57629d176790f4ad3327ea745d8b2d0b55d891aee1f0d12d628819e895b144da56cf12d3a92d29b233689143cbb3ccbaa71515d8ea21c759ead68a0a6c2c3baac9b3ad1d0f14e24c875aaee9f21)
(k 7 10 0x22290b1422aad9aa5690b3c2ccad8a89eacc9b0ce4d92acf90a649a89ac64a18a85da1c48b3e222ec5d9cc679e65d90a9c2bb118789eb3c9eaec9eb1642232176b35acf45a9668d8a88b9572d23645e5b1909929d762458b210bb59917628f32ed4e29c5da655b15578439568b99e45e332d1762ee7a29d8b2102ea9d76164bb5a89929cb556c553731))))
(br 121
(k 7 10 0x1de62cb33c5c94b1f14e7799e5354b191de3bc90a3223662cb52c5445d4e14b33455962745394ac5455de1dc628a75cbbe3f1d0b91732b12652972cb9088ca9c23d96a58a8b918a8304ce2b2b62a3c8a92e4d59ea708f52972cb8ec2c162b5528a70a7d063f0f4857229c90c2c90b3e3b0d)
(br 119
(k 7 9 0x14b2711b4ed72a702dab49b538912e4a55ac7c8b92f89c5487848a6e4e43d154862613648c9c21c918789b8d891a4e431d63bb48b9da15a566729b8994a1db21090a6ddac78e93b49c53c6d1d2833911d53c8572cf)
(k 7 10 0x4545391e6282869f21242ada330f59c742f92a15a4aade3e257214351e20ca70a79fadc95b163a18b2189a4448490b150617c6f12b9f84091a5fa7c848c85f90a3b0f5990d2a249e232b0e24a96a62c851ea50a2c5506485155388cc85158988cc3c20a3289c8566af))))))
(br 99
(br 122
(br 118
(k 6 11 0x4a87b41c3c05121c754192b2b7f9194b45d92a2c42fd46b72b87acc04350f375dcfc26b51869ff5b41886aa35b4dc6c224439fe831065fad888a0e7efb)
(k 7 11 0x87bcc8f9fe4ae1ebb08ca3b5b8792189acc0bf1b8882fcfc2750249d761ecb10f7990f5d820b5b87aed66058cb69a4fce6445052fc3d966f08144566445968f8f32acb321e0ab2fc3e66cb588ab26cad89723e66cb19690acd8b172222ac27cbecb588ff09aa0dff5b09f65851d3e5f21d064dcfd8a08344cd44150651cfc15341bfd13318f9054d5110750a28788a2426c1450e3aa0dfe4b51d2fcc576fb))
(br 127
(br 144
(k 6 10 0x48d8a5a9da9b0244f62fa6448bb65616a4addb234daec1234d16b3148d7609b898f691a658acb12b1966f2568792b32e3a99628a7c8c4f5314753232d6b2b4cd7648c8ecaddab3)
(k 7 11 0x2451327631533232ed9592308717cf72b5dacc628c52329e95195aec86a4532126bb5ab2c04a98656bb998bb18a9b09eaec48e5a8eb1536cb4c8bb5a85889f6291947512225228328c659062b68943923112832faec48d8a0c71914641cc5235da6df6044a0eb648bec91a6c5184115506505514dc65db1b))
(br 125
(br 138
(k 7 11 0x4c4628cf1fd5b594ec4f9e60fea14c55b3513a22679a672db0867acc892763aab6624b496cce225651146c9d50c743bd46246ad5d879cb48d65865106ad0cb3298a3bc8356cb4629423bd5b1b8e86d23451ab446a3a56c6c44889b08a356cb6269128e5d8fe56891a0c8d8cf26646ef8e8b31235d9da4e9c48ea46ef9391d2b456a3b1b13b98cb440a76269b)
(k 6 9 0x33c56d8a5d911768bb67c745d8cf89888b1477bb455b3e3a9108348d133f9da4c57611288cc63e48c56c443b4be91c7423b39a3c4d9e9b))
(br 130
(k 7 10 0xf319f1317633e269119e0f6ef798c5256cf59abc26c4d91757ace562d5176580ad43cadde912564ad3377abde62accb09b234ad98a64b589c5420e56284cf8988315a67c4d222571544d5e26489ad5371b)
(k 7 10 0x1da9b09948a3acb0ed4895e136ed8ec6c8f89b6792f8ac4c474af6788d95e46c9da6523138a833cbbadacc8a87b99bbc8a99f13062c75de4b431496a26671d658c5454cf89a4424c7b15a99c55de464933141ee82cf59abe1ef3)))))
(br 135
(br 93
(br 149
(br 118
(k 7 11 0x388be870e27759890d752aa507b439225288ca5a8759bfc4b4ee56890a5a774a8b127e91c84aec450620c88962772425762296a1d66f50932f966444294f321122545597acb52ad706fa8a223d65ab9)
(br 122
(k 6 7 0x32c65acc4a99629506144b1445675d0b35892323f2d1661bd075d98a4299037b2c32cdf051066bbfe6215e4390537d762333)
(k 7 9 0x4f48acec8a915989159da22af052a228724d6ab910d4452613ba8c3499c452a5cb5c28a98a0d5e12d9889137ccc4c526b55cc1424c86a228b4a97222c4c96a2650537a4d960f65bc142956e8b21a991514f596224a5629726f418576a2112b5184f6870991f8f6af2a257551ad97220d5b2e4f625a9322c3097356e7a99659bd66ff)))
(br 144
(k 7 11 0x15eb3232166a79eb5c1164ed3ca794f23599512a3310838dc64918b35391b5ccf5ae54437d3c9894a85a37192e64ed660ca41b5e473d65bfc0a1a0d4aed6b9315391b0a54cced962646ba9ea7041a65ae53bb646f50a78e8a514ef52e45ab5e470708b274872be0e5c843a54b959812b3145a44a52e59620e872e4a3a46f507ba38b337abd4ef3)
(br 134
(k 7 9 0x1eaa31163b8992054eb350c4b551839078e9ae153539db517ac6c564d73fc4cbd65a09f9dae41e5265a8834cb5c658995cc4991250506556bbfea3230b98386f23a872a2b92a247682af598f56580db394b6a2f52bd4ef3)
(br 159
(br 122
(k 7 11 0x3cd232175d0f348e5a15b6b4b420c2fb2e175d98a6496859cc451c7e164448fa0c9ca626f8d91191a9c58a3a32c1bd5b6196896ac632474bd10596a3a5e8ff2967a5f1fe29ca337ab6625a453d7c6ba3a3ca328727b0588ccc4463a4e63220e4189559ac65aed)
(k 7 13 0x16644539a1c748ec6476a3a5653d3b4a527ad7454b913157896a55ae4b5731199c1c83931599960ee5cc1c98a82b3077a7b2e3af306f419664c498a054e20ea1a9d224f51d15b31131a1acc263334a93353c1d5e08356c7c5a92d4c667074f573050b3828ad8b511305539af33888a311da7ccc99b5c9e90b8eb2c99a16b398829e9eb335c96a3685b2e32ff))
(k 3 3 0x3fcd7246f5)))))
(k 7 10 0x3cc5394a10f1b6ba8c898893b41cddf0b6b8f30bf0729a12f114167b0b222ed5caac998a8a221475f90cf61607b91a57514452d76acc86888a2451ac54a1219ec2d7215f9ea424c499cf62b0b6b921434908b186a9486ae5e627a938288b1cc2961ab10774ac5994a264df3d90c2dfecb))
(br 125
(k 7 12 0x19eb31973d2564f67e0ce96cad1b1e696cfcda27e8356a6c28d0b3cd239fa6a1b49d3b6924fc76cd44e9db49388b0a0432ac49ecc54a17ccb18a65cb4ed2b523270769be9e21d9e314891e46508d91e2298a1c17e9e46ebe1c59e9b25a19f2d19f1b22cca919a856a442b52243c44598714dd26571d)
(br 131
(br 107
(k 5 7 0xbe41d742067a2b62267ccc9592b499119996627f1b13f88ccd06ed26621d66b5)
(k 7 11 0x4b4ad0be41d74992162e95a79a9c2e96617d26b516a1494c56a79a6c8316a2d4ee1947967ace76a50913ba22678f3a78b31673d166cf4c8b37688da0cb326af353c749982ebcd364842eccd660be814442f9069156895a4c86a7ef30bead1024c51d9094f4cce2b34c841ab440acdda2769a93b414ba88ccc17516f32665b20d4eaf))
(k 7 10 0x20ca714ab31272d479149939be9e9b14e59abc26ca72ce9e4655ed711d2b4b5a49665393165857acc9b16acb29e1af304ce6257a0c57acc545314c96a9b11d8d88e95b3185a9e7e4c491162889224c53215b315aa6c4c56641abe5705))))))))
(br 136
(br 125
(br 117
(br 92
(br 123
(k 6 9 0x11a56bd4a4923aa9eaed14e3f9064fbf4b192f7a8f5a8810763aaadaed9c897d24aaa93397ec5c1fc9f7a837a249c9d471989391439cc4e530d)
(br 118
(k 6 9 0x49b3c4daecb3237130fe2bb290de3f99f518da5422f234bea28d89f1fc6f9fa8c33e567a93f52d234ae1a5244acb76d0b70d0be55bd6724e44f92f6ba57497e92f45c4be0e2ed37491175dbd68a79)
(k 7 11 0x15d3d4b32a2414a39fc349596e2ccd79f92b8dbf44fd66569297e851a26ad2263695a7ad744a9664fd56fd44c7c8d89fca5464a60aa71174a4de8289528d050f54354615d94c360a759f8b6975868ada29d4f227c7f0f53fa545691748e1aa30df2fa8aec8989f8f36709326e8a7525e4ad455a0b1a36894a6730544e1a4149512a82c6c2f9e5facf)))
(br 86
(br 103
(k 6 7 0x11329c29d0e9326628b034a829a541d63b134db1c1e4fe4994326681cbd0ebb07b5392e226554f838d450d4fd26cb)
(br 67
(k 6 8 0x45a7eb31da2766626c837b8b344c3dd3a14d12838fb1c3689d3493f3893f4bca2c6495a7eff3a895cfc8384d20c6351c7c4a90638cbea2bb)
(k 7 12 0x6598f1f0cb9e93a3f9471518eed07fa896ebb0a37fa5e8f8cb2dcc72a83faec3fb1d361fe9525f03262254f77a93d4be8b3f26238b1ee27516e2dc7ba7d1627d0616e8916e9d16ea73d88324c659765198e7f13e538b729d1627c2da9d261eec7419541fd7663a6cea32c8fb1c3c9334aadc3faecc75f04aa271f09f41bdd8e14f1f106f76583a9dc544f27f5dc5c8a99627499bdd8e20c5465e771fd7705)))
(br 80
(br 99
(k 7 13 0x11b23a23a41c7d0e89a244668a4a5334aeda26d2b3242aa0e7a05f599072b7a93315647d0f3d8ea744391d9193946c9d476264f51d27556cf11e474c927ce613927248d251d2f89194cfe7521c9f4d87323a9cc4d335588fa3689a869998c23e7b2309f8daad06f7)
(k 7 11 0x14e4b91d43cf44b93e4aca1c750f0d2c64353d3890e8b21a4363a9323a35e7a0f6a724c8eb3e1a20d1d59b2c45b245189328caa1db0d8d87e93348d1d4ae7b1521a24e56ed3c93d3d4c92071d0be8285f4acad3a46deeb7))
(br 122
(br 101
(k 6 10 0x434fd2922f906415134f83db1e669d22659a9c1469f8b89e9e505998a39faec8b851e52aecfe1a4e91b45c325478dca5337eac40519a98f5f8d8c7998b7978c92ee2ef7)
(br 93
(k 7 11 0x12ba88be790be2c53d41cfc299464f8fe09d9f9bc7f418b13dce24ac95c7c8693b3f2fa6c4fd0e28d1f2a33f3789d24c872facc0e2879f91f0ea4990f3f2f8a89e4fe9510e3789fa1c7e21c8d8396e47c1bd2346cfd46a7)
(k 6 8 0x1163ca7e58acc76962117130ea4ae0a932bea35392b0ed4593b2f59adc438834aa264e895a3e7923e957689fa3e830c618d3f4307f9cc4dee13f7693a2751f330952995147c7d66c7)))
(br 74
(k 7 12 0x489cc8b2568e8a348adc4391abb0e626e361da4c6668b46d6e235511e57611b9eac592d713f27e895253d27f197e85767a245fab10f2bb2d90d47545176fd3885d9a51d4e93d475450b198834d25319ed7592cb083ca51fa2a6251d0613b330971f0eab7958a72333347e3a27e93648a709e8725e2997d76b3)
(br 134
(k 7 11 0x11321c39ac48991620a7149946b71ee08343a0b4348ca39faec8993f438a723cab13f91a6d622c4715b8790e35108714c5650f0728d1238cfd76d71ee9499e33cb12d8f7252b133c23d626796cca11e9fbdc1073f46d627bbf48ba522c6475138b2c8ba8e29e5606f58d1c9329e7e45c5f3fc95a6252cfd76b3)
(br 68
(k 7 11 0x3b46b8d732d4afd12f47e724bd1399c748a93f46c554b565bdc8dae88aa2c67c6c6595f63bde3a31ccb0b7518cb58c6c2dccb2ce0a5188358a2c9f93f65bddfb310931556e08728e7f195d8b112fa89314aca79f92b4fec6bb14ab76b8832ec4194e45cc441a943ca7247d2fa8c75662ecd709fd8cbe6bcc41749f98e8db193a5513e22e2e67a9445539a4c75973d)
(k 6 10 0x3b42e93a14ebb2acf481c744e89d2ec9f93a67976cb176a79ed142ed664144cc4f29e7eb165bf414e9f35cc99ea3a19659ac44156ea79c8b316ea733dfa65))))))))
(br 123
(br 122
(br 99
(k 6 10 0x45d1bb4cd53308f2c9133919651963418ad1054d93328d5a7b94848a0ca3106999467b8fcfc9e844a7b5f8683a83fd0d361d48956a0c6495a8ea54cbae88317c21cab4487b3aa6c4a91e46b2dfb31)
(k 7 12 0x3f5514cc44ce44cea227c899fc879c9394d6d2c50fd4e45f97a2644ca993131d7c98ca4ab9aadc46e6297931044cfeb728d7c98ca4998fe47aae6a29f354bd318b85f0911ed5a2e5fb2906f51c5e7ecb09f8da2e0fd4e523358f88fcd422e6b17528ab91f51d744fa3efd98a464c5231264f94343887ab8831cd23539b44188d21c8953a8c0db515689545e1a76a467ebb))
(br 92
(k 7 11 0x4e52d09f96a9523056c365acf25a25aab22e1fa96a250ebbad9294b44baac17e5abb9f821e072f1232913f40d0f2d67d3c97855a26724e59e18cbb295232669685da1e72cf81c741d5361d4b74483aab44bd765f55d55a26a60fe55a6d3e43485cb417d12fd9f851d8d394b62f31)
(br 137
(k 7 10 0x1573521b394b56e9112d13e9b63c8c1130d116ad5b8a11dc892b59617c55a2451ab444b2c475123aa6d8f311398b95632cab62a945695625a916583f91d4890d45e5ac515a46c532b65a0fec50d28e922a19cb1d36cf)
(br 142
(k 7 12 0xcb2845ba544fb144f83d93ec7988a1314ad8ad7c31d42629967508931d96ab2926399662881a4d5acf18e868cf0c73990681aad8aa51265699222486a06ad5d822557334358a13740e2a20d1267a841d51541ab58e8707f40c91b3d8a21c6327c9793f0d40ccf5d820d133133c47a8d0309567c8d8e9b)
(k 6 10 0x832f9dc998fd41a244bd0d2543799ead5d8419d44e61a147a49d49f7e95a17ca1a4644a7c7f41a858e9b)))))
(br 129
(br 107
(k 7 10 0x41c488ef9182fa560eb72464ba7e83ae41128b24c44a8d6f150899e849946b786ac44a4835892d0513252d3fa5536c510e224959e85686744a1c44ac4de2e45c92a21b3f43d6486ac444a0e41c4751315af91915b159fcf4febb18a2544cd079692a4b626b94982257211ba4a267a872c443a5576cf)
(br 92
(br 103
(k 7 11 0x5147306759d3c5d8e62a27ea4c39ace9e3f56d1131d0fd474ceb3a59e425efd18b2da7c141cc29f3396a8a24c897e99d66951da5681e46744c74ad9c847ace5b130899c92d0e23ad155a123519595b2728912b3ca3696bb4a590a2e92a56d463a28a24939224da7e99d6622496c1d1b4145450723a892fcbd7687)
(k 6 11 0xb344c4aa265184750f075582d92e5192baacb4431553f4aacb5123bd266759bb49f86725566c520e10f594153e41483a1c918acd460e9b3f80cf334b43692351a78ed9fa1c8393f41d0f2f414bebb))
(k 7 11 0x56a8c2ad6e6287f17d7667a545588911279678ab07ea2c9e9126759b3d2a2ac558932acb367a558aa505187f4abb58e2ac3f96655a558a28c955da6c14256c544accd8e2674f4bc97ab5762b45455a2b66697acd9e871de07f55b154a27496ac4ed1de37b15663145098aab23a19d5a2726752acd9f13)))
(br 126
(br 107
(k 7 13 0x2e426e5ec519e64895a552f62a2c24ccb9f84392b2d18a5c855b148ca5eb94392b3f27e679e52e1e425d8a870895ba55173310e16f3d449da21d4e26c95116559368762855ae426d2a43b159f1b13da799e1fccf4a88d9165d21c4a90ea51168dcc44a90e45b3e5ebb25e4f4f59991727c25d4e5dcbc768898abbe36224c90a176ae67ea3)
(br 122
(br 81
(k 5 9 0x18f1f42d3316e3aaec6591f639e497a668b14e27d5f5da3f1b0a7648b119248a9d9642d8f3f)
(k 7 10 0x2cca5b2c2753665966c719609320e3f1b5b8b31671f0753993f475670b638a593a27a898dc7c3a94a28873469fd769518a2241d67ec508162a2d660c559c7c9f91f2573f59c2d8e266a511f4ccceb3117311294cebe225338fc6d768712e097aacfd665b9331474fcbf1b658cb20c95acd8e14a2fb2caba66b35d894c6c65a9499832ca7459d4859facd92b1))
(br 92
(k 7 12 0x87416633f044a550516667a1cce16e933b48ea24cf3c8b32dccf19e5bcb45996e79a591926c29cbe41485a3e8717d13310c524cce6599f4f9fa5c949127693f628c5225963b4416c6895b84d8ef8e9054f97d9f1b1294994e23b6723ea7add123bd1729f3f76a8c449234c65a22444cb59e33c4cd0e82a244aa0a2628943c6c922368710e9990d9692b8dcbc95c14bebb)
(br 142
(k 7 10 0x142a31125d98a9507919655a8d122ecc72ac63966cf163a4bb52a4ac5599e9562a94679763c867aec559432cd2367b1d2a0ef639d5469b0bb31c9692b47d338cacd12045a5b2f59aec59a162ce3ec74a82249d8fa16c75092f46c8f91547e9697cac8f8898dbbd8a87)
(k 6 10 0xcf0bb4a891a2d62cb0874ad125899e1332fa3e97a1c45b3d76b323645966095859d4858b320e3e20d464aa24cf63825eb320d0e589c4a490689255769b)))))
(br 138
(br 99
(k 7 10 0x28c46c9ea24ad438892b444bbd469b1425694a3991f3bd362b485a844aea296acc46c9d5089ea0d5a20d8b3343c745890e9e88728c43c743fcf49d50896a670509b17c44a9e9ea0d764ce3a87628750999a67a98c147793341a1d5aff)
(k 7 12 0x8e93426d2cb141422f2d26a8c4d8878e88728ccb1333790eb37f811b5f98cfd176bcf451851a6c9ea56878e843cf422e7a03a8e2b5b8a1c41c16633f7f8a310f3f116117334393f51cf5aead236998715b6969582eb24afc6e9213f99cf5ae4d464a5b3f7f8915260ac5))
(k 7 11 0x33ca319e871962ac8762a948f8ab5289167c4c43841d1d312953e8f85f23e2854620cc55da1e7ef51625749d2c50647d9620a4f67e836286295a4498ca32624f512835dbfc44c950a689a467f628919fdda28c256bb318f83fca9a0d0e51bd49e92a51cc451a95235d8ad4f49510e4aa7a256471d1652733d9b87726a86aba5fa3c4d9e9b))))))
(br 118
(br 122
(br 117
(br 99
(k 6 11 0x2663dda68f11f9791f7ba0c21c9ca4279252958d8524f3212564e1e495242f79789325424d3e479e6562db4328683139514be792563e9b11f27e69cad0e20d622bc8ba3e95cfd2ab3)
(br 93
(k 7 10 0x29d071632b0879592b5c92b4dd0c4a60e27caf4d91748c9fcad4f0d06fa78519dc6f23a8ba565245983a1e7e21c9d8789510fa1a0e8757acc2c4aa20ea1a1ca32c4959f8b12555e24ca30fe57a6cad254f2d7)
(k 7 10 0x1b47508324e0e4d9e49544c93828ceb1f9c95d4cc89947458baac28e7e12a7557acc49c538a77bce61a23694a9c1d65e94acc509624a52ad79f8b311b4ab5ca7a36a711d50c4e4214210aa153c844588f22d66234a149a5459ac656b7)))
(br 105
(k 7 11 0x226f7051a0e7ea114628cf79fa9c21c3cc8d3621c91c354ebb0a33de7e14b1b3dd36c7142486264dc1ece450c84ab7b846d2b77a5c63a424665646d0f485dea50286b31b4ad06555195382d9271b1eddf3f43b144bcaecad0e246899443bd132c9462ed0e8d28642b3)
(k 7 10 0x21c5f11baaae507256a7242c52464cd239f8952c44acf65650d2b0f32390b5c27b179989ec5e469088cac49caba4e51945a1e56b325609549946ef858ab24ca318a830955588951bbc24ca352a6e364ac4e4958584ea0c9595c3d66c718e484b7898c78591f18a63a6c314c79bc2c4f52152c4d564dd1b137431376289ba1c8d76f7)))
(br 107
(br 126
(k 6 11 0x28d7223eab26d8a2b21e5733f172a31125c946ef9e82e5473f8cc6d0b051cfd7207928d733f1761e4a35cc5e32eb095314b955895126b9758b92557614a9510f2ed0e4b4674aae5672b)
(k 7 10 0x42c12aa52ce568a8712e4950792b496ae6b32b2671583aec8fa4216f210b95590f398689ea56869e4b121a959331673faea542668710e4d9272f5684692f4cd5f5d4aaec4346f4a857ccc4acfeba44c3c9272fa2ae60eeb))
(br 92
(br 117
(k 6 10 0x24e9b47c67cac2eccf9591f85ce495aba9511f85966a325293a3ef71294cec60ad57c0e8b1302ecf259cae7a2ce5e2bc1d55eb315f131664a55e95ae82bc9f2f13d94a5e8f9e68b07)
(br 123
(k 5 6 0x2b667852a6e064752785c34558b752a4626d9f13)
(br 129
(br 137
(k 6 7 0x15626e9b57c1c7795eb31553da960ce7b5989155b3cad89b2dc77aae0e3bd6616c3b91eab2cd9f2d)
(k 7 12 0x10647936790ee5d95e678672bd668728c478bb33e5621d660da870feab9e53651d4491a5e2545d99e97a1c1fd36798e8870b34ba5487cf65a136bb29624ca3aacbb4d9e43d936475561ed2f564b35da1e8b07087578488b65acad9e28a75255360fd4b63a9521e1ee3a875989b52c16686a242ccf42c9432b9f91d4ae0e8724e8ea1e489fa43c33eaa9196a55562ac3aacd46ef))
(k 6 8 0x23e59bbc2b28728ac510eb34ad77070aaa571b55833c3d66256b32364aaee3223a1ee1f230e61365d4989f43d1d51c6ddefd))))
(br 98
(br 137
(k 6 8 0x4dc1c4b60eab0ce9687b57acc2bd662bd56cf0cf4d8cf55bdc13656acccf818a528450cac50a6e4221667cac33caa22d4b3d4665ad3)
(k 7 12 0x42d030b181c1c15703286d386a562acd38f8d3257190b12560615703242d37bc353619e55c0c5890ed377c9c2acd37791916655942ef41c8192b7e8a190a6cba156c70a1a8c0c55a3283833cabaac1e072d13f8f8cf2ccab77bf52a09323c9b2cc49966ef85b1c4fc2ce7f0b8f9defd11b77b4d0e20d0b40cd347def1d))
(br 119
(k 7 9 0x9555c0c0f2ad81abc22e0e529662cd57130a31228b10e51ab422e3a2ad4ab381b3c26d038e84750e4da8489ab44d8ad898a726ca12b63b0d5ab4c1230d206950af69946ad9390346c4393d43536890794d846d9e9b51859c2c9ea5f0343ab491a362830d4f6064f51985a563ac7)
(k 7 10 0x89b4c51e422be97a6c4aabc89a569f8d397a1e3b0311f9c91d2ee424849fca44391e45a7f2b81bac878438bb21ecf4b52b1d44c0b32f5d895176af26c5992f5da1e3a0af5996f4589ab60628a99c4c7b24c3c98ca8a5e08731cac21906164c72fa1a1abb1621bc9d22ca54a8434ad2ba959fa1c20caea1d2aaf5dacdd707))))))
(br 90
(br 134
(br 123
(k 7 13 0x14e75b4c34ceb8f848a3b671d75147aac7592f28731146319a75b3ad4ebb1313ae2647d0b3ad035d817e5e8faec98c75a69b01dcf64b9d4a123a654891d11e715287524448a841d63a5d875489c5d60eb1d2ec24cea24d764a475489dd722e531162910e2bb0713ac753647448a3a9725a2e49baecc4cf2361d63e38bad5acb)
(br 117
(k 7 12 0x414d340c2b43794643a26758594e14ea307fd6d039fa1c268e22f9e576b30b33aa5215aa34154e414715d856c159e1c562cb04291224ceacf0d3aeca60a13e7524c23d3ecf09b3a8bea8aecf21131f29d0b0b33b94e8faed46b91766790343a262ec8da9c2268943b3d4640d62d7)
(br 129
(k 7 10 0x4f4893fe162b59eef0389df1d10e3abfe1623a872957615b1d176a567acc1d4d30873aace1616653d36751293c83dcfd074a50e5f5d85d93e3a9e4568ea95966698b341d768767ae44396228c9fa0e85a1d295d843a2c5995a3bd1344a8d9ed7)
(k 7 10 0x196ff09b899962cc9b858cb23e9b8dbbc33e2629d1f2ec569763ab3d7226c899728ea9c55a3a41444aae4f1f0b90b99ca3a878db3dde2431f2ec5c834ab675598969d5970b7fb4c17731216ff19e5da95660a53c94658c9c1e4a32c6beff658b342ccb46ca311b43946bb5c82cd0ebb19e2a6bb4385399e8fa25471b0f24392759c2daefd))))
(br 92
(br 131
(k 7 12 0xcb2ec8e8752ee7a29ccf2ec1feb33a88f568ff5dcf45d90521d13319688ecf48290f3187b4c1666bcb59e2ccd75d85096669956cf10e1dc87599aebb9ec0ca29292ec94c4eba2b60a224a887569a1659a4c23e47ab5a6a70933b83bace0a23e9f3caee7aeb)
(br 119
(k 6 9 0xd31960a344b2c55c6dfa29c9369c7c1d56614731156475673d87c2c65849b2e362cc96a3a2cc8f9eaae061271d10f3d27a56c15a6cf)
(k 7 12 0x4c53d27aeb10f9e95b0509112287ca44ad3f87cf5264f59e28d1217c51c6d76fd0a4a25fa8e95a1a73f146498c6eb9ebdc2cd4e2b59e7f82cceb3d19ead75849849cf542474ad27aa147966cf819210cb33d5b2d475ef1314633c4f50ebb818eb2eca31772b0bb958599768728e632910b23eab11b97aed0e47d46890ab28d123ad4e2accb2cd9e2370f5dcf5fad7)))
(br 86
(k 7 14 0x4c434a9298bac24d361a67b24dd626ceb126cf89bdc3ac69c563e1d71f9e8d31ef1398bfc4ce6259a1e3fda622b4910f3d19f138184bd768710e898932ee5e4cc99c560b4911234e2b3114e1266917d1f26cea2ee2e2629b1a60a12681966bb43cf5d70722a67831e1633e06878e8519670334e261a73d7fbbc99a7e256bb10b43acca387843acd137586789b28c83a1d773d11b51c4e06d7)
(br 80
(k 7 10 0xff3ad1d12b41dfe1ee839d5d63ac9b0937ba45fa0759ebfc1d5d7071d61d4cf89bde3acb0b332d159888d99644ca3859367521c49881c2d0ecf8ebbc42eaa3ad03678cb3ac518a367c0e7a28c4fd4e9e91f51b2dfad7)
(k 7 10 0x698bb75a1f311d71d1d641cff44d4a8e8b1146ff25b050bbaea3a47626f706758875519534cdeefd98b2cae843b4ccf21f0b968a38e8b314658b2dfa14aff2364e5a67ea1f314767aef162518b3196a33be1e2271d75846e5ebb2667593f23f493be36a37e84c67f331764ad9677c3c89bac0eea321c5da354a8ec0c8da1699933438ab21c659dea352bf67ad7)))))
(br 83
(br 117
(br 92
(k 7 12 0x4fa367b071fa1d51746bd441c8d3a99f0d12633e1a0f6a145c4f545509d60e5d0754a6ba22f4502eabcea4fc867a4f52945c24d5e575a6757ac4c2848d9af177e93d2473f21a9e8a11967f1f2a2194a19fca5177aa8c2ce0e252a2acd2144c9ebd51a5155a7e859ca48ba373919e94c861b0513e4862e4f5331433f45d1f7a84e6368f83fd7e427541498a731722e8f95d89ca61af7)
(br 101
(br 130
(k 6 9 0x4cdeb211074f447c64f59988d1a6ad98c5c8b87ace6370d0a6398f54989cc348d3f4ad458569a4f54e89f43da72b)
(k 7 12 0x254a323e2551f869d4868b3518bb35c912362ce3e7545ccf4a8a0c341d67e8b91b2533f95c6562fd23a9e9298693d266ad8993d434b30b33a92256a2c9d4a8599d448a430d58c1c1ed2a4cc46cf4a344c5761a46d2b7eac4ea274fd11b3394812d1a9505d9bd1aa313f8689f9d5fab18bbd45687f468245ea869cd6e2ec99ab4f64c53347c8da3f0d3a886d7533948ad44d0d13356bd62ef7))
(br 93
(k 7 11 0x1468292b3f2bc415060751b52a2250d46a1d670735c3a91747d2b166b9aa685cfd0e16699a1c919238fbdca222e434ad9fa8e322541af33418becfd668711f1d54f9f86f2971f2a35b8ba8d1a20f3316699cae0af5)
(k 7 13 0x3fcea4342c4ea732262460aad838588952884ad13afc34ca41d1d509d49093d95c144848b25491a1ea3116b109cc4e42f73a92b82895bf4459ef0d0f722e1a7ea4491a269f94d3dea13f51c6c4f49eac4ea94bd5aeb7))))
(br 105
(br 122
(k 7 13 0x9ec84f70c52ee425188ecfd217b9d48d90d90c144fd075c806d9fd6e370d28a9ea1f3141d760da87cc50762966870bb4393d1931f51905216878784ecf45d9671f9091348c47e7e296b743e626d7bd7423e7590850ae4b3518cb7b91f1769597d132be0a11283aec83b144ad5b87acd0f33)
(k 7 11 0x25621f2b2ee0e28e8ac1d373113343c2ed0f2ed160e86ae43150d679314f4adc3417257cc6669e93d56d9f2b96c4c8e97213997a6c26cda4de171d868b9122cb89bdc06d62cc55e33c62a1e3a4f4cf31462a1b2119f1b89898821eb71386a6d2b10d4d91d95c8482a7b0f15a5453d8ec6d72ef))
(br 123
(k 7 10 0x1361227e947315c898aec1fb294869eb985c34ad84a69eb7858c54c48fa1a1451798c6c56e2f235dbd442c9b5c898c5d8b1310b4bd1758e1a2c657d370d8e9530d248a3a42e630d7f81455b5d193178984cd8a9718a948c999cfc7e8510dac9ae91799cc5eacb)
(br 126
(br 101
(k 7 10 0x5d90b9f8b18d91f8ea6c43cbb4a9464c53f2ccb1166a33a898cae0aff0ca2ecb34a816e36459d43ab25622cc8b21b1b51bd49fa6633e362cc27b2d95c3c59a873f166678cf45ccc39c6d2a0e73f22f3346d46d7)
(br 93
(k 6 10 0x1051238b90595c645988715eb39885d17c95a46af46d730d2369584a92f50d3343cae62234c58a88bc6446c2c21cb946cad66d72462cd0e24659a352a45d46f5)
(k 7 11 0x1ea4a515225aeb711210f4396e896bae42bcb9868b121c4a67ea37a86499eaf15e9318a5b99e8b6bc2c1ece64e9174a45f458a35c9212555e18aff06f4758aaf21e21ec557ae4254872761e4a45f21d1618a872555ef512d8785d2555e12ab745b5e5617257c341d4c95193a21d1657bd433d0f4589557b5e16b3)))
(k 7 13 0x62bfc26333568b3087415ff3362c1c8d89ea24ad99b5c18b2b98890a57075c84b656b327e8c83693d4498c96ace56d77f88d27e95a2e326ba8f9ae1ed669508d9f8d78da8c4fd1f22f5b8d890a7a839586ba7b3f2568bcc5079992b11733575668723e9993147cc513ab395c15eb0f)))))
(br 139
(br 122
(br 93
(br 126
(k 6 10 0xb121d3312a588872be66b31366b97265baca283a91234b2c959ec8c4ce429e9ee3dd123dc7ba25965c92b5d106287234d86f1369f659af1b)
(k 7 12 0x2cc27d361129f65c6c1366f11b3f1666babc9d249330954ecf427d965993d6ba3f451666bc84ea2570d09b20d4620e671f27a1fd46d7082a24de57acea2eb1d648d0606f91d0d3629e53e866f65bdc41891943519dc4f662a188b629bc1de7a9f65933106438ee57cf4ada86998b195d45660893c95146cf5af0f))
(br 123
(k 6 9 0x2269b099a0d132269b75b1c2e5d657626ab09fdcdd629f694fe864fd432349fbf52229e75a0ca31333dd755a50c529d66f18a971d698a3d924c4a34cc9892e4853151d0e1ecb)
(k 7 13 0x26d132cc5898a07b4ec3e66cb058b155631426d62c913a266af22d8a21f5b47d3358cad664ccaa8a564a5232666b12aa6b845b2422eb75558b1596fd2a212b5163895a3e832cc5993e99b2d3a2a32b097598b37eb244e9fa08b276aa8343c9f08323cca3cb5c4191647b267a192b335c6ba3c4591e419ae9f99b2d62eb)))
(br 107
(k 7 11 0x8a8b33250d5884390d41d8c4f67e1e4fe57ccd76eb08394a4fcf49526d8a22d9e1631911a568878392d2b4952e68220e2b3d5dc0c2e5121164aa06b31d627d9623d56b96788b26d0311b22d2acb62848a2459ae5210e246d3d44915628a52cd7287172a323e9e8eb294b395891294cf8da5576fd)
(br 92
(k 7 11 0x32c9eaba7ebac256af5991b24e97659072ccab8183d9568740c8693396c15a6c509746d0f65a062cc77a5cab21a28a752b49182a6da63f42b60b1313982c35d6cf1d68fa064151f7e848e9e75bf61a4cd2125a90891a6c872434f9ec0c2be662ce8a90aa2eb83aec699310deeb6584db4ccb2528f95138bae1a33ceb1d62accb3ae733d0eb34c3a95acf4d88933d5665d74262679d53665cb626f7)
(br 98
(k 7 10 0x40c588914ac1cef10f9ea5a5794543d0e2ed0f1de4ad064db4e0a1a69b32def310cb82881a6c52acccb7e8d319659bf4f7868b30918299ed377c9c10e67cb429698ccca5aaf3d96c15a605d579ec57a2c8394aab13d8392dada6e0611648d3133d365593111ecf65ce42bd165588f6589c95467ab5314dcb5ef13)
(k 7 11 0xeb15e13d8fa1a8375aec7e91f2edd615e89b4c2b57633e270308710eaf5dbae0eb316610d4dac4868ad29566cf69bbc58a0a2249b7b85dc1433ca58ca1afd12264bde4e0c9988ad67bde264cccf06f27d762759f1917667c344a9421773d19f050cf4cd16b18c8b31c4cf2ee1afd059a3e9727d3a1339ea1a9f589770709769a6620c7b5684e53645ab6262b4bb86bddd6cb)))))
(br 69
(br 98
(br 153
(k 7 11 0x19e5888f57c0c237375791e2bc4392a21ecf58a956665bf40ba56c0d5f072567b84b4ad83abc4155eb381c4c9e8cf41d2a0a59092b2b7eb5c8291308f17d3b0520e59a1da632dee10ed732c3256243acdfaf5)
(br 160
(k 6 11 0x43a2649c96c4e0ad31ae528a55d96617657cac9b19e4894acb0a555bbc4395667b5e361969b2bc8682c966a577b3e46fd23634ccb2ae26f7)
(k 7 12 0x4b4cb90c3c7aa26f70b1415265d8f5598cb2ccaf1ea0c958bd5965dca465b3e462cccf136af1760b2a4a1d66f5242d785bf4254b34d91941cef0958c895838952c5decf5284793659c84fd12b1912a58a0aef1212cc5f1229567c1d5e096a433d83aac82ace261d4cf12e839274852d25b2b67a55af03)))
(br 101
(br 123
(k 5 7 0x23a9ebad312b447927a99218989d1d675416ba1fd3123e66f51d657e263ad1332482bd6bb0d)
(br 126
(k 7 11 0x3d46ba4c6bd7450a6315262166ff29495bae323fca53ae1a1fc75d1c95ca5eab12626b9662ce1e4341d5eb5d8d8f543646bb13135c6bc36364650d91b3c67895ac5d64a4752eccf6b8b335c5d8c958ca5eb33)
(k 7 10 0x1bd6627a8cb5e36ff075aea6682bd43fe2a2250d58886bfc82bd57605f82bd666d327a99907436ba09594c1cf529e2573d3d667054e88294256c1e2a20b1920e82cf44a5054ebd43a875256bb0d5899eeb)))
(br 107
(br 93
(k 7 10 0x44cf42cc89256573110659c6425e9eccd5b1527a20f3d99bd459933448cf294f59083d61699acd0e29494acc958cfa7c2c528ab4499f1b112235eb334abf4a794f145455075685ba0f0f44cf4f20e30d05f83ab50e10ea512d9eb3c5994a46d9f0d15aa393d99c1d2b03)
(k 7 11 0x40c4cd5d4abac3ac4ccf3039e90356c540eb3f67a8929f0d1d6ad3c887a66b340c59a26a794f99bad2b0b2063f5d68a83ad2a930953f56644c7a92b3d759d616c91274fd31112a586a322850d21b2105d50912a39df3d21a77a8c9f94786a5683a5606cf))
(br 89
(br 122
(k 6 9 0x257294cc1067564c2c255138583aac41d52a89c2e9e44c932c592eb266d31fe25499bfc1d5624a84ac2d0f4f7e84aabc4761625695aea66874161ebb)
(k 7 10 0x58921859215d8a529f1d67c0c6795e2ed0b7f864c2c5db3d4afd14f58856d3e16eb0af56a1e3fda610e254ad57aec2bc8753e3acf8182c68e85a66592a699a162550d349d4ad75c1c9488cc759e21658b24147192328714643d063acf818295038eb3da6ef))
(k 5 7 0x8abac8792f21b1d81aec44dd6698f75b92b41c255fa83a6d76f50b1819a640d6e40c86b4d9eef)))))
(br 153
(br 55
(br 101
(k 7 10 0x1151673d11f758956bbf48ea26f707bcc498bad8e50c589ef313167e3acfd34d66f509598a327b8a327eeb35dfa2262f9ae7bab48d8b1314b39f9eefd7aca40c58e95b677b8b91727935c2e4eb9fc65facf13144da67b8448976290f98cadfa44d0729f2b758892347bab5eb05)
(br 107
(k 7 11 0x1261ea793fd0f0eaaf33e16b315a42d8a6790b33d670315e1e4af598892cd6e5155d0b32bceb3d252fd5c99eeb1724f51221c932cd5a4842cc9ecad195c92b4b51b44a1dfa55d37314ad0892b50e58c6606484b108da265659a1deabb)
(br 89
(k 7 11 0x5cc14294b9959055dbf48188292aaf2565dae5fb19105699d641433a94af81c4c42dfe4ad0f5c8958af56c4e0611283172750759eb25d70725615efd14689b4e16484b128d76162490fdd62c47eb1469844ae5fb0b0b164bac47dd67e9a60f2a3878bebb43856b4c4ebac42d925dbf65213a62b4c47da656e1ebb13a5dbae0af5)
(k 7 11 0x14269823490a569d75a0c85895a75d68f639055dbd4226252931267583abccf75913123498eb4492b67c1da647d76b910707b5792b67c4e060f73dbd47acac82c7c1ed3e1ea7bd9d1f131053d91395c1da61217aa1c7ac1576c5))))
(br 122
(br 101
(k 6 10 0x1ee62a5cb318a8f27c9095a3de3aaeb1c9e96225dee1629f9582cbac398beb311b31639d456859cfd2b7eca40bb2c5d69f23e5612b47bac56cc58f05)
(k 7 10 0x14247bac75b5cc50933dd5a1ec9722682a7c95a7a12e8324295a3e3a8762b4c758d33ad0612110f5d508a147bae26c708fa0e0a21c8293120b5b43a0d8a046d6d0e890eb9fa4283083bae7e0ce9311a879587990a55aebb1d619caf0ce875d82ed0efd12b43bac5190ed3ad83a90ed309321d5e574ad47bae26b3))
(br 107
(k 6 10 0x1314f48c919568c92eccb9ebac485965d8cb256bb28452a24c59e8b33ac23e894ab2c2ccbb4acae620cf51b2d2b8cbf444d5a162bb1d7138c90b3acc50874a87f1e48744aee7b03)
(k 7 11 0x7fb4cbb1055b976eb0d37f857c0e2644dd6b3081abd063f56620a0f68f7fb4cbb14a34dfeb38f8bb1fed38389ebdd030af81acc242879eb4e26c524e7ba0e8993f4ad133de624c44f4b187a57192622ad139ebdd4a1fa828fd474ad7bcc41c41560e7ba84ea82cf49ea0a1633f7ec65d6cb))))
(br 103
(k 7 11 0x2cc4d84dc6e1ad32265d90d112b312257ab4938adcb626c521a5155ab969c144356611d51a6dde8d843d4a4fd37231366bc6d96fd09b10d48536c58989b18a4e61a246431365bdc139899d489bde1a434fd226f7659aeeb049843c74a350b1cad7788ea0eaf0bb86a95660b6b30b14f51256aedaf03)
(br 130
(k 7 10 0xef18e89a06136b1225a6435d65dacc329422cc6d448f74a89895ad30d398aecf74d93d4c50d75b2c63a1e43d7618e879eeff6592d43c77c9c77996a1bfda62b72d89b144483acb58a2431f43ceb5d86999675c35eeb9)
(k 7 12 0x32cb72cd15196b12ecc50b926da6ef18a26ceb65865a6dde46ceb6bbf47785dc7566162bb6bc0c2ec89b4ceb868d32ed8a09b989d70d44d96f71ae4558e5c883bac75c551f5987bb4d8a15181acc10fadbf656c500a541cf5131b7e90d21a9ea24ad81b5d7687))))))))))
(br 140
(br 126
(br 88
(br 122
(br 153
(k 6 10 0xeb4188355b14a72565387529cef6486f5dacc94a2e204ef13e77cc67627f2310f2062e77d84958b0a2ea731c185f02fa7ca79d97b3f0479173b2f4beefac879a2c98cec8b97e42cb)
(k 7 11 0x2fc7d769b1d6c5176b31d65d8bb05dc8d2b94a2d6625677ca493a1f4765d3c4d95617d6626c8b65826ccb2cceac994828e8a9fbacbb8fc5c95891cfd0f658af7991f27e4bb16361233a9e6c575a9c9d8c99f93b4fe3e49d1b14e959933f94895c9c63cb44b94a91c6c4ecbd65cfe8efb))
(br 98
(br 82
(k 6 9 0x1168f22e22de61b4959a5d68331c3ed164db3c41841a065a3c876cecce106891e5310f356c8322a0516b30f333d3b9989f7d93b3ae2e1334793f3b2b699c5c4fbcc2ce1e79b3d16cb)
(k 7 12 0xfb3b422e6e4aacc79b3c45b2c938f345879a9e37311034ad66236a765bfc20d8e6788f0c947a2d965393f07dd04a79fc6c22d96c906945a36f3ac8102a7959933f12b4c94f1b1664fd965399e8ba2820d3253c6c48d4e48d064ade68b98bac3b43cc75b24d28b478988d28b28b173b536256eb0ed34d6445a2f4509ba566945cc5061066d33c7985914d9593f45e7a6941bad4eaf))
(br 101
(br 82
(k 7 11 0x21ecf14743cf328e67cfca3cad121773d0a29d99e79d1d2a8b1d623c4aa2d9e11e8b798598834aa2e773323699a4e3ad9e24e8b79867c344cd16ef1924fcfe76fb1334593333dd60fc9ca1e5d9463bd0f4195c9ea3e99a7e7717)
(k 7 11 0x10d24648d9f1705f33e365392b3cd1b2ae8da4f2345cc446e0a4c4a32632316614f5dd4e627313f43e62694593b4ac4f4e64585951cfc9fc6d4eff064a067e8d845c3499c848109b20d3e22d931bac8539164acac27e66538b34592b3f09d22d0317a29294ec4cca79593f1b0ea27c832f8753cc8339a2e6246c8b0a78d93a266f3266c920d16712363cc8345a54d2eb))
(k 7 11 0x4fc95839cfd9eeb05d9c4957d84aaee622b3034ac45a0ebb7f8c92745d99279d65454c5d61761bc672567d8679dadd06891175d917868f33244eaedf671131339332eccf45a554ab316624c7d99e8b0c97d8f332516b3528a7578fb13253abc19c8b3887108b2c9d55ec923649c1fc5b98a764dc2bd5d171b79b3d36ef))))
(br 144
(br 118
(k 5 7 0x2cc8d8bb758b30be26d2abb0815d85da05d68352b1475867c6d7620cbb14e8d88352bad8ad7)
(br 83
(k 7 10 0x7aa2c64abc7a9732b04adaf1508b6bb3d5ef306928dfe4ad3b28c4b9e68bccdae1e7337ab2c59a0e4acf34ce623fcd73d51648cd714791bd53a1ea4ac8c838c52ce473357aec628c5578c57f8a34c49d9e651a5c79946cf6b8d710e41d2399aec9dbcd7227f1f15591ccdeb1b1762ddae3cc8d9173117669658166ff9da4731628c547dea3153d0f399c6c102c5999179eabd72eb)
(br 153
(br 92
(k 6 9 0xcb829842adae29e6f6589f35e7a1969f196f30cb4baae1029724ccad730b3c9e8952766bc6cc2bb03f90ea5308558ab6b93e5d986b21d69da56b320a8ba76cb13e37aed02c5)
(br 101
(k 7 9 0x33c23f3b3292abb067a2e4e16423cc31f9db141a4a54e99e5d88124c6f08b478dea562bac678710de4119ea5a08811fc8f20c52a2e761764e98aa58bb5c2ccc248e364595325445d66614e9230d740c5d8af5)
(k 7 12 0x3bc5d8bb759de7aacc5785066ea7a7a8333dd61d652a0d562bca51ea23f3d52a0d76247310bb326b2eb12b40bd44092317e6e4c40d50e814192aa559b145d8cf389420bb3ad06a5628cf1d65dc5c6785d758cf2ec713154b419b8b72cdded7)))
(br 139
(k 6 8 0x1726bb2c5c9af03041b5d4aeb166629726baec4e89d9d9e65d8529ae791969d75c7c32cbb528cb2069f2ed72176cb758758b981a05aecf)
(br 76
(k 7 11 0xeb8faec11549a6d8e67bbc165263ae3e4c4328e24aa94104ca48e7aaf3d5762ec77bcd9eb309b2cd9e206ff504328e2b3236835db5c3d42563ea55d8cf1ea20d4a4daee461067a94abb0a55d99e9b08352b5e361066b9474aa960635c41c545d8419dd6620c95a7c7dd6c5)
(k 7 10 0x2ccd7246cb1663adaebb1d61949d46daecf19633dd6c51d6658cb35d76246bb32ceb62881a36d767a9440dae24d662947f24d96294eb126b30f519240a9646cb0b332c8152d058a18a4aa942cc52b2e4643857c8c65d1d2b4f5d875b1479acc177233cd4a75b2c1a4a5818711d681a36a5a0b5d9e8b))))))
(br 80
(br 130
(k 7 11 0x16630916ef02eca46109d95bae6645a2ecb13613ac713ab77584393f59ca572fb13645cfb5c87da4dd61068bbacfb63820dd66f12a20e6e8b5788b45c58e668dae4ff08b40926eb65b147f8fb46d7207b62bcd5e2e495a2ecb0ff24e560baaf79b15d6a7)
(br 151
(k 7 12 0x53bd4b914e5cb5cab0f54c58a5c98e22ac557897455ae1124bc6c4babd4ef308b116a77991f12e4595ea73b656b30c52cd3618b394c5ea2dca712653acd723153141c29d7a5c98b3f6bbec5986bccc4ebec95a36ed5b98e4a4ed5c91f24c3f8ed1bd064cc7f45abc98926ab31d8aeb)
(k 7 11 0x3ec7dadca71d62cd72ed1d6639471d6ed55b14658b9778ef6b8d745c5163afb8f898b5e2a16e5c8fb6b8cb3ed933f1926b9731b53846e7e77b5c9f91b6bb249fae5da1af151f6759161ea759aeb72e636a71922ddae0bb3f5cbb6cea319213ac9758ff3ad961ae9d11775b14a7a28578c975b146296ed70c9759fe6bb2cd21d6c51299fb2c7db1e6245c8d9d6a70d775bb5733d)))
(br 152
(br 81
(k 7 10 0xcb10f8d8d719eb34c8cb166cf458a3a9e97aedf643c8b1766b9731b53c34264a722de60ea45c9df6033b5d6efb1ae5cb2c6796e8b99899a245ca4ccf0d75b8b75ca9e36ef07aadd4e5c8556668929c4a54eb96b8a72cc6bae5d633c8b0cf528cf6b8935cccc6b9027f97aa7658639728924c5ca9df73f)
(br 130
(k 6 9 0x2e47989b08999ae5f6ef1664cd9663933628cb2e44d972fb5dcac49cff658bb1fecb1d6c5959de8b0eb22d8a22ca795853bcddeaf17229c5993653906c5758c72cc5994e67ae5f73f)
(br 74
(k 7 11 0x2dccb15933acc4fd665b828a0d8efb05c9d6fb5b84ad1b4cbbd8e54d3f27e7d917294f596930eb5ba9c4cd3f8ea1e21e8dc3445a36ef79b3c1966f7990f21e8dbce1a14a7fb2c41bae7e2bc99aac1beb68f85c9bcaf99acc1d66159a9c579561175b47d6653cbe56c511b7d8abd045109b62887bcd669911657a36a728ea791b6791b97bee1a0b753bd4b90af529fec508b29d8a7dcbe56bb)
(k 7 12 0x75b14b30cf6b8cf5998a8b16e5993f67bec1731b256af7988b256af59a9c29ccf7d98e1433ce1aa72667d88d9f76354e1a29e56d75d8eb11f7da244fcc77db3c1f6899581bcea712261abb598f3256bb166799773311f4ceb2236126d79fd6652fb5c8f33ac2cd028b0cf31de617c40935764dd661766141a642ce7e95ccc879d68d841bae7e2ecb395a9d8a87))))
(br 160
(br 107
(k 7 12 0x10420cb32ad6e628c565a9477a7e174e23ad1b2370d1e667bbc99cfc821573318a8324cb32ed4b2f1161da716487dc54cf5e91522c22a999bc998fc674ea24294e22a681d6495a06a544c6d76256eb266799761373720ca70a799cfdd6810539073f206b226c40a0d4b1b62a1c21433e4e33e662dccb9fc7419c613b56e65976a5448bb454cf17624d9e1d6a733e7f1d16e6599e2051b5da94caa3)
(br 98
(k 7 10 0x27eeb13f75a1c7f9d6578af46e1a21e7e4107dacc9f20e7e28eff2bd2b4504393f4d8cf57a56ce1e699a1caba4e9b18e679334e916eb13328abc2cca70c28375cfe0b1d21e46c4d97619c2faed6608abb41a050e2045d9264ad67371665d97c579665d90283978cb256b3236bb15665966236675d9452aa5)
(br 101
(k 6 9 0x115176679167f867c14a38ea6c1764eb1c5b8932de672b45e0a2ed46eb13e2ce1e2ed2a2768daec4750f59b3d46a5)
(k 7 12 0xeb18e679fe3ecab0fb76b1d4a19e7d867bed1b76b1d3620a4aa4ced29d5eef17633dde19281c5495bb4bb7f8f3324bb514768f22ed3a4175843eb315274ed27aa712abb2b22ec95a2b3d5e3b4890cf77a8c27457a4d9f051da5d84ccde8b4fc4e9169fa6caf67a563a3b42bc8b28e3acf08b2bd2abb089112a35d8bb43d9e8109fbb48967bbd4ab3))))
(br 64
(br 176
(k 7 11 0x13f75a9c598b3758b35dccc4b63e99835e7ecf17a22d4ec59dbec166195aecf8b8f5176b9117449ea5cb2c22e8933d965db5e661964fd72891af150b396aedf63ccfb33d330f599a2c6b9ea35d733f5389fae5daa3)
(br 81
(k 5 7 0xcf65a94598bb7d8cf65a6c5397629d66d713f53bd47d8b35d93f538fb3ac1ee669dacddab9)
(br 130
(k 6 9 0x29c67acc9eb2c2cd5e32c8ebed3665029d7641bacd20cba1a721d6b39fd6c75cce3ac5176538cf2ecc227eb1897599958ab9)
(k 7 11 0x5bb5ccb079a94d767acc4f59e76ae4459367d831ec7390d74ed25d6474832568ed2499ae56620cd72e420d4a6bbeceb1fe8bb2e7ac50fb5382ed4b3d598cf2f4acaedae2cdea33c599773d3b5722e445c33c7d0645656bb11f31e769e9274cc99cfe5efb0fbad859c5cfb14b33a493f4ceb22cc5f1fe8ba0ca79ebac26c26d2457ae4579d68319ea797bcd8a87))))
(k 6 8 0x2cc59ccced29c9f8ed33e76fb0cf4594e769154cca7799271af3f4cc7694e67cedf6ef0f37798e2cd762eca74cd9695)))))))
(br 118
(br 117
(br 144
(k 7 11 0xbb09da7ed315ebbac8bb0d341c3d4a2cc59b24bb1925521e5d93d1dd06a57fb144796e2de2a2dc2ab154ed70d72cca79d82dc7b45e9ea79a887cd62618e20c41a3da6c52cc34d0e5ba9cd71ae59aec5dc8e1af5)
(br 138
(k 6 12 0x10f2ed62162bb0b11de92c983acc5d8c928c3248399a3e4ee56b144d665082c699cd4e34128d1356bec2be161768728c2b683132dab19a84d53b3894eb1958bb28c5bac61ad7)
(br 156
(k 7 11 0x8351ab425e837db143fcfb9788f20d46b90ad27e59ae4529732f7dd0408f26cab0b62826d7645daf0b5c855d4f173fc6b89f9558b0b438b33fc21cb96793f2b4b95d81bd8a5cd4443cfd66fb978d72ec7aacc6b8ff5443bcfd66b951a04225ae34c4fe36a714efb11e2cdf641a958ab1)
(br 88
(k 6 10 0x12f4cd2e1f6c912f7da1abb43ce2b32167d8b72961ad709d4193620d6653820e569746d2af51665384aacd9226ca76b8690d2fb22e9787995bd506c5)
(br 81
(k 5 8 0xb750cfd4e59bd4d71278684aaee2e15abb2e67efb)
(br 151
(k 6 9 0x12b35c49acc1028308141aee5612e610ba8159bfc5b8c55d85d93dae13d170439c483218df3f59c1c2e59e5b88709b629728110ead5d82ed0e37cfd66fb)
(k 7 11 0xa1a3c9b11e4db145d8bb43d335c8bb62c1c31d5afb0c52b4552188f45cde22ec54db5c41cff628c550907216d73ece217653bfc29d4238bee56106c50ad62a8414e59954ad5d8b3106ad639c61a35cff267070c9508c92ecc738bec59856bed8e106610a7838c77fa058a559ea1c598c730841cb38798f3b4ac33df683ccd2e31c18f0d7aa0e7d9c55a2b4833247dcfc5c9f66f26c7db1e3695)))))))
(br 105
(br 122
(k 7 12 0x4ab1c2cd4610b59a8d1396a04a10a1316360c2b38791b42c8dbfc236c7778a5958ef4cd2bb3843985670f4a8c72cc296564ad670f97815b1b77936c70871d4a787acd475109b2264d88141b154a2842f90f3fd06c513b86a9e7e1d4bb9189ac4c7fce52b2263bc958f89aced4f0f0a3a561e7faed6721)
(k 7 12 0x12110e5888fa0d46878255931f42cbb90bfc4854e11e4ac8566166b10af4188347c854a8e857c862643d1b042d3b41cfd134093f276b3276a558cb44a93b21c4d966413688313247acc5368e9b2a821d76b326c51d3f85a36177530dab34fe768352c85fec521e2964215ac7136c993a3a2375712a25567211364b451d2b219d8ad8db1dfeef))
(br 99
(k 7 11 0x7fc54255ff2104793659a96428e89b24207952c8536bb12b90acdfec50b37f89b0f690acc193214d966ff1671d85bbc48d3628c9f8d2832469b7f87faccad15aa30837fac62afb126518b15d895a552f146810839590b4ae5ab15983eca35688362887254a34dd4420d8ab18d89b136bb1395249595ace42f5)
(k 7 11 0x90a0d4ac50e64992d41ae4629217aa9c4d5730715e8e92d5c84855197cadfe50c41a8c951064aac5217aacc3897228240a95074194117241a044292b97a5a71439462b23fd4a7aa0d6220c51966a790b5c0fb38bfd660fb43946ff56820d4b2108336ac423759438bfc2e422747da94b31fe294fe9b589c451ab5af15))))
(br 122
(br 117
(br 144
(k 5 9 0xbb29c8f93511e5994e13e2fa4c79a05970599a741e73b53818a81aca9e3f0d)
(br 168
(br 125
(k 6 9 0x11f16ea72ec4ec5bcad624ae5e27cbb82a748fa2e3165e2ec5db1e0aad0bb8b92f95c741023792705256b16289fc5d770d)
(k 7 11 0x24f05079ac58b0d0ad5256635e1b0b0952c56623c37acca9b2e0b332560b74a94d4748fab54658cfe16102c516e9508f9e759308798759dc7d02a32168785bcee36b18680ded39fadc86c6e0aa71769796213341b144cd4e65a6ebb828a32c45998e4cd9705408a34bcb15290b2c59317))
(k 7 13 0x3ec2063b130a13790d2b5030510d538a37dc7c2054e1665bd3c16e5994262d6e7e16f0da7a9e0a53e270b10b4d51d89a0b3311751a0a0755998e31cc98bc2c8292abb0bb2dc954166250a9d1a44c254a37dc7c4c9132ecc734e6618e5d9ee2e1845bcc54f0b226c5568950ad85c4c4aa2682a853a4cc99cad6345)))
(br 105
(br 153
(k 7 14 0x1132d13196a549fa9ea30a785a6a08736966a70f38e865a541b54e59a1e5a6115a5ea242850e9dac8a732ca88adcb54e5453ab397c3c0be9d598b350c4c778a79f96698c144d53a14f3f2cc62af60b21)
(k 7 12 0x93087a274790b142561e90aed0b23e32cb385843d2a82cc57651482cc50f628b325a26d7ac547e429923e11236cfc598b5cfe62951319f840cfe3ea3858b3898954351310d9896c21e6205dd650f0d416a26d0da2055a86a8e3618a8710d28c874bea2324b718a8728e626d043d457221d768910b379323a90b43836c2d4689a5eb3878b344c5990f48d8a0b79dace3e9d2764ecb38fc3642a7))
(br 99
(k 7 12 0x44c65c2c85976162cb5e8cb79c3c415135695132c3dab44ed6665a563da74a8c761e19689a7642610cb6288693ab3051cb54acb588cb2ee43171064a946544a14e87fa0b3f1464acc5761030510541a26a16284ba0c2fb2d62fb)
(k 7 13 0xd72ce661131b1ec8dcccf32cd4f511664ccf3538599e6a7a8cc4539964344cd4f1f2cea219279a9c4592d309573cd4e57acc9991d4350a1e66196d66629527e99a2e29c53c5c599ae3fd4e4352dac98662a31062668b06bcce5aa522e5ea2596434378ee9d59ac45c9ae53d176580f71b5191f79cc54e4ec9d9e6a745d6721))))
(br 130
(br 117
(br 125
(br 138
(k 4 7 0x27c6592b205664ad428d2748da064c656ad)
(k 7 11 0x5b9969d12b5ba9c15b3f98aec5d92b56b3c9e9620b799d8c53cfd761a4b91171d6282b527410de15b4149a842e61a56a04b167ce45399621ab131cc54185898ecb4f8932064994eb719ec704996727868b38b8a1b3e06c58e8b731c6594ec518e4db3d5a23429e1a8e9b49d0de167274cd964fd33539944ea54868979563a204ff28620c9f97e5e6f4eb14638814dab57751))
(br 98
(br 142
(k 6 8 0x13f45d410cf32ca73794129d26a11412aa0481936207331031759895839274cc23d0237c5d9606f24e0f3f2762046f99c5d4f51)
(k 7 14 0x5dc5c2bc9348662a74f424e7fa64a745c4c94f215d93714f1b79854e9e8b84c94f0b49c69c5ed66f053bccba0f38da9c4190b53d3c539965d90717504aa45ca736a0429e554ca8227e2bcd3a7c2c34c6d4e939cc348b94e7984553390cac638de29c6f4086f29e42bb09bc0ea2f3aca74308a722ea111e4c89b8b84092683cfd1753d44d214f3f09b40c5d3945662ad))
(br 101
(k 7 13 0x11d2568dc345b8164f349accad8a8954356267a2c4750d4988d274ad8a8811bc256a2ff5da649c89cc6e1a46e422c45099ea7ca42b69f1595a9c40926378ada48a12c5311532fc9c5693b4f15b5f1162c53acf958aa8f35092a9d90ccc4793e4e456ccd4e5889f089a89bd761766f17656a059f17)
(k 7 12 0x4fd4e5f21a8baec29d7642cb123a9ca9c9f8899b8b597c953fcaf4c8329be2e4dcaf0a20de8940cfd4ebb86acc5d99e27c90a34ad998408de752b4478752b536cf21a37aee2e22f3d11746e7a2beaf2be5d6b73f286170d0a146879cc55b4503ccc30b86c854eb9))))
(br 129
(k 7 11 0xcf90a2c2bcff5da644d9321668aa64598b357ccd8e116af5b8a0c748b67bbc59939678bb2aecf8e84eb1cbb4dbec56cbe4aa2e7d8b14562618e810818b8b37dd463a2f44196645627331069b8cf89a3b1757859d444d94d59c85fec5067d063a23d5a0b326d8a67976818b8c5282bb15a508a19cb3df6b9)
(br 105
(br 144
(k 6 10 0x9598eef1760da4acc5624eb2c102bd43662c51de254aca6283262a762abc262b12ed962658aff04acff3ac7c2e88fa174f3aa9e1a2057ab9)
(k 7 11 0x45c2ec9fa2f1d4a96b26d2b89b144ae6614520536cf2ee2eb91fe4cd1f95a1a2062ecb09b136cb2e5262668f47c0f6ad40acd3a32c988995ea6d622cc3697a569164ae2e9b28299ae59eef0ff6588fd15722bcb99987fb15323151321ab953c6c31cbd778a8a62995045063e98a6d9610216671a089329e629b14e59a62af56949544ad12b31c57ccd035904cb1d335ecc58b15))
(k 7 11 0x32c0dac55e89f9455b31053ab662fb098a9d8aaf12165893a633f7dbfc3cdde4ad0b6289886293a9959bfd961e656827676ff659133fd8a9918a3bcb357cce2a44c899fe9932e3608344d5a4ea6c569769cbfc44d3610697273157fc6df6c7))))
(br 117
(br 144
(k 7 11 0xb91666598a314bb5cd345d98a870cb26e8fae576f30cb0eab979b3c42d6633d96565075058a8b1e6254a54c4af5d852a0ebb6b91533ca890252a62bb0d298ac5960930612ac7d061e5766bd646b9068aa958a990b5abeb19d5728585da5632d1657cc451ae45192b62996557f8bb162456622ab2c8582e9033b8f8cf1028d88124da71fa0ae5e6a7)
(br 138
(br 88
(k 7 10 0x1312cc98b2c34cc72bd064c420d8a8b599af4f0f3419074dd1f599ae4dd231af1b10f45a373165d0435d2b8d86bc6cd221f071021ccb31968b2ea568dbce62a717648d3b6b8a723e5648d3b4ac690cb9da94f24e467cad1612353a7c67b5e36fb)
(k 6 11 0x35ea2fb1966b8de7d887b2cd752d045983ce3e9bb145db5c8fa0eacace821e6bb26241d1b13b79c7d2bacb154e19ec52edf6871ae5d81bd02bb0f31950250a9d6614298a9d412ae93bed96a3))
(br 156
(k 6 11 0x3fca745c2ce2e10f278ebec173537f8a70a1a6a2ea0ae63e079a2e8153ae6161543edfe24cff4ccc41fe55538b38b9177da05415d99ea30851b596349173ed4a0cf53c2cff3ee62b1)
(br 88
(k 7 11 0x15e8311e41c3c4d91e22c9918506f3093262ff4c90f3cd168bacc296828bb2c19e6591b628db594c5328bb5c1e66d8d90f46cd22767fc3c126c58dbce62a70da4ac36aec5391b3293b36b5eb24acbb07a3a849cfcda8db5e62fb)
(k 7 12 0x18a41d76679546299e8b45c24ebbac8cf8ebec15afb639173ec1b5327dd641f73f4ee0ed71fe41d0215471aca9c29cfbacab5761a641c5c3485540a9c53bfc8ebec7f90746e820811846d79c6d4e20ca77dd658a8718a2cccb236c54c859c74bb2b4379ff0f46d4e2b62e236a715acf1599faedf695020cdebb59972132bb659314750f10f5cbcd4e29c21e4e505599faedf6a3)))))
(br 129
(br 125
(k 7 10 0xa52823bd412db5c8a91d27ed713fa8ae5762a31d35c35d1d2eea2b967a1c26c67976b9a8a54192d78a88ea6ca52e4d75da8c77896a733b5284d9265d99f570bb389de13b8ad6434db49da95067f1766492d52a8daeb1)
(br 76
(k 7 12 0x93639622959eef12610f1d121a7a1ea51464544a9850eff12a29642af5d843a424852aaf10e51a424aa959e0bbacbfd62b312a3fc4aa9642166ff58b14a08cf2b2bb43859b3c4188352aecc590829506bb51828cca4285999e65216423fe5a26ebb36d6562d7)
(k 7 11 0x4dbbc2c4a34857667acc5dbfc46e2a295626788714ab123658caf46d4b215db5c15abb33d0e5452a588c510e5452abb14a77825a9566b1878b1058a95666bb3d461625d8af67acc20f595784aced4ac5176276ef1c59e62b5e424745896e67bbc678bb33cb1878b133d463fe42b31152eccf438cf5193b2eccf90b5e828b)))
(br 105
(k 7 12 0x11543caf10f45a2ec524252b2c25e67cc4b128d214d84c4b196a2a6d12a5899f0f4855ea714e45c2ed0ea78788f93b67a9e42b91724da3624c3cd3659b3d1621eb124ecf8b89c9929b242af10f1e63a90f219d8f312140cec878dae54eef24232e2a2c465aec28d2159c2d16ff)
(br 99
(k 6 10 0x11759996a512159abc65841aec455764858a2ed62b31238ab2d32ff2362168da4c79b3cb14cbbc2ed66798ff2941ff2798aed461323250eb310e3ce5aa558867a6c4dc9e36fb)
(k 7 11 0x599969905197a4251a9c65a944d9215992153abc35ccb52946242b335c9db2d1613621d06c515e85acc4c5464c56214b2328e82cb4c84c67ea353bfca093f3fd2724e11735506af3143843acc65a9436a6c3f8dad7588658a74dcfd271239fb5c4c67e55d3f91a4eff51bec20cb34c8a353832cb929cb39089929d2a2cd6351958a8acca712a45c9559996a5095598b32554eaf242659668b92153ae5e70f)))))))))
(br 144
(br 122
(br 118
(br 117
(br 137
(k 6 10 0xaf28a14289d469a4423da623c8791683579e43a9a61ec911644cc7b46c37d0ebaa29d55ea10a24744a87546d1d0f598a5a871d04f9ee520ee7f558aec74af3ad1d42b7)
(k 7 11 0xbb31cb70c54785dd0d366bc9c50859cec419674763c7c2bf2b539476389b13b51d8e2854357a0cd729d8b1b0a1a0d5e2c54e6b8a71e4af5dc8c958d30d38fa5683628b71433caedae1435d9a6955987b28c1d469cee9e95adc23651428513a8932768750b154f0f))
(br 93
(k 6 8 0x2467f8ff43e56831fe3150d91a6c4ae1e8d91b8690d91a9c28683528a1a0c5768650e369529e46d708da78d37f88727a55e9f232af2b1a64b50d4ad0e1eb3)
(k 7 12 0x1d44187189aacb70839f88dc354e12a4ad4f0f13a3692a4ecea2a90f2844792b69a3c4d6648c91a8447d2e2768352a467913b41a3e46dde4d966ff169538a79183cbbd4a59c3c9d8f21065113679b488f09f7ba6c47a9e4648c368eb6959c4d8ad318a2953614b0f1270d11f4352e23d4ac521a9b69812b1f9dc3c524957f89587cad66c7)))
(br 83
(br 117
(br 130
(k 6 9 0x25699bdc474bb8b820d7a86d3e1f6b17a5b9422569bbde1a14c7f24d8b1b1533791d4997624c62d4c9faccd3a38579ec930de49d4e521cccb27e67070af0bd98c3e8e32c50af666f3)
(br 126
(k 6 11 0x1ef1f1162555f2308324e8e0a1a3d8e521432999c1c27696525559984fb2cbb23a5daccd73ce6a9194f4f54940c5c43506799ae5c8d76289135c9f6589f57c94cfd6f1b)
(br 134
(k 7 11 0x288af32ac49f8f357e564fd5f23657e276b9e9374adee2cc9518b13a3c745091a23eb308d27962f3a38628cb58c6c629630f10f65bdc51966315a71f408d346c87a56f75bcec46cf3588b793e87a9f3b2f6bd9ec8c4ed234b8309624aa2cafa3849a2634e4761147a9c1e9f29)
(br 131
(k 6 9 0x1474cc5cc7c43b14659773d16e5d93e65a345b90e2cca14aa741bcb79488327e6a79af4629132ed3e27eb309327b15971d)
(k 7 10 0x52d3b53d2b17a2f69f4704e91a5ecd69e95bdc5c8b9468f34e97b1f062b2e764ed0e4ed5348e2e9c9230836ba3f3b24662997178dcf45c96e21d8a32c8b8ea6584f8eb5f5ba367a314948eab74e82cca595fa3a84eab71423dd474f6d61fe36c58e9354a43fabe43e6af71e63da6b4747c418f665b14afa857b13)))))
(br 105
(br 131
(k 6 10 0x1294f61b2b21b1b26c254ea8f92b46e52b7016d0e6d435224ac499164f126873ab1462b2c3991a9aa462350d47d6ebb)
(k 7 11 0x25ac525662a3f0f20a94882cadee8fc342ecb79da3646c62cee1e4cd1f828b73145bc748d91f9d9e70f1762ddef0d36cc44ad1f07595a3f1b62846ae482a7649b161a9729e7b85b996519e865adc409323ab1626176951e62ed2b2986c8c8f83aa53231771f8689da0c5b9d62648c11a40cf677351766f0b79dc7e1eb3))
(br 123
(k 6 10 0x44c8285bceca9cd4a9bfd171055b82fd4dff2b988a9bfd0f91aec4ad3362899b1495c367e11725a5628e770f18a7e8b73691a9112b54cde46aee62cb)
(k 7 9 0x82cac8fc6c46d47312570711a95acc8f94747d6615f4783bcc4589535d3a57a36a3c8c8e88b2be567991748c9709191a8c6b82fa7e0f336591f4ccf313b4cdfeb316e7f93526aff99c1c53c8b274af4ac8d7609fc7c94b5d6ea32764ee7a4ec9f998834ce0e21a9591aec86933988b16293f17a976bb2e36fd))))
(br 139
(br 93
(k 7 10 0x4c4419366b90f27d96eb1e632c4693eb999c1c43caf3dacc9888323e9b35c7bb2dd61d6832e44591acb599bc3ad061e52d3dd7227d0f6584ed4365c3e6241c286778793e26cdecb1fa2870f1bd96d78da943150650d074d90f6596611b4a94341c3daf23)
(k 7 12 0x20c9b6bbac758eb99b2c759361bc89d5c7b59996c709b6b90f27cd72744f9aebd25299bf5962aceb09f75966528f399b2d8eb116648c6bccd9644c47acc52a66cb6388ec4c91a6c5ae9e831362274f41b1c4762643c8352aac528cab31564db5c6b91d2470f246d72b91d35e66cb75b1447dd62ad2318a63bae263ac5e8fd5898a91146998eb89c744ec58bad464c4529cc4ed4aa30de97a1c3d96f7))
(br 153
(br 137
(k 6 10 0x314cb0ab62b4c9d99655b1c2ad8b0718a13b3b32c6f63acc27d962857a2344fa7462af66a27c308be24ca647b1cb332c3f91e2726157b163aeb)
(br 131
(k 7 10 0x314b92cc5e8b3314d794b2c4f9425c84896655ae58a0bd378fe1fd3eb11226bb1596eb0de6593a10530a7aef0752f4aba3a56b932d8ad318a1852a0ff4386157a556627d9609f96ca4f32528741572bb)
(k 7 14 0x55b14bb3bc4198a5db5c27d62525291aebd458d71aebd37b2c779ae47c5c88dc758aef6988d91652b5d7631453d72bb59bfc07b77bcd8e1ec8f8934bae4478975c84592d474f65ccfd3177b15a63fd1f5d8f718e37b148e97a969a64b462c75ef316589d2f446cab9bb14b91724758a8f0bb8e84fac4bb5e84f96449a3d3a274bd4758acb75896a3a5d88b0b24a9bd3ad317265bad6705)))
(br 76
(br 93
(k 7 12 0x5ac1ef237fa56294eb8fa0c7584ac364613b7bcc47bc8dfe3ae3e8387592b0d1d67bc148d9a691bfc7e91b7fa0a75c7c4fa3e48e7b07b5a6c46dfe5291d51e0e75a4648ceba7b5c8287f838f77f9231163f93f47286f787b2c47caf4a91f48dae49d1f82843c7c6b891cf5474aabe0e34dfe21cd327aaf1fe50e46a3d3e1eb3)
(k 7 12 0x75ac4136b175b5c75926041a7d7a86d1d6210d75ac5eecb14a59889a94246621bd2e4bc87aad4acb7b88fa269329489acc12e5f1166f1fca28ca4897b0fa391d09d41c15eecb21e869fad77589309f47226f710f7b889a5e55d1c89bde3a4d1051670f4189748d3e9d0834b9234f82ac14654daf5a6c5))
(br 167
(k 7 12 0x89a0eeb0b332e2613e0ed30eb35c7eacd969304abad664f4bd3f596b12466590f41d0517b1321e2f60e89aac89acc2f61e82b2dd6167051970744c778779dc5f838274e30565a4da6c518a09795b15a63ae2626220dd705058a3cc59dc3c164c575c4d96f70d72cdfe35cb3062b4c2face7691b2e1e4d4ff17a4ac8e0ebb)
(br 123
(k 6 9 0x106af759a6c526291aec295235d94234d37176295a655a0d8b2b0eb13ea15e8af2ad8b130593154a12b43d6262cee62254c52768310f9d8b182965d6cb)
(k 7 13 0xcb1135982cd1d96eb0cb9185eb2e3635c599566bc350f41c17b0f58b2c2be8f1315e5999705758930bd83a2641e0b4769b147f8cb8786b996ff028a55970f9887ea1a9b21ecb919372473d246799966b98a434d74ad1e0e24695bfc2bd2a1a46f65c3d66bb))))))))
(br 134
(br 118
(br 107
(k 5 7 0x4da562be168daec27a8f46c4ed1e79628712556eeb)
(br 119
(br 105
(k 7 10 0x53906710e21ecb333d2b1d23a9da948f8ab49846d0f1d67904276a58f821d664792b1d67848c4c33e768dc754e53031e768db3e3a324c57f8a5a3629e773f14f23489dc89a769c863b3e3a23e972cc49c8d929b)
(k 7 10 0x1fe579360ef1d2549b8d8b31664e536ff064d0d2a4f5664ed371d85b1c1ed8e5b956678b733d420833caac3cb3c558a13dabd8a0f71d0aa45bfc8793d8ea9450abd6625c244eb474e4529234ac743d92a5789559b253703))
(br 89
(k 7 11 0x284c91430308fb4d061c61e1c576a513f142284c94ad3da60b550d24439c49581c7411e52d1c40a2c6798a55136af8192b0e25513b4ae1667a05a7130aa3792b4751e3148b878a157939474bb85bac26d2b5d8c73acbb3258a32441b1ceb049addd64ad8e712a89b1d72b4589b5784fd390b19db269f0b09b64c7c08287a79374daeda6ff)
(br 117
(k 7 13 0x23ca726c4dd8e53a442acbb4194347891538bb0f748d1d1d4d944a681cd22a720c8f14e4751e295073d18e31d1e53caca991d2452b698bb29e867722695831cdd2b8da869b7bd0415463cac2969e31e5653418a1a571d4790f20cbb18e679772b3b8bb15441976a52d633e36a1c7536790ee4d882958cf26e89aaca1a26af1433ba56a71a650d5e67a6e3a24c4d9d43aabd22a1)
(k 7 11 0x4ac42c52cadeeab14a14aab4789babd07030795291d0ff95a449d9fe1e656a54194ebb19e25c8f83da551f2748885a3ca7578510799da0d4a20c7747dfed312b5299e14aab0f695b3e06244c914f23156a511ecf69c4c0f2af8185163889955a62acc715695c0c9594e8fb4d2e31c36aec36b4c7b98e475a60bf4f26e95bfd76795291b2bc288bb2931d3cb1c8e9fed39188ea56d323a95c4d9e9b)))))
(br 83
(br 117
(br 107
(k 5 7 0x42c2dd471b12347cca2f53647c45b3c459263287537abe56f3)
(br 74
(k 6 11 0x1628e8b18788b799a44ac96379295ba44579052865622c7334c93879761a6511261d4a1a566f24da705049c1ebaa18e8379fe8748b14879762bde63ccd251d434ed3d41e3ab3)
(br 63
(k 6 9 0x9f3cc83a473f11d9e859195631b13634a3a44cb1489e68b27634a3a194b74889b2c5e6f710620c8b8797620f4348d138e8651dc82a6ca1aa70748b142848d9e9362ec7320e0eb9)
(br 52
(k 7 10 0x1167507bdae3a2c5224ec8da0f4720f6b0b250d761e33d1f43de647c9dc548ecf49da56f720a23c9fa44cab1c3b2c599464d8f3499063cd1a4f479c1c3a8f741d3c41d2b20e5254529798933ad754224c8328e499d449ca60ab9)
(br 195
(k 7 9 0x2c49b0bf1d16e55162912cc21e1e4ac428df0f2a88334e3a34d22c511e4d8f3599061bc2469e8f891879dd46b910f3cc799547b96f1d2761bd629165848e562466f87cc4102d3829ef1d0817b92b415625852b43a458a2268dd55470f7428f72870537c3c679364a60ef313d51d292e8b77bcad7253)
(k 7 10 0x11d43c57aec5d9e6878f32a94b59d6321f6b8e8994a53b34cfd3cd22cb256878b3ac649d0434d439fdae3a0ee2873f28f2ba99bc23f3ba0a0a8127ea0a0a9348b1446d1327e1d55f07a39075d8bd4a494bdc69a8705878a1c3c9ba6c94c1de6b9))))))
(br 105
(br 92
(k 7 12 0x3de7685a36799dc25dee25de72b12b319062fc1c47ccf40a6c859761d51b0eb072768dbbcf78e91b4ee1e33ca5c1de60ba910de0f4912ea1c489d44ad4b4ee528d19e4ae167b90b33de681c394c94a163dc1d60b0ba791b42e0e2530504092d2ef79591f4a4f74d9a447c4a52e67bcc1e731368f31bd2ef79588fcac43aee0e3cc4bc7c49ca495bdd372f)
(k 6 10 0x27695bdc64bbc979de67bcc629e61933b77abc3490b9893b1372333ddf1309fd2d43839079484a85362d3c2ccac9fc1e167989ecec21e7b1b26dde06f9fcac9b09b4bb15ef1d))
(br 123
(k 7 12 0x23a324a1cbe62bb0a1cbd76014d1a378c72b97aec4fd029b368f34bae4276774aec625de64ac774562627a730eea327f0b0a9abea69a67a2bf313bc4c9f95398cadfe45495bfc4ba7f1d2c65d9138e92f3fe5679cc536cb)
(k 7 12 0x9d8ff95916b33cc8e9150d33d7f93d6bb2c46d7241d5e1474b246910d7244af9184c52b5195c3dfe15f3115f1d2e5e6bb1667984d973235190725240ae448cff3ce8e85cc5761aecb1ae5cacc7fa4685a8e7e42cf348c2448a9a59685bfc959e685b5d1627a26d3d9dae426d9e5185e9729733de6d78d8d720e8d8b99593141e861732f25646bb2162ecd75cacc9186499ed73bd364c4b995bcd5efd))))
(br 90
(br 92
(br 123
(k 6 10 0x23c7781cac51b4c6791d5290b40d13a78cf1b65633c95a94eeab14a8faec679633fd133789733c42c74bb9e87fa4c4b99eab95b2c9892e21cab3cd4a9b)
(k 7 11 0xcb46cf320f0f20ed30cb7ea0629f0769ca435c3fceab38183fd0eb30ee3cd1e9369c2c859967993b8d8cb3ce1e12e1e52b47aac3cd1e43acc478f644e3617c9795a4e061032594a37a1cab25679a3c3b91d83a569369b3c3f87ea068728dae40c81a4c97a06715983fd0e4f9c440d0e40d3e34d034997e0e4b51b34c94bf417d0f4ec75a39419e83cd1e53033b8d340d36bb))
(br 107
(k 6 9 0x2069b16ecb1365999626cb381c2c11ea36589b81ac47988b81851bf5962068728c3f4e28b59b3c45946206839fe5454a87095a0eff38a2d6640c4c50e52bf536bb)
(br 101
(br 77
(k 6 9 0x49ca331c649e71522644e3a79bdc2c8f713279c54821e4698697b9ed4293098c565e264933faec368799927f1e62c9928b3483de2a83995222772f528d3256f71165d9c662b1)
(k 7 10 0x11525250a4cbb093328ee58c9717e560c2d324e4e4c4a3a9b1589bdc4547bc9ccab108b58a2a24e51cbc49aadee33cb1156f747833dde4bc8f7bc9c7bc4c5881de5e8f7bcecca12ecf2c4bb38a941dca11ee2462b2f4984152624cf7979dc52a3d625d84314643d262c51638942690f7454ee83a44feff))
(k 7 9 0x1dd8f0b11569b3c23a648c93ac2c8aa4d8e22a9369a6c38864bbd36284439c5fe1362acf352b1c19d36a149894d6440cde711e64ac7b81c4c388ce44c95cede6a567820a6c81a94206877f9313fd3645503529c576b3))))
(br 76
(br 98
(br 117
(k 7 12 0x1ae4f156f712a3fd0e23a7741c2ad3ce21eec71eecb48835d0e5546c7fa3af728da423cb31667726c4aa6f078e8a5a79e4ae887cc4378b33ba0e439371d0f746d8e911e89b20683106b32acc3b2cab051064d99e245965992b47d132ccbb0f78e92252b2ccf29849b1ccb09a208f746cb29b41cfe20c4760e9311f41a955609365c1daf41)
(br 129
(k 6 9 0x4ac899769111363847c4c7796483559764e4832ecc959a94226411694152b1d4d90725ccf6b84db1cbb488c91e45e5599d9ae7fcb54b4f)
(k 7 10 0x4db5c24dae52aac989fe22d4ab3098a6c3292aa520e52b5dfa32c4193621d672f0ce32e1e9525a1e61ed77faec2ed4a26242d269b136b382848c9365a442459655a95de26c48d36bb12a97acc978fe4a8f2cb7fb1c6793111b11f2b41a9556256a525e4aa869b5d8a52564fb3c23d4aab8984792e9128689a2a9899e9b27695a864ed064a88ea768355a9596f7)))
(br 101
(br 123
(k 7 10 0x771c48a99442d2b9f89598832a4448906698abfc9591e3b85d9b4e2474910618e9238712669328694abac2ac8f0772c922936388318e955da94254fe0da75d6432a4531588979bd76162f30be37aed9e9b)
(k 7 11 0x294d70d748ec29589da46d79e8389367f8abfc7789324649bbd363ccbb529152168aa4c4aaec48ac5fec70f2194950c7328f2a0c7ca08f3154999e35c6b92a35d4a795d941194790b251ed6694c43fd1b32a4562eb))
(br 89
(br 93
(k 7 10 0x2bc57bac4c5494d8fd4554a57cbc2934f4d8a79051d57851d254b032067e82fc0cfd41b5c7f95e6b8da0daff8e8eb4bc7fb5e623fcfd4550325a7eb5d4a711d640d076b8c721dfe3ac2f916ff8e89b35ceb2a245bfe6222d2d528612951d0835d20675d3d5e95)
(k 6 11 0x38b1c26cd729eaf25606294af2168a91da8a1e4121e3a855c3d4a711d69563a4c4ad0b7f8651d4f375ac414b3b42d2b7984dbcc85b5dfa075a7abc44d070e24acac38d3ccea521695b5e06cf))
(k 7 11 0x4db3c46cf6589312961628c7b2ad9e12a6494a3ac2c3254a9323acf4db1c136eb5890b648479314dbac1e6eb4daf59e0a37e8eb296073720614b5333e827113f758ff3aca541c7f8a537d3e0641ceb295fa83095a4ca57e8cf19f4f1271d296065449894afd0be51d4b037fa5576d7))))
(br 69
(br 167
(br 98
(k 7 13 0x12b235d848a5464b5e16fd09b85a26f7091859de2949b44deed31ae6484292b4a92b388bd27c41cac3db24aaaf35eb23bc8f2cd0720e67b5c4f99225cb341d029b8e857c8d1541d221923ccecab2563c8cacf52c0c0ab2bca62ad2b47a0eb21d455a0e6220d4a0f61951e24e0eaf488af33c52a3c578de4ac1daeeb)
(k 6 9 0x4db3c3252614a759929558848e3ad314a4f63b036784c4a57ecbc7fa54388652563a2554b035dacc819d61d6b73244a99293858eb09d9c49559c0d9e12b0b041da616ff087205665299e83c0d76d7))
(br 160
(br 107
(k 6 8 0x5e9c432a44a5071599969323607149c1dd6c51e62963675a06cf0cf8d92b7f85920e679c452a0e67a5606bb)
(k 7 13 0x33c4991d13695a0eff5d91d67acc0f73892ab12eccf4d8cf1fdd633c731769b8e89312ab11138a86575bdc7faed222543f67675b3d4acb25677966918ef3dd4a067cada6f78e826c918a94af78982ac9b8dcdc8786548b2c55a7a4dc4c2b2f733c9329cac4dd2b1970f2452632caba3c1dd6c5))
(br 98
(k 6 10 0x34c32d221e46552bf46989513b25d5e2ad4a83958678cf9da959626ca589bdc48891328ab23a5d2054221ecb41c8e923374ae0aeb)
(k 7 11 0xcf28425616759926787fa0c679fe46d2b83a5576d71d6698eb498d367852536578cf3cd1552cbc40b5d761d6b11ae69b3c41d9e6b95e7faed2a33d42b3075ca5267b92735d9e19e75a6c9112b7b99e29a5ea50f75299e19e9b75a55622446ba94528ff489ae651362dc7741c7b488ff3cccf52a5576cb))))
(br 107
(k 6 10 0x12b1371b0b35892b4999f031fa13641aa3572dd1b81aecb195e33e360b124d9632d8a0ea935cc1c2e59ef3a88af46dfaeb)
(br 92
(k 7 11 0x3fc12ab325c9b8f90747c3da55265d82ec9ba1a9e9594c8d8f395a559ed314724cbb1e6cf2989ba3e9b0af62c1cfeeb09769a3622695b4c3cc7589b3d3614b2f5d897294958932ce9b89b3d960cb50ceea3256a1a6c832a22be86531fdd6f7)
(k 7 11 0x9b7faec83867a6e262ec89a6dfed310634d364ad1f41d13298a1a6d073fbac46d8e33cc569936ef09333cf63fd1d10f6299ea59586299ed34d8ff5d86290f3cd265d94c499770375acc638bb698b194a67cac62a3667a6dee14a2959ef78982458e69b14bb256f7257057f8c533c9b18a911e617695a6d9e136bb24ccf8e94a1eebb2c47bb1522531075089f2f4f30bb9bb3d1d4d93726d07489fdd6cb))))))))
(br 118
(br 98
(br 137
(k 7 10 0x43acca714a48a3c9eabc29452a7c4ed1e3dace7a27c8e992b34dbfc34c45a9c64a3c3c94223c7b64abe7aeb1476993d5781e68ed329e95936ab5284f4f6af75896cf4294f647cac95a8e64a6d662aceb1d67b1d63d89f23da73d1d72b67c0c0649ee7aaf7584f5d6a7698af33c9e91eeb106a555848c8c69a942371d2455eeb13e9591b48b3d36f7)
(k 7 11 0x294eb11b529d6fd16612735d4aab2cc4993659b1e1614a4d966ff6991b3fc419ae35cd3508b31662451ed364c2c5994e29c770a59ea3da62adef0f75c7c35cb37e8952bc4ace6a51fe9312d9eace1627b1b698b31a667a44a4a7a4ad3d968c733c3b87795906ab3ca943d90b2ac7ba792d11e29506799eabe06ef))
(k 6 9 0x1133fc819a66387fb1e5631e1ea519250c8f3fc64c2d8e325671d0c94744ad6eff2bc175929b81a842dc5b9933d7583fd772b0b72ed4b3d7e85bbac75bf542d7))
(br 126
(br 98
(br 131
(br 69
(k 6 9 0xcb15e7527c57aec5d996911265994724e3624c9face160cf4ac2e4651e071d06f24d478e94a28f313a82f8e24ad4c498de24cfecb48bac27e9351dd685a06474912952a2569309367ccd96d7)
(k 7 11 0x1aeab0874a8675caec4394a5cacc25c9f5c9d62adaecb2164d9032bd6627a5cabdd614f5c83ca5c936bccc12f593cbad966f1762cd038e8bb32dae0b94dabcab09994d5ebb14a64acc4bb2dd7171034d96635d5626c71131968a526cd73fe36955d8b32ec4a9cdd69907348c3aa4d5e23aaf5984c6369b0ff8da45962362fc748d93aff236b90913aabd760ea7b2eccb1ccb323657a4dd6a7))
(br 119
(k 6 10 0x6ba644f51d49c4eca74f57915294cf6ba2c24e3a6ba06ab1928e85297257ccc192a52e4af3d9174f81acc236a512b82ae4d799891ae44752ea535e2e13b8d91d8ba944f902679335292b49b5d16cb)
(br 143
(k 7 13 0x17275accbb32c2e4a555875a62835d96641596611ae2955605f8d9ee6b85f4dcc496a95764c44b576ff295662455d0f34f3241ce375575a645d9ee566361338aa62bb09d5dacdfe266cb2ec9899f1b6b859aed7235c8dd5441926a175a9c6489db2cbb5c9ae1766ba047ba443c8cb64a95d717)
(k 6 11 0x65bfc3fe671b0ce5799619d1b4c91b2bd4e2665d2ba999cd4f45c2c32cb4aec4cd2e45a3cff08f4594eaf858a71967fa5c99a963612a5ca5c45a960640c57c6dd72b))))
(br 92
(br 131
(k 7 13 0x2accb196d715e6bc5c6bad46b8d7598a7ac6a114305658914acb32ac5095682b2c415969f0cb33a5a16f292acf2d730847652cb23aab5aa4c35d962d47b2ae06156d78d86bc5d5ecf13e17d05194ce4a48d95f3d8b89321ca39346746c8d94f35cbf2923653cff35cbf3d5aaec26e3624d5e5984f17449c6c2eabdd62cc91a665f0bf1b2bd76a7)
(k 7 12 0x4c60a61276276f775c5c4b8a7cfd3117d26244fe1fd7653d3d67ad40f257c2d266791b5d88187985a4c17ca58daec98b3cc208752aec4f636cf5a8bb8b8bb3ac5993d1672b57c2c75a622ee5620cbb12ea39ec6d4ed7030c159646d6a1ae79c6d4e12d8bb2cf30b32ad6b031369ec6d9eef))
(br 80
(k 7 10 0x474454eb48824d3648ad475a9e621371d039a9e36ff13a27c9153bae0ecb15e7f8a74889d11653ca44ade681c563a29c2ac7f659e71598bbc4a60e24c51a9d2224ca70c926c5483c2e3a32cb309d8ebad0719675875a9e371f1663ae3e2d53383c2eaa1d6b707f24e0ecb9e87587f65c54659162cccb5ac2c75845c55962be1616f3d8da9e62d7)
(br 107
(k 7 9 0x81cf424e8b85cc4116cf52b2c1849d9985999733106262b345d3e163ac45acd4eb714a46e3e25640e8e46e5299a2e0e3fceb33c4ca2e41d16a59e89d9fe67096bfce6a7a641ce36a727a1442f99e7353e163fd0799a2e62bb)
(k 6 9 0x33c4d898b3d4a7588b29dfe474a54c498cf55ebb2aa27aa559845aec538eb99ac6621a4a524517059aedfe3cdd648a9e3ecb15e7f8b133d4a46ca711b2668b65ac48db3e62ef)))))
(br 98
(br 131
(k 7 11 0x4c4ff01969ba3cac24d4f4310b4395e4dd563a1764887b2d17265af44990242c7332cde176812ec7662262994cdfed329a15e2faed3a29c2f9362e5a6912ed7a126d32cc8ba5459cdc4c5a6499314ad4339a9c51da652d3751d5149b2e3aeb)
(k 7 12 0xbb12a65a62a494ed309929eb2488c73dcd398a6c639664c5762453169bfc32cbb7b84ad2e4daf5a6b91666593308b5799f2b12203ddae3a8b579734f8194d2931d2067fa3e9884ee3a9122e53ae686772660cf459034ccf71d488a7206299ecab5789328e99c744b9265d5c87b32dff4f19e19f1d488a757824ceacf5ccada6ef))
(k 7 14 0x534cf1a4a1096a56573107b8b169a56629b06126e6267ae4095a166f67c74ff163316982bd77497588fa62ff176589662ecb198bad960735389317aa70b7aaa7596eb5082bd4ebb3ac5a82452a329bcb5679765388d1671d3a8bd98b4d7307133798af858a718ecf2c5a619f030cb8e91d9889332d0b3796ac7509030de257332d63e26d3b1d45d2768d538612cf2923a476aa7567b4d72ef))))))
(br 100
(br 122
(br 152
(br 123
(br 125
(k 5 10 0xbb27ecb31c2b5062ba6d5d853ceb419bc3acdea323ca765c5c3aa7a2eccb162a331ebb0d)
(k 7 12 0x10b0af85a1a2ec86a1ed395a2c69976990835dc5c86862b4e1e43c43d8b5d4c89f9bc8f28695c3e661bc4894f3acdea308362a5c1b4eb4cd8a8f8bb2c0da48c350f0da43522879471b05f87c8d760e71b0a22f8d24ac51cecda4eebb0d26a4d65628e7699c3c3694699c5d96574488db2b09aa3f3b2f93b25f2b36c3da615b96cfd0d45caea2f1b23a244a38686f95ce616a7))
(br 117
(k 6 10 0x1624fe7abb0b37da6662976132bb4a963070bb31532196bb8bc3c4d96631e362cd16698b317717519630b)
(k 7 12 0x1371727a58bec59926266b35882649a5196221c8b4aacc22d620b34cea28b4ab2c135667988b0daa2a7b1b1e72d23e21d67514a93f24546a75dc3c659164c887acc7fa1e4ca557641c93c34ad9df0f62828e7b1b094a7a878da67070be39a362cc6d51c2c1b6ca26a6311b3ba8a7a2766d518c511b3d43c3d4ed3)))
(br 148
(br 126
(k 7 12 0x12e57b14759f6871f665bdc538cb2364ba9d4625c75b2dee9109318efb29e3629d463ec8bbadeea1045d2eb32bcf222e8f3ec7591b22d96c52cd0a1d683116cb0a2a9b232474354d5e7da6c4592e22ddeb30af8392e59a9ceab1)
(k 7 12 0xfb0b385913968951c50b41c77c4c839431b5389510f0718a53c4e6618a3bd1b508ef96c4ddad30ad1970d15b0b9f853c2cd332d2e44cfb91bdc28545899139991d7d83144a996f78ed462e1551b0e22bcb397c1c8dc4ddaeb))
(br 80
(k 6 9 0xfb0d33ad0689c2c7590d44da6c521e8991b86842e7ea37ea9c46d0b41a2621a89b4d1634d4e7d9d6f7)
(br 72
(k 6 9 0x17653a8c8ea1a4742ecfb7ec8d4ef7030bdd963f47d92e36bdc7bbb54e410d3868a78790d3ae260a742dda12eed29e1ad31f67691b4350648d4ebb22618e3a43dfa86b2deec5)
(k 7 11 0x1ee75c74759461d68f7bc2c6b8c54cced59843acdde4cd9653c3c2cdda42c87a2686b1486851ace2614643ace1ea718a9fa4642d0f59bb5a63ec598b351c2c2cc8fa173f51a9c2cd0ec57e8d33ed233143ee46a710d21a62c3d1d9fb2dee3dc598a343d5aed226c51467bbf5d681)))))
(br 134
(br 152
(br 123
(k 7 11 0xda3da9c958ad89a2c45895a45063fcaf0a99b656a19e69153aec9591320cbb8b92b44d1644d5b4ac6d2454ed318e5689ca2a9153bec4c8958ee7328d4e5a92d07993cea4a94145d8a7706d0dac55388f8b96b2b4889525a5a9c44bd06498b54b89922cb547cac315222c54616262d7451c5e1e126b15a9dd4acb)
(k 7 10 0x28e76cb1360e32f598af1372f53822d372f65bcc3894e4fcff5987f4dbec15ef31465d9623fbee2ac7166116b1658cb778b32c5e61e6a72562652d22caf79acc458de4b48b4adfecb5dc3c7789b22e4596acb2cd622c49516ab35d879a2a8b849b2cbb879bc77a2d8a46d1510e58c3c9493b10e5ac6d0f9ebbd4ed3))
(br 160
(br 107
(k 6 8 0xb3162cb0a33cc938a8915391b32cf362bf4a5a2621ca310e518ad89a4e2a4b45985914a714dc556303)
(br 127
(k 7 13 0xed29c91a56bb598b13149ea56bb65c3c48cb376c0c65851b2d4e256b35d8cb2ed8afd03f2dc818fe9f0fe631da2eca72a9ec5d94e819d8cb2ed1328d3218e818c569cbd0e32c69b154a2ecfb0655db2d23151a64ad1d4543d9738aa442eca34ca9596f7)
(k 7 12 0x21dfa7b84386d589eea77991569b1429ced69a06ef1fa455da3f54e1032f21d76b30456b68faccada3ecb588cb5d8bb2c5ee34c56d9621d76fd025a0d9669bdd8aa513d6288776869bbe1e2eced818d33ec4ec9552b2def1d2067b859821eb6b377c3c2bd6658c0c3154af79c86395b29da6ef40cf7968f32cc2ce069b097c0d668718aa518a65a462b13)))
(br 148
(k 7 11 0x40cf713645ca7579af2d0a7578876bbf48a8c70f6d38e9031f6c71dad34d8c53dc859ef1721e7e9eea71a6ed57a840b332dfa818ef69c9d36314a75782dd0728df7036bac43ccd32c58a3de3a12abb34c3dcc750bec21c952c5a6ef0fd3de2e3ddf6cb938c522b473be2610e51bf44fd1527f077dc0dae91)
(k 7 12 0xcb35c769eead15e6bb147ba0669a5c8594e2bd7643dda43c7eabc8762acc7ba2a0fb46d06bb07b76b4d130bb29ccb3ba9e3ec2957657a0ca723a23e4ecbb0bdd8a910ff1ff151f6879a624c8323deea5659036b881a6c40df6a5598d715e6bc54819a69710389acc3de2e32cb37da958ab10b344e1634d4e25d8a3ee2a122d30ff53a2ecb3edeea1))))
(br 126
(br 98
(br 160
(k 6 10 0x578af8dbac21cf7a4a361769126c59a943dd761bc9fcbd66eb14a75b5e2efb08babdd621e8ea1c43c5d760e253abcff3ad1d59845d2ea51d6b165c1c0f6af7990f4756635ca52c596ef)
(k 7 11 0x35ceb1de27eeb8f904598cb7595e6b8598d775c5d0e7bd845d9f61071722ecb1066594efb7ba4435d3635c99beceb43845dd6cb7ba84758eb65859c9ceb7d9deb10eb3bd0e26c3adae8750875b5cbb488cb11622d1765bac77abd6329))
(k 6 9 0x9b23a2bd4eb31de1d68eacdf647c768ce45d24879d73d6ba1c4fd1b6b8eb0d78a96675d25f6a30a488363badf6f7))
(k 7 11 0xd71f6779af291d67b9033de761d6b3438fb41e2a0b38ea26ef1132cdd7070f746c45a7eb375bee52a11de1ef612cc1ee81b0badf641c7d8eb83cec87859c1dd63ee0687a0810e9dc75d7078a819e071302ce3aef14524d671381a6c89a0eaf35e52ad05d966eb7d8b334c0e68783a26eb2267d8bb75bde82122bb2cd1305f2542ec154e2b397d45d7071d6599de3acaf838af89c0e52c5))))
(br 148
(br 88
(br 122
(br 126
(k 7 11 0x7daec314f35392b4fdf70b0cb27e43a9c9b2565397c32c9e95945f71b2563ed432cd760ef23d362fb2cbb91c5c3ed6e3ed2322f078d92e04daedf707a3cb431c45a2eaf628ef59883ccc79907a3bec26c5f91c5d9679)
(k 7 9 0xcb45c4b50665bec32c4bbee1a42d133ecc70a37daeccb96bdc2dd4e8b891b2c8b4cd174e845d16cb10b45dae8326c22ce282a9d7a4ccfb45c35e161af0b8baf45392728e2e1bc650caa1a0e617dc36a2eb))
(br 134
(br 107
(k 7 13 0x912d4a343c41c449063f8891c53147becca1c4895a8489479c83ccfe419949196e75aed044490eb59f88b99467a0f415791511e4dad48b9f65a8fb629a4f2eb0bb2dd221079fd048396e519e441d2251cb5f628cbb07f9fa6d6b03)
(br 117
(br 101
(k 7 10 0x8310a3ca4c67a2c3787dabb3f32a443ca0a6910a28efbac869916711d66221e9320c8f0ea41a1e8b3481bc839f9a66548d6ca0aba3c891a6cea1373f22d051e58a1fb4113f83bece227e7ba9c20cd251d22fb329fc43cd33deba5760a95)
(k 6 9 0x8b116b722e1f7473c9074ad0f0cf79c8c3c907122a75791747a08839e75114f0f0fba88f3aed1e0ac52723a88f41e1e23ca77988f1d4f3638aca626f5d853c3d6eb3))
(k 7 12 0x12337a7e3ccfb29723458cb5abf42d596f71de45c328b1c55233bbed962475d16665a0691a6517176fb22a91ad53727062bccef8787dace06272ef69826e2a67b2def13136538d31bc26d07859e681a2c4550f69a9d8aaf)))
(k 7 11 0x65a54899d634ceb29cfb1d75d36b141a675af6623ecef1d6cb4a834c5391b7dbaeba6d1034d8c734e26106d357843ea66f75af58b470245f6eb2bd2ab71f67795e0b58fb2c4abedd63ac4594e46d2afb05aa7e504b58dc1d361d46f2375b1fc83a0a9575b2c6586722d1b4d95eef988cb08b46e629b126559033cd234588b26c34a2eab83abc1e5051163ad1d2b196917d8488eb4783bad8afd)))
(br 118
(br 123
(k 7 11 0x8326ea2137516793f256cf8191f50ca123e95d049b89f26e861cc5b91e9320e575175c342455691847aac9b6785b8513a895cdd435d75c4c86855c5ca89570d9fa4613e1233955c5c2eea2504368ea46a46730d758257038ea265461a93067299174ad1eab05317c714990ebb22e1b4eb95a6d9efb)
(br 129
(br 137
(k 6 8 0x27cb314248b3c19e67508b316647b3ec607f2ad42cf8d8839ed412455f451de12aef15f8399e9f08f2cec30fa090733d232d)
(br 119
(k 6 9 0x79254af2821e6a221d2250b3c434f250a6ca591d4a88dcfc28491acc1d0eab0a18e90f28250c752a28250c749993d9da970f43acc1d566a3)
(k 7 11 0x1430f29b2cc28e83390eb9b9662548728d3633ceb95d442ec9facd0e23c7f4a8a121c44a7c8f5190d3acbb282b3978790972ec679595a59a548da1d9efb0eb49893598935d93625a26d433d3c836c742bcb350bf4a09232d4a9612854125a97d449fa1e5995e679773b514436a22352250d650f07)))
(k 7 11 0x24626ab25689accaaa1a24c2bc79aea5a95a083ca5a933889326687083aea5a9528d22bb2a246e2625493a7ea345d1b0aa8dc4df62564ae86b1d144348d95f5d50a5425693256b387cbcae8a1a28792be1e1af2b8dc4e0eeb0a59079fbed6a17641cb6c6df6871f69528d2209795acc35e7e4fe0efb1ae27f3d83bac8fa0e95875c1c4add6d79ec6d42fd)))
(br 126
(br 80
(k 7 14 0x41c6bc5cb516e9fbec659f691830bed6ef719627cab48df61d6af2c69fb2cdec511b77a0e7a875acc46d3f83b2cde23a6bc0c35d1f4b9674b20e32cd74b94b40d27599d61ae9741cb33af0e79033accd7a58b382cfc195d620ecb3890e7ac6c4b895c35d6f77d879047bacf27bb2d6a9308725d6642cfb5186ba8dd63ac779ae7aa8e362cd5e12b5bbadeea7)
(br 152
(k 7 12 0x878f730865a166f83c1451887126f7388a33dcca176873dd1a27f073be0aa7093828871272f8d9ee4cc829e686843bce16a388728e6b3f10d4fa8e91bde764144992a51c6c20e56f75bbec999464357632e1e16d7dc14859351265f7da1ca31970f9f86ba1ca38d887a4c85a56fb17687a8e256bb32cde49c35eeb5)
(br 72
(br 90
(k 5 6 0x2921276d7dc1441d763ed268712624d237da1af7)
(k 7 13 0x8dbd451996ef12a97862bacbb82c1c12ea34ccaf1eb1bb38a3176f791c5c519ee236a320ebb968f7469073be0aa704bcb51b438ab24e5e33cbb12b8da4e0a33c9fa4d237b85da6681b3c415475da070748c48d2e81a0a51cfc6294e21c43c1d235dc6c32d9e91bdece11b0d21a4b067a5d0e51cd4829ef4748e760a377a0629ea391a0f2d14f1b10d75bdd6efb))
(k 5 7 0x13b1ae77c3c9d8ef87d2c53a2e5a92d4fd4b7d8fb24dde870b54ba8e7a89751df6f7))))
(br 122
(k 7 11 0x1510a385a0e316262de0a912845d92d4143be5b0743526610873090544d2228c87544a18da9c2264161aa73ed223ed1721a898bd51a9d424cc5ec2cfb45c8b89528df70da8bac2bc8f32e16898eb12b50c2d13142a89d70d5390d048cb61632ca386cfd2317a28430d461aeb7da2ef7)
(br 130
(br 91
(k 6 9 0x1074c4859d63ac989d6cb7b9bc4b9667590d2b54f4ad313adeefb1f62cd0710b48a1f0d698d30b3aec1cfb1a634c7f9cc35d6a7)
(br 163
(k 7 11 0x1074c4988eb839de196f708dc1cea41c65bbe1ed317a41d3986bae826f1333ce0e8683ac7d1b1df0f698af34d1b11a5ec4c9ca7f0d75a9c878eb34d03898bb13f9ebac47cb33a93187b4e0e32c41e7eeb08ece52da0c0c958ab4d875d0596f786ad45d966176559fc972859e19ebd0a19cc35d62ad3f4c486bac24c9b50b3deefb)
(br 73
(br 80
(k 6 8 0x197071970d16a7dc0c23afb67bdcaea72838a73ed1a0f3679673f0af94cea3ed1a29cfb2ece61aeb)
(k 7 10 0x1033ac47da6ad1a687cb42b59e758ef41ceb9e889c0ca7a270f0af57d073abae1a6110d759ee11a56d161f3110d7b8fb818819a68921b070b52b6a73ee1aeb3a8ef2168d9d7070a72d5a6818a74ad0775c34435d62625d33deefb2f91311b698b55d9d65155d95c1c4ada6ef107758eb538875ac361e91))
(k 6 9 0x3bc37c1c21da675a9c25c53bae1ab519e33dee75bec759ef311968685a9f6cf8187db140f70d5a90d46df6cf11a5ea1aa7758a732c7589b67bedeea1))))
(br 123
(br 91
(k 5 7 0x44b4ccb256eb09320e9e989d6fb036cada67d94f4fe164e50f4add6a7)
(k 7 12 0x4c421c8d2ae9f510ebaea849892ba884db4c8fa8697aeccb37ad428651d45125692e234a12d66215739759512859efb2565d9961fdd642ceb5383ad041dd57511562eccb2f92e75a4432d9ea15a85aaec2d662891969716acf3adf6931e65d9d612acf3ad96136bb22644cf34daac469261c4cf55b2d6a1fc8f4bcbb32c1fe824e5420e343a8b3df747))
(k 7 10 0x244a32d69f5150527126538a7aed1715e2eda6a7107ae88769859a0e8714e59a8ea2b579c3c5a94724e824a8891bc4dad487a9d4614757a843c95f0f89a0e03f8b337c1d2a51cfc5084996e37cdd46136a189ce5f6eb14633d4233c51c8c3c9d689a4e820939fce456a0f2d1074ad3f4993967a849f9434bc97c1e5b410bb33c478fe67c1d2a12b41eb2cf20e93438bb51d45f703)))))))
(br 126
(br 125
(k 7 10 0x51c7c3893f4acc32d27e4cd9e256615d99c4bcf38f895a1d7667c6c05fa98a517e5e872dc23d1f30aae56f721a8e85da1c9f8ce958f83ceb33f27e950832467ea38585d9de95c749592b54e5a564798ce51d567f1f8283ce5f1f0a34be3eb78d91f1230d20a20d6e23d1f55cadee89)
(br 83
(k 7 11 0x31cad762570d79abc4991f79c6c25ab33ce1e256f320f0b5787fcacaf5d84f49ed668699aec44bce368713f10f599d643d7657cae0e77c1442e5a4f63604ce76812dd129ec6dae3cc9ec6ddea30879265bc6c40a76a6cac95bce1af7)
(br 90
(k 7 11 0x32d0b0839c50ebb0bb43b3c658cb35e164148767842e0e95a1d7661166678d785852d0b95a66d75d8cb2ee0a2ec8fb5d46891ae10565c3d2643cd78588db5c5599659c3d9e46c16687838876bcac43c35773d136958205272b27a95c3596f7)
(k 7 10 0x33cbb1665da1ca33dc24ccf839ae77cf482a0e10f82b2c4161eb37791b1665da1dae89216878b342c95aed0e7b833acc4485d95b2cbb1970701136333c3d96ef82b14659ae838449467bb2c8790e82c1c1473b8f88728e36d79f88942c55966c50cebb10b558ff42d6641c7fb5d7687107559760958f99d97050b724cab65bde5628c87acc499464ad0f12a4499e0acb19651c6dde61))))
(br 130
(br 123
(k 7 11 0x3cc9996a8bb2c958d33acbb32ca1a6c5da16759966f8b895b4cad8fe45d470b22eeb2162570f69cb54e26ceb42ccb27a448eb2b1435d875658611568969cb56b0d23a055215130d1123aa2f1d9c92b22e568ab16e8395984999d4a99464aeaea1a265afb)
(br 117
(k 6 9 0x99869cf4bb42e8a7dc5c9e85145d95a9c2046f9cc5d5e14f2b45da71313d0a742d46759f90b33c67b4c16ed395a9c67bec9ec5e730d)
(br 105
(k 7 13 0x77ccc26d9e62977170ad448ef67976b505d92653a045d94e679842b94e8b8ef99a2437b16722d477a56a745e8b0f06f5d94e095ccd0f3796acf06f8b96abb15a95a1ea79e90712b83c7c328ba41d5aa71065399683aec8792221d2acf3091f12b2b626a70cfb5c5c5d8ad8d55ab51de157078f85bab62733107998a7428b529e3e14c85a5441a675b37c3d120df0f122878cc1be666506f30a558b2d)
(k 6 8 0x514af02ceb72b8689fcce0f2d19e196cf338bb27b0b9f885aac28cea1546744acc4992b44b2c1272b83aee5ab5))))
(br 123
(br 90
(k 7 11 0x5390e4daeccb0ff204564de40d0d766309b65887a95571307d97e5e1d59632cfb1a47f0d31d4bd9e1dc8f24556930a726d761fc851d48165a8c44893569175d85dd0c3bb2d1387865937514f63a24c43a5e6f2049787755d6656d3)
(br 125
(k 7 10 0x1470eb392a31d176a392d4886f20475a34519c8518ea24978cf8ea7e4e51d14337aee2e2831b22ea39d7434fa6c4d86f5191d4989f26c2890e6f0df1741ab44bcb72ad0608797aeca793e1851eab36897aec1b4a64191eab489d72b)
(br 83
(k 7 11 0x11312651c2c1026d9592625d36f325e22e6f4d845e9e910dea3858a7a7eada444ecf34096e6d06db4cbe5609649cae1ed312da08a210f4bcde4bcba872a28dac91b2371d12251c2c51a1f3b2b71708da2e6f36a1ef31a6a1cbd0228dfebb141a69399d9e6504f38994d0e73b0de49bce562ba2b6f3bea062eeb)
(k 7 14 0x23c5d9a61d6d32ad1e34cbb2ad072b14675957132568d92b96a6c18cf34b53646d0f4b4ee568ff4bccf55c9143ceb95b2c20e5628cab8988f28d964d85d95675cad130f31a65da1743b494675a6c4b94685b2c65a2679e3ca61568f20c23e56cb26d4a3aca334c5f4a541aec5287a508a1bea8296a6c4b90f3ad1e51851a94814db2cdf17))))
(k 7 10 0x28ccf08728d4e236a35a91728e564a3a8a9de6bb0f31270f62976678cf8b8a8a7b1d43c1b4cf439465461ef3538659570f3fcbb42c8eb3d6ad3139539f645ca73ecb5278cf42c37d4415a95c6d9efb4a89f8fb45c8b9f6512d6a2bb14e5ac2d46eb))))))))))
(br 116
(br 105
(br 90
(br 137
(br 134
(br 138
(k 7 11 0x14e3253648cfa48c95d353b52c849593b87895d3539524ea1f4af2dd5a2529d9fced4fa844ad4f52c57a1e6489b4fceeb22574d52ec2326929cac40fb495667626c9d956184a12250f592be559f66b01)
(k 7 12 0x5693648bdc5690343d4248bb48784dbb606504917b94118c87aaced22c55b1c439366dada247689b968538a329c9b358ff011de53522ed90c8c87a42859217b90f27c911236913e5061e95c85daa52160873090f44d644689ca6b27ad847a1c750f66b8195446a5623c6b4dae60210144d745765e6b256277010d2a194c3c21c8d26cd243d2b52c85dab3))
(br 144
(br 118
(k 6 9 0x13e578654884f9c49152a3c4593e4889f52a84458a54f8eea71154f931808bf8d315296069b1361ec5793e3b8a5468a547d1e064ae16b3)
(k 7 10 0x1f4a52849b41c94a2aa714e59c2c0fa9f3083aa7e4e13e9b2960627c6594ec90654593ea52560eb474fa6c95a1e5754d137474f9f62af726259845d2e0e8a837a648d13b8a83fcd49aa2e0e7daec0440e9a32c40d4a8f2ce561df23454b33b8b345481a2af7405361473da3c808ee9b3bc3f90153a6623e168b0de1bc7b5790f52ace0e9d))
(br 154
(k 7 9 0xb30b38ac1c569151153e8a3a7cda9b5889f24458c55db030fe15a48a6e0626c8aab58e24495a843ba9cad22a5386d22a7d58a6d3ef726227d5b2ce4e08f44acc5b89b4387f55c1e0624443957070f2b3a29232ce7221c226da8d2761e536ad18e0c258d7c58aac5894e874f9f62b01)
(br 164
(k 7 10 0x273052562b493a6d2b4f9312bb1163bdc31c4eace4f01147809ee2c46489ba3bdca3a47016387128427c6f2be8e91c05661630577c5444566589ee142b3445da0d676ace02236b111b51ced2b67694a862b03)
(br 174
(k 7 11 0x22282a750b3b4579593b61f0111580931162a57ba7c829da3b6024043b66252a7def171661114489f2b4c33114210f9da1cc3157b836cc4b345602c70b14560aef10788962445ee294b31222451228457985672976856cbc4fced2908da7d36b18a9390448c2ed59a0f294560303)
(k 6 10 0x10515e405663dd3f1522aed45c809da1dab18ac0c7b9458091542ced0ad2768b01598a2c044dbdd3e3dc98cb62e2628f9630510551e6315778ed125b4ac4a2c4415a35a0f29a2c06066d))))))
(br 92
(br 89
(k 7 12 0x12748446c3c871bc51d4f41e428f20e41d9241482cec4350aab42e1ea71364c84851e7513b3a8a128ca78782ea6a871d64e85242999e88724e858690f27b210479de5751d372721e26e4e6b276a746c049e9218384a65e83a1d364141b61e41d0390a1d32bb)
(k 7 10 0x1014d8f73f24232c9b93c8c3252143d4e24d770703faec4795e41cff014d89b1372303f95649d160229e9329e9b5dc1cef0310d529051362967b0d15a64a1e8d83ed754b90a6707538559f449cb290a3424e6a11a484ea9b24e9386c8c98a8a2ad45093265564dcf64307146538871d491c0d214d9b602ef))
(br 87
(br 89
(k 6 11 0x1427b21ca28da49d5a9910742e422430342d073889b4ee02242990e2a547856c0c87c1ca2c04f69d2768589da36022169da3592a704ccc60207b80cee1e10a6b2427b10e3dcee064c453c8616ed)
(br 119
(k 7 11 0x4852780a6c4ac87a9c1b64e9b80cc4818ed86a9488a422430198c1c46cfa1f5362b44f9269b3c895a3c92a569b3891b4ad422026b1112953a49cac35a84ad13a588f349a6e4e43ca5c1c4ccaca720e1632b80a6e6315)
(k 6 9 0x2231583835c542ca230b9593b4ad0780a3c4862a7683f926f358892d1458cee029b10380a2a0f31549880cc449c378cf2b3ec55629f22a40426527159587692b8ac0c4ae6281c0536c7)))
(br 82
(br 147
(k 6 11 0x769629b2561db0312b2fbdd361e695a22f725647c35968b1034ad3a20686a2264903434e2bb2224960686ac5369f09ec8576b3093908ed81915136b113e48bb61aef)
(k 7 12 0x90d3cde47a1eb319632c9b9088ba6d3ef70a790890a9c26e57157784f577210494694e21d771559c1c42c4dac6060719ea9c7bb2cef14e43c8f59c2c3b51e13d43aed663b537039089593ef3079a6e4223e5623e9b4fbdc27c4fcad3613a5dc8567038a80bef74d82f91ef76588abccf753a2c24a648e2bb2c53646cf753a7c485762eddab32425895143d218f829e430f76bbe1b3b))
(br 77
(br 152
(k 7 10 0x8ba7ca5b1c4f92f0ed38b1c38a7e5715058cae2a2c493a2aef31e3e29d1f4562f050ef15a76b1e3e1ae2e26b1f1118fb1d177b84cbbc7798f1f07131e3e2347d1124ccf5df2b26a648cb95c5e2a0d7171f44f51a769c476a449189dc7dda9990c04404bb909012ed662c42ac99a5c04589322c49395c55df07)
(br 128
(br 89
(k 6 10 0x56cbb13244a8ead9766f06d4344167a56a1a7524688a76b68f145a38855da7c19e8e0df5b4493a11a890c9b6a8a752b89921cd6ef)
(k 7 13 0x40c4d63ec713b9ea6aef11f6393e1254163ec74e886b1d120b1226baaac454728e9adb486d644e976274e24c87d58d14db3f2428198e0eb4f8682f8daed1774f21b5b4f9350ed8bcf48ba770d77c8c26b1f56d3e22523639234d5de17658a7c43932c70daefac8b11de2c53e533e826a513e8755695d2b4da9f31c2c4a21c43ccfab136bbe8b15))
(k 7 11 0x3ce424fc6f23e568891f26a95c553ef711e2ed2b4fc95c54ee1ecad4f8894549c99248ac4919352728948bb5df0d22290a9e1113a9e4a14782ce7a76c850d3893d29ef7091c869eed0a11da91868ed88d6cbe0ee222892c4da4fbde4a19244bb5df0311595a7a31e3e47dde2443be2ab12c8712868f8bb92c444f8a8a4b4777ac4da11248aec36ac61b05)))
(k 6 9 0x7b5b9013b53e1058f97c4992b5bc055a7715a22d12ef1da809de1ee9f2f886a2cc7448adc34adc0c52d5b8fa7c13580d6e3ec73da3c22f014351613a8684ca3ddb016388f24c26aed80a25decb))))))
(br 138
(br 87
(br 89
(br 76
(k 6 9 0x13749430cc492a27210e240c1435856cecc24e88107b4ec85770303d902ad43c40cad9e14b2124287a0577071318ba3a1cc813267701)
(k 7 10 0x29c810de53a148392b4ee02610694ee0279202838617690753b2413b80c5cf219e793b476a2e9d99e6140ab48b94e45ca73885da1d1710f83b3d023250a21cbb33cf2a50de929112962e41d011ec9f20e6f29ce210f83b3c878bb53c148089b41d2b8ec5c76a033b40a748b93a257170a29ee67076793b42d4e0f641935438839da3a61215daa1))
(br 99
(k 7 12 0x28e8ca84ad9dc0c184854f95a5151d15af34e90123af350cac4e8359849d04d4fb4f358ab95c054206b30a04a10829ad029d2655b130f69d8a5a76612662631443a663ea746487d4ea4c1b5269995a3c768879ed2b4c88d0fa9d62876a74995689d087a7880cd50daca3a6123a9950bbc20317509323b50164880a64da09cc15027d3b53a9b)
(k 7 11 0x44c24cd74f132ad03dd3d8a8f1624c9212d2b162a6c2b4da21e90ced4e44c53cedda1366d2ec5da649ba26ed81850cdc62c1c4760e33e9e9b051c2c6b1e69ba79334860ea78ba046789dc0d132761626d2868a8bcad061767918a1053eda5626d4da7c1acda1ae1e53c829e76743e6613a1e54af32c64a266971029d29ea527e2e16240c3d4b46d4eef)))
(br 82
(br 89
(k 7 11 0x53c8710e2148d21e7e5f05d946872669e6f0da8f24a95c3cef14221d629083b576812841b50e4953e3b48b87ac45d93b219dc0c43d1a314bb3690f1766793b2110f9ea2252d9e798e885a2ca71164854e8d13a242993cb3e2707)
(br 119
(k 5 6 0x6d41cf321e27c9d22de6cb09722d624e80b31d90aacf2c5)
(k 7 13 0x23c9b44c09d46a9c4bc0d8a29d3b5b8a714f1fd37035da045d841caca712b58b2c5082b5926d58c3432cca196bb4dc85ee4348786d86a9c58cac10d4665e87c857643562cb7991708d408f25b89fa6ca75dc860e2dc8f1769b1925bc4e068b15a15a6296f3b4ad06478c52ed3618a8f2dd4e29c409624eb144654ebb17658b2de61174966e8326c1ec8b5b89d62c4e069f)))
(br 77
(br 78
(k 6 10 0x404324cfb495b1710532d62ef08180b1c45e02b3058b2606495de1bced5987d63c4c5d829d8a818b9de20282a04ab63837903173b5671d)
(k 7 11 0x2ec7790280acc3ea3a20e47602cf59a8441c8bc0566c9132265564056653b142222049f22e02c9569212b57622e2b5330105b2b5331310233e0e0e6314adaea469919f1780c75667920226282a029f2cd035d840a02b329d8a19f174442ecc780a648b8bb33d66815683cd9e7120a7997c4fb2c45ed301146416d2ef28a40ccb33cfe2ccef519352cc82bbd03b4c4c4168a2cc95a2e9f20aefb4cc5626d))
(br 137
(br 62
(br 91
(k 6 7 0x103102c709f989b422d3e79146116659b53eb1206112659e53e1ef352435d63a847ba420fe77818f740c2fc158e9d)
(k 7 11 0x9d91267d64359de3bd1c7b8cf29e6180cd5420cf9ba0433e764fa644d486a6b4d50902611054088150a755ac70814589d22d3e1649aa2c80a429f202c7559072429f13183bbd4ec507f779163bd4e4e4ef5190d4ad1b26aab0fe20a8b3695d1163fcd50ac513a36a0acb4f8a140c4f9464e5234d54251d3565bdc91c045193e27cde40c158eb1))
(k 7 11 0x3249aa7c43e0eef08b185423bc9f31d8aab1075388d27c83a9d8a1b50f25ea7c750123a8111d80b243690aed4c840d844594f35202c719e53a145150aed50acc62a1a0ef53d66a31169f26a869de64a9cda31ccb4e881b25dab1))
(k 6 10 0x77976a721642d169d90787883a032b42cde649dab31761173bd0762a0445e0283b254e9d1969b8a7926f73b6564adde838a343ccf2570141d66a1)))))
(br 144
(br 78
(br 122
(br 131
(k 6 8 0x43ca5a4452ce2ab1418f91652d4eb71329994b53822e568ed2c22e1e4ad075d67acc9fa1e6796647467c8c53ca424cab1eccf38d052abb)
(k 7 10 0x45a945b8cb29c8b5dcfc5b9772317653b3c2f94e9488129d9eb319e628955b94e2959619e9529c528f313e9991b2d76264ed14f9da9c49c22d2a265075d95b3c20c794caed670f1295b8f73146598a9f528a731d9e264a3ca4af8831ed5f332baa5bb4769114cc50bb6ba48d3b2233321eed40855d0c8f13252dda20cde7ba3b3d6713))
(br 137
(k 7 11 0x10364abc8c893bb4a3a16809f4eeb7136534f75bc8c136c513eb77b8c581a94cf15e26e02404ed13276d1e06b32060cf40a550306f4a9de52d16a71472c92a45aad8a294af43c43eba47696cf5984a9bc999f455a9c29c8f48a2d6f07)
(br 142
(k 7 11 0x29d773d1969ba56f71661dcb395c2c5d8cb3bc4fd4f5d9dc9b3d8bb14f5da6e462bc52c64d0e2e3b65629ebb91a6d2e22e9b59c04778a19562054e5f1570f216a59568b62885a54a75b8cf2bc9b5989f90f3ba9cb325e33e9629de61e73f4bccf4da2d7707)
(k 7 11 0x40459c2c4ac9ba68ed1769959c0c6299e504fa07b20576b34c8a5acc59aed4f0712b2ce161367b10276ace021da64bbc408bb4c83da6ddab3818cb3ccef11959c2c47899598bb4dc0d4b3b0ee27c929da772959609e9da5f48e9f034d89523c8592380b2c8193e65a956e4ac80a069b0a16483dced176283db2536ef5783d8de2ed33034041df1780a6c1769981a956727))))
(br 72
(br 118
(k 7 11 0x42c9690b649cc3d51a64ce485a5c4daac8589b81893a069b6390f44ca5a76899134dc0489c2c4b8204d74f52c0d8aaf19642d4e27c9f9dc65a5d4212a7f2164edeaa752adc628a54190d24ea7c05034d90d43c298ef0b538f54043d5274ed4b0d42d96bb)
(br 98
(k 7 10 0x7ba0f1709996c0c0fb0f3dc3ea3b0129b034faec83907a6a3aa520e3bd251de83c5c42d17a6c0cda41c5315d9ca068326d1a1ec9710b98d74326074d41cfaaf028a9a6d4741fc53aea36020a2649b48d2272d2465292f1d7b848e9e8fc3c4e55d4fc4dea1cc42e9ec90a264d347d0de1bc4cc8c7a8fcb45752a45c7442e9e3bc8ba588baea360ea7)
(br 93
(k 6 9 0x41c1d5eb90f54053e52b2c1b50720f034ca6c988ee47e168690b4b51d0a5a7c35ee8088fc3d0d7a89512a631927722e0ea7)
(br 92
(k 7 10 0x12920615f4b0ee49a5e0f0b065a8c4ca2e9b40cda26447e2f2921a614bbdc77a2e4cc51937174091d1b48d4cc044fcda42e0e4b87bcfc1e8c32325c47cea4d90d85c1c46c050214f86d2c4a61a47d2380a6c45d2380a5c23b298d9370777a9c2570b41d2513683c5d2a099ae8998ec042653653c1ddecf)
(k 6 9 0x44cf550936cf10b12977a9d923d50167abc65823a754ac1e1620ca7a3c498c2cb7b94f4ac65a7c65b1c3d9dd0780939404f52ba2ac8ba5c1d4eb7)))))
(br 54
(br 92
(br 83
(k 6 9 0x83a1680a6480a6c234998394f3d6764dd74858f50eb074c881103014d8f34051b4b08ec1e3623b0720264d3e1647440c044051a40bcd369709b4084cc1d66bb)
(br 76
(k 6 8 0x14d21e8583d28e40abe0ecf10b192cb519034dbdc8e86f48e9a5359240c048393615e9b819030c94391d40c1d66bb)
(k 7 11 0x18a679bc20f3543aec8092b3d507679355dabc40503959de404c92ee0e20e8192b80a16c520e408debb59a5c7b897679515d88f20e8733d171ee2ee0f4d62a9411f27196977b8811dc204d63ad3e02a319e7ba0241cf70eacf2ed013783ce06f70de33c678ea6f4695523f3540c062e9b)))
(br 82
(k 7 11 0x2cc8388186aec20e7ab3d6629d6e2cc9b264a71e62ce1624eb326e0683d3493a7638c3577510859cd4b40d661accb24e3992e819c56e2327aa9c4ee064ac43d3e16b321a1be16cb21a4ee069b5dbb421ccf4ee562ce1e40d075d90341d9221e5dc1c67a0e51d3b87bd50229f031770720641a1e40d075d9e445ca3d3e062ed1383b269a2064ae1620ca787d74195767110b137035d9e5dac5)
(k 7 11 0xed085d3d4eaf1ea5390b3b4f557b1453936256839c55e2ec5994f1364a5476907809075390b19257937010a3a471d8389b51437a471d809470eb0743deacf10b8e95e4d95d43deaed598b341c539662ce0ef50ed5390b40c649030759abc47491bd59e2be064ed2323f5323acf80a6d7699)))
(br 92
(k 7 11 0x59cf425dde12b0159c742352a2ed0b08d4d64e9dc0567250ee28c9b77826e0ec5404bb33d6649480d750d4752a6f097206811665194a405373b040b2d2e4dc9e7a2bc4f5deab0c943d8a6792780acc629ee27b0167a6d1a1de83a5c598f733d362ccef41d2e3d05d256023dd0762d763b1705d8ab80d3c62cac2034f559dd2e1570129e93049d3c8ea1f4155b14294ab4aaee0e7d)
(br 82
(k 7 11 0x2dc9306b20ccb5bbdc8395d7a828a83aea97073be7acf05f22c9f3e93b8690da881fc95a465f83a2c4fb2c8388b26606b39eaec1ea83a1d662ecc926c834588b27a83bbcfa2cd4d0b326d3b44e0643e0f5d468f70cf4a96645c1c9ebbe3ac5044cd69532d6e3d50f15f0b0a3bbd5e4dc0d8a40c7aa5433d4f8693b53e069b21a85b2d76ed)
(k 7 12 0x4d966af083acdeac507d3b476c746299eb32ed367a87d20f1d57a5419eed4d9ea3d49b5d880a6c33cbb19e5da6e0e80c7423443d13a3a471d6790f5dbd56625c255770709dc0536cf1016784d5dacd5e99080c750d1747d579070839f60276abd6e0758ec0449e7a868a5c1d018e895133137ab3d66a1))))))
(br 78
(br 150
(br 122
(k 6 9 0x8995b32e1e2ec81176579852b4128289a0e2666793395c4c4ad9f0719e9989999f2ba0c3d02b3059a061e2dcb3898959670f19f133788f2cddac7)
(br 87
(k 7 10 0x3bc7792b3be7e12b2b3bd2e102ad256830818ba6ca767887a2e33e264ce568159c1444d222562b4f68311736a6e7e5152e2648b9da8159c0c8e8990498292b67a056681847a6440992a7778ad244c94762f07)
(k 7 11 0x458b192a2f05162a0a4a7698f03056e4a4acad173be0a0929bd36bb11eb781a4440a2214ec52ee0e0b3116bb83a05114d8ef4445698a2ecad3159f050c577a2f0748c74559622bb110cf568ed33d66810839ef1767ac53615a2b6462b59f1718a15a55b1d9f051de29cab8bc1c3dced5b822d12b7ad8c583c0d2313)))
(br 156
(br 64
(k 7 9 0x45e7b030679db0f59859bb58ef51968989fc3c76c2d667789718aa52ce2f1d22e45c45d3665bb64e89c048b9de3bccb1769b29d2e16f133d5123d426ddf271064d96231cef45d5a53c4d9e0df2745c8e913474de53abc9985f4582fa2ca787bd56705)
(br 164
(k 5 8 0x2c59ef71670b14a918b72cd4258c0c858f750c748ba267799e44d63051232ce263b64f01)
(br 44
(k 6 9 0xc77aa2487a2e63b3cb31122bd67012068b9054491711f0352917037bd626c73bc63c159e9114a678a520d66b1)
(k 7 11 0xc73be1e8588929607251df1d11245cef25689b1d9f0509b67966b115e859ee1672581a8440452b2e1e898a726ccb44c8994e295969f8b88f26d138190315e58c15017790b4150140c7a95f0f5989391345dee8593f29450962b381c94488ef2cd431d05ba2429d8acf488b358c141964db1e4e898b70c75bc4d1244caf59c048b5d))))
(br 162
(br 129
(k 7 11 0xf65ba3ca79da1da5f1bc36d3d760de975888f1bd669b11e59936888b116662a0632a50ad1dd6e529112de0e22c99494ed59c4c42d418c907888b73249fc44a59284093683d040f6799b4b34dc94de23c92a02b34c85995b290b34dc95daaf)
(br 119
(k 6 9 0x14a15652b14b30ed444f250abce644c59abca542c3c529962bc26d9e65ac4b382845936ad0f676abc5695e972ce0327)
(br 99
(k 6 11 0x9b67c1411676c45ea1371f25cb38082dcfb1f26d1332c2bccf95ace0b2722633dea07d67c4cf513b4ad66af4287aacc3d5675d4ae4f0f1ea1ee022469b88855b3e26f7)
(k 7 11 0x1625796e3d50b16305405766d11d5dc1c838b18288ec9e029708124576464244df0558b3c33dee24667bd61e19697116cf8292725e029f08b8885890b40cae0a2be0210a1c441e3a8ca0576af23292bd440440a0299578817acae1eb3))))
(br 122
(k 6 8 0x11f2ecda20d2567c3c4961e9508b889253085dc945762219e6f92cae1eb3076c6e2247d2516633e57270cb888a11e46192d761ec7)
(k 7 12 0x16677a961e296071922f011de59c14778af929172ce162b49b13656c444a966639361b445d670f52c6427e7722522528c72c4bb4d8a559c960626cad037acd5f3d1365b89b5788ba6d67258084cacc314ad3dbbc2ec8b45cd29b12545d36255258f857b14cf77a460b27)))))
(br 72
(br 150
(br 134
(k 6 8 0xb110593a76bb0975cbdc44d07588cb12956bd5768b107588ad12b4bae5ef1712327e91d3c94aa3075c85cc8e263dc1773583d444fe464fe0e2c32324707a7ca5eaa7)
(br 129
(k 6 8 0x5898b1317662a6517172445234d836ae44d89badac43d94d2235b36abd8a0dab97bc9426d6223d6e222ef53c9b5789f2acaf2de26ed)
(br 131
(k 6 8 0x2c60b331168999212ead2268ea9caf628af29c9b09b6289b67a557317055b3ca88eaa75c8a5a3652d16a714e8babd8aef)
(k 7 11 0xed19e4fcac4c5625c95a28cab67c5c5895ac725663bd432e2e95865c5de62bcad15e56b15de32c951ee4499e629dac77ac3c44d8e44e2f1105dd6d8a0c2cf266bb15ec513199ac52a33c47e5644d5ab122644d2b5793353d5ac563867ae453c99cad5e2274f5394f56b15de2568fac489a5640a22c511d8f8ab2c288d2e262c4ab95b3e2f05))))
(br 156
(br 134
(k 7 11 0x1013dc20d5abb0833bd5aed0ea808ad458cb2e62e1f44dc833b8adc9d8ead76d34899621565d1bced568835d847c9c29cae41c4d6e2dcbb236a764a243ba06085d3cee4fbde3a11f3ba9c32636ed7a8f742d01217250cb85c5c5796231cef56bb64e9705da2d1229d6220ca727cbb1164fb2ddaa5)
(br 129
(k 6 7 0x2268b22717226226c5a7a2f0510bb89019a90142eba2e426d5ec546c942bc8f26e4a0be4798aad22e93abe02ed)
(br 119
(k 6 8 0x29d722bd8b1d0b176832d6256bb62e3b61f010406ba7d4757229caf2c48d4758a0f6c52668bb3d5b05)
(k 7 11 0x32441562294cf53b1458b2c628a732dda2e4ad7b8b919ead16257bb60233c56b160a811ee3d4ed8792743c9ac4ced808adb160a32480b2c7b88d80a0a24f0176b162e9f0cf8e8cf7a91d196f30ad7b8ad628ad6792520ddaf5878b1026d9f1357826d9f1356b160a13548ccf8998a29acb589f4196b193bb451495bb64e26a8948c2ae2ecf89ab602c7))))
(br 129
(k 6 11 0x11322683ca50520f11058adcbb12b5294d42d2b57b1458ae462962445235d9729b368b1222c521688c04fb250a123c23e4f2b16e7726e4a44e520af56cdc62bbc9b44e22ed)
(br 119
(k 6 10 0x3e9dac52e4b10f64b99ead8087d2b43e95ab182c9c41e0241c8092b1dd624a58a6dae9293163a569db0f)
(br 99
(k 6 10 0x22633c56b161ef523a4953115acf89a22f719e2672b12789ab563052264fc95b3e3a44c15e6d33ebb2b2b61e196b120a7d474678cf9bab64f0109bab6367b8f587a02ed)
(k 7 9 0x42def1d1630519e1771d7b8b72ee1f0108ec9dee67882c3d768b2522dc85a5cbb808b18290b4141d4bb4bc063b330c52ec579565db3cb18582ddee85a5c87b3e032505098aed7b91b3de220fa76c9e023dd0f23a7ba1f01416569f))))))
(br 150
(br 92
(k 7 12 0x4146789587a0eb33bc2c60a2bca3869de41c28e0ab12ec87b3d666f10720ecf2ac41d2b67acd2a20c6299e7bcad1d20ec94b936192f751c5c1030f1630511d48e57075988e993073de2e33d05778972ce069909b7ba0e1ea83c3cbb0f54ba466790f839de1a4f443e7b174344348187a26f5086c3d565dc1d6607583c7421aab598ab83c3ddea7)
(k 7 11 0x81aec679075d9da3b53619e6f3b4817aacc4d887bd444deaed59b24539ee8991d8388b91359c1d0314f114d8c713229d0283a26b37ab1441cf545c6f1eaa710f7abb5023b5922eccf1da44d9e41ea29b29c40dda6790312b0f5dacd32af0ed415664acf767864a560e12f0341c45e5633e2622ecf83a5486a9d5eb1))
(br 134
(k 7 10 0x112b3087bb566276ed26c9da9d768103d61ecf598f52bcb31ea2031326d565051757b3d8ea10cf5788b29c4fb2cb352ac4519360fe771173fa052e29d4a1173f89da9e1e7722e3d54e816781d54633e1f1715b898779da9d66b9)
(k 7 12 0x14258cd4589722e489b1d430102bd8ea1063c4d9eb110f77ae6022c60b5d0af6297222f01829ea8d21681822eef2cd622cca709b0eaa393c5d02b9828af1de59853c3d23408879463fa062eb9808409930f415eb3d22e5990512f0b12ef721e17653a060ab30cf82bbd7216618ef567c3d0b04bae62e63bdd431d026d5e7aa058a232b310359a054a40562ed))))))))
(br 99
(br 138
(br 87
(br 121
(br 119
(k 6 10 0x5fa6420516ad22693a845a932558f62ac7b2d4ba1ed029d09d4084b0469f69e7b1028b48b144ad062267f20d564a54d45ac422d224948c9f53a06d32c947d22d622cd322cd6a93)
(br 95
(k 6 9 0x1fc4e8ff4707f3db247b92664cc49893b2775b3fd444884698491569421ec935acd42749395a664ee4b1911a2c52613b4192559a053a3dc931177b9ed22c5)
(k 7 12 0x24a8ea849893a2769d4096248b142347b9a88ca4e1c6b2649ed3a4cd27588489ed8a1c55124f2549a3c1fd4f2d66a8c8835685a96c46562297273fa2d1e08ca0d0248c94465624ac478a74f2b5228b62c4c45836c65325a823b2b53d16a111a8ca659e44d4f2572708192c653a13a45a058ab3)))
(br 129
(br 137
(k 6 8 0x264c51271b18a464ef5184ea0493599ac5b8a79f66a274be62aac5089d9d89da5e913264a24d3211a9d24c979fd6a9b)
(k 7 10 0x4d632ab15a62cac498f6414b595a3c6295a12b3eaad42ef1028d897cac92c6d262669d2649aa567d3b556bf05a9ec814e88750932b324a1334753e561072b07da7c04959932597a6c4ad064ac1ad02768831ad92a35f8c913e568409db254889d64d3c62848a42b54ecad3626481083468f6465029d315673b))
(k 7 12 0x13a2758a811c44ea842849d2d64e2758b0115a958a35f93626c51afe0a77c6c53e6a24caba38458ab5095b3531416e9162894a845aa1a91b682b69e8b2d66a9b7b8b124e77a32a12b47796e62aac2d4e25089922d02b310227542146b720527488911fd1624d32284915aa6e0a0ad45853cd66350cd4b724e628c556acc53cc25b89d62aac274cf509354bc634151649d32133275aa6e0313)))
(br 77
(br 137
(br 90
(k 6 11 0x7f262752752b1ee4ec0427dee3dcea19d2620246d3e7d2b4fe252751a53aa107f9689ad1dee2b25f3bd3a910914ea02c91ee0fe9f38a026d1ee406466492699)
(k 7 10 0x3145b9422455af719e55a74276062444893ab77bc94204a12b4b7828284c956d3e022054f13eb77ba2c24e42488ef33c809b5664049156a644d5424893a1de8931440a74cf598449ee0bf4f1ef1f62a44489024486d292aed3d1e2344ed235d8f840ce51d245de9d5b843a628107f3bccf40a744ea455afb))
(br 142
(k 6 11 0x2fd0512250976405672b14682c6c19e8b266032304ea971f8092746dde3bd01284508a797cef40a75661358f99e8308f97e814e8c9489434926b0113a2453250bbe46fb)
(k 7 13 0xb5244ad0a165c14499535d9661494f4ad458ada8a6456d665693b1791c04648bb38814240d1d3ac9192bba49de4f4ad2760209d649da913bc5691748d3b01518142409d68e56a7440aec3695a2053b0159bec28dee2cc598b53e8b356c042d526f79589328e36176236bb64901568b69c5011da7524a77a02891921b4ed38aed6b5315a3b4ad64a8c1da6d4c8ed192809de8917e9faed6a56acdf731)))
(br 137
(br 72
(br 86
(k 6 9 0x3dd6efb09d46e4e469de14f3191b353bdf6a31de1029d18a53dde3fa1de64d4771fc5756e9aa3c4ebbdf68b19e33cc61e65f3f9de20d6eab)
(k 7 10 0xf725afb0fa8b09d45c9c4ebbc13e3fbee6acb1163dc8b3e8659174f1172b96b144d4ef0fe4e926a12251620279a743cd273565ad4458f713e8b13aa37d88b2744b48b4f95d4ebec4e814edb4750bdd96b71f65a87d46cf722c7bbed421ee4ea84895b844a7444a2ddeab))
(br 62
(br 90
(k 5 8 0x2845ba6b012b43bc939fd42f31621e6ef50a4cab1ee79956127352dd4224c44add3acb)
(br 86
(k 6 10 0x13e6d0f79aaac8c9de27ccf3be367ba8c40877a8d624d4b713558902469f65b0ab809ee0ff357dcdcc28b0ef5890231437902ef2de0a4ccfb106818c851c9c45956ef2dd429d)
(k 7 11 0x449eea11429d09d13a992258a24319093459194ac894ebbc3ed9e8d87f3bd161fc44a7c8d946cf7bcd542ab26a4d6ba8684aca29f368aec1477bec3bcc5aebccc2232629df391df2b1def32322575d62a7e3632c30a8436adc4f956c57b90532c3ba56a12dc24e565249ca1e79d3c55cad42ef041ce50240cf3272fb47c653ab1)))
(k 7 11 0x112c5046a3a619a89d22ddea10858681bd26cb3685f1dc799f68f32c82a067dc6420c9320542ef4eac43bd42315321f6b11622c50a99968a11429a9c41b5631923419532c50caef45acc23ca37d932204c9458589bc45a043ee4ec94eab4659265263612179a02cb4e8cb2cc8921aa1142ad9a88913a45a852b43c44942f32b5deb5)))
(br 72
(br 147
(k 7 12 0x80891c057ebb013ab591a6422d6a588b54ec5e02cb045ab60222c9d116b5095a7516ad778b114f4ad3ab565bcc404ef5688f2dcbb32c7b4e8c926b0113a9ab2cbb0b12747f4787f2757e17e9d2c47f658cb13a64afd7749918b09fc891129d196b111622ddead05f4f87f27d961fd5abb7992d274195dacb246bb2dc2a8919bd3a27592bf26a91935206021029d77ab546fb)
(k 7 14 0xf73ecf355a8448e0210f0110e837d9e6ad2467988dbcdf6414f33ed3a11641bec418bb20d7e7dbcd5ac5266918f765820ccb9d81bd5a4494247c045f142cba7ccc9dc8df6b713365821c9da7aac438ab22e9ead798a31334e946b71e6ab08b438ab0a14ea8c9184714e668ba7ab5f6ef))
(k 7 10 0x32c50a02b30ad519662cd42fb0cb53d6656942f31f6799424cd1b3cc4e9015689d50bee4e630a165880ab4a17d8cb2fde67f03b5f6b34c840bec40bcd5a3cc2764e52636fb1f64d5e63ed666150bbc414ad2ae665982ecbf4ea05e6c5)))))
(br 144
(br 89
(br 78
(k 7 12 0x11303dc9d6b0312726e2616b0179879cec4ecedc284d8de8d24c7ba69a44c8b51bced2670a14f38a4c389ee9b4581abc20c7b9da56202b5246818e2ed4d9191234cc044abb477a2695cccd2ff092b3ced0bba1bcc45b2e1e1db3b4cdfe06fa1a4f2918a8ca4f3324e8c94b37b3e26f5)
(br 90
(k 5 7 0xaf13713131579fe86c044c880bfd36bb099578bb4ac930e29b1964d90377a65feed)
(br 66
(k 7 11 0x43536991fe4ca1a28477936246ef26d26998ec042029b136ff4caeca28ef26e3a3cd137a8ef1de23b234dc0532cf1fe3fe3a226f546843c48d3b65aed41969338ebfd32c508ea55fe3889b40c26d2aff6489b2bc9592b9988ccad26197195dbfd32ed)
(k 6 10 0x404bb1367a89b44cff51445a564dc76021370123af3226f567a84434779371d8091315ef308ec8d37016789b2324dbfd769923a2be064748d04da29134ae3a997f90f44deac5))))
(br 103
(k 6 10 0x13af521e89bcc2649d89a6c3ce261438b932297177aa03134dabc202779eaa10f2c501e687013bd269989aac7a891c0536bb)
(br 75
(k 7 12 0xf3086c0486bb56acb0ed3cd96bb1172632b263238084ead44eaee069b1da7985dcac3cd334ad3a508ab2dd22cb2469b80c7409b7696aef8184189d9998b1f1221237697d3a5a87d2d63e48d03a7a6d76ff09b559e60834e922c52569b5d887b1487a7596f5)
(br 61
(br 145
(k 5 8 0x13b0165aecb513e51afc5d9de264a35f85da74b50c5465769965bfc5b881c056a9b)
(k 7 11 0x3fc3d4ff418f55faec5d8f713af50995d96affb188bc051d3d686274f599b2c7789d1eabb6597ef3101658912565fabde6016b4549cad1eaf09d31448bb676122c50b595bb64e9b8189398b2b2fc5b8916287689d578ed5acad3626657a75df031224c93a24d6acb7fd342bc9b808cb2edfe3dcbb19632cbf5dbfc32cf38e9db0148826d97013fd6b31))
(br 145
(br 77
(k 6 9 0x4eaf4b70ff40dda40c9d15c50d3d4c9fe0240deeb50ff40d014c88ea64852447fa75da4c56abb16a2f45ead4fe206b57b840cf2b7628809de2029965ad5da2f4809f4819fe80a64ed19680ad57651)
(k 7 10 0x4e926cb5ac0451bdc23d1617ef73b5463b45b89924d6b016588304c93b1d80b2cbf5da443dced51822c831065f4cafd76264b53142d522119459069d18a8ca64bebb09d09d2fa6576176995abb596ff))
(k 5 7 0x5abdd0110157bcc26d6e10176a656acb0b580aac476022f5337f8f33fd013b52217e4dbfd6abb))))))
(br 90
(br 127
(k 7 11 0x112bf1dafb038a7c1ec89498c638c9d7ebb2462628589849cc4f73b4888912a27124c5ec8e4abb8d838c3511494898b4d064a88bdc488e2ed81a6c498939883bd1293589da112931129892691a6d7648c80a2c4caec1f4da44a4e1e2867b22680a2289132203134dcc5eecb0f6768710e3115d813a499ec719599701202ed02f9ee5665aee1eb3)
(br 137
(k 7 10 0x10115a659014dbdc40596214931353f90a9b7bc8c809ee4d4ef29b034983fbdd01658575ee81adc7b8ad99cd4ef558fb3dc245ee0db3580c0d368904d89b49c0e5207922d5b2715aaf1265782ac349d97a6e02b3)
(k 7 11 0x7b46cfb202f31018f9f640d7ebb2021269748e1acb05d85f3bddb317d8938281c5237d99648d771128691c05ee10d49522434e21d52988aec50d2246e1a88bb4919224f6d257d1721ab32eb233c9234ec06069b0bf79886a4a9b8189d06b24e4f013b44453a7684c8f29324e77a234580c0d66af)))
(br 78
(br 129
(k 7 11 0x1173b426e4a2729b8cbfc2ee4a3b4bb968ed4d8b74b6261da17e4dd4577257fa2420aad3d8fb45ced4d919122ad1018ba6d5e0715dc65fe28c1f56e9b2ae274d1de5f8a37d9170e24a9de80bec80bb5363bc41afc9b03e93292906bf5d937197fc8c959763d8c21ee224c9da2050110280894d1d0189beced4d8810f34990210319494f6610811c4f66f3b42b5193da655eb3)
(br 123
(k 7 10 0x7f936bb065adcc24747dc45235d9b432c65b149b8e91f1335b8f362c760250d3348e227b11d1372589855b147d8ad89a6e22cf246799132269b6791348c7da26cf278889ec891ea89936cf428a1996f5246ff5dcb47a8bf2bc659fe864751712567adb1322e89c05364043d5970f113135b8659f71d0b72ad1226cab67c4c89c058b39)
(br 135
(br 122
(k 7 11 0x1f4ed9f9571f2663e88c98a8395aecf3146558ab67c4c5b9415d838aecb74b8b151d3324a458fabb9fb2c506ba79913a58a0a23333143db3e565d9111433911199d44589394097d164cd2b18b1d0f3102cfa093b2262fb3e668bc644695f253082048d2fcaddab3)
(k 7 10 0xf332c7989177c74166ef9498a678cf8282cd6e62ce603132260ad3dbbde64049d8cf3dbcc93927316032b59abc6288989901202992224e60333202ed0999ee56af598809228b2a22ed22990c592a0a16f2b4e42de575d809f596ff))
(br 127
(k 6 10 0xbd17b390a998e4a1ea9ca0e32bb1362f48516339418b1658fb32cef518830834ccbefb14617d06cb5dcfc284b12f5061f65f05f4455162a0ca9a6d76970a897a9b5d8992f63a2f63323)
(k 7 12 0x48e3231511176cf19e912463b52367a6e3a2ac0ab9cd1d36cf89beca2a3a1362457e26cf6a31f6f3938c523a9b4b855c4c8e849d43393ee269b67c145d850903398991f102cb1e6a3a3efb4452e1e676ca42a3374197e47cbf518912c57623ea34d8a124f390de13683a3d45f7050972c5066593347d464cc4650efb196ed5dc467ef5)))))
(br 72
(br 150
(br 129
(k 5 8 0x3ec7daed473b477936ff162568ed16256c4d135b0c53b6561f7278ba274d1f62fd2b3bdff23)
(br 123
(k 7 10 0x17e89aac588ab98b2c2dd3632c89a6cda4cd233ccf615a55c4d9e3d15a58845e6267c4d8a32cab27ce42629b32d6e558cb1f6659fcb7196c5589cc448c53b4cf5795632c7d9967f315628525665a228692b1db5348dfebb)
(k 7 11 0x2247fd447d95ac51f6b10f57dbb4568ad106254837dac5ea4351344d6c869f61517daeced7fc8c2a2ff5d91f15a7f588ff62832c7dace95a6d76ff76cc422ead26e0a1769b226ad7db3c224cf89845b1462ab489ac5e63bd5607fa0d6e20d8b2b5d87a96ec50c57f8897aac5970f)))
(br 156
(br 129
(k 6 10 0x1293fd3baec948dbb45d9370d0ad2ecf21daef8d90d3b5fe972028b82bd275692b49d36ed868fb16e62bde274d0ed809ff23)
(br 123
(k 6 11 0xb10cf55a842fd5e2fcfb32c175131355889bed5a7f21a4354228cfb2531356a345da2615b137d996b711a2464d59f133ee3a8690d40467c4c808be67aed5a9b0cb87a020cf4dabc4dab626c5)
(k 7 10 0x8e856a2451d36cf89bec26cad5d87f588b12b5daff1765889b67826d9eaf1f6ad62c143bd621365188d419dead76c3415a8b8997665876ab4cb46841aed1310d809eacb5b89340486ac4ed7783bd16af11d7a962cb11d3d59656aed8b0f)))
(br 129
(k 4 6 0x12524a2b4ed889252b4ed8da5d23)
(br 135
(k 6 8 0x2acbb3b4568b179895ab57665c9c20d7665adc5788b56856cad763d4b72c596c50cb588b1315013ea3a569daef)
(k 7 10 0x65ac47fb1416262cc5fe829f45d87da6d9e2bd8b1d133888bb7f9338287fc8c26e26cf222c57dab421d373bd5a20cc526ccb7a8ad09b5dc943d4b16595b317fbb432dda928ff809012629a85b9374b36d343ec4d9f6cf80ab6260cf7aa26fb18a4d996ed889013b49b1f699a2691adc2de46679235db163af7)))))
(br 150
(br 60
(k 7 11 0x2b489a6c7b99eaf15aff15a20a3de2681a6d2b4512a2ed5a15a872bc899f69b62c74f50c5598b37f849976994d8c5579ea16e26d7643c4caed66ff0c559abcf5a89c426c8ca3aff5d87f9eab313657c0d8a48dee414f5678ff26c67abc5e98a551ee7692325cb362c7456bd682811ee5d87f936bb1362bcde7db3d5b11)
(br 88
(k 6 10 0x43e6662acccf12b418bb5fa264c5237d93121d961332b2ec8c8e2629970f59bfc3ce6267abc2ecf34a889cd42fa54adc35121071b3cc20d2afb4b9133ed9e1db1931566f5)
(k 7 10 0x1034daec76abc5d8f540ddab309b3fd021f69b4487fa5503598445034dbb471558b3206799668157b141ff314d84daeccf2bd023fcab1ee262fb5da6c62abce2bd1234d8cf579fe18a5daf42edfe1fec5879ee51988bb2fc628c53b5feb32bc818cf18b03b4a6d0299)))
(k 7 14 0x2bcb32068089b59861405561667aa055ec50ab1ee9b448cb2aca32bcc228c9b408ab28cff22681a6caf80af459886a2d1b18af73e89312651b2cb37f85f8bf3133d5eb123a2367d58828d624f9567d3d48e8fb55a6d124b90d4056628c0891dd4f31bde6a77aac8707dc4e3659a6c89966f50b3798519ac9aaac436029b89abd9ea1)))))))
(br 123
(br 90
(br 94
(k 7 10 0x42d030cb79a4681c845192181c344bd7625cfb5188fcfde6486062433591c0426d6e29c3eb2c40d629b0994dc869a26e471314612f0d11391c85014d9214043091380a259628c44a9c48606406469b5dbfc26e2626e0621a7114e89c85e626d2eaf)
(br 79
(br 77
(k 7 10 0x163354356f130588eb135b9015fc9c809e6850b7919e62530d0a1948a21f5633507da29db2189c54101b6c8d150852da957e24479113218912d9d43a8fa36ac56f0310d79a062224ee430310390a1af35288d848cd5e7278a90324f492373512b50e8a76c864646c80cad4326a90c8e62bb)
(k 7 9 0x2ac3fce22223bc7cfb0f38f9f6445030ef0da19c572bb1035d893468bb243037f8f309d9ad468d5287da8cbb5cafc3fca51fe52afe0645451a06a57d84594e2531550d8422d1f2b1421927d45ab626b7))
(br 69
(br 144
(k 7 10 0x7fa4f030fa4894b135ba3ca7a26a7126999e61db3126a3e8b7265231589851cfc49d33317f935164f31133ba34b752b2c24d3a25680c8c26577317f90b40d5ebf1011772b9182969ebb4045f95e3fd275bcae060478ff152964ecb7991508f3fcaf9591580ade269b)
(br 134
(k 6 10 0x40546819e617f033cd231519626e0632de6a508f5b89b5d903404af2457e24ca365c9c4ae160a549cad960ea8f0b795a6cbf81bfc08f93add1240d275754a21e64ac49ac042de9257a462b13)
(k 7 10 0x529239ac0414b0151c5426d7e26d9731080beca35f847a44a31224054af365c9c1a4ed65c4c17cff0de7fa6d760af3fe564ac45522ad89a3c163254565680831a3e269b5b891c0444a442c4932351b48abc88bfd7f03)))
(br 129
(k 7 11 0x1369ac045c9fe528a551afc5f94a25ca55c82e65e8d97d36bb0ad242484b13a95a9b5b87991580abcff242276a580a8c1d562908496d2b1485e64ec9d24e9195d5a6776d80a6d7e0fb4bae43fd26bf14353e2280a4224a80cfcde173215f94144492973217fa6d766d)
(k 6 9 0xa52e44869aff0b929616a32ac2fc49a9449a6e4e12655a5ca55caec22a2452e52a4c8a92e52a8e4e26c9308551cfc27946a57fb2c52a2a184912d2a5076a451e87c559713)))))
(br 78
(br 144
(br 95
(k 7 12 0x1ff033cc3d62e45d7a45a6c3fd0ba2a0650ddabb1967988b4d895bcd5f1521640c859378193742cc55dbfc5dbd485a028ba069b9190b14665c9c9b0769933b81abe2a6d0cb938bd22d3648deacf041c2d4627683659e60fb3b3cc4ed464dc5c49946990bb9384cbce767722e4c9e681818f328662aed3ea5)
(br 77
(k 7 11 0x899178194e40d56c52464b852c4d1649c8aabc1da45d36ceff14b431da5295f8ac4e06b716e53a4614ef34b99e48cf345837abc52bfc52d0c0be7952d3e06bb10b3ce7e29e46678a19e73f17653c8ccf3892325c89b3d42bd)
(k 7 12 0xa715650d0b53af41ea89d1d111ea9733ca555b141ea7b2945f89895c0d1e2ad4eb710619f2b49cee49cb77a87a94a8f9dc3fe56276a53b9ea83628b70ff91b14a1c2cf553aec8a92e52913649561fe45c9d0b12e0c99da94f545b157624e7b25cf52262c93b44dea8b5b8ff3d57acb)))
(br 94
(k 7 11 0x10b2730319e3cd454e4a2b3d371309b4b889a6d9eaf0658674dce54225d62ff28244e5220489a8672f5079a5c85cfc42d2e17f0b91d850243c48c65936cf629232256f13a086594679c2c51adc21689a2d179ca6d431d22e578cb7fa2701)
(br 129
(br 138
(k 6 9 0x2dc24b3940afc6296e0da40bec995fc04958835f93610136afd464ac44481929da9b101324dabfa2abc17c45a3c3b55eafa6d6f13)
(k 7 15 0x915781bd46589229b5d88f2269b5b8812244895e48dfe6d0f340a957f2515e29452c9d7e89c04091628911e5414daec2047928536b70da2054152afe4a16ea5808295410ea29ea1ab6972964a3b4be794daec7d93f48d36b72fe23451622fd227f917578c515a44ade261435d97e9b2bcff44e232d))
(br 139
(k 7 10 0xfb44c524a18aa5a9b146c9026e2af3578a544556c50a37a8a393851a95011014d87dc950151c9c14679a95031d9c8a310b4184f536817990b51c744d94949452c0547278aafc8995614a51c9cf514a8a9154e59e9b588998c951c9c4889b8e9ea42d1d1472752a057ecb)
(k 7 11 0x11518d77271157dadc899138e8928c67d9e6918a848c56c244d0fa08a2992bb2ae02c504db3cab09b67abc85aec89ade4a19ec506189adc409422bccfb0c2e3a18abb1764bade0258449e262de3a226b77ad065a95)))))
(br 93
(br 144
(br 72
(br 118
(k 6 8 0x5ba0c4f8ff2bd2b41b1446d8a3269ea1a9c48ccfa1a6c49cb79f9fe46d2b14b53458a514aff33d2acb)
(k 7 10 0x12d5f9c44fb1450cf348d3e9b0c59b89fc2e1a48e5a50d1f2867d1237fcb49bc7485a870db5a9c5190fa189521e7d4b51d0e25b9370d958950b74a9f428d2b1d13612f5553c361612f8aa6e074f1324acf342c4d97f033690b14a5bcec95a0614b2b85bfc536d242ea24ad0baa84dd3607278687fa2281a6cb722281b165b25))
(br 66
(k 7 10 0xaf32c7a95e9513148c974cae4538a75e837d044fa9c65a86ed529c45c8b95f8b9295960ff5ed554f0b172578f50bebf4f90b20d431732353b1420265a2c289e6a70819c4a220ccb3cbb54a10b53a052333d7a5c8ff20485cc445a9465c5440ced5fc8c8092b50e1a85b3d329b)
(br 54
(br 76
(k 6 9 0x17ea5206b91daf511f3cd9650d2314b035fc9ca7a565385c8a549c0c8b5fc2c7a972988792072d34876cc486a072d1ea792467f9da7115e98a046a46d4321a8abce3e9b)
(k 7 11 0x85a9c5158a476029b15e4d853bfd92950bf42d460fa7123ec54f86f4d84da054eb90bf38881afc4fa6e2a13ba7a6e0240c81d358a31481a6cde064d3656c518acb19e65a9e9b4588b21c85a0ca6c8c4dbcd4e32cbf2dc40cf2c529a5446597f4d3c8cb24e67cac8793b86d0d03a09c49da4a40e9e49ccf95867a8e8640d0228aa69e54138a6ddaa5))
(k 7 13 0x2bc91bd418d235ba6d2a32c3e91557afcc513e4748b27e2a2869f0be9567a6d3224a314fa9733d7232cc526c990b726c3b8974dc043b936c54a8bf2dc4aa6d3e7d25603f3bcad8a6589933ccb0df4f4da2c2dc779590310f3fe56836289f5f89d9dc67a548b65925276cb13b81d3c41926167a6bfd3b81a4648d9f2b0cf4a93f434dbb54a79))))
(br 138
(br 129
(k 6 10 0x31495a0c9793ea7a6c1b53226ddabf02c499a7a6c26c99a2afcda3b41624c9032f27640bce9e9b276a7afd22af)
(k 7 11 0x17eed14a2772323ef348a9c4d89348ca3528712dc9b23ac548bec18c92a464e48c405f69287976a9449a46b124536123529b47da4a9162cac5453226d6214f534886d43c8596e910f24884db3d165450f244ee83136f31daa35282c536529b43b57e658814da8c42ced3b8a79da9328d364957e0eeed65a464f0d))
(br 72
(br 134
(k 6 9 0x2165c9dc2ac8b2aafc45903809729b09b56cda26c975c85552c94474a242cb764a9c18cb7418a7a870b5393f25c8596ea5659034dbb419699286a74b9432dca1899819e69b29e92c9e7f2d)
(k 7 10 0x46c8ec94ed22248e3afb202405f619f0b14b4348e4a3ec4196f018e876c3e5a5150f21f2d21eed20296c753f2b04ed4f628a7a5d36ed9281b69a3144ba6ddb2515a2bcfb2469b76c468a2472514f4d97e26d4f7dc465b03))
(k 7 10 0xc540c32ca78eaf4538894045393681529415c9630d12343e565e84d9731181867abc4ca6c28d62f51364b99eb9868586572309ba2947030f5b49276785cd04da3d4b926d470d1963fcb918af595c3c5686f09b769f7035cc44f32d))))
(br 87
(br 138
(br 129
(k 7 10 0x1625095b451420ed36ac53656c4c3b6261846d5151356b24418912ac48a2c4ee4a839592524220480ac4da4943eac48128e40a35234f4d82c4812453725091319561626d51491486768b89b1415a64c2d359b879c2c45cd6561624cd1521192a3192910f33fa4220c9b1ad22244a551a04458992d2b14d89932501519b676bf)
(br 79
(k 5 9 0x20545309174ed45368914db15e72b092cac58aad8a09158adc48b153713)
(k 7 10 0x2fc4d4b79d8cf4dc4c4c9361136498d470b056a9d924d50b1fd7ef31574183f93dadafc29e9e1235b5fc2d461062fb4f4db14316e23f848a0c9b28eb656cad9fcc58eafde717053b249d8ad4743fab6c98bafd462b49b0b741cac499531935b4dd46bf858ad3145090d32a5656b26260b141842e9e8f2b62610230ab54ec90a71229ba7b15e68b)))
(br 144
(k 7 12 0x6497e991925f90362a4416eab3cc42d7240d6e62a0e56538a1c2c5e8809e49162c0cf34da5c2ac55bb62623ca7648ab6288bc2c3d8fef3177518a324c6b36c0d7ea50b918aab1722e49162a6e26286bf17262a6c9582dd22c54da5489891629925cd7e8b8584da5c959366d324bf79cc442e561e655ae4c589845e870b09920242af656f318a7689911a3b5024c9ccda488bd2644893eed42c4d36cf)
(br 150
(k 6 10 0xbf8bcc4cf17a055d229b62c5e623d4912b43152aab13240911204f21471748a6d9f1314f8b898b14bd12b4a97acf89a1af312221b2b0da2c4c545ced48a6d2f03)
(k 7 12 0x1b50f0f3203035fa943262f31142418bd4db3c26e2624f0b24a93c4cad0c262862bce031d958ad0c51173356c4418a5f9b69b251134de2292bb60618b1314f4ac76a3a818586297f255351d7989b32453536c5136cf89c5c42cf34b8bf52c342768b534a6c5e0210b36a6c6297ea59285c94b25136ed86c0e7291))))
(br 138
(k 7 12 0x13f1321a89a6cc909b077938489da3fa1e7789c3562cb0818b9253ec2648d65899234c927c808ea35a06b717938914042462e8140c23b0140a8536325012443b47f9d8c924501819dc4963685892ce5018193524b0b49c9a88385cee2e811f69da7d4abf04d917138693e44e06b7)
(br 144
(br 95
(k 7 11 0x264bd17a9b244265363fc809015ea6d0a2352520d01489ec20ccb0b742dfea74887d216818cb93a4480a069b4c9013fcf55e886a2e80b2d1b40c40a4698c2d726d045a8480af53613646a2d22cf0792161633c7f06b9e89a809013fc5c45d0b65bb50246d3e0db25079c8d024fcf4bb8da4d277013b606a5)
(k 6 10 0x85881136952944c8c63f8a7c2c7f309b596b911d43c6107f5cc0449d0b5c90b8e8a1c3dea976588f1eacb1014c90144d0a9b67af40db4f538ff40d361227b1724d9b48089b76a9626b7))
(br 72
(k 7 9 0x2dc2fe6a2364a2e485afe3a2e4cb7684db3c26d7249c9b58b2c102fb93afe5b170a714f135b89fc2d7e2e4b116276a948b8ee976593f1969796c340897f9da9b3ed6e0db2524b0d14a36d1444cb57f03)
(k 7 10 0xb7132bf0ff5fab4659febd24e7da0688881ade4610d3fb2c9b1f6b74bae432ced19f0d5883d440b3e1aa11018ba0640476a061aa55f885c750312e52c357233c26e831d1fe4d973015e84d992bf196b114e7f88ea0536bd10d45c86aa298afc9b36ae65a85))))))))
(br 93
(br 129
(br 107
(br 90
(br 77
(k 7 9 0x4841bd163ac441b6429907f36ac4594a1a9f7f90888afc5fcad4f8a8b7869c40fd4a4c8a52cc6d8891b12e9d22329454e2488bd17e3790e4b53f3f9b563252869187922cfe2952748d7e15c87276919fe7f01)
(br 91
(k 4 7 0x2442455a8b08097a7b4e9154048b5294689)
(br 133
(k 6 8 0x2b64659a641dcfe24a5546d0e4450145a94388389bd16405212250e2c458c9471247013ba74404909c53a45a3697)
(k 7 11 0x1bd327b21c888da4b4a3d364297125529014844495a96c44da5e9fc458589b4bd08897d014498c5893f22b4f41d0e714b8852249f91287112b1518b9121406767722c9d921a691b439c54b350154de99274f651837a7459a64a5458751bc59a9b0f1014498c3792d879c52e28c5ea5c4352d9188937a642433d404ee45a94ff27))))
(br 78
(br 140
(k 6 10 0x5146d09936859a466f5e9c45c64a494835987d10e20b393ec9430a0cda20d7ab10bd91a721bd33277258aa049b94a4f54d3ea66132458de3e9c69e1bc972cc9dc540de71a6a964b21)
(k 7 13 0x48c256563b97e5b894a475138824745389bd372512220d325b8ff1bd3653493ccd4f38c849480973ec2e9b4f4ce422165b9f62a0de770debf0c25e9322f4de712dc14d90c2d2337a6e4a7924e918795143c8bd38d464a1bc810fab729a8394d3e899529c6434110fa0a462de2a1bc37a6cb790cb449d021ecb7488bf2250b4c89b28c5bc3e8226cb742c3b97e4dd464b05))
(br 72
(k 7 14 0x45882ac64a137214c82c4c6294af858775b9372522c4da66ba6d29a2c64a2c60a27e83c0505a294d9093f46c5babe2a7d01952eb129521082ac49b36d445194f4fcef15929160da9b247272770b4cc348d91694a0a53d334168a1ec6f16e8b1165f8aab43896e4a84b837a6cb736ac64a4149ac552912b11458568e24d9b5332d)
(br 138
(k 6 9 0x13725082abc57a7e2d2afa7a6c4e67e8da8cda7d0b1136813e87920516ad0289c4da1c4f20de799993b21c439e64a444810fa4455a4490ba794516a5)
(br 144
(k 7 11 0x2047d2cc18566950da9b1239697a1343fd2359af68a48cfa1f483a4745428535fe2be8f4f48c25525405234d9a45355e7d36a642cd2a2bd2e18c3ec8cb3519232cca39fe919b532b908b2829986880d344dcf4546bb0d3c8ae89b94fa3a769986d440af389374fa6c04daa5)
(k 6 10 0x20286a8c8692380a948287d86ac42c5061f52380936bd17241cb348c86d05322333312a4364e8ca65621bc156228b2824aaf4b90ff48d66518fe516822474538a64f32d))))))
(br 127
(br 95
(k 7 13 0xb5435192a206da8a76322d6375b1512c53a27d229a902544da0da9d8c8912d61a2d40fe9a9d0a33e8c54893d0daed4d92d4f5729990c8c495222826d205110da40c653a5a827e9a9e9da712a24e88176a6c26dda4e94d3693ec590a948ca1a266851b4a39690520b1108351c653a26c7112d38c456a1c4579364f491a16ed34a644d89b2aa9ea9a7134a741c50a578f20e23f18a994ea9642b3)
(br 89
(br 144
(k 7 11 0x264710ed1bd3a4cabc5a9254f4f2126379c4814ea6c1169526d7a2bc7110a3ca6d321c492a6d6a2569e9c44a94d92c647696a37a6d3a690216a30d16b3d3b437a74e24f5513b49d4d89d62a9421cc24344d9b5324b56ab9)
(k 6 10 0x10d17b1909b2e61a26cc58894f8c86f2a26d4cc62c3c2b4de1bd36a33ccb4238be4bd8a858a34d8c5828495370588837d5c264de7b09b4dc8337a8e329d136388870755c88992a6c4352d439c622b5))
(br 77
(br 167
(k 6 10 0xb524425d235124a28c919692527b2d5ac34103574e8da13b2551c6406d244a39fc953a9692d2be85c956b110bd2649d2e4ce13e37d5c4293a254f2675288897231a172b4bc76a7a2569a5ec8d2f21)
(k 7 11 0x21442840963254ed143b67258a82a88a3cb6226d151868898890b16796a1a22d3a36d464a21a9776a443b476d7d2e27a92951ae9e46d24a9d13a2473d2bf273cbb54b2121a888a2a9b2138888a433d92972b5))
(k 6 10 0x56d1462ae485151629510951b68a618ca229d06d256a282a1a27f2d88a445b848d3a7d2458a5c8712dc91b154b21111968a89132543496c452211311125ab947194e89d0fe8c96e264ed62a964337))))
(br 92
(br 90
(br 77
(k 7 9 0xa7c8c57d3b9e91b76a94948ea769234869e4050d9dc1c43896a144350e792facc4fd0e21d7e44521133013f9b4369073f91b07f1d65b074892913f94c1c88a4283cf494a026d27e1b64e4069f0d3b4f29f)
(k 7 10 0xed4c92152a1c909e69f24243521a7a5c2c84a6362449f96c1e767f2c646d0e15b11484be4b52127e9198e9e21c9120241d229f9dcd42467e0873ba957e25c8759c2c4f8634b94a7d8990634fc8c4ca957e21c4ca5c96a7d6727))
(br 144
(k 7 8 0x1746d25a2469b36a647d17e1329b15136afd4a13e610da9959cec52852c953606d4ca957e15e7913d5798457a65672718a9a84d60ec53e8af1664d8fa799e87922291c9c5f8af1e5670b1329b8686118a4da665b4f)
(k 7 11 0x59c3d0543482853d2f5d1294d67e919b64a4ac4b8db2586821a92a05374f18a4186d7dcfc9dc8dda2372509b7dc44316563b97e839f43ee22ad11b7da564ac88bec779f92b3ec95a4a9b9184fca51183bb68a911114d8c207549536a7c45f624e4dc45da166123369675186a6453e22fb428c53b44adda9b3ec0ea62bec95bb6233f25624e995f9f72313227c5597c757d89512b1176c1d232d)))
(br 147
(br 77
(br 90
(k 7 11 0xed3cc445fc8425276c3522122ed889294f4294f2ed0f248a76425f09d14aed90876a9f0d649c49094f2fe172516e434be09dda4eea529f2321a56accf22b6919677f21ac94595b12637acc90c8d3a036c94b7aec445187764c367f01)
(br 144
(k 7 10 0xa0abc4be4b43092bb5221929da6d3ca7c8c5e829a9348cd26d4c8494d26f4eacca88439024c9945f945da4050a18a9ed748090da8d3c1750da8c942fc9f9593b13e95a19234969eed3c837d3cbf3253aa5)
(br 72
(k 6 9 0x113110992fc344cc0488a1b4f202fb0204be3ad3d2eed111a892d08da0a6f3693b51448a6a16b12a276b252f25)
(k 7 12 0x3ec6d133691324aa8c3694f3ed5a53d253ed2b4514a4c9f6769114a8e21daa52f602850de2fe7229e7d97c40a02a8afc80889524bda89bc920ed495055f880a24b137d44444df2d369253ec80a825050115b37c469e0bd3ccdeb3102a5929017d92425d02578475f939202b137888d3c88a026f3ec92bb4f26da288140440afd469d))))
(br 95
(k 7 12 0xe29d1324eacc2f951869519290d80871404c515a8b1054b4c94e95a519b496892c6d8a9f4490d406469120240442cdb254352244440a72a8c644f8da4093b9c887266a21630b446bb254e9014456a0ee4f4ed409fc2750248932c50992d53a1dc9f769c642a5)
(k 7 10 0x10f85890a55db4d222a39114361644602254ad76cfc808459da914a85364a76a44a69db2162a944b84ba7d8a5685f495129191952bec10a3c9c43cb16422329090148519799bd3a05f1326f809543b93e439214e9c56a544c504721a714c92b0f2025e8c50e24aab70f96a141b4358f70f4c905102ad10238c64de9d12a2146d4c87912e23a648c9bd3a214629b49d52c855eb3)))
(br 87
(br 162
(br 89
(k 7 11 0x1b480828a146d90a64249190da4653b159c826cde9d18a4d9b6428123213315283194950245462937258090b24a9b3144d98b3d9090b24a9b889e44a93a5689923292a7479a56162049f2749562984528969b5320c3215e87b0f611d269922a888bd8c92f5ad4110b4c97b4f909bd3a71)
(br 95
(k 6 9 0x8548488a44811323c8ad488ed1e49d0fa1ac5f568ba9140c544e8fa76a9421d3a21d2253cc922a90bb53214b25169588eda8c54ba3248126e3ce9e3164a9129e929dab12323f89162a96726d)
(br 77
(k 6 10 0x223252234f282768949e65e9764a12f31a0490af69e97097a2cf2b4a4a49485cacf319215a4ec043cc95021444c9e4db2fa7c544854153d164543cc853225311455db07)
(k 7 10 0x13d14a4ac64504ed88845a4476a062aad1224e88b628912055a242c59e8488ad36cfc4a9215ea5cc32b1434d4b79084eaad29888611327948453d3330a763202fadd22117353cc544d50e5547994c4488902274c31956911232445190f321a79f412238c550129f213ca2c4a51148bb58b07))))
(br 144
(k 5 7 0x64d3d3613a8106d64a457f1527a958ed0966d5fa944a9324e88b1c445b154ab3)
(k 7 12 0x1db290c31913624a9111913a43c94daa55f89d59ce4264858384ac1e6609d5692b07102628e2b38789b0993895930d444dac4da4ac9b2fc86c1d232d0e25893240824aa79f536b117ea517e4d962a8a64da404c52722956280afc8cad280ace66404c50ed4ea0c628e280ace1e2dc12d6945b141379aa2ced56a0c3253229f7d3264a7692b49464879145034fb4a6c4c8994084d963593253545afd2315)))
(br 144
(k 6 9 0x3bcac8793e4f4ed21f2b41b143b4b516a9d3889f62acc3b4f25a85abb6be2765e4f84e97c9fa7a6c3e8429dc62a05da3b4769926d214ce16b3d8d8831c464b14409da5aa6d3abf)
(br 138
(k 7 10 0x650a25fda417f25248bf20c4ec9673190be419323149b9292524b6d769e45b841d4f459dd8a24b0b3157e91071598b509f5ac95362330f1fd0649443936ed0e2b55fac441c834886d4c8589dcb30e2bf26ddb510fe5b8990771fcf264a2d8a0f24e9ac5a6562046d5fc94b49461e49d5ad3d3701)
(k 6 7 0x1070d40486876b149fa36bf92a449185fce64a2c4818ca74a091b9c8b3162bf928b49c485afc92a6e02b5))))))))
(br 138
(br 89
(br 107
(k 6 8 0x2c47909b91ad5050ad294b50e31999c1c67840a1dda22c459e55a494a890d1950aed58829e0a8112b76ac476c853a1e426c9722dda4e9c56b0b)
(br 87
(k 7 11 0x4644ed8a82cac4c89aa431914a2754ec599c1c22c9929d02204a513aa70136e33b408869b4e222e42998384ed3a81145b486d9891910a6590a65db0b1164286546502389253c8815692129d3a1b50f21693d250d0da85a4e8cc8532f3)
(br 77
(k 7 10 0x1db0b16b0712341d6b010be41c3cbee220da45c1e421214c9db0709da4bece21233ca64fb80c744c9da57525133077981c57eed2421b5333f8582b4da1bca9afc4cb3eaf2b0ad36cfdf613e710e225a719fbec1c57e9fc2d6b312020794097c71494b57985fa04275020a66d5897c8e8b59f8b59a86f13abf27e927127e206be5263a918b515127ebe799ac05f727)
(k 7 12 0x42c811e47d8930f2813b61699090c3cf2c514e41cf35a8492d4797d90f13d33e67073ee3217f3b43c99c1cfb1f64fe0e4c61ef36287919f1119276c84264f3a797e67a1e1324650e6d2d67f311622d57e22d9e22ca717f252d5e62c45f2570f0e240962bf76cee16495332d44fcde4743ccd50efb1321e46d9296a17c6f43e9e03cd167e6f1029f7dbce4ea5))))
(br 134
(k 7 11 0x26c26d02ad20e486162fca726de699153418589024c88b64a6c64a9de691196418bf51848a9c5aa6c458ee838396320ca343c22ca70eeb53fc8e0229c3c97e2d54e7f0a73fc2c5f9964854f1913e29cee20357485165aa6de6a5017cef4f4d9962c4815f8399473b1962d54f4dc8e032714a3890217e579b4b5588af48848a2c0ee6d5887748bb4b5838678ee495625ac8e02d7)
(br 79
(br 149
(k 7 13 0x2951912654e0282c9c5ba4e82b2c244ca2959282a0e294a4a0224e4e917db142c4da4c56a49d1d4882d5db31151294b1368c9489315ad24e2928ed1db491da5aa4e0e0da4c9315a97ccb829052ae93d4c8ec8e029b)
(k 7 13 0x4d9972707d93ad5e609b9dad6470104594ea514e912d5e707098ac41f6021c662b54d8cf3cc988799c481338c5136b1325162c5318d9b4588e2b51014d901939e54a22d1b1f467bb4314c98dc7423671af863b194d918cb0bec579c9d22fb24683919232a714a2949993b2c929234c9275aa6de721))
(k 6 9 0x4193a5ab5c4e9315aafc9d853c7462a94a7a6e470116b4d91d6284d9065396b638585293ad799c1c5a93f4d893a44a509d93a6d96f3))))
(br 144
(br 121
(k 7 11 0x2942949da389da0932f515e38a33070f54f8ee83ae410e42d4757a652a26493ad5722bd3114a4e93d2755f27286a3bd64ab309d09d8cd35075782bb510e29d52d0e761b4b9244858bda8a7aaf98859abca1c2e3a465eaa72162966242e3a14b8b7a84cbd4b9216a59d89f13e990775993e792a29ea2c4f9253ba764ecb)
(br 131
(k 6 9 0x3d45cb5c6badc5ca627ab1449a324758a254a3a9d41a1c6c8e81fe8b51132c55c81fd32c57a8b90f24ea544aadc5c8b94ab169e16b512ddaf23)
(br 122
(k 7 12 0x464b93148c98aa72a64ee321da95a1b5c5e85ea0d8a14a4cc7d511228fadc5294367bb52a27a9f31572264a0aca4cc64ed172c559cac33d2631566276223163619f1151c968cf3c87d4ed04166d7a0a8e99a193113e45a94cf13262ace76cb29e6b9327688b09965a74ed93853a756e2f4659663fa64a7a9c53bb58b23)
(br 127
(br 89
(k 7 13 0x14f193141964ad3ced62c8c4ec9d3d996494cb3b632172529bc5c8f24ea64ed62cac768992195e06fa7a6429a9516474246a9cfd3245cf44f51657d74958af22ca59ebb50a24c874fc4c8e28b5a89ed74a6a3a264979ed3ca697a294999ec94f253c379972b0de2964a76c653b0b)
(k 6 8 0x15f0b0ed52adcb913a3b54a5eb142993f518b791a9c918a5274bd8c85a94f235b8a7254296a68b85b5c26526464a7c2ca55194f16a4ca823169f3d18a22cb55bcae46cb))
(k 7 12 0xef3b4aa94a7a9c5294e2fe9eced0614b434ab5c0e221c3297d033b5287b13a4a8511954b435784651657a64b50959c56a8ca75aeb318a48d961170b1da3b58a48d9659c9c26495a2e9a29ccb8689d43465cf69e102a72cddb3b5290b21662cfc4ed233f98a795c8a70a2c9498a8b433b616b35793b07116a3c93ab7a792776c8c598b33c8bd2cd5e14ab714d1607e103453896e774ec2daf01)))))
(br 134
(k 7 11 0xb329c44a0229d02a50feb928693879a9632b123679a861ff51404ed32e4e1eacb5ba44598cb7f8712642cd3283ac5ae08cacd3245ac5ea1073b87159d45722cc4ad6665bfc56932d7132f52a2b93c82532353adc65a47271053ceb691879a465ba9e0f5148cb47f9ae1675104fd4447d074f9fe76b9a1824d96ff11648b5d6e2025ccacd708b1de46cb0ad8e2ffa88792b29da475180ace4eb5)
(br 149
(br 90
(k 5 8 0x4ee020e325414568a54e8552e6bb01939254c4aec44439720e2ed52c0616b3059c15aebd)
(br 78
(br 89
(k 6 9 0x929014c9074b4e3590811be03450a0c9d3b80a941dd395164a8390b82b5c578de25ca29bd8a2168ca148c899858e26f3d89f65bfc85a764668212a379e622494cb42ca187765c6562f5)
(k 7 10 0x10120277062c8dfe24d237ab2c404cb7f820d62cb7a865a24716baf4828a2c1d5e415ae49d0b415014652d27ea6a47517f8308cf58c64a08b112e67984ed8c8ed08717e828ca2e2351076ceea21da710cf9396e61a0cb5ea95))
(br 150
(k 7 13 0xcb2e4a0b16bab30b3829febd20a247517f8b12326113b54d17517a8ff0b11c6a2f576a54839ae1195453262996b32f4a88d2957f87131572254628ed1c52b417a9e43fd9632c83bb58a3d4ff41458c945b98a0eeb758a2c629071ec975bbb52a91)
(k 6 9 0x2c45ca5ca527cc5105404296166d5998b5d08ca9566ed0cb82a02bd10540525368b70829ff0136b16ba1013bb15da15f0b116b7252c515e2bcb14590b31482adcfb4d10b20ab745ab52a91))))
(br 94
(k 7 11 0xd73fc314a72cd5e405ae40451c65fe85102232b314f075790146480a168cacccb7f91926691addae1c438d0422c6f8cac5ea9d1125999648c82d0c415124eaddaeb502063292bcd66494a8c6501038d44b192834ce4b580a32b37f88329c4951958acdea13b194148c83cc9519a8a82f50551c4b74e9235ac05af53)
(k 7 12 0x29e295db0b131445ea7fb142042c4ed7a9fe958c87f9e6811fe950ff3ceba41cff4aa158b2d1073cd5e6b9fe7a91d85841cf3a29078ea048ea9496a4a18c6f4f65e65bfcf56280e240cee0eaf35ca0a2220c2fa5562f53fe329d1056b9fe405294c616b5)))))))
(br 90
(br 129
(br 107
(br 133
(br 89
(k 5 8 0x80a64a1142731325294519321444ea44a2c3dabc49d2948d25516021ee429d)
(k 7 12 0x3295a0718aa74ad29480a256e2849122280a257e8b07d3a8c94e875889421b56213a57c545253b2115f53caf8aa430d3888b1b4bd11648636750da57ac43d8bd508bd16eac8b7a48b79c9b562193150f238a96429d92858a470d4542f5425246d46caf58c949ec444f4ea4f53b21778aeca52724a2be4e972423c82cc953a45a944f4f24ec8e029b))
(br 128
(br 69
(k 6 11 0x2fc4d954972428abbc2fc6f4d89114183a2a715b9de9d0ef2b935456668916e136c944448cd4b79f94a2dc48a43358389b225de7f1273bcde888919a94a09f2be769b3bc4348d8acd5926b)
(br 77
(k 7 11 0x2f49087515e46ef24e91afc3b8da5e9fc8693d24f0d1b51249c4a52564db4d64346d3f9e421d7e8a94725291a4a435884564a9190d473a8919545bbbcae26a929f4b6a7692c346d24e91a4abd3fcfc454fa27cbd24a6d3f96d49c64cecd6af246928b327b0748e421921b64b3b1de36c8e2a9d)
(k 6 10 0xaf0a53e91a14b270d6ef8687f3bcda16c3b9ee7e1ac7b5793f24a16642a548c3b9df154ea8c4489d4682da34879d84c9542aa249d3d84ec9c4ea341e67a44bbcd6b3)))
(k 7 12 0x14a2dd1659c843884daf4b75088b26d22247270e29b24683ade4329122888b322c51850922bf459fe6a1927f28448942284ff251253f93a714d9de22448dde369129b105488e23f8569de9127b1144a2d6f150895b9471b48690d9492d1dd2b5245b9b50d8a9c4868af48e2aef0fe4b94a2462de7e6d94807f9da76be773bc3f90e6d8ac9536b1)))
(br 87
(br 89
(k 7 12 0x64a653d0872664e21c9f264c9296770d0f2ad2f428a26d73291921e73d5cc2e4242d050795cca6221e68d11ab907b3bd0b3094549cda9913649451ebb0d4f64ea29e602930a5388909c51a4ac6b0a2c04f35f95b0b1269b3c81c68f21404f69d0990d73b80899235722530104da34d2a2c8592ed)
(br 77
(k 7 10 0x9d40495a16a3a02b10bd859da809ec5e9da1b4bd4e89158a5c8897a4448892313499620a2a7d4222d23297682e66b13514a2c8603071221934949642193252d2710fa6d588c92de020fab13b483a7c8d89fadd4795bbc4adde92a224ad2558a026da286d122b116248a4c90a0258b262715)
(k 7 10 0x22a22e0e1229322ddead046d2149a5dde0beed090c05de9383ae48a896a4307454b236845507489fc3e8e2b145838a750113583ac57a8f0998a81acf301529070b3150f3909621ad0b809b526202a29214453b77c1ca287f2c49348c5516bf)))
(br 89
(br 92
(k 6 9 0xa1136469e44dcb41fe7543875479119fc2c11e49cf4ea4367e09377893a4cbb3d1de1ac934dc349aa1a24cb4cee7a24e93aea34f3010758092e21677a1c80a228d9fa5aed)
(k 7 13 0x115242ed10d515352ac044e83a946bf858a29e48b14712586b24ea449265524292a8a9d808934541d49390bb42db0d3c88f2766b4593b0189a6ca0a223be421134d84db25df217683ac440aa75928c97784dc94ef4ec8616ff045c85118583ce17214e89f768711da4e61a891166b12186c4c4e66a9e844b261b271258b852545909c49ca24799da7602a5))
(br 95
(k 7 13 0x769621fe026d27c27e420d67980a8c8d9634b51b4493342c86c0489458ed09f7697c1ac7f244a3011da588858ff3f809b43a9224e41b53a45d64369549180a25361da9f0d64e8fe4988b9e5470152c9c13f369fe024b441cea791fdda2026d202a55191b090c05df071da1e602a549ae452a461128b9988b09f7794b21768a52426d26ca311144a2e16ff)
(br 91
(br 77
(k 7 13 0xb127c9f9164f969485df010fb56d2658886a42710afc8511959f65f2235b7688f858449e4324ae8b2425ea748687717cae85cfe03271de9593e485da4441d5df210ee4597a1d4db2585bfc55d1610776a2a449e47788acbc90a2aef39a768e3b5074552713)
(k 7 11 0x4dc56d6cf68f3ec07eb147826b0113a76a442c90d488e6b145a3e76a50a1404b149844aac83a4cf222494a430729236a43154e87f274b12b48896280a25161db632744a4eead2ac41cfe41c892766626689252196230711e3b8df1556a2d22111405124cd628b0feab52c4c76a16242ed8984492e85a4c48a2dde224b112b4889185891768890eea558a2d1eff))
(k 6 10 0x1011629b2023b448476d15df0152877c043b9deed9f8485de3f83fd167f0110f1fc9a8ff3f46d2d3b93f46d2d2524a5354b6267f4fbb60eb9))))))
(br 89
(br 133
(br 144
(k 6 12 0x93116a727a93a74ed097264932764a4f52b8094e65bfc1e4ed4c9514b84c9d4ed29d164eb5c196ba06926a4ca79e8ff5e93d50ddaaf08da687325d3f0ea519e41748d538f349abe7ab9)
(k 7 11 0x404ff116d714e49abc9d3b49f95e4ad3980964929458885c9af250b995d1602454959df4d2b6626d0ff9294224aff3be2224a893be6224a98a648708d2ca5656abc26479209422c8ee44b5e035d1016b9514c49288998c05febd))
(br 119
(k 6 9 0x2148939a9c5c9236b95e43486c4cf3ad8a74045790eed9d9ac76a028b2ac4f4898084788d359273d5c84cc999ae7a0a51be673d44c05aecb)
(br 147
(k 6 11 0x3cc4f5e6931e64adfe9d035c35721adae436260eed71121ed3aa50a535927211ae5c8a535867295270d658af075b895a4eaba3fd7b3311a6b10d235725050557a4e5701)
(k 7 10 0x25c82a1a3ce4299a9c4850d112bd2429d3992b57c04ed11598a221732b117314542e657398093b2bcff15676c4c2be02b990911485333b492a622e495abe72574aeced1390c068610d80cec95abc65a5629e1a247015eb5c17b01958a1a567329d96ff14e769212461ae570d80ae6a28d))))
(br 101
(br 119
(k 7 11 0x2c499112931269712e45946448a35892622c7313a971124e962a321a932a223e2a90bce4e27b0143676a509ec861629428c4f6569398a46771b602b906313a434cc999cd1e2773345842d6e88a2556217430bd85ccc869323697b234b8a509ea5a89a1c4422a9ca74da266421330111eb186c8d46d7)
(k 7 10 0x51a9602295e72713380b5cb1a269188ac4d3d798931473b44c16e93932a59ec8e0321113799fe2267d1329111a5ba960212358bfc7f9ae44e2a2aab935c4c972265af51919392ab2113b908e35152c04ef0d08b8088f2024853185a8c22e629187344a9dfe116a742c4ae63051432de7e112a72666229e46565234bc05aebd))
(k 7 11 0x5ccc55eef0a745883a9d7a2430b13d539628b77bcc538b70a75bc34bd8982de272110145a370d6b844d6c8a8d744c1444a2cf30ed6bc6c4c55f0b77a8c2951589890c4d16121899e68d107899fd3e48422a98a24e6d72bc399da8ac4c44cf38f84f54b2185a022370d4b5dab9778b1090c1d4e3bcb744c4c404efac9070e6895bb5d7aab))))
(br 138
(br 98
(br 137
(k 7 11 0x1054ec7b122909219da6c90aac3588d184f655ccc9492b598b1558b12a64ed1a914dc944e4795684d4f2ad21e9787999a36020f2a590826d06649b5625245353b414c24e54fa99b420493a99f4ad296326764f89b9c85c4c7354ed05a7a35228b)
(br 162
(k 6 9 0x9326c4faac9589d244f6324798c679499561856733024de66d5292b2fc37a6c4d9f5221e4611664bcf35f8814d9bd3b250fa324da324809e54a1e4c90f27d48832602791923ca043ca455a8b)
(k 7 11 0x58a0230a2c2cc9b9283cd4a8114f52c044ad06b1459b42c48112b80a95170f0a55fa0e23d622b456a2c64a744597e59a3603330fa0f28b52c844188145c11a7d4096e64c9536495374ac4fc1c64a6a26cbf324da204fa5689b46d3d1691)))
(br 100
(k 7 11 0x12b41c1db35465171325626676cde8a8389d24ced89ab48b8469fd164ce0e2744ecce321168d2754213717cfe8b56b5c22e92c2d3a11b2370b36d152622e35a161fc4c9ae766d519211b47f06b9da8c7689956d148591a9145afc8c8a8cec87a4279a4d1a29ef326450937495454cbb616b315a235263f8ed42848676ed45d3a264a7c5c4969e89bb42364a76a7c76a2d229b)
(br 95
(br 107
(k 6 8 0x28437a74244fe3cd05137174ea041c4913f87f5189d59a94081929b536b1116858205e72595907102f31ac8b42e6693)
(k 7 12 0x146588fe7d09d4d8a320e169114211a409fd221174cd069158cd4203334e86d588b1264174fe58a2c1fc6b45906265368148d64518a33689d59a944096228d5aed2164042ea44204fe49ab5164d44dcbc9acac9c88b959e70ba789312651c2c9d9426b2ac41a021b4499f5221fc9356a2e66174489f421693202799fd4a589b4174b34994a26d02888815092b102f38ca764a204929deb11423cab5db45))
(k 7 11 0x45ac49d1da55a8483a56779da1e477a4516ad06d5893a929da9b056a2d2b4781067f56a2e0e0419b563253b5373b1622ad42081309eced10248a2d5a09136ac49d12b4e491588914ec945892f51d22ed4dc4c0fb3b4e841ac4ad49827e9da8e7d36ac436a753612e6610248ab516d7))))
(br 78
(br 89
(br 98
(k 5 10 0x20441471405119986b42e1e24b014468a514a5909bc24a8cd65119991122325a2a4261)
(k 7 9 0xed1323b6730b0ae4d8813587920c495033985a8c2649da04933588f20c40ce617330414de71498799bced40835903192322064b0b4cd144092610149a6c8ba9f0b3782367701768809ae6b1e66bc2d3321085c8446a1725308486568d46443ea249519a2a42711029b3780e321a3a667b2328086b9bcff909ac909027fc2d32bd))
(br 131
(k 6 10 0xda4aca5114640deb71365fbb6522ad298882dc6f94d04990f62f557338cd1458932308ab2526f45e22192bf255db2d2325b93626cbd266b722e45e9ac5899412668b21)
(br 82
(k 6 11 0x106c9122a89254ae0288a428cb141db4d9088d8792348328e1725464858d61ad0ba6c84da21635a8d02bf)
(k 7 12 0xd72fc569459593b42d7e830b73e848c94ff53c80a9e92d14de9b1925e95a1f58a2b5192f4c54187d324bd6b882a2e42e9ea28da5e9bc53e8a7d4d88f35c122ed36a6c4d93e3683eb5c9b90b2422e1374f92a448bc04da244c990b1441936bda69ec1868a47849d15330da3268a326427d264ed77929266908daf32f5ae1ac36925379db45125a28fa76c853697))))
(br 144
(br 98
(k 7 10 0x1565e9fea694d839f45e879a683ca2e0f451fe26e9e2347b4944089727d7a61598559f51783ae43ea2e17eed4094d64883c5cab16645cf44589524c8b3e88b2cd1b4d0a6965de5fbb4f2a525624ea7c94ed4d88b1068d3b54a4acbf0ca296565fa2c53d1a4e41f4a29f3da6e9a07ba69f49b28aa78fa46a2e0e91)
(k 7 11 0x2fc3e97e4da0e5148d59b244c90dbb83be827d10da19de9983ae41aeb94b8d71aec90da1326d49afd4a1e6c92e4368a3b5cc986a65670b17a3241f572934b8791aec904ca9a931acdabf52864c3428b2b649b428af452972648a1c952944d1a935984dd0c5e96e2e449a34bd9ac4c4d9725ed3c368fb4583c044b93d52853d2e9b6489da0cab10242c6b36c057e28b010414690aa2b2566ed))
(br 72
(br 98
(k 7 12 0x29b134a456c444d89b2234f3d90b4acbf26c53cbf26cf34d36c9426e4a41c518890794bb413676917271170f08ba6c4ca1a9e899da44e9b1780841cacbf2169b0f64b9f44197e42d368d3b64a10642d373f06d89d360b391de5f93646c82cac56e4a9b4b9253b43b53656c4c89c5c26d3ea7c44f626c8b27c4d9168bc460f2d)
(k 7 11 0xb92fc4ac9b6497f4d1ae5ca8b0711129b251930d3086d29a56d16530b05c9365fc944d97f053688320a9b216972961a26c5c96e495369711686c1e5ab10932052e2b42b69b33137255b845a168b9b57e20e41d6e7d1325f830a2d6eada2c04899de47889a2d5a4d9114a52d8384e62e4e6162530d77a5c26e5226c9596c1d7241c2052e83a6d92ed))
(k 7 12 0x10250c2c20c86ae52e4f50d52ac425d62c511752836a2e9722eb35c84a51736d758a26c85a1e9718ab35ec041570d529924058aed0649e486985320ef2fe7e24e0eb97693345d0f23287a144a90a16683a548530d441565ccad0f326662e62e76c458a35cbf11622d1e6ba5c479066486d5f8ab22d8a17aab5cc1d632d))))))))))
(br 100
(br 126
(br 89
(br 87
(br 128
(br 144
(k 7 12 0x1032870b2669193350e064fd438592f2ba99c0e571d05f5a9324f52b2567d4584c84f2a84f5a9f4ea628bf5dc9c2564dd754d132492d4fa1f4a562852972959b495849279f576234550aa249f41e64f3e9d4798f3576566d5388cc8c6bc2c85cac8c93695c0cd73b)
(br 95
(k 6 12 0xbb42d1713342c4ad0b48eba932ecb28b3b49986b11a42aee2ea504cdea42d334ae8a853588709ec2eba853aa8424f034cc0eb5d93c2c93a3b2b238939b64649e1a99)
(br 81
(k 6 10 0x6d09da4e9b464aa0c4992868a3cd332bb2342dea751022a82ccecf53a8daa71434de162155d09b466771591897a6c5666e9dc66066b)
(br 151
(k 6 9 0x18a53cec8ca0ebb0b54994e6286f5dcac3d481a6d2622c9b629e42aea89ea1cc47a2c3e5621a99918a2cac476a2a2a6e066b)
(k 7 12 0xf327e9bc0c8ca1e83ccc8cc9c93915838bb29c6b8ccec7988baee661d442aee76117a2a4e5d9be5622f0b13baea8b2b48c3993591ccc4b9d44a5234ad159dad445e1622b1799899bd64622e87a66abbd49490f85a2f4595a14d62173b5144cbd43d65691a2a2570f2670b93a4c858f522f459581f6bb0f9190f12e4fc5cadc8d15999acf33d)))))
(br 98
(k 6 8 0x12f42c449ea5e0a7a8cbe328111729d020aa813ec841b5073be424843be427d2884ec8b77c84f25c40f33ba0c349dbbce2a5)
(br 122
(k 5 10 0xbf888264bea1142bf3ac2c248a342d3d4089aa532f091a567d194d62ecf542a70852fe22bb)
(br 134
(k 6 10 0xb5264712e438c543893b508adc8c58cde6bcac24a433b9e89da567108d28d219da862aa7102509291d6220ea7d2d435e934f2e46ba9e430b13d5293d25e5fa7b410fb214c829f2936c8572bb)
(k 7 10 0xf390a9c9092153ae4909da0ab21538972eca72844ad0b539514f577215cc1c173212b69dcf54e76bbc4c97210e5f9c62a4f4b90fa5cc849089938afd760d7468f35ccbca317640cf45653252879a773d3e89dcf48a95542177511769dcf573215382fd3d234fb2123a4848d3ea0497ae43ae4242a85db19)))))
(br 105
(br 122
(k 7 10 0x8cd45111421852e4c911222a5264f24cc9951c2c3a93241d0f43899c3d1f51887d0443ccc8793d77a64d70113e10da0a22894b843984a09e54a4643c8ef30d0443c0532c50ff47d2e529014c8529330f43aec5090217cc21ad3b22e5e25f0f2ed0e26412e768121d46a7)
(br 92
(br 83
(k 7 12 0x1de8fd2c40490c742532186d3d2f2b11f17d2e39825e430712bb8a2e9492990c369f0b14f9784cd3e4221b2f28697c3c43e5f0743aec2c52e2c6322841746d4bac485897097318be811b4778fc861a10eb528c17caa3b8fa9721e7323e4391f58919519b60225ddf3b)
(br 88
(k 6 10 0x87284464a143946464a691943907949bd2f33099b2cbb439420de794d8870da429bd460bf0147cef256434d652d2f435764350785d3c216324652f2a26f83bac0fc9797e3e77ced2f17)
(k 7 11 0x222518a38c8974465f1f1174650e15baec3d1f51899a5c9923e9b10e27a9726ca38b91f4cd14d7011214386f21536205014c897a42405213cc5c2029ddbe2e20e77b2d3b99a1c1fe872028fa333b998ef4f447ea32f23b218ba0415642994bb1441d0e1bc41d0143ad53623f214044860e80a1d3247d4f3fc7fa1c46507a8a232f0da185021fe874ecfa3fd4f4cc852ebb)))
(br 117
(k 6 8 0x4ba847691f050a153f1758c644a52f465121428ca5d630714a5890a4b9fe2644be5265a5e0e1e440a4213b2fc5d2158a5e3ec5)
(br 127
(k 7 9 0x2647925e42c524307162485da4444c92f2162bbc8f865a1d3b589762427d10e2ee42996282c67697142cb2425884bac676ef76c64588875290b2ec3cac4fa0d6adac45894abb2430b4591f42c43aed6b0d)
(k 7 9 0x5d94e4846d5886148453ac58b1928221d760c28b628ada1d6222a9ea1c30c84b153c3446430cf54e10b195898aef1da2eced8c8bb03cd2e3e6b0e64ad3e27cef50895a04819f56a87808790c2839de52e0241e428725e908ef3ca958b1d)))))
(br 81
(br 128
(br 107
(k 6 9 0x4cc6b08ea534b449338cc7c5386d9d84b99c3c09986d051729e5e26444ad4a78fbcc27733879335f85721e13f3b2d8bf45ccd124ec9bafc9dc3cd703)
(br 122
(k 6 9 0x87a168b08ca3f2342e7e990b39867e8585922535879358fccc1563e48d0b9fa9c9387939839d74409542c902790de529326db69234ed5b0f21ad4acb13244aee822345c9b44fd4b8f9554f17)
(br 92
(k 7 11 0x12716f2f2b70f02263f3b43d6a4ed0f3687729c90a6aa2c7d0f2ad8c8ba6a4cd1f4be3a14e81a0487a3f3514e4bd1f4cc844492140e326d9dd441f68558881308ada672f0612329f9dbed121744ed0244954859f69d9b54f3f22e8f91210f81a24f679)
(k 7 9 0xfb40d61464658557da068907511e895a9452c420a24f2264455413a9bc3a8754cafcaa0f64bcd68526444ad63a9b08fced7622cd61f6872649ac5c9ea921e44f954619a88fd8c97a3f3f86cec4d50d2ac9d12a5))))
(br 122
(k 7 12 0x7dd442e5f711172224b9409421d6230b1514484ca0c45d4acb0658bae4c2bb13526a86a349fa64c247c8bccc9c95ba8c3c16130aa319998fb8fa173f40843a2c23f5d7da173f2329488cbed0b9fa6a27f298695542a714e65820596206b69acf5338b92d48e1a29c216821554f170613ac365220c8743422d068504d165066597279888851035121a29d334098632b1)
(br 134
(k 6 9 0x2d444976550c24496242c82224a147d0b2abfc2ecb144512a5141798f353b5c22490a05763ed6227e611125891942d026d102449554eb9)
(br 140
(k 7 12 0xd71da539543ad02083a09545263b515d94e6ba6430a943acd73686d8e8615284194e6591f32ca76ba043fd1765ac4aa8928a8e8831f74932c65ac47f9aea72aa848b9494fdf60db1706d2067efb5881b465a8c5c40897a06a2fb5d82a86d2067efb538043a8a773f328652aa0454502589b5dab9)
(k 6 10 0x88b5c8e8ed7586114e556ba844096244832a05da11730d451129ced6bae47588bd0497c454a26ceb5081963e102657694f1714fa8a7f0b1125888550ca42c50a23e978da674fd123cc4572fb)))))
(br 93
(br 69
(k 7 12 0x12f18b190999797f010b18ca1a23afb434588de264898ec065e4055d23226602551331d5fa6c628610cb309ad212c63244481c84b143c2c6772f868475128ca5649d3bb99230611fcecd72f10e56c979632b9dc3e02a50714c890962a565871224550492d67a589f49ea4258a961aff1114061e23261444ff2b680c3d0e202995f889093309f562f5)
(br 150
(k 7 12 0x107162908b12929ec860eb924217e8bd045cc860ec50a7314b997836d4453c443154a5c984264a7629591bc855ca050e264a55f84b840b2d3eeb26ca509736ae5620c2a518a588992948530ae64319044a9cb5242997f848532ff13da096290ced4a21d110dab10a53096a1b44ee9e614cc85730d029e6a22e86a6489a09acc21419aa1562f5)
(br 168
(br 122
(k 5 7 0x4291a18513170a53eca25753530a1c46afc4d49aae50a4d512b1)
(br 92
(k 7 10 0x9714e8112e5252f8c91743c9d9372f809ac4293210135a64c24bc8f9fe339ad032107fcde328f844c06567d92b4ecff8391720719117a7a5efb1e67d95d99c7c99a770733a1c22e814f92612f4b89aa053f173b60e27df6b1)
(k 7 12 0x83a94102fb438990d66522458955fe040bed0e65242408e28d03ed32872aa243ecaa1f65544ac5d61845fa922fcda712254b1912f9591225efb4c897a2536224ac86b9e846a9c8797887cf52f44ced4b010c27f897955d64d8bf121309497da1c2063290bfc90949103192426143bad3208918cac8b99c610959850e6d0614cc854ac5)))
(br 51
(br 177
(k 7 12 0x119759ea205110c540c8491a2e8fa0e99a76b15ca7c21cbf4292f2fd121d47d58a6c5c89dc647da0e86d0462973211079791d51426d6a44cee3f0143901474f55fa648fa5e1178c9ea86d044d63e4d5335f83f97c0521be90720e0fe032f030a1e025889990c7e76a5)
(k 7 10 0x1724750e75cdd2714a3cd72465d72f1213154a5c9ea49121474eb9b84b9f443a045fa664e3cd014344cbee5e5f1f65f90725e9096319759d48ca424845c88752937071324dc365e46483a3287232b14853f3b))
(k 6 11 0x2254b0d14a4dc04a09418684ca06322bea2945a5c7c86a4e205358ecbe028709918aa5a087aa6444a4ea580afc8f89f94845e6e658815ca7c9326e3212643a949b8089b24deab1)))))
(br 99
(br 122
(k 6 9 0x75c5cfb1428fa4c444f22857f0b22e858550d6732165606b97cad16097a2d4b35c5d4b010793e842a0ca510a3c8ad97d012aa5e2e10677a02f30fa2b90643e032b42d1622c83295f6b1)
(br 128
(k 6 10 0x12f2fc256873e9324bd6b3f1128b08f3bd261d532790fb7784ca8293079a4a24aa15479bbd16a50f61321ad425595852caaa8a24a17d835a149912f448fab54d8551f6ef1329310e5448b8b9ad4b1d)
(k 7 10 0xeb2b6a508fbad62a1142ef11f5f88a954ef3ad26132ff3adda116a13ac9588b1b5f622cfb77a95631917e2d526285114491542c778ef45ac4a081f67143d7c6d58ced4a47c5fa430b0fa4ac52d6d0b45ac5ff0d)))
(br 90
(br 128
(br 107
(k 6 9 0x4393253c3c42d219991f4852f0d643ccea210ecb9fa5c879277990f85a2c9489f8e91d2528ed2c8b4387922e4303)
(k 7 9 0x4ccb2a71ac9a8339166b9ec3c2b3354388b35c0c52e6a1e43599e7a10e4fca5218193548490cfd2eb913f19ca526e4211277a94378ea49a6cf24ac7325ca08939e9124d99c8b43c9c11295cbc95a1c9b4592126644a0e4cc8b4fe56874b8102499f517211321bd364f9e43c92b26e7e45a1e071d))
(k 7 10 0x7d9df2720e77bfc529117da0eeb10fa083be1e75a9622d712124244a964e2430b29dfe47c88a430b07145a9daf0d14e24d0b29c87a5e9ebb5023bc389031f41c35e3e4f49ea05de83c3c25c938fbaea226c97087ca4f243a4ca78895140c3e93d40a9e42b9))
(br 122
(k 6 9 0x4ac07925e558bd45131f23e444f30b282079a0c5d02c504098632889119a8852245ccd48ca049a9e62eb1)
(k 7 11 0x28488ae46b9423b41e62290b5d721e421c5c9e62e4cd44256b9257298bac445c995cc858b1f121155420f24bcaa36ca4cb629511e4b10ce3c88b9e58a4a51758c85730711f24ced3150e1126d1268152476ae4309492e502c59796d106c50557686d12f36cb62eb9588629f42042aa658a58ae64319))))))))
(br 99
(br 95
(br 122
(k 4 5 0x1f67b0bb28df646c80c5de6a5)
(br 127
(k 4 6 0x2064ad032424cc8d771921610ea5265770d)
(k 7 11 0x499c4b17991581c649592b8588acdd2f4ae070109d486322661a276024043e9f69d02abee924ca247dc55421370314258a2e13276c8e030b5785d9f7191de2fc344ca2e2645d97df7010993f885a6526a152c9c2249b206af03d912a34d84dc0d5e9920640e2e10b8fa8d322564dc0d2326aa37da96020931329b80c0c52c2c1154ed242147f2260691c053651bed431d)))
(k 7 11 0x1da40e02af21a243032071d80ad429576f511f404f7699d61eeeb5790b26e0be4795e8b95bcc47906eb58869894bd4d345ac5de3acf71154da8c4e477a73199d8a57a8553dc8f22c4e9028375ac5f6a1))
(br 119
(br 105
(br 88
(k 7 10 0x5843fcf58b2113653c644d91b4ac9b5091b4ad8a25c4b91941a8427e46528a714d2ec50be4ba6e76af07da789124d5e4ec531ac8da761b436d3cd7174b8a5102974d8226767f13b36a0e910da0db2945e9e2568d98e769753ae49ea7247e2226cc520ea12e64210e9dd048b0979dbb632ff)
(br 92
(k 7 10 0x9b13294a4c0f6932466b578839fc892429911a4ca0e44ad53621d3d266123999ae9e9dc852f01048532a14b89e93b909f55ec50f33993627a973584a52f2b26c48d3612f014a6574f04d974634b94b3b9095952c39a96351114056a48a24a51290d6a1d4636959214067612c6ba59b50ea7)
(k 7 10 0xac8a14ec8b90a1c9714b488a5a0e873692ef506143a7a8884f50f3b90a9426dfe47e1a2429b80ad48d91b6290d16a4c9026b0a52c8e240a9c4091152b167a2064bc042950143676a70359f6024ed4e1cd0325ddaa10ed166369593925d039db1642af)))
(br 87
(br 121
(k 7 9 0x404c50a7314e24091709b8b9e6033d13a27a86a333b5387f12327a9c50937271364ce76d780c844668a314a70da938d8594d91b3dafc8c8b929cc58d881cac8c8a79ec6d061649396a5f0a740a5d3631490c04f51eb0d0a18192e9c8a193c6449c974d8a562cf516b1)
(k 6 8 0x12990962b924276b1483a568dafc2c5422c4ed13250c057e14a651224ed4b2b12b53ca6b12fd8a8b13a1f46b1074cafe02485da464508b586a5c76c1d629b))
(k 6 9 0x26c3ce020978fc3449de648607014db5c445fe505116b84d88b52ac61a3b57208b1445890e8993a6c49ce6474d70ae999272745a944748b4388190a5e02cb)))
(br 79
(br 101
(br 93
(br 144
(k 6 9 0xc2a51221166d1fe9d9954b0d23a1654b011074893b10f1952b1449cff86927809f4405074666620e534662eb9)
(br 134
(k 6 8 0x10730bd441c6d3eac4409f6b90a230a7645d3b2987117e5190e6108b36ac632a51418a883bd47dc9e5291)
(k 7 11 0x8388da45f6b914641d7e9e888ccd0758bd48ea4e87a3e47cfb8a9338389b2e48ebb64701145ae9da69852c65012661f5dab95f87f9d652c6501266f52e45c929445ea809f5632b202698a52e43e93aeb1d669a1e7a4cc7aa4f235f919233270898cbac40922544dab92461f45399bd562089528a8a25d71908952c044291a48912f51224651248ceb40ae54717)))
(k 7 11 0x4ecf41f52676a332123e41d1f909da45c933b52eb90449b5338fa0e22f2907f99c45ea4eac41b54a808529d7174488ba25ea0898ba957e40448e03210811e489808eb2948093949e326d58c5c808a51b5621012026d27cd512fb202202890eb32a04918bbb572a313b5288da950e3fceb1e56e23f0d0c536c6486bfc509178cbad62d3))
(br 105
(k 6 11 0x8709592314b2b5dbdd4ef50af10607f8f83f986333b53a94ba4ac4daec2331b52a9d0e10d4ad4a4adeaa77b80fea71061f6431f06d53c654b3b21a8fbfd62c5)
(br 93
(br 95
(br 92
(k 6 8 0x48c6c36a24a69330c27dc0d0e27a49113518ba941b632769332cea89b652044d3ea26d8b951405214cc8c267219682fa45218d91f2529abeea248d0326a90ccccf07)
(k 7 10 0x206246928fb149194b1914a22a9197d230d24652c0440d2211240d22fba4a4214a718c8959f7031129b13340ce244a96031d12141d8a2472b0c58ac0e321332340e1aff08ca93274cd1b2668dc5d4a46d33839170469326186c6646f5))
(br 92
(br 131
(k 6 8 0x12b1198dd0d332864d9f70326a8c8868db173ec14e668d9f652b110348d323aeba48d03a79233ae2e14e6721)
(k 7 11 0x1038ba9490963233ac436862034d99935435213de46a70a8bdcb17a8c505552a466b2bca288929bde022033d2c48d95f21202b8bde1b2b1462c4b1c841ae86f72431b0d690cce9a45dd6266b10d6a322ef791c7c8885f8c889a88a8a254608ba6a89a8a8cce294a8a8cb18d9294e50d0eb94cadeefb))
(k 7 11 0x21c44922b108391599a1cf71338b90e03f90c8c9ea43333de76a58084d666266473d1174d646f77aa9c308e257830a232b7f90d7a8fb4ac7dd4c8691d4f657431f620e52cad4f334391f246fb1221ea529dc9194aa7a091d296032b7b91f09b9191952a0f3709d9854b011078e83fec30748821e333b52a9e42c5)))
(br 117
(k 6 9 0x15ef50b13b60e2c4f726aa37d9171630757ae4276920ed90c64f55796a2448ba8c2bc839f67928e5293040922a38bbb572d7)
(br 125
(k 6 10 0xb92061ee7e4ce2b016bad4529228090d3d45ba242fe7e2fcb58a8b74488bafd4b016b8910ed24cca5fcfc2456f2313b80962a51274356e4050d1119fa37356b8d74ecb781a2572a3)
(k 7 10 0x47c7a8895cafc434f541848a22bf448ed5cb5c06b2c5370141d5e26d072568387d455074dac58a4057e2751513745a2ec51164dc0413b35a6e02b508b2dd1211315869720b9a8d2c2953f5ccec5f855295128b80a8daf03))))))
(br 129
(br 95
(br 93
(k 7 10 0x28c9d2e44e880becbe404c5a8a94519518398a2e43e98aa52822e642af0af49ac632146ff2e44cabe1a224b90b4956c64e8c5a8a945293a46932af809b41128aa6c8aabe3211548abe1a1129b10d4cabe028b)
(k 7 12 0x2030b1ac1624c9ae3286862d750b1ae029311b2c4c5237158c90b1625092315869231436b0d72f80a2c0b944ca43fd43158c8d72e47f923a7c2c6bc561a15e6ba2c5c893bec4dca0a9b334d4aa8b6ba24184fb0ca44a2c996b9726d1513586b35cfb3ba9602a3))
(br 107
(k 7 12 0xb7090c543cd1622cff014dad442d158694224d724ec2e5d733137170a545e32958a59ba2d8a24c9b0751ae768b80abc1f68910645542af8c85796a44c561a5c87b11689116475153ec1dc328aa8b9f9fc94c3d12b51294d61e4ec7b232224dafb9fae42d4f64d8a145abe02a3)
(br 98
(k 7 9 0x83ae42062e232ff58a6c4860e7dadc26c88a94a8badf68383b8309ad16a510a4e86b45907455029b80895a0e9d0ee1de5683a94405078b9da13a489dc52a2e9e9b90aec116b18c890ccc276a590888d3d628b95890bb5171224869e8ca024644bc05628b4d893103011264dac4137175cc860eaf)
(k 7 11 0x1d6a30af28e16588af2643bad5762ec91abc14a775d95f2b07f4bd764fd4f698ed57a6e0209b80962d31da264ed49890a5249bac9b58abc13276d650e1f4eb132af0992f95f4f908a1c5ced122499f562bb8383fa8c9784dcbc102eba8a8cb13faedf6b9))))
(br 134
(br 69
(br 107
(k 6 9 0x3ec53b2c8aa0246d4ef31159097e1063892f809e485a2a2454e80c85e6af0b524479a3689538a58bf224a593bec9fbce0217efb0bf48c6c8091b57bce2aa3)
(br 122
(k 6 9 0x48a9ccb142bf14e1d453d2f291224094339858b11629b25e85a56a779abc5089110e799854a29d6ed30a5308a72950e2bc7fb2c87a9dee123235f8bf32d62bb)
(k 7 12 0x9b119309ee1850e4e430c65621ee3f90a9c448c23dc48a4280cbc53c3d8abb1ee34d4e27ad33dd1e2568cac49eb161ecb0a55d8456af2b7991509b48aec298b14d90b29cf795bcd8aaf13626d7614abb7d82260248a8c8d8a3456164dd0191abd7e2fc0fab152ad42fe2a126bf488b152a8d97270a748d4616248933235d8b511551a9c8aa464552351852c55a6b111551858ceda6f72465388752aed96ff)))
(br 59
(br 105
(k 7 11 0x2d4c5176284518c57ba454ef50f74b81748c9b53b58a5c0fe799e85d58a6c9da8e2e40444a8d6a465290879fa471112244891484da42d2323280c5c5086d58ca491a53214bd3c234da449210dab14bced4eb9)
(br 93
(k 7 9 0xf71eecb1ee0c24b922f753b141eea5628a55fc9c1ee615288fa8c52afcad887b2d4658d4ef7488612823a8fa9158bd45f848ced464ecce28ca5146912c69d92191a9c88a42b5968a329c93890cae9e2349cd6e76972229c92f90a95eeb9)
(k 6 9 0xd70a558849ac61e277214b84b94a937bb2c7a88fa2eb96b89fa9c7a899939febf858bf12f1124c94b2780b5df624c750dab1122b90798a92eb511524e9d985ee4ee0243c4890f3b58a9596a3)))
(br 87
(k 7 12 0x10b26c7b97641d17588859774f2432b26e02b91e6122bb20ed31159ca8242cd33ccde9b8bb141a6551e669976910f34fd2390c067634c3dd762573b45da679a5c4ae432310b90c1d722b7234ad194e5eaa7049c861631485a029716a48c55e6d7)
(k 7 12 0x9e9ee3de02b913f79b5d2ecb11b48d4e3d4b97d845d732325d9646c3ce7f1f05ccfde61733f7dc047d8fb46d6b156ba8c658488a0a449762a9dea112b5090c2d2321c91bce9e2732b20290c8c4ac9b90cfe76a712e25d3d8ca03175cb4c26d96122a714ecb7f87f91726c34e432ba786109da9def39406b697202264a790c8c21c9990c1d72bb))))
(br 139
(br 64
(br 87
(k 7 11 0x9724234d63230975ca7a47897ae4919a679cf536eb1762e58a4784568af322a4bb4c53e46bb53879c542e56251c8d37010f34b91913d4dc06461064db15d6f50e6908837582c521a1ae49e972c55d8a9a7ac513d8096229c9b62ae5a707146203157988cbb49cb152109b3189b799073d28dd6d7)
(br 93
(k 7 10 0x13334c9b8a843d8cd383c0428e3e4891f4d828e3f1975b2c2031541d3a20ea7489214bd274d8831363ccee41c7c4d9066f75b145894628c9b808a31eea743c80a3e2c5f67f918a793d485ee316a3012a28ca471f4b84d9471f03fa3f39519ee26ca31467fa8bedd604ce3f5180a1c26ea2b104bb4e9e75c860eb9)
(br 105
(k 7 11 0x2c5d6cb0914186f1fc8fa5d361371525f0753b145392f3cd214d89b1129765875ac462a6ca70eb26ccb62a5e321d6b126c42e9ea78389d9fc73276658cb91a8c3990a9b28aa7890a7a9ad3e161471f9d88fa8d96242c52431f4da5e02b9)
(k 7 11 0x22602232ed1357dc04405f68916d5851f465daeb5ca8c1ee975c847bad623d41bc8f47e3223deaeb23e3ad623ec4b5d69fc65da1d6653ecf57b891d44f70c33f80ae546146d708fbb48951ae44b946112a35c85267ea36bc056acb))))
(br 122
(k 6 8 0x1334788791e8951ac480922bf14e858c526c29602d714a4ba9de63dcb126c4b90ac518ad775abc3dc65c3d4a122a7578fb14acb588809b57ebb)
(k 7 11 0x3cd8aaf1ae2ed4a0d751afd422fcbb62bec5289b29c23dd6cb58825c85509622c5e6c5578578614854ac532d760af91aed7f190a36594e5f88ead4a734c97aec4548993953225235dafd3624ea326628d339d95b93ad49d996524873dc6b2472162aed4a0a55393348d7ebb13653bcd5e2247d93365835a95e622435a9546b50a579abdaf01)))
(k 7 10 0x658af32dd6c505890ea76989babdd61233eaed7e0d350bfceb0eb4ed8aa5658cb22af30fa4555eeb6bc643e94211f4f6289f91f233dd9642c528faf3176c5578bb091abe16bf0c516a8f52b2e4e2564daec9193f29616a725629646cb246bf8e927266af42daf01))))))))
(br 138
(br 134
(br 72
(br 99
(k 6 10 0x83112a33dc818af3f8fb938fb4d84fd4b79cc4acce42be4a8b8a37dd26161470b1f69b448519270b3ed03216f310b499364588d22c9b7dc4d42bf)
(br 93
(k 7 12 0xa33dcff26229c79cc66a40cf305f29c7779cc44d90341916ff858f73ee4e26c7fc2c7dc9d12bf1fe1ef215264e49cff25e7bcc4e2cb1e62fd218188329c92c0c53bcd5e12b57a0cbf32ca9a9c2fd5e4d8870eef72fd4ef39887dbde4e246a740c7da4681a7dfec5)
(k 7 11 0x31b2c8584f91650a3422e267dadc3ccee44d170bb88ff16f1381afc26dae1c4265497b9dd96b5045a16650e29b818f323685a2c858994d95f4d50b45943035f91b45d411ec44c53a7853d0653cc6568b0714990627d3607e79d3d292ba4ee4b2145c0d8aaf)))
(br 90
(br 107
(k 6 9 0x80a2c80a4e4051ab311e4b852c0516cb052916872350b598468fe505015ba254601fe775992c041fcf3210e2404713bac53703)
(br 101
(k 6 10 0xd311a22c2cda68723546568874cbfc41c2b8feff69898c0491932ff45a6c1e6022ec5dacce2126770793bc045d9667193a1625e7fa2d3606b32a2da6a5)
(k 7 13 0x519ef311fe4d8f3528f357810f5f89cc5a7011464381e5a7014d869897d66270157ab42bd13526021c48d49c3594ed324e859a649cd343bfc20855d2f209e6022ae2ee5f0138a6c48482408e21ac56d2f56937132ae79a5f2b80abeb23fd213489b07fa1ce2d3176859a7211494d53d468359c537015290126a63946fb1167f98e26d5f131fe57c2c4086b1fe83a1ce210eff44b4e62b3)))
(br 99
(k 7 11 0x49cd3093c4d0e11358a2d4afb0ff4484ca1caf294e21f645917529332734e0212e29e691c4ad45bfc43916a558acc265fe234992c55e0875d9263fcc4b10ff0152afc5f88b12f50b4d662b423546bf08ca8df68588595469458adcbca3116a169acdfe34c50842e2680a64a1acafc2355a4c90b50acd5e1165192780ab4217134988923546bf24e3ed0b7f8f33fd014590157856d0eff69acd4a61)
(br 105
(br 82
(k 6 8 0x538a7309969f2264846153826e433b819e6284652b45dbfc2ee4298bcd968b08b9d86f22d0e4ec2ecde2c4c245a1e06b3)
(k 7 11 0x32c76acc6296b28e02a709f5881b50e4fac4a16589712e3b5468d09d9b52e51ac4a1598658b159a8ced56bfc12546c056622c9f2ccc55883fd621bc8b80a8c22e027f56a6c14e8122e5391a6d628ed18489a7c8b94e6d5693121e51c04309da53c8487892c0546ad07694f4b9088351a8566af))
(br 93
(br 82
(k 7 11 0x8918b411276588b62c842648b08b97bfd361632996643c7f45ced8a1dcbf13e43d16cb276b393c042c4a596229c99979c5663cc53ced0b2572714e459e67dc659613253c843fac49da4f015f87b9e73122e53916439697b8515f93b3cc043dd161ee5153c858a6d)
(k 7 9 0x27ca706f59a645f89f264b1658992c527598fb62a1c908a4c5cfb03fc8d2faca66022c462d041fc3fa664649df70111a62c85fe9b0539b4b12021e731404da995f898a9c79628809e480a424047136a6566af))
(br 87
(k 7 10 0x3b458a4238a2c4d4285171b1590df31409430b5fa8c44d16117134ad4e07b36a9c14f31147b4c06562826d89a2d8a4d4c52630b1fd7ef308b6b90151845b148098ab3878bf216b3116c59090f28c44d16c51163f946bf0ad499462b4a545b5c80a6a62a324650b14ac59091929f0b51accc21ae242a5106b1a7b141468b4694a42d32bf29e7688b5290b4cacc808a5a0ab4db03)
(k 4 5 0xed42d96ff093a2d5a23503276369fd7ea5)))))))
(br 128
(br 99
(br 86
(k 7 10 0x146fb2067984ca74b52569389d9aa2e261fc8c8a39382ac4e6a9d2323f8a322e4e6d7da1c5994644d1628cb324e3fa2cdaa506145a060f6bf117137986b0d7136986d2d4d316a6b59abc2266b3893d4bd133a9130ff1ff1340bed3a9b)
(k 7 12 0x7fa740893fc8f89a7536b71fe93869bfc9b132af136a5428a52bc89a6c4db4d6a44c5abfc4da94ba3fcaf294da1424495e632dc10e8550b4c439f62566b2262e4c8895aa6e3ab31173ec5987f7d9854a294ba0a55dc9c5d9f67f1038b90344d32207517da6e3a0a8acd32871274cabc3f9191fd51a6a94da226fb1fe93aec4386b23c35a2546498fea514679abc819162269199c8f0593a902a37da6d3abf))
(br 129
(br 107
(k 6 9 0xc52cc1854653e42832669d8da4e9ac929ec4ea6c368791424da8c51afd1a8b045add4624a9aa35660d7250b23887f3c88b44c743ba7536b5)
(br 87
(br 89
(k 7 11 0x464d331479ad64ae5e4cc79cad2fb688c9664a2fd8a53492d745196b6d08b264dabb0f65fb16761163dcce268d0c51a6629ae964ad7e1366b9789b314629366b9d9414cca0a6a6126ab589ab48b96a0ad24cf2b54d8992d5a615b3345d8b1d)
(k 7 10 0x1166112f30a0e4d8d326d35899ac5d9164acbb22e32116ad1469d1b4d626c56a2d42bf1e63092f4ee4a0d65faec5fa0c236429b8b84d84d9e6265fa341fd3343cf2ad25e7981fa7699d349dcbe265f9b516c5))
(k 7 10 0xbf2ccd31662d5a71315a25eb35a9132cc4adf65992f22ea7c849962aec0f36d59ad63a9b0fb5188d06b44eda8ea6d662343dc79276766b3ec21c9f2fd1a26e3ab309586ba7a2cda22d3a484484ee798eb1576a5)))
(br 89
(br 105
(k 7 11 0x10711283cd4a0a6b3d2424ccdb4d09a429073694241d6b1d17624347899132c6764944495b33348265773b20f3343bfc4c917265460ad7fa2d2545c13642993c83594659107b69049888d224afa4e7f9d4833d1133aab435c756a9b051c5d0a47495861839b5324f4264d71d5a84129cbb123ad94689a6c3cad647cac21e6289c1d1a184b51134da96629e45aa8c4b85a8c2814c9ad5aaf)
(br 93
(br 142
(k 5 7 0x16a71089438555286d1c44d4cc9c4c89ea5e715aa6c264f2c5)
(br 70
(k 7 11 0x1354bc4f67ea886f2fec7171174bec6f32667d845cf4bf8b9e7272a23c90f4589fb154e1e4978f36d1078793f3d5acec27d6a2648b3ec4592f28e7eb5988799e4799bc9f25e1bd46bf93a6ca891622cf228c999194f5f687136839e67e48d3390bfc6284ce0e1665641d2b629b50e45d332668b98a6d5f829b14f2af)
(k 5 8 0x994da9421d4a214891e536b5093abe529e43c8e2b54d9748c95e528ff12b45ced8a6d)))
(k 5 8 0x438976b95f3d2b457843cd54a26aaf569c47f9ae2da4cd079ecec4595135c5d4a44c3ccad5e8d)))
(br 79
(k 7 12 0xa57dbdc529f62964613aa5998ff2461e4538d69d998a37da947da469b5f8a32764ee6a8c9313ee4ea52629b6591d15e45c9d9ff4d529b47f8ee48c9a8ff5fa433335a758abb113162cb09d13b1353b150e13389b155e1e456ad536d3)
(br 139
(k 7 10 0x4ac2b4c595a2d5e18aa565bdc3199653899a758a0fc7f08993b2c919e65447995b154a1ee8d2744688d45afc1eea72fd1a20d3ac55787923e7d9233cd8a9d17e989f61e72f2fd2162a2d36bb0a120e815386f1fc5894523e7928c7f56a05361e6a71e69b2568ec1d5ed3)
(k 6 10 0x1aecb17e2568d7985fa846531596f70f3988ff295312c931658ff475315f89b2bc246998fd3a4c8f2a562aec16a9923292a75fe4754e5098a194a131536d3))))))
(br 118
(br 140
(k 7 10 0x6597ea1030ac5d63adfe16256a8c75aedf69f15e19421cca8d21413e6542ac5fe2422848751bfda609910aa190bfc234b15d8569855f0716247d46fb75acc2ec51c2dfe26c225fea32c451ab44dafdf6c7)
(k 7 14 0x11341ca35fc0c899ae04e95e870c6799abae0ead08da0e9f13ecb1358991328c9ac1daeb7758cb5a9a628c8513685ad4d3598bf6385b95e2bd0b59bac4f8ff59b4c7b95e91508d7038cbd67071662cd8e51becf7057c1d0b34d671356cc416ecb15ed70a38bab49096e85acdd6698bf3ee061d64dab44dafd8f25))
(br 125
(k 7 10 0xa340e3af708196643c741e67aff448a52442466a59a1c43bfd8abb1465888ba7d96206b75088b831adccb9aa7d5a13da8a241b512bb1e4b11364689b2363ea359bac3fc36cc51d4488ea257e1847f9d68d0b73190f1d136439497f9d69d508a526c92bfc3690692bad5ac7)
(k 7 12 0x2ccd31a6f71a6459667bb2c12145b142fd1a2bc4da8cb556c9606d713f18b3308799b4d662dcb113d5896ad72b45a88b9e4612d67a34caf21542087a4ad55a29452ad421d4a7992acdd62d449566eb0b592b5c6bb160707)))))
(br 90
(br 128
(br 129
(br 107
(k 7 11 0x12e44a2c4fcfe21e4d47d8ff279fc343fc7512a321a4b94613b90bbc7741cd63bc77c7451d7512b327e92a3a2bab4c9411671226d31d21a0ff3b8e90d1663dd764a79a588b06b59abd4626a1de4a9d4356241cb31ec1fcaf9dc34458ff1d1163da76429b)
(br 89
(br 144
(k 6 11 0x4f9f40b28b58d0d469dea512e27cf2b92764753b3588d3da0e4ed1d24aa2a3435c2e56af0875c88e9ad5e4fb4c3a8f21f5161ed5e234751e45d9f5a62773513b5c8fb5d0aaae4eb0d3b70e9b)
(br 137
(k 6 8 0x49a829b978afa6c9f2be530d25697a7669c749391a69855234d33b81f4f29303ccbcafb69ad36136750794d89b579a66b06157a4d5b45)
(br 162
(k 7 10 0x1dc4fae49b125468fa8e84d9ad5aaf15e2b6224d5433be1e8e92749476cac49ce26993677c76b2872565682aa5d722348ecad4a126ad4ac6b5791d17635db5372f0b93b835abd5a0eb3f0ea35abd36a3)
(k 7 11 0x9f4694a15a6b57c9417c7926cef34d0e518a31d4519ad5f5d13b869752bd461f61e4874dc365f270935789f4d817cf29b34cef4393f2bd462769b02ecf26f24d372f2161e4894da8c9592b4ec95a0f3f4bd361e49f698aaa932f77a1ed31d))))
(k 7 11 0x4be8b111590af9d9f6baa2c950d25f1d23a25d2341cfa4bc97294b786c844392f13e6394631e5f1d44d36474a33bd0721a3e9073bc9b1ae3b695155ead08d18d2e27f434f83ca7e7f27e7ba7df64860e11a7721a4853e794d90710790bbc908839e53e9b57835abc4760e931073ba6da6b9)))
(br 123
(k 7 11 0xc72bc868b723c9f89b4c7d917435e629695a6287698ff1e6a55da9c063959dc4f4f35393e0539594f433ce1a8d5d8a3089518a5cc54f0d69ae4528939a699c7498c4cfa063262d38ea1c5192eb92962e28cd313251bfcb91135392614f2b2b4b4a427743973310a19fc8d5ca5c97a569392790a961acb)
(br 135
(br 89
(br 144
(k 7 11 0x13b45c95d144ad166990b57c94579ae1a695c95722867715f2b41cfb5d2869d8b0c9d43276a1b4cee49cd395c3443885927271355e1aca76b8993bc43a2e8d52885bbc1ccbb9f8f21645f57a344cb4d7257d072bc5395e633bc45a7e4c5273fcd7ba95f0b14553b4cfb3d0d37f95e42daeed)
(br 168
(k 6 9 0x12f3ba5622e81928a31074be56879aa345194535ab4ed0d609b2b4380d6393885da1c9d9ac9b355285f174189ac65bbc3c8ba2bcd70b05d51b4d733d)
(k 7 13 0x1dc97a261acf32b12f1e4d344cee2bcd325e89cd5310bb97a2624c40aec6b3cdb6568d0d33b8ff2e656ed14349c28cf257a86abc2c35976d33bcb23bc939a685cac579a71740cf48989ac4d0e24c6b1855ead0ad216699f55e2bc8b6b85dae4568d62572749abcd73c82beff2bd1a126af93cac276a75cb4d0e50d0b1a6870759e86b56abc4692750d12d713b0ee35912cb69ae5475d)))
(k 7 10 0x53abcb92265c90b5390d6ba8c8693d4349ea1b219d8988fb21435fe2a2a70ef0d0ee538358a68d9583ccd52183a7d72bb0a349d5e48477abd4e146a724228cef0d12635bbd72d31134fd233e869a8c46a942243698c8d51b5e2e28c1dd2734d46b909791946d70997f89727e995c9232ddae2354b218689325c48d16399514852e49a942751e459214bb5ddecb))
(br 105
(br 144
(br 89
(k 7 12 0xb909eced72a72643a8fa9b1272ed367f849e4a27725aea3449d1b3d14e4dc35720d69b3edc493a3e5790b57caf3bd7242d334ecbb7f8998e94c5793626c85cf48fd757244d1f3e88fa6cd62e473027d2d728d2ba22e967d5388f932b93fc3c91f3ea6d77451324393d57826a6536ed)
(k 7 10 0x3c8752747d28c8c9187d98a3b070bb4c5074381fe4683a74fa2472707f2ee46839dc91a2d36cb12b8e88995e811132f9f6621d4468ea1ad02af09b3f9f64626c8744d1d83a9c4d8a71ec5f4fcc38ff2341d0224c9d94b83a9c2fa6ddeb9))
(k 7 9 0x11e4fc4c89abc4593e1e58e9b01e5361d489519de1ab905ca8c1ecee9b86b2c2e49b91886a6d122250e0be44a6d62ef15e1d51f2ed362649f28e434ea5da6e7a434891febb43949293458989b15457a7a26d5b4527a86ae426cb947843a7b0d7fa2546b3))
(k 6 9 0x24d232262167d265fe13444e96134ab9f61623b2795a4d5e07da2c2c9ebbd4a1642bcb2769d4991e4574bb1aca23c9f536b3)))))
(br 134
(br 123
(k 7 13 0x8f5bc4c89a9c51840a1c9729c4c6569f038cc6567712b3bc9c1bd4e3bc2d760eea311298931176893ba9da6b90a728dfe28d7215a8714353932ff244f628c7d0fa1c5161a6a7264a33b92756a1c4792651ae43e893a2e562ecee919883ba44505219593b49ceeb94b8650b19891349e22909dd4acb)
(br 129
(k 7 12 0x242a522290a6c4d89b51a42b902433b4f9073ba6daeb11214741f41ad5aaf30c4c25e714daed6626cd324230acc21c69cad6627ca33ba0e0798387959cbc9f4daed7227e41d3e9b6bca4222909629b7791108988a8d21599294849c8eeb16bc2c3c912b4858a26724bc97909415693911d4394689d0422dde6995e4dc856615e59ce44d93f5988dbbc9b57d0572ed)
(br 105
(k 7 12 0x113312940e29b6589f59aec96a7290c7c28d7265844a8d2159c2c4e5215cbcc9d8614457298931878612634b574989ae3610244cc67246c98a274b14b3b90852a9c20e7d90a721133993a6d621214e626a724e930892c64e9b8fbbc163310774dc85fe1131b13626e4f31093a6d133914e2763ac8d37217793913b42d5e43c8566ed)
(k 6 9 0x2430b3b4ad1de5d9133fc0c27d3abbe163bddab30485dab30a327a8b58b2c5985bcf596bb7f86b2268b47c22e42ed162cb7792113d4a54eaf14e5d96677ae465846ce521598b377c4de70f))))
(br 118
(k 7 10 0x11d04d946d71f683a16b3759a6122cb7bcc41d6fb3bd0218c75c1c439df03a089c9074bbac5b996f79887bbed0740e52ad166779177b82ce0e2cddf4181875bec75c1c89a0e87acc1669b838af89c0e52b9)
(br 92
(k 6 10 0x4f5d67daecf72166995d079949f69309b1e60ebb2270b75acc7b821d6690aee0e25e7baedf66bc0c0579d67b0b599962ce0629da6ef)
(k 7 13 0x35c43d4e136eb41d76b313e6583ec4dc1d7685bacd3598d3778ef2170f1ae57566eb10b599af030d3778d781c864a7d1966b90f089cb41a72faec94494cbaecf60e26aa8a345da6df6eb25a8ec0d6634c23b0b878b381c94474d7878ff69cf5de8909b7d8cb3be1e31cef69863bec26a8d18c18e72a8a1c935998f1f20e8998f0b758fb1f62ce266bca46bc2e0611731d03898c775bedeead)))))
(br 144
(br 118
(br 117
(k 6 9 0x47a54b724a2545089d69adc4a90ab30da21442a5566bb8cbfc4a889a556e26c50a2d5e59b5c698ff659761fe89a55035b8ff116d70854589b81c4d5e09e8fa5caf34d030a4c652e15f1942bfd66c5)
(br 105
(br 89
(k 5 8 0x1012023989581c4c869014cabc3166210b2ee9e9586a0225485a5c4c9534aaee32ff)
(br 98
(k 6 9 0x245fecb26c12325e3b0d44d22a713e1de977f90148d3625c8689b7f89785cc522b10a744d224f88f29ca7c051913146923133689729e589b42067ba7903b0a45deaf)
(k 7 11 0x15e972261955e6d0da4b94253828c8c4aa5d364049192e49e628189d8089186a6c4f893c649b4ea855eef0ff9184e5272f9f427cfa49d2a6d9888592786a444e92a5090d2867e24662ff5b84dc0448c342326d98843a7c9b86bfd76cb)))
(br 99
(k 6 9 0x8192309186c0d5e9b08cbfc2629957c2cf603eaedff191464d95f0d02566285275370191afc255fe09585cc42aeff85c65de08b4c92b48e3a9b216af03ec8d320b11ae568b4abfe02b3)
(k 7 11 0x20210b4d48d422461a9b0a180a1abf049c8c97778935f880c8d36c514b292a1c2c8d868bf26e021058ab30b30914d8af5f8af59c0e1a13a57a9c4fc8b9595eb3136474af5f89b2bd670380aec5084aa8e62216af15ebb8685784c656a1a9d22bb62898c4c04c9473136bfc17e4e42c53cadfe915dc3596f7))))
(br 128
(br 105
(br 78
(k 6 9 0x14b20e6590762aec5b90753c4c8388341d8a2dcbb65bfc8392e41c975385f41c37a3e7fa5d769b0d63d88392e3d9f53648c91a6c91c0c41a7c95bbc1f607076292341c1ae468386b4bbbd4eaf)
(br 54
(br 92
(k 7 12 0x8bacc1de59d366629f5707714eba8ed0c599974d29a8ec1e2e9712a2ba812562ea306b28c5dace3a0d6b3a6a6448cf324659ceeba0d6992369620e4369f0b21a8ea522c69a4c9e72b256a18b1a69e64ad4f86ced2e20e8b9e650cf314e768108bad7450ee29ced662772b53e1a8d08ca0e8759a6576a7)
(k 6 9 0x25d8a0ff4f9f596b112a89a9c4a8991327d899330bbb5907aea65feb304d24e7d4c8972358a14699083d750d2792e5da354eaf))
(k 7 10 0x21a8fa6c3eabc1367d58b2c1f53657b143153626cfa24a4f666ff18a5dabc4ee4a2ee2e9b4685d93329a0eff24a4963e474ff359769b4a826e8a8d29a5d9133fcd67d0fa176359cc9b4ac7532b313626cf62548fa4a9b8384ac943582ea6d8a8fc5c7d4b90b49cff0af29cec1bc531f52e4accc1dd0724e9da8b3d4b86f4dc5d66b9)))
(br 99
(k 7 11 0x15ef31255ba069b09b4a91d436460bb2f90b3dc750a24b0d0d6285328b850a65178ea154a2bc8ba6c4c90b519764da953abf04c90b7796eff24a8b8934ca6d2a49c859de5bc7485c4c25c9526616ff0f326455858b15bcac495329b3e8899fe4cd4a2648ba949b3d22e999172267fcce7a2bc4c936ffae9f40fa22d2b2bae93d2fd2b998bb8bc750ab3)
(br 123
(k 7 11 0x2fc4ad8a5f895916a7206bf79abc1166d2dd4e1fe9d10357898abcb99d9b449e267b13326676a55fa8c3686d5c88b528c51ff3f25ca54eb2c2946d46848d315797252a357e11b171fe52a2d960af1e6a510da19e6b936a34b75389d116a550c0dab92961a1723eda41b5feb5dce9a14b738ecac2554e4ca2f2315e29f2b132bf52c0d8abb)
(br 93
(br 129
(k 7 10 0x1e42f8de9d09d4da0eaf21a8e8a6d3d173683bcad0726d3aa511d41d362569d26507578c523a4344eb16766b52afc0c59d9ad4a2768ec5c4ed1d8ba4a794d87d18aa52562566d9d8348b2791b4c2a9a61a2a355eb315e29e672be3a20e41e9e671074b895acd074cabcda494ae883d0e3b1713e41d2b4b9f4f2b9)
(k 6 9 0x10d5752547d0724a8f92383ae42961a3fc862951657891a56ff4ea9c1327d9183c8c54ea7c8b528810f29f5cb2c0c5a2bfe568593b4c41b6a23cae4af8b93d095a8cac0f28d2566da8ae446abebab3))
(k 7 12 0x26cb34c94b0d05fa2d0b20e7b24a164c5aecad6624ab316693315368d126294d74592325d363150726c1ad361bd8b2b599f41729331566116bf3143d93395ace9a48c95acd0725630d34fa3bcb341c9b18a28d7e8393c650b3998871acfa7b17e26cd61366b5998b2b8ea1422c7b3e97222c4ccad7e1f41ec52cae9a8b62841e667b23a1f4c5ae8a1c76672b599b412553cfa7b6b98a41c49cad7e1f5369d)))))
(br 134
(br 123
(br 101
(k 6 8 0xbf2c49713245a944b94a2c5161b54ed309718b414884c94eff132b93686989da2d8b2f1164888f9632b14ebf36a554abb)
(k 7 11 0x973cc53a8c1b54e9394f0299b69ea785aec294979586d0daa50fa97a792b1dc25cee16297959b54ed32262e44888352a2c9905952829a0572216506c72b029ae69e98d0d22a75d8972ec8b0166772b528bb276975c852ce498aec8591d4ee569748a9da6c514a295033cd5e244489726d13244cb930a95462bca51724aa072706d988539329552c2c2bca74890352b1576bf))
(br 105
(k 7 11 0xae95d658ef599f4b90ff65972bb0ef5c858bbd17290a52c5fe25dde26c9d976ff598ff1fea79f4798ff83c95731f2763a92b1dca5a9f07928a52c59653c4a93b5894f3abfd670b1722ce2647dfe07748c2e4a16652bbd16c52621dc6d5c8b92771f29648e768fa45dea7)
(br 99
(k 6 9 0x1470b216bb0a585c0c5897606192a9616f316e4d9e624681c9d76588952264aa643cd4a579ff2585acc89a5222ca52dc22d7e48d362964aaf2ce1614ab312645a4562ef)
(k 7 12 0x5997e4da641f5ae5fa44b90bf26d222567d5cd040fad72e68eb10f6256a51de91aea4ac517e20dae26c4da2dde26ca5928a1a5ca518a5c9b69e314a1264a598b2518a2e4eb4f59c2c4ad66658cb232b97992701fcda9952c2c2bd294684f8be37d3d294d94f2940df4f3cbfc92a9eaf85acc8e95e4ed252654a2fc52d3c9949522c510ba78a52ce4a41c94a166d4cae606bb))))
(br 98
(k 5 8 0x22eb089d92cb51d206bb09d89a4e8e913227258193d1673313e4ec95fed31a634e26f7)
(k 7 12 0x2c491274bb19620e27c9b59ac5ded31762bdae2ed66eb04d94a58892c2d66ef638cb7b8bb03e96e9d079274fabb839eecb16e58b5dd69518e35dd67b8d33ac77a34539ef1d4887b8b775b2c81c1c638af69bbd3aa12165884b51d81c1d762ec6d40c4f56253bbda614b137b913059a167b07107ae8b30c6799e9f45d84aa44eb2513d1338f966bb839137bc5dd6b9)))))
(br 78
(br 128
(br 129
(br 168
(k 7 11 0x41c19df6895dafc4bd766394612afb284c52257e1f6c72dcbb20e31cfb44afe3a9b10f3b93627c6d112c70dac55fa947693628c839ad5a26c979ad8a0a38e95a6b10263946a106b998dac55fabc4d8a126d4641c359b57ed7)
(k 6 12 0xbf0835697eaf35c1a713569361a62f90677ab489b149b579ae7b0610fa35bbd5e31cb72ec1f502af4d89b6ba5c20dae20c1dd2b7baed8a1066d0873cd17147673789b28df64c8a3309657ea5))
(k 7 9 0xc73bc5690e519354952a691365098a11751a6d5a11f56a6cef4ac749589b638952bcb17791709556962efb481f55eef0bb438b13eb2c7798e8ba6e7f4522618e515deaf6990715e7fa9c5153e7fb2d770f0cb314bf5d9fe1a6ad0c55dcac69b1cf6106c53ccd332d2e32c8998e8ba4ebf0bb4fb154af7))
(br 136
(k 7 12 0x12ac51de15a4abfd137db1c29d1312792bfdded322e6999631c65c5e2628b1731c63c75f6f715e7d8c709b3eabdde474474ff3ed775b1de26cef93a3b230bb928faa541d7e3ecd31ee474ff5faec44cefa2913999455464a44e2eaf62c0c8b863a06b70c695a06494899066140d8ead7d831a0e7da7c4f5424a8fb3dd5a1f69f5dc5d96eb)
(k 7 10 0x81a84639071d6fb81881becef9cab43dc89c0d5a3dcef0fb3bd6e5797f0350ca4136fb639a620e5db2cd7107a898ead75831d5afb18e5b8ad2729b57bbc5791283afe07250fb6384e562ef698102fb5687fb2cfb4ad45d719)))
(br 72
(br 134
(br 150
(br 123
(k 7 10 0x47906f312ed3079a94ee22ea522eaf41aec25717265764ac51c5da6b907f8a569cac588d351bd6821ea52aec23e62b18bb2c8b8a32eccb3cc5cc0e7e2ecf314689a2c62a6451820ea70b5dc5e62bf0f56991228679aecd3528c510b29f435d9174a53b69ae4ff10b4ad3b69bd52e3cc4ba8c8591b14d433cd8abb1624483bcec3ce57412774f2571762b4e62a7)
(k 7 10 0x85b5cb90638892b26cbf45b14979075c8f518af3538f56584da6445a5ec513257652bf81aec216af7782249598c2d035fb1c5d9de1ea1d5294aaecb1658ef0bba0a1641c972245da5652f55381d682858ef949bd17063a0a5226c4dc7ddea75c89507fa553ebb08b45d2aa51074392545e26af1ea3be2628294bd440ab2a5c1d0e1e685cc52aa724aa79317991f7f8ff83ac58ad3))
(br 123
(br 101
(k 6 8 0x69a9ca31ec5c98a971623d869b154a8b18a588f62ecb94b8c5529dc4bca7629623d5da1da5899485ae5466d)
(br 95
(k 6 8 0x819b48b2063ecfe22c9385b1c20c77284f65288b3ec45a070b10345add12a30aa4698a24e858a762cc4a6146890be41a9606bb)
(k 7 10 0x832bc63bec5d846cc65b87785aec27d76d37aa9c11345a3c95a9c8ba3695a0de61dc970771e94a1dd2ea769829493a7df65f06d1dd4a57a0c1dd2e1dd4a4acf507e299e73136a9d76c50da539f61e697578970be4f8ef2706d4192b53851d3cef0b029cac799dd4e50c7d94d034fb157612b53a5c2254e14e554b9dda6b9)))
(k 7 11 0x3bae4315e6a703bcecf579b2c6b97e5c8bf2e5622e452afe1606b4dae5da1ac8312e9b0f6216831ad4a8b136ed628770899fbec3b52e9b1f676b14314da29616bf5dc0c1f676a6dea2069b2bcb1779272c51f1377989377c2d035fb1c819ea12744ac5de3cc5d97253bd425d62ef8f8538eeb932e1629c8b1dc44d4ef50a7adbbc56d628991703628a707fa4e8958bbc5b962cb09f0d6ef5794e58b15dad3)))
(br 122
(br 99
(k 6 10 0x1470b3dd6ea121642dda44c75c2ced578a33ad769b01b526af12aa3126a58596227288cfca511a27cfa1f6a327cdb315d8bb14251a72fb113255464a51d7d8a38bc2deebf)
(br 105
(k 6 8 0xa721ebb0a387a221764e65688a9dee2249ca9c5142954f399ab16269f10e2832d4e62621e838838db2d89a9d7241c62c444e58a76c4d5eef)
(k 7 11 0x4d59632d629f0a722e624ad4347c41e6a91a56a1d9c8bcc65a9508fa9e5a089999db13272fb16348d4e7d88da9c53c3e56bb4f849d7ea308f0855fcc65acb09f4a8954b829e47110a77d9db31368832e4a72fccb2565abb8bbdc5b8a313326aed83ac43b656889f6f71624d5da16eed948af1eeb79cc4d3e12a7b98a49c9b31562cb1724d98aaf0ed659314aaee2eeb)))
(br 118
(k 7 10 0x32dee5dae4698fb7b8d33ae5677875becef9cb1432cef69883b2cfb7584ae26c522ecb3edef310ef6998e284b98187795f1310389b148198a811d6699075d8ef81a565a3bc639df0b0a375bec58875a7d722c58b039cc9465825572f73adf618aeb83857bbc899763bc83c4d5ec51137589f41d761134dbbd0757ae60729)
(k 7 10 0x44cd73ecef1138191307d2353efb75ae4819eec510331df67798b1d0fb638ef6991734ccb0cb8b98f1305caee2e63bedee15e58bbc7d94abf10b2c4fa50b5c34dde2edf6b91a61b55e3dd132fd1a44cfb8eb16074511731cef495121dec7117588b16bbac3ad0383aed2a13e254bb8bbacf71af033bd7211722e6a36c0cbb20622eaf296a777b4d8b2d))))
(br 150
(br 60
(br 136
(k 6 10 0x58c3477a4a86ab4b904a50b59c0e1a24b0b77b1c173038385cc0e1abb196495ae32cd724a2c5175cacc5cabc598b35caee0eeb15a5c8a32ecbf0ff51b2e1af7)
(br 122
(k 7 11 0x41d3e4a98a2869aa7c9518b0d658b118cc559d0423c1ed02bf518a0c359627c32e8317143316830d5dbdc7baa23ccb32ee8228cbf2cd62c715e42cc54086593559c3c59c2c579665c92b17a8885acc89a2c09a975993e49c974584d9ac5d62162af26abb10262a6ab31964d4c559c3c24cb1315662b58f131ee1ef270b393936810c7355889b2cd7617244996b32467babcbb62c5e82eb)
(k 7 11 0x4f525092c0d5e35ca310389a0eaf759075dae45b9075d8ef57b148598a314b9588b332c4ad96ff0a34d94a6297e5cc0d761665dd047f94a5fac58e15e52d845797252ac42957e2959628cbb5cd05ef0d)))
(br 122
(br 99
(k 5 7 0x8b90b76a6c578be3d94abf03ac85b4d2aed40acc255130b74ac3d66b1)
(br 105
(k 6 10 0x87a269f0ed57bbc43e824cd0743c83887879aca0c4d8a41c2e50e4ac3d7626498cce1646443946779414ac3c225464ac2ca0c4ddab3)
(k 7 10 0x27d62cb2542e50e505464a93525562b3087aee5614abf262cb196bb8bbdc5192a7ba2641d1335d624c45dd044aac65610f95cc494a32b10b98f8bb3b4c518ab1878769633589d05662bc4aac418aaf408971664098563190c557895598b32045da5563311ee2cd761024f90731cd562162b362d062eeb)))
(k 7 11 0x162d717658acc2958ebf17e779ae89117759033dd7e779ae95024cb183bad66819de40c3ae0ebb3de2eb906d25445ccd17818f741d76167330b35c95e4f9371769b142cc891643acbf35d3e639de4d8c83fd8e1deff69883acdd7190ff698ff07159c1dd67bcc52a098b2e0e3fe32b304ac65030958cbfd66d3075acdfe1314abae0ebb23283a2677abd8aed)))
(br 122
(k 7 12 0xa30d757bac2856e62b4c5f90f65aecb88c5ae876a8e6a1470b44c4c93d858aecf5762658a76c3da628c50576132816286289a8176c3c4993d5dc44574ed51c2c3166b1375acc314ed578c518a76c3d66ef0bb7d9da3ec88a62f70fa42d137ba957e09322626eb1128597676c3d661f49b9463ae265fc2c7d9a6226b775bdd42c7)
(k 6 10 0x3acc709f62bdc1767d8c858c65ae44d7235c369a71362c0c509726298e2c5a6ef172166b95d8a12ccb91125caedd62249aa858efb0c7196d316265820d6665ac5f6eb8c8d31627dbacf740d8aed)))))))))
(br 92
(br 90
(br 128
(br 129
(br 105
(br 89
(k 7 13 0x6b2761deb2a3a6acf02bd3b44d2717e7a7b67a84679213d8af358ee9907906d3d9ad5e9b14b1275151da3c841563dcf51da3c4cea24eab67a3c5089b0c2a1ac89b0cfaca423bc95a0ecf9aa84ba1ac77a6c4355d3c8ea35a86220ea35a850287)
(k 7 11 0x41cef0be0be93a051e41c8f3bcacbb1210ef1323a1223f26642ef121a18f79589d8ea569b6268f6792114f44d1e6d10e53e42899de0eab0d62062648dde48417cf68111e6d83abc91907908991ec4453543a2690c1cee23c838f67f0ff1312347bdc41cfe479de87086a349991c84da9b))
(br 87
(br 89
(k 7 12 0x234fd909ec7783ccedfa6b0f23a875146738590b3f48d3d89924c518f70b0814f90e4991d48532ef07bac84090676fd35cf43dc1c3c91a7e851d1f2111e878589342ca1bf4d72b03d9d5462bb11097470470be7a8ea4cf20ea932bea395d1db45ad885b68fd1b4ed9c9ecd69b)
(k 7 11 0x10708d3cb5c24343838d607b83a3cbf1ad0224235a5c476430777a4c42c9aa726b4089a9de6b17f0b3682b7271fcfd32b5cf6a311e1473f7786d242ef83aac0f2f3145072c86b1e42854314b5667f0d3c9ed074f8a1923868a33d89cc8d1e7513250ca33d9fc2427b27299919acda9b))
(br 123
(k 7 10 0x4859e558bf2775d2234517f215da345051d6785296d215187713efb19e8f5589f14550c534f89f2fbec1126351afd77271762db5d484a54f886a8e88cfc4ed415fc8cb6d143f85590f1d28f0db6da491c84da9b)
(br 159
(br 95
(k 6 11 0x28a1ce3aef50a1b2b1e70b21afb14a4c8ad43881499272353ebb07f2c8731d53e3ed0d36a6c2049d9dd4a2042da1677449273bc9b42cdaa3)
(br 81
(k 6 9 0x9d8ff3549cfd14a4ecda9b24e59c758ebbc49c15d133b7ea1621dde3bd36b324e779fa08936d7444c3444bf5f6d7)
(k 7 13 0xfb4b9073f8eebb0eeab26c234ee498bb4d89aa3449976814bacc35d3e2949327d760feef25683883a568da19dd561ec33cab469dc49cee930937e91a9f598bb1265da7c435567f4d9e41117d92b475de936789b21641d26869dc7d9591e443778838f67f4d9b5562344091b073ec9ab5c21b5936a6d760a139bf48685f1e66a25e26b6d83a563d9dc8936a34939074f63aef12e3a85f3c8bb36a6d6687)))
(br 60
(br 89
(k 7 12 0x1f6ba86a7a9f0f39ea1a9311e67c2c4490e4991e24d9e4f493a4c6b4fbf44760e23c55a1c6b95635a769f9ebbc9aa7a43489cd49da8635d07a5c94aba5e4792f679134eed283cf49e21c8f2769f95887256cf0ae1de8e4992b67aaec68d176779251d493479471ac3aa4c9e9572eaed3e9b)
(br 103
(k 6 9 0x4acee256ef1fd424851d53c43e6b1311e5fc9d3e9303ee6a7f528fb24ebf4faec2f8932568d3b88d1fd1e4752b27b2711a479434ac8facc85deab)
(k 7 9 0x4f8fe7791252a8c1dea18394a224a551824e0e9f0d621cfe6d4dafc26c4d6267f3b85a686519dca18da7f7788d26c5163a90bbc94a420db438e88791f35899fe0eab15635cbf5185fa343ee6a7f5282964ebf41d3e1fc86a1c4354a7710d3ce4683a7d36bb)))
(k 6 8 0x2572144d26cf2ec408cf9a89926c1ec9e9333e4243c75126679de26b314a4c88f1faa11325292b67c35261fc479b536bf))))))
(br 105
(br 89
(br 144
(k 7 11 0x42ca72b228a5d9a9fe1cc3d40a84256815387955a3c16e7213b4947a869b69610fa2a766d5d84f10d3687527a83b3ce64105d679e5568d0ef47d1a47d6b037c9d1b47253233fcea0de8d5da6c92875154409b6ba52d27184278209bd9e5d8d68d9e8751b63a0c26f205fa99)
(br 126
(k 6 7 0x48c264ab95c3c559e4958814d62e41d0f2164d61f2b9884d60f4b8ea1c56e1e8f89b8e89920676a3)
(br 135
(k 7 13 0x4d451d149aa2682a3417635d141854eab958164f29ca360a20eab1452acfb2b8993b32d475d0cb518ab4490544c5650ea12ae570d19e3a88bb3cf64ec9db3d0b22208b2baca6a6b4381ad0a47a045647aa2a16175359d976870771bc8717c2fa266b42a354e32d0b1ac3a9127b15b85a1d464c88d2ba5d51d1111e46cd5573d)
(k 7 12 0x47c5f112ef33c369de2565d446ba1d61a9aa3c89a0a416ba8e89fa57395c4810d75d9ea643581ad9e879587b1dc6b1fe8713543b3e7aa122682a3a45d719e91d47d3d23e7fc1513ae90544e1a41489a0a6f21d122bc1be96ef358469bc875da6c2bd0a4086d4c90d449712e31d0819f835a05df3d102494db5d1fe4089b37c34eaa3))))
(br 119
(k 7 11 0x2ac8382caae630511258e6291a8c41429cab98cf656871569e93b445174750e2648951bf44d94626c43a0a932acbe21c264ab35a8cda24c9b1023a8ee43a8c9e847ab66a4461aab4489ea0b2b0790b70547aad9f27093579234d895a4c8d2455604f46a9c5651aab2644351a4ca6cda14e5c545499964d94355d745386d4d9574b8391d28a9e91d958879da9c4787349d4b4ad3b469224caad9f21)
(br 134
(br 59
(k 7 14 0x8f93a1eab24ea314f44e42111204d649a3c6f9382fa0493117a79bdee28c9b7f89090f4308d5390e498891b5572b87cc410e5353856d0a870cb439b47b4d83ccd4939ee1b4f31124d5624eab1ec5583d438ff3a9b5473f093518a3879fa4a6432307ba1eadcad262427ba3c19e5693559052568728655c4cfd4854ecf)
(k 6 8 0x113519ac49946cb29e6792329a5649d122b667c9d5a8f1317b90b2ed1219f7195844e6291d9c5da173f1fa7b92387a7e67caca6a7))
(k 5 8 0x35abc159e6484e61fa90921a2b3cd6225075da9c42cd615a6d0fe895388921d96a3))))
(br 123
(br 79
(k 6 10 0x23acf93cac67bec5f9f6a315e9b13f938fb4b893c4d9eab077868911e486a427d31818e56484a7432569ec8cf3469274ed1711f9dc8498a472b7e846835c5d4af348d36bb)
(k 7 10 0x4392e3f546cb079a9e421f65fa8e4e0651de872114f3d7eaec7d9133ed4629c498f353d4417df7271f653bf57625c989136792e7f12218c67a4e57273f5961026325e8ea4c5184d9fa939585b0da5299e8713721a1b2c2ad125a54a67c4cef0d))
(br 126
(br 89
(br 87
(k 6 8 0x28c49c20cee7a215366b0a79d936f30de398933c842904d61ad364860f0b1519091d978875388115d8794c93d6cabcbcd72b)
(br 60
(k 5 7 0x9f26ca113d4cd2b158534bcd711aab39c3c224f6a3)
(br 81
(k 7 9 0x1272850f13d4093b5d84d63f3b43d120f68922e4f5e69da0437a64ab631334288b92387a5f3d25e42e3e879dd023bd1f43c4ce3e4ce1ed7087a3e5540cbd135113b43c9dbec4ecae99cbd123ec47cfb40ced4f3f)
(br 51
(k 7 9 0x4997695cd47d09dcad2e8125691a669393348c9dcae1e204772249b17687cae5e6b23e8394b49cbb7d8bb7989aa242ee2e87cf49aa53079992743c58d772f23e103518ea4e87d2e568713335a5626499a9695a4d2e2569997c4dcec256614c85d40d457721)
(k 7 10 0x10f2ec8ba5e43899206424ac8ba3e6b2b240c84206422346ba64d655a58264aa6b26a98a5623495cbcaa73879172770f4bc8b94b95a1c185320d51f35d03215dd443987d2568113b2e85f49d27211f6444ed95a1d2f3f)))))
(br 119
(k 7 10 0x3f926bf2ae4e26633a1d2e48c8b9573526648d3331266a8c7546fb1562046b21c55c852e47d2349d2105fd6e669fc754648d5ef311221d21528ab678ab4ccfe2ae1e24e3ce9699a1c45cf3276cf40c852e2631f1572745d231239fc744751743ccd46cb)
(k 7 12 0x12e51c2c8b8a39f893938559267928e1ecb091baaec256af7989310e976593b3cc6b12b33a1d763eca732c79b5c6babd4632c21cee538a710e7714e6ba8aec3b94e0894ce3b514fd961775107b4d6c632ea2a51973f6b95ea38ba0452cbf26a868659f97ea37d8d71aea32bc6ba5c9395ecf7988fa050d1032b083cccbf210a541d0e21cbf9588717e919a8998688740891a643f8a68190d45769f)))
(br 89
(br 119
(k 5 8 0x7928c45c990ce57d6d3b9e9ac4487312e6b266919bc52926679eb2c9a840ce523272abc867b0b)
(br 133
(k 6 10 0xaf13528721a8855cd42ee57453c90557a349c8879abb41750295a6a9084c8e66b28caa21c733fe7e23c2e91c5da34f21e46f0fa611649aa42959ad5f3d)
(br 70
(k 7 11 0x9712b4bd144bc844ad438287325ebba281ee575f9c8afc36433f053c84ba368cb378abb2ca1aae97cacd61132b13312e3bced964c52f959ace60ee5d0208633d486fa979ad775112b4f935435564ad3b1bc2ea1ca1a0e9f5d9e40875392e56af)
(k 7 9 0x65a273548482a432b1129588f15e93126772244f92657cacfb5d1263d8bb4493b4d52545c5de1c9cd6e570d10dad89f9d88bd6cd744cf60ee2ed457611ea526433e6a931ed961ac264d73b13e135327b2822be0a9aa4e573d))))
(k 7 10 0x13f538a728daebb12e15b0b51b2c3b956242d72a290848e428d959dd761272b1268d1fc44d1a228932347fb185d9268d1fe7f909dd970d121234af5587921c2a25341d1b215da7c26aed2b53d51836a6a4f6434326290a8d5614a73099908485036382a5ca1aac42c9990825c4fb1cc4a2a430782a4c9193348ec62b53d858812649ea946d1332390a8d96ef))))))
(br 136
(br 89
(br 105
(k 6 9 0x5750d2aca321a7e99c10ea121aa33ac2c438ef87852e7aef21a83baceaa7085a1d4a43486a14ef50893aac44d566747b3c1ff0d1ff07439075392f47cff41d36bb)
(br 126
(br 107
(k 6 9 0xe64ba0411aaf15697958a375a9c4fb3c529461f471234a8a052ebb08f99e79176875294e2ad0527e968a4a1b0ba8a1d2e4cc8fbad4689)
(k 7 12 0x12f33c40ddaef091bb5df0f043a5ceba8a1e1514091220acb878632add71f498439c4891de12f4b28df68176887b2cfb6799c8183cca48fc152620aeb538ef3ed9e9f12e27a81224ce17c7599c85a461471747dd621dff51868711025f0a340d442f88514681a899df6bb))
(br 117
(k 7 11 0x19cd709b9e87546a1a24f5d4d4a892b3cc36529325aa8886939a1c151aa7041e5a9706783a6e5e26d464b483cf42353e40cff4dc34f224a4950249e1a8d20e4fcff86a6e0abb11e15f2f20657c4d1a1f683cb53954536ed2261e4899463c88f26d4f57ce61a879764b4af1e5af0b)
(br 129
(br 87
(k 5 10 0x359464dcf4d7057ad92b26ebe57d39a7c34eb0b1368588ea1c859367577bb44fa16cf)
(k 7 12 0x20e5da349b3bc1d61b0b067a530da19df051761768d49cef82897107afa4e3d936bb439463103abbcd785846937070ea4fc4c2053e3abbdda1264793eef6784f883a1d2e7110e4f9254ba341d61a9b5dcb44f87514f3fd0f4748f3abbc50b5e1623a6b93e711123a87535c9f9ebbd9e13e7109ec1d3e8d1074fa6d7679))
(k 6 10 0xff12b5d829cbb46cae0a21c973b616d70a7a8a96a42a88f2bb46c1c23a90d3c44cc4438ab0ca874b847d4440cb43a9e4e60653a9cc4990e6b57cf616ef)))))
(br 79
(br 93
(k 7 9 0x50c9b26295a46fd12b3b94e3dd054dbac9a9355f875d0cfd4dc0c81935122fd3dca6286eb20afd959352862fbdc388fa48ccf48bf57e24503122f70ed3cbad36fb24226c26c5fa1cf44dc15d626a4d9e44dafc1f66a4dc860707)
(k 7 11 0x17e6b8cf559290bf8da9c5f946ed20aa597ecf7dbf426c5593727898ab26df6f720e41d5e41c1e60e9b0f251936bf14b44e0eab769133ec86a6dee2fd2b41c3ba4e154a14966b131139a94f7ebec7da564d53d8dbbc778fb0eaef41d2247aad9f0321a35cab8994635cd644c26d2786aadee1371341d2613ca89367e9cd4e40d0d056a568f899af2707b23e2615b137dcd47b8f23ddf66bbf59eeb))
(br 119
(br 105
(k 6 10 0x1391570f09ead112839d49894a2954e056aae1a82c9d0f122fd44c7ca5a560ea878d92723a9e95b1b24f2b4990d49cad0e64aec693a4c4e62693896a7290c4c36c9cea8f256899fa82a4556cf)
(br 129
(k 6 9 0x9b10e499121b4893aa8c448eaab0ea568895193620e9326d5e52ca30db0755bb42247976a7a3a9224b496bec5fa7a89c6d5a2433d07947ab486a42479d4a4a4556cf)
(k 7 11 0x2049109728d0248a259628c46d46cb6bc7c0816ba8df646d56146d72444889b8d8525ae895198c4b91d24ed751a0596ed2361221ddaf1b55848aac931ae48a5d96cf13d0db0b518484a31473136c2d560fd40956a324c2ace64b87551c2d970f)))
(br 129
(br 54
(k 6 9 0x89a8c768ea9b056c3536d31363ddf61f689bb5d683aac0f27b9a6ad478fb4bb3c1299fa1d3626c4b90d4dc860e12f9aa5c46a6a871fc3fa6df6bb090a5d764d546d7)
(br 59
(k 7 12 0xeb1260eb2115b355587569b3c3b50b958ed42dd6698a528d7e2acd31a6559d449ab59e21d052434f4bc4bb3ca794652afc9785f0be75a7a6d770d07976890cd50d0f214faea8a7997a43435d8ab67890aec4991355b3da70709ea4a4f50ea524257e0a9728d76d7)
(k 6 9 0x899ae83abc8390b51afcd30d73d91e4b9a612256c4c9a9fafb15eb1a6a569a70749b3c25c871127f10ebf0fd4b97df60be7f0e269a1c1c50e9783843a94448891fa5f9ea5c3aa7a44a8daebb)))
(br 134
(br 59
(k 7 12 0x24433d5651b5c4399e46cbe4ac95a474fa8aec4d94633d0b19f13558ff2444792233d264f122976592726267c6c5f84f9f99f0b5dbdc2b4917b89323dda28dae4fc859ee8f10b518f27bc7d563dc829437b89b42d473f0f2519437bc7d7642c3c9eefd67bac838ab20a83856a8cab75a4e3e07556a8cab8588fbad4e1233112747d5aeb7b8eb29c4add693679050ab9fa6267bdd76d3)
(k 7 10 0x3edaea332ccf10e51a7a29f1733ea2bb19e51849946bf126ad25d96053a1a9c678be931faa35dbdc4989726a7ea4d9e11b39b5d4e1af3d33ced10b89a0e95a4d5e25c82a9d761ae6317647daefd0ea5dc2d46eb12623c8720e759d6167b895a0e936784ae26759d483a443ac9ead53841d0ea508998a9d76d3))
(k 6 9 0x6babc6ba2639a9c3f5aea3051bf5da20a7ea5d9e21e8f25ca37bb2c5292e0637b9d6fb0eb7eb5d4e3f43adfad70897ebed46bb0cf3de262ee0ed3))))))
(br 144
(br 126
(br 119
(k 6 9 0x98b2cd32cc1ae52c7d5625de62451d07379a95a64cc799ae34d569dcf566a71035989f35cb2a7b035588daac7993b6b9233ba5d9614f1b1673b2ada6cf)
(br 131
(k 7 12 0x81196206d33b91d599034fa4c558816989f2531d59a9c206b38e8cb206b36bb3c4d92e52aa2948a7c0cbe53cd712e2fcf4264976bd450248d0329e98ccc91a66671371b24699a0648c4c9033333897102678d97c499310ba938d825c7f13ccb1da193199a47514f8439c47b19c5293e48cff4c90253d2e2649b69d9c09f4f25699bfee29783da64976bd4566bb)
(br 107
(k 6 10 0x79815f0b40a5d66a71035285291b4bcf48bd45020a89850ea50e254502972a21ed4a4acde1334acde3dd45fe9959aec205766589f798bb8190310340a7c40e9e9ea6566cf)
(k 7 13 0xa325d76b31762ee561e6cb1e6a719653aec9db3e7a09748c2c659a6f71a6a733cb899e9490346cf733d234a4be2052333cb8861a8a9676bb3b92929cf71e6cf0919f4c240d233890229e71206920f6bf26d32bb4f894cacf32bd0329c79b3c79a469d84d2564a69e61968a526da6276ff13b8f9ff71a8aed670d))))
(br 134
(br 123
(k 7 12 0x24c9b28650d36bb136d32368595628d964d89f28c9b5d9a62accb34c4089b97956bb9f9b424f2b55849e3e7710b50d02a75d8559dd361e72b1267765a5c6993634ccb206bb40849b2c85aa2ab206bb3b8bb4fa949592b12b93c4d561274fafd762833d2a285a4f2b12615685899dd9623da6cf)
(br 105
(k 6 10 0x534a51ff074a44da0e276b323aa514a40bce7a94a9c23ccb29c53c1d021ed073b87f9d5670b0812cd4a41d4e1b43fd0eb34daec408b3528ab272a746852c752b3cd1e41c9ebbc819dd26cf)
(k 7 12 0xcb286bb256b3176ff19e4ed762cd1346bcc44d566584ede624c8da95573d53bbc8389b5985991d83cf529253275d8bb35c3cd7e6b8bf5da9496a7a3aa532311e3fe5a0ffafa9e7557ace164a49dcf457883a574724e520c6853ce7b4329e9e8f24ad5f270791d55624c42aae7aef0775d87723d560d79e8af95d7d5715f4f59c2d9f03)))
(k 6 8 0x2525d99e69acc40d9e1324bace16d71663cc67accbba18bb0735388d6789b5dacda70720e958b334e3e16703858499572d2562349155b4d9eef)))
(br 148
(br 134
(br 89
(k 7 10 0xd321e711763f4eb498d314f79c3d0f4b07b29dfa69a8c26dd626e0669d041473f75a1e0e233c9330a7c44b5c4394697aec5d8e24ac51b4cc30f7ecc41272734e1e03bc9cce3ca4dd627c870c23c86797a4dfa3b43b50e4fb3c9f8533ca4e06a1)
(br 79
(k 7 10 0x2ecf30a37d8cf7987d1847112d5fa4576fd13641c5fa4c8297ebb488af33d430315e58d2d2be2614e711275d9bc30a4e0a1dd0726ccf136bb0c250a4cf21fa7751bac8197650cc23ad222ec4ad435dbacde1571340ca3a38eb24f1340ca30cf5d89b1ddd7437687919e759847d92e75a4526f7)
(br 59
(br 105
(k 6 10 0x7ba9c9b13653a44a113f49d0f9885da6c7ba9d226f12b1470f284912edfa28607350f251c8c569513c8ea3dc43e0f0548875a9efd40c43dd667bdd4293)
(k 7 10 0xcb0d728e16122936589117e51d4576fd1423ca2619e539766f24e85a4e0a3b4859fa6128546eb1da4993610797aecbf48849b3d43031365592226caba3812e53a1aeccb28cde28c93c4d030a36588d0be67a1d7743769273f50b1faeb2845d893a5ceb65a4526f7))
(k 3 4 0x9b34d23136ed))))
(br 118
(k 7 11 0x27b1b28c8bbac6792775c4c95a2628ceb22617ebb1769b31946f78bbec5d8bb8789ac4dd70714689913838872361e1c43092ea1099286570f11a25cbb1766143c1dfab323a3dd222fcb35087927c4d4c2b3166a1176598af21c794dcbc4fafe0e0af4d89f0fe879dc57a3d570721e2455eeb2821dd2224d42cf1419689b57ace2703)
(br 126
(k 7 11 0x49c1c5d898c6d269185d9462ed7f319aa2e0fabb17ecf818eb33c5fa4c10f48a4e0a40c9acc57ebb838eb10781848c6e6acf6ba7c40df69182ed2e879a89ab5cfb41ea224cab176fb12b87a0a97c1c9ab5e6221c40df632ceb25d0383a4d42b3)
(k 6 9 0x15d46936eb0a1aacd312250a4d9e0eb4fb3cbb177476b8bb33c5d99f4717e4d867c7542937dc0c35e162842354f47093cf4f29375827d9e7119e1e526a1818cb132468a738d1da6b3))))
(br 134
(br 123
(br 79
(k 6 9 0x9597efb2a224f1376aac49e267d97ea30930a612631d45db43958a324c632868d3f57ebb2267583a9272b3fca89da91938544ed48d0d769b)
(br 59
(k 7 12 0x14b294973ac9b28c4da5623b5f33d0f89aac4747fab4a19fb0f9e84d927693a91d4aca1da5da43d1d13ca19272ba888f25c215fea30fda5a4cc226c75a4c9748b2c1bced469022052e12e50d4e6f204ed318439bc42d4e8151895c9cfd0a7a44de2957f0b26d26bb14e559360c359378a1a9ca34090b21e679572b498a326dfed3)
(k 7 9 0x256eb3ec7da56cf24e85afc899f610b0b5fa8c87a3a18c9705f4ba4e5619e935689328d7ecb0bf14e8614ccb4b90b0de224bf31d0d4e17c2fb2cbf4981bd4f0b3f546bb030a3ca7958a724c9d99e8f5690f14ead2ed12d3)))
(br 105
(k 7 10 0x3acfd47482ab49d95621c931bcee21c52a6aab1d66f5991721d0540c3c7f89b21e7fa1c40c167abb10e899de4ac5da260a3bea214f0517707049c3e0a7e9dc7eaccef9eb3c56a568390728ea2146ad2ee7a29cbb4485da1c5392705044bfd5aa33b9670b)
(br 117
(k 7 12 0x4b68613e59c9d761034349d9e2bc538ee599762bdae4f85c14469367e84fcf57627d1309f93c159e33caf15e59b5e1646dda6b07fc9cfd26d761fe1dc89204ab2726dda11e14e7fd3cdeb30de769fe7726c3b9374715ead1024d86f59aee16a3)
(k 7 9 0x46c2fd2210e7315eb36bc2c46e7a4397ecf10e5197e28cbf30867acd1217f2b46c95cee7a28cbf46c3fd0e2657f2ba8aec8d89311b77c4d561acab1df131fb2b598415263bb2c959237eacd9e2cc4b6870508710ea33b821e575159bf5770f))))
(br 126
(br 119
(k 7 11 0x21d0527655cf5a70f146184819ec6c46d360c30595865a370f9e8d34ac559a659cf54e13c4b94681146d32cc9104bacca365b5d131f0976591d6986591d69a1d3d2fe36cf20e1ac1dd5626c7720596870896ba8e36ed)
(k 7 13 0x5197f1b17f0705fd4636fb0eb539ee2adda4f4ed0c22067aa89da5c4ed5f90f075dcac2ed1211305958bb28c20513057d93320b1f17626a97a0a40a9c4caee570f12b439499695f0b6b8ed2eccf1da4f9ae296d74bd76216579a65dd445d9a66115e1c576ed8e897a3e5dcae1e870bb43e7a44c160eb3))
(k 7 10 0x44d369f2ccef051b2dee19e5dc9c6bc2dd62eca320ea7698f712789a2eeb4f85da57271028d1af0b0814689691a815d8579770735e16eb11a40887a359e4489920576d3598b325644b2c5188149881448206733d225670b091164449814e67b0f538ab67b4ddf05)))))))
(br 126
(br 93
(br 89
(br 105
(br 76
(k 6 10 0x2b27fc849891f43cff20a6f408979fe8f98643191512c63247c85a5e52a472b9887353c21d9ea548c21c9799a46ff90c1c9193b7fbd4185398ca4243d17484de2c457a564701)
(k 7 11 0xb3a1f0711b0d10e21d2a21d2f210b14a8874bc644650e1ec8c9072030f464c2874a883a1c839fe5884397d026129e4163e7f9bd2f3311937853cdf194391f13b408eecf27640abc4095186a026f4d901040c6440c061e87102af4a94f41c409631f22246902af2028e858c669e6f4bc5c45d3b979122260a5285c4a7cbe424920b0f12f90a033b46917119406870f10f86cbc5465e87c1d0ea7))
(br 87
(br 144
(k 7 10 0x404de1c47b1ea809bd4e8d2669e98a0df19236027d1071ecca469013ea643e9172a280a9d1a1bca74084ac8c41ea2ff205326d12e4981264e35d19415266f998a7a0e978b84bd0e8d5387abccae923a7c353285)
(k 7 12 0x43422e53897a1666c522e9990b3d3b42150e4ad450319133408416570f42dae10b48ddb3510521d4e48d332b8393d11a43a9c97a7a9986cc4415193e89521d054687aa1c4651a235372f3684365a46a333d0a7868a7093178ccbd0542c444f93242842a665e1326d2aa8ca14378da8d4391921a99206ed167abc5c2048d8b88d4ccad2b01))
(br 150
(br 48
(br 144
(k 7 11 0x43a543d8de91899d5c7b2673b7fa640d743a94678ff43a56664344cdfed74647fa47074ccc41fe8f93e37b153220e8fa669e2771941e6627b07277198ba047f9261fe874a96221c9998d0247d4f4bc8124d230be9dbfd3297)
(k 7 11 0xb17acd441d62951f6a795758c34588aca1c7fa8c21d4a42ac61a294ff25c4acff3592eb14a84f62e81a568722e7fa8c4292b8fa548b8974ee567fac503190a52050e0c681589333ed0b10f43932d74a8ff20e95c8d0b0995190ea73ee1b31))
(br 66
(k 7 12 0x2533514625ce252c84678b122290a5e9728cdf1710247e56fb2a2588c52c49194f7fc36621334acce4bc7ccf14a9197c959bc37951a78d741cf599bfe4299087988fb4ad354362243443a0a86cc49ec650211a529047114a1bc62990998689762a0642a7)
(k 7 12 0x1da812c440905a48a386cc44665e1364ccdf2f09b1bea2a340837a5e4bd4f0d0a337c645644b93653cbca340bee2213228d03510a3539f61bcff4ca24c520e25656ed989073ec7d9330d14f47df62661b3112e3788125c8ba566f7d8ff4c9db195888ca044b8df1711a544c540a9c1ac625890d20f5140a66426d)))
(br 168
(br 42
(k 6 11 0x234a48919fe9986c6443e621449a8d68d8088d292998ccbc4083ba0499224a23288529286a6453cff91a5e21b4f4cca73b67629e6f43c76cf43bcbe2e818ca8c1b44ee568ba0632b1)
(br 51
(br 140
(k 7 10 0x86a4221ca31bd026129203f30a664227c95a1ca3409942c51f30a548192a1bc4cc7d4610299908a512e1f6f351a042563f3cd02990a3409126f9784b8df173b5626d206958b137886cf430a54b1267218f93312e32c5c14e2e7dcae5e85)
(k 7 10 0x4a9744092a6112f8892a4c897a429728d026d095c7e9647e42264265ae7dcae5e8504c962834a890a632b429570de4f9318fcad022568104392afb95cc4838818bc86d23d0812e89936833e461ee2e8fc044ae2e21c81225f7114a92b25641c44902fb97c7486a5280c8c4bd3d4092f4a8951b65317b4944768618b94913e97cae6241c5286bc1d031708124d2383a664265))
(k 7 12 0x2248123420d3246502612564462e8512b3087a42888a151a184858c886a3e8d1f63fcfb81c66b20a36d1e646a9d2ba5a1c435354491f45d194084493c1bd0243c3cda45c8c8cb1f14e32c3cff42a8c94843e567fa147da061be2e1be566d8cac44293b3cd023cd1a4ad072766ba331f25283a0641cd785d3c5ad07958d746676ff4c86f27c46a9c4291a4c8cf1bc9f409944f8df57276a7a5e2f21)))
(br 51
(br 177
(k 7 12 0x3d19448e42588ed2665f191f70513e28d0276895cc442c85320814a94b1712a52bec4abb480a620c29521642994189f2649b13240a2225f2b9892b908f45192b9796290c644091242c14de2728108741657310759e6998f86199c84cb7d2029094a9182571f62cc44163f212aa8cc06d641c46505a490590c7e664bcb123f2125e2649567c062e4644ab3ddb3b)
(k 7 10 0x95cc430c0480a3f2122249e6218506202989850efb2228cbb44448ca0b3344919222fb3b52a12f48e5686cc44ae3e47e67214c9248c8957d911465da27c951054f9033cd334ad0e973e9294c4464c30123e47e67214c97c16299163333b63226533989192667d102918b5c65058fa66433b))
(k 6 8 0x24c3b8de53a3453cc445d1f808b389f9da0632a31333ee6305117289318286d2047710a369028b9be32b1))))))
(br 79
(br 144
(br 83
(k 7 10 0x2323090e992028d1e6839d691a44b88279b63281107a194d23f313ac4c92240c1e6691cb44c846c1cfe2949da34379fe91a649d907a898a81368a52768127621cbe99308c548c468bf0748c6c9da8647de65294375a46f7)
(br 139
(k 6 8 0xf51ef011ee8c8cf48deabf11a4891b5452a80a32cb0cf7aa762a333266cb75c7c81a865f4eb99a4707)
(k 7 11 0x23f3b2bc8d9d65ade63ac19646cf08cc05022c4de6d4d88d9e73133c8cc8d7e2052b0be40d0c50e3b0348e0e990a8d34ca3adea254872348c97c4391b514b51b5f9192771f23e8cd8d514b46790e464be9dc6d960be314930507b7f831bfd7e3fd232fa64b18be4c519a8a3629ecb14c3d9025f969860f33)))
(br 128
(k 7 13 0x2669ba57190a6cae322632b1f73532df4af93252c8bbcc95c0d0e1accb51903207232468fa1a3b55798cad7e13532a24246fb32a5483a3e7d90e4ad0d5fa3421d0255d2a23a91c0d17328a5a54bf9598491a663ee064ae9632cfb519334ac53d1a44933235f9b4ce264264d61eb17659f6a3122448959b53526f0d46afcab5116220695a54b183abc4a51d13323958a314a49df743127a1bcc9ec8e2ef7)
(br 136
(k 7 11 0x1059994f2b1d717075c14bf959233ae2f1914e27b0f11a36d44918bbd457849286cf0cba9946eb14f4ac95cf4bfa8c8e2e0f7989d74348d4f0d1124b448e2ef74890520a812247b9b482894d3d479688fd55058d9ee912f848913052968297e416566724698c6c8bbdc920ce4b562225460a344c5deeeb06d4a9550db2d48b3ea2fb)
(br 152
(br 134
(k 6 10 0x12b2369584acac91919fe16294d0c58c8e0e3cd235fa64799433cd0e48c919518d9857e3cdeea706133a5a94851ec70714e48c8c83c6ca3a9f2ba89eefb)
(k 7 12 0x246bf5385fc8d1b76c1ca591f0bf5383297f5f48d4636fb1364154e4cd9647c9b4143b4dab11230aaed4ccdabf8c882a04ff1625fc8c48d515fa9c24e533314d21cb18d833afe46ed8390506133c1c8d9071da9999d1b5f84095467829ee5f20a33a367b9244a90746d620cf072be49c6d7e7bd45f72b))
(br 140
(k 7 10 0xaca1c5197e43a6421ca31febf86a2495891cae3e9521a3b486d650e10323f2b36d457e7113345ca32a93b40d174acc245ca322e4165661b09231178fa544b99e83a1c7da8ea281117408a7bec295234a9031713283c347589dd7d3352cacc248cfb29e99891d45f7031333adda48e8b171f62946f24eeda69173eccb758af2526791cacdab1)
(k 7 11 0x1323d50d46d449688fa549a8fb45d2af5107969324b52b0da89848ba3e1f50345e0e22f6d7d87d9b61a1ee83a36fb41656b11238b846cf333ece25647177a891c0c4b4f77692d286f791c5c9194926af5a89435252b2fc6df64cd030fb40d1796a548bac4a188d8d93345d0396afc49c160e45cfb0fba1a07070ba5197e3ed2b2317e1f6eb7ba361a91))))))
(br 129
(br 125
(k 7 10 0xca8c8b1839fc4054abf10e4b52acf17e3f8b116295147588cf40c665a0fe43963298dd9c2c433a562212a6780924559365f84da5f114050e4052f4150211b249231126aa2c052a5f13625e9b4388709991a6d7e1fcab21d4653c48cfe21e9f1958897a1c8cac43fa8d0219e2c4ff072fc9799e5fc443f8b641d0f1910e48ccf88a331b0bf33d0a4d99d2b51)
(br 131
(k 7 11 0x3b50e26d7e4ad4476a5e1da3ea1aab4a8439b57e9122eb113345d021852a5f93345c36c34949f5631922e1664648c6bc5e6a0af76cee5215e95040b16a32f2fe3a2474f0da4a93d40c5c57cce33010fe579ae0be97baca4c75322fb432a2eb35e2e4b45785f2bd0e7d1364052e57c5c4193620d9e24c81578af12f2d2fa669f21)
(br 107
(k 6 9 0xa3242255214b99eaf101464ce232a5518cf57ccc4a9462fc28c87254bfa8c054b171262063217ebba942148c9955eeb232cf90808721474ca8ca960299)
(k 7 12 0x415210af95a549b123155919ad320d7232962e48ccf3eafc4ec8733d0633d7e3fd2b53c90a9e9b14f6792129f5191afd330d069cecfea78955792f1634f2bc77958a529f230d33f95f170fe4bcbe48d5eed4d848d32555da6721a076a2e875293245d366d35d44235da4cabd7f01))))
(br 74
(br 139
(br 136
(k 6 10 0x76cb46babc659af0f09ebd4d78d9491f68fa47454f5ee26cbf35d5e492328f9f619efb0cf3395f23a7850d0d298977dd6ccf7a8cb4ac95c3433c7c678fefb758a511ba1a66cf0ce57badaf51)
(br 144
(k 6 10 0x3d475c7c349630723e4b9d61aeab25ab134d9e50cd383cd47591f35d9e1376346caf29ed35460e8111f35ea21865a17ef58d8a1bd51f7b91f12e8ec1da6a50cb29eb1c1d9e5797f23)
(k 7 11 0x611637ada50f29e87c8c559630cfb1beced48e5a87a441f66b90e65488b19a6b116386aacc23ecd7185da434fb23e7da1b6391d445591f5290e4b9511a661408af34c294ed9688725d3b699841b5da919035158c649d93b408c5434a5c7cfb23e6bccca7c8ea219e810a33ce3a9ea944ae7b237b881102cf102a7a0e9748d5e15e4d88326d9e83cd45460e4d59e810991333b4dc8da701)))
(br 149
(br 125
(k 7 9 0x1010634bc6c43a02f70d74b90e2c49f5126252a0e0fcb395348ea2634bc7c10f3112f1f8d8439269b33818d625286324d0f3123e2963a91c05ee5f20e528248c34d98863162529cd365446343898c6c46cbe2365fa8a149898526bf)
(k 7 11 0x185011ee69ac48c9238097e6babc17eab0735fac63629e5f43da635c82c1d5e41c9713183afc34d1943a941ccce35e1e5faacc333098a0e5f499317f830cc43098b214054a6b84847bcc5fe830be30a4c989ee20290a6243428cc6a29b33c8d7e17cd73ac86893204e7070d620285205372357a644892f2fcd798a2248e020bfa8a6ca88bf30ac632ed))
(br 144
(br 76
(k 7 13 0x6b67c7c7fa3ed71063dafc41c1c8da0e53dd6409073adfe41c3d8bebf9198c3fa1610221c831fd4b0799a4614b1f0833fc1cd705f86a46bf8d8ff0a51ee3e2960e7f699ee246bf35ca1a6691c1d5f6719e33c86abc46d9e3d646d33fc7f9a74f4d87b97c20dfe69a94339a6cf8f886a025f126cf2167b9318da943389b20cbe31c8c21d4a17e46ff5f93d2fc57d3daf53)
(k 7 12 0xf74190769a1c7b85f698eb1b5075798c8f9ae5f9058391f0c682c1cbf8c8cf17ca99949dc6467a0e41519a990731d8c8391f8cd446ba3e19e43957671566383cb42fc975894a5590e35cbf12e5299e65c7ea641cc71b0878387f65b4cc333))
(k 7 11 0x34c47d06444ee5fbdcb491a8cabc4b51b58818e9f23a8891d465246d2353c7989797f6b8d8bf2be476713646dae1626d123ab9fe615fd4e6248e029919e253673f83fd1d7e8d90133888c6c98bdc923dc8cc6c24652246221635398cb4be13c630bf222cf96c2c67cdc88c6c2c49b3f89b678731fc675fc8ea2fb))))
(br 134
(br 59
(br 83
(k 7 11 0x204808ab8893b40d544ed46439564c511449314893b50d235288745d032d0a32fcf61bc98c450e24617e43d45e6615286b1e6a321d031929a8b90e1ef4f3ae862fe462434f698bf4bc75bdde60d390c7c79cbc3ae86699e650cf397bde763cc34cf37bcec41c8969a1e1e8d)
(k 7 11 0x2949da1ea30d3a7a7640511151a19e669a5d5605d4b99e811226f4d8b14444e5ef0110228a222c4bf8cd454a10136a948ca5aa8a043e90117511449024f15180a2225a6b9d69dc7d0f409ec888a296a454717))
(br 139
(k 6 8 0x1691ee53e7b512d225c9b67ce447d2b4f4d728651a474fa8c44579a62bc879e89bd45464e459495dc69e9dd456319)
(br 125
(k 6 9 0x18c588a32c65a48c58caea27b896ac493a56f72fd3c526329894f968a54c49897def2f05890e7ba949b2faa2cf)
(k 7 13 0x34caf11f41bdc43cac14662908d741c24248ea3198d923136a3969ef6723e244ff4d91b465af5312f3fe427bcaed64043cd3b48ea31921691c8441936f71194c50e7b9690eb8cdc6432ba7a6420f3b3ce3209e46d0b48d467ba648713d1e91a13e32f3b3844cbc47d2146cec4da7b2341c42d3b4bdef4f319232428334c7f8f7a792f484f79d98c9d9233593b7ba6407b3141d064bd3b69a1e56a7))))
(br 128
(k 7 12 0x4bd2114551d9c6b891a8cb14863e295079799f3b1ae1fc6bc84d63cc8343891c84555392133c6295536194195198f9f6970658f8656ba9487a3e2426f43e9f2351d445399e26c4d91a738392191abc41d0e41d4f4ee4226c26c7714e769758b4c4aca8cbc8fcee3a3eca548c7d9433ed36cf9c8879e8a1a94cf48e42f7)
(br 140
(k 7 12 0xa72bc9b1519bcf41e6671e73d34d4a26ccb4b86bcccd383a1c33da64cd5f050fb1af37a88b8a5b67544545d6d7b1a8c37906518379b53650cfb4bac48f9ae3ac29c9b759aeaf34ece35c91d3ea23151f35e7721)
(k 6 9 0x5450f0d31ef514d946cb14a4cceb51b5c53e5a1fd1f33ec625b4f7b8678b1292f775a6c7594f91a8ea2fb1ae67832937633dc99ac72d7596353d4352475cf453c32d8e3e4758b5135e0f21))))))))
(br 105
(br 139
(br 128
(br 157
(k 7 11 0x2848fa72a58af90acc4a9ee10629a9cb326e42cf0876596626d9e1de57acc1ed664db3d036b0ef26ca34487f47c3f962ef4b836bbd4e9f8ef0ef3cac458946a759829a344d8515590279166952c59f3523e485de6595e5183dd024b0fea3538254a34092ccb1464a9ed6623f4b11a589024ccf45387925c73678993fc842059e8fbdd3723)
(br 167
(k 7 10 0x91b149a9ac20f35858d6b10c510758a0e1620d9e4ad2335abc85885d352335840a5c369bc8765a8c4adde4ac9c92f0b40a9c678734e49cdf4de12ea73dca5b3c2f99f6b2727bdf502102a72faa5b3e6a26b4b2064acf41ec86469b)
(k 7 10 0xb152d664ad2a6f09b678679e44dac4a352d67111422cd4621695a5d2a1fc4d9661fca783bbc4db3e97351462ce964dd1f41e1625d9615eb315e97959372967bcad368127e2bc488baab32c67a6e861fccf9b91f0975391f4d850a9c9b839fc1cd4e4fd1f4d83c92b51599bc59936cfa591f4adef1d)))
(br 140
(k 7 11 0x13910288a0cf310f4ac9194af37790f20d66276833cc9d9d73327675cf502a71d6998eb4ee3e9586b2accb8789b0daa7b2d3b26625cc69dbad0648c17e4652d142bd02eb79ac44392a5588fa05034d875a9c81a6cfe26c95578a10cb3acde91ac5110f34d8a719d6681428b7d3c9dc7c8fcac52a564ae8a204a59d88175a0c508959372f40c752ec516626ceb1624e5022054b3b418a58e89dace1ecf)
(k 7 12 0x86d2d3d1de86a96910b353a847792b1430b3ae1ab117a28cf7a889528cf74889729cf75083cd371f41c3bd365395e4bcac6589b2bc9729e574f23e25ca72be56eb58c8c29dd64d8b3528974ec3152eeb6589b0b09fe162cd9e5858b1d83826d9e9104db3d233b0a52369da66976289b244246869767c75df211963153627a4dac448b1426d22cf778b325ca5996598b195c35d711)))
(br 83
(br 119
(br 72
(k 7 11 0x121132a32c451894c3c88cad0e58cfc9792b4396228cb187cc446d11438879690f82a24436523589b5193b588630d72b26c7995147cc71b2ac559633b90a0a971334844ae3b0114287ca50e58a0b072462ac9b8f81765b5183896aab518d843c6e76cf)
(br 128
(k 6 8 0x922641ea06a32310f23a1ce4307a1aac8f94f19e4ca6e474b0872250a36850ac491a3b214bcac3f82ea34814b90f4382ea5c3ba148c9b5633b)
(k 7 12 0x42cc4a52766d10e3e84bc8542185024e5294150a3153b242a12cc7459846e5288a773d43810e5592e62a78b39da156210273184989124ed66858282250f1b51c3c389625091f14b91c3455c3c1cc25e7a9b3583d2856226d4625eb3a150f1b9889713d42899ced2e811460f497589b6321b48da5652d2b1031b39831c6d5e4d89b9da5e42f3)))
(br 89
(br 128
(k 6 8 0x6b21c26440cec468faab9085d1b562972328ea462473d95835c8d1f27655a972b86a144dc408db3f85881214486327d1218c9b676a3)
(k 7 12 0x2063228c40c66733b41c4463e436422b70d1471f9cc2c90a5218c9096282cee3e24282ce6161292be63072ccac4282971f4aea2852845463e85a044ae3290985ea10e6110b52d0f514860f1d216558f59a840ce458a5e82a16562469592f5593d146b19dcc49588710ab12848d9dca61b0f))
(br 59
(k 7 11 0x6d1f45590e8516243a444052e4050a21d228d09ca02872ae7e3dd018784b5628567dac9d87a11b8892b9490f91cc4428814bcec9da468885d94bad422bf2b48c43c3c7b8cf90bac25e3e43897102857bced1b5d10b448da48c3de5691cc43dd1a4396329162439e71942842d0e589597bcc41b6164ee47211421ad1b2948895a16b133c919239088d94a449d83f95a4685c052f4f)
(k 7 10 0x2428ca0e9f3f0911b5072b15f3d65626a91cac959074aee30ba78972167aa45011223dd214bcae76632369d93f20f4f85897a169da149195a1c8591f9d92342e024ee1ecf1124d9238088fbd642151a791f2433db3cee3242cb4aa30113b4bc84484f79da6a97ce4a8c6656f3))))
(br 76
(br 119
(br 128
(k 6 8 0x46443cde53ca149ca45591f46467c85033b10e518972569dc0e431d0af878af26e9b53e420513fa6c35abd2a25c35abc3fa6d620d74f08535abc1aea250a6d4723)
(k 7 10 0x4158b1d0f39198a474f367c6c9e93625e571f1126289315f2358c3c5791b43cde254a3142b1918652550f28527291312851f498f36785ece50f11248cda6792ef358c645292e2ccaaa5d6225653cff47d4247e76972458a3cc4da459f21))
(br 89
(k 6 8 0x20d0f21eb11217ab3c2063e47d0606758a0f3116240c650ac523e486168e8bec750b3789723e87a8c4852b35abe4701)
(k 7 10 0x67bd40da9b42d9f010519366d33e031f13657c1c2c55f2b0ee418852435d4d895a5e3218a67c6425d8a67c85ea2c4af062cc50a9b8388fcad0b23e48c6f959aca32bc838be9be3e4e48ea333f1ef2b0d63f90753d9f2191a6e02bd090a5e9e23b1924649ca60e4a44ee9f194849f99e126874860f1d12e4786b5781ad5f4f4dc8e0303)))
(br 153
(br 119
(k 7 11 0xcf22487a0ac521e9c922b10b32bc976292b41d6321464598358f6854e435c8d5e43d463cc874ed2f010b14988ea1e80a156612635c048cac54612295a3a0d665c8e034f2728ebfd2e6f11920a8cac4a149887a1c8f5994f2333906b58a4498a32599431d1264650e2c676f327653d2324d43014b88c94287a4c8cac425e9e43c054661)
(br 89
(k 7 12 0x890ab4bb1490c1c2149762c644a95e518cf31495a1e94a325290f51ac50a0629624b8fcac3cc752e6f04bb16627a9292630f8391d25c33e73214ae326111e23c8742887518439ad5e2dc47cbeab20e874b8792323ca141ae1ea327e0b725caccb8f90e57a5cde284438ab3ca549f91e91a0e1566592d3b8fa5c8f88787a8cc301)
(k 7 12 0x23d012031f1313ae3ecb0ab30a030723e6590183d2c0619dc063e157018388fb1596971013c883cc50142880adcab3091f1d68fa58cb41d2918a58c85190614790655885d3c5bc7cd7014bcac16224495a5d8b07578404d71f32d4620e7f10114f3d6026b8f91f658a14a5314ad0183a5c2f90f1124ac895bc7d9610f2fcc60eab20229e405ea6b8f89fa3ea7c0420602f565a8cc2bd)))
(k 7 12 0x4fe1622450946b10954152ec58facc679ee3de570d15e43e8e2b71d1270f6299eef23e0615192b4bc35ee15f2b0f747c3cc2e1a83a0c2563bc34efaaa0a9158877abca39de2ce3e9762c844ad264eceb16ea3cad624ac4852f032b68f94a13b8fa052eb362881abc77a5d9f1923e83a1617c6d0d6af0d69795857c6d3bc7c1dc814b8931ad5f2b86841d626792635abe0612648cd6af1e687a8ddf01)))))
(br 87
(br 118
(k 7 11 0xd741c13e6bbae320734ac2e03170103398bbae3210b6ba3b318392f12e950daa322f0b80acc27cf22552223c0f32947557070dabf1624a87f4760e4754f4ee469b0aa36ace03031462626b24c8c89f98ac48c89b98a8e3626cb309383a4456e524a53b918a1aac359564da5436966a30dabf8ec04409362ac9e9ee7e9189b59c4606ef)
(br 83
(br 89
(br 66
(k 7 12 0xadbd50d46501519ec9c9198e90d87a026b21a808872063248c91cecf6f31019fa1a41d0d0d70135e7a828d790c2c195021bc65ae9434cc6bd5cd64a440539408c54a6ba8713d4a50105625d461e6b978d782835ebb0d086f390cac2067a216d7828f32169eb5e42eb)
(k 7 12 0x1424c90d46cac4684a64280a3435c37bce4280a6441a848290151a04aa2028d2644ae028136ce41ad322034535e16284404de99959cc3e890a027d4c92140471468f31333ce56859d7212428cc150297))
(br 119
(k 6 8 0x10f4a42850a7b1362051b1029b4b840954329427326682a5c988bf8082ecac98a77332771b90a14f6f3)
(k 7 10 0x919470b119419195193248d9eeb236919367aa9e4bd238c875ce42342aa86435d95bcc2030b48d463d42c5214f633237992b35c799af2113d79c64868f328daf3975c5c399212c5062fe023d487c6453cdb015182c50d98a721b48590a0c90b5dd643446dae214bf2c657310cf9089717e7b33ea262836a0d631925e4ee460cb21859238b9312c4f795c05e6bd)))
(br 139
(br 128
(k 7 11 0x40d8c3792b50d07409cd3626cbf51c2c2fe464dcbf41d5656d072b71127eada0e811079d89ea426ba7c8d37032460f74dc8d8af313642d2a10237a542549b409e58a127b5cf43d87b8889b40c0c9e93d7a8999dc8c399574cc37c9e7a2153997cacd6b3)
(br 98
(k 6 12 0xb116321090a4490a55d6485666f1d65984cd5195accf3026cda2ace5066b9e6eb8ca040f29b588167393cd033d136b18c8eb2ce43230ef35d035589b06f42cad6711)
(k 7 12 0x908e7071d648ceb7abdc435d610288c3536216f55989792329167218384c9ec90c2c4452aab09f8cbadaecf2163bd07256f5559d620e86a72435e695a6c95bae463cc20e6eeb3bc5589f75c1e4226c9f99eab1230957aa0e56eb8890315b91bcc7993e95bae32b1)))
(br 76
(br 128
(k 7 9 0x19e2326d1428ca14d723077a4e3a8c88ca4e562cc7b095499629b91bcc5f836a564228c9327f23868919ac9395835cad2159c2c41d56518d633c6b4087b0a2509629b17e4d91926d2b599ae4626c95c643e8b23590b6b9952703)
(k 7 10 0xd7166868d79089092d41522ef10ab394a4c9090b3cc4da56eb86bdc86931484f5598b324303838b340c952169ea0e8cc85aecf1e6485ea1374f8684faac49bac8cc0e0e3fc215e64ba4c4d84da326d51c8ddeb1))
(br 153
(br 55
(k 6 9 0x1ae83c2c839aeeb1e62c4c524dd72b10735dd69f1e641dd6bd216958d724241d0a3cca44695143cf3014990b679012144165640a7c90921428f24147940a5c9592b80894a432b83a558ab3)
(k 7 11 0x759e71935c759570702c4e70755901465e610a9375cac808eb6b858bae0e9f126254cf0eb90b1475ac6320b195cfd2323cd7809231d72912975c844ed5675c660f031ae679212421ed2b8889d90d0319628790878c8f2c51239e87b48632286566b80acc358f646d46155415192fa1e9379835c0490b1566ef))
(k 6 10 0x33c95b141ed8a0f7196784399e9380c0c315013dbcc9585ba4ca38685192701818f335d0759c2c9589381881599293dccf12340d2b2471941ac61a33c40e42c56b92140cc509190a4e0eeb))))))
(br 81
(br 128
(br 123
(k 6 8 0x9945e3e4344dc5d7ef30938879d88799a044baf62ecb1290b794c9e1a13b52a474d08940a1e2efb)
(br 60
(br 125
(k 6 10 0x13f2765647b2fcc72715621c3fb5d031729648e4e49e2e49e1a21a894667e9f11747d3f4cea235cbf25d420c68cd3cd75bbbc8ea462dd3b2d89aab3274452345e6e1de9fb5d0f0309f3bcf6b3)
(k 7 11 0x10342c43ddecb2167986bbcc48e42cb4f88f2fc3cc87ced4a9fb5e061ec509aef3252cb7787b59ccc2067e16681858448aeb3818448ef4baac559969f12e8106b658cb0d7036ba94ca48c1366d65ac491a2289488205ae5f966613dc5c08cccd02cb42e2e127918819992349cdacb77855bbc50afe06ed))
(br 159
(br 125
(k 6 11 0x544a6a8a21c40b5ea31922e45c27c51449371f48eaa17b1f45cca13e53acc29d6681254bd8ccec8b8d7888bd35e9e4d8bd8c8a697a2452a7b5f8a2c6566a1)
(k 7 11 0x24c43d26991966bc5ca710f4ee2e205da1670b5389dc5c32d023692aed28da435e0655a1617b3345d960b376c0c4a96629d7b0b5b92312aed1ae659174cca73b567631db2f9dd540c31f9d84098517276ed6589381c642f59632d2e29c9120640cf37797a613d899a14ed29d66a1))
(br 168
(br 129
(k 6 8 0x174650d74b8bf22ed752a464dc87ccd2f21e97ced66610b356d234c95b53dda2b71d45d23465f66d0529134f5f917277216b8a14656655)
(br 135
(k 5 7 0x993594f4b22e4c9da53cec4d5662ce2f0b0a51b4812262ecb)
(k 7 15 0x17a53e4247d670b11f599da2cd4f2323e8ebec90a461f7350659abd479a1665a474f26e48e3e242cba7cecda47c52d3c1fc8f2feb7351f659cbe3b1724610244bec618f91f5981f665994f54ba6259c7c32a9e5fc8d195e8328f64b8bf91af41951930a469f2ce42119225971f4bc295aebf8b835cd6f317a1863e14ad78bb2c12e43d3c43a8e678e8b38cbeddf33)))
(br 51
(k 7 10 0x1434b1970f14f918a193bcc2accb908cb5e83d5431f43d663cc2f5422f61ecb77ccca79214c8bf2cdda2ac6ba9e7b30c0c27cca5084f967278686522446666a11aeb7779352dc59a8606fb119449da3687a308a14ede617b234ec17b3377c3d962768facd171122cd425bbbdf763)
(k 6 8 0xcaa548c43ca250c349887f29e46bd05f8cca12ddf648d3365bbc8b93b93a5e2666f29dde2771928aa18f93b1eca732e1eb3))))))
(br 140
(br 118
(k 7 11 0x13e6bbec09d9af3d40ccd0ecb1aeeb25e13b40ce63e0559dc7e6635c968611b447cca53a0672eb43e2e32cfb1967da5c25efb48c194ae53ced0247cb136ce460d231431f3fd9620c9f7d9867eb322e9490e4fc93a7ecb919274e430a522c64e9f13321b5df649d0f1024fd4d36b5e36ef)
(br 83
(k 6 10 0x47ea24f67eeb21e13b45e3eeb6b887d451b79c3499897a66d78d8ad819513637dccd1b79bbc43e3679af44ede62733f7d9170554cc7c2063ed706f03795503518fbcdd6b3)
(br 88
(k 7 11 0xeb8faccb19e61ae0623e4193e79acdd665d3c65a06242cb598cb778b3246cb5eccc9d8f34d837a0cf327dd63bd115593306d2f672832769f0b399c3d97172065997a798792729da7ea390399a043cc344fe3e2bea7c0d3f9990316f27a39b42cc973caf53efb)
(k 7 11 0xb30f346dde48cff1e6ef0ff75acc759233ad674fa8a643cccb77ccc4193e5449cc46922c693a7cf377bec3d86102aa0ce63accb4b8c3514096316375ce4d788c5c5f9ae7790332ceba78d71e69527c93c7df617e6bc0c5b9054a5966bbbe6693))))
(br 152
(br 119
(k 7 9 0x589da9f4745892d53c3c588891130f9991176b2c87a662850f4cd262ad624cd0f53bcc2263e14329868ed27c449da58a4448cfe22fb050ca44b97e9917e50ccd2658844c3c968d732adca1538186ce5ba7c26d6e910da9e8b744b5ddb1b)
(k 7 10 0x5997b33096a2566ed266538b346ddad723e47c3297f518d89fac57a29c2aa253509dce4f385cfd66fb0b13dd422c45992d2857f0b17ef74c8a109fa3ac4598bf9fc2c0de5fcfd224fbddf64f46127a8107718cbf489ae87cb45f897bcd0f59a854f0d))
(br 144
(k 7 11 0x23e858bf236ef1d6d74c827d7e65bd4d723665bbe66931179f9d653c4cbae1a2865292f1b12e52b2ceb7abdc3ad361feb3075a168327d674f868a13fc8193365d3dde166852448d9d6418b3999329f1d659bcdeab127e4ba360ee91919660ee917593d2fde620c913cceb1d647d2f79acdea23b1b2968dbcdde3bcb307b77a7b1b065102b38fbadaea7)
(br 136
(br 125
(k 7 9 0x1031daef0f253ddab31de3b5671d09e9f8958ba062c44390a3ca25668327e224818b8b13b6064a4a72469fbb4b116e8ea25de9127e76926244f55888ea1c9f92e81d3d124a4f72068ba92ed252f51350fe55ce63e8975a7c819d69f8ef538eb4fc9fbbddad7)
(k 7 10 0x99b2ceb1da1daeb6bacc4d93f3de9e27dd62c6eb6bc5c29d6623675d44911627ba7c3dd970f8bbd45b89cacd421962cdd6b1196245d6f78b91b3ac75a44d753c345888dac62e2530f1294888925daf1b539272b624eab9f967030a5226869ec6c2546d94c8ddaef))
(br 80
(k 6 10 0x1d63d94f0d1224b89135dd62fcd73da547594f8689748ceb7a8917daf43ec49e36bf35ced23642a9cf626d4f32c4ab5cf54bbbc5e89fa143cd0a43506555389fc7cfb4f5dab3)
(k 7 13 0x45c50e3aa78956bbbc3297a4abec998b32f5f68bbd41238b9f6893d8f75e8879af2d53c345e87b89f44b2e2e0bf3dd4448ced3de2e9f22ebd127037d858d1bb394e91c5dea40d230d78dadc76c3dde224931238b875bdc937d8eb53cb61a911238b9172cc3caf5ea0da449ea9f13e79acc1bd224faf5f646ca79eb51236b70a79ec3dde2143ee9e6d0eb21f238b8136b736a44bd7d9e61ab1)))))))
(br 72
(br 144
(k 7 11 0x4a53e62b5c5884fe529383b2c2f4b16581fd7a58c1d6e163075583ccca67b5c18596f51966b8ab32d63074fccc3d59e6ba644d9ae27c9b6591f1064db3c33d3ecb7a8cb35e0f170d7408ab126398fe1cd56f513149832ccd570723e95b5d3ea7)
(br 136
(k 7 11 0xed0b723d96b123e47d4b25267956b17d89329ca5bb465a52b11266bc16569f16247dae3b4a72c4952462aaa4bdcb139a7df625ecf2aaf72c5eb17055bb4b120a292aaa255658b3df7031124a94e2aca77b831bec23c9f8bb2c3d5f653aad630d)
(k 7 11 0xb71562ac53b5ea22ad431712b8da3e12eb112705839233b491ac4f78ba7c6587db3d3612a58b2cd74f80e69f58bed561eefb5baf47da0f0322e16e937d87d8decb27cab2dd2a126fb13e8bb2c7dadc1fc5f23df645d9613efb5b9e5623eccb1f6b77bc345b832cd795c6c82963074f8d725a82963072642ad622369f2369b67bed7a07d8ab53d1d0b96ac47dbde1b31)))
(br 107
(k 7 10 0x11f4bc1dab38c876926222cc33e2295a899c8690d30a322ccbd436624349588cb42549abb49eb3d3e869315ec6c999da1f676d44a194895cccfb3b622791293c98a16693314a7b3d32079598799e53e9317ac523e8cb3e6629e8fa3620656bd12d8facd4f21)
(br 121
(k 6 11 0xa790c7ccf1218c858d462eb30998f91f163175991f6791902ce77198fa572146cf753c342263e4659e45deecb)
(br 79
(k 7 10 0x588d7333b41632941526fb058bb60e2c5f6ab28645ced3583e9da794187b50d1b4ec444b14ecf27ba0df6cf0f20c24ccfb3cca5261031926683a3e6723e41e672d119839078b9f6795891f2c458c1ddab31174a8869e499c8495a43054991f1f51720a41506fb6783cca4cf10659c5ddacb)
(br 65
(k 7 9 0x10322e5ec7c8bbd42c606fb0ce96917162fb3c9437bc341ee9cc5d02294cf4a97acb040c665e2049990897a4c4662e83ac444666908fb17a6124299a8c7cce20a42a4c4e4958fa0490a644c92b76ac65a3148b9117dac47da4c49886c5cfb58ce4f2b3)
(k 7 11 0x1cd0324c4cdee4cd8a2469576926cb25e41521a79174cd6220a97c645bc858a44519768a89bc8126440b14ed2524ca4c4462e4c9dab18facc7d9562f4fb6788123ebd65840b14ed22e86ac48c8fb4665e2c62f5110258897a248118a79132b1a8c7d6739))))))))))
(br 144
(br 105
(br 54
(br 128
(br 76
(k 7 13 0x19e379fe7ad74ae877cc43799e91d0ea31d07b21cc24891f4b9774d12744ceea79ea44d2740d3642cbb166cb1435363e4c52789a6cde29e533d49b4084b9774f27ecb7f881d3cf52a29b91d5429d0e48cff35a3425e4a13659aee9b19)
(br 83
(k 7 12 0xa59766f439f42569da1cb123eab77a44196964ed760f465ae92b26e1a8109dbbc839fc4fa58869670b20ea7929534f39591f3ce764b1221671f3bc96ab079c34ba9b1ad2e53c3d494a2f4523f3b2ea46b321691a1e4ac9b9d8aba7c35768d)
(br 139
(k 7 11 0xb3216359760d6418a74f41d22af0bb9a867977354694f41d22ab1963bd1f50cee0cb48e774d8c865cd523a7885cd47f29e57a462bd02bb29ab183a5c3793b32d020f33548c659bcee47c4a95e4b9ae9e13ba6a5e32a30b14891d4087f08d67cd42c469a6c8c678fe8129867d0d3f0ea678fe53c3fd0eba286cf47e96731ee534bed0cf38fa5c50dee4945f6bb4367c9c40aecde9b)
(br 146
(k 7 12 0x2343d95612e4aacc79a6cde3914651d35166ff4b8ab2069b0bb4d9bd1a184cf09b2ae6a7faed2a692069591e2f60e12e48af546196958778fd3453c4aa9f1f3bcc44885347b3c1852b075585d99e838bd2a6cf8fa566f20f034d843956972329521e5799e7f8bb37a34558ab298bb379e567591664892a2cd031bd3642c434b33c94d2eb1)
(k 7 10 0x20683aed2247abc359769713b588d6a30654666a21c8fa5c96ab1660c293976955789523d5629b4b1975d29e8c9f452c658e8f5196baa69854614341d7b350b32ae0f5d0ef53d2baba871d1de4c60e51c6f9593ba7d352f33)))))
(br 122
(br 83
(k 7 11 0x91a443ac1d0f20f1d21e4c889a22cf47d235d12b1d60e87889a0e8343eba52c978e84cc1d76b31064b97625c38aed1a0f375a5647e764dd754b19e20e762771f79a5d0223f5d12f9493f8fd2cbb11a55a5d230d)
(k 7 11 0x33c3a966bb16616687529ee2cc59a959e107176874aabc2ee0e9728c79976a5999842452e4d865a8c65a5c3a97a9b7b83ad2aaf25c48a4a9b678439364bacd766f15d89a1e4747524427c1c59c3d9e41c7facd7699))
(br 134
(br 83
(k 6 8 0xab4a44f12eb12528f9298e91f2772987bbc0c655cad2e14c4ed1a559dc9b5dbdc3de869b88123536504859d68d838af52c4ed1a42ca0a775140a5e562162063e972ee32f3)
(k 7 11 0x3fb1428c9b25d6279c7c4ad2a4d92ecf1363cc4dcad2ef71ee488774b8f34daec52956245624ac91276bb858972ac559dc2ad762acc21dd634f7b9f414b4f3ccff5d85289525d63033cd9e276f38f8bb3cd2b8590b2ad0f2ec5288f558b14bcac19f2b4b8612c5464ec46d6511559dc468972ec97cacf337a6def25))
(k 5 7 0x6297725226f719f030972ed662eccf81c1c8b94eef))))
(br 72
(br 94
(br 128
(k 7 11 0x2bcab1238ba6c4a95626cfe26e067b0d60f72fc5d4f4d8f506ba5855859dc9b8f8531dcc50ee6b2168f9fd9615e8f8dec52c457a3e1bcbe6b95a5c5589b2ae961fe0632c9b20ab10b12a8c2414ba7f4bc1c8f86b958831ad5e4ac9901ed74ea414ba2ac5d36cf)
(k 7 9 0x1dc2626f2aa6c3099e06a92a5d6208594e9e9726d8b0718a12f078f84dbadee20f1f206839630b2563e84d9bdd6f7a7883c2c3ba564d8ab0778fa5c4fcde9b75bde4b0d03ba8cab13f37a6dd632d1f1ac659852e08a2a88f955329b1d68391341e66af21a26e0e3fd0799932976284ad0635abc4a6568f94189a0e4ca6d9ef5))
(br 134
(br 83
(k 7 10 0xf526c46cac91a1647dea3cd1f4d97104b7bcbc2e94e56971053cd3647dea1e71f1e6f795bac5d92d414f305f95976638f843cfc14e7f4f85c1c1ac8da765331a0eef2965d853e17392ecbe23e7b9f43093952c7a7506b1ea35d61027d23e35a352e77)
(k 7 11 0x11f75a0e7514620eb14d92eef07ba8cbb3a9dc8392e26c8fa5d8a4adee950eb3ba0e1ddee2ed0b12ef723e7b9d62052f2b217073bc8f8970c23aa8e1625dee5d96277a79f4404bb1d6f742ca61bcb13ae561ec6f4d87faecac9ff1f2570b8389b0a330a065d9ec85977070a38589b7b98aeb1764991a58a5cef25))
(br 119
(k 7 11 0x1050f69184c9dd2e83c0429dea22e9714e4cb3e020c58399f0519e818af2ac9919ea73189b25c4ba9cef01aea34538cf19e8119f1f7a91f4cc4ba9c5594ecf3160b2d20e05d94a5d4e45c828faaf12ea76284d9571314f1122e5594f056783d9332314f0714e55b3c28c9b2664667c9c4cc0c4092a0d71729cba13255cad3b3ea5e031d)
(k 7 11 0x12d18b1d83c1483883907a2a9c3599ea2a6d1a1ec9741e3b0112333e021f43ea3b0183c0c4d896ac40ba9b378c2cf05396a3a574fabb037a6c7ac5838eb25c22683a6cdecf0a6bb17667c75ea0979587b25ccf41e2f1d0b72bcab958f61572b4b9032bc972ac2acaf3fe0abb839f60295))))
(br 139
(br 128
(k 7 11 0x26c97067a35565181651acf4d82e93b468fb3529a2347daec8d2eef12e6784d3d877a0e9726d1a19e9b37826d1b5d91a547799e24e8d05da35364adacde2544b974589f40df273586f678578de975da366a25c379361acbb4ba3646b3093942cf2cd364b8975189719e9b2e850937071464a936b31660bb430bb0762a5e3a166972762fa6d1a81)
(k 5 7 0x41d768d0f7899de879075dcf426cbb8ca3e7788eaee0f05))
(br 62
(k 7 10 0x978388758acc58bbc47d8a779d61de8c8978fb156624cbb176475561768ea5d66c52c60f0514f839d653e1629452acd7614c4b9ddee21c9358c342dd2a156ef17655a560e234ac86b34aac498ac9269ad3d56774b857c2c4f6172723f3b0b19dbfc2de0a318cb4388f55ccd6701)
(br 146
(k 7 12 0x8d11b07055b15d61e6589748d4bc342ba26cdec58289708f314a7078087b9e6808ff5da5ca518aeb1768fa170786a54589763fe022570b2767fc044aaee1a20ac5105578f5414debb127afa7e42d478793551d5e4cc4bcedfe1ac859fe9723e83a6cdf0146acc1e6977b8565475592b20d2f0562962bd)
(k 7 11 0x1df3d1df1d2f418b195ec142cc679ee958e8a320e975ebd41272b3ce969c87bc74f34b89c9e69b24c972a89325c58a6ca514a7b89b15f2b6798a95ae89b5dc340f3a0bbcb3103019e88592317602b3226828519ecb32569780bbe3a14647cff41d2ef55e879bd5014745292e4150151bbc12b019e87aaec1acbb4bc051a19e5dbd44ac063ab320e2c4c58c859a5ca37aaf4df33))))))
(br 117
(br 134
(br 83
(br 72
(k 7 11 0x3149b25c8d0b77a89320e0e4f2167a88383885a8f054dcfc1071ef43a0a0ac520a79a36e2315af2b226468731ef133cd363dc8fa5307a1879bd449943559770707a3cd769ba8a7c53e16629514f88594c29eb5d0ca6f71eef34684993c94a8d6e77)
(br 66
(k 7 12 0x7718a3fd1f8cacc35d664191950de64f0aba192650d666b8b341cb4559ae4990647d2b79c6cf7055859361bca1c3cd75b879c2c0ee811d5671f8ca8c28e1e50ca34085f43d6628e7e42c3783f1bcef437baec89926217195190b26d197988d28ca7a0e95a0c79a6d7a1e683d0c83b151908383c2d66af)
(k 7 9 0x2041bd669926c8d0813a93279906a3132146799bd022ac839e64f043a89e66b1e6f746aec2ee862c4f735ce635d4618a812c4cf4192923e812c48ca16992ad660f50b26c0812acee3e47e571912595aca94a35e697)))
(br 76
(br 72
(k 6 10 0xd72ad290fe1b536b113e57a3e53e529390726c389366d0d68da8aec4d84fa6d760ee9b1fc8d65956f70af2ad362acbb838af10557b5caba7c2c0f48d65976c5)
(k 7 12 0xab1621fd0b464c223606af0771e66b6792b32dee58a5c4f8f74b956938fe41e161026f4d84da0f512869d9739fc7c599376b0df4f8c8711fe6b46aec858a09fe777b88cacd291af0b166b108f99d666bb14418c542ceecf12b65bdd2e119599bc59881aba7f8395d506872d2d66289dd3e3267136f75d87ba6c5d9622ee527bd0d191665d93b6bc2d5e85))
(br 146
(br 98
(k 7 10 0x235410b3a3a3e418ab879036b9e429a0625d03958b324e0e4d837a34daaf0af498b34b956528598c640bfc7f9bd3613b4094a55a5c4ad5e7f8de8d0c69b36aec544f71bd6e2ec9f9feb712b18d137b8ff658f7415766f4d883a0441e8e5b881cadfe4994c35e5650d36839bd5e91)
(br 48
(k 6 8 0xff47c40d77072a28f99e2ecaf7bd0c54576678a31b5ef270f223dee578599ae9729e8f966a323ebb3b8af2ee0f0b)
(k 7 12 0x2ddee2ae169121636aec5d8f72ed2235c6b9569117a559e6f733cbb29d444ac9e6786d8589396e1e536f7079a79370b5192d0de8d12d4da042548d2986f4d9e5761ae5191fa19365789b2bc4d9e66fa8aec2ad1e2acaf89a563b831d0d2b44caf146bb12ba88afa194d36f70a32acafa7a0e3fc8f1fc318ee6f4dc2d2275)))
(br 62
(k 6 9 0x2bc57aecf70af5892b7badc429761fea32ee3f190b72be522325ba8c8cabd6216e4fd0355a44127196b87524e0eaf85943226b70eeab7b84faac8d49caa91a3fcf30b1563ac65774f)
(br 140
(k 5 7 0x8fa8c8f87767a5cbb23e2057626c97679b45998a499e65d8b33ce3e85)
(k 7 10 0x3dc5d95e7f9eec509326d5e0fe40a6d7641d1f14d62cac83d3d2e162a30814daec136b13c8f340a5c4d9fcda1ae9f20e5b86d2f536b116e57bdc5b95ec512ba69e6bb48d44579ee679762ec4dabd8a1762ed3e9109b7ba8c62976679ee971e8b32bc4b9662448557b1457bdccf0c587aeca619641a3ef526d071ea5da3e83a7cff43))))))
(br 122
(br 94
(k 7 9 0x286f70a740b15070b35899e4ad071670f629e48b94e2865bc3deea312e4c84f4686b2cc2cc834bb14f2af1365589f6591328689a2e9b1464db2dee2dc45d3643d06af6288313ecb0af4186f4dc143dd3657c4d9e91)
(br 150
(k 7 10 0x8f853addef0f0da2cc87a569527cc20f787a569514e41d1743d8ab342abc59a0e50cc541cb341943163074f8c5254679628fa7c2354e2dd621bc8ba049962ace1e9719e7ba3e26c7babccb628b709b8bac4578af26cdecf4a87badccf0ba4d96ea70539fe6644d9e8fd74658cb35a5d3e9122e47d3247ca7246cb133434f84ca344cb15660991868e37d0e0a47d432869f132538a7264da3c8c530ace0ebb)
(k 7 10 0x43d171ee53c4425caf678672bd760814baccaf62889a3e26489986869f7bd043dcaf2ec7227cb73088ba058a6522e33d5e0a72545d7614e21e8b9bcaf5dacd0a2668b93253a7d228d17615e5da7c3198ab3308cf16250d5e5da7ca0a522ede6b3378cf314b312ef311a47cc52cd2ebb8b8799762ee2e9509396e62d04de49cc52ee2e4fc3cd1aaf53acd0b3d)))
(br 130
(br 131
(k 7 12 0x49b145e98429e868c8952cc7535c98bce168514e27c99a8e4d96eb32f56215ef335e164cc495670f1435eb5d8a97094a7d4e2dd2d2f56225a951565b962bd8585b8b74daf58a911190a79f95f0b3155d3e8b325299d0c9f87f2bd2a59c2c494f2c5968b32443164a3e9e51abb)
(k 6 9 0x25687976c510ba6c6442c2bd6294881d1d8b5d3e83fd1cb712ac524b0b96862a54852169281be8ec595a5c4ad624952b678af0e6b762a457ad7))
(k 7 10 0x5dcf52527a92bdc07557aeccf92b5c0faaf58829abd9e16e9f0854a93eaf14353e5a917bc4c156949e5265894e0853ac2c3e90a45e5ab103aa1566a75792929c2c4de53cb5224f4928b353cb43e89f0dab353a343a9568b80a659a352f3d3e9e57707))))
(br 93
(br 129
(br 134
(br 76
(k 6 9 0x8598a46cac5fc8c1ea5a46c1c26cbe5054f1ee0e6790725c8394a67afd0225c9697caf19d668510b236562bd6b53e322172b465ae2351929f438383fa94234634f8ff235f8918f47f96c7fa35366d)
(k 7 10 0x8d1d5071e63cd4a54566839e47994a5456683895a5c9da359e6d1ae42d3b10b43b5c3fafd4a42cd714abf6790b59a0e611ee3de863fcaf2fe162fcb30f25bd5f0720f19a08f71e48d16691c9c156977b87b57c2c2c4da42c669e7d))
(br 128
(k 7 11 0xa2c5c839672519e91286aaa4a4c9b415f259d883936818ba4626c91a0e651e66a1af2315eb30c53c81e66b4357c1cfa29f072cc579f49946d744eed61f69e998d72ccaf3de2e20e59c9441e866b9671703fa5e0e7d3ccf45993625626cc5a799c62936f71e83e8c526d332329e2be870732852b5cb30c5a79f4838d73149ba785793f0733d5fa1c5cf31d)
(k 6 10 0x2949716667c94468a7cb4da3c89e9e4b33149ea5b4f35e2e28646abc53e6a4f51a793ec1c4ad19216b333daf05)))
(br 123
(br 134
(br 54
(k 7 13 0x4da649d9414ed3662c6c53853a0d3654e4e1bcb492f2ae822352d506a6a762cac5393747d36f308d5f89f505365394f2565f8ee4d84093b46a7ca72517e4da64528f398a9ee218c8894c7d14a994a877102628a7468a731cac5394f11b3137a6e5f431365f8a1a6c7f99f2b276519e6a1afe4a1fe55caca18812ae7ebf53829a3413695a184a8ee9b518ab26ca712e67a04a769097a187d4a8a755d569f0b)
(k 6 11 0x5f8bf96c9496d3c850319267718a83959962823cd226f4d879a34958a39d851d3e161868650de68153a5c29cee25e6f1f4f2a5040a650acf))
(k 7 11 0x3699f432371f09b4b99e1438fa5d8b0529e92a2e14e8bc7453a4a3cca6d0d238b9b53614b251e626e8691c5c85079d153e9128623ea1c5de628697a76f39292314f43a69b51a29a8e94d3694b2b48d8b011273165619e9122e8d2ba6da188bd0cc5918678da1b5320db4348e2e9b0da4ca352af5))
(br 89
(k 7 11 0x2570d22f0111af5282538a72334186bcc18a46bd69e4668240446bd62f3f12b86853a2e8d132c57a90b82cb438a1625c936294f1643d4ba3d50d53d5d43a9c7ac5d1aaf216798875193e4c89f26479a9d1a3d50d45c3fe5679c945193e42d324690e7e2570d4644698af59690d18a46bd48c91b01579b43cc3ce1a711ea82b168215120b01469053fd8b2b20282c2c7abce4a2323dc0446bd62e79)
(br 79
(k 6 10 0x252919b58b0111a62bd49398a8091b7a8a0932f579c7c8da863d6461eb5179a9c1fea79e5261ea6d10136c6546404f59183d4db511ea8c9e5e6cb082c96360a69920aa7a1a46464a28997aa35e707)
(k 7 11 0xf38c98b4120a545e7252a6a1a4679a9c35e0a35c4b946cb808cb04194f6ba8cac3c98a46c04a18a74698b0511a4ed418cbce1a811966b88d2669e3ce4a35e2e4ad0b45c50dea999682368635e1662c1445c993f91af58d8a512e629963ce0e5314a315567d1af173c8c5202d7126a1a46798c595c1d5e95)))))
(br 123
(br 81
(k 7 12 0x1ea79c7c09ba0c3502414ab4a84dc34f50fe4dc057acb1178988ea549f7a83e9e6025043fe4a2dc9ba09e61aa508bc8e26099659fd0b2065a55529e174f10b12d85986623cc53c2e7ebf13f3a87523679d04de13f5f8f53212f1b09ca04979fc2cf353a6e1a2ac99a86cb17e5590d27ebd65c9c8b8a779837d0d9681a6e0226cb70b752c6c2667f9fb2c5b95d136bda1c8dea6d)
(k 7 11 0x215370d15d49e562153611b2b26e02f31562570b14e8bc4cf34d88ba6c45d36f3809b44fa2e256f311781898a871740cda9b808a7264a1c5deb2320653846cac95c35e640cf33d501558798c5406072545c435e62157aa74da5c3cc86c0e5612246d0aab1e68389810b2b86bcc3ce4e09f92a2e435326d3982f6871742c4d36cf))
(br 103
(k 6 7 0x14f869844c926185071312641901435570713242d060f32b49b5c40676958bd4950d3086d23446c3532b3)
(br 131
(k 6 10 0x10d1365594f86ac43d9174d95686b145987d4748d498c528ef30f23cd1a933d91353c8d091a2893a79f44cc7430af41fe6a1f499a39b5560ff1728e588fe49a653701)
(k 7 11 0x12b49b5c2647d49bbc959368598b0d03ed1cb73bd561f52645d37011de16285a661a42c6b1332b29e48a2e9b17a1426b26ca7a0d4647446c5cf27b119132bf25f4f518aaa65366d80c8c6b9de8683a9f499126d70499d5321864b0d8590b26c0f68d4cd1c42c9b8ec8c8c93d4750d5087b204f26b2323c92546a4e0211a3cc94829194ae027d17a4352e4f9858ab3)))))))
(br 72
(br 117
(br 156
(br 134
(br 148
(br 59
(k 6 10 0x24cb73b46996e53c4c53dea23ef542eb66b93f819daa324a6b9a61bc7d5b90f4fcd353c1429e2232cd33792629ccb3f8a332ddaf7)
(k 7 12 0xb71af0f1565ba3c5d962264ed4dabc659365192545d563d52b1172ea6d5e26c7ba8c4d9ea7babcde1ee6f1ee7d5baf4898b77d86b6b85b09abed564d5ae631fcb7448659764994e35a343ec7d4994eb79591f0b77dc149585b965f68fbdc5bc4dea1bc7bbb4a71da9922e89abd369f))
(br 136
(k 7 10 0x8bbdc27d172adeea71564151720aa73b90547c55bdd3e8914649e0a29e3e226a7858af1eaa714e8ba6c29dea3eca74da7ca0a2e539ddee752563f93e3ee061f47bbecc629c4d6268dbed568291f09f3fbde2eb109f4d96e8f91b2bd170daab12747d568b9e5622aa50cf32747d465cc771f6a19369f15f65c9c5cd634d91b1747deeed)
(k 7 12 0x7dcb4a1a4e4b4b1a8aec2f4879dc26d0243cef5b82b142b54e26c568ff4d98e4a2c505a7882a062e56d131263796e628eb053bc2c5b95e538a7958b156863216b1c5d364fc632b431a6ca7caeb63ed1726cfe0fe891f68ba6d3e5353b3fc7f8cba38c5acc94469a74f2a6a79530c569d3c7f40c5ceef71174da16588be8f445c9f4d8cb3ba35eeed)))
(k 7 12 0x7b92751a7df71740c968b745cfb252d74f92525b133ee06136cf19e26d5e5bb142bd9e2de1615eb762b5d7b051ae44dee1367526ab13b5f635c1f4a745e0b1316e468449627d2268d9a935113a7936959b65a555dafb4f83ec4c1f4ad6785b9947958955828cf2c467d565a76bee07111358988d889da3dd050b7496a69ac4d7af5))
(br 136
(br 134
(k 7 10 0x414a1a26f71437f9570b1767bc5c26c2dadd621627fa5c7f11a9f5d94f4fc9f7bbec41d3e41426df683ca56209b58946fb415762269f93f8ba6d4f7b83aa6d07859bc4168e7b8839d61620e732ed3e41441bdceea7)
(k 7 11 0x2eccf176fb3b429e0e22729226cf7d85d99efb1aea70af98e0eed95a7c3de262ec47a9ca5a264abb60e27c9a83fac4cf2ed4ba8d8c539ee3dd76717dc5c838a32c5ae16ea1c94a1d545ba862551f07768b102fcbd2e4153e3faec4f8fe5589527d6eed25e3fb3df703))
(br 148
(k 7 13 0x20e7daf489a0e44cb08c514baaa9e9ba6d2afb41e2e2aa0eeb7256c3132264ac1e06ed1da3dd1324649c4f9fc8fa6dda958bbd43de9e45c9929d3626489c5ca77a90323e47ceef523e899ee2c5234c87753d3c26c939eef54fa7e58c5bda69efba184fa0640d2eb1077499a627cb7a1c160f0d)
(br 134
(k 7 10 0x12712e93a6c5389f7dadc838a321f052c686264fb938fb26ca322eb1a8aec95a8e4a91728eb1838b72ec5da6c1bd5e204774d87753d1e0ac50ff4d861162990eea745d5a49458c5e0f0b14e8b9f64d91751d0fa787d94e1fc9b4ca05171dd5a14e7d96c50c934f9c656f7)
(k 6 9 0x3dc2ed4f26dee812167da0e952263ed2a0c542cde9521662a062e35c4d9565ba2427cc21bdae7db3c99a8e85ac45b95e4db157b05)))))
(br 105
(br 128
(br 162
(k 7 11 0xf743c36a3a1ad5a6f1565d86b4b8ab2ed9e7d19e9a8a31ee9b3789b2bc4d97ccf082a9c41b3e5665c3c33d5a8ebdd031711a19f1f5689b8e8ad2b31d444fa1ad3133e2e2bcab1ec559175192b4c54e6d01f60b5d95c1e1eef11a568ad4a8b1368811026d4c87ba172b1de1ef1d95cfc77a2644c559271d95b3c52e3a1571d89c1cfa27e9b44c26cab3f99e5dc1e2f03)
(br 94
(k 7 11 0x26c3b8be35c8c7b9231ea6f35a5c4791345d36cf15e5191712f2b7b94c6584bb2c9fa2e9b7b9fc51962898b726e0a2dc58abca387847d2e6b23e86b2c47e7e264919be569b7bd6c9388f2bc9795895c3e4a54c9892f2b999358baacac886a6d6226dee33e2703)
(k 7 12 0x16d234ad4147f0ad12f2b3e92b538971fe2e28ca70f487a2442d029704bd3cfa06f82c9c43c3c589364bbfe4b5b0a725dee7f3bc34ae9139a913408972267d86c0c0cf2ad62519f450d1f58946ad9a95d2bb0f8288f9f4a745e1aef)))
(br 136
(k 7 10 0x226f741c12ef753a2e414ff22ef73b8a32c45d9ee226f73b9bc7bc5c7ba9e5b0d0b13b8fa0facf898bb1627d19e5dc5c5d8bb58cb60f031626292d1b4b1162ad678c520eb11626299f393e8b10d63d92d4bb144b53655b3e2e2ba23672f50da39a730f113256a5a1c87c160e1131386cb54eef)
(br 134
(k 7 11 0x48c4d9970745c8794f41ceea70952c55b29d8a0ff31ab4a5c1c7729c83c5e164ac24c6f3bc944ad0f3ba9d177bcc4538b2495175e84996ea329c298519beb6819ec2c66a3785395526973b8829dec512b53e0a53dff0b12b53a2e0de49c943793b87a9c25d03173bbde6339)
(k 7 12 0x45c4daf44b59e0ee2672d95cc495936cf5e8cf11267cb62e81c4c2666f0ba619690b216818b85b8cf2c44db145bc2e632d5ec1c8794e2b51d2f67229c9320e8fdb54996862af51d0b15ed14156bd4489529d8b2d98bbc56927226f71ee8288948ccf89ce57a4149c92396c4ddef5))))
(br 123
(br 156
(br 94
(k 5 9 0x55946f509b2accb4bc340a635c4e56227238ba065586b2accb22e81a6c4dadd4701)
(br 134
(br 75
(k 6 10 0x5596efb0ed57a6c4194614c539072b5d99625681c145398c4ad4ef328679c5d3681062a4ebb7da7c24c6329f0b3149b12992a2e3cd4e76a357677)
(br 68
(k 5 8 0x1dc7d8aa9f13eb710b314ee3ec7d98c56de68185b0ba5129a6c37b153ebb)
(k 7 13 0x22e4fa6c4dbcc3b616629051f6769453629ced3b8c51da9b4faec24a8bc4c46bcd36558510b12a6bf8596e1d4b14dcb54613e9b0772fe1650d3613e5362cb43b842d4e532fc77a98533b6862bcab26ced4188bafc8ba6de68d5d85fc2c286753797e81a6cb714ea189f6282d6fb2fca69f2ac3b97ea3939032ae16286994ecf34bd034daee7e6d)))
(k 7 10 0x3d414329a3577013b428a559b60244c96bee2209b36946fb76832e2629ec57dc445d85da6d5b0119625c26e464b89b67aedf6ed40c5c27e67bb45b85f93e9b5dc45f60fb6795a8122e6789b929b60303)))
(br 150
(k 7 11 0x4da562644e06ed1134aa46f50fb2de8626cb7286bb9fc34255177d828e2642cbb7dc5dda2269b226ab1f65b9474d8204773092ead85a8c8d957a990b26d4643d0b0de4c9f747a1aee1b3109b314a37da2605f21c5f93f4fa6c67d3d76fb818bb29e971f68588bc9d4f5dcfc42d4646d0b5d8a1a16bb7dcc61b11)
(k 7 10 0x33c1b51381bb44a8bb176ed8b851c8d7af522e06d518fb5dc5ddb3122632cfb1da9b5181db4391bd4316471f13e2552e1da9b67846bd4ad19e4fa6cdafb5d8ed28c53cad26d2e2dcbf9199efb81c4450d7624a7da6c4d98abb4a850cf35d9b4799465da54519962b428cf34bc7576818b888aec26cfb8885ba6c5bbee3a9733e0701)))
(br 129
(br 93
(br 128
(br 162
(k 7 10 0x773eac44d49acfcdabf1465f84d8ed3bac4a30dabf9f83bac4bfb19546b9364fc8397f172988ea5ccf7d84fcfc1dd5acf1624fc1cfa3ec3b9f73f26acf0fa62c1dda7925625e6d4d86d6b97e2b29798c20c87239b60eaf)
(k 7 10 0x246acd745691a8104dac4bf408d791ab26d0d73e91a3ee5e0dafb5fcd44ed27409352a8b128eba0ee27f177dd3c57a6cdaed0aa4bc4fa1f5b3c92f5784d8f6811da7706b98c9b5892baca5e3ec995f9b67f0d))
(k 7 12 0x12523a4b52afb2a21f427d2efb3c8d75789ac944dd0417e4d91b5936bee7e2fc2fe46acc1c5697e83bee5b0d13627e97a5ccf7d84ad652f83bb43e83bcfdda45ca29f5ae1f462bb43e98b2f0972be5e1d57e589db2d8391b48d3f0fecf20e4a53653c8726e5e15a46d457e82d144fa9e5f8bf4be4620b433167e1715851d4da9f2f0b13195643d660e1ae7f67cb5f711))
(br 128
(k 7 10 0x2b4bd17e6ba271714f779ae1ae56899f419ead4095d5e8ab1465fc2c35a169b36c94518ab20c9b368872c46b4bc344792748dde2b6b148d36ed0ab2168316262a6cda1ae932ac6b22e2c5da9b4b88ea167d0d71335d9e1ec4a8da46831cd4b73bcfa1f46d76aac1fc9392a2e76a6e0f45)
(k 7 8 0x9377a5c499256bb3c4c862a166d1269792c3450c4dc35de8991b226ab062cb6264aa6e0eed18a35d0733cc58b90b2c4c533c89885d3dde2ae0f453e81ee7e91bbd1302ccb5561633712b2d4dc1ddb11)))
(k 7 10 0xed31429d07133a2b2e02405ea18b051da628874143b8d74546c0446a22f595a7c42e0a7a92b32c959964adda234a7bb5ae81081a19512be566b8a31469f65d160317159a8a8682a522767f9eacb03b907014692f4158b2b0a73b8a762bce730d)))))
(br 66
(br 150
(br 136
(br 125
(k 6 11 0x45c5bc0c53cda518a38b855936519d448c5892b073f97e1ae7f67d4410e6d5153633d4a5f81aec5d8976782f8eabb4092a2325bac4a709b2faed66eb)
(k 7 10 0x314cf226f71666b9ee44cd767bac958f733e26839ded3095966eb869ae314d734ceb83aec8690d2cd7622e51c3483acc59946ef6991719e3dccf2ee2f0d226869fe85845d2eb124e0eb3759bc699ee41dd6146bb0ee7bb4c1a7393a9051d57620cbb3bbae1a4ad0541c86b4c899173fe1a4ac7543cbb83bad662565910236a1a7543ddea7))
(br 134
(br 152
(br 105
(k 6 11 0x56c936299e7bc3c43deebb256878eb43d8a4ae164ad0f67976205ef1707bbae565d89ebbc107ac96e770e2b32b69dabe819ec143bbde1ea7)
(k 7 13 0x12b2870521e2866d14151e870f5d8b70ef0b19685bfd4709b42d7e7faec5bc3d46f7095628d78599e20c87a0eb35889320dee24cbd232b314ea3ac42ccbd53a2ec5286cf1078bc2ca793695bdd5e2cc598b7a3ac49bbdc28ea73788b985070b51829c93a16a1a6e0a3ed2a50dee43cff27a6f51a044ba72b11ee28cb39393d8c90508328e8ef7a1917146a78598576eb))
(k 7 12 0x7dc0cf7051a1f4f30a2ed30977585ba9da624d763dca1aec91bac91b4cc3411ee40d7614f3d1392ecc65987dacd6f4f0bb59bd41670f4b97707758eb41d17166a769ac43fc59a9e7f94f4092b3fd62545f7035d83aa054f45da62649ec5c2cd4e7d91f2c659d943794a2ed03718bac5d719))
(br 122
(k 6 9 0xb33dc3ed62103198b844d8a8126a43cbb8cac566eb0954a54118a4ad3f43c7553a05664cd2923aa3d05ded3)
(k 7 11 0xfb75830c1da6bd1f70311d43d4769bbc8b883a05663ec3ed03177b82ee56b321e5890f67a16bd0859bd2a5e92b43cbb40c5dd62640bb0fa091341ca6ad75b999844a92b1feb14c883a054eb321658aa6132b195af41335dc1d021fccf07f5dc1ed7170a33086f1859e12c47c9dc3e8e5953bbda731))))
(br 105
(br 134
(br 83
(k 7 10 0x1d5ea7b93b26d4621ca533e1e27b1726cf51ee416b72b20a42c505631f22f3d79c65d6810fe2254628dee10558a244ed431eb5b89b3e1e0ab2e96ea10573a9071108d2b8f762a05d67713b7788182895cec5667655c4e024ad1f44c40c15d6b3)
(k 7 12 0x75a5c59a9446d62809ee1071f75a8c448898f9ee1fd0f28ceb5888921f2b808ef176b3156529422ae02588b159c3c809eea314258bae9e7d1de599ee1564dbdcfe33cb319e1630133d66a12961e1de79ac50b24f011064494af751851c2cc52c42cd6285c141fd4608a814d87755bddd717))
(br 94
(k 6 8 0xcf1840deb328e2643ddeb10b39988b9fc829ef334b936246491fd330872c50559c3d3245cef08fc5dee970ee939414ceb61d46b8cacd4701)
(br 119
(k 7 9 0x19e7d45ca70cf89a1e21ea788bd42cd4e4459e14699a1f3d575622cca727acf40c1414e3fac4a33ea9a21e7d10f3ea8c1ecb387c16ba4451714e558cb2ad670f2228b8b32ae1e592328794e9985ae4eb38ba067b01)
(k 7 14 0x33e26f70eb9ea270510f12ea32267f9ec0433e221179ea06320fb5d09b8b93245d033d80c0c19f13818265622bd0f53c4e0a28429e7e8126627aeb53c45ea2668bcf420a994cc15ea393c5e7a8110f28cfaa6cd426c992d89d9f5468188ba84a329c1ecab314993b8a1266ab2667a2651228499959f42ae2e3fd3244d4e8d87d7602b3))))
(br 117
(br 134
(br 87
(k 6 9 0x444b123695a048d93d2c4f795888ace535d0f795888ace5227a58853a060b0b8cd3c95a323149b2de53410c542d66464f32cc2ccf3a79ae89c2c28cf34dbdd0317)
(k 7 11 0x1668323ed720a47cc52dd626728218ab37d8cf8b9e433e0a58c6c29d2679906f72160ea812863e2831f42c31ac4f20ff1f1328bc2c3f96eb10b7286523fd0b47e32a79f8b147d0b8d8ab14eb77ba8c988539670506f1d67ea30ff599e622045e7b1937a8c4daea077519bc8d9fc1479408b309795a32631fd6211aa75045384d94727ada05eebb))
(k 7 11 0x33d3d3dc8c9179e83eabe2633df70304d96f5d235f6b3085c4c51b5e7a35c35e7a818188c9f47fa668b8af53cf445c4655ea79ea0489d756622f0b14e58867a17312c55f135ec140c34d8c8fb2eca70a353cfc53abe22f5))
(br 123
(k 7 11 0x33cbb28d050539366d5d9462ee7b0103691d11a6d5dbee22176cf11740cf6030309b678da294cf136469b42054e29d8b0f5d94129c4d9fe53a5c7f8a73fd2e5054a7714e40cfb46d430998093f40a6cb7a09b5470d21a40d172ac24ecb4ba8e02bd)
(br 129
(br 93
(k 7 10 0x18a7d2349904d9b6da29f2f2fd1a1e63a82bec35cbf2ccfa2fdf612e46a060b1914623261a083fd0562504b112e5fa053225c4a67e5f9b4414beb30fe46b3df70d043cbcbf7d81672f4b947353e8b31465f8ca6d0cf5fa36ba1366bc5c4688ba36bab31194c8b335e2e819e94111a26e829925693bee1b01)
(k 7 10 0x77a5cb333c6299e2c49496262bbcb33ec44678cf5890b2c4cf4cc3414628dde59cd4fa12b599f495889c5d366dae8591364687b3bc8ba36bab313226e2e819e8812dc51c8c1acb14b9362cd47355e94f16f2b24e9594149a661b01))
(k 6 11 0x10511a2354e6588d6bc0411b2b808a7798236570108d53bcd030d0879584ec3c9634f2be32f386846c360a11a4154f117a91914d9a87daea1a5514d4365ec503790ea58b90d4c92f53a3602b3))))))
(br 93
(br 136
(k 7 11 0x14342dd70d07513646c15d6b30eb869056bc0c6b9ee41cd7818b1c34d72cdd71709f6587fbad666b86d28c4144f9664d9d64a2ce2eeb869bc12aeb12a958f703839aeed0a38692f29e9f232cf1fc4ae9f332da206c29a83adb45fa5e76c9537451ae53d36a38189b25c4b91725c7f17d36810ad3fa5444a3222f2553d434d882a6d439584988692b63318a60e9f07528e6d4d9474153e4a5254bacdd6fb)
(k 7 11 0x81bec4d62ef52063d4a18be3aa6d07759238b90306d1d56241c4fd0e82eb7dc347da0e81bb44a895758b35892b102204a558bac5443fea23fceab175bee1a2c50735c3ed622174322ec522efb40baddb19))
(br 87
(k 6 10 0x8899f1309b67c34136b18884fd2388bbc2ac9b88c1ddb0317a41d17868b345dea09758c3632254b320e29e9b41e1a6b893599be22226839af1711183c0ddaeb)
(br 81
(k 7 10 0xed3d41967dac67f0d1178985bc0df63ec8925c859f73f86c447d94129e448b34dac61a27cb17a87dc7c2062f0b1ea7dac63210385c951727e4d53f4f92981966fb888589ff193d47d9966bc5c7dc0ddaeb)
(k 7 10 0x9aa2ef53b447d3e879ae24cb183a2e20cd720e9f1ae2dd074fac5f70d22e204b159833d62fb869170d758a7ddb1908f839ae33c67cac4f99f171627699f037d867c5c4f9ae6f0ab2dd627b99efb868fb24b0b22e27cb77dac56711)))))))))
(br 128
(br 126
(br 76
(br 107
(br 93
(br 129
(k 6 11 0xb5acc93a2e45d66a51078ca2e8113b45d4a20f194085e90221c651daca1c5291657a548ba3a22e93b3cce4ea8c24e528e8a8a962e0deb30ce45b3e4ebf166679074088125d261941ee2f192d54b21)
(k 7 11 0x6319d07466771f11d6794b8f92a47d275fc2c475f6466a61672f25e8ebecdebd1664f60e19caf22c2675940883a2cb349d5420e5f9c566b585c8449a422a64f18c9b96da5a76b38fa4e26245c9df70d10b5993322c0a683a2e666b5295320f3329e41ce69524228e66b37689514b2108b5299efb13d2b6a3448af83ccd0317))
(br 90
(k 7 10 0x22c27b0f24e8b0599eabd9e24eaf5facc8ea1a28e2efb17a24eb3116cf37890b3d020591ad4657a4eb352bcc22cb328c598b352afe4e10b43cdf5994842d7f5928f072944ed6614b3b45b3e422fca35749fd6428d5e485164ed563b03)
(k 7 9 0x19c8c9548b09a79294ed1128c835d054b0304fcce428694b8b9274fca5435f633c7d88ea2f5135a9606bf1219389fa2cbd9ed3b8183ccf5218588119e4ac0c33d2af35e886a4c2d67b93acc85a2ef30a0acd074986b52c0d7eaf)))
(br 87
(br 89
(br 33
(k 7 11 0x14a2149da74b54089dc5d0376cf45da562071911b07ac879a2d3b1e641e06bb25293c2c5dcae7a8722e79893d6c94a4e4dcde16a311d0de49939b5c9e067983acc537273332d6acc9e160e33123442d179cc9e56bf1e62ed6b266a1c760625ef549d1d959273b6164648ca949bbb67721)
(br 189
(br 147
(k 7 10 0x868798cd648ccbc4be069d8a0c0e3212abb33e1e2736b5661656c81a1a77d642ec835d91cf4aa8d624719255762ab6b5753767c841bc93818b5a4ca5566162ba2ca4c3d95d55616752ec4295b555193a9ae46bf)
(k 7 12 0xac9463b4950f616b591e4d7039ec8c91a563b5372114e3594620690cf5764fc4de472140d9f1902fe67038cd148ca1e8593f0bb4aabb3d4e433e7f1909fd56332191bd48392340e5e9092340c9b3d5471d))
(br 202
(br 20
(k 7 10 0x4645ea1a21abb9392340d9f2f21676a468688cdad0b29486abb2393afc7992746606232812f50d9189bafe16a325e466764ac2b30397dad0b379331aca733c4da5620f55235772f14d8ea77030fa7ac664642ddb21)
(k 6 11 0x4cc49d1dad86b1bd762ed5b4988cc76d70315b97a4ef3232839364652176cec2ec6b979e6476d627697ce50252887a4e8ead5272b1273c96a2d493a436b24f5937835cad21528a1c85db0b))
(k 6 8 0x42c48deb211237aafc47523566420f6a548d7f2720e41d1d286f590b3c91a422b7275f835a95594849d9f63242c4853f8cc8deaa3))))
(br 95
(br 129
(k 6 10 0x35c642c94a49c5452a471d21a1266b2725ea821b5229b15534a3a4348fac835d55228b2ee462854b27)
(k 7 11 0x2550d22f331764583db1c31cf727498bd43463d5498a1a49d17486aa6d295470b0218eb2763893b1d26214a3a7f3949d16434286b6c7518590b2988d72124e9543577232aa869392850d3d826e1a5dcbd2b27e9593f51d8f0b989334ae2a0feab1ecbb28d4a18e5ed6c988a35e83fa8c98a2a9cd8dde9b2ee46f3))
(k 7 12 0x11708d24c8d0b4ad274e57a4ad171074dd4390c8d769b0a36384ad1649d56c74a858bcc8383d8fe454d6a391b4c48c9528d8e28c6b2c57b034dbbc69891a8c3d99e42d3b51bcd7a4ad230fa52a8b1714a952464aa3576a7)))
(br 122
(br 93
(k 7 11 0x26c4664614f49cd24dc8e2ebf09b959194ac4d89b3fc86469f0c20d6aec8e2e1eea5143acabb2390a5445c69c7d364acf35383f87bc5d9e484f74fa6c28d3a7ba9e46bd2824845f9863221f194990b43d1f058d061f2b09221c7358cc31722e29a3321378a310a3eac4bf1161cda6952725e92b4a94390c6646b3)
(k 7 11 0x11f16b77c9c254813cc2c368c2235192a87349d5d1024ad04f32359885a469b0f32aa9c2aa16232552749b91acd7a0f74f22ea526c9383aacd372324e5297a59c2d7ea30cf908ef20e1e59f21558551ee4a90e9f28c3dce69b5e895c3c8fcec83a3f1d16b39c2c0e72183a3e4ae1e1ce166f07ba5a761e51907967a54e61cc854dc8d66d3))
(br 82
(br 93
(k 7 11 0x58c979e6f704ecf6767bc5c9513a4389d90895d044dc5dee1218c8ca6b1ee9b4598e22d2ac50ca869313dd2a13b2705f21a55b18f348dee0c221cda65246b5a8cc58ebf10d19e8ed446288b4a895cee1a6123a93afe8248ccf18443e7a47d0f438439124ad459f3b10f314953091f19e8b2764221c7b5fc9e324ed311173d13b9ca6221d02a492f49e1a890f6439c56ab3)
(br 99
(k 7 11 0x1eeab13640cf355bbc4ac8b4a8f37b895a3e779f67324279c9cf2c5127272fb1122b8ff034d81fe62f3558164ab0307950c2c98942f34990b1f74f26d2751afc42cfb9ba5e1173f5355150490a6e463ec619581ce16b5038c2d6b21039c2d235ace448e825a90d255426198817f59464c228642551de504fb8c89310b2fa1ec5179e44a8f34acfb8ca2c43d2b3ec5e465412ca764eb3)
(k 6 10 0x21e08b1e67b3b8193d9389d916b55041ac675a903a0a24459034fe77192829b51acc1272c9370324eb35a90b216818819acfb778fb0f30b4ad3c256a29b0ef435f681c9d46bf)))
(br 77
(br 147
(k 7 11 0x2d6859bc1e42ca2cdf2367accb196685a0640dda17aa10fe7ba2c8192a86a4219d667591afc21a5ec8c45c2c1fc8b91c0d7e40c85a2c5f8d72324d66b51664c4284ff232cd7e2ccbf5185983dafd270b3ec4846d1fd7e51c8e7e17f0b102b3458fb33c5656b2319e3a8c533d0250431d7526b33cb1c17c25f39be9bd6626291b1cb35f91548c49898a24deb333881a46bf12f37acd16454cf48deebb)
(br 142
(k 7 10 0x24e2a81afc5596a484f75e91f598bd2cd9ed316a1e5662acb3678bf3dc3cbb4817db1c0b397d450e22d2a40cb32ae81c8d7e24ca8c8dee12a90acd9ebb03fbbca71e691b3d7a45d762972f2473f232254de3cc7d661eefb42d0321681bb477a062467e4fd3153c2ecf7aeab33790c8d7ea3)
(br 105
(k 6 8 0x41c4aa56176cf908b5122b177c8c508bb2f5e69d85abbca59ef2b17a2c5de638a3255675d9185a98e59a8c9dc85db1f)
(k 7 12 0x3dc5e91f3dcfb1db0b10d485167bc8d7e0fb42cdf3f59a8c2d541499da0cf1f91876c7c2fcf71cea29cc8df62d49528c3f8b549890ad5dabf85b1c54d2b5e91f5985f9258e126fb3cd0b48c6391f59d8cce41c59837df6569d9e71f2562ccc78fc2c5f946484ce28cbf21c8ea222afb41d0b1629090d1232120f4b55d7f2345897c352147c409272b48deebb))))
(br 72
(k 7 9 0x1949f3bc19ea7698a72430710e48deefb1ee35c9d76c509322c67927035a87da2c9f5d83dc9db3d3c8b10322c93a79954648c67c0c19f035aa4cab1234f832a4d2345aec24640d9e6b458fb42c7d8da67a4c21b0b485172332a8e4ebf)
(k 7 10 0x2d47d96ac71f6838654550753aec639765a8c72ed0631c2d6c64ad19a8aee3eb30a334d7a5a97e224a334c35ad566097bed7aa71f667afc186325f85a9f72f95acd766f16a0cb0331d7e5d844aec44ad566930fb40d7e06115512c72d48c94b18656d359867afc8c97e83acd76ed)))))))
(br 68
(br 107
(br 93
(br 129
(k 6 9 0x9508ba3261338fb2a31722e7da8c8bafcaa1bc9545a942fd16b50a34652924e21ca399d661e0ef172528ba3499a1d7e9d)
(br 94
(k 6 7 0x1664d99c8ba747d92745d0f4cd16950b34b9352dc6f4586f234b74e899a2c8cd44204b78ea75f72f)
(k 7 10 0x2aa933301fa0420d4e8d11a949be669d03dafe1628cbf21e6613ba588799c7c19c7b5fc2e92b501ed66bf5a9291172f117277dc3428d664593306799832d463aa340833833945412aacc19e97ceec6276a342c438adcbccf33a8a045992f99a2d4a2344391b3506b2fd66a506b599bca583394e3f1f64f97841a1e1e37a053b17)))
(br 90
(br 129
(k 6 10 0x9b5b9e45653625d66870ac96ebd4d91d1d4839bcb745afc86845b3e224fc3da2cb716f0f1171194867d262e8a8fb10e5b9e4438b34593a9fd263aa3)
(br 81
(k 6 10 0x1352aa0ce35cee97491339ac3c8791d4d63e99bbc49c52d2e921354769633e4f494088b21e77acc3bd3fa4a0667170b716e52a2c8186917475defb11f475de0f7350d68e91f45527a4a956647d02f3)
(k 7 10 0x3c97e8b24e998bf4cd16fb1335e84f549939e48722a22cf20818fa5d0f3377b2c13655c9c40a5dde25cbf5e84bb3c77a1a7945bcc6793387a5e22c4ceb30f3c8732961de5663ecb99a5d0e1ecf34cd7eb3)))
(k 7 10 0x40c528a129450a9c4eca1a5bb63e5049dcce1e234a5a4e879dea12828aa962ecb21a22b4d275de26d3b13a9fa1f332764553a8b13a4f9defb81adc2962e13a6b0b74ea2e0623b33434465299fa4f0305d3b53a52c5df6bf)))
(br 122
(br 93
(k 7 9 0x48d2b41c3cd9e95a0e8b20e3dd3e3dd9e8fc5c95837ac49f8b90b43c52c5d8e3dcb15eb2c3dd3e4ad1f4a82731f91bdd7aa714622c6f5888ba66b12991722c8d4a893a1f4111f439633305558c5e32b3)
(k 7 10 0xcb11722e46666ef6596e29d0b0f20c34152b3c52941ad90f45e32cb59a8c2849559895c3c59865a7cb330ccc4adee8b5eb4c08787cad662c45ec3d9625679c745b9a64ad970f04ac7958c3d974f3e8588ab699672b2564ad278ebcc59c2d1614a51a6cf30f75e9350f32758b2c479354a61623de64bd0f23d1f95ace2ec7))
(br 142
(br 90
(br 67
(k 7 13 0x292acc9d336584dafe06ef1364981cd965dd0c65a16931261454af312f7783f23d7f03a48fb1965dd0c50c0c5fbce6ac714622881bbc67206550a33c8cf3f14751a48338aa7d9aacc5247f5d8fb25ebb598553dca5bb4779fd9681077ccd03ac8a1a66bb25eb340cde286998a6cb2cd02bd)
(k 7 11 0xab23f5979b2d7af70f324dde5e8508ea8b24e06bf1ee40cf345d4631cb30cb7798e45966cf2ae6a07349d672f0f363927598932ce06bf196818f340dde1f49d95566a3a4a942fe0624e7d9e681afc7996ea37792f3dc4a50b49a461d606bf6392f28c769499787581afd662cc6f2dc638acc8cb393935504ac96f3f81afc12e4feaa4b79bdd7a9b))
(br 93
(k 7 10 0x25e8cc5c8c88cc7d8e4fb2c97acc40d3e29c6f2664d5e681bed0ebf04f89d53a5429e3e4bdf6f74d8819f7593dc53a04599bd0ebd030a062e13e3dd03172821e7357da2ec76589f31c955f83ec9da6e2fe564ae5f17b49444e8aa30c6566a5)
(br 99
(k 7 10 0x399f6f340c50aac205f6bd0f245c40becaab316625d035b8fb5592f3dca322c40c5ca59ee575492c7355fbed421ee85a2c5f9eefb5ea6c1e67dbbccb5591721691a06ed1633990a4e9273cbed7e48c33e4f0319e9f8a49469681bb421eae9388b27479a5bec12b51358610c35140c5d66a5)
(k 6 8 0xb70737d89b79afc3ed3309640bcd7acb09fa4e51528513b481d059e14ab309fa5e9b81bbd6e29c8a8fb9394f81a2c3eced5995b81a6c8b89576a957ea3))))
(br 147
(br 77
(br 90
(k 6 8 0x164c7276b32f5390c71eebd658c732dde21ca35995c40d7e1e6f72fd7a2c647cf2cb12681afd8e24ca340cf31269d9e6cb77851c7c51a3c81bbc3be067dcbc9790b81afd6749)
(k 7 11 0x8b9f6bd0ef6591722d662cd6e10b81bb42cd6e52bed7ea30fb45caa458b710b76a2e22cb77dd24f21f65522c458b38b85b954797dd254217eacbec8b5e9173b4509465bbec5997a5b9653ac709d598fa2ccbf1973b8b93527d2f22ebf17cb77d86f2fc5fd2516bb))
(br 82
(br 89
(k 7 9 0x3ec6795c40e763bcbf8bccc9da828b93b2ddf645d2443956678f37d9498bb1c9d833e77632a88bc3ca09494fced3a1bd16bb25ea08679df3b9e8811339d93387cd44ecaf0dac8fb40c97a7a5fd7c5fcce720aa33a8433ce633d465d95b4bccf3b12f2ca2e92b5)
(k 6 10 0x55b1c2ad8eef18e558c7435175d8cf2dd46bf17611ea3409175248caed3e149769567322c99a92a377854d0b43a2e79a0479957350f37da2e7693a2acf35a851c5cf33cd258ecb))
(k 6 8 0x51adcef1621da5dac53e144564da7910e58ad5de2c47d96a1e7358b83cd6b498abdd7acb19655849beccb14945c0d6a2d49d13a5aa2d761de8bccc81a168b0b74ebed46bf)))
(br 152
(br 77
(k 7 12 0xbf1f6ef0fb9facc3dcb3958b32f646859152145faf45257e21cf72fcab248ab42a85f6c70ef23e83b3d625eb4c18e59bec979ee8b2a8f71b47d3ec95a2d6222ca725efb5eaec22ca334dde28c0aa4acce8797894cbd7ebb10ed359897d247da167b82ba4d7f29115446563ee3e85a1c8fa5e699eeab6391f25e8a8b78fbec5fc2d2320e47d0758b4d7ab5)
(k 7 10 0x32c27cef7dafca08fb3b4aa3b49fa1f414ccc2b317e28cab08751b2dde43c9d99ea359ad48a8fb3b4e6504a1428b310b3ed7e6584a9cc875995cc219e3ed0b43acc43b2c65aad6ac707ba0e1a4bc832549f11f48df65ab1d7e16ac76594111a610fbad9413ee5e5514619f3b21eb633c7da1d3b97ad566bb))
(k 7 11 0x48e7e97933878ed26aa4cce3e524ed10d91d059e1063cc5c879498b8ed8f93f52632b365a8c5389b2adde1468121eef6586b133acc3d0321e8f88fd259ea359ad48f9ee9584a9ee818b88b3dc7ba0e1a47d2b4644f8a321cf740c5d964643093a293692889e93a30a0633170554688fd2633330b65253a4ae1e10723678851545b1465f41087878a321d9e0ce43a050d10e4cccf4997ad566bb))))))
(br 88
(br 122
(br 140
(k 6 10 0xcf09b9f996b32bcc70c765879a56c759a1426ca5116cf798aa98a8b6592b1e695d046597a3bccb1e68299a8d6727079598c779a5c5ea662ce56444a517a4ac8e2e48e42bb)
(k 7 10 0x7999622d7721222a089e8afa0bbe46222c795923222919662e1e665c5e421de19f4159c8d21ac9e46590742d165385787d12e955dc8e2e2ec1bc5d975222ccea2ccbb4ac5e8217a63c2c117235798ef318eb3508bf13651b3c51b2c4bb1c26b1763accf329))
(br 87
(br 95
(k 6 9 0x13145898a566625646bb22e2665aca45ece66217b2393c2c509762851627ec5368bb528a12223794b170daed2320da790da598a9174a499c660e8ba2c0c48d0b0a19ccae62f3)
(br 83
(k 6 11 0x48425c929b05951b3c51af4115a7a6c4dc8d0b86a2e7788cc542067298af656f312b9ca322d32910a4bc642774194a32cf4a84bcedded3)
(br 98
(k 7 11 0x1169dc0c55a9e40e328f156206972951614a8b10314af34592d1141cac14f3ca2c4547945bccd32aca60f27d0a11e606455e68b95bbc252565294668a8b818a2ab3035587d45da70721642e4e03cb3de68b8681e50745c2e42222939f449de68b9592344429f2379c9e2e49d3722317272ed0acc54acc84f2284454f26d10b4ed1718cf2979c94d48448677598cd3e069b)
(k 5 7 0x1168b8b7a0ca47995669c64799564acb569a847989cad5a62768b3b43cad6069b))))
(br 147
(br 77
(k 7 11 0x1177dafc3ce2ecb0b240ca091f7dacd6e1f4a0836d04fa459413cacd9e0a1779f4ed0a5479de1f45967a2d96a307d8b21412ca2ca26d9c87d506520fa551669d0ae164da8b8caec22ce248a722c851294f2b5)
(br 82
(k 7 11 0x629420a2cb282b3176bf2845f87722d96b52cce41e68b629411f4958534ae2e505397db1d6610ec728c33d163cc9314162a1d8e5194c59926434b22d479b1ca33e887629dd9618ecb2cd7e791e645d664ac8bbcd1610f41246599e68b7d843bb447c5c49a4651de68b658fb22c2de7633d167d9f4cb518712fc3ed172a93a45acd7719)
(k 6 8 0x3144ad1e2d4cf4a4793e9291469494428cda629e4b53bb2c7d93348c67c0ccb24d6a2469899e8b25576bf)))
(k 7 12 0x1cc973dc47c85cfcf76583699e8b2167dcfcf72ca8c2cec64dc91cbd070fb9b8f397a0f631f695824ca46991d5d164352b7baec0b53b6771f48cb208fa9c929516a91948a724648cbe9f99e8b22a4ba72ef34b4c5d828b2cbf2858e33d6a17633cf363da4a134805328b2d46144a0acd76116a7116cb5a8a134ce4628a0b3d6612145ad41dc9f3ea8d967907d679174859648433d16b35dc6676a5))))
(br 80
(br 140
(br 87
(k 6 8 0x267030f30a545c0d2a34e42c5246798f312b23a0835ace2ec724610a9cc5d2b798359bc35a2e06bf)
(k 7 11 0xef0fb6bc0c1ecb2459ea6bafc8e9eabd0aa3e8cb13f2ca6e3a21e8fb2dae1de9984d9d4a79fc8deab30599f68248e2e2cd237d855d0459997170aa3cbec7d9668b528f340c7985fcae0691d04598f32fd4b170b395a46519230f2a55fbee3a25517049d0566f37ab1c59933099c7d66a30bd91c85ead3))
(br 148
(br 87
(k 6 11 0x117033b44fc8e424ac69957074ab1441d566993e1214dbb5deb7091a2e16798459570781afc8589b91b1c4390b4ad8e0f68527499a46753b57eb3)
(br 107
(k 5 8 0x4f97afb3cc9090e5eb2c26e0e4bc0c4397eb316e5f8b732d66a3)
(br 122
(k 5 8 0x909de5b89748d7a2471717f3359a8c79a16c724614f83af4b3458b72cd4ed3)
(br 77
(k 7 11 0x2f43d8ef5b8975ea8c519ee81879a0e81c744f917315f83dcfebd65ad41ee4ba2d7a5ab4c69a163ddf63141d57f319183ecd2bd0797dadd2ec7079518b52a8c73e8c728cd318e6992662116bf16ec728cd316e40d269d18e2c6fb5b9e63ab3)
(k 6 10 0xa37dadc2d4bda7b2c10b7da8cf607d9fd0345996b5266a391afc5a84a9ee51b4d7a32ca31de81a4d7e3dc7da8c5f947031eed35b90725c5aacc40d7e598b369bb50f1d)))))
(br 156
(br 87
(k 7 10 0x4c48193e485deb7081435e626e0622e95bcdee20642c51237790b48d3614a873dc699ae56c70819884d8a321e16751174861657d1722ea50f524a1e566b63acc2ad8e48c3f8d703458528f26b12b42cde5a9d566bf)
(k 7 14 0x17e59a2c5b96663bec868b2b5045b2cb39d87bbed8ea516e2d4f7658519ec28ccb5ec8d7e1465a9ec6396e97095b1c3ea762e275f65aacc3dcb56596e25d23638c728d665722e4849763b1536166bf11645d2f484bf3cb1d4b270bf06925e164ce46bd1062f666b35191f3cd0b6392131c63adc4b916bd2468fa42b369bd4598cb9093d438f23cd035f81ee06b7206bf16e53acd46d7))
(br 164
(br 60
(br 107
(k 5 7 0xb7166bf1164d859afe1679abc455f67988b3bd961d56623a52afe06b5)
(k 7 11 0x81afe2e08b4db1676af022d36af628d325f035b8f30fb5592f4dc0c976382be564bd36c722ea5b4d662bc6396651c2c51bec23ea38a8a539bcc51a7e294af09332ad656126a50871ad662bd4a7397c0d7f1d19628d7e146bf2dcf30ef5ab2e2a26c40d3679abd2e126bf116cb2bc45d368595650517658ab7d9170fefb79b1d4a2fc7d97e45cfb6396a9b12622e6b63a945fabd6727))
(br 52
(k 6 11 0x5eb2c4893609b5e9defb1366bc0d6e22c99a7e42e4efb5fa8c5384da2d7a5bb4c7d92b5597e22c4bc5c93a622dd2efb4d8fb22d4ac71de2072f3dd8a28cf314b035f84ade68b45d8eaf)
(br 87
(k 6 9 0xbf0a32ce4e1cc59c9e7a28c76ace430b0a2c5e7a14e8b9da7345642d323a9894a4d5331ef2b8a8b33164ef323a979452967a5149121ca55f82890740c748a8bf839075ba4435a964303)
(k 7 13 0x17e59b1c59b4c0fefb1668b63827e6f3aacd462fd071f64863ab34e822d035f946127157b87b90c74639161d54632dee69cc56a9b2063f91640c3d9fc8b5f8bf17eb351b5c9f8ce45849ad41ad6a8b63a9407f2a693a2d9721099c5d1624e4e24c8b81afc2ddf60f649c9d96f75a83dafd4616b3117a5bc1da691))))
(br 87
(k 6 8 0x31c83a2e430b136638ed628ab2957f03095a2d8a2957ef327a3d642d30b54082fe161ec9b29c5c8ead4ea50493a76b518e5fc5cd6b3)
(k 7 11 0x1072d4c7069b1e56b320663afc5b98e5156631d8a2d4c718e81adc1ed4663afc97833b1d7e9bab6b38ea6c49d7e08b9ec9d961967d8fb2bcf48b957411361e7375f8f3a78932cc90aacf395c758ea516e40d7e0a59ec9c81c74658b385a07215ab5c4858e50487cad21598c742c2427b51c8d7ef5))))))
(br 148
(br 90
(k 6 10 0x8392167a2c67a7c3f90729c9b4597acb10b12703838933cd03678fb11656d037da1b2333e4e0b28b2f49f98afc2f467a0e8b8582ed9f1727e4bc35f62668b2f5967990726c4d97667afe06d7)
(k 7 11 0xfb32d3e818a3779271af034aadc8ba0641d234a8f546aec45a16819f622d173ec77a2ea0bd6460d745aee0ebf0f222e86d057640c8b9da45c9c1ae06cf11622e0626c2fe468b93903679e4919a648de74157b143d4873dca365891c5cfb4d842c35c8deaa32bd7e2bc7bb4ca312a1ee519f67b41cb2b70cf579ee26ccb518af5fc8e82bd))
(br 156
(br 98
(k 7 12 0x5b97acb086bdd2153b4c22ef74d895a1c49e2e95bdc8ba1abfa0840a9c9f1174ad0e5f86b21d1607f2f7b8d2a532aec4acf313695c0e5e40c6bc2c93996424acf37b879bbc79af491a1681a2d7eaf033d371711e6ba565f9271da814dc0c79bbc2764b2425f9372733e063bd2b79a2d5e79)
(br 95
(k 6 11 0x2ecee4f85da7c48ca28b5a9943cd3e819f68b9275e90313ef75d91722efb24645bd4818a58bb5d3a1bcef10337af48b5782ee667986794b1781b5c458a58b97a67c9c79abd6a59)
(k 7 12 0x28c69ad4bd3d410d27679a1a8d2c840cbc3dd1f50e2e6932a957625ebb2bc868bb34ccf2ccc56aa71462acf326d6a5e8652d44590e49d2f7dc344ce2a678530ee204ca8352c5cbd146274af90c0d76d71512428b0698bbdc21c7735e2e243273d53e9d5d8871310fe67c9c5d916d72cc856a3dc7aa8d7acb)))
(br 164
(br 60
(k 6 10 0x65890c0daeb71f640d5e207173ed3abf0d324ef311d485154589b22e4e67c0d5ec51a608b3be2a528ab67c9d963ecf312667c0c858937da07275f8af0fb8accc7d9967999f27067afd164dc0daeb5)
(br 52
(k 7 9 0x5397b3125c5d95615ebf2a257916bb8ba94539f61eebb2bcd38bb3c5b9765f8bb83893ccc5d9a665c5c4d97efb5e8bb29caf62d5428d7a2bc43a068baedae1168baec5ea8d960a58baed4e3bc7720e8b2f57e8d)
(br 90
(k 6 10 0x79a9c81a6c6baec34ccf538f326c45d0733d16bb6b93b49cd314e5324e7f24e5d91745b5d972111d0931267f4dc9d96f71f649d2624f179981acbb4f94b1733e063eccf35de6bf)
(k 7 12 0x274cf6584ed9c4547b8b99e8b5f96ea30956791728d7a5bb4c116bf93893b148aafde6698c522e45afe06af090a2e8b2bd4a22d9e22e90c1ccf4c6aa052a2d0e519eecb13a57916d72fc22c99cecf352a9d1a2569899f114546794a9d9336bc5c8ac9e82bb))))
(k 7 13 0x2dcbb0bb6b9967daf428caf5e92abf1035d90357b145d9033bd7e2bcef08b57c358a6514e40d766590322d7e15651b2c9b206919f6bf5ea34137033eccb35d6e06b81abcfb22d7e08b869de08aa429b9d9e64b1e72720ecf81abd8a03fc34528ab67bbe4ecb10d7d88b819e667afc8a8f340c29f2765a06cf90b5d6a79))))))))
(br 90
(br 68
(br 129
(br 107
(br 69
(k 7 11 0x28e73350bd5fa2626abf44e1a2044eadc20672146812ded27d19e8b9e645e72a59ec9c5646f93a1628c3d92742cdf594461a23c6f1ee6a2fc9d13aa35bca45f8bf28cef13ab799c5433d072dd7e33d461ec51adcf22fca326cef2de2a1bc9b2947944c4dafc19eb3939de5ba8ed31d)
(br 78
(k 6 10 0x2b32716f2922e4ca52acc8c51a0e48eb335176518871ed3628d6f1d22e948bb26ca32dc7b2f64628c938a38bafc59c4e6b390a33f85289da8eb335469de4d5230bd91d653628d6f15)
(k 7 12 0x1133e8db5d17f0d13648d773d1355d9361fc93a5c1fd7a9b588bb26a155e65ba6d7e49d111de948a3ab27b4ee4f0d10e2d8efb4c749e92986bed1551cfc5246d9188dae89b1464d9667d05951863165368d9e8b305d9f7294ec7b93a8c3a9239d96e9b868a50b3939de5ba8c5ba6e3a79)))
(br 137
(k 7 13 0x5f4dadccf146638f72aca331c31d5645adc5596e5053b4d51ed33e823d16b711655b4cc748ab41564e4696e5188e97a86add1614b3d3b51d4d4bd12b4ee3b5d0912771daed544d62afb43536bf19e63849ca61a1ee6a2d2a53888acd50d1475d28eae93d4e5352ad8c9d46849afd3607b43c3c4453551cfa8f08f3eb3da6b3)
(br 142
(br 95
(k 7 10 0xaa28e1624ca37796f691de858f224e85da4aa1e455598a52649d5da1c31d0e42cb190b9fbbcb74987515a9345a449192347946125118395f5053b1165ecfd6e10e598da4e96f4927a5992b4f5f7598a88b0ef8697b3f126147497693f52e1a36823cc622cf737c8d7b6d0631bd1622c735eaded29b)
(k 7 11 0xcf2dc5a65e2ddee26b2f26b073ec3bb3c7db1d0ead18e5b9561e53f31cab43946ef0876384bd6e7918e8728dde9b0e249caa1aca3778a30de794d833e4e77da49782ad759e50515779e495ad23896933caa1bd3617b6977cfd0eb3))
(br 147
(k 7 11 0x10d0ef2ff02551662ccefa49f4436460f28f1bc51afd67590439468f3bd664345ea1a36d647d966869557f391da57e1a434da29217eb346cf4ed126438f70d2a828d1eb33bcfb69045a05492fc5fc5e7a1574bebf3d5261a11a4e89b21e8d1567a22c5586acc2cd1a768b34e83b9561abf9ca94638f7568b119f2f7785bcd55d126ad2f49c9634fcf70ea8ba4c357e91)
(k 5 7 0xed4f421c1e51acf598b324a9d3b495c357f390a32057e10e1ad7e8d06b5fa6d6715)))))
(br 123
(br 99
(k 6 10 0x32c32d0e3cc79b2cfe266fb32d6f1d07996f154588b6988aadc4d62a7f658b71a63fb2d57131765748eda469c5596ff1f63eeba5d8d348c7dc4e2a9b)
(k 7 10 0x2ad5a4e879cd63a912ba4ca6c93936a50d30c6b4b2d0e2fc93b2c8eaed4a810ee50d4e5f8a3126912949b7d91514e5f9371d7988b33c45936bf2ae26157132441fcab1571589a9da70d05b6588ab2c2ae2b13538bb34c22a6334dfe26b1589b2d0e0631fc89ade3a1e71d1277987f2de27498ab2d2224ed344caca3b230d3938bb4fe3a1f71d91d444364e176f38eda411e3fc9de66992b89c5536bd))
(br 135
(br 107
(k 7 10 0x11622d7a2f616ab1464e9161c61a4cd235eaec519160e23fcfd0544d7a2c4286bd98c1422e6623c9791cf4998999193d4d5154ea8ddecb1239ea6214689cd491a232742e5249c1dd47232474117a9accc91a7657e822c3353be671521689a224fc91a7479a1d76b2196a344c3c90d4d4ab2721a9aa7e2953a434f28d0559ac671bd96ef0b2228bd154674395d3c93182c2e72b3)
(br 137
(k 6 9 0x22cab53b4c2448b156d365af42dd5609d8acbc69aad96c7055a5f59938ab9a9270ab39a36ba32cab0f24e95b2ac9c2953a8d9c812eb21dc8f9a90eab12b43bb5a6b3)
(k 7 11 0x15669b1c69bbc25e5693b355758e7797acb1767784eb1cef6589c8fb3d0e651a344e6570d21a2362a236733b21a13b3326a86d46b211795cf455a5f35436732759a9410e5eaed4e2c42167334d62bd65869a1ca8c149993b4ccc628da614653ae8a1d44a3266469e4e62bb0b2a2bb34d0f5925641487ad89ab2d2b979da3b55b2b68769ce566ff)))
(br 138
(br 105
(k 7 11 0x18e8f11f37828e3f594151eb314ba4888d24fa2f4990b3468fa8694c47aaeb2ef0b121d7a63888a3c4fe0e8f9bd6621cb10da5ec1423487888de2f4962faaec45574b77cc4598c70ab478deb34d8c723e4d51eab2be5e887639fcfb130b34367208f5eb2c89acc59a1c6388f1bc875992377a6eb2226b317a518ef82a269b1de59a1e6228cbd31c21d36ef10e21d46b318e5e84daf487779fcfaff)
(br 99
(k 7 11 0x49a6c21abf4dacd33059a1cbf4dbec998ef798ef073919e67f09d91a6d7e3bcfb1df330fe4cddef343c740f69b5f8fb1f6f343865ac491922bf4592314ab314a3bd0ef34ec9c26d335f9235988b2745eac5962468b2fc93a66877dbfc79956938994d96e0b721d967f26c5baad3b13)
(br 89
(k 6 9 0x25e5fced1a1bcbf93a9427f2fa886f25c8793831a8cbf21e6aff0631ad1a4392323ef323b2f3785299c3791d434cf2f5fa6c8f9fe17f172f44feb2a4a3a6391837c9c1bd3a9fa3666d7)
(k 7 9 0x7f4c43fc746597f271f658e629b09d5189d1b6462749797e8b99b5c7f8a3538939372f127919e67f5f93508151c5c28c53946818b8db236bc347f93343849e3e54e629b08298ea691bfd9613a58c8c2dd3a45ccdaebd))))
(k 7 10 0x11f0d31c2ae1a2ad8f13055c4d8e9109b23e13d1eab5e8ed4f4b11fe8744d8ecb0876588f21c76a4c4391eab488a12228f15d2baed88a0b312629aa4aa4a731f14915769a5c3536ef11e28c3ec15fe0f62b9568f11f358868da532d2a8a735b82a266f4d90b10b519370d2ad0eb3)))))
(br 76
(br 105
(br 89
(br 77
(k 7 11 0xa31231bebb134151d123579de379ac379febb23a08345474ed1bc1ed5e6b89c0c93891a3e6f899fe8e8875d84755f231bcd715057a3494cf4a39be8a8e92311d77a3e6f3586f5d89dd151d2edfe15c779ac4e49b1f2eddb21)
(k 7 11 0x2770544c83889a3eed3b91332d3b42cbb9ec848e85dc74de0cfa59773d27b0306b33e431376885a772120ebb7fa1c0b33d2b447cacb6415212422c921a385917cf447696829490aa37c0e26ad2425166623b4b67c1cf616424275479043391f2b2264147947ab50785840e3a33e8b0713a5ea3b2b246378a2ab28e964bd40cf451606ad1211667a56bb4d6af))
(br 101
(k 7 9 0x22aef22ac714224cee0ff1547c84484ee5682f51f131db219192183a447fa3a1271d3b9423fc3b9b66224c486262f676ff8a89307728642ff83a1c8f8c79887711f639ec8f91e546626d9384c4daef0dac7038cc4febd8a8bb1fc31c7721c54475165e8ef0711f48d8e7b13f48eb2a29558e82b8fe779644d989b6429b)
(k 7 9 0x15e1ad0f1d090cc67a4557a45521206919ae3a1649cc85da4753140c8ea63151234feb2574ed989558ec84da9b113819de63845b1cbb4081ee2620a7b63a3c2dbbc4753d11d40c4e066b578f720640d237b91454e2a8186b939b536ad)))
(br 129
(br 107
(k 7 11 0x49d0b26c94a340a3529672742d7e9d28a2beb246885afd3a5657b2502cacc8baf4de42cef2f64624e859bc81a2889a16b34fc082b393a16cf48eb24e457917210b29d52cf492939938bb24e85a76cf90885936af1e45d93626d5f2191826e432348877a164dc854b0d0bb19f2742c9e2fd3a19e8b0cf45946a121677acc48e16bf0de91a6eba2fc9b29457916cf41c77a164dc8e431d)
(br 77
(k 7 13 0x92a1a17f232ce432705541e5297c4c2272949493a4b5959a0e167279187b9472341e3a2951313b4f5f71d8a852afc2f64e9dace43872b24864683a2a3b50d4854b5310d938af8a87dc9e4644d253b42266f2c9420af37c34ed20d642b526768ed57d15664354b39)
(br 89
(br 87
(k 7 10 0x2b2a2c843dc4ced145564f619e7b0f72138d0c2421567a7b2987b2261eeb66b5686b5f94151ca50f6164d7590791aeb25fa431d95c9c499270595fa0f1d35bbc93a760b26b28a8ec84388b235d665621c6b56847926571e66f09ea3a59519ad7f0b)
(k 6 11 0x8d093939543b59e3b46f5d86f24e4e0e2958ee5f95b3f8587d916931addf1d0cf276422429d23a2726f13ac733e7a1766f1ad7e559389eb3cbf09d9ea1b271216797f1d8589d17e49d3b9ec85dea5))
(k 7 13 0xed24e3acf090bbd2642d8ea52bc4998e3ed761dec733d2744d2241c8b24d5ead1071dacf2ec41d1577a4e3a05117e46678cf85a264850d11ecf93a2c3ed0b8ea4e934886b42c77a16a321a0908d63aef1618e9554352327918ef8a84ecd649c760e8b578551422c8d70b3bc1661677a8c4346b93aed4abf))))
(br 123
(br 77
(k 7 11 0x3cc3fc519272786a3ecb1fe8eaec7d8a8a4263d0d96286498c77fd752189cc444d8e2ec7988b5dd461aa522e6393d1f69fc757a22ebb2f4c7aea432312321a5b6af1317af35f9132949318e5ec8df61dc63a4c1bca545bcc1fc778697a63c4d9715)
(k 7 10 0x4995622cab638fb5dab47f81ed5e31d0d52bccbba88a512652becbb93afc27f2740886c9d2624d15102cf8982f8ef0d0e22870d3b94389cc489c55fe3fc4355a7fd4486d0c8e89d4764218c2f92e8aa4e1a1ff155ec9d224f50d11d9095186c9d4acb))
(br 135
(br 101
(k 7 10 0x711dd15117311764f616b32ba276425e89307922eb323868bd11e49c35fe31cbd049c9d1622e468ac36269108b90890c2c4f642713bd3a2b2b0a7b21544908bba89c491a76ef86a948b842cee9d10b90cf56623491a745288f2cca391cf5de2c49896683c142a8833d5e89e8eeb30f245c4c3c9de4f4104eea3a8c8e1ad7)
(k 7 12 0x176ad35c22d267690b256bb0ed85885ab438a5f2b5da1dfe49cef1467b1ac24ead8690790c4c24e532621c68a14eb27b6792735cac2c8bd4848241482d65459589892ba2a04438d75d56c2d5e48c859dc93a4648c595d82aa84592ae4185cf49091b076b94b1cc9093b43aec959219e895aee1b273bc90921768639764e9db219ec2d4ab3))
(br 138
(k 7 13 0x10d17a15a8b93b2c528ff24c435164fa44a593afc39838a1ca593acc989f63cd23246ff868f348d3e1fc6f5e8671b44596443916710ff2695a7959a6c799967d84894a1c50ecb2ccad2fc7d97e0e231a44478f6a5659669d0bf3cd134ad66af938cb3ec49bcc2759691093cf5660ee9d658935fa947d891a2d96ff12b49de648d66af7788ea4c529fefb27a93a3b232467f9273f83f9272757c4d36c7)
(br 89
(k 7 11 0x86c2c4ad271d3b443438bb51d21a4ec4e16475de25f0d12b2ac7438a764ea5055276567784fca70d0b31d2743987143bb616ff24e3d92344e9621a4ea3b279588f2fd1d17e9d17eed85abc49e1691893899fe42d23127130551e5265dc9c3a976ff86a3a1170b48dda9b)
(k 7 9 0x3d4be571d0938ebcc91a6c32893cad1e2bcf623b0b1ede62943f9db230a593c4d364c4910e2a5038cc6469b5dafc3b5222750d23ea1bb54a1dc43a849b8e83da4d0b7f90b113a19c438a6c1cd424f439bb4e21cd365526689a2e6211f2708b3b87732c747f8ff3b87b24c32a2e4f0d07a42cef8e92f86849bbc3b89347c9ddaa507f5f8ed3ca6e46cb)))))))
(br 60
(br 80
(br 105
(k 7 10 0x5b93e5789f4d8af32c9b3dc8c4e89f5689f3e8af26c3ceb2ef8ec547f843a2c94c0e263bd21137038ec1c56903045d6656878ea2657b3c7f93d2055e27d3643426cbe29c7415da2c1e2615dac97495c45078eb3d0eb3)
(br 129
(br 103
(k 7 14 0x931f6599462ccf626ab322c318ff5d25242cfb22d21ac95459ab4a0a924fd2f50d2bacbbe3a8705fc751615977c7526911261493ec742ecf429c3566a51072b417a5656c9c1ee5656c2d66af03d85545c9c155670b9e8438f6b328c77a2e3ad7)
(k 7 11 0x11d2756e9b23a4895e1e71d7785f475360c69b5bc5426dae7b03fc4d1d23a9dbbd1610e8b23a9f4d83aa529b5bc1c8b89326d0e23abf79a9424c35926bf938af1ae5290ebf8584750ebf77856d1451edb1d2746b24d36b3))
(k 7 12 0xfecb13643596475e6a533c859963fca63b90b5f88ea8b0b047cff4999f5929c9e5624d36b3085bfca525656abc4ed5e6b856a0f3589857a732b2b64e35c56abe16cf598cf18e59c4c63966ff049d7e1aa510b41d6677b5d970f121295154d8c715e52936bf7983d9264d94abf09ac7526cf31df6093d262a6794a8b31d96f7)))
(br 72
(br 86
(k 7 12 0x1de2ee1b230ab63b3c33d27698ab33d9633cff5dc3c918ab678812468b33e4e33c8e91d9ac8d76f70b3d257624ebb40815657d66267f24ebb869df1515631d3626c4d957150af44d164d91355c1c4d8fb7ba267b3f8bf0f6af2acd63ed2f10ebf247275d88aa3b490fb23d13638ef351a65da059f03)
(br 95
(k 7 10 0x3293a41cf346a7d0d13a86b1c3ce2a27d764553a13649bec4dbccbb8e8a54561af715e4555d7d88aa2c9b6b8bb4555d1598adb5254e8bb24d250ef2dc679e7598a84d96f1541ccfae9963a2bc57c5449a961b03)
(k 7 10 0x20e93b4c8e85f5791d83c0d1521a2ee1e1218399e8b2ec92a2aaea424547b86a6e06d709b11541e427d3b51648c3b9eea509b1de931586855d6493a0ed37789b0ed07b4dc364f230e257e1a76a958ecb)))
(br 107
(k 6 9 0x9b051b2ddf0f03bbbc7796e7d5184e8b73ec541547d9e8a3ca523b6c1c4ea4a194599e9395261aa522a868579acef0fb5d929b53703)
(k 7 11 0x2948190d21b2393836d650d1274e5599289f459f62ad322a33d150938aa0e8b31cfa0ef8aa0e871269188b3be2a839f5fe41c436472721af70bb3e8939f5de0867d0efac9b61b154d83b92645c3c26e1af70fa4990ec752b2c13ebb24dfe0da935784561af714583891a2afb434db034d83cce29f1370d31c26e1af713b3593b7d89b86c0d4abf))))
(br 148
(br 72
(br 129
(k 7 10 0x26deeb733c2bf074365e474959f7457b88b12669b3e26ad1160e69d2b45f15f0d9383f8d6bd26a4d6268ea2e0e23a8b67afc5d85fb3c4866a274bf4856f074584ba0e5d2f50d12e274bd83ac4234bd83afd36d7)
(k 7 10 0x12305fc767e44ced91b2c478b144cbe0d6c756857c34ed23b071dacf24683b2e42d30bb34e1a44d8e10d69c4d4e133459075eaedae48448e26c7434588cf89a0ebd65c3c8b869c757a23b3f0ab3dc9c659e6978684bc3467c764214e4d97e9f262156ad67b1e8af7))
(br 88
(k 6 10 0xf7196d31a6cf41c7b883c3cf7659f48385f93893c8c0da4986cc4977b8434dabf81a6c5e9a61e6f70db035fabc5e8274bd8392e36a6c48d074d9f606d7)
(br 105
(k 6 8 0x435352625159eed1db1d0be3d91f27d6644e064c5237b8b390a6c4f87b0f66b28caca7a76a1d66af)
(br 129
(k 6 9 0xbf19e22c498cf4395567131466397e1548b0de5fa756617e37a745fc1e2616e9717f0711624e7e4eace3a9b1364597e0e27b0e21bcfa76a1d66af16651851954971fc9d4d84f642474e23eb3d16d7)
(k 7 10 0x4dacc89a3acb08b31d9608756c9d660f644d0e44e4e28a43cacad85acd5e08f25c8b5eb2c3d90e9388b21e16b36bc3c116c79199e2267db3ccb43845bcd5e32c5b98e2dcc7898c765cc4a58bd93a43230cb5ea5d36f7)))))
(br 156
(br 80
(br 44
(k 7 10 0x911165ba9491966528b3af9233ed138aa6c59abc2cdfe6b90b435161aeb34e877966a357c3c5f8bf13ab34d84d9170d5293f22c4d842d7e8159a75ae1d428d669d4355f032be44d2249d31163491635f4d840a742f8f667c355ed3)
(br 129
(k 6 8 0x12f2fc91827cd67d59a6c4d96e6989b34d6667c4c24a93a2d9e2fc9b4eb5c438a3408f65883d9022050eb33583d8de4353d2b4d6b335d9eaf)
(br 105
(k 7 10 0x17d1510d3fc8143acc89b3c4ae7a222870af35a061b310b18697a40840cf4bd0b395c350e530cf27433e26ad9a867acd2b24f499e8ff44d7a2c4938cf8995e6b24e26e2227ccf43caf95a1e1b5b0fa0f643acc56b3e6a13a7713a6795f2b2562be2f3d19e57ab50345)
(k 6 9 0x45bbcb716f130873ea62276269b0ff2bcd7858858bd21e56ff27ad7056a56813592b43abd6615f9aa1a5ebfc89a44408b15eb5d970f))))
(br 88
(k 7 11 0x10f34c1b46581afc579a6a71a6122651f6869ae6d81a6c1223ecfc9d22d3642d2713a455222dd4acb6388b216af176d71261dd161dd3acb8788a99e454459b53626d4a0da9b57afc275461f49d0bd4885babcfb232943f9b536d7818488ea4f4fb230ea3fc433ec54274933e9234887797b2307f10cfb154db2c869233e891a2a679f50d8981f62aef57a9da659)
(k 7 13 0x43d03063957133eb2c8688744c89c361ea710531e2a81a6cbf11363886aeccb44e1e33c4098e8699f136992f2fd1381ab440d165597622a9d1da5592b1dd3b2118e2ada71365835cff45a345d9964e92b42d234cd134595f0f12333e26d3538434ed1db231ee42d30d791c0c4167e4348d458bd4e86b57c553622d0d2745e93ac709326e7e458939af232db154e88b57c0d7e59)))
(br 72
(br 138
(k 7 12 0x29c819e6bf04699e8b5f9762fd5e08d819265d8bd235e6bf1165eb2def350932aebb5f8bd31c8b99e24de68b65c9c4f97a4e8fb4ad233cd1617f2344d8e12622d1abf818fb22e5ec8c4593e6396155d7b1340c46a1a4d5275ebcdee9b19632cbf2ac93a2caf798d719e79afe06ef)
(k 7 12 0xf32acbb26c5d9e6bf1278689f9cd4b49e3acb1075387b4d99e27489c346592310307538933599f1d399760beb11213585f58b2e4ed30cb28abf3d99e5d886afc434f667b2e4ef7162838d310745926cf50883c8490c35ae1e70d1e71d26a468b724e3b0721a49a943bc8b8eb3d7f03))
(br 88
(k 7 9 0x246b4a6c2fd5e48d314dbdc2957e2d323117a2c1ca54d893a469b6bc0c3693a11e9d579ae22d4a1134eb2c1f99634dde9b35cfa26c9315069c55960ed65b1d035288b29c49afd5e1761f62a2273186bdc989264c51627c8b24eef3eb4c1f6465160e52c0d361761fc7d4dc0daf21)
(k 7 10 0x79abc599f691a269b2165987f659274595e2748b0e6931fd372124e24e4224e3b6428157b4c91a621a65f1ee4e4c431df665ad622de71d8a95ef716641cb3898b71a66b28c499163fafe3a22c7b11db48ed2764281578551171d16e9d6b93f11eaf22d4b03))))))))
(br 138
(br 105
(br 76
(br 127
(br 89
(k 7 10 0x8b18a7b1213da0ebb0c747d3711733a489cb0e8cdad374ce431310f35a2632d621a49b17a3ec65460f635daccb2ec9b0d65dc6643230bd1126d4f50e8986d4e56b8296b0ee8787736b2d621dc870ee4da32bd5181f5628f9dc0b2570fabbb5c643ca6e433b)
(k 7 10 0xfa4ea7c1f53ebb3144e9313687d5698aef0ef22d5a4d89d1b44dab596c71234d8615686b2ec9b628aca3a6324f6b1219e91907d90dae731323e93a63531469c8fa4dc8c1f54626c4d8faa33f91e0da7d4f882a326d43ced96bd))
(br 87
(k 7 12 0x48d4628d8e9b10244d8e44c6b5eab477a9c3d873103486d64847939a727b678d644d2b0d64da8c4cd13b39ec95a276b14b39c1cde257054744f9134ad1939dac39c1c4ae1e4ae2e98a2626cad9dce50221e791423ca332115b9e95b4d93b8ca8c8798e26d1990c4e46b3)
(br 77
(k 7 11 0xc716459a3a810c563946bd0c52ee4206296e8aad40856a04a306f3e83b8de4fa472746a3b21599e45888fa46a35e94e3bc5ea3c3c96251c7c589262c4bb37cc5962c493c141bd76659e47bb1d5a27c89b3c27ccfb5a0428cbb98a3a899bc8e8cf89c8d666d)
(k 6 11 0x3c8da90b2d030cb4f89f51af4428cf36946256cf28d0f21f2191902256490cf368cb24947671d495c3cdeb312b599560da6f1463fc8d96c714e24f41598a713f65ace3a274bd23ab3166bb4092687))))
(br 80
(br 87
(k 6 9 0x21a4ece42564db1cfa538a5acc13a8795b1cc2690639a4c2538b313695956c73ec644d93e2b261778a5a564dc5d6679)
(br 77
(k 6 9 0xfe275625997a10acb638b31e4a7170448fe79659665e8226d6ab1469d639f4638813c8872d651a0ecf598c50facf0fe9d588638fe495fe259a57a8b)
(br 127
(k 7 10 0x32cb31de6396e31c6390f335983f946690b33486935ccd7a610ef6384b897519ad7a10a4badcc71ec998a33dced660fe9f112c718e4f90eb3112bd659f421d6221cad63899a1d664cc34ac465b1d7a8b)
(k 7 10 0x10729f27067a2d8f2b29f33ac9a4779667911d4d58e5657a175355985d2c420632bd2cd161164fb14b3538156794fb2c81885196794fadc568659e53e2674d41e1e41c85232a367acc1127f29ea3ac8518ff339caf44ccc28c9334494f2b64595665d06722f4ab33c4594f4e9a421c2faae1e3f93e89b5b1cfb13))))
(br 88
(br 77
(k 7 11 0x459f41472122cfaac8c513b829f6d2692f6518cb32a0a17b3117a7d2562f66305b4a244594e53ca78b3b5cec3be4e7fa2cfa4dc95a073b4864b190ef659178f90728d669d24a8b80ef36b2cad45d661a22d171ff2559859c95170de3f99e8b6289f19eef2cc3b9de06793b2d3e45cff59c943b847d6936890c7e92cb4f8a359cec43843b2d133f93e67a2cfa79)
(br 87
(k 4 4 0x20e970fa9f069464daa7)
(br 127
(k 7 9 0x6f18e5d8f231d3a7d12e4fb144b89d0b69ca8c4b93a1f547259d89f25d762dd071195b93383a74448b73e90ea345acc43a4a0fe8720a9311242856d14f29f0d215a9f3bcf29d3e838a1c449264e9a45a4d244a7210ea315a9f3c9f516cb)
(k 6 9 0xcb314638794f8c74e8856288c9562dcf29f13b998794e682b5a8d662670f47c1bd8f4f13963a7429a6d4496b0ff494ccf29f659f4112b3519074589a9f44d4fab34350aa7))))
(k 7 12 0x8b5ba9c31e267fb2c0c68290f27d567d898a30d23e98c99c15feb303ccecab9a82ae6b3357566818795061a5246d27655cd455acd9629a510b74114617682ab638610bb869de2be36c3d3328d66117132cccb639f5fead0da27c23d561b47f4f9f59608f559334f9f56622cbb1b421cb5a730599acc4f88b4eb2dfe1fcc70fe63a7482a4a24f593fcf744d053e9b536bd))))
(br 99
(br 76
(br 140
(k 7 10 0x20a51bec90c8c2ccda2b4c290a94485663ed235fa743bcbf799034ac91c9d66af0fa3686d568ad2049317a36a6ca545840beccb1f45f966628c59ca42a54e8ab26d5f13136146b313abf5d8bd485962429b15a5993acb898318f6275472709cafcb1368bf28d3a30c8df6ff)
(br 77
(k 7 11 0x7d434bd21b3921a5ed44598b38991d2f5f7050fb40d23ac840d6481a2691c863a3e87da064be26167137f8bf91d661aa117e3dc5f9dea30ef2bd462951d5fc8d0344e822cc930bb1fd0249dfefb11657c4e0a6d1765595e3eca303edfe939b4bd91afc62c4e821027fbec62c4e0a91)
(br 98
(k 7 12 0x22c41516fb32c829235faec3ec8b32d5a2fc5fbed762cc59976f3196598733dc59799bc59a4d0f1d095c0cf37b9662472786881569224ea947d95632cab7b82ad7f4116655c153a2cc59a049317e4155a9115aa545c4c2cc91afd7644d962475116282cfc5f8418f73382a75f6ff)
(br 119
(k 6 11 0x45ab44ea82cb15a22cab0cacb13afb5f8fb24e99bcd031517da0459a4d0f1d0b34394624c672757ea512b818bf285e640c5f9432359abc28d161628b658bf17ea31164eacdf6ff)
(k 7 11 0x1fefb32c5290e0a1adbcd0357afc5591308779aa24e88745bed5a22cab246bb08b438a34ebed7e1b443cdaad15e52a745686f18d0aa115e2387d1b4e705599230da529235107f48eb21b4bb15a5ea845ec16a2550652b522246fb7f94a8b08717e56a44a5a08ff82a759727)))))
(br 68
(br 137
(br 69
(k 7 10 0x3ccbd2ac5995a55c9c55adc5ea6c4e97e244715694113b49938a51569106b4eb2d6e2f53651194a6a6e4e89d5244ece4c62ccbd4d85eccd4993a8427542156599f455a96822ae6626c6914d16d5a4e9f44ea95f719)
(k 7 10 0xb32dc4d81f50da6bed6e4649b59a842456e3ee32ad03f9f59632d6e4d8ad2f4ab272a11462ad4a4d8bd53522b77dbdc59996558b3378a116c5bb2c3193618c6f5bacc5baacfa17aa129a511429ccd42ae93271339a89abccab52c65f69d))
(br 127
(k 6 9 0x2fcb317e2fc7559c8c464bfa68a15eb2c5f9662857a14658c8c289665f8b8cd4ef50ccd165ad3315a50a32a30b328dde50a32b19f93321c9192365afc318a1349238ca8d3afb)
(br 147
(k 7 10 0x93142b30b38bc8c7799629566f30aa4d8a348bec2ce461de21d96a12cde62cc43bcc368ad285192aa8df73f13d4750d0f3358b3519854a0ab9bac4a326ebf48a2c2fcbb0f65597ecb9985d936bf91843956cb48c528a134a3255bed463ed172aca5598cb14a8cbec5e956a12cde69d)
(k 7 10 0x13316e435defb0fb3f90d77bcc8b96621a3ea84bd7da6c28d5a2fcfe1eefb32d6e1574f0fb40d56a309d7dafdde2fcfb13340d56b70a32890355933266fb79bbd4a4cd0320699bec5f933659337d9fc4ae061666b1eccb9984eccdf6ef438285462f4a12cd17231de8bc0c17f235e9692454226ea348d034ebed371d))))
(br 72
(br 52
(k 7 11 0x57cade65db143898a2f49d508a1298cacb0ef79976658939dea3226ab32cc2ad032a0b2b26c2c441abe56f30a1298ca2f537136287726c5119429936a165a2c156a19aa4e2ed8a23b034d88eb149b49d97170939dc656588b0ee9d16e9b6285d2270d27427546435eeb718a3de5628d4b3b90544cf74d817d167b9accf1164db16b2bd50895879a1e4f5114282cfc89bdc89ce55afb)
(k 7 12 0x2b4fb1964349d0879aab5f6ff0ab2f5961fd5a32c659563ed16ad5b85f95a2857a8b15a4ebed362f53313afb1e68297a8b62c4c658bf2acaf508af24c3ddf6ab1569d0ab7daf5362aca52c44d8fb5f88eafcbd50cfc659365fa74819e6af7784d93a4589b57c4c2950e3ed7e589ee2ed3a136bd50879c9c9597f134589597ef357d258a59))
(br 80
(br 140
(k 7 12 0x4cc899e66b459f73d1669f8b1458ab579f49e8a512b599f62b6a9a9f35559f4528fa2955a8b8988b15acb08733a7e45bedfe28cb33cd2b0faab579847d83492ba79968b184fb17a409f69b12f2ae662ad0fa79f67d898cb0cb50517131462468b20cb30d243a8cb2fb7f9034ac9b2ad5e9d)
(k 7 10 0xef49c55abc8986723c93a8df69b1667d89b0f7275360a29d5b9f62632c86bec598bd6587f2ddf67d7f824699a2d7e57bbc3ee7a2961a1f7134ea6cb3391ee458569ee2f517358985bbedfe18a77cacad57857bbccb15a32e7e4acab57ccc629133b8ef95a2c5b89aa1a8b528bd7f8ab1febd43beeb23eccb1663b87d3ed5b131f6ff166af2265195e2cd1640e2e19c8f2dc21a8d397da6d3a69))
(k 7 11 0x378fa870fa931de5998a5fa2c3fdde9d18aac8899fe9d08b3ed3a274facb0ff4eab47b83ecad5e45b16d2690b71965589f7d916c589865adc0bf2ca75f6ef7f824c8b7995642b155f390f34e87d3142ccfa6d0fa1667d7da76261171332c48d1655c2cce53afb7f8799161168555b155f19)))))
(br 93
(br 72
(br 94
(br 107
(k 5 8 0x2072515ec51277d865ac6462be6749266819233b83ea2f2340d373913549cab274b7a0a0a89)
(k 7 11 0x11f0d68f92b26e49e566b1ee82c7cde6916e47e4e890cf4d91a1e69b93a6426c82ade3a23e9fd664e22c82cfdfefb0a39a9352de3a4ec3dd6e510a34f90e1ae467da35fe0d3490f728a24569fe9993b2c414f7274af2c837a74af15e3ed5a8715a5788d4dbdc8b8ad999f70534882c743cd5a48d372709d3dd1a13efb82bfd32c5))
(br 129
(k 7 11 0x459330d0d686840a6deeaf16e8394f4bd363ddf71d09935a1a26446964459330d5786f22c990899abee3abf256839172657e4849b91708d79d3d36f7040d3c29a3536839e44588111a8b3cafd5e3dc9908bb49f63b9e63ac50b7868bf468791074691752afd8a2b33f2bcb1a7e57a6c4fceeb75883bd043d902484bf45cec6293646c5d3ad7)
(br 79
(k 7 11 0x468ff4e964891053dd363fd1a9907dc749d4364e48cf34d8791272ca747fa651abf11a49c79868368fa86d048b10d939e56214986c9c28d2386891c364eff4c8ff1f72707d3c91b454eb2c14caf15e7b89da4ef7a08bf3dd1a82d24b21ff0d1273fe0a3cdee7d20a9d10d7fa3532c5)
(br 134
(k 7 12 0x93bec18a5953cec9d8a4a6cbf9382fe93236bc5c2b3270fefb4d98a9914e3157e45caf4dbcc3ee2e4bde645cf702fd0629b162e3148953a9676277595264e0fa28e2f23123294a39fbedae7711743cff9c8a0bfe924c93545c314af9c97343eb33b13b2aeb3279585faa7173fdf60bf56bfc4869226ca732eb25897f3b127568af4d9275fa66464bcfb14e15f2f4dd3de68b)
(br 139
(k 7 11 0x7ba34469369d11d4da6426d274e84da64cabf0af4687715e6b276533ecfe3ee4e1ee6f1fc919e6af2a651a46cf4dab4468fa23491a6d3ad70f312b5297f3b04197e8d959e6af11a1ed3ad79c9534cc939af231ee2357ef3a4b14194895289b0ee67c9d9617491a649d5f93b4752715e7d2a6999e7311e6fb568a514a1365fa355f390ad26cde3f93348cf3579231ed7f4962844a0e5fccdae8b)
(k 5 9 0x69083cccf32ca943fd27358fa23662cb093a74b2234cabf266d708d414b229499a46af3c932c5))))))
(br 76
(br 127
(br 89
(k 7 10 0x8543a346293e790f24848297e90d7d1a17e9d0e67962ccc62a4e544a32fd214682095a5fc9c5fb14aba4251a6cf22f66d13a1f4599fa8c14d62a74afb5c8633230b12fc468c6a34e9374cc28d1a82a333f4350a434f2fb)
(k 7 10 0x137232621ae46cb0a348d962348ca758a9f17e28d3e3148d0b128d365f9b46597e0fe8b27d3679918519511e4ff231463c87954647277dc347d8a8a35195384dc144c431c7e7691a34a9a47271638f91f9193f7dc65963dd190731ad1a21c6b20e3283a758abd))
(br 82
(k 7 9 0x8cafc9b0f25390d147270599dc657e1037b9b440d0d569e53649c93a069d62a041fdf6465960daad4d92110f569e58a8b2a2628cb9389397e51a74518ad5f9b4494da08e62ced274ec86320da93a76ad1213898a732764850d21aad93c3cf2b3)
(br 87
(k 6 9 0xda9b1333cd0246646a72463cd238b8918b319236062472786afc82921246cf3c8819e75148d1a3cc67a473b8c905087d853f333cc435494dcf2466425fc8e4eb3)
(k 7 11 0x564935f99610c8520a551e567271024f966205f6c50b3434bd0cb1d4085197eb3233212071d918b340c7d9e60faa38edec798f316d82bee6228ca8ad6fb8ea0424ef33ed6681a4ca89ee28e3b2336848d5a812469f22e7d84727de6435491b4a348646b310248d3e1029f1cd2359c74f29b))))
(br 88
(br 107
(k 7 10 0x13926a869055997a8917b190893288993892a2f2324b0327efb4d93313b3ec0c3ecfabd8c9b426e0659892acc0df254dc0cda2765ba4ea5868b726c5196e4dc0c498a38c93b4daccfa7908cacc5ec8c4d93343e325bc0cde40c8caf5f626c4d96e1bcaf2770f8cc0c8c86f4daccfa9d)
(br 77
(k 7 11 0x29b3b414fa1f4b34906f22cfb5690520a593ece45a6625ecca22cb345cfb82a244ecfa4589face4a27eff7dc648f86f0bf939fe8b0de7d598a09471917aff7da743ccfe818378fa9f8f9272b437a2e45a9449d5a7d8681b521afc951709f5262e45e46495e7273fd6627c59bfdf679)
(k 7 10 0x464434ee4090d458a4c345b916fb939e45ebfc4351610f3513b194f90d2755e45cfb21a4fc9c4f9f71952afc4e90521d3e1f7195e81e64e5ba329f23224286ced6e8b52b2c3c8569e49d1165511e3250427643190719ea1a22d5a79938a0a0a11256a1cf32713948d27047369473f7dc65feb3)))
(br 78
(k 7 11 0x32c8ba9c9988d879465facc4ccc65b82fe2e81bec4fc5fd5d2f37acd371d0cb2fdf625e6f2fc43ca32fe2e28de6a559c9c538a3659f64cccb196fb5e88c91a9d8a73197b230799a91b33146fb59bfc7d8a73ee462de6623453c8c3797a1bd1b3359851bec8797e11a8151c8c9386f46cce2e1167d8df5706f4696f330871bc712dc8dacc3c2de1ea31361be3246afe06d7)
(k 7 11 0x4657e9f0bf2048b6bc0c46acc3dcbf35c812cc8b41c347d93e3ee1a6587d22e7dc3499a068b6b892a3493c343e91a49e1b5711b3326a86a8c45e6a86c3d66790f2819664d50d22c2fd0f9dacd4a3ec82a3221cf2b37fab43dd4e2ac82a9dae1ac7f96f053dd361f6598b34f8872a245c14f753bfc0deb333898a365e2ccfb829ee9b11a82b5cdabd)))))
(br 123
(br 87
(br 129
(k 7 10 0x2dc1232b4181b5625094c489ed361b411b2b11a654589dc9446c5d3691348832ac4ee4a8ba6c38a6e234b12b49bb484694c9b90a2cf2c504da76918b8b118a46a4516136f328c28e2e3153b929b49191e51a2cf20f39da8a51d4532bf)
(k 7 11 0x132235421227924e9986afc55b1516136c54f8a0a44995ec4c26c99132a75e84091717034a2e1a2462ea70915e88b86c4c5087b26c26c8f34a2d2245c26c8f48a2cf32b6289acac1327bada561e4994dc5c45d224caf57ef3))
(br 81
(k 7 12 0x9b0692455a53936bd2065e848c4c226268b2f54eb707da062751d8b97a1129d45a848b913458269b57a81a653610249d3efb09b1fe1a81a654a0b74f8bd4351713136f315649e2e2ae1a2657afb0fb5b86d225370348afc4c83cc9c266e689a6d6221a99277130999393b44d1a911223c912ad0a186a2629f139a844cfb210f30d93ac51649ca10699d9139aa4e911fe3ecff93a657acb)
(k 7 13 0x26c819e6899214cb1422e268188911248af452a264dc0df6b7049e468995649bec6296e18aa0a2cfb89c0c45e6a62bcd2222e62bccab0f24493303528f3048bed133ccb244cf344af411e59226268b11d378a122516245391e45ba25f7034dafc7994a2fc24d7ea12d282942b126642132ff26a1329193889265fe731122b32748bcc4e469509222ac459fd124cc4d7acb)))
(br 76
(k 6 9 0x8cacc4ad3b2575f1070da51d9e771959b3c07f1ae7721516a21464593723778ac86b52cec35c8e32bf)
(br 80
(k 7 11 0x206722228baf846a4435ce66a77afc3788b488911565fa3455a7672c50a357d662056e1166b2c58a69031a2cab9a9361568b778ab5b92b2667b26cab1223fa1a2055a8b6293512b41d16c5679e42fc9f2ccc21ed2b13a9b3789b2ac59b3cfa234c533d1719)
(k 7 13 0x22ccf1acf25eab45eb5c4586b22c7f26cef9c86b2ac9b3bc8b3cafc45a26116653589b22d7e08d45c4cd224c37a2e7b0815664a2362e9b09336881568ad12ba4c7456cec8693b36d64961374d3cd3b5244dce44dd651a67a2cf2c511923c459650d5f86b16e0fb694657a9b6b88bce4368fb6917a29a8b19e7d36c640831c4f32ae4a9326c24aa7abb6933ca638a2cda2ac9b116cf3e9e58ab1)))))))
(br 144
(br 105
(br 72
(br 98
(br 76
(k 5 7 0x959dccb19e9b09b4faec5e9dab120e4b93a4689733e3a25c46b3ddaa7)
(k 7 11 0x15e53a2f2333c3d6462bc5396313a68b129e1a1dc4b95e6b1174ba4667a6d7a76845eba76c8ccf2cce45895e5d84d99683aec83ac51623489af489c8e2e33d0719f132274d4348389367c754e2464b94323d9ea72d29387b6788746abddb290ee37829a5c7d4343bd2b29e8fa6d2eed58820759a6a7e2748d83c9467a9a26d074e867a6d1b171f447a261edde2470331d3644c9b67bb55e79))
(br 101
(k 7 10 0x9d0ed948f21f58e3d47753493c8d074eadc1f4ed4f8771fe2f90f246ff83a2c76a7d3abb21a4364e0a24c9f662434869da651da3fd273c9327d9187d5360eb107d9fa461567112e91a0ea1948ab2749593652c9783a84d224a7aa35551fd32bd)
(k 7 10 0x2464b99eb101b4ed4fa65764941dcfe38a657a48cab0b2b177a6c08b8eb3d563b56e25d2333c6919e8392341e67295ea8429b133684760f2908b91a0e731ea2fce56e1eb2308fca5ea57c1c8e9da21d234fa6576a7)))
(br 76
(br 78
(k 7 10 0x83abc91bd43b8ffa68ff4b853bd6461eaa71febb83b1483907898bb41c5dc8dea1625dcfc478fb23177077fb2c9e8ee83a323b44789a2ecb3230de76919919f4b594546502769193b646737a9251644bc1c5d92e47bd49c82cce492c9d967724e4ba7249d960c69f5d9f42ee4611f1941c2b9de1611f193d4659de76737f83db1c1aeae4ed23a186b1f519035d9e46f53d8ff83aed5eb3)
(br 54
(k 7 11 0x232cf1cd7a26ea1a3e9f5da6c2a69b12aaf246f55da9c82a26575fe48d3127e871233ea7e4e131438fa1fd36a309b3fa7d7a21c3d4a9bfd274f9f424e46cc53e9b5db2c22cde768679bced1f626176299bd2314567a4f1910247647075784964ecb1da1a47d5dc644cd235dc1dfe1ac918e64951d93b3c3fd1a2875d5ad259391d67aed361fe6b2ecaac742ee0a2ecf35d13b48eca25cbb8cbb5eab3)
(k 7 12 0x1fe8eb1c4faec41d620fa9f5db2c3b5623b47d19e9b55b1433cbb57893b3cbb4d9ea1bd2324eac838aee8aaf09ba389ba686b1567a316bb130bb09baeb16b23149da7a4da0ebba2bfc3fe8af54686b15e5717620abb42e4e899ea6f24e4f4628ae35d76261775d7ac8c1ae7aa68cb4eeba2674d57576ff3e8679cc9f20413695a891626cea6f26641e16ff2d68196b18a5d8af26d9f5d4ac8e3ab3)))
(br 88
(br 60
(k 7 10 0x41d263bd0720e869daaf4bb1422e0e4654f48d077fb2c43c9f3e8276534b90f2527a8b15d439f5feb312e838871bcff5986d1a4679665358b458b867acc34c343f99ec5458bb22e9d84fceca3231df0713e379feb33e895a3ec519662c8dda9b)
(k 7 10 0x4344ac9b598cb869f4ed0c529d5e16537290fa5994e4a87d29a510bb4a8bb3ec1536690bb76a8a314b3167272ecfb191fe13626cfb2305da2dff076587741c3b9a519051c9cde9b09b277194591926dda26d07177193e84d89783a2c929da7734bfd669d))
(k 7 13 0x33c45c1e3a3d5dac511d0ef3d92e67bb58aaf1da12ec73eadc8e8ba3e9254cc3fd0e533a84dc74f51371767acc5b95e26cf52bc4d9eabd2de7e05f45d36bd0cb3e94eb71023d96e63abe46102af08ba6e3a7f895a2deabd2dd2e1ea57843c74f553b144ba06b70d221e3a7f89709734a2deabd83876c3c77a3e76a6c83a3e93a769990743cef4591f7689cc7d4ef50ae8fa0e1dd07858f5999daff2bd669d))))
(br 99
(br 72
(br 101
(k 7 13 0x9f2c43eaac1f6aa9917aa103fa857a4cd6e22cff49d621fc24e794cbb576274bd04c9fe26314997fd340ff133fd274cc342ed331d162ed28c8c3f8790e262a757626c792f43ca756e27f27184939ea9d559ec6287d558c53b56e0a13f98b3f069509557a970691e43ba653a2661a22e6905fa4cbb314ca998e851194389693fcf5629e5daa5)
(br 95
(k 7 10 0x2ac4c93355c2c99a16bb0bd55976f321679851c2cf386885bcd7a7b18a79865315322deb3c2c62ca432a661a22c9b2aa0fd2f62aed3a22c17e4e628f78b9329b1294e5164cc2d7b230ab2ed0b8b885a4cab2ecc54c8559769986885a8cab18a38aed3aa5)
(k 7 9 0x55bcc89a6c5188b116af7988b0f2ed558b71e65299eab50891c0d36ef053515de3b8ef14a7776885bbd131625794a67cae062bc76adc5b81e64f2357c0c4c8b72f6462f59f134d83b54a771234ea0c4b87991a6d76c5)))
(br 76
(br 78
(k 7 11 0x77a265da94578496332b42ca3256ab2ed4abf14d0bb3ec8dfe17f550e2629e4164c53b8ab2ece31952b2c49d0b9ea568c87797c3c8ee55d7e95a332724e2fe168cc4d4a48c23d7e8cc2c7b1038593993cad5e42c9581a57f55466173917685a568cc8c49e568c895b1492c650b3bb2dfeb3)
(br 60
(br 89
(k 7 13 0x10b216a3a4642d234dc9d133fc26d2b48c4a50b499769f8932ee473d938a3d348593662d76261470b26c91aeccb7f9f44989b91849a469bac9255289b2165509bac90b26cfb5d8989b315132b30b2b3237fc344dd4312626e8e7fcac50e166290b77877a4cbb4ddae1a18a774f49b2164d98b2b3996b2ec9592b0b216ef0fac526e471d)
(k 7 10 0x7fc34ed18b1d0bb7f95f4d25c2ec3eb2dfe23aa10bebb4d83dafc5191d43485bb64e9b57c8c4db3c5090d474a1559360fabb65829a4ced093284ab0d5f90d13617e899de3d559771d033c0d56102bf5d8ff65bb58aa5))
(k 7 11 0x45956af156a126c8985dc8ccf4db1457831c9c5da8d362162bca9a86469b1febb2f89b2bcf6232592854abf0fa4d8a1137232f8f64b9192854acb2d6409267688b3bca14654a2168c99c8b89833d433d2462476b93a270d2464ae0b1d3b536257054644d9de13459286168ca2dfe20a2fc7fa6d4275232932164db3d5eb3)))
(br 80
(br 78
(k 6 7 0x3fc51abc0d2bd45834af62e9b216256f5799361371d65a5c5788b4d8abc4c8c9365bcadea4e493a732b21695ccdfeb3)
(br 60
(k 7 10 0xaa4da2609b8bacccfa2867a6c4cd66ff28e2c596a509b59bd4bb3d11633cb3578b3898b37f8819e72552c34053858ff5bcad66558cf2fc52aacab9fe95acd162fc33d362fc9babace2f1d1964b840d5679bbc42cb729936cb5292b2dc778e25b936a50ff928ff3d666932267f92b7aac5667d)
(k 6 9 0x7a94a49d0b45a2f3d1fe26cc542eb252c345b956599f44b96615f0b2accb2790b32c8ba6eae44d1d2474f1ea8ecce5729099acc0e62e99a967b19)))
(k 7 11 0xff2bc579eb29156458a55f8a56588b0ce20b2b3d5167d3b566691234593d998af3d4a58b8f512b59bfddb192462bc5da957e1f41f45134876916598ca959645c458fb132568c8690ef2dcd27d65bd40fb3928a3282bfd669d0a549956035bb576a55f8ff21a1c4b731493bbcfa3bcff08b8b87143c9c45926c576a9596494529163ec4c7793a1171318a77b2c62cacfaf50fa13b2b9293d99bfd6679))))
(br 123
(br 93
(br 76
(k 6 10 0x7f8ff3d6468d246246ff123939fe911e691abd1abf071938ff46b2c4288fa04a1c1495a8645de731368519b479528f322f436788bcc54391a6c52a861fe97296562960626cf547646c5)
(k 7 11 0x117041c5d1a0838b9649b1c53abf22e20cb7458b9a5679a2d3a28c67a6d7acb25e25e061ff4d206a548cb22a68b40c5654da18acd360725247173cb1452a8616ea5316560a1d151aa57989d5351d91a9c49cae93a86a6d7e26c0fa9b36cc42866d4db3c45a9596b1))
(br 101
(k 6 10 0x9399e99132a514349c45a764fccf45e869b36ac450d321ea9911a4da452e3d44c94248cec489331367af4588a55f85896e629433f25c26d620a2b134932a54589b1334d0d24c8ff1e71d50cfd7a9d)
(br 95
(k 7 14 0x2642651e5098a8b24eabc5e4645c999885098a5e9eca555c4c2451a244da26d7a2663a2ad4b0321a4692a2c4993684dc8d7af311a5b8955e845a2f1308b46a3a5ec8c48936cf5084dbcc48d370319e52a0628647274ca8c14e4ca8d2b12281a2c14542538f50e681a462e9b919032066918a792654a9d)
(k 6 11 0x13228d9e5584dc8c4cbccab53af48984d9163da8d4eb70589175099f39116679e55e0ca284a699e79958235234d22f2323a2c48d1ee9a45e46794dabe062bc588f24ec4d56c5))))
(br 93
(br 129
(br 107
(k 7 10 0x17b190ca8c825d7b19579b42962e294de3e9e429a919bc53c9e7d8ca74458a69f50d0a2bd57891a0e1c4d3554e88399f5d0a6458de3e86f4ed3415f3b92a9f0d3ca44a188cd65661672750d9e13bac922cf41d0224f5d12e59c2ca1a671d49899a2e1b69f4d13662c744ecdb0d5282aebfa88a333c4dd3cda670b33d91983abc3898a536329d08eafe6642c9b316ba42d193149ba79e64699)
(br 89
(k 6 9 0x2ba790de9d10a4e8713ca943c83c93a710bf4eb154a2fc9f24e5f19c27cbf939b44f95d474de794d8939445f92313a6f3883ed7536790da09e7b4e9275ec641b47b768bf2869ba5f4537a355e99)
(k 7 11 0x6f3ca6c578a513a3c9dc3cabe5629ea196eaf0b75791d9582347e792669f234d9290f24cc760e91099475074d8436b28ea6495a3b075786b4341366b368af274578f30d3150299529270c5a6abc9194a20eaf62a342bd2735aaa53499276a69332341d8a9d03f9d9274c89952c344c89f194d624e998684ca950762c7522bf)))
(br 76
(br 89
(k 7 10 0xa535cff07136d4442d0e2f90714b193d4da8b216286ed8c91a2572742d1912a8d36abc7f8a694da8bfe56536164653d3d62e42c8d316ba7924e2350b14b3b49d5e1c5ae29aafab2ae9963165f2b7f92b4ec62c8dea9d)
(k 7 9 0xa547d070bd7a9fe246ffa8891bd4ff4e8712350b1026312b2357a9c13a7b418a6254814c4cfa18bd2bc314715ea74628c54a9e646d71225297a4f85393eff17ad79f848cfa9f3c923458d713eff09f7fd35070bd6bc8d3acb))
(br 88
(k 6 9 0x3b47d1295793a9513a3c8a38b9db2322e0d736c65da4646d4588b9f483a2cf222e1a5db1918c7f9076b9c53ab322e2947d3686f1f5221bc4f9f4f20ee5b93e7d4e9194ec53d6e93c8d16cb)
(k 7 11 0x418a53b88b3ca524a47976cac91c1c4a90d286ed3142c98a8b2bc7aa767294a9cb98651dd0614a8b2989d19e79a18539db3f2bc8b91728a748b943769e646d7053c3451af67e24e9ddcc5394b2345822e9a86a94f2247273fcf517a458811a4793bb5d3acb))))
(br 72
(br 95
(k 6 10 0x10b28c93079369acab10d534d69905e899369ad461ac1b4d69949836a6536284c518abd4345ec7429ac5998628fcd653e16499b5172309ba69238e8932ac9b4e97a117351364592549d151b07)
(k 7 10 0x45c8d0728483a6c459254d99e20e8b26d7ad70ca13d1a3c92b41ced9499e1e43ca943cc8c5291a48cf267cac252ef9199e6508d474f30745917252ed24a7693991c9c8d04eddb694b94f45ca7bb646839e536c5))
(br 76
(k 7 10 0x4f64e41d1a8ca1610b3d41d191da8d3d8a10e2859e44aa4b192b2a2a4a0b28b1eeba8d95acc4648d6788d11a714e88cacc9b6baf4959461acef5592715f8590b49d1949cac35af566234bd11d95a5e47838a312b498850da652f5466b0d2ac885cae3a8b0bd474a7d650a36a6e46bf)
(k 7 14 0x5f9b49d2f42957e6b9941170725d7a4ac928fabd368bf4ec643e9da26ccf6b84ec1ca55f87d095a2c932d29b36d350d12e52bb58a7902ac5d9e33c2ad8a53d9e4d8e8cf57452c961a3e84db14cf2fdda2fc599174e59e41cbf2cc95a0ecfac94a8d17e6794b0d0cfac85fccc1ee67472de531d1f45f99e3bcb326cbf94bb50a1ec5fc8c314f7072cd3aa1)))))))
(br 78
(br 123
(br 156
(br 94
(k 7 10 0x26cbf0bb3b869a46914d97e45c8ba4597271a623e8965bfc136916289b29ca108ba4536c5918288a74695b4cd426929a9144c4c69899225960de4cb4e3e26e2616e8b29c50a8c2658a53aec27c9723d8a4db4e46f5)
(br 99
(k 6 11 0x3cc2471f699254ac34e9b1f65bfc43d9612b5b9568969bd434d5a558659374d15b8faad6e0fb5f95b352dc45b4c45b147da2e9b9188b9172ae6a9b3154b13)
(k 7 11 0x8953adc3ec48c894894b1f0fbad957139aafc5f88d416564cb142bd4e2bd36444810b140a95962bc9b0a37da472703fcd47dc9d02a55f8af1321fe47131324089979a958b171363ec56c4d6e2ac5d96e912948babc4c94b1362891a44af2aa245f7130fb314ee44d172c858c5c993687dc5c9940a957f03)))
(k 7 13 0x4db1c2b50263b2c26e0693afc22c923c9fe0819f647518a71f9a44f89b378cb26e2e7d9e52218ecb29cbf4caec508cb20663ab4a4b14699965ba84d20c740d5a6f15afb284f231ccb102c54c9ec40d6e6584daed6229cc532d32971e68181ae668fa4a1ae2e7dafcc53c840b1532a5))
(br 129
(br 156
(br 107
(k 7 10 0x9da17191462c4de8ba6c3ccde119519666b4cafc4650f1f48c87987acc234b787a267a4642dcfa4cc3d461445b9367913214a59964de09e6d43cfb195886726a588a29646d4c903190a50c2811069951c5d7ebb)
(br 137
(k 6 8 0x56b1c7dadc4dafc2bd8a2667dadd134d132479f662a94628fb2acc53e93627d0f6985363269a655eb3)
(k 7 11 0x2cc46936769194c98abf18e4bd5a6293f48d7e494ed0bf4887d3ed473f12f31df62aaed5fc8c1bcbfa090b929f64bca311eb12fe2eb34d8519624c8b12658eb31f645c99598996289b132c563afd4b27142136bb246c7568a122e79628c50993b64f231322c98aa55f89b5142174537afc3bd192334525f273594623345126378d7275fa6566af)))
(br 162
(br 76
(k 5 9 0x9388e872bc57a26c723283b5c2326b4f98eb314a6ba26c5093a324ae16af598af8394abf)
(br 140
(k 5 7 0xb3308bf2ccdeaf05fa6caf59b1c5989b35c4d9ae579bc1aebb83917599f4f2b1)
(br 148
(k 6 9 0x20e599f45fc5c83a8e12b075bd042fcb717eed0ab83a54b3578126794dacd8ea107dab4d75d8d73ed7e3145d9dc5ba6c31e9689ab4f617e2829b2ac8e4fabc27d8a5f85d6baee0e91)
(k 7 11 0x5f98a8d037c1d5e157075b98e5f966a115e2fe66136b7176d73145b8e64faccfa4746b9365fc945f9074d98c41d7e8703598b1d5fbccde31cbf769e422c17e8d62c5c5fbed22166c70bf83966af5085792b34e0ea10c508d8bafd4a2fe0e912c913444888bba79f488a3afb17eed0b36388398a6bd3c9f5d84f20e915fc5cf349))))
(br 107
(k 6 9 0x24b5923a929e428d03190519ad7e9924a0de59cf4408da1b646bf4c93521f2314687a6b170be379461f61fd5ca35fc74102a5a084da04bdac923a693321c99afca38ec6512bb)
(br 142
(k 7 10 0xc52fc5697e0773ceb26f3ed8a7907921cfe2dd2228c4092ac52fcb35787da6c4dacc4dc8d8ea12867d837a6d6613622c6f23d544daccfb5f8bf3ec2dd66a506f5f9de7da1c5345ec8df69b63a2441907359f62bc7da1d8e2eca56289998e51abd6618ac720e528bb91a443ed768711e48ca33592359abd7e99)
(k 7 10 0x48d17079919da4f62e2fc91acd32af0bf4c84cc999eaccc5132bf52c642fd354f542166a1ac86f3eced18a59d64f22fc52cf45f925266a559d65120932055948d6618eb352cf5321675916631caca25362fc31d02b352cf63327)))))
(br 135
(br 93
(br 162
(k 7 11 0xa7162cb0ee1dc3c9f5961fe99538c529d2b2b18a102af2954e10651a95961ec20c51b2d02a56bc5c418f58f841cad8a3d4ff132a565b1c3ca724ed178c89da2f197a92742cd3465fe23255232716b86b9ff3f3d47f8b32b1071fead4667e8b8a52bc97bfe566d15e6ba4f5d232314f235c8b95a156572734e0a51a0532b3)
(br 156
(k 7 11 0x771eb1f24e265eac517a4bd4a2f5ea2cf2b7fa9c147174ed4a0f282b1cbd7a841912bd1461f646c77fb2c45d2b3b5355285196297c5c9910595abe4e11a69d9c569050df2f44a335b07b1a48d82a5e58cadfe0fc7b0a751ced052f4ae97a997aacc1dc2da244ee32831128d31502464528f64c877589544cd1744a35661fe91bd4414ee9106f3bac421d1a5ba257ad7)
(k 7 10 0x13520e8f98a659ae7913565917465355991f32c8ba4a9aace4e32c539254ccd24cd4ab37f91f41c45cd6cb23ea70d218cd34aa32b37a9194d49aa0a8caf499a46a08818cc5dae891233b566232b352852b2c4954ab393863b2c4952f48e7a4be320d72f95acdfe4643691940c5c82af5ae99)))
(br 105
(br 156
(k 7 10 0x14e77abc2b596ff3d432c6295a8b6397b130af20a916394241513659ec7a9fe3fd131ea89aad8e32c32c9aaae26c75b826626cb5ea24206562673b2ae6a3b489c6448d19409199a9f42c5da929322b666697f889cec89aad052f46396e53a844097a997a8a30f65ea655eb3)
(k 7 10 0x32c2b5967b18a2bddf070d24c8659f4f23d4ff2bd0a255132c499276958ff2be4a8b93279398af05b997693eac42c4fa791fe40a664eb305eb2c4c9251a5128cacdfe2ba39acc794641ce4a2ceba897a8c72f4cb3bc77997231124c935348897a89957ace4f51))
(br 101
(k 6 12 0x48c558a32ce2e2cca34ca949189a89a98cc5266b7aeacd233e862ce54b1323218cb72ccbd2668b448b725e89a4672f512659946166790c65bce4fa2245bce489c6516167455748c8b331ce532ff)
(k 7 11 0x28ddaf58f8f5478564f28c91228e72f577c2c18d5a2dca555c4c8b95122e95ce5324ac95ce43da572757892ab2792a3192243c94682ce4314f22c63249d121d4ab16f059ccadea56c22499929258c84cd0e730b1322145d2668a20a55314b7ae92f1ecafa0ab79ccadfe22c459749914b2acc614a3eccd6e62ce626b3))))
(br 89
(k 7 11 0x8b1ea57ccc8b916c70773495ea320a3485ea0a6f4d91917a829bc88a0a8b7aa241ad0528d5e99056b2cfa2accb4589f2b2a493b8cbfc7f8be37a6d6227c7313e57a043b95a50d538c8cba4bfd334501f6b6ff18eaf858ef2be2e1f5174cc8b8ff2be6663a660a55cc74cc9995ea10de5798e99899451a437aae9b16e2dcb6639f56217a82c943ba649991637932f526c82a2e27c6f4c9f44ed0b4cabd4739)
(br 145
(k 6 9 0x1435695ec72f46297a2b58e9b0c55e95d63a2f13089ab4b16388b122995e89f8bb2c5198e6289b3155e25450a8d7a1363eb2d62ef)
(br 159
(k 6 11 0x122c78fab42ed22c5048c5d8a08f98a6f82a44a35e88b45d8e9b15e4d83dd0c3d9371f569422857a2571d52c951330562bbc2ad8e2847d9e876c2cbd12244aed0e2b48951826cfa7946562cb)
(k 7 10 0x256b72ec4f47ac1596bd16e2dd4211f0b47d962731f26b1356b1c88a0a464ab6397aef0c5959335e933132c515a5eb2dde14269264479de659367910e4dd449e96282ce58e18e8ba6c1f5365098a2f51f2b0a16397a8bb2c2f54258bbed297)))))))
(br 72
(br 156
(br 123
(br 94
(k 7 11 0x23e89b4c12346c7d7628cab8992725c7fa4e8f1fe7ac7ca6a4667c4da6ad0af7989f15a8f2461ee3ef544da61274f9dd76c52464351724a91bfda61ac86c9e06534cf8991722e819235d89748ccf69c9c4d446c5e464ad1767c4d8a0a3919a71f44dea9b18e81816536af799562267b0c235c8c28626cf51afc9f9358b897869fe4adea112ab33e26cb)
(br 134
(br 98
(k 6 8 0x8b8183bcbd035da949791765857cac5dc5de62231769cc41cc4cc0d761ec8ba5da72722e2bcf63cc45b1d4b13)
(k 7 11 0x8b29cfb14a5b84d96f1311f7f91789b4d5ac7097cc536528933ec1dc4d9b64f0322e3fd163bb4d5abb04dcc458d47277d89b7981fe9b352dd27899131463ec9952c9e06bf14229a9da2ed331d5a1a63fd8ead3d8569dd2e2ac4daec28d36b10ab45c994dab4da2ec4bc835da3441add4acb))
(br 86
(k 7 10 0x14acb246bb226d31963149899e9b49c26d9f455d945136cf69a0428a811b55e4d45f8c55d9dc2eccfa2a042eccf629b64e314b714b3506d62d344d50236b3e270315626b137d91365889b2cbb628bb2869988b89b2c4d54d89bed6e45d2b3ed2309967c4d034d88fbd4534998fbfc91935a694f1371767c4da6c7)
(k 7 11 0x63a6c8bb1488d2431d4248c5b95e7b25ccf62cd4538f526c48d055d9a72b62895aed7e10679a941065952b2c5792f079a0663455db1440afe2e09f295764dd5ec51f69bafe068d14e6588fa2681a2e595f889c0c1a7139aa7d8a32c8f8af8ba26c508babc5395e58c4d8b353e865851c7d1345d035fa3448e2e3ed2344d8e81891a6b1740d629b176246798d2bb8b9138188fa2e89a9479936af63b14db4d))))
(br 105
(br 129
(k 4 5 0xcf3148709b1decf62ac4629124ac47ab59f13)
(br 135
(k 7 13 0x135898c72c46298f13a685d99ea70c78985f0c755a2562cb0b167b16ba7d11362a3462bb4658cf32d027793520422e4eb1257050cf9a8f5534ab156cfaec4d8ead0c5828c529ccb58889ab4f618e5dab5130d0cf518772b42b4be44b2d6211267cac7abbc67b160a2b45098a56c8c569ec22c30aad5a65a2495b3e26bd)
(k 7 12 0x2f41deaf8697ac517acb16e2b685b3cab568f526c4350b47cd6ad5e8206eaad06bbaaf596a317a4ac33e2f431370d18f1f21aef568ef26c358bd4da5c45cad2f536cf628ad1f476c8c4f89f5595a5e91f23e9f3bc8fdd5da8965ac428695af4478c72ed370d5692b56d8a2f4ad315df051962bd8a2bc918ab44b1d5a31ccb22ec58690548caa87d11e8b50a0b5b5e82fab49f06b26c8f56b1cadaf59f13)))
(br 129
(br 87
(k 7 11 0x28431e964ac9b978b7294cf89ab495a6e26c479173b5374b3c86b079958ca830ce3b52e9b5891714d9da2ea533e26c51766283d8a69e516c52f4bb2983591345b14bb3284b92536ac536d717685895a4c979e6bb42e1a2048b2b485af44da166d9185da040a6bb4690d23c28d326b858bb629b54abf)
(k 7 9 0x869f7273148598a8688d3ec3686d56b1456499368fb2654b0d93afc1e44ccfccf518679f46510d2890d1b4cb3f09b3694d19f5d3e84fe4e6d869e5621174954a8d14b0d27e42cf245d4a265466d5fb5c3be5e2f50d21a6d5f858b147d8ef97ab486afcf216eab26c5f8ab5694a679e626c7))
(br 93
(k 7 13 0xf521620abd4356eff17aaf262869ea0f343939dc234a34fd7a49d8f1f0774bc4bc1656c520a286af8b8ff2be1aa718e8689391a56c5cc72f50d0ff3d51a85cfd4621aff24e8b5887d24f1710b314da49cff56b1c939ff0d3cb2c0a352a34a79f432a9eed4083ba8e1a2acaf2c57ad7)
(k 6 8 0x5b97a26a5baad5a62c4c4158a56856a8e3e2b51e2aca3146af77c2c2b4f249cf53bc5697b0b5194d43445c9c85bfd621e48b266b70f2295165eb1626cb)))))
(br 129
(br 148
(k 7 12 0x5796ea10368bab15db5c769626989f5d86d2268d08b35b3c4450b929118b9da9b1171bc3ca2cda14555116793e88babb13469db0757b147d9ae7798a0da18a9aa2c45bbd1aaf8399ebf05897e479f8953c8fb2fd074585d157136394b2c467c4da633cc51ac11649afe0e6791d5e4acbf44c1b57663bec7db3deead)
(br 76
(k 5 7 0xd72fcad1ee4bd133dd8e1eebb628a5216ad3157f1d)
(br 164
(k 7 12 0x20e3ed9f1305fb151a2bc6283c9426b63976a541c89a96cf56c5c2dcbb314fa14abf3151a1174f20e67cbc6397655ccc578cf7b8c724ecf286bb3cc5d5b1115a5d98a2fc528af67b15160f2509ac89b3c83aec89b14528c5408cf15ea534afe2e19ec70a562aedf71d)
(br 172
(k 6 9 0x3ed8ea111a3ec67a863abf1ee5d9a611a67c94ed3dd5ec518e1f6cf2dd422edae44d114946786b24e7796efb52c757e09d9e6af83c9411b4d3b55e67c4c2dcaf318af798af67c758a79)
(k 7 12 0xda3eac576d710b09b1270736d355ec5057b14da15ec546afc62bb4314cf0de52aecda294b74a8af40ab433cbb6b97e0f63597667abc3f8d65d8bf1ac8f67c9d5b110b75083d9564d9f63ecfe26cd3154d6c7256838cf1032f7daed5a284950d649d76ad5f85915e2ed4a5ba544ecf356a058b1d)))))
(br 123
(br 99
(k 6 11 0xaf44c9a85da6c2ecf2c536d34678a56597e29479aed8b1d1e63162632c559371323a2ac8b89bcc3d847c4d9ed3a590f47d17136475252d31754ccf41cacfb3cd76ad)
(k 7 12 0x14ed318a5fc4c5dbec67a4e315e6162cf25da629c56a5450ca55398a4ac7c58d2a69c75772b0f36289b3cc3ee4ea35f89b49cbf0cf93ab59644c56b2c5395ac5698c514a2629fd258a8d08d52a6b4d2c6799a662c7432de61bda6136f334d2a18a7daa626e86830cf4da8c3c93646bcc9f99ed340ab57717))
(br 135
(k 7 11 0xcb0c5678c533d2b2b45c4a50758996ef1296584d4d3589f4a73146285bca4459e55a959588b34caf252699dcc529c4cc4fd0cf269b2c4a93294b5e2ebb07d5081f4ed58b4cbb6292922cab11f4a5470b0519ad9ed308395aed5a0c53c8714c9b43c836ac5327d06b24ebb0c655a2f693c913949134cab596c7)
(k 7 12 0x3145d88bac58a9b18aef1460777695b5958b2c468cb3e95a0fab12b62e3148d22ead3b65232c63ab5333105a5291a4d658b1d5a31c9f254b162856b1d1765856b14b177a5c4d87d5083e9db130fab16284a86b17e271707d58bbc3d8d21f440bb4f24cb1d5acf)))))
(br 105
(br 94
(k 6 9 0x7faccc50d66789b113919fe7d6598a21f3d3144ee4e879fe7d59a645593e13e47ccd6613e9921e1a666b37f9130559f4b7053dd3689)
(br 88
(k 6 10 0x4344ad3e81891b2d8e31d0321f2b598cf14687ace6a2ce1a7d077a6a7d112ed43596099ae9f43ec34ed59bfc434ed6294eaf)
(k 7 13 0x1565d94e07d4faed9633c816293d1059395e43e267f87f9473b24e37913919ff0f3e9db5d11345e0a76a0566990af2dc5189b899eab3468c713629d17579fe29c29e1f5d7aace7a22651accb70cf8990e48d5e226cf559135bb1c08fbd52744d9eab6389f31d6e2668791933d8e8728c5198e4652b879192ad5b536671359cd4fa24eb316e5998b133fc95a2e53abe1aa1)))
(br 123
(br 99
(k 7 11 0x3e9fe579eaa10b165889b2c52aad427f0a57d83ea8489a9596b721a5e9170819568922691b3eba7d055cc5f70d5084c69a48ebb1f12398c5c9eabb132f424ca5899137fc35329b08b32c9b1b455898a8536cf899eac5)
(k 7 11 0x21acb142b711722d360ff86a6d3211749df7031330d52afc628136f340afc559e6c58b8bf156c512b5f98af3868a1294c581abc9aa1a29c9b0814dc5d030bf29dfe9390328d370d4c96262aec19617f2322e86b3d3699518f344c4dc8c16646bf3155ebd))
(br 129
(br 87
(k 7 11 0xa335c2367a768a586876a34b242cef26d193eacc35e461654a141acc34a697a7688d4667a5959afc1b50d2f50617b0b2ecfa2957e24c459da9733d8ab11ae89a9e1670b4bd2399a2e14a4aeb30b48d174088728c52afd1a2ccc7162b718e67cd4fa0cf2ce4e95d6489a4e446567d50463d3e1aa1)
(k 7 11 0xfaa1264bd10d5990d5fa94295426289b315661f4a533cbf0a55b936b3314f31301e53e4357eb34c840cf50d29a469da86cec76a1a3b50d9dafd4a5353d434bd15986a162962e1b4bd8c836afd3d91a64434bd4490f3e8ca4f4bd918328f2a38b86d12ebd8cac5aebb))
(br 93
(k 7 12 0x13d1ae59a9b35434829965988b6baf4434bd2bd4e17a86bfd9610549a4622cda76bd44348d466b6b38469ac46a1c869e656ff13d59e2e868869e41364f054648d95abd661031743459af5ae991199da4e4ad0b465fe1f53d4343e87d5ea1a59bfd9627eb30af4caf5aeb1)
(k 7 12 0x15f0b1de33e26ab11355b1445e164f50d9381f666a17a876c2c1f4ed16e8b589335090b4ccadfe284990a59998a4c9e42956e62a2e264acaec2c35a561f616a157acc2cd6e6289921a3eac451af5fe7a84c8b18bc2cb74354acb)))))))))))
(br 88
(br 140
(br 126
(br 122
(br 93
(br 144
(k 6 7 0x8b45c3cd4a254f36789f22ca3a5646bf12399acc42891d1ccf459518b833d169d13e59a147596667a5666cb)
(k 7 11 0x2ca66cb08b2c845b3ca55f852a2d971714a29596c70fa26430a0c0c2834eb2cb2b31163ce827d87dda43fd66215f751087a3e7fdcd666195835acc59a5ca51164e95e4bc8e2e951237d9238b89b19e9d6585559af4294bf106b3a88852945288367a548d8aba2d1b91848eae93a559e2554abf08342896a0d3220cfa2ae8b4b47da2f514aaccc30d))
(br 75
(k 6 7 0x20e56b304af068363bec67966638832dcb34f8812cc24d06c72de56eb0a757853c34ef679173ed8ef3)
(k 7 12 0x32ca31e64add6af16665822d1795acceb3ed061174779b1c267174f8cb598eb3ecbd1d6878ef79b3c8ba66277173ec52ccd3e4ce1ecb5191b3ac8697a8b9def35788bbcc3ce2eeb146254e679906fb63dbc09f99c859619eef25299a1ecb518eb14745bcc7594779d047599679c5c51d3e51de6fb6382f4cf4d8bd77bcd5f27)))
(br 117
(br 101
(br 93
(k 5 8 0xaa31d264d83699c554f89f4e9c41b65626c9f2962e892567d87fc844393f2b768cf27e2e95)
(br 99
(k 6 9 0x48c62912a52828ba847691e095a795d1620a6f504378f2ed49cac416563b642276de53e2a10aa19ca0cafa9e14a8f8bbcc938b1beced8f8fb10669bb50e1b4aa1275f1264a9b54a9f)
(k 7 10 0x24e9f05064e8b79915154a54fc8423de64fc5c13eed8a845ccced93cac1031706d45d12b30b30d9c8a522e894fa8c86a428ba56256a722d17798a71471726662a2c51875538224df1752ace724342a94b1708ba2667391334ee3e20a98d3e5686c553ed3)))
(br 98
(br 121
(k 6 7 0x8553c342147f53c5c95841d3e068b91b4ad1753abc67a56a7a2e4dc9bd3d17479171062fd3d66c7)
(k 7 12 0x34c8b45c4bacc4296f1a69730b1c59a0623c19e8b69a6c69ace6e22c8bacd4e0fa29cd21373cb3d4a29430b4caf40c5c4555f0304b94b1f69acc24cfa45e8a48e62c741ce4478d34d840d5e9b2ce6e2cc458cec734caf4a814b1f4bb4c186621da8f24cd224cfac708b25abd0621421496af12a408da30a5d4f2b))
(k 7 10 0x2549f15147c35db4954f85d214592548141b1c67a9c539f6504a70974a94efb95899a54a74f91f1fe8fa2e8329ef313f1599da3e8f41bed8e1844b93f1712b21097a74be4f44ecbc6109f12f2f36d44e247c9f4bc9d4abec3690a1854a262ac9b51219d2a3ec3576b3)))
(br 87
(br 119
(k 6 11 0xa108324e8276aac0c6791b536638ab4ad7e2ac9b4c8952d695afd1703106a7932264ed4a8955eb4ca09324589910a8b4a89512ea75e8a714a7d10a91a3699cc57ef3)
(k 7 11 0x26e8b0854aa06ab12ad308b8188b79a3c55915236d30fa45517039b8819bca2a623cd4a8b0da7d95a0c48d2b2567d3b51769895a2d177993756c369a68a9f44093b69c5e069b22e43c4bcad2a4ed1b11520cdb2b45de6a709922e822f6662ac8b1175b116831333e9324548d9b5172b8184c9c47d2461b6061f64286a2c86a6629656819292651791a557631c4ad1791a5491af49097a63cc5e6bf))
(br 127
(br 93
(k 7 10 0xd310e7d2b69b861a7a2c1b6b2988fa9941c1c49512a63a0c8da4c5465eb39584aa4286a664656c1ae6e0d69991d3c4de2a91d0606bf18e59887868a553cbd2cc4ac8459cac52c35162461b4959884e92b3b59c8459caddacb)
(k 7 12 0x2068329c818758dbbc2254729f154594e3bca176b2c2565187d41bbcbf81820e8276cec8f9db2b5988a9673b48c9d91543895a1d3b52d04339060732ca2cb328c839d852a632b166519073b43bb596c708fcecfa45a0e059bb67683136bd77841a7c8789f9dacc40e8e4dd3e9b62923086c56768b23606921cb39fa424e5de839dbb596d3))
(br 82
(br 157
(k 7 12 0x5b9f68308b36912cb1de27c77bcca37d90f0ce8b916629f72b0f2458cf7dbcd6643c4f8b387d0517115478a34fbec23e732ce56ed65b1c3690f47ca733d0623f2b0b29f20640d1676867ce62e9b087879064f9154e50333acc45497368879e695a2cc2a762829de6cf7783091739dbc8798e43d1614f2b4fc542062e90a1a1a4731e58b3965b4c418da1c495309171860e0cf59a1a8b3b48f99e4fc5d96bb)
(br 147
(k 6 10 0x3bccb0a0a2f2b5989f7d848d3f413ec4993eed13f176584adde8b28ecb06b65c5c2ccbe4a99651ddefb79b1c1e65f7d843cad034850d0ed33a36955f92b1da4a917214344f8ee45c5d96bb)
(k 7 10 0x2cc44b2c1db2b5988b79895bcc9589387d0414449a1e56ed6581b5969f2564f636f37db1c958459858a4e596185de21ec532d0e27cc7272b33bd9e0c2a714f2b31c9994eef12b4cd1653b2de6d306d1861a17c67a5e8b7d8710ceb30dac711b3ec843e859368c30d11b24679a669599cc2955f91f46c4490e1852b2b0da08babbecc30d0959992376c8596bb)))
(k 7 9 0x236ef236cb25625dde3cc979084cbbc79b167218b1518a9736b4c7d88b3b59648d1b2468d9f70d123458cf2b5f865cacaabb079b3dde434ef33c67c5ced6584abec8ba061c5662ccaca553a22c8697c71254dabf1da102cf8bb2d7727))))))
(br 138
(br 117
(br 134
(br 48
(k 6 9 0x15ea7106fb0835688308f3fd16ad29ef359b1c43cf35988b9b8972644c9f6694c50634cb309894aacd3de68b53b144f8ff27d462b443cc4691426295aa54593b3cc9ca469dbb49dbed8ecb)
(br 60
(k 6 10 0x2cccb16615ab31e64188352b15160b74fb5c5692b5daccfb4f0cb458599968b528d72ccfb411ae27d96ed16e246831c59e32d4632ca7cac59c9d76fb)
(k 7 14 0x32ca7196314cb458a757c8420c98cdd663b5ae539960a745cad1b7dce44584d852b3d068b628d3137379a74105bc3c6f17e9e8b0ff9898e990bba9946ed598af3b5ae05952a2c2d8d298a647f8994fbb5962563ce9ed320e62997530c545b3c2b4d23ea8d4e22c0a732d3e6b95b3bac8832b4d2146639173b98d443fd4f968cb4588329e568dce5f66d)))
(k 7 12 0x32accd731402f9e5f6bb34d6631d8a176b314f57c0dae7d04adf6b31022dd3e2dd4f59b5cfa9d0fb5b87d2d65ba0f331263ed6f2b598b73fd8e35cfb81ab441c18e6a5dbec838997fb2d3e2a64dd0e2b676ff292276d743d3a525770713e56a562be5f4ad76fb5992b09d41ab44f976568bb0c641a7cad7db2d8eed))
(br 99
(br 127
(k 7 11 0x9d90dada26b31665dafcef04c5333b8695a4eb2c698d31464cace7644d162fd761173b65d3d251a61df0b1a73b5990b5f93f27f0b1472b61691a6451842a649d418369c452932655d95b3b65bb428cda22d1b308cb10aa19c87d4e8a12368328c4fd392c851a1d4acb4f8b320ca322c51906459842cc8328cfa28cd29d568b321acb0a528d9655d666d0832ca7576fb)
(k 7 11 0x9d13a314ad458ad275f68113a93049c6c8b5f879a569ca2dde51d1b55c6982cbbd3b399985998ad3a7840a2c9d7d9f4116f3a7832c56a2cdb3b23645985f610e2fc2fd0e1651ecb9dc2c43923938b32b676fb76a944e861869053cd8a14789a570542c41a57030c224d3224c2e926ab3ebcd7eaf))
(br 105
(k 7 11 0x13389acc0db134d83eab44c8fa9b5ebbc4c53615ab33bc4ed32bd7fb2c0cb1368b5ecc4da136499e4a69b4fac514a98843ca3599973b7f86d08788336a9516c50da308610ea6d28d0f7faccefa782766d79a94af53c3421dfe09fa1d4ab309b15a8b21e1a1dc37a645da1d66236874fbfd963fddeed)
(br 93
(br 107
(k 7 13 0x2f4f27d4149ba6610f3c99e51a0c51cdd3310f369474f3ea4b030f210c67c6c7914691ab33f368869e49d24a07db6ab33f53d06389b60615a972757afb0a33b8498a343d4a3e9dcf21062c843a76a51f4f2773693309b25ca39dbfcaba1e26c973693b4ec2d66ed)
(br 101
(k 6 11 0x15a869db31085ced660da3cbb4fb86a9402cd4e626d2b4a5868ed10a294f30d4f8fb5e8bd08e9927c328da15a473c8ed2aa1d66ff)
(k 7 10 0x3fcdb0d40c93821d066d2f5fefb15728df63b4fb988388ed3ec8b368fb3cc354a3b49928c4c9b4879467941c1259fc1c43a0e1fd5cda49546fb7facc40d5e40cfb7f8ff20e7fa7c42d07989feb37687d1f621d3b76a9417c833ea1440cfb7f8ff0b2ed1fefb2f8ed419b61abf)))
(k 5 8 0x216836789b5eb5c479ae509211fd331b4fa4843cd4f3e9b61abf2428788336841c84fa99a4ac5)))))
(br 78
(br 117
(br 122
(br 144
(k 5 9 0x32cd70cb35e6676dbc6bc9c82aec4ce2676d048f865c166644ddb2b)
(k 7 12 0x1ae4cd969f1336584f9f44a984a49066f5dacc4a6268f89f2b41bd6665aecf34ae6644e82c70ad899e6419113cd662264ba0c4aa3c56a6cd76785bd1e49d3f331aecf6589aacc955dc5c2ed66176fb638bb8b889a76ed3ec76c5e572d065bed3e0fb5db2d8e5984d9ae35cfb65c5c5690665b1c2f90649d96b3408bb1f693a1e5dacc6796627d0f65977172664462e768cf16ebb7dcad2b51))
(k 7 11 0x1032ec40d5a878769c4950e24aa7d76b304f95a95a5d032ec5dbb6a2fb0a7a045056e9f0fa37acc40c5e8a12d48616b376b5c8b9fe7d893a66a4b1d212672b19e49e2317828bb4b45d89596c1c958a52565a27cbb90bfddacb))
(br 105
(k 6 11 0x67c0cff2cc033e4e9b8b91602ba6e4ecf3ed160a76bbc82a26167052aa91966ed7f83fd2790bb54acb)
(br 99
(k 7 12 0x28cfb1f43b6465fabc7d97e65a942ce0a3bcbf14acb0a51f642b376bfc47cef20cfb4b85d9e6972262ed06cf1e63ce829292b8b81a48e9528295a04cb9992713334a56a2176ed96ace1e26676b2c9708b79976cf28e5593b7984ce4b27958614cced6589991ccb5dace42f5)
(k 6 10 0xacc9566d70cf4a9ae22c45b3d9620c165072b0999292b4306f41a8c92bcc4c9164f8eecb59bd40b6bf5d8d73fd2133c2cccf5f91725c28cfab3176cf6bd160b03))))
(br 144
(br 105
(k 7 10 0xc52cc65af4658d252826e3e859deb33ec3418ea5628eb21620c8b176877fa9596ed1de4c58a49ceb6584d93ec532d7a0954590b3eacc206a545b14cb25679a9e1a2567fb143fd97270870d25289927eaba5662ff65aedda6d)
(br 99
(k 7 10 0x348bf1de2ddd6b33e94b0d1d62957e13eeb0bb85887315fea565bb4679e6295963cdd63b64e2f4c50c586acd2e4344354acb2cd76f517a16691bfceb19677a941dea5818c575d3e1a4cd1712b3cceba0c35ea15e75c2c32e3675a1ef51de246bb5f8ef59854dd626566529cc52966f565bfdda85)
(br 117
(k 7 11 0x1ae6598a6d176f51064d97619e5dd05ae1ea8b6285054f3eaed661769922d960991f576b313129516c50bb4c916cb18a1f5463152ea73685db5c4dd76b32b27ab14a0b2c658af3d58aa742c342cdea6b8b335c6b836a9e72af6289f0ca6bbd59627e9b9eab3166d710a27c9510ab37fb2d76ed)
(k 6 11 0x33c6b8cf14a8518a6da7c3412a988faff10a3ca961a12a2bcff3e94f52c357e2959614a42d66ed0fa06da79f61b036b8b310a19e99868cf5eb2deabb))))
(br 150
(br 60
(br 117
(k 7 10 0xb335c83b2c2ecc7658972ed6631cbb33d5afb19632d1635cbb7d863ab4d23145d88b79c5c3fd174ee7a32c8367bed4b0d0c713e194fb63a95961f6c762bb4434b393850e1acf21e4d55ab34b8f33ec86a2e7d9db276387da1acb1f665b1ca48658693556acd76f5)
(k 6 9 0x166295966b8cb1970d11786acdea14a7facc52afc264a586b5e06bb15e4fcb37f867a1afb17e65bb54a176a518a9717620d1362889ccd2545d6622ea565c3deac7))
(br 117
(k 7 11 0x5d8bb7daccd71ae22e2ed8efb0932658eff6588926a655985dacc95976cb4a835e167fcc58aed13e3b5663b58e27cc70c2b39a83156661408c72ed2af50a722e45a8cfb7a85bb5c20ca744acccb31672132b3117579663fcf51e75953b149e9ea52894a76fbacb2cc30d)
(k 7 12 0x2fc51d0622e0e267594bb1420c2a6edab9e6957a8bd6b8d72949a92a59a1af5658ff14a7fafc36a1ad781aec14ab3819fe3fc86a95f6196ff768ed0ff6597efb09599a2e0b74aacddb0f7ab1c4354a2ec993b5fe21aa5043932b376bfd9614e76abc27cb376bfd8ad3)))
(k 7 13 0x35c36afcc51963fc3ea1abf16e2da6d0fa52c344baf506d781aec3e85dafc86acccb3ec65966ed7f8418bec51e6bf578b3236bf0fb3ce1acb52b1c21e837f87facdde21a76bfc86a95963b58ad31ae08bb5d033d8289aacc59b5c9a8caff0a73e98a2ccc5408a75b66afb768a70ed29d6ed70be47d0617c19e62528fa835d8a75b88369acc47d42cb057c2d4e8b841d344194f3d76b161aeb))))))
(br 136
(br 148
(br 117
(br 122
(k 6 9 0x31cf21c4b729e1b21050add6699a2e256a20fa8b916cb2672b90a742ec45b2e5613e22d2295b2cf229c2972b8b895a54a3a56837db1d42fd)
(br 134
(k 6 10 0x3cadc3c976b30b73f69e4ac9165a2c32e5a0f248b2dfb1710a488a17ea9c5b8b729ccb488a7136349e4225073f93653d075ba465a29c911e427c8363a56a17ebec27d4e49d9625c9b0e23ea7daeb5)
(k 7 9 0x9d12a3eaec2d53e3f52a18c4ea6cfd1313a89d4fadd6622a31cb795a746392b4abf542fb1fa3f5225a8b51f698bf51248463ad49592b639669d3f54220e7da7451c9eaec917da56fd4ab2c16b3d4f89e9e5662452ad7)))
(br 122
(k 6 8 0x25d1712a9d0bb4ad67210c756a4225c44ccb8ba42cf4ebdc5d84baee2e255f612a979584499ecb2ccf2041b1df747039906fb0beb363cad42fd)
(br 107
(k 6 9 0x4892e6792b11592a6cda25a6d20a96a441f64a8683fa6c972455a795d92514244cf45192d4fcaf4dc356b03)
(k 7 10 0x16af71073ed7669c54699767d8659f70d5abf47b9765a8cb1ee2edfb4f1fb1720633d96b5868c721a56a2ed377c9c7ea065f84958b0383845c2cfd24b031170daa762b4ddeaf20a245f612d6296b072cc578bf1f6ad31522cf81826d7f230b5328cb18ead48b3dee11283b2c9689181b1496a06b30a14e881a455a436723150d90bbda713))))
(br 156
(br 134
(br 117
(k 7 11 0x1fac72dc488a39fccf2de26ad0a344d6ea711741502112850893fa164d9e48586344ad59e07d24489a4e8f055bb5c225fa16e652845d90557d6e69a250a3eca51f4f2b308b2c81e9f4a17e8459a56a18e34994ad15a328650fead438ed8b9652228422cfa295425316a7da2e7699447cfa4ad165aa2e76a6c48ab4f2cb)
(br 105
(k 6 9 0x77abc829de9125629e16fd1deb51da598912d59612e4151291112b577c9c3bd225a88510a5abbd1245d4a2156614e852d59f1316a2b6a56588950566ff)
(k 7 14 0x294cf93b2c7d88591733d372765a8c5986796596bb0bf85abc2d5ae0ff7797e28daeb51aebb448ff35d2e0795dafd4a07943a0abb59820d765ab5d9f030ff4c48ba94cf6584d94a48afc19e794d88b99e6d1e54a3fd3148b2d7610344cda25d229b21652afd5ef707f33e168d8fb32dee2fc5fc2d5e2fcb3055a4636ef26252b2e4e3bcfb26252b2c81a56459f6b37f87da2ef707f8ba94b31667db3e26c7)))
(br 98
(k 6 8 0x45e5a33e07130ab20a50a2ced81bbc658fb5295e0f73ee5a852067d87ba0a8b56a4626c715a769fa1319eabdde19ead1ee81a1626d3)
(br 86
(k 6 11 0x16663bfc294eb63bdc699d6116c7048a6cd365c5dee31e071311782a061053cacca4c0d76d7262819137b84896e45596ff14a4c523136386d04d4fe8363a445b8b27975bec455fe525223fda6ef)
(br 80
(k 6 9 0xeb1deaf1ded30d7818eb7d9deb52063fceb658eb0cf5789b5ac0dae31c2cd6eeb7dcf422aaf3fdde7d8f72cc7ba0669b3e269d13e28c9d598b5638c7079598c7b18b231e62eb7d857cc5defd)
(k 7 10 0x176bf1fa244d32d62ecb1fa5d9a6b319e3ee0a5796a14e4db3cb569bbc7d8d32d5de0fd59bedd631cd30bf81ad6262141e606bb20611b51c0ddeb56b834c7eb1d6acb09b7b85bacdd61ef0b2dd8e2ccc77ebec2cd762be5ba0a9f10ab375b5c639a63b4409a6fd5abbe6289)))))
(br 68
(br 90
(k 7 11 0x75a9c9b244bb1273fd134598e21a9181881c3576bf0eb1fb2795a1e4c57644ceb3fc752447eaed8ecb1fe40d363f426da667959033b469bf451e0669c352287bbc658fb5197614653d461a0a39eb2dde1de26cf496c3606d7)
(br 126
(k 7 12 0x34cbb04bbbda65da6c8292b7da1a77a44869df2710b40cbb34c699768786865a8c82b4ddeff2565d8b3122cf142c725abb7d8a11e44f89f639225dbed96eb14e598c72ec92488759f6c7022eb642caea2bb246824c498a56831769510735b4815535b4b1d4221eb332c5992b658eb0e68b256fb41b1cf2f5)
(br 138
(k 7 12 0x3bc7f9d6fb0fb63b147fc9441cd72cccb75836acc3e95a1967da6cd736c5d760ff36a2f0710536bbda61b41b55afb3bd8f311363edd62edae31c63ab43acd359a06779e43fe4a3bc7db1e626d43903262758ef6bd741f6c73be626d55d6434cc73acca3acd7828ef0cb3bda640cb35dbfc59b5c13e59cf4ad3b5960fab36bbacf21d65d9f4778ef63ab52349)
(k 7 11 0xfb0d367c34ff0fb16e5dc3566eb0956790d5db5c3fcd75d9d63fc6595b1315a7f9d6fb638bb3acd717633dd61675f63a961a790fb2eccb2ddd63dc65bacd34f889bdc2edf62edae4c596eb20ed38b87dafcd731606226cb085cc5963fc5bc4c3f96eeb5691362bed8e44c6bc0c89bdc315fed314e6bbac759ee1f6c72ecd34385fa2ca7216fb55d661a91))))
(br 60
(br 164
(br 138
(k 6 9 0x5dafc5dacc22ecb2cd767d08b90e59aecaf3eb5c34ceb3e8cb7682cdf6eba382ddf6eb9587d095abcb33e9daeb6ba841a70720aef7f85992b769334ad1707758b308792c0c8191f59badaead)
(br 144
(k 7 11 0x2fc3fca541da641d76cb044e564f9f5a63fd76b335c9e9da4f4eda38c70ed89b4c9e9daeb95876badaea11a6639663ac91658c7196eba3883bfceb2ccbf5d8cf14a3eaecb51daeb6bc345f99635c2469643457d3eed93b2dd602869f76c9dd6cb2cd8e0fe388facb35cb308bbb4b375a6d76f5)
(k 6 9 0x1f4698779eb1b3dd8e24ad781ab44ad4240c81bfc77c9c4f9da40ced83bad5a18ef7093b2d3e176cb638bb0fb2759badea9d05097f038990d10d7bb2c2461aef93886b2dd640daeb5)))
(br 172
(br 103
(k 6 7 0x40c638d377ab4ae8c73bdfa1bc75996fd90bd4256f54588b1d6fb9687d8fa9f7e86997e9f2ec81b5d6b0d)
(br 85
(k 6 9 0x639dead20e59863b2cb335cda35c972cc5d9a70790c942cceb90bd4659ae4b8f534d66838599af2116656cb5d70d)
(k 7 12 0x3ac6bc0c57836c0daf2518e4add6ad1fa1f4fd3b642f512e838d359865cacad7585abadaf0d256638fb35e060bb818b3638ef69cac77c3cd7928eb20ebb10f779f63edd6c7568ef31cfd18e758a19d6ed5dc85ea0b3639a72b35c2c8d73e8b332cd738aec35d761669fc2d8e15acb7b9d72d13665a565d9ae2fc36b2cd79f9d6b519659bf61a87)))
(k 7 10 0xff40cf720640d174b5ef1311569bbc26aeb968ff26aeb8abec5798e32d136987d8fabf1057fb2d7624eef1fecb8787bc4c8a9eeff56826cfa0da9b5ac0c5984feba7d0daad81aedaf251ee19ead638f731c7b8cb2cdd63ed8f354e8a0b3c43c9fa1c9d374ac27df643e2e156c795cd5fa0b3759761a4599bd8e9d0cba3a56fd09b5d98e75bb642f5)))
(br 164
(br 90
(k 5 8 0x8190377a6c3ea2c3e9033ad432b2443e87d65aec06d4d9f44da8606d7)
(br 72
(k 7 11 0x75a7429ccb0d1d645c639ded30cb2ee2ef720b03a28ef20e6b9df058aab4779ea24eef699177b883ab60640e0a3ac6596ef5026ccb67bdc8b8cf45996eb7aa749fa4634e0e2ecd7087a0b2ca775c364235c75b2cef3147b8d78198e77ab62a59)
(br 78
(k 7 11 0x75865badef692847ba0675c14bb2d2828eb50c543ae0e779073bceb8294720675cad422cc67bdc5b845a56cb20ab73992b93bac939365b8b782aedeb2112b32cb37592b638bf31c75acd76076a2eb37598f69568ff13695176f522e99a2aa8ab60a48475bec1fe8b3ed8e22acb19e5bbedd72b1133fda663825d670775ab54269)
(k 6 9 0x3145d98e1a7073bd1631cf71af0534ab41d6cb35e1a578b31fe93852a7e1acb315a60eb8294acb20ad75d86bc345da54d321))))
(br 103
(k 6 11 0x20e779ea1a6ef24b0350a743ed8e24ad7818d377c542764a3ad0f2edea31d0334ceb1d669cacd786c84435ee35c489aec5818c73adf72d1de8689fa435543c90aedeafd17e659ae35d2150a1ab5)
(br 85
(k 5 7 0x1225915a969b475903969fa950b341e4a274fd7ac84839d61f6c73ae5a7ec3435e1ab5)
(k 7 11 0x75bf5212423f662486aa3d0ed45522650eb838c715ad32cceb868176ed4aa1aeb40daf2d1133d465bad3aa119643c9177a1a0eb25e7b036bad44352b6997e12295b4c2765659a1aeb658c532c4ebd47aa1e315228b196579ea32dd6ed1224555afb63890bd47ea43550955995a25436ab5f610385a55af2d5d89b2fc75b2d0f24465aec77b5d6a87))))))))
(br 144
(br 122
(br 117
(br 76
(k 7 12 0x2ec769131370d6787d43487a74ed658bb4a9661fc4e89b489bc89a1b235ed0c13a86acd76113a3acc97a8e91b5d7a1234f9669d1164f8fe91af50d3b5972710d3b5665e8bd48b14678bd5d94210645b3d8a4a91f255662468bb3d4efd)
(br 60
(br 101
(k 7 13 0xfd31c7ea7cbd24e629fa8b1fa5e85f63887a0eafa933d1764d8fe7ed1d3e21a8989f87d0c2f522c53f4de10d48b152720efd45d0431c8b4893e4d4c58389f13e3fa760a7eccc49c719e93d26cfd79976204bd6bc5c49d3e4ec4fd7e1aed)
(k 6 9 0x9b94341a26cf0f39b94322efd418a0a0d2789b1c45a2e45ced5da6c4f81f471a1a0d7ad729231e26b319e578975e885106972ac95b3d1652566106598a0c34bd89d1c5061a82a2676cad8ec5))
(br 148
(k 7 12 0x1969d0cb4594f0df43968a99bd7b4711b96adc8d9165787993ea71964d98a29d6e91968c70fa49d16cb0fa59942a0add3a2457b130b727c5b98a8b488c52de7a22c38936bb02cace82b74e89726abb5ec1c6596e50d3662a9e5394116ea742c3441d4e197238b8cb08b45d9691122799165993ea79687514e659c44d9662759659a0820e8ec72dc2f68e5ba9d42fd)
(k 7 11 0x29d0d0caed13389a0e9d19617a45bcd4efd0e61db5f5b94113eeda184fd0e4e32c4f682b7282bb839431ee5d99e9b1eeb7828cb16ea731c33d365ba548b8a3b2cc533c22d363ec16ba2dd1718a8b9687d18a93a2cf7869652349))))
(br 99
(k 7 11 0x28ef32ec48b2c779761fb2b1fa86bbde6971335d8fd2fc28516ef798869134ed243cdde0f349cbced3889dcad0f24d8a7965a9431556106a1052c35de8b79976cf29e76a1a22d338985bbfc93c4e9227449cef4ec4c958b7a0c348bbf65221f3d1e663226276cb8789ec3d1328e45c35e6ef11779bf4156cb8794921ecb1571395b14f2b3)
(br 93
(k 7 11 0x33c50d2e1bd9f050ff45e631b48c91afc4594a4359ecb041a657a3b4994a966274388cf3f9e41c59e0ff2333e4e9965c3c197338384ac8d0704ad0d3791c5c46c514a99e283234ce0ebf13e58d4f4a8be45d9e282a7c8c67cce0ecb07d65895a4633e670745d2ab39492341c5eb3c2ae6e46c3fc8d16bf2461460e17f2367a5417e7fa2c499ff2d4aacd32fd)
(k 6 9 0x1330733c53891a631b5f99ef322e8d8b314ecf7988bb3d96a30bf116b74e94a2759e0912f536cf5184eb3d56146a521e89845a0d0f51b3d96f7))))
(br 134
(br 76
(br 72
(k 7 11 0x32c31d7e3b4d731d970b09f5f8eb65a6c63bbc2edae12655b1c13e5f93aed7e21693aec859de3b64ec713693bad967d03be0689a2c77abc938ab77a16c710b49cbe41aed7e21693aec3fe1677a4ec724e49d8e22dde41cf73bad49388b4dbad96591161fe656583286f1da6547b1dd6c5)
(br 152
(k 7 12 0x1fec718aeb2bc4a8ea17ebb12b6384abfd66eb30bf41e6f75f90b3ac93a6c839054b536cb13693a16d71fa93afd766d0f73bc598c53bc9f43d96ff638b332cd75d844d5624de625576bf578fd1770b216d732c2cc67a0d2b63b15d68509b136bb5f8f724e9b43c43936bb659aeb5)
(br 172
(k 7 12 0x196b52063dd9659aec32c4dafd6a454cf1e61e5deb363c4c4559621ecb5a8bf0852d62acb0fd41acd8e41d2309b42e2a26e4683b2c4b6161c5fa1b4794dacd76ff036c0c67136f30fa4aaed7eaf19e32c4dc0d6a49c1b4e29392d85c0d76d70bb859fa0f2bb4d9271670b0f29b6b86b9e46d1fc3ca6d9612b6398485628c717ad70fe4db2cd2eb)
(k 6 8 0x2bc85c4ceb1d6d71962ce266b9d69316a638bf579ae75bb4579766387faed662ecd70ed93936cb7584dbac3ccd716606af24e49d963acff5990b6baecda7d))))
(br 148
(br 72
(k 6 9 0x9185dc8e4e3dc2c95d859dec789afc1df239384aa9c9593658e0f4175b2c5da0675b5c75836c0cc7246d311e5b99632c2cadd3683bad1634c838d38290545bad4ec5)
(k 7 10 0x2ce2675cb475a843be9e791966bad4698d38995e12acb75877c4c5fabceba78d31a6af1a67e8953690aeb538931ee81a6c3de26cb0714db5d6a691765a84da0665ad4778bf3be2a1de7959b1e2624c7ec8c919236396eef578bb057a6e06b56b89b35c7e90a3f4f2cb0da32cd71af4f3caddd67d))
(br 156
(br 44
(br 117
(k 6 8 0x18e1367945a944193653a4431522504ed3cb5c3146d4892b1469b3e891538678fe5319e93a2a2468e9b4586d2444d9e5dacb)
(br 103
(k 5 8 0x14ea334c5d87969a6caf08f5ab5c17657a0c8b36865a2cf222d6aa5)
(br 82
(k 7 11 0x40cc709b29e76d30938195e63876c2cfd5dafc2dd0b5d98e26da634de62168fced2714626da6ff7e8911b46924e6288b69cbdee16e85aec4996e62b1c3fd0e20c9b9db4ddacb21616f035d90342c81a6d6ad7)
(k 7 10 0x7bb2c42d2b65bfc77abcd70bb113a3b2c4da7ad35a865ad4bb041536a365bdcdb31176698b51de62b1c77b4e26136d318e5dafc7e9366986d3f4ef34d0ecb7f8629fa3b616bf0f3a5a16ef578c52d457aedaf15))))
(br 80
(k 7 10 0xcf3ac31cf718a3154eeb1de5f94eaf42cc431caf42a942bd9e7587fb2c89bbc639a6b31472de9e57d96eb3e889b1cd33ac79afc799a6b30ff698f3638f797b2d4a790cb699de0efa7b1c659de32c85acdfed32bc41bacf23bc75b2c699d657a9dfa3cc7f95e0ceb72bc8ab4d36ef1137991308b24cbe52bfc9b33b2d6a69)
(br 98
(k 4 7 0x912268198e6988b3b5d649433d068b3b54a79)
(br 62
(k 7 10 0x82a6d96579b4659ae17ad72fd5e1d676b2c338ef45acd8e851a634d3626d7e3cc4553667659aeb5206698699ff15147af8d3a4a9414c45a6ddaeb65857c548195e5d98ea55f8b5206bb0b7a79daeb6b8b73f43bd0b498c628c935bb1c85936bb13e4db4d6679)
(k 6 10 0x1665194e850875da946597e2fd8e77a4448893a16bb3ccd72cc31cd33addacb529e435cbf578b3698cb2cc5f8eb659ae791969176859bacd35389b35cbf32d6a69)))))
(br 164
(br 60
(br 107
(k 5 8 0x14a3784dadcfa06f38a945b9f576216838b78a94a9b5ac0c2dc41d6f4f3e9daeb)
(k 7 12 0xd33dceb1deb53b42fe062fccb76a94939a627a8aa3ed3779f442d7e1ef412d5960af819d68b62a444d89b122c55788587d244cf89afc48b2dee1a43fd667d244a563845a448a9dacb1163eacdd747040d366d5f8c7196d31965fad54a2fccf0e6c78987d0d326cfacb75bcc7f9d609b7fbb54a24683bfca19daeb3e90310b26cd3819f5660b276a943fe16939f57ebb))
(br 72
(k 7 12 0x1a6639d65ab2cbf1dea70bf4594e951a663842dfe3fd2777b1c85b4c2d66242e2af709b41d4e1ee79a6c69c1e82eb6584150b5bbac81a4e2d616bb6b90b24e22cb585aec15645d1dde2d616c716e4561693bdd7e40c1bd9645b1c49e7e91b4c26d161af0553bad8a59)
(k 7 11 0xd71eecb0bf81abc3148a92745536cb4f8529d6cb79b4c75a0e3cc75c15361a6ed5283fcfb0b49d7e6baec206bf578d732dd625c3ad96f3699a43cd7e2fd5e0f3818f365879a8f03779f469a8e5dcc53640cbb1039dbcd4a0579f4a54dc0dae17e8b26c6597e48ca54d8cb26cbf89bcc4db5cd2b5)))
(br 60
(br 107
(k 5 7 0x85c954133c3bd9622a9b81ad45e9da2832514a59cde06bb1daeb)
(br 98
(k 5 7 0x33c4bdee81843b4cc776cac4da06639a6196839368b3b5d691)
(br 95
(k 6 8 0x32c4dbdc4891533d3f03226f31ee22c7b94385cae0622b2579abc5287fa0c89bcd66c708ad4ccf4d89dc2dfe1664ebb)
(k 7 12 0x146cf2bc8791379b1c768ee8399ed31478199e22a93a7cf31e6cf69a6c1de8325679a94ff638cf10e45c3c9f698d31c481a6c4d97a41d0eff5d88b75acc4d8d33bc4dbde5e2ecd3298bb31cd33bdda4ad251221b536b50da0fc77a1d4aed938f304d8e26d8a843ad59ef78981dc9f9dac2176874dc545d97b231a634c535dacd077f90714c286564dbb5d6cb))))
(k 7 12 0x579a68314f0f35c6b9965f8eb538d71d6cb76a445798e6990b3dcbf216ef45a4a0fda3a16eb34cf753d543f4f731d7e6b8f716e67bacd353cb485844ca745cac8369895906d365843e9ec72bddea11a67990f3cd4e3cd361de7f9e6489947b9fe489dc33e2619ef7939ff2b1ee489e69b658f740c911264dbcd7e0714dc0daeb5))))))
(br 126
(br 98
(k 7 13 0xb332c598499e596a50795983cb2d221311f506534ad8eeb13952826252a5d0629d225314f2b1da8ba6dd60ee4d966997fb4c489fe578d32524ccac5b9a64a88b5384aca5969175c1c5999640d4a41d2b04fa1c914cbfda615614a489e517030f29cb4d5eef)
(k 7 10 0x529174a5d6a112a5a8638eb2cd4669a867331065bad422ec69976cb15e246955d819d36398fabb59a6663070d252834cd2ff5088d8cb99d54b53cc5a8799a7474ce0a26caf50ce463891bcd5e2bc9b69a6662ef))
(br 118
(br 98
(k 6 9 0x24e9b052891919e5df030a524616296062cc126a53c932cb7fb1c858a58184ba65223fc529ff1f097579234ed4a7fbbc40c9b52c4cf2d313924616878956b8d724445bdc43cf248c0e26eb)
(k 7 13 0x12b2bc1f5162d65614b252d53ef70d31432b92898c9cd324626166bb0a7acc4ac7d4a24626d32625243cc954ac7858eb34c3ad3a5da5475cf4508bba4a7242c4fa26d34ccc42854629531454b35d8a5217152cd8e295152cc59a649f12a59aec98a2a59ce5a7257fb2c4c58e24a144b598b2cb304c4b27d6592a27d42d37f8bf2cc9509d14a4fad692a181bbc1672524a9509693b0b9292aff5d85ba55d6d7))
(br 98
(k 6 9 0x6584fd25a6ff1a683abc3697ad74c441ceb3c8eb638991fe3fd36499e5a67d12515eef818ff19eef1ff076984a94f2b12a5ec1dd691)
(k 7 11 0x2edfed309d0bb4ea569221662eb03dcfabb0fa4ab4c5dad6621a6b31a70717649d8e2565a1f5a7317f89d2842649569cc5d6cb15e255a63fc950c72dd5e40dfea14e9031fe98966c712716683bfe4a51e62d33ebbc4c5961f4950692459f258184ca557626c48add07059a57494e89d5ea844c85da665a28e995ecc5d6d7))))))
(br 122
(br 126
(br 93
(k 7 12 0x42d1b0c72f52b8584497ec74acbd8dbecb184d926865985799e8b116bf32cb32f43e9365787a9591c5c7d88390759ccc41d22fb9a8b308925522fb86844d8d332cc5f9661129126d961d48b184914ac8e2f2d0712ccbf32c678a2448b33ed2e958b812c9383d1c7da0eb70cf4595eb2a96136712249596c8e1b41)
(br 121
(k 6 9 0x51c934ab1c5998f0b17e658972fcaf4ac5c22ecb116cf7594148ceb25c53b3d5e0f2fb0732bca8cae82284977dd1ca0a4d8f0d)
(k 7 12 0x14e5f9973525465c3432e46bd22e41d177591f45ca1a2f277d8a9893a1bee36053c7d23758c77dc34758fb19eeb91c5c5e899a3efb29e6a8bc6ec69f0a71f6bd31e36106fb14248d4e27cc7245f62db23a0bae1b4715e1cc931f624dd6832cd8e21a5a4795eabcb309fc368246df6b70fb41b1d2e11759bac3992659b1e972b)))
(br 117
(k 7 15 0x24ec74ad351574fa56b7898b783957858b399a828b885a0c2ce26839bc9916650a2c91c5d7a06bace670b236fb45ea29d0a732cb789889cd4858bb9a9e485a756607349d171302556e9189bed8e28cb33dc4893f130cb35e4e9a8cb458bb4ac8e2e31ccb0bb3198a5bacc419e64fa9c1f6bb4d8bb658bb5984fbed8e51c62bcd16790ba3ed2a1164fd1d9651d8e1167db1d8a22ca713efb5ba461b2d)
(k 6 10 0x45d5a9722e45cfba8a74245f623efb4bcb442cfa31d5a21689b3c28e27235e85ec2c2fcbd89c8c31c952f61689b3d3a176fb0cf89a4717026cb74aa457628d9f0d1762ed5a67b1e5af7)))
(br 126
(br 117
(br 98
(k 7 10 0xbd2ccc71224bc5c8ba0640e8e2546594e57d1cb795c1ca39069581cc53b6d1c46e8e8316f2b6391740ccb2dd22fb1593592e48de653cfba3931a08972bc4c68e8b08b98a15421068b45cfb3c86f14e4b0953791653b4c4a837d1d16cb07945add230d)
(k 7 11 0x262bb04ac8e2e2cc958385992a244bb5ec1e62cb13e5396618e5950863a0c9f0a163cacbb4a85aa9c6592a50af45dacc8db1c2dd8e5382dd431559cae62fb04191f236389f5b851add4e1e4bb4d43891253cd63cd647d8fa28479958a74fadd662547d16a691061f546499e44aa441f4f222cb534cf42468b45d424fd5fa095f5acac4891722cf25aa6c255225dc1d970d))
(br 87
(k 7 10 0xa0cac2dd033cd168ba6c699234c4cf79a9c818bb9192342c48e82f398afc42d2b21abb9892b12b99a2eab2568b84d9bd7ad32768bc0d8b0714191887bcc5093f1b23723988a0c0cd317ef38684b8da8b12681aac2ac4acda8ba38989b42c8f3154988d8968307929a2e46f3095da53d53b4d8aef)
(k 7 12 0x953bc4492acb048cbe4aaed7e45cfb2d5970d314255f67798a27c91196bb05f5f996b58690d1e6ef12b83848c8e1a0db151e69721a9177b4c2f59610765a4419e5fc8d16379261a2ccbd1ef0d1437ba36957daec3ec4b97669c1d7a0a77d976bf2462ee0ecb86ad6629b)))
(br 134
(br 90
(br 107
(k 6 10 0x12328d0f1565392e48d361c483a6c3c9222bcfab74fbac224579f43ecd546134712b2919259acfc8a8da37a8e919e42c8fa38abd3628c388892465a9f86d57a6d6f03)
(k 7 10 0xb726c67817cf29f5bbac2de2626c24c8b4faddd6a707f899265d8af799130f357879c5626932ec3cca3c4e2a12b8ac4e629b7b92709b2de2a67c4e06bf0777b898922f70f72fbee4e48ccf0f7a39e63dd3315898a329c9b11ec71079a90f5ba2c539464d8936390745d6dd6cb))
(br 138
(br 117
(k 7 11 0x48a2c4ac89ab34f45bcc45a82315e6b314145cf2d71a648e828b850a2d4145deecb1664b6b2a0a2f070891f43cacc67b2e6a23ccb41ce218ea1176d741c32a0ecb3f8cf4d8639968335c65a458a27c3492d449b4969ee144c51f516911165981bc5fa38d67d4f9e56efb)
(k 7 12 0x5f996f748aecd3196778c704f97e5b8fecb48aedf72707f43ccf6583e922ef28442cb750bdc2b4da2fcc511616f4f52df6ad48cb58e14f591bc3dcef3ca6da71309fa445b9e64a1e44fe0e6596e9128df6d7125818899e6f70912651336c0c819e6c75f83ca83036b8a10daa389b6bc0c53b4ddeaf))
(br 150
(br 72
(k 7 11 0x226ad7d9af0317e34cbf32c7b98efb939036bcfc1f6d781c8c6b87db5e0669c1c838839124daf45389f255f6b76b8952465b9949b1a6a3c1d9658489a6c579ae5396e79d3c4588b5392d2720e31cb7a7bed8aeb)
(k 7 9 0x3dcd303cacccf639a7131a68192341d7eaf07da8e06d70ea799f61e6c534d66658f329eb332c315e634e0ea70b74f8b75dbeeb218e698a73ed6eb31164c8a3c1d4e7db14d220e35d6e2ec4fadd36fb08b45cfb629a4f2eb))
(k 7 11 0xcf1de1f6067bb1cd317e4b90367abc3f96e538630fa34adcd3599350ca7f2dcd3658fb1f7590f26962bac2fc5fbbe069382dd77036b881b5c3ee0693b1cf708bc9dded3448c510334ddf27041aee06d74b85e8a75bb5c2268b5788f1f65f12b829f6836388b5b90553b146287dcd4b726cfa32b2dd691))))
(br 91
(k 6 10 0x9b09b454b3819a62cd8f1320622b0377abc22a44aec36912b581b5c599310f349638c718e916284eace0e29c7d2d4952cc4e8fa5ac0dae4548acac3162659b1c628c58ac0df6eb)
(br 163
(br 73
(k 6 8 0x34ddf27062c55deaf2061de5758b151deb363c4c81b5c6b8b331d961666388b1135d36c5483cb58aeb)
(k 7 11 0x3ec69bbc3bcbd8a8ef93a6c2b4b327248bbc2462ac563862c54b515a62a45a71310318b1577abc2d606d71a613ebd0fec74ad962cc938febd6b88a9c49b1fdf6097368975ec5444d8e2bd7a9162bac1df274d95e31c48b4e266b8cb0e23f936fb35c8a8c72f522c5758960d377c9caf051966ef3158f1335c8a9961fc5da6df612da1aa293af5ae0fa14eb33682be2683a457b1562baea66f))
(k 6 9 0xef0fb7b9a69b05ec3c62c55deaf05086d62c544e5153eacd8e69c4c2168aaccbd5d8bb81b5c31cbd659f640cbd6b8c710331cdb150fb8198e5ea458aeb)))))))))
(br 136
(br 90
(br 134
(br 148
(k 6 8 0x4fcd32bc52d96245f685bdc858fd34c56d37035989165c9c49d5d33dee2cc3e93ecf81c4c3dd3e6399e244c765834a4c3ea627527d66eb)
(br 68
(k 7 11 0x22685c0cf7216eb051916ef1de51c4e0675b3c22e163ed1309145c2dee10e4d916ed26ef7136519170b81afc3bd261fa81c2cf74d86333dd6c704d88767ce5ded31de49c69bfdfa0ea34d0f0b1a6cf81892a270b47dd6b3)
(br 156
(k 6 11 0x65bf4d310e59bac698d375a9c3d85f94e7b3acc61de972cc65966fd34c599df033ad0e18e970af819a6b3226eb3ac2c15b136982f90b77c74adabc2bcd3ada7b13819d6cf)
(br 60
(k 7 10 0x3ac2cceb20e7f438475662cdd7493ac2c8e94a24acb49dd6f714a05f8e94abf8187b09b77a95a63eccb75bb469869bbcfb44e367b8ef257138192b4d477c7408b8dbbe3b590cb7ba0632ddb49939d6cf)
(k 7 11 0x59a6ceb0938fb518cf9ebac499a6f7a88f72162bc8b8189b69bb6431d067bacf7a8ab4699d621cbf18e5f9d61631c939d7517ba447594e40ceb1a6819d687858912b5ee3ac698cb75966877683b96663a4c8b1a6758b39399cae969938eba8ab59f59)))))
(br 164
(br 107
(k 6 9 0x28c458a3147153b5decb23e9984bc7ced29e5685acc67847d02fd8b88fbf566eb16e2fdfa7789b3f8bf858790f685acc77a8c8e90b9ea2d9f03)
(br 119
(k 7 10 0x23a0eb1d90c2c56885acd238ec54225153b4639471d7d889454ed14a48c9c3b57e456431d65bf41371d8a895c54ed475fad30791fd5a14663242750d324e56878e8599d431ab42fcaf3190e0f2bf167213ac761634c27cea792944751627d1d69a1c5694b26cf2af768ed11b568ad2453a4addb131f68d96624c49c6c6b6994617e9145c759f03)
(br 125
(k 7 9 0x5f96626cf763bf4244ae9da9f7b8a52cc48b3e07130a3599ee17f0b46d15136f7638b7236bf236870b73cbb46389798d6ef709310e489ee6acf81c741e53e6389d4d88facc2ce3e7bb1dfa24ced0ed3c85f4ec0c4eb1d6eeb)
(k 7 10 0x518c727d36f70914594a1da9b5999f0309d3b4cf0914e9da2cc59b4d9f1309b5b9a67688b166d367c760634c4090eb375c1c3f5392b5d633d3910734c84475ee7ea447bab5163f48391d7ebad6644ceb0ad9884993dd64762af726221c758ebf58ecb))))
(br 144
(k 6 11 0x9e9db1327ad70cf8191383841cce48a2cb331d9623b0b23acf13b2577885acc9eb2c65bf467c0dae691078999632dae1670b454f74f434dde65a0e59a764a79)
(br 64
(br 156
(k 6 7 0x63becef0d377912fd21642ccf77a0635dfb55063bfc7ebad9622703196c716eeb7d845d4efd0fe67c0daf3d)
(k 7 11 0x3fcfb42ceb34c275962b5f6c71f66bc0ca88ad8abbc4e9da32cef878ed6b8879faff196929fa56bac639df1d1fad7a883ad3a21dfb2b1d6226bf818fb1eecb638fd40c63a068777c748a88bc4dee226c775a06ad0a37e867d5606d7b4a241a6ef8a8cb7b95967889d751540e7a1eead15e75a764a79))
(br 154
(k 7 14 0xa57bc943dc77c0e3a4747d9df157f9036b8c72cc63adc40d667b0fb1df038e8fb22aef7fa2643d036b98ebe1a6ef10b779f62451d2b596c721e35dfa1e60669acd0e1ee3be071d09181c4c22e06d7678fd13a911153ddfe4cc99bde26ad1ee3debe1f63dc5565b1d0e226495df0367c7481b5ed2890d73fd138f99f391ee839f615a4fbdc2752233caac1d5b038984c566fd113448a344d3d67c0daf29)
(k 7 13 0x1d6b313a4f489414f7568f78eb1d030d327c65acdd64760707145454ed4766213e59bac3ad96c740e7afb13e42ceb5993d81b5c5155a76887a070b454891e5398ebbc2fe065989ec0dae35ceb7d89f1a6b353869c5cb31ee2dd0b7db1c9491d4e451457a464e69ca6aa26c75adcd39ec0e2649cd31d669acc47469bac56c4dee0feb77db1d962175503ac3e168a91276cc5df5d))))))
(br 99
(br 125
(br 126
(k 6 10 0x24a2424a72f7087166bf44855ce5eea513a0f2b32fcea3dd561ee4aaad4a207152fc8fa16b343c745f87bcc55622546224c53dd0647c4ac2d66f512a95846cfe4ad3b498a84eace3e27e8faadeeeb)
(br 138
(k 7 11 0x9b1360a354edaf748a349a93548ab4308619c85197e59ce51a11b21c699ece53a13548a253956bfc4693a598595684ec1491bdd6eeb1564ad33438bf24699a6e631d420d5a309034ea1c9aa6e9e93598aad12262ef4d67210e85afc5b8baf70b3a5a76931d)
(br 78
(k 6 9 0x9c922ab19f1d0834bbfcf50516728ea6e46226ab67bdc2ad9e33e3b030615596e27b494663a4655a16e9516e47d66970ab67c0ea2eb)
(k 7 11 0x26cf562889a6d9f1b044e1a9b67bac574cf4748baba112ab86cc53617d3f33dea26c2caad4a26c8d2270d2ddd6f718a67856b3e0633ca52931d29681ab5ee314989eaf73ac8599e2acb77b8bf62c7442d1244c837a8f544d8aad2160b72ad0b44cc4a5156eb7bc367291))))
(br 69
(br 126
(k 5 6 0x196c52162958b0d055cae2a62bbc4ada68d9d64ae16f5)
(k 7 12 0x3d4ef10b868834dd137abdc20d377a9decf044c4dee2accf7ab143be1632cf57b98a6790b15af715a82b144191b42e6e2baeb89bd48599eef0ef8590b44dee42dd70d9ca44759ea2fc8692b8ebbe1632cbf7b82cda6f5095c2e3aef6790d0a5899df1d3d58b210eb3dcff658b33ae262270b3fdde0d395b3ceb12149e522ae724d91d227331de4ce273934acdea9d0989fe247498ec2ddf15))
(br 139
(k 6 11 0x8191f7e9137bafc57a2640c40c4293af79ca43134d9274c42767290c4d56c50eb4e852e3eeb7e886a4452c4c4ebadeecb13655895a74fd5987bbf41850659a75d6f5)
(br 146
(k 6 11 0x43c6299f0329665a06f701ff2b859ef0d3cc842cdea1ded332e4e3fd1d81859c2cab32e8a2cccf9085ba5521049bdd6ecb75867a8c57acc57966eb37a7469885bfd9615e612b47fa75df15)
(k 7 9 0x1227eb2ceb236659d71511375875c3596f7146233137587acad66cf08ea76062acb3898d323e89aad8a13aeb091529d6f7658834dc6795d75c4c9493719e75c4e72910eb1851a1d655b3cc58ec84699135989575895a16b325644d66eb37a75eb33)))))
(br 105
(br 89
(k 7 10 0x8975c1c92a62ef1251fe8ec1c7fbbe2a44c4762aef0ef45bd59e79087bad4e136ef0a78793599bd59e1133d3be2a851d612942a9dea474ff1fe1e63eeb65bf4899fe0d67d29dd626dde3fc8792e5bbad9649444e42ed13990a9caea721ec8b938a70d28b90b3dea9d)
(k 7 11 0x9f14e10a4e922a73b4ee244fd253210a775bdd3ef51167793e0797ea7d6ecb1ea77a1a40cef57886bd54e15b490a777a065914e3be3a3bd5a29e1b3948844e2e45c0c8b94eef4e88bbdd031fe43bbe2a09c92ea78694576a445591d09733e72f553a7642474f51daaf1de98890bbe3a10b9cc3452e73217aa9dfac5))
(br 117
(br 91
(br 89
(k 6 9 0x29e9792afd11976912850fb8aa16791fa4290b3ca8c12b0714e1bd2af59f89e9648aa055d2529e86fa8a56563fc474df0723a0de9522a7995bee9210f3e94e1d45937c1c94bd6429d)
(k 7 12 0x1da53bf43ecf282c5449893126fb0ce31b2d3a950ed4f9291fca73b4539da95489074e91d3f42152aed6b9290a73b652957ac847d889bd489922fb7b87ba454e85824626f71eecb25689996ed09f9ef2948a9e4232c51a9c7bbedfb0d0794e9252bca36b8ed12699905204f251c5444a75f703))
(k 5 10 0x93a053a093a4c499131f4b92745bf423e937e9e44991f7e88d53a7566cb))
(br 87
(br 129
(k 7 12 0x4f4f21ed3b0743519092c85af0b028e169d03cd151592a424851394bb5de6badc85a2a3b47691741d3a20f1d35e2a814d8ed41c2cc55561232941c2728e9fdde6bc551619ca33b41ae661d61646a7566bf13e244fd1229f8b8917689d454ed5584cd0f9c8ed43477a271d90a1446a1a2b50d236922b4ed4365244d0d9ca4494a1a778a58cbf516c5)
(k 6 9 0x45d7f1b42c5f85fa2d2185c343162e09d2ad8b1718a5299f0d9c81228b5f98b23136cf90c4c859ae3b5de246436168b5f88b1da21516ab628ed21a6bc2d66fd))
(br 123
(k 7 10 0x4aa8c4e61a2751381bec40d56c509733c8b227174eb2c455fe4748ea2d3612344e431d4e444e72cf7a844c347d9ea2261a24211e727b226268b19e9548851454cf0ad4e6271712a48d36156cf89c0d3abf)
(k 7 11 0x2664654eff3d4539dad71fe46d0b29c29e16b37a8f511d59a069b7d89b1db031fe8e87a92289539db1b2363b6c653c8926e3afb7781ed4e76bbcb322a99c0c14944c6ddefb6badc9c93998877c54b37f8ef2cdea1df151de7b0a78692751dde8948844a33030b21223c8b31ba49daef0f23d4ef3ed3ab38e9032cdaebf)))))))
(br 126
(br 99
(br 98
(k 6 8 0xbf34cf33ac759e68b1a63d4af7995b1e65f20dd629597411ea4b9d62bceb9189b20679afccb52c5c529d63ac79a967a3ae0a3d44aa957efb)
(k 7 13 0x14145c8e9ea75bed2328220651c75f6b717e5993646dea25eb375a4c16e792249d266563d5a6265d665865a94f509d59bae2e2fc52d249ea04bd0a32cd238e8b37a9d69d7dc7c87a56799061e68b4984dc0d2b15ef3779033cd7e484bf1febd6590f3cc81a3679afc4da068d9e6ef26252b2e821e65fa9482badf715))
(br 87
(k 7 12 0x6b9de9d0a377bb4156952cd3a0f64abcd4e76afc759e635cf334cada6c3ae669eab6838b9da27b2322e45e7a832764f62ed314143a2ef3539231bc69bb53e0d6768972954ed306f3b50653bac76aad2a21412153cacb245c82cac5290321418a7215216bbac4bd2345d4e6b94929c9595bcc23d071eca59b82c9aea590c0d16c5)
(br 105
(k 7 10 0x6122c9d1fe10a9f7594aed08fa049f7594aa70a7529077584fbaca514b2165828e1a90a9deab711527536265fe275eabd0eb22e1a22c9f908eb4a84da644d84dcbc977aa2d7a242f50798c29527cfe243611644ae5e45e7a30bcd16a522e45d2b4a840a0c7590bad4ec5)
(br 81
(k 7 10 0xa7075538ed37bac8e9fe27f1d539da871027f8813fd4e3fc90c7ddad70cb1eafb4e865bfcf553af429dea435037d91b236f52068d89d7d9da9b778999f7030a73b63622b337dbbdaeb720640cef8d89fa9cb37a85ea7481a36059a3bbdf679c54ed4d9032cdaebf)
(k 6 8 0x86a429324245a36a7242ed13d4092a90a746b92123a9540d3a2428b25556c519632d3e4a8ed1e5660c6498e72b1ae255f703196539054be3a1bca76bacd3ab7)))))
(br 78
(br 117
(k 7 12 0x2cc45e26c72541f7035b86f06f9f86bcfd2b39a9c539fecb5992b16efb32d8f0516e2550512782b162e25d0512a7a8fb2667314e93cfe0ab75983ee3a951062ccad4b865bccad93c158e1bc8b1169b4dcb30cf5696efb0816286f5bb5e075115e1f6815b882cac37d2482a92cb5982ddf72b196f363c541154cd5e53cad8a2cca720cf3658b306f29d66b76b859b2dda2cd1347cb733cc53b5eb21)
(br 99
(k 7 13 0x1ff511ff390fba88c53ee73034843fea21f6723fe42b323a578559f68dce626cf15e44cff45828cab569e6bf3e92b27695c0c51d2b154694593920cad3ec4c57bce9e4e4ad0bf9c906569f45196655abe662721e656a050e3ec4c9cbfdf7152262667dce44164a3cdf6978d8a7a1489c9c9733c25eb3938b34bd4467a5e2cc95956cf89ce61e3cc2ad2b99acc4ade689b3e42f5)
(k 6 11 0xc52cc3d8d75b8ab5f9f426d8a5f9331470b08d3db3d666f059bfd9622623aa708107b89cd672cf87acc2273987af45e99e33cff1db0f59c85ead3)))
(br 138
(br 99
(k 7 9 0x3ec5d234909f479a764eccb7f8f3758f31e6bf1e6ef1e6c5a788728c4f9e6bf7dc342e87dbfceb468bf3e8bf3bd5e5683ce76af2762952365bfc3cd6665bac2ccbf819e63cddf4f17e519d61e687196bf52bee1a61)
(k 7 10 0x1328122cfebf33c9290521b2145b144861a5190d4587928c6b8a37dc0c7d99635d5e9f5b857c0c5b94e123908f3a0a2d5f0d628791aea31da14ea09db1f8690d3b546cb59bac98a4e3bd5e2ccc532dfe2cdd63bc4499eb33169e2f4b30f3528f375b15162bc10ec579bad4e2cc44e16146ad7fb2ddad3))
(br 144
(k 7 10 0x21acf21ac510d5b99e10b5055f0d62bac2958a31443d1367af5ead31ea7590d8594f21aef0b330879a2d7af5678758ffa0c3433d7af562b1c25d5e35d6e314b769bb42b28b6282bdea6bbb476b2c2bc2a9eaa786822daeaf76b15d632cf31d67ab158e85)
(k 6 9 0xbf3144354e8595e21b0b5b857c358aeb10b22686a9dea29d961163ad4f0d62b4c20675d05173ee1a3ecf5206bf44c75c16162bceb21a7d97e89bd58ac7))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [106] [102, 104, 132, 120, 96] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e4
        · exact e5
        · exact e6) h3 h15
