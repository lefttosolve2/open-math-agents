import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H3`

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

def rootR116 : Nat := 0x1100080000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000082ff200000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 116 ∨ x.val ∈ ([103, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 ≤ x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([105, 117, 123] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 121
(br 94
(br 99
(br 125
(k 7 10 0xcd1aa6288d14ed527e6b0943c18735958c3284a73149596c44619fe284b766857987079ac842c5aa628e626a4aa2c3553550a0c458e691a9dfe106c52555e1949ecd49d95195b5587190b930d5210950cf45087b2148f54c066a5b9194442bd06b78788b046cd5164d506a10b2a2d1a22c835ba544653d91a9dff1d)
(br 131
(br 97
(k 6 10 0xf245a7c468d62353e50d1926a8c965a19dca1a6a8ca4e6b4589dcd5272ca829196aa2d06a1242484f6a71219a96b28b2b4ee4e514a295429cab35356328f)
(br 92
(k 6 8 0x26a86cec84cac27ca73c89dcd6124ec46cad5e832421532133893a9cf224c829219aa3499578c524f35849eca282aa34b7869232dd278287525f3d08d2aa436524293c066a26b234458a8b)
(k 7 13 0xa72a45488d28c9f2028b2ed4253cd453b5458952c51aa20ab114ed5918c5356322645d96524296b550545a84b2a0a4a86b62a8c2bb1949c468e290c8d16a734bfc95926418a5c850145890a3253e4f4b14341883a5a2d4e4ac9321252d4e7b0718893d87a2d8aaf09aa35464c82d72145d950112d51ccd2a25424f2145b543567a15521b2cd542cd)))
(br 83
(k 6 10 0x8ea1a4d5198494b61cbc82a9e8cc9c8291986919849114664e11a93cf457c661e7b21a24705434af4265e3143148eabe873d4661e4450921e82a133d4664e48c2363a5e55d8cd0dfe8b)
(br 149
(br 71
(k 6 11 0x62c4453d1a54c349f91693c148688e93f3588b341272da34c5519625489bcd59a20a8d2a41ed52c55cc2435535848a2c64508e33586927544854d6224d44f96250c9e0ac3)
(k 7 10 0x66937406124cd092228694f80b3516a110949886a0a8d31516b912e1354690d38a2d42c313f4aabc57888a3b3321a88b343fd2727693cde6b090869566a6a92782b0d421742be1a829c482a3572222b92bc2bc79518af27eb94fc258a83))
(k 7 9 0x10d4449da4ea11279f8f221f3b1014167b2745ae49393527aa113d1e546c59dc244f91950b0c45a0a4ec8b86828a2e2226a5bc341964f11669354150d050d44b132c45196185466a4c5162a5194d577231359dc9e128f)))))
(br 87
(br 83
(br 135
(k 6 9 0x464a294583c844c63e49e0f0513147d434d8ff296331d0f2236798283fd8b191ff1da98a1a144c545408d238b56433d27a8c91647cac9932f4da370d)
(br 144
(k 6 9 0x7908d839366117252837c1d3da29248fa4e4bd278590b41e9609b24e8b1f23b2f7d97c9392f7dd9c8387dd163e20cc9979074042a86942cf64e8b)
(k 7 10 0x10d499671b0b324c739abecb59352548ea4e8da34c69b07996a169784d90639bed0b1164d89b12e8b8588b7dd8e3e1171941d1142e4f4514f8d96b42c4596b4dd8d1b8f88e82398e0b1f1ff1941c6290942dab4903ea6e3e22c446d69b42e9e52d0b83cd64ea3)))
(br 89
(br 147
(k 6 10 0x90d04c30be27b09212618a34cc048f2b2128c8379170f414214d3099e86923b2b80d9c4c986264c39e92d414849873580c1c445193892a16d455c9110c53553546c26934f)
(k 7 11 0x4ac7fc841ab3d9094b98c3c1fe361f64ccf47dc661e545010a2c85f70b21286a024d5f71b11946df6ff2124c931475f70f3bd5c849198789ac2486d3e36264c318a8cc244253a465327795d1c52e564d44ea0c3ed8a958c92b0a5505165153261d0e4307))
(br 77
(br 125
(k 7 13 0x9fd15211214be7a8ec3c8f846a14e221428b0b4090b55419353149faaa85a482acd4c521602203211252b5728a2e66a0d2b913590c050a5145151d30c848ec3d2a972329092112a3bc761e1021dd2abb8fadcaba5a42d6312abba2a1e594954f5350bb30d164307)
(br 132
(k 5 9 0x11b2dca49724d6032728a1029aa7e5b0b624a5eae2e46a8639ac064f2b0838ca5e95a4e3161f07)
(br 76
(k 5 9 0x4aeab570855c92a80cfc4fe3eb7216889354fe03270d549cdf0705b93f3bd0e3a41e1b0f)
(br 69
(k 7 10 0x49c93a3b0f27e1470193cac254719f94621a61908a2c35053161f1f139938c587c1c909438790f4ac5c90f4852b1f4b890a3b0f0ca6293f468614ac7d6e23e9ec3e0f5d088a032741cde2dd070e23e90546c9cb74f)
(k 7 11 0x21b2b08d202309c49dab90d90c7c2563a414953163f0f27a8fa221c49d828634ad3f80c9c8fa1e93c1c28a978f91d47e1e22282cac5194987c7c9aa569fc064e55c88a3f4549c86c3e0e55c95404888958292b0c7354fe032741e9e7d)))))
(br 98
(k 6 9 0x87a2ca298645cac879162ae7718684c9e5683061cad27378b60f67d424ae911a18ee8ba589ea2e1f072228c88cd144bd27579a84aadc49d5e5afb)
(k 7 11 0x24223b5d2de1e8b12f2b08b95a0c21e991bd462230b4187f4841fd330f5d90b23252e422868cd161f652c420e4e90c0517070ee4752642d19a291d8790b46416e9aa1697d968b0790beca284bcfca1c850f45945242a2d1c4fece8b95811b092dcad064ac5b2128320a4866a2668a7b127a289ad2e4220b3d87a2e0e12f4ad2e5bc741219794d2b4b845c7d6e2972183cd5f6b9)))))
(br 102
(br 77
(br 131
(k 7 11 0x80c2452ccca2a16173319e9553552d8087f0e4389727521a969aa9d0de9189ac850daa986668b12d619238490b42480b0e4e21b87274c142523095b6a6b2d99a8c6093a24f3d84c3c25afb8f88b09596bee424be1e59545117351329f1024cb5646bb)
(br 147
(k 6 8 0x47c9e96e52c74a191d8fc3c3f8185171fa28752752b1109ed24b9a79354f4b995c243a88b4250a28c8b1fdaa064a5682a39687142452b0c4ad463fd3e3b01)
(k 7 10 0xbb11d485773f06f0e24a91b80bed775713d7d8bb8f87da74c125f09b3c3c84a1a8f836a867e2861e2752a14aa12831f0a5355433f8089d234515f64fd0f84a14955ca5c86a1280845c8616040bec99abaec25c8b86ccc405764444bc2d0145cfe3e12b1f4cc9923afb4261eb7)))
(br 91
(k 7 12 0x4697ea32424ce1a3ed7e1f7215c887a0e2ccbf859f7211665f92117e47ccd0f7dc76aa9d029a2c8f2fe6a9927e4588b5984cc844cc757ea512147d1647d764dd1f9993310b48d0d9ba3e8b32885a3e99a2cbb3b8a32ec26eff8ea4693a3e8ba7890aed0f7d8a31f64caec4d50d0d32d9993593a2e0e95)
(br 147
(k 7 14 0x4aa2c53d42a309aa7e7a28c9ea2e3e23b011423e9324f94661c2c9a8fe4ac449ac2656830a319622355354f6124743fcf602236a314588a028b8f89a89d3f91d4ac4430e3b0126a28cd24d4ff0995a3c4f5015089ec24405425ca2c80b0d3e2124ed868f21699a55470720212b0121688d3d161018ea6b7114a275aa691352966e27b493293d839fe121aa52a2c529fd86b3)
(br 133
(k 7 10 0x832cc9f8955d89f2ce1e2ceae7721a514ba28d921169fd1622166bb17ea39a8b316695a8c8e13e619667f23661a2c4e92a4d542bb3bcdc2e4c33b91f2665367f2b23e7330d0626a39a94b926a4dd3f61a85f61073f58c9f91b9bb0d7e970834594f30d3351822cfb4ac857707)
(br 154
(k 7 11 0x4cc5992efb12b4797e59b0c5f8ee0b9abbed2e25ca32ee6f1d07358e8228c8fa469baee9e46d8625c4ad42770febf99c349b8a7afc4aace822548f9dd3725e3a47d3e17f57106970b32fe3628c971667f95d1c459463fcdd87110bb25d42958a32567f5f88dd1d6625ca313f479662ecee5f9fe6f091162974f4242fccc99b0d462cc3f96564a540c295156ca61a857707)
(k 7 10 0x598953ba0ebb07d99d26599770f2563ba0e25c4597677243075083dc3d7e30d66246296571116626ec395c36a27f25a21eb98e88ed3c7741c8e99428d1e43d6641d0fa1cf6ca4050724687825d175f7fc752a48480cf483cb5aa8d))))))
(br 97
(br 81
(br 131
(k 6 10 0x4dc2769bcd49acb6324de4295d5c3148498296a6cde42cc59b87b42c5498a84cac3aa129b5fccc4154226a8d6288b52485cdc85a7701479494053642d4f27)
(k 7 11 0x4b91b23a1b472228494b80c9c34636b38358f3274f9274590d0ff1b0f226aa18d91c8ca6a6289f9387923d2e57370a7d249c88ea7c064e9b236475054450b93953035d2e4e4d6168d98e6ea72561114251b23a1b2ba388ea130b22221b332235796842d5e132b07f95c6e6ebf))
(br 93
(k 6 9 0x809219b9013bcd52e83a841b66e25d6220b0b0e24ccab3550a3c243014fdf626a3054a40cbd2e4860e9b)
(br 75
(br 147
(k 6 10 0x2929ac2c1b5432b0589ec58d24b92423fc06568f29c8285d88a02445092e490c06569b27a8e850cf4759a853b544acea1fe7b358491d354b3a57358082ecac98a569bcd60a03cd468a6541622cb)
(br 141
(k 6 9 0x134a9a43012163fe42a714a6a97280cac55e5a51e6a173350851d57e404ef572d897c749fcd642fb17213f355090126ab9344ee0ea7f26aa107f8091d4d4eaa54784f8ef0b1fca88eaa95f94f37)
(k 7 9 0x10926ea6d14ad996959ff1d1512a4a89fe571112b8689acf623212224c6424f4752caa54463b0b116ad84fd7f432333785884ab32f3fd3607b4787b5fcdc2166d50a0c82a1a51612a8ae65612f8cc2497c34355024fe6b0b26a82c459733)))
(k 7 11 0x17e4855b53c73539371b111658a7c9d367f26e18b33839272021be67074d888ccc99cdc88816d373e8cb11a892180c9d968b0a78d93726acb12b53e4e9b3f9331364250565c9c1073350899aa597371424da8a20c29506a11069b99c1d16c1))))
(br 92
(br 75
(br 147
(k 6 9 0x4154521622e3e8323e80884c066a82b2c859164154547935515058f9354154e40505425973d2864163e13b1f3794320b1f999052f68553a129b12a47445c168b2b)
(br 77
(k 7 11 0x21b1d42414b4586830a2c9d82c7c828fb4249d8ebfc9194a6481cc24619a93d4d5fe4163f1b23aa289d2565163e8ba089d1058f9114150da1a2c4ae0a8698666405f61ec8d12b82a744f66a6d135ab97e8510b4584cfc4bd3a45884a1450cc2959f8999f669528952944ad144294b098693f23f1b14e9d42419461a19458fa2e0b0f)
(br 127
(k 5 8 0x4d495c745ba0c8f8fb47d438e899c7c29bee6a9e846a56568b)
(k 7 11 0x21642e3e95d148d845a8aa995c143c9f622d4a19665116a55487da2d6f1d28a8289f994a58e91d5b87b23e9fc766a4842fe3b3f1171f8583d98c46cf65847745cdc4ccf61ad171f2fc9b93747c9ba8e7b9abec428b72163a2165bcce0a42484cf490c049ecce6acb1bd8c47616658859378dc748fa3705b0842e3e47509659944690b4ec167a0f6a92dd7e73))))
(br 84
(br 69
(k 7 10 0x9bc751b1018e94f82c9c1d48580aca46e1a27e93a6d079ac843aaaa0a6b7528fb14d2f41e6a29c41ca648e5e5586816ce226ccb32a7448cf24dd072d92737b160b33032cea9baa89d9d49b2961a555414c4a092f98b160b0f21ab2aa247c9bc249fa4f0b41c9fa5643ee649cd71d0ee41c9b99a1f0d3a91141c32c9d8b45)
(k 5 8 0xcb29c37a6c3b88493386d442fe1a2fe6a755388f9f695a4ccf1b086c1c399dd26215370f))
(br 135
(k 7 11 0xa724cbf1f6a53891a24c32cca5292a8b5b822d9624cb739d54a1a3e29cb798a95371d2b2a089b50d079c8831ec8b26e7a20c84accbf08fa2d6e9b9fc14127054689332c398a5256768b5b93320e5ba2ca7425370d)
(k 7 10 0x42432cb7050bf3b86f2fd4e41482b144153d59c9ccf1b20a86a3a8d91d25f059390921642d4b1d3688dc449b94e938955bc742d8a78dc346594f8fa0e9ba5649d4f4ad3741cb7059985ba4eff42c8dc36428b))))
(br 82
(br 142
(br 128
(k 6 9 0xa724e9b2a5165d8479372751d3c1dd215da36fb13f5ba4e4dca7a6f3fa684592e6d24eab9fc93a8e6b09)
(br 78
(k 6 10 0x8f0ee5ba4e5f0b75983fa6445aa51e2a442d32b32fc85b44ef3703392f0b49d328317e4d887a9ebf4c81dd365fc3df6236879dd27689c449c85c3d064d916a7)
(k 7 12 0x12465264a31664aaec25e669f97ea912e4c95228c3ec87a669fc2d0697055859331a30f5ba2c479665f9fcd228cbb38d94305464584dd767709b45adc4797e4da5e6609741cac47cde120772dd2abb11e5f8c143d069b9454aa5df61f6930fb5ba0c4a8b73050611e3ba2cfb9ba5da222c3ee32939271ce164da5d4e75)))
(br 134
(k 7 10 0x165119b2a748daae51d3c22d6e0aa4eadd3628c41a757e154c122ca6a729d83ccc26e5bd4442d958246d332cb0f41d3ad11065b92b1459b9464ec648c8b74649fa6e47653490f27e4bc8c9fcac10a759bc6d3e1378d977352ca5953b1914e4ea0241ca7b2a6e5f09)
(br 130
(k 7 11 0x2ec62a2d1b08b62cac68c9c8d9458f84dce54593d4c4ac459765498a2ee6b3784880a6c4d8c927516a793cbc315a231612404809f4a742462b464e9f1354ae1253ca89f4a7424d10fb45060a2e0e1f48b95ce44d982405513ea12305a253cd64f0b)
(k 7 11 0xbb49d070fb5da4f011364dca7459378da4e284a712780a6d8217e7349c1254e49e029b4b84ccbf0712e5950183a6d77090bb49e0e1d453c9e2227f1f14f278089746c8da4e49e562fca12a66f5110732d945084ba864f0108b9bb16129f2961f668c867e4de3626e8b3044ce0e46e6ea320e9baee7614f2f23737848971a24d9cca70a780b064f0b))))
(br 77
(br 147
(br 75
(k 7 10 0x1f4b39498fa2d09344958b1274309624ecccd18fa5442cc99590b3263e11f3584c044d50511a4093ad525a4ea54c6415a235480a929098c82b4686a7075183333e91113a30c150145820a2d4e27b3559c4f60a9acae1222c9d1ab090699e92b30c15a2cb)
(br 81
(k 7 10 0x425052fd3c315171f18a82c1c18d553098a1a4611bd3a23b0b415a29518296896b144b656d584d24354c54d612889538284aa6a6aa0a6321e82b463e2f75520a6383a9c9a93541d4e4ac95c6c9ca468ba08c54d44d6732b84822e832d4ac37a3a16cc996d4c48c5b4587f8492360cd69f01)
(k 7 12 0x968de4c516354c584d242d85b4c820a5b959fe122a33145b2ca78b6474de485162ab1d1098385b42e9f35117053fc04a725a4b58a6a887a2cd14a82846f0904ac762284a1e4cc3706f5382a2cd16590f1bc83082c3ea690a2d4e9d11d4292a2133d4066a1843292b45246418df3311fa9c3e0a4d51d42d0914f9ac044189d3793d68c14e610942d01a7a0f3508e4046f2b1094069f3f344fec1)))
(br 75
(br 127
(k 6 8 0x2870f1a242692554d17dccc7dcfc6488ebed3a9511b2ae9fc85f64fd1b4ae130106491d4d4eb5390a1e243493ee66a7)
(br 132
(k 6 10 0x6ad6428b51a488c9d54586a572315b1a36799977351f642e56256d58082a4b73ac75452029e93d4c4eb35152d565cfca28a732e7a29c99a5e59646cb868ada9ccb4c60b0f)
(k 7 10 0x954bc26b1b8fa7f0b1358fc04182a3196215924ecce3f0527e1552368c3ca2aae2224ad8c2de1a88a766614586cccfb13ad10ea2d875689f680cd65e19680d044a90b445973303a93acb86b467e12a4fd97633ec6592a6f095a094e2549d68c8c2567f110754aade1f1d)))
(br 93
(k 7 10 0xfb197092671f0cb2563a48e133f26668a122463e926cb116958ec3c388d11f5961f6023ed2a47d013ec7d9a30f98d5c2cb1d32a0a27e8f508404ca8b4c90f1a443e630b4089d10f98a3a6124287a2d2ab7096b564622d2d4d46ac86664b557075255f721095356433343e625242474932d14d51019185b99cd61307)
(br 81
(k 7 11 0x53d3313348e128e88b59e630f10543e620c9969164b5054ecc51d3190f4144ec75a31f09991a660c668d5e3e1171f87adc48440cb488a47059984ec7ca0c8d0f12b48e0a4ad2396cce6226b2b202b2c8d0f26a98cce1307)
(br 69
(k 7 11 0x48423b1f1f6ff538fb04ac75f6ff5b92314f91c15111526ac845490d4ec24608c51236a9d5533183ccc4150d4444193365c74b61971d414da90886a3acb2548ea3ec15bcfc48e1298871254cb8e9312671daa886a3a9d688c1143989fe8d10598b254e2548f882cc44fc37d54e31da1a756e2cb0d4c60f0f)
(k 7 10 0x32c68a7486a12c1095c253a60c1c3ec7f8093a1c4952127dc05822fcc117e37a754f1b0aa262b3b2e128388dc750918b31539092468dc344bd3184c1432e127d9a25396f1d4e8d13ec999f7672dc82c1c849a2839fd830f))))))
(br 127
(br 52
(br 81
(k 6 10 0x4cd0911b6a96e62d3c22d0649cb73163e2654f24f09599944a9aa62a3e4ed4f4dd661654a9aa8b46d4f1908562afcb298a82c1c23cb341e0aa8a322133993883ccc91c258b2b)
(k 7 11 0x38c1516a72125386aa9e1e1fd66254354fe9087dcf61eb324e356424647dabb3d87b2c3ee668792d11ad590a9d169d099a8656484b77d8354958ca844792ab7143688774f4d14689535632a745a5c22c275aa8f1169526e3ed2a978c84fe3a4ea3c47a5aa1047bec8bb288b27e8f8ea556ebb))
(br 62
(k 7 10 0x404ef1d13545a9c1fd1e514a2a1ea745aa44ac8b1169fa0e3a106556a846a2d4e29d529709b92f1d9a87f5888b23a8f54aec829053156249d1b47daa4644791b5397f1d26e46d4e5fb566a47c53d168d88fa2d1b8ca9cbf23307a9820e4e6711a58c1c2da5e56a3)
(k 7 12 0x32c0cb1d65aec2fc3293284b2d6e9d08f5d8459f6954bac47d82c68a4ba2c5d9173711d9a9aafb4783ba4c4264e8f11d32a421de1e8b6597ea911f4197ea304c6328ec3df643d961dd538d848632355a32702aa56c22767a50da2a7ccc356329ec3d16a7)))
(br 57
(k 7 10 0x13b42d46d10b14b93a4cc2dc9b455489f20a9a98ad151a3c28b375493f4b887a7da227d8afb1461a2c52dd3a40552bf16242d19314b749d3a267370933b92f2f1193bc3c53cca8cc9d52cb0abc2d4632c8c98a2a66afb26a88c2e6613b472162fd3b4f20a6288b9acde3618b3d0855498abf4644eb461e13a519e49acf5192166a90a4eb464ea7)
(br 81
(k 7 11 0x6898b27127688d162cdc12c8a2d8bc8b68591c34c064e46c970d5a4a561fe6b279ba3c20a629ab2ba3a6ebf21e4664e2fc62cde36415114d616a70754668a2674f13e46cec80c9e6a2032b1633d04fd5d279bcd58b07)
(k 7 10 0xfea129c29e1e43d9643c4ce6e4ae4ecb07999a1ea745aa44dd055492b4fe1620245882c3d96a914e65c2ec62568329c9b9051823fcd67a27da23047f95b2e4e97145548d515250cd5f635450cd60e25c8583bac222e9f4554cdd96bb)))))))))))
(br 102
(br 99
(br 89
(k 7 10 0x22484c9c46c3c236132b1114598a43d074251aa31252cb35618d25552510941d87354087dc7443e532520e84cd51a4044b535458c390c1d0f6aa842261e86a22434b2c449695e892234f21a88cae4a2dca1a9e95bfc405930d123b2c446a91b074590f11b1d034adcc5b2c45f695)
(k 7 11 0x286425111214c8c340bec22c4a8aa7f4c8c340c1e6aa112b49a2226a34c442a641e5e559aa644266a8ea3542b925a8881a51695839092770d444868bb88a3c84a1e23c952ec9ea0e22fb0959682ec8b4ad9623074cadc45986154349026aa84951864d6128d222c5419113540a671458d52349ea0507350999aae4264d52351695222c58381fc8d9293f1028311ac39aa848ea224749aa048d41a55f6af))
(br 89
(br 135
(k 7 11 0x1371aa9b846abc214d29d3567b21524255930d0ce5b8bf15e6fa5a3628eaf5d8772dd274dc949ba7a92893a34a5a48a586c248e8af44417f47628675bd264a41c3267a9b13b4453ab713b4453a21c6757c2e42fb)
(br 141
(k 7 11 0x578af3b90b26ac53389abec9a9ddff570c32b7090ee14a4ad8ccefb9a852b0c52c2452bed8b4712a8590b4d49ac851623488b150b51cdca493d4d66e2e2474d30944496a4a354a52563b0195c9c4e90d3fe4a405113fd164d4d51aa9aa3612d7)
(br 147
(k 7 10 0x12b4a8af92857a9587011aa61c1c53d29458a12945094a6b257479289aa4aa12a24d652a561c4411b3b29f114588513752c4427b3b90a84485420ff354854aaf61c2c40a6aa4834a94a13694b10235535469355296d5e1aa4694a294d5408a5a49a46a91ad75194f4dc4690252cac314895288d50cd44d54d52d24ff09)
(br 93
(k 6 9 0x4d41425f913379abfc9f93d7f84ab24a58689fd3c9b8889b4d61323222529216a89ac8d217d8d54d613072ce4d4a14466e26f3f948fb41e430b)
(br 87
(k 6 9 0x4268e2a262a0c54622fb9f816c839ac24fbabcac14b217d86f3eeaf0b12a26b093ee56948c33ee4307)
(k 7 12 0xb7142ff1422949aa84ff0911d5299211d4a94ab791c34348d5274a53b848c7529485430b0692947d8c591a1ece4d490d949d254a2c2c4e92a30c87529fcc59b85952a52c8c9b929a7c2d6e4adaf1112b4de2251c475359b9af2b84a164d452c444d623098392342c4342054335918c50712254a469433595c26aea3))))))
(br 134
(br 82
(k 7 10 0x2ec6942c5d8c14ac744d92b35d5e1dc3fafc9b5d83b9131d276695bc94978a2c455985883aecaf4a9332670b2dcaf3ba642bcbb25e4fafe6a5b91d21e5da7d37090fe4a9ae1af014d850c1c3b8a183a6d761dd0735d5e06d4863e26e173f08fa23434accd6e8b0bf9f89b216bf0a14d97f2f4b84792e41cacbfa388f2fc46d3f859333f9de6e22245cce0ec3)
(br 100
(k 6 9 0x42c4ab044a93a42c8b254774daec4b88b1263ba5536b910f4e83ba7451a54de2764542c49a54879dd3223f330d21b44dc2cef3f45adc3b9356b8891945b9ae3bc9536af)
(br 76
(k 7 10 0x7f136a31161633ba5e160ee83a2d36b912a47895143358384fc2d7e12b074daec16e56839ae2550735d36af0bb26cea5788f10651afc8a8586b91e22307419373323e6b8d7224d257cfd1613f45914879d4ee21e7741c9fa66879d44588b578af22e7e5da252ab7)
(k 7 9 0x15e891761846f57a5430d2e518fe47c552257642461a255ea108b578b92fe161169d13345a556e0934aaec2668b4aadc8582da2d6e4f8bb13f3ba2d36b93ac7426d765b97e2168120e4daec0ea9b3786945add2a30d3349426e9e6193f92abc61a66408819292abb508952169a8afa29f4579772509b2557642c9b2552f330971dc99c1e165b85b27ca292a9b3aa2d7311))))
(br 79
(br 154
(k 7 12 0x12724f2b0c350cdc5c9062ed3225d3720cbb3ec7c28e6ebf2569b8205064dc7c1f5424cb5d5e1371f5d83e974c50d7459d57242ca32ec9b9af1b5fc442be4e55c305063057327958abcbd7e2fc22892a34b6af0afab88b3aae5ae2e45c8a35fc2c7f17252b166f0921218abf618835785095e9926ec35d90930412b2d88aec90abe9642488ae416e9e84abc28e6e41b0e4f07)
(k 7 11 0x2bc8e9371b14b51236c5092a9452b0e3b2724f07182579722bd36a891d3548ea964e2958b0911b2bd362bcb9938a5106af2e58b1118230c8b9f852b04b993841d5c444a541c9d5f0b18687a0e23f111725f95f0f15f074d89944488a0eaf0af83b0e4e2e4b594525622990a55fb0e1721))
(br 74
(br 149
(k 6 8 0x23e85a6a8ea2c35e3a80a0e85a8c1921d6229b45880b248d4bae41329b21683a8c8e22d2e42d1122c7fa23254193508d2963b0142df6af)
(k 7 13 0x19246a5c445074592e9b1114d50b8f87f13a4d5430b216897d92d838770fb47e22970ef074daec18622299324050b23f114585197645c7cd7116fb17645a4d1243c7f9013fd0b9fa2c7daecee1770b0ef0f27e4e9432cb1f45c45360a5a873588a2c23469459772d83adc8591642c8b21ebb3b90b43c504de8135450e1e994d9116b826e8a9983842cb78ea6a8911a4ca6c88c1df6af))
(k 7 10 0x88a6c88cac2860288cdc889430711f26afb4dd0750850bec4bc7d074daec41841cd63e295357d94349d35106d583897203270d54cc1d36284a541d016babc88858eca992960e80852c4501297076b8b2c7c8fc2c8fc04968ee8895f074dadc26cea20f354685b91f9ac2d074c846937012567da3f0b6484da14b2942690aa26a649d13a4d9d622b9))))))
(br 106
(br 99
(br 87
(k 7 11 0x4669727142468f6236b70f0b9a2d3b2034b938a0aba4664b4b1192a4f75b13284cee1eb31fe24aff405864a98a1197fa848a8b5a7e8d84b15064750118a54c14548a946c25672b02354f4b3d843ed72718a5092a175064861f4312f4d62a8ca42525354865b4b458a112945a5446a924aacc30d42839d861a84953165707)
(br 97
(k 6 9 0x3ee5aa7046c2446c1e760f3192365ab30ee4752d077929094549a8d5988ea144288d359f72d53aa493854cac116b395c9e0a08b59cadfe465f63ec9d90a46acc29e5aa923224e969748d34a2e0ea1)
(k 7 11 0x24ca145a9c21e7da85664b523588a743cfb21d531d0499548d5982447d9a51aa762829e5b274644aeba146539226d96b15621f69ba3c731763ed2b438e6771669b93b1769d90fad9ce0e0ba8795a4d53090ad9225dc1cfb548a931425a5545a856228491a4349090d2e0e41d197dcb54e12a80a932b276833ec50a770f08d2869a0d182c8d214667a4ad494850924295c665a8e9a566ff)))
(br 104
(br 93
(k 7 9 0x30c878cb85c74ff1fe4da5423265bfe9a20ec309b099689ba4c771224d8359350f1f136cb8eaa432e160878f9970f05b65c2e3a2fc9b96c4da4c4dcb44bcb64b8919b89787b2e1212e9b15748632930878cb2dfe9d)
(br 89
(k 7 10 0x4250b145a88849975142cff27112458fe4d86728e9b9dd4a24a8ebfdaf1b23a23b3b52c3c4964e11b43cef3b5283fc6c3fc25076ba742864e49dae2941a54b27858529a48da4e8584823b379da961ea3)
(k 7 12 0x46d0f0d20d24da364e2744b4d28d84a8c16c93929254669a09b2dc953a20a9b10e3ece649d370996aa423aff4254a14b0942d4610b9f9371497fb5cfb8d9dc465254684b9d63aa11ae9ba5626c8da9e0a7da0f2d116267094b8a6aa30942e4ecb54b0c26e3632e1e3fc4da748c9ae43e3a465fea123613b1b7f88ca3b3313b1b84a1ea54b91d31435d3a3149d8dc249bc2c47d3b52c3d46bf)))
(br 89
(br 87
(br 135
(k 6 9 0xef311333d27a132cb3bc94216999e8659de86838155333d41e824f465a744f5fe98a354e2744ec64a28cb93cf64b21)
(br 131
(k 6 10 0x4c96c7fa5cd420eae25499424a7a5c642568b291093f9012d8a0a127f1094696e932728a424b72b0c39589d9388b2029929e9721)
(k 7 11 0x8d475050a93167e2349da3c24426ae4268e0a94685b1bd3b096bc6c6186f4aa4a4965627a95a420c29f32e2a8d14b1d8089696c134b6a9202a50a496ece2a69e14725406568d0cb4952b2da7613270424ee4a51da79bc83ab92b149519493fd3e4f0b0ee8c94747521958a78d82d92b37d9c2048d2d9433f91c37a9e4eff)))
(br 93
(k 6 9 0x4644a92d1971d10b8e9b53224d528713b7f92624aa9274ee2932313284cee0e9b0fe4584ec2525524ee23a8da13371f645a1307083d753292c8436d2526a5)
(br 81
(k 7 12 0xa585a1e1b49d235fe8b1274d91a992ba8ec244d9ae069abcac1a62b27848d70d721327959a5ff2d04ca6ca7a949ba9280c264e14f3784d84d2495c050f10932cdd0e236ff5388e8a79ec6c8ec050514991a365264e49c2fd5e57096ba149293526e3a1259395c46a1ca77f91d24f0505b8dbfdaea1)
(br 84
(k 7 11 0x23b454844150942d873711a4550b269152ea1cd712d2e92d3788d454b64564214a8b49442882a168aa3596c326e928c365a7e4b426a3693093fc9c14a619ae6d484ce2b69bb0c9b35cb61dc9b212379099b93751df6870fb4dcee96b0c56e62a4a4a84b5cff1b2128e8934ed4b0f)
(k 6 9 0x2949b212485fed712525a65c24b69094149465c25213fc9c45893a949b35cb624aa526c92a12d73f8ff90c6c7da1292a423fd571f6286774dd07aeced4b0f)))))
(br 84
(br 97
(k 7 11 0xfb15e3ee367723a8388ea5df6a111b214da225258e87716c93c965a9b10a27e95cb5122567fcfc7fc6cee25b1b1123ac750750b5c8e8409132d268da28c8c8ef1b2bd1a08d8cbfd0790a9c26b2f077abcad5e09e426569722e664150945495c2e4e29a0ea3fb5c891de5a4ad378ec241dd5e534448eb1d4bc2e7ecb)
(br 93
(k 6 9 0x107126294ee43bec3b8fb4383ecef3f8493f7fa3c23f252d892a166f4249fbecee12b2d4860e9b212137849dd224253612513b21879dd5ecb)
(br 98
(k 6 9 0x12509b1dccb92bfc46d2b499970909b3794e65d34578af659254d82da2caf95a74838fb41d362669b28c8d936fb146a77f89f9fc41ca799a2c9b89b95a8e121dc93a0e9b212cb29d5f2d)
(k 7 11 0x10b43d1b5107fc753242c4fe4b0f4693432837c749a0f70921e8b1bcba21e7729d1b151254acb614eff90899474494ef3f87a7435d461279296d3612e204b69b5781dcb6af658fb12e45a3cd711d4a884a5caf08b3b95e47e4e15f096b96e4a9b24a2bcd78a90b3fe3a15e6b9dc6ba24939256ba6c1cd1e4d95e6584b2e7eb1))))
(br 79
(k 7 12 0x12758850a9586970d75897e30d0962a8c62a4e49d1f08197c551a8e858a6c4ac9caca4ec58284eb2c1747d58a6c3b906c5848c549e0eaf23226d7609ea05970f41d5e24e83a9587210a128d8611b849f6a513784a8d7e1372d1366d09b9f612cb1095f8937d8fb8f87d30d0983a957635d2b127659ae959f46b8a16595749e571d0bb1c4fb1f04765e93994939f495a4ec5658716bc242d906a5c1d5f35)
(k 6 10 0xa126c8ca02d741ccb20e4bd2743c46bfc9791d93a1e29dfea165abc247074d996bb08c852c76164b536975888cc3d0b09d4d85191c6f216836291d4150b65cad5e20f2d1fe9d1014dc757695))))))
(br 98
(br 99
(br 87
(k 7 10 0x415090f646c9d0f222849052045d2128d9385d14345a361eb30de2044d6768d2d837cec3e8932354f4b3d92d1027d12a5d115a1929ae9271662f8b73b9aa35170708285d88a2cee1345d20e4960a4153584a3566455050bb1120a2ba455890507126cd51b0941cac2e9294943ecf47fcb5624448cbfc9493b8a9354ae5b0707d94c3d021358cbfc9aa2b070ff94c3d1afb)
(br 92
(k 5 8 0x9ac249da127dc544ec5b5362ab116629d1695893acc93cdd074ad27051225489f29e7b11)
(k 7 10 0x2530f26a96c1c68927050b1458a796c441a56624c49cad5216653a4429ceaa98884dc9ac1d82a312d34acc34926a7468fb4acae8699ecec54895a6e833481f656a311247aa4b72d05b2568336c4563090917d95212b35c1d4620aa925440a448492d4a9a4424fb96ac43c8fb9686924e128d598850f6934444649ac1e96245f72d0fb96a354eff)))
(br 104
(k 7 10 0x93a124161e8d20aa71161f48d4988b46cb646d1f82a94939fe21e9b29d1a6491b4250f52a743ea4a43d1b47c36a4c4d9872d82aa49388d4f63e24e61a3461cb60e0b74dca52510a92b24a58783060e53a4c9aa961226f0949c4ae4e1a5860d32784cb4234699689b0d33d93c7e0aa3)
(br 89
(br 87
(br 70
(k 7 10 0x2530b28eabc6cb384ac169f27043bee5298a4b0f129859478d91542d0993929414539f7154961f4924a0fe932132d49682495159491524f0b41e9a59c84d1d0708b4092b2782cac8d90946e8e1f71b7f90545495a9f0b1222d8a63fc264e29e8cbeca7a128cd2c28cde424b661c9e0f35)
(k 6 9 0x449221124ac14d24150740907225932d087c953544871224879357d986795292712745b0c49cb687c95521029aa267a5d2124b5f624e5b0ef0f929093ec2125ba38a593c96569d))
(k 7 11 0x9332c82a6a49c6c9298619727458a722d2587d343f84d9fc8b116c3408c31fe61c6c93a2d632d111849fe212244a5929fc828918894a8b938b9294889f646d117f882a2269296127f1115c88d24e8148834c454a8b136446129d9ff0f9fa74325119294e096d2501a089d2364b274d91122325529111a41a6372529dfe1b49d089274d305256134830cb4936ac44453aa5055e333520a6996a3612a3))
(br 84
(br 154
(br 150
(k 6 9 0xa7424659014d94e50448bec48a9c7d7f9861367f20e9ba2ca3849d432d3653a820fa7b7f8328b67d57883c9c7da6f1b276af22d8681)
(k 7 10 0x22e22c305b8d89b30d1626c659365b57a045195e4f88b236772bd86a505cc7ccb2bcba1161365b579f5024951b13e9307d5185b45c7caf52d741865d4589f4bd2606d0fe7d93c159614645c2c65827d97273f94616c5d45b0e2241c196913789b32cb6812ae49d3628b11658c3839755f4d))
(br 159
(k 7 11 0x186771f6af15e2be4b4d29a1f4950bacb1860ba9b57861975974d8a857c04ff1fe0b69b32e470996ac49288b4cc95b0c619274d81dd86cb28a93a6cb65fc969a1964d8cb4dd867f0c39ba2c49d967dabe5b111360b9295168f186bf11f87ace47e4e9b2d80feff3ea129b092c24ba8b09b97516c33b845cac425252ea6d5f05)
(k 7 12 0x8b30caf1169d12557d34524cb8a816e2aafa6843bfd07424134cb2d861c1d09146ff3ad6483d365ab102dc9d339282bc8b61d2c1967f8ac9c30d164ecce9a24432cfe51bfc0ee4d9fceb09196af1969bb0e5b1121261832d87374587d07d7f843d1d574de1261cb54608b3b9275d1872d8d84d89d22e9a26e5a5b1414fa4c6189f3e94d4b47916d16cb938472966f0ba4e87f3e96d5f05)))
(br 79
(k 7 11 0x4151145ae4415723ec3593641a2d4ac101f57f118488b49482a23095281f57f1161a8c419f60918a8918289188cfece0b641c26ae16c40a0a16e22cb0b6415112948e83938fb83abc5c88b52820e9346a961217f090aba7693c1d1184a945fb0d46256659f72f080a34b67dac71f12b47d07572aa52a3e1f4810fa5d235361f45d0fa8120a85a3597271f6414812947d9168da5c1d5f35)
(k 6 8 0x45ac449916a520a9d14aa30659374f3e858cb451a351628c6f1114164e839290b21c9d22258cb4aba35f6af))))))
(br 82
(br 134
(br 87
(k 6 8 0x21f0720e55e568335c24a1ea718641d1641d4f4a92b30d094188d92b9f895a7a2dae1170b53b0426ad7458692768d42d66c9)
(br 93
(br 59
(k 7 10 0x8fa5c5cc3c9d9658ecdc4d8daa293f23ac146cfe28a3fc8d3745d3c5f8b14d92f2c429c2d722fc8fa553709325d7e2748b4dae63b332222226d16e9e222a94fd210b14d97f339d85b0b69d2026d13343e86b18ec9448d662770f26a8ccbd7e4055152487cee6e1633343e0f090713067ea7a0ec3)
(k 7 10 0x45a84b913e45849a7c8b5c884a7c9b8a635a2d4307097978a187a9e4743e9325b116b723a978f827c8b9da130f2132383a6c23a3e93287092cfd378ec45524949b9429dc253ebf093438b1a3889126879b88b4260eb3))
(br 81
(k 7 11 0x256d73049909b8fa1630656274358e234b0676d101a676b326e462fcc12c657090d141884aa48b25645b0d1e304b7187074d88e9872b26c466769bc2d7e16c58986608ec3453a60a6c4763e88cac609868b6bccc23c3f95261afc9dace8e0d161a3cbf10eb39b89b4642af3568a1430d631109aa2d8258c7daf1b11f8e8d108b83a6c6893ebf2122a26968ace770f)
(br 75
(k 7 13 0x42cbf12645cac9291653a6c4ce5612b338588dae4c14990b13358c45651a2304b92c28ca56b199a1f1f45822cd1b2a8422d63110b1276664cd253467f1f4dc74464d19b97e4fc4d507579589fa5ebf2af2b4dc244d88fb051611f609629b25626a8ec7d828b99834477a8b04b10ee525828b8db5c45a92888b2a6c2e5375fc2d2b9f82a66e1ddaf491aea38b19bc4636c3)
(br 96
(k 7 10 0x4bc5bc8d370779dcac1b4a2a1d364ed1d29e68d156f1f11d4d63ed717e4ad266187741c589868eb5d3626cc320e93247491ae22b3583cec339ae549651ae53b25364151d5bc7d17331365f91f2a29ad5d4e29e9b13b3b8779bafc3e9a261b5cfe4dc4666ea723e2d9514d66ed745c6c424d19d9094987f29c8eb445887fb2c253623f1d42426cb78fa6e83ced170f)
(br 78
(k 7 11 0xb690ae49da3eb723ed71ae9d9260ee88ac43bb253605b20d36b11079da224ed1126e69ae91182ae517330539ae8b5c97e4fc3fcdc494d13fcec2b2a89fe76d759824b3b4dcfeb324a6ba6c5988d16cee5f8a74dae6ca22d931b11f4591d4d883ae4830689fd06bf119849a2b308b5caca22c7764a6e770f)
(k 7 10 0x7710b30cef3710b88868973452563eb7165574b6d70b14d9860b6b111e30e0e30dae4dae5173308b26d726186716261d1d66187475f868916b330e6e0fab12cc3fb0c9b85b5ca2daf1b13b2556e41d725f91b22c2c51d849a33b5985461245ae5370f)))))))
(br 142
(br 104
(k 7 11 0x3ec41afe66304b734c245f98228d6e4dcef0b0ee2a5435b8a9275662dc419dd7f0f0a31fe9d1371b5f87da569dccc9b9f67fa74939f67fca47d9337fd9582931656189b5b86725c3ed0b419fc4cd164b9373ecff42cfe4de1f2910b4584d3fa1f6560a844da7e25c9d8790f5193f20a93a7e24a4486b4aaa61e8b28d6e1367da5ca290b9f81a475b2bfd0599a2c85a8c5185f254a745c3d831f)
(br 84
(br 92
(k 7 13 0xb30ee9b2663eeae4cc19c97abbee423ed0995a4c4dcd78d87dc844fcee5ba4e9b9ae5b45853d3780937859dd763ee1f3b2ae9384bbee664cc99a2e560773eaec24a6629e6b35c9b2d89b87a2e7f1f2364585d899d85171f8a8bb22cea4ccc33ee421367523f1505997e4dc3e4a9d9f86ba2c4ea5e5711)
(k 7 10 0x3ba6c4dd664dc245f8929dc9296d367d0ee15d2dc7d1e19c7759893a025b4da2c35e4a9bb0c8d92e494fb599462029b9fca325d8626e5b12a974595f2b057d3e020fb31274458fb0da3e9bc4fdae5b9dc05361dc8510f8f9f57e35d1f0ee57d3c6b92b3bccc57bed2ac1))
(k 7 11 0x4550b4047da6f6526ea1a5650d37111f61f69b5d8fb11f444928b1f645abc4dae49ba1615ea3a791f998af13724a5df6c195a544d9461b51622c93a5d722849b574aeb0caac24fb60888b0c88bee42494c317f093ec5f9f6444bf9b88b28afb8faec419366194e2849b29c93b0e0240480d5612c19aa7c5192522c45aee7e0da90a2cadc3c3b86d43aed72b3)))
(br 130
(br 104
(k 6 10 0xfe87ca40c39bc6e6a43e622dcc3186a30a1a6c935751ac194d5c1ff0f48c5998630ca36bc6ea21af1b2dcc328e534909728cb70a394b06bb1f)
(br 89
(k 5 8 0x8b30c257111868491749589b48da1e5195e8d09288b95ac6229d)
(k 7 10 0x22d821fe8b58d7428caf3e84ec9cc12e51649c57c2e125746d61895c54bb14e619090da4a51ac3aba3ec19aa7c2be5e8598636841cbf43aec8b3e8b94681dd2a8b23e8f22227cb18f92530c85d3d1f3ba6c1f47f4283ec7c92a12775d91b44586bf9f846ae44250b2c52e9b28c88a925792a6088d2669d5ca2c4288a91245d362257b0e56a9)))
(br 89
(k 6 7 0x2ec45abc8da1e22d095190753c83ced766d21e21f3b458a7a2d095192b41ca4a6aa1d3d5e8d13b928aca226d43c4ae7688c85729d)
(br 84
(k 7 12 0x26b0126aa6d24187493e93a9b13a524fabf2162670735d1a950da46847cb69b0b6d73e85dafc3f92e35cb65351123cee9b07f35e232b928918af95d3602444af4aac43ecc30d623e83cccee6ba2d1a176458e4fa1079985b9fa2cbb1079dc3c6b88b8393349e5693a6895a7447cb647d7625c8b619f6b25343ea7c25c8b3eb0e22b9)
(k 7 10 0x1f68faecaf30c21661c452e4694d595114eae45c91a116b10933f92e2668d4589351b04419463ec8b58abe56950da28cfa20d3a236d72fc9fbec42cfa46cac20e4923e839b66abb13b446429d5c895274809867dd344d97e6b909256839aec346cd5829f))))))
(br 130
(br 78
(br 134
(k 7 12 0x46c4d85b9931f0b72dc45173309b8785daa454ab2b91335c96253a6e4626c1dc8d282a926e661dc22ccb3ba34a90613ba6e1eb94984d89b45cfc47d166593f24b4356d370f116658cb5c88b25537335bc74ab88b9f923246b1a896ed7)
(k 7 11 0x2bc45ae44cd728f172bf1023a92a1de4a4c5250b6459d5729b24e0ee34a2dfe6b893c953784845a4451cb792a12496230f5cacc1aea36091d1164684acfd334dbfd0924a35d964453e25c4da2c910cb459413e9fd2b275885c5272742c48acc57a557232c6097e8721245893b2d629b2369388b0ba9b24c14c8d4bb2e66b90abc259692abd532b))
(br 70
(br 104
(k 7 9 0xc71228ea126b86d1169128c8563acc4d90931d42b70b78e92b29cb72ce1222c53b1cb332dfe18eb31dc46cde7fa9c4d4ff93b2d86a912a4398624ec3658d724e22e6687a6d6e30c9691d4c63e9b16e474698f94249c50a964f64f2b49b5d46c1)
(br 96
(k 7 11 0x2bc45ae45c8b92bc53e4ec3658b930c4d9154f5af094fcd44d55e6b9726188124e1228d3309b2be3a5ca2d2a42457a5455d333bae44595e29b2761b2d532b15e4cd164cca089b99a4c2e4af26d16b78e91b15e51a2dae4d5870d17261845abc7f9353fd8684a8430c8b5088b20d5eb9958af30c6196545ae60ec7)
(br 92
(k 7 11 0x3c88b429af0d1269f08f8911e656934f824dae9128f0f59895a36d753ca7d5d0f86abca5a36938b31171f9f8c312e1bd5ecbab87741cb31672b1673f488538a745d3c45c1d2b25653d16cb9991587aa44250f49cd624cf645853cef4b2b67b29e8b53891d2c53e4e5254f91a2c91d6d661ec7fa9e9393349d2f8aa2e0e4248aa13491875713549e7a8aabe56c7)
(k 7 10 0x549371d35c1674954c24639ae256c716653aa613470b348853b1d5e21aaf6b8b32b62be56c784a04579220b345aa4c711657c363a6b8b331e12b715e23ccb5488da1f4932ca4a8d662b6b341c4acad8eff))))
(br 104
(k 6 10 0x16f2935c7d0b78f828e52c12de4e2ddaf2d03b94e65a1cd719649a6d821531f32c9b5d89135c9b09b5d8914598e35c9b9f9d56f1d)
(br 92
(k 6 9 0x12b31c3aaa41d55247d362bc9b0eaa99592b2dd8f1d0bb12e41d764ac9b9fa2e8a41d4f0c245a6e6641c588a0c7d3330a6e1e14f45add8f0d)
(k 7 14 0x31ca653916ff0972bc25dfe8b95883a56ff11622e572763cb4106af95895c9d8e7d23e959af0d18e9395232d3615f2b31dfe434c75bc746b853d075490e4ad36ff2bcd7054a1e5731968539171f4ac29c8ba2b5e1a2ecaf0de9b0bb8f94e6595e6b8512c5370d31c2bcde21c9b10e63abd172b8eb044ae5a1f50d4d896acc5bb1dfe29cb310d45a8daec9)))))
(br 134
(br 74
(br 92
(k 7 12 0x2ed1b10b5d95f4531c990af43d968d977250b73698e2dc8d87a2c0db3f4cd1657842d3550cdc9ba46649dd762ec8b2cd8f4f06bcfd3345865a1c54b5d2e2c48d11b215793b53c1bd2659aa58f2b10f5792b1ed8e16f3343c8a96246b1d1642ca95dc1c838879bc995797606f48e7e7723e91a66b72670719210f1f2de3b0f4585d21e0d29d378b1458b130c752e9b)
(k 7 11 0x2ecc725c8cc8c85a3254c446597643c9745adc4e9165d88b27f114ba6c659622825b996b14db04a79414694f5063a0975496e85d1441a0e7f25645b1c50d19a28b78ec3d62af09fa2c99a8d6e2a44d94e9714e3fabd6229c7d07da0a343eac44589b538b13eb249fa6658c7582d7))
(br 142
(k 7 11 0x21299a225bac46592626c49a468789b4bb2d764dc4ba0c2de1ecb5886d1ae5b4cc48533a1a16bb43c29e2249853a6cbf35ecb1b5c9d40b3ab9ae5b8d85551697998a9093aaa6e1e504936088da670b1665f996a958a144cd0f5c941588549373343c99b452617254cce22173330af65c3d6f25)
(br 107
(k 6 9 0x23616e8b99ae446d7251c94598b75ca6446c418faafab8aca473f24b1b3f89b2dd460ee5964a9b32e66b115e22d7229c57c9492db53632c9fa2d6ec9)
(br 132
(k 6 11 0x859193343d26b9264456b2a3a462cd1a565471963ad9441997158c8bf2cca68e643d5ecb54881087b2c83aca467725c40c1d3632c32e47151361dc9b0eecb87c956eb1)
(k 7 11 0x8a9f525196494eec91414967e8d91bab91b27e889928b11b9e97e991768dc96422dccb26c5b952bf41e66554ac993158782fd624699288c6c4c99288aec9b92347d6e455255d925578b34dd578d96c2dd6223e5d9dd921dc1bcea2da2c4d9772588cce9eb9)))))
(br 144
(k 6 8 0xea4cca7348b74c9317dc74a6aba8e8929a49993c4426cd75b86f3ed7219650d6e9b35c5b90f42e6232e4e6bae516c9)
(k 7 10 0x10924a0fecba7c9c49d0f9292a9b2bc8db5c0db093ed625749588892ade1eb911f065ccc9987cc63a49423b0f57a126bb2d62424212653fb2c4ba5443e4a4aae622a90cb549466491d49c2bd3f092126ba4f2502daa64e42488c9d1607d2daa55ecb1064964e6b84bcccfb8ea55622229f126918c135cea88aa426ca98ea55732b)))))))))
(br 125
(br 99
(br 106
(br 97
(br 84
(k 6 9 0x46484a2a4567a5e8bb12babc245dc1e5b2324a8a97a2629f2465b1705d1b5094f97625b150a12ecf523111123bd373c911b187b14e671e6968a9374ee12264871d4aa917ada2426f6168c565b1d)
(k 7 11 0x11796a22a70671e63a3442136395a3ab39d883a9c5994e81026a0d1d598aa9b44d53cd447566d196a643888d2a3193c8854d91d0d24fd2d234818cc5ca290751d1d4053240c8d4ebd08d445079188d3d62e3be3a8c88ea1445cc68c9de675993f09f9c52243256476468bdec4d62250c678bd8d5645d1d27f1908327e2224695a0c9f8c8ef8e9e57aa1))
(br 89
(br 102
(k 6 9 0x7fa26332d13b5b9df1d0ef8ea148ca2ef5087adc9bb28832eea3112ae29a0e12b193bc83a2e9fcd4cea1)
(k 7 11 0x3bc99133968f2a9095548b1ced6e4eddea124646842a5a50a46ef8ea6c5498a136992a63a136a909b96a64da46c24224855891a4d88d474428c534cb52a43cbb25699aae96c755210687cec3bd061363a465772d4c887cf487a3483cb496c7542ff10f469624644cd3b3f96f1d4a895c65112571711b0f1365bc7542f5))
(br 77
(br 145
(k 6 10 0x9c909336028e91d19a53b1aac4aaec4a91d50adc142752561fd765b969578eaa4426624b50995883119989c4955d89ac260240496bbe3abd)
(br 153
(k 5 8 0x1071de9a83ca856f1d0bd84a4a2a4a12f63aff19a0bd84aa41e59aab95976225091763cbfe3b11)
(k 7 11 0xcd11d5497b3b88c7c9aa225e953170bb4042f602ff089176ae2456f1d8f88eaa44892d50ade2e4044566b1d41c40c5c23f1d54bfce7531014763e838818b883af5fe465294745ea028ec7c16e5a988bd8e8aacb5eb175b82de3a2f4b714e231f13b4ae2307131559315e8911e4975bc5ec68309eb36220bd41c651d7f8669eb118391119a8ea146683aade3aa116ef52529faf62f43)))
(br 65
(br 127
(k 6 12 0x2129685bbd43d56e8b0fe628693d56f2d4aac41e4299174752d46686919548c94341e468b5e880a3a551199e9234ce3a790f248cb56ea11de2458a23e132738cd4d3348c428ee1c6334341d7aa7)
(k 7 11 0x18d6250cd468ac658bbc1a25d50adc508aa2c5de2a617a689e676a15ba1c29d8a464b725ac55889923262a7ca75ec245b845d4746aaca76289f5e8953448fa2e4ee0f3511145e6a2ca798caf49684a4ba91b1add421f48ccfc9fa0e464b7878b1cd4b78ba2c254818c8314b7b197c738bcb50958bd4464f5559230389762283cd4a8a3a41c83a333b91af54248c5e9cd4ecd))
(br 85
(k 7 9 0x34491a662de9a3bcb7b1a84469a22358b0923a9a848cb62e45c88a3a9dc3e864751199846a54c539bd4399434d52223491875889c43c8539996391add2a22218e3b4307f8eccc9ca568eac680c8d42cd)
(k 7 11 0xc521e4d6026684fca5ea18e3aa111a7a8f5334ff1cc80a3b235ea9c8c9117781fd1991a3cc5848509fc8ebbdfe43c7f1334798c4bb15eab104890f1d3d52ab71522a66605eaa4e7093364608f26e778eaa5a21119190eb712d5b952ff334444f21fd625bbd52abb))))))
(br 94
(br 97
(br 122
(k 6 8 0x143290839f9ff1909b4089baec9f2332b50c449b9ff1d08ca3c8ea354e1519aa353e2a294a0c4191e71235424fc50d4440b053717)
(br 154
(k 7 12 0x13641cb57617265177651775b4061323246162549322c4994788f50c066e14e4dc8dff1d1624aea226c8f1944d942539e828576419565311065479014d8972848f0eaa8a52156029b2989f12e41a84a71623a8b1328832aa3eb71708fad8670991c54e1473cd95428312350aecab19)
(k 7 10 0x11145c444ff4cc743f52d4264614ea926c083acd565afd8b83f583471df2312e4dbfe3a7512344454937179682b32daac5dfa27aa725a60a6e3a8512b7f89f1769b42519919472ec9f8883bca995d1d111fa4d9df231424dbfe3b45)))
(br 65
(br 145
(k 7 10 0x25b170fdb1c1c3f6035725683a024066a41dfab90406cb2d3492d469354b562ff18a2c49f137079ac24255355094e42507b284da9e82284a746b344266a7e96e23c4dd5cb78f84dd5cabd0c5152a9aaddfe3f4b7a3850d1450cb5df1d)
(br 142
(br 161
(k 6 11 0x16ea116e872bc9b14e21e7fa555e43d174d91c8b88712aaf379922641e50e43deaa122e9b5b8458c22bca633a54a10a65b9e453936857fd9446443cce29bd52a2654e193173fd3673)
(k 7 11 0x11e4d850a3c47c7cc7351378b87a937179a87a9369dc5d9213ef5a3bf4339374ad3b47bbc3d49da6d2a4dd3b4c84d9294ddea9ed9542b71ea264672ae539a89929ca1379353bcfd648509363994c53942677f88f9ea8c9193d447cc29b23a544d9297aa856f530ef4789b5b8ff10f191feef26c3399a5c8675088b176aa98536b7b2858c64ef26ce733))
(br 127
(k 7 9 0x12d2568d2c490a629a91f4065b5328a4a5ea628f54b48ca0335a98c5589744a95353962730b716e9ac1e424d54b4b49ea0f63177338f9314a4b1cd4b1cb62e4c53d4d52d12d509e4458a12a8a13cd0e3365)
(br 136
(k 5 7 0x9513f4512b629471633b9aae49a98b0928a26d2a3db342dd2a254f6589353153ef5)
(k 7 10 0x1637ea549a99287a148c87e8812de8b538789b4d49aa14516a6262a2bf6c69583abc5154b8f850d4d33a38b193657c860ef5053b1a7e96862cb44d92b3504ad8e6b315785b8fd31462adec72d27614ec7355c8555025bc84538c94d96f310e62555e204c92aab74dca44ad5e595294d9214a543431624a88d2caa8a6cb79884096f6513f35908812c425a847e96e9594d8deb17)))))
(br 77
(br 145
(k 6 10 0x12b011524aaeca292a42b245c952751766485ca6284cb4fd809a43f5928d0852136b25b1710a3ac1e629f045ae4ea4a8a787d284509d485abc04954b847cb5df1d)
(k 7 13 0x2031f43c2163e7aca41f4851ecb78fc749493b8e84d53f114763e1928f1ea94a629688d0b92992a9f9adac3acec94a5a40a224066a7b8b90f0a664c748fa3aff1ea87a3a809314a59317a99cc43e3241e520851cd927b8890f0f594b249ac062e2ca52e531714eb2c3e3b4321e4b6424650f948730755c8f5879927b888b93bc308ee3d90a3ad941852a5c87b25ab777d3c7f8952e4ef649ce3b33))
(br 93
(k 6 8 0x2c48eaa45895333032aa439cd61266c8c14c18e6a8b7f92323b3566818e868b23deaa10f516ecd998e62dcff08b5bb364695)
(k 7 12 0x3fd11474c94cae443ca7c756e64a5487a028ea8405d88bd61e29d922344a8535cade3b330ff539114a50110f3fe871d5093e63286629432871d4052a2547fc043f48d4ac75621179aae4c54f8a1c743d9e47ab254e7311a588a728484ac6022e47fa9d9226a7e98ab94f9432327ea3c4aade3b23)))))
(br 102
(br 142
(br 74
(k 6 10 0x8d26c464ef50aec14e66466461e576225194184c992774dadc7f8775b92b1dc9b908348793badc9bb187726d92ab0ef4459212d44adc44bbc96c64d2b31fa2ac2ae86a99cd324686908934a0d6eaf)
(k 7 10 0x2bc0ea40592854dae40ee3aadd362149b5588d1119a9d433a154e911769190615f2526691bbd360ee8caaca9a6691a869b1129b92d91b0d4e14c428ea9b5ca64348bb4649b3bd3219c6323d1a5944193d3c91e114555da6447a366aa1))
(br 136
(br 97
(k 5 7 0xf551cba831352e892d0d3540aec8c9254d65626aa126d76992329a8850ab33cd67a91)
(k 7 10 0x5bccc26d32205421361dd6f3348d2abb13216f332668fcd52ac90ea2dc33906c532453877559d52a29cb910a2a8b93aa6c2acee2ae5626a969d536954cd043d45ba56a2264a19e8a1247430754c9331772d48d2ab7b288790696a5491629a44d8ab09b39a9c4dae5322dcab2cd221d42ae66325674f18a3168ea89cc41a1e09b2564d952a7b))
(br 100
(k 6 8 0x5b9df210b72be1f2509abf60f2315e539353d4b711aaf4d8f51ea15d0a9b1ea955588d3f44695f352820e75146951988890891851b519abd56717)
(br 154
(k 7 10 0x30c50a3418640aed430917612a5097765408814ad1a2145da8587070af4a883a0c83aec83b0d4247d214ac2864695c243152241c651a0f6ab08d5596e8310653b0c08a83106c350aed32ff142142ab30d1a4c8b323450b0d223d4b70954da9c7aaac53b0ceb17)
(k 6 10 0x7a95f211663d5562ad5f2587bfc2ddea5787aaacea2accf170753488cc9492aed42a083a8af08d4197661a864b4d7f84d8e72d1425792ba0c9492b0e2e99)))))
(br 98
(br 136
(k 7 10 0x1727aac420d5e1b5ea890d24f962911665395209f3dc256213eab2bc3d4af4fac44d93ea92ecf42241a5fe84ac44dae506166ff1529b2bc5887520d2ab9958af16eb3112399ec3fd06b148841883106b936d8c848b983c8d3f2d)
(br 88
(k 7 11 0x43c8ca1e465150fb354b4fd8ba0c8aa0e20cb30a659d3e2eb924a9a84b94cb796c2420e9a4ae322cc9d95e2dec683968af4fc2989159cb66a24441ec69f0b74fd478a8af8ba0e52f515e48e1220cb19067d0af958b387a364a4a5ea43c48acc122af8ca12839e90120248acc594893d897298915ba0e5aff)
(br 148
(k 7 9 0xa70ba3e90196aac2465ab31665593e08b1f4cea748bd44fa0254e1e254915987b2765b8f763122114913d84d5bd4c8bd0d06af13e8791943d064550f123075994706720d562bd672b1670f7f841abc19e6651d06a72c6998ff45d4741aac3fd1741cb748acdea8d)
(k 7 10 0x8313626e5a578a92bcfa2cc599ed22ff08324632122832ce2ef5040d8e6a245664b459cd572147204b741cb415763418af24567357a85bcb5074544b66b099191f49420d5641d0959cac92c3c1ea84aacb3a3841aacb395cd5fe8d))))
(br 122
(br 88
(br 70
(k 7 12 0x4ac4199220e571525664c1c4b5064ae32505514661eff09fcd5222cc8312a479cd920f4166a28ca525466a550812a91620d5f15a688305bd064b0f325fa186489074711f2b96c5c57857d2d33282ac91f4cec32d9a83d96e8b2bc22c73599552b1d)
(br 62
(k 6 9 0x15661917170ba1ccc31f85d88e95298551064fa9cf630d1f1904b2ec27e8e83298834a91e7f1474182062e9aa0cc3538730bb3090a3fa0d2afd)
(k 7 12 0x1fe8bcb51d06189f20ec611e833fc5e5a4cc47d33b0cb63b3508f8b85399230caf4193f179abf42ce2e3fc12948d8d07175b81748f3fa0c7fcacbb8c92d08b2ee6623d660a68b2ee865525a9d9359982ea2cbba19fc4d43da77431175341845c5c45ced66b78e8a3a0cbb21e4f85f1024b5292ea6a732bd071728e4d46fa98b72769aa8e2396f53419174ed6655d0f20c5317535a1c75fa95)))
(br 100
(k 7 10 0xfd47536af0fd47536b32ac579171071d22e20e3a9b5589a9fb1726b1d539f42de2227e6a3e8ab91f3d8aba1a6c2971758d534191759ade3a9511d45d365b9174748bcd54e22e9b22a2062e835790f0fe4ac544cdfe87c744d4c24d5121fb4b948fd22caf8a86929c4a4aa368f295a8c5d668d)
(k 7 11 0x1072947430c87accbe41c6720eb32528e9354a4a9867b1cb62eb741a345b85796355c5e6a25aab2dc155568d9480ce551e51aab2bc5d8ea0eaa9cdc348eb4341ade3a9510a2dceac10da136690fd116b734a5427cfe5b9431acc34d9d63a25b472dc27ea21367320cc33acd429cea0eb179abfc29cb330c9a26c8b1fec33a959166b78ac751ab9)))
(br 142
(k 7 12 0xb1304a91a52d0c14d86526d731f0c9ab8b130e6a4c5371373b137438aabc588b13492317245d62699682ea6b6317283045ac50e2dd37238f8ab26a4ec87aae860d18a9625d4d6a673182688b726e5358a0cb357a5430e5a10695458a194c8330d5e2c429962618992c5674f080c8cd24d5234ca6d722e44ecef599729b13643c26eaf1759abd9285)
(k 7 10 0x46b052310743d2a1069560855454b314559a159210f2cd32d1106b10b346b262eaf1522662e27d8210742c8c23c8342c5d62c30c34284fcd51a0839aa156245459a6a4da15922c427264cd60e8aa348096226a9b64a1646b9)))))))
(br 93
(br 94
(br 122
(br 133
(br 74
(k 6 9 0x1350b725cb1c1e5226ec91bd144b9114d4ee25ca4d5dfe445290aaaec766e079b688b276cb2983ccc95a324de3a5ad432de630f11f9a9314d63a4d49720e52fd)
(k 7 10 0xabaccf28706d9aa3c5087d21d362af354ad3f479c44cd3f55e4694d242868b0a69750825d6250ccc50b0d1f370874e8874c92ecb11f142479973f4b8a5c7d0f5b92b48d1d2671927e8fcd6ae2647fa86b7a74a51fe5bd86a19b945252fd16394cce0e83))
(br 145
(k 6 9 0xab9338390784cd4ab850d153313b2183a6c51e6612a65a5ca2987479f93f30460ac4b2a76af1908b264a9a868a1328b2629d90adcaba6690853d164ec860efd)
(k 7 12 0x10f0835ba6b2126a9f89fd1e57190691c4791ac4d4f2c39088fd2c51e8b3f0b1a3cce332904f9e4b14a8c327d4224295a845093f4fcd4e22673f43d1f095958d58fd5c8f89599c1d3609d38c84d55b82ccc39f8b130eaf2b13a0ab3558cce331106712641ade3e50c49ade6e4c5fa2867e96f37908a125428e6750a86711574a91e3068f193f47fa6ccb9995332c43895579374328615f37a9ade1f1d)))
(br 142
(br 74
(br 77
(k 6 8 0x398c24ed5c97a361949daba1c7fa461245358982971320ea8b274e2246a1a2ca1a0255274d248c9721e4c54390a0cc2b7)
(k 7 13 0x1cc5296e57a4c9a8931cddf1b06722c91a5c875293e42cb7578713bc48eaf1926e2beaf0b12646430cd646b71bd142ccb10ea719a838a74a5092878c8d12aeff858a50834bbfdde334418eea521d6f330f26887540543388a7d5e1626632a2c579dc57b456f2111f5ba862870b15eb73b90b0835790eb7688b725f538cc3c3b8718c849abc3987533a9457cd45790e993289d2bda2fd))
(br 82
(k 6 10 0x20c67093389dcb70774987721f19419431dc9aa873745d944d4ef8d84e9dc33a0c80a1eaeb30d2274e212f2f55c4bd1fa9a46a1add0625cb723660d5e022ddde9b)
(br 106
(k 6 9 0x4d596688732ae8d91b87a1d669911e1e5061a5961fe8323e165b855e3247b34e29d07765aa4368e24bd5741a029b)
(br 58
(k 6 8 0xd238873778ef58a3c348e258952cb16e2ddde9b0ef3e9361869320c9b9a88f24c8332e9623c8326e20cb690b0c77a6ecaa1)
(br 154
(k 7 10 0x2cc9b11946eae2de673d09b2deaf010872dd1e4daa426c8f4c8fab107758a02308458ee711e6caa126e51cce43843acc9bb387ecdd1626d6e26ccb5487d10e9923d620c2486029b1361dd264b86d47b0d4265)
(k 7 12 0x26eb32dc5993665d4d2b073779361f596a910651cff2de9e4ae4620c7d65a841269b548a5a663be5a5b10b439366d15e1bd0e4dbf465936b71964dc3d3223c3896642d1f3719a2dd36ef0b143b2d3a1fe91aa7193f485cdccb123908cba9adc216737796e4d87d65aa48ca865b9432de6e6589311f6577a868a65))))))
(br 154
(br 132
(k 6 8 0x3ecbc97a7f1926e9fc8c42e324dd3f91d14438a526d2e4ad4f46d19a39230eb195b8b323c478bea126c7f90e4da0e0f33)
(br 102
(k 6 9 0xd583a22356169b0b73553699166a508ca0f23979192a3112b9aa1323c98422d367585a54b2831a234f9785469f114658622c4595c3ea5c2e9dc9099e16a1)
(br 127
(k 7 11 0x9512ad5119232c31530b32854935aa10e4d95f0b4ad1430cd54c880c852a23c83a6d53312324fd1b0879fdecda4651f1431b16280c8eae11e5085f20c714ddb4859629599883b0c19e530ba29544651b41d866a847aa48388b3392ea185826ca66d20f33589f48d8b2c66a612a752663e8a133ca4aba43018590724c46ca69726d86a5)
(k 7 10 0x839634fe168d9842d90b7e9542167583aa446eca80a5219c2de3f634fe16a509792b213f6160fa5452b1112a0c295419670ba2abc4b65e12f0b9f8651de36838484f22aa65a22c51e41c296228cd5d212375902acde22838546ae9f9dc9711e295066785d1542c3))))
(br 106
(k 7 11 0x48e0f33091a760e5b041e669b9189b9689911e4daa68b091192553a42d66274808b741e468593d88a04994db342227154b0c8785ba3e9b2564daa6122549d0b69b13ab72a6624f52b888a2cc53f4ae3227ecb2dca90b1265069b16e4da565aff)
(br 126
(k 6 9 0x26c992949566a632109d405215288ca549b2cb2166883a6cd161c8c1de9b2bcca26d321635bd14a9883c2d0f47e8aaf4a832a04691c4c328ab310b43c4192f1fa2a554b29)
(k 7 12 0x9b27477a423bd36750a10e641c770ef3f3391657a561648d0b8c80e28b4fd36752562345065c65fe444588b14d92111b99bbecaff3a89b264a9136549f4595537f877c452361a8430c466a646586ff509d41069b838253494dc1e462a4b73bc65c65fe65a284ec1c88abc41d3688b345b9dea984bbbcb7998a992334adc594d29b90bfd2b2d))))))
(br 106
(br 104
(k 7 11 0x3fc85bd443dea2ceae9b843acd971d03f96f2d7a842deaab26c3d5224b4794dade3a950c33fe7a09191c241de46c396843986790ef1b0872692a30e6f2d07721e6e26c874ac7c3b824cea770deb748b2e3aa92ae05b399224dc8c2048765c2e1209b91c7c8c9574da4c42d2243b2e3a2af1d1578ca4c10f0b8ea32cb7f89b099989395c63a94c2dea9d)
(br 89
(k 7 11 0x4ac1ca505b1371142d3b092221528726eae32c8d997471324a93652d5e6b1d14a2b85292b1104c953478da4c46d32cb43895c44548a9a489928a959acb60eff107949122941fe5a955891942d0f1478ca166d4c8ab92ba3c6420eae83c2d3af50e2408811369aa4d2a0899aa4c1c66a4ec454acd)
(br 84
(k 7 11 0x399749d0774890e95c7439926ff061c96ae04c6af252dcbd264fc98a1349131476af253b80db119a9c42e92d3693b4983a6c24c49cb5fe47c55c4488a4cb108f9dd4a4d90f2b8ea541956e1bc933b8499dcb71ce120cab71cdfecb)
(k 7 12 0x21cff23e888cd04190f11aea75eb0b05761683bd483bfd3a08b2f90ef55888d879abc7447d12cd5298c6688dc7447c9380b354a3fc43d56f524d3a7106d1dece28699c449fa670b25a7ad9d2e2447925c85a228ea76ae27488a472d83a6c52887bd52a619074d92d32c36bd42e8fa4b51b10ecb8e891cfdeab11268f89330e220db3f7aa966a9f))))
(br 102
(br 119
(k 7 11 0x9929519135498a124d2f1b1354c9925053552c7c264594cf219a814cb71634199d4b4513fa9867b1cd63f0b13a16e694a9322dc9927438a944b49da9833a9441adec6294b799a563e244990c9999252287590a748d88d9dc67aba9455cce2749b3b8ff2669b5ba55262436525425e8da86971fc9a99ecaa52ca4aa65431d)
(br 89
(k 6 9 0x42c951424e92b1112a216a109b41e222be16959aa0423a934ab248ea327e8a3aaf1d0bf41ce22371d44d966a21c809dd352223b94c9ac1c9f99e16a5)
(br 74
(k 7 11 0x8cc8c7fcd492a5a29f519ac445054a64843c45ea15f574ce6b0b0e2445361d4899a89693b4709344a47578c82be8b5785c7447e163d5652a641ecaff03b99ec62054257c2e6a0ee33c2d9226a75050d2e697aa74998a798ec625b073d44cec6775b8a7944934dd940ef63a7891d3e8b0b88824d5e889c4abc2cfd0ea3b8af44cd44b434abd120d32d2be9eb710f5ba6e3b21)
(k 6 10 0x11126a450af649944d841c1cb726d324b5654e89ac1d7275034d0c9b13ab788bd441cfe25d018591128536a5))))
(br 122
(br 104
(k 7 12 0x55d564fc2cfd26c5052d8fa6ea1add2a28455e164d88b3056e22cc17ea544d8abc8cabbfe164dca9d1dfa9d3ac744768641e6a7e88321d0715f3785883cb4fd1fa43e86246859fe6721eae43c6d5bc752a4a51d1474de3afd23a2ae530b4ea6432e3a27cab85a0e43d0b26687c753221e0f27719eae4f93652c98c550f5bc752ac9)
(k 7 11 0x4444bc749a9faa50b1508a4c1d3642d729093f0fe7eac4298ce1b67ea59aa7c42d239f8b116264c2c4f89f6485358c445762214ca1975629d08cbfd632d14f51d4b47933a189b4d51942eaf1d959354444392e1fcfd9bc7642951478e896a1c2932396c1d6242d354759244499041d260e51c85d7485d24eeb14e83b86d1e50f5723285a8e6713a9a93513b2b859237ec1d4ab3))
(br 126
(k 7 10 0xc9253311156489b11549ae4c9778af12f57a2ac91373bd26659d5a31d1a24a53557858cd5721949b3046595e274cb77ac45b996348cb13a4bc7d0e24d364d4b724c6957b463a951de59a1661883a43230b2cde364de424dc33d5cabc6ddf1d498b927d2105b8cf638ebbe3e107352cd5ea5)
(br 82
(br 142
(br 119
(k 6 10 0x12e51ccf3346c05599a5c672864de367fb2a8413b21a189716f374aec616649cde371128a2de671f04aa5cb38d93a0da4aa5c318fe1cd26675c8225064999c3c8ce4e9dd9357)
(k 7 11 0x4bd1b0aec2eaeb31372c55e4cd158888599e3e23f0b26eae9509b6093a2762257843d5c678faa44553388a3e1367919d1bab95e12a299dcb72bc43916116678f8532365d49ae5520cf2f28f1b4f80ff11a3c6c3c8ce2863657d5d67351112bcfe859364dc9ba4c17467548a159d5c4384da548b4b8a99bc457321))
(k 6 11 0x4da7cef2cc27cefa6a3e41c5385883c2c9f0fea18ce4587f21c8baed3e2228420c7f88ae5866d2160c324d73354f857c2d1154819d430b0a6cad7311779f44fd2b4cd218890b446121de59ca6629d))
(k 7 10 0xc916264c8c77a424ad33484a63bcd20dab11a4779d52b110c924c87abe53310b326cb72a5622c616216b3122ef10ba4aa6230909b4a8b9087abcdd522864da4c85b2c85a644db25a215337909471369305ba55224dac44de2223e8e49ae5df1d)))))))
(br 87
(br 89
(br 139
(br 126
(k 7 12 0xb9554668c53350252ce43b99b01324234cd2f4f70f0831cc3994ed64dd2d193298389912d4a57a5d05d4699a5ecd466a04f763202928919683f8f2418de2159aa59c8832441cd7b019a8cd0c5adcec468f5a0c944ed1a53c891ce173564846926529012b68964cec226aa0e701226c2a7cd5398ed5c2465a9a8913269e32535669254d44d4f649cde3b1b)
(br 98
(k 7 11 0x3dbd440901495395291ac329f1b0a54453a4d49cdc51a912d63d6962541e54a4699253b1880b3637211ea336370f1861069d3342559b35408c310b41a2492a74409125950b9ab354a26d9212b355e864a571513b64a83252572d4e42e4f2419398094f648771fd3948cd51b57)
(br 102
(k 6 8 0xbd4450117a468c93fd448794b8ec6443c5550a4a87352d5e3b0b044c2d4a42e5658d1b12a46885a254b578e9512259335)
(k 7 13 0x237111271d08d9a94d326164d54b43c98a322ceb2a028a9fe6a2bb3b4e53511248906d185d5d1b8ea944e90b4c9254b52b475354689d10f29a8e9fe16a56893509ad5e16a51254c535aba3592f52322349bab8256a5abc2c4ee1f198e84aa6d0b27f197a88111db288d256a21364a9ce035721627c56c9560eaf1db28a5254f59489b80c866abd))))
(br 131
(k 6 10 0x12b17a46c649a92264c6c334c518a66cde4213af52f4cd0e25c92ac595c444e89dbf592192fd0a5514959d945a9c3d7a2f4fd4ac909fb3746c54c0de939bd76770f62ca4456560cd2f66b19486970b)
(br 155
(k 7 9 0xc9314fd1fb0f065b161eff1591ed9a314fd94929294a91fac98ac2c4f52d256426369d6290b0958d902c55e862a172b3259b110c9908cd2f41fd4ad185848a9552202245a35746c234809c6ae8daf4b28a19e89344b366a48414ccbaba3735345fb1d)
(br 135
(k 7 13 0x1410a56297a2959a95c2c908a568c7494a3a52d963d4a0c945297a64852992c52f4cd90c2c5e99a42e5692c44529a24c53d5ec76ae772223f6524a45e94a4ac76764a50b95888caece1ea3167b214949da57110f5222c5222cd2f6570b476ae27b1d2228ed5e36871319092188885953218e8c5949538d8669ed1117a5158b2928a3165298c2e7ea7)
(k 7 10 0x18a5ec645e9fb1b0339876755e571124295a020ee33cad21ab9211196299b394047a99ac953c2c46492a0277aba564656719618a9132501ab9dc2465290a9e7e20264922a71924753d809013bd5e36ff)))))
(br 97
(br 94
(k 7 10 0x22efd0779b8a5077b2a7b3597935294296af19135abbd62f1d077978c12647152c0427b352963a42cfd1c53e23aa5484fd41b44909fa097a7d253720e564b440c848bbf6021f48d222516427ea153ec5)
(br 104
(k 7 11 0x859573f9fb1d1fa854cbd494883216ad9344189b2948b1428b293e917485ea2447d8a96755c1f40fe5f9aa26b64d54b388abcd450d0b448e248d2d071707f1cc6f448fa4d50b418a92367f0e2913bcde3aa5)
(k 7 14 0xf5182fd202cd0854b5254683fa933511325669fa1fe56125213f506294336724569e8d8092d4947d3f53b2024b4fd35d3d22c514a26a909749109bcd4913e9fa810f590891127219487ac84919aa344dd170ce40888a368ba0e7d38cd4924889145dfaa562a7c234cb7e84f9748093e1ed227d026cd522b113e80880c5dfaa50fa2c67d4f83f9752d95c458aa9)))
(br 73
(br 139
(br 135
(k 6 9 0x7d1024fa748d12acd26315276fd14a4f9522ca9b5e827515a1a6c948bd4ec652b1d18a26ec54f8c9222c54088d304cd4a89d11197a42c51378e84dcbe4298d944be3298d457af5)
(br 171
(k 7 11 0x1929d234548c96889a9146940895a0281469017fb1434672808d164bf48098a4652b4052acd25a7ea56544fd648fd80af4304388f2398fe257353f51933b352a2e441a548c9014d9cc8c937655e8bd11238906a516e41a55a31d)
(k 7 10 0xc12a49d2947aa3abd102cd19a325ea2a44e9ea9514a4eb463a7f101628c57f8c9668bd7a852aa4b750e3b210d17a89d2347adc58a9112d5e9012f5fe324fd668d117aa926c9092343125a98d19b84a9949b224d1a1bf63b1b)))
(br 104
(k 5 8 0xba3e93b1546c959ea5ebfc4e838a757a11f4ace3570e254cdd4a21c8dcdc41883a5add2b1d)
(br 94
(k 7 10 0x4649bc748ca564f9924dc5c92ab78ed146291f2332f538c94756e4acc927e0f212023252b88847ccab72ce4f49b466a76514e4daa6738ed5c629019695727cc99a9fa55ca70ca53a7a95cde3b1b08ca42f546827d8b3d14390a5e4fa56f5889450c512a4dd16a6fd948a1bd49b1ea25ef5538f514b51653194a9364fd4e3b0f)
(k 7 10 0x11ab9091326a617622c50f58e945295112358a44446dfa5b9371d6688d23ac11fe8891ac526a46847889574063acd95a545299221e8f8653d66efd5c90f2232f2233741d8a9f04f92b4eb16220a99949529d1afd2963aa9))))
(br 65
(br 177
(br 94
(br 126
(k 6 10 0x3354e8fa0f2105ba6e1e29545194f52869ba76a9a8a9583ca4a19458fa6f1d18a4a8819689b254d19a9414a4469624acd5ea11ac94d4a52de3b17)
(k 7 12 0x10710b4d4c595c449bc7456e6a96c5c2de3a07b6296f3713f1f888c523eb77f87b27cff28a50deb29838b7314296862556f1d1a22948d2992b3509d234a64abd62e3141a468a944aade2f1d0d1ad92b350678f8cd9fa0f4585c84889214ae163fd1125288b167a11a4a8b24dc5c16f658bc8427e4295c45ea06752c2c4b8296430b3b8ff2962f4314a4aade3b0f))
(br 104
(k 6 8 0x26af53f442d1743e52c51fa45d8a263154eb2418a5bc5d0b7a887b14b718a5bc5c4893a3ec2e2aa513a2af0b13b8788b9b8651c4692625d8badd4b1d)
(br 139
(k 7 11 0x40ac4c91434692b41e165b89f11a5ba563aa507d5894a1c49b4f82e8969756eb14a8950b14d9f49d4088127eb93251af505bae44d94e7ab251a528b94f8c12c49d3d50247452902c114a3d5072e9025bac52afd12b1dc1de4a9aa5a81ab848a048d29aa5908b713ec915d3ba944da05fa11a8909d4d52d44a05fe08d909749f0ce60a05eac5)
(k 7 10 0x8eac47aa3a204a566c2c87a348592d33622c521611162d163e14562c466e11af583814cfac5879377ea7c4a88ebf51a2948ebf59243cab96e1768b0b13b1108d3ba56ff6289bd0c4694ab741c85a6a2963a204a588a559b21))))
(br 169
(br 94
(k 7 13 0x45caa95795c645b8c94d4b713aa5abc7442c7ac5cffaaa5620f352af456486496f172ae5bbfe3b210acc5eaa485296487313a52d963afd27a9587acac2dca52055156ca77acbe3214a5b9ff450274e23c92f40d962ef5908ac94a2556f45948953fc688d138a94134614a92952ade3b0f)
(br 104
(k 7 10 0x3f44568a879194566ac54741148b9f5ea1217ec5d15628a1a2e98c547ec753ac923216f172530b7a8911f49d8a93546419eaf0b08934894a2a9122b5722a5b55594c3cba2444dcba5b28a48d2d0f26ade3aa5)
(br 74
(k 6 11 0x1fa4845bc2d0fa2a6ac5216cd0cd908cd3d61e335fa8d1fa455353fd4522efd628894ad9aa525a8a84d6af2b43dea1eb177eac46689143cab85d5ba6afd58889256c108d2de2e95ac54b1d)
(k 7 11 0x29464962fd0492dc913f48c9fb0f5888d64bd4aba2a969191365b7e9572cb3f4b5fe124b723290a830f7ab148a8a50ba9111a2dd4b0f7a90f6284bd92f518a2dd6252c3dfa234c9294648893f54a2dcf546b1452a7ecd90a2c08158c3dea5289aae4b1294c97e90b43c5285b7ac5d8a9f))))
(br 94
(k 7 11 0x1350e73b04593d1859b3f85d144bc7b88a2ef525e1ce2f1d12185858cd464bd62e2549d1cc59677178ebf4165565eb2f4ee322161462ef5988a2c2e425141ee4295858d75595165ef5888f5344294e70b4f4aca62274a568d963b0f)
(br 104
(k 6 10 0x22e87bd424652c547422e7d7a88ba2a9162842d1798c5445e2b1d4eb242530b7a895a1e7aa630b8a91742c4ed0b3ba56276778bd5c1398b9349db2a2a85c3e3aa5)
(k 7 10 0x9d3f48798264942f521e489fa43dfe245213f4a6acab6c3deac510f8e93f244475630f7a84461ef5628588c552c3dfa324a514a1353ca94ba46b1442e7ecd90a2c08952b363a3148eb362221eb110758bd487a8a7fb149a94a88b351d9588d13a87ac4ab94b7fb1443d6246bd43d4b152c74468c5529622c5ea2c460963578ebf62e95)))))
(br 57
(br 169
(br 100
(k 6 10 0xfd18a334fd45c848591a33440bd5362a28aa2cb8a369793e45494c95029b7ec5c5390f46d8a4bc8ea52a71fa4a5eb174daf42ae38c754a11238a95ea22e9b5e887ca58a45c4ec75fad1)
(k 7 12 0xcd90935295fa951fa52b44549a25ea4222f1b12a68997577e89501bc874aac5faa93447eaf4b31d09a94ac51358ea16bda284daf452b16424dc94c1c5c8b14a90252c5c254b98bcfc8ec6dfa9f19a204a56284752afd1364951d4abd4475fa2548d7aae42951d4ab362e3f4c51597e94b1d549296889512a8725c97a367729c4be3290a3a28b5994a6d7b0f))
(br 177
(br 139
(k 7 11 0x29cd4f55c92abd11acd17a2350b7ac3c235ea2428aa3aa568887bd49a92143cee7ab352aab05d43c9f7a90f4744866b015e840c3d01668812529aaf4aaa6a92b3492a52f564a6c52846cd57226a992c432a948d4a8f52027ab344d51a7aae4d15585ec048e8572c53e5d13e80a053629c68aac456429ca522ae6a2ad3b92a6d92fd)
(br 144
(k 7 10 0x80af43d51a514f5408671170127d4ac5324628f55e8c5668bd6489b17a4eb153f110c97e88d2a4fd192cb9d845d0c52aa61f1d19a5e9525048d11b013258aff053a8652b262a2e4c97e8b9254a726d7a4ec2e8a1a2d7b4562833a0e9520283a2d9b0b)
(k 6 10 0x10b13d4952d62c4423efd8e8a2b149bbf53f35095195fa8d8648a77eca616514c98888fbf63a18b294748ea529b87af413d62c3e52455298589a952ff42c3253a4a89b5e94b0f12a4d4c99bbf63ad1)))
(br 135
(k 7 11 0x66c451d18a8b046bd5723d562529153d47e9eab13350226c4c91af51ea1663ab10f50ee4dc7556cd4ac5c7e84ec458a8eaa4464594ef1d3d52a629194f54e26290a3aa7276859dc8e9214c5eb174daf48b8c92f61609b64a749512abd2963ad1)
(k 7 13 0x8594ad145c4550b7e88b336420ab7e87e97966962ababa545284b12a4dd5dfaa98b8fd12a4dc857a2744aaf4a568c749aa3a3148eb364214a2556226a955cbf42551a408475597ea554acd8b84d62e8e9178dbf452a6a4dc857b0113646cb929c6291b7e880a169b29d9b21458c529c8da3a9491b475fa29e42484fd8ba6d7a28b294845289d9fd3b150715287f4ec748b89d8ebf5a2c9))))
(br 69
(k 7 10 0x314cd0bda28cd29ebd1664209522497171a24dd352962f1b7ec741fb354863a7f86697b21025ae66a2c4c552bf62f0126e3145c98a44a7655bf62e18a53dfb174de36c91921a299234469a2c97a8d104566f1d68d84855287aa94c94458a26c8ea144d9757b0f)
(k 7 11 0x4923b0f3f47a99a294b18e8c5334f519b1d8791d295352c5fb17222444a52de3a26aa54458a66993211fa3162226a254898bbf4a58eaa44c93a628895290f0de3bc752ad123a2c45891b07958f5334fd2230f19b011fa6099a58c762e264b122f1d548c96885b8fd4862f1d131476cb0f22ec9085242215fb4f8bc057a9b)))))))
(br 75
(br 135
(br 94
(br 77
(k 7 11 0x8e8ba950f6b912f485314741ee228eccd728094c3d5023d91d4cc7f8f588a3b434aa02630ea1652a80911475727312114d2ecae1694a2e8e8ff4442dca8c45eb2f28a7ac845be17312171da192f111bb9ec476cf0b998669ff3d3f40ea30a556e4bd4352c76a683)
(br 57
(k 6 10 0x88a5f092324f616cd085cc612d510b98bf432c42eaab9328a720ccb3a8b11069d1970b2a5aa29cb91a28352877464d14ac744ce327e8ff16284cbd8a2e4a72868332e16f5)
(br 127
(k 6 8 0x2865314e6328a2e56e29e324692b6aa4c95a326888ea43637a8d54f4a89aa85962f52e93d3d468adc94b14a1c66ca83)
(k 7 10 0x88a528ea4c529ea5c88ea84b9498b7418f565ccc18b118497212aa52e63a16f112870b7a8b93d59619b2b19b3d13d8fbd445deab7095c448bc85eac541d8c319371ea8ea54b923b5310b43298a12e4d50653d5731d498a2a7a8cb3488a170913388a16f5216a1aa6294b768c750687))))
(br 104
(k 6 9 0x454fd08d5b8276428ac5d4af51ea7fb546594a3fc9b3d41c5564d906a56084dd4c6aa84264952251658d06f532d6f1d)
(br 84
(k 5 10 0x42d1116213a1cc49cae7b093fe22c53f4126c532e127fb5429526296431d)
(br 139
(k 7 12 0x60a94d51434d8b141926162836abfc50c50d1952a0c52a6d422e5271d0b1a22c53b850a951d44536398c549b34529725887714d56254609625ca2dfe304b11c4b90a54757247562954d8b92c49b1822945d4749d5c89d4756262d8d062e4c53fd2608d4591d23a5d2948d4aae47e88b8e87b4eac4e6f5)
(k 6 9 0x58bd4889eab9111849117ab14629aa222b9222a091ab17a8a53551166a5488850d3b117a8a1bd63a2c6b766911050d374588b344fbd488bfd8b21)))))
(br 153
(br 142
(br 94
(br 101
(k 5 6 0x152733d43d49a308953d53ab90832556e42cb73bd4287)
(br 65
(k 7 12 0x4650b3bcb716e8723e77a6c4668e778750eaa52dcfd439350ef1852a3aadca54d850d9a3a93750d430b26c3a942ef1421a47952addff6526a7790e42cb716eef7f852cbc52adc52d5d3723153528ff859fa0ea52d9d36295de73)
(k 7 12 0x12347c2952a18d734f12a538fd5c8fd8f9cc85a46254e62e4a70929531bfc254a78c8a5195527e8b92556e11f0b2a44aaddfe2a44792ab79b92c2c51e23e6e2c4b74a8466a63fd1f9a9cd4e750ff4dcef5084c95273538fd554850cea53d572930ea2c8b116e611d45896e594a8ff2aa7a831cbd0a4a9657255c3ed9c216ce6689d2556e5916e478f62dc7ba7a464bd6755d4f48cc6399d5de9b)))
(br 104
(k 6 8 0x1d47a8ef32daaa10713bd26a511a3f47ebd4ea50d1912c4da0ca191f8c9d54ac10694a86590ea90837f936a16a836a0c45c7d4ab7)
(br 119
(k 7 12 0x24ca10ff49a945286350b542fc8920c9b2565a498932845490ecb1429b6aadc4996e274932dc0d2cb3297e246cba7a2c8a8953490a9b7e89d6688fa2c22cce9352ae4528fd2963e2746aa853642452a7506b1)
(k 7 10 0x29622b710a1fa651faf54e8f53f5321fb2d32cf546826c44469fa4dbd54ab90d232c3188d45bd49b5c91f20c9b0fe2961646936b91373fd1621c8b10f194191f4dac6569517290832ae495485fa22cb91732b05d4a93626c8b5cc44935288b24414d2a47996b71364acadaaa9))))
(br 127
(k 7 11 0x9d88ae4b1484d111a14d622acce2acb1534469632d3a893488b729477ac506c509b54825a918dbbd7e2a4ef24477a0d623bd6ed5216888b716e959085b9d49120ddecd0b92169511e4a9d4564ea5ca6c939586ac4495c2d06bd)
(k 7 12 0x9abd45ec240f541c247aa8b195e8f517a20dab0968866bbc629ea6a94ad19c82b91b3518aa512d34612d52c523230d1529aa5e8b1041cad7b197aca42c5ea668b933642314d53f552106a5212c5354cd7788cb349ba32f50837a94a9acad7b0b0c56681d4f6c5355522e4669ea424cd464628c6f541af68e26abd13d4b58a6a92d4d57b0902ea55724640b29baea557af512a1ecd512b0b5eb365711)))
(br 141
(br 97
(br 94
(k 7 10 0x1d5012573510e4d66f1d042a7e6a0eaa90eb358e9194044d4eb1dab96c6284db544fa023ab165a26c3aaa63a2e4849d42867a3ac74659729f9a9b42853e8089b3349e94aa11d63b2129e32cb94f92f45e0233453d55979d63afd)
(k 7 10 0x13550b543aa4a2c448a9e5ac518a2ac1dd8a3aa966acd29efd14f5c85cbf54a232a5285aa224b9077a4a22a562a7c495724759624d1152849bf496ac4499961d65b3526a9e89196c458a25a75196b48cb36a7c8a89b969119ea44659431d6aaa42a66a8e98a2924dc4d9691d65aa48ea85aa454509373ac754ad1))
(br 73
(k 7 10 0x2f4629355ec24142a55ec746288ea857acd17a486222a452bbc4dcef32bf63ab914a45c5f972ef2f59a19a5ecd6120ca2fd4ab90fd4d65ebd8e9cc2225289d334a58ebbc0bb1d52aa572354092a55c8a93bd431d5ea1c22ca95c8bf6892123a529355cbbd9a345aa2a425b01779a28d152d5629010ea80b545c94260c757aff)
(br 57
(k 7 10 0x474888485728b8ea946094a5c87518258a54a9b2e3afd12a404914d8b12957ed512319735446127fb145f8c5222b9908d5294b977b341fab94f866b5426e46485ff2d04dc8e6266bf60226ccd2a64f5014d9d49a8b2a7b3526e424bd377ea2e3abd)
(br 49
(k 7 10 0x4aaf4c53fc6098a4757a29f1d7ea94232a75eb340a71d19c9f3688d29488a3a9aaf64217b4f27c2cabda7c75fab90fd474c55288ed8c8ed3d72244fd12a62c859a33446b15feab14a589aa5e86096248d7b578e8fd17223602c523a88b3416e022549d8e91d7eaf4b233445cef8eac48e85b23b2180af4ea1aab117266b15229b)
(br 41
(k 7 11 0x2f48aa6a7e97a88ae480a22cd17a338d52f602ff1725297a296427e890ae5562f4509015ec5d371d1726297a2f44693eb93688eaf453e3ab990853d7b0129f1d7e866c8490d3c4863aff5585ec244d51d5e84faf4175468d28ba7c75fab9658bd17aef0a52e50a355424748ec84a7a62fd5ec053723)
(k 6 10 0x6a97b014744757a5cc842e69e8ebf47f8ef4869e68aac4888d4748eaf572cb0b92c52211a96b14fd14acd35496890d3d317eaf60226a1d642bd2a6a7bbe3a9b))))))
(br 97
(br 94
(k 6 9 0x45c4787348d4e48d9719117629fa14a5116252bf6324b4fd4447ec6521aaa0c3f4c54188b9fa7ad444b4fac55c8628eb19444628eaaaac70b65a7c8591142e6e4450b23262c85062a31142d732b)
(k 7 11 0xfd0757a841bd5fab111552942d510653d25488fd14e588cf2d25a7ebd4eac518a2fc9b3154a50b34295720c68ca85aa44438a1444b2c46ae4888757aa958a9f0cb7e87ea9458cb4cb0fa27cba27c9196c458a4551132c2171565a3432e328aa233d0a132d3e45d093a91145d232d6aaa48b9ea628ab22a5099645e5aa96a88cb5436a12f50753ec554ad1))
(br 65
(br 94
(k 7 12 0x94c2c4d5eb1722e2aaff8cd4c96a6a55dfe42d35465ea445192a2304853ac268b230c58883153588d8c968c5a2a6b23849192c7116690b28e439372309b3162223f114d52985d8dea21763216589cc80c8dfe6d03a89b80cd6621a450c2dfe1429b315197a91906750eab0b4059b211172630b5c90b668a3c8dea247192627ac2d0e42c98c0536fd)
(k 7 11 0x7aa044d88b7aa9422e91a171522e4aca0a9b6385bd485b344dbf54ac10f50ba9b4a8c54f8fd0f54ea7d324444a93f150c53693af513627deafd52ae47793a629aa4b4968ef2553a4b4dad57f84087f4f87f4a974246953fa742549b8bbf5eab1))
(br 57
(k 7 10 0xb9294628a566c8452bf46897a658ab294b19c9d45c8a958911354cb628ab66a442fc88a46c5849ea47d111353f4ca2465362af43f646f55ca7c123a7a357222d4d48c246b98fbf54a32d093fd8a2fcb132daa10b8fa959a098cd6171f26a7ec5c5c9355299a7fc8484a42335fa4b4ff424529aacd4dc8d7b01)
(br 145
(br 77
(k 6 9 0x334a911ab91eab11eabd152539093d5622557a7514e23572314d53d562910fd6098a23442bf572294d5668299b43fd099a94196d5c7f99b2111666bf57b01)
(k 7 10 0xbd2c4264b12cae4609622c4a53f4f55cce42f4c57a85e9fa535ca7c5e814b3590af5fe3149092196af423c535ebf572294909fabd66c0414ca5628c518b4f5c88b29e956684092acd7faac122a96288726b015e84faf5ea11ac53f44fbd47a9fa80af572cb))
(k 7 11 0x2ac9b0f5949fe2f4f5858f533453c5d2f4b2b988cac4d44866abd5c99a3f4cd1169aa16bd5286697b177fc045c99a22e80b34ff458c52c47e99a314cd3ac0458a453627c8fa43015e8ff12d3f50a88ae458d8a5c9114ab34948cd8897a152c52c4bd3a8b1488d53f4cd242bd80a6c3d6167f82e5eb218887ac2d179c88bb3490af4ff80a2e8663))))))))
(br 135
(br 102
(br 89
(br 142
(k 6 8 0x2dc671927ea327307b14a6712a1c53752add3a8dc844893b2f53a4e5374edfa4e53119c4ee629d8593b0959da763317)
(k 7 12 0x11b4848da7e4e8ff2523607f49c954ac5242b703b94f3f4adab190c9928245eb3104d96d3a0ee9d19ec7255b87ad058a1314e8a725512d58c84094164c95fb171aa294c9959318ba4245c6497a4ec84e61eb1719321095275025354b2b33c2c24a62a54a51ea929aa9d2390b31492a74ba13b210b726d3a3fc9b3fc96ca07b3553b19125524d2c542ce711))
(br 94
(k 7 8 0xff15333adc4ac8ed4d062149d99a6c29e32475174d8a71729d26d6e45d2b12b3b1745b94e50d94ce930711fa8ca54b9498bf4f47ac2cfd13319539011724eaca80c5c4c62e858a5214958e93d24ca50f68d93ac997a9d3673)
(k 7 10 0xa13d4c12dc26d6e93077284bf2c6f526e86222c526d262fce6ab1073d43fe87395589d4ac505fe5954b7a860c663a4edfb174992b256b911d127175ca6c8badcfe064a23174dae4a99114768626d19192f58baace695)))
(br 84
(br 142
(k 7 11 0xe64453b59926a50e659863172274a55f9cc0cea59dacd0a50822b615c9369d2c24d89526d82a549c5c528a55f8d5116a55b8d526ea5285661fe9d16ed565b444f99618d360f2a732c5c87553a6ce63fc4248b46e7a872caa132c5b9558bae41d54e8b8a739a6d26bd)
(k 7 12 0xaca160934fae622a51fe059b2e7aff5883fe4a9d0939589b28e979ccb39f819ccb8598c58cfdff3d88b1498a2efd08b8892626c937f9fabd08aced663141cd4ebd0b34ae2325848bd2333d19649884877659cca559c95fed5))
(br 96
(br 94
(k 7 9 0x45926ff04fc64d18e88b8a72dc64fd49853bf516a50a129ca394a9f419312a71d23aff49841a7c859fea708352add16f52620faa52163a1f49322e8ea0dea4c429cb7a9a2f1d12f22e5bd0e324cd3d8e91716f4398bd5169b)
(k 7 11 0x4fa16a51fec53d44d88d498b908324e62a58a9fa13649bf450d163f52624cdaa5106295264da563a24ab103ea2d6224c832049290298a2d4b4d0832963227c4d906b11264db264afd1064987d164a19b51620c5a54b3aa4d2b1d7ac5c7e9ea27422ca3a75565bbd63a2769d3d43f9362dd1626c4c536f522f3b41c754ad1))
(br 89
(br 127
(k 7 12 0x16e4dd1b32c45add7b1d0524bd349c4a78d893658811fd6e0b7889a45ba948b92665a364ac5292928f66594e5051d1627b8b93b5bbd424b1b08d3491968b2cee119658444d33d8dcfd4e3143dc662e45d6ed5)
(br 142
(k 6 9 0x26ea551c2e4a59d936b7216277315b84c53b7a936b75ec842f526a38b90bd85a326746d4a3d4489371c54a5ccec2da6d6f171eaa391b19d4ad1)
(k 7 10 0x2565884d96e58d76231511729307292b72aa8ca92678a841e932945dfaa50b73f54a42d7a2ba68cedab3111b88869929ab0905299e562329fa83211624fdab2511908cd94b6b75e919276b76acc62e42c6a9fc8ba6c9dadc6293f92949999172166795a041fcb792d1e22f5)))
(br 94
(br 122
(k 7 13 0x9b0a54466e8ba624668e3fd4e45d368313745ca63da0e2e49b5ba4c4194b4cc5297265cec870cb8ebfd26670875f94e17e37d0d6e2dc5bbfc98c5c2fc38a6d6f2f17e4dc44ba24d3e16e2fc44a1bfd968b03149b9e89baecbe222a32f4ce323148ba6c9ed0e4226c7f92655232a1d1e3a2866abfd0b4745f94e4dc5e6273)
(k 7 11 0x10649c84690f30923220e6220e12d509b1365350719528a514a4dcfe62fd1330bf5b99743458b90718c9a2a541895294aa97eb9498659faa1a7a14a718ca9c3f45897238d0d16bf11950ce2658bf5c92a93398b714c8522e2556e8b0b92562e2147b539cd371d))
(br 104
(k 6 9 0x424ff3d43fd1d3b996c90ff6a825e717aa95361092969277284529aa295478ebd5563545593f1d1478ebd596bf)
(k 7 11 0xb1126b91722e5ea9f09b29450d36958e89f2224dc65cc63b15143156222dc29517438ebd5720b745a94ff08188bd58b210817e9aa20c936284fc5572324d59889b20c206ca9316ed57f826c956496210a8b5ccec5ba844d82997e8b25572938e8a1a2cb71aa16527e93110b714d5d90d0502c51364993e2bb1d45ae445840c94954d85d12a4d9ece62549f0f68141ac5eb17)))))))
(br 141
(br 102
(br 69
(br 126
(k 5 8 0xa780af42c6a7b26920a526ecb015ec5c50e2e2e4b39b88089aa6ca5b2c5cb2a9d7b1d)
(k 7 11 0xa73a993351725989b29d7b1d2222f48394f353a93726ebd04f57aff53cd453bbe3a4dc4d622a764ccc142ff47e6a446568083bdff2509b88cd5922ca52a345f9123fd174deca9ecd45554e50e2e9b14eb28a72857e24c53cd32d59bbe3b2111d354509573526c3554eef5f888c744451f3acd5724d5116287f8ffada7b3525b1d26a4d93d62c456691))
(br 51
(k 7 11 0x12ab90ef4d54a475424e89abfe42254a77eaf45966a7e838a3ca111a4d4e2908857ea9d7ac31fa5089d24d8a314c92444458b213f52aab2468893d8e8a1193231cc8ea266a325234444f442d95933515777c764227b114748e889ad9119ecd5224d4528936497b231414d54a498955ec75fab3)
(br 89
(k 6 8 0x2ae55a745ea22950958e9aa5288ba6ca52557b0108d0ef494b66a255351de9ad5e3a3149ecd6229120e3f47ea6b578b8a526c955ea22c9)
(k 7 11 0x5faac3254e0c98ba6d72244fd26a88a3a26d932155a54649574989a91d4d59249a6d72202a5122d50935fc74c953bbc8e9010649c526bf0991c63a6490161a3d4a19280c5d360932757e4d4ef9e9654f5371d08ba5e5b23a7148536214957ec041f4954db254ebd))))
(br 96
(k 7 12 0x1722627f52c5c27d4a61ca48488b9fc58cb5fec522e29c8b26dfe29d86bd17a4054a5c90122e9f13ea511e53af586fd04ad5d4a254aba95a226e8b5e8bd2ae26e933fa94496ae0731745f9364ad952650a94ff4309b30d7a11b2525492a6ea549bf62f1d)
(br 84
(br 142
(br 94
(k 6 9 0x10e0979650abf26d4e7513d3554211ac31213f5869f17e870535c99653a4cea6709b262a1a7aff5384f49e879b84056539c843293652bf62e8b)
(k 7 12 0x8b9cc5b28e689de1629b8b9fc328ea4a830d4e2fd0e778c38bac50a11719ccab949851cceb930d96fd0ee438b33386199c28e7f4387f8b83aa1eae2862871751ccb6533ae5261fc9b9de7704dae4bf2ccfe872429599e22a5053c45360e6a76589b0fe87088d1d4a51d0e67598a745c494ee4f54f570cb488cb2cc44a9eae6713d225961dccb6892d8b9fd86d5))
(br 127
(k 6 10 0x46449a573526a96a7a1263fcb432e6a9e8b196a468e4d5114b4498936199e564b602c50d14998621c6795892d7431cb4628a761cf522d5)
(br 97
(k 7 10 0x77126339593fc5d111175895d4f43acb5099a84f9233d0ac925232d88b149fa6a2449312f4954a9ad241d5632d8bbf4438a745e020eec52fc5453d428eaa74f843a432d2ae1d6433518a4c4eafd33af431436a9d3e2f4929b41124995d5cce13765a7cfe4951518a44cb488cf522d5)
(k 6 10 0xd507ea7d014daf426b153f54a4ad17456220f64fc4433cbc40516fd4d57ab909d889254d495a6a10f2b27c3aa467b116293307336a67355e89b12b4eb14b32f5ab09))))
(br 142
(k 7 13 0x3f4ef22e157558cba99cc93325de28ecb1de8ba4da2bf12a26e2e196aea2c459369577ac44a888a2c2472d32d16fd90822dfa938b843b2c3aaae45cfe55cce9313348e9e4dd1729e868b77ae47f8ab8ff174d9314e4a7cdc8bac452936d5778b12e4a57eacc438ef39877ae4479724a9cd264d8ef5087fa3453a2e9b09329449d966e26ca58bbf516bd)
(k 7 11 0x44422e8b19e22bd04da54ef27c33ace231517a64bf45c99248c52bf57a3bd2f0d10a6814dc5cbd136b36acc435515918bd2cc51d66127374addf1588c243a9112f4671664f622910ab32e4ac96288b9deb11364991745afc45936bd2cdaaff)))))
(br 69
(br 159
(br 139
(br 102
(k 6 8 0x16662c8452bf4909fa750a13fa42182215665ea95fb010f53f935908a52ac5e9eaa711eb37eb2426c64bd572444d55f8c94456691)
(k 7 12 0x3544d642bd0c592a2a23d0125423e032318283202b37e8bd98a9410ac94e89a8b396d3d8a135316432d5e86525e2151e9b16227d4a6497b4f7eae42cc916abfc59972505111fa815e9622e4b11625fb552217258a951148d3e204a52c42746d529195e841a04bd0838a925b1a95fa9f07f3e8da5e85262aa57eb2582f5))
(br 83
(k 7 10 0x88af42f65213e80992bd85cc42953513b1162823522a96a91148d015ec2494881858bd91848c2e223252360bd417b1904499d4a2f59321858529ab3914a6a97b0117a7ab264610b26e424bd0b3989b91b2622cd1254451922264c859a4851932490c057aff)
(k 7 11 0x2cc2c4a5628b36a97b0927685a4632d66f517aff0fd5e8255932155966cd17a14329a6d724a50b325115f84cc2d11202bd11150afd9a314d52f50118a5ca7c7e97a88afd52067268bad53f424491c061628495244c988b35668724654885d4c7ac8d3e1fa5ec2cb924618a9188c246abfc3248188b356737)))
(br 131
(k 7 10 0x354b1304485ea1eb294d9217faf426a85bfe42cd0cd8886294d66c4642688f529452b144d642cd2c4d5aaa442e5fa34468ca4c17a8528bf2cd033566ce42a49ea6ac53d42eb36224c417622cd09530536f58585d22260bd425552d510b176225fc2e913779ab35ff2b)
(br 155
(k 7 9 0x1a3091a27aca45e9aaff0d53f464c56921ff295e9eb0b05bb3642648a995c443d99613d6e42ca9958bd1faa1ae45c99ab70ea52885294755eaa64214abd2a44e97a6a94ab30d55491f52adda232cb10ff96996b31aa5293a47d2d66adddf1d)
(br 91
(br 127
(k 6 10 0x2a490c448ea22d50d113abf09d3892a0e233a755d5cd3c2744ac8663238eaf48ea22324b08759ac757a2f5110755e9554994f96c764225a8fc75decd)
(k 7 10 0x1194445ea22b913b90a322f622cd424658a588853d2aaab3642354a5688a50a99aa1c3aa6c528834dd74849557b1d192274bd3362226a254b9294cebd09552b463b1f1aa47c6a9fb3b529728486ac650b668912e46590ed529432e9e1726ab2d0e4b5360b6d59da74354939da3e96b363aef))
(k 7 11 0x11d3354332c19aa585a72649213444a996bd8ecbc3392264833af45f9722e57aa932e3a26abd3445e9722f57ea93265e17a5c97e6732c3257a17a2f57e5cc75532f19a4a4b1355226484dae4bf2cc5999ccb8ebbece870b1324f58e87ac6488b240eaa99ac757a334f590864c4414b190ea66cd57b1d8f9351ea42d9b21085952a1a6b1d33af5fe42485b34ff3243253a1fe49992bf66c75dea7)))))
(br 84
(k 7 9 0x93629ab2d3f47e9aa88911354ce968c525ad584a448882c6124b5ff1162cac688873468e0eb477793512665b4424d3aef7e8959a21729377a74959a20675ca4ddf0909bd9d2695b054a166b71266588719d66d106759bbdab1d)
(br 102
(k 7 11 0x325074dae446526b717e12b1d26d72ef09d8890716f0b20eff20e41dfe2de16a52325b91983b541426916e83b568f114193526b0b13a85c45221dcb726a2aeff77cb452852d5d479a9df098e9112235109588cfd92b3)
(br 96
(k 5 8 0x3fc3fd4b1d10b83a6c5c94a4dbbc5287aaacb70ce425561ccb74ed064da963ad1)
(k 7 11 0x7aa3b2b2224759247656b92dc23a9b58891c544845919295499371d5cbbc8e8f54754a42428f0794bd4ff167648c932e8f1d55b447a8ff20e41da2f59484ee53153f427667a0bd54a22b3b424ff2564a68ef5588f51093fd8a102672ba692c5eb4788841e76849ea51d077fa0daa0a577d5c7fcdc295a219ddf472de3ab3)))))))))))
(br 133
(br 81
(br 94
(br 98
(br 100
(k 6 9 0x6910534cc44f54553bfc0d33734517428a72633546abc41a0a9a8836883ccc4a7cdc2f90534c9d16a51063c841c5d374584dd17a59ac19d171ecc51af5)
(br 135
(k 6 9 0x1a25bcc4af1063e8959e5165053168a94166466a73d53bfc2468395939079adcc60a2dd119ec24505313484ae72a0c1432e568bcc4e225c8d1f56248c599532869bc5d2b41a94f2f5)
(br 128
(k 6 9 0x9aa2c4d4eb31095988fa5babc41d1652c54cc4a5a4e7d9ab0c30ca59f66aff09a9f48b54a949186d4d957958a645c5fc9d5309)
(br 149
(k 6 10 0x10e28b094b89721252ce4cb33ccc20d45578974ed45619230d7370f29720dea0d6779969711e1d4d73710f232768384d5c9a8618fb5b25498a724a8d2a5828f58893d047ac479adcd61327)
(k 7 13 0x7acdca5a66ff13b5281a666a57ac5c8b8792754e45834a95a327094a328bb0d273e893a3e711e5ea4661226f0908b3bd867aa1275918459a24ebd43bcf3095b8951099ba3e4662e8317e45d067122e254b323cbf3389bd4c82c5d066952ce48b8fa6885f9c41f57e65aa5862c5ea2331703ecdee32784854b0c4d64e1a27d2a66f099187d0fac326b090fa38bd62229693a3e579358d93a711163eaa54a9f)))))
(br 176
(br 147
(br 128
(k 6 9 0x10d1ab3d27a08b64a1491a54a5a0c74648c9348fa1a54b0509929c26cd68b30e3a2556b23cc13e8328fa61b054b35)
(br 100
(k 6 10 0x1368b16665936990a522d664793641506d111e418955388b26495598f56599c3448b4d99a26ccd4c8829a4cd4e94abf29e4c6b64165717)
(br 149
(k 6 9 0x459829b1a23447d9babc658cb5f8659f4bf9bb0c41a6ecd12a9c90930d96ff03ecd5060c2ba9f4cd4ac4411d063aa7212a974dc8e91668a0d82a5)
(br 142
(k 6 10 0x28a91a6a30e7acb2468b9964d54e4d67b5b1232ccbf2f92a44523538274bebf2225ba6aa70c19ab2deb4f0a586aa654cbf282979ac7c1f48492eff0bf35adc41a96a61166b1863a9e66b37)
(k 7 12 0x86c1c1a4cd2957f370f54c9a2cb11e4d57e34452afd064153508f348989a4faf5658a0c8c68997354a89ba3c9520c84acc1f5eacb44458cd6e22a4bf2547ab2eaa9f0a13588b45d1e41cf5538a72853654d35658a15f8509234ac1ca492aada3c54cd65c4b74d6b6a707991acc689357ab2c3d8ea3493a52afcce137479662957e5f1a23eb2c8b9a2954f90d51468bd54108b8fa0f352a68bc150739)))))
(br 141
(k 7 11 0x404a74dcef14a29cef1930766c349d93b908a598bf49e83acc69e29e860a73abfc68c8ca57788f2cc80afcef12ac98b843c44c91651d62e1e5dea59bc748483262f378ec1413ec32966e12ebb7f93726ebb3266225464a9cef4dd9a097abbbca1c5c30e7a3acde3b35)
(br 153
(k 7 13 0x1e63a64cc516a72cd4312b2b07ad4e6261a324465613b3130c306626197c20cb3a98649fe52a5cc3959e63b37135669ea2ca0cf537ac8e624ad8707053b0e3a7a8274951d63a9b5b9074ac4ba62832caa6a6a750759b92a0ea9741c754a4c44192a255371d0ea50d3739bd593172123361a1e433c8c3cbfc4e8873cadc3a9658493a3ca963aef)
(br 165
(k 7 11 0x41c7cef1433be461a32340477ce44aa8a829eac98fa9c5f943538bf26c6b20e3e4e52323f3177adc4e5ea8289eb36423d4ef4164610564c7ca0c8e63072ca192a73455e2126b9d8d5106f58c8b71925290920dfe1f55f538ecdc64a722034f0d641c7d3913a3c8394f8ea41cdc8f94347e7210673294af9badc9cb263b17)
(br 171
(k 7 13 0x48419ddf1d2132b2565b068bbe3a908a7505098fa564e4c908fc75059ca948e9eb358ba0c0f2ef8ea421df1d13607953b0c9b8e9eb358b83ed153d0fa8bce45282a5df1d27e7b098f8c342656971098f9454d63229c9d1862dda2c114e61853d4cef9c9e4a9a225b8831f54b098ecdc5143c87a94a794c91d4ac9f3ecd69e1371d09786d1682689413d54506195c16121969f4ad8723)
(k 6 10 0x20f2b25630e0f230f53c895d14c124688a6b513e9a20f28f61cdc12f2b48dfe48482a8a4a93641c8e0e29d092fc20c9598c8c32d32194751f4a584a5e3e13b4d6423451f41d2b9ca0e2f63))))))
(br 33
(br 119
(k 7 13 0x9990e839f4d126b171a2b729e8b9a2544d145e0aa522e5b85bcccd1439572af3346d17236d152c74254ce438952fd2e1f45bc7666ff04dc8d1f3e9354cd4b8bb3421c97444b72963a45c95a948eade0a53c52666a5a9f1722e45c3aa5cfa20d4b579ac2427226e0335a584ae6b1741e662575f52eaec3)
(br 101
(k 7 10 0xd2f51ea7f9f4c312b3d4fa0fa84cad3661a5c3453a24664b451a4c9091068493220cc9205a2f53486326498902d1061848814c8c968cad3612e409a2204c76726a4c41e6474f7aa7c182754ba2225c68a1267409ff2b3e80fb511d66a9f27a2fc9a996021f53f67033cd5114b87f5fcad8727)
(br 131
(br 122
(k 7 10 0x296b30fa8f2fc1e51e5f88d11a3ca3c7d2fe925f24e918ce48e56136634ad76648c95f9c429f293e8c9a58690d182a625f26c948ea7d91a544aec648e9658c64d4e4e54eae0fb1fae95319ab32aa8b057b193560cae66267290bf230c2556524ec9da22aea5cd4b73262e83)
(br 102
(k 6 10 0xbf1191fcea509663257e711024f5552fcea42c0452cca51460cd44ed566683252459114d523a787eaaa8399a2e95)
(k 7 12 0x418690d34f80a2c80a64809f4254755ba462468b4cc64c5e0a404a5b0464c6e6b311393888ba48990d28b4192a5144d92a5f906576028b0be992ba4069e7d9abfc2547d3443ea2e6899305a5840881aea2d171fa9a93593a62d141abc3febe1f47111e515424dd26464cd2b5f8a4c1455e465fcd602c3)))
(br 143
(br 65
(k 6 10 0x1eb572a7270575ba2c9ea6a52d5749e821ea4722d2b27eba55c2dec75da2a6455e0a28b6355e5628aa516ea1a9c24474f5a58a526d093d6af17)
(k 7 12 0x2844acfa52a3c3e87d52afc52c424d1abc8d1e0ea6522e8d4d90f575051ad425f0f550891a1e50a1cb745d36127959f51747834c9d7e710a51f51e2dd170abcad173ea5d361d485334429a442a957f010d19387d294b79187d4b9172464b9f49192ea54790f192472dc64c5c404d68ba5d3695))
(br 95
(k 6 12 0x95bfc22c839988b87adc23335a585b94b1d1d452a0cc99990f958d529452c74cd14b8e99287bd6862028d9fe9f1726220e1a1eb1d27e9e4f6024d420d3e30e1b672023d93e3aa225b94552d3e9327)
(br 89
(k 6 9 0x29f272028e9eaa191da782563b4f93d2c998275a33b276f52be2e1ea80cae4e8311d6892123ad15b91d4c4f58b8296eeaba1c6494b179586494b171026703ca966240a1ecf0f)
(br 149
(k 7 12 0x11712711782c3c979c92723a474921e23a2e0c2c14ba548789a94b4f93884a5d23abc042564e9187d254618fa30d09abc052e8f19a849ea23a222730552ace14a91c26ae7f95554455e12424d17ad244d613019385264e7d24eab92e9b2bc9895e41612434477aa0455e3a579eac905f9989cc161e21b515549ad254d93882ce49f13b0daba962e83)
(k 7 11 0x998993448b24690a3a7a8851d4f59892f678788ea629cc3c474f54c4ae8323a9710f809064723a474f54c5063261e5f8b88b45c8b92a16e52c5cbf1d2ec0bac8e932745882a941f583350755294358e6a978bc069e9b))))))))
(br 189
(br 95
(br 147
(k 7 10 0x1fa691354f93580b0c3288340502cd09ca05064f834a0592f509aa7c756189f4e4c97a89c87d30d3e25d9329529e44453532d864f5552b735669351ac7f52c6c20c697a8ada2c7f20d9a1fc8352a749a8adce5064d53e4d60309)
(k 7 11 0x22c7d1923e86b8b93aa511f9c88b64bd43287f4082fa2c831fd3acd1018bb0c47e0309212669fe26a8b32c41d179acacea45c5296e5f418a533593331fe4ec9dc5c9dcdc9a9fe9752864a142394e7b26a4d60e53a2c7fac6976690d4d49ba7c3fc05871b))
(br 65
(br 147
(k 7 10 0xaf33466a130121a82860904659a9f45796b5559a17c47116c1528a4aaf35416132b04c8faa599c1c2a71f2a73713383d2484d6c58e8299a132b3e92b8bbd4276812dd5e27b058489d45c919027d7a88ec244d5055560e1f66f292754ad1)
(k 7 12 0x157304d51359ba3e4762e21d17959332663f499cd62f3b838a8c1486cec4ec75a2a51164ce564d632305de232a78f86093b3383b3414b5122c23b04fa10e9d22daa2c652d16609f60e55d4b3563e13747e3a64d2c4a53183cce2ef50a72de3e08e439f5010be43b566e2dc9b95795cd4ab90268a962f090f5538355ea8ca9c294812396ed19b8a71297aa76d18389bb447aa9e2eaf))
(br 101
(k 7 10 0x1eb113febe1ea84a224e5314adff5f6aa1c4450e3248e1e46aa7482a7a7ac24b7271523fcd2204889e41d49f93c24ff3e91d4ac1f66a9f6187abfc7ac448da565d8bb3ccd484a3a444ea5db550f370fa0f27d13e60c9dea4ad110590b6751826593cd58697)
(br 89
(k 6 10 0x1074dd5e3da641fd5ed10a78e8d122d4a29c8b6693784895a7b2741c264d14fa3a64cdd5e5110e264a10be4aa6e26a88cdd0e5b9e63a10f375db54838a75784ee970725683c9d164ae1301)
(br 83
(k 7 13 0x4246199b072469a99a4d6135b1aa618c1668d54d53d8494c42535359aaf511a3c92e1cc871e4a6334d64dc97258a7d2c8488730cf3371823ca5cea25d3714d1913735bd5fe1824e9163ccdd6e0f3373bd1f464ad87522c7935bd422daad191c744266e3569e2bccd8382052f4f08584d5ca7010956693712935d2deac9)
(br 71
(k 7 12 0x9712a30e47072aeef079344c3ab8f5476663f53530d1d8d95784cdc14a618c97acde2e22ef522e68a9480b0e0e4b9ac609074584ba331d8b88bc75a209f4066b2745e1213e46d09304793463a80cdd0761d6c3549384b16d2e7d7f84e9831d09760cd54a544d505b11c97609f49bc5dea45c429379a9e47aa6ac16184d6ae870d54048f2745e132b)
(k 7 11 0x9f09bca66a17729829297ac1c8ebbc0ea7d4b8c32ec6199b01838cd30c84cac61a126b77a842bc809a32745c8e5b89391a7d4b92b4c457c140faf51821d636a513acd3f9014594ca583a9f501a78a53d5a28b9ae0e4740f2978ebfc1f68a8eb35de95)))))))
(br 20
(br 202
(br 78
(k 6 9 0x5285bd041a647397ac1448dea6694b0d0af34955254d566c84828b748d397a8b79ec2422cd2438d54d86aa65fe21ea72cc9b2fd6e20b171ea82afd4a45d9331)
(br 58
(k 6 10 0x4abd4cd30c7a94a29535619e47a99a3fccd272f519a538b17ac9cd61ea5f8a94dbf66226c9aafd868b10a29d9a7e8cd868a50a7aab366b1b136a28659966a26aa17a89f1579ab2e7b09)
(k 7 12 0x3e8344970f0d28320a88a6a9f15e4d59ac9428cd1f457a7c694a9843d5453c8186bf3ca64ca19c7aa64a93684ae22f5414d512746d3e5dcd4fa17e6594f0f15e84a0c4266a3fa7c4d99a3455ec942cf41ea6ac443051b5dcd4fa27d0ab109eb54fa304691947d529310af98c145ae4e57853b363684cf484cd50b01)))
(br 132
(k 7 11 0x938818b923808cb2fe1e26ebb43c20c7d87aaf2ba2b544dd1f48e1e20c43c8ca5a99de4e62e22e43c3d27106a2a7b5795c1427327a4891a9ccb23e93a6c43c8340b56a624745041a068ad5959314ae2ef50ea0fb3745d3e49c4b82b9851741d5e5655cadada23ca5abc9e0335)
(br 122
(br 78
(k 6 8 0xa0ccd27267192a6a0841a2cd1b8a573924693a568bc14a4841d2c91ccd27a990749e561373349e2f31)
(k 7 11 0x21e4693acc87a7c87c5c25cc64f895107271969795d8c5397e2ab17419922fc8ba0c8bb26962fc09e3ea0672833264e23e4dadc8723ea723298c5e1e8b13e2cca7878816491f4ac98c5d06af12a3c90234506136b72728746443d171f1334189b32c834389532d2f2ba1847d2741c34588b141cd4fa2630f3262ec1))
(br 102
(k 7 13 0x4353d5347ea1a2742fca79ea149590d9440932649de809425388b46c1d4852560f2112b177e88586d5490a322fca720c53d4d2b3bc41a2e7ad5093a0e7249ca764864a9ec643464907211072b57830a558345127b193e648bf1365f94ec93a89f2aa758d895a558335)
(br 82
(k 5 8 0xc32635345c808ea117458fc346084da2e024ec1410799a4e8b1365fc6cea1863eb060335)
(br 87
(k 5 9 0x3544350a4a9aa829a47d0836a9272570f82cc429e1e21ea74189929d9345)
(k 7 12 0x2aa6a939829a422e0a7d246648c960d145ba0e8b92332666325011933919280c8e4e48cfd87923355358d89aa8ab299495608d510f4590f8bc153b3108b3487598899d96424f5114641a53b3110e20d0f45d15aa22c809f44ae8a3ecce6aff10a3546ac8cff349054d4fa49d1b1d505093cd6023abf4859886597e9f20b2b22c5db068ac3)))))))
(br 145
(k 7 12 0xcb26c93a0e23ac14d9ea2ce83bbe66203534ac1e51e65a7c4392eefa79f42cca7a6d6e93a2c458f23e88526c4ebd4d220d0e18c26e636729e4c63e8b26a8e99a4dbbceaa70d2528878ea4e26261275ead1256808368cb352150e23ccb4f90732d2b3bceac307ac9eb649c98d9d96297318f89ca8a9ad5e5709)
(br 154
(k 7 14 0x3d4fa4a99c753254e27d17598c911e4a8fa9f23675838668eb1b0eb1777d2c959194adde4ce0e55e3e41d2b4cc95c243e8ca4292b30b464e202309ec47d2b1ca02a52c41cdea49d4a4d9d62e8303ac5c8bd3d4e22e832565646cb3ccc26e3626e2e4265757779090fa264c33287d30ceb2765a5c368c927d0a3286694ac924e9fa88c90ca9f30a022a45298679127ad91fb1c6ceabf)
(br 100
(k 7 9 0x20c8ba6c4d90665995050f2368f51374532a646893249d168088f38898c5d274ac8bc7d06a513a3d507a588bbd43c906a53363e2028ba2c9d4da542548ea63534ad322fc9741e6668939263052565f9394dc762e85)
(br 91
(k 6 9 0x4c443e633b0b3a7a0f3320e22d7e42567270a7459074a8f541d068487b0da30a0c754dc5c2131947666ef0359e52a45a1e5f94b45c52a2d071f)
(br 136
(k 5 9 0x1f53e459df1f10e83cec3d6925161b272ce83ccc9397e87893d047aa7b094cd072b)
(k 7 12 0x13917641d4c45e6299a4e95d348791f4ad3e5d91f41d049ca63650f2389de5f83c8e33141a7484986288f54368275014e2e619c4699c91b47d2b49e830103ad967a8c829ddf398f8c322c2a71b52d333aa9c9d8bb43e623567a80a66424e4b3aa6cb9389532d07212979594f14e4b8952888fc9c3c8a2a725cea32d4f4cd4cab9398da66ef4ae3aff)))))))))))
(br 102
(br 119
(k 6 9 0xc509f1be3684acc2348525461d5e3a2528d1768117646903579a880aaeb3202bf6aa842549d4249cd2d6e4d440ca4a5608954244aa65771f)
(br 89
(br 122
(k 5 8 0x12b10f8ba34468ff4191750b5414e8b99c94a2d2a45d1ac921e4886f21f174a93324e8b4250681)
(br 136
(k 5 7 0x29d0708553cf45da3a2949ba0e9564cd42963a103375d9930d127458a1206132b)
(k 7 11 0x1330d524ea5908c92961a8b1aa23b4b23a809bd4b174249990721d1649d35848d54d4a523a9ab262e09f8b935538de45d931b23a4ae6b09aba144a845a128dcd51a1374ae13354091b26e93a2c3fcd29aa9c9ac5daaa110a4a9173fc4193e95cd51a1fe9aa9d176a8854d480b544d62e954088b12b2266b0910f3288137c5d4a22f3511622c898ba9592af)))
(br 74
(k 7 12 0x578fb1f29e2655f071275784fa648b8f9113144d51aaf5381174594a6b1f28b11222af83c84889113254e15f19192a79b864b04b71272396e8315e5b92e9b0ea64a9e3e0ea4088199cd45dc445391199b260f0d08399c434fa9d5d875204a13d5821068122c4da0e9957cac4ecf58398a2af1f25264a1ef55b8a113564bd58215625735839ac37a1e9b06f46a9d5f17)
(br 79
(k 6 8 0x2366a8888952c1c4d5110d2a595a0c324a58090610252c0462a0e3e49c830c59acde2249c9acdc1033593a0deabf)
(br 69
(k 7 12 0x62893ac6834056f1f222578af50848c458b07256ada024d63e88840ca5354460e067b1a031f4456ebf091326220eab711ac502757f3d3ab263e1928d57a9c3166a29852b14d62bc64bd43797c2be97014d8216aa26c753526aa147c9a82fca592f55f8b711a3acd47ab254f171428e8ea4083aa6c8326e41afd322fc7aa244d94e9d6494b0d)
(k 5 6 0x1773510680a6c3051b9bafc4055e1d4c916e57c053626b3b47c84bd57f17))))))
(br 98
(br 126
(k 6 10 0x57a942bd4ac9045a45924a441c6545abd4b2102bb3934ced4a295862c4358894188959a9426c9f2ce76c957864ca5eb1726249d5e20e20e2e93abc44bd592d1)
(br 78
(k 7 12 0x11b4ac4ae12ef13e599de688af8a8d17aa344f96688841acd5e27cb309120c5f9069f8b9675d22a98b45eaa509bc261e0b384c3c7aa2e5614a98bd45c4695992aaf8b88fc25df05052cec44bd62e4ad2a20c45dea526127959888bfdde47c49d0f3794aaf25218662f568b544893e26c53abda24c445cac26ca59d95f1715ed18aa0ac9)
(br 70
(br 122
(k 6 11 0x43c3254f4f26a294c98ba7c8794e4592729d5e84898b2498c3e2eb323e41e664161e14ed59382932382c3cc93c861a72711869897c8f127839ac8321e9ca9cce4148bcd612d1)
(br 87
(k 6 10 0x26b391359c93580a6ca72728308bb25014d94e41c8421ea726c838b841d76569526a49d3745d0630d969f26a454a5cd66223295cdc20e6a455924e4df1710e8b94f0fae92743e0ab3)
(k 7 11 0x22d09598b7325a33d12a4f91b22d0959c543253b3fe3622c9f3464e27c4d9314254ed1034d6612ef9e90f1a3271de6893f0982c7c2ccd14d8b37f89127d861667793f4f4acac8a28bb461226cc313f098a877a9c8b1dec311b93986d10b3346b3099ea142ce4e236b33bdfe3bd86cb)))
(br 62
(k 7 12 0x754043a92710941cdc57c1d62106af52a7c3d4aeabcaec25621eb5d2bd4a2ba52a0b1f44458b2d5210757a9457b552b2b0d513e2555ea58a84f92aaf82858a14106a54a8ab20d3eaf9a8588eb3510687a9458887d754a9f7ac5c84935ab9aa3fc82c263e236ff27a9aa0b09658c327a95c2622ef06f5791f3d441abdaa13f1547c8393741abc20e569c92b10f0faebd54ad1)
(k 7 12 0x25220e95a962a22e68916a54263e236c309bcd5622cdab0965822e8b9a912c9112d51a221c8321e8b9588326687a2e2ea57a852c54618a530d171107961b2c8b9a23444450534a2d221e48ba4e87a6e45d068b0838bb054af5a68911de829a421253c4484b2d524244ae1311779d432e1229ccb54888997095988fa571121cff12b84916c377ac4459a27f848a2cd17ab267a6d)))))
(br 106
(br 119
(k 7 10 0x4eafd1f32c2327d0fb352324ae233d58888a9d7e222a74cd6eff09c99d42888a132e6625667abb0c4f53712e9bb2e3622ea509929e7d33a2e46d4eb114a284cec3122284a5344f205937a6c894eadeaf1d)
(br 104
(br 142
(k 6 12 0x2dc5ba84274a55994e13a52acc839babc2fcfa26e919b5320d2489125f17f3726e835289badd2a5649bd745fa2e1676745e1f314ebd429d7e2556f1f1274c90e194439f66a30e462bd0f46cdecb)
(k 7 11 0x2bcc3041a942464ecba69297a9b49590e43e6e2064e256cb6185290f4ac9a2648165c9c48907175f87acdd767d109418a527a98bd61e29c7ace47ac3d6e24465cad868d12b2570f408a50a52061e26e8141abc938538592fcc61ef559849d3648a04a506f24e87a066294bd57e25291bd5769d))
(br 89
(br 78
(k 6 8 0x1392ec21ea77fa4f210aea94af9b8529eb4f197331028aa0a8ec264f2b04ac753643d1d23a855289b1068ec649ba732b579314acaea631d2569d93b8e94398c3deb17)
(k 7 11 0x132f512b4cabc11b658d35d7f94a5748544458932cb8495d20495a65ea6d13b3d4f2538b70d2a529eaec4493bd516142a74de3629ca52ba49d352969e995785794b3713b32e4e264a5abcae121ea57cd47aadc36aba4ed0a1e5ea57a962f1d22e424af21257a0e56236ff12b93a2eaf426022948babc95c248bbd61e8d))
(k 7 13 0x1092be9a4ec57a866a7d1369d04ebd54e1b49d4dadc4d8a153b0c52848c24fa2949b24498bd53abf16e538a113648a757e2129da3ca72769b2528e8539067d9abd4c30f54dadc4ed3a4754223aa11029d7aafe2e8b0999587d2657629c26d5e2851f23e4dabe3a43c94c75eb175ba542ed1e12b1d4d884c3c8ba3e889112856e445871d538912371d1371372b8ec249e893a6e638e8971126795b0d96a9))))
(br 122
(br 104
(br 82
(k 7 11 0x43443506af20e4d93720e9ba2c2be6f1741adc9188f55a724f84ea6e1e0d238a6c38a6e8f8e89cc1c9ca3b3710da891d8a8aca053b2b41b0495a6e4e49f83b0c52c33c9c33c3eb656c21f17ada4411b514262e692f91d4ac34867adc9c9d95e2a2849a6562124e97eb7170fe34c1d06b31398f8c98b91713b378e864c5464a3b3706915d071799898a7445d071d878136734d4741a6a30d2764ebf)
(k 7 10 0x8e906a12149196e950fa18257bf52a106b32fabf4ea044d4f25785bc752a4a457cd50a2cb310b1a06cb291168793352ca59bcbe91c753a99084a0c8ea630f8b84ad398399d8621e8b4245399d6e8d15e5f893abdfa11f1e62e50c675d88b5bc752a1514c4f31711633add1ac9))
(br 100
(k 7 10 0x5fc9c11660c752b2b17e3f60e4d54952843d2745c752a15f0746acc998af3388b52899d0c8fa6629eb39399c9994ec122d2b0d15b5984fafca8accaf7e893afc419368b0da868af268abc346d41acd4a22515166478ab3c86d4591560c742acc199a2b0d4a845adc4351661c4ecd74b2630f3cacc598a740abd1b17)
(br 96
(k 7 12 0x11d20a449d44193ab11374751e4d46d41a944788ad349b3e93a1f49d2fca787a04275624d53913982a75022829ca0c4d92741a2d4b0d2466597e2062e1867120c4dd278bafd4a9f093a82566672b06f25d1e2b28f4dd433f4b741c5e3a4341d4fa7ecd5021030d22a4d541869158ecac2830d95a1e1c4798ec5d4a95)
(k 7 11 0x4cd2719620ccbb18cb4e92757cac0fb6311b092bc9d4189bc3d4f170b1a0d1e5388f29e9e2144dca7ae9f48e8832ae6afd4485264e9ba3ca71372c7079986745e4e8386a2c84a2e0fb2745d0627455d0f9b90d1414248f3512b56c8e83939f5969f0ca0d28b4250645c879068b4250a43c49e5687a2c48c251a2dd070cf272921bcbe2948141c5d3ab3))))
(br 126
(br 104
(k 6 8 0x17e29291649868510f829059390516e958ec7c87843cde3a619050c19aa3460a04c993b2c49d9222e93a3ac94e9054752aaf)
(k 7 11 0x23693c3452c5c52a1a9b22eb3040a144ea6e2eaf13646d4e4f845a961a0a5a5c762f1f0855993e1872786b2c24e7d30d96196c34f9272028f95ea58684054a9b23b1f14a4752aaf8bb048f8bf2cccb9388b13545c7ccb21a47e2e9d11759a15362fc42acdfe474651666594f1522e9d09949d0759a2e8557845e3e4da2c8ba9229f1711232cdd0757acd4ac9))
(br 130
(br 104
(k 6 9 0x7d0c98f99657c746588721e9b6091d24448a856e0ab958a748a849593ecb61a34ab90d0c12fa6e348b7304bf26c763e2924aa0e6b24e838abc766e832cd5ea5)
(br 100
(k 5 6 0x4749d19632e3a45d3a9b22eaf0af8b88b92786c7d16a5)
(k 7 10 0xcb2bc57a44578af47d23270ef6595e2bd6f1d22e59a3e2ce5655c95a851f77c241f61a8b8ef29f23166b78e8b310e3396eef0819591f4dc5e129d12b8b966838ef10995c5eae43445c74a2c263e57a943bc8b4d819ddec350845a6d5e1bc49e564d53e55ddec3658869de9b11f8b855c679ec7ddf094e886a3aaf4a8ef45c54a2e77c249390f4051d435361452a8b2bd4ac1)))
(br 134
(br 82
(k 7 13 0x9f116830959bd1e27d7e20d014db042028ac6d66459156889d4562ec905ba2d3622c41c5d66b1079274c1ab84f97664c1e36304c93464f1f0672748e2648b64c444ea366191620e2e46c8b10717598bf30da28520e27c89192224858f9ada220455e0e9ba4ed1419272af1710620e2e46e6e4dc8393b4566af)
(k 6 8 0x45ceab122ac91a249c4d94f1564abc3bd62196af648ea3bd0b1d0cb0f2a293a691971d6483ea055e95))
(br 138
(k 7 12 0x47424e7d6591d425662cc5b9029b8b8cb445372232b0cb2cc75deb108b4d95e9589da6c53abe2ec9057ca50226c20ea1a6f174194eaf64b4427e561930718258cae2e060a0d03174d92a20c45a2ec959841d3445d66609435bc747d688ef45cb3149779f413566c918613ebf3253ad1428418cab311d1f4d2ef08dc756645b262245c27cfa27d0723b3741b44a7a0e20d1d68acd5ea5)
(k 7 13 0xb1ae90a57a3f170ad96caea0d0147e2e9b26e8b9176098645d7e9f0c18f825e3f014d87d5faa42ba8bb063e57a5449e42ae8b18b88dcdd2723757109aba6243d3b8dc5d0a2126b26f1b8895d53c4dd124dccb1757acc889098fbbc5b9094493726317576ca2ba2de973108d255828ba4e5b9acef8f88925493a6e830838ba4e9bacd5ed1))))))))))
(br 93
(br 94
(br 97
(br 77
(k 7 9 0x12314a83135295064c50991cbc91852a0ca7a57232aa37570b641a7e8725eab8c10ba1f8a129cfe864c53f30460aaf2b1168d9834fa4a02970da8d929a2a4229f354041b666a2d243b94545a8646102c12d8b184f99a2c5be8a204a599923abb050707)
(k 7 12 0x918f5514ef07459374052e25c26a553b93533d5c4151d0ab3526a67abbbc3b9434bd2e1519a8f27715eaf3707aa77353689a9e4949636326ac10a59a9ea6799a4205a9a9e48b19c8ca46949299ab068b0741a841b4ca0ea975896f25c959de908efa299c5160a19452d37409566a4dc717a92491937a593720e9ba02559a9b5428f))
(br 104
(br 122
(k 7 9 0x1545bc753510e9b96f3d0d220cff312ae998db2923e4ce5221c8e93394a0dfe20c60a1e469d08f17e6e2dd2b0be7fcdc9aa530741a84988fd43e3e20d3710e20e6eff32450d06b78e855d067f4ce524cc98c3c9abf498a764695)
(k 7 10 0x1aa9d2542da1c0b655408ea4aadc4d93535566274954187726c83a6eb3040b553a830e64d4b741a5662af2ae43a6e2544ea1e4613a95648479062bd2a992843a830a0d2a9b5bc749892a2849d1d420d0e48c835ba6e958e8950f24a43ed44aa99137107073ea866a095a0d5e9508341c8759a644deda90a62106878ea75aaff10f5b84dc143ecd54214d9bb553b09))
(br 132
(br 89
(k 5 7 0x92204a5284fe32e1f6720a9a83294d4a1e432a65ab37)
(br 101
(k 6 8 0x21c4d90f4e8b74c9cc9fa6e26cfe1fe4dcae1e8312fb19353d67e46d3f3f8829497aa6e1e27eb72df37a2c8c4d93a2750e1aa9d2866e20a7a89b6aa752e20a6aa7499284828ea6aa6d6f33)
(k 7 9 0x4ac29cdc25e66ef12e8f8b7778ff1eb3b9ba0c4acef1427f58d062a32b1353d4fe4fe8b379184adaa28aa6a85eb370fa2dce6ef99a3c4bd3377843e3f491234d65e8325e99bbece5250114954e1f1f28a1d51d99bbd6e9b)))
(br 76
(br 89
(k 6 9 0x41bd41ccae3f4835287b57cdc20dfe19ca58ce8b5293622d5f070f58791b22c671eaa29848d9b4514fd43cbe553287f88dcde3a7a9b47ac3cf287)
(br 65
(k 7 12 0x9fadc27f4509f9852b1d5ba6c41e8a26d077e92b4cc2a93b0d13683bf67615c9721c1e49d9ba561373377d5c9ba3e77ade3aa51fa4dd2b41c7e97477a6e7321e4396ecbae8d523aef4ac22e6a91c1e66ff0d24acce8392105f3cc65075b8971ff371337fac707509070c2b74db342766e2760e4dea610f5bc7c27639d0c8f2b96f37266ae9fb07459332224ec3e5621e8725cb70517fcde7ef5)
(k 7 11 0x95916a5334f53bc22e464cca61335299a7f26e7377a544ae462572309accdde737f85153e45a7e95c8c45a7e95ccdea8f2464fd6e1cdfe4cd0f10e4b96f3f7ab2c32c32caa8d99646116435358dc8e0e0b691a049fa1c3292a80a2c144e2a199621f3f80933779cd6e9b)))
(br 69
(br 89
(k 6 10 0x142f58794a43d9c29452cd452c86962627aa6cff136529ea3892b4f91899bfcaf41c1c2bccd21d2a26acd5088dd2c3ccd450d019a94d4b37)
(br 77
(k 7 11 0x7a8c998c8c1c6626a8476bb3f43e868314387a468723e9786d4bd1f43e864cd1f50d6753e924bcb1a5e8dc7c99d3c304c243cfd3488fbd51d24d0d2a14ca7bf60297242999310e24ad165e3d51d879231074b43ca992143e86256035d8f899a5d23a7adc9987acd51b2632151420b313d693332864650c98a4291d2c48d5d7ed8cb7871278b114ac13fccd0707)
(k 7 11 0x732669729f2307991c1c3fc3fa6691b342533799a46f583a843fd2e3d4c114a9d9fe539b8af5b858d141e54a58d2d213f4529ff3383841ebb3b1079db3450d3b9b89acce0ef513583bfd42832461633709d2c507079987ea0c52d3fa7c8c4dd0758ccdea8f)))
(br 62
(br 153
(k 6 10 0x2abd4ff2a4608f23bd2e41a946585383866891a53637a9357fc1d061deff4ba848d85b20d0e14d2e48d1b1ea9ab060e9b)
(k 7 10 0x145958cd2bcee2be0e1e41ee6e83162cb107077aa548f13f25e65d14388a665c3ece50c8ec7cefab8b1a0d2383a6c4d93f46d45a983fa5423a6c4da5e8621b1b12a6a84bcfdeb6904ad063a7a877284cb12e9b1ea8f9ad5c4b86741d2a27d1e2924ad5d074d87721c9765d16474f))
(k 7 10 0x20a6a89ba0dea59a7488a6a5b92b41dfe20c4dd0741ac44190eb37a88310643acd9a9507f895c1cbe837a83ba0e8366a848e87520e5ba0d4223a7aa5c2bc1c5ba1d3a20b313350220f232dc6590e3060e5ba0c778f5476ce5ba5d2a9b)))))))
(br 102
(br 89
(k 6 11 0xf31140a5440a749aa841a443a9e9bc44af529375083566f334e9bc254a54386946c2054a4ac4452abc52a866e0a19aa04d50d257a2219d42a583a2c6a8814d54b09)
(br 119
(k 7 10 0x17e9d27ca51069516e30d3e16f1d2ba99b253a1068b4cd0930d4a77019cb752a2c994a877099426a6b1add371f01de66848156526761cd5022662d90719d87354c8a1a0e3393284a0c9b92e83ccc55cee4a499cd52183883844cd6ae8333b0d4aa1)
(br 134
(br 95
(k 5 7 0x1423bcdc3bae48fa7e6313a528f5205328309d284a53b845c460e3d4a52866f33)
(br 77
(k 7 10 0x192f54444d565998a5619dc3d5114b87d30cef2b0833b87795cbc2dd5e202815085c9866f12f2f2dcef4f090ac68da5cb74581bcee7114cb7a08b74cc7c116b1a64c322333418529334ac44a128a99bd64707)
(k 7 11 0x3249ba944094a325720a2a532447d927d4ad3c50e3e5cd053326ec30afa28779faae294b712e5baaf412663e2222dd333b9ea57a54529024c8a520586a19ba0c51445cd53222c4cc41b0e6a81045b0d3320e6a9918645845a64acb0d06a5508c922c558e64d545919113f52141a64205426495188ccd2b07)))
(k 7 13 0x47cbf29e61c1c91987372ae20e9b9190126d8607764d1425d3748e9f3511f26cf59f89710752a0d23a2a2c1ea9b9190f41a649a9357a91d4d623334acac5c89b61822297a1a9e354a1b38af4454f5ba6c50a22bf0b7a285ba0d4a2fe6b1f0bf2e6224d4a550c1d16445571dc458774ae2257a6c50d2e0ea34a0d6e0ce834cc7c529aa576222871b107632bd3299c1d2b21))))
(br 106
(br 104
(br 78
(k 7 9 0x3fc9bc7447e3a26e8fa450f849dc12337849364ddfe5648123a8ca42ff43b2c50cee4d881658cb41ce6257571033709da062a90c1d061c4832628159abc10e9bc3e6243c4aa1ca788365d5c4aae3378e8439565d2ae6f48e52f5)
(k 6 11 0x23c9b0c39b909a49dc175664dabc4d8750ea328deb748b2c4196647caf3d56d20d0e2bcf58391f3d4af9b8af1668765a648284d652afae9ea2ac65906af1362bd9615ecb41ade3a95))
(br 89
(k 7 9 0xa9254a511d889967aa740baaf26f1d5489b937a7c74b38838387723aaf9bd754a106a53fcf54ea2c4dd4a19632e1f374ec2452836cad217f883c841950f0f578af0ff8e91d36a1d9621f1d2744a50e839b5ea99)
(k 7 10 0x20e30d5d3ba943fd7e29e83c45369d1164a54a26641a9487ac4fa087cc499c46baf54e84d92f231075d0998f99657d1465cce3a274958994d9971d90a543fca4a6f09478525867715e4c836d2587074d82dd378e85b4ec2596a9)))
(br 82
(br 134
(br 97
(k 6 9 0x12f2f5c9dc1c65e1dc2e4713bcbd2e9b3bc7789f916b9142c141cdc1b5061b5166088b5c87e8da8316d3707)
(br 76
(k 5 8 0x1ea9515eb31164e9071168392ea147c4bbd4dab9)
(br 69
(k 7 12 0x77a0f452e4609731f15d9d8de4b93b53d334bc8fa76a794c5999d924ec25e6b3353d72771072493741c9b92f4f5c93741d82a10b741d0659abc4deba25c41d06c1324da41dfa1dc974dc589351374160c1e66f5)
(k 7 11 0x20c3bae49b0891dcaf3d6aeb316614cb73b877284f59b93b0a67777ccc8f877d5d3747e3a16c514a6779d95e14c4bb05ea1de970bf3f92e7706d1de6717e7fa198c2ad2a4d9cc46c673b93723a78530a73b17e26e9e9b89d83c441fc8325d7260a8425e6e1829583bd6667d))))
(br 126
(k 5 9 0x3d4af22cc30338a67d22c83b0ceea90eea797e83a3f21116a489957907525eab3)
(br 142
(k 7 12 0x5ba6c4d97e61a7c223439082c4ee4da3f4309b91a664cd5e569511f5c84a8e2774d81de87375faa4878879dc67b38b95054f10e99ab85d26421d33572ae5315e50a6b1b9bacca2a664ccee029a2d2b6347ca14b8973388889550cde361066725d1f09b4b895339a44b8cea10298cec93e98677ab84aa0d6eef)
(k 7 11 0x9f2a4b30a161bbc14c88a669e4cc325175d9d833a8429ae5866d054ced165f9664843888b29ccc995c888cacef2ce129d20e222bf15f075484be2257aa48393b41a565614c41c6761a845c98711779f4458af3e814e1e99a74999f6622a419d2950bbd862bc27656599df4913b1f84c14454b13e86741c5320ec34f887ccd5d2645319c4aebb5741d66f5))))
(br 78
(br 122
(k 7 9 0x256954349593386c4443667051664761a991232550d82b045264643c446ba8eccd2a1dd075987d246fd1419195d88cce1ab104dc8cff4a93f0b641d5d963fc99aae23d572fd666e10f4ccbf591578ebfc48d2983aad32d1)
(br 130
(k 6 9 0x43c5c877a6d97331438f8b7a08acae49b21a26ddecb99c74919494ac50cdccb17e5265665c3d522b25099657cdd6616e911025bccddf09)
(br 138
(k 7 12 0x1214589532da2c909143c59a643b93141b25a2af24648c4ae9e99d65622924bdde95a434f888cb07745d3c0ea7786ccd92b9121a1a560bf1969ba1cfc4dcae662e4888fa950facba7888aa66e2dc9b2e5de3bc65c8c5789b65b25a31d1de6892b17188cdc23e6ecb2cc5896eef346660772dddeb13452309)
(k 6 10 0x649214cc50891a6711324ef4f3aae458992196d129e44666b93a88b4843a99258ccd2b1d0993264286832dfec90aab2cea106cb4ac75a2fd))))
(br 74
(br 126
(k 6 8 0x1050af9aa64c1083579967a91f32c3eabc58ca7a5e46f586ac43fc55906af3d66a2be0a106cb15e41cdc4595e55c7e3ad1)
(br 134
(br 92
(k 7 9 0x3d42ac9b459d4248c222cdab10ee1dd16c902ad16758886d1fc1b52e8b5883ba2d934f075828459d6225544bc6c3b9ea25e228b5882c4ee8b64ccc958557a90e29f3515f4122b511165795158caf2ad160e99)
(k 7 9 0x45c7c4bc449fb2cc11165b84ba2c5bb24ee265969b041d1562af08fa561f4a7a2e474505bd766e53e467f10e9189b4b8aea2d519b9615460f33589454fc12e5ba6e7e8b07f589f4838b13e9074dccd92f5))
(k 7 12 0x6588fbbd72574d1579f42568aa6592688c9099d7cab20d371970f95ac48ab44faf52568fa824ac77b2e6610f432871f0cb20d5f37167a1a3e9b92c43937233249ba3e2bc9ba1adda2162116b143acc25c588db415767e1632319299ab8aca2c4db24c113788aaeb199caca190e32eae2767fa0c8f27caf9b89b13f479964dc8c2be6e835bb45eb1d)))
(k 6 8 0x13641d3745ac49b833c8d9620f494dc91b2d929f0839969f2ad2241c1ee3a0a65f8287541cdd424a494b0caba0e8332c3fa7e57cdd32d1)))))))
(br 97
(br 87
(br 101
(k 7 9 0xd11622c5fa851521fb354f8474ee82aa5628d0810639aa35222569726a1bd62915484291144974123353e9fa811029085b07dab9242d8c6919aa353ec51424c82867e3bcf44b9221227746cac4283bcf5231d5488726e8323a991374f4ba3ea45a2d5)
(br 83
(br 72
(k 4 6 0x3eb54fd11ab31fa2c58a6aaa46294ad1)
(k 7 11 0xc529442aa2bd10750d0d5297acd0d526acd4349249ca1c5dfa314d52f4a1b364210ad52c462a044859a7ea1aa5121629fa86a345290a3e83c96c813fd1abd33ce44fd19152444a55e9a34f0d55497a68cdeae4dc2951268d6e362f4d121a5ed14669355e8d12254b2119a5e9a2fda1c74469aa7e83ba961a548cd12144a94485aa8d5983ea5c2da646a9fe484fd9aa357b01))
(br 89
(k 7 10 0x8328614b1da7a5757090d6e3a4888980848d2c17d4b5741c5c33a5619e9f271fa48852c04de09aa959a5ed5d07071394686697a9f4066a18a52c044ad4a8314a2958a5ea7e8a2a411d062f4cd4fa94fe47446b152337)
(br 131
(k 7 10 0x3d490a1aa5041a2e4254b5420e6a8b9112961a1ab0114a9a9aa8390b345e88b9589a93590a3602276770e28b4885b05fabaac126561153b8bf5717a52d166b374fb149583eb14a50b6bd0fa62bf53e354fd48885354bd21a455221f4bdaba9506d1)
(k 6 8 0x117b199c2a5aa66d5c1c501b18a697a4692480b36aec51fe9fa2e938c519a1258a9f2f4354bd294bed1ab866a7c2dc34124cd4f97ac517a2aed5508979fc8ed5d4a23ad548b466e83)))))
(br 75
(br 94
(br 101
(k 7 11 0x1d44fc6c9589aa7e37370835091d0fd3290940860bf66b01b387d21a2aa9496cfd9a99450a0d3e0fe591029a9d4549424b1054d5428395c9c102204eaa70eaa19c8a1959711fa629eb234449e865948651c98a20ceb354f967444b2cd4a10a19a9d63b3f)
(br 83
(k 7 13 0x13726f0d21a3c8cf2724256c90a3343398851561b3f286294a13366e4de4e0db372427ed0e7e45c294c5ad86d26b213f6873f3392713749d1b31dec770fd5044c643650fb35ad9213f6873f1fa5294f9ac5ceb39085a186d1f42650a46b34a18591246d4792788a464a54b67b1935214a5164508c652a0cf24fd1b2327922e18d1b55d439ab04eb1d11e33833d3e5e608529dd174dc8bd0e3701)
(br 95
(k 7 12 0x1394ad1d13495a3ab901ccbd3e23a6d3f56216c336436352a0c1e47d4f8ea2e4b14189f0fdb98b9ce42ad54b6831021b66b01978589426347895d24438ea40c043f5628333c9c958b11d66e4ad7210a0d2854581ff5520a16a23fceab10d23a99a104b9a8a95073326e5c8368f35b4dc758e95b0db374f8811024a54b4f4de031b)
(k 7 11 0x4dd0127eaba6e80b1497a66abae41e54a42562267510da8b5c855484239b5424ad3928b4349c5c943571625c8791550930543339ba0c22c75284b19c83a9e63a10d9194b1b8090930460cc43f8d26094999c5c368173352accc1566a6d8ba844d62eb195a3c22d1ba788f4ce564cc23cdb1d5c95711d7e850c86c699d0d060fe36a3c3a88b978248db630fac11fa8b47d3c8b87722d17a7c6e029b))))
(br 84
(k 6 9 0x46d055fa949a92b9e9fa245014ae0ac5256d511d5f89f4ad8a23a9b29dab112568ea8480a3a4ae0a13395c148120a756281767b3f5544888d98cac0e244cc4759fc75aacb)
(br 79
(k 6 8 0x31462ae4ab98a434cd3166e21a55e56a55ca0c40542444f56288da9572bf1354691220a24efd9aa357213546cfc46ae58acb)
(br 134
(k 7 12 0x53a042650a4ad0146ae4468419fc8d3f44bc95a6e8b4191b337aac44ac839f9018d8428a647895cccfd33cfc406931b3b841a029b23d162ca50d073f46c4051e1b5068b5c89b0b67ea0c8160a945289920480a9542cd)
(k 7 10 0x1aaa111e4053618a66cad06a508352ae4106f5588cd508b11721748d3f562f5162a19a8a1a0c8da6c8e8da1b4fda48fd1b5ea8f52846e6a8a9fac509b6689ca9dfa850455019a9f5aa66a847e84199c8f95bd50317)))))
(br 69
(br 102
(k 7 9 0x45d072647e932bf1225eacc4c848acc48afe2e1073383aac4d90719c8559937404ef3b92b06795acc95b162226433acd7aa5101839179f880c1e4e45c80c1c77cfc41c9cce15583a0c4060f1b101839015fc9cb610193c1c8395c80a7e77101529ea4a4891366aa299cda4d409b3533a949a8a590b5522a1)
(br 96
(k 7 11 0xcf333f495901869fa09dccd2741c34479371d4292b266404db0506795a7249e030d26e11f331b62f1d50a9426d622568326605741ccd1f370a0c36570752bd441d064f93728a107335166b075086d20245d3741d06a528a36a851e2032714341c5c38a4e8087aac4a515d2741c1d36bd)
(k 7 12 0x2eb144c8cea523ad50b16289599d4a6ad244acb141499b567a869fa136fd286a58ea1448846a448da871d6aa848e89126f1d6a89599c9993e5d0bb3d62c444de7e4cc93a7c93c060e0eb1d24e83a7c3f60e93c05364d49fa4e670ce3ac747ea22515213f66a9f0fe909fa93c057ebd)))
(br 63
(br 102
(k 5 7 0x5ea942147752897c9d7a9b12206742a225ec9d4ab3)
(k 7 12 0x771594763693b2c80819d1b48accbf4284748d3bcfc5f91b2765bf495a3a24f1d8882e5378ea031b3ba946591122f5b2b69baccef09ea6e779fa4ecb8eb54247570799acdc1accb276591b5f895c9c93c2495cfca7a3a1dd1780c6d36bd04dd2782a6a9f6589f4289b7a88e8a9809069b0854d8918831966b2765a7d7a12768a0c95886cad0a0ab20da32b7a895a4e835ea3c93a6d4ac1))
(br 57
(k 7 11 0x14a628c542a7c888fd4750a2b685264795ea9c4de3a80acc5589153b2c5984fa3a850f2bd5389165c9c5486897a8f52820d1ebd53886a94853d426a52cdd1e29426e5b8da154ebd4fb044d42953f11079428774f49f4caf54e202a51fa315029f053aad0a88a4566cd)
(k 7 9 0xab0d559a1c468852248d8e8c53548d1aaa148a9c298bdad82f6b7275f9353149aaf60e0eabd314a797f2765a7c142775593e5f89a8abcd5422149188a7c4685313e5b42af54e294a12245ebf485222528ab9aa4566cd))))))
(br 89
(br 87
(br 135
(br 139
(k 7 11 0xcd3549d2628da347e99a4a4f55e9314e5aa50e0a3d4256a6ad8f5356af2b1aa989eb43bea048a9ea2560a275a212a7aa359b5911553656334f51ea829ab3104e54c768664c7aa6273073988bd344a98ed0c3295721cacce089a18d12266f1d8da944dd4a0ca44a94c57e91d82839aae8d8a92b4c5eac9)
(br 104
(k 7 10 0x24ec9192fd20a24592c51591fe216b25d10f1d508acc7532d50a99b89bd751522686a50ce8a8f54c8f54754a2643fe6e7b23298a05aa9d26220daa7e89b829ea14e851aa9d1aa997f893a6c7e93182a14996488ed0c8e99d4abd)
(br 83
(k 7 12 0xf51933d26f1914332e6214a64b3512262414d5316535d20a62c267a4c5ea1028d2f45e94d4a58b5d08d6a94b098ccfc82a62316522349d2f4c59e8888ce65c9deb491194f4d5ad86697b450733b8a544c768721)
(k 7 12 0xc96297a152529ddab3704a67a95b54ee256d54388ea948eaf4329154a5315151d32ceed59ba64336423d532939054747720254a24459333d4ae6f412ae5264e31452b34bd0a529a9d8cb566e222c513d8894acd2ae204cebd1599c996a2b54a9c165709))))
(br 155
(br 126
(k 6 10 0x2558a68c1468a6468a2e41af43464e8bce4469322057a49d1b45d4b010bda28a54485ea2c5ea640e63717329a31d045d664e1bc8b0ca993442254a62a9eb622e42a4445a94fe4d41953253c9e8ac9)
(br 72
(k 5 8 0xa1abb4468c6c205a24d42ed742e88d9763ad152c546491d68c142953a42464a2d1ac5)
(k 7 11 0x12b3250108d8488d9eb144ae6acd2324265642602d51013254e68c345e94a668652bb43458cd2946a99a52c76022f4cd4f85ea642f4a58ea568b6489f404848a52f5172b324934519a5e8a96a845d42d52f4a580845c14cd354bd2ae1aa8b83a950626abd3345e93566c253e13ad513ebd2728eaae455394ae0e2853ea568868af4cd11b8b91611238c750d68a95927f)))
(br 131
(k 7 10 0xfd0a5274fe48a4e2849d1fa4ea4692d119a1fa956288946d4a958c52aed518afd1578bb36021faa52648da35926f13a7e97a5154e21aa5274bd6889dc5ca2a4ea70f527649c930d529aa13a529fb3b5eb46ae83049e0233633355149222c45cd4234bd3366b1722a3553a2757ad13f91132445a2ec522a4eb4522314a2916bd14580b546a89f9a8b2ce49f29b0152a2264b36434b)
(br 147
(k 7 12 0x314d52749929c6a8814eb444048313619d317a97e2e5353d4d45e99a6a9ea7f08d62a461217a830fd8d99620cce5f688fd089529073927b1d17a62889528f546b247e93d628677aa454f5b23620a9d2f4cda5899346e227a3d53d2853a7ed552219c33d7c6f9c8675cc7b21b1b32e3a14e7b27a86c6ccb13252d226764d3c658de0fe3152309196d122d072b)
(br 139
(k 7 9 0x19a8ec8419c33b269efd29e50e3a808a7a359295d5c14b1d326871b11d0eef5a1824d0eae830f59488cc74176ae48bd66a3351d122f5a7864b34649223244e9929194bd42f952908c9142a548c76874b)
(k 7 12 0x1a247026d3d4a9591b12a6732e3a809bc68a0caf8c94748e992404c9474de50d06fd2869c94f3463a80844a9434a35932110a2369650d06919fa9c6894e10e50ceed10cda1a9d0646c1aa52ce44c94a4ac74c933d3c40636771194867233602235923363aa73797f143379ddff57))))))
(br 102
(br 69
(br 147
(k 7 12 0x11d434488cf35236838a5339553542de3a86a5483a1aa53486746d0750cec4dcbf5b82fd079ca56a13385fadc2b94f07418a780894a549ea9d92bd0a753e1a6494d29f35436571117e418831aa4099e729589529d92f5)
(br 159
(k 7 12 0x404418ce7f14a912560ce6f0d550afd0e2fc3392264d3e2e4c51953c8c89523a80906a586919a29a56f3b142254b73c8bf26a91a84ce1dca19aaa719c4aadd06294d51fc8bc849d936fd808a70ba33a949564af412a48d3d5b5b9191368cd76ce284a529e95274919b8871ab37958a5255931107f3f67248a5616e9529d92f5)
(k 7 12 0x2ac4e92b111174dcef84c747f84ad7a88bfe6e3fd6e4a4284ba42a95551ff2b83a0c3493529542205ea4ae22910954466e4ec53bd62ec90a7648538aacd4a58bc7445cff5ea77012224ee2ec9908529425ec045293b5099c8894a4454ec93684094b013244dca764af5fa2948e9a452a6aa1445231b)))
(br 63
(k 7 11 0x13748442a2253deb2710a4ad4226d2b2fd7a4ac94a62c97a864a1464a545ea7e4ea942957afd12a4e94217a9d2869ad5262f587c5c185060859a9ea9564864a94911ea9510648a867e1a51106f1ed2af505b9852abd106a13c88e9ea5924445e1e419bd3b331378ea460a59bc74f58b8bd3d656135aba15110819aa844d51a6a902f51ea9aa56bd938d53d4bd1553d4d54e9645ba0e6709)
(br 57
(br 135
(k 6 10 0x26e85444f516714a4a97b379fccc4dd1910b3d09d9ec86227a8951554c53d3ca157aa72227a8a5354f55ec241199ba02a5354ee2e4a7255314dc8dbf50a136851aa8d10264a557a14e4acc5eb17)
(k 7 11 0xa54dc5c852c0502ab13a4a93752917489a455848aacc922a1219cc93789f252468df012469b8de12286c5ca755c7404d55c75358bb26ae852ae192478b84fa14953254e0f29f14ec99baf44e9374a93e0a58ea6aa748848a9d9311))
(k 6 9 0x3b8955e91d508fd429eb1724ea70bd50898a56d52f47aa053a4c52b52c242745ea5450a243d90f4f94f55a14529929aa462e0812f67a27e6b5784849d7a889e4891113d9568513552a454f1b))))
(br 78
(br 135
(br 122
(br 51
(k 7 11 0x2dd110daa524e88927a0a041cc8bad9965050245d414a93312745c450941692b12764247939840cc62e254a52729e97e56d510648c81a495d48ca5106812f92748c5dc25d2c434097ca522e539322ce81849ccf2bd059e67314acbe48cb395b50e2f312b71d3986aa82812964ed1)
(k 7 11 0x5b888d264f090b929c5c8e85f8b8cb93b4484899b38d5938a4d05095b81ecf2bd564d5539491154c6934323acb1316aa9d2768927454a0ab31d464a196e204b720cc62e731492e686938959ec4ee3a0baa598d0e2e5393f2329395b98c5c5e97258d256e8b))
(br 51
(k 6 7 0x2b6795ec149da62d51178ea126888162a445e8bd8c92b848d10e6bbaf6629395b11d8bd0c8acae76a5)
(br 57
(k 7 12 0x454c53547e88bac4d18a98a6a8a531498c5484c1692770a1c54fd3562e0a58bc7468cdc1fa6abfd0968cf6ae14b15416928524e5b82996f1d263058b87e91782cc47f8795296f1da191d4c519344a694d98c25aabd15d2963a5762a23a4867b5d425ab110d54c94e1aaff6890535612cb)
(k 7 13 0xb949cb70b7529055cd0449d3b2f453528fd45493c1573171375288ba6c65c9e0a295ab0922a5e9aa4554ad10912e48d8a64297aa58b888ae4a5141574d145c5ecc6869b111488fd5c8476ba354538bd0d4b3b1fa4ddaaff3b8445aaff538d52e4629a4455053bd244d8b93297ebd22a6a915408d5aec456e8b))))
(br 69
(br 72
(k 6 10 0x41482ac4a511a5894a34ceca10ab20cef254b98a88162c440aaac65288d260e2ca818b868c7453c8c830b15bafe7e3454910667107170d240afe4ef5)
(br 142
(k 7 12 0x2957a88cdc2e4bd5b86f232832ad4b1711733c6c22ea50b92a4de5597eb79d89b0fd3b94e20daaff13234a945fadd7a1cc9b10632ae477a943988952936d58882e4b2339066d16e2e62e7f262fd7acfc2fcd53494288852a0c675e8418ce6d083aaab612a67a79fc33bf5eb27)
(k 7 12 0x1314842962e2960e1ab217fccc2f4f52951e83c9c08bbf67707529ea20ef5355fe294f523e7e3d50793884a9e162fd9da4ea524ef533ce45c8ff9b841e92a52e48ac24ff20e17c67559073fd06f5998354d288964673d64f2b)))
(br 63
(k 7 14 0xb93d44d94a4acd57a8835cccc48820e4e8ea14215067e92b8aa3a475ab3b2568eaf54a27c959bd722566f0df277ac5c0d2659064f9378e92795ac62a2dd1b284cb82917163277a83ca942de3a95c149ca56f55e83d64e41ce51d6ac2449dea0914ad2794bd5023fcf55e9390de7fc75aa277154351d21a8523a40af4489074188193bd54ad1)
(k 7 12 0x4c5274ec9d93b86ce42fa7655c7449d627e8a54458a82a3a91091ae5094f88ac447e89bc462b3b4889bc449bcee3a215112f4f526e3f4f22134934517489053f51120ef50cebd0d1acb2d07552128b87ac8d17354f2378fd414bd3d4cb41ce44157a659ea4de764dd5b5bc764e73))))
(br 135
(k 7 12 0x5351113768a222caaac5d0b1d0da4690a2354265c145294108b438ce53cfc8ec5cd1428d165bf453445bf54a42884ac5964f622c514e68a1253488cf42bb110ba44a867e68c7446c250e4dc50d378ea14aec454ad5)
(br 142
(k 7 11 0x9510d889371be768511acb05b8cf3345c35596d19f842a949bb56127f055b549da54b2234952ad221428713f4dd4a6ac249d943171aa52b44fe25443b54888952ae76a533c6c12337529aa13643b5433a945c94afd428d5508b109aa527e908fe29d3799b56228b)
(k 6 9 0x13d4145fb148da4efd1a233a1a8282ed2486c44354ba4151a86cfc9e91a86c9d172b13b46d4a22ea59388522ea08eea57e93149e0a1fb1b0a57ea2d8b01))))))
(br 101
(br 87
(br 65
(k 6 10 0x2ae951ea1277aac47ab24c54f92710f58bd52a7d18b090a11fac94290520afd0b79b8d31d4a88ab253a21e7fcf47d0555767e4fe6f1d10f4fd378ea5421c81ab8819ba75aad1)
(br 57
(k 7 11 0xc53544a9821bc9929d622648d24253a75930d0a77ea1a909213f46a966a61329d06f589329523453b567e3542c58a29dab3f878c580aa43546aa74558de958e87ea0a8ea547a9029d11d4a853d0d3f4eb561e0858aa7592d1)
(k 7 9 0x7754a34aba1e9512b4a905549453d5378689f2a69e7d0c59a89154c24314d521e8ea35522548d3261aa724e24464bf50a3f4378d31d4a87e9438ab253a21e8ea848ea54958a18e87787a748fa6e13a879391d58d1b14f0fa1a45aad1)))
(br 75
(br 132
(br 94
(k 7 12 0xd253cfa4396c1a4752da6c9588ea8a7acfe9e1944fbd64e4aca2cfd36431353144ebd67e1eb494ac9b8794c8e93623b6723b3f3bc9acac862cf0f27f1d13d88a6b2b29ccc26cb627e9b8792b0b73520a26e6a7ac8d53938b71054d4f5b4c9c508f5939b49389b9f8a0c15454f6570fb18b71053ea8666831020eb351524cade3a4d6021dcb391db1cfe1e73)
(k 5 8 0x13ab9172c518aef03a90291cae0a21f050e6756288ea448e9cdaaa9))
(br 92
(k 7 10 0xfd4447ec744fc14415de4fb2410c53918e6bd12b4a821d1480cd57a43d8a828c525480a1e8d324df4121a435ea214428ab450ab350b79f93f87bd57a991068e88d275924ac446568e9930d4a8628fb051228ea35524144a93b1d18ac9779453d413b672dec71d1114d65616e9d8e9649196e3e89d4ca0c7ea3a293054753a3e8f54cb257b33)
(k 7 10 0x82b24d51aaef10f829aaa921e2de661933f0a639c3d4ebd16e4354e444d52028113f3e9d4409aa91548809534fcea509f43a9112043eb24e6a75ec9c5489d039cfd365ba55920c953a55820aad853599a844d54213a655ba64a1875284fa1cd4e9b5ec744f84aaacb70a740b061a1f487841cfd6e9919249c64cfd3526e46136c911d102c91d67f3539a9d7af5)))
(br 96
(k 7 9 0xab3d53702f4b32b4da1c474ef2f49f439010bd344eb1d17ac953c6c42450b442f613230bf20e57333f8b12a42f4d141a6c1ea4daf592a739c9c4754e31484c14f595899a6c4da9d7a1faff22a4ae0a9b15653bd5a30f)
(br 84
(br 57
(k 7 9 0x10926e0df095bc744dd1e5586a9fa910d5254df1d53c6c2dca78e88f17aa713a46adc910bd53c04b727109344ee132689dd3617a6acfc689dd6e2c429b090df1d9fb54889fe58902c5132428ff3caf54f0f)
(k 7 9 0x55c749f1355898a6aa443fca0a6f1d13f8e97b091362f53e4c8bd84c9e462f4939095ea6c8689d829054d57ab90ab212b75c9274dc7416f1d9f8b76aa46667f058b141d54ebd4d853a6c3f89fade66b9298ff14e91212688bd53a6cc70f))
(br 135
(k 6 9 0xab2dca712710584a0d729f0772dd36106bf35448d3e5bbd53220ab92469f0ee9b1364fc793bade123d49b1093d4f226d927353af426e2a454d51aa8ebd57e14ef526d7ad1)
(k 7 13 0xc968aac0aec44ee40bd61a425deb112b47612bd12a21d372fd7a325deb92dc5c92a8697a6884caf64643441af4d11722fc835ecae661625cc346aaf464b44e7270911a22f6231d3266621ab121a7793eb92f64621c9193eb12fc7faac7fa9cce43486a2226d92b917a136bd64a9c648a768aace71b))))))
(br 85
(br 87
(br 65
(k 7 10 0x1dd09344485163149568adc1bc5c9aab74a90212a4e9dda23d42dd2b1d4846a9ea9114a649639a8ab96e958e9357abf63e2c7571aa50d63829437ac3e571724221a90d5e82081326529abd54b8b90522af53547a9153f4d59dd5da307)
(br 57
(k 7 11 0x25e5bd8d0f1a24a97245e037319a62a3a4861e16eb9242c53560268d0c4295721e9919a908a97ec5d2a689ac848b925532688a92552e5b8b70c94e99a24a422de3f631aa3fa422e4cd8789535602204d164d0e2e9b066c5d2a68917344334d14aa044a97268cd53e45d21809170b94c8fa9f14a4eb459307)
(k 7 10 0x11755c0b9abd050912112afda1c5cd13bc7c849a21931b042bf60220482a3a5d879221f48564d0e2e9b21a43495a08809929cd2c4e59a98c6e2e24516325a2236954ac3e9a23466a9f24462972434fa68b26a707)))
(br 75
(br 77
(br 153
(k 6 8 0x84d24f5172668b13a84e99a773d5930d2225caa4648b923a66b250a4748ec348ecae221511e593172ae2a2c929cadea95)
(k 7 11 0x77b048b922b932443517a183e96f4f5050991d245ba026482563a73a1a4625486a9c5a4918e99b171de5492309b1c7c8499a334758e92233486bbc3354e3ea55931111147d9a4051d5483a992cd868254813250b438b915434d577c6c3368650dea0c9428218e7437ac5d2a44484c7d530f))
(br 57
(k 6 11 0x1098793e3fccd42602c5286b908d4f9524a9ac8e89529572192b9192ff23e88c258aef1722949d648669d46a94a4ac743e9fa66c049143e3e2740ef434ab3464bbc1433bb259b0d889eaa7)
(k 7 9 0x266f53345299ac5246998f51eb1722e84d5ec6b90a52543262eb999a3c52972668f519a334f564d3e1aa71223148eb254a05d244c9aba14628fa294c5a7c4572ef08fa9d9a47c8e99a11f337acad2a3f48fb1552286c920264b15deff)))
(br 135
(k 7 12 0x12b23ed10f54265647c7fafda21fe528809cd36c52fc82a6684ae552669dc2fd522fc354e71f68adc7e8c913b05988952a63a1dd9a1cdea041ced4a5cc54b193a13b4984c14cd14a20c9b4e8c966bd656474cd13a1f49d829fb490a58e9aa66cec05d45d0e5e117439884eb448199bd57f172628e99a12a53503314cdea354ff4746290a464734ab3642116a514a5091d8f8bf2471f7aa75a2a7)
(br 141
(br 102
(k 6 11 0x216ae8fa9d0708510a730e6952224d4c98fa2d4e1cc39a7ca79358fa2e0f211361364f99357116399364f88b64c445288b64c7d4e27cc983c34399364d60e50c9ac1cbf9d89119d4317)
(k 7 10 0xc52e51d19c316ba7ea1a26a1dd4ab92fe3b171faaaa03071aa41cef2548bafc8ba6d6227d8a3449523aef22ebf077a162e9b1fe88a9d929d10d778b92957e294c520a4061a8ea14a14d89f40452b260e31432666a53f47e89f429cd4ec1))
(br 153
(k 7 12 0x2e413a994189d64b346492b2fc9b6099a8123a20b2ba48a50eb055caa48397e64906276924748ea94ff5091747445e3a0fa8f26c8395b05ead103d51e172f52fc5e5610664b345c88307586c459ab719a1064886f63325ea0b95bc74c920e77175f88e99b433fc6a864c459a6883d592cd86d3d4e21a68bd4ff14241b34435827f972345ea484a51424a5063acd59b391ea7fcae0e8b)
(k 7 11 0x3fca7ae47e8e6a1b3458e3e0eeb9334bfa1c5c1de839d83be3ad5274cd888912e4869fa3463aa52423f4ee5fb363eb72868884764260a94b92469e424295fb1f444e63f5fe122295fb1f1220ab6390c459aa7))))))
(br 87
(br 65
(br 131
(k 7 10 0x2062e7322c17a8b90a2f4b21a5e8fd2f6822c4c92f47ac5c4097aa7ab8cd45c6ac848c86190af6975317a1ab2111a3350258c34a2839184d5909012c5fabd45840c34356427eaf54e354f51297abf62f63)
(br 161
(k 7 14 0x2427ea1e4346a8615e99b215ba2c468cd86855214cd0591a67eabbf48290a62c3d7aa70484ba7eb14d50c53567287a422c5fa8d4582ba9abd458dfa87aae9ac74bab121a2c4d58eadd2a354fd4c4489fa87bd50226a8ec848ec3cfd5ec5c1922057a778b89d10abd538c50ba952f56ed1)
(k 7 9 0x1a25ec9c8bd5cb19ec409a243d635ecbc346ae424d1938bd43c9792287d8cb1d5e2f2b14e45a9621a909fb17b1884a5c1f6c71721a58d7aa73d8409634a97b1720a2c52a2428d3f58a4859a43cfd5ea2d6f1f)))
(br 57
(br 100
(k 7 11 0xfabd17ac516e2de4e17a978d8cd132bd14e7d21a3f5215ec0420abd334b633515909fb17b1d3c52e2e434fd486a70708d6299a33487bf47e99a7aa062e1dc909fa8b8689743cab9f49920a62a9c1fb053d52e87c5d7a1c44ea9da343)
(k 7 12 0x974aac42d92e889febd12e7b17a6aadc6698a5e8bd3443dd4c5e9a2b78f866c8428a7aa656e53af45bb44255726899a5e8fd3d4cd2f4b317a1c3c25d1653932484fd8b825e3e16e9ebd22ecd315021ab17132bd5b8991524a8ff5ea9c908bd87a2c2360a1bdfa4d4b75e8bd6686f6ac5e870114f2364e2350f8ba0e9f))
(br 161
(k 7 12 0x19b2103f4b34f458d1ab8b12f48d5388d48437bf62f1d0812354e37858c368a33466b5453af64217b3512e811bdfb0119a8697a688bda2845af48d8df17345fa23445d1668a1642c9090d2d163554e0958298a6ace47a8de4b9762e14ec968a4413ad1272bd53898a3a5d0958ece62f0f)
(k 6 8 0xb1a4f4f24f2b0be53d5c4264e2062e17a90b250f539ec3159248a1e27c629aa9122ec9a78829aa9143c9a92e53b263f1b09f3269707))))
(br 75
(br 94
(br 153
(br 164
(k 7 9 0x612868b1ea7fa744596ea18b77791753d43212ef3ace43fca54d672544458f54e9454d61275061a894245a0cbb2b1117a9053d68620a5d9581fca67a9099797543b3c3c468458b23f4c2b94285396486931829a4614e8950d2a53d582c9)
(k 7 12 0x2dd672ae3062f2b0c287829c74f53062f430738e8ee14a531de56123445625bc74c9a7a548bace164c9a79670b7418429a5928b26a5b99261a186123c8899287a2e5395ae4474c9a7824b251d23b1743e86a70753251e45d6e32636324a50a71b1352947db39923aa3cb78ebbc7787ad0e1e14586d9c294777ad0c84bbd062541d59a7aa9c9e877a7a86b921a0fb0d66bbd932f))
(br 65
(br 135
(k 7 11 0x45a132f0f597c5c4593d516132b23e95a7a3fd09a491f5bd4c2985c94c3eb04b7a0842d245bc7c82cae132312bb592b28247d2b84a2f57298b5a05113d852cc53d09ec24ba91cae5e23e8b45d6f63090a3b635396b0a6a5262f54762e5e45bd7498a3b411ea8ec5d1743)
(k 7 10 0x26290df42dbbc80a3b1f2d6476822dc8ea8b2b84c8c8e86694d4e2628ec8494a8a4e6628ebf5174325e4be8a5051725709ab96e3d51d0f65bc24a0a2e0c28b94e135714ea087b84d14da103795048ec5e43630bf1f4348eaa7b58851092eafe5e243633d88fa2d6f27))
(br 145
(k 7 12 0x4a8611fa695cb2421a9acbe4e8d88ec6c97c9e422631b26b277ec048e92713d476d31b55e02305927d10f0d2c94a8308d2c95c92727e314951964efd43e0210ac9252c12a4fb4128a909fa1647546e3a4bd213f5270668eb213f69f1b066cfe9f5780881305922141a50a3d5025387a9c8ea56524a4c7c5ccae1e2831d05c6c73f56d2babcd60309)
(br 57
(k 7 11 0x22e950f6a73bc8896e3bceb1d05392a5cd4e3e254b929e870f2421099a9ecb793a3687931335090a647a94544758b9178488fa2e4335102b7b180a6a52de2e3fd4f3f2627fc3e870116e87a4e53cef8d87d45c3e92a5c9271294d62f5718a528ea4ac86034f09ac5c7d8dbbec61728b1f43da9c29cb98bc6ca091d3d62e53c3e86c9)
(k 7 10 0x3f47fc3c206ae87c248d91b53853b5501849d48d87b21e408eb1b53b2480a36878404da404c990a3b6343c8e9923aa1f1b5391d29e538b723a98cd62f010a53fe021fa8b1fa3fc5d931b2024e6823154e2722eacb313d51d8bc3ca743)))))
(br 119
(k 7 10 0x5047b809925bc7c8891e2e458c7d11299114256f63066d04a75c9415bc8c648918a8889431d86848e3ab16a89a992b92859b1b14a5c864a9420ac952b042451a528cd64ae50a455054742de3aa535452b354333)
(br 84
(k 6 11 0x21e4050f98a12c52e42960243dfa21efd20335628b91724891b14e1e8096e0a245aa3045392ab12e63b1f14a4752a5c92b475aa09599cac4267b0f62c445c9aaa1)
(br 134
(k 7 10 0x528f54aadc3d49d13f45a66955bb2452845a950a2954212b1d10222d4a8314ac97ab048094e515114a845a9488a563a1168314358e2e45a54256c6a708b4194e474a0aa32b4accdeab10c94e90a1a480a146d529013251a29d1754ca0c8c3262f4314a296031b08d2c9061ea8d29593333b89f91f4469e8b0ee7a8838f8f595c5c428c92cf1d14529cadea20cc93bccd2ab9)
(br 74
(k 7 10 0x4443366a7ec7c6688b8fadc474cd888cd3f63eb909d2231d10f4591d99bd5621054ea3a66a2c8e99b335ccac429053f41d6c67eb341d5625bc763e324a50918f9339589d3f51d0ba8ec3e86b10c98aa6a4d63a8fa56b910fa1addeb17)
(k 7 12 0x50b5450b3466adc80a624459a19a8d5394ac523a6487ea6b1f469152231d3f54ab916e26ac1529622c4a51928d5c86d034a75931516221e9d5cc14d53f69226687b04b906d529aab15082dd062dcdb6350c648b12e63a93bf4526e62dc41ac4b9a1c3c958b12e687337a8c9182a508d1069d58983053f45096e42562d50a798b1464a02cd0b7a18c93894e0a72dd8a6d1827d0b187a748fa86fd41bd50317))))))
(br 69
(br 153
(br 94
(br 100
(k 5 6 0x4797f2721e9585f94d73170bfa784920a8ec3e86b70694e91b19a93cbe9e1073f43e86a7)
(br 65
(k 6 9 0xfed697a9c0af6b8bcac204a53062e4bd3f2628ec3cff53d0c33686b710229481aa85c9027516e91a2261081aaca6c61fc1750252d543d50252ce53a12952ce58307)
(k 7 12 0x49ca746cb7a796d231674394e5b85b622f54c51d1fe596628ea9c529ea8ec5c8eade8614c7a8f47a98229ce6570f0532dd7229ce20e26aadd1a2e4ca0f5474a6a721ab95f85b9c45fa22919395556eb9668a741c46cee83994a497253afd5275)))
(br 122
(k 6 11 0xa7102648b12e91f1724e8b8c9b3c341731d43d0e0a656529474ba60ac439a1ab98bd0c4784353a47c5d6208f9386f5ac8f8bc35732b162669822e4b148858982838685c8a560a0e5707)
(br 136
(k 6 7 0x3551d1732b1722e4a564c34354955890d21aa55c84acad8aa9055254c911b869d57241d3d4356ecd)
(k 7 11 0xb92dc8e8b12e4ee354b92556f4f10d8b90d334d55bbbc2a5223bc5554b0d41c1c6496245d4a2960e3f50d17ed55b848e0a3251eb911e4260a29ec986ac487adc62962a93b840afc43cc94354ac12a4246752360a414fd4354a3f50564ae50b49077a4e8ba0ea56090535562475051354cb3486a9572a1))))
(br 135
(br 161
(k 7 11 0xb94443463a82a8468bd43d5312e888bd51d4c646bd0c52e552294b29314752139d74d15e9dc42a2290931475a210a829fb314757aa723a6894157482b057ab70b28e6a58a88513ac90b942c141756529af66217260952a5284274755b992bd8e8b94ac95a3a98b05eb17)
(k 7 10 0x2e48baf4771a25e8f534452a22bd97a9c689495eadc5e8ee0d17a8a54457b2f5388faf56e192bd3d45497a5bc7ce7631ea2f64e2851f256f520a4adeabd29a3617b1f5bd4c5c97a17a3d4bd5c94d0e93860bd51f07a9f58254a3ebd53828af468c7d6f23))
(br 147
(br 145
(k 7 11 0x4e51d325111a23261af51499ca3a1f592bd1924054228ac98890515321152fd1fb7113d8d96f1d0a23eb245267a8ea1a304fe909414c49791e5bcd5fb015ed3c435ea2b6a9a0c5258254a7c9a9357ec057b07)
(k 7 11 0x82a1a7ec7c3257ef505b8097ebd07ed3d7a3f63f1b162434d5a49ea3f45f9d42e94a9f5ec1c8f8c114ab93250a889ea11e5bae4a727d013257a2dcf5379cc7a97a19a435358fae4348fe7eaf4ae26b7307f5b4447eab6bd0bd4850d1fc7d4e1ea889493447eaf6e6a7978f52f42057abf21a2d6fd5ec7d6e334369fac1242369fabd20a336428686d4849ca82fd5ed8e0e83))
(br 141
(k 6 9 0xff17b4f47c40582589721fb015ec1c23a64afd4e334bd1fa33643012460e192bf8bd0c5e8852f54e304b12e60e41cde7310a888a7c849fbf57a2e486d241facd4c53e35505262fd80af60f23)
(br 91
(k 7 11 0x5caf490c748e88aa74cd3f592324653352247c7ad0cde730bda28b1c7dfa28b1f21b113d45ad41909fabd66a0ca18fd8f8cd3d4bd10d256b2a29fb1f8e83aa3efd8088ea74cd6488ed3d091aaef3352323)
(k 7 10 0x2babda1a0c213055c8910a51d5731d54c8c1bcbfa18909fa531729f0a71d91a1c14d065f827d7e53a98c90b97a9bc7a91d5e890c75315c8475eafd60a0c3d4bd5cafe871702f57e53a983063f632c647d8a532232f418c1314912728094d2f918832465f9068523a234a53259b1f0c966c44668833268a4c491c7438992cd908c92fc51531b098a837eaf686a7))))))
(br 57
(br 135
(k 6 11 0x3d56232573173445396e8b8529925b8f530c5cd129e86bd07ac5d725b84cd0c6494b1709f98420cb99fa6686b71438896e52992a75eb343b94e414a55c8849a27729d8a0fa4c9dd1729d7aa9)
(br 147
(k 7 9 0x1175c87d45d62953446aa2ebd21a688a745c53c34d1428d147483a469f0a73ea2ec97a891a7c5ba0c3e94ec90611f69e53c057ac11624058a3551d4344eae4c58884093e80b143a94ab94287509991a7c2474f3e933012020ea46d3e855396d7aa9)
(k 7 11 0x4eb245c8c95e8c960841992bd77c5c45d3a1929d5c88b9dec960c1c424995c89f17b013444057a9954846932b96683250aa50eeb1135294ee4d4a53250ab908e13e713bc3350252c04b63bcc133592bd8b8c927ca92c48289f7ea1a3259ab98383aae4bd17ac903a96d8a23a3e9d57aa913e4749f4288512ac95eb044f8a527e3e88917203571f4c95eb354f1b)))
(br 63
(br 153
(br 96
(k 6 8 0x14a5ec5c295ea5ecac68895bd52a5ec743d60a4084abd56216d7a591ea20e953454a26b1729452c1d7a83041d4af54a829c5d7ac9)
(k 7 11 0xe2f552b4486886c448685317656f54a93b285deb1064c5d2a0b3050a71d325deb91de9597e2122054a64c5ca617e419c4a168af407964a544c992ef5c9394acc91df3f14f4ad7225735295df09064c5ca69d5eb345294944562029c753a7507542c1414e3a22e5387a95724fc9d20b092131d0535c909a4c3d7aa9))
(k 7 9 0xd11a2bd172509ea204a51ea8eb257b1717a2a45ca3aa110f54af62f1b052af4c18b8d11eb17a18b1304bd2fe4e830a53258227d3f105475531b5e89d3344e9eab11eac10a56099abda089faf45eaa5323348e93a6aaa48291d8d90193af61323))
(k 7 11 0x4ad172b695af414d7e589725b8204835fc2441c5c20d7ea75e864840bd54abf23a0ba91cbc53a2e537aaf5a29d08ea0a7a9b44c5eb491194c52b7aa062e45cb712342a9d7a256b3a945e820e62f54754b1714a2157aa714a46adda2c120a47dfa6297a59c2225ed26ce534ae664148fbf453b144387d53af646a9))))))))))))
(br 119
(br 141
(br 81
(br 142
(br 94
(k 7 11 0x4b90e7e8a51be034112e439fa17e4bd5dff330de2d93548d114d83cd3dfea70fa5957e23c388fabf529371713d478548f234cf54e25d370913345e869c8fa1d4974d933424889fe3a9ab4f43a84114de10abf23e2e13a7509649a144da554e53d3d10abf10e9b2553235495a5542cd)
(k 7 10 0x529424f450c04d77f8a1294969965093a52bfd7ed51fe528de3fe5a404329a4d5508932124ca85763fca51ff2d04709aa7488a7448e293132354d2a15fb342cdfe1666b52891c34d5508d73fc4d64e22a879bbf49193d7fb5596354b2a9622b1))
(br 127
(br 106
(k 7 10 0xcb4b4a114e8baf425e7ab1232588a12f57e6706297e65c964e2fcbd8bcac53888cf56219b3515913b6534cb45ae4e4b8590b26953cf57e9111a32cda668b32c44394e4caf67b010a79332d9187d13b2512e29c7d2dcf562d7)
(k 7 11 0x1254d51a52b5c65ac442a226592a49453cf488afcd253c96834cb53d88a245890ecb9592950494cb602c508114ab298a6910135d66254d760a3652254598d760a3425576990bb35e4aa5a08890c12d97e509142ed32254d7409ec35d6611e44942d760a366acd10929eca6288521c1f67229f6580a34aa98a11480a9d17b29a65a7e8339093ace44e4bb3eac66abd))
(br 136
(k 5 8 0x1172c4d71374f53a4d41a53e488eb3d6292b13d4fcd57b09)
(br 145
(k 7 11 0x14fb294f7e9aa9b5ec042f53e162fd488a51fa96b144352d4a83ad050d52af42c4bd9eb56032725a9a97a2f61a7e8315254694a6aaccc1053eca8d53a2e23c9526c26d4f868859e9c68226daabd80b34294c16693d0859eac5aa11a52b0465ac61ad7)
(br 139
(k 7 12 0x354fd1fa2c4b36a90d4057a0ea80af6629b16220293b15264357aa50b118b358a8a5869390b1ce4a526e562953f355ec2426a910f652a6a9f135435032d26a6aa85664a4408ea4fcd44f89f49a94d55f90d285820eb5913f3513f093f43a93f0d13986c057acd0a14094a6a98243562d7)
(k 6 9 0x12b2731493b54a514ad729e3554e3567a24e4acd14a26aa56297a17a6f10a812953566c1c47d4a4049b5e84a98a52c064e2f4bb0931a54a5ec059a092b2d0252b05aefd))))))
(br 93
(br 102
(k 7 11 0x52993251263b92e0eea56bbf42648e5fc1c4c8de12e939093725cd79989519325116244dea5808d78489b92e93132bd7ec741bd260d23dace0e474b3166a5285ae2845081a59365474a52f4a7331254d54252a4d2eff)
(br 94
(k 6 9 0x4748689b265fa29e7f4044d932fd26e4b89b7ecce3aa523a284b34ce6b09133478d1498b324e0e24c3e9364d51d52ccd2eff)
(k 7 11 0x53cd70ee4d83ed5d33589931d05ca64ab25cb17f827d9649b44b18ebf412f256482c5fe1bdaefd949158889109bcccea589930d2664c96232c33a6e4ba4da264bf63a9d1212af3b35e1a13a7724cb30ab83cec4d8973bb5c9d926ff7e84a8da90c05090e6999dc9ba864dd3b59c444dc84a66b9318d759a843b8b18e640676479b8b94ba4e3aa5)))
(br 89
(br 102
(br 51
(k 7 9 0x484294c953ca46a9929ac5c6488516e3a12a52c76430d2825389dd5e4a24424cdf578ea462ae48a262f010bd2941a4b6938ec244f9921926bd049f4754a13e194898ea941948952b252608591a9c27d0a4ac5d7afd)
(br 69
(k 6 10 0x274951a48394e12a52c744ed42d59088d295fb0111a1428d9a935528692963a9114e45e4212695126a5868a514e937e8969a44a90e857fb247f8ff969090b6ff5084a94a69284871be76d7)
(k 7 9 0x8920483a2e6ba348b94e9110146903571928ea1a476021ae9d244957f8326ae9f246648de9513ea59d9a41bd094390983901244c917e64a7e2e0fd4fc5d0913a6f6b8a53554e85042bfd3a4a9093f53e29c5292b0d22e53bf5921234292aa7085abc5e02bd)))
(br 78
(k 7 11 0x58ae4425311fa92a133b5290d24c7eaf43fc8c9ec45729f0fd588839ff2927b1162a4445d099da4a1257e89548c9c48c5ca74589dc2484c9c4994a7fc5cfe13345ccab917aa512a4cc3f9173b52c34889625e85fced4b0933c743fd232963a4543fa3a24a7f91c35620ff2314f96aae6f2329286f9e96daad7)
(k 6 9 0x1110a59d9fe314a5a0c043f50d4454a1650de45a249b2d2462d84d0f25d0d62d9168537cf5aad70ca4288b1fe65a22b14a86bcec93162b2a2b11528d70856bcf5ab1d)))
(br 101
(br 75
(k 6 11 0xb90758eaf44757ad50b96b84aae41d666bd8ec34029d3d92b991811a6f0d3233249345ae43aaf63afd126888936293526649c757b09)
(k 7 14 0xb935c2c5163266692c746b8b9045d3d72c9919230bf4dd273326691ac4bd11622e6692b24d18ebf42e4bd4991517ac588c245e8fd1171d5c962559aeff0fd202b935e463f5fec10fd4064642622126c53f4d57f8931567303f5726f4999c2e6464988f17a9339cdc2fce622cd10b1459a2fd91927278e891c34fd355aea9))
(k 7 12 0xa55c9631d049c754a6a98a2871d7ec5c3f6826ac1c354e658b5c86880ae50925aff628b93fc9d992a57eb046a9923254a192fd8e91d848889fc3fb2450d0729d92fd1931d7f82465b868429cdfac96ba741931d529aa12688c243a92d8092d64bfd8a1931d14ab912316d92d786850d72214d1649371d23a10268d0d92ff1438e8a523a8564b5dfa97)))))
(br 101
(br 147
(br 81
(br 145
(k 7 11 0x82966d511148986c511513d53cfb05354ce1013eb5480b146291afd458a78489363ebf667150fb054eac48689b4c8ff1fe652024765a9b3e88ec15a21d43587f21ccb2d1fa88865829e49a8d1829016a89f0ea58a7b1d0fb013299d86bd0c34062a26a5eb0e1a344439312c26946b0e0ac1)
(k 7 14 0x18258c550104ebf5626a861c344d587014257b1d07d06750b457a080a35825e963350d52c6d621ea6814d84951ac109d3eac5ae2c458b1406560a1cad9f4409a656bd8482348e4dd7a5fa4c589095ecd5870520a6a8c36288295b9ac24c35e8c3a1c4424432c766e3f4c52f5063557e30419d7ed524a2c61219d86c50676189ec151d06761aa73584af656ff))
(br 75
(k 7 10 0x99b544cd424053334536475054ce12bd0938e83eccc99a6e0a50e2235e46a9222828499170544686424fd0ce2748b64c166623abd20a7e81669f053f4a67d04fc14d21158ebf47ec051a3144ec15928b26646b9)
(br 84
(br 69
(k 6 10 0x49c740ff2b17e80dad864250249c14828c3244a1c75aaff0ea5893a6a896b0c9116d8b1103fa8ac3829050fb157e9220755c922950ea29b5b29b1546bf63a1312d73d46c160323)
(k 7 11 0x8e89b82ccc5c8d79ba4c84acc7f82da344990a3aaf4d58e8d513e95b162224d3311b2b82b0c5881d4b6b14d905162fd4f93247501314d50f28e94b546030509f1d68e808651d48d8ebf587231017f9018286aa44d7888619a29312647cdc498ff9ba344ea125b8e97e73))
(br 96
(k 6 9 0xbf22c9b0bd61882ae6469f046a2e0a345095ea84436460c94dc350599a1220d864344cd234d98705101919fe61bf516b1)
(k 7 11 0xff68a12bd07ec95099da864350907d426d705999051494dc354f266464153b2766750c434fd9d929416d664ccc4ce1a26e0a53dfb2345ac449a2a0c945c8c4f87ec8d1705a7849c7417f558ec344999248c933f9232d64f65ec945c166609399c151184ae408b9190599c75722c458c74ff44522415ae4450547612b3)))))
(br 153
(br 130
(k 7 12 0x2a48faec5e9763253ab712d5e896af5462dcbd246b14e89d21c5e992970bd1929596976459234eadd371d2d612ebb40843cdd1f2dd624ad8a16ebb1424996f1d5ec24a388b25c4aaee3a2ed2b11d2ecc94ba6e3e26c53d923f63a8b0598e814cb34f26d929791ae40b5ab27f9bcad5256495cdd46c3)
(k 7 10 0x2f4b12a58630e2b230fe0b95ba2d522f5462f4b94b846a6c27536b116ed10a32a49d5e963198fc7451972648a925ca303ea8d6264a75ae2e45dac45d9234b826e46979faf44956e6494d496469d8ec342e5265b825994519524baca75142548a12a4973a90a930ea1d52eb74d57b09))
(br 93
(k 6 8 0x9b8ec346b89b162d795c148ea5a7ebfc8291121224daf05958c9033ac547057fa74416560a2c75059bcae1208324da3191a24743f946699bcadfebd)
(k 7 12 0x50d2b0b31ae8eaa5aaff1fa1aaff30e6e1aa911fe1fb4f8ea756f230d18e909958fd0d54889d254d135536b70d14daf4a788b405418eae4304b986b5e469723a15733bfc4e90560b5e3e494d11fe88b0c42587370494d246986c10fa84ac60ad723a26abd8485e95333c242c4896297a4751ac309d4256242582d782d5e561625ebf5050c3405aa07f19e9e7d182c382b5e46a3))))
(br 93
(br 149
(br 102
(k 6 9 0x50449526648c352c75070939297a25a99284bd9a8a352c248fa1242452d325ec66a62968205ec658e83a85861469509951a671f2129294a2952510651a5532a112a47af63aff)
(br 94
(k 7 10 0x18e2c49b93563b0e32ff06394735848425425454b3561c447f8a51fe7d11e5f0be2c5fea126e121f4792b6a161c142565a4cc9b13750b0e0a0c725a97a7a8c61a3dfe23c831425b2741eca3508499466191d1f37051a84fa5293697276619361464750b1e131d)
(k 7 11 0xba588b949b5c588fa88bfcb18b93253631d11495fe126d16bcb4285a27f8c726c96b5c45a66b9498d11633324c4dcb5931d049b463a424b98889b1335c8974dc745c93328c99d1cbe4dc24244a384858a3b4741e66ff0b151926d782a741f58642622212b19f41866b9f62b371fec904987d1b542c38a858b5c8ab0e234d11f99a4a526129d828a128299c7c1932530eaf011338fbfd114263aa5)))
(br 153
(br 127
(br 142
(k 7 10 0x2249b1428fb4420c8b8fa5afd1538f8671ec750b78fb248fac60a9d1572dd4225c326c2672de3ea514a4eaae968225265fc954219489142529b445ae7351121e52d274a6958fb344189d4e51e25439a3c50a0d473386714ca319a344ea8f4b829a549b63825c933ca549b0e68f13626461b0a7a68a0d6ebd)
(k 6 9 0x14261571277354c89352b3412a9acb59b2112d5e84e9ec8f11e345264199c5c936449a29728227562b71366889b5eb1e0b1f))
(br 131
(k 5 9 0xd2b141cedfaa514a4b47961af42566ab28a59793529586cd03eae450b0e2b05)
(k 7 11 0xcd0a149850a4e8a1d56ebd16ea516e6485a66a996693b2842dcaa3a93a9b5e8b92f4b11724ea4cb7136c94a86b96f4528a970d74189b4bd4d3b52c34528aa2c4cd2869da9516969534ed3afd1926886894239af6122dc47542770ce5ba254a126774f57247413a69988bd84897b263a97172648c95eb1c979622f4938eadd3705)))
(k 4 8 0x508b69b90757334a50a2cb57b11)))
(br 97
(br 99
(br 94
(k 7 11 0x4748ea6c5494243536252a14e60f3b1015390620ea19d90513f9e8c23ac74549425053552d512a850954509d47e91e65968a160c053723084ce49c94552e470551841526a95c888d2c2969fcf551404cb2320d3647483a134520e19c5588a0284cd483a2280b5423c9612338a3ca2a4c88a46873388f246c11e46741c15432b)
(br 106
(k 6 9 0x48d2d2cc96aae0e7fa6423ad19183f116a39583e99a8ec8e024cd2b7f93b2450117b45cae0ea11074151148896c8c9692d8cbfc48d2d4d94305446561432b48c95bfe3aa9)
(k 7 12 0x47420f39475428b11d5c9829b162345564d8c1136b99c86723d3f3452d8ec8c55952588a5a469b2a57213647515359562ad827520c48d4652cd62c5166750cac2a4c123a80ae65a2a4b910742ac676fd0814a51d5091d3fc4dc8d4ecd)))
(br 81
(br 153
(k 7 12 0x3343ca12c517e6ba2c529aa4258a66cac82a1a35515414fd474f211e754746ab5d1633466c5d050bf2959b1d84a148e895a360a35d8213583a451d66895c5c53937056a8ada4482cad8b2d1a24ac9c9d58266895cb44b6571d11a3e9598ec15aaa129648c4269642537173a85f94f091fe10a591fe529d6129b8e8672731741c33c148ba0a8e9359cc2656bd)
(br 149
(br 94
(k 7 10 0x44537096a123735935414be183054b5093f86a91a40a84aca123350935a3ccf1720a88a0e4d4acc15090febf8bd5c4788f9b91d4154f4e4de22282a3c82a22c52024060aa1238aa9a231cb47919c3c90242c257f27)
(k 7 11 0x304849a242582a1042d5e0a2163a5351d88a948e850c1692416ae0cea11aea91a2126acb4553059691d2a4a588b543fe4e2a30745c84c16ae091224d3059687d0a91c48933a94369a4ab88b2aec684cf43492254cb622c5212aba5a212a555c409332d5f883a133547480b5542cd))
(k 7 12 0x5088f344a15e8d58899c629055e9e4c119a6a8d12a58a27c839d51d18b015ecb4829fa4458a4b511478cd355428b0cd20ad5968cd355428891d25a26a6529583015ea6c35e0a20a80b54cd508fd4044064e0d23eb44ada45398b846b45af0596919232fd0689ad3f05032c5cd6183174dc057a18a5ea7e234b)))
(br 69
(br 153
(k 7 10 0x28427717869170cf059583bbf44ed070d6ba940bf9ac5d094346ac1d42142284af271fe7723a48c5c959230752b342852d828a16a82354229b1796c16562cca13443b90afd276a50ca509fed58e91d21aa50898eb55aea9)
(k 7 13 0xfd3363a1658ea85119bc8c828d5888a52a48489182a85119bcac294d595b5c8ea0a316221ab2d20b3d12f41e0a869fa9f1fb1d14a62c064628b0d222c53545898a9ea02fd9d821a6d50a76a510152bf58223a4065241c8ec05aaa110d4048bcae9243507117348914854550c041a602fd9da959b27))
(br 63
(br 153
(k 6 11 0x24423a9b8689b84a945e82f62e22f0d6ba6d4ac1035e1a84cec6bd6c6291a6aaccb618a6a97b470d1498bf429aa5ec74f612705958d50bd82cac96a131d10d5292d6ab5d36a9)
(k 7 10 0x12320241ac536bd0fd9d89593b80a6d7aa501225b2f4ce4dced662f49b05ec76127fcac86a02435014dced4acd0adcb5112f4d62f47ea3a80cbd36222c509b49c143162e316228ea0abd9584daf4c517b0113626d4b0d296314b651d01919018ebf676a9))
(k 6 9 0x17aa70fd9da9419d268484c8eaa7428f6215112f6961aa911124f489498d559c74628bf5ec042f4a55c97e4251162a7e76a9)))))
(br 89
(br 99
(k 6 10 0x192b92c422c92a6d92116b982a342228b8e91d1370d6489b21a7e8fd26d4f8ea2d72951224b602c527680a3a4db5441ca19d88ea02614d939404c91fe0d2952861a80c7516cd)
(br 81
(k 6 9 0x1e466cb46a9224054a8e88ecb44051a8e9aaa166a2c58896adc5ea5b278e8a12f6024b5ae9b1620d52f64f014d911202bd5284f91a5289d4b57b070a12f62f0166853c15af4b)
(k 7 11 0x35c83a5acd1228e9ae9d1926ba6c8399a276661ae275223559a5b26e2e41c9b11d3550a47622a939c9c4683f6832780896adc529aa29d0b3f14a29e953f687278e882ac4d518a58a444456e53896ade6693c753a08d9aa44c9474244c947526fd1654a93a508a15954a24e9364c345289aa451a6ac1c8e9aa48491214a19fc059a8b)))
(k 7 13 0x4696305475fea71012228fc754a4753b53d72475feb710d64a0243501a784a93a88a6c4a94ac9101a0a9eb92de3a0d28ecb5fe14e4764a68c1447c3482ae44ea1ab16ba5c2c4234b1294698bb15fe1a3052c5aea31074bcfa469fa1a305405aa1922c32d68c144052a2549fa5b05689aa9b8e91d11d4fda28d0955888fb463a64bf43492d80b15fec7))))))
(br 127
(br 101
(br 94
(br 93
(k 7 11 0x275a218c4eb46ae671521ce323f88f1321a5427f848a1275a243ca9c6487cacaf37109518a8c6491a371d232958a89be36d54c820daa99345093f4849a29b4e92d47c4b53f4ca131916651cac2ccdf1b1194d42d8ff2d3f69e84c8d6287041c66a6424d16a89b23a990d5348694dc248e942474d54db4646b7)
(br 81
(br 83
(k 7 11 0x2328ed4d7f2743c17c9b459014751f3191d1929b3d6ce474c927b019389e9eb4987c8c3547ea0a405ab494d51643d235986327b1d09e9a47d828636a98b0109b8298ac9064cc47d96a6a8e93d849d6a71b)
(k 7 10 0x12b2021fc9e9a65709256c315d43c9923262c24d2618d53d49aaa61848e9a6570908f2147995b0e4e57018eae7da783e98c9a919a98c50c67d95c9e122a6a3c6c20265b397f27063a588f11e1d502bf93cad866711d0a9c14d5314fb1ba79192471d1eb2714f8ea6a26dab1b4c89b464c54d53b101a98c195c9c9ea6a62c6e1287))
(br 96
(k 6 9 0x95c644064661c744d54241424cff1d6891d23b231cd4e136a9202a129d8727135849a213651ceea9285864d482a6a5b0ea64bf54f1b0ee6892620a8ed0c98a7ea4c8d4f0f)
(br 84
(k 7 9 0x48cc33ac7448e3b0108e9cd4e2467f848a188b9ec75010bf338473fcad87270fe24c734c957849162028b0758e9cd4e29c3f526671fa8b10151cee7f61c6c4d91626cc622c4591d53d0ce61ab5d425270f)
(k 7 12 0x55458bd441b5511424a1a471d1ea246c91fa73538a6b542a8fd398ff1d6891d4ac8e905959fe132709cc149ec7612688fd23a26c6964a2c5f8b67353c6ca19439b96e11daebd459b5532127465314751639d0c525ea22d3723538c52570523295b561211af5053d0ce64dc749193b0a798a3b4339b55a30f)))))
(br 104
(br 106
(k 7 13 0x49c6c50d4f0f0e649c7f27611a7729e867387acc30e3a4ac3983fb0ceb1d938ae8919e8498e645d6c90cf4a39fe3ac38d86308da19cc4951da193d9dace1ea90485330f10f509225d9e91b27b0f3e8952645ba8e8f841add2a610419f5424c9233d8e92143c8787b8ea84408879596ca18878ca0d3aaf11d5788cacd3215f37246b7549212a49b887a3c653abb)
(k 7 11 0x2530f579767d0b75d818cfe87a8b4357c7495982474c18d8c187a3443d52474670cf0f048c6e8e49c51ceb1b8e8b387aa51a4d46091b57977050a7608a95d81a6868957c752a09fd95553ac744951d46d5e2a7255d88ec9556c94ebf4049ace4e9d12a4eaec12731d0d224c9272652b4a93aaf8e8af0fe9d2341f55ec911b050990a24ca555e11ab32ad3a16619d569d91c761ef5))
(br 84
(br 106
(br 149
(k 6 8 0x1172710962976911373789922c6f23287a8a7759abc4f5450779ea45164754518a915785719d46c306761861a2e3606761d2d46116b3878932648b16f43d26599bd76d7)
(br 159
(k 7 10 0x23a6b846a9c5b9ae8b87d0c0ee53c74d78d91d06f92c3e867303bc6e3a125a1a76770ee50d4e73878771fc2aa2daeb309ec3c53c752229daf2328e1123aa9d4708b3b94f3d8e88e8919fc5b9ec6daec3)
(k 7 9 0x13d8db5c48e124f63627a51c8c4486198e7b1b8e90952c5191630cc71b6b90923a196132308b1bdaf1b5dcd46b93d8789ec3d3235c187279ec750f918770c33bd1c48a3aa727a1673d4c82e89b3d61b5e3721)))
(br 98
(k 6 8 0x1f4a70918db0c87828cfb41958579472b61c448d92746e02878879470915e87867519f449cfe4dd46c395c1449d3f46e8e24f351669fcb6020b39293d91cfe1e166519bc7d15e51b0e56b1)
(k 7 14 0x43c8d923809773521e2bc7da390f9b887a741fd0f4f5728d1f49ec2411cfe33b0e4f2b08dd1c1163994659987358db5d0f46844cd4954943e8c39f9d63a177358291924b0f14f429474a91b122b348e4a0ee8561c745d8bb0b353a46360ee2c9f4c326ea798605fd6ed31b92a1491966958ecd562fd)))
(br 89
(br 106
(k 7 12 0x21c6b9627f162c51060999ec6e021a61e26b1b6ba344ad0114f0f468694745523441b0c87a36a7508bca7b1d4048e95d2772146c3d32af07f4a86d07a2a24736c6532bb1465789f90951d3d9396e5b8e884abd064dd76242bb121458ff3f07f919232dc6dae264a7083588778da47251513ba330927a8c9237ac844264e1194ca12af24a849a4ee0ee8d6bcae1e9d)
(br 98
(k 6 9 0x42448c6c29d093491b0f0fda090f469090fd4091ac34888d4253a11b0f1024899243d1b1b53abc648648d248c94404c98da1ea746893cb42354f1b42562a3)
(k 7 11 0x1fa9524a7aa0a8d1fabb022d1b1d1171108393a65ea1dc8d9fc8d949878a1c3cd28b4260a9d17611d93a1e8d0febb7a91d46cbb7e91b43c93cac16e8b1067f9f91d24483938a1a2c22e872587bd41dc5b20d16fd4eac4474951254fd2b87a35ea11b53848c94f551a35fac9)))
(k 7 13 0x7aa74c9080a355e106af5088ca4ebf17e2449b91add3ad51237a9924448d14e51b258a11b476a6af2324d93abb6a88eb0449e3a5761eb9119106bb22d2215e5daba8348cfe5761eb10b13f8b18790f608b126d761fd0f5786bb05470502750f1926d7618c8c91a8311aa357b542ad3a43c58cc607d3561f6341c955e0ce7d24f2551b165695)))))
(br 97
(br 149
(br 94
(br 99
(k 6 11 0x2c671404d6930be8b0466729199c91a2ce222e02770a199ce222c6746a328308b5092e54ae4919062525dcd46523a750be41a02d5a6880b56422848d20b2320ce21514fd06a12e5ea9b)
(br 81
(k 6 13 0x8d1ac5f246c524e4b90115130479a5cdc808de6720297a7880d2e4645d2723293cdc7a9c493a6b019ca3c9186f8389cc064e1d5014ba6c9ba020c6972023899e9e26cb7a4e339c672bf)
(br 93
(k 4 7 0x17e6a4d52646506a10ce4de3258a3c90a0e9b)
(k 7 12 0x19a27eb5a369b549fc20d4a15c8c9dd090da20e67355081fd1ea526c415358094520f3333a8582202772b63fae48ba4e83a6c28b071b8cebf54a2c4d9062429b106a18cebf172b1a6e90a3e4e2a4c52e4849825ca6c484cebf09648517a4a6e24e4698a67165728f0c51fe2e18a9ad6c7f88a4242672839988f1727720214d726d1424d98b218da5c25d8a1e47129445a656623262c8506af))))
(br 102
(k 7 10 0x28d7f271565f9433515657b142655609b115297e215091233511193a332150a2c0aa838c92510741903353544193555c44e213535aac33a0e8346b1c1c499a7e8d49d425288493f20e22a53f8850d24088b20daa46a858e12131d06a110741a955eb3)
(br 98
(k 6 10 0x13646cee46d4d88880a6e5a7f25a1eaa5688bf21219e5a8887b9f93d2432d8d9dd529722226cbf96a8c4891a244ee235661c48d96725121b1a0d12af)
(br 106
(k 7 10 0x2ccf504759abc475a21347d2054610741a2c8096341acc46506d157880906792028b0e22391a23506af63a84468a38c91235c832cc57b46a22be02a50af1228b2322873d4768a775091127b4924b2d4d92d2bc4f4b2c7598a303b9b484a364a9ed248ea7b1127a26a6e1d47792cb5aea9)
(k 7 10 0xb3166c715b63ae42849b63b042acee2b2c1292a693dacaad4210a7f162c72bd66a9033b1d42d1135aea9a598af4455212f492bda216625244a0da2af059a6ea958c463aa52665788d25a8151966166285068d638bb11d4d89726c7f46b1d7252c12e175573512e9b45ccc4db1d8217657a6425cc74da8463a34474fe22e8eccd2e57a95a2f5)))))
(br 141
(br 94
(k 7 14 0x51a9e718e97622e4852f4f80a6c334ce19d4616c8ea023f5193ac852e465212bccd059633214b8972325b9a9fa7512e3367b1dad89715e519c686a709933602b3232388a3c84fd4b425c8badcd4ea3f453d0c4b91745d6e3a3144d98a5b484cd0e262a8ca980afc578a726a71518a922c479363f49ccd4e24f52d4d53953a8cea2bc968479427d82a8c1c47d9c9439ea5a8b8084d5424da2d7707)
(br 89
(k 6 11 0x214d50ee929652c50a2360a3f51d5294762a445298b010a52ca857e88b13d42949969fdaad71016a98aaf0a1296022aca70a59aa2d22cd)
(br 104
(k 6 11 0x7e8829fa9e9c44f4fd5fc9522152bf8e97620a6aa85af5709aa52a56b82957e2353d53a458a1527527a912ec4f552d76a9350c548c15fb49)
(br 84
(k 7 10 0x14f12f5b4f5ab1d18b01105162851d5fa233474058a4b49683d9ea44a1ab71d6aa9c9a9018292d4f5474058a27a912edab071254d5623f51d5292d2223bac6914058abf136888529dc52a15fa235251131d1423b90a16e7e29c2ea86433d07529d494dcb5aad7)
(k 6 10 0x52bf44d60ecd09b838a16bb542c4b94d9ae2c4b97e90726c16d82d75289b2fdaa1430709a9c542bf668a72fcaf2ba96b545898a6bbf428ca12bc5098aab838c55fb350317)))))
(br 145
(br 93
(k 6 10 0x19a6ac1c6b92d126d76aaa441cd76ab444d4d583b1c6384fe6a8f9b8498a90e33526a6b45a8446542831fa8f096a049e4cd161025f63a6e0ebd)
(br 99
(k 6 9 0x20c9a99a49dab01509073f483b3440542d559a2c83859a15fa214b323a2354e4060ea166aac41d728e91d7e84b55250c75016a9073548520e7528650ceb1d20a0ab0594c057a9b)
(k 7 12 0x29c53aa45e966404b313624a9b6ab5d527f07ab45ae0a16aa0227ed56baa47aa3a11d5967ed527ef56bb44a1a3a80af536971563d4d54d8a1a9c80a6c25a9b6ab5d52286a723a2a70720a9ac5e029b5ea8c19aa13d43d4ea49e3a80af51e2f45ec5c4ba4f1d4053627f3745d27598fd0f5334bd9a9362f5fb390b3294d5a488294956e6b015ec9e0e8b)))
(br 93
(k 5 7 0x2a463a6c6a91d22244536d5549a2d718e26d7a26a7ea2c4dcb64307)
(br 142
(k 7 10 0xc12a4a30cd08dadbd58e0a144b54bf548c7599ec4791731d37598a317aa912e0cebd54d6d7e3d4d518268a22305eaa50ea4454a225aaa96ba2c215fa1aea93454a142c7668b31ae52982d116260b1deaab286929ae2f5820bfa1c5c5491ed7459212a4d12f450a42345ea794b852aa453af54607554942d52f4608bd2e4c1a1bd58e9b)
(br 107
(k 5 8 0x52c84304b99a90a5254b17045c5d82f508ba8d1648496c5c4492d4dc4552d5)
(k 7 11 0x83a34fd2b62857ed5242f5116bd20e9285eb1c5ea2e42286ab1436689b5e9077ece62e750b135516295a22735b2729b5e855c1c41d16b304d5430745af59a162f5354cd2f47a8ab88d0c2c5ea6a99a4589caf53655c1d8e830b3166a913683c5c59b451a0ea45a0f177e825a88afd52599ec9b628bf29c9b22cd131ca96a8c725a8b0a763c4445a6e1fa8b83c5d9a91)))))))
(br 93
(br 149
(br 140
(k 7 11 0x28c11c7f28b2313ab30f63eb1d62f512a52909294c70a331d3292a563acd21e2cc83a3a6e638c710949a468f13284a8e3a12b1d12b4529e84cd428cb3a788b1f6baf558af447a1e5193f2cc255063349d599ec9fa3c7a8bd87d466e254d122454a1268a4ca3044b344a9532d2f4f543ace8e1a3511ea2cca996c95ae162830da4a99ab326d8ed5)
(br 84
(k 7 10 0x11b23ea323a3e868a24752c52a1273343c3dded3b0510731d360faa320b232471d47af4999469291e29487abd6626c2be6e63aceb615eb30ba2697a8f20e9ba28999222bd234ccb43463e8895f1d4a86f1471f1162ccdf110de41ede57c88a248ea54ce87a4daed5)
(br 154
(br 94
(k 6 9 0x918832cc63a6d4608e9348d1e8dc74518b34c8a318e714a89731d36d51464196620f0991899c1d36b1)
(k 7 11 0x2c45c9631f07d58c4499933609414cd632d23a475821f51d688a5a671d083a0d233f98e7d58bd4a096228d1b2ce3aa510724ad731d361b56247488a366d2bd4a47446d4a5798c57533838b125e369b4ab544951f4b63a52ca388838a8e3625c51a36d741e66126a13544451b4aa0422612a5598b928440acd8ecd))
(k 7 12 0x52d04968a33eac4cd1eabd06d274274a65195e41d269582883a5464b1cd17a8631054b8a363d4c4ba0eb118f1d5e8255469724a4ab5c4264707146c76a8c941d111074aac43d58ebd06d3448da55ae2669583896a64bd63b56a29b))))
(br 145
(br 94
(br 104
(k 5 7 0xb30b74d966286ca691064796625d3620c9926d6f1d16ed5)
(k 7 10 0x9722c16ea34c916951aa5888b2c5430718e4cd095b8a311d4ca12b79b89aac4d583a0c4ca123f4b71354bcdc2a5aa4d563074591d4267e8f12e5b88eccd096396526ab14743560222d2a9723a6aadc5b8b78e9aac7a789d53d4912a611ea04f32c24f59aac44c8f52429aa0d16d583a6c25451933531014cc744a9453d484a37354cac50e42422c32c266ab13560eb3))
(br 104
(k 6 9 0x26e8fc74498459831d8f91d47d3afd1367e84d89b47d6f1d055c7c9b8ebf52a11e4dc753af51ea1b53211f2aed78e88dc74da935489b10755d218c9ae933d53ad5)
(k 7 11 0x83b34d523a41d9a35d0726daa990b76a88f9b852942cd13a2752a4db560e8b1338f82c60f357e9078288491690a7e8f25a909169b04d9bcb64246f48526d76aaa4132b723b35669aa3f450b3441b560e32447d074cb5536c720a8e8b17e8525eab14e850c74fd1ae83bd54a083a866a813244d51937a12a5668a54649b0a3265ae2660f2d0a92658e2644e9bdae2650983a4c4c8459333583bd5aab3)))
(br 141
(k 7 10 0x4abf48389ac1c8c9fad745b3417e4ba75362be4ba6d2ad51ae2fc45c1e0a2bc937e90726c3789ad76aaa4839338f91d1058f926957e8af20e936ab443f52a4786f53c1ab499988092d0eafd4ad3ea6974d88b83af41aa294d52557b4f438d11fa668695e949277354849accdaa4720a5299a13a936aafe0e0bf9db544b5aa66d444b5ab191aa66c4466a85aeb3)
(br 94
(k 7 9 0x44463c744750eb30d17e961284d15b91d4848ecfd1e053194d18ebf5673712e25d6e18cfd1425291d4b4ca9eadd062a6356929720a8e9096ab1d371f26a4d5aa23c2fa6c7ea6a838f8b73f53525a5b8837e9a49ab564307)
(br 89
(k 7 9 0x4b496bd42c49b7ac748e962fd15223ad12c5fa9d13788a0e1b49d7a9217e879274a38ea94296221ec2562283a045fa0ea59a9facd14a4b52a31c8eb5c90c1d360b1255eb1d14b1141e6a35c9b9ae83a4c41d16274b626e8937c4552d5)
(br 99
(k 6 8 0x325361929b7a8549329b6a99b1f15d8fa5a324b17a896a549b20daa0ab9a834cb41a507115ba549aa859b07)
(k 7 11 0x474d53d4fd47c16f2d2759a2ddaad71aa9b19a6a9fb07083cd5ea23a99294c97e8d741c479ae23e83cb506b76685b9ae2760e9b6aa2c26e2235cb78f8bf41e0a0ce608ab2fd171f485fa1074a91f4fd12d71116ba0e9b6aaa48ea0e4763e4741a60a116ab8ec7c4dd2547e3a9d7e91f1424dc747e88f156d726e3a951532a69926e3a9d7a91f23a4f43c8b71d8faa4478936b87a9271d4da75aad1)))))))
(br 89
(br 141
(br 107
(br 102
(k 6 11 0x9522ca30a3a08a4afecb25149254e6368b624b2351877214a31568ba1a34928a15292529dab1911a4a8bf09146aad162945ccb68d51cd422d4a324a5474928a79ea350afd)
(br 106
(k 7 10 0xa11427f12a8e89936a6c9194a5253550a34526121de4a446ba444a18e8a72c4539164c88b1fcde4d9690f2641fd1ad12b62864aa49bc1ac6f42a9e7aa91362fd163f88b9d87117f25116213233fd24ee07f91a1e8d2fc525166f42896c5d25344a311d37a2d422472514996a7a3464aa925a184692467192d4492c64b69d)
(k 6 8 0x222a928c16ca14688ea95925249b2921be867f08b1bcfeb94ec14468a50a55ca74ee1ec6f23a5b3442db2426b3d5951a8eaa50afd)))
(br 100
(br 102
(k 6 9 0x4ac7455d655250a57c942563a9e8a392c9c2bd4a4a84ad1651a565a24ea39e88b28c5194e5b0a794d468514eaf92a345292524a44a955e49d0711daac5c9382291b518bc950afd)
(k 7 10 0x26e5a26e3a4754b0527a214954c49122e48d4e6996b1424b170a58ba0f4942bf412b2d4f51a09b4a87962cb662292fd528404c54acb462a729ec14d2404a72563abd053d6c93a2e83a15fa4148b9a2855e90524ea188950d4f1d14129e86a488992bf54a45c52922d129d8aaf))
(br 72
(k 7 11 0x57b4415e4529c8b4689d14e21477a4a3562235a30508b29d1a4f49d4c88527a8d688771329294e4962e8558bf457926424f60b65f9ed0224a9d3f54a27b1125a2930929d3b05348bf14e5b589054d482a6a4d55d4b62e450af9a98443c5b5195ea73451ac523a9398a7e88d17f653166a11992a351112b1d12546cd4c24744d4b6a513551a354e2227103b966525293d9aa3516cd)
(br 44
(br 102
(k 6 8 0x12713a4ac443153a4d52a811464e8fd28628e9e95c752abd05794663202714a8814eb545254e2ac6ac051d458692148093d4753538af54607729e4b5f0a3a1a026f22e18c7b53c3d5e8d)
(br 78
(k 6 9 0x25a0a334ca64ac516224ac5349730513617e694595ed51fa4a4b192a0a6a8d52870524afd8b8bd18a6920a8d0b6d553c3c5895e3443fb54be56d3d14e2ae2f43878a745868a4c6aabe4b1d)
(k 7 11 0x7f43d728d085b288587bf482962c527a1fcb14f63a1dc8787b542c49593d8eaa4428d28d6a8872c44250a8d10a469a58a11e3fc5c5729c354c51b51a41d1729d0a6910143d1a3ca1c45d074a90923b17809070df17426929b5ea8c4757220480894c961e8d6289aa35014747e868d0d3d8ec3d7a3153d0999ec744ed7b012caa3a3a11aa79ec3daaaf)))
(br 128
(k 7 11 0x2344b495c951ac523a257251333d46b548e9aa264b61a4771cc8ea5a3d46af44754a09b4ac746d235aa15382c1c9ccac20e953791d8bd0d7a2352d25abd62a8c5785ca34a4a960a62aa44a97a28daa4f450d2b8ea54adae650657251429eb551a12b92a358a2f4a512ad514a257419293d6aa3452b147acd)
(k 6 10 0x13d2826ac945c8cd1a2a4abe4b4727a3564aa3a1c4e89da0a469ca5616598a73438e9fa3345c98a85284356a2b2a56af92c5c3167a355425e84668f254f55e414a1232bd0f61aa3b1aa7b37abe86a7))))))
(br 149
(br 99
(br 102
(k 7 10 0x917a92a62889154852563a6924e212839a89aa558a810714883d9fc388fe8b4ab24388496024195443926419167150b543152926a62c248a4ed491421ed5f2513f92bd4c23d464d453d1253d5064aca5168d)
(br 106
(k 6 10 0x14d23492cf4a6a7a8e92c26caf4696227b3b4b5324655b548f52345898b2d4752a5913d508a1a4c041eca38c87aa2c993451a15e9528d8a83)
(k 7 13 0x10125ac907f2a65ab127a0de45cb56268a34475920bb3d475725891d25a0f67f26e3ac908b2a8feb14a86f1842ea2c9c83d9bcbab903da563a87896d462ec908350956d146bd47a837a565a1b492cb50227a96c4425a9ea9309345224b52b05348929a2af0c268a6c952e884cf43492221c8920d472d588af146579bc7a9843c936d10f651c251ac5)))
(br 87
(k 7 12 0x143b3a1c59e4a3d9dc62a3205954b5444b14f7372ce28292c4454c766e4860e225398bd8c4c94a295924851a405aa49434522a2a0e861254259a0de22c9509628596acdcf6495011bc9ca0c4167a4f5aa4251d80cdd4613d5e93d4d59a6ac260f2724a82862a74cda089d314bd22e84b34d249492a2ef50c52f4a7054684e91af526e93a128bb34f62baa6a4b514f4668952657a46c05ab0f)
(br 81
(k 7 10 0x96a13471513f8d55498b3707b2c48988c1c4d57a334f523c419fd131707f2359a524468c72d445aa7ab5c26f1d998629661223b098089da5ad51aa1070940b34649aaf522e4d50584af6721ea66a2c0d325628596aa748b8629a464bd4cd92cb42c922123372fe4a3560225ac5335070944c9c829ea3153a234629bc7f5e99a17a6a9e47a9aa5ea2c629aa6697b094384951a58bd45491ad5335af0f)
(br 135
(k 6 11 0x3d8a1d251b05116d5068bd505494929ea93858bd4d58b8d56ba2e861496bae42c62e6bbd493892a13270b7171dcd23d5aed53da748887f2764a13a7f8b86a9ee12cd)
(br 69
(k 7 13 0x1fca19513fc5c2e60a1fdea6ac1c7a892a34716ab5c4466a212d745d074694322f51157353fb346b88e89d88cdd1741e0a4dcd76aaa446a32548485aa548ab66c94a1aa2b94043563254cdcee48c8c8d554cdd0e334d550c2ad9a7b6bcfc828596a8f51ea20e6f2fdaa5911e83a0c82a453a41c832fca1a0e6b22e8888384a059b27)
(k 7 9 0x4250a2dc1458b14688de3d9090a7172828eb44b69d0532d83d91e5b8b85920e12cd0598287b2c58a4b4f5109829ea5f111475ea82a840b2b1888b4bd63b254e91d1075598448a6e4d4b6545571717a4694a3d89ac5d0755c259b33))))))
(br 99
(k 7 10 0xb14745b946839072ad62142b741da28d11d4689921e8ea357223a85588459465588d4da1592fd0931dca350e1e80b144a8ab22c554690720e9143d014088b2ad92cd21e2649513d87a3a809a480b351608b5086d4cc0536d5)
(br 81
(k 7 10 0x404c91015e8c97ac9c474c9406c28c901838c97adec255254065a202d550895495ea314d51aa6d21e3d592425ae8d21e6ba76924b5092dd0f11745b248ba13015ea6c878d58486bccc4888d354bd80c266a9088d122a510146b14528fd4b51ac910143ecabd092a75517e8f54965ab12328783699a8926e026bb562f3b)
(br 69
(br 135
(k 5 9 0x24a14aab6890e939495390517afd262f58bd0c0b1a4c14d5162f52f686b7)
(k 7 12 0x2425ea933745c1630548a3a64adc66858d1a58bf4cd48c1c64ace202bd9b82952264a022a54f674dd1e19a91324156fd3ba6e2154f1d0cd8bc06862546689d4b60a7aa447ac745292a66c04c95bcfc334d5524669ab2d23abd3d51e2f4f51aa35692414d5968d54757a244c97ad9ca497b375b8f535505325011a31da1866962910d566c060f27))
(k 7 10 0x2033b0b1356728ea74325018b89147466c061214983a751d11741d56c904eb5536d7999fc5b88d2de0a62943262797e93150d3d4edaa2764f556550b69985b53a2e7924b096685253d3445b8d1a1bd4e6ab0689dcd72dce69b0f5495ae1af31494a64f525162495375b5b96d3b0f))))))
(br 85
(br 145
(br 88
(k 6 10 0x26a8d25af51ea9abf44b6ca4e887a744dcb5ea6294341c51c7c87bd5fa8110f7e87a9fb174ba544a93f45dfa25b014ad8aa9033a9d1a20e8523e83a55fa4ad8ac7)
(br 142
(k 6 10 0x19a7aa9c14190a5d724ad9295080a951e295364acfd23ea55caa423e975b84d89ac7dfa8d08f3aa9425d369d08b3a93aa760b442dc47d6e8d688255a31f7e864a9d9ac7)
(br 70
(k 6 10 0x87b0480a1ec518219b492033519b215ca2c7a88ba56a36291941d2121f2b097a0a52f566a5420e95ae60aa911f4b98213b0f62b4421e95b460a20c82c3d8a2568327287a9d9ac7)
(k 7 9 0x116cd0fd608a3628c520ea566c5c4158a3259ac71fad112a608a912aa312d3eb1c43d4a4b5929d628909a263b25fa1ea8f0c953a2c8f90f958a343dea9512a53b1d9a30460b44484c7649a2fd24235d021177aadd2a2558ecd0cd3f895a8d2a688cd63b14d341))))
(br 104
(k 6 10 0x284af032471abd0e3a4a91b0523a26a8e9d58249592fd11f7e8932be560448e6772be87418784dabd92c5)
(br 84
(k 6 10 0x26cd72fc4953a4688e9d4a508f1de561f48b83a357226c8f2669558c141258bac52245cbf8793f10a57c5c8bafe3a235aefd0938b880c151121e4b60225b3314aa395d0451ac4fac5)
(br 74
(k 7 10 0x2bd1a4dc14fd13343c91a19360af4dd0d077eac40b18ba5d3608bd0d2e9b8eb249599250ca7a3f211362349d4b4a72b4b892cac4060f1757847cac3262e226570751b1450cee11b353f60e0ef1f53d192670790851a3423652a0c94a08a346cd49ac7656cd)
(k 7 11 0x1629d12b35e6aa19828d0d723cbf92851afe6acd0d71929ba1848ac442b260efd2564ac8625ca625c57a3492a749ab3494bf68622427501b29a487a028d49b141833518264d0d4e6b8609728d1252c5115253a2c4b2ae51b438285254e6b864d24855fd0c8e8d747d93217e93320e4ce57350bf519234317e83bf48c9070c942afc4294ad77e91f2fd07172d79ac859a8b)))))
(br 94
(br 83
(k 7 11 0x595054d49aa34d54745951d3569e2472d3f480a1248cd305202d5a48754766a8b1023e8629a441cb6649b50e475355ad553a9051d482aa44c592c53c9070b74f23a82a6a712a4aaa6d16404c950c1d66a82c1c22c5b338a1334c927a8e9d52f4f31d4c4e462cc69e1c464a6c29936c1a18335fa4d9bcaf19e0f17)
(br 95
(k 6 8 0x18a4dd4c829fa629a462b548c857466a63f49ea73053494749c94acb178e9c4264d247440932d52aa4754b534d91d5498b01)
(br 77
(k 6 11 0x8741c95939829fb174740ae4ad1d324df4f8b88bb252e1d4c983a548284a98b2d29e2947da98698bc14d5bec04a7a4e25680d3c80c24c94b92b2034f8b87e962b29d448e0b010fd8bb260f49)
(k 7 10 0x25c3792e950ea414e255505809012026b62880a2c6f07d468fd1bcd323202629011a47ea6a94b351a0eb17b29ad2b07212458809f49ac2438a028b27264a03178391d0694aa0a8ed3c415354687d58ce6568f))))
(br 84
(k 6 8 0x35d1a2360a3f51d52b040b69b1af1d5289b22ea77e91d35c26a9daab111e2957e44488a942dac4fa1ab5345d4ec5)
(k 7 11 0x29cd7468d73249d4dac44693ac109b6b92d24a9d5fb5435d820d7b2cd57ecd24a6687523ca735d8229d62fd10714a6a8a1a9f254ea6d6211a4ec1429e86839aefd11e539aecd60821592fd11d2cb3538b34d55f853b3429cd242835e6a71668d76aafe428b14e8390711a6489b2234f41e2ea7628a7a9c9b35c2960a7ec1c4694a2960a325251ae4bcd59a25cd78ecad8295))))))))
(br 131
(br 97
(br 141
(br 130
(k 7 12 0x96895a6a934fb144b58a2448511b4952b44bb08b344ac9355ca7d1a5049b8b7353454ac12829e8aabf495d666a27a914042ae2a4f4fd3ad669215942d6c9b15baca4419cc50c675accac4daed0196aa428c34a466e1a262d6556af0de5f85faa42397ea307151ce4ce15245b149ba73650da23cbf51cf45785f9c547294f82dabc5489b36a2c2b2a1348acaa66f2a68bc8cfa22d4aa3808a91359ba8576bd)
(br 148
(k 7 11 0xd7525a27d13e8d09f1ae293354fa9582fd162528692149326aa54f92d6888d22cd111a9f57b1427cc53455626aa50e2d15db542beb62960229692295351fa9aa062e314fd4ac6a94a15e8162c84263495b4be18a8519c5290a5b53cd53e244a50a54f89aa9522a714952c0566cd146314af334ce29442a9c5184ed7ea39a88510aa57e9c53e304af14a62a8e0226a8f043d264648ce29b1599aa8576bd)
(br 145
(k 7 13 0x8533428e7a2432d1770d0a73abf6cabd0bb136a3b29170bba0c35217ea94909212c440546bd7e95b17aa317b2196b147e9654f57a2f4a16692d0e20eaa71c546bd09f2cc812950a29481508755eb367213ecd0714d838a6c79284eebd5d9af352922eccd9083ba6c5db5e6a15b1b5214f9222cc9b6baa44daee5ad5)
(k 7 13 0xbd0815596256d7ac50b2a1451952755e86bccc215562a57e1d66ea352c3417e2dd654b15048a951a52552091629534796b548aa42314b12f65afd07ed5c9da86ada2c869aa50c5ccedfa6299c22c5b7eb045298aa30a1a2c4c99cee1c433a9d0a2766750b341aa66a84c52f8c538abd56294c52f4cd19a628935297aa35f866a445ea8c1dd3e314d548abe6f35))))
(br 153
(br 93
(k 7 13 0x63ac44cb44137053f55220c2c5066709b3bc241b506c12322e5527e9234da2e1aa51355094a2841ea8b1519a9554252c461a2220e20ae7141a642aa066aa163b346894a444498b69b54b542c51e18e830849eb114a5214188348ce3352462faa42f8e25166e18f450ab3541c654210e304b61023acb4408eb091428b2f88b1353bb04e3230a12665a133358484f0aec74592360a0d36bd)
(br 99
(k 7 12 0xb112146542d5142cd093a322b2559aa2d42025a2cc130a8536bd02eaaca96a81766b2d2236366a4426c8b5c89b2ad827a929668a329c04b9aa0d16a112941a6d7b390f5ac8d53d65249e0a3d4609c4598d53347aae4c1182bd509628312d425aa66894a849b0ce8d7aaae6a1524daf4cd1a42a5aa66aae232b)
(br 81
(k 7 11 0x3f495936539af0d14a3f62ec104ae6a8f1829b8bb343f51e4d88d2958214b174a495cd495c459a19c52a232108988cad8a8b12b829052571162aa44d51a2648d7a9356286291b2b8287a99c4ee1a23460cd5ead752b44918c59d88b26cad9094dc5cea27286afe56bd)
(k 7 11 0xfd20a8d5589b5883d506a15e8f52f441535419af0d3f54a11a4c91148aac888619a9aa4d4d548a844793609b35489212230d121aaaff350eafd41a959a0d5a4c54629ab2d434157492e862d662e5161b051aa2fcab33c4452911629aa9121a295fa2ac1c45b9ac5c0bf3d2e8b6cf49b116ab5d528b))))
(br 145
(br 99
(br 106
(k 6 9 0x234a91295e95248a6ca293d4b5322123465b7b55838a6c51516a15e9514f5532b132264bd4d8a892d9ea6d52bb13249d4224ea10a145a6d7b01)
(br 102
(k 6 7 0x96cd5111763f51158d4e992caa2840ce496a132b102bb9aa841d4f2519355094e2ec6513e851d536bd)
(k 7 12 0x4da572d0b14f573391722e67214eb1162b942bf42e53e20a469fb6313e5897241543390559a8b97ec051623496a12514e3352a656252832ca1b4859e82725b60a5a8594a7c24ea2d8e1a4d61256d65969fa751fa25a7d0fa7505b969966a24ea125a7d82c05363f454a3211e4590615652b2d15099aa84388613285b1c4969966a1f60a1fa4266b5b143653aa6d76bd)))
(br 93
(br 94
(k 7 10 0xfd146d10f5484b2a53459a82acd63222d05093b7cd552a10304e252521809dc32a2c6e5249e1099ace41075953e6b2d15b41894a2ce220c459c61a95d1496c86de12b2a8ea3e820e8b35524cb2d0329c42da0e6a51432cd4f5a4b06ae9b)
(k 6 12 0x7eb447a9217e84d9fa284849827722edf454841827722ca9a28da7ed461aa513550890a8516222508997aa6d3ecd04b66a296429b4f9a248490cf44ad35449214dcb552d5))
(br 81
(k 7 10 0xab4ad1ad113e13e959ae8d68bd45294d4b5520f284a3448cb5a2c5071478c14d8c54fb3480a2e3153e10196b1456c609c67225ac523e03359d90525a84cd49a9c4a904b47880c247935b16560de47a532b07584a0a96c0536bd0fd548c59083054ad78682848b46c14a5276c568823ca733d6c34438b14d623c424d6c5ada7c4b58a26c8b8288f26c26d833b13622d1f5b9ac057b27)
(k 6 9 0x3447ea7c5393e18a9f40676a9242688d14352117a41972fd0b97edc53e0dabd1355254a4a57acd9c8c5354cd13536a42bd06f26ca0b15355ebf6028b))))
(br 149
(br 99
(k 7 10 0x25a8ad6456d6260973271722e53620c94ac48bae51af524e1468d0c1519c66a11a9f2a57220a8d20aa906b20e0b2725aa2a122026b1168393cd54211694976834daf41ea8d948ab4a66a142f526e5450655cd622cd0b32ae96aacaf4c89b5e94528a44a2c8adec88d8c88c9d422131726f150de2866e55c4552d5)
(br 93
(k 5 7 0x156d543511111abcd4529aa4a6422df0d2f5069b11582a1a14582a857a225aaa9)
(br 87
(k 6 11 0x529aa66a84829aa6697a711668d156a926e1467155b143162a121455116aa0aa90d2a28ee2233d20a88cb445af4cd35b166e1228d41d8c142d52f4cd0d2c59b8bd41848868a4543374060b27)
(k 7 11 0x4b4bd12226aa1294c55459b1108d2a4d1828c111746b45ea4442248d94a0ad12524b60a88a7d8a0bf9ac5c4fc459a26e8723c2fafc6f1354798a10ac55fa7d395e86898b2d284bd0a6d6d8a2959a5ec464ea3))))
(br 147
(k 6 10 0x40463857b14d568852a7d7a3f462cdcd79aca4668bd3342f4ca334b65cb1427d8a56d7b5535e6a2a29f35e1b11)
(br 99
(k 7 11 0x10a83589ea6692d1fa1d65a1d673655e9aa5451502f50757b2aa3551726697b399ac5c11b35669455e9356a85db562b291191072d1424dca57a13541a84910a8a8576711069b668bd0714f8464bb3d334bd41a845da7a8aaa5ab11)
(k 7 10 0x314d12f44fc4411ecd13ec5558cd21296af57f1721a4551a222d51ab1554848c5d8a45dfa3146698ab32f40b6916297ad105b6282d956c54f8cd2f507110fd31471558d52f4fd41c5eaeaf0d11371c66abd948d53350d1364dc83abaf622bb)))))))
(br 93
(br 145
(br 104
(k 6 9 0x26abd12d4eb542de0a1225bcb496a649087714149a265aa91022a490a12714983ca4e5a9d6ab5c86946242d54e85ed049f09f969325eb566a08b4c8a134af4d55b89d3244592a4eaf5faf5)
(br 132
(k 7 11 0xb10ca5953607fb2d4424ecb355c8b150a9459a6a2664d96eb186bd42cc9f7a94a2848b2ccc71432f1427aa7e6acd01969345969191663e86516e419d537452961a2ddea0ea9b152508a1185650fa31ccb014dcbc196029f0f5154a13e84c946654382f9068099536b19aaf42a65a2dc5998e2757a9b04d19432a6cb396aa6921267a9f4589522ecb452b345987d4daf66ad5)
(br 76
(br 122
(k 7 9 0xa0a565a9b08b27d9a0d29d16f6326d7a25a9b6ac84458b30554dae47e93abda092d1169693afd4f8fd1565ba75630d17a4f9663549f4d8a09aa58d2c20cfe3553733458505369f0554aac44db565b35)
(k 7 11 0x26a589364eae40db3526d72a50a54849da9f355cbf47e92ba28a29951b9a90d09b97cd54abd1112851616e4d9428b8697a26c9526aa11a58e2b2a7c3463d141374586a944445b936bda292196a5499a5a0ce63d3d4211f4f25a9b5ecd65e2e488a6c9697a50cd43f936954fb3426e8a1064aa6e5a35c3365a9b908bd2945eb3459b5e6ad5))
(br 69
(br 122
(k 6 10 0x2c4d514a5e962fd0a56a8439fc631549b58cd42f50d87a429a852af56e16386ac44e962bd7e8a52c49aa42d50e241af537412424856e2f5fa2949f14ad514550ac66b4f)
(k 7 11 0x35490a6a276924d4fd3052a2a60250506bd2824fa0a4d5aa0cabd485fa5049f14550ac61aa512a0c64da55622673526d4a11f5966aa57e93582ae4435218890d52850a7c2de422cdfb655e840a866a223210814daf5aa254bd136a50a15ecd40ea9b09b4aade224354a5e8bd2866b6516690a6a5eb5666cd))
(br 62
(k 7 10 0xb11363566abd0a52a49ba28772e426ceed71499abd5630d1aac71aa1aa9b5e8bd17ab117a7aa7c7a97ad59a8c71355c9425e9ea9f1ae1427f3f5721fcfd7aac61b4f135162d74a95126ca2ae41dd82d7528a57e89aa6d7a2f5356a90d2f419d62fd1625e895162bd60cd5eb41)
(k 6 10 0x1eb0d03a92634a6d723d4fd1515c86326cfd7ac35629512d888c986966638952852f9ab346389527566d50b14a9429a859a54a1669311032f1ea692c536bd))))))
(br 153
(br 130
(k 7 9 0x5b488cb43a86158c34fd0fd43516a515226c6aaa6560a9304a48d29d87a6d7a68cc44ad0dbbaa2304b92f4a512a649725e9ec96831a561a5e84a98cfab19a90f2cc649aac71824e90f20d16bd0ae0c6b59d47d2226158c3536f5)
(br 136
(br 106
(k 6 7 0x6b99a951ea9d17a7d0a96b87f14b350bd41a6dea2549d04d9aa941c52aab66a2c2a49b5e92d958cd2f66b09)
(br 102
(k 7 9 0x294458a8a558e132754be1b45242a88a89fcf6f509503f1dd2ab7908751ea96a558e0eac72a21d4954d984544fe29438a556e4da2e1b650752565a2644088b7aa845965aa8a54f61e4a7b1c38a9e8b4265f35)
(k 7 12 0x4d952b90b145a124e8a93ea9423e4d9625449bb2858d44319362aa0cab9aa55724d4a893a26d16b908345ac54b0d10d4590d4a93a21a95648c74ac3ecd43f8832fc7f26d164ec3562f526a12f2d89b41cd61213a58a542f962a105f5082f90e8358cd458a6deabd)))
(k 7 12 0x4b5090934588b66c8425aa910649a75aed10ab66b1c8ca6a4d99abd0b16b8b1529fa13b59a9416668cb4d22544eacc4653ad149b5daa26aa55e8a492a529aab304cb549596c845b9fa254d52c90f20c41cbcd54daf44a8b72f5aac712a284bd20c5ea54f66acd59a13a2765663ac4d1135a3c85eb29)))
(br 141
(k 6 8 0xfaa53442cd4afd13e4d52a29436a65662549d1324eb5da2d507ec3d5e22d3552af435536255fa2666acd06aacd16255a305)
(br 132
(k 5 7 0x4ec55350cd2f4d54d8d5548d5166cd14b41af66b11)
(k 7 12 0xcd2f45c8af5297a6b9eb0510d529777a90f2ee4fbd57a4bc9f66c4409d66c44e22fc52a0d364850f1af1154b5449859926d52f46697a7f0f590a2a87a6e52454d726acd2ba4f962f588a6452858abcd716343e1ab91ae9d21e43d16a58285166aaf2629b5e8a5166af35daa0b13ec444352a5cd0c43e0a52d0f88a6c88a97357ad044b44a52abd829352a5aa4149a952d56b87f4141aa633e97a86cd5ead1)))))
(br 89
(br 141
(br 130
(k 6 8 0xaf13e48a848b2568092b4049145828523354354e192af245a3270a116250a74124deaf8b8a4a744ea6a52ae51614a46d25a2d7)
(br 148
(br 102
(k 6 9 0x653542bcd79aa947e934628a58bc04398de48446a426f17afd1226bcd5163144d9ae57cd45ebf62e9524210a8da48de6488d11243d1ad53167a2f448a94c97e82b91a9127c57b266aa7)
(k 7 10 0xc508598992bd1aa87a741a32762a4427d7a23449d3b4f9229d8a853a7ca4b249da45faa513a7e8284fe1a4a545d24956ab5c4e99211b356281ae8d9a96daa0ce1c4a76489908538b453f355e901314a4b25fa096d0daed5192fd378a9bf61eaf))
(br 139
(br 102
(k 6 9 0x3f47eaf47eb24102954db54236ca3249f51951594ce1228b4d846a44a8a7c42b24e62348913e955788914a46d44525424a9aa3f51a15e6352d95af35)
(k 7 11 0xc5202bd35413e9d8a84693b150a34f9930d19280bf676a51aa13ea58684fc3446b14d5136bd9ac245284fc34fd163154eae4468b14e8a5058d254aa9046ac4a5a8a761a4d49aa94c97e91512b2d07f98a9296a75aad704f9aea53261a32464cb416c959933746cd58a28e2e53e64b150d09fb2cd57a0ff370d746cc44253e2976d6bcd44f8956bcb5aa4b53514a48a0264cddfaaf))
(k 7 10 0x952e45893e64cd4968c99ab144c57a90a6afd054d054a504a584868a9452a753e6483450aa512aa911a58887aa3415954a9d6bc345282692b2d4f496a75aed521a6489ed4c9f09f4d9fb655e8648469bdaf3313e6bc266a292596433d4d5aacd))))
(br 145
(br 99
(k 6 11 0x45b144058a6aa6c4692d235ab09256648969654b5168d8289510ab121e29d928d7e90512d4aac49aa0a96a358ab921e26aa11394062e4051684d950259592314954d496b251a4b480a85aacd)
(br 81
(br 77
(k 5 8 0x105192f5046bd502cd21264af42359a5e9c4428c9348c95ea5412b2d5e93b4c58a8b8bd3161301)
(br 157
(k 7 10 0x9aaf484b142149d2f4514d2b13261a2f5faa509acb48b998fd3153526a8d0fd5e93914ad79ad962e2cb3584b344253386a6a55d338b9652dc9693a8d688bd192a517a4eac45e8b1528b14eadc8b8834588b424761a279424d68da48a0a2f654cd2af5)
(k 7 11 0x52c9c4385c5ea8d0d2b193a4484c045e9094b5ea26b096691608d2f58b091654057aa511a9ea8a2dc64a3464b14d2f512d9994953e2e4d612cd1a2235ea2959ad72dd2c849ea668f534509438d13d4cd255af2b)))
(br 135
(k 7 13 0xb152c3486bf4a488d539a30514a6bb545c890a94d76a9fa524a78289da9452a0ab90de589a2d70b2d254b09868d509b234b1a4ccc2c693090b916e33ac6924f48b2ac9b90a562f4b1869fb4108d2acd7a09316ab45ea9d0d53c87ad250d4e823692f543612cd)
(k 7 10 0x5493a7319a9c92264cec2959a2a44ee929d6ab5c245394e84ea44c966aac3344e89d102cda492ad56b9929b0fd2b8c5348c54151a588fd137051faf50ae2f4d23d4629073546b36728b07ab5d3a2a49b1ae9d9993919a7a9496ab5d018490535c62a0b01149436764d868cee7241426e92d53d5ae9d398f520a8d2c47aa0aa09624259b391fa66c051727))))
(br 139
(k 7 11 0x2e4f53344aa6c6a972d70ab5c99a434f509546b35ae7f18a5e8bd10d8aced4a2f480b161217a32536957a852d44c50f64fcd59a275053d49ab34a5a55aea30b69b85e98a669ab010d2469aa6f26a469aa83ab82358a235aa4d57b09112f525a9ab3696af20a6a89b2bc468bab96288d1512bd1a8315164962951366291ab97a89aa04c935494a6a64a359ac7)
(br 136
(k 7 10 0x86ae4cd5dc38b544e94a13eaf5e9ea990f563a963d61e93d040b94ec169a2e4a586886a94d56b895136c70fe62a2c938954da75ea1ec628f68b07145b559b331ea4d57a27d9a3349d25a4eaa5aa09f3f8d3372e58b09)
(k 7 10 0x3345291a4a906f50f54d9ae5189b638d157c544693a6a99a4ec3551668abccd62c3c2743d58aaf878c710f4d8f593a76662e4bd3d47ad74939ae7a913410bb151ea29aa9ccd730d45852c9c49d06f535c96a1a5eabda305)))))
(br 85
(br 141
(br 130
(k 5 7 0x1394b4a19530d13e28e1a3f464a8c51895a1abe2e11ab9459a2d7)
(br 139
(k 7 12 0xd72035323494895589929d2129d89f3243393e8d5789ac24b91933b0933f89f51abe2a09551abc64ae65ac525a424d74e94357b5426cd7589922e4c94a8d712ac952c34193334d98a3261a245210d7469aa16d3f230c94a8ee1d4914ecd745ccc6291a389022bd2a4fa8e6acd149948af9a8a18c999a156d17264cb4a1abdae504b109f6096235d7335149408c50e2854fb2676fd)
(k 6 11 0x334d53444f99219216e129f6684fb35af3504dac61227d726684eac5ae254a513ecd64c342548ab454a35445b144ad8a95027cc93ecd58a6ab455e3f46895ed56b89529d2b0c5a7c859b29)))
(br 99
(k 7 11 0x234c13f45392d80b1480b544065a5352d6ac24469aa2650a21e64a646aa6a96a454e1c4a76290d4b5454d4d525b2112b889c409f39a6e5ac94a827e22852544ed064f8554692b27d033521e80b5542cd)
(br 135
(k 6 10 0xf51aa7ad050919a16d29d8a9d335eb2120a2a426cfd7aa75621ae9d648a2a121f5ea9b6099b0d0c12748b86a126b846b14c10d562a75ead1)
(k 7 11 0x33539324629826699281172a9182849ea5c82066a532429aa44833559a8b0a945cd1829fa0958bbf464c36762942151a4065ac58489593ec12561f53ec514a5b89f62b444b52a4b5a2c97a8c51428114b3262e1a4c5326669518a9f669050f596a54a505ba565a8693ac908d7aac455d174cd2a4fb35aea3))))
(br 130
(k 6 9 0x9f182628a55492b2b0a5589923254f0d1295289f404fa26c80a9682bd0bd4f99227cc95292d48b445782848d3494b176090d45d6211a52b0452afda2d7)
(br 139
(k 7 12 0xb1136c909d1ae8d6096527d7e58a942c6122c4c96b8b1324305365890a57b5d4b0d0c957816e6a52b045f95ec96bbf44699222a9aced4a11b358484fcd4fd2c427e2a27e6a8d25a7e9a2c957b1464a6a16586a6b3b529352ca80ced5e0c5579369bcd612bd08d12ac53f65215efd648284d73d93ebf13b46942c10c935d1a4fabe6a5948d26c46937352429a8a52149594bf57acd)
(br 148
(k 7 11 0x27cfd12a2bca51f53ec517e2958a4a8bf315354fb34578c12fd4a08d9aa958ad1123a9a6a64854dfa91c050f3266226a5392a4d58b731fb0f57868a7c22d41808996493efd5288510a4acb4fd4d59abd)
(k 7 11 0x3f435e6a648c94d44f9a284a4c8552c34214a4a6a42a961ab10cd908a52c4c99ab149a88514f353150e3247ec0419365969017ea6b31425361924fc345953f355287e936484fd4d51b6512a4f535538c9405375327d9abd))))))))
(br 101
(br 134
(k 6 8 0x2c42cca34ab251b1625b89d27e9564ccc4bd36468c12e41f546b195c144a84ca12774e881152585468d60829d2e51a544d96e9d6483d5468d152950b73b8fe0ee7d4da756323)
(br 144
(k 5 7 0xc93d422e7a22e3a475234c89348c9da46b74e89327b1127b23091926859ec7552d5)
(k 7 10 0x5bccd11163233f45ba863185d2328108999adce624a732673d88911116b716f338e92514f3d91b54648c97e840a469d325ea27654adc8c9524eca95bc741131d54c440ff254e8234993bc9553236a8276470511a23562f5a4acc32459ac5ea162a0a7458d742b27b2c53a2c51ab3828712342e8da2bd1a4950908d98ab32911b234eacc28b25426464953d88aa5ab2b)))
(br 93
(br 104
(k 7 9 0x3d5291424c83ad64504e23d533234e85d2dc26cb77ac8d2b1d14325e9bbf42ecad234ac148c8af9486f8ea4615f1d1fc2be3ab74a9230958f95f1d548b69eb232b31d25e8ea771911f1be3a91aa53ad5)
(k 7 12 0xf5414d527492a5288b342465789b8da659a16e9d1ea23657b349d3896e956ac844ae2224690a963a7e91142488cac22e3a956aaa44147aac53a3f48ac74b15289292b1d1227a92b1111148e4aa56685292a1332314b1138d0c4c88ec954a4ec649d8939188b4852b88aa5aab311f3d4931524a926b799858a6d2b8285047d528a5669629b049a659a2749558adc588994a87711d99893a09bc9952aa6470d))
(br 89
(br 145
(br 102
(k 6 8 0x46a1446bd43ca3616d3a6f0f5a48a546e1b331428689d4cc4c56ea1d95eb1725619d3f275ea2364ea3537251023d51a4adab09)
(br 78
(k 7 10 0x2768dc7447541494b6a508da4c141374152a2a1468d7a8a514250ca37aa363ad10959564dc962a45ca4c260a2dc518a98da145b9468d91752cee1a28c494b6b77aac49e8a18d9432dc98a4a68d5d56485170eed19d84fd6e5b2adea24a5b28e56d5)
(k 6 9 0x23a95109829ea1158bbd59246c84bd5a28d1361ea8d2c62e4c9a2a50fe2556e4acd146b5446d6206f3451a58c3468c754a24a95d3492c748d84d4c88d215a29291b53cf5aaa9)))
(br 141
(k 7 10 0x274af1aa52992cd0d14694a276a5a8c34296823264afd0af52919668a5325fb2910a26d2a6a8fd11acd0a9cf552d5378af12a853f5922842a6ca94abc94858c5ecb3b52c74529924e8aca754211ad529452b255f052868293d27aa96a99b11)
(k 7 12 0x2349d13a469626489d55c58a8c6491aaf52c342349d58886a8d92f514a50d92cd0a355e6e4aa4ad5092a2eb14e88d2329d2bdaa4951966ca47a8a94f5aa12b4124a9eb559b1127a4a94a6a850d268aae51a1a2849b458c3452a3546505252127ac9ca0a2e92d0d3b05)))
(br 85
(k 7 10 0x2748d136cd3f47e8a4bf5926aa2c6692b4688eb353626cb97ea548e9724656264c3452a0a235aa287053f592d1162889fa565112963a475aaa90f54e962668b128c1dd3626d629d3361a3348d08e9f52e275629b1ea45d46b74a87d14a4ac74a327445d1ab7688a51154754ab91154753ab124a90a2e24a8d6889558b555323)
(k 6 9 0x484608b1828bf6a9436685288940b0457b25fb17082a0426d16a56089da959258c34869fa6aaa4205236a90d4754a41486a9582435053f592d1)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [103, 120] [105, 117, 123] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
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
