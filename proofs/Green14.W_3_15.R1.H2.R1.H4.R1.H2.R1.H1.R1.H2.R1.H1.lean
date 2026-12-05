import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H1`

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

def rootR113 : Nat := 0x20401000000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000001f010000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val ∈ ([106, 96] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([100] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 140
(br 114
(br 119
(br 102
(br 133
(k 6 11 0x970fa4191f4ba8c9aa2ea108d5eacc468a14cabc264fa86829676852bd2e27e879ec871bca525b59055448fb3550a9c4394a2356610aeb5395ec3)
(k 7 11 0x13317f032d70d20210ea381b3c57a4e87a1ac316620ca1538a1518eb29e0e2fc8da9c50a8e1a0e62fca145a9ca3679872f03da857e132a167986578cf0a15eaccc32be0217acf2be0f230a34b93b28ca55f93907322e665186f75d45424ecbd276a2a86022f4a73ae0f17))
(br 97
(br 87
(k 6 8 0x2a4a5090a168f4cad44c842c848747aac42e2643a34444f34390d10da5c2d6e23cf3222872dd1a95)
(k 7 11 0x428a91fb1f152bd214ff330894388b1fd4a1fd66166bd11ea51233fa6d6a1e763214bd10f1121a428fd88a2d5727043bcd528f8a929451d174790eab29d0a2542ac8d43853952877ed2e222a4ab29d7b0f05395711a590a52d4546852956859e8ab29c42a965a4845391155a1c3b96e295069586893a462a493aae5e770b321d1a4ac45faeb))
(br 117
(br 85
(k 7 13 0x1452cca114e21da22264a2e67245d0b2d4f488a7a087a5c453d3088bcf50a7d10e3c810f4b8898444aa485468794bd272165a0fa529842eaa48ba167b0712788929089acc9444cd51a113250a123d1a41d4ad1968851f67b030fa9391310f27888a928327979372dc554ee50c9e46fd22229e7691923b590348e820fa42cf62f0d)
(k 7 12 0x5049dc0c854692d282fd42d1150a1c5090d41a0e19c4cc1c5709932a1e16af20e2d9074185190f0d8b8a54f414b2da5a3ca59f452c34b521a2948796a8616a71420fa52c2d1110643c0c8b88788a8546272a5c2cb525a2961aa153b3c28d664d92545d2a297112bca0c0cfa2347d039bf65f3323695a16a725a86c5d4212f42cd68f26d6ab7))
(br 87
(br 121
(k 7 10 0x1f556454fd50c4c558871751627a9527693a1e0e48c91cc61a48c21d1621cab3ec9dfb4107d4a84ac1c87418a30c256516875084396d7f331fa21a7e92d0e2667e9cd4a29440c852e29485a1d065fa9c5291a2fe7608b52902a741d47898a3a46fd44e4eb5)
(br 133
(k 6 12 0x41d2110e2ae7d90a9c23566484fb250a196a7ad1038acd1a14b4a94643a34ab2dcfa25cbd15250a1d4e2343eaacbd5ad145390e2647d4696a11f4707d68c1d561a25acb54313)
(k 7 10 0x10d24a539a31106b8188325dfb6b1064ba4a539a3071a294a464a523a2921136fd12a46943330953ec9420e6b4a93d4b4fd4b8fd50b44b59dadc4ca4a40cfd3e9a286832a84309f43ec943eb462220f132fc838a0c9dfa86c8646ab)))
(br 92
(k 6 10 0x2851f0ab97a770104baae770742d032622fc45a2eab266b34290b8f8ab42e073d1a297a2e18c50c5c55b46172d16e2fcb724eab978689dcb2a85e605bd2d2f1f0bf2de664ca8646fd)
(br 82
(k 7 12 0x25a771565fa143f4fa68c444b4fd4350e25c999cd7ea1050ad4d15b97e10e8321abf538ab2663990abf3f8ab1a25aadcbf81885a0e29e367f1035fad42559e50bf52f3b04d4d90d26c5aa1a8b508b50f33987e9cd0ea15390328443c5c1dca143b455611739a1c8b9ec8baad7f2714640ca1077519161f4b53fb455645d7e2aca12d45aa2c859e67e96a5f8fd509cd4f13)
(k 7 12 0x1a250a8c3f62243ca35e8fd5f8bd222fd50a9c4448b93929878d181aac458f322221e06cf5193b26aa115922b3550851bcd06bd21633dfb115385d1234464e7f14288a2c8aa8c88c0d567d222919e61e697538a167891a224f4fd2f45d2227dac9fcaca4621e2297558ab22e2ade7210a12ae4e8d92e87111679338b9e6a39890b4443cd7a7d2d42f443c45462f47d28d42cf07d344b581aae269b)))))))
(br 95
(br 125
(br 107
(k 6 8 0x16e4bd294ed26a30a340d1e4b9174282d9473b0b651ca526a523a97a464bc3fc8c51adebe1032d946939d88b40445ae62ea1)
(br 102
(k 6 8 0x1270a73aa4f2f14a50c8c40c8fa8d273b24e91850ace5eab10f428879ed421bd462c6850dea155825e7a510e24ad054b17)
(k 7 10 0x142a711f9489779a2e710f345e3e45e0623f4b4cd0f22f0394c7414b40cb6955188512b1f4bcec12e3f9ee2e55893161595265bca44bcec1ece65dc5ce32712791a5e12f1f7983fc9d0328c2ba5e7624f294ec5ba4f2f09738c5e5a48c558955b92749ca44b926f37e89dcccbb0f34b9035bc7c8fa070f21e25e071703aa84f65b87322c7f4987b2acb7b1c9e3ab9)))
(br 121
(k 6 10 0x25c53aed0f07f284bb53850a9d173ec4c1ce365da1e25d6a12a4287350a1e664cd0f2ee2ea51179e8a72d5172665ac7e1e2d5337eae4a088ec36662672b12abb8f9330773eaae1eaf)
(br 129
(k 7 11 0x9296b2724a4ce4e87092cee6e1f4b94942951143cce4eab09dad5332ae4e4ccb510f1f8e9254cd722051b6badc21e3a1121025b96cfaa3116a16b899916a166841b5d274746ba4e6f08f21cb655ccc3e8e28ead54acf157419424b85b2dd4628516146438a34ba95764753d3355717)
(br 124
(k 6 10 0x8710f3b1fab90fa5ac7c1f54635d5e0e69520449a2257a4e7d0e6a15389333d6b130b94b8d725ab913b35e5aa55d92d2864f17)
(br 126
(k 7 12 0x2e4d7a5a4caf19e2beb2c9d271b14a5cc7c67a1e33c67ad63f1d10e5386bc6d6e49c3ec4d5629c950773e92aa567c441498d9ce262268da9d272dc1dd4acf5a82ed4a5794253a1ccf2ae6649c52942d7a0cbc5c893ad5335295f23)
(k 7 11 0xde5aa2ea515689a46af09dcceda2862ed705a916a1215ae2d5724cd4a266a50d6b935cba13b52a14a18bcf43d9114395644497d5455a1e8da22a15393b2bd11928a50a7294a32ccec1ee66aba84254a1a2c462ecd))))))
(br 103
(br 129
(br 102
(k 6 8 0x712a424f0f3ae82a12162550622d42af0958588735d062647d1bd1750a8c2648e49e1a49d1743542ab)
(br 137
(k 6 12 0x23468a94a114ab504694a5b8b8b520ca111d9fa76afa2e2d68e5b6b9290fa509133513268d1d0ea311a16a2d67707418439ad42af24e22e93a3caa578a123d4a1144ce0e54e2e2668fa396cfaab)
(br 107
(k 6 8 0x25c94a3a930994b84996d0b3ccf425d5220c9752883405428725624b1da5844ad47d9d83ec944ed353ec049da0ef2224a120d0ea3)
(k 7 10 0x4ba5425c7121da34710f0710e1ac875094b22e8325d2aa512a09325e7a715284ba54a52850f270791c67a23d4625d0b4a8a112e85a555e28c2555e51a0c44a5c6894799a850f1d1565b89323c35a867a2a4a511d4f4aaa1438a52ceaf2dd2a15968954b708987a1c4f4fa8ec5d46eb))))
(br 121
(k 7 10 0xe6a70a153a8c20c895194e0faa347542870ee998b525d4210ea321e976889716a50a2d4ea513144e361471f2f483a8666116a193a6c2952e12e4daa4a52d8548a54bc6cee26ca75eb0c41a561f61625c3e88138ad5162268d4d8874cc43b0c8694552d273ea3487a5d2a13199a8245a1c45a543a8dea3a8d42af)
(br 124
(br 62
(k 6 10 0x456971f41d4515e5ab0c4b95e52d6d45d46d715e17a42d5e2d5273f3993f8a8454ce83abca3a5c4c5095628ca7398b51cc614f48fbf696eb09b25d5e558b2d153d5096b27)
(k 7 12 0x2f4fd0e65aa4e28c46a6caf132539ccb5898b5255862d45ba3495285d646d2713261c7c2d64e75a3c7595e51b5ca096aa12adb426d524084d9951a30c3591a4babd2a26645a6c4b4ea46abc14f2d3a97a46b5c969279ebacb550d640d72eaa4e21745194e7312eaf4a83aabd3d15e939528d08b6baf54345))
(br 126
(br 75
(k 6 8 0x29c3ba229b1362952a53b0c88b5c296936b89557a3a1869509561d2e230f11d5a88e9c457a55861454ac444ac75a31f)
(k 7 12 0x55c3d1b126eb0a32d63e8d89fa5eb520c1aeb529e5f1b41c5295e2dd074dc8ede7313f5a94e24ca722661aae1e35c8ec1c4398624daf0f459231865ac7dd635ca3a231314a24cbd439af0f11d9f86bad49f1f51d2c1414dabd1a294932bc4992145a9d6a22c90a4caf55c9c61889045ca54a61a5491b451a136d122556a9))
(k 7 12 0x132af8989fabe1605b4ca4c4cabc9aa865e1866bc3c43c9e2212650c6d0f2bc8bc9c619ae89a16294af15ec314257946d797db51a35c4b9f49da941c54a0b6993ea4c1652a24e594a44a9444ba64faaf1ae528fa42d1308b6bc6ed649e2ea19e89915e44d468d15e618890d6996bad41fc3ea8e261fc8b6ba857a2241be1688a8425291abd1a44c945591b43d4a21e9557b0c8897a10f2dd554550c5d9b01)))))
(br 87
(br 121
(br 131
(k 6 11 0x8d29cb508b09a7d2d5365c893ad4975389896aa7979740ba7d2854e0ec8b13d6b1317220cb9998a105d3eae68214b85a0d4e8725a48445c3c4b87d46d1682295472066695)
(k 7 10 0x7ea63571214689b5ad1c30d2a505424ccc341a1c3f52a1029b42c2e4debb90a5c3e92e559425a895282a112a25682971425caac0faa72e45c93e4289ad5fb2712a5ca661294ba558629cb509559b0e1644c770eeb95584096a4ba9c899472954e285728714e5c8a5cc62aa308eacd2e86a55170f))
(br 124
(k 7 13 0x9993d7e96a186b52845aa46ab89c9c40d13498a34a4bd5b897a9c4b91b2585b5c1ce5e4b61611a5acbc4aada49c8cb6c2d320ba09e7e9f51a4b859cbd6a9308d9283ecf4fda094e879d83884f21cfa8d081a4e933ead57a246991f43aad4505424cd413ea1c504bd3e9ad57072765e9275b93b3ad0e3acde2dc9da1e66254439729710b9e9faa14c89d97a7d0de26526b95a87d16e4ba55871f)
(br 129
(k 7 10 0x1847d469064bc1c9385aa0c978383f4d69714689ad68e932762670d9493b26668aeceb4391f2773751adc4b899a836743a6e47513a3888cdc5b91e8793913334435421f5a22e4a18ea1e0eab1d6688a35a88717b1d24acd878b5335af0b)
(br 126
(k 7 10 0x47c47d2a899d430c4b952ab878d130e3e89c44172ab12ac38781cd2ac38fca483a3e18643d0e8b242438b9284deab9388729c9934447d06c30ba328eaab5491f1bc264c38f8de8d2ad772f0ab24e6f242aba4e0e24c958f8eb2ec1bd2a49cd699132bd0651d55293aae5f23)
(br 128
(br 102
(k 5 9 0x1570f10f92c4451e668792655cbc284a5a28952364b0b045d55562548d92c8c46a1ec3)
(k 7 12 0x87c2ca31564fe1626647130b716a939d8a14386b28c9593330ece87558ab4ccbc8584aadc6196aa516a939d8855590f94849c4c994ecb3a7eab0ab87ca44c8932ae27232425ee1e9fc2cfb3d2b24bd239992743d861f5234c90f28c21d0b48d3235d6a49d8713b6a34538acc94b530d1a10b48eda48eb2654c821e0f3b35c5ac9c4c8ab30e6a8888d24eb549c4cfabd))
(k 6 9 0x1655666f0b0caa0cbc436169916e1a25d234b5499652970d038986965da3468a1a8343cec85a5e2a4ba1d46119454d050eab))))))
(br 107
(br 125
(k 7 11 0x43c2533f0a9498935ec3d862068f5b84a56f631261f54a5087f22f3f4d96d0b9e9e443d2630ca55d88f294932856e20c9317a49a2d4f2f018ebe24cbd9fc8d0b24a29603174d85e94221ebd37c5c87c2c43e5e9353b34969428196e1299fd1c1fe7f3b2523acbd26a3)
(br 129
(k 7 10 0x25d46344a1142a311f51a5e8e9311f6888f5a85ac7c5a8aca1da30f59c2c27a835287908f508999d6a137b35362848d20d1f11a5f09acddd70f1368f89bbae1e8751c5c419264786f22eb54d89306f2d6529b2528ea3e962844068e8f23a294a19ec7d0e2345f0838ec7d46b7)
(br 124
(k 7 10 0x61a2c45d4eeb0b721d524c8fd52aec1f63e4b62ea314a10e8ba956e0fa4596f4b4d83fd7d1f0bb3ad332f5991f45c8f9267d51a3443a161f47ea6455e7a52dfa90b0e3e970f64d821d36553f86f4594116f3345c59955d6484874b83ec7c96c5d46a1)
(br 126
(k 7 11 0x30cb7061a5e3e87a1c24cb78fa8c499871323606b1e696938785ca4cb517225cf210eb99eb0e3f29068c7d0f518c389c44379521cd115083b9434b1a2a95191b1418da1ea1538a7264a523e37a357622ca714b87a8d262ed1b0fa28da28d2d421c838da856e296087a5aa4b70f0998d9cc5288d20d528b13252841aa4a546aed872f)
(br 128
(k 7 11 0x10b1324991b22ca350cbc1e67e28e5f3b2263c93346c99c3d0e43d4711226294bb97917518871771328c5296e1428b5997651cbeda8d0fa21d175293225ca52652642d6b2773345d0a42c48d2f8ddad3316e4d9471750cf44450e222499468d92850cbc2861f0b538459361ed46a18bb344693245c5dcbd3f08b97c6c4993244c3d4e0928b2249b12f35a656a29d1723687a1c8b92f45d0b53b3542bd)
(k 5 8 0x12f46a1c43a9450932b31324f4cd8ba6c494b959a4c3e89b5a9492e542b7))))))
(br 91
(br 117
(br 151
(k 6 9 0x8f2cc7d2acb50de3e9565ac1c2ae666196afd0ac94a5b4a8935c87712a3e972931262773d595294aa1566fb1fa0de9996afd3ee3620e7eccc47ad49dbecd6a1)
(k 7 11 0x246a1504a73e4fb0f9379f63e55694a468f14e4a9261bd42214a17c89ed04b58193d12959a55f75f1f642d42558872ad1e3ec21e82a12d42554f11afc1c819032867a25498a84fe0fa794842950261a551f1713b16a93285fa818a10952848f9ec0e2e45ca0a164f62e792560f3f))
(br 97
(k 6 8 0x12714a5a8a546cbc4b62e2d63ef90549769524e5e106a91cc4d92abb1a2598875c93b1349d96d2a978fbf4059a54ff5f9382cd2f3d157246fd4b88bd151d5da563e2cc566931b14a4aaee5efb)
(br 92
(k 7 11 0x6d1f51722e495174b957271469782368597cec999278ba867b011273f89d91749e5a296978ea563e0a1216768da4e7f9783aa764a51796a3b1f51bec9e92a5193d03c8fb291f67551c763f0323647d0307f1be4647c6f97a866640d1f13b8fc8d2f689272760faa3256531f4bdf6fd)
(br 82
(k 7 10 0x47ca125e45d46fb23e23f297d894c7c5a52a1349551c5e071d0fb8b84352b079f80b6fb4abf63e5b48dcf450bf44e54b51bee5f3b27a9992d4f62e5a84bcfb6d0852862f3d8085a9dc3092e39a85fa0953e91e50bf5332d6060f29b254970e21ad424a9fdf727)
(k 7 13 0x2851f12a508a1478a18fc0c12a83c0e3a2ec50c04fb4cc81ad64e45c3882064f5aca5173c90e45e432747804d9ec5e071d202405035a84ba55fa2031790c9e7e3e494bec949f7310d145d332d60628c5192e957dc763e9b)))))
(br 83
(br 135
(br 117
(k 4 5 0x88954c31865186f66c5d0b)
(k 7 10 0x12e951164ac9c4b4932e893518499764eb924e157472968ea4f2f7e893a3aa179a1c49942555595ea2217a51e5b0b1563d8df171569787b8bc9df6cd0932ae5e2ac499572f7e89ead49ea142d54b2d0aaa055911540de516bd087294fe2948745a85e7131260fe66a257a25dfa0feab09e4aa5c1fd12bd7992d2f420d7a9323a499594750a950994988bcb50a11d5651267112855eb35f6c3))
(br 131
(k 7 12 0x11b49c9384f85a2eeb0854399a066ccd42eb8b843c9d13798eb142a51d69382967aeb50a1c3196a1f475cc55621cab50c4c22e8710a49e1aab75b36be7f087335568589e99aeb8ba3c90a26669d63345299a9710637942eb8582d6767325c2d4a185bad260eb448eb2ec4c2149dc34fe0de850dea175b35573f045957131f655916cd99849bec4388733516ab93843a0c43aad772f)
(k 7 12 0x25a8ec3444d3b4293b44d275089e8832aeab1324ec35e8aaa1442a229724ea28939beaaa166c040fa47a0e26939d64be764ed1349ceb508a1142b91279ea5ea5968aaa8b1330d7af90c324ea50deeb4a8b93ad460eb429fc28e7f4727e214fe23dd6a50bd9f87f9392d759bd9afb)))
(br 131
(k 7 11 0x43a6ccd09585bac7983ce4e1fe76935c99a3f49da367f11d2e68268c7d0f43a5c2e44aa95e6254a945c8891752a5d0ebb1034d9032ed0e10e5ac3c54a2c8b9113eaec475174487d2956b03898a511311216296899f6e64f481ad488a24aa79089328a12a6828775917127267033ae224713288c344ce0323668247274ecf2b90fb45c819bcf29b1273f8b987a1c1fd0f7db352eab)
(k 7 11 0x3348e99b0b0d19b92a23e6f21c935cbcc4483eb454a4059a27af33f52d40d72ab0b32e50a4991da5894c7c854a844c75176692919b118091f24c3ed2a8fc742a50e4ac45fa16695242252b2a952a59c7c4dc712e49559a15e6c3)))))))))
(br 126
(br 121
(br 119
(br 87
(k 7 12 0x256a730c8d9234aedf4110659dce2bee751d465f96751d0e39c87b7ccc8da464c54595852d1667151624391a9884ab9ca3a1e6628ea0a553228455cee43a558605d43a842c50243a0d4ea91325aa3e95a1e22c254c6a72d498957acd0636254811621f5029b2b28b99a5c2568b2ad864aca3a2caaab24ba6e662462ceb31b4ac2467d4a9421f27d5a8519627d40a2c4ba6c50aae8327)
(br 75
(k 7 12 0x11b23e50ccc688ee50c9c39ca19993123f590ee7394327378acc7ce7408a139e461744da04b329e76b914e4cca7738bf50a9449c93c8d3b538a717e28a9b53c8e662972113695112508874a974939bc49c7326d4e48d2759a0682f50b28ee50d04d19384dd413ba64d10cf3b9428b1a25f96e96ff)
(br 147
(k 6 12 0xe7254d126c5e9ce21d425aacc4d891843d04d1a59cca3087a09eca390e5254a8b50a9c2a4a53b89b5e87310e37a2d42c3116132772f491a85a21ea8b0e72f6b2919fe82ab)
(k 7 11 0x14220c617aa9c9b30c14241bd54e61a2c598a51421cf33529cd7e3d49b1ea21d4273a2c295065e8bf7a9312e43e87dbcbd5ce48c524ba4aa95427353c6c5c8969de263d4d1439662e4a508799932f55f88b1ea8725b13538a5a9ca38f5a5a1d870f26e9994a47ce75c843a8ea12f497cb62625a95a5ea715953ccc3987321e97417a8a12f5371dc8704ca82a195a9dfea3))))
(br 87
(br 149
(k 7 10 0x14721c7fa9c4688d40b5c434f95f849b5d1f3fe4247cff4aa5c5163e6b93373c54619fe4c499131204965ca9dce2349725e8b14e936baa43792e458a3a2d6a23b6728f219984a9bc4a962972ae1228d13255650e74ab144aac68327)
(br 124
(k 7 10 0x44cd716a29c1034d8aad6262673b6bcbc9da665a89d9764ba55871f1664a98a509591424ba2c4ba6cab3e84ba6cab2422ac97a488125e7a8b9987d1669508ba394aa161845a84a3828d676da08a3a69f56b27)
(br 134
(k 7 9 0x54a2c84c6c1dc8b2052ed728629c979988b2a44aaee8f0f16a51d871f0fa4987729d4a55cc31065fa9e6246c8b1166194ea97a8834ec505024cc6daf2f08b264b525d3648c5fcbd7622a7d424a72d490a5e76ff)
(br 144
(br 147
(k 6 9 0x42480941b2a7a2545a9f4ea8b0b322d6a4f501378771cc8b2aa45cce461524092ab14ba6c256461163ea55ce2552ebb0a95c942ab)
(k 7 12 0x21253a546b93b7398c22dce0d755d16e78d861a563e22dfe9705b1ae9b598b1cbd171511b4b83a9071b6b8a3a2c419264c9414587aa128ba3c6dce35c41d049930c50898c6d3b41a9e5e12ac38f8a1116977faa42046f51e3e55d472fc22c7daba5dfe51c5392b234bdcebb))
(k 6 10 0x618975ac7c5dcbc3149792a9318a8abfc2552f59a08c540451d961224c9ea056b272368fa662ce4e26693d9d2a49e262ecaba4f41095388737acce5e2cc2d65e899629b256a6bd)))))
(br 95
(k 7 11 0x132f53fc52b5c14a972ee8f092124bdea7fa9c52c84c6ce64b8424e74748c7aa3eff5d8504c22ec7325d62f514725d76ff86896a3ea323e7fa5e569517639e1225e877a8bb7f837c6daeb326e039cbe36932862628daef9)
(br 103
(br 69
(k 6 10 0x14652952d713754a6c14b498da1e7723635cb9939093fcd786893ae5f214f0916ab990a4c1af27173234b82c6669786bd429daee70539cdea6191b14f3349d3624f21020eb25d53cbdaebd)
(k 7 11 0x8787843aa434552b912aa58da4c0ee6b9ce3693a6c242e749ce6a718626cd7538815c8b93d52a29c46d36b111253aa448636771fe7aa561a24e8fb0cd71262b31b4ce3eb97c89b1364f1725b07d5c8c693093296ff548a4a431b5c9dda2970345ae84d1e36484f93464e14b3334486bd4e712753837c9d36bdb383ed2c688bda59ac2f64e7b0bd93a6ea6a3))
(br 107
(br 81
(k 6 10 0xf993d7c2042ceb34b338f9126d19396f4547dc9cbe234a51ea73a049f2f12b9996a25d3708124d2eb968c7c84a829088929e1aff)
(k 7 12 0x30ca797a2c17aa710237a6c8a8de2a49b0f52f506a72949e8b978b314959c7cff1b037a6c484f997a9ce61667929673868acc50b0cde1bc5d29c5eb45f72f45853b44b354c44d42f9484ff271275987c9a2959e6be0ee7c9a259cf4a9a762d68e2ceb3218f853cadfe97))
(br 115
(k 5 8 0x25ea714e2ec2a65ea77a973210955d83ee5e7353af41f71f5d92f3ed0993a1eb3)
(k 7 10 0xb921cc30a0a1dea1ea9561c341ed864397a12709282a38ab9790ef517a2552f7ab0e1aa713751a1e3457624f2121a93a56951724a88b2561a255a2bb29258893d26b21a24cd5c4d97695851a6cbb9dc9e42b34b83e967211470d344bd256879270ba5050f4b4593b1174b059a084cde44c90f41a5cad46a121a1634b95845d2c499ea22d432790a5d4eff)))))))
(br 107
(br 127
(br 93
(k 6 11 0x7c952599a31f1a31128244da30309b68af447c9a22cd1a5831be4b3242d19d84c90321334a49eb4b9593b28c4cc8606970a34bcbda983ecee42504a79583e8a3335134181b9c45a12166e740d32bf)
(br 129
(k 6 13 0x51cac29417e9d22692b32dc22e96524b2a309a448bf89a665628c599464bcec8b1329b9bd048992b22d7e4349ba05464ed372767d2e642b516e485664852e4ec1c4791327d90cdd36d1)
(k 7 11 0x13752ce71ce8a8b517aa1a597439e8e8a8c3a59e4cd276152908b9426568b6689914f0d0c352972f92124c94e61aa430c932e4f243b46969716a29c99276b514ee72c93b4d8e7848b5093236124c89753aa412e812654f0d113a0be696a310d1a286c5489a5ea945853c34d10c345af6963344b9323d54f0d34488a8229cc3a68c329ecaa915266af6570f)))
(br 115
(br 129
(k 7 11 0x1732b17e51c8edad162b2872bcbf17e6f5d8af146cf1128f9dccc10c8e94a594c8549c48917e51c741c552508a944b34a54585797f213e8cf2044e9432113a50af4df4119a2042ca3d4615f93a7e45d24a1a66949b57efb)
(k 7 12 0x8499a264cd97c6c2bcb729c8494e4ca8e3641c294b284c6d1624c24d9aa70a59d926a37d840aed3b132538b2c26831b908459f653cbc24d4ecd95aa44bd3f43d161331f25f215d825e671f9d887cbcbf95acc2ee825054225ebb2a4a14584eaedf62bc1bd6621ccd44aed3225e33c6f90845b3d9b1b0892ec9fa5e8b66bed4ebd))
(br 151
(br 97
(k 6 9 0x93598fb16d7a29c4190ea16889320c8754c3c14ebd7d88720e3673266938b58983b8df490de838d8d113a50af50d1065caa61e8b04e9524da35a25e8a914ebd39840aa4992343ba961abb)
(br 73
(k 7 9 0x9fa8caf3ac95a1b0f12b87a9c20d5e52d1649c45cfe2652c22edb0d0c2669532b879210faf975d0447d46578b928c519845c94327262a975b444a6960f2cf0b2a3106a79f85b1cc8b5e8eb0b9a5a8da21525b1cc53a2c2ca8e1afb)
(br 91
(k 6 10 0x46c86835abdf27d14a7c9525e8bd285673317a8d91b50a9c5285196d02236732bc44a6d7ab509b578832048fa34875188d5db44478bb28e1a28da213a4daed7afb)
(k 7 12 0x55d0f3d4a11772b292525eb0d06f5daf444d76485d606fa49dc90a844c8a137af6362f50d87d04518a98c6bb7c952285163d48da85662cc37aec50a2d7b331762f41bd665265690a86365ad414361ea70a129e1e284a975850c7c88c3d4622237a350d5db4417a835388d57847cfaf92a420d0246b4546264d120c2a5d6fb4d9072970f0d14351a2bd6a5fc6c5394a688774455219a9b5ebed16cf))))
(br 124
(k 7 12 0x20683a3c59830a2aa32ec88a5da31f12e25c7da094e23eeb1fca32bc97688a315e51b45070bf39c4c5b53f2be8228caf2e5a303a3a4c958a59389bc0d133e85c90650d7cbd999135388f9368d29628c439ce8ea168adc52cbf28c4b9464dccc5183ea8cb94bb463e26c8b2be0e4ec51d2ceb8993322c99146d108fa0d467d132b981b3c57c9b4ed2e5d87f13a4caec1734b438b990a5e3e28626c3)
(br 136
(k 7 12 0x13329cd11a31f1f6958af818a7206d13ed1f9da4c46c5fc0cde10e5fc0c5faccbd9992b539037d8af0a128e067dd7c439471f68adc12eb312e878f88787b0c4483ed53676891b47d27868a31f64baa49989720d1622c977d93337a9606cf)
(br 148
(k 7 12 0x11f1bed69916e2959efb14a5bad4132b52959e8b0fb498a528d9e2fc5f946fb5b9b4284974983992f1f6188d1b56eb30a76798628c8195e8b15e519de8e52847d32a3294b329d260fa529dcb35bc348f8fb14e7dd1d2612e46a2c9929c5294b49bed9e10703236a711e67bed6e049cfd2b399e43aa1d86a921e818cf30c50adc2ecc38fa1e87a5853a4c53b3d9abd)
(k 7 11 0x19a5fa4c25e3e87b0c23f49a597eb712b0afa3d0451d0f5197efb4982fdf65ad246d0a35aa056e5049dbec99a2c7d9b59f03087b0cb7508bb43c41943034384c93a29d1283053d2d9e5bad46196ea189827e8353a2451c5549a859abd0a1618b34987326d6e47ca9c3c4192e50c0d0e1f68187d2863e9310eb713a24c41c0d32cf518539464c893146cf4ea0cb51265ba8626d1)))))))
(br 93
(br 115
(br 129
(k 6 9 0x26621e3a1bd4193c3cb1a3a1bca4a83112964ebf04ad04fa595162046f4cabc1ee5608728ccab317e7d2548e8fa66a2682ff)
(br 144
(k 7 9 0x1092bc4c8a6a5421eb2b384c7c5f95f410fa5c9312e44ab34e72f276132bf9388d25c4594e84a542e6a69957c8c4dd662c4438ff1f4a9722cc28d667d0439f56295a089da6eb30739da46958493b58d4eff)
(k 7 10 0x13b40abc97bec3ec995c840cee131f2769792f4c927a092710e51cee12ff1ea2555e4bdfe2547da259a2543fd0ef512aaf24644b36a6bd14e1fe874c817dfe995f8ff589523fc53abc7f95eb10ff2654ecd5e8ff127529eaa2888a9d9a590fa4ed4a2bdea7fac411db5a1d3258d277dc7d2b2b)))
(br 127
(br 95
(k 6 9 0x294f506f46abc93a5615f277c92781d7c1f6065987d275164347d4aa1c8f89557c2421c754590d4aa9c21d2a59891a543ec355e123a0c850d7a82564f414de0699)
(br 75
(k 7 10 0x53a4621ca32c61a0fb4181a041f4b9132f524eababe422661a8b0995199a4356249d3755e42b310995a0648452deb2b9194d05b2be1218d4f3b86a544e87d26cb9469321725b1724ed37acc0caf4392ad1)
(k 7 12 0x1c5130fa68a1261a54224955e83892a1bd123ec0e82256122e430c4495a769bc0cbd68a1c2a495a56122558668adc3e8e24793744d36425721f48fa650930d2aaf0955b90d3e459bd49bc0d0e2942de76958482557a81a1d32d3)))
(br 91
(k 7 11 0x58a2462be4bd3444b91a44884a34974a9fc2f6562acfb3b8504c2ab3ec9781a3c4249b2551a20491a552eaf0ee5e89d9dca3a77034790d4242530d4ab0c4ab455f072468e88ec0cbd7da12618a4a35a23ed0912961c34346ce2bc99b0ea695c8d2b1f08914e7d986959593329df2504a712a52d1ac31f7271865395f3186857a54619368d688af1123451a4c51d7da6d7b2f)
(br 95
(k 6 9 0x44c9e3a88c0c8fa4e2bd11a3c34f9242599f214e4cabc93a961a0af98a4f0d55cbc484f9898f59384c9bd5f23)
(k 7 12 0x222d121ac314a434d140ceb21a8197acd47848d2a255213bc7c3b846a757a8f618c351c4091f3b1032f43c1c4394a1572f3b8c32ad7a11397cac49cc397c361ea712e3464e0a583a0c86a5c539a21bd1b2f438a50878f8a3c352383a541030d4aa5c24286c1c1968e59d2b3995991c7d2a8d61875194459c48197a548589332f86d1d1121a7c97a4255323152c51094688b4cae41d5520de6b4cb4556af)))))
(br 128
(br 104
(k 7 12 0x15912ab724e4b8b78193b57c1c1f67e93843d2cacc9e06cf0b7938cf30cb713643a8e7619e5ba6c43d27378bac35e8a346c3eeca2acfbacc9d26157272b2b557cbc5b8468ea4cb3d2e0979fadc8d9219389b12a3cae67ecf498ef1dec35e8972b29304fd264dc9c97ac9e49386b4ba644ba555f230a2a364e49d5e0874bb0e1e25c52ece81a559e0a5aad1a2acfab930c6788d25d0e55c9ddf11)
(br 94
(k 7 12 0x2dc4bd6e4bd2377ccc97bec07397d656e2d59e26c679cd4f130e74c92f5a96d55497ad64e5344cd5626254a711ab50e748cca39d232ca66b2af081a256e67873ccd0e2555f1d0e73990f25e779ce7349d4e246ef0e6e799bd42b32f8a90f3be96222949544692a0e6654cd644392b1d93b0c2cca377837c8d5e7d8af1de20d5e951dea16182473f37a5433df6892aa8792377a854ecd)
(br 119
(k 7 12 0xaf206f50121a5a1e372f27e26e97237a826e4697bd409591b4e973b25e2be46cdb5a9cb50955b93b2dc3294ef59793b2bcaabd64616648d5f27246f5087246975996e25d4e12f2314e7357cedcf331ea4ad235792987848d32b52ac9189594a8425646af0af4ac464ec3)
(br 129
(k 6 9 0x59957070b54992108f999b556af26e54cfb93afc8e88ea252a5a9475242cd2b297dadc4a91d5a8528da4acedf6cf0af9d8b6ca41cd5f3b0da1ed2b1d9992719f3b2e5f6e7)
(br 89
(k 7 12 0x7a99a121525867ac6d6f2f292525f60fb4994288b34f55f95f271294be9225e6f48c61add424bd211373f4981bed72f4ed2357c1c3d65e88c3c2be4609557c8d0f538af43c5c92157c8e6612b3f7d93b17e578979fc8e12e7)
(k 6 11 0xcd3d461c9c5f8cd41c55c9d5e21293abcf5678f524eaf73c8c1867397850a9cc32dcbf2767ab3c14e7384972e719e4b8cf6684d9169dd664eaf918af07db365e91afc4ba4eb70fb4bb9e5695))))))
(br 135
(br 127
(br 149
(k 6 9 0x4ab9c518a945a1ca08a9344953aa5c40cb5a6932bf09544ccda08d15e85489786d049392eb5a6abc3352ec30a9b295554622254cd21c4592e2a546752668249c50aa461b344c866aa4953aa5e9aa7)
(k 7 11 0xa317a4c61a68a9cc30c3689ac16699172a730d5214e43cb55b868a16892d4de067b18622abd18625e5d11e4aac55e33d72a99f843acca7186a1186bd12a45626133152a65eaf688a6887294f5a0cbc21c7aac6b7314b61a28f2d17e57cde068b))
(br 115
(k 7 11 0x8b93bd4cd22a146558af53b357a2e4538a155b34264a7499562c45d45abd533f11b538256b2af336660a998abc99bd45395ecd15727a0bbc2ae6612b41087598875195e55cce3a2ac55d064f031417a893abc12b27a0bd56215ea914ef59785497aab132af2522be8288a9d9b2b)
(br 151
(br 134
(k 6 9 0xa11f66795653c9c95ab62c5522ae4eaf15e49d4ec313d948b1a9caf0a755d5e82cd02ae8e5f0afa3a0ca7aa94b17e93becc3a68cf21c6190f4b15558b3682f5)
(k 7 11 0x334870f54596aaf296c30936695e41c55a9d862bc53a2ac31f655b357a0935cb3c24d9a5ca9c45abc53b0d533f1720deab54d0e11155b3ca7618ab06f459571518643956a957b4413268986a93355e17a2a4bd498a5c450e57cc4508de2e9565794b4c50ef529aa0c4ca58a957b0d4f2b))
(br 136
(k 6 10 0x1de17257cccfb548872bccd5e8b910350952af68aac5c8a925c9557821e671d2b268a832781b3c1e429e96870a72ea55536889714f4b3365649d2b0794794e23c6743d2ddec3)
(k 7 10 0xcd2bcbd40c5799b0d0a95c8bd2a55e14ebd0be2bc87418a3a854f0d66aac6695e3357a49ccd86933266a0c9e06cf093438a1668a725686a4ca5548a5a1c19d42cd5e86f15e2c34793c352ac314b33586156cd0cf4395e12b27618a12259b535e8b51742764e21d2ec310e25ca38f97a57b3da217a2bc8768aac999333697a4cc4992efb4a8af1468768b3e071d)))))
(br 142
(br 129
(br 115
(k 6 9 0x2a32b1665f88b2f5423e8873351224e590af2fe566f4ad0495a76095a0a86bf93bec5795633c1cc8bb3abd2a2bc6f12a8f5184aabd9a2557f33)
(br 127
(k 5 8 0x2fc9716e4a8872dd7e204954b8bf17e9593d043e8b74497249cb75ead44b8975ba4ed1)
(br 103
(k 6 9 0x892f48387d2768f9f8712fc892564f4112d8f8b1112cd12e95127079dbec3683d9f74725d2a16e835eccc1d56a25d2a15f4d16c874c8eb21d3ad1)
(k 7 11 0x264da5e9a2ab0b54986d2f4d155c9c3687dd264ebf10e10f3b5780bd9f92d127d9a28f2826897aaf55c1c524de4a8ab998ab6888f7d85f2c56a3ed7e095a0c9c3996a2d55f3b0fa204bd5a93b2ada33f838a492d49e8efb0875c92ad110e558955ecce3eb7))))
(br 104
(k 7 10 0x67a8c678ff53bac8392b8f853c1dd6998ff2dc89b3e7e730ab29e0e0eb50a9dfe47c21cbd8fa8d6e09553baca9a8e24e7e8fa8d9f4b16a5583995e9516e579e5420c321d4255a9c55b3d3a16ea116e57aad8b2724e3fccf48d2a5185bc7c2dd0f0710e2dca73abfe9697)
(br 94
(k 7 11 0x5a9124f20e1466f6796f5319e5b94f3f1073fda629c9e870777fb0c979fe52cfb8f8b739cff2be563fccf1fea714689adce79f9cc14e4d508751fe4ad333edce7313f5393f57c8d2a33c1068b9fa9d12cd0af559ce2ad2b999864bca315eb15a8a72ddf727)
(br 89
(br 164
(k 7 9 0xa5cbc30d5e7396e11252ceb093ed2f1f2763ee5e2552e12e9311287282b7a584ab0d9b0725e2259a4bbfc5f859254ea2658a17eff39d129485596f1f0895fbfce7848c324ca72fc39972e70b2628ea948b944addf727)
(k 7 11 0x2dce730c73a9c5b8b7558ab5f8a3739b43c9462dda61feb128d2e28dce8114e839fe096759374b49d6e296a72dd8620ec3136b73fd2e1ed2725dce951ce9b8e7538bf0be5cadc939fea739cda16f1f3fc7dc9c8f9fe9739d021f72f0bf5bc9c4b8fb52d2734c358b6975bc7c66a4e4fd2eff39d2b2b))
(k 6 10 0x6692e93abc938e63ee5e47caf91afc3a93229693d1d4e2bc39a9d862bc51e13275f857a1c53986754bbfc759a630c759fe25a8cd3a58a5a84bf9392eb7099a8e739386992ea72bd9ae7)))))
(br 149
(br 115
(br 102
(k 6 9 0x9523e4ccfb47aac4a8a52ae06164ab45afc4a911162254eb41458432c44a9d4594cabc2a6c225c8b34d622f45ea53610d39791e2a55e23c7d77ac5061a69915f4d444b2a7)
(k 7 10 0x972a5032073b2769394e40d7e590a754a062652f2fcceb90a79fa362c4ab2de4e0efa0c845b8955987353ac52ef50b14b8a3916bf938b70a5a0afe06ff17e1bd2a45503339532c85884b3aaa5150ea29a94aa49688de54e28b299992126214eb1a2aa50312a5d56290c9e82af))
(br 127
(br 58
(br 75
(k 6 10 0x1653347cad42647bb7975486cb41344b6aea18aa9be829ca39dc86cb092aaa68a71bd09518a0bd4af5887aa9caf2cd9b3f0a0c84fa7ac0c4c96a24ccd1f54e2d4d121c6892a7d5b9874b)
(k 7 11 0x5ac9c1466f9388b28e6e8705096b2747b0c256126898630d421030328d6ab7141a59412a437c9d4b518a3484689524ad2dd652c4ecbd055a0a136551963275aa9c30d2a1bc54a9c93b450e40d274c87d1bc4aa645499ac31754ac251a26f03163275aabc5b84b5395e28e1547db2d064e0fa66d0606bf))
(k 7 14 0x17a4ca3c28e12344c3508a128cbd5aadc12a6f2f49950a9c2a4cd9190349cdeaf057c243d962a79d813ab2c9d033e973211a2539874b3369a2bca70faa34ca5c10f4b2832719b03a688912b1f283034cafc2655e5b8eb2bca5add27618a33ad2717a439334b226265464ad14a53354e12761a3c1f5262f51e51adc9d97aa703ea4eca58abd6a264af15e4c8998489951ca690f65a0c9c264a5a0c0d7e59))
(br 119
(br 97
(k 6 10 0x11e88d2c1ea611d4ee438a14464e8b15221c91a22a70670ea4690e7350ade9629d9aeb091c562648d9aaf)
(k 7 12 0xb93d4889eaeb0f53ad4e7b03ab455e20cd3538bf05ea227aa0cb594a52e22a18d82ca84a5bd5a6a797a1c52888c4cf551a063455e40c819f440c97a094ef51325a9a2af3aaac0c2a151a06445033e87325c274e6519654a12ed14cd721574b40c97050cbd46a77a898a26b5226d1578a125333296a725e7cad5d6b7))
(br 95
(k 6 8 0x226954a49392789be481927889277caac93a5249c5ac4df2b710939a262131f57c8c5c95e10f1b4c549456261dcb1a26a714657aac8da1d9b2f)
(br 91
(k 7 11 0x4cc3e94a29d1339acb4105ed2c6f3992e8f18a3a962af0731f4a52cbe44a9a62555e4cdf2277511a261d2430edb318882a44ba5572fb12ec394c7c44cf520d4e44d6a2a4836193b2e51314e7dbd5464ec4edf6b913b7dbd5136984c5a3151064a9a2a9578b53ed4b0777daa5d72f)
(k 6 10 0xb549841aa4cd6188f26483246378d1978a940e8e675584c9a29330c549a2344eaab4b820d871101c5524a9d586455a32f4389312ec32ac9d98655c464eaf))))))
(br 163
(br 58
(br 129
(k 6 10 0x3eadc688facf0b12d59e2d47d51bfc67bd420c9db9d4655b346796a7383e943412d449b46361a2930976896b3b3583eb443ead43149549c6c669eb6b4588b282992d493b4556af)
(br 119
(k 7 11 0x10ea12fc2fcf6a707d888264fb4b7f91f39d9aa314e4eccf1ecab3e9fe0b6a72adea23e73a8c2da9d9ad310e1ff4b49ce73e986296438833ea9cab7a83fd4ef5133518ff53b9d9a8b06896a830a9336665b14230cd14a8e74c9ae76246e711ec34582f521479434134468aa556af)
(br 124
(k 7 9 0x21c4990ebf14e3e8e6cf16a698b55f88b2d42f92a7d5184ed464bcfc3ea2d4eff19e19f1b5388d9170747ca5bfd2ec31330ee6b1a249d6a4b9d867a4e591594ba4e6f0976889561c7e3631446d2e939f516af)
(br 104
(k 6 9 0xe6b70499ce12cf23e2a4a767867a2e5ec30c329d1630ca74bbfc25c7735837a549310954a0c4aa42484d6978d84fe3e84aa55648490b3d2744454cbc2b7214bbfd16af)
(br 94
(k 6 9 0x8b08b53bfc5b83ee7e7310e8b53bd46787353b0c49d86157275a91b22d4e0a730e7e459cd2aaf1567f8ab73845a8d9e0794aa2c4ab0d5e116891ce41c84165064bc12d16e77dcfd4ecd)
(br 144
(br 69
(k 6 9 0x19acf2fcf519e33d5241ccf66a4eaf04194ea6abd9a7acbc29ce614e737a884a62a949d5e2c71b0955794f2366b9cad8e28984d15e715f887334af1f4734a93f49c21e5a7ad2d4eff)
(k 7 9 0x146cd49c276cd518cdbebfc7fa4e3fd2e5d12e668cf61820c938db355f2314657a126193b46d4e46d230972dbfc29b098d8af29e76e79f9cc4b8a6abd2a1ceaf4c8af03babccf91a54ff618ff20c9d8cd3d636e72854ea9))
(k 6 9 0x2dc39cf5142ff539cc1f695678ff20cfb23641cff4585f1cd417db9d4ecd1fe5b99e1fea125d4ec31061ff592c5132d8990f550b0c20cb250a9e36559311649531516af)))))))
(br 129
(k 6 12 0x156ef0d14986696b2955abc578a5778af3be267aadc7aa262e4cd095206daaa9f499a645cad43e85957972d114a66bee76cf0813e9327d93b2bd9ae7)
(br 119
(k 6 8 0x7a99acf2ac9988f19c969ea77a5b0c5299a284bd44626a30448e687296cf8992f39d9ad30873444aa7ac39d8a54a455934a72c552052a9e76e730d9aaf)
(br 69
(k 6 8 0x17a16266abd5617a8f17a94abd87070a72acbf7a8378a79faf491c859a205234845487966af55ee72425794b3344359aaf838919cc3365e83a6df6cf)
(br 159
(k 6 10 0x46cab1ea89adc558c32ad5e2f425d2a54b0d095bc7c6989d89594b0d2e15266ca4ab57c1c3361a30ccd5e84bb0df23e62612a68a5df6cf2761eb1b3ec5195e1ccaf53b357a19a39a9c53abd52e7)
(k 7 11 0x7cb4c3ed9e9719e20e8faa556af18667889b3d4620ecf1a2ab0f93460f3b5787daf4f9698e729c25e87869f229cc35e9a2af1ce7cafe364f19e47d4630d0912c67a6c58d52ab5783359ebd226f96992f1ce5bc7c3d61abf1292f58643abe3677))))))
(br 151
(k 7 14 0x2e4eb344236c33d61a44d311ce33d4e5bbd4c35e93b3adf24ec21d4e3d56f1b3adde730b729d7a689de5c87dadc4ec204993ea6c871cd4eef7a855bbdd63bca72dd874b043b0dde7388fb0cd15789fac4af2e4932368730d4e2bc689f653ae47dbd4468eac35baa40ba379867314e22dcf23908e72249314e50843a9d125d1ce30d5e53c8d7a29d0786845b3ca32fcc311b378ba52d1b91a9ddecd)
(br 115
(k 6 10 0x2f4ef40d9a57ccc4393f6692157c6c77a3f11266335de424a72fc8b3ee7e22c4255245cfcef14e45af55f230a3408a32c56e2be462bc2ea46cd5e87d3d42e8a791b35de1327dae42eb36073b)
(k 7 11 0x1730318610e5bcce26ef22646ca9ccd8619eaf1524bb0c0fb5957a1e77071d61524bd6457a0e2bd0e21d2f3b61c7c0d15bc6d039d85790d4bb0e3f110eb424cd3d61a15775a4caf688cd5e8af0c3869f29713b868849865b3d67eb78f8cd30caf1862f59a26c75b0caf1f4284991d57acdb3a9c3d52e4fc58c6d5eb7778679cccd0a12f5de67a6c8db0c63cbd33cb64253190abe0f23)))))))))))
(br 132
(br 115
(br 129
(br 81
(br 142
(k 6 9 0x2647d2544a9d421e4e1f4959fc04ada8e2fc8f9d895968679987d344959387720c950512048e7d9fa742385bceece6b91e28e6d6786b132815f85fc2dfe89)
(br 107
(k 5 8 0x14d45c234a2146be4387b8b846a2caba8f1b67cd44597611243aee6eff)
(k 7 11 0xa0ccc96840b3eaf3b26b174fc1cc93a42af4a85355e9515eb996839a269db3c66a5aa6abd07470a93a83aae440a0c892e8832e443a242950621d134d36867907350d19ba26345074d3e89921c44cce419f467b453b3907d49e7e1027d0b3358ce8d0ce37c9d7e0ea9510e891024a9f5febb13f33e6a4ed152af354688f2fd3a052a3cda3eb3c234e69bafc9babc39cfe9b01)))
(br 144
(k 7 8 0x13b203352763fcabafccf9aa746b85da766acd0ff5d95350dae12b3b2ac5cb3e8f2d0955d89d24dae808cf11e3fd26afa381f56f3b13b57d1eca19e254b33ad1ca18bfc2e8ed728617eb32bcb79dc04e74d)
(br 153
(k 6 11 0xab2ec57c04d74742b2734793b5b9764b51d57a542766a96ac41f48f6788b2ad5f13176254a3a3d5ecd08122c439326bb58fb2ec991769d31829507572dc358b7294b68f9d88b2aea09b556bf)
(k 7 12 0x5ba54cd1aebf0b19a8bf132b11665b97695a6887166954699a0895fcec4acfe3a11aab0b2409a2a50b15f96e599769596855cd49aa34589fe162b34799e0819dc945599f355fa7433c8f588b74a87d2557f4d1aecdab96c4796e5783fd673920c5999e57c0457926d7588ab156cf276a3a82af89847aac2548f8e9aeaf6691d29a9adb46bbfc9b9068093750daf7b0d74e69a35d019ad5d7e6d))))
(br 104
(k 7 10 0x2bca73cc53a7487a4e99c04878809fc975b91d10b48e9b0157a5435e9a21ea72accf7984aabc97236021ae39acc3cccf3990f43a9c3eaad3b211395584ecd4ab8784d6369367829493a69f55f1313f41a3a6b94d0a214459529f4a6a549385594b3f43ca29d1174ba4e8d808731f43db5c54a4e1f49d9cc3c35d3a4686ba754e22c4ba4f53267673eb3de6a3)
(br 89
(br 144
(k 7 10 0x5c8e2929d45dc0411f5da34398994b9767d3a849ceaaf2cb0f7988795e8515e5da348795e4fce64ed2e3fd0f4fd767d80d342bde654d3b7f9651cd02254439942ed2a7358cb49397643cbb12e93883bfd77233e90b0751ec8e2fe46bb6b8ff35c0a28b25e7e93c045fa3e5ad077faece69d)
(br 95
(k 6 8 0x1578b90135e7e8b132404f34a8a4a6b013cd1aaf0fa2648d2053a266810e63dd1d2abb1120e6814e8953e83eaecd73cd1aa3)
(br 81
(k 6 9 0xb9a4c7c40a6b0f2162ee762a5270e69d2025d9ae8da4bfc3e8ff42ca0a168ea6485d345b9011f49d2028d7fceece06f3ea66b33f)
(k 7 12 0x449f480a6a8d15e2edfe79a1e2349da48459764b9f423602af09923602739f846a2cd3276972ec34cde4ed2eb91762ed128729a8e94d47646af14d9f8af5d94d808971765b8e9cece950e223cca1cd2a4fc5d96d0f3e89ca026b9765b1561bc8fb3ccc1c5ae3ec3d3a22c80b4c8595645c3cdab1))))
(br 139
(k 7 12 0x4397e66aac3e99a2fccd0fa66aac879aa9c13b353e99aa313a4c48f3990e6692314d41a025dcd4fab119a28d1ea51ae2e61e14e9d1aecd7aaa41a701146f326b0f538a35f9761f4a534c3364648d4abb4ba5422e1e43d464744761e7d5d8a325abb5f8879aea72fca3043c3d4e43cf351cb5ea81)
(br 84
(br 144
(k 6 8 0x25496a9aa717253c3c8f97253aec85976d7123668bb2ac2ee4687a36a74ebd4539ae2e61e236d72e59e2e4a6a544ec589035396a9d5ef3)
(k 7 12 0x44cb11b489a1e9d08f419ae236871ecab87b348789528d76ff067a751233caf43e264a81ccd744b3c2250f0f51bcc28e87d9d5e1ff4d12d21f4da3d65760da469062352a3fcfb539cca68eab911ad751839cb4951f6a71767db5d621233fd4e5c845ccca6a8e8e7514657a0c7fc3c4583a932a724ca37db5d9b3f))
(br 69
(k 6 10 0xaf1f429c9579cb46b8a75d891a9cea29c1f54e0ea7d57a543eac5e62161f6473f80d3412353d34ea23d62cd0cd518f319e7507379a0499a1d4e17e7d559233cc2cf4d91bfd769d)
(k 7 11 0x16e970c62f8e643aec85a762bde647cf33fd772d15e2168d8b7202ff9da5c79c9eca25cd32e493abe462bc2be164edfe9fc040b1b3c6d7e1627d57bcce624ef315f2315348cd651cfa8fbfd774d057d34ea48c4fce691bfd76cd)))))))
(br 127
(br 95
(br 129
(k 7 13 0x9d0d66d10242d32a30adaca8f28e4e1468126451a94ee2750e13a1cd46815b8970da9d06d9aa1a9919e4ca8ccf2b256a5838a7450c8f408b2895a85bd2d0b51c7424c5ca8e9642c4ba2e8610f0b22e6e19e9d16a970ce9908167932a395b5c4b88121c992b6b5a5c9d9088d2be9b8679da0546bb)
(br 134
(k 7 9 0x12728f2b051a054a4c8851469962836ac4abacc4ca8d134910a28cbb17695abd0215f2b0c679d2cbb12e579465dcecfa4ac51d2d0f2ed12a71e62bcce3ceae12ef39086296e591326718af3518852bc31a5c96d1e1e29aa3c8446a8d7695)
(br 89
(k 7 12 0xf32033b1462d4a38e93b526032708562866a1602d325626a85ab89093a93234872c48110e9596c3c8f8979d9374ec4393246d150f0f34ec850abb0610c293428934a87d255022561c4619dc04f31e6bb46855d2736c0532af)
(k 7 10 0xaf08712e635dd14288cd4c9e6a325b0f12d5559a07347c069a7984099c439c48f9ec93a8e7325a5798d764b44ea5acf15e52dae5da0249d234ed35172112d16b1d3992d8783da54976993b1032b51851c7c8513a475218f90f16ca396a057623b2724e0cdaa91f01aba14254f62551e51cb51717))))
(br 105
(br 129
(k 5 7 0xb109512f2da39d42c4da5ac741d4b724e8f0812565a86a5e42bb)
(k 7 11 0xcd23d0f2ec4a93b3b8b121e80976873350a2c44a9631d23a21e026d16243b3692b303bacc49a3e953a89da56021019d9dc5492a936688f25c54c3c21c8f5493b1352abb96c844d88f9f546202264ea5d9f52a1dc4ac7e3a12e4daa44b936b118a1d57213512a3176272eb2ed6e2ed2e959684b5169da8cbb1769766c5c4d8a321d124a85892b1f8e8a324e1e10e5b1628510a8f9219da55770d))
(br 75
(br 144
(br 93
(k 7 11 0x40c9aa4a9d334a589da9cb421566137031664ac7caf0514295e7da68589c4b911ab3172328a726cb926a04839865c93b10e40d1cbe959684096c458c64aa15034ed94a699a534cd57c8c408fa3151a2cb3b25af35352a0e4c52c50b0d)
(br 107
(k 5 8 0x4fc3a98a51d5928f65929e72b14781aaf0b21a3ccb29d65a24c80a669b4b)
(k 7 11 0x59d5c33e172d13a668b72ce9b0113a2069d3364a2e4951524ab165a0e2cf14e99868932172d0d685abe1e33ca716e57a544fcafa6b4602670389329dc95660ef254e99a1c4a728e4ad0b4eccab33141ccc317eca959688b15ed115e9529c9d88f28e16b315b59c3c478519333b59c069a751015993a4c49d9f4ada76b3166404faafa68aaa9cb32565a09553946579344d966388af4aac61af3)))
(br 102
(k 6 9 0xb1224ce6b9170d0a7112bb2be1e51a544361e6b82266a8d21d761c4892ae57a54eab314627e95a8cea0b757256a36b935434b0a9a4feb32d1623aabe1ea9)
(br 81
(k 7 11 0x136538fb7525a23ebb8ba5445d2b4fcd70ea6ba2e204399d6564d9688f08995b5d1aa905dd4cf34ed1ab313b54e4eab9ae254815d88fa047729c5d9e695a5c344092b5492a18aa92cc953a87d234448fa5ca04955d94125a57e569bdd4a5c35af03)
(br 88
(k 7 11 0x549575150f599c4598b32ee8a87a545d83aaa4799769516681da435e7e59a2f572d862acc4feb2a917657a561e2056b2d1034596643d0252caf23ebb43d2b1d1e66b9650954385dd4d5f75878651c56b0d)
(k 7 11 0x1570d74498aa90898e9353e85dcd54946acc54b441d4d7ab8718690f5488d0d74d9769d4750d68d2c404f39aa063ce1a4ed4916e5dcd45d8755b9e72ba2a1e2ec4ad6e2dc1ce5a759f87557857c8c895dd14579662ce022cde757043ace5a57c3eb295)))))
(br 90
(k 7 9 0x29c3ccfa5ca024053649c6796e6bc0d3a4f15e24caf408b716e57a3c9b11e4db5e0625aa70f338abd16b115e9385ca062e26445502a78684c9dc8a93246abd6616459925479727524a5c87b9bb5e06a3)
(br 70
(br 81
(k 6 10 0x2dc8744cac2fa4a9bb5c479ae454fa2dccf3cc9bb5d12810d74da2c8b9ae1ae6144aa46b843aec2266ed7818f34055eb322e40440ccda39d4f31323cd2667578754040cf4d8faed6e95)
(br 102
(k 6 8 0x2a4c32ec8088f878955d8a96bacc51d165491e039d1e9a7529b014a816e9b4743c9d93fa6a93012ed66af)
(k 7 10 0x9b81adc2a54968aec86abc0ff49599a22cc8954d64172a96190121e81a1d665b8992cca913654adc4d93a54a1d7621e5d89b799347520659976c509e1764f59c055f2110321d6625a81a1d760ceeb4041fe3e81aed6e0909ce8e750ea62bcc398b33a98abb4049586787a0259c6728aa5a430779a4d5e95)))
(k 6 10 0xb313b8689f9fd0f2763abae5aa70eb538eb23d665dac4549662553b1774953b34152779f83dcb65614e7786a8c1d679cb54e19eb116243ceb4aa9c2554ea3868a327ecd1d65894966946a7599a26f))))))
(br 121
(br 87
(br 134
(k 7 9 0x54c84a5840963558d858a9caaada4d95b5c98a8254d419989529e8612a2044ad954f35a58771393bc6c3baac28cb1538909352a8b14e1dd2abba3c3c629330931c98b4b4a89511a4c9474a936422775710f3321e3696b4b2aa5d9559186da0c856307)
(k 7 11 0xd712a6289546c1c51e264a98b0f08d83a1e1354b51b0743d2a5194928eabc3d7eb31ae1664acb51d93cac2e6aa3e90f49d660fad7147b2c3c5885c92a59a342c5267db2c9e9a152d715214f475dc3c0ca53a2cb316695a3c1e5b21))
(br 95
(k 7 12 0x315472b43c4b8ee25c4aceea36b8932945392af5296a18429ea529765fa39dc318ab294bb3ba1e1f0d14627625d0e525af1b28c43aee6e12e931472fbd425cbb9aa1a8787acc10221ca52da161e0e72d3d5461ec205eb0b4b84d4ef0d4cc39cb41f50d4abd57717)
(br 103
(k 6 9 0x3d52d08b26c458ee87a5d6224d0f51c3424244a750d14e256a3256b144cb52e21ca324c49ae51aa912e35d0f5193613a973b85a92e9bc6c4b96b270974dd273ea8d26d1)
(k 7 14 0x7aa8c558bb44d0a25dea7f0d12ec43acc558974a8b345c4ad7d0aa73fc1c2a48b9eaa70853792643acc8ba8cfed71862056607d90a1ab3498950bb24d6687083908b34ab0e5a12ab312b174845896630d2b0d7a886a948b89d9a8952c4c321c98c4ca5a6a1a0fb4ab0c8796a14898b29f52d9089786a4c28c52ac62e51c9d908972669a9f4a521c25d2ac386bd54f0f))))
(br 139
(br 122
(br 95
(k 7 13 0x22ca310245aaa9712e27503030558f65f21e6a2588b274952e94a18c939ec96a9b0b40c3c91a0629c45d5d3a12b4d66c044e946d70a53344194f0d428872426f286634e8918df212d6a6cd50d3e87b18d2abb)
(br 75
(k 7 12 0x1d50116ebb1865d93b0f2025d80be8330adcbb136cf2d843cb54d0bf0d87ac440881155409765a4ac8312abb86a8c5390680a1e11e37c8d762d2aaa0d0f2ee5b21146535553a94d8089d2246f1761e48c869bd76cd)
(k 7 10 0xa9152a707b5d8a92ec8f0fa47d5d4e9d0814796e67c4c2a53623ceb43d4e6784aaed6eb11525adae0a536c0d9e1b4952a50d5b88f43c9fadccf1d6b5b5d02a321a112b75185d14e67a764223c80a8ecf898bb43c4c93a51d0145b3d9aab)))
(br 117
(k 7 11 0x254408815892b3912a23d02bb05488340a8d9e0cf4dac4a36bc7c34d6e35cb7518879aea9062add1a2053abb9086ba745b9ae4799f2d899dc5da3a4842948f2065b1308330ac54e14f1321cb16b840c4c952c56e8523a11abb4756e15641ce420d471d6785bc4c4d906b113f41a8daf03)
(k 7 12 0x2dc5991d5b8b34bcfc8f33c4751e33566bf12a2ed1a0db4d24f1d3356249c468cf699cc974cd24469ae5b92e154975d9a6878d34ed575f86992e9516e479661a67749e92bf8e81a6bf9d89724652afeaf4d66a142c4a325d1e679575f8970f6d723c0e643d56aebf4e8cd2fc47a4f494d63a55ca34845891a51b5c528d75888f1f546cf0a52dc8babafe9b03)))
(br 133
(br 107
(k 6 9 0xaf3ac588af6692e7d88d75aa4879262655e524bf7a9d6b315e7d89d24c8d08d54a1dd6d10b14791d0d143cb45992e68d363e06daf86da6ac4cd5799e4dd7f03)
(br 135
(k 7 9 0x68a9cb312a59a4c958a6b36426887d12a59a366aaf14d8f867aa65a29ca289596a5e5668bec68851b44870b32a66b57578af24ca925ad115e96c854eeb14e4b8cd0cd9a89d33656971f62c48747a9d5221d65564668bf318bf47cd45f8a6a046f4bcfd66f5)
(k 6 8 0x57accf514d80c0c40e9a8e94d2730319b2b7a8b33d5035f8d14ac2a69a14739818952b2a395bd56f1f12b548408fa8ebad01688a594dabce4558a32fd6e4ad014bcfe06cf)))
(br 145
(br 122
(k 6 11 0x4fd0d484af2568685352e5da552b4356f1f19a274bb4056655493aee1abf14719b2b86b3c4c8cf1dd62132bf598b133552d7)
(k 7 10 0xbf33d4d08f5fa0e951ae534953355e1af4d2657eb304aa3e0e214936b99e1261f69b132555ed111d4360e21b271771f5b886c1d1f35c86b3d6221b0735c24d52cf6682567e33692b31492ee4e12e4c9ddaf0d5fbec1bd2a48445ac411b2b54cdd1f678850b19fa4c4fd265a91aaf47daeeb))
(br 129
(k 7 11 0x12f072fc25d5e1b4a36b97e9307193836946afc9d7e1d68f2bccd08975a1e0eab1624197e2d45a95f4b9565fcce4e4060e20e952663696ab11aea3a38519d4ab8fadc9fa8e2c56a7590749d474584ea8da2272932dc5b8832fdaf3f2932741c5199a58d1cdacf)
(k 7 11 0xab3b9262ae7e5f855cfcbf9d8c357acc578af4ab442ad5e0d1a58b358aad3b83858aac61956af35ccf8fbac938ab126972fc51ade3e0a39dafcd733d1f9582debea3c9c166a6afe4e83cee1a2dc5ba8da2fb))))))))
(br 122
(br 135
(br 134
(br 139
(k 7 11 0x10e75a9c4bb0c4baec264815392a7787fa649392e81baa8c28dae08741a04c353cbc29c40a8cbb25c7a5350a9684590a21d2e5ddaca1bfeeab11f621d56205162ae4e18c7b3ed2e29c955dafca3a5a55d439a8a3a9cefaa83ae6a37a2682cd)
(br 127
(k 7 12 0xa318625df64cacc89132bf12e5797625d675b176578977d986710a39b4a3b3497a084caeccf2fc679e6977d8549769761a5422ed65d9412ec43a2e9619b4107b4a96266a5eb630c2a99b411ae67a9a2c532979588914d95a5a1fc639c9415365e950aaa31533d94a40932bf25e969479ca82cd1164bac5f6a7)
(br 121
(k 7 11 0x1413baacc314661b3c3ec5da6496061215325dd1cbebf0ee24c831767712a8ba3abc254cf2fc5fbbe6615e3d14657984bba08a125586872729a87b22c225de4acd547998a6a8e5f7d8a6a8e956182ccefa5a4255a0a5c559163d92613c6121496214a3a5cbe528bb4394b14d4d547bcc6c2657ebb57852cfe42a24a3c845da1c5d9474ba5586a7)
(br 151
(k 7 11 0x16d2f4a3aac2acc59c99b4110ec31277d8af1dd274c89546c8b4389920d56bf05f14a51a1c99abcc39c8c33ecab66a4ecf09a448e2264c346c2a5868b146fb41b5c9386b95e835e92b46cfb4c893a2d9e22c20d024e6632b2aaa691258c6d0e46d2b0ce264fefb61812d0a66d8c99c9c44b0d56a7)
(k 6 8 0xbf29c5fbec43a4e4b9412c4bfa38892c54eab2722a6baa2c45aae662fc4bac5f6cf14e10aa719e18cc244a5d2ac3)))))
(br 94
(br 68
(k 7 10 0x2ac7da9cd7132538bb8ba1c54976c315605b97a1c2acbb43c4d4e6d12a14f5530e2630c69aac36aed0e9d1564aa262cc43aac89a96a7278a722e77accd322e799deab93858a9c43b0d5244c8bb5c21cb1379a6ff5dd1421c672a58606f7f9ce9d5d86d23cd73bd662aaff1ec9a8fe4d576e70fe1945d33a84368fe22e97becce45ce75d9bc85a5e1ae5d9aa0d4ecd)
(br 156
(k 7 12 0x40a3c59a5411e33566594e8cd1df41508b3166af4a9bc57956519427d0ab28cb3254be2850e2a5ae23ca91453ca555e8b14b21c57a54a31ae57cbeca25e7fa8e022cd3a9903be8e9519ea12b9211427911ecd3389d2a4ab166790f2445dea14384188722e02a1275aec308b28c478fa6ba0d0220447995521941bcff5199ae74c820d86668e466a6542a7)
(br 46
(k 6 9 0x6790ec335c368c335d06a7043b0d42538f4b28951deb329ea2504fb11651c5e8b2719e6b95f0314220d3acd)
(br 35
(k 7 11 0x15e930fb22d5230cbb4c854cdebb4ea0c409264e843c0c3d90ebb4cacc2c49d265662a451e4a89a02995d85d9f4859ce8b1fe859ce9957899275868f1665183c9de8722c43aa4cd61a84408de2ed86938832862652ca5aa44caed0e132651f43e8ca815188349c22dce1d506a95884c93ae728451e1697a229aa0d9aa7)
(k 7 11 0x8f21c4e84a9429d43847aad6369141aa8b10da9d9ac84ac87d5190e1d47d588a928e7fc9e8a1ce4eacca723c5d9a6952845da664221c79a2e1768f29dfeb126a79861a3ca77fd2c459567da2e2a6572f1ce152875085497683285ae4ac7f9874b479272ec4d52b73942a953c843765)))))
(br 102
(br 84
(k 6 11 0x13a589ec5893a8712d7f9d453a5e14e61cd6223ec3a94d25d473da9c1d52ec37f83a93a8726453ac62e4726a88ce4998ff7d87521d4e25c9aa1d861ce24d2e41a9d6289)
(k 7 11 0x2bca3494a3a829aa645194755c5c4c88f55899225466d1462fd321b54e29d86132af0da1ec879aa9dce3acbf30c3ae6aa38bbbc25c53a4d0a10f35243015083ca4c97589211568bcd53a1b429cc64cc6d43836d062f3544acc30cea2750e29c88accf624c958a3a9cc377c2c28cd429cc32883c9d6824cbfc18e57119c8871264ca8c7f86f8ba9c1bcd35392e43acd1295))
(br 78
(br 139
(k 7 12 0x30c55ac4116972edfe29d022ac43aee6b2106324e874595618c4aa1d76bf06bb0d06558ab102bf81840afc9bc852e5d82c92740a8c4ba542ed32388bb2c92a5d502bf0f655897176bf4c8a92ec539461bd764741c86fb650a32fd02186b34a86ba0e420a74097d4ad463a25d03204952ab35969741ec8726441a05465052d15249ca940d465e89)
(br 119
(k 5 7 0x1132516621d4e4d556e70eb21d4e0beb392c2c9991349c8753bcc296a779a22c3)
(br 129
(k 6 8 0x3b90e4baac9c89ca2e6a26abf368974ab3c9c88725c589435fb5e4b0b12e28c7b22d9e33c872b290a5ca18dabf9295756d59555754e532ff)
(br 144
(k 6 10 0x55a9d411666b95649d396793221ccf2ad4e264ab33d872f24a6188b678bb17d5496b5d91d394cbfc1f42facd4e25c59a9d86f3)
(k 7 12 0x29c4bb0c738875389761d7c539864bb3c21d5621d8612d496b2872c61610ea730dfe2acb6ce65e099acbfd2f9f873aecab0a12552e21daec31024c844a0ca143a9e6aa909735e1629cd725dfe40525255ce29cd7272e7978739869515661c044b9ae73c9418cf34a946a79a84e64b1d037b0d4e6b92e17c5da727d29dcf5f12e518935fa667eb3)))))
(br 142
(br 129
(k 7 10 0x931745994655a245294651d573914b4b96b2c445c4e8e21c9908945b3dae2fe2f350499fea3449b412e45ac57e24c85a5d6642c12e8f45bfd5e42c44c5d46811a64b85d8ff5798cd39c8970ea87043d457f171518b8977db3cba25d1295)
(k 7 10 0x1251326d0a35c8a32fcb1928b153a045392e2edce950da39cc314eab99836a264b35044a8cda22428e7db4ac66a1b444cd566116a709753ac44590a5ad5b1725d4bafc3e9722e88325d12a3408a081ca85433ecb3a897429df659a252b17))
(br 150
(br 139
(k 6 9 0x2aca125440afc4a902b11425494a2cc43a9cbf10ea340840a95624712a29ca340821d02a336a2425d023ecb34a8a12246bac66a5d)
(br 154
(k 6 9 0xa920454ac436a244bd47438b311c5d4085d5888735c409b51379226588cf4a9e621c4b94e67956b12e85f35c40c972ea1d133315252840ce52a14e952e8ab25d12c3)
(k 7 12 0x29cc30bb578a1255872114e4b89777a0630c5794e2bd2e2b29761cac4e54e61bbd034a853ac435cc344d65530b0d318d2a535130c33eceb5903d9d54e7dac552085ac95f56562a906321ccfac889a6a5656535598193707553cfc2a4bb539875308bb5a4a79d1e42ff272408a6a2cfb30d5246cab30c3aaa6432f)))
(br 166
(br 54
(k 7 11 0x4bc8ba06a314e4c946176e71323d90ed32066f4a8c429e26176a516639d769925677a96256b345e5ea7438811dea526a995f89922ea516ba8a05464717e40cef2568212673aa451956b309521de644dceef538a728e7facd037dce425469a1d661272a5a65da1d4e1df1321d56264871e66790e81156930ca69bfd4689)
(k 6 9 0xa32c50324ab308b20226562ef23877d15121848930c77966999ccd42391217e578bf59913519567229d0312e5f94625de6ef162519275fc5eea81127a28ff2046fba8810c6699845f96442a667295))
(k 0 0 0x0))))))))
(br 117
(br 107
(k 7 10 0x33616a9099919412663f0d24652e16f90a31473f67c0c9789794e8158854cec9ba770351c5c908cd5488329ca6955f2a127e336465b99e2dc27e9b23c9d40ac43d99e29cdecd8b84996ea91514e8a596be65efb)
(br 119
(k 7 10 0x12f18757246a7099a9e2651853ccede2750d54c5c85843c36229190d1f56e48c53b3da614d53c8d0b444ea4bc97a6a30e2357247370a344ccd85a9d073915e4451748d4e6194130d175b84454ecf698cf45caf30c25b138ba9d072b)
(br 103
(k 7 12 0x434f940c5190db78294daa381c5c14f0b86a073916e116cd5390d22c3ea1a30d3af918695508a521a92a8c929f6b71277ca9da61024c986438ef574dc869f2a745d072b093ac61a45c6b22ec34a91f1252c557271622556e2768351c5e071d)
(k 7 12 0x22658cfc9f90ab7a4e54a3ccd0a110254a0d1f2b0a19fade2ae4f1d121419561dcb3484cd37aec3792643932176f90fa4cc0d5643586af1f24748eaae4a48c478959bebf1d7d8c30c38e9f24e656fb9786f23c428dea110d2554255c744a96255aee2eb7))))
(br 129
(br 139
(br 95
(k 6 10 0xaba6427aae9d0b73a932a308720d322ac8321d3a1324ed254d2af35478ab26546550a38e855cc6a52de020c6ff295769725a4581cd3aa38e8399169d1167da8dae81)
(k 7 10 0x11d0b926c7d27642bb12e2ae265344bc752d5892d12ebb4044192e20d031d518ab4048312ebb90adc9da4228cab8989092a9724289aac478ab89a0e8e13355c4c2951e99ac49d8aa4ba8e3a20c4ed06a3090d1cda66aac51a429780b3c4da6613380a859a19f0116e839083d867ced0290a0d46d7))
(br 127
(k 7 11 0x9751cac9dc849086f23abf23a9751ce45d86713943aed7e2ea2fcdb4d06d9cc3426576cdab825e564ad376ba3b751766ba3b511de33c752657e4351d4bce54612b35d16cf17e9912b67a764cc345daaa17699abb36434109d9097e28c4ec86561b4a38e9372dc4864e8f0b393a6ebf07dab8b35184ca7642975d84794640cec4994645cdc589434ed7e26d462769d90a5daf25)
(br 133
(k 5 7 0x4ba8e72cf25610ea39cbbc55e6a9cb5c2bc36afdae4e4a325c1f52e1f56f574dddf25)
(k 7 11 0x2664c8504fa4ca8e4eab05054699aae4ebf1f64945fbec7dc7d46b705f9b49f97ea3498929f6a35bb5c589165ea7e2c64a2acbf494a3becda1064ac7c93c95460ab52c9c4aa5c4b8899b5574799b3c2647d49d562028725a9ba4eab5f9574852524efb5b85057e4868e9324a7daddae0fa4cc7c17caf21e3e24251d064f2b24a93c04508fb5b8831ac8b57d1c4e883405421069d51b5d9ef9))))
(br 141
(br 119
(br 121
(k 6 9 0x972bc9c8979aa8c1630d4b9ce0814bc357f33090d553a20d7a1467da685d1f49cdae1617e5e5067d139b5a86262548728cb3a421bd4658a5c3d84d39afc526ae97a0e1aa7)
(k 7 12 0x2dc15e539b437a8ed65bc2c5ec4415e51c2d11438bf73888af24c9f497a2688a850d53850a1a4bd46a75b82fdcf331399787d2f62248c1850f2f86a9eaa8314e07d88a9dce20c73c956f2b2221512427cd554d50a9e5e2ccbf2bc3da5c2aa9b37a9e4612f252ce598f92f542a78583e9cc4bc956f01))
(br 115
(k 6 11 0x19b1112f5396efb26aa3c842bc66c46664fc4bde62766a8891c2759aa135d4e2c52f4b4cd7daa45b94e2c55e27ea78586f28cb70d797a9df6bd)
(br 107
(k 7 10 0x4bc4e99a889f6a914e92a9214ecd88848d32bf4bd214fe02b315e97857dac58c466a4be429f88b25ec32233350845cbdf6bd1e64c98614a873cc134c5a4a657e17f233cc458f351cbdf647c619333f1322a4a526516265472f418919e6af1633f1163788b41cbd4f0d)
(k 7 13 0x266106a127e25e1a88a558693abc4847f28c59b4c3fa0e5e9290d2227ca1a95484908a9435072f618bb48c4b5f31f10d9ca572f7dadc979e642c49df64ccbd2124685cfcbb3cc4ca429fc056628a36d352d27453a0c4953b012ec5392f7dbcdf22ae9929c91aec998a797bce1abf))))
(br 105
(br 144
(k 7 9 0x668992f44c99aef91c04918b75f84eaadde19a9913aa76792349d471474ebbc53b3dcf130ea27576404bb2f43a976cd4c84bacc1d57a4ece44e9330112a5487521d3a10eb306fa3a4e8f5e849d1e9d4caee4aff)
(br 147
(k 7 11 0x17a7caec0daef3e4ea2f4f95da574517a77a3a226cf95a8c73a5e2567cd168e2f42ee92b33e5fe2227fa8c404da21c752ad468f2724ee02b377c943e52f5f85fbe52f5b8bb1665e8bb7cd148e88f5d9b43aa3aa37fbec4adce3e44ac359e51d0d0bd91c05df33)
(k 6 10 0x1ce4bddf130811d67e97a8e39cbf33ed70b25e1ceb3858b33bdfe1665dbfdf32504eddee789ccc4bd6e3e53b1492056651df2757f90d073a3be59efb)))
(br 147
(br 136
(k 5 7 0xab14e92af499a4b2b4340955dc36a240423cbf91aec479164db5e8b17)
(k 7 12 0x2ac5f8deef3ec2ac7b12155a2e8e1772b7db9c435768083ed4e6b8976797e2fccf55a2c3787b1bd7ebba3c5c2acea8b8bf5da1a29cbf167391ce2757ebb17ad77d8bd12e45c5e03230efa09f61de5992145d1c45c5c5394651d66fb3a850a9ca0abc909213aa5c508b11d52ea395825cf645947178089d04bc5d1eb111247a6418e5686a2e434f64ca5425d62b30a70de8f7daf576ff))
(k 7 10 0x123145267558bc047790117ebb8b8259565fa2c9aa8c91875a3abdcf131ce1aee70754cafd4608b4c9ce754052b5784ca742559e4ccac61a4a8bc04459524cb5c29d5218ca922d32754b8a722c3e8d68fa544a89d4394718d32bf1625992a5c8b94ca5d76ff)))))))
(br 124
(br 117
(br 107
(br 80
(k 6 9 0x93dd52124e45e434d21691a7e1ce2e2dca333e4e4fc5b99f27b9d14688cf4bdf62e4a58bcb43788d1bd9e2950e4987da4e9a42c57c8c51c5ca5a4e54b3e8a55)
(k 7 11 0x2dc934b4d72f25e5489b2dc71529e449a8c81a3e2eca713f49abe462aeaf8584e88752aec8890aa72223ba8e2e28c51d2c5789d51c0d9e0e74d17654cf44399e49a7452cb65e8311eaf8b38f99e4b53725b25117928b3085b5a6e6f3d3c852c5c45d7659c7d0e444af204939ac52cb65e2ec308fab727e99a8aaf8992f47c23d1f8b96e1f59f032bc3ea4d468d))
(br 93
(k 6 9 0x1864094a832ac9ea426f10eaf24623cc510afbafa5e30c7d986a58badc5150a23c45d6e95969172bc8badc3892a4bc9d68a1d1aff)
(br 149
(br 91
(k 6 8 0xa689567d64469424a8ff3bd0b4522250850d2d5e819f44a8855091ab90874e89596842d3439a2e3bcd343a768a28a9d3e88bcb54a59)
(k 7 12 0xde7dc9c3aa1c2564ec322e23c8761bbc499862d4c30ea33cddfe30cef11aff43abc14aa2a3e2e48c516271730dde4b45493f5152d50a54a3485fea706fa281726749ad443a8c9a8ea3391aa6a5aafa58a71a62e47d5aa4c2d565a6a5a86a864e0ceaf1252a8b5544faa381849d1423d3552cf))
(k 5 8 0x1571868729c5194e47e964fd571731781b3c2acc333eae4ed2f43891c4d4e4b452aa62eef))))
(br 129
(br 107
(br 81
(k 6 9 0x5d24a7d9a28d13a3ecd1b695436843cf443c552d2ea941b47596ae4b686b1d42c8aa36a4e9a5653b10e51d26679567a19e834e88709dafadccf3fe2a7d)
(k 7 12 0x5b97659a345ba0c8f9fe67a5c4c8ff4e94a5bafc1f6cf3594b0fa52cf452cb4f245c52b450e2957e083a5a767d1525289720c67a76bf4ec943fccf4e94252b4467beeae5b16e928f22e4838989d2957e6d15944d6e44d9e0e68f1771f12ecf43ccc33e662f49d9287f97eb313ab71265babcfa2bca119e970b73eafc33d1745cb57321))
(br 127
(k 7 10 0x2bcfb210b95acb45b97e2bcb715e5c94abf3694109d5f8c50fa754bc964207da6d04484fa5c8bf39c954633c47abc3eafcb719e2e57e1dd5e1f52e755acac34d1e2e4d11324eb4d0e1732111aa34b85ca349d5f892a2e87242519214ea5c4a94a4eafeca25c90a6cab936479a2872fc2fc8746ae48ebb)
(br 137
(k 7 9 0x2ec5aaac8b96a314959567d2f88b9cc95a02b547adc558b52768717a80976b716aab83abc5587d0fab55b881404bb8bafc3ea2e2d67e2d428ce65356a90a0e8e2aca3a0c93a1cb9147239275aa2a7d9591707d51b449aad602cf)
(k 7 10 0x4b56a558bd43abc5c94a808935a896a962ebf04bb44b5a38ab16a838392b0af25e5a3467b4711a3467b015cb3c4f55e1f4b5146d119e5f8cf90c945f8b95196b2d9584cd2155abc2e5568bafc7d921578a352add760af33e77590af2fe76a396e294b92fe2e67cf60327))))
(br 141
(br 137
(br 103
(k 6 7 0xaf29c770bd4387d5185957cac1367da293faa88d1f4a114e73a6c041cd4e28c993451a53515508af29d6af3)
(k 7 11 0x699067d284808a1534bd9f94d2d420e9a5ec565eb701668eb50bda3a0d262d4a1618a12da3469a3457a832521669a1657ab55b9e6af041a9c57ced0e0a1554e60c36b57a0d6e14293d04b514d4d54214aa122a7d41a9de6ef1154ed0e26b2f29a9a94d2cd1d2629c419f4b55b88a9dd370579f4274e6a153bbde6bf))
(br 147
(k 6 10 0xa6a5abf2bc679862fcaf15eb72b2cf16e6795ec32ccac97923a48c33eeb29294b15e5f96e67a345b9869da2c04514c325a86a956e24a8d578875faec142a7778b522a96a859e5055ef3)
(br 97
(k 6 9 0x25c9697b5912e5da433f0bb9687d2f68a0ea5dcb4bdaca42af242176875b92117a0baa14392d4ad655f1f0b53b8f310e264af2d4ef47a2850d164225c4bcac25e3e9bbcc3e8a15ec06b2cf)
(br 157
(k 7 10 0x2eca71664b87b5390e29de6ef09b0faa70fa97808a72b290a5de6cf24a4c879a5d6a1f54ebf14e10e8089779a9dde0b643d55012ec5a839bbd4ef35fa948f8a7438b547cbf49897678538d11a29583a4c998ef929152a54e8741849a6c56449ace4a8d19e438bf49d342647d469155aaf6024349929d761dc53cbc999154c96b1f0409f49917eb54b90e484bf53bbde6af)
(k 6 9 0x1d5012ecbf0b7809e6ef0499ce8e2860224de6cf2169184690f0b06323602b708d296ae4cecef37784a95541976bd8386f484a3d2c2574b3e8b546c044bbcd9eaf)))))
(br 138
(br 107
(br 81
(k 6 8 0x15f1272f1273b05d50b3c4ed333e8a168c7c5bbec2e5133e94e1ce4a7dbfc2e5133e94e2bd2b22e6624df6f3)
(br 153
(k 5 7 0x33d3b4ac91a9221d72b316e67bec5e8b7468c350c4c1fd4e2f47f4d92e26d2b578af4bd16f3)
(br 63
(k 6 10 0xc37fa3e4f23e770c38facc17eb322e1691a3eaf276344c38faec1e586276970bd4b696797f9f615446a04c389cfc8996e67849bee763ee4622ca71f4c33ede727)
(k 7 10 0x2cd1a4197e8b0ee5eaec689862cca92e4ee1e47fa1c7dafd269719e7f98621c7dafd2e29c8f9fec33ed764ec8b21725226a7226d15796c5f889b0c6786f79c9d1619e7fd2c49d3f91cf45287fbed42bf4b913046c4e7e5fc8c5ebfd7642c5e96e529264948b46c4d5f451232e67a20d3a11633d4e71116a15e88b1e67fa5c91a1626ca779abcfb21))))
(br 121
(k 7 10 0x53aeccf0bf538a75aa26af1725f895a842d6c625e673b57c7c48cb3ccd5e47d336182827daba844aeaeaf89bbc136b516a50a9c3e97aab15622d42c3778bd24c136634b837a6c7d518b945a859e2848d1f45c94226cab3ec84468ab3ea8c3e942c306322e7a5eccc5094d3ead55f27)
(br 93
(k 6 8 0x5290a26d7a5f92357c9c345563450e6197e3ecd108732b0d6f1f0fe51851a961a0e31f12e43a153a24a6f22c578b35ca648fbed1a11a9b2b24968a8f29d7aff)
(br 128
(k 7 12 0x9ea76a55fc9c2d6460fabd16a99cbd6e5f8a11748d2f4698b53467e939f59f1307d48d33618a12f45ecbc2347d5597b2393bbc12e2b9329312f484a3a6a84519a61dcb34bcec459364d52f536962d4979dabcfa3ec3facc5fa2c5f9669728c1469b928b35a8519f516af468a30bf4cd5c4ccec5f947494e81c51a50d643f91622c7f16cb55789b90e9b265a652c69cecfb519f57aff)
(k 7 11 0xbf33cef1debd25e49c45947575f8bd6785596f57779f429cab7796e146595fa945f99e778bf33cefaba762da9728e3e33c28516bf2dc5b99e5fa5d1a28c5aafe5ab923e4848b6784792721d428b77b0c9b9599784697a2d69b370bd2aeb1d356b2f8987d1865196b3b8f88707d5aaac18c8720cfa5e88389adc16eb53eb0dde125a6c84689251f50da9a76a3226ac8a15bad64eaf)))))
(br 147
(k 7 10 0x12d18a5989529df74509d9294e89a1c2d4a311efba2a267d29a9e8fb96ae42853a5e8cf2dcfa2ca628eb4d0eb2d5c87d8bf8bcb54b2b14e5b8b92957e11e439b49d21443af5febb1f622e734e82fe2249a74acaf64a0bd7799e9b10a50ae67b01)
(k 7 9 0x28425cbb8b93d77cec3e8ef33c479de67aa54233d7b1308ba8493a697a1252653a97809455dbfc5d97e4adde3bca3c1c368ba3a93d42c5c106a18b8bf1263a89b40b3df73b5c8a945cfb2d4166fb4a9cc215664986f51ae44bdf616e4ba54bf8baedff2d))))))
(br 128
(br 129
(br 142
(k 7 11 0x12b3f19e73bec2c4b712aa59fc5c2acd739d1e39d5e5459e17f274fc2ae8e52c5c738ab678a55fbeed26d13b8b8bf0ab5799e872764e39c16ebda6817cf6d7b5c5c5b83bb9caa4bc943e93a16e67a5ce7398bad19fa8c254af23cbf5b8b76b84a97a6b9bc4b97a8f2fe2e2546f087559468f0e21c48739abc36a56bf73ccc1275b9ae67cf5596882c4a325e87179a82c9af4916e1632741d5e6baf6d2b5)
(br 102
(k 6 8 0x14a4995667c942ae662accf92c4477a6e4ddaf0b0bf28e8f1bc8991c5f8bf9d9ce7a23ca333c94a7e6f2969b17)
(br 107
(br 94
(k 6 8 0xa110e999e8fb344b5b6954485361364f21d421ac874c85aa6c93589f4a3a222845d96e9d2bdcf59)
(br 158
(k 7 10 0x20c8f26c28df65aa2e770aaa10ba2947d889252b2b58587d14745a962e5922e22e2b3513242d173ec842149d1468d264aa16657a149d2d6b22dcaf252b5057adc874da8c28cf6993e849d2c4ca157221442d174290b444fb391365197494ad54ad1)
(k 6 8 0x87a1e673522a9aa34aca2a85a2e17f3b24a87264528a3294f7179aa747d93513b253ec51b46b2162519b4344fb0f71736ce54a44cb122ea30af8992951b444edce8bc84fb4d)))
(br 137
(k 6 10 0x2ac2d52655abcbf17a2f56a1f5a2b716a535a2cf22a9088f2dc358da458734e57aaf15645afe6607d55946cf27aa6abda2e708f4e97a07d55946cf0fa52a3e7a2dc9ca969b17)
(br 147
(k 6 8 0x2942e56e52c5ca8c44439215890a16e67af452bec23d4a5caead19495f2e42fcb24a8a313aab68a962f3d)
(k 7 10 0x59a342cc599851b25115ac97a991ce3684ab9d7ad10ef41e7a5ead468911242b777a0e146b773893162b75a9f4498ef439463bccf1a287254bf4851a0e62e84396f3342a542ddde2acaf25c7d67b467ab919e45d7e4a8cf6888f2bcbf0e6ef998e717f172547399ed151873abc15641ce69acf08f92a2e7dafcda3bd070ee2c8cf68cf56aa5))))))
(br 135
(br 94
(br 102
(k 6 9 0x5ec3fd6653a26b325129a392949a224a52faccf47f86f3fe2f551123ecc39786ba4e161be2e14e5091c1bd4e894e5ff4d)
(br 107
(k 6 9 0x29ca12667a2233d13335b6954484871fe9ac4d4e22c6193c87508874c89924d627d038a75768d9350bb97c858759)
(k 7 11 0x2432f0a73465e26423ca12aa9cd19a8930b239d1f35578455272f28ee712651d56678a9c553973cd4fb1325622cbbac8a396b5957842926a72cc5aa3c689322cc8f5da1caa28f2716a2ace45794e851163ed471508f28caabb3ebfc264a12a9272ecb50934c8a77fc54fa5552127a90c9c4e8955789d2254ebb1211565dd4c538cf2b97c56b2c3)))
(br 104
(k 7 10 0x3da9426566ff14a558d75187914655d151a10ec34e8ab33c4692a5293ac314e518972154ad79ec442acfa10eb37f8cf226ab52825cfa46aac46acd7210b4eacc22c7b265594ea9ca36bb9c52932a884394711a2889946ab17252a1c95a1655976999a86f51c4aa9452aae8a9f67aaf)
(br 119
(k 6 9 0x2848bc44e7094cadce0873ea9cb585abc8bc9c21d4214aa75787b29aa18bb3448495a687d2349d9a88599d9a09566c2c5293246cd55e24e9ea5622c3)
(br 89
(br 102
(k 5 10 0x12145c1f693978d7859fe285863fe2f5725e8584a91b257f846c8586af0368bb4ad162f11)
(k 7 9 0x8ba1c439275711a53c449c91793b9c9aa5e11abb4adce1213ea9cb585abc25e6a2421f66a975093525622217214d490a355ec31118b84e932e724ca6a1759908285874b07d0f69d235cebb286aba970b9ab5c2666a514a2a5473c844ca2f35468619635f07dab87d88c5c73a653a3ec4ba4c469213ea842ee4a61abc4a85dcbca32552192b9e9aff))
(k 7 10 0x13b279ea9aa514a5c9b47f8b935cc31f68b3514245dae285865355e276b214249b5c85abc898936bb9c29ca32be9aff3e8af27a264a1a6d5d73210e742d5e2749cd35fe2849cabd864d5451fe61a74898977f8972bd8625dcf4d9582e91a97073cf54b27042d368e4bbfc25d42c38b87f8af85a9c18d5ec31865361630e5288cac1ff395094588c5d9a95)))))
(br 141
(br 119
(k 7 11 0x50c2cf3444948a52d43ea9e160fa4a8b2a579abc538a721da6998b7688bf29c2854e5b8a11657e731334a86b68a5d4a16aa512e48ca553bcc5397a871213e8976893d2f56ab757cec2f646928cf68c9ca28a16784182ea1ca51bd42a7978174a550d153d4961625caf17a50a9e46cd)
(br 104
(k 7 10 0x2be9f8b55351597adc83a5e59cb5253279e88a9f485a69072d57aaf02dca2cacfa935a8fb2567d4b84853f39a6c296769714a4d8b55ca4c28d36bd46b3c7992127a90c2cb75789923521678468f2428af2d4a3b3cf457a929085ba0c8d51d365e13628d1ab7136578995eb3e7ed7)
(br 94
(k 7 11 0x4fc28e7e10a5a9f626b706f6687d4d8cd49d662ab074191349d595aabc938b5898b54ad216184dabca728453a8d9acf0995799e1323796aa6955599792f33d9a0b54d932af33d2f90822d4e0dafb4db3c539595aade7ed7)
(k 7 11 0x1e629caf2de5f4d093abde7451725147d5792f12ecf61891afc53986cf66842e8a66b3ca6857d1d5985a5ed745c846199a90a7e27e90ae4a492197b0d6e1ec93242875f9211b44a8c34bcf39593330e9290a3448cde4450e49986cd5789f97e8a93aa681bd3a599e8a766d2479a4697c85aeb3))))
(br 138
(br 94
(br 102
(k 5 6 0x6f1df5919e6b92777c8c2bca3468a322cfb30d42ff)
(br 172
(k 7 11 0x48cf3246ef09973a0e247332d64eaf12f99850a9caa2bcd625eb725f0716acf14e4ee66e73ec4c7d8f34be6625e9b2bcd6d720e48dde4846b9df332ec4cabe5ec30a14584790ebb132af2d88729cc3494fe30ca70af2ece734cfa9914e61a864215f2f44d6a284590b21bce74c9f546ff)
(k 6 11 0x13b48c0ff5d95e6b4c8c335e672f1426894e1ad33130e7898fb7fa8c0d6af2472714e50b5c2bcd329ca190bfcb085bcfe9b132267fa8ca22472710eff14e256e757c4c93a2639d397fa8d327d)))
(br 104
(k 6 11 0x12f03babd324cd4b2312f4ec3f946e7529742145362655a467fabc52946e728851b3cef11391abc57bfc598898d74d57946e74c9f46b843a5dfe44cd72cc3e87f52aac4ca8dce9d)
(br 119
(k 6 10 0xa39a9f55e15ec399a4ef313330d9a121aca84e793cbc578cd19b2193c8c4d549468aca8445b9d3a39c4ca9b213e8a5986a129691abd9aff)
(k 7 11 0x1593345fc8c49d5e49d9e4bdaef315e6b8a735c49abcfae713a5c893284e70c3a6abcfa2859aff26a157593364291857a762be5f071496b88d57c9de62469a9f491a4a99b5dce3345f94606393b0cfb66d2439d3b28c994e91a28cfb35125469252653a25e9f8972be77592ae73851b9cd325e76993e89311aaf2853b66c85feb3))))
(br 144
(br 102
(k 7 11 0x1de33c5095eefa28ef9e8838a1236aeaf61812a469ceb2af92c2c9984597b2733cef618c3a6c8c2fc975ae7615ea1a6850b3c2355f4d6184eeb258a4c25d2a46abc4796669af64aff17a919571175b17b23938b5c8e7620ea1a2a4a3fc37885156bd2851648c6f3fd2f3f1863fd2ebb07d9d97a50b4e9b17)
(k 6 8 0xfa5097b17142738cf5e88ba9c5eadce73ec4c3bcfa41d262fccf3bd42534cf3bdceb907d4ca2e4ec4cb9d599291722e7d0da2cc972ecfa99a6893c941ccbb4c9f57aff))
(br 102
(k 7 12 0x1254451d13b7d8ff958ab15e18dfec312f4995618d3b475fefba4acc5086d496221c45928458a26921b412eff58d25110da4f692852aa1fe721bcffa4a856626c6f17e43a143fca51f66f9ca46a108526c6f4ba4b114ac5c2bc94a858621494a862e92bbc11e579df339189c9bc1577d3fc8e2e1f63ee4628513698e88d0ff3beb2894e64abd)
(k 6 10 0x1ce4951d7facc142875f83e972959e8598ff3bac4509cea32fc9d9ce51c6d39a563b17117223254e88539e7aef1de8b8ef45c3beb2ff928b14cca32d63abd)))))))
(br 134
(br 119
(br 121
(k 6 11 0x4c94e5510e2fc8353826a052e7d294998970a3afaae2c52ea70772857e17e8517e43a854ea5133b3aaeaf8d8bf17ea1296c3135a58ab22e8eaf87cc451a4697a96ff)
(br 135
(k 5 8 0xaf49c52ed6eb0b5a1e9652c50bad9ac307b10a50aae4e6195b6692d285d717)
(br 65
(k 7 10 0x5aadc9996b0330c8d8b581a942bd17051a1e5e889112bd6f1b9ccc446d0e2aea78591b30c99932539873baa8af33c51a653b40e8ecd19e6183360ec319aa79d866a9e4629ca54b62e18653cec21ccd55d4f0b12a13b889f56251c5e72eb)
(k 6 10 0x49caf30c519418fa5e12e49d7e7d8184dad5a6ff16e28e2e7f8b71bc7f96f4b5084d8b1539471769bac2c6579d69da9cc3858a12bc4b97e9917a9da9c75b0dfe34c378b169bae2ecd))))
(br 127
(br 83
(br 135
(k 6 10 0xcf08145bcc40a1c5fa42255864550e5281f52f7912e36d0497a62fb498a0a1c9710e40afcb157d944596a4ad2f163317daf450e8e4bcbf116b1528a9a5c7dd1d9b2d)
(k 7 11 0xfb0fb8e9767f12e4b4bd4edf6a317e26458ced2f2125e2fccd0bf3eecea39d845d2ca379866a5ca36b8a32fd771513ba58812649524ecd7d858a945e5655196331334254b1264fa16ea32c6626699e56444b50ee155464a9274e59aa18e976eb))
(br 74
(k 7 12 0x177170bb28ea2fb0cd51a3a45c2f5f72d5db4c2ed9b211465d8a35f83ea3aa31b4cd25634c975d8bb66c86830302956efb30e5613f69c5cc30b345e72fb8e8c325a2651efb5dbac5f8a506dab86d819f45d8bba392e52d2f35a42af2aea392ecda08bd1627d0bb96a949ca82cd8b89caa234d627d0a3d965aa5272a0b35f622c5e88b50a3caf15e5da5d870f)
(br 56
(k 6 8 0x2dc8ad0443e2a68a1c4b5768a887087a0abe1f2f263210a51d6a1a88a125ca22a4a523a87a8682cd21e336423ac4bc3e2e23a5dbac2ed1e4bc3df625c79a6d6ab1)
(br 47
(k 7 10 0x7d2645d8672edd6b121e4ee2a2d60628d12bf12e51d4147851a64fa44b3419cabaeda62ed4d0bf4cd5e2a4ac5f8a36bbec2d699428995eaee1f2f0b14bdf66187d9154ca8caa40ceb8e893a06bf1772f5285889921d468966d2421da621c2650eb38785da664205aadd26eb07d2f4875992f0f588c32ec9714a54a3c4bacd9b5b)
(br 38
(k 7 10 0x1762ed3675becc31428b8bf28df6619325517e26cbf5d9036ba9414699818a32c5d71d1523c9325f845a6542115a0897588bb4c96d12cd0b78e85b55e993ce821e65dc5411e3bd055f0f97a4225c4ba245b8b55790f485768f16a9b588971264b88b57a844859e18d5e3ad8617a995da3d9b5b)
(k 6 9 0x14ab126c25ccd5d8f3162bb4d99418615546f38aa8445c9921cf335d4a49e3ac50a366851c0c33542eb8e9e610e5547451b357689))))))
(br 121
(br 135
(k 6 9 0x1464b88b43b3c41afc4590ea712e284bd53b0c5fab62974130c8b4184394625d628b07d5faed4eaf23e097558955dc7d0e12a9729d864f5332825eaac29e66a0d2c2fc974a8bf53aed5f1d)
(br 141
(k 7 9 0x29c3ba9407d284eeaf53cc43b94757c7c2bca53b85fa9e62cf2da09b6d2957e17e58db428d16a55787d5b451a7aa58f85aa6c2d57aa7083538a752a2c524832d8b126481294eea311620d4e9988b2648da0abe5ed7)
(k 7 10 0xcf0c317e7d4094a98abc5f8bf5292115ea398a9c5f95f1f12e5d8a733e626195704da0d03332d499a433157c1c2a44bd16a529e6610249cec3ed2ca710252ad44694aa5a560f2814d8a51e517335784ed028329c5ac7d46d7)))
(br 125
(br 107
(br 83
(k 6 8 0xbd11616d270f126a3097678bd24e1e45ccf2a5d6b114a49844b3c990eb43d4138a4d5216d3312f49c3d7acd)
(k 7 12 0x4bccd146d10995f99a518a31d693589f443e5e66875a069b21e75a4c97589c45b8931f51d19e87a946b9e8bd26449c3e5e16e67c0c67bad0f5887f4fd2f2ec22d4acf668b751a0c28caa52c992c4a340e3a4bc23cbf5b87167c0c24f5f3791e67bac858f25f94715528a52c49907b25eb124cb68904799e37a6c75a4c97589c59b49))
(br 102
(k 7 11 0x295d6c31768ea1eab0de619560ee509662952b1787a5c4bd761be3a1498e8a51bcb39cc9c2ad1e9f9114b4deeb8b8c347475947938c31ec6f5e8a395e5b1787a9c1278ea8426a2a9913259a26922ad2f21f171568b5392721e93a653b21f174aafc53903338d340d0641e3a0959cc5dd614eeb4bc818935ec761ecf)
(br 117
(k 6 9 0x558d73d0b361a5443d1d55ac48e8c322237a8c295068eac62e186519631787a9c4ec9e9628f29b5f8e84ee4f1d8388ec9c3f82d90ab14788f57d2b398badc8789cc5c53c3d2a11120e731743d62cf)
(k 7 11 0x12f5baec538a725eb733d062dd773115f05f1c51f0781c748a9a645d0722acf418a72fd7617e6794f2f14e5fc5e1e34ca306d678cf81a2a839d9070cf81c3e3a16e5f964558a797a2f0f14e0eeab5f92f5baee4ea504792d53cbc4b8bd8ea561ec3))))
(br 131
(k 7 14 0xaf29c8722233454a1e76ab45c4295266b0c579562d56e141a5aacaf28240adc2146f20d869520629d2657869adcaf29eeab118630cab53b367e1564f4dec393c7440e3a33454d9b2961c3c2ad1e4396e1869512a6689aa2252abd0e830fa4c9a21dd0e5888f66aae7620c47aae2ebb04d95f0b1494dadd6a42c5dc5d06d7)
(k 6 9 0x21c59e830f0de5aadc9585894666d5d062676716f3f16a55c9e3a4f4cd167a09a31d87b3c468cf146b75a82bd6b0b0935793b51b3d06d7))))))
(br 129
(br 142
(k 7 13 0x1511d48733dfea30ab8399e7fbac2754756c833e88356d1222d724e4e74ac3c39c51a5d437f8a319eeb938a591ca1a261f251275189cbfdd64b4a3aa615e9521c73a8eb619e7725c87a5ce61ed116e5186892b3b13a6d679517389da3ccf8384992ea1a8ecf87bec5797e6ba1e1626692b476784ad442754a3a8a31550e2dcc623cf75f0c63db3c225513695968aadcf33)
(br 150
(br 117
(k 6 8 0x1173ed728121e999f633c7d91e5ca062e950a32844da95ae5791749d9e2768733c52e0e93aadded1)
(k 7 12 0x4da2451a1e954ccfb136254a157b44998ef689364cc51a1ed1579377f867bec2dc50b3df6bd08733e6687946d16bd647f8d1368fb51a663ec156e7459a313418254a38bafc62bfd763442ee2eff878a3c5c26c8f22c8332aa48790e89946d16ba942ee2e458cf7d8a33bccf43da2b91f651ce651c33d52d75192b19e57d1cd799839e675950c5f9562ed4c7dd1e1ecd))
(br 158
(k 7 9 0x1472ec266e745e731315e28d9e45ce75d873ccd6387b343e8cf458cf68892d0e1e164cf518cf10eb6aee66495631ce8b93367a765b7db5c5b8ab2dd762ddae1ae9ca3c5092a4eb3e2e4e5de57c68bbd0b1f668a86cf45e1eeb)
(k 7 15 0x274bd0a339e262fd136b95719ea316d438a5db59e5ec3dfe41cd70aba5c3dd67d028cfb6d6b9d689ccc273134e97b170734a8bb35c57dfe75ac70f3e8879761f5aee79983ed5d0f35e2ecd0899d6ef39d273fe562bcbf3fd763ae1e6b8579135d8895f9ae554687d5e94b12a7d10fa59b47f9d69d1377f9aebda88bb35c7f8cf3fce79588f24c8d2761e1464d9f4a8a35ae470af738e750d336b9cd9b25))))
(br 119
(k 7 11 0x2f52522e45dff2d0af68c6c9d8a72ae9614e8318655da28bcb4538d155cf6720c3a5cb656eb043a9e168b89e9655693868c2d170da68aad72296929a2ab0a3cc54e52ca5cf5a30b5784384d5074b53c2c29c44c94d1a5aadd62349d2f4a90a9859d621cbdaca543aea60cf5717a55d1e173d14e29d5623447cf441a750e1063c8cf455ed2d870f)
(br 125
(br 135
(k 7 9 0x30c33586a70cd53b5c6197230d2e6b8c31869735ea6d10977f9d66b99a2acc317aff2b2cf96cac2fe8a3fd472e5311865197f459685f20ca730c28b4354d4ed709553bae7a4945492b3d12e4792a9cd159b17)
(k 7 10 0x3fd2b1fe5299a205731728a6b8e733c97b5da233e571b11d8388ece5fe29c7fadc9699a4e952cf35e5641c2ac9c9dececf25e26d9ed7688a709d518bb35e7a2ecd766d1433da223c5dbfccf4acb62eeb))
(br 127
(br 135
(k 7 11 0x1125499a12f43a257725176c30669536992925af94b679255ecd4334bd5389d3344e99acfa09593341628b5497b6b0af4a97ac3969432a44ed44a1cb45492acd2b266af64b2b1765985da56be12e956784b8a95da3462c74539769d438a12757ad10eb5988f6187b0b996caceb07d4add5461d69889552cb4bd5885ca545191618d769d2a72d5f8a3cb4aba8f355159b17)
(k 7 9 0x9d9473a89b17e895dc5c2ee4a2eca308f5dd4d7a1473b17ebb8b8bb17692af52b04bcee729589292a8f2cd771766c9c96895344ea2544acacd119b175d8cd4b52b0c329e924a8398a7bac9d3968c75422cc66c5da6eb))
(k 7 10 0x43abcab1aeb717687a9c5da1ec310f4a849b5d7243d4e11293c7692b315e538d749887abca72ed0e474bb15343c3d860612a50e2ec3c4ec744eaed56d1089a744a9533da2a5a6695f11e832ad761673d335454b5af17))))))))))))
(br 128
(br 90
(br 94
(br 124
(k 7 13 0x6f51bbc4bd213ea9c4dd46b715992a1a4dd213ebdc3dc7ba3d566784d943213dd6e9124248c1f536937b9152cc24d0b4d92142d1e5656649515484909bcfb4b0909f62a86c8e4eaf15e6782447d3fa6deec324a7284dcfaa38a84da6e7d1270fb154dc95ee22a117272dc5462a9b9b8aaabe9626da67d90bfc14e5799e7d9489baa852e52f74e61a292acc9c3e9fe67b4c3eade2b13)
(br 76
(k 7 12 0xa324448c3fbdc4c62eef1eeff69a6c03fd2c26d2f3fc8e4eef116cf3587f7bb0c1fc47c9cd67b897c9c37c6d0306f8da06b11fe378fe3fd0a81bdd3659b5c216735890b22a42e4f2339cd64bca39270b2428a91d7bbfc498f7455ff370773bcd60de77588773bdef234d88528d66af)
(br 68
(br 88
(k 5 8 0x4780ea4f93a3d22ab1fe4d439c9c87c2daea704f7b845c9d1b11d27bdd4e46c4749ef740dae9b)
(k 7 12 0xab16e9b20e93b0c6196e3791b4db5c35ccf2dc6989bade062ae1e4f94848b9ccf29c22c631ed4ed70739ce4e8d84f818ff69adeb31308e9fd295582dd652953851e3a949ec13d6e3f87f898296714793c3beb27f93aad226b82b291a6b27454feab61828eaecfc9e35cb781c754916e9292f1df238a891a5e9b93ca3cfc5b9af038ed6445d233f9172dd0a35e062bb1711e5bc4cd714e6b96f1d27ca536f7))
(br 148
(k 7 11 0xb71bd36711064588b33c87a3d8634c3fbdcd72dd36a1071578359c443cf71ce7b84f939ace2ab47823dee1ad5e5b8f76b9c53635c6bb0c49b3c26cba49deeb750a441866ba85161135b9ae0df031c5ee9b4689ac2d272346796e40d0f0d7273dd5e930519bcaf8d8d70deaf818a72dca593793a066f206af7ba6cfa0939ad5ed119e5ba84899037b93f2367ba066f6b8711ee1be067d57a6d2249)
(br 156
(k 7 10 0x93a8d132c435cc326d4220d3a42d6423687cbca324f13ac887a3c9b58cc446d034d85395e9316e57a6e2642cab40c49d5e9315e819a69b588b73fc85abc4992734d0b898ef49d0b34dfe8f0f63786f7f96e9b519f45b95646d0349d3624f231af0b1de818af8da4f2f3586795f272dcd3898af15e6ba6d6291)
(k 7 9 0x4c51d1ee3dd1e3dd863bcb735cf74da849883fbde3a3bcf76188f0b7899ee7f6ba74246f724d5e2271546c8a87b18c932de3af74da145b869c4c5596ef74792f16f1322a48c6f8ebdd364f449e7b1b236939ef1d1ae7b9ce19e57c9cef91c56b23dd1b06f6b95e47c9d6291))))))
(br 129
(br 107
(br 91
(k 5 7 0x1f6731712223c9b27ca445d214d88d22546d123613b3927693c7451ca5f628dce77)
(br 103
(k 6 10 0xaba9439a3c42d354ca2c4186b14b94a167945abc9088d242fd24258d1c7ea1aa5949213f5278e94b2b252a2e1606b9d9dc6315785a2c589ee6a9701ed17297e91aa3)
(k 7 12 0x1ec2c51e4f4de9b0be87a8c2964e9aafc57c87accde4789123c18d1ea508d29492a3a949be967948431ac55e23cb309bc6cde8b5fc2c528e6458479ac94a6a296168b5789710b37a644c9ed662947b10f3d91d48532fd24a1a359426520da899aa3546e7)))
(br 87
(br 115
(k 7 10 0x1cc157219da3c1db219d88f9a98c35972294992da848718eaad1e6d03ac75260f31d478a514655adc4f616933eb44426169d837c2c379da6b4c8474f24c8ea6b49acc4d6b294a721f4919089ca7a9aa3e1649c31cd62617e8d26a85bb6121c5350752c8e23ebf41334747c2e3a8b)
(br 133
(k 5 8 0x9701bd665651f3d0593467a76ce64f0f12776a5210665146979f66a5764a236632ce7b37)
(k 7 15 0x8fa5bdd071663b4fd358fd3e4fb3726a04dbdd273ed7459cf50d3f6528ed1c4ae1e23af726a8ec1e964d48dbf66f2f1273de528e8ef0e30720ea19db379d92120e4348d3f61f294768e26ab926c23ce223b4b4d8777e9ac9ea1a8e90f7ed1e5eab12f4a494cecfa1073b509474bd290f2508633eced36b726a4693514222c6b5cc9e1ecf)))
(br 92
(k 7 10 0x908b68d21ed324e509264cacc7ea8c2772155bbc2428d739264fc3f4d646c3c9aa42ef55a5c45850a2c97858859b535738e524e0bf2797a2c3f52797927234d39d9dd26bf14a1353ba4e9945873a4ea39ec53c5f49cf28b1a616d21469dd5639c9797e55642839ce5f26a2f335485fa4749dc85a67749841cd4d12ae1de36bf23a7e86b468772ec852ecf)
(br 82
(k 7 13 0x4ec2cb9c51936971de83927738ef51a2649c53c36a6c8d1c697353bdee8f042c9e51c9d1339e7e1dc83276214797da6e5e779173dc162732acb2e747adc2c885a8e1224c8b508974251d49d132122cac4a347b3c236cf3588ea5e93b3c31c5c2cb9c4752773a166b47846a168f5182d92e8bb3c2cadc9dc2d062341dcaa31c9c4d51d2cbf436c2d26bf)
(br 77
(k 6 10 0xab12612f1d26a8ea8ed355a3c9d88ba5e424e51b51da3a3d56f73bc5192142c9e898ed848b111d58c5c8ba3af70c63b959525698ecbdf6b7)
(br 72
(k 7 11 0x107242d14b87eb9c34e4e8e9bc9e8ef868e744dfa39cd18ed1c779ceed47aac7ea3a76873d65471bda24743b5a727478771432749890c9c485a31d4bb3c6883d9bccf508909ee7b09eab1f6b14787bb46122c411ee7ac92ed18e84f33c3d9568f89adc22dce0ee991759e4748ea4e8f23a46e4e8b3789d9cc835b85bc4c42c2165d35cbd164a4ef2725e73897bf4d30eab73bc7526bf)
(k 7 10 0x9fa8d66e711eb70d34989ad2c86ac52e51b3c1354ba359e26a8d7385933ce74989d5bafc55811335738fd34e8eab4788f28c9a9fa93a4d9e26e23da67713751b456e156f712e378a32ad1ee707dac51e25ca368adc4d4b658885a6ae751b3e127d)))))))
(br 115
(br 104
(k 7 13 0x1134916e3fddf391354b82bd274b07d1ad2655c9c3ea5e3a07d5596e7f33c49abe2622405d49cd64e2970b2da8a91549c9e3a7d11d496161fc8f1be4e9d1128d51c244b84bcd55605d3bd57354a54604bd15355ca1289aac4d5aea346855ce45995649d47094e8a50a53eabc94b5c0f67d4b8b312eab46ae67b0f0f6212949f56e0d631929959f55ef7)
(br 89
(k 7 10 0x25e7e8793c37a8c4fd4624e51a357e7308d8a84d51aa3848a34c8848f32109aa3676a33ebfc264938788d265a61320ee411ad1b214b89951ae42fc9d93a1e21efd5190f42cfd4c88b25c8ba1ea346b5c5ca160b3213e9151215243ed764efd3c890cf51d3bc4f61e2af3d4749ebb6430b17e1ae7a5184d3cbf5322fca30971c61225345277593c9325cc851aaf)
(br 119
(k 6 9 0x1da3f4ed47aac264519662aa502fd328b8abfc9092712790942990ed4c93555ce61e2644ad2755cd422c6b4cc8e2aaf0d37e81ae6aab28e1e23451a6428cee565353f9354baae42b9)
(k 7 12 0xa5146d714a6bc3cd314e11eed58823e6a7d35d46244d75fc241fa13cb185a9e123f4a11fa3f5312e962a710b8e90b49dfabf4885884b3caac1471d049d3e96fd84a9cfa264848f233c8aaacb3350566469926a8e9daab479432714e2c4fa479430b09e4ba2a1564ca3e4efd578fd42c859ec93a1617e6f7ea65af21))))
(br 87
(br 135
(br 133
(k 7 10 0x5c91a4e5293ecf49ea86ed1da9e8590d757958acaaf290de3c876d5cd6999a8266caabcf44cbb642b311a15cb31564c9643c98e7a12f2176bbc359660d73d5087e9ad7208b6b9673d94b94519fa24eab2967ad1)
(br 85
(k 5 8 0x1293bc4d4ca94b9415990c8dde72d9449dfa77ae43f6b21ac49eb27991a52d1)
(k 7 12 0x2cd27233fc24eb33cb0c68b3c94a5e344ef91c6c729a25992b1fab34989c932ef14b49acd863944b92952b459e6b03cb0e8e14b9a9fa93b3c9ca4e49cf2c39483f4b2b30be35ae442a2a14ea32c662295356ba4ecf24e24f213cb0e5e42449ae44859f590de52927291ca868ed90a642cafcac90d1da3e972acc864e79121939fa778cf38ac6461725fa3449e42ed0634cc35fe8b)))
(br 145
(br 123
(k 6 10 0x26cee276a8c549da4f35319f43b8c62ac8aa6a633ea3449d564ec9e1564dc9c2349e3b8c74b89b9425c8326d6e0b67d26c4d53d3e98c3e8ea3cbf526d104d9e67661851e4b4b49d3145556ef)
(br 114
(k 6 10 0x593e425e4241e663bd07a584c9f30729259549908632cc47a0e8b9ec2e4e6b2fc41cd7a589193a72948551ae6326d32b12962ac9b1564d9dcd79f86bc2c9b9c893077a59acab0ee8b15649a6e4f13)
(br 141
(k 7 10 0x774cc3493be4938916b92741d16294eed10de0759ec9d26b316eef23a86850c9df22b2b77789b1f249eb293688aca6483a4d6679099869277c837a642ca4d6677afc4f6167e8cf49c67932778685714e632dddeb1)
(br 126
(k 7 13 0x2ae9922a33d074b8992fcb12d215eb2790911f652585595556555e124f9384a6172786a2c55d218387505cca4bdd64f29308493e428d1593ca664eb321a26b598a8b912e8a95993a6642ef0d63e82464f21848510e613647aac859669393d64f2d1)
(k 7 10 0x3fc469593ec9c2ae7f9dd330d04d944f249c9b5cb443fd274991a3fd274cacc3f93618c559dd6e1e721938a8bfc59c9e1a23c26cf27d1577f8f393acd1af9172ac94b7f8a1a64ac879a1aac2ac9b3cbce4eef0fa1f63a194b2c9dda24f292c426d625f8b0c9e42991fe1c64e8b8684d5554693c1c51abf598498d67d43424e6a86c4da309)))))
(br 165
(br 114
(k 6 10 0x3e52125e50c38c9e527fc349493608b94d1e4e3b4319267d0b5be4fa8d9ac4c1f64a94935565290ed435164351e4a4fa6b12986ac64e1723ecf423499a2922ed12948c36430b)
(br 123
(k 6 10 0x478792665eab3fc9284dc9431937150ee31cd4fa18c7723c4551b319f51a26c4bd56771fe9a98e1af904365e6327a86ca526d1186ef)
(br 141
(k 7 10 0x4bd1d50c51d1d8389ea65af0b099859271de5e3cdaf0d11a768de0df47799861e4359273cd1d26b32762cd1a4d863494ed1dab343616167253b44ee930d93be442c4361697a762ba6b94c9d2625c3ca2c8ea943ea4d9ed112e538ed17ea52b89dbb5e6ef)
(k 7 10 0x19e97c1cef24e1463ccd47ca1b2f4592f079aec9d6649ddef311a8e88d779a225e8993b9b9f5f20ee99276f986bfc8587d8e898bfcb2c9dda20e28e4ef324a8e9ae2357f0b5983e9471d68849d1cf323a2666a132779dbfe1b09))))
(br 155
(br 133
(k 5 8 0xd12ba1bc939391d49da2fd0b194a729f83f8fa459acb193b9416263778a36885fc95f31b)
(k 7 11 0x5f946b334612474266429b1462cd1b3b8abfc30d6672a5e588cf2dc1bd16c316b45a4c99aae43070d11bc634d83f47d9da56d1498ef6188abe556f71fe0fb3509dd74fb157c835b3cc324e9aaadca3f45b9562dcc62763f499f4d768c4c7783c97e61acc24d46d18e8b31fad19784996e7d1668d0cf90bb5f31b))
(k 4 6 0x11312759c6c4350949e76ff0b33be36f3)))))
(br 80
(br 89
(k 6 9 0x87a4d4e77ae429c97909465fbfc0ea4cc3d2ec30459ff213788b8787fa472128c8e9fabf2bf0f3d86f43d1d3f532d7)
(br 114
(k 7 10 0x1f47fae47b90f5c95f43e267fa4c7ba944d89b28cfa7eb5c9da2e318869db2717335172fd3d8869db273f526bf24e155ae1da795286b1e4a33eb3c17e7393a724e49cbfc4e636d72920c67d236edacc9cf2243273b5f2b7)
(br 119
(k 6 9 0x172ed0ed5ca64519ee7fadc29cb7978b77b87ea36735fa9452c9186793315a5a2e4e1db218783ba6deec3)
(br 69
(k 7 10 0x839578792ec317228dfe1fe5d498949f25d52a9c51a368790f29687b0c51a6642d70f2a594652e4e1ac7928e360c39acf50d878912e5a614b698359764e9323ab923ad703597479318e2c390b3c698cf45c67a4d223f51d1fa99133176b842d33212431d3b44cbf572bf)
(k 7 10 0x52c5e4e7f8c3296937109130ca5a494449da613693294c37b8912961f290f7618bf52a644d96e2de4e2fccf226293174a64eb78d89b7b81f626b733c436728a8ed90bfda60b72fd3b2703fcbd6e25d9f1b1136797e1265cafdfed314e5b84d987150fb354e9354ecff86bdcc6f9)))))
(br 73
(br 89
(k 4 6 0x8f17261a5c25e42ff0977f97261c3cbf)
(br 104
(k 7 10 0x1d5fa175fe43436a1a9b122fd7ba9c4be36137519f44ba4439a6e4e48d132449492f31a6dee0faf77fadc909fa4852e44d461732108f1aec6244b990d2c0f28b5c8a33ecde4e2e4771552ea9c970fa52a8e36cf)
(br 114
(k 7 11 0x3fc7ba4f1324e529731b0cf2fe3622cff136b7112cf172bf9384bc846192e5b7bc8c9fa364350b9392f49d1b7bbec224b95383e8b997a9cc37b886a42a77f8912947eae57e44c4b97e2947d53c6d9f4b04a54e5fc9d224a54a265fe6183aa9c4ca5d730f)
(br 124
(k 7 11 0x89b3c7d897a5bfc5fa6e2fe462fdf7270cf172bf938a32fd1509b4783bcecfb217fb4c44d4e5b9131dab9679270da49cb2a52e57f1b1360d38aa6a479369d2c9721fcd313526cd39da524bd567711e5396e6998cfa34c1dd365fd2e1af7)
(k 6 9 0xf255cd6cf0cf488851d5721fe593ea9c24e3f59e912c88e9fa995cafc29e1e265fe6789117e990ff3dd36790cf849864a52289228591fe3fd3679136999089499ea4a9c7f89948afd170d)))))
(br 66
(br 157
(k 7 12 0x55acd090ab908ab2dcd65f8a7053c85a2b72fc3dacce7270ff908b35f85fc3612970ef5396e3bcb35f8a72dc77966bf3f8d116eef2ccbf4bc6c3fc7b688345367b538ff3bd7e2945c8631fcfa2961af922e86bbd5627a22e9b7db456ef71563dcff4d8cf29c3ea1af77c855c351b77966d3)
(br 171
(k 7 12 0x7fc343192346cf6d11ded308dcbcef3dcb17987f3dc2c6170f3da9c3d94a1edfe1727b0b94cbfd163ccff77afc5c835a5cd74d8bf4c887b5cbf3dacc3fcd74594a116713bc21b0958b4d4e0d6ed1f4869a2a52429eae4688ff48c84cd61ad74bb3c7d9234be36698a57c9de3e50921a9ec6c4dbdda2b7)
(k 7 9 0x16e58a9c5b9f229cab779a29114e3bd7e1625fc34d1848b71debf0ef2ca9e36a51561ec7caad4e0d355c9dde246699ec7c9234c5deab7b87c93d68c9d1b13d689def75ba6c4b9365b852c345397f17459a21ec5fa6566d7)))
(br 157
(br 105
(k 5 8 0x8f55bdcbf122b70fa5c922cf0b955bbc599461ee571ecb14d89b2cd32ff)
(br 123
(k 6 8 0x77c8cbf04ca957e7b1124357e51936ff1de1371b4bb0c9790720f5f0e53e54b2f3f8f91f29b1f2a5479071333130c435f2a52e5deab)
(k 7 11 0x7b2ac9b1ae5d3ec7eac48499e3dafc455217fa0f4b16e26cb77fa8c5b8b73bd565f877aae963bc91c8455ac40e2a51aeb93dafc41d574b4b852afc265665fbfcc3058a429b91adce62dcff51c9c2c56e2259e1224693ab75f8c314a4eadcfe26eb75187b30c9ba425f8a558b3d2f1b)))
(br 97
(k 5 8 0x7db5c55891a5f4b4dbbc4bdae67c6c970ef1224693d361327f2252ef7)
(br 107
(k 5 7 0x129236cf1f72f23628c9b2dc5f947157dc5c2dce633c5b9fe3626dee2fc6f08d8db3d2f23)
(k 7 11 0x2dc46932cf034e2e2468ba2e4e6f5f89725efd0d17e9a71d678730e6d310d69c9d6e9122a45e12899172fc1652339adc162a7398b14592ecf8d8ef1a2b71627c88b2ca9c9187328d6e1ee2ebf93a944a4993bc28a523bd32f7918294b2869f6a71ded38b82ca9c97bbc52e0e9708f8393177b4c8ea8e8b87f27e8f262ef9188ed2e5ef75591b28d6e9b)))))))))))
(br 80
(br 135
(br 154
(br 97
(br 69
(k 7 12 0x226d70f25c9328715733c8f2b8ce0f494bbccf4385eca5216bd2c2f4edbaa8a4e84a8f242d0f292e5fb271721f6523c9292e52a2527d1749d90a5c5e8779f48d5c8ef1ae43a34348cf35cfabdacc543e97a4e8a69f50d19ebd274c61f50d275df39)
(k 6 9 0x5589d3dbdc8f0b633a1c1650eaf086ce55e272949732b0f25cc2d2e9514e0ba8733895a16875792b42d2eb304391e69aca721a444974498f655bdc3be960ee56559292653985a1ccebd))
(br 118
(k 7 11 0x2ac72b3ca70ab81a1c2ceb256459a64fa5e4729675934bfc449320c759264d224d2f1de7922442a650ef51fe8591a7a8fa4841ac8b4bc8ef21de319ac235fe7399e8b24f0b2aeb219e8b2ae52af0ef22dfa12f23a1cab7288b15e55b94b314f43946ef3e8b309719ca343bbcba40c8b2cd1ab9)
(br 139
(k 5 7 0x2fc7d4ac2f532f524ea290d9ca944c5164e4b32fe16d710e2cd2a5191a154e54567ab9)
(br 153
(k 7 10 0x873fc4383fe1a6357887599ac5997a25cc60d6af0bd31a9cb373cac06b31ce50e2648728ebd7f8d72bca509d9ca1c6b939438691f546bd73a2c172a710e5cacdce2fd2b7f9ec7a8b373893a2cb31eabda38d6ab)
(br 167
(k 7 12 0x6b97e22abd3bd4e7b12e538a728dfe2bc5ea9dcf2b0af28dca2bca713940e9a7ea652a0f549d46a75ec2c3f89d7a899578b215e3c9f5ca1f57aab0e735d4629a256be254a3949ec94a4c3e8d2bd21639e0e87538a390e7fa657e1037e88751d1b0b030ca51ae757843a94275def511ab910b43a0e4348da3abc7a94a4c4ef4388d57b9d568b)
(k 7 13 0x779ca0f68728c4ca569a7d10e3d5569d0875c87d25532fd12b438519f6261329ccad0b0d28b7f89342c8b6baf494889112877a8e50932acfa4a54a4a53943a2c94a7222cd2394a31567f3eaf6263f55e034cc516bd6b872887779f4fd5c86792a518fd5f90eb908740dfa21d7af511a7e8a729487868cf5ec4c35a1618cef5583baac23a468b469faaf2065eb5d336b))))))
(br 148
(br 94
(k 6 8 0x7da66a31a66794f1324e0ab3d859fad72423ddde22e4e21c4f0ef7b90b4399c3f5ae8ba5b0c8b9864cc55c5c77a9c1eccec321855ccc338ab3fa9c33b0e9628c8da9c52ccec30c37eaacdecd)
(br 134
(k 6 9 0x3bc4592efd2bc538ef558cf2ac8b528cf1daab57c9c578ab22e4e21da713077dad4e2ce662d6d33be2ecd0b322e4e3342552e669bd4b7e9393344c51e33d2ddec3)
(br 74
(k 7 10 0x40c53d7245d036b93925d870b34c53d7222d86ef1a635cc3858c340c7dc5e4f3d08b9ee4e11b3dc5da630c8b986485171be9f4d06f8b837c5e9f458590b0aea2c5c1c8f2c377b34668c377a0653d2735c7ba9e87256c3a584bcac1e586ef40cdefd)
(k 6 12 0x77b346994b14b3369f4577bb42cca39868b9382169eaf35cc32ccd329e57986efa688b986b308753a2e2bca599c6f61bbd9a28a8b34c6696ba2bbddb21))))
(br 156
(br 94
(k 7 10 0x2ac39cd71fe97a1d6639d57330b32ad9a42dae7fc5c899176b9fe4ae4e0de91b35de35cff53c3fd3d6696616a708db5d2a51c93116ff43869a16ff51a6419a670c6871168f858f708f669114399ddec3)
(k 7 11 0x45ccd1179e93a59c2c9e88766b4c8b89d0579a4fa69d3516216c310ba6c5d6622ecd19a5792361d35df211171278b9fcd32067d9868bc2e7a1a72b246ef08595cf63792788c5d9a0b23347215e3f9f5330b22e918997fb4c5c90e4c9868ba46efa6a5430d278b82cebe579274cd5dff0d))
(br 92
(k 7 12 0xb314566a9ad31da534cd98bbc22e06117669db45534619da42cd349e2f3d5987ecc5de59097a473330d179ea54978efa692322ecd3f6621db2f15e559672307b2acff1714e57a2e48e9f0b9eb942368e8b855a9c55c5d9a48c7fa174f1dec345c7f94f8590b34e475729e5992377b9e9b21)
(br 76
(k 7 11 0x49c958e593c2d171cb23059a265fc8c216eaff868ff1fe6110d7fa8d7b312ca24685a4e7a42d31a6c84919fe554a2bb6423f5212968a9133fd46bd98de49ea2a819de4ad2a1f4919da2bc31b5e173d728bacac7fa8d3d0877f88761c557a15e61c8c7fa1673a074f11561a8669a4ebd0b33e94f4389740d2757bb64359)
(br 68
(k 7 9 0x1de72c443f5ca3357a51c66c8cff8689790f0d2168bb36ca4bccd24c42d1766d1cffb887eb94a5af623311152574d999da81888a2ac3778a7a667d2463fe2acd3b5ca0ef3950e4ac61cbd9b310ff989de4acef61c557b59)
(br 60
(k 6 10 0x1cafd1de72bb4cd1fe76c84918fa49d0b7d98621469b342bc9e2e30c61c2c52c5ee2434e576cf49799a0875f99e5598640cef57c85da30c69a17032547da4649dda3eced85b967b59)
(k 7 9 0xcd40c4c616ef19a21e562173d8194d77964a69163354e5348395eb33bd8621c3ba9f4d05d45b3ddb2115653485cf51648c4699aff2ae663fdf62fc85abc978af85a1c1ac7b93b3ddae51275385d559154ac93c85862ac6ba4e1fc8366a9c9ea5649e4277b0e461474b49c69a4f211f645c55febd))))))))
(br 105
(br 127
(br 144
(k 7 12 0x26ab725c9b0635b86b4b8aacd5662f537330cd43434af443d369226e8725ce78e89aaf60e0e746d3441d6bac89d51a1c4785ad36693e50ebd99a2c2c8579d916234a6a3a4ea1c679393e50ebd4dc5c77937599593c833d1a3a8519dd0f4b08b2ccd2cda494b7cbb4399151cc5192e7da68b324e39a563a1dc8b49c3a90e3ea5c737686790e47cd451d2c6791e49d1543a6d7a99)
(k 7 11 0x23a9909b5eccc5b8772fcb721a9aa5cf610ebd4dc5c28e6a4d8f91470d7687c9438bd151d048a3e9257e730d7d87c97b112ab1708b2f62283cd51d17e3dcbf5b88b18cbd4784dbdd751de319174b43c3667271de45c5fbed667c883a2c5ea65173ecfe03f90e995e9174f0799d88b2c9371722e869f25ebed4619a2fcc6ef08739d465fa2ca9887ac97e66acc39d465b873a8ccd4793552c9b43af66715))
(br 119
(br 102
(k 6 9 0xa712746d4ecf0876792933e36ed07d22ced3dc8c26d1a0a2a669bb59748dbb50e5145fccd4708b5f92f2314990bb4f717)
(k 7 13 0x55d2d17112fb1713b2ae2e2ae470d10e23d5651bb43b4cf8da461da9c933213de2e21cab33c1eca37bc5ced93a6c1762e087aec9e22445238a845e8b2710f1510f3322ea310e4c957219a89085fcd62a9926a48e4245d238aa2d1a17e90c5c53d3b90c8e9a0a788a42ab242e70e7a7a77237eae46784b242ed17e25e43238d855c9c46d0ea70f993bb622f5))
(br 103
(br 94
(k 6 7 0x8aa8c81a4ef514628d324752745a1c45a2e7da447d91751b3428d32455167d8348bb2128c0ff113db362e9b)
(br 74
(k 6 9 0x10b40c51c4ca29ea2534f2663a8706319d4e4e4fa14f2145d038ea448b885a2f3d16f1d8194d4f481a2f1d8d82ea5c8ea2c33a6642b91173d88725a4640c30c6d26cd)
(k 7 10 0x8aa434f3d48b91b485da53c4c3ea4227a7d2228dbb523271f28b876c4c8999b0d8d852e2666bb5179087d22ecd19b570cd8b9da911da2e4cd8bc860677051a6e2e3d4cd23a9181881bd4b910b45c2c90734c8e9ecd28e83a168726e424348bd147ca2e9122ea312366a1a265437685750d074684ddd5072ec864e8b)))
(br 95
(k 7 13 0xf940c9121681ae43d89540d26cd0f61ed6f130f92ce36818fd2370385a1c19a5c9230b3d89ea3aae9f6b9121a5b34914988dcec459db0b4384aa9c818877cbb4fb5bc9c264fb498955bbdc39a4e8196b0595b8bb1b8e893a368723493c351d11b439274756e9522d221335b90e254f645cf445a3442a6a5b95d2ec757222cabad612e368712a2cc8b254b22e44396491429ed9b17)
(br 71
(k 6 8 0x26687031a55f6910b72ad4e0bd4dc8d3226cb77dbdc558ab42d0e22d362065eaad9b070872452a818912657ae7)
(k 7 11 0x49a5c668cd55a9c1f2a73b5ea07b4ac5d72b711d3352146d0e4f521242b944d6e3e4cd0a790c2c90c8c43a2666c5c909218b8f9484955c91b2543ea2abd89ade0e44c25e429511589af5ce157172522669fade3a91a2e9524291a2e45c88aac55ade26f9087336664c8ab19a9b8baf5ee7f))))))
(br 125
(br 123
(br 94
(k 6 10 0x93a9c4bdae224935389b5b93c94894add22115a7adc1224fa7a6e3a6698629c8ea5291a5e9b6b9bc16f4956529488b70a38ba7a48d174be929b8e87ed24ab6684dc444cd367ec75ae8f)
(k 7 10 0xd74551d12645d7e12f3fa6d561fb2f61c3494a2214e61b345b9275287b29d9a61cf62e2945fb3497b0e1a45c5f8fe29e5f272925fbf461922a48a2a929130e524ad72b78ea545b9272acb7868bf0919399a11abf6bc5646272a52e45ba6c5f88d26c58e727f55b362ee5))
(br 129
(k 7 12 0x23cb309ea464e14a9547828c3b9767a5a5391234986c9c5a61a4a8ba518a4ad2a8a447ead29b27c765eb722e2dcde455171176696e51c751ed71ce8b9ae0a7cbe3ae77e80de919ec5d0d093489497ec764e27a86a3b272949cae449d26d75bafc4542792f1d488cd35d1a1474bd231d048cf6528eb5d6ecf)
(br 141
(br 103
(k 5 7 0x9b3e45ba546b91a434bd21a4351d5eb35368b11d5f9364bc3ba6e1a7c9ae7f)
(k 7 11 0x4a99a51c9c2952a7f12945d2a45d460fd94a3b5f0a2ae51d4a8106914ad3e7b173f89b1672722e729f2434e53e4b3939fe5eb714628c7f11d4f4feb74a866a6c3f65ea72dd7a2dc669471716f2f72b5c53a9e1fd6e2348eade2e4a4729672f13a59c8c14a7f28cdf1722e9491d5c87f52966b79381fc8d37a2c2de468bb95aebf))
(br 114
(k 6 9 0x25e5b89e9f455b3673270bf938998bf93d240cdaf9fe4f397fc346b84fd9ad724ebf918bf24e29e66cd0b799a8dff1504da16a39f866cc44ccf417e737cd144f4bf156cd3fce64f17)
(br 126
(k 6 8 0x24eb72228eafc979ce5facc939ce4448ea54cd6baf40bd2ce174912a59ca64e3345261694c9d7f0d)
(k 7 11 0x2f45988f5ec74a2a7a12b0b2cc2561659d16725a4528de2e863448d3498ec5c7f9575f831afc3f8bf30cb331bfc518fe22c6330cb37f97e69a490b0de52c5cafa76ff9cc347c822e2e7fb3491afe7e39c2cd9aff2fe660d72ddf23fd66790bd6b853967497fb348b9665653d247497cafe4e2dc5eb9c4da4e5bc5c4c5495988b2ce1a292acc9df249cb75ebfd4715))))))
(br 115
(br 129
(br 142
(k 7 13 0x11618d2aaf15626a6345afc3dadc6795e18cbd2accf2e66a4be4e51c57dad438596f2119e2fcab938cf2bcbf858ed5ba441bc59bb56e3b5172a22f6d34f2745525225692a7895a1d7616a31164bdda2cc97adcde2dc52aad1e21c8b0de4ca555e0b952656ed26421d292ea2d7efd)
(k 7 12 0x1f4ed90a2aaf1353b62217f358b8fd19f3d07d9ad3e42b91461f49d99933091296928b7e852d25da574ed08ba4a6a132591be7afd8593d17251cd62e3f434bb43b6d27d1da9127a265fab990c9c2be66524bd48890bb64e116af15f21057a2d1aa39a890bb56f1322e265173d8fd4a44cc85178592949c2fe669086951cd44f6430b24e26b0b9090b94bf516d7))
(br 123
(k 5 8 0xb714e4c9ec5756e15e53bf45ca52b78ecac2fcf7170f62267b5b8870fe7d24556bd)
(br 126
(k 7 12 0xba438ab3ec74f5216d71274c8fa49d1aaf0bf9393329d2e21691d7527578792165792251cb78eca499ae448e4e39a66429509912e51ae4d79f8939ea6ba2e5e3d4d75f9113b4278ed399728d25685890c2dda486469957acc558d7458ab2de4e24f0b51af4a5a4215d459db27889271164cabe2aef)
(k 7 13 0x2343e83f8c6a72bcab34a733515dacc9c26b336b8a3222bf93c5c9387b11a8b6b84b9355188723517337f87d2355eb31565b9511ae44cff35e67354589996655897aad17599382727d9ac4c1f6b32714e3e8d645bfd46bd14f2653308b8894b499387b13343887538915fa2dfe1464d6b28b264908f24c9f55eef))))
(br 145
(br 123
(br 97
(k 5 6 0x4d9f4579f28ba544d8713f54ebd0bd4866a525218a890ae49aa62994a5faef)
(br 139
(k 7 12 0x8318c379fe5b1ea3bcfa528ef669ec234729decd3dafca49064ecf53fcb609d9e94b2744cff3d4899eabd3d8e53bc99a92bd4dadc898ae8e24ecf64e234cd7289144cf50fecd5e890a733b11f273d5deab)
(k 7 11 0x3f9deab1de7eafc359354f5f2234fd729deaf0729fc5c87f4dbbd56156b95f8908fe7d0aa485573e98ce50d6953bd5f5d16e0af31cf5f22fcaf0639dadc4d863938fd2fd5e2226366aadca13518676b77786f09b6691eab0ef4d9feb75eccc498a5474cd3d8578ff5d0b63d9573d0d73d9569d7c82427e9ce76b71fa7a99a7b1fa93aadde1fc7b3fc7d35c3d8ef2acfecd05b96c7baea36779cd7aa7)))
(br 141
(br 87
(k 6 10 0x2fc951874907d5b9321dd862ba53a64c359866b3c67b0d172124e07967c449998669a48cf0fe7ec9d330d066cdcae29c4ac9de64856eef22a4684c98727869daf9)
(br 95
(k 7 11 0xe52543bd4e091429ee2f3b1322ce2f27166d705b9df3b1232735cf6498d759a5c2dcd7598953e4ef5388d1667b0ee599492cade2e7322e132f523a7e91ab90f64999ecda78cf1fa99091679335d19a4cc5e4e8b)
(br 103
(k 6 9 0x12a9303ba65de7297a9b1de1e5210f2cd7292a9714a5c921668ae9ca53a464e434e516986cbc93a3a790bd8ec840babd4886f90b35361dd174343bc85868b)
(k 7 12 0xc31727a92eef0ba3d497b0d274a917668909749514a378612422cae5273db35dea71662554e2cce54b8790998b966953fb5c908b327f2137893af42f54e6193e5e4cc535727ac85de1ca908c34a9bc7a9722e642ef4b8953e40d6637297a294b94a96627e956bccc4aa9c35ca52e4f5127489ea529733d4a8d790c5cfeb7))))
(br 147
(br 126
(k 6 8 0x3bc90abc9514a57afc728c390ae4778ab8697a1866990da45e88f90885a55215b97e4344a96645c855e5942acc3ae9e5df29)
(br 102
(k 7 12 0x8b99ee50c345d333da54b30b3998ab0fa46b0e42af136558ab53867956e5768e53bcbd2cc5e966ab9985254e599ec9b17aab8b9fc5290daa8ab2f51e94855a3ca72fc6e2f4ab29c55a2ebf033b0d5d5e949728578bb3d225745589ccdd0b67b945599e94c345399ebd19eef15659939998591a693173f8a711eab30cb92bab2ca45394b5f8ab4784f57a8f17d11b7ba4b3caf619a6428b)
(k 7 12 0x1590e645d241e4bf44eba2fe2e7f2b27c917226c30d65fa2e92910792fe9216e579e46b22cef0ef2dcd6bd2ceb3332a2aeaca0fb5d7ca921f4c30faef186b30d72dca739af46791e61a2eb32108b5785fa2c859163ea2e19f3d2fddb7b3f89b2ac5f93d678bf33eba8b45ced4885b9f42bd330d2f44cc5c57bb6422acd7156358599e4e6b711e9d95622d2aaf0f645d1655afe66e5)))
(br 153
(k 7 12 0x5e9567f0d2b90af618539fc973dbbc2ddfe6b8cd5e8a689ad6e7225eb233692ff5981acbf9abfd1630c9cab22fe92ff2b217a79d6692cd77c5415e8b2cc66af60e2627aa649aa42b912a4ecf21676d66ca5defd08bbfd7e2acbf1721adfeb716e4db5cfe20e5bbfcbf16e7fa5455b355ee5)
(br 87
(k 7 10 0x19b57132156bf335db3f1f222cbf3367e778afbe446a2cef488e526af92cc7fa2eaf1511a3e90d4c9da132b30c37fa2c6191b3550c7f8b7a7bbe2a22c459da8d2167791ac366c842665e83845afc6688b8abbe7efd)
(k 7 11 0xf97f9df1510714e45bfd263fcd74c98721166265defd0bf7c9de599171de59b364216e5fae43b642ff35c8bb35ca1ea9dbbdfa14eff2fc859fe45d36cf3bc1e49b3359e2bb135f84dc85fe29ecd0cd53bfddf150f5475135fbf5173f))))))
(br 155
(br 123
(br 97
(k 5 7 0xff24eaf1fe972368a9fe0b73557be454d35979fe25e6f136ff33af426abd8885ecbe2aef)
(k 7 10 0x1ca23a671fd7a9b0c61ae76af12290888b94f93f8309393e62a669fd7aab11d7f8af0fd88b942d71d444febd55ccc2f5361fa933fd7e1acff5789391a2be6af907d8a95ee51475aeba4be2a18dfaef55a6423aff3d855cd44ee4f3d07f9ecab938879aa75f24bc669faab3fdca1572f1467a99a6b9bc3d87d21c88b35567f3fd7aa7))
(br 129
(br 87
(k 6 10 0x252ab2dc1bd4611a6f48c2c44557330c61fa6b9d91112f7e98c8712f7e9466f8592f27a66c45574f09dc4d1b29311227354a5fa286ab2de4223697cf52948522ed)
(k 7 10 0x8989ac4c4991b485372f76890bb490a2ef537adc137171670b2dcded70b91dacd43890bb485a9e485da87558949ea90bb56eef10e5588735e1623497a16fd4c849d57119983f57266c451319b217688b4d41bd230b1222d9464bade2ebf))
(br 141
(br 87
(k 6 10 0xcf30c4f4fd88a3a61adc618fd97861c756e76c84858334df4948586b30917696e5355d334ed85bbc5b84894644e2ab7a68a7d145bc551a44c87122792277156477c85daf9)
(br 63
(k 7 11 0x5cbbc3b4a52227694a878ba9c3962239616799112962ed70f949a763bcf9858b33bde61663db5d112962ebf1f27793d1f34d1226baf51d2162f63b5d458f9394ef2f5322e49b08d5fb5c5ec44a58b8ef3e4e576b3c3942429798e9ef93e86bacc7eb946b90ebd29a44cf54e97af95384bd72e53e5da0b942cec3da1c2429ea3a7b3789542b5e2eb7)
(br 75
(k 7 11 0x45c3e5862ce168b87ca2e952cc485dae55b9ae6f1fa2ccf9859175bafc669369091d4848ec5d2a1f4ed7c89e9f4cd16e4dbb5cacf2227994f858999d8b72fc5bc84a514acd8b87c84539662873349dc85daef)
(br 81
(k 7 11 0x97b5c6b92f3cdfa939173e616bf06ba2c6fa49323e64e49ccd21e162f4438cd474de8b4db3c53c67a6d273785d4450eef1334d88991742e7f39455275385997a8bc753330827a447a8bd8ea1c4749e9b49cdeb7)
(k 7 13 0xb330cded722e14ad7292fd97a9c76a2245cef3e466b941bdcad7a285e9f2c317a524894e59a9b2d95d4e44557a76a9b4b2932f0e585a4f3d17b1d2b29ca2242d1783a3a11a779a511a4b35222f497b34ed47642cf21608d6bc5cf611ab924ecd11a234ded7678994982ea228d3f42ea22ef0f27ec2d0ebf)))))
(br 114
(br 139
(k 5 6 0x26c5b9fe2f66aa31465f87f668cd4487f4467333)
(k 7 13 0x14967bb64f1119a93a66133a6a3419e6b4581f6736b07d4cd3c9cccd46bd14e1bd160ef45d2477ce666cd8abfc2f42ad3b43bb455b364e3fd3d4bc33e2214b45d25fecd8a8af49d2f08b5e8b5a2d9aff90c1c2bd0e1fc9f9da7ea4eaf24e3b66a7eafd5626c2bddb357f876cd43ea8c768a2bb6232767c4c2443354e768564fb3545d147695d3b4529aca79da799ad5c76bf42bddb114e64f0b))
(br 126
(k 6 10 0x157073cc5b8b7839e649c89afc5ba16af95a5416f1d4ed2f2be0e474b72fcd71daaf0de3f97e57c9e16b319a14e37c9d6e44c44de685a2daebd22a49e22ef)
(br 138
(br 124
(k 5 7 0x49c5195f3515e51adc35e67171334e9495e933a6bfca795e619354464e2669d2f499d35feef)
(k 7 10 0x12f26aff14a6b9367f8bf9a94326e6717087334fe30d5e2bf338b854642b92433923a66d25feb314e19b17136ff998d733c90a264cc99438cf35986ff4584da26b713689b3c22c9ba48b70fa9b9cbfd46bd1162bd8697837b362e146579866b266519ec2bcc3a593317a9951a6c4e949a6949272536925966a2dfeef))
(k 6 9 0x11d4453915d85a22475feb33bc2ad4e35c85a22cf3fd16444ef3fd46bd17227f1719e1bd5f07a18cf30d293b422d9ef33fe4e45ddf21)))))))
(br 165
(br 118
(k 5 7 0xef1fe4d626e53f44a47a99b217787724c3f4d677a1e5f031de3bdfa4455710e55cccfd485cb27)
(br 153
(k 6 9 0x6b97c0c97bbc318872344698dca06b31c55de49cd72d68715f2664e6345bfc3f61a9092110e31c55def32062228b939eeab)
(br 76
(k 6 11 0x42c53e4281c7444e061f3458da2a12f42d2745ae4b5a9eaf3fe428d09ad3d5e7f87f52c34558459271b10f039788ecac7792a59c6c4ac4de61ae8b2ce16fd)
(k 7 14 0x9735cff2523fd2e6ba4c235aecf25e334b9244ceab08ec6d9e3f43287cca5231b859fe40d1b455215b49d242cd0ff0d47449cd7a4bf65e871de49d5640c4a50e6ba3b1b678222ab33e4e9111b93abc3f47cc6e4e8710ed785d743f65e19469859fe49c94bf4669fb214a9394a48d855c9eba772167fa2e1a19b2725efd7283f5e6a51e68d91b45a1c93aaddea7))))
(br 141
(k 7 11 0xf32d68894b170f345d4b0d22e9d1662cd3210a49cd737cbd161cca32cc2e49957c4cc9cde8b8ba34264931326f978772cde6fd07f2c927132429fe5e294cd6787b21c43c443da947aa4e4e53324f49669be2e5ac66d643fa95e6ef13b778d7598a514a5cb941ce5e939dc3d82ccbd3b39bbd4e4cd1d051174e623a45184f685146598f535d272bb1d3d9be2eb7)
(br 129
(k 6 9 0x2ae9386b468877784b9deed5bcec3b49919a489be4e1fb2f1db273592777aac21d2710e93bbe5e8b16e2dd562dd2f17)
(k 7 11 0x1338bbbc99899cd62611a5ba6b3f1723bd9a19a7f55c3fcee73338bb9425e8b89bf44a51d9d831b94ef998b708d3d4e6234ef489395288d0deef669ecae8ef9c99aab8bbdc395da4462e33cff06f66c5d161163b5cb130ed54e22ef06f488e53f897b3516335471755876c444c9da2ce670d12e11e97aac7b3f94639c5e7727))))))))))
(br 70
(br 115
(br 89
(br 132
(br 95
(k 5 7 0x255ae8b12abb07b1adaea31fa5acda49d17519353f52a73206176fd9193b2ee4e254479c616af)
(k 7 11 0x10f15e7fa1f59081a1f4b92a2e2ae87a7f5927f4b918ff0e6af2465b2462be966dae92748dfa9522e12e4e35c731273e9be7e879277f92549d1557a8c12a738192e25cd30e70349efe25c93a8c85a469390b49ce64f9f9278782d92349d161348525e175728e93a060ea8b2ee4651d3f0ed26d5e164f578939d56b15e428e64ba4f3b0579cc9726c2c3792e43aedff21))
(br 92
(k 7 9 0x1170d19e92f929173b44b95f339ac0c2be464bcaf88bf49791712e5dbb66a12335a5da221c9712e6f4ac3c48d2e1ce4a21c730ff99a5c4b926af3e8af25685976973790f1fe976884b976399bc4b95f233fd3321)
(br 107
(k 6 9 0x11117f170de55cbf52e521ac3ed76b32524e88bf407d9acccd228d1245c8ba4c544a97a2266a255359289528e2e2969728da30f)
(k 7 11 0x15d42c4b8f22169d9cd3321121348494d23ec852e1f5492254621ca30fb214cc545190e9097a688f22675944895d653145453647214cc3c999da3b46f8795d26a76cee0627691ccced1c890d65333b4d21f42767fc84a4c54e64ee473320690a524d414e7721acc94f23b493927859bc4712a730fa2b2fd4ac8d32af))))
(br 104
(k 7 11 0x10f4242e5ee123a6bde12b707d8991124a88a529ac3dae12185cfc93a2ed707b8b8aecd61693b3e12a307d898438d7250b73d27b215c89ea6b13035d3e4a9ea6a25e8ab987935564a5a1e8190392a2e93a8c514fb1324ea190f49d033591e3ec8612ab)
(br 94
(k 5 6 0x112d7112b708989aac2648f899fea311e23c3ea56520bb3ea5532af)
(br 74
(k 7 11 0x117848678ff34cf24cc4c3feba4cc24fa1324a4993ec0c5366a8bc25aea30d73dd459e9117e8bf2dc67a5c3f4fa7da2ebb5c91784a946b9032ba77d5ca295d89cacfa1bc514c28f35ca28a3484f7ae935277214adfa7d3c8576566f1de0932140e165d92143c5dbf6567d5c90f3bc42cdf032065dc85321f54b04fa791ea1c2c8b0fabb25290885a8d21aec0e12af)
(k 7 12 0x226529ae84d242e61f350ab89a12424995cc842ae265291323d5e2bc94a6aa36b82951eab06b8e51e4d50b5f85fca52544a8c6b91eaf848bb135769f6ab106af5c9b41f5462bc213353ea8e0635d091134c522484fb19612ab1030de7fc852240daea32124244c9966281abd7e8b08b559fe1e54a11598afd5e2ac3f50f55cd426487a06ed559b42647d55c8572ef)))))
(br 135
(br 87
(br 92
(k 6 8 0x859566d3bc8190b48d039a885d3d2390a2c67a164983e9af0ba78ff7b8ef91a544992109737a5646b3)
(br 132
(k 6 7 0x1233fd0b0cf28ea1aacef0d17648d0b6692551535958ff86a54618bb4adfe09790d961624ccd25646b3)
(br 76
(k 6 9 0x1233b5353b8f721cc68f26242e064c5de28eab3fe1abf06f3b616619fe2fe46b30f7a29272eeb295)
(k 7 12 0x76a6aef17e8b08b6b8613b4c31dd1e4ad0b2ac7722cfae511ebd1fe85a663fdda1c4876187124abf91acc3b6421db2f48cff868c342d1148d2a2cc3fcc359c8477a569aa4267a56b27912a5e84368ebf255163949199e85b5c25ddf450ab7297a598b38590b77b364a48c7297a4d52351e1aab9990d07755a3cb37692b19aef19abd25647a1a9510b9399a2af213950d2af2b4bacd8729))))
(br 94
(k 6 10 0xc31fe61acc679fea308f1de46ab19a6b866a3d56335472911e4c5594381775992a621be52cd5987d1152ed0ec355a244386d4783fd7687599133fd4699)
(br 129
(k 7 10 0x2fc4d556678f219e9523c999f6bf94a9426a895597e13551956ed146d167c4c2adca598ab2ccf215951c95120da4aa8cab11e5f8892550eb394b347d94b4594b4d54612e68ace162cc9aa8e2ed719e22ed71269759955494a7c849e99e53d2ed10d61f4ee0fa872fd1659cd556b9)
(br 136
(k 7 13 0x43b446891e5d97e09761976953c84aa5cbf22ebb5ca94778ff35dca35da219b292262ea317e116b91455c9b5de1ac1f59a618f28f225ca10e1e52ec32964bae5a2ab0cdaf9da9998621d4630d5635da233468a2f450c37284bb0cd768d64f225c99a2e9524e6692ec326ad79495f45c4b9768710e4bb0c9ab5d1210e4d5ae9506f30d2a4f48768a5d72b3)
(k 6 8 0x1a25d8fb5fa943fc689da874b8d721a874cacc2fca32ae1a30ccf1aea34a8cf1e46789561ca43352a44a8c9399aab7290718683a5c9494b6190784b5d6693)))))
(br 125
(br 123
(k 7 11 0x61bf5090fd4da12ab14a559494a423d570936c0c4be1a8b82de1329818c3334a52e6229502fe76a4c56468b93b40ca31864daac40d2ab794b94519175d8b91722234594a12a56184dd250d48ca4a8b1724eaea8b291fa14a5c96e8b11247095bb445199a2068ba6d6e48daebd)
(br 95
(k 7 13 0x8699ab3424e510d938d32662a0dab31670d8484b8fe5da94ab048c55f29d0abc9dfe66ace92771662cd098692972a147e848d2baba7f0d84828e76ff4fe2a8d8729f2732ac7cc2c8a8da9d03fd259ab393a4c3f61a4a8ff46df23fd67111296b884cee4e3349ea1b279793b24a0e2919ec9e2f03)
(br 107
(k 7 12 0x91a5e3362e6f3fcb91860fd4559e9b4584abf4d13e449d1b48e9294b952e39472b0cff115a4c5d7633e06a51277c97a2069b688689ca5eaee5e212bb40d2ab71a272909455263e47eb4413c7f8dc5e224ec47ca4b70be47c5e06a3)
(k 7 13 0x19ab322ebb109454ae2f64e8ba8c222b351845511a4acc2ce2ae566a5c515034a89b518f92f43f842c9e9b7eb444dacca290b7e8fe9508589b94af69ea393909111599155ea8dfe0bd5dbf4435fb270bd30d762ccbd93c6c0d12567a43692fd93c0e5eb708b3e4bd8aa1221a24d2a68a94b78d866aac8a9fa84a9606cf))))
(br 105
(br 89
(br 127
(k 7 9 0x264a313ba293551c5d3321a3b8bf33426a8e2215944b357b250899997e2f59a51c542aa6d2545197f354367617e66c5c99aae51c9c5f99b23a4c2422d2e4d93223c872dc14d769712e4d932779d81ce4b590e6f92657b21)
(k 6 9 0x12a90c5d0912342cb7378cd424fe246cd4251f0712342e4e224952924a9ce2e24f0b1094b9034492b1766afc4b91b45c892768bc9d0e21c4bc8c9ea43175c85ec8c429295ec5d9aef))
(k 7 11 0x91bdcbf45c4497e2f51eff089a257ab70ff778bf4592a21689a2ecf22eef13689bdc21d360fa6947bfd7aa30bd5b99e8487b8793b97a7d06d81c24889da5eb351e17a8f0f940cbd47bdc3bb3c48527768faef4daac10eef19e265de6b4d8f940cb73dc26a7d81b3c889218bbbd56b9))
(br 145
(br 87
(br 74
(k 7 13 0x7bb0c619ae6686b96c531ee4f15cfa4924244477a432929455eba77a43598d85769e93ca449e52a508b30c9e18735abd65fa524496b22364f94bbd2b669e492a3672be435eba90933485ca42c83acdfa1ee5b137270412d8ff249cc61aecfa990ef4adee3bd5d8d8cd90853e567d24eb37eae449656868a5a4f7b0da338e230d5e6a3dc7320f4b1fa26d0b22ebb27336420ff86a669309)
(br 89
(k 7 11 0x7fbb426ab293a52c32ae83879a6e4f092b2ab86ba5f0db695726aa48f9acccc545494dc4c987577fc862a41c5cc9c6193b30e6b597e9e476a66849254cc485270938afc3beba909091aebd252e517225cab95c920b69734c84fa18749242a4c24e2cd)
(br 94
(k 5 7 0x4c47d0d2c31166188f1dd33131761f49947899b5c7c9f4134c637a6536f70249f652cd)
(br 69
(k 6 9 0xe543486867c24ca565314249a3ccfb210fa0b70d2688acd44a4f33ec8572792123c9215cb343284cc866212e849361abf)
(br 114
(k 6 9 0x4d98ca489b4c9867725226dda6188f30c949f27d9093c3b9333e43b8c699478630c624449279f43b8c6994dbdc1f5492ad1e23c9b09e7d94b343b46f5d8613b556bf)
(k 7 10 0x79089d5e2a7e82089a9b9097e99136679ae49c7f99e4f9097f0917e7b89b2428f2fcd746c1c49b6b91e4f4a8c54559512d9375d3ebdcc64951b1fe6b8912267f96d33151fe939db213bbe47e84f908ab7b99a0fa631da775c84b0eeab5f8cd1ee9904f909ee669f536ef))))))
(br 89
(k 7 11 0x1094bd36b735cbf1322f52a0bd7eadcd74dc9c0d2ff3357e8b1072fe1241d9a3bd867f855ccc5c99b1712a5fc2477888a556ec39388924e84a36956b9fc2545eb35fe3fc4ab357e2666f1fdaebb2122667ecf521938fd24e7f23e0e22e39a4ecd5f9311db3b2e442b35de395154fc4ca1299afdae2fc5262acd0a6ccc79cfe92345092645dd844cbce761ac99a6c79a2d0b0d2bbabc85fe97)
(br 85
(k 7 10 0x243071724dbbc5f93b3352f3f24230ccd4251e5b9175faec334bd4796e5fccc729212f51e394bd3456e1117e89b2e642972427f77885a42e53448b6783baec445728b5fc9c4783b9f64e89847b349b30c1fcee7d7285cced270b64ca6c52ceec3778669f43fb0d7af7)
(br 91
(k 7 13 0x23c7d0fa61a2e1f4c390a6c2765b7b87ec4c5dc84f712608f9d95752612f72d93b445fa10949eab499093d36d113a242d14d8a52421df2168a6e361f272a947ea264fe4297a6d76770fd4b97619c88aec974da5446dae1f4d12431b22a908de68aec1de6b09e8f688913ebdd36bd)
(br 82
(k 7 11 0x12707f1de4eef0cd7fa5c12a971ddca689def707bbfcb92552ebb04f68986254e53f8f909561b948d9337bb452e25437be43e9333787761b9576d72163f86896c938d857236849dd16434e53449519a3ca13494bb3c23e4e1f28f212937b8ef3948d9dc953f8a4bbcf9394954b838b94951dd76bf)
(k 6 8 0xff7ca6c4db443dd096888abfc66bdd7a8f1151dc8aa3c7b9bd7ad70d77cafc485fe7783ba4ed10ae8b25d9eb9))))))
(br 95
(br 155
(k 7 12 0x4bcff2231708b116ab3b845ae50a3b452956fd224b9888ab42d5eef15e44b9422a8da14771db1177852c6c529727fbddf219aab295ca4ec76c9c85c2451a5e55d56066b0a38ba162bcf7217037c84192651c0d2a1771728caf72849a8c40e16af45b5c5d89728c34aedfe24e7fa2ca4a5cbb1269524a848ee819268966909133652664562e5d13240e2e84a25ae3fc38c2c4be367f9033f51b85d955eb3)
(br 170
(br 141
(k 6 10 0x2cc52bbc59a4c819decf16637add1119e9dbe42bcde0caaf33c934581855e6f4ccbc4261a7c9de42566f316e0c2875296717)
(k 7 13 0xf72222770d84a42ff0af559253b6767b9fe0ab22dde872ce2213b86886ced66ff84c9c264579214a5354ecef09869f224e43bb5ca57c44557471cb2f3fd171327e99855cd51193859bbd2726b2509d21cb393c26762ec22e4eab24e66972ef1726b97c0c72a122ec42677273dcee424652e50a3de22146bb122ab0a528d76458fc45a5e0717))
(br 89
(k 5 8 0x42c46e8a98cbc8d95d85c9c7690b779332232593b350923646de62652542616d7)
(br 107
(k 4 5 0x773e47fa4ae519e496170319e979fe2be168b)
(k 7 11 0x1732f1ca90bfc5cbbc72bdc425ee334b97792b7f93b3fd0b1171193d9c2be162bdfe08b5ca14774448a8f38da16af77821d5657994578a32acca69225cb310f24ca123fc899fef77c8ff72855bde068f12215d1124dfe22c3b64e84916875586d454a690f331caed1e649dff095288f1dc769163dc55b96521dc859fe8b4c8f33fe12650933ccff84a555f0d)))))
(k 7 11 0x8b344b31a34f1a2599fc51a26226bd998d15d8bd0fad12ce4e4251311368cbe06b72428a9150fd43947119392722a34642b981bbc9f8d12149393b3c768bd3e8f90fa4d521a1c0c8aa42ef5cabc848ef112bd6184565e30e22ef9887f09b4c87f61bbcd640c7cc44af05b7795e3f9dc3faf4faf7)))))))
(br 60
(br 115
(br 89
(k 7 13 0x9cc3e8a6d34443d265195e7fcd45c9217a8d72e6064d4ef2dc4cc54519217a91510e4cc85fed33ed746b8af35d3215ed1428ef2dcd34a8ba2dc90c9cd7093264aa26af577c3d150a325572d33ecf47da66a48d14c8990d145d6b50e421ed470b1264a9c44a972b78189728c39a544fcde5249bc85fe9969c74448fa4a8499f49523b6b2b257c8d322928925491a666625df6fd)
(br 104
(k 7 10 0x7689aa4e7d89885c0e3a5b88a9fcb76ba8c10f45513133e88a9f44953993bb4acc752225cef27a8eadc244973fc3d72ab14335d2a27685c0cda12b038e8b91de216068f768631468714b50e064399e930914564e48515a795944672ab06b2ae4e4753d8593d77a64faaf)
(br 74
(k 7 11 0x3dd0335cb90fe81abc7b8d35196e7d1ae5c87f2dcef578959deaf1eeb734cfb3d0a32bcd32567daddee2bc90a166315e7134cb781c74485112dc81c74f52e44851d81b5d460a325e9e7db3c7dafc999037dadd4a2070b06f3592949cad3306b8fb5d498f352a2c79a655efd)
(br 119
(k 7 10 0x112a308322e7aa50da22c997e852afc2ad224bae5da6b1561b54645c51bb573431560b236a1d460d3a2a7a9aa42ab099a1cb221cdaa35c9f422cf53fd4624e1db394d61ef5558751da992ac2acfa7e887a4eab769644c9b55e8f)
(k 7 12 0x35c6bc3cd3091abcd628c49d223f4d37aaac1d5fa4c90b3f556af478fd28daf211213ea3a15651bb434d565196e7d8987d16ea35c8b7127475da7dbf54a1f6b73f5ae1f4768ab7e95e8f26a69c4c23cfa4887d5195e52c7428ca57eb5d16126d708f3e847c752234d72ab1723ea6e23d0e10e3ec74b985843c74b92422663ad77ea8c23c7d4c8fd474479297e88f85d752215d76a4572af24a9aa94db03)))))
(br 105
(br 89
(k 7 12 0x40e4a8bc74a4b34de10f1d3351f070997a99abf1568b89ec5d7245d9a2ac4cc8deaef12128c955cadc4490b22b3b43845cfa8ea1a8aa42874d91d133589470d21acd10b154852e2dd2a0779d9ea7d1217ac7532ff)
(br 85
(k 7 11 0x10d21b133d41ddee41d1767a6c678972dc51d0745d2753d16cf81ae4839ee41c3ebde063b43dd033ea64ee24ecf19b0745a3c0fa245da590fa76a1a6d4d911277175c89389aa3ddb0f1ee1693ed74ed93c45eaef)
(k 7 10 0xef22c43c5c67becb719a3fd2610d4b90d49bfc2c8da1b61a915f8f73fc22e7786b3c44459aa87740c49d0f113e91721ccf121a4bfccd86bbd36b10ff2e62e7a8ef17e21cf577c9cda21cb7132ff09b3796e26d0f173b90b45cef11e4ca2e43bfc2247d24e4e216476a69ac9deacf458475fe67bd44edfe6791d5ca4d2aa3)))
(br 125
(br 91
(br 129
(k 6 9 0x3f467a942fe524f65e1233d15f48bb62e27a9c891a4cbc1dd2259ca61b271a24a89da462e23c48afe4e7b933147512aaa4bf426d6651d2b6997c7427a8f4d946d7)
(k 7 12 0x1270eef9344b30ff3ba8c95a2e8a97621666244bb0ee499fe4ee5051a4c8ea52436927793bf445ccf4b821b2f4d92f519de9226cd73e44db4422ed79ea1a4352b8e89ba5dfa9513661ace224bccf49c6c8b8b4c761a23691a5e9322a20e2f3b728444c68ba6da2f7))
(br 107
(k 7 12 0x11b4d81be2e9b818931174790b45cde7fa6dcab121e5d91624c972ec7ea2c7e9264451619f1b45497bf4ee9b8687f22df2086c8cef490fe48d2f3b0f79187f22e4e43e52937284dc5c7eb3e06a51273f5e622f1140cf61e6456767f0a5c365e79bf526a3)
(br 103
(k 5 8 0x7f26c68bf40ee49a554a21aa507786ac5371b19a619ff0f14a295290ab97c75fb03)
(k 7 13 0x88aac668ed93c5c4a9cb0b09534622c310f276ae89924e1a8e99b275984aa9488aec86a3a4ec8f55cf366acd2eff052c9c9b8b8cd25e9b04bd174451d36a3d370308f2e4fe7e92748c3f91f174db955626c2ac94a76a53fb94d161bdc66a1640c72a06b904aa4d4a55b35fa2cc5894a559dc5994a55a14528631227155c0c5290d3e61612acd59a4e4ebf))))
(br 135
(br 87
(br 134
(k 6 8 0x157472266b8ab2b73993cbc5593323286244a5266a251e724e66aff25e678a7c9d579181c64e8b2ae8f29)
(br 104
(k 7 10 0x1112227fa471515628ccf10b9cc9cbb4ccd4255865589585895918559bc49cd737c2c55c44558634cc8cfb3d22a2b32785927456462562249e6afd12e4390a11e694e455939438eb594887fa4f3906b979fe858ec9ca7a9a98c45a3c3fc8e91855c9cff9c9dd32ed)
(k 7 11 0x6bc2c42d1eed21648ccf42cc30c68592761b349189761bf656952524f4cd979da27b2f445297e8319f4a7bf467956ed9a82567a9aa434f0da66c944e4daed85c0c6690e1230d6633ecd43ec2cfd4c93912a9087d9aa6586b3053d0e7d3343188f43bb6163f491a6a7d03d696a1cd67226af591bb5560da0db354ca3c7e92966a5586ef)))
(br 89
(k 7 10 0x1a31155926972be558fd4c90e5a62ef512a1cb5f49888a5e661ea88a5e2ecd12e4a91742d234c9230da4cc2d26d71321329386818e668ba5d9aff0894b87b18d2a1ae952729926a977a9352547ea6526c3)
(br 85
(k 7 11 0x76b94cd03e8b21da7f36ae447b0dde1db590ed44b0c47b35ca24e1fa3f9f52eb968c444491e5f86b529353f6265c8bf23d9b0326a49d4348d353b6424847689cbb4da7ecd606023d4793d1539769b4919db211fa0ee4392f3976cd5def5)
(k 7 10 0x12ebb0f54590d3f5323fc9a89977bd5dabf0ed49881a1ad722e25dfe955d8116d749b94ef19a25dfa3f5ea27ad74ad26956189945c7793d72bb440e4e9a87a9eddf5510b819cad70993b5264be070d5fa946785dc5cee33da23446b9db171ca3fe1a76a4c8bbd4fe3d5de1ae394d143cbc81a52395da68b3dfa444164951b64f030da4abd616a3))))
(br 95
(br 170
(br 126
(k 6 8 0x1233cc81aac33e4e46d038e8cf15e872ae5e2ac49956af91a2c81bb42cdae194ef2cdea15691c9d5e1220cb2146deb2f4760699)
(k 7 12 0xa5242abc0c5794af70ab24e4245cff2ac7b55eba3dc49957033591722f3322f574852f2722e45dca3cc72aad177b8e52470d0df170b32e92f133233cc52c5cdb518d9fc2e44d8b8b315d558519be37038e927266ff15611676f71570314a12295294df1b86852c0ddab70af8da063d4b915e4d9e8991caa515615e872ad2233cab21d4b2712e4cd46ff86852c0dda07b99a2e4dc878da959aef))
(br 145
(k 7 11 0x1a52e3dd263f4ef7a8e51270d489aeb1093a4cf548972434e566aac39976237493e4e5358e56b84a9fc8d9fa9722a8d9fb7942e1aa523a369da49dfa1268f132d74a86d3b5f21fd272370b1164cbf61a22c559ac3cd4a4c9570d77abc1ccfd7a895265ae0ef8d8acc9dfa995783f5ea4292549a559ab3)
(br 155
(k 7 10 0x10b3fc79ccc558b95194b1715e52bb43f5323ce6676824e9e42d5efd1ca81bb4728a577b36f26b22e33e4e15d48c0e16394955b88b40ce57eb5c7f89ea3a7ea655e0bb3d474fd6b9174cc8922249a559ab3)
(k 7 12 0x870ef7f9e66f1eeab1de276f72372749886bdc86bbd5640c66bbc59c9c81966d785c9421a15f5d59c9c8590b94b5d262c59e21aaf2c50e21c59a1b2755a2c3dcda2064ad3cf78e848a3aaf24e40e16d70da42d2aa53fe1a29423e4259bd486a0659b5dfa990ff0af90bbc85c9cd621caf1de72a961aed))))
(br 85
(br 145
(br 123
(k 6 10 0x226575154d9f45b841d3f9da227d3f9133351ee515e444af9386d3f41dc7f25e0e5b8ae9646d479f6761647d23deaef)
(k 7 10 0x1330ee599172709172a424edfa9727622f3b999764cc90c5c48b464eb704da5e7e242b91ea8f1221fd1e4db9449b464ecf1073f6767a93b9f8f50accecf5908ed344f52bb117ea5c9d8b3889ea7f93bbc434f912748b442b27d4887d90bbe2a11f2724f0d15d5664eef23a25eb2999690ca0ae9119cfb5993b45faaf))
(br 89
(k 4 5 0x1151fc99a4e2e606b711193a06ef)
(k 7 11 0xbeb913b49d223bd0e61a2426e064544d8af68c9d9e137271db035b89b7b93d206ed779643b41b4ed4dabe060fef72dc2264ecf728819b4fd15e9390781bb5de6b0ee1fda224e4462ad13941225f93a27035b85b8774dc0c486064e62ad1578898914464efd11193b94222b94e5a27cc559e26c57cd4f91113fb95ee49d11222fd09188bdc519fa3b642958b748c0c88c55de7d)))
(br 87
(k 7 10 0x1da86c6c4a8cd12a4dc34c64551659ccc4a9f21da5663b1b0fb156894b1a24c86f6b9df1b86a447aa1a49c9b42e3a2dc45a4c77a64fa76c847783ec850d4583ea7aaca6566266a52dc4ae9e6f256c34a83592667ae4990de45875246364dd65a2fd)
(k 7 10 0x255fe3e47fb9441dfa9561935434e51fa9567830c638abe461b95aea51fe19a4da2c66c5d9e395aeb10fd4d89b318856890d4744cd3626dfb114aadc236c33f8ef456661ea8f4fc7abbc4ca3a86bfe421fc7f9873366893127073bdfab3))))))))
(br 50
(br 170
(br 105
(br 85
(k 7 11 0x19a43a143ea64909174399a7c8a1a0f2777a4444cd22f50348d9a4cd0e4c822e53030ed93bbc89be5228f0e78991321e0644d7a8922e7b9f222666a3c47bde0611e3fbdd7a22ef7484f524248c9dde9b1f22dd0f12e45b3e06223270e7a7c3d231279ea427bc5ddeb9)
(br 83
(k 7 13 0x2ec9b24e8499a888489333b1231131c5c3ddf249c88899245db1b77884c34ed236cd2d68da148dc4446d7e2231b77cee2e8711b89a1245d29669271f291c6d0f429234241f4ed7c85b21dde21e1b1b1df279d8ef4350f3f4489172788893bbdeacf08da7694c9d2223691215f22452ab721277889a1d16e7)
(k 7 10 0x9110d5fc252a1feef212954bac42647ba7a66c5dde21dfe12a369ec484da7ea659e3dc1b57aff0669b57acf1221a4fa0db274cbbd629b077c459e07743c347ac85fe26491162cd0bf10e4cbfcef3b0cf449274886d5cc462e22c45c5c15d3dc9d175cbbdce33c7f99e990ff66a557aa3)))
(br 95
(br 119
(k 7 11 0x5593346d0e8b53a142bd9a2bd729508b2229dc6c7fa76af4387bcec43c6c379ad6214f1b5b95d3946d06993c3491a4efd55a4476aea43d1b25303368591a59aa525e157278681b4ed7ac5c1b5eb2387852a466d436362e48da46f51e691abdfa99)
(br 91
(k 5 8 0x1274ee36911727e891294b98da548dbe45c8b942894c34fd48b9425491225462155703)
(br 126
(k 6 10 0x43956e51570308b10d222486b28b53cbd0e394aca4640d2788a2d56910f6244cd4254e57a54939ce7988b2be46246af868418b92b29ac9cd68dcbe0699)
(k 7 9 0xa5818af878cf1dc67a16130d10315f0f4cbb44a94a25452c0d722ad1243c5cc0d326d10d4c8a7294e63ecbb1ca7b4b8ab0abc0dda86a651625457a0699294db271124a93121b1b4384a9ed462542465e8b57889088c9ccd72a45564348dbe54a7f))))
(br 115
(br 126
(k 5 9 0x899a84aa2ca32ae2284c9c2555e5ec8c1a52225612244955c8d71ccaf1bc57c8d3321)
(k 7 13 0x12aaf0f74492aa703ea3d0a43d12ab03b5a25ea066b12abb1214792a8b578972447aa428f55c9c489095394652a422945cc84aec252a14a6d1567d24eed688ab29ca35e9fc29d7a44476c4c2ad225cc8606b714a44521578ed48572116f507d3b4d612a99139b5a1d16af05e9da8f939397a8688b236a8d215caae1eef))
(br 125
(br 91
(k 6 9 0x22f5728d3310a48c9c93bf4938d12f6224c53b49cbd8bbdc4884a9fc8ba8ca799e97888b935c8ba6d0a26d7b1b08f4be4e28daf03)
(k 7 13 0x61a5c23deeab0913b87322d7aa719a39495619460d28bb354a43c4edcaf7559fc206cf17af75593b444e512366af54efd05ecc63625e459383bac458c5c91a4f097f84bceec32ac91b9425e88a3d570324655986bd103379271bca50fe7b5389113c36a3c7f558529fd863357b177b83fdca7e9ee49e2f3b1ee7ec450327e27f1b3f65e7f85b1b562bd6b89ea5e8b9f2262b1112cd5ec6d9e9b))
(br 85
(br 135
(k 7 11 0x45a9c84903899ea61a3c3dd1eaf10a44a5c5794e40c5ebd51e394ed4347ab352f2721a728ed689ea14b76b4476b96221ea3dd86895e9fc1133581848ae48906b81a665e394d13d4bd918b924e8988bf48190352891c94ed246d1578912bcbd61848ce49aa429ca65ea0b268843a8cdb1140c908859abd572ef)
(br 145
(k 7 11 0x9b1073be962be7e136af2de66e50fe8393f67c24132af2f60e52ddefd27644cb1579295e8a489b57a22e5344bd9b8bd3bdea334679def50991f5364251e458fd68abc1a51ebd90c9c8984da3c3e9fe7616e444fe910fe9b23c3e922af728c315e3fa6c1f536579ea66a3d7a1364b9f436a94989727a8f52e62e8511730e7a7ea45def7)
(k 7 10 0x93b959e5bc4c49dca2f6421a2af2f5fb070b74453b7283e9da669fe13171363f41ae0e97a6d5e12e7d21468a44895bc0c4bd3640d2f445ca1fc368fa9b7c842a6c30cfe895ebdc819ee24a24586f71225cc0c7ec9e228b8f540e42ef)))
(br 135
(k 7 10 0x29516a71ae53aec5292a2129545976af14a28d9e29ca5619fc1cb1110e66932bd5392f48d5efd15e14f4b61bbc0897a99a635d87aaecaf9187b10d3355e637f834a122c5126322291bf59e3d410ed1394c645abd8697)
(k 7 11 0x10a7a8d7424fd4a895344fd1edee22c9566a9c4a8f9344ef7b99aa51766b99e2129519ee54d826e428db3ddeb11365c9f21f4912e5ca688a52e52ab7212265161a42c4c7092661a1eeb70b733e427bbf5a209b489a47ea65ca132630fa172fd68adddeaf)))))))
(br 180
(br 105
(br 85
(k 6 10 0x4d9727d0f93bc66c354e33c93bbd361de87a1c87b351e8506795d478d7273ddf21ea7d4347abb5de16eb91113699a76a3e06911460f7479b60621a21ddb272e43de22f5778f71117bbd57a89)
(k 7 13 0x1091da66a5c778f945cff438f73fc1f48899a5ea7b1710eed98bbc7797acf58a6c1eacf0da7aa1dde21c44b3d162c45ba44ee1bc7aadd2a33cff1ea33d9a955ea8c26ccd778f9254335deb16793b1de7ca1a853d426cbb8ba167a9bc7c845a162e2373b77bb41f446d4b0db3b93bb4fd779f23dc42d0a48c9e1b1143824e774890af92556ea7))
(br 125
(br 94
(k 6 9 0xd75892a1a443cfd9892721f0b92a259aa728c236b73350a236d719ecd4a89523681ac46b99ecd09e6b91e5bbdd129b)
(k 7 12 0x8497e45d9aa710b72ac44f636b724e7f90d848b16691746c30cb72ac5f99aa586c9c43647093bd2435cb7728d1938fd346124fd270d2f78bcec619ae8785289b619565bc35ee0d16ba24957ec4449d4a16252a6dae5f81c51e0a536a3d36f704894a7193afd561faa52ad9e45c9e8bf769fa4be1b270fd4352a51b5d6f03))
(br 95
(br 134
(k 6 10 0x2124399a34aac5790e1659a84877a2cd2a70b74454e55a2443a12952223bd0b5782be46889fc4464eef5596e912369393319a7ed2e2249c48e12fd42c55a1643bbd5e16f2924f2f42e06a5)
(k 7 12 0x14a8f14a42cb74ab5c48cff57891255ea15e81c2cefa69b43de2e3fc1651e6ba546b9171714b03938889ae9514652c0e1629c3d94657cc4a577b341ec87262ef21222ce534a5c24eaf21d568f42887b94519570344847c0c81a1eef52bb42ae0626276bbd4a29d092128f15e84b5d2afd))
(br 135
(br 85
(k 7 13 0x10d2447e99a3bdea5ea9c40d4a22c489fc8197b0b0c349cfa40d227abbcb243491b94d11de869a3652f4ac8cda38cd52c0c5ebd4669fb11348a3a470d344f584a3c42dca3b5de242ef7a8fd1daef81ae45e90d2e513818768daef08f7baf5ea89)
(k 7 10 0x1ea206d75da9413144b3dfa77a16a30cd3f622485ea214619ae48ca3c2d9a895ea9c678fd129a5bbd863f434bbe4629cd70d12f54e345033bd0e40daf3985abc7b8ef3959a30d2a1a2871ed0b51868c444359f0352872b34ed589293fc378b13184aa2d9f231a24ab0c458692e5ca4ac2d5e97))
(br 85
(br 145
(k 7 10 0x112fd49c57876abd232120e3bd074b87ec1d762de66112fd939ac2bdcab111e49d4e22223deb27678b957834a3ccf136af72849e0e8f29d7acd0fa22457a3c3ea6dca23c7ecc44d9627d77861a257af7)
(k 7 11 0x3f4579ee2be069b1ee395031caf74d9038596e485fa7d2223d51349c8e22693adc7aa4eef9c8917b87eca51144d9c93a524252740e4a2775d1ea9391e420ff1749e720ef7ac0d092232744d0c66a42778fd22f5d7287ea257b31))
(k 6 8 0xb70d15b94a6b05b93cfa345faf70a517284abdfa15f0986a5422c6ba554e186955790d2554acd1da6692a22ecd3b5cab1))))))
(br 190
(br 115
(br 76
(k 7 11 0x254ab246bf45c851727a1649c9b45fc85db0306b22d5e51af4819033dc5395e7308b2ee5e6f3b457c8e42fd24676851c5cde7fb4c1727fb4c97839abe7703908a1c8491cf53922f3187868a94af05951bfe2aef)
(br 68
(k 6 9 0x970bf2562e43cf7689114550f7783fcd79cc3cf75ea9c5f90943da24550f1da3b5fa36c9dde24ef55eaac3f9a64a90f425156890f1fa76c9c7fc55dea3)
(k 7 12 0xa743c45fa910af445277ea5477840cef519f51e29cb72aca69da3b5deb1488d10d72fe165bc0d4b390a34792e28c7ea5c3f692ef3449c8ef81a2a33dfa8b5282bc45a9e4268bb422e4248692fd489a41a55e519568b94a23ca50da76a4606216a568c2468898a669ac3d0349dde528d11f52e242ef3444c5df114894d4f49aa427dbf52ab9)))
(br 125
(br 94
(k 5 7 0x51a3c7c87ea9d9a951333dcfd4d87fc3c66d254e890f721f273f54e3fd4699)
(k 7 13 0x1367f0ff2fcc67ea5c8ba8c51b4416e91122729a6723fc9cc9cd1849273f4d34c91707f14e5d96e910d27186c9c45e6225ea7122b72fe4f1b07fc9e1b09a49dc28d165885b9561fe77a487b9fb4934c34f9488ab146d1448912e453972cd19afd4ac4428c35d364e64ea58b80da8f4dbdc45922bf5587ea947eaad9e4e4518f94d92f45cf948c9c9c8a37cb5c4dae56f03))
(br 105
(br 76
(k 6 10 0x46c0c6a776c84fd22e93839b3e26849fe1318bbbe76771fe3f52a3fdf243ddef50cf2267ba3d570309b7f8cf3fd46bd)
(br 74
(k 4 6 0x9b3fc81a44cd135449f2f50b740cd6b9)
(k 7 13 0xcd21c5da5c77a8c7792e3fccf05196672ef4dac42dc4ed4e873ba062ac7792345ceea7a4881aae1214e55c85030ed9ca92ef2763fc4ed4e872dc77aae7210ea72dc48d1777aae930d3483f622ef0b755c0d721273d636a711b28ceeb70ef7a88f81aadf29122e24ea35590d21acd3f433c87538ff33c875188716c7bced2755c4421d4e33d4643d56f577887c4cf749c679fe8ba6d7a89)))
(br 135
(br 85
(k 7 13 0x9126492a6ab92720c67d9ab4484c344e42da649aae646ef0246979dcc69986876ce4997790968d94479352b2c344af490935485de5ebd4346162168f44e723f493bbd323f4ef5cc0c3be7227259488d1245724d41dac3729a25ed6476ce51311)
(br 75
(k 6 11 0x51962892e4224992e5de2e52af514a4c8cf14b0b5cc0c15786a65fe10ed1255860de61916511d4631a24d6125cb3c3b8c62fd1699919092545ca2e16af)
(k 7 11 0x8bb5d4abb06ba62fd6788985a8c225866b99a485ea1866b99a89051bf576995ea9c344bd9189a89577b0c4a99a10eef2f662345032f5af0b9c93542e125cabc254f6116874c4f5538869fe85a1291578a7588953bc478b943c0d4a242ed43421d5e40cdb35206fd3bd32bf)))
(br 95
(br 165
(k 7 13 0x2247ea9c0d30d4890b46d2724e8dbbc225df310859fe6944522445130d53a1c5c881c2c45a06fd24eef48aac3bd124a8ef48ac429249e1277869f246d492933110e7cc35de10e86cbc35e4b0b81a9440cda1b4ed4364e46d3115e52c35de49c459def510d97c0dfa99)
(k 7 12 0xa51fa9126466877b36d6319764e5155288197687217272bdfa22289212911f2a50ed93915779fa9935d9c8d899908891fa9111ba4972a51da7ea65df311f215e91729172652a2bd16d71223f855a45ca0daa525484a449923629486a464e84d24ee2545892755a46220f919b4948932ef098a9327559328b1163f51e6ba55ea0ea798ef55a445ca543b9270defd4588b77a655f23))
(br 85
(br 145
(k 7 10 0x20efd20e1330757c84484fd839153f52122a90abddf4b19a19a8f19a7f8393b2f56e1ca45c1d5f330ef4b84db94fe3f45cc84ee3bc8689172c2e22484f93bdea0fd3fa257a265091093e9329b0cd485ca77ae55f270fa1113e9fc8f0b94887d4cabdca09b30cfe895e8f51354e4fe908da7d24e4e4b63d697672ba4889126642444da7ecc5def7)
(k 7 11 0x990fe6795e91266579ee81a6c5e8e54855e09189ade0626a7f7b9f44554a48867c4cfa2671733d273dd4e1fa77a647a835bbe0657a4440d6e4e64e485277792149e6a7d5c893ce51544d9c8b903928cd8a85cbd53b9087ec464f4322e2257a24efd3dddf31))
(k 6 9 0x58c3458c845b962e50fd7bb443dc955387ebdd4a26509589dc2554e2556e3bcd733d63110f73f5de7c87f9dea733cb790bd47ba421acf7488ef3956222cd18487d5c8770d6630ff3be427ea2d32af)))))))
(br 115
(br 132
(k 5 9 0x14735344518af2aca3458ab28da22434748c4acd4db5d15d90a6a48606ed0879a90b48d16fd)
(br 92
(k 6 9 0x10e68c3c51c0c28d033ed74262ef87899097779f6434d087899909f5de35d2b3d0a37793d4d606ed1239092181821cab9ac3c9e851a249798c444cc85defd)
(br 76
(k 6 10 0x28cf71da35e7a216d792c0c3685daf66214e578ff51af672226579aebd9ec3c7a87aa8c85abcde27aaf918bd7f86322cab28c2be0645c2c518a357bbc53b4ddb2110b93a46246bd988ed48e42fd)
(k 7 12 0x3b5a25ec3c9aa4b031df150ed1f5de1f5214588521ea728d7a1031db0f49cfaaf116a7093d74faa3103ae8b7a6a443b60668a94b3390bd7b91335e062f61e48d277e8ef8a87a9273b522ab1ee3bcd11ea6baf61ea70889da8736a8e7289))))
(br 105
(br 76
(k 6 10 0x77bb4ff047afc90b3cff7c834c8426e4676c6ddf3b1fe4a8cf3fdf22470f77bd44f5355885cb3c8f558cf2fddb031363fd46bd)
(k 7 11 0xff42484895435229708b45d0e3fc9cbbc84b3d629b045c0d221727abbcbd4483792345cfef71f2cf21a41e62ef4d87f2130f0ed819033dd277ca4452d0f8197a8947aac3b83bd727d1de898887fbbc3ebe447a55ea2557aa316e2265da1f1743867c24950f7558912368543be467921559171db1b43bbe7649ccd44cafc34988439f443bf572ef10af98889510e23d56ef24e3ebe5eaa7))
(br 135
(br 85
(k 7 10 0x15e61a3c8195e8b15ed12f42067d5c90d344f511349e6b034c911172849eb354c512fd12217eaf4c87a8c35ea9d1213c5b22c85a0e3b884933357babd1e21240d328f2252e63109869ca4bc52cd5a27a844b941f66a3b672d1888895e9fc98a06485ea1ca8a9f4bd1ea991867aa26b222276abc88b0c146893e8bd3b51ef59c92327a53e6b1114f9a9db033d572ef)
(br 95
(k 6 10 0x7b08b99e853d842cc50d43a9c769fe85abc768cf848ed93903858ed77ac4778ed21c35e07179c8a6c5d7243612a515e45e063b457a070d93821d16af0da1b5db038589ac0dfa4e47acd531435de99)
(k 7 11 0x59aca727aa2c35d4abb0fd679094c616a30b9334c3216d7888ef7a939097cd5ae890bb7a9866ba657aa71fa6789a9df39618bd14a31cd4fd272ef918344bd5390e40cbd6bce616af0f50f593c5c7abfd760de2e4f635cc7111de4abd54e22468a650912a68ae59e294f561886bfc21da24ab0c1bcc3288ea22d3212a8b67867c24344d69931c8c4792a2647ea548745c2d5e97)))
(br 95
(br 145
(k 6 10 0x2dc49cc60d2a52acfe5b8a53dc4354e4cc6ddf3b0a53f9fb111274c899132d74a8990fd4ccc5de7cbd48490d3bd4a22c77a45561fa8b0d645bbd32af)
(k 7 11 0x242ff15795bdd1b19e97c0c4c99e4350e5587fc84c727109868a57c9fc889e63d45cc0e5efd0f38d8265e71b1da7ec46623fc52be61aef0fd889ea434ef578af25e8735e070b1fa9c857bb4fd9a91b4569a1fa9942490bb440dda669032bdfb79358ff1464cc5c28caf9c8ed2bd723f532ef0cd888ab57b96624d485d347ca2e4c9173d216cd1164cbf5af37))
(br 145
(br 85
(k 7 10 0x1071eaef17b3f20e5baec44e7e2462a8493f7e9092e435a6642af2da9aaba334fe2bcf5488af3d51115f597e87add4428b92648f7a9092e49957d741f5724cd9643270da574889fcfa26cac9724cabdca11e7f484aea9a6d1124c572fd7783ea6c225ea66a3d7af7)
(k 7 12 0x19eb122aa72dc909217c9a24a83f5ee90a1aa71ee3bccf7ea946790d84ac4ef3b19e12aa72dc7ca94fe7ec4446cf7132fd7788f35d2a7c8254f64ca9cb790bd44a99a344e51330d489352e4394d17ba65fa172b70c61bc6335a6642af))
(k 7 13 0x11540d273dc44e2a939ee7f0af3bcb781a4415f035b9dea33f47e95e7b9135bc841fdee579ca5e8af819de6b1279c8fd3dc768897ec9e6a29a7d3f4cd8a87a87d57a64aea6ab990d9c4262e8a9091df03929090ef81cee424ed1193d0c1da7ec45ca2e54d3b488bf5de2257b31)))))))))
(br 170
(br 40
(br 115
(br 119
(k 5 9 0x1272764bd2193c0c948951acb309947966264faab9385994e55ce5ea14f519ec93aad730f)
(br 126
(k 6 9 0x1ed2a4cc7488a13271354e8af4a9724cc8c2663abd1354464e244950de991224c87b4aae63b0311647481a4f4748d3217e57c8c91acc8393551e4e2ccb70fabb176af91a561321)
(br 91
(k 6 9 0x489f672bd3442474d5d84aa429728d661ee909f5a3090ed938d79087b3b6261277ba26909f4ed2421bc7b4aa761303)
(k 7 12 0x23c4ba145c8a72be1295272087a1d2abb2ccab84a742cd3217645abc47aaeba07fabcda990ff2f55e950ab8197a911662fd769d35859a149d05995f1d84972954bc9c44cbf84893a747d908b914e5dc24f707b5395e0bb095dc852a35c57bfc55c9c12aaf29caba58af2ae4229443e6a93a75470915ef76887d14e55bdd7a7f))))
(br 95
(br 119
(k 7 10 0x14e9d3e418d3a9910a22d3a10b29528af3fc9c8ff90bd5324d14a4a59a950cd428cd4a88b55cff3353a21c53a154a19e55a2c918ab938cf19f3b8da9caea729399b1748842a06f53fc25efda484ebd4919cc9d32590539747fa468ba526d4889490f10f039c9b53222d2ab9)
(br 91
(k 6 8 0x9772a943ba4415791c24fe9d09a3ec1cd3b090ff49dcaa72ca148b8b97b8b981877848912e5093d8f749d037d83b8de912943b86f81c2481ae63695)
(k 7 10 0x1030daa52142ca742e43d8ef094ba540d66d4c88b4e90a1dc870f6974ac9c274f91176ba649a1238da64f94a8f9395721caa521459a74295ee2be12959a8579224ea2c2e54ae513ab30de46d0e679113da564e7f05796491c2472ae5224e8af2e5094a92343436acc9508797c0d32fd)))
(br 125
(br 91
(k 7 10 0x1273fc918d753e3633e522526f93a5449e1a8b88572ac4618fd4cd031ca94c6dae4a64f3d085999fa4364e2447f0ee5ea0c6ba163611e244df2781cbc2e62e215ca254a5215a212a4d91f272e5098197af7)
(k 7 12 0x29c23deeab206254ee3fd0a970e52ce4e7b8992ac2ae4e84a94ee0cd3d9fea72cc7baad0a35c4a9a30f0ab869a2f7889fc23a93cbccd1328b92f6897ad70958890a5eb3e36344669a2cf296ff84a0625e770691dd86d12f40da8f55c0ca2a3a2acc31a67249d459489125573177ba6c30c5eaadee4bd116b8b112f81aad9efd))
(br 85
(br 135
(k 6 8 0x3d46794e4789d2152f271ea84872a447d5cbf4688b37a8e534468ae62230d7a7f14b22339618a98af91ce440ca33eca64e4843de47397a851a6436a44819f572ef)
(br 145
(k 7 10 0x1093f41a3093f60e3f5df4b2269096e679de4bcef57cfc6693b2f60e4ed6e16266c1d5f33162668b114b493b8cd42a2229c5baccef7a85b9df395e8ef394d1272bd57c9c4ecfa2268f7284890a3ea6c429223ea3d7a30ca5272912727d2e461a2f272725cbd5def7)
(k 7 14 0xbd485094fc7a97b333f92126c849fe0e4ed112f46f19a7f93a9c8197a2065ea6e0eaf212729fa3464ecf12790a2e898851729125e579f606b72424464e24e5cc452181bbc395220a51f5ca5e9fd4e1f43ec0c2c87f4890a3eaf53613a48b0c97a0e7d2e5def7)))
(br 135
(k 7 11 0x22c6b099295aebb2bc8b85797aa36792345d867f0b9978c32be46fd1ea57891a534b61bbc8d9661ea66a4e635d84452abb07b1bd77270c6d71faaf9187b14a4e90a15f094a932637f820d0a4a98c91bf59e09d1f5a2728fd4ac458697)
(k 7 11 0xd1394fd0b7428a72dc4cacdea04f5b9f55f2121210b0d3bc849feb33949ab121a908b9778751f485598b972b343e8631ecaf2ddde0c3579f5ca14a0d73b5b8ff13d5e7d275a2f71f25c8a730dee7289b848b97e87f2129ba4835cfe4d96f094285b9ae679df1b23af73f6224745b9f4cd3f55e95))))))
(br 30
(br 105
(br 74
(k 7 13 0x113242ff0ef33c40d9e73c4c9cbfd323fdf27d1173fe7229c86c9e5229cff7ca441177394e5b9363994867a6c87137230ff33ce7909fa734cc7429e52cd1174b843afd267384d50e37c5ca390f2372191a4c5da2ee75391710eff2464389dbfce6e7598b110324a1c8b8e758a456f090cf39d320bb73acd0e28d2645c43acd6eb9)
(br 92
(k 6 8 0x10eef1f2518a721d566d1561dd467529a1648ba66f99e9038ea14438ef3e54e1de90bf5563bcf9519f41f47f9b50e39d461b57e99)
(br 62
(k 7 11 0x3bd35077bd6467f84e98c872268eaadcf21111438ff33ce71ceb313673bbd62227331570f0ab77a2ea321e4ed470d0ef91a2e2cdff2134ce443858947273fdde1391772173bfd66990872ac73ac5162ae060875389973c3c58932ff59c2419ea7899fef9)
(br 44
(k 7 12 0xa31de9b0f9498ef73a9c559172ac8ea468ba9cb1a48a77c9b47d95623ccf4daf412243a3c9b5589321a8ea1d4e852ea21c53aae4224269a483badc9309b7f88b0d29b8ba1c44c28ddeff3481be66769a5eb359ca744757e23abf488b139824e9caf59eb119e7fa8d364d4898ef8dcec5e8de4249d76c5c59a2e81c744d8bd59bfd0e99)
(k 5 8 0x53be4598b33e54e850ed29cd29d12e1f6459212f672694e90a2cc8f06d67a6d324d)))))
(br 95
(br 119
(k 7 10 0x1da539a4f907b5293a428ff4c9344288b20c8da1e874e92746c81a4eab15653b3c9c9f317488a53fc8dabd325912921c438f6594887b5299a950359d4ab4888d96e91438a71acab42853a1cab15e81a6516b9)
(br 91
(k 6 9 0x12ea5109ab81a4e70959a743497209d59c2499beca72ca148185293a598da447b91781a123dc973d93322ef7167270ee3ac0df61ec28c9188a066f1d63695)
(k 7 10 0xd29d0994294a1ff0f40d3a5914a4863a16487aae6184a5429490a74435214ba649a14a4ca145994e22eae9d2c8abc0ce55c87b2744849ad5e125cd745c892974ac9c43467957034890321caf134b91ae754c82be3a99132b91374cd357989aabe4649d2373c252afd)))
(br 115
(br 126
(k 6 9 0x849033bc49957215c9f448d4e558b9819492e5de5ea449190306f81a8e3a1770749c8e9ae5cc0d2390a642464e29cfb8e92148d1d4c911087266071d485724749ac8c9194b5396e5dc861295)
(k 7 10 0x12e55a14157392c8b334834a9c34962b384a7421ca72ccaf2aeb184a5425576344bd578bb23a87a5d66122b90855e9228f55c9c3fd7612a90a5d66255a212a47af4d17b847a9490a145992147a7489875519135e9212431d68a445c93b476122be529581adc2455e485722ccab9389713b392e44e4b97aa9c2529cac4874596b2521c9234b35abc7a87697a8f938395caae1eef))
(br 85
(br 119
(k 7 11 0x40c48bdc1f4b97b8912e6061729193c451712f81c843f5214b95e4842e9628b2be4e2744d85953a1423ca72ca4461a4e16e767a92216cf5539f429d0a48ae5ef2312557840d1e53a44af938af619232221a647397a8428e5730f)
(k 7 12 0x4cc67c843e87d47bdc6194a274857a8a73ec3c15e67a457219a7b9b45ec843d97b0f1ee909ea914787721e1f6429310f59bd4bd53c9c428fa67a0e81883b948999a97c0d5e0fb1ecda48c0c368a7428fae510a48af5ee9b1662ccb93e9232b31d424819a2b948847c8c81c3c51a06cf0ea3eabd32fd0f720657ccca3528b34e840cb23dd035cc842bd7b334287b91ebd2429384d9065d81b4522b7))
(br 125
(br 91
(k 6 8 0x9d2668504d9660695095819032f5ee9123a93a8c45c7ecbd762944765e958189cc5c5e9fa81cbd461f45ca1452b4423cb6957ba0c9386911768a45ee1a2f72367bc5e9e25503679fe97)
(k 7 11 0x5ea9c8b9fe6194e3fd66970cd214254debd8d85e9be4e45c5da4e4bc25fe1dd0314e6198c34af41a52e478bd37c5dee3ccff25e830991a692888695ea066f6b8368bd4892f1b67a6c97897618c30b972a9cbd7b8b909351a65ae0955ea9c2369b5eac59efd))
(br 135
(k 6 9 0xc30c3a5916a70a521295a5abc265ae61a12bb06790eb92665e17aa72be46fd15e1391224a90f2957d2d86ef14e599a219b294252a0c234a7485212959a935173111724cc8dfa45dde97)
(k 7 12 0x4844ebdc2be12950d1254b3998952c4992e45994e699085db4523270774a90a124fa394599cab13dc5899f2134a6c1f5ca4849dbdda2172851d47d5988dc44318eaaf4aadc428fa1f4d215e1f56e254cd67c6d2216e59cec59bd48d8c65babe661721e6a733cd2f590bbc24457a56120de349f4955c932fd)))))))
(br 105
(br 62
(br 124
(k 4 6 0x46c90bfc23d565188553c4c28cab7ba42b9)
(k 7 12 0xb113b84a9c88a76890b17f923162e71464990e58bfe422c45594658b9d118ba2c5c96e1ee6f1730f22666b3c9c9ee4399a8f55c0c45ccf518911655649cf53fd3212745dcea322e9192788aad72ef146274a35b8b93355621f09088bbcff4b946b921e7fa250e3fc73c256243c9d9eaef1da91a42e7242ff4cacc4d8f743d562468b8ef43e22ab28e721feb328d32bd))
(br 68
(k 6 11 0x9d3342462645cf743ccf8488b28dfe24c8b9fe8766c349a9725b836bdc6796e1226d47c4d570308bb34de478b933487878cd7facc679fe33cff5884dbfcf57b88726c47aacb78992345cff33d9abd)
(br 66
(k 6 10 0x2cc598cf4d93421d561deab4d8ef10ecd59855bdc4ea7a869273dd1b4ce3a8710ecd53964819ee3e67a3bcb32e8ef3fc67881b3d5653c4cf7368ff24c8baad9ab9)
(k 7 10 0x4d94e5919e2f467b35464249b1de81ae55624d1743443bbd4e6d09a1cc9b19eb914e1bcff5ca1c489365ca8cda99045d0f492c88bbbc48d16b311621ddea726a3de3a91a428f0a72adde4597a3fccd59ce4d21de738a3485feb31b45391e3bca743965329d))))
(br 85
(br 119
(k 7 12 0x57c8c91bf44dd222be42264911f5fb2724a17a7d8889104dcc5273d4b98ba14889ea20f4b4e67657517939f646f7252928f59093b09190b9e4f0326240ce7939ea44491abcc324e88a46f59c89129457986244a3939f65222c6d264911ce9ea14519f5730f)
(br 91
(k 6 10 0x9728c44a449994648a944488187b1ac6f7ba257a4bd669d0c21855e4b8e55d8bd3964e22257b94bd7b84e92e519ecbd246067d04e5eebd489130c62bd1d2457af79982f4d27d0bab90fa539664285)
(br 126
(k 6 9 0x611a442488ae4da91039d72a336a6445966394b340d322cce51ce67c0d727d2064be2625cbb08773c0cf78e84592ecf17af79188197b1d4d47397b310d21ee6f3b4da1163ec9e692ed2468c464e89)
(br 77
(k 6 9 0x2431716672c1c13391b960e0fae52f64eaf0851f55f030af23cda11751cda8f7d85354e8512e429f5f20fa6f0da3ea3c3eabdca112a713a489bc8b8911b5f68f1033eabd7af7)
(k 7 10 0x1cf330fb2140c30d12266909f51ef70e78986d214539f5ea425135287d3d4bd61c3c4588b23cda4c88b2f45d9b5121326719a23c90a1ea758a2c3d97a539b4fa33caf1ca90ae4b31669097a8f428850f722d4e4851e6d14e2c521479f52327)))))
(br 115
(k 7 10 0x42a5c2e88b2ecda22cfaa7099598911767d578b34bc9c4c8b13e8991ae93a8caf8187d09743a2490a3a0fb2191a65660de91a6429e3a895ebf4518970faa359842975a22443dcde9d28d7ab707d93890ae60627299132b911621e96a706d1f516264a535abe1eef)
(br 125
(br 91
(k 6 10 0xe558a5e2672f5eaec4dc0c2062764e9b5ebdc1f4bd48a8c2c48d8bd7ecbd762960624494a2e85345ee1cb172f52f51a0c678ff519622147d345ee97)
(k 7 12 0x19a891f57aa70a79b842b35669712f8d9ee48c8dcbdae6787291b147275ea9c17ab117acd8db3c22ebd93845af636d7222729118b8911f493a3a895ebdc6bc0cde3cc729a2f719a394d17bc5cff0d18db3d2e9b18630c48912bd7b85ecbc5ebcc6197b116b83357aa72c59efd))
(br 75
(k 7 12 0x729ee669a42cc599df49136539de59c84d29d0ef2cd3a1fab31fae5449748da1209ae521a59c2562434b33bce566868ccdee15eef26c5c9745c9a26990a14779fa2bccf7299a3e45b9227eb95ee4a47796e69266427d0ed334d2448bb4d4ba059c8d1793935849ff0d3350a0fb110c667933237e8b32bc59c5ddf0f)
(k 5 8 0x17651b5ccf1168d91730cbd5da9caf08730cb92665e17aa72be46fd15e14e57d2d86ef))))))))
(br 40
(br 180
(br 105
(br 74
(k 7 9 0x272cf1724d8cf2fc967b13953966872522e63a40c5994ef58589389b66af5038b88e9644a527a3c24b9739bc7ca122c4a7488a76686f4d9732317a868911f62614e92be5ea24295bf48bc36123f572b7)
(br 78
(k 6 9 0x7d77890a3a92a3d7a3fc7fac4bf3348ec8566690b3485ea9e87f93639ace3a39c73c5c7a99a7facc3fd3b43956ef11ebd9c9643d956438bd4884450ea72fcb7898bf3dd217f8ef3fc5bafdeaf9)
(k 7 10 0x14e8b166970b322d46425360b373a067ca5c3bdcea35c9f419aa310347aac92a1aa7368cd1ea738ab819b57229cab2dc6b172cd10384ac43b97a3bdcea33ea4410743cef43a3d56156cd07d888ef769fe874d90d3349e93d66964869174361210f137c9f54e85)))
(br 115
(br 92
(k 6 9 0x3bc5985bcf5a29707d4f5a23bd0ea50af28dda77a4477849d464b9ee8e918929038ea8c958febb528899ef4d4f43ed0994bf56e95)
(br 132
(k 7 10 0x12711e4fe16275fb2114a21447a963a14a2ca3dda29b473b4a52dcfb03090a3cfa2c4bf097576872142925524a3123458b739afc4594d918fd42d2750ce7214eacc5b94e52891d0d451fe29d0e7b947254eb4451c5d95f23a68a548cfe28e52c764e4dc908a72ce3b471038ea945995f23859230a32be8e91c85fa277214952922691881cecbb15f0b90d340bb99d36429d10b15f3b90bf56e95)
(k 7 12 0x1ae8b29411647c7447cf54b0308ea3d7a68bdc4e92249cb74a88ea44a581845b5c870af8ea5495a95fa5908f4e94d0b13dd1e51af4fa1ae5f93d3b4bd47967271ae6897a27566244a581c2c24606b71ea29ca33e8ed489274ebbcb3392465b8a33e8899f4479213eabd0a16f21488f749cfd0d73d9634748cb723a474fd2ddae578e52b29)))
(br 95
(br 74
(k 6 11 0xb121c7a8fb259ec35c912522cb34f63e4539650f110af588cd244b93dc8c49d222cdae66a1249d0929cb37a8b335d5e5c9bc3ed093b9093f9061de832c8d73ed72a516640c616b8b9918d72e5f6b7)
(k 7 10 0x8f1ae579fe5ba5c3a857a070b21aef36a440f65bc252e4a4559665bc24e215e438ef48aac3bcb786a9cb28510a49cb2524fd1f6b711e439fa21c8f859b6060ff869dab73f5ca2e42167a590b30d77a943fdea24ef58b8ff35cf50f5458feab1ea52612b7598a49a434acc4ee7a57421e37497a965de3d5f29d))
(br 125
(br 123
(k 6 10 0x294539ec4a917346228188ea6cd75e9bc25d4a0a1cbe230d3954e5eb0c14a8f26e065eaac728d1888912125ca54849f6062457ab7)
(br 102
(k 5 8 0x59bfc7f877214bd939112f61ea721a72a065eb5c8489587a06cf)
(k 7 10 0x9d08b1cabb6ba944eadcab13a1dc67c0d4b3d0bd538a52f5fe3cc7b6b87d0ee5ea456ea318646c4297b270bd61c3d4e2f4519ec81a9421f112f54e6f6b8a7206a56791749c8da064364e6f33c6191b40dae2066f93cf47ea4e2f48510b4549e3681cbd6e9505bc9cd743e2e424ff598ff27ad77286bc6d275e8cf08f4be4e84adc26cde679295bb5e06b1)))
(br 85
(br 135
(k 6 10 0x11148c590fa24688c9cb27f17a17a68abc5ea9cb30b07d5798613a597abbc429221a28891381a3d4a3451124f033eca4689212cdeb09091779ea3f494bbe06b9)
(k 7 14 0x3bd032f4b90f75387aa06a55cd9c25caf0af42c0d363354e245734309fa66cd3f8bd8395e344e56785d95e8728d6e77883abc2bd46b7172ef8192f2947c9df117b9f425c669fd27539275b92777acc729fa23e4e244478b2f59089125cbb4cc3bd4a4e92327358970faa71cacf3bc2f4e53bd1e3eabd621074be422cd0d2f64ea7116cf2bd9a0ef4d9ac5e8b1779f44894a3ea3def23))
(br 135
(k 7 10 0x91a5e206a51869594bf42bca561bbc254cd529463346b99a853d4bd538950ef394bd539f45390343a3c3364281b5d5f0b0ef3ea1a25459b344aa46d730c678951f61661abc30d1e868fd14f72c2daea59494d242f524268abe122067d22e1be1691a557297)
(k 7 11 0xb37aa74378d23d8af5b9f40f590add3a434d13954a6b0f9394b92dcfa3e4d14e8c307d2db454af705395f2114b0d459ca59b342bc7f99ef5908669c5de1d485598b335dcab107d15ecd2485bbd46196f4924a8ea9aa4abe123d5f2294f52bd7295)))))))
(br 105
(br 76
(k 6 9 0x592427d17e485feb324e7f92a172ef121779f430a567677059778bf459663fcef21e7faccfa3f47d4abd4778bf8b8ef0fa8f558ab67c0c7b89b77a2e28d9e22a90a6cb323dfebd)
(br 92
(k 5 7 0x7e870773fa5c599f277a8c3ddf227a7ec45de1163eaae0691077a1eb37aa0695)
(br 124
(k 6 9 0x8723c29cb73ec4c438fa1fc494d28f5ebfcaf9de7f97ef508dd1533247217aa542dcab818b73b8cf21690a3d7a1ee7f1ee8f22ebf0facf8987708f519214daf5fe07d5b9561f54f2728e91c85ea91)
(k 7 12 0x25c8f26c911662cd4e484e21f645a6c2fd163facc3fdf68f26a742ac47bfc5bbd4818f577a1d3a3d52a15653c34818ff77a74952f5225919a484a319e77b3448dee5ba1e67c4c4d946ff3e85f91e89c0c539467716e33d3647af52224443a4a07f7facc9b1213bcbd7fa3c9a9d0ff44c77a07214e97a7d34ce43fd6626c8b40cfa21a7719e5fc0d2309))))
(br 125
(br 129
(k 6 8 0x972fe4e4dc5c06d47a6dee11e48c9d7eab12f7eb3c1de721f5723e44f5231711e48cbe4e4f4b128cbf6ba12b7)
(k 7 11 0xbf31a5c7f96ea32465bbdc4b8b75189b12eb77bb448487fa5c4cafe4eb30a524495938559fc9b7b851c54fd49c45d233f9faf74c8f713986c9e1223afd25691c248ba3af70cf4d895619231fb2f6bc6c1a471528bf28c5f9b5324892b27a49dc8693a42c9b2dd2a30cd719e6bbf44abde922751b7c8879ee972447ea5573110d77e9ee26cb78da4e34845666d712a48c9df23f4538fd6bc9d32bd))
(br 95
(br 74
(k 6 10 0x46cf72ec7ed2c45c8b7a95f2722e33c8745c0c52853c2cef668a5818cd57ce42bd227abe48b91645d036bae446cfe1b5de4bcf348dfa99)
(k 7 13 0xd28b0e5418ee081c34b240d726d43840cdb392070947a943d4818ef869b42de06729dea52c86b35d729108b1eab3a491114a6bc0c7a9662367b8872acb393bd5de23c8710e6ba2e07492c83f9497aacc8b848cde165bc0e121af033d5f29d21a1fdde3bc43c0c3bcc6598ff12748c8d16f54e8771f2599deaf0d72e5163bcb943c0cda99))
(br 135
(k 7 11 0x11317ac326a29e16d726a7787d12ba2a3c45a06d785abc679ae618bb7aa65091463d54e57ae435caf26a48e42f51de7d4c89aacc68abe1229440dca68857a1c81a8e6a7d216779fa955ca5c2951e5987f3bcfa2949113a4898c7f12748bbcb244c1b51e3bcfaaf09d90bd5323444793559bd612166fd04bb46227a9fc4c92228a9ac45033ebbd72ab)
(br 85
(br 145
(k 7 9 0x83bf45b87d57c843f60e3d48aa42af77d2c2f60e5b85ec1d5f33091478cf2661f642a7458913f43b88f7ac852e334770f94ec4466853a7642f50d2669223eaf4fe0ea3697a8f266488ef23e427d57c9c579de3f8773bc77ae4d62f45bcbc72936af2267297a7f2a2545223d642ef3e857a64912942d9223f8f9424da589f51ef7)
(k 7 11 0xa52449929cd120677ae43bcaf3dd06359273dd4e1b4778fe3dcda990e53bcd6915cd9c4c868a5c4892f032bd364cc7c97b27539030ef51a64729de49606915cd0c3bd2e20e7f2dd7620e7f2de662dccf3be4e49d0b17b0724eef5783694648abc28d72ef8189b1227297a7f2225cbbdee7d07d4ba5e24e9d3f888c9ddeb3))
(k 7 13 0x14eef172e522c484fd7bb442664266962b3254395093f54a2e52a425623bc3954a7f3f5ee2c499908a525692770c335df21f4955cc447b9fa849093e4598fa9990bd4244ea3454a24448bdccd133213e92aaf)))))))
(br 95
(br 74
(br 91
(k 5 8 0xf50b286a441ecb2a5236d72e41edee8192f090755194a28dae1d572fb)
(k 7 13 0x871ce7b0f62bd666f19a8e87da9ce64755e931ae7da1a3d51d247092e6ba0f7232952e632ba4b8c22c84a516931095886bac606519034251b579bc7d9ae599d425e4e294d78d8cd879ec7235c669f6a721266acc6b966af38c2c8885799a528e6523ed7212179cfd2b1164355e51dcf2984bf419a7b9c887116819ce6f1ea6694a7b9ea1a33566ef))
(br 56
(k 6 10 0x1669712334a2c49c2de12b31265bc0e3a2bca79ea1449d56578ab2de06779f2910c62cc59ac6121563fcd739e172111d8491d495feb3116ef348933d5f29d)
(k 7 12 0x45a5c9307dbf4d28f1264191e3bc8f36a9423c8b34a745350d84a14729de49c72bf51e40c81bf4ef36881855a1a3945c2cb721aef4889321c631170b07359adc4590643d0eef4e8b31565298c578af59876aaca581c2c29e3629606b713a27a695393d52bbd0a59106438ef36824cb781c7424d1653cf50a0da7cc2cb73bd22b9)))
(br 115
(br 126
(k 6 8 0x1090d229cb38487b86990a5c77a42a35c9f44f443c74b25c91177a94296220931d9484ae3afb5c81cd66538392dd2e5dc861295)
(br 119
(k 6 9 0x24a909f4952945194a5787d559672708516e951da879eae407d76a7aab9394d4f55e25c5ece5ea2ac76a1d730f)
(br 91
(k 6 9 0x7da5caf2ec217214bacc92b441f6765d92995848a3d7a0fb4d4f5a2f7122244a57b9620ee911665353d689f54629224c7ba3a771d213652265ca1223cfb8ebdd2b03)
(br 133
(k 7 10 0xb3156539662c4959fa2c1f6424a8476433f59a5c68abc09d9ca87212434b9286bc843fd0990acc7aaf44961294a569a484b32545c86952b467b0f03b52252a3d5611d428fa972129559827a591f51e8711eb124a9ea3a95578a527ab913d478ed4f4fb2712a5cc754703)
(k 7 9 0x274955ec94908d1162b312e25d665d95e9584d343455f3d09592b35a555e3454628c2c6129d10938a55661628b1722bce2950a59eb44ae90f9ea3ab34b848ae4428fa3b5228f23a11f1da391d499c55727)))))
(br 125
(br 75
(k 6 9 0x14ad743c3454acf14a2e4693ea8c2e5ca2e4a514a48adda2f7166869cacd0859fa69729032cce538ac430dee11e7b14a631bdae30d0b8790f3f59e3dc81c9d0910b4f33d6e95)
(k 7 12 0x24ecd22e5eac487a4ea30915ebdc1275ea75762945e91781ac536d7058c6d36cf129729f24a8592569223a955ea9c1372f2c5761224da560653c8197b275189511e245370309b24a8ea532748af5eeb711b43c24dcaf753899a367ba066f42c40d4afd6b8fd43d036782d9630312f4aaec6892a5e91b40e5ea30a56885b4abdd6e8324e2f61e5b83f59b03678bd2dc528bd48a3deeab))
(br 85
(br 135
(k 7 11 0x7aa9c40e42165ea8f21a8b8a6ac47aa1a6897a69918b1244bd1a33d949c44b8f55385396425e06b91c8f540cb3344bd38c2c848fa3954afd12557888a4468abe4e122bd2bd86274970bd2cce5ea40c42bd572ef)
(br 145
(k 7 11 0x4db94fd07791d9f9a52e5dc84689162149190c9c2460e3f5de99976424fd578599a2679de972be4e6b0bd4788b3f45997b27539273959e778e557ac42f51e2f54e08f1c47d93a2d9e2f55ecd06d5293a488e53e83eb9448af51e1b49d24a9ea44589f5def7)
(k 7 11 0x912f450e427e85899b3f8b86f93a9c689663457621e0620649da27d51adc818bd2069183851b464eaf2120d2a52147d728d17e8d193b3c26caf2e50a3e9fa93876a44358b2a52223b6427d81bbc539fa4c4579ca7d4d84e94b252e4889f5def7)))
(br 135
(k 7 12 0x116c314abb0d767a8c499ea5ea9c2e65e254bb919032f424a5652af052b0dae4f4933d4bd53835e9666b945e89566cac95a524de4a479af0357c2c4e5ea2c49c99aa7272875785290e244d2af61bbc2542952a399490d1fe8bd34768af86c9c94bf4598af4ac2e120a72c51677c8421ca742c34618c36bb944353d4293ab31fa30e7ad134828cd2a524272a4c3f5ca77a1d7297)
(k 7 14 0x17226c832e4869c47d34a143d6127c8a72ccd29d294869f235ccf3bda2849ca295fa2cc689724e8fab7909ac295de1faa57284f55e7d2744ee7aa568bdc29cb990a1a778909a47d599cacd2421a5de72869598479fe6b834bd59f211493495eef212b3394e2b12227a95e2dc8f1bcaf8490d7c85296e615c86b9ec7aadc3d56eef33c319272130b3f4b73aabc9295)))))))))))))
(br 124
(br 95
(br 122
(br 129
(br 107
(k 6 8 0x10b16e14a6d16e4ea46172518a49449d056e5d92d25a9185c7c1464ed764a14b0b12251ade5b171fe13abb8b8633167633d6f21)
(k 7 11 0xc5236d311b52adc5589333cab3882ecb61624ccf698cf2ad6e4848bcb48b9f73d242d3aaa448d91fab8992948f86793aacb7368ab0ff9bc2c8fa4ec510241add461f53d15b2c9429d0ab9b9a64ebb6423fc969430b142d32a29e8a14eadd233901b49d9a88f76c9d5621c43c4d1f23f277f8378a5a0a5b273162ebb))
(br 141
(br 121
(k 6 10 0x1513094e3ee3e4266e274a58b9fc9b91796c2c45d0e5089cc35324eb142730d4c897a465254f96c354e14a284e64bcb62eef)
(k 7 11 0x9d4941b49d69c8425c8b85cb434e8e888b312ea329ca185ce421d5e21cb7398a79f51f22290b150d4b89ba8c6998aa521aa72de720ef43a2ea5266aa830f65b85d1b62e29cb714e870df17a8829caf286ba7d2163c8ef909b48bcb4ea21c510598bcb4a14ea44598a72646f918a89fc43899274df273162ebb))
(br 132
(k 7 11 0x35e4b0b0b79f8c59bc4c579a62edaf2316e5995e16e9108362a16227414b56f3919ed751887315771f1214dc85cb546244f34b83294a4eb1577171162469dd052d3f93b518a6a826d051a4a8257c8f96a7522434c50654cbb45590e9d5d84996e95264c516e4b62e67a75af27)
(k 6 10 0x2791659c968e9cc2c7f93b13a3d9174708745d2c62a7a2853b392ee272122688a420f30b227211134c876c2ceaa39c89d44c3ee7e3eca145c2d0d48886bfd7727))))
(br 92
(br 158
(br 129
(k 7 12 0xcf45e428d2dcd312f89a3efd19e47d265596e47cd32dcfdaaa4445569504fa458f744ca0c9d322277516ea33f5db2b052cbd174388b55aec9d87ecbd0e49d565b8b78bb949391a4399e8b89722e1628d6ed7)
(br 138
(k 7 10 0x204632ec9f976519d4a503cd4e35d16a132bf40f7175291f35d0250526458a0bcd324d2468891f1af113283fb5c7988b6bc4e8245c45e7e49cd3899fa771ca6b9e6631ca42d176ba2d427d06b3dd4345e5615649bdca0abde63dc971e685abdae45c6f2657644d2b2ec57b5d168d)
(k 7 9 0x889431322250977170592862f2d1422ee2e28617270d747ca19393f23e96aed278bb9449cef559262ad6e0a79da4cb72ae224acab11f46aee2ef723e1af4b1af278584692b111275794b889f44cb5c3d95625e8bae8ed22e96574ed93a847694b2ec774cc7e26fd)))
(br 146
(br 118
(k 5 6 0x22c9728ca1aec55ca3959270da8d5dc0c938a3818a728d02e5)
(br 70
(k 6 9 0x1eeab0d78190b8dabc8f926216d75784b9771f2be3624c49c25177b85b9b449ad607290ee47d5e2bc7b9ac3bd0c49bee562acaf5d87f12685abdaf15)
(k 7 11 0x2dd468110b57946750e657a5435d06a50ee1ee5aa8e3e42d5e2aa358998f9ae772bc529322dd2303ae86f2dca7294ab1465292a610a36992740e1675969b43dd03418f740dae72849a06d31412d55f273a89f95ea5c245bc6c5bbdc35e6a5bc0e524ace514657b5e2a7d)))
(br 170
(br 129
(k 7 12 0x1f4ed1ae6d2222d6521f68ba12912d65a25eaba1d3735cb59a9434d6428d0da16b3745e5ad30574c3353e895957093ee5a39495a0ddab723e21cbb2ad1b1564c8874dddb139a88b3b62222cb525e7fa6642fd)
(br 132
(k 6 9 0x5d3f43b95e2ae3e6d0997e85ba545da065a4d07f34e761b55e8f88fa2e952065a6111a46d6e698fb11a5bc7d2e5348fcb69615e8d5dca44fe2652e3e16e9795976ed)
(k 7 10 0x1210955d8975b92b3ecbb69cb41275d7b8286965dbb5fa34c57bbcfd90c4c45cfb9687fa268b0faa7176ed7e83ec8d173f5ef110ef2de261a67796f139481f4c35d9a83ad155d8888733c26a9cfb043b4cb72c94f2ecdf1796913132678a3a1ccf968cf88d3dfb1b)))
(br 164
(br 150
(k 7 12 0x12945494974949b442df68f9d4455033fd09a18ff16b1b42c76c24d61468b2342da45f62ecab25c40922a38f8ff11747103768638acac8ab9542651560e72b0e63fb9457b5d2635c6ba85161fe2d63ee511f8baec84b5d2e4d116284d747e2e8494d16e5b42df695)
(k 7 13 0x2534d1ee3ee368491b44509a2a6a22c6b9fc3b9169104d959e6b58aa3429e2226829d2229f2b3cd42651168d1e6b58a8489e66ba8485a3e93ad652fd0a325c23e97a5bf45091f3eca14b94715116399460ce632356a50e12032a8516597ec9c458932aca33b8ab33833a850e5b8b720d2f039586b50c81bed7644c28c1947593a467f50c55caed))
(br 182
(br 143
(k 6 9 0x16a4685aa045a9de9b151da7eca4395da3956b3502ad465acd60684d041b48d20443a5612216951566d7d8859d44bb3d6b2d)
(br 149
(k 7 11 0x12d12796a070b2529a83ead6ca2527d1fa46b5d5e0fa6bcd60609a6b3ecd796c240833e9db033286b3ec579f56a0ef3b40c6babd1a3f424f4b76d6453cd79ba4729508fb2d48496a4d96c548a8a70de459aca1212d73ee5a4b5fb11)
(k 7 11 0x2228aa44f3039543278a824e4f1546d03948bb35c85a126d0e34f96bec24d03489e672872c6c489e7091cb15444fa46c88a528aa12910ed8ab948dbccd606f8d8fd88a528aa44f322ae5509031ee4b607110af40e530915e848a1216af45c55af37)))
(k 7 10 0x23efd49c3b6263b63f0314d7b9277e89a9f4fd3b6072911f7685ac7ced1ae9588d2563efd9488bbb412f2b2eddb23a2c2422684d2d5d3e92b3ccbb468b525457a3494a85fb211fa1425acacbb3f49a117031aeaf0af3391f5d897799351a11655cdc909474b3ec7b9f68fbcc5183fd175f508f342d5ed70ed5091a5a8af52d2329f5f7ecacfb15))))))
(br 98
(br 107
(k 7 12 0x23e819bc84a1c81adc1267f9dd3240c81c2481a2d1a13279bdc7da2f0305d9edfe7985b127289dd035b8f349c252aa314140c9492b79c252640c51c5491a164ade70946abc3188118df655d763cd5e3ecf345cfe518af21a8fa65417e915444496760f71f4cbfcf37b885a643fcb75a4b63fd0b368ff51c948a96efb1471781a941f68ba8d2181851c5c1cd264b9273f946fb22e2a49c9922dfaa1)
(br 87
(k 7 12 0x1458590b4acf37e9f43ea8b2503ea1a873ce362367d7ed0412baa92b46e82fd2830d43c244250e1ee632ac84a2a42636874189725e8da1d76425e6a5236819ee2170911f127253ac6e8e46c8dd1515067909467d28a19e42519bc93a8a8b1ee3fd0b2accf099588da1c1de4e425eeab121929da84bfd76454f70631dc6f95c25e68d25679887459daa1)
(br 82
(br 93
(k 6 9 0x10945c898e24182dbdd093f52b1f1ee4190245c873f52b111177b9178a8ab21e4e2549d21c8d849dc26a977f95703)
(k 7 11 0x12aa30ab93a4c3b64e46c8bd5c36c9da6870998d9a6444997b8b745e064dd1f1dd170fa25c774ca2f1b1324e5158bbdc5753d4c9373de4a76a2f039d847cb34109e8b8f746cef471ee40cda21ce611ab745c77518774bcac0da49166ba12e81c5d1f76d56128321245c3fa1e362731f10d455322567784cedeef3))
(br 127
(k 6 8 0xa11ee7e8899ee7d90a8c8489942546111a0bf64e28484937348faa37b89324aa31da849cc25525519f6072b0694c8874a834a347da129551834a342563e92a1d3abb)
(k 7 10 0x9dcac8b45d769d2ac22e95256636984ad479399d16a123e8189ca3e88bdc4e55533917035588b22249a07793cc3d93a4c893d052659519f40cf2b3ccbb558b316673518f31f50d10e79bf43cdfa39a8d2a3f43f88fa4e6759876c7d0324d467d4c84ec9395da449d04799265b9cc4ae4e8d91f5da1d3b09)))))
(br 134
(br 132
(br 74
(k 6 8 0x7f0feb32dc3fdfa6991f5b96c488fd5d85b21d4e1fcd3518a35b9dc5396e4390679830a8dae9306d799fe9391b3f9fa4d49da464acbb79ca51aaf)
(k 7 10 0x29491106489a446883529232d0fe264a57e8a32acb346c7c28cab4693245cf32ed4a48d2424d4e578830b62acf336a4c36a1d4a2d47f3f4538bba4c9d321fe93a82a714993c55225911a24469c4c69a9cee4942dd27abc4ca092279a9c7ba0d2635c559471320e3e2d47f49c94bf4458f355a355e7d))
(br 107
(k 6 8 0xaf0af3ea8c4996e57a445d95e2763b9f4fe1e69dbed1751a944692b2833b256f3578a0cec0fb3b46bfc95bcd4af70af95897a57413e8af4584ae9693a4caf17609549a8cb3a5c7d32fd)
(br 127
(k 7 10 0x127099a5bdc57932265ee2bc5ba8c5bbdc21d42d39c99c8b8a4d464e7e8a724e95d45ee44c28cca22d434929c8592fa5bbc858a12bddf398aa444891a2952715e8d7b81579696d0ea56984a94e87265fabb)
(br 137
(k 7 12 0x122a1057976294b250a1ccf1def330c6c4d5e63ccbb1e75d1a62dce54a27a94d754b4ac2dcab3f8b72ad4634cb7393ccfa22f2714b77ca522f7052cd4284fa52d04c212b49cbb53a943294e45a4448d1fae91fa5a4e7d9ebf4155421e6a1578772847e9463cd6a59528d32dc5bd2c48eaf2b14e3f4efab8a126a93505eef33e85b9dc9196e499f4a0a46505265916a46cef5389345a852315)
(k 7 9 0x45c5182cc5d7645da71521643915489761dca70e64bbbde71b1a6488b24acef5588fd44ef34e2e2d4a779bdc2363e42c5d9e68d039a9de6ef8d9352ac2d66af37babc0731b54ea59589522e558af1dd0ea55d8929dcef254458b714e873b8872bd2b49049b4cfd9e849d262a5912a778ab21c6f53a852327)))))
(br 80
(br 158
(br 107
(k 7 11 0x578b724e0663206b312785a2ea3a2c4c91606f2de4f157d89dc0d278b9272648aa06fb45c8b86985a2c9b4907d8a8b7818265fb2740e168b893a070b45cdc48dee33cb78192740e168ba543d8af28c52bdd034ca2e45c8ba175d51d1713)
(k 7 11 0xd30e53ce2af71ca48c0c7e9177291f0717d8ab4594f1504e6bb4945c2c558f6164a39be931748c9c12b7baad233ce2a2ae0626f1540c53891a79db2785abc699fa48cb742c3eb4e7224eed1ef171328b9547ba420ee990ee7d22dfb479583b95efd053bf47f5283194b3bbf4faf77987ea4e3f4eea70f6234b724c7b3b9f43f68e8b488909463f9167d15f3ea2e76c9c4594e76bf5cb13))
(br 164
(br 107
(k 6 12 0xf72524e91796c0c0632e8aa0e691a4e7718c8b38beeda0fefb22c9b1511314b94c2d3222b1312a26c2d16fd)
(br 137
(k 6 7 0x1324a51545a348a90e455229d12722e220b7afcacf38abf49390314afd14b159589bbf443c9d1511a32cd5caed)
(k 7 10 0x22f2d222fd2168ba22505fa9d1fa4b4fd5ba8f291de2d4fbac96e1749d2d65672c548a8fe40ce576821ce6ed22a91111455dae593a943ce363f4ed8892309a76aacf38a90324f2d3f44e66f153b616af2067689d888ed42d179684b5db1f24e4594f117e85b28c7688d51b941172d234fd32a462aff)))
(k 7 11 0x3dc69c5c77c6d030f747cef88a06af0fd2427e88b96cdc0c23ebf6072b88869cb62e4844b9ee81adc266964abf63eff13b7ba068bb5c1ee79bbc8d9ca94cd4fa51446cff35207291172bcfa4c91721468558752ae6e1ae6143c441f4eb217e84fe6ae540ddb13)))
(br 74
(br 158
(k 7 12 0x45c45dee18d0b45e0610f1742e4ea516e538a329d221fa72a3c819ca7ec7d4a4ec3f4b77b8b74e4e53f5471f1397bc447e9465bc0cfb130f324d117b849d274142d117e8cf45c52c2c3e90b16e4a8b9f6b781b5c7b8f339422e4e5dbf6268189394f6bc0e16af)
(br 146
(br 78
(k 5 8 0x1ee81887478b78fc4c5d94524692ff1225d8932dc5da1e5b090fe8596ed7)
(k 7 12 0x35c8f9aeaf15e2be8a40c932bce624ca324e7fabcb77b889c6d0916f03085abe362bd117bd145bb96da7d1214242ee1281b5d6624c49b5c6ba1235d26735187daec7bb5d4a42d212069d926395fe730bb8dc8c4ad262edfef757a34026d25663bd46731a640cd32da45fe23c5dbed1f5290b24e77a16b31fe186171f57867a17036b87129cb71b4d713435cc63fd0b43986132d))
(k 6 9 0xfb88d1494cd4246534d0ff35e6a9d1f633e363ee16048beda6ff35e2f2d0af458d7252af2953246d1349d4efd29a969fa4d431cb4931030eea36badc40d6e5da1d3b09)))
(br 56
(k 7 11 0x2ed09206d7176ab2427291e17672c846d8f8e51febb5990b6babc24cda1b436bec7d538ef42c7d1266d1162acbb8f8936ba355e912068f839a0cbb8487ba072b2128fa6a2be6946aedfe0eeb72ac93489030debb0e61b606b76ba7440d09358f740d1e8f89d2367ba4e1acfb819b5223fc8ba07430ab939177fbec968f749d2d36c7d760ee31a5c3baec85abc4ee2af713a18e5a5a52d36c0daea5)
(br 176
(k 7 10 0x2648fc4c819473fe4e85abc3de268487bc4d098f889a4e7fa660642d5e6710b5783196e69bdc9a9a65bc0e263dd0310b27c7e12830a793a062ae2624c55a355ee522aab8f79d8b327633cb7a5a8e3e234b70934696ea381893a4c8ac2d5ed7)
(br 32
(k 6 10 0xa329caf122244b5499b429ca57b9a62962234cf735d26226ab1aea52d60611b2b39477d5485b5d5e631093fd32126b53a88d728af1a65ba9d22294af28dae77)
(k 7 14 0x2de3e42cef57ce42751589a12831fe57b94216af28e7a11aa38a90b206b74eb5c34e06146e534c9da3f1b0a329cf647d6e47c338ff4b55827a9672cd526f70ab7b8915b899295a703898d31ca95bdc959cb037f89113f8f89734c278c695bdd2642cd32de0683848f74550946c3dd0672cd4455567fbbc40e56a3c2d5e15f0910b4b95f5190b57c54294478589d5bc0c3b95e1329dcd5267fbddaf79))))))))))
(br 105
(br 93
(br 127
(k 7 12 0xfb03dcdebd4e88754a3c4b883a350eb308d2946f2f42c8e2874dc340a92764b210ed5493b1347966f5037a7444d253daa47aa651e1eea54b9214bc7a9c51313a236232543b1442496c5d13a488b8c28716e4852d1ad0e4bc0c4396ebd928852f61a16f13435ea950838a7a364b213dd2e2428ac4c8192f968c546c9496c1d0eb9)
(k 7 11 0x8729425e8da1d2221d4b0d10e9529a9684d07f4be5a5d9eae412a62a1a5ccbd0e434c52e55707081c4d0947848a9d091522949153c4e1a0ef0d22e1dca748c4c43c2481a952a2541da912a49d898874aa3deab714e4251e41d1716e47c4d094a89b14e9109729e76a54261a29493a263f61287628ab11724b0314f1197a1c8486d8b92f889bd72f7))
(br 72
(br 92
(k 7 11 0x14e6d0db250ba29cdb551ea554fd888679ac31bec7791b4459e445fe2162f5596d4433c96bbd5651884d7451e134d10e51cb54e75126678fb5b85bd34fd958fd20f2d3bc89ada92b3e8e16e1759e77c4c44d0a175421425d4bc5d03aaca42843e8bb17539171fc57d2f889bdee2067d10aa720e8b9bd6e44c3e90b1708b5587d53c45de0bb550a72e9646b06b4694ea1103889f59f3d)
(br 80
(br 119
(k 6 10 0x11653c448bcb488bf48b9567e97a44453c4c42bfcea948ff23694c4ddb55048eba9d3b62622c4ea9c5064e2ae42ed88bd422ca7949db0d)
(k 7 11 0x9d9cc6c12a8544d6e4bc5d0712ef722629e4e1fa9ec4c94c35ee27b1383a3c7e8fb45e5a485137a8753b6aa3b61aff13a2f65212b1722f273fe5a45c8ba42ff0bd94894c0ddb13aa853c2c29e731721629e2f271da4e54f139e90b44c9ca4229c539db1393c45eacf))
(br 74
(k 6 8 0x17b177787725dfe06f9386f8baf59ea30ef9c887272cf3b90a33deaa70fe24e7724ef5252855389c9dc9c86f93af48dbd44391e242f537c0d3ab7)
(br 122
(k 7 10 0x12544d1ea304dbfd460ed47c9c93c351355bbc24eef88a0685a2623cff25693bbd0942c1f64f1351b3c20685a269d43adc908638d90d3ec8f9390924e96c2c1de8e40c4d9e11e2acfb1312746d2f43c35dea7)
(k 7 11 0x5eaac67a8c3bca376a6c49e2249a9c40d27558f74d893a1cf7539c43dc875294641c898e2f722693bbd563bcf722e7fa8c7b9073dc9749ddeab4d857e732716f1308146e2e8388d9956927b2d9388bbac42ced2777a1c8b8599388777a8c95875a775f938ab4b8631559da1c9ca4eab77bdd4f0d)))))
(br 65
(br 103
(k 7 10 0x18a50a8ca722a17b155194e7d17a4554253a6c28cfa28e1a62c245a8869a486af4859378983ece62ea15188ba26a110f0d53bac25f117d89ccae168182d7399ba8c50adc9087d28672a789bd4485293f60e4860613d50c862e26e262d4428c2b722aa70fb1ae9e3e93d1f72d2ea5e564444be43031034a8a125d0390c5c4f42ed74fd53c4eaab9)
(br 91
(k 6 9 0x11152c343ea5422e7d237553fa843e8f786840d4a43d7d4f4ac242147737824ca1a7bdc3e9f650cbe564ac89cbc42450d3e367dc5eaab90a73eced8d8fb48606f5)
(k 7 11 0x14a175728998c4853d5c921759bc2e452c34a197a1c10ea153a1224c27a84fb25d7307047ced2614f1110e53c344450343ae4eb9789709ea1b2f52a9d2b0f69da6c2854653bae2ef711517a50c6c29e36f5222eb054c4d1b4d87bc4450c6c7bc354f3b4387ba5c21d4e143210f7394dc4c1bca3a727b51843c34a153bae2eef)))
(br 149
(br 103
(br 92
(k 6 11 0x45c851145542425525aa4c8989924c8d35aac36a26236932e9131139e9650ea718a314fa99862c0e4297)
(k 7 11 0xa10ed50a8c1464b16d4550a9c4454e40d5627311519f48691328c89c34fa28d8b091525082ca856e4348ba5449b1444d0d1f682768678ba85462543ea261a47d88a84848fb0d53bac2268513a44cfac55582ca74c507d8992786a554642c77c4493c343b869478a343c4d42226850a0c4e4e7d0858888589913849d54ef5))
(br 119
(k 7 9 0x1724b831ae437a954f170f517317518f5173170b73b22244cb92962e3ac96a725b9d9654e871423b511628a7284c53e888c9c50c554a23ca721c9749c93c4dea21c96c5ca4a5b1527a96c44428879696572ab)
(k 7 13 0x1463ad2a6f4bc89a2e12a50bac40d0d4a942f522a819fab99784397b0b0bd85cfc4a8612750f5f0d616a631135093a6baf97a3d46b55a3c1849d4385e9bd2b1708f8185ea54a175881cf5721f676ce5217acbcb2b714e29d262e55624c4997a9528449ae56e1d65ca4cab21ab79f8eb206b99790d3ac5b85b9f4a555c4c0ea8d9298a2ac505273b86c251ef7)))
(br 156
(br 51
(br 122
(k 6 8 0x5092b2f0954796e06186a55462f49544d42ff2265198a28d2a3ed0b0fb135382e8fb1350b3c91a1a19ea329e26ef)
(k 7 11 0x146538ef59a64408ab2cc9b29c7bc250a3acbd14e2d67629e225ecccfb0d01f62eeb44e7a3fd1744d09a48fb1f50986a540ef2dd0f0d16e21dde4cd9e7d8985bd3c5bcbc45e7a8690d1f626cf22688a1aef7591744c4557b49077a92a30fa43cce2b0d7fa844bd4610b0d2267d55851badde28d0914245d1355bad9ec5))
(k 7 11 0x2d45ea8c21ca37facc849da37926a710b17b1725a5ec954975a124b4bd525fe9522e4f54e33ca73e91725b491175387d45d9f3d75896bbc7dd25fea10cf848ab0a32862eef14650b3dd6c5095445135191124b2159828cab7694f111235594f137790b44cc512aa32224b61689a9c29cef88893a8ca789a859ef5))
(k 7 12 0x96a42ff096ae5fe13d88a5ab9285de28c90a5479146938f590851c5dd6ef59a1c2261f52792bfd468f12a7a92712b2d0c59b9eb211461ea9da172159c95fe9716a4854242450c449290796c6c4b60f215c8954252e226a1226c525546cf049a54e6438878988727e931bd721726f8b89d91744dd6877783ec5c50c448891741e42b93d4214778d8399648575c4c3e9135c9137ac259ea7))))))
(br 125
(br 81
(br 107
(k 6 11 0x93cf4889ea509fc1fe2a49e1a4268e4365e932564b4f5939171025292629493629425ccfe2af3086a1327af8eb0f7278b90d05f75a4f1797adc11b25848b93150d4962aff)
(br 91
(k 7 12 0x8dbd49e8feeb09d2ec84a2a92892c0ca13d6721dca786a46bf2709cc6dea0a4c6d23392ee4e273170959cc45d72f2064b446a5a2547da697c2349da688d1b4359f6529b8490b14a5ccac4a4ba0ee50d7d0b9ca44bb93c7c52c86965099590d4245097315488c5212955d88bc945cc55caff)
(k 6 8 0x6f28522285732709b49cdef50fe57cafcf47f49cdeeb21a5664a4352a2ec5dc24e54b92525b1113654c34e512d5ca4a86c24928bb86c554eff)))
(br 74
(br 91
(br 117
(k 7 11 0x12f9e89e93b2f25aff3182f8de1be472f3fd7a2574f4e59f1111a7fc245244db3c429fe5a25a9ca065e176286734f19e379874505f1fc35cc68f4284f4d8810f74737c9e7b1710a1ff2719e7fce4ce4e4a8a53273fd2223d1710a5ebfd7606fa7cac31ccd1729a4e46f7ac9daf0d)
(k 7 10 0x14994c9d0709b2965a93c5c419ae3d52d2364e20c914b896bfd2747c8fa0c535fe8f8fe8d5dc247292947ccf488f530c4b6524ea445c986e53f84ea448fc2445cfe1fe3ec31173fa3ef55dc6c09196ca54d8f8969742af4d33e3f397a81b536bb14a5cb949e87da692f36ce49e9764ea464e23c8bb3daf03))
(br 103
(k 5 7 0x9730c6bc0c22e9b5c8d754888a2e8da6c86aa54eeb)
(br 107
(k 6 10 0x295771704686d378fe932864f0b09b91a5e24e1a29c4bcde9b8bbac26e2f0303d52e1ff2d3fb0d520c649cea79cb491a4e247277a92786d9d4f09)
(k 7 11 0x1e7092e479aec5149125b5914349e5a86c252ec3052e5ae54b8eb12ee5598a9234928c549e12975dbfc618a14964e12f96a4a86c9c3f8f397bd6364f4a124e6f7592d0a54964ee50c33ce5b09839271272ee5b254340e72d92b9484a222f64a1ec6786badfea7))))
(br 151
(k 7 10 0x2856e53c9cff16e53942d724e6b96eb924e545ea29d9e43472ae49cbd56f1b0672acf56789109b24cbb275bc0c314a92ad170b909e834dc459e2d69b04d4dc45ae2044b5365d1371b1ea27a76d25425cc456eeb)
(br 60
(k 7 11 0x23d76ff216868c528479a962ad70eb46c6bc5435cebb69eb2d50b3c3450d495224951f6183fc55036b8394914b977157f92512b7fa4f0d75adc10b47b964e6182069b5d83fa85ca26c5ea06d12063fa8523270e249c38a8b5f1399b8e34f8bbad6e15286a22272ab2dca98bbad9e12e7d1d681b145f18a3e9fc7a98aa910626897618eb4559ea10a1938a526d7623c20d42cf8193775addaf3d)
(k 6 11 0x40cbb30c136bb3964e57dd6b706f93a067592e30cfe30d5230d764544e9fc88bad6ed720623ea12a5d6cf)))))
(br 90
(br 92
(br 123
(k 7 10 0x4dc940c6935789bdb556252938ab4bb94fe455de7d1362bc619569728c578fe933ed343f92b3b849d1d2b3cc79c7c3a903949e75557a3425cfa40897aa863156a596d919de522ac55cdc919572b3ce2afd)
(br 81
(k 5 9 0x7f408fd3943f9d5fea71e65587d49849c7d254ac757f842cde55cacf393abc2ae56455e6ef)
(br 137
(k 7 11 0x2ac939fa4ac1ddd681d5556cf276456924d4ef3f6aa24cfa3bd4d1d68da2a93bb490a2afd50a9c26e6b6795620c6b07593a6a7ea4e8e0fb4d22afd958ff127a5a4c3eaadca534fd26a939fa7d79846cee8d053a4cfa469db353bc90bf6aaaf)
(k 7 13 0x8a956cf24e1ce36a711b798a2c2e522170710b2cd264dc7e5a1377ea4f031fa95c5415e6e93c2cd6af25624eaec7c8fa06cf3fd071e6ef1073fd2e67bf6960ef5594e3fc932ad5e67bf66e29c46b3c25b0b3aabc18d9e6b928cf424679514b9df1715e4ace54bbfc578fd67c0eab21))))
(br 104
(br 123
(k 7 10 0x869fb3b26ceb0c63f5269124e126917e9df2b21a5290d4dbcc4d9fe12f4d8319f66a48d157ea0c46d361f50d939157ea4425e833ea4e455fb2b49abc52e124a6264945ec5444d3649e36a5ca52215e9717a2bcb72307d0faaf49894a9aaf41d2e56b7)
(br 137
(k 7 10 0x1dc286963ae6e24c91558830ab93a961fe6e7d51b3c26c777f841a459e26c915589a9fa3f60e25647939f4a3a4e9b49abc7e9398a87f9df153f5425061aa72368183ec543bd378aa06839c81ad0d57a0c40d4628c678b2af499f4454cf19e4dcc6af41a865640c8d8bd47c175267db18a795c5522b7)
(k 7 10 0x24e758eb55b3c7fadc9292581883244499d6361feeb868771ff3749c3ea5641922b78aabc1e69b19e4956e53a464e1171540dfe4349687592c0c3abf48fa6e4de7295c555e3bc7e93785abc42d5e47d56cf75cbc0811f6171f8491726f0b3bdd619f09117538ef67bac1f5563f5265babe5623685abc40d9f091177790b21677c5d9eeb4192707d67c25e6a3)))
(br 80
(br 134
(k 6 10 0x127859fe79abc75adc7f89193cbc939fe4ac67a0dd6a30a733cb78d895a52b716ecf7583fd2731abccf29ca5a56b78ac4ca48b79492904d9df6348c5682f7)
(br 170
(k 6 11 0x3f4f71fa7b8b781c7c16f2d3b55e51a5e30d297bc6c3bdd61deeb519ef170b73f4ef618fd3bdff21029cf7318af33e527d3b66a485de4a440cc74d09194af48d8914d606ed5b94b485fb13)
(k 7 11 0x3cc9a76abc42d86cf25249e2ab70ef93893cb472bb4fd578cf252b775cbc5b876c2c6796f155791b0ef33cb796a530b45dd6a311b7ea6a2bc779e6c38abdc9a8ed2f65229c798f749d86af17a9c891bbe56b7093236b748b3e2b13)))
(br 134
(br 123
(k 6 8 0xc3294ee830ee910c24b8f38a9f426c48936f38a964959fe20d6e2bc9124e89cad56495133bc559865ba0d374b)
(k 7 11 0xef1deb31d6b70ef758ff49e2a454b2af10b46cfd578af7f85794e9193cbc9399e3ad6e2dc8b49c77a72eb558910efab8fda396e939655e13993956ef28e2464eaf2aa45672b74d9152bd2712791bad4f13136758818490919eeb41867c25e63cc831fe3cdde5bd2cfa3aca72561bcff4d87d53c54b2a3))
(br 123
(k 6 9 0x24c40caf2f65672adc5b9de22aef958eb44d2772aacaa84996f15489ca9b097aa8b722e8abbe562f5caa7)
(k 7 10 0x3bc819278aabc2be1645536b722a75883a4eaf2de072f1566184bacdfe77827a756e5385e6167512b938b777c555f2107f40ceb5b8b71d681905563bd471cb0749ca595675add5e156ef12755926af22a4eadd363ac4153c4c0eb2781a2e455fe1565919e5ba0e2616e67c24eb0ce3a9caff0ea8aabe6e24d273bc89a4ecf2de96a3))))))
(br 85
(br 145
(br 123
(br 98
(k 6 9 0x1170fb131369bc24425369e9214dcfa4ece45ca260fa8f25e1244c46c255f2b1d65c841a355ebb2268483e91b1544c46c255ef3)
(br 92
(k 6 10 0x3cc42d54728798af95c56da7d2562136d3ce2a92917426aa8d03be43550dea1428a13f83ba651a122af1fc799dcfb3d11f799ca426562272b15ef33967a18711426aafd)
(k 7 9 0x4790957cac4895f2dd3522675bbe7242513212af9584ba2a9b729f457848987155e93a3ad1322f2715f2b0bd89bcc93a0e8b91789b967a45ca73bca2a22af14e4f4ef8bbac779fac311a1fc915e8ef2bc429fcfa29cc37ec4eaaa1)))
(br 60
(k 6 9 0xe525c72a264344ddcaa1315d6b70689eaf393896a43172dc4464e23e2e3b96f3975bbc314d18f91f28aef9c85bbbe5624ea124ec5798ef41c62c4c6289768cac93bcdfa0ce4e4ef1f0b79cbbdd6af)
(k 7 12 0x2aa3cd2b469fa2aab913d3e9daa172abc4895e538fd47aec2ed6e1f44e4ef1f578a724457555284fb3977bac1e727085284919cbadde0a748bac46922bb5b8fd55c9ccdc3badc798ed72c9d5e49c5b8831d5deeb2bc4255ec524e3acbb8b9390da9177bd6424f1764252e1cb272ed6e09779c9dde13354922fd0a1345098fa4e77ce41a2fd8fa4e83aec8f9df2b1272929ec1d42227275cb955e6b)))
(br 150
(br 134
(k 6 9 0x68adca73bd232720e778d193bf42de3e20e0e51c248fa4e49d177791747c48bbd0e19f1f19f2745c50bbd46eb)
(br 122
(k 6 10 0x9298676ce427248bb63e47c28e3eed5b8b767c0c28e4e3b44db3c4890a5c8e24eade3f090ed438a123d462ec75a06959e65da1c328ef3693aa3238ef176b71de7921e9f17)
(br 92
(k 6 10 0x33c6792e5bc5c5792e61c7caaa56ef050abe4e1fcbb2de2e25c4babe3e47c5088559b960e49d2b77a1c5096e49d0367897abc2be56b78f9272bdde6b23e3a893994489b56e245dea3)
(br 104
(k 6 10 0x7f2be172709157cbc12eb73bd222f55e22a91618cf3bdd6791032ecaf93a2e244bb42452abe3e40cf31da4251a4eaee0e12279c9c48a72eb77a1c106eb6786d24e8fa955e22b273addea3)
(k 7 14 0x2dc8abbca722e77cac2bceb4256e53aec4bc76a2e8388b3b55e1fd4e1e71577a1c8b91777a8e4e42c872bd8614e4e58676c2d177588fc0c4ed5e61c1c09197946ef75c5eaa16e116916794f2712f42d3b8388b3b64eaf0b78185bbb467a9e168bbac678cf7591f49d0757b0e7aa1)))))
(br 155
(br 123
(k 7 12 0x47c425119a857607552bf390dee54d9f4425fa46846c5511b392b1de455ca79a9479a4d113e8f38f8469fb0911a7ec46aab91451e7278383ccfa7f1faa503ebcce53f95f35898e50fe93172939866f0e59ea962a3bc30e7b390633f4a7bbcfa539875514eaab9622a10a79f446c96222948d8490925ea50593ec467208357a5ea52126f95913425e6c5)
(br 156
(k 7 10 0x10b45c75c7c2cd6f031137589790eb7818eb53bd41da79618b78989d8491f0831f522b78184dabc3b5223b4facf23eef75b4440c33c9ceb29440cb29d5b90908541bad9e3b41b506a5116849da8511340eaaa09f42dced81a2a7957b14758a50a54464e7d578c344ce53ad9e445de22aaf07d579471349c9e9ea2be27032161f6268bbad6ea1)
(br 167
(k 7 10 0x50c9d0920f0320e7790b2071118b153cd2c24b071d7177284960eaf81845d42e58acf47591181cbc5b8729fd9e14315213550c5848c58acac4453550b955f1314241d173bd03aa8ef9592716eb926a93a85cb21)
(br 35
(k 7 11 0x3463e8ba27090858ba26eb12f578975bc0c4fd4b898a323e89abe1215e67c4dd61470944c89a42af94b97abe06830a3679de2943bd467d0fd5290a294fa46b1488a4244e2a0eb277ea855f2b3cc578939d6cf121938ed89abd422dc83890a864e89abd72e5)
(k 7 13 0x94a8c8acf42e4359dea1aac84578ef438af15e77bf509518ef90cac8a9179091722f215cb942bc85c9dfa20eaf8184891775adc939d6cf22a256fd9eabcf249c8bbac3b4d12be4e1df27888ed3463efd23e57c0c0a576a855e2dddf1543849da292c2c93c4475c5c93c55463ac48c9c3aeaaa13147991741d039e8651b49da4e7d7eae481bd64365)))))
(br 123
(br 92
(k 5 9 0x1d47f0b7a69b48f92b3cc9ea0ee59389925d8a4ace55b92b779f4579de4c8af1dcfa8d)
(br 98
(k 6 9 0x1dca12ec44477a86262a44e91a7784a1c4e942212774191f79a6c1b4778fa227d04d276772850620c9d9dc3bc7d76a52b2849422ec83528fa12b31985091f51aaf)
(k 7 10 0x14a48a3caa8b697b1f9c91340e561d69dde5ca7d1864da121dcbb5292216e455de9116e4d9dea52c9092945797a49a44e222a91106488b3394ac49bccfb0d1137e88fa4e918a88fc451717a3e9fb13aa91349c799ca5525622677798eb49dca7d25672a940df2735986919e8f326a9590612713799f41e47f41a949c8ef8aa461aa1)))
(br 119
(k 6 9 0x1174bc5ec9c0b7579f45baf6273912f47d72579358993d93bcc9594b4362624489bce4efd22e43452aa62622f2152d274881f5ea68c7d170a15e9112dcfb1309189c3672eb)
(br 131
(k 5 8 0x42484a270310d57bcc31481b44d60eec543486bf4245a25cc0d0ebb12149d4248572e5)
(br 139
(k 6 10 0x24e870f23d546cf1ea9703fd750ea50b9a893644e4e2447aa1a791221fcc53ea8d9f111ca5953d424f544e06244e5759093d423d769ec9c9ea1aeb21a9cc4eba424b93d52eb7)
(br 143
(k 7 12 0x227154244e5d63ad09ab9dc869762cf0d44e722a4aeb16123145291abb3ce2a1425caa45ca36068712281a122e642971139c9099583eae5e727057c0c9cbacee24a2747d89ce64e2e47522a914bb3c345764ac92ce45d946f51769cc4e0640d394acbb2967a92b5c9ac5ca8e12b7)
(k 7 12 0xf503e91a672455e5d90d7e9d61f53981c4c75a127a9723f5333ac4e56f0314e4ad3922a9ca456f3f89b3c53a4a33e22848e54ad391727aa7a11f2192abc245ea689422566b5cb3e062ed3927a9593d7986b18abb4acf3a7a72af0af28e569cb3e2727)))))))))
(br 80
(br 145
(br 87
(br 121
(k 6 9 0x2765b9abdd2115d2d9ca1367d1168d90c4d0d24e35d273bcf222c5b8984ca6c4f4fa4696dee24f3d90c54242ef3de76938455329b22e26fd)
(br 76
(k 5 8 0x42cfd115b68ce42e7b391ee455fb2b13d3590b3f47ebdd7222c3b4d6638992ae5216d7)
(k 7 12 0x8b1caed3fc9ca2ac307d3462235d2b8aadc22b379c8fd959133ddca6b83b692e522ad74693d2371527a86ccc959aed15b98c488ed728ed468831f47e9dea561cec9591a41c48c9c41bdcde20c7e88da464e6f1de8590b3f522a561841e8a3de26830fa6191368a456e20e6f1d6b76bca41af3d3fcfa44dda3dc95378aac1d1549c8abbc95c2c3ad0b9ea56aabf58675)))
(br 91
(br 139
(k 6 10 0x4dc85330e54dc9c939ea3d6431b24e7f89e9ee26244e54dbdc479211ae9cc4c7913b493992d2726713a911399ea5a272909be8e44ebad7394f6244d739536eb)
(k 7 10 0x914ac6bc54e524e619393965f1b222868d789bac489caf711b3dd063fceb9ca564f49e9f5ca1fceb6b98c7b9d653c8d9eec344d0612b4f2367bb0d271ef13226869deeb489133adaf291ae244d73964e3d63644cff7b9492be7d21a77ccc3387f6ba9dd6bd))
(br 83
(k 7 10 0x1134acd71557fbf43fdfb330e625c952726bc4cf685917270c33d64230c9c9e6f54ac6c8ba4e7f8f50eb5577820ddec324c9e2a413e16d721aff1862232b4e4f6ef4a8d721a7ea8a4feaa95a72ef89bac9398695861bf5391fe7e9df2b0638a89e98e6ad72d8ef49c3f9df1315577b0c95bfc7f8bd3fb5cf61864e52b3dbbc88cf41d4bdaabf5d6f7)
(k 7 10 0x93bcc778e57fa5c458bd3f5ee7587ea2ceb4784abf5213fc47d063a922555faf74bb0c4d848a429b1214d9fe4e1f53d10b9e93d90c552e0de618afcf41347f9eaf6221bc5eb445eb0e2a9b7b8d1037cf57b1145dd6d7))))
(br 155
(br 123
(k 7 10 0x13b3d9d71f1268aa227f132ff13d17a6f272a29fad1888979f47fb462a9b0d67593522ad120e8da2aa5106729a3119d88d07588a2afd7fabc9aa224992b26a4ec937ec6e5e46de61ec3f4f711455fea71273be222525b2766a13557c4d119e84d9de9135e2ac3)
(br 156
(br 117
(k 6 11 0x2268b9de5b92f24cb7949f47aa52bd093b3c53ade2619e539ae6f0556ba4c6ba94b7858679746794e6f29453c7a52ade2f3d0af1279ea9c9eb0c9eada33c87ac94ad18585bcf62f2d)
(k 7 11 0x22f6522e89cf416e52cf61625caf618c30c3459471715f0b6b885abc49b3c30c6b57946b789913266a311399b45ff1507543885c7c8ba166f0a325e2a21c7b28d3aff6b84dbfc51c2d5e23e18d5e7fccc24616136af8991f146af6b9fed11ff175bc0c09b3147d51b3c33d4620cfeb7898b7155aca424852ecf619155554d085a45872d57861abc61addeb1b))
(br 46
(br 107
(k 7 10 0x22e4e4bd5f0b1fe3fc4f5195f132525741bccf2bda32d8585bc8427a5f2d8bbac2971f94845c4d114a5fa3450b1a31145e5a16e6f3fcaf90c0c3786f3fd66345172bf5d5b867a173d4b831a6ccf14e20da30b5786f2bccf0af8592f8b99f5d1fe971fec345843acc1373b43b44439268b13b8f99e7f9ed4715)
(br 121
(k 3 4 0x19f2d484fd)
(br 72
(k 7 12 0x11b3acde455fea723e2071f3bd2f8d8eb8b8b898cbd45e4249ceb9489eaf451b462ab712e909279681064f8bcb4a1a4e41c85d64a493cf444d47498ab3c42cb781825eaaed48418cea16f5576cb6363fcb713d555da47d0b94a1dfa22d3d252a0a922dcc39eb462aaf)
(k 7 11 0x42d5f0319e1fb211fa85cb55f1b0a3779216791753897a368757bac578b725c909fa4589eaf8d8cf2bdd616eaf81857c4c4859e29cef8bbac3f54e0c6975b8768c33b2dc5bb0d5f1b242898fd236b757c0eaa8312e77825dfaff538eb10ea322a242ff819177599c8aa3681a0d6e30c61c6c90bad9e27b210a3b68c39ec5428e2a28e220eacf8dcb47f8de42d2f06b3abfd0e1f4d15bbf55f2b))))
(br 167
(br 144
(k 7 10 0x40c57c6c57bac2be363bdd68188bbac6196f1b40eaa8316e2ddea11aef16efdaaa44538c35788aa2caf25d9e1fa972bd6f2b1fe49d4e5799e12e7fa2e9b46ceb5bb943f5fe3ae2e314fd45caf3fe06d7)
(k 7 12 0x16e43c6c1df1b40e5b1106bbf6528d9452ab2d16e67b940feff5bbf62216ea50ce5bb4485ca45bbf51b1fe21cbd4a56e2459e4edae798ad2c7ea52888e55c5038a90325aeb8bcf47e88b52e2a818a733cb714e6796e7f1227eabe3616f1775cbc22a7ea2ceb5396e3951b122eb67883a5ee515c3f54a0c66b76a1c8ab0c3962220c6b06b7298ddacf031c54fd41add5f13))
(br 35
(br 107
(k 7 10 0x8accc455ff033ac3452985a2e3f49ec0e222168bcf62a790b78b899bf5038883db3d178aa8c5b95e729d6256a31ec9394657a2c858f645c45fa4ad0b1467b25e7f9868b8ac4c28c5b959033d8f33fc51c5c578fd7fc0d364bcaf3fd1644c5bc5dd721)
(br 114
(k 6 10 0x99c850eff226758877fa9c242977f9d6b713d3b5363b4a3898a5a5dfe45d2175b3c44c4c9ac4b4fda98c6877f84ccd6ff3ad6e4443e8eb26c6b76c4d9e4b4538a5a1d1376d245393276cf616af)
(br 121
(k 3 3 0x48493cb4fd)
(br 149
(k 6 8 0x28e2675adc3ad86ef206266fd88887968c590bfc938c38d88ac4c48c9d4646dd6cf2068da8a4f6421872716f138a9151871b96897bfc68addfaaf)
(k 7 10 0x12eff44c5bc0c33e26186b73be2eeb0af30cea0efaccb5db1b117485132be061ea8984d184268c26357adc57b0e3633c53c5dd6832267f95e2dcff1fe85abe0604f48adc61a26cf10e10e1ad9eed4890b33cc33aabe360af33e3628e2f2d18a33c4399e619d55e3bccf41c85d747)))))
(br 178
(k 7 12 0x297110d78f888bfcd7a5bf48bbac76a5a33e2233c245daaf15ec3a5c6c8d851b3c75adcafa58579d6b742876adc629eb1b1fefd4bc846795e395fe28dae90c5483876857c9dfa75c2c75c5c769fa5565b1b0d7b086bbf693154392d4a496c6d175181eb1b4bc5c7fa4f074564231)
(k 7 12 0x47d291ca345af1512914e57bf61623ed733e2a1d6a78ba0e2bc8ab3cd73d1fe4a6164d6368ba8c46cfdaa8b733e2a3fccf2be5628caf26aa7728438f63fcaf45bf445c55af1328a729ae29c89a2ed7186af22683b3e7a0c52de2eeb5141f56f133feaa3fcb7244769fe7535deb21)))))))
(br 134
(k 7 10 0x99b0c29d23271461c461bbca748bfc3455e47c12f3d48c1d8604a94f3d61a464e7fbf47788d2955e52d8622a91938ef7ac6c49d4e5b89ebd4ce0ff3bd0eaf2dc57d279ea9d2230d17186ef1de85b3d06eb)
(br 122
(k 6 9 0xd750d1f2167785d998a72dcd7af851bbd07171da33cd79089b2dc7f99e6bccc21ccf5c8b741bb63e2dc2dd2a2dd06d78bc0c49d5e12f41bb56e7785bd3e2f1b)
(br 158
(br 139
(k 6 8 0x5144da173b0d7858a79bca7d7d6eeb1d66b92b0feeb5b83b4a575a9c8e14e911fca314e97bacde244e53cd2f27)
(br 131
(k 5 8 0x51d3b216af23ec349c458970df2761b5c6b90b90829ddb0b93b945796e2e59e1366f22daf03)
(k 7 11 0x16e678cf4bdae49d861463f9334db5c53c9de7150afc9d6e234b91215bbac519d72767868c7d3b099c7c8fd1cde12b1f68adc9394f23527458518b6b768b3daf030c33ac2f42eb45224bdca9cc9d6e47c488e5768238bafd6184aa45a22941cdfa519bd4f275792713f57a4e0df2775a9c2de4e4e48729d2775b4475b0d9e20c75a4ea707f9392747c3795f4775b4411efd93b0daf0b)))
(br 164
(br 138
(k 6 8 0x3bd273fcd71ae136c38f893bcdde30c61bbc5b8ff2735cffa5a1c45e5622d1729de623ecf3cd176b84da5c9cbbdfea3)
(k 7 12 0x7f16cfd26c7f83abfd5e13651bfdae6796e4aceb19e5bb5da233d270b951bfc67baddb030d79494e13b2719e779aeeb6889752c8fbad8620628dcaff3ac0e6872bc39a9dcb2776c2c216799bcc31a261ade3e0a393c0d9e3cc68c2dde14f0b24eb7296cf0ea4a49d48867a4475acb0e0f1b1860df2f28e4e3fcd728e0642cb707551bbdd717))
(br 170
(k 7 12 0x3fc0d1a3b5c3ad863ad4eff15e0b721d874b75bbe57111d65c875b3c97adddf1b45c33c67bac5b9daff0fd2dda2d7818d71ae4dc0c2736377bae2f1f0af47d177294b13645b5caf30e4208748506294914ab5e0607694e879dabc488b75648fa9f2141b0e3707)
(k 7 10 0x42d1b19e4394642c67c6d15378b73fc22e9ecf236c3a5cac3f4eb61c7c1d66ba8c8dc1d4e3adde1ae778b73be368bcac758eb2165bc0daf1f4a85bc6cf315e454c30832eabceb678eb15f0b455ae18667bad0b46d1577caedad1))))))))
(br 75
(br 145
(br 123
(br 126
(k 6 8 0x2bc14a4ac24995db149b8bba1857c26568f85d9e7159e861c4509aaae45385cc7d7622a912eca0a7aaa9d55ed1)
(br 78
(k 5 7 0x959e67d2dc4a9a2c32768f8b730d2a23ec368837a6d8abb077389094a86f6285dc2428c55a2d7)
(k 7 10 0x316aab903ad54f315e5cb5cb6d10753b9ca1ddaf251116b972444b95396e4946bcdd2b1ca2dca25b075928798aa455f6d122728629a29b23e7fae576494d12a4b96b818dae8aae46b976c50715d86b9c4c50eeb9254b72557a345c98657dae2344c9e6914855e2ec29dae7f23c79abe7649c5dcee2e2bcd71873b0d73794e47d869b11f61aee0e2ecaf30ca38d1315773b07bafb5e233d)))
(br 144
(k 6 8 0x21683abc5d8bb20e779d55e6bb141e65da36c23fc2dd2279bbeaa45d070de9fb5cef20e79abe7ab91fe237551de59bcca1aee2ef5)
(br 74
(br 126
(k 6 10 0x86a9cc30b71bc47b0e0e7785dc35ff2d1df1117284884ca56e3450925aff5d93b1d52961c7c5da761770d948ea435e618c753ceb24ad0b3ce7aaf)
(k 7 11 0x7a94986c5c21a9137c1c79bbc4951a2dc77a0eb3968f386abc2928da29072dcd71eb414e8839af355042ecd762d24949e74b8686bcac6bbd46ba3ed11273ad24938d72bc5bab95535e6627e7f20f694cd776710b8fa0e23e83aedfe4a56e30c57929599bdaf4b96c242364a03ac2d8749107a5c965a49cd724aaf45c6b95e93c1e7ae5))
(k 6 11 0x1725d8b95b89357bf43bd275787b1bcf36bc5461879ccc68a455e2cdae728c318a68abdfa1230d09157c1c79922ef1e68f848abdde2edfe3ccaf2a4d10de79acdaf1539459bf69679))))
(br 92
(br 107
(k 6 8 0xc314ba3ad709057ced262a59f032764ed870722a4a94630d15a584d90bfc4950e30d259086142452b0d2b0b)
(k 7 12 0xa32ece50cf8d872977217f877c84a38bd540ba872dd5e2dd0b778b705daaa444ad2557b941ec6395a4abb7f8830de769a291679ac8b99e255460d1439ac93578870ba1955229e614aadc4ab3c2e92ac34189310e6892ab70d61da6517536cf30d2221c21ca35491753d2ab714f3fd2a90b0dca08728d024abfc4a9172e94ac35dc7c8fa2e21c0fe615ba54839fe857283f8df171210baa34092146bfd76b3))
(br 104
(k 6 10 0x2556ebb3cc2559e5384aa6d6e9116ea528a4894a46c7ec7d2aaf0b34289d4388fbf52ac311a4e835c1d1715e5b8c32dd771f4a867a35470921212a24d47098f8878383f55e51a4c51b3e06d7)
(br 74
(br 134
(k 7 11 0xa53d457a44244f58b893a3e57a4587671e65d830e0e8f8617faecf309dc1d8621dfe2be1679b5d4a29cd73fc619dc4398610f4f9eabd22fd0b78b9fe252b709b28ebb6196f070bb5bc5ece252b741c83bcc0fd5d9ae61bcbfe9709)
(br 164
(k 6 9 0x4d9bccf2dc939fe79987071ae938af40e4a33d270bae561c2c7f8b37ac5c5d92247d4a1228fb3d5e7a9675643a9cab361c6c47cf345c5391f57c2c5995e51bfcea186b322e3f5febb11f5dadd3b09)
(k 7 12 0x5dc7d87070b3579796b857accacc7c9394ad761c2c52c5c45e4e33daf030c349c9b47e2e21cff2de0e16c52ce64d0e6af858c309185abe36123270d6598bb8f89190bfc7f8af296162a59ed7818a9a4e1ce0ec320e245392ee3eb708f35c822445991f2b35cbb38a42ff0b37fa3e18447a3e755794b2bdaf0b84c9477a3e8b826e3e5991f5dbfc7fa16d733c8bade061e685b5c59c5c858615bc7e12f5)))
(k 7 11 0x244a535c2bc5d9aeb34694a791ae234bb59a1c41c72c2d868491f17672a3c72976b37f8ff42daf2116e26c6b9deb34389124e29daea59e829d232707729d22ff1fed719e35cbb2454b7fc2546244a513635d0959a1c29d224ed2752cf4e30d1da4948305d8b9fe51a9ef230ccf2dca72cca3a485987b4d95279153212683f9deb314e910c6a514aa9208799771f4345796e5da3ca71e68592181b5ce2f5)))))
(br 87
(br 74
(k 7 13 0xef46c3964e839354f52143532514a29aeeb39433a0e93bf4fb4f1691af5149d219e8c55568a72927435fa1e6c552483d550d8dd044f6224f49397749838bb1faf335e1b33067a39760ee37d1dae2ecd71066b8615dd15ee0ea7bd1cbb8d95f22683db452e8b0b72c9441d279d91b948839ee93ca4339d68e3fcb73de565150d4b454a4ea5ca5ae21b0721a95b5de6147969d45db169309)
(br 92
(k 6 9 0x3bbb43ba643186ba4e765543ea13139486bc25e65d18a6b8949e67718a44509455ae633793218cfaf7)
(k 7 12 0x1ca395ee8f2cc455093ae267bb5c26d230d15d6ba367589b72885b5e2a1af091af1546c6bbac9e35cf2394eb35c268d73949e8aa6dee1def335c8a8f37ecbc2dd06489e6123153adaf13869f43b96e7b884adc4f3dc839d68e1dcb73de5626cb716e7b9bd7651416cfb574cd0921a84a26eb3ddae08996daf151af0922a84bdde6c5)))
(k 7 11 0x18a68bdc3449eeb0275d64dbdc4a8d14ebfd1e11e528de6896c21a8b9bd4a710de1bd8a3dc8fa5b0968a75aebb1ca12aff5d9de12737aec177094a9fdaeb313a4d8c2256121ae48a6cfa13d5da6da234468d244252a35d7268cb4425ef1f9484dc9c72c6c244f64189139536f70e535cf64dbac868a52228fa6d8a4a8f768aee2e4346b922339f4950f705b7b9fabb4db457ab7)))))))))
(br 132
(br 104
(br 115
(br 123
(k 6 9 0x4d423cf39a88f3fe873b0a9a688f4e9eca187d21f432d87d28693d34d6af05adb4fa2445129620e767dd54b5155289135a9f69a2a4929f6832523aa451ab7)
(br 81
(br 121
(k 7 10 0x10e3e94b6bcdc35d3a3ec4c8e83e913370fb13254ff2713a1944e9123ead69a8e8fb087a1c7344cc65b0b044a5355368cf35c24cda8712a41a965aa916612767a269233cd741822693277d88735c1f4fe678df279b8d743c4484f3eb3e268d)
(k 6 9 0x10b0daa92dc9c8a92deaa8312d8583795f2d5b8cf46a442165ba2493a756b1d1522bd6e2532546b5c3e9722dc9fc2d0604f5bca5221fca796ab78e91d5345b93f46ca5aefb))
(br 137
(k 5 7 0x15255b3c3582469ab73e8936babc0fe8d2d63643d4e1fc2da7d9ac3d56f3)
(br 74
(k 5 7 0x8f24a79b5c25afb3f92e2451d35e06b711d23a632deaa16f5525ad747606af)
(k 7 12 0x5594e5d15643d4e9d14e3e9942455659a343e93a46a3a5392d1af254760613167c9d0f79d2c2dd2e2e5561725ba5c42de6a742893a16af29c23aaf81a1693aac2e8b53a89babe5223d56b7489272dc3fcd6879e6b30fe8788f33e06ab4694d08779cb4878b933c87acde68d548a923a149859d5fe799aeb310f43a9c3eaad3b21)))))
(br 125
(br 123
(k 6 9 0x51ca40ce47a757723097918aaa6d0d14a8d94b0c23c7ec7c8fd36465350d0fa4a9724450341d5486903b6ad42ee228f9038691f12747a3f03a6a3652b7)
(k 7 10 0x41c549fa475fe25aa987a5c25d8611131a5c8d7faec12d4eb0d7611a1fe5ac325a46a4d52d729a7e87d2534d222fd1033788fca4b60eb1f40d2f1daa9032ec48a4e8fa5e5a22291d152d1fe2ee474d0da998ff2946adc7990b1232911a4ae162ec1de5a9194848ca4ab2d63b1f5b84fe528d252b711a4088d49bcdaea3))
(br 90
(br 123
(k 6 9 0x9fc7cf6234637f9e69b10a3fc7b29a7ea1af39d90d2564ae464ade6fd49a9ca384d9fa93918958fd3aa4dfeaf1254d90626e8e1fe971faaf9583ad552b256ff11faa88195e8386ca696b7)
(br 81
(k 6 8 0xcf43c5599f1f19e9d0cfa5857cac57c3e4f0b15e6b9033f4a5a06226730b67bac204935384acd28d6b8d70d7a592e939a49b87d93a4d9ef3)
(k 7 11 0xab0eaa70eaaf0eab735c29caf25cea20e8f9ccd74eb3c2dccf5346ba56fdb289329c277377ea5cea40c67a4d3aff08519e935390f33c6790a1feb32aca733cd20d2cf4993d2ef31ae5b8ab29c936795e21ea7216af08b9ec671dd564d5263f54ecf758d707353b3de713)))
(br 85
(k 7 11 0x44c629133aabc9ba26cf0874b89151889234915d8a36783aaa43aa455f1f15e5da2652c4ec863b0722226f2d4d6b22a695c454629caf89c3c488a98791323b4b2ec4b50d89c5c4e8619fd0b96c3d4e28c870fdaa88796a4421d4a549230f122898a943c1d5e40ca908f98a8da387511ac59b93c9c833c8e8e87c4c85a8e8b8911f4839ba8d9eeb121968930fe4bcb60e226892947714390a5e1ef3)
(br 135
(br 70
(k 6 10 0xb91fe870f7528d711f4aa5c96879cb66a3de228754b0c30cff6b91e1594491f11438873cc20d0f114eaec3cd2e3acf33fc445fe79a5d0eb30f78b8eb679e6a3)
(k 7 10 0x21aa713a85952275ee186a912b43a9ca37ec445486b90e9d5d8f31e7131d6875390b3f4f351cb4252a514ac5678952a58628e9fcb6167b88710ebb7eabc8891d4355e2751d4a8316229d9089aa750d242518c35dcb5e6062aee229d0ff57c35ee14e6195f2315ef728c9694b2ed2b8887557a1dfa97))
(br 75
(br 150
(k 6 7 0x43b0cb733c5d99f2312a4385b98657a56470724229cb318643aee0e1475f12a51cfdae14f2128d9ef3)
(k 7 10 0x57c1c48b3c8ea566b97633d3b524b935bfc2aea492749acca77f83a926a967bcc3143aadd1d1769daa8bb152d7468d77985d82dd556f1f0eaaf7ea5418a4d9bc93578959444a973555b826cd72da9c30ca230e42446d2bb4e86b8279177f9e69b5d96c23e9b5ba451a256b709d19475aaa56a72228faec48a56205762ed2b3aabdfaf7))
(k 6 9 0xeb1febb09b75b5c5286b88d9dde675a4d52cf176226732264d92abb7eadc6183b9528f5d85dd3448a9445d2245d1f5da6d6ef7)))))))
(br 134
(br 95
(br 74
(br 121
(k 7 10 0x14ef725c0b73b4acc2af0af878f745cb6bb12e7ba2e2245d8f6971ae8bc6e6a7f17628d264ad1b2ed5e8d1ae4ba8e2ec7fa5c4b97747524ee2573f43c95bdd1b49896a82612c5ea29e21e8d9de8ebb57bf41cd261dc5dcb54a276289dc6ba4d462ed664ec0ded796a832b10ebb46d5ec5)
(br 127
(k 7 11 0x5342cd1243d3311757308a6c3ca6aec8993849984897e98c438269ec93518912ed4a4ed1721d62d314628e3a338429ec5896d22296a36badc8b8d72ee461dc7b10e6125643a76730c63b8f6970a33daee82c515e2be1e116b329aa36b9032bd768d)
(k 7 11 0x7da346ba1efd0d3235ef3b1ae03ed746da0cedee276a59699594a48bdc81a4e6bbee52b723e5786694a57c3d262eca6c3c5bb5dea2ed1d18a5bb5df7230ee428a0c7e56162d314a632dc4896f419d8d318d7622cd7286bb1358d9355d9fc6baddeb17)))
(br 89
(k 7 14 0x7dd1c4fe5655d4787bcc256f34b9264cbfc42821cff28d0246932bb12e3f53245d1af33285b926851e68d1233fe4e7ea649a1a428de68d22e438d2996289199c28dfebb3cc7eb5d134924e1768915e4b9ae5da349391a62a65ff25)
(br 69
(k 7 10 0x53bf48e9da1eaed3ec3d58a7ec3e8eab23a43ddacf12251c48a9d2643d5e29c732bdda09193a9df626487aaccf7ac8ca48b129c7f1414c922c57ac5c4b5575888d5189911aa32c446abe4a122d32342648d26abcb1a484892d44bf54eff)
(br 59
(br 83
(k 7 9 0xa50f6851fa991a67ea4421d4a428fd4c8f33fc3fc552259122282fd7985dbcd5e3ec34e56ed1faf3ab8631567f146b71eed39d9f43ed6a1facf13b9a9db171faff2d88d9cc22f2b43ddad31e6bb43a2443de649c69a4f0f918bb177272de2ef5)
(br 137
(k 6 9 0x1472beab0a528cf623557170af55976fd05da94c23f562f527ea394b2ae1e06728d6e69d5e562948d5dbb42ac995194a2acaf4693f3dc4494158d1dfaf3)
(br 146
(k 5 7 0x51d0f24ea3c744fdaf2313b55bdca190f49df613243d0d479584696e6988d62a4676ff)
(br 65
(k 6 11 0x21d8a28d6e69c7ca3c3c43c5ca39359d869cee2ef705b21e6a264a521e8762bcc9591b4ade617655abe46fd0c58d90f1224cb5e4628c99294b713248ac246e92c58b9394b449d063ef5)
(k 7 12 0x62bec1574796d0c2bde73f1473fdf72715751de71b2823ccffa1a7e1e65bca6ae1e67dd5c79cb68f2b07fa448baec2666a7ebccca246439e68b8a59da443ccca996286715651bcc5896a91156bb4493b1f6146fb9dc9c1a691122a39d9571708d315e71b2f86ba425796a9713b177173cd12a308d79976a523a28caf799173fd236ba649b49)))))
(br 64
(br 83
(k 6 10 0x2af2b2ec67c3c42c5c1ec858bbdc9d85798c49ce651ade565dbfc4987bcacbb578873dd173fbcc1cca318e7642818e4e69d3526fb1a649cf63cc3f96f178d9f6f5)
(k 7 11 0xb10bb4392e7ba947f85f20de6af2466785199451a25e609a89a8e2e7f1465a93b19f231465dc5cfe1764ed26b10f5918bb7fabc2c976a531c9c4494a0899289aff45c9da9249bcd46176ff1065d8faf357a341226524d622768ba1c5dd248ba0d4a276959fecf0ed41c5d46d30b13e89728c9a35c9722e7f8fb6ba8d12b7))
(k 6 8 0x244831a646bdc8708d315ee5555f93aac4ad1d939aecf11223cb5a7683528830fba694d9da254618a831f443a2556b70919d925958af0a5628d746a8cd6ff))))))
(br 105
(br 127
(k 7 11 0x25c8b92d6790ea308151a3c5890e9b08124d464cceb58a54294a37696262881a3f414ac744383b9d687519270f0955b89525c8758845cee9751a442544492ab113b4699a58acd2e133269121ed62955b8952669d93b08fa9cb4e249d334b52a8512193c0d0ebb)
(br 103
(k 6 10 0x47c2c4a375c5c5063e146eb8b8cd10ea9294a329cb32b14a58c7428dda5ba0e0b6a3146eb8ba0c469124982728749dda8ba2546334874b42a54666a4c21ca340bd54f0f)
(br 91
(k 7 9 0x3b425291af9bc3b52948891485768f25241976525298ec1c23d5224d5f4a90327681a563af7044d556289889a2458946a707f1bd0a957584a91220ebe857bc5c2ae267b92945c89aad121eaa35991d1065d90348ca4aaa565dc5d2b1f)
(k 7 10 0x4a99af52265899aab1ea939d69391c3c8e90f2ee47070fe23aa5478b529c5191f1d49889a3c892565da1e7129c3bc7556f70aaa1eb128d4e2a6a4ac4ab0fe87a1dd629c538de29cab3fa1e8521e7709752c7def17))))
(br 125
(br 123
(k 6 8 0x5b21e7116a529565396f3b08f5584aa4436a3d6f031861c41febe77558418b62256b3b0ab489464d855c9d3b47c0d6f1d)
(br 102
(k 6 10 0x96bcc116a7474bb9192350de7070afa6ca9918204939f92da3a8de6d7079a2e6647636283237e896a6c970b72354b3c43c879c54e2ec9d93b38a9cb3938b3276a70ce798936ba5d52ff)
(br 88
(k 7 10 0x4754e9311e4b976ab3cc538a7475561fa54a9de70f1d64b9760b58ea52912ee4eb712740e520972ee4e6f9186348c23e07295b8314a95192f3f79b5c1ccb72a54e4793641c629534711ba3a0e9b27e7e952a745899a6c91bf44fdfaf343c4d98ad74bb3c2ed2e2653b15238bcd4e12ea9315ae25cc51d69b6796eff)
(k 7 10 0x61967071e60be4b586f387a9c4a586798f327f2324e87a4d4ed70855d96626691a4f4912e75cec9d9e72d53bfc35cfe206998d7a5d04c58e881c1c38c9e5235cbb25dfeb7156799295b823d1b29252b70f540926f36b829d5262cb44ade6a6a4c338b73152279cedfea3))))
(br 90
(br 123
(k 6 10 0x106af0898e92941adcd71ae3ce9635cb70ca38a9d6216e7f9e69316f0344a0428e83085ab95f0f16244c755613638ca44ba258625d0f8b84dabc47d36d729dfe77)
(br 88
(k 7 11 0x35c5794f270af558af35d2e19eeb3fc2acaf878af79d0c7fc9d4e710ee4b855c9c715784ba259e55d3b07726a24458ee7153bf445c3bbfd4e0eeab20e4764f233fcf3578268e2776ba6c6b9061066ba250211fa5bb4afaaa938d7aba96ff296419226bc0ceeb7)
(k 7 13 0x71278d729de72910f26ca793829e96715bbb487855936ed938ab1d71721ef35383baac45dd68f1e6a767810a9ca262eeb14b5552b3bbb56e29daf130878539ae5bd2dd635e06799f65235c46936f38a89b76879926a71e6d724e7ea06cf0453b8cf81adca5bfd12a3)))
(br 85
(br 135
(br 83
(k 6 10 0x1e6195da7f079d1d2398a52334f79a9c43dce27ea4e18c44bf425e8271aba4c2c9122c4e21c5e62c5fb2d071589390e3357684f2144292c3baec89c9c79bf512f5)
(k 7 11 0x20d131f4589c448d17548a958bac2af353887145d52f70a91c562f5127908a949e26ed054b3c9758a263d454a82469ddee89085ab867ac4879694725dea11a8728cb15788f8977a95e652422bc8789cb44389721d2621c799ee7157d05522bca328e7a9db2106557ac49a9474d50692bdceec50cd388b11db2115258b352eb3))
(br 145
(k 6 9 0x3155f070a3bad0a93952cf0eb5b8b71dd27578eb67c4c4b90749d4e20c7e9dd270bb3cce307578aba4ef523aa3952eb67ac42bd065d867ac5ea2bde6cd)
(k 7 13 0x103a3c4c0eeeba38469dca9768a91d6776783b88351871244a9908488cf0389bb56f1f23e2ed5752d622ed1d3ce43070f589c5c0e3294788f2dd1211238a4c418e2af54845cff5f262a48b2628a73e89b2345da3a95a94e230d133f256af23a4988352c7ceef71762ee0e44c1dd9f1f28e51d63077588924e5dc4ccd19eb1162112b789bae2e04dcfd2e162c557c1de72d)))
(br 135
(br 70
(k 7 9 0x2ec35c875d843a248f8d749a5586a91e6224957fa3e112cf49a8c7f89398aff9086bc8c6bb0cf3a5acc678c310eff478a35988708779a2cb362883b0c35dd7230ceff09aca521a5a3625c12e8e775dbcd2aaf)
(br 75
(br 74
(k 6 10 0x2bc5069af51410a521d77357ac5c2ed5e15f297e94d45deac303190e8b9af2b10ebb9688718d5eff0a19fabb9688726aa0b0dea1c4a926a7ec6c389fa549628b058d0ce27eaed5ef3)
(br 89
(k 6 8 0x26456cbb66c5c91bf49a88762bb4668b1336b66b976ff19a29e963f443d0d7619a5b10e7eaeeb6f3)
(k 7 11 0x9945d768f0bb51a24319fa1fab128e363dc3294ab13d976a70c55886ba2e3f5e6b15d8ff3cd4633cf3578319272b12657c6c7f88bcae4e7b22e79aed4e77053c9cc5908890be578a7429c4c558a2c1fed71ae57921968b166a9ce20d7a088735e5a5d4487fabccf6291733cc32421ad5eff0af53bcccaa9)))
(br 84
(k 6 10 0xd78b90ebb0f72c62e7990e3cc75d1c3348736d052d49a9c12a6151c1db4128329a5a575349843c6c4aa2de6af10e24cf73d5ae112f525a935389492643a555ec3)
(k 7 12 0x9524ccf294a30713ce5a1d6714986308b58cc43dd4b2eccd31a2421cee459c5eaa70c3236f34a8a51ea3dd8646de695318a524ce2af14e24679a9c53b0e96294a728c94abd9a15f235dbf43d4f333d4628e7ea4ccf2725292a42bcd5ec5))))
(br 145
(br 75
(br 144
(k 5 9 0x5d9e70735c29de6cf0955d8598af4a94ef316f57aedfa2442655ebb9384caec4cb5d8aff)
(k 7 11 0x13b5dc1c4a54d5b929535771f2bc2dd766bbd4539ae57bcc6b9071298faddfa2f2b71af497f85395eff0af46b5de74b1063fc4dabc16d36cf798ff1e66796dae1ae67bd45d8cf6bbfc5789b67bce6618a329dc525417f9e6954885dc1d1f1225d9e6ff1e6cf7eac42a4b62cc67aa5ae49d7620c8baec4cb5ccf7a859bfcaf35c162814d87154b3de623e8320e7fa3ebb3cc79b3dfacd))
(k 6 9 0xb71e61febb3ce923890741abc758eb6b8eb5b8eb3cc24dd6d757c4c5d8a4aed6e41d2b2ec2966f83bcd5e2ec52d4957bcc24d6e57badae95))
(k 7 12 0x2965dc7c499226b977070b75185ba8d0648977170b74a844a6d462a4579c438a9c892542555ec59589b29c589dc588af62a552216266dac33d62234c551cac43d2dae24f4b083acce24a98a44a1c3894e2c48d5992141d2b3b1225199b175dbfc448cf19a4a962af12b3f6b8a72553b11252cb6cfd2a52d4f2b7f855ceecd52d218385db362ef3))))))))
(br 74
(br 70
(br 164
(br 58
(k 7 10 0x1ce39dae21cd77faec3de4635c28a5dfec31233ed86b70cd739aea324679846d2761bed6e6b90b30c8b10e21d76d316e47d114bbec5b8c34b8972edaf237f821d1651073379fe99445ceb30497f8b752c59aec95bdc62907599aef39194723c81b5ca3890d1dfe2664688acdceaf)
(k 7 11 0x1f66b9e63ee57451ee39c8fbfd7639d236b9e67dd345f96e16e5fc7c40d6efb418b3798e70675b91721dcf1f16e265ce7f0e659afc30d2e2ccfe43bfd762fcff04d599bc45e464adf6c316639d4622e6726a65ae8912b2ed6e6b857c8dee2bc51b5c294732bca64caedfe2fc91abde6c5))
(br 146
(k 7 10 0x35c57c3c24cc387bdc5da1eff39c30dee1ae937d849bdcfb919ce35cbb3ddff3f1ee15f3b2edce34ce70c596aecb29ef0f7fc8415f236b90b2fcb70a388b5df615f3b2dc57c8dee57c5babe3155faccb45656e5f9773b067acabc4cd7e3adf65661f117fcac5b89dadcaf738f71eeb717eff958b73fc28cb35f95e7db9d7642c28d7eff06d286a5a1673598754a5335784cd94750e72951b9daf03)
(br 98
(k 7 10 0x2ec2dcff8f8ff246f357cac2fd76246f71ae5dbfc2de56fb8f8b72fcd7498f33fc79c8d5f5d12648d5e2fc9317f03246afaa879a4c7b9fe4ade6af40edb3515e2bdae5b8b32bc75c3cd723e14a43c5cc2bb146294734b8d719d272b7f8bf3fc5f9ae5bcac5bc0df62fc35d2795abde72d)
(br 170
(k 7 12 0xb373a467b9d4819ee3acf739cdf2910335966891fe91875ca66a8ba06d71ce5b893579295f8b72fc49abdaf131fa759ce39cff9087faeceb8ba071f061c3d2e30c3fe1e91acdae0de8fb4c6725d6e5f9231e648cea3ad0f94a4d5f2b0e75989d9e694a5c2d8ce4bade564a606fb)
(k 7 10 0x23e9f90747eba43c43d23bac7e572922e2bce735e261ce87c863f4d11775835e46af7991773d148797639cff3592b0bb4bb0e3e2470f2ed662168bdacb748c3aa2eff6bcb47d8cd8f87dca51f48e8a1aefb1766b8ff3aace5a3fc73bcc6b967079a82dcaf3a9766bcb6064a4bb0b742c5bc8e3e246f357d145b9d67fcb6576d)))))
(br 150
(br 115
(br 122
(k 6 10 0x87a3c2dc933ce46d71f62ee3e177236bcfc5b9a647d235d8939525bc8dae15f277990b4d61eb3135879437993b286f391c8449cf35f9661ed0b6b8a549c6bcd57717)
(br 164
(br 88
(k 5 9 0x9135c43aeca386b5d86b0ba5b9febb1230b6bc0c2ce4e35cb385952f316e3cd52fb)
(k 7 12 0x2ed1c1a74fa6bfc59c8c5361691adca235c45a3e9751c578af5b91f599aca19666b8b38faec1474725d5259bee822e4730e6a721681abc4769e24e85abe4634ce6b3409d40e67f518fb35d4e0c6810939c4f6d759903206d75b86323e2a5fe7b1fe54a1cb75da742cca93d8a72ecb32dcc612eb3798b3438a71e66b976a92dc5c8e643ace8245c1bcbf39acd0289))
(k 7 10 0x1ae2768159cfc23e5d94c841d4bb41c699771f908d715e519d4438f6bb59bfc2de5215e2bcc65bd562215f5535e262dd6d83c0c598b781bec2765db4c1ce8f0b908b2912b70e23fda63fcaf5baec57d6e12f4385b5e0725)))
(br 95
(k 7 12 0x95adc95c8c25e5610f2b62a930b10b4ee5681bec9d8c635c21daf038589124e85c3c31a4ebb10b5896ed78bbd45b885c964281881c9495c8e762872b40d49166d305b81adc42d4b0b2bb9085d9845787b5d96656c54386b9774913b92c846bc0c50cb912ec5b8a472b318b716e69d2428e561ed76c58bbfc1fa85a8c6b90eb3448fb42d6235c87a2eb37a86b95f2b0a5518875dc5d8af3)
(br 105
(k 7 10 0x41c42e1e8ba9c4a50b7d8a4d1d2948e0e8b90322e81a949590b4a5f6b929a91bd63eb716618b1d18a40e4a83aec42acd0e2c459a067522e2c6069122e9092181aed2e17721059a1c913a91214a43c747da4443aed63490534eb26d26728eae56eff)
(br 75
(br 122
(k 6 12 0x5b86f2de571f35c5da6a9095f95c3c9f91e5787540c57cae3e294b30c32bc6321eb32b11e59cd61e0a2589bc4d61e9398c876bc2c4d5218792349c93a473f6bbcc95a9e4acb75992b2ee3f17)
(br 127
(k 7 12 0x318f6bb35c5d9ae4d296610fba5a24598712bd22256b7339ae224a511783a1c389ed762ecb72cc35966af3ab14668b706321e1e99b3457caf8598a5ba4f5995899d660628e39c2e432505da1c4cca33f576814488f9f6b70f643b5c99a4249dfabb4e87b22f2362861acc5d8a72cea627ea92cdf65196c51c0c0a2a9619dc358a9458fd5d8b349e16af3a8c549cfb0ee3cdf70716eafa2e79c8d6349)
(k 7 11 0x879af0b21690c7c90c1c879ae5bcac8596e2171f03995e7591c1e4215f0b15f231238fade56c512b5b8c38391f24eaf24e57b5e17491ae1670f35e162530f35c751493aacc87cad861d52b048ca63f035bbec1acfb2ce0e1666f1233a9633f6b90735d5ef3)))
(k 6 10 0x2a586d712b9198626af54852b859e6af1662cca9a48b38393f21642e570f093d665618d0b2cc3aaa692ff5383fbccff1861870f859fe79cad036b9271d72b20e939298fc0d6efb)))))
(br 170
(br 115
(br 126
(k 6 9 0x12747d232462e47321caf35e373513f448893ee4e91888a3a9dd263eb3116a58753dd235d8878d851cfcbf7989d83843c463f21)
(br 105
(k 5 8 0x47d772123e3d9771723a0eaa32cc4caecb190bfc2454a5d88f3fd6e4756703)
(k 7 12 0x974eaec5da06af0bb7f855cbf23ce7497dacc0fa7b1fe872c57635cbb53849a66614a4b15790f35cf30734eaed673508b5797615ef32ee869a879a8ca72ee2e7f15e51c40d5f1ba6843aec28b5d3a29caf66aa4474d75994b29abb11f5dbde420a32909dbde4a3a91294d7406348d7c48cee4a9d2422826d8d828d944bbdc8992d344cd1294c7606b7)))
(br 105
(k 7 10 0x81bdc539ee1f67bcad7e11d7b87b9b606bf9da4c4adee8fa0640e9a256f747d038eadc43d0749a3e758a49bc95a3eb72424ee56937bc8c1ed7e2fccd4765648c6f07b16cbba6ade3e2ddd7172468e84b9d63e1d45b9629313229abb3ac7e4241c839dc2734d9d9d625cb75dc7e2e06d335332547606ff)
(br 95
(br 126
(k 6 8 0xff3cd2316e47dfe919e7210f3059a0a4e923fcf35783d93249d0e5bc763e1fe5b98c315fe5ba1e232b)
(br 98
(k 7 11 0x47e2e7d95725692cec2ee2e90c7dfe3dc59d5caf2568ba8de62652981852c5cfb03da8ca2ff15ef336d7445cde31926222bb3cd0e9d0f640d1105939c9c28a8e5626488a1c889ed761fe631ec31adc95c5dee0a325dfe4996f2b40df645c57cade71d)
(k 6 10 0x12345c958c24493aff12657bcc918bb8b8891769d7fc9c7d89ac5de67f0a24ec2890e31cae0619d2e11d20e073b22e7b058a527dae93a4a63b2b7b844529ae8a318d3a18d298ecac8ec0df6b7)))
(br 125
(k 6 10 0x1ee6bc8ca48c34b927538668de2152f27315fe1d51d5bacc3fd2e3fca93f54e2461bde67fd2462a4c7ec45ae23c889bc9d8a33793b23b294bc7c3abfd6f2b0f729b2924e999ee479298fc756f03)
(k 7 13 0x214289620d74d9bcc33bd2490c442a5861864dc5d2b5bc7c536422de56af08bc7c95a42af228d72ec5798c35cbb4ea6c1ad76338eab723ac5a4bfc26dfe35c4dbfe9213654d255ef32563de222dc8ea232b8f8c557bf41aea93f58648cc325630e6af7256fd2423166a83bcd5e30c888c64749d62bfcf32468fa6a48d1195bf52f0f)))))
(br 160
(br 122
(k 7 12 0x2dc2de56fb43c3dc3a9a6b75da1e335ae16f1f35c25dfa69c3d660af7ba1e630af7bbf415ef73f52eb734e57230fb6ba1e2867ec857ef315d2744acbb87b352e0da3ccd7244bb58d74cd10e5ba757f170f33693a7e8f343cb734cfd91a3e1767f2dcd313a9b89da1c9d131a71f12753d1fb2b3451cf3918a1aedeefd909270d73fd746bb344d59a2fc8fa867faeaee2ee7)
(br 164
(br 126
(k 6 9 0x2ccd78dadc2241452ec595bfc15f2b62bcc7b9217fb4c35cbf3dcb349a2279bec2ecf717707908fb938af35c9d22636e7)
(k 7 11 0x1ae2edfebf1aee717e738d32fc6bb9d12cd1fe7387dc8c3ee465bb9c7d85fa763eff5d87fafcfb23625d1b38a4e3fd523ed1b5bb9dae2fc49a46e70e793bede74d062c85ee162af798b724251b14f323e9a96e5749d62bdd7e166b1314a5c7c62bdda61fc59b4cb71662ccc63f96e890a71ed7650d27598b3318fe5ba75ce1c4244a35fb14d32967badc39ef639e4eb31ce06d938899ddbd1f5bc0df71d))
(k 7 9 0x8f91f39e2f4d23e738b734e56166d381c74579ce39e3e3cc41d7679b9e6a4446991d5bc7e5639c7f9ce5bc76076d23e3ce561767bc7e2e3dd1f0f78fc5e3a48d2b7e8af47c43cbb7f9e7350ff8885bbec4b97eff8f85b9fe97126bf57caedac5)))
(br 180
(br 50
(k 6 8 0xf53cc7bb4c92a52fb15e3d4a4bcd7e699f74d085bee4a3cd171f687c4429c5faccf7237ab3410e44cd5ea2fe92fd)
(br 40
(br 145
(k 7 13 0xaf39c2be52a2a3a9ab143de572505bd162e496562c64239cb71ed1350c89a870f17e57966f311e25e1e57cac5896ed79abd435cf795bec4acf3ae87bcac479ce5faec1bdea73b5d3a3ec4eb9c5f91e588d730d4e4d8c557bde3b49)
(br 123
(k 6 8 0x2bc7aa5c315e64ad6ebf1294ad6efb16e8bb4c26abb12e5d8bbaec85ea49c489769d3f51da4a4ae7)
(k 7 11 0x525030f3ae91151d354a5fabf10f8596e8bb4c524bb0fef3ae8d3206b7a6a3a3d5497eb9c41d176987ac9df64d549495ce093a06b743dcf25a6835c91a4a4ae74e92566d94888fd3cd5e25dea35c95addf6293112565bbec85a2ef522e95bcd7e21f0b1eab745da64752929a7e89d8ed2490bd4878d781c95cf4f)))
(br 95
(k 7 13 0x1631d494f50e748e4b430d7738b1a48b17acd448e4a2772521e1f72345daf4d12b7b9f71d9385d9aee752435ce2308cd274b2f59a98c1f71d2769221efb92836a1f357ac2c122977a894b5d4d4760645d2951d2b2567dc75eeb71357aa92fd2ba3cc5b9e6f78e894cac88d25fac5)
(k 7 11 0x125031ac4758ed241af3f2be92f315efd22e7b9474ad6e1d4636bbd45d8fd5792529a1c66af54bc3c25c87a9c53a06d73dc5351d3de06b7928f729c79b5c3f6224acf78eade92fb11d5791d598a72cc308b2f5103499a8af2cc2ce4b430f65995e3d54f35388970739386bc96068791d4bacc81abe1626af50b33ad25fa0979dbdca7aec8eacc252d79282bdaf25a687bc95498ec0d6ee7))))
(k 6 10 0x91bd47ba468bb4c3d66a162d792b9c48e4e69a9243c3ac8e721fe73a9434cbf39e767b2169190f7f9ce6321634dfe73a1e4acd29225643d2344bd66afd))))))
(br 89
(br 92
(br 102
(k 7 11 0x10aff24c35c839aef31270f57a345194ed32ac448af1e687aac79a4cfa21c934290735c3b6468590f0f1eb171ae147273f483b4c5254f8398d76ff0af1572dbfe463d61ef340891a2e18d3b5ac31c1dfebb115225fed71fe18c6f20e5b578af87bcd1a97)
(br 81
(k 7 11 0x79a047aa1c3fd032d06f25dfe5bbec8796e1113ec74757fb4c2655e8b9e622493a2a8192e8126e454de3b9ae4ba65feb51173cd021bc3e8b58e9db0b24294902769fefd1fed34c8ed204879fed308f944daa94387b152699fa42dda5bc7c4390b40832a1e6b0f23e8ebfd12e7)
(k 7 12 0xfd0fd83881ade3eab34c34e1641cf39a85da3b0740c8e9e70b57a3ee71da3b4fd2342395246b9e6b0f093ad55e47d6e1e6976b82ed1a4c96e79a5dfe16a858ff698bb7e91a9915e9310a3cd293e8bb3cd1a977385ba6c3cc63428fa9718a968b7152e72d4ea2d4fa931ce8784a52ee75d8ff2bc4ba1e57b9de68d278aaaacd339c2dc79d551a3cccb290d37e8971522a4eed37fb150f21)))
(br 98
(br 95
(k 7 11 0x2bca31569d03fc81cdeaa773ea64449321fb274e8851569d11651a64b31d1035583ea5c40d569da756e4dc7eda52d169a79131d09d36947398599c12f0b51d2619d231ea33d1d56038caddb0b4384ba1c5590ef58b8932644ba1dff0f0999188d2644c93af58b81a62e8d21c8f937819254d451d24d243a65febb15e5d94728e38cd61e1fcbb03bd253246a8e2e21c9346c4eaec46a8e6ef3)
(k 7 10 0x4badcaf1ea57c3c132bb16e754bbfc0ae9f52eff469564f107769fa242bb7f8973ac79c1d560a4a163a1a4855dbfda623a7691b3508d7f84b9c45dcdddb2187a1c152757f87511ab77d91d69857a343d52e3fcf32ed1a8787a8c8ea1e4951e5b883bb4fd1fa2431d3f5fe750ff474aabb4fd43c3d2eb1))
(br 122
(br 95
(k 6 9 0x85bb47d1e64986321c93a4eb6176eda4a143090b43cd7268fa42c4d636f348dfa45c87c2c87b4dda9921681a2e45cf3908739e75721e8bd0496a4f6d2f86d2664a27655c9cbb2168bb5e929d)
(br 115
(k 7 9 0x1490ea429255253a4f0ea45d1f0db0f448bb43dda871123e8b74e91749d1fa081cd027516e9d9688121e8710b3790b76a6440aa4caa323e5ba164864e0bf3f7991f49d0b6b87e9472717c28e4f3f47d764c496a0498a5a32aa52512d859357ea9e1eb1)
(k 7 11 0x1233aa5c90aac90946d302a4eacd91abc85a46247255bc7c6692b162a796893ac41d64ecd55c5c8f9e60deb110b3a9e6cd91b5c2172b4d59a1e64b6161470b95885952b110254b362e49e4297ad8c32ac66c8c5196266c2e4a30c4eaacf31e68ba8c968ab9a83ecd6165486f7eac42247b9a90b378909d68e10a19d473ecd556157358bb3469a1d4f0f)))
(br 146
(br 127
(br 102
(k 6 9 0x449466542ca913a25a716b887112634d5769712d24ce21469aaed12bf11254b4c5790e12f3b21d761764cd0f4b9c5ae8d)
(br 95
(k 6 10 0x1c4891324384c91238a4caf9a94d2749790c3c468c64c831a5ce2d70a33e8634e8519f49d9a9a652493c8499a1e51cd51abb)
(k 7 10 0xea65132258eab51762dcea8d2062ee762d4d33a8d339d327d0fa21e710a9878a95da251a870739a67596839cd325e5a75388e734cfa0e29726ca91b44d887699f4cab116a08b25ceb2d5884b90ebb039e8e87c2d2e754690f21e42dae49d76e74e82be4f0f1765b93b43c51aee4e13a4bc3cd785b9c42d2e87897264b15db4cfb21)))
(k 6 11 0x9d2165b9a67d0b71c4895fc745897e9088d51aec5b8b0a8d1a1629717e9d38b5c1f5ce23a5dc1cb724e5db9d0f5890743d9a34d0b2162c4712263b275fbec8790f6990b2dd4642cab34e42eb))
(br 62
(br 83
(k 6 9 0xeb3f61e738bb43da6870ff2ddf643da61fa69995ce1fae75aa8c22eeb1fb0f5590f73873c3da6b11566990f7e885c3df6cd)
(k 7 10 0x6697e8d2d47fa1e738e7588859e70f668bb3cc79c3c7fa8eabcac73cfd7e5f1fa12179c3d5e34cb17f90f45c4861e5dbfc4861ef30bb9d90f498f3579c57e27ea31279fa6ab1176bf73d6c2d5473a89ac2d17242ff878bf2bc579621ed7e21d46ff24210e8d51b9d7643c4bbfc3b946469359dafc5d88d51b9de737))
(br 95
(k 6 10 0x2171f45cfb3f4ff1ce7faec51bcc7997619c4bbccbb4383f6929abcd9a3ccfd195af3719a21cce25de63fc87275761e697275ae71)
(k 7 12 0x35c79c1c55c7c7ea3ee711a7ec3c6996e45cf36b846ade3e42cf3878b534dfe14785a4f3f1da7e90e5d9116bc7c7ec3c9f9ae5da1eff73a8c12e4d07335c539bdce10f0f699566d968d714e739d67988723c2ee929721654a9dff2d3b4cab1176798fb539ae3ec9abce1ecd)))))))
(br 84
(br 98
(br 105
(k 5 9 0x8f256cf19e28c51c3c4850ebb7fcb42edfe10f90cdc51823693a09c50f2b0895193647c4d9eed)
(br 85
(k 7 12 0x21dfa21ddb4b1db2112187896bb4bb47c1c41dd679893c8c93a0e41d6249e26f39683a896a827195ac491c4c20cda49d073ac85fa2af2d0b110f13aa89321c58a275796921a09b4909d5daaf12d3f489bb4ea958eb226fd08989bb61ecf11e579410831de6b0f25c79a827f4e8a083a906af90c8caac45faf7)
(k 6 9 0xbb1e62c52614136cd52b43abc28c936b99efb0438877fcb65624c870ff5890f2d8787bc3ced10f2d3a85787143c3c57838abdfa15595a1dda756786790e49bf433cea1d52643cb5ae97)))
(br 92
(br 70
(br 123
(k 5 7 0x41adc43d561f6834ad6e11cd75794c3fa3e27e7f35e461fdf65548fd361ec3)
(br 102
(k 6 11 0x21e39de61dc9ab9dae43c4850f358eef335c1c9d526cf21e4a47513587881a0d0faabb5ce1da751db0f67aac73875a3a561072339de61d4aa83bd566aed878f322daeaf)
(k 7 12 0x20e7faecf31ced70e744c3d250ed87d5443dda799ff2b1298faaa6bc0c206622ec578af73bcc4a44d6197657c3c8e43e3e2dcff0ea879e6cf35c84878fe1db1f5b8ed0cf2b1270f126f3678e7252f324687906ed1d643ce779cc421d071f578eb2470f39daf13)))
(br 150
(br 81
(k 6 12 0x22e7b21c9387a9ca7876aae7e25c3aaac36a0e3eb71f6d704c5070b45d2735c94bee7e12945c418b6752ad133f8f840bd61ee707711f3aa24657386543c756986535d2eff)
(k 7 10 0x3fd074ac838e799c0c6192741c49b3cb7559a62249373c4c7f89326955948ab0f555a16e71fe53b4c7fa2ceb2110f4989b1fe87a4da6559211263d9570f35d2e25c43d2ecf1ceaf04bc3d4e7b2acca43c699568b073abcd3ab835d4757b9c679fed3908e729cd720caf87a4ceacd))
(br 160
(k 7 11 0x7fb4cfb0f343b9c6995673d347390743ce7a192b43ce78f8ab11241b9d462bc112cf2beaaab08920eaae789bb45395e2bccf3cc49b5c47ddb0f4b9f61ec3d8d743a8c438f69723e3d8cf0eaaf8d9f693738e733c5192eff69830a1c2be2a25687c7dda71116499d556cd)
(br 170
(k 7 11 0xf77d8b722e8fbdccf6988723e9fa8dce29cc32bc7987f2bdeeab08fc5deed308751b9e9a6d1ce328da4c4e70bb110798f6a37399e5599512fd15e21e5d4b94b0896787557c4d560da1dc368ea838fa8c1b61e1466d1d5071373bb44b9a634c6ba5d120978b8af799ce813289b1ec29dce69a1c3b50eab368fb14649b9c67b4c33d1649aaceacd)
(k 6 11 0x1234944bcac4b8f569d9c4bb5c66bec20cf34d8fb2ace751855bdce7a6887a5cfb12e51b9c33d12ab7e81e66b9f697678e757a0439cfb53897679ec33d164baad9a65)))))
(br 122
(br 150
(k 7 11 0x112ab156af0ed48d561124fd2b41c2d235bc7c51853ac4cd28d2f170cd6190b0ca449daab45d1e48d173cc79851a062e3352191cc421e168ba3cfb53c3c8b82c4a39fbcdf63cc18d62484eb234bb5c43957195622dc5d9aeb13345da1c334d79f8d78ba8d120ab38a270f0af28cd3a98ab45a2e832168bb5d1e1e623c3aabd6235c579d59b2311e79c4c519e66b9771710242d1e6b91798c3d4ee7)
(br 50
(k 7 10 0xab08f5794e35d46e714e738d339cab7b8ab39d474d07bcc4518f741cd61e3ddf6112f755843d4e55976f70d749e6a29e42a373bf45798618dae1e68b98697878f30f6a730df66984491ea311eaf106478a39d447a630f3da9dce10f58a3d56cd)
(br 170
(br 68
(k 5 8 0x45c8bb9c4b86d22e5f73cfc4b9ce176e78b90e55c7c29c9330c29ca3419a6872acdb0f)
(k 7 11 0xd706d57aacd31566992145dce2dcd322ee72686d156e71dad389a3c15f2345dee43d173dc22e42e71215b8ab8793b157237b921738ab2de2e3d4785b9266d12179866cfe461024f8b935ae8300f4f6e734834b9d0a22f0f39cd33693f095a4e46798c38bc3c43de6102c31ee669d646274cd8ba5c8796ed32463f6421da818bb9c9aa7))
(k 5 6 0x43c525eefb1a68b8b113b218789d7ba3c8b89d9a9f618666c8d2ed7))))
(br 68
(br 146
(k 6 7 0x1b467956669940dacf588cf66836ac44ad0f32b35ff2d16e42d9e335f621c87b35fe2dcab10ebb21e9fb0dee8d)
(br 70
(k 6 12 0x439feb733ccf2b049b3d9a39c889ff2b45d0f0f0a367bcc5596e830b739ce639d0ebb10f3ad2644d6e21ce75d87fa2f0f3ec4fd173eeaae751b5c33d9a898eb1e66b9fc9ac3deec3)
(br 50
(k 6 9 0xab39c739574d0fe8799e1aef30f6ff518a733c79a6c25d9e7f93f7db5d632d1ae67839a8dce55bf40fb4bb0c7db3e3e33ca7282a3885b3d1740a8dcecd)
(br 150
(k 6 10 0x19afb1621fca366b9c879ce6b81359a588ea9767bcc6b9e693a1e35d2e58bfc29cd72dc16d9acf7d893b3de6186439ae3ad2dff2b1ce4b8fe3361e34dff17)
(k 7 11 0x633cc45dae1e68b9b50f0f043bf491b5cba970ba36aac3699ad302ea1dfa1dc2db5c5199c6d66b9c0cd53a4e1e10f7ba746b90efd1ee7d90f33de6cd4b83dd0f4396e7f9b420d0f7bb35a62ecf355843d4e519566d10efd1e616dae41b35cf41)))))
(k 5 10 0x8f35c4ebec6b91e10f47bfd9a650cd35e4614ecd2560fb31962a7878b121dae9734dff2d)))))
(br 129
(br 98
(br 95
(k 7 11 0x991fea526eab14a2756e19d57571124c8ab4ea8c4ed6e678266932b4dc2364a96cedfe4de2e9114b4ddfe4de2e1da46cdd2d9dc84938914dcd7858971ea48c9cd7678b12ae2e8b09d5584b5263bcec4994b3515e5599e5626f294ec5bc2c1568da96ab174185bb3c5552d7fced2945d223fc45d2951adc94a4dae6d)
(k 7 11 0x4cc9117633d5e5b9632128c484a35b84a6ba7d16290bb4909467ba355e24220c4e9dd46b713936a42235461d46d58abc274be5c895947419b54620d624ad3989b3e5aab1566b87bc95294741b6531f5b89767bec55858a447b9ff214b8ab2c59ed3))
(br 92
(br 95
(k 7 12 0x24cab14a438ff1233b498a355c9c4994a4c84998cfb3534c244499f546b71221fe912d6929aa428d0ff2bd1a19e85bb43b8d6ff4c8ed4743e91a9135d261f48d55a2c2aa895193523a95bb5321a635a1c39cd68352841a945550639ccf352523088344adc234ce23506ed559b4498ed678aabb53224ca1bfc49b9c8e906489af0b578769cc972ec96a2a76a0d4a24c73a5b0b0aa9f6768badd4681)
(br 87
(k 7 11 0x4846691a4e5da1da0fa6d5bc7ca599a90d0e8250d1f96836a6c76a341db1f3dd063b8a33dcfab7aaaac474ed5599e5acf728dfe26ea385ad425e4224c6b5a89320c859ad2242d460d69910b35a44359065ba8cdae7)
(k 7 9 0x45da6f717655b9c2adee2aca3738a36b8f715635dcea35bcfc242ab2052e6b851becd314148446889518fcdaab5bc7c23e8151a425a81f43b4a2775ba8dce26cb72429769bfc418b5499214b87d0ea471ac8316e69955469dc8f83ab4cb726a8daac841dd321da6d4694f45b3556cf)))
(br 122
(k 7 12 0x51adc8596ecf35c938892268f0a32266da0c7d6e23eb70cd44d1f2767896c7ccf8588f9354793567875274895bd044499e226912c48947cb62eab3ec23e7ba3d6e294484a3c4dda44aad9ed311f419275d8b724e2829d1572d5ba44141a1aaca5388a0d0cc6bb0bb4e9465bb5e2e28c9c89d96a443692d48b5e16bf)
(br 68
(k 7 11 0x39d3ab713a0b773c4c88a6a5bbdc8336aac2fce75187b99e5f9ce6d559945f99e858444daab28c28cbf36adc9daedce1469734c5186d488a35dafdff2d17e5b83fd0b5f8cf40a8cab958146bf7f9ce815da342adee7f82451eab73836ac48f8757fa8c4e89b36bdd6e12e48ac4475cea3678e72dc832457eb5)
(br 56
(k 7 11 0x11d090976977fcb44ed563dd4ad319a16f3b7bbec2889d5ab9c5788ecedee3ed6e2ecd37fa6c7f845bfc36c2c29455adcdb294887dda439d3ab58e8a1b9c47bfd76bf0b77d84b5fe67a757e17eb712948abc4bac5ce116e73fc858e79ab3c2c4f6b72bc7fa6c2c5ce2fd217fa5d6ad7)
(br 95
(k 7 10 0x276166d1622ad5f88a16123439dd745885ba74b16bcd4559fe738d724424daee78589b851b5dce295b8b169de4236ba90851b5e6a26aab0d72d5554eadc9336904939a6234ab28e164745593a6d27685a056f61)
(k 7 10 0xf719e3dd6efb0cd7f9eed316e4cc40ced060d32de76f78e91316e55bdc5aac485a8e72e71565782acd34795f3b7b8b513b7b962fb5b858b4dfe9b1fe33df619ea30915798c484912d55f0b135205468d1134e96251addced7)))))))
(br 139
(br 69
(br 122
(br 95
(k 6 9 0x2745053a71146215564c90f2ec419f56221e5d98c878ab5d9ae714ecd4268bb768bb2456244c711766bd253b2712d14796c9d226b9451da4ecd440cb61f0b0855583ea0c915885daad3ac5)
(k 7 11 0xb128c1d45d5382ea1e4b4a6c3e4e85a9c62b3d6229d9a97038972c5908989fd0f12244a3c3e91e1fc8f8999b3521f0b5387d096b148f93a8c23e4e62c8485b359eab156519ae44d1e2ecab1ae41a8c53e1e43c7f7987d3357628ccd6ba9e6a0fea323c79a1ea735e16e7))
(br 98
(k 5 6 0x34c69a8c2c59eab3cc2c52e14996a8d9eed08755946bf)
(k 7 12 0x2791eab156e716a5583fe5a76b3da61fced73a8ca689b14e67bac4d9a6ff968d314e73ad5dab114e389a620ddabf0cf6997e799cecd10f539563b57e2fc53ac5a634cff07f33d5633da620d7eed88834d4e5f85faac90aaea7106a33291aed739f449cd3989132fc51bac90a6e95bfeaa484871a6a31a6cd08d76afe920eaa72ad1321ccd2fd0a334bf146eb08d6688d5fbb622b9)))
(br 122
(k 7 12 0x5b8b72e8cf5884dd552b7b99a0f6a719ac319aa3878b72164d92742c9b6788920d6eb11365cb3420d6e3b467a3e833cd3623e16a396a5c85839c6c3f9ee7b42d4e19435c7b329fc96c2d46e710b4b85b14e7f1222464e973d8489e6a51e648a9c556369d398d712256daf2713a419aeb714996c2d46bf)
(br 92
(k 7 10 0x43cb51fed30a35a8b70bacf69c4c5193634d767988d34dd7210769fe8faed2ecd13b4ad4629ca35d8a3215e625c3faec85a8ddabf0cd4b96a8792b24e46aed7e3fc4699b49262aaa151123aaac7da6f71764b889bb4f75390b3dc2ee862ee4e85bb546e7)
(br 62
(k 7 10 0x2ec46adca743c5388fd3546b514633d3613651b3e2622267bb54ed317620d2b2235b0f6a72264454ebb7b9e625c2c50653b4ca30a388aeddabf17e5d90b34c8aa354634d4e12e69a9caa91aa32eddae7)
(k 7 12 0x75adc69a9c43d762d56e21e5aa745a8ef4d53bdc1fe79aed3a1cc4eaed4ebf0bf34ce79a91139c73c551a34ce7ae93b3cc5f9a687bde9a21cbb26c5f9a74929c7397ef31a6eb96833d06d339cbf76a8c7396aa68731a6a324e85a5c7984d5da6e5a39cb5106d32fddab110f3cce75d8f326a76b9d46cd)))))
(br 98
(k 6 8 0xd721623646af0af2664615eed85afc217275f896bd44de8e4dd2eed878af3ae0eab08526f5d759234dc83d2d2725dfa24ea311a48abddacf)
(br 122
(k 7 11 0x2fccf0c6a1a4e69c3c6793711f2734d4387bb449c5ca5c69956a78786514793a1eab5f893c3d9f23156679ae13a93a9e1ef3113768bb055a3e1e5d9c5621565910f5599e799ae714e8554d74eafc2655e518ed55a3e4e0cf3cd4f2314e083aacfd3751d5e2657f1b7e887a9da6e7)
(k 7 10 0xbf3fc5361e3fd7e930ea55a162fdda21c757f90f79abc106ab769623b4d31e70b1473cd62fd53b9c35d0f858b521e73873ccd7e9d0eab10af878af5f8b1698d30ea6b89d5dccc1d68f0b739f5ff25063264cf2683ec1e5221ea3a6e35b3cd7758d714f0f0499ad6acf0838759393d6a41e462361eaf798d73cc678972fcd35d8fd6b9237993442c93a8d6a699d5feb9))))))))))
(br 136
(br 92
(br 119
(br 135
(br 85
(k 7 14 0x135262b696d4862a53e6a8d141b189709a0f257214fa8ba781f5174f9a8a52148189a8b1031f6aa3ca44b221c1669e8ba2cc354cf448c90a6b4f45a2e539872d0da3dc36a1d86fd1164b5454e52228cda2b28747c3b8fe4b9290db2b4550f4b54bb410ea51f5161fa7d4b875d2c3aa1c7f25d1a14641ca34392d12d1)
(k 7 13 0x4aacc5997e539ec11a8b5797e1ec6f3b52e1ed4f0b166538a7ca44b54e225da7551b9c1bd46458f71712b518ed458f61daaf29cb30f54c636a30895994e7b7384c529a2a6a2ccaf9ea3425ca15995e4f5467d07d9ea5aa712d51b443d67296a7a47d2da2bb616871525294e11aa90fd3b4ae83a850ec3))
(br 72
(br 118
(k 6 8 0x4b8595083692d4e502a373c6c19e814b85d508a59b5562acaf23e93a8dcefd14228dce2266d25a4b527aa9655703)
(k 7 12 0x44e82f540ce70875594653b4c53e3630cab7ba2a7d11730dee157638aa341bca70852cbdd031ee506067d559030ab7b8ab819f57e1567d1022c8faa7698c310345aac48d16af46cf43ad078b8a31fe42d0eaf1214690336aad16165211a646dce811a66d53855bad872d1465783dafc8a94657a1ccf24eab4587b98c811ce69a1c36aad4e2847baad86fd))
(br 149
(k 7 12 0xb734caf206ab236698b70bf459a276aae07570f5ae844d16ab11aaf25ca79e8a12aca725caf3165b2105b8379d50f2d5085bc0d7e08b2cc0d5669a8c15e53cb54269bac53852e9eb730e5225ca79d9370d696a5ce72fcd343861a2c3b66e73839a9d7e22aa769a1cb2fd)
(k 7 13 0xf74b49b8eb96a845391615caf3e9dabf146e711729e5a28ca73eb4c3b5561a6525215fa2d4e4a83ea1c93a2e8b1164aafc55a2e7fb4c4b54e1dc6540dda3e912e7518a712a7d508758d17bd142adee34deb5d0278f3074591a11aab14ed3758a311aab7b89528c57956d11a68b81cf455946ed06f22ca76986f1568b146a775cb68e75))))
(br 129
(br 103
(br 85
(k 6 9 0x2c8da0b23aa4c8954bb425c5b9a8da7d0891d47d16e3f696794983c9f52ed10939126325a52dda7eaa4d33c97e1534753d9a8b)
(k 7 10 0x1da7d8689f65b739a693095629f68793d6ba5c0e6875f8830fa43b4cbf0a94390f3b9e52622c549ac9da9e8325a1ae7a7eb5d2ea518a359ae1da8b10b4aa0c9712e3ca4e1e1cc3165685a0c41a44858d6970fd3e9da68a4dceaf12e4d47596e953e8474cd33a4c977d93b2dc43d2621e7543aa5da25a475f69ece516a1))
(br 95
(k 7 10 0x4853514a46890d2c51cd4fb2517655c5c39cb72185b8b750a1c39a4cb2ed0914990f7687fa165ba5c9e8fa76a1d4a1db0b1f60b67dd05553eadd46810bb8b9212165b26690a1e8d0ae9d546b712b21e7a94bf4fa24c4b67616d26b77da543a8a131894a849b9aeaf4990b26e87aaafd0fa42cff35a850e11a3f1137ea2e93d75568b)
(br 87
(k 7 10 0x3fc7f8ed11676cdd0e1529bbb56ea1146235161d5fe076aa4f2469d5262ed3d1fea9234929254f5da68c2d0f0f0da1479b8a943c1c3688ad2d530f7694f49d0745843d0c368eb551aca59f5a2ab0b73152a314b32ed1a18c872ac55a4b29216469d44a91a4b94f2352655b14fa24c54a1c6688d284914390c4988124cab21d225914621c6b878811ad234b768751ac9728c3ca5a51a4da2e7)
(br 127
(k 6 9 0xa90a959a345489aacd1ad70ea25a8b12643a8dae45d6ea11168b89b929174956ed316651843acc5ba8cfa68b9c4551a10f33345fa1768b968629f4d19591d10e2ccc5909ee8d18a8a9f64a97)
(k 7 11 0x25c5492e25d663153555b9c6987e9a2ab1663f436b4cd1558529467d3b57687738739a67d1ceed14622556d10fd5994624dd6244224c71d4dbec688ab738559f5a610b3b1227590a930931d4b2a32ba9c89175a3a9b7d97d6f2f16658d27558a90a35491ab30ed54aec9ea2e2964ad3438e7216469262ec9342d0eb32421db4f549a2ab4b89745c0ce953d90e4992b42d2e294a925d7651b9daf0f)))))
(br 104
(br 125
(k 6 11 0x33cb727667a5c26d9e6b96e878d7758d77ecbc6b8754b51d5b9d625e1e0fe4badcd709b44b3dfa951ce45d1512b97bf56e3f413dfa8aaddaea311a1f4b1a35155b8c32ddfaf7)
(k 7 11 0xe714657895a1d4f0f0795584b95679156878790f75c1c12f1d2361eff19e12eb723eaf33e4649c2ed2357c7ccf558a32bc970974689776a2a2cca329d128714e4f448d163dd9d2ecf0fa468a725d12ab87bf46b85d9af1f4b95e2a48d10efd87854cf49ea9c46d062a4a73aaddcef7))
(br 89
(br 135
(k 7 13 0x18a5481566d43aa5da29d9af51526992efb19a2a4c596bfc18a44cc42eca92ecf4a7d450e25c6d55861cf652fd1ce3d8a794f73986fd94842c746d3343165653e164bccd5dbfc44a662eb0b22e9e25d86fd4382e8da66bd499986fd55cd4558c524a757f837b9ca7186548a76998a8712eab7ac846692e2a45498a9712eed335ea2422a4d3315472d335ff17)
(br 127
(k 6 11 0x4cdaf151aefd25683a623a9358a9d648466a42bb4bcb451896addd6fb2566b83ea1d76e70c54388b10e3fa8442c8b43a8cea20e9b0816688d2767d90a5d76d3)
(k 7 10 0x37b5cab34dd70712722f1b91829e5e8fadda647dcef524612334e572f5b8698d38eade3e52c9749c6994f4b95f2b15e2363ebb73893c2d1b12f2d24e4ce3ee76bbf419b171fb2f5388a9fb1f1a63f5d72f2360ce3fcbdd6951fa474fd97844c7e5618b2d8ba8d6e2edcefb)))
(br 139
(br 122
(k 6 9 0x236106b77bbec3dd76e71ce5f89b2acbb7b9d6164a1314a987cf448ce79e9d61534587bb45f94e49d562acbb4d887aad5226d2b43d42cd)
(br 123
(k 7 11 0x28a90d550f136bb07da8cab3a9250951b56e3ed523ada755418d31ce699b44394347e428d5dd745f94e5d8d34d956cd1765393626c75add2a48c5db9cd323655976bf18653d76559d70f908558a95db9c559365db4c2a57655c3d0f3d)
(k 7 10 0x968b769bac3ad0f76a5a21f2d4a8a2bb44e56eeb43c46cd39bcb65e46cd343d7e3ad0f1568d1769b19e26d02d30758a91b19e6bc569243e4aa966bec2ee423ec4d9465db4eba21e7d9a6a321e22da6bf117131a65d9d72196835d163ed465dc542a4d351c959aff)))
(br 84
(br 149
(k 7 12 0x12712e53c3c1a66d3b56e3355e73933334538ab4b83155f1b6ab3943bb61ef511f5b95e4ddae2ec5786d43a9dce1560ba87619db3d036a9cc33b50f5587bf47e89796843bf5ce3f52d4961eff05f518ff18655c3d2e3f4a307549b354e46cd325eeb08ac7dda9692f0cf1f7ea8d6e0973cbb52d126459334bb359efb)
(k 7 11 0x43c73a1e43d9af5176335ae234cd87bfc1ae5793d43d3e1e43c36b9ca121e65538aa9719ec3d86fd1ee12f430a1cf5ee7ed547392ed713d4993d2e99a7ea854e23e8388d3f5ee832ec7b8fd4bb5c96855bde7b0f6189ec3cf51aefd21e5090f6bbfd1721))
(br 144
(br 69
(k 7 9 0x10f2ac4bd232ad7e1a625d8a8718aab87893b4c6998b0f67bd44bd2925e85a1cab5f8974dc4990ebf6b9554dc8eaab2367bf42ab2d4b84d5f9a621e6b91c2366e1f48d92c550e12d5fc2c9caaad33a8bf34c8e96b66a859eff)
(k 6 12 0xff3dc3aabc7bb1428d7e23af73f56e0fd62a1c93a16628ff4699a754a55e1d687bd457936ff15efd679bc18c1d55e5da3439c8d57b14919ceb77b85fa461774f73cf5557e9f44b8b70c67ea5d42c3))
(k 7 10 0x13328c5bbac4b51a5452d62c3c39cc65bbd48590f62896a8c96bad6efb0976289ba1f6d948d710eaf2521ff5d3190ebf4584b98c87049cd66f57b9c9392eb7998d70c635e52bf14b5193b4baddf6246b725d86fd))))))))
(br 68
(br 80
(br 137
(br 129
(k 7 10 0x4d5fea31221f4768fd4b5a2877788e87543922ed22d1eab22e5250d7689b6887e9d648bb51e1fa86a3a557f896bb47ea5ad177adc1da913acd35b85b2443bbad5608796b44a951b3c1f51b11d76d250d3b89321c1dcfaab72848aad16bf)
(br 114
(k 6 9 0x3f45e8ff3a83f9947f9de754383fa1c3dbfe6ea71d61d53751b3c1fc478feeb838eb6783450d96badde4ddeeab10e4cdfe22e539373e9ecab7b8752ac0eaa739a1dfabf)
(br 123
(k 6 9 0x55b4c48afc989ea7e88386aa4868439230d3e8439353e8ab21e1b3953886a4586ef18611739adca73a8ab22eb730d226baf41dea72dd35436723fdaed1)
(k 7 11 0x22eff08ba461aef21a3b50d2f4cf7a9451eaa31ea86a45df270e714e73bbdeb1b0ab458a5a4eb716e51b5da22dca714e45b5d7a2dcab0b768931ae8f59a92734e932b24e5754969d1dde10ea707543adc9bb5d52fd117539ae0ea6baa435cfebd5b8515395ebd59e524d11a32d256a385053141aada228eaba4bf42f67214e5baf682f51565255d5068e21cb7106ab9cc35deeb))))
(br 119
(br 122
(k 7 11 0x1167694e911daa3076a1da62dc9ca8dcf1b28aa090d0619e696504c397af672eb17aa389aa9c29d7b4195bf455849d5d2c8faab246b730e8e21aab0ab868b75e9f491a9cc39cbdc4d53a0b254d15da2a5fa2cca710e7bb0d7b0f)
(br 97
(k 5 7 0x868d14365aeb06722aa5cc50f0f26e86891a750d4188aaf50d488a74c61ef7)
(br 117
(k 6 10 0x13943ce514e29e96395472d053aa68e296a7959cafd28a49c21d4ed37ed2421e5a25a875384c506fd4b53943c96b9556d1041a9d1796845d0f396987d12743a9e961398bb4def0d)
(k 7 9 0x19e29d0e5e8ed394bd55cc45e88b156a77ed24558ed29655a9d0f0d08baf455c35223dc9ba1dca1eeab1fa3f5ef47236868d17bce4519eee598a6c48851d1c21d4693cadfa52448c34d1818911d45fc5da64dc53d2c7ea5a86a8c7ea9286afdcaff))))
(br 83
(br 123
(k 6 7 0x31c743f9a73910e7ea1aa921e619d60f73b6bb441f4f64c5374387ea44eb55b943950f438fb3988d9f6636b86735d0f2a586bd)
(br 95
(k 4 4 0x7e9ff0d10e49c43bf5fee5)
(k 7 11 0x1af1b0c31eb35598c368845b5c42ccec35e9530f10d7ab4c7e9ca3947e9fe7393873a5efd3d63642c689cafd1fe989eaa90fd3953545e627f87886bd5a633d271cb071caff1a2729530f0cf938d13950d8390d7f87f256a987d2dd68721e23a85cbc4be36d739c2a4d13950f0f7e92f43d170fd6bd250d7d843e6ab319f0d0eaa97a849cfd2c92743e6ab312b525faa92967ec343aa6e87875a5b95fea3)))
(br 65
(k 7 10 0x619d67ab3c81873c6ceb8f8c387861c3ceb40d9e87075af421cbd87b0dae1870f17aeb1d703678d340d6f2f0f57387ebd56e344f508d68bed036b8439d66bc0d9ea321a3acd722ef521a4d61ec3548ab72810f2f7eb5c87b0da2f7)
(br 155
(br 107
(k 6 9 0x458a9499670f11a394fa1ec549a2877ea8c72afc548278ce9b5ebdc152938783db9443da2fb0ff96c0c549ca1eda2fd518e51fb495f8d106199c7f4daf5ee4d)
(k 7 14 0x459a2ff0f53fcf75e8ff3dda254a068717a3fda29b1eec30a4bfe0611d525fa8730d661da871ee21e1ec3548fd1ee9b0fd43bfc879eec36887ba6c37a1ec310343add7a6717a689ea2e2a4acca90b743af45b966d17f9d45f8bf25aff81855986f70d37f9eacf2dd7a9119e5f85fbf4f7438f733d36146cf1fa46afdfee5))
(br 164
(k 7 10 0x1167da8cbf16e7b94622d7e731ee28c19df6f78e9ca9b0a3678b328d6e1caab17ab77bbac8d9d67bb0c7b8a3394d1206b38e87d986f75e845afc4bda24bd7afb7eb5c8f8eb23afd23a75c0e5e40dce0b775bec75c0d9e23a7eb9c5e8bd48b4dfe0bd5b986670fb30d7b1d0b730d7a91395ee3b5030fb8691672a448b91d5991672bfd7e3b)
(k 6 9 0x3fcf71523dd7a72c1c3f5ae2cca9395467bcc4136671d67e9bc7f9787db5d4635deed116e7f8ff978cf51867395ef0d)))))))
(br 70
(br 107
(k 6 9 0x3ecfd3ad0308798889aee2e7d90316e4bd0ebb688fb1359b90ef761aa41fabb3ad0f9797e2926f30d2ab316681a1a3e887bfe2e22f0f39da23448184566e4f8ba6df6a3)
(br 93
(k 7 11 0x45cdef70d17ea062f47bc5df6b7047da2b77e88b8ab28cfa8f2fdef1311355816e2eab0d145e1e877b917207254348bc8c3dd2f9292afb5bbac2ddf612f1f13a6f1a24a9315492f0f7bb0c3e9a2378729f4d11bc4b97e63af854966d30fabf9d8d344c4e946bf8b87ba268f5e91325459935b4ab3251bc39451ab3255997a7d07b9b95992b450eff)
(br 114
(k 6 10 0x9728c495fe48dde0d14950eff30e1e28d7eb324e8187d7b8bfa58f726a11e1850f2510ed1a5bbdd63bc43d0e4b89bcd4fef7618eb206ef3dc7ba5d36ab)
(k 7 12 0x69a0640cff99843cc5fa75adc3ec8745dfea3103559462066987d344bf4bacc4a8faa37f8a316e77acc819ee0fb25345deab759d4558f739c69bbd462dd36054cc50d345deab75854956f761a0c21c379a2755987b81dc87a594b2a5ef2514656492d2d0ed177aac20f2543acdd60bd7b92eab1ee4b8f743aa5870f))))
(br 60
(br 122
(k 7 10 0x12ecf21a5eaec21cbd6990d10ebd5d90f61aa4698d73bcea39c6b9ee2e1a687aa495bbd0e12b77b4d0f67a8c272ef698439aefd7387545c872f61eb319e28c9c9d45ea45de39c9392745bbdfa24f0d10d9cbbdd62cca92f4087a28b3db672ed5488b98645e4e8f5ebbe1e23e97d04fb1fa86aa444c4d47af45e88fa387d30e7230c7d87bbdeeab)
(br 134
(k 7 11 0x939af231035b99e2ddee12a59adccf758cf17659addfe254a915285ac43fcf649a8daefb1221ca5dbfc4ab5d66117488fb6b9ec2da169351afc3ea5626ceb4184bbfd760977f97e77ac477a8d22d30bd3bd2217f031361dd0ef78e867c0c48bf421dca49c2dc0d22ef04796cfa47cef34d0ef789826d2c5dadc2d854c7d0ef71ca4192751e26cf1ca2065b48bbdd6ab)
(br 104
(k 7 13 0x96867c6d038e8d77ebec12e87a1ceb26d9e21d6e4b496887a1e8afd6b876a5afb43d86a91ae6190e4d92eb30d71cecf3d8d733d260fd6b9df0f23a6bb9d0ea31fa81881b9c7f1fa81adc81c4d0e3bc9740d363ecef618ed4b51d0ae3bb3c968e57e8e53ebbdd6ab)
(br 146
(br 94
(k 5 8 0x4aacc61aa43ad6e2061f64e9130ceb7788f0d3479de8730c3f96e1f48f77a45eeab)
(k 7 12 0x758eb26e067283aacddf591d67785ba46063bcf71361ce7dadcab48c0eba6d087bad663fc55bddca28cb312a3ecdab70e70deb736aae071d087bfceb599151ce23d0f0debb559b42ac7396e39cb7559b6d31d1ce2cda62cca35f89b28d6e177131cf1d55d76060e75b9569106d55c3dde43cbf28c24e6f52dde4daadca7d0ab0dab7818d30ab48c0c61c3dde08f8397e49ddeab728959ca8795552ed))
(k 5 6 0x16e30c75bed671d2f4599ce26c5b99eeb14654b5df6fd)))))
(br 50
(br 85
(br 122
(k 6 11 0x28c751de9108b2464e2462275d2f50da0bbe72eb0a322d064892725e56fd1865e87ed245252347097d061aaece5def726a54858a9cf721d7b0f)
(br 117
(k 7 11 0xe533c9c99e06eef1fc2153977a2d4e45c8ba3ccf10b77a9cb727c4c729de4359e2ccef12277c354eb122e3f99e5ba8c5497a1ca7f21e4bd1772a3cb6f710f3f84b5df0f394c23f50f3dc968e5345fa244e586bbc9e41d0f10f928a368bbe0687)
(k 7 13 0x25cd307ea4539778ae9fb2372bdc4b9ee25a769fa3686d92a92ef0fd3de62a4b947b8bf8188777c35232712d779273bdca0cf3be96a334c22dca48c9dfa09cc34fd48bbc4dcfe478319f57ee57b83a9ca7d0b686a4423cef3697a728bf3be1a3bda28781c4c3bdca0a596dde8787831aba86b9472af45e95d9889186bbdeec3)))
(br 81
(br 67
(k 6 9 0x1031aefd24aff262ef25a1df313d4d17e9db0f22e3d50f3fd660dc4f16c9cbd5ded32065987ace50f779a2e7)
(br 103
(k 6 10 0x1d6ef12d8790f69bfc8785bc4c62a165bbfcd75f8d773c0c43dca1af0d394d1278ff1ce87b5d27458699cf47395de2fd0f39e06fd0ef69a1ef5)
(k 7 12 0x5f9f643ce535c4b8b8fb34c7dc5d623f4eaff06b9f717588eae710f69843dfefb5381fcc58bbedae3d47eb5dce3bcfd3948b92d256fd3a9caff1f67eb5d7e7b0917f9a63dc3ec0ced5f8d12cc0fdd72b40df623e6997e739ec832447db5e523fc7f9aebf34c339ae418d71a2833488335cf6fb8b95d0ef98cb4ed09595a063d54977bf4eab7)))
(br 83
(br 122
(k 6 9 0x3dc5465e33d177592f7e92f2f5177bbec8b9de7b89521cf77eb9c2dccf19eef89831c34ef7b83f6569cbbd0ed312b10f357e8fd2a443a0d7b0f)
(br 134
(k 6 9 0x3dc35e3619e5b952b1758eb30cd77bbec4386790efd3de26296e53ddfebf0cf2dc87898b733c877589ca1d22d3)
(k 7 11 0xfd1ca49da622e548fa5ebfe1e34c48a5477c4dd61ca7d2f5ef251ae4b8d773b4487877b4e2621ee734d0e46c7d9ded319e778bd1feb37dbac549ca8b877952eb5ec3d623fc3eb94ef3b57e0db5d7b841c3cd344c689ca43ddef71ce28e95a1eef69a1c1ecb634d4743d0e0f6cf0e68772afdfb31)))
(k 7 10 0x489fa951ee2447b939759faf54abec2456e1aeeb3dd031fe4e5de67b4d36394419ca3edae48c34779caed4bac46987535c7a90d6bac41eb0f1d90f77a1d2e21e75cb473812f3343bf61ef54aacc589ce7d9a6758cf4d8869544b9ce7dcc5ae0bd7bbed860eb1395bbddf62dda70d1495bbf45baf5eaa9))))
(br 150
(br 20
(k 7 12 0x16e951225d8bd6bac42eca34bd6e21b2f6b875ac59e262a721633c876ba8e1e8314e3bd465d86d2552229c2a576877f82c55331345aee70ef5194e146672edfe29c20e1aa37585dc953621c20cbb43a9c7fac47590ea30cf8b9de9b9884354e519b4bd48b4c1feb33bce5087339aea910e618ff28daf0d2e8c318643d14914752a970859898a244518697297648bfc7d96651b5e1abf)
(br 152
(k 7 10 0x175cb0714eff236699d687bbc7f897156d3156eb77d2c1ce8f33c5dbfcef698e520e67bac245a64e5d6ef55c4c72843616ab34dd62f5171a6cf43df6136d30a9135ca977fac427472a9dfe10aa712287a75debf)
(k 7 10 0x2064a9deff0ab81c4c7d9db550c51d6efac8eb23b03146fbaab442c48ba0677a8cda3fd1739487bbe8a1a65b956bd1fe28df6778a32ac55bbe066d488951a63ed2abdacc947f9d614eeb418ff7287fa8c9729daf0d)))
(br 160
(br 20
(br 85
(k 6 10 0x3ebacf50ba3ec747b91640cf5518369164e5def50ef2e8ef36a1dd6831131525ebdc8ec0d0e152f7618b70ba2a4b736a1dd64347baf5eabb0bd0eb43cf727a4eef40cda91)
(br 95
(k 6 9 0xce5dbfc4aa1c7ba06d724410f3ebbe6223a5d922f710e2edfefd86a9c488205770d7f87ec35aea31764750e3f5aeb3)
(br 105
(k 6 10 0x869f562911037b9de2edfe5bcec2ecff3ae1b172263b50d3f5460ce489f562cf06777a060a377bd6ba40dda1463d54eef21eb37e92f4ac539d64bdea832447faee1a870eb548f70deef33d36bd)
(k 7 11 0x2ec675b8956b91716ebd7ba6c22e5ebdd6e1aebd33dfaa70bb589461fb2f53836a451d2f47bbd56e40d9e186a919ea30fd9887e9debd7aa9e1e8302ce1f1d16e6790efd4a83eadc930fa875190343c439fe67bf56207d5bcec86c5c5da1dee970ff3d57644c952c5ae8b83b55243dde21eef7ea9c878fd6bacc3ea3a2a4b340dfabb4387ac3c44cd751c0c538f551bf59ee7))))
(br 95
(k 5 10 0x176ff4ec5c0c55d9af1543dfeb33bc92c0c518f77f90e3ddaf0d)
(br 105
(k 6 9 0x10d5bbdc588f65bcec262f74e85dc4cff1ee51bae1b1721a3fc49dde40bd546cf0cf588b77baf43bcfa3bdea2a5034e84dc0dda4c44dbd57a3bd2b1ea831137faee1a87)
(k 7 11 0x2a44399ea30ef439aea71353bd4e3dd52c30b12f5ae43c7f5399e28c435eaf75b86ba1e81a542ddd681a1eb10bd0bb4dc5d4e1ea75c5c5daf56ef737bec4e96646d0f3dd4e5b8539465dbd62e0ef2a61e344a97ba9cb31fe7aa06bb438a367b9c16f1d8191d878e733c3eadd4633d622dc618635bcec2456e2dd8606f4da750d5dc5dee28cb320659aec3b552519662551d5dc3d0e97))))
(br 85
(k 7 10 0xf53944359e2ddf683bac759764bc72c4d9e738eb25cbb8f8e793bf4488878e9d60fa76adc48b9c394fa48b3e270323a33ca721dd6618b32a4bd7ac3c0de91476060daf5548fd0fd26cb6186939be6e7d7283791ebb0fa36a457af7)
(br 105
(k 6 10 0x103043acdea28ca72cc59c0cfb5d0f55490f59a06ed08759bf4538cf20dd62edfe3dcff0a7979fe8725e49d46cf7a8a748c343acf55488f33d36bd)
(k 7 12 0x61aa4a315233c8735dfaa716e0d74abac5b9af1b40c68a0635d032ed7af74d8bb162eb43c5ebdc35d7a67bf54e2f4b128c5e90f54897af5faa7162cf1768da0645deeb741bec7a858b3dfa345177b8cf40c8ea1af723e67bf5f618aed10e21d9efd87a5c3b45d947177a859952f58785dc5dee35ca928e062c40ff5dcad4e8733dfae7)))))))))
(br 84
(br 80
(br 122
(br 135
(k 6 10 0x29c77aac4cd4e8713343b0c30e7a30dde30e6afd07b2adf60799b92a876187b0c28753853cd62ecd19a4388b88777d14ea30c4dd4fa2a7a8742bb45583bcf287618651d54ebd)
(k 7 11 0xb72bc950ff2be42a7087768fd4854eef1a630cfb4cd3a30ca72bd9a3bca74cd7a4ccbd3ace4699d62dc4b94e75af8d36282aca747b9cff99873a1cab1d55f2b2361dab78f8eb8b851a3e3f95f1b0ab9995efd738ed0bd5394576c6c53986eb186fd778428eaa725efb21a4e89d77b0c4ec5dee83075538759b93d7d8a73ec8d8f74ce6e87668a73ec8d89b7bcdd7ad7))
(br 102
(br 134
(k 5 8 0x3ec14efb6795e3edff2b0ab21dee830ff459413094ee5)
(k 7 10 0x1153dcfb0fb73a0e7ba0c39c8ab3df626eaf14ee77e9ff2b20e7f94e76b9424cf245c7fa2cd2918a71fb1b2062550e46a2dce1fa9311b157db5c2bc95b9cd743dfa1ca87c5dee1ce1ed4f2b43cd706146a0df7311ee1d70724281b9cf74e5061035594e57b9c818eb7db3e562bc7ba1c7bc5c57bb423d5667bec3d8f72550e25caf41b0c49869438f6a787810373a2d5e59a34255162ccc253a1c7da4daf3d))
(br 152
(br 123
(k 6 10 0x498e52bd6e8b86926caf558fb1fb0f61d8c6b95e618d72bc9b7ecdc43d4e868d714e757e9173444dcc26ba1ec346a1c4ce723ac9b1fa8f9dec341843b0e1e9d)
(br 81
(k 6 10 0x1cb0d3ac9b1360eab71133091b47c53c3cba3aa1daefd16e4d8936bbec1d48726e5a2f50f11a5eb947e91ad78a98aff)
(k 7 11 0x3ecff0d37f95e6bd146b95efd0eeeb0a73bc3c579f63f483758d34ddfe30dde6b1ca7f9077587fa9c75986b71563aabcd77ec4c87889a8ad346ce53ac5b6970f7794b4ccd734ceb3944b54f0f7f88343c691133bc43d868330a342bca73be1e39d3714f0f6b974165a21643f8e74b539d5fa87)))
(br 52
(br 134
(k 4 7 0x1de7fb4cfb2267fcace51de578af30d1a83)
(br 158
(k 7 9 0x12b43c999a276a0c7e9eea70b72bdfa1ceaf10ecf818d129def131fa20dee3dc830f73f50ea787b0c7b92b19ea720df615e8319e4989d43a9e1eeb067b9d0f81849b44c37b843a2c95a9c0eb499ba1ed130dfa1fa75a1e793dc49a8c61a6df6d7)
(k 7 11 0x1fb333eced0879d67dd15da11b457e87d8899d5fb4509a8189b778d77dcb44ddef35b6b446883de267f987394ad3a0a77f875578756bb44e712f6bbedfa3f4619d72b15e91b95db4913a2bc9b30e5a75867cb5170ef96b4606275ee1870f3ac75828d0ecf2be27037687595eed0ab0ba8757846d6f376bb44318ea4acef274879ae5d43a9c419ae1de8787b0dfb55)))
(br 162
(k 7 10 0x3f4ef3fc5b94e43bac3f5a277abc52469af5fe3adf7390ef7e91f3bd86579072aaef75a0c6893d20e877589721d5512e1ed4f3d6183abb4fd1da7ecf55f0f08d778d17f8689d5fa1d621d5e7576b944cd0f7f846b445ed24998cf8d9d645e1f3d7d85d26a344c38fa345254e7d887689d5fad7)
(k 7 10 0x3dd231ca4d85396e67d25d657bb43be266b9fe21e81b5df72d0cf819035792b1f73943dd60cf8da1efb3dc9ca5b036bcf48a84ce07130f787b0c29e7241a5687bae7a0758e76bcf5a303272a4a6a86bfc2bd5644c8343849bad4e2dc75a1da226675a0cd743d86f710f618a720dd619e43cb626c9320e6f3d6bbeeda55))))))
(br 104
(br 115
(k 6 9 0x21ddeab87881aad06a527a21cab40e5a29c87a3c8376abc9ca5610eb387bfc28c51c6df62db2d16d2955942cf606d7)
(br 125
(k 7 12 0x2544bd06a35b99e7ba1ea50bb5b99e12a97878bb43c879173fa0deec31567b87767bac87bfc2dc5196cee24c8d478499e424cf3374d8b742c498ea7923675a1f2f28c61bdd0609367cb446d149ea952ad7)
(br 85
(k 7 11 0x2bdcb0715e61c3c2828720c8f83bac394b733d0f528751e4529b55e20eaf11ecf75c0c47d6e26d9e26c651366d1d55efd10f438eb09721d5e275d70f0ed43852a2c8d21e96e53b8e510f0f0f243cdaaf1caeb478eb21e8189d75964879867588f578eb0daaf43d2d0639536ef)
(k 7 11 0x1de52adcd718616e43bbd063bd0772867c0dae09523e7557bf4579866bbde46970eb3d9862ec7f9fab31768f438a509d29dd63f5ae3b4fd4c498c2d5e8707ba955e539ae2750ec341867abcd70877ebfc3c92ac34b8255ee873fc1a4877facc3dcfd45d0b438b37fb5c3dcfe4b88343b0d1b0f))))
(br 98
(br 125
(k 4 6 0x1eef521eff1367f9ce075a4a5d9e40d26d7)
(br 118
(k 6 8 0xaf25c67875778af818428b2af0ef2cbd61eab0bb52855a928f1de89a0d5e484bb0779650f0f7ab9c3bccf5284850ee70f6559491565943bbdead3)
(k 7 10 0x1ce3d5a655a1c55855bdd063fe57311ae2bcff1aef74b8a50daaf13af75588315686a1c43bdc2ed0eff69c94529ae19e43d56a510e4b5ce43556af7786ba5c3bd4a57aac5d8590d34907558cc55e4849521daee77e83a90f0f34c5890ee70fd87aadea8b1ee176d37f90f3ddea40c52bdc87bd67a0877b9fed3868ef3fe5b17)))
(br 74
(br 164
(k 7 10 0xf519af711e3d56627b030b2cd3f5ae1aef58b8599aef50b26bb354ee70d73ae8a1fccf19e3fb5c6788f33daf030d72dbac7399e4adae94bf54a25eb739c318ead71aeeb25e8bbdc958eafd7a8ff3dd170a79598ccf0679e52646b5c538936b897679d59afb)
(br 44
(k 7 10 0xaf49a2e6791733d873d13d6b89321d5e45c9ea1d8683103515ae61a1a106d703f418f6b7103968d78690b9ea3d4a19e61887a9ccf3dcf59a18649b5c46cf741addeafb1ae44c3cb5d4a1ec45abc4392b3da9d9a14f45d748bd15354f5eae7)
(k 6 9 0x1233ee1aa524acd21a66bd41f70d529eab115e6b8cd1868335d2e33481b5dce3acf5334d71064bb0e1e29cb723675b5c5b8eb8bc7c66a3c61a2f0f21e6bb3df73d)))
(br 122
(br 44
(k 7 12 0x3ecab16ed31464383b4ea87a4b9c6988787bbc1fe3fb5df63bda69b05119513057bb61eef7387bbec75a1a66a2c878ef42bb5563ec73bb476c4c7f89d878bb7bc94928ab21ddaef698932ac7d97c3dda610e559da5eda61f251ee699cf131a63b61eef3ca3c7d95e34dde3dc45deefb0fb7bb4c7e8fb7bb9c494ed22d5e4f477a56ed55c3d1e45c498c68b8eb5ebec8b8935ec3dae83)
(br 50
(k 7 12 0x2bd3929c9b43c83097186838788ba2dced71ee869171ecab14e75668a326c6988f87bbc6b8973a8e730d352161ea71a67d9ce3bcd7758e77e8ef45dee3bd1787a0e7a4ac73b5c39c5bbee3645ce799a0d0f58cc43d87ba6c8f559621de73a2c39dfa6687f9cecd3f52ea73a866ac46b1de3bda70d1d629dee699ce8f16e7383fa6c8f7bbed0749)
(k 7 10 0xab25c9b1ce55a3c35e9239c47bdd0f3be628312f3bcff35c2ad362ad1ef7a494413683368a70b141b5d0a10653cac61bbc5ec5e62186f722e3ae5e22e837bbec7784dbecc37baac53897bedfa76b9c3ddf676b4e935509ca04936b8d32ac73acc24da67389cb9c7dbdd568f0937d91773b5e9279)))
(k 7 11 0x4b88134c839eeab47b341ee4d2c506a51f648c75b4c619073ddd666bed0672d247f9fa34e723f455bdc8bcac779ef394192323633dd67bbedae48cab72cc449dde294cd81852d05d67b875bb53635c45d07759ee6ba3c47a9c30ceb3354e5b88f7b8618c64996d0b6ba0df61de76a1ccf11641cf73fdf6334a5308a576a3c6687b9de6d43a9da659))))))
(br 60
(br 104
(br 80
(br 172
(k 7 9 0x1135b4bd21e7d90b75c7485a061036baddf72d0b76b8d7878d7758eb1d6d71aeb726e0626c89addef3d15626d9e40c9ba5a87c2d5e0cf898e739c0d6eed28a3ad0f5e8eb18675de65a0a34393657c0c2ac8761c3ddaef)
(br 164
(k 7 10 0x1caed1ae758d7819ee3dd7a12b4bdaefb1367f87557826d0e556bcddfa207133ac3a9cb2776db408da77376b9d5fa1d6e5768ff20c23645bf4f79b9f6d75ed1475a063fc39ccf519762a33caf769270e78190b49dff2124e8d9fc5b89749d036b95efd15657baceb1d)
(k 7 11 0x692829a9f426efd3a83be1e729f47576d14939132bc2de7ad73aeda39e3a21ec33ac46c67c0d6ed77d92b22b3744d0d21ebd113b6c75fe30caf12a41a26b77b85590e611fe61c552d0ab7588361af5df39)))
(k 7 11 0xef19e7795f18d173bdef2323645576819177bbec7d89b3ec879aefd242ff4bacc3dd0b418833e9364f4ff3dc87bb487bbd2e3f46193d3f59e1ee77cf57a474fd3ac3c3a9ae3ea3ae74aabc578ef759f615e33daf0f23a6bb9c2ddaefb4a8eb1f6879368fb5d1aa30bb3e8ef4d83f47ed652f0f21eef618478ea72bbdd6ab))
(br 80
(br 164
(br 118
(k 6 12 0xab33c93a5ea3a1e3a33d07030cd5f99e10b40d0ebf41c81b9ccf8e8ab19ea541a2c1218994b034187ea9656ef0870fea57787f26c52bbd9e14b375b8b722652bf452bbd7ee5)
(br 125
(k 6 10 0x1d6b71ae5f893134755bbf434d9b1719a34c4aade3a2fc5b97ed77ec0c33e06668f72dc9cb3dd67f867c0d1b16e55bde3b0d10d759862fd9a1d6631d6ab1d63ab31ee6999e6b8eb35d6ebd)
(br 97
(k 4 7 0xcd2f62aff0d75ebdc7b9d6ef1defd)
(k 7 12 0x4d0fe3199e09afd5ba544dc6bb9dfa7facc334d73fe6ebd1157f82ac9a66b9449d565baf5ee1750d1364d22acd818870b772966752f493aadfa3addf411ee8191b3dc9cbae1a3fc20da6eb35c558755b9a6915e85998c9b1ee7f1665eb4d9b1708715e47435b357e6326cd38190d0d75e9345ec55fe245297788ea260ca872ae4ebf25255bbc4397aff0630ba872f66ed70ef48a3a21c636bb9dfa8b))))
(br 134
(br 148
(k 6 9 0x1f6eb1a4898fb759f48bb34579273ad6e3de2608793a9e8b24e75c5c69bb5de911a63edee578f78999a3bcaf22ea3b3dd683)
(k 7 12 0x1337fc4c833bc2cd9a17e5798cb733d2a3acf519e5bd3d076523a2dc5797e5b8fb67c745f96e914a8a7a2f2d22f27778f745c819d6cf3bd075119e5062619f334bd064bd2777bb433dd63adde3fc45c33b3cfe2bcbf318fb1f6eb5ba5422eeb679ee831d68b8f53ad061566f22c939d71748bbea23ac69bdc7ba2e26ceb67bee7b39))
(br 122
(k 7 11 0x4f4ed17f1321e73aac9e9da41b3c4dc837699b172cc19e8b9f4cd3f89ccf43ae5690c7495b34c621e6ba56631d5fa95043a26ab21ec37b87eb0dae26a939f645d4622d0b61c3c93bac90a4e4cc8b9cb4d9ebd1214ac43985fa0b32acdf4116655c5c758959848f87b0d7a46d0f25687c85daef)
(br 158
(k 7 10 0x44c5799e834d44188bafccf89c8442cd33f6069a88ec0c4ddaefd90a2c908fd4d5219bacc5b8b781875addf61567f11e43b4c1d49189addeebd21e1d6fb22ef73f873c0cfb858d70b37dbac25e67bac1bebe67b5df70328a9c8af3acc390bdd6e334eb2bcd716e7b9ae87b0dfa95)
(k 7 13 0x30d1739453d6ebd16e1f4bd72c0c44c4d728cf2271712ac396a3a1fcb745c45b0d7aff06198cb74752a2acb772889aac89adcc35ebdc8987fa1c26aac75b3c75ca69e8b84d41d0f6189a9ca6128a61abb293e83a8e62727548c5c598eb5b8eb49d567d21e7bb0d7aef0ab2f5163bc7b9debd61bf44dcaec4cac9660613b4396e67c0cac965de1df1316e33cb783881c4d2777d65caed)))))
(br 122
(br 164
(br 74
(k 6 9 0x33c67b9c51966fb0eb6787ea5dae5f8bf143959aee75789735cbf39d66630bf869392ecd75195e2fcd7599fc3dc46e2ed733df69b)
(k 7 12 0x2f50b0a37dbf4738752f5a65790b3bd621a68b07f34deebd0368b26f22d2217af758bbd568f11b8b8fd7d9da294a314717408a32acb14588dac4a31faa50ab2c61a7ea45debf04d19eed19e8b1ee6b99efb8688dbecab8b8ab1dad377a6c3bc24e36bf3ec77b4d0a1ae9b3bd62b3))
(br 44
(k 7 13 0x10f3f4d34ac7ec843dceb2435541a5617b4b87bbc529561d4a317e67ac469aac6792755c344dc5d1623d7a0fe9326d255988697a8b95e599fc2fd66256755798c9b4a85194a6108f26dfa23d7ab121eed77da455852afc5f946d317e7baae1a33caf15e6326d2a254a32ad7a0cd18d7e955984397aaf19e5ea8c9e8d376aaddf39)
(br 188
(k 7 12 0x10f5890f39d567d26a4dc5c6991b5f8d312234d76bf8987d9dc8b41c3434d1ebd0fd7d9ce698a319a90a5e1e3ac5ec3e4ab30ab4796614a5e96283156910a3588ed1b5565ec3cfaef1fa1de8bc6c4e5173f9def73f57e35c6bc6c45d464dbdc95bf5f615f1b3dc3a99efd7387bbf42566198e7a18d9a7e9de15385a6a77ce57aaf1fa5e8fd9187518cbd9cace1e95)
(k 6 10 0x22cef20c778b145afc1ce87cd562b316677a6c2bcc64da540c387bbd2a5ed645294614a51c34ef5f9663bd363ecef2cc82095c3e1677cf52b39))))
(br 74
(br 164
(k 7 11 0x1aebd57bdc5b90d33435e0672a34b77f846cdeaf2ddee2367533c67ccc57a2dfabf0cd47457966335766ba34599feb781837abdee28ca18d66b86b95abcb31662cce68b7eb9c818bf33c86b5dfa3fc469fa45d36d751897136618bb6bc6c61bdc3a8b6eb10d6b8fd75a3b035b881adcff30c4e51d5bbac7f8fd5fb3566fb)
(br 134
(k 7 11 0x3f4ef3fc252af15ecf7e8b72ccaf77c8cb4a521de266e57ba94579033f45ba2ef752c4c1fdee7eb3433dfad715e2ccaf3196effbcafc26dae42d7e42d9e35d460bf81a3a40dae1fc9b759fe5b42d6e17ecd16eeb3fd66fb)
(br 158
(k 7 11 0xfd4ac758c387bbc4d96e2bcb73197a67c0c2dcc345dee3ac2f55ec37788ba6c8b8eb81add0b0eb5bacdf7390fb8190f10b67c0dfa2dcef136859033ad6efb9c96430e1e22657afc77c3c66b9e0630c8ba1e81b5c2069ca2eb35bbac818bf59b35f61aea3046ca4fa1df0f5eabc45d766ba9457b35ee30c31c0c3edd66b987290c377873a1eaf81b3dfb79)
(k 6 10 0x590b3591d63fcfb3ac3bd7e73c0ce616e77bae460c64996e7d2f457b35ef790739ce0640cbd0a5a58ef3ec1cab73eafe7626daf5d15e4db35ef29))))
(br 134
(br 44
(k 7 11 0x1765ba94a3146245a640ceb49c7f0bd48adc759eed3081c4ceb49d22ef55a3c2dd07818b17b8b177877c0dda1fccf16e6b9ef251ae678eb7689a33563497d8ef13477bb47f848ce5de67ac5a69b091559462456234d030c2f75a4ed069a170376a0c40d2776d2448bbd4abf)
(br 62
(k 7 10 0x613b43fcf73b4ef5f8eb1d73d2c4ed6985f20df7391078191f45d07759ee44ceb7791b3f4ef16e679ae0b7a5aaddeeb918ff2067b9fe5f0c645a0c3dcfd3b9033f5171312228c91899feef5f8914acbb1ee7f84dac4ab77ce5a779)
(k 7 11 0x495173b43be2e2fddb390eb558916989b35df64bcf73fc7db5d7e3945b8eb559365fa4440cf75fb5e4a0b7488d37baac9b14652869c5cab22d22bf898669d6ab156af0cf769169b1da16291296263dd9abf2463f57e26ca3206b77db5d077919a2bc2c556eb156cd0fd678ed5fa950619ab1728fb10e4db4c1f6573692745936ab1622c56e22d0e55afd2349)))
(k 7 11 0x2bc5ea8c819eeab2cca52063dc5da3b0343e6a3dd7ab11155ed641a687bfcf71a67d887a1cab479ae5521eef588ab394efac964728e53ae0e48472c542f5630f7f8971cd1515675c3dde3ac26d62ff0a32bd262fd0f136d75891c35ce55b891698d7739ce061569113636aecd71a65d913559aebd09b2fd56e50489cb4b89891156e59d94b75bbdef79))))))
(br 148
(br 80
(br 52
(br 104
(k 6 9 0x3ac3b62a7588abbe072b1f68a8ef759157b8af13d4b55f133ae068314e25aef3b55e20ca73bdd63b4fb11af7296ef61c3c7b8f710b90c0e7a3ee5ad7)
(br 89
(k 5 8 0x3acd326cef10d779f429cef759d49a93177c3cd7)
(k 7 12 0x3353d057a0e92ed0eb35e92fb097539131d67da9d2230c75c5ced3ed070d0a5d25fa8b8fd618fd485da122871da61c861a26a7d1872d186fd1fa90bb4a590645cc39cc34c6ef206778fb1faef091579ae2fce703a49030a7abd275197e61a26ef9a90313739cd77ed248189bb5dfb3d908bf3bc5392740c29d5649d0e61d2dde911de5799e30c619d6cf3594666a0e1a8b)))
(br 36
(br 107
(k 7 11 0x43c23e1ee574f1cd2a3355d4c5495997afd2ba46cfd43d2a1cd7a2545ba8da2fb04dcf4fa3b868cdd492433d3782668d73abc3edce8bafce7031fa81825e673e8fb4ccde3fcdcc310e3fa9d7a2f43ed374d9f5a2f7)
(br 72
(k 7 11 0x1171ccf71f641a2652c939bd4f0d0eb7d893bf64219eeb15e5fc4e06206af2fe1a8b0eb3de7a668bf43dfa2bc7ba06bf868cf21cc31863eade963ecc38fa543e9559092a1ce5594b53986fda483d98652d0f270c3a5bac29d0f3b123758c321e9621e4e81d1e1aef07f559861bc7d9f56e3ed9e24f1715643b0ddebd)
(k 7 10 0x3ec0cc31312067d7eabc818b733cefa5bac2fcaf7eb345b986578af4588b30dde40cf7256ef0cf4d8c37793c618a355a2cfa3ac40cfa52adc679dec30e730d1a5b868986f740eaa40c9b9cefd95abd2a83077cd5163f52a29da21063bd0e970ab77c9c42e6f0357877a7b0327b4b75853accbd10e3eb4445433d2d0eef2963f52e9561829d7a4acf59b0f)))
(br 72
(k 6 9 0xbaef27a76867aaa5d45830e5b5577c8427afd3a85f9ecba950fb296f740e7a33cba2ac26e6f8b8953ddf6b73aaf43ed6e618c33b8c3778bf116ef469273bceb34cfb2a8af29cbb0d)
(k 7 11 0x126a717ab708314f3d5e8a727aab68883869542f5ee778b71de45a15069b12a3bc8b3455622c99cac9092b0f468b33bc53a5416e8376b44eaaf1d610aa5badde7b8ef4347795e7ba343acfd30a55061de6b17af717a9e9fa9587b0c868fd9589aaccbd1869587b34ae8998a3cb5a359156062564f60695146d12f5f60ea46b444d986bd7b9317e846cf59ad7))))
(br 104
(br 70
(k 6 9 0x2cc77aac55b0c3ed46d70a2add766ba6c13dee7d86ba5d6621e25deec31f672a06395eeb7528ef3ac4dc0d563bcf73ece743c7db5d4669)
(k 7 9 0x25a831033dc5bbbd5e971ee7da6c73a9c7da7a5e837abc9739cfb9692d0af35dce7dd147396d4b8b72bc6196e9739eaa7d24a543e81f52efb6b8a721c950c53bcfa97878fb1db0f2ba86bdd030fb7b897878d781d5410e5b9af0336cb5063dc72aac678aaaddee6bbec768c53be7b0f047a8e1e6b8779ad131f6819dea341cb4d2a5))
(br 74
(br 36
(br 164
(k 5 6 0xbf39c515ee8187f2ddd6fb0f7579166184db5df68d)
(k 7 11 0x7dc3433c81b5df69b0fb86a4a43e7a5947dcf525a58fb4da341874b77877a2f3d2f50d7ba062a2a2bdc6bc0c3fbac6b9870f7dd54779ee35cef3dd2e3dc9ebacc33361e2368185bc0e26ef3f444ccd35cf6242a5a352644d6ef75f83155e5bc0c8f8579627381b5c24aaf819eecd7390330c5399e2350d5bbac46d0f3f65646d0f8b9338689b81b5df779))
(k 6 10 0x878fd14ef75f9033ddcecd0cd35ceb3783ad6efb39cda911ae5787d9aea7186af9ea1a3bc8bc0c29cc39e97a86bdc7ba1e2dc9b6b89b2ddd6fbaa8fb1ae3acd75995e6110f5990d57b0d1a41))
(br 98
(k 7 10 0x435fa8b17657acc1dd9e5f85597eed578295db49938bf1563b448a2d5ee78987397eaf136a306d96ac443ccf2fdf6a522622d7e51a35af03069a068d518679da8ba26a3488ab10f469621fae748a2c87c9443d1a10ee748bb55e40c81abca5a2a819a44b97e1a5a6910fd98c3d4aef)
(br 62
(k 7 11 0x3be1e574e52f5ee1f69b81d543bc55bdd7a17f0310f5789b559375fbddca8d1fa758fd3bd2e3acfd3bd1a35c819ee77c4c7e8f73bd2744e968d24e49c89a4eef818637bd557e20df70d1ca3954a2ccef4347eb94d21df0f3ecae9caf7aa88b17eef1ee778874dd7ee50af39d7615eef72acc779663f61a3dc5f9de5d66efd729a51b31)
(k 7 11 0xcd19a971de9b19aa71d66692e3354e1d67baacb74da0c5fb944d94e29d165989b2ccab2fdca69075aaca32bd060ab57afdca1f69b17e7da8dae8d066a2cd242d232fc7b8b781bedaea5162578b130cb74d92d1ded30eefb538819de870eeb75f8fb1fa5b9a68f0fb3b916bf16e69916a7266939273dcefa5cc47788b3bca76987710e55a2d7e3ad037dd24d291))))))
(br 156
(br 52
(br 80
(br 119
(k 6 10 0x3949a88733cab458f50f7899ff4953889936f78b8f743d869d22e6194f30e6a45dcb2d18622d1711f46d0f4b23693a2ebf3dea24b469c5d8b0d)
(k 7 11 0x3dcff30c539ef172363fdd645d2f7bbec9e82763b49435f70305fc4ca74e8cf868cd14e9d17e69c343f93619b3744da7177f89b0eb679ff0d7d889a744ed54c522645ccf6ba164dcf47f8fb67c36068b1fe7d8699ceff0d35f96e73bee920cda4bfc7f99afb9b8d739c90a6b0f25e87bec1fcb75187f66bfd4eb3089c5e5a869554b49988b4ce3a45e5a66cddfe4dc434c73345deee5))
(br 98
(k 7 11 0x21eb31a6236bf39d0f59bd44362ef709b28dae598bf33cd713655bde1afb1a65585f99e55a2d3322717738e72fdda33c5b9ce2929167c7424c8b5293651b5df7031ce768bf4e848afc44e2ed351887a7556ef)
(br 122
(k 7 9 0xab29c559fc9b13ad30a7aa8ee2ad1635c6bbac3bbddf62aca5048bb64e1ddeea769c341a673a1e972f8511954e242bf39d0f5244d5212f94ea49453ab31566183ecf4489a70d538b31ce69a1ea728dda3b443c822c9453aef)
(br 134
(k 7 11 0x3bc0b29177aac45c8b1f4a77f87d0eea70b7177b90376853a144b9467d16244cb12ca45debf1667b8b326c162814dbdc0fab14d8b148bbe2e19477122ef538b745ccf122ef76b4c51922528d328cab2c51e4d8d32dd0b4189b1d67badc67a2ed342d4e1665897c28a9c4d9a685a0cfa186b714e335a60cdafa9dd717058a9dd6ff1622dc7741bdc518f75389b2dc6358b5ccafb)
(k 4 6 0x5f29c3de7a76c5c7bb943dd0f9e9daef)))))
(br 80
(br 119
(k 6 9 0x2268726c69bfcf521ec310e44c53a2f5548843b44538d328ceb8bbfe632d075246aa3ad1306f7fa8c87988c37aaf410e8ba458b0d)
(br 125
(k 6 10 0x9b14ad33147b99e53852b3c85a9d170d0d32dc9b8e9d66bc0c4d8a766acc7b96e6b8f728e6e42c7badd06d12163dc6bc0c40cb345e7a86bad6e16ea527a8eb5d8a95)
(br 123
(k 7 10 0x8eadc4754e6198c1a6a73bc3429d9a86b94868ab2dc5596f539987324e4363a870fecd5392726d86bd153af8c34ea1a5157ad110d998af2dda30322698855c4cc326ceb9e949247132549ea26915e8d38689b2ac2acfe69a9d9b17)
(k 7 12 0x3ac5f99e5e86359ccc2be367589587b0c5f9ce11397afc4ec3ce743927226bf226e7559372169567a2c8ea1a1171be7ad72bc42c8bade5acf43dd62b289cf44ce7b1d73c0c98aaa7a875a9cc31cb31166f50ead18e9171131d6a772cc65a1fd2722ed33d59a24e75a9c2164da1d464cd273fcdc29d0e2cca3262a73fc3c21e2ed35ea1aff))))
(br 74
(k 7 11 0x31bd44adeb0b186ef31428e2e1fe8ba9c8da068bb5c8bb3d368592b4344f5af171ea8bbdc9593d8b8af96e1aeb10d27b5f33dae4bdd633e3b035b88eadc52b3c8ba062069b2dcded762bec45dee3dd0d2baa0bd64e45cfb23643682f53f831c3487bd4fb8587ac6c7a863868a58bbdc4ee668b8d77dc0d6e2447d10eaf1625195e48c348690da0bd5de44caf0912956e8bbdc5293b45d0b6bbed8abf)
(br 98
(k 7 12 0x2ccb714abf2bc5f8af7399e55a1a3b49d59bd45797e0faaf27411336b3d264f457c4d16a52269173c0c559338185fc4e2e68bdc518f74d8ab06b45b3c40d7e7bced4a435ea20649ac47b9761ad16a52061ee2ea36bbec21d3a06f6790ea30e7318ed43abd22ef)
(br 104
(k 6 10 0x10b18621d5eef18620d361ae7ba6d4a51852bdca35bbec968ed3fcf7538b31fea74e82bca340d0e67c2cb752b9c28df6226b7818fb40c81bbd3aab)
(br 122
(k 7 10 0x2fce70d367a8c7397eaf17eab0b735cf77d8899eea519e9b698911ee698eea55fc342455e5184d8faf75583ea6da6bd09b42893aaaa0afc87b9d3a17e69a14267275f9ce9da4acc7694634d361573d15e43d56ed488bf21c7ba1e6f1a621d7e55d545f8f7559453aef)
(br 134
(br 105
(k 6 8 0x1ee77922ab0fa48a8c5b9fe28dee45cf742c899da875fa94558409fe2e2c5fe3ed9e2ac19cfa48ac5de9b06688175c5df62445b95f4bd0e17675a1e2e817b8851f455a45dea7)
(k 7 11 0x5b99f0314a48bdc3e881cb522ef06ba0d6e0b16b99e834d91733c3fc8dc5d362c56eeb0b726ebef753bec24ca73bcfa0ed5799a3de2677aac559263bd0ea74288707fc0cf75b96d0b5287badd0b216b10ab8986558bbd22bf))
(k 5 11 0xd32dca72f414666cdc46d0f3acd332a9df644ca77bc5c3dd7ee50aebdeaa1d6879ef3d3b4caef))))))))
(br 164
(br 52
(br 80
(br 114
(k 6 10 0x66c544d11a668af2adfa3bc4d5fa468b0758e8559d5fad102346543c2d5e26caf15e3fa1d6e678af15e4d99acf91852e3e89a4efd24e49dde9bc0d7eed)
(br 104
(k 6 9 0x1d639c1bdced78188ab5def3d1d620c67cae06ed127758819fe7590887484818d77da8e2b1d1275b8b74d9fe0ba831d55e40c75206939175f15e3f92f3b6b8f735df6fd)
(br 89
(k 5 7 0x818eb335f67fcac7394e3ad03768a340c5bc6ceb7dc741cf157f846b9e06d7)
(br 69
(k 7 11 0x3fc73956fd1ff1717e2be2a9ec0c8a9372072f49dfaef18b0d15e6199e23546206ab206cf2e855b9ccf66a0c7e8cf7f9da86862b9c5f9ce67bb4fb81c748a8eb7f9f633cab15e21d7e730c58ea2b4f818a739cbf0e75797f5f0a77397e29693afca730dde8717e2bdce30d2777aadfb2b066c54fd9b8468bf62c0c9090efd7391540df6d7)
(k 6 10 0x30c34dee75c5cb1beced27a1a673c741d56e5f99f2b7692b4bd377dc0c4ad3a868aac9d150918da4293c34a5a4e2ada64adcefd539271ef156190320693d1c294c37ecaddaef)))))
(br 104
(k 5 7 0x20683395daa50e5528819fe9759824dfad739d463f44dc0d568d)
(br 98
(k 7 11 0xb30b369915778d309d5f956ef7b88d11b6924e7bb4c529224e91ae781c948d91b455de17eef7e8d32fc2ccaf398650bf55a369ee781a2c17ef58da2a26c455a6a32acbb7b8aaafc5fb4c489aee781c5c22d4a3bd467e895976a519e4db4c33d4ae781bb47ba2a3dcfd8685bc6d662fc7b9ce1629167c745893651b5e06fb)
(br 122
(k 7 11 0x3f51e3f57e3fccf4da2c5fbbc474bb17e739653ab30a52aca72fd1621aab29c9117ea50b29d77839e425fa7566511f612242bdc69858a157f1b49e1a0fb4d97f1711e5f9861354eef0bf8da4eb34e8eb7689d7ed54589663a842bbc8b1463dd213f52e8141853829e4293bbd562fcfb58c3477bf4519560ab939a68b53b352265)
(k 6 10 0x93bac7ebec3b54a2c53610b5553b4c4292252afc3b88d459f63ac759fb3baa8bf10ea31de5faac3bd7e5595142df649da6a70ef5f8a7699f6b148877a5cab08b468ab4896276afdca65)))))
(br 80
(br 58
(k 7 13 0xfb1ee93a9c7b9fa818ed72869af45987349d4efd7f893bf4f71fb03073c6cd349dfa395eea705b3f606ed8ea1c3f8ef6987b9deab1f6b71ca77a9caa2dc7ba2e7f9dea739bac759ee8187f3aca73ee3a3dc735e8a09cc73a9c81bedfad721624ea78e88316677a9dfa24e81a167eb943f662a2bbddaaf)
(br 72
(k 7 12 0x7ba06d307dc0e3a26c7bc9d9a3fc55986f75e84edae739ff032f5fa22ca730c61af5df151fa3fe2e3dcbf2367ba4e633f4b74a8fd19e5bbecff1561bd6e61bdd7a10e55a2c5596e6f81861a1c909ee6f1278b927539875577a744396e40c81bee3a3bc7bbee1a3bcfb15e2fcef43a2dfac5)
(br 74
(k 6 9 0x66c9d3509ab365640cf73ae3a9d03dd0e9d8e873bfc53bdcfb669fc5293ab727a10e61c753afd02bdfa8b1036bbee3a0e745bf54ac5)
(k 7 11 0x90bb5de8f22e6188abf54e2cd0324e81bbdda870eb769fa1faed9890d20675a2aed3f54a34c1fea743bf59a8b07ba9d9a2bc9b1d6938ef3f662872464d8fecd76b9414aef22a4ebfd160cd939d6ff1caf710e86bbd4e3dcef61893c2c9bc0c81b15da1d68b19e5596f032cdf685))))
(br 74
(br 115
(k 6 10 0x1173ec93a3a5d8bb8bbdc2deba3163b0315e3fb346b9160af958bb1cd66f5334ea29c9e98aaf31862abcb329d0e2bca740d9efd)
(k 7 14 0x46d033dc679ae29cd78d8bd18c53977177ba069b42c1d66b8c652d75452ee362445dbd51d7b886bacd747606b720635deec51ee13cbb40c7ac351f3dd6e4bc8196e539bdae40d9efd0ff938a5266af818a72748bcd5ee22f1b3ec3d9268bbdcfe1f71b122f71228ec0d6e0fb8ec0c4351748a3af76287b0fe3d8e6631d481a36275162754e872367d8735383ab5ca745b3dfabf))
(br 98
(k 7 11 0x20434c7bbed368517e7d9272ec737a8b734cab4d90e9d0fd4086bbf51645445bf47ea0dde05799f3b35cda83204679ae195ce8b81a94779168b85da7410eaf45bf5ce10e5fa9477a06b11de3be4ea36987ec342fc58b3e3a434fd6bc0df691)
(br 122
(k 7 11 0x97a6cb35bc6c6b99efd16e8b87e96e8f5ebdc93847966b7116cf10aa5a4eef75847af41628f48bbdeeab07ea2c45bbd1e59b9c558a58687ba8c7ba757a1174b4bd2b49c42aadde13aff21a5eb3c459daef4d877a147396e9d59b4c1eeab4294a1deb148893c5c7ea3693976b311b22cedaabbd3abf)
(k 7 10 0x11ea31629b29cab34cbf1362fc4750ed35391d33556852aa3284dc0cfda08b719e5bc6c5bc0cfd7d8cf24e8f29c99a067ea0c3f54ebb699270ed43c0c855fa94699de206b714eab21677afc53b4d6291))))))
(br 104
(k 7 10 0x4d94f2d10f21ecf76a7a21eed328fb05b156a381b165aa50fd919f64387b8f79db0c7badd4a24240d0f43a5d661f6b735c879ce8751907206b739c3ad034189b12f4b7294b47e1eef55a343968a515da1d7071d687bfcfb073cad0689c0e3a43cf79e90f11311a877292775c1c87bec21d5e1cd6e4ec876b862a0d1367c0c9587595f077289392e878790f28ceb81bbe5aa1)
(br 80
(k 7 10 0x1647d9ea3fcb2a7076d547d90b45cf4b303087cc62aa2875a1ec3969155152d2cbbc49d4e7f8ff4584ea2e0613a8b075957074ea9cc3778cd08329d1369a2c4ad0f76bbdeb2125a26e89bfcf7998b71decf4dcbf7687d0bf9d8bf2dd071039dbbd0e52d271df0367bb6aae5)
(k 7 11 0x335fe7bc841f673a04b3030d32c8af09d55b0e1eef39418dde28c3baadca8d0be3fd4e08d87c542050630e1efd778651fe455ee769fa8d72cc4698329a70f16e69c856611e4bc3c52a0ca592e6577bd42cc2fcc622d9e2671d5588344cca1cd250cf48bee5a59818bf34c418af48a042ad4a25aa34e869c94ed48965dec5))))))))))
(br 122
(br 144
(br 135
(br 84
(br 118
(k 7 11 0x23ca708547a0c21566478d339c419a655a3cb22ac991d48762da4538a7418ff25ea3a1da622ea39d52e51ca3a1c23e8eab12e4188f55c5e9e29eada7b791a62bca74192e55d84368a73a88f29c8334da6472d0e75595b4b8ab2ed0e157573fd5e11751d76872ae73a2e5ad2550c77ce68e15646ab479e43f90630c2beb287428c30b4d1e9e872bc45e9e91d142bc8725e8e91cf4eaa1)
(br 139
(k 7 12 0x55a3ca710e4794e4b1069284e9c4651b54e2ccc32ec2647b21e36a72388b2eceb1ceaba785d94e9d14ebd7bcd4117571ec53e5a669944bae56620d8622c9693a970879891e6b9d68353a0453c9d142bd4588724a8f5dbfc12b43be88329d7a25cab6689ad3e5a132a713a7b1561fc8f5dd0c30cfe4b88553c6e7b23)
(br 97
(k 6 8 0x29c9712e53cd4285ee6b83aa854e5ccbc4b897538af25d5629d7b231ae5e8a72bd421e6752e52eff)
(k 7 12 0x4e8835e8af12e57aacbd918bd7f89d2f45793a5ebfe4a8b0af1ae7bc965e25caf1ae2cc3ca555e1952f4f9193513b257fa642746db594f06d98dad7a4b4d32844d57a95b9c9a89d1b48dcd506237356987550a1e5e2048da4c589ec39ca232a649a9422d6a7cd5cebd918cd26abd29f2d1323aa5c3a97aa17f89893141942bd2472d087a3c35e6a7))))
(br 92
(k 7 11 0x12a4c9e74118612f43a0c8c5192a4b933170919e6b3538ef618a728c599deab2ec598ab62a5e2e5d043abcaba191722e55aec7fa464d62e973f8bb699177794114655c5d8b2d14228497a19272828b89761d0c8b987513f82ccea8b26459a9da645c9912e67a2d8b1d04cc8c5d957173f8852566a2462ee2f3d9386f29c996985053253b9c28d32f314659c5ddecd)
(br 76
(br 119
(k 7 11 0x4e49cda442cf4a7117271a62f88f579dc45939558cda0b9c24ea5a9d3a2acb310aa1113a5a9dda30cb329caf15e598775596c578a1618ed59a2e8e43451942cda0bcc7694f9e8ab17e55a7445956ed9384d0f69d29eed4b8a717e50a8d9b170af768559550d274a1a72ed938a5a9f350a7196fa2ccaf3ccf44e89d1f6fb55428459572714f76abd2e0d6af11b318f6a72859b23)
(br 105
(k 6 9 0x29d671d0a759bb459af49195b8e8a12cd7a4e8a176c9c59957030a7918a71da877384790eb37faec255465594e25542cd)
(br 98
(k 5 9 0x8d942bf28cab20486a3a5053a285da8b0a0a3b4748cff3b57e45d233fd2eb3)
(k 7 11 0x1175049a45cbebf22e8f2463ca821e5469512aa117a19b3d4a8cd2f4ed5084ab3429cab66cf42ed7a29d9ab10a714e7fafca29d1561e455976655f9661954e21542ed31cd412ea71168b9dabb116ab288411f43fe7257a54f226a8b89591cf4753b5422fc47aac53a04bd04d8b88f539175f64ab32a853ad3231ff2513d274b250d04459662557648d5653c5c2ac595f90d538bf2aca750bb4c727))))
(br 156
(k 7 11 0x7f9161a69d3e9daa32ac699da929deb30414e8972ac411964e699dea71ce7f92726ad33bd4e3bd86a110e39cf31a6955986288376a4422e4e77a555e3fd2518aada1b4151876a4c768ed77a445058a39d6677a755650cc54349e98a18a934ea2c77b0d42592468687d0fe6998a8b30e3a07d69a8c9a9a695186a15e8c53bc33d8a9118a77a8c3b8c54589177aadda79)
(br 60
(br 172
(k 6 9 0x459873512eef2a2698a1256861d41fcd345aae9e61c745d838a3c952866a39cd740cbba18cf2eda6bd19e55838ac433e6e3f871a19a6a145840d5679a85deed)
(k 7 13 0x62a4c629763e851d0e67b15da9124e434c36790d30de6952f4778f32471730d2ab31fe769a6778cf6292aa307f34c714794748ced778631c4c5097919daef42aac4597a22cb32f66a2468b9f51d2f4ed9387d25a2accf8ea468b156ed6292317e51956ed77ac430d7a1d5da2f477c5cc31deed348bd3bc5e9db271fe769df031da3aa5e82a1))
(k 6 11 0x598b353a1418c18cfaab2f66a3b5deb1045afc20a9cc6a19a67793516653b4cef96a7430c274974597aa70b379bb66a1da71a187694f45c0da648cf330c79bb5dea1))))))
(br 129
(br 105
(br 118
(k 6 10 0x973aacc9392e12747aa44cacd0ebb1fe4387521d662d3390873a9234755bbc21e76978bb4e942bf08f2cd3a5088754adc0b2993155626434d6542cf)
(k 7 11 0x5f8aba7bdc459320ab5ca2c5c92a9993b3c3a8b90b9559d49d4382651eab7b85093a875f847a747d5b843a8450972ab08f55a659f2f0bb4e8b33789d1e41653b393e88ea845daa48e8875da74598b3549d5162743f5425053b599d43dd274790e4ec9d4baed32ff))
(br 95
(br 139
(k 6 9 0xb724e6289d2e56e91048b16920b95bc6cabaaa831d0a33fc4eade924cb5c524b9558a1a64a1a5cc62658abb)
(k 7 10 0xa4d04f70679b89cd064eed0ab76adc1162e683278eb3c7ba4e12ea0bbc43cdddb3b13a2dcef558fd314ef4ca3a3b46296e769943b5df419c8275de62b3c588ef559bc2658a7e95593a4c558fab748cbc4e5da25c62a8d323f47e8c7372e49cbbcd61f49913a76ce46296ed79d86b98d271373594f8e9376bbf45093a33c87489412aa3b683393abbd161fa8726a24f414ddfa62a6576ff))
(br 85
(k 7 11 0x1474ecb73bc3f55e0ea20c754ca4a777796f2f45c51c48bbd160c5a3b3ca3bbdda0b9a38b948ade2f2d08f12250abc48942cf07d5253ab712276bbcb249d2f0e24bd355088f4bd36f7142cf10d58850d1d3976bbcf226c49cfd97abc7eb3c9399e1d4eeef4c877a2c5799e77a657341)
(k 6 10 0x77cec2a5dab72d20ea2ce77693c8a39d4d75488b5cbfc7796e1dac53c972cf176678a92e56f170af25dfe6b87788354bb56e2dc5bbbc62ae59e35ccf106b78b83f546ff1feaf11376ade6ea1))))
(br 134
(br 105
(k 6 8 0x8eb3c25cab67c8c5dbfc22ca72ed2a1deab29d234924e7b8c5979fe29c55bbddb391fe48d4e0875dbfddaa9)
(br 95
(k 6 11 0x3ccab19e7995633cab458913cc4d539db491de5b98a76ce4768ff3b523938978bb15e4b9de8ef3162ff07fa5de6282ff5dc8dfa1ff4148d8a28e76a372f3fc55906a3c8c28d9a4b9238dbcdde99)
(k 7 10 0x1e6a90d733ca9a38c51e6a90b17999f414edfe9725e272ef19e7b8ed3cdde7923e7b89777a6682ab19e2bccf3bd322f45794ef35486baa414ea97f8792a5def314e3cb3c315fe14ef377a652e04ca148b75a4ecf127132549234775bbd5723)))
(br 137
(br 105
(k 7 13 0x3dcb71370e7474cb3c2651e5397e2643b89ea647d4794eab778a75b8ab0952051ea767c8c33ed653e3a9a9399d84ed64458cd47d1c315164ecd5561f56e22ccf106117473abbd4ee713a26c274759ca8cfa07527672a34c84c8a32a50e9d021e676b519d516264bd2a40f69d43a2d76ff0bb7f8a31474ca9c3c93248aadde03aaae8e91bbcb708fa3b9c21c8f5dbfd52ed)
(br 115
(k 7 9 0x51879cd55ea908b5f9464ac3aa2d5e11ea928e3b51e3b5428b55c9c53867dac93a667b3cd461d41e68ba392b91a655eef0ed5b87f2dc8b5f879cd55e27250a9cb71e73577c6c172b74a9270a19cadd7a13541a9d52f7)
(br 95
(k 7 12 0x93a8c21cf333d173f89cbdcc62ee4e46d6e091bcd9a5da65fa9522e15723246aac5e4e12724f474cc8c1d6ba26576a3bfdfa48d1762a2c15645c8c5ad9b17aa87b9ecab0f655a2e8e22c4c917239c8a346de6ef)
(k 7 13 0x1e6ef33c668f354a96ff1e675c5c1e67f1fa3cc7554bfd4e1fceb5b8ff578eb1d6bd67cdc17a54bdc7bbfc4e47520cf33d932ef53877bad9e09d5497a2e5def723a3ea2eeb5b87ea4e77952751e63cdda3bcea9957c8c93854c9d1f5b8798bd2721d68e79a2e47275799e1e53711f2304f5328f91aa5ee0f3a58ed93a734124e08f9c96dee52d3916e1dcf74775c8ddeab))))
(br 127
(k 7 10 0x1662cd2a792e42e516264b959c8c2e4f7918bd22e6ea11273d8fd49c635d84cd275da65662474b49c4cccd16bf2565d87911629d7b492e4628a74e976997eb9c27495598b32f4fa1e549095599d4a489ba86729d458a12cdda22d722544aa84b90e69392eb317a4a92759aed32d31525c9e65d8bb919232d73750845946ef49c474f6f71325ca4e62aed7f17)
(br 115
(k 7 10 0x12a21d726f1462925253d278754b9e55e0a39d5064a942af54a2c25ed75195e48d7e1174715f235da641e6b19884735e92246ef073799943aa85325c8751de1955ef317679cc451ceaa12762066a117651e67397b5d52a7)
(k 7 10 0x284f734c5bafc5794e6b96e9b86688b29ce6872657e2fc5ca9cb769cbc2a5ae77854b5cef4dd422cc2666aef5fbcc132af2ec57a5dee17657a657e097378bf41a6415e8b1bc57a652e52d3d53bcddf23)))))))
(br 152
(br 135
(br 84
(br 80
(k 6 8 0xcd22e870d77d8a38b87561a0c8bcdc6688b45cc3a3861b3646ef17a24cff3a9232462766a6345dee24c7b668bd33434cbc1a4aa3aa4d0ea7)
(br 50
(k 7 11 0x41bf52b43485bbc9c92345e7a1562154f178683da9cc3186ab7ebdc3d95629c8f2590b39c53bcd024bd0b3cc23cda96c5d4a494a77fa8c85a461dc9720c8f246a78b842c5e1a5e88f1fefb0b34b92547c5c7f9e6106d70f65f8ba9e5ab10419233dac54e2c48b986814b855c8c1ed6255c5d1ecd)
(br 150
(k 6 10 0xaf4344399aef075538cd14a8730ca77785ad0ea795c2c518798ea9758bfc77815e7553cad621d59b23102106a52054625cab35c4b906a7588972ad9b17)
(k 7 10 0x4bd231564bc5c8bcdc4392359bbc1aec3978ef9189d28abd1b62e830c2408874e9172750a34c3d8c64bd0e8336a9c45d669b82c51661c8d1777879a2cfb26ac345d0626a24c8795cbc77bcc58c8d175391722ea71660b18bbbd1eab049a9cc53a866962a7314e2970ef2732b859259a8c31def7256cd11653ac64627ab113af78ba0ed23d))))
(br 119
(br 76
(k 7 11 0x34cab2d28513a48dfa974e436b3452d0e5897e34cab2fe4e1352a9f50d3f52e0eb378f68b9cea71e6a366d04369238697a10b350a32fe2e15ebf91c3451af6d217b0b48e721354b8a393bcc579ee5fc8dfa65044cd5fa2eb1748e1a0c2a35e8a68f79a9842f5355398651a259aa1)
(k 7 10 0x10b30c52b9c21d7aa117a4e89190ea730dfb4b1694b616204ab919e697028cdf6b5085fa74a708a45a868e2bcab2d6a329c30cb251d7aa1858812f647390a124e43a5d6630c42a4eb11353d986284e75eb34858cd739e687539415649724eb4ac4f755855c5c2594145d0214b43956fd3366ae73cd4689))
(br 94
(k 7 12 0x9a9faa714b40a8c9d26a4d696a116b1a6ff5188f20d3a1954e1868324e85a9d43391865995652d3949d4e30cb32ac2d89ad2c9e3fa9c5594ebb438ab0cea7157272ed6227461a6ea11237ea161552e94136a0c18d0b338fea19aa9d9a890b30cd19a6d37a9c837e9a6176518fd49d660cd26bf48bc9d4e6f0aa16251935fa831765199ad3a08a71febb2c43f54ea33281852753a8c9b86153b354299)
(br 89
(k 7 13 0x97859a63fcfb9c9137111212efb9ca047e8a18ea6451a66a087fce47ea16992fcac1350b31533171124bd233fc4bb14fd4cc342c4cd2662e19a899ac949f8a19a90b4fd0d9c8969fa811fe6d0cd2c4c73f24e85c5c939fa69c3418cab588f351875984bb4395f1b59b35448bb34c39cf33fd357ea1669a8c3f66a86ac532a7)
(k 7 11 0x96ac45192d53a0449d461b57e24ea3335029903bb14458653bbf532314a102acca77629429917645cd35187b92e7755a26b649cd30877f87b99b699a9234e52f93843a5a775a5fa4e52369a242864e0fa3349a50891cf4ca777ea654f0d)))))
(br 134
(br 150
(k 6 10 0x33c2fdfa75bbcaf97e67b5c7d94e49d9e49dae46ddf0b11b6b848d4f1b77bcc538b14b97e69bfc6291b156eb588a120cab46cf30cf2dcab75ac4539424bb351228cb13355317)
(br 80
(k 6 10 0x8b9396791725e8b9ddee831173cd46669ee46d0b49cfd4c87b8ff93bec5bb4e723dc6954a9c48e8e16991c6de634e72ef)
(k 7 12 0xd254bec214d2bf0bba489c9af0b3cc20cd7858ef79a66362d2eb17e2fdaf1b25e6697efd9189cadccf3dc548975887ebccb751b5c2c56e6791b3f57e177177bd2417f174be3619a58c5dd62fc4acd73cd132f7e895977177ba9df62ec85a5e7fce485a5e7b99f2b6999491a2e2ba77a64a196e69956897b86b9ee7fa245f8a5bcdde33cff1e6ef44c8dfb41)))
(br 139
(br 123
(k 6 9 0xaaa3abf0a31275396e89ae85b94620d1d53a26a2fb3bc14e5a5073d0a70819fa0eaa50a74a3b35f6a9)
(br 117
(k 6 12 0x66a84669572d1022ec9fac4cd16266b3c112bd20437a659a58b5d361bc4cb3440ac44c94217653b34b137b5e4e10a9b1020cb2f44a8c96966b15b8d72dd52fb)
(k 7 13 0x152972fc51b9c28c9d5f8d717aa744826dae5397e2928532146d754bec3bc4495277a5e5a0caa324f2d2657e122b133479a8c51932bf738d715149e92a72dc25ed74d8f33f8f327ad729552065a49532f5ba8c17a7986348a6ca9538a36b9492a56eb109b1bc992a54e26ca96bb343889d2c96e4cafdf71b)))
(br 133
(br 119
(k 6 11 0x132bf39c668b729ca32465a29cb75093729cb75f850afca725a5aced32942a373ce45394226496a9d7e29dcef31239ca5a4b49cc8d42eb)
(k 7 11 0x29dcef32463f5ced70fb7e99a4b453b36721ceaf79cfc058a2dce2bea77dc9dfa29da72b1275f9ce256a33346bc6ceb13249d4e39de66bbf4ca3ad1b1a727508af4fd2511d9fa9c5887dadcff39d4613a595fd265ab319e5592746dce49c7ebec224997eb9c23d5251932d33286b91b73a0c2dcd75493f9c8cd28d333723675a9d42bd))
(k 7 11 0x53a9229ca334ca15ebf4f71ae25efb34c4cafe9235d4e35c97adcd3284508b12649787335e7e8953b9d7a16e6bbec508d77dbcd23083578835d88b26a7326a22e5e896b825ea332cd44f65f2b1af3f53b9d5210e4cafc4ca56d31524cc8c5083aa2d5248d322249948822c7353cbe56e70a7918a92654215b0e7674392f5188358a9dce246995fbcddf1b)))))
(br 134
(br 135
(br 118
(k 6 11 0x25c8e8c52a68e19e44c9c97518a32ccadabe5e1e5275f97c3b9a6548a94b8ab0f243a5ea9a3a0c5198621d2755bbc3e8ca195273bd325492734c679e6a315232a1d12a7)
(br 127
(k 7 12 0x8b12f2b2ed2a5385992a79284fe938a5285a644c9529d4d54984152a314abf2f8cf24ed32826311661a9aa94a8f728cbf0fea10954b8f728c8750aa54f51186255662267f34d463ec4bb0d5249c650cf2659a4adee9717a2e92b49ca966a854e89)
(br 121
(k 6 10 0x2bc4aa5c284c24bd1344a9c4b94e0d21c88753d1344a9e6a7f12a2552e21d131427dcbd4ea90774c8a528d9e22d5e132831171343b148d8579dc870c244a5c8991344a9e6a4b68eef)
(br 151
(k 7 13 0x2fc61a84b303ca5499bcabcab1424ca9c29e36559fc20d562566722c7f23645a56832ad4e8915629cab7dc9c2854e142a74395621c41b5c50a9d86a919e2cc30a2c44d050e1136788943a054ed30d77d92735d320d741166990bf89a2d0e3ec529428b6794122cfb0b32aa6556c5)
(k 6 9 0xaf29c57b144b94e29c6ba98d30eec5b58890993b916c5a3aac4a932448f24d54750851e2689a08a551df6cf0b3a9c53a8512144fec3)))))
(br 105
(k 7 11 0x29d2655bdcb70eb93b3c539f62457e8f96922cfb29d9f0b126284a543887779574cc93a8d9e12b3bd0ea31deab7b85290250984a91de24ccf33877a1ccf41a254e4f4488833ec7d51a256f2f11f4bd6e49d7e1d72767828e5e8733cab77bb447eae3dcfe1da7dc9d1d5192717a893b522276a32ab2f3de66ff)
(br 125
(k 7 11 0xcf091276a35bcbc8e9aeeb14d1534779862b5c18cfeb797c6c97a1651d2f42ced5f8ab2fca151c518ed5fced0b103488fe2ad472f5b853a25ff2718651c77558af98d274ed6e142a730c5498aab0a22a55618a44a447f31ade5ef7)
(k 7 13 0x21d5e67a2cc312f3be3675a9c7789330c6f21dae678ef798cd7fa5c1dab7113a0b3c2268276bbe063bc3b877679df1f49dd62bea78778fa244498a1f5df2f7baac7fa163bc97a167fa2c1865e6795610eef7fccc7796f411de8598a990a33ca822de3e2ee4eed8183b98aab2dc3196eff7b8b712629d6f2f11635d3222c4c922ef53c2c6b94e35cfe6288726a992d6a777bce36bf))))
(br 129
(br 142
(br 105
(k 6 9 0xff0b79fbdc4b8b925cab678a53fd7e505691f6a15b9697ba442ad9e286adbfccf2b6935f8a52ac4aacca7a850f0f)
(br 125
(k 6 11 0x25d275f9ae9300db5f76c9d7e1366d7baac4b956294a15f8593cb3c678282a3379435f2bebf9392723c24e4e9dafdee12a9128e3e23e912865eb7)
(br 135
(k 7 12 0x51942eb2ec92aac508bb2bc57a84ab156bf9385293350b3dae6305e9e495147275799e56c49d3d7e1164c9dabf29ea11663b54631859c94ed2a9e50e17276a4ab307d5f9664497281142954b812e9550883254f34f495af0b0ed49852946ed678ed059224797693d561e502c5)
(k 6 9 0x7f9ae67a2c4887f99eed51a5c146c5678cf47dda1365bc7c5bb3c8fbde82ab2165b98a26651922c53c89126b33508c542c7fa4e51bb65a24e49e66632de82bf))))
(br 150
(k 7 13 0x43c8da1e8b21e5590f6791b5bbec92848b4e264945485769a2e1eff0ab2fd227592751891224a91d46d21e9d1fe6b12ea306b23d3a1b572bf23e08733e1e95275af5992c2c34dfe77847947275f92f2bc9da1669bbe36216bf16e579569117e3fd2e2e4892a56e6786d3bca955a8c67bae3e1468910e2957e5917e5992f216bf578ef51a045ccd44ba8e978ab25d4651c4deb30b137acbfd2f43aa61eed)
(k 7 12 0x55879e449c8725cd787d7cb733c7790faf91f5b8a32fd1367d053b05062691698a91e4d344c4d5dabf87bfc1e63e6b89eabca308f358ef43aac2cdda9710e5994621d566509711eaf769e61e3fccf43da628c4e89976c3c194a5768993e819d32ed36da41475d3e8da1468126e6d769e57f0b)))
(br 135
(br 119
(br 150
(k 7 10 0x599131155f539ec5f8875783190eaf768af21d4f0b10e28c85a1d663b48b10b76a1d5e1ecaf1029ac4c44a1d4ee7043abd1612e48abc4ba4e43a8dda2267b29ea3a1d4ef328e9188b29e6a1644e887448f33514634d2b43aa5daab09557942558ed0f34743833a854ec3)
(k 7 10 0xcd2f428d7a28d9b6b14e5995747055a257a17d3b3509d2266a2acde2f444b34ca2f43e8b366d64f30b0af2cca76693a27453b35321ceb30c33c9ceaf29d7a2747baf557230cd28c19532bf1e6160cd4cabca3738519e453966e7438a7618449528728cbf0a5a266a549e556ed))
(br 94
(k 7 11 0x9512a791064792a34d46558871a695599645994e558ab3ca2429e4e858cf0c22ca1da642c67b4e7e29c53cc33093a950c34ec4e6aa10d78594755866c2dce1bda6216699528f1ceb335cf23fca91ce7fb4e7e3fc66c2e562267b9463c9b4953341dc83157412ca7421cf7328f266a266b25)
(br 89
(br 154
(k 7 10 0x2a49917e9d28618e569989735d861fe619e61e6171da7a541b6826186d4cc36d3e3a6689739ddab91d65594b25479a8e3a3341ec896698cab18640a1e56a70950ab3ca263a1cf4b1cea32fdda28cbf4e87b079af98c870fa4eaad9b25)
(k 7 10 0xd3314951da7daa47b2163cc8b54b0c3ecee1870b4b879216a373837c2cd353a049e86f3ccac946e73fe9e35c9ea9d8676c74256be3fd5269c9410eed858c3918872049514e4a98c42aa5fe3fd23079ac88735ce71e4b20f35f25a4b4f35937c2e4b2b))
(br 84
(k 7 11 0x1da669a63b4cd4b8f3230b2ff1f625d4710a9314681538af334a376867216972167da9c7fa5ed76184ab0c45abde72d0ed3346b9ce3b50f5914e61c8c21d76578af29cc342bfe5b2b028c4bd068736a9c538439852a29cd736b0e5a34cab08753913255872d4e8952241426953a759a03c956cd47c9453dce830e736ae447a9ddb35)
(k 5 8 0x4e867a2ca730e5b3514e6186b92ec329c66a5aaf31c2c102a329d9ed3)))))
(br 137
(k 7 10 0x42cb734c23d1f3fda629cc32ac53b9c439ce5b8e753b4e5aa90b7759ee16eeb0899a83fcd646f75585794e5bbddce0ab47c8cff11e9a946e7146cf14192adda6bd1d6a097e13a3eaacff699ce39c798a35b8a773c6c2468b29d56eb0e710eff4589ab9c4096f59d572353b4e5aef)
(br 133
(k 7 10 0x1f673da4549667928451952494a359cb45e9668e9222a447942bd2be4d6d2b3518b7146cf0fb5b94e3fc9fc7d46a91fe21c939ce7551ace5ad3053cb5ae73a7e34c5794ee75e92d2841fc96a8d6ed307535d164c8d792afd661235f1224c8f2bf14ee70acade4a1fca324451b9dda53cb5df1b16624a53cb5de26e2de5b3f14e61bbd4208f4b52f59adc50b3da6eb)
(k 5 11 0x871473f16e438ea4cd25275997a77b4c17653b9c50b4d7af7))))))))
(br 134
(br 148
(br 125
(br 107
(br 73
(k 7 12 0x1471512efd14611a54a8dca1e4bf25e12a7916e76a37ecfc5392f38ad225c7322dfa53547270fe29dfa28e3c91a7139845518a5cbc18dfb3b4acb6f70a3a4ea34781e48db6a76a39f8a32dd7e3f59f030f714e1c4f246c9ebe4ac7f1be9e11aa39f99eeb0da4592a37a96518a32554e16c97a9671549630f)
(br 94
(k 5 9 0x2ec618f69791e679032d683bad2d37a6c449ee0f6eb5886f4aa9c7ea06255d6b7)
(k 7 11 0xf7152234ba918fd3ad4b3f25e295862fe465bc9c4d94628d6e2d47996ea36884d9e48d548729fa2947b51cfc5b947273dceb3bcec0f74712a539bc75adc5b9dd2243d3f27e87d9d4b21f2f1fa8794b7593f43c87cbeda1876325e71939dd4a2fc9b2dc1dd2eb11865baa426dd62fcfe4bd162c4bf4ba94528a551cf65ba8c54a9cd32d15225d6210f629fa975288f12b330b14799f4711e5fc9d6f03)))
(br 117
(br 123
(k 6 10 0x11250aac24c54a95568f03b97b3f4ed566193b52872cfd0f49a9c5e9ca52495976729c424c6f1fce295a78728a14ad3d1eb7)
(k 7 12 0xed559267912695126b109fa4d6214b3f0b1cfcf6a324e2a4913967eb18b8a930c9395234cde49a8ca3ac61ea704f40d225d8a7a441c69ebb25b398b81767d5e8eea32c49512a17a2852b5f8e881a3d7657c0f7613ca3dca710ce52c1bd0ab1255cab393adc26e8e43c54d1d4e5b94319c699529cc5c96a72b717a5490f4aa9e7acf))
(br 97
(k 6 9 0x49d0f1fa2ec1fd6ee5938a7037cb68e52a5e1e9506f24ca59fa1e294fe27e2845b97a1e930ee4aa954e24e9d9fca6850c9ce34f10a4985b50cbd6ef7)
(br 82
(br 147
(k 6 10 0xf717ed314f0f0519ee8f55850a54775b8b71265b87e91692772557e1ee771429553a4429e970e24a9fd6e5f9492d52d53b9453854d24ee09b38ade06bb)
(k 7 10 0x13f3dcb4c3c7e9cb4925e5f8bf879eea10d3878f72fc20c97629a6cf06d2bea3a55ee1a683272aead25f26e5eb781c7453872cccd308f1dc16cbe83aec0d6e08f25d6f038393334c6296e698b725d07036784797e4fd4b53a4c9290653aac688819b4aea72d1206952d823c7f41d74e538addef3b))
(br 77
(k 7 13 0xbb1a6157038e9772f176b115658a5c9394739472c9e7e97a9c81a2e02ccf36d99a7228c4f256d219c3cdb44a9692d4e24faec0e5e1cb490de9512251d7c1c522518a4aaaa3c0cce40cbd5dcbe4eb722e97849403993af5227147aae8e40cd31314765ea749844d24a72545a606279032f576729c472cc45a838abf033681226fafc0cc617c6f4a86f28424ea593ce2b55ec756ef70f37e9a6cf)
(k 7 13 0x4e4258a11c6775d0bf695b897ade0f03093698a593c8540c1c6066d20650a549d88599a96bd5bbdc2fd8a24da70f0712c55614755c3c58a552e05a4961caf51eab24dee156918559465aa24a149d243da557e1bcab0f72fd6a3e94238a4d4e051519dc4aaf42bea32f92b0317a2852b0b0ee18ca711eab9792a013c63b9a8ebd47aaca717a25cc6a17b9c56f27))))))
(br 135
(br 119
(br 117
(k 7 12 0x21c7b50a9ca98872586f21d9ab30254cd509ed4f232964954f0f6a621ca7125478ee53d4d1752850a0e871465087d39512772aea7a387729c539ec14f132c6a6a5a3e461dc3ca3c4387d264ef1f14ebd0b6d1cee28e8943c0c7b917479133dd213b88513d4e51d4b43a86d6ab0af285ee21d9a14f213364610e53af43391eaf11e5ad4733a8696c3)
(br 97
(k 6 8 0xcea115e4851350a2c294875791a2bc4396c43a2d434b127908438febd2bdee49ca73dc76a1e9611f273dc8729e26ab)
(k 7 14 0x334898b316b50a9d9a7b08b938a7dad9b1714222d5e10ea129eb32bd9a14745abc45a9e26f314b508a3d2d235792313250bb4a594672a9491a8e214bd2862e1c489285da9193817a4896c81a2cbf1da1f4a145abe8e570a54c87f14a8f3ebdc929da0f28f2069904ba0a2412ca322ed6a13e8b4d3471529dc3b50a5e92d4892d52a9ca594b53e6a47d03a39694b54a2971f16ba3a970376a1e26ab)))
(br 121
(k 7 10 0xa73b916a11762ceb6054a1d428b53abc4890e8f8a1578459daaf62c744d4ed439ee14268bdeda3f5354a8af53b0c4185798d2a14257d044bacc284d6957e88315e61a5552cd077578bf2be8e7b94e30ccf1861daab22d42af142a754845abc769a245a1d8b13)
(br 123
(k 7 11 0x1fa69cac7e9a6bb0a7668539a6cd958bd5d8bb06f5097aa775c5c35d3195a8e930a59dd4e5095e34e3a1f4831265ea9c2f54ea166854a848f152a5a0ca3c942f4fe69a9dd623e2d4a75ecd45095e4394b3b94f5f11a54d1e26ab1521a20f6974aa94234ab3f90e4baa63e26ad11535d9d62eceb46a555e2bcb52aca75e853af4a59d69506b1ec7121e6a14eeb49aa542c3)
(br 126
(br 97
(k 6 9 0x97abc49b5c418af24ca93894e1bc9329d42871061954e166a750b345495e1770735d1a47c2ee0eaf4b8af0b6a725d4295)
(k 7 10 0xa714ea10ab07158c8d2e29cb15492f48d76af0af918af10e3d956a1998bf1675b15e715a92f266cf123231174753c9c559122bd42598a38df4116644d6cbe21caf15e67d8d4f4188715e9333d2a17a2467d57d045e994958f610ebd2cd56a153b345e8539bd4b498b6a628b12637d6d9ed7))
(k 7 11 0x49c43b0c142a754854d1c2859a2a4cda3d4d5614f2133586eb14157895abc549a693a1e5e1a71d0e32714757bac768ed93850a34509a2a93168e5fc4d5644c51e26a9157271a610e518f75b9383d83da34a951a1c11a549ed4655d1e26ed1354f6ae16b9aa8c2364a2a682936b85095651bb64e16aa0a4c93a8c6291a4399b6d0671dd561325a8cf6b4986291a6711a54a1d4713a3bad9f03)))))
(br 105
(br 119
(k 7 8 0x53887509a4eb10e37b3433c50a1e2645dd69da9429d0e29d562945897b234a891a2c5ad0ea722621e4eed50a4421c28d0f358991345c41cd5d645d3b20c1e51221d43356691744c112bd2862eeb3b52339)
(k 7 11 0x20f3110e8f99e8394ecd14a25f1d0bb97c4c48977275b841a959eed012aa524d4e910a79fc749385095d4acfe3ab783bac8b8875384daf495156cd3acde57ca717675a622ed9b171425daae6a2a440e5e2862e955288925420e76254b4a6e5f25142b509fd0493d567623a9597a9d2612b1d0892857a25d2a911524aa943389548bad6ef7))
(br 145
(br 117
(k 6 9 0x5892a5b94e3344ab959efd0b729d27558af2dc49e4266a9d4226717418a72bc48542b7162ab14e242ab29cf629caf33a0e8e2dcaf2924d8fa44cb144aadcaef)
(br 126
(k 6 13 0x12233de672a5c8393377cc41ca974ab0c5f94e47d2b19ef34bb349d92e0ef1deba54ceccd418cd55e564c49fced1f0999d88d99bbde627eef72abc8faec5f94e5595e5d8af25a57bbdcb27)
(k 7 9 0x6788bb351333c8fabdca335170b54b85fa268d26d5ed78abcc284afa3a2a28515142a3c9d22455e616e9119b3f17e5bccc2fc3eaae8e244a7c852e1f4c35babc61897598b32957e1fc9148556242ab57c9dcaef)))
(br 95
(br 123
(k 7 10 0x12b05b484c646cec2269399b553d9771714a1ecfe35ca54688d1bc2bd1b470fd95a4e8215e6314f2b44e96f311a4d4af0f34c86750b347997641a94ee4cd3b07d89a3453c9cfd728af29452b9449d0336a45deab0933692a14e0fb03559b444d273da55222066d08381853cecb6950b64ab954ab7)
(br 129
(k 7 11 0x3341225aade3a0ceb789c7c768c53f4ee14a89a34fd438aec7495c4d6f2f0fd67a161bc294b124c89ae9f451ad56ed7085ad56e21c67394528fabb76c9c5b95e294abc4d064ed0b24eab226b74885b90ea510f1349dcaef)
(k 7 11 0x8592f45c6bace2a254a754447d2b57a268d72bcc3e922297137990b49c8314a9112e5195ef3669314ec5595e22c529ee6621caba5c4c2ac82968aba5c9dcaef055976a5cbd0b3bd1f6682de971f42dae1caef42e4efd)))
(br 150
(br 119
(k 7 11 0x8ba8445ca78994b619d666a0c898a166bcc579860c348c9d9a19a8306761a45d60af619d66924e224a775a4557471d6618c322e618955386f0daa755bad22b714e6192e284a755947087a3bad0614f13799272adcaa5)
(br 121
(k 6 7 0xc39fb3489a0ea704a942cd83abc1a5868993b44d4a22c9766b3c519362bd22226a5a2d4a41d3f47d2ed7)
(br 126
(k 7 9 0xcf15e40d225dc1c8f8970954ba4452aee0ec3041d1e0633e3e5b42acb781a44bb83bac15e5396e915a8579c44692250a1c2ed2e9561c9c2a4a7348a74890b20685cf485d2d4a22430cde5ba4438a956ad7)
(k 7 9 0xa50e2915ac9c49d4a49d9acf16a0e2b593adc3452242c48add6ad70695596e1cb271ca5b4c541d1d9e2bccf112b76b8a51ae5bac430d5e5b866d7c4a8ee6f5384fccd85b0d06a1206206afa399a30c66d1d2216e91294cd5daae0eeb))))
(br 90
(br 165
(br 123
(k 7 11 0x2dcbc728691f43ea45a2af15ef30891f43ea9c3ea068f2bdca23a9b3acaf1ca41a94ee11e449371d093a268fa3a457aab11f4b95e26caf35d7a44cb5c7ca4a4a41cbceec323a0af89a0c4d85b499134ecc69168849513a3a442d8a70d69b38c757a13b688da831e44194e7d14e40c634d9c5cab7)
(k 6 9 0x42e0679abc1cb2747dfa1ca2bd0615657936718ecbe06b721630c6f2de3e0b10ee369e53615e8322546b7819e6d7))
(k 7 12 0x1c55e8abcc08b57a4457b5e0efd3ac3ad5625cab1063ad1d55c1d5e2431d44ceb679071222bca32c5072f16238a7a90c74eb10697a3f135b851bf426cf25888951addaf031d66b897285861dcaf0ee57a5c44d5703a38913acaf30c29c839da268aa069b49829dca6b8794193c4eda29745455c0d4a45468a5c728a12245793b4d9c63a05fa3a442bcda8389c0d6ef7))
(br 123
(k 7 11 0x13d42871fcef0fe77a9c81942474eb3b848a257a779bc8e92226ceb0de914488726ccd24542234728ee448e51dcf29b256fd3ea4c6195e30ceb0e241abdfa47513394bd23a98ada899dd363ac508a11c55f31142cd548a140caf394a5a069177d1c5d8772bd061e4fa3bc772a4e21e49150a94244a50f27d3187911d81a24da11348a845d922895e8eb2bd52b7)
(k 7 9 0x1d606d486271f5b8a3c4c16f13a3bac50b359f03057aedfa8195128f3f4f448a3b2175c1c899132bde67e8af728a508b1b4fa52844a1c448fab748c4e062623ed1c81a94a585bc4e7251c3eade069107d81b95d6ef)))))))))
(br 156
(br 125
(br 127
(br 150
(k 7 9 0x479373b3cc6784894a6d5f8589948966c949785bbad2719a5897ed38bd242449d9e6695190b5f90f3ad620b245d127f0af0b112a966a9c42d4a18ca92a22cd127f6686699c916985b2ce1e29c4db3c2962e9daddd695)
(k 7 10 0x5bcbc5f82c5672766a5e5f0bea9a852864e950b62656685c9412a892c522142992cd9a1465dc745f8f217f4d9992f334ff27728a6c9c285461342d966896696317759174ce2b49125296b54b84999a9fc95461673329699a4aa38a8a70b539afc59b364e2d4a307748c9da628cb30a13f8669eca154a9c1648951a9616cb358addd73b))
(br 91
(br 151
(k 7 11 0x40c17e56f708141b4c46e929d9423dd37310d30c67ba449ba48a33de7634c9da4412a91afada9b81c741fe36225eec30b6cb636d70b54cd0a498ee10ad3ab8a3102d39d8408be9b0892fa4444a56068586730d6727)
(k 7 12 0x23e062fe772704992aeb819474ec1e562af99f036b90317eab13d349622c4a38187959d7c5f9673b938a14ec5f85f20c2fa4431a6ebf037bc7493c2c989575d851d5fa4c741ed4630c913fd3e3653d3b698488fe9528c3791eb10a3a4a7685966bf9388ea45571a6348bf2dcec9da85ee0f72c676a71662254611e85285ee19e9b166890f242a3d634923a3b88f57cb61fc9ea3c6f50a55d717))
(br 107
(k 7 11 0x13b276c323687a06cf09d99e5b548939398b2f14651cc58d8b49bc791464d94eb5938c50954d946777583acc53dd1c4a875a6d626f09b2fca362a965a0c551bae771722e26c97aa4c5052b14a9a396d97cb636f30529fcb50a55388b49b364f0b)
(br 103
(k 6 12 0x1431d16234d7e97834e2ea3d250f40e3a18b0309553a2ed39da942561ec32368792f14e254a152c5da614ed385b3415658937478e852a5434d4e31506b10a769b362eeb)
(br 95
(k 7 9 0x43c55bdc2862e43d26c522ed342c0b22aa4e5e1bd478b86f24e17271a6859491ef038e845deec542c29cb2d39d83da8f1725e146599da2f4d1225ac2e4ea5037903518b83fc5c8b89322676b39384089552c5da60b1b4e2f2d25a9dc9e16cd)
(br 123
(k 7 14 0xd3142c314757e4e87aac4da4e0a316e76a76989b49d5649c549fd872f14e2ac34cde0caeb40a9c1bd4e15151ccb314753629cab669862d73f759de9214ac30fe2951eab15618675994d35ad0234d4aa79d8ab1bc6992aa50de52a9d4317)
(k 7 12 0x2ae071d152cd1562562f271524ab0c518b54b5621fc69cbe3a1caa314ad39d82052252a544b4a137a8c488912d54ab19387b1bc548a13f8dea311e4b4deb17587b1567f04d95e5a49d63a4a7647d1c49ceb3b92750869d8ceb2c6a3c9e5a6f12742cd32c942a56688b8ab97c9c34e2eeb0eb49e2e79cb61ea7)))))))
(br 105
(br 127
(br 68
(k 6 10 0xa31468711721d467592c4ed462843ea8cb5a689da8c5ea6cb644cabcb45196b4b858a92f451942ef2550e670c628cb12de2e1dc954397a9112d8b90343855e5ab4c5c66922bda48b747c5baf666bb)
(br 44
(k 6 9 0x76aa430a2aa3089a1d4a1dc8b3bd46bf0a5308cf24c8712d2d8f649add629508b24c77a1e2aa11ee4ecee5e8589de2e6787733e4244cef1163bcfab114a77bb50e9b)
(k 7 12 0x5f93628c9b7687758a448789b339f44cd1509b17a487711543a2e262f487245dea10bd21d46294a35f96621d3608725e068b1461de9b589dc4389b58accbd3e8af97a57d418f9254ce4e18ccf2f63a26d3b3ac4b96ebb8bd44529852a21e9993393a3e25e2e1d71777d44a0a1f15509e41a451985424a88b2849587976a9)))
(br 119
(k 7 12 0x3349b29c49cde1754eab14e236cd3782450a5097a81c4ccdb592716244b366a870cd8d8b3122a79d8a72a6a37587d245362f52d123271464db345594e51bacde1464d9231327621d2287b3443aae9d87713685166bd4084d94f51af4deebb58519562c537130fa4d92a1f546eb142538eb518b1bad3b33b366b1709da464eed)
(br 123
(k 7 11 0x14f0a33e94e9311e508a13baac3e97a4a942b70952f4de21cb716ebd10e5ba54fa5245488724d033b53cbc3b97a284bd14e8717a6fb583ea8c9b10ea119a9523a66a5e6a25ca926c959362fe7675a8c5acbb3ae9221e76a74082557e53cec25d065492b1f2854a2671d17b27122254a752cec518ab3f8bd4887f43c4c548bd448bd4a87f50bad6f17)
(k 5 8 0x9d8eb2cd6e2957e33c21d7e6796f1d0a5678a55fc9e06ed))))
(br 135
(br 119
(k 6 9 0x439234715ec305f9667b668ab6182cd7a5086f51e5b5375c5c45d2d4c58622eb326aa3abcc36685794e43a0453d3421d4f3517e5788b53845abee68fd1e26f3)
(br 127
(br 84
(k 6 9 0x951124aa8c2f51e1548943aec2f487478994aabc2a8d266acc2ccd129c9557a0696a5c498d14396622cd1579861a4931ec8719a43cb54ea1)
(k 7 11 0x2ec1ecbb2ceb75711292ab70312e3348195ebf92835e06a510ea12be2616679079579426112e894a8bb0cd959772d5385dafc5094e2ed66890bf5295b5794eed9398c5196a29cb3508a110e5992a79578a32cc92a264aabc9704f28d16b51664aa26a1ab821d4e4ad4c4a88753d0ca7c4e5a7f))
(br 121
(k 7 11 0x50bdc9514296a9c599352a50ecd0af62947ad857aa46797e4395ec54192d28457aa54f310af4192a538c314eaf15e1ef4f21caf50dcc7bc7cfe17e9123e870957b88776abd8b1d08a9eeaf2ce3d916a731830d42cf142af10e21d42a7548bf33caf17e5d9a245a1d8b13)
(k 6 11 0x3198acf18a17e92aac2fcfa44b3e4e51c0ab28cbe796291231506cf75bb4438a1618c33f91f6286b986a915e5d8af55b165e14eeb1d6a119a6187f75af62ef7))))
(br 95
(br 119
(br 102
(k 6 9 0x8125a9510222442e2e8196a8c42d121a496a250ea72bc8ba428588da248da671543a849d9464bd3b42c4b91551bcd423cd5e99)
(k 7 11 0x2ac5590f17132558652253b4b54e1fd33508ab2dc7bcec395128aa845596f033e9032168b9e68151c9da2e55add2313096abea74d4ed51e1644cb3a6b1b79abc9695e25caf28c3b95e89a469614e21d428b25c2de96a308121e960b2879dabdca2549716ea310e8b13228516204cf0aa995199c9d845ac5321ac8b43a4606ff))
(br 123
(k 7 11 0x2acaf14a5595f4d29a6d13379a2e2674b7f9174ce765b9a98c55850d05432375f11b4a8ef35798a0ceca30f6a11419da942833b226a152aae2e7f016676a58b93315e1bd234179b144894e157030a1538893ecee8210a44cd34d23a14ea59d96e2e25452eae81881394959d9f41cc34a8c5b9da9dfeb7)
(br 127
(k 7 11 0xb5176a5cccab8aba95af030e50cf3b25b2b0ed57a0696aecc7270a39389728c96a2e9624a5ac9c9716225a8f5296ad781c2c1dc815193b25c99895a5a8dca24495095369225184d2da167d085a25464ad0b49ad41654a518e54bbb606b7)
(k 7 12 0x2665acbc5063ab703165ea52831d14b2781bb46ba262928994e3b5173b8cd35d671513b8fa5e2ee2ee513f1dcb30999fcd5ae35e2f1b3f86b8af40c548b9174a8d759c6e1644c52946d70d72962e294d74cc6d8af3))))
(br 90
(br 119
(br 165
(k 7 11 0x768632652e2f43ca668eaf1d618d5e5e8af3ad62a711357bcc57a2675aac4d8a34087728c509e5320ee3ca6d622f4b153bfc3ae8ec30b14890613b33a6c973e883508af3acaf8eb5591b396769b1fe5ea76a13c8af3fc7fc0c4d90b4ed5f1b3acb21fe55a8c7fc0d1b06785bad12b7)
(k 6 9 0xb175c5c2add71f20661cbc245ff211865b8992d857bcc75b3cc32dd0623eeb40d571303ca6c91a3848aacff30e5e4c4758eb42dfe69518619a434bfc5194e810539a512ab11285ade272d))
(k 7 13 0x3b5568590b93829617276783c9131d44ceb47c58c9c2c50b2bd068ea4e89cbd6e05958912b714a588af1326f23eb7a5c2daf0309b57841a5ca76794b28c51cd497a970b23e4be5a9b0a33f852abc978583c9bca54dc55aef30b1539352de5e90a2616e1a4794d912a30895b889216eb5382c912a74dac44dc4e5a0f2af2dc26c4d4c677579ae15e51c556f130d224d1242cb74088917aeb58a9e96ff))
(br 85
(k 7 13 0x19a48626af15228d134bd6e25ea53ad1367c0c2bd861f4910fa2dd230389848c4dd6ef0cd548134ee9b0e509a774da64fa11d728ee9b14b352dcb22bc8e94a776289b117a88cd44e6a7f1cab710666aa4c5508871f49117a8fb0c48bac30c873acee5ec751230ceb226285d67d25e9177bdc67a4e2ddd62bde628f3106f29d36578449fd8669117509132271744bac75a8e22eeb5ba45df2d)
(br 75
(k 6 9 0x16e9d8a7668205473124437a6acd8bbbc3be2e9d88fc6dae22cc345d9af31151224ac5d463bc8b30ca7a589512251a842a5464d2c4488a75487f0d2a3245431512229e965da259aff)
(k 7 10 0xcf2dc1fc4399aa367bcc51d0e2ccde42d4710b66cd54e24e89a8c51b342bf5166a8eeb8b885a8e913ad8645cc30893162eeb5bbbc93a0657866d7c53d2cfe30ca7186af40cb606f66d0445489668b5c54d2a712bafc5d461171bd462ccc329d9b5f52dd6ff))))))))
(br 144
(br 84
(k 7 13 0x61bbcd320e3addf230a73be4689bcc91b5c15661bbe46979e70f1de798977f9a62bccf3acef1ff2b35c7f8a7579aef391877c8c025c727b5094e5ed1d86f3062a868e142a7b2a9aff87cc4858ef9190f0a72661e265ae9734dfe2ac678d73bc4aa46cf12aff4b9568b0af5589587b0de6cd)
(br 76
(br 145
(k 7 13 0x1ca5fbb4728bb1869719aa7176af8397e3ace567bf4276cd44d7e26d9e29ca491d4a94f4319efd579aef319a22a5da16af2fc7718ad78991d3352a4ed4e1caa126c8d1ca6bc2c454ed5d9cb2731692ff0ab4d97e5994e30ceb4c453a44ee14eeb0ee4bb944bbce761fc9711589986693ad3106343d4ecd5092751c93a2a455870f12a25cb51da8aa84d65899ae513f7f8979d8979884d916a166bcd5eef)
(br 135
(k 6 9 0x314f740d2f1d62464e97a3aed27e989414746894f31a1850b3442885988af66d1ddef317e9885094e4acfd313f8a6cc64e1775740d8aff)
(k 7 11 0xc33343be26f320e7bc742bcd73fcef2ca3a10b769e6af1da2bc918582ce76af7994761bbc1de26244c377bfc40e16799fed7a5ad46ba26669de3351d79826962fd3bdfe292cd35c489af0b14785bbc8ebb45799a3f5ae15ecd77bcc7790b3149529c9dbbef20ef97df51da4bfe9635cef4743be266ba3a254a115e50bbd9af303eb34a4a45fa14657b348195e9177848a5cbb62bfe82bf)))
(br 164
(br 52
(k 7 12 0x4ec6bcbcf30d7798b776c742d4a7799fe1fa77cbd0b3b4ff1fe76bce96bf1478583cd2eb109a33d0b58d1dfe97cb442cff488b53b63ad30e535c25e3a72a2c50b0c8e9aea77f829d9b4714755a4433cab4589b2456a2ad86e5778cf136af35cbf3bc898ef579aeb509dc6ddea77987797e5799ee51361428d26cef57bcddb23)
(k 7 12 0x1ae3cced8ead4474cd53876c756a1da5155a1466853c75a6951a6629da31495a0a843ad03859a677a2a28c5fadd8a2473b3cca714e4390b3bde6bf276d3408f73f45591379bbc919ff151de7b8439bdfec5a08a7206ef18abf1ee779fed31de558ef79ad5629118a17ea3246af2d502589232266bbcc62a7679bfe822c4c51e62c5fe8b0f79e87158ad4678a17fbb63a79))
(k 7 11 0xa124679934ed0e535cd38583bdd6ab919fe25e7fa1c43e4e77aadda7d24e15eef918ef858b712f87abc28556ef7683b5df137985ba8462abc18b0f2fd5e50542871def32f5fe911fe7690e7995612f76a1c7baacf3508a13dcf31e73d5e93305fdad6e8599f3d3142acb225e872accf50bb6071d))))
(br 152
(br 84
(br 114
(br 160
(k 6 13 0x1fdae5bbed4a1e70f0ff35cafab9237e8c335caf879748ba952e711ee5b88f21e97588971861decd28cfb4dcb43cd2eaf40994579a28d0ab1ecca3ac872bd1aa1)
(k 7 11 0xab051bbe2ef33fc30dee0a555986ef8b853c5c52d3430d2e234a14395e53d1de611268a34898d2a17fc3c5590f29de625c8f35c5888540a9c7b94658ade2e102a32c5fefb1de23687d965e55d2743c93a1f4d898b315e816687fa1e7ea5cab1fefb12e7d9956323))
(br 135
(br 44
(k 6 9 0x8f10e49932830af4791224c8769852abc5190ebd41d04559320f633506a71fe8f5e879a0d5e6519a77855bbe462bc87798d37fcb4899ee668c32bc87a093d454d2a1)
(k 7 12 0x45d231623de5e142cd91842a9dfe314a10c32bccaa712da3a0de765142468831574b2c457bcccb4103cd2671a09424d479b142f4af38ac41948d5797b797e8bd1de7f9e6af2349aa86a2334ef18677c8c58bfc66a26f3968cf3cc619fe2bd5644d9e799ac55986498ff3cd5ef7081166697fa8c2ad061c479a84f60a725d0671499321e68340b345592e18469508ff62a1ed23d))
(br 121
(k 6 8 0x10f131df151424993357bdc6795e7f8ef5587fd2c77b352f2d12e679de15e4bbbcd78dc8c2372f539fe2c44192e3fb344690249a8dae1ae53c6cb113f4bb359efb)
(k 7 12 0x3bc2bc3ad7aef91bf416e47c5df6f712f5b8eb0b18b91b97adc23699a9d9a75b3df622ed311e2965efb7b85092f2d3edff2b0b72bdfa7f82be5efd15ef7558ff6992f0eb5b8857bc5cff7daec918cf12624c75a2a7eaf6822f51796a0c28c58b3e5a28cf73ae763f426d9eeb5e9947ba35f6d7))))
(br 76
(br 135
(br 180
(k 7 12 0x4b976af1661955e19e57c4cef509ac628f797a2e2bde628489315fea31ee798628f4799de7fa16ae44c25d4aef508fd3bca8bfc25e36a5976f357afc3bd425e8c517a29c833bd4261a585091262bfe4e3ccff3bd0a3fcfd3bd2e3ccff25eaf1fa7faf5768714e2ad5e3bc7e9df3d3e8bd448851f4678eb53af4b2bbd42cd)
(k 7 11 0xcd1f65dd3477d1c7b9e67fdcc3291a7b86695f23778cd79d9429cef75a4615ebb1decd798c57fd5c214972ed0624ea1539df5122628eaf5d99a25d272edfe2ccbf226af1628999b5791bf48b8bd227577fc543be8e9187fad52644ca71fc7b9e67fa340ef578992353bf4454fa46a46ef57866946ef3f46516251ad45785dbfd0e51a357b79))
(br 125
(k 7 12 0x2f4a10a33354e48dae2c4cd678d75f8cf1aea324ebfb4c6c7f89b5881be2ea711d4db3cd766bac4d893da65e1dc6f1436906f3b88540d462ef70f72fe2e42e563fd7619ecd1fea329253afde715053bde565d8772f4936b92724ed785851b5de61e6cf2fe46fd)
(br 145
(k 6 7 0x1de33c59afc5f99aef79c6c3fcef5899aeb15e6797e1d6bd2bdde12e53bfe5633c4b97eff3bde6fd)
(br 95
(k 7 10 0xf312e5d8a1669173ccffaebdc11b57bbde7151572ee262ecd78d8a124c669761f4658aabde64acbb7fbf41af1b799fe55dfa14e1de26f33fdee46d4702bd5e36f377835e16fd3bcf722a166d712e1fc7757bbe3644c817bbcc1dde61ddee22c777ebfe934b)
(k 6 10 0x16307226ff0fda3bbc4755651d1d61bdc3f6167fb5c8a8cf2bcd73fdfa25c7fb5c58a2aaf7b877bcceb1de83bf40af30d2c970facd15f153bbdd5741)))))
(br 68
(br 164
(br 90
(k 6 9 0x28cab7799eeb058bacf7a3a44978b741ccf758619ddef1d126156ef2fc9392ecf348bf1ee77aaccf58b944bdfa28c48e4e8596eb17d9eed7)
(br 80
(k 6 9 0x1073bd171fa759ee48c21d9b4177867bacf741d1c33d365b9d63edef1d141779fe3fd7e7e8bf14eef19acf8d9eef3099bccff3b446beee22467fa2ced1ee5fbecd2e5)
(br 150
(k 7 12 0x6b99e5fbecef0eba38fb6bc2c244489ae5dbac6ba8c35e4e69b3434d226bafdf677c5c29ca32c5ca23451afc976b858c5c87162bd5dbfc2fd62176bf5385faed5645c779ff4b4b8ef35cff0815f897335de7fc5d46f3)
(k 7 11 0x588d2bf176d310a19aa75ebec7b99a698cd5f85bafcd3518799ae619752e558ab1f679c6c79c54fd0b78e8b75f9a655bdd2626cd345455bf57b4106b9772f2fd660ef729eec355872bb4395fe6bbed468d))))
(br 180
(br 102
(k 6 10 0x1269710b3cd023cd26a325a4b526246fd3bc3ad0f37bed7aa70cf3bd3548c393d84d42c1fb0f53887bcddeb33784d155261eea70558bbbd0ea1)
(br 94
(k 4 6 0xfd46c3f61e2821ff0f53bf69687)
(br 80
(k 7 14 0x236ef0cf41867bac79a96ff53839a4e7b0a3c5cff96a1e97a966977a8c16d0b7f8799caff77afc539de30cff2dbdc8790f395de2ac7fd5dee798a72fc7bc5cf327ea3b3c51dde7baacb634c77bae17130aa1f54e5041de1f4721e395ff4b8990f1e646cb5de87)
(k 6 9 0xbf2265fadc3be265faac09b3ad5659a348397e679fe7bad6ae931472ddde45ccf3be16798d37f8879a6ff3cd418986bbecef1aef3046c5cf3519270da42c3cbb53bfd7f2d))))
(br 150
(k 7 12 0x19e9b3ac6797efb3bc6ba8f0b04fd4e9b1ae5ba8cbf14651cada8e6f53b35f6146e519b0f51ddf1721e106a36b84ba8d9e35d7e45e2612eab28ea3778a597652d2e5d1464ba965e9948997e8553bcc075a9d6a699ccbb25d62494ef29d7e03bdae7683a9e9626651a1e69d0450469ced465dd5c5f8e535d6a69d2e26ff)
(k 7 11 0x1ee75a1e3ed0f8a9fa691fabd05bafcd32ae2a1e63ce1f153f5260ab799f71507da9cab32bf57b411ae598e55587fd2c6bbed4614b75aacee1d6ab1e6729aea34985daad7a8d0b797a4621f234bc72a1eff4987bd1c7bcac0eea37fa36759eed72462fcff18625d56efa5b96761aefd34c3bcd789bac538a758c3d7ab5))))
(br 52
(br 80
(k 6 12 0xf339422eef1caff22e7fbeca5bcd463944bbcd7e1e6771f6e57bd448b8a3bbcf345b144fd4b16e6790e3ed7f2772bb48b8ff729173ede715)
(k 7 12 0xfb09162afc7e9170b17dd1d222d27b9fabf3ede6215ca650b1729ae3bd471f6d78585fb945f92ed77f86285fbecff58a445fb5e2e1deab18abf1465f9629779cb4598ff3ccfb518e53cd7e2bdee15e3cd56f70fb79a8c9a3fc8bbccd3146fb8a8599f65fb95da51c7bb5c8d9eef362a342fc474918bbdea28a86797ee576896a4e7bd1c7bc745fb9425df67bb5d62b5))
(k 7 11 0x538a3419a6811e672a8414b170855fbfe5a294935a87f8a38b9175f9f6f3508870ff21de6a10d73bde6284bf7fa46821ee7f9aea334c3fd766b8a728de6bf1aeb540c5426ca76997e2fcd352819ea740c4c52afd6a17f153aca5a4ee550bb472a5a4b4935f9a634c7d9dee55a95d1772d2fcd323a6bad5023bc6b96efb34c6b87b98d5e1cc775bad45b9a677afd22b1)))))
(br 84
(k 7 10 0x979eec321e2dc937db5c43e5e7bbfceb097a1e1e55c4c3ad0f35cffa58ff35e5e2070f89843abcfb7bdb4558ab0ab43abe1e07b934ee8d1ee717283dce29707f43ceb3ba35ae2bd0f3ac51bec97c0c7dbdd06a5)
(br 76
(k 6 9 0x8790f79a062270f35dfb3d206870d77e889c3de635df6a322a4b8af5d92f7dbdc3ddd64bcfb48dae22a87abdfe23687a073d8e8a32ec87abc67aae2679)
(k 7 10 0x2be467d1235796e910a34696ab6849cbc75c8cfa45cf348b5c57a462be5e10eaf7bbfc2ad26578cf2dc39a1d423b607131ae35cff1ae831d67fa9e960937eb5c53bfe5e1f69b0f36ba8c5aa9dee16e678f333e1ea329c33dfa81aae2635c759ae21ca77fd2c40dfe6bcbc759ae285fef70eb3dd261cd4235ccf19e33d42b716eab81c4ed289)))))))
(br 126
(br 152
(br 92
(br 114
(br 80
(k 6 9 0x43d1321c7b97ef31ee22d7f2308b328439174b1ee43c1c7d9e65590f0f34d4451d3587a5e2dc5abdc2ad16bf91cf4a5a0e27697ade360caa72bc25f274986543afe26ed)
(br 90
(k 7 10 0x52d3b5188b52bfc44c4ba8c5192ebf7f9ec6b8f74d88fbdd2ec30af408899fea710740abc1fea7a5bde763fc7f95ef707d22626bf31891afc538c34b95f0f94a4c112777795e1225d83891cb44babe1eab)
(k 7 10 0x5fa0c8b34a948112e1fe87a5cbf49849c8c2ae470f579f47d97e2bc2ae93bb526bf8981869779c7c7990e55abe1f55061bdc83aacfb9d87da8c9b18630de643a5e3e2fc12e9155c8c439570f57994103211fea31fe41d1b76a1d2e12643a2443a957e1131d1de43cd65fc8d572d)))
(br 119
(k 7 12 0xc516a55bb44387728476b9e5e91c6c1da5796ee78d855c7ca1236e797d8c336460ee50d2c57c8e27471da4bc52ddb4950a763fe5a5792f16e2529a9cd4e57b9e364bc509a7298acac19e972be4646c157539de36a12bd7e2fca32bc21c7b51955194a139a9dcef311f2bed661853b0c8f8af3597eab91935116af0c3345571f79853a522bc30a9e6a8714ecd112a38a72d66a94a8dcf0f)
(br 104
(k 7 11 0x4b92343d5e7d1563ddf625cab156af87d547b8af47c35c8d5625d2310e48d56af8784b96f1f7d99455828e1e83093a4caf48912ab2e913057a45570b48ccb2d085b3d075591b16f1f3ddf63dc95adca389779b3e4621d2310e21d6655c7e1e8d0815395e235ae102af11a25cf6d79d824deea735c45502af31833a2a4b922af5591510248a4c4691548aac4889344a9c46d0f35a5d9eb5)
(br 89
(k 7 12 0x2dd1f3fc93b9c4b43ea845aabe0e2d497142d37f8af142b725e3e2bca325dcf1d15e12d90a5cd37f8469324851f43c1dcebb1fe578438dea373bcc485fe25221d33375084cb0c5095f0b3fd6a25cbb177070484df4b4b95f0b73b5c20452dce99518f32ac7da4d9a28c6696b290b573cbcff0d666c8e5616ae70a35ac7c4a4f326442e3e875090b3cc85a1d5e28c95a968773d3e6b0f)
(br 84
(k 7 10 0x21e799ee971cf2b0d750a5a2bccf91857cd52b87a2c1af2d1e70f4b83ce1e7b094c3d262570f439754210f5199521236859ae0f6cf87cfc94a7e97a1621e1f2b73a9c4adae7f92b918468872ea8424c972e9ef3f12e25e5d43cae1ec321e2ac39cca46b3d9a39c49b5d464a5ee3dc4b926d721697a1ea723e97adc5b8b7978ab24cb77bca656fb)
(k 6 9 0x83b3d2f3ccff11a0d6cf0d2bf5aa4c43879cddae25c6b9e7157f90b2173d4557ea108dcbc5dbfe6e13255afcabb3646af24610f07859791ae972edff2d))))))
(br 68
(br 119
(br 135
(k 5 8 0x24eab488bd66c8c3b8d14397e538bd285222cd9af308710e2828725a9d9ae7)
(k 7 13 0x4eca085ac7c5baf6b32f0a7282a38db9c459564d875946cf2dc284bda0aacbf24f2319e438772f522d389d1c97853b35ce09a9daa766b9e3614b7fa465a93b69a9c43afc3b523508a5d252d4ec39af56a0e7494b57eb71ee3a92748aae272b12f17ecf8d851b3cbf2ac29cbf7fcb6262fc3dceb89aae46e50a15f9ce2843b92d458285db273faacbf8989719a53a843354653b9c55d4e0b2a166afe36f3))
(br 114
(br 137
(k 7 11 0x1e6a717651a34439267f94ea107b7f8a3a5e87a4c52ce6ff538758b109e58d2ce6a713fa58eb52c9ea367ad4459da1fc58a2cbb1e69ac3d4e2d5ee4ec3ae4676cb59eab0234eaff3cc27b3c9351896a2ced5582edff2d01a9cd6a9353824d6a769a542bf)
(k 7 11 0x2842fca325ca73a89ba8d9e5ead44399e2aca1097588ab7bad63a12e4daaccf91c1c7b92f539ae16250c8c50bcd7e16297146b5162518934b54ebf67c6c24cab4b89baaca72fe4e34450a9d0e28cb31160d34d33d6abf049afcb121e5a5ea9dfe2529aa8c49cbc4b933548bd53bfdaf0f))
(br 104
(br 137
(k 7 10 0xcf14ebd14610eff5d96e8d25e1fde61af2f1fc43c3c87bfd4e4fc8ec7d23097a1d3b51cdd6ea10933fd4e3dc9da8d6e1d6a721e6ba8d9eb51768792747441922a323ebb5b88f93c1ddd7474748fc3d9eab)
(k 7 10 0x5bbec599764da3475a1e5b94eab26e879665b845bfcd753a8435d063ac5bc6cbba49ac26ed72dc75a9d4203baee3b07558b31febb2ac9692f50a9e1e872362452f8588ecb45ac6d9e12d678fb285e71b6b89133cd723a2459e284b56bcde3e2568fa1c67b5e1ea316a7f895adcf38d85a977378f8a791a1ef7))
(br 94
(br 137
(k 6 11 0x35d76991ae8b1a6679ae1844f122d31ae7f12b2bea5b5d3a4d9cd6eb52467999e3ac97aed0f558459d70725679c9c978fed73fc95a6b0f50827ea39cc4f67bacff43c18ce60e6cf27b5d6aa7)
(br 102
(k 6 10 0xe70de2372f54d3f7d97626ea159b5c2368ebed36cf10b6ba4642c8db3df610b9fa2c6b86f39c6c378cabb7382e90e25a0c5d9bc9588599cbaa11961ea7)
(k 7 11 0x26c87b5c285ae8b1d62aacf4d84fe369b6bbec5d85dbed361ce22df71b282aac3daea71567399e34cbb33c3ed76b74d87d96ab77585db9c5db4dfe2168dbec5bad5ae6b0b733ce78d8ab87852542ff43c559073fea759998b30ff879cebb4c90742d2f3fc83aac35e3625f1b20eff5db9caa8ca1febb95c3d4e871fe7388334d9e19eeb2ace743d4e33c49dd623aff39a9d6ab1)))
(br 89
(br 164
(k 6 11 0x3fc7f9cebb16e1564ba1ccd8388da1d7e2edce1cebb7fc7425d7e25dce4d99a7fbcc739415f9425a89fa36a7aa8e71e6739fea33349ad7)
(k 7 12 0x39cf343c7396a5fb5c5f9ce6bcac4551d7f8b5126bf6b8d73fc3fdaf3f87887a1c1362a8593f87b5dcf5b13666a1e335e639cff6b82dd36439d66743c21c50b357e73bcc73aecd79acdc3cc66c3c8da1ed7508d773866a84e743c25b1d7f92f8790f73b5e7e4bd0f1ff3b4b41770f43b9e56a7))
(k 7 10 0x2ad1f284e71fe335cf2b19e284936b867946d706567b35ce8b0934b8959e6ff087cacead721e49b342e8ea875090f025cfe1e46d0f95b3485895cbccf4fe36282cf4a52b0cb3587b5dcea70f34d8cf6686691551b9c936b8cd0b78da1642d0f2dc8153b5e56fb))))))
(br 84
(br 80
(br 148
(k 6 9 0x1d66195e8d27e751f639e36858c38fcac539de48d5ef310b4591b5390b9b8a33ddf6d714e4bc8729d5e0a795a4d356b92310ea71ee43bbd870f)
(br 160
(k 7 11 0x77d1ce51ce3dca5a669da1dfe4bc9aabcef3fde7150ea39e5621dca21c43b9c21e5eb76b8e735ca71fcef1eeaf79c6c5395617aa725849b9cff6b841a9c976185d2347b9d55e1264adfe7526a29e56779750f0f10e618d74996e29cb735caf1ae4d61e872e8e643ca3bbc9a875a3abde61e63abbd0f2be4610f0f05d43b5c5398657bcc5789321d4e619d5ff13)
(br 52
(k 7 12 0xab1fe3be46b71fe918a326e87a1c21e799750eafa7a2c5b851a4cb76bbec48dde13743cba7fa1c936b841c8c43cba8757891abcff085a0e6e7db5d6ed124648d0b44e8e2bc48d4b89bfe5609d9aa1c1ee267b92b4d50e51bfe1e46c2ec3c459ce7da1f2f08b8aa1eff0e790c2dae43c3fb5caf21e8abfde6a711f27aaf859137f85387720d6f2f7d81d55e77d1d2b91822d5f133dc978a79aa1e1ec3)
(k 6 9 0x106c335c6b8d730d3d30a3453986234e62acfe44ccd30cf6650f342dae3455e22641c2c879df23619d421cf335cba44d15468619f72f087a4c73a1e872bd4f0b3fceb71))))
(k 7 11 0xaf256162af8784cbfd0b6ba5c21c4390f2e9623bde6af45875bbd0f3dc75937234caac4381d4ba439e61a4879c4419d562af0ba43b5d16294d74cb9c4591e35cb743d061a4919947f8c32be46754b83ac2c6195e1dd0e4d97425d864d83b9d48357c8d5643cef1fe1ff0f6bacc439865b9ae830eb3fc87a26d74e9139e9dd1ad1))
(br 76
(br 104
(k 6 11 0x2bc8a91d3ccd74ba1c6ba8c79bdc2bd46ab1467bbec142ff898972ed0e17a5095e8728e9e1e6619fea12bdef0f0671dd9e5395e0a157c4c25d5eef35850a9c8797650abdef23)
(br 98
(k 5 7 0x932846bb9c51879a84e75f8879e6a5246eb55bbc878d37f90f778ff5f82fc2a8ca875dbfdceb3)
(br 80
(k 7 12 0x8d15e35d4666934579fe899e66b9941aebf10e578872bd7e1edaf350ea799af219b82bcff799943fd465f9d6921ce6ba1e4550f7fa8d4eb318621dfe2cdce1cc6144ccd6b83f8eb3fd464d1466553af4919da48422dda164eb13a38e70bf2aca376c4c73c56563fd4139c28d7e91c4c739355f8bf91c6de612366986bd2a230e528acd61eef)
(k 7 10 0x25c7fced1f21e53d235b487977375fabc1bc9590cf31cd235790f0a790aedfee715646da62ac4551b79afc79c3d5e1dad343c48cff3b5a612f2387d5490923579668d8f8a5c8c398ed48d9a5fc6c599da7fa831529e91c3dceef))))
(br 148
(k 7 12 0x26e8d2d48d8959e72357a3e0f357a3453a45ce15630d1aaf39e1eef1f647d7e29d6a2fcab2ccb529c519665ac7c3592eaf87b941e687a9457a45dec517e6ba6e3ccd75385f95ef335e9223ef335c53c3e6a16e2bdce1874b39e2b2b0eda09ce15ee72fe36f308ba78f761c3dde30ca72dc29c2eb5ed643e8e1d6671fc732d56f2f0912163ee3b2f47d6e245ce77a1ea31de53b357aa1)
(br 164
(br 52
(br 104
(k 7 12 0x559f6911da1ae4d3b54642d1355a3435cef798d749c49cf3769ce1644c4ba1ca311521727438f342d1551d3c458d75185195f1d35e2a9397429dfe79bde6e35d2f3ddf6a110b476a22970b3a853936d74762ab5)
(k 7 13 0x2bd2f23a6bbfd4d2acf309a3a893c4cb712724e7389afddae525e14e2d56f2f3ce361fe79a9cc32d6268a87988b3cd7e28d3b3ce9669c4ddaef1ce34cfb9787fa9ce73ed4629cd3898d73bc30cd78da3a6f4d47d87f5a90b39adc28d1628c8b53986ffa58fb1f70b3fe4e42cb73fd1d0a730e97358aaf43cd16285dac5))
(k 5 9 0x66934651d566226ed455df71073093d54d797a763624f2f12776bbe2635c77bce2b41))
(k 7 11 0x65106879768d28e8ea1eb516a43d13579139db9416a559a74b236979d8d32ac97234b58f849d1557c3dceef102c51f621e8325cab0832acba62cb43b52e559952248d0b44c87a8c87a163bd1391aad1a14653984899de5b9462dc42c9ad74d8911d54f4b217271ca87a3a7fa5d6ad1)))))))
(br 148
(br 98
(br 119
(k 6 9 0xaf3ad1f0e757957070e748d5e2dce71ceafa7a7675cac5f8a12bce78abcc13d45aa55e22a22d52afa7879a2c76aae4f0f)
(br 129
(k 7 11 0xd720ed303cabca18e8a16bb9c39daf3711d6792735d7e35dce2fed6991ce5b833dae8e9be5b33137908912ed0f9388faadd6115211ce96d263aed21e7392f39c73c9d7e26e7712259d248f9b4a38bf4be3a28f278fa556e11612ea5a492b1d1565bbad9e39c5fadc25d4a54b3daefb)
(br 89
(k 6 10 0x872560e5f8891e56e29299255cf1d1a65bbac24e79498e71cc973789739d52af15e5b83392f1d3ccbb7383ca4e1eb9)
(k 7 10 0x7d1ce759ae1cf2757a4485a0e2642ea86920af2ea85cf1d1ae67ae46b9ce8f816f4f73b5e1615ee734c5ba5c73aee0e2fcb735c73abc8f9ae739f6971ae5b8b935caf2ddcf1b15e39daf0f95a5487887bb4bb738b939d0f679072ecf34ac95c3c83a1eed5790b2850f10b27f0749b9c991e673852a5d9e454a5a570f49bedaea9))))
(br 92
(br 158
(br 135
(k 7 10 0x24eed22c769865a8a124e9eb30af39e6a7786b92eb328586950d7498a15391f053a4c875097433cd62bcab8f9668d76891cb45392e43a843f99e4391b1ed2b4bc7d86a91da2472d618af06f968f293a788f95e2cd274f1562ac9e1866b45967270af8589761b5d6ae5)
(br 133
(k 6 9 0x8b40c5f9238f9cf2b12a15e4bb9d66f314f4a8a730d5249ca7d2c485872d296b514b4b95ee759859ad606d708fb0e5a55893abc5392e57b5d6ae5)
(k 7 10 0xcf0cf9da4e991ae35d9eb519e2cca9395da2acbf33cd75ac7c8f91647d2a47d524b52325aef40d2229e8fb9d235d8e76bc1c678ef798bf186d733d6a2552b2eda640cef20683186bb16e818c32de42d723e778d75a97ee5968993bc37926950a153aa5ce117212ec59bcc5b9de5fb96471b)))
(br 164
(br 125
(k 7 11 0x49afc528de9712eb704bb3de66b8f714e6b96f1b42d1f95aa416abf29d2647d2f126795b8b785b9413f79a5cbb7383cb956eb31ae1ec891b4369e4954bd6e2dc6ba5d2f16e95678e71265bc9c5bb5d7f03)
(br 150
(k 6 10 0x3947b8fbb42fccf35e3eb512e59830daeb35a9df1b0e55a8b735d870b1526b96616b03186b33be5e14fa3897b5a2c2ea9cc32d6422cd2b07)
(k 7 12 0x5ac0c2d606912ec5492a2a495508b56b8d72ed663cdde236a73b459ad6bee7053c6dce46cb56b8e73dc4592aa11165a96ed75f9151ca79c6dde12aa13b4c30c3728d759ad63f4b0a79ae8b0de990bf5da3eed468578f37797e6b90742e9e8b0ee13465459664aa645486517566a72568e9e6ed50837c1c5797e6bc0c0deaf35e16e505d6bacd6b37)))
(br 182
(k 7 11 0x12e66c3c6195e73bcc1e5265bb5c3ee3e39de64dce7126fb6b855cdcfb1f63dd871f87aa48796e23e73d765e66857c2c2de36e70972ddf691c7c48cc38f9cf0f4a83ecd773c6c7dc7c3b5ce8fc3d532b0ed73a5a8796a0bf5ab9d0f959333b4b59b8d72dccf0e749cd7a1afdf61530f0956785492b475bbec49966b58fc0c46d1f9591b798438f6e7142f315293aac43b0e1eef)
(br 74
(k 6 11 0x91c1c41d2610e37c3d5e1433720f230b75195e4ad2e2ee0ee726a39e570f3ed3c4b4e748e0e4ae1f3312e25e0e918bb4ac2563da5e467bc7e1ec3)
(br 62
(k 6 11 0x10726e1cf215a90f35caf2fccf4585ba8cab36c0c47ce78e85195ee77988d11ae75d84996e9aa425acdc81a168f89724e42e76b93587acc3ecb58f895abc296935ac7c55c0e1ee5)
(k 7 13 0x21cf70ba7bad43bcba176427ba842860e0e76bc1c7dc7c53e6b0f21f2b54885b5ce71af0711b1f26b0f59887a4dca23e739430f77846a2c5091aed1ce6796e2dd461b57efb17e67ad606350da2566714246bce4211af311b0f54843d6a890f650cfb5587dafd265b9e5ca4d))))))
(br 158
(br 80
(br 84
(k 6 9 0xa70a2c1e7ec318653abc4fc9fc6d86246af758af30ca766a0c47d8630d5e3dce766cac2bca76684aa5c4b8ce958679aabc9aa9d870f1ce1fd0f4392624cb77d83a8872ec2d4e46d1f43d86d7)
(br 89
(k 6 8 0x40d4523ec316eeb3342be4e2fd9af324e24695618a72469566c3c9085d1d6924849a282398b74d69e7d29ecd4a89ac9ceb46c9ac3d4ed7)
(k 7 11 0x12712258d9b071ce83a16d70eb839e62ddae51c6f48c759ae93adc91b0d221351ce6f24daf4f10b46dce7348d9a47cf71637db5c66b9c5755e619ae4dce748d9b0b19a61c3e569515e2bcbf398839ceaf9d82d55e42d7e5b8b74aa443ed2b0f9382ae0e9babc4aaddd616ab739c90a0c485ce17f5d2d6168b1167d90b26a379f6e739a55af03)))
(br 135
(k 6 8 0x103206a5282a7abca085da16af1dee7a7b34a09037d9ee26ae7a7b5c8f8d729c468f2b308d8faa52617685a374f3dc3bd2b3cc8d5ec3)
(k 7 12 0x39d3b1cf271f71f075b4ce748c81bee8e2dcc348ce75d8fb39daf0714a2dcf357890bcca4b3dae1ae599cd8624c3bcb379abe46246af28291b341bc99a4b5d7e166a7698a09f4cd14126aa739b5dce40c539c4b30b733e923dccf2de3ec316e67bac2d89796e5a4adce39ccf81b5df71b1ae2fd5e818d7335ce28aaf1cecd30c73bcc53dce7db5d1a3cce512ed70e5939aefb067a4ee535ce691b0e5b0b)))
(br 74
(br 125
(k 7 12 0xb30b733d4a75c0ca396e7986f2dd220599be5eb733dd639c54b3c538a92ebcc6f19e978631be9eb76b837b5c54b3cf7072ace9e7badd862fc8fa5e93adccf0b733cf32eb5d4b1b1866b8b71ca5bb0c4996ed716e912964f0b16e5e85ba6cc35989339ccf2de0659c93d2c4989b5bbde822dc61bdc498de730e67b92ea5cacb31ae24d7e5bc0d431d)
(k 7 11 0x19e3796e91334738e7458e74cc744bcf32dcb316ed75f8a114ecd2bc5bb5dcf1b0eb14291142a51431d14e29d1249d4ba7b5e6f0b15e678cd1af4b5f8f733da6335ce25c6b8b314b0b4b9cd871f16e618af2dca729e5492e2451d35ce6c30b7488af2de3b37508cf28eeb19f1d69859a1c19e6f8eabc2bcdecd1269a93215f1b37b5dcf07))
(br 119
(k 5 7 0xeb33448c8475a7707076b34c38a8e78dcac29636f3)
(br 84
(k 6 8 0x3ed6eeb1e61754e47cf376abc8392f47d6e1e72d579eec30ba3494e6194724c97addf6d70f335e6e41ca73b5cecd)
(br 89
(k 6 9 0xc33342a8ba1742dcf2449349630c4bca775a246195e993ac746195e1dabf66bcc0de8fd2d214bccd1a8932dc9ad7)
(k 7 10 0x932eb5d2710734b3439cd72bcbb1d156738eb24297c756e2d54128e95cdd5e0fb5bc9c21cea21cbb1d5f873ad42dd7efb6b8475ceaf12b6684392f499744d8eafc5797ed745c0c698873354e24c24e3aa71d66686f8eaacc37b8cd7385a9f69114e5a89b7dc7483827cbdf6eb5b94b217371eefb1f6a711f3ece6126fb7bb0c46e5e90addaebd))))))))
(br 144
(br 92
(br 158
(k 7 10 0x53b3c4c99ed71226bafc8f99ed32269d8b751daf2d0936794b09549c4d7e0975acec5fc4e6ef31474c94e42dae9381024cabc81a96976bc2e9e53c35c6ba052eb50fa40a9c79a062068e999db9c41ccfa7a4e16f4f1fc45932bf50a5a13251d9f4f0d240933132cb27579277383cdee73abccf0f33cbbe7723)
(br 98
(k 6 8 0xd31764b8bb57b9c4b8e7439561572d12a4bb9ca137ccc5599e2ae5e858ef2ac8eb3e468b0f7475563bccf23a5dbfda6556462ac554655dacdce99)
(br 138
(k 6 8 0xef1fe8b256d31fe41e3a958cf3bde6205aeb502651abb19e9db5dfe8ecdc958f72ec2ad5f2b25689bcec323)
(br 38
(k 7 12 0x11f2167f90339e5e4ae9a630931a64ba054e5a8919fe97689873b02fdfe73d563a08b7fa16bf2d481b9dae3fd2308fbfd23aab9d76991077297641e3aab13b95a6e8fbcc2ecff3ccd79b82ae0ebb4acf3b086333c6b9769948cacbcc39d325599e7fc0eaa0f34991a35d0b116f334ad44ae5e35e164ed0b79a669365)
(k 7 13 0x1613cc46932650e74c89bd8de607720e5eab81d541dca719dd614e6d19da63bcbf33cd71ae1a542ff45959142690e753a049e1a28d079a06767f8ff68994950f37fd552e123509a4810d2a706daaa659a3fccf2ac1fed32fcd74399f4f2ca8e875a9f2f47411cce6bbfeaa9911d55b46061568d2d42d5024ad847399e79847d332f0d74ccd6068ed547351)))))
(br 104
(br 145
(k 7 9 0x16e5592b579a4329555584bcdd135a889aad1a2cc939d64baac4ba3a25eaaaf3cd642ee0e3adde678474e6a1538c314eff4b8e54745564e5daac539de9757a642ad36555862ed5557846a8650d84419773d0af83d54d2a9)
(br 90
(k 6 9 0x6bd2e1679a3a23e7fa266bd2c7f9ae9392e1aeff81cdeb2692262acfa1e74148a3a2bc679fe6ba967349c3a89b6bc0eb279)
(k 7 12 0x1594ec83c7444cd734a3a2269dadc5b8af7591b6bcbc29e26f304b95e993e88a9a522ff079b5caf2dcff1ae579fe9922a2bcb73a9a6931d9ba84968bb4ac628fb039b91f17707618245df032ab0720679cde4e12276d1ccf0ea48bbca3c2cb283cd64a92ea1707758f32a418a79ac95954976260baa10a15799e7920e41d3767a663aab)))
(br 98
(br 76
(k 6 10 0x103778bf89a0c818aacddcebb35c89a92aa85f89bafdff0323e9ba92e75d903176e76bd6440da622c7f9dd7e2edce911ae7fa0617737738ab1eed30a140e9e7bafc5d95659b9e931d)
(k 7 12 0x4585f9ce8b4a8ed22d431d1fea090e5059e17e73a1c57b3d1691077ac54113b5890355a0c5bb5cfa2064a9f449d5e819ce8b3b4161579d4cf4ad6439ccf2ad17498e8498eea3045cddceaf0a32bd9e39c4995ecf45d252279038abd5635dce0872bceaab39ddaa9))
(br 80
(br 164
(br 142
(k 7 14 0x9d9e65d07fa8c7f6b8539667f93d034388aa4e81a1d5e29cbf4ecf339cb73fce6619d413a874589d146599d4de39cbf2bdda6194439d1341ce64b9fe3fd868a9da79073af49a4e96b13a2ea2d4e5a87fb942e9e68b769a4a7a2a7683ad26769feb320639a54ea99)
(k 7 12 0x22cb530c3cc85d3cff4594e1cc976185ec2c51e4ef30b7a59cf3b5a9a41bcc33a8ff3ce2a49c93b9cff1ff031ff152cd041de619da7fbcce209da9cd741ecb2f08b49cde61bcc26f151351621cbd53986ff13739e5679bb4d212f276e7418e73fdae799a4a38ff4a96532cd))
(k 7 11 0x11d1039791391881cbcf3227233fcfa40c34d2b078e8419e68d1f45ae5e22e8e4ad377fa464d66a6444d4e618e748d9aa9276918d7a089518683226f308ba3b5c738af2fd163cc4988b19c73a3b9d234ab35322bc539868335c918ab29dce6bb35533d))
(k 7 11 0x39c73a46992446994116337dac9306722e9e164e74773a4608b67859538936bb9d52cd21630dfe2657e3acff699ce1fe679e6bf2162069d7fb4c16e6f4e94ee74884cbccff14e7fb4c1bd5e5383aa9d52146a3a0e8fd3ca39fe734cb9d9a2069d11624ccf53b4c46d3a2bc9d458730e69d53b9c7b8b339839d5e7545986790959bc75738a720e739feb369a663b49)))))
(br 164
(br 142
(br 125
(k 6 11 0x97b0c9711fb38b9112489731f518276798aa172727628d7b1fa58449672709b44aec1e4894d9230397adc6187f5b8bb2dd2a2dcf3518b708b5ec9c5b93c37aee5ed716e2dd2a46c245565bc0e5ecf)
(br 90
(k 6 8 0x2dccf1ae349153c89d9e6d70d2cf44a8c33cb735e962bc4eb3cb781cbc67a3e1d4538cf2dd4689275af13)
(k 7 10 0x839e66796e2dd12950b72e85d3c85b8af43974d23fc3ad0e52d277fa9c75a4e4b85d04f2e9a546d71463c87f25c2e97aa334adc4a88aa1cba3aabe6ea119e8390e14699238aaa3e9112f28d6e5048a9a55ea12e840e5e25cbb8fadc25d22759032eceb97a263ad032ec9743c1c28e4e4b94181b3d12ab)))
(br 138
(k 5 7 0x7bbfc57cac2bcd27fb5cab16e95a6e0b793d2daeb505bc9c5bb5e16fb)
(br 150
(k 7 11 0x871569175cbc40c55bacbb97c1c578912bcc32e56e49cb53959e29a6330cbd33dae33c67a44c3034d1e7a1a44b9e6b20b5459a451a346f97b5de71b05d1e4b9225563148fb943496ad79781db275594eef33c0d2a75ab5de7130cf758b70ab75b3c47ce6af898508795a92a235da44b9433d6a2ddf6919384f4ba690a21e6b229c35a6cd2b50bd4d9265bbedaf0b)
(k 5 8 0x6bc6c799af2751414193a965d22626ab23e22444b5e3649d4b8983cd9e6bd2d72b5))))
(br 142
(k 6 9 0x2cc871f69513787a8d131065a92e44d565e88325cb5226ab8193241c5b99e6baf483a26af1fe44cfb5b8b53ed9e41d1355c0cf359)
(br 138
(k 5 8 0xbb10f0f176ff09397b5c1df2f6192389889c3dfe21f239ea64a9)
(k 7 11 0x24e4bd767bb0c979eeaf0a19e9d6619ae3b44ccf55e41d2b244679ae8385799e3cdde6b9e67b5996c6c6b8971e4a9618d75e92713d93976992a55e24e1748754abc5792e4bd5954b0c37b5e5b0f1126b87d3b55e5144c9f5420732ed1210f0f33cf31e646b5d53790cf7982ca1e1e112b56bd645b99e2dc81aadde0f64996eb52ceab0d6629ae79aca465b13)))))))
(br 118
(br 144
(br 129
(br 104
(br 115
(k 6 8 0x1572527aa4c74122a1519270fa48bbd5614655a456f1312b47542235371332559bfc24b0f20eb244c1d5329ebbcfa8e89398b134dca198a9cc9522af)
(k 7 10 0x1135b8af106eb226914759e7787fadc5babe6ea1048c4e3e0f23ed1c5ba169124a9bc9d5e1074747441a3aaf16e93a5a916789b0eaaf2827d27a51e2611f4193a45deab11e4b82a50eff5991325d5612789843a848375a8c2a922ab6792524f0b0a97f88385a1c0d71350906cf0f24c9423e8ef48aad5f0f))
(br 98
(k 7 11 0x96cac7fa6c5b99eeb12d3aa7223576af09b2c8b71a687ac428f4fb4925ac8eb9caacf21ff0f0bb7fafc92a26e74c9f434c57c3ce79e8d339e9215ee789c74578793bd6e33cef24aff4b87fabc1e542b79b836b3c3aa72948794e59eaf878b1698bb1de58adc22e6e8993992abdce91)
(br 80
(k 7 11 0x2444296b1d2264ad0f6683dc3ce717e67b4e3a99163669d69391f2bcbf33d0f11e5f95e8b898cf45d0f49e3b2908366aa42cdfe75855bbd5e2bd0639d374b483348ef34d9a24ecf16b32bbc96bfceb06b5f94349c45b4c35aa59e28ddecd959173fc9ea56e70af739ff6b1ce51d9f431a65bcbe3b49)
(k 7 11 0xb31cebb1ce26d6e589561ce9d1768d59d64559a6878d32ad9aa91ce34ce75d8af8785fac421e1eaf2b2ab3c89b976bf17677859aedfed315659976e715e559133fd7e3fd670f4c851922e7141559a6738d34d97f27156eb0995f95716e77acdce1669969bfe727d))))
(br 127
(br 98
(k 5 7 0x87abda2779e4519762ed0f59a644ba5639d7607949abc7392e1dd253c835cdd1350a1e1ea9)
(br 104
(k 6 9 0x1ec9b22c8aa3a970459369972abceb0b34c52e1d6a72922269972abd43231661f4b344c3cc955e24e3c8af2cd3254cdc57c4d430f09987892c3d66474915b8549224cce44cc7492c3d5ee7)
(br 80
(k 7 9 0x3bd2b16667c74f32269bb9434c69b9e3a79a641a759548cd95893974851324d1d66987534932b38e92324e26e870d28d5483507f349944c935decd7989b9d44ba1693873778d42bcea3c89729693a34d24d216a69414dd238a995cb49)
(k 7 9 0x34c29cef5f9a629c2cbbdcf3917e73839d76b33bda699162538d3779662fc5db4c95976e7a4843cbb5991ed35489916622c85acd5f0f0a3779391768fa6566d31762d33b16643d4e599c8f234c85a56ef4cb9cfb25))))
(br 133
(br 104
(k 6 9 0xb72bc57bbcab14e1432757c8c50875986a1538a11422855954a1c9394254aac3be8e4394e93a655f0f10e49cb729d222b2a4a84899594e64a910a1a9279acaa43a86548a3a87a655ee7)
(br 98
(k 6 11 0xab73850a1d7e24b0f0489e64a89a92e757a2c43ce78e9d657acc1e53957bbc7381dea1abc3d5ea9)
(br 80
(k 7 10 0xe72cc959e6969ceef1ce29d6639dde9911d20d13458af19aa710f579061ceaf2fe268b14eb34c8e723e73a0c53abc6195710ea75799b0f54cf43495e5f8af7388ebac57b9d6634c69adcaf39d52778b73bc77893c7cefa592791abdcb49)
(k 7 11 0x1deaf1273bd5f231268fb4c0af2ca9c57bbe722ccb491aef4cb9c1870f7796634ce7a4847a3ed31870f5488fce459b4c598b38f822cab2cce459a644ba2a25dde7957c3c53821f6953b34a3a1eaf778a708da3abd1659b9cfb25))))
(k 5 8 0xc32bc3ca149744ccd49c156a147e4e21c50b3c24542a78989729c7794e4ba8586d1))))
(br 148
(br 129
(br 104
(br 137
(k 6 8 0xcf26e7789badd5e27a910873588751c3d9ea10a3a8d0e2451f5b8b91f49396e9167aac2847d518ef33d5628c51922ef5b848bbc5b9de7d122c510e418b72ac8748a855ee7)
(k 7 10 0xe733c28536b7142af093c3d5628452972972bc8ea1e1c64eab678b92bdce6b15e679de8f857cdcef5092741caf122939d71f3bd562ccab23aaf7384f497db552eb15e5d9374f5572787a1c779274763e1731f3be5a23b2f47df62bc3159eeb10f27878af24437c9c5bc75cea3))
(br 92
(br 95
(k 6 10 0x116a10732ed0e49a94878da45aac9391345e6a6316a2ac8b87833aacda8d0873962687bbc3b8a528dca28cdab7)
(br 103
(k 6 11 0xab0ab25cb639d0e24c9712e44aac8a3acb5a4844d6a832270f9a9dc335567da1e4d4939ad6a8b073a455e47d13335566d0da112ab19a2a88749cd69325e1ea9)
(k 7 11 0xaa8a99ec9d570f10f4390f44ca325c3694341d2249d4687a1d56ef089cd4aa98a6d2a61e44dde0db0f28ca95d91d59b9ca594612641a8c51b9ca106d7da6e5e1566d0a9226939b5567da8e3e122e7156245cf1377adc1532f50a1e43c59ad5260ee548eb9ba856e08736c7c358da28f3721cef0f0a98786d2a63f3923eb5558b313252d226d14141aa5ceaf)))
(br 98
(k 7 8 0x678e757c6c3a97628c519b52225f554f61f271121c6baa48713b8a359c7426e83aad5e146ab0b31b65efb5b91f06d5bbec5495e558929b4a951c3d9eeb1565b8ab2fc73abd1628c48abcab0e6a5368e733c73abd5313)
(br 80
(br 164
(k 6 9 0xab89abc5bbac47cef668e72fccf146ef89cac23c51bbc5194acf2be2628d9a75a0c2e8ea4294626c67bace22d51626cd32dd671d)
(k 7 11 0x913345f848a1d373bc4c49d1348bbc2bcbf9b857a6c5fb4e2649c7399f137791420c57c3c5f95e691f62622677c3c8366cd45790f758af26eeb19e578e713348ef11e2ac9321d9e579df0f15e8366aa45f95e33cbf388bf2be2620c8999b0f9a88799f132bc41a1eeb335533d))
(k 6 9 0xef10f899d639d0f66cd42fd6e44dde4d9b475a1e5597ee52762ddd68997e2dcb32fce67116e4d8a31a6b70878792272aae2614655b3cb77585f9cea31a65facd9a89)))))
(br 131
(br 104
(k 6 10 0x4b4459565d9065c9339a8ab77c3c8e85ba3aaf739d64b4af39e1f2f0af739420a15395ee78d857aadd62eca72ac43956af11653956e710e26a87579862a51555a861f13)
(br 119
(k 6 9 0x142f31132f6cd96c54628c573913122cd50c6c66851d428b4382850ef30d645b9d5e598af15589a85861735b0b954cf424a2ea2516153232dc4d570f)
(k 7 11 0x2e4285cecd0e714ea166c6c53bac758449724fc66d55431b1427dbad060cd505427dc55e61cec515e73ae5760bb2bcab89b1455855c4d5e4f5862ad9aa115662942b915612655ae55e2ad2f759862ad9b3f87aa43ae1e16e2863a5dbad0f978f32ed1b08ed2542eb11546d7275c3d0e224b92462e61e8d172ab13587a859ab3)))
(br 125
(k 6 11 0x33ce72fc3acc318624d4e4bd2b67ae55217eb972879a8ccf68c3c16e539cf1b43c26d6e53c9c5bbae5e49c50a9c49ceb508b31d693cbe5a8fadce75185091f72ae57f17)
(k 7 10 0x19b3559822c4c22c8b27335de3bc3be26af07929e8777b0c9ba2e77b3552a108f95f355985395f27728a114257c4c5199a25d9e57c7d522a454a6b1316610e7d5583ec4d16af08725ca955c7ddeb902e51aaf598b944caf54847d7221e26ab29e21c858981e50eab9391354abddec512e16662a1c2ae4f3d44e5a49c3bd0ec319e214a953c4d4228c44cee43aac438ef51a5e3ed1))))
(br 152
(br 138
(br 125
(k 6 10 0xb9394d18fadc29c5caddcaff39d170ee73879d25422eca340879c1d6622ea772b341659a5c866a247d2e5020892862ecd5988b9fe8912622c7f50ae5cabf)
(br 127
(k 7 12 0x1165dafc5f9ce5a9330fa2874950972a38e8d32fca32e576176bf79acc29caf0caa3739a64b44c946e75f8815a852ca3a4a8428e96bf79bbcd11724494b08732ae5464cd2f0af9bc4c1cd5e2bcd62dc39abd0f4b16e7791a22443ae4caa3508972ec5cabc22d43331125ca8d7ee5)
(k 7 12 0x14e5d9562edcecd1427396a2e4e75d8236932d79acc5794246c8b738892261dc7f2bc87a5aade6ef1728e976d111227652a1d722e4798b99dd65133340fe45b3e92282875ccdd424cc77d2d130a15cb3556e51467384cb34b95f81f5cea30e751afd021fca32d466b4c6695ebf146e7598a116a9babc79889284af2e52215ebf5a845205472d146958a39cb9dde2bca31173bd46a1050c753951b9da30b)))
(br 142
(k 7 11 0x3fc3498a9cc5c698a30a151b45ce19aa139df63344b87f5096ab33460f1b14e5b862cb556698a35a89920e51a5e66d254225a29d425a8b769c2c5596a19aa750c1c6996a4b542ff5984b60eab1fe10e55c4ca783a85a2eb1d68d8a70a3a5a5ca594699afc2bd72b51467585ba8e7e44d4b99a85fe50425cab44843a5c44922ab5ccb426cb757a7e29cb733e362acb775a842c5125cad60ee5)
(k 7 9 0x2c4bf0ee738e7488e75db344e4bb8b9d6ff0fb34e2e7789695eeba38d10e76697f171ceef9cc2c344132e777a448baee362cc2250e66aadd70712e49cbb5f8588892e57f177d8449721128766962970a766962fb0cd5c89744aae0ee5)))
(br 156
(br 146
(br 129
(br 95
(k 6 10 0x1351b4e51e4274ee5989719c7f96c7fa8d020ce5dc9cff36a641b54ac528243c6d19ce52dc3a9cab316e132671d616a37fa243190f1b4368e740a8e1625d6eb9)
(br 88
(k 5 8 0x1de2ac36add1225c4badcab62c9c45d1f34d6f1d156738ab62abc8783bcfab3738ef225a6ff)
(br 81
(k 6 12 0x85c9c1d512ff093c7d6e2259e77aac344a94b9de1a3270ca344aa77a1c97859278b8c5678a97fc3c5bbec5987949cff44844d0c8f2cda2143579670b15e7fadd72e7)
(k 7 11 0xcf39c4b89392f0f579cf0b073aac49e1e19e6e73abc75ade1625c23dd6b78b887956af048ae4c557b9c8f8ef9d9d6b7a59e40ab47c3e4e759273ae2e34ce78e8122b78f9deab1fed31125c9a259b9c5c8d33bcb20b3449549d9a8633bc328f255688b954c3eb233cef04b8ce75aa55667c3c18d721a71d59b9e9687))))
(br 133
(k 7 12 0x1173fc59b4cbf10f958eb334bf8b9de146977290f2fc72bfc66bbcb72d1492932d59a2e46d0f77c7c68a3e07d72a5cd37f84b94f2b1564bace1e10f0f5fa4c3161e19b0f2fd661f4ab72854cf30f688c512e314f30f0c53461eab132bf77abc668bf4088798aaf01ee1e7d53b35de28cd30b17f95e25ca35cc3d662cc5c8995794b3d0b357d2c87a3e59a8da2e7)
(k 7 10 0x1863359f0f17e87acce51d647527588b95f83b88996a9c69a4ebf1a6cf24ee766c5c43e6a779523edca34c39e570f4390f588e53bc73a9cb30d354854b4d461de65538d359a240fe97728975989754ae59a34c43e4e8121e69acc8abbc24c9728d7229ca344b957eff)))
(br 138
(br 104
(k 6 9 0xcf3bce71cf0b3fc858caa0c3c8ea768584daddf62ec879ceaf1f6b77f9e485a561deff73cbc778ef42d567388ec2e1e29e22e9dae63eb739df6a3)
(k 7 11 0xa90a34b97e810fb728a316ebf819f477877afc47ddeb57f9352a48fbbe1e3349faa42de3ee57d8779530f19efb055bbc4992e51addca294a340afc25c9babcbf33d02b581db448cca0cd32bfc858657fa8e5a10b40cb428dfe28e06655f8a317e5b9e428dfe657d8a309bc2e0677afd6b49))
(k 7 11 0x1ce8fa921cf0b9e87391f3fc3d6623e57c2c17e5adb63e3ecbfa4bfdca17eb70af4d8ab3ecbf5bc7c5ba1e73839d5e5fc2c9b5acf606b913d2fe164b4e7204eb7d8699d70b15e73c3d6639c1ee92fb0eb0bf34a8e932d23e2067a28c7dbae927981b14578af759ce7f88faac51b9e061471f0e70a9a069185abcf33d8787396e6b1565b9e445d6e73a8df6d1)))
(br 164
(br 138
(k 7 9 0x42cff1de8591d83aace70ff7283a9fe3aa11ca5d85dbfcfba28cf2bcff9987f9f62860f1d3f9e477a3e7385ac57c1cff1d14e67899923ab9a55ee550c4c778cf23ab745e5a738ef49ce7858a539df6a3)
(k 7 10 0x41c85843a26ab83b942251720e89d05564adcf0324e0f2ab0fea18381fe4ea17f8b716f277d8a12bc5387955c1ca5bfc67bedd639d1319e7d8cf55bac5b8348f22ac9744ade5a7d90b112b773a8e071d))
(br 138
(k 6 10 0x3fc3bd567f8a13bd870f14aa9087839463bc4491d394ef43a270755861d7c7f9868712ecf10e3be06ab878b704edcb1f5ba8df6b9)
(br 142
(k 7 11 0x839feeb0a3938874bc3c679561564ba1ca35bc0c8190f39d4639c43c3d5e08f25e3e579cf0f0e72e92550c9b2dd13035590724e3fc3c3fd3620d135bc0d427923612f1f07f4bb9e1e19eab087559472726c4b82bd1f4897489558e71571f51ade06b9)
(k 7 9 0x899cf0f2262e4eb11f54c3d0e30c1de8787abc89a96ab3cc1c2ac57956913c843aaca30875195e23489559e6b208daca1c75a26ab10633e1ea55483fd0e67c3c8396e2266d1d55e67aac87aaa59b9d7303))))))))
(br 144
(br 127
(br 92
(k 7 11 0x15553942bf0eab51134dd31508bf1273aa86931d1559184990eb32824cabc1ee6ea750849955539432707b50aaaef5fb344b96a4a8971333ae2f5510a2bd7e5a883d2d2e630814baeea222e3da5d0b12e214bb2c298a92973d86349830d1798a3e9740d449a16b0b17e5abbceb2d)
(k 7 11 0x5aaf42fe922fc3355e2657b0f3ec945f8b32bccd25cbfa4a548e91a8784ed364b9a4795ab44938cd77aa20d3594e5513bc9a09a4ba4f3744c96bbc8ece6621328d475a24b4bd0d2cd1325ea5a8e9d43366625a669654e6891d336824ccd134934266461363a1164ccdd7a49c26e8b34932ef66c5692a1))
(br 123
(k 7 11 0x3e973171426887d5c85ccf52555850972ab83d042866a11d5c92750aae0e0de9aaae2b371a21fc8f2fc68abe4e142ab2bdde0b52f4994dabc68aec0bd99c9d42127579df3d5caae0e17a2bd33490a0abca0932a19eae450b462b23142689433bd72156c3474b94b8579567d344a128677ae62b0f)
(br 121
(k 7 12 0x33c28eaf9ebbc8b91777a3e508a768cb44a91d44c26d9e53c9c67b34246cda491d33532af5085d92f1d68850a9c26d56335de8fa5c2e8a0cf64624649d13136973d5aabd730710b19aef15f274a95919a9950855c9c53c4c53b0da212789a9c17e5391c49d26b50b530d2e24d4e5d9e9172659b5714ea09275aabc25cef8d89785c7d730f)
(br 131
(k 7 11 0x15f2f45d0b2dc2be5e8b8a7858a723b4145d6ea112d688792168523b2714ecd50829d0a5dcb450a5acd5caac44ceb5095e247490ab91abe7a19e55c8c22d571312534616af068c2d172dd4255bac538974396e2143ca5d56b9968b329caf1174393267a859aef)
(k 7 10 0xd12e54d13b2bcfa28e4396eaf5ccf4cd1725254251c68add5f231426193d57857cf5722e4a166c3c4b8a730d254a9423ac4ee52910a1348f22dca72bca139d65a2284508a742aac53ad49d96a8ba5d732d)))))
(br 138
(br 104
(k 7 12 0xfa96abca1089aae5b0743c47434a954616f3723b415086785d1f56f3b44c5bc75564748eca61f0302be274904c8f33715f139c9f5424761eff028e727d5093d87bdc7f8ff4756e23e24448b0cf2b714252952d79e853d365c85cc763eb707f8b96ed751891b5c1fd4a54b0c2e9293eaddeefb)
(br 152
(br 125
(k 7 10 0xf721ec31eeab1ee2357f290892e61e5390f5fbcc548a92e5462aca70a1538a16ba8ed62e54b170a33dd4223ea33dd722fc46bde521f4b9172a1172bf1425ca8e2eb70fa2265a0814d9525bcb4ca2dc5b8a92dceb2d4745baf5421e68ba251a43ca129459c9cb72357eff)
(br 127
(k 7 10 0xb952c5ca8c968599468946c3c3491a998f728d338e899a2c52cb2cccd2a35e853d648d226539731d08728d16bd8793b1df330b6a2e674b15e1df5953c4c4ed4b3a91714e2de6759504ca22d1aa396a8457a820c645ccd42266a18e8aca84518632ed4e89081294a31eae65a28d1abf)
(k 7 11 0x45c4488733572226539df5914e8996846ca4778cd54a8425c87559175f8ab25d8623aa12f52d53a24508a15067a8e8932bcb5ab2a166ae61ef3053bceae15661a34a19b85b9f45b92616e7d55ae45483ea4ca52dd72a1a09350af24cab5cd042acaf66a34978a7798a58ba861ef7)))
(br 148
(k 6 11 0x226bd3346b88966c0c17e4d9ac66a3cd74690f17a3bd3657c8c579bc2bd1a932dcfaf70bd7b8bd6bbec0d716ef72fe92fb8e8ef2acbf03ea4dee81d059a0ef43d168bc0c2dd465fbee5ab9)
(br 80
(k 7 10 0x5051719a6b8977fbec44ccd778116af66d5dfe35c5c9176bafc42d173fef6cd7d89e9f4bd2467d9173ecb6cd7b9fc7789bd3d410bf5cc5e067b8a4cb44587d3d90e4c82aa9c1563a99a4cddfe42d1735c8ba3a6badc3a8fa1a51d33692ff7da8c2dcef5fa6e2e51314966bbc5188ba589b8988b66cddfe2dc5bb5c66bfdf733)
(k 7 10 0x103246f717eff19a6b9fefb0f7618f73ed9a33428d9afb2fdfe890ff9682ed9aff3dcfe08132bfd4616f0325a81bbc2467f3e946f7558a33bc99946b73dc16ea59983eadd46ff5f8bf1fecd17f3322e7b87fcb51f24d9a7f1e68586f2962e1031d45d6e1174b87d5bc7c9fa4c268ca2dceb2d7fa8df6b9)))))
(br 104
(br 125
(k 6 8 0x25455c1c206ab30e1e255fe9712e879762553624d46d70d614275292286733d3c83ad243cce481a5b294a88fc0c4f673172068f8919687d5aca546b7)
(k 7 10 0x5794ea12d428444cb6b222692ab0b567855c9cbb10e4aa5e0e29c96a3e9787bcc43d2e226af5a84dd31b9d6444c958fce452c3fc9ceb3ad2542ff24e8399e1e56e12a2dd469711367a0e5baae5a20e67837c2ccf6b851ca56f4b12735c93b3cb79ed056a2accf264b927a85ca61f03))
(br 152
(br 125
(k 6 11 0x979fe87a9c87afc0bf5394655a265a126b92256a1d6ab4f48b8f74990745cf755d45427f1d68d875ac51b838ab143177b840ae489112b17fa6c252b53e9722fc2727d268eaa309e8bbdd42b7)
(k 7 9 0x12e892e425ca7a89515c8cd44a849f853a24b987844aac44ad443889559265ba85d7070fa5c9362e6820b7949f45592624d3689136b95a81f513350b583a2e9b2dd42f70b987a5a25a71266b75f826e3e26d7a890fe31936b95a8a49a443d4b3e8a326ae40fa873f89b9f4b54da2542ff))
(br 148
(k 7 10 0x9ead48f85ac9e7b0f3dc24e5bd0485c3e7a2ac6b89357ad49ec3c38afc2827d5fadd72216b543c1e43ed057e136715aade4b030795ba1650c24ce32742ca085a5ef033cade7a1fc57dae7ba6d0b04bad4e209b81bdd2ab79290b0fef71eea720643d26d7103a18ab24e4ebf12e519ee92a921222cd471f126bf81add72fb)
(br 125
(k 7 10 0x5bc7c47d6f030fe5397e1471f7f8ff2fd6a8903cade0647c5bc0e4a2cc3c9fc2c4797fa6c2c5af0b2de929504d44875bfcea216d72665a8febf12785a9c57d1f4be061d6a78bade7aa11ae5397e29c9728e1629d360f78fc5ca4a3eff3f851c7c49947031039988151d456eb9)
(k 6 9 0x50b3c48d422866af72262fcb51425f96b6d8f8968f29512abf044cdd4ea1a48f715e8fad48fafe4aff0b95589998c92add7e19e5bcf42de7a44c94579ae5fae56b03))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [106, 96] [100] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
