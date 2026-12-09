import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1`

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

def rootR114 : Nat := 0x400a0000000000000000000000000
def rootB114 : Nat := 0x200000000000000000000000003f000000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val ∈ ([103, 101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 100
(br 117
(br 78
(br 116
(br 130
(k 6 12 0xaf25e91adc50885578fd3bd7644450c756e1365bc444bcee77919a9d44c33309b3f44f54227a8ea84cb275e9110828e895a4e99a5f11474fa612056e8b27a988fd57849c756f17)
(br 126
(k 7 11 0x16e6117f1b1255e9258984b89fd056530adc1d48168aee33232669085d96e61a0813f4515393a6f1930aeda31d08926c531366990848899a46ab19494998971cd37348fb41034904e63188c98411696730d2974d9253ed4c5cc97246331d5b841a5d5f17)
(k 7 10 0x8b494bf13226c9712e949de4aaf046ca6ba486821299ba2d3f2427792adc2bcfe59c972de3d8bba0d1ca097b274d89988b92a8a69030c968a9896f349314952b3ed056f1105bbce1e18b138b913030d761ef345e3224d138e91d2dc90a645bc5c2ee4e8cb462a2ecbf0bf2be867f14b4cd5e5dc645f84c9a32f5dbbc0fb3150ec24cd2fa786322d335f84ce8a8e984918cade22f7)))
(br 104
(br 95
(k 7 12 0x9721e822a4a573c44486268c88ca962a3bca0cc477a9622f722a49492c8cf38c9415bc4ba9477a1e222942853147d1a93a3277a1e3b032561df2923323ab87f0ef3ba9477a1e5e20c771f48ca3e40dde878e88ca9418d428173913226a9464ef4fc2491919a9a824dd1f51d0e1232109191c6489a4a8ca3f1d46891bbd1346422c633ec7d3efd)
(br 93
(k 7 10 0x5047b23225f318a8a0a5e3dc6424e5e3dbbe22f712f418792552e51898a348fc650f03047a1e3250c3da3c8c8778988f8bd64824443cdef1944c21cf71fa28f7223133e8a30ee10f474dcfb130fa44cf71f8ebf44389b4bcef4b91d4bc44cfa9f8b83a91e3e95c7b10f1d4be6f09)
(k 7 10 0x93c4449d31464ef88bdc8c9193bd2f031258c91d12f2f77c244762244ce623e4e3dd134b87710e8f8c8a381bf4419234391912ea92a63da6e261fc855182967725e26a911f43a2f198184bc651740c4bc7c54a064bc4dfa454549fb132861ed0650c65eeaf)))
(br 140
(br 98
(k 6 9 0x5aa542dd165aa2e2451d4cbdc25e2651c0c23b252650e5192f4c5212ec2416ef721cc2246b7908b7488b710e7bad502fd)
(br 80
(k 6 11 0x20c81a2caca8282bb42fcf74bde62062e5741ee12bb768849ee0a20c819fc81a1c2ee122ecb721e067b8ed8439d232fb2f10f1d848bf48d1747607250872fcf7414c22ba504e7a29d62e40d1711)
(br 74
(k 6 9 0x444b749448a2222a28cc511206915ba2c415764156eed1033487bc76222ea929a47b08e5bcbd0240d22b5)
(k 7 10 0x184908b522e226908730c245aa4430882415362ecb5418af2dd23430b52ed0e3f50351c7c21cf748848bde2241541034bb5174260b215d843bf4798733cee644696f74156e8f2227ea4a458f7769511847ea5c4c91f8bc0d5e23e814c4958f71110e915a839ea25456a5462efd07b5aa2f1126418521475fa81c957689))))
(br 146
(br 132
(k 7 9 0x26a9739c408ef88a6216f1db089b89a1c266b7888e727e6a8eafc8ea5e0c287489130ef2f98a42c518a738e75188eb144753648d8a4bddebd2467994b3bd378ea5eb743843cbce70ef3491f3bd3731c757ea1)
(br 129
(k 7 12 0x5d87f3155e8908d18c7d4f92f130fd57976544ef0c223a6152ec32f5b91148c57d2d122bcb08a6b750a1c488338ff515098aa30b748877aeca911d3bade622ec8ea5eb788a541a48ea2ced989111db31448672dc2dcce29a5c88a8214e3a87508ef1fc444c291a82bb0ee4f91d4baa4252b0cbe22284918eadcfabf)
(k 6 7 0x5f95e5bc845f8bfa2913254f62dc4fcfabfa081f536bb73c445197e8b8a32fd17a08e71db1315e5194162c5e42fd)))
(br 119
(k 6 9 0xbb8b88bc858afd08e9f48ead44ce5654eae5ec5e6305097d248b45d4229e7d247170d2488fa44ad6631110525ebf8884ae630523abf5092108324e2e7913d58450ac3378ea1d8b09)
(k 7 10 0xbf98c440ce3d8c761989313165303152475231ce43a8c31afca95093d262a346ca285d98a7b2f20612e49cbe2e12e8710aa38ed858b0922e4252162bf42155e25c88aed3620511548fd0bd8b96a76cc51211182aec8891eb52a52a3b44162e23442a6ddb312668bc449ba2e7391739c3e8ea3da5d53095082bc9781c75213f4799fa97c258b13))))))
(br 141
(br 84
(br 126
(k 6 9 0xc144c60949a0afc3de529e93623d3d282415419e9d44791654c51d052eb538c648ba3a2fcea23d239eb4424c81b084b9aca33de82c5)
(k 7 13 0x73b447d13768a4b1d09727c9b0e794afc4bc4e6244d255085725d8abd063478ae31477c752e0e67d2856e1a262bbe2e284d1465cf3d22626e1f5cf13989130bd50c564a456324bc143255ea8c738bd4bc4d8af90937791117af911e99c76265744a97754ce2504d122dcf3d8cbdc25d423063305))
(br 90
(k 7 11 0xc52121fa829ef193454a8f18a1eed152a4c62a328291739c68a83377e919ae8893148cc146898b099ca8c1ef310ef84cf4fa1fa92d85111f277cc5123e4ef4a8a0a62f9122fd0e248c258a24448a3c98a2248a249da463f509a99c448a563223277c24519ee89bf5a297)
(br 91
(k 6 9 0x46423642c51f2952a691a5c316424657e4aa444658a12a6291e4b923197ba642326324df221cbf8492ea1)
(br 94
(k 7 10 0x4d87ea6d161f49b4bba4988fd1f64a07da7a2f051128b91f45bf5d29f085234a0bf47c9297e9c41d5f2494757ea6dd213220c853124448a6c7e9614c5f27162a8c928c58490524e9326d823a47bd0c849eec520b27458c518b39455464150920b1339d2ea1)
(k 7 10 0x20aa109ea3dee7ec6427a0bb3d4da2e0a0e645a6c48d367d7eba4828893a5fa11774c148cbde721fb2526e739ef190fd378b9a6efd8bba4e6a3212829192988b465099184da44978988723c479cc232611ce663eb0488a82848898e70968a5d4a39d4122b254148c88d26a8ac65164d452c648d68bdc9aa330908b8c8899292522dd22468d68bf546bf)))))
(br 71
(br 90
(br 137
(k 7 12 0x97a8a89102f52a719093d4e32c1084953539ea333108ebd4e218d123e4fa4ad84849ea1dd19548f51dd2e7b2127a98a0fd8b9ce732054623b5123b1123281549944698a4154a20b3745cf7518829f54d1ef1d20b3d5487b1526292d2f2b18a8c8e6938713f4c54b89ec248e9f2951ee8e8f97ec655291)
(br 130
(k 5 7 0xfa8ea133d23b3109ec755228d2f16da8c754a28c8ea95124752b19)
(br 132
(k 6 9 0x528629a2a93cd2c39e3e14a48d4c798bcf43b6323b58a3bd4a1ccf31226b4b8918e679975532f01c63b73103538c88ec64c527a8e9fad18f8f51db193164645d1d3b656a3)
(k 7 10 0x2a42a662c51ee4a8c151c64294799e8f57b81d481b6a3b2527a94bd546294872a654de6127538ba66f724652c732962ea38cbf48fa3212b94a55e625493d349792b1d7a8a37e93125e938fd99bd497927b9a8622de699c65ef11))))
(br 91
(k 6 9 0x45c5f88bbf47d74a447aa321f51d88897c641f65ef523ac584a641338ec45ee45449c5df2828769d48e9da851b612a1098c760a84a220fabf22e88a564a2fc39bdc3e51d48a5632a9)
(br 84
(br 98
(k 6 9 0x4648e8f74cc54e3aa324e2e2633d22e92c74989f626f9041899132529796b54e2e5d9e8731ac8ba8e3b0923e18c9328e2e3dca31333cdee818c91924626fd)
(k 7 10 0x1297ea7a476a23048ba26fd07360bdd1b1923a45d1513345e32f746a844448c91399a2f1d7b9f21168bc760a9509ec55ee2664566e4965e8e91d4bce745e7a5d8493d7eb4425439de6bf3de224dc9e9e4999a23cd2392afe128290520a7c96d84cc43f62e939274bc96267d))
(br 93
(k 7 11 0x1fa84a0a7d08db38ed3d4255db05938919962f1308d3c87d4aa4c1eed14a82a6f78cbb406fa9c65f213732c65fa4c5eb1722ed146a8c4164e1c4ef7b8950f33f9de6d11d45cf38c88cbdd177ca34d241482c9c9745d36a1)
(br 95
(k 7 10 0x48c8498c82a4a214977688584c4c06d3dcad2ef32326888ec66120df192329ec25fa444f51270c3237a9d2fd23274c15824447aa330912b84b452ea51fa82891232a58487392efd10a25c36b454b098f89e8da7ec2473bb626454a9c4deea3)
(k 7 12 0x44446a3b190d688bd48b91648c6b030aa7338ca2ef744dea475232523aa7b1774bf423a6122e3223b1722e93a2dd305074bf4f58b876bdc89a2e76be40711b63b198bc167208973c4c7a8fd268fd234ea44c5ce6a3))))))
(br 148
(br 50
(br 84
(k 6 12 0x11d4f4476060af2de0687cbd1328e4266e4456ebf3ec941c435a3e918e91340cfd3dd1b19122849093e91a1135797e51c0e3ad10a3818711df618493d28dfac5)
(br 87
(k 7 10 0x22485040c5d129b27c2074347ce98e9da3ea648b9ee23281bf4819eeeda087718a8121cb79790940cfd4f8f710afd18b0940e3a910b7819fa40d8a22f033de3221ca33dc488873dd3745ea3137a8f715d79c3cfd1ea0fe917bc55d28d)
(k 7 12 0x95234bb087ba51a43e3a9122211af38788b81a648c98a3d56eb51039292717f037a8a7c15d23a5820c35111ad13f50542450430d45ea2363247c3bd7f5745e4b035da7c928e77a9257e846b04918c88d44d2511a5ebd4768c146c66aa3f50528f031ea11abb8c82f4ed236a35389bde86232fd22e4650f038f82157a3051af70c18bbf5d2132439c42c30338af58aa3)))
(br 64
(br 98
(k 5 7 0x16a8babc5495f0f16a548909d2af2a62efd12f5b95f03)
(br 116
(k 5 6 0xaf11a4957af51e70f17a3ec142bcb78c87aaf4b70a3a9abe2efd)
(k 7 12 0x4945ea2e89bd42452a46c6411b030f728d6afd8c8ed4f45a95ed1494f50af40da27aa440d6a37aaf6274304ac6606495197ea131f0b5848f52544aad67a40ca0bd51a206951034688cbdd034aa8caf11240d2ab576851a06f55ecc48990317a5a8bf44c89cbd53091da5ec1662425a22bc25d375485ecbd6e25ebd77c2445e7afd9293d4bc5a92f3dd5f17048cd55157c4dea7d)))
(br 57
(br 84
(k 7 10 0x1fab5091929059e91a12581d0c22dee81cc63a95109446622629ec3c9b8982dc77a5e132f0f34bc4c87897ade06bf929f43dcf64267a06b4ac0e3a43c5fc0d1a4448ec4cfad1206778fd8c84d92f0940e26c5)
(br 82
(k 7 10 0x11d1f53d17ed127a68bbc9ba2e2068daa93712e3457f27116f7a1c643886b4891740e8211d38c547bd057634468c5481d04a18d6915f8779fa4d984912268ba828e8a3979c57af511245ce222449dea778ef7ba64889f5763450f5f81f62efd41582e9)
(k 7 10 0x87a343e98a1f5d2912323dc4468657c9781cbdea444235e70f74a643164a40e3250c35adcc57a882c9d0f45c9792f928918cc0c4a97a42493c0d23134bad48b97e3dd17206c12fd2a628895056a1fb1712a689d2345eb1343c6097f0346842626c507189a06244989c62ef50991ea8d8bba57aa3)))
(br 62
(br 84
(k 6 11 0x44d2ec520a4ce3a21e5b8f69727c9b389833123a44cc26085fddc81cbe23251132fe3a4dd3d12ebf44e12d1)
(k 7 10 0x8343c888c29707ac0eae1d31144e4e4f5138baec84a2287897c244bc4532b710397a7a4f63e144611c6564251140dea2353d3dda2b50f340d6a1851a4dc8ba1ee9415363a53e44c7bb442de5e899eef52a2e94cabc9e877c0d1322c849038ba275117b117a8af27a7bad5a22a2712bb113447eb05d2a5))
(br 82
(k 7 11 0x9ea542066f22d8216a579851243d1d234aba829ebf4e3190a30e2975f89ea1c85849191ac8ad0deed10e222e8650c99a06a1aec8b778d154481a468b35bd468a2213350ceeaf25c1c6568ba8c8b7b81e5828b82860a2c1c55e0f28360c5dfae9)
(br 74
(k 6 12 0xd122c1c52eb51178188d1ea9f5d868a8c8b54881c7c1e66b1dc8e9c65f1911d68a232b24e81bd56a1dc748b53b6632b3d56e551522ddea3b60a9b)
(br 70
(k 6 12 0xc11765a92e579467110360c9492903608a31e70f15e17d1751c0ce33108fa2e47eaea381b4421e9b5b917182f75183bbdc54e2efd57ba42be06c5146164e93088ba8cb5262af388bb2d5a2f5)
(k 7 10 0xed26438932a90e902aa8ce244cb728e22f54c88fa269723e74a62c144af43f45526e40e3e8726e95a3ea3448474e319212c505baf4e262bd532b509b1a2995782f662893d4d120a7eba53e13138af5460518d73d84b455285))))))))
(br 64
(br 155
(br 132
(k 7 11 0x1523b56a13251ad4a932c64a8899358bd98bd4578a35ab447e96e0f93aad52e4d93244c5465f25549f41d57d414fa4bca8c957a5451944c4292ebf1cebb1133eaa4b716e44d52bd9e84b9762fd0a9b465daa1)
(br 130
(k 6 9 0x2727d1279ca84968fa45d7a1527d13650af450936ed89cc4195521fa4e5da970fd44a8d6a4a86d15e5dbb5431907ec5d4616f170979c9f542e9)
(k 7 11 0x3dd6a9726c7baa4a312e18b215783ecf4c554897748465cf1f02ba35123aba5461d2af0a94d92e57d4c5b95f330ae5a95ea37cc5c799197685796b197a88caa468a2e76abc8ba8dfa28c62aa44c4c54bad43d86b0ee638b9353e8c55a8c5285daaf7cc4c7485496b431168b96aa312f137c8a90718cad44692546521a08e97cadde70f)))
(br 169
(br 137
(k 7 14 0x7d3a462925344ed5f8f719c14caa4da5d76a107ec94b23588d989423f5d245c993b58220a84a857a1ee1a54239cf798bb57ea318a39c52cbbb68ca670bd38a1d464c4950ea711f47e9f2c54bad44f4e2425253e89ec244bc954222e7ea6c4f49e9f5f27ea5d8aa90711ed2e08d929daf93f45a9db05a386b18ca30ed15cc69b8b91945c9aa623f632284c51f67af92424d6322327b98bb5eeaf)
(br 140
(k 7 10 0x18a1ace9b68a33a4519aeba22ea324ebf81a347491781cb4a58af28cde4d9332d4609d31782850c5e133d16a578b0942bb2bc448974aad60a12eb5176a184bb4939ee2ecb72bdd245d232d44d92eaf2a58afd)
(k 7 11 0xb59893374c1482a5616e3be0a2bc51b05fb3d748f909b77c166207d548614f56e504e762be4448fa4858a122b717aa32bdd2fd928af27c9b136f915ec515ee91f214657bf5d32515f317ac5c6893126226e7b177a877cbce710e2847da8c8e4b09)))
(br 118
(k 6 9 0x7e8a13f6131f03ab047d9884daecaf509a212eaf62c4c899137e89706725d42bb0c597abc91a5e8ba8e0725)
(br 98
(k 6 9 0xf53e5033f52eb7049c3d0339c7cc4d2eb511949489a5c25e267d7c9137eaa4152f387a063cc4b9174dbe6262a5faaf)
(br 158
(k 6 11 0xf502d6468bcc5ea2d5e70f0a991a2efd07e9531f738e7978d1285598bc2487839d527d898af2dc1cf133eaa62ef90ca4492a2bc4baa4fa12e8bc4d42285d24bc97c8c97c5cd6113549f53f05)
(k 7 13 0x2a4fd328c12652b191424ac94f520a7ea4a7a9f425f0357b448488d8c9a22f5d23e44d93e57bd4d13a4fa610b721282abca93e9fa3a47e92a689ea74c8c8c9ea3d6127ed0428dea8283ecc4d184cbcae17af50fa3d57b093f5ce0faa90a992a32a17c9d411aaf11ab52f5ea0b52f662f53ce1e262b52bc2362f19819131198baec44d1aaf232b57c8bd4645e8fae982860a8c748e98fabdfa89))))))
(br 155
(br 50
(br 81
(k 7 11 0x1197498a8ec3c68c54232a12d5418ebdc95a2a15c3a57f1545a4a5a951464a906942b1454982578bbe42a64623ad18985451a429226f0e2225823595e2efd1ea8c8912a5a21b51d2f54247424552fd142bd62c242863217a60c5dd305)
(k 7 11 0x1092dc2eea22fcbb22a85a09193164224af9465229b087843ba60a3be128b5f96e20a9b1da849fd76a12121fa7cc947ea0b195b91920a84afd162270917e18b4789be48cc1536a9068c76264640c691286271d7b848e32748e944d0a912327ba26a97e84890f5d13225f2325f1348843c8d13509ae122a422e3245c8b74a860aaf))
(br 81
(k 6 9 0x62ae61eab5346870f044cc56a1c438b1612475a313232494d126a505faa8bd6ce3d4fd1eb13aa8951ea752347aaf6622a29e9c44652a44b05d317)
(k 7 12 0x2428d1ea3e98a911d23a5ea3d47d316129900baf987a0b43119828d184d4c4264a8cbcc3143d9c6a2426621f2951dd22475a3134bad424295898bf6890f11d9cc4ca0aa2a1c5497c25ea44cf31364b917438c91354cf321e82afc3dcfd8ea0abb74a944162e314d18e8f925f099287e91abf13d5a9c44766245686951fac58c905464c52127eb443e8f98e97b310918c8712128e9f6623e58a68a5e26a9)))
(br 84
(k 6 9 0x234711056091d8885d98a5423b0346889a35fad113149e224f63a8b8d11f3312624451d68a5e26226611134bea225c9b30c464a7d24a8c8e70e298a5e26c5)
(br 82
(k 5 7 0x22260a544256ad11a2ef0e789a2e34471226aa3de87192268787517a893ce224bc713060ae9)
(k 7 11 0x10f18a1acc58c94125f117a845bdd0f74a642de4a22e6b8c85b9adea62889113111120ef2544cfa629847a93d8c9095b41c8c27b899c4439034a879a349a9c626d14bad424b2f51e06112628e268ad438af61e18a990ca3b4e26898a8d16a688de95062ad4d126262bb66a89899251fa9abd51908d7a8d12264a16a60a36335512a20d1a5ecc62ea3)))))))))
(br 122
(br 120
(br 133
(br 81
(k 7 12 0x16b0d0852549905d94a067a4ad238686926435a163a46d648e909918448bd48d74819999c94887a548d2463a1235d206660de41bdd0325273acd323145ec4439ca44a4b225ce244c756a2351511b0d1cf1d68d0c2bdee4ae0e41c41d829b2466626c89282949151d6b2594c907267374bd4e2641ad5e8525459a35a32d)
(br 116
(k 6 10 0x1cc29e1e7baac49ce6b711d87a4e264d17bacc5587353b0448cfa1cd5613f39a656e0eb3f53a5c1f52a0e6b74dc59bdd32bb0d11331d42848ca41267e2664e87c74fa1024bd049929d1aaf)
(br 123
(k 7 12 0x8310691106479154b45eca6867309ea3a4347888a868323a94c0d2eb516a07721a445d97c21535489cd32b3122246662453223c53e069713b338b63193d99819c6fabac231c769e913e88ea442534f4f63a7d5aaac10281ad52e27a8ead42ea5ad11459ea5a8e9f52254c86a87030be87acd32af)
(br 74
(k 6 10 0x103266730a781893903a79f4a74baac4badcb30a1c74ce3f82dec693a0d23253034b9291129ea526f39ad46890739c9ea529f3e91d23a9eca56abb)
(k 7 12 0xa71273eaac77acc49c7d5594ec110f5594e9709b1f532bb16e5396a918b53984bd0d2387841cdc124b794a3a91cfd0f579ac1fc735b93e0fe479f44cad48396e40d073ea455616a48c0c4c9125a89a9f522735387d0e2b72120eaa0a12a7c0cfaab0c5434ea878359f47343606a70e22ca124a49ec24bab54b85b1dc3b9093dc0c4c9cc688912356a8327e3b93e819ad5f2f)))))
(br 129
(br 142
(k 7 13 0x4c92244929544faab252a8abc4a5224a532b71295a894a64b5245565788d539ac27c95a9d1a53c94cad322642467ea7a58b712eb51221f56aaf2624c48e2dcb6a797a1c12794a5d6a59c5452eef55843a3443bbd275983ec9d4e5444954348ca56e952a29aa8626aa1d9551262a1ca65ea3151287294a8a1d94938aba1ca522bf24e999332d6622cca32bc94912a8aae562ec632ae9ef7)
(k 6 10 0x7d2f41de2b91a9927d0e131b2ad44cadc4b5123e8b562aac6290db2abe5e166ef15659c9c96a1ab74a85e967353154723))
(br 131
(k 7 12 0x1662d65626b2599aec2349acce4aa316a4ed664ed470f0b34896a2ce1e2ac49ad5ee5d862cbd462ec97abc3f951aea8e5616a0faab27cab27166868b32ac9f3e9fc1e4bb3ea6cc599c449e96a156599e6662dcb30f24c9224aaac5ea7a60a7c3ca6e1e11a3f96e9927c99a6d7624e628d72f24e236968757886a629b13635a6223567351225ab154723)
(br 135
(k 6 11 0x28d7b2f0b399c7428650d36bd5184db143e87362ccd4e0c5918a8a7a954ece69729c39a8d6a1451a522793dc46a5446a8d66e7)
(k 7 10 0x28c9398ab509b5d96b0d13549d7a5ac242cc4baf49da5eb59384aad49996b23868b548c91897245562556621cb0a96955ac9e22ef0579fe8617a2bd1b291464cc765650cab122af28662a8e5e2d4958a311eb599c761a4bc3eaac2acfa1f50d49ad4a30b34c81b5334d2f56a22caf28c5ead65f4316616a244fa7f315561fcc551cce22f7)))))
(br 134
(br 90
(br 148
(k 7 12 0xd1204e6a32724cabc5192abb272ab89528e7e970f24ac9c998a5255339b85ba16959f8af27e9797bcc1cc9521c85a8e7e42d7622643a649593b9c688d19f8438e65864f674a94657cd10973dc9e263444093912e7168d5459e165bd044a90e5b8b740838add2f5f97c0c529324ed4344c9d90f3f4b895465765854d102991465292e718195508b9da876113240d34309312c9ee4ef7)
(br 98
(k 6 9 0x51d04a6cc40e6438877b9868244ca324ef788a649884fce657cbc738af79a1c4bbde828103992f2f216a33de8228c4bbde628d)
(k 7 12 0x39c3c93946b447984a9ef4185b04294a6a54d24ccf712a49c9cf3111de4ade648e062641de85acc4f93a6711978292a2a5e171189899a574113b93a67117b984a09277386d1f63a25a7b8739987325e1f410e27396e4cd2377cc485ce4861fa77a863be67411fa77b9c9c96e4cddf1d133a0a730b3781cc9787d05e6266ef24ee73ce133d)))
(br 82
(br 96
(k 7 12 0x1ee81a1e858731267126e661a62e5392711e4bc2ca0bbc9992e87a6cfa4d13343ce223e1622dde4cd39898bb49d0343c77937335f89721c7ea1e99a4caba668f7b98448dfa48e4e24e7ec5dee7982ee67417784b9f53925a0debb99d06173d0a1cc62e26c97c65e64e54912e478991ee6f41d061715)
(br 93
(k 7 11 0x2af274a49ca528cccc85a061b4a321677ccd2a266ef12b0b9e9d21b4819f49dc5c4ae066f7b9031338ba4681afc2069da2c87ab93b7ebdcc34113d3dca3388ef16ca33c92726c4cd16ef2342cb333e8506aee79e86f45dee519c4933108c9df3f49cda23285cfd467e8ae95d4ac2e6711)
(k 7 10 0xfd93c44d122228691a0741309a2bf0c2688f77e90349cf777a2c4551a4fc7ea164dcce223888f26c94a347168a8c1ee97a16758884cc2da21fa8723446887236ce2361e6d0f32830343924e2099bde32871030e2f7a0a34c2af)))
(br 70
(br 104
(k 6 8 0x206b712f81a1e7bacc3cc94c0d6e97081d05395f93940e52a317e42d467b8799890b9c8899ee5b17e7f28e52bb)
(k 7 11 0x2dcbb22643abc94a8c8ba525b90325ca3538e928c185d29cccc749133a4f728e531757a042fd76579073dd4625cbb2bc5da2aa38b8c525caf15ea315e519c54f31206133035b87b985662dd2e2cc8a87313937cedee1ce06bf518f74ec45d467306159e8e8393b7b9e6870c29b5d81665f033cc8aa1641e06a310b38809343379c5464a532f70248e30b0e2f39c9332ae9fa66f33dd0f30ba55f41))
(br 74
(k 7 10 0x1ee87c5c79a068badc81a9c3dd035b8ef206939de510e7939ef1159a2c458506770b37859a64a71038ca166f399331ce814da8c4d8512671113b4f9c4fa3dce73bc9b45836d044ce5228ceb114caec264859bc2666e4f5158b88ba666f83a6d463cd2714643de69b1273989b2766f518a34bc2d4ec1)
(br 62
(k 6 10 0x344ff291d4799ee8783fcbcf71d60636adca08da139899d424ca5020eb39889294e44e4ea9e92f3dc3fc0e524968abc94a8244ca2bde223dc819eeb71114a5ef270da3ca063a4ff0b68aecc1)
(k 7 11 0xab2f21c88bdcb714e1556e9713988a8c6890f598ab2dd2e1ef11246d15d89fa723dce742d771151885a8ca0a232f1eebb223131eea08acc2e72d1579d45188a9c485a4ed15d8b71031a2f75ba2c7ba4e738e93dd6ebb304a3398b31033ce32bb22ab74387f2041fcc3110c29eb0485941a1a2e711399392340d6e4547585b455e6d))))))
(br 85
(br 129
(br 72
(br 62
(k 6 9 0x98a132f22e92afc989355443de1675a092f2fdf250c2156193c4e532d092a2ebfa0a52fd28298ac25845da891252d2f3dcbf14193bbe531d)
(k 7 13 0x3a875338c642cd74117ef923298d4c3594185d84b090b291616894f1d23291949859430d650e4f61948b742493c8c5b9134264f29a686b287191de5fac33124e77ca63a5d127848a71aca6d1435a17619686889b618e9b428c8bafe8217e29c891ae27178c94b2fe52fd))
(k 7 10 0x8b8973e94a43ca34a8949f494a5496a9a4a63a895acc44a86d1292a96e44d2e7d4c9311f3392329ca62c525a3e9fb295aa049494a2263cad49728d122527d0d689abca34c8ef2dc42ce694ad435a8d2ad110a2172d475321de7ea5cfa14331c747bc648ba3b310da398a398dbd12c1))
(br 123
(br 90
(k 6 9 0x11d0899dc443f6523f4b73163a24c950b6890b73be76476264f88d2c226229592b51885ca494c46269723a267414662e1613dca6268583da44791f419d063d86d11e33acc633ed2e2327)
(br 139
(k 7 10 0x1fb1314a4cd134cabc8891925b0b3f502a30933b899419311fa49cdaa54793d1b431c7474bf51242cef3f4fac1262b08b7748839692f42c42e533d534ba45519444da2244c4e931a14a8ac29523223ec26d8e93b113130837488cc4d1e457e86319c3f463a088998e5298a149709dd05fa18e3a54d4f29ea9ca4e9859ccfa91)
(k 7 12 0x4a94a48c752b0749cd2a48c2c304918e87788847b049185ccc0e693a974148a1e89825c898eb0493a9e18c972523bcb318e3a730b6598c727a0a4616112c125c2ce6649c630b7a5accef8ea46227d07d899291b47d07da0cb616282910fac18e86d1271d24e8e9f62299)))
(br 119
(k 5 8 0x7ec8c445099797e27a792541f522bf2820af4b88d0ce60d11f622849e491a552f27)
(br 133
(br 147
(k 6 9 0x12320c3992e7d314b318a45c9f3e9664449491784cf494cb45a8e6b32ecbc2cce64ba541ecfa22e599f44d51248bf4206a72d3987d0fb452ceb53f52f13)
(br 135
(k 6 10 0x1d259a44a312a1bc9b48c5422ee91ad22608af26d028503ea6453a249588851a6474a249568896a4b67314e90ee12b413a62f4340859a9cb703ea046ba1c5d227325e1d2b3c5e869194697)
(k 7 9 0x3462a4562f3d0d18ac741a26b2967608952b44bf2d0316472f286448853598aa310a3e8918a9177eba6aeaf073979d2111ae9dc5be2f130919b8409de2ee95785784893ce61cd03370b262c1c6892208e91ae8851127340c5d4733)))
(k 7 12 0x792fc2ce3a07d34522b325e790d11f522bf3fc9c44cb34883e82aa4567273f4c5339231153c97f333f93344c4aacc44d669139c3c27e4e2456e628d649c48bf49b112c589abc2266a05e68317476966b7e888a258aa3)))))
(br 148
(br 129
(br 64
(k 6 10 0x4945197f1944c5796e2dcc550d6a29c5f1ccaf16b1346d341224cbdd5e106f75b84896a53d86322d4978912d64e62a9e272d11751bf4459ee438b54b8b55381c46b8b94e7321d46bd)
(br 57
(k 7 12 0x294254975a946146992554e29484a8ca7a89c42d4fd5288d2f53223b6711a5ed545796a12e42c5cf751d0ce3410a529c8ba8cb58e8519c57b310f644d0b968a52548ba8c5ba4eb58e8b72ccb528d1ad103463a71234fd5f86f23435af54644c629fb674956a1748ca171d1f4fd14737b154e25e4b1ec93c2d662fc217434cbdc21cbd1f53229d092ecbd6e91)
(br 43
(k 7 10 0x27c45a95de0b52943dd6a7fa09f52e6109f28e8605f5195f17358a5778a1d9cb72122be2f5124e4395e2871d3f4fb414b9c4468f22bc5f424e245c5191759ce34152e3a22479146715ecc477877a9452a1495968951de38a963a06b57a6445a944756a973e852a5c5392eb515f2fa8d1ad1)
(k 7 10 0xd68d17e9f17a2be86146af629c44291a3dca34c89f3e92f23a7ed1cef4388d1ee5186b8e8fa9957d044c8998e8a346b44599a25b8b727c5396e579668da68b52dc979eea5acc35afc8712f3dc8759bbe3a52c4fafdfa91))))
(br 123
(br 137
(k 6 9 0x265334788f5fa44688a288d8ca64a2b4522b31453e94a4cc814688148abc2cd325148e91a5ed462e15ce706b2448196c2c8d68a8c1c48da68bd88846a16bb49c974a95123b6144632b5)
(br 133
(k 7 10 0x1cc830bd39a5c07db1a86834bad45d8734ba940be39d15326896a0be9390c17cb74c9cd22b30d15996a132712457a40a8c1bc83a18831bc990b34c9cee62a69126e993587d2143ea649c90aa3408b51cd2eaf)
(k 7 11 0x29448902b50711854b3315e232a51618ca8248902a3106afa1c5c5196e22e8d122b717b1995845e5e911462bcfed112f48a82255a32d0af3f9462dcaf2cd228d026682a33881c6829948af687150f699873ad4a57e933099294b528e8699cbd7b11)))
(br 133
(br 81
(k 6 10 0xa745c37b9c1ce38ce44de3a469172457b15ab839b9c4c8915e9267e6b08ba6ce22951e122bd39a5c9ba2e5392d45d0a1aca094e735a8970a79f9cd7a81)
(br 93
(k 5 8 0x2d545939452d52f1307d07f93a66bd4c89752ba40fe999f43ead4e28889f2d5a295)
(k 7 11 0xa72cc4ddd2b71664794e4aad43a56e598b724e955a9fc204a18e72f0e6e944d7a28639cbc282730fb274cba4955b84a902833cc50d3d3592a730e6798f31cd2a0e76789c9d6a9713748e7e1ccf32cd33081938f31cd2f3d1e6418e659cb49fa722ce5a6b9791727a2065a4bd453ec9e2604940d5c911331fe8268899d85231d27245c3cd227d93cf453a821cc7f9bbf5d2af)))
(k 7 11 0xa324e2d5fb111275e8bd2d5fb0914e24e8b073a18fd49e46975a89b5d847af4999cc5ea869b51c5c2cd6a18a93ad52e2548d2d4b3102bd071206773351c4c4a85ac9cf612ab57392705acbc5996a7f93cf61214eb516a9708d5aaec2649111a3dad64eaf8989bd04e70409fe7b2717f1914e5297f117ebcc11e4457ea50a5af53d84ace4e222b3458848bf7ea943ce127eadd2e0a55fc5c3f54b0944576ef))))
(br 71
(br 123
(br 133
(k 6 9 0x9112236aa6a29cc223134bad42e6bb086914cacc5e87d4b9195a8a086d4ce33610ef39cdd82a50c18c87531515a0895a2ec13796a455a2a3)
(k 7 11 0x4cc224609166152c748e8d197c544648cccc489274c5827ed4d4a4ad3351c5c2656614145bf445a454a504e71ed6a39c73d162e1f422ab74c94a5a946bd978a5a44938c24588b9ba94a589393ad4a399c44132c1061b0ad63a474a31226093525cbb5191d5ac662e304a587d93976b322ea326e93ad62313))
(br 133
(k 7 12 0xe6b50b53fc9c8892f4887344d821223f545584e71353839cbc1cd32e92556e2442ecbcb1a549792a731094468b135a92f304254e679a9c1f439a65d2b7226b593a5c6092725e2612e997485a9cc88941445de7d4aaec5be2e0e76f738bd344c1123339b873a6f39454538b5122a79bcfcd626c854093704d6089153a122956b3f1432873727a268ea62d867e2134f2869babc5d2ea3)
(br 121
(k 6 9 0xb72268489588ad4223275a9fc4654e5a85a8b529cf30912a1f4bd74c464e8b0e68992313695c45150a8a356b139f8fd29cb72128888d1ed2b89ad64e97222a3a6e4244a8992cdd31193888ad626bb)
(k 7 9 0xa31164b947110975e96a4cd1551c2417ea52d64e0bf2d64e739994b4cd47171665a84698a93ad52e45ca72d50908511a5ece5033351c4c8b8bd2d42ee671784848e4f2f0b32d5162d5234b8955dd2e22ef))))
(br 64
(br 169
(br 87
(k 7 11 0xfd2263f498cce2e09b7ece4999473113e4d9467ec26470708d898a325a7b9466f08d7ba0e2e21c6b22ea391c0c2d6964be124be3220e9b25a93a96a789bcc9188c9f33f5bc83a6f3912d9cc9e265548bd0d464b4244999691b197b9392824ce6f25465d30b)
(k 7 12 0x7491642d033dc8b4cadc83a1641d0b4888c9b439ccca591319cd61b47d314e691818bd45c267175fc0d16a7081c65095b92711337a970353ad48488d2867326d0929699bf62e899177b826d7b0927a4697b312468bbf60e4651317b231254b6261d489544e717818fd0e64dcb49c90939ad4399174daf616a3))
(br 155
(br 81
(k 6 8 0x3e4a8cc4f720e8c94352d338b93913cf789b9c4d8bd398849ccd64b6aa505391324b4dec12d4bda188b9cc46abc8baf5d30b)
(k 7 12 0xe985a1e45887bcc74c2d2eb708cc2d8a93874c2d8207d1ace92827ca5ec587bcd161227e9cd272167e931216e987bcd2ea720e878738588ca1ef3085c9449617674c4c587884d9d0b939cd4e21287bcd0b3dc316327cc4d2eb52664be463e6267b8418e72f2329c8acce4ea1746ba89f313232f71227e925a1a2699ba616af))
(br 133
(k 7 11 0x39873608399f4e9226c54ba9c4a9ee1f5d21c4749f49b4badc399431f29ca127d3152e40c9712f49de6849cd4eb50e64e6867496a10673a466b3a57aa30f74e686174fd25a919b4d648c35cbc2133f53a2e5564f13272f73e8f94647bce58a141929f5d2af)
(br 129
(k 6 10 0x2448d0eaa312e51af448932b71274654e4c4f944ad450c44cb4da7e8a34691310ef30e25b9fa468c71748cfaaf1f25b93e3dd135784c61f2f44d4ec5)
(k 7 10 0x57947230b72d4af79c24266a72d43f45ea6e7a50ceaa3739ef170a89f2b54b884cbc628faf95785a98a9728635a8dce146e77bc4c25d6a1cd461ad5e1fa3e8971cd1362a9c99a264c546bd0fe30853cc58ab57388b25c2ce7d4bad41cc973b87ec94a0c9ece1f33d3a516a72bde70f)))))
(br 57
(br 155
(br 133
(k 7 10 0x12a7493377aec4890f3e8fd60a5c1ac93c4c50e7e954bad44bd324fcbb07d93a45d2b706b488c504f8992a7d1124d522e9938aa9393e8bd7498b3f4ba9c978c516a36a5c4494a1d5326b8983eaa6a5265ee22436912a50fa36a641b4c28d74abc122bdb784c96a68cfc6898e862cec13465a12268d544bd0c489ac60ba62ea3)
(k 7 11 0x429be7ea5a8c22d4a53947332128894b14a4dcce2eef24e263635d9152a28acc4c5519112631799c1c445227ea1e998fd14a4cc455e286994ccd151bdc7ea4e4f55e444f9aa848a9caf628af18a99c75ee0f735a8dcf1316a2643147d9ec9e128c84a9d32788852936bb27e9789897a5cbf097b152231516a70a0ba532b70fd24f673154e2a28b4bad61ef3))
(br 133
(k 7 10 0x12f5aa5c5ea648ba4e236327104daf51203ea5d8a25d12bd4c92b1109f9ad32146539b4bd44835cb52a132af26657c9793a9cfac111a2e8de53d677987d8486f0d662af5461b45d18a314ea379f54e0ee991321f54f351cf09598445194cbdc2e8da3eba56e91)
(br 139
(k 6 10 0xe2bd0c28d0e78888d16e912f633431194c90346857d0c862352f12268cb696848912648d9a9ac468445ee995b849683035384c91af7579f443d2243d7a1267d2f48d9987d15e8d14e51af60731)
(k 7 10 0x57c2428eb2d2ce97984c9cf430995e8af3ecbc4894657ccdef11053895a3be6330316517b2fa18b79d8a72dd197c8bd09ea5ca3a1ad44452a4c88cced22b3738bd22c368fa62a444c4e9488e94cadc24a93d9d2e122c553ad4af79c3cb2a5e1c49aa4a917c92725c3e52f8794725e4ea70a74491a51d32af7984d5821c57aa315146a4e62ad4519094d52748acdcf13))))
(k 7 11 0x16a4f83161e1f64ef353a2c3cd0e4d9093bc99c1c1f5d30b44d3ebb25e89915446aa2454126689c458a57422a919e9ac2649135c4c5750a1a26320d33489134cba6164bd0b474a191d89a65eeaf1768a91522af7a191574842a2b076288ad54226163de2b430bd85ba448e0e859092be2e4750b48b16ba15ec11fa1fa758590a3148d8aa44d6a3))))))))
(br 87
(br 123
(br 134
(br 121
(k 7 11 0x971cc4e94a8313a1ed423b0a5418fa4f0712867a2a4ca8b08b2828d548ed1f53a528a54c9dc5a921a0cac2949996a661de5e1f4990fa970e2a595d144b92176c4c50e5e296561fe761d49d0e241d2b37a344690f549f68211a54a96661063ea74628fa60a85db31)
(br 55
(br 70
(k 6 8 0x14d8ed0460ca43b6262a6664a4eda19dc9ba064c6662528bcc687192168ec1c486caac9454de82184f1267653163a1468eb044ce87319494115218e86a6a733123aa291598b062f2b)
(k 7 11 0x71113389433ea5c899137e93b4747545aa4438d145a944c5a2999134ed3388921305da0a39d931a1a67410494186d194c545d4e2e20e95a2e4e5216888ba6f190be9bcae8a838589c934a5222439946d1339e9da549f63aa11438b87b9d8a9898a30fb1309e1d5023bd161625240d6e43d33549f63a99))
(br 44
(br 142
(k 5 8 0x242419473b1175050651cad13141958ed2d64f030778b931504fa2648d22d5333)
(k 7 11 0xa52665a3b4d1909cc1fe2a294a12365a3b452b4642831164a5a24562ea312950461304fa22c859cc77529114a55333132528769fd332672150845eb29d2b2a11215a921125a2a54191113388d24196c21fda3293ec9c344ed90843cccd18884c9f48d94c4c5a91a345613e88d2d4e21a2751f468a669d888529528b16a971069d0ee8d8b8a19063ea748d285db31))
(br 176
(k 7 11 0xe2970660fafd4baa42a5a21844baa4fa25ce2a50fe408811ecfa1d43e98a8141a746293b14595c2c95c768220c8722c3d90e61998309273ac441d440c9d070b6888b045408a09150b3aa0e2e0dab731519305daa10859dda22a4549dcca1b43f9d5420db0b4a48792f172a4e21b47f0e681adc8792999a2643d338eaa49687712e3d8ef2ba28839cc409de670b22619652689114a65a78c9cfa99)
(br 33
(k 7 10 0xd12a4418a1a76b53892b3ea5c12f2b41cfa25ce241a3450ce24f5074ac4bb44fa99276505471a276d160612ed145c41bb6861063db4666a1033548750e93ba045a9c485a867d4b888b44ed1113b686999119da2d422932713d93a6f0b0a98e87d93ccc3e8ca3ba0e42da33b12e1dd4a9487f49d4568d0d338d)
(k 6 9 0x1a27d19516a91274ed0e152d145a94249e21f58245ce28d22e45cfa42da2514344e6359f6063c4d159a64558875988b3193345ced13924b4506a1))))))
(br 116
(br 139
(k 7 10 0x4c4a6a5a9ec845752d46c644892efd23a7e89125e993e8fd4743ea7b0b10f448fa57528489832b50d310e64b8ef1346ca43f48d1fa7d39831d0c2352ea5c4cee18c8c8a1c9d197ea049491d95a3298a35069d115418779e8b7314448fa418ef2b0ef198e8a318b3b54d339891942c4eb142249d3bbf626ab)
(br 104
(k 6 8 0x27499a770f0fa4b6a71314a4a4fa0c7434ec442446d0e6a59e9fa123293e83990631dcc52d748ca053b0b)
(br 62
(k 7 10 0xa1a6e18e9e5754578ca40c639d4e6e95850cde671d25a4ccf39484dd163053d4c4ef338ec3c319e6295379987b14a8b127a798c4c94a4e9de871107313c52e3b2b2be7e91a77998fd2961dc639cc74a98c58e92946cb69f13)
(k 7 11 0x8ea8485a944ae1e4a51d85a34215225091a4a4509232d22855c74a12528d113466b21de869d30ccc14a48ca448bc62a2671d1225094b4523af14a61e244a10e631a96228b2325153d94a3a12b4f5e2f30f195c762a28d331e7190da4ed0e2213b6d13b5d09e0f394d64a2d0cee59cf4958733b9671d8592927490a528d1533691b2d2168cc762699))))
(br 140
(br 78
(k 6 10 0x1432862967517459988a2d0c3dcc506d12221dc5f43e8698a24a2aba8e8474c283103299de2e13124a227ea0ca1a664c51d819dd6ac50f641814cc6838b85da27617693910e3dc45a2a1)
(br 85
(k 5 7 0x910b5296aa2d4ed98a244aca344b1496a3a0c33311241c5c89a64da44ddaa1)
(br 64
(k 7 10 0x91107431fac5132689daa107b969fa76876a7b533483dcb4fd1428dac8c548c4c2ea5a4a51a18b614e5db3127a4c91a1746d3f48d448fd1b5a20917e91b431fa6b3283467a6d235421742ea728d3f58b45)
(k 7 10 0x62a341851268a94a191142d66990b31c532216d15291a1326d23445a95122a58a2173d3f48d08926a8d24626ed152315272a52228d5344d3350c74cb3704d4487ea3a712a2308e689528989664c6aa714688ea647e9da8ea442c84c9849159a34cb29))))
(br 137
(br 104
(k 5 8 0x264fa1ec7d4e89d7684d2741529d3d9f6536509149cfd768ed94d4c264a127491b88d30b)
(k 7 11 0x1672130445ced2ce427cbf48e9f27108d8b89d5a88d7691104eaa63b330ee2fc5c4e88d49d22ed3ecc4888889f27da789693b1127af92c31d9989d0a937aae2e21c812964866e8549c98a35daa11f2276222ac7ca3b371cca2a1c4092b9b9566f9988124288a743f51144aad6a06f448a7a247d4baae2e10aa6cc44f50225a895581cdfa899bc85dac5))
(br 131
(k 7 11 0x23a7d2cc88885acc638e902455110fa76c9c5187698ea681c75561418e863889f48ebb53aa1048cb6228a911484fd938a31cca096a9d1123b542ab8eb141ccf12762a888f1167370fa18d423c5668707d4c87d4e9cc205225090b4ea0e4ed107d46921409154748931444ad4ed10318d4240c8198d227d558c50fa76a443b58a3ea35e20eec5142ed344282f32970388903273538e9f53b31)
(k 5 7 0x4b49d1f43ea5b0b48416698a15e214385a0d3b151029484baa5e305))))))
(br 121
(br 116
(br 134
(k 6 9 0x4fc4693a52c8497d5c29506296bf3309d294ee274990e68d22d6e4649b22a8d53c3c9e8fa1c54a10b3b8774d984a72227d4ed14878205369d06990a364b13)
(br 78
(k 7 10 0x16e494991f64e5b0fa93a0c9387d29c77a2a5c29c4ba66864fd2bb7857d4b9987f93d7453e4e4c4970c727afa97453ec44204639394e1fcb799c144d89924a7d9f85ba6c7d10246a9cc62533d4645763225e4b4524b130811e28d5394b574f13ecc4ef0f)
(k 7 10 0x7d29c92a324f64293c2c1f64e2866705085cf54a14e912942265a85a22993690b24b0f4144cc44fb4512d3e83ba5d5d24f3d858a58282467a85294319168296e7d22698a361f29095891939f62226493a3429f294ac4bc7e8a2e682cf64e7d8582535d24b3d489254c9f49384d18e4a05319d4f4d13b4d8ef5d98a361ef1)))
(br 137
(br 134
(k 6 9 0x21c4da5c4ac774bcbc9089724a771fa87b1d1c1029d264485da8d3b90e2843da043b9cd2f3f0992048d538849dd2f0f)
(br 78
(k 7 11 0x7e953234a9a6e4a50e323b66289081296913f52f0819392f0b4464a1274d92554d143184154c3e627d0ae57d4b43c2fa0f09296ed21ea73d92b4b8a7aa64694e6343a84204e6107a996d4b23288ad483c24f62054e4c5190c629c8c5a90298d2d0ec5)
(k 7 16 0x4c91a712628924a2253d3b6627d11ac511a38890c7d314487cc9476cc4fa1da9b2327ca9d8a52c4c912082989f4c5224a13d87687d8491d3727076c9cb63787ba5c1c4b6c61127318e96a713253942870fa50a3229c5a88d929da5b4483ec95093b53697a9a0497a8e23292a352f8788d13d5a9da892627d11a48b164f29)))
(br 130
(k 7 10 0xf124e515e31f031c1d3d4253aa114a539da3b53a2a69d5089d3c44093a78c7cfb31152528ca16ac10b529e4efd3b5123b5420fda2a62891da538ed989534bc43d3c97d8612a14ec644e845aa4a5389113e90f14b3313350bb6630d)
(br 67
(br 134
(k 6 9 0x98a74a514e98a344e99451e32a10a13493323f578c9237e8a162cf45064640e5648c62cae7e142c583d64419024ba6255e121069d2858b2f)
(k 7 11 0x25a3c4fa2dc95b1418e97274ec44275425f4fa274f1938a13165f09131818a188c7c9083ea85f20630c67f3ec94408c6a102dd4ca5ac263508fb31111a5a46c54e8938fb2509d448fb3114b4e92d4f4ed4bc979db4b48b15e307047dfb5328af94bd022b2fd9492742444c7d3120640881d6493d2cc6a1212978fdac93144509a5b153b19))
(br 144
(k 6 9 0x2049d2168c840a744ecc60e891322d45ba75030d076c9d024e89d2942354a3b53b310974ec244e9961a0ed4ec647890b4ec94274f183cc5125d)
(k 7 11 0xc520e8a9da84cc441d0f7882a91a54a05290fe43d1a4a552f13e87d29c84a758b2509a848c521276cc53a43e531910f4650243d196095743de225c3e8e299a284b89922c977888ca1f614a502a9848a524a53957515da8d08a9de4a22c978490f53aa6630d))))))
(br 129
(br 137
(br 85
(k 7 12 0x1fb0d1524e8a94cb4424e91319fa23b514a55251cfd0cb27868912572720e95922a99884753248aa45493a48bf5a27d0f64b4ed3991747632183250ded17ea248b851a14918383e5113ea4435a155223b07123178c84298c829da7b93a844acfa42897275023b483a15420a335c5c88a624d5394c6a70711135a5d12c5)
(br 134
(k 6 10 0x389529707b4b9f48707129e528d2524445491a93ca6c2651114a6be12ea91da8d97899aa4949da8d3f68e771099787baf91193911a3cac21ea949d3257cfd43843d527e9ec4e529389527ed4d2ed1)
(br 78
(k 6 8 0x444910c643ca9989f48893146a248790f54911475fa1ed1d8cb444b88d1458e98d0e11b4b25d0f3da842248d4b9461f481318e620f4b25cf6c5)
(br 148
(k 6 9 0xa1c7493bb499a2e245da7d15247d0f45c8ba1eafa251b2523a4955346c6449ebe14a489365a768892463a1232706b244978eaa4fad110a27d120e331469223b502c5)
(k 7 10 0xa8a648d13245d1a712627d314988c537a244c912264fa21c7d2263a76b448ca964b88934436a860a22446a8498a4a7e9f44b8978b94ec57c93134498b15da3e5093b44d5f2c50897cc9425d6a0b5a5be4ed83cc4829fad122e9686f7ec66a681)))))
(br 130
(br 134
(k 7 12 0x50c99a5214f0b2dd333b4d1a282856e54b46632f2c21532f68a564ae3213af1304a10ae9c652d18e8b54cced12ed10ee50da28c87d1d6566f98d1ca4a5299854bc4b0c668b1f25244499ce65622ca72d63229cb5b084baa488a86a6a9488a85a327)
(k 6 11 0x9d1614e8a92dc24e5ba5d6a4ed84fa2c32744cc49883e9c485948a97885092744aac54bc412e7d8eca656d10a524ea1252304a155a263a2944a5458fa25fa47c652728b9333087b53a853b19))
(br 81
(br 131
(k 7 9 0x11923ed126a3463246a84c506b4493546542112a162aac9cc342469d509259a84ea1b238c84e9e2852458b090d14e89d3c51a1da44aac46bc4338a9a966350a766a112ab2c2a9a750d8c827d3a55d5442922284714698d8b31)
(br 139
(k 7 9 0x1311454c5124eb143f502d10c6468fd0ce39a35123f5a2274a12441ad568962c94a2939516a651531a18812354e13141a7444aae9e314a147c468d12853a5f424a2a531da584498aab06741a74a284ea46c2315fa13a91a197c1d51243d0243c6f46a9eb319)
(k 7 8 0x25f254651f044c950d46925435fb6723a344678f82fd151d1fb598c9113b42ccc44691943c761b471478c88110278a444ae1a28f598ca34de11b1f11b251224951d46b142365254e3b19a5885c6485c950d1124093a46cc4194a12247146c761ea7)))
(br 67
(br 151
(k 7 9 0x9d41c3e56a769422524ead44e9fcfb310813c56ed11e25cc7893a13b5183c8cfe12e476bf2923e2d48fd14faf1468910b0a62534e9f44ea856f2523eb0a8a071948cb6116d196ce53b445aa6691c1e4e0da710e2b50e23ea6414cfa9d0a6849da68a856f0d)
(k 7 11 0x1f4775b96b2514592a6209d31a8424ab09963ad15bc7c7c84898d3a1233178c1c4765223b1f4c48ea853b1904ebc5618ea4a1f28126291a741964f298c8959a2b0add193f447656919fb4711968947788d1768d194a472786878a1b273e51d09994d6f1a2fd4e9e286c8e0f59))
(br 53
(k 7 11 0xa12244ba163c552d128a264fe0ead111da8a527d5489114c9495242902489dc2452e8962c94559319a83eaad0f1e29154842542ab122f162c1c1453da5ce229e1620ea1628a720e7f28268c3c92a82688d187a5d530d)
(br 134
(k 6 9 0x813044ce3a13b61a2c440fa99a2a4a515daf114a9294e275db312c22dc3faa69a2de8b0921e2a54a1fd320ab419fd3ad1)
(k 7 12 0x4241c489a2ca5071da47c545e31d3b4fa224b51564ec1d8b31102559e2264a9244f13a91120448aac46952f1a8846a04910fe48bc5da23a98a348eaa448a62b794878c9c309e28d24e1e351839fd120974ec44948895587b29d3b31262811099583b913453dbc58b2523a0fb4955483938548fe5bc76562dc7b8f8a926420e4e911093fa764a2a4558b741a445550f3fa7662d1)))))))
(br 131
(br 120
(k 7 11 0x628fa84be4688d193c1484a8c5aa1e1fc3ea443ead4d141876d2c629db3d59896a250d0855989a5652d3b6aac5345473b068a0e5e3145ac3496b45464843e96a68c164f0b1099282748d5a92776a244d5279790e21e9f829f6624c5091091f53a31c9e1a085a5bb5090fe0fa9f3584fd8d0f6b6281f53a6304ec3d0a48aa4b742c909214e890a747d4f89d1da9143c9da323)
(br 118
(br 137
(k 6 9 0x2671914309091318f72709b4491a345327321252d61546322d493a466242498c9ea68104090e3da8632455332a64f8c63ec9e629d23224536628f927e66525311ec50912425313ea7e4eab)
(k 7 12 0x1367ed8cb18d1a5d4ca984fb19cc4c8fd454ca2361ab308d868c555953436c608150a6c206a719344c5a5a8c20e324653a869415648aa32a5a6e3f5069d10997c350e46498a248aa84c511262bf4328e63491998b4546284215421f53b3182ccc97a0a13f054bc9ca4e849fa319394254753408b7a1c68942a307d98c153a09f98c149c831a84c542a8d561773114709262339493ec9e1b23))
(br 124
(k 7 12 0x2a43e98a8d14e892964aec6224a15193199898a24246627d06d2167aa10e2c5899392ca9ed2c27ccc84843d5666909cca318c4498afd1259c96d5353da5c4ea68110520a90d2ea699898a6c99a444db1426c9199a24122428fb3da5a66a189898ad43690b42a84368fd44b1546ab)
(k 7 12 0x12344c94828a35ac64d11215061691b142833d2264a1231308d244cab38c8b31cca32a459a45a250422f418ca3a91226814858b3723e48487a471f449053e8815049b92791c858a4844f91f40a8c8cc4da29d0d64489d1ada241492a92245a3133e8811274090a49d1d44c858aab040c266625a9ca8d218585d953411a32108190c26470d))))
(br 116
(br 120
(k 6 12 0x12e8ea34112972de7e9391d3b94623aa2cdd2759a641ec814e83bc751aa724e1dc40c9c3d9065cd3749cff1d4eb4447c53ca68a0c75713739cfc39c3e3a20ca99ce4e7d)
(br 130
(k 6 9 0x29c4762e8508baae3a0d193a043464e99c34da45d0f10689c9c43672a8cccfaa110a4494e3e92721493a25a2a51453e8a724ea7a8a7d40844e667d0f6a7102214c641c5d429d)
(k 7 11 0x214a29b44667e8b9139ba34998e64ce264968a7d11a0ee814e855c84c14488510727488609028d26e1ce2e26e734ba2445d0a4ba44de25c9ea9f2726639c3c4961ea785f53e2e93d042768260893d852230491a4cdcfa23460a249109d399398984e9ce4e4a48912e9da2a054e103372ac9391d49ee64948ba4f3940a75a2fd)))
(br 120
(k 6 12 0x4c94eb314ea3212908a751b149083ea6e0a274a75192f4844d91242c1440a8e3ed101dc65a2cbd2128d3223446d154e4bc28e8a90d5c4767b3f5a92128c4ec75a22d48289990b464f0d)
(br 124
(k 7 10 0x15246b1429d1789a4a8911a9288989cdca994618b21112a39288325e7328c5098b458c84f5199fa9c4f48d5098aa9c5c8ca727e85098b3d99cde26810d6225461b63222ea131426c8962bf48b9f626ab)
(k 7 15 0xb1a664f41440956399ac53a8c204ab90b144eb449b9218ba4e122245361229749d131108955c858a2749b89b93aada3130a925d095052731489489822449d68868cdd1751855902608ab68c9e26274ab45c2058a2ad5f44c9e432513713b40c5d4629cd147c68c9e4218238a5c8d16a538b0d662e29e4281346270d))))))))
(br 132
(br 98
(br 81
(k 7 11 0xbd1365748f8755386f23ca79baa487a369748bf454922f11194b839a5c97a9c32a268cc5d2303051444f11c5262a4b3428f12a691aa454a15362d4a13f44c9430d274a08718e85ea85f210a7110aa176c6c48d3af14391d1cc9d22e56e3a818504eb4b2149ac0c7376c6c5e89dc6d2376bc52307)
(br 67
(k 7 10 0xf12742749f919662cce7270a72cc9f769234e96b1b09d2d4b33f88ca632745bcc9988da5d420e69d08ea5f334ea2c8da5d6e46d330f11ce4e8da456643459c6c4364e2ce367307397a3a9d10639a5d6aef)
(br 137
(k 6 10 0x244275513e9230f136478f3938a91f29b2cc4990a4c93aab8387924c7c9faa91e69d21691539cc3e90a0ca4ea7ca748c0c4f49b2729ec9dfa28a2ae567d2460697)
(br 144
(k 5 9 0x9713346d2239c1c4b96e5991b27449885a66414cad424f634c93aab137434ed4cacce6ef)
(br 60
(k 7 10 0x25c4592f030e22ac9d988a978bbc2ac78a4d3b07053cbde640c4789d5b92f1b05ad067b27778b52649d839cc76a6221eb709ec3c7f83aa5e29b1e212f2f8189d08d9cd324eadcb37784d9e20ee7f40d3a39adcb307397a9e0e91)
(k 7 11 0x1074f9fc3bd528b1de2ac0872b559fc98ad606970975a8a72d5324c4f316eef16e4f6b2f14e877132a7131799de8f0b5779254360697549cc1034bd3e620a7a5d57033c64a839370f13bc951910378c1d2225c8dcdc3ce1e25c4c922a781c9443d530d4644c90f48c1ce6216970598fd4fa460e1264bcc4f11321faa94b9cc4b92613f3759a45df1b1e242c85bc52242ce6264a10733c54e9179c3e7a6b))))))
(br 104
(br 78
(br 95
(k 6 9 0x23afd08707752aa65e1f4a5232878ec0c958872a65ef32664cd3e1033bcc4a1111b69033ce629e9f65e256789339b9f41f52643a863aef09f24e36798f311639ccc49c6ddee7)
(k 7 12 0xa33fb9d0b07d23d0f318fe4bbcc4763285c0c49d1b4994643d270fa977988f28e16fd093908730e6933c92725d0343bbc8390d07325e267d7e83fcbc85942a323313818730fa39c9c3ea5c97c0ddeab11e839e6485de27c7ec4cfa3cc28d030b4d83da5ef340d0ebb))
(br 82
(k 6 9 0x25e5608f8c97f3d39899aa61af310a25cfa24e8b8d91941ce629a91558a910e4e4714b9172786c0c24c874741ae373d3991d2561cd233d4789712e4f51d489cd7e24448c0c3ea5d56ef)
(br 90
(k 7 10 0x8f1ec459d41ad264b8a751a0441dfa39e1a1767a79116818e740d464ba1c939e62ddde738791e677c14ab4792643446dde79cf44a606871277991d4f5df05206799fb134b9f4899073cc2ae5f03a685d12e2ae16ef07d4bbce7a07d939524bbbc49653038e82173d55c9c2270b559cc46cab89aa48e88f79a5dfa91)
(br 84
(k 7 13 0x7ea2c89a0a9b0ba7ea44489363bd1e216f1266ef9e8731d41cc8f85cf5fa8512bb28f139c3f4918da66ef9e93327aef3cc488b74592f039793d40c4da062dde72b12779a064f4a2a7afd99bbe0a3bd071ce06745a7c7b1cddf3348c25e564ac97c3652f315686855a463b035f89f156910575d893bcce739a6c2bf03a2a1e7ea5e267d)
(k 7 10 0x11d43479882aecea9b1035f8ef2dd2e21b33514f317e82bbd767d0938d91e39d4e3f5461ccf10faef0ba3ebcc42cdaa72856e474536066d2267d23a8d9e64de16fd5983ec1c49c476367325cfaef0da42d1d3ec0c359663e839c5dde24f1385bf55691)))))
(br 80
(br 67
(k 7 11 0x9d2662f4b317ef98d9fc769195ea8c28d7a24e83a268caf4b376b9c2fd3a4b916f30932cd2224d33266bf2ccfe236b345893a568da4cf34bbbc459da28d7a22d1d0ea8aaf441e62ed8d88b28e1a1fcef1075863a82c644748b7788ea5e530a68b3f8b0d051d2ee8ed145863a7f31afc55e568c941514918f90d4663a2633f55497d866624497a4618d7e7f83add3b03)
(br 77
(k 7 10 0xbd3b427576ef1f24849143d2e2f4ed3cd771308b1fc8cd4d0f116485335dcdde649c8ba4e20c90bce6ebb12745d375dccddf051234ccfe1fd76246bb73873c6c1f53a3faec3d927337783be6e879fc868694ea1e971ce839419baede6bf10710abf768750fe40c1c329253a869194aca2f1b76b9d7aa3)
(br 82
(k 5 7 0x23c44e06ab11e9721a2f63277a2c9e8ef9988590890bbe1abb08f4b9223bc8f2ad0abf)
(br 72
(k 7 11 0xe741c55bbc40c931de10b3d83ace363bcf347842c1d0f40d566b0ed8d89327c8f0d6975e90f3b44662e8389d3b64f0355c4c23d7a22f03085319530755a8c3f88ac0cef8d836bcd1e0fb033bd56073c9d2679869819fd3abf)
(k 7 9 0xef0bb32c945b9df0d07f5dc1c83a1679cf428b618185d9572b09d2ae573177c145490f4b885d1419d3e49ccd771313324c41d267f5d886c0c818e799bbd1640cf344c798ef36a1e814b8ef1e6b70c68b1de5ba4c939ce7789fc3d337983690749cc6ab819fd3abf)))))
(br 134
(br 82
(k 6 9 0x4bc7eafcb09df312323ccb2b9dfa16a7322c79a5cbb77c841335fbf4c27d11e3f5464a5131faa310e1cd1e518ef3cd2f3d5a92712f8cbcc4f5cea0bf44b91b4ce8220c9797bbd7671)
(br 90
(k 7 12 0x4fd3b29b2f0ed3bce7a6cc451bc441e9a73a3a3ce5239ddb211e2465023bd0790899c1d0351d0427477a664228de265097265da25c35a667a266263b499519c412777a7499908bb28ca74093d13aef78893b9cf34a47886d156c2ed0e745a9c3bc95bce7a89a5c39dfaa338a1c7993a3a8f31df1d9e8e7474a72064ad2f79a5d0e3f6267d)
(br 78
(br 62
(k 6 9 0x1e7313c4779765bcbc7e8ef3cc4c4afd865f035ba1c5dc4c081a0c0d6e2564bde616e7f81a66ed9ca4a46dfabf)
(k 7 11 0x1367eaec4d9fabf093bbd5626c9b96373936ef5dc8441ce74d9de26cef5fbc44be067789bbccef24251b9d7629aa0ccd031e7215b820499ade776113b48533779335bd34fd5f8fd0998c9fabb1de7992f0bf3bd0606b743855afc79cc444ea6738a31e6bfa0a04518799cc975b89dbbd5620e9fa6ef31dae75dc84518f339d1d5fbc53659))
(k 7 11 0x2dc1de79cf56e519c4650f340e32778715ba1c51a6c1e7614f56e1cf611df415d9f444c73a8d3640c39e524a487a065ef31fa20679a0e71978fd5fd043ccef39e5211338bcecb3117e236e79ebc4faa9))))
(br 140
(br 56
(k 7 11 0x8f9e90e6d0ed51accbb0f35551f5391e1de79a3d6e11647889c1e36ed1265bce628d1e6d59a442cdfaa90599cc11e5d39aa454ce6971324bbce7a204829e68727a89a45fa10e9728c2cc8fb7897dbd1739a643992e9176ad4122ef9e9414f5fa3f436879a44d646e621ce8759cf4e60977789779cf477c743992e519419ebf51ea5)
(k 7 9 0x2f44594639d76ed90a64398ef5da3e1ccbb28855a6c8da0a7ea1cc29d103518995d881a9d6a1522eca951af5368123e47d4e3bd272a51e44ca32066b23d5626481c748e8e73abf451887283078dbb56691))
(br 146
(br 95
(k 6 10 0x30a5c4f8e73cd03538ef13f0355a444cdde23b5123b298186111f3325f514a5e61df33253032a2f378aa4738f324ef13be5e40cef888ef20640a2278a632f102e79a9111de1fc6381bc63a9d)
(k 7 11 0x858bb77af4a720677aac40d22b7103538779e73d4bad41ccbb83878ccdde2972908125d7b518192917b5179aa4858b73bc4bc2cea9485dbcc538a93bc0c8197707a8854d8429de6910fe54873c6ddef19e9ac5d840c0d7a26cfd1e647452e3b6181add3a40c77a06b0a74274824f4ef788f34a502975aa1c42d2e2d4a296a9714e599524dc3c4d9525aaede649c94a22a98185a9528128a55a45fb13))
(br 119
(k 7 12 0x9d2d44e92b26681af652274ab769e494929939534ce2e54c48bb4556a699c5c5496ae78dcf43b48daf4771da41a7855c0c57d3a559044e956833c65649e0e49c2cc8224de31b9ecbc939271de062a72745e662eca90f14b93ab512e81aac5d85493b45206b54bade57052363c4529271bb18a5252a924494a0a3c65e52e229d819e62449f2368ba52a90e6a527666bf)
(k 7 10 0x4cebf3d2fc5da6c9e97f2720a938910ae972756e5b44eadc5565282c9d7f030a99e8917689f9229727e9baec15d524ec3de645c4892ea949e071316a10f89a7a9b5484cced9b9cc2dddb1b27a76bc4aea7a44ddaab4882fcb7b28b788a6b0321e819030f30f5b976f32265f89b5d89ad2c99a06bf5bbb53b07))))))))
(br 137
(br 72
(br 129
(br 85
(k 6 9 0x4e9db312227d23a1ee227ca8494827cfb3588c9c889a2344a19696d3e4fa8eaa468bf493a228b84fc443493f174e9273e4448d7177e83da863b19)
(br 78
(k 4 6 0x3984f98c7362a9c508d17e91abf)
(br 64
(k 5 7 0x29c5392a6898b29262f906d54e2e2f65229d8b19)
(k 7 13 0x18aed344929da9f05b2326ba9919344c531a9c28632871a2768ed4f87ca335324e635389ac951943846a9c1bd1aa31da9f1da8e8b346a1e526502564a629a2a91193168e76ad52e2fcc5518ed4bc68a3262c748cbe54e1f30f59853a9f11146598c549d4eed0a94b8ed519664d51953be6363151d0e2599ec93a3225ea76293c76a4a4952e22525315195388ec5d255fd4c3d94721e3a2fcb346b465273))))
(br 123
(br 85
(k 7 10 0x49c8eaa48588b9da8f3192798a247691127af927b1d54911099c44fb6185a5442c88a3aa999a2e2152776a843e899a2f1d859177eba41ed4247850aa4de4c89512e895a92d274328f944bf474ac31d8b88f08f7ea2495285db19)
(br 89
(k 7 10 0x2323e9da68a4c5a8a5c65da8704f19d2642d1d23423632a923a768d146ca4ee4a45a95f31413e971976c6d0e651523e83891a62ba44f4e2474ca62c65324c4328e24ac642f94d41e628cb15da2322366aed42c3e91a235db29689cc3e850ce2548651d58b194c861232a95a9310e23089a9c62b190e74c4a9c64e642b15da8f)
(k 7 13 0x9e2757a1848c9d24ec5c99232d152852e324f49d6a23671284d154a4c3b5155e8398c21cc8b170b674a654a31519232615a845e3a474fa3e51d5aa545a93345c8645ce71954a3c7683a49539c5cd15284b2329945cd1548951f44a8fd42d1d9e88e9c6323b51962a3d6a97132285da1cca122e76b157a23a4b90b172522151573b457e2332b08ed8632256531718a9908d94b4552a3)))
(br 121
(k 7 10 0x53d192332547aa42a71947ad497a16a71523ba4e1a2a91371c51268ad67e0bd92aa44aa32b5478a723268ad502970a99287d232c55a8929a2a94d96624a68aa4b52052e12e81274232c5739377c9cd4f0f)
(br 131
(k 7 11 0x4d6635353956ed24a314d17e8ab76876a744a91250aae66a323a1667316a3f666ab7cc3c234710e642b148acd52727613e4f9a82cce6278cf3b0b52deb339a2b35a9c65da525311337ec6433a6a8c9fb2509b3f427cd64a9885993c54d66738cbb5f31b)
(k 7 12 0x3a62e539a2222c514ee94b8a926cb312140a9c68aac92945629d29793bf40df194ce2e5383f556a745cb54b9253b4971378cccc98a330f22a9aa3a98a322f4a99996a2fc894d51916a5ed7e4a4953126d1976c6dcef9)))))
(br 82
(br 104
(k 6 9 0x2761e21a74cfc4d90f54a752ef30872a5662248d11a9d5388921c8d5191b27443ce32911b0d11a4a4e2b54b825cfaa955c0c4489d4b90d498348ae46a5c44a8d7e21c49aa43990a448e743a8d66f7)
(br 90
(k 7 8 0x216216ab7ec841531d156897b89713a55a2607310fd90a222748d2dafd3084690e73039c9de6184a923b517ba3ce3190c110e4788f25d4e719e8fd206a73b92112960a227d10e40d2e3ccf7479c6570d)
(br 139
(k 7 11 0x4148ca1a305d2fd1290fa9d1123ea3aab9881ccab5193a89262609428d8cc0c988c18c9d239cbf8687d4e8869c495225461f48c9d3292743b9825fc352e25ca926250cac8c87d74b041a4c174873274a325c24aa632bd478a10898c8a6d4c4a9123ec766250db4988a18ccac85a327eba556f7)
(br 153
(k 7 9 0x1830510d182e985bf44e9314665221c609dc93afe1a3f44aaa557030c23e84aaac3892a9321a8ca628f548399324351930a3c4fc8e9ce77398ce9360854a067120654a544a88595d1215d0d38a6546f7)
(k 7 12 0x9cbdd050979597b1120a1774517660c75eee90c174bf421e97798869d28ca22570a98687344632e70c14b92b225470b7b9194348cb044365f118185dbcc12f1d8cc0c8ea5290885c44516171d217217489d12e284715d8a160d1485c844487338a8e32f7a7a64799fa8d8e94c61e4448791b3181890bccfd46d0f0fd4392b0360890a1ef3073434e246c0c42e1a74bf52ea7)))))
(br 62
(br 93
(k 7 12 0x54c0c435424ebdc9ca22869110ed93c34e209d88d3cd1859b43441a49395d369d24a435a2a979898a7c7b1da346be7123a8b89f25dda8d0ee4faa606222d12168ea22a1275ef4520e13e5493a4a6be7b81ccc688839a27b12f0b889610a998c74254978687b4793b117b8952744351a38a5e06b513a3888bc348ba665c48283c95022d62227c2353e4daa4409264750e4f8f340c9bc74f69d68868a75d2fd)
(br 75
(br 90
(k 7 10 0x3f5293e439e1a3ccf740e52711fa7cd44476527cb041c54320b270e220aa495b1606475ef310a9988f340e4a152774ae1a3dc55c0c8909d81cad8b1108ece4949c49387554c46067b9117984753a55d25fad1)
(br 126
(k 6 11 0xc530443525314f93a50231622609a2ab0c53e50246d3f52d82136c58891d0ae8ece43d8ea55d25a2a9)
(br 135
(k 5 8 0x8e9e6174713a60a1c4e930498dadf2a721a949e7252528e9ee7984caa556d1)
(k 7 15 0x2a455c2c3154e5591b2ad2927ea3c35530314f31556f724e3e6161f286a4a68aa5e624e39a9c68a4a868f92a325344e6a9111548a968aae060e2f72f449e162f4c581a9c628c57b9273de16ab02fe6305475290695fc4488a5325252d1818d1798c54f485c95f2a92dd141f2a138850c2d7a1117bc2d56044c0c44bdd5653c458a6d))))
(br 90
(k 7 9 0x222fd11e4144ac454ef30c1153317c9cf1b14e558f316198be4e70f222444934e8fd18a6122223ccf275588f54bdc21d2a1dc3ba55561c4c118a18c7b4e913111076291a3153a234634492743cc54f03)
(br 84
(k 7 13 0x1114953668bcc6885723e22fd05b4cdf224af97ec6c7e8948d139a6c468e6a779816ba2a6ce68dcc4476622ae7b337cc3c33a0e688d1264ee26443d33444d14a888c351d4c9cc9993a4a99d5624afd43c5f8f60cd57334f90d234812744a66250911435324e96c0f7330e30f4a8c1435114c9cd4f0310d4a6663f5a2234ee142474f9444e7333f5561f33d3f51ef7)
(k 7 10 0xfd22303053d16067ba1e43d367eafc3f4ce41c3a5024750b68a22fd3986726a5b24b0f26219e22c520a88939475a2fd81898a233542c88b1488bf5eeab1361f30f1f27e8f33f64e730e21b50f319fb0353842bdc7ec0c6709331a163a5fa3e4fd4d9cd56c1)))))
(br 77
(br 93
(k 6 10 0x12111a5ed144697b338bbe41d327928894362e68bf4494f93b6aa0a38d91d4ebb6623b5430728a0d225d5f4ec841964efd27e54e4f45929453f49ba4f21768a9a744ec844f1454eba5a2f3)
(br 81
(k 6 9 0xdf1722e6888d2054e17b17102a77ccfc45ced0e250af5f2e71111c47697a810d2c1aa84a91a5ebe48dbb66246c8127443902bd13a8dbb542274152a77c8428f33176c6d8b07)
(k 7 12 0xab2fe4a6894e9d1a249502a9125345fa262ed83831a244c6427ea1e9f9ec8789f9ed0b7ea054e3a442d1242d023ccf94aa9d820bd79c9d33062c44d193bf48ca4a8687ca058a0c57c87179a9d25988f368c3d527308b82eaa4bd73d145e89523481539572143df210d314e6a724a1cd4f277e90f21e76af468aa487a9de697)))
(br 90
(br 98
(k 4 6 0x9709d519318dc1cf313a5189d2052ef7)
(br 104
(k 5 8 0x10d4bbcc2229d9896686bdc4b50593929276330308d8693afd)
(k 7 11 0xfd0993581863af74783ddda6159c648185593847be5034691d11f34cf5fa25c475ee8f05590a22b38c8ed1db2720651892c0d3a6320e7b89d81a3662891030f740e6aa325e6214e2628d1a5464bdbc678c9273f61a710f7908f798aa225288bdcaf91f4bc0c90a2292bce4e1f31b166bb252888bb25e3a7cbdc96a3a4ec0c939ee445215dbce3295)))
(br 81
(br 98
(k 4 5 0x4cc9d1f31b14221662ed1322f5daf7)
(k 7 12 0xe928481c9421542ed344264d18e8c17687ba4d7a711da57c89928c114e76cc413131c6ddaa18383b51331434319da7ca860621a9914286bb5ee12959bdd0368a34142bd8d8812743b4d14693b310496de4f5ea844c9a299850bb636b38380cabd5091d39d66990712857a59bb4d17b91d0714c892d4d42bd2528d14e9d81c6446a4a08192a1b0353919768892cda2fd))
(k 7 12 0x46cf740c7b898a32a728606bd098c15351053094e475a31923482bf606bf1424d4fd076d14fd79c9c434da7ec0d4ec11a2768496068918a2a8f790a857a97090c64fd769a21b4a28d12ac9c474ed4a8aa1a255474db191458caa23de421cc94a1a5568a35323b4d113276c6c2364a4348ec6532435db034f89920eed34492879c8532165da3dd0368a3482a3a4764a768448473bd1c8168bf53abb)))))))
(br 82
(br 152
(br 129
(br 134
(k 7 13 0x7d2d4d11a28b087d04de468b53452f7b1295a8713061e1766f28c8322c979588d1f4a75f83ba2c8d68d0c4187b9468d1ee8b2f88d28e7ba2ce61c49fa8f391422c8e2c143c64124de45860a1e6646443c1d6aef12b459074ad6a25c4bafda20ea3e8e23cc154f27)
(k 7 12 0xfabf11238c6447632224bf49c45a66ef017eaf1d10ebd38c64a88924294d54b44af290871225a9a2970d12fe8248bddde11a953462a48d2d116bd8c854d4b9ac1c2fc92ef8ec6c4590f5396a469510a3398c9de43d39444a923a2d622ef3e8ef0e6464466a259418ee2a51d3eafda29d0898e8fa4164e1f4488fad1549171129d073488912d5131d8c91d073249f44b922d10973e91144ad5deab))
(br 123
(br 104
(k 6 9 0x7d4bd1f051530d069a0c440b2931de46a0d3a5489323687a76733cd2e10aa921a8d51afc8a9118d9154786320b5339846a2c1a47d4591e46aa61ab3)
(br 90
(k 5 7 0x45d1d113111562acfb0714354c9ec6c8ea3ce3190eaa6982444c13e88723ca1aa69da5ce30d)
(br 62
(k 6 9 0x87c1c9995350d338bc142edd22fc74d0ddf110ef4e92e1de495d8a1aec971cca1a1f1727733608599170f15645ccd530d)
(k 7 11 0x10f4992e47c348d91e11ae939851906e94e8c12861abf13ba9a66ab08d8c8ef888ab4ac4695277c6e3a2ec1c6327792946b044ad4687aa61a23a4191951cac7795628cef86cec5ed528c9df5308f146571ce7a46851a0e1b438b88ca8c48aac4351a1ce3277b044788f2228eaad2a234388ee9323e1aa9999bc2094223a86a54a124a4223488bbc4453d2ea3a1cd1b190518c927959e650c35668b))))
(br 121
(k 6 10 0x3442f64e4b9273983eccd3a6926e1f53a73c444ec1c458e7539a229cd14ec3c3461e11aa91528aa2c5faee670d)
(k 7 12 0x4cd3e599262422463b1b39921236b52368bccd762d4bb0e64592354e2e25c736892f1065d8e7535ac9c1d2474fa9d5d94d41d1d39cce0a117230e64581f46fa093d45c6d76494841c4ea4e84b9c67ab50b5304e649c28aa44155293b0516585074f52141441537370f2252c13eafc1e62e6f5dcce1aef))))
(br 147
(br 134
(br 104
(k 5 7 0x11622c38a5e0a23eb54384190e9d272975fc0c419521cc834b841529a9a2d664ad6af7)
(k 7 12 0x3dc779197baec7bad4272f73bd1626481820e2f2b7bce499ba576a11de2fdee2fe067e8a922e665a88297f039585592e5fc0d4e28aef2665fbddd31102545939bdc14cdaef4c8f71debb1de8b9992b23ca75ac845393d27ae97ea0e25f194853d143aba6729099ca445cf62ee97787308cafcda9320c8ca4236a6441ad4338e939ccdee29c99cac5fce47ba0b194a606c1))
(br 116
(k 7 11 0x176a1304d10449cd4e304fa073538973eb067afd0fa28a36b0516688d1306661825f9cc971415993d60a2c45c23741218af29609f5faef0fa4f5198b890a2d173462a25f455554117e8ecdcaea8622e6719888bb13db98c19ba3c4ca5e16f71214457641453c6582222bd4791110b88aed3af3)
(br 140
(br 123
(k 7 10 0x254799c490a665a916590e60e67117d26255161a2459cc68a75074312e4588b49956a108338868a4c8b8d88b15345922d139956b328a7e96a4185a93d68c6d661fa2d60b1ba985ed15212229106320ce2b51419ebf6860e2fd2e69b9225ec466627a7ea44bd05b38ad5e68f)
(k 7 9 0x484bf4f48d967071763992127a717e850917230e73382bbc68817a6982a2d1e4150720a4ad0c4157a8f39bcc508a11e694acc39a64c14a8972844e956399651f5f91f09d459a48d93a9f0e23993a55c760b03))
(k 7 10 0xb51de9110777c84838559418dc1c90a0aef9ea542ae0e08f4b91648c45dea11e6455ee46cab81882c0e3e1063ea7448505aa8ab2fd1d414fa599ce0e48425d7f030972757e36a42485415ac4423d6a0ea9755c15ded1))))
(br 142
(br 129
(k 7 10 0x9130507156a113a25d562744bafc4baadde46c1f552ab8388b25c870bf3ea763ed1095aba8628c8b2f91f438b316695117a1ca4e63451f4e87711741da250a0ca886b1bd2250a255719085a3210e539be67296083ead4a710f338888728c998ee8390795bdc378c13eafe822a50510741a8c46afc9c8bf8ca1da30d)
(br 123
(br 134
(k 7 13 0x282a927aef061a29190a3b1d05532b2824441c52651d055244521176558ab498e74177cec5994601b676bb418e6599f441ce64dd674ad466fa08b09cc4e58283276a38b88314195d8c41ced6b0b13a4448cb04e61dc3990f19308bf0df1942e72146498e6c10c13e88f24ce3414455333)
(k 7 13 0x484b514341122266b390a82ef156304418e645cb551c2c3048b9c8c21166f14f499c5522f4a909a30b048b39ccd1e1c44e5165a922548c28f2ac0bf0b1230f4c91673599332ad43190a7c2eb21ccab216bb304fa2667d5f82748f282732ad320e6ab282c1378bb304fb0b9e8214bb25e830b9583993225c73272a38bc2c1bc8b9c88b244c139cce32e9))
(k 7 12 0x4ba844b93d8b94ec10e68ab445f88912ea712e55983171827d74bf443dfb0720a868e92144a9a2a921a8b1219e848aada2749fa3460e17f114861a738d84a8732add30b2824853d5ac34749fa2fcb516b2186c6d2e11ba089541e433d1fa3f6671904912f1b0ef334861612e9bc6dfae910ba091117e74a7b418da425845f86d74d052199c3576ef)))
(br 134
(br 123
(k 7 12 0x1291422ece34104c96a8385841c2ddf210bb2a451b04ab378be1c41bd462825f5d92f0b41cac0e2a3a0854cb623071114984babe9312e736082ca0cf31fa909cd76445210b3413bcfd20c5055333085ccd212c9cd56771170909252645d2f41779295041827328e831746afc4b97e28d52d1)
(br 119
(k 7 10 0xa918288a422fc43ad44d90ec1a08c1749cc43a2e7396f2429e9d2671dc186831799a2c909212fe822332f4856a0b29ce5e16a719ed04b2a7b218da5c4f5829488da7f2f8892f23699cf44993341afc5fa222fd3d6093d389ce82504858ef33749370e7411063bcce42bb)
(k 6 11 0x20e3047151885b04236731cebb25e82719e8e79087328cbb74bf468a6629c97182908a968a2c689ce1e145248da26e429922290ad45fccd76f3)))
(k 7 11 0x1dd56599cc46e3290a5c8c9363a53a464e939aec1d2735d90b8887722ce92322349b74a761ef322228cab1cc5d93d39c6e3307044c867a3bd0713b11039bbe22bf6880ef3d55c2c3997613abb0bd5765e7377841aee17110d13991a2ecab85c55d2f711f9091f2ac599cc45d461ce7a718c89bc6c8dc5c87822aae2ef72367b917518f743c8dcdce626e7d5dc2dd2fd)))))
(br 77
(br 142
(br 119
(br 93
(k 7 10 0x42c95850afd211ceb9c3474bf636931278690d0e6bf83868c16564c5211270d24274bf6364349d27e7385d8c344fa748e909738a561a1394c6aea112ad1829fb531d207d5bba6161c4f148449ba43e942bf86834cc52129a74bc43a52ad107f49a860b33)
(k 7 10 0x99aa4748e94883f4fa86afd6e2fd531b13b14286c8c3457e74c6d565e9051074363646e4699afd527f09d2430d91a36434fd9984ec150d21b1b5ba2c2430d938e9858bf3a6362dd063a4fd434689fa86c9c3a5fa282749f47186c6e4697))
(br 131
(k 6 11 0x18afd1cd0f0769ce7ea4cfe484fd58c60a623f922908c57ed4ce71b21a1fd213f6363b53718250a631b1db0db193114298c6d0d91aec3f58a3b53a8682eddaa1434768917eb1636a3)
(k 7 12 0x1464f4ed4a8952757f0d0a2925a5a8e2e878a38dbe42ec91928bf21ea38cbf41a325518850972ecc29d23f232828f87325e870f7487d3444e87f14e972ed2a2349d51c3429e6612eab11aa72ecb7ac8bb25c4b8955dadc51a9e8612eab12743ce6a72ecfae97884a93b0d4644cc4cd3a51a9de245d420a31cd2aa710b1760ba43f55223ea94ab460b0b)))
(br 147
(br 121
(br 93
(k 6 9 0x1070923fa1688a5483a173d068a749588a164de0f210fa0f2348fb414e8aca74929f616e9232749190e92ba2c2f6624f5d27d99919769190af573a5a305)
(k 7 12 0x204ae34a2c4592e0d28b4eba43a4c54e84ac64e9608486222f60b370752068246c3d161d2bd4ba9c3e9214148790f4eba4e64840af1f9e94347e420f1a0a531f74c3c9084ed05d311415161f51910f4ac9488a0ad12820fb0b9288d68ba52eb707f83a1e21e571cc97b38538fb31032a2d7b193460aa9))
(br 131
(k 7 12 0x5fa0a2fddaa15e83147d3c8988f6ed5f90d2847d82ccca99de4fc8d5610d78a221f60b3318a869320f2f13f498c14fb23549fc3b6762a61613cef999210999fac15fbb43e94e1f55305a99cc828a0bf5da20a88a173720a85c366610d4fbb646bb)
(br 119
(k 7 10 0x1174942fd761f556d117f193a43b6469989508b1fe4699afd5225c76c6c4bc8d561d24693e2fd2173cec2fd3e2bccd770d15649820caebb1fea6484fd0fd54a2c45850aacbd769fe460e6bd09f1ec6e2baa4263532baee6705)
(k 7 11 0x86aa4549254650d485764945493b194357efd1a23151f1764ec36421fd1f1a2998a74cd2a25e430d7884badc21a7d39a9c2e6735385050f4e9cca9a46975b8309a29d1f576fd7485db4468c346894e4ce2e2f44f666bb3eba60b0b))))
(br 131
(br 93
(k 7 9 0x4ad1b58cf313713e46c362e7cccc44505b183fbc64621b5779860d04f344491bc427e1a78c16667d2462471b3f886cac18d83afc6c45e3678a1b235187f1e47346c3c94228d1b0d0a3468550e2794abc40e6592847d2b87d34a7666ed)
(br 81
(k 6 10 0x92a56366291a3157af91ce234bd1f282a54c53783151af953bc45e87999844942bf4e92b455338683493c0c695316972b17a628f33348de21e42054238af446b0636ed)
(k 7 9 0x9d1e2bd02cbb57e1f4c53caac7c845247555f83ed4cf90fb558287c9f4f2a90a97384a8fa917c93312a91768789f4e717af93b4ff1b092aa47ca9ce64ac9f0fa791523cbe6660829fcfaf19184f2a5371820fabf415530d0de544fa53bc5e70f)))
(br 121
(k 7 10 0x3e8e95e93b110b768c343a62226ebd2de0a12a4eadca9868bf20aa93fccc9b9ce4ce2226f330ae73d5e1a09d74c4499c163ebb0975f83da74304ee970f17498251474bc57a8b538235a2f12745fa427487d4e9cc9fa5c9b90a15c9d4b93d3a6ba8a87492b590d24ad0de28b5b96709715cfa15da218d4ebf14e29e1a68c15530f)
(k 7 10 0x3b646bb1762be95518952fc3aa8d531b12350cf24a895549465ec3c14339cfe2e45e362f61ef91454864622f535d8a92dc26f23549fc8f8278de2bd4e2ebb9985497e2fc5fa4c55e82279e577331e222d5323137918bb282a973891cf45fcce2e12eb7242bb76c6e1aef)))))
(br 142
(br 67
(br 129
(br 134
(k 7 11 0x5fa7ca716660a8c76a52518a20dad1ac8bb3ea648c92522d6622d4e4a4bb25d6e9509728cc176a847783c56176a54d1ac8959a2973ead45f9de28632266a15b818d3f4ce22509e2b72c8b51e2b71a278afe3e9d)
(br 140
(k 6 10 0x68a7eb316a13525468b32d4bf30424982488495ad85254a91f11651d465a922b332ca45a859688b741468afe3e22ca72dc34afd429d)
(br 104
(k 6 10 0x494538995b851a349159882c9d6b290a32d4b3928b524eb3958b30b748a9c59a8c2c2973ead63ef10ef3e8fd1f63e4c51f5d895a0e98a3e8d49cfd3bd7e9d)
(k 7 13 0x2d4b72744ec1c518ca778ef41c27361318fe48afd3aa11e2274b513aa12aea587f4e8bf789f66a17ef120e509073ea756e2845ba74b577cc424460942612628912260a62304b750bb6360b71078dbf682889f4a0c7c296b72fcc62fe7ea117e5dcc53a5cc97a3f771661f4b312f1f468915bd7c4497e122bf8fbf45b966ef948bb2ccb52fc5d96647c675b91f5fa542fc9d5d96625c89275295a9f5e325))))
(br 123
(k 7 13 0x434e946420e77c6d26a110d21b2b0f12849986c6d26236ef20b2b13b07b18989f4434faa10f15061a83a66a61d219c50a4e321e29386a7666b70973c66262898a4e0e127338c819526991194992e6f86ad47693221a749b58231418b3999c6488ba57a434c55aa8c414ca464a3479e222c5ad861a3b462ad498a1a83d7c3b5225ad2c284c7378d8e9122244a19ba52184a32d51f1943666b3)
(br 131
(k 7 11 0xb305fd4d26286469d4345a94e599cc4ea1a31462a7696a313e519250cb3b5987d4c53a49e1abb16e538c517ea12dcb59181db2b3bd427f498b718aa9a9ce62629d21a98a7d7616a3b4ce13d9dbb49d9f29539a44769324aaed662ec98943353f452c42a7263769217eb15471b)
(k 6 8 0x11b11f5ac9c78a36f90bf92a32fd2469389d998488b590b14e98d8a11668b344b516a2dcb54ecce0a46d3326625c9d8dadc99acc47d6193a664f44a8e249ccb618dad61aef))))
(br 129
(br 95
(k 7 9 0x4ec7c55a847895646cf19f8a0bbe533107ea2c39a9d3a2844a4de9555c64789563c63e46cf114e4fa741bc4f9f6a2ab9f8897e86f1deb18efbbd4c5b85b9f46bbb9deab94c942e832ca483a751a2871b0ca5194f290ef948a72de3ef1379311de839f4838da6b1126913f41c98c5ea28a87d949bd56d1)
(br 123
(k 5 9 0x14916e55cc406350a62b70a137a8e36143274c55707166252b3398b74e89528450c9d5719)
(k 7 13 0x83b14949e255cc5250b777a0e2ad122264a5d1662631b3c56e0fa7f1ad56d10735a8399bd4e27d663bd071e3674bc4a4ca494d17893b6320e97907346cf275b93f3452b464ef41c4b8b4aa32533d3c5ba334b0a92de4a8389777d9c83850d86323464a4965e494d1b3c9d569511f4662e4ba0e1132514e2ae2f1915707156d12f9074949d3c4509a2aba7889344538df1923655c1ce6a3)))
(br 123
(br 116
(k 6 10 0xe649adcab28c0ef0b4cacc13c8cc9c2c3194c9ccf15b8931843151e995990b3f41cd6f4b3c557331262fd46276998e76111e52d3a39d4d6e46d3353c24c8327cec319cd5717)
(k 7 12 0x988b34c439d26371129e0e644a3c5496e559f43eace7a1528f25c39acd8b0b073598629bd4604c6a67d39adc18e96585429328d3a2cc59a929524ea79daa10b53b67731558c514263142988e6ab0a137a8c0fb413b5420c67d98a4c22a42d3d273f8f91313eadce6b38dc1c16651aa437a2e73858b313c4ca6262956599cc5851e24c7f1dc6fa7895314e6a91565998a88c9e6719))
(br 131
(k 7 12 0x2ac628e64e9192a4fd55d2c1667328e6f0f16616e5f9fd3a17e7f558b31565fbbce727091aac55acc90a4cce076a556e5598c13d279f4d15fa4c3b67a90accfe0ef524d15f8ef9e9f42dcab77cc45b94ec52424aacce61da68acc2166a85952a1038bb66a54cc45387376b15471b)
(k 7 11 0x3444a94659c9446e4a4fd3343e32f908dafe4a26691afe32fd24e346361f51924e27636d15f845c978daadd2ef0893464a2cc8792eb724a8baac87a4e4b9460da6f39a9c55b45d225c5189528e3ed10774c87f688952354e25c1f67aa7558a727aa1ccc50c9ed661ed15bba5e23a4b30b71e2b54185aa54e939a5c928d1526422a49f22eab2ccb7055a54e6979e91725cb374c6ddf0b)))))
(br 131
(br 120
(k 6 9 0x1315393d59a242ccce2cce60bb3d5a93176a542aca72ce7a48e623b52f1de4fafe4a7d0bd4f8b513e7d5986716c3b6a697a167353b144e9da24e3e275233b6623e87d1e74d10e7bcb566d1)
(k 7 12 0x48429ddb1916618c9ea427bacc813f83b6a625616a70f785acce7371425a87353839b147ba84950953de227d5b8819df115fa748c845566f7858a109350adc9f0e6a70c6398a14993e53cc4a9a471976c6c2fe069085fa42d17e9211a2fd85859a24952840955945db0a6b2f819317b9f6221f47ba844a9431909199d2a7bcc5daab))
(br 129
(k 7 12 0x1da116bf346522ca314ca2d5132f13155bdc27cfabf88bbc9497f1f03c49d216ab889db674a8789da6515678a24d19785ad3a7882565e4f9f557115fc942ce5229ca12cde625b610ea3493f1748c4ebcd2a1c4688e288892aaaae9ce2f432662ad07312851f5f84cd0c96d8425e8a2fc970b722a0c50aaec31717e5587b5ea5b1116696bcdef19)
(br 133
(k 6 10 0x1fd15484788973f67a1a2f390c7c20cb3279211215a873539a29579c943f4369fb353cce612f233cc4c9a2830ca1f4b98829929e7a1fca7689cd6e234266373d07f6887353bf566e9)
(br 123
(k 7 11 0x505a262c5ce91da73879adc4bd3268acdd31507d2d6c62256625c5999459a24bfa185fadcb374c442cc4e97b43948b72adda2cc2a4b345845d0cb35aca423d56ed1264191e11ea9a1c5dfa2845eacc2f56617ab34c85fa74aaaf4fd4587320d458bd0c45a2e3157a314b37ecce224b423d6a09a62a3d5259bf49493a2744e9953214254d1eb776c55e719)
(k 7 12 0x224d19097e9ec7c4a97f253a490a4a2cd21152bf8c8c52833d14155b4468afce90a0aae7a156d15fa4274c5d1115648d6623e47ad4b34397e74c65defd16a59952538a7278f211e4bad4b311aa743878cf4449a32105ea26422dcb34ac9429cb3908a72cd2b1918a468d114e8d5b8f159ba61e0e67521c4e96a691ec4a88aa564a2ba96a56334b05ba74bd92c845b87b59ba622f3)))))))))))))
(br 84
(br 117
(br 130
(br 128
(br 141
(k 7 11 0x1364f95cf70452a65b5ea5c91adc3dcd254d232b88d2467d0aea4af69e8b14a2957a2945ba3452af4de18c2b8ee2952ebd06f31adcfb4112b27c9610237a9347a984695526a7292296820e69721a3ea7a8fbb87121b450e2a527215e7a959f4deb503b9434bc8c9312e3ba94b229c9cbdcdec3)
(br 134
(k 6 10 0x21e09f40a9e8e94c4ca39ee0932054e61d342969aa1d061f2b16a61c8c2a6575388f1656a16c4b9c58727)
(k 7 11 0x22b2b0975a94f13103230fa11653af4ad2267d40c9c8795316a097569c4e74330e4e2bc25d0239d2747ad414d40c3c4f4ad40d1e62958750fa56a048d93a9e27452ba5388f5a8919951a0b530d122d4e2a50890e630cae7187cc57a49d2b0b52f55da39ce93c4c2ba9e95e4f2310a26d2b388add752b88c3cfb29)))
(br 116
(br 155
(br 97
(k 6 7 0x22f5906f4bc8c8ba46710fa45d7a4d51a0828d6acc43e90a22c3ea5cea1bd1a2a29e9dc7152d040ae8b5e845c8c45c6cde23a7f2bc890ca579dd1ac1)
(br 87
(k 5 9 0x37ccc2346fa998c4493a528770ca544ba9a9ec631bd1a54c329314d4fa7b18d0313)
(br 62
(k 6 10 0xbd3e4bf25e44d177c9843791a2f69e274615c4f95fcc44bea2276e27ca8425cea5e91a9a93d1d4de4ccf35b89723d4b4111622cae091afe729edc45fcc49994679d06de81)
(k 7 11 0x5f97422ca75f8fd0df1d609d4459333cd3ab713a810a72fd3a04537a9d1227a5d1952e27a79236bf1bc6545af44ce62504c18e8999e6b7266bf20a343067a3043ad461a304b78e9514c45395599afc1be6651b051a15153a343c93d40a5c50a62a8a2d7a5511e2fc8d153a0a5ca654447b05413788130516a5))))
(br 78
(k 7 11 0x9ea9c3ba4ebb08198852ccd091f62245c3ecae82b72a210682104af98a341853d20839cc4398fe3bd04b2444ca45c38c24919e67d5b895bcc9788198c4d5e9709ec5ca72f87d5d88d2055e29d174243f8c63d9f56ea10f397884bce5627a7d1315265f099181f4c6474e7530fb23938b751c458fe39c9e66bf)
(br 134
(k 6 9 0x11b27b1748c16f41879398bcac50543544ee958b77788ea4d231163051e4d96c8ca3a578a5609be2f331333aa7a10252cf582888a745c5fb0c3d91a49ccea327)
(br 106
(k 7 11 0xc0a62711332a7173788f214378ca5d9d6821179eadd431d0772834f05f4592f2b4c4c21c6a2053c448b454742e88a5552f314482da04474ca2aa8446d0f45cde719eaf4a894d9ca324ac466da41a08226da5b0c220d36628d)
(br 141
(k 6 9 0x8f28efd2220713ecf682a50fd3a829493389d67a50d4988b0c284a2c45120ef410c6a19eaf49a8895e9414d51a4ae3a22e8b23a2b9bc3b8dec30c34750a3aa9e7ac1)
(k 7 9 0x29c1bd1a52c5c24d1a535512e94b2709cd1e269184acfb39133b6a9b310ae9995f3d8b88b17aa7263331f64e8103792f478992f8794117b11186970a51165d99afe4e27aa8a225d13d38912444faa54789395327e46fd13332a7abd24e918a749c9789a56267239e9f50345))))))
(br 134
(br 136
(k 7 12 0x53a534745d1b22f232829c8a0c6e8e4e62f2b16a29d0348c56a56c350caf2703b95b0316598adb2b3d8bf544d24c4a76a8bf4f9512754d0b226c8fb996cb69674dc8ca0a8e1d4a5a6aa26f8b88b09323e2e470ee1a4d530ee66f07722d3abf7b89b2564f861a4c9f388794e91c56967328794dc8c4ac6545865479365b1864eafe4f33)
(br 96
(k 7 10 0x1bc429a413e6129d5a8106f5091730d5a8d12b0de30ccdee204999bd238b8719388d11a8127aa8a966f19069499023cc409e7514688b26e8d2fd4a262618d28ea148da568ba948d37ce45f91a3788d294a8a1e6f9b8ca29443c858e902348ba5450f529bce329)
(k 7 11 0x2872715b330956a95b3709bc5d3356a047ba6e4de462d64e4cc3786f296a7398b9c46aa723552a16a49a47530936196b5f1876b3880f66134893288a745d035122eb756cc44e9271e737538695a891c9cf74de664ad234f5372a3332a7398ba84468a89c54a4dca106f499c4ea0ab9be6717237376a92b4cd170f326d025bcdd5b41)))
(br 140
(br 78
(k 7 12 0x11122295079288c2ad0ba3494a849c4978692962212709071499a4a5a096408193a9c59a88fd14a712b6823dd2724f45296234305bbf4528a55b9c68225469296228f0b7126888bac34b84f96f0929c8e8d24fa2cc35f88b448175116196e972fd2a1e42897f5112e174f2b756cc4458812bcb7388932128b9ed5a22eaf14e8baddaa4ad2708b45cd3334c44ce4e8bd1622a1)
(br 86
(k 7 10 0x50c7c8a7a8cc42f93657a8412f318b9111a48d939512dc39d4f431ce8ba8452e2e6b40d142b343136a11686134840a86131b061113110694252e71aa94518669a18932d517508972dc95b9c29cb8ccce32711a44c5e62d50d2469022a345151309a6862a27b13539a3429c9ba8a048bade622dc4da054337)
(br 70
(k 7 10 0x1fb3111ec10b77e98265182a12a26091717481186d59886aadc8111ec13286ac5ca71aab75096c608c1b687ecc43586f47b052a1aa7ed04458a32bcc322e8645c6f47b04ca14e811822ecd26f2dc4e4d537abd4337)
(k 7 10 0x2d50247cc450d8116a48d1737cc4e2d52868d8b69bb0414a719488b182892840e66f60a54509966e17495182a54784de62950abd46464995706fb8a83435b9c4308933aa85ab1d27a2528b5a8a0a3d4a50c6acc4a1953246d598cf4ea11122902b513716ad554e627529512047c5e6693d042b2a0c9e8675183373283ab0444531448d53a852a3c52d0d31949c43a8753791d39d4a2dc7598cdd2afd))))
(br 119
(k 7 10 0x4a42f66661cc423e7a2f66317129ab96e4c65e4c44b96ea19582250238cf42257a4e9333ecc62f0912b4e8c36a89d3554212744bf422e61b5512bd1f44a8fa61a76622b4819869d21261a522f4ad6acac2b5aa94c8e9311)
(br 152
(br 132
(k 6 8 0xa98adb3a5c40a524e9ab0f07d12eada29aaa9c5c4f4fa1cc3e942813557a54cd556b9c05d21536bd4482b902bd3f4fa26a7b2055b37)
(k 7 12 0x3797e770fe378f63bcdc50912285365697e3ec9c3e86aab5261aaad1f53ee726650ca5dae1e1d4f917b291423e95356a049d15e56b568e15c5f9369f3545f942c19389b2fc77266ad102c19ba9c28efd4486f4a9393f4fa267373555a102ad2f52935622b526e26e8a9986f26cada8839d5a8123ca8cdd82102ad35499a762317))
(k 6 9 0x739f43e94e9d1f24250212644a9d833d09b93a40d4612608d52744ed444ea366ad2622ad0409ab3d7c85ecdc8f204a48939ea76123549d09d9787d2569d73d2622a1)))))))
(br 115
(br 128
(br 134
(k 6 8 0x11f1ae349134cc8c294bf8fa5628cbf91d045a9132fe3e44e563dd139393f91c44314b51ee7d22709409322fd1b29)
(br 148
(k 6 10 0x97a26c5038a12b52ecf419440ad62643d137b83296a819e9f42469dd2ca33dd02fd07d224a328b2f186bf8f8a34bca6bde1e4e54d89a345197e3dca38786514e8d2d62647d1348e12bd)
(k 7 10 0x9aa232722229a8d9da871f065a68993e91b130a3a092f9aa7a27b414d6324f4f914e848a30b629a5c935acd62615b2f25e5fc9c9dc7c8888d2b66a0fb354fc4e8a8122212715958792fc97a8aa38f9414464e11a2d5033527a97a9a2d66af90fb11898fd0fa8d116a5266468f)))
(br 132
(br 137
(k 6 8 0x2748127af921aa51f2a689aa04a59e8d54a61ab5262245514c91b2669d8891b205f21ec7913e49ccc4d4ca3cc55aaad04bad4899895a20542bd)
(br 95
(k 6 10 0xa514a296470d1112f447a76a5232505299ea1a815187b14c459ce662148929c27a2d861024d9bc8f17a40a2e471f)
(k 7 13 0xd1328d15ac7c4e89756c645e89ea055a1fa5ecc4618c6ad344509a256cbc11ef9999862b5024994b3d8f8ad14b3d8c838a961a79081568792d47e9299ea248e97aa10b5529aad10c6ad8f8d714138a94479ab1d14a6abf4ad8c8ada77290a59d93d8ec6c143638e86f0e2a5282819d93b94c7c5091d4a4e2264a528294a066f170d1b28811c44d9d6a24ec8cd062a94c8e1aa3)))
(br 124
(br 140
(k 7 11 0x1c4c114560974a193350c939484accd1e9bc745f844cc5ee515379e91f1296191f3312947d8624e671b4dd2a4dc9ba549988b9bbdd8afd112508b6142a314e50afe6e8d1361ec7f136819b88124c9913549b0e36ad)
(k 7 12 0x9eca4498ad126c598c5c3cca34b851c566e30c30e7b0f949312b4519272f0e661afe371f08d28a7d06f1f4e6bd17a8e8a325c8f3e8479271d11f4d4a942b598860a5447902a107998942409827d9e88a899cc5033707d9aa2a2d53398c6d5a039a4c2ea3ce240d443d9264f51ec12844788f8b87d126712849e95a795389323cad5acc58b13))
(br 126
(k 7 11 0xa09e51f0224eaa3034a2cfa3aafc9488b998bf59c7598a54ad8f88bca494a8c30e4ef70c393a46bf86c44528d513a2966f594a9294dc619172318630d171f12938a6e252711025654152cdcae4ee3b1751845ca491c744e90d2671b3ac444788fa0986a55f83a92645b0c618a5a0c6c4a6a71713a4c4c54588b47ccdef19)
(br 123
(k 7 10 0x8d2848ba3c4992989c54989a22522848b5d3e898ad5338e93a4cd1b126d556c445284696b316a8693543ba6e99a0846a623e9fc46926699493945d1b226a1c9e230d14a11e94a351d2b48a2949aab494c7452a521872788a3b0d3891d08d9ac548e861a96830d9b95913341103352c24c9871d0d1504e63ba949a927a0a8622e6624cc39fc453b19)
(k 6 9 0x3543ba765e1ab4389c6423ca6ca4515338ca752a2532b2524e91f1f5f84ca752909d4a9313e87d275a256d1627112621873f8894113f4e63a23652d124607f68cfe57115f851d379cb46270d))))))
(br 95
(br 142
(br 134
(k 7 11 0x9d262275095087d60845a76222227d689a40971eea39fe82a17481fd434d1413e94e45a76221fc444f6970a74592f03689d41f6221f58223da2a513a5084ea85d248d4128e505ef632533760891d8c528e69d0975289791bcda28d)
(br 155
(k 7 11 0x4ec642ea6a52b445394a5bba4899138c848b0c3e9170f74bdc1228d282399d4a0a96322329114a46b0492916510ea4ed05d215989a46750ea2467534945a2fd2320e64d1f465749193a498943135381bd13134656a9293161be48c9253a5194881f54ae9a0847a95a22dd4309)
(br 78
(k 7 10 0x144538a5619c45ba843ce1e0a58da47417eba42c319389430926213e890d27d928657488b1a4755088b29cc38cc4443ca091f4fd278cbf45392f033a87f40c2f8fec3206878772e9cd1a10339a5c8c9dd4ad1)
(k 7 11 0x4f43a92a449832516a47e8246b4449cd625ca78fc6488875a08758cba41a303ab888c7d2e3a5195b919232295a3039384694b1f49c8cbdec249c68a330312f5bbe444e32f7a9a3c425419e94111ac1929472de6206f4689752c0c44d254694b0f6887116e952343b84b96e91398b53451ea58cca4749251473aba5fa0757eba5ee4953142646246a1ba61f1b))))
(br 124
(br 43
(k 7 10 0x1190fb1303ed06a661c6cab880ad5092267d4b96f2f07d948812347d2829d9871b26284935204fb294bc7c44e6297a56425354ecc38d8951ad1f12b312627d94c3c28d433ccc3878389f62a4961215b09262409319a9f62737)
(br 175
(k 6 10 0x979ee9bc64137a2ad5094b9ee205290ca4fc3e93d033753c4c4695707d408e697948fd4266f1f06f3a5195182ddfb19404e6212973dc54cde54ce6a78991923e37c05871b)
(k 7 10 0x11f0a7409fa1f4ad9a847902b528e1cc819ba9e273122ae90b5899298fa37010e99b8b77ec644451928f13a285568f132125054f1f12a46c665228e7325e2368e8cc4c1cd4e1cd2ec38d8a3cc51f30c46a3e1434789c948fc243a5018d880a36bd2b63f410ba16e7346c648375)))
(br 136
(br 78
(k 7 13 0x3e9d43ea04999a2a504da2c4cdee79a067d3a8a11f44cce6e92123e95d022069723d4b411134b9335b8928fa52a5c1f64ab781cbc12e3f916a19290d16e50c94ca4cc524fb2513381a2c5bc26561171920679c94a3a3e7bc368269053c0c34bccb63185f45a7c266f74590d207195392b23e5714a2547d34d252ec3)
(br 166
(k 7 11 0x5d23e09779c7dd22548f15a810e675988691d64a0ae899871f80d14809a2244a51fa694aca44a94256901918ad27e9da4701a0891c053e26222e3f0161c6c5291f46d2b187273489f30e462b4569a47ba6647e8a25cf7349d447a96830d)
(k 7 11 0x17a8915a815396e48c39c7d2f4514130d754b96e267417bc6c495ee7e8a73dd7b291fa43d131e689c7c8fcce8a40533045d1e02c38d8fd0c380af65213647cfc46d87470b79fa4e3ce8f338696c4a5e61df1b7b875206da2046193f1b56829e3e74bcca0845d5586404e930def1b048d5603295e83da828f13e51d871b202254a58cca5fa71)))
(br 148
(br 94
(k 6 10 0x2442c28132c942d4fb3110f0aea5aa814e5b9c56a469cc8796e5798822d87270f639a5c618e684a9e3f01)
(br 82
(k 6 10 0xfa9725e61cde12d1068a74504d1abcf60634447b0468a753d7b88f5044ab0cb77ec6443cb7a684495c5aa3e7a11eb77ec0440919a085bc0e024cd820a285085358ee39a35a30d)
(k 7 11 0x1133d0fa5ac94262f707353a4b034ec64329319ec0450612141aba6f093282bb04fb0d01a49192bdc4ec0c4abf6323f47ecdc2662bcdcfac1057348f32aeafac6b4bde620d2399749b9bc93c0eb2d186898904afa4498839a2745208a748916028d)))
(br 121
(k 7 10 0x1150812dd3a9bc6425e462048f9cc69a685b9cd3a1bd233051907f3eba66f0d1a27488f4dc9d8c8929d309112244895693112e53c7d3b1940cd43a612304d18692f21b3711e9b8d14ecd632a51251d28124a495d29d1d25453392cde12bd)
(k 7 11 0x23274c250123230c551f5d21a30d13b19818e905f2ca7d749370ee9d8c8b3a6f3351e1b417e88d9234123686d36028d09d8c81ac6fa0ba4d1868e913727471a0c65fa29a1dd3ad10634eba46895759c7ecde830d84835a831b16e8f1a2a0c3602a511b1421ddd29d0d63f8ee618e9a0cde120814b88b5b9493bc6e02bd))))))
(br 90
(br 155
(br 124
(k 7 13 0xfaa125ec52629510228e9697a244094e4bab47b840a8e1230c1d46f62a8e2f2512a1744aa44a18e89114681568a352cf77ec644a942244799cc62a052e03f4de89254e66acc4a118a568fa81232915383e8c52e88946cc4a107d62a051f13)
(br 132
(k 7 10 0x30cf34a4a9a528e86b25d873d054d233eadd160e262b0cf3246799ad2e2a32323af347cbc10247cbe9a11f2f12fa89ee6a9488f6ac4c9e8893454a5e93250456a1a5ed464615b51225aa224504e2508891f5a33d8e84c9c43e9128134652a3)
(k 6 10 0x116479ef0d2826a8958ebf44bd16474f38693543492a7a86ca4468ba23e6a4354b1d7b87b94b412b2294a3a0b54988a316e45cc4d2235221c54b290ea9196e52c75fb19)))
(br 140
(br 56
(k 6 11 0x434fd47a941468156cd41748144e8a2831b7e899bde1b1108f52a1a204a57eca497a260a1294b7479164bc0c9194afd9eb5429499478a5949134f5aa1d45b94b3d22252bde1b1d)
(br 45
(k 6 8 0xad14e3e51efd2526a88bd4cc3202355fb2335cf4475160bb1d4792330cf34bcbc849f27e93f6b88d222fd9394546d5327b294b86a9d46aa354f13)
(k 7 11 0x504408d57ebe43561a295fb2927e23dee1d5464a8529aa3d35c747e840ab4226071d3f54625225dab03252fd9e93512ef94a49fc762626af906ba9c748e9fb297b8a723c4a62e14b8e9fb1735d1e1f288a047cb552953c4c4d6363f65225299bf44fcde44cd71d47bdf1e45)))
(br 135
(br 134
(k 6 9 0x294d51aa8b2346aa3a89822ce31d9ec2438a7b01099354814b94e204992545ea68409aa8b2541ed2f133dce329)
(k 7 13 0x2624452f92a7b093e488c043ce2249452e231f44e124c5f24bcf9809cc4460225f01263137c9014f5130d73c9572574514f3f4f4aa4fce6a384c6c8f98a0baf9089888e2bd2c31d12b4d988c51c67a1f44498b099291d12ea5235a23dca31465d23429e2635dee51af4928bd38cf6032908ec95ee2b456cc5f249424d124c4a3a8ab61212e51c75a2d5))
(br 145
(k 7 11 0xa53548d9134c5aafd22651c349292b495aa9488f79894cc5fa1869511737a3ea386c444ad1e3451f0ad4097a6acc447951225ab2597894c7c3556d8f8ad989514a61b1713249494c3502d75188f1dc47b5c94a5e27090d74786baf50d14a6bca67a11ed789830ce2970892b91ad751835cd48f46e5f01)
(br 165
(br 136
(k 6 10 0x2954d28299a62fd097978f3939ef1d2068ba4e51d2789a3e77840ab6034503dd12bd92881bf497af6021f5a329032c75420e648af5122268fa6234bf5a224c3da5c4ba255ad5)
(k 7 11 0x44a8c2ea9c6a925354de3554a9711d6abf45b8a13145b8b8495aa19440a26529724a8e9aa22653178f881252285317b8ad0e66acc4ee930a18b8957ba3c488c540a6250a5e26f90971e45e9faa3949451f32989c04448d14991744d2e0a19ec5d0218a9ec5c8f94d92be42ea4a2963f1d478819ae812269eb15311134bd2225c5ea25032511f35d7b0123ad1948fd17b2522629c978fab45391f4bb45ab09))
(br 123
(k 6 8 0x45c2f4fa3f4715287d7cc04494d16a868cc47e8713ec06371111e46ebe28c8b147174ccd73792b13b88c6d2f0d)
(k 7 9 0x49e3b030750e2a58dc042b461a06718b91b8fc2446e020e24991f17849e423e1223e0242511af88dc0488c0c56a7b094bcbc9fa8e204718b88fa9c43622d7af89fa3e95a06a70ca95a7a40da3173790d0eb112228da3f0123ef90f9103098f87d2062e4f07cd1c88bbe3628b038f8ad4347ea06d18b9cd2ea3)))))))
(br 135
(br 80
(k 7 11 0xa33dc2bde6e91d2808812274d25f25282a2a6e8dba612bd0ad1eebd8d8e93dc69206495ef492bd3b112127989511a5eba53a2224952689bde36424d11a2749d46885bbcdd28d86c74466baa2a9a8e88ed1c629bcb79b93715b311d246d144255a62d3474a6f3d40be4869d28c9175048bcf5f23445396ef916f1911f3a5315ec46be12679ba4b78e9133e422d2a3451735c0c2b6624551d495d28cbcd5ed5)
(br 70
(br 128
(k 5 8 0x1d2a0c3489a5e4c474d0636f9092aab635365e344a7899251867d535ef29)
(k 7 10 0x2524a91b44cc43de820ee95bde530d13a44de60c194bde1ad122624b134e860ca49d4ddee2b43ba552f14e9bc4c9bbdde71922e43451cde3a1a31d2828c8b78ecdc2a277579318a93b50632d529a8e8609f6830d79ba4899138fa2a2ba5d2548b9aa890a8c4d4ead988c122689182951aa1229929e6ead8c88953444d74aec6515475d2f9))
(br 60
(br 134
(k 5 8 0x80c8ca5146798e99192352d04505099e9ee44c99628a544c51926f760ca4a09a2d5)
(br 78
(k 6 10 0x34429717818a714ec3344acd05e71914b8c8e9798a1987197bc44126d798a3218649cac88c7c79c66964a6261e691d054d16f1174862ca67b09)
(br 94
(k 6 8 0x98c441bc9362844d7c49b144495a5798be44491f4f55a214ad10a56d058b092365162250444c454d4f612e9)
(k 7 10 0x30ce90c38082054f317cb148098a52a5218684d7c6195c8b96184b15f2232c35048cb45ab3d2025288d95c46e02998884badc80a65f2057a0c05090575bbe67a7d0698d8b716e61c6df24450925f012327ca1337212536031b4c853987314443ce8a9ec6430e8b012029ec25023e51118668933190978fc25aaad))))
(br 140
(k 7 12 0x1374a4f90c37cb54528c33cd133452932852a54b71294cb14e63a4f31464ac0dab1d075296823de524f4f73a63a3a5ab0d2222dd1b7c89912a7b24daaad18679879b5481c452a4a51d898f3748f34ad372b2294ee88d0c3b8d1184c33d91739d2dee9d)
(br 160
(k 6 9 0x1613447c9aaad0ea7c94a3e5ab3d21a434e21ccfa4057a25699404f96283f8ae399a55aa324a86895ca6020fac368bdc3e52f39832a047d518329cca54992b406465845157a9b345e6e9)
(br 50
(k 7 11 0x5446b2c2a88c594a8c5466a94c4c5e8f3425aa8eba438844e6f152133d5691f129b5927136291d74be48f86b4242f652a323a4a5e64ea5497a86f7928aac6c8eb54495e684a75d311061c6e222ab1b7c82e95d4c9867d1253e94d4f612bd94c04436522b474a7622434e98e91d1ee74c35aad1)
(br 170
(k 7 10 0x1118483ec4602224899f5f24f4889f444af652295298695c4c8ad888c51f484a22ad7c8bd1f2ad289cc749a225434bdc4c5e6e988a742b6628488fa4aad8895d45d0d49511425d20c238a7488ab5a2d5)
(k 7 9 0x4748ebccf92624a49d3564a3cdd3111112950d0fb292b8c34943eca5030109d8890d6ab44274ad13a95928b0b153d7c9254f4399ab1d435d2354ad2750d688f912b1121ae9084cf51d74a944a93d6293d86ca48f9d286847e3a954e91156b46fa51))))))))
(br 140
(br 70
(br 155
(k 7 12 0x147590c3a0861d05e6e9226869138e90d79bdc345aa4cc32a445652a565d2c1246acb463a0af23c6f52d829528cf79491748c8ba46e91e6f7a0bf431a26398a15182e903330953a4a1378a140c4d5e45453a048acd55a52d2f266e93cd6ef9)
(k 7 11 0x8ea2e918a5c7d177ca8c2ddf2e91177cc4c1be3a2dd351bdf24d5024d636304295828f94bdc35c7c91e94c5e26474f9749351ad1b4a445e9e4ad139fa664c4a50d639c76964ba3def8f2027c88f2dca77ea5e247413cc56d33a0847acb41919238ebf48b8b7999e6f97489fb5d2729c112509bc817c9337ec5e265b25e4744092f1723afd89848e82184d18ebf5d23a474cc43bd04d1285ee9d))
(br 75
(br 78
(k 7 13 0xad6a8d52049a4794b0921281823f1739cecb77e89ac0d093f434606d59e8529ab09979e43f63a23ec32dc5bc0daa0ba7b1d4459866988a5416e7324e3a919e688ba49aa528e90388c4c0a644c82999a8b7949415294149c498af1a4f62dce74b88a3a11b49ce62ba2ca5c5d86f7)
(br 86
(k 6 7 0x26f2f1228aa03350998da1b111175b89ac4d32226998dbe4133157c84c8f74b4f60628c126718acbe12d5)
(br 134
(k 6 12 0x9bb0c9d8b635462a8e6f59282296521232dc93344ea529c63a29cd123ec345dab3d13948daa4244dd17619d491a96822944e557a09a2758ea22e90a544452d051d3891d3ce6ef7)
(k 7 12 0x103424c54a430d291ee74d04e21c5012ea941c4ea1c489987372ebe42e91716e8fc0df2d518a52826c24d144c2ddf21bc5d2de0729328f747c84a8a426a6e92dc81b14e6206a511340d32c5478979d2224758fc24518714ac0dab1d06a9d54e1ee74a7a94a949eb54e246c52ca49eaf298a3ed54a86520448e7ad55789ba556e1239bc744c4de3a92616d3740be58afd))))
(k 6 9 0x46c34899bdceb0d0f27b8af3a9172dcf734a749b93713729a055af911e0e286a6e953489516e88bdd3a1bd232dc4a9270d0b7498fe9d3ac743d89d4084ac0d6e2227b204932dd5ad5)))
(br 145
(br 80
(k 7 10 0x1a216e46c74d574c344d95a4942dd2a9d0d1958a392b5451c36061a45bc35e7110b72b434c362214674c6d7b011133a50256874add3a13762a8ce98e856a4a74cdc25d3797a0425c97a3a7f74a757b09)
(br 70
(k 7 10 0x3444a9122b662505311ab136888f274a09a223d8337091928d1a0a631b74bf445e5656a524a51368827e7777933345fb4174c3425d5a3a51346c89ca48a29e5689ca83554c6372f253131418d94186ba4b701)
(br 128
(k 6 8 0x84a04a39de1bcbd9e9112f5d24265f1b24a2f4651e6961be7a89ca48494a1d2c388913949094f452ba6830d)
(br 132
(k 7 11 0x62c7c47d8a17a799886a9e5a22a2689964b2f1255e83f8f2d5569311c44c90d3ad058aa317a94a2229511aa8753cc4ca890d8b892a9268d9d4f4ae5e2f4c58f8529aa5ed466e2945ecbd1d21a2a33732b0c32a1a294754ed04b2e9)
(k 6 9 0x504f304f98681b8a622f486a7aa5a0bf42b5aa3563a14703868749d457b55fad10d195929988d54552992874d0474c9d1f7988fb443563f317e92545cc328c7ea4f133a61b11)))))
(k 7 10 0x1151d237c74798f36a8468ea4f4de3cd6ee91d2d18ec345b8de4cd02798519d42f5462f5d26f2de3b091aa4793d24af73a4de5b8519bcb715a9ea061223cb713d6aabc3791e62a8d338b91729c1ed4e4792c4698a09b98b557a6f0ad98a0626f9))))))))
(br 107
(br 120
(br 123
(br 142
(k 7 12 0x12528c1356d98a4a7483fc9d0f4fe1ac31665188b2cc9328e1b2b0469567d22c94a6486a22b55190f2a6992ad6626e88ba49eaa6a3c35871b23224a939f87f0ca55a4c37a3e1a2327726e7f23e23330a3398ee458518ff472329ea4b5f2388f22cc311647ad69628c93a7eb54b898a7b4f4cc31cacdf03)
(br 136
(k 6 11 0x5a98699a4ac53a42a9372646f30d232d0655a9332a8a340c6196b1b09b23d8ab6cccd30d2924ce0e26ec37496d0a34cd6132a0e454dc4c956b392851a06999d61a7d)
(k 7 11 0x4cc3bc3c61c5498a4a20453cde8d8085d13261a74246025750332a363224a30e328d8a828cb35a9aa5d13261a744ee028ca344d64a7d87ca42ce9681a6608d1746f1f64b2b8a84ce7b2b05d2351661cc61e4b4629744c96d92a3632f9)))
(br 129
(br 81
(k 7 11 0x87d352d0849f5321f5033d044a7a5d236324a42ecc446c661e2352d21298cf63ef910a3e90d464ba29689112194eb194944c85b3acf66a0fe471129ea334b08fab96c398755a98697a3c74494fa5665a4663a28f2b4ce1b110d52227d4f90927ad512a448c65dc74ea4945acf50d21a9e9f5022329ea1a4353d3e9ac434e27f4c96d4945a8c1494fa5b1134d0be2d4214d3253facd1b23)
(k 7 10 0x2d6a997492887c05327d119a3859a64fa0eb4744c749294b8c87d25e3e87be43a89f409aa1225d0454b9f5332325a8c88fd153343e5211a0fa8d3551e30d3e5b918d50879f5326aca48f94187be67a791664c899495aa2342646f6acf65225a2dc489be7b1f0de5bc95f2122379672d075a08d30d8884ccee18d231be570d1664ec944c8de0c6855bcf63a95))
(br 135
(br 116
(k 6 9 0x772642129d3987323284a2d6e0ef2513b0991b551102ea4cb3a1a462341bd66ab11a4ed16b70b74588910b3d59a4c9a27b23282bd8d5236bb4331933167111362656655c8c1dc7346ade7f1d)
(br 81
(br 89
(k 4 6 0x1ac86a320ff3b18e6a16a929fe468d)
(br 149
(k 5 9 0x34b141f289254bb3d4342065230c315876d889350811752918e6b3d7c9f4436467c925466528d)
(k 7 10 0x1431639aa862d6473d111928c34963a474469025b0ff3723a712d64c95626d86435024f999355349acf49b24a9884d9767a4963a2661a1d481264fa4f91d9c24a86a04fa1019a9f51a4a51d07d94a04468823ecd43ec456a126f94458a43421a652ba6c890758e91b190fa498891f5020ea409947d9acf5868b)))
(br 74
(k 6 10 0x1112b22de7b1d11d2e91d37a227311d929114a51d999321cd4e27a6947488a3a5545a4c27b317c91b4f49ec965208d9bdaa1cc6f4c933494bb3d8e91d88acc388d511b25598889d48d3e9115a93323)
(br 151
(k 7 11 0x4cabc4e9223e95e730532125b91871618388ef4339a5c2127139a4c2335d5ac63a18869c666032c24e24e9dd2616c4f0e2195125f61a2c2245ba9ce629d260b28d9cd2e18c314ee9309ec321a468ee38add167904358a5ba2d26465862bc9288d2661a9ea5e466b)
(k 6 9 0x13150480a632323298be44651a4653a4c501a6ca418a8b23a7c9aab3116c39d8c3474d50c32ccfa99918d548c6aca46090a30daa13649b14892e85d3ebe4f33d)))))
(br 131
(k 7 10 0x132225ab230bba29233f9411ab2327a4f5598cbe511999e4079a59cf33458935d83b8d72357cbc8691a48c91acd256a81be633316699c95f2246bb2c659a4727037a4ce61770d389673388a54a081f6a3251670121a1f48d8090d4069a999187d202388fa9924a404fa8d0fa2d47d46b9e6a4c50906297667191424a8fa62c95f22547d07d3c87d73cce22a3)
(br 119
(k 7 10 0x2961fdd251a36832313d4bca38dca42672f4f4494813ea8e5211999cbca31268d87524cb799ba63b090a38d9331d31b28c564fe51a66460b593c8c4a8959e9239785d9d48d74ccc4ce5e748919d546266519d44cce651a667b1b8ec347494625e9ba8e361872724f2312f4dd46254a35ac6e1b11)
(k 7 11 0x2668b25c84a1a8889888b24e7af9446667911d86a2295101a588ec251199a8c3b91e16d2e1fd333c8bb4a919109ab85719e97010b5266af0d51c8c8c8f226b3d465464bc4f56a950754ca3a88a8e1b1b))))))
(br 115
(br 128
(br 81
(k 6 9 0x26a88d147cca4a2a521c67f172229a9570f081278812b8fe0fd38a053d33cec7c85ac1e6a948f915640cd52987c4c1c5021327d0ca8d9493d26e1b23)
(k 7 11 0x8b246970ee328b65aaec30d164f49ed14e70f05b2d64e2d57630c4b54d214e74348e1e2830f045c3d8643d673b24f0b25287c8e7a2648794b4121ef923e8ba1e43e4729a59e42134d4896a4a5612d85b132234bd489354456a7305ad866a948b5889fe4e4d453485186409766aab1234cc341f4a5a36c214e8da6ca61f13))
(br 124
(br 137
(k 6 9 0x5b2621f67a1179499d5aa304a95c4f3991e15b172ccce2f44668eafd142b6aa8cabf291462053e61cdcff3323223662315024748d26a7d55897a9a930912248da6cd6530f)
(k 7 11 0x598ca38c64c525c56aec232939493139c3c27b19998fd4ce3e12640957338393146447e524a6634b2b2285262b5033d879e4989768f8889573383846cc495927292560e6c398aae1e95102508e2558ad9493b50e320a1ccd02ad0651c50fa18b09948d2b667198b9313f49ec249fcdd298f88ba042b50255cce0ea3))
(br 126
(k 7 9 0x4c4276c594a0453986568fa52b041871b43e525053184d2c46e3a47e5249d0f47c93c2c4a5871b0b359e1e8fcce22950a54d6362629ec6d0f9493109ecd52940c6e1243c87cec43e526a87152ccc11ac322e5252c6e3202ad130f9890f22e758cccc4c5199490f22d123ac6e22a3)
(k 6 8 0x99c65112229525e5191b2468da54a8a523a8758da8e230d1864988b9989ed0440ca46188f99af5113c91d129408ad88c6d4709))))
(br 90
(br 128
(br 148
(k 7 12 0x12d3f4295fb0f132282a5264c335822caf632ccc38789908f25d4a25d326b85cf45d92e2049e974b730cb387cbc52844d2d1a0aea50e2992361ea310d4089ea454a4b50d4c840a5c97a3d7a4e49946c4c23d3246843caebd234fa2048d988810c661af459a3496a7a99488891575f2648d87722c45c66968795d4af7)
(br 136
(k 6 10 0x7d1e45591e8d9744b636bd11e4592e25e470d0754c47d09aa5a087d1c4896191b4365ea325a49e1628cb3a769761c4c44d568692d12e294389667db0838a9f3137d0636f7)
(k 7 9 0x12329685842ee26b91a3c12f2f8584bcbe471b2062968d3c838a9546294234e64792f2f85886a5c4ccf4469327908f528b346a8e47411132264b94685d4d0244d4b2272325e8986b91c2d1e0e69ec2c4693f4bc4c1752e264489767a89c3ca33dd5735)))
(br 136
(br 123
(br 55
(k 5 8 0x23c4a9124ed1b4b91b45b0ca1a6e09f3796c4ca788f42e5b030e29b91e10c4493d5733)
(k 7 11 0x5250d4c44591f19081518a322ebe2070d46c50e172d2268da17194b9335595122699c64266693fab66e4312a3f9413893144d223e90f18b1b2872d12e3f917270b33f90f45ccc2ccfe458c737c383bacc0c7434ce6e8b28689a5c99aac9f612628c96141c488fa8ec942b523311318dc670e26e8b18689a5c44aac9f35))
(k 7 10 0x21e69026b55128fa32a326623a28daa892b66e30d1d06f44b5633132365d91623f234b886a36692652a4ac4752fb09372ae12b2a3f1b51bbc3488b1fc8ed853243434ca44492b94a1b5937837acca70a16aa3c94a8e978984b9d44086c2b50d40ce4849a54703))
(br 132
(k 6 10 0x8151ccd1d41c22e6651c5d0b1aa85a6b1312948856d054b409412830b4a48ca7a9193d4c6534b3c929898509aa752642b50d91a528151c0c22e66619461419eaf6164bc50a8e3aef)
(br 123
(k 6 8 0x8f50448cd48691a434ad4088952d649886f46889528ad488bd3f47ea24ad4090d1fa8111648af425c8f7ea94e32911225c8914a8f3088f50845837a2e52654345e90d52a3ce31d)
(k 7 12 0x26691d0422c9797946d51471d12225e5f0b1595e9aa1167914aa3a087118a38c4e3a18659d2c52d02a394bf4a09aa9187ea2e52355234a50b4c5411aaa102da3c316528b408751a494b0cabc2d226b9e8285aa8f11f1d2622a661cf52329898a52521d4a58e9c4a110d2b6463f47ea247e9c4ad94a054703)))))
(br 85
(br 123
(br 97
(k 7 9 0x122496830b25a46852c2e831d07746877226898e846d0499a042ea5a46a4617190488fd40c9519858910fa8189be443d324d51a1fb3b43d4a7cc041fac540922039cce5a774a88cc743b8df2d4493343c3b8ceb31338690d4965a87c2c244ef37cdcfb11)
(k 7 11 0x1014441fb5339911518f94447759839d4c9337d044454624ca32528ec4c46d2ba0ace1e991261f5460816291a4ec66261fa489cc4d511879fa7759c944961643ca15063a103592941dc6f52ca446877234499d682234891d66224c6f50c76321f43ecd4931fa44d253ea04509124a9413e941629bdf21cc3e92a449dc3791e25a8ca82733bb142247d398893bace2333))
(br 128
(br 135
(k 7 14 0x48ca68c37eca4498f92656661842a2e61a9432a66460b348d334113329286f914a25d32c33ccf424a8d26646235664981dcb32e82dd3d3bd8cb33ea649a8775ba34e6286919f491c9491c24c34bcbc3e87d22586a3059a665230df31312f48d322871711b23a092d2947d8889e9f531099a1cb5f2e9)
(k 7 11 0x1110204b73ecf6830b26a266231313d85816e96c389a5c4a43c9d3413e986234672822948d949138896e8a0e72f3a51348874d042967b29445fb1b091919d2232236971742626af2360c3a69292dd2e462644cc640fa44c5e96c3898991f60ea3))
(br 124
(k 7 12 0x1cd334a8469fb3374abc1ce6651c1c4d511628c54b837a54469f47e91a8911d1f53337a855e12efd1aa8e8817e91b3f23a22240995fa2bd1b338cc4c9692a51a2612295067498356667944cdea19e8c31bc969d48d0853c946a1041d674107ed0567333786f61a56620897e9d44ca36320859a92688c74889f428e324ce6289bf58a1414465a8ea65170de409268888d0e67d5bccdd30f)
(k 7 12 0x84a23452463625f114b84fe3a446370951bbc94a9641d0f45d46898599471b14b618a399c3c89c74093204cb4b28e8248c5e3226a81020d651a4cd4b412368781cd033310287c9452c6e830b030cce1e2670f0c30ba0c75d206f999870f42c87a8c45d094487d3144c666899683a98a1bd13338cc4e22fd))))
(br 80
(br 124
(br 106
(k 7 10 0x13345424a7f99c2c8b82b55e6f99c4c8a91f0df2581837cf4f78588b24c793de0f2d2664b53d819d223492c0c5697b33898ad51c6481966498b70deb328c5acde9399a2e1bc750933a885379033d1d251a3444cde49af54e1273d26a98a328aa3449af5170f)
(k 7 9 0x3a4970c622d6651c3c455113f911458def7111424fe223091bd2f130e9468a35687d2361e1d33315a74c3c99a1ef721e8ba8c28d5b139ba0442d337b86f1ee51c66062f41bd1a0f2a72666f5ec66268f))
(br 106
(k 6 9 0x12a51c0c8e8a324d5a4cc8b123255ebdc08b8ba833d2228bc4c2055aa381c641fe6622224d0f8eaf5eee9)
(br 136
(k 6 9 0x15aa33a4202e93dd7a8f14624a7d47431af44cd7a817bcdc5994608bcb5233aa8e0609b2b9f474af60221e8b1d48107d2f682999bdef1b)
(k 7 11 0x37bdc51c2428cfb011eee91ee26af7748e93de32246a33a6028d08f818a5ab223e27038c90344e12809197b9253dc0fb238dc0485a470974af424e120df192549191aa381837cdc459262668f37c65ee1bcb724c48e3699c2c26f354687f28cea499132668f21f1b37bddd31d))))
(br 75
(br 135
(br 124
(k 7 9 0x44c3dc9537b0c2b4c595a26931462644cc64c561cdca1a5e265139b8fd4fd2f4dcd230d1322ca5ca63e732127ea7a3a51a253013a4fa4bcf70e31362a0430d1230c95988c38c849af5d250c39a9d090e649a655ad5)
(br 128
(k 6 10 0x46c8c1331b91a6a30e2221a30d0b3ea6489af451a268d9499494885ca66a28285b144c8bac311b7b9d2bd889ccaf87d4c885a6411a32d3627295e8e9579134bd8a81)
(k 7 11 0x113929872922661a3a85c6424a73859138eba41cc224e6314cac39b941232c38d8c3282e9495ab111138c8609d46f2949374829e76a327e628654648b9db0e523a6163dc930d553a12a3232c388bf48e8468d2650c53c94681948234c33569689dac6a9871d0d6a1c2e324a492b562303)))
(br 145
(k 7 9 0x12912984c344364e3a484cbe370b125a29220fb3f27a749fd4524a4ca8e1a49446d7a7d1fc74a44314fa19532a380bbc4064a49652495821fcf2187114a9110c535a64408ea6295b25071338892db0c1d58a56c254703)
(br 140
(br 133
(k 5 7 0x25e779d31b0e6ac9138e9862a67330d22f729e2463e23b4f245ef03)
(br 129
(k 7 10 0x52d05251ee5183ccf4f74593f92dac28cb64e8fd1ee9d38b0c628229aca3a98896185b6087bb0ce31d13f6192528ec38987130def1117aa28650d28fdae522347524a4793f47c71399746f27a7ea06a63f53d28daaf9)
(k 6 10 0x24c8da8c495113e68654c94a4d224451b7e9464a5372745dd16a988b88c6d86f724e30e224748ec9494b0dee495117e93725230ea630e6ef726e3887311a8f2054e26a88a3c819288161cfdf313)))
(k 7 11 0x10d2370104ca8e3711061a44a38aa1a46e0250c61c6e22f70c3888c3445fa446031311b98852a3aa321afd0a5a084c9cc6561c06521ab1f7c8f744c9f9aaafc94a2a52869ab6b0654c98ac388c0c8193d44dfa11fa0cf423e83257c8c52264ae06265870d103a28fe3dd0348c96221872f11193c4e030b))))
(br 70
(br 140
(br 116
(k 6 9 0x23699d042ce370b133a0830a74a0983378ebf4102af9fa664ce16102891944c6aab6b561ef90398df339b861a0847cdd820de8f2cc9a8df377c839abc39a3e16f7)
(br 123
(k 7 11 0x11d49994ad13124459a2ca513344ebe4ce1e93949315063a590e6195160fd32c745993b2949d2c4ce52122732028b30e9616645c6c9d8787f112731ae6f350fd4786954c4cea6f925699c76f223e6e23c39abe166f)
(k 7 10 0x22efd246166ad94c0d0115af92668590b0d559c3df242e032f1f2808ad8390d405de3e4ef9b8f90ff073bc94894dae6a1fe47032530159a8c61a4a9396b13b2587a3a23c9d8b8bd3551d7e8912044d51ec11fa998af53a246094b43d37489171bca740ab5f22657111e43d033526af9087946654cca60313)))
(br 135
(k 7 12 0x9195b0d0b09f4ad22546254a37e89328def29146449416aa522a31345529b087320459b543986f14137accb76aa543794e2dc93505171139aa9e522666f0d637a9daaad98be41cd5e496163063a5050b032d866e2ccc18dc75fa1666f204b0a56b7282488918a859a2662d57cba4a58c328c5b9ce5e89891d34748b33ba0f418d8265413bc8e1a44c979ee899dc519ee29aa789994618b5c4ca353a265301)
(k 5 8 0x10d51c0c476361fca386ba497893ca6260ff1b7483e932652528941c83acd4701)))
(br 124
(k 7 13 0x17b192032f1d250e032d1113f4ea2e8935ecc422d82ac89b22c998889ea2d6e2625d053a248b2b933111324d889459bc45adce737119405321167337839b15264053112a4c9273d52d6f291fa1360274826e8a29e625d262fd6289e93194a6d5a8109322c712263244415516b72f5d228d5ad5)
(br 128
(k 6 8 0x48e367d2470d12d48e3648e1b4d11640a947487d9789da5e8b15d4b4fa998dc4428cb30739eadd324347d1fa816282bd054b29)
(k 7 13 0x435ee29498a05fb2914a5e8812760685830e9757093999160e2a561849994ad4cbdc538d2296812968229586fd949175048b893a0bf5ab191aa8585ecc653091321faa5a08fd5e9aae92526a8d55189bc6461a3e6aa55fa236a189b9675999c6450666136952b587317b9d311))))))))))
(br 97
(br 123
(br 137
(br 85
(br 136
(k 6 8 0x14b1d33713b190894089b23a890d2653f8ac8e9fa474fd4a895244892e865464329fd3a07f28e6e650d2b53ed241d33b968957e896cdcfa1fd3a79)
(k 7 11 0x4748aca4892530d0c11329118a819a892a349d948b324ac551c60923352963b1926a1452d4649ba328d11952a442251a1d632c18eba48b83b91a4e502e79a87d26a8d122a594c041d536428fa092a329e99522fd1f4de18afd06b1bc67229f502244609231d3f4122bf2291b9b9f66af9))
(br 90
(k 6 11 0x166930dea309724c7b88c348e849a64bd94849a45f2133298094d25a992f4aa8fa629671b1330d07f5192f37889945355a448671bc80af54640494c3480a62869c4891f47ca22c54ba0498a22d5)
(br 115
(k 7 11 0x8d89e93129b3a5c34519446523b91946c34440ab49e474cb2949ccc0d2236332926c9715a46a369332856c65029111d244ca54c8a46d0d12753388659b93a7f2327c898be47c98e362347d2f48da86650f932d345e9c6521bc8ca3a889f2639b91d22b294461aa3)
(br 95
(k 6 9 0x4ea247d1fa7713a7f1fa469025307d40a1a7b07f8891d0ff113e66e8d917948408ff1186a6c2a6f98d8988faf94466e1bc5291b150e23eaf448a864dcfa65949290fa40c461aa3)
(k 7 11 0x42d1d07d68ca49bc4440529444ca91095224ae40529444caa323686bf44d44ec766e26ea324ab3949294dc47446a8c919491d3e5119b9944697a488bd519fa81052c5d1d445fa9d4bc648c9191026acd5317c86313c52ace52345192331d0c659ca51a14b94d9c9b91d86cfd2f0f)))))
(br 140
(br 142
(br 133
(k 6 9 0x9a94aab0de0eeab52ccc878889fc5288925622775592e37cfc3a4b33f8ab234ee2b37355cde112731d2445667f0ab25e22529dc7498a6f28837a5451a2491234d737)
(k 7 11 0xf14a52713a9a89d4354b2f1661bc4ea951154d17371564e859a444a539a3a227f9384c51262914712741fd56b39fc0c132b3738de3c437c349d1572f8eeb3468a53a50d5f93f51c44914444fe444f69d2cd562ac5d1164688a316fa6f0e9434de3ba94acae3119b888cdc9d13a9514a4e926711394452a4e86f38c342966ee9156c50a5468fd445617387f11a7755acca333))
(br 152
(br 136
(k 6 9 0x46d37053d669594bf50d0bf39895224ae26f0f40ab47ea1ac5099afd165751b13faeccc9a8792ac4595cafaed2e1e9d)
(k 7 10 0x4ec5c8693af321a236fd435ce434f346d044e849304e92b51a274ad43d03351fa17e714e899c3d5a3042be6e21a9359ab487bf51a43d3d0e30d12a38bf54b291fa568ad9b956224712b499bf53a50c4e54b3386c1496878cf4ba157330ea62c6dfa2443d923370de49c6ca1a0699893a9a369ba055af9))
(br 172
(br 78
(k 5 9 0x990319fcb2868abcd5668d20431682788c52b4598973d9163cc9b3f99622690d14d912a5)
(k 7 12 0x2e97a56a442e97a890ba43d7a26ca356a04948ab3c5299987722e368d032c1425c8b44af49fab6867489fcb58a4fc7726c8b46cf386cdc609d29687725c91156891d262a6d2d2e8752061a20491568ad26e559ace90a356c351b0b14a3a8a51d5fa0f232a2c78a4c891e255a44ba236930913b8e643cf699568998ba652b49bb448da52789649b8f1346534b2520cb296884ca2a6578cd51ab3))
(br 147
(k 7 11 0x8892913745c456a552525e8f1414ba16a999fb2926705499291e66b4089d16662cccb5116fd889a446cf12057a2f43896693206522367115a2eacc5ecdcef88a445ea7a22c5597e7311267998971128b5a859166951c5faa5)
(br 53
(k 5 7 0xbf0bf8ba1729216f109126a8d85aac2d47f28c9e8e651a461737)
(k 7 10 0x445291666905599c778890b37a444f4fd5988b1fab394a945293d3893a294912c91122291222a57486906f5e92d88a458a126889054454b333f4559fc2acce2acfe3c4e73ba45665110b17a71205463e48d2f4815a9112372520a5ea232f4a478a0a949f333349054a440889858bd38a8c38ad54a4a4f140d33059d1df288c6c2f52e234de55c2d2355))))))
(br 134
(br 142
(k 7 10 0xa5998755fd045584dcde958293746b049f927237371539b89ec6d3f3bcbeb20ee4b97f3f05fa2c3f9de36e7a384d9644ecfe9799446d533a9c526f12661947d1c56a5f84e9fc999dc9b2fcb59b87d06526cbf3fa75e228e22eb69bc6dcf11)
(br 172
(k 7 12 0x11b5291b0ba0aacbf0531dc9b4b83e9944c9dc42d1b3fa6d5615a328fa7f3cc9b98a4ec6dce1473711b3fa757e2b44c9947d5ac443cce74c82166f1b0fa5ac9e0a2747d88bc446937829057889d49c4ec6dce11a9d5f837a3445d295fa14859114a66e7d519fa4fd374bc9bced1b24a97d0e1ed1)
(br 152
(k 7 12 0x1aa82a4c345e6079a9b0f5697e4cd0f505a28d949ab470ee5f9054d855d0505608bf0faa310a3e91b0f68a944b825b614a9dc3f87f99a6d5646dce1f49ba54414fe9d5f8529c45f95a6915a62a056b11)
(k 7 13 0x39c8091a5aa9434616498808fd749f50225f0106b19e2e5fba499a1ed152d0468b54348d1379261a47d4090f2d468c544b96a5f9574152ca43fa6e2544cceea51f4a8cdd2d558a51f52d4dd6a0ca46d334d9a47d788814dc9d5fc441ce5fca45697e1e27397f4932c44d20f12fc3c4bf39e9265348f139d33113e8949a288c1488bc494a22bf998bf14388b9dfa3c43e94b290fa0fb613dc456b27))))
(br 128
(k 7 13 0x968e7292b593898a4ee78bca487bc42ae2252cbf296ab8bc0c7884be96b52fcab8884d48a3f4268ba3291a91a6aae2e05e9c5172987cec2acf1489fa19c7f5a9115f87743c2f8eeb51362f4def19d9293e487a525fa94879565a97f1198829682bf0bd2ca6225c19c8aab156812fa6f3e8ab2fd4b291564c57e4c52d5abe45594b0e3554b56a4c4e95fc442f4b22945aa93113ec169f1b)
(br 116
(br 120
(k 6 10 0x3ce5ed527a4ee6f1d1223e9494dd1a13f4ccbaab25c999bd378ec2c628ba8e97a12dada5e3fd0c2fc8b251161bc6351cdcfb11)
(k 7 12 0x22ed546c244a388cdc3b83bcc5f20598ee52c766f1b8a8914c47ed062e3f4468813ec9427f7d3794b1d0409f491928918a94114b398ecde161f4998fa1fc951f4912263b37266599339bcb622ab1317c81d4a57ec6c489f2ab8b88e9f31b171489f3378a8224e31b0fa519222448b99cde22bf))
(br 119
(k 7 10 0xfd25298c14262d506f85ca60ad10558df314960620a7f18a28cfb2f8a868ca51d85bc437a6e22445cdd6a16a379f49da9616a8b28e6e37b15e20d3493c4275173b40d7e1222cd123ec9452d12226773112a1fd3244b155711)
(br 120
(k 6 9 0x4a53507d2cc9d9ac741f65228e7d7cc546aa5250e6a1acb31669d28e9a9f63b0f2da4e85d2758a2749947453d2e448a3328a322d7e4509726c89b18652ad669b974fb11)
(k 7 12 0x46d29129217413eaac3ea620698d9ab310898d9aa911fa8ba16815a84b66289282136fd40b1448937608a0c2d027d559172aa474813e8fd98c6d7ef908d879295fb449b84ed9d0b50c4767e1f43ecc51d45cde1e2b4bd0bd448d3373556a267372661a4fe9d5f87b266772da890898eb141ee66224653fa744c8d22e9f55711))))))))
(br 115
(br 81
(br 134
(k 6 8 0x47d23246ef0f13f6763c438a82a6c068613246d341c54db3bc480bf6470f23298a82888d1829651024ccf446c54a0a0a4f5478e9d5e31b)
(br 128
(k 6 10 0x9da044265278c8c5166a9487d26296a049d9f32989931132424d2408af293c6464b43e903451de0cb3b7eca63f4b28645e7659c7d5587ec8d3b9481c47db3c8cb3d0de30f)
(br 119
(k 5 9 0x4151123229a7368a52789197e91919433a24ad84ccc4665323)
(k 7 10 0x7ed0c9bccc53d3f7ec8c22e0a254bd262ad7c97913d1d67e717ec6c9984c67a719d8f93c6870f07d68819e2f33a88c14c4ea8781c57b1923294ab48d97a1751246d2a46c8da1e99a055b312662067a4ce627d7cc4c9ba52424c1444d11a28b8d9194448ca048ca231b236425199d845cee1f297e8ad267190df370931bd5a98a7e87ca415d121bc63569318cc6df31f))))
(br 135
(br 130
(k 7 9 0x1293042255731056c46364d493446531f1562ad66222ab0fa46ca4174fa46bc6564a445c6e3ed10ca68911949112568d0fa9b0fa9894a89558389454f4baa6cade30123607f2348ba6c042b2859ebc65615a8d15a38a4c3fa6c4692ed10de1c52611a49acc9b2ebc6870d)
(br 137
(k 6 9 0x1358ca750d06f4684f40ca42b44491a40aae6a112a51321051b0da68810828d4bc5e84146d3653010fa28ef314732d36522cd1d05bb09f5564ae36f9)
(k 7 12 0x599a29d1a30d05ea3a718c83ec761af10ab3c4b094538a066a8890d2ac44bc69b0111118b293e47ccf63e3c44ed437c89ad0de33d8c9295854d14d9889922d673b48c2cd5678d0ca68598e2a69ce86516560e6a59dcbc408569a49923481948895585d1f48d78d2e02792524a49d8c845d661a2522752988c7c5993a236529ec65fa2cca1cf48dc7df295)))
(br 141
(k 7 10 0xbd0ee2b2b4c75113f822d3b115fc3494a1222cbf8885fc461a29488a544891a3f8bd44516bf8cbf44c5fa4652a22c0eafd4a95b195f83fd545ec64998975acc43f87f88b1626f90fe888492aa565113e9fc3ec4da21cc93a5c276b27f11a4489d3e4fe3f517558c893232689f2970444e3458c83ed15a28b8f81fd3b111413a87f9eb44594accf4fe5abc61b05)
(br 147
(br 69
(k 7 12 0xef47e12465fa044accaf4b4f6027926e1a53a4461a12977a3f117ea544c4b38ca029b8949194e99c4c4d1ac87d8894a5712b2ea22f1779451a2799fa274689f622578fa1b05131788d13c535267118284ec65fa17a46ca4813c60220478a232b2227ec8e1abf)
(k 7 13 0x2544abbc9304c91b013f4f23f52a47d31464d150e0ab32021fb4377afc8985d8289e416569b884a1b2f21a88a5407368ccc38bc52705778ef262788f1344a9cc6b29aa2305232fd0389d663010f14453a2fa889a475205370d5f9fc8998a8682dc4c4056b050ea80bf69e12afd10d3ac163e97))
(k 7 11 0x7e90d3ce5e2461ce3efd3e52a20a31494a22957ec7c4c4d18293116aa2b15f31328a2c8fd514fa6283e8cb458fa4615c5156a2da04a68892daae2701a5a5c09588bf4f92624dda3058f84f52af912a5fbf49b8fd23652504714453b058c82752b1911d8c8a568c244dd29276320af374a5a278c15de1fa79c644c424da31d4660a84bbc225567cc4cff33)))))
(br 119
(br 147
(br 95
(k 6 11 0x3f491239ccaca3a918789a6228b1e20f12ec744c4a9b44f12ec16b23a4a4c064613a69888a6a349d239fc4093a78a1a10d40ca44368e91c7491c14514fd4ec451667)
(br 85
(k 6 9 0x9f112345114a9cc6a884cee524ed238e8890d6174ca344fa479787d0989647d91a6c40478a133d4c4d12ea260a7f)
(br 90
(k 5 8 0x1e28d12a828ce9326e44488c143c60a2246588d2c6a905788f12cc8cae52d091e286c14ce8b)
(k 7 11 0x67099c365e749fc1fb194350121ae93fc8c5289b8d16a93a7f12667998919fc9f2526a868b5646174689f66e8b2b86089368a3a670d1ac90134526104c1406467f46c148ea460424e2473f8d69f9785ec25113c886c8c999613fa131d445d21129f1cc0cb3719ed60f23295ca699e4619ca58659195e8a8b0e23e8b613731565119b87d194890f29b919fe0af1))))
(br 129
(k 7 11 0x26286c8d46222792525863a31622a37881e45e91aa394846a8e3af10fa1f4899888b95c141bc8129652bfab99c869115a88e88b86cbc79789294444ac747f1310ea2ec365e5b55905252bf2521f5318ebc42632f2daaeae77)
(br 81
(k 7 11 0x6f2120cb23829fc4251d08978c16ae3550111a464ad2fce999c364611a6f23281232d507d37bc6166710b559454149ea4a9498afd0ab2f8cf09a5873354464d14c50d2f919434ce8d0712248184ad42043739afe6717)
(k 7 14 0x4146f2feae12a7497f0da38953a45fc3509182465094c6d605d68c7474c66b2136c13c4e991c166e51c2fce98cc5c7897f091e24a9d245d7f0d0d5ab9094c559119475294492a6f294748c13c4d132c8c609e20cae9919de6e464e917e3c94b31032cdeb2c18bc151733))))
(br 121
(br 75
(br 116
(k 7 10 0x918acbd1f11997a3f5722628b099785ea3b09445139bd2c4de220ea40d143a9fe1a0d52dc365a4952b159516561d63b0d4448ec2de33f105a290b068c151132d466e0bb056a9092a3112570b14e3ec55e327)
(br 134
(k 6 9 0x515e32f0bf8f8bf2b2a39fcb51a34597c0c898b54a84694ad13c4408f7115fcfc32a3242494b46260a5389aad1828acc652a1d547174a52057f0f)
(br 140
(k 7 11 0x2264a8958887b1cc8b82c9c255170f2269789489daca54949e2bf4bd138789529c204793292a3891e4f5525e44d372132fa5a065442760a3f5aa759388d274d517a4e9aa890a58e92f4e9c4399114e9aa9587cc41533987140c0d7e28b031452ec9e0b1f)
(k 7 11 0x8b0e70f8fc44584e64e9aa9790f21f115f87d0e64e9aa898287d25a8790f3ea049d89cc445487a25e24b50f8991f05d9fa0619c7387cc48aa062753788888a528ec3de27d5f9473553726e9493b114ac9484a2208d87a22bf9290f21e7ea22bf24e0cac13f65a6ac163e1f4888264fb0f949944a51d87a7626d1))))
(br 95
(k 6 9 0x86cdc224810e2674f8276cf251024ec6440c3413ece23289254c67353c3c0d68cd2ca5a5e1bc818f9cd4f03)
(br 135
(k 7 13 0x20a8fa7c8c8e6102792351f10246c4e5213f190b33fb45aa1f4d126c97c65e20f125489a0a8d3facc408a0a97193c87916d1321b053fa7e6e4720ab39111a3058f85b89811f569a28c96cf29f03cc452a3051143486b460a8b9b95c13ab327e266701cd2a19c7344c14de4646f1a28299d1a0d1989029489d44e32670d1828952b29d8c9ccf2a7)
(br 120
(k 7 12 0x9394581c644264a426321594c91a7729e1b2f1162233786c14111a3cac4150b46885a2a86d8d4b2d94f2f5789ba2e6626f1d04c99444974758e9331fd7b0917a3a85147f9ba2cba4d51b050ba1e45b3e88b1367f5ec464ee9)
(k 7 11 0x74d5c435d33340c6a94a40c9c4354a2754e1bd038f874a1a6f1123292a3ec447712b22cde889fe6e0ea731fc9b8e93440fad12e8bd88cdcae8b1458c8398fed5988e90e6d19a94a8d93c1426e6ac9cfe22337125889293544460b378cc9d16b5)))))
(br 129
(br 75
(br 134
(k 7 11 0x514889fc88cb44751132a56f11e280c3c0e30f94a231314d9587d1452e9c64e2227d2569e9c4593465e0fad18fc14b3897c3c754083f8eb471114a6ab6747cfa23488a5297a054ea31053087f42ca2474d5414a5388918de8d21ea56087b1fc28ea33f4bca89174788a541dd4a1f4654083ac9ca51760a07d78974a58e87ea7484a4f4d9184ecbc2547da8cfe22bf)
(br 143
(br 106
(k 5 7 0x1053447c8a38c9a28915114a8ed06322534541491bf43dc75a295)
(br 78
(k 5 6 0x11d8cafc8cc1423b4bb08b0a4b1d68c3c948958ea0a48da2fd)
(k 7 11 0x9197f014641f57e3f63296be44d47928cbf80838a8cbf8c93520256e330b23268c748c8fd68c14e7452024f6320bb1914ad1828829f4bd4b454e62fd7cc6c4a912388952f44aa94f2414951e4bf3e87d2247e9c5020993e89ea32a32fd025b12a40a6a7b0469fb454752a519bcca43c23b4b87a5a47632a311a52a547ec141f5022f49152afce729)))
(br 98
(k 6 9 0x1113c43e511449e2a32545e94d21f4b3c92b0f94468a650f15ea234f51c044c67a7e889518f90bb114ac648ca3a26aab27a7ea05f20e2990debd0f2819484ec662313)
(br 152
(k 7 13 0x1272963f45e94b4bb392b48eae8b96793ca488a4a8c9353e50505d1f60311a28a343c52afd051124a8e319949cc2f45d4482ecf4fd388a3222bf3ea04235a259c92d3caacac414b677105aab44fa414a323a88a0a5d448fd17492d8c7e9f288d352aab02547d5fc962223523444a568887a24710ea2ea22958ca748e8f907d1c67b0f3c8892522d9f4949f28e9c5462044097a494eb351f25d5fa0af1)
(br 62
(k 6 10 0xa58289d88d541c5f28891b4a5a3131139486f2053545d0b7c85593a94d562229ea32229aafde325135446aa3e4a5bf4399351be7a15e970f3c84be1f493c4859e34f51888cb62701)
(k 7 11 0x20a2fca38ea26d108d3f6530112989846a25464452b2517a44ca31e4518f22349aa12815fc04ca2468d6889e95128aa5c3d3b191022ec04e224ad11ab190baa3be4a693b114a9131fa5e834bf489c3c349fd3b1903baad1a2fd7b011e2889464ac94b355))))))
(br 83
(br 95
(k 7 9 0x1a31d26268c14f910d3c45eca47892a48be67e6f13a224e20ea734888d808752f5e33501cd7a4ecc43c64a7d449231124e8789127622245f247c3c51987a7456a44e6444949f3791c48f8ad988f19286b11a554bb3147e0286d354681)
(br 120
(k 6 9 0xb687a648ca4a911224690d2361e1d486a34b72f266464b611b014661e79414808752f48d8ca1a24a8696e5e2f492a567d21a8d21b5921b1d0ea214de49444d351a3e52f40cc61ea3)
(k 7 10 0x1171358996c9493a40d2c85a526f2224a91f4c8c5409194453a1bc888debd26a88a64404a693b315689d62a065222668a7428da30d2262d713262a38086f68ca51b0f089274ba43c952762221ad146894d5c55e5286c3cdf05)))
(br 139
(br 85
(k 7 9 0x7d17e4a92d415133125ac5111968952360ad11461465fa05f22648d48da25349d88c9448881244ba245fa11a772242387b2b8ee95aa82e91a4ea24959887ea0440d5c4e9ed8b1918a3e81dcb67d4c8579f5220bb4d448992bd1b01)
(k 7 10 0x4642dcc4444d16a889254aea32328b14617d1627c2ba2e030f24a43e622471f4c4676894b48e0211f51c2c9d8ca349898a4464a1c6324bc4ccf602223254c440c65012b8ee234398ca6aa244a92d475125751ad48095a428a546c9d449010eead40857092a328095d026b08d2048e254ae73519251024ec644d48240c0516bf))
(br 147
(br 95
(k 6 8 0x4692a445224723a8888ed351a0d20d3113291d3a7f13178a1a465010e23e911a4cc43e88132c34ce8b11235886995164041c6321c6035526644692415e33111132c34ce9f)
(br 85
(k 7 11 0x8d244ba7f2263460a7d1a28283ea64919e88d246266b2548992a4660a1226b44d0533d3c4a84292a449ccae1ac9ea0a4a602889f48099423a82976b288b4482a24fe4046b20a888827d122234fad122282994cf67)
(k 7 11 0x16c6713a465aa11c955a9e23c488a560a1e28e91d2a3052ea6a4664647469fc3c50f48c9521a0ba7968c14ae2050533a2c879222465e4360a41489a0a4a8e64746abc898556028fc3d193c90d086a4a47358f33d0d63cd3de24650d47e0a9f)))
(br 163
(k 7 11 0x10f48c48aac236022244e9133d8c9e4449192468ec351a202869f55647494c045e51238c648ec35e2a311a68a027c86515a4e9e486a36522ac8d8cc4c2561a44e321947308d8cb5446c349e91b8089586a2d6a40488a461d44ccf61a8c9ac445238093d8c9e48cc4c8c8d14455e955590d21a6b13d8c9e5e277)
(k 7 12 0x8b1e2234d53c6465f899559fc2448d78956af0d55a925435e25f9130d191a23252a285a521fc3da825b4c92b0d55cfc8791955859a7b193c9234649292980a3249519aca3a2ad293c6630f519318284d663251023e6aa3e6631923211a528fb2948e8a4663a0faab2749a94a5350215d49b5a47291021c47d9abc6630f5f84c94aab252ac85d4966af12542ae32bf02daac94afcf1928b52fcf180cbcef57))))))
(br 120
(br 116
(k 7 13 0x46caf15ea708c96eae29e758da5c11b1d3f95e4f51d1354451d5590947567919fc2363aaf3b85b11aaf5392b4748490d97886a136727b4f91a3b654bcfc1d54e4ec3e9d4b311b333f88121489119476aea75192b46c8ecfd2e45446ab31d08d8ca3b3f57cdc244e64551147491d9c59cdcfe264811128d0fe09b3d47522754b84096c970ce39a355f27)
(k 7 11 0x97a0a7f10a468faa31666284c9235704893335abc3cd625caa9646b12ec5978a7a5c46a9ca1cdc48912c551c645794e425234d52e414b3a56a3109b3a5c95a5ea78792d2f417b67359673d17a3e91b0593c0429c28eb2a2a5e5e1acacc14a39b81f52e53cbcacc164f0d))
(br 130
(br 128
(k 6 9 0x25d4b1b03ea5c8d5784ba2ea58d832a5c2ea244d9f48d095a9cdead87d140ab2ed1455a9512469451f4b3c8c4f52b3ea952f27)
(k 7 11 0x15b1f4650d11f4bc3e91b375793745e660fea2a5e4ee921a236ad8c93526e236366f038a5e7a0a2973aa95d34123e25632868af07f9bccc25c739ba1b2713e53c9f26e2e5387ea3a754bc6dd2c123e156af05663a892543ba35573314e27aab8b8a323aac9fe6f1b07f46c9dd2d1))
(br 128
(k 7 11 0x25a9748c4652d4ba47292bc45d461567729c3150d3ba2e9797852c5d2374c6c226ce958f29ea2625d6a44435a94204a59ed05564f4e909eca50d4bd9e472712b94844a4a45e6b434ae8a1f426425ce627caea53e96679091a6413327b3a04a594927559ae7a45c4091aa70516ce7d2d91739a5e5f0f)
(k 7 13 0x4a90914f299ec3c48a224452a9ea5c1f495609a32505592d48c96a476747d274bc452a59ca747d1751c3424f596889749e2225c84a232791c4c2128121a9ea962e49c59ceeab10d9f90d9394f8da5e46e913556541304819e84a95b598c820512a35a93d23628e6f2527b190ee1f5198b8910ee2b9f66ee95591925455d1b929f40faa32563e89a32c514528abd8cba52ef9)))))))))
(br 87
(br 123
(br 85
(br 153
(br 57
(k 6 9 0x7ca2313222c50c50ba969f6232520a224951f5f22547d88cc4141b0a547ea6e230d21a5651d62a6319222a98f922652c4452c74ee4f5311de2ee9)
(k 7 10 0x88c347ca22c52cee90c20bb3113b1129a24435274c6aa15c4f89a845b9314a4ba4de22207111f898974276ce9bc44ae7d02ea227d219fc4754223b2b41cfa23a7ca227d2249898250a14a66f1323051126444984663040b34746cc426f614a898c65054ec44a677))
(k 6 10 0x10f42c42cfa8b842cfa8bbf4e75304e9f6821f52b22327928789f5321bc8922e37a848ba228387c9150b929f523032527ca2296a4a1f5322651924a8b91181cb52211196c5dfa4ac94c961f13))
(br 120
(k 7 11 0x11b314744ade66f08d3e9326886323a4950b46acc4464f439b90b4ad4325628eabcc60ef340cde7f0d18aa161ab1542d11a189923283a168d5982648b1be5b0708d4cc641668d2227d5362a0f74b08d9d9be0f257991908e1ad2f2709725f4b92c760691088a2d29399e6252f3286598469f4839bde7411350eed52e72979c9450e0a6ab46622cc4ee1a8c94b92bce3b0f)
(br 75
(k 6 11 0x12907d26e5a81206d50a0a2ea5222829aad14744a4d186cece64650d23b252323a5aa86a2de64744eca52b23b25346270f2322328288ca2e228bc9e8624f19495e63448baa71922292a2e68cb626fd)
(br 80
(k 7 11 0x89a6674c7456a3a474eb11082a234b1a288cdc88c3cf626f11344fe9d16e1be0a1fe2226668c143fc44ea1ec8b2dc4de3a42c99cde826f46c347986f1ec8b99886a224b53789a626f3f8631f31387a0481a660f73789845c3c9bc944d61f137c91310237cdc79a2627a7b8ec3dd20fe75088cce624dd0f899eda2d5)
(k 7 13 0x133504e260c344ce52233339b87d1d4a98e28b2561a2b4d1255ab31133989172626f8690d8081be1612252a6b5f1323d8e74b59ca41cc7b99a16598df0d2629d1161ce965290250d139a93144cdf378c844e62f91671905d2946f8eba41647d8993344c27632f39891944d314056729117a192999a3a202739d929899414c414e66c179c34282899173ce627774b561e8d)))))
(br 121
(br 130
(br 134
(k 6 8 0x5144bd314a61ea70abade3a4ad2fa28a3cc52987d04608e93044668ebb294de304a18e8a114a94a1e839be6333)
(br 116
(k 6 8 0x5b23e8cccc2e902328813ed148e9092e8813e91d0ff272630f46bc48e86f204ba24f6d4c51ad5133a59091f4b64bd1f4ac49e125b4b853c9d1d44d1f12e46cc61e9d)
(k 7 13 0x129445090f183a26a11aa9491f78d243f63e4e8fd2348f86f839f437ab40dead538ad8f844ab48d839cc4252e9da288d11a951f45392e47cdead9481768e8d1bca3a84998a787a12ad6a8a74244ea844694e1fcde95282a796d839f5e3310a75689519432a344686f40ab68a12a32bf43052a304ca8d16e3794ead9483292afd12ead12a4c55a8d11a56a85aa23e9721253a853b19)))
(br 116
(br 120
(k 7 10 0x9905ba667f1d23a09d4ba6481978992064f0922a4ae120de5b92f3f8e895c764f0b1479593f06f25e7f458f8972644ea064f111320fb270bb25889150ef311473bc944ec65aa1335924a4cc44458a1a7e8d3bade3b0f)
(k 7 9 0x4446a92f0d0816a90d15749cb6d5127a2a752e42ca0a3b0d46c648c8a1888a18e8a50fa8123a88a768a294a08c18ea361a254a124e98a348aa4a84a3a6521a9689d92915276624b5251478acc51a77102286772868b4b8812953146c65ab0f))
(br 137
(k 6 9 0x4a50d43c4492a56be4599270ef474c8771aa6f2054f1924a4e92794a1a24a93c465a3e44ea1a27e53098784ec3c94c9e32971094453a86851e1e53c65aaa1)
(br 74
(k 7 12 0xd51fa97094a361a28623231aa948d5839299292986c3c274ea6a8a71fa8b4b87f42c1bd674b46c6423f1d4584ea1b411a50b262f910b96b5443e1a43d1f92c74ea22d232dc7f14e41e8216f1d5052992c3d1a4949fc348cca486a4a5651d8a91994c3c859fd32f1)
(k 6 8 0xf907759c644a61a9290d8493149d0f49486c26329721a6290d4c9073e84cc64c520e7da7862c650d8488ec34c523a949f28910748929878f921f352d9f64af1)))))
(br 129
(br 130
(br 134
(k 6 9 0xe288cbe8a2634387d048f8a1938ad1dca12ac8e9bd8212a6f88ccc24675284a3a1e6f45834c7d2f15a6a92f38c3d2ed1)
(br 140
(k 6 10 0xd51124e4ab4ac74ad1668d14255a743294e8e91a2848d05d1a5aa975690945ca74ed145993a2748d2ae4e7f0976888d53a2e12e8b344a7938d52ccde0d14bc9c68d163efd)
(k 7 14 0x3ea5c174eaf11161ed2ed5112ab222182988d550929354de222a155d1d279984f50288d149d21f29539110a19ebe5318b85095733050aae4e7f8489525c4bca4d50a5175124454d1fa6f4aaada3130a794929355f2284d51423552f458484ba125d124d52824c6d70f788b728422ca6a568a7e9bc2b5aa3561e1a4d57ea5da31f)))
(br 74
(br 120
(k 7 9 0x49492b55294449482ea450f7ccc4469252172d6a853c651f49652495f224b2d1234be830d88d148c96128688c3682031d0e1e6f5383f8df2b2462c30f244de5bc7da213a4bea31109d4bc8c23e8b27a6f1dec64eade4b1d)
(k 7 10 0x6aa2c88a324e911869111171923e8cb45aa752320aed19490f3f61a23ad16aa94274ea2467f07f4cceb0d889f21fc3f9d5aaa1246a090f949254c44a6630f7c86ad1d1d4a52322e5392f0b8ca344ea161231d3793222e839bc92a321be62b77c8772643ba0e7d2166f8888593b19089968fa1f53b113f4504ee9892d5051935883d04fa50c75a2ab))
(br 137
(k 7 11 0x355111117ea5c3463a14ad18b92745c6a94ad1949271742ed3622ab1024c4a12521be8eb34687154ca3923292752e204892444c947689429d55c640993568f191473794a2eb463a345250a568dac3e8891f51999a4a49c6ad1da2ab13a1f55646453c06d692a36521125694255ccc468536d68d94a9df30f)
(br 53
(br 158
(k 7 10 0x14a398cb2911d68a12474fda0c341c63243cfd245a2d5141349021171910f244ead16aa8451e969188b3786ad1d2e133233f837a64811024d20e379254b975223e450cdf1d04cc74ca1bcfb4104b9746f48e3b250971bcea47532175aad187bc445da224ef1344266527c94152c047cc1c8a41c68c9c9124a8bc3c68bf69a2a612319a7c5ca7c9e16ab)
(k 7 10 0x6aa44496526a9413461b0f23a3a9aa5152343d02a109aa47258e901a689986868c9c6a90307102a75094d4750d23a86c3c8ea452ef114153cfa14a6acb51d689113e44464f2d2531d92a1642448b45010d526646408d12ec969a25299505093461aab))
(k 6 10 0xf925a4892587a5c25a4ec464a445098687f1554e9dda2ab0c52627da78c523b0d848c5129468ca4893d545294b9f43e51183a4e4ba264a1fc55a45a2f1)))))
(br 131
(br 130
(br 153
(k 6 9 0xab26259a3e5584a9d48937c64d10fa56856a8aa9cc51a1f4568a9ab4df3103ecf626a1408ad11b1912a16ba89bd5b31262aa93d89a85aa2aaa10fd989f556f9)
(k 7 11 0xd11bc9e88fd143ea1a68c9de2304d17e92739d4c8090f49d450ba8d089a29bde228af16886f85acc51557789194044353da2bc5163f62e21427de255a248683aa7c69789aa8b68c8c7c83795632d1602297453f62e3f4355f280c3d4e12a7335487a964aaada313))
(br 120
(k 7 11 0x26566b1a4f0b132285ab2321e1cea60c67f1113e91a1f50d314ca8b0a8c3e12770a4a1a7d8889ea2daa1a27d4c888a6a7d489ae472f10d4b4de42daa27b190b3a5c9459cb5f22ce224b50d21a98a34628ea4e89d97a171113a216759688b28a879bc999eb564695)
(k 7 10 0x59c3d232321f4ad465f243e03131820b38c899c3e62d57ca5452d0f9a92d43e221339b86387c4c87842e5a9e9be661194d6669ec3e26d57ca840a59e9fb23359230736ab441be66f94a88ec65091aad111746a1652e9a88c04246324ce961f450c253387be626ab)))
(br 130
(br 147
(k 6 8 0x13d43456a1a505572474f3e94f0113a468b72048d3085d20444a354e1cca7a6f332a2a2c4cfae90fe224b621a755087e9f49520295a2556d1)
(k 7 12 0x13726e3a63e27af1404e9a79f43a66f332664acb387a9c80c5c86a321f48923e95689372b25296f4358c318b39bc3c9b96e3454b3374c748b85bd57171025281f5d2a137cde67130812af1f5690f44d4224757156fd68a324dc42d5d0f1123444eae2815588150ccdd309))
(br 116
(k 7 10 0x9fadd571fa4251d99c5c4951d7e87f1bc730e67799889ccd4337089cfd3346c645591a287174dcb1a5c8ea34e61aa8d59c3c3e9a2849099b88d538819394507f8e88135499a2cfc4368b2711fa2a1293863286d11a2b1cfe3b0f3984886f87a6443e3a93a3566f1)
(br 137
(k 6 7 0x86a848ca469722e4b64eab133628a710288ccd420a153cfc29d43338cbe42232d4b83465b270c58495d68cdd56fd)
(k 7 11 0xab232f90e6509172472755c0494a4684a3a4661e4248ec366e12216ed187c744ca526ad15098f8b393bc4869420fa5054a7348d564ccb37c81dd324050d3e94e7321268886a6509344d72378cbc889a2166d51cc88a32ab7c90d12e468752361a7d0de3991aa711d8c927444b30ee5dc8e1a990a121f434ad1f8eb45e295))))))))
(br 82
(br 116
(br 123
(k 7 11 0x2671d22e266809fb17446762147d0a2758ed047e88d9388d8988b1826f1fa4893245a5c1d53237aae3b1914186a2a88a261a32f5048d356624cd1707799c643b8fb412829723260a62a0a363b0f1414ce220ae730579da8c5190d49d3139cce2e1ac8c9cc3994611aa3a08a326cab999bc888c1468c1a09f63abf)
(br 121
(k 6 11 0x8489d2364e0c18e9bc5ba3667052fc4164e24f194c905435a22049fd149184a5c469114651d4b91da29094084d93f114c48d23abf0994761268a5d3a2fc9727c89a3468c761a345ab0f)
(br 119
(k 7 11 0x1fa8b28ca09fa85c6428e1621b4549c26e368e89e95d414764efd91a5c3f66e42d230e6913f52e51aac1fa9791a6624e506371d22f33399171338ba1286c7546bf1095d93745d09475462344090b3797f090739b875a09a31d99825d1668d14fd137a091a5fcce4f05)
(k 6 9 0x4641de6e3388f51aac91884c8dfa9728227b41849175044b9570980c3c6093346d0fa0941404fa11ec144c4bc9e2e0e3410fa818490f24e87a34339462b2a0a931d87aada305))))
(br 104
(br 123
(k 7 11 0x2b8d30d07328e1a1ce4e0e651ce451b06320e6b387a345191e10a46c34466672721a1cd1b1359b9c44d3b51839ced1387a5c4882bc3c504e7334d8910e7334784a60a852528d26e7d11a42c342365286c4c10a571ce520d68d86ced46bf12e49d3b4586f24c17d668b1464b9372cd16578d9111413ec9d1e6a83ea5c3ba4c4de7693a2c58cfa93a3e1ab5)
(br 129
(br 95
(k 7 11 0x244771114151d44886ccd0f4694d489cca7837aac8e9cc96a3a3991a4295e2e112ab4343ec4ca0a222349125a898e9ce0ea321a20a246678ed3eae1198ed3e2e14d98ca48fc749893f8e9cd6e4bd532dc2465288a0aa08a99ae3a6709da09ce4e8f089ca4fa23e7d1ac35c743e86b8ed3d274789ca227d8690f4e9110fb292228ba525723e5187d5aa1e23f4d48c74e697)
(br 75
(k 6 11 0x23a8fa02b511d1c56a93c344663a878d523a715acf48688d478fa0a0cae8a949f50d38c14398e21574f1ccfaa30c14465a4169a2450f9391f2450f3063a95129878869c56b13)
(br 85
(k 6 8 0x912241f56e20a7d93a3c988d682a267712229e93c151e4a99c4888d246262260a4a9cc19d073e8839ac2b9cd12a3)
(k 7 10 0x23a8f11da3acc2af1d47adc16e0a23c7724e9516349d1e39c156e1ad131291cd6e93c1566434478e71d44c15e0eb351a3449c49d29354bb2f0579396f05458711dc868489767a6b16d4f62e27b631cd6e1122dd8d4fab8a096c7393c151e1aa6f1cc8b0e66a8732ba24404898ba3d46b5))))
(br 121
(k 6 7 0xb51ce5a8e72d45ac9e0a8b11e4e84eafe1224e738282d63abf86a5c4d9054584d92ebf4e845acdaa1acb70978eafce70f)
(br 119
(k 6 10 0xbf1ce4ce0a23701425055aa2c9197e849232d60a9710942d6a4a884a0ea1c9c4a51d4896b1b4cd7e16b2716a5fcce0a73073998730892f8deab838ab0e7332370711f0b8e93312b47ad43eaae12a3)
(k 7 11 0x1173349c0e51a41d113ed1423e6722c8f9ce661ce4e8f0899f54616673938b387aac50c9395a924451993a124f4a4c7c26c972ae921d6227d89c6c8da1e215194464f0d20a146bf28296c163620b1b226235670f073448faa35589ead50509112247ad67a82c6c09135cf50555c3c23d6a41d56a38588d20a7d05aa8b0593a3c8987d5185f9ce4e226519f4b387aac28b0593a1e07da0ced1351c35cf01)))))
(br 128
(br 90
(br 71
(k 7 11 0xa30a34f68288c6ce722ea090d4f45d978575181c4e6b75fc0c1c62e1fb2944636f71231535067b1727a86cbe060d73d28e1673c24232735e90342c8192385cf4d639d0b8285999c59a2dee0712d8e7035fc9ca5a4e819ee49ce73dea23dcbf13)
(br 85
(k 6 8 0xa092b44dce932344891ab30ee1fb41838a3958574ac959ce5b14fa08a344e570b4b9f449d0328e72889290b627d2c88c4cf728dfa89)
(br 134
(k 6 8 0x44d0b1c442e5e2fd2b81ca427689bdcee5fa57111fa38873a8c598e32f2fe121c4499672f13d73a8cbf3de7741)
(k 7 11 0x28c40c533ea5c20b531132393a7614191c9d3b59a2c225460a67d4b927166f745ca444cfa0412d9f51613b5e9c49d90b1be0e7d51a044164e1fa2ce5b118d84b9c496a8b1112e5187124438d067a25d7f298189dcbd4120b1b20b53838711f43891341cfb4573843ce744a8c9e88daf4fd4f4fa44d053ba5e1673))))
(br 132
(k 7 10 0x216b3042d1ebd8ca1e97095c3c8792e4bc87cf50735947413eaac15648e1ab33c89717b0f8988ba3e8590d91d0424741869e423d7b1951b9c46e0e89941534bd818aaa83039490f2f4fd436462ec204ab4367691a8dcebf)
(br 139
(k 7 12 0x3dca320651c8c23741a98bd23423d7b418191b91afc5d8577bc14515767b946e72064ac91afc9b2bc3c918bf17f0d5181c5ce5fa8d0252d0f1ee1c47d22546e710751afce646d0f3dc8391285a8d573b05b4592e5f903559232325fc0d1e16cfd1fa87d0d2312e55c0cae2329721a47b9c3eaad332724e2f6062f48d4890317a232f740cae839bc2ae0e7d1ce995192315647c65fb13)
(br 160
(k 7 11 0xf71ce83a8c43e1a435fa5911b40d0f5e887c6dfa43ce7869c44ba0a26e1e73a2c48dfa25d4625cab819ee48dce15d2b26e1e5151b2ae0e7d13d4b90720f0f5594b3f4398839cd670f3c8971570707d4092347e1a55b9d4628d7e43ce72fcab7bcec39c8d5993243c828f77ea3447b9c399ee4f4f78197a9725e82a1e7eaacfb27)
(k 6 11 0x5187d87aac28e7628d0f89b9c7b9298ca4682891a3dce4652d2f4ab08f5eb9d320b6ab2168994615dfa4690321683a8d57230b63c9ee8988123cab51b9c2d90751c14fb4f)))))
(br 140
(br 74
(br 69
(k 6 8 0x1bc609e67ba347ea5c15d1a15dce266ef3cd6e12346bbc28e0a49dfae73cd8337049e82fd2b9113f50f378570c26f468791cc4149dbf666879bdceb3)
(br 76
(k 4 5 0x1463991ee7113475eeab)
(br 139
(k 6 10 0x1051cefd0e6131559ce6689bdc5049155c0c6a8d523e3a1ee519bc9739e1a4a50d3548f7e9c410739ccdde0e73317651ced137ecdc103aba6687986a2488b08abbac76820e69723d830b)
(k 7 10 0xf740d0f4ec42dee1ab4f1227381a1f1d2061ccea9e91b3dd0343e524f676fd126434ab3b87747859a347b9faab1ee738e21df053cce79bafce61ee9b2ac738e221b072268ebde6ea31464791d4ece6c12dc4c5414460616f0343d070e6e77eaccdf33))))
(br 68
(br 90
(k 5 8 0x24423e232d2721e681db5aa8d27b1d222498733cd033dd1ebd07bca4d54766235622fd)
(k 7 12 0x17a791053f57a49d0f256f7276fd59b9c7392f1fb131ce55a1ef7598ab26c735f8bd4c49b905222b0bf566414b64c4f2e745931156445fb1323a445fa39d7b0517681afc2231d47a62f737ccc4c51a13b053dc39a8dce1e44591e26c8f39b9d7a147070e788bf4899131573339946f72b288957948a313e4796c73a9c0d7f171ce559570e73343d7e103572467a1c4918e90f17e812457a4c5fb09))
(br 56
(br 75
(k 6 9 0x2770d276fd21a0a39dd05fa8ec5c7b91d819033ce12bf0e643dee799452452781adc1cd2226840ce6918ea1a4edfab5)
(k 7 11 0xbf09d5fa7c7e8995ea8c11d84afce6910799ef0f3c8869bc879e5ce9309ed3d13819175190d3f451c75ee46c267053f4de55e12a30a337bddce28cfd3cc48e828e96e9385e9538ed44b78bc0c54e2e116664cc1cea7178ebdd7e0e647546ef17af309e97e2e9388ea4ebf5bc0c7e93d89a4e434bba5f3d8ebdd6a8f))
(k 6 11 0x8d1260f39b93a7345933414bf0e6f78e8bf84933266f32fe767713349e0a4cc6f2648b7b97e9b13639839bde6617f032aef78e8bf84a4e8f))))
(br 134
(br 132
(k 6 10 0xb520651d0447afc3c8e71de81afe825a9f44b92f44c27b1b48e82a373827681cf52b51a269712b51a3d6a71)
(br 136
(k 7 12 0x5b28c7b9e649e0e95937330f740e826f0ee45d3628e56146ef0a395c0cf7a0a5c998a33f4819ef334a828dde819ef414acfaab24e7b8514fb053dc9506f4da8d76e7051c6dde1471b4edee2544e9f606276f741e2e0f79ba549b93a7d99afc4ad1e0f73b88f5fa0f4109781cacfab5)
(k 7 11 0x2fd1d127544c24762e45c148b91a8e8378594587130cce0b311e628cab43d323bc87bde2e43c7baac4c6570511d4ecde16cfabf99ca49e85fccd237789716791a0a7706fb3afd078193306f26d470f7b8a32550504bd8cfabf0e22fd0f3ebde3a12e5597eef077266519f5560faa35fbde7741)))
(br 152
(br 132
(k 7 11 0x1faab25e4f89f3ceaabf1fae7252222ef39d7a222e77ead42f481bbcae2fd3e23efd26ebd73c147397e13a40caebf206445deab09d79c3c88b9cf217e55c1c3994655903103335fbbe821de73cf44f5cefd5a877cdc4cce33d09ec9dde89bf60a7d)
(br 136
(br 62
(k 7 9 0x44bf41cf3382bcc819ee3dd051eee7999033dd6b1320617b4f8297e1035fd05fa136972468db9c38a6ebf2ad4646c8f2cca797e44cdd6aef1413990f3dd154ce6e136bf4e85066651cdc8787399912b32755707)
(k 7 9 0x1050d559b9c5589f23a6f5f8f725b053f5cf3312f2069f5f92d73c5c3ddaa73a3a39c5f9ee917e97ab51057387b9de572be3de662ae0ee720ed59690f25c7bccc819ef418e82263ee71aa225cf33505fa95))
(k 7 10 0xa0b9c9ba34506064de0f1d22e3791650439d17339b899c76521466f22d1f0511e1cd2937894a351d39d161cf1b41e82fd103146f73cd7e25aa0c0cf755851c1dce2ae1e3dc5f91a55c1e3a20e46c8ce74d51d17e91a1f2917e919ce2fce7136ab83d05fa7d)))
(k 6 9 0x2fd052aee74a45f96a829ce811555f96a9109720ebf8ea0a282fd41481d2652414798f314639e6705b69f51d08b4cdce89bf62295)))))))
(br 77
(br 137
(br 123
(br 115
(k 5 7 0x44488a028c8809fe5699156949aa2a32950d3b51c5c8890d4c879285aad1)
(br 95
(k 6 10 0xbd0fa24b195eca42443abf49b93786cccf62aa9b9f49d26e8ca62aabf49bc34d311133496221426f8cc7425632328bd509298b81164a651e49ba84faf9)
(k 7 12 0x86933292529ea66f91113a827c45021253fc457a4a417b29858c57ca3b253463217b29474d187a5c45d0b8c92d267378893726e758e83ec6c4f43dc7667377c81226f276336123a267197cc6c3e51199cdd7a22268cddaaa110b9aa3a1431d21e7d102fd7c88bbf47f8887ec447ebe51d07f62a648e9f2879f582ab)))
(br 115
(k 7 10 0x122a2c04a2be482a024890145cd1202914b856c443cc0482b442853f093fc9c1427f8483a9fda25149123ea3922970ad849fdf31b15a142f92a694c057a057568c6f98da8c2b41e66240b15f24a60227a2335d94be48694d94c05324a494be50523250af612415a30f)
(br 121
(k 7 10 0x8ec4440be49ba47093443f911212206a7052f4d550892c44752044151984af52f2726274a4e4dd27688a9a1a345092f66e7f5093741d7ebb24e83a6e4353f253271f34721a8491d265a3372d9093442b5f2265a27914e8491d68902bf399053e47511923ae94eaf47ca052f0f)
(br 131
(k 7 11 0x1052f50910f8e93182c6446d7a204ab9a8ab88843cbb3ed1451cfb1b82c044cc2b902a3037ab4498debd99c65422ec4c440a866e559ab3314280c6e0a0e67d204bb040a864a80c6d7e2544257e55cc432855cc501829014c4f27d12b55b14559022b93d84a861ef9)
(k 6 10 0x28c3786f9b9771749c3f64eab06f2ac27884a045098268d64ff37998e94cc515d27f212749a2fd93c148897a2f4a7a13117e862c65f248d1128b0517a8287588bf64e97)))))
(br 142
(br 123
(br 153
(k 6 9 0x464c104c8d27d1d2bd37bc49b90d3c4d53789318a28d7a6f47a8422a6e0bb0d3a50a504f93a44c8ea2ec644782e8ff0d9fc458aab26a464f12e88cbf43ac34de4647891f2543622bf)
(br 121
(k 6 9 0x6f0f137cec3a50d78a641fd425f91941cdf4f26e1d61a9a8e943622458e743d3221b3b21a62cdd2b37d045097e78878cfe1f25)
(k 7 11 0x1e30b2649a8ab889313150d37d04446825fa1e78c9443d4243525788869aaa10def139cab959254c50d06f78ba443c91378fea18da4c23cfa1428cd1cd21e2434e98d90d3c676bf24a8ba841ccfa973a8f14c931495474dc63232435e23c4c182cac444f13e98262c2c26e7d2864a749412861a4c48b78cecdea3)))
(br 95
(k 7 11 0x11b0e61f47c9fb175dd0c9f93b52e2e8da8d23068aac739bd118d8f10de3c5113ac6d4649c1cda31751c3f50d8b9be661a29887574bf427e7f28d333ac3646ef11ba98236a17ca227551919435414948cc2647070f6434d13a957246e741d7656523444a79986912e5d0d21f47331af439ace9f9d442a7e1ef3)
(br 130
(k 7 10 0x498e937984435231be6e4c50d73bc455cea0fe2470b26ef3ab9d4ded10919f4d24e48507f93ba4378fea33aa8474a1a1bd2ac11821bc971f66228cef41d42284508de71146509963221ef351c31c8c50a4c354f19990f799bdd2bd)
(k 7 10 0x10d216879bc8891b7c8f15db9c859de919e6972227caac77837c6c1d48ba0e6f5ebbd421fc778ef3e9bc50838cf632bd738973bc236ef3f88dbbcfa4c5195eb9de2a3246558bb43ca70b72709f9d57a977884eaf4d527e1945b93bc428698af5e30f0378eb3f1e30f5ea5de622e91af4f12ac95a367e8f328e2291a5ddee9))))
(br 132
(br 81
(br 115
(k 7 10 0x20286a144ed2346d3f3e9bc3be36919fc869233eafc1e54e55487c1c793789bc2c94c6c80c8cfead20a48de226281568409963248d1f2468f10b48d1f32ca483a1e8f95752e46f1808919a43f9d46f27683a0542bd)
(k 7 9 0x5ebc4fd20a102bd78a9c1d4809d2815e862cfdfa9721e8c89bcce0b170ea40a5246e222f6161d481047a857a40ccc998bbbc0df414097e54c9910220262d05e2bd91a2217abf06f5e8ad40a84314ba4c4c55ebc5f307))
(br 95
(k 6 8 0x496770724e8db9c88843503290732062f0577ccc4049f5e83faf5cf2307b5e923408bd17b07998e713340c1d761749f0e94e9253ea1a810a1928818caf61ef3)
(br 130
(k 7 10 0x45d273f4f302ecccfd9b837cce2e13a2ecccfd93bbc3f9197eb9c3bce7133779f6628c899bbd1150837ccc0b73393bcc5092f0b13d78c3dd2bd07348e3e24f197991b47dce0176a33779c9c204de50ccddead)
(k 7 10 0x177454ccfd222ef1fae71f213240c8c7356c3c3c6167390b39e6a43c4cb9cf19484ce1f077ccf43c6222323f4819194248d0f24653a4e5b25de2bd858f1246972322f5e32714514d59662f15ec3de6e9))))
(br 147
(br 130
(br 153
(k 7 11 0x3a50d16c74a226885d6093144421f313094e8127d5a7903ac3474a75761a27f0f649bdd5a1023ccd28b184749e27d5ea84a995340883d4c83c8cd21df234f88c8611f61af73dafc1f60e44478a521f6230d465eeab)
(k 7 12 0xef91a5c3a4ef5e9fa7303c662f334883c8cf34f9fc0e439a06a6a19313a5e741040c650120307a9a860bd809aa2035d4fc1e4613b193a4a1304286621c4a11963247dd2bd79a2c4c4ba408f70ba409ce8691839a041cdcf4348caf1705d2d82e96e16119329cc74a329779a9c1e47f24c39cfaab2e8f30ae78c8cab1e2933490d15ca1bc4ead1))
(br 123
(k 7 10 0xe742c559ce93232738bf39e234322a39e2244632f32223c6161aaa12ace74985ec64e72331714245d2e5fc468639ca11a29779a445f9ce4991125288afc4043a97a40c662ee7a19e6fd09d435378890b07f3e89e2f51711788f14648b89f11559291173d90d34c457f33)
(k 7 11 0x404315fa809e32910f39c87c8e0248d0b78a64d505b4d443d3329446027789935499c460f4b0e73c53220e7ec64f16a8e7246ef20eb39ce1d52ef3085cce1af188a54246bd8088caf5117e90d202bd445de202bd2d6506471183afc5f8d5919238885ea5c5ec3c8897af1858285193c57b0f0bd509454b83fa66bd78c45e6e9)))
(br 123
(br 106
(k 5 7 0x1d5a3053c445c34b454226ea139c8b9a30537ab4ab)
(br 124
(k 6 8 0x1252557e464793c58a5d05d4a845c6cea1569bc6455c6d8afd1563c89ac3de245d0f46cf1063b19e7075f9f4949261fc79409194944ce332946cdead)
(br 136
(k 7 10 0x9328c6926e55a1a3150224ca33ad04738aba094139d261ce4dd3ba09d5471b0d13488117e75a09ce24a68a761e1cec58bd0c504a0cdc92ca61ef32520f70d43cf226f0d20475509374343eca4506763ea048d8574e81e4a7411ee1a755f81d45d3d8d3650a6b147d3482ba84533ad055733)
(k 6 9 0x2325061ef339c46e0286899c35018787d0fb0f788ad8cca43461e21f4113543de286b465614687d0e2e1fa2053a56c6451cf63a9020a12fda34734c366705))))
(br 121
(br 135
(k 7 11 0x25d3a276cf113e40ea7320e2ba762220e789f5f21432513a86a9c3e4b63c4e67d40925464448fb450faf15eafc1e27322ed61f478dae82999334dc2f54d99bc60e13394b061a3f4ad1432e8eb0d68c142e87ca0a7d4084b86fa39cd7a2fcbd4e891af5e2e9)
(k 6 9 0x3457f111052233f738a2c1482bf4868d582d5e462c70524abf83aec748508debd0f2508debb26e246a10fa3a9bc1d61a4e9e60e7f8283ac151141c17675444bd839fd7f33))
(br 115
(k 7 10 0x1013f456ca48b94387be488a027c9fa3c4f92b61f4b03abf6226a8bb2870f46df2951431fb235d90d17af92a622e46fd8dafc47ca1c5d7687c148da1a6a9e245c7cc6c88c348dbc57e43455d3d11e0e7d0de3eaec538f94047cc5c318f9a9c1cdead40822b1b48e0e18c8b87bc4568ef4fca72368b45ce319083a064643e521172378c057aa3)
(br 131
(k 7 13 0x7ec8c1bd41788a348d7ebd35452d4687a67110236569ccf30f0bd87bc48dafec6a985fa1e8146c2e97af1518932b48115a51a845d87d174f2f10f2ab99be454d0d06fa0bc5469183a8f6f1116d515af90812757e27542142ad2adf22d71f2b2176d71578d54569e48f87f0deb5a2e3254cd591bf4b59263c4d591aee6705)
(k 6 9 0x46d0143517028e36975e8d517a6aa5dfa86c8c8dac623697518244a38bc6e47110d145d469185ec8d4709f919dc918bd508bd354de1cc815fc5e6705)))))))))
(br 72
(br 137
(br 85
(br 95
(k 6 8 0x32c043f5a28d10945e067bca440cf737837a0f0368c742067b9bd2a3ec44255fa46911011ce74b7bc94faf9)
(k 7 11 0x4648c9a28d44607271a28ea2246c6b7c84a8faf933c1c87b9c88a3a3e51199833896f9444fa4cbdc474d568a2207d2560f3120f197c9611073ea0432a65293e48390739e5a7ec46025343791e5b05b378ff0710920335444e63551e0bb2925b113fc9c8891193a5e062241bd1331444133294767b1908d949f288c05eeb5))
(br 106
(k 6 8 0x1f2ad1f2518f726228e6ef95ea844450956b9c43df20fed179888ab4d115a689fdee3e488c0c444fef7478f92127cd154eb5)
(br 64
(k 7 11 0x1073dc8099d464654ead053e0274cb480a226524a53c658a970889f48caf58a21f01424f92664cbdca70809f4ce1f4dea356b9c7e93d3f6021f297a06a725cfa444fd6287ca02e707fb1a9af72363e61e81a9d5ab5083c95f28c87b9f2a3569310cb1f23e02bf)
(br 71
(k 7 10 0x2fd195a873b14d3110fd1f45d5abe48ca3a315ce07bcf6322173d809756a9925a264799be322123dcdf195f8f94043dcde46cf74cc65ce0f7091ce818557b9bd4249c80b9c52d2792888c9e32f322252d192fc9e96180a525b8b86f1752f031f24049bc44fe0ba2a9ec638cbdd6abd)
(br 57
(br 95
(k 6 8 0x81a32751a280a345a8de84a02bd28e1f48d9a83e9d4963d889254ad27a5564a989f4def9073c6d373a8f711)
(br 90
(k 6 11 0x2071d129819e7190ad4c97b092520bb299ac0480a323cd5af924e739e64a60711101465f25151b40e22a70d18e9039490339e2240c56c3d1b7cacc7c9017384f1ac464ad87ca5e693)
(k 7 11 0x4a51956a8c20e7bb466a4d494b461eb323a425f2798406520f685b149988c9c68bce5a1a329293110a9bcd0ba1a6417532f9085ab532c524e79af632970a7888889f5321197c893d16227526468a35660993ba5d7ae7)))
(br 50
(k 7 12 0xf78c8879ef194ccd41464cbde323ddd31d2665184c93ef34b8997bc444f919539ee2d499a349f3f86b1bd46056d4632f34bbe43a63a143153a45fc947e89956c648cc05f22d450c044769e24e66f71eee788c6c7393e1cead1ef1d3484cd5a937c8a32d4568f942cc53ea5d32206858b637a469710f799ee932027ba06a310f3f9197c87f1de06464d17bacc3dd0337afd1b29)
(k 5 8 0x16719222a108d3e54e1193b8cef749ad44448887d7c9bd46bf0a72d45ec65f2e7)))))))
(br 147
(br 116
(k 6 10 0x1328f8ebcc42ce648c7bc753242d02c53542de3a6aa844c87d889aa04ca5cba25c65216d13aade3af107385937465e643c3fc2c85c6c1fe2a80bc5668d1237e92388899c4499c75eebf)
(br 123
(br 140
(k 7 11 0x1e68d0b2a828f1c53779839a3e2ebd04ba655a16eb316e1fd66ad4688b12e99206b55e88d2671716eb506546a2dfb290ab8196611a5a956b32e92628441d56b35bc744b91d3cd33478bd13347bf478c74e20a15ad17330bd45bce6e39cb51e255c74558559d56afd2b56711)
(k 7 12 0x1ce99142d50bfa0a6e6abf44dd421e659cdc56b556a1f45aa255640d33267375f849a8446d26b5166ab206bf778d52d4bf1325a833accfaab83c442ae8212d8dad4bf10759aae221661671b3fa06b5166ab0811a48d81afe524a5151671173c045996e47a6e7391147480af57e05d494fe8d20e85a0480a0ebd0b32ae0e2ce4b113e9014c879c1d0b24b1d24b115a8d5083a167f59a35a2f1))
(br 95
(k 7 11 0xfd2123dbbd07129206022ac80a2e0e3448088cc75297ea228b2addf23111287197ea024460e2f47ea13290ab68a0e84c743d95711779cc11701466462b4134ad40c04f19a891c2491c64f15e8405e26923278a7c1cc6b80a9a8d046a2c652b6028ca06521562de4af10f11e2ab2ea46234789d48f9cd6ed10ea1acba38c663a1a47515692d362303)
(br 74
(k 6 10 0xab5b8751033f566ab12e838b34f606b78c8559748592546606b778c7455868c0d0778b54508f123d6a4b8972ccea1424bc0c3abccd53c56e10733acc85ace97c0c83d2d5711)
(br 151
(br 46
(k 7 10 0x5ac44d106a91eb584bcc345564256b070e715ab588a12ef20e9288f2dda2f10bd798f359c6483840ad48d3c60620691a5c91966ab3c61629f0b2164b53d879e30311a5ad6ab39490716ab32b62210347bc453de297091c2d0347ad57b01)
(k 6 10 0x56a1711212f33c459c64264fa569292cd1a3c57a21e5585ec452f032cc23d2f2385c04475e280901226223c61216abd38966ef0b5408b56a8b35593d5347d2341f53e45af5e307))
(k 6 9 0x84956932cd23101132a09aaf191c1c2cc55c8e0225cab20f232cde30b1aa2165b5a91d16de210185bc61e4a45abc4d55ac405e30b4b8b5424d129b17119a3c744d6030b558f1345352164703))))))
(br 132
(br 95
(k 7 11 0xa115a0fb251e678ba4ad2ec4415707519e605b9164a7d23ead81be444440cf39aa523c5f3253a4fa07387bcd0313ba09f273a8d5a810ad1f6067992322e2dec70325e9b9378cbcd1e39d070ef0e79dc1cfaa31428c94d80c0c8cbcde24644ee36ef09bad64a8cbcc4662e203413c5195bc0ce6bd)
(br 116
(k 5 8 0x1428c9e31d07551919399420fab75587d03989a755bc75e30b04dd195bc75e2f3)
(br 81
(k 6 11 0x49432c04203415e95b030811ce030f0ad23d7b1911d3a9f24797aa12ac628a11de859f5371420df2b3ea5c1bcfa50c1d7af108c9ccea1e20def1839f4a15e8252809951937a055ae7)
(k 7 11 0x59bc63b1b41c8ec3c21ea727e3c50fb1a5cab3982ae6b0f59c2c47c408e71742ca0c756a41d175591f3e49fa3f1d23f0b78c0c5a8732ac88bc499204fa12653ad41e685995194c9aa9756847a8447ad4858ad81891c951979a5d7a07324d2e650e75ec64202973e84b9c56ef10735b8d5204809cd4e16e7f25c8f9cd5a0e6b72ac91a0679a5cfa4cc7339c39bbc68bcc92a7a68a030347ad4bb2f))))
(br 116
(k 7 11 0xab236bf2671927e999564dd238da3408f1ccf192cfd33888972b2d12dc5b9cc53932688755f83467e755bbc4d587bcc2dc3f69e9791a322ac2dec268a34399aaf3878d129c1cc993461e08d689fe66b778c2c519262651e2dce66a839cdd1a2dd4258c8cccc23d32b355899cdc3987346c6c28e4a28e2e1fa7344666ab5f85ba2c4fc3ad2e23250de2dd1f33265e2f7)
(br 123
(br 140
(k 7 10 0x5a966f12ac85a668f037af4e71532ead51e0e75991f337897c2347f5984696eb3948b0a2244488954debd166b747851916a116e4f44d5ea3c859ac46acde240c5bc2c4945d3facd574f09598826af51e132ab0ba1756e8d5998a73)
(k 7 9 0x8594f8dd0485a76399673713b53d566ac1c5fa1e1f4bf21e895590f6a89ad2d3f10b47cce6f251565a88f2fca114298a22ab22228cf35f832912b35a91150cde4af91332251e3e9662d533156378bf5bc0e6224c9e912b311294ccc2ccb7b1a96f313f52d3344c449aa2258ca15bc0e4af1))
(br 95
(br 129
(k 7 11 0x96cc44a6622ad43250ab9888f2ae4b110de258735b8b7778951f43ecd43a92ab79887d0ab54c29ce71f3acd5110bab792bc42f93fa791747917558889d4951c4e7191631cd6e232b714139c6cac9310e71f5bbc441cce58c989fc735baacea4a41f53147d6e7324658c735baad1ad1)
(k 6 9 0x51c649893348e32fd039b4636ef11b0fd379a2ab51898854d1b794c5a31b39c1c0479e239c967f114b894b4416f639282d9d45b975a2f114e5b8b7689ce1ef3))
(br 81
(k 6 11 0x3e4d110f45d334edf248dfb1911978c2c559ce68a324451934616ef0974962214ea7cf525789a217a8f17af12ac53a2e738cc0c378e68d95707)
(br 74
(k 6 8 0x25c3991eb50e741d6a39ceab30e73bd07399234b89781aac267197892342cb377a0e43c9721687bc5e63c5191564bd676ab44928ab7c8a0cf49ec95e21ec630fe4b68d8e06b7)
(k 7 11 0x46c59c3cef41c2d5a206f25d7a2ea3c2e9ccab8c8d11dc1615ac7d25346c6970ea4ca9de3031f283826f252cda23c4629ce330f799314942d60e92c449893d4a64af134411e948e3315a8b7788558b7a48b794ad4584e2f168976072f)))))))))
(br 132
(br 57
(br 135
(br 121
(k 7 11 0xf28116a3c92f829d2890bd3c86b41486a056a8b1194355a9920a2643ca2dd2b703bba43b95b0db3919224ad1de262d51313a869e60e930bd899d229719296e94589924a8c94b4ddd2bd3ba5c5e9022041a4fe50502b74e824aada76f1409dd2ebf)
(k 7 11 0x4451d0792fd160ea7d1e33d44898a253d5688922c992ac288fd389e29362be43f4409f6626884ccf602276a386889465015e8d14644f66a3793251ced661f50d202bd13a4cace26e718a8f880a65660b7809e2993582654e5b92e265670197a0a3453d46440c942b5024c8f125d7b0151881224204f2598795b8b74dd569d16e13ab32323badde29913fb1a5dd30b))
(br 90
(br 129
(br 75
(k 7 11 0x494c5404478fa62cf48697a4050da091d17a4cbc44c8eb419e9ad132a61d525a7886a03419c91747c5397a86901436832fa287c9193ad067ea307d40afc5b4fa9ea326895b0523292913466ca4bd13949179e92922f35808a3174812de3f4b)
(k 6 9 0x57103070ea2b50252d055ea9c20aa72e8929f501222895e82e9c42f67a809e56e8f20a9792fa5880a1b2f5f829d415b9635357abf93a2c9e8c58e832c057a3c48396f418695a99))
(br 121
(k 6 8 0x44c24e0e73cbc89840c94c597d2c4944a52f0d97a273f0e7979198297f3323241c78c951997847c660a15a8115b113462727)
(br 133
(k 6 10 0x10520b271113a880bf47d40a8c5e8b756a6423268a7a5d23268c14f64c9194057a8f13f9e878cf4d64660a20327898babbc20501a2892a034f47eeb5358ca0a3280cfd4697)
(br 119
(k 6 8 0xe797d8d3f11f88d2c4448124e8217e9724d7b271ce4c4e75e9413c4d1282225e268cf63a22447d46c5596231b1ce263175e88b9ce1a2e749a8cbf8e856a4e0b33)
(k 7 11 0x78be5111353e4fa3e5fa8107e9e47c8f9b1aa65da597e8b101314ba8695a9923a236a3a093d7887cbf51d15a68d3696931018b825ca33e8fd44a063e47cbf93844513311130712683b466617a0ea7d17efd2f513313449ec36360bb3d27a7d2624d602bd43626e7)))))
(br 81
(k 7 13 0x1174dc0991d48174cce6ef12ac9fa5c55878c74448eb112a69fac70b4b9338bbbc569562f4815f8bd20497bc4bf53878b14ad20a404a2c7de24751726a40c2e32bd4bc0c7c87ca22c555846caa8c7253ebe5e3071013448dc350a1197ea24ea222789d4829e2811e24a602993e8f14644a4ca78c057ae7)
(br 126
(k 6 10 0x3cc3a66e1d31b49dde52d1383aac24f417488f6886885ba3c978cc9de61265b8df3377c1408b5bccdde79afca588fcc424c8199a37198285eccd7ee7)
(br 153
(br 95
(k 5 7 0xab4e9742dd3a691161cf3b0fef31d2ab4ea0415ed6465ce779e6bd)
(k 7 11 0x40ba4d115a4648ca9d7a13b195bc0c0cabd2b632f312615b413456eef05d11ebd748ef44888a24fa24d5a6f0a0a0a9d81aac4785ba3cb65585ec650d1f33d23e7985d1f488a760e77d2cf20b749e9aef829272dc6f0774eaac265665391e23c40a756f3705b938812de6ef308fac9274989d2f56eef74bc4415023e481788bd111829f66207182a745386f1751ebd8c9a2e7))
(br 162
(k 7 12 0x1ce97bcc23a2c71d78a32e98587390d78cbde689cfc79a163cc47c2d077897e1c41c5164c926651164c9f5cebb10739d322aca7448e747874c14e70d674955506c6ef4b8651d341464bf1d30520a5fb9cff1b21a05697b17a59e5138c892cfc1c56e2dcbd4bcbde21571729cb727a8c9a212f47ea25d0bab756a5e0a1742dd3a6915a23286a74ada094e81056d0456c14f198a4a8caf57f03)
(k 7 12 0x2072f3a49ba4f051078d85bcbe060d13a56e5b2ae4ef1176e71035e91b44cf316f034eafc738e71d30b44e7e1194b9e2ef39cbf1e2829d30b20b130e97891373bce4e227190ab25cba23c2f52e559ae4ef113197856a5e4f0508113ab7978971194eade7e2045053ab716ebd93afe078d)))))))
(br 137
(br 130
(k 7 12 0x4eab4e907e974690e94b976bd4793d3f5564ecc4749591ce6f8d93a214e955a842fc948a31fe6e654f8fd15c754b89755b449396d2f60625c7f28d3373c4451a6613333a7ca35689cd467a4bd273cc87946e7989d281)
(k 7 11 0x2f4f90e79ac04d11565f9cf112024cca343d0210f28d7e819a8ab20683afce7888ab08156b9c878814b840a260ebf7cd54739562adf243c91a6b014453225c8f4457a7921e42ce75187510751a06221d51b21e3f946ab21e2fd46817c9111ce9aa231b12e815ea8455842ccea34097a22275222bd222ab26a7ca052e13d9aa527ca045262280af51eb5))
(br 81
(br 157
(k 7 10 0x80c3d370675a925283014ba049baacf11111bcca2d4bf11c671bd020f9378ff375594113ebd0b1c96bb1117a47d25aebe5e30713e3a84f4083acd5011330d3f90d1353abc4ab0e247e168133894c0442932f109621a04dee7)
(br 167
(k 7 13 0xbd4748d95678c144957a8891f829258ea5c82a3aa7246409232ae031711d05b78cbc949373c4ab888f12ae3b2b050d04f18e9154a4ab88c6d2e4a5371328114b4baae2eef09791a0a25e6e478b525d022029720a81c5d5678c2c2056a475115589aaf43164699c45e30720e19c949bd1f25301858fd41c50440cd5e294c0646e7)
(br 177
(k 6 9 0x454789431d11554657110d10f155cae3a1159bc6e22971e24ad2f0b1e2858449a2f191888a1a77c6d0b21a3c6032325b9c37a22406462b2f91455ec8c44a6649647117890307)
(k 7 10 0x25e3c616a71425589abc5f2888ab17af191c1c416068790f8da164151e0639a94b4ce23077884cc5c4cc1d562233720a78d5c3c5374bc6c23e66e715b8da6e4790f39d055550278c2c2ae2e0b741414959418fa5ef14bc0c9777))))
(br 129
(br 130
(k 7 11 0x97156b70ab9ec9c9996a2da3a688bf2dc4592eb53881a28f2756f57428a727c4ea5d5b1f0459748119eae1550de568fddc388ba56d5c3c6568fad52e4a44a6af2b25211e37a2cbd335b8ad3442ae23311e297cf64eef)
(br 95
(k 6 9 0x165b69254e8b71a278942ab8e9a424a972b91e5592578be425c2fa2d6a4445deab291e283be42b6629ea1b412da0445911504a12288123d412d85ae529acc5e2bd)
(k 7 13 0x9711e4052e22c94a0297a5ad424e8b5a9560bd93a3cb62025b1fc8091d4a67ab54bbc4509564a425cab8e9f28590b9396c9fa4e7f0bd4b8fe09798a02bd2dcbde208191a968b1567885d2f6524a67a975a9ac16a78bbc4ec1cd23c5f243486c8c3e67af14c89ead49890b9ebc57a79)))
(br 121
(br 147
(k 6 8 0xf18aaca949a43c60e3c64b2f15a17475688d195888902ef3c663050bd266815092b2673782825ccb378789792b3faf5e2e9)
(k 7 12 0x16ee916f052fc5e8e7979d282a2c858174692057e5b95a762f4810992061a92cbc9b915515e21fd4591ba6c62d492cee969726e3c53774840a0a13ea8d153374cdce79194525247ad4495e27708186b9e5e1e25acbc4f902bf83aec5b9374bd2e4dc97c1c445293293a3a4bf78c942fe3a3c5330d1663f84fe5f25435374b92ec62fd2f4342dcfe45ba6770f))
(br 89
(k 5 7 0x1f2a10ea8b26410f9ec1df21e280c3d327923e7393349ddf05)
(k 7 11 0x2d4f11d293977051e3070f92e8bb82b9c1d2f14c89d5b8771bc6755877c14bf4f90f222bf1e22057e3c4812de0aef222262f12e8bf40b9d1623c83aac4f97e41d567f17e1e31d414817782e8d23dafdce8b21ccc2f60212f1f82878af43c9429f2dc3f9fabb2ac1fd4543d7a7ea5dd21e29f2ac27c27d7a4caede32f2fe0e2f480cbc98afdcf23)))))))
(br 136
(br 115
(k 6 9 0x5b2d47c92d80a8c5991e1d52e0ea975a85a9d4993fc9c5a875689f31b0299435da483acb662166559d6da23a1135faecc5f3330f647898a9273558ab3f8ab23c975a850a5a75264998759699546f7)
(br 130
(k 6 10 0xa8cbd1753cd112b348f64f96d4365f49095274f611e691ec345664eaaeca434ab9793f331763464ef317693a6707)
(br 90
(k 6 10 0xa323681a9cab14e51a043cd0353af429ce652c6f55a542fd76558bb3150240cf74057a8f0f6349478e9ee475e67c8813891d23af79b8939eec524e7bd261697)
(k 7 13 0x4fe8a7ebcc514a34ca3a4a58a49de67b9513de6e3f5013dd2585cb44ba365e8a3408f3918f314699bde6ea11467ea0e29e23a651e4a199bde6e49d1725e93acc59c1cf70d17e9ef0b96aac29699c5d071422f6aa71081aaa76061a33f13ebb798479c468a673715640a75eebf))))
(br 124
(br 64
(k 7 10 0xbf156730ab2d4e62db9c8287316d7f0307355bdc3393e16a7353c3c2feaa131a2dad5d878c57e8c55aa5c4c5252633310137c1d6a20f0543c3794f370de4cccee756931494135a8d766251e4a45d259ec1d7ea3)
(br 154
(k 7 10 0x87c147e95a92a34565615155146ad44ba0a585ce23d7e711292baab878ab23d6b0117e1747527a994b88f0ea9727a9ba6556495013a43a5014b9751ac11ee4b9462347512e16d0f5393e578d88796c7f28c73ccd56a1)
(br 163
(k 6 11 0x4042fe4a0a37397ec128b019489ea866e651322f495829ce5a8c11c54641438c3c2366280b9d66132f34b84b9c4c112a4b91b315f9cc98a02263038288ebdd7e3dc98ccdce8f)
(k 7 11 0x13320b033dc949570f12e13181c147bafd1e711ee4a61f010a39993355a844150f948c14068a20b0311a5ac3c4a91a20aa5c0d0f4b9cc416068f9897423cab1ce5596a46acc7e96a08f2e9e6673717a1573382847af56a2b4f75451a41989251e48d6083dce78a86f2bc6c37aad4359))))
(br 128
(k 7 11 0x28d1ee711f2321e73932146e72d4919ce8d2651e53cd141c598e4a2a1e99558a348c3dd46e743c46a5e5e487d853973a16b540cd4939ee4ba460922ea356a2d4a30fe2f56b27146f7738bd14e525a28d12d6891bae8ab29ed69987ca42d49ad164e28d2726a978abb5c3dce2349cc6c8d88587946ab2368797653c4fd1c52e735351a060f05)
(br 116
(k 5 9 0x11b2321ef326a4b460a3460aac234751bd4655a863af70a14c5124dd45a88813457705)
(br 104
(br 130
(k 7 11 0xa325c9f11ab3069565fb3710a4b9277384bc3de70d1032e947297077eaac839ce2667f1fabb0dea325c5192e739b94741c4d53ee78d89aa065d09acce0e9b86f4d68efd55d244f8ad4b85f9569f2e8e70b3a3c0d0f12e25cf695ab51b29)
(k 6 9 0xe65590b32897072ab3dbf41ce87c34ca25cf33de5a07f2e8def728e51e1f0346ca4216651ed1a14b55c5d0721e9712e21a97142ab4a61f478187f27c469425aaec9f95987a5de71d))
(k 7 13 0x48d3156440a627ecd446a6e969ce25a460d2970eabf2ac91cb434956a10ab879ce7ba2e99a6e2b3332ea468d98c7425c519254bc3d32408975e88a96b869748148d1a25c53c3de609291499cdd1abf04c51aaac5546e71325ad2546c3def29))))))))))))))
(br 96
(br 85
(br 122
(br 124
(k 7 10 0xda568fa7f99c4c52c26696c5518a315a3ecd451b166707096c5e2a1b52d26e969f55e22a79102e911e45cfa2448156a8e670b0b51f499629361227d1223eab62a24d4318a4d9d33307d9994f13136c34287f31461c2d2f0f14e1f60e45c9ea6b0f22f2d859430ad99a5b178c89ea3a1f66b0f2669ac658b03)
(br 136
(br 123
(k 7 10 0x1f4990fb4112226d4a1e532830f12d63a14a9b3f6829322ea30a54d9323bd12c30e625eef25ea798ec60593ecbc635189922a7d225870b27618649cfae79a8992d4c39b89126473a3ab513625d12c3a5c4c1f489938a09f6727893110d39c662e13662a33390c54c9367318a4dbc4ef33)
(k 7 10 0x226132c523aaf83861c5c2fc1ce70735189b91a5ddf4b0a39b878cd49b0fa86c2cc58391727c8a9e23c66a7f73ccc7897e909212fe660fae789885c4c52afd361124c8c54bb9c1f5321cd2eefa5c9c49dce618318993f98b1d0fe4bab65e2b6421f57e079568fa1f533153c461a5d470f))
(br 142
(br 76
(k 6 11 0xda8acb4819474112728e0e28e16156067bce444c84a193d8192728e1639c1fcfa36a3deef11ce8991e23d131925a5a873976421d4819ce8997632c5)
(k 7 11 0x7ba1ee92447e98a18cc53a65a12e7ba07598c94378a2428218ce9789f62a1ef416292231481bc51218a9324441d0f3dd263f4de895a9a40819ef419c98c7ba6cb24e423e730b3f47ba6cd21b423cb2758c93343c11c6326cde2158627b413ebddd2a5))
(br 82
(k 7 11 0x3f49b49c938c34c5197ec0c0eb2f0eb414bbbc3be820f728e42ef4c87ba6c7bbbcfdac9414d4a0bf5d20da8f4bc7e95ac315b3521a1e46d1d5fb418cc5c7b893c3cacc5c8bc65fa28c4551939c9ddee725e9389951a920fb0f49d3514d4ccb6022831515e8188f51cb43de830d9c9573dc9690325d5b430da8f436323dd3348d0f0859993348dfb41465d30b)
(br 76
(k 7 10 0x754f487a0677a1645d0f0eb0b3165a26c2cc2c3f9ee1bc3fc8d46ef3162a7d09b3bd0b9e8859de7d8a8a343cf762c348792d48e1626cef42e020598abc495a4642e5b012e91786d3483a06405198b9192ce44e872d859214658a41c47c0c238b240d1f170d63c893cb6261e2f747c2cda1133f8af070af83a4f0345c3c67a28d1396c2cfb35)
(k 5 9 0xc33446d3f4ad027c5c49cdae7909e28907d39e0e25ae789a1739039a24818e6c556c643f616e9))))))
(br 97
(br 123
(br 116
(k 6 10 0x11d09785a2a8ca4442cfe475223e5368509b098bf6528ed2cee46478a244762678a32a09de6a0fa9ac2c8c937466168987d86ca5028d08ea829a9333f6968d3b93d0d30b435362349b13385a0e32a5)
(br 134
(k 5 7 0x10a216593ea5c3b50a4091952a6c2b49b34a328d08c9dd4a445293291107f3bca4fa99)
(br 62
(k 7 11 0x8d3b88d338fead0ed94844c74ed4a5112d8ed4466f3122a07f9dcdc9dcc622ef1134c91d3e5352527c914964747ea16f9379291fa85be5022449b2244d8fe3b9de9988846a668da265b0f989903789143be233776c947788d253131fb1b2d89abe48b01)
(k 7 12 0x13535a340fe36965323f49b4886b46c0488a3a76a320db4d80890a3b131da46c945651b1911b01358829751d09b899deed236628920646a028c84891b13089bf52742d2246c94486263e448bb64a59b38939fa9126c8d07f0fe9b2cc4c81bbc4d9054d51a2354a49d032224cdf25926a94a227c93d2319aa813cf2fd20a9b0ee8d05daca5287c6662ad))))
(br 119
(k 6 9 0x485194045365e466430d09b568d12b51a1952b4c54344c149088d7e89986a0a7301f4892f94547d2e2ea309896c2da33573ba4f03)
(br 129
(br 140
(k 5 8 0x52a0486a641ae7a911fa28d6a414a352a3c3a9312ea24449312633d14f1348ab482a168d)
(k 7 15 0x1251230111348ab444d05539014162e8910589a4a4a43ea661a2269120a8f224c7272528ea0a07d8ea0ad189816e6a890ce3bab4d198823b514a4ed4b9238b9179aa8c9aa4e6b92876a53470ef2f45d2721e8b91749eb29785b43e273580887a5e9751c80a5289a0b2786a344a445e6a43e62939e6024a61a41468935808ed416627915af989bf428d1e4bc2251db3a9ea39292f27b2753e0227a82c9e1b0b))
(br 115
(k 7 9 0xd106b46c648991328d5a22aad8cbe41fd279888d5689aa4e892669489795a35a2294ad24e8da363305146568ad8cbf4448630b6974688d252fd8b88991444c864e50c48d2c632ce959fc59cd63ea361f01)
(k 7 12 0xd149494c3451a321231944ca356be433946236324fc4cc9e1af122e0fa978781748f0e66b468f14b5333512d4c92d2ec441323cd9e5aa50892b48dac88d23d4b0593c0428c97448f9204fa0978ebc445e3699c150a4dc408328faaf9ac5c9a902974688ba46fd11e2ae634690a4bc154ae9)))))
(br 87
(br 123
(br 62
(k 7 10 0x3149b2044ad13a798c299dc51839d2c86ce66623499a52205f30f8996c9592989885998a313551cad037890324e8e9f3071fb0d21e3162ee9a091453d0d256a7ba4146593e4c707a090723a9a9025054f31cade30b1119991d3e62610252ddb13a9886d4ce91d27cc4cc623b330e98e9f3133b852ba42e94b1d10b7495186ca48aa3a40be65737)
(k 7 10 0x4688d20c899de2f0d1362d5225290d4c91b011f28e87752840a0c44e2e7746ba41f276a6d0a45c40a0c40e2e4d63a771137cbb51ac520a233172e911414da12e4d64eb545dfa22e9aba51a132828e9469313156b592624658a74c5e3a41c62898a43539bc4dda8908e91b172666a1d50d0c24c9b622528752947ca0a819b44c94b0d0ea3683ad649a52c74de435070768bccc93c0c8e921a98637cc4ddaa1))
(br 129
(k 7 11 0x1a24cc344354d938b562a1623a689db4721e8ea4f4d14f93c2e7a6b18a235423e912234689128cc5c2248b0798a8c23450c9e1a45d278cc144292218aed4483e9122d58a97068ca61e344a11fa8982d1c1f4895a9fb27b18ed3e43e9129398b290f93e8993e5422358a4c5014a51335228c5062ca61e82d1c2354262c5c43d422532d2630544c9e9b13)
(br 131
(k 7 11 0x121090c2d4ba982666a9f1193153e31d2e466b0ca6883b4ea36a0c8526676a35421da68a843f6673144c142a6739390513eed085508faf999882a34235320e69b3152744bb4508fa62be697131014345934506244830c676a354222a789a42051b39216990c5a58e678be4fa31476ce47325685bc512a3)
(k 7 11 0x49e530d314d1146446268922611b1944d4211b190b51f5339bc4d8af910d97946f110f8b88894a6b22252c4ca7c8e4f0123250e0228689688698691734543050fa44d4f4b8509126f3447d9b8f9235051fa89a04345063ea962ee9))))
(br 82
(br 116
(k 7 9 0x82a6d37122a710b0f0d11f66e20a89a3e2ea30738b87d89a5c45d463f52eef0734d91e4cd133b8fd4cc8c8ef3f677171370b0758ca662167e9d6831d378a0933879379da27292270b1354685b4d9fa4dd4185c74faf7)
(br 104
(k 7 10 0x10b49c8da4f1920eed097468a38583ea8d0f25e261cc46b9c27b2d414e70b93c045f88d908bf485074164e48d2107393c152e22b0751bbc50e5216c452363241c51a5dde08ba0c8f85c648ca363a2362620c671227310535a5e4f03)
(br 128
(k 7 12 0x21e3b47d4690743ce77e8a17790f4d9e426cef8b9a425c912d43ea8dde3dd0f4d9642474b77a1641c45dde978d8b5217178784662f0b5189911ab51fa77c5def3b05ac0e5e4f4ad8c9fa4d8b5123170f2ed46896a329785c4c5a9fa1f48b9e49912253ca45f9394a4f2ed2286713276a143b4b2509e43495a2c9ce4221e27b5982c5c47ad422294c4e5a0e75382a9e1727)
(br 80
(k 6 9 0x10f08d8689cc364e23c8d89927234ef9886f23c4ca0c8d8cc0c90921077bb4f331ac8a0c353240d3308bccd3693c3433c4e7223a6f08f36a6632f7)
(br 86
(k 7 10 0x273071da4862e838fd4852e7bbbca49391db49398832921f6527325dde29ced1db391da9990b53ca61b272423b69211b0322e3ebde7240cf794c4c49cfd1da8d819051da8d2528b879235db137b843cc30521e20dee3b4e6519e476d2499a421ee9b2d8ed51ce60f3109777a061cefd07730bdd03998fd3bc4ce6289bdc46c0e2e10b48c0d4f19)
(k 7 10 0x49c41d192fe4f0311e5f88f85876c1424e77414d91d2a3278cbdc519212d64e484f7242979dbbc26dee7e83cbb451cdc4551a3dd365b83915252fd22a28e0e24f4146d077ecddde28c88a52fd11b0326281a4e4f52e51bbc22226d2776cdc4d899a6e77419c89da26771de46afd2b0f29b94bde1a7d))))))
(br 77
(br 123
(br 137
(k 7 9 0x2171111af911b1d10b409197c8971026146c949488d8e85d888572fdf27d1113491a7c9010b67d0b6a1a58f92167ca048ea36331714286959628f9444fa3e61e23ac58ca64469427c83e91a265431d0635085762be66eed)
(br 153
(k 6 9 0x1da7f1da1428c9fe0b2b20a8cc5c21a819488ba141deb28bab60a0f6a0a045d8892b45c770f61f6825976cc41cc8510af19f8f12851908f4cc34da3148d214ef1d)
(k 7 9 0x4748aa2e3e6224de3b3b42c5053147498d36e64142368221b4176cc474a431d958a0bb51d2820b30d3a69b739da4c88a4a485321fb252430d7690d11b92a35052831103ebbe3695bb66223495a167d284c51da1f4d2256934cc34428934690b3eba63b63)))
(k 7 11 0x82c5dd31b13f7488cbe6269721a1a3118984cc4d111a24cc8e02788d1434a2c060b271da8e9052a680bb4f9898828bf76d4e4e3b50504576c8c76c4c4152149a46414f93b6271b222768ed8285fbb6623e627333fc1c9188b9db530fa46c8e361052032176c8c2346990a5c44505b18bf416a67393bbc828f1919238e8f98992713299a27073f892c8d2f0f))
(br 72
(br 147
(k 7 13 0x949da88a5e5fa424a511222ed89c044462611a4ccd494c8c266271180c2c0fa7f4ca220fa68913351131d7e839cdddb072422fc91c85fa24323839014b93541c94bf480a0eed2871139bbc4061611185c065e3b4bcc44569a287ca5198984a5a34d094cd4e6455fc0c2163bc639bc45293e91d11215a4fa5c4480ca56a4c890a8456a0f3126490a2289263297691d25288a3ab526632f7)
(br 137
(br 95
(k 5 7 0x20294c0c7ebdc7e91540df27d0a11ce06474f97ea9c7ea06d1)
(k 7 12 0x819ef2915a7ec441b632468e97e88ca9d5af91ee469faed2660ad4ccfe8cbe5ce1da7cc6e0e0fa53be61e1f4949f24c9db150ed23c4c9da7f9aa16850a13f5da4f7b894c3c88a5245ca77cc66078f20e7e811a56be632979f90b3f43e5ce7f998f93f61e2d45a8fa768f94dc568ed44b9e6a7f15a3e96b0b0a5a5d6afd14274a344b88ea5d6a4cc65ef75))
(k 6 12 0xfd42c31a169597e3e54242cb544bdc5fc0c9891222a76bdc7bbe50350c1c838a32fe06d12161cdee28cf72fe071907ea17254cc8cc5deee9)))
(br 133
(k 5 9 0x7e83f66a8d264e7271029722e25e7ea30ba4d4b09d32940a22445cef7)
(br 155
(k 6 9 0x1fd270e6518ed3e4ff070749763a4d48194839a349925c9aa05f22847325c8e964938e64bcd62256449dcf110ff2910a398fe4bbe5daf7)
(br 45
(k 7 11 0xf71ee3de3a7c9da3dce91ee81ca4f912ba5bb6be8d11e1297690287c0d12133073e473bdcfe22a80be4a5a728ac1c298c63a502f725a4a61f0346cd4296ed83888a532d43e063b4265cf117b8970a5c1e6b0f1397ba1e23c97a5a6625e6ae77cb1420298d2d128885666288a24e98e83a8974690288a24e99a83a51a4bcd5f2fd)
(k 7 10 0x4c91e46942f70c673a8c3dcf95a88d3161e971fa3f50f2660240c34a7274bde3a43c518c54d61f0324e1d28d9abde5212efd1e41fd2d44c049391d819ee404f773d2449def29768fd18a94a042369646d4552d3373bb41fb4b7b862ccca725e1e43d331cc429fc970ca31a2aa373cd5f245))))))))))
(br 120
(br 87
(br 135
(br 70
(k 6 9 0xc321b051e6496563ccee494a131bdc4650d4756a266824a51d92a5480a628c8894649a4c50146525948f91a4c6a307d409294c51d37a4ae9)
(k 7 12 0x1434cbd47c92a3484abe4ea10b68a5502254991f27ab0c82874c1529989eaacb44bb3d24682c34232d150925345121d450a64895a8265eac349492ba50a1a2751195648cd0cde994ac7428d1d349f23e4ea3e49aca5021ac7a8d19ec2c51a6c919e66192b519fd327d))
(br 129
(k 7 12 0xa123a7118c388f7859f47a91d3888ebde169512a44b14435198e91f1124ad1933d1c37bdd079891f48dae8d23a1daa123a719a90d1323ac76324fd1f53c9ea5e8f91d1f69e9729c95bde1612e4aa0444bb58a0d2711f4892644e5194a4e23e5293e912a3246496524a6624a4898ea551a0ed3d8ed43a841e73d4088946a541cc8e91a641d63a2661a264952e9114a4fa2551a25f0176a5e4eb5)
(br 133
(br 90
(k 7 12 0x80a7b29a2c7c1072ba2c1c7aa3a23f5310e2860a2247d20546252834acac80a1a4666e63a2d5c4d6328ea5247462a1a4a6864a4fb4595bdc618a110246a550610d82d4ce610d34a84c72718a475424752a4644cbd50d97875252812667b3f)
(br 81
(k 6 9 0x11f0fa40a3ea712b3787d2664668c1c3a86923a754488e9d52a1fc379f532414c34693d1eb2d4348d1f23a6527d40d5c1868d2527d31837a64475294d6ba409f4252813eb4656f7)
(k 7 11 0x99132a11326f040b452a831023a4633793261a34838991868d2567d7b92f11a30cfa873a67e1a28928486a7a749f48d3d43e88d74b0eae5b0f54a874a843a8e946a54fa21c79a469521af74c8a11324a9cc3aa0da21d29f619fc628e94a8e927a7b8f94a9d34f3e8449d481538204fb3d1ea86cbc1f49ef709590e4626f3f39a55322244c9f486a358745)))
(br 121
(k 7 10 0x3b474a34990e91332b7b9fc3de331114216b274492711b1f74c14828993a67e4649913d4ccfe464742652a829d3458f905234812641dd1a62bb65e3b4236824ccadef0d2323b476a36624164e3b476a34b622af720a76cc5273f87d3b4950fa9926262a1a8ca368a52c7d18a8cd1482c9d6b07)
(br 123
(k 7 9 0x147150fb1107d76c343f8f92350651c1c3d62228e2a1da831da30c6388d14254c6b593d0c1f2a123a7ca543e8e93e4de5aa34c6414f90de3e96b1d4184951b154148aa32f916a3e9510a29537837a347d31c75472b)
(k 7 11 0xea4c88a3491aa311234c1451846b168af90fe2556a24a2d632f93b5064951918b1111a62bb5473b1ea4d68a414518d23b55921b0546d44c5b18c508d51cd431bb49cc16ae2343ebb50511a3e9465ad4476b142c9124ccd519a58631dad1105689db5713e458c67f0a62784f45ad64f23))))))
(br 107
(br 90
(br 81
(k 6 9 0x3e911449a444a224663a7510d4f67244a5221b2f8ca041b50d12987c74fe4450d77a646291d4a5192e92922519409034ac464b62b91941ccf4b918891f494b166a8d)
(k 7 11 0x4749788943888a1aef23b0310681bdd1e992028290d44444c15de1d4992048ed0c449021753246c8c82b0e1e0c53be22446868323a88911a18778db0dee2349506994a3b3d24a93a3a50d274652594bdc9ea1b0581a5c8791147423b4344c1606a7))
(br 83
(k 6 11 0x13328d1b12a21495045959f5f21597ccf450dd244a331d3a8a34c9253a43a60a9a9f262cf50d13d7ca527d40c3c40919232998e9254351912ac5888710fac527aacc65f21133d21f314360b03)
(br 81
(br 76
(k 6 9 0x444e748e0e4cd430d28b1424a8f94a4fb2b879fc44434c8e0e0fa369fe1e9b20e8ca1a4d52380a343d6460da1f49f2380a1a43492a1a7d3d622ef)
(k 7 11 0x691d49aa3a3165241d037c8f743dd28d20a5b6221d63a1a542444934a84ae0aef46c8ca0a7cc1c7ca5251e3a284c59ac0c20536338fe4d438a4cbf0f46a2c889f244487a0ef9498e944462be4ea4a4f9408c54944dc34e91d33520281a1f2921a43dd31d2062db2b878c54960ef9469f443e3a1a51d82a2212382a1aef1364666af7125466462266b032c24d9358c86344c3d1ac3))
(k 5 7 0x3e9a4444f9928f9999d41fe0e8192a475ee99040e4af97ba0a8d))))
(br 97
(br 90
(k 7 11 0x165014641e70d3890342cf93e912874147a8bd8c91a222694a4f93e87d4c512f70ac8f7a1af6321599490b9aaf6025361a3d50143486bdcb22351d4f487286f744a643d5024e52923a236531938826b015ea3a5921a889a44de1e8189aaf603293e4fa2cf0f2a650cc6f70469f5319ac0c9ac2c9aa0a88bbd12a3)
(br 81
(br 70
(k 7 12 0x4349ba47051d28c90d4392e56421f5923b4450e3a136b2474fae91370d9bc2c26a68a33594751e23b252b29ac04fa8689aa524b90e7d26a435de4a6327109743e6a8998c0c52e0259e1ee721a21729475d2475358c874a034f0e994b44fa464809f48da1f313a512266ef236a198d36f7)
(k 7 11 0x88bd49bba4989031370f7ac64164d185848d1d689b4779ee654d89ea869bbd52b0974de567b9ce7f26c3fbbcfa9910f12d7ac2e6a4c60a40dda3a4978e86926a88bd474c74da3dc2dc0c4dc3cef0819ac2cfa89))
(k 7 11 0x264479e4879c42066b3290f4cc0481bd425e16e9088c9de6040ab2e99f90d3a64e730e92da5e1625e93a642f6334b079415126f25c85905262ed449194c96e060b699113050da3e8990faf55e9e61ea7)))
(br 122
(br 94
(k 6 8 0x22d0f44519216a7232216972228ea8cfab510b9aa228c9193dc859de3bdce45536a32c90b10b3bd47152164e6469ac04fa99)
(br 76
(k 7 10 0x4dc8c91c0c8789387d999ce1612b1907d9a8df0b81a9ca6911464ba3dd3d8690f0acc651f03126f742e3ab522a4b51585a6a8884dc8c77c44a1a5b0b36873d0e3a23a1b46591a6d158687ba1f3526a7ba6c1e46f25e564dd0f26b2b4d901222a0ab31523c2c2166f8a9151d64642e6a88bbcfaa3)
(k 6 9 0x10b0e7368faa310f40c3a4df0b13581a16895188cc0c449351bdd30b538a311222546b534c740fa7520439d1610eef39cfa895190f1470b5382167bc3632811513e946690a3a5a256b11)))
(br 77
(br 142
(k 6 10 0x12f3f20b271d225c46a1e3ebb14253c3c1a287255765391943446b4546234bd29dd30b24a1d2bd9990d7693b09b9f6366308d1a45d3e93222a7d254de76cad46f7)
(k 7 12 0xe90f7769110ff3310b445ee9922c7bbb57aa10bd2047343c977988125e16a709ac1cf71418389dbde52a3468a721e2ea54779ee4ce0e1a2f71170751a360a0a199c14f30a774c3c508a1828690d32351c1d7a47d0d0e646cb62f4fe20a3ca357614148cfa69123224c62a69da468b18cf28d51c1c11b2b2566351bdddb31))
(k 7 12 0x1194149e9a2748a18c91986bcc86886a4a9e8b51fe568ca4d42435192332b51bdc938894d4509394a476be4e33d14693b463e2252716a508892847d51a364a051b451a99868891121bd2aa70714688d44a8c5fad44a97a4685b2d4a33aa863303112918a7284a347da229cb528c51c7caca863224699868224faa329dd30b))))))
(br 134
(br 82
(br 140
(br 148
(k 7 12 0x49c1c4759beaf030a73c9274eceb30d2a3ace2fd1d6878d14750babbcc4594649e6643c8eccde72f1438fa8e3aeae474eb99838d5cef0f238bae4f050de618953451a43c95a66256a287bad27408b51bc3791d49d064911a344c34192e5ad4499c3ce243d271538ba8299bacf224e75a1e954cbdc4b927408f2073419c44ce7630e4e8122e999e496e9)
(br 130
(k 7 13 0x8fa2924a2a629386f2fe665f0da2d86f235d68b08f20ca0a4e8a20c8d204be0de6d204799d68d459341575dccd03073452669185b8ba6eeb10f273686f0eb49efa8325ca0a84e22d44bc728b1ae939d6a71d7413c94549c9397c26a2d033d1175d8611de732628eaee6645d371863988f26c9330ccdee47d4717d99d5d4335d31818f748c5de67174ddd6206871d681a669f07341b0e4f51)
(br 142
(k 6 11 0xf31e681afce9099a2bdc41cf340cda45d3f1d727106398671bc734a91749c5f9cd0336903184733bccc23e8e79899abcadef51132266f70bb99bcc20e1643c0cda16a4b8e481d04e33d)
(k 7 11 0xd74ece93d4459155192eef17f032a2b2a7a8fa6e3a6aeeb20e0a32fce62fd7733778ab9e4278e6e975899bd531266eb7bc5c30dee40ce91334793341bdc749ef456b93f4cc4bcbc28d2e545151346d41bddea0835192ef50835d92eef9dc2c9d9033aea240cf549c8fa4eebb28ef9784bd41419b42fa042f94549d33509846181deda61998c393d45ef11))))
(br 116
(br 130
(k 6 10 0x61bcc61a2f0b0379424bcf6171b13745e1677ccc35d2f0f077539291cc46e6e8bce51a29d0f45d3677bac4e53d1a35713661d1494aa3338593377a1e11a1e5368b0f25fa9c4f56141b0dd727)
(k 7 11 0xd13bc9e9a2f3141758a38a83bd169b93877a2d272ec93bad4208d505870b3cc93bbd2f2308da09ea9384dcee528e9270d14cdee4ce4f291fa2ed27999a3237593326613739b45d68d799295045364f1777afc252d1468a0a52574d88d8a92915d2e45d1d4a64f0f))
(br 148
(br 95
(k 7 13 0xb540d0f3ac1a44943e3a89a4e4ade650c87bcc2f8e71d2873b44d277b90f3dd4111e5186741cadd68d21e4dd4749c82d450f7584692427741689a4a09e5ee9b1ee819034ce1e40e4e75bf48b9e691941818439f6664ce4e505574ce764cdd6ef)
(br 135
(k 6 10 0x89c0c68bdc809ee4ac82a5f4181d7c7583451a851e495a26977b9e69b15729dd655ca781c9c40dae93835e07419e9eefd)
(br 130
(k 6 10 0x1031865ac2c1c5513be07312664ac3bccdee25685a86710e246b46071d27281a67130ee95943544e23dd3677bac7584dccc75bb440ce2b5346ae1d6859e54f27)
(k 7 11 0x79ccc93bf481a8c75a4f2144c4f64e186519417ec2e7640e264ed272629da8c519277ecf43be763be4f2124f1391a5c216125fb3d1e6819ee85cac773e893a164784f4bcf442d46759ee28c8723e0642cf340cf74bcac25dee773884bbcca1a1693c0c40c9746a1693bdda2b5))))
(br 76
(k 6 9 0x20f2343c3c8f31d72108779c4c87a82f750a6c809ea504f5968445417bcdd235088f12ea15ac2c908595a921243273ad42ef)
(br 156
(br 130
(k 7 13 0xeb2624add620d86f70eb768ed3ad3346d031c8d73ae5646d2b45c8bc068644c75c5ea28d20e2373710717758a09bc4add6ed23aa1c5c8bb0dee9b1d629c9f9e9171d6a78089729c9f2b4839d69b7689720c8b0e2851333b4c37b8ed22dd69b348eb0bf758bf81d5c769172b25e8ea9c41b0cb32712745cbe29c23d42699e8a1c751749ea230c5a98727041d4e4eabc5e030b)
(k 7 10 0x50616a312744e16445d623af717675bce6ea11daa08f30e2ed46a4e50616b509f16a6988a3a23e2cd55da282f7474f313b519ee49e06799414ddd6ed4685d946ed22276a3a4ec2cc7682f70f28e8591e5daeb266889da8ebcd36bf))
(br 164
(k 7 11 0x48c77afdda511425fc4440cfd42d2a16a4bbbe5e42ced908fd2222433b76bbd7f4126e87a162671591830bbd0ba0875a67232d47e9d699afc53c062223499a0e75a6c5fa0648e0f271235f84bcfd339da4eef769e476a7a22c9ea5c779e675a866e24c9b23c779368b11649ad428e2a81a34909463bd032ba5e46202a0a3a578788d0c288ccc40ceb30d04818eb4d9034edde1cd5793bb57e69)
(k 6 9 0x40c9b3be6242c7b8f74d9fa48ddf31a0cf43de420f74dd3721758bf2b4415417ba6c48d361f499a857eef98bb457e0a9192e3b60651429d5b431db3d2b897afc75c14e701)))))))
(br 76
(br 90
(k 7 10 0xed1d6c51133addb6d1177b9d63ad8a404c588a9a3addb452a2768932268babceb5087bd453d12640e8f294a89335c899eeeb62c749c87bc451d8c91d9e92324c8f5341e691cfcd6478a32469732d04939164b9467bc458af5)
(br 80
(k 6 10 0xed3dc799ee3ddda1197bc44ed938f7246eda2abc13701136c588879cdddb1322e405419189b3bc93c8d19888874dddaeb0f3378f388a1e40ceb12a468daf78c84daed0310eeb91921107a4cdddb1d)
(k 7 10 0x42d5e40cef519f4859de62bd4345d6484368cb134d8d11bc80a2a9b18a42cef3ea5d461133b9133e92a8d57c8c3de223dd11a2828d8b117a820e8b9cd2aa32067ba5c1bcc57ba363b191ea6b9297587d23ac54b835dee315ea9708d8ec0d464644a47d2568e0f33eca4518fb0191a355f0f)))
(br 118
(br 90
(k 6 9 0xa3284819e63ccf240d2794c4c10ec51fcd2315022b51aaf0814789b97ea72864e143375058a272a32b51aeb10315138bdd2e5183494671468932355ac3)
(br 80
(k 6 9 0x3dc0f6f74dc4c4d98aeb0bf4d9314750e21ceb1d67b93748e4e9b3c91324e9b12781a0eaf20693bac939ee4b91318d075792775cdc1fc8d89889ccc89bdc779ef274d8f726c3d90f2775afcd349)
(br 95
(k 5 8 0x3ac3ca6c0f2eb4da9c4d9277587b89dbdcf29b28e4adeeeb51a340a33eca51a11f9ca35d6ad)
(k 7 12 0x4da0677ab41d6794d8ef206c344ceb569072272957877b0c81bac40e531f1073ca6d468d1314d9d60afc9c49ebe9b3cbad4e1a55e20e898f7618650f734a6dd6a30caaf46879050dee9b126523ac57d53938f724eebb3a6cf3311437b88d5155e40c4d91af76184bc0e2624c1e4fe9b25e4e26c15393d7d374d9062141ea6d1b39759a55b05))))
(br 70
(br 148
(br 87
(k 7 11 0x21e798777bcec7487d7bbac43de6748957bc748c8a33dce9348f33dc30ba4fa45ce91461be0a5a9d26914689933828eb45def311ee3dce9879f71e811d241493c3cd21bc7bc6440c3c1bd6a3ce670598882a1e8cc0c4dbde3b472067994690a262635750e0b23)
(br 81
(k 7 10 0x4dcf712b7ba76d717e39a0640c87bdce93e840e564dd7e4d9a702eb22a30cd12469b1f5d3131de818f712b5d94781bacde1de87dac454bb7b9bc4edee878f7ab8f795a0487c8d373121e7b87baae1268e6f8187ba4dd31d)
(k 6 9 0x2628ea6c918d15fbac23295a55866b87734ad448dde7b8f70ce3bcff276192f41424cde4cd36f76b90f12e8aa56691267d8989fa6687986f318703092256aba6d020e67718643d3681a3bde62ad)))
(br 142
(k 5 8 0x1410c537927390a128c24def41a8837bdd8a28468afc4a942f71eec51cc64e9)
(br 130
(k 7 13 0x4dacb312266b9d701089c5c934d8936b8b528cad75a0228c51dd6ad04d95aeb8ba4f511264acdf0134ce43acafa28af24c4d95f472f94748c57bcceb4589986f1e6aebb1437bc9c1bcf7a2a4eaf28a93b0c45b5c1766f50baeca49c8b8f340e8e91abc93b0c81b5c1ae5f9424ddae4e49d334de2e4de46eba8c644cdd6272eb5193351d5ee9)
(k 7 10 0x146619aeef3ac8c9860c537a8dd62631957bdc3dd5e75ba474a8a3dc3de3274a0586205af0b1ee0f78c91998d1d5e464f73a58628ebf232f715ee975bcc579866b8ef35c62bacf22bceb2fc4da5f318c9d323))))
(br 130
(br 64
(k 7 11 0x28c8b9a2af21e43e2643dae75a9c89894a55ae75ad43455a4a49325d6a6908b9c841ab42f8ad79abc28c9356b5c5691716b27a88ad2f9164fbae3229dd3450975790f3ad4e27d1715e6f21ea74a89c90394d0d27107a9c6445c4db450626cdf515681a6a3391036b95375c64759270e34381ca56b31)
(br 52
(k 6 9 0xca68a5c9b2d4379265a875ce449c9dd2a11de1bcd14d8972149b30c4da4c578f7619ae6f9c89b1a3271a299c4c5ab5c49b0e52ad)
(k 7 10 0x3acc31515a828667197584aa9c4e52ab56b851a5586550a110b74a9d0a27c6f24c5ab5c3ac8b5396a872463a51949b0d2b1d2629481cd3629d3f313c8af1d2a742893a6caf1378b9274dd4e45bac9b8af4192ec307b0df1d9989ba1e5fbad4f2904dbac975386f57ba52a5d)))
(br 136
(k 7 11 0x4b8a74f9e43dd5e518538f761c652e14621ceb53c641253675ca57e9509f3c89f1f57e21c3e95a931513fa5d6a44ceb17e2b49b07d75afcc28087bc9d0362d245f87bb166f39509a44bd5e3d44994354536f7569514ec8b518794a49dc652e3ac9b1ea75936a3206276a8c65d6a707bc65ea29d1975ab57e2a262ce424cbe2fe76a884792ef762c648c8d1348fa98ca56a81)
(k 7 11 0x3a51914e61c3c2bd13798d744e0630cd72bdeeb515a0e2a31271e7131fa7bb5ce2975a9a45794643d2e5f96a7d03dd2f4109b569e61e1de75cec4d95e61c3c799eead8c829dd643cef3dd36951f4ad5f8eb2ba938694ed2ef72468c9faa198a43e9b035acc45f89724d6a24c7d2d40df379cb15431d)))))))
(br 141
(br 82
(br 116
(k 7 11 0x23a68861c2e324757e1172ba14a324c9787bdc8788b13d77c5cc391c0443c91a1e954682bbbc22e531943d2e43d2326e1f5ef1d07393c5d7efd21e093a084dcf62e6f10a3caa64995339a9c468de2d88f9bb0c5089545d360e6772551a4ddfa8b75839a9c4bb0c1cd4e93b44576729aa3a28c9b23c93a3a979ec5e1705)
(br 140
(br 133
(k 5 8 0x4ba8c4b9ccef14e11f014b9eec313e0de791ee8d4d8a7c0c31a06bb4382dbdd1e17a752052ed7)
(br 130
(k 7 10 0x22c733dc68b9c8f8b227c8f25ce30308d25d27818a71464bb45cf130939c63e24c977b88d24c9722c38a3dcec314e1032da3ca325d6a6184690336a8516d7039a55862a673282610fd38ca53d24837a54ea1ce46a55162344591e9e9b542eb)
(br 115
(k 6 7 0x2468b1cc39a8c18666126a14c8a30e29368838a4c971dd86f7095aca823a9412b6ca0874092a38d067afd)
(k 7 12 0x35ceb1414b93749dd6fd03acc4d75188d285170702d6deabaca878395961a4e08750d65af0316a5752d2689f3aaca255fa574ae984757b8731e44fa5e6196c2f54256a1e03110de3b8e63c847cf4e2266ef12aeb7e92708d4a9a35924f1381846902ad12e4d91e5b21c5751a0e68d2f897879c5ef29))))
(br 128
(k 7 13 0x7710a2eca34693b43d2e7110e21e851f52e28505459640dabb16c76a7ca346887a147d4b88d2848bc3c35d3705459a4142ed4f851bb50e3b4c34b87d1dea14584bbf414d2f0b539e44b96a22c91a6d429921652529265de1f4591de83d2d6a1a32945d7e30c3a916eb24e46c1ca9a2f0b829cc90946969423b5595a89b42e0a5f851a5ca10f74dabe93a17052fcd24b4a12d5328f)
(br 104
(k 6 9 0x10714623d42234ef4b885a529ec756a11b1d5fc0c4f473bb642284b539c4b932ef88846afd0f94bdc23e5647c4bc4e5305)
(br 80
(k 6 9 0x1e48b5dc8424c877b88781cc410f1181d24459077683b52e4dc4dee2231316b3181933207111db217795c4e60a4e4997b88ea0b2b2733d2fe068f)
(k 7 11 0x2d4bf1da234b58e9def70ef7388d8ec1c2fdce444e720e2d66f593492344473cf44b90773bb4f294bf47ea1639d32217059c90f20a7ea3a9723abf94887bdc94bbca0a468890f94bf66208d5fc0c8885fc7d074f5ce47e52fda4a544867a4c5da0de4b9db2108aa1e8d7b8739da797ecc6b24844b8f311456923dced1da44cd72fc1672276ef1df231debf1038fa270511f7ec3e52ad))))))
(br 90
(br 97
(k 7 13 0x23c7ba247ba069510e3b8935654b48d1f010f9398734883bbac7f1cd26ad0fd7386bc050b9c93722f0b04acf5fae7398296894789a9db6d8f8fa2335798a1d1726237bdc4495a52dfa48e32d781a8c7c8f7253052567a49cf70d2fd988f709594bf47ea164abe64a3e43e4fa5911a7690b5ea245e91e3ba6602264fd42c3e511809354465a236b3030751c6063bbde3297)
(br 107
(br 81
(k 6 11 0x404205fa77d2c475294449b92573dbd4b7e93d4660a4460273082cadee80953205fa445de971312335994a0a504698889e913350ea94912fd296c58e8a0bbc8ecd64703)
(k 7 11 0x1ee4660a751ee23a6f81af4564e67b92380885d6448d8b1d81a6452d1627ae742ce61171107344916bd8088b0899ea028c9ce0a25282d4c438751bd131d0de565052dc2e06a711913242c655ec0505919114750523afd223018992146442d29476a689bf488c048ec14e613262ca511414254819e9ee82c2c3a91a4c9474c52539c760697))
(br 117
(k 7 12 0x1134ca3c54e26a70aebdc878c91346453d75fa9322e21ca7899113e602405198289b9cea31cea711b01043b154e2b5195188d5fbe67e18b1346444d4e51d1739d3751bf45390f0123280c16de7315a4698a1f2a7809014660b3914e4788fa1c8f49882a4c8ba0282a9ce63f480c151727)
(br 137
(k 7 10 0x1291474a6067bc748e8d27b9cf111261cd464b88f102972d86312ec59bbe43b4f91f2e73989905b31902a7818358b6f714da98e22fc71204b6264692327549446a32f939c0d2e9123a768731fdf24142866a25d8af97392752c409193153595a5dee296a713553afc5087cc64fd5396c8c8a3bf4b6466be1f24723a7c9da2868e63a5a8c3e9423e52a40a5e0687)
(k 6 9 0x22c7ba4c630aa0bebf45c0c889ce8090185a0e29c97a5c88afe0673073a1cf908d5f93549d0f03037a3e0651926f792828dce87262629ce0f1d)))))
(br 80
(br 117
(k 7 9 0xbd474ed23277c4435d275e89197f4f1132fd3f5d8892724f2376c0426e4a1bd1125aedae8ed428611bd1124ced47be488a7224ea73b62629c34a4eed8088722e9b08b6b94f4309645e4649c9dd21b4ad12637a363305)
(br 107
(k 7 11 0x10310385a3a991cebd07553c1481a0273a3a1165398c8b92e0b4720e265ee81836a9cac9d31782cd4809ee1168ea0e139ac9b474c7686638290b4748cc16066f12e8384aa3c48a1c4ca8e0628c24a7f25c8f749252650ebd808e982c8c2b60a4bd0520a8cc4c1f4ea4bd32a38083e98dee44cf711e459b437916911233a91d4ca8e0711)
(br 77
(k 7 10 0x37c5c74c9c91a16ef26a4c891c057a8ea0a28c928611f6b29a927137c8a32764c64682c04f976c1c444ed898ed45d3344e3a15c871be761be163b48e9da8d0de76af4c6445051771d08e9b51a5ea3d26f7)
(k 7 14 0xf90c63fc443f8739fd2eed1da73888b9dee930f77492326a76a8c498390539c3149294e2f497197c93382d1c819ee828a71f5f33520a7ca4c7b8a381c4481a6e4060a28cf74851173825ca32aa7f9a8971fd8ae77cbb626870937b8989a3591a349819f214649bddd242c17a8b9195976c1c2fc469dae749bdc25eb2919115f9118cc0e4e2067bc751114ef920e9b831bdcf973bb62691))))
(br 86
(br 124
(k 6 9 0xbf18ae70e7438e71fabf48a9c4557e4951512ec5739f41fd8a28c973e95548bb44295982847cb69129c9311347c9e8aa8dcec321e314ed4689f24d6522692bb4c573843a9d7eeb)
(br 130
(k 6 11 0x49bdc76c1c27a6956473ca5db131da9c823686ed80873a9e32eb0d20893789b27cf246d14224de27cf21cd1b5922624c9b809a68640c738fb0c8b8872050f539451464d9a489d6444c6586d7)
(br 118
(k 5 8 0x10f0341c9704b9261267746ca626838932b2eb10e518a38fb0dfae7)
(br 70
(k 7 10 0x1214041870191d2491ce4247317e861c8e035906fac95961c644e62a1872144925344c38ccd48ca0e818bf48483a627918626dd7197ed042465fc9d1330e0249c91a4a8f9cec30a373a1e0de878c8a330e96d77e8d712f13818d126c3ec4c879538cb0c28cc387b5def29)
(k 7 10 0xc31d6bf39c186f773c6443c4d9ae54d87197ba0623ec335c47d861fcbb28daee77eca43be764bc9f5f8f773a1e1fa77afc27c932fb9ca592f0f348a5bf4f72fc7bc3d03111464f92744ca4b5d2e0c38cbdc52dae2528761bf5cebd)))))
(br 83
(br 115
(k 7 10 0x8998b0713944889688951b4bd8cc14928aebac4a97ac38c82a7074acfb13039a8f531272b89bad8af926262a4a1475d08cd653d9d92673758949953d03c98e62890ea5e8a34cd03196b892a7a95082974754ac6586fd)
(k 7 11 0x35cc32220fa857cbac618449d27543dae12a4490ae912b1975843c4c4660687b0c26e958c8ed1da858093524f451865574bac7e97a4448cd64ae2548136b5cf3051fa4760a24482a3ad70f9415fa1d632c38189b0e681b5c416022b295102bd8c88c9d48174b0e1697098a263a44c3ea6df21053e6322447d9aa4e4d63b538183abf480a321cca9a15d3050811d4e6232734abe5d6bf))
(br 81
(br 70
(br 107
(k 6 7 0x8ca0a9b2323f5ce2328b82d1c8ca0a8118a3dd03187058c90574cd4466064660a1b445d2531a6e0323)
(k 7 12 0x40476bdc2ee4676c1c113313160e3442fe5239dda7d26243d36893164a4dd173ddd31d1ce3dce910f7bca45fbe4e73e84d63273d4d321ef29414e76887c907989a2e776c4c45e0248d370654fa5d17749254650573892a62d14647d3a5ee262754952341447a3e98c6606c32028289b17f3520a6f7b837bdcf91eebf26a465f217e44c95197eb9c3dd478091774c14e6eb))
(br 95
(k 5 6 0xfd3e468839bf63a911ee7ca6c3f5ce1ee819c8e73bc7ba04e6eb)
(br 115
(k 7 10 0x2447134442cef4c8fd7ca623b4859de99689f4899866b8d725b313a8ef3f4fa1d4f23f4ef2628c9d52e3b47d30c82919495faeb35cca89226232fd1058c9fa73758fd6b9053e4485f282c649e88120a758cbf58695)
(k 7 11 0x3add2139759ae3a519619d51235c3ab0c619bd2b051ee878889f27d18a9934462a0aed898ed34487c94829eee98e83e8f91d52afd0ea38c642f632f707ca54819f64a23c7d0fabd80896a54bd8c840a547ea3a752f5d30b61818b113a9027d23ac30fa2226562a65ae97))))
(k 7 11 0x83cc4e92069993276c4c8990b20f2320f0546847663075fa6c1ad1a0eb30c94b5e468d18626c81b5cc34cc64ca0c335e53231ae0b68d61c64e243c9193675880a0b236b90361a3442d866ba5c3b513489d64cd176bb9d1235c972264d89309ba7c8dd648dae8d082bad1a4bb0dd2bd)))))))
(br 148
(br 90
(br 129
(br 107
(k 7 11 0x4ac7e8fd44cf415e818fa26ad23e89b141ddfa2f48d21efd4490544450d5e815688d62cc48591a2352a204992358a2355b250fa4897a25ca3468653153252c044888925d7a25ca3468c51468d0875392e1c46551bf4bd0af48ab50217a65216c54c84154b7e9c54b19)
(br 137
(k 7 13 0xf70e60914093252c648d091a3cd4eeaf0953d863529350f7270f67cc64c540a9c47d479a94b57cb0d1e3210239a9c23d7cbf93a1c4492a3e8e262850d023d90f191c4c532838d0cc515f46a4e62d9c8cc944a8fa51e3262be4e69715f3144394b19a391952e2e464c54b852c65ee26a7357cbf25e4e8f)
(br 152
(k 6 9 0x10552c56887a351245d0f38cd4878bf4163f2724a30e1e4f482a46892b452afe3efd040a9dd62055ec511755d4a24462a048918a7910271458af30ca50c39ea061f19)
(k 7 11 0xfd10f7ea17010d655d1f1917eb093d3dcbf9a8579543dec24f5e691296320fa348813b52252cf43494b0514abf8fc9c3f64a1fb4749c62c3e020a362c5c9a852cf5fa871fa2058aa749e3e1024c91b5914e236b29ea44235a238a9632eb13d0a376b14d18f87ea16629be4a50cc528647d1c38a96331d))))
(br 133
(br 75
(k 6 9 0xf9568f7898f93de5749226102f313b4094afd8fcf41870f7e891474ad0d27d0de897bc948990f79861d0c8f2a6d77bc64528fa264ca0e6912957b01)
(k 7 11 0x13d495193e5013dc4064e7bab44064e1a2a57ba3c204a5798a54160287a9c898d15289b9cd3961a8c358fa6b8f72027d47c7bb5c314fdab9194053d9f8d77b93eba3e491c067240413d071f9391f1019fa9c8fc5c41602505058fc9c80b5c7ccdce6af))
(br 121
(k 7 11 0x18a112569a32782861cd4fd08ed8c9e3453d45c9e1f1f1321f5022bc4bbdc4167b274a9610a79392f49097938faaf5687f2345291b49475a221ea714eaf62c4c1ed024c9273dc1754eeb15a4bb0c6292a2055aafa282054eeb0fd4bb0c4a9024c91aaf2a846c9c8326444e5a9e840c9dfb431d693c7c7e93246b15222542eb163a13d7e9c54b19)
(br 123
(br 75
(k 6 9 0x4943f4cb012228c8a52bc1c46580a32c38bd0c35e1e43e6aa191d35e332b0694492a3b4e23e83e94b53478c31867c8bd3e6a6870e23e9ec99286939a4cb13)
(k 7 12 0x204a52329922693092a5689d454312b44d33aec655e44d2646447632a5479842650e061569d71944d2623b1923268a951e14a4ccd444e6245e4a80a344093252a3a5691b1957d2c1cf4309e31a2f4b8083f6c34322f3314a27840a0d5f4b8c83f8f6af15a9323e2727))
(br 117
(k 7 11 0x26b2503b4f221c933ed2626c506596a3b190e72fd2f11a5e89f4b8f8ed132e723452cb447a6a62ce62617b4b8788f18a8717e2b91ea528689aa6a793c0423487a9452c64e2256a30ed98a3a2aa9d1223b3124f194ac1414b378c90113f22d0252c664e28c28dae2058b198b88927f19246bf07349d0252cf4538bd518a38b8a327d2e3efd)
(k 7 10 0x15b3146502a315a8cb0d430a38cccc2f48da58a711aaf2ce97938a728c2f5326587c04254ad21e4bb16260a30ca952b5871f040a8e1ed77e89e92b4a95ad712743e7a4a92735d5a49da313828713f48fa2ea31464bc3c51a2e28e4629c9728e1ed72861cc713152e87c4c2444391a5ea252e116654cc9e02e7))))))
(br 82
(br 95
(br 116
(k 5 6 0xfd20229e0aeb3cc8aa3249d1d8bbdc939193f4af0f)
(br 128
(k 4 7 0x8d68a4481a9c3ac3b66303ab94e571a28f)
(br 104
(k 6 8 0x49c7591987bcc829431f62644499c15de8c9134651af71058ea2647e4e1c51d8c89721d273adde4ad1f44d314651b03)
(k 7 11 0xa9a3a46bdc3191b0322a889faef10f45d27819e623a7d7b8474e30322e53bf63e45c4ce2a829fb3177a5449e060e246c0cf7899431f53b77ab440e2e45c79a06a79e8f740e3a29c818a77595c40e2e8f7e8f73f47b87181c5c7ba0675a766f11f75a06a74a8f314e8ba2693c0c308578bbdd5b19))))
(br 135
(k 7 13 0x23f610fda0cf42b60a5044192e3cb0c61ab47d7ecc442c8d82b444f52e4f5e635d2d2173d818711868fa55fb1920a3ce4e8c88b9a33d8590b48c93ccdfae91038f899986a08f2fd1f66247cf75688fc0da222699bdc4a84bcf4fd38c0e3229c22c71418972b4f23eb0c0793ecf60691c5c4b9674191f4684bd5cfad180885b444662e68a8d130fd8b9a3230ee45ccdd257)
(br 130
(br 116
(k 6 10 0x48dfa48cd111ac3186fd9383f5172726ec399bbc49d1da291d99bcc2347961846d5cfd579761874513d61bf64e1a253a04378f29599c2c539371063cc9d860799b847cdd072707993c8d16eb)
(br 104
(k 7 11 0x3dd1d0e28311651a3446881a5ce2106711ee81a168d399031468d42d023909b28d1a4192e4585b28d0213651a348325c8b39899c9d0b23a93c0c4addaf7479a48188f7b82a67393bbc93c0c50e4e4f4ed98bdd0649)
(br 86
(k 6 10 0x10b2321ee6198ccc23626ed206a7101859de106c37b95c49d865388f9de89bb449e16a730cf247c81a2731404d27313135cde40c46c4cef7688d20d8649)
(k 7 12 0x1ee758eb818812f6666f097819d6a712e25c734191a28c93bacabc0c9747b0c3f4eb5383f4ae796187ec7c3cbbd1622c81a671d11f48d337793d81bf66222d3d206519d624c7430ca722e4e4cdde22de64ccc37b94749d1f81bf632951d653841a7a690835e9c58649c2872193bbddb01))))
(br 140
(br 75
(k 6 8 0x27691bbd0b102f3186688d12f468ab51da8bdc4091a44ce223c4a8e351488568e35151c0c49e46205e610e952969e9c6067b9d2fd)
(br 65
(k 7 12 0x4be5a9ebac3a5166186f27ac31168b9869518614ca8a96c322e2ee975bf455d277ebcc578e95dc2c0d12f90f3111f2bbaeae0b638cc447bae2e21d3d938716bc0c3892217d0211a2695a812491d4c82ba16ad2063a4e68d6887ea04a99cd86f7)
(k 7 11 0x6b216898ad7b86f81b5c7ba3c7b9fae905dbf5de7988ba8cbb8586b24e8baae8f0ded7818c3204ad25437a3def531fa79a1623a6bd2e071f1d2227033f4e211e4ddd2fd10f034abac858571cd7d1d35d7b8a323e06d1)))
(k 6 9 0x89bcd033bc79a0615ddead34481a2630e170108fbadd28587ecc6061d63add2578089390122ee97ebbcf31de13f61bf5d280c2c6b87ecf64e2ceef98c0d2f23)))))
(br 86
(br 107
(k 7 11 0x1031f27e89ac4e064cd0302fa0587537bc6485a063dc92c0c89be4ca970a5a36269998630c46903337e8a330c930de9a9271525df229c0ce8d40a8c468f634a5e070f17643c9712abb22e87a8dfa43c51a1e22e4fa8c7f99c4df2e721687a0644c89c3d035388725451a3485a067321e5195d8705)
(br 97
(br 115
(k 6 10 0x1154151326e77c9c49c3c889338ca262671944d26f71fa102691027d4c43e892a3e98bf5024fa59133e4579c93511b193be2aa3)
(k 7 11 0x80c2d030206aef3578f393850d0ba2a621cd2748a05ee42cf322621e630308ad6527a1a625248335bdd1b1924e799de7b8af0e70b3bc5e8f21cd1b272868093349e32f7a28518a3a1bbc7bc0493c7cd20e7272bc99bdd0398c1427d7a26c9f34879bdd031ac7d47d1a26c950accdc7f41a7cae0ae53bcc8981e49f4b98bdc0cf315193153c0d030f))
(br 87
(k 7 9 0x20693a047c893bcd03262f740c645147bcc5a23ddda256f743d1f1ee254a381a1f3137c14829da42d0543cd244c2793ef32b8e69712545e3e628a344cfa4142630537c6476c4de6405190fb13051cad0331818a9cc5253b4409f5ee8d)
(br 137
(k 7 10 0x3dd0339c769a29724e81c7c40d7e0e2ed4b8a73c8d10aeed46cc476b141a52e49c9743e3e25d0f62a6c7397e4b8f920681538799ee43c9781a35a2266939eee776a443cd2d4b868a361e11b0311af70a3468fef95f89311a62876af4ae970817b93550df285a8dce7d)
(k 6 11 0x46499c150f10246a0a1ec79a3632f720a48d058090504192f7b82c65e63cc7d77899c65ee3ce1e2347788d8c8ef40d7e73206778bf344a78ca052327)))))
(br 87
(br 70
(br 140
(k 7 10 0x22c771163d8ef590e93b8e3350e23ad03414ef230ee1ef374a9bc16cfd28ce23cd03629031bc51c552a3cd0b3ddd2731d21bdae44c8f9af0503798daef7a292f44cf70dee9488c50619ddeee913242cde40d16d7ac99444885a6dd21317bcdd0b4a97d28c879e685ba44c5d254d036bbdcde3a5163f50328cf71ee85ba58681)
(k 7 10 0x10344c89c04e906bc95318183ad0b439466580c8c3cc8abdc7b92afd9890347d1362844a8c95146fd0813ebde4a3dc1ae6581a8e024cc799bc4ce2e3acf3a38a3277333ccde6514d7b9fa79a05d30f081c7dda3f52a30ced8092b20485a1e6f11d79a2c9ab0dd305))
(k 7 12 0x11d2892d23274a62fd40a544a8951f4174fd4ac14ed3286ba2ced1f4939fa1bcd182885b44c320685cb4fd8ca5502830ed1d31d13e68c3d0a4745d4a8f340cfd1134f501859fb2d1330f3e8953987d12d8790f1d2fd4ac1442cfa991367e98aed32882a32f33dc7498a4b4fb0b18a8cc0c1038b9767a1a31f464c53a65a3a4fb0f061a567a9890343e4a2563274bf50297))
(br 83
(br 115
(k 7 10 0x414fd42dae14b8fbf5861dac589a5c8294b7e919404fd8b8bd414f989a16a318a48862a64bd17a4cdfa816b880af519102fd61c3c4c60a226ed286bd808f94163209f4b24a8cc5dfa0fa9322efd40479c3c26493278f940c4d8aeb)
(br 95
(k 6 9 0x204489370f0858e881488fb0309b768a187cd1e3e989752a3b4f93e882a6c98a3f191f2819f502eb)
(br 75
(k 7 10 0xf94148082f5873f8c92782c2c7e88122e4ef30858812f632a33f5862f499205ae3151948c0c4d8952f44c9f58644c5e83da17034cb5c4c8892027d5eb0cca26c1f6064c5fac30c51f5f2818c57eb5d030f)
(k 7 10 0x3ebe462885c04fa9909924dae465863a5d6bd085cf5191aefd4a9d21ae4d974fd62a0443ceb7490b43c43c879be63031d21be62eb44874c9d0b40c4dc3c08b76c9d0f8084dc3dd2eb4292d3f435e1e40d0f759bd2b05))))
(br 81
(br 70
(br 107
(k 6 11 0x81a7c8b1cc3288b1cc8ca0a87dae3e3bcf745d0f4d9744c4e29291943d8a2330318c2335981a2cca43cfb351ce87839a24718ca4c31a0a5653181c8c40d0f9290f74881994891c63281)
(br 117
(k 7 10 0x3a62efd1ce2bc0461c1445caf0f0e73e62648ce715e0215ce982ce41cf018f9053e4f71a27698e2623274bf48cbe62e731197c88bc65fa82957232f723ee780aec689014651d18676cc4e24ac92afcd1a688eb44c5a388fc650e4c498c662f03)
(k 7 10 0x48c31a76f7119232e97b8749be164648781c74808769949517e7d7ca164646897e9112a6891e43dd29b1f28aa6e25cbd455ce879f5ee2fc689c4878635f9f48ca1e071324a1963244d0f828bd1955743e02267174050577848c32cddd3151cc809d297859054648c87d3a52e8a9948ca05ee43d1910f929a280a33591a292a331d246878b5a6a718ccc606c3)))
(k 7 12 0xed1da9123a0aeeb2021e606d7878d74ba641a2e77692617e3f5ceed0ed329a5123bd0b09727c3c858d777b9d3242c42cfd4bc3c859fae7226bf409f4415d66b89323a6f0938ec15862e898a6c3f4f91fae7759bc4d9d6d110f44df2859f48c9fa3dd033f52e3f5cec34091d057759ae7ba070f11d8ca1677b9d329503dd0340b0c61922718c8918087bc4c22e0aeb30dd23bd0b09b42d2f0f06580b9cfabd))
(br 94
(k 7 11 0x1c482a1e46ba485a0625c6bc0e324cc4ba6a88b0c8191375bb60a206eb20a3cb0e1e8903b4c382a243cc66068f1de40c9b898246e9938e94bc2d0f2b3036188b1124ca5c466b3036b9054946b9134150f226e7acc0480a0a4951787ba5d665)
(k 6 9 0xf340c4c9a2769033cced4551b130f35f849e0a89bcc91c2d1a9b125344495da855f88f995ce4c5011328b9a31923240d7f251a3411039291324f23808878c9951aeb))))))))
(br 71
(br 155
(br 133
(k 7 12 0x222b51ea74a94186611cd275a9fc1cdea22240a9cb516a3a5faa589839bd4e961889bd43f54ae993a5c399118a9111f282b0c738a52056af5b78e912e139a0a32a58abd416af5414f99c8f58ab0eae1a274bf44448189be40c32c9d41d4b234a94814b8f95abd67ea31d27e8e93460a17a977aaec378f544d461af1944425dae6f5a89c96af524ed13a41863a4cdae264b58986f264d139c654af7)
(br 123
(k 7 11 0x1338ea947691d50d4b151422d4ed988a5688475366b953759bc1ce660e733308518c7531d72f5a9a2a58cc142d5ae1cd3949e67111393a5198e87e98ab57c87d2643d8f931ad6220c625d8ab526a4d63a50df226c6388a85db13)
(br 117
(k 7 12 0x2d499204465ce5aa943a474a066a1d28f9bd238e9da0319d63a2826191c6491ba54afd04aad4564ea4f502a38b862ad4538c55aa045a942ed89be429d127c853a26621db310ed98d649193d52ce4f95084692b55d6a61a3aa3102a711d1768d37a84ae959504c23f4ea1cefda88739c4499ea9632246c327239c5c48cdea1102a70fd3a83d18645c9c73a89171172309cc8cdec39ea95d305)
(k 7 11 0x29cc322e2331d4456afd12e102a71f4c351be4629fa284fe2df131112a3391871989c144cd1589be4fd518b5294fd4164ee71275a8fa2d4a35e849d4b231af1724e91c45fa0a15ecc45d91751851c656ad7037a234b4cd46c31276894b49d338c8a318668c9c458e73374a960aef))))
(br 176
(br 130
(br 82
(k 6 9 0x75c4c93a2e2f62685c0430e163be9622cef1fa39c4e4e23b1711d95ad5ee40429d419391d97a566175c6493a264547e8fd39c9e1645c61c9dd6e9)
(k 7 11 0x95d04d1acc2c8cc0c8189ec0d6a76c4c5195749e164748106f8eaf5ee9b0b5939171578ba26e712f0b518a72d46891d8c88923662a381b0c28e562d5ee52d278b8a78594745c972ec539592056b2789844cf423aa195be445d1d44cc47e8da2257a2d4811bd1b1981b5c47542768852323e67a9523a3a67a76a84a22247cc4d313a449dfb194088cad42266228c37a863274c5c89bb51aeb))
(br 115
(br 124
(k 6 9 0x464c33d666102c311999b5d47173dc4063e25492ad49ea32a38bbac1cd151467f9987d7b8952144d1f480a3442bb5d713)
(k 7 11 0x2f49ace48e9275ec648e9195282d66a8caf49a8998cc7498bb626f71121ee99af48b861d0e4e1cc5f9ee4a98666a58cbf48b84cc5dee2321f532a5938234a59ac7dd62644ca942d4a5938a57b91951af4ed89c041eebd1197bc744e502f551839c9c9c9338ca8c7a91d8cbdd4b0b))
(br 140
(br 124
(k 6 9 0x8aa84970d74697b0b0b55e933264878e8a16bbdc234b5a39334d44ad1e3a10eb56185e91d36a8451a35ae2664cc744caf5eb031fa25e99a54998e80de8781d5cd717651c5d1aeb)
(k 7 11 0x206072d089cd55981a342545f92a2fc7aa56674152bf41eaa3778a53d5137b8f528c7abdcacc4e06bd0970e23794aeb7e81854b3316a52933137b8972fc519478997e753145a9422857a284156b2a3ad5324b12a50887ac91a3dd7a284a20aa873dd326f81c7435d1a26446851c5eb3030a137932f78e8831869714e815e91718617af59fa5c5e8978ebdd4b0b))
(k 7 11 0x1ea28c47cde9aa863a28c899d6a176c0c35e06202bd0fa5ea648120245dea4ca952f0b1d6404f70f5495d6f98b9013dc7bbe6263d50122e89bb452cbd235123b4a5a26721eac54cc7445dd6898c58e9eaf981ad43e6263b41f626f914aa0c75ee0fdac8899a81beb28946c74899d6ed0519f62610f1f475d67abe606bf))))
(br 162
(br 133
(k 7 13 0x39c73a2e4650529c82a33171ea8cb9ce6a30234dea31328ba941bdae529843794a738c81854b19829131194e546f5295cef71ce132b53f8749cea50a5809eab539c9c7ca2244cf530d46468e95288323274b0c6192d465eaa3408654f4519ef25246f50658b8f59f911204a57bc64295863eba57a970f91ded750a460817ba6cf50de4c97ad78c86f0d78cc5e0abb)
(br 123
(br 137
(k 6 7 0x11118af909b7c91d3e696bf14a9a8b588861264b57c85298445d42992d63b191f28c888ad426602a5a58529f4ed2d66ae7)
(k 7 13 0x1ce16a73d0e4e3d6671123a7a89b5094a5047aa027cd2d6a1d6a11d6a3295cf1708b9a3314f5de4f4469db3114ad195852c5e0305105474a5a9a8652c3794b530bd4d8bd7a8bd52d0e2e126518b520c931f282a6aa3759ae52a3482af44989751c76562f48ea4eb511a45e72a324e1d44d3984abf51d30a966719))
(br 117
(br 130
(k 7 9 0x2268d3b4779f33d03a9e52a0de7522626e4e8ba3513310ed4464e2352729c93bb62701157918e789838cf51d12a52bf47e8bbaba362e29c4314e5aa045aa341c4c21c452a593c64898a129c45a964ee9)
(k 7 9 0xfb1116a5f8509854b4d5ce089a9dcec50c34a88d51c662ef90878c9275f873c7c23633175194e0c2504e319232e952bf4528a59a8e717e4d5cf137682d66ae77c88cb9ca59ce61c9c5a97e3b47d73c4e2301))
(k 7 10 0x8ea2319223010a15d92ef9080a3317a59193a64f0511761a463e48d31626405572031f1fb231f223446cd60313519350ff110a38c8a128e26f923e7a8f58b88f9ce32fd2261841254a738cc1666222b514afd0ed2656a44d4b011a280a7228445a96330593b9c14b1709752c8e3229473bb60224ee7232232a37ac8e222f5270a38b891a4f3d4656ad70999cd46c31274ce3212f2774a960aef))))
(br 82
(br 140
(br 129
(k 7 11 0x21cd72271726289c148ba824c94745dfa1d53dabc7430e8e6b8989eb415662e1eed785947829314f4a78a24cce4b9a9efd2ca9ed0e3a6f28249e0a4f499234a8a7a5d682718ec7ca39ae7b9150da38cf6ae35cf755cae0e33d44d055386bc2c711ee5fbd4eb35)
(k 7 11 0xb50d6972020e661ccc39c9e0a49dfae720a24efd4b899c1499bf48bbd546ef23a80873c8c3a6b2a0a7b177e9232821ce669ca7b170ce458e739c9c5a85b53c4e0aeb08b96af551c2c3f6822427ad64184757aa7b418ba1649d3352c4ce8e6f82836cf45e9d66a0b2b526499a16959be3af7))
(k 7 13 0xb6f740d433134442cfd73bd44be429ec047e88f85f9664ee73ac3acb313809013d477a4ed10fd8f86b18e4ebf818f54cd031014bc9e174920a898859d69b808e77a87ba0b1312d688a121675c15363b57f0116a738b585bd4b3391034f61642da242cb57a83d4e6ef25b0b26e02991fa3bceb808a0a5e163dd7e26693bbc93c2c9190193a2e89bae0ae9))
(br 90
(br 124
(k 6 8 0x5fa4a12a878cc0c4950146606c3135a58bf26b198185fa33357bc4c8b93920262cd626296f71ee4096c4ccfd7ba5e878cbac45dd628e1631451e32629be06f5)
(br 76
(k 6 9 0x10b1254f63a1d689cd485d64438953dc2aa1cdf1d8cc0c7ba1606f8ec6606f50da858d726b1310391bd57a3addb01)
(br 140
(k 6 8 0x13d3f43de171d04bcd6b240cd73ad1da0a34518f5498973dc619ae7a8f5acc0cdebd07aa470342d7a1af039a8eb35e0a81)
(k 7 12 0x1033dc49cf780af4ed20a25668c16624150b1db133d642073c4d2775bb602790ed4d6023d64240cbd202234bd98c148fa02edb8810f3181c750542c81903a592e8d0d7828f789891cc606bdac8f50ed8188782cc502890494ea769131d81876cacbf1ae77a243bcdf3d8284f5ae24f1375c14bd3b60222685af5eb39))))
(br 80
(k 7 11 0x11711a147175ec1448c9c123197b85fbe43a8bd37c647c9a22fe4a19ca38ca1e071d20a7c93291927131ee22691a6491af60248c98c742b8999a8f737c660645d0b44c28e063dd263dc7bc0cdf197c853d5c8b8f745d7b2114e8ba8e0ad72068088c88bcc53d10e8bc64df038e84f633030558ca4df222d1722e53a4c4765681a464662e6f82bac49e063dcf9899054d9030e789c04acc15d6ed)
(br 83
(k 6 8 0xbd09137c7633030d78cc2c819196180de6d8cc0dae45c8bc652775c144b91744d0b518829f276c4dd6e7)
(br 81
(br 130
(k 6 10 0x61875bb4c3808eb1d7172468fa2e89b0dd230da28d0c3ac92125674a27393495f4cc759887525c68a363a890e70eb231bd8695)
(k 7 10 0x899ae22587032270b1fa8e903768e95e8e91d70142c1ad86759af0346c8c4b875186957c8f94086f186815e88bbacd720281b0c759f27b9351be0685c751b191ea3b6263d5137b9033ddd6bf1fa4646891361c0461c551a2470144c3793940bd57a203137688bbacf5186454fa76c4df2e7))
(k 5 8 0x12311276c0c405d63ac9b8c8137198b9daeb82840a6a76c0d7ebb)))))))))
(br 155
(br 64
(br 124
(br 87
(k 6 9 0x4cc8794556632f70ad3d6aa2d4fa0e6b562c1c7e98a82a1e574319334194661d2e32eb12e1f64a35d5a62899b14ad8c9191869718ab57a84cd1b1974c2c8c87498b173b47d468f54644ab156b13)
(k 7 14 0x3d4c503ec2cc57aa5c7a8c344d2e22661a5e1e1871707d799870f0fa465222fd3618a792fcb539c4dd6a71ea898c3878c32329b7b8bf12217f19314e6a721e29e0a9b75ab435d13045cb57e91a73759862b5af1925a368bf39cb55692d3ebd6a23f43f5d66bc643eba43e90f42e5af53a86bc64710cae9226759866ba5429dd639d866bab47397e4b9f67aa3))
(br 140
(br 130
(k 7 11 0x29cb54cc4382b662871554622c3a916731554eeb08b08d3f512b5518a33ad4e16a53a1d5ad71175689f1d6939ae98ab4924c4d73ad169b044d12d73a67a1ec9f7e95122d1a1ae27e8a989255aaf06f1855a21c9b27e7a4f4d10617ea546894e52cbb2bceb8bab6a21ae49ceb74cf425ce254c9f0e651b9d2afd3a83cceb9eba516a5)
(br 136
(k 6 10 0x489366194af31ae1ee97619361af517a89729c9b44af42a33f24b332272743dea79830e7f257bab47b8a19e6f7a0857936f712f133d8f34f8bb49ca33ddcefd)
(br 154
(k 5 10 0x12e5d8f5074a8c977a9d67f0b1315d95f0727a628c356a4a4f451af4eaf71e613661bcd2f0f)
(k 7 11 0x4bc12f0b74cf46d0e926a3448c74c5ce74abf461a5e79a2e2ee164bc7ea0f170bb73bcc5dc2ea22eceb49e7645e1ead21e7ba0e3d4e9136f7858176d77ea0f170a728dfa7bb9c5293661bceb2bd09b245e630c1d2bb99b5cf31455658626ca56bbdc568e95ebd616294af31531838d70e951bac51899946d750d4ae714a5793626dd7233cdfb41))))
(br 116
(k 6 9 0x35ceb44c528fd51c2c5e94b0f08b0af1711743caaa775843e2ea324e75a1ea76b83f62eeb11b0b1fa469452575985c3d5e093d05fa7510b2170f6b841a2d2343dd629cd193cf54b05)
(br 156
(k 6 9 0x3abd439c5297b237a9db0707b946bd92c2c3ccf73be621ce5f9eeed6887ba5c79ad58a2fc45ad5eb110a32d4eb96a7a25a5e9db314488bcc55b05)
(br 172
(br 136
(k 7 11 0x164939ef250e64595a578735190f3f52ef50fd568fd25449e1ead3ccc44cd0f3dd364fd2d8588796af3938f74fd277788713e9b2ca697eb445ab144c4c5798af15f4b15f271ee7989f42dfa97328af2629b35e0a3bc6b90b3bd866f0977abcd6a89)
(k 7 11 0x22efd03ce1e6993c1496935878e743c4696b137e87509b7e8f2d12a21a61ead02f5165ac9e468b88d25c39edeb589a260b311fa44d071e70f0d73794ea8c155a545ea1135abf45aab42d54e44cd74b936bd06f29c8b2d6626bc151241d8b21))
(k 7 12 0xeb8ba461e675c8e4e878bd234ed89c149a8c57689aa82f38782be6a89838691d65d9cf3182c843b5a22d58a3b4768a3569a45f94628d6a7d1e61373343e0a3dcef5acc51311048d0f0a74b96b1344a8212f1376bf6621ee1eead315db1304495ac379c3c3f4ad2f6630790830e1ead136d10f73e98a68a64519366195e28c44dfa79ad43de26bf3984dafd7642c858bd61bdcf34ba262369))))))
(br 57
(br 82
(br 116
(k 6 7 0xf70eb8bbf45667e26695468289bcd130d070b24e30e6623b2724f33798418794accc539a3278584191653c5c53c9dd705)
(br 140
(k 6 9 0x39d0722273c4c7bc2c3ad27539164cbcc7a9fa778a0a2333839ee24e0f28b99d65e73120a7e90575927799334fe16445351a24cd4def431277385392ae77ea1649de71f)
(k 7 10 0x1e5de89bf489bdc2d4b23cc1c9c883a0a444e77e9e66211189bf43f66273c1e92951117788bbf4799fa77c457e20f312273982ab477a4e445ee8583b51d93afe0e13645ccd2782b44859110ef8b87988d641a2ef88d2418e23395f88ec4d1124f0b5a91144c88c2c90a22165fa446175920e89a1621cbf93d2485ce5cef5)))
(br 90
(br 136
(k 6 9 0xfd51b9c93a7707025499a0c9e7661bbc61a26475ea99868d645392e4ad24f593c2c488f54c8c5091226ce45c9d4e344f53bc68a327aa2d2ef3)
(k 7 11 0xbd18b1d1198b9195e9491124ce27590eb3ceb3198ebf49a8af49e3b072724fe330b06f9888b88989cc4d1ac84a95a6f9c91f296d7504998f393d64eb8cc1441d0b9295a0c399bcc5192a56bae3246437c2dea42c7a89557c1c4395e5392f1362be420b3118af989862abe0eed))
(br 81
(br 136
(k 5 8 0x7ea3e89b9c31c1c9f8c6f70e77a986ef27e779193d4ef4b9133d5cf0b)
(br 55
(k 6 8 0xf91df053dc7a9de11ae9232f912b0575c5c4c62e829f245e77070f5738a08e9aca347abe47bc76322b4953a60b0b)
(k 7 10 0x46c5c4663af723b0711a318952362ef90ea4a9193a4d146c141ee85c657a2643dd33198e846c660a4544ccf48aab473a0e8ba16f53142454e255861ea62dad33197c97429cc356a0a123195e87c9f4969073de3245cc382a24ea4948c9d317216464e982b0c0e4e944b451a0eb7c9ee8387a9f33f1def785c653335)))
(br 83
(k 7 10 0xf93cc122f91f2fd9fc2c3b64e798fd3b425626f975afc8891931431626f93f5d6e70444ed44d14224ed79c844490b1da88a24eafd9387c9d242cfd3aa543f4ea899983b47544a727cc4c1bd2a1bd13191352fc6f44ba5d705)
(k 7 10 0x2f41be823ddf28d06f0f7379da8d4dc144891abf10b5e9173460a174690f244af62244df227e7b9f31376a5c444619073dceaf94a907226f93dd1a2a6f742c85bf52e224ad08b1746f8c95a74a3474837bf4ea45c749746f46a560aaf)))))
(br 136
(br 75
(k 7 10 0x3f451be4c344c6b834ad491a8deaef16a5694616a7b28e863144cc66264951961bdc2bc4aad5063d47ac9c233355abde26254f70895e8faf56187d3f4f71eec318a26cc3a18faf551c2c8c91948876ab4859f2b526c5393276a44689f6260795ec65860faa70bd44ad5eaf3)
(k 7 11 0x1367a9596b8f561ccc46536f718635cc387a2c828b5233457babc51845a9c629de73a8dea28c4dbdd8618aed3dd5f4b1ee1467d2b5862843f9ee21d46ad6b87d7ac5428536284232c379a7c4655a0d23bcf64fbb5429b3f873d2cbf1ce464f5799ac4dc14ef30d161597ec2c5651376c1c61bdc8cc155f27))
(br 124
(br 117
(k 6 10 0x1d547171324d4ed43c4c2850e4d88722e4f1194f4753162e6f51d2c0de44dda9b5094e610c33b55a12189b154e85)
(br 97
(k 6 8 0x42c5ac4c8b16a4543fa7d5a53c3c4555af708c975051138ca6ae78aa8c1191bd2b0f538f712a3ec2d4624b0b4656a97)
(k 7 11 0x3dd3322e539329b2447d2b22b519315363a53d4543cd2f19488a33e97425d6a234994d84bad52229c3aa7a628bf3ccba9728cfb3512e142488fa9712150a6deeed0e7458314fa51d36a78788344c5396af34b91744d0b1353160f4b25a4b4de970df1551bd41fe6625c6f5090f3dc9f25d5a1163792f0f538974543f448c667a11b196295d4cd178a97546d7)))
(br 118
(k 5 7 0x115414142f78ad24579fa828578914bd4ce711a4bbf62721)
(br 130
(k 7 13 0x5522e689a4579d66b8284d2af30da35909b2bceb5085451a50944aa2bcd71af1708d6b942eb1ae285d741a28af3acc3093ab4bd0c28d4d8ad2355e28cbd2b587431274d95e1d437a35d6a10939eebd508875688b46b5eb3191ae0ff276184590eeb176d750834bac8bb5c42d2e37b0d461d656545859bcac92a5d037d04d23ad0baca355ee9)
(br 94
(k 6 8 0x1070a14dc4c56942eb35c25d12f522685a1e51942e91363ddae43cf7619ea1d27bb5cc33d68244c50a6c3dd2ec31fa7bb5eb319)
(k 7 11 0x123133ada321075aede6344c37bc6444ceb3dd0b5190b57ba441e428a8c33ac759aebb1faaf20e7ea8c518319bd5ef78c8a30fd85abdd34110b3be2a2347a8759764bc4de735908913d4839e63cdee8d15e619ae488a344cc31df0b0c34b976f3968f32ecda15e759aebb46cd63299))))))))
(br 64
(br 169
(br 140
(br 124
(k 7 12 0x14eeb35caf2268ba0e6ba6c10e39a9dd629cb5619ae28cbb4d8e91fac557d143a5d66b9863ad6a11a41a544ca6d5e5515e538a312e81a9cca4f4fd4a8d744ceb20e899ae758c37bd2c29c9a731ae89c0d5a911039694b1cc5f92a51c0d5af5)
(br 130
(br 82
(k 6 10 0x5f22c9a8d2f4378c21cc5b184bead11a7e97a6888ba66fd4a86f24ed129c6156d442b48fa5e8712e819c6620dead6b92f758afa3875a9cb5346273d)
(k 7 9 0x29cb520e898973bc399170793a6c8b9175196a4f54e24c8726c1cea7a18a72d5339897d5aeb09b1148b518818eb40e7a6d5383f512a325d6a1bcb50eb5397d5ad709510368ad67a12e4aad5fa5445a97c389d28b468d713f454c46b89fa288d9897d5aaf))
(br 154
(k 6 9 0x7389739ceaf715e2bcd7999ef071d67a95715f0710e1d546d791c0c5d92e21d033a456bdd5e12ef7899573a451b9cf77a8bb10f030a54196a4bbddaf0b)
(k 7 11 0x1eef511a3dd5b071ea919e7030c345d2a1855afd068a0c9726874a551a1ccbb56c2c918f78b84da8d273de0e1c4f548e062067bb5cf5858f709779843986e7918a528c51ab49b8bbf493c1c7a9e691c0eb2bd24e123272bde67b84c4e33d17a56a7b23262489eaf3818913d4485ae748e935e7aa514a41d37233cc5442b47137cf54ae77e83dd1aaf056cf606295eed715a5ebd61741))))
(br 130
(k 7 12 0x899ae8915e3ad4ef90d749e3e2260e41c8bb5c3ae2e5ac4e721598bb5d137cab49c891a268b8b593d647690745d13ac9139c97d5a20eb50ed2d45fa9e26eb14e20c7ec1d6ad722e5391a5ea6c4590335c93c1ed65d881c7dfa3b49712e2dad626af44cc49389b1daaf07eabd13691079190789d6662d1266578af2964e26693a95de176d7041abe5727858af29cd18985294e28dde7ec5dd6e9)
(br 124
(k 6 11 0xe920685a0e21681c7d0744d5a3ac4bc4d8a42cc57aad48391f20690a6b5589afc758a32b5ae7a892a8c5395a51bd60e26aa3125518c553bac56bde26e7)
(k 7 10 0x4e475a63232d4226629cafc57a267389b5fc1d0b10b9c9179891345d7e4c4928a38593589ce5cef52b20af56646296a373c1c41c9791883c8d6b139889390b4bc8dd2fd044d664a112e77a9d23dc5f8f55abcc9e98a4d453af5eae70c57bbb6261af3d0b57bb15253a61618a49e463d4fda5ad42b5eabf0fd3147f7a89a9faf551b9e0f21))))
(br 140
(br 86
(br 130
(k 6 10 0x49c5d89b93c5c50d33398eb20eafa588bcc51f1ad7645cd12d64e49d4b1bcb56b92429641bcce61a29b7b97642c5abcd5e49d2b45dd610ea524c9b27e665f)
(k 7 12 0x30e866bc5c2d90ee705b2edcef3095bde866bc2c41cf78b9e62eca3738f785af49186ba8e2e39cf387899c5d23242f3838a385d041af070e65dc2d0f448af3ad0f1174dbdd8b35296898f33ad7e0e69126dee39d0711262bcc619cef743852e1f3117e8b8579367b0f23789b41b0dee244c373d0c2d5337bb5c899eec57a90f4fd133de1711))
(br 94
(k 6 8 0x12ee928c738f54ba9c4b94621c4bb0c4bb5d4e1d2a34d9940de9b5288b5388d22f0b14ae721673b0d467112e2d485a5d4e89)
(br 126
(k 6 9 0x1e6870737390f23ef344d2ea709512e8988887829f2a3061bdd053e50644cf34b8891c51aaf12a1cf17276998e991d04e2a5)
(k 7 10 0x3cd0b44425d4e57be42da167c89511673a16a582cf48f9d244a2220e859ad433a5f252c419cc971163ad4e5ac167a5d0e79aa2218a732ee163a5f20e65dbe414b331ce4fc9ef650d1f35e2f059e9b43166a0c59abcc62c5dee45d230afa0bce0e1aeef0d66b8af62bde160d6eb2bc57946d715ec57c8a3146d709751a6c26a942fabe0a8d))))
(br 116
(k 6 9 0x92c2c216a312e85a9d7a25a977cc3c116a5779d649c52bbe3e25e2629c611367ea5c5294f278786f29e1705)
(br 124
(k 6 8 0x1336bc1c0e64ba9e0b1311a7e89b3f50b3ec944b897579133adce41c5392f135ab14859075f81f6268ba8dce0fa57d2c9ea5a4b4fa978790f25b0b3156af5)
(br 156
(k 6 10 0x13573bd42b4f53b57e17af53b56a26a51bd5cf070f573c2c7a8ad3d57e0f2ad73931344c514b4498af55ac445e8af136ef44cd79e92a21699c1cef44d5b05)
(br 76
(k 5 9 0x1ee83a16b54486d2f5ea2d4ed62c8416af742d12628c57a9a311)
(br 68
(k 7 10 0xb583bb41bc89ad473a58f744c579af0f4b846b4477937175d90f0af46c9c7691ad114b25d2746c4c4f8551251abbbcc141165ac8e0e48e162b4f514e4baf61e4c60b2110f14b25e86b57a85f9948590b37ad64a3acf71318297e5ad2c3794b5a8eb26d7e730de26d7ebb23e3de4a1da7ebdc8fbccef9890b62a5ed311)
(k 5 8 0xb2c443d60e8f8f5316422aa3d6863f49b8fb4622414fd2542ee0a7ea1ead3166279))))))))
(br 130
(br 116
(k 5 7 0x29c3ad0b539d425e2685af43ad0b5386f29cba952268f8bf1d6345e685a0c9e9e64ea5)
(br 68
(k 6 11 0x1de899a45794e7525e3ccef93888cce0e137333ae2e0a725dda752f48d89cc485897899e66b0c345d1a4d8a5c5ca1c2cded717646511999073be961e73112688c664f1f)
(br 86
(k 6 10 0x2828d30850506a52622ed278f9ae8d24c64a192145c4dc9e0e898a1c9e0241d1398a3e6912a3b493d045ea8d1a15ca74387ed9d2e79)
(k 7 12 0x404d11a2a3135579474d546499274cca3328a31173b62645e16af80889a8da28d0c354d179e93317b27a8a821a48c8d271809270e223f3d3686146c65a2a50fd28ca50a598a34f215e8b1257d16a930723c9268d2a220c8d2486f1268d308f2a523e93a2e08d3f6a73147d0e4cd1f8590b3c9d63214399c65f295))))
(br 115
(br 82
(k 6 9 0x3f488a543be2283b4445876c7d1a5c4773b47d3c933010a1a3f0141c3691af7689351fb41388f720e859bc88a16f328288c7d2b19)
(k 7 10 0x7ca2283a169512a3bb1444df297065469222028d26446b45062444d48bbe6024d6328d3884697a7922e23626f911a85a64fa23f1d1193ac44445197ba0e85a648ba264ce0ef94aa8c226ed0fd3a9db113c88fa549f8999d7114a9d4bd8c8495fa8c98b3312aeb7c9333ac3d67f0b11375b1532a7))
(br 95
(k 7 10 0xa0bdcf30eb8c9d27b8a329e0f1d1222b48fc04f20ef48ab4d21ee50ddea31e6a73ac443bcea45c7bc4d0746893c1ceb53875c056a11aeb56bb412eb529c4892a46d54759ee7d8983ea26a383be43be223cc3cbde261a45052a79838ed45c8b9a6023dd411ef1d10f1123af38c9d2a5)
(br 90
(k 7 11 0x52d1349e2244c93c460221ca745df2eb11776875a8c51927a5b0e22ef14b7a862d2e324663e28e93abc7591993888c9e96a727e9789bcc444f9223411f3199993344d1d3b4f3938c53bc8b91d3e4eda9a76a323a7687d2b495238a5112ed53c9c7c927234713167618af9a987d315e6afa5c1c7aa2244499808f57ca8235c4ba3e29c97a1cfe330b)
(br 140
(k 7 11 0x2164750b889f245c6f519d4bd0c52e97a991de79a2e474c322333187177b9414760e41d17286f785a947c9de14a5e9f3171178e9f3137b8f747c458a577c9de645c47e227c94a50d1f3a57b3f85a5c8fa267b8f7838eb146d71af010d7a5c1ca0a624d4a5a1bde2e3dd1309957a3a0deafa0c1de64cd3f0a5359ae2bc634fd8af78594742c99bdd071af170716b90762abdf28d)
(k 4 6 0x3d4f9222ef0a9c9e26f31113c9327c97b0b))))))))))))))
(br 104
(br 90
(br 82
(br 140
(br 106
(k 6 9 0x184594f4eb07322e0e85bbc2850e2348322e1e21a87a26a77589311a40a9c8f212879390f4bbcc4b51da59171a44ea054611e43c9d1d5f850a1e2612e2cd166911e439c67b03)
(br 136
(k 4 6 0x10b1032d4745fab2758eb79824d05ef0d)
(br 156
(k 5 8 0x11a813cceb10d798a9a3cab20e9d0e25fc36071d0a32fe0741)
(k 7 12 0x8590b348db3d041ca5357ba067991385a74798870da8f81c74828ae979038588b20cd24a50544cebae9038e8591a494a162068b244d33d0f3206699ec76ea5d236aa966479511e6899d729ae853853ca4ba7323e9490b39a1ca19e62b8da9712975a4e36a3e7a41cf73cc8185f7bca42fe067bd04799ef2f27689c2d3a1e640e86731669d127799d65152981a3e3a40c97bccf728a93c161a71))))
(br 132
(br 119
(k 7 10 0x1555142fca338cd45197f110ba1748ba4e28e36979c66a25c818e71f49e0b3d2361cf4b25e3e14639cdcab1122ab212c8971cea338a749e22ca33ac8da3e9723f032aaa5a6f27abd3446d2e28a2ac8f9ec0d27829270719ea5e6f1d)
(k 7 11 0x8ba6eeb09d2790141ce64f4f34044ec4d2e7129a8e8599c4917387aa274d2571d25f3d7984c6ca475294350e5fc8c9ec1607270872455e458e621a6909786c75e611f4d4f44365e8e9aa871294be7a869aa4f63abf14d8f92f9ec1606b70871ad5e26ef5519010a394bd4e62364f60a6720a5353d489cc4f5ea82abe4e2b24ea528729211f1f9ec16070b))
(br 148
(br 129
(k 7 11 0x8fa1aeb21af512f131aa44d671ee8b2e8eb44c12e3a89d9c7b94e4938d0c2fe7210f38a5c8730a821cc46a0482a1e715395d4f51d05d235eb4d35523270878fa1a4351f938f706b2e88f28ce3670a321d020f759cdf4148cd6497ac2c1dd1647888a167d234939c60a2c693a3c7a92786a0dee0f539a448ea4e504e68f0e24e49139a5d7e4c51f4348f8e50eb7)
(k 7 10 0x25b3b4e42acce21d5e4f4ab39c9c979375192f2ae21a499ba8e7221c731ae4ef522644e4e4bd350e29ca3497a269ea1b2780bac47511415134b911435d611a39916a72dc5ba5e1e414f50971cd4f1393bcc7a86949e1a4146ac044694b49dab13a290f4dd5d16e50c86cecf338a5ca196f4b49e5ef7))
(br 156
(k 7 12 0x1d60973ad1a93b9e2628d2715eb7838af1024491d2ca8e16f522625c85a8d131568d90b44dab6d4688dbace72270b96875a4ee78686aa370b2173d2172d23639c204aba5c1d4675a3513011d693839c9e0e859372748ea1689889333ae1af31418e90d1134e95f44c7491a2f0146883a1a80cbc4bc4c21daabf17f1f2a66abce4e4343ec743550d4391e3d51d2cafd6e434f511f3d1aa86a1c8ba8e1703)
(br 68
(k 7 12 0x22f31096bbe0611b49ddf0724e43a26575470b0e224f2352dab03a4c742362643d1b52d038e88d123a5a4e0c34d81bbe63050f341cf72370b2969390742ce6efa688f9e67323c799ee77a74e32108d38849d663ecf5ab010639a89db5496cde16296a33dc2ae630325aeb7790b20638a754e063a5cd481c2c1d75b40d0e40d7e90c9c2fdd64587d51bbe5711)
(k 6 10 0x12120a46e068690d90d347b8f31070b43642d528246cab356562dd0b86c4488893c75054466e06f52e071d44485c16361de81c7477c143ec455620e2dd2752e071d445ab49))))))
(br 106
(br 117
(br 126
(k 6 10 0x11147d1308143c644eabc47d1248cd249d1f439ee970848818cc7d0e61c46c6626a711a13747e771913748ea3094087d3491722f3922f033c93748c4463e8bd6c91a6e692228ec0d12a3)
(k 7 9 0x2324661af32524d449c9c2265aef88bdc8ea528892946821d428f11143a5e4e0f221d2e2568751c45de13a8f28c51a5caca3a9493f49e22878cc0c13a81978408faa30e32f95838a7626434ad08723cf24bd133891f40a763309))
(br 87
(br 123
(k 5 7 0x85a0a8890d2430b414435424bc46b2690818d2973e87d4e899c3d0b40ca5a4e81c4d2329)
(k 7 11 0x212810fa232878ea84484a321c8178a74899278082de532f06b94cf48fc85e2910a10f64090e9d8c848e4e78a44899e29d84c1c439020b73e9a48114549e528c895c144a56f2f849c52e21a613c5490819ece41ec873090d3a8750f6699ec654242440a8c465031323242e12874e852e3b4908f8fab78e91f93a272924e5bc252303))
(br 132
(br 72
(k 6 8 0x16e7ec3c7393b878b73f6967315a48c89c2dfa29c8f79c9c126bf4ebc44ade69725eacaaa918878587d2b56f03)
(br 67
(k 6 7 0xa727413b1393b9c2ed3a4e4bb11f40bc5470b08b538814e90d4ac8ca57274bbcc47d254654622240c9c80a528fadd2e5550b4653b03)
(k 7 11 0x12782c0c3f47f59a4c20e935f87f24e269d1174de163c5cea3082c9e064bd2b79a5c20a5f9052fdfa895387ea05462272717e3f697070fe93b9d2624ef316e4164f034b91b3cd0349d0b117819e7192071f093909352323f94f3b24d7f07093a25563d9261dd0739ca740c4d3a73)))
(br 137
(k 7 12 0x9d1fa1fc7327294c0d1aab1122247ece5024047ba072b46a8c1fe0e1fd277389d7ba4c2742336d79a84a2a32a793834bf546112a327576274a128dee1fa8ca8c8891d8ca86068712987856529879594a64eab808ab7e8a593504f73d652993a4dee23a94aae0691)
(k 7 10 0x10b40cfd2061661701049bcd23839013cd23818919d4a726aab2de17492060ab2ecf4b3a868fab6032904bafdde878f1486165260e252ab13d559ac27b494a56ebf81879a2cbb28c50c0c77893798949f606518ef41d0b3cc78a928cc0d4269105779273bde62ee0e2eca38592b3bc37d1c95a971181a250f1d)))))
(br 130
(br 87
(k 7 11 0x5b87d4c51d2ea5444c5d3e8819bcb78e9c428a712dd2781a168108eca4ab4a8ea13151686f70f70342d031914225ca129a16f2f9ea060709085bc4fa22d071ad021fa4a50d3c4e3034b91942488a06acc34a6bc54249c408ad81c64218de8fc2c9b956fd4a9a44095688878bdc49e9a88c0cfe424849b51d38884a3a712134d85884a044ba4e83aadfa89)
(br 132
(k 7 11 0x2b4103539767a25ca77e9272ed0356a044a42ecf6068f1e685a3e47d1d4addef107ea249e9fa815193549cef3f47ea047b4b8fd08f2ecf4444fd3aa2423e359767a42dfa815390b25c93569cc12eb7818a323e1613db190f2f49c1e2408d33d93bcc55d470b958439cea324c1a4fe0ea81389fa9789898a8a25e7a811768192e8f093abbc4819315453d93aadde7d)
(k 7 11 0x10d04bbcd0338ca4490f13e92e3cc78c0d2a509a428e49c7ce62ed03479e2890892568d5183facd261cea30fe6113573a1622479469cc339594a4933fc9c93c0d5611d7ea24559a48e8e3294b8939e43891b2914639d2e42d761a52f81a047e8f3232fda58e799959464a793927819cd0f13)))
(br 136
(br 52
(k 7 11 0x44cfa8c984890958e875d955a7315e7a89784909568a31e6978e821d12a324ea593b44dee24ef544de6977ecdc7e877a4c7e83a9cdde978488c8f7779fa932129775c6ca692e1fa8ca5cc221c9325ceb0d1fa1124ac0d5e43d2725cb2d2c146efa5a25ea25c7ea2612ab0b742cfa25ca324eae9f61a10ef73cc4b92a25deeaf09779c255b29)
(br 64
(br 132
(k 5 7 0x1ec51c2cad07d7592f39e4e1e6e77789b90351d56169d1133d91f44e16fd)
(k 7 12 0x434a1acc2ca5a8ae71ce8590b40e523f50b449f442d46225fa5150d16e93a17292171924e7ea16898190b0fa4b9ec97a82859313dc643da16897babc39e1a4d5279482850dac8ab273bc3d9031ee62fd3c89d0c615dde7d3f5120a32fcf74e8adb295c4ecbc2864a696f79890d276b22768a7b8cbac274c2a58e62749bbf5124cc85cfd4b10d53c9e522254d27442e6efd216898de2752979c3672f5))
(k 7 10 0x438eb1f4f594a54438878ca743d652252a323c9d849c45192629d1e24ee723d560f67311e3be1223dea1d6819ee62874e9e42ad12284492244b8e6868794653b134387b87bc354319156895788e8fa8f14e4bc6c3ca742fcf78c9591ee7ed04e73cc35d60fa75877cdd0f1d24e858e752dde9d29689bf61275)))
(br 142
(br 52
(br 126
(k 5 8 0x254438b75f92a47cca9710944a8c4252177a26425471b0fa52c37c4ca3449512252aab)
(br 120
(k 6 9 0x4bbcc92a32acc3ca18a6d0e8e5b8bf8c88d1225192a5dacc0c5ba32284a3146489434a976b30b216778a39185dac8a15b87f13f4ad2ef324a9ebbd2709)
(k 7 11 0xef3cc928dea396f0312a49c1c16ef3878a1254a3859494660e25e133714b42dea1265ba5de650c51c2c928a32ed654711f1f52ab781ca405b9cd2e918185ba86131b10351884c0d4221325252849c52f0d26641e4e495592261e49d0b0fb09779470fb231224a9bc9e885c652a469741f4af4aade06ab)))
(br 70
(k 7 12 0x85a261c61af307f8989528e16f514e4a84b8be438e7472dce20d72548c0c5392a29c952cd0e43486bace24952319081afd3a41d4644c5f94703948bf44c40e52a33e8799ea2fe07294884ec4c869294b93abf252a3759643f556097a5aac951072f926a37a9032b2fd7584ebf44ec1c5d878cd5470b094d2cf1a38f191c0d0e89)
(k 7 9 0x872bd3a2fc738fd4b8fd3ad27132cce478a0644cbf272a17584e9e29ca850e48c6478a0e2b291c9c25cab91bbe0621d13859372368192355c4cada0646d4ebf7ea248f91e2acfa24d592bc389f48cbac2ad123c48f509233d35839216819de511263bdd72f0a125de647dd681d2c1ac97799d62cd0d22606224a177d650f09)))
(br 148
(br 70
(k 7 11 0x232f342cf715a8fc0cae8e256c04868fa1c493ab4f312ef72be496330348c4c274489c4aec95ee81913206bf2aea3a8cf78688728c5194e551f49180bac49c39d0e061ef671ce7bacca696653c9c4dce624e81aac9748d0c55946246864b4fa3dc39d1d675f898b717539073999ee81c948990e399133dca31cd022aca3244871ccd74d859034cc1ee81d7cbf4d0d64386f519c61af5)
(br 122
(k 7 12 0x81adc1767a799cf2720639c8493a2ecf52d5364e40d6f170579f496d9e4e2ac8b9ee4e5cea325c3dabe87130e7518f740cfe29ceb3dce7939033dd6f0d2061cd4e1cca74e84b4b2358fa910fa9509292a755e12d24c0c2ea7aa6bc4a6ce5470b)
(br 132
(k 6 10 0x2b487a3679a273d73cd444e9a9e9e6435cf27069438975f86979adc44caaa1ca356881c9513a6840d5a3ea448f2742ae5d1f5e281a8e7b0b)
(k 7 10 0x1eead81c642e90b56c04988d215b0148856a4448bdd03af850e330399c4c5654649d224f5591f5e247cb74641756f311478cc4c8ca1a4650f8986b8fc9e060fb0b15a44cfb011229685f4953a50c81cc55b1912f0d7babc4b44d6629d7b89e9749d818465225d24e389f60213a53c9cbac661aeb))))
(br 154
(br 70
(k 5 8 0x101524404fa4e89c92e7d0973ebf55626f0b21673c048cbcce713048a75ee45dfa4647323e02eb)
(br 132
(k 7 12 0x44ceb15c44dd67b20228d337793d1f451ab49d0fa9775cbc464a5c9d13a98ad27a7d97bcc4395e23c978d689a448720289abe4e28c875d889a7487a6ea339843a8c9ea7443937519f5e30b073538838a325e273912e710ba25ce33d3e8a58fb070fb1308e50c953a244a71d69321c43a8d5ae7)
(k 6 7 0x2b23ad139cbf43f4569e6b242c568e73ec4ca28e789bae73010917b89d7990b13a56bdd5e2744e95af7405d719)))
(k 7 10 0xab7e9a47e8d34915a7e8fd918929fa9d79c64519220ef91a8cbe43445ce69391724e28cbe2750f2381bf4f24356512585d44d2f51fa3f4ad869012070d3c90d237019c8275fb5910f40d7e7b926f313a808a30bf28cb29d23dfa86c8e32eb))))))))
(br 86
(br 132
(br 130
(k 7 10 0x14303073778ef0f23f53340c2cd54d826e663fa0542bb1519b8949294bdaa87818870e6454733e90f37081a587320667177784f5028da528526aa889350c55cea30e21f4731de57308e72c929129799de57206779cca8a1eab348f323e252b795c0daa97)
(br 106
(k 7 10 0x136938f2f3136eb09728e06ab0eb2ad3a156654889aa449d3c9350d63cbcd2f0f1563ac9b216871d649aec206621e5669d12345dd681a8d064bd2340c3590e3cbcd2f19113464797584990e898f27f22aeb4887146479a1c48e0286a3e794b93542c45d0f9a9e440c644e919a88790f3198abad46e7)
(br 82
(k 6 9 0xa305787a5c51aac51b9c20d464b8ab4886b2bc9ea02a340840a8c5186b418e628c7355a44164da3092f39d2297acc643ad5ea1)
(br 136
(k 6 10 0x3ca7420c870b27f1e53ae713aab0e721e73a2a978d88aa8ca11de979b849de677a5ce7949033bca3559a40c326e96794e8795191321e7928d5626ea30eb3be5e4de169d5087f26aeb28dce81)
(k 7 11 0x1de3bd46ab21e555225f5553f846d3352eaaef51b9c51a623acd62449d28c3cceb9e8eb4ea0279878aac9c9d0ef8ba0ea35584de16a3176f350843a267f3aca590a5564e75a44aa9423c8eb143391434b279173ad0142a8dcf35)))))
(br 117
(br 140
(br 106
(k 5 7 0x1599bc852e27c27a7752a5e1ef3117578875191114a46c8d2f03)
(k 7 11 0x2750140d0d1e625c9112e790f248a8e468d22e7994380a1a23673c044394703a0a942053a122a5050d2f0f26a3428c9d87a05ee1ce8180cd43c898a3e694b8831e4a1408e714a978d825cc2f78687913b4351f284f24cd143c87ba0cbb314ec447e9ee1314bbf43d83da852228662f74e8a12824b9312629710e9146bf66e25c5189da349f4bbf44d857519534bbde360979bc849f9398bbde1aed))
(br 115
(k 6 10 0x504990ff5909aa4e794ec44a484ebb49aa7298b562a0f2ed11728d4a28daa28ddb39868a1c349ca2aa324e86a4a9d88bdc9a88fce5461a49911f48d393ca8e1b01)
(k 7 11 0x21aa521a43622d521a3be2a80a648684f9e4697690d52903434869e5aa4350120271202ef4c84e62644e6e8dbf4acc3428c978d8792661b0146c8c1fdda0991a4feed8a891b54ed818f33dc4e8a36a8d57bbbe222b2f34441feb225c3fd65e73713225eb32386a8408b9e70daca94d514646cd54bc44d24d41e75990b5480c44f21aa86d441c47f6ac5447e22868971e4fe9d1234bc05330f)))
(br 87
(br 130
(k 7 12 0x1bcfe4d90f4b9845ba4e204a57b8a585881a16a526cde4905bcc4a54a903106a53886d508a2c0ca29333dd0398a0c3dc6ac0c92a140c648f8fd3dd0b9b87f26c89c2daa0c2950a399a164344ad4dee49e06830d581a5c4348ba0440d0dee35440d0e06a18c91949c39bf493c2c98a662864e1fc6aa1a9b95bdeb249c43a4e4bc0c215464ad314a9364bbde5269)
(br 80
(k 6 9 0x1154d4b749c4cd0e5188124e7f89c6414b192630da089d889da10f2744c1a67a2751789c65ab03216216819a90d2049d888691667f0f61ec81a9c65da1023fa6476a2285cdc4cc3daaf7)
(k 7 11 0x1590f79bc44d50b749e064ccc342c356573b7bca46a859b54938989675999859cdc2cd3199b5696ed8393149d1127aa5a944a90ed58195951493a44a196f312633507b4089534c448b891a1bb497869a98492458685a95ef1914a44d322ddaa4a43996e993565a1113b4f71326a529db538c891a644e86986c44ed1224c51349cb787ca41a56e2450f9384a90f458cb560697)))
(br 97
(br 81
(k 7 10 0x7b89d81c44819eed52024050b7789cc65ee2929cc8c87ca48b9aa47d134c6531981a3440c922c8870efa1bdc1248577cdcd24a440e5259094d46064a50a694688d081c65ef1b1df3727a40e924f47bd24fa10f03a2ab2d53cc148091912246d1c7e931468598cc5e0645ddeab088a1b390ed8cc55ee2051514a469033915612224ca48ba3f3940d2e022ac491e421cd21f5313cc54436b21de6994a160ae7)
(br 78
(k 6 10 0xef24ef31022cc819aa22245daf7081265ee46490a32991e6262a7819ef11354f30f06ac6445e327b0f27f81aac4450f798167298992986bb4499363fc4448c65eee7)
(k 7 12 0x43c0c7e8ed79a1649c94a2e42d0e599cc1ce6a7691594a0dee4a607191fa2031b14180c9e16354ed13242e934126293a272911394c6606ab1560b332ca459c6449d0301237157bb9c466021e68192f80a3480a96823cc45632f70814649955c066a0a7939ac4f08999c408dea755c0c53bcc59bde522cf0129dab0f)))
(br 137
(br 72
(k 7 10 0x39e02ed1e639dda7e9432cc87927739e603591015281a5ce81c5449dcf016ad2473a0612ef33b64243ce726b2d80a6455824cfef724f0173849d030125c81aae5a21f010b387bcc2cc2ce4aed73a1ef70a2c9e1f0346ca47b9e609d87bcc39a2a4bbde6a49cf312ef71564bc0c81cc45581753539bdca3c0d1ab394893bcc2ce66939312a7358dc1ca191b27542234e759bdddb19)
(br 75
(br 82
(k 5 8 0x10d7392987929829c42c8a1414d29b1213490f21b2b94a344689b8ee699894319)
(br 76
(k 5 8 0x24e86bccf72330328a25276b9ce2404a2bb51a1297b9e72d39cfe4a61e7d)
(k 7 11 0x252711fa871ee7e879808879e519828308e4799ee262f740d0e3dcf340cfa5994a34564b2262accdd0d11b453c9191c4a111998ab2591e4869592ca353651551127514fdac9e41fcc226e7f234fd3cd24faed081c3656143651cf0124e8cca6222b32746c4a64ef302daae9294c0c28eb59bd23a48a89bd239485b4deb30f8282dc347d5245460a73137939ce2a7377b95dda69)))
(br 93
(k 6 7 0x949da4a4d598a1c518774d879ca50d43c8c2167943869204794d9590d3490c3292322c92934d451b0511a4dcfe1028891976bdd36a1)
(k 7 13 0x4990e3cc769aaf74da847e92981aac879da21c204b69b7bb9c559fa8288d444a5046ace028ac14142989e60a8cbb60e2943f60a871198b951829da29e528d81843b5488cdc889da3b52946c650f7b80ed4f4d3494a60a4d52d4a6034b0a88fa6529e528508da29aa558d57bce43e949465514a4d21ee8726a859f5aa4a43c9f49b465da4e51952c55cea3))))
(br 82
(br 81
(k 6 8 0x11743c3b51a236ed8cc1c829054e529468419a4489cc818cbdc546522048321c8d8cc0c11b1b1574b8c8455ce690d5205ce2051b2ae0f1980888a420bf2b94c3c22b0d9cb9def3b)
(k 7 13 0x83a1e43def211563de1f290b3879ce12d234d72755c0429d023cd0b216b3234e62167327b0355c640e70f7983996443daa399a4244e7197b90d46439ade063ccf740c94c1482834c15de073a1c65ee7990d4650581d4454e324344aa0b1f819e6b721a6aa842ac94a32d5818d579c3e4e21c4b51990bbc243196aa2243e1af30d58a8e78092d4861a3544ca527387bde7697))
(br 147
(br 72
(k 7 11 0x3f4ed11a769ab010d5908ed356026911524673c05ab490f78a90f9084bc8ce72172d206418e65984d5570b12659b9cd639d0f4180a644d47390f411ee859ce2ac7bb9d032d23e1cd668d80ca44bdce8390f79a063cd1a2cc73c0434c0c4096e4b881738b746bde523f425ea6f3153a5a5f070e641897a99e64a423497286975349bdddb19)
(k 6 8 0x1e67ea04d5119799ceed2323cc9373bdc1ef194682bbdd42204692a25ba34a10f34390b5b9e60abb10e6a8711e473469430fd77c8c6abccd297))
(k 7 12 0x21e91a36a310d4448fc1576205292749787bcc3ce32466520879e4f68123269888436564ce2f19768811ec4a50d959a60a4648cbb412f2b86c14828a33ce1f294690f46d0d2449da36a37392d2222462ae7415aaf7))))))))
(br 82
(br 87
(br 85
(k 7 12 0x91254c7271064ac644c9224aadc419222a8832449d8c9052228ea0e8c8994a5ea955bc0c4b6de226722264e14681051c54733ea64910499486f1ac734ca5449d0faa8732726b96a25ea53d4325f01464829414169f270f54aade064cc1de728aa67370918ac3c4a90244c15d30b)
(br 80
(k 7 11 0x3dd0310b7ba071910b819d30923249dd246484a335381c143de32ed1392728498e06265397b9d23ac1174331899a9bdc43c0e3204292506f704943c0d6e22659906f724f0385c344660e42cb71162550643c66061ac41adc1a5070b075cb50d9c88acf50d7498deed5)
(br 75
(k 7 9 0x2750d4050943c7487713a716aa031920a504e94a5053890545d0f1028690f6aa0d6e44c1c62641d4c418ee2750d38b0e32f71224a61e444d58c894c3c94c148e9aa4ea1b1938848ca4408e7451ee82c3447d194ab556f03)
(br 65
(k 7 13 0x25b112228ea5212b37859cc818a37a9ee9d21294c344065284b540e6455aab77b840cdc409412523daea748ab5616e924e7486941d0321a74c2ce63dc38c0c249d284c2d03051537b953818e91d3378587ba061ad4338a7242dd33d10188cb4838c37bbb5021a4712224be7274a04758731db39256a1c9dee819261a41c85c0c444b22465e1747161a16f74e886bac4cddb0722e83c0dab19)
(k 5 7 0x8ca56f72521c6320e31d5bc0c4a4d28190e1a4e94a9130b)))))
(br 95
(br 81
(br 119
(k 7 12 0x474e90f52c9d321129429d2414fb0922240d074169226f0584a32415d23d4819098dcf441652849f44a6064a60b431eee9be9243de228088aa427383844c442cc7430ccf2981839ccd0384d9c48c8cc5e024ce0a1cd2b848738391d4a446652f741c409aa9781d444ad1bab93312953461a76134b8b84563b1b1220e73144aac46aaa8ca760e2333346dee5f)
(br 140
(k 7 11 0x13940c8e8f740cd24687bba522730e741d038e9aa20e7bce5034687ba5d033488ec0c491eee948a0c81939356a226e1e1ef3d5f47bbb420eed9c9036ad4420339738ed83ceef241507272f79b8671ee9b4ea048d88d103949038ea44e627a6d1079dbb50245480bacf70da4695745e3b0347839a2af711145d1d2c9178f91747c0d3a71)
(br 77
(k 7 10 0x4dc3986d1c4ae4acd29708fc0505a9a7e4fc4e5152b91537d5e2ee70ed546624050595873216424051144850ce642d04388ed42cad159493f1db2b2aa9682cc3683179c91543ca0c444688daa888a435b21a69a0c5dd2f7)
(k 7 11 0x272e744d0f22a3a62250652f728288a3a3d4eb44e530312989c1422e95a26f741d0a4090141cf74484be7a80a0e275ee512130538cd41db31404434ed42c8480a0e47607493484860e22f35809cc5463b03449010d54b90af721a2fa861a47122e7b97444ce242966a303948f740c8188bcd51f80a247b8b2aa24ebd60e41c55a1b518087ac8d171d67aa272913b1d819667243c2770d8bbddd28d))))
(br 75
(br 116
(k 6 9 0x86c8c91c3c6191991c241272b46e12ef23286a1e1b5531aaa9a0c9330e2e1074324cc388bdc276223d51d514f711a4de32eb8686a91d4ecac77a332f8493d4a446a7446a32d508d26f193b9ce1ef3)
(br 132
(k 6 10 0x4bcb7464898354b72b4d88ecad6f3f09d9a8d58cc3c4887123ad58c93f4bc8687d6ad5c0dcd34521a9e9b44663a6aa456f030a24d91d8cbac3acfa23697d34da22a489ce3a12f28da5554653aef)
(br 140
(k 7 10 0x1294f4ed27a76a0aef08bcf686f706d82848a349d9488fa3d438ec0c7ba062049d87bcc769e61d6ed2a661c5dee28a868714ec7607391e68190d2768a2761e3b47bc3487a769d75c44aa84f87310d34cecef0f7987112336c9c544d238c7606d5)
(br 52
(k 7 12 0x48490c0436c150d20243e0a9085ba4e5b43ca0bac47c861a851de11eed2ac44888f38688d80b5481a022374d444e6222f311a475115bc0d1e247012228ec0dab490b7818b744505799271e681d44819e6b72d92b16ef30e6ef9091d434819e6b749e1e21b3b43d517592329)
(k 7 11 0x1392447586a1f5aa610ed7b88d3b6023ad138190f829c47783ba34ef23c298b68106b26cef7595d0a1cc9dbbcb78891f44c799d63ce1f5b1e72f242405d6ed1d67aa2643c918ec0ce244446c343695b3b642f711d5b90d36c0c8992d234ed80846bb61a21a8d81bae7259)))))
(br 78
(br 140
(k 7 12 0x3bc77c6c86a12eb1e66191a1cc899dd260e7534ccf347bdc4387ba4e7147c0c122738da1e759ee21c475228323e061ee81ccc9dbad0f8892743c47c0daa3ccf774d64389d2778389133ba4c54c86a1e88b0cce30c9e8328288a3dee088d550d4c4ce831aa469dc46a1c8e98646a3e073f)
(br 70
(k 6 8 0x6720e7344c848793981c7447cf78791d0e6f581ca47b88575a0640cf79cc3449c73759ee3dc6749c7b9ce1ee9)
(k 7 11 0x112f30b244bdc44a12eb2067588120c89879073dc2cc0e832712920e81ce435607090f7948f33de7213f0f11eeb84cd4759e64e476ca5ee4e607432890f11174bdc0e7279cc1c20c8f9ea8f9c91f50e5303a09c479a1e39d55505d6204893a42c91274d54868ed949d3417ba6c94a4259e121cc4ad2f84bac8abded21ee81ca4e927605139b9e368191175c26aaef)))
(k 7 10 0x40515368a69ab038ed048ea843bd121eb0320281bbe532d23a206ab1ee81a3c8e91b779ccba1293cce647cf48fa0ea1894c0d1f1d388f323aeb07379c3cf774c648786aa0dee758d52328e85994aae064748791f808f513607290d62535550c83a071f38c6494ba4e68d))))
(br 91
(br 75
(k 7 12 0x1221aa8dc8e4301247052968dc2420b0da1893c66a615e7643daa4a448686a9a6505117a9c6450e2f0f39bdca2874a3e3a48d19849274760a1d28d1ee3588d475d27387921246e93dc23ae939c3e1af30e69389149e321c449d1d9496436a7a1c63b09828d50d58e9458883d51f91a1e691c6536323e8cc9d2a425192128c91f39d1439ca4a28db0d3550f03)
(br 69
(k 7 12 0x819033ccc31d088c9de649e0e8192f12197c9dee0f740e4f2f2071d8287b8d674a043a6caa08e98e9cc34961248694289dca5414bc81c753274c349db561e83127525398389521e06246215e72982897c351d203490e64049dc350a6aca61e40c7343490a6679a063b5ef3914b49e0e81b5632414f743dd28d)
(k 6 10 0x1ef2d1cc989d2d52062068704da9a16f723a3dc9ae939c646a8439ef1921ee939a34232f7479033a5aaa10593a4e63d4e98788ca5606ab)))
(br 97
(br 75
(br 140
(k 7 10 0x3dc7bbaca32267b92a61226519ee590c24ed0f40875bb4d311103518c23ccd2d520644de6434777ba64868918e92f10d9bbac408e63ac9de62343bc35eee923e74861468f311f038e8eb3ccf776881a8d053a4f720a7b9861a3dd3a71)
(k 7 11 0x3a4951332d08f349d30520286a0640509435ce4361e43c7392113a8ed261f432890f1ce87c04809438792143d2f86bdc8fc0e821ee87ca5093a60a71040a8e02848869218d9a5098290513b0f79941414d521b3920a8786a9a62a16469a0ca4e97ba6c6a903202405038fc3d05434e21dc40d46711e68190140d467bce4b24a521023dcf21a69ab01103519ef0d11e55c14d2415d28d))
(br 81
(k 7 13 0x77cdc1f66ef720a878ef42d0f21a87a324053143d050e319abc0cce40439aa3050f5404e70f2468785f23e33038b90d2530f0ed27673197ba34478ce8c93704e51a673e8749cc3995d122330347c5e1608fa5c5ddeab13a82939292435019c9468608b9ca2a6f4d839a25494e51a2726f117479cca18ed8d87ba748d9c9c6324cc80c8ddee7)
(br 69
(br 115
(k 7 10 0x10511f0127284a0b1f4341da8f90966414f79b92f4850524e97a6ef786c6480a324a90f23e8691537c6e0a05f1be770d0de1be1b1b7ba6c80a120928f8293716147c84a24bc511755366f0599bbc5348586a922750d8c893c3486bde728d)
(k 7 10 0xef26ef71114164e4dc80c9dd62032726e4a54515e4f057793749e1e4a493c344a50d4dc3c2068a4b4ed9487695e6e49d2f0933786888d653b197ba0c3a5d6242eb809273be0a20a8c9de0620a678790d0d594c3c5067274c65ee8d))
(k 7 10 0x21675a1e7bc6484a02778ed1daf78cb9c80853c3c96c9e167792d42cef1331981aac94a32466163ac6ac9c359ce0229e067b9d28d0f387890c3c43de681c6433c4d1a40d561193bcce21279c64e72144dce0e24dc641cc2e9226713e32831264e5361c449cce27a0c9b8cb9dee9d))))
(br 81
(k 7 10 0x4dd0711e43c2c828f721305858abc0c9da1a4ec1cf78ca0c7aa6e21a82a3287818735244e8e6894e43889da74599cc660e1d30f0e64d627197ba34406864260a0e66911343d3b39a2448d3b83a1a404f789ce51a0da274e339123a7a269dc5484a862462641e76738c88f354f70929d9aa6b1197bd7447c1616e7)
(br 69
(k 7 12 0x40c838577ba0c4761a6aa84879eee711e40cf71d3052b83695c8ec3479a06d55090d21a6ac04f71e70573c9c79927243494e44854b9c879c9dab198385d14b49e324852780b561e175272524a4d58ca1e06253031cc94c9e0a10b0d4e5290bb197b86ac3c87bddd28d)
(k 7 11 0x5052d11e4747bc2ce7191197b87bc64e6e72842027bc3e523cd032aaf7176322530f74a3485a0e41e3619c8591a738791924e97c2c8d81aac38a4e85a4274839c2dee1e70f40c2fa9e39a1693bde324650b40d560e220e330f22685839a3c7720e32f773839c3d030ee39c4ce90749ce322527387bdd1a9d)))))))
(br 78
(br 95
(br 118
(k 7 12 0x28c711fc3cbf4838bb7983fa860611993977073f50389a1c46523778bb7996308f4312631a842327523281a0911455aa256999470d46cc41e43aa85aa73898cad1b137ba6c779e6435137b8f702c9fe4eab08fd04f19391f7ea9e06c32b211d46d46528c89b466224444688d94c344092946c4caca63197b8aa929a0c9c0b35149e528d81898a231f098a35124c4f31313749eb247e3a4dd5398c65faeb)
(br 106
(k 7 10 0x91c1c91bf494c0c11198bbdfa454a1a665043aa8663117ba6c7893641c2ca230343c74988465fabb7988ca1e0628c28479499f4a1a62445429b7bc4c8b88cc3de61df1144dee4648d0ef3eaae06c323e2672f4d491bf60e204971fa4daede649c43c660709)
(br 70
(br 142
(k 6 10 0x435030ba19d4223ce31921e81907087244bb033f6323d4fd10f0740e72590aca46eb7ea0e48e06891e67e8f32461ee9)
(k 7 10 0x436629b23281b0c819d2f50f59c9d230c74a4aeb8cbcc43de624ef5838fd1d661c660723048c4dee8392513128626f741e323ad1351444cc4917e90744d0f20e879139c965eb35122465137b8c3266879ef3186838a4a86bacc30ba50e4a918183985948c4c9c8bb1769ca06a32c8eb74c35eb29))
(br 64
(br 136
(k 7 10 0x2d2509f49394528c871cddf0921e3f87351bd43f9de50d458c831a84a39787f3a4229e67bc66822669fa8b1949dce464ef4fbac7b89fa6687bcc749318c91b4ccaef7a085b1fc7aa8c9386315edeeb73a6c798f33de864247b9337a9e66a28299c0cf79387ba06a3778f33dc56d3353c0e32c3)
(k 7 10 0x272f509f30de67ba0f191ea4cca330dde758988fa18c7f50cbc87b0de6047998fe45d2346d47550e27d0c633a85cf0924a186f1878c30457592561c6606136136f73ce33311f61a44c505363fc35ea3bc4c66a26b31435e677da479a062669f39cc377d54495e647dce236e730d33087979870377bc61329))
(br 58
(k 7 13 0x504f1136a12cce4788f38689183859245252ae83c8e0620691165fb190eb7ea1ee90b240c2833181bf4ef4388793f5dbcca087f16d42f74d8a0956593a43f9de4f9ce797a84364e7b861509273cc39c0d4f191ee819de5061a20686d052f27e6213f40e3341206a7a2877a7eb239c9f7a9e449dea50d337b9334fc1c5774579ba5d711)
(k 6 10 0x1c47f1e444bac7391d1eae7559cc39d569b0f3758fd8192726cfd5da1c1fa779cc7f1c6121df09448611c6322568f9df0907bced0faacc43f6624cd0f9abd4f2c3))))))
(br 87
(br 120
(br 133
(k 7 11 0x2c92b5908e994475213b976b23dc3ea8c7bacc59a863eb0e6a1de469907b879221d45d107559333548c7e4a48f9d31d1d309ae84190f1961b542d8acb563216443cb359277431f51f21e9dba42fbd6524f4a323f2f3a61281)
(k 6 9 0x14349d35354ed018e867f93c349d9ab0f10f979195193224e48633236a87f277191223fc9ddb0724e476321aa51e3b195184ac9d198789892787a132910e1764e1468f1d21a4bd278ebb4ff03))
(br 85
(k 7 10 0x1270819bc4d0d3a449e2245d271dd321d3551d34140bd44764e0fb1328e6a43555859270a14c69651a27197687312b277ec1c4c9aa0ff2541d3188889c9d0b9490b3f6464a43fa8e82474d51aaa110241d06a31312863a476226aa563303)
(br 80
(k 6 12 0x2470304a90f194e509818858f7197bc44318518a2d0d133a489ce4c6f721242e330388a040ea44d3d0be41cc74540c66064842cc4440ba5eed504090ed51ec18d533a9023ad133dbde32ed)
(br 75
(k 6 9 0x424fd40c4a9d2354418e711243357b80e689ca5ee814d8f73a5fb0f1aa1d31748d137e9294d428a7ba1a27113b5ee3f4714444a6fa81071a2a3a990814ab560719)
(k 7 10 0x4c4989d29f30c751ee3f61274b5428e123de521ef4b49dd2812622b30326eeb2ba2552f98c44aea62f73a845dd27ebad0341daa1319986acc697071335047ed4cea3d8eb07598ab25924586f77684c5db073ac147096ac0c9897b54d1761a16f710b7bba50319)))))
(br 93
(br 120
(k 6 11 0x14176a2af72324d88d13274a1e162250b466071d0873a50226f0b41daa21c4392b3ccef41e6a8110e4bc8783b566641c9b8cf2913740a06d551c2483843c76061331d23b3511a4cc8e16f5)
(br 140
(k 7 11 0x2047991d2064bb561289a1c4c93b40851bf49abdd1a1263a5072712b4bd06f72f8512043de227e9ab3125c478ee8d43bac6a92745cef42c85bdc899de7b85b1de5779a5c88a261dea392f1d748a0a17117ba84ea15c8bb54ef3dd0b1133dcaea11ee89a123acf33dd132b8f36aa5d022270b0f3a0bf4282fd75a2698bdd1a9b)
(k 6 9 0x75204899117b8574091a9b226818937583b5d681a1dfa0f275212810793a902f34d8eb23a475e676a6d420f2f33f50b0ef131fa265e68591d4c60e4c48ecbc435312cd66064c495a6c7789a1d1b23)))
(br 89
(br 97
(k 7 10 0x48d0f3d449e42f122249de21fca70f26787bcc28e51cff198988ca34849238cb543fa1f113cc0c938f51d438a644d5ea78a361ee725242e6a8883acc430d6491768819647692652eb25f4688ca16992521cc7f9aa361e0f585cd43fca48c9e63d55985a6481a1a8cbb5e222289cd5272268d226266b2444f34d68a48c65cef7)
(br 72
(k 7 11 0x227193a44c4739e293c84f224af7504899471d8c8f31470b44c5190f89c0c8591993892c64819dc7f89bde5221e8591943def2974a343ddce40de20f39391d78c3c8ec1c9485d48e3b03468f341d033dc7b9e7131e28390781c763224e146f140e3b5921e789ef3548e169908ca8e0e28e061297bb9c07f27eb31b838a5a34e77bc6626ed)
(k 7 10 0x11139c78889c9d07558a373b5412b55926796a8819faab0f7318fea104d5daf749e8ee7899f41ccf2559ce40c445d21fc733cc3c88b9cea3dca30f749d35789ce44493cd61e734c8e73dc788a391c0ca39231e281c76b20a3b79e66b0f2068390b788a3c753587935739cd1af5)))
(br 85
(k 7 11 0x1431f50d1399b9375188b9cd1587bd4518815390d93bc40fb0d09986a4a4d6570f7884ba67131020ea40cd4fe205364d51b0f7ab9c8491751bbc2b92e233130b27953840c64a09118ccc52a0ff271ea86c2cfd3bcfb03)
(k 7 12 0x45d277ebac16d1f5191d4a697030eb798992051181a5c4652a464ea4c88c9048ca550211f90a327a909262fd3d503351e6819317ac44f207933bcc898f24752951c0d1b0f21e1d4519593548ed0e1f3510f51a06161471d10f85a528102da1e4eed81bc487888bac50cc70f7988f435ea4449aa0612e7))))))
(br 80
(br 87
(br 118
(k 7 11 0x8991318e6a20b33105a9957130f1a498e4e20b335b90d2ac8124e3c696998812ae267503fc4c34cce6e950acccd0e4cd2a49c3fcce26d58cc1c28e97a1c97c1c78957273f821b2f475e2874156f0309aa4f072a7139b9274949986883959868c626c6389cddaa24e9dc350710d93c0de20c63d99449e8699c34f11590fe694cd4e32f7)
(br 106
(k 7 13 0xfb15103270819b96e48cb39384a90e51d649cc7c2ae759ec642b29aa1cca26e6f3eba63af12323ec1ceb20e22c88a1c8ea0a889fe4e1594450f27859494e56e1d4694b4439d70d116438874a9134149521ceb1d8cc0c7487b1d28111545dd24d968227354c8b74d5d3152724ddd3113e84466f3928e42eb2992a2ac90a0df373eba61af7)
(br 130
(k 6 9 0x889f46d0da43623591315450249d561f5e2891021033ac36231910a3e85b87f93aac3e93d36a060709043e6e6f348a0a7b270fa36c2502e9)
(k 7 9 0x4f4a33a616f11e28cbdc232817ba060fb0b7885bbdc5bab30b48e1a991ee2260608196bde6e29a85c0d561d23e984466064e481a66a1c65ee7586c440eb0d7581b67a990d6439d40fe993583fa65462168c9a4994aaae0616ee91233ea644c8912569521eb2750875652a2163f9f5322444ca54488fe873ac0de31d))))
(br 93
(br 117
(k 6 10 0x10911a11a6f48c74c263a212752067b9b6222228cbdd0376a3c8186d1f4ed3cc76bde2284a048c87bbcd3207ba6e823de32758885f84252f37749d48d8e888a6c9ba647bc65db0d)
(br 77
(k 7 11 0x2dc81368fb2720a0e936c756ef123a1471d8589315393a12813c50b046cc51d4269a2ddd33382bbc8688ec35095f8abc7509102b09094666f278290d8983ac7488a0a89a128107d1d63af108ecfceb0d74bcc9ba1a1a48d909114142b8c743a2875222769a48d9888ca041a4fa3ac442b91940bb626f7)
(k 6 9 0x1e685ba426ef33bdd22164dddee934c744dd031124e7993724ee9859453c53777c144c9054093e3cced41479cdcfe21b394690520b0d06751a061713)))
(br 91
(k 7 15 0x24278a1af32721a4993b5e26ac0c3c50d8188140cfb092464ed437b8474da6911d7893f86a1e750da87a05e69b2327484b91ef3212f1015647d66c643847c6e9a950da1fd56bf34c0c0eaf17983a91af185827ef33a91af187ba63a0f17bc1d03768858ed83a06a48f774c9c85a0e5260674c75aa91)
(br 95
(br 72
(k 5 8 0x464ef10f40de26d09abc5e683877d6519819d48e9d255a347ba06749073a51a24f0740e3ad5)
(k 7 11 0x1033dc9b9fc8d0fe970ef1fe6e3bc3f9df1d1df1134897222ef1ce4b9473540c2482a128384948c84ccdde4146a8ed115889dad524c76062263be12f3212889da3c63a6ac0d2e8724648dce234d511b337b876c4c2233f43cea43d026abcd2e42484b9c89bdc4e5ee8d51a6c42446c0ca31033aa5e3a1a425ca3409f440e1a758888aa22f711a40c0c44d0349eb28cc35daeb))
(k 6 9 0x1ab394450910740daa1e70d41c78c0d1a3dc8590a3b51b0d10b8ebc48591381b5546871d240cab1d2216e946bc63a157132367bc65da91)))))
(br 76
(br 87
(br 120
(br 133
(k 7 11 0x1ea286f594895a5519ac850e52f512f41eaa59d665a5643abd69a5d0757a875acc347483ba44ea1bc74937a1974b748d2b1d1463a4a35595d43c5b25e28cc32d92b41ce955cd4574ab16e5227b274de3b592e8a324eab1276196d0221e489aca30779796e4625359147350ea94a6af510e9bc74de7d)
(k 6 10 0xfb1507d8a82ce567d87ca486bb428cb37691910d458ed16d0f2721ab791c1c27a86c9e46174939f6522dc488ff27768a321e51d1c379fc1ac958789e9ac87488ff271465985d43c644aade3b03))
(k 7 13 0x405191354a4fa8696e1b4912de5a2266d8cbdc94a228e8911232d0444fb2943438b54d70f9387d5b821c6a8da6b8e9c633030da3e96e1b4899f64e1cc2aa6d1f66f3916f1522e5bcb48ba2b0f1239ea27277a90b2dc39c9c28cda44ca33ec049394649e26ed838aaa5b2742c1fcb7369dca3aa244c2465aa09ae4e5b9270d72f28e167d232858775ba5606ab))
(br 93
(br 120
(k 6 9 0x11927eb727e9ba6c5183e9fd5948d0e1d26d254875bc2c928478f87fa8a168c91f5bc0c16f1d8183ecd4b783877a8c3e8ba2aa1c9aab30726a28e5a28e52f711d10f23368953fade16f5)
(k 7 10 0xa307f23626870ef23a8badcfaf510d469de226869f53eeb22644d0d40dea43486c4ce921a519c5d640d0d1e69b0878390d1372179c4c40d1e42e5222651ca52186bd481a020e25b1ac2ba8e1aeb46c8c2523b5aab3469070b34351af310d46c0e3a3dc799137ba35360ea474da97202818f786a35d719))
(br 91
(br 122
(k 6 10 0x1e274c2c5592912997a7b1d78c0c287294b616f72427b8ab3c5d30f121254f712721e4625e918ec0de243439a1a8d11a369224da6a8ebc61e8b14345cf110645ce70f7b81d5d30f7991721e0697)
(k 7 11 0x8d0f246a22f31564f54d7887ba073d1e34d3682532d979ef013e87ba0f21464f1216819ef2924220d032ce5e7bc051a3dc2b25978c1c47de30376a4479a0e4360687874c3c3fc0de21d23fbc455a370714347c8a8ea1d53dacba5e30f1564951f7889e93d8fbc50f0348886a1ef30ca4661a78c0d2f1d))
(br 89
(br 81
(k 6 9 0x10704a6324661a8746c0c21e0629c8785bc440c379cd232470f4686aa1f01076d750ef773c4c435ce1f43691de243442dcf2910b7ba0e0e73587bc51af5)
(br 69
(k 7 9 0x206871eec30d52071d7895921b2373c9c789ce10ef18e90f206879eef139d8671073809012f8f343d0710d3c50f038e90f11b80a1af723287878a1a871de47036187bc3424f0178c1c93c0c26b0178c3dea8d)
(k 7 11 0xacc0493c1c5581c8975939cab93c2c939e213d78c9e463ccf19a929474949078ea175911924f013d6173539c3c24f598583c4ab939741572743e268d948ab127559e246d663a232469dc8711e43c9e46235db0321e3b4949da734688f1cc94bb5ce42c46a6a4d63256616c327a3cd0b369354a4fa0e48746c9de2f7)))
(k 7 11 0x42ceb1e2464e70f11d42d1978c0c40c81a361e26e4761f0b7884362e4d91b0173a8c81a1e40de24051121e819e31d1470d388758c90d40c7705b87cd51a970f18588987d176167f46c1ad4f0f8088f0e6a78183e91b013d48c92746627034b83e9fc399154062f0b10b4662e1f52f030d63fbbd46ab)))))
(br 87
(br 85
(k 7 13 0x23a769ab4723a76c5c89bf495a62b714749dfa4ac34cc56f631fa4c56f4d3d49c9121e2695b89ba42a49a482a3a897e876cc63307094a05ea8c911495191aaf1127acc149e912fdaa8fd3d47a9fa8281763b03416b240c5c1cd39899eb372067aade861eb2920a789a4fa1e359204829031710f8291d7ecdc0d31d41addd30b)
(br 120
(k 7 10 0xd50d2ed24f051274652376c1c2ea5a3e86911234c7e0a24f29253196a869174ac9598c9d48c9bc0eb1f20c924c51f34ade3a23a8fadc948ff2776c0c2ea5a1ea493a4fa3a60a2333d2772d6a875354918911a6b2464695bd0c489469196f1f0de5bba63b0b)
(br 75
(k 6 9 0x4088ba3f196abf44647e9a6224ae0a1868cc4dda13b879cd131fa3b632c340887ba5aaf707ec1511348ed3f5194081f4d2409c440c644090f34ade521fa87a0a6910e474fd38c65ab03)
(k 7 11 0x4648cbf4448d3451fa10b39bf5128ccdc5b91d1a68e2de1e7b8a1c7617290c21518e87e9c68b038c89490f95c0c9ebf4d2d521ee91053b652445057485d2327523a9487ec44ed3a6323f5073a60a693987ea24e91d329125818c342e227e8f741ddb1921e46492465fa74c15024a442cfd34c145ba0ae92168193183c65aa83))))
(br 93
(br 77
(k 6 13 0xf742c7e8f58582ba82fd42e328d07ec64d23f5026aa5c889fa44de67bafc1063cccd02399aa16f1f7986acadee46485ba64e3bc90bce3a3ce27051da3dcef828918835bc7616f1)
(k 7 10 0xf342c46bf4859054650b26e8fbf5e617e46bce26871e64b9295f899a470b78bd47e8878c87ec8cf34b9113f57eeb2164b87f3f57e468789a444e4642e528d7a87ea0440c6440afc7a91722e8e9db197e891ca51981a35d6a3))
(br 91
(k 7 12 0x3cd0325c23a94c0d2ef50d5878ed4760643c0aca8763a09a5198e879525294664f0355a44769aa1e70f1ef1b093ba60a12974a351d87bc48da0a445057bb551611b355fb231e22b9aa4a4d5a1bdc8790f40846a3b0f78bcd2e9b)
(br 85
(k 6 11 0x1fa4760e859cd0f0baa691910647a4641cde698e9296a92776c0c4da327a8929ea8d4647abf606970fd3487d8986910334bbc3ca528d7a8f50f51e5fa8cc0c20a7ad2e2e81bbc398de8bc2d86a3)
(br 95
(br 81
(k 7 10 0x20aef087c151140bdd1d1151da6acc5ee3552211a7320a81354fb130789a63a1a6221a41f6268111381a3652f51038c8f543c7ac0d1a08fa25fa4a6068d8e896a9a7aa062244cfd11b0376bac94a1e3be221168cc6c1ce66ef8291b1aaef7e9190e68d1fa8c9a437a9c7ea33178188cc14239373ec44ed22e92a261a662d5040cb48d3b6860d2ed9886f18c693eca5eec3)
(k 5 7 0xf52527687b88bac40d862227523476a228175a5c3c632409073f5aa91))
(k 6 9 0x40ceb1177ea168188d879030f30f8283ca330573a8c87875a4f111ab0f79839d2d1b07593bcc46c3e0a49c474e3198188d20a769d476a0430b55fa97))))))))))))
(br 80
(br 106
(br 87
(br 116
(br 121
(k 6 9 0xf728eacc347bc4c9a8c613f37c7616f1081ab94e4ba8e93c6475a6616c7f1033393c14969595464a4b5154744694c3d902454fb27b08a39fd0b08b18d0252c9e7a29c1ed4eb327c4f50252a2e330f)
(br 123
(k 7 12 0x1ee568b91143d164450f29cccac96e45e6a21b334942dd5987a1b2b45eaa0aa75a3b1723b2b52a0c8888ec2c46a3a8b3791722f0b40a8c45449d373e93b11a182de5e9ac550d21b1d95888bc49bc9616474eb2865f53e2e6308a9f51db0863a78454df0b4d656879174465b13)
(k 7 10 0x23a88bc45b9158cbe48b8c618e7a2748d1f6570511a185158ca0282c4c899365b88aa363250d2b08d5186f2043798ea699c5c46936276331382bac8aa562667d9e93d1279ec061e22a8d8c8a321e93a9c50e1e51c5c2150213489c54dea8cce0a28c59a649e91d8ca9de30b)))
(br 140
(br 129
(k 7 12 0x35d170ad2228bcb49d758870ea444c32d2b49da284593a9528e2ca1e3b4b03fd1d668593a102d75192716b4753d0743d645b9ae93a8e254a38b8a5ab71751ca3a8ca0a561f3d147127aa986662672724e8d458a1ac31d2b48d11d418f69d8b893c34ad4f449cc69d5ac143f9024142d66f59d1d174687f1ec814e8a9c1c2cd1d0f13)
(br 121
(k 7 10 0x7ba5c1d470fe3d9032714e29c8b8a8a727c8b3089f22d2e29c8b102b593c14184de4b90725d061e30713276c9cfe1bc37a9516950f120b39bd91620eed474b6102529db2f75886a0b3923e8394b159982dc4d2f0c23d916227213184d5db31474b707a585b27a5288b18ddb4b4164e87)
(br 117
(k 6 7 0x54ca5a2b3322aa322a56a7a26f4b25f1576c4c13a815a8234de40cde261d456d2c48d1a235066125e2f05)
(k 7 12 0x40bc412140bb48d80881133309598aa35f31316a4686125d5a13d2b489a34df151134151a617c91d23a59946a717b9e93d8ead5e30b0b5a585ad2ea622a87a4f3b26a8894a76d2d66242f11da90d2c3b4fe48517279192d4f4a2ab212b599698430a4e22a93d653143bb6661ec15a769ac6340876994a74388d274ad266ed3dd2c9e92f48d5376c9c4cc7f76c562707))))
(br 124
(br 133
(k 6 9 0x13d0814de4b5916a3dcfb3525a9fc440c3059592b26c5196699cde4a20a96984f183d140de83cb43790331cf52a4cd257b8a745e0ad72664cd3913337c566f13)
(k 7 12 0x20a20ad781c7c2b63e35e5680c3c9fa8aa5aba9986190a4a76c4c5183aa8e2e79a0e4ad177b8456da76cde269b22a79a06202ad1af3d0c618def2b87881a968726681a2287bdd218389f876a16423de2b370915686ba0e48c0d153e9154690b0f89cd409a4b4c2f7419177590f0b64c50a2784acc4c4d54c3079988bc1d2b49497bac82b5e06b7))
(br 128
(k 7 11 0x10b20a83a068790791a2c40e5e8590391c94ed1234590740dda42d231370d20e49e06ed2cd24145a1c5c78a0a415472b44dee23421d6a3dd472b22e91cf491ab6060fa9ebc44ae5e8b8850fa9b93c16173910b599172570f21f0b5188fa2e85d1487c9e06107939aca3918359463fc8e2699)
(br 120
(k 7 10 0x12b257154444cc3c82a3a88c0c29c9ead61681816a699ec2c5ac0e7211d9ec2c4767b034cc7c445ee2468d4761e164889da9c9a4a2a4e8ea66072526222e7a49dda13a4552776d645ad2546891c9459ad53a24a4465e91d441fcc727769a69224697923a2a6a93c9476d553307)
(k 7 10 0x3ad0728699a2644c9e44d433190745bdc52c7d20e9d3b64a86c0c4864e24f3748cd275925296938b355286630c6a5c4dee41c56cad0525683c8c1fc8b246465981d24868ad24f2b15b0d8184e93656c4c4dc35ef39))))))
(br 117
(br 91
(k 7 11 0xed276072543448881d2d6b491054356b390b5819550fa5ad25de2d4ed869e41338ba741e51e4b92643ad60a4949ec5c10f333096123c978ba741e51e4b90543ad6071910f7b88bc8c95a4e8ba46186669d82ba446d0f4ad268191743c92c0d2245d030875688776c656af9)
(br 90
(k 7 12 0x82a1e2686a0631903a4a732706520b2b10ead34881d5549434f212f4ae93052970344bbcf914607945c3de652c438694bab421e964bbb5f249c8b0864f4742d737107179c92e23c8724e4f0d1274992e43ab421c2ca4e4e4ba760a35c8289d8b93d6ba3c87102246a38f8559ea5e0719)
(br 94
(k 7 10 0x44c28cff2512e1126198853a4e9d89c1444a26f724a7b8524f27d1471782bbc49d164b85192f0f1165192f117b9430d7a19842aa3a10e672726e45e72a30a793a748da463ce4e4d92748d1777a5e0ae91163788aa8c8aa44974d8899ee9b13743d4e43dae8b037c55ee53a8c9286f4da5e86f9)
(k 7 10 0x7b24dee496067f0a4a7526207494bc9c2449d48cd23b4f22760a9b0838b8f70f3053ebbc2950521c12d32769e4829178193d2e45ced51c644d9152332545c21e96ed5189926c8b9320f26976c652ef9))))
(br 107
(br 90
(br 140
(k 7 10 0x10e45c6d270878d92e1474b49e0aef0aa5289a8879e9557a49d131164ba95db010ed8388ea8e1ef124648d0b9e85ea3a51e5b59438889fc8f8989c912bd03dd646926a744e50e4bab53d8292d10ead12334a743ac754703)
(k 7 11 0x3bc8da4f0524e2b4894bbdc524d225b55524f23bc779bd3544c0c11679a7a0e2bb391ee43947354489a8de8916e7913542ca5c9d122dcf27d9e89ece44f4aa9912714b9c9f60a7b90346d0e895e891a2e89cfc77c6c89c9ddb0120e2370740d0e0993fc3c18e6b0323a80bbd4643ced474a4913117b81a6629d2927d23691a4e5bcf60af1))
(br 94
(k 7 11 0xa70320a7bba4455ee44e065248980913037d0e2af71270f13d5bc0df29109eba43c95d52dd2f90e9958f90de13e96e9a1c161e23701232f983943223332224ae0a87a4dee494f940452d3d3c83c94b1bc922ad160b1981a2c48e021d3013e61e2032385901415de21e937b92b495013e44f4f282c660697)
(br 86
(k 6 8 0x49bdd03103a4a5c20606a307f76887819034b82362f0351c64899ee2dc93878b1cf60623292c0d2e2264d61e21f338a9f51714b8cbb546f9)
(k 7 13 0x9378c3d031da7f1057783e50f350ed2350e3cc651b49e0e22a8cbe44ac447ca228cc16062947ca548c9e43e434c151d11a5549a2252ba61e8b11948e0223301296f98991926491a361e1357c90191a343a93a4d52346c66061da8cc0491a0288a330377a8c8d89e9e4f10fa9ebe43eba61e444f13e6060ed78c1c8c92b14e92bc5d30f24a11f1741414e66878cc0d3ab7))))
(br 82
(br 90
(k 7 9 0x4adde894b43bd131d2a30d0ef458818a593deeef4487ba075524f0d3cbb44483c9f67a1e44ccacbf8691b1123cc9c93c0ddb0110b4750d7790f23a22e7b2725de641c8b0ef3cd172724e48d2746e1a79a5dda47447c4e0719)
(k 7 10 0x1177ba06ad3b440d7e107175690376c04e90f2748e9469271db0721ef324f038c91112788a43071da4b4ed43666818691e64f1977a2c8b923404e9465de3b5ee466062064f9e44c90f2472727cf30110e40c9f3cc655a404f73cc86a028cc0d7e97))
(br 77
(br 81
(k 7 10 0xc7013e434bdc20315739ef131da4cd1d8b8466370524689c04f1739430df831113b4d33b1353b656634744091531c4deebf1171331380839e468bc05de1f5234448b93799c4e163a41d47a8ac4deebd)
(br 69
(k 6 9 0x2032721b33046c0646e708cc9e4624f192d69dbc6670726223666f7127809e6233231e333090c0519919e727839333cdeebd)
(k 7 12 0x10b44c46492a33555fa27072263bd7e22a78c1ce75ec6c779e6226ed8ca020ef8cbb57e5ec9c76a66778a1d1569485339284f08127afcbd89888c944c60eed788bf1115f9f42dc5dd218d013a48511337a2e3e5db151da5ebc45b8fa1f4bd226ad378f92b5da4f48bdc246ef3dd6e3cd7e1f2749f4859ee79c9441c5d7a97)))
(br 72
(br 137
(k 6 13 0x1564fa58bd13c9296a6316b4993bdc5a855bdd7f0315a5e8879ee81da412631c9d035a8e776d66be1db59838a702c9fe4e81ad693013a4878f7216a343d7a52d035a88a935819fc4962a81a357ef9)
(br 147
(k 7 12 0x11631bdc5f8ab2fd1303206ef07999a4613a76d56070720616e1f57b3329c31a06ed83bc417f03af8ed7888d0c6ad116bd3b60f011258185fa2ca712691ad60e17b07246ef05aa82ef0b22b6872549a66f70fa1ed6b03888246635b9e491a0639d7a8b29c1e4594987baf4ad31a06b580d247b849bdd7ee9)
(k 6 9 0x3bca5a0e455def716e53c8723d7e83841d6e5f9a45fa264b0310b3bc77afd12f11ee77892a2e99bdd6ee9)))
(br 67
(br 137
(k 7 9 0x46481af43b4f38c91981afc464f9998f9929da4649ba0a9fc2c80b9d661157ba073513940a230b1ce81c657aa308981831bdc18d7f0393a160fee722276d2c938e77b94b81cd50b808f71fc519ef0b7c879c9d1b28c88a6aa39478ec0e32b5)
(k 7 10 0x93a3642d46ef1071de895abdc22d7e1a4895ac0c79a1681899c15de13228c7f5997e5bc0e4af11337788b838829e2a38584bad5e60debd2fcb723e224c651e7eb50bd518b74e96607191338282166e9f97aa3859e628d3326b0b2ddeee9))
(k 6 8 0x2cc9317e599567f3a43f9013e54e49c7c9fd26b510f4ddee7391540d1a40ce91ce4cc042fdeef99a80ff339bbe488bde16a3))))))))
(br 94
(br 120
(br 132
(br 67
(k 7 12 0xc5166919238d93725e4fc8cbf999fc8d89ecd51931666316468b12f9aa320f3394458aa31d24f5013a4fe49d234b9470b13623735839238087f25c99a2c19d598da8e32e71222cd5312659c6d333f847636934b9114cc8ea22204a4c465f1b51bbc769f2475598c8918090526a47d6f2f4750b3e67b03)
(br 77
(k 6 9 0x3bc41e6679afc4596e10f34c8c87bcd2ee926e42dde48c4c91991d4c8dbe60e43d0b13d4c5024ed533793176c6c3190f45c8dcea3)
(k 7 11 0x1073a479a1e9b9ce265372ce0e7f0932047996a8798d1643d2e26e9eba4bf27b073fc9c4f52e51a021fc9ba8c88a469a89ec3c7f93a5dd30b0e711597c1d763a4bf4b858e5e85a5d3717ee741d46ef27aa4893a36ef0fb07ac88ed66c216e1e4bf93c1e9a2565fbbc1fd2fa4c1e2291)))
(br 77
(k 7 12 0x919f242dd2972eca30f348e0e879f23de3a1d32724ee71e69192393c1c79bde9e8b20e8788ebcdee3dd7651a6449dd224ee985849e7274c15de2628290e5f9fc439278297e8b28c91a0abb8390b415112331d7bccc405057388b2ec7ca8c5f869265172783949465eeed)
(k 7 10 0x3bc8cbdc4ca3228dd30b0d27c9de3e67a22cb527433a5af7296bf08b2d49d16a7588d653d8cc0c4f421e067388f2234f7ba2c9ead632116999db0710376c44405074451607d3cc1d11999014456b490f349a46316224748ec456a41cf70a1bdeab1176c664e91)))
(br 78
(br 132
(br 116
(k 6 8 0x19d6f2369993951bbc415de1163fc9c5fa5de69b2461fe261fc9b126b78789377b5c2469714191b5c8992f174d893445de21e933cc5dccc21c7fa8c8d6eeb)
(br 146
(k 6 9 0x314b74645f9ae41d0f2317ef32b24192624e664660639d461fc81a66875fbbc4d98a5b92f8889ba8cbf8e83fd441fd7eb710ec5919ceeb)
(br 136
(k 6 10 0x3ac21c43a8e6e28d7e82bbc41e0641cc60ff132fc81a1e4e2fceb21d6e26e5fa442fe5e877787b4dcc4899464d90ec5)
(br 156
(k 6 7 0x7387f77c1439c693fafc77a8c45d233bcf20698c93481cf60ad71338988324c49ccc49ab240a8dde20b3d2fd1941e0687)
(k 7 11 0x1367b1de455033fbb43ac4f60b033d83ca7b0343adc82877c645da4f05af8f341e9624e7f5fa4c6b93621c9a2068716ed71e673a6e7a8120648dd62073d838ed0d24984dbcd0b40cf6260bf44c6b070b7a5893d052f0bf939a647031170d3234d96eeb226f39885f92f1da699bcc5df4d)))))
(br 116
(k 7 12 0x24a99b5c3ae2e45c87adc26e1e938e88711392893a1689c9430cce8a0c3258ea6e22f721e43e268e85644b96e6992a3b0f041a0a3b1175bcc22d174d88bc9d1b13d53a2e2cc93a0c3dae23499a4e7b2826903dc9d1653d1445c99bbca0ac29ba7b271bc75d705)
(br 140
(br 107
(k 7 11 0x22707145475769388b46ce2205414c51d246699cc1452c91d650e2c35951d178988b23a34ce453916258d27182c0c438f64084b91e438f7352056a2c30347516475260fe3dacc48a4c34838d84f60927b9ac4ddaf7)
(k 7 13 0x99bbc99926f728e4453983907b0c0c1470776888ad4b0a22ed7b85fc751181c4c779ee3de2a24ced16a45bcc5b91749849c95da11e4598c45a668d933a2a3a93226998b3a59e67b88bde4e20c88a3c1a53d2fc279112dbde4e4751189ad48397e7b90e2fc88bde4e8b81a4487849c75ee28c5d8694452f0512612f1329bde2e11193bcc88911798f38ebdd162230511b8989193c1c445224849189bddda9b))
(k 6 8 0x3dc4e60f031ee5648eafe0685c4c40c555db273c9273dc81a1c879ee43e067b44a44475ee3ddda226f79c8f71ef0b1e67bc75129b12f8285265f134c45556aef3c831a1c3dcc71d1054d9ed12eb))))
(br 141
(br 132
(br 81
(k 7 11 0x4bb14839ce2fd3739dde25c4ba06167d06f818ef10b4ba2f0347a448392541dce22aed40c27f1576b9e3225d1540d018589752c2bb2f4d5db19222859118acdc8a93176b9dde223371d683c8d8a871373f876c1c57409074dd0e1a473c647f3b62a41c1bd023bcfee75d8ed11e2b9bc54d3b37a46769a49aa4645e2239dda752163bdce76a052e9b)
(br 72
(k 7 11 0x5fc8c9790743acc83a4c8ca2273c4c464b7315da77d2c4bcbf44eba314efa59844389ebb4e7458e71df2f4f4bf1cf133fc9c3c8e74587944cbf3f92742cef4d4a09073bce7acac31943c545f9232fd3e2fd164d5074750f032468992e4f431d2c92c8d1916e91afe068f)
(br 93
(k 6 10 0x126791368b1de59a16671363bd121ae9ba3cea4d4b71d2ef3e8dc858937796e1d2614dccc22dae1ce4ba05372109e9f60a1f4d649c931de85a3cf2b51d23a6c2899373a5361e5053a4a9c4dae7f)
(br 75
(k 6 10 0x4046b9d6c516e7792393a1617f014f5195289ea33056b88c96c82a327f2d4f943c0c4d93726b7757ce725a761d70511929936e7a9c4c21d8a465de93)
(k 7 12 0xa520e8735c73a0648d0339cc62470339cff271ce40ce7438e73b5af191057390f99880c1ce791a6c6b8eb48d0ec5116438872dc479264650b2dcef4399c8ca2c41cef39d0e6b9fe7248cb324c8b12659831b9e267f93842dae8f216769534bd0b9ea028724e49cc68b16e4f5ae48cbf439fe06b5)))))
(br 124
(k 7 13 0xa31dae706296f0743851927074dc749292176873bb58a0934ca661d64a52ddb195189740d6a1464bd0cfa4cd253b4bb0e7928e776a5d361158cc948cad4494978cbb523130aa31462315160e7999268b309130ed4d8ed62a8c62a4d2eeb)
(br 116
(k 7 10 0x52a471d26e4bb5c9b8319269b87849a6e2e4d4a58583cd053345c4d89ba5a2e891ae439134d98622f713625d4a44cbb22dae1239ec9cb2a666128c24e4e4da5dd7052464b9163f893aec85a5d4a8986129cf724727272a31de48d369775837c151107f91aec3be4685a5daf01)
(br 128
(br 72
(k 6 8 0xaea2a232876b8879398cac843d7527758876bcfc465db13246a4885c8d1340d122472712f88c4e328f)
(k 7 11 0xed8ca8cb51da7d22644d7610e98c8cf745883cc5469b10e4789b2165340881103215d9274591908f2fc878189721e173908b25cd61850e995aa943190f49862a1d279186945482a47395188710f2725f395a8991a434a052eeb0fe44d2e459492927112fa4c444588f5ace60a16a4598cb30a51f683117b881c644c98a8191989a5c4bdde2cd0344e3285ad50ed7))
(br 140
(k 7 12 0x246ed08f24ddaf722303038a8dda828937ba6c8190b176ed9d882a47070a2c151145849a45da22263222935abdd0393a9499911819ee08715d439a546585230713634847ad49752850cc6e711f5348bdddb1302ceb2a5a1c4ed4754cff138389e84cd650f2342e0629c52e068b2169ead422e0e1fc9789bb60a25ca0879126ba8b2d462a5f110975ac2c21d6650f060e3654bcc60bb37a2c97a9bb5eed7)
(k 6 9 0x226eb42c41497bb62703063a4bdc25d4a4c50e2fe4e6ba163acd742c59947370518c737a790b4756a35c9b1f491a0d25eeef))))))
(br 71
(br 107
(br 129
(k 7 10 0x22698a247ba262260b61404439ee4ac89a2f3182be49ea9621e4622449ec33d82c243e6962b2b519d0e3e43792f118993552c7c9bdee113394460a1e50507f2f8ae991ee22c9ead60b39496a63e4870797ca3a8bc4c24a99be51d37bdc22cb5448849fc6d8ac16c319)
(k 7 9 0xef42d133a48b082c8dde858651db3f3149f96e26971d24ae0a16b0524648d32e98581fdd30522e4cd3f45e32f940626bb09bd0d165a83b60b2b49a662ec5da64454bb25e32ed16142d1d8c86388ad626f7))
(br 132
(k 7 12 0x25cbb202a3076a472745826e97134b88aa1c48e969b51b9c4b9764648c9374662a8713795a162054b4ce2e9b51bbc8a8919382963227a6326dd327459130ef3a4bfb190b8982dafd373f1218c9362326b48c9d2e1d282c9d375dbcc4644650b9ed152e49d194585bd2c92c8c92a271924e5bafd221ac77a24a599c4054eb5216779618ca8d0f03)
(br 137
(k 7 11 0x2027c95358633031f280a16455ee3e47ba8f1981a8c3b5e65152506f58633173b5ee5141a6423dc37be68b17242485eeed4b87bc5c8c9f2ed51a6c80a321612dc65ee42c5aa431926d2ea50ed939461da8cbcd01296f94b8ed44449492be5db150f9928752327b1be22977b81fd13113e43de4ab09257ca22444710e3618bc660691)
(br 142
(k 7 10 0xf926674bbc1d3271233788899aee0af3099c16322edd30b09bc962245d0b7485dd850b24c9cac25192733045a966ef314b538cbdcb08877c9254442de4b5317e7bd849c8459353da2a945a8444df4528f612c2a751a1e3303)
(k 7 12 0x3e451c0428d3626e02ef176f31124397e888b524633031d27b879bb52e414444c6f70f7889d2f345881c648c99c137398092316af340e3274a5c20af320b031e6272889b4c6f78ca023cdd28b528a4a66f70f27bbcc58513031365f913011e63b5114ccf37b9171ef1181c652327)))))
(br 64
(br 155
(br 132
(k 7 11 0x3ac439fc3f8f34d8f38789b758f393a2c77a163bdd691893ba479136bf3ade6136f3136eb42e26970ef3ac14dae759e5064d8e7136f3458ef44c90bcc77bad2e44c9b24654626eb3faec44dce39d0b778978899fdcf513bdd6a3)
(k 7 10 0xef266f73cc3ddae7b2266bcbc8989728def0b12e518899137baec799ce8b1eea34d842d06bb20e7b9e68b2164bc89c2de6975284b88b2d4ed5dc1431a26f76bc647990b5d91613985a5cbb89843e0a16e169721682aedae1e70f27a44d179c917a0c15d6e9))
(br 169
(br 132
(k 7 11 0x8ba173d24e3cd6e21c43a8ddf4b1d220e9b2da4244dda1764ba6de640ca31aebb25e1719026c6489cf67240c6baed5a26c81c6479c9c76bbc4bc2ec228c859d689a5c6ba4ebb74c146b92e5b90743901495192a2eb11951c1c41d463ad2f133484bc4e172309b49d1620c5310e4dc4d2e2468fd8d0b0c64dc857642ceb22644e6a8589fc063277a1c89a460af254b87f5da6d46e7)
(br 128
(k 7 10 0x972eca310745c9c9390b2da4224e6d217215d8f740c26e7290c9d160a73b1214c86340e73275aa94a69d29c8a51a64225cf75d93929440e72875a9192d442caa9927e769329b1d239d0b41e727d51c4c85a2640d132070b3690b3de4240d16216e93dc85a267bc857624f3920f2144cf71ee81a1d6ad72724e6424b5211ce14e6d82ce626eb)
(k 7 10 0x45a262edae44dd7051321ee81a6481a9d465a82dc0c93a0685aec819032984cc4cb69712779a0e49e068b5293344c25c5779c9c5dc2c414bf9391351c1d3610b485770510b4bbdc3f8835d90b4b89cac30545c0daf19)))
(br 132
(k 7 10 0x4f56eeb073a6dd68b1d685883a6cefa5885bbceb9ca8c28dde26cb73bdd6858eb42c92b9e464bc1ed36eb22ee742e269720e26cb7759192570577a164cd2358c91c850b73aec8b88fc14f64c519a08ef2dc44d25b58a331a46879783faec9728e1703)
(k 7 11 0x10310712eef52882a46bb25dae75cbc225d6415ae4d9ec4ca72819df0b2167381766f26626f74d88b3bc3189789bdc25c87a0a1703529050978987b2360a4390585c0c3d903828a1a5e16f76bc6422e8651a668990f3bc22e5eeb82820d236ba26971323eaee16e9))))
(br 132
(k 7 11 0x10e7f0f38789b315d641ce73ce4e8b089a1691a6cfe3e92344d3f22691bad0e22c759de3be2287a5a8c5193e1f53626d160f3899bc74c8ced3faec4647f3150b0f6a98f94d98aeb898ef0ef314de31646eb518e93bd1317e9b3ade697)
(k 7 11 0x10b1edee79a5c28dee3de268724e44cf34b9469b11644d2ed709728dee3dca325e263dc82c9c79a26971437ba0a25c7f89aec7ba8d3612e5dc14438b34586f5d9134bbddaf191ee2165d9467d8990f14145d2e45c15d617644d2ef717645c15aee910e75830a6c445ee87b5c30bad16297133ad460c575a8c75bcc8ca7e4661e3a511a29193149b90c4d2ef9)))))))
(br 98
(br 124
(br 87
(k 7 15 0x83a26ed113a5a06ad14b8992e2b6071920e8ca1e2d50f898ed4650f81d1441e42215ee45ceb4190b2a6eb3194d444ad25c908ad98a140da6f8b96a1b54f3989cdc21683a2681c949cc5c51a1e83a06898d70921e83a068995322237a8d3340d13226818bd34da1467ba273743c25485378952156f178e9171035bc951a11945e670714b534859bc4d0376aac146a71e683a07254685164a8fc0ddaf1)
(k 7 10 0x1073cc8f0b583c6c798569db1b08da8ddaf183c2439e362b48494f37518a325d1b1da8f0534b95a815ac4c236ad4b846c6d469b0b712e9387913738ad3b63225c5192ead14d89a9cb79b91921cb712b4663a76ad51e4f48725c89889a1d5a44d1976ad502eb1028b9d6818818790311e27a4140c4cad4b887234ad26e8f11a28e8d81bc44293244e1224d118b84cd2b7890b0776aad46d7))
(br 136
(br 87
(br 118
(k 6 10 0x109078d2c4aaab2791a6652d27204a5a4eab89c1c23263a18ab9988124e4b8aba59ec2ae971d89bdc52d3f2542064ef778bcc23a8955844c9497c1de303)
(k 7 11 0x4e489969038eaacf11599f89b89a330d15a0c681c755628d1318d1729691bcc3dc0d3a272f326e8cbdc8cc0e1a24b4724b0d789a44389d7884349da198dee43453c9c4ebc5e61126d2b429d3a9525a2b6aa274c6f7818b522e2327b5abdcf325a8cc0e2681))
(br 107
(k 6 10 0x10329c78bb443ab48b2268189956a5c21e3646e7244e4e42d0f46c76c4d2e49c2251989a5dee23c8ea544751ef78187bbb5e2b5103478ad3b4991d6361a4ed788769d476a0d56a3)
(br 77
(k 5 8 0xe74ba1c39cab9392f131197692e2053a5584951734a749156bdc3dcd2a3)
(k 7 11 0x919e699c348f274a70a346d27779e63cc971e74b7bad43b52e3b4f75192725c51533013cc4fd2ef75ac4c4589ba36b5778a346d5a3cc4dcf151bbd3a25c8f46cf176c2496a3a274f1079a1c8cbdd3a40c8cbde3ab71273dd0e518930f3939ee87212a34eab4d23dc45c9c9707bbce4e81a3c44c31c65ee29cb727e071b0f33de3284bc5da91))))
(br 118
(br 132
(k 7 12 0x579ac38956a313679046d0eb53886b0eb4ba1ca356d042447589743825e36eb41d47413893723c1e72746eb2f1146ab429d416a873885195e195d64f25d03b0857cdcab429449b8a3788f110e51ad4e20f344e4e7f226af093a1d5e51c3426f2f3f8b5439471b569a43ac9e226874b8ab518868651a4578da1d1699)
(br 128
(k 6 10 0x25ca346c51a6c459134b883a33138d9412369946546d71411cf59204f225a13dcf454ca32eb2bc15b1b3c6329115a4584393d0351881bc55e69)
(k 7 11 0xa325d32569364cd27578af264ad7583cd5b372a71b15eab89bdc44dee44c569ae89d766610e7b946d7123138d844d5f372ac6ba271ba58910f344d3e3dd13a9abc4ca2e4f0712f4ec9fbcd5e24b1926c928b5125a98d2a38cb5c1eea5bcd238cabe0e23e29a698686992abe06f1)))
(br 142
(k 7 10 0x11610e9d5b92721ceb5a89cc355ef31255784ebac5593aaf4a82ae4a75125aca3499518ab276270313957875156999a822d328f21aaf1391a55eab3782764a8d0ab2764a692656ef708f7595e16aef1598691eeb4388f26eef2b291c0d46206af075c8d5e13aeb5ba1c77a06a33485396e6b1e62d5d6870d740c2788724d4eeb9fa8d3309)
(br 76
(k 5 8 0x4dc4cd721aeb1465a9361a486d6448d4186b9dd6235af011e64848ba8dd61d69aa5d5b09)
(k 7 10 0x35c87a0e85abc1169b35ca2abe730116a25c8b4d8879ee81a7481ab5ae14e491ee42e066d0f72494e9d1035aab55f1906ba82a3156af9c857a1c4895ef7272a3348839ee51b5c9c94e92abde214648c4c439ee45d46d71e640d463cd03898789bd1722deeaf1467584ea96af3ade604eabe86519e7257bd06328d))))))
(br 90
(br 120
(br 107
(k 7 12 0x28c40d07a990797907092a753d51c25ce4ccd4738e71a5460654adde693ec444f61240441e733d408ef4c48da464e64f3d34c145ba4a206b79e8f78c9590a392c24819ef193a85193d27aa381d0d331d21248e02127a195d47667117b927464919099aa4e2cc51d4e3267087389454cc060eed)
(br 87
(k 7 14 0x42484c2c92a3284a74990d23a9091192065994707aa909929a53a25e93c0cf30819ee4e9dbdc4667e93a8a4aeb30b86c448489d4c53d24f0d34c14f910e7b84c8eb438187b94f111acc653d4389ebcd035b9a4359467b9d4c606b349333d24a4f61a2652af31594389d4a8a1a667b039fc7493831c9e324150d10997911939277bc65e64bd2349c97c045856f1f819232072724ea5c6481ade0eed)
(br 132
(k 7 13 0x3e51d4141ce85a8cbf10738a4b3d9aa0a8112e3be0a18c7f42c88a3aef519d44f4ea23a695fa4442cefac87d206739df25888b70f33bd265bddc77c14276ab1134881c1d0d20a276237b40880c35327c85b9553fccc45c9c554d27cc6c4592ef311b48cfe18e4ee720e2647118e4e1d4695bc0dda87)
(k 7 11 0x4950d1ee81c64222f78cbb44945fc36722ba3cddb0dac886bcc9989b98de6f742d038c9a41e6ed8c832bb61a464768c30d49a64929035b899bdd038cbe41558c8b324e92694e850dee1173d83c65da222751a43ccf740e4af9088a4a9d348f740c633a8f776c663a91))))
(br 124
(br 71
(k 6 8 0xf73ac74232f78991381bb4518186331d7b8ed16e8cc76068715926511968a9a4c574c2a2c463a4446376896a3b194048cbb56eeb)
(k 7 11 0x972dc87217090fe2baf7119a5a8d0e46488a7f0b4bc4c474de7696eeb1073f96e39d0724b0b2de12126439fc5555d245db198984bbb4b775c6c8ca162173940cfe18c575ef197690b3e9031258596e7d20eed8490315a632dc27313449372264a41e0256c2c969da40d5b195788dc04968b74dc875689b90e25c8f3176c65d681))
(br 132
(br 118
(br 119
(k 7 11 0x10e6ba368b16143a8c0913f98cf3478f3458329227f22d2727256206964ac43c6d2635d1b5194b10f2b12243c9de6971264191625683408a3031a05471b08151cadaebb2968297e4bd2246c86cbc4ea1a60d4b8dddd0f03)
(br 91
(k 5 7 0x24c9f27126bb1268dbac93a0e86bcc4191ea586352d0e23d7e10e57d060b03)
(br 147
(k 7 11 0x107081a9bcc21d265f8937393d2fd0143606465e62049310e48cbc91aa6205e641d266939c86aa6444ac97f4d9b9ee267f1164397e14dce122971ce8f1ce8712e7b8989723c3da44878189121de67111e46c4454d3fc4dce20a5f9642da0a5fa9e064dc57c4de663)
(k 7 10 0x349cf133cc89aec35ce789a3646d7621c8dc1e0639cbb22f0331841e36872362ee0e25cbb89b5ce33515e45cd729dd618c7120f614e883abc438f6418c6eb9ba3646c978e33f2a648ca313da9a2f1338bac3ae5645895916eb9bbcd2e22e9bbac9792f89a0e25f138db5d7719))))
(br 130
(br 78
(k 6 10 0x24f0321640d6f2b2165bc7c27b2f22e799ec9eb9e6a0f61ed024ad273d938939033d85c4c81a6698ac22dc93ab8934453107543d8656ef06b90e57ab5021c4516d6aca4649ab4d319)
(k 7 10 0x7d2b51912740d0e4985b8a553c0caf3d081c4c10e325dca789ce493d867a1c45bd84217139c8e72dec33d3e9530da2eca3779032ecfe8923e2be263cd0335c438d73fc4edf3d56a04206752945b9036b89749d03529b67a8f))
(br 142
(k 6 9 0x932dc99206a50ef4c91e26eef8da243bcca3ad1e24c5719475a3e7a2070d206b3438868eb35d1f030bb40cca26e8cbacd747bbd467510e232ef49831a1d6e3bc4449377a8cea9d)
(br 136
(k 6 9 0x48481a8c73a17132360fe4adde8940ab40d313aa92712e7f2dd0b929d644c408f7070695fa27272c292add0b81881a1c42eab2b25ea5925739d4a6a6239d4b92881a1c4de56a32cabfaa9a5de9d)
(br 82
(k 6 10 0x3cc6349cb742c4592e42d4e6d1ce85c6c859e6505d681a3c44c81c6c8f9ed348b8ef979ce1e673cf49e8ef97c1cbfa68758bf21e06b717681bbe830d)
(k 7 10 0x4f44f49e51b5c95a265f9124ad5344e0222640e0e7110f8586373c967a7d11310e57d345197e71aa8f39e8978f6f314643a270b0c6439aee792a7421d5e5d8bb1aea37787b4bd0b17e9d4f60628c872bc28d0343d4e02ad137146d79a8ef3ae9a21c40d0e44c93bcd0357a042cd0f1b5690315e43c04755361a99))))))
(br 140
(br 82
(br 134
(k 7 10 0x1e72f20699c14a9a5e8e84792661a0bdc798f39097e4cd2722e93bae0a1c4858938ea6475a3a93c45ef511172184323a93a65ee4150b2871d23b1f81845c75e73d0978da662ed1b8388da671110e717b899bde3a1e69720e79aee76071a089399a6ef775890a64959277747e4eed)
(k 7 10 0x44e172d1054dc4b94f5336cf43cd2e44d07b28f741e8228679bde5e20c8b25e829e67ba5ea6ed12f12e43c2e5a41d0342d059e8a721c97166574144592e18c4749bdc599170776c6c4f4ed7584bbbc8ebae0a4cceb49de625e162172d14136cf44b893133532a6f393bb4226633ce6e266a6b0c75ee27b4105b7bc2c2253da9c76068f))
(br 118
(br 117
(k 7 11 0x1270af244f63482666f618e93f4bd3314b97a4e2872f4cec29d14331c6e22f702289797a4637010f6989274783d92752e5e2bea7314093715a9d349591a6370509993398bde8249c50d3354def313d899a4ef78e8f7126439ee6123697093bdc9cd30d)
(br 107
(k 7 11 0x24448c6c44e4e1a637050911a4a9a27274e88b8dc1ca1809738d2e6a7b8988128652e267b2661ec6389a3ec215949cc7430f68ec4e6e23c8141c2967b4e8634787b1a50313a9843acd8312e37d4c5d98e36f7)
(k 7 10 0x1071337b899bbd0793c340d33793a0e297115649b9a4b0c75ee1a63713022e6f2779822c45a4d3b2712689c6e0e2749710e3d94b46d264792f1308fa9a6e18c938dc9dee9113144e662049da588b54d139391315393a7499c35e628654de72707b4e87b40c4deeaf)))
(br 142
(k 7 11 0x85bbc43bcc439d6349593aceaf724a8893724ad72c8445eed70958189fc45eeeb4ca3c04f579d73d1ca72888bb44c35dde4f18c3ddae579664a3bd0329689bdc5d89389c1c445ee21de69d91783cdc82a06838f39c90792d4cd29d24e999e61e75d7b8752fe063dcacc0c28d59819ee752655e2dc4392739444818b738881cfd273de224f672690bb0c28f7ba65d70d)
(br 130
(k 7 11 0x12713d0340ab41a6069d06f3cca3c0c18d1343863565113da74d21e628679c9dee274ad8198c42c7b4e90356c4d02af08f869114e879a1c4e93d8695b5313a56cbc5693a1ad5e7b40840cf4b788725e36ad09b90e7a45d27a8c34918970f727889260937b97c4725c87b7a74d2eb10b44d0341c699e85794640d0e8156828cbb56a049e8ac9ec87569a53ad7)
(br 136
(k 7 11 0x579596b91b0d736a3cea40cb41a6360b73dc87a2bac4388751b5caf40ab41a6ee859e62baaa9a60607ba5bdc3dc0c2cca5a4dee798eb274894b565132b289bcc3183dd2cf3348eaf75783de8a1274b3ceca6914592893ae9d5d69d159819ee0eb593dc2ba98ccdee7b13f45d27ac91f49d7e4cd277b9a5d70d)
(k 6 9 0x1ef0b089cf4da44c1ee26f7227034e8f740d5aaf089c0cf74e85190f0356b5c3cd0356a1a2b43cdef0d7590740dae2b43de269b8ada2abc4f4da56b5e6a99))))))
(br 128
(br 134
(k 7 11 0x14939d0b3c927829da39d0b3b532871ce5f877d0493b9cf249d492568da4f398292721dda444ed39d32eb1da3b4a0a462473f44e17594cabc564bf8895921642d2773cac7396ebf9c836a830b1daa083cadc3c90f0baccad32a5)
(br 141
(k 6 9 0x1e4892665a1d69956c442dd2725f397584e60e449f5af0505ba17392665a2dc9c9330b9ea9421c81a972f15eb21fc6bbbd123acacb5c4853d2ba9532ed)
(k 7 11 0x44d0ead0f652c9ad665e85a2444e16768adaca645794a1ce89c1c85a24fa20a73bacaf56ce43dca340d05568839079ace4fa27276c4dd6083cd6727d3b5ae09776a649ece54b53075a2685c15112665a265052967a09173c9c91b5c73c4c2fd4a54e270324e5bbadda8f)))
(br 134
(br 76
(k 6 9 0x93bb413eb24fcf33dea225d27565db1d0bb40cf749e0e3b656a510e3a9ee3dd1d44de676abc7b91d39e4e254f75b840eb27bd05deeb)
(k 7 13 0x1d7510e7758af4ea045fa94799ee818932a297898b73bd27758a8a1c7ba06af0f64190eeb568b7abd0349e0e12ea544c8188b77bad275f8ef3aca8bdc7b95e759841ef518989fbcd6e858eb77a5c2de5627e97a1cf75fc0c95913a8c9eb23bc8397e37c0c3bea2eb15e8ea2675bce726907b3dce71ef0b43849aec610bf7796e93bb54a116bf1035b876d664e7b0bb40d6e77d0423c9393b9dd679))
(br 141
(k 7 9 0x292632b282c0c8e8637bcc4525ae85c7c738e7a4839e4e637b876cbc9ac7607130878e8b3167496b8528ad2fcd35517e18d133112224d5aaea3b497b8ed14948c9c44a931d28221e3a85923519417bb5e06ef)
(br 78
(k 7 12 0x1310efa49da2069120618e4e85a1e261ce40e93273bdd67904c64eed31818e4eed3d90b0c67d3acaf40a249387d297273adde1fd2742c40cfe8590c3da4f4b898eb3be3e3bd0710b49e0eaf043c0ddeeb1033f8931ed0341cf393a1713aa9033dc819ee83a3f270930f70383adc489d6ef9889bd2d0326ef320640d27799fc09149d2dee4ade60f69181adc49d2240d5e89c2c16649c9d2252d0375bbe4a69)
(br 155
(k 7 10 0x44d2725e4961615e6ba055a225270fa92c2e3af709193834acc96bdc204d295a5cbb898f72ec9710f258ebcc25e85cb54a2ecf71e7278e90b2764b616f76bbbc6b8d23ccf7a196e2947bb5dde5647bd24ac94aa4bce4eed)
(k 6 11 0x1651d424a98cbc7b7b89acbc7b819254c5de55616890d777bb44c8eb3dd03a797e24a89bdc3da3b0342cef448f72931347c44bbdda1d677a246b94a6d24e3bd137ba071d0ef44dee4b97681bb6c28f))))))))))
(br 132
(br 64
(br 81
(br 118
(k 6 10 0x119aba370708735d178cbac274d248d1346d0ee71ce6b869236878c91709da9c1d3635ddf4b26a39d3677a142463fa6e0e1f49b7387799c919fdaebb09d348879a9df03)
(k 7 10 0x26d0b21703176818eb26c87a5bbc5b66e4de16f9153898a99f2d72268fb9d36176e70d745cd3038c8bb22e43c0e164dd2f47c21c67229418f88785cac4d90f3377c1446e320fa4f8986b9b5f24cd2f236e710f0b7791741caf21ca99f2d78185710f0b091a27534d94543b9e0335))
(br 93
(k 6 10 0x6310581adc829214147796e795290342d5e3bdd6830ce93085829131de9d2785b9ce5f1ce6f3ca6c48dce41c82b9d3648d054dd5e1da7926f1324e9bc15ae7f)
(br 87
(k 6 11 0x42ceb21675a0c7590e82ccc35d371ac872330575c8c404d6415234dc8507b76c9cfe1da7cc1d361f33d275011ae4ddd6ed31c4c21f139382dc9c8543bcc10f2f9186b2328fdde0b03)
(k 7 11 0x73a4c6b9370f043c9de61df3321e99a1439d26899e629c9e0a1ae73c4d33077cce0a60499cc43dd462641d335fc9dda7f01edaf055b97e20aa599c82a6a20a5b9784ccb6b71fc8398e82bf43c0c5fa0a26dda4283be5ea0a1c82ade06eb))))
(br 82
(k 6 10 0x23277bb6828715c42926bb25c8a8451a5da136e73beb23acef40e823bcae4bce71ce25c8397bb44665e3adcf590bf3e90a3bc9726cf3415d8b721476a0c8757c3487883a2e6f19e06ab)
(br 76
(k 6 8 0x22681b5ceb20621d264d6271b0f348d0e3bc91bae9a2267d06244c7a0f4b28776c343ad2e3d897137899fe3626c75d344d8e73ebb61abb09b769230f6439233fbb61aaf)
(br 52
(br 118
(br 78
(k 7 10 0x3cc93a5f035f9fc39ca32fcfe9310515f13318e741d030739fea239e4e8cc4c9e7b1e68993619d26298538184652651b9c51bbc82c0c49937132791b44c27d2ca0a5f151233cc73c4cfe57c9c2dd27a09312470d97c0cc687)
(k 7 13 0x10707b133fabc57a448989f79a5c13e7915d2e15d3bd0e4951849cef28cb3a0851a075f9793b1ce932ceee872dc738ef4650e6548c6c1fdce79a0626c7f8995944dd63cd132b87b20c7f1d679a0649e2687578919ce871e5470d))
(k 7 10 0x151184894551b24a8989721e6e2ddd621c51c1d1307f5bafe065548db9c4396651cddde9d22a4e84f45546274a381aac42d2e4550b2de3640ca355be427d2e4452321c938d95624e8b9ec4d889d564e4dd2b25681d25df1111343c8c3f8f393a3249d2f4ad337792787a4d3b05))
(k 7 12 0x3e9365790f0d46c438f69d0d739d46ab136779d65d95e5192225ca32463624c535552ca1c49d0ee71de9b9ce7b4ec443d90e1f49b10e972bc43a8e1a1fc9f1463ea4c518819fc9f9ce4948a1e361273fa4c18c31c0cb2871ed3a1fc48c0c73a0e46d2b77a8d5741037cf4ed4b89322421d365bbb63640c83907769ae85a8d56f9)))))
(br 124
(br 85
(k 6 10 0x3dc9aa32404ed4551a858234ce3f9f48b84ce6b03838819fc9b42dee6f0671378da667f73bb5231306f278279bdee1f5170c68cbb546d7)
(br 141
(k 6 10 0xe722ef71ce7bbb44d519929194c9251ee994d92529e92a5cfa1266f40522107518a325d3613d0748c6418c4f5186313d22e776c4c24d2e132978087d2662a4944bcdc455222652f19769173b502eb)
(k 7 11 0x3fbb566f728c26a5b9f4919e8998a9da9721e0f6b37b876c4d2e4548d51b5c8a9174556e25ddaeb1192268b8938c9a48ba6dd60fe6f39dae41c3b53640d393ec4c2fce7898ed8ca2eeb067a585314b34bb63244d1773b5d4645d0b44c44cfa8bc1476c655e0fa26e2f1324a8bbac8bb5c7b9391b44f4189ebaced31883a167d2171751935464892d29ca433d242ed89abe6e81)))
(br 136
(br 78
(br 118
(k 7 13 0x2ac933cd031564191949bdc519e645dee23305484799ce790d22463273bde4e9b0e21e47d24412679d664e819a493b9cfe1ec839ee691257ba4ee74d893a7e7f4cca326228cd29b04f7b92783a4633131120f73da6cb724e7b9e6819fcd21666949cf307f348b33dbde32af095a6cb70a72740d0e1367940893a1c5b92743afc5ba2e93c14e731887204263059398e32eb)
(k 7 10 0xaf21c759f44d80f7177ba6ceb298633ea042dcf62262dc27a6dee7b0bf21de626dee2dd197594e4a10d93c1416c4f93bdc829257babc7985989ee77b90552e07131033dc77c1692eb3e9131467babc4655e4b9263bd46eb0af13c978289328c2b9cf137ba6e2e69))
(br 85
(k 5 10 0x24f0104dc4e968aa4ef740c3dd0b37a9440c8cbdcf60ff133ddceed216489aea3)
(br 64
(k 7 10 0x35c86bac6b9fc13d013484dc053235d126d106264ed759ae1cf013b536790f21c50b1da3ca1c8091976a6e262727d09b3ca32ed45c3c9173b6329cb9dd60fb3922e3e9dabb40daea30998c8991378cbb6d29c8990994e68b01224daaf)
(br 134
(k 7 14 0x3b44c8909a4797683b4fe6907f45d1f8087f76a64fa0f2ed4dc4c3bcf78b9217686d486563bc77c6d03a0a94348348f64f9e493d25da13e871de7b4c8a50f2ed226991dbac42d3210b89a65367583ac574b9e48352aec26ceb3489b4647976a8c2470112791a32ed0fe61349273ac4da17133dc90937899194ddee7b2267b9fc42e262aa1d32af)
(k 6 9 0x939fcf70ef919ae3b62609f76c4de69722aa313224f073dddaaf10134879465da126eb44d323b493519010f28cbb5224cd211fc3be4689a5c89a8caf1b)))))
(br 128
(br 118
(k 6 9 0x44ca31ceeb103b48795d95f4514681aac48e4e49dce24f2381826e924cc8c39e871f24682c9dd70d13149c2149bb4932eb919272b2eb82849d230744c21c31add224bbae331b)
(br 76
(k 5 9 0xa53ac2271752c347b873a470d2054a45c8bc8e2643486b9dd6bb05b43e16819170ebacc8e1aaf)
(k 7 11 0x1467d0f221645dcf4551a6c124de8babc4d95e558eb10b57a1cbf085c355e75a8e828d236558309225f9a42eceb8695625cde79a081b47941d1481abd1b15e2169720cf30d21e7ba06ab8ba9444ceb8d90743d2721686abc8dbae820da49c9c970792a7310f3455d89ca05469b09b5d87d51c4c899462273986abe2f05)))
(br 118
(br 123
(k 7 12 0x27499a269b126438f6eb12e51b5c4684e93cb33d902af0f65591a2ed022ac816b83ca750e0f240cac4e8f240c5d361bc1853a7b0b28d06fa9a055f310a31e5762be6e2bc4ba2eeb8689728e3625ed73ac2bea68b8933acaf97cc46b8f32ce63470f68bc4d3a69067499273ad062055e46d2ea504bd0eb354c97a4e3649d150938993d3a0ded749c378fe27c4d5691)
(br 131
(k 7 10 0x13a55a6f4b2ec4eeae2769627626af04f5195e295315d82be962fe2a5dcc48b957132dccc6ba261fd7635c2cca998dae4dcc5461ae8998c43a26b31ae28e76127538993d231b0fe18d764349d5784398c9ba36a993d2327)
(k 6 13 0x12ea52445d95e75a4ef30971cebb1064ba964e0a8cdd3634c9d1b28d338992757897a6f1348444cff270a32bc6dae15e4b9a439cd74dd768126693c351b0452047b9885da048aa4e6334a75d705)))
(br 130
(k 7 11 0x4c57651b5ceb10340abc236bb274a36b881a050d2755e759a44192e4355ea50a32ed3644d4a75881a0452c349d57889aeceb2942793eaf30ccc4b94625c9890249d061bcf2bb11aa34d849aeca5a06a36b883102a325c4089734a75d611b0d2049d145819bc44906469855f17)
(k 7 11 0x2ec1bd17177317ba6c7ba063dd7640d46d71177ba06af1171157ba6cd75192240c37bdd5e3ad032ec81abc45e06a3a0a349a9d66b87bc4c7bb5c86bad7621af33dd3557a643cd033dc7b9e75937840a0c972bd321762470d4bbbc8d9569e97e85c0e8209320d764bbbc4f95e55c0c419268688355bde2ea5)))))))))))
(br 116
(br 94
(br 75
(br 64
(br 91
(k 6 10 0x731f4798731f616f51e623c829f616a522e7792b87a461f43ea2ef50f1a990fb19274fce610e47098591113fa0c3d0b425e69b097c151143d093e8730fd349ab2321287bcd36eb)
(br 135
(k 7 9 0x216f53ac7d2468b89fc26169b2260e70b7a878a8b411ea50e8b0b4d83da6cc52525354179a35d627b054a446cbd0b6ba9c3dc97bce327e894a2e5728691d0536252991f55d45c938836b8a29f5374113726e82a6a7aa2c2616a5)
(k 7 11 0x28d233cc28e167d14a759193ad0b7ac5c4bca3779d679a17091d6222eb7987328e16a7084bae4625a8cbde2e7987ed04a33c451c6616c32324d890bcc96bad4e40491a2efd0f54662ef711175a12ef2124dd177aa270b51c9430c3d54e4149ec654b2723e9b7988bc14f31fa4da95d68b)))
(br 76
(br 120
(k 5 9 0x1195b9cc9aa029e9f6164652b4f5e709093c8c1f6470f2de16f51e6222a728c518ca3ed4616c3)
(br 128
(k 5 7 0x44c44636eb1ae758eb8d91e6ac8c19473759ae44c62bacd78d9ab0f)
(k 7 13 0x949af0f2470921e85893a370b1af0f21f099e887bacf51d7096290b16f090737ac3cc3410f33dc3ce8e49be6262a25b98aeb12f49e32f3848b7082a548e160e6f50b728232d149d7abacd7073418eea587c8479a2618af52261e44cf342e3221f0b3bcc52dc6198aa31ee8983bc3e16295e6739b89791985986f71458cbd65222d0f18af98d894a94919e6b7478368f2a50ef91bad3b11)))
(br 68
(k 6 11 0x1e682909919a43cc4ec8dd624709438899234e9ab096b84990b8093742c7f3162265105779e6d53e90b0c58890b8099484a0a79b55869f10b23a85b5dfa35cc34686a9d4899e6879bd36a7)
(k 7 11 0x42ceb35c829faa50c59ba17090a59bbd449a46538eb3f53a5b9843ad0f948a53991e20b17062bae465bc248b8a553c3d3b31212618c3518c31cd4e16f0929d3a14e9d52c8442c7d1ea3e95e5210f859de5bc2485a9d3b1103988751c2cf384851c2d86f1))))
(br 81
(br 120
(k 6 9 0x15740c2453c3c3544c9027d8487d7a88525699246889e495a05873707d2663a48caba6f0b6181be36871633e8629f50f3784bbc42c95a6d32444204fb0b7a840c449b91d77c2d86f7)
(br 95
(k 6 9 0x13791b0d0923a52d336188184c5ca3a6e2354e425113c901425112369194387c1502eb040b0e2e22f2144423586232a52362e710b0bd62e8139861c5c87c750af7)
(br 130
(k 6 9 0x1df11091a358652933267172671d22e9bb0dde48d1b28e53c3c9493a43e7a48ea3371519b9514c53b17759c4848ef4dd177589bc5d163ac53a6e1e81)
(k 7 10 0x48413a710ce19e2e8175bf4619d701226619eb0b040c5dea84840bd51a47517266c313261c2c8b903097788e9c48107120536204de737bc642762e9b875c5d323549b42d02202389029b23a9484c652717c9234a602eb0e62066ef54688484f58af9425d6850eb4267a42632216a745c8ba23377a9ccf30f))))
(br 93
(k 7 10 0x4e94a21c77adc13c28bbe6690b5d330b09b0dea59984ea0e12084c2d06a521245a75021d7091d642cb71aeef3ae129d089379164a4faa53cc1442e121169b216f5040c2c5bbbe67094e8f710e5bc2c3dc41ade16f50831f66e20d6e4dde61f420e66b777c2532f1)
(br 78
(br 120
(k 6 9 0x16f0b1ee878f723b0f4590f53a6c50c3ccce2207f938b37b8b787a6487a9e16f5133398b34ccfe05b20ce72779893a66731fdde1fc832042054e1e56e7326e1f09)
(br 95
(k 7 11 0x45d0523699c241ea6111d5288139a9c3f9362056f0987bcc8e9177a89352bdc918f5046903214754ef38794348c5391727266f714ef38888d87393a9c2570f46d230e69990727a292343c20d33aac9e6261829110b7889e4919367796e611de3cd235ba0612eb)
(br 130
(k 7 12 0x889e4818489b3090b266f3538fe20d172708185c6c3c89324ea720d4a20d364f5510b720e128bcc42de864196649d05af0f23a2dc81a084ced245ea2711555b9124d94e6198884a7c184eeb7131898b7998b7399131ec734f64ea73c89eaa31722d06eb)
(k 7 11 0xfd42c3bdfa46e161c4817b879c9d07191275762226d19988eb35ca54c84ca94e2408f7242475214c5e6eb0814c5fad72963988110325102308e72124731b7bd51a45c79a9c14f2945dfad70a779a22eb22e45c79a9e621e69f2cc79a9e822cc9f2169390b39a9e22f513e5b85bd954d4c44996f4130828b0b39a9d021ea39c2cb788c24f30f))))
(br 135
(k 7 11 0x236156526ab5c7a8399ddd61c4309ea650379cdf345203296badc7a9172466ac9dd69f09bc64e67a88123417d0220a7cd0ce6797591b27a7aa047a9028d6ba9c8d85bd8c9dccd2394879d0499a469dca446a9d0226613240ade7620662264a7a1bcde29b0f225279202832b8831e4e61ae52cf35ba0d02a5)
(k 7 15 0x539864d94a46c9c4f53393986f10a59b84c94b3735481938409332778c244d88152889222c329c29d024494530a6ca593c144f91b8088fa364064e9f1014251139902a75f8918bf09a90b29329aa7126248e7a7993a2e9f0792fe4e8b84d4e6790533ca04f39ba9c253113c9414bd02a582bac30c5bbd5e2266f14d94af7))))))
(br 98
(br 85
(br 123
(k 7 10 0x47480902f925b1109d88a2e99a3a2248d20445e229d89a6c45c90c743ec45122229d40889a052114b297134ec4532f51218e87e8fa514648d7c9134ce22444929253ec2ca9c5c858438ba227eccc27622235f31340abc40a220faf91464bc45120f242d03354751a2227f242408fa2430b3ba5d32c3)
(k 7 12 0x212444817ac3c1330991a2623489226814d88e89984cfc7aa130f399173f4468a09f5f27ecfd8697099848f17a88d24688a6478a2586a3137889331bc99a267ac5c9ca8a7ea664a61e18682789f4788ce4ba2e4ce6ec340abc4451210b39a5c2227d9ba2ea34c884909a5c5d86ef))
(br 120
(k 7 13 0x975387d57c2c43de614653a82af3d40539aa5d4e518448494092127f1948cd55ec385a3426c9888b29c27e7a7d40abe1e12e4ea9c4f42467b4f21f5d3e94e1227d61abc2ba7d29d5e146a74cdea25ca302046f24d5c91ae81bc935749efaaf61a36172915e0f3216c32e8faaf4484ccd2f714f0b30d2d0f3579f5220af10999adcb6691ea538f707d878b6f357a053b11)
(br 135
(br 87
(k 6 9 0x448974ec44f925a3e93a255f207d4a93a739482c7413ec2c27f45859cd134ba048e842d02f516e7bc743e93148502f99b8811022052301102204b748bce528d)
(k 7 10 0x759ea810814ea64f90913992607d7c8938ebad320e649be50b40a5c232f348840bcd361dc8d902f91021028b102774ebcdd623a9d7aa342644ca3a88a75ea0794ea6449e468d48acc2029b4682abac3ce529b1093c929469cd322047a9294ddd6994b84c8d29bc74266168e839bac39bcd1b294889b3ac75a643d5021d67d4ca5c1dc598ee738e88ea62f34d89ba7e24a73263153bbcdd67aa353ab7))
(br 75
(k 7 10 0x9d2067f1328c73102c31fa809098e9093f62e26489a05f2eb14354ca1c65ee2128ea4448932122997aa12505092664f238591d1f31945c266132375adc7b8737c88ba027cc4c44e6ef742d1a44c619193e626eb0e63e62661c2d02af)
(k 7 10 0x2232742c11148c744ebd53261bdc42c8e932f748adc27622488f31f2f70f54ec2c8b9337bbf502af22e2054e102a728caf7c8f91f2af79848a8c455221ea4cdf2611cd02af8587aa3aa32749111d4eadc4893a244819babdee42c75ade468d)))))
(br 78
(br 130
(k 7 10 0x7d21693c24b30a09f5d63ae12b70bf2ee6235c79a170978a2289084a364261ed759851de69722e88a0ca3a355e2633324e4cd5e84c2c4ae1ed721222d1a52c14e469b247094bbad6e71212127799d69b14584c2d7620c45d065f22698898c5d091f65629c7d9ec3d5e1e4ef0fa25c99d56130b12e3cbad6e81)
(br 120
(k 7 10 0xaf4de3216cb393bcc559761334349d5e5b91d2be22f72122234305b3f91a28e9914e84a0632f35788ca041163fca5261fe46b31164a94e1e56648ceeb76bc3c14eb78e840a9c995785d4449ca3281146bb2cc14c779b87925c818cade130b)
(k 7 11 0xb708ba4671206325da0c48d7645c3c903235ba5cef049e12bb10941893c252eaf8c8a09dd190ee409432833d2124fc64e29723246531494ee8d2121194c54e92a355eb38784654ea51362ec52c3e33095fbcc282714b8f2242971e616484711dd1a234759e56e26d0b2dd5611748c540f27d5291b063939168bd0c3ca83334dc457ef7)))
(br 82
(br 95
(k 6 9 0x1cc971868ba8d0d1764dd3f1199baee120e284a5e1ef3115266a08f3113e87323a9da0c970fa8ea76a38b89dc0511224810e29723a46a4586f7)
(k 7 11 0x45451c344586bb0d47011e642e1259d5122ceb61814e12eb5ba5c25c85a8dde264448eec30f3417baac579762a2714ba3a24e5192f0d7784351aaf2ec6189bc36129779c644048d458f31e69749c476869ba562452124f019ec2c79c64545214565626290a5277267197989592ba1c5e028d5788d1013ca2c418ee53a44a0a2e84a5d6f0f))
(br 87
(k 7 10 0x42c30bac37bcc24248d85197995914779bac233477c9e71337c3c50dee30dd630e1607db092550cee1f67b0f08d3b91d1b48d38c65e69722685899a6c3ba348a9338bcd50b1368592d9ac4deeab23a23a1dd1a4acfb15256a1c3dee0f48d0fe7d4244f4fa46c3de6143879bd350659aa343f9461dd153793d409f616f1)
(k 6 10 0xf1127798774d481466169701dd2f238590b7789b234ef42c3bd1c48a0242de3357baac7783e4ded7878f13bc405ded751acc21a84bad2e1f4b326cf706d2544d50eb38ec2de2bb))))))
(br 120
(br 98
(br 72
(br 118
(k 7 10 0x49c4a55904fa1eb31993a12f312f2669fd3cd70f357c9e32f7127948af4a64a4a63e16138cbc97c7e1303052d0388abd12446b20799673ba5abc48d5e4ed46d724a5655527e23278c92715f2f13e57a1c792325053b8d838cd5450e35d9194588a8e1307)
(br 94
(k 6 8 0x3e9072231945c9c42e928c851c2d03948f74bc85ca51988bd44a61628e2210394a7c3490394a8e0242c519ef118cb0c11b25e22ef2230743824bbc42a470b20652ddf1110a88c1d4709)
(br 136
(k 6 10 0x1a412f93a9cc38ccb47d0c32c9ea52d59254f78c8166f73d4b68b08741d47091197b946c31124a925464f57bad4d29d)
(k 7 10 0x93c2d4e0f74ec96320f581a9c929f41e52587a76528121e28c5bcbe1643d071467bc55253484be16713c88720630e16a33dce70f553885c0449d4f07ac9e4539ee186a7519033dd3b92c666a2cc878d7216f53890b43d03a6a9c42c8ca4b03539ac77897186af85a1c26a8b878c314ef5858c329a92b5cf581a8e528d))))
(br 68
(br 87
(k 7 11 0x7bc3d0316a61c2c486173f04e6427a8b58cc2e7e8118640e4a40d0f2071f8493114581c951a1471f02ea8e0f253ebe46192128cf792a5a4bcf70d296a8cfa53434c94929f4f54247a9253d5eec34ec44a5a1248cf38783ead4c327b0925ef5858495092ecbc95a54a381ca48492724f197b8a31471f818f348c55c0e0eed)
(br 90
(k 6 9 0x42c85a328111ad742435cf54e8f50a36bc3c4a8d751c0d1b29186f90a36b851d2dea0ce799a451c24b2bd53b11083a8e123dc51c1daeed)
(k 7 10 0x51be441d46ed0a30d29d88bd43dc1fc7a9edef114eb0c618c34090f426521f4f54243f9eec38890b3d487b5c7c8f997c2481a168785d4a5119790f42e421f276a236d7bb0d2e1de7d1353e89d889db07222f501f4b236c0d2e3b5117bb0c2570f41df28882f93f0776b5d46ab)))
(br 60
(br 81
(k 6 13 0x4cd290b383a1e1be174129dea4a5ae3dd032530f20629e5677c2d868d043d4ed746be48190935e0eed10310eef0de2474b55d0f07428f740c48e16ef6185650983c8c9a88791c2deabd)
(k 7 11 0xf908abcdee5061e8d2cc424f5999da41c6bc6dce79840bd4d78187a894addae8d1ea535ae8187a9c1ea879f446dee4652b85a0687b0c6ba555646c2f5870b0d730cdb031ea4d9293e5ae61c3d4e9710b43d864c4f51eb0f538b31036b9eaa70f585919819193d61ec346824c77add0f3990f090f585919818ef8489a8e2f587b0d7a9d))
(br 87
(k 7 12 0x2d61b1120e8590b7b8276422496b0b9a8b516a7d20e7aa762243486bdc5ac0c248b65ac1ddb3925e30dee4e89d5a90d18653a76222af233dc439317bbcddb190b54e92a257630fb230a74abce1e21e7d21ea730ca687aa767ab5858f51ac4654e2173d95a56072921e16c90a34738388ca347d30e1627a951194952a7ba35e61ee8d11a768ed9ea5606f9)
(k 7 12 0x909e6879eeb71ce878d746a9c7b98629dae7a88dc0461c2d031ae61c3e522aca72f63235df2971213dc889a672949294463241cf79893546429e1f296b8ab2dc8ca9dea094c3e42494929eb11465eeab10b90a1ea761a7423cba43d033590e7b91b43c7c9598cc2d03222769257cbdd2e4a5194e839ced80a2281a0f3922276c640ba97274958789ea5607296b88cc448586b81ca5eab5)))))
(br 94
(br 122
(br 76
(br 123
(k 7 12 0x24c51a6c77216819ac46511618654d8b50b51fe52b70de9a84788a8ce343015d199ce5f11a1a664cd43858a1a330b2b25bc76068f10f8e888a6b0b9490b25211c5f97d0e2a7d05ba1f5924e3a50e2240d0b9483d8e661cd5298c91d28b2921687cd485aec43a8cfa4445ba571d21650e07292569ca5213a48d2d0f9ac64b2b3)
(br 129
(k 6 11 0x26a5bc067b2746485a4e5b939147350a3598ef42d2735cf6028cc8c4f64e2ae29c5f93cf52f2d691d9c1653d43ade1616f4b8cca429d279e8b7133b08b3591f50e4a5471d)
(k 7 10 0x14719233090a34d8b393a32038c86cea3a1c3c25ca391859c9e122ec5aa9727097a1e96a388bbc8aa4225e3cc3cbb28c93cce222cc9d2667f1668b0794066a2034b77a8c5b86b2ce6abb91c1ca181ccd659c9e022cc9aa4653a5c9aa46bb3e8b713e5b9fc5396f0f0e61ce4e9d943164809f61e3bc8f5ba5e5e59c95a5e167579192b87c044b92373d0c43e6a21e464093d59c4dd3e446570f239f5470b)))
(br 72
(k 7 13 0xb30889353be470743d0320e8190341ddf33519bc28cb3879231e60e111a1a8c8e9ce88acdee23b1924f2981a2c3c8ef3dc4bd3e4cd470b40e527d00ba5b9ee594bc2e520f794c0d0b1ef118cad4979464bdde53497a4e5bc8e062cca30fe77ccc29697cd527a6c8dce2cc7d12e1f53e23d6f2f10f4cc5991f57338e711cfaa38589f28d2f256ef12e51c2e2309)
(br 64
(k 7 11 0x10922c81a720f72cc2e52446323bc43c2c2de5e94c0e12b51364c4bf84911088c6529a59c47b97e595aa744660625e16a7212425de7b8c348e0610e4d4fa1cf3942537238384dc1cbaa128cb9e1e247090c31f4b223c6b50c26ef7239f4920e2b530c239f677290c35554397c661626c4dd86ef07d9792950d3361bdc338c3a19293ec2e22a3)
(k 6 8 0xe29f21e81a16a720648e0e29c7d1c61e48e16a311159891ce428ddf1184911538ef3dd0311938c3c388bb0b1de276a191c43cfeb37bc45869d))))
(br 128
(br 72
(br 132
(k 6 10 0xb723c4f9f44d53d4b9664f9ac5989a87206bf1ce87a0e41ce78c80c75791a3e87b9d3646ce77788321c9a87d9491e9726a8cb9e16a3)
(k 7 10 0x146e720eed25e819661ce81a7d1620e81a7dda17e594656a2dc87166f71079a92f486aa0ef4185d2dca67a711f5332721e8592342c4d8b3593482cdef1b13d26e4f0b13626d7f0f94843e52f725e8793d93c2c87b9d3226c49dce85d848da967ba1e9da4e992067b873c3e761333d939c632c3))
(br 76
(k 7 11 0x651ee7387d29d2e4852f103439ce32cf41c652f75656a1ee738e269246879234a61643dce7d51b0c0e6b5328fa2dcb530c42ce75a88b619947d3595710b9ead50e1fcef2570b26c4ad2385a3e650e74d8e77793d25f35859f54709)
(k 7 10 0x29c8791f3bc9dc1c73c3d4731232539234841f6173929e43eb298ca49dadaacc6546c30fa5f87d438bf4d85ac0d0b5389acbc4ed234dc1c8c843cd51914ba99169b91b9cef25626b23a7ace21d4d9788f25e7d9ec2d4709)))
(br 140
(br 56
(br 97
(k 7 9 0x40d0f3dc9f126909ee24e7a2429e99c49e06bf4fa4485a06879eeb521614e93afe06263212627923a98afe1e29e8eacdee9d137287578589ad5c4c4a24c53d33d1e0650c73cc61e1235506f48935a2d0deea3)
(k 7 11 0x2073d103439035f8ab8339be8f0343ce75182fd3a1bd468f11a4c96a49acdee3dcbf20688a7c8ea22b520e7b89ebcd3eed2aa12707a5891c1e42515ee24649c1e7a9993a449097e7b849bde3a0bf488ed48d470717e51c3e629b))
(k 7 11 0x59ac2889aac31aa4d8f729c42daa51622a361a048582769757586060e78dcf4539cea30f347cbc4f6064f63e28ced23a85cf56687848bb28684a8d3612781a1e4a5eeb314e97206ac90b9790b40d0f9e9eeb521681a1e22dee9d28635a8d8699))
(k 6 10 0x4d42453e79929414bf81c9c46d4679a1e9b061a8e062cea30972fd3e73a5e910e751a0612ef1153b4813bd46206bf3e48a9da791dea34883b4f948a8d3707))))
(br 90
(br 76
(br 122
(br 133
(k 7 12 0x2bc8710ea328294bdc368bb3d021e1a84c8e82267430712ecf42ed365250c1ccb3598e93312b2724ef7266a388d9c0bb3d94929466b225e973dca31eebb88cec84a9a1064a8b3598e94d2b31d2aa9d88c3c57871439192127125259978a191f03286837b91d23b3d2869eca52ab7)
(br 142
(k 7 10 0x5864e4fca6a7b2786bbc999592669386bdc17495a18a196f594667e127271261c52e13c6b254fe1cd474373c3c938953dc37cf5de252592dc4cec253d2b2cbbc23e669fc66b24a42acba3bc9612c5d4b843cfe77a55af590d64ac3b8fe4b08b6b9bd2b472524f5294aade8703)
(k 6 10 0x8d40c6ba1a1ac875d93d93c1c86bbc84a1b4d125485de4861e05d9ec9e1250c3de872b49d2386b9c5348ca748d81ca4388a324ef736893bbc99bde1a41c59686f724e7b8b31ef43a5bbd3b11)))
(br 74
(k 7 9 0x2072521623e063dd27191763b6b21e6b727aef465270d2ba3e487ca64a47d0f23f0b9e9da40d0b4945990ba1c663a4755927eed86abc88a5250e3a4a4ed0ef2de071d9e9234451d11b59095a5e93c1edeacbb61ad7)
(br 68
(k 7 11 0x4948ca02ed2224951a465da6912559907405db4511a1b50e24a8cdb53d7b888c9446c64d21ee1670f92a028da2b0c4a5113b44f60e81b563223483bb602d7010f4793c7c1bd236b90eef81923858f33dcef0b23596657c3c5790f039286ba8c873de331d24a80880cd4939e93d465da3b50113a36c948c9df4b216948938e8779de6a49c79c647f76cf50e404aa93d6b9fd0b13a8ebbd4709)
(br 56
(br 128
(k 6 10 0x4f56d9ab0c41ddad7083bb5ae4a53561d145b51a40cd776a4449e6a10e39c2d0394a1a246874bc97a8c5153d1ae5e5193543c0c91b9ddb09)
(k 7 10 0x1ae84bb49ea22768b3207294455e4f479bb6124449aa5e7bbb5af6f1da5749acf55e26b0b222f761876bddae5949fc3d034bc81a8e3b4311d4f4ed35881c7483bb50ed50d293a8a51473a474d28b116194128b111ce7bbb5ae30c8750e3a11ba0a3a76cf42dd4d4767a474e74bdda8724676a8e130d))
(br 50
(br 140
(k 7 11 0x3b45190e0e643c2e7a6a8bb28c43bcddb092461ef0b8185d4d4d53b566af1114d53a86b0c9ea026a887a7652075acc362210e59cf52f2b2a1bdddad71de87893bcd0f15f0b2b3031de22de72f3588f4cd3f176f32b30b27a51d4f17eb3034390b3bd4643461906d710e2facc439ae8f18643a4def1d)
(k 6 10 0x6b95e43bb44447ba5f5961c2cac897a47596ba125649328c874f4565ae6188da668f43d863aef103578919ac876badc4250b1b67a2dddb01))
(k 6 10 0x1ee51d65ae1ef6d6181de6af724e619ad228d242ed1ae8e8ee3b4536128e876a17191866b9deb32f358d70c3ac877465271d7b9470d))))))
(br 68
(br 118
(k 7 11 0x3563693c2488bdc50e0a849e621d09262af11d9ea0a6a97f2781c7c20691a37319a884cf42fe133193c1c8fa4e246d72bd1b07f5595f278390927a2450e5fc9e07010afa58bf8493d17e1a5470927a4be4e3ccb323696af10151b5e0e49cd70f3939ae8ec45ef19)
(br 70
(k 7 12 0xef3ec0d190a33ea472525220a7cc1e62574f9166519ef352871d8c8a33dd29167058088ec3c989f30725228cf748e3b0392abc8286ac0c8e9ab0b3de324e5292db0520a42d467bb56023dc4a4b3c75ef0f10e5192947455cd5ef0392b0c41c3dca3256530f0de43d0220687cae47059892f21e81a8c8ebde32147234a4979ee21f3548d46d5131b6c1602d7216093a8c954d0df0b14b9194337c0e3af5)
(br 142
(br 106
(k 6 10 0x87a0685c7c10f351be164d46f27606ef2123cd0f10e93c0cf7318f343c9393543c0c88a06f73f86191143c0ddf251de30cd787cc4619ae3cd0b40d0f19)
(k 7 10 0x2463bcde4986f24c49bbe621033dcff257c944779ea929313bc8cc3c3bcfa1be8703a38f54949292e3bd0b519f442e8692aae462867f3bc2acdef50a3a197f19888f521325464496123d622ef499a429c4988f88a8e323bd611e628f198191f8595777ce4519c67a3cd0f24f033dc538e730d46630a38189384bbe4a75))
(br 78
(k 7 11 0x1190e331494f514d98c3c2fe4f091eb0b1098c881a1ec3988c317f0992cd4206630521624a692464e3bd19619351fcef848ef425eb111034a51143893c0c93c3c88bbcb6a631961883a1f19263056b91f4c481d2c7f073c94fe8ca16a312597a2221e6abf41612d5)
(k 7 14 0x4992347c3d8d32723f0b579864e5af0508f4c52e51923105779bc41d0f98cd5aed51f252daa28ca743851d2d861df4b3ddea35c479af0910234986204696bc167a6d0889d40a384c951131909445de28c51cf616819a9394c449c91bbc84c2e733d828a3bccf948c21e633bd4607f79a0683c257e7bcd484c2d051ee85911779af5d2524150f42d861472321f2924e47ddf056bcf5aa7d)))))
(br 72
(br 140
(k 7 10 0x4aca424a95949273d461a868f9666988a74949ea35c979ef2938a3484893c45e622c3592a632ce1e286ab9742561f598580bab3438439752b590d23aafe0626b0b44459d644eafc937bc74938af49e964bd3d848651c495133aacbc38cf60e49c46d27aac45eeed)
(k 7 12 0x1ab0920ef910f08d7b97f039489e93a2764e77cbc3bd02bf8482dc0d072fc8ebddf325049e9269888989a63a40d077684956f1d7ca542428d6a8859f4d58489eb54124ee8d9486ac0c4f64e49dce21c5b89738cbe070976c04909ee85859a76222761214d88bdc9388d2de3b030819e88144481ade5e204b711a0e4fa6f11a8e841ade9a597bc2e52f5))
(br 122
(k 6 9 0x20f392730b10d9ca12436322aa86c643ec253b111117b81767b2724b198181ee59a1871166aa9d0e23e840d2e51c24bb3d02ca5c8d5bd361729)
(br 132
(k 7 9 0xa312f504819e74d5fc3424cba25ed57685d3b6022fca3869944e92f6a8a312ef3768a323c51ca48192340d2e13591b9d46ed808839cea3869c44ea4e445de5b4ef98a0286877c1477a1642d0312eef41ce22d2e792cd67a7d)
(br 107
(k 7 10 0x2230d1238090d12e46d2351c05de44486c1606105388fa9d10138a8c5da560f390234fb0f0fb039288192b4f61e959887d3b53d80ca44f65228cf7769aa28e2229c26af738a74be10d3b52e565466509d3b4d21aa9d3b50d989c65f19)
(k 7 11 0x81a17290f983cc440e527c90f11a93c0c46c1cfb251da85a0e1f6530122250d053b41d4c69fa4f0b20a76c0c4a8829589583bce730d0ed32929444d53890b444f920eed4a87ba347ba74be41cf320e79c9c86d64868d583cc65f191274450f9290b10b3eca6021de1661617e9779ce61a4343b52e519949a91a868f776929444ed5190d1465fdb43b5ef314e9c632c3)))))))
(br 76
(br 87
(k 7 11 0x10f2470b0fe90c1c40d0743e7a40d0e5190f0ff037b83fc1c1af2346c3d2b2527a4e91a1da6b0ed8388d85a068721681a8cca103a3a34ed06f81a1f1d4ac6440cb242c655186b9dcaca52597b8b348d037684f64f0341c4a67b0b20685a1c43c8785a8c9a90294bdcfb01)
(k 7 11 0x87a060ee9a9f5ef2513b1911a216879e494bdc85a8cfb0120240451c661e28c8792e43d470185a9c076c650f0911949e068790377b0c4651b49e0e23a6f8189d0da469ac792561ed74588cc24808658c88cc8c91c05ded751acc85a4a0ca4aa1ca3c0e3226c1fc4ae16a33ec041073cd0e51995da4ec661224b0309592c1c918358f20e2ed43ace0e4f4a381c6448cda4690351c05aebb))
(br 68
(k 7 12 0x41d0343c2ace681c9c55c7476a6a7990f40d3149c4c5567f1e69b928e728d033ce330920a23b0343d0927a98a13056bacc26e3a41dae3cca5c1d0b21621d373311973a16a384aec16731878ab4150b445de156f703d8fef755967030ab7ba4e468f728698afcff0f92851c2c51c0c3c9465fc3e32c3)
(k 7 12 0x25e792ecb30a740afc41d0b3dd6e425769b2443c9665db5caf20a77a16819ae7b90b17f0f53966c3040afd05779098385fc249495e424ef26d464257e91929f42fcd21daaf8c8694a4b722222d2534893c0e52bf48841d6eed0fa76b5cf295))))))
(br 124
(br 90
(br 72
(br 129
(br 140
(k 7 11 0x59bf47ea8a29d1e8da1c2cd5a2caad3f51d1ea599752a2b48f20f452af2913256c6d0f4b16e254ba408814791d538f546c94a055abf1312ccbd262ad618ab10e8f8ebdc4b856aac97073a18d6a70f639acc7215af741d0e2044c50e7323d7f13)
(br 128
(k 6 10 0x46c2fe267a95b2949445dea4a627431566a91f61929758f741c4a55a6ac3c56afe2735097c3dd622e174ad97afdeab725f0b)
(br 122
(k 5 8 0x227291294ba2ea3d0c56894a065f0b13147487a59255fa5e22f4b095a0cbc8bafe52b7)
(k 7 12 0x5d44494a0e89bf49a8873ad098f888935576534989ab42d9662be1694a2630c61aacaf7b840c7c40de45b9032911a5ba9d7e1fa5b9ee2de3f791fb294a83de272956885d65352171144c942fd074466a41c53afd6e11f43e52bf7e831cd48997e52d0efd4482aec61769a46d0eb70ee21d1ba797e2060efd4a852d0f9a8735b9fb2914b9a91341dfa52d6f1b14b89aad5b31))))
(br 75
(br 121
(k 6 10 0x7ea549491142cfd4ac4c7ea52409aa42ea644e7e10b3ea04d5186899d68f95c94a890b949674a537398592347d4092b44c89c2d1ef52261032ba18eb8f91f19)
(k 7 11 0x3f51f0f5399870f23f1b1013992f2fc3ea4d6e45c4a97f1f7e90f3f461cdd5312661c6e32eb20254e321026abad263f5012861de371961bdc8f9aa4961210939cbdea1ef254051961c2c568ad468ed236ad8c855a24ad465fa0d63b91ee715a8d24a98a1efd42c46dd620456aac8f7bc66ea2327ea3c7e937103538cbad7f13))
(br 57
(k 7 13 0x798f5858b73f4f58393741ce789ccc848a9afc24ced2acb37e8ad5bd2c466623b8a5d4cab59c4e0e0fe7ea249573c6c41c90a53135685991a2ac957e8ad5bc1e62059c1cff13808c3167138c83ec246f52c899192de9642e120faa779d141bd56539211e6bf5bcddeb0f11a0814ac949bc4c2fe3629e6ead7e91f45c56cdc7695a27f1b227377ea9e3210f1921f013d48ba1e4bcbf8dab56eeb)
(br 48
(k 7 12 0x75a622dd0b7a8af15eeb8ccbc22662738839133187899abd0f46ceb3cc75a36878cc4c75afc39e2644c464e7899fe3611a7ec4c44d567f878990deab30dee226fd1fb1975876a547d0fad51133ea0e7baad5f6f20e20eab8787ea1c4763299089c1dfa5b87e9db131dac38caadee21c8f234b7758f51f44a88e9daf755c6441d0679add5f4b)
(k 7 11 0x3d65e39e273307ac2cf39791989abc204ab7a97e2ac80b56270f11944e6e494f5405131fa768ed2275356c650244daaeb256448eb43d5a0ba76acc75ab4768f73ac839e631abd5a8123a5691376aae3207ba529340ab446456913137baadfa24c8e8ad98bdc3ebcc8c8f39ba526abad6f4b)))))
(br 64
(br 122
(br 129
(k 6 9 0xb73162f312025b90125f0ba0c9443d0b80cb446a5a45d4125a98d4d5b19117aaa822369a14697c2d1918a3162e4396f4b05b8bd555a21caacbd1945e5b29)
(br 133
(k 7 10 0x2ac8f053cbce70f02c9e7553165e13246cde261f5394aabc3e88bd0c7d25a591299fc24e64fd0725a44e863ecde72a312f12d95a2ea3ab89596750e5aa3146398a8a025daacbe1e4b489cdc96ca67e97)
(k 7 11 0x28c9714325e7e999cc4bb14496da2792e139569fe67132524b6622baad11a8f8c9532556e25c8cd2d8a4a539252c511a56c6626eb22221c62a9caf13f46a5e26f314612733899391135195f4b4696e2971322690ccd8b070ba0899b9cd5a4b8ada192d26ead8c84852d799cc3ea6225686eb5b824a245347d2e98456c051a0eb278e64bcbd134858b0f)))
(br 117
(br 98
(k 6 9 0xf7061cdd2a30def171ee4be1f01103978aea9a7e93176ca6971f0f721d5a3ddda12ef77ec6439d265790128b192333153931139aca8a3f45d98dd52f13)
(br 140
(k 6 10 0x76db423e5536925469da21dfa891511765a23e9726ea37e87edb5da6524a9691f0f3377e89bd44b2cc5da950a9a6f51348871cc3185b4dd1a8922e5da9624ca3aebb662ad)
(br 128
(k 5 9 0x1123dce721cca2268fa1cfaa32b489a4a3e95a8d25e18c938d8ad1f61eb7)
(k 7 11 0x7ece43b4d618c8d3ecd440c31a067d9a89d9daa34d5fb1f0d5469137e8bf21e81cd458546fd15f2fd6d4694b4ddfb133e8ed2733715f8fd34b70893b66e39c89cde3efd4a9371464998c2d8ce4dea24ddda8d11b0e737469fb1f56cc41f54652d375690322743469111f48b9173eca56e254a09d4519ee4dd4b4aca48d9ce16c87a58aca5484a8cf79ba25fb25))))
(br 97
(br 98
(k 6 10 0x10f2bc3f52af32260ff138d8ab87b9c46525a59252b532f711f4ad2546476a9b314ac0c8594d14f8fa32fd3b52a3f50b908fd0da7e9db758986d262929f44c626ed24a98bf5ee97)
(k 7 11 0x3f49ca06a19fc7ea164e5033fd5409cd85cea37e8424ae43a8e171f15a1da9513973a06ad3f9132269525244ddaad7ecc4226a3739ee818f71cf1315b033f8892b6162ac519ee4aca5fb251ee28e8fa1c8f81889bdd0311256c3cfe23c2b62ea31133ea5e17011464b92a25297255fa12e4ac4d3176898bdc7315908f317bd2c98c0d5b19))
(br 87
(br 98
(k 6 9 0x1217e9cc25d064bd21399194bc46c868b0b10631bdc1cc8cd152af320e8ca021da7ea9a9598c0c7b94e2568c98ca59aca7a3243d4b3ce0e734a8890734a85b2da7344dd52f13)
(br 86
(k 6 10 0x113106519ee2a28d899e74b22628d13a984254689d5489c0617391fa8494b9da266a8fd29713a99254650126f1324b0985883a2684a2484ca5e6731354e6da3f48d3e8b78490914e465463fd4e6303)
(k 7 12 0x8d3b41fc85c7c85d54da465da13147d47254695524289a1325153519ee4ed3f0e64b89f370977bd4e262a68781cc5fa890ee83851a35121fb131fb032265b8a9a8d1340dfb079891306343c0c8292b41d4689c2e027d16e4b47d859297e881a764b4ed97d551f8c9130e6546aa899da0e7537ec1c95a0e94a3254c89bb5297ec0e6295)))
(br 132
(k 7 10 0x10b3b426e9da964cca5db6a6a38390744c6b296a31464ba1e4afd1032de620a34163e24ca383cc5fa7d12640d461fc83a1620efda5a8c2dd0b8f83f9470798aecb0a6303438318ff554c428e171f0a72de07251daa883fa2498bb5fa5bc1ce6ad)
(k 7 11 0xed0d63b51f1907bc65da25d19107b692e53cc5fa890aac65da46453cc5fa9514e42cb0bf63e29d513b48198c499fe62ad056b9e367b87e9da894bb14538819eebf5183dd564ad464b96c28ca725e6337469614e52510e13dee24c54c9ea329e0f317e892a02a325e161cd033cd8a7d))))))
(br 76
(br 128
(k 7 9 0xd51ee8f1ee52daa2ab198ddb4468c539ddb451463556615ad5898b3a2abc8195d898d57b8931ef35b6a8ac30c52de3644c96a731b2a88d2dc3b9dac5a2bac1126f2dd1a0eb73c4ca3a26234b78bc0c20d6f0b948791b48d5590b3ac8ba5e89c0d1ef5)
(br 136
(k 7 11 0x9bc2c969da24ab78ea541fd867587f89a12ad1563dd3b61876aac76a3c769a626758bda28ab1d67ba3c4acc2951d630c47bacc2658ec6450e6e3cceb42d1e17b0b44bd4619ea0fe39b0c92aab0913739bd55a5150976847a369bb0c46dce9b9cc23e7a9cc9773d0c41e968791b73a4e3ac5)
(k 7 12 0x89c742968f2ae26c50f716695579864dc8716f2f0b73b4ca47bddd65751d1ee75bb6271928a569193158621e8c95ac575a122328591a4bc955b984c57ad0489839c8f2ae268d42d12494c32527689b956893b6db132165bc255a2f4ad3b430859d165a569daaf17a56b0e3204f9a92676c4c23b0739c2456a3ac362873a1e83841448e745e528d26f1912979adc8eb15eb21)))
(br 136
(br 85
(k 6 9 0xa33dc9726ae71464bd2c7ea163e87f3f6621bd351db4b62abc4ba6e8b9ce52c977bb0c87828e0ec5a5bd42273785851b160e3f5cf09)
(k 7 12 0x43a8c932328598a971ec2330343cc6a714ebd087518f50c5898a3859e68723e62b0d2e1a47ea16a71093a90742d0ea311f9f97a1d4bd22de69739cdc2cd864991f11f39a066510e75cad46217014647ea171f113849264ad0e61b152e1fa8c8fb131fa85c248cbad4f1b14b1150e3a8eb958759d4bd4b8eb2066353a3c21d4646d4e42e1208781a8c7ba1697618fd0a321d2e53c65d6d5))
(br 128
(k 7 12 0xa76aa34bd0e652daaad2364d606ed129569aa40d079c86f3f8a5a073905b55ab421e06d59aa167d11a13989cd606234599be162068d0899bcfb0b9490b11340e0e7b9da8d55abc1039a9daa33184bbdd0f23287c0cfe28c494d59aa5e16c31da568569563228c439cc519394bc6c2d90e8f46bac49849a36962f47f42c3990347a34def5)
(br 144
(k 7 14 0x3f849c1dfb3110739dfa85c941fa9383b1447cf342c39c1e1228c62a5c26b073ce32a5851bf4ad3ce6e1467f1468d315ce731193b5468f89a1c3cd0b1ec839e68d39846c94469fb3111a115fa76b1556af14647939559253cd0b3988e9dac517b254bb0c4962687856b160e11a7323de6f5)
(br 152
(br 48
(k 6 9 0x354bd51c590973f98a29ceb7e82f4e69710ea70e6af469bc234d58c91b0ab355ef131eeeb7ea4c4b89740d86758c54655eed)
(br 40
(k 7 11 0xe7130fa2b50f031da56bac25c81a1c73898ab1cd5e3ac83a1ef5499071ab1376a340bd9b8df139c86f4d64a6a9fc4d64a24d1a5863a7687312e49c6c89aad5ac504bbacf78da06097769270940c40ca376926eb8f84d547092be0e26e7323cd520e7baae26fd)
(k 7 11 0x752349711e4387d558972bc73469ab4b0fd3a8af1cc4946c0c3f4ea5e87f0eafd2c87b8872f62681a3cd5a388dbf4ab35425d037e9d66a4b12e13cbd0c6a73991330c81a9d1e43d1741c57986f755875a9c61a5daa6f084cde267391b8389ba36e7237079c91b07383a8c83aae963f428e3655d2e06ed)))
(k 5 7 0xf50e6479ab470fd8e855c758a1aa8d8c8bd235ea6f0b38c9ea93))))))))
(br 98
(br 64
(br 87
(k 7 10 0x40c9b136ad1da952264a89b2ba837b9133dce681a34759ee20ea6619213ae268191340dfa9713e4f4fd1f52a45ca2a32c322e4ad1961a552e29d21049a2a9a9526218e8af706353c4d1b0f06daa83abf47ba26ed8c87d2828cbf483a0646626ed4a892a0e87a06491da1cc674ac4c818e61f4ed318ed89bdd1aab)
(k 7 11 0x1033dceb1ea6bc3c35e1e990d73adce35d2187a9c8187ec849bc4dd645c908c38bbac485871b14546c14d1b3975c4dce0734abac50ce649a06d727a3f53d4ab0c11b4dbc87dae92b40ed713878f53ad6e43cf5039d0e1ed7085bf47ec3d2a26e42e83251fb197bb0c3b4fd6190f6b91b0b74b1da7ec644c9870fbac4d5697))
(br 76
(br 75
(k 7 12 0x15b13206f51033dd7ac326ea294590a167b8a381b5c9096e56bac2ddd629d862531314e5696eeb06f24d4e24d5ad708544c7953b0cca2228316d6b937759ea44e12ad28647e7e818eb3ba9c7aadce70f08fbac87b5c0e65d90b0c0e63eca5d63b5118dc4d4e44d1b56b9c09f889f62642d0f40dea21f010ca44cf73ec45861464fe43130ed90bdc90a5624d433b8ad27c3daeab)
(k 7 11 0x43c76b9c3dd867a8c387887b0cf573acc6b8617587a9cc79a6c1cc90cdd1aeb2429783c9ce6e24e52d787adc5e91540c5e9cd1a232bd0ba888de22253cfcb339cdc8b8759bcae2f47d1d68d539af290fa5e8eb46c6e1e4049ba0f091214460ef507d88b0c808fa49a2276b5d56a3))
(k 7 11 0x22e485da41a8c1cd1aaf2425787a9cd5a9711330d2e569664248ba12ad30d460de469cd5f0f12e5991356b9c3787ec4c7ebdd0321261c3c3f626878fd8cabc8c92630d099a9daa398856cd49304bb5caf7e95a5115e8d232153399534bc65ee236a5c4dceed9083e9fa76d5476c6444e6e8c8ea1f4ad3b489a12fd28a5c4c52b6ba0e07a1452e7d11d28b0e6e30ced8ca8e22ab)))
(br 94
(br 72
(br 106
(k 6 8 0x99759036bab45191210b3ea8e024248d24c24dae970796badd5b0f0f3203034f844d1a7d5183ea350930d5abf)
(br 71
(k 5 8 0x40ca32321eb195ba5c4648cc4dee119389d48ba7cb781afc46d3e26c89bd430cb238c6546e7)
(br 57
(k 7 12 0x3d440dea40daf19101465ee21ef33ac4c6031b4657e9b087a0c8d8c9ceb313611740d1b254057e22f0f21737087a2f4337b9dea2529b97e591320babf619da718ca8c46dd66b90b1866ba7a89c0cf7216799ef3746e3222446c0425e223785d1356f371ae4ce2684ca61e0ff13117379095bc0c8c9fa4690f3dcfe5bcdc75a123f51961c6d7ead)
(k 5 8 0x12d454449460de9b5689b1364495b435fc9426cb75fc045f93e519662fc8ab9d8719))))
(br 76
(br 115
(k 6 9 0xa89fc404ca9b1ea3d5464052f192022b501a8913146f50e65d94701a185192e5dbd42ee42d711754d47138c9bc3f8a34d85db5e32ed)
(k 7 11 0x85b0c2de4aeb20685b5c16f1b75c0444c949aad7568a1c846b90b2dd2e44547377a8d716eeb44c2429728dd689c6c6bb56030f10f3dd861268896f0f1455996f036b85bc0dea21c7bc4c89a42f516e48506d75d838a3488c74c3206f551856c4c28ccac322280a42f50f788a0242d1390b5d2f19))
(k 7 12 0x1052fce721e43ea27f0bf47dd66bbf41113cc0d8639c3cc0daf191d63ac88b5e1e18c759aefd7387ebad7ea721e46dce7ba0a1857e9b13627c9b8288da6dcebb18642cfa6b87d30e362124263e8730c3ccfe859f49bb5cca3acd76a8848eb40e6240d136bbf46ba354e076a1c7d89c6c6ba121bd093f8209bd1a731d66bb555a43c759118799461c6cd5105379cd3697)))
(br 86
(br 72
(br 85
(br 129
(k 6 9 0x22e1fdef1926a7ea333127a2dd7f0906f07983cd4b7a58a70fe4b8879ad4f352de5e43c1cd6f2f16f175fbd411aa79a837c1ca7263178c89abf48d2aa839fd7f13)
(br 123
(k 6 12 0x1cd3307d2332545ced7e919858ed1f4974689325d3654c92cfc8525c4cc5476accff1312e44d322a627c65da233134ccded7125297137ea1621489c54fe2267b20c6f26e3f9cc8dc5632c3)
(br 135
(k 7 13 0x4249d8e60fe2792e8acbd4b28dce2dc972548ba8e16f51ce39e32c310a23294a0418d4e61a133573c4c1acde3393344ca1a266728e2a45cb326c8986f4d469a198c8d14e26adce642d4344c498df2b4b861d0c1ce664f48bc86869b3f48889b4093344cdf190269ce8609a7399adc9ed7)
(k 6 10 0x4f22aa599c51a5c12f3f4ce324cdcf1307d4246f3b6961667399c1c19c8b933838852127aa27159b9bd4613589cfd2f0b26e849130a998d179896673839090fec308d46662a1c4dcf1b))))
(br 106
(k 6 12 0x79bad1f1ee81a16d70af28e060ba934b89712eeb12ed740e3e4260e4a62630ceb16e4bb5d139e873234425ae979890344cc380c3c46ce67985063eb781881a362621e819fd86bf)
(br 141
(br 95
(k 6 7 0x11f107499f424dfa46a9c4084396e7353bac40907498a0a4dfa23e47ce70324d6f090fe0e67f40e6a24c7310f037e8e752d1540c818937b9ce32c3)
(br 115
(k 7 9 0x10923ec32125548cd7627292264b8eb44e4a3ad1325e32ed2269a8a72651323ec38cc5421d8644d265189328e9625a28d1b314293523f198a924768fe1db251db317e913226c38c842513949db2526a7e8a346cc50a81)
(k 7 10 0xed598b38a8a781c4c2dcf74ddda29c998abac599861bc37a9cb714ec3424e63ac29ebb1346c3c23e809fa47e32937589494e2aaae9ac934c9db1989880a3eeb22684c3c29ced2662629c9975c64e697)))
(br 155
(br 57
(k 7 11 0x132f34b8ed2270b9fa660b34c9db1335cc37b88aa64a730c47d1730d06ed75c641748153859a64814191725e6b8fe175118ca652e42cfd1fc254a385915a1d0453bccde0eb35d3253c844f5ae4f612795b894a2a7d16e991bd1b0f1e6234c3212b7879ee0fe7d30ca72ddd6bf)
(k 7 10 0x1ce5fc4c73b5c5b9daeb113949da87a1442c8ba26e7518d78791317ec37b88ca1c53a34bf2ddd715146232eb798d72fc4f532466ba84bce26971d620e1e1fa8ca8dce5f835a9c44dd67b92951b9d0a81))
(br 148
(br 115
(k 6 8 0x28cf743c47d1987b5d090f324d2e1db4b1db517ba1e2cca309e931fe67132324c5197e8fe45d0f1517ba1e99c4d0a81)
(k 7 11 0x3d44ce260b354e26737b8d73dc53a2f1381845deb0307340e62f74181ae997ba071327e216d744dee44e06734bc6429cf7618f318703119619ce62848848979e99440ce71f1265998651c65316b82cd3319186538a74ccd43dd3626d1953a0484a5c40d5d5393199a36270f21230e1e45c7d226c37b92f45c53a2f1311f2056f0926a40b0e06bf))
(k 6 9 0x10757823b0dee81a0c758eb22ef73991747d1311337907539871981afc7b91f7e87aa626bccc89bae3244cfe47c51c5d131ee89c050ae7))))))
(br 64
(br 93
(k 6 9 0x6f98a6caf1da2d8ded726275a0c2d8eb4183dd373135cde0ded71264dc7e1305131768a3848ed75afc3f8a3378fd41d1f23e9b8491913717758a313351c5c84820a8c9b8bd4daee7)
(br 87
(k 7 13 0x1ae2a6fd1fe629529644d534cc839af4b39a6c3e8999fa7bd4ca3aa7039890384a8c504e68188bce54b40e0a3d451cc47b9d6ed2964ab0e32831461bce63d4a329e060a8d4cf73cd03989ae6f20642a9c5554b518e647caaadb13819f60a22e206a3a09bc4a54639894a8e067d0a342a9e1e8d)
(br 107
(k 7 10 0x136a71fa4dc3d1922e19c5740c738c93114f510fb2987a348996d4c62e43c38c4ca0c5e9621c632127f0d64c4e2318b7390a9c7c35c5dfb4b279314f51f4949ec5c89a2eed42b9c838fd46439a34ceab)
(br 97
(k 7 9 0x73215030678b86711c7f7baac466362128c95e6e44c7f465ee4d47ac6606bf07ec7d0e45c9a98c98bf49a8a9a531f7e93e9646d1707a8d94e27c4c9f92927c7e7246d0f45c166a23d68629e631309ebf61209efd98c7d0ae7)
(br 117
(k 6 10 0x4da9ced22e45ca78c91729e1e15ca79ba348c9179ba0c8da3e2149b1162e4c41e5fb1f8491744c92a6213e3f1b7688da3e8753937237391fa4f3eb9c7687bbb438a9ce6234fabf)
(br 122
(k 6 8 0x1372ac29ce70f1363e97e2166f1cc7d55c1c8c9191f4a7898a0aa70717ea73990f032668788ccec9b8b8928fb4b4ce26e7)
(k 7 11 0x1192332b2668d83f94e27c66a7072a68b8a745d0ae7125296ed0c6a773853a2f0543c53b9d3613199c144f8ceab1692346313e960e24f9cb9c3891abf3ec4ca08a09ce1e22e851ce0a0e6bf14139aae0e22639afc898a73990f0581913276fd11b839294ed538fa268711742a6dcf09)))))))
(br 76
(br 75
(k 7 11 0x42d0f1196abcc4662222319b4a4243d5e0fee72524a6a246e030f3ec4c4850f89a3f09113486520e70f21f132030355bd450cf3979ee0b35311539d0cf39089ac549ad44ed0899a9db21898466a67326a48632932869a9438cc4e3647c768eda5a43196abac3b6260e2819270f9490f42c88a431324287ca4e644d0b2230f5590b23209e79a0c3c84c85aad7)
(k 5 8 0x10f2029086ba2729879cc20313379dad50ed1be26759ae44dea3d50946dcebb))
(br 85
(k 6 10 0x13717c7f0ff2b20f0910144509839117388d8bbd48c911858f739cfec322e45d19768930a3350aaed9088493e22d726e878fe4ddfa3f6163f50b8490b2130f40dea1fa3b6431342dae97)
(k 7 11 0xf44f0de879ce850c34266a22684b9ddaa312143e263cdea3cd0b84a5c3d8972fc24e6284c3d4e25c8d9b9cc4b8de39c9776873cc54e21e8d39cbf25cfa1fabf1fae72430584815ca2e72fc39a344f91a3588d29917424ed518e697758e720639afd871b1064051a30d7e3acd74257608d8f95123e551da8bcc632eb2168c90987b5d2ed5)))))
(k 6 11 0x11ad730c0de3ea8c1dc711f66b1346abe030f0af4a9212267b8f7a0a464a237070fa619aef70fa35d1346c3e02ab186578af4a8da2ecaf1ae3acd75d913226710c295579bd1a2bc89b5c5dbaddb19)))))
(br 128
(br 76
(br 90
(br 122
(br 148
(k 7 9 0x40c93b9c9fa4e91c2c7ba06899ce5ac5985cb48991348e0640d0b24f1396a34968972edce45ca38c54096f2f44e061cea5c9d1910352d03432cdeead14322727739137591925e6ba334b7b88bd0d272dd1981838a8c9f86584cf616bd)
(k 7 11 0x52d5b412824863291a1673af452c8198a39cbd5a2dd0b46850d139392721ea5cbce6ad88d142833d3687bc5d2346890c5d132828cc0c216731fe4e42d767b8a0a4b174bc35cd61125b43c8e07535ea3c16e52e468d1ce246a5c9d033cab68221e52e4e4bd277bab622ab))
(br 132
(br 118
(k 7 13 0x2ac23cd72ce5e8384be7e93b5e2675d4c97c6c9fa0ed51038b8a311b83ace763bd273acd723e93a0e73a991f0c581c5c9d8b31c4879ac1d273d883accd73bc20f4539b165e4d4938872cc719ac1d036ad2c35ea63ac3ad1ed746c93c365e49caaa6b071133fb5dab2324648c5265f139392747d212cddee7)
(k 7 11 0x46ce34106555cd44d61621673ca4e25d28a40c3992f0b949271773542daa216d58f8948651e4c355cd58a04593ca4399573524e1ce1620e87cd4e2d559ab41df171de81cbe823545bd064614a2ceb29193d89c9cacbbdcf0d091a966b28e4a26a731ceef0d6246d7439fd1226a6190f0b24eef1df1f26a738c31ce1627a9a9cdde8f10b24689a1e6a49cef12f0b9eb5ccabd))
(br 82
(br 56
(k 7 13 0x8192785ca43dd2740d41479b443890ced460eb40d0e51d547ba073d948a30a31ceaa878d9273dc44e7b0347af49da464f52312e51d2ea61773b44c47c9d1b2a6eb237232764092146c81ca5452bd2e5e2429ea5c83aed036a847d47391772111f2773bb493a261219189fa1e81d25454e65e4f1ef413b92911349dceed5067a1764e52ee743ca2d06570d)
(k 7 10 0x46c3bca493a06899ee8f11b779215b9ce44d4154c51c6e1642c44e171916e859de532d1de8c8599ab19898ef39e42ed083958ef2dcef0d0eb0ae6a9cf2725a9e87390bbdda12d1cea5c9d1b39bbd7a89))
(br 72
(br 86
(k 7 11 0x2bceb0ff130c5a5bdc759cc578fe11e860e6872dd8a16e732be3f2707f21d867585bcfc62a86b3a3f2993a27031ce39d865b8c339c819ce8a49c43c4c4b54ba1bdc24e4ee794893d0d56287132528994ba19298fc9daa4f0c22490bb38185eec33ad1315e6ba187ba068db0d8a771560ee43a1f132529a88788c9ce6b3)
(k 7 11 0x4a49798649e16888b794994858c33882cce31335c40dae38c2e533d0ee16f294d494b14e655881965aa8d16642cb33583fa3e2623dee46481cf48896f1b35444e36819191fe4e8f38af48da4e46c9ea5f278383fc6d27156938fe57919194774bb5e2610797a7b2710e3888796c4e062345565221ca99c6332f7593f44c9587322ccb2711e47d1394badceed))
(br 162
(br 107
(k 6 8 0x2222dc3bc2cbb2d0711dd8a8d22e8589cb14b742e5e1c4629dc93a166588c3483a2624f071aa1c4c509f273dc4e9618b1f49c1ddd693c4dceed)
(br 117
(k 6 9 0x2dcc523421cca8c95a2ce13e3ead434e225ead5bc444689395b113890d4a58ae725e49e2649d130c5408c527c7e9652c31526a19471f11a4a4e262c4dceed)
(br 97
(k 7 11 0x28e7721d5b2918a505591c6331725a22e43ab6320b64f1112f44ca5a1d5b3514b4662e11b8786116679a5ab50d8888c8a5d9e4ea188ca86611c566ad94bdc49d0fb5ab24b51f49d0f88957504aba4f2d12f0f9ac2c43cf7628879437bab65249c1c4ca24c7f56d0e22e7)
(k 7 10 0x4bd1107b93ca488c2c8893f85c6418a56c44ed3d883bb51a2b49aa4eed6ad2c629117b8b393b9c598b37b88d4bc8790f38b562621af71ac4491f1ad5a870aa4648d30acc97a529c9c60605b9ae873f23e2b4d70312796c4c43ce2a32be8790737ace16af))))
(br 172
(br 107
(k 6 10 0x2cc858469da6159a43190c2818e63b49e0e6819ac9fa5e9193e1a770e71de1a52ce776b1449e1a39d0bae8b75e9949e83b88d9cd1f2508da1ccb3d5e893c4d1b768a8d043ba34a09961a41)
(br 117
(k 6 9 0x11a76a3c2dd7a2dc43c651376ca423c770b3294688725d5a0873bd557a10e6176c6c95a7e93873b14efb1889a4ee748cb62560b64ee748d0f0d)
(k 7 11 0x4648cbdc4367e93c2c1fdee4acb393b9c598b381859ab50d8582ca3442d5a46ca4469da56b5485c3626af0da11e594697a256591961a1ee87a964f1ee39acd5a0d63b9ce478f743c6a91f279aa34578fe398871fc9e1cd66ad2267391b0e70347af48190391a1e73c3482c3)))
(br 182
(k 7 11 0x651c40cb276190b48dae8f0d74792138c6c29651c85ae161899eed73ad1f3515e23293a43532730d25e48539a5a471b6b88dce454e5f1975bb49ca3242cf724e9ea7313578ef43c9abdd8625f254d48994644ce476cf5aed51aa3566a768ed4347ba4ed511a769494e5ab13579271aaa0c2ca0b9c8b94173d1c93a965e9ab2324e55d27858d5879ef3561886862c35cf41233352329a94b4bce79cbb5d641)
(k 7 10 0x2f4ed22276d842f64e4d51181b0c858bb919da2072342d139a91729688c0c8891139d7a4fddb13b0b5c52c9e1cd664f489ab4b357850dee1cd66ad1239e8cabd619192253d045b9dda5753d5e995af291ce3b6963b44ed2344c9e21d66ad57832af481a1e16735939eead10345e9687849ce2bd91cf58608322c879aaf437a473d089cd4ca45d2748d139ebb5aed5))))))))
(br 106
(br 115
(k 7 11 0x90a272329c4da168c8870659da6c7d89a8c879137b923464a1a3f27247094bab4849ae35ca5938466170944c3b632d751acc9184da326d232a32332128a15a793dc87368ed90c9d4a484a3147232421f5470b8488c9b41b4e32110bab91f42e8a0da7190acc15c7f91a8daebb)
(br 135
(k 7 11 0x948973cab424cab49ca0a4e9756a942ac7925d5a599470915651c4c469465eb5c5693e538b3295162ac4494e8d518ab10b51a9c1b4793ea952ec310b3e87d9e95a8c9ee2ba7f1073f9f55648d3529b29073a187789bdc3ea8d1aaf)
(k 7 12 0x236ef0c32bca597877b0c9ec9cf3031dea32064bd294d4a561bdc5d95a2070b578ef15e83a4e7f558d74684baacb312ead1aebb3ca262bc5d95e8d15e56893a95de979088483ec2d869711a77b5d47231035e88da06d759843c2c2b61246c1c55d4546b5d76216819451db2189a355e15a5295e61c2c1e67a43c0c2f6062f616d74b8bd3bc164b3469095ec2c21c91acd1a76b5d4719)))
(br 98
(br 81
(k 6 11 0x1d66b9867ac0c7ac2c89af425e3686c8c2523ddeab3469da12f1b5ec6448c6bc46360fa46a9c89895a5ca775a12bd9492986c3c22e839f6121f5ea12e4f9f5862149f21e4293daeab)
(br 75
(br 85
(k 6 7 0x28a90a1f090f2878879e5ea899f485a264345d3b6421aca1a46771f61ed728a1961a10f3cd34ba4850f3d51a1e4fac3)
(k 7 13 0x8799443ccb1b1ce232ed758498e661ca61e39c73a447aa126b8e640d870f9783adce9321e3ad0f73909859cc1ce1e0731de9a5d73b0e420f594a8b35123111d648bb49084fa29d6e728a3b52275c6446497a9b2b94c3e26a7073859ee4661242c91a3c85a07297a89091997ca490a5f2375adc48dd612191bd425b4543cfb131ce43646eb2b88594589a1c84a26913acca4fd1321f292527590b849dce6ad))
(k 7 10 0xeb46c3acf7569031667316e2cdda91c6d1b19085ab43c91ab3399230e6a69e636234b32b416ead3ccbc6197a49d5b211ae4bc8d53c4e530f07325244ddaeb5387b87f0b68793a055a222769cd66e72068787ac8dce3d48da1aeb097bad033dd1b19246469ee1d66b9e4759ae8d97c3d6e206c33d47bc647a9870f09dc652b6188f7ab9d668b)))
(br 94
(br 115
(k 7 12 0x11926c8b10b53a5c484e648506bb11f4d8714849cbd6867792d1ea84d06164e52130d13272f542632a31663f923458a54b82464eb344dee8f08f46646247275987590b50e432321f1323285a9c84a26ad4b8f535c7f2127ac84eb5d8ad1193b4e6b34886530d131218b8651fe46f5212ef09fa1e7348c640cb0991c2d4729)
(br 75
(br 141
(k 6 12 0x12730c9dc4c7796e89a42446863bced8fbac77b5c4f64e619af0b1554f64e30d09859de195d648477a95af2314a5190b8488fab5223dc619ae84c2e431918647e122ddd6899af0f)
(k 7 10 0x1132270b0d744e17231868492242ca7529216bc6435e1642e2622ef542cc340c30d0b52c4e3244c89c2c89a4235d1385c6435a2723a9a3c30dee49cc38183e916eb8f92730cd78587d216a515a918985bc2c89a428f1463bcb775996461dc47d5a10b9da94b72c9cc24e5d5ba3e32212592126191951a271f16e48a12212a3859f41bc7353b5e1f29))
(k 7 10 0x40c3fa42bb0439ce4e23e069121645d0394a8c22e9193a127588b6b91f2ccd7909470f037c4c24a42f516ed75d84d5665b9cd224a5460b70e6b37b9133ad472987875a42bb28c8f0d73ad0e51c6e468d)))
(br 75
(br 134
(k 5 10 0x1210ef42e826d43c73a1e96c9c8590387a46af12773a1f131ce8fbac44dce1e6462dc75bbe8309)
(br 85
(k 6 9 0xf72165ba9491a06f514a48d037a90b89d9c1230b35884c2c43d4b81bd4f27b8879fd0b899f449d4a244a59e5217a84b61673d152143e2743)
(k 7 10 0x10b07bc5d0ba1a3f1910b9f90b819438bc3c87a3245e864d52d14b0f859dca188193e3e28b035790b48c85a470f848910fa8fc3e2642d5350caba1e90c8c3fa4287c4cae42ca1c6484c3ce7290eb919273aef20e6a511988a1f133ae86216819d71943c87c4e3f1b)))
(br 93
(k 6 9 0x3ad061066b16e790eb41bde861d6871d72f4863e49d1b085d160e7b9cd6719212425660daa54247bbae1a1e4a2a95091363fbad02e7)
(br 87
(k 4 6 0x48d0f898b37bca489875c4e470d)
(br 85
(k 6 11 0x11b09f0f0fe3689ef71197ba27032163f87f87888cb4e77b91322287a46a0c9e076722a25b0b46d133dd0f3986f29cb71fe067d24e8792f49d1381d0c1e606738309cd6eb3)
(k 7 12 0x11b081418eb0734446184f1cdeb2941bde861df2740ceb8f85b9da3dd067359c646192624eb74196616679287170b71dcb33cc2ce640c81a267312742d4e6b09f1f16eb39491330c9316e469cc39ace370f04f2cdee3dc75d754b1ee4d90e3fc9d02e7)))))))))
(br 72
(br 106
(br 90
(br 132
(k 7 12 0x2bcfd10b4ee1e09dc1e362ae1efda59cc6192619498a24c635d165e8a0c1dda18d5a2bc931566bbf4bd14183bb424dcead2791342c6b88955bf4bd20eed28285ab4e7270fd48dce0d691cbe169708125cab2de5e4d57a5148994152cd73556893d04aacd5db03)
(br 148
(k 7 10 0x15657c9c7e85d247272c661bf4b79ec3c91a262bb1387831ab64ee72365789ec8e4e24e18c6f619351bdaf3d87c2c6b94535e8635dfa3f4c22b456abe4e20cc34bbdc7e89721cf7af88fd0523059b3a3f5f9393d08744a5dae1575f8987e9947127a7d0d69390f89ab55f03)
(br 68
(k 7 11 0x11b11748c6bc6d1177d2c48e7a92c0c4d69605e95b3593c4dce858a5a6b2715b03919131ce18e96ad1eebd1ce44d03a5bf6234914b778d749e0640d277b9271aeef3de3626a20e62fd879033dc3d8e7270ed98a6a91bf47f89893c0c779af1b26a1ec631d64f132d9030e793c4c4c4d7a5c6d0e2ac7b2267526afd2b61759)
(k 6 9 0x7ed2c7322673a161fe47270bf93a27032aa39a067e9da9e8769941fd1381949939f5562ac7ba1e81b0c5b8c6acc9d5a79))))
(br 86
(k 7 10 0x10724e84c0c93881ca51a77839c9cef24e4a45bc263f03a0afc41cfe5195e17e3c91a7f9381f64eef4b83b9e44a4d72725e5189aa4e6b5fc260723065619122b2c33c844e07352dc29d870b26213ece40e3f279485fd047907325cf30b84c3c0ed34a366222ef743e2644c26e2aa314626e4685a5e1244c44d566328244dda84a4e4ee7)
(k 7 11 0x790a3578711dd868d1da44aac3f6521fb298b913538716190720efd849130f39c4a47ba06519651a212619e48d24616607417eafc1a5095f88d43c89b9c499869793d555132250981afd3e1035fb0c4ba1e26dce7d21e5f89b73c2546bd)))
(br 94
(br 141
(k 7 11 0x2cdee51ca44390351c8c2b4a361c644d8b7212424694da8d1e22481955316765bca65a26c495093b9314262e738784bd3d85c2477bb428d1ec38ca5c1cca39d9d64a64a4652327ca345927207318b90345c2dd1f238489b14671146594c493a0688c7c4f87152a3d86bf045a3e4e2be8f81842d0e8922e5bafce642c7d085964ee3e8873f4ef42d127316e2dc666186b85a3d2eb5)
(br 148
(br 57
(k 7 11 0x30c4bc3c759863f893a96ef9783f54a5bd0452b0e06bf146e707d5183ea8c9226ca318687ab4d28d0e7938971bdee8790f8588bd2cd749c93b0e0624eed89c648ca1e10e5fc9cb7758889fa872de060e47d081a1c9a891192ea265f9652eb5)
(k 7 11 0xbf1865f8bf42c4b97ec341a9477a321bd363e8971d70341a8c7384286ba5b9d467b85fa0c9344ca3106c387841986bf81ab43f52517e831f52eb51ce7b8bf2d64e0b641ad45aa126194646517117274f96ebf818692163dd2740e32a50aab5119378d21756b2524681add2e8f))
(br 71
(k 7 10 0x113939ee44d2e81ad430c9f81afc898b5938f7113acc9d1284b9c49c1eb174bbde8625e1628c978989f30c4fc5d0b81c6452885c25462265a113035f8a09a41464e892830973844a13271fa84c0c4489e9ae12975a8a32268bbdc7b845a95cf2712718693c5d7e282fd5ac0c3a96eb091714690a27237e885ad4a392a5e3353)
(k 6 9 0x12e28c51ab51b231464d893c955ae7136216a307ec8d1f51d05ce5ac2430d0351840dea42e76a34193655d4b3dc20d872722e84a2661c0d5b19))))
(br 90
(br 148
(br 118
(k 7 9 0x713151b2bc2e8e288c9c2275f3152e2248992ead93b9c29c8fa5687a5a5e48d1b9e87391aa725c38b14af89bac29c7ea1e9649d531ecc39e85d08f196aa71297112be9eab65e2b41c52e93d7c56b162703)
(br 70
(k 7 11 0x7d0fe2ad2e44d2b2fcf581964399c4a5a2644d2743dce52c96cbcbf15f13758a72ac710ab3ca265f90e4981d848190e40dee5fc947b8733b8eb40d213ddea5fbf443ce64b8ab4be4e49c97738977b8c321ca39025bcbcbf1562bd02f70de2047243c4e06ad)
(br 82
(k 6 8 0x87c2c8796f03399c43885991e71978879ce165d0399641ccb32f1eb0b2ecb4879ee81855bdc9ec0c8a40c479c5864f616fd)
(k 7 13 0x7390385a1c971ee979ce85aac398f74bce742d56ad21620cb22dcc516c73bd429caf1765e49e270b3e8c311f8c94b6bbac4b956e71ea25d279ec2c20d2e50d5ef727a43c0dfa2bc879cca7811cc5359cc7fb3a3f2722693b9c5b8c3186fda58af2328393bdc5b8bf2dd06628a5bdc870926b57c0d5a81))))
(br 118
(k 7 10 0x49c88c0caca242832f81c248185395b2714eeb8c82be9693a06ad84a043bce7938899cd2725dd6224586830981a3c3f626578890733c8c390bbc44a12e712b0b75389c1e4e1fa889e49aa5b1381aac568ad819031de81d2eb24bcc34487325cc34bc4bd4b98c8c1e4873992e14a712b607418493b4bc8492324e4e1564bc8dae21cd759bbc3988f29c879393d4bbac9da7a12727a0c1e331b)
(br 136
(k 7 10 0x73a16ab0e62ae072d23639d0b1d48124ef555bf4598b38d8b305f59c9d56262a2d6502ad11b2adfa52a2423d4a1568323c85994ba187270f661aac2fc49966f71df4b938a54ed871b7e8b346c1872759aac4bd133de86629458fa055b19)
(k 7 13 0xad4647307ec0c39a06ad3ca331b0ad52cf27baac17441e4e7e8b3569e51955832bf430e1e3986b3164ead0af3ad1356c6439c1cc9740e5e89c2cfa12f537e8758eb73d2d272f298c0d5b0940cd45048d3888389a9eaac4267b592e891c645653d85c6c85a1256512283238ca3c52cf21cf5944aadfaa5))))
(br 98
(br 118
(k 6 9 0x1d681a272908540c9794c8c2271b8384babca098646a9c49c978dab5d71912e29a4384f90ca513758465d68156966e7)
(k 7 10 0x45ca739dfa3f439ab4e734c441fb1907d358c343843bf52f295783f6329723244c8792175bf652e7538978539e58689ca43acf71eec341c643acf749e3249e52e756a045b9ce0a7569e43de4a56c650243d1948e360e6b310e51abc5861e4b90a24b192270f81a9c4ba4e7792725dce4bc61a8c53a2f1381ab6528d))
(br 85
(br 89
(k 5 8 0x19e4e7911b2514193a0e73c244448899e4e73852ca41fe8e93927a5c45eec3206ed)
(br 118
(k 5 6 0x46d271318d9131164f0711a49d86426830324ee7)
(br 136
(k 6 9 0x216a1c9d3144c7ba0689898c5c98d04d2859bc44e067391385a9c409f48d8a5b9e1e45c7ea168ca9e062ce3696d0b93849d3bb387f26e624f1b5eec3)
(br 82
(k 6 9 0x10342ce7146449071721673a9cc30e761894a34790f3418ba133120e50481b0c87a2e93b9dfa29d1a22e53c0cc622e53c3d2740c8ca126d18e166b)
(k 7 11 0xa724e7b86b87b0c216839ce6b3cc246190f40e8719061bf61e3de9629c85d064e30d0f52c5396e93d060642c61b9c77c6c618c344dcf0f3dc22a123e94e50c7d1acb3c3d8727ba9031ef312067daf90b39d0f06785c9c848bf5b9174264f0311781bdd07292320d7191e68214e6b1f4539863ed7c879ee42c673de4e49e06831ce30e4e5398e528d)))))
(br 64
(br 140
(k 7 13 0x4fc5f9ee611864fe167315383d2c4a5534197e469ce7694e2772954d87271065fc0c538a7618af468a33ad030f594881bd422c9e2e45c8baa72761bdd061475d1372773d0c849d63ad7e236a9c1ceba58872fd2193894afe071f)
(k 7 11 0x1e493861a8e07291453798640d4129c88945acb0cf218679848c31274198651c2c28d5e938a3618a789c0e530f0de6189a9dec33c9350b798a3f41848b749cc318612741cc51f468835bc0cef94afc49e8a263273c8a2bb449d313ccd421ca391a3e93d061214342d3b9fa1445d1f44eea3bc8ba3efd27d2c5194b61a270f24a89a2e61bdc30d177b8c33fc9e52e7))
(br 141
(k 6 8 0xe6c314ea5117349da43c42e3f1952a5c3491f6187e96f3147d4abf0ef949077684dc9ceb9191729e1e0c3a4d0c7690f94a47313b9411233bb0c227078cbb5668d)
(k 7 10 0x50443c5989743e1719ac83cc0c8cc2e82a5030cba791a61e23e695f861a946947c61ace33113b41bd0904f93a06c334891a5d0322651a4ee77692724e89c0c4b8c344e06774683de8640e3e40d273dc769868359c647b93147e06bf1862833147cb35291330cb716eb346c3ce729))))))))
(br 90
(br 106
(br 82
(br 118
(k 5 9 0x8fa46fd7394b77a8c9c8efa5c6c438a73987945c9c49c9393ca3b391703)
(k 7 12 0x2329187387e04379134ec6bc8d17a5da485ce44d5ee87891a1f351773d85935246a5cf5de7d05da4ee717651c2e722963994642d773b21e5dcbd310bb28e1648d1781ce4216a321689aec2dc0e7335b6a3435d039c844e4640e3f3914f291a9394a49492948e63752461cc6716c6b93e9613c7340e1f353e88b91391ce531b6893d0d3127689a4eb314b2d916339292ab5c28c51b5c9e43d23209f67afd))
(br 107
(k 7 11 0x27bdc8da1e0ccab4154b14b21ce71b097d6484cd4e70f89a9c3b5234686f9e891bbd0f0df0b828a5c6d0f7b91f46d0b40d0e972322972377840d2dfa4a5314d50344d234691f46c468ea408c7131114a5fa1fa812366b0f036a348121e639a93977c8ec63f476c6481c8c538ae8d5991b29673c4d0ea3)
(k 7 12 0x55bf453c9c559465396c43dce29e4eb30a793c2c52ce751a1c73a063f82d9672f0ff13938a344dfa48d131233a8e725d02a385893bb5352fc930979ac0c22e8fbf54649e26e7102898569fa8151c2ce624ea726b0342c85a26e743c247b90f40c47c9cf755885a1e730ae8589a9df4b43c0d4611a8fafc8720b0b262555293ebdd2ec3)))
(br 85
(br 82
(k 6 8 0x13539903318732bca346ce4318ef76c44398e742c28e9673bb6da1cd4e3bc8b9ae7bd4c8ba4e6bc2c7ba1e93b9c9efd)
(br 118
(k 5 6 0x3bc93b9c4688d83abc93847c9dde49dcec3236579134b88d18c8dbbd46d7)
(br 130
(k 5 8 0x7f20e8d42c85891a167d46abc2b52346b0c2173d5656d368393e92712d3ece51ad7)
(k 7 12 0x4948c897acab4fd1464ba073927245d467babc2575911739e723920b0c7e91328e72d71ce85a3212f0b39e720d6fd1467d848519ee8d08bd0e26aa9fb0b5790325c93a0643dce6b12e43dcea33dd860fb3912128dce85bf5ae810fa30c7d568af7e844cf759a167d0e740cf7a5bd51b2909fc2cf7378af1cef50f777b0e960a39c9f66a2bc27b5ceb11))))
(br 148
(br 82
(k 7 11 0x3b4969da5e98e4e4694f4ee17390c685927768615ec44398f71cd6647895bac39c3d1a0a7a193d9dbac9eaab03768338b32d95c2da3c8590f9a9cd7a7111e35dd67b881a3c81a9d1a24eeb1aef724e27b2352e2e87c0cae2cf2343e16fd)
(br 70
(k 6 9 0x494ad2bc3dca310eeb928c3568f70e6a3579542ce26858495690b43dfa206a725cae3dc8728d5e7d157518eb40d1345d25a590b10f0344c4bbdcdef5)
(k 7 13 0x216ad0fe29caf9387b21e6f859f42bc630a357c2cfa1537b95340d0e9710ea723e8b9ee87a1673a8dfa084c7d0e23f0b50d356191f578faa30e61cc7d51851c0d5ea756a04939462052e21caf24ec381829e96710a7389fb3142435c87518931ed4e24c874b955d623efd0c349ceb2b954919179c9237ea4f0973bb43e9864452543887858426a681a1dfa1ae398fa4f1d6bf0fd7588c9fb4b81a1d4ebd)))
(br 141
(br 82
(k 6 10 0x2929e8611cd7a49d19769c4469075ea2e4b493916bd2360a49c37a4621ebeeb2a69390546c1dda414bd85ce4aca2e4c52d1232bcf5da56616fd0fd42d4e3bcc342d7b11)
(k 7 10 0x3acd715ac3216a71d66b90b3e9d424d6624e8f14e40d0c29e728d7583ea048d116970fa8591aa76b8ad2167d1d4919268d61c1488891bf5d64443ec2dae4148cc448d42d8648d0b848bf2168753af43be763be5e04bbbe5f09438a991aa728c1aca32a90e977585b52c27239a3696a311910eef9791a976b8a310e49e066ba5d86ed))
(br 71
(br 82
(k 6 10 0x52c7697b2740c73a16234ed49d13759353b4bd81ce4ac8eb22c45c0eae22cf7117035ebf440c82bad0b9ca23451ee4448b758f7222eb11639b9e4f61)
(k 7 13 0x468eb132227697a3acd746c0c4690954d0b5e9cc39d0b3ae0a4d438bb5111da46bad7ec3073bacd70aec3369fa2130b3e875888409b477a167d828e7216759af5710e42d4b40d8675cac9cc151a246d712e738e78fa46eb2470376a8c5e8ea54d2e2354644dce0e69720a88a8e16232a5cd5111faed818e71da73c4489c15d6a7))
(br 64
(br 169
(br 82
(k 5 8 0x17a769c4539469e90b9690b5e839a9c8b28ddb3910b4388fa0ee71ce9191fa595d46fd)
(k 7 11 0x7393c670739aa1c415131cdd62f484c7d0e23ee704173af489bb58621289a1735414fa40c730ed42c9e830bd3f4824394dae97113226d74b90b938ed818585db1375a9c1f61221dd6234fd6b90335cf715d8644c2b47d91a27097387d1233ec261622691bac469393eb5e0a1cf3b3ac4b91f73b0c84a720fc7793c57a5b5ddaa3))
(k 7 10 0x468fa30d5a2347d2b61e234ad1f451b5e96234ad4b418657a8d5b0f85cd43e86b5a4859f65a28c85a9d5b1108d52897cf47d235ae4ad2743dd62732f15a8d8983ece4ad85c1440d27359033be3e6b847d11819df4b9c89791f61bbe12ed))
(k 6 9 0x25a87c2caca944e66a37ab2073351bc934687152c142169728e5a568ad42d4e52c4452e2e1c48d296ef8f939939273be22ed)))))))
(br 94
(br 75
(k 7 10 0x212871f4d7216c32863ac87819093b6266195c1f612759ae42d8621276c4cc32bc6c61891a074f30d096bb54619ae35dfa35c5fb0d1a21ec3212988fb134da9c8983fa1f1394909212234c329399aaad)
(k 7 12 0x2949b0d783a067bc644d98646dae24e6bca51b1bca7295d7051d61ea75c8d3e5284fca4d51d7053dd36e708f4c53620473759094c58626ceb53afc1d67d4f9361361cd4a838c86b94a4dc5e0a106a513f291234db55cebb))
(br 86
(br 106
(k 5 8 0x10324c7321681a1c45d4a1671984aec8b9da0fb173b4a78989aa3f3952c3ea3f036190b46612a3)
(br 85
(k 5 8 0x11af5085c14ed14e829da9aa36267d0e776a1242c73d0c3fcc58625c30d0985db44bcacfaa3)
(br 64
(k 7 11 0x232ed2628f833badda539860cf073ea347594e4c51f61afc3e8fe2863ecd50947e721fa778c67d4c51f0fa4398729a5b9c4697e7589d85f9cf3b51c5d4a2fce784aec2628fca450e1676c1429461d163f1941873414f705b3e8578fa8d1aaf)
(k 6 10 0xc37ba1ea529c970bf48eaea58c387884a1cc3739eea311730e0a7690f14abf234246ed75a5caf1b12e879171bcc35f9da2cd0f26218e3ebf5287b46813d4b171de75bb4c329e0a73))))
(k 6 9 0x43c0fa792361ec32fc1197eb9e1208591a26e77684edceed5f8ab2fd0f21e7314d3b57e3c88ca466bd251b0361a8c2348bbf63227a469fb175f90922e84a8c8c919849198bbf5cebb))))))
(br 132
(br 72
(br 90
(br 129
(br 95
(k 6 10 0x735ea7a1debd44d145297a56a3b1b0ad3d64e0ba5ebd4554d2ad5bca4388a517a409fe4e29469476322ab11778810f552cb652ce72f4744455a695ba744e9272528fadd5ad5)
(br 165
(k 7 11 0x14f250aaa7a993555a1d6627127a4d55a48d175ea3b191da1db3149622ef1ea3b66217a7d1328891f948eb7692b47daaad3c891a52f52527686bca476444ed759aaad43adc2b6528e913889132267314e4bc6ddac5)
(k 7 13 0x13a44c64236710812944d09a35af64e8bbd47d26a5b86b8b816cab93a166b12943add0241c988d72747ddaada0cf40ef4c5033d3b498a3eb7568bd2b47d13aa52ddea3152524e5b98a49cc576cc498a82f591cbd13)))
(br 75
(br 137
(k 6 9 0x5354a5e93f88c2c948bd3990225727085bd57b3f47bcc8c98aeb0a9a1647a257a2ac34862cfe173788bf4157534c5fa0ee7312773aad5a35ca8bae3213d8aed)
(br 95
(k 5 9 0x1cc35a5323232c326e112bd2043991e40a52f59f8b746656f313b3988ec6d26205e6ef)
(br 67
(k 5 8 0x2b63e13e4a7ab9c4a646316564ae3eeb3cc4192640844af4e6ef)
(k 7 11 0x1ce2e28249c6e3aef129498e6eb0bd39c2c9387ac9d1e27bcc0e6ef3ce4a3b4f30e6ef5687324c8ebacf31ae47bb6324f479ca5ea24614a7348e16f5047d4e3223d8aeb0ed2f51e52d5339926ef24e85847af5ea8c83d57a731da5ea3ddef335cbc859253d5ce1da2e9cc8da4dde494f5052cdcbd399aa6b0f59f85ebd495aa71993a3de721))))
(br 147
(br 57
(br 121
(k 6 8 0x14ead06aa4d5a539ac56881539f452dde2228992877a6497a95ea2f4992dca526ea9bb6328f0ad3486b2744996ead4c8a5a7a89cdddac5)
(k 7 11 0x18b0724ae742c888ad85c4c2054e2b55644dce28298931978a7546275328297a629e98a8b83bb42b54d839332225e85e9ae9b137394106b529033d0a8cde231385bd42f4812965e49873cbc44a3a87a9821e965f9ce9d0ad2227695ac34397f372aa3e91d44566ab9d8ab0b38ecf4466ca58d199ecbc9e8ad4665ea59ce8727649afe36ef))
(br 39
(k 7 12 0x474ed15e7526415eed899eb2908329cbd7a8fa4dd3d10739e622be6eed1e689ca55a81126a589e9137ac2c3b507071253d4c5a5a32f357891acc79adcbf16e5f832ab47d498691d5673316e2f4755990721e44dcead22273bd52623a935fd8cfe1237e9db070bf7ab9c73a6ea5bbc0d2ef598fa62bcd169d1da3f4ed448fd2522ce229d7a8889daef56aac89913768fa1f64a44c83cc494a0e92bcd5ad5)
(k 7 13 0x936a8f52b5563bc59cf449966738b377d2cbf0e776c4e366718a2f5ea3cc25b0c8324c4798d3a17e931317698c17e93238d624d5339e62811e698b555a44d5613b111d47aaf5667f0ab2050620463176264a4ed21681354d62cca9966205eb0b3cd0eaf0274d591bf448c938c98aed8384ebd5ce3f49bc74ed08ea22c35fa75de1026a9ac4eacc4eb15e68b)))
(br 57
(br 165
(k 7 11 0x23efd0c576844a94ed355fb073cc528c376bbc5b8a089319ea7078c98a15a8e8b799ddb0724ae77e86295b1109da1d6655bb455b9ddf1b2221ae739e4bf44dfa24afd464b714e5bb15e70f23262835e527796ef51ae47c662e45c4f3bc7e98a9330e3e0a72fd3a8ec64c52de1e4c4d71dafd1db1931626eb)
(k 7 12 0xf5858fd12f8cbb60e3d473c9445c65e621c8ba16739db212fddf3320e738e70a9d067b07768166ad85cdc232eda0a17211531419b9a5db3d39cbf77c6c8c9191ea9ba333d8b834c648ca6f3d4bc8c9debf8d81da87989c4fd3149a92f76c6626eb2265f879c65139d8f317e7b1d659de74130d0b9b9132ce62bcca694a4c4b75e8bd88bd65f0f))
(k 7 12 0xf518a26a76a74d57e96f0725e7aa3283bcc3b5114ebbc528b75ea222dc8e93ac51024ec65e6252811ae9491935ede5fa269d3547a88156aadfb0f18a16e62bb60e2dc62cbc6ac1de6af0ed2658a14eed9b85ebd47d27a464fd76ab5021da5bab5aaeb)))))
(br 98
(k 7 10 0x2065b93a24ef340c4d66eeb56a640e7277989d28e06bd26e24e75cdde6ed099359461665b8b32dce64e9174a53556a6424d3a16e9916e51bf4ad39af4f30f22247475a06ad4c8265d71976854ddaeb42d030eb2dd1d1d6ad4c8a35ec3ce62dc2071951af51e97)
(br 86
(br 140
(br 118
(k 7 10 0x12722ea306b2ce6e49caf102a3a9c1c9395ef30c39bbac898939986722697a4e360ca4093c4ee364bd3b157595346c8dc5546e71323cc8baa6eb3994104539d4ce725e73a6636970f6618a37786b44ca38393324e99c4dceab)
(k 7 12 0x30ce7296b7a7479cf44197e42d3a35ceb262f39e9cc4c67a5fc0c35aa204f73a1c794e90321e81bce7a8a8f340c2ccd73991381a75159aa6410e5193dce56451881c7d594197f5124e506073d4088f9379ed052f106c3186a9ab2f31594188da3f415652f0b39873c5459a2a42e7b4110b779675955a947390f46c51a1f4b0bfa88f39ec9c30d7f0340903103419034bc2c98bcce6bd))
(br 60
(br 135
(k 6 10 0x252f327a94bf459a5e558eb4d96e29481252697ed2c6a95633881354fe204619a44453af527af327c9c8591f6190b5297a44498ca4d24bd0b7a8b775885a5ea72dde6730bd2253d4a4e6559aa97)
(k 7 11 0xb78fb547e8939174bbd6161db1b16f152226a9db278384ee4e7f2dc9722a76d05de41c9896e262b7a5a7b4181aac1cc8fc0d6e3cc9eaf51120677ca4d23d89b93baabbd8649c1ce3eb73cdaabf0ef8d9357593126a77c6c4d56777a8c4c66aeb8a877a26989fe4e226ab3552ee7))
(br 50
(k 7 10 0x47d132164c9ab250973489b3f50241d133ad323cdab0f051c1dda41d138185d2aa6ba8ddeab1d68392746dde23e77a5c8fbae9613575c943e92eef9787ebb4455db07042a97297ec9452e52889daef5189726aeb11f4d9352a327aabb626e71ce525557796747c4ea5355348aaa0f03094966aaef4082a3073fc0daabf)
(br 160
(k 7 10 0xb347c6a9ac7ea16378d2a327a798a51a5462071f6aa5c3f92e1fceb25d0e3b5151da9d10a47d31a5a04d551b9c3b5de3bc839df551fa77b5d46ab1fa1fe4693923758bd0fe817991749d29818d51fc79adc5ebf46a8d53f9553556f03838409aa13a30b552939ade3e17a528bd94903671293490340d55debf)
(k 6 12 0x204d51560de3d9264b9562acc63fcd417d564bc9dcf1312e1dafd3bc8b92f0b55876aacd510a1bc67a5a05cea3)))))
(br 94
(br 140
(k 7 11 0xa340c9714a51cc4d70e73ce626b966731662cdce1ae994197e9d12344dce3cd0b26651a26e72fe2a26a99c4cf342ce642cf344d2e48d1744c8bafe068f0ef5f89f2cc2cdce4197e9d278bf818791174745fb9dfaa53992e89)
(k 7 12 0x16e98879cf61e28e82971462cc8393641ddea398b9c4f8ef2de82bf1de598ef4f96e7912e495ce09f9b93aef5f8ef3f53d3ca24a0a1642d1e28c28e6e7316651a7428e82144e697051cdce62cd3a798788f2742068f4f9e428ca514640e524e9647db38528fa732766247d057e1672f1672112e4be2aa3146bf07f49c974788f2cd3a5110249ca325d1e25eef117a29aefd399e5cef5))
(k 4 5 0xbf16e3cd7e7d0e72ac3eafd3b25)))))
(br 90
(br 56
(br 134
(k 7 13 0x3ad2313db0aa31705d8a38dbbdce48495a436b25627642b748de6758ef16f2f07577a8e2f4114a31551918a38b9d71d123738c52dde6819d72904fe1e972eea2d505dc1cf345c838738ba8c4a54d3d9cf13a892f25e51a26e7b0810f375d891cfd2ef325eef0ef4b97693b9e42ed)
(br 122
(k 7 9 0x2172922e24ef342ce794cf44451223c939273596e47d067a6d1aea691162873103a5a263b12e5bc5e52ad1ce7998a2dd236b8f25189094649e5e89df49385d4798b3d94945035b2b1448cf39092742e2651d56229d)
(br 98
(k 7 10 0x3cd291464b91e8b91f4aca5d85d71d0fe8192e2dc48513aac4489cd4e675ab49a91388a46799350c3a5947117788ea6b2f28d1375a7446e0e4ddde22c9728dae47d137591341c4bdde83a2675cdce6ed)
(br 86
(k 7 13 0x27b0329a2ce7aef0e6599136bbb43586b3b626778ed0735d95f071213990eef26a949da35c4eaa0f61cd2943cd4ed599292229abbc77a0e25e26ed6bdbc5d9134b86b57c5c6ba3e0e6d747e5e15e4bd4626eb15e43951be9452a2949514a64289d56d6485139191941d139a843b5c8f9ae972cddad5)
(k 7 11 0x89cd5031ce8ba3a9abbc939de21ca59ce4796673b0bb44852f44daa4bd134866a11e59bcd171038b84edbde7419e92f28d0309d6b848ea32f47bac97b563a5947b48c6bd4c89897bcd1e20e7317687599af6f1462ecb7933b095523ea6ef3988b2c289aeca36bc5c4bd7649c43aec97798b32ee26d508f97946b0a6aaabaddb19)))))
(br 144
(br 119
(k 7 11 0x274ed13a0739db9dda23a9d23273bb4b30d1174453af506bd067a2367325cbb42c3fb0d3a21a7376ab446e6a45d3b4bdda4f50b0732ed3b3316655cec35e7b1b73861c5e6e534a6a6a88a74ad27a28cb39789d9cdceeda5a248da1a23a97a661e676730e6c39b8c344497bb696c5)
(k 7 12 0xd548cfe5bab51931486b9c4e9359e9da12e5dc64b78681fd1e59c4c9a97b2517a76c651225c3b6323b5299391c3993a949514a5aa25cbb869fc2169d4a6aa3b61ab756bcc4dde62f4505113fa740e73cd1e7f4ed953d089165ce79ca64e27a94bcd6e41d8af5))
(br 136
(k 7 9 0x42c4e97aef112216895e85ba164bdde8f2cd3af524e176f58592746dde2dc8f966efa58f54d52597839ea23b5ae7f1eb0b89ab444ce62e935554ca1dc4394b45d468934877d2c77a072f0e63f92f135693752c8191b4ddde3cd0392cfc778ef43a3e3a1de838e74b1de89d24349133dd55dac5)
(br 64
(br 86
(k 6 9 0x3cc7995eed0e65d90357c2c13da09cd0eef2262ed03358f33bc464d73d1cea8c4eaa1ac35cbd130ed8c8e7b0a1e1a40c89abc54626bb6b9fca59412330b9e90d42d1f4f5514a65eb7)
(k 7 10 0x77d4423e439aebda0cf4aa92f9ebb43b632779414a4ed44ca32cc3442c2c9dd3a099c5dde10717939172832732d867a2f48596e5994bd47790b3bd1f4e9135e89d216bd7a91f35c0e65d9ae5e89af4aabb63211e8f9176bbbc3f94b39c8f0e776c7c28e2ed777d867a89))
(k 5 8 0x1944e82f5de659ebd4398f21de839ccca23c7a4e875a5e1ac5)))))
(br 115
(k 7 12 0x1db211c51651c6449c51a6e1a25e2472175c3438a74484e22772132bb632bb0ef289211de511de659292120490bb489a7a90a26321bc85a3323233211164b946817aaf427e4e7588715713222793f877cbc758ff131de43486bbc529aa76c665e252f33b67a1d6ed899c492a3e46dde42d2789c452e1063ad2e3fcbc8887f40966872525984f2ce828884f5df6127b19409e576ad)
(br 85
(k 7 10 0x46486a33031139390b879da1fc46ce721778778fe1f56e7944e06227033bcd72266bc4428293778ef6bc852ead0fe4bd134851187846ce72177a0644c77d0440cfe87a2711123879da2c67377c852e2747d22e475175054b778d776c841af3f8e91741d3a76c4546c5)
(br 135
(br 117
(k 6 9 0x10d4b95f1916e7aaf43c9214451f09d3550d908554e33589d452ead14617b2121a2dd3a5e95b413c889a5f51039af65e61a3b2125e2dcad908bd51d052ec5)
(k 7 9 0x4ea1b230f3110f251c2c35d2e1f43cb5e6e0f2b3097908f2d74eaf49089728c732470d1462cc93167233ca768228c25f0b39a5c9d88b140e6ad9088c8a586b55162267d23259d263e82de434186ab4052cee431986b552e4347a8fabd0fe5b8732267d3550d4bab41869da0b14f2f3))
(br 140
(br 75
(k 7 11 0x20452c95aa72779c8477a071f10290b5c759461d6bb2be1a5e8af768bd4484344fbb49d75aec978f390abce2d5079d5ceb97a2622f410feed1134bddaeb1d63ae5ed53890b3bc919daeb1234be1af390ab485a062dc56d0429cb776c85d6c5)
(k 7 10 0xef0b6f30ad79c84569fc2b4b32de965067b0308745d5aeb2061e5aa5b94a047c864ef340d7a8b1029083cbbd032b30b2c290c5c8bbad5a08799a430740c13e2e6bbadaabb1da3b57640d8a22e653157aa3))
(k 6 10 0x10d2165b91223cd749cb716788a830b7aaf43896e21b2f3f8d5435e63d6161c50b1fe262263fd44b7758eb217133d42dde675c3642ad1462dca385a0625e90879a0ab497a8290addd6c5)))))))
(br 90
(br 122
(br 98
(k 7 12 0x13f4cc7bc3c7bc9c39cc32795b2ae574b0a324ef7b2839d2c93a1c9392f1328ca4a6604fa4cbe965264ef7bea7473a263bce744cf30f644de673938909ce1e1cf4b43d134b9495345993327d15eead1274cdce49d33478771ce8993d5625c8991351d0c7ba663dcee3dd17599bc7485a4242cf343a2642d175188744ca399890a5dee28aa4bdc73d864f0d)
(br 78
(k 7 11 0x8f226a19dc652b43ce4e2b4890774b89ef711289bce867f0b33b91e15e51ccc7392f3f1670f219e70b10e3b8f747adc20e4e9c93b4fca1c9ec2485e60ee2cb2f41d0c30e323de5e8f24e7bace96ef1138c91328e16176e71d72f28c73c4e8628c30dde2ddd67ba3c4b96e3b9de28dce7bd0e9615551687210fe4784f4bc4de671)
(br 148
(k 7 10 0x3acf70a5c8ce2e749c92c2c39cf7388f78c92f5b8a4ab2a6cfca6cce161cf615342cc95169ee4f0d097464b70f727798972ec3fc9dce0fe572dd191194dcf7270af2dc57a19674b7b8bb1773316e97acf3f49c3b966f785ab449cb77582ce972f232c37b899a7e7b90e16bd)
(k 7 13 0x1ee6bc643896e93a1644e32735697a0eb3ce4e466671d47852ce26d1aea194b4fd274ccf747c744392735af4579411ece6ad9b895a173f4cd27216466661664cc9f4993cbc4cc89ace7bcfe1648dde44d6193de61a6110ba286f9b82544fa1bce3a1fc734dc3be96ab5687f2267bc650b29630d1379cdd7a89))))
(br 98
(br 107
(k 6 8 0x8e95a4b839c6d2728e1aef09e22e4e42d1b50c4dc9f134bbdc8ea1a11f2d7b896a5e264349fc754703)
(br 97
(k 7 11 0x4588c9cc13d3a09e7356d641ce3a9544e4e87bcc92a1a4b447c750d4a8975191725e27030691dd5609e459a53a4b455d2c50e4ea5cddde2b21dc9f93e8aad4b49fc763249c438ee4bcfc50e4ee78687b25c7f16627a1e26f7)
(k 7 10 0x59bdc9392e8da16435272171b77859d6449eb27f1ce8b7993f44ce723c970f38ca0e13e274b232899138d91f2d7bc7441d197b8a5bcc59bdd5a5e4799ef19768ef06593a96f324a83c0c4ba365653a1e659a071947bde3a09ef323c971ee81ace2691)))
(br 134
(br 56
(k 6 10 0x1e67bb0c779eed72871349c899ee93a72eb1133a9177b8c3799da3ddd7450f73b93b49e0e3de323acf7a0890ced2744e56a513f49cf7a888cc0c89bce8628d1326693bddd71d)
(br 86
(k 6 9 0x3dd130f73ad3a24ee776d1440a2e3b927599132dd190e716c9c9e2cc7330ceb7790b30c2de7eaf16eeb7992b49c1cddf2f39ddb59)
(k 7 11 0x89961acc0c39ec2f73cc79a062b2d73acc32669fc75ef1904f2cc379ddee2bc3bb0cd781c2c8195e6b8f775adc25e753b48da0640cde4bce7b0b5cc3ac8939414ddee8f2d21eeac986333f8ebbc1de931deeb8e83ad3f49e3aef0bb233278ebdea22168c9e7599483ae3269232accbce72b23be4625727738871eeeb8cc75da95)))
(br 86
(br 107
(k 5 7 0x2ed070e69488cd94c389c0c619660f6af0f697328af2ed022324f25d56f7)
(br 117
(k 4 6 0xef22640cf746e326b2271f)
(k 7 12 0xb7046506f73ce8640cf346507358938f93c3984653a5593deeb3206799ce85a3e1cd663cc798ab7ba06859ad1f216b348c4c8ca4e10b92a3345127464f713819215642ce0e8fd148ca56599218fca44ea17137988cd0c85c4c4a50e28a713dacdeeaf08ca3e779cc7f11393abde622f193bc55967138192750cb307132957493bc279032524f35967252061dc9493a4fa18499a49159c65eec3)))
(br 140
(br 74
(k 5 8 0x15e75895985872d23e79a0e5851e558f33de6f1d1ee1ee5dcde3a579272dc1ee8647bddd6ed)
(br 50
(k 7 12 0x35cef3ae5e2bc515437bb5e166190b3bd232d0b334861d2c939d72f44c81a4ef748a743ccacc0c59bdd8640c459514bbddaebd12d7b95d3482cdae236d7aebde5eed2064ddee3dd379f8b31ae3dd67452ac7bcde263ac89c0c79a0625d034891340dae2976175bdd1f1d)
(k 6 10 0xf794af42a32f48bb444d291ee89c6eba2267ba768a5163a35075cbca31e7134e8c34bc79c4d7a3cddb5525a2953a21cf71663cd033acf747c963a226f30f68ebddda4bc79c4c529866bbdd7a89)))
(k 7 9 0x14d1ce2dcd2ed05b88f93bce3e1fc9b9ef0b89a0f1d0939de516165d968af3ac515ef514a69a1ee79c9d0b27eef075bdd1e3bd57518e8959b51d28650d35818bd11f1d799fc6189bc755f0b10313a5ed2d8675bbd1325))))))
(br 98
(br 75
(k 7 12 0x4351b90adcab28e3a0e6ab28daeef086b0cd751848a9c61aac44a8c3ea8a48ab461835af4ad4893b1989c0c8c95a28e3a206ad2adae0fa4ed25464eeab618164faab0fe4383fcb4fa48ab626f7044e334524491a272717a86a8e164854b27e27ead90a9723156a37790b44c48513a5aacad738e70b728e861d627197b8559ac399871917a4ec84f71565ea8e1ef5)
(br 85
(k 6 8 0x40c4864e4861ef509e3f87f81c4c3f88993c7f1337384f899cdea09e7b0fa7f61bdc7b8ef1193fbdd863bd1741cf77a8279cdaea3)
(k 7 12 0x1030b310230ce6ad27522518b347bdc6b9e62b49d465ee48456bdc8b0e6a31ee9d7ac3c3f8817b8c344cf74e839a754e0909cdeb0f0288d27b1f4737a87aa324f2868361bdc7aa1e3d493c64496964664f4515a2b6268ccddee9121e7b8ef0ca4793a91938f323286bdd861750d1ee9d7aa2d66e7)))
(br 86
(br 75
(br 137
(k 6 10 0x81d44ed225292064a5ea40ceb25244bd6866bc6427de6545ce40ca8bac1ce8a489d743206d78c9c49fa063ccf79d8e70aba8cb519929fc4667e939274fde6232969ddef0b)
(br 123
(k 6 8 0x3acd75253710b579d66bc941e50b879ce13ae7a1bd477a1635c3dbae5a24eeb73c34819ea758f53ae1a2bc4e9171dce6f53ae86097cfce74340daf19)
(k 7 12 0x93a3691bbc35d1b77c2c3be7e7591993bcc758af14592a33273ade63cc4ec8c48d1949de6779d648e1e797ad2c35ceb7791948cef39ceb23291c3dea16e93c36072f10d1af0f7a8f535d2d0ab7aa1b23778af25277a4b273ac50545398594ebd4579ea48d1f75c35e721)))
(br 115
(k 7 12 0x22a9389e49d66f70fe1fcef2789326c7f93a043f8f544deeab0f51e6c30f28d87993c4cfe44cf524d0b02fa26a1bd4a1b0c9f19126619fdee127133dc7f75a74799ee4bdae1fc79434216f72f90e9d7a89d24e7bc35d6bb)
(k 7 12 0x79c9d033ac618eb26cb730e86868619cd66f71867a886a1dd63d4eb30c7a8c349d22b37ba74819ee52843c2cf77a9173ddd6bb1ea759ee3d4f7398730e6f53de6e3de521eb213dd3a119798d77bca43dd8647dd62cdea9d3cc3c819ee1de44cff2743c3c8599ce32f77a83fa27033bc8c8fef761844d0b939214be1ef50909fe4eef24e20e7f89c0c83a4a1fe6e0ff130fe85c965a35cb38cbdd22ab)))
(k 7 11 0x2c3033cc5b936f71c477a167ba244bd1d30e0679a17230a381879799ef0f24e5b875a7529779252de162243dd2e454f251cdc30e425187f2dd2e0e3432ccf29d87bd44e840d86a3329122ccd77a84ec0c85aec839e6818f587d2c43deb2f23a45deaa341811ec3a5a27033ccf71866ba2497a9689a1e7b87f4482de86f794bd52f19))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [103, 101] [] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
