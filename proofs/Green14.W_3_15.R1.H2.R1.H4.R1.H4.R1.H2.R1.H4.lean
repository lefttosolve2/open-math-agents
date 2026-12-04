import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H2.R1.H4`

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

def rootR121 : Nat := 0x2000000000000000000000000000000
def rootB121 : Nat := 0x2000000000000000000000001fff440000000000000000000000000

lemma r_bits121 : ∀ x : Fin 218, Bit rootR121 x.val → x.val = 121 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits121 : ∀ x : Fin 218, Bit rootB121 x.val → (108 ≤ x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val ∈ ([106, 102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed121 : ClosedState 218 (rootR121, rootB121) :=
(br 104
(br 126
(br 103
(br 90
(br 81
(k 8 13 0x314ba6546c1acca8dadc2767b9b909474548f69f8d896cec9fa5b1347d331279d92745cdc18a9ea7e764dd164749ed0445cdd6f1b34c440f72d1a6964789f23e42a06889ec214f65d2b2a3a22698dc148191f40e0a44d0947e6a1ec818b69da3c9d2131b2e90d14e25aa49a503a0c6d6e8d08c9a676466067a90947e6a21234c6c49e331f0ac9a64a2373d8cc0e0a2330d27649d173709bcf4d284c6e228107ac365e8f82d8d32d3d503a58388ca16e5e870d6435ea8d1412d9ea811194088cd348d27b41869a676137328e28725e8110386a340ec839b903869a5162049d0d29d9eb0d08725e7e4b696102699dc4c4bc7c4349d9d89d8fc0cf612da6a229da9c4b6269bd0415d023d88b25c9ea24d35942636c9)
(br 69
(k 9 14 0x7aa0648493bdd7a9d11b4dc7fc74ea29292a6e75405924688f22434a556ea924e21b2f20b03105b0c9d060694764f613fd1ba584093c46a3a4761757296429531b03cc151d2e85d5e92110b053a8214f30b408a0cf49517305468954148cd743267a4ad24b2c84d3279ba9c23669ac82bb378c93340637595e8939ee2151f3726e62a7b1b8285b10584a1484af66a414829a4f52929c8c5aca0284a150215f20cfb99c344cd2734ae427a8199a4e828a917b277bcdc54972172f79b93d7dc6e229f08d9ac833a8f723f0540886a372f1ed92135324d6b9468b909f1ee22752125c9fe8d2688921275172811728d2367f87b5cb250a144810751be3a895e8b93fd1b1195ca1a7f835b244ad0505476379710d46e8e565024351b242b964cbc20a819b905475115c8468a72260a5328e889926b8dd2482905a39022e51b087256673788becd297)
(k 9 14 0x11f13da4a160a1fd7a085a4c14bd9a90215753d7eaf862a7a4917c759b9ce229f1352049da3646c84a166f114fbdc4951da58b70322697a3e44d3b7ba7e2f51127e368193b27689cfc8090992a32324bd4b6274b0d64ac0ebe26b4b2068f12547d2a812228f889b25119fa06b9172408aca22694a89dc44814f9095b43ad64c71ba485e8d23ad643a97b352371127e47e06ff8ea5c4752146606080a5b0b27c0d4e17486c448893a20b59173352044b4bd9a9024de230b39c9c9a9024dd3349c4b50d349733b88bdd3e1a49b9fe752049f0873a88ca1b2f4090334880a053e23a751a4973b2223a88f5e92f649ac25a64c4e764b51112d64cedee475193fc9697b13a58ff1018ecfe067b20a26b09464390f63ad64695e85ec65024b48e9594fcce22fb4ba0c4090b4e8409520ca5d205114f93a7f8d88110ea9172a705d41817e3a7913cf64847f903193fa7606324548814fa148497311085236914faf5eeb3)))
(br 81
(k 9 14 0xca993e47a92a265113e4cac1040983034e82ce4a5d0b33060640c81b05f28124c40c81cec9bd2d1b32add1a22281a658b190f2449f22051b5b88d23e42a06a8a044786923636c35690347c8923ef91028fa22818f91952ead11346e5a464475279bbe51b8f91b81a358240c0e6933c94b32cdc3496f1b62c1497a3e4dcf64444365a4d5eb2f05d2de7e1ed014961a4ec7d3623c9d40c9689fbe4e64ec4e962dc1475664a694a90b0520a2e91f9a882c7d035ba342de3a8f94911f35cd50a53d4181a6427d124c82fa650a1ec9926e5f14f8e8d2b74ac4636bf11347d665f91e2031149439c4d1fa289b2fc3d902b39b8a9901a0adc348574c9253dafe36296f50b37ac9c40c7c818ca24d1f0cb03a2c642166e4b48127665a2c4c0f71396a768f88fd153b818bf7ac3428325969270b6b32a4bf8f88ca1a80d1429ebfa0c96060bf26a4a9124a2fe7b4142484909a6945a0c050b1b4691f40d3a47d132070d0699bc6c0f71b898658fafc232659b91e282691ee369126e47c731ea2ace50386903216369920624d7e9d032a2e6e4bc5067669868858daa58a44d2f47c4fc97898978f91f819ec9389d8fa6c84a0640e321cc3993b6505f3d869234e72d89d2c7b91e408f7465034e8469024396c4fd8a692430386cec34903a0834cdc9d05f89a6e92a14973d9514944b6a32f4ed350a99d86996a074146c6d5ac9)
(br 84
(k 8 12 0x3fe961ff4b45c7446d86599033ddfe5b9133dd274108b468950438d6933ac65822347f9d43293a4acb5869708586a32898c331442ade3644d1b469130991d5871b9a8c30655ca4c2556e314952e5273304ab0cb73165b1b8e9134842b4b990873194b94accc62895458c561c6e22fb2268f83ad243face361ef0b40c1fd671ba084b3fc8f8758dcd4818754d636b30857ba6d32065254c52de5b1b1fe59c0e3a2164dbdc0e69b3ac6c1cd36952364384cc739bbdc4c8429cd3e3ac6d36c588afc3e93a0bf80a349d9287ba348b13a3dd1a93329132fc45a067b8918dacc9d10e23e7921d364349d424f749ab4ea3fd1b24a495fe17e9b8d9d422e6e2fe4a89a74a288b9b89b8dc050a4bd270755fc6c89a5e81a4c4dd0d46e5e7ba2d8ac9)
(k 9 15 0xf908b7cae5271925a49859a168524d327cafc0ef134b90645913498935cb2489830e172524a85c4c4953790c6d7e6484dd253167293a2c9ba6d1b1674b3248dafc05332a2d72978caf4328ea0ca3a8596428b4ec9c5393b035e90324e81add8a2e44f93649ab445936b74681ce6f1b04684d2257b3739c9c3991624d1a2268f87ca566e731131b5ea7c1e4f94a8812257a2f4832e424cb2af4f3374583497a8b8d87b52c6f20e06a713e24e4e26c937b893a9c9f037ace7cc9e6e9b24e93398a71729381ab60a2dc9f9725ba2c20a4a9cd3620abd03ca54e7114f91d2f44aa6d6f1b7d8f740c81a549d08d4dadd7e24c9d2244ea0c88a54445033a9023d5034e8418d63d91665073318f695099204ca3ac641ece67c90222d13055ea9c9aa0a26a8d3e53a4152ab913b3e4ca3e52a2f4650728891d7f86b499d63226e8992abd1271d0eb117d94b46c7baca40c933abfc24c9a47cea4c41d4d359424f92081ad26758e9cc818a5be526b982ab52ec1))))
(br 123
(br 100
(k 9 14 0x1264792b63ab45697e47d869d12b1ad2661aa488a1a89a3e1728545869c7d139d884a14c515b0595a8c31d5a5a9131a71f4ac42ad44ad1a42afd4611a1a4914296aa313a5aa9e9a7b0854e96a5f89d2f441869458f6b55384450542ae426a5512745468328e67b6292b46c8d9ed0abf0b634a7e9390ab551a2448a12539524e88fb4c4e9ec3dcfd5a2f46989f9ce6aad17a1693daf4ad9aa74aa2f45ea9c61aa44444de4288c351969ab4ea0479b65608b5cc7c264931a5732b69ab60a11969ab42033b46c4851934a5f2b5192f234c34eae50a0d28b0812a881349ec5c889a1a80ced1f40a8d6a97095b14c75391956853c3430e7e5fc4c2fe6a62c7c29d222e50a4cd2b29e8a29d8b194e889cd449a234521a89a3244d1f9aa749a91f82ab44dd3a1231f21223f518ccad728511e4e90d12b4292b214f7375692b5fb1546f90c247e1a1231f4097223647e1b352a81868b1f32a0a05ba28ca8d2055a1ec1fcf71b1018f9013fa04979f2b942832ce44c93c499841fe9611aa130ab42663616530cbc30c6e32126bf3fe2617e50927490f6439269995a158e12624509469944bd2b143373e90911b509f6aa2228fc34c746e6a750ffb2a023fcea8554888884a357aa71222151a22d0ea92222e63e2e50aa311f3a9112f5fe10a8d5c91f25ebd40a5d6ab3)
(br 94
(k 9 16 0x7b2241ad265393661be422e6e4e527214b617c7f27e96b304d92739187250c392cb4a0c65f25547fa13252133559a848da1a9085a66ab2ab32584889a4280a64a094186a03694e42abe41061a264c31ec9f89d6457cde498f64fc265a4bcac889d16a6ff28a1725128a99b28812644c93e3d9941ec8275acda429d138483d9b4539068a22c855cd34ac859126491e68af98ca5c42d2b2328fa6c8fa321ad4792a4df2236ff12c9b256934b94b4e48525c26e3e8dd644292b4ba4c95a6e4ae72ff2364484f25c854c88584cd566bf15588869245099a84f14e730a74e92b7fa5c25cab5509b24d3e49d662cc6b2823d902a727459881538b31ed3a6515a4ad37599334ad4e754bd16322374112e399132112709b9b9ce42a2826489acc852f1f09f3884bacc9b13695a4e6e0c63d8e6992054f1982b049390a9f93e2244fc24694b9591851114d84ab2428afa969bd64c2a70889d4614fafc8c88f2069206527481a5c4ca4cae12973d9492929f88492d113fd0a4de4e891493091b4de4ec112f37909869012127520289479094e89bc25197fa5d360813fe32550813fe324d481a4a444351b27481a08632065e1129b2b89d244f61e47fa36914fd644bc9f4ba1a12f354e87f25c4bcbd02215ff0959ad43055a3fd421f29d1091097ca4e5609ba4e4af9858f6a15f82ee564af1f9f9ec8fa1a89232808acc7cc247d2b39b048ca22f94d91f4441e469aed347fa2282a240c239a6e3e26e32292849ce56c109385855187258684ecbc49cde3210b194de22f94f90d3fc7b1fe1259ac25119ba8484a3243519bc8ada3e8cbfc92c36421261d6b3090ac9d6d319135514eb119bab48ca74359260df0d133194eae52ed3)
(br 76
(k 9 13 0xa79aa74444932568586a3610a3b92b2571f25cd4934eacc5998a16713085989671b13598913495f259c2d8e4d451a5449e22c560a846289793e7fa156624c62a858225c1de02c10b3609d425d011d5668509f28582c5888c12b452c973b9269d1d428a9d5989d5ca1431d42c57cc6454854c2c495531b3b897508974988d92b49a8c4991b7facd0a12ea31268f942c111f3aaa42630d46d462cc8d9ed8e8523617e5a8f9269d9a89d1270d13a3dc4c9ac7c498c750849a765b0b7c83289b4a98aa30f68da5c2ccea1064dcdd3162aa48d87b46d460f659c6d8e8588afc5f9825c862b044ac97ae50af98c82fc42926b97cc96161825cc7c3a8da3992ead13742d7e465728514e29ce64dd0b29d0a60b1622d30736286520440a156646d7e04997d2e4ad7e855c87fb14bf12b256458a2a7f5b35c7d2e4851f44ae5a61dc932e4a72cc5993c14249cc616959cc0da858f6a7989197c87f9ec932627559a158e46c26c7c83088acc9a1cd43371119ea62b91279885ccf5454c63e950a10e71f24f1153888a3e7351b158305)
(br 97
(k 8 13 0x4ec24a94b8494a184a748d91b59aa57e4251f6990d2931b17f13096a764ea5cb38daa42cd0a0a97faccc150c66828d04aaa52e182548c226693b068a8d1664ba14c58c81a6365ca548da342cd1a62aa57e1731f0e64d4c2ad11f0be2694f31568a75ca144291640942c569c444e8c75094b4944fccc2853b2712f1f8c89689b8fa757e13b0d4451909d2e64b0b69be42b63e25c8cb06362322563ec17f84c54e95119308f942a842b27ca164a8cab58e2b48893d60a7c4a90aa30974694b25cb33e50aa709521662304978f9857305)
(k 9 18 0x2a51224d2ebf2d4127194e96ab323689a1a07395a4e32c11a611b4b96644d83490b342c256a0a94492ebf212b52268d8bf449315489328612c125aa48c1448429433716b4b4b612b346cd43142b4a998b1c1ecea4692a0d2732a58ac1508b9172b303ad149b46b0460b163209508544b1636a3136a9069548a94492a0891d662a2c6d1ac15f898a149892ead15a0d2859888544b144d4755687362b05a614912d4de371942952939a5092e44dd0d34a125ccfc49cf284972b323e9d89b9a4c246cb993b04458f67f8419fe3d9a6365650932899c650940972975ac448c88552e6234c698a334e62ad628a325d7e22246a24889114a91a975c9592b240a2234d250903abfc8142c64b92562e63f3f0de888184f645d2483408837f972975a83cab4b92b28885f28446e931f4450225c857f9115cad56649d111424998b2b1417f92b4989bc6e2319057254c5448971e434ad440a6244b16b22568da9c53637378c82628d49ced731f60c148c94b4660a2845091942a22d362889a1615941d2e329d59893c445692b35256d3046cd63f050aa12688d151a4e8a162c658227432a4a8d2549da3e2548d49c15724947b25aa5892a449d9bc2c4e8c1508c1146952caaba75272b0c5869724ec7d7ef9)))))
(br 98
(br 96
(k 9 15 0x126c706f508bf499cc255a6ff2b2285598d850974935658e2d4bf142d37f9a46988fa4f495a91f8ca045092a44841916b534d0234cbf10e5fa845a9423aa544f5335aa04e6226a112a40ad64e23663a6651bec22cbaa107541afd531123693885c9e6223e8188819622a34492d4c431d260b79d58f2b07539aa71b88cf61247c9328491222498d38fa06330520a23e955f9a622c1a526889ccc750be417e7350839afc4d91b51ad428e3684a84d213eb540851bec1cc655192abf0398ca3ea8cd227c9540ad428cbf1d4e640dfe0fea38da862227ea31164ac50c2ce7272168cc0c8e936ff050cad3fa0848c65094fc6e0a40cbf10b06949cac9b39a85f2b71035383f93f271cd035b89f1dd03518a34e90e126733fc41c6c418938e66f49b1c23288cdcde7fc0c2166f819fe1dc88a06838dadc4450332903222838d84466e8363a8e0a1ccc707335a7c4dc20cff1b93adc5b886ced493b886d05ea4985499622a37d898a8c466824648fa17318281fd4655127a0c1531889270a0c164eb70553fa3ea38e9cc5051d5187f20a4b682735b87f1cc8191f1fce6a388c6c4160639bfc3991d3c8fe41946c75088f9cd030fe47ce64b23e8dcf447ce7110f50cb1f4449ea36988fa8c6990d1431b3e51d51d2c0574dc6cfe6387707788d9d46a90c72449d4990d2a64ce3aff4d89bc44f913b1d51c0d7e99)
(br 124
(k 9 13 0xb70993291f0518647c655ba8421b3f47d6e212652128f5088ca274b2ca479091273f39cdca5c355a47c7b24d3ac913644eb61ee3e284888991ed4249ce4888c95089d499ce561325b8f6a121a3993a93a593f47c9587949933371269d81afc5b9925bd5b4ccb7ab642666c95091702f8cf49a5cbc45d139c91339cfc4fcbe5951f274984765630a733f13f27888326726722e9593f6f095226226493c88832adc30a73119b9921271d5760b3f0c9464a24fc9e3eab0931164fab60a4dc43a7c22d3ea75089f5f90b24e24f0b40a8421a4de72449e46d2729d978794e4735fa4c9ba4f1155b1c2662252d2f2732b4992f45c3f8e651d114793b2b13a63c2d422552f11e4eafc8289599893446169f5e93718e4349da78939bc2cb3884dbe7a82cac42a068582867b392165717079498c94e54221a1a6328b26c63c2c8ca169942cbd4e2df2b2229f2233f12a9f93f17112869174767220484b25422744ed6c9313ac95ecbd56d3)
(br 68
(k 9 14 0xba8b88aac93ab61ec879fa06207050bf34881afc95888836490382a6d6e23f2720a2063a888d33f11f4fcb634a2d56b50731027f9268993185854a725d266b71d11627cff2fe620bb3912a8997f479fc4556c7098a7e2221d055a898a222fafc8f9118d823685a0c5f42afc9598a0a9f5e9054444163e730a13d4bd1de364fe2f4b13f8b8acaf4c98f93d88ce556d30a5a7f5b4cd1f0c284974935585a9f64dd7f1b1139fa3eab5b89992b3ee7e1951f0b659cd36f8dafc46c46ce632cdd6a2df1b7d84cd3f4dcdc9ba9b1b5fadc8fa7e4dd2d4cc89a3b3fb789f4fc4fc7e4e236a9212459a73949c939414767254cfcbaab8891127e8185d27e36b726e979139f9134751147ede17c8fa234d93aae0a3ec3291d8da84889ea5093aab0638af114760607b46e6f11429034eafd322273921a89d04898571ee8a2ddeb111561c4fb9c81b4d27ad26361819b9a4f58891125f3940e1a2931b1399b9949d09e93aae3e1ec6916f3493c55cbc55c7c558f634a961ec698dafe274d23e27eab898a6a0b534be3627f130f5a5c368225f1f44e7227e8da5a15669d4cc36f11e559a61ccab2de37810bf95c0c4fcd395a3f3988d6d92a3)
(br 61
(k 9 15 0x4b51f39c1442c45031021478dd247fc260a2de819a48dc26233f2221a48fc144ac4636ab14e4d87f42a0611133984851cc8b40cab9fb245589323e1a4a1a3aae0a2fc0651ccd33f5aa7c284699faae2241488aac8ea36bf2725f90d49855ce6233f4c91944d2f23f0313a488bf42c6c24cbfa084266f2b88850afc2867242cbc29a5f4e95639cb62640c5f8a155c4c4bd0596c264a0d640c852b97c569fc42542bf8d9370ae32afcaea72ab8fcfd92a320a889194e50526e46d0a9cc456a619191e49b9054f63e7310339558bf46415719a3ab2691395f956795e91910a27cbc4d95651c6c13d6a4e5564e48551c7d9224cff46d1f132a49179c91b47eb2bd24a8fc14a48519e461aca731d0a123e9f2acd211b5fa153211d50932bf28cab9cc449289b2ac509ea4950aa38d8aca8c51957058fb267e222a10f24450a51a648e89f8288e9e47fc1532ad10b47d0247e0a46d0b2731f4ca22ab25e4fc5fc6c8dcbeb6a389f2fe1654c95414bf8faf662d30a32b49fad4d216a7f9a493828ad0d29fa72b50b59e97e85888813fc4aa5b050694e52b1155905222ab12688afc0e63fe070553877445565fcc532c7)
(k 8 13 0x69ab45faa4b71554b4ad284d226e969a58e698c31d446e6e969a552ab0d3569465b8409267fa226942434a220d29528612c723e88b4d570529288af41cc8b55887618ad222ab6983ec48cad26439562aea65721a2730d49854a4ca155cbc22d563ec2a6232b47c7d9571343b0c44d1146ce64451b47884a8496aa5562461a6951b241426931cd318e51d3347d46a955834b0c3c88fc9cd2ab0ff5689555b4c53c7334a16c7829051e4bf08f24d7ea102ed2cf2ab5e85093aab0ab348ab50c4427e6e0d34b1432755c142231b50a0a4dc9ba5f1b5f8771267323a49e827955a645f913414a72fd3212a50c144ac4433a048591d42d4251d0b9690b88a6556c720a3490210b114153e1e51112b052228f905444c247ce647d119ca055624c4bd165fa8485a7c4a93a3fcada172f47cf2ab5eb4cbf31)))))
(br 128
(br 96
(k 8 13 0x1f669add2a4e96a750b95a84aaa4b927cde49889d5cd35b8652d428cd249afc8ba3ed39aa340b94fbecbf4a88d93b4ceba9392a3aa7d6a46c4f86551d143984f95c73a29e4690ca26ce64fa247d88c9f7458991d237455faa430cbf5492e4991b1f69722d3eb946c44234ea34c3998e0f71b5f8c71cda67717e69a4d2a25a4eafc4eb4dea1453284fc4c9bafcea8d18e818a928c549fe361cdf6958889d14e6509d52d4642d8e2752ebf12d9b8938b84ea5c738fb4e6a990ca556320ca3986b4ba7df61324488927a7da64249121226b4b466b29d14e4d92e25e9b25cd6895a84fc248d90925d3efb11dac92d4749bcd612b513e1264ca7ce65653a0de1cd1daca7cb78db4d2abd)
(br 89
(k 8 12 0x5f956750f522d5626a9d4b91b12e9d5fa643d65e25f1b8c91f11135a5d562370325d7e8d0226979f5093ac351a42b2425c4eafd32282b74442153288c34811417a9029aa751a23e22f45819549791f40bd43f87b5ca1592a309d55893232852064983d9270b42afd3206b0d693978f606f9797e9985a1592c72362e66a274b98e88526a8e96d021025ccfc3c9731b8888ec7c8ebd49395912d35c4e7f115593512215d135913f4592f130ba1bc814586f2052f2f11127c978d8acc0c974eafd7a2b30349c4d8f551c5c458a5aa4fe4bd7c15cb92ac9790a2651c7c56cea8f89b57cd631c813f890a6c3d90246a8caf3f0754d89b0d6a917aa74598e46cb92054619c6f47c42a3e7529c639566b4bcbd92b5)
(br 75
(k 8 14 0x1eb1d24e24e690d71d9fc452a4caac3d51147c969a6a74a94725b354455247ca711a4caa53ac30a9888a946935234c72a49aa7532bf23e42a3a1ac85889350fb23ed39aa15324d44fe265fc448ea3ed346ae49a8853d5021733f46e222b73513f8ec7c8ebd4ad913564448eb1d9fc4556b508dcbd522ca4d434d965e27e8fa5e6b3dae50a11e86a9c47aa4b946869ae4ab0bf819cc1572f3b92f498bf81a3f0d4e8af9ec28ea38da268d242ac8f71f23e4250b2f113af87b8f84b6f64f06b3db1e5f5b1024bd0e1ad414bcea4bc84a8d1a1fcafa926b3dcfd6ac91922ad128989a89dac964a08abaca44379568923e1ee7e112ab97b24d62047aa3a89103094a8fb46c319034fcea9b1099fa367b5f8890f68e93e9d23e1eb774767e6b09f8d85cd663e950f67da363ed1b4fafda6bd)
(k 9 14 0x1a6b9025c754649afc28a46d117aa3442ae54624c4391a3aafd52c92f4888a35f91d4458e6497aab09d5597e234855c97a081c6dea3ca349d03fc6d7e46d728564846a3a95324bf1094a97e2144a97e914faf4215464eae5a60ea3f94e4fa142fd3e2731155a545590240d929d6387a92a21a63a4d1142a6410b093d51ac90915f92abd17e6485550a993ec8192146d1f1f69bc450ac95184450a47c8fa1592a369ae4324bd69911638c92f53aab0f51eb1d4087aa3a792e62223a5cc455616440c257a0fe485a681a6c494ae5c84f41a8d92b59f9ec27ea09d4fb2268d5b8819d41115056e738d91d81a357e0f21e67f111264fe22fb1414a888a3a958f84fa54857dadc2365b95695888552745c93a8da7e854c93727488a3a84994425565048eadca2a3b118da551abf06140d7e51440e8abf2a9ea4b493c7d034e84c95c691ecb71f627e8dcf4d29788dcf4f6b942b2546444a9096a368588822efb46d0aa34cafc4e89f9271d4b48ebd496a369fc452aab27e978fb46c8d9ed7e5395622d2d40d3ac96389944427488a1532bf0adc7c28cbf42c4532b908d23e50636854c881c5c56e6b1f46d2ab714e2368fa154628c47d1b51a156e55b2423d1f23e4f26b3f5584e93d3e17284c5c5c8ab27eb31f16e2453f1b4a89b10a9f2757ebd6982fce64451d81a6c8d902a307a9032f47d4647da663aac5b85fc6cd312a5651d5fc0d3623ed355af427a97c6c8fb4d034d94f2227ac5c8b8f527cbd1f28253d1f96c0d46c911d8f92744cb95651d8887ac4455a127aa345185fc6d374d9571d5b82596e9792a4257e9b1a617d2a2128ea2cd327aad7a1113d67a43a6c39a9693aac1565c9ec3d62257b283dae66a4451aa364cfd6a89))))
(br 133
(br 105
(k 9 15 0x2549aa22752756a424690f284a4d115ea7c1e57a47d6a5c93aab09523e88ad413e3eb95587aa3e9516a8d10a5bd1f2fd6b11055a4442ae63f055b92112b47cbe4787acbd1f27aac7aa369f09d4357748a125cafd7a132bf09691e33ad592a7236908829cc6b958731ae3eb705a93d1e1847ab1c7a93e5e2724f8faaeb68925e29d864156e0fea15f8a75c8bf17e22532b71114154eb942847c6d53b0cbf2e4a7a3e53d373fadc31d5647d6e894a8829b48f9729326e8fa9e17d867f1321febe4fa5ec7568acb0cbf2e45c97e994e850932b727c3c84297c9b8e6559b6a22fd0d2acb930a4c27e964bcbf9c93223cbf5ca7425e8f93d562424f1e505156954f8429229f2849aa757e895ecc427586284ad4983a8f540a54398fe37a6e638f54ea654e46c3f9cc1fe362fe6e24d729910d5a88922c958fa9d6e24c8b1e44a94e47cac97f373a84493abda593c9ea123d4c712a81a48bf3d495416626109e438f526e753ca0a20559262932564766f090ea994a9cd3ec1042c5e1a13f3d1723249f5ecbd0508f509394f93abf9589eadcb903fa3d7e10330a3d6e559729510d16f9ba3d6e29d728520a1427f0c2915f8ab2fceabd10a818c95584fcc4954bd7a08761d2d7205d12c935ed2d3926f035fa764af9)
(br 99
(k 9 15 0xc91054c88b64acc415861668d22592a70b33060a20ab364a4c3d4b511d4c64a7ad2cf21929d2d64222331089348449ce234d4aaac1f2ad829420dead3ed863e450855105959f4f5afacd927f1f62b60a4145cbec82d7c82be58614b49d5af964a3c4d56629d865a842a9c2156625a3da154e9910a938285a93ab32244de125496625a4f448b30f527a26828d16698827cc66a990da24d67050a14b53af9558a724c7aaac215321dd422354e2147a90a55132509f5120da458f28d21526b314e5595a4953af964cbc444f24293a5c9051ea814456a3ec444f24e952ab4493724efb1427a844a541cd2b3788aac969420f6a74292705988f52547a92afb25a5085ca5527051021d6220a71acd32745ad5822b41e55a4eaac1268d15a85928a124c8589c15f29f0214fea10773a93a99598a92224b5114aa244d5f26484c9357c99339192a99682a66a8d7aa75560f2369828d0ab3698295098d456685182207257ca7526bf)
(k 9 14 0x7db0c5ba3613ac381afcc90559f6751f655a356e40d7e890a59fc8b4693208d9789bc6e3e8b5589916e29e9b93753e82b7469fc4c90d46d1a4ec0d7e0bf86c0c1745057e8d3f8eb1b64acc1fd7e19c7f5381d60b594d43993d3f8733ac453e17a9d1598fa227555a0619d0320c9ba368b11e3f93793a064446f8da6c8da06bf0fe5fa062fc9ba36730e7034d882a6f1f45adc17b2f47d16ab1114d97e26d9220c735b95644488a9cbf0fe53b241fd06b781d6d122ac4ea6e649bc649094093a7f0a9324de47c9787b5faf4157498f8a737b24ce1ea889e4a4a12bd09b2467a90a0ac93fc6c444fe5f821489459bc525418da1a7f64c0d66b507abec39ad53e12b3716efb13e5bad4bf3f87d96a9d046a4e0ab91055e92624cbe3790547d6e2d45a9e4448ea49c153f37105598b35b90520c8b4f8349265ec14b540849becb54e9fc14e4fc4c4fa566e0a1126bd4a9ea9f7d89badc2f53a254564ea799b9729f5a824d4e284a0af56e2b24d1f261142750f94aa4d3f3708d49ae60a739388f89f9ba542f4b712a9f9bbd43f8459fc45c7d6e27a4f5172752ca5911223592b288a566e734fad43d5522a532bf0e7058d89bc7ca0bd45bad4378564aca66633727ab98fc14275064d89b20d6e49afe06c1)))
(br 143
(br 78
(k 8 14 0xc39cb4c5f88dafd525c85cb4c4b9a6bf9ca342a55625ca340d7e2e5a614659aac2d92728d3f55ad455afc619725fb4e721a72f0b540a8cbf8cc74474c3305194b8972268ea2cc355859927031671b2ac92a064e66aa35f85394626aac9ad2eb917253b0481a568dafda69908992aaccb52e16626cab2067b44d6489897ac92f11640cf7594766f395a84b8975ac863246c4b9129b5f88ece4156892b67b9c91912a1ad73394bcbc2ac9f4487a94455cb9afd64993d89b818f52655906b4cae52f21035a652ebf69af430c972ae5a25ca38c82ae6ea340d7ef90b9515462a55630e7205cce67ea30adae53f9cb4c51a43033d8d3113559135f92f21c819a67b5ca8c10e3dae546154d349d5626c819ec43956a35ac85122aa5664a8cc341e45c9ada73912f565362672f558f6b54b8afa67352be99c95f2c9)
(br 68
(br 105
(k 8 12 0x5ba5455ad45bc97a48b912a5cafe728d13d428855f98223432a15729926227e7213e852624d957392365597297978acc6cacce5312e57e2ac7ac34b91729709b5a8955b9730390af42d5721566b13c5c8bd2d55739978851598da72b5518ab2e41353653946b590b24608855c8a72ad6a1eabd1925396e13d56b59084e56e25d828d09ea643db257285172116572056e55ad54628b5b0bd27d368dcdc5a9c45bae57f1118225c4dbfd7a28c9f2556e324a35a8c116f1b5385e9cc4fd7a3089f4925d5614f114c495a7e28ca709eaba4dbc4c89955a5c98c0d7305)
(k 9 13 0x284234974cc14ab09aa231b9b91b12a5090346cde0a1059fa34b787717e4e9555adc4ca3a1e6227c9030f993aac972160ab90a12a889a84ca46d038297220ab72362dd72994291b2649faac415118d956b713955be52abf055409373286557c32cdd6e20b1b206655f9565c848afc4dd6e5f99488a8a9aa0a368931ecbfaa893a2c95cfc5fc6e7ab942b24237375b84752b1116e8d5587506b2231b5b8a355a357ea90a346888c85135e8990ca8d022eb2652552ebd9691126404b4b8e71b9a8732e63a2ab1b88a357e28cbf12e9f06f93a06b709b93a0649c25ed34512eb988a342369b0659ba2c739384dcdc7fa6f318189b10232acd2ebd82b04414d607328e6f1147481c153610b051a434c75164e5032cc3d493c746953a2c9706990ab23fd11222aca566e1fe694442bd651d5260a25d032b31b5fa6d7a46c9fa36971275e8698893f8ea2c2dc8b88a8c5b8b78e8acc9c975ecb4a484f51811669acd251d4b822caf4d4864f0555881a2c41443cdcae9b11622d022374922d729724e4bd2eab2be0b71b4dcae13d34d25021a413cd3593d55612e2367b9b8b2cfd2755d2455a6f331575f5ca8d92b5))
(k 9 15 0x649568b1928297f0325a829925e8c9415725fa5c0f67ccde0a4b84c97d2711a8ea0b3f25c8295a4e4614abe556137434ab9f9f2ad649374341397ca567eab5f87caacbf12e7ca060f67ccf44b9867f0502fcaeb2aef3f3d88ca7b517c8a8be41ed0b3f56b2572a31ea27d2a1f30d968ff435372e6320ea8d206955f92725d0315a4a9cc26e4e818464f9266069b39cdc2857a5692aff13f4b84bcac4fa2e4e81846a5d5a28c37c9c5fc0d2ab982b0428d0525531105b2a1a97568952145088ec155a4a9b56e1fe995f8ab0e686a6e9d8bf254c91e53ba6881a86b67b081c14284dabf1e6a230cc41ed2f5095a2b60a21b5b2acd65fa5d7a28c254c2ab1467b11a1849a891b2c853d28c474e6b2c155a41495a8d0a975c899079a4a3426ef550af482ab4185fe39a544aae582d30f930d2a569193e4c32cd1a30c2368d9bacd4210d46e5ac34b886972f911b9bacc971724bab59208dcdd1ab312d61a5c9ba3621a8d9d52ec954827a5cd253e27d0b1b40c204829a656242694591d1a42ac7b22cd3595e840aac1574934a2c819ed929711b26e8b25d7a24e8b11d4091a975588b1167b0978dcbc51a368d64acd6a17b1b1118d83e52a8b5ecdc22c564ca4acb43ac657a971372844c8e66f8d84fab48d8e6514b2cdd16bd236a10e66f9389b1ec8b0bd39aca50cdc7fa6e6f818732641ecca4089bc0c8b39af52f050738d8475050d3119ba2e4e27c694756e26c0699bd66060ae4fcde4e8b0f6975ead58220a952728d20a9e9b41e52a46d0a20aacc0cdac31264293d4151a36ae41ad3d4151a2acb917286a149ca55862e411a3cae6ca4bd5986ab5929713e4a88896eb5349052544fad5024dc27eb31b3a90327a734cb05a6a7)))
(br 83
(br 158
(k 9 16 0x97881468a14eacc508409fd1ab71f24687b2751b50896d1c40cbd2ec308f46e4a45c8bc344bd664bc6dea3e55a4eb247c8258de46e5e854c8f94453711a889f2c3508f92b492a349892d13f1b888446369dcc48dacd320f230d3a45cedf2858c87b3e43c90a569094a86d25cf910ab350b0c4ed13a887f8ff1bd0ab38da660a1e49d2229513a9881a66ead275f29f135414f950909235eb2f0a144445e96f5a094b46e0aff559251d44b497a8c52e2e5d59bd4414753484ba4e697cab49d64b1c2652e1114d636993e48ca754249c126f993a073713284b1c6193e4cc6c2366f4fab60ac111a82a224bcda11b4a91b46adc4291146ae4469eac94488d2e446b2481a36c3042c157246d0d618f564cbd2e2227aa040d63f8de39c6d2a991098ba228c8265eac31ea9f8d9d582464428858685ca16232b10a4de33030a116eab4aa06514c32e50b177cb4c7a847a248dacc4cdfe978887ad04811a42acd27aa068d081a091134b056e2147f14fa49cc2160a4ad1b88b1c8dacc8292b34d330d21075739c6e22c14f82cc974683d93512b904f24e4be36a3448c725a45d7c8da5b2f3fd2e6908d2052e2369125e8ba4e8d9e48ba05664451b29693a371744bd592b5)
(k 8 14 0x4694264a8cb534c30cbd50956648a7c7511699b426c8b9b9465c97a5582f6b70d3d59222e8d444c910ab9698ff11b0d13745af48da224852f8691146deac91164bc9eab14608dbd592a3258ff4d9575b5aa24444a6b252751d1e17a649218883d546c92f4c33fcaebe242c921264956b57f832636f51864c97a24284d6c7a97b6722d930d4665e971422dcbd8c83ac65254349da5645a3d2f649562dc4ab0c4bd0ab969be413e7fc852f2557a1fe97af52e23645cdc9d2627a91b8c91b1ea4aa2e6ebd5087f4bc254c29f698206227f3fc3d63a05d21c959b9ce229f1173f9fe2364d9fc93a2d3e24e8b97af56ac1))
(k 8 14 0x1a6c32f461903519035fb242a4ff8e9721ea81a647a8998192640dff1d5f85f4e48ca36855ecc44f9563d503027c75ea81a056a146ab40c42a06995f8bf2ac8da2ed35e8bf2ac81c5c3990b1b1035a9730d64a242a5862d5022e4bf46849a6ab92fd3213f212544fafc9c8b9566362e61a4be32d35e85ac242972f4b613250bfa092d8481deb65ccbcc316b41536430d46592970bf549728c8d3619194085fa62a92e421b2d9ac2449a8319468d32e4498d37aa06a309381afd322128c9ac3ec7d96b2725d3f210b53ee12955eb04495924658230c9f24cd309351b25721259792ad35e8c92f556f9))))))))
(br 105
(br 122
(br 98
(k 9 15 0x5a9831d10155c1c2d5395593f0b4443e54e2ac949f2a735cf413f391f2c74a6172f08ea3c5597d018388eaa4b513ec188a8c0a745a958e112ab13d55b256b051024693264864a9c469326497a29ca32fd4b39489012024354a2966a17e811467b2963b3911a4caa2295019cca53a48c2fa249c9114a488ce6469f13f3d94e23d56101429ec86a028d51b256a2ac9908f36b2447841c35461f48f2aa436d2835fa9552152bf0bf1fe22a30fea706b20c829fd4e17c829fd4626c9c9ec7f27227a0d7ea5272113115194d21686cd4419031d099419024f50b115f8992260a9f60c6c868a72d63a13a60a94b514a305327ca9e7a1f2a514eb58289caf454a644a491a3eaa87f46ce53a10b94a3a835489320d82a55fc0c4c90b6490d42d4a31c6395707063ce54a22d930d9782a557072de4fa5f0b13952e521535927254ca54a11ab525ea964c350e18299324a089348e520599c95b47d535909e4bd532952849252712a44bd4a46ce5930d1295299214a4cd6455b252938835a9486b247f061ce54a6497eb680c1d462342a4a18389ac6d829923a31e0e5654918f3985a1a21a85a449ba174b1230321643835a670d42d06a994a957e11ba4a944a54a1b47164932a712991869225560fa7b29ca32ad92b5132c182cb448d0a9485fa3460cf6222348528cbf7c889244c12d60a4bc444f99ba84469f2a72a586152246b546ca44c67b1111a1c51305079868713691150899c8c91a226d46be55610a2148f83a8c1b438c365e47aa4468a123493d7c8591b4f0a986cbcda23c27cbc4bcda8d9186d10d3c93d36a35f2a70a33696a10147c1c43871479b552ab64848e6ebf20a3f9229f20a11f3724e5f3caad7b09)
(br 128
(k 9 16 0x22d5336c243e8daa908da166d64864aa41131bad87fc6e9a0369764e6f3fe0e9507541e528e9277ca7556c70794c92112984897909b46491a4269a7ca9d2a1218f94e9741c42e06f94e88d1fe8fa5c519351bcff90c1d52c31264848da153220e993e53a0eac312e36a34aea420da8d3590714b8ec8d3a9954afc4a884a0a6492d7ca544694520b1b96a650a157070ab82a2426f2d12b2785be5223251d1f48d08da8d1a8954adc8da3e519524e94b13a3fe3b2113abf23e4151d8d91b06fa7c752147d3aa72364d51d4ea8d321058d9742660a7c8993e63a9523a7ca753e0998dcf4266370504cc143fc76367fa544b51b4c84cc6d467d5bb043c95604f63693974f29f14e3caae0a47423a4493b2783a46ab139426469f4090727a82a22892362b71b2fa7c27c82a369cd9e4622e0eab4691b4b40f646c6d462367b4dcfc27ea327e9b2acd650481a368d53c8c438895592d51c1d92b512a5f848aac25e3693a469f849050ca82a7d821413e672952fd3a11e9fa6cab13e1568993c1464a124e48dcf5129504d8f64fc8e7284afd6a15648d3f091a406f23cf69b5a85d4e52725c7f93d56304aca753e8911b6081ccfec14f845d544ba477d4ea6642bd)
(br 133
(br 95
(k 7 13 0x10aa528442a7c4a54b032522d260a7e36a91822f4b7508c14e44f28ec710a1a4f930a520d27cd1c9e23d0d4a4c63e52963cb447c995667229b294e5224a56b03529fc2454a60886a94c121a85094a446d2154ac79689ba44851119b93763a52a184a4c5e9322660e6084393341aa41062fc6c99c96b24966a206a9ad4c78ece44793e54e5a12643cde07295284dc248e32552cb5f29d)
(k 9 15 0x4f52a6d1e484844c146b1f49e9129596a444aaa49784488937cbc9f9688d112958487ccb4949f3271f24f827a94f997ce53a23a9520e2554a8f27c127076491b0d73908935cb54b2f54b1c27a46c6cc74354e264f91058d8f98686b2258ea5969113e46d11236a344ddf2324da950ba4f4da46aae1225b3125a41e72ab0ab96be49681ad8f3997a953a08531cde95135469326486f27d4b2f54b0c2f91e4bd3e1564f92f49ce53a1128f0da4bc64a22f93a89a8ba8897d12ab1113c922444f61e47f1f291122892ea7e12bd044a3cda254649f33d21b053f93d16c4a94f47e7a7f9c96f1f487044b243fbe52a29444a3c4c99294c7c9f82cb52206daccb446d2d8f91e95548a3a6e324bd4169e6d07f4697a49d3725282d3e9a8917a244949fd2af984adc1fc93cbd2609d96a9437aa4876191b12b1f0a9a56367f5b897cdc4f52d4cc6c829f30d31c4b51d9b83fb0c378fe998d98e951f221d2f4ca744c8851fc69ac91d47e0627af99391f4be721fc9cc7c4ea368698f2f96a954e2f496a1c4b6364b5338693146d331f32d4e8a563cbc52a124f63631e4f050c79696917b0927b394b6362749131e4e954fb0427281ca43251ec752882a94aca1296b053e043c755952ce423d4b294e84b50997a3cc920a4aadc47c9e2544165a713792d20b2747aad124a51112da6c1423f4d82adc9c93996b244e65223f2911e8fa5ac92724b6532f35894cb50e29e97c6c97a5a81a4f2982a9482a224156e52b054eb5))
(br 83
(k 9 15 0x618a55aa3c9f53d2f22225ac130df22d5922acb5222c31f24bb251b090c9518a5908c926a8ed2e9e30c91ad4c129460be43e49784a72528895ab265f0d06d848468ba82a1a9112f849b497a744690d9793ea96389d12b0953c14b218684ba343251a6d84cbd8649c8695212af984dbc4b60a23446d2b469b6134f5b94f4bc84a2286d342361249e0a4153f2301ae5f218691b29e4b65f4b49e0a81a956b292461f263b04b59386493242cb444ad4c18d814ab5306de4fc6e2222491ca45b828a14a560be42356ac908952c8423aa55b842b04f253d2f44897ad5931b868c33e45ba2c8d8c3252b5529827cdbc8e824a64f96091b61d3e0612a4685bd5f4acadf2b725e4a5053e52ac3186157277c86d256f925d1ac914d4451ab51f21032b46d2f6192704292aaf9ccba3a8b5415032b22216a5d82c6d3ec184cf45a86d236360f2c19e86d908c330494a9422e5e9eb245299228e231b09752c861a16e619b4b508ea658246c8b5b89d1e4c161cf43053216a61ca54b218188910a99242c30ab96b2481888b24ab448c924f292ad4ab523646cc33c92d46d0d4491b4cb060b1f)
(k 9 17 0x849b4913245088690d9089f9ae069152afc28c9504ccfe3b2136922b7046a3a955b8a30e235a948392d8ea558ea910596a421473920a911034aaa5215b81b5323fd0d27c49e0e4baacf3215e820729adcb44a83d9e4995e9034346d52c857e105ad92a7324281cdc5e9164f90548606ff0852f4a59c9530d6084b61aa31825a89b2ad7b210bd908b52ac55ade5a2de070516a1ad6e1e4912d55625ab546c1dd119caac608a53256b0d5197c8683265b0d9785acb60a1562d54b0d013caeb54d9274f956bd909c4435113c8a514ab514125e1a11b2ad3e7913e4f49c978888d84f4dd654181af64214a5ac8464a4227e370d51cdc09755c843985b9bc5a97d572d838b5116b78182f64e81d146096a5b8b72d5572d16e559452d4ab5ec860a9544c7c133219aa824e43c9124cc857a7c82fe4260a644853260aa42fcbd4ba46234b5528a160ce4f98e85e8c37cc945a8ae56541618bf09ec34c85730d7b2183854c85394d43053156c45cde731d273410a560be61a09598afc5e933211564a8c35197e2fc3d88961a9449c9755af64307028cb5ac97ea526aacaf6722a41c6b2bd90c345296a242a5619390b54ad6425eb224e83215e85e94a9b5fc0e3e09f38a94978254df2f83895485feab099296422942672f52cb61a26451a944c9554b54b2183847e42a581b0c918ff41d5629625e839cc3455896ce54707087485370352ad452897a0c9ccde1a2644ccb426642fb8384ba6463a94418e62da7e3626e1955192835ce4ba1075325a244c7a8a34e2a508fa475b35a369981afe529d)))))
(br 130
(br 132
(k 9 15 0x27d6ec12e45583fbe56e2acb73689f60a542fa464b8da4ad82ad12d368b73063a5a85a9c5034451a1114fb055a4bd1140e4a2b66213e31cb9304ad978c931cc1234ad95a4c93887958c327e3685186a7c0e7aa725a494da5a92b4c497a07254451a4c496a5c50dfe97a9e6d568a9a5d4f4ac24d3f270ff5e86118e929b4ad498811931b236ff42cbe7a214c70c7b2a5c5a90a2b5255e93c4492e7ca367f12e98bfc398734a8fe2556a18f2d2468da568d2f52e1732346c48cb9498b94bcad0abfa3ac41d56a5c9561574718e935889f4ad1217a9f1039ea5a2dcb92c51a4297b2b0ab36a5a2ac3f98eb146824e5eab5ec95f229c8ca5624cbd9ea7d8240c4996224d566d24f2d14e29e93558c758a34498ab31d2796ab44f836cbc36d3d56bd98c2c42a7a2c4da2c65a304b910a88ac51a1264f8ff58c8d2725b0b5689f40c3686d8192f48e92ad056d24b991982bd8c896ab4b51721ed5ac32065c92f638ad2349b7fac45696a48dfe25d72bd9284bab4568ad6096a9f0951268d92817d1a9318f2d388b942817d266d25d5ab10bf588c14f8974088947848a42975caf656f71038d9111c656292ad25a5598e94cac162c749858b1e5a5e89328c94a369f1465aaae9629c9381c964615624f3d36a062ad7b2b058863ac68e7349d262c60614f4bcdaab5ec95f24ac12f36aacff498a7aae5a27c7faad7b4b14e3fd5b0314e5188d0daad2f6a69487925aa3096d3ea66d558ad63c9e624d5314f48ea329888d9ce7b5727b1113d63cb582c5)
(br 144
(br 90
(k 8 14 0x52ca4c9192b12248388f7ba7e611cc639562ae964352524aab308b139825ea72fd4a2953f0b14a93bdc8698e1c5257fac6766903f97f2b49486ca56214b2548d0749def110ea3496e4f96241c1a4754fb041867626dfe29d565ca96ba13e732e42c489a695aab93c7c4f89f1fe9b23dee3260226d6229447a6c80a4eab44af45888f2fe16112bd10d246ff4dac4639fe5f91ea57b845adc5b96252a9c5887b52a6e3f03)
(br 94
(k 8 13 0xc2ad2949f13eff1230d0c9488f2ab04d488c2b911b49d3e5292755927245728920e2dd5a4348f5293e1e452c343caac3c8c2b9498a518293a7c8386d93aad130b11e3053624c7f9341a5fe614b84d89b22d2eff125369128f528991e4488f24d184894f972f7049c978f9fe15c7b11e7f9a67eab12744a7c8392e994889f9cd270ff4c92744a7d8301147262ff4d8ff49839bfc894b81731f338ab28e8fae6869713f56ce698a3a3e8975ca4cf2b1)
(k 9 13 0xab2e4b71722656e85c74172c3192ab2de3e81864bdd013e8c318eab2dc4951f53b265a91073498b98fa0612f7da3e83ca439a665a13e39a4d0b0ee49d27018eb041cc8f91ec35384c94f1d1ff1f23647c2d6e42c26444976b27fc7c85adc3fd3f80a16089a6c9c978fb2556252b711ba6b24919fe23655d359297589b4498b72fe3e2fe0640c3499261206893dd1f09783855a5d038fca65a13b7ba3e9740e1a23ea705b85adc86a524350385929264690ff8f8d297217037bafc8f90d2ac8f8589da5d0323eff7bb0c25d238d89b24ca31111c652978689b24c8fa224c52581926977fac4da2e4539730d23e24e9340d8e40c93869730b2326397286bdc27d261271d9588ea4e0e4b63e24d3f14f4b86ca582a517221ac9368b96092f2dc1c4954f94b40d6d34972c123a979925b9b65218236cbc3252e29522034a5d56c930cda27c9360c7d4e0ff3113247c1c5b87f528b949a4422d4e619274f9292e526c125222ca71fc4a64e8f618ab29d922063bc7d6e26529324c1499b616244610e60f2a764982264c324d73270f688a764f9265c87b11e399b5929718e5c9320d23da5d920adbfd371f4ed87037b87b48c3da6ca3a3e2e6869716e4a93612ba5a063252940cca7f4991b1cc1a63eab4b9b562ad)))
(br 150
(br 90
(k 8 13 0x63a1a4fd1f55b1448d8a588c52c58e3150b07b3087b22ce71f55d245b962528a72f481ac4ae2942dcb1428a78195e1a0de809629b162a739849e02bd2951e14a1cd6e37c7c83c4434d2c9fa0e88a032755a240c14691158d1455a4493a22a52687108f5293e2ac44a94b19f98418a44cfd564f9627313e589122248352c9cb6124c7222b10a7918a57d87f1cc53a2e3e9f27e0bf3f8388911253a2e3eab348adcfc5288b5bc7e07290b18da1631e0e2c50b92845891224c2ab8f82acfac53dc8389b9fac62253c819633f4bc4894a56c7c3d8b15589163c1e522241ed367d1464da1602c9)
(k 9 16 0x5ebdc29d32449931f42d01111406d2545694c85bc7c348bf24c8e927c992b10bd325ee85a028f17a5696e14a898591f23eb753888a2447e8a294b7246529269f4932562264bd2c4b7162c980c6c7b94e8097e5b8a72dd5a5e96217c7120ca740441a02bf2dc3890680af51207f295ee80af44996e52ac5f30d0f7528c9192f756846e7a808f985a654e09f2fe475126249a2217f314055191a6492925a4a0217c28da44998931a8b244c5264954a91be562c713e4c9260d2495927ca554e0929be3e1be169531c8f94ec9558a711b2ad123e54e955b830c53912c955c7c435f26198ef70a727e1a215034790d5b9493e48da1a850938fc0d7e25e49e3ea7225565242154ef91254354e5fd458f0b2162930b83897a7ea79c61a0ca7112485adc85afc1bd1253aae3f29528a8b0c538399fca785a642de3e30dee09a34b1e17491ee53853a958624ca75bca55a324434e21c5568909f1ce926484fc34ab7c88da4e9f0be4faad130b1074951e0714fbe61af7236224993e53e49d4924ef955c057a1ec892372328c435923249991a9c1bcd25257a23c22d8f074cab454e4e81903868996390b05ba78931b206c7a4883a3f2723f0394a958a910ad18ea562815e028d236c529c236a346adc40485ab31b4faf51229c2563e85a031b2021a4a5629010ff2b42d4ec74c90d42c13e8d8698f017c88909a9918a27e020b62b9c52627d6e8d09f8f92653d1f53945244495ba54538950a3498fe539a53ead23e124bf23e86a8c24a7c41ce24ab1d8a2da5f20640c7671206830e24ab1d264bd1f53a9652c1))
(br 96
(k 9 15 0xb90c75ca948ea545153ead18e13ec74982b6329344652a712628ca71f69f9484fc445293e9363b149e8938e8a32e51a2228d1271d4f97b0114e809534084fc04a79497229d0106f53d4c17c775196a1c54f2908d2b5225196ab99d8c528a8916e4993227c8ed1502a70ad5388d47526b995c7c4f89f5a85b93e53c7c538914fa4e522d4b716aa724d7229442a9c4050a9f14a29c954fa4d8f0b09793f1942a2213f116284f97b198583892a9f16a5e92a5ca245283da95462b2569cc8cab35d4fb141b54a5b93d4c89b0d248a8a4f4adac9cd3ea78f84752ab716a47d2a4f50a9f0ee6290a991114f8a32656e8d13ebd80c6c29df24c64607ccad0b53936a521695a7e3228cb94348d1452e632ad0a5cbd0b2b63226d4b918731294a94ec714f0d10a4cae6575749849d2d5d49d2b26227cff2e603230a57c8ad2d44192629c83a8a96530d9d84fa7f2313727888a5264ae95956a1a7b0ad4a4ff436a29b0f6a295d7f853d76528685b5ccec5c9194a451926b95282b4e7454a50d4fcae3e25c8c92b869197fa6c8fa56465fe1371f4ae1a9f5ebdc1ff232761b67f0d528b710d528a55ca4e3e2dcbf0c75295a93858b5126ad041cf6323fcc7106b9988389721b52a9326c42d7e8394a95ee0ce24c42e62835f98ea56294143442c8697263cf54b190da63cc414a49c2e7a8695a50c5293249cf531217293694122ca55ac7d4f03)
(br 90
(k 9 17 0x43485c951f444808ab44962bd05596e4fcfca4a963e888ab27d7a2f6964344353d21a9ea7d4a28c9f9fc7c4d93ebda8848972acc7d11202bd0d2649b44fe232303f8ec9f4d838c7d4e0e29f23e16a5ae9841a53e2acaca7cb79f8b744858a6ca70923c8d29f8889fc04b12257a730575184fa940d26b52c7d4e2dc4aafca7119a289f3e9193254b3d0a7a294952c7c1f546538a51f53f51588aca7c8923e9aa7627e5e0754fcbc4fc7c4f69f25a4a96164fc9d8b115e7e15d494fc8e028509f8f87b4ee225e8bd06f9d94e4fc7ea24941ec94a9536294869027b4fc7c27c9b8f89b27e4614a9b07b3ca7e7f1111ebd04f94a9b8f97a2f44f8574dc7c4ed464f9294dc467e61ae8bda58a7246535238ca7c445924ad1fac891a7cb9a4cfc4665611952a8ca726c52a7e3e3249f2c51109b27ceb1991d1483a4a13e52c344dbfe3e1194dbfc3db1e475142bdc518a55393e41c589ef1909f91a0f01428b72240c94a52a449bd570713e4d94e55972a58f90708f27dee14aa714e44aacb98fd34064cfd570129c51936b1368ab8385c93ef72c54b5d888f72c423d3647c47c0556895ec9c20d6e5688fa2424a949ed8ac92523688fa1b4544894a4a7f47c8ca4aff3dac5365350d28aa6c7c2146b26e3f23538f70a75ccf41edee8596208f20ed30b2c485a9e7b1907f9594f474b19e847c952b8591b2e63f4923a162b723c9b23ea70479373b5253f30afeba0ff4fe4a86a0c5f88f9ed3624f0b4794e6db4ca54b03)
(k 7 11 0x2b4bd4648ca9d0109717d72294bd448569c4c94c4296325c9934d53a031f17a2da9a2f4e22f59214a2e69a64c7d4e47c2e52e8d216031b14a48d194355a2dc5682fab572938f91b46456c9c619934f08d5b8a56190d64c7d4f0317e5c91f21b0323e4286b16e06bf52929264b92322963ec3568f941c1c5f30d097a4c7c1c53e41d2356c657af7))))))
(br 134
(br 98
(br 129
(k 7 10 0x2f441a94a71e45489b5e9924948f10b2728d95a3ea72326086f54a6d4af71520fe92a6c548548ee6e8f139489521228ec6442e6f2960a0d4abf14e0bf919e4ac8899ca12851fea9498516467914a36912a92d536b1)
(br 150
(k 8 13 0x5aa24518bf27ef74fa1423c9f519ee5faa4306822d6229c923306122449e97e978c148e970994a3444888a7e0d33148c41a6e895fa7d0a3dc4fcf67ba7d224649aab3394eaf41b54e2d4a922e5e2ac4495653ad48393b36aa50e2a4a77b8890c29d24452c9e424c29ca341c60e2776536aa546c91230e6933684e49b29d9288a356a24c25ea343965499b44189338a2552054ab234cfd462248d9123dcc53f110a9153594254653844d64a9157adc253f23119a28d24e4a9988a8a246923e4faa6b256d1748e129342ac4388d2a58a5ca58222260c64c20c33509238ca41eca3308a338d645e856cd72f4f453bdd922fe521865b1ee5faf6b291222c19c9370979ad0e1b51f250bf4be5228e729298288a0c0b45bac8b111e4fa8c87948f7889c552a5)
(k 9 14 0x2b227c4faa646b1294c914654846a8c48e6630616bf4f94a123519364fad42953ea95888f1fd933b0893066a5344293944d65625642a53e53c654a1fca70f69b27254a8d931f1622b2ad8b12ad13395a939112214891671cea7395fa7d822aca50d252a7c8f93eb10c12253e52afd531117e2fc5fd453a2749113e4e922890bf4ea9672bd02fb06327c89ba04ff1032b58858a14295527c87ca3442ac4a59cc96761194e91942d142fc91528a526aac8aa8514a914fce57a26652b04a926f39888c914b39085ac992294c99ca8c4fd0a6495229c3da7e733b0a5389123254653cac6197a29ca9649392a54a8b1393d912445820f660ce4a952a6e3ef724648df23fc53898d6d3f23588912c48e92558992a912b4bc35a633358a1454883982a98e8850e7294751a1568d146857c9374ac215f32f0e654895a7c2fa350b235892311654cbd93574988d2245895a7f047cdc49c9556792442da6e5693646c9bcc5231eef94fa157b09)))
(br 90
(br 129
(k 7 10 0x23512a929c9cab213d358895fc0460959444f6f74daf447d014d91f539eec911a8e89b29c35afe520f7212fe3e29d2107fac959a7a1c4dd0e0c73747888a533741afe1610b9bd34ac93ba6c849692d9f87b42e6f1108360896a3441c2d1e3dca5eea514a4183f87f41a956e14b1f5388907f21e5aa50712033b06da694b253f9ed36b1)
(br 94
(k 7 10 0x2029f26c9d2244493e4e9e423e168089d11f0b04f44a7f0155890a4b1f0c99fa43014d9ac4e4429129ca96161ecaca128927e020d74b20e52ce53abf05f2255622422622919ed3646c9ccfd234fac44654a10b193047b4f88921536f7)
(k 9 14 0x3dc7ba7c80a828d03793f2b4bd594d5eea503dbde5e9990995a4629c9f27eb714e4fc8ca2ab2a58dac458a1614e2dd251c666b114d52c2e4214b9f94b2958329045d754a64c85ee21680a3485a945287f5194e48c29ea29ca953eb13dd0b3b12f2fe167ba0216e89a08f71ee6927aa597eb7948f71ee0d62fd07391a43f94e359128585d641c454a0c30b049784f8d65fc2d07392dca54a28cadcbc13e5f33404294d70b12f51bdc13e5e2261629dee696481f5921c6b33f1464d93f23136496b220e52565295495b12fada16839ca944954a691129193f48c63a96b28558cb49a93e9e8b75197eac8bf4a45f9394948535d654a29d3d08b2265e226b2a3648694a4b70891ed36c927e91d644be724e485aca52a5588aca7c51ce45ba6a8d25e518b95f8429b6b2a50a7978a951b241134d5b9396484fd3436cfeb253499ce54ab18d835adcb10f644959ae89cd64c22c437a2552a509122c9b9295a26d252e4519367222d52c990894b0416c7b40ac49493b0d6a70b69f2529b3086b22c9b5494d42a945486b22d4ec97bc7c4d8c92dd46485562dc9090ea5013d13218f91eab14a60a7c47c96cdd4abf858ab27cbf13e6494546a8c4fd465fcb60228c2251a1ad4b3d0c18f93e359471b0a54f8528d2898fc854e294accfc1e50a47d53451361f53e2fd1f4484f97f3747d4a5651d9fce428ca99f87b152a54f8ada3e7b13347d52a54d8732a5132113d4cc5663737528a32fe0e0bf5b1fcac93352d74a2ab26b9fcb56217f59d4b3314a60cec4f9373f266294c19d8a5276a315b3da7c2b2694fa6e7e610b92c49f8f9338c9192265a85112838a6ccc45cdc35cfc106b1186bb3b52aa5ef11)))
(br 82
(br 123
(k 9 14 0x5688b53986c92e44d93c324b98f9262b61ec8f9db24b988a5c9488f5f97214d2495a9764c0c9c853b0c9ca4abf9688f20c5e9ad2e2f453b0c253253590b41afe06911257c8bd12f1f8c8a6c64c91265ea5e423244194f290c3948c37c9c4308bd4bc965a091a6c652d1193269b218189da56bf2d69db0c358b9459921635b3dc7c25c615f871216615ca4c6197e17e8341e5218f5518663cb6b222c831ed93030de3f91e26c933889b41cf6bd9ca7411af90927c8f948c668a23e891125e863d6573551727ca3420c58ae69a107374ce2241c8329e6b199c9111865f8bfa8962639135910b1133b88911222896197a5889dc458f3909ba5f59444a5cd4be2f4c3459111073524c645395f27d070834fc2d864dc4d9c5255ebe65a851061ac35a2c4bcce1b4de9b12d42a2283618a326c85a566311e2153635c9499a96216169da0d7e1c48521c8f08795a8c47a4c25e8f38894a2285a5e8f929ad8e2728ca4293126359171f0ba2892f8cd6421c830d68f8186f42c8d49ca49ca43115caa42674d4d49dc7e72908650f64da771f8880db3b468cb2b7c89340d3b554819c43d8935689338833a35373712624c499c46b43ae449849d2d0336a9c889559d83693b3b4fe06839484192f35d2c9ba5e99a6c2154e43842a0d3e2fc9f042a0d3f3713f2f49c2c5c8852f51f9990b4bcf936cae32c1)
(br 144
(k 8 15 0xb920c25c9ba4d925c9b488a3aa70b164892aa410692ac4a797b265a172612a41b41ae4a56d965ec90c94b8b154d351d498892e4974e4c95e83fc97649b4aea5aa988ccc27e6d29e2241c3f854ac6b73f0832b5621b54f2f9682c47f9b87f9dbfe062746d0da65041a5ca99f856a5ca997cb45889c984a91b4ad97b25272905e92739af93922249ccd7e2a45489f22e972d0b94e8c92746d308c72e5529313abd97c2c0e234a5d262fd1932522464b91125ca334d4a45f97225d03af871494b983d64538de1ec9e8187d172929ad2ec94e89b92e7d13a5ca2c26972891729354864a4c7f1728b1364f136458c949c0ca90e25397e2b422c6b2ad5aa76487b5ca5cdb1f)
(k 9 13 0x25e4e57ebd444232649ae7a9da22a709f889392233342ac413eb10a63d91941afc4fd5d0a30427e5e2757f395ea230b04ba74a928a858c9594be721acbf2c44fa332f99825ec1539594e9631936c7c5c94e489192f43fd5f9cae53a2e48fa4ca7608c108d548a760ca4549823069f0b4384193736b04496a220d82236729d05d495371f0aead283988b9496728f836a3c2a25b36a1c57e7260a4c2a4c1b4892a732946522839bc2d7e46410a38c66a22fcc71927f9ca744c6f6638c79ca8aa958c0c5b8c785861a7461c7d4608329e6b190871ad82f90c73052653ca4639830ba587ca529d42c305260fb393053a1868544cdc06d94b053a85a0c5b9821fc8510b4f18242c7cd6a79e85e98e8530430cbd4293560a7430d0a60a9c32416d8663d661656d078fce42f4358871ad4ec1998bd14e35b0616f90e2568a70d644aa58e13a549ad861524ba0c4d8a92769741a4c41a9d83299791926e4193f25d031224ba06830f68887b26d833749ca49ca3692c7c9994b83a5e1a4a90439853af99288722488939949f2274851b6b27f02c91285aca62939b891222aca1442a2460959429fc94885ac9f29d41c2d7e18e44d653916e566a263c6420ca72484fa2435a9d8ef92324959227624a0c7194885c9420cb739106857ca740e329978b78f93e4957e04994cbc9f266bf41aa5632d)))
(br 94
(k 9 14 0x25a1565ca26732f172bf12212e9f122ab2e51321242608932429ca4556224c1091448915fcb444983214fc2c099c253e8507ccb53e915f89190c041829b0611d42fa4e6e2435911a97c264a24d7297568892ca84a4a2b47ba29e4449257c92e91109569014b93324488d1456cbe38a032d425120ff594e5091bc48a8a84a4d117ca144d545469224484d8e293212612250142b053ef7025e668d9294528a0c3334864a93075496421ecada2a7c3fe4a15a751968a514569d4aca125cc9642973c9453dd331127ccb44f68a4acfe05b2fd94f9536670913d8485c98c5f23e6ba29310ff258d6b91f32d29a96c26661027fc24fe971313991b3e93146498ce41a4ff59111a29331fe62f99692b46c7fa47450fb499fe91cce129f42ac417e9799864ab2978f8b90855fa248cab21bd7297a884d53f2f2c4aca6abf25e2167a589ec8fa66979c9820d6971269ca8abf1393f81ae3e97a2ac6062ae48a6635cbc4b883449f2bf232ac925071a2a15f2b19687ccb449523392b24499256d2b49672305078c892d6493325f34524a25c7c86b4ba4e8ab97b838c64b93248ea8a650819c6325c9927507bd64f21bc7b2fc930c2975c89764c96429d)
(k 9 15 0x25a7ba34f910a205464b5f2bf26a17e7baa51a7cb044a438be65aab2b22a4c19a89ccd5f23fd592529c9525c95130539408eb358f8b91525c903351464b5eef94289fae4379ff292042e529b59292a5fe8d81b0c3da464e4ee2727d4752647d230e2ff0f638a4e8a2a4971731f1723fd231c68b033a84fcbf39565232463da624bbfc7fa471f1237c82e9deb32d13648c2b7593dbfd2f031034b6b24ec5fc0c7ccb66213fa5ce63a4e4a0c85035ca4e4a1f5311244c6d74d1033dd659887bd3565a2c6449a46a9083a887bb1cf254d649692da292d3ebe4639468da6614625d8f599c84bc7c4bc8c4acbe93a2ae50ab12163fd3342d72549217b8a92e4a6aca3a90b5964b214982e4a79cbdc1ee8a174ea1727b1729792c863e28c5593951cd4175521ec77558831dd6325968a923e9c91f908bab90b926e91a3f453a84847f3da6c3aa5e4ab181b24324479d6420ea92c84b93042a56e2a592485726b1722a592a349881b0c61a04819374965a1dc4bc7d0324c8f927370ea49ae485827a067b08a978fc9642c94e89340c8545d5f10b2f222649b4ab9215b8ab638a7a3c49cbd1f64c8c1272f25a1a6431f64a5c4090a1e5214fb054e153291531123229e524cd4588b044d45490796a344e9527594834a144690ac111646aa622c321213126e7b24ecaa6a768a0c32d25a9d14ea99a890cfc8f29c9305f29e4284a5ceac97b8495262b2794bc844965a26c9325e070912e498971724bc7d033a8c91924b4ee971729392a742669bd163225d7231cb754498c665a0932deaf4d84a1562ad)))))
(br 124
(k 9 16 0x12a51c9c5fc0c93a06a72c483951146c18c89ca971717f071395f8ad8d72f2fd825b097c658333968b12629294f8cafc9c98253d51306333d81a748090109930633334e899a8e2fc7f81ac42e4a512b1ad2e12f2b5fc1d3af720227d6213e55c04f7489014cd0b11d3fa0285c0ca2922528a585bdd3b3917e4dd3e4bca7a6e979d5560cb37079244ea8f0914cc9e9b66ea12e5ee0b92ad2e6d13e24c49a84839b95679041cdd3e8558c264a088a7d0ab1039a553e5f8bf808308ff25294859258488588a7dee194950db251114b873133208fa39a4c39c453e8558cdc14abf0a12966f3d3f9122942952239225ee246028f09580962ab09727d6210a32ac4f7a290b085a2e8335cf4419371c4febf0718cbdd4a0914c53f0b0fe1fe8e245318593d4c6671707199c752a3dca3c5c80855ac52f99945244a57bc1c12a9f2fd222fd4b0b92a765abd0c79282498f0b9e8468fac707f8198f3d5889f5e82ca9ca8cbe37942ab262a2942a7133929514ce3a495074668abd05e89f31d7f2585a32f70f75286194b3d538932322647111b398e88d92a957f034e8c723aa724ea304e9dd4627aa293b197ba7c4f6328888c9433d1466381ad3a938c9431d938bf0bf8ca74c717e63c7606a56086d1fcc714226ec32357ea323a8190a0da4f86d64cf495c754211d9b99435a168f31d1aa72228190a1270328e521b493a4a94cf43fc749ba462165745398a728c88a7c9ea3a25f5d4f4da9363ac424d2a1e4c728d4212738a7a93444fa2849291e934451a2c491a228d14249d2549a233d36aac499361fc8e87992a3d4212342d143f888c950b374f9250924bca2ad23252399a3e4a7955af612c5)
(br 128
(br 94
(k 9 14 0x16a60844ad4c14a8ff2449d09b8fa32c11194d9194fad5ee3050749c42a0e60c5c559372ad3f238489522483a441124abfd3ec111219532648c35ca742ad120f69b27d82b590cd42c572282952fcf7488236975cafc99825cd611a973bccd7248d0748ce53a12e83c6425d078c9074c99225d729d119489624c848aac4e962975c9b6422341fe97589b41ec974f8951ad5691123236974f89325c7f91b91a7d62858483d9624fd641ee462ae0e9108d3596283c256b251725f80cb554ca764220e7f055a34d65f92a49562978481cc494f932956091920e25583095ac745a85aa6c9325d624449312ac11f6974f849ac484a5c8c8f78896a608a69833584a7cca10a48a7c4493eb5478c12425fad42d5362152eb1058d25279192e2151260a7e360b29aa322469f4c9543d8b5449329117e90a331d3253a244b513a325092256a22444d046948a544e93f27d6ab109e9b86183a3e9f8449943254747c9295193254bc85572d)
(k 9 15 0x9d22281a3440c1535d4dc45626d1628fa2214e1ed36b181c8c6496240d3a40d1b0709d1ad1b91a0e609125b9562ac54913411079c983290f7548ab44c451a10b4711b42a06b71035f93f1123e13625257519568988cfc4e9115196e445570708d18e89216da47c5597c9f3ea13235888540d1f10946cc747a3f2318f070a2c945f588368be8d1ed461ed8e1ad6e0db452227d55cfd932d20e2549d2349e97e909d58241c46b056e48d075592341d620c293a8c9d2a44ea46184969cd829f25a0a99f9ae22ab0f244552222733d8a327c9526e46b12d8445367b17f0748cc1182b781c742a562163113265a2d4588914693b251035ac74a3a6a64a3a88cb44892d558444933265a8558d34f647d1113f1b15d4e5630311a81c2416a54c7eba0be8d9c83fd0a8d84cd4819522d6a224d0384c74215621ecab2524fd566b17e4fc6e9631def2d91821d7e6488b61aa425abf4c835a3c9d2972d64a8c9688525ac74992d31d46b10b5888a38fa12324b106f3b98e9fd2e5aab83834a128d13a4a91b1d14647d197b847e6a88a8c2168a488d2bf968a7111418eebf06ba5a4e44636a38ea6582c5))
(br 98
(k 9 15 0x15a4888b91746d3e5f42cc4519225a85fc6c8d9450b2314628cb555c1c0cb3717d5a8d8a124c6998b049e8c11253693d60a8483cb45fc0d1b291525a892a566951893284978c7b2c952b55825463d6d42146a949aae0e10e5fa840aaaea850e4a9d45f94627a7395a35831d15251842a342350aa12a57e214a91464957e7bc8c10a8d5f8ad10b9685f42a35ee2367fa148d9ecc45189ba357e7b850c6c851d48da6e8d9eb053e41c236633d11d54a4e56d3ea355c44207298d92b8891196897aac4be4ac724a818929b527292064296540e4aff07fa146d468ff57e7a10a9f26e63afe5b119892931c5598f2b2571d28e9b8bf9489f8d85a9529f5595d10a4995349127037f83da348894253d2f96a1c3c8da9363c96461fe95284c328c95a527f84b4e32b63a4c54cbeab83ac440e4a9ea5a5587956897a8c46a9cab07ba8d0a3cab4be28c8f2ad4b11ef70a7c6c8f5189555839a4c938e6a153cf4da15b2512b47cb646056c952d47a8c21c8f2568ba5e9596aae0ec9024a4a790959ce6e7fa15260f28f11d4d51140c9187b9b9cd1ebf5083ca0e8f5689797e1ccff58cc442c8d3646c1ed222231b093858bf8890b56e6b373fd0b3124a7b892a56f73fd1b1ef3742c8d3e2549ba0e9e836cbc99c1c2549f23929e556bd)
(k 9 13 0xb73049187560a9c25a9560c2c36a4628c7f838a19d4958aa444eb4525a954bac44ba1631dee8e88d9489ea9d0b0f661bde2222281a9d0b648639467b0be8d24c498be4449340cf628c93839fc3fd42538ff4991b2e5464fa1488a06156ff40c4fc46861b47fa15261cc468f6c796a5d63250814453e14288a7cea0a12563a9e8ea9f608ab4484fa5e46a5a8ec8c8e81d5431d4fb054e4b460c444798ec97b88190a1364fc45032e8a11371140cdb4d0bf88883afcff81a3412e3640a0640d0b88a4683c74858c71fc1cd3650afe8e51c5fc44b744863d1c7b8c7a3c96464a4c72ae0f2d58ad42fd4211e75559111fc2566e934f94f4bc9ba7cbf17e26a4de4abf5093e7f9882fe6e4aa7cab0b52157e244b5558911319ba36854fcd512284b724246c9a9cd2a9f6082faac9327c7f0ea4aa66971564d93eb50499331253e852d44ccca979b82fad5572d0b53d8b5255560f642afc1ee6e7f49848cf6b54d84ce6e7fa15231ed3e0fe2ad27374bc9bbfc1250a48cda1fe7390d1c969453c9233691b42ccd2f255882f92a8f29b370ad4b93e41c3053f2ba284dc8dfe09760a844bab41247b4b8612241d92a7560a7e6f3511e2b4aea7c4fac66e2c41d565478ae9b5fe9b10a16eba9f91a0e0f69f088d6cf6b11624f891a7cb1a29cc4bca13aa3c458752c536ff162b94bc95eebd)))))))
(br 123
(br 130
(br 90
(br 94
(k 8 12 0x8cc6c3ea024252a81149318e23f87d86a7c52a464b8671fc612150326e64a5d02a70fe27a06325194ba3c34912938818c881469012847123d3e23c811121a592a553a2c4488917d1622444a04fe19e8b1027f9fd420fe8f927af88b97a04ff5388d2967f0fe854f8891123fbfc53912814bacc406320de97a48b48bf81accc12b90914b192330112eb112780a251e0a74292f190de479032ba261a05790a2425c8592c241fcb18192e42c65fe9b)
(br 100
(k 7 12 0x11121442a2ca588c90d389a51646d2b435193da5c4ec4bc6e224360629a4b9a51608f529844ed02970694590263c0cf6a711f4449ea5e222ff31cf685a141fe170352893c7d11216444f7035388110e40cbc8d9fe4f5025c9a52eb312b2d8d2444710b68fae83d8d240cd48da57194b91147c8b14f3b0cf34cae4e21ac510e4590319818959c495927546367f03f9ee3695c650aa3)
(br 103
(k 8 11 0x13e235466113e47c9c45a4a49c929712725e3618497869a4434a596827caf2dac9724b458c961222d0b24681216b92171ba4a144dcf612f43283274583da7cb324e4ba2e3711094ab288a7cf64ad1b518426568d9fc9ba370b4283f906b328c1753e40a2e4e1ec8b46ca4cac568ff2694b41c652ea11254a6168da5650c1f656a1c640d319236928b14b8ca0d2e2be7f9ec3f8818590b1fe94c64f6a11294689ec652985a956642447b148dc950d071159348fb494963649447902204fb4995c654703)
(br 88
(k 8 13 0x10d0f23890a29501434b73b13e2fd124652e28aa69035f93f1952c6c4644fca54b0b2228184a9435d11a855f88da07113fc40e5250d5151442d3632a50ff63c8d4e48c8ca9442a1aff0fa62a33114f8a1ca5090ff4ae128d1424190d4091f194b9ec54519408a48b68d1f48fa4a93a0493ca494c367624e4b98c1f4fe1547d2951f0314a48cfa9f8d92329440c9c91b1656a311988869284a316e461fe692791113f27c8c34a229fbfcda435252222d8d24f223195289195c529428f93847cbf9195c0f6449fcbf8889fca54b0d10e2b87f3dbfc1f489294b68f818bf2530d11a40e1aff23d2e9b)
(k 9 18 0x20e609bc9a86149eb25d24e13679464c28d98e52c41c9e525cc8cff2043783c9835948cae1bd23249291171903fb05366125dfe408a31ac8b5c91909249d23290af5911a3098aff12e308b393a0422e325664eb92dc7c3098a41e52304974950dac883ca66a484c1106977f92524ea8851a352726ebb29486461828d2e448c9b1023e9eeba611079aab32717240921545fe978f85d18e25e1b3523663c8e5a6927a1bd23174819381751e465fe7b26cc2a10ea1845d21a759087f23486a6e024f47fc950d3482ed653511a4dc8c8118e2cd238d9a6920b6813fc7f902c105d3fc9a2fc815644d906ff3ad3507166958f65240be8d1f507578d91b4dc8e320ea9ea048c91a4667aff84a148fa46ad91f48d361ee768d860a0c6b46c21a6960a6c2a8fa0fe4dd74d27b308459049b137591f4ac9a448e37192470942820d378cc6d092124a5093883ec6e32492e52e26d1b166a793c4425a9da3f51909021170d6390d23c42c04215033d91b114484940481c940de3f92f3b349421ec8d81826cc24bc7ea225a9752c29cf703a189b2cca79389b4b4a108f5fc0e166d13f52d1128652e17039284bced4b42c55d5352e170386a0c0a330a344ecd27fae93b4ba4e4b617079488329a9791f4453f270c1948a724e6b22e228d2d28190d536430b5c96722c61404755441aca720c9b97cf414f5349c4d986ba30441d5c7b29c60d467aa112b51842a9d1627c184a7aebfc53c353607129d4d4f4daff2570d26e9ec6cf71f049246614f91626e493da4e26e3ad3420d4794a6b5d17253861a2cf6371128ea1a8a17cc7a68ea28f5d2fe3e91b459482ce362cd4b3593645a3491982a289b23ca7b4abe3fc8f419ec2fd8229c831bcbf23ed30b9ec0e32a5)))))
(br 96
(br 94
(k 8 13 0xf91f284a34a51fea112a808a161a5c4bd274ed4b35a162250120359464998d8611fc4cc6c80c34309ccf625c8cd2c90a128cbfc8c850cdc712565621337859cd269f093cad261e49723695a1673908891fe933691b0ca25d027b0a14fa56733fa9c2175b4dd3e2b32124f45538892454227c498ff4f96d1a1018dc9c853f85b2a290a8a4d52b7f9ac4c87f5388980c6d2eb309e679fe2365b1192dbfc24d227c9cd3e0fe09a9f39cdd421ff1f0ff374047fa8a8d9841fd018dc9c869ff030c22694e4a95180937515f2733791f434234812268a1fc912264337254a74052e9b)
(br 86
(k 8 13 0x25c1f26f8190a3f92e9b07f938af97e061fd2ea3136137273f88da57275188d26c8d93711284e6075a2c7c8d2867f4b8f94241a4feb32423f8b69b42a7c889114b91123625e6ea14d89712ea110f0351b3c8c84dc7eb2465fe26e2221c9b5088190a9110a9f2168713ea19fc81a6cde13794a325cdd48cd7c94a330746b0c24e95be59e07ca1434d2e6e4a9fd3e07f36cdd425d54510348a1a7f9674ac5fa28a39bc6439a6e5461af912b073aba7c579bc242dae51a2423f91a8cbfc959cc514e22565b46ae52e93)
(k 9 14 0x424a32e4519861fc511363fa053e12351c9d0b4c863a9c8daba93a8c85ae44fc24bb3d021729424f937b0d4e24e99519b440c8751852d0386a9c63a3640e1aa34c8399473d11248c353ec518e1fc9120c63a1632215721fc83146b90a114e49a1632c7136136f94642154b8cb1cb9af8bf12e1ed0b5fa0451ae48c89385b1d322fc0f7039b8b685a05064d9e898a56c70bf31d0a18e9bc2e071917e0bf9ba6ca70f95a606834089328442d26bf63cf48f832a66427c829e3e9b137272570b948a31039b9032157e50a6c42d8e932968592f2fe36838cd74da2e442a9cc3101368c281a6c26cda818b942a4c5187f42d260767f0c28140c854dafc8fa6a2366b20649cae3257cf94da5c4ee22485294452e2e50a232949ec48aa29893b90a530b81a0e1aa5073499374d91110b39851676972461d45f8cd2cb6935c849937571075123e49d14c70c74986d4d903419a4819262068324cbe1264dc7c419363fd2703a89420e250a4d8f1908394a8a26ea2a6d022d247ea2a2a6c42a4e1a2321c66e9363be409f2da0cd610ac70be7ca765b49ae54a1b42a2ff81a4435a5c888977f8ff256a5a4c8dc453e5b0bf4c926c70ff24d114f9427f599294651b13d8f86327e375111f9dd145b5519491f7ca1246c50cae335d09f9193f27e3e27ca18d8a1959cc167513e63e888809ad2b206769719e4de564dc3f93f299d8692033b286372710d47cbe15c4de327ca957e4351b67c0d468d)))
(br 99
(k 8 15 0x11a2b6334b23246a4c91901546364ad1b8ca144684686b5fa94ad8cc0c326164698a4a40d68d56d4452c2cc52792b18b2342ce617eafa345689ea526f528935fc2c4cb160640c1cd03569662067f17d621254c64649ac48da46ada8a3424d624c4989cd0356c2c4594e2473158b14f20b191d2491962f9222649f248e033502c6924c5f28d91899246b1294c98dd4417eb34c4f99e83c93264cc4f9268f9325630b42cb48588c8bf85c0d4a40c3fa841621ed33038c903859e55a4ec52c6c9d95a40532405933516629b57528c92c458a9657190c92965e2b4a52d864ab453972a5378b35fc2d0b2112a162c505764a93445628d2b4c20a104b235632d9bc2c2e4b14695a2c58b2b399194dc1ec932ce6f0b0ad0da3d9668d0f6c558cae0709)
(k 9 14 0xbf3248698623e81c657ea52b45290a33e06499862150324d7e8d16612688ac51a324b126288a34237234694748cd264d446492b58c9d5a1a47d21b311864cd648dc8c3490d98b258a24ea510352acc4ba06529363e49946afc61ab40e693cd5233493249c9bc0d4a46d0d64b15223e43e5119ba1a33ca496c4ca92978db0c88a3656495be61ab315152861226b223669a482bc6d32bf2564d527479018db250b2d1661923ea1a851b57e5c96221a47a143291e86b249719249c9b0cb190ee1fd06c936ac426d2ec304d1f48f12b8cc350a26c42a5a5dd538f89b9d9ec4a536c336afc4acb18cae54a0c2c911f95ac43c90a2c656cf0875893e678b14b9c4588f24b93749c8da56971e48d91b0d32b9ba15927f18614a970967958a6d5b211110bf4698b23ad8c32c4b91373fa4e30ccf4dab46197e40d6b26d6294a348191112358c0e6ec59288548ca9973270bf9bc0e3226a8cafcb1057652a15f925215628d12725d9e27b27465922ae81c652758ab41cc39a4ea1163039bb165709))))
(br 134
(br 90
(br 94
(k 7 11 0x42884cd6969f29613e8552ebea7040a349690795cd61264a3297232a588d4b8a5d7ca52321a51a9753a2c858544fe893d8854594b22c849378c9ed3a06b4292d4be975f5388da14465099ad2d3e2144f8d27f19284a3410a759b94f194bacc57c574482b8d3590e253c64a3c250a2b22bf2d8894707fafc46828928f090f660c660602d1a54e80a243d9474d65b094652e9b)
(br 100
(k 8 11 0xa725c54a8d21116599461c4ad2ccc21c48d4b8b09245492e7112ead34cb457c45aa5661c4ad10e45aa5460d6458f75f0a0924e256cd4569215169b194bc7c14a7b538419ec8d5193b1671f23699c644794f0bae8b30a59da8c8b5493514151cec319671b22c8c8e23e91e7b4bc441ed2e42c8b26ea0843cdd2ba6a16629ed4e1227b282a923295a5a5b6528d19f0b5992d08b43867d051aa907f13a5fa687120d9f1908cd34f65154d46b154703)
(br 88
(k 8 13 0x12e7128e1c52952cb425eb20a990cedfe1535925b1952a144a676296362b2a0b3e17030a525d524663625aaea94a719e52a7e1711222565294657e4a462c7d2d1194258a8512d4dcd29498a4de33114f91111940e234d25221632a55391f4b48d25a88c652e7b033d5262a33594288512e67a7f5996854d051911ea6a7e495414659f598190910942d448fa0719409292424eea24a65aa911f40e9b195286792d5054d26ecf8daa51988a8c51e7e47e9a4a51f24a94cb54a47cac9254a54b2d4b93f11e9727e0ff37a688f4bd1c9f8714bbfc496b2a6a96062062bb4d349ec4dd2d81a2430a068c841d7552a52822a6be8ca5e229b)
(k 9 13 0x41cb30f6970c25492f1f25a8f90a15b2d9493b0695690942cb48c9531f9a93b1294658216d671f7fa345451942e52505290c13092f198f8538e262c650942a046090a549194b860c2c60c6c8da16b30754ba2efe0d2c128c8da16b327e9b9829b308464f255216236758c9f44dd2d8591b8c98a693dc4425c8540d020b92a682146a9546533b0de2166b2d25a1eca925ca3a0c0d1a102464693da8c349193da5c186166291b4ce322a4b926e99c64ea2661ec839d92d9bc2d1925ac534a7e22cf26ea5a4256497ca41c525ac9334bd35949a65a464389195195f183193d9592a3294d9841163d937519484d8f74d252c18ca5c496b2a68a309f3fa6c8b34aa63e2e52123e26c20e5ea925b0b90d649681fe6f514f47512ba88eb1fa6885cdd2b4bd2d0b326e6e539731facc650a25629c3da169d0f6759bc64548a69a49590aa69ee324b52185d640e260a347b4d87b2ba969c4c18c89ba96a6a3c20d82bf13b41b3e1729819691132d09b21503449735f2769b9572cc9b31e5aa910640ca99b89dab2692aab4ab2892a65b0b23e4d453cb6360eb1b4b4184249eceb459b93d0eb4599c6622a5))))
(br 100
(k 9 16 0x10b2127551535049d143d8d72d25a49ce4129469866b1ee324853985c0d22a51098ca6a0fe612569703b20c653fc0c9c84babf399a85fc0e3291528b12b44e6628d0739682fd160611a4ecf6bf9ca445895a4692b81c258aa309398a729684cd1445ce63e2fcbd4b50926428d7e5e94f39024cbeada583da12bd2b52e106bf2f48fa9e727f9a85399448a124c9d41dc9359c8b9ca942b45ea9cca17aa73a8490f661a64a391b4ae9a45ce54a7f17e5694e41cf98f8ff2e451afd07172cf272a5818a75e956321265397b3919e750f933d5a9ccd424cc214e6152c999695915d4cc86062068330c8197a8b08f5fa4e72a5859030b643ab42730341afc4ec77969398f88c8c31ee734d4ee06a308487f9c8308ab3915f9c9268a7b5e9391ff3126e4651f9cd3606a762a748399e33d264247724cea24e6a2348b212932133510e1fc8725d66212899dd164250b1a526755680db371c4fe3bacc46d2b4ecfe3ba8c888b142e06830ee8b11a4ad6285a4c22d3b808930de8b8983f90eb324c8b9b83f9fe42d3b5fc0d1124d072112134845cde3e20c95a17374988da6657e767123249a0e235d1063b8b130cb32169325e8da16832483ba8c8991e93146839d8830eec345cb54a40c217390da34cb54abf12d1b50643b0c96847a94cf8d88f21e5650539106438349b51f2d9da8c3498667a2d8aa9)
(br 95
(br 98
(k 8 10 0x830892724465a7b42a7ca504091a3fcdd364450309181c6506c10e60bd40e3296a6c9691981a0d4a9d10a4489aa64bea3296a95060fecf0da1fd9eb123296a940e69f9b94d0ce39cde6627f373fc4536a91392a53e0d29f4284ecba9d7c939214f92de9c90b3507b9c98311468a9272853e41dd520d32d0f73942cd49b846cf7379c9520f73760c453244488ce43fc0c41aa441c644e559444c28193754cb54aa3)
(k 9 14 0x7cc9424c6b28e827ccec609327c8594d69912b2fac50a47c2c50659c0c933ac642972518f4146820c6ba0c9449497654c8b320c33e36730ea20e4a4b58aa424df208d50606498f996c95629b1f26787c81fcbb5958c965a16641b3c24b5959a6459ac6062e459906991064b566b142842a640f92f75996cc64a17d0ab1182b949c2c4ec7f26d024c895a4c9ca128546884a964aeae930f930c7c4c85d265f32d598989873b1d43f8b363a6553351662d2991222ace41668d95c266a4ad372e6320feb317293858753e47cc04848617cc9536bd2524b5368c93912e24e7281c65222349cd544da6a1fc9baccb430c248767b27e362ca1b6a34d95c650a119498a59ee5a06b94a350b81a4496a6a554446721dd3daccb6161733946895a8c8da56b305f59cdc49ae632856384e65af91f24ed2d085418f949d2c9dd7e728d094b0e722f6d2252afa6b393e51a4e529494f996a6c468c7aa9555e93718f558193351e4211248533591779dca420e720c34706d245074b92be65b0b2164b63610aa30fe9395895a169308190a7f2facc3a9f29b9b8935c826c90c6eae8523626616249f32d2364e499c849185c0d07194e92b169348f64adf27f094c0d0649c2c2730b9ba6c1b5334d50b041d2c4dcdcdb5194827a0d722aaa5cec49cac3697226e6f1f7ca3407b88c6d2b5194b0d70b1323690b3e66e2147d5ccad262ca444f64d3e5362169307f8dc448d84293a36db49185c0d07196083692c6b06d9286312d858d65d18631a14feb31254852d3587f11a4f9ae361a49f95a8c446368589ba3492a53559d896a433b10311a28a169a9ac6c8189142c2efa8310a40d114196951e6e0fe4d21481a0e3204d174fe42c048306daca232596a6d52a5))
(br 140
(k 9 16 0x10a2454ac30a530a060be3f9633729d0ab3262679f28894a10b354454ec509196858cb50a0f67cab4458f67ca9d8a1f294a9b51184958b181a6a46e2339145544f942a0640c8596a454ac7097d2c852656633cbd11b4acb626a4997c9fa5acc4d9863e566a538842a069b19e52936b11f267af427c429fcca27ce225a5b28abd2121c68a9ca4c852face6e14a61966851865994b031667caf54e28f45037a2e0e7c96685272a52963894a31d0a935ca7423c35926b9528b96794b29c2951b0ecfe1fd173759aa451936af8de28cb32d89307f5e926b3a58a2af45ecd424d3e8513e5193625351499f2a538816d5a9f1038da56a314a27c4294aa2cad5a9305e97d3a2f4fe0b65f49acc628a5316a2515f29b9b852a7cb304296d4a935cb04136a76188d20452df29f11fa2aca99598b326d6205b46a15721f2c10da4c8f960888d15633729cb95689b0fa3894e10b3716d3886753ccd36c30ee47d033885b1ec57e067ca6e6e26c9353b0428e364591b359032148fa8c999329395ae54a214990991325f59937370979f2a59994529532a72e459a562b42dacc99a6e6e52c5291b4ae8a9913649ccd4ec15ea5c328c130e6a3a8b12d858966651d526304c32ca272b33066a9925ea3ab27f94d8d8b385ac4a2885accb196be50a0cf5c96660a640feb326ceab18191b2e4b11395998625d262430b13f1b0927cb0c46c931beaeb94291b19f0b2e49cac6069d088cde16139a6a234f8d91b22c4f979fe444935c87f44586a913e07f4fd2c4fc2d260cf27e670b09f2fc6e2229c5f33e06c15289910a23c9f8dac47c94a9d044662b129636a3206889464f82f99f0352b0442a22445820d2992b24dd39a6c0d1152aa58a83)
(k 7 10 0x4ca748d2944a51a26df288842a228d14e999a82584945936a903fa666a549292a4f94da754ac310a469365489312525aa49b4e8850f94da74418419248f1c536a952ac40f94264a88d7d1a1228d1329ca127f9a852c048fa5eafa9d36bd)))))
(br 124
(k 9 15 0x4da4ea310385b1c5198f234640aa7913709588b30dec3166974e91916252c2c3c90a488731e448cf68558a358f2d046a4f0712249d4b1f42c32853d150a17e9952c6451d2214e4d9bd47a2857cb6b315f84a6e4628e61a443f86f11e498dea3cdd234dc254212c3684b99a47092e44b612529fc8c899cb499c8e129b4b913424899c48d28a4b6571907f598711fd270b119529032173948a8a11b5f1b6129b5fc953abd22291992223254d44793f230c327e6e46afc4295a49d112167ac98492324627d7f0963852c94819425ec8c9ab2485a2612b51c7e6a1025e94a5b1fcc723e81a8e4abf0bd898958bf5286f53c0c92af6334524a9a84daf646284bd5f8bd17b134d593094e84453f090a3898a327e13350a331d4a2028d13988cf53f2310663a9627c4e98ea59e88da2c648f81ec9b9ba9632030a358e234e6a323e9d9aafd82c5)
(br 128
(br 98
(k 8 13 0x27423e5ec65094e9828d04250a8d51851a35825485ec8c4dc7d3abf08fd15094eb24214c146a2267992b5109518a693a46c0cbd8c8206914251aa30daa913240d4a5ea757e10946ac56b2519e11ea92754a48ca50914257a4654a9d468214699aa228d137429354e89bb3d52992f4368919ed8eb118e4e88da8c9b11e4ea368354a957e5051110a91a22b15a88f22cb50819ed4e132a561a7422d3b47899294919ed3a48c46b3ca58da8d932d)
(k 9 15 0x8d294b10a52c53a4d4a92bb292e51b1f1024246f205235051a4a446543949ed4a274a0a349da82a313a14b294251a7b14a4fe469b58c0c3d93e1fe9b5894a27ca59e8a509f3c8b1184599e6334514e2cebab946c444a48389167c650919ea94f885123214f254d052914142b3c26c7b47c451a2a40f68f3091231d53111032a4ba13f3b3886120693a24a988ca54a4a452aa4919299d96c9199e52c6c23d528da8c21453c0c84a5e868c9ec9392e49c972d92529492c8e0640d1b0b68f88a6d6231c53e06a711124e9d9d88d29636a3236b311a12f2f5048d2d8cf42a2c28cc20fa8f2752e15c9d31e06429ed932d099464b907b26f4ba68b31ec7fa6e4709928919233920e26e47099a88d12584a6ca59212367f2129b92c644641ee6a992a83fa654a0fe1bd37250fe99cd6132d4b85ca13250b31ad1b92c6452859c650992a6c2328496c554f91a25d8622684d2d66465094dcd57e03dd4cfea514f35648137097fa7c599371908d7f88d4e89d3fc9b8ca5d822329f1193254aa72128ca5c4f99e8b0ae5053ab313a525198da229b23641ccf29d16102a52b29159891295362048b2467b13fa3a4625dfe9b84c94465094f92353824c64c912d9b89da5c252e41c465094bb3d162275142452e3252c7b84a74ff5992323284a7484a32ff4dcd56abd))
(br 94
(k 9 14 0x3251910b4648d26c324be7f13653633454287f42c9b4a8249bc9f1ec26cc33793e324f7391928562cb4678c5918bf32523838931ec1fe5a9728442afcc98983988da592f4d0ba898b348d4f3911341d662672325d4e858ccd45393e8393752d664ac671ec3d87b47d2d9e1ac95b3c7b2cc0de7b278ce9b919234dc7f314a706f45b0cb319e57c6f968478fe37b3e6e91a6d42116478f66d2e29194b4ae321ac7b22ebf4548445ccc9aa56358f67f0f69a85b0a26d16246cce4648d2b4bd33267478c86f96a6d2e18a59cac4cd35a5a56598fe629ad0b12e42c39ccd2b679662c6469b5fc94329fe26e6e4dcff2269d1d51a0b63facc9b0ea3286b28a7c2067a0f6a726d3a1669597ca73aa5e3225d1329d2309b8cbfc1fe961843293a972d8c30c23aa7ce73750b0452d3e27481215035388f2742c5024793b250a740875478554ecd52e4dd4b2966b29c9387f9a453a06322051a974589748c4292f3712e0ea3fa5ca7408c14ed2c4b93e1ed3b2d0974089f7f8a59ed3b25599234b45352e4e8977fc6491923274d604b164ea58a3c378f69d4bc9536b5)
(k 9 13 0x1fec350ca41532394a3428c85b1d424bc4440d2d63894a8c85b1d424644ae6e1ec9b4ecb52eb108592e42cf7371372388885c0c458f685c459e2350b28c236221469d2dea1a36067b2228192e9b5887b252639072529bb3c7b2ea7c4ea5231e222752967a3428ca74798e25c5191942cf7034eb242752e8586788547d1d4614e47c0c48cc94468651cc98ca5cf60f7250714ea5d36b196ad428cb51fe3fe4757428c730426d3a5198ebf508ad30c5a8a356b3e5a18291ab52d0a39ea5abf25ab51fe28e6e28ca95f89f5ab3c28e6e5fb0c2fd4641d6a609868d88811b119ba8cb511a41891c0cf6c70bec457e11b454dd4628e91a228f5a810316e4a8d91a227b63cb56222c4591f2d206b50f68197e44c1ee6aa140c36a0e3dcb5869d03d93795a157e4dd5a4e91349d2b26e854467a26267a2c48d3a7b11e1b47b5f89acdd9f2b96a8d92c5))))))
(br 99
(br 132
(br 98
(k 9 15 0xe4569a45a944891463492650b04508b514242cfb146898e28b96b051b290c1348bf498bf1165d2b41fc73959f641916c150c745f88b50be4378ba7f926918ad2d4f608b2ea84ad7c9294c53559412bb797e46d2bacd5cbb3d05d9e91a26f2b42e4e9309393bd411a9348ce611a8b93cb583051056097e44845b054213351afc24c308fb39ccd46c1468fb1054f4a360a3493a855a07523516c112a7b5a91328cbf54c44839424e512288d21a56a144891ecc21b4ad2d4a93d456a8441c891ee729396a2fcff36a36521753925b3f0ad50926184bf4685d2b4d32324a4a8bf49a5b078e94724f3125a2b45d50cfc1a65a7a9ec9694249a4e49e624b41cd272e9fea111a93a4e7e6d8281851236cfc2a4d32d1339ba4683c741d516ad13d9f9057f89390544ce73f5a91327f3d2df051332633d39afcc28d88849a22a30bf49830cf4bf88a3488ab45fa6e4e5277aa74439253c9f68297e4449ccbc49afd4656a85f2ab095c44e6446721e488afc16e227aa06b5479232d4952468d538bf2229cad53e4b47aa067b1ea565119ba328285fc0d1191c6c3d4ba4b622fb418479070528e8890391a3444a460b61da3e56a1096d1c5d14796ce5119f8894fbed4620b471745fa0a2a64b2303ca36ba54bfca3a462d89527e918f28d16e4b2d08d388baf517e2b64620c892e8569cdfea11421b50e0db3f4b491a0f1d4a854c752d4493f09e8e67e7f9b420a9ebfcda6146c455602eafe728906b5f85fce52555c1c5f956414bf85be448d05818bf399ec4b50549d563f92325691c15fe17492925969c442cee15c4b468859ee7b390829c65685c0d7e6d03fcdb2555aa526b1)
(br 122
(k 9 13 0x7d23617051f6a910b498f94eafc3ed0242e0a29e22b514e969f68284a65a82a9d1a2344d51b2d252fb4eb0c2fd1a5485fc1c4ba4e4bc9f5492f2fd1b29133388a393be53a0e32707ccb65e82a354e4d4a9808953e4449f21125d9e92782a7c7c84e53af99692782cbc3e53abf85aac559424a95228cb32fd1a126ab2ce160e2ab0faa913d35ad6022166d1ec54a4e9716642cf6b50f6af8a7ca5462ccafce52725e7a42c3da3685cdc1aeb685cb65e8d53b242ea5a5488925c4492eab28623e1623e061c52e7b5a90720e7c9c420d379396a54d34fa0f99b840a8f297da5a710f91ecba25cf92167b1766f254e927192a90f6b512b46e8a09664ad6523e65a711079492d4f44de172949df249c2fad69a5d2161ee8e256972067b07385be66e0f74724e0a4ad0b256858f73725e85a5640cf75f64c942fa7e2245597ede1f7434b85596b4d938a323d523ed3342d1b5fc451ab1)
(k 9 15 0xb12fc999635faaa4a8d0758e96264aa5190ea7c89eaacfb2fd1a2a5933502c556a905fca55627ea3c95628d919f62a5928cd9492a32495523e4c99acb411b232371924abf5891916249986a964c0c6192d55828e4b03186558f72d6488d1294f622ab1232ae2249606c9539193ec60a7c59aac5092d5592d2067b25a81be4b364c961611a4ba17110979ba8425e5a859944b52346a334510b5590725d231851a950c981c3428646246575932b11a51e4eab26f0b8887fc64af9fec948e0612e6d0f28d2562349755ccc9387b4b88d49d574708f8188f27ce70b96c9562ad07faad1a4f49ec9c888949bcc981ab424cc24ba4e8184de067b3e449a5cb39ea354e0f6550e26d20640e321f4a3cb64ead093444c2444da3ee4e285030ce56bfc49cda0f66d92a4c95c467a12b92a8c44656819ec40cf77b14649d033c8c240c499c4a336d3c3c9259697e23d2723024ce26d25e567d824ce26d0ad5097d5640c4ae4a933d9ce8e8d5887c966a10e6a38611b4479cd26b113ec116298849a7d829512708f1fe4e399b5425bcb11925593e58c9e5a1fc4dd868f81ab61705202858d25093d0759b92d60c2e222b68d4050b1a413f272269ea350b53c455612f0112e85a74a707b2350b4f54f1113a1ed4e85c0d92444a111f0323293a223fcbf23e071b11d88a5afb0b625b2742c92aa47fa3622ab12e25c95d1c51c9792d0c92c2e2225c53bfca1a32536168f819ed62b5)))
(br 129
(br 130
(k 8 13 0x17e9108d7fb041fea55a8a560859ad48db067a304529871b237299380df4f618d6304f6a51321bd8664ab44dd4728291d3e5a8da8a9ca39234447cd1cf20ada39fc3fa16a2234ad1927ca164e21a9383fcf2ad8cd1e4225c23e327b5aac43052612149ac4ad21a4890d90a94938a52366e2944690d52cb6beb315f32566b53f8ad21aa50c35690d5287958cb452ad51e14a5a9fc868218a6a548886a9582935fc2c9185fc2c7b528a7a8e9195a7b13191891a3cf6b13c87b5a8a30ff539469908ca3a7cd3d4a23a4651aa57f848cec38cac42d43375fa4d82c5)
(k 9 15 0x46c8ca888d1fe97190d62333b45e52bf17ec113d18664a74a70c92964a0f21e6172547ac65aad0a34e98228c933057ec50a949d4f9689d126c12a57e08796c2c60c7485a364e8c18e87116489969ec4ea5a2fe3613a41d238e90b14b2596a3cf6b107f3d85290eb32bea79ee5ac95a83e51eb12d451962528999831d4b526bf62c044cd0a3fc20f3b3f9fe85588a31feb16282b4a92ca8ec653a9915f9688cd1c4648c92cff5f0b2cee32ff4eac4588c308f96ac5520f661a7435a9c4e9520e35f3f854d45feb18ca952e42c791725692d4654e628274a692ea735c654b3d047c653a62a8c1068514ec514ea58c84ea95072be0975154c8c98a468394b2d47841a74a8cac12549d453b237fac51a15f37c2c21ca78c847d7e167b12e529fe0d68dd1d0728e83a166289daf9ed1eb15a89cac412eb15a9290839dccd3b19080d2c4e96a52c844dc4ae5b5f52ac4fe13ab17faa40f2b3afc2d923044984951ac9358a926e7f87fcecd624e568d94a7454c044dd26528a52d6320a58c86b99a529d2d44996612cb31ac8552d451a4043a90a5aa0d52b10572954608d4e982a50f2b149b14528a8a950e09196a943787f1bd4a14c64996629d14ac149c2d7f0d086d1d6229449a8e12a534f94292c86a94feb1af8a911f0b18242d8629d0b3165aa52423147cc2c4e90a7f96ac54213a53c840ff394e8a921680a527f96acc57cff4b852929a6a0e8f3fcf6b15a811a9d94a4c475530123a8d87ca74c149b141fe5a2729d305270b0ff4b846a75f20f9969e45450b949f29d4988d42c96aa566b15f835a52a72622fe52869295a8468faa92d48ba36852fe5ab111b96c0425457e5ab13f8935fc2d92f5))
(br 144
(br 122
(k 8 10 0x14e80b0488ad494a22a90952854e4e8fb54b0c2d49d38821a713aca51154aac2fcb546e0225cb5538a740444901ac8b52ac7dc1e529d3888916a82a9c2fcd30117e2fd3a1c480d0c45c9d6b293f8ab0ab9693717e559c53b2908dcb51d5f96a4752d55c0552a510a1c4853e825a5c4bca53a295010bf3d9567dc1c8ec46863ec3e9e49f956b52529d938a521a4f9feab28e52a22215febf11146d2e8389755ad40caa352a2227486ccc857fbed52b1)
(k 9 16 0x2fcfb17e246c14ba4c3052e2acfb545532d08925ca921492ac485a5e42d3542b265ab5024d7e7da75622b27fac56a2641eeb69da572912996afc16285448d2b552823a599567724d321f68524d2d5887724d929d19225a88a5cab58ad44b55630d924b44b55664a4e5211b38cb496becbf2d424e664cebec958864a4c64a532d80a9552214b2a4ca53244ed0a6494aa713a4cd474b47fa4683a563fdf765038d94b94eced0a1c43f89738a748d8b95fa154a03dd1e9a52ced6ab18c8bf163470755fa4c22cab3b85964a5cc1d26c92222c5115589d22c54a0e8f64ab4328a90a996cbd564cc9d90a96cbc195199d92596a23475f92d24c22cab3b9269d0ee3f91e23d26a964a94588c14b44b547aca154a6485595f2fd4b4788ad6170d023b0d60a6a93a95261f4ad1424991b4288da156b1904967695956ada3c9d6249c24ec149846cd27f3065aa52d4318fe0d2a51fc45a4c2fac4fa868326367f96a160225b311422acf296c1c1cd4249cb949b041f68393f4b9685fcec938688b14f2d28423a6f93a4d82a5050a94fe1847349cf2284a524e9f60ab45287322c60853a2d4a295673b348b350ad42d4ad28eb13d85d30c9924d820df5f19237cbcbf5988ca929f08b3e8c996ad45c93215f3497229d326f2fe8f0d5289f26459b244f8751fd661d516a5192b124ea5aae9383a161705))
(br 122
(k 9 12 0xa554c753517e9687f235272a5f7292521532f64a227f85ab24969275aca60aa713a296429ec975a88510a4bad4aca529d3f9314a5054464e4a464a8f0d2528ebfc9b88da3a531154ac48294a20ab564882ad44146b5aa945aac4ab13f4bcb15ab264e0eaab17e5aa5ab114d4757e5a92f2d4ab2a2bf96a94a692f96b2553010a911160a8df611141b047b5f8c1828fb1830509f9c9524e49cb04f6bf528850f6b52a5622349892925e5fce54a9d2d444aa556c51625a85254ab53060a2a43d986a52cd92558b52ac2ad2a2ad63370852d54a60c153e4dc535624e49cd649c952526972952ad49c8a94e66e0bab10712a4dea596aac1667921692167495a983050559166f16a54a3d4a9884b522469ec46901429bd66c99785a95218b379ca9414b2d4165e1e4854e4a99ba7c4893a2449d9c83ba9552ab0a5325224e8524a95296264cb464ce68e11b4903ba95230197acd7f0b)
(br 130
(k 8 14 0x13b8ca1442c04295294890a42c858fea5808c92165450ba59019392e6912742d5a5451a790a5266a280a154e42d27097d26468d2a212ba3a032742ed22952342e922032742d92855887913e2c4ab3cc8ca5a4ea562cb446452ac501316222c54242c59ad2a88c2a74b45891659a86962ac53c8c27d4e29d56a50a14bd4eb39384a4c996cbcff0444f7195f92796ac488c052e0b38ca94a499229c3dd254a2fd670b07b4b83f9eca4c2d4a07b52a9c7f4fc04369194b84f94f1942cf6b142ad49aa4e14242a7c992963214319142899f696c9e522fd1985820d0a9f2642667a266a242d1649e2229c4c9fe5aa580846a8c53cfe8b1064584f49d46992ba14a69968a7888888ba8350a7d8ac1)
(k 9 15 0x4b52e4697e50b048885597f5196aa4ad058c9c5594aa988891ac4a7a5ec912e9395222d1142a965ab514e518304963da8d7e1332d28460953114f88510ab52a45a90a7b25a54a8d621392a546bf2854a4444be4652cb556c526a264a5326322332f099294c98ccf54e28f190b52fd4b51588a580858ad61611991a34ab060a0e327d95628ea32ad7e9904f91ea991ac4a56284e51a54afc4c94b193241469ea6497a9632648b534a9c428851ed6a0a5a8a72850a542ad632232a50a58cd1d52b127254842a9c4c891aa562838c84793eb15a899152b12941dd4aa32a22c68e7b5fb14978a52c56a6489f2941ee6eb35fc2e762a4a74050b246c50bf4bd3a224bf8593962cd4217251234690b5fa153a2169d9a8ab2fc5197f231465fcd58a9922631462ce5019790b5f9192a45a83fcdd7f0b1565fb16b2a515ba38c518aa99194a2957b465512622a64652b145a97f0bacac42d4a5808a72c6329a8a914b2f2fe16c996816a2d50b4f8ccf42fc8f27c5fa5ca55a8a507f23d4b4754ac42736752c045a9620f6852a4b50acaa43da154b475fc2c4c88d2fd4a5a8a317e9914e808bf99a169f42852afc588694fa0c27d06ab54b16230d))))))
(br 129
(br 90
(br 130
(br 103
(k 8 13 0x4a50992cfd2727e939ac49494cf64f0b1294aeae0ff95c2425260bfcb995860bfcb98fd0c30656525598dc652e7b14a43435ae54e0f69149c8d2d892a52812949487b7fa84feb32524a67e4949fb148cd2cd64352547cf642493a7e49cf28c88d516128f07f3167f2928e53d475065a23489608b73167f0d9594747c95a4b2708f5888f97cac99288a54f624b0946b143e8b14792546c6636a325250e4a4f5251454a4b9b2c664e2528d1bc8c91a978f83161294c969649c11aa32db141f4a2a36525cc9752e7b198d8ff434b908123e925c93d524b9af96c7f85d2951e5c894c944091f492e4b74b12a6f094c645ca369297958a5252a129e168b)
(k 9 15 0x14952acc0bea593a8c458576494a9b03797e734d84ad051d45adc4250246509478c14245998319a7909237197f829a59a34b49ee3660c654a22c45a3c8ca3684bfd6e102a507b22d4a8f0a53063226ca5a2d6e424c1a1bfe520c12de8230653270973053625cf64dc9745d0c25d162cc37a94978d84d916b760c663ea71661748123d4e29c1fd3653acd9210d4dd345fb056e17eb914e9b9373a82fe376914ec19ec645993d8f91e25b375fca42367f2dc45a9cbf4097246c8b4b51f4952c2c476528c88d8485b03ca127346a8c468a29b918b4a129b11aa344846e7b09106204ff53c64858758e88b1cc5b28d1b29608a7112212969fcf69b08dc7c46e925a6533f4242f9093fa3f2d3da8d92c514e1fca72fd1223216c7f9492d85afc8d87fca4b6b7528bf4b94721296d3c1e4a2c6509a3a9e8f0fe4652f1f286ff3d892c7c3fca494a3292a3c5148fa486291f4954336da6533f049a490d6485f90d9fa3e49446532d12316dfe16d1e3f894a3c5b92f1f9684b8fc5714a4fd1f39add7f1b0b78f8fe0ff3f7f8a3c8d1e79064a227b3f8b75f9371ecada8f2325d1e4a492cf5ff094d92949c2badcc521a14b6f1f6361cc64c352996897849110c58dd244b47d95a4b092221b50992ca67e7f0c5a4a524961227a9bc9c38d7cc54492d4b94924f294654a8f2469f9413254924f299691916c978dc7d46b1))
(br 122
(br 88
(k 8 14 0xb708d9fd6e890329fe5a485490a92d8ff295f885cb4a5c6c949214a5494f636525291965a5b5ba946294e5b82867eb72d8d64a52d49e16cf0c24090a46e4e3887154a5c3fcc9a18cf2969b9fc3fb154e7b06b266714787d1c4479e49e09eb716e8d23ce611f3711f2303cd366e4fcff47e464f1fcf626e91a5a7116e2de3e3f91f4d4483fc6c2487f0fa358e25b47cb496a754a0c9426be57e3e4a5217f9ec2fc924793a46c9d7f9c52e9b1254ed365ba4e1ac408a71ae46892be97093abf2d35a951e1026491b5ba244dd8a05d496b33daf9ec40992971298d93a4052996a94fe11b5ba2416d6ea518a7b24eafa5e3e4a50d23a869e49d05bd1647092124ed2b5b94d4a58a93cb59ea3)
(k 9 16 0x44a8c44817e5aa4a8d8a3054e22c47d4e80a8d031d0106389b48d97e52a3628a35389b11b8fa8d128d2b24b496ade52485fe1548b2750b2823da173924e85c250203dd2c8b7fce41e51e27b0d3fed20f296a25011465fa7673410972174b4392a5f835c8c9dc9c52cb652d16b751ca51acf21a21acf17f0b9c92110b8dd242fe165390d3fd9e3fc51b3cbf24e5f4ece63a16ea71369d23acf090a753d3da3b0110e46d2d2757f0bac88d1ed0b22c5187f5fc6c1369d10ba5a2d0e33d4642d7f3911d8d8a19ed3b210a3a9a3a468f622c4ea6cba38a7248467afe862a6a39391f1ac4191b3f8d6bf85cb652a50a73c90d4493d808b733c7908b4d88f9fe9b2dd82899090b48c2759e7f880a6cd72114e678aca467fa6c45add129510b4e94e7913646e02234b7678a585afe722344de7aa708d92a7b0133c496965fc2e12bd03db1467c2d4e1fe94a3ea7404cf4390122415d12b70974d90b3da9ccf4a9292bf1f11a52e5b0112d4490d4a494a3f2d3d9092372d2730d03597e7f2946b145161296846b152794894912b711ac586b3d46c9))
(br 134
(br 88
(k 9 14 0x119529196788da950a29a42a9616bf0cf968cf8488f8d8cf85a9c3691233d4e4b51b17e5665a4e67e5b52adc14a9b9fc97539ec5b94f18b37088a965a84d7c9b9373d93a8d8b784d3441947afc1cbe93b496be3258a1418da0d6f3f3f892d052b4248886b27e579194aa914a83c649ba0e1e4acc2646c54795f464c52de3e1931b15951edb2d11e1ad4f2327e8d91b9196d224a72da8396adc848c910b5996b14276832429cd6cf24e86291a3da0d259687b4ae135f16e2732d1e4a3a5a34a9c719dc659ea31373f83dce53a44492d665a237410c5aca121fe37372229d96f2d11b9b84f24a7f2be8f96e5aa51fe2430907147a3f2dafa5eb63251f28e8fc6484d7c16f398d8a3a223491957cc5ac9ecf251e1337a692506d1ed8b370e246c794e51257cf74105e8793dc4541566be0e359b6cb67e3fcbf0e61acb68f25a9fa324253f6292d0b7a2ab2794268e4f080d7d1e5f9fe8fa5e469b)
(k 9 14 0x8d44aa421cc145a9c3685fb15822348711a4f07380afd129b18a225022364d89b8fa24a72521a4718eb151aa314e117194b88c96f4151846622918895ba8c978e9414fc56cf491c844bafc4855222d4e4bc44ea08348d4e4bcf44bafc4a632a3408a725c8c93d94a82505020b7295056ea3094a04b751afd1acf17e5b91951959465294d8a708b908835f9191172951b3cd227b190618c835afe031110e274c15f91917e67db5472946890947292b280d7cac92d9494f193d88093390c8c80d2c17f394e9334a53d60c663a222429fc9b23ca70a73f91e23c9e29c9cd663f211599b959a79598f99e870accb5363043049da689daccdd06bf85a945396e3fd1f4d841d1e16216b302c88534cf632a706f8f8a7123afc067a9b3590b1164cccf0cf4591d3dcf63219e6947616a73c867a1683274970a58588891e1cd6e8980a6d7ebd2165b8c542d4e232a72dc678cf8c936464f65bd650e42c9babe7f8578fa6c42d3a12ea74dab4538cf45827a2536b7908234a53fa752929e9fc041125f296aca9a7f3d83d9127f1014a67e5f46b1425c809124ed06b31f18a15c9d98a7b276969a6a65144edb469566824e529424a925292c0496a128ca537546b3d46c9))
(br 128
(k 9 17 0x2222369727ea313f91a6d6233c4b9364a897232a326cda28c91a6cbab111b8c90b3690b4085fc2d72a59e85d1ec3fa8c5650991a6c1ed3621cb1136629ed46c919228c278f664a6d6207f13d365997f5985a953a26c84a8c5f41c91a968f9239f891ae44397e91a0b3c28cbf13a9b8a2a0e7f3d94a94274b48479667254db4aa2dc9fc468a4fd1b2754a07b9bca612b114a4b9456782fcfca2a7e84b3ece1735d16667d1509a5b251a2364ea44a52429b9594e85fd66371911b27642c908d26e47095ec943d8479bc8dc8c6797eb7016d472311e6f9c909244ba28d8233cc12fd6f291125fc451a29c449ec5f9944d8bf52d1a50ca5947193d91f2fe17295290b4e485c2488c6484a54a39199bc8425c9d446328589d59884dc54144536bf5e9652942ed0462a327b1652b8a51bd1f33e1612e4d9cc4da74f72114f5388ca348c9ed461254694e4b9cd9f4b6480638da969e67a9c918978884edb4445526552afc468a533d4e7b12e64a46516221fcbf2229191152a3e7625d232964a9b08f2e8c520ea7db6fa0f71119341928294ca4e9fc919124b86b52a3c2d99290b3e76a319e52867c6d4604f0fce68929536b758cb44d94626d7e4b85d4447b28c9b9f86b1eca3838358f64d89b2da3c2b97f1b918872c4a314638d2cafafd212325cb0438a224e854a8ccb2d5283fa54a72168d91b2da944fe36a313b8388716e7e8b236918719f94a60a6d6e2947b2cc8b0a53286b478b749e36a30ca0d6258f73f47972970734692a1cd1e4b92352c90cec7b24f1b518fc10e49d1eb105717e365ba354646c47a36b12352e4ed4b46c9f91653e368f09760ae54a5b679214b42fd3a96983190b79e84eb06b211b4bb0c257b1d)
(k 9 15 0x30460c44cf03dcde7e67ac434a1642c7b1a59e252b74688ca169ea9c24f3d53b3c468cf3da169d5e885a52a72962343f9ed46c5252cf14e2347b51853cad9e9d648bf256cf11e5f99e28e0e491112a8a329a889fccfa389b29b194ba84246839ce56b758cb485923146c1628a742d7a25d4b1fe99c8d623fc6288f316b222dfe0e253a2d6f4b2225bcb523678b13140a2a35475b9185bd142b51f4995b3e0e42c3fd4e3058ab717e5b9fe4ba4683ac45651e0ba38d653a5c9fecf8cc741a50b4758a2fd073fc52d8b3f9489b24ea79fe07ba6cdd4f3fe7aa717e4dcbf59c2d7a11a3da747f9434eca41ed361ed46c5129274ff0b64846a169d254b729c958d64f63694a8c8891b23d6e649fe9b17e26694a3d4623cff09e479ff3327f294dc8c11e6b4a547070fe4fcada163fcdd234d8ff539ec9f9274fd5f4797e16caf9ac9b99a521ec9b7fa5d6225c274975e89727593212965b92b2571d8ca168708d59afc4ea3634902206225943da759248d4b2973f94a8c4b83fa8485a749741891d6d4b4ad530c5a5ca4948a99fa4f1b51ac59f25)))))
(br 96
(br 130
(k 9 18 0x5c9468d06f28536bd146234bd0ce954d916b7051a356e378b726e51a34a55f8b7294ad05d2556e2a30d48937254a536a35fe26c5052114a5ed450d14b294d92946816e528d5bd6c2fd1d5b929485fe952423988dadcdc3896e46ae63e9313646e4e2f48697248a96320de6d7f89b92e46cdf2714a2649b9379e9b57b1909ba526d3792e9b08b2f4f226cdeb78fa9c294b314a295865991b2b50d18652881434ce264e66d53d3cde26e264deb30bd50a6c4586f2af3744adc8683791a919b97293116564919b81ccba8695a910a5338ad399b4dea78f89b20c4dd36b7091a7a9452a4d7f0b03dc7cff5393711124e6e5f098a0dea9bafd461066726e1175726e949b61a6f08d33bfc7f92942d22a713716d022166d2450649afc4350617cca46d0d5fa8d4a42c9326c37a2c47d161cc83508951372563e424797fa35365b14e4a4ff29d264590d4fc37c7c465299bafc4dd1aff4d9b412641afe161ff2913641c644dc251a9110d2b92924c4c9127c8c1a365724d1b375f838ca48dcde3ea35bb1412a9722e3624c8b0f63148d49d6c957f8458e241c6441a4624c8b20e1b29046cc53d2da42b95293f1292e4b69312a21a9350ce21413891a935ca5d5a1123d92667085af5124a9cc8b15a969278ea5c8327a22cae41894cb58a56a442532b25694c66969190b12a7b37929435066d5392727e93a3218b5b8f88d46446b1657290948d28962895cc49893fb6ca495c651b0d12a4251946816eb2889ec84a328d62c6d46cf)
(k 9 15 0x52cf48f99f2109d8489780a5424c976784e9ff195e97e19e80c8cbf4a88c97eb9026eeb3d28e322328fa8d7e9d0a34692e4cc46d5c9328c9d9f29b5f88325c90c8c35a42999262dd1951afd730152c749685b8a529cb79189badca78cbe67a202cf19e7ca8413a9bbe63e0b68346c9d67c65462528d09b9b53650883528934e96d4dc8ca7546f9032ca51b52a12264a526c931373491aa388cb433d3a0b69d499364066623e9da56a5a335d4b40e68d80c6c4c8f9529269d51c757ec517a242a7528b728d8a146c5216a5678b32dca53144e99e628b90b967c654b3d020e32cf5284d906b74658aa34688d2f41e453937215ea149e8cf518ff33e4226ca996890c7c9ea42cf8ca952e2642022644c4ce27a366e9b5b834a24932628ea644460241815d369dade6e8d51b144e98a6788d2324cd1a9d0d699b148c91acf2324a448b166f0b4188c92d94a74408b6a626742d06c54d8c506d8cc744ba3443a5648c2d26a55fc3446e0226e8dc067e14a9b23aa98f8a97f99e14667be4bd10b37a3f1b242ff12152837c2c42d3b1f7c89523f215ecdd42314cf062cdd6ef916e4053626646d471d6284f85a64519314848dcb50d34931434accb61631462c6d0d126ff18a9c8aba0d529d8e937048c2e5a9d7ca957ef5))
(br 122
(k 9 14 0x146b70b71fc6f3fe528e94ac32c4146b7469322754a2944994a3f2dc4ea8e4990d5296e7f23d632d1018e94a6281294996d2a51a356e0b6b72cc9712946a42ff58c8c8e90d1fe9d097a5a431d618598832ce16b74689bc3462cb48596661a741fd3a27642274c596c75322351d4b41fd86139a69fe364e4d665047996a221a4de727f8d8564ca7f96c2c8ea1a4767226c32a0c9122e8ea168f96b143f880c84259fd332cc96a6e3a1fe1625c46a429ca5a7f61a754a0cab308d59adc494ca90a944ce422ce5243662ff10d7f9254850d52cdc998469ac4ea6e8a4a53390c8c4b8b759835c847f0d6619373352891a5c9196eb30674191e4b8b73fa94cb2d58afc46cff10b47e6292df45891f5191b42d7f294685197f2911f61851ca51aa724a50e520d61fe368d5fc044a5465fb1446e621cd239492946c46afe12b1a695948cbf23e16652a8c2ce9eb13f97f1b029e36859b4fe2c57e739692347d2d16228cbf62a173114d2958b3917e2c49dafeda26ebf85ca61ac9)
(k 9 15 0x216b7142c3061c454246b3cb10b142d293fa3e2c5fe1feb307394a36a367b24bf40416259946cf91a325fa022a291a5a8d18648d72972a2a29455c8176ab574e89da675113bafd14ca2743f90753d06519965abf52c744748eb0d422c4a314e678cfa59620da529fccf51cb592274649325894b2d1062953651c757e23aa533cb125ac90a53693a19e992c4c913a46c6b594b142d1ea59684e91ea58eafe02c5162568479feb16290b31446c9dab8ca479feb1528b316e59986871865992367a8c10a929fd66678cf918339475110646e8a2cc83a8c652d52ac51a2648d13251b0c7f99e33cff48cea33cff48e4ab1242518cf61867c6467cb562a54b88fa9d012c4cf07fa9ccf2ac9451962650839fc4bc7c3498658bfccf909d412f255888741c976199e9d0cf42c1bd164b89d3fb0e4224c7f33d4646ca6a7419d1b3689b20d3b392365194b1fe9b46ccf452b2678389fe572d58a944d986294935886d294369454b54a7f116cf51b1592106650b920eaa2dc41a66a247ccf4068a7519e405324048358a228512e599519492b162619926b1929b99864a6e3e26ea7ace164acb328d9f252a2968a8a5a6b12b35c8492a6e7f4e841937514b44d9869d998b146c4dc94b98f8a32cb2d46c96cacb96791d2464a51d9f9ac9f85b26eaa9fd3aa886b96ceca69458ec6c94a22275929b8089288cd66a34f1065a49133848d44accb4ff3785a9432499112a551844ac4c90c31bcfea54d899324bea16a541b157f0d))))
(br 96
(br 141
(br 130
(br 98
(k 8 11 0xb5284c29f14e4748d1856e2351117469232a54fa0c4f9324654a2945a9429f93a6c5294e0d252d6a50a9d9e0a58e91a7f11b1f25acf5b94b12252cb63d1018f9097a85d50d744c8a5ab2a534cb42049aab26993ad53e8b0fe9689b0d2a7678aea8488cb48fa5a889114b48fa5a6994a324f4f527b1184ad53e1024b51a9b1224251a9f23e969ea991322e95d4b50946a856e7312d4c96e67894cb53e1948d3d45b92a47d19528f54c91b5d278892dc44a7c84a348ca94c2106a50571965a8ea642f92d6796e1a5112ba340d3114692d132f525b1141a7e4e4b5112342ea229f1ea50a64284f54c92d47d1146adce6a3)
(br 103
(k 7 11 0x12246a7c4690142a6c508ad2a28d8f909203195ea5c5a8b59ea1a2a280c7ca14689bcf453d45015ea2c4f93627c5e91a9b3984051a9b2845aa9c7da6e95458a12ba4b64eb5142ad26a5ba5a2326150a3546571122548d9492949c93a5d4222d270e3512dc44c257b1d153538bf2322157ea50a59ba845696e734d894a349b92aa51199ba84a74588d136469a44696e236324de4f1f4444ae528ca85466d)
(k 9 15 0x30c9697e46adc2565aac92ebd1865b9b41bc4acb64e2f4599465ca352e990c3938b74744c9ecc39b9191028c919869fe9e2444de324669693ad43d52202ea6cb741d5d6a73085379199ba4e475021bc3aa0ce67f4f92726c5ec245097b19978b516a3695b1114a27cb75aa8497cb65228c4f8ae8b05b9cd3e2f4b70909e6b25ca329f45cdc599861ed3230cbd264b7399bc3d9865e83faf532978fa9c9e8bd8c8a78687a9be9e10b1921a7ad3c214ea488755acdd3e1bd372e436a9e3e2dc7aa3ea713d429355e85acf5ea96a3e2648326f1f3d4ea9f3985fa34a7a6e8526ebd08917e994284dea3195ec345e89f2fe7af513615b594f859adcc31378ca52a5368952848d14e4a9bcbf4cc7cff0b10b2e9271d449e7a5d09e9ccba912b28ca156a1725d4b51d0bb0b4a8b942d862b248a7c1753e8505c9767a20e5a29e7fa7e6149e3a955b8b32dc23b5d4b491bd5464b55d8593f4841e53f93a8c176ba429fd6e954c8a30975986951a640658cd156d2e6220d62b93b3fc65517fa7c9390a13e4c9051d2e4d63093f2249f264e60aa8e9ad462248ea8c950ee3990a993fadd1a0b716e6b29d162350d3f8ec36a5a13f0b28c8c9fe964b64e4b52e6511d11a2156e6b29d162dd46b95289b12229c9734849cae8ed444d96f21aca242de4216f21358b729ce64b89fabb1d4848ea43593fa645993d4bc734d93e2949ea452e21499539214f5373fc657b01)))
(br 122
(k 8 13 0xff27c7fa9c8e88ea754a25e9b5e93f0113252cb49b8bd4e84d66f091462de7a91c454e1e44ca8d8a294264bd5396e3f8c34585e9e4954fcde16a12163484ac2cc5888a30a362a1680c756e29c7f216809aca352884a748885ba4f3d84a9c4dd364749f1172f938955bc043f839a553e1fe970b5ead44f81fd4aa303fc7546b716a2965e47432c45469f62bec4753a05d42903116280d29b28d8b1118b1d5b89b106a909d4d96e4b51d54c04a98a98bc2c445062ba692a4fec552825b1d5496f012d254d1796c2c9aa222dc9b8e8f64d454c751151b1532bf)
(br 134
(k 9 13 0x4b89b25c9aa8d1acf13347e8a2a4b9428bf1dc358ba5fa15328e8991134ca5c5c88525e5e899468d13e2cca34cafe6a9d041a741e4fe97a9e324044653e4d96ecf7d8a2d44242cf47d2f53c6453a27354baf412d444d6a98099e1fc97b3ca303fcf45ecbd4e42c2f52d97cd53a838c85b946264a93fc040ef2f48516cf7d91923296cbd1f2664d490c663e9d1525cc044b5199792d8992d46642cf4b88ba0c4d9525b88d4b8a9194ff01042e6b199da5a519194da7480919204349fd46cf5fa9485a3a2725cc7c851a66a404418d69097f0b88888c0444a6c80a8c88a9d6e10a810bf4b91f1a5468d13e4b91906944add47116791f44429ccf45946b911f2166a29ca32fe23195288ca961bc9f33d4b9c848a7ce64e5134f54b3f89cd445399f354652e6b19e1cc8e8d28b539e57ab50a59794e4bc8ca3444e22fb0d6349024e51388ad53e29c4f8fe83106538f34b13e7dc4d6e034d065a8fa3441a467da647da94152a513e997d96a5bc13efb449333946c4546264418f6a52dc47446c456e4b51f153114f9cc29a694689bc64a91a54a28269282774c81a53e892642dce68d88a8d7ec5)
(k 8 14 0xfb0a14454e8596e28d9eb50b74684f96e0e6b728d7e2dc67a8c39afd428d9a85fa4628d9e28d6e1fe9f2ddf6a18e8fb2fc75234284bf3ee7a17ea18e8951379fa8c518e6bf46adc2fd1a2fc99bee3a12a4291a730b52845fa34e73708d2789216a752de5fa34e6fb9ea7e22c5053b3d6a2321fc4fa5f190d206b25696734fa5eb59ea9c14f2f8cc2c12f1953850c866e25e26cf9aaf42d85b528a5888951f64ba94b55e84f8a32fd325b85187f5fd4d4b2917f116284ea5c7d92e9505c93afb12e3fafeaa13aa92e51a2fe5aa50694454625a46a7c45adc2de5a1328d88a8df62a44b49e54a8c5b89badd1a735fb142de925289f2b2b749c892e62212f4d92e2dd2a8912b095ead63b01))))
(br 81
(k 8 13 0x1115bad4275f2f515a46c14222b75a9ea16a8d1f2f54eccc17f358696a16e9395a2dc7dc9d1a9382ca416eb546c0412b3ee7f295084ace6b53ee227c83ee4f2982825673af9fd2f10d349260e7295084de567388cfd1a14b2a652869a494a1a4a93af913f12651eae99cace612b39a4ca1a5a357e2d427ab52e95b1117ef9126329575754bad896d2c24df72794c141cd6e2526b56c2dce7332d86b49c9185f16e96959f6734989ba4e6504acde567d9ce228d4fb14444a19a82533596a34a156888afc4e86949ca994a848ea3213b1d919352571d4a5420e46913b1d27293913a5ca65a8d6292920449e526928449e5249e6f115a888a044b52250b144b52e24f2950ab49392924ea38659a96f37968899cd268d8281f66f1124ef924e62c15eacf)
(br 75
(k 8 13 0x1358696a1721d55a9382ca44e96a4b442a4e1a7accc2d51b01082a554e284f54eb0c1fe9613645cdc1acfe5aa764e24e8ca6a9f11997a9c409fe2049aa7d3a95998b516a4fa5429e6a65035d7d6a0932344e6b0d11d5a9237a92311a1d4ff4b26e6a9d0b58e85ad2e6aff80af43d5054d86b16abf17a44d1b05af88e8b94365e4b6275b9a8b51233fd6b1d0b995a27053d4a925625aad828852856a7a861c4d7b350a1828ff4dc1966b131fe6b11a594ca40c157b19a5895cd45ec645aafe6609d4de6abd0b935ad44ebd4136ad2d65240846a4d115cc164ecf)
(k 9 14 0x26c9d5e8d64aa0c7a97a10b9baf52aa11391434b4f96e142bd4dad423a2b623212553e5bbec5096ebf085c44cf2dd6a5e84d96649c2e0a314b5093859367dc1652167052d5020b326d7ab523a61bed3a17a62a345e8c5898c326e13f3785af52aa10f51264eaf53efb17a4d8a126d6e44c5e902952227a97a6b4fad442d6e2dd36122fb16e20c5aa84f53a8b94dd270b1293f9224a4509eb3d5ab153e216b515ac325685af41bd225aa524b450a4e169f5385ea7c0bd9a902834fc2c948ad2f45ba366e9b67c14e72705bb151a44c4f8815383a87593a5f654d53a835e8f51139488d2665d9b84d53d4766e5d67b1449dea29d2abd5088eaa4ad0f947511629ea9f18ab716e4053e67af5f640494a22c52528e83d61662cdcfb88ccc7a8a19aa3a4752d88c9c1a58a204de3f9fe18a809026b4f8ff53adc4447aa053e26f2723b4b53b3c4f9365b99e25452d3e6b99840cdc9b936538de6793e9d93af56a1134fa349b2dc2d6524a56ec526e5c93650b3c13eb59b9721225a8ca9f628a727c2dc5e9262055a9fab840a7d6b372e6162220a72ead5429f0ad5089ba7d1a93948a74a44f94e508a75acdcb967c9e0a8b))))
(br 75
(br 103
(k 8 14 0x469533f49c3d67e4f892cb4bd3d4d74b4ad1b0f5a88bd8c8889d4bd2366afb10d91a662a48d9fa4e27c8110211b379f93e5ba589f524a144636222693248e88f9688586ac48d21a1f50d234b68195a8c25b13a583248192d2e568d882a84f50d2166b23791b4ad0264af43257a4bd2b7aa36a21114b62641a3b3f3ec475f6978a14b440af6274b25a5e87128eaf2b17e50a222fd7a2f63a2049f20a63a4c6e6a11d4b42748192af6574b0daa4925103495ec6e327b2321a5524685ed2cc99388d2f42346997b24d6464a92e4a11c50e1027fa342f6371923220cb99ea6e95c9e0a8b)
(k 9 16 0x3d488840cbc9f7aaac2b72f2146996a227ab24bd1ea9aa3a888f5445566489b1ac4fa544dafd7b3311e49d33af896ca47a91b9ec165e20b117f93307fcf4d244d3d46c4423d1a11a93ca53d97bd5922567f28eafa2691a5e22dfe8d11e4d424a6c35c665e255ff1b11e2ad1b97c9c4adfe1ac9b2ae5f335ea9c0e292cd51a429ea0ea853d53e0ab978f61c497c951a42cb40d68f4686b978469ae7ef5648a710a10b358993c3265a29c3d9fe4a8e87b12485246a5c966a95102235121027b3fafc8e88512d4951e8d1ee8e24f2d43446c951d919392149794b93c96b24944927489a470d13f4d92546aae6a1353d91b3f1252153623d1b2f649ad7b0107da372f5191b3d864cbd473fd365592f1f7331297dc9c49c63d7b47478a1136bd24648c81a6bd65f1b3188da0e4752d2f64e8f10a26d425e905434adcb4bda387b2aca12f50264cbcffa987b24e83a8e8f1274ce22329024ea1a51d070aba3d2c9692db49573347d7c1ecaba588ca0454d1cc98dcbc51d1b3dafc5e8bd446362ae66ff9583fa5e83a461fdff4b23254c6c389112054655ccc4094655c9d3e1111f688cb4e29f09ea5b479390d3d492cb5520ad9f72db688595a3d1aa312dad84746d94a847fc9447869508e3513f840afd1a7b11a5493351ce23492724aa924a2f838c94b68d8881ac7547a357aab21a92848e8f255e88d1a52513343592717a84909250ce44ce46649c417a3dd6e5e9192ba3c965a1558ea5b2b17a46bd42f5572588a6e7eb1))
(br 81
(br 103
(k 8 14 0x1571ec8b4ad1b2b695a364092b46d6256d2b46d920fb351374ad1b5891b44b162248c5ba051111a40b25ea2c5433927ea9a6e8693f3d9374593544413d62c45059ba1b3f10286d5e564453541636851254367e436ae45886d7c9692d476233723a16264a3e5a86cfc86d5e562c4c955ca144636a9040a0c47326a694a6e20289ca41ea8d2c59337b58c94750508f5309acf5024b53d64cde56444c98dc9c2c64a2060a8e81ed93354742065705ab8b741482a0492a0a8eac5421ecb72325496e5d1352d89fa6a5b3993a94a34438f62747346b2454c93cdd0a4dd292dac4a6a3a829922dce6949a65a48cb708d93a0494ab25b92991894c9d02b1046c9ce627b2740c144793724f53429274f50249d2324f2946b25eb4b)
(br 88
(k 9 15 0x1fe2f5f2568b91b2972b45cff4f27c325ea50a725490525a86d64813250b2f49c89a5e1eb174be962a63629654bd4fb9986345d1b54c54d177aca49f9392f13f1b08bd7cff4b3dd3423686a152b10d4294b49d014cdea4f97892aa52744429e4e16e66f52843e8514692796a1a854786b09c9f48562d6c969ea1ea869aeaf334fc8c3f9234f92b152ab1ea4b4f586bee664cc59df72993851e5a86a148ea849196e4b592a6bd6970714211b25535ea888c52dc62c44a19c89b139919922eb1436912b71a44945b1351a5b87b0da8d0d22da258b110c53d9114486b1fe96f51024d85d6296ea13993d405532231b4a488901a9911949aca98f544636446527f24a8892996d1e4e1927117567544b70db25083929a45b9338e84d9b64b1124aa691144bd55229a928c59ea5a82cdc314a9ad8c505f35adca995d144947acce9a23436adcac87b88b167b1b16e3148da56b7acc350b3f)
(k 8 14 0x1054443d64f2929c4d485246f546c04919291123490b354681ea4f9fd2c284f59fc9e0a48d07054c74ba4f454c74d209e8946cfe22c5059a3505969057aa222ccfe3d53a41c1a4f5214514692782c8c49cd25495b23a7aa4b33918939ad3323a96a72429535b83c458a9f0bf27e46838fe235124148e9a41a41ace6514f827eae959cd7e8d10a52d2b28452cd6f594a3a2ad1b23b2b156348a24f4da4ad128d8882b95727111469ce0b3f21a5592794a3a1ccab88c1d8a53adc0bf3f4bc46a3e5a4bc5f11a8f7a83d8d32d4443da0e59bd4fe2cc57e7b11080cbe462a52759bd54e4e5274e83d45f46a3c4f52d4288d215eb2f1ea428d2468f511a852f839a346925a9ec440e66b46bd44ae5a1a47da56579ea14da3d5390be444fe7326e8da14f73f08f235258888d7a92b2ac5582da351f4b96c1d8ac9)))
(br 69
(k 9 17 0x2f672429522a6ae17b3952c5ba167aa720a5ea4a1fdeb0b404c54cd271113490221727828889d4811fe695b8b714b99a9d010fe47c2d7a8922282853bd5922157a25a1ea42a9e0b2f25e80a1642af43f8bd53b264eb313e5b8ab62896cd51d0b78e94b9aaf6023fc5ecbcb725a7d8bda58f52f53a62a7e670713e5b89f2dc852a6660f6c90a926d92f5214429561753623a895b93ebd80834cd45d11a34c44348f6475052e87b88a7c4689f34adc558853db258b3f2ae648a9204b6232790ea5e99242c850620414e1647442b2656874866e2a440a7df626eb5a56445f69f2be9b90d7daa67e25f730bd9791d3ccdc214bd18b114f850c7552fb14227ca742c163613abd04eaf65f2d4dc4dd3e4dd4f0509bbd454d061e66ebd53b264e4151d09f82a3b491923250a4a4d32d10e40a0aa114e46840a9e0a26e29a5d94c9d92f5027b1b9a9753e46c3490227cbb270c9204ce8da6f0b1fe8d09e338d64dcd2b753af696cf)
(k 9 17 0x2dc5ba2425ab15b97f071112053ecf1395884b50da39fe88ac5129b27e8389485d4e9029f6788f2753629664b3c67993290cf27e968107ad2d9e5ea756614e95a16b70d6958bd7da1628a0e9f17a649371f729588c92f48090594a7c94ac6464143590b82af45b8fe2f51eb144a6c91a0e3d4bd2f9112f48885bc057a5f9f8f52f4889052c5ea5e97c80895628f558c1d3eab14e0ba88c148117a889ad3e54d672dc2f6969f85b3ce72716667a222230b3144494eb712f53b245b9562fcf64dac5ea0f6a727eab26c2fe16b3166cf5e891a7e67ac42b23a47563490558f73f33d8b1113f5b8a7a5ea764bd4448b317e4aa6d3a3fc4dcbd4e26d6215653d35232ccff166bf158b367af67225e91a9c36842d2abd2c5129b0bd9faacb333e4e33c2c4cf8ec442ad1a2cd9258bd5520ff5899eb719e4bcff2f4cf3da9c20a5ea9d9eb3222828c564886c04a75ea6d0a24e2c50a54adc9f16e890855e8a95884fcaeb144a6c4057a539363d5114f82858b11192f50a727cbfa6a7ebd9c8c929c58a7d0a7b0bd4453ecf105509ea42e221034908582a844fc459e0a79ea0af564892a227b2963c97f3920b272157ab33f858d244156227b053ed8b1120a64962f51562c53653af423cff588b10de47af54e5597e232b104acd6aea715158a027f1119bc2cc54f85ec043d5113ed36b10f50ba7a93788ac536558f50ff114fb167e7b088cdc8891e7fbed3613f62c457e256ff1621f8d33f3d5563d446a3a8289b58cfd6e4148f2aca590b82a9cb72022229b58afd7a8923a5e93f558c55b8ff538bd5f8ff07b4d96e8f0b79fa2ebf5889d266b11057aa22c51254757a234bd7ac053f2309fa489f8889aa229f5eb3ce71b))))))))))
(br 100
(br 126
(br 124
(br 98
(br 105
(k 7 11 0x378a33f95f171122bd032f14621465d3dee103539fc8f9b8429845594e57a041b54e458c2a197c641bc7f111285868f5292f1091c65e6f28261a128f558932ac455422850a4ea3c9790947a8d7208f459113fa949d1728107badf15478f73fa854e1032f21253a8d0557cac579462bcbd5289da088ba5e8725e8aa2e84a8d4325)
(k 9 15 0x892fd56bd47c511565851f53a0422d4e06f17d171f61a1223eab05395a9cbf9c895916a72acbfa0a8445e96049c96c2791571393838c7c495866599f4b13b2f49bb3e8226e5d50cbc464ad378a747a3e47c8f11f2b2b67f134592526e41afe064444ad1fb0899a3c53ce28b889551876d42543392264250d142ab10947b2e574111326ea74593322741283375588b2668f65c65eea91494ed0392854c94558ab5494b398f92f22a84cac30d15559731f22e216264ec9bc0e3213344aac4ce7a8ca74448f78cae63e61a889fcac84c9c30d242b4a989a3210ea986cee8214e45a126d1722a8ab157333088f23eab2a2b945a241862e1394552b8bd7d1623d86a508b9b884a3d1f5588fc5c55b0d095ca1489a3e1c65627f1729c8b4266e51632a98884ccc33695245aac4edee8f23e89a4a9d22a525392763e117154e62627455ccc47b0c155568b13aa78ce041525d1b4ce7b8ab45889a2f394953a24a8faacc311f55a2cab6d08fa1455a3d8610e41c7c5f1568f308929273de325f1ee8f45ae49ca7a0a947a5e5fd042667baa4a724d1e3f8f75fce6562573f11f2792c2542a310920a5cc7d0d17e22c8f82c944588aaae3e1731595d448ba122ae4a23c5e952ab8988912645aa61b413891947c3894e5c9572b10a548ab93a3ef70ad9386f2ae57131091f656bf888849b4a909b379093da748b8bf4164a21612424da2fd521b48b95516ab12b464da2748c9b5062127b1bd0a1b41ed468545ae542056c368222d5f20cbb2f23e11695d061a4bc45c9c4188f558a965ccc458b93e94f2b8cbdc2e51624f198ba4a13d3d93d4593d55cbc1bdef2b49e83132562e55d4589d2e54e4f43d94e95a74a192c1502af))
(br 134
(k 9 19 0xa92bd4b15f132fd270b0caa733c53c579832b2fe6a32bdc47cca5f95233c32bdd661954e610914252ea583099e49a8c69a9ccb3d0a7698a751845e225557a244454623e7ba8d661f5112455222632dee972a47b9c4ae92e574e291579d431c8b12645bdcca14e6146892c2cf7488d3448af25c9107ba44e2a93aaf44994e7b8c1183359e9120a7889cc458f72fc95c4c79204e6af1ee85b1c42485a668f9eea0924e288a5c4cc99a97254d4e22bc2bd9e71a0a22a93aab40fb2b47cc246465488559dc2fa2641a66930f732af4af07d4987b9f55e8115e464ca2bcbd4487ba674b5ca444997a3e84ccf753af4cac1a28af1a657a662acbf29caf7bcac8994e4889760c7e6a4ecbd2bccf1729115e8fa064a9d0c72bcd385a3e47c9994f2b7b8a742c30bdc8f9ee699949994e8948857e2ed344c6989796c2c4cd462244bcf55f1f27a9c832d2e54cce324ed4730d3396bde2229c3f94e0c73ea4c4cd164bd8ea74bcf425c9b9e97e4bcbf47c1dccd2630c65ccdee3dcc727ad318e99a5d4e612965489ecb49310e4da263b9266113db09a4fa21c5f9074b10699a5cb29d60a9423ea308b8fbdc518bf5cae2af52c9595d29e5e99c652229ca327665aa4449332e72f3891744d2f4cd3b48abc4984d9128157a748997e998639a68914e698795788b26d52711ee24c8957a465ebd0c728cafac8564f222e26af40ab6820ee9113651a3e65849a8c458f749abce28d1333b89ec663e20ca72ca742be5657ca79795f47ccb116a59667a47d33a48539172f8ca9452541348a5a333d2674952ab58315)
(br 146
(k 9 15 0x2acb915a2b55610a8b18572a327a3e95a5cabc0e2a928c5fabe8228271284ad5588b12f52b4c42abd722944694a5f9c4b914aa16385f9c422d5a4ecbf50b1cff152c25f95a07f47c852f998b326cab0e256a5c568f29315ab0942909fe4e2fe064f5052fc828ab1f4f25fa4c408508f283116972fd1e17e7128556755787d2e45eaac2e642a5285a60af52d84083215288f5493d579f457ae424d21528579c51abf2820fa20a5e4212e411c4813fab457861828ba24d7ea163c2c9091f2841cd2ead1164baf64e15b218186526ea111f4cd039bab54625d334f49e91538d14b9578b911e5588b5ca95a615f2122a9ea3438af438a0622d5ead14a22cab9e913117054f616a163a9c5e845af4e244cbf3e90956838a3484ab5461413e89b28d5a8109ea1642b957b3c15633d36539a4a516e558bd2acd34d9062a946424ed03309034891f17f0323e21e068112d40d6ed3028d84bf85b1c4890540abcfa0fa40ce622cc718c8457a3e50439d860681569032bc818e6b29dc5faf48189eb1c699dcba1ac771bc459a493a964dd4b81a448f97e42d8e4fda661b28af2f49bc0ce7215c855b1c349225cc5431c97a5caf2e8c7156af5fc2c5f95f0eeb9518bf28c40c155f1f09b57a5e2cb0934d0e52cb2c65032cb0951ccd429d)
(br 140
(br 123
(k 8 14 0x8b29c5fb0c31cde5148f4594f371464b93a085a8aba8b5c8aed4d562ae5a295052ba8b9bc7c30cf6204b5ae4569fc8f33c9baa44f502204b9b5abc538b920d869d458af29aa713a8fb0c4293a4787511226916851f55f4155c9c4558e0af28506185735da99411669b9722958e8ba587518430d2ca717aa5d05572f1860ea2bd0a52a3c5294e9d14b3714e1c55f4515e328186ca9d28caf428a123e6152ae5162e445cdca9282a9a3c52cbc54aaa12f535550a5453d52c7c418e220cb91c4de214a63eabd5653c559822952e244815786112e7554d4c6795e2bca9a79dc294855789b9d5528b65ccc5693a32d52204b95789d2a4b3292515515cabcfa23d1f0cb378cb2e68eaf998284a90fa9db29d45e8751f55f45156112a29bc7d57a16821834f097a2abc5169e57d04a7cbd4f2b)
(k 9 14 0xd643946578512846142d9460a94439474514a595455e8a928586559461f55e8301850a8f2becaa2ae46993b6396f8b8d30a13054ac797882a8449942a3063a854ac120a31d4aaf938b910e51d143291e5587d2453aaa8a3a29d49789d6089d57a9666a711622d036091729c52a2d4640845c8b44a8c8b9163e822c9e8544abd564148b9170be8b49a1430aa227b3344a9428d121f48929e0aaf5c93720c9092b40d46a71422e4c390a1451857a25220c329ca332d9582a515e27695916a79392b4de07054ec7c4e9561469d5c92709d24d8f2f156a297333379330c182a2699889d04c193d144866615d97a8caf498a353d3ab909d1fc939389d15d5ca4e5ec7458c70c718eb953e7622c93b1d4281a3e9d6184ba0657a6ca334cab050cbda64ed2b57ae420aaf958af93d1417aab97828e832729f2f9db1d4f1511622cad51828cca8d1f49b94e3eab5821f4568fa8108d2462a82ae55e1728312629d473b28240d4e7b04f5388728e669b0bd9b90640d4e5ca2d3acf))
(br 92
(k 8 12 0x458a19789fb0e2a45d092132f2fe16c724e4ea2e4852767905539218aabc9e8bf024d5f3d42c2642f72229092169845d46d322eaf8a90925e8294f8ab4c5f94f828ad234858aabd2605d22d4ad322628e2a82abd4e217351222150550cf427a61a8c5469a0684824eca8f1bcaf99c853a48457849942d32bd4f1528a41490aa257a167b097bcac1173d82a2a2045454e891264489313d99a24c2a513d26e5f4588b13f5467aaac5d1210e2fa2c2ae7ac37ba1482a2a9a91530d174ce7a9d5193d1ee22643550ad458fa13ca353cd4156898b9164f52b2b54e23422d174492b539b47b94685aac54488932251653c155f1f)
(k 9 18 0x2ccaf22e59aac5198e2055e8d1565b94e4ee26266b72ae3e21490a831508153c155e9d11e242af4e8a32bcb320a8b5591763a9406087f1b5a657dbe228ba1228c57c164f3d538af4bd052fe16042d264f0b09aa0a9d15e859ec25ee1875b29cab8a82ae5ec712763abc42422eaa305099ecbc42526bf6390514a4290982cf442d555f0b1565553d30c9393d97a9d8f150851f66a8a89d09749e826188f2be12751412453b150fa2deaf84a14a59e8691f45530d0915e61a12852729f94e216132baabde263dc8b13629d16c128c57a0410a895793d22546ab12725e6a42a2a1f4b7a460a9d8fa84425211465792e42484a0ac12be4f3d5381ccde2752e27b053f97ec10758494a4260a5fabe1629290c2c9ec25ee2da53a762a116f713632d16c111653a8c22ca33aa6a828819eec122e53a8e6e8111661aac206a79a88a92ea722e7bcde7a9d8f853b045393a8a9528b093c2c9fa4ecf4568233c3acf4cb84a5c8a99e53a8c4499e479414d48ba133d4eabc8895e48457c9c84cbe1622cc315ea78ab1c8a95f9a89faacc70859e9619aa75861373ad544ba562850b3d1112bcea4467b3584bde26ad))))))
(br 99
(br 128
(br 151
(k 9 15 0x5e9666094a29d6b2714d8ca1486a26970df1512e25e4a0ee978685293b2530c7aad62a2d4a305faf4569d07b5a9861eb518b88abd64aa50933287d3b9095f917455eaa935d6c92a421267ba14b50a792a95665069a2f54f6084e92552a4c3489aa75724954f52a84a0a4a1ae9ebd16af58a8b50892da94a3035d3d25529dc0d74f17f2552a4ca787b17e970f6a592892a9ea545af61a2a4a72d4a51465f84595ca72ea843586b45af451926458a3174d6f58bd2c9289d8491521a8ad0456ceb090f64854a16aaf2862a65b989d0fab529445d4aa19e81f50ab3454498929f4d622d4ea58c89fc9d1926a5ec545ac341ad7a27827d6d5f174488545413a4494abd35c5c5e94725a6b52c95095f844d4d0910a1ad4a1e442d4513170afadc55eaab0a93a96a29e6b29d4a1ee23c4b9bd4ea5508a713b15106a9578a0a2429e9e849ec5054f424ea45d418a8609049712f095aa0c3064e4b9414654f8aa2d7a106458bf3dd3c14241c54892b8a52f4d7172934142884a9f4710a4bd6c1475b8ba2425c8b52845a8c97239ac29715aa844b054da4a9deb1b1264598221a9d2f4b329252e4aa53b842ad41746b42accc12967a2ac93284af2929aaf45a8bd2142beb2b5add05122848925a9aa4a23c9322c6b8ba94428853588522c972eacc84a2ec17a92508f4954a612a48483da94bd92a5c5982bd12932ce2e2949695eb392a157f0b)
(k 9 15 0x121069a592129f4b3dc0c424c304e96f448d6690894288b5e95e7efb9093716a226833f96c4c55844aae7e14a6b2ae6e146529ac295ea3d4a5508b5294b3429215ea2c112bd9f88924a855faaea64f4bf3d4285eb250f594851957514fc274a3acc566a8910a1eb4b5aace8213a52d4a7f14a8f61c5c3ed5e22a8f186599f67f1f73f2e88b454a3a82af12615e574589315d5615647d1df73f89857a2c7b0a75a93a0fec352da4594ca296b32ae82444f73f3c87b24c2ac57bee7e5715e6087dabe2a9d1f63ecf661a9547270852d4f54ba2a5288a3d489454a53491528e93a95861421ad4a8b1064489d3da9c549421428b5286930c4e9ed4e7f0b5215125062a1a47b9ecc352a3e9e2949d16685284509945090a8916a52bd41a542296220f69d224549ad7a7aa3c528892743da94975a952284f5599fe7e214559468927e8a90a8b02aca344a167a53e5a6924e4288190b47908a714f475195d25b4f7b9ec3dcf6215661463cc9d134157869252968b3294bd92d4c4b952224975e854d146942d0428c5ca650a3ec3d68f25529ed7f1b24e27a7ac942767b273c92d4f6422d486a953d1662243b9134316a49d4b3dafc84fe2d47a92549d21afa5c8babe4b62629717077618d75f90a951e51d2715f938b509ea53068f21121a38a53064f1357844a4c294854482250a99294f64b52149527470993d90d499412071744cdd7f0b))
(br 123
(k 9 15 0x48421637410c12cc599f4a58d88290a4854b6d858a7d241bedea78731566f97a9e2a30612a12168a8ff14b5d90850accc184ab4286368495d4264229c46ca45969e5396b510af5ac862ab90b588ad62d45a95e8524315a0895a4215341424eb55166609099fcd42ae8230e7e30d6685186a518617f554f6831550884cac84987215c89fcb445987212569a8b396c255b131099584995ea5948891dc8aa4c29d12bd0932bd6614e895e8b34543495e895a9c6822a49d17a8915a59912750c35682c93b44d053b150c2548349729d276a0a262ab507b9d93b13b49cdeba4b586a590853a2429cf6449668d2b430952b521689a36184a99ba96222371106944af49593245512af22a1f54a930a52d6424de520ca44a34449069d15e7d14e2bcfab5a0ced830d061a834b26eab898296a2aea15150a7528a1215662da84d36a6ab11645682454a4acc29cda30a96a224d82454a550d2e5e52c44a14a90a7968a12be5229e5e4845790a549c69aa50a1a58a1309524b537121448c32f42acc528c2106a1a58a554b0417a5788350d765f158d9294845391622cc2a10a17f8a52d65207d216cb2116a42d4453a865e284af2d4b2a1682b311a4294a5c881a786514944a168227432a34a5538852a56b4d052a1c8d5087b2355e14ea549b045c8710becbc1bcc365a8ae69e2bc8d534a7cbd4e52445956af5ac565719)
(br 133
(br 95
(k 7 10 0x11299115479414243d4c3254bab47aa5e305119b9f60c35125f2192a944854a444a14c93a15e4850a50c5ca3bed12ab11a1dc7b4c90d4947d4bd2e18250a3442943373f840e6f4145d12b3085a08613062e26ea52828a9d61a295ea4844562f515c89930509082ce4da8a8994bc4c9bbd5420c2f5121529f428ea590ae42128d598611474de7351529c45b5635293a4ba864a93)
(k 9 15 0x2da84cac40942848b3a0c9527256282b392859c95272051109796a4ec19e9e41433995969294b392c141565994e5d5094929d5a425175c85ca2ca77d853942a51431524eb3928ad1827d16ab917253a961b211255692624ca13d56615b0d16656c96422cc59a8442493c952ead828102f54693aa724a96a22ad2945843d567419294b4e495a4a9749e7a7915a29df62b4b52943e94aa78685095a9708524cfa1e55a50a942a893284fa52ace4b21121568a12b450a42a52ce4b05af9fc21572569215a9511e49d1725095a7ac245c9eac334c49d253c850c960a24b2790d7d2e1b489a0b5113982a8489c448690dae94b57e4a4f5259382f6be96c945097afb8bc854a444a0c4d05149276de69c844853b272431714b112274d3509764282d7e2a8f182284ad2e4448b92929ec564efb16a60a2a52c34569279e942598b7d1d278ac964229250850c55732b0e250967258288a91293090a2b4144aac599822df214e51317053a854a4488b24d82127418ac9e26af28248509569214e509052ce515b6a125d5091712f095c84dea2b90ca4294a8ba842856660c242bd0260a2a5253555515508973051556d062629cb90822b4e22d49d8ea4ed6b5b4482d4e2af598ad2251316a4695a718ad040fa56a96521f4ad1164b94e4995e89a0b061a285210b9909429d24214b512bd09388af3e8af24d7223c6f1cc4e97542bdcac1664bae5022cca550cf42848235921528af5986b8aab64a2cc175664e62aa714e449491c54a1856629c53984529c4d7512529ca84499422ccad2847109ea74b87129d121c445aba86a9e2b4111649838a5c9327a93a2aa7a0b05eb2f))
(br 138
(br 83
(k 8 13 0x504c124cf515f2b48d95c44445413a8ff2bcf6282f52bd0240caf0ea40a853a49d4f23651e761565627a8c9b64eaf2968d9259dbfc958a946dfe4aca0d2e2e0daaf93bd51aa324e3fd4f15a50a073b143278c8479036f08b34986a124e570508b3ed41579257fc4c8c8d30f60eca161d7e568994b296fb8b85ad7c7da56224a13fb041ee32232895e834d04c350a7457e829295f959494ec1a55b411721955a449edf6af9394b119494f61a6833b7fc8410741869418c8d35440e319a8982a54992524a8c8c186cec45893234de69caca0951306331b5792528290c3460a42469215cc657a2732b4f42a91b5e91b19090974ab6d11ab90af37919494ce45a954228495d44a8943390a898250d2eba28c50a3657191174095a49c35916615e90d46d05eb2f)
(k 9 14 0x233812267a92b8cd44c1445210e2418ad8692f7a8a32ae262f45ec3421a8397bd45e94356c4d174105f20d424467a23541a48a35c8c186851a352f146358a345957417ac5c22d4a4b95620ca0a2cab8983da94972ad0e4acf544c47916a511321e7e97a5c95a7e97aacd6b517e89a2260a8249e4221cbf1134595e693d54215e909ec90a2d4a4fc89abc52afd56242b905fd94ae2e4f62bcd2ad06990a948b8ce0da57578a15f94960a3546fb07b578af40d060bd2bcb2830af4790615e8f20657a0cb3211412066541b061a0af4edf7212762272157d043ee4245c208af2aa0c5e95f13a0c3416b032827dc850615f4189c651208bd061b5b1217d921618afa0c4c908c31ee06486cb25568506263ec89d0437906c38c84becb21929543eeb627e4fd4751beca1a2c90a329cb0e2669508bd08d948694bc8d0dac39ca844590e14a21ecb259784590efb34857cac276a3d94c32524efb3d8438d68512e3d91e4ad164bd0e6961c85729d0c12254a505115681eb4b5292eb3141379255052e306967dab44588d598569668d5067aa14382bd3a4954a650fb4e94a892567da842d4c39d8349873b868b530e567d89dd64a592ab6422942d4c3959f6ad0a79a6562b5f6a1828f5057d1e5651d418dc94929ea494f546c5c304891c54afb5f9fc40d064bce286886cbdea434a1898958af979c453caf95951119a8a435d97ae457c4d1628488ae4a0c3446a5e52d5b2ae82f58b88d059a34a57a92f275723d446ae5022f4a51465fa34e351129978bf46a840b2a52e4f60829d294a10850ee9db2ae65f2108d0829d3288d2fce250851a34a17ad064a93))
(k 9 17 0x14a932bcf51124995e45c86ad5eb411262328924eb357846913177aa0425cb35a95f3fd4a0a5434ff6f0a586d7c528c22d52eff9d92616b2713a5aa24b30f6a557c844b95a2256a2368d5986d1e4469124f07922cd395a36972568d9854b1113a1869d4b822cba51a35664bc33b0c618c30512e4bd165d52a84294ad224d24994249d1b45dea21a449a4a13d443434c4450c26568b90593d7cfe0f5284df1b49e9e1f689a5673242349193d83aab4b5a0c9d5e3d51b26b1316a528b57ac34509eb0916a22d4b1997b044354913b4ae32869c41e656b91432521a434e25c8c11830d10595c469e929ed4a2bcb90c186a2f4b0f584a3286cbc52a328ba7a2a65e6b11e3d48957a8c818a0c5e96494f6514a52e52524b0995afd1a224ad15a6191a4d0892067af52844495a5a88da561866da5d35ea30d4a8f21a14b4943452c5dea45c7ac6e7a51847a860b4f0972a6369da56495190434f27b1ae96829472b818a5508a59e49da96a37abfc7d902608fb9087db04368aa49dea8d518959ee0aaf24a8291921b2121ac152845c649da3617505959bcada368334d5e49482a95424355129444aa35b06d4695212e36a36b6529c495a3684a2e8106d2ea85eb2f538b694f2b4dc2bc57c5d1225c3049784c15433d1422d5053ee42b90a58194325081a691740c81a04a960c643e92e44a4a5a820a5c5785c9ee06b51f661a96421867d0fa81ad43d986a560c353b29)))))
(br 84
(br 103
(br 128
(k 8 13 0x49d0316a52c8432d6a62bdc2bd168188b7b88aa368b0af45cbc46d16f714e0d73f40d8aa320d3c1c51622c45bdd1e15e7d598196f747af6a623e424843154ea381c6490884d2c9fa1aaf898970528eb0d45abe5e25a9ac254121aa7a132f7b9dc3dd5e1ccf74781f70d57cbc9794a32caf84c8457bdd16137349e4819ac65916f749834a9c9fa069d89b9a516c5519940d33762a4e1d44de12651f6851f6a59088496c10e27a2e373725c314bd8695e11627af4af8dbee5e9b11a23509265462127dcfc9f9255287f5e92542c6d36bf)
(br 98
(k 7 11 0x47d1b24b092172923e8990bb092f948f71164dd4c45cbe3281216899130bf5867f25848bf4bc5fc0e525952f13635d4c5fc0e329120646c84a6e7e459133ec4d94645cdc5fc0c4790e499170d348f72fe171108b9b87ba2e361ef1944ea6454a49171b0699d9967d97e28cbf8dc9449843a8d5a5fc4e7e0999bdee8f04cafe3657a6c89a4c4c85b4ed0e49a8c51838bed37979377ba2e1b41)
(k 9 14 0xbf1f6812265fd844fc93a7eaf8985b44cbf8d8bf81d04426be7d97e42d094a6c249c8b2bc5f8bd2bcbf89cfc2fd0a5797b1b14646d7f03a09c44d84d9d4e2283151257f9d48d9eeb52942ca5b2be367b9f69211e4991765122478cb45ad48da269b996a51164dd361163b9a4a56589b94e8b8da764225c92d2c46e967114f2123646ce222c8d53a8cbf13acb81c645062a22290c64772fc9b3a846a3d6a2fc8f11665a6d4a3dc204ea32d6b411578596b11196c13e8459d44588b28e9e28c2ce372f196f78cad44991e85a5ea5389194a44be3214645996a594b0429545858d3110b51f641ac93f4dcb2cbe12045d1e4a9d3487da8e9fc944cd16cb0d33752c844791140c7bb2d1623c9b22c934e88f17e9b24ca3a6e15c69979ee8b5e881a8cf7237132fd1b4132c343ee5254e3223434d943ecea5aa4b5324b091f632d6a1f50992ca6c23ec23553a28fb192529a93f4d4eb096091546c46e922fe071923640c34c6d464dd7e25c3aabc1d4d2a397c344397e10334c6d47252962ce361671b42c24ce64bb2e4e32c2d54639d6c1969730d947d96b159fc4e821367d09ba8f1b2373f49e274117e7bc2c3aa5aa49a622232869974123e9b99733196b515efb2827d93329cfb8a96a2764a411134dc65ccca715efb2d432c934ec96ca10eb529c7da6c9b8fb86a4cea692322f4cb9b8b5214cbb38cb5b8fb43446d0da0a6b130fb49937373a8cb92c2642ad)))
(br 96
(k 9 17 0x1f51523644c44cd23ec845f9ef094ed543dd1f3088fd265229ccb47c4b91649c4d3a275354a48489d90a3e7bd54ca42d0911f3ec7dcdecb211ee9b94e65ca484895c85ee14f218fd542bd4f3fd29539ee85a2610e4595c818fd24ea5147fa8b498aab44bd1f5153a275ee5142bd94c34bc3fa5e5fa742fe0629ca32fe8b2909db28c32fe8b1f0aa9f636659651f656f73a820d8665a744198665bdd4a0ff4bd5a4ed64236574508332a962b191214a48b116bd5388d7b82fcfe9b1366197e8314e1bd1f90a268b4e86191a234ad196579968345282698a8cb196619ac20dee22a30e5283328f7389fc3ec9b97a164a4e29310665865b0e9a20ccb3ec4d906c39082fcca8332e529d52c341ef4f26cfa2762a1f45988322d5e1f6325fc6ca78279f6322857e730ee5f8bf5087ba9ec332cfa9d3a89b2128b05fa6cc33f89b2fcc34189a9a5130349bd3661cbd169d0a32fcaaa6aaf848772dccb2bc8fa8c57afe8a8d3284d97e7f24c5197e6b116c31064bd3620d7e09f2f09ec332cfa9d132579460fb909fd361ac7f0d72f28c8f8de3fb0caf459954b0114644519b29864665e1865197e146a797c663e10d3f87541afe162fc9998697c662a22e85cbc4594639cdc5f9454b42f4e74997c6e02f5)
(br 89
(k 9 15 0x86a3486cbc50a221d632123212348dcbd6a4bdeaa711a25caf97832c6428d4b32c348d92f212a1a5c9452e1a40ccb8cad414953e3696a3546149489431b978a130c93a374f0a4a1a4f489432fa5bd54f2914e2456a0ff29237191ea8117e7fa364a5eaa111b7ac451a272f508d53c6429deaa124b2197840a22909fd86028e374f236bf48c9497a4e3fe064bd5e091a7c0e371912265889a2d1b2bc4bd1345a3657a451a1d48d24d5b0da0c541fd7e2431f0ff3708d3f92ebf15f13568ad2fc8ac9caf0fe909295fc0c9091f4dc40cafa0d3d7f1b928932424dd4f5fc0c5fa422fe231b113328575694aaf868489432f1298194f8dafdeb0b22a5250a032cd66f114a48995d4266f21121ac9292424de22753ed255a196b5294459865aca497853997291223ed0656194579f69a7511a618a74865e52683158c84ac8d659948a8cb5a8871fc93529249a9094694f2b62a5a91118426f5d90a226552a2c848b5488c35290b134899dcaf256cb3e921242889f465c255a2529ad8485c44116ff4ad9741389d61af702ca168a4fcbf2bcf746c8143455a149790a65ad6123dcaf0ea429dc2e82da5d6a215ef1916a46caf97a6cfa26cbf11630deeab5287f2528dcfc1295acfcaea32360af1b9fafc359025591722e5a9ac1f692a78dcbdeb01)
(br 82
(k 9 17 0x22a23657c2c93949c430885ce454cc38f8af85b2d3b21061bde523dc9d1ee30ce329b0832cd31f3ec5590665ccc81a3e65b0cab91332caf95c2c3b97e578776186165bdc7b89d23e7bd84d226cbf2bd130af9da0ccb8599426c8b4e926106f724e5e106bf2be163dc65936459069d61966421968984d906755fc2c658e22c937328835fbde230d252187334e87d21a4a6567111647b2c458419d4cb5a9874d7b87f19681994659061fc7ba3caf0f72bd072f32c862b19045e52bf8591542d2208dc2ceabf88bd43de166190b30e522bca3186bf19445d463dd9632e168f032a8caf97a162fc38a8d872917e20c651168f518f7658659aca317e7ba0d87194888f26c3f91ea31ee8b1f64588b8988b9f73f11e41ccca6a5b1b5f9ee690835fc2c3f8f7418f744d16c388b14578c328c51a0e9e28caf116c33b92f4d8a320c3aa6d7e25e85a0c4b95ecb065a5cfa41b0c08b629765e9b04c986594183fa06c54dafd3a2366b0873a89797f1b3dc5fcfcd6499c425c8b8f95e7d10e21c8351861d35ee578691f49791f619dd16c55589b32c7f13f54e66c52669f8f525ebd8d9ee6b14b217211368ccbcb0bde6628c51c6c8aa36f7a78af7dcec4bc559974b49d3f4b87d9a5465787aa8c0d74f7aafd218dc946582eb146b1865e8587f29a8aa7e8db146b34a2d1e127898d652dee8f0de22d1e3f83091b1335735a2e5e9b0f59789793c6f23d1609e8324c8f22deeab08b3491aa309923ccb9088f20c8598a8b24e2622deeaf1039b883b384ca0cea28a2746ba7a0c3ecc67f92afc3dd065181de5e4f1bd1626abf26af73fb0ccb01)
(br 75
(k 9 14 0x5fa745fcfc85a268f9ee5053a9fab49097e4981acfb2b46450af490ab54e2fc2fe12bd8094110947e7f212b490a069f96d5fc04908468ba772fe020bb095089fa1cfa354ec945f90ba0a42388711f4388fa7726c3eafe1a29c61c7c388faf78c90b2fc1cd96f71969d50844d969d2aca28fa84c642f65e9b2fe0248428682494a790a74b28a7398a786997291fe1a61a4ec7c5093390a2255612f72425053a2bd2f39c2d5a7508f0cb47d16021ef0111b48a857a5045f897a6cd3010d2a14e88592534c8434c441fe75308e21c51915f134968a3fc308e30d34d055b1512b40d4e3e8f722a32dee1eecb53cac538a33aa6e1a4a41249a2567120ccb3abdc207412463632def158c91b0d70b11a1471b34a9c65bdd5a09e8192f9f9f426d7a65c2602b525e0ff94a3ea323e4ae532f5392f30c6594e40a34a127e5fc462a4bc3aafe164fca30e6bf26a4251b9fcbe02f5)
(br 138
(k 9 15 0x61c6422caf9797ef52322fdea17e5195efb1871962a4425e61c65224e494a72bf7aa843489dac9222761a18691508519ee274935790d3fd175956c842365fbed8a1873f075579168dd25eb1111f4acfb4a461923496293f2bc6185199d4e7dca5ea29c8d4bc7d8653154e918c8f50f73491b46a5f190a37aca542061cfd8afb0fb8d8fb9fbd4f78887dc6448a84a4a1a1f70d34ab642434266bf469179788d275874511a61a5e25f17558bf28cc31558bcbe36f5809b4082a4b14ad46425e658c843926435164156c8438a9244d49568af2fc408e2ad868f70f72bd57670af408e28b40e3246447926bd10e49902c50af32d1649ab42b4bf869038ca748341ac8226af85986c52b462c4417ec589857cbcbf26615f1329e5ead86a4a40e33411734bcc34e8c30ef2f628979468523e57a0661a757f01a287131443a845394218665c843f95e9fa074156a74146ada08519fd2f5063280c6c328af4bd3f5688325f19126ada084e9de030d18a28d5a01474b5399517211164ed47418cbfcd23ed412fc2fd1b5ea8411e53996a09956b0d11b9992b97903a09f66192f1ef412857a46c65bdd6b190bfaf9f617efb94a222e2c38c9130cb0d06586c643290ebfa0b1522296519f73952429e5f1912f30d0e2d5468127697a7228cbf94a84349864fc7dccd7f110d2618a6842dc68b1797c05ea43)
(k 8 11 0x568a32fcc37aca412665908869861fc9365c855a555429d21215695c26aa44509568c315a7586bdc5252259553122c3b094225efb45c488ab50b0e7214655c5c48943090a197bec5590e4eca11f69151b0e52106499f6af2acf70ab348911a62e4ad13849f6a31462ac95a52fb43b0e22c518a2aca29568508fc34d24265ec53b8931097baaca325eaf32884932a37a8a2a131b1ea849acfb0d22168a84aad7f01)))))))
(br 89
(br 87
(br 92
(k 8 12 0x4bc7b0f637c2c3786f4cb3c8592b1ec318df0b3ca4c4595f1bd322023da654e22a910e242bdc496a20e229cae2a794990510142a64908daa72171744af419d3220aafa448095f8fa8cf625e85a5cde055176327b2659e22d0b1bc28c79449ed4eb510224501b992e20501446be54501129237195399e5d97880b3c49d153d916a724c53926970a74b89ec9d151e6035f2028a99f198984f6261c4cb46e33492524065f0d122a88932dcadee8d)
(k 9 16 0x42cf712e819197bd443de32892168ba1282a333d1ea2768d8c8f50597a95b25466831510a14e9392e42c4c3f94e44a8cf746c0424e7524e898591347c92a143d61644c9d9e27b0925d1f12f13116659064bc65ef5324a7a893cf49fa0725829150f795d75038c8bf1369588926c8c9ea9111699b989b20a9937ad44f4f7808f74be320b72f28cf7b98f540480892cae335d5fa344fe2a5ad0b524cb93ab4ae2b45ac0481c941765e51bd44b92740d4612eb54552b7bc6425cfa4491540d5b0540ca433d5a29e3225f0b08b97a9dea2148d1ee97a0497a7e57808f733ca0c54224a108bc9e7a7b91597a34ae5051540c04b6202405370b242829fca49ea38a2620602892ba92a4ea7b3c1d94f49cf60f27b448814bd1346a9cde20250bdc7b919329fc9ea023292f8c88acbdeaa71ea4863222ea0c550340a250611a570574cbdc97925a7c2c2028d3785ea448aa34ae7f2028a93d32a257e1ea80890c7e4b0b256a9a5ea0bdc858f746a5ea70f58588b18d4e0ba7bd0512814bc6c8fa5e858997b88d2764665e835388d26420e5e71678b509397a167ba4411a529947d8888594f5f21773489033d1414c823527734892f3dce240ca429d1642c53a268b2173b329133dd02899c89da7ecf4051f4844963e80a16bf818ad3050115a52845bdc56c4ca5469c4608c108d8bc043a90145d04ae89116224f5538459414654f4511751bd51a2268b568208657aa8d6a8123695a762d4a797853926b997f2f27a5197f17a084be432b11a9792fa0cec819ee5fc2ebe918a8991ee94a7a80a34568ad859133dd1a9303ea660229d1f42cf7488f7389d490a261e412d4e5d9795357ca0a132f7ba052f0d))
(br 81
(k 9 14 0x2948d194812e45726e3fd064b86515d7e9910a81c5c1025c9ecce4b8b91733d2b88325d0eb525e4697ea088dbfc7fa1a2bafe2e10d205eb2f21a5cc7c4bbfd6a2945fa343fdeb41236a58a1434f5a0c5c235428b0a58d9257f9038691b184c1205eab53fc54449022e6222043da2447cf6b981886a243fe821565e817a886c444888abfd1f8c91f86c0caa9158c8ff0cb1b48a12a123e93a5eaf92721b2fa58546372f25f1f206ff1230d9691540c8dc9c3fd2e2ef546a9c1fd365f932528bf4687aad452dea8d11b1f08f9eab51fcbd0216b1f14a5acbd7247d2f2fc2fe07451430924e2051b9fa3e2131b23640d2e5ef524e5666e7a90305994902f59f835a968d902f59785b2b3378fad4af0108aa1b2f1728694e25f0d2e56b1fad8ff26e7f8234b6578fdad162d44d532404b95a84bad4b71f14e4c96a4369e7f97f1112256a845a90146532132a0954912e692858d85b12f5ca14a116a849442d485a08a150450c24ad2d4af2d1421950a21612bf95bdc568b58d9fe11a61869012b48da02b514a2055a404a5458812356a5b8f8ad8884b51b8c89fd061a4fe02b511b5f91f25b270ca16d033b8c8bf8692780a3421d6aad818652b4389024850932c944dc050a5042064a96bfc206525061a4b5257fcfc2535b81c7ca588ad2d022b66186cbc3295a464670b641a970140c9deacf)
(br 96
(k 8 14 0x47c86abb0125223449ab61a7fc544863e85849ab6522331f3d50242c4155b291058c95a7aa04ff2704d9bc4c943018f8a5bd4a185840ad4a11febd538435493d616808bf4162a9b22210ba7d2dea5ea9ca5a2a4260a4557ea13fc6c5f9054847b23494a1a938f8869eb41234938a85fc34f58584163e7fc649ba970d296f5538a5a7eb52b25667f1b434bf80c0c538bd808f52e897a9c5ec056a2d424ce2ad14e4a50b499f48a8bf49a361a0f58da9c3d4ea61a5e46c55fe2522d63e2f4b58ac645e8fa5ac344be2a8f92f85bd502970653b8ff1fd423fc1f632810493ea130d4b8a114210512a72028691932a657a2f501434444cb2f4ca32d02891065ea6411a7d8688897b197f8bd232cb40a5d6a22a849fc3f87f84a4c468468eaff84a5d5af7)
(br 123
(k 8 11 0xb94650d2791f43497c64ceab24244443c857206165c851186838922bd0e245522444cb30c3450d8697c86322e421c7fb5cf455a2602a517220e1a2acb9a486117280c55278890121a8d14a20a257a233372ac2363f0d22aff65a9c6789e0678da0c7b2ac8b8f90d0cf0121a8094b44a2d7a0cb1910255c042332f3394b43ae50a991018f8cb2f5110e25ecbc6191b1f86871282891194050a5ecbc338d65455d9787161c7d5603ecf4b71f12f80912bd21a3f8c38fb2d022252b4bc9794e3583ed26561f4a711a6b9e92f235131f5c83a8fb21141958a9c64ad90a1b2d21b112f5fe97)
(k 9 14 0x121414828af2920432d5d52c9e4285694b7aa1a7f9fe2a1ac47c9e8a95c7f8087aa1b2f1ea2e50a9967837c2c8086f85882a426f242578fa24408ad32cf5949fc45501203375e996a70f59484f5019ba9d0232d72cf93a2c21421d0a8ac063e202858587fc54bd53852d4ebd1014ca159e43420d4197a1620ca4a6c998fa24439124fc7ac7d3224e42a2b2f24297c7d370105742e3e2f440922f597a9ca490e2254e2154b4cb3cce5253720c8f90a14b0129ee62166e1742e90aa541cf4538a541d2c23e9b112a519e16d5d8fa44c242c849289b29e3256c14ff1b09926e0222d9e202a53f94f33d4e47ccf4048307f80cdc2834f4fe2a809294651b67d2d0e0cf13256a049194c9494a2a2459f1907b22d4eb9829151364cc043fd7c4662aff1164d9322be8b26a6149c53ae4f620c4050d2b5166f858a526c9961c7c465224494a10159517194c95acf90c0c908920ba5b11a61b2d025452f55905134cb4bc8d30d723fd1f0f59fa372f2367f8a8ff47c47e268d0ab2e6365e8817acbd4e24e3fd7c8995117291828892b4ab06f44ae6431f1ea3d6963d6372f8581fe4f5f2362acb930e4289c7c8987aa1e821131346cfc2f61a2f5093d50223e7d424f5558855ccbe0297)))))
(br 94
(br 96
(k 9 16 0x11312e3fd4ef711f82a26256a77bd5489889d1612165538734b9267506953a264244cf71333eeb32124267a2a12ecf89d06aa4bc2954e8ac84f7115909ef1f115458199cc9322a8b0e69753c4e92ad14e25c6b3f95e12e53a765e29454d12b51332b93a4cccb6511b4bcbc46d2e4ad53938a9cde07058f81128b8dcbc26c895788d9ad2e16a56a5e2649e0b5314a4e8834c81ce4e9d4d8975685ad645aa4513210a55395a2d51282c0d9e4ac5064e99a0629d1395a7433e271b3fc53cbe2a133569424ac37d4d96970f6af25697831c9ca0cacf6a77bc6422b452954e29ccf45425caf85897117335399e126af29e2b4114e67c265e12b539155694144a5c21673505128aabe2613339a069d0538cf4b9a44ba456a8909144c56422b4af15a9312e0d28925cf62252b49a9def0d095c354e1429b086d0512af24c4d90d4b91922b0d57b3c3991522b0d46d5e4b88ac35091f667c6516a797bd42951620c90a5e8b5384bccf458ff214d8858d6b70baa12429b16a56469aa9352cb2140cca7aa9ce62268328444abc44a5c4c91211232c8427a2f2f41815c654494b2119e564a12bcbd16a71125a94a0cf45974295166b97a6e3626c990329eea734a24499164d8caa5868a70fe9b0b5a9a16970fe8f8979f9ac53841995361a5124f12f130894b94ef704f4191646c96a6aaac9c99a12974dcbd3b01)
(br 105
(k 9 13 0x4352512b49556c524b0b12b156f5a89253d68315232214970b9358a14e913398f85ca945050995a5e162944cd179ca120c289a0aaca88fb1f689a0abd8a314f528495ae51904d9c44d9861a7ad062b2f0612324f448892e54a4352e24b0d25e1e6cab920625d4225d729d26a2e54a4b935206a58b8559ac5bc0d6a898f8fb0b92b64a970fb569175ca4a4be1aa585855cfc8b93f2bdf61056a892121729d92a5e022028928424d5a4ccacad4fb44c3445d5a4cd1744bfc0da2b4c29745cfb449264ad19203173ed254eae62b211655c93a44909242b915a2754b25858b91034867695a5f198a90947d1915e97bec52c958b05115508c543495a6719528a110d8aab4a54987b11e3788f1be6611948a3d6a890de959398685ca2cb58ca9497a3e95c555610199a248aa3e80ada7fa12a1132485110d7199991925f2b84ae48c9194c90d21b114666684ab52ef7)
(br 87
(br 128
(k 8 11 0x8f1dc29506479944c93ab90856787d9ed3a9b1562153625e85d562e42c7b15593aad6a4fc2e50b2f27f277da24a694a67890bed099f91b16b610da89236cf938b516b094b8a72d424e7efb23690a2e2a08aa761a7713a5292f6125e8a99f1916a2ae2e19f3f2332f7da828927c4c29c891dd5f11e3ba5cf62e48ac342932f11341b98a7282894bc6d1612f4ce328f10a4e9dc14e66456828955bdc47c52c6d039688aa07171331f9a903214a511b1513697998b7a36850ee26d1b8bc5497979555044b91a42c248da6423d12429364bd1b3d95d49bee7ebf)
(br 144
(k 8 12 0x7340c81b3ca50a75289322c8313a9b67c640ab5abde9a1f69d08b3ed4e89c6d9e26d2b3ec999f6ab8a8489d481a945387b2b26915df71509ba694a4fd3b19e7bd04fbac90396899a168f93cceb586a2424c348f2a74b87d913459d445a9c935289710a9b24d9e0e66d214a5448691562aad1650bf0b4b8975388f9ed3a16f554648fa169ac5cfb44845d550520b1906524c834ec943990a9fbed9e15a9317e4bcb1c2eaa1a52f8cccc8c8811bc7995a9d170453c89d34c94276ca53549555128b89d33c939fbee2ab9)
(k 9 15 0xcf14a4148f628529e4b52268cc15133923211655c65ee14e67c660a3d489a4a4beaab93c87aa4aab2e47ba2b195fd444cd17869ea4ac895862645453b1499c35ee455134960a454494993ed3646d16cf19e8ac4c95a5e08b9caa3532a32f67c140de4bcacf65595133c95a5f1545bde323dc4e9251ef19a8b3e12811123dcbf628c518a44c34f51ea5d08986bdc629ea20cb98691542e4abfaf889b1525828cf1ee4959eb91164bc5cc14f644d9ec58485fb14f718a0ab44ad48b7bd34959334acfb5f8b92d495bee0a1728b7b88b24a5ccae5f152365ca2649c8dcbe0a22d1b7bb3e329111592917157157a8c52249711a3bc54418e2cf868a72748c8a7868a77ac544362a8907d9ed0244b14ba0ad9f93f0de7dd6d12c5049c35128c90d56c5497a4e9f9474fe36cf89846d223ed12c51568d8f515685a370d2372524afb48c557e19f531132b1534595654e3654462a465719256448716792e11246ce28b8ac35ef410ea1ecab57d12858568ad3a9127b67839a4c8f214a52442ae2e7da258a22444b3c12653cacfb5cc54448fb48aa6c5828931d45c9563ee168903dbec935c83accdeb1514a4291224c8d9ed22c55f8c515622d731f2365599e12e8b2825aaaea7190cf96a669c8894bc35ef11)))
(k 9 16 0x11547d1304bafccf89d0495a672142447c4591550cae7290ae42ac3da9e560f72b84865a26424ab29cf72ba0b142fcab48a121168aae5099088911267a2ac529e95912a7a0c3418aab1570922c90a9e9a22c2865690a9e2a32c48596485728b67c6410a4bd353f25e9aa83154597e23c8b26aa7212a0a5d960de892fc97a9d091128ad04a6a82c555c044d94e6781c54aa70cb29d4a4bbdc539571511e08190a2d4e12f45a9ce2cf8c8a70fe26d3a1fc8b40d4ea525ca08a726ce31511e22d4e4bb3c294974551e295151029753bde1a067c652e8319e083194b8cb1947152a3c8a89725e8b2359e23c651c54aa70ca3093245445a942ca5e5e9b808a88cfa0a9c529564b88aa2c40a5d4e22c9767cbdea5051109733e832f19e455164bc4c2268b20d3a5288fa2a8b5591b1ac8da0d36206a513d4e33c48ccd0b1a4990d28599d2f21090a228b538a0c549755bdc10349e9b214163e44c4ae37511f693a444cd2740d3a19e1a4edff218a84ec9d1b40c65a5c29c972366b9096d82a2d9e14149d1145a9c4ad4e2052ecb093a2c96a5e9393e9a8aaadef190aba088a8978cd4433d174197bd49f915459563d52e23693a3d2f11e5588f2acd6a515b4fc2995c22d1b4d9572fac9064246c978ab2de7e8b11697898a713a52b2c2092f54d4aab7bc0512b5))))
(br 129
(br 81
(br 69
(k 9 15 0x5aa9c8fae613aa795b144e82babd8a15f294cc90c7d6a89086ab486a76520895cc163e4343d87b5c87b0f62b97c6d4887b50ca45c8489b61b1162841abc44ad49a86db28f6b980cfc485721feb924e522e4910654351256973218f88cae49121a5cc458a07b9fae4c32be02a50869eaa77f87fc64b695e7fc3652236529854ea0b1909bc6499c353a56c863e0ca15c2b9ac9f3f0b5294f58dc7c86a36af80b042be8e4d69e256b94067e29e9f95c809ea8ca347fa9f414183fe771917220cad7fc949fa825043fc86770d2425ccaebe2568d9250d649bd6525050186cfc8687aca50d9f880a831b4369e7f0a72b4469866b28283868509067f29deaffa5c54809ea0a794a026521a6b6286b449251212b341329130d1024493b52c94d04cb010554e922154912bea627682102b5348712763399440c051b1927653eb24fcffa5bd506cf)
(k 9 14 0x153529ac9b17212680ae54a22486972935685f81dd25257f972a51ed8a22f1f2942034f27c54295359293580a1b3f30424cd650656bf4e9845ca02434b94054a4343dae4c10f7014e8a513a7b62a642e602214911363fd0d48a947fa3e7b62b0c44921435196090d3d44492e7f0a73dabc2b5824953aff94856d449d2849716a890b58c95a7ab063e182569726121a8c94b5688325d4b46a9c22519ac84ec64a0ab30d494d25c8a0b05eab5142538ad3fb0e2a12ec313b2762a2267eb50b53dabe0211a56432c9415676acc6444a2a4ed4b94bd44edeb015aa0c869598c9ea1ee024e90d404f52771952d1aa70f55a85b52e4a53ab59e8111fada2a6793b4ae7e2fcad10eb94053a1a4f5295821ac2fe031b1728c835ca5ea458b8295822fd9f1943494bd414b214eae4609725f8652fcf5468b953cf7014c84e937569a425d5a0a6a77194053a83a79ec19489869158c82023f3da0d5e46caf7aa354e13aad1214eae45cc7c538ad2fd3b0d08fca54ef51114284a52d3bcfd2b47c8fafd22c5296a797325e3e13a7f0d68d5fc05866d))
(br 95
(k 5 9 0x4545ca262e224a5a7880c5cdb0b04e9731722b4f85a4c9b09d436562169d0d69590d85a4cdac1)
(br 130
(k 8 13 0x16a1bd5e7b30c6194f1a4c3568b516a53abd73151295684babd730b22a4fcff2be5234ca48daaf88b1462932102cf34cc1538b919e5ca44c11122258a56a056a17252b4c973058611661ab416d44a2d6a61ae6431f15a5b94f47d4e1ec8b14e29d3a2448b29d8b4d17253c5432c7b5389129516cf5789924e9b89399e9d294f6a760862d3494b045cc5430471246529cb3c8a99e4b867a9c3ea5cf6196458f632d2ecfa9a056a4a51528b1f61c645a95e3fc5452156c7c2d4b957c2d2e274579872915ec52a290c2d4a25c53a9e8ca2c4885c9c441a451625c45841a7597530912769f0b40abd9f25)
(k 9 16 0x4b99e52ae41ea92a1b414bab44e95ab710229515a79fe67a9c1accb0fe7b33d4e454cf07ac55fe67a9c252cf53c0516b51ea0a594a9e1a12967a9e02c104fe029d5b89fa74a54549fc057219ea72029d0cf8ca958221a5ca745ca9c1ea8c9c52ecf22a4d5155a63e2d29b9f89767c044486088b8a99f41538cb4b88fa5d86815a8c105a8b5295830d9f90d182a77fca44096a2e45c95a8b30c2e502b59f85a98220682a713a5094ec3a788cadc60a9dff1513f5c982186815ac044a4815aa0253c81928a714ead294a484e9a502b58cb3e96870ff0897fc556e187150c38abfd720ff3aa4a971358f93b7fc555a25ca712642d4eb921a5c9fe2b49b274a72e63ec35290d1164dcdc47d170121a80a4e4659ea70a74544b986116ff539d6daad09d29ccf30e321169b136658081fe9b4e92667ccc3fccf45a9c1368b4e94ec386a958208933d322b467b2d3ab71a629acb448ff608f620d9ea714e5c8a7274fa32d12972168aa023f8a72246942c4d94e29c52a6e025688115d136914d4ec9c26e023054d4e8972d2cb44d4c113694b89d25ca78aae63e32cb90be929062a71f659729d21a51e3e1726999a9c4ce1a92853cee33157f89d14f0114a4e8ca1954f1912e4ea32b92861ac99b2e320d297868a742c5780a259e8b5a8aac7caf933aa88aa5e56b91724e94a8ac948a87b20c449598a99e8b5a84e9265952489529470298f6b5a3d663f0d1363d93bb289d2d4a585c0440454e32cf938b90b98a99f190a73789b1ed2e41c34449064589d4d8f701a38ad2944197256b3ca894717799d4d1689081419363da7441880d1d532b516274f6758f93c1430b3a9192e48ca954e14b192e59e295124acb90cb99a831943425cef254e9755f21))))
(br 134
(br 69
(br 138
(k 9 16 0x82b52b44e84ba0c564accee32a75a9a429d6a18546f50d356a4c2c6a33de722a8f210b4eeb2f75a95aaf2be1a4cb5a8c35188d2d4fb578b528c57bee5221c33cbc6194e658cb5abdca79fe97a3e4bd1f3391f7b926a312f127330ea2b94f1b518acc6deeaf8ca44126915191a159629a4b724ccb4e9593d49fb2c93568679c49114f590d245d3f3fd22cb22e2cf179988329e5ef55a849a34564f2ad09d8ec51a0c53913130453c9ee519c6b2b512f46d8a2262e49a455f410895b8690cf1f32c678de4cd2e935c853c7c932248fa5e67899a7e9d9a4b9cbcce47d2f33d26b90c24e8f723e65a74b2c3232498cf29c932c912af5289b224164f633ae45c8a3448ff4d87fa5f592be67538a75349f9199dd663e6927e2468e4ec8f89b97d8c3dd5d3facabc2c89d244a532b2d6a1d45195e226af3a91316d6457926b90513b9964995ea556c8451893578a088ba26926919e53a2eaf1366794ecb1174be82f55a87714ea09a49332d3a093909649eaba32e5232e326552919282f5126a556b042821726f2b27917281041ac9d65eaf32d6a2e4b712f539a44bd72932669fb2c53c9b618a71829b57e5f1f4e8304d20d2cf4da8ca725e5183ccedee29e26af11f4bd694e8935395eb9468a7abc32b048f8afa79ec4d8a7578af329728d29e4cc8fbdebec316a29c77608795794fa5cbd4b01)
(br 75
(k 8 15 0x2acad2e45594e405726915a5ca027724c5c95acb1563dca724ccb1267bc454a11f80a746592688a957247cf732c9f8a59ae5e444aea4b218fa4d5ad31122b48d2054e0e2794992f4859e1d4ad295ee1372f0cf9dbdc3a94f130f2a580abc20c9b1c6d24452111357c2d1213390c7c999218f9a44863ecb4e857a3e97a054e172389968717244c859e144811c51109da3f21444fa5c8cf444e248512690ea485121f5025a50938abc84a422a71f4aed2cb7b91f4fccf0a72262633deeaf22626e3ecb80ad489844ab5ea0d265a74a710ecf19623e9d349ad6a03d8d297a9e7a2967d949244ce4226e021ff4b34d333ea754ac1)
(k 9 15 0x315729d11f23ecb4e94b3dd4eb50a715f3ebdd014696a2049ca458aaf1ee3dd5e1218fa744bc4f519115055ec50d38f853c84a399899aaca32d87d45d5eb59c8628a329d6a6924c5194153bd6968914162865ad5ee2d6022b423f1156bdc48b15013685c9dccb0ad51a4c948ad2d489a0b14569415586932d6af715632d6b01a5857a3434ad47ba3e5b91f5a8b55ca743daa61969d618a3ad448abc44e8e7ba26821ea1b5728914644d5e9188b16733f0c529da6519ee1729d224a71dc93186cb90862a8c7fb4c7fa9e3fda6f7888933dca722290a24448f244ca348b155e30ccb2d4a323e65b4caf0c33f94e0d2b525aaf448af1258b1113a1ee51aacaf448a32e6af62a44093197b86595ef715ea7908a7315235d2167b94e2ad1228d8a18665ccc97a9d0b908519a4155467732e034b278a714eab30ca5901445ee127212bb114067ea318a61849ab4c33de222b449ae434a9c5cb0e4242c49cbc61c7c9ba9311b48aec467ed330a944e4c551840cbd1b0f7468388f780a34a527d741c4b93d53d468895289329449a058b395782bccb90ccc578539468107d99c450114e29cca5cc849f5d01c521539a4cb998834cc9996d461132128d5f395ab3c5695e2b5ea2bd6a0c218602a314ead0979855af50a715e7d94a02b513d5399e2532f1264ccd353cf4c2a5ae8691dc9f9fecb0a5349eb0b04f528691dd47010f5568ad52a4c4ed6a529266590b4bcff7aa9e96c1)))
(br 59
(k 9 15 0x212cb067ccd96b910b49afca0a0225e8fc04eaab13a2fc0bfa59550945526f70cf3de1299a5d5a52cbf12661bdc32e669752b04449332033f3dcc227e93454f707ba59f7015f87ba02615c87f24c329858207fa5c04f76184bc7c4842ad06c64867e3ecc360c545ca1261bdd5a112155722fcb952ce49f9820613aa033f294c196880cfc7db06774b057e671f10199cecc253d3f27f3b7dc553a1ef3925f4b53407b4bd3261bde7224413e5f01a5a94a0830d23291134107b4cc0696113411327d8a524587119ccfc309f61733b525863ecc38088927491a0c558aa309151844b155645c8bc542f9413fd9622f3f47e024fc7fa3e9792aac4498223f018aadc27e4bc964245c4952f1f80ae53a2673f12f1f27e27e8fc862a6092e6b11e4d90b47d2e7911e499351d5094bbdc1266152e7e24d82212f747d2e4ccfb45c8bd04c38aa8d5ad311a154cf1334bd9e814e881628a50913d94a7512252b1411a794d932cfae88908167a3467912a514a928891131566a929eca54888940a74505114486f1ec3da952222e274917dcbcf740b1672504d34cd012822ae6684bdc55a248f9099792f197139f8cb9992f4cdeecf24a4cd092672540837c4c89c25252ae4beb6af88daa9a6a0cce029d4b93358c53d3b4be82275012fe666f0a34898225e51d6ccb80855d8cc09961d5eb33a0c5c28cbf4066658e2e504506670107b2a9025295b219fbee2aaf)
(br 87
(k 9 14 0x4696a9e9ec5ab3c7a96a8913f3d982106a31254695a62a6d9e0b53ecf6c511328cf7468419553a3ed8a16f210be5bcf56a891462329d4187d274c54db3e724f13a8098a0f73ea74b525626e5ec5049936fb62cfcf6505012524bcadc5e6655e264cc3e98b417be04899ef3913f0b727d5d6b2144885a0c97996243334be175f24289856d04569ea791365d1254d93e5efb679290a35a9ea89609cc6784994f2f11313112f746890d551912f4ae8a27f139ad044dc243e92f4dc953a2037b47d2b42c65ccc9e8ab44c4c418f648533278c61f656f75aa5c09b99cbc606b689a663de7741b3925958a7c2c1a763077334d8a334c7b26e7634c3049197c66376724257c51a42d31d8d349cad4e2430b1564ccd325ea31ee768dd9c3d95646cab9ecfc908f711f2128c772b5a9334ac16b4d56642a0cfdf65045589d10626da6a72ecbc809013ed1a2acfba0a8e2f15)
(k 9 13 0x32c932ac8a895c558a8f89765a9c29c4062b1f22af58d8224f6a707b5383ac55571f11e67b2dee1eec31ec21e360e2ab1ee7e1724196def1f19ef5266485139f91f19f3327e5ccf5194adeecb4bad424d5a3d4cb45d4e26cb712f1fdeaa78d8cb2b4930b5a0a3e65926a77b89d11216e3e33dea4fc870e21852b3ebdd96b54bb043149d558ad23eab156569b67e29c29cb78fa742ac7ba9cd22aca77aad51216a9d2b44e8cb5a844cbca0cf5eaa760897a9c9b01acd29d2354e182a74dc7c5585c9855a53a4c558c147c11b4127cbd4ef58a91524c61c7ccb11af50cb4eaac80ae52ed30b7112c18aa0222a9b09e8aa9d3a3dccf28315568c14fc4493b330894bbdc4bc9e29dfe4fd2b3fc5456912cf5a85ba344545c98676ad4989b225391828b94e61c545b94e29d868d12530a2aad0822a9726184e9134d5653922a67c64d2b58f8c1032ad69a60cf44b8ad9fca4448b54b9831f097a2ea72b48d9a6b5b892f60816769a9c9f2f0b543cfc9f98317a0c542772f47d6a1412d876b53049b99b3deaa3))))
(br 139
(br 69
(br 96
(k 7 11 0x2962bccb93ad4aa86152a8432d3a14ecb2bd6a274c352c644984f538a522653cb453d2427b2e964cd2915f0b93ab4279a628caf328cb4e89b27430d3acb236af5a86588dabccb939954b0114115a9ba372f5387985829e97370af9ea5f1b80bd429d5e6593a274a5509452955a4bc52b0c295424bd5f1b8084be031b3fdeb15)
(k 9 15 0xf511f32d5a47d729d085519562355f0110a9c92924f114e4ca48889a5f392155e52c80a15a6c50695b90a6294b49cf515647d015ca144cd2717255ce692c551852ca37a92765ca44bdeb3325e4be671f23610b1f444f532e663d69693cf56a23e49e7ab517240a72c511b44e22a0a422c690aae3e80a155e1eb2927a32caf94a22444812bc2ba8dea5051189b142e4ab9cc7c47c5ca1546579351ea65a5f3d5ac067e8910a29cc3659ea14e5ca7f1f10b44a1461b2e4254c8d30ca788830ca7a5bd461b2c1ad1e55a16022b4b927409eab4495a13d3f5cc7c5ca7e48869156c388b1447c939791a1eb4b61c0546089558935cd24979471f32c448cb62a443150ea108d30e7b11028489559731f3485c84f2b5571f97986156569731f85c85a624efb153348a797a168f18a539f71b27249a021d490a261662aad5ea51217da02173554fe3e4f6224fc2034b61ae4ff6594127e406373d0ab32ca7948a77fd2ca0853aa31b80cbdea5252514a5051156d14979214be3eab0931964f9fa5e4bc6595b218fae490a4aff698b9404404fb2f92946cfe0858dd0495a02c3479ff4905ccfdf62374f80c445588d4ae8a27aaaccdff1f122509021c491204d67d93f3ee2217352e5f1b08197aae0229e7dca4ab3fe82f551901504b92831b272a8a8246e024e429deb412ecbc55abe46e824fc53caf630af1b7da8c9489306944ad4ad5cc855f15))
(k 8 14 0x2b462aac2e602569eaa3106698c55589cb1596272c525f017dabc2adea658ad2d4a116a4d4c24e67f1f252a089fdbc1fc278fefb53d2ea280bd546274c50a765ad409ecb80a3f3f6985a941405ea4f47dca702a33025ac848ca525067a9f901b4880a7485ad643270fb51a269e9194f53a534a35a91362ce55e891568f840636ab7a85cbed011722251a5a95b49106af84493d571f1861fcc37d8b52ac5ad2e0203fd2d6a43a0bd54628c24ca1a59462e4a17d9452ae03490b9519360ee2fb0d2f55c7da6405411ea2ae0218b3909b2adeb412ecbc2e48955a162844ea24b92b5f7212568d92b494f54065e224f54051a404f5a092111280a3444d05f6a357c5432d4e5183ed46b5578a32bc29d96b58c851546931a626d471f0a713da6cb136498fb51abd5a2b425f27398fea709b24e5eaf27a8f8ff8aa8deac1))
(br 86
(k 8 12 0x57926a709d2e4f71f075ae897cae12f712f4988ca6f5d7b89332c8cbdc4f52c976992914f1b57a9432d2e52c65bee524dcb51865ac9c3da5e3e09b996559ee2632d2f097bcfc24c89abc4eb2c5399689a3e41ac847e273519657ad48994e753e865a743acf45386520597292270b84857a9d1b3fd4ac123e1271f3d91f6191f2cb259784bd3fb6cae522833b0d39d9972525e34e76556671f13f52d86a0c4dff15)
(br 90
(k 9 14 0x1fe49e3e6595ea71339da3e2d9969d1968fcfc215ee23e539a4af32d4a32d8214f3b32e2a093ced4e692bc529274eb2d9e0a74bc7c1a4af4bbdc3dc3fccea73495ea515ec13ec642bd4e658cb15c7b222a991bb29a50b8fa2624eaf3fc3eabe578f77fc4e82214cb4fc4a64eaf33df64ccf712f1f4543fd1b5392ecf23e67a367f96c28cab34a1433ea68dabc7d99e2cacf9b8f71ee2949793b3ea63ddfecb8ca242ad1223d2e49d15156978f88f26c529ac3e91b2ad4a8914a44b3d0a5944eb0d291820f69d25e7e11240a5d9f536583e912ab0cf4bc6c3989e4bca55f0114a4b8a31ec8f9a43d8ff34b2d3a13b7fa3e970d38f9ff150fb454973dabd4e0f697a8c9711f3fd4e19d466909e51a144bb2c2366524f430f67da687b15d019f8451a43da8e409962aaf44857c8899d4e690d644a141eca99a52ecb2a625c44a44f6428654cabd9eb9)
(k 9 15 0x404a111320d0144aac0ae97987157b89fa2a5f499153ed1267ae444a022131b5093f25c47cb2cad2faea4a7dc5442e02afa32405f68927a92a027db3d72af08906593a2b0112f80832c650165a9c5560a8aa858223e42a029f9f41417fcf501429158fa2432a0a4288f97e7e4bc2acfc30cab1f226ff8aa855608fa76ff8a8931a4cb67c643490a22a692163265a2460a2b015b85b9f6691a68f9ec4290e498895b88fa8cf661cfc61a0a4144fe768f9972569a5c9592f8ca3e47ccb0691ecd324e8e4bd964a7d8a1cac284cb3090a4bd1f3fcd31961c54cf5ca748ca0240489518a126611530cbd4f19143256987724ccb11b3fd4ea12768f99632df63eccb4ec05824045395d3ee7a4564a8ca028f0cf29e32428a74bc6c3ea024991940480bed12ab5788f89d7bc64a111f32d3b01618cb0de32e32c32662333347d3a4644f4c35d27ac37b93f4bd1f8089295f4decb1f1252fcbd26a31ee8590b1bebe4567e284929158ca4e5e3ddfe494c30614994f5d1421ed264ad1965a5c518893d93d224cf158fb4d72a5)))))))))))
(br 122
(br 105
(br 138
(br 81
(k 8 11 0x4a51b2ac979c45396a61a043f92953a848db04a7a3e42438b1446a9e5e4a446c04a69fe2d65e61b167ea901ae66c34a88f2bd261fe8b15afb1337fa56254aca5a5f9fb0d120bf5f2574f2572f53b1c48d0263829c896388d40abc1b54e5498e55a3e4e30445aac53b1e5ef914a4a88b569521168d2d422cbe53ab4c214f3b26645bfc2b4872354f2f08b4692a4bc790f646926615687f25e8fa2d6b4138893112b72a48f87cabe5ea7186950fe4bd4e254418e289116a7a0ad49da5e30e62186825051f15e22c9f2f53ab5021ec8b30c7c8f6619fc47d2f40a9ca09f229c8b97a4c4488929d02186811ed2ab50be254fe1032f539414bd26ad12a4589549a95830d)
(k 9 15 0x2d4c1156f90c1528ab5aaf418430a254a29430a354ec708f5691a9f88116aa69b45494d2055e53a343fd2e53d4ead818a92adf229422eb2ad15e53a345395614e8b5a84794e8126299a2d5b4114ec186899a5c5ad44236663f87f9b6b33108f24d5e55d057a2948d11a5ad0452b0422240a028d5794a55be420c8923d5e31422cb588a2556bd9e9e429d1a9f9452d53f5e81e54e8d0469e54ead2121e456984c199af4a90c311aa7989b43155a29d1a294ad368a72b452b06668b11a504c14484791a8153860a9d16b58686d057a3682295830d1563055206d38a354f457c8a1141309828916a468812d48da094220c8b60a9c235525295a5453d1f28d539ad8f2f14e528a7a9d6a234a5097a9d0225ea760ad61a2943686d97aadf24bc529830d18a315014794f4bd4e6d14e8d54846aa47d94244a942ad12b563a1c1b48d54899b1d564b4bd18f3d2356a0ad2de8a63b045586d548a963c04ea116ab08b5686f21480a2d57331566d15a55b1c434ff31cfb608ab31e8280ad5123ec569822564ae6671405566f21a42d2f47d568b0712948591a80982a937b1d2622c22cc31fe8698efb60a947dadc2dc7fa2cc3989096090d1870331e82216a09828b10d85a82fb10231d82c3acab4a0a025a4fbac9015067ab53f84a4daa1145248fe4a4db3115a8db0446e9e8f91f46c0c1b41fe7ac1a2be41246d2167f988b5a0845ccca0ad46d9783cd063e4f4a0c7c2d67b2f60c3430616958fb2353d3f8732d4236626d479015041a4e68f93836a34404da60b0d41a78a14c54114ac12626d97b1d4e95))
(br 132
(k 9 15 0x2072d1b497c34978a35b8a357a344a9461470d97ab44a90331d5a0dab7122af2ad7a548c723482ab423d2f358f2bd1569498e9549895aa457c0c4787557a5ebd0955595220a7f4bd5ac74b8a91053fa5ebd09a950fe25c939792ac760847a542551e25c8f31e5ea90bd4f69e9792f0bd488da8f3aaac0833acbc418933ecf4f20e23ea460aaf7cc2c6395a4bc9ed7d2a4a495aa42972f94c3439a4e54b1c94c0cda2ce15e7554c34256819b51b29918a34bc9794646c754f41b65f294acac94a7a1b53306d9ecac8b97c350310b4789ecac4f6570baf90b2629ea1b1b4ac5750d3c90d94d6e5ec74b84acac97b1c0de4d97c342364d4a8c797c2c2684acbe1a57d4f0fb2f63cf58218e436672f18e319433d10b31e5e4e49718f279ea3423e5a49d2d436663052506d2ad1f279ea55f2a708f4a9460fe5aa557a2d425d374a6160f74f8d853cc5073064e9563846abcb529e870b529cde2d4b73fa56070112f2ac36abc9795e9125ead86895a1aa321b2f548579e5050af488af2a4a12b4db2f5e8ad14e1230557c0c436ca5783ac352b97aa48288f97af6461c4cb14697cd50307955af42a4af152a34892f2acad28c3aaa4e30d83853897a4d468d06d5151e4390d5141c51e6d9790d51aa41b51e43849e7a8f51a85f2c5)
(br 150
(k 8 12 0x9186b1483a1b29085639f30114e4358a2165a90b60a245a943294a89498b070c3949418fc3547590a09230d94830d522a5470d6282556b0315e6096ac70c13e6328daa602134a54a47f262405f283a3e174b08f1225a8912d63eab8585a9830141c5a98257c2d8e11e2155657c2df225229df242cc529ec212b0b3e6729116a29e8fa554e42c7ca9d4ac186cf48588b0b594aa44a5524e53f45a444588b4484f27a52a2d4ec1868c10ab45c2df24344f52260a9c27941ad8a0a54469ae0e7c86b0eaa706b53a95830b63cbc8fa161165a92947c9ca630b22d4e9123e22e16c1868c542c2bd0b48ca60612260a9c9896a2bcb514a98a9d222b43fa5ea760c2c428955ac058e3045795618eaf2ac4c64e31e4aa7489830b0ab42c05f305)
(k 9 14 0x638c14f5f2a731455926252a93e58b071263e54e15aa962c44304b547d2a29c8d304b551c042a4c17c83065e3055a4c498cbeba2d4c19eb1c8892f4f662bd15255925579259784058eaf2acc19ebe4f229c53ce4569010a736cc6baa920253ad40f937a9ce63e50263b052b0b12229d825a90b31424e1680b042ae1680ad57a1561f4a2cf54e9108153b05f2304b5404404fa5797a60a4c3e4fa5a90b60a9d8f050b53054e42cc518a4a87d314959ca9c224819ca22b512a25e164bd0b47d3d085d3d2f47e729553b061a4cc4c51e1f48957c2cc5080ccd2e1013fa656ec10959c8a52261626c9f95e479370527a9580ad57a1829716a8f16aaf12e4152f9c857a9e97a956a1bd0503f3590d37cbd82a714e2556b01638af3044350635a5c60a225749712ac185860d3d2f12e60c2c60c7e1aa729a2ca3a9b436d358e5ec0426297a3c47a8c23e1a222b529cc3a6a1cda28caf23c86a1d4ac554c6c8693126f258585ac960221aaf18e36aa45794eb59482356b014393108fb0682495f229c7f47e630b0a7548a0a24a75aca48f853c6cc76090748d295ac052a11f3143ec2d5e216af47d4e9118a43652b514e98853d3d1f85b060b03))))
(br 99
(br 138
(br 70
(k 9 15 0x46d0ab3222544c257d22a5023e2f4f3fea24cd2d19ebea70af418b3236831ec20d5e8b538a52b423e4a41aa452d1b4ae322b71b2835752e164b509af92b3e6a2a735cbc5a853d3f45ca1a59fd6656835acd528714e142a714288accda08b38d0429ecf115a8932b447a8449c45529515e7d986223331518d9f635c5cc223c44abd262be3ed4b8ba3c95abe3e64e2befb52e2eaf2665452d9d84f4db512a636ff236a595f959392b4712be9186857d6df32f53a8c928fb3d89da96149a3c950945e1645e36b3212a594b109afcfe0e3ee367b3f81854650954929390c3250619c9c616af14620f3f3da170949afc4786b5181aebea5c94714988f2b45f236579c44b9262868f2927cafcf64fd1b59c94c223c951c44b86b56cbea32cc494ad1c4c27b848a185996a3c9694947a556a16647a964b9532520e15a61a493f4ac674b485a5709af97c1ed6a54a558627ec324a4aa362a6128f17eaf2de0be552be2e54a8df61fca90feb30ce95a367da8c338e293038cb4a5c5ebea7951071a5cb51b7f95f25e5e6b0675a8c27b538612d4c318630e5a33cec2d4859689f95197be443cec7c8bf4b338a317471849ac57986538af5a93f4be127b07b47888cfe1257bec5562e5c549a8848c363254c6d06b1)
(br 84
(k 7 13 0x25e8728c1fce23aafc43ad44bcc3439465fa1430e62012c73accc4eac36092f80a5442cf90a549cbce24c5013e50a29cfb14ea38886190491284979f2714065a4047cc5d092d44bd2aa710250a02c3a69b41252a0de53a54e2294750ee7da556214e1fca31dd861bdf69560c3421c95182c33f89553ab43b847a0d7ebd)
(k 9 15 0x952fc5695625aab4388b4aa245e8ab4a8a514a7b25a84aad7e93047ad4612e830a5cab56ac45094a444fb5694122c2d67a7b13d445663054a4455ac315afb4a8a0c1d171ecfb5f8255861f2a512b9ea54f629441a55f65d12b1ecc22948f255f6ad588a70d23e5221b4ca44a941b56a3e54a12cfb0f9259f75956a1c528a52857a3e47d9ed5abf22e92892a5cc27d9862575f5254eb1a89fc22cab38a021f22f6027153899a2457a4c4cd1223d26a51f61ec23a054ead519651124994f4120294a834b0ab22d124994f2f15a558599826f4994f4bd4e550fb1829fd2e8257d4120294a834b3d9fd2a2544aa9c3edf22be822bf01276f9504fe3050912afb12aa70974194e50c832ad2ab5a6917424a70e214e7b2ad2ab59697418cfe1854612f093d9f621556204969ecab53ab5632703f9f2a50feada78b5294ad7f84cd1249a94619f6998692054ead5188d8a57d9fc9da4d7e12223d6a1f7274b50a5d29a388c152c3425c8114e896088f3087dd347ca950aad5893324c5a97a8340453e364367695a9c224ba29d7a29d5a551412d47cccd124246111eb558886a4aa52f52620c7cc9c56984a34ad4e7197c6455891444c1528812454e12223d43251167118622ce289112408f6458a1282892a8479ec8b38a9c568a52b64a38891539ae5e29261a1452a5e2931b478ab578911428510a5aa3e5a5d1825ac344b81850929ebe973f90946c8547ab562424c121229d824d2944255a0c3afb054a7f2724352d94cbc7d92d46c8ba586196a2dcb45ac26be18645ab4b5212b11c84252d3dad4e28f4a8b10614792ead0913046f1868e979f6a512e4886f4aacc428434de7548aac25485968715e8a50579c4c2bd9c8c186a4d7f0b)))
(br 132
(k 9 15 0x2b6af2aca12a455a6a939529512b3692e3d95e5981b5463dd6d7e8d15f4b9f260ab22bead12e8d11aaf5191b4655b11655be48cb065e20b5106d4a8ad82cd453e367dc9c5452b46d524c64f2f9491746c7d8f67cc9c1ed2a46c2d4d717a88609a4f91ee4e7f07b2ccf99c85f1ec4b546b31f6f9938afcad1b4ba367aa71565796657446be47c92ebd538c12acb32d4d6284ad03fab52e49d7c2857a06d989cd5a5aa3c509354f5314892615a7529c93a3abe0a1d4989824d15a4b9662ce527f16a2bea72b4a998a3d2a2bca90e654ab45495a9711ef912ec11294aacc5e8a9358a92ccf23052a930bd2b48d11a9724eae95a9e9b66225a6d1f48d5984d0fb3d60899a3c5497a5686b469e5f2a79785694254d1d3708d2568eb306197859c94f94bc3e543379ca4d7f0b0ab548ab50c599fc55c9c5395617f2d59c2c8d93593a4a46d5fa690b96aa52a4b44082e9fd2b3d5a8b512e4794254cbc54942bf2163064e955ec04304e646d0d4b83d9750d3f855cb429aa73d9565d938c124a389832d27a60976164a4c118292cb55229c418e29720e4b9528f04ad3f3f974714b98225d0342ca693f96c9cf6955a8819038c89593d343f87b3ecab938ab54c1cb32169392712647c2e4af913d85a3220e4e42d274a92749b04fa24e858fe952161ecfe8f03cc2df24aa1a9756835cacfb24a7da1693be439a4e5f2be978b68d83891f5f4bc938589335a5c9785d4b67f2fc9756acc41d0d4ad0b46d2e24c950a9cb616f9938af819ed1ab1)
(k 9 15 0x15ea79fea3041b06332f2fe4469e2d5fe4451a9aa4f3d0ae978b34e51a1199791a91968979ad192924bcba534b34ac9d6a0a37fa5c7facd532916a608ff415113f896c15119383ea5a9121a4ceba25b475469ab514a538b54b841d7666c18c859a342ccc1a796b2d2221833b183478cc3552b10970c34ba958220a975a8b31ed0a12eb512f54e5a17f334debac18c8a99fca9a9c0ff05254f625d6213d3f9ec41af67eb514625e8e0f658abd2f5393d0fab127ea9c14fec19384dd31b29b453986233533ed3494a9a2fcffa98a7986539d4a7d4e5f2d17ebd54c043c89ecb5374a8b53060a21b3751d1758855ca737acc44aac3d88b2ba7b59d2ca398259c1455ac55e2d45a952a714e29ca6214a92d4d6ab11ec31379ca028b042cf489558c34b8aead4f75b14e9c853b0d53311394aa020922ecb4a911b395396a1be2e272a7aeacc4b9663584ba9c53d74f615a579e4a545b065e22ea525cc110a489827b122244f697a2eb35fc2c5194f3fcd62a482946af122bf16661851c6c7b578296a346d45fea794857cd63d9fe57cb51b434a88a952e5a608c12a296a95fe20c5396a7b57c642a27ccb62e86857be42a65aa517ec18cccca1a4e5342ecb52229c671667d4b49dc3552106ff106af5aca5624b45292d534bd5496a07b52cdd831905faa4d7170bd549378ca4e53d2751e5b1b8082c65af90f2a891749e5ab3080a5566254a912ac1499511e43dcb493125a88b14165ab33fd7c3d917498910c1a3a4e0a58abc3f842943393051749afe1703)))
(br 129
(br 90
(k 9 15 0x314678cf404feb30fe2bf0146892acc6791280a2c52a0e1611a8b2058aaf03da348b6286f24a1cc8b4962e4969eaf33e16a715aa08b326eb24346d2051245446ca45062b4f0da54916ff1196090da0d654e0db5d1532d0da54a3602102971824096629c9745c6445add9e871660b746d062a25ac14a42362a868733fe5b4144893b04a7c24224c185a3e2362b4124f29539611fe86b049688986825c8ba1bfd0d8ad04a59615052e5ba4e85ca59e0cfa5c945999f454545664b5d13727f1b92af4505612cca74699f2d80a541ecaf948aca972967833d1652d1b296288cb3c2a49ca771945939578a784c5456856a9cba33ec329408459c48125a8925a458c222f2915f1540a9c408ff2055a117192dd5986a5acfa090d47c232ff8a9198fa9c8aa1a96a4e11644bfcaca0632cf6091915e48d29678c51036da5a3429cc31ee52a0929a5cb602a328a44844a4421aaf9cb061624693a1a24e8143617390894088b48983196788b24419ea79ca058a0aea71164ab3c628cfa98cf19e9785a042c2959690b86a46530511a43460d7484a534d3e83eb0441b3c7b21a32e9a891063da354e11216d6f0d1128b84499f4580a35464043da9c50cba834b9254b46090d0e6ff9688aa4a3f8c14b525b6a6c4b52f2710e4188ab2cfeb79fd045ba4e25d3f2dcff0907f4d87f42d270e6cf5390d2347f8736797483a12714b88720c2d986175067f5bca52a28c9688192a5c96851a1c38a5e52ff14a468849c61a25c3e8e2a5969fd52b1)
(br 96
(k 8 13 0xb133ca5a0a5fc2c98c5c1b49128d9e85851b3c58afe671926228c4dafe3214f3182c7c8c84dafd6249d174660206d829bc41926bf8585496ea31ec3e9055e951224b140a6c414b1ae9222fcdb0b8fcdc28d8682836947311471913736a5b055389125a56a8e2a2549a94f9ca5b052fe162f498a5a5b0872556623f314b54e5797e6d25aa3809191227d17ead0ae5f95f2d58c6c4c48da672d5899e25444ce42c5522f44594e6d5bcc63e146a725ab10a73d91651b3e324cc5ba32a30a99994a33d330b7a08b761a8d2b2d1419982a54f1951ab44aaf62aff1fe4163e186a92dc952fc459862b445a552610319246a0a554ea38a8a0a9caf23e9514f2be730529ea0afe1614f0516e85afc1eca58c88b5ba8d9e0cf47d46206671912f0b2946787325d862de129510b2de820afa4a83338c9f5630d)
(br 84
(k 9 18 0x96b15152172910b94a2a810a3abe1642e520e2569fcaf3fe2a1fea72bd8b310811c4da3fcaf99896ce4ad1267132cff5125a1967f11aafa6c0430e3e294619b62a1f27f538a70b353861ab429292c6d0d5994253a362a809fc53bfe96872c28f88b1666f4992914b98a530b07fb0c4a51a61d2e63153f8732527f262a9c7c297318aa52ff539152be30e974d4b6029518615e5a4695a30e1a4251b22a84a36c311716652d3c5292ec38d81ad866d39cb4284a7c6e2a2624092950c5501a5a348d98a25d2357e2a206523148dc5529a5ab48fa52628b29871598c34fe11a6122ca589b4bb0c8faa21664ba36524ec9748c56d2e2aa714e618c352b15fea32362a294a969d9ac9da9a94a1220e2f1b469f215b252544a49b5113b4a52b31618a2a6f6553c98c34929399ba2e2f4c32ce9e4dc59d3e1a7f8590930c39cb40c3a692e5292545d667f8da1625c399b4329fc8a8e65f515328aea335a348d92e4c8814daf6020ae85896a95328314a61932a30a24054a7ca6d8abf09b1669194832e52b3a28cb1f29b2ce1210b4510b1528b090a5abeb325e8b250599f257d1442d46328489f92e7cd1551929610a59ba472514e3f95ecb94db4164cb94a621971730ca78c89724a8ca5216c578dace8a40453c646598653ca46194f1b8a82dd2c3f92f1b84d351a26ccb0af918c32cc52a8e9f1b15e11a975f9cc8ca52146a525e9610ab325eb2ff969291f457a324c4719688d8aa9ca691b4fe8a4a44b9c65ac315e4a515a6c261ab1)
(k 9 18 0x67a0262c25150264a59691a56a2c56a066622f15424da08b1ecda5729a8148ca46288d11b154b54ebd9153f8a70f6c517a96c2d231b049b1612424fe2173108d2b62b4199841996458f6c52730b48c340cf809f53231459c2d5a33cc5103155e89329c1256636984328e6314cf248930f6a7369c453a041b636399030146893224a733c3db145ea1a490da5ea363161a571944698a8148d149887b29ea228b0b4285697b0b15a50b3cc50c58d87ca6233d315ec2d02102ad949fc49d2b4094262898d152746e160f685ab6526d848f91163db3c8689b20e36424f6c50ae315253dca41f68a2ccbd4b636131a9c9e522634f86c2d230504b4681bd5f1d8968d5988d8098a498c511a4c9227f040b1522831313e5254569e94a1a9385884af48a8c584a668d102851266293f4357a15c6f40a4536bf0cb26cee4289294e8d11a612141432529d1a869fc10a30a350206146a065286cce2a21494897869dc49a665151a42a06120fa0cb84d361a7713622a8d418cb538419363da361212618d963dc24fa8148ac433cc5406128a85d1b44acda45a34ad13347d174248bc049fa963e64622ca7a689b8bc551a11a186831556a068a1b436cb48a859297358488bd2d164ad4b3693911683a2f15256a5c25028d052ea2818a85399e8184ab6524054d4b4a525a15c539ecdac50f6ad08b424544ff178a8969318ac5d096288bc54408db098094f45c8329f2322f4b53a344251a96ac63614ec511f538a722d8a9114f538914a54145c5453d5f8a8835894e4ad9e33ca75688d07b83a44b162c261aa3))))
(br 132
(br 87
(br 134
(k 8 12 0x11abf06146a8c11b6d5f8ad51a4c0c2bd204914d86d22d1a07b2a6960634dbe6675f3c894830c662aad2668d8b3a5891a5f191035f8aa3546a7029d1b2b4084c9029b08122cc28d08aa055a1ed1a799784dcbc4dccd2315b2b51b3c5484691e45ab4c224c49a3422d1a54cbc56867a2d1aa3388498f74b4e44fd1545a8cbf48b1425e5651d3f9189b998306671912fa696eb51194c6ea515152d69a28c731ec9738a350226c455224ba341748f3c91a48b14ee1f44d98a7114d99b0552b1)
(k 9 15 0xdac529c42eba52c5a91a56c54da790a708346c04da608ab2362aa311a2b47f1268d8a93d2fc4695b15306161f4b517e1b5468d8089b2347915a52c51529a5c551aa3538c10715ad3483a9a2669b609f424cbe8d58a04368a8a4e2fe6a4d616912d4fa2a293898d2e6aa34691549c85d2d5a0c63fa166d1368597e7d22a28d9e414bf85ab44069611785d2d7e296a7405468d408ad17e8d0ad235175f9053ac2c46c04409053e88ba8d1aa78dacc316a6858a722f01468c529d01046d36028bccc5b14e498ea6d9788d1662362f0b156c55f8750aba69827d23562a9095a4a49ac4fa2c50a106410823eac462962714686794e8a9231c5628d21648ca5cad627d20a414ea2bf1714682c9d4e20a51c9d9e136489f4a5a4e92a35635340851a34ad0ada59fc52e0a5f8bf498569e448c14eb0b0da82a7a54d4611b2f1f656a8e66a71961067dccc52ce345468959fd33246978cb9994f8585b95d14fab12964bd334f531418792a49883d94ea19e9b6c20fab1256256a799a968da2b151e24c2a4fab108f284dac555be44d84c93340a6d4e1029b6798a33ca5a5f0b31457d2f52e17251563f88f1fc93858816798a832968b92ba288b3ec24e7b40a634ba989ed8454e97318da9cf249c60c6c52e4a419254988f2a6811831b53c2c083489375340b3c48b160a26d1b22f0b13f8aa4c23d0246d1a4cc044791b4691b48b157ebd))
(br 96
(k 9 13 0x136a9136bd19e53a2ca325e95a2e45d4629f2b2f41f56218d4ef902a6ab6f3f97f17998ad2f50133c26d2a54ac67e21649d622c50b8ba548587d5886d80aa433d0b3a8a79e8a349c3199f3358be49ea161d53d6792f80af66e7312e4acf9297173fa5e49e7a17f330fe3aa7b2785882c9c56946f967815a7f8bccc45e8298a9a9ec9d6222f3307f4acfc9f91799ab44fd2abd8aa0425ea39589e9fd2f9982dd469502063254a8e5ea716a1c55a0815bd2d3318cb6abe5bcfd2a7f8a857e7e952d456a8c8c9525f87d095afbe4ff335883eac48b038cbd5a5a9629711540899a2a8156a8d9f0d2b62f506186b727b274a82f60a4a97e7f8589ec9ca916e599275184acf4ff170955b92e4c53d3faf6022550526b3d12ac30f6858a92dc8b24e7b42cff4f054a8c9726cbd4e2fcb71464dc5c56a1ab307f3eaa4a689b2de7a29a868b79e9fcc616e7f27b279fa55631b)
(k 9 14 0x25ea7314b12362ce4e7f040a9c4054e8b9392e51b3c368911c52a2b502204429027f8098a49c591b493a059e58840d64489034b4bc1666b46c0461946c516e4d9464bac5522cc48a6c4f5254a8b2a5f2535c0432e4e1ad2ecf5ecfc40a161468153851a059e223152529e8914462aa711541c7b1865f20eb73f92d25e1ce7e47cf52eb14a846c54919661468d8aa9c30cfe45946c50974689796ac55225c4ac5445502414398fe4bcf622a7093a9d160d68f4bb3d7b2b1564d9662dd273989ba973f4584f17c8f5193d22b2f0bd2564e7308f4bc1c51f4b8aa2c11e8d4a95208d8aa3d02a3538b6a5a9e91b23c808e2ab8aa2d8a1cc23e0e2fa8c17ce6950a3a6aa56217ca5a2c2c63645adc236958ab0c4597a9b22a2f840c550136a8c93a2221c954295a51accff171224cc40a8e82046cbd2e4bc8151ca53d1194094d489411168d0815188b46cbce3155382571540a8d9e19e454cf38a2d8a2a44be3225d2a54d3407b17ccf46c55464a952534a3234cf4b9c5630d)))
(br 141
(k 9 16 0x8cbfc2f633051665497b1111715a52946c39a96e8cc3459a1a5ea4e434bd2544ab0d6e5490d0f661d26322cd0d2f4952ba2556a7d9ec0af49045cfcaea92555a8697b650a92cc9a27ab32b6924194b3ed2ac33fc548a93549e2223230d4b96bfd1115b155490525b1516e1f6233d5992f0feff08b5692a0fe6930e7b118b849e2a950b71fc9a9ee233d2329ca6a53c3dc467b052623ee332f5e897cc511012ac33fcf69e8fadc4e63f3511f51a0a16a613eca30e64b94645ccc308a6ab5471597c661aa705a97e26caf3ec661a444222b726e2f274a8544fb1124ea8d2453c6566232988519ce924fc570fe8ad24af4ce9b114b41fc9728e3221c7f5293328b114ac3552b112a5f83ea0c9512aa715a4be324be5b49598bf22c5fa96af1622cd7e7f8b89926ea5a0a3f95ea715e56a6c3196a9717e5f49729562a914f14e5f96f39444fe18d2e951224492a20aa4a6c3ea449ca22953f92f4bacc5a95a4dd4952852cf5154a84bad4ad254af44852cbc3c94b1f20aa5abd4e8b86897a9c4f5058fa5c3ca321e69629f39829fc20c79a58a8a9e0aaf5ec2ca690b1347d14f4914a3e964859b67a147275345884f1fe1628c8a9fd6f3d4a86d0a330cdb4d4b5522bcbf15f270b596cbc97a5aff24e5753207b93cf56b3f1314be9a0df272dd0b1fc57a9e7b17598599367f2168b25caf22b2f15d9ec1425d6a4f4fe1fe1627f5d45493a2a7f5ba557b01)
(k 9 15 0x12e45946598af24ea38b84fcfe14f5f27eb749d4695295f25d1669592725eaf25e8b2a293a8e2e7cab457a7a2be5e10b5a92753a5c8b4aaf42c4a707f2c4a74ac5c29d2af92e8c342c4acac5193642d2f4595228ca08b188c9d2b173e55a15e539e44fd368594193a542d4a94b93649d4e57cbd7a7312f4cc6196b2d286ad0c356aa67e0fea5a8c1fd3645cce2e266954bd7aff058ab485a55264f54e184cf256fb232af9dc256bf3d4d8ad1f6955f84da9453e16afa55f23e5410f93faa452d2ab715a52d195392f4d8ad2947da555333458588a53fb0ca0ad47ca822d4a58c87f2fd2f85d2c2cf413e6be294952bf313e5524bcbf33e16112ad11640ad4a58cccd2e1527914e26cb129eae3f89b22e66812325b8f258a248c8fb85a44858458f2a79797ead0654888ccbd16a528242e965049b4665e58ad55e2553150452be45292a2952f29cc345e6229cb50be9da568229cc345c2054ead295f35f061a967211661a9662a91f630e7e4c445c9a22e7f41a5840d056ab708b449233fd1f4bd0205d53a042a8c629c97a2cba715685a9f67152c65470d))))))
(br 130
(br 99
(br 133
(br 151
(k 8 13 0xa515aa70fa56a5a850bd2b54f1513d1170d0934b67a951159ea4ebd116ad53b0486886abe5246e924e53d5447d8ca02b501bd26c194a92484908909d49d61c1d4230423c775889360bdc489821c49d9a4af52c6c3e8a53b8b5a48654ad4e14a774ac861a46c38885608b114a619085a9c62b6d8cd749681729725aa5b1a4f475245994b3b1f2091274a70d2d54a2d4ad5984b54a5e93a772b6b6126244ee13c6f1dc8fb6cb424d725dd236583d2e43250c10daa19e859c965a27aaf5a8af1f495126b923298a4a554e9570e6afaa2ababc92cb55a0f289a2c4c4da7c8ad4baac5393a7b27a8c850ce450a666251d51928a160a4d7b09)
(br 95
(k 7 10 0x932321832913a60c65ee2cc429ee361497bcac808a586d1e435d1664e66e2a2938185e94a2cd39428ab4ed1e4325055d1e2afb093b38614b4bd09d49c0e6e0da930b392cb43092ead08ca4b3949a745795612499233390c32549af68f09)
(br 87
(k 8 14 0x465311564c4c1378a717256c54c1abcac4845687b24d7250d5e564567707135808bd1f29d928bd09332a766222aa12e5319589d3ec992025cad47d0fa126b924a809f53a6f838b513aa10b59a89d215f2b9101ae9514e5097c9f67a4550714b2764a9ebe4908990f2a796cc55b2726280822d42388fb1924295c36ba139aec648a85d69cf481c354e48495cb64a2023e4fa7f212455723ea4ca75e824a5b47a4cab2025c81f5093bbe5314ae4a7b4e85ca3c809667d2728a98259a56715a92542492a741e50998a64426627c98214f138aa2c1d5164cacc4ae2a29c9d98b4d5b47)
(k 9 14 0x3eb0c0a6c334d3ab912ab509da5b214c5a6ad09d5c94222a77182852855a8b0850b54b9171521a92c0ceab3083c95094e8793056612b271835d4954a9312e4896a4552a4e95a12ea52747d256952b65a24495274b318273508c11214650d60a9526a70839bc49d1d4a1823054a2149358cad074a8c11828b50892a0327598928c1454c27dd1c186133720e3e64b27568a89628089390a944b9622032d45461c8457526c152a545e9821154ab0516a110d4b54a4652d4e9422946322a939012552e7b5ea9c20f2d939159e84b64a286bb2140c9ec5490986855285292a8540d6ab3206939318a9272629ecac1cd7a81cde1224aa4cac50cee424942964b21079928791a54e49d87312629ea6f0996ab6be7f098b4e5a574fb15a5ab4e42848732d51b8aa6e26347263377b921243312629ec545693a2e9a6284ad36be64e1a69d13ab114790a2a24ec3969eea5069d251942ad4bb8529fc80a747ca2a93a3af4425f2555191ee61d262aad05a93a6f34e7225a5e9425cce64ea5c1ede29cad2d47ca6208b34e76f913a2155b3192a0f211f23e66f0913b4e5499593141e97151214e54a4f469a75721f49d4b56214290c5454c7396cc48aa124953196be55a22d0924c1ed7280a7439a9d7a4f515203075ac9ebe8f))))
(br 105
(k 9 14 0x1093065e951034955a2ac81ab4b5206c34a883a63271ff031f683c85729d15ea7852abe5e24c9894a7cabe7aa723224284c94fb5c829e6292cb52a4ac919f22154b1914a7c84eabcf63e50b253e884aaca712d92a1297568b92d4495729d0eea4886b04da4b60e950a74a9094bab65213a5a90aaf24a9316a272af3ec6c4ac2414e6718653b04854a8849b4855690912213a413dce4ad214fb2d9eac4538b10ba60a9d3a16a53a94bd3882bdf690939216629d5c8c1212b12e458d242c692fb0b5a4c1c4e9822c6122c5f64b5862746d53cc52a4644b587310fb34909276fb3d9867f12a215464bac44ac9dbecd258861a3caf9388ca6269a78af97a9d5b151214e89d0c39dc55234a853c8c53ced5a11629e073b2432f86853aac1c4a7558930e25caf6972f8c84be4291d6c2d4f649d2c1c49537aae0e30457232848a545486b069e2d67e6927eb106d24258a9453b06ba294c10db15a784991647af6132f95bdc10b2d928ab5a83e8af4c88f5a9eca392d7fa9e9faae462d49d0af2b892abcb14994f4b091a755e4a94eab09d5797afb938b549c274b5a3abc2549d2d67aff1f64c8fa23d6a2749932cfc2156a0d21f4f69d0f6859689d254858a8a760d3e3701)
(br 140
(k 9 14 0x17b3907b579429d0bd2bd0248a22b50af2f4ca568a550b04559f6304bd28637090ad2baaf5a8ad609232853a30460ad448cc12b8b91fcf661a760729095a769d928579f56a29460a9c3ead46093a3056b29818a714a5f8a52ccfa7f0919f56a60ca423caf5a94a2bc832ae46599253ed7f478d87d24a60a7436a06ad84ac42a7513f93d2f41fe4795e7d2e4f659d756a17a4dd0b5d6082bd6a7d1325a8529ac9342af45a87b3ee4648d1b3ecfe9d90c0442849be5821867f116a72e87f2c458d743f8af58bec24cf645a9cda2c4294e27f06d38a9d6a116a514a22d427f212930ba4e4b53888b20582a75e8459267d986a1143010c1848ff2bdf66190117ec1a7a0c534aea9b4f3d891d74286ba98d3d0ab92ca1ee461ee9e2ea9c588af304a15388da967dc9e027f4e847bed092744ae126189722ce214a612d4c3a49fc2567b4b86d2f431abd1e2567c84797a044bd0238af516a756c540912d48523a02424e22155d48452ce509a9cbc539513fcaf5a87d5561323558ff0f6a71563dad5370a76085ec545eb069e2949d2d450b06ba3048a9834f2a2b503ed456a24d835d38cbe9630460a74608a70c28b5283dc8c53c545c94e58a94c14ed749ea722165ec31290fb35579034f5fe2c75d97ad49c95110a5ed14a8cbd392734d528852d566404712843f8dea713a83609294be2b4f8d8a51729d0b94e85fcdd829917229522276721c4b98a9834f182368c15697a22c5e95e7b1fd3aa708f8a8a7132b91fd3a1349d45449b057b090fa5391e1f5561fd662151545ad656f7)
(k 9 14 0x539ee2949d24d627d1ee22d3a454f74957a24a7d9091f5069d58a8490a6e3e4fb16a29d7a4e9ee462f4528fa55e7a9b8529ee9e5314a2f4af4e9944eafe370124641e4249494cde0629eb13ee360f72346d077b8fb1f7078aab440ca796a2bd0356c254e4c4988989ec97a2d5aa78a8a890a30982a520eb50a797af602284ad1422151556c1c4555b310b5919230bda7cbe2b01094a9d822530311b4ad2fb49856b0d7b84551b9ea9e46d034555aa71f60a73dc8e2b0123629cf622df21bd865e9015abdcc612b48d5b0915b1514e5f93d41cbf4a915425214446156bdc3ee4701236819163d83dcad2140d1b539077b92180d4c809ee8a83ed5f0112645a853a3dd1556be48a90d7b8969830d2743d93288a554e809293dd1556b0cff35060bec3ec6cafcac7dbe6124f48193157ab442497b052a9307dd85075ca622844c4f630586ad3fa765241c4eae5310ae538fead15a48509959f60ab4e95b093ee6224c84ab4909f27d2572d92d1c568af23cfa4984ae12952b493166849f27d3fcf5624ac4265683890a75721f76f274a7256485f67f56d54568c12c4a1256ad3f81fdf6c108153ab4b97ccf43f94e618a7a565a2544a8c15ea9c5e92b0949cc62a1833d28e5892622c7927aa79b54f2d14f4f62a608a78f260a9e5a9529e9e9622b89eabd4eb513d8a88b1ed3d5a84c92a7b22d8214a4ac545292ac149af45792332923b087b8383dabc5385d3062a6fa7a7430d6a09d5797aa7254b33d89e94ba7c551613a5e9942cd5e2f67f3d0c3368953d94a22c4a97a8360d3e362841ed3aaf7d9fe0327))))
(br 105
(br 94
(k 9 16 0x2ae028508941e723ddf29124e3dc8f9f22e6329da288cbdc315570b9c91f9692713b0342d0160838a02ab25eff15a4ea02b912a2149d5c8e20db31568ad60d162a22ab93151f1224bdf21c62a60c6445521559213053b01aea2c2e526242b94e8916288f25dee13b2d30436983218085ca5c4053a48a428f0989834546cfe24f3141d1eb72423897280abe16991012027f4293127f011169faa681a027f4e84c65aa8c2c5b9729d03da17394b55ec54887918449951488b930c2d011264a97220e952e63e4c427e7b4d92a479a47fa3eb980a76432518224a1732b98c2c7cc053a8d88f0e62e53a44abc2655e11f274fd3b019088f126254b94eadc2249da29fe9b02ba17454493a15b4549abe2afb12f569723f89090a8f0795cabc4c4c1569fe1625c4a97224632ab7b83ccc42e55e9162c244c94a4aa2a2944792aab7b83052590a553a2ac8595388cf4859ef0d24e41cc1858ab7b8713062b194484eadcaf12a4789695393a3c2b8f73f44aac49c15e4e890dec1a9893d4c23cfb3f3da6e02b5)
(br 124
(k 8 13 0x2dca29226088aa3cdaa714e4ac42e572d61890c04fa40ac44283eac522b922a4247ba03213e858a02851077ba169196885a032d485151622c67b0936aac3dc61ac4a73065b0d22a4555e12596c2c429964c65af7233155597214ec11830b25a60bde1aa5101369722c612c527a86a324b6021829508f53e4f01242b945890ae498a328509598a1a49e032d17298a33036186d22a9cb14c10a7b061b2d13685851a0656af14f98a3303538a727a24e630b1824ecafa2c042e55e15f2780c8420345242b99d8b94055f157d9030955893f53d311f6032d276578a724e8f4bc3eabe164ecaf80c864a9d)
(br 129
(k 9 14 0x953142c44956a4c525589cc47d865b96a49562ff4a8b129caf0c35894e57a44b562cb429c5294eb58c84ad86b11622c5ff314a85aabc40a9d8a6d13f2bd72928a58c8a6ad45c9625356a2e54b218f85395f0914e1b495a055e9114e4dad58a7d085a06720af48ce5215c8b98f8b52bc579163156acb121244ba4c836c7d82a712145ae6320af4498a485729923e2e69ea714e2dcc54a848a2d72c3988951dc4aac45297210b4a55e7b3b9314aa444aad44c63f2192a7430e2a5a9822e62290860c2cc32c6124550918223715127233fd3c4862a22b4f3da16af0c194bfe321270949c455873f053ac50b0af49c568a1867f1bcaf29d3a5cd3c4ea1245986ff9892d0ff092d52192853987152d4c11822e56b2906d4e89d3052612a53cda9d96cc44588b5a8a6a629d92c863ead0f70da5694b1f908a7a3ea714e47cb761ac429d86a515e53d4e29caf9cb152247c48ca485861cfc7bd3e5b310f71eec342c579ee9e7f861ca4f79fce48fc853a47c5689148410f3f949b52ac30da8fa9d820872dcaf0874aa6e7f291830b13f4594ef71232968a4fe5290c7d6b0d)
(br 134
(k 8 13 0x29e7285abd114044bc7c25e3e950589870123f194e895a9c295163bb0c14f2b9d9969d9c88fa545691f4aa9d82095cfce26093f88d744ad974b5abdc30ca7a9e62496020f742e6242c9f96e72c3136a74887f1b44fcb6c3608589827313f39c04314b19f8c52c50b83983395a90109780862ac523250b147cad60b0cee4ad0b47c8fc045594e52a44889114067eb512f94a02858cb12b018fb05172d1ee24c349272f85861172978f89f94b85bed255687fceca284f9dc7d3f0932be164fe02fb23e405f67727e809ee0b9348b949cbe1609ea53044fe4a978fa2d3a4bd1f23ec115f47e5647d36a727e41e162769fa5e3f251ee57d2f4fe5a4fcee1b4c10ee2ac493693a1dd82978fb0c24e7e4fe0207319d272f85bed2a19657cbd3f2769fc0414e47a548b97c2c95a76f7222a689560c7d6b21)
(k 9 14 0x4b46d1f49692d449723dc14eb993c7d013ead40cacb8c9194c4930fb97b2c4cc7d7230d0b4fcaabfc53515306ba1f4aa9a5871f80852ced2d25ecb42c9f927528b94bc7e4a9d1f692a5a454f724b0b3b93f24b2f4985392725dee8acbd962e4a732c4fd3a2752f258fab45aa5a16ab18a8a749d1b4552d5853d6084e96a81053cb58a7b85b9572d85a4485986c11862d85f4885f5a892a747d3fac67223e7bd142167a42d3b3913247d4e47d872d15660a5a568569b54e2c5f6515871598898a7ab1262369622b5829312e8a87f2b662588b12b5821833d2c4dacb13147cb61215a49d3af74550b2163fd630909749e168a81de2ac39f8931ee49ae42b5270997cac32d6a3dd0b2172d61c1c24d5aa4849c9c2c5273f276ff8a883a3c1b49d2b5272f85bec4e96a57c4e94a4bcbc65a5a4b53b0785c9430ca74e858899559b47da4a9d3b892a752623d3f13f92bfe5b01172274ab9382b4deab0ad534c137a743dc92274ba27582970ad559274e8ad5cc55862d43c96aab06f4c53f3d9534fe0e9d0a72c5222b45d32d3a9792858d245194e45c04275725d14a36a645c8f2528b91969d4b8b928ea9a760f2513b7f93ac1aec7e4295)))))
(br 123
(br 90
(k 9 13 0x85cac4e9723e9130129a4e8692bc853ec643fa32ad08b56a021fd0b8394342c8ab2c24f612c65a305970919e1976193867d26172195a54449215c9215698a2043da16ad216b9316562741f50665a5c4493aa70ad1da8c2b47d3d87d4b862d34ad538ad51a041f56b2969a28cb98a8529b49d1f59e8b8cc0c838be305090573fc44608ab88a267a292710719492a445fe409fd5a129445213ea7b271499ec2d724d52741c9083d92f07ae9f44c92e2ae0e1464c95cab44cb493857204ff3d808ae88914a71b69b4224db3d2a2909032bd4e4893d5442d92f57ca52e7d132206d6112c1204711f652ad8cacc8aa1641e2215cab07f88a567a23c41e4222cab8fa362cc44a2cab93d4c2a2ab22ce32f044a0f273e84551e55d3d4a7b808af07157a3c1c51ea712e14a6314a7147b2c4c94a5388918d2eb30fa223514489122aa8a3ce2ab069a8a2a1023fd56b312ecf3e8ab33d1538a2e32bd12240c81a0f2d20e4fe06c33894b40d8212f1f80853563516369715aa788b4ed130388840e5b1162867c0cc115b95a925768e2b4aeb06772185945182265664452145d7445891598b16597a32caf60d2ca5831c7d371972ba285e997374ae42970c19a8264c125ebb4753458d1656222589234d29ac19bc0e330d)
(br 78
(k 9 16 0xf927218295948c12b4b984cac9682fd230322c48cae72306530d1169c9823061214f39425222c4c1a2c642066d53850a5aab458f922d03618bf0ad368bf4ac0c48be6133107729c8b86860a9e3217e9522d8608f2fd2b3109a5e9171984c8430e427c8bd3e60e485099593942465a0e4265721aa88b1560deab4a88b32d73092062ad2aa798861be44854ebd809294844e5099590790d54459f2818ab1569511649ae449906bf84cc42448b132538cf45cae72244c1949454e662256a730e430d858cb196a71dc42d066594e19628c9724d73093b93732c1ed82a736c0c61be4658a75595d06f2f92e6794b2112298c3442be5728b0b9499564c86599ea119eb94587b22d4ebd8c9548ca028692a272bf202af7c8af32c658cb859dc464519070d5f9314855b032f53219657d4d0b12b3da54284f64092156c0c4352114319404f6bd2728f87b9389e0c12869e6d0deaf958ad81be54e1025892a7cab49686d17e95aa8f90dabd9ea8449d0bb083da0456ca73da16659b55a2156126e40d4ead7c8bf206859f2a74acc41433dab502196ad284b1368c10a73d8cf65a857b1984849c9f1f0892b6630326a93a7e0cb9397f3181a55862248325434c04cb14ebd0a19b94e65ab5167f08b868ad266065ea0226b034c50101468b8fd3602f98a8af0da7ca9c51828cf72b146f953986a10a3a79035393b2330361a444587b4341ee9f033e54e0da378a39f97f0361cc6721553d9230306d2f495b0845b3c4a9ec2f4f9349fc2ac7b9199e7cd85432b17e0f6a322c9508322cde1fea719641abcf66d818a17ccc612c5)
(br 96
(k 8 13 0x418f67fa9cdb190da46586f90ee61821665819b54f0d10161865d7d4e26257602a714398a02c336851836c2d66992564ae1648d2747df2a711f3f9f2c39e8c30fe24ccb40cdaa71265998632c9353c2e1a950fe40d4628c7f4a893a9639caca5c34f914f4390b49c0cda296b30db0324ecb16681c2c5792936849b2c953e4fe0735397e9525c40a529385cac4093712e49b2d67198487ca06872cc9894394a163fa5586ad1265791b42d0d26e65c650159820526ad0fea115a50c661210239a4c39a24329123c90224f2b10244c64e72107b8ca02498931cd126d2a63fc73958953195307c9be9f2b3d889599fd4ebd)
(k 9 15 0x2cd033e4508f92ce033527a5097280c9c2ccf92e8b32ba55a2ca7424db1907148822e72918cc348a91148501ae8558555f972854c83d9f2349b4915395b2fcab25a36cae124f50d14486a0f2d404bf21a7111b5f9fd862032d2035d2acb924296a6495c24afa9c3fb0e4e951492e62a22c939e44566225a7f349b54e11715214711314365a2157e7f6195b2b67f49c40cda1b4e20f99b9fc9bb3e4f2b16622d2b1b4bf81c6612ad20629cc3186bf868a730c458538bf61ce5230d21a29e6208d9b586bf48c0e5a2c4f92540eeab8f91b81b0c23d568b8a8ad44439cb495be49b8bf3fcb995c0e12c50bd498bd3e5391515e9f3454290d2ccf90cfa2859ae672a89f2bd488ad2f48095a5e9314065a8521a1c49cae57a434b962a449a88f7c8b93e58a28b4932cb95687140448ae57b150cb30a1a5b430b2d421f47110b0108cc850ab95e85cc558b5d45865c844665e1972185c34a4a42ad048a430b2b48913692244e2116914857248602bd4c8c512145ab440972bd1218688b5687f4857a28d8a7921a314859f2ad232808892b68abd8a84cc648686523e32a5909b422e1a22d8a9153840cf9a59276584092936c0cf928e546862a343a9c8616ad2165985c898c2d02ad818852165ca0442cab22d72915ec64538852424e53d4898d7220414e81a2881ab92990c2c2054e26494a85967f172206ab9b65271568b923c9162cae12af))))
(br 96
(br 129
(k 8 14 0x949b4bd1869d09d30e431f1158890b9096d94885ca48a93567d561227529137218fab44b48fa166d4a93714eff5e9293fc53a6d0b252af12658840c7cff53a166d568cb14e849869b1623fd1f61adc4863e5f99f0b4ecc430d4a5744dd29ae9fea714a44ad4da16b1f1325ac2c93022cca44903538f845d4dfea7112508810da8953b3d7a15e36a9cc306d53986a51628a9534d6170956833d465f9545fa3e9b14a576533705ab3d2e16b1f4db2c85820652a37f89128ca8aba6d8f8a31ec8b20c918a7c2d066d67a9d3b192324656a30ca52d46196ab7187352bb199488b4d458986b726e2249d4596f2102453a52cdebb198f95313a529354e56a29517192dd9e2772126f2926f394c422e724e56998d3e170d)
(k 9 15 0xf99ea542d4c359a427cab44b898a3280c9d3f4587d94e8908b53ab50157af41f33d4a84fdf72156822a2449d4e950af7d94ead5e9cc518619f75593824e4efb9f9554853195895285190ef017c8a72d44ad4e7f12b4fcfea29194056a975e9210ad285f33d4c44894b190a5908957c96f011f24495a12abd9887cc9e3209393a5ea7be6034545a74262954e87dc848587f6196ab356ca411944e968b518fb1873112d274bd45c067eff04ca9c9d5e828e4e3b916f9216679fe25c988b71fe7b274eaf54227493a523fe2a25b2785cc485822b5fabcad4626c95adc456567f9f81f26196236cacff6f1621be162aef93fcdc499972993cf52a3fc4a6567f42c969213e6aea319e3892b3f8971f2cf4a5154dcfc44d2b33d1509b24eaf0b40890d0d3542e52af21627e7ccf66e1fd0b48426c36a5a7f9ebe53a2ab2194c9d5b0913a5688313a568ad57a9e322945b9369d8091f25a08baec7e17010679b45ba74adaa85fc24286132707f61ade7b2b4a829d4224f1f94a22446133d21693c044493d8ca02b50574550b5a87f6190b44485abe12ad59890a730b0b5294958590b90852c2e032d053cee162cc8b4b84b86945c2e0214b5d25e331f1125694a33c8099e588b19cadd2b110899672d44a0242ccf29d5a0caa74054aaf8684863e3ec8b67d540fe4d9ee2214e3fa545399e3fa86133d1115399e5b94526e2dc44a2e9f3985c3422e6e57497418838a8971069b9fc44abe1626e9b14252a2d9e1166d1fc20ce64b8812750929516295093f9440da3fcf6120ca4e9ed4b6f0509128b2b87f27aaf47c1c516cf3dd654f19049c83531eeb22bca79f69b2423fa9cd225caf090a9cca8b06f458fe9b52c057b1b))
(br 129
(br 90
(k 9 15 0x2231542c2de7eb1102cf2da2062a13a409ed9e204cf85ab4a1a2a25c8b12e7b678af85ae48a853a06e2237394a56233c33e5b090af9187b2c59f29b083fe5a9529a2e62a67a2e22c50915742465a246bac52e6c207d3da16a2a055a13329204b91024e94950d72ad90c7c8f89d678276122e62225562cf04ea2c9567b144e8b384c2e9e274518af3db144a9464e84ec9cc5348b91224ab149d27e4eca4f625562cf29e67c2e562744e8b1276431f2524ec2c589113db15361030919f1113a8599f2156c944456e2c47526f252de3e1ed110a395add9e0e258a6c9f99e47d3f61cd65229e2de7f5b23695b3c2bd534087b30d2258ca44ad29a384d9a67e9c89196c458a2bc4d8a5539662cd5f4f116cf23f29132568fe57844a64ad8fc86170d29a2368493a529fe32d5e6d5884dc58d1ebaff0889eeba58a4eaf9485c98a3eaa68112362972912c4309221f46d58d14598a5a6c863e1724ea5c7f0c64587141abc43572b38592942c5ca445c9ff2113ab18a852acca715a44a8c9707d4b87d2f523091963d94652840b2c388813e9ed2e1025e9ed22af196588915e8c51f5252b5029d1120d27d2262212e6312f2911262a535342d0228c3ea5ce22f47d48a2d9f19)
(k 9 16 0x1292531f4c414f85849a9d626d32c6442c3eb3e3694c94b921642d252562668e92c7e4228a90c7c4e531a3a4a17339a7c2d230d10b8690b3982e50a36c7e4213185d14b911f48481308a2cc51f28b4f36a9e2a06d14336ca51b204b93d9f31512e49b3c17331a39354c46d0bf98d169f0b84ab42e48948844ae525908f929486cc453e1a26291213215ca4c568612326d848a1c7c4c95b4790a9c1e68a3692290a2616085d155aa714e90922b98a836a9c47e16212b93da5c1e4f6931253e8e229d122145b90a44c85728b24a4653907b8ca570922d255ca459ebd25228e29e9f31868a31194c69e47c4650b45d3d4e949b62a2f4a3116499b612139aea4b29149958bd8c852a4667af64b1b038a2c496721f6127b5eae4a3852d3e1629ea74965b0d48b14252812f63298840c6531487224c88595a2166d62cc4368a7c2c9b19848990489ed8a2629123298c86170910b498f64caf572131849fc84c8415b314661281044cc5324c5193148ca6327849b59626c4da447f2565cc9b4ae3293a9e8fa8c0ca62c9e6290af4859461cd96434a12b495a3e93a6284840cc422a8441a7b14f66d538a1048e6a86b14f63e5369119e8fa8c5299e50e3f212a242ccf1293da861218a830aa629ec7c8f69b488cf14ea15184d8fa56c2c7ca62a1c7e42811316284658a8326d2290af64a9d))
(k 9 13 0x12d444cb0cb92a7a05898b3f9ec4427b1593b2c85a2a24a975891128c8ac9d8b2d95a54658cb1fe1644493b2d4e2328b2b4a367acc5399e12f0b1164e90b4bb3e4a42d1513a244814bb3e32bd0938da2f92e8a99f0b5698a454cf42c3eca49ec6c33c38a9cfab912611b3696b3524f218589b24d9ead59855e167d19e44e7a8a8b0cf64e51d4f54d4b55e16a110b5bae449c9ed5e1649d9e8a8a5c2c3ca9d1e5c829df69596e4da053aad1423e95a284958a156a3cda25692a8452ca33124a774eb15f213b0b09b4ea9c26d3acf1f28c8f9858489371b089c6d2319679f44c52524e1626d9e116810fe455167910b95aa64953d8d9854ead08527449a462a12646495a373d4898c1f51649add9e454cf4c42f93a1ec8ca0c7d1dd9e9113b2185ae426cc23c9250a5a7e7b494a3314e89b20ca9ade7b116319272c34b5bcf68f1364191327f253dc6c33d164992353c278c23cce4f6b948b157aaf))))))
(br 124
(br 138
(br 99
(br 86
(k 7 12 0x524b94cc49cbe3886b275728b08f85a6693a9227572c32161627b13a6b15e8b28e76a708d889422c50a425522127f2a490962554ec944ea4a2ae122ad4e4fd8618ca5a833f2832f0deaf45c4c5594e27516222a71428b3f86d0c63fa2c444db091429d478c11569d5f889274469528f125619167f9f8bf13f89a2c8993a2354ea357bec549091dd620f6970d28722c425623fa35830d)
(br 94
(k 8 13 0x2ab132e52510b979ef0d22693c0408d35d7cd38688b1ae021a680cbdef4f069a74a580857a228d0912751e2155f0b06d2154a3dc4ce02309ad3ad35c860bdc69975433d0af4886b4e8931063f9273b25e2e6766b0d6ab37826697a9e6b4eae497a267ba851622623cd69d7d86d3045494a7153c643da16359561ae661ac97bdd165386998497a6685a461a22f2125e0e32fa7bdc34e666b808ab24e45abc55916a78989e85d2154780c9c4293a1fc84559adf6891194e871549191b4929c50b4987122486a4a8ca16910e27da94f62848911246525489c556bf)
(k 9 14 0x9994793a76296af4ee5f191f61bc579eea73ec50a2c50b06322851115eb10af34d634f0939f8932855ebf92a342694e0c1979eea7388b153c48afc5897ea19292f09a52d8692c9c3d9566192f45d3e032d0a1222893f834c4599d4325053a25f71146857a0288a24599a61bd16a12e93b222444af2ea24234ce2167b9bcb322cbaa148845a229ca84b907d9fe23013687d89a3ee264ccfb80a2444e72a10931acce2351630dee2c51169ae50a14f010fe498976185d45a85833d11938a7292b021ee969dc42cd39ca4c38abd620894955e610a7cb4af92aa60229e6924c7712645abcbf60c3434c81579065387dabe2628ca728e61a450910946c4d422342fe9efb5c869d3c69d95032ca819234121669c842347f34e7a11e87156b1a78a32ad7ea1928b902fa2653c2d1242d72912122c8d35cac4539062cb061a1748953c509175f906618d63d916214af7d9fc508ee5cd033297ea907d8f6b107b44a8d5e49e5a09b4f81b4e0215e8329c5790a891ee5197ea12e43dc9d9ad4e5595e5f8b92ac5cb0ca73ef024d17229d012e89e962b942840cc2b992982a512312596cbc2bcba5196327a593315f277d92f4cd25858329428316250c9435a9a578a350a9c28c7da1da646ae6768f1273dd063ed7e083abd052597885174a73ed2557c4e329d)))
(br 134
(k 9 15 0x26d02489625ca7426ca3afa6a4cc7d91695d5d02ad08b28c8d2b4e21391c4da8d58b14282246772d85828d66a715b468a3628cb54c24aea1211a5498b73a08a72948f2a42e522808e256abe9e8b9785588328c97318a959a9c276659fd5248862cfc316767751b0c14e5ca7431676a3a092f4fc5cd473b53e02194892334d0d67148a2e3e122a726b0995bdc2f48d1469d06911ea92e6762755e8114e5194f5487925e7baa57a0a35594e7905ba7aa52a71a093d53c29c4e92b25a7c8c1fca35053d9194999c5e02136a51869513a2749ba78a32549d9f9dc4e85ca128d22e53a965e53c8494b173fa4c9793f3fb2c3c91a25699d34da4e82ca0c712254aaf58b4c25e9322ce22cc9b1c51a25e899eeaf48834c7f5387f34c20e7e9b51964266a33b845a463e654e87da347d94e24c97998f73f89aa9d4669133a0838a6c38a2c89a36be2bccb9ac255a1fc7d87761a8c28df76d08b30d523ecc3518998feb70fea3a48458a37d8fb2aa35264bccf27a959fd96136a75ed14538a7458a74b9ee51a442dc99a6d3a4f4fe1174ad3334cba389fcee34c5fa8c4cc9a3ee7e7f498a70feb734d7a13669cbc7f65c252a274931f6a59fc5398697186f72468b88b196a79792b293173fb4c2bf1f6183fc8df60ff5f34e2ea30e25395aaf12e1dcc253857ceea322e3e2749352c809972f09329e9e22e5ed323e97a5cde1dc95524a7d2c47cca4acf4fe13542e7a8ca0c45926ad57ccd4ac1)
(br 92
(k 8 13 0x5f9228d2564467a6d1225faf495a4a9d17e51ab48c88ca566d244bf46849afd7a28c28e7f254e88fa4b210a78ca8d5b030cb29c9da5e9ea568b3689108ca2d227114548516855e836a428b56897c64c32a288a025391f61a12c525625e8b8cab5464ad01212a09168d42c47e8229ca330c8fa2e02c514e61897c052109242d0517194ebdc0b152a151a0a14051147aac50a22a710a4491a47abca69f623d2f8c94d95a8ca7a568c850962854467aa53684452145a944adee4a8f7185112670142aac35836a2d097ba5caf5e93d40c9eaf4a78a7cce0211f214be3228649c86574d2562c67a116a38c89dccc45a8e02852d209547a7e51ced038086128e82127b2a3d3f90c953ad3)
(k 9 17 0xf7304409165f20626d5e7da9d132128f9f60c1848c3adcac69becbe1832b34cfb538f789a847b85197c7da9da6890fb1f65707dcfcfe2852251d7c3795f154918f9f733609ee2c4c13eda6951a6a08d34082d946f714695b4c44d5e7bc2542c51422fc90d2c4586f1fd3626d5e51d7c48d06062c4478fe23d46a169c947d91629450b4e4a8992128c4894ac1256f726651b4d4f1914e295365f89b579460c581b0c1955228d8a8b7b82dd164fd034dc848b858a6c95939fc5092aa31161fd4e4a8871164392a6f1168b9f67f4dccd8249c6d04d91e5b93da4a325a2ce699dccda7011255095d10abd22692a758a4653d112244e240552bd0a78ca7451ab436836a2d5e26aa15044be9b014e94130d46c50a52767a808bd10aa6a76321b436abca0a029d03bc7d8684a8d8b7d7b84ce32536566d1119e850cf438c64daa514a62a324849fa864a2666980a741ae4a49e0228519404da2026b202959989522642bd69aac468af34e7a404d35584598677214458daa911e408a9224ab22280a3c80a567ba04da1194066692c0c4ace3090c6446128f1625f88b7ba051aaf14e2055e4ad2f20480a228f54812ac329d632b14e58c6453e670136832cf2a71014792b3ed02af46b4d8a14ef717e5792f69c947b8a79e88f2ada68903fa9e7a2ada6950714447baac22dee8f5784bd528f12b38aada6c55e889b041f72169a244fe0725206a08f740d02c508f14eaf49c58d3da620c5791661c4ca77b8899dd8319093a665d9d85d225a61865397f3b7b88bd352525e42bdd5e09b57ccc9fa9f2581c053b45))))
(br 98
(br 132
(k 9 14 0x2ad7a6117e55a26918ad9aa8481a4e88a0e2b4bf898ad2fe561572710b119ea1aa30711ef113e810e73ab8328aef751cdd5a08b10aab7ba853a2b4bd19e3f97e9d9284593347b2e1aa9123838bf11e5ca349d2b65615a6d2745693af72fe6206d479728d2744eab6261b457d72850859899610b5f9992ba5c5c8892b1567dcfc45a5698d5d0a4fcfb9c85095b2b11654cdb31a5c4c53906584511ee51a26a14e88344c855583d97450962855cc9e7a09b589f4bd2228d12b147274cebe4ce462bb652f6968f099cc57aab0b128d0ab926681a4640e9607b34a8d429d9284d94b459e489ab6a58da8d2a423d3a4689d2367261079aba66a5a267b94622c935689322d527111a11a773c85d1c4755489336ac61aaf10a3de222bd1115e3fac481a344d95e55942bd9288f214790f22bcc6b10ab5e95e15eb94287915657a15971705eaacf22f44282ed84daa147c9c47847cacda28cab172af0a1b7a3d0b119e8ad8c238abc288ab38a54998cb9793328c8f24623e6671a0823e667b946790ba6d08f6595e7198aa43f9961d4930c64c4da8d57ac61ad3)
(k 8 12 0x16251d1429d4628abf28e4a9d0bf9b93a2965fa764a2334d2f45fa74398b12fc813e97a202bf4ec968aa908ba1695559625188ba02929e4808a19ca5423e32a34e813baea3c404de97a766608f85ced11a294725548af2a42034592a7606d309eaad5e22cc34f54642d1323e89cd430cab28c618aa52a2e3e988a714eaf40c344c6262832b86857a2681047a274157a06618c881c6603454e832d1ea730c858cb10e83aae3e8cd7423eab88ac2a89071171f466ba7d1464786f4dd16ad057cce322ac8b8f91f44e729d15e4cc8b659410b69c6828b8f828d5665c7c4c6664dc65b4d4f2b17353c9d997618f85b4aa714c6568b9cc3552f7))
(br 134
(k 9 13 0x18692830952931fe2ea518624c399fe2e9508b8c797b054a24465b052aa7097b054a3052a30454a9613e5ea5589312c42c52a5d2632509e9bc4194f2f5287f1bd2ac14eccc444c15284957a52a4452b065e1d43f892cbd1757a95622c423e6258aa441d1e4f4fe9109e9fe5683b052b0b175297254e853c8d2b0117a09b2a4b79697a95608a92e5354955e26ac7226af0c145d96d30a326d5e0a91c4eaaf5692f3057a1fc4993d65b4d2b335382565ba38969967f99a542b4ea49b1c4ce4aaf0fe1fe66d35882b5472b26614658c942c52e549d6560ee9d0a39aab626af67c243a92a4454a29d46638ad15a4a93352c445694ac7858294bd69cac9994b1907157830d2e71528d34acb4162d34a9352623886144c2c95b4d4b39488afa350b34c5055e5061624cbd69cac9b8af2f6664dc57ae425d5ea795c64262699d4952e8b156cb417e2063e7f9a8998afa0cae162f5a7394e895a5a6593a56cd41c5564bd625eb4e122bca72b415a930a79cc7e6a9d06f1667d0cb9a9a6a7959398fa54998c31866a25e1c4a720ccb99c66ba09753cac24e6e2bccb9987d12ea795c668a47c53a672b9ca95821967d1c4ad09c90949a3e9d9a9943e97a25b112ba84cc55a7509325c873892d479010ca1c556830ca24ce247a62cb3789588332e673916665a024ce232d3e91119516575394b586a5095cce6aa089994e61ac6720da518ff2b13550656cb849412cb3140430e0e53e671196a5552f7)
(k 9 17 0xea23d373fc2ca733cb12168fa669d0b91e64233d0b2c6122430b33c8583294f0948667375482fca3509632d216284b199c2467a3e52d5e47c4d8f6af3cc853b030b109d3cc2e5a2153d2064b84f4295275093a2d5e54a9c4cc8f93a161fd0b1ed0ab121696a061fca90de619563dc2eca9d90888cf49d12e9389749c7988a06b108b23ce64b9524e8286973d97458a5e739693781c2e12c709d254af9e92128457cc51917f010a58092a9d8184c52b17464478a122642978ab22e23e629d4ac2c42a424852b01699092b48ca02a912aa711957d145795284a0e14a912a465a1632214a980a3c38a020fb015484ac1c47a9f1907d42c05a6ab12a50a32254a580a75ee0ab56a329ea9c23caf9e8a12b48929e42979174257f0b142568ab14f429f48b29e32f704b9f5521128b1567d4281ad0a609f460a9c8b52c058e33c3a94e8f2ac9d0eaad11a1849d5b93352e16b9048c857248480afd5220250c8441afcaf4ec0c2e64224e1fca95689d8cc8449e133d5385f95e3c90a0933e9e4284fe91216ca23cbf172af0af938568fa7f2bcbfa3d94ea284b94ec84a3a260f235d7e7a9793751d7f098582e50a2947d54c8602c704dc844acb60e42447847a44ea3fa5448891968a184cf4968a184cbc978a13f825d228f172af3ac845c942272a116e914a84bcbcaf1425ca3e429d8584acb45791e0bb3f17242d2741c7334a3d3b2180b4e4abd))))
(br 90
(br 138
(k 9 15 0x2f50d44a324d88197b1926e4a13697a75821369aa5f0d27449c662b88b26e5ebd18e23ea7a760615d2f0714596e69936955ec941372f5e88b40cc72f53ac120d641ecb14281c5164792b4f889111664d92f4a996889767a1822327fb0482b309560911449119e8c12cd371711b8891992c0d1a1968b0c14d95e11ac165c5cc7283034e897cd4819034dc949da5e117332bf2f4692f1664aa366ac186d147f838a34ab59a6a2747120e9aa558e304714f4254b322e5e9b8689a9ff2d4288108da3502b313ac714f26ce30d5784d92f3f2cc4ec5c9e9370d6588d054cbc7b4b91a25f2512e55a151e45c4291b2f4d9641a620d667a18e6b1ecab8392518c358ff3f4da557a21b414cc4e99e43546434f746cd463a972d49607090ff2ac8f5493d1129fa7aab5987b5ea1a19432c344eaf582152564c149536234c19ac3422d369d8184b9ec8b2cc4951120e713d9868f21a1ed7a1ecb142a228963a945292a18e8692a40d863db4d3a297034685192a7b18e1ecc669cf459a350a1ee8d1a646cf622b9)
(br 134
(k 9 15 0x2f45e8993055e97c2c8897a5785ecbc2ce96af8582beba25d4a444afa2c2d831b25a4b4e288851ac48d17a888e28923e909598d9ee7e53d590619e8c7a5cb5219185ec8423673a2839a54a70e65e9169b3ecb582d325e28e961532f52e9e34e7a48c4b98259cbd366043051659d2c9a936975793d0fa9b0cfa08ca234b79ec4c978d32a4caa787325e7a07d2352f2f4d9ac3d982a5892a6d2e955e9331373f1a74b136a90a926e5e9765c246982265a28e7f35314d31a75d30823532184e260cd4c534e9625a4267a102559c51130513354b83e94b1112e67af44b99e33ccacb54bdcaf8b13dd5e48c908977bced9e12ef7485598f91f23f23276cf4fc85923a0a6a1828b1093066aa39b935213299fdccca182c3216a087b7b89d58abc6794a495354b4cf48cf64d582a719e48ccf628a523ec125acf0f7239aa8e9e1117bcb49d81ec8b2bcb5464ed321ef2d389833515e53b4c588a538857c85324b53560c2c17b598d84aa0e16106a348516b74487b30c8f95e2233fbaac43fa7e5793f948aea65618f8519ecb19182968b1f53e4b590991374ed826faf8c1578a5305258fc853703)
(br 150
(br 129
(k 8 11 0x4287d3a8a92564a5b9fc32c7b36abc2254e4b92acf20e155124fcaf4d87b26ce619f2753e360fe629b4954ea8c26e69c6d1248d1ba794f33e3212aa331e0f4b13a63885264fe1347d224309469b5799e2cca52763d87b1fd375f9b885d14448c14dca426d4a2a76d60a763e4cd4750ca5a8e9d31e0f2111922516a58996594f19e59d14a78cf8c926364643a90e315461f48912e51912953dd84539074a97422d12994e8599ad1b0895791ba79ed8ef7)
(k 9 14 0xb70b75189b42d2f0910af713f39b4c23c9d33cc14b8c12247d578991b49d2244bcff34d827d6586b3dcc133c7ba250a8b20e6789741ccf9085199628d57071251d65e9b9f89da36a320e4bb0c8b20e54d4a9faac7f9564651ecb7b88f4fc4787f956870fa35a3e7f0769aa415e7b29cff3e8a927f2727eab0a925e7eff84854b2d4b24f1b1162a636574852a596ff0897f852d444be324f3fce223f412324f3fd52ab7bacc53ea6a5a5e90a265293f097a989b9fcbc5793f13a5591f534bc4c15e8f22c979092722697a98972ac97a6e7e7d089cfd1654c3fcfd2e2747f93a5612183534fc85a12a5a5430536448734ac85a62cc32c97598a725d16ff15e1ed4e9d14b278a51f52e33d1669833c973e904a089788a2467c65968f0fa4591223da61167d548459f4a538aadeebd058c9c9d5788f2957a16caf116bd3895349d233e89795293c244bcaec8e4e295531ba791b1233fa132712e0632ca951e14a85599094a89756c57b04fb0b07d9187d1169529d82d39e81ed7a42d4c153253ec84388fa4c90ab32a245b0632156831069d12517d0955a545992a1ed0b3e89ad6e129710b1ada63dca5424f68f8389eaa71942cd317a24685cf52152da6731563e8ab22d4a8511655837d7d2f8590b8da5c48d538dc9d12c7))
(k 9 15 0x91a0e848cf2da849b5ee33d0726c4251a2127b4ea8c4090748d3af78190727e8389b608950d64aa143da16c163c849191fac95341ccf42c7b90c0c9f9824c88f082429829711e60a740fa9722c7b60a9c5788f4bb3e2613634c9747a649b8974789755a144fd364b93a25d8ec13586b09b41cfe990fe8504bc4e6e63b052b0916625c9d1414be7e8f658506c234c97a9a6e63cfd1629c9514e23d2e7d0714792363a944ba6e2651e2553a63c24f64bc571ec4fd072ba142b8f7112ba7155bdd7b352324e90b49e7a0fa42d4b3d276428889512e12e7d8388b1ed4b215e888b1cbd17b2309523d8e2bccb08f3eaf6430769823572b308f2667ac727e678cf25d5241d3d59b2ca392e1375b41d1e41c6526e7e1ec67c2c137534b98e12e9b9fcbcba33d3741c6788d19f0b4bcf44b98f2f07b2366a48eca26e5f3f3583dd6535135358ff3f12e938971fe9618f5f2967f9fd952abd84909152b114b83c844a91913f3dc1d2e0aeb34dd744a8cf15e7b25d022e545073548a34092b0912a33d735db3867d3caec6433d7307a5a3420ca09f60e28d1620ca7a0e7b6383dcfc4dc8c90a13074aa7429d9e59a0e1ed3625cfa13a9b528a79375927f094aaf60725))))
(br 94
(br 99
(k 9 15 0x14734d0924269b043ee423a94aa920607d55bdd520f6f76091708514ec135d2c60a2c5794e7b10aab26245c99839830b08f699521ac7b1565742d0afb90855c1c5591647a5e274953dd3445931858953da64275162169722cfa5090b4ab06133517e2fd521f4b90b95fabc358ba24c6b5ca940975c975a69d0fa236699f52e52aa64224c3ea5c992844c942bf20e9797ea90f62fc55cbd529d84c945086b152f73e91211353b0436982a1274418fa5faa4ea174751f41acfa97109104ea9d92855a24548929ad567d428850de42d264594ec11165390b848a722caa69a752a0a9929ac2657f0b12542952ab07520751a7a4a7b035a16894288cc6d2760a2d4b2d1124a9254981754e892849545861236a7152fb0d67db4c224956995238aac2ac8f7d8892ad4e2331349d17653484a97ea105d448f72fd426104a9c44ab4d568524e1ad2624e5f458592249322cfe1163791e953dda69d11e11f097b8ab5faa68214e549ac8c837afd531b22e928a923254d2cd6930558c8e28b10a0db311a442a94e22fd0929552ab97842afcab0aa305124aa9c5c94f4a8fe2827da24950d61bd2ab969a742749512a97a2e9e1864a4d5277da94f715)
(br 96
(k 8 14 0xa70d34bbfc2ca7d459424b92124289a5f5553c6c9d2422cc9725e9b274ba26c5b9664dc6c4b92f4dbfc9d35a144d93aa511340d4e4253a26c90b4dfe116b70fea72429b19ea792f485367d29636951ee40d093deae2dca726c4594e34d36659081fe669f9ad132545290b4ac0c9092ad31094b83f9ed4ef74ecd481826e5e6f998b70d2379f69b9092145cfe2bc4909b4a9ee7f25f338d93f48422c892669b909a41fd2a7ba668d1162133f4dcbdff1504d89b4f6be8d8a9093de6a1f49ac252a4552d12f8aa368b0af8abec4f535468834e92b090f75292f25e8b4ada4b64251522a848b3a5a54f73f91508d08b52a6e2b2f22a26d0b5396e9519669bde6629c9b1064d916a90693ed13150fb859a62ab035ba54858971fc8aa2c45516fb4da96430d)
(k 9 14 0x9714a4b9bc24a8aa6d2e529fc46d0d45926cf06f13aa54d99e6b09d8a8da2754a2652e214379fc92a12974dafc4d88326ec22969dc95158d89dc94858f7355c89b53e1a48422e7f41c6c4192149c2c8a93a22b0d9993b90a6d7e13b3513f5492f4fd3b2508f5ca1496827ae66a46c62c36ae2a4409524c93b3517296a16431308f4e87f4c846a744e9b62a1324698497a161fc85a7f0332a764a24b1b2e50a24a9d25a92a3496a4a8da158abf84abc22c52c0e364d45ca66859091123c369c445a162a23c99156858488ac9c29d9645cd43494a22c3494aa79088b8a86590749d233dcd515849fc0f645c266a08b5388b84d362a8d0ab26aa714e55a2e2a424a732c53a2c29516ab96b153a284715544b9f42acfa850424da8f55916c51214792607da9ccd5645a948492d4859e4854b0d03fa42cf4590711ea511ecf0fe0df534366690a5d9611f0910725cfa19697348858486952ccc42c8557351565394f4594a32cab1fe131554bdc3e9724d95613655a161213342aae2a2625c846ae667154e84f666ab0de9d13a23d160d2ab23e478de22cd29d9986f0f68b3fc5406ba9a3d0a3fc252a24e8aa3c3fa1221a2049d23e6aa999a5c22a8b424da0699aaa5090a9214fa2a44aa5c8ca14d32d99aadee14254974152fb86d543f8aea2d173ed3a950fb4e89723d5211e9fa3f53a684ba0e849f75320f0b24865937072127d9ec5791f0b4ccd4998ab8b93f16e4dbfdf71513250847c1c1acd223e16975488f0d33f13f3d8b90269bd368c9a52e156565314d9743fb2e0f5317298a0f0b4ec9642d3)))
(br 98
(k 9 15 0x85a7a46659b5150bf4e8cb2ac9d8393f6793f17f3536aa436846d9e8b2c26d4683da35254e8711b445b3d530d25a4e852a350b9989d125424f65299e8da28a107b84a3453d093da74da11a42c550914e09dd3cf665a9e2a28493849b56227485a4c9b5f88d0f69d23620cf614f419ed4e6d165968a7d2d1a2361a8b518a71867f2ca85abccf09b538a767a540daa74987f4dac430c32a94fe14e29e972d4359ea308693aa51b5062644552ac3518378ff0d0fe9d4dafd53030f632c7b469154b48491b5162a8d4588d09da9c8b30cda46d1b1509930c53cdaa72fe372d518a5465090af3d82328f924f74d48d4f2d0a6a347b539314d53b61c553a265090bf4a8c33b94f1a4529dd17150a714d46a2e2a84abc22d038fa12235352965a4d45d14e40d8653d174d8aa761a2069d2361b461916a54e8a322ccb10729546424daab9fcb441c51b3ca5478a522a52a8d562ac47956a533cfa26661a953a1ac1bd1ecb0699988584aac444d66591f41cbf22a8f9dd56c336cd422cfe4ed4621c8f14e61cc509368c313228d1661cb54a26e8b67c3552f72122541569528586535626d0a32f8a72bca336a344a8ba47c1fd8695519969d8a81e536b121248d3a29f2d3688d2746d1624693a7f8aa9c5148494e4265a6d58abe0611a0f681d3c9b4a836a344d94e9591c241b5622bca728c4ec8b539466d468558c3519dc9b4ac54579ee4fe060a63bd2cf79694d1168707b3b9369523ef711f458458c3413ba8e2a9d868619dd1907786a8cab84ec544793b351ee9fcb6660999fcb5470718624c8f0de539869518687a584794e6913347cee43b0d4629ca310d57a4d6228c47e6a1f67eab10955834ccd968f7b9b552d3)
(br 134
(br 78
(k 9 15 0x2fe6a11552d57899ecee8d24a3b8999dd2e9b1234ccee1de2ab716e3aa4a136754b865af34d8aaa44a88b9a935968a94d5964d4b707dcfcfea91365f96e0b14dccd2e26cb7519dc30d5229457d4b2f4d91a2be7dccd6e8b8a88b12a16d16b742e36c10c18a857c84989822792f2d85841abc09955a16773acb552c71828fa2a4542952e8a9dc5ca2c24a2a2be124c983354688ad3484a2b35095454ee30d7e9712630c939d93565b0424cab32e664d532458bf32d86a554bdc518a3578a32657e116a32bc57982f714660afc22484ac4f7578831ad7f5f468a79625f94790abcc18592128c519dc4ed2a23ea345b053632c4a8cac3045b063e10645b069ea71061dd96af08fb04a590a6c294de84909608c12953245497618c31864864aa530536bf54826e4251abc22d3b90a3e22ca39f8775fb056f031359688fa5c47e833fa289acb446d1f4bd1416e95968ea4b66b75248baa5412f1f3b91f45d9681d14ba08192ef78f93f47c51962af8dd149fa663ee8a4ed0313b4cd871f4ac869a47c12e794fe8b031039b8a6a5e3e9fc840ef3fa584d91f3ba5e432d929594d42073fac9744eeb22b73f47e824ed172b31f4fd362b2256827ba7c9499a7e14ea38b9234cd964fe061173f1623694699d3c3b9334596eff9d845a8c9dbdc22e669fc863f4d8a93d4ec6384bc7d173bd148b8589865d1468d1468b9dc54456763fe5a8fa541552b2911747cee23e65d14ca31c999dc8f87d9dc349868b9d9962a20649a3e28ac481b0d2b4d081d3d3f4390b30d2a23f155191f7bcd582d3)
(br 82
(k 8 14 0xbf9ac5492c84444712655e909358abdc4b8bf8193312657a06a3c9499908309c62ac70532fe5a42cfb12d3bb0c96c96421c5173ecc312f9695f258a8619474f092c7e429b14622a830fe9b28e4a61932bf29e5fb1c2fe4a4587f22d8615f4b186b124a4c986bfa28af26f2590996060459569d93b2c5975fb088b264ad8d634963619686b2ad7f3317e498995195645a2b4f29a4c97e2774d8a88b0ea9d91677132bf96b0deea914626ccb459ee2968b15e1fd365faa430d52f707f4693630cbf26d520fb5f936539fca34a8498c33ba549b45c54618a706d41abc9aa8c33d1a85a2e9e4d86b42c9b2657f031d89087f2be8aa90a354bdc5391690c0c16d331fd5e5190e30ca34a83f8c33ed4681ced3630c979f69b0ff3509b29cd28fa0657d7d1715328c32067b2a4484fe3d9270b12185a2d8ec1)
(k 9 15 0x2070907140e122ac81acc59c8616c7092aaca708b559622c54e4dd033fc29e064bc7d866d908b725a498999bc8b30e3eab2c4a7a3ea7049a3e8b30d5653d1f4fd62162618d34f539b62a12e91a2e772668ba4648d4f39a2a93136a7c0e12d317e908bf8a84b9dc9384861d7d3f0da652be59a6c61d3c456bea79bca2a431f08b32a9ecf1459292d16667d16828493223f152cc8fa5c849fd86bf8191b2ad3b22c30d093699e6511525d869d95625ccf459dc559322ad3b61afdee186328c33b9b46194e5891f3fc6f3588b30ee61fe8fac5369769aa44ec8b2967dc56621371b3dd033e8a59f71511625e9b2fe771b3de8a8489712ef745503206b311612f3b22e2a2c6069b0d67d9034d861bdd039d846927314250345aa6be0a3a59529323e3d853a4e969dbdc3787714659a4d165387761c54538fa30ca79894f2fe13039a89692d9885492e5fc468b1b29e98c0e1623ec324c24d1a47d86a309b8489da6cfa1fcff47d86b10de49a9da60fe1fcb71b0eed30a2994bf8d8589dda6a909ec6cfe518b16983b9268d458a329e9e9fd8715115b3a4233cbf988bf84c0d6ec1)))
(k 9 16 0x4691e7f9565c9b42cc9b2fd2d11661d348f8d9fe55aa42e6069095240d4e40ca69fe55aa586f712a30d2d058abcc328d065fa3552234999872111b177fb0446582494fb12ac35494f15645ccc58c5cfb11e4584ad3cfec336858a1445b042c50a889b42e87d9ecb14298216285444da630fb3d86d58911619fe7a40d494d453d160f645d3d4e1fd866d14e2558625516c124a1822e8fe9561aa65ac7095698851176f1fd577b8bf4bc44d16c36082fd8269ccca6c6c32c8b3ee62a8a5aa0a9aff29a4ed2f17f5f3ed8269d167e13b93becc314e7d986a9032d4a9b97869284cb61a2c4589d94265a2d86f71626187fbecc34a88fb0d16d3908a932c8503fa2d462668b8f85491a8b65b0428e7e7f8fe28d5e1622c5829b05d90aae3e2e4790da99a1d212c426d62a965b4e2e2347717e6d0c328261afe6b5718630d6211a619ac9b5f89b32d5e1524a9bc4dafd83330f658987210af4095150446d35524a8bf368c12dc17e8da6aa6af1b17e5788915e4497e3514e619163b8b1186bf549943ba569a2831f4fca5d3c2c5375f1064dafc255864fd62d317e26c299dd62af92d1457845bdd1a5b88b1246d24b2169ae46198229d5e5f87b2fcb122cc33f94d14e5fa048b4696e47caf2fd36a3818c346cfb22c99a5e2966b5717f2d17f0311b3ed46494f6af146499163d94f4beae0f6b1968a324a7b57c9c2be823d84b22e931ecfb589867f0de4394b46e5e40caf3ed621634f29e6b4988494d34a841dcb2348ba42cb5562548340c4190ea161aa4608f62acb9a098622eff4fd62133a6a823da8c92a46b1578c32c54d505233dca0cfca79ef359687f2bc2bcb9a0986588f74f81b4d8e9d)))))))))
(br 98
(br 126
(br 124
(br 105
(k 9 14 0x81afca5d3ca5cbc4c830e0a5fcfe071d4449494b456661e449d04a0a0449b065e2ac42a8c196a5409944097a3054a790af2f449aad122bc32cf24287957aad03418bc342fd265ea0617e5ec250b40e622769fc1485a0613249d54a5a0705a7cc57227c21285a3c9b5ed1c53e964267a4f49b97a4c8b90b14cb922ec7a792f0af33c2c639569ba97179e936a50938489b52e2e81857a3c5290e49b1c49a7616bf50c94a590a2af1d56455c453e26c52b2e9e30d4f09d29cb9a7c145294e4f8995fcde0619733145b7865dbcaf999511034581cf44f855ccd5ea303fa969e4fd2c818c128696bf8b8af142bd153508a15ea2c9886f3085ca14af408a9bdc9308b30a9542ab08155881304b94989f2ac52516a5508992e4a15ed2c506de53ea224a9316f4094aa78aa673b97c645f95e6185cabd7a061a0a62892844ab053e27c659094c4e2ab13a2154e2628555a6453897a62855595eb9304de10360a9cbf14e5bc478e6bf508175428f1bd72c30848c38aa3c4251ebf508b957af68e264658ab29d32265733115151ad2555695c84ca8cab0deb9a5855a64b9829c42e5099e87f27e962acb929e5e2657ea10a73993a40d72c1498c307bc647bc750a8193d6192f414f725e475ee82984988fb3d4fa9c9f926455425053113e5465e7bc750a4c4a0a2e8565aac4a93d3e84e52b1755abd02132a726ea12e44c9562bd3f5ca8c4f82f66f0930d42049ce547374cafe2240c891e45cad23c9031eecb8c9432fe62611263f946545313c89ccc60a710bf8cc4488882a9e0652d053dc539e59614e794155e8127a8889f65a964444fb2e2a2fc9f81b042fcf21157ba3d16578a72045f9ee8f3fa854b2b)
(br 95
(k 9 15 0x5053147c494de61956a1084cae8207755cc63e30c9baad42217311362650955cde222951110b5e933310acc957a529314ca6cc381aa42663e9588fa2f290b73e9061cd273781b04456b6959090821c656993052608acae8ec313293094c251595add4226250aac304a18b8a14ccdc4c987058f91326f1f0ab4c8a12a5861423098337156a984cae2213e9faaca11432b03ba95114c93954d3f61c7dee099308e260c5c52cbc1ce120f5324ad1760a4c425175b9370eeab4c8a3cad1761a869622ac3050c751161cac988b724d43251428cc5c1c4c3958a530d2b4ec7c2954b8b9333781a8c4ea0a45c4ace70903ad05114daa57a44509077978389ce574112aa114298a221bd11a0aa556af17a5293110392a2ea1305261118ba9451d5b54af460a4cd62248ba943c9463086124d118ba64f629499050c969609d1e54325a388ab043c93aa1978509e4c12766e938588744424d119ba5e4461224d118ba24295114391742526a104c4f24ece52688a6556c7)
(br 130
(br 96
(k 8 12 0x2dc65a94638b724c63a4e81a966ea70a74de329901ccff2b5b8a520663a4d4e17249d8e22b4f57652a545845c6422e32c712ba5ca48c90307f17d265b9ce521cc5bc9e83374ca842be4e3289f2dc9393781a2aa505b94a8b27e4e1733d4a53781a9c9eaa294a663e27cb713a40e6ea51ee13e9d2e4a59393b4de06a72ae7b937a58930ee49a764e544a7cde06998ca0c538658a724e9ea59b863a84a5a4caf9784ea0c9ba6c4e98e5ca4c24e6e142655ca2e4e28284a7caf29f030a74e8a0a7cb727aa08e6939b88b27a935cc9e564a4b909b4cbdc1cd3e2e5294c89dca452ad73711db0a52196322bb735ee7ab945c9c4e89d9e8aecf652264a59bc0e3e6f)
(k 9 14 0x1069f30ca72ac4f98655837906a713f92aad021572798c7c92a82bd0ba40941494de5395623e47d166f61a844c87116e615c87724c186a298c7c388c398c0cf24bc5465e93126a8844a94b730c7d562e4c32ac22c2aa6556931321fe7e29b274fe3eb750a8c12731848bd2dc93a089d4189f24c731134ae1244d2ba0a74de1267125697a4f415593b47d2b04492b27378e3315c8a709d4d8a54589b53a0c8991649c8bb588326e1665853adf399591f44cb72569f39854e7b1f1253d9164dc9d3b4ae066f045cbc466df27a093f49e4aab4084ac2e8db27848cb24ea7c2d2b37adc4588b47a944aede49e4a45a12ab50abc2f4932966240c5e927130ab49d049c9273b88b20c89a4e6f5e88f1bc83818539bcab49cc53229c30ae465ab4172539ee0649a645790353a4a45830a066f65a944999657aad0215a8b0cb22d029f06f9b9474186745af41851e43844d0b3099d16a50619ba7e0ce81116a59796f93aac3790b4c91629c8b3693a4949d9c89ec4c8595653c9c53c0cf21b45592f85a2673137859572784a4d42c7))
(br 85
(k 9 15 0xbd4648fcc413e51264de0a26f5ed04a0a324663e8105967a14428c26a7371314965f4b2df4137a843793e4bd154251144e824bd138c885a55130952171393a3c43a7c99cbc88cfc88ac24489ba1e331f45884a4a8ea848f8815086f65cc429a50a6cb0996664c55584c44988a19788fb0e9a0de47b2c4c94d8f997310dea10871bc8f99c466f191134644befaa1127929099ba26bd32cde1378ca275711ecb408939755f67f3104f91f3732e665353793c6623417baa407744ade8249c2a683172a2a0cbc989254351313349a0cfd260c3514c49ba6625641ccca6c9e63198f88b23e9922e8993345c998fadd4222c224c2459324f26693a3c4c96b4586113e2f1f0ca5c899995524f5329f1ee93884adf2711393bdd3e11256c4c98a1256e272b9fd042a63e4cc99c7dee0c3265414fbde4f1988a8c93937053a14a19ec9cf27b850a051129717081899461aca38cc9c859422a4d62f4a17b885c4c8bcf485bdd024f50b3de23374f9271278892713222444bf379f8812b244d1940d04379195050252d24425128c90d113134f519526829310a52919505264254144af43c9197b9171257bc65414089ecdc4eac719498f70c2185ef1952a865ec711342d0a939254ad132267b9bc89a4ce2425154949786f24e4f1322616e49c264f312892b4c622494979ef2b25649c4c7b92f3de1a85893a4e27311ef115487bc4d7d2dc2a663115083ec9c8693395c5c1e64f3d22a8587986cbc9792593a56f724e3de5655d279ec4d024ac102a0c4ca349c9c2836349cbc51c7c50902978b92854733097a064a06f5488522c7d40c9c5496f1f5032ba088b1027d0e69393a6f99bde32af)
(k 9 15 0x5ca8c2757a14653d1d32c706f4e972af10e518a53c8c740d3a4595e294cb7b9030c33c91657d1c5190f331471f196f798aa429c9f6385cadd4627c439ee6f549843dd125393207d4fae481a4e49e3e67a65461f42da255e28c8b2bc26e4e21e66f754c442228f9968b40c26e2223ec365bdd5229c4e9ee2754e54a7d8e44cf71ee5b0f69d57a044f8a726c2e8d67b90e9f40824e6e7513751e267b90e81549030818f8a381a7c934e87724c13eb99e947030a3819269d126874c854a2b33196f713e458ee4995e4ec9c9493a13f3d28e6f0352b0413e8b9789f89832d4a7921c9d032a1d16b9608b729452cbc32d6e52c4d5e24c0f2609bc9949d2c1e69629452d2e4e24ca5d1e5e49d4b89a2c10f4b8b83c94b4789b2d8e31c47ec6b905cd7e8e8fb0c49e56274b9a5add460bd54a3c2bd9645ae452d162959614b4b97b1ca082e4de2fa2d869d7b88b13949cde9b25e8988f22c88909444de9b7b8849cc95a3297a2c45a1c205112225d4d83295c5697d4750226d192b6224d109476fa23257b5a225d45bdd3ea91035388b0a745ae54a10e4a9cc7f0ba8b052a227f4d85d1371139bdd3e1e47f226735bb043dd3e52c4f4df0b4992722e85d2ca595785cbc858ca9e94b8c90b45d5b130655c8ad4f892a325d232899bd115e92547519119ae98489ce54af74591311e45bdc4588b08b30bdd1ea523243a7d96c718253832a2cbe182733f8538772b5ba8e6ea1)))))
(br 96
(br 82
(br 140
(k 8 13 0x8b26ca313622d96d3077519034dafc0935c9a657a2e2e136d329629e2a54a0c4192622a54a0d5e8b86843a8c35a4c4995e8b63cbc23e65d757234caf10ecb408ff09d5fcad521161f506b91529d1968181869996871172575d3c8fa930de25f5d3086f93a2d8f1d1a634caf408fb1ee5395e8122e1a1975d0de3f95efb126d31264cafd8e29c29e3e57cf4a304595e81a7840d3d4f05819ec7b97e102d3308cb2e4c713765c0c548a309d2cc1482a06068325e8f8a9c7e06d310e31cbaa14583f8591b516a1206830f7869054465681b4d4e17f2b4bc95c9df61163f82ad2d5d41974638a129699b2da687106a31a626e0663afe2e9f)
(k 9 13 0x1fe9545c4a6963fd2b030795393221d96525292272745b1c2e52a45830a2e2e252958181e54e4ca4c8892794a2d8f372068e8d2ac95231c5489d8189363c753243463a641fe664766f17808819a44de069911b418ca1d65aa98890d11727e3e86c0c5498e1272b0833493e9b126575070b81cdc3f90d13f17518a322a8ba4d8e1f445d8e1de1a4fa4c8693e8381d2e52bf2062d296a971b45422e3f03ac881274ff2e49f0d22853256d0b3dc7a9274b3cb1c4a97f038e9494545fc0e225a445b2c8da16958a132e2e22c45b2e1b4b1265092b65c544d9164f54e4f8995fc0e52d30a4a7d1d8b91d14f2fe3b2d63a1a20495b1c5258e5cc548d8bf958ca44ca32fe5aa988827da65189f45c5c4f89f45b1c458813c8a132caf4a8655189695e3c9ec5090b3ca2c57a8d8f270b9a78a14f89f20495143498b8812858e1e61b150c72bd2a0ca8b106af9792f0ca9f5183aa8d7ea994bec06145a557208b4fae62232c51d3faec54499974b049116b9aea7e5229a9ecac8a849a9c1762a8b11545b2eba32c2569f1513f277dca42e64e8a89353893205274ccc58e13d8fa6e216954c81e52a40b2c9ea569f53ca49b97218e790816593f2913eb9538814ccc60705))
(br 76
(br 129
(k 8 13 0x9f4747911d8f99e4fa8c0ff88cdd46085cae6f294752aa109f4467a4b52925680c752a4dc4dcbe8f99e4aca47ac74444d6445069f51ad427e7a42c379fe4fca52ad30ff9586b20e3646c498b2a0c7d2ba6c224914f9ae6e23698a5b378591b1ac9320c54a6c359369f1319bc2e5246c989eaff31c41a763abf09bd763e2aab2cde224ecb911d419029d06f2fc4dd4c7f9ec48a7c458a13d93e5fddebb378c885adca723a3fc45dae3e53cbf85a566305)
(k 9 17 0x2e4a3088ae5162e4e644546fb2328895d1cd368987a89ea267349e226ba49115cad43fcfe1748739839974b945a840ca7b2226b1dd46bf1024466e1ea814454ed3142968770e6930e67fa863a34c5c9ff0598851bfc34d2646cff509ce8212650d2c49a3e26f1d47c69c2d4273948a309ba8d427305c8e7375096b2788a540f25a9425fc6c2d5023ed2b273f8b52fcfb09323aa19b8a111f27afdfe28572955189d3d43d4935187aa7cb993bec32972a10a13d6962844aa27113d64eb54585ca547fa7c22cd2888a33b93c1fe9f1dc7fa54818ea226169c5c8d8f51dd11519ee1fc3d53e73041c453ea316e24d4616e49a8e534b7d845946f50d32907aa7d47115a888bdc0d29f8887ad06ba3d4931dc4c4ef29a5a8d7f0d0a32fcf6458bf4185aa2c8328e4e28cbf20a6f14653bfc868aeb4e633b04166efb17253cace64164f113488d9ee34c93becbfa3a227fa8cee14e41885a5485a335d37c1439b4cbf4987fd25191ff311ff411feae8499ff1d42d2b290fe43aba4dd06236959dc834dc8751947575166114e1fd4742d16498fb12d472728e8294797a261a6870de4fcde5649c379054fcddf627a4be566f27e167350b1c7b8873dd3621d46638811ea43c453e07acbd364993e732267f06f9799e4fa2cc707aa0d3ea37d83cbdc125119985d15324c46367f086a2f118d9ee10e34cb51163a0c418ee069418ef113d6ce1ff2d47cf50d61fe37113aa8d7ea9))
(br 91
(k 8 12 0x57becbf2d4a10b54594628d7f030b55187316b035fa7c7da544f91f12aaf12b035a849d2aaf7da045f8bf4a895146ff0b55184ead5166916a52e32818b91912aa5ad416b494493a4aafe071d16a898b5518735f8814a89f0fb5188dad5166916a7da062e102b52fe1a1421a56aa314226e912253e4aafe07111129489d116125c8aba97298e85cabe16464489124092a53ca44e8a139c24518e645902b94f8b912a5cca42e6622544a9744fa065222c9f20632a7081948a74dc48a7c818cad60705)
(br 103
(k 7 10 0x11109b88afc2bd6a4f49f95f2f7d88b27c7da540e69f5a8899cdf6812a6230d13e4e8ea27d0214b40ca45192b115a8a32229f24d7e27c41a9c378418b76d4f5028b08194840a9c419728b93c645c8952168153cc60b03)
(k 9 14 0x11740c1fea3698a31cc8bc0d7e21c39afd425ad245f881afd222456a0e6bf50d740e6a76997e2bc737da5421d42174a37d97ea90d643840e7aa769820cb9579966515e65c6446692435966b255f62571513c731a71f12aaf40d6a811fe1265220c93849094a542448933fc24cff2ca847d97e89a4839bec39b4c39afd2a284fb2fd522fc5f96a0e6872268322d425d1a62a57e5ad6469a2635946274735fa4c1fc95a969b9ec9b5a89d1cca32a57e2629d292a169bfcd229d3310f1740c289274ce32fb2528cb4c52e563d4899eeaf40e32b540c7440cba5490344c873dd021646d2a4424e6117379385d54c4c049974e72b9ba5463bdd421d413737a48ea9112b8492b5ca54106569a69227b031cd7216c7349d038ca056a1027f2df1b0815acfc5bd02c716f1531b9b92d2a67f1315e2258e2cf2b398af46c44b1e2a95091226de0ca891a62a1333aa0d52a37d88115b5921af70419a5128aa8da60d2892551512a4487548c0c10e34d254243426d2475489091f6754a9cc099986367541aa57f11049cf6125649ba7a8116f9bc45f624f090da6912681988a1574818c88a8cba5abb2915e9692765c248c8a127450b1e12296424a7ab9ce5222495285729317229eaeb2c8f9cc7d9615cc5652172af1a6cb24e32812321974b9492d32cf784bfc488814494f55e5206d5083adbd2a7349e1222c912245a92737a542ab157da0573119595944519102b91262e6335d04092b4f989315c9372e65228491126818ca9c5744acba952569ea065214e22c5b418d6818cad60705)))))
(br 84
(br 82
(k 9 15 0x24a19517311177a88fccc9ca531732c04639ee99a2e45c448693314732a2d259f92522d7a1ef3345cc322e958c39fa2e232d25299a2e475296184cc748b8832ad3261ca4ea2530392834a3a5ea6432c5c9fa065ec966e17a99206c310361863a069fca5327510354e16b8c965a4fcf716b4ae7e7b8755ae37690fa3f9134350642cc73acb622bf1962265fcb415f458ba920eac796c749f83aafe5a2bcf252c6595f1714628caf9797f3f32ca60225217f3f9582fe932b19e0cb654fcde376921a31d0e226260c39f9941967e404c7a7a7d46146755fcb622fb1364f90144cfe25ecf27d166395e2026551819ccb6193e99a2c979864fc6d03226af1164c91132d86f70653fe2280922a3419010f74088b8f95e3dd1f771337b8a33dd1e28cf78f95f531466395e22cc72632b7bc743ddfe3de3ec318e578b9495ee47c8f9ee8b07745906c39882be9b1717b4980cbd561446110335a64c344c86a068307723d4630cf71871b41a444ce364b4f713f1b9b8ab30e263dc4c9871b41c4440d36418835586b6393322e81a372547c057f19)
(br 103
(k 8 11 0x8c90932e1b4147422ca340d3216c8b40ccb40ca440d1e4f886a1d862541a61af745845c6446e2680cfc464d30d0d2282329131b2368b9fcdd471108b8d95e46c4be02bd4a48dc461a424bd1264351b40ca422e364aa27119fbec0857ba6c3f93610142c6d0335a8d321013fc176027f8d919405ee9b5e8f70999cd3f1b10b7b839a7c691d6370d1f6264871864907d3ece60e546758dcfc0c398d3d3f8dc0e22bf)
(k 9 16 0x10149bec5fcc4c3093808639bc47d7f25424c398aac8c94b4bd137da0453a129f9863dcc350913146c37d90b27c9690b27dee612570930c3ea5a8ba12618c32669f7dcfd571117e4bd133dcbf50884aacfb28ebf80884986ab3ee224bc859861ff1b31e5e31e26a111989a5eab232929478491b61afe62bd101145564042e88343c64fb2028c9297db0c4fe0215e7f9252e65f1994aad0230c1a4519f8254872858645cfe62ab23626341558951314290ea161afc27cab9f92b30d2a30c9f5190b27cc35fbee224444598649e8227cc350626116ab27cc30ab93d05ee0818da0c50a6280a82ab97c6437857c6626fb25e245865268250547808852829188afd7b1521222e6228451becbf94841c64fb409133dca114613332972a344e7efb0fb3a9064dafe222563fe7f094c432e122bd41389420af3894665a6ea5c26632908b226af2924ad96f78ca528115e4591b1f6af22e26475192d48e8fb417b893a362373749def414cc578bf4de37171ee999164ad5384cc45187da54bf579ef5b0878e851ccd1f3dd3e504af3f3a8fb09f4fdf71b2b644e7f090fb8da12c717e45c931be26af21a9fa124fe66f70e27b92a2bd3f89a2cbb1155913023737a0c265e28288a32cb7b83791e4fd043f91e4fc2626a113145e3222caf232f788885abcf725e46caf8991d7bc668226e89d0511222256f744e835b12f18e57ab685c4e833184aac0afadd061288bec4c48990741379f603de6e9b2acdf3323657c5cfb88888a629fa6d130ce8384afd7a89)))
(br 92
(br 105
(k 9 14 0x2d5031d263054444a91588895224852033f2231540c5c4588b29d153c895454895a8b588c3421aa38884594f038291145c95206a7043c562e81a8502c32229888f819316388298e81cc48193f63c45129914224ca308f50a2c37b0e6212a27e5f45a8432d031911545c462e081a889332e6279065a048f9851145c661a22c4c46b415168f08f45a9e0608f95c143cd443ca04368933ca8432d0222c8750c645388722d424351d42c45c552622d9623e073109fc55171163a943785f5087b9199799d4a0a595a5e6f63809e8aa065161cc5011027f9154a88acac3da2b19979157ba849789d82a220d72f12f45bde32a54786f2164c5598ea544ec148c925426632f49830d1e49d44a142433a5644827d2d392b31547927311014a88cc950930d1e85266959373dd1e41452bde3e405114ae7e26e50c648fab2a39273197a2d564053123298cbc98c155ebd)
(k 9 15 0xa54448088588c5c4fe232b2f411711265460db11264bd126222652232b45a958ea109f0894f94227c8b55c4481881a228386a6488a1a4060611f30a230d55a95460449425d4f9175599f110cf88a3a43455c5e9a8111b899154c4a6cbc44bdd56bd5788122e4c503112223de3a992024bd479892f8aaf45ea2a24c8993e0f29329e5e53c8ed75ee8b52a858f1913f4c9015284acfe2222a22a890da659fc453e27c951174fc9f5188acad2b1112b2249f91267cbe522252b44e228112b88919899192330197af55e2528127e2562b1127e99050c54de5388b11295578892553ebd035a9e6f45946274889428b28d3ea563bec4657a1865b92655cc4a144498a22445569f0a511e458ff4ab0e622221ec5f3fe629929422e6288a7d060be990be3db0d430351844512ab1124889112a6f498378e6515b88a9bd093ee224948abec3da45029f13e6784593192a7c2051653e16cf41c0c4093905b67c65225253988853a4c409268b08ba991549e566f0449c51628f039da16832ae62bd5788b29c254de40a7c45a644e8930be8b508a710228d3c88bed3f1517a1e502888932548112a3c86f24d3abd09d37a66627b26251849e22309bc24898bdcc2a1458812851911624d4f313ca958f052028888a9122251595c452a15e88c344589557c5d0212b8292b3ee229508b8ba0655a058647c6b1031d06b47d027fc144ad2a409f6828d68fc4415f294091b12a2e903391024ac9e234d20a414509058195f29408144b0a06570588c553e204ff0871ad3e4a98e255464ad3d8292b7dc4412aa331e22894c865a2cf72bc9912a29d1611939a053f1102da051da58889ec9f1065393d4653e8182c0d9eb5))
(br 128
(k 9 13 0xbf49a7ccf2dc454cf435f66988cb3d6a8110d28df621a9f254af5f85197e9f69881454cf5ac448186511132a8c3c8ca4bd1557c35f62968ca8caf2540ee4b53efb51c3461835b0d47035fa9412b49425197d9191262827dc351b3dabd7e13788a7e98afc2367b5fabda6bd11d444819f9394762a25423d86a31868e8c388afe064748111b7b97f110da8e8950d26d888b99eb3145502ab638952fd0314e858539e55610f196587905d7acdca7bec30a2b1945b1d4a2133f18684911475157b87b0f71b2128f2757ed31394de3245445a965e23c4762a52a2dee22d394252a1fc8f24a1b62e84a4d7ec75ea84445a631c8ea041dd46254f763c455627c46e22bd12a86a8c4991b88b1d7e4a51d3d42863a7aa044d97e26cbf488bf40e3a7ac456a0955f8772ba40e5288afe1aa301425fa093f27e2373558ab156445467b5fb1c5fa065eb4e620bf818770eefb09d3bafe1aa31167d87d9dd1955849aac5e8f2309ed7ec7528a5a364fa06bf2222fd0a254a3236bf81ad59e99)
(br 132
(k 9 16 0x27ccf18667a2e2fc358fe7b99eb534d3f11088ad4af9f8a32be625b99e222b515e69cc4cf4fc142273133c8586f20d274e8838dc149f99efb0de4991b3dafd5e4acaf20a979fe4ad7e26685afd3e42d0d46d5f3169af43dd4b49e0a18705475119f87fa8c444ff51aacf64144ac44414baaf2222ae0a69cc53e11388cfe2e2b4889b432cff24e0a88cc42560a14724cff348ff9fc14a986927e7f1136849d3188d2512ab638a09ff3f1fe415263de2256d4711649c2e62093a0a231311145956f71263ece6bf44b1c95a62d35ea8429250bfc934444352688afd463d4a10e242942ff07bd253e1432b4ac456a24c5f96a17f6f7dc458e1115a85fc4546951a6bd0ee4997a524bd50b1c0938687710a9fa4aa225622ab12a24e1aa8a22bf28546444955a9372d43dafc24e824dd424dc9588aac50a22fb63cfd1217ea334c27cff5597e69a5425a499ea94aacae9ea94afd470d15397a169ba367faf4938ee509269482faacbf14724e1749828bf17e7b87354c9f4aaac57d565fc2e220f695d1c3dd6c6997f0b5eb1e6228cb52f59e99)
(br 136
(k 9 16 0x20a7ba044e60a7b97eaf0595f9eed328c3ec613488b3ed561a58627ca52ad2914a22cfb55ce55e4a493827ce73f9ca2a695aa54408694a82aca59ca54bf578a514b152fda61866d454488ab9ca5547170a730c4fad60a27c57964955f91d20a98a321b66e6917ec351c0c449379c89fa2af74588cbdc39a2a44a329cafd22bd0f72fcd23dcbf44822cd3053d48297efb8a88b0934aa9e6222e7da244c51d1f6698aa54504fb398498a90a810d24f5138b93f7d9b556273151ee5fa257a184499969f06d34d1e498fea71298a8d39cbec829134164e226829ee3ee163dd3e6d137a1a2e619ca2d4ac713f86a062544de33034350650842a733f52446d3f2ba549f9ea11b4fcdcf54287acfcb5bde730d0959594927c958d87fcace21125727e6f035f8184859fa7c4fe722733f4589ccfd3f0d0615284b55f99a4f2b989272144acab39112529867e955588d9ee9511d4ac0c2ee693d61a408819571d4a86195749039ca4ab0e63fa3f1ba4a7c3d5467b8819c5170d226829ee8111f40e3a953dcfc237594a869146f54f9594e51617f1981b3d6a5249e9495191f5f88152c5c538a52d4a78297f0318647d3e1fec35284fcddee4e50346c23d4a912157ebd6985aa2c9585717c7389aac2aca3b7a72fb08d9a51d5a93755842a3abf9585a97e7f7d9ec28d4e22c7b82885af5426984fca43fe83473dc7b92a3debf0b55885c0c51cf7558f624cab1ee16855fcc440d1b5f9f62fcf614f396994615682c9d160f6a322cab0e29b94ed330a958e99)
(k 8 13 0x475052648120a4c8d32bcf7409ec34d03310694c4f52e91332ca782c54369024e515185a6a50d34084590230b4d4b1707f89f9eb4d4a30c9f2944f96b4b94a3a47499518a51325293e61ca452c757e187154c4a5186a3065a2ca75285d4fabe0b030ff0d2ab06d53a4d318293120b151419892f1f7055062aab409371027f97d3221c8e93e7f11ea70794ca4a53a4c4bcdaab25e829ee4749f4bc5fa48d34564a2bd2f27e26414f75947bc7447cbc9f53a2c47916438f78e90521d3ecb52b1c4bd05535418a8a3a3c9f47c61bfc9c93139a2a22cfb3ccbc8d9fe4e9159287b9bafc8abdda6132538a09e4bfa3cc45f8f232e061fc8b1172fa38cb2ac8b7ba943ec8b82a9a5353ea08408d23d4ba8b97c558ebd))))))))
(br 124
(br 105
(br 138
(br 99
(k 9 13 0x44482abca70aa439ee216f75386d5fa84116f529d3a5088897efb46b044961621df66589d1970d474a6a3a5528892cec92c2c43bec448facb2eaa422d0620b3b42d4e22e022e68b21cbf7a9052fdf681053cbdea2044bdea8712f7a9f552222a308d5565e293412361a7111acb4493f4bc4965ef715ea350aac23c45bdc479266b4e89f0d6ab0f5418f5389729d448cb06f4986f479ac25e359bd1ef71061ac92c2d1ebf5488322c4bd16f71094790949afd42bd1ea9c882becf5035d2e2e7ad44e249444bee2217e2fe22fb0a79790e5fbd50222c871ee7f1257b8fb11e498fb3fc957e6d50865a3432e0a5197efb1023ec6428c8799a4e1967d29c8b97bd582a507d918a129ca49f64e53e6624697a7665053a965e998a74ec53b2e468d8693b21733106408fa42d0aa78c8bd23220d426d055184a28c9f42869e4bd3b276638ca144248507f1ad4a619e83d997471ae9e424615fa364a1020fe5fa364a286531713e2067ea3ccc5189f97446a9a42a04a5578a5142814fc9df6b1)
(br 81
(k 7 13 0x3d5110614eabc809ea88aa48692a4451a05fbed2b38a4c7da56690937d916f54eb045c886d05019d9ea8888f50b0c2bcf5388b98892b22e4e972934449793af560a9429d2552526474551b5421b55e4cd230c39fa5f3b1f64265e1e62eaf86827a143b90a509b44286d50cbc18d0a44abd72b12564648bdcc508e32b5792b2571715e4fc9c80cfe921f53d11d2367f0122e9fcae2222c9f11638cbdeaab)
(br 63
(k 7 11 0xf54ea042549d6090545cf7408811030557a7c1c53a1549d50af43ece28885fa3d425844ea1a7d8c34ccfb7ace4712567dc45022048c9ea9d0bf3de767ac3582a504291b259183e9873f51e5645d190af53cad021b48d0a736c642ea3a29d1b2b27ea3a2efb9488cabf2b0a7408d61e4619fc8c5292b3ec529e55e5ec5e1ab1)
(br 153
(k 8 13 0xb92222ad0a4ea04c106f5288153850af51e0715ea748157837d3caf846c069ef50a0bd502205433d559e4529118b832d82a510a7a996ab1562050136a3c54942608853046d16d029fa78fb2a461ae4428a11e59688aae7e8714229e9faacf221aab2e50a608c31829f9d838aac55ae45591e4ea857a12b27d4260d3c5c86155cfd961564994a5517b4710a184b68157a544654209b40c351957a761e45c9b45ec640d741549830d658308caa52f4579574108b1169f53956812524e956a108b4e845a049d4fb05eb2f21a558852f51113f43b2c9e32c499573f2f842c3488aac6083096d0a814f88887149aac2151a31926b9232446564ad0d464ba29c774283bbed2b38a055eb1)
(br 162
(k 8 16 0xab2bc2f55e274fb5288d2f446c34f5559c51111128288a02855590157838af53a4454ab90c39d97a21c24a86ceccba0974ab15e58492d065e23d7ebd22e86a4a7da94e249cc38093f11ebf88aa436826dee851ea9d538a74048722e7da16bf549394643c8e2af4454a22e8512b8babd1124e97bd5562a41e4952fe57030bf54c44f514e5ca1586810cb1c4ba22cfb4091a2054e0f25f924b9275111195c92f86b2d4ac12aa2aca3abd1a1e4aa8f28515657a364a26c9f049afcaf468de120388bb555796c93c0426eaa468ab3cc9415f4748e9f193e85f0794dafd8610a2149e9e48d65cbc1f5523689ed550a9f12f3c88cc2ccb0e69b126408e72b36abd4eb1)
(k 9 13 0x284b19285fa76530b136558a94f92624d5f230715c9420e2af2e4ab2948b4089f2bd632b13a2951e13a84cad7e2132317a4693b2b57d1c11eb9308ab3c92b256bd13e61ced3af70a508b5293a4292aab37845af42550a54916ab478589dc4689d3c9024951f2b57855984852744293a812a494ac53f272168b8274b99ec5c8688f5ccec24ec33f9289ec5c4f556f71612c29b92cfe463dc23556162a75cd3cb7905a79ee4ea7c4eafc4a97e184bf2554ba796114a53d03517ba3c559861c57e1c4544e29d4f88114288c942e56150a22c347cfe562a36d49453a4b193d48c84ea864b6f2a2928b18cae4848b98ca4a07f252e57a4945cc659628453d4e817ad84232cb58c365e109478285868f162af5ccac5f884cad5f29058ae6769481bd2635c9432c9e4fa06a7918b92a2710c34a89d5fa8453972a4a042e55eb195d3c9285593b47c964649509038a948147d3e56f70812e4de22ca51ee52450cf69eab0a195a02c34794b4ecfb162771632b5789d0817b92a58aad294fc9c65a768682ea85162152b4344082ea3d428ba78b0a84714361209355972b11262ac8f22d4a11693294aaa192cbed26d))))))
(br 132
(br 134
(k 8 12 0x9198498a82851c4a309398abc186721e4954292345c3cd6457a5e9338aac4a91a0b651d048d42ae44ccde5164652d234f98625e1ae674b4993913337926919c6a22674f5454b1864f97a499949188f24d7a79988934e461926439742ae9996ca328a144ccde9198648d3e53d2f499c682a9065197415490a46b048e8cb97879958631e432d362f4cb4fdacba13dabcbc42ccc9589f9786b8bd2c2fcf212b949b4793987927d524bd0b37498790e22bcf2a92661268dab94fb2a145f8fe6b0a4a6cf2126bf46d7646b1)
(br 94
(k 8 12 0x2647917e97aa423479928631e656b1088bdc4dac4fe073499e43fa8441aa57e445310a2a92c4889324953d2ea844467a654fcdc42892ac44bd96a91b849abc4a9bcf2ab0a949897c956b5589310a9557ae42bc0fb253683b97f253cac5260da894f81e64a32e5e935488b10654afc9290b98a7d320798ba4f3d1167da6f1d1163f9521165d3687f3c97f2550b1c7a8a9214b663a460f2f5414c715214531d7f0b3cc94548f2828a97ac8e6209bd1552bf152f78883c85d36c9c48cf25fbd449a231d09318e5d3c90b4dc93a7a4de96793dc85a96bf36c95428f)
(br 142
(k 8 13 0x2644cae4519722bc5593ecb25e11e4fd2d2f2ea4d522ac978857b946b91261bc9383823ca26f1472325e9395aa6a2711ee5f8f75c89f11e8726ebf3dd53110a92ac7e146ab428adcbca32fc97a4683a6ef7ae93328cc726e63afc978f791847bde22ab2a8a327cbf61a843f97e438a331c7f2fe6e17e7ba7b3705f92a7349ca4c74fb0497a0e958bf2bc9f11a3c8ca29efb287074ace2939492f2562d92b38abc88a7d5610aaf5c88d16c979f687638a31fca4a7c28c7f2fcc64f98ea10fe5753ecb18e2f8fe5f87d5753e9317e4fc466eb1)
(k 9 13 0x609ea32e4aa90a32fc49d8e949865d9a897974bf11e4dd7ec31ee25aac5197e9392a8417263956a124c24d569b0e62858ebf92ac4889821565c9331115e28ac64a4ad258285c956146c17ac8c265eb27063c14639e56325ae9f45588517f114c8855c8bf17511262889b4439ee51a15422e49f60881c8c57c9cfb094ac4da60cae0a0fe63c0c5595eb91731110b4798e5c95e4bca3222f75586d5fa84638ab31e464bd26126c75f852e5e9348c9486d5c98f47578932b64de5323818af2fe22b19286d4149920aaf2fc2156da5a5e82aadea8d22231d5e127614e4cb2149ba2f1155831cc24a4c798a9cab0c723c8553957114c9310cb2bc855593261055dbd1e57c457213e55c4427e227b9468524a6193e196ab2585597f2549a226d0494f2c75f86d2fcaf0e641883368aac74f8bf09b9b4a392a4e8f619754229ca30c7539bc949fc63946bf046995170cb6b9b98e2648d1262ea86529f608979039b9b52710a31d033f97e1ec18d728557d1c40ccb9b831abd7211a3cc942bed727638bf2bc418fe9f17e8189b16d5f47949742258e3b9824287913f2745c92b1cfa13f3725e57ae43c8af27d463fca426e7992b1cba2acc718e9bc5c5ad8f270e63064e52d3781ca4da930b9958b931e2e1b49f9b899a575f2de4f88d5fcdcc62ae1fedf2baac45633d))))
(br 96
(k 8 13 0x1bc444f537a945149e2fac442d179ea0a45d1909ef59787ac1482a3220a8ca75eb2f5289358a9c444a13d54a5886f116a52c54e07941482a0e8c9ad4a6f49b1c889ea5894a49849a94be41c17d271911931d4af597a8c94aae2748199a8a6391d4a90b4443698f190e663c7562465115183ed267a9b47d91994a8c498a7126a57ab1e0a9f1363e886a3acb538888659bd3733043b2e3210243b2e1aa75290b25665c149ec442847732e7b1909d378a72049d31cfe2757f1d4c84dca74ce031d44431c81276661371d4c8a2c2c42a6d4f190408d2136a98e94a619989b4ad4f0d4fbdc24d7e22d3e2748e89d9ea7d4e2fc9f2d86f24c58a7a4f4b18ca9c24e328bafc29d179ba529f368b129c2651749afc49ccb5383d9073d8ba7d8f03)
(br 84
(k 9 16 0x9d2f51715e9c931a6aba5ec2c4ad374c69a5e96311464294b157a765e8b12022f4af58d763212f99af60e514579429d13b14aaf3c96250d744f9620d70797af61688c9417b018c9314e6168890b4665e4647d51bd428c24e03454cd362bc9f5589f7d91928a4a9472b3ec13eb18ca2333ac88cd44518559bc55abc9f9987a9bc5ea3cd618e6f2bc9f49c06963d5072661322e50a81a8c665f1d04cb1d1e4955e4951d26280d152a0e64fd14c71364998e102398b74531d3f1d589570d685b1c55cc78ed4445d254d8991018eb0d25b78991018eb0c52a4688c96b624b371071785d157f032164c537889012851140ccb8c850a0e9d28c5e88f83b1c9389d2ac558a14c51e6d0a18c97ec78593331c55b2e0f5d9285594e6f2fc9f09d9965e9574f3791e4dd7d4f8c327c5593e852f437b2ea2466233310a30d422fc8f88a8c35901445561374c94a8f65b1e3a2d652ccc92a833b25e379162951ecb0ab27d3b14abd32d11998a0ced1151888a7c53ac44491ebd2958f3914f19688c66661bca795d461af7)
(k 9 14 0x85cbc42d033d2bcbd0812867a22e85cf4f245d0127b0b4aaac5597a14e812867ac71174451d23556a30a7216af27e8a2169f9b8af23a9f55883c947dc758eb102067b4f538c757892cdc29d5e4fd144953e2172557b1d6303058b1e4a1625598f2585a2244428cc755c1e3a4448128c4cd02ab29c27ca33094e61ac61af721624b2f28d325c8af2f4b917a991e6620f3311254c4f31707992a630b388859eaab1eaa70494a8f2af408af254a3808f54148ba1682cc48ba1628c98b1e0a7122e11a3cbd457cf6160b663abc1f5eaa782a0430d574a857a552f9998e30d1751a842866a7a899518af55ca3132c782c06721331d05caf62f3d097d845794f194063a22ea79e9e48b8b92663280a8c2ad02404fb29ce229c932f53305a88869c481404388a740a0285216868b98c925434e2bd23a85840aae1a809314950b0a740c3491c0676434714057a17b250bf92c2c5f9871d50ce5ee1c501204a117e5b20214f1d45d02509fc4f94e4155e49485c5d7ec72ae638af23ac715e53cf4f223a995f8a7265230a74cc660b5117227d321e5514c4e280814b23539e48d07914a4fbdd4f1940d16069d)))))
(br 123
(br 96
(k 8 14 0x1452e43fa8c40546a29729f12b204fa80972af0f6c703ecad464345186f33c9f99cdc6592748d2b2573357d153626c235364eb3c3593685a7c52c85ccd3e1954a6f11f214af40d367d1458590d51536515969909f444af09f9bc0d3385a9d07190cb28d7232d8e2b44c94b5d04da7d5b090aea7cde28cc74c83da7c63a954e13f1384cf42954e15d3d9367f2125b4f98f1d9ba844f867a8c4e9729f8483fa7cc713e20d233b8778f89f81942a34c92b47c2049faecdc9ca570d23e50a744f893a7281cdc41a741be730d529b431962a308120e5e91b1d4f051364f91147c4dd3647d3741c65413e8206a395a34435374dac44ad1a9f8489da968191f40d3a85a0ca2a6c91a3e4ac778687b638774ea8d32bf)
(br 84
(k 9 15 0x9f30d164d9971d136a599685c348589b8f858c2d5e21ac3264a565d742890232d865894b15084cdd362133726e8b568c71364255d45cde3a32c9b13a8b1094d9095191d45cdd9e274a3212518ad928459bc9f28e3b3761807392cdd1ecb123478fe06f47ccc7f9ba6c09d379a64a8a9110679be67259ba2d7aa11112229f2226f9b9518c9199a9198a8aec7d1920e8fa028ca74958af47d3a424918671a46f8cd757b250a132e6e47ccb1519199421646bd8084d8cb378891f32c2663e6555cbd10f518cc742f4cb47efa196222bd1f446820de2e6d65293721e23518cc3666202b0a133517a2f6964ad619fc944458684888a129b2132b9291f32c32c461b3726a40488c366612f4dd964dd7b5d92c64da4750d11d91a7c48e3aa1083a335d28325069a0c54fa0fa4cc8c43a963a2961b1f077868fa30c4650e7d1f8a0cfd1e5043ed351d0ca8ca830d4fc454644d230fb1920289880997338c911575099bc743291144a820de4ccde330d119978a0a7f1346647150855055e888a0a65965ec958eab10626ec326515559154644363e8ab0c868a19ac244350623d0d4d93f558559368110238a0c5586f5e94a8fb4c94da24aa513a4ee1a9930c5753f928c333d3a44488c25039b93f26f2b86a6cfe23a86a643ea1292932ab638869064ae123ea7c9ba1a63a946389dd761a9909b9bb0c3e8991f4ee4754230d0d22a7d88aad46bf)
(br 78
(k 9 14 0x2bcbda2a12145734128a2be13314042be8a988c2494a740857d1602184814042949f53c0c30a0222693879819ed02af06194b015c8af40c550719027d03035381bd3e539c491c057a0a73d90681247015782963e7115e14b6131d4e810495cc062a1469292b579c4539729195f3184c144ce7284939216823e82be268fc545e93d4c50b092894113330d0520a86d06b3394545050557c24e2212510a291cc4249471f4c91922644e2b411019188696e8222c82919809b44aa4a4e53f808550ee38d647da096e2b1f119494a2a723887742d04de0e3413eabd02ab02acbd91a3f151231471f2f4c339a0827e731f23e38af44754598c0d862f5030bd95a466122695a0671848ab08fce4ee23255e466b4ae06a34c816d561412daae2b1f156af22a4d91961c0d02bf16f92a6e5f90515982a3b2311d63a2c8ea4a4de669b5e90514f1d12583a260b6818f97e4960b3515e5fa6653c8c9282f64a9aa3b692d90b406662632544d1d639bd564151326b1f17e2fcb6998bf51c94227372fcb651c758606f63a2c92a6c92916cf11622eae564da519010df134958eab119458da464ab2fd46c38a85fb0c2897eab11651a6e5f93d4544dd17255e826c8722e6ecf2fd865d1254dd3645889cf5154744dd3739099cdd37255e89b54d031139ba2d86135506d32b1b48ea4b330831c4c28ab1d566f1254d8639bc63abcbf55c8e12a1)
(k 9 14 0x1e68a1f5019990da0aac5e83c97f2b3f8da47c2c5072f4acbf868a121432e326d5c8958f27d091ac4184f681928b14292316d0b41c644d848d2b4dc956212540861479ed4abfa28929167928221a46a064a459843ea4a44d2b458469032511989a568b25645923a0d5c929254664e4948195a47453096c4bd233b93e1c65629a42c65165748c97e8111148d6240d164a6d55c543e89b58972508b112b2dae60a2564c44dc8c30cad1e86ac57e2548d22691d5c505554a891d55413e91b454cc284de2347d2f6467910b11a715068a4c666850236ba7191865cac58c9471829b5570922688a3a868b19183e93261c4486d044c8992c4fb2355891ac4bf2324181f64ab19197e8f43452942b9101444b1246889864a2841c63e50c154145927111294ee4fc7d86ab8a8b108183ecad5e6358d142c4c30cacf9ba8458867cac27d63039b85d1f57305058a4a7d919410774793115b494fc8d0a5090511a3692b3ec8d5e505152bc23483c74ad9193d2b66e9f88aac5791348c30cde2213f378189bc45034c84c91a36cdc9ba5691aad42bf84a8c4754210b92a3a88cdc1f6261c60e2f6032355814301a7865d3e332f0f6405572311a5597e13f592e455916a550c94588b148d1a2c54227f131028ccbc1f64a53c8d5685162294b18288ca948929e8cac51a24acb1254154a5ea2d4209f58943255f89aa825fa7f1306f50912409194954b2f0a1234855388192c8d56618a815a9f24abd458ad2c422e4abd65a46a10992c44bd0b48d4e22d7aa192c1417b233d84cc9616bf0a19a81e596990bd929334de3a8aa84de5045e8bf4691d2a8db3788838a6e8d0c27d05fa355e4c9435d1129fa4b1591aae12c7))))
(br 129
(br 95
(k 8 15 0x2526d28c4084da3c81a7885a3c49936818bd14a297a9d1365081b5261b5374558c243e8c28b89f2644ca0c5090b4ca4d3a0939bac42766f0b84b1c132bd3fa3e2942964a88af51f2d84953aa52ae63a7c18ea2a3e2e84884a3c9d92af4476ae275455ea64d65a54513b15111a2af6160fa24b4b08f38cad3784a7ca52654627f454244969a8eac45163a45d254ea949924a425254e9094966e20d3722242e6325a2af5361119b89d4096ca293a51537339192a246511a2a13373fa6c1f4ad296521747d2b66ea361aa4264d6257094984ea0c84a2e9493a932d91945c4153d94c24da26c06b4692b2b9488d24e6f0915d9b93a995184f93235a0c48e9e9b9158ba4d8ec1)
(k 9 18 0x13d2749e82f49f65cf52b26cad92c246192a518bd84aa447d467a86f27c65c7e7ac11253d5624a44aa04093a7a2f2514e8bbd68a3d652b12e62a28cb6a3a2e5299283197b457aac61223a92931a2a7a7928d3a0a79e9eccb28c23e120e27b32d5eb16384ca2e84a8c63c744fa665198e8fa03150c73ea2f3d6089493a528cb4a8998b936c5436a530958abc3795e2dca727caf4ab0465847596af454479253fc2562c713a0a745d5f1518f0958932a350c8c143331734fa5820d726d123a7907450851b46141830a35eb335887a906b1284b9518a315e196af468af41ac58e1153688326e6620501a28a720c93639e430899808a730d42a34e8c311e57a0c14e3ed362a5346399653c76a22f436c555eb10a51169f41a8d5226c5ca7ca714e2b249ae4a54fa0c5793314f2907d5b88152cde7a24d8e791334d926578cb6387acdc3e85b8eca47a842c753ec741ac4678c70a54ec05374694729c2753799a7c5ca6e2953b1f13acf41a8d8319129368a75184d906a7494539fca34e8a31426d1474ad4627a95ac4a136ca4b914226d2b284fe4c5254ad469d8493129f25091a9e7b5383dc65335129f15065cc64626249c2e4e0589ee9e56c944f858a7d270b0b147832a3c569fd321b53ecb9bc258e2dc11a9939a7c2756e13a56cdcb91099b9194f5355ca34328b98ca0d3e8b0cf4985c93b2b253374f84eadc9b8aecdd02233374e91f1024debb195ca7c2963e11f46a7d73694596c4dc9bcf5298f80934fa96bb378c841a745b63f292320f6459971f14a65c66bb375392713d4ecac9f89fabca6126d232274b98fa6e26e4ec7d3247ccf5389f93a5ccacad92624d3f3784a8c49a3a09f32d0249906a78cb1d8305))
(br 132
(br 99
(k 9 16 0x2ba8aaf483abeb6b105d4f92f44d7a44c5690e2ea7c89af44bdea9ea4e162b456c951d0c22f4610c325ae8589b4bd9ccf5964945ece48997aa945646a108aa4d6215abd898932f4f51264c57b233d9151ea08f1746f24d42bdb5c9c5cd42578b9a857a2b2a156c4d161433d2b41866f2313e5882f4df6f5095b0f2a712537dbd320f2992c4398f236a85272f6582d8df2507949abe15a9937cbc989ea27d162bc6f49c9c3042f4e6a12c6ba142bd2c67217a7aa7c9393cde17051ea25e8ba6e93588a926eb15e8c117a991174dd262bcbd91ac4f627c9928e979259b86d2762a9385afc224c24154938851aa5ea15a892a596127acab44f64e9d2358223a89112ad099cf5828d88882a0c26f0b4cc82a9cba8b5089e95b110ad458bf51a842a55a14e56cde0acb4c89d2a4990894f95244c4fc14bf4c9844493254c4427d0624e6f24a51d5993c1492c4d16a15e83f9129f123368f2871234f9ec2855e105a7c8d114fa0c50a223d53e4fd3357a8d62fb116589274bd3322c97a1d424c41c53b412649b913aa8cb5566232e82a90459066d2760a266af4bd4653d3f4bd0e21d7ea19a88713a710f26595a17e89a74e2890734143e9e59699226274bd3c89d2b50e2b456a257ea13787144d652844491a4c93f8ad24cb15e5099611258abca115e5fd545097a7921d6c3c96250a9c438af15aa1519312b56333918a11c42f4f24e8da2746d5090d2f4551b5121b4bd54cc449e0a0e2790f29926ea0aa44dcda4ea865e6f112505053887d20a7158abc9ca2a5089d4c86d0fa732271538afd262f45893345d374fe7a1130b4f62642d7e8d1323ed37449422857a27f3d44cbf28c8b5695426f3daa8a3468a3509254f5626d26e5eaa622ab)
(br 87
(k 9 18 0x1264ae167915785c4c95a4e45d2b49cf24e5118996c4e842cf50d3cccc4cc93468fa144a14ea8c28c4c5274b2d89d28cf6254a34d9132557244c89ca4b909549c358224c2b8962546321a6d49cac949722ae9386831d15297a9ec39a5286a6d622e441a564d8b965adc47572b15087d53d2722a89a4a86cfc51962988b14a6af5b1524c4713c871445314a9462f44ad3f389b56293152162bd22e54c36633355c8c4fd562746d3d9454fd3612ac12c42a4e2609633f498b727e93518a108d60c3437ae44351d38aad1612651972558e72f0952c47949946398712555628d732b0b1468f21e4e60e2b112a4697a7955ccc5c9572717a234b14f65209346b0449ac61a24d720e33310a3e8f2368e29355cfc7e2e446879549c48994624d1328d1ac10b72acf22ac9d898b751a842e5299392324e5e48c5c92386a52939fac6ba0a0a76267130444d828d1e44ea855afb0c28691e24d311853a26d522565b48c49d2c9584dcfe4624e96731f624e962969348eaf29036a4df60da93a5c356216238cad1722f5d17a4689d5189795c9342cdb3115b0e29395d5c3887191a2217a791626d49cfd56bf0c1b4a462627ac8c519171313a24ca35ccae8e2756928e2759e499eaa39792b0959c56216d36cad472912b46946b9057498715bc932d819c5f49562932de2c5267136aac7da564c62628d720ee5d136b72ad429d9f90b1821b5632b17e56a7b1307112b36ac5264bc58cae16ab2de3e89ea54555354f6568d60ae4919237da6215731898989c455a86569dab8a313d89b04898b19ea627a9b45194228d628f2262f49f28841a7ce228c92a26959ecb750a7438871858b12568996c509626db7aac98a7a1f4b0a4a9d2d85d1f49d51ae64f05)
(k 8 15 0x13f051f733137508f57d9294f49484fcde7a933d60a6d1366589d2554224688a7cb70b786a545261a4689b27ccab17d84d92aa127a13f3d4ea52fb07b4f9364dc9d4989ea75eb05939fc1ad3e6796e1fe4e9989f2dc2de669386f13e6509f49a365e6b07f5ba5449cad4fc4df61ea9f05b5ca4cb70a726ead0de41a7446ae6ae19e4fd5d4214e9d7ac9e0a8b05149d2e50d95cfccf49a227a88d09d2e6af2b04ecf64ef5829112c4b724c4349d7aa229f222589114f9949793e4f54543692516228d7d83ecbf2f1fc4e84ecae7eb709d959392a445c9e6ecf508a127c27656b723a94832bd61a4ea644a5428d13a3ed2b3984ecacfb8aa4c2750d9189f9b9373d92f7d88d08d38ca424ce7374342551549a7657570990da8d508b7265ea11a3ec5495a26948451f67e7349d2d7ea3)))
(br 99
(br 125
(k 9 15 0x274bf11641abc4588b368a34eab4899965797e891123e8811968d36871146af4e90ab915a10b45abcba439392742bcba618297e51a840ca50cfd46a91065091a14241c9e2608e97516a1274812468d8297e2228d51b0420a8322d3a2268b14722e265fa751220d5209d4fe0a830de0e256c9e0a8b50af4368ce2255e10182a053a2fc9d235822bc8921d962e47a95e4f62256a044e60a20a670a74f974c2a10b932d1a5089f89894ceca7a7b2782b05162229f2fcaf11ac151a94aba8699810a50a22659850f33a7882d3c3d53a9f08951abe4e56d3315e889522226950a8c27aac9866687222549026b11250902bf9faac0a193a7caa0aaab087234c22a90aa3152266cb3690a195050e630a84aa9f9f84088342a7c8d6085351d50a1450a248284f975028313f22333c0aa245e7247499bd50a28d820e27324e9d871919ec8330a355eb1)
(k 9 15 0x294ad29ca30c253ac4184cb1173694f30c95622b42db2e26af1263d9469d1621f5462c59689b04518589524e9829328cb6858870c2b116243c942b64a53c4d9645a841164e9ac45c4d0218442ccb30abd6210b579f4b944c1ad3e52b2d820c227602b91419d996a90f52754e5495e810f54e89d4091a3eb044e89d4485465e6b54af43393b13b9296cf5578499f582b1419251473b42c112a50a7368c2b15788760b2c274af184c197860a949f49c41cbe268b50c6417a7aa7682224935485693b414094227c892a497d4440a753f13f42844caabd1f55244c93112bd3d53b41359110a99289d91d3c18542548f50c2a14e8cb3d6a32f15245c615084ec050d11256c4e833f438714051122257984a8a7ea910144e7e0da8b23a6157a85464bc24e5f514fc92a66af27e17a469c42364a428e27d57c8d62ab0b13e9512bd4e15e81216a145853a04a14e8ab2f4b92c45390b45a84c224c8581be9eb932d4a8b14241a9d82162508a13098215e932f4ab4ed3c4e98253c8ca08bd284ab0e2af1428b27445b069f278088113930a84b12b432caf4689ea7d42c10ab409722f4c260d045788b274c12be4e2bc3395e20cab45984459569d3065ea789c1446676ad8c1434588e260bd501a5824d827b12686a02ab91a26858a117aa9304808ab898a5cbdea9d1823047197a167a8ab899f6822c4a1276a914223481284c2445533f102508b11028d284c254abc4ed0250a764a1297ad6d0b20227511929eb7b050c95015e8509549c92530abcc1a48b12849d18451aa4c1153297ad2e2ebf))
(k 9 14 0x11d4b11f3d53e8312b47d3e6796c47d2bb0a52869fd4505cb3c82a7e56fb14e7d889ca4b92522dc5294246a7d730513efb45813e8d45c643d56e1cd3efba285391345c6423e1bc83aba2c50a9d3b0508b5b93e948f51267aadc49a968afb3fc9c5fa0a7d8ae44d191134594f052fcfb409192fc2565691bee1a117469f6950932de8087149a2cfb46c15721167d8cb4acfb39d5c5f93f257577dc34fe4ad133d47f28245a2e5b0ba2c4fa4f44ad174b44d1b1913f49d0229481a59198987923453e5291879236565b4abec1cc814993f4d88152afe8aaf09f32cfe1cc4a9630d2e55e458b950858a6c588d69f2562c53e7f073204f20ee40a3562af06f97a7a294b7a592f404cb0d6b94688693aa510d529e44f9ad068b8c85b93f4f99e8b02854b3f49d3e5b9fcaf073499021fcaf528815b9e45b93e2767a1fc4091639abe5613ab7102af3b92913d59d5e814349d4da54464791948d27624deb0d3f8949cc4191a8157ac5f73313a3ea2e539161f486c5c8b468ad0c29d1724e9f4a10fa2750d45a363211347d1b5d126509618fa74b913aa7829292750d129adac63d697175f88693a5cd7caf2fc88929274ba1fd273f13a328349267ac343ba74fe1270d2757e2351757a943d53a55d7e57adca5a662742e94a34a222949d7a9945792688a367e2545d2b49d1ea651268d93a7df6a3))))))
(br 128
(br 129
(br 95
(k 9 16 0x67aa4c124cd3152a307f33d52609a651a642648d518c133d06b5054c74814f97a5285299ea930467ad56229546284b10a18e94a58b0526102a928d8614aa9304519521529f2c5a72519e1d469a053e20d62b51220ea2754a91518fec39d96c5893248d11042ac442b0491ac9028896d3e1522a49139a7c5aa3d862d4b723a2d6229f222c318230652306228d22e19ca961a942a4fe1fc770ff1d1da65462943694a29522b11625e94aa90a52f55214aa92c4ff1711a5e860d642a4ff2358c24222c14f84f9b44fb0562b518e2f4f54b51d1fc8ebde460fea95292d13b1d60a65071b02f4b1204da5b4f863608b5102a923d861626d122af0a59bb1c489a663b05261095894aaf1625e917123251229952aa4b50da1b52214a9d26e659989f09e995ab05070b0c73054a12226f0936a4c4e5158ba12c7305621078ea64469621064f4c911489029f5a87331c63a043689131c6d5ea3c2c4da265821fd1721a4e97a9952a0d5214a3051a61084a7d1ab5122c311b26e659691b8ea1a09191a6a9f4ea65466b0bd4e88e91a2757b2384823613235a88d2f44657a91204488f2b18a840aa44088d2066ac31a61bc8523d2224a8113f23125a9cd552bd0fe579092a4b52eac4da0819aa22174a8a5b1137a2e2222e9fd8628c8697a7f4c87f1e481061974fe9d23e4aa95284cd0a4896b1109134adc45d06a50b5418f2b12524463621635c6e3a1473721442e528e9e61a9906f48937424b53988ea52791cd2a535292528ca133536a35829b)
(br 105
(k 8 13 0x54c7429d1a2d4a98ea645396a60854c747726d0761846cd52d0ee838c12d6b31d4c84895f0914257c1c9b5ea5429e5a12311a4ec1d1eb529e6a182a723e3a2a49b29d861ec2d6c28ca2c2656a54888c35829b4f8a90cb1ed8e8f08f54a6c1ecca1ee324dd0d4da7d7af70619525d264c11826724c42ccb26cda26c9360a9e3e2466b246cb24c1e62a12e46254bd3d8b522a790ba92a530936a6cfe2132d0851e4fe32d8e5ac54469454dc1c28f092d49653e165352d2445ca35961248899d366d0859286d4d922244fa26d230da5ed1c36a4e122449b5a9ed5e2d421b4f98a6f091259c891cb52248e1244421b374dc8d6a7b28a2327d246a79691125b235a88ba529326294a6f23849b4236718e89fa766d0f64d93b2dad6b25a5394643293b8caa69a4fe2315084a4c98c465a16c254e6b50eac78e891424b586b053eb1)
(br 90
(k 9 13 0x1ed0b234c729caf0a746b3cc31871d0b62651623b4b83891a6536950549829f30c2a65b1109f33e971d3a91d12923294c753f4b468839ea8f97c2760e445233d9fc30516304acc8cd621b1113b233da7ca59297ab3d32a32128c9822a519408a92e44650626d1ac11163da042060ec31162e53e4789f2e51acf8e88eaa44550645ae48e8f64653ecf26ec3888a29232d0424f646a3cc79689b424cf3061a1170732d3b3504d51ecf13f3fa589d9689b91c7532f7139456462464a88cd153940c9515468949b48cb3c1b5368c959a7c8cf524a36c56ba1364a5833721213709acc8e1a33cc10fe41d1e4f89f256b22771541d034b035aba4fa3e9e2bc8da7c46cf7a4a2aaea3e7609f7ad25592b29b136526baacc367f238e828c8f6792c28c9b23cea466776509f1edeab29ee23441d3ea323694b3e97231824aacab70f633c7b1526da284191ea97bc465ab1)
(k 9 13 0x1729d1964a9467b8f75c894a44539e4488f25cc548aa4b390da3d9370958abc2dc4dabd2a2dccf252af5889b7b88493295106264d69f51b045495e6784093aaf528c11829f33c275824749f54a9447c7a93a9f6099e995188aaa4c133c4e99e60a6454982304409534793ea9a68a93063a534409ec60a7ca2c753aa57b836c6c2f50a11e5caf522495090b9a7a5b0b36abc22eaf48a12918535228f8ab1c24b4d8a87f27caf22a8f52aa41f69a4a54b9685b8e89124c9f63b0562102af0813c87b52d2214ba2a9d093686d60ac42362bd349da596222d3713e9d60a8c1b6362966e515350a73c9234d57896a8b1d4d430d4b4d4e84ccd64da7d82f746c640c752cb65215e63a969a22ca914aaf31e3a4d463c543d8af8d98f1d15e63cb431c7b91c1d2a0db1523a2532336c240db0994cb417b25476122b2a6c662a1b4a5a4c578854f91947b2e5ac758883a54476361ea6923652cf19ec30cf60a642bd8e36ac54617b232469bc4418eb12f6471513a63861932a317a61aa44c996c788cb451a3226c8cb0d3a638519829b9bcd43da364d860cce3214654c6c9d236c796c75eea1))))
(br 99
(br 138
(k 9 15 0x304d3284698d63d889c6516525f62d4bf17f493d63a810fb4087dd34da17ea117ea92ec44408910baa12c853a8429d3ac13488115e659f4499969d5cc14274d21a62213917d3a29cfb369a60a1749d2163a174852843691d2ec443ed3150941888f78ea0552ab07b32d4e4bd1612a7b1728b14630516657d88ca5b2f10243c755625a8c9ec1edf6c108755aa57e0cb22e5e6d08b34cb460c7542a513e15e4e9ec38a2e0a3d50520a35c65060923ee323d612165194253e4654a7b5f82ba8b4ec142760a27632830854a88b1bc9320a7b4eb4d7244cfb11ed32aa528a52e83ec66267baac46d1e5586f2049123c9f41afd523eca724e9fa5e8b1965589f4744d683432331346d2f45bdc4788324c424be8b21254a3e820aa8311b34a2d3e106cb10640aac84a328b979742129d5591d4bd160eeab25e0df4334a2e0e9512623a8155afd42bd1024a92210996a72fb2d4da09165a5b4725b4f8693341454aac93a66d3095698915fc24a69562474d69a9c4fe469391d99bec16cf54f8cb4450eb51a62ad4e0da8717e9529a917d899a470d4756a33b381969f69a9c25a854f8bf4a922fb05b5f922444854f8f51eacb47ad49226684c6484afc4287d2153e29d2ad3099a2f393e88784aac14a519b50e4a8692e4bf4650a194bf48bec7a89584a3243672b52f9110b5368fb34cb53eb2caea1b2d06d214918c8850fa49aa55629e8ca7c1b4fa93699090da22a457ebd92842974bd1261173ecd3392e519419093888513e8324cb622e23283205f66910246506b9a69b542b1)
(br 132
(k 9 13 0x60b4cb525aa120ea90f525b0754aac5a85d509522a5562fc5fa84a78b5839d5831d17e5490d4755634cab2fd2617e91c6c5fa0e48d372fd835d508ff21655cbc8ca0f1312322ca1079919dd56f7077558fb59491a0e60cd67254afe5a2ac27ef78e9544be1a44e5b3165a64918d383832e4648d425f94332e326d3d6ba2923055253cdb7d2ba2a48395d91a6682750a1dccaba8ebf12536d3e46a98499fea1126919072a5ff259fd965a15223665a6e99aec8d0710e4993217e99ae8bf54849b4cb52fd2ac18e8a324c48d1b6992324caf55891abdf74f1a67d8751b541194790daa9919dc1b4c148c9648ca0c6cee0bb3f48df6bf86ac4658f69b8a125aa9559257d92d1224c9ed7e162ab12558b4c152509b64a0c27b4cafe62132fb12550952ab07f898912a4929b562cb17e5c8bf4c92d0db2549d39589ee4625a8b0913dafc2c52647916d302ea2d4254aae0ebd)
(br 123
(k 8 14 0xf719172549332d5831d11b495225a983050b54591917f3916aa98dc4448c2fe3a82b050641d1625abf1829190aa705f90f1d42ad4f620ac116b0765a6448d6a17e17f2d0ff2fcdb5d9185aabc5ac4582838d8bf4649291b86ce44c94ec117e464d32fd2229cf32d15e888aec752d42ad4f607b97a9c8f65ac432d829687b22ccb9c896a2d422647b5fa949c91641d2322d2223c52892a273983a2d4213992a4491a369690a995f8549170704ca7cf72369af413f17b2341e4b39428855a83694b392723c90a52cb54248ca521a96a1442996b50919eca53b9969d4c8694c47d0fb252232d27f1d0bd103353e911989b44666a8ea4a0ee9996a9552ab)
(br 141
(k 9 15 0xb1162d313aab09d55885588ab21aa34cafc1749d5c9522d4a92fd3215e86a3ab510a2fcbf2d589274b57a10a54ac42d4a94f96da62e4a925a9927254ac5460851e6932d24e4e8995a97d5723152408a1146a92d6222fca182882a23394b47a9022549f88aa5564944fc91828915fce450cb4899255357ea95e85094e4653e558851f5473924aa91fe17e4a69f5d14f4991cb42150e559065750d9fad5626d1054456a5c9562469d15e12a9f69888ce49f5fa457a2fc494a6bed220f2a74950b2d086bec5ec943ca9d0a29b1907ad31e4bf48ce44b47acfe4e12311122af9c90d4753f42ad5622ac14e792fc4e9de472d16b1105fd05654461a1e4bf10d91d945fc465a0fe53d3cbf8ea14275060c288a7da62157ebd4c9ec2e4a917e174bf509a63a1435d0fe1ec835a94f233fe0a0ba36a0c93a449512a5fa1441aa6221051063dafe230d222508d3284ee222831ed7f1d069829114f88348e5e14e7b152a37f888a0c519ed7f2d4c85793efb0854f95e7aad42153e4a8852230d4b532bf132538ff44496a153ed30b52657e3d495578578fb49e5b2329e5fa327ac453e831322643ec65064b49113e57a0df63fd111ff2d69a8d62c11514e8a9a1a99968bf3eca31f64b5428b6087d9569d099a4cb49692d7d92d50b064e0a7a7cb453bd44594eaf27e4f87b57bec3697a27d2f96a8449496bed2212afb265820f69126546bf13aab9c89f132bf13225496a64ee444f51ff2d43aad52a5)
(k 8 12 0xb526a82a74589b4bd444a596b1d1054e9055ecc42c5510f75d8e865a7488996b582c8c4153a5a952126559bc8f4c82460b395e8af58c1c414de589350cb4ec1420d624aa0b1d4fb043a888b05234c8c11829495275122bd2460ee438ff51c758242ca383a66963ec4a52260952751f63ed3e5086f3ed52bd10b608a308742ad4f6995f84c9ec9ba8f0b27efb083c95267f84dd835316a4c9f73f8884287d54aac9c87754b2e477523228483c9526305077f8a94350791d2d624e485a462f43dac52993a44938912d4a758b0416a24f4f4e9ee462d53511655cfe0e14faec8d271173f60a660b2d)))))
(br 105
(br 94
(k 9 14 0x2471b2468da648c932bf2365c883c956241c48c34c1e6af72fc82a6455e0a7bae53a2c4bf3dc5893f828b1414478999fafe3626a86c7d237b9ec4e8af5c92747c1d233917e27e9f13e7d3ed622fc91a7c91a75322c4bf2bc8b10d589ee5fa7c49891a7caf8289f7b98c83a0a27dee54c9f5fa3c8287b48d079c8ff27d333f48cb49697e2ac9294196a3a8f7b84967f2d1314fe4a0de8520c8f96afc0ff3ba7e9b27c444de8f9684fcfe4af736aa44d64e8da2e7f90d28e7fc956245d7e26c9f136215560da9b5f95e09239a44851225f1ee589b53f6b11b4f95e630913b8a12a57e4d5ee8f918b11629b15eb915358aac244a92d9eaa9a3e0f0910a4e8bf549238688b424bf1354f9eea9156b9186849594c62e2a67eb136845e36bf0fa619398b9174351b84ac4fe4e430d3b590ce4291f091560fa8f2155eb904fa148113e8f54afc1fcda0fa9327d0a4fc7f95e9310a388fa9f54ac66715)
(br 134
(k 8 12 0x424f7247051115188dce60aaf09b8290591ad434a521ee7284afc888f6c30955791f6191508d84836a362aab3bae414684ca44f9867bc44daa90f788888afcf70fb34a12a3468539a4f746c8dce60ac11867b8851e6724b429d0a3cce496aa44993745dff099880a67b48ce4245f72d25aa925254a727f9392a622b59f8a912229cb554cb496885a08a94d85d2157e0ef4b0ee94aa427ca635a169f099183ba231b4b4488d3291260ca42a7e23391063c8fb96aa4499174a5fe5264709608852a440884a345d114ee791395a89b06d4985d519dcf359065349725483ed36519a4b93cd362ab1)
(k 9 14 0x1392744e646b523a1ea5f9b51a48d2798c2449d1f558bf2d5fe4ec5484a4e24f2905fad6531f9f893c266249c4092794ce4ae91b0991a444b50a4893a42d093dd2747c852856a98855a8c8525a5fa4455a7450ad646991fe284b5212425ff1d2e82d4e642e4f29424da1fe9921693ca448d3742d7f094691912782ca422d4e690f685996994eb044f8d23dd021a484a5a7520411651cb4ea27502352965188f7b8439ac9b5fa6423eab7b8ff518875fb0e0e25a4f92d619a442cc3839d45f89f7ba04da3dca323a85afc1431d2e909368bf3dd3a9f60836ca406d34bde5b1120e7bc745196a176224087dc55291f62adef113688b3ed829f2222768211ef72fe5a32e3a4d4445464457f2d0bf3ca5b1d60a642d4da1f4444a33ed362a2661f64a7dc44889f63eb044a646499fe494fb889b65a1462ad0e49c1c2fc874cb063ab19faa43686d5c93a988a9123469392a562af8d93f48cc10da988ab27e466093aa31074c8bf17f230a15fb04a5c1d1b099a9271365fa0eb52a49a835a66970912a3fd1b518a95f89d3fc950ee8ca8ca5a6621636bf4f91b24c4a91954bfd62c18e89529ea5a8c51a7c5097230c9f2fd531116a2d51d4a935526962a57e810a39ca124258252d728d0a12e8812a492a835d3e911468509b499a931b4e4a29e4222519f55644636a92e69a12a4097c206367f972a18eac62b17)))
(br 123
(br 94
(k 7 12 0x9b4d50d489728d099a130d26d22bf10a84972ab0a0a7c9b30e724249aa0a91ce51a5f88d2fd3220a91a35722fc559dc8c82fb0cab83a2c45d4c5f83dce43dc25361163bc25573f50a746589bcd49bcfc9bb3d362a7071728d86f1c45d9bb3d160d69127e27e7f5288527e7327e7f67a6d7e0a68b23c45869478d447916a527e4089f42896ccc9fc9509479b556a9)
(k 9 14 0x61a12bf2ac4890a55a64af057c14ab0d2bf9ca1222cab8c87b2fc48d0796aad329d10733d158c88ec6509508cf41caec7ca1102854cad48e91a464aea64b5143099b85f96a7b1425a82dad51a9b7f80eea34cced3ac109f264b12965a1fe9ba6c9ba8e3a44458c544dcff4c8cb58cb46588b32d9f1d5a852cb51d25a8e93a495114766e9b5f8659b4a5444a694a504b588c542467f9b56222a3fcda698886d08b34a8d4b2d1fe25aa352c75563049ca5a8aa944dd36136752059e41c40b3d86a113e618da11d4ee6ea31194766e8b32d9eb50995188ed251114a4c8eb2d1874b14a6192d475473b358a523acf2669b93ac313339a7d36bf0d2408815a8cb47d112232d132888752665aa323e88996b583865a3f554644ca232d23211e439849922c45b0e5aa3528969a48ca628124a4b6664b586a536aae6aa9136a0a124244f94a99968b18a91511136a2a52cb55e26b2d4e810ea396a94328b12965a6d5484c962a330c88aac11ab18a8a96789919ea99682356315306965316245447916cf54867a1454916cb4c994888da8a88890a9f60a6d6a11129672272a557a444c82bd4b1b9ca745593667ad45a888a3e9f139519dd32c1828a32bc3d9469f0f61473961a948487b26ccf2b3155aac49c93e3b89b8ee4fcc44fb3d0a44440a1446d0acf5a8a54ea642129b5894a2771f13685139519dd32069275062d4a33d8ee26d0a9914b8ec253ec10b13683ca65821418da6e9b6789930c2663a790c39aa232d52aa57f0d))
(br 132
(k 9 14 0x284429ea5ca347a996992c465a2a10745a64b17a841d2a45a844cb2e3b1716219e991feb1968285470714653cbf22ccb9fb3e3aa90b94693228d6233c8d0bf9aa3a35a361fc4fa8e462368b67a6427cb72fc4fd5e3619546b14288b65c342fd6224ca32fe3a050a8e32284cb5a8a35fc762e11aa316a8b0bf4caa4255425a8b51434b44cfe284b5226a5a351627427532bf2d45f894a6e7fd2cb649a35469f9a89b27c8dadc53d3e4da8c1268d51851a363a26c7f0ee3291aa358bec1328b4750a65ad45b8935882dd0b1d8d849a34498ee9951afe1ac118233d522a436d743053e9fcb45c9530d152518c14ac74ea1f6a3284b914b94972c109550841d1713255722965f97335475831712312b4f5c8fb1372326a48c5769efb94a55132fd830d4688dbecab0f5ae8c18ec5c49a8e3696a0f660d1c935f91b4bc92cfdf610b571821dd0b3f0ef4b07992865235824524a235825b08d3b94b11b1b3ecaba79c6470d588852aeb909d46e32910fb5ca544d90a1b51e46c37a6c93236479ed22bf0fb2fc7ac8e360f6bf3ee1a4cc6d55ac57aaf)
(k 9 13 0x1274cd1b190b551892414fb348a38ca7451bfc1469d82844e3255cb5829f68b46ae43ecbf8884eafcfb528fb58aa4529623ee3a4e51a152a54e851bed73170a39197e7d8a322c26e66bf14696a66fb528bf1391e666fb58c3496899946a12d4fb2fe3a82846c8c88ad41dc57a6d2a15ea511b115194d58bec889524454657afc4c96288bd45a8a313295146a95f857c9d2f4ddf71d8b851a64a722c4d8a6539174d1331d4444c8215162153e9988ad49695e0f2af272b1a6828e5e770a597abe3a2943ba648d08d3ba545b457d3e72b11171388bec15f170fe3dbed4a234fb2d5391f6a95884f91a6914a4692a1cd3f391f6a9888691dc3bc7454c443ba22a34cafc2ba8b5c899a8822252a2cd252cee99968992dc691323f916a51460d34f3f8b52dcec678fb9f97e29c469327b2448ba7c4422e8e222692969eaf9cc161b1b))))))
(br 132
(br 99
(k 8 13 0xd32844d42fe6a6d389428d1462867a2b48d5fc441c4de4986d8889591124e7e6d508276731b49c939bc9324f110459066d5095a1a53b3560c1425b2f2fce28886d2b417f079aa345197f110da25a499b64f0550aac46449b4e628888f5f8418ad15a7969cbc9c95a8888327cad98c14419261118dce488a7cad3dafd2234c8ca0d3726ea09375065e79222419262226724e63051319bafd42bd15a8398221a7110d468915f956ad3068e0bf4794221b4146c55070f289304ba17aa11422266e4557e82924c1498ad24e266fb8aa34a9142468bf488fb44af622b1)
(k 9 18 0x132a1088c9c8541d32b50b54cb04469822154b2442dd239f92399865c1d23a5d0420cbf518fb2d516c14c89346c55a8c23cf22ad12305222451a3ecbf2ac55a350aaf58c34889278281b4e693c15421468d9cd270fe5190a4164e28d053996448e4f1719f4913328e830d4c8518ab93a374910b0d58846a8c5a8da2751b48c142ae9246cabae842becab2d61ab15793544488a8cbf0e24466b050851749bafe6aa107f28c61215121fca3262852466a9969882d7493cd42c49ec4493c166e1a620b3d93cde6a730bf0db3d88836cf60a2fcd302fd4244cf60a6d1a62157ead9ac6c236bf9a92746c20e4e2aa9bab6838dcd60a9d1232dd469a8fb2fc2d55e3ed474158c35829f0a15188da857e28cb534c368714fafc33d461b57ea1948b513e5089f33ca15aa8c4349d608912850d34e52bf4c891ad53113e28d2967848cb7969b56aa1036a350b5b8468d271246994f87b22c85a57292d59e9110b4f4519953e264b727e67a2c9392642d6e6d09aa0e4e91a7d3a08b85adc9a841adc284893693b359ea7e36c18290551482a471b4a45fc34c110a82942122bf6085bd250d5aa7d63030fb2acf248d53274ab46e0a11b3dd243da0c3d9565f5f88ba4e9311f23055a3c933c974236364795648c45621fc9f0da26e8f0beab3c9375fa84282af3ca0a2064fcdd112231b41c3984fccd1f235fa45a6bd14628ce25685aab4d315aa30d330d5abf8890d2748886997f29444e24bd97071f6698d3518d31fca35fb0532244286b27926e3f899419230a37d48915a88911962223c7f50afd7a1f64dd7ec124648d3227e832fd823acb4225074bd230a8ad4e329be8c1b2857c8ceb0d24688af562a9))
(br 96
(br 129
(k 9 15 0x4dcc752932791374ca8cb1047d4e79528914cb4c0c7499a4818e89320d4a20d6204fcb616831029b8a941a6e2e21a9ba6ca323a2a53a4de1a834cafc3c8ff4351231c36902795385f89f488bf51c35330516a1a663a94f22644cad54613eb523a5aa048e89ac351d99a948d90d9a8a3106b58ea657e32c27e9f3728e1026f31e9e18e31d274f4f8814359ea71022059e20c4de466927e814fad448e6e17c9f2fe362fca30be5f93eb54e85197c6f27cbf86a660b390a710d57a2c63a4d4a4753211b276b2a504fa0e6a13a838ea65461334f85aa7e3a81126266814d89326e6e1f51741a942444ea8e6a20e3a995f8a533c9f19ecb13ea7cdc5f96e275224dd469916e4f89f4085fce532b511619e8b5b84348da6f5d859b4c75281461a6d31d26122514f93242cb724c9f2443d93ec72d4418f29ca5642d224e56acf40a9e0a18ea725a998408fa9b9bafc4087b2053eb504b53f5d25aa98d84896b4d47502122a714648a64b586893127472fc9f63a0d6319)
(br 141
(k 9 14 0x4dd2f28d531d2dcac952a52c49914e21aa7528a94cb4c2c58e2955229441936b1041b1eba69106a98b851a7c8eaa451c3532bf1f65f9425a85fad50214b2fd6b0d17e815b82fd6a9ac353234c6997ec73ec97a3a3eca76988ebed7f0d5288b2de45a9cb716a17d461e4833f97e9914f418a34c85b94b0d7d841ab6815a9350fea52654e9f0a14d4d22fd02284fb07b3c9a6a752b1e0b391a65f85fc2d0d4c92f25ea32bcbf0d3539f69f26e53853d35f6c70afa581e48753b4c538af27d1683978fb0ee995fc354a264aea9d2b1020da566baa752b1c2ba1851663a9d4a14e7d96a5fa047d9453e4e5330d828a916a25e9b5f8b59b8b53ed4e2fc7d932770ca52a9aa914db594a9f41c347d94e51848c3506c758c645b8b54f84f98e54a8426e994598e272990a4cdcd24cd653eb514e264b529d3ed34390d0a97d9a6a521a54a64434a9152837d85bd1254bec996996a9f5188695222ac72330d2a506fb0aca2f492a30d4f82053e8363ad5624d427e72c7135546de1322d4a720d3f6f9cc360a29499136529322662e811f64c87b132835a89ca65463ecb539a7c21d4a4f842a7d06c70fa45c99bed3e5291d1067f0faa34caa57f11)
(k 8 11 0x7fa1a436726909d9cc1442d059a87fc650b266519337fc7552991194d53a7f85fa74ff54845ce4a94161a2a4538fa2167d8ece42fe167dc658ea525e51a0a2754a41c4c65f0b44411649a9e728cc158e099b1e22a316a4d53a1a4811031963c153f271f6445a6a28ff17e818b8ff4446997e34dfea50ff3eac5521f7392165f94622e5f19026663a0abc17506a38cac61a34cfb1a67d97e810a37d8a95fc444e4a37d8539172f28c46666876987dce51923a85d257ea509f4196a2a57e102a72fc4f94eb521a838cac58f15)))
(br 105
(k 8 12 0x31cbd40c9a8a56397a1865aafe07370a5638a581a9c21cbf4085398681196bd2666240e461469f14ec317e9792f2fd0665af62a2fc45a668f122a326411e6b9788f5f891518ec518a3458bf4366619d865752d4ccdc438995f94655c8accd022fd22830de18e6b97b2d4aa918e4c863a1a2fd7b394896a1465fb1cbd8a85296b0d0b58da668f3fc3ea1a8e90d61cfc0c39fd44da4ad3f8a87da7cea4c826519999f661c6d1552a8c7d97a474bd4c9865d54a0fb4f9873f8aafd5311)
(k 9 14 0x53aac41af4a50a52f4a353c54414fb214bf9c96a106fb28c38afe2b111154088317f155e8a34dccb52855c6c559f6a305ebee2abf88aa48c8894355d49c94a44859682468ea89ed292929f91293c456a3ed191f65ac447da9552524a92fc54ad432ca917a5a8af46d26660af46d24a795bec558a95f88d25a3eaa5f61f4579027fa34868fa46d84235034d4441f6814f91e535425d5aca47d93b7f8b515651becbe2d45190a2ebed062ac4f95efb15eb56584195a911028691e8515a5348f429a4a953c662ab120a45ca7968a7414bf4888b94f2d1175fa458e48c539864ccb552292868ff548579eccf0af418cf53c55034b4dc5854d8aad2245694f95323246435fe5250d5b98e224ff096939472354cb56a2fd0531c2fe3a82ad44156b370cf3698e5e8c713967ad60a31c4159e6d51a9c4e4ad5e932528a551883204c326422a8126506bd1224d9862449b102c39b8aba668124506a55faa4998918b9151338aa1453502914188145d960f315244852f54e10645ca73d85694e659e54b2d1062768353c558e052d462e53d3453a149913220e2a45cc352afd522dc5ba0ccb0afa38509e5027b106658f72321a96a5214f9da0ca732e9b150658f62eabd02cf5aac63303)))))))
(br 96
(br 122
(br 105
(br 128
(k 9 14 0x9d284b70bf8c831ed226f1baca54f29f0c7a58c390aa45393a242a911654a756e6913f3fc9f2fd5229c3cad4c363c4427495619270795a91f4fc65c9d3b214f853c6c1e54e5ac9c4ab0d8f0501767a9092aa79b820b2785a9d8e22ca74e8a72545ad0b9b9f48588aa4f4f2428ecfd169d5b84b53739a542694f27ed69d61be4369fa254e67f9273f53a0f296c74254da3fcfa4ecd55247cbf27c9f88b8f93e7312a4fe3b1b0fa112b58294b46cadcdd3f4ce3aff0c34163e32dfe1ec8ec6ccb4f8c34fd1d54a76423f49f2fc4387ea7e425fa74a7a7e27e87484464ee5aafd3b1d8192127cbf1459390b52c954165a4fe427316e5190642d4e1ad0b5fa75f2991321453a16e992a69fa6d6a1fe992d446e3e24c22c9744b0dfea109b2dea67c845bfd869d1f2848f94e9421fd324244e5fec344a7c1f532136b54486926444ad441b0d3a4f0ff46d3231c8dc7cff4fd5216e8923e9fa6c5ba656a6b9083f9947ca746393a1848db0c93a4709264ca9f186275f22367f2369f848399fd32a111f3fd861fc458ff9d9bd3642d1d5b84fe369091b48e7a7f4fad52a4fd1f31c6196a2bb3b4fd32ff13e27d3227d6a2d58f2727227d6a0ff3b2dc2dcfe2dc9f5ace49ca7f214cc6e0abd)
(br 133
(k 9 15 0x18e4ea9427a52c9df28689c9277ca958ea721a41493a558e9304eaa43e4a53f53a8b618a91394653a2629ca9637030794e51952c348ca2a93be54e29c8b3e4a90f92694a7ea556f4f0a72548292ab712a465169e91b82a961a08aa54c6c32dc8aa95f23f47915f8aa373d237055e8a712a82af43e65a8a9314b515afa958e7f11620453a6443672a58184b9e57a1fa99236a50bd3c90d52ce52a2f42b4830a524cdaa78cc0e0b1f096a644d53aa5548a70fd53a044563229c8b9ca961a02693e8a4ea9c454a78684589ea74ea95f214a4e97c2764e9314a4266a40912435264ccfd4ea5d7a0e635a9d050814b926bd093378a49f26b2728c8b9cf515465f26f53a958f2f14e4488108153ad463a948abe6b22733718e8921a8318ea74985ad649996a3e54ea50529951b14e44a04465353e50644a76b34f438568c67ecd4224833f66abd0a78da4e2749a92d63a1aa79c933184fb8ca9414a9d4194231c9d21a63a954ef9978891e418f593ca9449af496a64475325e90d20449b1d4b391354c8c71cd7b090c24bc4093b338a8732049d93be52a09d8ca56135a9c663f0325f0914e435069aa5e14ea896f4f9c94f84c6ca298e14e912d44a94ec79c89ec6c3ab1e121455392a9d31df32782a7c2050326ef94e95213796be48d8838f8939bc0d322744653a8a9394a9530d3e44666e1194ea1e9e4dd395ac0c12da4d1df61ac888e2b543926c7528ad06199a948131c8d9fa819f2639d45493220437a4c5aa0e721267116a838c93722b2f7ca753ebf)
(br 138
(k 9 14 0x3fc4e90353a041ff2134adc12153a04f234881ce53a0fbadc85fe9f099a7eff90aa49c8acab4a1348fb29d524e47f8a740aa586c716a569fe30d5215b210899fc6c266ad90bfd3e15a8929c29d6a484bf56a7d8f1113d4bd4e14f3d4a853adcfa14e2dcfe851464bd4e28c9f246b73fa561a2158e1f6a32fc3d8de7da547d92f53d16a70fe4ad33a7828656a39fb0ca7a5628e4e47495b0c8b9fadd3af92064bd1d27e42548a75249ca54a916a13f3d53c0e362667d83fced3388c85fe13e4bcfb52d173314eb507f9da5697c661a1423ece26594f210a334d2449aa428eb65f9963f91d4cd2653ce4a48a4cec5fd1d2facc658e12f8cc8441a8cbea5a27e3333146998a707f9fcce460764e8196c33d53cce5f0d06b28e6629e4e2667132c6591656cd6a797b1df2a515a31d425a89f1194f942c7449594e44350719106f94e88fa5e7fc6463be41ff195689b5a9fc5099641a7226ccb23e97a0e3227e837ca743ed3a5061a2b29f638c33edfe8915a27e4fdfe9b3e8710fb2d4e29b13b8fa5e7c8fb54a0d3a31c9d26c9f1fefb0ff4dad5124f908659528b1125494a970afa7e7f3fe929b15a549414be1a2251d4bdfe2958e931867da825a8892a5193e50622c9365a74d621a8d9fe46c813fcfe9707dccdfe3fcfe9f0e64f841a7e1a32dfe933c92121a63d0413eff3c83edfe7990d646193e31e825ad246193e3fc9d31d42a085b93f3d5ace44be1a639421fd6b0907f8694127f211fc3f8c33ed3f334ebe52abd)
(br 143
(k 9 14 0x2f488a0a4acac459332140c15b419083ec8622829fa81a0413e45c86222d290d0607371167e83aa649f2768b9083f5214aa645692a90d0606ff272546322f682308812f4a514b193e89545c34a092a28c56d062205756d060a2d45192b415b895050881519f4972a6431113e4aa42968b581c15863f49f40c829054fe5a7ea55324445ac352f10398a545151b2d64e504b581c14434ff4b9522230d13654bfd3e2dd375145bc36821bcff2dd6a2849f1364fc0c50a5c35aa58721242fd5ea2422d3e4e5216190d40e82485038c8a921a81ce481c663a2a47ec8446d7f034c85faa47f85aafe0686ce426c838690d5190d40d7f190be2329f30d0641c22ea703acc854a1197ecbc4fe729512e4f84da09392b2972a43fe335d20f41458834c8a53fc9f282b7207595a883d0c83a07590d6a961c857a1864cc0c49c8b2f4b72d4c34485767645a0d33212428189b27d6a6184d53f1b08baec8452c0d071982a742331b829fa2651923711132233452753e969198dc165613f1b0ad5493f111274f92f05908a53f48da733d2364e88b13252a6c619321ad4b1b9a899a0c844c93645889265194e81b66b198dc16061525567228e328123a4660a4848dc16229f23a28e222371982adc48479256724ac9f22d210da81a43058ca961aa7)
(k 9 14 0x46c264a918f397fc74296730d1124c8bd4342f6aaff08b7f82fbfc7aa59c84598f2f27e4e112bd18e4593e17ec727c8b16672a52652e294979bcbf27c5563b0d0c727c77ada6eff54c844c94a4bd7a25ebd13597a961a434bd2428697a977ec6409b25c9f32a964209f41a96322f4a5a5ea586be463a1a44519435f2484f931c63c450daf90914b52c3486be69e4248dc844ebe4c7135409190c2f952c365e49c3e61a950f9848f98c845996613ed1d29430be61b2f25e5488ea0456b1c9d93c853e1870d21b1b47430e12186812961a1278ea958f5f20a4341b5329cc0e3b4f2124150963884a049ca961b2f0c7938868b7cae13373f927a7852c9d0d4265ef926a47521819392961a49c25f1b9591b63a1b398285be36794e62224249d1b9aa642ec449384093428ab26d8dc16120952889d254a530c352110d95c244866f031368494531e0b277ca7e7aa7)))))
(br 141
(br 88
(br 140
(k 9 14 0xa7264a3a664cd4e26c3e95e4f8a54dd24998bd31e8ea73cbec29a5b9f5461f55e0fb0d5384b61a9b4f8af27c3ed12a7638a70fe57a6d7ab50a75e8a7598af5244cd8ead1329d1360ca7f25e6353af6b252481966638994ce423fcc7a4d665a1fe2053618d4ebd275524b49d12f3189926689aaaf6029707f868fb0e2b51f58e0faa90734bc4fcdc9b0d40d364249959afc3ec7d9664ed95059085d15996ad428e9a7d2ca51e0a9d638a72d44de9a7d14a9d28e16b478f8a716eb5a6cb606174aa937a8c14539f74d1518289f09f268b2bfa6ad49185fb593728f5582a742fcaf2ccc7a393b2ce4647d375ba224be9a7d12e8192f8a8c33b8a725ab54f8fb0fec354a961a25c4b98e4f0a7278a94bc7c4b888c7d4faa84cd3cc67f0a79884bd66661ec5656a6312e7597abc4dd2f4eeb24bc97c0453eb333919512675988a7d7a83)
(k 9 14 0x1324bc9bcfe13590bd84c0417a9917b0980c9c8693a24e9f26d7a2f53212f31af54e0fe9d0febd84aa457a3e12b99aa5fe1fe61b1d03808255869b0a77faa6432d12117b01449114058616f214c90b0514a97b3d84c1440897639593fd114f85652e9ec845e8bdacc248693e12f491594ba257b514d829cca5ad071717a63c264e25b4923a45d073109b578fe4bc4dbfc7fc447e194acc2511084a22833aded3f3305ea5e23472b226ca77f84fbfe425253f13f334de2351548af15f3148421484a424562e9525aa93f84850d42a2a7f4f9314f55e835bbec828a77fa064fcbd27c7f93f510634492a9740d3612a41a144f9cc57a3f035b87d1025ea2413efb4dd7a9b026a0c994f8992bd2ab742c8b9695257b27888a725caf15f270af41adc49cf216e8326d329f26e4b69212f4907fb4a928393b1ca49494f6465261627b6909f91d264ebd808af07b24673578febd2469f26f0b13726e97d269a28e952f4819ec9c28e924195e1fcaf4a81767a834fade12b508363917598b50908fe957d96b492641eca3a66732b23ed37a6a0b3f4ac242d6b20ff172d47da4d45362d65a54d5292d13679acc5c990a59ea3a31d6a254b34cc05110c79ba0b098589b1495a93784a0c0bb094a84ec25667f13616b094f9cd6e43485a4280a745292a5453a274c31713b091314852e0ea9d3fa6484955889f427612254fa4cacc8ea5a45cfb5283fc5d093ed3a5549b9553fc449d8ff436a3213ea6d52bf))
(br 128
(k 9 13 0x10e564ba4aa844a93a54afcb51521fea94dd425ab0c91a6e5f8a32fcd2b72468c9175f8fd4656a284b52fd6e61c441749d0f227506c75393f46463a4231d212e9e56a23b215b88c96e9d10b4653ac761c1415eb32a49f9197e8c81cca98bcdd197e84eaa4549ff2d12a26eb742eb2a116e3f8fd27e8b9fd2a3f4b72a53abf24649e969b9039689bd6457d25fa24673137acbf439ade42b58e84ec9cb710a4dc3fa76324fc9d5bc860a991365ba322fe2e5494d3f43f5169c84593efd4bc842d67a36937465faa6c0c4b94d5faa4ca0b51b6b30311d459864f8bf414d24cc842657ea94e854b0c54c7453a67191218c9213f986a1045a9cf256632b516a6188c94f9c9b52153c147ea163f90b3f62e51afd8ea510b2228ec9cfd4a93325f0949c10644db642a90735ba4e23a7f0ff274aa864620c84a66971334b9ac39916294369fa5d0fd2e9ccb9b1d07530e64dd2f41899cbc99a7c4bd1f2eb0d2e2648fa6e97a0c17612618654ca5ecb218c8fd09d1feb31926426cde2b2834f92e25c8322d4f2f27e8f8994f82de9e9f9fc489234ca7e7a07ed252e25d8e6f12791a7e5e6b2d69f8995264e1fc979bdfa42d273f66e13e27d2e5793d3fc9e46955a8a126c4fea230e42890b790a6497897a6ec390abb1913f4f56a2bc8b18e83a787f485862844198659142691164b95e20d1130cfe99aece60abd)
(br 83
(br 130
(k 8 13 0x4f8578fea7d657a8926415963d3cfe18ea52f491a7e4e27d4f5bce42f440a7e4e15e97af4c30ba18cde31c7f18d069f9a8a7a7d6f091122dd323c822c9b34a94c32652e21a5ea4e7916e93886de66a9905ed44b7b7a4e4ba262226e992dc5155d4c96e1ee068104752a2c4e9865bacc45890a1a799b84d9cc4c9fcde2752f21a7941a7c9b83c9127313e619fcde276794bd06132c34baf6331f1352c2aec365e2a25b9170d0db030f25ad669e17a4354a792043fa6454d7a4e52f868619a94414b1f9ad663212a4089f2bcdb3d4e461b1ca396ebd26e4b8ad142bd31cd6130b)
(k 9 15 0x63b0c4be3e4fa651112f86829e4f2be164fd660690a945790ba7a3e061d1d593cc7e4249e5ebd25e7f8ff8ea220f661a1719232b31193a9214eaa5324347fc0c9789b3f642565394a84f6732f63cb44bd1663c654a49ca93fc18e132f08fb0e4297c657a972429ba464a8979fea91ff214e49ccdd864847fa8d6e254c310b464ba4aa7e222421fe7a9f0de4b946b31fa9a8445fa7311f9a96ea39ba46954c89f2724b986952b23f64240e7221759485114e66e25f35486328b2b29093d9c83ca7e6e4bc9f8c87946586c752827d4b0b3f53948511116444fd39a544266a939094e4c785921445fa5d0e63fc8c9794b1ff21534a9a2b59444f3195ea8448cd21e6724847949c86c2c309215255939bf523466221ff3913e4592a20547115b9370f291cf440cfd8f88131e923cc8421b3d4853e2068592188cdc85d2d162172f12f859e58f3910231e5e8884f95f0308b1ae5ec7acc654a2067ed647916e7ea2444c447f96e9794f47d2f3592a52d272970b3cce45ba4625f23319fb090ff51c7d267599095949e5f195ead4a89fa18f2154a2a26d279e9394f5864e4ff5b8a3254ff03ca567a7fb0c90a7a9f8887ea549f23aa912a1fd3f3d4c8979ff21242fd4644592b1522e45e3a2558649c8b4f95e97cf54a24e39cf4999279eabc48666ff1597e86307e6b549492a4fd8482e857ac9ce3224f099ecbd7afb))
(br 133
(k 8 12 0x2dc9918ea512a97af53905d5ec242553f111374f93d23e1fe2f5913a61ce54a4c454966974ccb427cc79b9374c89d23b0d31d4a4bc53cfe57d2d7a0fe9baf6121130d31e22b514a2bd7a20d1113a9905aa7cc7aca950e0b33a93a9921a63a9441af65f192328ea2226c831667f5b88ca5e9bb1c9b90a578ff170fe9b1033e88cc0d6a2a49d1fe2e835284ba0c7b0b34ba7413e1a26c7b8b9fd32bf1474be7aad84fa2d03186c79b88b2dcbf40c2ccb73f95e1fd06bda78c312f5a9867106d14a9d8189d2961a47d4f4bd7a8304fc350314a61b1cc3378c820e7a9b8c69f26e27caf29ebf9ec0c4f5374fb1c4aa6e0ff3541af61305)
(k 9 16 0x1862dd6a8cc444849796a323f52d5aa6488854b0e4222cb7485115a85a9868310620d2f2f8caf45e825eb2bd5a9454b519485321064bcd49b2dc2f6a24d96f1117b1961c142a5f60a93fbed86284bf2d56e2d4c30fe5aade721522fcb545d6f230957e85acf4953f83f52a7f618408813e8eaa32fc95a556efb888bf054c5df75903cbecbfa48bf54c443ecbf5498e3ee1b392b3195285b927849fc4264f2309f20cf22d52afb0c33fa5f195ec5413e838c899a7d7e2dca34cc4191959a5c17d461532f27d06bf4c93911f41c6446666bf09f7e84fa06838c82071f7ec846391f81c656a31c41a7c8fc0d7f595285faa45a9f7392b24c9fa548995f8a51fa99091bfd2e7d8a52657ea990852bed379ccce3a2d4fb1f6284b59c84dc8c4dbed378489b4dc1f67e9bca5a988b86884d4eb29aa0e332f0fe5498e1fc379cca94d87d9378c8fb54a0d3e25e4653e831868e93f374b85a9661ed2e4f8fd61a0c4b942595595acde3f212b224e5bad6723ed231fb3384a557a16ec31352dd868916e990bd26a9f25e9ab0d0630c295468b14a9f9bc660a9d)))))
(br 99
(br 88
(k 9 14 0x4245f93321281d1d6a7dc841ed7e424615a84b9ec4fa0df715107113115a83e67b117d8bf4144fcb23c89744ad4889fefba8896afc1ee2e9591154692b512e2d5514485d1f43ed4692fb25a107337dbe62a256b528e2567cd1c818a8952b622fb849fc12cff61a124553345d095f85ec44ff12da3c2420ca23e47d1069d32959424388faf996c55f6a903dabd6a5f853be45793e27d2efb2d4549f2bf8a897a5c1ed5e25e5eb525e3d926bf84c2c0f70b7c849c2e1248485be451e5624e1641c260a29c8320240831af622890a529d9680853b2c8388d2451c4b93e57c2cf6102a765c256a0ca29e4f9952d41be43e62a8287f8b8af1fc99a7d4b21083a6a7a858329074128620cfb4d4083fa0e8f097dc9c938f98b841a9cc32d67614eb5958a714eb5659f61475ac9d2f1f31716acb808f94ed2b13a5ab2ca0ab252bee6620cb50cb41abc5a9494bbfc24e760fa9385afe0617e4ed1ca39f64bcbf85d9c42d022449d21695a5e8e5f8484e9274716a3ee8f2b276a0a9b27256659339d841ccdf32f276ff0a70fa832d4bf9d8970e23eafe1649c27d07337d98c1fe979ed4e4cd7e2569792f30a4e7b32d6a1c43ed24a710acb7da962b19)
(br 94
(k 9 15 0x22c42516a712a255170112a4f53e97c2c2046f24ea2449fe7ea1632c2a49765c050b296fd14e29d2e1124eaba2849d29df25d41c565e52d2b0fe97a5ca5a0c1ad2e27c65d55069d0fa449274ed2b53996508af02ea26827cc9c1bcc34e92653cbd071507d5391256457be5060ae8b29c935092f1274bd334fa0d970190c6484845906710cb4b9fe428c841c643592a8907d20ca109735a2493c66421fb4b4a9fe2a27caf23284cbe161ec8b13f0b2721fa6f44d2ca39fe4ceb297c66020f32122a8490997c2c90a56475219b88b1865efd1212431144844c46924067227b2b27b3784c9c51cff2669da575928f419083d8d665c9e5f1953ad427cff9082a5061fe972bc2e8d699a7d132124e15e5aa25fa958a824f094aa7e1610993cf44c549455fa49e12951528b9413e47b2828ea048ba964e7fc854efb049c264e1873546527808931264088b1fc9393c261705)
(k 9 14 0x1191165090b2a57e2b27fc85f628485afcac9fefb0ad4e92153ad4d229d0b2fc4ce4252539146892a62afb19685c65031d054bee423ec4ad6afd9e8fd8590b2d60220c950d2a72fc2b6421752a858690654aa25fa54bee2b11101419425f849e42fb5390b13f28df65fc555a4644fe4251bec359f685afd3af9095c264e808b50939c8a77cc9c13b352049393c26170510b22485aa4455015489f85a843fd527e8ff90bec1fe2a85844a7254c55f68ca063a4648089f85ad42b45a952953f89f85895c5454c844abf54efb8888594e4853a9713f4e94e21e16a122afb7c90113e84c2e0ac31968c9f60e3214656a5f91908b508cb5a9f6434f93ee332107f9090520a7dbe64e1f7117ecf54e29c82a4c9e8a12d66e8c84e927191f32782a7c3d926af2fc5394249df65f82a52afb2fe22fd858b52fc5fc5c5fc741ac57a4e965197f1917e828f63ea2e6196a17e45ccc5fc5c458fec323a14f173d986b5a5853c650514eb565c846188b5096a0f7175f83d87b8bcdd270a71ae972f8cbf60256453ce40ea9561aa493842e7aa797be424c85a1df2a107f29e921fc43549a5c2e72b510b96a725483da17177cafc53845c84fe0fe1fcd6519a69242e7212d3fa54bf28d521fc5264e6b28c85afdf2fb0935197e24ca79789329d334ac24d7f0b126659338094f2fac8a79f73b10e4b9f73349c99a026594f2f7cc662aa5)))
(br 129
(br 127
(k 8 14 0x8fa671d099c7552b126654c8c2763a6782a4ea4a9325ed663e2962aa119e2a29b132b78fc145491514b334999e2dca90a5256669b5882c5371f4cafc2d44dafe3a0bf50ce25bc759e09951a845bad44dafe3e284bf2d45096a26626d6b1d5fa945aaf62b390fd3591648d3628c5ea2d4226d6a25c16abd4dd542d53654a944c9422656a2657efd4e8a12fc5097ea50a14daf44cd045b83ca9c9d151268f2894dc163e4cd2324699a945aaf62a0734dafca495297152a50ee4b47da883eafd5279588a518c5392b5a916b713b5a97efd67c842d96a2d4a74b88b24c82a241865ac1512294a32fd054e962711054493a58cdc4ae425889b09b3699c8b8292e4dc9751a9e3e30c4ee42bd14e14f3b5aac62a30c8b0fa1ed6a6185ea8497459c45295a4ed7f492762046314267102979583c96b2b25d16a712353b2d9f19)
(br 134
(k 8 14 0x13a99294bd0a5a78a557d2c8f89d23e67af683212669ba8e0cb90d1d5e678b78fac43789d498fd2ea6a5288f95e52a6ca95884257a58a6c8e9214f92142562a9918a0c84af27c5e94acf1321334190c7c2955e67a3eb18ca5c8593a27a832559e19f195290b21667a3f198e8a72729516e84cf45063e26cb725c9f47d3a51d1f538b767c857a2dc5793e918a3a6d2b5356f09053cad9e27e76282831c47318d6f1958ad48ea164756e4753547c41c2d322168326d4a424276831d1364e51985a9485a6526132b742d9e29a9bc2484a66a91370fa5aa0e771905aa0e330b232a48a52128c9f4b59b8a9265094aa6d62bf29e588b767a1628f1f11f44ade4233c95c2e721264194e2be8e55c5fad66f0b045cac93a3b3c576829a8c32a30b9bc7e3305)
(br 78
(k 9 15 0x3f42629bd5c67ccd4a2044faa4bd7ed646793e05b4faf49a33cb299e4f8cfa0af5fa33c4dbe445a7d4b2108b2653e264813e59e27ccf52a8c28d3e28d9e1f54ab109ac652390826e67239f85ec65fa425190cb26e468cccc2a5322a57a2a48fa6d4b211418cbf66e970de465864e519678a31465b99f3f7c93747ccf3f45ba427ea46955ea84244a316f1d48e7a09a53d4a6f0de4dcb64894a9f85861a6c9ba24991361bca730d122dd33210552a271116b7ab9410df51488c31368351830ce2a590be422d0654d4e574aea966f198f836a9c2168332e126187b32d0b4654e55242574a58c9f210651d4e7214f41c9d3f849c4b767c14475322471dac8cf23e9b19e8fa6eb726efd09b2dc47d37acbf57a891666586793e832cdfa22d6e999090b2dc5b9414093eb109b2de82bd10b9686f33d3f9ec161220a9f091a5480c857a8ea0b270acc7d7a47d4a9b24e9bc2c4167e4851da991f42e6eb79c91f28c3f66e65a3a9916e6793e4cc1427ccfb29fa51c99d6541aa8cf137458f641d760abd2c4418f65896f8e95d8293351d3b2661466d22e5b530c33793e27cbf37aca9632b50cf4184659e835192622eb122ef91193e9394656b1d1f24e56e54858ccc41b3c0ae379c6de934de333b2d87c9620c22056b194f9c48493299aa42031d47d32fd3581193e4bab12642da049a7e82450236c64f922aa952a0c4f919b792e9385885c149ca3284a049fbe424d0655c6713cfa465022a4f9424b59fac48c902185528b9195aa9536bf)
(k 9 14 0x9f3ac2c2f55e4863ea709e28d3e48453e1665ccd5eb115e2dd324f921538871ad4a4a8915887d51b3c49c51a431f538b1116cf28e93a3e1b57aa74189b0914fc2ccf23e9392290a9cdf0523a82820d6327848a0a0acf23e67a249396eb1908579055394689276b18cad42670b2428ba669b5891923f0b67afc2fd050fa4ca8c2b4bda08bf415f261ad8bd41416b215e85bb0e0b5b4487cc647ecf45aa322045e9ce4222d050bd90a12b59ea7c5496e7e8fd3d8b5187054dc7d4e0caa552c294fd4f63e9703cbe4a5378a50a57ccf63e0a57ccf53ea12325e912b51395296e3e5094f8a58f953186322dc2963ea714a9f48844c656b0510249afe160f661a164fa84bf2d54d12e29cb712ac310b9ea424aa7d425fbe44b89f3f47ea55422173d0d644c856abd1425197e7e8a32fc9f23e8cb0cb77c890ad32d17e4fbf427d2e5a90b5f9ac85a3e20c90a2d3ea75289b29c4ed169f09f4b89f5a9ac5aa557a658088ba469b2dc26661a5cb54d848c1440a5cb585c7c5297a265098290b46499217094b8529032121640c6439add6a9f1262a4d61e45aa0493858425219ea5a95212908b739ad448e128ca427d4dafd6337))))
(br 126
(br 95
(k 6 9 0xcf19eff27426f1f3ee7e27e671122e405527f8a94e88ad248593aa929699c661aa515223e43666612a480d2d4657842d669d266ff13a85c352e99)
(br 125
(k 8 12 0x4251717a67c8409f67c852e54c444cd3e6789f0952b53ecf88890a2e9512a8bc2ccf4c9272165662a954bc4be162232167cdd7a7311909f99c46565051d44488cf6428b897c645ea3225e23216792f1094acad178584592e5792abd8aa044aa2e12e8124cb7909218e9092332f0de1cc974f893a7d3f8a89ba5d9f215ea745792e27666858af25d9e5289f92f4b04ed06672f0972a65e4e84bd05265062a4549d88997a5d9f215e83f95e1cd3f3342c06927d2f3390b3e230d)
(k 9 15 0x54ccca74244348fbfd52c324286b3c2753e691fe5061a242b309f47642a94ea642a5214e8a9267217fa1aa51fe242a5039a9c9ea3e80a8d32950539cc9790932446129f2428089f88aa44449912785a03094a8a71171f40642bd9ba8452e2e54a4229c45cbc99937a0c857a4449922a67a04908a38693328e3a9d0c329d0227d3a20451a762e86a940ae47ccf6193f3304eb3d15a0c9e4210286a4e8b2be5ebd4187f93b2b09d52c8447ccf2669d4c94b4bd4b0d1fe116ff6792b4cc99b0d3b13a8a8cb4dd9f413fe4226d2b4dc26e670d3fe5ebd4bc645b89d4f90d254c30973fd1686b3c4a8ca29dfe34a7e222022259f211218099e9f1115185255980c751139a5425c83908acc853e485669d23e67bfc20c956784ab3e230d4c89d14e678991a53a7fc8488c34485595266e3fd0d2b29d8ca7d4a33d155644ea2b1d05399f37a48b733c4b8cf51cdd131113a6790b44833e6e8988c244f91d4e9174454d5663e29699d650d6792b5662b1940893d248ea2b590425124ecac3993b179989d42e4e8ad0449e821373313b278ccbc49d3a12f334561a4ac0ba7f4e9021964dd64e64bccc16f414ec9e320a727e667323e67a032706927489998651ce0213234a0c951168967a5e6f2114e08159c9cfe49c7f4fc2758653cbc8abfc4be328e8ff90b3d1624e67c8485845c859f3721697c3422e42ff4bd2d7ab5)))
(br 132
(br 134
(k 8 13 0xfb12e5f81dc9f22d3b19054a752e5fcd532274fb7c84da745792e54bec48d2ab50c62ca44bec9d97c657b331f65f96e0b74abec4a96eb5107195ec544b97e09d2d6671927eb712e5fcd5324d52f3ecbf7c84b96a12f338ccbc4652f215eb3ca591551a664644d854c8d3e651523e89f1f4a932a8c978814ce461528148e7e464a948ccaaf7d857d1c40a9b191234ae2a48d2b57add6a10254899a46954dabd7e4ad334bc7d97d266f9968955fd1ca38af2fe66678af33cbfafc8c3ee8e534f991aa409b4ba38652743ed3e2df2b3ecc74199c652eb1)
(br 78
(k 9 14 0x4bccf1f27142c5f8bf40642a916641c9aa334757ccf959fc9590191a2a20267c648aade96a322e13e45c664228ca10a94c99e48d194fa5c4fafe6a22e812547d89f4ad2e5faa5622d41064d97c648ca42fb16a509fc8ca425bd3795a5d7a19e4f89f2c4fe51bec90a46977cccc45cb316a41a8c22cfe5b851997334f88b67c8448553354c813f651554fbee428313eb516a1234fd564297588919f65acbcb112a20cb525d636b0be4588b7d891c852e1363f96f4106f2de829bcf56a4d5e867cdc5b8a367a8429d7a25d6228c6f5b890947414f53efb7c81fc9babe9f9584d7ccf41fd662dc20e9e7f7c85f2567f5e86f2d4831f24d4fc2caa90b4accb20d3e1169ecdc9ba0df227a9b13645a9ccb2a64f86745a0d7acf82c9c10248d7b155a87c952b17d8b15f82dd7ab517afb4151633c40ac41f2cf5097f3522a508cf405155aadd4617a588b12f4ba40a6c80a8ea919e52e0f350b34d9523ed7a4cdf31528617a80d0ec22a5019bc8d2e2d5051065a92f471422f4b13f94604ad8682bd5ac542866b0126e3e44d66ebd418b565b3e4f3f)
(k 9 15 0x51c04a712a7c952c3022e6b279ea1628e029f105243114d53e49ca37cb3c4b83e5069728d3e49c4f8c69593d4ce7e974a8519f552b104f99f2745867c9c2c657334b848e669713701127458afac527143354bb3e7ebd1234ad17b58f9aa83e62b2b15233df34b518bf17ab11625e934918bd2c5235a9052c4954b97e631f3550a95897a3e6ab4b5791712e5aa6416b174a87d54ac412a9f33df6f92324bdf61234a962635aaf6662d424df65fbe45aaf50113e3edf248d7acf0ad415234b84b5234da544daf56a12a9b2a57eb19f84acf46d1465b9527d12e27c4f9170142d433521627d9f1124e27d9e85c1493a7a4cd2785882c9d9ef907f33d2e5f8832922de42b51333897ead4f93f0c644480c8e7e9709f4192e27d6b274a87d97e7d54ac413e3fa169509f4ad2eb19985356ab109f414b558c2d01089829425acf64e16b3324ecf05d5096b019faf66e7322a67a1625e8bcf48ba57155184da569eac495a46cf2463ecb5466571520b0b13d5899e8a917858f92c6ab4b579350975ec644bd7a7cbec8bafc9585e946b18bad66619497a2e91a66bf2d50525626cb791b3c9595b5f96a0faf92f5f7159f899ac449d3367a16266af58af4589276792785c1433d0b578a727ccf15ebd08357ac666fb0bd67882c9e1642e7a12f4cd2b39a96af28c292a6a9d7b2758ad6a649c2f490a7df65aa333301f56b279e89f93e5ea5c4fad4bf99ac44b9462f6da5b85ea5e6a4ce3228cb114d5acf64ecf11945e66414b593c2e6e81)))
(br 127
(k 8 11 0x26c2f536b50a529254ac536153214fbec1114dccd191865b99f4b5a89509f5489f2944faa667217da2c3ec45d2d7a296bd232b1868619dc8b0895e8ee295160774dc8c5893efb54cce421fc6194a3ed7a4047dd25629b0b1968bd2c5f6a99fa5c295365b8a529d522a4a52c65a4454252c91a96b714a58a6d6a14a9b2a57e2830d16ab18c89f2c45254a58a6c9192390a2eb70b186a471914a589338eaa5f6a3)
(br 134
(k 8 13 0x85d2d6a4cd7e30c22e670b7dce485a5e408815192b42c5388b5acbd5e99c65410b5266bf26657bed364ce16194b52bd6e2fc5794648e42fb5494d504bf4bc506468f88397a8c528fb4acfa4ac9f5aabc1f4813187d9c47d97c4ea0c57a5ecb3b81c4834bced3e12e5f9f64198c7d906659dc5a9f68fa7e83338cac43ca8226d0b2dc91d248596e42cb7a5ce56a524a91125b953217d8959fd2f2425069622ca72d65eaf141908970f3419784fa0c53a5d63338caf413f232956225f33458cf17a529e495266b15785892652cbd1751897a669b25ea90af9ea5f0b23e19e49d0424e8220ccbaacce5f190a913641997199993353c8d2e256153239fa5c2565627eb191abc42ca94a8a942d49246a3c6563330932dca53f854ac49314a919fe7ea37d88fa46859f44d9224a94a51c5c294498fe9591bed7ef9)
(k 9 14 0x1528cac45693f45d335f89fa2e9b2dd272a64622e95abd3312a1f4ad3f9533f7dc451d09b49d0b2a52e216af4cd2748c5b895a7f393fd2d6a2bd278c93f27e9712a1123cd051d90962af7daf4518a730d414b5194b9421f452d47175f83fa8c8babc106afa7ccc33d365484a94a5d1f4ad3fcfc908af13e5b9fd2a5889f51c9df6f917e4a96a17e9f13eb5254ba146c32dca93e83ed528ca7d5a09b54afc3ead495c65620a728df65f84fbed414a974116838c8a32bccf7d8b148d2f5f9f5f2152511e449d4ef91621277cac52141c6415321288838c8a726693a7c24cb6af3cbec44692247114490b9c9212c632b55e9cc8b854d56424e47daa67e484619175f9f6a904fbeeaa95c65620fb9c89f8cc844cc99a473f4852e1068c9fc8ec85f64cd7ea95289c95297095ccd3f9cad413e9fc8552fb13309f7d84da0c9e43195e8999fc52a669fa2c52a8c2de7e2dd46a10b630cfe90a8a47d2b99829458c7d373314aa791853c9c2964e8309b978d6439625956127d4b338ca5c47c52a971751afc25c2b8a52c5067f9f8a72dc4bac2a29229f14a4fcb7232a59092a20d627f938cf27ca713e6b19e1fd3e9507f4d93e4bac666106a508393a7cbf136284ff3f51bedf29d)))))))))
(br 126
(br 90
(br 128
(br 94
(k 8 12 0x35a444ad3c9b873979377ba6c49d6d12790a6f594184f98e832b28ea569e11b3d9161214fbec0cb594fcdce66b1ee7f4da64264ca8e94f0737da6e9ba489b25497965a39965a4349504ac9e6e9b12ea5937939966b090654c9ee04b9ad331b31c25c8b8d98ea5978718e93726ef78889113a9b1324e91b274979ad225906793a33e6e834c99427697c6d222669bc752f4e9c6b319109213472de4213a485138dade3a524a4c266a11da4c4ca4a3af7888b713549c967b23a97aa66f1165994e444b71ee819bd3618c6f4752f371333f8953dcae29caf3d837cde3a032a5cd67b9be5f1b24e22c889ed1d9b9279a8af1166f97b1eb289)
(k 9 14 0x951664a97263b0c5092a08cd7666574af291372b835cdce7494889113d35a55729f2065791b0fa44c459e23e81997296189d59881a5ca16388d8bf63a8426a5bcf54220c48afc9a1032beb22456f212133532ca42cd222454232c453e750b9818b95986f2e53e5b857a071b2e4b74a867c0d0d2cc4d8af40d9e950b68185b2bd0337a7c1f61a2fd3e40d2ab79490d2e4b31125ca542fc9b4891d4a8bf2673d5ca7e221ee679f457c2415d6e59a242bd9e296cf051176066b4fae66a8d0b74f8912e527172974586f5983dae4a396e9110622c833588b3784b1bcf7598188b254419365c8912e5162e52b03172b31365997e5cc343f8fb41895236bf3d916c78885cc849544424e4bca44f9ccc784973351662fd8e46c8b2ccc7aa92b1d5087b0e68192e25e1a2451d8d88b1ed8f2d243190b790a1a63bed5e9902652e32e97299093d4b4accdc5794b67ca60632c2cc0d3a2642970332ca61a32c1bd966b142a70328f34b81b3d721032ca7420737ac840e6e57c863249c9740c9392e24eac9e6068307941abe526507988829cf28326a1e6b21743f9e9ae0622c6150ae53e0fe9722253e06579eccb0af938a132d2e2e5198aa2d8ea5))
(br 140
(br 94
(k 8 12 0x4dca093f212372f0972b2a0974fe4f813753ac9cca9953aca5e5e9d112266ca274650ae3da26b214e46eb27313346eb297978812b29d2a626f032769bd4eb28982c7c81a36869fe52863c9d2f26646cc793a5e89acc5425e8b1372a72fa5879998486cb372764e2b32181a0cca564af14a296b29f11d45a9ce209bc9d1647606a7093c850545abc7d9594151610353658a3a22accdcd69744b3c958af13b5944449d374e8ff509fd661c4650fea14f9270f681159444f6895389b93b27089acc55361026509d3da844dcb6258d625e8e9bd362748165a252ef7)
(k 9 16 0x11d4cc0d0d1055b91a4354b151322069917265a96422961a9d0ff81921434869fecb1218da1aaf52a9c579965c9322e54a2644b95e65a961a132529943a94aa723a27475ac9c448a3a4ca243a94a4351a7d2b28893216d4ab981b3ca49724e822e0aa11431153850974a53fdee14252845ccd2788a9e2e2b29e8654f6225642ccf54a1660aa70b9ac845ae54a88b3e063dd152749b96e285fe751729902d942392bcca5c89b87b99e206394ea0cb65799481ae6b2a59087fae5410b994a6494a946789b4dd3346def1186a7c5c9424e8a4ca559206ff3a87bae481bfd1a2e493bde223fc949598fa743fd423fd962349749e22f7618419725653b1f2227f95ef74cacc3dc9d284509ef114f8f74685095ef74c8819969d15e65bdc4b89f32c8aabd16a752b1c12e8b869668b8b9958c327cb345eb246d0d45d2b948ad2cc9f4ae0a1ee519732b8e8a714eb722e9f1464fb3c27c977b91b13f336796e222dca0a6627d33388accce6e146a527d069d16e1728b1294f517174fa9c418912e47d458419f54627c9728c3d84ea8cfa831f91b1498da97291073b222948832e6b3332db3e062b2b31665196e890978d89f25e56f71163da9c4193349d1b2e5161471b1473b86890a2c9da7a7b81b3d5e27432a3aa715a12eb37bb0c4e94a3de1a12f27038b0eb33381b3d9681))
(br 134
(k 9 15 0x3fc2256e7f91444a2b7d5341729740d3a1645fae62aa50f24c87d8ce2de826924512bd0af19e7ba3682274cf19eaf19ecb9a88914d297354a92f4852e9d0ca44b3c90a5644814e4ba266b2ba5bdd7b09025c67a2cfa69a489bbdccf4c8469229713ea717e0694bcde7acf5c8bd17a146812f48b679cc5e834a16812f48b67a5c2bcbf8587d2fd2d67c0d13110a730c3e912cf458ad2e53e0d281a9c524b657a5484ab48195e29cd2712967d8f740d4eb919647c38c0c7da96cb4e85cb4d4b32deec310353851a9cfa4a8d340caf1f6a344adc7b90b578f725d96113674f47d818a31464ed2ef70f74bb2e6e22d3327e97abdf6cf40840d729d091a4909244e25cbdc4a87d903a5ae53a34c65d2deec30bf4a89544adc5792e818819787d1f6b94a8b73fd462bccb7b9035fb3d1a1a5032bc9521240d4b116c734a242fe3e4ecc722cd2819112bdf63fc4f9fe5fc0e96b94c86595ea727652d15a7a0c40cf728e6e32e9640cfb0d24b8a781cdc106a49a4fe1a54e65d2d1629caf639f4538873dd2e5195e14f25b3b4196ca5c0caf4f98e7108b9ba962073d29845a7481a9e5627c835fae54b29)
(br 92
(k 8 14 0x2be57050f7526571d14e67cd42fcad2753e47c3fe562b4bf8fa7c8fb3e0a0478aa7a4f606a730c9b88982b3d020733dd5e555058fa240f6971ccb324e8b8f8aac7e069d33d320bf8fa7c6393e2850325e7fcad1f4f516a704ed2e2da06834f916cf12e2569ea5cf64386521c81a0d3e40ccb11fb096d95a7a6945a754b2112a40d1627cb345c42d17039b84ed3f50eda56a2c19e53cf66a9f112b313222d5a5f86597c288d28b9ec0e0a1171d30c5190345a644591d63a06217034c90b285034fcdcae850a9c8909f9da87618e95e2746b225330513a53a0630d963dca7a4d2e561064592b40ac29f31c4fa8467b2caf0bf67d25f729093cdd3e23e5fcdcfb1039bcf44ba0755448c727a8b2561cd039b91b4cdf69f538af102971f69ea2c828458e7359b9f69f40d9f11)
(br 86
(k 8 13 0x810ff2a28aa063a7901f71540c4c9da0b1fac9a48e84de167ba2b1da48898739b98e40d24d3110d25644a9ff1d20657a044087bcac82c7ce24d4813de6e4853521c81539a6c211d468d26f44423a5b1a66e81a4ca49993d4454e23511204408eb4985893c45ef0910231c4ea04d21a62220431cd311a485258f0b3de121fc1bd4265a7437838a7c958289f11a40a55a71f13efb94b0c408692b284a04524af84cd53e13e40ca606cf)
(k 9 16 0x1d44d409f373ee532134adc4dd133495e1462264f0f56e9392e692be420b79b9a6069920657acc4865240caf9a9133de22c715e0fb519a503146af5b8fb4250367a040f74c96eaf32e1232d032bc40d6e5d13e6191233c8981996113053ed5e8119e44a068b8cf3ea128d112818893ed5e99948828912dccf9b9f7291ee53c2467a648487340d324251a8988844af45399e2f513110a5bdc9a90388cde7a4448f9ee47cf79bc740bf375e857c2d6f0944a0440932212894557a2646109933e6e7dcf47dc545e9028b8995fa26231b0612fc4ccf4578af5ea261611d44af62a2bc9f2fc5ecadeec70fb4f8679f51d4682bdee2dd4f2b23a89409031f6af4753329a4a540f734a257a4c84c9131f17af78884fbde1226a52a641eec74cc445b9354f895a369f0f74fa5e224d51b09749cfec73dd330902bccaa75289aa12995993720cf730c53a958e12140cea831064d66ef708722cae41a9d3e0829cd4e5b9747ba652b299e888a7c85a6488a268f85d44616bd13e5b9325290b14e2dd13213dd7a2425fa2a7f17a8911f5e84dcfb2ecf5134fa9c265665e93ef788c6c5288ea652a5993d2fc4a9fc0ba52cd27395a9c95bdd3f290a53f85fa1c34d4a49d6f9597e7f17e3797a898586944488af4226691e516a55391113f2b7bb1e92a1))))))
(br 130
(br 140
(k 9 14 0x14b05ba764f1f45440bdc0db4b2bb5749849b4d4e49cc35742764e445a6a78f95f2bc57a062a12640c249914249a9dee9f0cb7b8a7093539b42bd031512652932f79582e516930c332dee22d26284af116cb1163da4d4ea5aeb1c425ee3ee2a6187da36af32d9e186a119e48a127da4c1172767b2c24e4bacc9f61c7d3a22c1968b8a9ee7b22a2854e4edf69f1968fb0d4b2102b4a59b84f49bca6ba8d5ca2c9949832dfea7a2c448b5c7d065ca645653d8fb0d3a09d419962dc932529ea049d29ea55ca2c5cb0d9e34c6f0dec312e36b3c1212ed65069f2644489a33d2e27d0681102ad06d3fcaf65881a791f197298e9862851d23e948a19e9b45c93a834fa954f0319e14f5ca4c9b9962bd72cf458652e5321426531c26572931425c91f61bdc579964ed8e1c49e9857226f4f13d45a8494a6ecb32a9d4a26ecf1268b2066590332cde32d9e2bc8198e4bb2d4a1cc9749a9c528912e4c737b0d5a53c2e5160df4f4ca4c24f4f3dd86a10c37b93d20c5ca6409a8b5c906c31064b942a793c7c19f4f4589eae53247d864dcacad71f33c4ed2b379074f53c0d3af9206ae890937a9c9c3fe629bc0d124e841a744850341a6e894c825d97276184bc6c9b87346eca2372b4492b3e53b270ff9889d93a6f035392f25e29e6f4b0e64592e0ca44a2e6f1b137468539173746eca21227d17534490930c4192ea70e232a2d3b27236106a74e8ff0b5a2d069d98c0d9e29c3e68a8d9348914e9d14f2f1224c91212e6f658970dea0c9d4f2b1422745993e4ba26122cc938e69b4c9110e626c7b4ebe54f377b92740cc746c1ce4e8198e8da0ccb050d762631cff65a2c4891a50906c3256fb0f93f916295062b4f22422b64f4119f2f4092b49cfb4485550a9e2abd)
(br 92
(k 9 15 0x9f099598fb4d53e8922a8892b4d453e3a8fa7b5d949297d89a9294f6569f84a4c24d1630d3181b3c29f1527b1f1279ec252613e8b67be4235261032b1270b126f78494e29c94a42937d90314ef96788b24467a3586ad0c227af931c51bec7ca2a0d23ca7c7cd3e5227c4c91af99ea2d2612f031318187d996428b6789734ca7c0c95a069f0973d926c7121498a793e655089f10669d3cd28b53a947d857bed6e2bc4ad219386997f3181c7d32039ca6564ad0906b8fbe5119e86b98a649da8648437be63ec37b846c452922a8883fc6f8e95f2b948af7cd3c959034452127af98f85b5f281c7c6997e1847337cae520de8b1ce169924e22c611a6739581cc618ecadee22c611ce17091118aa5224f0b27f1590bed262bc49d964c606c31266595efb67a548191d266569e8a730c4589930d662b53d4fc7e6a256c33ed2a286c31268f90b47ebe28cf725e3a4c91f28c9723e1068b65c9e6a9f18625d1f4cacc8592e19c4f987598a942265263ed96c70838fa164f99e106a533c9f5390b16b45c7d3249d150cf9fc751f61c0e62255352dc4aa6a31caba7c9595a4c958c70834f99f279ab2e1240c295171f13e4cc2456a3e25c9da3e6f95b0c65867a2c4ba7d26fb908a7861903a7c56be3de3b2b0de41849d03459954e093a073532a2c32a5c8361c7c4ca124bd278988312e41a9c0df2725ed2990de22c7b4b906c38fcf5f29d)
(br 86
(k 9 14 0x4c53d13161bdc819313ee42cf0c33ee7e1ff1514e61c7cb319e25cd38aaf452d278588725e2ac798893a160f29f22e3ea724e7f8798fb0c8582f49f4bcdd9efb90d645e90367a562b269a041bcd38f93185af51640c69a7c889fe1ec81b2c959ccde2621a6f24ae82734baf54e15320662bd21625d9f217da24474af9584ad26ff26e4ad3565d3c85a6e65a951615e32d172b40c22d96c7040c7e06cf0a58192131c659272b40cde069b0cada69f5381a53f3506f93c849f86d9ec0c0d352d3ea5206398951b69e6f3fec32b0a732e6a4fd034a837c9d0336cc58627ea58a74dec29f0a732d3e9f84094a49a7e6f2118649d4f4dca74fb1df72909314b94c550b22a49c4c4a9971f4582964e81cdc7b92b25673939378198e6f196679275e8e64e98e975391347c49d3a22d031ccaca7a9d8f9bd86f90c746cde69832cde69a9ca59f652c1cda64b95f5795a4e520de409fe2ab1d4989757cadee2bccb0d25095e659bc8124257d57959f293858c73e46586932d4f290e625a73638509be4f0b24ef76186109339902893dd7a21665a273512d89890a4c44a5e6e1ccaf25e62bd3e59f09)
(br 80
(k 8 14 0x2f490a644851d7b98ef913f091ee818998d92b639352cc27e1649b1c4488b49c0c618da9d0a78189332c45a9d8ea50fb29c28b0c40c7353926992a8a727c3ab0d220494bcad0318649b1d4a9594893acc7b8f746c4453e49894a9d32734a81bd86954ecac3a93e42d324e8f746926c784853a4f0913e5b9267ba34a50af398952963f2914ac712784848c7d869d7ccf43fc4ec9c7fc0d7a1cd031359392781c2c59bdc22453d4606255eeff045a9496de5512fc9592b9797e9385b1d3231c2f6962f45ea764e58c969272763c2c93bde12196c32cc42cc35291ac71865393732d1a9f0c7398b3126c7938c3819b44ac5fb1eae31c1cd264fcae962649f31e4e3ec9d13261bdc7d932930c37b9269f9f89d16b58d32932aea781a565331)
(k 9 17 0x1094c42be12812624f61335085a66630309b9ff314c8f784acc29d9e5b92d14f1f32d3e4b45386f25d331f32d6616e8b16b8fa169913e20d9ea7818b71973525a2624ba663e65acc53899252a798c0e7a9d10b93854e172719f4b4ba061169b24e8192eb3083459374ba06a7067a1697a9abd0226c47d1542e8aaf1214ae4e4852ba591f81a9ce611a19e4fa2d0637c9cd326e4dd4f0321642e8233c45a572740d4e33df60b5cb64f0b84a5d3a14e9734c17d3225d4f037faf433ca78da3e959034484fd8f2b46cf723639c7d034c857a2c57a9c888d32fcaf40e169930c40d4a2164f8de27acc5f9a72b12644c0d321a64bcac55e164fc0d4e2cd2b16e52879266b30361c7c57857c2d8efb948b32362be4e12ea789b1c2dc9f4983792ea788996097aba4f0b57cae1212657c9d1524f09126579971313216b32e066f14a975388192ea5275871f7c88b3ecc329c7d94e810af27e167bb1c85a2a4853f40e6e2069fc55fe15e4fc2d8f5907fc545e95f279aa564551d2be0613a7fadc3993a57aaebd4592717a9734c7fc84399ff2b1ff035393715f537da246189fa2ca724e9fb0d662bc3dd4a7711653a4cbf6394b069d3e9629eaf1d2aeaf958af33c5b99e6f296aba9c47d3facb0e072918e24caf94911222c37b8cb0a9a0e4ebd15393abe17091ee1ee85a4c63af69647c95bdd0b2167bd4c85a3f370af24e16c70af5998f299391d252a70539276906bb5d66529b9577fc7c49e529b89f2fd8f0b81a666295)))))
(br 82
(br 140
(br 123
(k 7 11 0x2845098450a9c49996a918629c50b0d3f210af32d4e4f4cb6183b9334fa4caf266cb94865cf453a631b13f371964b9533388c341435d498a18d8a10fa539429395996c71014d9964c87b25697538a114e4dcbc26c3bb2d2f3361af41ecbd13e63a4e964bd3313a8329c4fcdd36172932bd3326e8983ba4d72991455452e285a6a79584b9d49312e6111f4bb0c4ba9d96f9)
(br 103
(k 7 12 0x833295b53061d4d2f1309b4ea372f17a0ca8b658a705cc052e20ecafb09bd94ca8b9788b1dc45b2cbd6184199499ae4a71721c4b94bb0c173015952e57bed3f210fb9792f25f2913f11998459493b97a57d35118dc34a589911a7d51827e9f3b418a30b69761894a028d29ca586b16c774bae494a1a4ea42834590d194909112367ab929c49d2ec31293c89743ccd9703)
(br 83
(k 8 13 0xcb274fa5e8b17a65b1c19516af12625e8b1171b5e8bd484f911b8ac355e3e47cc7caf242a586b26e7a45a7e06830f927cfe578ff2be0613e7ccdc8fa5e4fae4a5bfc90a5e174874853f1b4583c897d1cba8b63a8440cc31039ebe69e1361959650a1c8ac8446e0628456942328a141c0e6e09ead196652862f3d4f84a60632e1a9f4863e454b931c1071b4f9f263a865ed30a12be5e30d2f22e1a1031f3fe060a1a5a5665d7cff21a52eba50cbd8e44c8f98721236639014349d7dcbd7a1425e9975f102af11690c7c274b931cba86cbdf297)
(k 9 15 0x810caa94847faf47d889ab586c7041ced2ba6a530d14b2fe5227b1f8692763be43583fbee4230c549fe2e22e25e669f30c4d996619334f9ae0617e22cc34fc0d7230c8713e97a2c285167f63c042fe227c84fd2c41cbcbf9489f4a4f94be2a09f699f2610ada595281ca499a3e97c547623b0314b86865d2e2e15a3e96527e2f4b81ca432d1345c55fe4bcbf12e264819f2bf519dc51aa43086128cfa43486a2aff0c240d21434d71f3ca2c196959e493bed2e266610e2fb5184ad214353d359e5169f5c84aebb492567d1c41e46145a9e8ba7629e4fd2c8b96daecbcbf95ae41c62ecb07cd3cfb150a18bc058e931f23092e54a023e49f07ca0d3e9712f4d9065faa66613e27d872108361a530d08325e66f9153178f8a7a2e7f05fbed8e8ba1a53df34713622a835192e2a57f3309f28d065f8ac85d7cccd2f1f3b8a913f21153170fb8aa530d115699334b9175fbe52627ab91869711f3e972d308ba6ca38f8f928e9e2668b117174fa0c24c838f8f91f69e8b91d2b29b99afe061a64bcbc1178fa672f4d92f455332431f6183589e710d67d9653e835e84f60663a344f88b81a0c4589e3fd0e20d3ed308799890d64c38fa5d969d))))
(br 125
(k 9 15 0x1330bd9fa365361acf21a2b29f2bcbf51c6595eacc9d8f0b2b231e3b1521a4ea7a31ca921a4ea5c4c53d63973278585caa446d5a5361a5ca5d9e142c729b0d19649942b98ac843090d27c50b1c979e90d31c409522fca9639d434e1a4acbf639861613d4bcdc9fa4245c6cb90c30d6791712b4a95998a7b1b142c712b4852667ae62b110c719f1b14f1729632e4f0b08d8a89fc44af959112bccb63cc42d8a7578972bc679dccb4085fc2ca763d252a12a9b94e9f09bd853e33d9721126539962bc931166995ea79ec5c2bd153f89f32caf53b1d5a29c4bd4f210a7524f224ca79097e9f14e1fc95a2ea732a5422ad33f84fcf54ec7508cb13ea709fb2d2e48490b2d16cf152484a34f84fcac3cc5c3cc8516935c849cfc97ccc4e8cb539274b26613a52d269f33e6e27c9d0bfb6b3e7e274459a44cd9e770ad458ee9319e53abe5e9712b3ca5a1969d15ecf32aa451a422bd7e1493f9dccb06722d1a93a5c561b2927a3b97e4a6968a9292fd52434869374bc444de425ed6490a1a4c5595ea6427d2e9394b09527d5e65c9e2e13b19e8b9f89d9dc8ba5a5e1b2908335a26988cf136419ae424b444e7f318893f07f33c9f90cec5197f1113f4bb2c4a97eaf94aa4ca0cb27e4225e4f92f4fd169786ca41f63a196659497ea94e827ecf2fd52194bf4fa5c4fa2249a8c908cf27ccb328cfa7a2d7217e7b0af27d46538d6950f64f87b5fa5c4a893cb5867f0a13f90b4555e42c4a9fc93a9e6b378a14fa2d8f01)
(br 105
(k 9 13 0xf71ee7f5092652d213dd972922220665a547b9263f89f53a865219681285f33d12f07f21d429f53856c2c658659e55aa74088ba8450c549797f0b24297a9d8f49043be4c221c65a2d3a44443916a15388b0de95206859338ec845fc441f5421f46f2fd1af949ae45652e8a853a7c8b1971794850a651108bcdca73690b45d034a88b27d0350ca67a0953f89553a7c2fc45ab440e529549bfc5a5361fca714f375a55a81a484551717065a2d2e2ca8b8ac8429e7a116a790c0d731f05ea55373dcfe444cb1171f538f746c5089f908936397b0ba58bd186f718e931294a98ea72752e17e7b95b1114f1b142958955e95f4bcbf63c2cc247d292744769e5652913f378fa9e064a45e9e440ccb2f4f2ad0c329c53a7c8b0fec794a8424ccb4589332d8e2b34f81ae463850b1d735f8acc488911538611a44467a444c29309ec44f2a729a46c5692274a72fc8aa4d2108b4994f115c849a2c24eba8b8f72fe666109740cf2a710653a062e44a9067913e8b89545a352611746a4c3ca9d974b0cb29e934591f23e49985033689740d0769041a7c65a2c639c53a206950c28b84945ab5260da32cf44fa9f4b0d32f53cb652274f729c978a79592d99a5c52e66979359585fa9665ca53d8b81c6669d29c9ea5e5fc2e5a6108d49996afc55f30d)
(br 95
(k 8 12 0x25b0d0b95491d4558e4b449d2e1b2910d96a6ef92564acc2222614f8989721861a1960311549014ac4ea6c20c9394c2e0622b2b4843f846ca5270d09bca662252938685b1ae0303a586112e9f12930c3409326dff0d94c0c9884db3c9d8689d0c26580aa65b3312a1370d4055263885a569512ac7498f931d421f2931270b81863a8424e069504199552216a79960663c040d64ea0d5224c95a17334b835d4d0b81c365a4050d146c70c780a1a7719e42d07032848ea167ca0612b293e61a1318e89586ca50142d8e93a5a646391b31c8ac34fe4353a22a434b9a5a8caf05ca1b29a58b94362ac740d2646c4da370302353a8381903142c749d2e0317)
(k 9 13 0xc708b45d3e27d4f639fc22cca53d8e4dc0445a4e4b890a7e062569ea2c1e52e45a7d7245d132260c34b8bcac4be5627e7b0b14ba7c058e9317a7c98e12f293e4c73e89b4c8931f29b30bdc13ec78584fc6d0613f1b1294f97a7cbdc4ad2a1957a9713ea7c0cf640c972527c93ec76588ba569a9848891130d2488a42b922690be42e4cb0129e9584fc0d2722f4b32ca48084fc0e224bc81a7e5231df33d45a9c27a6531c4a4ca63b0c19440ccac3988c39eb3c95a066391b4a4c7a4890a067c994c79ea9d2a194c70cb22e4281834c85495e9377c9294f48b32d8ea756890a5e89b3c0fa56925260654192b21679214a4f94eccc4aa3e107293e53a20c7d06594a559ec32424f62240cc727a97a968b949334bdf2a786845c84a92f50343426c90d85524349f94ccc33d1b47e064f52144d1f4be1ac313e2f43bc353232c97a6c32936c354a743ba7a42d130ea45c9c4f4ea53cbd86c7808a726425d4ef92061334bc846194b53c0e032912e5794f2668ba7cfe0c3494a53d0973d90348529459954f1b2520fe4a5174b116972430353bfc21697618fe4ad314f52929f01498a5a4f314a4a7c0453c53949f33d53b1d432d)))))
(br 74
(br 125
(k 9 15 0xcf2166796e892164351b67aa509242869374867a43521678af85a648489d9099e0c744d25318584fb1cb94c62a2b29f24cb709339a6449829e5f1b57c5c4f8774cb1e031d1425799649849cae62284af808a71bc93a48cb1964b25ea79bd8614649afc8bd3c34ca348a7c93abd6e5244345bd24f22929f69a4c12eb94fb2c26c831ce164991527a90c9d6e27f0d67abd0240465a042bca185a026f07732cfec322a4ccaf86b3c456561ccb95762e2971586a4c5bd26578891029ea027f24e2e0938acccd32be1ab7468a9242b7152cf116518e61cda6930bf53c9fa594f93895a9c9339a848693f98865459260caac9152142ce631c85c5d2193abd332913e1ee7e1424756e619fcaf27a9998e9f538549fc8697e972bc4f986c78585491b4f9321734546c3427e7e30c53a7c4fcde3717216184971cd3e61b1e02114c3131117379f84b8e69f999372fc2ecf6370d09b5487b27d2e2aab99fc859e2668b88d285319fca49592b45d1ab911d30c9f9589f4ae2f1b05f155125c8549fd86c78ac4413f378489f2be3627c84cbc89869094e88948434c44a5cc74f94f49d5f3115e9589f2bd3627c4babd13498589f95f1348444856a5e6f11089a5eaf22333398894bc3444a1a9884588b4b8e689a4c6d9e444908c798d641cd0d46cf24450d46c22d5ec744d262a15939a6c8e9310e71daa88b46cc70ca73aca64564ca46d0d3b88b2dc8dd6537090932de3a11b498885395f1b31c4fcc727f1b54e6265aca2602bd)
(br 105
(k 9 15 0x4243b86f5fc041ccc237a121cc935389129e3e29d0980881c04a7a3f0b23a849229f5b8819433d0f34927a2b53d96c7c50a068f935a7c05872929214f498e8cb1bc9ea1a474a3a4c5c4d8794986f65a9e520c29332e12173493dc5252953c0caca4294c7d86252a4c548aa2e22a9f95a169323a94c7c8e8c329e53035ba048aa3a505125c8b9808932848ebdc9ac06121267fcc51d049d2501a2849d25018ec5c17e622aa3a6f12b49a5b090fe7b91f51972c306149a3e12b30d3d4217c6f30d3eb794a344e94e5c82a986a32068a87bc74c222b454267aa74f85393b1742c4e94f03016d3ea7a0693155b87b94f3b4b453a7c8aadc39a2a9386be4213413e67a2133d22e8ea4e527b839a86164749ea531b12917f3550c2e6209f2fd430b073909431b0ee4753550c5e0222f2926a908b9808a15a6535d095a9d42738f827e7aa70bf98c2c0ceb7126a147662126b72e49ea9e531f18e5c91f2fc98ab29f9489b2fe3b0181a648a90b4549d7c85689a98f494fbde1222cacc5cc32663e0b7859ee12b3796f458abe44d49f95c261a2064e9131f0933093a44c2c24cf244c56622b28916e45d1b4fc2439a3663a6602bd)
(k 9 15 0x4f4ea7cc2d0110146a22275f3330889f3371cc9d31e1680c24a7094aa51a435f20ca639feb3256a93a93526a75446022a4f94e8cb1ec9ea1a8fbe43e67a3e6564f4b7cac94c7d967553b0c619011872110398a0240e7b113a9010de7fd0486ca51a1459e9cc9d27b0d7cb3c8689991661b3cbca9c9d98846d9e859d692131a0a3a4763e4446385a9c888733fe9208b3793f1facccd1247c9d435f2525134c50d21a9d1120c29f3984f9d58e4ec2e12086aa6afa2e6b0980af44f65218f3d8591b20690bfd130752f4997fcac5e91b4c9f31f4a452c97948f94a4bb3d53861cc5094a447d86f92f53a0f7094442447b948bd638992f636771224d44fca612658092925f0b1665ebdc40d0b46d6e2e56d2dd1f2167b909445293e54e414ccf4308f9538949f2a728d6e4257a3dc0e651c2481cc4f6a74c9941753e5044fc453249df21fe4fc451d3e47ca76663e49ec448189ea7e4f3585884af4994d41fe75276131d09f24e7a90a6a27cb92763af97b85c984638e6a709381946b708b30a065245395d49db4e69994cae6ea107f8b8de3e8a9424c24cd9e25288d25010fe51adc504cf27e3646cc7858a7c2c8f90b4ae629f949842cd6e6791d094cc4e72b42d266f0a988a527d3a89342cf71ee6f22a8f91781adc42d1340e82cf7c828a989850939a4c518e71b1270b26c26cce222285671b3f87f2069b0ff1b51adc40cde1370d136f93eb3d1a47c7bcac63c2c3f91151c6c679ee8f8ee26d5e4451f1ef2b1ee63c2c598a11dd471b30d74518b328d422cd2b1fc95a8c94a0285b1d274b07d47d4642d061fd363dca33b880a6d5ea9236475364a4aad6496c749b8088726c2dcce838599e1298ecad0b49c0d32bf)))
(br 94
(br 140
(k 9 15 0x4dd5acf14e6789715e9bc0448891acc7c224654bb3e361953a25cd333dff211a60734f86b1952e57c04cf09722e8e1067322c97aca9e3628433e12654e8d37fcbc25d962cccb09795bfe120918da7c8d96665a5d8624c958ca8d93a4adfe9753bdc4bc4bd6415f475665f0113e4bb3c25d86f7116508a3c852f4191f33cac9032f4ba9e3624e54a068334cf72267ba853a25c4b9a72f33c95bddfe0de9d20435a64459014c84ce5e3da5c33d2f4ca0d3b5923e4cca3a675340d9f3132d54594ca448ea224ad12e7c9959e49e2626c4ad5a730ca3786561c9c4ad3ed314e424a756899a570929c4cd2b8494ead3a8c329cf90997ccdc4d997330de4c94f2b32a5def4506794f2739853cce1a0b327eb34913e832b2a78d9fe47c13e894b90650c9c283333ed230d2561f6a0a248193b1c9dbfe4231c45abc6188b7c8a713efb30e9a16e49a7c7dabccfa0c9cff89827542c329d2b7b93340463a36831125689d20886d0662434ff48a2c43506c30832858e8d88367a9e5f15)
(k 9 13 0x5794e7331cea89090a9c31d4e26a63c2e13133aab485a4242e26226cf2261ecf2a7569113e5452273119f09868694c44dd272b7139ac26026523e80901979554c47fa371f4064223663a03558993121297c0484c4cca2749aacb1f2cb011358dcbc9091faa9e48082648b93a371f4066b13242808378f953c76aa0d247512a7265099abde6ea1056d56424852f868436ab214e9211272be2697d1616089d54aad4d5273113a9a42652224fc9fabe26554758d8499121952f5590ab425ca3cbd2132c359e46c5086544c84548af15e5704f5395e7314e4f92ec744890a6490a273115398a424cd64cb558090d0c74342a68e31eb33f98c4c28512868aca8250a258f218abec3e61a4c5211354494226a9756cbe162245095a45d13218f825e3ca7e62890f2a10aca26421fe9f1fe486b2973cab62a274a12644556e1f6972124f4553e89809090c388c7c88a12ad11230d0956c344c89799c05eed3))
(br 70
(br 138
(k 8 13 0x4048bc444ae2ef92021265bd2431d26b94c42e5270d949f34b0b331d0315b4910341aa66240d130af24cb73ed261b4121a10263a8c50adc7b888ab4f24454144a7e9208b5089f56cc428c49ab69265c36521031ad169d094b1d3ac35c85bc35f2d30b35b8ff13e49d3ccf28e20e9ea319f2f45865a7c2e52657a9265c35039994f3fccf28d2f292f76185bc6c7bbfc4987da4b1ca492f49820d273b19e5bc6d5e65c3448a6653d0665c0e8210665972999bc2852224d728b0ad2e4de2bc4d9bc4d89b57946810ee933e851a445790d519f443ae516cf08b8f8a5906899728b93a562e666b77cc642fe5246e225c89f2925ca062e11349404cb2e44990188942a344cbf548226af40a229f63844ca3499525fcc42bc93518935fca61afb)
(br 154
(k 8 12 0x11f40427e3627e0663a1c5b9664f98f131268f8a919602a318e17c7f598568cb094fbdc9791f51a2625f1f21667c4d5a2254b4bd13868b310932a8c2a4ca86cbc196131380cb498a1a2629d5ca02225011174eae45696e6b9e8b9978639174495a2261b290894fc7c8f8894fc05464451f12f0d4043b98e187492569bc253ead7bb4c4ad1b7b8ad284b985a661272947c69c2e2e1360c2a195bdc5c95a50c2e120b3499f48490b7c90b54a8434d3e598a3549294c6068907349ae56e03ba069d32c344b98e2cc973b95e2168fcc6068906531e1631c650f74b7ba8440d3ab94c89f0f68d9dc5ca1a26663036789f0d24497254c5c42d3f0913a1561a25d035c8a9172b1a630332a6602bf)
(k 9 16 0x94d242be3280c5d121f7294457224cff223171267fa234956a7c98a02127011471f129a4bde32b305fae488ab6162fc5763695c65eec708c88344a4cafa08f71325cc0426f19519844ca3224d72449cc2e47dab47da253e9788c34678cf8c8cf26665a56f734c95afd72f9131216679ef0d086abdef19a08cb17e32e32b30a38c8cb2be031723228cbf80aa65222e54a1a8913e869193ec4fdf6a32167dafd530118e26e65c661af788832e167b99f0d2667b87732d9f197c85490d40d9e10d57997197bd044ca2e40d0d2327d8fb518fb5faa602424c37bc448fa3221a5cc7c197335cc659ef9aa9942ccc7146fb93884a4f3d555421ef0916663ca44461294ab45fcc4195465785bca5114f8518e7295f894afe0659c0465a3e7b8af0b7446029f8b8f75989ea6eaac04cf81c66ba28cad0a18ea82948ad498895b8890e6ad888ad47c56bddfe9f0b71fea38c94f4745195aff5f833e367fa8c404cf8d8cf7fafeab03132466222fd6e2fc3de322caaaa657f1114228d7eb78d91f2325f88dc652ef77facc16688926890fa50afc88ab61634c4cafdeec7a485f9f74923647ccf12b3ebddfe19ead19e7d9b91f3dd0665c6417e73268fa424cb012125f90b4a5117d9130cb85a5288cc45fd255a47ccf8c9171575f93494a227d226445461f7115f9960345089a32cf2128cbde8233c8cbdc498bf5bc063a0ca8991b3ed7f013de235554863bdc7b99e63ab424c49b3c57996f7a2c65f275)))
(br 86
(k 9 17 0x14e49913111418e893243117dc545088924d7e69cd44a68a0f31d8a8425ee51cd45266a283491e63b1569a047b8a113a49afe6a2fe2af91313e6164a51111721525353e4cb99843c2e1232c81996a91267fd24499ee4e90347cf77fc747bc4445be63224c889fe87088a6b3784bdd42111232858732326195ca5273323e858a5a56a349c5d7e2049311da4c4428479a49154d6c3291ef09065c5ca79491717ccb29e231f0f745e8a24caa1562213aa32fc1cd2624d02f78ec65a615224e429d42d1519632d0228cbf22b2149ca44851753a2b117d9d44e93542c3e5ef193a87514e3a9118aa05f626c9f25214e659a8484fe9b09abde929f2421e53ea72069d8aa041ee4663e81a053e21749459d5a6c3084a7c53a26659118caa4ea099d962a1cccb274eb197c83ac44456223a91540c850d7d854a06750a5a2a47e06933e93584be57ecf)
(k 9 14 0x5cb4cbf2842e5a650c5434cbf8095510e5f986a95082667bcad03286aa30cfaa98c84d65a2dc34cbf9aa7c7d97ea932c0430c5b986651f553190c76184650ec354a86527521a4a5a619644ca33dd3f1d1333deaa47c9340cfa75207158ca04809722aab91123bc05a60b34b9dc98a0303172935f8d32331f1a631d7e12eb38ca4ca09015fc0caa2529a97f010a940cfb193a840480b4cbf9a9a459a2e9095286854c64aac36821065cc66ca2fcd39a9dc4652e11f27e0298cd5a65545c86942e0246d1f42e63355fc0cca9923e49915206656993d1944d515166828f8959f46392e6596afc619414982ccd65ad38682274b34ce69392781cf469c5489a3ec35088325cbf106c30a34197ecf1945f8de0b66f618bf679f4a11065f94228cbf3ea4c67a6634c972fc99a7cb733cee18e3de4e54a0c9722e132f795afd274524e41a262e44fa0e9e0cf41c0ca1539030f7a7a3ea161851a0c25e0650a9cb999c5632f9))))))))
(br 134
(br 123
(k 9 14 0x22b0b0ca42ccc4c9874b10a8aa8a2671f4e9150ca3e8991f4a795d141947da2ccd7a9728a1972f47d2b8a94525e8f8af95c54fa4c81555b3517a65994419964da16668d13752d26519366585ca4c9b12630b2e6626f5152c27e6e95d1435a564d92b1dd97334b89ba5f0b0632bc9f859961f52e19553330fa4c9874b41a9427d722e4bd126955784a9fc418a2cad72295971923e579962e501258de8d16633895a544186331cdeb949c2c24d019c901126a5aea6d324dd294bc5e89a9c47f26d4b1f0b79266f15e97a2cad4e4dc37935216a594cec10a4ba96a31f61c1424d3a0b950656931554aac41732b499374d906a53e8af47c519358f91942d269d28a548859fca39c893a5a548889b8f92624e964749ccaca8c7e0a1273726e5ccae32a54c8548ad254af9acae12bf0b5882b0e6b3b172378fa934e85893f334ac5398629d3e8514ecb12b4ccfa53846cad2f848474c3332570929d3e934a87d2124cd2b4bcfa54a4c20b3f3f8de9b21261a6623b3330c426566f4aa7d7a26c97a564ae329309f8c84dcec36b2e5e10a6d95a9c9db0c13e9ccf44fa6e3a20e4da4ccb94853d3e5624cbd1bd2f27ccb8cccd4ad3)
(br 132
(k 8 12 0x52d4652d5e952669d0953f8959369557ac45b9361a4935198e15795936950ad4ad2a7f09b4a8e2b157c544bcca45458d1d2a13a518651c56207f58d1d2b2baf94b4be6a13a4aca44984aa6d7b151522bd36b191a5c2f53e5188aac4cf578a74bca31338aac4589269992324d5e954d8651628512389c5425caf588af49a55521294552aaf1460ee839fc40abd2b335bbec14695498c70773f8a3a6d5e955887f23413a7d5b8c758cb4af16e938a8ad15795a8d9ebf01fc732053f294989b30cb724c40b2d4e4ac4994b3fc5d2f22e5264697c541fe5a6592f48eaf2915f10a96926633f84bd544bcb53f335892f13e3fa541fe5627e66454954994512f4991ac57ad3)
(br 138
(k 9 16 0x13d4fc52edb2b0a551a7b1f14a4894663a8231d4e556672f1524d83faf4fa16c6b32c4e97a58a6e6618c7f2a499a6d4e0feaf31c578fe2974525ea5d5c7f28aabac424d62c7a79f40fe9512a38ac68a2bc4dd8d4628c418e257ac4cb63c5c499462bc53d2a56a4ca32d89f0fe8f93ea33589f658b128c2566a58abd373346c8c6392b3f99e1462947d58ccd5e24695ac4a5b1c4d8ad15e9ba497333216a583eac58e2944f94a7921c2bd4ab199a0e9e06b26ccb4f88d1225ca74a545ccc99ac44e88b4689dccd4aa38f94114f5288b1e4b129d22af0834594ea30fa458a55c9962f50653b1c639464593613e6b5c996172539ac9b17a52b2d2e2e4bd0fa538aeac29d45a95073397c648992b1622c49f35926678a52b489aa4ff3f4b82b4ff4b0fe9507948ac420c795296348895a2c5c44e4613693488ad2be953fcfc2c442d2695958b191d5d5e2575727c13e8d4e877588b1204a515a57d4a693f9273f0b74654aaf51858a34a54b4518af4fd632363852d7c294b1ac4fe67d1c4f94a1fd6e2b4a53c8cf07724d6e7f216af4a89b2329331c1649540abd634f99bec27451b3c42d2a52849c8d8f4f3e8858931fd0b52abc49a16c78b8b729409d3fa9546770abadd46930914989352abdf6bf06b24c7d9fe5624c9d1fca3161528fab12933d9982f4d64994f23095958274955b9f49ea9e467f31c20cb9528b8a929ca967a18e2053ea55886710261a7ca28b73e89ccf54a7f4acce9e48c2fe5a1365fa96927f137330a5a369220c9526d7a6589b32e462f4cb95d1417e9329d8e5244a94b2d2f4ff4f8b89d29c5389998e9332cfab129e26d3d5551999919538c72b6a7cce5a1368cccd96a509329506514a54a8933e89186f1854b334daf65ed3)
(k 8 14 0x10129cb10d682a022144f936650c7499f562bd05ba14b229f053886197a6f4d453c8cb7329350e305488a34bcbf14f0534821563654d4fa9d03fa7e168084cc8ab72f44e56e910455b9f53a29eb70e61fc734da7d4e13d538b761d14538b761a442fe462fc7f498279fcbf5b9f562951392a4974a832a0e95a5a0a0fa30ccc20e964d997171064a8fa27d534d89f1d8cafb978fb5f8711f4bf1f68ba0c20d0e184d628ca79ac4ba0e9656e5f334e8bf1fcc7256c313e27e5e13f3b3fbec3d90617f4f498ff171064a92f389861fe2f2912ea5a9e063309f4953f89b1f6834f863a1c9712e5f27e5f33588328b2af8654fa2ea7cf44d8858c84b8da9b19652164214b29b10a3ec6443906659ecbd4e4148389752d05af9fc25d2a20e9682a2e9f09e9bcc7499330c6fb4b9190b1419953e1951953cbc5265e9b95d8bafe16a5))))
(br 130
(br 92
(k 9 18 0xf71ef09061c2d1f81851a648fb0dee30e2a13257cacf72262bcb651a4e133d12667903103155b8f711549a8da71d08b4994e47ca7c2ca781869a4c49b1ca323ec318ea77b863a9c404a731ebe8b8a91511f4594635c9c0c68b28cc79387dc55a6931161169dc9d8e455a681a9c539865194532d4b8c92b69bde3aa518e5793e09f3592349df715808fb0a79bd1f14b2b889a3f5d2092b29f618ea7c4669e4aabd162fc9fa4e9f27e93922ababdf7150aeca4aecf4abc553f0317e25c8b23b034f85fc4c8aa532b05b55e573d57c252615efb0a5a4d3e47cfb4ac53e57452455e8b016e7b131165b45f49cad5f0905b4994f4aca7c64488b73d45c0d9e2bc9f12657c2435a65ee8d21649c57a9c57c2c24ccb4b893a4d5ecf8488f90b84a4ca712653986cf81846c2442b0dee22c459ee9f0f737b0c3788b4ba9c234e64895e3eca71966f4bb3c4b95e0b68d15f13848975389f25c4864e579bd164fd277da4e2aad10193a324661614e27df64fd1f61a5c67849a7ce227d1a04d4f4df1f5ba2c1f69f9389f8c91f5ba8c4f9f63ee0227ca5a5e918a59dd3e32c78a94319f2718f0b2dc85a4c4ad6e858a124e4f3d8493d40431cde529873b23285a021be7a931f68ca02264fb49c849dc55a647d2b13284a3412646cad1f35c9c4c98626657191269db4c4ad2649e7a24e330b7b9212528acfc42cb7236133d0b751a4228d2194a7b1f18e1ed3e1274deba914851630cbad04a5d76521175d52c66069d)
(br 128
(k 8 14 0x143270af47eba47ed6a58a19d99661bdc07f22ca329ed67dc9e3a9507d986919694a122459f72d46853986a50a3aea35ee2948d1864daf66e651457ba2a4567a3dc9ba432734e3a1f6a794ed39685bcb51515e65bdd1a27a8ca3b57245215e9cc7d83d9367f13e27c3492e41accfec312e1cd3e27cfefb9384f8b0c9e7efb5192f0913782ecf5613f93e5149114b13e83ab9fe9f2712a9f946b0c7d160a1c765b0714f2329e1f6bd2de7e24c9529d3f276989f0d6bf08d26acc20ca39d9a62f536a70378febd2864e4ec3292a4dcd63ec37ba7458986498651c49e92748e9ed39692742d42216932fcaf11545a8429deecb0a7328e23fa4e85cb54a48c286968aa431942c294ca1874b14e4ea2c53a8efb418fb26e9e8ba8b50c9c49d234fb4d7ac7)
(br 140
(k 9 14 0x4bc9f41ac4a717a2953a0a797c2d8f210af196731951a29d7a2ae93146a132c5288bb687350abc2b853a455ead94893bec285462864f130a294a852f445a864e69a9c7d8a3a5827d4e5293448a841de8a4891f529964e53d2f13e909472769a0d3a15ea717e57c4c3f94f53c8c6188344d160bd4fa74569fdf614257841916715ebec5697a194a134c5095f5924d4b3b53c9c41996196a5458ad2f449996459a6a553cbd8f1509d2f4aa1c53713a83488568a12b66e9333c244a59ba751624cb114a9d4c8b11292966e9d33d861b44a432ebb373699427e160db3765b1c9ea421c4cb42d8ebd0de1b6529b89163ab431d298e8419352220c4f89131e9e6552a754f030cb31ca15793a196a15e85e9cc24d96c705eacc5ea6e6e40c9d295062f44ba9596654c8a12f4cb1072713665c7c508a11bd7a5686331c51616a5a7d4b37618af40ccb474a114227a9b9b60626e6d6599440e6e65b1c508a548442d14ca4bd2363af45e8bd143aea8aa5268912061ed7aa5328bd50a744bd279e95fa1a4620665d466e26e296867f081529b49131cde4bab54ef7)
(br 86
(k 8 13 0xc30a793aaafb14e49d864fc5395f277dd8432d165398612ea730e262bd474fc518a357c9df72911642c9d33d8649caf53ccf538932749122c9386d858369bc974da9c9b8e61226f4eb0e3f0313a0da4f9266f25e520db292763e1b5219b83784d9be531f09f3792790cdd86f70de1472b6790b49d1327e24df689d853a1cc970e6a12865f93567a7f031266794eaf15e4bb2c4fe8685a4efb2ae27a4babca193c4e5242c49a069d01be4e9340cdb290f7ab88d81d544da6a8587f1bc8192650a8c4ac8b3f99e0fe46c4d3f5793cf66f090c324e49e17098992113e6192346c550b0af89a6e538b11fc57c4c214fe4f95ea79ec9df6c7)
(k 9 14 0x85a64a730c4a6164ebec96a6e1471d2453a264a717ac30a724cbd2be164ebee8b2723aa589929c5ae3ec3938a730e7212b5796651dac1be4e859a6bca9c8ea4ec3a2bdc94a468e8529228e8aa36ca49d051a76b2529232d8fc0c1bc9734d4e619f60fe69a9c5e92757bece630d3f07f0fe6f8e8b71bd618fdac1fc9761c4cfb4ec544fe4e8a857bdc69a9c34d26b142c53963373989340ccb2bd021a65ba16bcd5c8e89f2fcdb0332c55e16af9489f4a53f07f5e96e40e526f20649afd3a257150af85ca455c932f66e146932be53277d85fa4c2752e3984ec9cfebd32c42e5e9393549c19c93abc2ce649c85d5e52af89c2428c49d4e739e90b2422af0b9ec7e062f51f47426d7b2121232c9b8f9092344892324cfebd39cf5ee20649c27c9336c2c4c9267f2de133d2067ba941fcaf19ea3126738482fce69333e0613284cf5ee8d9488e9fc45a44539f622d86a314e47d86f716b4feb28e88b30c2456ea78fc0c9f8b79383f96f3f49c29e4e6d11a4d86f24cfe1fd6f1d958499fcb70fe67c9e27094e907046c566a1134993a53a2c4e94efb9391325f15018d4a9f618a745853a7d272785cf58ea1)))))
(br 138
(br 78
(k 9 15 0x11f2848fa26bf089b3d42fb22e518a1126bf17eb71ee8d9192128c37ccda627c50526bf89816d3316ea3b0c8e3e17e9313f909465fa842fd27617dae41fd2a6385ba545ba8cc7508539fc9b2345398e28c9b5ba86461731f213135f9331952d18699a848ba66b9699134b42c4fe5ba760fe5bd5d265057a4ce5a9519e518b734d7e1fcd32dd2a30d8ea17dcf44d96e6194611f4da7b334b8976393326ca12c29ea2e8d9197e24e99af427e4f3b18f0313fb097e31e9f2315b4f4bf1625fd3d8f2d698bf2f46516e4f962899465fa341fd2a5197ea127a5197e9993d2fd8f2d7dc04518aa1654a143274890334c61bdc9123e97a8d7213f2714f2f0932689dae4a752d3d8e5ac908d625d6216ea151c9c404a74da16f70f76197ac718e234d60a75ea6cc37b97e4d07bb0d2e1ac7f31ca37d8fb5fa944b87da8e762dd422857b13af851a8451becbf186f725ed317e97b1c2fcf74888b27e4208b469a727a2845a7c9327693b0d8e4d2769787d18efb3894e0934fb1c5fa5ea35cca424e97a857a31e77132b84fc4c24946a51ee938bd8992f2af3552d84919466991348dee14a588fe4fa147da4c89af64f4512f519a624c9128e4e285ee25c28616f728c51a2eae81ca430c9a244a11f4b925f3b94845a7e2653c91a7df6c74185e9ac4fac4979238f99e20cfb4fa8c29c8348a8a1bcbd2dc2a88d5ca8a9f359345c85d27e5e33c419729f5188358ca41bc971fd361167d945585594ba6e0208b2ea5cd353845cf446a7a9f12e69a1c69a8d721dd0329e5184d164ba8b09a4b51f40cca9f41a966719)
(k 9 15 0xf73fd0cd3aaa267da8501093d2c22d4f2f968698fe5195e631dc3f95e8b3e83b93f3309f3f95e51bec8b46c6423e9b539174697e6991d0fe8d13f4ce2257cf5f62348188322ca3579f6328105398699c652e5f8a712a932328b6989708b4192e2671f20d4719146fb1332673d95899cbe32d30a349afcfa3ec266518f656d322e24df6bf12e7d97e2432b2fda6a18e87da2c25c8b4fcccf726613f333de327d899cada61234768afb5fa4d1ab903fc4c538ff3d2fcb97d89ea9f2d1356591622c8796a8449e7a27b2796bec7dafe0214e49a843f9260fea125e971163fb4d4e4d0a71fd421fc3fa9cca29cfb38cb4285167da3424cde51d4f57cfe9797e24c8b3ed5e29f492bc9e1dd03284930fe5f887a7d24459f6afb69f632c711a13f49698af29c4695e53cf5f620ccb12ea71624cd2b57849abe2625d4e7d8c827d2f1fec242c7f9ec4c5393d96896c9ca97d88b2a5273dd422a49f1eea169c0420d2227c549628311341a9ce225e7b9bca71fd420fea108b3f926a52c45092e4847f4bd06a7089a4d1a29ca5a4d06af3ec658ebd0a10cb3f87b9bd3e3dd5e8d918af2cc399223fa4c84a8d7e29caf212bf898579f4a5049b3cfa528cf2955f570bf33e92186f72b8cf57a444598653a8c4394658a5f338c92127e939fc93a7e48a42af11993a7ea328e85a4eaa8a732e33337d8a709f2bd268d13e5791624ca711acf4bc6467846d55410fb1949afc578af5382566651a7c51abc9f94657afd262673f2bd9efb5c8849168d0fea12fc1f449d1352a2cc33f8c35883eaf465a954f191134f97e1c4cb27f130af4b4e245a94c33f844c8cabf3d529fcaf24e9f5389710a9f58bed8ead))
(k 9 15 0x17eb92267da3e4f54ea146432d425f83c943277dc0480826e66a7c051f31e461731f0d64da2f015f8a7405290a743946146935fae429d064b853a0eae23e97998835197e9d07b4985ccccd6538a765b1e3303081a9cc72767a17f0712740e7aa7508c712696a069d0e227ca193a072912f5398e25f2d25e7d4ecce324845fc0c81a669d07dc665ea75cb4c5f9a634c69cf5422fcc780846c8c54932bf17e8894f30e0ed35c8c757495d1426ccb9b851caccb5c8cb6392b1ed3a9927a9b97240d3a34e8a63a9c8fa4e32d4b9bb0c34cd695937275361c41bd2eb931d97338cbdc5894e0854f94aa70feb17d92d16267a34a119ebf27a1579bcf52909758cceaafb8489d23e9723f2312658a3e4aca34259ebf0bf296524e94e22ebf5899f198182766b1309d9ac244e972274c75091b2313584afc26ccb9994e31c4d8f69d61c65eead1137b9a67d844ca73ebde322c4cf40484a6648602d313646893a54a55089727d01699458cbde6e3ec5adf6d307f2dcd34aa84919f607f50a55a701162819457bc653a1ee8d3ec34deea1206998a132def191f6294f78c87d699430163897216d321633ca79ebec13e65ac4a732c645095a8085894e7d28448606ad3a89fcf442e7a80c0c45e7a8592180b4d2a49d3f0a79e897589010a125e7aa713eb1999194f4b10a752c06430304f8fea59e90945c4b90b4cd3f195887d80b4ccb3701fe12979f88bcfda60b79fa55421214188325e7169a963234c9512ea580a7485810349cf29f1fd4b0b9e8214a59ec2c4bac55a24c3fa94194a5908a2aaa6509781a967aa706552a741a6933e897a5c88a7ccab18c8919f42c5a64dd3f12e509f755909d47d92e0fab169a142167d216a13ee42a580b1e5abd))))))
(br 122
(br 105
(br 128
(br 95
(k 8 14 0x8f4cc4ec9427f0592c6e721f32590939505197e82347b27e47394656a0d72313f370b54de16c706ba6c6e12910fd488f9244fd3f84792e69242f94e83b8fe3d8d21fe67390974e98ef9308fd07347a75860f68c9fd6a25cc720640e36639fe12a106b47a6e7f9230f73f1ae3613f373fd1b0935093e6d90835c8c1fe47372471b8484bcdc4bc6dfa4847b11e8d881a3cd7230619086b81c1d6a14b35a168dce44bbf48d89fad4d7214ea648da2a27c9720c9b9084f9364bc858620c9726e6606f47c944192ec312141a653a1869d0da8d1f2991029b092d2e0e42440ad49936837d2c997ca3c1dc8d4ca5cd6a9)
(br 130
(k 7 11 0x2bc31cd630d12ab12e359131b12522d191162564af9488c318739448914c889266369d13f9c815e7b9ccfd3209926caf9fce51248c26cd73f4644793e1ae7e9911ea8a72237399fa264eb501fe9f348ab41df32548847d4c7fb0d1247d2754d1b3fc46d5e6d1274789720c91a0e93a3eba3fd869d09f9188f838731ad259fad53321)
(k 9 18 0x2121f315187394e9fa2bcb72a69f86f81a6c63916a9aad6a891fa48c2468f81c1c4451b9ccfd6a992849c93f27f2720e91c0d6a20e8c9079394d8da468f849fa912a4464692125ad9449632f9488ff27caf2324f9fc4c53f41cf9418654651e9d24623e0eb54c9522467c89393a0e1a4849327b30c15d1661be68e2a69b2aebe8f084cdd269f04dc1ea68dcfc30e6a9d9568d8992a6a71f1325489f9296a05f4591e9d61bfd422be46dfe26e9ca6b558fb0ca985496aff6184ba2a9d1fe4e98e614f89f30e6a7cccc1b53e41d47479fb094483e5164b9364789b22c4f996830a3c953334a3d3aa92323288326c9fa0e8f5a87b22c7715b4fcf94fa0c3e516658f61eec68f4ea64a992315230bfd354f9477c854d1c3f68eaf27e120c72ae8f6509926dfe1323d91e9b2acb7a3d4d6a892781b55630d3a2dc54cde9b2ad6a890d27c96a9127e0a29d1b4977f91f20e8f11e4756f3f5aa6444a66919652a634987358f86598dfe32cb896eb29f3252d67e3e51d1964496b530b593a8e9ba7f650ae348b58e8329bdf34b47aa4d72123e16d3331e4e8d823e172748d1f46d220f992944650ab7c932a10f9998de1a48927ef9459869d9084598646cff31cc28907f31e727c8349f28b30d3aa18a8579243fa64a12442dc48a7e6e1229f2be36630fe132459fd421ad228f84861a12a12640c3598fa36897e891923a0ab22487b27c4f8f67f50ce491923508d70909b1ec6b918154d68f3fe0e9908f8ff16f3f8dd9672596425255918e55d062a2b3392464fe36999ea256a95)))
(br 138
(k 9 14 0x89041c6e7e23eab15999a76ff909e424d3f3cafc2d4c34e89d978f224c999fc61a757e1274bd8e7fc847fa06794187fa744ecbc25d3a4bc4bbfd263f9e4498c753cfe24d3abf92c6424cf24a97e2fcfe0fe9513ea3c6e062fc9563c24286ca4f98685865a244f91e63a4e1288831c8f35c265e205111864197192a757e2b461c44888fb30dfe1dd2430c7fcce7288a0c5756a2ac55b1c526caff999f6710ff4f93397b2d250b2a3a30917330ff8ebece24cc8ebed9622c6193e8313e97a3e4a9d119286664bc9f929f611e22ce24bd97332223fe3afb08f4fc94f29390aa41e461578909b4795851e25e618689f2958e0713c92b2724238cbd5618e6113330cfbada4b21063d065e287414cd253ee425f9c53a12349c53d3f49ccec271444126a89e4e32f09d38afc4cd193ed0615663ccc9fbece24fd2f65837cbc58633470f29392c8552266908fb36a4c459fc4aaac1868f2de4a2428f1172f2e9214cc7f4a83f87f2b93f28e97a7f6f36c957e9d08b4944fa0e5e1f67113a3f8611b527255fb1d42f9)
(k 9 15 0x25ca548c3688332d2e2647152c7423a71528ad91c350306f1164d99657a98309f75911250997359787161a3b070fb97897bee42262fb5f92f1f67f9e47dafd43194450925e5f82464b454e60e86a2282a06848af2fd2f4250540c4e49924e819c512112919c4cb548952fd430744642f920e25ca540d0d21b074e841a6e5bce49bab49793e7116eb507938b0d121034487f9320be9d61a5ed2264c398c844eafc5f8a513220c9761a741c5868990aa63208da5cf3210c27eafc7e93d18642992a48288d9569f0f3412d44bb0c619fa4e56a9903595c9f998459ad86a990a26231f16a2d606978b512e9d5f84b913034bc4b89720d3abf54844ad4a93f44c96a548997eafe222227513e930fe4997ea117e22c8297eb74c8952fd422ac8297ead08f2fd6e990619b98ea125ea949cc42fd42548a9268811431b31cc20c750cf4939330509f9bafc39902558a163cbd2652c579433d08f488c7509032f3aa5c536328da4e09f9b98f2715e4fc6e7a156912631b4a91b49e0a46c4ca4c814aca68284db4d478617ecd65e898484dd263ac952f15e55d148c94528abf17e912864a9d24a9797ea907d5592f4158e11eab112af12a9fa292524b2f5489512a8b095388bafb264418d62648f25e713c92a50c947da4a4cc153b2709127ca12e847a256e2a45118455a444a88f31e5e5fa85260bf49a44638c73089bafcfe24c47d1ceaa19287926ebf88c25f30b)))
(br 99
(br 88
(br 132
(k 9 14 0x11909720cab258fb4669a18c7da325a92c8c9f6c32ae4a1fc8d26e1e6334d05a8c2bf46c94f6234a111efb0e6bf25c25cf2ab56d1c49c558f647c5682828469ec972b2fb2b3190f64bc164a42c7b32cbf2ac2ad124b91b49cf7372368a87b23e4efb196244971e4f615e7b2368332d1f19a688d0f28f2fcab56a0425e6e7d8cb2aca0933a6cdc2a84f91e55a688f1568efb938f90f25f9425ad3449e7a28f25a4857c9e9afb24e293274be2b4185849e8e8f2242173749d2fa6a5c93a669792b49c659072f47c56325d22a9397e25cf99ba0a8c92724f37464ba45d270e64b95293cdc3290b50c669a11a85afca112e11a3e93a8f8ac6493a5ea392f51e170592a4c4ac4ad1b4bcdea2256731f68da569723695899d7c99d0df7154682a8f2ab1565acdd05938890891951efb548bf127272de5fbec3d8732a51213e5fd252e7ccde1711)
(k 9 12 0x89274b51563ed2ea912e939530116a5495d49c9d24eb53d89d222a9222ac87b5f9fe2fe9ab54bc6422e92afd057c8973e412725545f223d869d0f938a4a126f925ea2a908f2be8e28e7fda52eb58cc0c2d4bf3d8569e52e2d5127c8bf20e88ad41e5563e57e7d88941d6a71a18b52229fa6216a7dcce0e791f64456a89093829567dbe64e15a929224e96b4709d6184e9c4ad99cc499897ccd2625c93244929869d18692cec48b2e8ef98c8b51f255a4ca5a7eff10712eb22ad261c4fb7f89720e4b863524af44bee23331562fdf22d52f4754c84a49127c9522b271224a90e22264e54c042ad5f115a90b11e40511aaaa442e4a0714952688a3430d562ef95f8891027faa446caf4695146caf2451211e8d54c4450e4a9d8a92367e4fe6613a8313f275074793be5f609338aa451cff38ad47d94e5512e0e2a9558f619c7f25ea9245071b1474692249abc20cb538a4a9d24e9792f27e3620c41c6d5e63041a9c20ce2fb495520e3470e2815a8833eca3ad55e153594bc5a98624449496a941d1e361a45d07ba39265a9c42d4e3254ea3e3315))
(br 128
(k 9 15 0x217093f46b22a42e1222c7b7ea541fca908945bf6968d99721212484e22129521245d2711593cbe82897e84ea1233c8552ab0fd22a7ea75122ad22549093f5155087e855bf53a8912e45556911153e556a93584f9869aa744ea84a9244488ab4ea9424b4b4ce5f1509311249aac97b2d524cd2f45c65d1d22f990c64548a0ce44bd963d857c9d5671055d6d3f408de1ed4afd4451210645a84ba4449384f51f2784d051913e2051e0a547a065ea908f409393f5273789ba3c8b52a2242e7a11e81152454e27e9bc24f4b47916a597a24d624e859fb3928309212a107b8593f388ab1edfa894aad412e9d9c919052c650b358971ecff394888c9f25aa8446493be64a5aa4643051193f51b2365a9fa84c2c3f53aab5083d85a9ee367f0af454f6455561ec529ae371922e1395a9ee362367b84c2d222d55519c2b8571a437be4d74b09f3692e52c6d0b07ca75062326b48aad52bf)
(k 9 14 0xbf14193bed052624bc6493a5e4a956255f68c897c657f1515623d6a2ac93bec973c8a0a22b50f247bed2a29a79504b526244a2a4bc665e8284ba2a444f27b09a9ba4a935fc2c5a889909fa3f4bf858952fe2a0973c97f51224187032fe629d25e5f9052fe070b0a09869d4187e91e9d928559069d46d4e08f929069d29e5e24a9d06d0a69d92a4d7f158c89b9f695414bf0979091997a0a23c5f2248d9f6979ea9c24c8329e324a97f1513e12e8aa3d2a24c9514d9b897456825d9789312f33927318282ba97a6f254ba2a935fc2e12a11314ea2284849c0d11426168a84492f0b45430c40927098588329ccb8ac665e12f3712f1918644bec20cab25c65a96322acc306b1a53ecb7da74274af30c49441a9cc34ecec4fbfc4ecbe3215f3311e41a7441a9c49d2b4eea29f93b4753a6b7dc564220e7dc850924284aac12f8cc953a275552d5094440e26f2053b1941c5441d3788c2d7ea920a5f8fb2fd058488297ea11fc559f72707dd74e228e9192c641c5258c97e295f6a990849df682c242acfb938fb1f69d8c9190de88bed53215389ec944e94a49c6448c142a64a2a5314962ebf24e13ea19b9277d89317417543379792f1434712624d43278287b26e4dd42935fc261610b49d22549ac156af0a19294e9d0a1106912ea2e4e08b658934194f512bc494d6116a1122832ea765f190a3a44a99983794a912864e15317054c953a538a752c9e42fb046c962e4665e127471272f8588c89d38a4d4213b2525e1c62e8354afe2af9)))
(br 126
(br 84
(k 8 14 0x25c8912f0b1124c53a8f846987473fe2b194450113712798bee162371f14f158c95346c8dcdc2374d52c66032f07d984754b86b4dd1923a4fbed121944f1127928498c648e84b93e6afb4e826cb744ad452912ab25e4f9869709d13a835291227cc3186832ca97986a74bc663e12e44d5425ca535994a127e2052e1568d89f4766e6b52ad411e55a376552c66021e44bcfc97956869fe8b0479164e95f6530e8e24b3b7f89d22caf97c6423c47c744ea7e4e4744e8798ed0d5e9fbee2b2122208bd2d0b47a1a466367f8a933454a111d99cc498c2441a7e0e2835286193e834b8c320c978f88f1867f1868b94b92a0e2b214e9032bc5ba231b2068b87f2be8e40caf4fe6a6d11b275062366b478b530ca5994fea52969b8aaa97354e85a986a50eb118da5e02bf)
(k 9 16 0x11522a454bb2f051e4e4bd963e282b2afa9d2acff8ac8446d0325d3abf23244893b3c47d0b45a36894c88a9e4891373ed9e9990825d333322b1b5fc44484bf4b9221e4952fd42538bf2cc4ea5c97a261642c52d2f2f25e2457e90ccc9791952d3790c9d9f0914b206a64653a55a6e8d89bce4a0c251908b40d4ba9a6e8da642968b40ea655a6e1574b207198da24d640c19f5393851d9f5381a3c54e069d24eab28e97a7f1b07f599265392e49d0325d614789fc5d2f4e84592f2f55884cbd3f8dd2c4c44d96f3f25c4b94b45b3d325087f25c9f99e8b12e30c6d030cf45881d6d1b4d9275593c5d44cde4211685a3c44a744b88993aad1b27e33d219393f4ba0625ca6a263737069424894ea6e225095584cc754d07f4cd66374b4a90346c4e95623d2e115a0a751981888c66369113a4b88f0fe85a76061fc88a8e978da657f0123222b2121667a2a957d97e17f0b02752f2f7db3c112ab24e2252efb2fe16464fb1337dc859e918484e899a25568dc644ea36225569513a2333355897c66364cafe02af))
(br 129
(br 90
(k 9 15 0xff48c890af10697a39fe26c8bc9e46991326193748cf6658af33ce215e894dd643c923538cb22e2a2249748d62a91122fc51cff45c862a47d0b33c7fa371519e8a9150f2cf908aea7292b3e0a454cf5fa754223caf08f2be8e7b23ea39473fed2970792751b4795e8fa67231364ed061c45d5399629c9f2bc61ad246a3c4f959579eca1bfe4b1513e53879276658e24564a8f4e8929ed5ecf58c64469365b90290890c8d0511a93a465bd05221fc9b2dd424853d0b79ea854e0469fc6b5fa7a91236a6919a0a862a51cb70ba5ba44a685d2de82a129ab88894568281858bf27a5fa044ad6e5853d93c848ca4695a4a9e94748cb7246a3a3e42246830834ec960a1ad0b5fa4422c7b42d1e1fcb74ea859e4ad274f541283232829e9425d0974193720e8e466b25054591a644664e28e2e8f6a19b94f46c24c34a3cdd1991d340f667c141ee6ea5d3502ac84dccccf91c9563091214595e4951948c91d06124851d2728aa13411534b10967a2b1948c9192384a3233c26e128c9ae822bd6245c52cfe49cd70728e26c38b2cfe27284c9d1935c8c9f92349e1246516cf4c88ec8c35afc91ac5536147848d364856f590bf8e8b790a649192754cbfa0ce44f45bc5527a094191c241fea6273535f91558c653a2329729446537234fc266424852342e72576329d15244a7e8b4266e265095645666f25212425333d0895b953210d648d2a48d7e17eb7acce49daca4eeb227cd64ed624ed375fc663701)
(br 84
(k 9 14 0x7ca032311225cf9a89313e53a8f89d224a525cf985a020af27d074f47c61bfc35045abe167c9864b2362b19091a7d3a8f923809258a89f1ccaf23c9d7c899c74f91969f30c53915659e4538cb4f899495f2619012751f3fc4ea3ef915a4ca7cd7194b861c7c8f27cff12e405f33713f2350c84a694e23e1226c25a3e4a4c82bc8aa3e8af94251a2bca709965a3c52d479089f2be8a14e84d35125449d1474795f457c871534409ff258aa0c23e9a102919fe8f9292114e41d1532978cac490a12495094d87f6189942430c84c30c261a128ca6e6607cc5ce22851992a6c8ca3a7c91a1bc8d1853a838a89293283a4721247093e47f81ae8b2542521918409ff258cc54c31f228af94264623e329b58852cdd2503f93b51528a545e2a830fe4bb0c4569e4d4979bc248ba3e92a6ef9858486760da8da59ad0b052ccccf5326a9caa2266aa247354ec9acfec214a7f1b6a69d22e426469aa969d917495394261737123232a5a7a7e2966e1fc52cdd3f8b89cc8d4d848974cc6c4bb0c409534dc979a847da4619189ba3261a2f1b2729d52a6e02bf)
(k 8 13 0x91109274914ac042448d1e51e11a859e53af909d7c84ca6e422d2a08ca9b8485453af90914d84ca4b453dc251ab1102389220e248a75f2808892648aa3e8099e911014c9229719e7c9e64246c51491486467b26c4d94e972668a8a7425251f292d2e8a46e421fd214e94d1032518c3e975228358c644952214f471323cc7e4210b48a3c92a3e28f2151656494a74d8a785a75f228a8da429924425ca9a8b314c9314087925c4ea0d230b1252164ea0d22cf1472553248e4ab184c142449980962212275f2830998089d47df220418e4a7cd3e129385823c49cfe1248c8f7ca444893f7c9174fe12b12024052227f0184a6536bf)))
(br 87
(br 88
(k 9 16 0x1528cd155323291c352b0928928117e8c97511a292752d19416a70b10b2a6a686bec8c9475b527266a3c6646464919f68caa52e5448d20b0b0ba4cc64a944c6c41656416162a5f62331711a829258ccac8ca0b0ba2846c8d1911a54bee1a930449e48fa5a4e5467e20cfba9a1a42c7dd45198d92b48d3f49c51d015a923828a3a0ca3a5e331b3190d1f68cc6ca0843553a5cbc8cc6d27a68b55155392a049fa1a931255369680a2a52c92c568a51e372324ea98a3c8e3711469ec466665a85ac95014787311791a333324648ce73f09a2672392a3e8a27e8293f54df691c953a25629a9399bec8a915ab8add36672326719868bf2222ea5c5f8a69752f1914d979339fbecad8a689fa4db5199989923c8c9ec234b5a4a3263a3c8e369b0be3294d495113389b2e91b49c4d91954ccc4886e5a892d1d338c976d6224f24848accc2e8ea3ea44b5125446662665f19d6a8d26c3c8ce4052532aa51eab)
(k 9 18 0x7d96a1f65aa9ccf908445f655a35191f697893a5a230b3c89d13afb2ad2a13acf42e0a15648e369580a243ec49cf63e5361f29b7dcf54e12e5ac848c9e59e52c2065e9714140a22b512a24d113cbec4493a8d8c240836c9e63050c24ea36bf8584aad48dafe029916a7da32908f22d4fb4a8558f68d2724ba6d7e82941234ab2d4fb4640fa8d4652628e8c87b91d2cfe791412d53652cfe504b52ad6e9513f49823cf74b2331b3fafe2a2ac93bec5588a97632204937dcbc5596a2d4ab4a87da364e9063d9565d22ea0a0459906933cd2c4968e97a664d44ec66360fe49a6b4b8bafc4c6962ac932764a22444be4a9cc64e2ce37058591b2ac5596a950f61ed1e45d561fe36bf809210fba9919419e42fa4a4190b4ad27a9c1448d664d8794147b2a69f975069d67a445591a1948d0ca7c91aa74550b7d8a7133018c88329d1542c097a5c2d0290c6449849cbd4e85becf226c55c2c8d95701106809019c88d2053f23e4a4ca757ea9))
(br 75
(k 8 15 0x4bd2311948c85c451e4f854a3d1611948e5e8f1633731ccc132489528f20255cbcd6102631428f4aa0a19e631569f58c9c42d2751d2f4792f59893889404206deb1a3a3c5386b809632f3193f1b11e3194e28e8f27c7dab64bc8cd1e36635892724f2f2cb2380832e671910665c9d9f2112312240cbe2a679330a6a3cbfa3a5e4fc6c18c9fa69332358c3488902828958a91211ea15382ea853a1020ba7f2351f4b0d682c9d9e27ccf2b22068e88881445479392f292a889b466b254d1e360893f9534748c3f9742fa06968f58cac2849956450c8c1cd225d237110f665a04fe204a14e94756493d041ec8165c8d3716591ab31b8088d19620ccbb09054f5019bc9d9e15273152812568d9fc52d1b3f86924a6554a0c4691b939ec99a8e51e4648e4a5144ce9b3724f1b2e85d0ba731951b88a6d633f)
(k 9 14 0x16e8cb3c92c050b2025893c13a912859e80ce42431748e0267a167312548e02a911195846d2d1997a47151114490b67889232cfb78cf48e7213258b3c67c2c8da5885888a253691284b18a888a2448d1ea72c552504619965fa0426d6242d7e22ebf30ccfa5d1c45e7e0bb178a99f59065a0cbf47858a168933e6f11152a599627cb14dc8cff330992a51e5593716e65a3c85a02ab4489b91ea122aa953835a8e99a16911365ba844f602994e96227ca714252d3258ac28f13250963372422860a58a759e33d234fc4a87b52d1548d4e255668113748d364050748ccf9088329b379e90b33e0a2467b246cb0d6b7a5a3ca09419e9252664226d6248c2864a65b3e0a9d3f8a7404539564fac45396e17cb755a242de033f0ab51d6226cab80c8c27d6212a9d29c6bb093d4bc4fac5571506b27e834c93e2c54e16e9d22252d6e9965b3ce7270a19c850a6d192dce69395224f3d112a9538509fc88acc47a261607f2fe96b32973f09997aca908bf4fe7292c8e0204ca6cfe49ca9186539cd1e890fe1fc538fe8f27e4e7b5889f23c14e8f1427fa59e491a161fca12256e9514e3788d47a3229d0191cbc9f8ce136a14e9172a33f3fafc2325d4f91127f2507dd1d2392a23494789b25e88925526462a6968f27ebf3385d44495a7f4b24b233fac62b1b)))))))
(br 105
(br 138
(br 92
(k 8 14 0x10a28450a0aa54586b24cb106b4acfb58a152e06b25a5c932dd3a10a45aac90a66971124853345adc9f3f09d24e95a5cd6485013f52a1ad2722cab7b8ab2a43d8f7389265ba769e6f13a50858a14a921a8cb1d260be931264492a6f55941142a0a67194ac958d64993a58c952f2f0f73691126701428928db215294246446525a08fb4ad2525f19909ac9084665e6b63bdd524ccfb267194947ba0a7124a116379c633210fb4aa842772120a44b1e4e4964625667014ea3c4653a28f1944842a4c7da760a4946106199c0430c852a0c242a54419233da74428f6970613d83e8c2c74286138a4d62af14252824a7130a4d5e2248d294932461865e7b4b8971091bcb67d8711f66d2228d35a3d5224c959bc85a56c3256fb1f649adc7d857a4c85a7683929c53abf)
(k 9 15 0x1f6af2a484986424c34a8c38c8232851e5264d9f49592ac45794aa2945485f613e52b2c5794a718c93349e0212f484bfa2945359c4514fb498cb44c65015486d1e43ed968903993d2a9e5f69311612b2b849fd428f2667d8a54485b8953eec31d509454ccfb22c52899a4f45294e250a0e32121529627111e0a76f4b9365ba864a11e4d9132747445912479b49fa2e7f12a58ccc8e9521a5136180a742c69225f096592113fa4aaab14a93d524f72123eac49522ea7a7aa4954c35084bd3fb0c8424cf21b5ee2568f359c44bd264bdee61a84515094a94227c0b230a6e2249abcfab19284fcac284b192c9c1b533388f7509634f0e2589421bd972f8c95f4fd4f0de619164964327093588d64fe431707d2a4d62b2894a91d152429f5633380aac294835f846afc46bdcfa13a3dc999ad26718c87d8089d09d80945929c44051948d3e1b485139a7c0499a9f19499f56227c9d294a3a5e93947998459c4cba798649c58d1df71924612f230fb5893b33ac93d1a42e90a7d93c051213a8f0fb9fa4e9f020c82932764b2f097c24459267d1163fa964af71194992e232933f8611553eb1016cfb259d89dc961623df6bf50b1c254855593a4cc35c8c3f6561ae47513092f3dc4cd563ed4a6b389338092f4cca898491a6614d2324741979ee71405521fc9712e9f07f9684b12e4e8967f95a5f590c24be1231c7f1e43f94f4658e853ea4c8484b93c9d1362fccc7f35c8d630d))
(br 123
(br 146
(k 9 16 0x615fcdc80a3c30a02c72222160230a7c3e92a4b98625475a2905478829f442c6482afd8e2fc9b868c706f35871464ea8f528951364f65e2547d1c69e6f0de4a9369f0959bcd68f55a440da1bcc28b9088f11f090c2fd214478fd37a4556b90c78390b0fe5fc448f28e6195cab0eaa3986c79689bd645ca5cc317263d1cae9e44466e558975c9b64231c31d3723cda3ca4c1266d9e893639343f92e478c325d223c9d44b93e5fa421e4ca5c9560939ba5f5d51d8e61848499342998614cc33992e75126a389f2e4ab0a54fd854f17224d8ebf85985faa1122908a3c84d65049113e5f93f5589fa5c6f2fd732113e1dd26c730850ccc8c90b46556869729113e4991ec71334ed8e9b88f2fd7321b284991f6917e4795686a72910ab53cde2ad3e147a79ad1f3309f4991ec728f2180aa44b82847d63a4c9b1365ca5e5e25cbe434c714765cfc4aa5c9f92284a8a86a6cfe25673145259373d994b918e9b93731cda3c87d48a4c48a42a292d5161a9b5f83e937590bf26e6e63d748490a2ad2e31e0b230911e4853e8849945fb1c96c34c2930fa42842aaeba1ecab4bc453eb10d248d2148858a6cb229447553012c4ca2a48b12652a643f91e37a6c4891e2a536498aed849da8f2152afce20bf1fe8ec3474914a88f08fac88f1fcbfa3a46690c70ee29afe8e61a44ae9271d508730de6b0995f8bf29495bf4de930a7bf4de8b0a09c437a468a585fa24c6f90a3d729d)
(k 9 14 0x42d0515709133264fd85a0a2c63a29291122ab09982956b184a54859fa8e891a3a11e5d9e9fa9584a849089721612243097e8913f44894958c2425e124cc860ab91965584789137aad2a2742a6aac7212558cb6393b1d508a290b0927e9ec843892227643055cc1c5894288aa24cd522c47113a549942c69a2a447a74e2889d4448c32a4e21f52209f559f56285061c44999b850a2c47a6596244852a49d38a965a09a389732b17238c9c22c8f5ca74a098632c5f94197ae533218282169e8b0e225c9a5ca6422452a8516295325ccbc196a5478974e92f558912744793a4bd568525e975cccdfb19155256425541be9e858c8c32162228499267552744fc47ced3708f9186f23c7149cceaaa90c70932acfab19686d093aaccc99a6ec754a163a4842ae432718f2382c0422cc3a2911088cdd870b96a3a162852a54f0b110a38aa526151549c54b1d0fd232912952e112a511eab26c449369f428a8a5aa554c4666244b14cd414265e2448b0e2489bc0914a9726fa7ccc1844fa4c6f4889d5c93354d045c952214c21d49508d9b9964a97285489391744b93e8558c26570d))
(br 128
(k 9 14 0x389310e2914489131d33050209223ea7caf0ca8cb1e4a4957ea90988fab11331fcbf5082858f3158a743e97ea908d58828a6d074a93731d7e919289d10ac713d11f4f85a460b3913a4c88527e47c952222450a7420e8f8581ae9f2386a452a2acc721a63abc3ecca31cfa9f09fa6c63a0c8695624d8e7d9292a910c74c90d13ec77d8654349193e4f526c713eab3ea1430d2a26d4f41d3f12a9192a75620c750932284d3251f63a86d92841c958ea921a4a94f4dc31e8e9ba3c31e0e86cfe4a915f858aad0d0499f562c71f66186523a91b1d3248d129d11e5f88f31e0e5ac2dd1f0b93892c342c4fa55b1e469182cb45493731d32091a3b1d373a883a3cab2752a284a914224d322672313f35a4d53550e2958e8a14b49b17263c1ca38755c94763a6ebf17e51c9a318751ad1f1922e27f4d4ed2611e9f9ad6e1bcaf122bf0d68fa3aa426ca13f93e1cc48932935f8a11bc54d1c9347845e7e93558af23c6f17e57d1d726d09317f47268a9c9c4996f3724f474792d24cb79fa764a2c4ab0af4fd7249d3f558ada4b474fd8e9112748caed1c9a41c50df60cb5d4c8912e64b27478fb9fa760b21)
(br 133
(br 126
(k 7 11 0x486aaa1242b912a5b94a41555a388988cc45fa5e14a6b2e49792a4e57e918bc34488a3a9625d7ea11725fa4eca26ea7a7c529427f21a12f4dd26a163972bf308bf14b9b88fa3a9e9788f14ac75fa84ea0e21dd2a9125e82a42b914747a9e25e5ea10e208da5a0d7224c9750afd3b25)
(br 150
(k 8 13 0xa52451e89089a28a915289286aa1c47d28413b1781952895295f45c5787547d1e4b210c7508712255e264a922431eaaa110d465526b498890e3510612764b212854b2f083c944e907869c424d8e55a1a7d48893cc448c35130509d26261485121fc47a7542434ab23c24f3db5a742e88f5b94a7f48a5421a4ecaebe8b92512b61a568e18e86d7e2241d194986398c3198e939790d1321325d24a9363956869f415685aaa244eaaa434c695578c7434254e641c5d3712f3191727b37aa9254dc4287f17b5a4c5ae6f114fac4548509b44f68e2966e1c4950a7253a912912a51e24d112dca524a41aa61a162509b488871498fb4954a911313884b9d64aa96388926212b174de1a8c848a543ba84a2a627192dac7d986132619c429a864a8f0834484cc652538a953abf)
(k 9 15 0x792e4954e67a3aa44a925e4bd724bd420e34516e914aa74978c72344a973690fa795783ea4d114fac417e912c4589225fa749e852cdd7ec79c81729348cf4750e24a8b91729111a715fa74579274fa22119a7abc9f2fd26b1a2c0c27a3a9e463afd222452a4f4611d57218e498aecdd473fcf49506d31d272f0da4dd8e31cfebf508af25c9b98e9f13e2fe6f110bf9b8ab2e4c797a4c4b8fe31ca5ae55e12236ae4284ba9cb1d7f4758c24244b92546388f5fa84a9a39475b82468e2458f5d52854a3c97aac2fce217e8ca44fa22e9f4bcbf50b1c30ae5262769795647d74978b99da4c2bc9f93c445785fb1d4231d525cd1cea4ec4fc9c93a2e5554b5165e9312e578bf0933eabd8e5cd1d622bcbf0bf2691e5ca4c3c8b3aa72751d1eb7097c64bf38972a54ec850d09da3848ae6569c8c79282e67a2ac95126b998a4a912624f449cc572244c792a764e225310af95a7a98ae451c93488c70bf63d1d6325848bf24c49a8e890fb97c644893b12347588950bf529c53b25012d3292d1d7e125a3abcbf04d4893b2f49ae64305)))
(br 88
(k 9 16 0x4dcab2e4c720e8c8b948e0a9124a8ca0a48e2e3ec4aa4b1749a7413e5fd1492b1c4995eb9488c345c9f8f228673254ec0c888938b85656b49c5c224ff119b911127175594516c6189f24cfa7f8684b93e6509f8b9f661a244f9f4a108bd45393ea4d8e0ea1071942a0a44482a4c49a23372ac9190549b1e4a7d09fc5cfb30d0a82a245ae2e868ab91a5522232652847d9861ac931fe2e954ecb48ba4a244a12e45c9432588888a77253eca184aabe9612a92d2e7f1749c841fed613f374bcc624aa13c8631e495a4e26c86a6e9f8bdacba1732b45c1fc9f92cde224745ccac2e55e4fc9c4957e24a7907d2548942dad3f3703f994950fa4497285b58f31720a4292b319053ccbd2709063c8e0e10b49055a6e8942cf442cc62e51432cc6220ca99153110ab3e8c6aaa16324c4215270910b190b942c463a0ae15e2fa4c2ea469797c1c24cfe4f92f27d5609327cc24ba858e25caf5cc244b89e31cfe232b95783ec9cc72622852f374fc464a52c4dcba970e29d0fa13c3ea7ccaa90d64b98630c95488634fe622ac9f24cfa8513e45c3ccbc97a2e85499251ac9715e4f92e2acd68591c261b33084a567a2228ba127f22ebf1094aabe622be322228b832a16327f07f8bafe6e07f2fcaf8ba541263da562f314653a0bf32cc4196a925e85aac658e13a6397249e3290a64fb18e242992157309828c7232af0bf489528887f2fe6e17e0969557dac83cfd3a0fb5fc5d114658f2d13617297978970e64e8739fa6cfe12225a74c712eb922e959cd7e12a9d0fac72e55f2125e958959fcbf9b8932858e0da4886d4bafc16ed6af5cc264b47)
(k 7 11 0x2423f52b314f52514224426e47314a9721c4912724a8baa109550cb4a9a8e1365d97c864b0728a9089924489284979c65a4852f7e87e9e52f24412e5d97a84a3826c9f529c425cbaa12e65f2192c647e8912e67a978910b596f4b48cb52b0d))))))
(br 99
(br 138
(br 140
(k 9 15 0x12d0fd44d0649a748b2462c65a20cc329d3a244a1459fc918216b2b1968a529ca1458c33ec929b47da2681a0c2e8d63ed63334ea3c4e8389069d9292d275f6bf12524a8b8988308b48963259d8bf85abc2fcd61f525418ac95e3ed3ab1998bf0833e94e38ac42fcb138abca59f624b4b498f62c5569d91d3c4b87141854a3df62b4715587f172388fa931f6b12a852cacbec42a0d1eb196891083488bb21147479414fc4d05458710851f671418f614e71225564f0a712652a7d4f38838a7d4f5c93d295126b09720d1220c931228b509747dac53a0b13da343d8b13e90553a0c2460a8b0834e885234712a54e58bec58aad5f271624994b5783dae4488e2a54e899a44578af99a2438942244b9a88b92249d9567157a4ca5841d2cd609e35ae4f61232544d569d37849906a108f41ac5010d62ad260ab38a4e9f510ab588ab1b49149abcfa2146d162508e24295252cb485abc55a754e414a70de6b0511c4d69d15617506890da4ea84828a120cba13a5295a6f35a45172f0bfa38a38712c4a124697258986594b45a8452c36b2e9e6f038a969eab9792524a7b28292aae46f7)
(k 9 15 0x1eccb4341c4ad2d997130afc950d2b496658a73d853e8725109a8c3526b105c912932d8b13d8485533f0a790d459615a911230d0cb54c044051256ac65a9713a93a1624d5242c9d5892f57ca927a23c8b56c2dee143589ee5b32e461c48b112cb1967baa42ec9e0216c9f95b4349ccb89a843895a12fa0c4d1212d80aa449cde88893c065a89358488e29294f80cbc54c8dee0e311435010a12251a24b451f4553888d56c8d62ab161979fa10b3d9389ecbc97bf49ec9d424bc2c67b275681245d21471a785d16222d72859ec9e03050a19fa932da162b556848a93f50b4b484ac2568fe54c8e1a0ab54c5e021627b1624e9acab036a4c9d388b12e47b9c4f613a7155d0c50bf40fa7f51e7611781d6c33d2cd6122711f556a916229522558911227113ab906d7ba124ea85270b92afc4fe26275622449d5f91124513414bf0afcce224fc53a8f5157e46b14689d2bc404d73f1234967f1311a38896c3512b10e2bf5488493a589052c65a9997f4785838ac40baa107d25ac64a2a4a115e47ac6027720211a7d588a7274b10c623c8b20caa5d50cf4899622c69214e634b42ea848d9e84925a851747180a245c94e22caf8982ba84b129e7a92ab64efb))
(br 123
(k 9 14 0x16288cb4fd1fa4889f2649d29cb142d144893a51ccb24d632523251e4a1625395b253dc8c8c84650b3c84994ecb54d5442c8b32e32a5968a547452c65fa2727e8fda5a4c08fa3abb4b2768488229cdd270b11a0c7371526f47919232549fb4b2167e8548f35d8ccdd26cb10742cfda587740485cf6721bd3a4250b3f4c28b92a84464fd928d628e35c967626f2d276576869b89d142388fb391424c9411fb4b389868f258584368a914241634b8ca64a51264686d1e43f4e2614c88d222839c43895a1854b0b48c94f6bf0a18ea264461a475132220fa858ec049793396c35524450d85937435fa4b497bf496a5e99aa545044ccd52a52464754511154d3c29a7c80abe660a7449bc58a4c1fb513892280a965e858c850c2496a13110734886b242b142c644895e5f95f4de2252c2c9fa6e97bf43b88d2fcca4dd233888d24542234faa992aac92a46406a2275fa2e44dd3b1724e4b9285234b4994b528a5a3c8b14b4795e9309ca126149afe8f258581c455a468a11ecb909fb3707315685908389434b7ecbe3305)
(br 126
(k 7 10 0x10d2e43aab489a2490a5e1163ad54a5898a5485134be4aa10a1224ad9792f5293788aac5689329c77126b92b64e2e44c64e97a86262e4308934ea8452ab64b05052e26939892d9b889a1a9397849905a3cc537848934362e09d3889d5c89d2644ea126150a4e4abf)
(br 132
(k 8 11 0x10d0a9175432527a1277d9433d3a87d95b211f649d3711afb50cf64a44c308fb50c9e0aa704b67a892e491c368a1fc7d9268d1232b43eaa5562a5f7330f62fdf7479292712307347c9df74782ac45167a15a6b097a3c84b12fe624f44793d4bd1c569432f25e0f24fa867b3727a9393d2c68efb0b114293a38589ec939bafe4a27a9b8b112eb906d2667aa4a865e9317217542568ad0b15697f253d8b911ea10a11864abf49d1e0b0b)
(k 9 15 0x24448953014b9432d035c6435c953a14b192332585810665c662250cb49d09293f2d5088894aa714acb143258cc2e7a79085516460a732cf3458c84e95323057ccd0ba2c664a2844b95a50cc50104f9e4419964e9528f328579e41f50665a3d0b1920e0f21ac7b47997598ca021f43ea149d2442b6be970fa4ea84488fa8d9e893284afa5e172596ac416c8ca4c6b9282a64a2a62e6b80880c5c284b90a6714e81c68a9ca741b54238cb62f2585afc93a3214f2324f252769193b32e8f19588932fc13261a766f1917e1425fa4e5a54e4f2585c148e9729e8832e4a58c852871488359c5731992856cb4fb1f63ed5b25155428fb52a4b190cb284fe49450a949d0af20a16333d538bf48cfb08b9f6652b6621f4a39944f5262aa9da0ccba3a16332d13749c93a6e9da2f19499071f7112967d99625927199984ea8454afc4b4af39aca9d99719a3c9448ca724f2524b3b32e33055881f69921646a9038a95222acfb1567dc650a16d474ca52b2cab3ed532d0fb2970714aa3afd5224ca551c528ab3ecb4a3abc3786b32e8e09b4b197474994a9128e528ce4595e8528619493296960e28322efb2ea76332517e8c84293b250e2ab27efb93c160217e80d1c80a62852628cd14888a12fd27550899e85fd1c5fa2662132a71562257e718c89eaaa795082652e5fd1e02a5152294f21274b0e6a99e4a9968934e81fe8e979e45ca745687797a0f2d4b8932955624e429524e95e2753ea57d91129452a4452aac388a53c865284b914a714ea4d7f2509d29e5e14b92c9c8ca0220f4b92cbd2614f1917f010a12d84d4b97f25a3c161721)))))
(br 123
(br 84
(br 85
(k 8 13 0x42d112264de231d25642e27150de1951661bf4223558e941121586831f4ae2ab926e99899c465a133aad041d6aa52a2c99b0dfa037ae69f2f11393a47418ac640712164755999214cca68e2889d4359163ea141844f1ae661c586a59694f30cbed062b0110a42526889194e52d528464de854541c65aa5489110ca1d495a5e99996aa8ad05fb0d06f4991a4051e0de4991e4065b4b07d4bcfef652d3f4b5410d64797230d420de6b30ce3694891d43450c250b0b13e8e242d4280cb4a7a5b1920e84a33232c2a69194b69f1199849a674d2233f17d378b91ad2688d0488cde424fc388979bd434b071284de49d05fb25)
(k 9 15 0x1110de1fa6f47b2c122b94348ba590d2e441244de27ccb33e6e930539947d2b64a49573230a71facb29453997158c92314a65cb5158087d13351d4b809631992890963250294ca9b92c053a223550fa5694b1927622c9b8ec0423c9d4d92b22c8f242cb1fa478fe9b32880ccc88a568cc84fa4851156c966e0412c51132c94449512c51132a9c88922cb404529331d5155399719869154943f54a2428b32c90a764a1123ec8435a446d8ac65729712313649cde3a1fa80cde5a266b948480a222b51190cdc6590b4466f2d23a4766e5c84dc74eafdaa9134648ca74584fd8cae62a09b91c540de974581747137a2d8628e51e32a09bc29a5d234da7449837a4c8f6586f4549d45a46b90e6678b92461661885d74fd2176514b8cc0423cde2e8a69d4581bc7539a5c3799eb2a2c5ca4c42eca8f6584859e7ea2c7e93fae9fc80aca51c973086f51dfa731fa42eca80a3c1bd163f91d479fa9d4dcde4aa10a0c7d3b4dcd64342e523258581949d92a6e5cc2d2e40419602588711f62b25115808529c437a3e4a9d2028e852c65fa0ff690651cc8fac94aa3a2321142fd92cdc7ea021013f9947d92c3536bf))
(br 78
(br 140
(k 8 16 0x11ab908b5cc5455d12fd10511361d14a54490b1263f4de8b5cc8414a47da449a29fa5155626ea2c957e514a53c822c935c92479173153f682057d6545959366f132618a3c2c4ccae4abf2ae42710a58a9322348291a8b5cc048ea8a24d7203fa16bf498f7454c85f9729710b1ed667f26d86b104d9562ac9b57c5413d1538bf6820e28d2ad161132e62b4d3f496a8a7161840cd6bf0d6a50710deb9a2c15320b29b126ac94a82839afe8e2d652cb4fd9b8a5a29c412138a4d7e3f51ab992a4429dfa08ba188b9bd75413f60a173613f62a51d5918617e73a3a443f86d5c8bf2cc9b22cc348c544984dd0eb242c89a2c1a49147a6e8f21024e3b61a588b2be6f24e820a69b30c8ba3bf64aa1)
(k 9 15 0x84986bf2c3051098284b97e7f8a8c2415222172d136ab2164dafe42891565f8c342c84a0a91a6c618c324e164dafc1ed36ab58858d1424227d854a5893748c1449a46828a66189b48aac4991d2b2a392691a17455894125ac310b96d1d051234a94b4520a85cdd22bf38c942fe8e22a45613410591c65a82ac4255255fa0a914d8972fc8928a559c438ac4929565fa461616461224a089b2828948aac9592b4953212b2d2574148afdfb0d058c951a48448cf445a4e7112590c2c37871499455892548a348ea420e36192bf60a3f50b25c1052dc94e22432b7e83b8e32548616935fae4968991726f1960a16c8b12327091828a596aacbf38845a241353244a5cbf3f9254b4b112350452cb5121bd22ab12d6191d12a38a464abf22a49e729096224e6f48c1536244499621c5232d1814c9229cc1412392da57217e6f48c551b0103fc250742d2a80824cfe958e921123476733d2720e24dd76430182913174236be2e8bf38c048585fc2c9b14e7f9ed862a7e824d7e5b22c2ccb645957270de05baeda53328e912fd268d095a9c8b3789bc2491499fc45861afe8e2fc5fa44b949c2c1bc91afc3f9ec53e124897e67977020e6bf0eecf1164b88d22ef61c522999bc425261c4de7fb589117f4717e9ba4c3fc8e7e1bc5fd1caca5c5f92f4141499c8cb4893a866f24c579090b9993315e073747a6c4590509b82d3c6197f4b227413794b414974984b86f25e6e9b12b42d260ed36bfa3bf64aa1))
(k 9 17 0xb138c94ad404264a75892319058c9501968b124632970fd47d074f52a568891c4908e258a9e3292a030506d1e4fd92a124251248932bf04b2947b28a93a587b26e461629316c2d9093d87140537234690114f191128b26d2e1227d11309105a394a992568c899426164adfa93232808b12464a9b5fa3c11261404b12cc922d9222c4914d86113253ac49185844a45fa244fd28a851231505f4cd22978c8b12a27142c3f8b111a379c68a852564e41c5268d202389be9e13685cb64a918288910b929e418657093f48582dcad0b4991347d2b14b46c94f624b3b47c2dcad36915fc340b7153f51a42c0fa37c55221bdfa930857e849a028515a918aa2c2a90b24c4cdfa24e428b42a5e32257091475051995a7685842a2cdf2106f0e25b42d2615a389bd169108b24c914b93b12149cacdefd8292b09995c648aa120db1592836c96430b06d84932fd5fae48091322a26a271913725137013e92a23d012544650a496464652d889f5624852d12b09093c4d0147c54243018ca14a0a1a8cbf47e9094a8914860305448751bc8cc84928c248c5509112fd11a1cd0520a9385848c5499a4b218c899c65fa855c8b11624352514592ac4f32d0b9a0a6692c844948b21a95a4a612d8b922c5c8b1a2c94db15232809194b61a21a8cd062a22b4592849d0430c960a9123e95a6621a8ca4d1692bf4e2ab)))
(br 87
(br 126
(k 8 12 0x1bd254ea5448c3447d1225486889add118590d8aa2682ab1564ccba9289d2ad4a434ab2e62a454225069d24a9993b41ae495a3e24c892e666ab9082253a5c9bca70e24784ba4d728b126ab33e27191564e9722e49d4c89d92886c5c48973254ae2a1274140d0908fc0d269985afc2752256892aac42e4a9d38885cc445893cc51385a3c8fa16264a78ca7485a3eab44885cc449a7e24c959bc9d92683216bfa3c8448525454892763e24e160de8b67a457305)
(k 9 14 0x952c42c5362c51b230f220d631915a8f8cf42c93a16a7988a78ca4b05092c55014da16bf10b9e8ad226424a9628087b11a9b9184494e970838588b29d4f8a9e44864a20e8a29c1f5074f8aac632245212628ca4ab10a78cc5424cf24884b90719a3883a7c2e0a22a93048c962a22b1780a6c498938bc2d7e8f1128092a4f426d632516301136959191513685cf48ba169509b8ac044a891a6d0b38c957e13685a9c53cf49524242ce325828912c4791364d0f2528a78a890a9e0a8905d41962494f21269924641a9d258288f9bc51526995f9c6329d0a28a29ed5142e2ab146899a464b91f4953341c542dc9392899a76855842ec9507218c833d0b8c845c662a912164ae8e257478f91949507218290b2324851f45e16935fae495a1616244c2d1e1373d494954e8489632b2a499a6e1a0954ea6c4aa4a5c89b136998baa16a28d86ac4929254793a0b146cac15a5b46c4d7214946ac43c9635186c564616e9511224c5496e93d062616e914ac550b09b42d2a4950d24a2349b98cce46b15584dd1cb901ce7ea3cb5369501ecb3a39274b92c2c2ad524950d4d8a5c94ad2970d3f8b92b50d21a445722e55b2ba8892d2e17155f9271274a9254451ab11524d90d2e5250795ba553a494a924a4aa6d633313a5c9132c61a1533f92b3c938126912c69aa5c9e4b0b2662475f10d58a6c48e1a4464aa99f85593a89254ad22658ae64f157d842d62ab21642d222564dd1c3994749c2d62952b442e92244b19e893cf5f648c4795727103a3a4f0b98855a4c49cf6459fc55d56b724e274ababc2e26891231232ba393145495a4a98d1c2d849a35233d93893a267da56cf5b818d628528aab9849394995a4a98a44959314968f2185ae60b09))
(k 9 15 0x14b42c9b1fc2e62a67a7e486668b04e9731542e4e0e2329fd2f0a54e9732199a0c93a1626f214be663a91f2970b05d93a3e30cb706f45976669d928b98aa841be4a859198a8c34963e2331522647a5f0b0555133790a271f45aac97a3e89886a2432ae4ad099d54ca2970b92a866e0cb0b0cb32a841d66ead14b2b6172523e97c365a485134bc296431f08932873266653ab3c17321285171522a8f921224b999899975429d8ca5c44d2b8aa3e13b254245cb0e16bf15a8097291925455425143991e1c5012853b2d0a14ea3e67bf453d1e2853a5cc56321fa9293a5cc7c9b901185274e9729f13a85a0245e2a8f33c196a723296c044954732e32cf4791949492c053a49465c7c195324649b92c066e1254f99e6b5ca5c47c757e880a3ccf2168fbf4ba42c5cc7ccf26f0111f33c4cd0b33d2e8f2ea764a2329d2e62aa190823ccf32d15151f52511f0108fa2a2a8088f25e4b2309f419254b91512e20d3e67d14e626d3a08332ca7474cb4525a4bc951547c6562112b919c24a80d6cd6959cc7f0894ea020cb0b9b8cf42c6b5ca5c8f24a5c84793b2523e1ad3b92ae62a2644ccb42e62f150b6484d725808a53f5151f519404b925a8488ba9e7f2c51e242a29c53a5cc96168309ba266214a9d8c825a7f389429d9288ca94848b1478834ec96164644793b258a81965b2524a8aa3c4b44b521a9c954a9d80a6d7f03))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1.H4 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 121 (by decide) [] [106, 102] (by decide) OMA.W315FirstRed.r_bits121 OMA.W315FirstRed.b_bits121
      OMA.W315FirstRed.closed121 r h108 hp hmid
      (fun q hq => by cases hq)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2) h3 h15
