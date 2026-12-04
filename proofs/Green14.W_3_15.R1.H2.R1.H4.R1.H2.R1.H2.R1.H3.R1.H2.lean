import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H2`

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

def rootR114 : Nat := 0xc0800000000000000000000000000
def rootB114 : Nat := 0x200000000000000000000000003f0a2000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val ∈ ([107, 115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val = 217 ∨ x.val ∈ ([103, 101, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 93
(br 96
(br 76
(br 128
(br 145
(k 7 12 0x444a79eb4d0d6bd2421bcafac842eb339a699420c969cc20cf52a234bd4493d53d193e9432dc549bd1f12a3eabccb29119aea7a9693d314a7c2e9ab908941d1a5b9298c8951f552f107985857cf457af6324bcaf23ea3469074653d3fb541ae661ae5a279661eb3929f211677acb6164e5210b37ccb60eff)
(br 127
(k 6 9 0x13715dac8d524a96be4a5d363e2f43eadcc53be422ba7d0c68396d44a352d88ccc5888b09558c96662f49d8ef99d36422674b29a9991283c865b0b)
(br 136
(k 5 8 0x14f1ea83ada25f1f53899a4f5d3bc46a5ab185897acc8fcfd2954dd673)
(br 133
(k 7 10 0x829272ed6417d06b70ba8285dac9055b8b596f4d2be2355f5925a93a3f05a29cc468fa414ca194ba498399f4398ef41916655bca49e92d94921242a14b69a16b969179e9760ab9099a86655795750e9e4f51949505b59054994ad5)
(k 7 11 0x5bcbc4ce0e1746d16ebd7dc849486acbe0e1672f41482c1dd61730514393ca413c3e90a6390cbdf621c2967a28c87accec5b87d21cdf2981c644be9a7c8a6ae52975c7c3bd463bc73538fe51490d4c4192731d0cde20ca3529263f437d7410645d65de2c4de6516b564ba14d4aa72b2949aa174a61df5939af6661be0717)))))
(br 140
(br 92
(k 7 10 0x1030b37ecbc839f61b5f22945293dfb211f21b60612f4a6366f1024993352c7dfa870819f6c2283070a5368cafd8fa8c15937995fb0507f8f90a2bd1f91885498fb0eb0b11b829f63be16631f67c9b4decd)
(br 62
(k 7 11 0x2cc839fa6ac843be8e3be3ea31ea42e5aa291ba09aacd25e6694624266abcbe2064718c81147115391177a241fb2f282cd5b9113ecfd40d4ec523683883a36d57e88ed14506431b216d57d857b548d9aa850abd066e8d9e24ccfd6a9be073d08715ecd28e0642d2f28df60deaf2dcb322240926870938fa8dfb29)
(br 98
(k 5 6 0xaca344de5e43c744bcd61950efd236282835b91b2167d9cd4ecd)
(br 68
(k 6 10 0x2f446b542526abf65e3567a4ac75cfd2746e0a5517af5037bf437c166e4dd027888313f82a9ca36ac74378fb06f9ba37053991d78837a9daacd)
(k 7 12 0x6d2f4f110a3a8bd8da9c7e97a2227566a0c2f4fd5b85f3bc9090e5665e20c5ad5e97cdcef829bc40e6e2bd2f92c8d6656440eb23e5059e9b43d90243bf482903ac9599e83f4e75994af54e652425851f51895a3ea7829052359a42c51bf475c142dc7e9d66f829966e10539b347519aac86f2960b3d0bdb0a3e3ecfd979df658d88ecf4a323a0c35188b35e2a1)))))
(br 122
(k 7 12 0x3e448df23f6830742c918669bcb199858c96162165b98acd8fc443346585866a8f2328a93c2c1747d3f4cea19473388cdc28e3a3be16474b716e9fb14ef037d662e8ebf6420c59f93977d643163a4cdfb210a18fb36231b23a2267227f2b2731b11262946588a107f50b159b338888f88999bf4ef1418fa66c590bfc4cc898e9414960e153332665bb3622f1)
(br 146
(br 131
(k 6 8 0x19a8ea8422295a8a343e8accce42b72667f97223656666ff2e642fd2421feb348e82266ff88c2c3f8931fc499cd42c5)
(br 149
(k 6 10 0x102f92524a636fd252a898a336660c62c4bbc84e7338dbfc2367fa54a1172b321e3b032061f5e22cd030672847d4698a1f4a15bccdff110a15ca9e25295334b1579de19cb706e338da7ec0dff0b)
(k 7 12 0x24249946fb090bbe36ff1fe2f47d1599697a6590c2c3ea7232c0c8b9fa06f318a62dc31b1623337f82c4c588ccc8e8cd88d46060e63ca547d0c639a84318e7430de77a0c3a8fa3c8c52e4a166962530ff90996174f1f22531b7e8fd3be1617c5b9faaf3bc3f4fa3f482329be073d)))
(br 98
(br 136
(k 6 11 0xff3f4ef0cd8185b9f41ce372f7e92f485de4b446c672dd2b332c72f2da8e8fb210735087353b35ff2b12b4cdff07)
(k 7 11 0x42c5cc1d0305bcae66ff2962972ba491742d1f9ebf40cd37a9d1f94853ca4b920614e1e52b2b99bfe3af91f61734f0b7968b9a6bbe1616f294dc1fc564ca959cd6f1b0ba508cab97e895bf477a3e95d347da3e0cd5b6827395c6c319234ce571d7f87f282458ff4989323a7350a543fae60f21))
(br 92
(br 126
(k 6 10 0x8ec1c4ae5b1f2564ae3f3d0951b465a88368bb2d1f68fd5505195124cc85d3d179ec843fd4f9681e9f4379b48f94724e565d4b48fc167b29)
(k 7 11 0xa1be495bfc9492195a3f0523a4f496a46a0d4643071f2476060de4855e3fcad1f82c9c8399a292ff9492b16d4f683071263f832db5023344f18d2efb9092123e2af433f8fba6890c7c278c64a9fe5a1fe7a5d20e95a3eb6b360b0b0a198c18e66ff1423292b50e5a2967b0b908a32521f6892872d908a39e9749ca521134390b360aef))
(br 80
(k 7 10 0x6d256561fb2f4163f112a241ca3a36fd3fd132111b2a244bfe3a0fd3fe3ea31fa4ac897fa0f2f0ff83b36221de225fb1b0fd474ea3f4a6bbd12ff90d248291741df23f436c166e4145b9fb218d88fc15e33d)
(k 7 11 0x46c81475f72103a9aa32cb652fd2368e91d94c1477bc48ea4244823b1144bf439912ff8f8445fa73354296fd9491f52e3a4ccfd888fd2367f126b790bfe562468ebfc7fc44506366a9ff218390314585a3e8ec142049329eb78fbf477a3a47e0a0ff234160ef123a2062e414fd8f91748c33646f183be48d9f2295fa1df43102ab96f0b16d295df1b7d8fb1fa5bc6cd583c867a95))))))))
(br 83
(br 82
(k 7 11 0x1deb9859053f636971192845b880d35de7945ccc5ca023f50105cc86030ba78a1404809fa85ae67a45c809fa8bccc99a5efb1055c9ab0b1059cc6e32124f17aa0c3f66280866a842ca56561f278b350556a7a4147ea1d721accd4143f557a7a1e3303)
(br 94
(br 68
(k 7 10 0x1351f63ae0a6f121b887ec5c81c66b2650cd4166a414fb378a1c043ee0b31206cd32ca4418fd998fb4a494ab31924877bec3fc148290efd39c6c1be324bd197e92f809475646f82b5414ed6203339783794c439cc7a921a49219898e36ff0879889ebee4221e321d690d4d0322e90d0c7ea869e86d8cc760a81)
(k 6 10 0x15f1911b3f4fb40e32812327a90e4065ea92163fe364bc97bfe662bcff81ab46a8ff5688287d90c6502971fa7da168289aa2e6e23245d94459cc81a0b398d8319e48da2dfea1))
(br 106
(k 7 10 0x1f63360b192a41217e93d82a052e0fa40bf5013fd0eb922214616444829fa859118f9ec7d946b79488898c7e9fe8754a547e8fd334a37f845e867f23298bf60a474fb464f1063196628cbf447e861b6328589bc65317ec15022330540419519b1888c7d662632d46666fd2668096695bfd0e89)
(k 6 11 0x1034cdfe85146474f27c84186d81a160aa10f519481174fe3bcf6129779ee062571110595a7aa7ca4818ff95be481820666ff2cb0394a0a40df36107f9032b88964c695))))
(br 125
(br 73
(br 127
(k 6 10 0x121045cce9b1511695c740ad99c55f22a491a8c7ca6254947338e98c8a92b8e85cc76422a44ce3ac57c9d428cb7998a38e8ad85ca44696f05)
(br 106
(k 5 7 0x9507d8aa8cb122a8c9d44a9194554658ca49796305)
(br 92
(k 7 10 0x7545c8c854cac5fc0cea28c40d46bf3191917e4ad433fa05318bc7441d193aa9a23abf174cd2b62ef917e4ad2a4bc95548bf5688cd0547292424864e4a5fa1d4ad15a818c89592b839fc29695a1abe1705)
(k 7 12 0x549174a8a39d48d50be42bd2a405430508bac6428c931254ad828548bf8cc74314958bbe456c168a81020686979c57e0ce814485f9134b4a82eb14955484492a3eafd4611a8917e45e5e5ba556228697afc8aa8c98ac44550598a542c4a39cc955b29))))
(br 81
(k 7 12 0x11d31a0a8bcc51928e15c808b6d69193117f0107d40899c551d46dff6131a343b8fe455192728cc6c8ac5ed61fc662a51991a941f294a355a4bc4c5214062e4c60a546527f0ca4f502ef3fd12b10ef0fea104f48e527d468ff52c7f9aa8296448d337fbe4a5ca52ab7)
(br 82
(k 6 9 0x56a028d299fc5c8ff2e64627a82bf606970ea5e8ef569422b51b356068b1ea4f6421fe722f5058c93d3d519249194088bc05196a87529e8cc057283)
(br 75
(k 5 8 0x81a47293fd5a8d0fd44889409423fd5abd1fe1aa4098c833f85e99a813fe42b1)
(k 7 13 0x3eadc97af49787f107015887fa53015fa344a45faa4af0f92a72957d2d1a2972923a7c9aa52e52a95b890d4d2929a8ba52101549f29497483a34e65b45ba473108359236f5319fc3e50111329ac88148c94ade622dd1b7aa0d62951f20c67f20e0a25e4e57f1b3fc83a024057e7fbe41fe89989f246c809ccff9c8738cc151a0c72f0909cd33979bc486a699bfc2426f39a0d7aa1)))))
(br 139
(br 81
(k 7 11 0x1252535b2e42848ca52ad49483a4a15a711d632b95fa4c3888ca53451f271568f923f1950a341ec9e2e4ef3b8ef3f85662294d54b93d6b6892327e880bf51952925465014688d0fda0a4c4f68246e2aa53f87891b52bd42364a8cc0c529aafd5f901295de7d05c9fc414f5404fe77ac5123bc41a02bf24a4049a98e6e7f468a9bac505335cafd2653)
(br 82
(k 7 14 0xf542cef10b3f47f9b92a2167ebd5064cc8377d640ef99bd662a94e45f8873e87114d5a4aa047c9433bd5a2550740e621e43eaa5ea48d038c94d8085315a5f8f54c52a80a4c47d2a589de4665e1ea809fc7aa02a94657e8399bc41c4838c898aa52a4c602d505fc0d0e2628c9d5512063d8eb1fe833d29a7ec05061f280a0a7e9bc829524a9fc95a42233074066641cfe256617eafd26b9)
(br 80
(k 7 12 0x13920b19404f91033366a28a75ce5351d7598290533623371059c931316231b20a222c54659af1101469f24060a255053348299a6f19a7f25699afde21d44abe44a83fc74eb055ca4c779054187f0a64cd03459066f9b9053f4ef20a7f1fa779be36bd)
(br 84
(k 7 12 0x20641a02bd2221eb2d58a54889f24a5373bec217e4ac0e6221cbf8c87d26a2fc89222951f6662fe46730faf1145589295157e6580a34788b1388f14188d8092b4a495bc52a3f47ec742b50e4abe57293)
(k 7 12 0x11a41d02bf20c40652789027d07ed6d0278a24838898299a20a851f482a0e815fae425e2027e9cc83a1ca4f9468409e2f91033f501a1ca4a0a56b949a54808f5334e21eaf14489ebe52ab1161319623f43388d3f8cd2555e19af95fa041f271ad92a2c4f992bc47e8bf2666f7c8bf1bc7f82ae526ad)))))
(br 146
(br 81
(k 7 8 0x2c4810da568ea93202838a12b4b37f84a672ff8d89ad3c58a6a2b6533981a344990e949194445cca4ea3fcbf2dd021355fc0cff6a9112327512340e231526aac8c643c0446dfa3bc9aafe064d50346d237fca51a7d)
(br 80
(k 7 12 0x1357fb343fe3abf0ad1b57e4abe48c9fa85a0e7c881afde21f2bf7f91d5c9d43ea3a053525198e9e4ea18c957cadca3848e0281cdd1b081a720a74d99a4cd2ff107a39037fbe57e2167fce42770bacc648cc459a8d2361df1b3fcf23bd0740c459234bbfd9abd)
(br 74
(k 6 10 0xb910378972af2dc42e527c95a8111f888b0a970b21691ab4b0a962fe3eb39487fccd0311f59985f28d21640d0b9497249c8d0ff3c97294c2d66d510342e5215f83a35f2b1)
(k 7 10 0x2525cc0c6a838c0d0240e5220572bf085a065226a810d31117240be47fa07295f84a48af917e8143ab47a88d11b29388ff3c481a172956ac433502354815c8d52f43ca35661a4cd0f22cd0e8d1fa4bdfebd568cd2f45e91ab31f27f87978ab56297))))
(br 153
(br 69
(br 82
(k 6 10 0xb23cb54909e2f51e21fb217f8f1778bd17a7921cef8c8d50a6ff809f43fd7a3c59aa10878c9033cab608d8abfcf1a485e94e6e19b1977ab47e96e0ea473c8ff0ba2f8cef1549f295)
(k 7 11 0x10b17e9317e8d0896697e41c83a344ac6594add2aaf1e2335f24a51920ebf409111fa819fe77ca4f94697aad0bea49de83a023bc599bc4bd7a5f216839fcf21ea78a525123a889f26aadc4551db090b41e968fa352a1bc80a3e8da0e7f2027a9314a43f8cf1556bfd0e222446628cbf4a4831a5662ff252195ff015faa45f99a789f223af92223be32cd2028d888a3a637fafd1a1bc37bfc7fb357aa1))
(br 55
(k 7 10 0xb12fcfd3fc43894bf57f191fe9b9dead0891956220c7face5e29a4d252655fc04207193bd0120e7640c40cce8343a941725320d4a465033fc31c048aa228cb351a3357aa122a232d5206f125655e62ffb6929206f11197e91981b5497bfe9225ef110ed507dabca431966ff8090b4043196695bfd7293)
(br 48
(br 73
(k 7 11 0x3c4f546501216b919a588b13355e46483a027ac457e630f1a4841d2b11989ea8c8f919b195c9d4ab90197897a7e5f0b99a9fa8cafe0e8721640e622b42fe067eae6322bcbf80ca47aa0223a95334bf319491074acc4f53a931404f525a7ec1d0e2233140652ff)
(k 7 10 0x4045f9fc5fa0c56a941725352839c448887f20e32cd468cd5ea844450623a839d86a9f2b72347ca22b13187a9fb314749891f2c6931123e8e8f588be4ea1068d2dc98ac652950ff445fa3fc8ea227cc7d1a3e5621fe88b543e90144480a62ff4aa35521fe12a80c4438973195fc0d4a87))
(br 94
(k 3 3 0x106a519aa1)
(br 67
(k 6 11 0x31549225198397e22ad1e2809fea91fa809073f5013f8b9405fea32925c8811663240c8cbf67a1ff0b2a435607198aa02a5)
(k 7 11 0x103110fd9ea02d54a52a50adc779aa8e91d78949888bf23e9aa8e321ab3b25e63808ef464549470194a34204ef418299fc3f8eea31194f6822050146cf18aa0e76172a31494662a2e519a0a0ceaa51e2465015c92b405fe1017fc447fa3483a32811464051957b54c61aa78d2441e42b910341d7e51c64ea2bc8597ead26a5cc647fc065293))))))
(br 160
(br 69
(k 7 10 0x414b1bfc475fefd24227b21b1c1c7f8a182852a0c12b294f4bf549cdfb1b0e61f4a125282ab47fa529549850af446e327aa95062f5670b0fa262952b4ba4c46a97b194769e14a43cf450c14bf0ea6a91b2ca55fb03)
(br 62
(k 7 13 0xea40a52951fe41d72206f1206284b795bfc959e287889392e440d4643c65021038cae4ea3f50394a4c8c92e5185bc1c94bf52ad5119b290b40e7a1fe9bc0e2a41c41c2c3bd06839197ea073d0f54194646607159d8908a324dfe78d248390790ae43597e51c64ea2e483a06a912195a067ac2c9ebf47e8eb28cfd81c650ea51ea83877c6606bd)
(k 6 10 0x833d44650b3f69255cfd81ab420e16b9162628ff3c55a42c52c1572970a57a8789fea96288522a78a52715690b0ad85c15729309720d4a23e95bfc475fe3360ab94988da0d7aa1)))
(br 69
(br 174
(k 7 10 0x8c9f281126592a41df2949e161ea82a0e364a4ad17aa12623bd19a7a960641d0b1054187aaa4e71ba29243fd26142531424a52a931aa838584697a414bd5093d4154a838d9fc8ea5235529889054a63223f0115a828af0cb1f4aca61617e5e88c8959493d527317e5093d52a0e360d595c451d46c5692a41513292529bc6606fd)
(k 6 9 0xf90bf8cbf416f2188bfc3be2a10e3bd9b393691140441d9b194a68a12b297e859a5c6aa544192aa517aa190c2c354bd8c8d53fe3a4549ac651111d98bfc808bf8cb56ae17f114745fc65fb03))
(br 94
(k 4 6 0x11d455290ff50c84204d581c644b94301)
(br 148
(k 5 8 0x4ac09ea3146b791c0491bfc15e59a54cd468ff4989524d6f0b)
(k 7 14 0x81c6491c0490c2d152320a381c641ff3b51c051a28c8c9d44852e4851541878c1d03405153fd473b10191883858abc66068752cd4466067885b98c2e6427510b7a98a5ca1dff1d05cbf64214a1358aafd47032569dbf6322168710320d4a51cee02d50ff4996e1468d11a3d4ff49b346a9feb7319191266a9037892b7fd24ea3c44acad0319b0b4050f11)))))))))))
(br 88
(br 86
(br 132
(br 117
(k 6 8 0x354ab2661fe6e97c5421e5e4345ccc429947373fc5c9f8a6c35433f8875fa5f230872f67e0fea348c3fa4e2e24c87598a2a7a8143485941a1ae4a0a4697b54c71f)
(br 81
(k 6 10 0x204439c443a34388358e2a193d1b2f2464684099c3187e7711a4fa1c7c19d1a21d36ff1071e572125a1c0c9aa871b48d2e445431c4b9449fc18c409726717278956774496615631c6d2eef)
(br 63
(br 68
(k 6 10 0x2230348c4c606a994c40cd33393329dac698779430320ad325899284a617ca131c6c4d60612da646cd511a952e4c7072525e8bd415a62d8812e4a612a81246f135478a0a3cae4c743)
(k 7 10 0xa1a54b917221d4d4ac1c4dd1b318d310750cca634a9434cc31c8d3248c9fa470724e8f93f91d0d265f1278589885392cfd278190383849606d58d93f355079194524a8f8638dbc49497ad525249d1fa0ae48fa0f3948e8697))
(k 7 10 0xfb26294829cfe4b030b750c50de31f1aa78cbcdf230879183b8f2d340c19d0f238386f1e4308e2469dc91a16875987121650e068d9dc2872581892a34719196d2f450952244497d5620477092ca4eeb30de1e25cbbcce890ab408949dcc21dcce2e50a5f4982f99c9d079449670b0c659a350f33))))
(br 124
(k 7 10 0x3c49d3fcb91fe2e45cc163e2ac81a66ff88a642ac78cae224cc78c8e0eed04cce5337f8ff2562afb0a37d927998b791821dff3348e22146fb1e3231269acce0e0877f955312e60725067071b4a674349d2648ceb06d929bd362521c6864f5192514391ca4f1071a1ae4ff17)
(br 120
(br 63
(k 7 12 0x29494a068a8f588a0f3308d2545c984309e52e21c48dff292e4db251337f9058f888bbd332234334e364950d2e4929729722606444a8c364617c96a1ab90d62e4da2fc960e990264b949cae0e12e52b4d438d89922aff91bb41a70d5c84ca736d2464a9df4556486ae4da1de790d386ae54a50c951eaef15196ae51317)
(k 7 11 0x26443bfc3c8819b83cacc6d929bc2cc59a1ca39b8994a8599bc4565643646eda49032074528c3b8de57d433cace4a8d0999187749adc17d023c825cb346913492e446c94de494a2c3499c1c8b94586a2282c7ceed322286a2e45d024949b132973c888a2b2511224d4b173b881a369723eb323695c548acccdeef))
(br 136
(br 76
(k 6 8 0x1b4779e481891d467e40dde7f10e48ceb41cfe5708715cda34c25e4b033f8598d383a4e66ff06b17cf2ab)
(k 7 10 0x859e692871493cc14989aa4c5297f8ff7a9292acc33310e558ff10a30aacd21aa6321c30aacf20b330a341b53625691cfd034b9e6532512a20b390869fd9a795283c9426ac0c1fcef9cc14da1e4871fdd6266838da28daa55d4513171d66a9564148d9c91b20ed5348ac8d52ae930b21aa4c149194699c1cf2ed))
(k 7 12 0x973f8f30722e76903939a70d22e45cfe24e4e0ff1769c14ab849d666606f1fd6f25818ef0794b92646859c2c8da66ef37c95fe2e6b19fc77c6c498feb72be1fea23fe4a5552577a8df6206544b79fc942ce16524991fea8c960622b0b40ddf5707f7d85cbeddea38687f217430b38588d266919e62b2507f4cca32e8859fe77ccd123fe471b7a9312cc970fe992362e5313f8ef51bee0b29)))))
(br 106
(br 92
(br 133
(k 6 8 0x1328ba0a41c4bc944b90d59a65ff2112e495172667a083a7913578684cc8d2776c04224a1a5d9b09)
(k 7 10 0x2430720e759f681c348190791923428ea1dc8912f076693320f2376c2483a063b61212376c243692376c049091f66c14ff43043bfe422428b974329b4ed80832bb48396d3fd12cd84cd486a063ec7da5c37a644c9f6938289724c4a8892cd234985b1b5214b98c8b8da13357869da7f80848ced3fa54a191259a4c90a5e1327))
(br 128
(br 133
(k 6 10 0x20a7432a6457a5c4c87fa6667072428ba9445e0e29669424794b88745d4a9b1da25e124ca548fa468ba069385d1b4bd27aa5998a6af61289090a645ec263e55c43ccdfeb3)
(br 91
(k 4 5 0x8528ca50811e54a9b10784883ccdda95)
(br 77
(k 6 9 0x4cc8c7d92945c44902bd17a36a664649098c5cda41cb315e972daa2943ac9b6060da7927317286abca442502bd0da9991c9448539768895a8af1fd3248c9194b3d1325ad66073b)
(k 7 10 0x1dc1bd3a830be57a4c91a5c4992e4c94a26484bb52a27a5d2f5127f12e428a32949d2c9394243485f84a14ca0b322f071dd3b093885d1b484af5133503699471498bf1fca4bb476c24994a9171346d091a5d6a24eae25499294ff0d1234baf5124cd2542437a656727))))
(br 74
(k 7 10 0x4c47fc94a920a86ca478a425452186a6486bec4960e0d252c2e4242c85a1d4912d83aa622ed048cee370b778c953a22e1fe3617e839fcb799907195d731768fb40c4a54d32c8c91a37414844da0e5bbae1b09)
(br 68
(k 6 10 0x19af11f62d60a0fe54818d2326a6d6abd03fbed4699b36133108ba95315a93122ecd948652525d1523f87f7fa8c91bac7fa8e91a5225c9b26ad6130d)
(k 7 11 0x12e66c4466a434910706985acdfe994a40ca9b6683b9e4b54ec2442c9b3c93219a792a499949270eb1fea341aa4418a33ac8298a6e1216e2429985a0c4e537526161b6da414794849a42ced4a485c85069b2c89724c334f29b2a4994a44b8eb498974842e898c1ccaeb12eb54dc24e30d)))))
(br 91
(br 74
(br 65
(k 7 11 0x23491c3494a1a7f9093e50a0928d2525d1ea83c34fe3e432ca4dafb24a20a6d989114243fcba8886d92ca6464850983863213291f7057c98449d094861a24b33485fe14d98a0f098dbb42033d1fe2144269a494367ef52f91b21b210be6108dcfcbe7f838652427abfdf299)
(k 7 15 0x5d8493d16b2b949323ec83c24b51e2868a23ed4a5b8185aca476be4991153e67a5350d83c25a648c808995060e3edf2506123c65a16a65a69747d96a6d1098dbb4839da1b56a4c9250a34d41e130d319fc204c6424811de069b046c96528284da0e8121a7fa147aa0e7f2ba1d7294167a61848ff18d4d4142b9023b846c954d3fca5f620f0910986d344261a63415da0bf0d03b288ff434a12f9fd3293))
(br 80
(k 7 11 0x830a384a149b9254447dcc636495e226e8dbecff13229b0392bc47d93220f453fe4af99e9b488a4a40491a2afb49672404aaa4a75c4532534fb23e3d6229906d4cc95f21dc730ee51102eb84a3441e4a24a8124e42535058094d415f220a8120a7784a7413199c1e4a3e62a3fc296930514b0b9090b3c62249c8ac1e124952144483cc483c2636ed)
(br 77
(k 7 12 0x9d1e448dfe57c1cf90f9579037784c99dfe6d0ef4c4f24c9253bccd4c6520c67926446d0348e0e75c245aa1329388992524cc8c2d653311fe4846d57c1c3b506a508d57bacb30d0839d4a5418a53ad1af5123275f27587f9642ca0c3fcb2792054b01)
(k 7 11 0x77a8c990ed13194bed09498fb3b483c254652881a7e48d3b4fcff074cc34868ed51932132ff2bc5146886bec7fbb54b011f610986a1526529091f6f92951a17c632361742cb34bf3f0fe9fc1c7fbe532f5))))
(br 81
(br 119
(br 141
(k 7 11 0x1428d142454a5869ea83142368b9529fc55876c34f51119ca862a529dc22255965092661a424b5265ea3b5424250d5ca5c849110631dd9b09a495d2134d1f61de12cd98832c248491788a343389e3b9fecd7a84cbfca68338ee752e8671dd9b099e8a921267565174461a89)
(k 6 9 0x14d8f9152949ea9a898bc04509663fc3c69a5d0fe8d1293c4eecd44c248488d2750d8aa221367f1dc972ce4b032420c7338a8b1a8731297158b8a1a532108994a1a779782acee6d25e4afb))
(br 63
(br 92
(k 7 11 0x12546e7b093ec8ba4a6d24a424fb83b3426691c1cdaed07db36121da6d8686d9291724a3fd326d24292a2e91b348b9f6216830d13b8ba46ed83d447d81f6849960f4d2133d2e92545c83a64da4150941d9a425db43)
(br 68
(k 6 9 0x1434d47aa5a86c4486935296363d50d889037f86d19a0c194ff9699a335ea2a484a5245e2351869c4424b554a0e1cc46ada9ea0465a18b545e2301)
(k 7 11 0x1b45288d3b4cb0111a3a94a3ac81a76ff0fb9fa76ed0af23296a30d07fced234b886c5d4af51da668fb3e494c0cff368a916a2650625c6d9296445e2284a5271868772d50d246cd25ca57a8a524a769254ed6a4c9b6029b2028493110938c1d01495da4247d92384ce5114959a3e441c1c7f9f61c60f4924220df33d1115a8f976cc4789fe2468b882f13fdf3251e241d1f2db17a29357fc04daa1)))
(br 127
(k 7 11 0x19c3d59a5a9da8712386a027a840e4b5f509012be5a932671f609e714056a4ca1d1248c4ca1d668d04cbd5062d45a99d12a924a5b52526292d4e36496062773944441a9221275b6c6c1f88d948fb2d4eb254b89ca4b231ea54e4b1b21a92c0d0e9b)
(br 143
(k 7 10 0x446867589b12e43a3647090891c4651dd0e48c40bacc6b508d8888d919264b91148d0e990f1285257c878c45ea16644aa45acd6023d50d10d8896b01425d64249a884a84b9a1c1488bd6363f0f5888f9918f522284c35d6102632129288929497809ea8da18949424a4f14497317202b59a843a0c3c48d849114050d5aa25524f)
(br 151
(k 7 10 0x14244a34868a690e8980aa486c6c284894690d54bec4e99a76a220c7214460e8b87d9d5171da5aa1c438b51746d33512639a90d2870121a8090d83acc92a0245d2583a843ec94a370998a1a42488a2f4380a251a1f73143425a86ad512224b346c05524f)
(k 6 9 0x48d0746c48e1a435071eb111f681a462862f2546d445c917808f58d8f58887a9c48340422e8931ae60e21c839ea8d92cd44b9422a5061b45cb3480aa49699a71448a13d5012067ac951b43))))))
(br 76
(br 131
(br 63
(br 92
(k 6 9 0x4946324250cd32792131974868ba85063918837f9d47f90191a4242d2121620e432d21290d34ba8690d76a5491a4a1a6872474d789254b52380834c6631d1cff48e426d)
(k 7 12 0x7109e319012572536a84404f9484da952460d34a974ed84c6c7a9120ae531cc91a424867e8304f69c949e85392a4d4227f3312d4f6cf238092b4cc88a430b0af2327e831f290a12d327e95a4d2aff13611a837a8f54051220c91a430129a4691148d9a76c954249476a473d2472111af54abc43883fcea590ea71418f5335094492b48d031eaf121691c8440e8e91c252b0d))
(br 87
(k 6 11 0x2e455a24919e29b12a48d0121a1c68b1136892a34405094468a952e489998a12542e4da86a26427320290a1a5c85d2170d1b51293)
(br 47
(k 5 8 0x44427a57217fc2c4988fa470123e91bd48fa470d46d06a9)
(br 127
(k 6 8 0x9b266830da9312169a5c4a93f418955493613c90cae16405251334193da62549299491d5c85c84495da5e8f54052546ccc4452a22271928d35c93b48d33809b56687)
(k 7 10 0x2228da434312169a5ca8a2287088ccceb41859c950d2a478a1b11438a198c5cb4d2e0825cccceb0b931a5c92895549a68727cbc888eb48c335e286c4506154a2c15261ac859a6831e25c98c934b97b2d478d14789f24f19a335e2256a0c2d2386c4485a4d0f1f)))))
(br 141
(k 7 10 0x4f54218d3d5c9fc8713d4a8ff928ef86a6c42e1a2e454a0c5c9fe7a0a92f9fe830ba434ff289fdea434ff4dc8c1961a4fcef7a86994c77bc4655084190b211fc3fd039e903959b57297091c2cff7a8ff0de7fc144e5df0d7890d2f43feaa7a85d9eccc7aa7a869fe1214782d0c7fc2c2e60a7fb4c2934d436b27fbbe422da36885bfd2b490a483fa54efa69251af51217ac362289)
(br 151
(br 68
(k 6 9 0x96ae53d3e48b8fb90c143fe93110c649c469a71f3be920f13fddf339ec24424ca2232d2f64e155094693d15649d35df011df0d)
(k 7 10 0x45e8a84be45152791c347c884996461046575c04848ef86a02b310148c95be55e17d2620286acceb21a4cd239e97d06444ff48c7c9672b20286aa484a0a7fb4d0e95090bb5f20cd77c860a11a654f6023ac405d74f1da66cae2223e778eb25e022ce4b4f4f612a108bbec18d0b014364e0b390a4dde19b0912b90c15a6b9))
(br 136
(br 122
(k 6 10 0x3c493a161521dd5e462a50b16b2775c344b9662cc398c659cfe564fd57918ab20c2ae9a892ce6624ea1ca48f96d50e461fe4f4575a34509f250d2e0aba089e13e7e83285d6cd)
(k 7 11 0x414ff0e6559ff2b10595956335fe11b1f156789594687f76caeaaa12063e4e612d59a34cd7f839acc42bb44bb3481a163c4ff958ff4d9b5420da7c8ff59cac7f92b3fdf259a6d2b25046bad060da46a84a60b51fe4647dd6733fd3611b391d699aac4944c041662573f15f4f9193f4add6950922d6a289ac81d5d65994c59a4649d2347dd69ba2838bac20c7175a6d9b0d))
(k 7 12 0x4a52676c05033fc424ce4268655e160b986bc5010ff435e280a6cdb230e27a87fa1721328f1508a19a63fd4385c84429fc86853859233fe066d5ca5c499fe91a06106498de24cda3c44acbab93fdac6987fa1c8c2466f2be8a3c4b93fbb62e40c939a73348ca3a474384be44d9217aa061df3340c99bfc50e8b23849034ad271fe9b3be1a3fc4f49b9c8ff3cc0447cffa2c24769de2b20fe83577fc8616b3)))))
(br 66
(br 136
(k 7 10 0x8321a770f254afc8b8f97687fa5e4a3b5172a61a7121a25d9a152831feb346bd47f90955a1a8912d434c2424859527ccb50576a544e4f99597e2987aa12425da739b84ce13313d6367f8ed3ac299b41ea8398d5e831da369dd56a1)
(br 141
(k 7 11 0x5c9423b52a1ea5ca749ea9a4f5da950ee3f956a11423f8bf55a2667091fe83a127a897284fe2e482a0e7a90541d7284a84c6172971da4b9c43b5f682a127fa190747cff85850ce4894cc28672849ea2134d44a0ddf21)
(br 92
(k 6 10 0x4b45067a96c84908a134d2d7c869a069724ca7251019a8af8586d698a103f29a94933fc5c495f24d417cbf25cc63fd445793350cff0b90bec48c50ccc32bae6a29a66cd5433f8af286999fda709)
(k 7 10 0x3d4469a725099c95db0105ea364a75c2449a46a195985c8492880a241cd5269a544251a45d5240616835793324a75c25215faac99933153237687d9014c5db230b39a93369c95f2089284957d9fc255f62ce4b0b90859ccc4ce7e7f84bfc56489859234848fbae130d))))
(br 92
(k 6 11 0x928938b93503698d2e4ed444bc2df72125a4b418c93276a3217d92d8b849a764af9097668934ec245088da4a3f4e8b30ff234b926ed)
(br 134
(k 6 8 0xa8a16fb2d43c93f3adda40c75246818a969a1d6a48ceb34e2f11075a38ed8b87f918438eb411261fcb591d35522074745c5a9211fcb5a0c8ea24bda709)
(br 127
(k 6 10 0x10b2432b2663b5063b5663b499c95f33b1061a695334fe751093096a444f90b37cccc4cdf2fb26669ad65a4959a15759c044ad3b48d337cc95da870a1418612d4671fd36bd)
(k 7 12 0x404a922ef9117b6c242671780a4aed048cae40c5c634d8b6a4af94983cc04998a19196645dd709266919018b8d392be51a2a4f911b094a9cc9288324dea11790bd44cdeb257c9352669193392bb602246929d48fa4292a4649d344d9353b5234190149c5e129d1412474d2665a8fe2757f352623fbb6131b))))))))))
(br 92
(br 106
(br 128
(br 126
(k 6 9 0x892949aa32b3146a691952c5c90890a656a8cc1c25e4e8c9352962efb13209e3b8c74f4b88125d0e41c94944839952b0b17e2963228c95264939485fa962f03)
(br 133
(k 5 8 0x991323e8ba9714a1fd2e791024ba1c23eb54b87d4c8fb49c1453e1a76859a0eaf3fe7a95)
(k 7 10 0x9327a97a429710a4491f0db174ed02a3132415264f52f4152e2ac9f96691a6459a4c8192191a5cc72720a0a59f93d4641c5194b0312e5293251c8e7a41c28c879fbec4bd3251c8ddb190da45d1247c50e7b175288ba949ea429983882c9c3b67f1911252c5df625c9f9264853b40a8c1b477a689fa6690a8e2ea512a4654641e429991892a2e8720f5d24693c345193248d1752cf6067f)))
(br 144
(br 126
(k 7 12 0x3d96647dd68520421c391855184859984fa2635350c5a90e31d3d0297042902eb848812ce6693043956619987f9054995639206128ba544b49dc669e466664662e28c875aa9475875d54299d70da7897294b39e85963e45ea2eb8c91f166ff15e7fccc598ff4bd3e564ad332b2612c6a5a5e256869588199d447fcf60e99)
(k 7 10 0x5794a408fe2bcab49863286ab4b866c6425e5b0b1fd330724e47c8fb363224c973ad0713284ace170520e41e465853d41c4b926710815189ea052e639a8a72944ad3daa91b968ca21d6a9921a92a7a83a5629e41e4b5759a5e16ff))
(br 152
(br 126
(k 7 10 0x10ea51f652d0946dda950872ae1217eab295f61fea314659a956a890a7428438baa710e82a4d1217eab4ec59a1d4a3fc7facc932948490946d7eab4a984498a55f8b52a4a72a2999daa5439c44a91f51851d44c62665f26695d450e17e0a29c4391f51ad48dbb67681)
(k 7 12 0x48d468112346cfe9512347d4611740bb65eeb1094a840a4ca5255db0723a10e40ab499946cd84828ea2a949e1a2943fa542a65e3f97ea38b853d3f9995797a1ca315a52946bf112cd8cbec4392a194849454610e3b5471b147099a8ad2570d12a3ecb511333438a72d5471d54bfc2147da128914e5195a818c8972127da4e4f05))
(br 160
(k 7 11 0x3d8999187149c0c24e4f051434ba6691849ab5d614649d233fa5ceb7d8eb2d7230b3519d6a986848d2e49cbc99a1c31afc133b3c8cfe9583c240a38dc145194afb19a51a66334a3a8a53039f85197f030cd2fd264b946fb91881a4c2fe063b63691d5c48d5b454ce0e2b4ed2073d27b051323b51f40a8c498614cb35d719)
(br 168
(br 140
(k 7 9 0x4fdf6870ed52afc2b5261fceb1b532cd099296063acfb3f65e2073f12f074389306d918ed8391f1bdd69966881a957e6112f4c8fb40d2f2073f2069da6707438a55f8eb1d6fd10a84c0c8ba5e91bed4681)
(k 7 10 0x1da91bec255fb0b1f692c0c7e8ce3acfd3d903ab8e30d125328a39da919fe951233fb36aa2663ee5e872fc4987f4cb34e241c8e90d91a4b6921693a3e8b8a391d5420f334388ebec8fbad2351ad50309))
(br 64
(k 7 10 0x3ec4f52f0303f9473d819f73f26a2fc8799c1c42d1f3b6729a89728c85a9e7aeb1073ac7da06a33e84ce067dcfc82bad5a28dfa25e999d64be7efb42d0776d8476a06105adce466cd5124951947d0b3b52e4d60e28b1f26b19495d647c25eeb8fce51d0c21f4ad448ea76c6485c96c309)
(k 6 9 0x9329666fb2fc3adf683b3496893998a93ac43bee7eed0874b92f266cd4c91949d2526675cbd27091324b92f2fd2729)))))))
(br 76
(br 144
(br 131
(br 63
(k 6 12 0x13c759a699cfc999a72b0cd1f5426302fad50b0cc63a39744ce8e0be5ad0e3a4fd438290da0a049fa5699a1634cf6272a131bfca194647da641a9499a2e0bb3312a2ed0e7e12aa195a4c4adff23)
(br 87
(k 6 9 0x10b266176160ba7d69d1c69c8c1c4fd509a68114334d02919ec1ec2e98e862045d6986391a5c4a90b3f425cc633b4cba93)
(k 7 12 0x40469a1c91966545a6174c69727e29440a0a9333849cacb318d2f1f07ba39431c4c542c5092e6310e4bb4d021ec8fc64fd42c4193f3db4d4a4f1660931ecc236b4e7e46d053193331499b4ca689da0c2c9e4ac9594c1eda68593c314fd428da634b933266c524699b4cceff12e2789990549bf44b82ea5d2671958ab2146d286973188289da0c64a1a660bb3349b167e5f)))
(br 141
(k 7 11 0x4e5414f55920a7ea1a8ca57471129ea56ff11297837a25de4351f4ae8e4951f0f6ef0ef33cf52b0ce7d86314dde4ce56897fd3482877a32fb416b220b19a38d314d9ebbdff3f1f6416323fe1647c8bcf5194adfa23f053fda60a737ccc9e93d7fb4c3aa8ddea51ff23)
(br 126
(k 7 13 0x47cfb2870b13d8ba3e859f604f9696a82a253dbba944053d8b83dd2e3e12f4f85852c7c4b4b544bbe6653c52d514065e3be6618c4fa1a25f74d14f2033b4a5058f8a7d661642c77ccdfeb3143103338c9fe1fe6b04f3feaa818fbe45363e0cb293e50544885a2ea728e1bc835293c4069a65a7899be5058cbac5a9478590d94a3a7c91f51cfb828b34cdff2b)
(br 146
(k 5 8 0x1d6fb2166990b59bfc7da024250128649c2d2ea38d30f61ed2f0b4adff4d05d49902a39fef9)
(k 7 13 0x4150120b19266ef1612f8de3352e808fb869093fc50e2e16a32d856d84bed0d38824dd644a1afb09318d237d849cad2386bfc7c9d691c058a089294b325e0b1f6990514da5c241274d126b38481bd134d80ccc18c934b94a5453310182a1b3f15650cc649d3512fb0cd3ee0b2b77866a5afb1f70d06f3694796be434e3ea3c16332f)))))
(br 120
(br 105
(k 7 12 0x24648dff251251d5ff1b2463fe7a3fe364f60e8713d0af91a3f2d8392d8d8b327af9928ff46e3a9526627b1d7f86d4cd190832e90f258390748c224cf3384cbc928a6c941b67b1d7f933849f248c9687120e4b4d83b342567f8d92f0cf071fe3f05)
(k 7 10 0x91c7d2b2064aca69daad91c943a8da4a9230b28fcad0e3b48fc8d9b072125190341d9a20ea32123b491d360ecd26f053fd0c9191b1f33348e5e3e4ed48c83d6436cbd0e4bd1f5192325e83be448e120e26313e0eed66c642cc8ec0d2b9c844cce5e1470940d59294534999471d9ebfe36ef))
(br 128
(br 131
(k 6 12 0x6749c7c1fe7a2bc7f96c8c99a461b5a620e1624d672501fe82acc0e4a8f91920666166ff91a1c47e3247d1748cfea30c64652508321ddaa6ccdfa0ce9325c8762cbc8ca3f05)
(k 7 12 0x3b46d50c4ea0a76c648ca3e8bbbc3b52a518af1a68728e9e28e3205d7cc5c1fcbb0329b0b1465ac8e7b2513d8ba3224f0b45dda22425a89a5c7e9a23e23e9d1b69a59a1c23eb3308b584a544cdde8fa8e52fd24e3e4154ef9ea9494a9a898b844d34f98f84ebe4b38c849d130d139529f229afd44c5c4393a275f3197d862c7c9b93a1bd1f59c65d61da31c648cb16472f))
(br 80
(k 7 11 0xed1faa31a64adfa309471d41482832a0e9528e3a545fa41d9a2cd4d3e4a6a7e34cfd599f31f1fa2cccd69c1e7a2668da470776c241fe0e758b37e8b325eeb768855445463a919d4839f259a473d2c284bb54648c85bac36c75051257da1683a1242d0736bb59b19)
(br 160
(br 132
(k 6 10 0x12e7f1ed2312e3d9d6252ef13b1951ce44667e779fe27a7f1deb53352e91c6c12ea37784652ea37d8b3998972ccf9698ad43519919d72f0d34a8919fd461d71934e5e2667f16a99b4e7b07)
(k 7 11 0x24a9ec0c2d6363bd46ff18a19b39859df0d1a64f48da87691f68687f2d6573916a614b96675c1428ca57d8a381830c7e0a40d663ee4628c81b3505758614e4a2c7cab8fe99a1c8fa8e0f190fe0e634cc52ec5c519d60e75118667199784094b28e471727b03928544613f85d48da72d49456c660ef9))
(br 168
(br 140
(k 7 10 0x7cccc3e5030348c998eb84871275f634c69a66f92cea9bac95acdfb2f20e45d1f103077c9da3ed031f681bf442c1eb20d33691799be4fb0b341e667d8a52ccf995bf65e8712f8e9269194a10d097681950a0cb078f9b43e4eb8f90afd08684bb502a31da4be467c92f759233b60e4fd2341c6d3e4267073ac9e36bb4e2cd)
(br 132
(k 7 10 0x4bce2ad1f28eaaa952868392541cfecd20e3f444a472f41d3a27b2f41d2a5124a83a5e495434bd07999d623a9523a20f337ca1dfa23aef519940f6ff3b5463fced438fd2864ba7e83a471d12383bb502b5)
(k 6 9 0xa34bd251f699a56ff24b031ff0b14f8fa4afd0959fc95bacb59292b255fa3f5470d04abfdfa7d896cbc4f5fa97cae2e4bca5a524ae3a9ebf63e1446990e5199452d2a669239e8ad28ccd38cb60ef9)))
(br 176
(br 64
(k 7 11 0x26634cef8dbfcb4c0d0b1a63f9de24eb54ba7f053ac3f866bbd465a9d61136912eb541e3a0978dbbdda1fc27b538fa5c46cfe77cfceb82c240c58ebed1f9791d83a4af90a53e5071fd0e15a7f15a0fa328fe4ecab3976bae0a23e7d0559cbb54719)
(k 6 10 0xb51fe3ad078c899c7418667197c832859bb633333ac43ad6132f1f240cff0b58e9db09778932949c9334be12ed8ca8c8e9da23e95a0f1d7c8f91d641ceb27bb632cd))
(k 6 9 0x475deff40d0b25e24eb59cc345a93db49d6fd16a4945699b559490776c24819fa3ed099791f14a569fc83a066d20efd438853b5394254719))))))))
(br 82
(br 126
(br 128
(k 5 8 0x10b26653e167dc844cced9dc6429e9b1f2667789ac0c2d5462d4cf33a8851ad5199d8952fd4317)
(br 144
(k 7 11 0x87257050309eca34495646d2b43ad423e7f8fe764ad0b43d3c9ea3210730cc51b46433946b5438508c2bf3fd57332565587f85bec8393377a3e4ccfb267071462fcb21eca327841512d34cccf1fb693b50c20e76a1d45338c8b5143353e67b17)
(k 7 11 0xed2fc9e905276a3b0a045fa8441d0e3794e21ca32fc30d662e4addb511428294b838a8cad3d8b89ec5e3e037cbcbf8bd44a8a04a120a5f9334388ba3f519e98632f910e21d05539f621c535058f867103278d63a895a84ccd64acec5a9f699aac296b3cce3a4756a3ec9ecce32872065a9f70530843cac7da571946ddb31)))
(br 86
(k 7 11 0x34ca18a745da7050ed3c9261dd121b50e1ad2f2fc448ef05308819f6bf14643d04ed3883fc1d330ed9daa2a314681a1d0319076c1cfe20e8bcb4e221c50d7e5465e718cbe47c90d1bd1f3f9034150d778954342563f056984cd12f93b632f1)
(br 131
(br 56
(k 7 11 0xed11749bc47c9333b5e234cf15aa1c7d96a5461a769173b50d78876cb5f228f351f63e9da7f47e32a31da45d0d7891d4b5f221ca325a76bac4990f338ccbc50dda45de2246ed45df245cfb25b3312675a7620c93a1a66ed8cafc7d813e5aa6ccc40bec19d463fad4ea282999f49a88185bec5196669ad50e20499cc62f21)
(k 7 9 0xb0c5c75bb48b8b35a9217fc2c299035a9da7f242167215a8a1cbd1f1fe2ed317e1f4bfb09178f8771da44926670677f91b27a1d5245c4f54da1c848b921a087b5ac7c2027d43901a69174ccfb286b590cd4fea3126558d34650e28455a0b2120b013e8d347c20d52bf121418535f8bf509fe2e484a90fe21e671907f90c2df685))
(k 7 11 0x13340cfb1df0d141819f682a671922e419fe7d9df2122e8684c5f3174348f843a9b338bc05523b47c933b090b1726642bee3222f01099c851933bedde3fd0d2467d901203514d62e3fd018f9fc7f9f68682790d1f6831780aa420335819030fb014162e7693520276d05f7199c886bc44c5fe2d60a7dcd47da0b432067da1a434fb909e2ef20a51df676c6636a3))))
(br 85
(br 81
(k 7 10 0x4660b1b08920632fb21218c8ccfdf6174814d484c6c2266a3f4a940bec9f2f0ed809fa3b445d1976cce0e142fd8d89aa144d4d64d4c689028cfce62ba4c817dafc19e6611240a5e362671d46d524cdfaff02166b094a4ed25e36ef)
(br 86
(k 5 9 0x810613c60a7c85a9edda16b0569a543bcf13e68669a5c3b4c21f5e20c3330bf0720e7f99d0293)
(br 126
(k 7 10 0xd22e841945da950ed3fd06a11293b60a2a695bed179092b41c828eb949f3092a2808f94267b359784cd272b7fa041de2d65e69a052e1a67fad4415030913177bb52a2121cdda95509ec3590e1f699c8498a063a51c539f731204a18288ba56af26695bfdf285)
(k 6 10 0xbf13590bbc34e3aff24305216334bf3b4970bf76a568625e7fa55a6484872fccd131349021ff0b316431d23285850642af242bfa19a7052864952d425a610eff99be50b07))))
(br 86
(br 130
(k 6 8 0x3b41252a3ed04839d612a5b989848f9de2871f45da6f127e1a6cd17e6224f310bf197583fc5cfb7c82f985193e60e81)
(br 118
(k 6 9 0x43494c242a5e3171021fa779ec86a167728a544cd2f8ca521fe468ba8c8c909466461194098e0e1023fc1c3fbe47b8bafc4bd3f4ad2e45d0d42cfd464a2267233e5074088cc8c8ccade287)
(k 7 9 0x4393d2fe2f091075f90f19125819f64961a0cf332867f28c819de5b849fb291258385f9c42fce240ca44cdf6878c8712048f90791a1c3f5435f91f518fd50d03298486f2fc578fd379442bcce3fa041be663fbc62ef9)))
(br 81
(br 118
(k 6 7 0x232970cb1722e495199fc1c41e7eeb131495fe4d51907f5fc5e0f331079aa120c7352a5fe4d5191fd7f23)
(k 7 10 0x4a4751027ca0a7787cafd333aca7170fd949238e903266ef668ef11d839fcea4fceb829072a543274cd0511963e47cff99bf5f3092463fcbf8384b90225ddf03233238e84bc0d233ae524fceb829f49f93f45c8bd84ca57d3f8c8829f3650a2750513ad460e41c41c7f9f9234ccc73523aa97f91d41497778512ae89113053e441d027c95c828ea7c94d289fd7efb))
(br 126
(k 7 10 0x4acc52117ea1252579294a90e8124223e51252614a97e4ac2a66240ccd0e1543f95e818bbe48090e5f895c1c759f3170ff288cb090a28b9ed2aed0c24287cabc3d9f69d1f261908672150213d4a93b17232ed0fb424ed4a99d4305)
(k 7 11 0x2425d2548707d1755e4eafc389420ff473a87f5150240d170bf256a2fb98857d147f071a28953fa0612425170a140bee431d04ea150e2757e09d69c951d1a7210a926690b4e127dd346993a1fd53172ebe4958af2fc7f3a84a9fe2e21c999d72f1024eafce2ed1a61fc9d2be2e27319769213ac3ad5f170af85bed0b05))))))))
(br 84
(br 81
(br 128
(br 82
(k 6 11 0x91a5e8724699132266468b95c9aa9a8a899889f60715a8fa875340ecce2ba6646ff0ed9da2e4c917a6bc44c87ea64338ff2d9f4ed9d8713e4978fe4e57f3b8ba047f9f60eebf3be2eab)
(k 7 10 0x3ad565d0baf91d6498851f556ed1073f66a7c9da5a877aacfa811da889fe818ff9188fa55f20ff234bc2786531c7dd64bc4ce231f23e97c8c88a46ff59a649797e4bcff2fdf23c49dbfcab27655a2e8122ef929a84a727eca44ce627a8fb11448a6a527323e41e5e20f237fa1d668d))
(br 120
(br 129
(k 5 9 0x4c48ba32f9232a52668bc1c83d7cff2fc88a36ef)
(br 141
(k 6 10 0x8cc24ff0ad4692a2043ea1c87150ba4bc18e231f3fc88bbd1a3fdaa89098a92f57f91f0fb153b61aa522a4c45fc5c9ea669a22a86a96820fa17512a511241a366a0959ebfddb07)
(k 7 11 0x77a24f53e42ce3a25e8ea24b36a884cbdf24be231f1318e85bbbe2a166f588bfc234526229a9f417f494a95aed8aa321326326b3b8f91f2de7f2fe2f071098c899868439dc8493283278d54444450e9988d3549921e964f8f8fe16b313d499aa22667a76c1dff23)))
(br 136
(br 151
(k 6 8 0x5243fe930720f191457cc8c4c5fe4c4464ea44a95fa0eea50a541a928977c6c2787e95b0998a322ae0eeb)
(br 95
(k 6 10 0x338c62cc7d224e749109509662d50945c3fe666344cdc53529338ff318919614251f99acce6951ea3d476a54ae831da464b53b4ea1f51b4362ea51073d6663d636ab)
(k 7 13 0x465072a2f5137508d544889868539f276cfc4494a7ecde327a9234cced4360e7f0d5598d5449f27a8f591831a2452bd6361093ba4cad98c7ca1a7ac8dd71f0951f60e0e2a52cd1b7abfc9487f212679b88c9ea98a9452956898dbbca1a363d64683841d1aa12543b52a3ea945290240daa893f9312922d66210eb37accc98c6dfe435374a48ac6ddf59)))
(br 124
(k 7 10 0x45d0711945c989c502464f51fb31949fc9e853cf62e839091f653c5e621944f2527129e332f13120d1a55afc4c5fa247172470929e531f23e2848fa4647d1d48d429523a8fa9e7a48cfb1338ea9e62ff)
(br 140
(br 119
(k 5 7 0xfd14a998a597bec8ea53031da2ac2ac9986a9682204b73b6531b)
(k 7 11 0x992468bc2446ddb0713546932409da205aafb04f918ed1aa7693dd683827bad1b7e813d068729c4c9c5f72f11d07540b56127a8651d681262d51d7297ec7c4c9aa1c5da13550a3422e84cdd1a814489947475031a7efb53b549b937509063ed4e8d0e2ed288512047da1a7e91b769c54a7f1027689aa8440e6e813b51a504711da8ba067da054abf))
(br 80
(k 5 7 0x13141c3fd263bd571d0898d8ff9188dcc62a15c8d9ccab8ea3446c8da46ff2ae0eed)
(k 7 10 0x75132651da3b56e236ed558831fd3248daa95091c35da4a446e1aed5b91b3d494891ca6823ad0720f23a8c35327112f86844945fa16e112fd28ca51a1233fea28d2dc1fcffa68897e8fb48cff86945ab310ef94aa241c8aa4675a0f51568839d71d4bc819d72920647dd648daa83d442de361c6468391748d1f4dc8f9c5d741868d51fb291fa9a8fd6aa244d529a8ab66281)))))))
(br 95
(br 86
(k 5 6 0x88a1c7ca2c7c9d65321294899a2e223fdf2631f21173194845bfe22b3)
(br 126
(k 7 10 0x1073acb3464f926a7c8f994cc420c73449d63fd671116675c04476621f48d9c6821c5f21d441a248188399bfc41a070d88898a1d1780a9446511769f61d507296361d50729666285194c446c31ccd1275c447d8a520e52bb51199c050aab)
(k 7 11 0x9d1033fa6c3c566870f12751b8b88ba333348dda83102106a52061a4cd561da75aae121d68d2948ba46ed8087da66a5426360b3999d6f54041ce6e1cd6675a848088abd636246ed45e1a21b034cdfea52362da8cc1c98bfc1f60e52bd476c06664cd2775aae2285)))
(br 74
(br 136
(br 151
(k 6 10 0x6aab44b58a2b443d74eda4c1c7e8ff96896c1e8b0122a52915568469cc8344c6c848ea3b4b5438ad4cc8c848d58fa022ac849dad583bac3e6ae2cd1f5a9d647dfb2b)
(k 7 12 0x1274c494c0c52c6d33083a2dfe1073d4cf330348bb33838f995abd56851f2459661db0d3c4ff49ab4819fe7690346ca73b61a3fe624cd5125699bb60ed5075a6e1a1daa51e27facceb9586114455d33599d61f4bf297a92b4ccc55460e9910342d2386a6246c85a4d23568768f29321a3e5fe7f16a768ed429de561db2b2de2ad4d9f9157f8534c715a7ccd238391b4ac94c8deab7))
(br 128
(k 6 9 0x48ca53ac91cf447df2759941f54a0877fc8dda4cc4be5b1f167968b51fe7a0ff2d4f5e3234cc1c24d3245c55d054a45ddafd0f50f191c1ceb4c92941dda47df2117031fa48d1f4ca0d4ab7)
(br 120
(k 7 11 0x4347a94b1b1da40d093b4f94683fc8cf94cab422a529f32f8f931818b51ea99918ed1327697c7aa9636b702661aa5a083895a4f5332d27b097c84f541266470d0a79ff4999c541c499998713fcb5db07123117318e91d8189ea65173b60e2cd23266a2c1c99cc612d5)
(br 124
(k 6 9 0x45d091174244c87f49d0e527fab44c5fe3ee2a3d5318482634d7fcce3eb701174b99bfd09988a103396f337fcc63efd14199a3e9188fbfe5a2c2710fe7ea863a1338f93391bfe6307)
(k 7 11 0x514eb3893376c1c33a3a76bf4474ed7eaac4495156a341425ac1c55a1aeb8e886a7a7e94498bae524cceb2370776adc768eb94847dd7431d72f23b07a8828c347eacca8a7b07a0a6483856a0f33246839fc8396e97baea2126ad1440e2752664648ca307107999fab3a09234cc2365e4be465bbac2e32f8f8b794bf662d5)))))
(br 67
(br 151
(br 86
(k 6 11 0x7da24f93ac84a3228288bfcd53c60e1aa29d03197dccc17d321985f31c8c444f1a487dbfc7e9f26f3883f5db2b3ac83a33332fa4c3f63222d092d6621294c9ab091fef9388fd48c41dab333ae22b3)
(br 128
(k 6 8 0x16a71999d7071669888cbec8fa32eb1070740bf429445d07071077face66167332d64644440c65d699)
(k 7 11 0xd51fa9929c41e22788852667e9d6998c9f456e66107532ce623f429d0229e62fb21a2d663092122d5337f91b293337ec445aa66f16aa242250622298bf50a3f441bacf920f114cb145a8b57e8f94447ca62fd2223e5fe78c1d8a23e3c50976a52b507dcc652fd868fb0d57d87d16d7697ad583ccc948fa205daeb0aa8eba0a0d0253d091272998bf63271)))
(br 131
(k 7 10 0x599647d091bb5e288ab4a8a822b5f22b62211144b54889113b5e2ada4934111279097fa25aa1f47a8fb3d4ca0c3d53262881444f13e899a045aa12d5448ff4fd031ff230993b4a2935697c759fa266ed48d6a13191bfdf23b53329a86a6a76ad5e27113b8c81f4899fcce2e266ff918ff45c499671f1327fc8e9701)
(br 141
(k 6 11 0xe681a244c9f617e1240c9ebecacbb47ac449e9da99bc49217c6aa2478cf4fe22488a125f5acfc7ec7c3c67a3c5ea1336aa24818a722e667e831a245f5aab662ff)
(k 7 12 0x81166102b533c24388ffabbe47a8fa6284fe5629e668abd4c542895a6f0b0bea48f9a7c8c9587c8bef54c666ff56c4453cff8191f222ff598465114a61a40c0c80c2c2633388bfeae10bab8f9a5d4cb314a4c5127c9673323226689988f91f3199ec0ccefd1114c4718688cc0c98bfc9891930a2e2633384899cc5f6424f1216b34cd6a67448999668199c40e3288d5d5ad5))))
(br 60
(br 151
(k 7 11 0x1dc8b11f7cb1488d242b6133d0bf072da539de264d52b53a5988ea6449a94e3190a52349d5356e29c6f4cc04468895588d11ab7538a521ad52dd063bc6f2dd265b1321668b569125088d98883d25311164cc362226602b51aa5696e4cd150ada2c460e264b72b5f20e26f1422628c9cc4ca0cbf3f1064f848852dc40a6602eb)
(k 7 10 0x1fe2fa0275c1c17c7f3c41fe470183a642127897cfe1fc7f8fe8b5eab44ca1a8090d1330153852933013e817cfe991f28b568eb08583bb4bd29a24dd63fbe542b703fc0c3fa67070933295aeba08893fc3b6330778b54354b7918b735507998b73544595691c1d6a35491adc2fc1dd64cd432dc17c499c4b7077c85696e6a96de224cab266034b))
(br 128
(k 5 7 0xbe113333baac448e6a7089294318ab2fc1c4cace668b0ee14afd449292656693)
(k 7 11 0x4ccb53ac2668b0be75a4d5b41041ec27129d8a1267112614e75c26c28156be41668b4688b4c83560f551aa7fd25261073fcfd38a4c83a658a14afd46d2386c444494562841e668b081ac907a2a129356bc4568c52b45b8e256b4c5a9fab34583f4e2c51024a45b3ace2ad498fb14e7dd5c7c9f684bac8d94e7d89384bf51331)))))))
(br 80
(br 102
(br 136
(br 76
(k 7 11 0x55c1c4ad338381e66e730bef1918ab75bd42ae0e41dfe3c63240cf120eff92d44758ff20a7fc7c559337fc1e921cd0348c99c1c55bae323fc78c8c91a0699c1ceb928f127eff57491d147890724236cfceb39d95ea610ab83841e7eab3c51b8c9233ac99c1e4aed2062ac4e5219fc6dea0e681a432b25dfe204ab07f99bfe0ec5)
(k 7 12 0x21282a048187b8ba46f115a2b64a7aa56ff0d3399e27f9331fc46e326d3ad0a3b51922e539da6d3ad463fd0514f39123788a89da7139c644aa4a7a8bf3d547093da3440d059883dc16928ca947a9d6858ff42c102c590cacebb18ed1da5fc6d0b216eba19a62046d0a599a2d5a14a83c84398ee4187752ccc21719579fe6d1075fbad0a0eb5fa343aea276c6546ab))
(br 120
(k 6 10 0x119494ab0ab84a04226128d414849feed14aad20a768831db250f6769c51a267211db1952c1c92829a57258e93323292c8e1246448e9b258192b829051a7214649192376c960e99)
(br 132
(k 7 11 0x1331335597b070ab41502ad12541d0249491c1dfe4bd1b0475deff978a7232779166f8da247fc1e66112466472f1123fced9f91926e471b09eb4dff0790a64a99250ceef7f87dce51b48c7fc1c3b5478d9ec9ca3a8b93946e0a3fcef0c6a7a6a251a1db190ed3da35560fe77a0523112ff0ff918ef8dbb532a3)
(k 7 10 0x459f6a520a40d05468469dafb55a8c759f682817df73f09e2fbad56991f6519234c9033ed4a48d7a2ac9948d0b7688914a225331f3b51582c6c9aa0a4c93b414ed294bd1068f8be998d8834943daf53a17c76c94528af76a0d5707))))
(br 94
(br 130
(k 7 10 0x1071940475a627c859bb6323e48f94340e8e76c64f6fd2362127cd849f9df39a18f91de53c6606213391f2fd41adc8fa3627f1b9e93d7c9454dc1cc839fc6e324843ae5f373fe029911ba494327f032ce6e40cb3779f225cb3206a1a367f236224eda1966fd3ae12ad)
(br 60
(k 7 9 0x23656897a0d235bbed03099418aba4a4b070769ecb74e8ad2dd5620e9292162a643fab456506b77fbe48c881699233fc4089742dff3d20eed4c88b05f45ccceb14d3aced9b844b4dfe7f569391433dc94990fe4f52590a0d6f09)
(k 7 12 0x2d52569a7481116419c44c5078c9f21fe971a699aae8da2c3788952a0c41e3253d4354c32b4e12813388dcbc84889399354e917425031f3dbf4a3a5e2467ed1e6e12397c043165efb1d6fd41d0241d3f24676c26362ccd318c859a68b13348e0e7f0fa30a0dfe991a63988da0e9f9097f9fd32b7)))
(br 86
(br 130
(br 119
(k 5 7 0x40cf29ccac8bbc43ee4e8fc24959517d9da4de2b19)
(k 7 11 0x12b0b57fcc48bbc47d8f18bbe447cfe0eb3fcc51b090c23c8995a91b768b73b5e27c92747e1223ef13e446e3f0910b55a3719b697c8a90b8c83f5571108d76bc6563c449a763e23f113c42648d8fc2637491152060647cb53b41fd3246c5de21d6811d651aac449d659a640a67f28d12455d61bd668d8488928284a2e76cfc1f547150ce2bcf61db432f814d09266723b686813fbae3337))
(br 95
(k 7 11 0x10342440c4422e9d3c63245d2384bb4256f1318f18bbe47d93741dda1ff4d45ced8484e4898191784a042266642444cce9aff8892512551bfdf28d1027f87f24e2e206818c9f222e7f22f1978a9426649a943ad317ea0eed8c88d0be75bb6124651745451927257c831a4eeb079a68fd9b8792148b7acce22ab)
(k 7 11 0xa6be43f8f631bb422d027c9daab2323c47e3bd113e4f18b82fccc44516d355a948491122365232c522284bb65e3e43787f1bc763b4bf191f20ec5fa685f76c267a991de84877a062218d177c8ef768889f32f3fc3b636ef55907455090fb4bcef8c91b48e12ed0ff3beb31111597a3e495fef92127684d6ea63449fd1aa3)))
(br 98
(br 95
(k 6 9 0x2728c8a29c5f30710a0eda2c8cf7111037c8789453c62f390ea3ee9a5162ef9838f13fd233da4c1db433d88ec94ed1db0108999c450aab)
(br 74
(k 7 10 0x3b483bc416f5934c442acf13b8789ee561572b9087faadfa22e3389d3c4ff38a4c7ea6690aae0e09320dff4d0611f676c85fe7898c1ddf624e560ef3383aad6ef92423f50348c8e9db07889072048b92183aac2670792a224ce3a4751f7e883a571d90bfdf299)
(k 7 10 0xf922c7ca048910249622769ecb71ea0ef20cea328b441e22919fe3d8e9231f695a3a209d46576a643b47f9da2faae0e3ac29a6d31897bec4ea9a8eccd56f920224b077c8858cbb56e242f92022ad3746e324744190bb53279)))
(br 76
(k 7 11 0x90d3447e7b0502aa04a53fe0b011eb1112a40d0725e51bfe4a25691a3699c85ea1472512b3d848a312a51bd4a19365bcf5e31d044c754d27b059b9411bcb720aa0d1e3620b3d7f895554f58893744602fd149888954bd233be124f484c9d2328b1106597c8602ed)
(k 6 9 0x3c41e5052fcf7111fe5260a5fa02fd14682905808a341612415360789dcd2a320288905204ed8498c1a45153622445097694927b09829ed2ab7))))))
(br 76
(br 128
(br 106
(br 145
(k 7 12 0x10b41c4a90d1fd468907d9084ea243f9f5471907f51a429b13604f3ed541ad370d90813c7f3ec643fa6d4624a90a6d2b7913627b1942c4aabe663f8b326d6a1f4464f6b304f17c6f8ca16831663ea5c4a8fa7f07959a6e421fd4327a76c654641)
(br 133
(k 6 10 0x47c41c8425505578932963e2af217facc4491a32892a3f514252a1672547cf23fc50cca9790a0b4d1250f3199982beb27fcce4307)
(k 7 11 0x1122754d3f54a23497c643f47ec665e8959c7c4f46f448890ff3d4654b170939793d8b92f9288bbf64225f4f059bb55997a827315521e5e9ea26330724e27f27868a3414248da51cbe323b48907f41946a58bbec20f3d27e20f3d52cee325642cd07acd064a10e4a94693949071bc9ea962f03)))
(br 98
(k 7 11 0x13f4cceb2232341c759361237fc9492d660e951f2758f909eeb48c53a79363adfa13b1f16aff83d2c2096a8c9f222f4511619d2643c1e6646413c414ecccacad6460ab24e4b070811ad3b1975cbc3fcb75e9da19420a5e9a1db453d5f224c97d6485a5eed15393a16b7758ac9048c9362f4fa209eab791899adc97a16a1a675948c9194d99bfe0f21)
(br 94
(br 130
(k 4 6 0xeb0da5aa4275cbc909ff07)
(br 144
(k 7 12 0x12f919ac29a657e8711947d5bca4599061a683329230ded34488b11648cf64193c7a92f54d3b8ca0e5b883919ace29d0fb9f8ac995d60b2d4e332f91a0e81216978f948d6e10669ccc5996e4dc8ca6c2e0eff)
(k 7 12 0x2665a90491adc5b9a67fc1c3f519426a675884ca42ccd247c9cc654a226129d3fc564c22329d3fea2224b31134d84906662dd194dcff918779297ec7c99c5c5b8657e9d65ac24bb2f1195987fc2eae42dd62cd6a14b171671f7e8830d34ce4a166d391bfe0e57c45d1283bf49fa464a49d99c665e87)))
(k 7 13 0x28a20a133d19488bd47a9ec21e9e9e9117ac8c47d46438f63289fa3f117abac7f9117a911a28fd3b61307117485fa868fd948a5828f511a4bc6f7e90b48e1b5988a247fa224451221b035291f758f13fe0e10f4b1254469e6f13f369fc92a0eff91a6c40c88c1c88c8e7e49511778d348c2769741445058f8eb13b0713a86c8e5e0d343ccc4d9a72312183c2dfeb3))))
(br 120
(br 86
(br 153
(k 7 9 0x4494aef45d031fe2f9592c866be5418f8d319b5192c1c8392541d232f88759894d554d4f513091ea0be43c965e116b711637b4c3e4a5a1a0e1ea6d295a67f66c4483a467c9099782fc45071f33d4bd0e2233f0fe49c8c4450e44517073e59b19)
(br 90
(k 5 6 0x77c6c4aa0b4320e7facc82894d1494c267b0316e4f4fe438871fd3723)
(br 63
(k 7 9 0x3d4c74324c779051094aa0a63a1c6ca887ad652a11994925a8cfd9a9ec8c2532b4360a4a48c9de465239b87b929bd9a3bc3e99b3b23291d1492a328dc267b0320e849074267a40d092068fa5626ef50f72591c448894d92c1d9a08b2b07d22c7e0ad3)
(k 7 11 0xd383c94252cd81c6444c6c8ca1a21e4b2320a7f94383859a2282c7cff125a8a7b076992911994cf5050d3464f683b360623eb341c49894c650f2324d148f8f58b917948d327b1f45e0a0ef95a3f051a72f14334d9af588891adcef8693d1073e94b2f10740eaa9e90341c2fc8e8acd8c891ca47cd2c3e8d3a2cbc81a9a7ccf4819295462240daa3fd070df03a6b364a6d))))
(br 106
(k 6 9 0x3fd0341c9195126dfe254cd4f459a6e06206256a28d1fe768af91a6e0f250328faa3918328af1fcfb3d28c5289e9f6461bc5f44b360613348cfb2513d336761fe4697a0c4ce5e294ed669c60f19)
(br 102
(br 68
(k 5 9 0x1173fd2321229d098ca1b2f2866988ea9aff14d7fbd50d77a331b14a48e7a82891cf69b07)
(br 74
(k 6 8 0xf948c8d90348e4a86cac92a1a529f29b095d7d4388884adc2be864a56f1191bd43a925a8899c867a495db07)
(k 7 14 0x48c95a06a726c83888c1c16d2f8ff3f3fd6f2341bd4768ff95936136ed8392340c9193383c442671141e8aaabe4919f22676d83bb6322070720629656a720e52a6e1a24741133b2891d15333ac45ea7125628e361fc40d11959da868ef9e91146dea3b6327b27a769b67e2232b26d0d129889a6f5103949db199191109293caf8cbb60e7d)))
(k 7 11 0x10348d071fe81a0eb3121389de1de5910e519c5370d20e16471918ef59bd43f91d485110a3a8c34e24f5432f90d13340d438ecf5de892523fe3a8893305f3fd0c97a66446863bc7a8bf438d9cc3d8894dc0e7e3fc50e571159846c9492a6d4313627ef53fade464342ea0b3d3b60e95))))
(br 136
(br 102
(br 98
(k 7 10 0x46c83a36d322f4348c4ddff0314e3e47b33842c64be3793f2368199c3e5071ed1a61a29242ac1ce567abfdf221c22cbeab83ccc4ac977f8559ff2b7c847e5699a47417a8998beab83c840a2b7919f24360e4360641c9fa5a99cac92a6e95c0dfe7f)
(br 86
(k 7 10 0x1033ae4e85c343c8792b956f50414db0312eeb868829b5575120e54455d248cd14da20e8b24a8199848d074fe070d21669bfcfe1fc812add66120a7f90d819a650c40c0cd33d91b42cd34b925464144792bbd64729)
(br 122
(k 7 12 0x169288f30d071468a7288f27315eab2363ad364a8f93ad4e610ff9fa4e8d8953c92746e9210d919d73f49e82216759a72715e1ce3f23a291b3fc41d5eab998a196e6990471909d44b9d646475a34b2494eb4d895a5ceb539434cd1b256972321456e4655f2314e3daca8bbacfa49d4324ea1a167b0af28c8c85a4e4d9438fbad2b29)
(br 74
(k 6 10 0xf93fc46e06126b7545ff2b1fe4cd5707024e7f2b7f87b81a4640dd61fe8d3b60f2514a759033ae564d8b71039fa5b5142e0f0d)
(k 7 11 0x3b453bfc7fa06a18eb859534ad07769f43e4ed399071d60f65715f2381ca48d9d63ae1683bb4fb1910b3aca6206b742e0e0f70329e9fbae322dc75c2c25228cfe0645d2b47dd71953853bac8393f75a0d361d6b749c9bc2c3ad6e93a323ad07859d415f038ca17293e88310785bfc07f3ae17693a90b29ea3c64c21d6a7a8c0ce30d)))))
(br 98
(k 7 10 0x492d5231fa7f9de890fe55c1c7e8fd3d42fbfd6a872369191b48c83d149223aa2be47f9570799899bfd075a8b517c5aa1c464438c3498d8505a71b95a5c3fe56f97ecbc9591b0fb2b4b92b7c87fbe43ec1d6e4ac891de8d8ef3d6864947d95a5cf91334a896adb332fc1d564ac8da56a1a5c8ea252341c8688b2ebd56b21)
(br 86
(k 7 13 0x16126c7588999c2427f093f937230af17ca2930f61de79869feb3252768919646da885f2de83933769fcae4093316683c2dfe8711b48e1a1f23796a712dc2d6b67c9d6fd3bc4ddfa83b4d023bd375591b4cc92b4dff2f0ab13dde0fe77a527fce52d0d33f8695acfc86957279588b2325f076cfcbf4334e364a43094549ea294c3449e1a8ca564fca59ba060625eab25693c35d705)
(k 7 12 0x1de73256ff1ff071fe9b23a5290b4ae4297859a4652c85370d25217d66f51469091f1fc7a8a53d642979c49391b3ad037e97c81bbe1a8923a15d362ae0e3f44ad43829fa738f82cdff2b2522cdfe9b41e4a4ad07093ace5675a076128b1f28a15c7596661aca6e1a1fb2916e778be26cc225617e8685d350d3f65244d647ec85ea95))))
(br 124
(br 98
(k 7 11 0x559ff1d12f4192f2dd4f191071338fa5683bfe3a22e83c945b8cd4bd3a2dc24d6f337fc76c2710d39289d24d238b82dd564ecbc97b36334125e2db417ea3e8389d1fa75a4683d064a516321944bd4f1911f3fe7a3fe963ac7fa2f3397d863a45d1f0f30766a0497a4a7e89d2ac8e9da7ea4a818b9230933889348cbe9d0beab838fb0a5db65e7ecac4952624df66996d4f64699c1dff21)
(k 7 13 0x83ac32f13b212422745153b2138c64243194e869c85fe89083a133da089d51cb741c51d332672383bfe42f51454e88108383c843ac714853b19448ff4ad1f16e69a124267b2f1560518e91f0fe38c8e5b517f90216eff2ac559337fb4e43074a891a32b714748cff90c1deacd22e8296e4ce327e8f50fe7ec249799a9d23e24b333f612ff389410fb556132914a6690311f53cce133d2a23c9571949502ad))
(br 144
(br 106
(k 6 9 0x3f4cd19a7ec1c51e1642dff251077589b91c344b9664ce0e1c48fa66fd435d6436461c43f565278f646d4e7d195db19)
(k 7 11 0x2470d3d4869eab31fa8690da8a5251c83bfcb79e90d76a547a8ab1bc810be46ddeff7e87ea865f236a196651bbd3a4bc7e9df1b2a32386a2476a0e9188dbb5253e90720e8dc5c8dca483a37472dc8dc8dea41c839fa29e37190a78dbd512bd2163bc778ed8ccfe3646434dfe778ef4667f1b4490b1f72f0ef4667f1b4b90d23676c6446636f5918ab3fc3d5063892a514660ecd))
(br 160
(k 7 11 0xeb7e93a651052f8ea204714e9f42052332af428d2338b3452d2f3883a9f44394659146a892f7e9043f65e716a91b48c7166c344a61a2cc8fa063fe6647cff116b78dc1e7a1fb0d6a99a950b748d2a4a49d388b75e99af52c28c85f9182dd3a5f83919275d64343d90da5a5f29027c8cb39799a9d38859ccc3dbf448cf64b9fc8287b97bacc2ad)
(br 64
(br 176
(k 7 10 0x1fcb52728696b0321a1fc3f9deb59e9058c869c1440d6b0d17a8283f8beef5acf6b6890fe1decd519433bd6a97076ad52a4be1a4be3217b3340e4b0723e8692f11f518a8cde0a20c5f1c65ed58c91f4bd290795ec2e4aeb)
(k 7 10 0x1290899c92f3f6530d0ad1965238c94226660d544ccceb9793f51c6493a3e949299190720ead12f82877cbd078ea267a2d4eb3f491c1c22672d58686aa5491ab46a9c46515ab59285794e43a0a1da6551b5497a0a43ab63351))
(br 56
(br 168
(k 7 11 0x3fc9da6875d1cb748cff8ec94518ff7d92541e470d12394891bb45a9fb29a592997ab494a4a3fd07998ff19c7f17c4f0eb469849185fa38f52a2b424d2375c947e84f75c665ed50d5448ff8390d24a83bfc4947a8cb54fe2750d3fd46cd)
(k 7 11 0x9d267290eb97bb40df471d6b73fe5e24e97c35258e8afa8669d1cb70adafbfe52435dab510b92a6616683ccc8fa5292bae9620e92a33330de499daeb97b546aa3a7688dc74ed518ed3fc8e9aa7fa2666cd))
(k 6 9 0xa70fd97ace3229d0d4488d20f0d4ab543550744883a54893fb34378eb3d8953341bc936ac14fead)))))))))
(br 120
(br 68
(br 106
(br 90
(k 6 8 0x1114a483a87092da5688d8391d7f89b82cc48389b82cf45745f95b51cd5038b83e9364bd1a3fa8e4701)
(k 7 10 0x4c4a7046ccc849361470946c8e0241d034245f8cd38ccca38ca744cd07989331468b86f99c0e3248c3f87f51c5c4c62a17e979469d9a917a6cce02a51318ba128f907263171bd1f24699c248fa0e81909919fea225f111318bc1447d469990520498a46949ecff09a18a4ccc5fa7a2946f66c0c14f33aac2632ad))
(br 86
(k 7 12 0x2132f28c77aac84909699570522e1bcff336665361255be425e66b4cef7f88da5ed350cef8492f8887f26266b15197c8ef14ed382a043787abbdfe14653d0c8da86f58488ac26220a398c5c1471798a9c9994da1c25f214e7d16a40cd353cc450e3e28d2981a370982a344141be0ad320b035390323e37b4c50e060df05699fc50e3ea38b9174548ba2a8cbe447d1997c4666a5)
(k 7 11 0x10d5294355ad44d4e20d34cce31722d4a1c58a20a8092a8d10e21c9d13b4d4354a715ac1c1294a8a7091f48d9fea7468ef528869363f86777a948e8ff4066a949054d51d4a49223e8ba475123e7fcec18d0e45d2f3fcef3392672434f588a356aa3)))
(br 64
(br 86
(br 124
(k 6 9 0xc74319a9311faa9159e8a1c5e628c82ad6f0992ccc20ea1cc62e8c843a530992c0c1fca37689b494df23)
(k 7 12 0x455a691c3434e1a82cc476a060bf49946ed83849a3645da6ed86841e1a598889ecad1b22f3182ce49e82e96b03929258a87fc96460b5a1c0e632913f48e221471b48dda1aa51c8d31296063b42fdda711372583c644a9034cd2f50d2616a51c6c5a90598c0cf60ef2ecce2a28cd3223030874a8ab2fcce0e3b4334f7170669475150e4b2921e4709))
(br 106
(k 6 11 0x1464b93b251da21cfa4cd230bf38c1d034ec645192e1f4ed5285f89097f172425fcee32712dc8b8909471791a6d3b010f248d0126691cc61295)
(k 7 11 0x10716f0d294263093b5465b9070ed98c24e288888c245196f293b64a9512a2028d2547183880a1a206979289583a3452bbd464044f60640e6224a9eca64683a556eb50953351a4ad562740be9d255a6ab08d578f94e9c60e0ab979114959a8d25229df2951034043499b074666a2adf23fd0394a756ec5)))
(br 86
(k 7 12 0x1331746291b3fda6ed047df2a73b52a40c145f33345adc2cd2b40d23b683f9ee8625cab222379da878c89522d6ed5246818b32490712e83b4c82a530348c3fc84a4b0394ace8a48cd320669c14ac8d382a5cfe22c7ca9cb399881a5cb31f44b9033d9f2a751a341fd334593340d4e11f829fc9d92a45cccc21193ec8c3fb4c3e8de5392a29d0e25e4f1fd17338a92323691cc420a7f69c344dc65daa5)
(k 7 11 0x2dd3d0439f46f4d883a556f2511a48ca19bd365bc0499a46474ed1bce25645b28cfb1910726c8191f7ca9d6e48c92c1c233076a8955bccd3acd13a468f923683bb49d2067690748d037ca356ec50ed5b9333b60e8685b98483bb52a22e768ed454fb1922a8fa2e45d4d918a29f4ed8cc05aaa5))))
(br 124
(br 64
(br 86
(br 146
(k 5 8 0x1034cc38d4c40dfeb0cec629da4993b171179890348e132910932a1c21c49afc7fa8e72ab)
(br 83
(k 5 7 0x4163f4328c8b91922f3127b093194733232222a1cc62f03)
(k 7 12 0x15322e919098fd04668bfaac44a99ff310ed4cd4a4cc21e62ed23e83c25265f232aa91917e51c5c8752851cccfb10747d47558488ad8484d559a5447ea6645ddb5559451a5e7eca4519757ebfe6228c4650776cec50531a9c5c28e82444fd426a687b69c48f907818aaa36662872903fa2523a8cf5317d91504d8ff433f67a98c5d112230748dda95)))
(k 7 10 0x28c45e627d848e6309246fb5b92124299a8b318385b984ed88a544bd4e1fe855588d0938b90e9d1a61da9599aae0e2548712a52c4aa165e4cc44cadfeab7e84d9f653a549d19a29d2a23345474cd4eca49582f92b071254e92a1cd4eff998b0d3d397daad6ec5))
(k 7 10 0x13153af4a32b43ed46628a50a798bf57a45447d1b090a2528a5c7d1b3156bfc2fcb08eecd38901519fa41d4a267010e23dc84909218cbf57a9d1fa12b2122efd267116285f94f170a795845bfd2f99c455aab))
(br 106
(br 90
(k 7 10 0x49c4094a204a551c5c23eb343a0b0b0bf938bf222a394c0c22efd42d0e5381fe7643c7d1752888cbd560fd4d50e31c7c98a225295b9ac5d47330a53c8a511a9b5f8a50fe7b17e99a52525339da354723)
(br 94
(k 5 7 0x7f08d4e956267353f54f2f1565646f3fd1a2046f8ca1c9391549df705)
(k 7 11 0x119236675910328e2e19ca37d8ab236666910e8294621d367d10e5fa5e42dfa041afd1b235187121c555358b90e8108728cbf2783f1bd66359028d99c243f69e17e831062d33d819fc81bf4a38b881a7f232471507f28e7a7ec6445c5df60df190fe85974518f29e9f40fca38c8a738a7441e32fd06fa88671fc4d4c2879da3666a5)))
(br 94
(k 7 11 0x1a63fc5d090d33591782a144ce5e7121682a5e40d338bdbca1a6669aac84a664ccb538bfc8ca2e2ce3e29c7314a1a717ac82ed0c7b28699c1e6a9d2ac4d63e426168b85299df628699cd60e81908a70d2236129d0baab0b54653a55a965efd)
(k 7 10 0x45e6a45d054a6728d067778e245d354144d666812ae72a51fe558ab52869a74ab408a52acff82c1c2049d2ac8f89299ca51a1465122f591219da2e4384ceb31751a04ab52bf497a0e1fe9b338a73d87a9035127e47d2f75a06999254621ca34354a20b3528d5711)))))))))))
(br 105
(br 91
(br 88
(br 117
(k 7 12 0x10f2228aa84b90935689929d730521e534952e407fa6a56373d07f1e4c6ad848954a493ae60b312221cd1b84846e127f569094a824e662827f4cc848dc25730716a4a54e445da15b1b48e130d0634a90f538509668d2982529da9e9a1fc73a1c3c1d8af278734fc2c2434d4cc8cca2043fa5491a4e859e9210855ccb60f01)
(br 133
(br 131
(k 6 7 0x9139ae4889214b6027525a6685d276828889ece44e93d39c840e74d5ccb6029910d53d7247e020cd90ae5a305)
(k 7 11 0x21f254349293213e49c9652ff04f9d5a24f45cd34a6d1c235324a9aca3012524251b2741a2839dbfc274ad255ff29928255db2186c544e61a12a24e9cc3506ed908d18890d344b982a94428853790f244e6065489cd3e435112670142440532b90d14263e869114a5099293343e028d1728092915a5ca664a913b8b940476c347724a4852986972651274291a2e64a86b4506b3))
(br 141
(k 7 10 0xee56cc49e9155690915a9ea9ca6852a0e76ed86bc44262a4a662584ad14e4a93741cf53e1cc7720c3c67a94a2a7f9fc0c3462a4a49e89594c8c509294252b159289e9da68a0c4695b2998bfca4a125c93f18c424b69f5689513e4ac54a5688952e48a94aa79589e9da68a961b0509d5c942264a1109a6a54c62749913284a54d60eeb951925424d127f411a284932ff13268c150707)
(br 149
(k 7 10 0x8a90d8884a9a31504898d4e15ed1499b453ace53031a2868ad25448a9c4a922b313168a4e5247c99242a70ad4a90749b45730507f27a8124a82a752a0ff2529ced073539db4d21e995080e74792c1c2154e19a96a7a6b4cc3d72f9)
(br 157
(k 7 10 0x8fa530d202878837fa073120a1e31f86a944c54d4e427dfe81c948689f7fb45071507746882a031f2030f42886a1e851e4769a2a341acc2524a89568c55fe1a315819291a2ff1e268a5229cd15cc7e0a47c8f90394c94b523e4a606a712a2a5e2ed01fd06ff4f92946b461a1dc68a549197c4354e27c9568c542752513aed3b85ca167a1fe5ca14435528d68ace025b)
(k 7 11 0xf91114cbfc8f8b387a2b0111140480bc5330704991b259496a23493254ff68878c1c43d2d42a4e3fe7278c0533231238690d26292a9a48d4d3b9671f848849215cd360a20b310db0d28dfe13249b4449ab457a560f4b))))))
(br 128
(br 130
(k 7 10 0x23e93a0e9121675a6443d2775a0e2522564eeb4cad49696647cf623f4d9da16d10a324cfa47d274e90f47da24852712653c3d5614d689ec429324e94eb39d829c9996d0c4ca3290c1c275332775893bac90a3f072ce16b9)
(br 144
(k 6 8 0x1f4fd14d3aca442d663f49cd35d69909d49dd6f912a2cd074cb444c93176ad415727488812e53a4ec839670b0feeb4c83acfea10b38587f75a649e0ff41c7face164e52775a64d6bd)
(br 81
(k 7 10 0x83a653925214e857c91f25a78a732307783aac25a949761e4653991bad32b9276949668a876d6e3e11b4d264ab8385c92a469393c5326b91b442cdfe266ff43d5603ac3e7ab39d9231da409293ac3dd6a9)
(k 7 11 0x1254eae4b529a43dd655be424eeb5496aed1072cd1642d0f1047d55a645e87ca4c5ea75723fd073e42e44e666ff59c2c1fca6c3d7223c7f5e9075ac8d326b093918f920e91a6493bb67a4a4838eb41cd6990f675bb56a246759d4929fa610b3859d66f27a968baa6a4692be4358eb1d66b428eb3fa657241c96a4646d34498af358f140cf7293b5a295))))
(br 118
(br 104
(br 133
(k 6 10 0x143211e5391425252a33553151194c88b116233394c9ae424a89f3fcab66a0aa51323fc7fa649190a0ab3)
(k 7 9 0x4bc54cec23cf251853d65221aca3528a354c6c454b3296562330d3c42455a50d2b291662ce5278a663e4643c922ad0f2952649589f8ca9637050a58ea2a2a435d2e1a43c989662862b334ee4a2675b105458f63fcec1b435a951627cf74b8f8489ec94a544c9290d250cf34d3da2b251423c9294acc636ff))
(br 84
(k 6 8 0x4f484a2295a8484ab459a3675a224ed1b78c34285d64ed2b14b1b3ae5e14e41c6d463e4eb1d6858eb8d9c59b19)
(k 7 12 0x84a5418e36558aca13338a9452764fe867f3d9054641fe370d52ab405d3d967291198dc35055690d2f45590d236a1cc4f64bc42c6dd659ab61219b197ca44788cd9284bd0542dd6294f922297a0a85bace2cd8c8eb1d647d2b82c44f156a6495a16789f25350b22b1b296559d62f637318483d9562ad1b42d7a7928e32a1)))
(br 83
(br 124
(k 6 8 0x334b91733d1d72915650dd7193d44bc989033d5486b4c5152633d12a1fd732966cac1325cb350527a668b982c3e5703)
(br 117
(k 6 9 0x1314a572fd4142e4a19ec24252b97e8b982cfc4f92948482c669f0b15227a94ae60a1025092954cf6130f)
(br 82
(k 6 10 0xd6ad3d5331108555a761e66290a0609e7f262852429d82ae442d3221acd8188fa64858aba14918dc644f50ab982b44819114163ef1)
(br 138
(k 6 8 0xf2632ad031b2844088108f289e60a0a30511b82c24424ea40ca52a47542d121e444a32230f7a81d52a51c6de2a9)
(k 7 12 0x1ea3355a50c449092940a06b911146e524a49ec6c94a22a6a371f829050b649ca606d110d4163613294c6e06f11422372913d4a637096895215a46a1b1b7888fa3a94ae5fa0d14a88d66ca60615af10b54a60629b4b8fb44b982cc48790f42d117a9e22124a61e4861681a644e8f14290b47d23055c90d1330f42cf140c428428e72b10b1f4cc15a2b3)))))
(br 78
(br 120
(k 6 9 0x1293e423a7cc95fe2ae0f330f94a93354848c155a41d055c9bc8382463f0556883ccd528b2327a9074155a23e829ad7299)
(k 7 11 0x97941282716691d2f54319141529033a97a42d3223e42d22991d64fe3f4182933294bd06b7fa0e24c6b1feb385a6455e3295a0e3aca52ce9e2ce3f059087f9fa75c940eeeb829bc919664649396695c15d69994ae41c6327a8919292b25e0b29395a65255c854bd4a14962a19b0f22b2524292c1c19a715ea56758a155c6666f9))
(br 73
(br 104
(k 7 11 0x66c45091530d21283bc429b1d26696ff1722129514d84ab4992e6962e657051ea4c61256e0a2675b27e2e49598d2dfe27f0d52c254db2b8190d40c47d43496124961b4b4ae472914b4163e1328689594bd4534ea2a65249532ff9192117252e430583c2c2ad090752acf251a84a98e866bfc56aae2208166ab442dea3d6562970992a56524252921294ab60b15)
(k 7 10 0x7ac2424a77246f584bc4911193e9114a4889d70b7a891bc4f94aa6450866c4422d0940ca4454a1c7e130578875c251113d445fe78c7c42e47294cab4889fe255f2222cd255161c45d28ccd2b47c9234c4f93ae5295848839d67c9e295216839d6ad4caa47e8789d63a4c899828909d6ab1079094d849d4838cd75a644ae0e484eb4c8eb84c16163f4f912a56c943b88156c248592b7c8cd4ad1975a6652b9))
(br 133
(br 58
(k 7 10 0xbd088bd51966a6492a7a4a9252f642a11421d741212f5107196692aa91224a932132cd133058c8cd29aa79072cd330514f83a4aeb909231324aacc2f64aeb84ae4a088ca94991e67a244a1294a5a6642504819522926da5a431d206455eb294a8a514b1110912b297ad349ac1d9a232a4a94958b98fd3495c1e0ad1)
(k 7 9 0x2b46695a7588c9ea3fd5acd88a644a8732f642a10ad48884c152a2f5424841860b4152890a9490c1c8cbad32b90cd4e54a1a48d1392e54a51a6a523342e85d1ae733d07f9733966c1d3223ea523f4d11b2e68e95c1e0ad1))
(k 6 9 0x4aa0a2048d29441d2b59414f2f10849e57aa119a82884c1484ca52a2731d5089f0a29dce482c654ad1))))))))
(br 92
(br 76
(br 85
(br 128
(k 6 8 0xff07c9f5262168f16675c3cba4fcb33e4977fc949ea9a28cb108fa69764a534a3a677d097a68fa939084797499a16ff0afa392e43e0a9396c1c51d0745e4227f1743e52fd)
(k 7 13 0x971fa66be4eb0634b8b33e49712f7c844e5ef93f50f9ea14d63f4cd236978fd77a1f3d39a9c46d2182a1214790c1c12eef41e7a92c24ba1df091f30f07357c1d2644c671218da0e2827ca164a777fac425e4220e4bc85fa25c3d9254bc85fe43c66a0e7ea049ba4a4852eff7cb14929097e883a04a50fd40a44929053f50252a5d1e12b3987349c1d5e13c429dc8392192a5dff0b))
(br 117
(br 128
(k 6 10 0x27f230933ea9b1f0935786f2b25d24e421612e8a59dd271f15e4b8fe21e84d349d3bc8d472514d9c94724e5a1272d07749c94b1a0849c3ca39272182c1c08124a9351ca63e23e2bc8fa7c8616fd)
(k 7 12 0x4ba2e24e9b1f0d14952f47049db56247c931758b411254b492d052e4b42ed055f0b12128e83190859232513a49947199484bb143169b1f23e25e0f0b4a642fd0599be2631632147197e9170b09753a62c4e4af90a715a1de9a938f9412423ad361655449c965220e6d1234b95eb6af4ad58c2490a0e89857c1d198591b12b5889d336c3131fa66c665305))
(br 133
(br 131
(k 6 10 0x3fc20a9da49bc494a0cb6025641e94a498a10faacb36734f07d09e9d175ff4190a5c215393344860a669d4b13187f2d44068f2d3f419b05a3ab2a0c84e64992d48505334f6af)
(k 7 10 0x11912b226959fd2f05023cd63dc0e46175230ba1769a55e47010b18482ed054d90bfd2e48c918bb0106b3b89d3d92eff59c945282c61290bfc3360b1f4bc6c47d254b8ff599258492b2947facc55e5692a5e4225c479263d91f4bd3437ace02fd))
(br 61
(br 128
(k 6 9 0x11f7f86591a745194d379fe52c9528d262d50f21c952faa68eaa391c9444e5a9187fa8c91893928a38fd069614682c7d2510f51c8eb70711747c87d6e5245c51c7e76fd)
(k 7 12 0xcb052968da0a7c9bd230a21449e495234b966ff20642525ada4c3c5217f9fa828d13c44ee4242bf47888293cf1528f19185a8a24f7fa7546242fd1fe3f482d2cde9d598849faa31df051fe8292545c3bc25217ed2d271f1257c846e832183919485fac5))
(br 53
(br 141
(k 5 7 0x3349d2c4476067e8fd27b0552a9c7798a3f4ef9489fc0cfd18a58bfe4a23f0518a8fbfd9a97)
(br 149
(k 6 9 0x49ca494c8e4b03087acc90a5e5f050899636b2e8b19192644d1710b0f97be4949f209749ca487a2ef9a889747c4ba4e42fd)
(k 7 10 0x10523e91c2491c0447478cf5f2584f12c45192ed18291312f1f84cbc80a3efd101253030f189be4ba499fe3e4144f158c2462963030a3a79a29ec0647250a37f91347d238491382893808224b325e0a29cb30669784c7e5e0448cd2e12e335389749c7c24e2f017e8b31264a48f91c0c94a42fd12e5991f12f4f91c04578de3c4c515eb1406461947749be64b4b)))
(k 7 10 0xfeb1206829fa41e3e20f213f58a20e7f58a5c09790bf4f931a9c81890cbca5828a57e890bf48ba1f2f7c8f148495414829254852eb183a4c414fd47c834e8fd1ff2162903242ff09d9fe8e7fc148fa4a3fe7b09588771fe91ac546242fd224408fd2e9053f4de23c811fb5931a5c7e91f82a954f1b))))))
(br 88
(br 81
(br 104
(k 6 8 0x243070853351246d2e2b431a2e8575c244952e52d394e94b123a6bac8f92347e733b42c049da364ed1b42847e76975691b224a3c1d9b05)
(br 83
(k 6 8 0x11310249a268bd2c9c8751b60243df33b1172031f9cbac12f3d2b4eb84935435e20b631a243abae0b1b)
(br 132
(k 7 11 0x45d1f758878da149289e13c559dd0a15647d1b758f93ae2e859e97448de22474d1d68dd050b0d10a1ad4747d2e49477d35e20fe850ffa38fe9712555a36f1299b4838a5c1448d17a6bc512226ab25231c6d2e1fc31a2f1f75ab48fa4692a9622e851f283a044ce1e7755889063449dc4a5de2063e9711799a1e36cd)
(k 5 8 0x4048dc1c435568dbfc41636404f91f26b1f333558839fdd641c8fc14f126283a7a92be48b17))))
(br 86
(k 7 10 0x47e1a82bc49493b535e3251fe7588d9fe0ad10cea5a5e28e638d8938589323e6375c24989d61e246e0a6f25e425053c63663449052168d98d2e21526a712220e81215261a3051a294c350b063979fe49d1b77c252eab)
(k 7 11 0x11f789d70d41440cff78c94d1286b493529b3d5a4da4886375c24434ff788973ae12ab0ef9e9a28283fc14acc35e21d74784a9c5293a1069d57882a752620ad1066b460b1b24b0b10d68a12eb4b91b42c689098da166d216911a24d612eb0e645c9ec152625a8bc0616435010938bc25d6af23e9984ccdf01858879bdd6b31f22bc3bbfd0f92a2e3fc8babd0f84aad0b07)))
(br 94
(k 7 11 0x274284f6c58395b412020da7b6290123c7ea0e41d01379ed3b2515a24a8f3f4308f6ad859073f603091fa3f58a106505173dc1e161253d9fac54b87d109494f635c0420b073ec2d1e20e7b1413d9844146b8ba562027b839bd3aaf122294974487b2026f4e84b94a891073d9014ccde9d7eacc8393320f17425121ac438852128f44c1c84a2e35bf6023f41fa8592a5c3e5013ea3d8aab)
(br 82
(br 133
(k 5 7 0x688539a3058cc6c8ea0a44c9cc163213b39071a0a5e43070b53d84f47847ad49d1fe7253d2efd)
(k 7 13 0x45e3252e4241c83c5de268a8c86a068289d90f033c5054290d3c4989a3055693146d172ba9c855a372f42c642844790a818c91910553656215569dc3c21e769aa9b1b98a433d7ea9c3d89d7e81fd213ae0f4120e41e0ad14b878c1416e0aad242205314860afd538a093925e42414751133b789f4276fd2972144ad478875c5e0e04fa4a424ede28982b45471f))
(br 85
(br 124
(k 6 8 0x1fe51c944b50a0c242cccda4cd21215253e89724a8f0cd9fa1e33440a1e668562c1c13d8788bcf5028553840a158afd)
(br 130
(k 6 8 0xfd2b4d10ba4090a205fa1e48156a9c21a8f8d9fa29e5a94b68a3e0f0b22e22e9e9749ca7e17e2e909f434487a4cba53c4891eb53acb60f01)
(k 7 11 0x42c19b0b2ec1c13d2ec2e0f1942427a8507524e7a5d83c0498a428590720f1780bf47f8eb928eb4054606d84cf4cd13986a02a32b4478933ae2e2249384823d5e8910f47b156a10f25ceb3c8eb5aa3d4efd40ca4838fd41d2623c4bbf54e2149896a42a4aff0b59885396b3125d02fd1472066290c1d8b1d)))
(br 130
(k 6 9 0x10b1f5173443452b10b1785abc5788f3e440a154efd23e41c344ef1f45e9645dd6a322e87845cf74b09797a0f2b8f88fb4447d033dc2450cfd8fd2c2454e68cae524e54d3ac68c1e16ad)
(k 7 10 0x1464f4bb0722e217178cab44390141ceb8bbf44e9094047fd2ceb518a1c0c3da970942d5a424a30c2ad29dfb290789d646988a5c3477c24ff5188c9ec9592185a5c25e3e95a624ae32817e94b12195b150b83c7417495a555e4e9191fe8bc954614f0312987cac3ae324be57177e91724a3aa2f4b10e27a5d8bcae0ef9)))))))
(br 94
(br 128
(br 126
(k 7 10 0x994f91e2248194c2c26cf644a0f172768389b112ab87844a7c4ed12ab8bd642244c9124f4f83b4f69d5989d4b8a59ec27e96898b88912e81137532ae0e166732849915e5589f29e84a3e9651ce68924a768814a53284a5e1721)
(br 131
(br 85
(k 6 8 0x891225d22a98a429ca04588d650c3b90f3310f5387845ccd257fa14267135490f4c53908b89ccd214088b22690c2490ad45485d428879ff1345ccd128f)
(k 7 12 0x42c8b07f38a6c24690d4d362d49990b90a055e8f06b04b3b8deb39986f22c8f2b2449227b9a88713685ac64a125485335924a90bd490a0691b08b31053790a48d254851e9ba9a74266164581bc874cccc276724284596a4ba9b2d485394cc2d6623e2d6434b16290c8d36ff))
(k 6 10 0x42c559aca5956872163fced43a84208b5478b50ed3d9d69f2cc7fa5d0e3ac8f2167595e4b9669d12eff9087fa5cb3077599ac598359cd0336a6d6299)))
(br 88
(k 7 11 0x2dbbd3720d3f3d4948484bc2636236ff23646e7b095087fc84f96285096625cb37fc847fc24578b33591742536f992a644953646c4dbfd321333d2861249449536ff24aab7cc1c4d92e2660a0494b71b4291b3acfe9f03fc96367582cd0b929adfe970919dc814891b4dcef0da32c94fe9b11a4f898a4a9f4292213f133bc93a5e5f07936923254baae12ad)
(br 124
(k 7 11 0x1338c9ea267197e855c660e0d62be66242af2ce8e7122681a669111ea192a74508448d6af2ce3223313226a10af26c6b8b88ca447fac3210fea189a664a4c525122389424be1f197ebb47f9da21f311257f92176a85fa136a9136a11257faae0e20d250ff50c4c9b24289a7d32c5)
(br 132
(br 118
(k 7 10 0x489232cd331913d4c51e46532237317ea2412e651d6c20e67b0fe4dcaf31a6820d2f3d0eb4bcbd3246d1f11f4652f2f047ccf31a590b46d2f217ea8426e993082327b9ba64ab26d024647926277c143c9318cc4d2246c8da5c98aac478795583c8fe9f8dc4d42ad)
(k 7 10 0x2b48f0998c866a65ea44c915687fc947aa4a90bf45687fa6490a268f4b9fd430b0ff5088ca04eb0ff47a860e075c4eb2a15683ad32a12b4949feb30f61ec3d926369f20a838cd414ef27a98d4e369b8f8a115a419564dc7ad6c834fc6c3fe927abf61689))
(k 6 9 0x13292a16f524a44d8a494cd85c0c8ac1c4be3e4858afd08f9099a484cd8d8970a088798c6d2f2f7ebb44c91b8591b81a0ea9)))))
(br 98
(br 88
(br 86
(k 7 10 0x4bbfca484f92f1b2ae731509726cf21264b8feeb9cc345589f29c4354e68a4a97818ab26c977fca43f8995384cc1c6d4d894c3468932ff4b88555c4425d224ecfe41c4ecfe979c84ba465220e9b0c694886d1556973c845e369f2ad12f1)
(br 76
(k 7 10 0x12f1f8d923236977f8971134952e5d3360f211363bd562371f12d8dc0c92a5a4959aff4b885bfc9b0eeab83c4442c90aad2e7590b3fc7fa6cab83c041fe55bb4aa1aceb0f29b111398559ac9b2a89732bb444c55c1d2e8da2811aab95c4455c1d9af9)
(k 7 12 0x8da69cc86a4c3e64a1fe6b10da0bada29710d98a724b90d3fd3e21a5308986bb4971257faac22ea6d661aa77883fdf3253441d693869e2af24a13599a4af930aae0e24c1cd4221ad149cac44a0f0b11711744bb43be9ad18da7c769f29722e54809236bc69a9899b2b7ca9c92925998f930889a1ef922677a1e8976889a1ef953aae2285)))
(br 76
(br 85
(br 124
(k 6 11 0xa743d1308f8ea1e908cd99c1c5393e87a0efd12f4847ea54cd87a4c27e2e8993d87bb49084fa162629d1366c44899338893344e3a3f43c90b33928934ce42ff)
(k 7 10 0x1d63adea25eeb7ea0f19044bb49292547bae1644c4bc744bc944492544d2f217f823e8e49c8447a1f1d07325ccd90bfe0ed116a536427e92144d2e0ed92c2d1343dd612da0a3c90bfe0f011ea83907256539de42e4a9790885898ff3d4495137fa5c89c1d9b11))
(br 83
(k 6 9 0xfd206406266b24266a0612131c45fb1b07ec851e242638fc2c9ca4226e9dc6e321a290c6dea7e90f0e627c2c27a3efd80bac3f92e4990f3991321e43e5f2b3587f40d0f4d9d6f9)
(k 7 11 0x3e475a0e9b09383a2220f1f459118588c90b88b352241c89c64f9405d697097949233ac85bb485a0f251033ad373744e321fe6b11646c92bfd2f13085a36f53fcf68388dbfd2ecd88ab48892d809131fa76c04f644488a468394148d2975c0536b5)))
(br 85
(br 124
(k 7 11 0xed899fea10898992f48420552cd14e2a48999c4d1e266871395348999c4c89b350b1128615e813fe961259f9b50f4288b14325478449026122c7f9e43eaa44453940b34234cd2742550287308fa45a16670720e21632267074a8889fe42ccced10b174493329c9326690c4492bfc9ea9690bb542fd)
(br 104
(k 7 10 0x274cd13a205421e52b1d0ada272f9ca34469392423fcdacd5091321645c8489ad513110ef2e90b4090d76844d25310f235bbdfe2846923a26dda7992897a969292b1d092476b692a0335838a90a97f9eb2f1373bd1321152cd88a3c8c88a99aff3c65246a2224a5150f11eeb869e5daad)
(k 7 12 0x40bf63a262fd7687ebb60222480a0e7690745889113334e50b1310b3d8fd42a1c495fe76b3622a1047cd501838ef1333b444ad51e8716a3b50742c4c3d507999dacd88aa41353ea4a42bfe36252815684489997d0140cd60e11e2a489215ff1b1fe3fe26ad769132b48990e2670766a8443a26a92422668589a2622f1)))
(br 79
(k 7 13 0xf92d4789156896a2528112944bb4789a22271976a15531b03eaa63623286a6ea9858693d8a942885abcb59090b1a253c6c7c876aa6321f494bb5128f0ed449a23456a7b898204f13da8450a9c8a9f2a966c449490e3b511508a77cbf445d0b3fc1748145aa622216ed07b88a52ff688810f711236ed78878ca4688695088b9f499a2e8154c459aad)
(br 73
(k 7 11 0x3e47c887335e2851a2509f23ac87be4f28f08f25241e2e817c87aa564ae4266c447ca4a297212562f07788690f590c443a885408ba4ac1da2af25626c8f4387ccad9a1e4871f29583aa4889a21b47b22de222e94a0476a2440824bb5073fe5ed13584550d3bda3291023488154c459aad)
(k 7 9 0x838894bd1388b443ae7278a22205f211d689e4959d6f947a9c78a527c8f124a99a2ef983878912858f195c4c4e542cd88abc3d9164d90d22711048c4d2f29688a71225790d53cbc4a4ed3d9155387f0d6914bc4de2ad))))))
(br 90
(br 88
(br 81
(k 7 11 0x98aae2289087a3e8980bac44877a24ce41d294050e1314488d68c241ad130d20284c9421a6b4490f0727d2c8094a0ee9b838811a286891cfe0287758ab20a8485b1acab80a34559feed1013bcd645d1f7591f3fe770d1117fa0a0d64f0b635a06020d7311fe779a61a3d44ce468843bae0244419d1a0cf1b76c2447c8bbbc55bfe7288c0426cce41c83c3cff222ef4391b2b6ab3bc3512a9)
(k 6 9 0x12b05a3a167320a4168e276029b0a18d901758839cc83a8442ce689578772023ba25564849ec251104ac267b070737f92981a0f2522244856607259192349d1f7596b242ab24a90a46ff83c053699))
(br 128
(br 76
(k 7 11 0x45d1f76a248f88f9edfeb30ed8fbac236524e8891fe9b76c8c27ab32e93a11e27a6d4dc8cae93aeb06b468751767a3d53ab394c9476851c7d2110f47eb7294488fbb443eb276ca5664a42cc9f28e531f75bf41b5362b29b91889a4f613d4a123e8792349eb282a6dd6057949567f9dcaca0a9b3d56644c469fb593d5131102ae4afd2469da5891bd5099e95d4b423cab96c4e2209b1edfe42c6155cb60b07)
(br 70
(k 7 13 0x113054d89b3442be268955826aab8990f49e0a8947c444489d23c2ea72ab8982a51eab889311132d22f3982c1c11f59ca69621e8bd648b88ba3e7b19c8f94d2d12fd04265325a59299c8fd11721f297e9518893c40929414b248c48d1f3dd6c35d2c4fe468fbacab2268ba3f3b27ce51214e44ce43e8ab44c4552a3)
(k 7 10 0x7910254a8c4a50245d0b76bf43d8d12c28f899273447982947110ed44a4a2a44ece43c92d44a73058388911210f5191e8994a0445c94c3d12ed7e826cf647a4449ec224f054d9e4a90ea9393624f0526b134789990c54a633551a2622ab)))
(br 104
(k 7 11 0xa526c445052b8814348295d4aa304e54623f3983c854a20f398e9032467fbd6529d14a57956212754f89ca9443bfc52a744e61a4eabc57aae0e44507075aacea2ad1b254795b0b08d8889ea531b10394c466211b0b2522067b1b445d642d0341444c454a1d709222f514b94c1546263053ad5aa7)
(br 132
(k 7 12 0x9b0ffa58569faa59d7293fd662547fcf536990f52b53213d5095a7b4f89909992a7aa13a8444ff59a6489aad130b11346c4f4f585bad1e56956088a24eb478893ad5aa946a9c1ed5a434e624f11296fd2b542224435d62ad12a30a723dd65993ead54890cdc93847c4d37136efa4a84598b3778eb224b389ab450890c4cef448a159cf532ed)
(k 6 10 0x3d5324d81eceb7aa64a9518a4a4b210509d486a25ff138588f294818439468d7aaa54e112225470d1464f905217134cab49891385a85db11)))))
(br 102
(br 88
(br 86
(br 132
(k 6 11 0x16c98a866d428fe9f0da41d0aa30da1b50748cfe9b0be24b234c4da9308296e360c71b538a1252f1415468921a7f89b46de2262851e50b5588da14895189b42cfe97)
(k 7 10 0x3f8ff3cd247fce49cc344c87f1e693051234d89f29e0646c9328c2062aab7f8971de9912e1b502d10f2a782ca44d85f559292641e6524ca9c9f8189cc5ca4a52d10573ca9c4d87955a660a2649328c428f24cd253baadff11099838a4a831f828990a73cd262248d170f24bd1744a9e1a0974cc441369983d364a4f47fc944d947230f29722e53a2652f1))
(br 81
(br 104
(k 6 9 0x9b840d2d5b949594d44553d55652818dc24869358aa23070ab89894cecab978ab838899095245b8fa250d0ee41a7e3705)
(k 7 11 0xff04cc1e427c897cdca5ca4ff0a23b445ddb4d32c6e121db1323e536370941de241509213374a422e97bb6131b98a24948812a491ca4898b89b2723c65e4e652898484a5de5d24c8d9d71153c348b8ed265fe3fe2248c2229945e4b077888fbc44c91f27b0f1daefa6a2f1b10e3baae12a1))
(br 76
(k 7 9 0x12325d0720e252f14244bc86368920e23655bfc7fc1e42236972364dc8d07848ff1fe973ad072564d92e26cab83c9622a124212eff92892c0cff24a973ae2225c55cbc539124852f1b828ff2bc485253baae0ed1)
(k 6 10 0x10d234a11a29d082c6c6b3ada29726286a1292a6c8489ca9d0986827cab92a73110978d90755c254204c4daa704b2ae5ba6a7e131b449594e50729a3fe723aca725cf31102d85b99a7c978dc25a285))))
(br 76
(k 6 11 0x232f90d6424f13e67aa701b64a9b12ea768849be52a24a7793a7b56889ce52f44ca44f489346264bc55a6f118ca4aed1ea25c68c8c68bb64a1254dddad11db190d64b9373dbd6224460f0b)
(k 7 10 0x9510f41d3af51024ea7283a242b456a26522268976bc44088aa17094694a26f1529e2249489a16425368cc45daa114e7690b8382530949a055aa915251a221df29253112170556876a8444a8c42e0aad4f883a7488bb5561130522a85ab440e2a859db1122a85c1d4ad1)))
(br 86
(k 6 10 0x94c0cff252f11321227b9794608d1ee52ff0246524cc95fef1898469332f23e8a95e0aed21a8291f1b5fe2acff3aca310f4cdfe79468ff2b2790eb869ff3921a7fc250ab1)
(br 76
(br 78
(k 6 11 0x91c04a2a42879d63ae863d90142d0f11342cba9f242ff4885650a6b0d67b57c948ea520df1d7fcbc8c838906b6d04a592e13d16a8d36422447a9234121699d664a0ff90c2e3b07)
(br 118
(k 6 10 0xa2cb5338992128c7324af18f8ab87c0495a5f051570b11647529898751ac912142af1335a5e4aff)
(k 7 11 0x1ff114148291388890bfd111217fc1ceb0b0ff4160e4e62247d2512378c1c514e655c44415113e911369254e51aff35879484559ff072661f68a82c44eb0120242c818ab808f540e525d252789be4a12ea5957059792b252eb42cab88a9c8890f81885894c45d67321eab8086f06d55c460a22243e4a8d2225664a9e9b5feb1)))
(k 7 12 0x7f9528d22643a0a7fa943ace642c85d5c9fbae1a10f0b7fac47690b3b54a7b2024e9012751a1ff4923e85a0a7f88fc15e255a24388f69d52875a5c1be9a9d0a54ad0b23eeb868eb4ea15630710110d87a9ced2024050d43e529d46882c7c8fbc4979e2ed20e9d5291f20a40488c151b292029d2464953620a1f9ae96416764450775c3562a3)))))))))
(br 117
(br 92
(br 73
(br 130
(br 133
(k 5 7 0x84a2f390a7b56430d13d53d8301057d3e731922e45e5a13986d0452d4f57c5e4307)
(k 7 13 0x41c90adc6a87f5b9214cc9c8ba124acfd2271953cf421a7d92266b54c19389919ac121a66b56321aa66a1b0f1327dc9c7dcbc3e99aab95d3365e9ccad6e232fb0b790cadfb292262267d83897c3d6e44c899f72f8c84c9f6b7132c193c0428e2e938a349c425471997880c4d0f2ba4d4e6167532c3639cc660e4bd0f21f2b233275b897a4e2449795c65faed))
(br 148
(br 126
(k 7 12 0x10945d1925a2049732c848c81ed3e7d25e994b8b327d2245d2f4ac3d25c40c0d5e1325b9949ec653a6b1da11f4b93aed92848b556e7916e1e489ab89f274f62bc8194479958ed2a4af32a54466062a30d464a5c962e224489dc4f9943b9f3630ee32d6e3ea3)
(br 106
(k 5 8 0x28d2d8c92b49d3f86beca69137683caa491ade1b09060b363219a38d04aba44b115e51b461b03)
(br 96
(k 7 11 0x2164be327506b3a889d5d2b2d1197d8aba54344e65494d4f65e27a8cacc9fab9d60243d1718a93953134b453a2f3d13d97c65f25d1662054e40462a6a8cbe50357935465467d1464f93222f1f13f1313e97c65f2cd)
(k 7 13 0x2325d1f440d8a85a5430a064fa74cd1578c92a66913404c50599752e5793a66c665e990ca9c90f425395483349d2889d32c966a11340d3b258ca8c87a1684a061f4812a49ea1a63152b340c81b34a629a9c933011da4ca730d21e81a17253b83b49980a4b0f04fd5c4fd3e030b328051768cd4cd35f30f1622c4a243d5f3cc36560c29d28ccd1537dcbe32b7))))
(br 76
(br 140
(k 6 11 0x1411f276c4c8f8978089d2bc9776cbc4cd39578504fa4ec95393f642274852bc8f89776a02b3979ac91a5e4fd3976a3ea32668fa1642ddacd)
(br 144
(k 7 9 0x1f24be032720e29a6580adc9792f536025349d25ecd7ca0ec516e6aa72535419293304bd344bc34bb41059d2d5e1dcb34bcb60f0b12e5186b23e83a57472a695a5e5a154a3508f920e9589d8f91f80d34cafd)
(k 7 11 0x3f493a170d0fd8f862c5d1392be4a091348d1f9c85b9fa5d03bc3d6e7ea8c2169a95928b316e1fa975997462a162ec4c5b9faa312f31966b116e3f865579829596c0483851ce63e2270b2de463e50b92828d015263e92bf65f09)))
(br 139
(k 7 12 0x41e7a5d10b89a7a84ab49ea8ccd0cafd10790851c1e32485faa512f8493125a4e9414d67b210ad9ac260eb118a2bcc59784e982c59288cb1451c7c359212e9473d7ebe4668a912f4e6324e4caaf56854c24336332509f9fcae57a1339518a32a49a98b312720e2659a89154c24488f254c9cd8d4719838518a3a5c948fa7b0913d51c65faed)
(br 85
(k 6 9 0x569aa5bc9c58953070b183cbc99a1a899135192f44c2dc9d528f0ed46458c860e8582c4ed839aa6389abc20ec51f2b780a161ab2d1ab27495db0f)
(br 58
(k 7 11 0x1092120ee38bb632405095bcbc1534d8092b44d1f404978a7a6cf44ce7a97c65f2c111927489a32c1232a37c885adca5a8ddb25242174a38c94d28e6a149575412e9847323238aa444d4b3992f54a8ddb07119153098f90d0a33368319119282a9918a94665f0976921424336661035f9ec6616d5)
(br 49
(k 7 12 0xaf16e5d23ea33344b42de9a9e9760e2dc16e85a0c1e1a1a3072de0241cb714617d2e5bab612b121a8492146497bf497a83098f8a925c49519aba0eaf85b542b64a15a45979fa1f713051bf63f09a6be4588f24a99a254cd1e6ae4c53f23335488b128ccda090728ccd44c51a0286a124ad1f83d042bc791f6a33363247d1384cbc7e9aa83c2ebe146a10ad5887351a4479152953369aed)
(k 7 11 0x28ccd0c123f074bca38ca027ea9480a12b120286a12858ad205011470997847a8d2b2ce0e23eb34adfaed1a27e93925e0216f0120e5bc256242c2b6730d20e86cc44fc7739a723f52f01425da23f0923e3b6570f0773ed09495463ed256092756c4df34d))))))))
(br 81
(br 118
(br 84
(k 6 8 0x4244266b1712f20f4184c6c27e1280c8c91a5e204ab1d66b190631d457558915b863106752827f4fca423280a82575286917463122809d53f1f)
(br 126
(k 6 9 0xa5a764ee330720e13f4b3e5399282649f38ce63317232848ab27c979b50798c6c50919409390cb292532512240be53e4ecf91459dc054a232912128ca8494a5e52d399dc05331f)
(br 91
(k 6 7 0xae3f8732767f92c1c9a839c065a1230d406524064b0f25e8288ca64734e61243c9f0e69c9fe0f1b)
(br 140
(k 7 12 0x63448ca571ac4e54a4f9c48d88323c631fcb31171fd32719c87b20c318ea8f2727f27496aa21fe72716690c46c6b0e27f4f90f46c80ce557350ab264d53991b48d2f4b838a7cab0c63f8e281166544e2999cc2440880ce497529393e4cd2735f236754f9393344b60e8094984cbd331f)
(k 7 10 0x41c87be5052622531fa591b47e73092120ca7dc5e723ee4a45c9dcb525839251f258a0a8499a4167271a19fc3450119ab1449052d4651056692f63408652de7320e82b3435a3e9748840ac4414ca9f5344fa74fe43c8bc250522e839f212e5ac4e1282a7ce335)))))
(br 128
(br 91
(k 6 10 0x4a4ea58c244be528283ac0d5e465214949d20a7f839f49b94f29a4eafe460bf464d68597bec2333f8189d20a8587a9c9789bc660625f214960e06542a065d434a1a5e7387877284359964699)
(k 7 12 0x8916a750758385a9d626ab0ea7d9a2b108148d32504d1529050ba9d0da2e93ab1242408a7504ba91a647d92168a82a5a1844becd11f481a7414e6d9cac47d9a2a59a9fc2ccfa414752065d4e875558538c67d137aec8c91a5a5d275325049925a4ebec2733b3f93ad152c64a685d20e75558a69fc9aa82a69d54aa92520bb1f21a8ca062c6ae974196fa818fca5321f71947d4afd))
(br 88
(k 7 10 0x42422e94a052384ce484a43070f929b098f92d2765225af924294c142831fb589d13b3d23eada38ad91c24ff431a27d9f22b5173ee0a2741b4ad3186d20e9d236ad3fd1c83a362b457cca8531cf6133511b27b0f538318ff297d842cf612b7)
(br 143
(k 7 10 0x1fa9aa047e8224ba40bf612f90d13f9294f9193a917232891d50226b1722e7b0c65462e1f4b59da042429ec5d02a77eb54536127c8504a250c24f93f88148e324a4196425d0ca8c9194a454632f944a05fa992327e89945df2a5)
(k 6 9 0x2268ba048bbf4494fe8d88520a8187adc8c88cbe64a40dfa0a27f28e81bf53224a512070905f99c7f81bec8c90332a656e15e8c8af7e88c9a25d204fe9920640cfe24492a329987add4f29)))))
(br 89
(br 91
(k 6 11 0x1ce0a9d09d4fa5412549d2fa0c0487c2d3a5886b43c4f61e6f53a1443dda4149092b82c3d4e2570f5890520b0b27427a1eed3b84951939c2c414b139c1c4153a58c9d3e91)
(br 106
(k 6 10 0x465092529a8992965efd090a0a6f4c8af4a86f25d130b10a287471133589847e17217e9191063992e4850b0b82a9c49e0a869358490985ac4419294c56a548952c52eed)
(br 96
(k 5 7 0xabc650326b0b14ef916a20d4f050638090515d809763229a5d20a6f858486b301105449bdfa99)
(br 126
(k 7 11 0x10523eed0ba76aac06f388ba834e89d25d124850517482bb522404539742763e809bd0abd1194853a1dc6f29d0aa52424846f9484ecbc4bd3b4493a52c863e20e52c861622441eb252c8447d1235cbe024650b0912029797c7dda99)
(k 7 12 0x10344d1928e9d233010de1d4bb0b216ed1473b612829050ba378ab019381bca596c049d13a5791f4bbb6332f10b5e877152859bd4a0df0b5884153aa513abd083528974153eed1054183469a84a6b1f42c85bb52eb1388a3c8505212ed13a8284895e4bcbd0576c6496a4a416322bca0ab29790c2d3307)))))
(br 85
(br 133
(br 87
(k 6 10 0xb120e24a813b51e998409db254649a8752e88f2149940c8686630853188c85d3b60e6347917354a398b2526a96a4aed3dc4c4e5da2a48289cbb51e11cba612160e225fa084c4cc258bb5aa83)
(k 7 13 0x8d89ac65aa5b9061dc730979089966c641cd6eac84f33462a5e6a335db25a1c3c42a4e4ce2e24aed1628516289c9cc624a6a9fb3520429adc8ca4a93bb49e1da8294c6344d6a12a89bb55220489102c52c4849da92c4c2c66a49502205137698d2e8f06344c734c87320a8912140509505327512183ac4ba3347eca441cab052c5020c65a9528f2b66a41c9aa4a9396a54a3c4665a4b96a66a644bab5da9f))
(br 83
(k 6 12 0x1337e96f2108f66c64414fd27839bf53e2123b4b7828917e9cc4f5293b59a629fa839fc6c6698a27e4f4cc737ec5c2868f62891080a4686735bc3c4f4ed20476c152945d1e4f89923d8b13)
(br 98
(k 6 9 0x4cc7e962850ed7e898bb60e5ba54236fd22690c1e8e971f241ce644c3bc056a083c850197d1d2e992368391b1f276c3c8c94190c1e8619b19418f941e262368bbf501121a0c1e668f)
(br 118
(br 153
(k 6 9 0x7ec6d170b14895241d9a5f2fc6aabc8c9fa44e12334fd2a5198394d4c95a9f23289a2e18cfd5a8b12331322e8c83ac66275d22727488f941d9a19a1ab413cc648c9fa84c6d172366ac4d528f)
(k 7 13 0x24b071352a6b71b25c20b0d9384093c918b94120f5b8da3c5f9195784895257d4ca993d1e3b877a392741c4153e08ca460a66dbd1f1b31d0c20afd4c9476a96e41c4c883933474fc6c2bc3e86731fa2c5224659a19ad554813e86911aaa92ba0c4d55249ca9a3847abc18d1e912a4af13))
(k 7 10 0xbf49cc72510a4d485319530704f4892f2a4a1c9d073187799891264e6b702166a6326aa9838bd26628f097dca44ce43357ea2422612568ad20acd47899c1c99c4c84c6d174284cc1451e0a8098e4eb1)))))
(br 65
(br 79
(br 96
(k 7 11 0x4a63219b2981854cf4cd7c86a94b3d7e8cd4f60aa713552a0a2949ca4e5d3f6421331fa6c045288111953a94da294995341273acd502206a73454b3d2e899295fa668fd20e8ca0245d419e9748cb360b0b)
(br 106
(k 5 8 0xcd19aa709738882d0c82a12504a0d453590c1cfeb1226839234b9135499aed)
(k 7 12 0x1daa92ae42e4e9d0ed4ec943f90147c48d7a669630b3b52e247094152742c66a0b192668592750d0b34476c66261459b254ea640e2a999882bb42760276a64fe17e25d627119a998f83f91258ce4929da415212c532972a47692146532cd85c1c8f89911309859da1fc893b55e1dabf54894929829c44cd43217059392e41499105a1a0ebd30c847697a4cc053afd)))
(br 95
(k 5 8 0x1fa9d121504d14e81fd82d1808fd76a941c60eb1)
(br 87
(k 7 8 0x12a7521620b3d40a9c28691286263f489c64426270b40bb482885a5e423b425e430b20290a760e29daabd0e2485513b5353f9212429cc5e160cb091c468a0a4860e346067f10a9ca1a22f2183c2daab1)
(k 7 11 0x10520afd20a2073b45c5ea2f21415fa2732141440505429059c917466073d60a94859353150b42ac440525224d13f813e77211db0523e949dacd8c9012426524266c658a4951921e4f23692a731724b038593f0ff1711f4fd4f9d93c4a633057ea6446d131211531947c2c19b1985c3ece335059f9051da3f50242d62912a62ed5))))
(br 57
(br 91
(br 78
(k 7 15 0x3e492a56ed091d3612769197c9448088dc1e124d50b42497c05da750388bf4bcc248c65092e8cd2fca2282809225d0fd959447b17e334bf28d4dda50d2f48491404848bf80d34a5a5e5fc94ea1bd0958ca4908772fe121acbf80af4a0866a7e322c65623c94caca0c1c66c64a213f2132a6423693c65da4667a1333f49e5243d278084fc652948616217193f60705)
(br 76
(k 6 10 0x202629194ad4f210ba36ac4809da85c1414e7d829625116221e85c85055399441d0120e3f69f0b9090142e0ac121a4150b8c90b8389ba172914e6290b76c64a2cd)
(k 7 11 0x25681c14669d417e7d335daa90ea3550520a752c50aa10a7548b166875304cd40a7c5e89f6690982890a0aa127cea414549054f9d6024858a0fa3ac144659aa910b6690742e0a9f7690717c26721839956223695d3480a0614d436434f46616750fd8192546d0fa994f85ca48da1681c154e91)))
(br 79
(br 131
(k 6 9 0x414a0a0a9a9d4505321fe0b0112182a743f896a661626a9d38ac48da4a1d4998f94d0ea8ba3c710e29999853d4b3a93c89a5e1650c328b61d465a6b543e92a50a6425d62829c4feed)
(br 106
(k 5 8 0x3451989c249ebf5051433461251e0ab121a346268c93145d197e8b12c28cc4e12ed)
(k 7 14 0x24eed09d7c913274cd76c94404ed93881a134f34686274cd3b63244d59232cd19aed858195134e96276c250520b272c286a3e68c2c859054e8cd76c66369927a266023e4992f5055391f464bd13d8cc1432a0a994e88f91f496168bd2c47cf48cc1493a3ebf76bf40eb35818997e8cd27b137c9131033d828fd27a33633058594d28f4307517495a1a9af92170529a50cba7ea6602c1)))
(k 7 12 0x259da7f4cc425054290910225c7927f053dbf57a25c89084a0b433f91f43616b120a4852522e82c661645d0524258a0a6f8da046692b82a267b6a87b07f199743da044150b287196692946c8fc9626ed12ba1880d4c8bc4ccd26f058c91f43c95c4d8a7e90f29e4f24a99a2717859bd32a7)))
(br 129
(k 7 9 0x23c50a127f404c517a336524a60a9d0c58984dd438cc2e0aaf0e24c96f928fb7e9290fe951fa6b2523066b13809014647ea4a6b23292d0e169f1025e8fd528bd0fd4096f293c860ca45ecd6262dd25668b73f50b07f4e9827eca60aa7)
(br 137
(br 79
(k 7 11 0x24a9cd1c538f98f84f769013b497184949dacd3fd0c20e977690128eed3183898456a5ccd3fcd455e5250e0250ddb190f94e899809191197cc947cab4d576c9c768ed4c84bc255a2972d19b214e60e2648bc15830b)
(k 6 10 0x1198085698d178591925b0b7690b2b462a5c84a429d1da3b616995e939214a110a7513242484d0d0b48942ed6aabc0558598b391394943090ad58598b4b5784299ad51aa528514cce4fe3e656a7))
(k 7 11 0x122b751c5f9fc2456e09f1943d5eed3150b21e214cd46e7e0ed87c1656a702ea0b0b57849d359091f41cbb010ba414cd9ac2d3e41c7db156e10520aa148adc51d0b8291f5a90b66a7c85abdda630fe42c85a64d55782fe131f1f6868bf84bb460c04ab86b1e4c24ba4e66c2d3e3ed093150b13a60a722bc9d3086342c056f23)))))))))
(br 96
(br 106
(br 133
(k 7 11 0x90a848941c15ea182895948b329c5796e3f92653a86433d07f399262645260e9520e9359894a555e53c9490911484ea4988d28437a64935994ed1105509131ac2648b50c155e10e82912a126482aae9359842cf4a7b354f19)
(br 88
(k 4 7 0x5194e7f49e630513288a0a95)
(k 7 12 0x8ca22b31314d5115989945c5a9324662e4f2a546fd1192a5664445494643c64997e93d3452515735c645b8a38cbec4acfb47d2a1c4519f632fd0b34492b0594a4c4c5122a67a2be9fb344fd472922e4e6be9fcf632224449295bcf41d42ea24899538ba369fa167b19829214a4fb021eb29da25298dcc409f94a24a98da2f3d0a988a964c4a1908a94a67b1f20a4f443a2f3324251c7ce60caa354c65faa7)))
(br 148
(br 128
(br 57
(br 91
(k 5 8 0x50d331335f8a32fe330309e9f67ea78912357f232de090a649e8f24282a2c388a732a7e9f0b)
(k 7 13 0x99cbc5a952b10bd0cab1418b14a8f616227c8c3a962278fd48c2c16b35446264461649d7c234269d56a58c9d1e9f0bf4a93e1a345565321629527c97a649e2163aa649f2c5225eacc50d2546606466461353f97f474be26445474645a8fb3514b92bf63ea30fd1599fc660627cbd0fe17b434fd7e2652c88a8f438f850d3f5f2971f1164fd3e16a7))
(br 50
(k 7 11 0x1fc8b2c449d0f4cd0325e5faa516b714385a265764617a58a0e7e2c47b81888a6b130b79ba8f0345abc2f499818588bdacc0d060f65baf516a720699a2617f3340d6e0bd899841b52a56533033d842e0743079818c27b1528f41a7c4f84f46a0616ab109e1ac8b81a366a235038c8aec7d037e87f27cb114e99548aec8d0f2aeae96253c0d6ea3)
(br 71
(k 6 10 0x519525b85a9d53e122fb2d5624d146538a72d53e29d326d0b721693a7cea314954cbf428ca7498935b9f44f8af34526518af27c44e6a8887f91a8c9e2bcf68d)
(k 7 10 0x48c81a25321ed1611248cbc7b49abc5a8fd4c8a950d1a25e8d2863465e992785aa64b124d2206f44a657ab313f5be061ec83a1a9c14f3312b034588b29d66162c5254266c27d49adc2c49a264952d4ba4d519368997e91916abf10f5a9f6891139ab451aa3))))
(br 98
(k 7 9 0x2c440cfb0cd8194f85c9442d9b194cadc4a8f912b034696212af94e444d197c9faa92264a9630349abc89a320e68115239a65fa0a949cf4b114339a731312624e2e11e9389b35f21227322c1f4cd7c87946502930834e4f24fce6992c606a7)
(br 104
(k 5 7 0x2160e637b3632a711e4655e931195788d46546fb)
(br 68
(k 7 10 0x132fd1438e9432f4937d80ff4353af4cd82851ad43c8fb46a0a9310252cea46d7a82a9dfb311272a5f627ea714f3549c53c2e0a29c4b4793aa0a937ecf444ccd4f88290389a4d5e23441a2699598fd40cfb5187e9039e8fa8127a75226992268daba55d3f81c144c91b82b354f19)
(br 74
(k 7 10 0xde5a96f3d0ee2a4fd2cc2bc9947ade569310b398a9292fd11e1e5057ea4c81ade563f4668a59d5fb253290b20659bf455e161e5057ea4c5190b598931ec40d846f81ade7aa70b5a68bf96905989053e67ab1)
(k 7 10 0xaf2cc20a5187545add9a08366a7d521035760aacbf532a7051a35263f4bd538753f497aae7eaa44153e28d268d8c9c44c966579252cc859fa4bd138cabc40d138ca8d26265352dd0b132fd07cb356e40d13206cd4cc654e7d))))))
(br 141
(br 83
(k 6 13 0x2a67a62c751923e4f82658a54a330f152336331127a5889f66c2d0642ca3858932cd8fc44e62231f51bd42a4a648452cf506204909d490af4aca429939946fd10b2de7a2de4f87328c839fcf63305)
(k 7 13 0xf53f53f35051a65fb1108f20aa13986320a732b495242828a59ea0c9e9ea335216893d414828e6a127a5754166a0a416ae838c9d40caf5464c61948141a253f0b1174a9f68893d828a92dc9889588a7c4c466c453e831f65aa3ea37aac4588a126642cfd39a656ec5))
(br 71
(br 128
(br 130
(k 6 9 0x4c98cb716e44d197d85bcb56a4d13589a169386f4c8539c43d9fc459070b54d4a26453d4d266d16e43d1325b0b5a893465f68d)
(br 136
(k 6 9 0x27c97adc58896ac56e266fd2668d5f94e7314e930fd7a868cbd0e43e9aa31620cb079986b9789c95333576261326b27cbf2c64f45)
(k 7 10 0x4996f0b16e9bc8c264d644c53cd185c841ae6f23a6a94a69f642d6a314b748c7ac2e5a43d0b2632346ac43f4aa1a519358a7588ab9a48912343da2a90a343c651b35035cbc1acbfa9c9c5193743a6b038c89aa5b4f8788d27aa525e9311953cd6261ac992fca34de46f9)))
(br 133
(k 7 10 0x14e49c5c45a2f3d20a889438e8b710a4f672af90c1c565394091a21c3c9d622106a724c4a984839a2751215bb15332525a5263a1e4879c8952c622f509f3c9133a88123489a962e29d0e29d2144d3229f3909ca0c7340d4f431324e503539035bcde0b19)
(k 7 12 0x476be9323a1374cb363303054a7df313232465ea465f27ec5c5b8fd11945df681c750222e819fb19528b74e4a9a269bc660a2727f102a921e4ae0ab77ccf42b507889f20a766c45ea3ec8787f2a62ef52268bbe49c8fb45cad7cc167ab1126162bf14147532b70b1a0a3a9383829d022dd331d818266735bc645b88cccd271d7e85891749abc5891329e5361f2b25699a731749a9c466061329387addf2c5)))
(br 64
(br 155
(k 6 10 0x20ab11ea62882ce42b60b1985abc1169962adc465fa2b4f558a8c484226271d7d91718a8cc4df227b198188ccf60a47c8fbe439c844ee068fc65fa20b3905295b3915f0382c6616a7)
(br 162
(k 7 11 0x7ea8c27e4a20a92a7c82a4d5a19a4ac45ea2a4af1265b9f44f90549ab6330b10647d4620a3d617393e489a0a2967b193087ca0b3d1fb1f1ea8cc2ce62b488bd451a7b1954a9c56888aa4f97aac42a55e10b92a32995b8f53f414c7b8b91989be54ec5)
(k 7 10 0x1114647c9ea3e64210ef9416333d029d13059893912af94867a4c483c85117aac4689219e9117a849abc9f0794e5eaa792824d5e7d20a24c839ad3ead27a9aa0a5b90f2dd2639a9e330b14e2651624a8ca64a71177c8f946abd26c5)))
(br 57
(br 162
(br 88
(k 6 8 0x4149ebe4c504cc860e8589511f53b3622f50954f8955a8833145aa5a46a5449d3e5b995324844fc4c36c7d4f01)
(br 83
(k 6 10 0x42d4946489aa4eb111013c8758cc1428e9f89849cf62ef910b7a8f93f50542cb750af4446865b9136291944e02232464ff5f24b4f85880d1c85901a1c463e99)
(k 7 12 0x7ea8c2426f4c8992856e16638c644cbd4469324994920b193aa844ca553f0b03ca548ca842fc32a2dfa3eaa4ea0da3aa84958281d4959388b89a7df226a3ee0b1913e51895829e444cbf21e22a909f2fe26f94684460e89a5e4463ea321644490a5e829bceab311a235424bcfab74cc0412583a1680a656ec5)))
(k 7 10 0x20b01202a920680a0ab1091122991124caf60226a871326f858f94144cc0562b30997e8bf47c689f67f1238f8fe99808f526b0158a8c1fd32146a1ac66a2c4a191f23f19b59014e51985a64ba42c2171f4c97b431ecdea70a781a0a48e0216282d3e16b7))
(k 7 11 0x15e2a547010a380c14549661ac7da2e7f5198af902ea468fc054610b82c055e1ec90a0a6f04f4183e5fb1f519754e991664d4871fa85acc47e764151322701b593985a0c3e626819ed4ebd101aca72405524157e22f3b22f6b42d4e3e4538df055990522ef93d420c7f18e869ac0546b106294ef92029941632117010b382c6616b7)))))))
(br 104
(br 98
(br 76
(k 7 11 0x478f254ac492866c961aad087a170120244ccd9489f9cc972763b03928831cc87a1af58da9c21a839ce7e2430744e5e17c9793c85a668f1063b90f39a748c91386a3aa921a0778ecbdf61dc8f83b34ba44c9725e89a749ba164368294b350241c25df625e0e25ca9276032f1528f4989dc3c8e9198daa458a4289a5c929197d91983b35daab)
(br 86
(k 6 9 0x83913275571923446d365587914724d2f3986ac41e55615f3985897a269312eab8c92311f29c719ca4a9344e1aed)
(k 7 10 0x2d481a9c10394a555e930b580aac3351353839a9c535297aa3d62465392a42c4ba4e52940a6af555c6c4649cc754223d6212a2551f1d2264abb4504e2409171da5147ac55e057d65392e89d17e8d2266a76c4c76a6a24301a181e6b2b116a54cd42c67266952ed998952c4a949a3d5707)))
(br 95
(br 131
(k 7 12 0x9a8a9558a921a7f52c544650222b49083a0aa49d88399a3f1952855cd49aa3f1946a742a62214154941277358ca754a13923d4a559094653a47d1954cd45295255c451b0113a4d51f11f335488ca8410f3f4ee329d21a47aa51a1468f1528aa329d4354a2728d0ae99c641ccae47aa556ed0fe235354289f2bc1673584a74e21069d1064d5113b4e6851119990655a3d52b1)
(k 7 12 0x4a51a9d0b546c04ed07aa962a2528d29452a153a4342a69a94c242a53e425068558c6c2343ed4b154a51223f192ac7da129790940e4b29232a51091230394a353a4d454a7247e4a2332594a345586b1fe7613a55c64a997a96021454694b1f0a94648d97beddaa311a3d5038a88d25a46a57033d50d2067aa1a85589da2d43a956a912347ac49190d3aa945a93940d460ae3fa8c8f54a360311))
(br 89
(br 106
(br 131
(k 7 9 0x4844fc642a69210ea94988ccbd214ec7c4e856cbca0a769d8c849a1c41cbc9ac4d531523e127334b44cc855f0b0998c8a92e846cbc4ca5c8c90647c8ccbe92a94390f2329d2928c932af1358caa626ed21223e4266a714b89d22aed43552b1)
(k 7 11 0x53d0e429d1398f95744e32a90932662690abc50e8e578b10a999a528aa765e4d61e474235524ecbc4d95246d1c589531113a54a4e3e23e8d2b443a26a90de90a269d2c61709046ca53a4645490f150992a55f294986f1273d13d87a1e162230f10b949bd6303))
(br 131
(k 7 10 0x11a54c4d32ed11146ac444a4a8a88ea4b4b1064cc861649454d2c5486b15d1f46a8dda4ad1f42c8faa5630d0713a8ed4f82eaa4afa7719529094648ca128528d1a216792a419c6fa69134566b095891d23b192328d2328eaa4147398e6430b4ca748789d25d3e25d62226ed2c55aab)
(br 81
(k 6 12 0x2c457a5f010a788894a3494ac494c46124d446d142896a0a94e6765746ca4a8c349d80c7c58888ac6523b61a294992353b0f13a1749fc460211187ca51a2754a44488ca56303)
(k 7 14 0x28f1310ea912b49d3154ac44a60685887d660243c246430b768ed1434b953010abc2cda469135786d2352e1db132c553290f558a26ab24249c939458faa562216afd1e270d8892943c23552244970fa534baa9558549753b0197a6423e87223138693a13b0958889c643588543c95daad))))
(br 90
(br 88
(k 7 11 0x26242e5242e1a18c2ea6c539ce124cc99a1673838711e52d0f541d015594e8d14185c36228f042d568923c23e069b868a7112ab13a48e1a9b84b548392926c47cf24a4e2a986854c6d1f4a454a53117a8710ae2e8c647d0e9b05d9ea1aa90979c48fce6a229e1e8d8483891139aa44b5569d88d2065343089399024ed2938cd602a3)
(br 83
(k 6 10 0x1030b2068d2171b0849525d11f034a9432350b89c442061244e22ad22284911808279c4a89b652a30e62343d9031f518398f73509e9ca3457c2c45aa626d5)
(k 7 10 0x35494909436728890d4454a235aaa32924d451a3444ca326e3ed58481cd0346a8c28d1384b56529d15a4794a292754f4876a911226d5579072521ce129d4f91d3551120e928e68725457c4d570b0ea46897a27358383591215e528d11254a72a55189b2b21571d6527b89a7c9994344cf6ab08d44a8e2301)))
(k 7 13 0xf5135879f681823e6a54c549493654c3672a312742e1aad0282a98aa3df62a521525297ac6c2532b0f30d21a47a52a7252a38189b29c548959e6922a454a9c468a49e552ab9988d94a3c49d0b4188f11a835583c91a7120d364cc95a675f42d4e990a78f853a3652a37ac4423e92898a91fd0b418ed11f1126247d154367290886ceea27f047ce6228d1398aa6288aa420e2b35518ad13e8307954a3d5707)))))
(br 98
(br 124
(br 91
(k 7 10 0x39a76521272755893aad420e653c7345cbccd4cc6495ac64ac8b0934e956fb9983faf458ca6471513d4e8812652a1cc8b5f88ca659a58c0c80a6240c4a532930cda48cd539ce5648c730ab459297690112b2b4ca4e5e0f273132408e655b36870f)
(br 126
(k 6 11 0x93266498434849e5faac20d4e5784cd1e2855eed019c8f41ccca78ca05562aca71424f52f23d02a911940abd27171525e93d538955797f03)
(k 7 11 0x11345d1aaf226ab15e5392645d1355a848ba028ca26232cd2271d498a71218ca2e89aae4a992262fe4a979264953643c9ca4b170af49c4c8781e662a7127258bd851e0712848189a068b246284812c6069b9b892a4d3a267152662c4cd49c5c49a870f098a2a9acbd12284b12045096240cbcbf9cc4d56ad)))
(br 128
(br 76
(br 91
(k 6 10 0x24a42e528b0e6116409cc932466b8787a9234e9ae332f073968b59487320691a461ab113610a3e944769943e9da7939893246734e9392144792f278de7321e9314d2f482156da0de7348ccd1721)
(k 7 11 0x8fa461e652a910d48e824fc37c0c779492949523acad490ac4818833b52913e3e10f42e86484a74f15390c649b12aacc0e4aa724e49e168ca424852709747c2c76a52206830f9283b5024ac95134860e44c4b92144e8e5d07d4ba4c4e9197ea065eab))
(k 7 11 0x2ac468b5102af2a5da044e6a8b54a757a1da7316a44dda8f588ed16ab11625e9daa955c1c539522ad022a454aadda4a45fa84252bf8faa57afd129538538754dca42a6a1a6ce6ed3c89b3b52a08194c0c731191fa92ca60691a6d7e2f492a428cbb54240cb525291206319e494a4c40d4e768969e539137295a9cd62b7))
(br 88
(k 6 10 0x2d446dea990af7d824c4da45f6256733354e18c23d4e735ac0e1a0912d6470d0e70b7aadc47cf517e136ed4cbee3642c49bed6e2ac931267125415eab8bc4c5b8cd55a660f21)
(k 7 11 0x10e5fab49d3f429df6cd0669cc8f3f54e5f8274f25fa268119a93558bf5bc7424299c9489c1c5f90efd478fd9b84ca9cb78d91343c7ea0ebf17e89abc42e3683b3556ed22697a0e29c2054e874bdfa41ced135839da8f0ba4988f24c23e6f33408a0a3cbf76bf5563f41ce36a710249cbc4195653b345463a76c4d32a9))))
(br 102
(br 88
(br 122
(k 7 9 0x12f1174d96f1b22f0725e2de3683a6442d3226c99236a75bca45ba1e08d38a8e2ef90524c28f2ae6617c519c62e079569425f21a3991e7109e2529b9f8a14fa0d320ab46cd48d8e6b742c4a6161e6369f11e4692b4a53332aa54f11)
(br 134
(k 6 9 0x859f7392171b1f70709945c5ba9dab2911f4d838a6e2e4141bc23cba794d9c455ab53225616f3f94c0d4f11)
(k 7 12 0x1da8d91783c848ba72f912f7ca0a4154e7d8f908f97c15da8d87da8c82a2e9b839ab311473b453cae0a25ea346df61467f22e9b1330b8388ba0f3909b9588f3560623cd52ae0f4988a8426c798b8559e54e2ad3228c9b0a72d8a7328f28f22a9d24622afb0ff1751cdc8b9f626a6389aadf2ad)))
(br 124
(k 7 9 0x2827d91944dda3b622bf0812ae2a4eab4256525366e414879f6ab1ea4aca5263ec8aab48abd49487d2b44c9c667194e899c548aa221224cca633032530f539114c49b94e389524dc478e6714cc65dab7)
(k 7 13 0xf51254650d81a9c1ccab4a64a1ccab8c8818e69f53e1a4e4b28eb4129f297ac2c92a32ed03fc1dda23a82a249d11182899aae0eed8ca847d8a51c60e2951f5195a41dda0308e3334587139a7456a4c22e6f0b1374891b38bb48e91b948fb7688d9cd323edaaa75b88cbb4839ea15a98a33333d5264650d3d449a56164650d3d54e76ade22a9)))
(br 94
(br 128
(br 91
(k 7 12 0x43d1548d52489322656635cbc1567d4884107d3994445995322ad4321030a44488fe631294889d43d0b4c9ce862524ea456705059933399098189b91a75221fc1dd6648d33424e69d5082ae671548d52bf)
(br 126
(k 7 11 0xab83c944a5671f0ab839292763f2f21225ea90a99aa75298fafc94a1242ca706785a0f3312e25d0b288cb090cafb09728a5a5b4caed4484093a712aa8911f42d4e5799532204ed26e5593c4e87ba3afd4321)
(k 7 10 0x11a89084a34a096b279487749c8d4eacc2ce162ce5e275271fd0b909214dc94549214d9032fc819ec9b11254932848a92147b266de831321159aa2490a64e2b34e890d0c85c4c58890a6d124c5390fb1554a155707)))
(br 124
(k 7 11 0xb358bd41432ea4649e8e714e89b44ddb251da58844e4eed55ab451ca19291753917768a7112b314254afc44ca417ea192a763efd24a2fd4209192c550f768a95388297e9e83fafe4aa1246879238abd53ab7)
(br 132
(br 80
(k 6 9 0x1fc9d3b42063e8589d20440c2cf623e8dcc5dafd10b4494e46c4bbd56276a6422c82a6d021168144962204899371b116ab76ab41ccfe7694e0b31ce7a792663fafc167335fc953ab7)
(k 7 11 0x4861691039aa5622c60e50c32cd49a9024d4ed55c1c4a63efd04d54ea989a0a14e7f1178296a9b0731956aa958b56628902acb3a5a7459c2ca97e8bf1235fc550b13aa95b8891062dd669d2823f4b790a9c2168320912b14cbd492a8211629e631b262d55488b08dcf54e46d1f5f93789936a94088d9136ac5442d56890812ae62ed4889b0beab12f55a5d62ad))
(k 4 7 0x1aa7a90711b4c9076aa8483bd642b1))))
(br 95
(br 88
(br 86
(k 2 2 0x24eab)
(br 91
(k 7 10 0x9ba3c4a66e6508d0e29d84884a228dca56af51f28484ce128f5aa842d62283884cde0613b092d64623c4456a76a7c9d99c0483a4e48acc829f2808fb9492948e120fb94bd49520691c05222550911193a470110da99110af0d8184ac350191ca56a9b)
(br 131
(k 7 9 0x16a4ce024be128d111a4a029b0c67f25e808a6ccc43656ed88aa49aa827d9da2ac63848ed0bf0913b9aa82849db0154a14479522024b622735a8fb16b010a14069b094e8a29cca91494ec2454ce64e91f54c05da71)
(k 7 11 0x16b0525242bec53505b394227e8727c3d64682a0cab42c24404f5998989ea8d84880aa5da48c86c0c91c0497a36358508e24acc446953013d666735a901434a68a6d4e021528d7accc55c242ae0286bb50b11))))
(br 84
(br 118
(k 7 12 0xad44c28cad8f843ab6261448ea3e89a1c4bd1e4098d0d23aab83c2426741838838757ea86ba1064d62638c1d022dc9f1468121d5b1911a479562ac55a569244c81568318639990e8f4a441e66ab8ca1b1112349e1a5592328b3347888c9d1f7e810e8f0e28114aab99c644ee82a2c7e0e14b2f2532313b4093b8688d94c7d464a51909d2147f3991199c9d6f01)
(br 128
(k 7 10 0xa50fe8d0ba2d54a46cbc13b1947e82174a09029d1564787522d0942a366b071163f87f2d447ccd1a22ca323e1b1111f4a51a47d3323e81a668d2ae2221cab282869567552bf4534f94a4e61f3274cc99ca5162ac7da8c5a911999cc4352f88a0e4a4599fb1199a2cea424236533328c40e4e99a2cfeb7)
(k 7 11 0x88ab49b909a8a9a8f12351c31cde12a31418d9f288a944e66e869371c5094466642483a13333991b1f284cdd46b711b7d899a7735838ad0e65195a8d848ad7c9078891d4444a622fd102888a394c240c6236530951be63e8905b95a4ce0e819aa3a102b79482adf6b716e2e90a0e68138c1c52bf4ada08a12348395a4a4ab5ba06121157aa32b72b5f29d)))
(br 90
(k 7 10 0x16e7ea4eed024a71468a15b9cc94c0d3a76c244d48d839294348d88840e230d4a445929414e69d5b8a524e81c44819531ed1a40c81c351f3aca5fa14588a12ed2754226a94bf42cd034dc4439a0e9c9297ea22a3086cee724e51f839fa25a9ca4f0d88a951301)
(k 7 10 0xff050fe9b8829fd334793a13b3355bb4448459468f2addb111052451a26e97a370544897903054e84ec7c5ed1b1348c89aaddb0908b26e8f226ab2564966e7f8a9091235bc553a22226e7f50a3c4593b51a0493aac938b78aa75daf9))))
(br 88
(k 6 9 0x1073b476c447dca44851b838ed98c243b642a107984ab43aa0a29ced9081230347ad42a51e3c895488fefb9491b0ada6c8c4aca6130d)
(k 7 10 0x20a9d13a7d43481a54769058aab49290528d2612a3cc9616538a30a3929e5da3b417d56790fe49a162cd4f051f6768879947353a8e32a11294cc56bb43b52938a4e32212ad4348a9da15642ced2fa867b193c876a844fe3687a9d4642c94a56a72924ad1d83a1aed133839298692998c252aa9)))))))))
(br 129
(br 81
(br 88
(br 104
(br 119
(k 5 9 0x98c5488c94102259ae964d9f7290d54a62a51c6b88c8c48d4d8a8234da5d22435c8e531b)
(k 7 11 0x11b2232d11f2912e59c9494a4a4153d263298d88bc0498c25297d92945c8a852cb61b3b3eea27f2224451ba39258088f4fd5157e528d1150d53fc367619a8f7d84a59a8f8daa445418e1a80c465a2628aa3e3629d47204a1c46521ac5743c88abe464a4af1fc972ce4a9b11b236774291a4544a62afb14a4a6631b3f883106fb26d5e4152913d80882cb5294c61b3b24a94a6e1eb7))
(br 92
(k 7 11 0x13312e1c4da7f0ef8993994877ca52384824d5b290c7352be24e529dade4a5b1236aa4a3543194b94a761b62f259a923355de6b12529ca389f98e7b099a829cda52cf484c1d6e5050906d9eca5df1b1298289f928a1927094a423d9a45c9f0a24ba3d5a639a889294ad24a949c492a74669074e89895f7c9955b3520e24a6ac8e124a52386d44fe092a1a71274ff075b92315a86ca5defb)
(br 102
(k 7 10 0x3c43c6370914e849377d9173ed098dcc429c9988898c1c7f9df1b84a84136f99884dbe4895383f86547be5f610f1b22e948439b4898dcf44dd1b5086d32cc612ad246888a3c8e124251194c340a7789b43891ac1a49114c84691b265426d0e250946120da28ab65325)
(k 7 10 0x16a7dca5091664dc04a10a704ba190577ad482bec54898c15df3d4489911a778b51dea72dd2c43e522bd0f789ab3b096d0cef9b8b73be526abee023e489ca49aced1b26e949e28dc5c4090f3fce246ddea7094a3d1a77bed5ac1))))
(br 128
(br 96
(br 154
(k 7 11 0x2d49d9f50e3d916d507d2d8f68d0b94967653d474ccfa13b3eca4b95a87891f3311e57459d45a83a86548a2cb54f87d5287122c4ed12b512e7d469ac46a2e52caf23cfa3c4a7a1ed545a4c2767d7c94b2dceaa7)
(k 7 10 0x252b52643297efb24c4ca9c6a894b45de4a43297f117e9ac92a2e465176a8499f48d7c8fd2351309389bec3f68e29d6f3b94d842ddf225b110b7579de78d35321174d45c9ea5ab95283aadc438ea4f4d6ef232fd6a9648b9e225af12e54a0b949aa43ed1747a35f23f49c9fb171a24c94d77c8daa22e930689ad1aef0539743b9129387bf6534b))
(br 92
(br 125
(k 6 9 0x91a524fd234c92326b1945d4b3912e7c9352dd7e21c4d45d7ca763325119948894c89ac5d4afd13b4fe3291a2e4fcef25c89ae894bbe1a26b17465fad5)
(br 157
(k 6 9 0x16f2516e2d4a77e9079aa044d64af92327e9192fafd35a6427a96a1499838b710a9a9fe7226b177ea9427a7d5b894bf5124648cbf4d6344528f7370ba4094a9aa1cfed5)
(k 7 11 0x3f4ef26a779d43a9aa49ca4464ef4c87c927359292312945e6a77d6daa09387899adca452c5dfa6b2829aa46494d53f47cd0e2e4b45b9079ac944c96e9a9df231099a96e425de7eca41359290f3d24a9aa74fe4d5fb17ad887ca48793f170a743c7594bbe967b)))
(br 95
(k 7 12 0x8d294459f67511a26cfb529fc3a90209ccee6a88a251a2733b16d4d6727ec5d4ab51115b84dc451a13626cd7230ee3f91935cec136571fc931ae7288c5d4ad1048cd4b74e868a7646244059b6a76462750249b44da3442d4eaa1599170b791a2e0ee3f89ea14d73b8cb454a2848b2771909da6da226b4d7dc8c8c9fb2909d4689b1fc4d6766b52c5d12d5)
(k 6 10 0x13a910754d83ec66763bdf6a114a8c91a24699295113561e23299232a55784dc44224812527ba19ded522ea55a83dbbc59894bbcf6a714d454a23d8389073b529fd6ed1))))
(br 138
(br 96
(k 7 12 0x8b3ecef464414334eb1945cd4267494666a4c62e4c4af9df297da34459a27d8fb22d334f44a4fad17793322cfb8cb5422e8da59052a48d7d8569a35b11b2513599a4a68c4d192a211b25344adafa32fb94913495fe1a294d24509a31311b25226165f7196aa4c9aa324d519949fe43c56c7b94bbc99a6ea5bfd6ea7)
(br 104
(k 6 10 0xa510e2754ab31194e91921a8d9114da244ed367f52882a531949afc5085d4a89bcec9cd35111064ee6ed5213054284c55b3ed2b29498509230513782a764aa054eb7)
(k 7 11 0x13afb0fe7d8ca848291a6a87da32812747f122937c8f941418cfe49a342344498c7524e32d5508f944488ccc849f68d1f6a522e0a31b849f6424fb5b886bed4a7f54afc17e8d35413a44926bf46c2449c454246c7f131459f64990d4f51953add52cd)))
(br 83
(br 148
(k 7 13 0x222991f24c952b716a2327b21e8d598911269dcfc102ef4a8ef469ecb35bb442bc2e902689fe868c8910af32a05fa1ecfb46dde50cef236a5bf5fe055779ec2b6865490f7ed2c3f5438c91256bed262ccf91ed6eb9152225fa9a82dd0ca908987a4afda58af7d8fd46468ac221c689ac688ca7ba5bbd3224aff15318c7b8dbbc9d83ea2c1f67a68a4a7ba5c3d6ec1)
(k 7 12 0x2648ea22d12e45ca2427688a349968acc4ec92bed72f90ea888f94444495b3589875929f68c8f9444929a31d277195b919232fb4cb041fb051faf95c8a5c3c408ea8f608c1276276b90b987b04eb1d2625983ca546d12a5d23685688b9465830527e7f91987be56e166d112e464fd59877c74fd494f61a33f8d8fd7cae48c95e8790577b05333d))
(br 78
(br 148
(k 7 10 0xf11256a85bacde2122937cafc24a8cc8c56a25e2465f2cd2a28c88c9f56e2cc59d84f92d48c94b0ca44beea24151d24cb7b0a64e2494fd0fd7ca4c24a5b3a9f6b70ef2dcfd32a329948ae45f84667e91ae4b34c87b2fcb36a88911f43126918cd44afc3591991acd1ad1)
(k 7 9 0x46b3491966d51072259a16e916ac244946a94b195fbc44656ef91e24996e464f120e20efb8cd05323c54a22f07464508ad1ade32524a26a51284918cbedf2b9212112529fc2fcb392a342956a5cbbe3a2342bd669924659b545993b5f86aa733b0e34142a9632d1))
(br 125
(k 6 12 0x48afcd11fa45d2332844a3256a0451d3f50e32569c45bb44f627f2523b43a0819d5b4321a56c948bbf522b917e2831d08eae687170afa192313b08689735f1224695313152468b97ec5e96c1)
(br 165
(k 7 10 0x6695268adc48850ce27ebe55a68afc4a91d6883b97e7d035c757e7111ad12b64a0f63eab44a95aa915a3ea2e2fc4fab64a7117ed189b0492892c74ada19314353d2b4d1548f9304d1032c94fa689ed6e1220ca9f3dc95fab9)
(k 6 9 0x4495acd0813c49156afc26a8b56843d5a5fa2e6209a9acfabf1fa45d139aab64ac10f616424627353e84bbbc7b4c8ef0fe4e5de7b84ae45c91e2dd5e5f84e63a84ae43da2291addded1))))))))
(br 89
(br 88
(br 96
(k 7 10 0x4a5151232d1e216e82bc5294acf499ab4a5a76223330caa794888ccc16e7695a9dff3113e499314a90b4c9293c54f0112e499224a8b73bc71368715e8712529546846ca435bfc94bc55a4a4ff1324b92ad519494ab61725)
(br 91
(k 6 9 0x10113253c34869264a50d2167346b448785cca501999322527cd14878932d9a4b99283bc943bc2c9b84a7426e124ec94a4c338e69b928b0a572521a39c2d7291)
(k 7 10 0x42c9b09d25e16b90d6859724bb442a454a168568c444965221242e4a977f884a757e11a4da1f0d286ff2129d68ab44d53a404bf1254eb451a54937070ad17f259489b2660217f01496124a5090df0b26da224a84c0442e4a49d0b84ae48785b1ace24db452e42c5b21aff22286c3d52d5)))
(br 133
(br 130
(k 6 9 0x16e6ac2487877ca519489fa25ca16aae46a97212a5c9133d9484cb543294e918cb045b92912319608af15eb543daad1)
(br 74
(k 6 9 0xa91297e96e4249ec05aab9256a491d9e93d2c237cacad928ff354132ff252d59595b25888b9113291292e5599eb5602c1)
(br 67
(k 7 10 0x6ac246ac044b85aa6487c05fa25daab91fe568992a4b58881b4cf4f16aff29609945953579ec3daad126a236b23be224d51d2be879df599482ea5a7ea6455d3e87c757224b4f1a25ca4a4f6324d492a673d80c3c226b288bbdaa2e4d1495fec1)
(k 7 10 0x10128248e02265fa12e2656b016aae41727fc95320a2a521e991fe87a7487abcb56ab44126892b2999489f1572e926995c85aa324987d37a65aac10bd928d516f295c82b653256088d354991aa75435a208994b041d468a664a2e652d5808b9087b5632a11ab010ea43c4cd578ebfd323fd0f6ab44ac97a5c8ef16a9f1be520eaa125c43e4637a644a61e936ab067a79))))
(br 128
(br 95
(k 7 12 0x10d14126649cd4464d73b48d3a78c1c4456a4354a465295ebf4949e2c121a4e8913453624c9d45adc2d44e96e7649444c24d1112b54d95b16f3305599a4e934589da749d9238491641d6a89246296762964ed10b54fb04d6d5)
(br 137
(k 6 8 0xa51358caf4264a99da6ab907b57c443d84695e5207b46ca5e224c8ca642667af90a72d53f355cb0411268ca51a21e899a8af22cb59ee4e15e8b13e458a54c8af68cee32d5)
(br 74
(k 5 8 0x22c4a5fa4a523494896a9234960eb91f2495aa3546ac451244492b560ec1)
(br 67
(k 7 11 0x1073f42a4ef9db049aa5216b3529676d5083a22d13543d93f43cd6c1468465aa0d64bc65733b7e8d5345362e45ab544cd23b586ac6676c177d6477894ae5fa1e30f60877a6b2510f7e9de9a927296a8379262e66b2548c5c9256ac3e0f4b)
(k 7 11 0x5a89b688932d442a5d72d517a6a88b2d536276b93450715e87b563216ad5779297ea649493e27daa4657a48c8c9fa1f491ae5df3b1de4ed6b8cd6532c11827c94152887b45323bca0a524c9ec8b14a5b8fd2dd3e2949d265df3b1a29b6a848d32d1252c1077cee4a3be4694b569679)))))
(br 83
(br 91
(k 6 9 0x68c5424d73290b934449b04b62f5173d1fe7884ad265b2567b1de8b94a5424572688245a33123a87cf49dc647f97239cad8227a8cb0487b451705)
(k 7 12 0xef27a94c644a53d8cae44f49dca632d111a4a63221c9954c441f24660b3d1261ad322d4af3dca572fd0b9465224a93b2d83ea0af104f4b71d3a8fd82ae452eae4ae87294983c6d62d7197e929253250855cc65de6b4c9190fa50d132924a284a1a2662ff5e84ed72789fa20af177cf47fa3a9a84c9b55743e324f54b039a26628c973057e895224266333b12a43d134b77ca4f6c1))
(br 78
(k 7 12 0x25482a84379258785b2548b99bc416ef9ab9222a5091250a59dc64b76abc66614349ab4d50d578952b794afc1073597f257c8990bf45932918c93322c5bbe41ed6f0950af42f5fa1fa6b4c83ac74bd1f2955b8498b53d932fd0930a27b4a89982ade52b90a0a33155291d22657c6446450d1a8cc9627294c854c750913b89835a94935fc64ab95221e4f4bf52cee3315119236262ae935fca5aad1)
(br 138
(k 6 8 0xad2f488b448297a888abcccd194899a3499bbdfec115222c22d424653f3360843d0ea968b544a52216eff4a5a24cc5ba4a89bfd82232a11365b88754b449e88d92889aa5a22527d8cb05aa93)
(k 7 10 0xb61f3572dd16913541de8b4252aa909520a915b8489f4997e94b4ac95aa43da56af6aae40da992b48d4b89989b36a641b60aad5782362682ab4b748898922ad15a8754b4417f33459a211ad18988d17eb73f5359291d414d123b252ae3dc4e962fd3317f572ae92c3c496862556eff21e11ad11f45ba56b28eb541e45b8e9057eae656c1)))))))
(br 77
(br 98
(br 88
(k 7 13 0x5362ad1044cdd01688469435b4062f11098a731780c1c3c8798394d4a52e25c7f7cc943c9253ed2207948c94b5839394542934d92bc45a83aabda21a64b1126219af11e64a2bdf62bda221a92a628d5aca4da1b4fb335f2b712914ef93c8538db294891124af14a4f91f294a4a319e52ead22216a48c950183945335f299)
(br 102
(k 6 9 0x24aa12644688d08d48ca56e2b4894cb4424aad08d205a21e41c8f68192ade52f10a74690245d4216e3da35a241d521fca741d33111022656e2560e45c8c9198baa48ca6622f9)
(k 7 11 0xfd53a0429d02f13447e8f95390129cad46829de3293e56e23a5694280be532790fd7c8851ee220488f72594bc415e489b652d13e56e1520fe891ed6b113e532952224794222ea92d44951788a153e1a28f203074441b55ef94682468f92a8454892a3d42f914248d227e840c951783c057a44448c041b64a5abc4075a6a44dad110245be56ebf)))
(br 95
(br 128
(k 7 12 0xb116a5e9b42457af914a12246ac4b52951f1104e5358baf5124451752bf4275625083a97b234888126b1506716b575888f0ea670cf2555d2323368671168ca2a9387f8b8912d6468f4488cb45172d54ad50752f5222f5f22d54ab70b59282b2d536c967613ab12f4a5cd53117a850bd3fa3c2135b4ee6ad58b85e9fcb50da3f92517b094887f5ab564707)
(k 7 11 0xd11235aa244256b071f3252125aadc869e2d516e499e22dda21225aadd623f42f53a49562b77c8bd262a4ac4589314356b113f45a89ea1ab558b5513291a25e85b2bc919fc91588ab9222f4b13fc8c549a2858d8d10a1988b1295a22c64a8f8884ee3288a8484a22a9212b183891212a112948b448489548ac56e17b251223fa4a137a0a4a7f8ca840e3259490d84ac41269d9fc9150884a756252b45ab15))
(br 102
(br 88
(k 7 11 0x994c48b9e24c613073540719ac1e120da992133188a848b86d3e5328494911736ca44c4db0921e4dcf18890fa1be4b64a51114336c24a1be448e13073fab4849098d89907953a96224260f0d086a526d5b88f1414a62aef8d92b152a525215eb798879869b622d104899652286120fed5111afa3c48a1eb73c94d4d46ac443fc260e10b3c933111329abc488a4646cd585c243c9a22229196e7956ca4db25)
(k 7 11 0xdb291022470b247294cc944c8993d84950d4c9ee16284a98ac45070465427b85911464a18ab546a907494d51ab0b50898a248393a41cfea1849f2bd10f3bda20fb7ca4477a2a11a9194b449949848bc4f94e9291f291264244f10bb1b1cdde4552987b454eb7))
(br 94
(br 88
(k 7 10 0xf920f0920e7ca848aa0f310f94252ead04b93548cfe25e16a1848284fe48a3cad7cc9491848be455d2735a5d1e22e1fe468f8392726b174543f87f244ce4789f1bc7fab884cd60f2307f838da0cb094bc95ab01)
(k 7 10 0x29cf909d3551219485ad5330107f8aa165389d24a7f42d42119548839fd5a810ad3f91b49616a1849157c89a9025288ba3289acbf443d593f91e1fd191032548d3b0705aa266a1fd020fea11354ee3289acb56028709d1fe162629122aa1848b70a78cbf5f305))
(br 91
(k 7 9 0x2849312541495849e29d13a2952b011254f616498995384595f0b24c45a9d2a3bd152948a9de57a4c7fa1e455220f33d27f295aa9e0ad114a20e9106f949b64a21a80a45f61230712a92a1a6d8483c9258494a8f5a8246ada7715419b41cd1a52ad5a2b1)
(k 6 10 0x10b1cc85a3cad222a521a0eb0d88891c050b4a64ab1043a24494fe579ec4450ea5858890f67921e02094a4b093893d4a4d29706d86a94869395352d36a2562d5))))))
(br 73
(br 95
(br 69
(k 7 12 0xfd0a18ab546a95ec12528a8f14a58249df24440d599a462a44c2494b049598a4ae52f9abab44cc245e34d1e3176291d444f930495a66d55084250335232d5078c5d8b1122ef956c1c252916284a6633360893c04f13e53a4cc99bc49492740be55ab7)
(br 125
(br 87
(k 5 8 0x5cb045687e9232960d0c2e48a8513fac64a535291b582305fa8f1f26888eb44b93e4ea4562f07)
(k 7 11 0x58b047e86d142fd60a3c22ac15093a24563070fd20294b545c962b72125c9f250cb794ab5223547ca0a8f1f25c9a3070b18a95749df2b74e8b12e48ea0ad51625696f296096c6a84a6025cadc80b5562528b93e47cca55a354b71727cab59a1f2b91f252ac4d10ea949098a84f64f057cadc475a27c91529b3384c1d3a7f))
(br 149
(k 7 10 0x3e52948ab4a12ae3f95eb115a5895e94b04446663e5114348cb562a2c4ad15b430b12e53a57a3c589255cade52610f13e456c458a3e46ab062a1025cadcaf12250de22457260ab6527d09d2bdaa2bd821aa9d1fc608da4a4e23f860ca51162abd1e222c58396ed1)
(k 7 12 0x80a62a52c48a94394ab445d824d460ca494be55ac51f25c8a52b582fd0ea3e69a8e8758a8608c12467f2543652b7129808b1929170a54ec9d1e3f4c5839012532541c4a55ac517260bf6961353160eb1398c51f25287146460b1666369fa8f18280a12a28da489fa1e27cc5c88a3ad16286d2448e9f2c5a5c1d5e6b))))
(br 91
(br 130
(k 6 9 0x2e4ad3450d1723054e50e122b729689ec3464e8b162fb1198a9830b1f214e6d3e56214f294c4f95c8a72847fa52950af8589994ae58242c488af246632909fa9caf94b04244b194c55a32b)
(br 102
(br 76
(k 5 7 0x4451929b291828b0abc954d919197cbec84a22688ef8c9292e4959a325465830b)
(br 148
(k 7 10 0xad1f4a70652b6668b2c258b44459a243e9aa1a1a2bd3f43c4f8532b61e5b92d2c8683295ab130456982b992899a86ff434a1bbda2306330b14e2b48b0ea39a9d523145395e956087c8af60ccc60a9c91983255c86295b252e45c8e6a758856bfc56bbc5692aaf1023a91a21a39da4a36127e7f86d1455f4b2c5a32b)
(k 7 9 0x212b1257111e2496228492b4c5f21ff1168d34609a27c868c5458b042c5a27cd3656354f91093e4feb17d98c21aa98890d789314f61213160c74d55c8848c1549731d0a995c45a21831d17260b544354e85c463275)))
(br 88
(k 7 12 0x34484a1a2b460a3c5694f0f929a329056b550d88915688868e6a70fe7795ed1a68af262569722e64a61086a44b93c86d39a9cd19485ca1aaf0a27f4ccac8090d68a12344849a25121a2b64a425a2346571512a92a02c194901434a0ab32521e579df4d305330b18257d274f9157790d24709091c349d28c54f90712555f8aca4fe0fe4ed34990fe3452b388ca29ad136ca55efb)
(br 74
(k 7 10 0x305113544ae2251101425aa42441e2ad18e868aa509889d454822e56ff355822a47f23aaf12b8882faa63aff1274952384b55a34d1f6458af0ff68b0616991e24c9aa549093ec919f29d12b28abd723fc1b66695bbc3ec7f26244484d36465b2faa4455232134d2894b424daaf688af15ed110f9e893cf61623aaba1f6595d844fcff43caf958ab9fe9f96caf68d2d8329)
(k 6 8 0x13ec1284305293a8fb345aaa90a11f5aa5ca7460916991f231484a8447b443063ab93a83eb043054ec50f627c7760ae652345334b)))))
(br 96
(br 87
(br 133
(k 6 10 0x2c4d52e4b18cd2c6bf29129569a24e573051726a932948b9051236b3294a86d235621a2a091b2966c946aa524a52a4a4d558c04829432e45cb559b19)
(k 7 13 0xa73548c8fb6291a474e32918a8c90726aa3a526b23a7c9aa50e529513196ac42351ea1b34e250c4a48d95871235f68f20268b569b330ad41ca6a52c5a58a5bc4d541d1620a669c48d3d8f9414b9232d51259ebc448c8d47ca6570f05d94972235aa224c558856ca60a9129a41c8b86f94cf52a13f12b437dca60afd))
(br 79
(k 7 14 0x25c389178c98a7e9ec89856984a7ad8f12e51541499844c754f2925253a2f1322a29e523c62f0103c562c52997245d2956c943aa2f07a596c0e253589722e55a4a4b980929172cd416330b172173297e877048ca6262e60b19163073982b4b12991f2923a15b1394a0ab927a47512839058cb54b6fb23262905508813551214b134147892540b355a8b)
(k 7 11 0x254b67e9ec6f2322a695881a594ca59ee5233462cf498a52ad4648288f2b0f68978885c143a95794a0a5b5cc3c495132166285cc15fb2b3d9292527b2223369a296b3c765282cac92c2e86ff0b14169e4142c6c282d3eae294b12a45296282d3c898783ecda20afb7edbce68f)))
(br 92
(k 7 11 0x2744a5521ecfe41492ac52ead0c53d83fac5f70704b9f329a5a0afd075808489ec3f5225492f4b0b14bbee52d509182a521621ee0b434b87b3e443d3297928991e48725285923057ea9c9490b4a60a4d44a99b2909194a1705a187b3e44a9624e944146527cab48c9f21acb14b8f61ec9785a664a1011fcca7b10b5890b82a5daa204f91f29502467efb94a17057e878b14952c60eaf)
(br 98
(br 88
(k 6 8 0x454f92643f9223c52ead0ad538af689323c4539a3292665623c539a329266171114d1e3175792521ad1959f707)
(k 7 12 0x11707334205f23c445c448bbe626153113e59aad07cab43bd163fd2f1189868a647cbf4f24448b3452a122549331166a9c205e22b5a2040bc4d1948813c5f2ad23a24a95bc5f307107458d13d88915a83a9a9135c462605194b445491223da3113f41e2892a6224adf3074a868c947c8ad6888f54c459aaf))
(k 7 9 0x24a8f112d50fead07f8a947cad0b889293c48f56a9c849e207f689ee520ad94b44b123278885c8c949eda2999288b129689ec869e2254ad346532b0a92661a0e2998c92968c2e2221a2b62222a718caa4f106d32ac5aaaf))))))
(br 69
(br 91
(br 98
(k 7 10 0x20ebf048d36523d8814460ef1095888bf1224a9ec4ac5652d109588a02990695f91b8e84fb362225448846903335fa7c296790f2cd3a902a79495947488a3a9508f3be66cd4cb040ba95609022b4953197a4f495a3288b3532f9)
(br 83
(k 7 11 0xc10758eb44474f9295823e487b057b3d14a7c8989fe77976524ec7791d7fa134d0ea46ca5a29504a5de87cf44ed374f9df196085acdc536764c5152966e7f256ff094a8b4728a94d5e56ef2230f68c143e4a5999192372912b88a32f9489112628cbe5524f52911e77cc44a9221d55315295a2266549229f20a1d652ef24a4cd2968bfd82cd)
(br 78
(k 6 10 0x41c8aafc1fc5692b3315a5fa66918a84acce0f0920ef1099c557f0104dd22ad081246567f5f99af9)
(k 7 12 0x20aad17a2055af910d0911c5aa40ab59a17b3126ead4357e44428c252aa91094a8d51092ec155a05d8499a5117e4cca6ced9a435494ad1132232cd254a554882ab40bb05569524ac544192a4ca0aa568899052c659a4352aa912a0facd8cb0412a3fcef66aa62a0cd41a6466aa44aeca9560911525194354ad13ac2c4c94a212d11294b442e1f3db2a1a754a8bd3049b9159989dc1cf93faa57f01))))
(br 95
(br 98
(k 7 11 0xf14666707232c11831d1fa5687515799a0583291152ae8941c2d4d2408eac1ad860a3c31c1c449836b99c4423eb6204d6f9111569014460e7c8237295aa7c9bccd828d11b3f6622060e2b48f15b35508a13f4284a99a902153354ec1e0213147c1c50bf450ab5f2bd)
(br 128
(k 7 10 0x1fa4460eb508f55d113a91135b047e8812760e60a347c84d62e897e837a84a914254cd4811411755920666233534ee6a9d83af42f48d4886b2f4c1122894f915117999199d8912266b074e9070bd20666891199aa2a449fd42d5)
(k 7 12 0xa1135569196091b4cd529f15241d1b35632bd1520c7112f420aa0c24f99b9399aa2281568ad1414d49acee32a16a9fc6a97a4246a8a15ec660e3f4ad7c8f91f235632a13445e8fea90ad3563268cce2a9d)))
(br 83
(br 96
(br 82
(k 4 5 0x8dc648d9fefd23627b1b3ca32ef)
(k 7 12 0x894648091d89a7a152c52259a7fca42a489466269e99b350549de89237192b62622e94c659b110652a4c52d6abc64ad8989a8c5464bb594767a3149dc659af915a4f45d4488f46e330507e922658c9124f58a45c54a1d0556a0494a3611b98bf4b5883aba37192e8a9464224f62630fabca42ae6d8cc6c2486698d1254a3e6a07194c947ecc45787d4795387c65020ad949f32515220b297ecc5febd))
(k 6 10 0xa514acd0f14647ea2b29408cd88856c4ccd7c8f13441ede27cab4214973e626668ef1a295334f71146b143fc815088f2844c51e3fd43098d88f46c4de2a8da0440c247fbe55a20af9405fabd))
(br 87
(k 7 12 0x23cd52b48926611f1121b0715a50b54fecd2662a5195eb046a882c657a12b68847a267a8cc15821427f2259b0b1aa264a50d52366a8894b1314a956090723c9b8a547a0e41dab135ec0460878b051105aca48160a227b1e307899111f278c1cc166828656669ec7cab44dd293d92a66b047892a3e43fbc59b074690111e54be57ac5)
(br 98
(k 7 10 0x204f111d5ab044ce2245d338384c8f7112022a49988c1d6a46c509f280c1d7a102f11524cc448888f508a945c7d4091778be55a23a2eccc4a51198ab41a622445321033d2b652b560c4c1e329409114c8817c82062a4ddf24ce0f110889948199b0552cd)
(k 7 12 0x6ac54fe44ccd4493a0cd565ab15216895087d2b48aa8411ea19ea621378d9ab158ca1689848494e244a75f211e83a64871354653a4550713341e6a8ca25ab1380af419a831c63223c444bd2951e6b808bd354a9232910479aa7933552778bd35633330ea13356652479aa9ac4d7b011053363280c2d12c1))))))
(br 91
(k 6 8 0x54b344a99a4ee0ad109e9a27f4ac04252d14a89966b141578cb060a2e4f94f4305df1966a9c4f93377883a44848658accd5e1f36119b3d14a4a53b8ab445be628dc1cfeb1)
(br 83
(k 6 10 0xcd080bbd7a62cf425d32629572657a66c6427a44c242667a94c657a4d57262c6c41572fd2b23be2666a0a7e8ef3f44c8fd2e902659e858a0a3bcbb59205120892eaf4990e2810e22da9632c1)
(k 7 9 0x20e405aa7e907162d528683a7666bd18a4e93320e9d58ae4369017e8c50e262ac45b99b042757a2f53d5887ca324ce2acd1721fd1e22a92ccce2b1838b9315fa404c5294b10b1489fa6b0bd296026290758ccd82af))))))))
(br 125
(br 81
(br 96
(br 88
(k 7 10 0xcd41c9093d27aef25a669173bd1b15102235267f866a04ff77c1662891122e882cb4e223c8ba251a4a52d11e8d549155b91708f18d1b1577c0490a2e4c6361fe5b952cd8abd44566e415157fa3624a8d22e9193331bbc2966e7fa37059c846846c54ff3724a8abfdf2082cfcff5111b82d0c0c76111b258abbe52ad)
(br 128
(br 165
(k 6 9 0x2346ac5482a523f48bbbd320af29468ef3f5aa5d20a6a9214c8892671546bfc2a4ef3f4eaa522a29a82a528d2a62623454d14b911a7eca62e93)
(k 7 12 0x11722f5d2a411af94154d7f88d6ac542e5054cd263fd320faff2e54a23277c543be2b336a90c2a572528d57e8b91265bc14f922e8ca645ca94d52e8f91525b9fe992948b9638cb54fa4e494cb449c649b947536671545d1b610da5b88f2e4a1bfcb77c81752339cdc4ba72b909bc860aff4c8ef0ea8f20a3be9aff528fd232999cc8b87d8cce44ecfa77c55aa59))
(br 138
(br 73
(k 7 10 0x45c476bf33063918a9a590548e7e1d47c895a6adc4c4a5236735f99bfc2547d2b422d5a92a36be8c898a4a8d0ad46d45199f91724a4c44fc955b5f2a44a9a2b7a5ca4a5a469f8a10c6d10ea94c6666d5)
(k 7 10 0x2330523a416620f6ef94a344c51a20d138c947292989ec409642934b3d90c4091e4fccdded516e1a2a9528812dc6895a3ea942dcfa2948d568b6c22248ca04b27f09c85d98a52ef448890fb19409613fc1aa6399bbd6ea7))
(k 7 13 0x2a49c9531315319050ec2732a62e2b47d8ccfc172ff8e856bfc7fa34a98991d2b4929a28d09547972a924a49572fd8bd2c89931132f58e877adca0a3a9c95266a6447672194755499ad58c89b88ccbd3f3be365d11d448fd7a87d8ca0455d1747a4c4bcef8dadc2260a4e63a4fc9dd8e32d59e84a912ef2c21f67a3f51227f638ca642a4fd449175693f8ca4c4bcff3be368cade52a7))))
(br 92
(br 118
(br 165
(k 6 10 0x4a4af126bf0b73590e2dcf64f2373f10792898cce3a49494aa6261cc5b9ec6b8da7c24e5204ca249e4f97f017e89354c5c8b9310eb298d89cc5d1b4c6d62dc94c6d130d19cc5cf6ef)
(br 88
(k 5 8 0x13515186c8c83c9489a4b3306391863346268bcb483a4608953cfe2f3927250cb73be631b)
(br 154
(k 7 11 0x3f53923a8c819b394998e475702fce69c953014a62e51d298ccfc4044fbe6264960e09ef941c83ce43bd2257b34839f2245123aaa6333324a1ec97b092341d3f8c83d9fccd2dda21d49f9cc971de9fb36631b)
(br 176
(k 7 11 0x11327317024c7fa1c1e3a1263d8c69dc1e324748cced2f2771396d5c1cc274fe38ce4a98b89345ca3a2e438ccfc24a54be6264c432be63a15c9d1d49f8654fbe44fcef5489921c9faac9e3e45655266cfcc6438cccc9c8fd0758ebbcb7989251d4b79494113f474bc9486399cfe331b)
(k 7 10 0x4c4f6fd1fa971decd0d19693f3f51b94aa4328ba3a898bf5022333f23277c6d2e23a41e333313f8cc6d9a20f2d0f941e333354843902fd3bcb71fa46dde9716e4c5de4cd3f27f1b8cb3413e664ce3a1fa8da1c499c65a0eb1b94aa6ee43)))))
(br 128
(br 126
(k 6 9 0x355290d59782250249d2d3f94c349f89dcfdaa4ed4b19044cfe6a5353222429e6b3f6a83fced4b17)
(k 7 14 0x1231752e8fa4e4bf36cfc48e733307fc8d25a69f20328a34d84c8d176a8bf27ed5117a6957918b0c5c5fc8e7f399a890d844fe2e90a248ba42d1a19fc1d6527c91752aa4294f99086327e46b70f69f829e7e1ee9699cbe424fe4626291ce62eef0529f218e47571aa7c94b3320a528876aabb3f3e8f99684a6469913f0513e5bbe41b49f9ca953b19))
(br 148
(k 7 13 0xa6a369f9ec4fcf73504fa18fe77bfc4664af948c3d941344fe1fcef7f93991a64465f291adc7fa7e7e9de09e31d0cfd0f631bbd1225e320f7470f7356a96ea71390eaa9448a97c8970972a6269f04cbf5127cc5e9621aa90a24ba33250bf2b6862a632f99fa4c9c877d2d2321b3f368ad0ba4e4da56cd43695a29a6d2b6862b6a27f065a695a86bbd1216e652b5f20ff5113f46d5b353bd2eb1)
(k 7 12 0x495132629cc3418d0792a470920a18c2b49f318ff432de131b1aa4c95a262d58c89923a18e128cb55120c713475252dc5bc65f212548e1227c44bbe4248483c66820ef8cc8e3a9911b3be4227c858ca944f9253f9075b85b93caea7e32f94e92524b1319a3fcef899430ea31adc66cd60f211de1fcb73bcda2466534492a37074e94b24a91ce55a1fc4f0ff3f11e3f98c53512ef66c256333))))
(br 95
(br 128
(k 7 11 0x3989fa47359c9fa52a248a9234553a4651511345e6a7ead4426468b957424a58c8512048d8aa751245c1a4559fc64224914693b1550b542966613a859789d3b44fcda44a468d1564d4558594ec66764d49fc662ea59c9194bd17273234544a49391cfc89a321fc44a962b336ab4452912063468ab52a26721313a91b29295faa9)
(br 118
(k 7 10 0xab13a4992555b344c6669f8aba8f138ab5450915898a54a4e2a91254a62e8c9250e3179c9258a8b0a259a2327154be4a29aa948a91aaa110755a526a936921218ba2a8ca7454ca4e22acd522b294a894ccc4551245692949158cb5626d1)
(k 7 11 0x354669aa55c248da3a2468d2ae1223491b5466a94ab8cb440e33952df211a5bd2c2048d44846ce6469d6895329102469aa16138a4aad7c855a0a8111b9a91b82a3446a0b193e43e99a4e92392831d5e26d55091d08d94c6c2ae26294e33911b5291b5b9fd5246c5b838cd60e094a4cab9aa7672810a94660e2750d112ab9c89b4647f1315266a898da94294499569da48af9fc55d3b1989b55a315)))
(br 102
(br 88
(br 124
(k 5 6 0x31c4c45e7b3728619552ff10790a2e8abd48a8329fe26ad)
(br 132
(k 7 11 0x12631a672f25e3fe0f211aa7fc9408954d6d319793350e7e28f077f9594d54153498ccddf1b0afb39259f87f29a3aa3c3fcfe8f2326e35456a4aff9993f27a92bfc9aa8228489acbbe3615e4f29e6324aa6cfe4715)
(k 7 10 0x526370527e50636506730d1071de54c6e922a43fc4c3f96e54a0c1fca24dd0e194c64343fcde2e710594e81b46543c8e6e45e36ef9cc547a9a2508d120e91a848292350966923b541434388ca144652cb4483a7a4d431bbe2aa19c8769c4899de4d92341b447fa46a14c88da9c689ea14947bb68671137a19fc8ba6c82a5e9b9fe262ed4f63686bbd1321)))
(k 6 10 0x919568aa349913255bb4415238a956247334cc244793a0a78cccced4c88d3b456c5502f9132528a58a88ca944ea64ab76b448383f9ab151da53c655211999a748ea32ed455f20ef8dbb5a2b7))
(br 91
(k 7 10 0x45429e32a9099bbe2aa111548e5250ac44cd39918a14ed2316250cce2b01099a42a521a6ac8e02425212470d252989072953e979df1b588a5c34296333321b070f69892a41d3e979df1b768a52364a49f3be66ed129356669310a418428da835782528399b5494c6ddeb11639b882a536f8d9373552925220dab5f999fe2ad1)
(k 7 10 0xa53551d26a469ab0911a4e486cfd02236472908ba47399a9234a51a828a91179ace54a07f9fc5c99c8dab0127297880ce62e276a52673590865948949fc3f9cc97252a93be36252712ba4a52f4d2128d857c26533911e77b5646b1))))))
(br 87
(br 73
(br 96
(br 148
(k 7 11 0x2fc95243612c49f121b0a2c1ce864bcbf414628fb21b0890cbc82d0d633f08e9763247445c9d15908ad1a256a2c9f898a9454a1a5e6f4a9274e45be332f23d7e42d1558ccc8ba168991729b1342c858569a3178996e8a2830b068a556f159983891a62c5c234f71342cda22c97103154887d12b0525c34682344a282c9c9e86b415a30b12a5cadc448da9e85cd063a96b16434b)
(k 7 10 0x12af94147c8fa3e52a8d1013e9054aa643f483c8519a0913465177ca0a334629a244cbf8cc7419ac58bbe44661705a2a0485a0a1d49922b4d1a305b08bf2c48594b80d162e44d4b10549521a5c2c0d128c86168cccea68f0336832146616808464ea4862ec50ea2becd9594b8bc2e3a464464ea4862ec5405f249d192872115b394060ab9))
(br 92
(br 153
(k 7 10 0x8eadc345195b93227266a644a9095899ab7232ad28c8c133195692f2fc40933217ea249595a2a7218c8994648cab65e42497c656ef92322664242498c95214a8ed5f892a434d24aed0993993142cb56307)
(k 7 13 0x125485130b72f2327c9237692385d4cef1f2334b10434cc8483c16172b1f24bd324c4f9131534f9909623e60a9f5b9291f221929414b6ed568bf12290d3476cc5fb272321c5199785b25e8b8bf8ca0aed568196424a97f290bf8cbb425653057e8988fe92a32ed83cfc5f9211c50b4c8a924b4524454bb494c2d5a27d2b12b94cc4f95b8c501c4cb1790c2e0f4b))
(br 102
(k 6 9 0x424829150e3193e55258876aa4b168adc205f221aa5415a2ad24258893a470925a9cb44a696f2185919345da2428eb44f908928c247c8ada092f68c666699)
(k 7 11 0x2b4991326b212949330528a45556425230d31594a5453515949534350a22b2936ac47c87f21285266718384fdda999fc26a8ca762a716892922a24652f956afc152ed2de0209583aa42328aaad6e12599a42ab45e0e817c88aa5476a52ad2662ea421028523a715f92b0768890c5c90aac869c42671594add62c5))))
(br 65
(br 96
(br 88
(k 6 10 0xef103171318290b45dea2dc8b97a66a06435309193329c069e294c52567a2a44862e80a0b3932901103154151245d0b7acdc17a48934953169e314959e921101aca63330c54069e9132899cbd1329)
(k 7 12 0x56602bd27256513050919fd337c90b8293319a8ca0b0b4690b29d7a7310b4051a1d56e1f29ca333d2321a4a79e8eb0b0d23a93348dde4862f1529e299058c90568c054a8f0f9629214e42f64282c661611242d154ce32bd53a04484ea82a024758a41482c048cb156eb912a0f6b0c2d025844aa0a6f46919404a70999bcca232fd40a257a41445493a9f0b32893c2d1568a556f29))
(br 91
(k 7 11 0x434c5405152a691c2c2a4d114390a0ab9036ae6f650e42b14fc9c485da62915589054651515258ca482ae4fe2a4668ab90a0a25652d10819099a82ae4485724e51594ac617631a25c880a2a40956d12e4d623a769f283ae48a91d536124550ad14a88caa4769094a8ab3b51552b4476ae59a4852911522b293286d41d729f25284881195298abbd6333)
(k 7 12 0x55ac4488ef1c562bd232b90ed7c9521c5622ac38aa48c88176be43b51513350e42204ab9cc2d4ad1216368fe13538c552599829a5ea766654e167190ac59a2f4b111999bb466962828415625ed8c40cce430b5cc1c5483593126284a046b44c86021215ec058a0c540c84859db05112629daab0d62028941e664c4329126b25c4498a53a064242c4c522ed82af572fd)))
(br 85
(k 7 12 0x16318a16f052c60211d46507b7a3c4144a54d809a321b79edda431622e602859da315153b60e17b01098a257a41572ed1425c92f80b146288941d730b7e9cc769621dab933533131624684091976ae4cd4c8a922c589da6294c7c8b9a0846ac4589f2c5aca6a769ce0e4045490144af45090754b14408734498a112bf76ae5fa090c66a6ed2023e92a62a2d6f33)
(br 77
(k 6 10 0x98a0eed252b14044c8993e6a6125486a6b12427c962c50cd58c2e0e15280af5fa730cd56aae4e507b182c657572523be42808b1132cd9c92183d8e1723)
(k 7 11 0x14e7b04aca48f60a0f0b1077682b29990c1e1753017aa7608c194c665e0eac118266a64389fa5492185af51e1325ea3c858bd92a060e3051922a76b45011daad314948d176a026294d6f330cd3453217b090911c57a2058af93455a3150b55c62cbc5398a7b15342d1e13d44c2ca708d49652c53da041530142c85a02b547a958313)))))
(br 69
(br 153
(br 91
(br 96
(k 7 12 0x2543892a2fccd9caa4329aa9f09f23cef336322643be7a3be42669d5a23bd2b0b094afce23e8ff4aa4c2427c9f67a42c949f315328ef0cb5f17b214bc6ab3632a7121a697a6aa5214ad58c88f2b25fbfcd58ac041f29f13e77a64ca2fca726502c5)
(k 7 12 0x5ec1c6a97b152645e9aa52c042f55a83877a722b4716ab344a4e2bf1061da6ab3476afce3072963280aa4768ed27c84a54769aaad028ce5da6aaa62a3fd193146ac545692a548718cbb60e0ea4a9df21464144ff1510677847ce59a4abb48c939536423554d8ac054ad120e8c8714e94e486024650127a9085593e5e8162890c2462c740a240d855b154659af9))
(br 95
(k 7 12 0x7e9ab011aa8c9a2ed015694c257b017e88ca12bd8d91d46455c245e88f4bc97cd6268cc05aa89042aae36236a111a5ec255a11aad1124ec04d113531935236020ab651615059aac98451ce3318ca85ab15044af4408e2ed17a6a9da2f48a99ad5a4a8632234d50c64eaf612455192348cb545489d2ae32ed68c1c46d1d4f92946849a85aac1)
(br 96
(k 6 9 0x97c647fa4c4051527a3ac85de4bc8f8ca9405d31903538c8cd204a5478a97faf48ca1642cf210b529fe6b908a918c94a3a5be9b0b8991927a7f1de7e9298c9473fcc6a728294899aca8ec58da0e9f)
(k 7 12 0x41c80b548da0e9f0909f3074f8839f32f27d56c50891f2c51ab01978ad7f87508ac26268091354a251e0549fb0940519449f32f0859fb0911319509f20e3153e48da5e7ea2446cfd98a2a8154a3d4e113014648a9197cc9422642fd050c547e9528984c6c7c93d8c90b274c590c1d3ebd))))
(br 141
(k 7 12 0x54af48c897c6652c115268bb48c890a7da22dc90a7d82c517a3545494238af4c18a8bd768bf2a4d13058a12f8c952bd11994a0a465aa25f195eb054e730a7548a5090a9507a9bb5a20ed97c64538ff8ac257a052c156e7f129a9a9d822a45bb444f8ef27d6ec162a0c09f8a8a953c245092f5393f195e8548a12a4ff155f92113e4c956d16284f9fc77897848a7e8f298ca9c147a5a7e524cb158313)
(br 147
(br 137
(k 6 10 0x1f2464f956b142251e3553ebd1090fe49be55a13b152844c5da8ab444e8b5292a198a2b016aafc6a8d52b5263e52924c586530b0c54a69a6a8a1224adb090a7b0a585a3d3ec1)
(k 7 11 0x2f45eafc5a8a15fb54c111e62847c2d820d176a168f1829f0a547890b06527f5ba0c3bd561ed82101489a24651550b546ab041ab15848c57c982ad5f87915b050e2454f94e9aa86b3484a548aa022b5f268982bf152689f260a7d6e93))
(k 4 6 0x54d0b0f93455a3bcff60c4c4f9213f58293))))
(br 75
(br 85
(k 7 12 0x3144660e9088ca42a7a1ac6630b52e490b153214e76ae5fa51c97a9daa73119484fd41d721332123280a42fd62a4c1cc3f5212e602485626290e868982f8fd62bbd272703b5faa95e9a24649fbf4ef0cd3993128f1989bb5721255ec242b57b2915a668633bd72355a26d1254d9df21075689326aad562282b91332109990ac43355a4cb458b1b)
(br 77
(k 7 11 0x21a7f2428390992a3c318ef91ab43fa7ed516256886ac491c05aab512958b146a885a4466a842536f8d9aab114248d5358c94091ac5aa6393c051e4052521458ab458a02d57f8a10a78da1709093a25ab011239295a247016aac5debd)
(br 73
(k 7 11 0x10197a7e995390758858ca4455fef956b14569aa25f212b484a324a60ad520afd20b079f93f15a18b2195cbc4a5057ea0e9fa5ae4232c5405152c44be329096329287059f890bfc2e63a2e4908ff484918996329628859730583a7e96c1)
(k 7 12 0xfd236b10fd4ca16bd20e484fd938494ff291352c4feed8dae4214fe85890c6d62c10295825ecf51e18ca90fd54a32bd11976ae446652c11325887ea649ec597854af4b9315fe3144f61228632bd0812967a978b120652c17791b35490a362c499448279da94a6632b91213d413d0276c6532c51194c844c25196a9fabd1298c9298db067ea7))))
(br 141
(br 85
(k 7 11 0x4bcff2fcd1152688b5334a93fc8299b3f5cbb497a7e5492116a99242a15c89cc75413b4a91329d1feb568b14284a95f86aa8444aa57a274b56891925efd1323f56b290fd2d60a4659a1ab354f9deed5c85ca824d4ed50c645cc842a4cd4cb458a0da2a6670918b210689b67e2669f18aff83a6448a4e122bf4d8d154b556273)
(br 77
(k 6 11 0x3442dda3151523fda2ed1a25fb145a84654254c5454bb4a75e8d16288f0715f96f47a2420a4168f0917f296a8cd4c9b56273094b55620e2255aab15f8d11a2992c58a7f)
(k 7 11 0x16268a7441c7576854a327eccd3ab9172588b154b142a4c558b0458841c894ca75720d14654b15262529ea3141a58b153d4bab1609fc5488c9531513248466cc50a895e9196289f8992c4fe891353b43fca67f195c93350d3f232484f5acd4c464fd9edac225198287a97532174f55893d4554a7f60a9c5c8916895262852bb47aa0eb11631512a1da8aa52d158aa4484b14752922b05b7b04feb7)))
(br 63
(br 153
(br 73
(k 7 10 0x304b112a484956097258c1c2e5296083554258c54a51295694a58b051e344ad13a609aaa109d90a2a84ac4589dab983afc3fd8227d7222ac12a4f21527c932854252a30490c1c3090a54c247f8d531895314ad3465315588c1232f94542c4a9274d58ad7c7ca2aff6684e9d46098c608b18aca57eb7)
(k 6 8 0x14ab93140bb595894ac11721630760a7c84a323562ab79fe2c43e52122ad166bfcee1625c9156ab053eb7))
(k 7 12 0xb916294894ac4e642c52d8572c1142254cd548a6ac31548d0d588c12c4a9434ee2c4584b1949615cb053eb706a95a7b5c9822e4b13f4529624eb54479726a91552962c11625c9822c5293698aad5f860d0c609f276a023562b7b1822c4bf1319ca1acd219dc989824162a4150d1f3155fcac172513e4b69f5ba4c424f95693f6a87cab58a1cd235a8fd286344b1247018bb557e9b))
(br 96
(k 6 8 0x203452e4a6b55292a48ba0a2d491949aab10d62146f48e16217214cd624a4b92824862a58a3d269f)
(k 7 11 0x162bd2e43e5565e8ab5c94d26d6a991522ad4d62841480afcf6414bf44a6c809521ed422125f9ed12ab5e8ed0ed98a7c62842af5358093576876a469a3b662ab5cbf480901588a122444ac426c8948c0556091988b142c85bb69aab5c8d12e444d332fa242468958a6d6a45445d3f55c0480ac458a02b50ab24e7e9188f8aa757ed5))))))))
(br 89
(br 133
(br 87
(br 96
(k 7 13 0x464fd4140da5aa644492a8d2f602272b5829fa2028ca343d5053a86f4460299a29cc92a7a44e324953d7e82656b211325e91b1311a95808932c2a59ec809a34382ca43bd1d16b053a88394e68c15260bb2125a4b69b0125290bf47e88920e752ec1532b906f4c899133131234cc844cc149486f4ca54ea0de9920a509327b53841d2b0112a5c88568c1526d5)
(br 92
(k 7 11 0x951bc4aa4c44e3268bb49e8a1d64bd90a0afd07b82890c15261ed7a0854e8ea449bc2249576a9673121a59ec3da4d330706b0d72314e3a9bc4660268bb532214908a59ae46378346934b76a64f6404d12031312e4c8545323ad5c5d42c841950730a5449e0268c1526d5)
(k 7 11 0x48ced0f57e95a9103dc1d3a48494bf51224676a75294c86b1192d4d7236ac0452a4211952a429d839134155a4944a50d9684953b3376c4c76a0f21415321269d0a2a522614642991320da549574ccb422d3249cce260a2a504f3da841ec1950b5735845d5c9e9990bb44994221e6f24e934cc15aad1)))
(br 135
(br 96
(k 7 9 0x12f250999ec149ea322968b25e4aef16e569434bbfc82840697211de809fa6b20b434cae4415121df254a9234c901495261df3d1df2528a3ec642667a68a3244c05162334327ab527a8cd3c4ca327f93d80c952ed5)
(br 106
(k 7 10 0xa124a94a12b110958858c2513012325893d46552b71424c91954909485194042c4939081327d2be5d9ec9603434bae44495207b9ec053a23476aa43d8b11e6869d39892a32ed41455e76294999ec0516d1)
(k 7 10 0x15a494f57e89d20a910734ea856f091fe2443993a994156e7ec044e945769fe092aaccf0956ac43b52220a913995a1e4b108b76ab43a9da0797f9d516564912863d9212c47e734ea664a1cd2108d39ac622d11da2d5233fc8cbb5434b84c880a434382a743b5625360a915b93d4945b92f291322f49939c05fab9)))
(br 75
(k 7 12 0x7e9ab0940414dfab916b3993d495016a972c11ea35507908ad356123f43b53a992da849ded58089f50d1f3b47697a4850d1db012d71f4cbf49288096a7ea43438f837aaf2177b542663e126991aa828934c9be43075c8468acc95624cc042267a928b58092532ca4829010d649c8449bf532b91210a749bf63e1332177b55834b)
(br 69
(k 7 14 0x20288bf448532d11114cb043f6022944152699689825f1052423560ab768880ca468a0305355826f05ba0ec13790108589899113aeb54aca26ad43b442ba24c7592a64ad355a26094c0d6994381d501aba1d8248445521b7921aba1da3071820993cb467a17b013045289c90a6b4cb4642b77f84a85bca51a46490bfc7f96f294c9570ea6712ab76ab05df33)
(k 6 9 0x17aacc051116a0deb580b541ed72fd03d9fb114c87b2f8de24275414b12027a9ed3ec104cb0480a767a304b91325e93b0190868932c11729d82875264913d448c1562b7)))))
(br 137
(br 81
(br 104
(k 7 12 0xa9234266322526b46a744a50f46894c3daaa722a5390f58c14529624e8b12949d0b56a962639a83e8ba991e26aa9417532a705914471528a5175329d8c887ac5521ec4d4d65fa3f4b25e5fa2c5fa3e27297a74f125ed59986b13abf4beaf3b14f0f46c04829e22e4b13566a35452e033313a3560294c3c50e3e4952987bc51a13a6a9e28b1aa5797e2a6ab9ae1f3b8c93b2971f2fc2c4a79dc3d52ed)
(br 92
(k 7 10 0x3a879162851d67a414f142512ef1621ad3e43c9f7695247d293b4265627689921d4f3d2726a8b68977d2c4047fa02b510f58a9ced9a82d60276a95522029929c87bb6333b212425de20a99464ef4e884c66023bcff23226286d2dded5539191cc77d2c8cbc5da7b)
(k 7 10 0xd58481ee028d5aa245291a9d07b4688cbc54a3c5aa235420f19da9552ed03da356a1ecef4c88b1aa0d59aa251ab52322348b44857c64d69980919224a90a5a25de8c9ec2bd0f27aef3da654e3bc3fc5b44a9d62c1)))
(br 87
(br 61
(k 7 10 0x60bbc849726886aae4c1345261aab93444cb054f2917a4144ed058cb55a224d0514ef960c54469090e3075e896a131941d7220e48e3299232b96a844a348ca9c4d512b5044ad64e2f632224bf46d7582414529ab351221bd32528993553b1968c041aa78dac789aa87cee32469deed)
(br 69
(k 6 8 0x931da24e02d51a23b55a40443602d14c8f917a4692701608a7454ed0c18c8a5265a3016acbc132f126a9db5602132f1152d57689941454b552707)
(k 7 12 0xb9498891a2935684152b49ae41d50549b45aa1122257a46c0444a9c415726a8539a2712527d78a4d825b0ad355a25c9012029f1f282a4d824a41aad18ac145c982f90996a844a6582304d503e946b69968c064e0c14c8c15ebe50504ec1d4a25cf1215322672f5c90141d7a2658227485265ab3b8c8b9172d5305de6b)))
(br 135
(br 96
(k 6 9 0xd51a2ff097469233fd326b08b80899235a21ab013c4ff99a24928ff4cac4354f1338ad29a8ea52f192a4c112589265ba1882b5422e6a54bfe5e1aa8923277a2cf6a7)
(br 106
(k 6 9 0x2c4aea125a89922517011de4c9294c501448ed54ae44494e0f67121294a353a4f494a74ff252ed0b6a7548a52a435a741ad4a4c86b4ec04218a9c64d6ed1192a65e2333b3da9d16d1)
(k 7 10 0x13b1908945c04389010e64bbb632b90464d69722dda25c76a1a8b80b4449d195c84e962ff1164bbb5a3251da15697588b110e459563da5e2ac4e9ee86ed68ab44e87895623446cd53b011322c48d232994e9337889accd56ed68876a4c5493b38ccd7307)))
(br 147
(k 7 10 0xb534468ac49784ebe5015e9a2990558f7014153a2745585fa24f7015ab54588b59122fc5fa256a7b80b04222979acab4c82c60ad156882a0299202d1202b560a5c609056a87cab44be0ad11e22532f2fe0ac149838be4d12b4d54e837a749494582b4429455d4586a65a3112224a65e5fb04284993045160ad1978a10e246a7499aae284f6935fb56028b)
(k 7 12 0x49b44ef0ed55926bf1a24642ac9e7fb45323e55a1fed10d14689cb44bd8cc05aa404ff60cbc404c12fe32404c12fd527799c2748cb549e0d19aa3468aa5fe234355424eaf47691a54aac8ca6a935fc1c5691f3e5016088086b38a7e0e305de97)))))
(br 145
(br 81
(br 88
(k 6 8 0x107a59014cb0476909276ed9a9092656e43c266970d77ae49d91f2745bc3447d1b297a887adc46d2c4367e4fd4b8f94387cec87a6e02d1)
(br 118
(k 7 9 0x9b465ab01034a33016aa84a904cc961e434f1099469534b8384c9530d06b4c88fce54af12764ed1226d32d50515291a4648d4ca7602d101331984ce487bc4f623254c7e7627c43aa41d45b1ed1286bbe96b9)
(br 78
(k 6 9 0x80ad47893b113092d49980b542128fa6632265de4ed29424995bae44f89f808405078cced4a07b80c6532233074243c676289331f24a86a1f292961ad399da522ae9c844cd6966b4fc051ad1)
(br 128
(br 53
(k 7 11 0x14b468b73eb048491910a9cadcfab914a444d51aa94b051ab510f27cb76a842adc47d0f7897247d5743dab3b5284d6aea5a3e87bc42fd1f43e76d54a51ad105947d4b608ef465720793e90ab711f26cfa2ec6443de25461a6aa35a299)
(k 6 9 0x235aab514a6ab443451a5296c5c88dae88d5aa124d48d689ec3556a26487c44d568a6c2228911aa95a8a5ca4ff6085a8faa113d574fa5ab04996a95d16aa952d7275))
(k 5 7 0x1e2b922278ad446488bbd82990d55cc2441d0f78b4435582849a315)))))
(br 87
(k 7 13 0xd13045c983210f960a54bf15a6a835c242d8d70799a74688d12f55a21ef1608f16ac548c9f22644ab557241da21aaa1344a95fbb46a84991a4c9076ab049b4a894b04284f61d4d14db557e093c34f1688ef46572992524f8ef465325eb040754a612712ae9b4e94a126852558225c8ca4c4ba14955c8d13bc9b267194cb54d701)
(br 75
(br 165
(k 6 9 0x7795b291329d093c053215238a750d83b44778a983ae494894be5015cb0458858b460e2a6121724a8713bd625b04cb44e241c2665ed14693d779ac8f8b15ea6e02d5)
(k 7 12 0xf12e5826ac04868a1a4dff2b17a2c5aa9b121848c13562a445091a30d588991e25cb049785b9d936d580c9c2d8ad4d8993543c525264d14268626e0eb18f8ad15ab125e93a64b91323c562c11273bd624cb54d63046a8a95ccad270f))
(br 135
(br 57
(k 5 9 0x5493a2743453307172b71014e92ad5a584ca6c95936b758c7c4c9aa2e56e6b)
(k 7 12 0x4cc347c962768499ec5b8ef2dd326b80952b909d1de9935926d51360f94246abc56e7b17a9b8f868a64b713ad51014cb04d60b74e952b9132c149d2c172789c4ef0f14c93ab735ccc5c8d12f4ad129235a2d507726e024f5e258840525ae9847c899cf50780a149dbc572b74e8b923493444ad12668b5458926b7548a916e952c42e4f14a47c9aa78a534b37a4d825b))
(k 6 8 0x3541eb094356e6aa747a9110d6b73561ab10c1274992d4f62fc2fd6b111de2fd6ad54d8992dcd701)))))
(br 135
(br 92
(br 118
(k 6 8 0x7896a4892e711aaa91524ba3224c2556b51156415261ccf69194bf409330ca696398771ec829cd2225552b7)
(k 7 11 0xd520b35294a094d12e997c84ba660a3544bb04b72a4608609f4994b952fd94a4c41533839523e5297e87eca4264d6f904b1ec5b1ce8294c156e9d0f98c8f941499609056a89790ed54151913d82be41947949a5e1ccf7297e8a920a851f282a44245f20fd94a460a735ba9c6a8931aa83a5ce20a74896c489cd6eb1))
(br 104
(k 7 12 0x1ab5b14a7114a4a532505354a4ff6aa7454911354f53fd2eb108c8be99358235e3071322ad5a9723ea920e9da48d515241516b7ad8872c443ccc08746a2c855684d91b594e9224a52f12e42d65326b92bb476a524a4ed978ff889822a443bc5056a891122730d582a2d6ea7)
(k 7 10 0x94ac4252ed22d2a53aa45384ca669d0fd43bb45ba9df21fe94ab507355251aaa758af45885b952fd5384bd53291524bac5fe264a72227c93294a0a9308d5686f4a8ad2364a53ac5e21c4951423e887416da1e3294a92992a4c4c52a92ac41b47d7882d4fa98ca49707521e62a97ea9daac1)))
(br 87
(k 3 4 0xb91e235449aa5a315)
(br 75
(k 7 13 0x8a8b976cbc3468e8a9db3f20e3e5fa2b456c1486c4478c1da22527316249e0af1609071a23045392746526d1a28a716253b4642222895ac144444ca4ca760bf5aa07ca4d8249dab0541c52dda296ed4997a5ad32fd5cc7c3f44c982888c14450549d0e5206d68c35114856241c3461aa93f5daff)
(k 6 12 0xf53e48893afd16a5885bae53b052227e89d2acd53c4909c52525445525769e2152ab88afe0e12a44521389fa54c1c29e223449eb77f905444464f94ebf64e8b)))))))
(br 133
(br 85
(br 87
(br 131
(k 7 12 0x1628989966c442859b191137689390ae458a0a264836684cb3642091266ca9593e45cb53989b449292544e7244e5a08f5ac4d254b60250c45d72930d1458855be2f1390d2c54835c057a12aa110144626a96291124a8ad2d2144da240480c4c428e7215c91548462c444293e18a6b1db6f8bc05621425485f4cc446897222c8350c659b33)
(k 7 13 0x2541dab144d8b11202405aa7e8b11eacd888b12e499090cad72fd20224d72d511354962132f566c46d297202355626698a215721216291166a8416e758496a4c889a6450cf5dab912284a42266721ab13a589966b44f64047698a2d4995cc84286ed1de58a268f0ed899ed8b1144d348087ec057a2859a3541527541adda2a5162688cd88876a84d16a8a12a42552699b456f15))
(br 75
(br 92
(k 7 10 0x141113abac48cd0ca191e7f9db250ed47848525a1c061e0a5a1c8429f21a1c3dded51264852543e86fd08cbb53e3b519879fe0909db4b4c9cc2c61229b35296434377c6c7f93e928a0a268f3fc0bec54ca7e421da9f3fe3707)
(k 7 11 0x4c90f3fe5227d0f84ab477a4a89919549093d444c92d0e12ad588b1242fd16244b542d52189c1e02bd14e29e5650e4a29b4377a0e48495a870f66a2619a4aa271154889a3c1272524307a5a66024943fd4ead1de4991b7fa644951e2968dbb53283c84266963b5254860f011de0be66bb64e1de80d4c449334387c4562c5))
(br 135
(k 6 10 0x2645ec04287095e99aa1076d0ce6b9172498d1405114589e9730948454c44252d52a57301a6a242f4cd8ca0220c8b2a4b56891940572a5162688a93456e14319345aa152c524a7ab362315)
(k 7 11 0x5ca7d1511976952628d12956a0a5a1b452506368c1dfe10b1541c2251568a4a33448666a1b460eff1525a8918abbce71b08f355123554a1ff33838a90952b666ff3bc4564e3b66612a528cd83ccdfe14a8377b456e46c83aa415aa18a91344c2489844d134d29e44dff0799c057a11388a84d11a23bc9544e22890b768850952cd8882e902d177c540d1928798092b3307d1a4bd80c4d1e4cd134fc1d8a8b))))
(br 77
(br 102
(k 7 12 0x56884a431f6a9deb10b16a8b14155a4556f270a18ca224a51146522224a541e42132830bd2c4ed91a2a839cd3e0e6d114284af49192eb177c6c2f491ac63688888a5284ac55a246b124694b4448d626896c424ef91a2a735bc3c918812655a0dab10ef918b18ab456e2a4b115749d0f91a64ed88888a32a912345632a110586ac5aa28454933114860eaf)
(br 94
(k 7 10 0x24f011422861243e028712e2448aa861224ed525b0780c148c9124550712e875090f2bc225fa2748116aff838a16aa5e032102d513097a9090b594891d2e12979287315e8dc8d324549187fd0e129756892c850924e52d270ca92c252f016a87f24a972bca98d557c060eb1)
(br 98
(k 7 11 0x11b41ca14847f8b52a52a04a9cd6a45a66431124a3388ac961e0993cc6dea1194852254c6d0f242af76b443da0e4bc045b92926444a3c41d1e7f99e364548987880c1d5e14988bb488c052510e29d2594ab52eb1)
(k 7 10 0xea9f8d9cc88849e0a779cdaa89236a51aa24aff0ce3abbe361531b1ce1e3555f2314258a0249439a843fce6b18d915458a120e8aac55e4542d5fe779050ef91ad4e71b22a5a8992c51539c3c4850552a2c828a5bbe4625436ac43bdab058aabda2b7))))
(br 87
(br 102
(k 7 11 0x109464d1212264a52672968ab43469a2c429f1599b46524cadc4a9023896212f215cb54224b9345194c8b95b84cc65aaed1a258909464d14c8b11155baa44a4a28ca6622464266828160bd45894d5c8b7688b90b995b446a972abc658305)
(br 96
(k 7 11 0x20e49cd73d24e4bc845c89ea967526652465aa11ad52526aa9d2a22e8f4a4d558c04283534c901267414452a58bd495a0e4495a45c90c1c224ad4f4ba4acad722e4354a5ae60f2109ed5d4389ca5a241c8924293b445cc5e0217244cf45ca2aad12b8a88f3544295ab99cd5e3305)
(br 92
(k 7 9 0x1271a28552c345da5d1a30520a485057ea24809258987ea64d5908d558895b554d82a5c2c56e4c9aa0c6ad3542c6ae99769393553309ec05216ac3ddf231a226642405214a88bc0521588a5a032d08ed0d2babce44aec60cb17a5c860b07)
(k 7 11 0xa92c50513355d3222a839ae420a34d14b4860e993543694b424a28aca52a3d50909e8efa69452a5650936ca49958894c550782b448392a2aeed10788a55524845696e88a0e6b11594854a3e224a56e83a55a2454d111e21a96b465311252b72721da8f4369a405218bc1d62c5))))
(br 91
(k 7 10 0xc141c4f4f22a4c14a89f4ac99588b90a24cc959aff0d1405fe3449977a0e27c2524ccad074abfd828b1425c8d11294fc06463550d3d5058a92b2533d0d194933010a211e5128532f517222e024a4b968c1583270735c850972549d4275725895329080ae4a91117a9decd28a664641414f2b49652b10f588aa62a22c459d42a65645ca47a84a99e56255169917280c15830f)
(br 96
(k 6 11 0x23e7fa5c5c92b7f9196a92b3595a404b98281e47b7aa0a813fcd54590520ab920ad53fd2f0f0ad7fa0a94a024157292844dff5741c408fd5c9fe839fe664147323c80880c5cd182ae64e9f)
(k 7 10 0x2643bcff99a1e4a47fc252ead094d2d2ed5133335a241d113355229694a5d622230f252808ad081298733fe869987a5d4ec51073f8a91ce1e2570f0ef4b0b1849da50e0aad10587b542967941686fd12182c1d2eb9))))))
(br 85
(br 137
(br 98
(br 131
(k 7 11 0xf927cff2227c97a9a89a98d2f4793e15240af4495e22daa980a32ed0811a542548f1485352df4d44c457f331a227e32344999084f9feed78c6c459623b50a1179cc04f124a9cbe449c86961525ccd4b1022edf012def9a693a3e6428599abc5ea9a8e88b2166a4d499a2c90a3a40a65f227654e6b1908b8ebe5db0f)
(br 124
(k 6 10 0x1212bd433d2fc40a7c25f33459214b84ace6ff2061e990f6ab945494991625350aed938466a2a692b47abc464895793e4c91e8b99c4411693938810fa8927c44cbe664c445a261ead)
(k 7 12 0x90a5d32b90992b52eb10b12d513111da25c854a487bb63625ced0225165aa065225ddb0f5685aa2622f1076bc52142932338a9214992b61e494ad076a4ab9988b11629990856ac451e56ed78890a65a31b1214c94d68c452eff03b4d13dabc93a5e2301)))
(br 92
(br 119
(k 6 8 0xa315a9706aca61e2b44d61f1b13256ca52ea715e3446895b8493d78a254625290a64d10ad9a8ad94c252eb11460a325e6b098d893cc5aaed)
(br 84
(k 6 10 0xff529f243c5aa5a2066687cd4f90af99af60f0121e4b5297f8849e289478772fc9f25aff12b87a364b51915e33cd43cd36668f8388cc1daaed)
(k 7 9 0x1013e42df4d808ed08580abe0e2bdf33314e4249f262ff76c6c4b8ad7c82652f0524a25d5af95882d662d58088f0737cc944796a21e4fc952ead13184b55db27125264ad7c90f20a87a5d4e28cd509aa8caf99c1e02099879cc87a4487a5c2fe668791b43e6a4cd3184a8c83abddb19)))
(br 94
(k 7 11 0xa78a9db1b41c99aa418d227793a538448892a5428f1355090f10b338cc1c25d0f3bd22ad76c242bc97478af838ef6a843c16d4eef84a5d5ab11da4cc8cbb60e1da53a2c49d629756be4549192a444a141ac6342abe661528f1525d1622e898a2c6344a161e4544d5195093544899a264e8b089459222251b0f26a58abdab01)
(br 95
(br 84
(k 6 9 0x2c4999274ce22ed13a42562223338093310911701466670776a14296661e333424d11a2444a599c051222444d1c57080a32758394a16c7318d1144ccddaa3)
(k 7 11 0x84bb50150963331da3b501998224f958a3c578a14548945b54455e27cab5272726684851a8451ab52680844a8c1ab334586accd5e55d3351a8441e6624d3351ab5da107295a2a320e41d4228d3344b553b19085202d539876ccc91133838f6d10a13450141daa244f956a4d1610976a842670150b542253347ac55e1db191350898bccddb091daf914242513010898093320f4b76b45468d))
(k 7 10 0x3fcef22211a52a228951835a344d61e896ac044b8ef448896aac426a77a2c975688b11b0f10f44bbdaaa7132549a22648aa0ea1344a94e8f92324aa648caa4849158c8a94653383a842a60ed17688f2a423ca384a2a1329ca128d83a840e64ba360e23546d10f91269793ab562cd)))))
(br 98
(br 153
(k 7 10 0x894c4988cd2a4485168912f2fd171588bd4888ad215e21cd12525258a833bc4732a662ff1195097210b111fe254bf88cc552fd08f788f1121688ed2c5e36d2f8d126a335daf19294112576a82f14852a24226aa0ab287255526721e4f9cd7307)
(br 57
(k 7 9 0x44476947888a1ade1ef1131878a729b47888a73462af51a25a8a15b8a94292521e58ca4959dea3c443bd2bb1c8532ff24a4c899a090f76878a42952e6870712e5084ca8f413b476c45520a74095226292a056b2925298bb572fd)
(k 7 11 0x3f43f48cbb5530705f7a9fa3f495448d13c52183a2c444ef0b15aa1e90bb61a1e28cc3d21838b94445cc85fa9710a4e9524488f3fc3351ea92d45496a53338fd44458bfc265fa1e5fea720e173217e9ff470fd4c96a3fcef6885c9e2335a2ff172fd5398d2f4321e345ea7f8f13453a5484454268bd4f1152fd090bd5327ea24345ea78c551683)))
(br 118
(br 92
(br 81
(k 7 9 0x1ff310754f8cd3c51f070f10eb0983aa441e1e4c43c6626b7fadc48a1256d334ec9f9ae62fd13e54c77878a1a6289266879fc648e8da7e931434369122a4eb09ad84c4f34d11484a325351d98e0cd6ef)
(k 7 13 0x2a448953330a98386b418990ff98a0e3fede911528fa18613c4b520ea99999c50e1e778fd3be6216a3c519489630d05ba44b5a5a7a4659b09414b0a122463298bf67e2128ca833304ad06670f14199a7e0e7320a84a0e7e8da3f4f24087ea0e9f43c87bbce697))
(k 7 12 0x15b094883bd4719508a12555241d0f0959994eff3bc414c63bc674187fc849b94353c14e69112aa9107879dea368adc20e95465324655220f3f14a4660f0f20e92bfda226428e6309028d1f3983b4562cd04960e4fc39c15faa18c831a3c9f0fd508fd8ca9c9889f0cf3f43e3283232224b19ebbe12bd))
(br 88
(k 7 12 0x24aa1084d1d3383ae415ad183c144b868881216130766bd42d4e612ecd2d50516af531c9c4545f8d15acccce3fc68d1c50d4e634b87a8f55f9430919a993987ab45468d041bfca1c1d15338cd20e2457ed5398a1c950f3fd2e9b2129892a20e83689e24a51119a8894642c24992d4419322248351b45eaa910943410a56cd61214eff13256c2653434b84bc248686b8490994ae546ef)
(br 83
(k 7 11 0x284435193d5321fe8b1cde2cd07f8cd94a2a9139899cc51513d45506a545b441de971054bd0d330915b8ef6a9cda2b520a7e8b73344551e8b84af433666265050354b794a467e1232998bf494bbce64147f98c90bf4434fd9d87387bbc8c9de1e5217eca52eb9)
(k 7 11 0x51a84ad0419def145c419df09518ff3d666a91aa51b4420cef84af47a92584851afcb7789a21ded5212b71aa4257a832325b9a2a38a8a13c45fb4407320dab075fc643c5095faa412b07848ad255e2b7050912bd142bf84850af429632bf54bf6669d))))))
(br 81
(br 141
(br 88
(br 119
(br 134
(k 5 8 0x2129182b62b09266824562ecd28229c3cc5c4bd067a4c5dab9)
(br 132
(k 7 9 0x5bd35174a428672429e2135a6bc5120db3d2b436bb52eb90ca50865234a19894d14e206b7293b4a19531f4b82e9339a9db4d29a94a6a76cc4aca2e27a819493d4c5da234a127a53bc66b5b448d122460cd61b549ad99c7a9a2a914244d64469024dc44cf4da1133d99c5e2acd)
(k 6 11 0x129494449733d262929721152433d9fa9cb53b50e2473d445254c892ab456b349e99ab994bfc8ba228a92324289252ff4559a45cb533466c847fa2e8abc456c4582f5)))
(br 91
(k 6 11 0x20a76a0f0d284528ed98a1ab0848d317f931849b4a59e828c2441bb60eb9083236125389960bd44690624ab6a16822e662253150a952676a57a8a5213151415c88da4c1e0ad1)
(br 161
(k 7 14 0x84d35114a41b507399290d3494252f050535133d13f318490720f1f0a494e635095a92c3de20a7a4a131f11f84ab45260e1094ba0e7327c468ca524b6898fb460a112878654fd6c9a9133321288c7dea494f52a4717fb34415124144951af15689ec5c992d5eac11da8490782852a0f0514a92a1222f0790a6ef13f8cd10919ad18f8d183c144e450cc4338633b91ecd84bb4e2b9)
(br 154
(k 7 12 0x4f52524a82ab48b8a72e95af52120c6f14c512293053fc494c6f109898dda82a2f09509054255a45c27eb645e6709075212715488931a9deacd1494a42369b0923e236529741dea2344fa3ea494983b360ad105145e1241e0a1314f5db0920f050a7424da4ebc4fe3c505109788ad76c1cc6b9)
(k 6 10 0x8b905689da45e124144cc44225ab098fb347892d7a829c8d88848e9a889948d84bd59a29a94a222248d66bd5a2a9)))))
(br 118
(br 92
(br 120
(k 6 9 0x752128287583931b1cd4439473ac644bc3d9d632990ee87a3e478713f82d96183cb50d5490f07754e771f8ca948683acbd0d0eaff989311a30d4654a1ec13d3e751fe0eb7)
(br 132
(k 7 10 0x244988a948a1c4e535b8a828c87533662810ca8c8713bd2e1c5524643d87f839cc44aa4ea1de8166a7c3bc3ac66c646477a33613892229c7550a644f44e4e3190a19ed34f61226d988631063c87728942752660eb7)
(k 7 11 0x18d3e1ecfe5b8b7a0c1c2de0f050a924a71266865b8b095275132cd2ddde50cb7828b0c7d257eca429413cf64ccfe0a276b0a940e64ba449da52a9b0cfdfa27c51d3f350754f90c5044f9c92e54a6a7f2820754fd8e8e586762a475a9c7e0f1914b368970fe52ce3430ea4e63aef2ddfe0eb1924a3a94a7f1223fade0e27c8727648942112489b6964f16e7310250922528a9a97254fa5dfb31)))
(k 6 11 0x244879fe71255e249452a0f194c90d10738c65523c5154c5195081c54b0d1322661a4fca58cc14264d68f89912a9d91d4ca0a57878994f8a12a499152953fc1da2b7))
(br 83
(br 91
(k 7 11 0x28428440c867a3f632b92524a5ea4a60ad1232689111a25cb563e11d40ae67a122d12e653311195086a9094fe0b3d11a1e2ef4aca5a259d3f3bd727b19a5093d213193d552204d5415a31512a409323aa52204752667a455297f87526492ca46aa520e7294ccf46a91f4c8732a653197e8d10919fc660a20444552751538891d9ea65eac1)
(br 96
(k 7 10 0x11926a8907b449721125d336330511f3bc8fa2b3144bfc4a499a5331448449ec75262819e8a125c3aaa632fd20a7f888bd55223ef50da47d9b058c8a92332927e10c5927687976b24fe8f3d07ac467f1f7e87d3d44f68294bf4535418f92594bfc2827521c7b8fc45de99)
(k 7 9 0x892a444bc4ef20a77a0478911213058f887bc4f594a34112fdac8fd9a8894f5fe3f4828c6414639ea5c8c8ff3f66289409191439ebfc40942fd1fe504d12067a94bbcf64140f73f82c644091950831a5d5990bf43d93d4a6b2ef0c67e91f4a41ed2f3d77bfd32b9)))
(br 78
(k 7 11 0x4894242499355e2b708ab54a18488cc548ca7c83adc2256aa578afc52a5277826e12d52124751294a349a9de8fa95e21099a9078ca7c8d21a8c9eaa55fb447e877bfcfd94838cd484c64fd82884ca484c156e07fa3c1413ce2ff10782c6494a3209f473fe42fd065449fe91bbc91a0eb74c9411325a8fd99c84d11358289a96f074751999bc54ab9)
(br 138
(k 7 10 0x8d07d22ef5549a2a5232548a9232d522ea5788a93544151750a361227c82a95a28908b425522a49529488a52f514a4252b0568adc5054a9a84a88d5088d2955a8b23e77a26234d5929f5fe2dc5bc449d8ef4666668a2ea57a856a2d190a58cb460a088bbcea828ff3bdaa8b1df1720a6ab4512c1)
(k 7 11 0x26a8111b1115278a94ff26a889feef0ad2a5163c56a1fb2919b05848d513e4693d409493c54a2ba7b889131e27b9ac15a2bf1fa68a521d466a6ad18288121331345aa3c478ad4788f182b454a51c94a0a811fa829e2a53fd32b9222829a220a77ad482b451a1e27e91177ad482b45aa4145cbf47ea524660a5d252829fa811fa4a5deff15d778509cc977ec4532c1))))))
(br 165
(br 119
(k 7 12 0x1091316ac1411329788ed4149929427499949da7b688ad34429cd19c9aa8911e4b1a3230d54e52986917264d544905689ad62cd2122c65211291a6482aa67f9093449691ac6724c44c9a2b108798a9ced6a9393543fe7294a7421b31485aaa71aaed3dae41632114f290d553c55fe1aad12522d6631f26256ac4589294b53d4c8225ab314a539439292629ca52d53da9e0ac1)
(br 84
(k 7 12 0x1ff3935429d72344a760a1c6088d29447d72404ff60a1c2e6123c5a29f4483fd4a438754fae4bf7688d538c1202d15884a4d13b53eb909f68a2ec14996c3e4ed1d57e0469429398c548a8938ea52f115af91f22366a94c05828b)
(br 70
(k 7 13 0x9d2c46ac0487a9c509f224aed7892534562cd0499daad7c82766a22672d1116d580afc4c60a4149ca4af911222e458faf93c55a68ca5261f45f92956a2e2a2b5620ff35a641f4ea3581ae6a4f44ad49ca6b1720e5fa2c4982da7d0f44b4602c1)
(k 7 10 0x1093e4449a21d4a524d7f010ad2e5fe3fc5a9a23eb042d51752afe03391015f90160880a0458a75a22c498bb5730704fae42b52676afdf3250963fd624cc3452f1f3b53e252c125276ae4849da4a50568a7c5fc5d26172f9182225a3050f95c89329d82415a3290d160c0427d721d51715b295fbb4f743))))
(br 157
(br 135
(k 6 10 0x94a5ca91ab0113a528896abc4284d17683e52144bb483b44689dd62cd06ac056a464831fdda464d6344991529aa3235bb4b53bae422d4e9195322d123fd013c56ac1)
(br 153
(k 7 11 0xbf2e4769625fbc42a4f1529aa4a49aa744ea344e8a978a9429632d55f82967283cd42154b1914d52aa5724d429552b91324696252bc447cfa46a2a45632d560c044e88d408ad588578ad4fca423562f16091f2bc7f19a789529f5cbe43c4cd6088091258b051a20eb10cd7cae4c19a880afcb922a808529aa8b98b0552ff)
(k 7 13 0xbf132b930478ad4d10b97ca9c4946a87f52b457e4941fe0ad129d83150892a54a225aa14a6aad4d114a4b533510d5295a31914aa95c8f1264688d15ca94d514e295a32f0f152abc2345d4c96a2246b68a7c449322ba4b9e27f5abfd82152b513a354a53fb457f011a2789f25a8548992a34d21c3c532713fcb57210a8d1fd7eed0cd1dab9344fe24a5a9a276abe7f2bcc6494b53453eb1)))
(br 69
(br 96
(k 7 10 0x991fe3e50f789053c65293252829e27f8ff233056aa9c26b297c849ccde23e414b199bc14ff0937c8ad555497fccef626244a72ff11a498eaf91f24de329cc16d7152227c932528ff3c51a20b2f54c829ab6b8c81b47d2948d99ce42e8d53e93346c566a4d44de229a8a5a6dec8ba2214a5947e9a9adad5301)
(k 7 10 0xf13e4509127ca9c849a27cc543554223521285323c512ed20a12f87c750511a3dca5e220b0729602b50fe3d856a248ca74404ed4a4444c73344aa53e0d1272a13d9fc509a27ca751a344425013e4d14688a9f29d35633571fe8091978ccd26bf))
(br 61
(k 7 11 0x4548abe40b94e8c146ce62f010854253e304bf468c12e4bf2129f8c876ae48ab05df571510ff015c901608c13b8b9305df0f1013b65e16a68a2f01a188bc066a1e284cbc48d11809da27e0a2bcbf2027ca129f94d0c84868849b36132904bcbe12ed5c86aa9d82efab8c11828d16a405821da715cd0c948d55c84c54e68c152960bbe1f5b)
(k 7 10 0xa6a533343c789a24cd0f58b34b92527ca0a5894a20a78d3532c115743d6a40444a0299202d160a34669016084bcc7013e573350895890560929224768ca44c142c65e94c244a513331296ac3d722e494a66b117260c146ac3da2ef))))))
(k 0 0 0x0))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [107, 115] [103, 101, 97] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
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
