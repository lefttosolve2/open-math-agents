import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2`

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

def rootR115 : Nat := 0x280100000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000107f040000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val ∈ ([104, 117] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([102, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 118
(br 96
(br 128
(br 70
(br 85
(br 143
(k 6 12 0x11d62a8a77145574a6399863e489598619dc5149e48ace96870a2d9d1ea32ca1f66a0ce7da2a865a423cf35992c8496a6a2cf11a2c4c29a2659939495452bb1d3989cbe54a1cd72bf)
(k 7 12 0xbf42c2fce654c7496a4b0f28b130e69c9532111e15da1a3c87acc81c1d0e3ed07518a1a3c4798ab33ee4220685cdc476a28591d62ccc92c9d7e43143a298a18b1d18b258389ca0ec55f89f036c3c8685a1c41ce6bf59d2c7f93911f43858a1ace1e2e4753e50f898731fe6128c8eafc92a3b4b17e548c2a5c4e0f35))
(br 89
(k 7 13 0x40c610aa2fceaa910e15d0b378750ee9921ca38f9554d43ad14a35f883ccc0be35d5e26838692663f454f9cc4f95a1dc54a1e5e11fa2aa439a7d7e0851cefe9914597aa642ff1461545d104ee224994f8a91521d4e71d26a2264a555fa7454830a7cad02ba1e551866a42aa50e4d51d1a44cc9dc7ce613cd35d24215d338e939496165163e555f841e7615e5e8793b85a3e5551a3c2066b13e5e27e26b9)
(br 81
(k 7 10 0x2fc9ac4c43c1d1f24a106552b8fb20c319164fb2c4d4d2bf32ca43ed1f5f86b20d324d42ac95129d27205537c9c484ab0f2771fa293b19ea93e54a1079c9539390c4f8c66f09e4fc7e4a1292799493939918d3879566a8f)
(k 7 12 0xef1f14343a3c479135c873226b92868fa3d3ecf092a6a794f88713eb9568486762e59e6b1fe8752b2c09bc9545273353ca3cb95684597c7720c4ea1d5211e33d726b52b0c495454d4e64188311f4e9cd3e1fe5c9ec8f9f67313b39a3c4ecaa83548439ec1ae7627d9e0ae3589f30be50e730a94384f9d99e2e4d662a0d4abf))))
(br 60
(br 98
(k 6 9 0x206c711ead11ea90e648d1f47a9c31cd619e85539529313963844ce74511f44d9e3bcdcff53a64495392723998e1f477a5d1d324e49ca3d5aab)
(br 86
(k 6 9 0xa30f651a3c4e66a458c74389ba1c348ea7f0d23ab4d1ec30ee47d164889ac9c92a3f3947aac11e439564a18e438cf479566a08793994439542a527439a493a96899d68a23c18cd3a29a50a9f)
(k 7 10 0x89cd5264cabc5ca8c4c8f99a89111ed37aaac9ea8a9a8ff1f6c72e48f57903272619fc9c873a5b4d4e47c911a68930d562868fbd450cfb418619271f53d15527511e5f889d148f6789924d8e18e47c2c7d9fe47aa55e1a71f0cf34e3ea1cdc8f3fd4e85)))
(br 150
(br 98
(k 6 9 0x33e52910879486942a9cab17e9ca9411339a143b83bca50a44ce6655383ece490a26735989cafd5699)
(k 7 12 0xcaa70d332a6455a4430d0b4d55e558939a69aa8a33cd64d443c9cd361995467d296938f92e64a1567c8a5b4d329109993d1424e994f986b9328871725114985913699132acbf34e4e997aa741c44cc2c4fb4d662a66b50ca19fd0b10b44d0f43b4d4e33c1ae867f42d5e8527230c4e8874798e6b18e558875fc9df2172639ac9cb0c47a5652e0e89d4454cd661c9cfe0f641afc5f972639ae16a5))
(br 50
(br 144
(k 6 8 0x14a2ad6d44ce42acc659525858a31cc539473915727698c711639aac9ca9d8a9909d11ea5252879fe8650e16132a7226ab28da77d)
(br 156
(k 7 12 0x14ac714ac320eaf10f4465642c55c3e86aa98a2ac559ccc38f8659a69f29c5590353996a5a58c730c83abe5e8724e26b258389ac1ca78788f858b922469a663ea310b315320738fb148fc9c9198a8fc2d4abf)
(k 7 10 0x13349c30ca313abf8f92789cd42234baa8ab62ca4226f9488f94e885a64b992d445295e61893c44538d34fc3c564e661c7d0e24a94c3c948e29a9a71f196878872663f2751828c4cd4eab111275293e558b9399471f5f9271733509d18a99a5ca62745)))
(br 40
(k 7 10 0xd33142b526519f41fd7211f0b28b27314d2a5127485ea34ca18d388c9e8a21669d2d27216699864a9d15e34cc55394a18a9316653a1df215e59a4ca512962a9cd28507d49c55966c54c8870a339a9647e727f23ac51866598e32d0e2e54615335a3c8720d7f275287f4d46590e20c8f17acb518ab5fc9d3b55)
(br 170
(k 7 10 0x93a941532349d4a0b34cb146387729d56a520e658d33b8d34d52953a7696870c5579522cd3a18e659ac6195e8352cbc49449d032aca53a49454c8c389531f23f2752a8c24d522f49924d66314a71865ea74a53582757af517a550ab19e8f54a95462a4448a949d3aab23a1d4559391d1a45562a6431435c9d1e41a957e3d)
(k 6 10 0x2fd3d47a947a94aa32ac598c65e9274955623c639565f9646397e6952c2c23d9e47d132fc2acee4197e1a51f3d5294d17f394f434c85eaa914e4783597f25529210eb2525ecf4a5261f556c5)))))))
(br 137
(br 79
(br 84
(k 7 11 0xa28fb6ad04529ea49d565c899a4f410509ee673d6a9415353d27af58d88f81ccea22a1542f50cf9191b1ee66fba2c447d83da8e7ad0d3a02ad0ceaf5558832840f67550bd5aa20ca10539d4f21472f9d542f52828ebee372123e355f61ee7547c51a36fb4688505d3d91d5163683b554329)
(br 147
(k 7 11 0x11b2868d8d52b5466b13551a0c14217e3f254d5f21dd352d2a08d52231b2fc7dea51cd51ea6ac7df6ab2528d8a315650be451956f53b94346d06d31162e4f9398f5ab88121494a348b142504654e91aab3387da74a50aa4694b7151afc216522929d0b29aae5eacb)
(br 66
(k 7 10 0x6999f1b0699ce8a34e366a9e49a82ad053a6aa2451e8685896d4d1b1a74588869d14d598a648fa861948d598d3508b328e59cd543839437dca42372528b29a19451434ea372508e50865a86abd15672969846c8ea72bc94865a2ace6af9)
(br 57
(k 7 11 0x48440d24f912d558a5329427f0bd1d465488599eab928232be53b350655c9414b4654e84ca744c9727555c2c5991b1ea7cd154228a7aa857a29c53c7c7ca86b34e88352b4c41cfba28f22fca5a6a92acc6abec5f967079483baac1d68a92acd32145889d485c95722972511db08fb146b350e9745166a5cd5f28d)
(br 48
(k 6 9 0x9d69c94879a73505ca52f79287bcc446ace6b5107fa19293e51a1948d9ad1417223653519288d1a7699a87f4d494851acdf28da29592e4fb42e5b4b032be51a3e54a6a8d34752d7a9293e66b5d)
(k 7 11 0x8ea5a8111ab9143469a62929d2b23187533aacb985c945bc3bbe53a41cf95594394cd49a8b346b541d5a6253314691b2e54a48d2b2571b475214b5ea2b456994949721f3418d9d48da525c9f28d9a8448cb3514398a35aa1947134c8d07f1468d32ca423446c95357caac217250f3353a87f528b346ae43f9079a8b346b56964f))))))
(br 135
(k 7 10 0x21c3d5355e9dc3f91a938a53560614a6ac0d06cf103a198a548a969a9c106853f88b6284188b10e836ac8450ca552af018d3a4a502775e9294752518b2d4c89abe483ca51a2049aa8294952d543acc419254b5294d4ee1ed4e1533d4752d4a47acd4ba283252072d0a928f277ac8431607292962868dc852d7acd512ab)
(br 142
(br 84
(k 6 9 0x356b321544a48a4a52ab6283aaadea17c7f0fe4990ecf0eaaf6aa8459956678a528a755fa34839f68f8c510343a957e29444aac81b555e2ac930a36ac0d9f41)
(br 129
(k 5 7 0xcfa8a3455a94d514e57894a92af6a845d5c1eca7a1b3c44abd56c5)
(k 7 11 0x28a8107f5194e678c557c6c0af8db1512ab0ab3fa1633d8ad50776795e29294bec578ee59be68a14b2d1ea6a98aa11f28dae9841fd465987f538a35f8f94a55e34c7f146cf0eebf4e8a1146cf0c53594e5990b50abdaa132838997a9742bc6113e1618a4f7aa25574b0a19a6775588d14246a1d664b54e0a550a9c1434b8baacfe0eeab1f2a329d9e0fe9a98aab145949f61427b1674b7ca347ca957e73)))
(br 86
(k 6 8 0x7bd642acf3490f76795eb9172928469a4559e4b925e7daa68b1127a52c55b1455c9e4a2bc4295e28e96cf2ae6af9)
(br 149
(k 6 11 0x4295281acc1eacb3fa9c46cb9529522a54ecf14212544818ce703949457ca849aaa51a1534549440e5240b153210e731ec62a0d4abf)
(br 163
(br 72
(k 6 8 0x53b3d311ee19e46d457252d277cc942cc93b54c5ae8559468d9aa072924a2654e578af7b85a512ab2ba997a86795ed53160721)
(br 65
(k 6 8 0x25eb329c184a5519211eb35559fc3160618b035386ac0d46cf0ee4c4c5a282355263908ab1f455b15161529904f28dee8d59afc4a444cd6ba14ad5428a526aab54894b1606af)
(k 7 11 0x3d5032f8469325f3f93526a7f0a92ca6acf0992a5eb1f3b87ac853510739d4c770a0a42a93ea2d7eab1327b8992ac9e23445889234e6ab5facc549a60f285358f62fcb3398733f91b1fcbf45898b3e06a704c9136740cf642cc54d446e4294aa516af)))
(k 6 10 0x18b294b446d8a6a9ea35617210be579351566ac842e55e5396655cb49f4b1531f2cf5388357843a0566850cf2bdaa19e57ca58b03)))))))
(br 131
(br 95
(br 142
(k 7 10 0x264a52528d166274ab51d2c4d556629495283a98b29469cc9ba52315355589ba927529441a341cc833aa7e8aa90f54c83ed56a93a8ab628832867328d4a29418c9fa1aaca294a42e4aa31063a98a92acd1b390a55492915ca5a864346846ca453aad8b03)
(k 7 12 0x131173390b33a85ca3439aa53f29266598559665ca34e60ab46cc446acc236524ca6b554188d4d4c59584d48598a893a9474c49aa0c5c99d1aab0872cd1a16633d4e162acb362a648598aa59c84396739266a585ca36733526651d539cc2d3f2512b539395c8a52ad064ac41a151f1065cd0d1a4e5454bc55497d14eb292ab2b5492d4e61711))
(br 81
(k 7 11 0x13994d0ca910665a345151a859392ba81a732f11a97d1652650a9a48a99c85cc7c54cbd2d88a941968d9c88d879172a70fba83cce4a907955ab49d1968d8ecd49790b9889c9c44fa1e7f22e4f91b9cc2e5a0879de96264799c952ab0aba49329d8ebd4a98aba586f40c3591e94933391574b4690f2b4730bd2aea65cd2c1555a1ac8f2cd1b399a9535052d52c8f9664ed5347ce61725)
(br 151
(k 7 10 0xd66312962c0c3f9528326a474ad5491d4952962a4c21c7f56b2c4a51a3153213d2623462a645ca4cde2645498a93578949968d0c54c9bc62abcd61c41452649532c50914ca345091a106d58888394aa50eb305693a872f66a2cc949dc8f21d1a21cff44441ca552c3)
(br 165
(k 7 10 0x29d250711cd03448930ee50d4e7340e721fe1de831d54aac8ea4a1aaa988835552a721725a0854aacd515aa484fa048793eab9cc94e2b30932ce6a46b2c3e8d64758a27c5ca4d9628a96c4450849ce5319a8ad4e6160ac97d1a29d333962c94282315fe539de8618aa781c755679)
(k 7 12 0x4ad3922e85a1f2d0e6356161cd8a54881cfc618a19fa1f433b93711254a06ab0a99ab0ccb46c744cce64ad0f4282b48d599868f08d59bfc1fe764d666ab9ca07250a1a18892149d9a8912669f0c247d439ca0627c8340d12ab468912bcab62843eaa6aa0d532919620c55a9e860e69caacd58585f28a949aaa725295a0d5311)))))
(br 125
(br 136
(br 84
(k 7 13 0x9f1aa6f1566a9dc529aa354a54f8ab0deb3156bf17e559663b3ad24479260fe499d49fa481e4854f863966f71e4bf3accc3acbc33c7d2ccba23cf25fcaeda5f08f17d3e5692f12624d66f70f6bf3aae4558c33f8f549890aac6a90a4f4eac73c9461729f29494accc31553a9aa46d337ab1dee83)
(k 7 10 0x2aca31464f9344f92b3984f933671d672b91464fb2c2c8de0eaad2649d63a0c57a1465837b2d4620c528793a8cacb4f84f8eacb2e57e5583dca34facca58599471f32b2c4ad3e32cb98f8b342afc2e4c627cab39899a3d661572113ef741b1ebe8d))
(br 139
(k 7 12 0x314a932c498c541abc62acc429ea2ad8a27c24d8aaf075194c59caac9f211215499649883152cf32d3e20c8eaa441926c55791d145126c59cc85567902346524d7258d069f2bc54ace521525298b3990bdc4f5457c945354554cacb1fea24851d5484fb2e4ea3)
(k 7 10 0x9330caf0e26598b211266195e29452b0c62abcb39788d2927529459b16422342ae4e4695275272939522ace6a5156c55fc749789d2ad7e156bf528af31cab116272a4d5d4355afd8a2aca30a49e552cf6a85792b54a1447906468e22fd52a509ba649359937578af6391d55b164303)))
(br 122
(br 133
(br 95
(k 6 9 0x26292a644952d4ca0c48d338893392898a9311173259388596a7c49d3254c7431aa6548a918e854f8c74dc63aa6ab13ea4a7e8328d4a19427e7520e6e48d25a99e49faa69bcb53339)
(k 7 12 0x31c18a50cf4f757a0c4e66e272c7a185283ad0d3ec7272a1abc9c952143a9ce4f2ab9e89bb1c9babdee0a90c73955d0d468f23e4444fcb451c76ba4b48dcc49ec450a445520a398a450f26e6ac769613ea38d50f31b9fcc48ea36c52634f263371471f9ca9c4f8a0a5b1d0a9559ab0f27e4b525a18d5494a78fce50e4b46ac741034b92a5b0f0996ace54628e2e61e9cc95eeb3))
(br 135
(br 89
(k 6 9 0x55a4441a244fa143090a9d0994289925ea0a5a812ae72d304bdab394c84c90f3955b1411f29daa87888d52ae42a9)
(k 7 11 0x9f09931abc2933990a4e1fd021463cce636ab07f28c358fea59c90ac31a607f47a94a961cac1e4a95580993bce4a990aada61728f618771f21567723e727124e2f49d9a89969c9455ae5471f27230ca31866a97b39186859a89ca0d8a23cf927b1123647847cf2996294a23d0b3969848532d30874eb0d52a7))
(br 136
(br 105
(k 6 9 0x7513f2520ca725eb30539d5322649f4e84793f5331d1b52b2c538794798e23c9f29e372b166519264f9561329f9284793d8d9d54f1f)
(k 7 10 0x41cbc419971b2d230cab5cc7c51847a958e09f51a431f5589327ca5a8ca56585ca74518835557299106a50fa4e86311e553aaac5053a42832a829d214c69f5fc9c419175994e11e20d3a1d57323106a487d1d483aa8aaa0e87275f8b32fc24ceab929e3e354c705f20d8e871e656a9))
(k 2 2 0x31527))))
(br 143
(br 133
(br 95
(k 5 8 0xb322249e4a9f0a588a4e96c745585c8a5639d48b918ab0ea92a649f598ab2e54739)
(k 7 11 0x27a4c9c8a538972a313927c878799c8754fc8413c9f4e64aa347b4c5495a4e4529cc93438a99089f2929c972a51a6ad35b1c13d2604f4fd0ce62428f28c4993e529464e49f90c6da6a71aa2226ac3c8ecb446846b14a4c94d5a588d19525acce50e2732525a9c93987b55463fc55b1cd508f2aec211e43d65ab0f11a0fb615587d11a91638750fb4113e4c9948d7f88d6ace642b3))
(br 127
(k 7 11 0x24ccb30cd31262c693658a761bdc2aca79a98a5485594b3927da7210bf5492f52df22a44c8d3314a9508611cca93cd2450a4a978a92357f29a281f215b25acd0d5665a1c292aeaae86bf938b32aca92fc11e755594e569e42ce5e2accb135afacd0e2acb35fa36731d)
(br 124
(k 7 9 0x732cc65a8c539260f33955966c524a17253a96ba29e722365cd55252ab5f46828cbf52d24b90a35597e5c98f2593c440aa875583ba945c94f3551842a9cb91c5270912154f3561847a869a9728d11e55b15670f)
(k 7 12 0x47c95291354852953b0c92a6a94acc6198e4f89f15a65a1c4fa64659452e5667517e28c9365865d14b959d7d1a186ad27e4e5244998659ae42e4ea6aa9d520795683ba8cb329e72167172721e692754f90f14e9f4cd148792529d3f2914a569254fb1da711))))
(br 149
(br 129
(k 7 12 0x6a98a6710e3c838a96428f15a4854ac3031692236222727131642a518aad1aa3c87988841d94629e642a947b1c06f35cbc6391f212ca485116a9294bd4392a1d1a1bc4291127b1d6aa1d520de47c7446c858ab307b6791d075bac443ac855233d8aa7025a3420d1ab94e8aa8546526b92a34c550818f1daa9d4c533d52539332668729c9ba0d4abf)
(br 127
(k 6 9 0xf70937ba42cb0a931642a724253846c94478852a50f2f15227c46a3c46a1e72f727229d532159c3c5288710ea5658a9538c52a48d1532f15321598c52a459943399528d063a1c9d7f1d)
(k 7 11 0x24294b4c2a64210a8f28652a704ca3e725c8852a6424d4245a69ace423da6852a652b307913e836788f27c4093ed36587ba7ad3538399a662a1c27da662bdd6610e21d1ec325a9aa7a11e3fb0cc527ad39ca9c13d53d150a27ca71324f89153a044294e235ee8f9cace1e4e4439665fa3454d7f2714e8db4e22f9)))
(br 129
(br 95
(k 6 9 0x4ec9c4694a4c8628ce23ceaab1723fcce154b93aa64418d6a585ce423d564c9422aa50c9d0b4e8479c50b528a562856686f907539ca55114a52d5651ce51b1d)
(k 7 11 0xc72721e58aaf085aac1e58aaf9c95a23a1ae72a5272ad27a43e4262abc10d0e4e642ab272a3a1a3c5186b2b4f6204ad5594f3fc50c8328caaaf06ba18164ab4355c3e1623d2914b559e43ca1f2162a9c12256a1d561292665e6b0d24ca1ca31464bd0f2b2ff43d0d1a12f4c9266b6287fa1e6b2de7f8a0949b2ab34387a1c478b9272d587a8e16b3))
(br 133
(br 95
(k 7 10 0x13a55972830552e485998b90ea42cc64e2ac52caa99524a189d51ae68e9f24f1d2a621c599d4b94f83d855478a9a3d72752622f93113f432ccaa5ca355650d4a1fe63d1c59d3d430ff2a9665c94a1e58b49166194ff3386328d432cc854fd4d3339)
(k 7 10 0xaf0a521d46264c610e909473955873035a94adabce58e0adaca1cf710e7bce66e8f29e1a72d21f6942851abc69a7c51c3e963fd4f0652a679a7cc44c8ab4dd533cb142ae5e9cd3f439ca9c173517b8f7484e62b2873dc1a6b24cc850a23aaf11d4e9565ca7c264d62648d2254643c3e9611f4f17243c6ad3e426b0ffa1a6e8708ea351ea30bd488bd1942aa3512235325cbde72b3))
(br 127
(k 6 9 0x273437ba9c49a42cb2722ce66938b3979434cc52899aacb346ce44f8c755a67275fc74439ee10f432154e08597d6c4285e8c643932f79cd0d670f)
(k 7 9 0x2152f09fb4a428d28e29642acd3e31d5ad309d28eb9172ad6584ea0c4194631a7d7f2715e0b9a1b0c4792942b4d4e314d318b4b12fa288d5cd0d670f25e27427e8a63a1e4628e9f4bc2154e65c8da627d1d15663ab413b1da1afe4e2724e5060f33953966c511b5389f29ca16589f59b4e2ef9)))))))))))
(br 84
(br 106
(br 89
(br 144
(k 6 9 0x28f371438795f130be24d1f2b23e86a2644e2a147579a46b886a0eb25510d50c754f0b10d23a64cdd1f12e22c319549f2b478a38aa4d3151f0c52ac665eff22e13b4781bd1a5551a9e1e28e26f5)
(br 137
(k 6 9 0x25e87a1c28d0a4bd0e469bc0ef2f2f8a29198acbcde475190a783ca61e9d10787821c4f88a5345075296828cc565e8b0931bd0a1bc2325911e5e754587524d063255d2b50eaf)
(br 81
(k 6 9 0x21d451e9fc5c28637cfe3a4e44e50656cfe330b111464419131d7dcbc8e82267253c752986a330f0de0d753a1c649dc859be7f1f)
(br 88
(k 6 9 0x11f08352ce486842db593150428db414393a45c4445836b250f0c2368d283a8a722752e0ff4bd16c935d0f4e4ab19)
(br 67
(br 87
(k 5 6 0x10b43c8e861948a788c1c1d5430d20e29e1e8a9371075b4f441c2e7319)
(br 69
(k 5 8 0x81a173f3fc8c94f0f21e6b95b071494e63a1f683ded5f88850c1e2a1ff39456332f)
(br 159
(k 7 11 0x11fa2c45290ba3a8db1d2528e8931ea8ec7ca79c86b9923ae0c8525288d167b7308fa5653d0d0b8881f9b45d8ed744e63288838d661aad11f4691fa09418e94132487a36522875b5b52f0d746cf4a715b97ce63255)
(k 6 10 0x40d0743c5259241e8223efb9cc748394964c540ff95a2e8fa36724ad3d52e830d09ebfe73190c236ab24651d7f9154665e29695c3429e5643e528d12f8a8fb41e3ac921e086ff97c64ab51))))
(k 4 5 0x8b21e8882b9de328d15a93))))))
(br 99
(br 125
(k 7 11 0x5f23c23e6681a1c4451547bdc29a06950e223d624a89f2a28f3c8888b6b262a8f7b9cc14caecf4b1448ee19f1d2452aab19e819110fe3d51d3a93d2fce48ca3b513c891c6d2a0638dd0c8ac8dee9b1174f956444ea4fc88ccd0e0ff1b4a911465151ea34c6d6246c5465215b2b9c87aa829f8dc3499a4615f8dbd67311455ee83)
(br 143
(k 6 8 0xab1923dd1b3aa4c25622486164e511455ee8f0ea7f90e1271b4a8474f59c8f5909d4f22b4751e5ee9b)
(k 7 13 0x1ef0d24e97a163fe322427ba0e1a15b191070d47d0c9c939479397a9033dc930ad438a09d4ad3c8909e5ee9b2360f22ac86062823aa76af7ba0e1b37053d9e7b24e0624c24d93157b83cc4424d1e1ecbf030c5a883cb164224e3286bfc126cf86a2af74d92121aaa91f1109347c0c25e8db15438e9433163210e909ee1aff03ad04428da1b4824893b7ace427c8da1c8446d461a11ec98abdd072b)))
(br 103
(k 7 9 0x914dc4c4ad362429b89c348988dc4e3a3dd291ef5110e1551d3cce61a255398cbec475219583cc75f60f6af89c0c89888a1a7925450636136794a68b137d90f44c1fc754e5f7111394ad364a52b49c35eeb9)
(br 87
(br 92
(k 6 9 0x7941ca1883a09af1320e35e272911b498a1ca5065062624d230504ea9b24e37393cc344d91e6ba5e4a89b4be7319)
(k 7 13 0x2872141c3c4bc559269594c1c2855d0d2378ea3d9ea81da652244a09d57f0752453648cf741d0c7bc6c117473a82fa852253cf7419ee43130a6a868309bc6d174d91d41ce4f20ba535293ac85421fea1c8420def1b48d13a0c349c87b18d3324e0e7fc6426ca1a0dfe7a88f24c838388c9d48b0be7b0908f79497cf6a11214a6067aa6c5165229e7b909459ea0e26c9))
(br 107
(k 7 11 0x3ec8ac1c4e6328a92185a6c0ff157da8c589218788b85841c6447a370d11f90c2d3609386a324660f3f2165060f1f2a621e8642d0689c3c4e43cc65218593383a3d56c511143441c4d3e1e5264444e61a790790eb1b4fc4d562a28f0f29f24c949fd46b9)
(k 7 10 0x839f71b24e8c88da0df61de3ea307dc6ca0c7e724e50f8c91f1f61d63f39889e48783a92287c6cfe1e42368b1b4fc4c243472a939485ea3d48d87f23e730d2368cbec90c4d0640cfb41d134fc4e4f241e7f1f0f28f8e85547c8ea3294c1c43c4e1ec5))))))
(br 131
(br 138
(br 95
(k 7 12 0x4444e94230cf32b023a8e8b5585391657b0d0a28e8b44c4495ea52f64595195b0cf61ec8b4c9d43d91e2cea3ccc47cbd2b888ab51a0c4e91e28d4a1069d266a3a2c99a3c45a8d56d7129a3a3e2a6799585d5133e8ea8b292478e6559e42d8899f4c61e4e69d99a7c398957f8af4784cd1e7320d3ac9)
(k 6 11 0xa309d418932c51eaf1924982a95e83127372a257d2d0e09d3b94f0f13a2750a4c9bcaf898649548b5191913ad71164ea0cc958acc4ec8b2b63e282fb106c928d62214ad0c91ecad2f91141a765ec3))
(br 156
(br 95
(k 7 10 0x419fc5c87b2aa9c7f8a55597229e1b1f1458f8852965711071ba9722be8a5b47d0fa8b0c386abd0a0f4c96288d13e469873f2bc3a8ab1cd1a8b7aca45c8835290d55447906a531455a1a7faa7352a83aa2c8d0a59ba15871908d9a8fb1373da34ea1464dcf647a35ea15c4191247dd49b9573f2bd4a1c58b1d)
(br 88
(k 6 8 0x7d08fc068a5511b3ea6a4468a22c41b0e1a8505522cde1551e1c438a0d86a50b26b8f247e021f4a723e32c5)
(k 7 13 0x24c7f97221457b151eb3172c31569a8ab7a99223e8eaad8a2e5867915e2bca08f647aad8a15471232ff08d18485544aa1b55e8f14a62846d44af4788fc3464b14e221a71568a742d64558752b4504519fa3e7129e1b4b5988329c86a3a64b14ad0c99488d86a152f61a1c15b353d415daea55c8c90e62b95147a3447d0e3791f2ba956611221c6f3e94c3267e97a3e7708d868f58fa9d86a3)))
(br 162
(k 7 13 0x47c30d0e3148f2156223c855fcac5f8ab0fb43accc32fce230d5a2b5461c428c7d1d4e65fa64ada4c741e44295a8d8985f8712b586792363e17e619c462a643c91aad8ec042fc5fa3c8b8933aae65f111323890a23f7b9798a2152f61855b142353242ace2611ab330d464044c8f67520c228ea22d862151a470ea20c8b215861ec41a151a7313a2651a20c991ecea22c9d42a7d7f29)
(br 168
(k 7 11 0x4e97255c4c5882cca762a1cb12fe570d0aba597e11eb330cbf9585d0ba9d166ff978619665d17e5049359986649c4ad9ac742944793256b166e30cff2e45cc3e5e2b4992375599c644757e2fcc90a7518b38997e8d9a87144ca30ea46afdea175509f65354638b0c6bafc3889fc757ec94a8c91226b87164a1c47843b256661cbc32566474d743d5713075324f63251e4cafd8b29)
(br 141
(k 5 7 0x2ac4288fcd55ac31566288561993290ab62c4c30cc98c84a90ac332652a3)
(br 159
(k 7 11 0x93172c32cc2ad8a1cd0d23239a1a852b5660e71944442ca42b50b0d61a1c3155615b1110b2926a8f90f3250a3ed1f56c658695166435064445b53739c648cc3420eb2b6ca50a46420e324463aab232b9083a0a330d4a4f6bf1358fa322550d8e85f9868518664a5652a3)
(k 7 9 0x62ca45f9724a85fd054a535eb111722cd1e2ac6290a3aafd1644c87186950e61d52942932bf4e8991ec2ea3c2fcf6ab12a3aae55f1916623ab34797294841b0c8f94eb345889acc4d5294aa5ec34e88ccd45ccbc978c589ca55f0f)))))))
(br 136
(br 138
(k 7 11 0x9d46cc7272a50b32aebf4e8bf4798f2b07d24699a3d7e599ae0f64f9ae554d723d06bf2ce9e1af2f4cc63ce63e1ecb331e56f519e17e8dd1e5208f31e93231635598f1f46e7223c11ebf5082acf647afcf36d9982558e5f9441ed1b6197ea11e656fb)
(br 162
(br 122
(k 7 12 0x23c99099278f6bf146c317e21cb12fd1e106c305f4fa1e809e4f69d1622fcf61ae870f66bafca21ec53a2c2f85f41a02c730cf214ec350a142acf259847d0e1678fa6c7da0cf27b63820cab3ca644591357a7e7b5f9d420ce6618735998e10eb36992346c9d15d4e2c439a1c4189d4585555afd3208741b0c41b1c80906bf3d87921cb12fd1e2cc8f21e6ba9c5fa0d468d)
(br 125
(k 7 9 0x234b30d742841b1ceb2125e578ad9f93347d8e2b5868707b3a88517c47d361ec99419d58e619e435d4a598ad61a8c4687b2bd4a27f0135c7f4289913e8f4e89b22d332bc2ac9e992269193fa19eceabf)
(k 7 10 0x4757f2311e20d7f270bf8e8b956c4c28cbf08551c3c2fd1b13948b335c679874313a1ed7313978499672f23c47859a2d462fcf77b27e468539d4f3430f22156251b4e3e18e9b1af2f23e61a1ca32c51308b428713a88f4eafe4f01)))
(br 156
(br 122
(k 7 11 0x8f26456ca742a1c3e8eaf7186a313f2bc7b29d0a3e87b3aafc28c1ed06f736843b1cbf388c317eab3e841bdcbf3ad546182fb1d0a1434196d7d88342b1c41932434f6bf3a9e431d0653886accb90f647b1dee30c47b1cf210b0d30c41b1d0e252b35182f87b3acfc2da851eceaf70e655a2d7e8d)
(k 7 11 0x3d88b20c7b24eab2aafc20dee5fae420d8e23d0d2a858acc1cd3e41afcc3594fa852025f880a3e7d95ebf5589fa8c6786d3ed1f51bdd720d38fc2c8fbdc4c8f65787b7bbec598b35f95f016388fbdc619622e546fb8d85f9ef1906d5191f8088728cf73892b41d561aa5))
(br 144
(br 122
(k 6 11 0x8d0a735d2b8693a8528c29e1e8f1292acf6274ab8e92748c2551f336bafc87a5246d1f43d56c309b2b2839591d4ad1e4742fa7ca7abaa49d47d89f53c5751cf7a1a0cf6c7)
(k 7 11 0x106fb47d8e29d1f44e8e31cb68c741bee56435ae2568f08395b1c19e554f885d05ae13267d66570db2a148ea3e30cc77d87d906c311ebf11e7db1e560ab7dafdae951f686a262fca323c869c486a0c1eca386a3713a088b43d1aa5))
(br 122
(k 6 8 0x12729a5591e3dccc28cda0f76397e7b3ad541d57e17e1ee6693a0d0fb49442ad7e1568da54a321586a1)
(br 82
(k 6 10 0xbf0832ce7e878d799c641eca323e9231d2b1f0b399c4c0f6bf23d3e46c8dc650d4185cc7e1ef709f35c83a0a564793f46d462fc2558e872acf6fb)
(k 7 11 0x2fc31d0e2e5eead0fb4391f3ec837b97242cf75f9ec6b90643461a7a21ccfa0dd4aa17e89a6c4a63e95a36a72028f34a141f6512340f6c756a0230e1f192a87db0c3ed871b23c2b63e95a0219e7ba66877db1cd2266ab2668f23e7db0c8f9337db1e3a26647e7f1928647a262b63ef70f61861d59e7b8c8932dbed7295)))))))
(br 141
(br 144
(br 66
(k 7 10 0x14e991f6c92261d464a4df6cf0b124d8a27afb4dca2a7a284837bc4d92af12b41895bfc8fa570f538578948eaaf41ce52b325f6c323e31449a6c4dc7dfe26c15f43a3a0e1a25467875324a631a6c64b0ca0a2e94b069e95f999592835f7ba0df6c7)
(k 7 11 0xafa0df6a28246327152820e770d7a88342d2ac714a558489931f859fe24cb10e241a961ac50a70c94abed86a319204193ceafb2948f9f69563886ce486a274743cd7017e8a9b3a8fb4190d6b9e44acd7ac891d0eba4e52b35e9b191ae67b258a99))
(br 140
(br 138
(k 6 8 0xc728cb10c730c952c63eff0c3519355056289bec67847a4c9babe4ca0d8e29c4199229e72851f68f8839bab586f7)
(br 156
(k 6 10 0x3148f8af33cc37dcbc6285f35c8f14d3ea0ca74288f52ac4106afcd5f6a319219e7d19e551d66a3ec4d89141926c70ee4194ec34287726c2e59e8f20d4a2c4c930ccf2658af7)
(br 174
(k 7 9 0x29aa50c933deec510b488cf6490ba6a545354a3252aa30c94a84ad2aff3dd8a990ee3d99e2e51315e5c841cd586f73a9130cf30cea4cbdd8a44c26e8630e3eff18f0b18e2bc7f1dd863259efb4aab43dcfb579ae29c3dd92af628315fea707f418c92f8eefb6191f42c58bec499364acafbed3741bdd8e85)
(k 6 10 0x5cbec61bdc1566489363a3e167f8c91929918e67ab5f6950c710d639c433e566bd351e4ca947fa1a4bcff3dd0d4c9133dd5ac5))))
(br 148
(k 5 8 0x1929512b2b3d40ff41b1e568fbdc578c919285192994a841b1cc37b946fb09962842abd9313)
(k 7 13 0x28d131ee18667bddf689c5462852ae54621e3ed066ba156226eaf2ac4dd5acf898cf28c106c36284dd87638aa15ef0d1467d8f70a24188f67cac30deef5041b1cc37b96d58bee2a3d455926c511e23c30df68335ca742ac43eca76186ba9572a30792e59e1c44c89931a6c5c91e9ba4c27a9327c8d4291e4ca0d8e2be67bec3791a21eafa14a2214eaa70a6cdd0a8361bde1b39))))
(br 86
(br 156
(k 7 12 0x29caa3abfc2a8c331ceafb18e5c8b9518c72e5f61f537122c71264dae5ee0b3438c9145ee851ef357fc642872328b1f1861e59f2f28e8218ec54cc0415d0e30ccf186879a84dd3641d14b923a116c32be8a87172f73a829d0e8b99e8d017d0f59ba88f91633cff29eea87a29450a2648c89b20cf2870b320d32f762c346195e7f98e1f661bfcf231c47887265668fbfe5e5189921ac3099418a2c7325ef15)
(br 151
(k 7 12 0x2269d31c63d155d3fc9aa2631c63b263a19f2b19e6191a1324399e5564c7430cf22e5471f0cf5cc4e8b0113a0eacf5c8c5638b323cb913a15e755cbec13f3bb0caf2ccea315322cd0effaec6459a2609959a3c59906c718621c9959bfe3315)
(k 7 11 0x18f0b12aff08f9e5ff452267dd450d044d8a6910e75a085991e5ccd51a47d0f4f51d6488ea54c5a888eb24075a4d2e3a7924e8fa8c648c98ec4e8b0113f439ee21e1e1ee7b1ee9907ba3cc734a1d8a0a2872265198c5191329d0e6942877083639fe479a467a7e7b1fe5cc3d2a1ee3dc957f9a51d1eeb93a90d2e44793642c4385367bed8e9511e21cf763b16a319)))
(br 81
(br 151
(k 5 9 0xb3041ace328190f7a8832fcd7325f61928b25c4697e47d6267956028f10f6191f5347bc654ab9)
(k 7 13 0x10345d1f1ea20df611ab32fe03290a7a870b1163d5a67bc3c3ddf7170715291a64a031f59827e2afb40d0b11a52c057e8f080bed860554063efb40c3e94b0b5faac0832a9bc5708f0fa6f42ac41be6a4291f7aa341de1e42d1d4ed17478833786f8fa9566202fb11aa76184ca1458e3e93a941551aa70264aa52d0e1693a0d7f0d036c7ca0c048f90b218837bc654ab9))
(br 99
(k 6 8 0x11f4644563e2fc9b2cc4a98a838cbfc33e428ac0ca283ad145528ac99085d0bfa8c8e3a083a89563301)
(k 7 11 0x35c4d9aeaf0af80a06bf20223606235eeb31034042a9ea8a9c4a4a0281a0d7e28a7aca48192b87a03214548090f7bc65669d1922429cacd197d88aacc59c64578c569966f58791d19f2b818c50b159a5c6795e5f88ca3f3959956028f1194d87da6d5e2468b18a8aa667b40c3a8758ea026320218b238ca0d7e0a223f45468278af450ea3b84337b1593210aa5298b1d4545295d628c98ac6566ff))))))))
(br 78
(br 144
(br 106
(k 6 9 0x13750d1f26e8c88589b81c941f5438583dd0e071364abc1fecb6482a9413eb26261fecb95829596ff8c889a7cd743d2b7aac444c23626f59484ae067aa3489a4b0b4c8d725687bfe32b3)
(br 101
(br 128
(k 6 10 0xc9264a6a86870f2236525888517e5995532194b164d144491f1948d94887166512c6320d33eac4bd64cd44488f49d194ca94264bd2ccbf89bd412b4ee32b37f852d863cd6469a4e990875eb263f25)
(br 100
(k 5 7 0x464a6c7c679625fc4c47d7a46562ff0c64681ad32555191b24e555e88722a7f1619a9f562fb)
(k 7 11 0x2524cabf1311a2f59e3fa3e29632fb23e8dbfc464c2264bd232c38aa448aa261a69f495fe245290fa2a94a4f9229986927162599274fc442f446acd3f1311a49d3e3c94349d330d7ad1c465666797e24e994661a34d198a859c4c4cc3421c9958967117a8852944cc9450c6c588a6d950a528b392c65ff2b1f686871059899f7614448a88d93a657e45c97becff12e699f67fa65671d)))
(br 136
(k 7 13 0x7dc547dd144fbd4a292b7a92495913a29455b5ea590f52867dabc4d906ab63823e86f53ed8613ea32b32b0a151c757e791f6558f50fa9f2aca55984fa8c528a547cac435471d5f84796641bd495c9cd361a244aca1bed8e44c7ad0c525134951f4364e29e8647d0d496174712781cad7e24b0313e47925a1886d14f52fa348694351e4b0b2262964a25c737ab4d6699)
(br 141
(k 7 11 0x1376193749592af2c44650d3d50623ebd4a8bd89a4aa31621e4c914635d4e995e87d9fe47e1e8f619cc464c958869af4b14ca5c44ca364889264c95e9193256223441c64c96187ad0d371af19919252c446b0d4285)
(br 146
(br 76
(k 7 11 0x9740d1eaf1065786b47da653839d0d2734d0b6baf450cd755847c54a1a1a6bc9d060ab0b5194321b0132606bf2063fd032069107340d4b2a94b48d0d1a3fe322034b1ee972564be1f156994b4cd3b50c46d1e16b3)
(k 7 12 0x22a7fa066b90380afc1125524c998f5156929f2e8a527d7eb3052c9dfe8188cd0487878790af438af3cd6493c6602c31868588ba2b0b57b242463e4194e35a8e35c9f5f853c3c47eb3016188d27c80afc29e1e2075980b0d121870f16661c063215e2f57f0b09b5783191aa15fc0d92a3))
(k 7 12 0x21e64c642254987bd4619ae0aa8190a8325592fb0855788d2957e2c444a356623e8f14a4abecbf618c95ec04106c7588d7232fb578ff10a93c04a499295a03035f90310395a3a1f76d2a922809ea8d1fe7ab4c5950a8ac656699))))))
(br 138
(br 140
(br 72
(k 7 10 0xc744c93a16a326ef71255182655af7638fb14ef761c6c47d35063619662cd5f3b5181570f9aace270704db1d5e2b68f20c4586ba9c1d8623cad0ee9928d672f11e538ff44c61932f728d6633c930cf1ca1c97a655acb)
(br 82
(k 6 10 0x166659ac0ef2f1966a9326b59c4c8d8b39792b65bdc4bc87ced66a314627d2b478f96ba5e27c99a76d783899a829f4ad96bf020d670728c41b2e76429511f5aab1)
(br 62
(k 7 12 0x43c87a642ccc7a686198e598ee2cdf34d7b8997fab42b447906b16392b106ad61c6c8994627cd743d6243c4ec33cdd624d57b97ab58627c526669db5d7f0707d906b16391327697ad22ac85d34c2b128d66d5)
(k 7 10 0x41c83cec83abb2f2c691a3641e669f1aa2fcb37bcac41d2f59c3c6a892c91f64a60e9b82fc922a699b4d567654c27d0fa9da66a3ecff0ab2cdf67fb542c6669bc1e9221a479666bcdc3783fab52b35d625fcec379627f8ad11e5f966997ccbea255))))
(br 124
(k 7 12 0x127166d30b112264af42663a649aebf2525e9322651d244c6b389a8c5985999f358f89b33cb389ab44dd4547864cbd462fc20cc35fa3cad23e27cc95f84fafdaea393897acc579668f13e649aea369c9447e5e31c15a9b9babc29e6e8fb0dee122619931f5182bd064d91f3747c23d872b5881e6a29392b2829f69af4569a626a92a6cd357b26271b24a2fe561871f24a8fa56bf93859c9458cada711)
(br 148
(k 7 12 0xd532c23d0757cbd131f63260e89a8c28cf597996264c983afc3de266a895bdc3e9230d0ff27d6628e9f5fbec27cbf7db259643cc90d75e95e19567131693ea566b992bf83cd413efb13f0d13ef5658a3558186fb648f53ed0d4fb2ca4c457f270fb578509f6a31eacb5e8d528d6617aa332d7e28c65a4abf06ac0e2640e4aaf64a6c24abd24a4c93eb37b911166cb46c95cbdead3)
(br 164
(br 100
(k 5 7 0x5364efb19635d5a26d0b57b547fc9447455569aa32c3566aaf2fcfe16289946af2fe1707)
(br 60
(k 6 8 0x30cbf11e6bbd46194724f1d4ad7f113545f8bf318474d751afcfe13e8eafcd785c1c318bf3d4ea47c58bdcf59587aaf43e9eab14f9254ad1f0ff073fd5acb)
(k 7 10 0xc31862fd3e8f1565998649d2b5fc445197a6197e146b30b34f9ae444a38eafe170709b5f9865e8632fcbd49cd34fb2c28d66d503e98c5f8ad659564e1075f9f489a4ab3858ad698cb28c3ecf565a0eb10fb93852c9499c1e16bfaa9071972734c2fcb39288323a9f83c2e5a99)))
(br 136
(k 5 6 0x3ed0747c56a1f250d349e8241c7ad044fa1f25b4a242c5963d57e496162cd1f4ada699)
(k 7 10 0x85c4c899aa49c569fd96fb0fa879673fa170723627cad2f5970d1a68595a34cc3879ae30d232510b838d792bd4939a6146c38d85997e631c60e30c8727c7aaf5966a886a271b03eafe170712234d3ecb35457885accc387c96d2891aa9b9ee658f72c4d526a4dd553fb2df6236a332c57b544d9a685ab6264ed370c735153578a35fc2e0e40c26d4626d0b57a464ac9))))))
(br 150
(br 129
(k 7 11 0x2c24cc745990f475471317e5988559c266a36151c04a18b97d94312ac714a4aae65628aa1ca428abf93a86f9143554ca4a94ab980c4421e6b21eb3518b94785fa8c30d725fa3e4e15e5fb242bd922f45fa65726ba18af1670f20264afe17250b9888b32fc85948b91c432a65250649331d4957e7fa88b911ab32ac4ae220ca4a9fca78eafe870715650d0744d0b24a9b579254ad66d5)
(br 147
(br 106
(k 4 4 0x47d433ec8c86bd25eab1)
(br 101
(k 6 8 0x12a3eb25110b94fbd427e928989f474918cbec5e88fa8d2f44d722651917932c451347d7e28a7aa644cc456301)
(k 7 11 0xb125680afc1f3255e86b15b3ea867da0c4fb5d631b09330c4192661cbc88bdd7223ec342c92a0295c457e3e4c335c95a031158a3c69844daf254f87ba26cf31d7234c2026541b1d622c5562272508392a2680a57115fa641aef98c9197da2630c9497a124554cafe023ed138d8bf14f5557f0144e2214364a268faf4b910147b0c898c9406a6bf17e5cb5e4aa3)))
(br 75
(br 105
(k 4 6 0x4ac59c946592f32deb1311365c047ba0311)
(k 7 12 0x107236f90b383c441e60e88c0487a22808cb89a6c1aaf54961e264cb355f64bd0f80901494809f659b2e2630c4caccb11627f83d4411ec38f9f689859973130b989c0596166fb6a8ab2bc65ae458acc23cc638b0c5c83d93e49ae4b36590a2e4e31383cd46b996579661ae32ae4f243853996c30cf30cf665ae52a132b92cccb89832c1ca50e24cae5624951146c3252b5cb2def19))
(br 66
(br 140
(k 6 10 0x21e34c655897e324d7578651266193e4cc9567591665f85fa64c92c4d68d8c9619f40e6378d6d3599865f91b30cfa14635accc32fe4aa5)
(k 7 11 0x2f53f0b09f59986f50e24da1679216c90fb3d4c98985997e9f3260e26b0787ca415e5fa7df627d0f83a5634c5f9670b92c441ae59c95a623f1b87813ed359c9622f907aacd1a32cbd20e87a264dabc28e3e2c52f8792989ace862f4648c989b2c44cbf94993079a8a343c5889f1fe26cb445a63261701))
(br 57
(br 165
(k 6 9 0x1010b94f96651c2c3262617f130be92c7e02cb22685b547d88597e0292880d0df3111621fc93146d75c86f1326aa4a9f5982e489324c6a309f31949559c57f07)
(br 174
(k 6 10 0x43d86b123243e3e50df643e26a314a7aa644762647c265eb1380b2c30cab4a90f1724a5673b518d721eb38989a91b294645c89594a325d5fc1c5c9131f6f943d4a224b94ac441497ac4d66d5)
(k 7 12 0x23f011437bc4c59c2c649ea465f617f1f07fafc4e02cb21650ca1bdd0b92a267d90b44e022ccafae4bf95c4413e4ca8d662e4c9588712b31961844992409fc449727114f195fc1c838f93ed0747d463e56257e2647c89a3f5f7bc6c58966d5)))
(br 165
(k 7 13 0x1670120285c947d8b347e024041ad1f2fd930b92a8c23afb19e5fbd6260b93f97f1302498c99a294a92c7e02cb0a57da56809014aeaa1f2d342e4b11046ae6022962249592496b217c8ea6a2fcb32e616491af25a494914a92a64c90b392ae6a3070af3253653966d511f809011930b9287a8c9928f594c4c27e2634c878f97f01658c90bd2fcb32ace21c52585d260e1672520329202f9889aa61)
(k 5 9 0x11b32c4a66a32617071724647d91983a02b94a94b4d12a1a68cb2d4b11252d5)))))))
(br 168
(br 146
(br 129
(k 7 11 0x202bf11ec30bf8ed245997e6a8af2ccbf4789117e618bf24c7459c3d472924e202bf858579672f28c2a8831546b32afeaa3c820c6b2f8aabf02aafcbeb346a649784ca52599954623c41a657e3c82fcfec31133aa529333c4daf6820f235cbd13202bf46ae45694612f4dab58e6186b20c1d65e1e5aa1034551a6d5e14230d4535a8d7ec9)
(br 147
(k 6 11 0x50c47c045691e3fd96871362b5ae65d2c7f8d732e032f136435966ba8c3257a35d73130a9c66022646195314a4f9964cd0cd7197f826a9f41a3ca3858234c65eae451a661abf)
(br 75
(k 6 9 0x2349959c1c59c3c30e1e256ff187071870f979e4569ae658af32cc383a1c23e1e2e42e51ec383a54598af2e4cb11a4cace0f13)
(k 7 11 0x23220d72aca54858af838b9252a1ace1ea320e172a311e23cbab387cbc8d8ad146b387c4c83afc1eb490bf43d64f2948795c90b1465fc1d92404579665fc2c35caf648a35c8a35f899235670718659a2613631abcab30cf226cb930d470f1ed2c5597a23d724390b0c38dc1c6b9662cc5ea6e870f51887af46bae487ace2644c65bfca9a569f8b999c1d7e4050b0b34c8c351c3c35d72598c95fc1e9673))))
(br 140
(br 106
(k 5 7 0x4dc2cdff2f0b39fc74589cc839fe87a5c589ff27)
(k 7 12 0x25d27236b95885cc9d075f8ad0b92c596518c72c4bf4c95b2704caccb9359629797d542fcc3378a325c5c962738d8b125e0e0b193bfc0bb2758bed9632c4f85cb252b3992f1b146324ff65c9e9a15667bed0f554a1a0213ecb31df72716247858ccdf69756a5451a0e658a3101308b2cb46d27a69074bd1b17e73162971625185fbfd972738865c4d2f28c65afd32a5))
(br 148
(k 7 12 0x22efb1671309545df649c599370324e32606953d626a312a7a8af30ca37d827d7a5c95efb3d6271b0a58b397c5df624e9f0fe194954fae4b326abf1435f849d3efb5c966f58985cafd35027e26b9286bf93bd61acb09521c9aa8c5995f132fede1729516632572a304fb5d7243d67130ba4fede38afce611ab321c5ca552e1672f44c1be8aa304c8e31daaafc5f97264a560707206146b37d8af2ce0ed5)
(br 142
(k 7 13 0x2361c4bf838fb30d5a3edaa790874b92b32cfb638a59a646cbd662944050d65c9c0d701aaa0f035fa640898e28d33c32a6546bf07146932b318ead9783ed46c38dbe42072f7da26839aa01ac83aac0caa992027fb2d075f867c0c65945a1c0428c8bcbe4e33c67cbe06fb1aa28cc39ac1c81c4d5ac9)
(k 7 9 0x1866b9670f032af48d5c8ad13e5fae592cb0b932627070cf9592719e598d72cd2ead8992b0cf7dc4e36f904c973231325ccac4ca6b2765818d625fae60e226b90c730d1e4d430df7275184cc9d3589be6370d)))))
(br 60
(br 136
(k 7 12 0xb92fca71725fcbc8f90f919494042fe4a808b12bcbf899f76d97a6c558a35c86b579860c72f4d8c323492a6cc221ec313f8eafce629c619c44955e5fa6d0a2fc5fccc328f72f81d0c428ad8f843e4a47d0c80a931f6190112ead65b4c8f94347c69a02cb56880b2d6232d1f618cf23ec3162468cf24c9f3ab2d7224a8f89932ca32468386d1c40e4a20e1b1d23e55c6586c057f27)
(br 128
(k 7 10 0x10b1f4351d085518c730d5b2f0712141c4adacb0c47e9a56ae66b070b92b4bf318ea0c6ad4384bd348513e31ab63e1732b075569594cc9e1acb097da4958e6428af81d668632cc32e29dae4ab23e0caa386afe4e24ea352da725)
(br 124
(k 6 9 0x14751c4d1d2268e85395ebd31e1b1b023d92d3578d70ee419aed35e98649d031ae1af2726e1a81a8c14641c9e1a81a3d7f25)
(k 7 11 0x1070af64b5415a97216360bf31a144bab5965351b4d856b2da70d1fe86a0e428c92e4e6324b94b8c98185fa3eff40e4e17b0f3fc569ae87da4c969c941a6654ca0e52d134bc97a270341d5a2bc81ab5aa0c239c3c39bfc238e7030bf8191f7f8c387c9c49e1e47ccb7fb4e4b49))))
(br 48
(br 147
(k 6 9 0x2067f8ff64c9428d723255b01186588f72c4bf479134050d1ae4357f2551be45185e97efb40513659ab290899ea80afe5230cb12fdf311)
(k 7 11 0xb32fe22f91aa65865bdc429ab1328d6641d115fca440511978852271b226cb0ab1cc46529b10f3fd0392856946c980a220a32c61b1b0bf478f751c94619334bd665897f117c857a032f28d131015197e7ba276f22688d2c43a262bccf519075fc0e53432524a4f9b48d5236f946894bec8dbe428d1356c059335))
(br 36
(br 105
(k 7 10 0xad4443f8becb0c62468ba3e7723e7f32a8c568c3202c95184fab480ac597270c98d8f6658f93d65e32d0e15b2521acb445ee58a5c30cbd101518bd27e267bace5249421aa787a56c31ee4bd46b32c5f23e458c059285)
(br 147
(k 7 10 0xc30c65e986cb0fb61894bed0165cbc678bd12549ae59655c4c47906222b92b5962b488b2d86f717a495016487f0de31a3c88a02cb202d75ca8c80a1a06580b2e22b1202898b9324b4be423f1351d0489d264a24b13434648634ca4b01658512af55284555067cd04aa99622bf)
(k 6 9 0x23a495f230ccb808f92e6222f4bf30e527f2222c43264ac32cdf215e6197e7f94a148e8bf4cc579555f9672f88a53030a1bdd13949f246cb9a09293e451897c7d1365c059335)))
(br 180
(br 44
(k 7 11 0x658fa9b1aa4ca3424d326a85e9143f18d967f05fca50120292b2596222bf478a72ac8da4a88b4d3273083a27294c8b38887b9628f10ecb4d8f72c4cb2b66a25e9291347e22991ee8f21a88a02cb69a5c41d0f92a022f487a0ec310f92a22d34384d9a6af136539114bd2569ace261971343423653074457e8511b354cb17f1394a0217a61996873dd13928b111ec3162cb2fe2327)
(k 7 11 0x42a4a889d45508dc3525429468108589a1a1ea89a1a858d90188851b5e4a5124a495293a9294345f8f70728c4da4e1ed1b2524e3aab4a2b90a38988dbec6ac4e52808a344c698a387c044397eff92b243fcf99287b146221928594847e0e44e872914f11468bf25288904192bf318d746944868bf8890d5e925435fe5593859c4c166831acaa1aca3250aa28c45a699))
(br 192
(br 124
(k 6 10 0x10a4cc4c4cc740b195a161a2648589c6c17e514785c9662971340d7e8d4c82bb5c469426d0966b9326505997e658ea022e4a0c4d1748dae5151c94408a311)
(k 7 10 0x1551fcaac9c8d34c1cc39c0e862fe4e2cd1f69c749788d658d392c04288fe17d1a32cbf93893c05a71106bd064a2b52526486a4a518085f1d52f0e23aa6c494e656480cbe07431ea24e3e2348b9964a3ac9e22b917e89913819f61a6215465115a2b4a31347602c9))
(br 147
(k 6 9 0xa4aaead0b989a3e2657f1119255962d51016b9f634ccf2fe272f0ff8ea1a44e528085c9948d88b2c44d257c855145321957244d2940435ca132c9592a3)
(k 7 9 0xd5162cb25292a8c94a234b252852222ce529710e58907203115f947031aa65946197294b92942894992d50c994a8e06206236232f10344daa44d963254729afa6c43d134c8f9226c95190f44cad28c7ca528597859ca4ff43501658591664be26f926622d3)))))))))))
(br 72
(br 144
(br 106
(k 6 10 0x10b3dd2909e9910b40d36ab13650426f0386a2729081d0cd7928ff40e6e40e26796282a6a1b5e1614262a869b81c942847d50e16287034d8f729b0362c4d92af)
(br 101
(k 7 11 0x9594bfc8c8fb2330111a8cc36763ec8cc059ea51357d88fa8c9f2861a23e67a8c929f6a13984da8495a6a93a4669a7dfebd11f14f5344cd4e33157b89b8e663a3463c65f623cc780846cfcfb28f1311a69a331f86885495350872650a4eca0a1c9952c649288752b4dfeb3)
(br 81
(k 6 9 0x24b1b23c529018f88da554e4048da55f6c310b34d1952846bd6520ca4688d92a649ca3246a961ab323e272577a8831323cc961a3dcf543485c7c4da6a7ac4cfb8d83ca0d56bd)
(br 76
(k 7 10 0x10d3fc8f1ee3b89f1b0ff24b1b4faf449536ab1f631d1e5387524b031922073797c54854dabc3993b3a86487a752146ba98f70cb0d2167bb1c279ee464c929bfc13cea62a3cee21a5594754dfe5350c8f91fa1b1d1a22af7192468f518afb32ca43a90140cf762a3ca9a0680b1c469a6455258c89709f4f29af762bfe5eb3)
(k 7 11 0xfb35d3ebd10f09595bfd86a72b29491318afba08ca508539f6c38c93724ad726a62c4c9a84f62bed92af12a272a530d4e27283324c35784abed560894654ac514d2333b2ac21665ac9598ca1d4ab319e9c9194e5fe8781e52aa72acaf25a1a632a580b0c69a161d4ff57b264a8f)))))
(br 138
(br 140
(br 123
(k 7 9 0xcf049bfe9a22c7fa9a6433d06c710647841cdcfb63abc3ed5e538a7518a70cf41cdd5a29c6794a8365b0c4ad374390b4c9460a6ab5ff372532b92854e574f2c6266a6ff13253d63a6c7d9632451d8cb1cd4186c72b0ee568992f8993887518e9965d4e5eb3)
(k 7 10 0xab8db1c3247da0e8fb0e36324659f60d66383b0c83a1e8face761071b20eb3b3a8c838a9a163633d9642ca329ecb14f94aa61966f0759c4c26449946cf8d89b32c836388f106c7579291468121e8f31d662a6af15e948ad11e204d6afa9b0c16357a4e6e1030f25c9b8931ad02af23ea6b3838cb0ea56b0c2a6c383abc5784da2ca9abe4a264264adadac6872b6266a66b2aacdff2f))
(br 133
(k 6 10 0x13708351c1d13089947414e60eab20e9cb5c57956c711328c51d060e29689c1d3215f0728c4c89941bde72b30f708f83a8c6ac4d5e1472513789c1d66c9)
(br 77
(k 7 11 0x12f44c92931495462049ac6e2685051c0e4a50626d564abc265aa3e4953dd8ead0f70ff215932f4c8ab2655a0d6af26546b30f7193135784de5e32626af06495e5eb34c87f9ef390ae55be55a3dc7b9cd9643d1f33c4bd25948839c93946d2564a043ec92d3c92a1f1394925505f24a51b6495d46bd)
(br 147
(k 6 8 0x24af913227d9646c8dc4cfb0fb94a1acb51af4659861ee3cb2d321ee5064ac331df2ad0fb5187ca8e26ab)
(br 154
(k 7 11 0xab10a51a0eaf186204651463ed0743d0435487659e67247d3719e55c4c958cf899944dd1367957410fb47d86797cab42b4f22b4cb0b32bcab8399689a0889c1c51b2e5247c20d5a51c34419470720e0f3077f8f728e1acb9caf4519133ec214ca47c1cd5578bd26e28df67bb2c13e57a16262272938c1d66c9)
(k 6 9 0x3544ca1a328f74bdaacb056abcab899ae44c7365af440cf74acfb56832ab596c315a254f7478ad958ad7d996c7))))))
(br 150
(br 106
(k 7 10 0x42d0744cf7094a55f6ab21642c44e168326d923d44dd439cc2d0308f0719294c4d8aaf1038987b9471744df60fe958394344d0709b579570310f5594b45d0357c2e4a2aca325e4ac1c559470f099a19570b02ecd455d0d27a0c4deab9)
(br 81
(br 92
(k 6 11 0x4cc650b0c63e4c32acab352f48c8f94a464957192e89b42ec249c8390189a3e1bd1f8c8f99398c5ea6d0ba687a993271931911e57c2e4a95)
(k 7 13 0x11785accc312ac917a53a266580caaf92c2c92c5c53a328091992c3c64c4d6621e85a2eb330d1f53107226c95788c8f564a1414e3f328e64bd1f2ba35661f650e261f2cf15e3e83a557b2910692a2641cfb61865d547ca54839f285c957b1b2024063e11f4aa3e0e11e957d84abec57a0d7aab))
(br 101
(k 7 11 0x3de32a50d352af42eafb41d2a202651757da552511af5898f722e89bd425df2954dae44648c9a6f98ba0e464d331c973ec25e3f0110e4bc1e5e0f5496a29a885296324a4c769c5dee4653726a7aca42352e494f54fae626b3)
(br 131
(k 7 11 0x1ed2ab912a18a8753b0c3e92a628ca19485254c5948314c3138d8c912a2546b29e3221d8ac34791325572af085316529b9723144690a5658b290ca578a53151ea584f97cdd0e18a18cc543d0b29132b989acc495722f50e2f4929eab98992930c47ae52aab)
(br 141
(k 6 9 0x1570b15657bec2ad725350f61be43ecf957a142bdf72f17263986538a1bd4c52944ba649b88cc3e867da155ef71ea6284faf4629ea7babd0b13)
(k 7 10 0x42c85c0c2469780a163e4b981a54878a52bcb380a072f15e22e85a95665cbdc62823d5e59cdc59b1d0e1730f18e31d670b7b8ab262b98987aae4699195c8d3478854dabc3d4854d9132e4929ea574690f44da63ed25294858c889bec9cc0454e1ef762ace5e99))))))
(br 123
(br 134
(br 101
(k 5 8 0x8d03fa350ead2942349321d5a0d6c352a0c6188d5c9b44192611ad55c97a1fe8fa356699)
(k 7 11 0x11aad038c7d46bd04c90e8334d5ac7063a3c1aab931a6e861373726f1b49847a9446d1762831a2e815cb55060deb91aa5ea6d46af083579531dd4e14f3b2f4938629dc7b8fa1d5a0aa698bd294e25c9dcfb29d46c314a19428e63a181fbfe168d4c8528418fd1b172f48c8f9314ca46a1c0f58a92a655a0bd26687252b628f25a1c3c264a52369f170994b8a5264ca0fc5746c7d46b3))
(br 140
(k 7 10 0x1467720c1ddfecb18aa72a6535f64c94631c9926e21506c947abc2651e5388f65a6e63892a6421d4a4cb2dfeb311a678c743859a3cff31d4a31c9298a9a90a8733d02167251a65998ec54cab432cea1332342c59c5e4ab9)
(k 6 11 0x1966aae4b347c59875146d55cbec59856cd63ef92468da1ef50e231cd32ce2e15e699469b286b90d557b1453b0c0c68d4c9724ac56d0dfe0c72b50d1eb3878bd17ab30b95391e28c8f59c5e1725)))
(br 81
(br 92
(k 6 10 0x85c65010ca30cab10747d56ad2f4ab3518635c8f5588595d7b2521a598778f857c2cd6f513526df68181e9593cc9c45d5e9b86892d3c86847abe4b4347e16d5)
(br 94
(k 5 8 0x87a0685c9485c048582bb4cab80c7c2ad2946e6a46e17070aa10634cee571f26b1e91f32cf30d)
(k 7 12 0x7da0f1b14a21e3f0d354cf1061028f929aac92168b90f92841d1742e4a69b248c9a6a547881a0e87b244949f839258b8811cc578f92587a365215c23e8d7a8af42a6492a32232859548d34e3ea586acc64846e0e2bc55808a71945586ab66a0e22b6a1a3d0d43ab64a1f71920f2511b0d429191570d23e83c948cc0483a1a67b2d4ac3)))
(br 151
(br 89
(k 7 9 0x4d4d318a9a827a2d1b0109935a0e4d555236030f0fb41eaa0d7076282b98e4d8cb69d55f3170996284c91ec56493726aff31d1b1d0af4c8b97d8cb126a9cdcb98388d24c752644294a3a8972bd326b26a4289a99465933552aa1dff19)
(k 7 10 0x31ccb3d4d5047c043fe32cb61a9432df6838cb7c862a6b1f80842b2c83b0c80b1c26d9e659865535e32ad11956c8ca0c3d4f29b9b9016b88ba069b31417c838d9fe47973197d810a6b9490147b147f937a98935cc660eaf))
(br 67
(br 165
(k 7 12 0x29cb308eb0c85accca7f91f35cb355835c7c8ebec4063e85acd8e15479166651868d0f230ccac586ab45595e53b543155e42caf0993284346c3566065504e246acd57071fe5294e214550fe6510d9a9aa791868d56886cd48fa35663fda6cb)
(br 106
(k 5 6 0x216c721acb29c20df6ab20640e6e40d0b4194eaf)
(k 7 12 0x29caf2cc628c731485b4d4a18f0b214c557a3c28232c2c64a145293242a35666184d4e2ab5e846a7ea721a11a73194468cb0d8f91eb312547abd8b070d30c78f8a747dfe8d5988f31c469a70d52b2c23cff2acaa4287fc951d26a62c34f9a087facc61aac2ce165748586b1d1a54427a2c599873f2bc0ce2ac7d663158e9921e8f90d08d8fbfd966187f63be4ca1865515e61a1a63b14f2ad)))
(k 7 12 0x2ac2867da067531536af29c10d629727b5785329c8fa4ab955c1c2acaa2acc31562ad86559284d8cf53a043d8cf4db1d8aad12583a2e47cf5494ad0d34faf61acb15e136af928a19aeaf11f35d5657c357213656c3596d5))))))))
(br 66
(br 156
(br 87
(br 98
(k 7 10 0x1ee43b246a90f6b861c6df61e487186b183a5c42eb62c5064a50b45d6645dae2042f87545d069bc6df64bc80ac60e930f231c8167881649aa24a86c6c815ea6c50465565452c861a048da0ebd3c8969248d9e562a7)
(br 140
(k 7 10 0x1d48131c9790e7b946c30fb4394620d377bb2427cfa0be8f0513ea0d92b1051b25361fe6b26e9795324aff31e469b5f8d31549b94f31598fb2fc9b17c26ea73718f013ea644194e1fe6b20d7e19c6f1fe6a9ad66186bf20cfe2fc3fe4a21cf79b86b408f72fc7f9aa872cacc8e06b59cf459bfda6a5)
(br 105
(k 6 9 0x35cb38b88f11e59cf5fe11ed710e51ace172512585a1e8d8d725e85acd32f508746d4a46ca35e86b94f1b58c3449616146bd87a4701)
(br 77
(k 6 9 0x3ee4648d9e7922a0d67928e4ac91ee518fb50cf21ff2f25a54e4b0b26e80a4b235f850e16f53ec454797dcdc8586b7fc9592990ff80885a07432628126e2fe86ff9282cd061abd)
(k 7 11 0x2b62c5070d15b250b387c0446d921ac9f28d7a43449325630711b2b5f6146bd3260e9286b2b4bf206a714ec321a83a0211f0f40e4aa30b221a7fa951241d9283a19fc12651b24d624cc94784c962630d6936b8434f70328d4e2941ad4331a641ac634ca2c86992a35f82ca943fe7a51af47f9aa47b25062824392528837c5c872aa9483946bd24a26e6a9565a990d57a89928c8f92b25670b)))))
(br 105
(br 88
(k 7 11 0x32c2b5971f18f110b332d8f190c78f853c6d3731e330b2228d8539971798be45999632c59a6632ff14628dae2b4a359845d1f51a375f236c55389b9251114e4fc6c6ba8d0613e419242bf174f91b13f1741be5970d14e154925150d166c7889461234cc7d9701)
(br 86
(k 7 12 0x31c8f4652f3fca089794b1940924465257fb24538d74f863a7e0232461a3c65a7c64a6dfe7909f23d662f602a30bd18e928c586a34b2434c718e25ca726e1ac50ea9f30c4faf4f20ea63a7c811661469a8ba96322bf310aa3ec6592f7)
(k 7 14 0x8311b2967ba658aa70a387a1662881434ff31c4353e0fd1ef70813791ea3115446563fe4a26f0b3fe3243488a1b2baf885a3cff99a1d4a4c4f53fc29d02a30776389e085c94e67729cc71f8777f839c953ef721e4ad254065242e6e639197fa1d32b321a7f892bdc80a1d3232c439ee7fc94659070d528d721acb21cf74f90b1ee87a17250cb4f9070d40546bd)))
(br 81
(br 94
(k 6 10 0x13122a1170321ef79292583d14a1a3e808c928a3ed0e0f2926242e863dd0f42e3e30e0f1b0cb28aa7af93542c5d61e7183826c831c6374349df2144654c8bf26a93b2cf30d)
(br 88
(k 7 11 0x41cf91f64791f46486a330f53b0c47e1a4787bc845394538c7e863ec8fc050d2a686c1e6a40480a3c4588f7bc34d5858d58cacc46df20838cb54154634f91e3fc6df61538dc660e47c7f0fe8304c9f27d31a7e1a54c1e63f4543602cb)
(br 86
(k 7 10 0x13e6114a46a3c7ba04528578f8fe18d3e0f257678cf11a52bed07286afbe636404a2aeb0d41d02cb1193888f3c8fb07f86b2ca7af87707186a1c8f83b0c4968a4951e47ccb08f61becd71862ac1e36c9)
(k 7 11 0x8f3240e2d720c9215d0d4487d9549f20e80a32d7137290d7469368c92522c2a9964e20e170d4c90342c398ab0764afc24b4521e85bd4c210d35632610d523ca2895289b0d53dcc6379ac438a99ab0b2aa9d32b3))))
(br 99
(br 86
(k 7 11 0x40d1f465010a58c88b14af94691942d933d028be4315f29f96428b24ce216619ac5710b46cccc545a1c7ca7e23c9f8d8c542c6291af91fe85b2516b110e3191a2c58a2068d3151e20d3e0ea31a075f19e83315367909b298c526ca50ea24a8f8b85f1ad0e8d5998626ca1a7d06f7)
(k 7 11 0x1aac525a468872fd3621c80cbcbf629190828d17e2fa6cc57ba6423ce221c21d3646a2c4d8909449985a32670ea145368592524a678c91af7598531ccb34b4264ea2664a67111464e659bdd7ea511e325668087d418ff3e48cc05960637da0d014b846be5015284993331a3c398c6bf0c6cb1191f4c6834f89f2fc18d3ecb2cc0825f4698a0ff3e637273ea0d32b1))
(br 89
(k 7 12 0x3143558a8b21a7f91e6a9546a8629bd163565a6b23e7f8c23391926c6a86b47d077fa35169690714552e0e811024cc3456e1e7db558a8710d469014346499d8a20683b166220f35202c51ff192aac42228d3d5353141332f2f996628ab194088c9194fc5ca99330f26a8c98b1f32e1a2be8d26c4cc65fe19262a3431ac51ef7)
(k 7 9 0x11910646596f71ee1326b20e4f636793dd8aa719632d3620d3e26c7b8553cb154ebd0c6498793dd1b1ee8f678f910646526f715f7b8f741c3596ad1061076297cb698a1926338a3c8c91b62a9c8ca0e7d919868fb62a0d86b1))))))
(br 144
(br 87
(br 100
(k 6 9 0x1ff1913662a32fb0fe4d947010b36391e137a9a6c8ca16b326e8f7fc949b8836b919142c5898a0a6e7f2269b13749b15f71b2329b89eac2a1c2c2861662bde26d5)
(k 7 12 0xb313628c838dbec2f6366ac4c8689f89a062366ac4cff9a8cf27cbd10da1a65362f41d686a71ab13496161073717a2f4eb130f63ab558b472323569e11ef505ed65062654f0d11e6a91b3554f19a1862c6c284a762b56270f18a46d124c82f4b162c6df64448f0bd41c6c564f259b5616d709b4c8ff8c9594648ca664b01))
(br 99
(k 7 12 0x4ac88880a6d3227d0165afc49c8d4c87fc649908dd64659ab192888d31532839588f2fc8da0c7fa32cb4f8448f28c9194cb2e023ec47906d564ac41257fb150b4c89b16319314928754698a8ca66562c485a32a5232998089b0ff42d332535592b3)
(br 81
(k 7 12 0x42c5fc4c42d662644cc2d7f0d17a3ed0d10b86d1d7e24af742d669f28623c9aa868ca9d86464235eb1114a5e9332522653b55670f0a52657e59b5c24b0d4c8995980f28cced1ecb5889aca57b010bf1fdf6809039291f2261ccc3155f680b2c818b380d0e5222d0142c46596f7478cb2f63611385acdaac9)
(k 6 8 0x2651b3546aa36b123620286a6d96bd065c654a1f71b21e64a3d6243c88996466372b53b0c1eec57f8c523e4a23c9b88864a359620c458aaa732daab3))))
(br 138
(br 140
(br 166
(k 6 11 0x195623dcaf14630d5e4fc6c51a5e7ba3c7bb1d5a691625988dac53e2c5ae31c5187f7bb0c63ac55a7d01a657985ef3708f58cec839537bcbd5a21abf6b82fcb330bde56a5)
(br 160
(k 6 10 0xb32fcd73247d18e7f86593f1b898af31d0e518f2ad0a327c4f9af313cac430e1e2fdae44ca321cc71eec3146b32fc92a5)
(k 7 10 0x13356b1c64abc64afc284ad31b0c2bcc2b311b569ae4c592a30b32bd924c55a21e64cb4254a32c497a0ebf64cc67643c5fa7cc913e879929dac47d94e89a0e3de5e9dab66b530f763859a8c98ac5aa9289aac49da6a94a8c32546589354a626af839373fcc70b37bcacd70f798b265f4f)))
(br 105
(k 7 12 0x1ae46ccb4faf497ab4619625ea24958cb46d3e9908f859fe166f72cea9bfe5e54e36c914a32d625e8b1146bd3c8b13dd134c4899467fc94f564d04294b1448b34cc4457865a7c49513518ff659374ae5e995997b292562ce261414f835942af64c4c58cae3688846d3f134345e9662cca1b0cad96192af09f869aebd1ee4c8c9c4ace4af9)
(br 133
(k 6 10 0x2f483ac4519075f9e48382fcb32ac1d3e990c792858a245f98e9998c445e8a520eb12f513411077a88bac45191352d5f2514b04fa04d589d4d5f0715e51c6e62c9)
(br 77
(k 7 11 0x2fc2fe22296825ea244f889a06af2ce8e2fcc788a64146979aa4fa85660fb4349fb4a657e28d7b290579471b49d7a285662b58ef91464d55a59935578ff236fb16657bd6523fcfb15a4d55f13494f5a08819ff252067fcbc56c6c790ff92a369790389abe62c9)
(k 7 12 0xbd0c6b1162569e425c9f5e863146bd146ad3cd048991b7d91383865a5e20d5f2b4af8dbdc28e364dd1357c1e62c915e5e88dbed0764ca423665d85621965798e0c98dc7d4669282b48a2588f27d56be4678ad6583ed06b1618ad13e4c5324c5923ec837cac58e2fc5e9255fa7d0f1f2ad35c7aa5244d257c8fb236f798b254727)))))
(br 87
(br 140
(k 5 9 0x9b2cc5398a29c994a4d559c3c9ba366ab5c4ca6e63c0469932c9)
(k 7 13 0x8918e445336913e2f603291039290f80b248b897c061e4de36205111931b192d58986aa7cc94450120664c945e90164c3e869b13226479ac931649254c51118f0109959d648da4a6ab24ab0b089264c99291343dea45d0f46df280b4c8991313e43d7a64c1e527c80c31394c1e033520e8d8f221683b5e62236d7ac9071aa41d133de37316491343c64c1e5219294c1e02c5))
(br 81
(br 100
(k 6 8 0x51485a0e8f4a44bda63991e6aacc8089a23c65a024f0b387a2685d05eab1125a2a5241c3e5371f4c636bd)
(k 7 11 0x94c1ca0a228c9f21f2cb5e9112530742d7e1a7171ef132528cc1d0b59a7c4a57a12a35c1ca1a4a4aa3c9a9a63e6868ca9d86444993e4494a78ca048c9123e51958a3c89a3283ca47aa32d559c3c3e68a478baca57a26519119349eb295f92921f5318494a8a731628f59c04232a52657e14e9935566d7))
(br 99
(k 6 10 0x8889f8c92580afc445199588ca948fa5e5fa660226592b3222446560f94788ca0df71b1197dc4445df2cb4f847c2cd56484c9f28cb2c8c8fb7cc4602b1)
(k 7 11 0x11911b4faf457d1923e1e20283cd57a255130f58d9e4f762a9c46636465aa18a7dc6c83a223e519879928f61ac462883ac492a22f7408c9222b147864a35350f587b145898a2c5f7196aacc43c4c90f8db154e0f98da7d7a43c3dc8747c944f8f58980be53d7e531380b2c44ce61198793e811ee8f52c45660f94068b110c927df251602cb032d3e7d7cc6d62d3)))))))
(br 138
(br 60
(br 105
(k 7 10 0x4794628d2ac310d3fc869fe9f65ac4899ae4793723dee2931f7f91f14ef76184c875262994fbfd96ad0ee4195e46d3e27cf7052e728d9de3eff5692f1417cc6c4e5eb1f518ad1ea86a8c272a4a631f7fa7d96bd)
(br 87
(k 7 12 0x9921aad35430d5a591424a9bcb102569b133ed46146bd2560e6a851c1c9bbed1322644c9528e0e6356cd46a92a4c93928c993556222c41e5e7bd4d5b190d744d5a226ad2641ae0e46d0d53a8d7a1068f20631a645e992a35fc2c09cc8d2f1259cc0cea995f897a048f35435481cbc6ba8e4a4ddf63ed31282d589ab5929b)
(br 81
(k 7 10 0x30c20c86a7d3212598b24a59278fa6aab4aafc20c86a4e9f6588fa1a27df6cb6aac41078d9aad7648fb29c20f538c8fe8f6184d5f283a7c8f99e4fc3421cfe4f897a3e877bb5596ad21a4c456cbe2646c8dc7c1f5568dc1c32636fb15a156730d9a91b03bbe557133ecbf1318d93186b2e4e44c2727d5593986afe16bd)
(k 6 10 0x479366b889b3c8fa649f23e44d3e44d9f0d1eed565ab4b115a1ae55ab4cb9381f31355ab4a888386b2cfebd))))
(br 54
(br 105
(k 7 11 0xc93e489ca44d93744d5e588f5131ada6f532527ba8d6699063c64f9528c32f5460ff87a6cc70f79592f28e1eb34cc943252a25464c4cb14c8c951c6c6194a23e95acd3258c444654a0ea64bdc64bfd323dc51be45294264bfd7a3e47c9fe8332562cb)
(br 81
(k 7 15 0x4950744c44c2657e55c1cce879af4b14e12a995f9066f14e659066bac423f11878bd2fd06355ae2c4bd9c8d51432914a5e962f917e87a66a29b1621f6bf8e8bd30e1e2c5af271aa44892c3d3214a5886f4cacc52932bf9cc2c21aa9a948314ad75f8a521e995991f32c831ab0f35d63190871cce2236735089ccc41fcd6418bf38bd5024a844ac5aac9)
(br 87
(k 7 11 0x14a4aa3cd511e24b035f95383a26325f69911b4bc7a9f7394c9aa226a999e7da66a29b1920bf9ca94953251e2c4c96a883a635148539226c921e5567241d1364d4c59a0f114cc2c1539298ea547843accb16a92f09b23ea6bf1f66712f59c3c2ab253319)
(k 6 10 0x254cb93b0c2852726d96bd0979ee998cacc09794f318cacdaab11199797e7b819d32955588ccbc9511959bdc4bd394c91904c8eaf991a6d96bf528671669599241b54938838cb2d62c7))))
(br 81
(br 74
(k 5 7 0x222bf55a24478bd8d91f55be42857a107b1cc4f55fca424abf4f95b19)
(br 82
(k 6 10 0x12524b211259d95396d24929962fc43ace1611eb332da617f0b10d21d66d344ce447e722730d47c96d24e234d96898d392be49c939978b3166d7065a2e3e58ab67719)
(k 7 11 0x30cab1195991957b545088f35438a2641c641571fa49068990d65be4fab103995683325421294dc9494a0c3b97e5993641ce4106f59c8f55164ac940af41a67d9c820d1340cc42ce5e206766911f4bd3b599f63224a38ce434c6592ad)))
(br 87
(k 7 11 0x21688a842fe168c9a6a505fc9592618d7216536328358842d1934e73370bf858c78c9a725529291a6f921f194aa3c3e821d6719528c942c5994d89c6542d520e7ba2610b26e6ef79c81ad6683cbc48df65985c4eab39bbdc9b94d6ac4e324644bd378cbdc524ea40c4d92ad)
(br 75
(k 6 10 0x6aacc12a8f32d86a51271ee9b1137c9ee86b4d96bd0619ae95478836aac458a267b827cbd295a6f72c672255132c46587559bde3244c154e2b10d246cd52abdd92ad)
(br 99
(k 7 10 0x9f8cb5427da6cb3e88cb2d2ab10b12724a8d3a4c445fc951e2173911e59a564fc65aa49c4fc644583f1bc8f21d66d365a9430dee2c441bde7211eb14bcf78c87d9ee8f26d920515883f194517bce4558a542c9dbfd629784e54a517bc647bb2516ad)
(k 6 9 0x8f21a7f8923fd3e12b7c9f562cb1962c447bde728c8f764ab42cd1e051195ef3914d7ba5f193255a0ea3790ea50ff529424faf44e5feb1058ce4c914b197fab5968b)))))))
(br 144
(br 60
(br 81
(k 6 13 0x2644e5034068a32deab113e55901202f55891b24a8f64a34435324367211347e1e64a648fce4ca1966a21e649964a10653c3d397aaf4649014455607db257a73192978da5421a7ab2d62d5)
(br 87
(k 7 10 0x43cc99290330d4240d39272c5588ab4aa3c9291169880b4c4d9a6f54945f94e4d9d672226d34b8c917e4798e17f2585826a1b4521e9cc95367581a648193940c9ca07434789721b034d8254c253d4327c2dae2548598a4dd2c3251d62c0e26d5)
(br 99
(k 6 10 0x2fce53626d1f4ab5440ca1a6f0d4d943266ff40d7e1394d9d44da7e3e069d1d36c5809432731b7da646287d20241b15324044066a7aa7c9923596103a4a6e8f0c595a0c0e32b498f54fb2daab1)
(k 7 13 0x46a4a4cb1429d8a43596bd17a30c61a07252266b8a3c6e3e9923e6bb558aab0ab35d8a2026bb153235daab1139234a291e8da658a10192880a1e85a36720a647cee7326d0b136ff0ee4b91f23f0b9cc6d32c55589f10d3fd3ecb5e8ff3148087fa7cca13eff9ab2d62d3))))
(br 81
(br 100
(k 4 5 0x1948d2542268d59962d5)
(k 7 14 0x5997e992c45e82828fa19254a7a9c452962cb059c2d4a448bf2cd33250d52ae16819292acd589859a94b14a489868a510d529aab19ca0c444d5349133ed2a222f55087da2686afd331d08f1ea4aa9d8647c8f9424cc9450932f55e886a645ec945e932f524a8691ea523258932d559c3c194a2c944bd4394956f54c894b0d2a119929a42fe1a55a654b011564c90d5286aa64a559962d7))
(k 7 13 0xc5538c5559668f1013fd7a4bd669914a5389929566324ff40562cb047d2a1651f2554ac318a4aaac4951ab347869af4b11ea4065e3fd2f92a321ff25445a6b34c8b11924653258acdaa2f41aac94684053345435a6b365a5c21f2518631592a12548c8599ca951e42cd324a4051169a5c92a8621f25858951d487c9537034c8a4c2cc5273192548c992b12a667a65aaaf)))
(br 81
(k 7 12 0xf912732c068a43cd7405eab126a42ccab9064d157e51423d1b38932f558847ac4bf55a341cd035fa3610742e9693a06bf55813e63146034d20e809ea2ac9f85c944ba4e8090385c44a688bc9d0392b257295081d0c81a1e40e628fc9c2ae62255730b92af413465192f5588fb1f67aa16830a6c65f69f2268fc3ca1a2665b248cb5d72d5)
(br 87
(k 6 9 0x1722ad2a4950740c5592658ce58a8f1369290b7a92a992261074335c6bc4e1642d137a89518a978384ad0d0b24a9b31606d5)
(k 7 11 0x46ccb17a1868f41c4cc6d8aa711b628c54c861bd42030761b151e6aac430e0e30ccf4788ca22952f48d11a9b6589f1f64db3c83b5daab922630d03478f944cfb8d8b92562211ab92f43f93330e3e2661e40d1ec583843e3e7d9aeb90fb41e3a879076bb15aaab11740e4a32d2a44445df680b2d3e3ec4684dc752ad51034d906809037d91140d7e995587d194f531462a64809177ab2c27df67ab5562c7))))))))))
(br 122
(br 84
(br 142
(br 106
(br 98
(k 6 9 0x1bcaaa13255d193390c9264648f672790b331caf18e57a84c99cc4c2ae6e5392b4dcf229e1e29e0e2baaca862721)
(k 7 12 0x1e51321a88a26c70f250b042cd426483ca26b322289b1c44c9550b063e9322623c226755091eaf35d8207524cf29b23c47a542867313638aed54a1029ce6b6a49e4a344d670b036d54545214e4eaa1608991d51328c1826daa85550a1d66a70ab29c7db1eaa2225398e8718e95508f29d))
(br 96
(k 5 9 0x478f6023e83d6290126453944bf4ed542658a2acc73a9e40936294f2115663ce4eaa1)
(br 76
(k 7 13 0x4051109d88afc80a8c5393b2128e4c529a5c542229d31491c057e28c4c51159d4932afe2a2029329c1c422e466b956655fa74276463ee0e8db16435522a2fc44567214e91b10d7dce44bd0715629e45f889afe664a54e51c37a4755808869295990d61a9e728d03ece57e8082fe366d8a9014e48f46c8fa55264bc97d749bce45fc6d8ac9)
(br 136
(k 7 11 0x21631e66870fb47d8e9511b3aafc2fe02cb14e8093a3252a5fa3c4a912538a5326164fe02a31123a8891d61a638468eb0d17f1b31e16075a58c32fe368d53ce43d91e6588693a47a354f2113a324c319661a54a314a3aafe3623e87254bf13a4aa3c5fb2d8e16aa50bf3d9d55715)
(br 56
(k 6 8 0x14eb517e6192630cbf79861afd96752b254521aa96aa52369c8958a9262a223c9311e879cc1d8ac9)
(k 7 11 0x438c92d52a5fc1c80a2a234c9a88bf8da3c17e8d202c9a889323c64afe2acb0b5528a724d1a24d0164a8c0cb5aa4cd245441e2a6289365c854a2bcbf12a80a3c49a8c4a526cb6492452853b0c53afd1a1fc9bb15920ee41a265397e8d7982fe16498b353a344697e4998ac947846993132fd9642c9308f368dea711b24d6aa511a1dc8f49b254739))))))
(br 134
(br 136
(br 123
(k 6 12 0x1ee27211479391b0d52645389a36195963dd1e428313149eba51d3f07b418835f9734390a7c3f893a375b11a4c9fd06099599975b09b20c7b638899ed7e57cbf659fceb39)
(br 88
(k 6 9 0x12716b2b041c6ccb3a96b3d0b585cc419675919271e723a395b44ca78fd149591329e3e1e465a368e13a5799445a365321)
(k 7 13 0x2349f08d5ab5c3c9666592344d7e7511a49861cacad8ff130af89a4e7228eab1fcafa96a7986a3a4c23461a1e5651e26a790ca41868728eb61e4a35c8c727c59bce260f32d4c3438c351d6c59c4c3a9461d4f2b94984f97c991d4871e6bf4e9454e53517e9f11a5ab5c4987921d663cd7e7553c7c9488dcf45fcc6ba22cd32bc46932790d75998e87166a32fc296b3438c734caf89841a267b5f9d6730b)))
(br 106
(br 144
(k 7 12 0x14eb314e29c653fac432dee6284ad06c735ca7162cb1622c54eb3a3865bdd4b3b1620f28db5d8b231ee314a72a853c7d2b4b8f30f61ee26c507f65bdc3a88b42ac68e9187b3cd070fecb0f78fa4695a5d2729)
(br 156
(k 7 12 0x1fcaf89ca4518933c8870f2ab35c89a4c21daea75987944d8f1f0931d5561469f9bc3ac7caf1063aaac8f8f2d75987915f1363c2c156b20feab252af898559ae391ae993cb14639964a48da3e899132771b41b1c94b2cfef7)
(k 6 10 0x10ec51af0b3dc628a7518a3834a0c9395b1dee58859a34258de49a8c51c9332ac42358e23596f794d44989177ba3e3dc851ee6d09f3ccd751d626511359849906f763a365309)))
(br 148
(br 121
(k 6 10 0x84c4c30d0b2127e4eafc17e9d24e42992163f94e29c4994e4f9087f21c21612a89164f89859986a724d4611348e12a7246a3a757e8d1261168527449a364224c6bc8e12b1)
(k 7 12 0x7b8fe538de20ca79a9268d0c346830c873a8b330d1a6f0873a91a93908379268d51841a9c29c9d37a6426485a38a3da55555d63264de755f86193e30e5630c7d91a852668e2cdae6f10a4e937908d78488327cd79fa4d63071265893a3a9514ac5fce51a09d1953eb1ad84e8fa28e8327ccab10c37b97e212a8a0e6f51d62752562168ea88a32fc41abe5197ef79ca34fecb))
(br 88
(k 7 13 0x42c24959236b8a314e215075551c4191e51b5e134d29a3890f35d462fc85a9a8b8bf9da0c53c3c4ed0651b5d0a08346c85335924247ca3cc69a545099ac1c4d62e91a424d523243554f8b5486562435945c53c8c14f3d84aa3358781328346d644292b0eaa74696b31a3b2c294a714a07f3e91a99b2d1e4210a23c7d2164268e8532df426485a3a3662f3)
(k 7 11 0x8510a7bc245f8a7518bf8582fd06a30eacb7bce448c83c7cf7a6a6a1973b276f390849c7d0b0fef731446e1632dee512262fd138598a1fdef3520e4995134c8b17f1b858419467f7b85fbcd8b599ca949c87b83aafe168a88fafcf7136419ae7962ce69a99)))))
(br 78
(br 136
(br 158
(k 7 10 0x3543d8b332da6752fc9592b65ac424d6661875658c343841996755f9445f96645d064791765857d969f4ad0f6a87d96629e8a850fb639ec7d966cb3a9e446cab608f62cc95b1daaa11865994e5f9aa30cc73d887acc41b1c41afd1e2c4bf485968d)
(br 174
(br 80
(k 4 6 0x18e47cbf55b047b10e1eca74ae42d5)
(k 7 11 0x55b54479aa6595679ac434cb332dee32d7e09f1fe56cb1823d996f712b1ed8e65a54abafed27517e18ef72fd3e25656255e63de1e0836396643d96f708313e8532e8e79afc4adf68fa54ea47c10653a14cb3aafc49e7e978a732c839abdeaa5107b32cea167494c8cb2ad2a3cc4855627d96752b2554a39d49f40692995f820d7e17c7359a6479a3c4191e3fb2d6265))
(br 190
(k 7 11 0x18e65c6c3c9ee0e641c6c515e7335fa7c47cf6608c15faac659865990128a90bcd7e5243ce6680a3f453ca648790f27c757b89f2ac753c90ed505f9a91f4068a20c41b0d0e27ea1a669f4044cd1fa2bcd7e8d065c3e9213e4cde76d2aa43e923de868f9943fa668fcae422469f3cc659e73325f0147e8a5162ab1)
(br 182
(br 154
(k 6 10 0x5fbecb34262627cf390ca5011667d85f11eb121c6591e79afd1a4ac5890e5fa7cf3b4ccc2869f2870f9088b28e752269f18659c3e12f7)
(k 7 11 0x4fa1ef72be79ccc90a561d52ba3826ceb21a1ca40bf4fccca209f2fd4799becb33a8486861d57f2722a58cac3de432faa88f202993550f1f6599d4f3490b311b32ceabf8a8b3236021d432cb33ac5446c065e284d517e8d0b390a5e2ce2651d1b5f850c4d2f2fd36759496711e2bf673ee265fa7ca196659d1b0111e5fbce6745))
(k 7 11 0x23e95a872909f99a56166cb23cca196751970f3cd2495a4e9481d4ff4347c1a63d9d461c3e86f719632d6250ca75fd1e435517e7b8f744e1251d1f50c49d07949ee29e3f5590cd479a1e808b331c4cb0e3e28489a6680a3ec730d0e49d1f2664cd06809e68d23e47e8e755f933202a3d5c49d235f9664051e24c9f1fc8f659956345)))))
(br 106
(k 7 10 0x41c3d9472891a4ad4313217511661063fa7cb36594314e27cf74723ef313e46d5f2b8983daacb30fe7bb2c65966a787c8425f1b45d23998c714eb38f8b332c13f1f639967b166a79088b8615888bb1ccb7bd54a3a1e799e41ee8363a366a3dc3a8c2b110e59a365309)
(br 148
(k 7 10 0x32c49bdc5590761afc4563630d0e30d7e8511e5f8cb21c618debf42a343ed065f92b27cd7478619bc930b3379268f0c3202b33792685838b32fc8f24d23799474049f11e1f4831fd3e4b11641961479454fc8c4793e23451194fe9365ac4b28f3115a38d7919d4ca17f210b12fcea4f92f95c56fa2fc9785f5f9bc5fc8d1a99)
(br 154
(k 7 11 0x9d90abf039906712157f070c7438329c4855fbcc0ee2bc3dee55c655fb2c30ccb7b8514388dd5c27ce655906655fb044051e0cb3d9073cd4f2116629d8644d1b3cd7f0942a348485f9af09429012ae619c419612858389f43c4fa1f090ea257452132f31863a5c0596b1)
(k 6 8 0x87c6c3cc5fc1d13999138f8cb44c65a5f0f7bc841973d216128a90f132f308343e5e44de6cb08f8d94783885246717988f27c9d9e67f65d6642b1)))))
(br 70
(br 136
(br 158
(br 90
(k 6 10 0x21ca71726594e8f14e3dc932135f10e7bb4d1e325963d97c29ccb35cae8b0a75c8b129d1e1a6a732cae2c5570f)
(k 7 15 0x1ec6b97253a3c4fc8420d8620d8e20d7e2e4a2a5ec75994e31c29d0e3cacdaa17f39202589a62cd4f456587f1cc8b1aa2b9570f519345f93e32d1e35d4e29c6387bcbd1f1ef17598b155a3c7b94ed522ecb126539ecbe18e890c7478f651a4ca7508659ccd52ad160419cd7f1b04f5997eb916649906c704f5994e29b54639455f9ec4bcbf9cb2ceb6b))
(br 166
(k 7 11 0x47a546b91ea32264a88f51c7c4a94631c9cafcfe226b331cbf3ac2c6197e35c51accbf2ba362cd1e0eb132fd72a722622c5fcfcd38f861a1ca308fc4d72792fe730113e17f2928c639ec47cbe8f84823ea663a365f22c31cbf18eb3428f6659d672f70cb959ae14e8514ecb10a6591e9fa365f24e8993183a3e8ba28a7106a30d72fa3e12b1)
(br 182
(k 7 11 0x25f451ae2251e5f9210753256617dae47d15633329e898cb23d2a518b32fd4e16442996750b28b58ca42ce2622c89b4e4e1e48b9788b11ed3172799cc0425e99d3d1350e5253c87d0e4231d1b4a41fe86a7c848dd9e72f7)
(k 7 9 0x4fd3107b28e7e35483296a79885190b5b29e6b0914b8fa5614f1f3deaa1731f0308ea83aabde87210bf79855b5cf3588f335c4fde70712a589469313e799aea7948639e66ba542f8ca23d2ab10ea4f9ae2fcd357de6a78f91f17b45cbe0345))))
(br 106
(k 6 11 0x498f765ae4899092131349939227098589cc2d0f23f0913d4a5358b86f8fa8c4f61f2124284c4d4eb32264dd1347e1220d1309322e8347c25ee1dcb323e16c7)
(br 76
(k 6 12 0x87ac4858a3c7d2380ce443e5e48de628e7ba0eb3211ee899864857e5142430744d0b53893a168b20285cfd62b320e859167b97d8dafcde30c85a36bf918f72fc5f9fd9329)
(br 66
(br 148
(k 7 12 0x1930944d0117e599873917e2cc8ba9cbf848b329ca32c4bf858a122e26f31865883dcfd095f8bf1fc619668491369a9c1ccc341ac4de2c59230d270722620c9330dee5188f5894e0753dcd44fd4e589bc58b257f1b046d3f378feb1236bf8385997c499ee59a2e26cb)
(k 7 10 0x8591b7b94f35053c6e134d2122e51f20e8997f0b3de6a751960c72fe42f70c74191e9329e373d28a28a830f39b994649ae879e68f08b5f8d753c6e1211b53c3caca0cf390ac42cd370b12aa3c3cd666597eb99a8bf44d3913f8f8bf91c269b01))
(br 156
(k 7 10 0x6198e8344ca721680afc55893404a7619292530126aa75fc1c498bf858bf7b879acd4e17f354a6028f1664a602539013c894c057e08b4d57f132370f7bb2c8591b4069a5151b9a90b3dd9246d0b0fe4986553a853b22e52a3)
(br 166
(k 7 11 0x65ac458c2c0f35f9931b5183a9a645d1551658a335c4fd269abce161355f8a39f91328c51d4ebf1926bac6375113e798479bd622c4799aea344d274583ca48f87b0bf3dbcc59d2f9aa8c6997e5187f25c69ca59713a2c0430cbf8091329c53afde61aeb12031f162406461631794bcc3ccd758c6d1e2167bc5c7ba172326e558c9a2c7c8b8a724d422fc7f45ca4498bf2d54e58c6d4709)
(k 5 6 0x24ca71073cd4e4d5212430780a3c23c655888f41e021954ea3)))))))
(br 62
(br 100
(br 174
(k 6 10 0x11b7bc3c2fde62c44c8eabf8dc2c7988da14cb589ef09135798f765c040c2f7065bdcaf2f8af87895bcd16b14780f6755f996f717e4f93318cf34789b27c8f65ac63711)
(k 7 12 0x7bb2c13f4558845afd8b1b41c32c8f8d845a148f32e8a32c3fce5ef110f334e3e444f332c34cea9789c048984fc6cc7045c457e57966852f68f2624ce36cb588a1a3c25e52cb7bc241fce60eb293d87f117a2ac51e13eb13147b0a6ce5ee51420d7babc256262a3e3611309f11a290f11f1744c1fd364f95747c6e12b103dca5160f7294b9171ec7f47bdd973d))
(br 88
(br 166
(k 7 9 0x8ba468dd5c20e65cae5255c47cae2369202889231ae799971b8492b27c88a92d70aba3987018a9e44450625284a15961bc9f5193124e519bc4f9472309fafd060868332d3f114c888a128332d0122a808f384cdd1e650ab11f1b08f55c1ca34f845c442fe36a3c25e60a38dca4a38a39fa371115651c25aeb5)
(k 7 11 0x454ab03d9a89f20cd75184f96b2942c6c8491326b09948f25ab2c658cb4795646c43a3c80946ab3c852546d732cab5ac44a39319184252b2766542c6c87a12958cacb9a8a327cb51460be90d7e834c8bf27d971b1e6524f3328873cd6a8f13e519572d46547aae235d))
(k 7 11 0x3cc61b2c8d91e4f8ab1ee22d96c33f8bf0116af3d88b60c2d7eab3ac442fc9ca2a790f72fcea22abf629bc7b90b5f8bf62c8e9a4545995d7b97e7588a647ba1210a84c6ccb11e55b067a3dd09328a32d44c96b390f346e1632def0918e454cb01a69010eaa68cb9ec6c44aac859ee28cbf3de9a651568d91b7bad622a5)))
(br 54
(br 166
(br 100
(k 7 12 0x20ebf30ca332c46e2246cc723cd5848a311e4a947090a3a8c1c51d671394825653071071b0ee6ba8c59b2c978a38da3e2a930af2fe6e478f363913426530111559884a2b372a329519376591f2cc8f23e3d91ec788863a0ccb11f8aafc0f6bf32e2a8f8d823d8e65c25aaf708f17f138d88dce5310ee47a2611f535fca60e2cdaac5)
(k 7 12 0x1070bf50bcc1e4a12d52631cab3ac449486b996024045997f15aaa648a9013de2223e28c8dbde23391064797e698bf8d895aa7392a7117bc545998e47d465f89bc7def09aa96aa50f7859559488fa52a311747d8e65bde12d5))
(br 158
(k 7 10 0x28526558c72aceb1121e4042e4ff0f172659d487ad622a514a43a5248d0b4a6724a4439a6166937b83a9dc833db1c3f8a149a3e2220c1d55e20d268517ea318a2bd265453b52a3e364441d4fe49c6c3f88daa31749a3d96c9)
(k 7 10 0x42cf73152110746d2f8a90b21499988c50f651c2c84a36f79cb248a84788f63b26ca18e8da730b21ef708f1fe931552887065cbd8ef7156a110147cf72558ec93ac446b859a8e3e7b98a908ab88828e3e7bc252114e85889196757bc46aa1470b166859ef092167bc4592d5)))
(br 106
(k 5 7 0x44c599af0b0835894f0f21e7ba1610eb3539442c61e21cab2429c9d6227904d95e599d672c9)
(k 7 11 0x24c510a2cb018e9342996793a96b1114535cb539879638af13ebf29c4454e41b5e3635c14f116bad5464250143c95a1e952d596b10c132ca21ae5fc6c5c877558d78da8ccb5aa94599ae1fcf75f8bf2b8aba724be2af723e97b4d8e27c3ed069317e2fcfe49a6e3610b2912a41c6d461d44550f3f92a73083588fe214951d4fb49c6d96c9))))))))
(br 96
(br 98
(br 124
(k 6 9 0x11f14a4cc4c46d4e27279d754a1570f166558aba1a3629cb32fde7134ecd423c7a4e840a756a2649d2fc9aa5e18ecf99c4eba29cab0ab0eac789a843e8ab40ad6731d)
(br 76
(k 7 11 0x2ae3e91d34598a1a6cc42ad07a08aab548987383a1f414ec8489893a0d7e29a44daa85227391cd4e17f270bf52889d34fb391cd5621f7d2274d1274e49ad559cb4558b32ae5a33eba2fcab0bfa3ace4e2cccf0cf539660eea78383ba9cb32ae034b1f64b59f130ee1dd561bd6667c84e629cd517eab0ab3e8a72cc9b2d0ee59841d13a3c8479d9d56791562aa86731d)
(br 82
(k 6 10 0x2272d40429cc735849b3c45b1c43ccf96a9e2618e39c748f5fd24285aa44c89a4d8e05310e6b89a2c6a98e9323643c67c4daa8357823b1363a1c835f8499072123e83a1c4385345907132fd5739)
(k 7 10 0x12d29cab2745088f5393a14229d6a6908f46d4e2051b57d241e51e44d8e29cb540ce5261a459a167d84f1ce26890893994b112175435d34d6424e82079a0d1d4214e89ad5033955c7411328696429e4489422cc8387835906910872ea86273957850c2d494e54e4e43c8799cc749d22644ce642d0f25b1327a2556d5))))
(br 133
(br 156
(br 94
(k 6 8 0x57946b329c4194647c9eb5d4f3713e10279539ef1b083519662854ed51468993d1414faa713a385395344c4e6aab)
(br 106
(k 7 10 0x2f26b578c733caf50c4c2866e44d5627aa11431357a0c6394357879558a51b4832e5468f049cf55ed713db491d5093744c9fc7c47d5343b5e5aa715d44932b489913f23eda933c888844d763a5d0af899f54224c8126431a265ab3)
(br 82
(k 7 12 0x50a3ea70a79ae7a51a3cd714641a6a35e92bf27a20c8f5181f5567f2be268b0f74f6364b5729f1022fe3629cbf5ccfc44cfa29c518d6bf17ed744e9a29cd70d68f2867a50c35b5e5b5315e6785ca4e3e23e6b3dd1e0eb43286f32ad7ec7)
(k 7 9 0x116a71f42e5264fa14639568918e55a8446d4e4f53e226c7508a12acfa2863a750a9a9c2ead67a2acfa1567d9a855a2411eab4493753ad63a812829685fc6cb9a685fa2649abc359065fa8c8997e44cbfa9aacb092da9accfa99))))
(br 132
(br 94
(k 6 8 0x5a4cf28c8dcf47b89d15e95289655347ba273532942611564f89f404f35389f5985393f3d6b9cc579ae4044d48139b5c98bcd4e2248121d674b)
(k 7 12 0x79a872d050d34da10aa1296b59e85f8e6ab3e83ac948d8758fcf42cca7288cf2accb354ec441d69a08f20cbfaca764a0a72fe8e52e1f2514e26ef35fc6c4fa1f1f9e8bf50c47a265f9f433d065391e1957e9d9a9471e631e026b2865fa273510f4790f3ccd75996a9426a989f6baa6925166558a72cca3354e853a14528d74a98435c89bcd4e3cc835185d55a24558f3539666ba765ad5))
(br 150
(k 7 12 0xa48a331cab44ad427ccf1127d2769215651a2444a549d12a27cc24e8b328c51aad13498ea046b8d64784191ea30c77999e6b19e55afe9227d0f40572a514d8d88dc751214693c7414e7f33c9f8994649d7f414e9272d6a39cc6790a39873215734d80a6421cb32ac41a8d1215e4c59e83107579ac35a9c2263a8f08f4493ab30679cc4f5396657b5e92d5)
(br 174
(k 7 11 0x4754e08763c744f4bad55090a4f5254754a0fab517a910bf35e4e9283aafe3aa5a49a428c34ad4156679a56b598e89f1424f9d44e98e8718ecf14649cbaab88835e2213f279763aa16a94123a2ae97495ea248e89d12552666651568da86221123aa866249d230ab3a923293274ec445591328d274ec768299)
(br 180
(k 6 8 0x809f41732349e024c5ab3d0d592a6a0ab9a9aa892829988a748da1e46dae496020d78d9cd271aa55d2e62bd)
(k 7 10 0x13127a3e93b112b31d2622ce3b3f22292a6285149292a52746baf64a2f662031cab34ad513598ed2c28eb988a6213a99222b9a09254c44ec46932709ea925057325529aa1029a9353496a13153967353cd257a156b5354a594a52d6a690a74092a6a9e42ccd723d0229c55a24d22d439a9635e4e813cd263b51))))))
(br 105
(br 128
(k 7 10 0x10a518b54f87d558b91d53b1108f13a9f9189f2ae4e13b2349e2227c93a74ab87863828d0d3a9f89be4898968519f6731fa687d127a2a762223c96a4e9d12d39a4eab8ea645189a89faca248ea642ce3af94e89d28e9aa2556bd)
(br 123
(k 6 8 0x13a9f0a35e8c74fd042753f351325297b0f13526b3d08f9189f8fd354a272a32cc9f5ec243a94a126b914a4fb1cba14a8343cda28cb323cfa20c42c3c1cd274ca7d3b11)
(br 143
(k 7 11 0xa0a944aa7a4ecd42ae72bd4742745188f5ca9682172a52766a5e9594e63b0714a13b414c87f27d7a8ec4c96a7a18e6b29e9a5ec244c95618e55c94294759eae5261d54d04fa0479a14ba2e54a1e4eb3d4754e24a27e2653a644c8a3798933aae53b11)
(k 7 10 0x495210be3f93547447483a1966f94fc4c474f32f8fe1331d47865a5687167134fc448d9358384e9844ea16220c29f8984fa944fe4613e5d142a50f2758dc44558812853f130b54088f21c8b52881172a54291d0ba851d4479565c902a59cc3e7aa7))))
(br 147
(br 128
(k 7 12 0x2745ccb428e729aa5a0a56ba8cb32ae1e1567d13b3514a5589d59cf626f90a32ac519567dae8ab2d251075a29945f879a7c872acba1665fbe45f926b93a85f956654cd753b110a32fc5296a8f02aacc91afd329d14ac716651e86aba4852a6f2d09d5f89d5989363956b57cc744844cb2c18c419129fa38de9aacd3a1dc832cd56bd)
(br 103
(k 7 12 0x51b5c418b96584eb2c6a902d7519570f13227417247272bf3fa9682272a35e8ab089285466b6a82f53f1f1f66a13a9313f4713b357cc4c294a128c41aac1aea36a9567dae87531cb92ac558cb2fc8f5c9fe9a112d58e85f32c8f23abf0d52051223c8eafdf21969f2fc8f5c98c4c8a32fdf213e732aa835c9553b11)
(k 7 11 0xcb35c2f52b9ac4c4f91e1fc5f27d5665890a7d6613eb92651d5fc445593551851a75661473cd3a28cf349d049c8ab4493a5ecd49ea9a51d3a2766af9898c71133aaac639568ea24146772fd560eeab2aa76231f16617a4d4bd4faccbf898a50a51d6aa9d09d4cafc2653ab30b9264b34ea7e22f7)))
(br 63
(br 154
(br 78
(k 6 9 0x811f25d0fa408d52c86bccd0147cbb2d0b93a8b94254a4257a65041aac6b9e6a72fe122acbf7c8bf5c94429e1229df22957285)
(k 7 12 0x2bc33d12a310644c89c7d12ab1224b512a7109ae8cf47d0196a544ad4e84a0e50e266b8f92e63e33c5ca731f0f92e6969cc065aa5083528cf5785cc0440cf54e8507ccad4149941518809954a1132fd2273559f41014a9855e11367b54734f93907989b3d01518aec0556224839e74b1124951b84984196127305d44ce54ebd))
(br 168
(k 7 11 0x47d4b9692d4ebe415653d2c6b8f353ce61e29e0ed5113ae9019e83ceb31352e5a504a125b498e84ed04a0c850121e80cb57247445cab8fa8643de68dcb5f221e89cb489a02f99ca9447c6a9574b19e7b8a10d7409e54f398784495992a72650815194e47d567908f8b3594e556a1899254e602bd)
(br 128
(k 6 7 0x51956f91571d09c89f4755af42753e5789951957110f98e86b28eab11ec3289393291f44d1d11f61be65aa5)
(k 7 11 0x283214748ec4d0917e1dc2ea0cbf55c44a09137c8bf88a146397e35d46294a36185e93c04fc96227ca74ee7355c7c5f842d7c9d90885978b995896a7cf30d60e733aec75390e64285593e7313a8590844d047918e6aa867347898a32ac61083106a36a957391724ea161ecf28e274bd4fa4a2429ca94d52f61e15ed52f61227c20d4a5187720d3e5d1464e48f20d4a6d14654d4a7d1066189f39a7622f7))))
(br 154
(br 49
(k 7 11 0x28c3aabc851567d156bd0bf4292a519660f284abc6aa8cfa2bcb35ebdc3e52a1aa958e8951135c92aaf28c44aacba21337127131269e92ad71aa45d1343d02a32acfa20d13254113136aa7c20596a35eb3c16655b54bd448ab1d45133c33e5a811667b99ed519e6590f4bd66bd848ab226b37c82fce69f30c2fe2688b3d729d)
(br 78
(k 7 10 0x42422d4e32be4205125c93333cf7354799ae81848892e44f9562fd4a40c2433e26f9b79cc102a78489544df2850289ad4a618b949899a26799ec3591ec314a409cd4e14a5ec0437b3d4629c12707aaa86772fd574b)
(k 6 10 0x23e81214d50d52967a18e539131f035a3e7352c065a5d0793e52a2ac7352c747c8a37b82ae26f94259e3e4a325aa52ae027d13e6794e0e6a72ad120e6a72ae020e69f202a329c53aae72bd)))
(k 7 10 0x5eaac5591e4753e2e50923a2ae5af98fa7490a724f43ad3612212af6a8af5ebdca3a72504d5272bd908f90e721157398e9413549caf45e9ab211aa55c761ecf023d8e6b2741ae134d2931d528a32bc9d2ad395e863a7c4791f6793aa32adf301)))))))
(br 90
(br 136
(br 105
(br 78
(k 6 8 0x4690e4551f55c3c5151a28d57010cb29c8fa58a72e6ba2045c8f28da2bcc0c2a37c8f324e79d1493aacf29f)
(br 83
(k 6 11 0x4990e10a9ccfc43c3d1a5592c47a1e8fbcc87a7e11210e799e51a850731aea695a3e7a47d3f51b5c15635ce65d9e82e85d39cf48dc350a4ac0ab57d0f9ca345d3ccf446bdd1e9f)
(k 7 12 0xfa9b1724788f51a3446a0223c5c8a52351ea364893c34c74a48f4fbdc9e843cf5461e70d5287b0f28f0ee3cd014791f6ba8d5621c9486b7990e9b09e4391eab10e4951ea346a24979e64bd1e26c1dcc727d367b3cc799928084e4d68d204795ca3c3ba4a80972a38f8872ad2f25e4a435c067ea3838948be4a49f3f12964cbc93abe13d2997a3d9693)))
(br 133
(br 156
(k 6 10 0x89b1cbf146cf21aa729243d721168d53dc426d5e538b94a50d252f35988b5f89eca42354f1b2e422d4a46c35475b21a5250108f3cd16a79e8cf5fb5c4f48fa8c4494f13458a99e447a8e1eab)
(k 7 11 0x2672524a94a4e9d13349d6229d3f948a71e51b4d1e66bc3414f1b12ac7308c71ae5fc6e92404678a323d570f12a58b5d1246c499664d91e4ab1d935d1297993d23d924fc3cd0f92a7458ace89929798b16bd3433e669f8f3326973d398949634d27e29ea73d42c242ccbfa48a72ce1e20e599a48e956792664ce7b094f894acd9223cbf237674f5af15))
(br 147
(k 7 13 0x8e94a28c3ca3d5646a244789b3cc8f6392f44c8b11e795988f65a4c6b9967988b558649f47911f2f95523d1f459c4649f28d2362ac8f3cb5e9a35e1ab1071a6a3a44e1a1c51d2730d3c895a3c10daddd546d732ca6a3a86afd1622c9f24ca39fb3c1a4792e53e11647b2c46acd92f705597e264d82e45daea8b135987c9723ca4c95b3c4051d39afcb3478b91e50f3cc176bb0122b1d5194119f2b455969d)
(br 161
(br 70
(k 6 9 0x1390f31e4cb35c042557e21ed74d92b658d75184f23d56b11251e687cf6122535706b79a1e7ba2a744f89f928a2ace1ef7)
(k 7 11 0xc93dc22a1a252c9a6b3c3ea1ab11629d1296789f93d2b5889fb3cf7868a54eda43249f9e91221f3d5889f2953b090ab4490d4759f3915d475921e55610e559e6a54e95d15e6b0ba52a760243c42a7dee2468da1e9f8ec448613e9294bd4d25f5da487d5798c5251e9f0cbaecad629b))
(br 70
(k 7 11 0x4fc9fc35312561e4659563cd4ef999d34ac89f29d72648799a46ba027925e7b9013cae47b92632d62c92f8c92e61e4044e8f353ccdf34521e47d8e3cd7e2c5ae3cc9f35d4f091665594617d268081e4be7cc7d0f46d4f39)
(k 7 11 0x156424f74562e8dcc424d926b824df6ada7cc98d89f89ca44e8adacd13809131ae63589ee4049eb251d49cbc5751d97851a54a79887b29cb93245c9935d455099e85590e8918e9302e9e53ea79cc7c47d0119679ac6ba29c438f24f4ba939c88f11e63abc499631b2762b2b))))))
(br 101
(br 105
(k 7 11 0x2f45191ec9035a048710f47a34bd51c0426d7a43d0952825ea58aa3c8792f8aa8d92f705f23e5222a8f5293f2b30f21d7a9d12983a1a1f4c79784ea1cbe21b3f212236c98acbcde4344743cd34534db2f64c545c64693c051e9321a46d0d7c886cfe3a2264e53f86ca489be50f468913cc3ce7a7bc3d4aa7)
(br 77
(k 7 11 0x11ec912f47c04174bf9492317f475e90f17e878892e50997c054a9d22e8da1e988a586a9c898949748da1aa19bd7a5050121f1352bdc9788dbdd0d2361931798a1b513787922a80cbc80bdd1e932be2c88a9bc8f649134250d79839c4d2725f158085721aa19bc4c6828a8637ba3e1eb1)
(br 147
(k 7 13 0x1e6cf89a0286a3a8113923a79d4480d5c10e9d3dcbe6797e9194a34205664a5391ee67a352e253013dc4e50291b3d46bd086b3e720b94359e971e68f1ee4e59ea338a9423cf313a6391f01b48f311f0f0f301a490194ac425ca38089728c8aa3dee11b8aa3d2621e1762a8f58845d132a845d3ce2972624dd1245487a3b4338a8c80a3d9ec9)
(br 70
(br 168
(k 7 11 0x4c421e9b2920264a1f251f2948a723e3a21b293887b926c723e9a32529929254747da2629c9386ca47b4b17e49864ca5624951d8084051d51c4c24e3a11ea364c5d0f679cc4bca721af722686b3e9a21b2938897c1c798cf64c5c2c97233d930f92a5c518f98090f0b997c4d9e17f0744c8990d79c3d4f39)
(k 7 9 0x3e44a5ee146f92533967c34515f28ec042568f5899e33df24947ccb602146cf9cc3c8e99219ec9879132c44ae1a8eb3df21f32d47602434f910d44e9624c874b97e5219f0d0a353c6c538cf51c3e735f))
(k 6 8 0x4254a4250d1099ec3d628f25225a94b25ee19329474bd809231929ca1b294759ea310d409013dccf5290f19f674ad9297)))))
(br 121
(br 156
(br 98
(k 6 9 0x89cf4539570d11f538a709e3ca3d571d08153843c342059f134988ea0556f926e86a2644d5635c6bd9d4e1ac8715355c4c16536bf948bf226ab08189a9df28d226c9)
(br 103
(k 6 8 0x27c8ea5c28e27271f2848a78792947457e3ea314ebf8694d3e453ca45194e6d476268d086c7d4628d1e27c25281ada8d7e27d5322d4e116a712940a7daf0b)
(br 83
(k 7 10 0x5352921b1d08fc363a44df36b094aae265fd1c7c90f27b0d8ed7c57d3e4357e8792b21f5f8fa6c2e845cf4a38e88b4a51a4251b2268b5287310d8fa1e8b5ec2c87a9610d35a941e61b1d9e87ca3546d3)
(k 7 10 0x10b3e49f9f28d18e7ca94bd11f3790e0f24350e9b6b885a3d8e42cbd08785a943ca356608146acc4690197a3c80b5d4617b4710e51a0447d0ea555a242351e4d90b23d8e10d8f8ab89a6c95a0e8f90197837976268d14f47e7aa594f47cab89c2d661ac2e63e31cd695a3c80a6da693))))
(br 132
(br 66
(k 5 8 0x1262fd626794e8d20253a6c8d8c99288f4de5a14ecf2fe530b11241c9b498f911a4fca54ed3)
(k 7 14 0x9314d4a51a69a9c378c635a1e2d8b334cce8f0a324c51b3c4a50247a9c5891753aad1a0bf5c91ea4c952985851a2447a4ca76993c8394e6b93d8d89b34e4613351d628099e8d28e9b34c89c2e5a2fca717b0133c29b672f54e479af0b9289f2fc27cd64d94e5f93f45dae5d1924994399a0e8f11e34d4e2357f4b949cc23d6216689cbc89ca497c94978d744e5b5f0d60ab38a3d63434688d404b129d3697))
(br 148
(br 168
(k 6 10 0x8fa05568f29c439462eacc5897e14658a352f071465897e47cb19382055645dae8fa5c2c4fc8f2fe970d038a368a1ae9626c6794550d478fa352e15346a9b4719e59b264f13)
(k 7 10 0x19246a149e8fa2053a4920e939843141ad9f0b21a8fa0ed342913434868cf89b14d30a76791e5fc2e9623f011af0b192b68599ac59a4ccfb0c4e4f2d113939a62158a10b2d0e29d11620e8da3ce642cc5429756246d3f0b3499464d92f2d146315365d64917434495262cc9b23d930b17e29c6b6785d1c453a158b132de4bc1d1b69))
(br 128
(k 6 10 0xbd11ec90b393c4c2174b1566bc9cf233c59a048fa168f09789b1d927ccb45e893b3cb3146d3649277c8d3838bd19e2a72d47b261725092a92813c949449274b44091f4cec2584c72ed45f31d)
(br 124
(k 6 9 0x678ab8fc3c24ecf89c945388994f5149e3e6791311f2fcbe53a275162c745f961093a8d34852363e2159e29c4908723ca5a4cf252d1b4d09b11aa7a2a158b0d)
(k 7 11 0x117559c6a205d28d4e733c863d44d35912733ca73c8539c52544af442d13b4871ac8544e35986ac48599e2048fa0e85a3cc796b240c34d8581e4fa711756231487b3c6791f0b648d321ecf0cf23d9246d7b0b9289ba364fc8f4992544c2c20556c50c785b3e3b49))))))
(br 131
(br 105
(k 7 10 0x13f51a4c438a724d395593909fc765e9394a042a242a72a394a3453853ce63a25a8ad245390d44ce49cae682a51494a41dc8738a255621c7b5792909cca5030151af42444498a8723c23cb90d72997a4d5e404bd11254d3f49ca546c9)
(br 98
(k 6 10 0xab9c842abcab44cbf94a042ae7244cbf94a3435d01b4839b5e52b110e8981969a852028f49894c4d66c9)
(br 133
(k 7 13 0x27225b492e447caf55ce682a508997e51a9493296aba48ab1128d294939cc740519c62b414c6d252c518e315a4853afd1328e72bd0bf4693913f13051a7e2a9cafd0215f1349ca46ba628086bc56920e6d794ac458823d12a35989311e23e525ea8d5ec9)
(k 7 12 0x972f6529d0bd5784eca4bd475570117e47d4655864a8cab94ac44e69a648a70c951927091465392739273431398e993518f8c91af095889caf492b251d80859c4ca895127d0135efa49844b5d92a31aeb12a2458a79cafe528d))))
(br 81
(br 156
(br 103
(k 6 11 0x10f23b130c93e6be4a6024dc949c4a786a46434d729e1e2fca789a345e845aa6d787a1a102bf89c9c44e1a17e53a3440af447b26e24348f85ed4d295f94e81ad959295570b)
(k 7 12 0x1290b347cbf2bc57cbd02bd1292bf1f42c1ae718fa171d40847d65233e4559ae85c751a35c85a3e97886c7dae8720257d1d8f88f85aad4a25e5734cafa3b1f06b2cd5e5c51f0b64a244692923c5291eab8583b8d71f69a4cad91d6992912925c7494b5d1a20287a3415e9fa1f5b40c2d7aa7))
(br 146
(k 7 12 0x4545ec2c8588d2f49d8fc241570b33c45cab4e99f41528cf09d59d2452e17095ec3c859452964bc251a2ac55ae487a135952893c7df24a47111a592057b0111a52b5c49e021a5498594b4bd1b11b85d2529a8c7446a769497a2bc34d1a8f4488fb4d2650d1f24ea8b5c93a2e8aa1285a3d9ec9)
(br 141
(k 6 9 0x6b44cfb23c948f94a53a2f616bf1095e9f30f2524dcbf29e1615e44d3e5fd244d9a6f98ac744c50d42484d35620d34e94e812348aac652d721642a2a22a8f69884a528aac5aec9)
(k 7 11 0x8fcb5290cfa292933e5b130d325dee5899f090b323da715038a042684bca51538ac467b2612d723e6789d38a2644c718ac746b9138a8b37b84a8e2d767c3c17562649095293f8e97a11e85192949f34510b0912d8fa268ed451a2c447a1c64ca44553abd4d8b335c4a65b134544b4f9b0c764f01))))
(br 141
(br 66
(k 7 9 0x2250b5346989f5fc2442eb22169f35e12b122a26e16315ae26c6bc2c98b155e24cc569b241269b8a94e58897a271569858a26af29d8af91a62457e53895b4c629137cabd265884aa269313d44da6a72c53e44c9326c226934d8fb2a71362abc89b4d9329)
(k 7 11 0xf72fc4ad265d0f72fd3e9586b254bf6ba3429d56545494983592a5fca435d8a5f94f3946c745591d4acb94988ab4d2a5fbe4699ae47d159797e7ba944990b126af35c87b4cd634cc518e939792a454c77bb2425e120bb314242ec559247d3313662c55f20ba9f3241c493974c61c4a4974e6d79486326c712527ccac63b2412f09388fa454f22fc98a2e45e536f39b5e9ab1))
(k 7 13 0x1092722e9af0b20215e93126ab85c748084bcba934d89593f1523b0169be44e61627c9992f0119e53a16d78490f4e63a27d170acd0e3f017ca34558e623b010ab80be4404f7a1c251a43c27cd7438d65fc5444957012128bbdd362fcab0d6d785827cd78aa1687212f729a6b69a944d98e579a61363d1a68d448859a71d21285a2e8d4992720284a344ac2d9ec9)))))))
(br 78
(br 138
(br 136
(k 7 12 0x1475fc8ca3ca45f8559e55559cbc32d6259cac87a3e94880ace5e31cb395d7c4ad1f032a66aacb5886584cd550747099aaa7c3c8a37c9551e533012931d5f8cb13e5597451ac4810ca3caaa991564cc7440562499569b59c9c27c4ac8d3312748eaa47a0c4c93e8ea8d7e51c55c9d334a5670b0892ad8e25e4bd1f2b12b20e5f071331f61929294ab14515f2f328a29ccaf3ca6566d3)
(br 101
(k 7 13 0x2f44be520757dca68eb1129113415e94942433cbfa3ca5629b099529291254bc9727e8e49a64a559941524a0a6427e461d44ca7e8f29588265164193344d3e25c7927d67470a34c89ba0a9494879b089f1545f93e634cc8d7b271474c89952894cbd0f1fc16479b0a7d7ad3)
(br 131
(k 7 11 0x34d0b051cd78587128da6bd3c8c508b1dda615ed338af5122fc3cc044bc53c4d670f0bf3f858d1d570b12f599061e60244d214be1ed34cd044ad37586922cc59d0490a82c529228ea5cbe42d34cc749b8b38b8d3958b12a6bf16657b4c2ae5e5fb141aec59795195df5024ac6b95ec52ccb1498908b3898995fb145e9661ec85264266425d57b4e8f29)
(br 141
(k 6 8 0x26417e5e9e5462fd331d1ee5252b35d622f4c58984cd1c51891c2cc54cd257f290af2f65e314524f2bd89949514c351820c8f63c9c9b588c327c4ee3a4fa8c22e8e62a657ef9)
(k 7 10 0xa542489ca46b867a04a55f85d2956621e80975235ebe40f991c05135f87cd3d1329e5046f89955662fc5faac7ca521235b44d01a0acd8a23c8306f8986f41acda6990c32cd120aab342c8f966d34c834d32b335e520a35f94717e5523c4f94aa359c9c6188f09f93a8d66d37c90b07959b4c1277cd06021669987a8d7b25)))))
(br 132
(br 66
(br 83
(k 5 7 0x20652c30f35fa6c27c86bcd7e43c1d87f8bbcd86444f341d67350f35f8f344489b55670b)
(k 7 13 0x444a51aa52a6c59c2c23d86445675f84fc45668d0144aeb12949f3885f966a54d8af2cc658a243cadd1d013cac4c610f47b0c1d93e4bcc6bf24a94a2eb346cd433c4fafc18e6ac33e4ba1ae30ccb2fcd71d96641c3fb2d3e55465a7d0f404c735588b91e641b0c27cf3948f3888471474b9aafc446aa2fca341d3e4bd07879ae42de6b3469941fc8d618cf1e6f91d4a5235727b))
(br 75
(br 106
(k 5 8 0xf32bc3ecd79aa8647d36b106347cf226d62b31f6598511ae793f89aa46514d8ab29cd72cd1abd)
(k 7 12 0xbd4a48f1f25291a4853d5ebcccb1f2528cb5e86b9ec59a3d1a2f4b323c5eb2d362cc6b9ec13ebd3fb2c30cea528b346a3e6b250c33a8b9468af089a5ef35ca345794e819a85cbcdf218e6b528d725230e6b0720e31e866bbcd627125e4bd1f18e8daf8639867116261a3c52b2c63881295867b0f36398659a36863cccb0ea46a3c41cb37991f570e230cb3479966511ea708f6188d5c9ee6b11))
(br 57
(br 106
(k 6 8 0xd710b6ba0c6ba3c799496ba6c879334a5e6cb09b8f9f6658fb28f1f5588d1e5aebd25227cd79985ed0e3e51c96c3c58b5e16b3)
(br 136
(k 6 9 0x55d4f50c7b99e85cfc3dd1c5c899a86712357e235669f1962ac6594f356187bcd50b59c3c11ecf5c90711f43618cf2373d2972928612b679accd7ef3)
(br 146
(k 7 9 0x284599d459a34598b3408b911e6bafcb346cd4619661563fb0c3ce861dc9f47afc55ace6aa528e48cb36b8a3a6aa1afde6f90ab2fe8629cbf5089b19e4fc2dae1e4a1136599068d5190f0a29b1fd96bd)
(k 7 10 0xbf2f5070206528d5f97af317e6b90f35d462c45fca45fcd60e1fcc3242bd3e5297989b11b9a8f3949fd965d14e4d57e08f61ae43cd079aafd1a1135fbcdf20f3618f35f9fc5faad4a2fcd7067cd61e80b2c45e6a94c1c1fccf8691e6b92d4f5f209fab8cb6f94bcd6271))))
(br 48
(br 106
(k 6 11 0x2bc2aa634199e6b84198d5e5e9673514e14e6b23ca359a34679ae50c41d54d7578d75e858dc494a5b5b35d670b)
(br 136
(k 6 11 0x2fc5fa345793d618b14d847b0c4a533495e6bf2cd1b4317e4687db3caf106c313e79afc79aceae2bcf630cb353cd42bd8e27c51e4af35f84fa9694bcd670b)
(k 7 10 0xf317e8d25ea510f27cd78d99624c4fd5de6b117e4da863ce161e72d08f1e74b5fa365211ad746c94bcdf21964f5e69b42d7b61216948bf2cdf213e6794ab914679841bce862351e6bafc11abf4788d51ace6a2fcb31468d0cf7994365a6c678d74f97e51c2d7b25)))
(k 6 10 0x18729047d1ec32ce1f1111318d56498b159c1c5387f216999dd562674329d865f966f312324e5243c43d627117a59c966a1670f88b2cab95e2aca728e6ba6d7a2174f32d66d5)))))
(br 144
(br 76
(br 147
(k 7 11 0xcb226f321f2f12523e67bce2647c3cd2f599974787d0424cfe979e7290b3809f62cde61fd971d1ae55966658ab89b544199634c27cca27d1acb5c85050645d1d1d5f84ba8e7521e3ab4c8d23b2f5982f93eb32fd5711)
(br 75
(k 6 9 0x578cb5c89194b2b618cb11ec3222b32ad1a44461a94ff430b3878b380a3624ca583853c3daac524648e262ccb924ca58392f25f293dc2e5e63ac7e22d3)
(k 7 12 0x51459aac59c4444586599ae27c7713eb35594744447b3cb92f447906c32acff43156878ab8d8b305f6ba1eab83b142f5e61bcab236659fe2623f4147529838bd5051d878c32cc59aae22d30bf21e826a851afc8893e37acc5c94e598832ce235f4686aa9d8a85)))
(br 92
(br 136
(k 7 12 0x30caa86333e5679a4c3f9293cccf93a7c43d1e4197d4b82eb3cfe0e64b9e5361948b88367d066a17d0f93ac433e5e43ccf3fa944d9a61fc2fccf3ca6cd3399410cf4d9e50a23cf30a547b4cbf2cc4d91ecf939d45992f4d85f2aaa2a7a14e8519c7ba39d6be15fa5cac9f1475f9d65227c32def0f8b8a3a3f550bf9487325d278fd15e68d)
(br 88
(k 6 8 0x10f11e42a5243e6b1b21e1c487c9eea44d0143ec25052b42b2c519261d4e64ad012a2a0d1d35319471cc1c4f90743d1e4b94193867a0ca09e53612691ca51af3)
(k 7 11 0xf31868510f27701ac88d91346cfe97b2c8685fc4e8a97bcc2e97f0794a343cd363cda619e87c9507a0917117acc6d073f88084db3e1f5921f4197a94949019791f4064a28c6998469a5e0e03d4d8a325da638d6434c71398b39392f417984d88d1fce64bd6493aea43e4b4107f27ce233c9f2967f2eca596bd)))
(br 148
(br 136
(k 6 11 0xb30a7a38ea32c754f8a726c55d0de76f22632cb32bc67996579675f34e5644d4334de74b0ea4ad624483891eb1186559668d2ca5c32e8e17e59994d34f8b12cde727)
(k 7 11 0x46c042f5464b90a216271b0395f9661c48929648d479392e495e8834043fa5e5958b2c619662157e2ac2e90ab32fd1a246710e69397489a1a2272726d2633cbf9192562f308d388589c45d3988d4288d092bd13524ac52f0703aa3479a86a1b78f31e743a5859bce4e2cc5595e235676f26a49a5e0ed5))
(br 68
(k 7 12 0x69b0c3ba4eab1250a325eb32f598f328d5625eb30e252cf651aae228d22243e768b9e66198a30cfe0c242b0c35a76185278b9e642ace5e20e79acdae28c7355a941a677559663092e0b333c94a0855d2c559ceb2710a7a590f93975e643ccf27c951664bcbc359fd96bd)
(br 60
(br 172
(k 7 13 0xb330c4cce6ab21e2fcb32ae0214b55c1e3a21e8baccab88a3426c839e632d073cede71444e621e80b2c45cab38c1cf321e79c46961e6714452e1668d2033542ac41e673418fe20c83996434d779d2c4ac53c3d96799cce23cd0714b25e3f0f92af4226836787f659ae4d8c5226cf578731ae97559332271f315661cd4b2961fd2f0f2964d4c54bc1d7ad5)
(k 7 11 0xb31fcab0f341e6a0718fa1af312f07a0af4147939fd9644d657983fd053583ac46b83fac59659862aaca3acc50e6ab1898bd0bd9aac455b160ed52660b14b9fc99aae8223f0f17e67a3ef39aa8f1111d1670f32d075e91b0ff0710f1eacacb588a3d0c39b152714758c1daa2c457986cf2ac4b9fc878cfa58b3166b14ba6cd314743d6251cab59c9e2349))
(k 0 0 0x0))))))
(br 150
(br 124
(k 7 10 0x35c67c3c2fcb39390b011278b823602b387a646196655a4e8bc94638a361851df68fa7d0f4ad625fc6c1468f10f435a6a76188319e63a3cd726d6247c8fc349eaa24d93d93c5c8fc3d6647c4cc357ef3)
(br 148
(br 106
(k 5 6 0x11311363aac4f9e66bac444e964babc2c60e85a26b3)
(br 76
(k 6 8 0x3f93e79c3479c5c48a5e43462c4d0b79d2c8392386a2e970a328ecb5c8cf35ccb588f325e9351d6648d7f27)
(k 7 11 0x10149d1b41c435275f89f59b2c31cc5559134350b5f8970bab0c9d66f32022fcb379a1429cbf2cde64348e9e7170bf13658bf166a3166f311348d475c89797566cb938714b82facc5fae50a8d127659271969f5c8f323651d01659e7272e83f88185bcc4d471839e69714640596175e727248a390732e021270b799250ab1)))
(br 128
(k 6 10 0x26a8e87126d0b197274d5627914952a242833b5289ac1c93a6acb58ae4858f2398629e52e12f5c974a59380ef49978c53ca5c5fc9e3a99)
(br 164
(k 7 11 0x10f1471d21e8ba1642e4a21717196cf5ca9412b35e2e8f8d81ccfe5d22ea39c50b8391716193c3d96b118a2acd7858b1a57130f73152e93c3c69c1c6ba0f0ba08cf42e3a99093a7cd75895b598579ac629cc4fc9e262ce0e31c55b143c906b30af3c96259b5e16d5)
(br 92
(k 6 8 0x22ecb28e95c1c65a5f0f11744c174ff0f65851ce2730e2972168583ac429483d1cfe44d0f6991343e4e41e1699)
(k 7 11 0x8598b0717e31566f332c1fc7142e0e51c93c3d961fc4ba6d270ba42c2de6b119e6b99644d3621e8525d5e5589711f89a6cc559b542ad4641c63b2c6198f2552862aac4d98ab36aa244b881295473f8d529c7b879aae267311d43cd78390f6aa5d8a47c42c3c47cf75998b1369859bccd716673858f72271f22692c2e4e99))))))
(br 168
(br 106
(k 5 7 0xb321e859e4a08551754220eaf1f642daebd20e87a16b33cc742bcb32c60e1674b2c61729)
(br 146
(k 7 10 0x40cd45191b1d030d471f878f385af4468598c32f226c7528859e51332d7a890559954a5e828d031d10f85af4f34909390f8b99f415282ce4e4b861c3d461463cc3d1365d057ab911a4b86b9e74b8591d1967352c798b365a5e2729)
(br 101
(k 6 10 0x4d4a0a6b130b995c3444c744765e2fc9783849d3e5884ba4e9f5c8811274fd1d7efb25eb38994b093206eaad8a38cab13fc9e1b29)
(br 121
(k 7 10 0x1e495d2d7a2e562710bd44c742ce262e66a2263b011662fc5fa1c314b98fc3c5c97e5998b139a91b296162714bcac0e2a79a83f97471398714bc7e1a1241cd7e7117e5997453892388bf2ccba7924e398bd2fce227697accba8d8ebe4409622265fa1a812fa86ac49208d5c9571328c39a96bf2168989783a1ab1388b12fc5f9672f07f5f956730bf2ce16898b386d2c2c61689c9cbb29)
(k 7 10 0xa5a4e6bca51d44c89a3b0f2268e859c764f0111d7c92f08346afcb19487ccd45ea171d2aa8e8a1d546197f1d35ce62fe4f2951c6c958589c42cd121fc8d5cc066a0ab524ba791661c586898e8234e22e94735d627311a408c335c7158a5e5307)))))
(br 136
(br 147
(k 7 12 0x3cb544191e43cf34d91320c8f63832ca446a64869e596b109b3a9aa469a6a49690e42c4be4994846a668523c4291eb128df20f29f3cd0f0f2750ea44cf739b4c4f96913e792fa3532b30b11d42fa34b2293013c9f227c7510d2ccbe8d4cafc17e65966651e5621953219659a4ccf16632c80a3d2632d3e51d9e793a8899acf718e1bc8f59ac418d061cccb4fafc3aa0245e1e799e51ab9)
(br 105
(k 6 8 0x47d13226af20e8f90f59d1f4fd4ec325243cf24a53e55894a5eaf1cd32b30479e4ea594754c9133026b08523cea47d4b799e51ab9)
(br 154
(k 6 8 0x79a1e1eca78f90f40692791692c8b124ca497be4404ca3a8a223f47404f34691733c8d0f328ecf399d4f2b9)
(br 161
(k 7 10 0x1e52e99072ab86327cf213e8f20ccab10cf1ed5e559d4679561e55ed52d2508722e4f6252b112e753292f172973c9fc5c9566a92928562404f33ca6c3092e9f8721670143cf33c8bf2cd322fdf22cc6198e59ac4c09ac4f91f4cde6bf10faf87b799e5728d)
(k 6 8 0x12f4a465956c725e9492939acc4065e94afc598f744d2fc0883252999cd7e4bcf2b922e2ce1e2e4a3afe4645e5221432e2651cf759a5e5e2e480cbc8bca6be9b)))))
(br 148
(k 7 11 0x3cd25264959ae29f27315e63dc2ce566bcbdf7170d53ccde162f3918d52572515f4ba4f1b26aa18559c499628b12e4b393bced2264d532c6592e18aaf2cd0b2b05fac597011625f9350df2725d66f32485891acb17e46962f30ea19679acd1a851e725035acd1ad530c4c8985eb54c20b36a92c2658a265a69a9bc629a6930c2814282bd32870c58bcbc9aac442972248699bc934cc4d2f07)
(k 7 11 0x41cd70b37bc3cd511f21e8faf5a63548faf64f410d38f838af5962c438af5e641cbd5c92b12ebd17af34cc34107162cb3ce268f9e446ae66b0105397ec54cc5c9662158b131662fc9f21e6b01053b14b1162cf958bf17ec591c35e609b98657936b1132bfa3c363619f1726667c4e4af9))))))))
(br 72
(br 138
(br 98
(k 6 8 0x54d293e87ba057ab3042b24bd578509eca52f45254a995fc6c5294e2f447b255e324a9a5286a656707)
(br 94
(k 7 9 0x15e6797e64897a46f7252192579bb3d461ccc965a6c5f96625e5fbdc97b3d4614a52c9b649cd97271363259e5991b5f83faac55abc5594a40992bf8384d9669babc8d91b494ae49502bf0815fa260ae9b9bb3d470b)
(br 100
(k 6 10 0x8509f54c2a72d92a5e9567a8c1cc833f8c746e16a5051a275f25220d13af975361af1b31c41a3c2fc8fa9aba8585abc42a4a6582ec952f4d92512942c1e16b3)
(k 7 11 0x1075fcb42ad7e59996750bf32d2b1d0bf51996f909193e9b28e93907859f57e0c6f725e93042d051d4090d2ae8e49c2c4bd022fcaba39269b59a64264f95f8849f24cafcfe08f9293911e57d060eb30c754d0d9c91b8488ecb4b321b3915659a1b414cafe16a5))))
(br 150
(br 98
(k 7 10 0x41c4ec499cbcc4e52741a644a60e4a5132fde62fd1341c8ea531b4c90b41c930d74cc8443c4f79c4cf76aa9c8390752889a144091f07649491ee878b8bde1621c35b3e273910b41d2643a272925e7b83d89b25aaaf25211ea511ec979864d4c4e52644d93291265289394c3532b3)
(br 92
(br 106
(k 6 9 0x934dbdc22f517b9134e55185852e175194abc11f27975124a49ac4d4e2345d49aac0bb4b3dd364d494a6e1247c55d0e1e3de1627c894a626cf)
(k 7 11 0xcf1f28b8f74bca39499e81091d360248c6997652990a3499322fca38599e7b935949412168995e51967292eb24678679765233df213e51c2c3793ef7196cf64a5432d924c8bf7c867b2ea232c85a46991965fbe6021671723e8997f1b1265397f071ee27d2667b2e528d))
(br 89
(k 6 8 0xa3ca440c044a5a646a9c2be164da4c20e89ca5263cc898589492946a8c44e5247b2deec9156204c97987ca9c868c965bdc55c051a29c4c9130b10e4cbdda6a5)
(br 95
(k 7 10 0x67c7449c8540ca447d9ef90fe46923206162468d22648e174b247270a74d8fe2061685948a715c9caac94a1602990852261848585a8dee44ca9a5247c2d9ec92121f3358f87cbcea2424997b99e18ef30f3266931b1e69ca1264984799419c99351858a990ba0ce485a6b0927254e4e991e628cf38fbe602a5)
(k 6 10 0xa509b20d9e44b5423d4a6a83ec4c44a96146839acd589c2c4d894a6d46cf2366a863a1430b550650c38c3c41a870b47bdd92af)))))
(br 132
(br 94
(k 7 10 0x29627e262ad7e2360205d4dae59ef31024948fa469786491a6d30ce5ee26e8301ad1b3994afc1cc974e65215c739ba6d9ea309b1e41acb394b25ee1720e73164a6d9ecb19e2bdee33c679fc5595f0b3c89aaac44d3e26c8351b3d1ad5)
(br 70
(k 7 10 0x63825e5ed567844daacf4f90722686bccd5538f312144d9e13d26d555ae425eb92065247d0125e40ca60e252f729d46b314e29c2526d92b3c7ba525592967ce5464044349ea70e628652137675cb3de621a8dd345ccd5011662e4a1a6ca50abf)
(k 6 9 0x3241e67f5f8cf64a943e5723dd928519e42d926a87bb542861669a943dda6c9a69b433df22bdaa2bc79996b3649f407a854983d6a8a53563e32c5cb55ef0d)))
(br 144
(br 94
(k 7 12 0x196f73147b98b1b09b5788098a995984d652f733d465716611b4e57ef733d4633de616652bdc4a546cf659cc389e626a4a5a646c1cf380aac5583fa6451a0e65ca6024bc7f06b37a8c4d8decb7b92f3cc79a6a11d36cb67ae465835d1320cf2af6288315ed7146cb1421423c9fd3e1ad4657c4d9ed5)
(k 7 11 0xc5499e70d0a1bde1a14f0d6283f8ca62c36529921aa503cd421cc5751afc79a0e97acc49932ab23644d0d7987f6589383ae6528d0ab29d135c83694ec5ae894b1c1fcab2be525448d539eeb91139489953b161ad51661292ad1ab320ebf538559a52917e2348f2ad6699808af1e63ce26bf6784694b0709346d4e59a649483d53b558b1d))
(br 94
(br 123
(k 6 10 0x4d54f4dd251ab0f2828d9aa15e5196650dc4579427f94c4c4d9a63fa5e1ccb94692f51997011136a86126b29519970d)
(br 128
(k 6 9 0x1cc5f8bf59826d9e995786b5191a81166659a6578af9788fa6caf5f92f51ae4899355f9130ce89a3ebf79946ab)
(k 7 11 0x435071ab131a61e4813555e4356646c8b2cc47de70d5f8bf21ab31026aabe26c50a36a8a31726a9465513e35546790796aabe26cf040973073555e5987f21d560c92ba6c9ba0d462ccab045b55567f1569f0b94f946cf0b9839463c992af898559722aca622e2641967071025c82e49e7555bcc54c8b40a8d7f0b)))
(br 134
(k 7 10 0x46afc9ac4c196b311ab92be26930a7147135989923489b55720fef311aa35fc7c29d665c8b951857b5479932b31aab98989923a9aa528d07f2ade6750833fa957f0b11a5043291b294c8cb2647f5284ad295cabdaaf72267b889bccada267ba65662944adee5c4a9ca626d5578a129c79a942e3475986552a657ec5)
(br 142
(k 7 12 0x42ccf6ac4c1aac70616ac4ca385814aa189b559eaf1134988d5389923c2ad331328e16b31074689f67864b3c204a1ab71b4dcc79fa346787731cfe55a94284f6599561e9d616bf1666aa0e41cb39780ad8f4f2cf6aabcb38985094af31e7130a73991659c1d7ec5)
(k 7 11 0x9a9363f9a71342d012945c956529f242d926a889a6c529aa44d92c50b34c94a6ac2e9a6d18a518af2ae2642d7e3e489b545f90144d0b5998a99031652b32be26c9a69f442cc56a82fd730146e6a7c846d7f071355fc2c2857e5596959c4e5214694afcb32acb90571cd7e559728dc1c8fa52519ee2469926b295fc2c2acb98088b13c7f14654d42bf11f3eceab914697acca9a6aab94c4e9a8d))))))))
(br 66
(br 150
(br 88
(br 81
(br 133
(k 5 6 0x10f0d650d1ec911e4dd0614ef326e836ab3c23d924a48f8088f79847bcd0f325aab3)
(k 7 12 0x10f265094a447e1e799aef911f47b249188dbe53e19465a3e67be4b497341879ae1f2a548e024a4839678988f1c61f4164d0c84a2627cbca130f282c97b853c3c7cb5c89a0ec98f8599969f2aec99491343c23d0e3188f67cbc3250e50d3b56d5752cc70780cd4648f335c679965cc3c32e1e47e26c9a0823cc9a98cb5cd0497cd60227d013cc47966c9948ada3eb335df327))
(br 99
(k 6 11 0x316b2949f283242ac94347d133ee5250df29f21647d13949f2c9106808939e4f94fb2c09649c35134190d113134f847c2d92d524e80894b161a19294d0cc5898a1a3cb32fe16f3)
(k 7 12 0x3f98a836a86b35c8f435e6cf1f621ea72868f3ee364a4c921a434c931cd464a3417c8f64b160e10fa1a3d0d79b0c6a8f33548f91799913404b94360f3531886c1c83a1a3261ed56281bd7247a1b073cd1ab3086d05474a464a8e808c994cd4325863ed26c51294190d45c2c49ae60e1930b26b211164f90744d93293e636314c91723258a85a4c6787119263a188b858934a4c962a0daaaf)))
(br 92
(br 128
(k 6 11 0x930f919628e5e83cd4c667a0453849acd2e8d11a32d361270757842d0683cec83ca49a90744d1f69d3546c927667a9446847cf94a4bb2742d462174d578a69242ea52a6ce5a699)
(br 100
(k 7 11 0x11741d1316626ac35190f14707698c734d271f2362cda612947894c1cfed3252bf51831912a320e89a4c3fa655f0b15e264d3878a32ce1642c879aa51cf40ee9934e1e85a2682146d38490b1a70994bdc4b95ecf)
(k 7 10 0x49ca4f733c6aa0e5384c9ab417b90d1aa65c4d9f2b1aa3e67a34d1733ca0a64f93551224c4994e8d085a4d5e9db5428e1a4e4d32ea6652830a57b93d538529aaf78b8282d37ba16894c852b2cd52bd9f0f)))
(br 82
(k 7 12 0xf7405430831ee8f649fc41c6aa0cd723d930b11e63b4c808d26b84567264a02c74d8c7468c70c74367221e12f710786a9da6b3286538c97b8c94681dc8f20ca78d91f79cd4678837bd0cfe1ad1529cf769b0c2050979a2a1159d93339236c97b95342d09435156793b54c84a060242d5e40485a2a80b258ebf)
(br 87
(k 6 9 0x425293e4d5089a4e36c910740592202bf09cdb62a80b25364a4d535c6bafc41e5226c3fafcd78d9aac985844c2c649f31540459ca5a699)
(k 7 11 0x19f2922a2060233c7f94a641a485a3f01133153f88ac6dee2468fa53090954091f0b44c54d371567b24252f34053208f1f31f79cd4948f37c932d361939355291066b88d69a658aa708f32dee31d2624c449548094e8d26c378a740929355930b037c04a74086f14e810d6c994b4d322723ce528d324236521ce9a64a6441c41c344c9930f4bb558ab3)))))
(br 132
(br 105
(k 7 10 0x42d014f444e16a108322a8f528839d50f27a94bcd4ec3094c451a408751297ba35921ee8f4354ab3079a0475538f30f73aca48fc443a9e6f94983fa3f3d0f54a0f3809ee9b20244cf71e4ea0d73d79a9d1a1368d12347d1380894a8cb37bd345193626cb228caf26cd61470b252f7479678f8f759cf592b9)
(br 87
(k 7 13 0x192f727a4a61ab104fd3592284f67f0cf10651ac4fa20e51e36b18687b0fa86994fe19eb915535cba46e1a0c943e868f2fc86c1cd7abac4c7350790f2cf5c83aa52b96a8cf455929b1296489aa04a53264a2868f14358993290ea9e992b9888aacf4bf27a5f9aeb116256c58906d79eb26361635d535ab0b)
(br 81
(k 7 14 0x1266a94ab914e1727f4184f9ae33d073586ac45c90d1742ab5b4fa1e6ba03351e6419670b5899413d2ec44d55c8534cf80cd441c2d62791026190b58a849490133d360fe67a6c4796723694cfd7f0b17e5987158897a3e571fd724d9e87f17e59c2cdac911329c649344f9ae798f733d933d27e64ca49b9375152964c057e0d6f729d6640433d4e59bcc47966c920c80a3e47d1b9eb5d628d)
(k 6 11 0x11a7ba9479a361f68399ea19c48da0ea19fe1a0f361a9d1ab1162658cb4366a32464a04a54d879a9c79ac46a8b3c4de6cf46ae4869361263cd4eb92662e50d8390da1ac51ab3))))
(br 138
(br 100
(k 7 11 0x2c446d467f2366396657a6c8d91ec507bca450b1d663155ed304dc6c8da8d7e5995e4e44955e2bda68f08b272f734d4623d5f37216698d342d5f1b0bf2bcb38591b2cc44616af4d8b3222af69b1cbb3d11e23652a16a35f8f71470b31431e229488f31d29a6b4d6622245e373d141978c718f2f46e7a264a11869ad329a8db155e6d)
(k 7 11 0x61902a117e5790b34cb32fcc350c44578b330d42126af62be41aca757827d470b10d9190288a6d7e3dc5525286c2c86a6c14e5d94902d3598a712fa6a1ab362a6428463932bf4d863d045f96686ce61611e63a1a4cd0431e7a2ccc7a6a1b3913986887b0cb332e7af969a942ccd75198e1f622113948837cb1e361167b98f4113ea3a1b29659410fa9ec444353f298582be530712b9481755e837cc6d8ab1))
(br 144
(br 70
(k 6 9 0x53b0cb11291ef11868acac51e6aacc679597b853c467a3de520f3b1cd60221e79b0c79acd62b913d4a5015f8a759841a6562a30c55994a58857cf788cf4419119591179ac572c7)
(br 134
(k 7 13 0x834f83dcd252b3cc34b90f27d4612f2957ac45f82fe52af4c82be52995c861bdccf5288f28e831428fa8e8908388a8e992e44b94657ca5627f1964a5aa2cc959aeb11ee958f2b988c9c888b36a89319ed55c83dcf2af4c94152a6c41d624c8c72cc4ca9c1e68294abc57b5daac5)
(k 7 10 0x2946184c8eaf715ecf5cc445c98ad50893dd4a6a911588d5315327d1e631d1b2e45cd054a44d0143cf3135316531b5888b162a11412847958b1c2c8b13c8755c82ca858aaf0d75898a0ff415cc3daa2844d8893fa9494ac49a83d3f8930f2cf4dae6233d)))
(br 134
(br 98
(k 5 7 0x799e51a52d133dd32b31ee8988d69a9c8d92b20c40c4daaaf)
(br 92
(k 6 9 0x2944994af721634c7f8fa52a30d38f87f34e53411021a64a55e933a81d616af6a8f41ee85abccf3a8cf40867a16af6a9e443e265f8d5445ee3a8d50a7798eb119e8f713653b4e528d)
(k 7 10 0x222f7256cf42c6aca422294a9da6c30899d61611a3ac45ee42c4ad1f88b4d4eb303fc4ca71d6222347533ca71027f94afc4443fca57e1d48914e49ca446bdc539130b59888bdd2907f94c2d5e991a630cbf14e59b4e3e28cbf2bd9e23e89acc3f9aebf858a117e8d16657d6c5f91b619fdeea5)))
(br 158
(br 136
(k 7 11 0x498c730acc4d91b859a62fcc73e51a2347f26d0b23663b4d92a508dd6da65f8d342d5e2fc85abe260c767abcb34185fc2c94986d353a8419e7f34d4a2bcd33a89592b1ee5e9b146579fc6192f49b4cba2ce5d14e2bd36753c87f42c27f0b33cba9b11f519365989b2eb4d9218e21e6b1d5a69b1263aacc0fe7569a9d1ab9)
(k 6 11 0x1a657a4ceab911342d728d10217f2320616a116662972d518af921e33e160b987a1759809f2a519e5f966579a61aaaf628f733cc5878d31466995f251660d73f57ca616c9))
(br 166
(k 7 11 0x236991137b99ec91921ee5f46ae418629d7f1b1eec7888a52e616610b90d35ca9c5cb3c5995e6388fb4d72f7888b32fc3cae616750f7598bf22669a16af22234e2685acd322cc3fafccf0af859a6a750885bdc222f714f136990b0f4c9579d57329047da6b34c8499d44d91347cfea50af858b369a6423ef723e59c4da68d5cc044050b133135990b41c469ab1311b1b53835626c91755ec5)
(k 7 11 0x17263a167b99e1eeb32fcea44c444bca32fe0e3dcbf8582f93e5fa5eb32be272917e23d295987bb4d7301064bdd665c8a72e4679117ba9440622af3f83dd661eecf5cc443dcea4cc053644c5298e6aacc52afc2bd465fb2616628f93545797ec911b2e9aa990c244a94fb5d))))))))
(br 132
(br 105
(br 94
(k 6 10 0x3fc550113e27e02f315e8f8c90f33909f92a72617b90109dc04c98fa5ca5aba46d1fa68f79290b3dd1f9c98412b1b23e83a0593153fa8c27c40a8e021e50125f0f12e51b25eecb)
(k 7 12 0x3241433d19679cb6521e6c32e5f228d9295025d1e3cd46a7618f7192a359823d567f0e66d101478a779879a6d920eaab29e227909ac1e0241ca779a5d728d0b930cb38392f21cf71670f27c439eec9478b311e5cb254645464a1ef765899b0d0b798a111659a0c858b37bc3c5ca16f3023e5e9bc569a42cf718f159682cdef2f47c41937479971b9eb24daa5))
(br 81
(br 70
(br 54
(k 7 11 0x42c5e9ae64b3c5350b9bc0485a526ba0214ef340586598a714ef324b015e88f14d809fc931295fb3d934b10d4fe5240486bdccf528678cf4051ea56187ba95661297b9374a59ebf2cd921ac564c95f9067f1063252335b3c12eb291a9d7b3908f29d86246a75e9013256697)
(br 42
(k 6 11 0xbd2c44d529538bf2ce1629cbf67bcc58b5c2f60f010fe24abf6791158b24619663dccf649013dc4d91348d06cf29d7b391925886b26ca75e8a72c47bb256697)
(k 7 12 0x2becf24a2be85bccd73269632672bf27242e4a6aacc83853c3ebec30a7618cf29d7a20343598cf41c3ccd75390f47d1367d7e960f764afcb31ee53d5f67af673451923265a19f450b385bccd7404479aa42ccf39b269633cb314ebd9c8b38c98b94eb12cc3596653af52e79)))
(br 94
(k 7 11 0xf31e6554091f1b54a7f0aa29495204c29cc2c3f8cf41886b3c97ab27f42e1e136cf42de6a11397b99e1aa7993e3ce6a974549ace4fe52d1513540ce6167910226e40c2dee1024dd070b1394954526a32e629ba8a47e725540a6d9e23e6d0f2950554d91b2731f27697c55255f92965a04255255fa84fec9)
(k 7 10 0x53542328652a873454f2b125a42cda1fc5d1b5124344492d3c97442caa3c9f562d517e24d5647c9ac042025d53bcd866a85d1b43989b98e2abf64a542bb0b434ca137150fe23647c54bb3d648f710f4329a9d8f74066a7f0bfafa6c57847598f35fc2e5a42c50cfe4d85c9ad1b85d5440686564d585cb47b88f46c4e51b61c7c80a3f433f89bd751b85b24daa5)))
(br 75
(br 70
(k 7 10 0xab0614356253b0c558c3539ec2acb38084da0e6b9c5621acbd2c458b5d9e0f2bd2e4869ae7153bcc2554e5587f1568933c79a9d723cc6110135cf33cd341e71755c45621930129cf7222b159a3c35cab1e6a75e84f9e6cf5c89329d66d5)
(k 7 10 0x25ab115e58a54799aabd0d7588a72c52a528fa2bcb90c37ba9418ed5968c72aca586ac6867110232cea5587b92a2551ec35283692ad50c950cdaa55c8d508324cf350dab0d588a719e538a3ac5aed50799a93ecb5e9fc6a83ccd747e5ad53252a18e6d528b133c4a992cb3557a9b))
(br 87
(k 7 12 0x2fca73fa9406b99a86bd3f89509330d0d30a94e3070f742c26b2d409630135d2a30c7b9b48aae6a5845cdb5157e6643cc9a9901a19fc0c9a1c44db0b52a3c5c90b5292a14a4ac2c9e2544dac45ece4f21f4bd2545894a4a8b1a19c4498f65389f1ae955e85cc3441af6a213e5eac6867f06ba4d6223cb35288343cd74ac2cc2d5)
(k 7 11 0x136b909b36a944a96627d39255724543251b115891b5243f91b33126678ea42d92809b54a8f0679e51a5990117f0b558cf1665fc2d4217f0b19e2cc24a7b3fafe166d5288688d8892fa690bae9842351e50e164a52d899cd62f309aa7c79a55621ee5fa6d4acb21667847ce68924d2a216a55991f0459c47f86824cfa4a8a39f5067fae98444d4347ce232cf350cfe2cc8f859cd62d5)))))
(br 138
(br 60
(k 7 12 0x2ae2641be410633d3ebf5189342d5e2cda69909f4c91e85844596809af2742d46b107cb4d861494cc748ec4433d46f95f8cf64a547c99235cc9588a6ac4c983897accab0de559f41666720cc9a68a59dcb32ae3ad34cb142a6ab38897628a12ada62cc41992c5166af15e4f966d34c8d365883a4a978a71bd23206827cc3c8dc745387f699538590bb5a473904a9fe3633c3b92a7f40b2546bd)
(br 54
(br 76
(k 7 10 0x2cc5f95528487a02b30a580afe4e2cc48ca59cafe1614abf2cc4e51b5fc2d92a309351d11af91d43cc91132fc8b17e64d4cfe55ce616af04aa3d1f0a590c1c3aa9d86444a55991b21e80d04a15e88f07732c6b51af4af28a97acd92d3)
(br 81
(k 6 8 0x1294e46917ef90c37ca54679662fc9b42e721a6c32fdf2a528213739408939a6f91234d88185ce542bd0bf41ccb08f5788f34d87370ff1b5291b0e6a10d6418e29ca057ac9)
(k 7 11 0x9b63a94294c96285e9930b1565e9122f65264b155e294bd0975296657b25a7071ae7c8af6485fbe4c95085595f2915ef93252a18a5786199c5963ce434d86475016397ef90714dd5e54d11698d3638979eeaf2fe36c952a3c5e89b34d4acb)))
(br 81
(k 6 9 0x49df2b10f95f8f934d869529226c5fc2c6188159b4e722725f9fc5997e9b34df2494658e25d27261cdc2fe760e28f1ae4d9fe2f1b64a94254811e87323b294e54246ca1069c7cb39ca0592bd)
(k 7 10 0x17e34d8ea5044992c50c9329133dc2d5e25464a942852ebd69c1c7c95e14d4adf2b115ec96285f95e58ca469be52a192c518ac324a30e36c71865358a2ce16af29247672888954bdf224a3897592d352a3c2f4b14a94a2c4a593852af5a6cb))))
(br 144
(br 54
(br 105
(k 6 9 0xf341e528d0a73dcc5ac887a0e92d0572a5028d72f787a0e196891468d80af48e85cc7d29838bd3de1e4741ac7f5caf60299186252b34c8692654a25cf71367b89753a357311)
(br 87
(k 5 8 0x14a4c97af714a1acd74cb3c5ea226a9fc5e8d54ba6c2f4a5839aac5)
(k 7 11 0x8d2ac868993f86946a9414e88a3532b30ab7991b6592946d320f346a9daabd0cb2657a33daa203590ce8095179ca4798ce7b94f114684da9cf712d4d8fe46b3d4ab90bd2960e6ab142027f528f723acf4052911ea74687ba02991eea55984e52394a34679ee48e5280a64265ee475131419cc359ea55f8993541fdeea55c91d3cd0727b0f08d1967f26e1ef7106285e63561ecf14a4a4654c89946c057aa3)))
(br 94
(k 7 11 0xc50cf4ab549909abce3e1ab0f3cc2ce1e79c7d6208d16735398d51ec3c0ff434d61f397b81ade69cc4cd511d93a730d67a8c598f35593e2658a28ccb7bb4c518a72c486b3de61fd9611aa710f65bde4a3dc37b3d1b2c48db153218c7f196f71ae20e1acf10f41b15aa97)
(br 106
(k 6 10 0x12750b3caf132b31ee11a5661a9767ae41467352d278983f8b993a8c978794b25e5a25c51e964b9fc4ba6d2786ac44b50d6b98e26c830a12368e8ec4c41d269755841a5d6625ca3a3a9ea855ec5)
(k 7 12 0x595ee80a64888a313d57c46869a8cb444c74364eb12221c5112663a9520e5644352f07588a0c344bd66558b32ada71d4cb1423d4e33d012fcc75596629c4e5570762867a0253a5cd35c8ab2fcc7107538a592f0755b1467a0262a663a41ccb14e41e02a30ea990974cbcd62057de6894b856512ab69ae459972f70b925ceaa72561733d8786397255d7d4579ac6228d))))
(br 75
(k 7 10 0xb311d40853a02c37c89ac0592950ab1024995ef721ecf5c94958b5455901202995990721ed519ec924aa690f44ccb9ac05721aec9564f9265628d192588565568d0c938ac60e101978c9a2a1ab30ce6baad3221a87b3c86b5c5249649aac87a1aaf21a838832835b87acdaac5)
(br 81
(k 7 11 0xd74050f3e5627d0f98f9ee3559e80a548e9921631f7ca028d1326a8b11670b798b16b91f12a6ac2d923e485a644c9f264a5423b6123a83a3c73649f28d80d2ca1a169a8f742c5053b26dee85ae5aa1f30121659b251b39047b3c67a5480a657e2656621e64b5572202f921e4d602405f27d11323f0fa0b556327)
(k 6 11 0x10b4049f3149523a7c88d628956aaac32d1ab90c523444d274b0baa69f32779927235961274b1e64f993276aac43160e16262a0e85d251d1624cb5cc96a867b5480a6672af))))))))))))
(br 134
(br 90
(br 88
(br 101
(br 77
(k 7 12 0x127397fd7c458f294873455f245d1f22aada8e56e3ef92a6499a6ff9c99c88931949f254c8fbe4a99a6ff9c8a9bfc9ca22f9a39d424e8b45ed6918369bcc70f1113a9270fb1f1f879252a911a3e8f245ce68f012528f89313f959454fe3f1148eba2723eafe8ef3)
(br 71
(k 6 11 0x235091e6a90757ca121d47d9c887a8c9ca1294d0ce210a39be43c8cf394692914739938f354dd4a2895a4f01a988da4e95a03532723e68a4d48184d0cc61f30f51893c05261f28d2a5e75f)
(k 7 12 0x8489cb4d4a1e6d3509528b27e2363e1c48d67843c7c28b1f49ce2cf8087d08b339c422ed322f352348b389be1ea30d21bd521d4f31cc6f698f31019fb4d0e0ea43c753ccd2a9256809011d417e8a528d2f38fa1ed345869cc410af91a739358593cd1745202799459ca1c3ccd322e72a546a9c47da60fa34c8d53966564a4871f6021a654c7de693)))
(br 106
(k 7 11 0x3ec5f0f72fa3c5191ed7084a8dae2129f0adc2546d73e87d26f0947cd494883a26a720e7da269f13e53956d715743849c483894bcd1e4e446c8b9cbcd4e6bc2c41c5f5581b50ea36b8d71af37109559c51e1a41a51639c2421c8523e1221d46d753aa424de61d47d23ea39e53e07f966727d2724253e79212919fe889d55e40cf32524d612710de4795f3729dae9b)
(br 121
(br 56
(k 7 13 0x48d2d44409b29c8f33e47414468aa90d21e4a9a2885c465b594a418b1f4588fd7e362231f698a9208a314635d3646d1f55c4451937473e86ba8c8d8ce9b13e538a783b4d4b3908f9ba5a14f4733e4633c25dae33d4e4d9b451c1e5309)
(br 66
(k 7 11 0x23c17c6b84a9c5665a948cf23cd72fca79cc2c6b8a55f901478871a4459298490b8d9cd4ea911e458ac8d28b5388f49b140be9f6b856cbe93094a4709514be23e9497c5334a2c2f869ae91f8d9cc95a468f9414a52329559879ad4ed3)
(k 7 10 0xc541c679a66b35cbf1013590188834df294986ba4b83cc44d314ad71138894abf9ca6c69821d12a923e44b4dae1a6d74d88708d0e6a9a28d31f0875491acf53a8c153413e529b08f90fb2925291c269a29455a044d89323f596297c33e5624ca51023cd663f0115962a9e720458f3458fa57011454692d85a9e228f)))
(br 131
(k 7 9 0xc5539cc931260d73913194c3d4ed31262fcab9b8c52354e8f1a634dae34e6e53a8c3988790994a867328f035588f21cab1569f2530f15b9a9098f89aa8f0994b5d46116ab21e47d296ba8c4a61e95a9da671)
(br 81
(k 7 13 0x35c4c34df284a9c47a7c478ab24e96a3e4794ecf0a93eca603112021a685abe262bdf60fa6795e710fa05994c2d5f014786f111318deaf4d8af12ca2a1c8f885abe06a2c054f3904dca791d34429158b95f358493b0a746869c3d1340d132924e46d1c4a51a4a5a68106b9da2ea50571ac63ada262be0244d1b22653c5e13359c90319e34d5f1329c91a3e93c0622d7)
(br 136
(k 7 9 0x19e27da642cd357c4c6795efb0a9458a980afc69b5c469524e481c049f8590b6b8a2abe9f28b0135da6a719e579566b8ab2bc81b5eb642c9f35d4e0cf29a072b0ab9c943a2c7d2325a40e7240e8aa1c9e028f)
(k 7 10 0x24c970c5899a649abc549a69f13ebf0c53992615f3943cafa7da6a713e27a9f69b5ca0879ac89f43cd75480c75fadcd6724ac9aa7249d6d3713943d8aa77c8a9a866706324ebe47e869f43c91b5e128f)))))))
(br 123
(br 106
(br 87
(k 6 8 0x9f43c84a3c23e8609f2466a7b899c45391f0b12928c48c4cf644d3e51c95bfd1128e88c4cea44c5c88594cad269b)
(k 7 10 0x27c31a6c47d364fc4cf313626e6e1dc9b89a4c3cc5494693d0c29cad1e18c5ca6e937d84fa8c469529389b3c5a67a3090f244ada89512bf693c8a324c3aa6d7211af328c2c97247d27349229394829c9738cd424c75569e69b8488b0de8886fa8a528d2264a5e67b1164b9d479a4d52cb))
(br 136
(br 121
(k 6 8 0x56c85a7f25227290575489327da71f03dc4e6b1b050e3ed3928f99ad144d6b665a3611a348cf44d7e2644c44d6c8994e5f9a6172d)
(br 79
(k 7 11 0x2a50b49c1a63ed312d1a651da4f250c8994647b4df242d275c9044d89b3192626da64a496a8a3abe5664b47cd151b53849cf27cacc4c527514f254b4d5a1365fd0cd325a1e4f9a2c4cf60a298e3eb32fd475f038cd50b17e2650d0b598899ec89c6c3ad0d36af)
(k 7 10 0x4dae49aa4f4504a535b4abe267b0c24b952126ff93b2c294afa365a10e94cfc3a973458f88f28650d1eff11e51afc21ca2a4dfecb12651b3c4391e32c8f4d94632d26d393c044389392754acc47a3ed32b84db4c3fd2e1527543acc69a9ebe184f92e4a94981ed2f13196a324d9ead)))
(br 121
(br 148
(k 6 11 0x9f1d438a1669a044d91e5387b28c855f847acca72fca68d09bb4d260b34b90a38cd452d730b13ed34095d12e712128546dc425cd64f88d6791f4984ba8e8d24cae0a326e8e8d24cda69)
(k 7 12 0x2b2bd29644953351a62157a13669af64a25ca5c944b8894289711b4b92c4c08d2fd6d662974f56d4e8993d65c5e6b0912e4289709b4bd7d7b4124aa58b34b83eb3d0a4ac52e6aad28a9aa14a38a5da66b25468a51473525aa1a569724a2165a2fe6a614d853a151706d478811365393f4542cada61a44d94f4533d8af9))
(br 101
(k 7 11 0x1e5092a2404853c8ad545528d03aa6c42b4d72256cf0aead9d552808d345d4d10f2bcd612a502b9a501ac89aa6cd384af4468b928709408a319e9724cd25cd3710a38d0c84d86be12e851d449d464ba0492a34af2922a1f4911d4852be51a943b90a30a4d3625221cb380c940b234d452ead2521675f50e5a2367525701a2a151a12624d1f2b08d256a542c3da6f9)
(br 141
(k 6 9 0x9f0a389b3c33d5a429528d12e42826d0a9322aa312651aa54a5ed044d88f3189f18aaf12e4fb3c67ab6260854dabc5ca6e2b626cf4984797e9f2b546f9)
(k 7 11 0x40c4c54c043ac24069628ff3aa356628d9ef90cf3a90233cc74688d2982097229a8b2b4984ad267520443e1226a757c90f4ae528d1177ca9566145499d427e76545099a90914e528d2827ca95a61a659a34695a434c67c4d1b090af33e2649893127273148086962a3566f9568690ada27514266a812d28489dc05f227d0f94a342bd665f9298795942602bd13524f3b80a954725))))))
(br 95
(br 101
(k 7 15 0x2a42b84d52942a229ca8b13085446f32ba389fbcc9cd8e3e9b24621e4e519ac1d47d21d3649c3aa6d7a1115cc052946a741646942884a154a548214a980c8d13202a302a9ee56f346a9c4093a2964e274809e6a7202a3468750f347a9479a3552cf)
(br 81
(br 103
(k 6 9 0x7d225132f49189d89a0427df24de0327089bcc9cc05022254a10af334c2c22480a3d4aa91ae7c84293b81c2484aa3292a2f979889c2c515e66bcde723e4692264a8d)
(k 7 12 0x4e51149489a223ce4b0b23a6b87b42de6a51254090b528929e6815e9293e51344485a532546a7449d3a4083d95285bcd4a213291f28ebcc7c849d0b35c74f244c943593a85c451a0b28d10b35a057b010d22153629a1be725924a88c041ae8a3486f81bcd1aa7))
(br 121
(br 61
(k 6 11 0x27e4dcb933a6ca909f2a66a528b98889b295130b0d6858851af0b4f95228a670e73f4dc042043c90a40cd53e23552cf0234875795834aa53ea714226b394a4f929d1ac5)
(k 7 10 0x19e9f0cf2da95a751e0d70110a47b3d3e8d202538a514a8f67aa42351e19c8543b145281a4cf0b4f8a7c2d1f14b371395163f0147acc47d1a42c9ba3e95c054a2228d2f453a1680a950a18c9f2f480a9447e02858391658b39094a72758588d2f444a960262a14294898f84ae235f808912f61662984ce9b))
(br 71
(k 7 11 0x8fa16a533c62a17070a58a852d278ea763e4a49d6288d14cd714b038584f9cd0914b0367c944682229f3991131a763e14cd740e16135469f252a227367ae43a90223a9aa529b16681a751a10929c8c8fa16b3137035291f4ac4ae4f5348c93c0e2301)
(k 6 9 0x18a53d0c44e161d4a51528d808a92268d5390b07589aa59f1118a678a7152cf8488d046ce52959c2cc58382e4eb0b1034693ea72161167554b3c3a853d7ca92e51a224a952c062285)))))
(br 81
(br 103
(br 101
(k 6 8 0x7d1e4bd2728110f4e5027114aa910f2b51af90a9236c62343cc9d0e21335272bd08f54a12a5234e301)
(br 107
(k 7 10 0x2127d2249c939809371131384a04449019c9251ed171139cabe124e54a711aa528a580c9c1665226a812a3297992949494ce60227292ca5230e64b91b45d139ccd6128d2220e7354689ba24a723c36a22876a880a3d4aa9)
(k 7 11 0x494204a585c049caa2204a580a12710f93e9121f45593885272898584254a85224a895e2161281388f92243e4fa7b2f51b131e642d27129275f3439287cab4a2bce6e49c9393940e1624f759aa049ba3444a125051154a96028f1031e64067210ead3ce133540929103395e82069cd66022065579a04445e669858f310e49c741b50e2b4f334b55521b46b0b26f15a871433561e569513e529799a51aa7)))
(br 83
(k 7 10 0x23aa92b61acada1c8babd020a994c748fbccd2d30d75489b23e94aa5e6d51298e9e6808af85857a1536bd0b256a0248dae1ac6d0d28106b569af110ad348f34990e4f8f8692a45927a94a3ef30e2494b3013784e5e6166521b46b11d2c9be76550d7368e28747891c24f9025c7479cd6133d038cd50f0124a425aa166551af094b86f12c6965ca61e8d)
(br 73
(k 7 9 0xa93bc7c92879c2d295c92526aa8c7c92953a8c9e028f1070d5ada3e16af23a80863798b91a43cd4a8f24a4a4f35ca026b8f91d23c6b24a5cc7d1517234ca60ed311d3791d478d32349391a699531d2b63e10f3f25243c7e02cb)
(br 78
(k 7 9 0x34cab0af6b8839a71f3b90b212711ae3bb4d3e8120215f0188879c457240c9ac561234df2a507c9843b9e50e1968eca50940af46b84da1e1e0f2b33793e22279424f92132925212792a23017cb4d1e8d)
(br 68
(k 7 13 0xf91ae21e93a3e021a677083cd4e21c4d357e72d720279a3a8f8f88ea3e168127e9388f858f31a645b5e3f111ae87813ce29cb5c699af118f8ab222d311179c2c56511369514263b0147a348891a42c79c7d025584088184c7daed5107859074061e202ab202799568711d7994183b5e3e43cd71571f1e70b23b014786bb4c55c044e63a80c2d5ea5)
(k 6 10 0x3cce281111474f29484d5e6d784a161e5668d216424e235de6a50713799627c40c7d6621459a055ebd))))))
(br 137
(br 106
(k 7 9 0x18e47d6647d56890f337896acc54c263e3cd3e2529b42d5e931725485527b1d2166d9c88b4b6520af9ac5450cda1174724ebe57ca612a712d11b09538af8f6d74f8425399a94a8d5595b32cf349c4b6521b6724d6128d2728d89ad1d3984aa526cf)
(br 101
(k 7 13 0x51d364b8d6425294e87ca72753cc79a528d11abd53c3c528bd2352e26c9721c4e54a21e23453a85291a9721d3a4e50926cd32f4948d27c87b1bcf243a354e2349b2a4849a44751731d3647479a9475549114051b4549c7c439522751a21228a7314c7b4095128b394254a349c454d459ca524e545545f28d0ea5291aa94b8275034549c9c8793e68a8d14a4269a42479a2aa526cf)
(br 121
(br 103
(k 6 9 0xe26b2bed70e26ba5c438c542a9c24b47145a3cad2e57cd72bf112053e7b12d425390f6424b956d442e66a8e9f345468875495b1a413d4e35d158a93)
(br 107
(k 5 7 0x235164e428a2d56234a94b4235121ad4f3959c7c53a028f90125b1faf8afcb6169f)
(k 7 12 0x8d1bc2343688d629be9e11a5e94b2d8f83ccb5094f847672a0c7d293161f5b1261c54e27e1643d8a690794e41ad4e49ae4a98f88eabe9f1022a54a4751146c7e023e49c9f28d62d141ad8a498859ad3ec70a88e24f538aca73353e5296289d42c27a9d3e26a62a52a78784e4bf0f15a4f845ce4ad5393c26cc5ae89f2e49331672671479a93d4b6be0b6b3a1a5e3eab)))
(br 86
(br 124
(k 6 8 0x2a2ab2a2a71569d0872be724e449c9d570126a24d371512e105269395d40425cf649d451acf10e638811a55e25c10339ad893a6f1b34a4d9e0d233ca73ccd422d4e8123e67a4d56c5)
(k 7 11 0x11b5382be393dc259e2c243eb3438098a564b90cf21d8a33c8757ce44e92657caf539390638ac6d9f0940cd4a591a348cf46d5231446926cf9cc742e453a3487145b489f549727525a8fa4e1d572ab8084e53e559e44b926b912e49aa59f11))
(k 7 12 0x2bd5f538972bc9f67c25411262bcd38a8af6289aa4c9f14e8d12e539474ad26c567be447cb32bd2653a161666b94e29da71f27c599a65154e14e29da7454fd7c40885ae4ea52abe0229c9a952936785389cc063eab2022164e94eab8ea7c2947528e17345afcd49b34e0285abc9c92d1727cd148e94757ce66a85814f453ca367554b3cf711)))))
(br 67
(br 172
(br 101
(k 6 7 0xff3cc4fca734ca4569e64e92715a9b49c7c24e7e102937f9514d5278f8793e68b010a527284a5ce22b51a1e64ecf)
(br 121
(k 7 11 0x10b21681dbc94a1662c5c8088ecad1753a169f101252ada6f0b102c559901315af3f11d4a54f0f0c2224a7a184e63a619a830cfd391a6160daa50c2d5548f96289721662d74479362054e1b51262ce46aa22a9558a51129ccd4226730b14ea9315af1f26a8594514563cdd1e273435449ca070b0ad8e90f1a5aaa912b7c8f94b4d2c5538849c48fa6f0b116a9315aecf)
(br 106
(k 5 8 0x2ccd71f6819098fa4c81956578672b5666bc2c34859a871f84a9c4ddf635e06cf)
(br 86
(k 6 8 0x2129c8b3a1a049199e4e58a1565399e7980a345393a80c4450d4e4e99e167275442b68faad0339628679e40a7438f89393aae02f9)
(k 7 11 0x2bc4998ab312694a0240e1662aac9c8674484f9af0b315013c84e8ae35c04599a681a9ccf84a342be0284a9424e9c99d8a272c58f94513a235a72780be449d9e23e161671f42ccf338cf28669a16a74f90b6b881cad1f139448813c89fa6df3430a722e7e9cc2c91a56d31a63c85f0d327686f947c9e0311)))))
(br 165
(br 83
(br 132
(k 6 8 0xbd21e32ebe57a0f350ee2b51a3cccb10246ab60232c87bce7b1d11a45d0f7995b1a597290ffa19260a983d4e2a24e52d5)
(k 7 12 0xf3444d51e65060e889076a88395a79cd4bd13185c44f3690ad8e8d3889aaa926a4d91a5498a223014f427d3f39c2c8390f7991f888ff6aa24a92a87f8b33ce6a8d2f48e98a812be809438f81d5562b6b71d4c617113c8930c542e0e889aab311185c0d5e3cca0a3a22a819aa230769ce44c6226a8ff6591d43de729))
(br 73
(k 7 14 0x63a6c85a3eb315f47ca959c0462c1c8e8be888f94d52918a455f294cac2ae168f9f284a531d9285592734e3af92948121693a6a699531180a3c2a4c5598599570b2a455b14d347bcc54a1218b1f7c862be5563150b57ab454857ce6169492b3cc9a42c57ca64ad526a253314047cab5361fef940434ca5a6cb)
(br 133
(k 7 13 0x1af073ccd509b3ac44839e66a879da622891e64c60e6a8389d50188aa4889aa27eb335de7291366995e23d1f05d4ce4c4f26995e7588d6c3a9379f88f57c0d660c522479ca51e9aa0444a9447ceb1111f3aa0e56bfd560d58f91e89315af39)
(k 7 13 0x83b4c40cad3ce022b58ab309b34cf38098ad720e2beb36a8ab1564d566ad32c55c4494a8234e56f3156698ab8888f79a260234ccb4e845d1e9a9feab62d6c3550732c4d60ed38a9394a456be58a35c849f2ad1aef332c9aabe69869be64f11809ac246f9569aa406226b884a827c9022b5fe1e41e4ea8927623435589726c9d6591123ad514138c1c8e95a1f2a5659454743cc9c3cd7e230115a83b15671f))))
(br 101
(k 5 10 0x10122e7f8afa9ccf45d1f888a733e3b3924e4c51dad8d329129475fe1a6938ba3f09)
(k 7 13 0xa914f090559670b24ca77f90b315033910b34d032352d9486b95a3d9d491a3f455488fc2c40d9e4fe175b21640e5701098a3a57d0e168b855296568fa9e731119e57c3fd666bc2c93a569333eb60ff44acd0311d9ca52939b8a91a54ed506b9cc9740d1225a69476522044994ed509b35e7e8ba3f1114ea6a945390b34e6f1d9c881ca429e1e81c7612f3))))
(br 60
(br 165
(br 73
(k 7 11 0x8d202f9109a691f8b9571d0854e52514e92a366a494a78ec1c92869c1c3ac2d7242c23e16755395f1d44d94e7b1568f80c441bc9f5994e1a66b2051ef31014683ac7c514eb018890147df2cb15e559962127531c424eacb2ae3e3cc79b1c3aabc47aae16d5)
(br 83
(k 7 10 0x34c8395a42d3d79c74514f369c447f8ad1a61a6ad4966a8f408d32249b0ea8f88aac45cd3569962cc9ca56d38390918b3979891a070907b9cc1c918ab818ab69ab44f6120f6819cbce3a11eab0be558d6f312d5151d8095f9eab423d567588a3446895d7d1d42de623596bd)
(br 79
(k 6 11 0x44451cab9cc9488ae410246acd5a57e2211ad7798698f94753550d66ad0b395a46f3136478b9599561671fa2c44eb0123a204f956941839594d46bc8d0b7992306b47c9ca1a4e23da71f42e229d)
(k 7 11 0x23e40e168d1114eb2c5e89d46862a3e85a351eb322e474d7a690111ec55699628a750eb0b169514eb01888c735c44616756aa6c6aabc23e5f1dd8a4886b9ecd5448d715a774e887cd4ff4448fb553642d1f12549d11808b334e3e0af19c4f9ccd511859d415b59468ad11facc948ea6b39409171671f7cb151eab))))
(br 106
(k 6 10 0xc72ccab18e26e5c9d43aa3d665595f0b15e31cab2be6e2acaf5c8753cd96930f340d1e579564f9372e479b2d26cf)
(br 136
(k 7 10 0x3aa6c3ab4c48d4e8fa3429d1a3aaa433c8d81cb427d9e23a9f538b929ccb4984794e65a4da62cccb196808499575f53a6c46d4e57e3ed3055ae63f0b3a8af996930b93ac2d0111f55a3a96855bfca2a3af3afa9d1b39)
(k 7 10 0x14e8510af332c2ad1e4f853a7d0aad049ce4ea139479d43151e14ed34fa055a0a7849cd0304da9d2618a69a9d033979c748081a679a154f1b84853c2480869a9d038484db14cf206a79cab48484fdac930f61376b37926a79cbce3a8d0b315f47672a779879a9d96bd))))
(br 101
(k 6 9 0x69c4434d4e34d271d2864e51a939a61a70f12727adca4799a42028d4b89d24f014792311a69bcd26b911e11e679c66a1e6a524da709)
(br 121
(k 7 11 0x1a68f13eb31a64ad366b84fc2cc559d6c544e2858a5639a64d90b09244cad6642d236bc0425c84a368f6788d11a85a7dae1264fca52b13e19d271f598a526c9369ae411f859b54a52d5b1a7438e91d9495125b293488d27485c6c5291ad35c850d4b8ec3c6995b9ac5c6bc6e12a7)
(k 7 11 0xa1935498a769c241a52e2cd234f86949939424a1cd5024e4b9103539269ac251aad2164490b34c8d4b6521250b057a4cea67c0d721668d11a67c0c2ccaf8094e2bd9f4308f6795e599ae0eb0353c2cd39cc441c59e31cb310b45b3c11eb985abe06d5))))))))))
(br 78
(br 136
(br 162
(br 128
(k 6 13 0x50c2e65b131321e57211ab96988d9ac7c4951a17e8d09f32c6723d665f9d6d22345997e659d55211a630f2755c8a31868f15baf9fe5191eb32fdf204697eb2792a53327)
(br 123
(k 7 11 0x2655a79cb4132ad1725997ef3a19a72511334d3e464d356811f4f59be5e634e4a4666b170f311aa1a1479a5e5a46479be66b1b17e2fe325c932464b92655a11abf1963bc64990ea4d91a8c8469dda6b979c7c2e59632d66132bf1665fa8ccb07534d7355419132e48c9437c9464788d286634cacc468c618d32bf4f8751623a9e4b918659a655b27)
(br 143
(k 7 12 0x55ac4bf17e599e430d4ea92b692a643a90e21cad1d4f21d552187274cb2c9aa4b071a62cc4d94ebfb49434c8c32ccb116753afe3234c514646997e8d11a50d6757cea790a32c4bf8c867a6cb13c8a7469a6850b1248b12f87934e4a975c87521c65ac43aafd52f3)
(k 7 9 0x4b454c8c598cb7f9131323aaccbf7cc9c43a2e45d4a3a8d37982fceaa91e63aae491be48ba0629ef391c654f3d2422a43c8eab989854c8d135f841a6493ae456a3b190ea56aa6062869ac4c58a2651d7f277c84da322fd53232d24c8b17c97251d3554c4de6cf))))
(br 144
(br 129
(k 6 9 0x11b5f3aae4afa9617e8329cb9a1ca493929a1b3c27ab9a78b929525a1c2c59846962a11f50a0fab3132a73a8992a54a1e667a94b28c72bccfaa8f2469d57347)
(br 85
(k 5 8 0x85a4e992a4a3a87290f39487b5490b14f4349d327510b0bb473cc992ac9442d274c8833cd52a5)
(br 63
(k 7 11 0x2c4a916227c4ca7a83b38c3162833ccbe50824ac4419748d5ca142bca9638a914750d06995f8b2cac41c7bb2d1c5799e6997f555c9d45785fa345f95e992a88d2aaa39d4a19ee85a641d686cf5cc943cd7e6184794e41b0c41afd3231cc344c5fa0d5231c9910b49d0695b3c2a506699d572a5)
(k 6 10 0x50973474f47b0c32cce22fcb304c9952b5faa506658b12648d0cf4190b599d5735510b216a39e68d2169933d7325))))
(br 150
(br 82
(k 7 10 0x30caf083618cf3cd7e7f202ab2b30324e3cd01286833fa169913e4190b4f44f9e6f724879bdd3d45c645f93e32d9e45ccf9288ba4e4ba0667a0c4ba7c92b90ad90653bce7a27c8dbcdee1625fbcd2349e02f9)
(br 92
(k 6 9 0x1ee4c8ba3dd1b2512b67869c5c3c8832498c0928331b3d62257171f22fd7c31afca3a0279468248f728cbf2aa0c5d2353285)
(k 7 11 0x1191e4949324a4799a99525132125191e499578811e499599191e4358fe995fa14418992f8bf17e469e45f8fe994285fc2e4b591621662ccbf4c96365428a31665fca5192c4679277bbe66a7d09909989aad8e40c995785399e871f64799653a8c15b1753bdd8642c46da4959e71910151be43dd0193a062176942a657e55)))
(k 6 9 0x1fcab8ea52bf3dc2fd1a2e8fa23572851ee5f889906bf1621fd7ecb3e88707f65afe3a0938f8cb93bdc65afd727513f9185897e7f23f19958bf2c48cbde4ea5))))
(br 101
(br 140
(br 82
(br 123
(k 5 8 0x45c4ca443a99e8b93233c8a9d69b2b23e8bbcc4ae2e4ae8210a54d0e6b0f)
(k 7 11 0x27c8715f41d3e05bacd152d79ac433851cec8ed0cd64ace64b5e6bf2764ae9a535e721146534a6bce421e641d344790671588fb256f35fb3c4ee9a1c427e768519e41d3f4d5896354d371073b4ad7f151fe1c59e24f5f0e235927454ba834f8ab92e54c263a2873547423cea9da86ff8785391f17121b78ce1c4e657d0a4bc7c58c3de73d))
(br 88
(k 7 10 0x5441ae7695c55592c634eb69da2a4ad174d5ee13e56a1c389d4997f895a4c12d0b5923e67c8de745027e4627dff513a8f33dd2d08f79c850ab910a28627c7f9da16ca1e65d24c3aa3e8ac8e9a2870f0eaa921e7f91743dee854566b09)
(k 7 10 0x15a54c745cbdc30d7249c6199ea98eafc4b90a474f328cf7599355684f9e6855fa047b8bf3a8a32fe3a1ee972a66a25679afd3d0f3a2952f71665f9525cca50a8d15a47c85518f312ba6bfccf909290555490b655f93f50c5cd34486836512ba09ff457b8f72ccbf15428e9aa0a462a99)))
(br 63
(br 148
(k 7 13 0x2fc7faf484ac45c85cac4bfa88930f77fd36127525a909070874c943212a6b23e9215c88124ca1bfe12851e6489075c85892448d84f341e5a0f744ceb435350784cd45f92ea59132044baf54b84c945f848afd324257a51ca39fe9a9527d4256315)
(br 132
(k 6 8 0x22a196b33b242ff151566764547bc95febd0bd3992e54c74296ad4086525d4b23696a15155e94b2151546d6335)
(k 7 11 0x11548af45e8bd4bd645368e3ceb22c5fe8e87fd3492d643fd1b1d8082c4ea24cff17a5fa462b51a0a644841f62b414c84ae034d22b350933fd35a29353ed05595885d099404eabf8eaa453521a3925216b2495217f82ea874b2f41757a851458f8a2d1cff95849d2e4a75a0842ac424a8da88bd96c066ab9)))
(br 162
(br 132
(k 6 9 0x2fe5af715acf9aa043ceb28e8f79a93654a94102cf42840cb4a14daf4124ca33d0f3c842a968acd4e2534ad4d9352b28553552b1)
(k 7 11 0x679e6a68bf54a940e28d10b595caf45357254ac4a3a46246832467fa7e9a106f73fc54bceb23ce3a99083ac4bd318b110a635c8b117e5883aa95eeb94d8b112e4faf412ea57bae5a607317c753c86323eff5fa641cc835fa9417d164792651ea63cc9667ac5534115a469354ad27588792149292ba6a82a512ba6a8223e93a96799aac5720835fa9447e9a47e82b15492723a8d12ba08bf8eaa53301))
(br 173
(k 7 12 0x971322945e9364d4c62f5a6855ccb44cc54295ee2955d45562a911a5888d2a2ac94b8ec9d32295254d4a0a6b2d5c8f722ab154c042973515752e6a564b942cb5155187d1355cd449a8b942cb42a454bfcfb1558ca4949624754a24a9488750a5abd22ab14d81266594ac55241c2c51e1e73d4f8a367c5c7fa2e83d2e6b09)
(br 184
(k 7 10 0x9910a52875296a2b908e88d2a94b514c89923493a9424b235ea6a2652552cb5730124a2fc5fbfcea1665e9624917a710fa5c8b97b869ac5e68596851d3548bdc5897a4ee4aff8aca45894a25a5894b431624957a4b54b374d90f33c42a2aa599eb110abf12d9d90fa1a96f717a7b97e2f4f245513286f729aabb3d4b588f66b09)
(k 6 8 0x11f3fd231234cc843ce4a58c2454a131d069c95722c5534119e4697a5487b99e8106b29e967baf4aa88fa5ac61335))))))
(br 121
(br 82
(br 140
(br 66
(k 6 11 0x2e4b335abe1592c8a2835fa9c2ccb10399646153afe8a28cb32c4bf96a431f0bf9693b90c2c29e3e3e65a5165628a84d366e124611436197f2d4266af7)
(k 7 13 0x13da8a1e28c20d3eb119e8fb0cb3166c79d8589ee977c8a38e839a8c6198ef79a9c427614ebf958b114e61afe6f03a88a32c429e3ebf12e4acb7cdcc2f7a28bf25c9bc0c4ed7e9bb3cf78492b4ee434d18e40d462569bd4441aa57e7b8858978fcee4299))
(br 132
(k 7 11 0xc3186a72cc91ac423c6745e6e4ed375494d48c9ec7525a18b32fcbd1665fa9e6a511665885e97e58cdc92d0c4bcd4fe11eb12fd5265058d94f9a19131865fa166b2d089a0f2119e544a8c0d7f230f7a1c969a4b5257c840c6b53b0cb313ba689dc0cba92afe3a4f5133dca686152e4a42afe6a8d)
(k 7 12 0x9923aa90aaa663a1599ba8c5cafe4b03092a357254d152d23a1567321503ac97240caca3a7f2070b4c89b9075506f23d665f9948e87723c428f683a6a35532105d1c42ccc728c4bbdcb138a4a42d151a3dc50cd37bc943dd4e3dcb141a143dcbf3fa665af9)))
(br 154
(br 132
(k 7 10 0x2268d226cf1134b91354b1c47a0e152468ec9ea971753b0c5393d3c8a5a354627d0f8989f1d44fa044fa2e20e1e8d7bacc2474b4686152e4a122539840d68d6b8fe495574b2e83ba9c26c3fd2d4e8142afc3d8ca1fcba2fc5f946cf3de4a1fd010835191b5f86327e26cf2268bbdd0abd)
(br 150
(k 6 10 0x4a40f248acdee5fc6444d4b55883296a7619192b27911f43dee972534b5994b2157e812f429d863dc7bd2d6652d7ef9)
(k 7 12 0x5695612f4117e569e5025ed6451a261f28d5f851b0cbd11abf398235665e98a794a4f9a5a44296ab629665f97a0f2bd235125485990f47d56791665fa35f31d0d73a97a35d1ab9042b15021c44f97e538cf2fa157a2157233d522fca92961ee26b9808a30a78fafc2cc42ab502f78c913246bf1865c8539857e7325c59972850bf959ee62d2df345)))
(br 98
(br 162
(k 6 9 0x2acf7252b5192343990a29cb337867c4d2629cbf9188744c40afe3a991665f853a140a226a054e733caf49e9ee48d0e2145e932409ccf221c92c4d56296790be37c4c46902f75988f2657ef9)
(k 7 12 0x48c3b97487ca43bc74468bf152599562cd7f594c97a3e444cbfa084397f41466b2992f4aa23440d7e992f522166538ab29d0f4b0e240d062d6919e54f3d44c1bd7a469021cca911929d03032e89fa7691c0d32bf8ed44207591221cd03acd95322451a50442d657b2d))
(br 146
(br 94
(k 7 10 0x7bb4c5195910a46a6c4db4deef90f7a0ab21eea5a45f32d0f251491475322fc114fe991e6b25048d097699e573511321e42fe867f26c7ba3ed3ac87934ca089ba39bc85a8e468e5732117e679ee50cfe2fc9ba7e20e8ecf3dd3709)
(k 7 12 0xb32e6267b9035fca43c98652d7e848a8a9c51a12b30a5c754252c9b84afe528114333d7e44c8e9723394681afc51e267b820c8c44eba42a97475fc26528d2520a353b0c81afcfe30cbf18e5997e5529681a44b92031d4a6862ac3dd212a922b310a26f5981afc40e42b985a6433cab5f94b44c6189f59bdc308f7a5afe861eec308d7bae5a6f9))
(br 66
(br 162
(k 7 10 0x5f8b97b8b3246bf54a64ac909469015955909667d05524ac8108faccbe930bf8fc8e32173415647b8b98fc65a6b10f769899136b99088150c96a469b84af48c869ac487acc69a86bd96919049ae5eed395869ac646f9)
(k 7 11 0xb11665f9634117e89a1e2c6b22265fa3573292322fe52167292a88caccb1162f93e82ce16993e48cac469af6b32d11a2fcb34c97a17e598bf918b2afcb3aca6491af4aa59459552b13e8cf2326f14724d633d11a4a4cfb6a868cc8d732118630cb3246bf46891d3529588b12872d19f2309354923a1ca6cb09))
(br 58
(br 162
(k 6 9 0x8ea3c7117e99232296710f25fa65f2a0a044ad1f1f2f759835be57293084ac69a264a9a09f3470f95c8cf1c57a31c12e714191e4db3d6226c33c64a92657f23)
(k 7 10 0x48cfa5cd05290bf39952163234a57244e1e163192472981d4491a530920649a8e157132e45e9727b14e5ca3e9a464589195c9cd03172a92e8549378ca174113f599729319f2312240d73474cc843de8252e521334117f290b1132bfa0a52b90a9438995fc76a2246a3ca48eaa451d19152d7a6ae41f481ae6822867d0bf81ae6528ea664230cb348d3d33c3590e7bca448529a38d791ac61355))
(br 162
(k 7 12 0x4648d0cf3de322fd522fd0117e2fe46cf8ea642648d5c846bdd66124995fbe43e4e250ca3a468d4caf4548f719e5faa4808c32fd9f1d4c867a0c389528f1a68704869b0946953470be9308f28c46a0d9f235889911b095e8d31c4678bf7b9bc589669311b4748df265)
(k 6 9 0x1291331d03eac6532d0bfa08b12fe5217a4ca8c9495248d32bf8ed442a5298e9625e885d05291f417d665e90b2f4ab5917b1d4cc84678b3246bf94894a6e91d356309))))))))
(br 131
(br 148
(br 95
(k 6 11 0x519323a98b2142442e4a3a98b5d28e1fe420c67f84a14315324850942aa4aa9ae9ba56132519fe8f1511a628a1a349949495a148e9ae48b16b303)
(k 7 11 0x4790a40932c32f440d8657871234995983f9ae819bcff5e8c52067faf50e34c35d1d5594ec510ab912627d0f559476baccbb210d711e37c0d1a10a81d65322bc4d4e269a9c9906f40d4e8d6197224284a15034557aa31033aa5a20cb38a81850b2dac82834754c5454c84fa1866ba3c9a8ea8a9c40ff51eb683619668584847a067524284a1572b1))
(br 88
(k 7 10 0x2141067fa8a169914a4ad1fa29378aaa48f852cad35a8885a165ab91521074152869d04a0d1c6bc2d73212b64ed355c852c852d85935135a28fa52ced378ac644b50a0e31fac84f8b356ced37a685f87910b5557c6c6bc566b09)
(br 95
(k 7 10 0x26e9aa348aa1626b099297241a9492919425259a9354692542c8cc54859154190992aad4a42d155ea8c84851e12a5a68d74266a35d092942e63ebdac885a94a2ab244972bda0a14959ae206a78e88ba38b98f88523a90aa6161378cd341fe6e3feaa0c6ab1067fa3d062a99)
(br 144
(k 7 13 0x95862cfe162a51f11950e3e0ba3ad1cd785acc35e16b905d35d5643c43cf29159b16829925635c8caccb985851cdd1f0ab4491942d3254acc2ad1254835b0cb335d32c5216b9a0a94504558ab44a345588b43d664ac8743d4e9962c7461879598a19a7418fa2a122791ae992e616bd)
(k 7 10 0xab0d747556990a9122c51af0b4caccb91564d4c542d6669af44d56626ab35ec248aa12234a914f19618ab29c29e565163a569af5923a569af1962a1c598b92cd4a5ea32172991a6bd296829a82f4a596ae45cc66162949913284af62aa3)))))
(br 141
(br 124
(br 138
(k 7 10 0x282bd0c5a3a6aaf0544eb476395ead09b5e98e44c8324d5e29d86f7041a7c4dd1d7aa31a65784c9f4ad2f9362fe9f4ad1e23c6392b69a7c4650aaf41ac491986419471069f5185190747107190a320e8e7f31532bf)
(k 7 10 0x26e26aaf899365fd14578a3a657ec5136515354789b29d4624aa35f85a68f3526b5126e9384fa8c9398a85a3d1626cf26a89853b0d4618649546615fc7ca18a0ae492d650a33e6a4948b97a8523299528a3c946788f5f9cc47a5c4798613e8f2657f2717a5c98e61831cac8c9847957a168af7))
(br 132
(k 7 11 0x4851328c48a2a20d1e42afc5186b63853a157f5908f5295a19f554291f2469bd1ca50ea3290b550832b4d79bc569ab122a10692a349192346a6d0abd14a1e439a8c494e651afd9f1d0a35e97e618af2fcd72f427d062f9ae5f85e8ca8557d1d623eca71aeb128c5190abf26e2f2b4a145e9ecb8adeb4abe8f136785ea8c418cf568af7d9aeb110a56c4c51cd72e91e35c9f42afe2b35)
(br 123
(k 7 12 0x46a94296870b143aa8bf44e8e95d345f96215e48a8d7a0e62bcbf30e2aa52f5122940773aa2e8352a157222a8f047a0cfea554831cfea522b0b10f4ad4ec521e8a88352aa533412869b9454542fcea679464ac5117e619d50aa525699a0841946bf0eac31265193756b3e6b19)
(k 6 9 0xbf2f45fa268922a2fd8a990a3c4d9eb9099898995f867a15510d752c5562a902a53252b3cc5a0a3b211622428aac490a968219e2c4bfafc566b19))))
(br 146
(br 81
(br 124
(k 6 9 0xbf35d173dc91a8f1f226809017bd14899ee2ba2ae971d8fc24404d769c544f8bf28ebd678b311abf80856bdd1f0a59dc04678cf0923c8c2bfb8d1e5a2fca2a76a3954619475e97e912962b27)
(k 7 12 0x40415ef740d4a23a8d11d46afc7baf4f35922a2fe16217417b92110b90893afcc3a8d66029911740e82504a229b0150532484f707b20c7f40cba3092d42c057ab92464deb249885a462b291428e8799a840d1d3fd0c9b1ef355289499ed71ae8ec7ca3c4c809434dd3f94c0c9d84b948c6b311d8fa1e81b0d1a0565518fd2e3a41a068d21e1650f40e3a419fc91a1e15f4b4568e52d038ea6d7b09))
(br 71
(br 95
(k 7 10 0x22b291ae959274f9450ff4b4548f92d80a2b2761be4207098e94523f09475664046b8f7959ccc32529a98e835ca342cd593fe4e8a8af29663ae6069922a3e64e4ed23264a0ae480be68a4752b25683256c33f9ae18a85a6485a82b942606a5)
(k 7 10 0x17259a3411f8ea7c9359be45795959a6435d8a578f940d86870a0c0c2e6066bc2c1e56642d5eff4c8b942430e028fa175910b81d054b2115e398af15e63d0d0621649e56b94984ad264ad4ab96988d29aa0ab29913252d1566f7))
(br 86
(k 5 7 0x11d264628ab27d6631493b0d0e89861966a1cb49ac25eef9)
(br 161
(k 6 9 0x4b8f663889b1d56771726398655a0c6298640e262175940e427b8c53ca9c42e425a5595143bb1dee474af159a5a42913cacc4a521428b4be64e23b0b0b97f865acca606bf)
(br 61
(k 5 6 0x61bfc35c0d130a55e9730b1ae44d561fe67a0c81b5d4ec5)
(br 51
(k 6 9 0xbf9fa6f0315640d7e8d11d808ab30c47e2627deeb314a7f961a3afdf327093a06835f8419af2144cbf5585463a489e447d0f3bbdc93afd66c506bc85135595e2aca3a0d7e3dd670b)
(k 7 9 0x41b5c6b91341ae4a711362aac438f721d4ec311649d06bf0bf17e7bc0491628f785acc5595e31cab418b9315ae1035cc2c33ce641b154e27caf44c538af27e16f759835a8f290c64188335d0335b1420eb22c3477cc9d7f57)))))))
(k 6 10 0x1190a761c241ac4194e8728e320b330e7a7584c748ca3a5452d31682992b22469a8837fd16324b4a3a47515c8ff48c918b3329ff3584ac41067d2e5094287b92ea5cb66a08793c758af9)))))))
(br 98
(br 84
(br 106
(br 123
(k 7 10 0x4d98c4587b1d5371322690935296368b8564963794c43d6c439a6568311e26f4310e3fc4d362a32b28e23c87959e73128e9a8913fce47fc8506c711647895d0c5687f9ca57131378d94d4d54195bcd36cf)
(br 144
(k 6 10 0x1564788f6795423d56679ae58a2c566320ba7b50abcac8b335d2b44e3a7912b49956598ab28eb39b83aacc9353c1c10e5511d479e56629c95a6e8f41d5eff)
(br 137
(k 6 9 0x1471e75d21f3102bc7f9bd1d1f8da2b4116621d562651d16621d56553c90f45818f47799fc1fd361e4a149b3e3607ba3ca55f39)
(br 88
(k 7 11 0x10f35cf34a46b9e6878f38dd042cca7878a54c50653529505316bc543ed062066395e8395857a0cadacca78795746c49c1c94c0dae23294a62ab11eb311ec7236a713653b3de751106a088f20a6219436a0d4b39)
(k 7 12 0x23a3a86bcdc1ea0cd35105523a5dacce4ad84cc748e879c76b3379cd2c24e7e679410aa568a787c65fe41c3ed072b0b383ab4d71418f8cf35e56f305d95a3e1e65d50d748ea57270fe6781e5af2b1423cc7de739ac89b2cc1b455456827115e599566bcdc41cf3378a250a9e9687)))))
(br 121
(br 88
(k 7 11 0x8f9ba631910a1fc3fd4ccf4c873214651a51f4105d3c88f24e5214e8b24c14f312e94a8f15333e6e14ecf98a663224c1fce24792c174fe47d4c4c88f38b3e835107119424c8f328b6b220ca72323cd36624654b3911b4792626365534f22154d1234c84b42d66322368f1174704da2c8f67c8c45a4e8345)
(br 82
(k 5 7 0xfe7b89ba3c835fce454447c6c8da0d7e15da6cdd354e5ef19)
(br 76
(k 7 12 0x95b3c3c9171f23f391ae4d96641cfc4fc5454e7995a474b05d3f87f8fa1e0c7196a28da4c9b67c4c4fc678bb5151e565449bcfe3e10631d164648c4d91e3b97636bf0c30794391f3b91eb311e3fafcba31c4de32cf37bdc1469643ca8b3e261743b8ca48d073f5fca40bb3f5f93914e26d145454549c4c46d3f4dafd9f1d)
(k 6 8 0x9aaba5d226931162b45d4391349b3c4393524c1e53649b3e262725d5f8599af3f43d130c39fafe5275))))
(br 131
(k 7 12 0x95a3e755351d599ae9909fb0cd74c88ca44d752825671a0a94a2871264a7a88999cc7696870be53893388ff122939491d43cd70eec3087bf8759bacc154ea4a61e488798ea9d3215e6987543d566bd042bcaba3cdd4b210853a8c323d4a1164788f59cdc1ed86a74cafc25c9322ce2071a2d0413345a0d1c52ce4ea1a75b16645a529aa9e1e24c8f15625295d4cfb499c5aeb1)
(k 7 11 0x2269b30c2e8899d6baa2a1c89ce45993919e2cdfe9cd650e4c5232828ece626455ee991136794a58947242485133f81cdaeb144d9e5fd049ca4244d7f1d4c8538755fa2c8f0adac94d08b20d7f41a3a645f90617e8347a95ef1b))))
(br 72
(br 144
(k 7 11 0x14a5ec6c2bc7f926a794929252b329d1a2bd7a4e51952c1c20d865f94103d4b519235870746d4e1ff5903cd65fe530ffacc0c4654a47d264ad474dd3f7fc1d6699103137498a1a6e4b81ca45e8d740cbdac9e55ed5)
(br 156
(br 95
(k 7 10 0x13526ea129c40d014794e811424a54e8d1421028557af44dd864950120d1e46446c7419e3e23519a8a5a47d2b465ef71565e6a5046a0cde26c83408790752f6e281a32815988d9ac1544da08419544daccb441c64819954a99)
(br 123
(k 7 11 0x236a722e50d0ead010d02f353861cec6998659c5c8756a341954e53450d2e8ca0566992b2a6ae22cca7798a70cab34c8f3186993f89aab4991665349953bce32a51362b4a161889ab55e20426a792b902ad3cd66bd226264874194321646c53a99361ac7f3dc4c58d4325a0d5ed5)
(br 137
(k 5 7 0x698992958ead11f79a9c0bf1f43d5a47c43c3de6b308b90ea52f55a4a5aaaf)
(k 7 13 0xf315a8d18e53831a3a8123e9359a6457b5441d5e25caf59af4202ad6189343c8f2031f59907578810de3291a3ca6483dc54e141599871f3ec87bcc1a6af83cd6b630c83abc4ca0e43de6a73f8a76b8c311eb305bd333f0f28f83a9caf1861945e9e48d59846b0d4f1f18e11e8fab58641d4e47c8fbcc8f598fb08f5297b0757d6c63986578f3539fc23ef353b5eb287))))
(br 138
(k 6 10 0x41cad4a441cad8ca942fe0ebd03590656bdd863dd4e1fe792830759859c1d7e991233dd134a55ed5)
(k 7 12 0x23217ef394a142fe0e79acc216364a60eaf1073ceb23de32ad20e465297987123294bcd661433cdef1956a342b307578578b33c8c32ccaf40d655abd107ac88329cf78ca9461897638c352879a9687237133dd4e3cc47d2647c932950f4b24a79c4c929e652bdd6613c7704fb2d754b20f0324e8c90b81acc3ba4e81a957e990991e7596394e226f720e3dd2e794a55ed5))))
(br 66
(br 87
(k 7 12 0x3e41e6724e5f2564f926a22e4bac903395eab428e909af590d7a6c649a8ad97479ac92739589390ad7bd657a17b1312658d6c2f4f220542f716224e27157cc6c4865228f414e4ada8e56e73594845fa42aca9d7a40c3594253b4c87929a38a79cb0c45dae9358c1c8c83cd65294665a4c44642cc0e566bd66422162cd64538a3ab2a1898b141bde72d5)
(br 105
(k 7 10 0x7ba0eb3040ce5f203de62f346df33946a9c05cd5b2fd64f33946840ce423e2cd6672975eab4565194a60e4a55924de6253078a8f330c47c968d88115b2fcd4add660e9706f09ed7de6f99891b0e6439e6b2a705f29e0e0be8d79a4e72b1)
(br 99
(k 7 13 0x4e536991aa56490a265f9ef4724c7bbfc859267fb54a3926126879cbcd32b325a16731909152632195867262839c812e4cd668e3488f25a0c938d833eb223c973911e9379ac43cc1664b7cce51a3e423cf3accb420c5651eb325ce562ad)
(k 7 12 0x870ac97a58ce424e72f956b3c3ec878ad97e730758b0c3ca3622c7946dae236b1040c6e72f76187ba4299252564f21e4f79ca42bd354aaa707ca3412cf224af42b2f724cbeb19c87fa65130674ca1c1025f154ff4c91e791f23fd32f79288faf4872c449a527f8b126455a3c860e21c8cac47910687cb4819ff2115981ce5aab3))))
(br 60
(br 138
(k 6 8 0x50be4b10975e8879ae8f58c1c1555615507598b35ea644c9622cc599557a26a1552ebd5788f26c4592e4dac4bd69ab42a826d5a589a55ed5)
(br 150
(k 7 11 0x1665655a8d0555391f558acc7c2a9bd669913243c87accd783891cc42accf8da0f5956ac42cd322b2ab33c8facd5abd19e207595585523f5959b543cdaa264565e6d55589752c79a268d0b352d2725eb2d5568418d29926234939acab42fc8f9192612c47b3eb2f335562c702463190e59d652ead5e8acab5aaaf)
(k 6 10 0x1561a643a9c4baad1a25d7a1c563070989cd62538933fd565649320f470aa83bfd662cc4992f1b63a645895628f1d23aff5991d1fe46accb16388e84395507592c55ed5)))
(k 7 11 0x142f92c47c8f94e4d78da9424223d7f3952838ce563071022854a3dc7ba94b18cab42ad424e54a1625093d1568f21d4b19578a5464894bb5421e9ca85f2236f95285fa9494ac60e2334d0c72bd4244e8210e20d627bd3632a529a283250ca50ce54af95689cac4599568902bd06b144c459063fbde72a56a8a511a2bc499fe9758809357966833952c1c5994e58820e32af52b56426d)))))
(br 106
(br 84
(br 88
(br 132
(k 7 13 0x8f26e46c9624ca67d91e831066b84189ac3d2e20d1e43cde4fd2665948ff43c1e6a7879ff210d71d4de5561f29a387fa8e7528ed78facc14e8b23e1e1fc94a3de6126710e23ca3c9b4f93b4e48bbdc23c9f24ccb2941b2c13751b5d120dea30e68921c79a468b5381fca3a72792ea7c8ba3691b5c1e646f34d91f48c91b5c91bcd1ecf)
(br 82
(k 6 9 0x33cd71ee49867bccd79ba3c454e236a6c9f916b308b3dd1ecb065466a21a5160d28b46c47bdd9683)
(br 152
(k 6 10 0x9ba3ca71ae3aacc8aa1e63a7e8d95e46d3726a31a872b3cdee832528793d8d91b4ac49bcc65c3dee51c59c3cd78ad043a89b29c83368f33fd0b908419d4af0ff3aa2d1b8a8934441d48b59bfe7319)
(br 52
(k 6 9 0x14e41bdd51aaca423e1e6b91b3dcaf4195944c79b2ca684daca0cf24dc4dcca95a0c256f7419e6cb12351c9379a9eab212221ae41d46b21b453c85154b890d663719)
(k 7 11 0x256f7464aeca421c7d9468336d442cc8d87f31dee57a0d0a26c7b91b7d9468336ce4399473c8791cc90a0c41d74ca1968f1aeb310b13f47259468307ba0caf35ccb5d10335cf3394285454e578be9314e970f28ca1c17caf4990e833686510e2528d92e4b2367bbeca3419b420cb3a08b3236839ca148359)))))
(br 99
(br 123
(k 7 10 0x26e8f13747bcc3cd1e730fe79b2c1c431cdccba191f0eacf27c7f13e213473a9e44f90ea189a6c26c8f3ce6e3cc9b14253899474ac23e56f313251cea799fd969328627e939588f1fe75256933491346c27e8e9a9ff2bc395913f473fc319439d89f79cd6b644d371171d55e4ed3544493afc6cfe83)
(k 6 9 0x4ac3ce6e65c851319644e131f15e24c95c0d0e2bd0989c54479660ea79acc5667279ad847a7ef31e66e89c2c139a1bed033cd0e28695a3c79cde4211a1d49f44aac79a4c56a860bf478da6e26cf))
(br 89
(br 83
(k 6 9 0x859e68d057c1cea79a4c22de63cd265d11684c4ca886d1a4a89bc369062530f37c251aa31093a91f7988d1fe7523ef3349394f487bcc46c26b61e7594f441a1e485093a9e7318c88fc25ae87)
(k 7 12 0xb944c9e7708d27913458f26f2bc1446fb584f889390a290c75fe8721e5050e528872728313fbe9513cc741bc8744e72f335e1614643d6c43a26ab0b944e72839292535951e12d78fa248a8758f8759e93f15aff4a4504a11e6a284c7c9b93f419423ccf47991f455299b94138d2d0e0b9839d4818af95a168306f21694abe0ed70798fbce4222d092be2693))
(br 92
(br 123
(k 6 9 0x1433aa0c8da5693097469293cc4188d9488da0c8d1e4ea7f49b2c6583ca7c2892b3c9d490a5295bcd3646d27075a09fd26cf)
(k 7 13 0x1748d839475111346c24af14679850626ab282a36b8a33cc79cfd1b424790f251b5c6b9e63aaad271f11f1ae5f1fc28ea23ca3d560794d9d41366b9d4f29357c2c4a5267989e4262651a9c2a284a3c4dd474fde62be569321e4f894a3c49a9de68d09723e95a4de64f1263ccf61a50395875a09e64246caf09b224938d95f410a09d5361d5267913e4987b53a3626cf))
(k 6 8 0x10928c89946264a349c549ea2a51a9c4b9364988d24c3ca127f89946cf08d1d52e1ed4e25d9e1e67b27288a34993f8ff33c93a3e388f39b9fd26f7)))))
(br 72
(br 92
(k 7 10 0xab2bc4f95f1328c79897a19433ce2651a9c426265449b2664220e79a4ca76b8235e649c8453c4d5651c7c0feab2bc55c4ca39c881abc4fd4e29c819fe8e27e5f1fcaf49aae430b1460fe9306f3fd5b1fe72754d8379134988141c2c1439c9d44fa56a3927291ea6d5ef7)
(k 7 11 0x109212a70611327f9c8971fc6184bdc538991eeff4989aa1c993fc5489a2a4e5157b8499372123f1355889c544da270b1364188598626f757b1c44d5609b20d5620dae659274d6267f8a83faac89abe1626ca30a34dabdeebd))
(br 132
(br 88
(br 77
(k 6 9 0x1fc6f27e1ae41c5e7220e2acf272a3a8647d4396a5c3a9236babcab8ad35c838a9354b459d0d2e0eb4733d5e79)
(br 140
(k 6 9 0xad27c0da42cee72a32769726a9187fa0c4792e51ab4428f29f9dc541e51e578a74589ca047d2469bc546b996539066d0cb107378a9e5464d52306d53ced2ecf)
(br 63
(k 7 10 0x558a720e8e25ca3369949ca7624c8aa8e6e790e64987d4188329d460cb1b0caa3898af0cf4ed0646d176b913296cb87a8d0a20cfb41ccb2969c8a38ac4cf33508f0f28325a329393cb2d4623c8307941a7d5e3ec3fc974191f479858f43)
(k 6 8 0x22a7d15e7b8a325d9e7910687857d6d3e11351b3dae85047a0cc219e8335d5e2b45292d569846790f598cf51dae854b830a7c8f11e4fabc9a8851d6522e34747d2996a5e8671))))
(br 92
(k 6 9 0x19e49a354394c8450d96f72264984dc4d9e226a1a6deeaf13b3fa3221455926899485ea2e949fdeea3)
(k 7 10 0x9bc8513679eec711d51a2ab3053b2d466380f2af9ac4ca38a845626c7079a889a9e62aa36786145447e8645e6a971161069f2868f3f8794d8f320d1ac77bab41fe2a1e68d538539372167822ef34095acb7b8cf106539fc67a6d5e196cf10a9b0a714e55408a721ecb2528aa0d0a196cf19641c54f27f0835389b1e656a9c2a90a8367a3546bd)))
(br 138
(br 99
(k 6 9 0xaf24289acc1d56646485a326157a8416642e26679c93ea52824ac32cff4794861061a6aa32b8c82f99640cff41c64899964c47d419fc17d6689c2e72b107f136859b6720ff418a536ac632ad)
(k 7 11 0x79126f714e5cd032332341ac4938d732cfe4daf49a8d68f9263c850a25191e67a9087126c34a631958acc8c91942d1326e89bdc4653e4a41b536545353fce5eecb5887d2728513e41a643dd9620ccb6788332cfe795e89f2248cc0c56c2d66a326a26a855e834ac4a19489b27256c2d322f485a643f9360fabd2ce17393c8d71262949953ace32af))
(br 144
(br 66
(k 7 12 0xcf0a5a1bdd0b119265262943fd1a2be169953acc7b842d06a367899129a1a166953af4898c70d2af4194e146f76584b8f359388b335ccb938d720c5797b131323ccd26ba9e163fc51c7d0b8cac41413fe3f190ce71588d7236f3538a1bcd9e4accb7b8d711f8ca16f33dd461e4252a3a0d6267831a0c9b7bd0c28703419af0b13b1d4d785c655eb9)
(br 60
(k 7 10 0x42ccf103678cf4cabc4b83aa6616b30a32bdee07f50b2caf106a367af45188d15ef733d2eb924e1e6cf8c88335e1612e6d4d91908f26e6e43cf36587328f0325d07593491332caf1ee49e8e44e16c73e88f24c81a6c8c9365ea8c2cc59c7e827f8b319e79a6e565ea5d72b1)
(k 6 9 0x24ca74cacc13de614a46bcd9e33dee19e35e167ba655e05061e7f4cbdd46b91961fd7219e9b1fd065395e232a71ae41ae52eb1)))
(br 150
(br 60
(k 7 11 0xaf2cc819390a325eb2cb7b8692269392f5904d90f594bb2d9ead2162bdee106af106a367af42f996598e225e3223ca32be164d90b13720eb31934ac41374747c3f8e2d70c65e91f36acd6258d9e7b84de064dd1d1f3dc56c2d460e24dd1c4d9270b33c2c5064992b45c4fa56634dbdd5eb9)
(k 7 11 0x7994e44851a24539272922651c2d32b314e7b8cf136f75781667b390834c8552c8d32951af489943106af7b90b43c8fb5d46b91966b91e598d75c8b99a95915eb912f29389590f320ca734ca44c4a5418834c913390a387857d0d0625c9ba8daeb93f81a539272b957a0c29c836788f63bccd785898831d652e658a31ae975c9845cce632b1))
(k 7 11 0x53a8c4c47d3fb2c419623dd4e29c8332d46bd0f25889b32dee3dc589198fb5d46b90798f94e2e56227c858c6b10aaa751acc4983aa661623e85c643ca624d4fa631963dd067f58b1c4654e4656267894d2ca3026cf2755c9433d2c51385889ac4508a156d070b1425e8830f2755ca6c5384a66eb12848bae50620c65129a1a16a1899fdeeaf)))))))
(br 94
(br 72
(br 123
(br 87
(k 6 8 0x1fc9b135899132ce4a4944d86b59cb686ad096a144a61715928bf0798995b859ae72a328228eb7ce66a7d97e21444ca39c8f5371b)
(k 7 11 0x90a5a85197150a33b93626d965fc94518aa529013e52948446c250a28d1b32e2a6b1097982853709659d42fcb3799091fe9ace49ca5cc31f211b254d6129cacd5a12ed343c38913136214ef1f699bc59cb9358aa0f53646afd465712d5284dcb48d42865cb49b42e2a22acb2fcfe99))
(br 138
(k 6 8 0x57ab49aa4ea312735b2c5fa0e891fe07159c1d3e484a344d5e41d7f0b17e1571356a362acbf8384cc4cc31cd967f)
(br 133
(k 7 11 0x494f341c79c4c57a8c7994a2e64a4052942afc7989f2cca32bd0a3fc5068e7fae64a52c8441d5641d6649415659cd60e753c82ae0eff296422bc599564fbce262bd4626c2e9ac891e6519542bcfe44a141ac8996942a520e102ab799d57f39)
(k 7 12 0xbf9c8ab90bcc166b9a183fa96ab25da70707f65a1232ca311f44e6a28da7419c83cd3657afc3797e57a8c92c2459946928cbaac847a2432515a15a51cd6725504cafca39f9a62cccb908ad28e1285468bf0f9469a63cc5195e6bce4aa1ae9b23eb30dea3127518f34dafc9a902af42871529ac40d7e0af9ac4d5a226ad27d9615f9ac4cbf799fe5b01))))
(br 66
(br 105
(br 132
(k 7 11 0x20e226ad22665a7c56906a33fc5432e26197134d891997134f92347c87a3e7f51c0479a364b5298385cc1d1b8f8cb21e8f91f65c04f31353fab40d3373f8de835188db5c47d5ab328679a368311f5691f3e92947cca43d1746d06cb4fac41de1e4f917143aca9a4dd434ee4aff1669b8519fc1de869f89cd55a7981fe5a9b23e1fe1ea313b8fa5d96f7)
(br 138
(k 6 11 0x41c0f2f73fe72ad1eeb312983ac47c9fe1fe9aab5ee9b2362527cac5969f0f79c8cb7ca940de579ac3eac420f459a95f41c927f9c89f1acb10839b9fdf2a3)
(k 7 12 0x94c2cac90b5ca523cc4fb2df2b12527c89719692a8d730115a21f2921ef96584dbe5e6f713e41d4a27a89a7ca38584d9ac870b9564fea38091f44d010967fa0c41cff29906359071e71f2fae45991b6b90b1ff3d4195f20d969f09232c837c85660e7f1bd72a3588519c42b5364f946492243fd361fc6f51ae42952e518308d6a3598ad23e8bbcd360759a90252a5c4d9467f65d7def39)))
(br 87
(br 133
(k 6 10 0x1291325194e41e6279052ee34783907a085fc960294cb47fa8e8d88351cd783c84518a3be9410b141915494f371a38a31f4b99a907173257f8a320d4b39)
(k 7 11 0x41a9c9f0acc8539589398092594a8c147011d4519954e147293dd7e1a4b9424a527c25280ce5099da8d067f0cf1fe12455013de72272f70b131c26364244252d58ca43f94f15839014548785f99602202653fc2422747588899fc539533fc1e5229d138a850e1ea710fa9c4dee0c71380ce547350a37b9358a8cf3dd014244268e7f91b9ac547a051c8e03250ad9aa474322a7bc6e5a9b))
(br 81
(br 103
(k 7 13 0xa720ccb504991e75940480ca41746fa188393be458a023ccf220c52a9a2468d26eb3014ca532110b2029b4ca527cc54514e20e2551f4922b46b28a711f4f21367115b79a9c7cb2ebe1967d2029b055809ad323e4590554c8b32d26a790f24d9452a94a5741ce49b90111379d7d362b480a6c4fa02bf136a721e43d2380b2c4e62e53e4651c4fbcd25899253cc7f9ba0e6b09)
(br 63
(br 132
(k 6 11 0x4a427cb2c3dee27cad20d628088394d0c43c8bce4f39e92110f659e72d4e5ee0caa732d6243e528ad7c46cf3af93f2535f6587bbcd015f93d080d0ec6a5b2e1f35)
(k 7 10 0xa55355980a648795980ae5292022945ccd44d6535f2529e8cb58b0e7e42d3d1f261ac6361f438a4ef92e465d7c80a65ef392164e4f97b8b92b339196f99e8a1a9c7cb2d621eecb41e52154a53cc5c8d3250fa5ad72cb80cb4839070552966b399689ace4f98d885d05293e4afce5ef15))
(br 83
(k 7 13 0x1473deb27c9479cac44b5f33d4a49ca5b012028a8a29726f9ccd457e7a809f21a6521a529908592047c9bd359c880a1f591874748c40d7c2026f202bf9bcd6128d0993b92340d01206f35fa6c8f89c95440e72b9106909a57f0b)
(k 7 11 0x47c47d966f2469a93993a16bf11f49cf337893c057e43c6f1e6bf27c3ccee658f35f95c4b93e4853927d7f5f30bdc0849956665c7d5a878b32352e41c388719ab2c23f3565c045c91a83378631ee710fa47d4738b2d3eb1))))
(br 77
(k 6 8 0x3ccd732ca72462e5217991b20279cb41ae6aafc2626246cb43b3c15f19c4d965984e4b98fb2c95b3de6f7)
(k 7 12 0x67d0d1b12d486020eab37bb2c598b333d5a33e362c483b0c5688dac572cf112424d64250758830ce5097bace6a631061433ce5a84a0d9e20c588f31e7437ba9d861e66b21c206be56bdd967f09c93980b2ccf5696257d4340c12ebe809f257d359c88b84a42f3079c25621330f212f37bb0d4e25a849ac2e67247e5a3cd0784ac4458f20f2b9909350975f9690784a9c92884ab68612d962728179bdd668d)))))
(br 60
(br 138
(k 7 10 0x9a91342c41a27354fab42ce1699059ab4cb9384189ac4d56ad26a41b2cfe9710223ecbb59254c4539131573741c268e3dca394792be64e2fc9f2b42a85797e3fd1cfb398590707f83ab44f95b090833e9093dcab399aa8c1ae41a7c8da0e919077fa5d5a07f56a5c9f65835ce4569f29cac420ccbb59022b441997399a9fd46d3)
(k 7 12 0x69bcc799963dccf2c54608d4bbccff1fe79bdc1bd233ccaacf2c5334511228ef3264af7b94785c9424eb14c87b89749d9e555685195ef715f0b9285190b33c7bd44ab399acb428e92a86ad0a6419e6cb4b86595a9740d391517bc95462b2a88ea92ab492a8d1a19e53ab4798552c4f7226cf568cf3dd969707f155ee25ca8ce59ea39a8659d43a9131f0a312ecb1feada28cb9a93592bdda709))
(br 132
(br 42
(k 7 12 0xad1e6f71e622aa165915136f7569fc24689c0489b3cf77984087f50924528f70cf1fe5a87408afa52f733c439fd4339658b313922b31a392d52a4629c59c0446b3e6b1320267a1c34e72a1a7650cd3968611e7179abdd5a970ad20cfe0c2f726a7f33cfa455352726510f8090179ac24545395b678873fcd6732d4089cb3c678fe69c5542246ad20219e53ca5019ccd51aa3)
(k 7 11 0x14a33cf7928cf3de6af314350843a04a129536cb0a550c2c4ca96cd4fe4b53629d13494899663dceb3546ab450cfe1137b93e7f1434d65a9b56abc968fa14325454a8a948a8a51f4ad96853a4a56a04cb353f820e4a81294568fa19f5f52cb4a14d939096ad1013dca79c95b3528b2546a8c56a723dd351e87bc9432cad7ba965a13596942ad11f1fd362952e4fb2c2732d3e844c8396ce50250a8e2ad3))
(k 6 8 0x8385abc5092ed311626c7fb4d354b88157ab43fa4e2b49f25c4b8fea1295a6cb1362953b69881296160a2a51f66a24aa11f652295f2a3)))))
(br 82
(br 84
(br 101
(br 103
(k 5 7 0x2344991b1311e3cd3649bdc3b89322dee51b0c4d82b8de9b4591eb11361cc7bbcd1ebf)
(k 7 11 0x41afc28a9f89849e9aff8a8993cc799168da131328e3e930f349849b1c972fcea0a2771bc1fe833b883379d44591e22c973a95eb653487a569cc5c9bbcc9fa6e09e99488abc5c999593779a4c7fa1e30cde47d2e26e95a0d7e758cbdc24c8b0ea9b065a684291a8b9da2e833784fe8e7ba0d7e214930fa8b0711d4692484351cca834f9012128dd7c7991648d178485756c8ba4e364ed173cd197ba0d1eb1))
(br 121
(br 88
(k 7 10 0x11b2b11e91a0288d149b90624c8f14688a0cca2fc8f11e8346c8446d2b389061c483a685f9fc8f22283328b323c5f91e834451b39069d1447cec3f90e4b91e34cf788ce4e222339418459a68487f23e361b4837bd366f19)
(br 123
(k 6 11 0x30cb33b90630c9ba3e95afcff390c3111468cabf3fc842febe30d07352721865997e2febe1d5064295136d366e42430cbf3aa0e6b19)
(k 7 13 0x2265fce483a23211216992109f1359a4c51a4211947ea22bb599fa1c37c4c0de559fc85662a33713f90acc4fc4d8e23a9aa6e224ab511724de3a156433f0895c9599bc6d7f0b1661871f518b331e262cc3fa3ec311e659088e9322ad443f91f4ae8e2acfc44cff095fc04499368984de428f127136398621c8f30c4787f3287f9ba26a327e8da128ca6d7ecf)))
(br 131
(k 6 8 0x112a3126b32fcb9141093a0c85661227f0fe835fc546bab2518af1bc83909394857228cb9112545113aa0d7f0b26e2cce228c51551958a390d1c8dc2d06b1)
(br 136
(k 7 12 0x8322c750b33ad1c459a71f132486ce458c7162909166995eb310a29a363dafceb0b08b4797e22dae1627117eb915e51e37137db3c226bf2ce421dc63a6cbf2ce722bd3e0bf3fc848d8fe8cce506f70599625fcfc93bdcaf3a8b34589f9171f49e8b01)
(br 141
(k 7 10 0x117273472322c4bfa0c545f842d062690b3c2fe2a28cbf6784557e51a0c41a3d63090839d841ced2ba683688f2fe9a9a8c3419fe722e45fc4c5fa0c5198630d075b15e11e9363986132755f8bf419fe824e5371364dcee256cf47895cdd7e13d3a932bf41d044ac838acd632f7)
(k 6 8 0x4d47bd647b912512027bd0440cd744acc48a027db0c1fe2a26541808809fe16283016789ac65eebf0f734ce26b8d73686f0da8745d06b1))))))
(br 72
(br 123
(br 140
(k 6 8 0xc2b32fc20e6aa1ab413283132a7618a720d7f1b14d9b85fa0d099aa72f310a9b9412569fd364245c42cd65a265350db419c9352369bd045986d20c8f4d2662acb)
(br 63
(k 5 9 0x799a6ad0ee45d06495395349cc5d5a1dca720d3226e8379b0c20d3210a9ca0de6bf)
(k 7 12 0x34c8d96be41436196663cb4e20de83698bf3e51b3925a14e419672d698ad2772546c244b897358d3538d3638389a632cf346be4495f315286698d32366b090ea799333959859906f94e446c4bc7e8693927969c484a3453b4d875b1259da82a68578f34694d4eda72511a8bcd612494ad0b392c5c938e2991f2f3968cb1972742e2a69)))
(br 138
(k 6 10 0x929394260eb324ecb16649d1965a8c10759c2e8226f0729acb8cc845693542d6649d97130cb8c840cab28e83392371914e99859093e4991f24cc6c41c1cfebf)
(br 128
(k 7 12 0x93a16a32568f91f51a262fcfe24abf85d048583fafcaa651595f879afdf28d18e519e6658554c86946c8451865d64ca3ccfe1e6b31515353579afd1b091096590979851ce42fcfe2fe169932e8232cb307161966a30b6abe6b79835bccfe1332593afdf32d)
(k 7 12 0x8ca1c3590ea731c494cb10726632a790b0c2ace246871236965654611a79ce509898f311934d4f4d50642b312544cf33f88ca64908ab0d639c647f9cbcc2391acb53afc90a260d783a244dcc279c6441e8244932ac9595189f89ce42664a4e49cc64998389da869f47d3f79c856622453a648384ca9de7191e61e689928a74cc8479a2641841a64f3538490e463a3aa6a64ea40c41d0e559e75944ce57f0b))))
(br 66
(br 132
(br 105
(k 7 10 0x44c79c5d1b12d87a265644fb2c65bce2e29c57cde36b11865987527cada693946c1d4de4fb2c9cc1d631f1864f5135984fc6d0722e7ca6b3958c544dc87a273523f3b10717568b3929171073913b8b9fead22e9dc3d964ed3545de6f7)
(k 7 10 0x4b4b92fc3cd6247ca76193b5fa347b94e3dc46ac5860f6f7404388b346ac54648d2d142969fe7f57d0c79a2e7f91b162f3538cb1feb1162a78f9231074e4cb58cee2a45c8bbcdef190b965887b2cb16194721e91c046597ef716246d7ecf1ec838bf33d07155191b454a1bdd5f35))
(br 144
(br 140
(k 5 8 0x8a9634104cd0495d35ef1b1378a883132af85c1c53962133411174d7bb2c8f8c785895d35eef3)
(k 7 12 0x2b2511ee15ecf81d044793922506276833cd7e3cc53906f761861bdc7bbcd016389ea3e67841a8def415c9fc519167b9111fd43270ff4c9153dd0133cf3101af9014cb1d7e5ca6c6797e6390134892bdd3b0cb46eb2a6b3c88962f35ca3447943419035988933c9f404f35f850e0641daeb316651afc224ea67a0c49606a157850a64b9126898af81ce49f4043dbcd8f0b))
(br 156
(br 105
(k 7 11 0x2221fc9f8ba0cff12b49ebe7988332e2ef90b12561ae2f5f79a9c518cb14244972f35888914244972b183c7c0ff17519414d5622c5fe46ccb21e32d378ba8df3151192256644c3fa8d720a7ad8fe6b924538de3fae5630b1722e536538a722f455995b23f4565827c96b326ec31e646495d04ea1bc7f8bae506f7)
(br 87
(k 6 9 0x8314758a027b87db0c8367d0c5092d2862233c5188941bdd01a0a6a7f067a0c43afe822cca735c28e066bafc67a0e5a40d430b07f29d7e859119e845d4ec32cc444ea8ba0def19)
(br 99
(k 7 12 0x5f9fc899622c4bf33e062b45fbccff2d2568fa1647d25ad89330cfe8c880cac46c7d19b184d8feaca17250fe45d62f99699c2351942e7a2356289a2c136cf8997e44cc324c5fbcd631b13624c8d13e5f99e9bb8935166264a21ccb350a6c30962afa368a07527e86733cc9330cfe53517186599975f2644467a58bce32f7)
(br 81
(k 7 11 0x30c35d7e8913e3cc895fc2c32d8642c85c0d7ecf03f8df3f2229dcb5722256658c88a832d5fc041fe5a46a3225a8d9fd0b46682b123242cf91666193b5fa273596885afe3642d17150cfa086f27ccf22abfb884dd045fa368a22e8330c79906bf3f8614f441ac49b8a2438834cc5632f7)
(k 6 9 0x8723e67c4c8799ef704d65acf8989320c46a32a0b2deeb9045d2d3fa0d9eb111e0eb1b5392d46c8d9fd06071a1a9c504e246a32cb1271623ad0ce2156323fa0deec3)))))
(br 138
(k 6 8 0x30cbf8da0e0835fc2d334107bacda61a6b128f131eec38d8d365be429d6230dee20d7e2c4bf838ad27d0f08e69ac4bf26a43e82a6bdd9719)
(br 124
(k 6 9 0x32cf310e225471f0c711ab3438cb2cd470108d4659645e228d85e571afa3519798cb10f53906f369ac420d8622f11598b8d0c25e1f5f22f196588bc4495a1ecb69829cfec331c61b4de6f7)
(k 7 11 0x23e892c4f71ee8384c99eb9a19fc2cc95a1eb97ba6c4497232deed313e569af0b0617ba16679623dc7bc5c588837b8c72fe16f310657b3d122fcf717f0b4c9170833f93685b3d73112227993219ecb4944959f115cc04799173ce3e1e73d0a779afe1645cf30f388924888b3166afb0cbf79985ee42c8745d3b07647bcd6319))))))
(br 132
(br 54
(br 105
(k 6 9 0x32cad3cc65871535e64751756a9c8e88f22e9d9fc4f1599e9629756c7c8790f6593729a96a4b3b45d5a4ed1779bdc28e761433714658ced5b15)
(br 140
(k 6 8 0x1eead1963dcb1568f779b1c2b4f3638f32b56211f56cf4f765a5c45dee4dc21d5acb67845e72832730f19ead13767bcd62a3)
(k 7 11 0xf711e5c906a314623d13638f35f8a32b4f35899423d8e5fa84538d6588b161867162f36381ade67b9394959ebf162b3518cf14e58b0cc719e588a69379cb3d7ea3afa34226f36799646c50ab4cb63879afc5fa2acf51a6c30cfe2b5397b865a1d621fd5e2aa96a1c65887569e6f70ad43ac58e186639fc639ac3cccb908d6a708fab59647d86f714631de656ac52f43)))
(br 42
(k 7 11 0x2b4f332c8ec7c3fc54569e62b596f7236659e610e45ab4ae1e681c0479b3e3ac7089b3cf75c867c94f76188b853c3e6af72e5961e6c71e6cf32c8095f679f21e70129ccf9ac4c67a1c1439ac3c69c7d96f756a5c839258e8c317ef9476722fc7f8a843e6a2ce873b17ef3808f311a69cec6597e19659c5d07391869722e4e66b157b88a8d28311e23d96c327223481a263a9aafd9ea3)
(br 105
(k 6 9 0x96ab4f321eafb2c6591d7992d56a9c4ed39162ad2ba0e28e3b1f1e64b59611ead15acb2bbdc28d1357859d2cb18393e11e45cdc57cec89cd55b15)
(k 7 12 0x2e4798b183b0c9eab229c8fa5af7a1936cb12e4d913469961eead3cc4b93624cf78cb2ebe1e64dc04cf8eb1c658938f8ad4e4f37b99e32e2a11ec32cccf0ca4b90e55d0c8a887589ee23ccb67c64e22e4568654551e2b5f6c31e6bf3f8b333c79afd36226ad1f68390147b0c2b562809eeb329a3e67289a0241e4abf46a8c5694e16689a0f2d0ca96d0c41d26438f747c64e24950717ea314689ab4feaf))))
(br 138
(br 54
(k 7 10 0x858bf3fd0426d9683c842b5625f8bf838918879dab48787fcf55b410a333c45bfd5b4d65c6428d622654231ca14d88b106af15eff8c8b32fc2c9624cabcc7858bf17e89b1c6197ea30cf638cb2cc67afd469b11b5791b1eecb638bf1eecb51c642c896678bf44d8e2cc41afd470ba0ce417f1f5193617f2734e4a1fc89b1c1fd5ab109963946bf8d8b12fc5f95b1934d96f9)
(k 7 10 0xad28d3617ea3236af858ff29658c1da61ee89ab42266557a8d079ace44ddee3dd5e519350a39abde364d45fced37838939ee22dfe83d3597190af5f8d392823c7f2fe6e4d4d357ce45fc95462771910e8b90f9db4d96f9))
(k 7 13 0xb314ec314d65c643dd1eb9024ce5e61ee67a03250aa8d9623cccb1fdef3924e3f8cb29dee996182ad1e4c9e635a9c79ac4659321ad1979bdc46cf74788d46596235e6cf5ca5c859ee67a02589011ee67afc6599e819aeb117e59820cff41589267235cf30a2a0ce4b308367996b18c90b17ef733c938fe5997f014c84c9e6f7404b15ca8c4787f0a323e066b8d740cb30b9c91b41e3240481c2d32af))))))
(br 138
(br 88
(k 7 12 0x859a651c93a688509f0fe20d3e4790ea33e9e66b39126919fe4e50a41c91d348da0f353087facc9aa46a334c4d93e48d46cb3cc649c93942939534b0cd4f2f923646d361467f26e9b34c4dd1c8f8d39ba4c8c93769c8e9a1d44b8c0c6d073f99457d466791715b4dd4667dc65a5d453d47718ca14598a727da6519e66b09)
(k 7 10 0xf21e55e519233910e7b90941d394043f9a6a751b0c17522548cb3c89b23624d2365aa50b898919667928e49a47132728cbde9a991ee49492abcea2047ba26914991904194e7f7ba44809f61027f9b94ea36188707f61966f728e91a6b136389333c84893489fc28cd23dd2319122245260fe790fea34f848c7cff10a488f27f438550f2a367cd596f9))
(br 88
(br 66
(br 132
(k 6 9 0xc31fe47cf923f4d48d47431ee8f92324e9b190f7438cb45cfe6789f21c65b3eae21c43b3d4e1feb3236cf4bcd446d2347e762731f4f62e24d23a69232268b90f8dcf487a268bbde6ad3)
(k 7 11 0x16665a364e85a6a7907bcd4d256488d9463997353cc64234318ff65989654d4faf91a628c9718e8f31888a0e69d95358b89767ae442d473fe623e927464889fe8d15925a227fb4e8a28c4f94ed321c34d3e23d467d9a90b34d451a735248a328e22e3e7bacc469311467d3fd0c59883989af2710e678473ecd5f24d4ff19e33cc649a5c9d9358b8c6a306b388319fd464990729e5f47cff4bb4d7339))
(k 7 10 0x889f32740cc725c33e725c88f6392f351a631c974683cc7d4724c479464b9a723a68c70c2a313b8fa5a91a5eaa234d31fe91a5cea46c7545c2269f69d2ca1a36838cf32a5c28d020bed328c97468ab1468bbdccf328973a9866b09))
(br 123
(br 124
(k 7 10 0x63a34989d433cf257cb346c049a95b24a59a349298e619fe029120212ef333e6a24ec304bbce6b510a1a1cf39ac05221728d08124d363fa6a46c050b2d10a9292510e7987b67c4e6a2bc4e4fe4f2143fe8665a5ceb09)
(br 136
(k 6 9 0x614049ea028d0579a7453c945638d324d727511a264ca27ccf9a90b92831e323ca341a6b3309a4b942cb41d64e03fa4d72754d672a9)
(k 7 10 0xa903ace4699434955e61848cb117848d396a32c34883ce5b190ea33e033922e245e629d861d4cf65c250a46479232910d30eab33c95140523391f624487a8d4e21c753cc246b689c5d660f3899858f0913721d4e21d0630ca88ea8363893083a19e67559833cab5165aa51b35)))
(br 103
(k 7 11 0x5792e51cd48891a4f5f204dc4c2269b3cae4eb1114349e7a28c89b1e02f99ca142358e4b83aa5e7a4648d519517c842abc32d1711b1b9e88d89a5c29cc2a39ac248ea6a88911222754d9116584ad2380c455926a88a469b1117d88d53b0d0e44429d1b35145889324d48d81d9e68b113aa6c46a4c4291d22275093328f29923a8da284b9d412e55a8a366acb89865c4465a3546a9)
(br 128
(br 132
(k 6 9 0x1e4a5a272d24634cb389a3465881518750eab33c89128ca911f4b94b549463fe6a52ca392acd1b1d)
(k 7 10 0x18e61947277c89321cab20457c872aa366a2e421e6a81127498fef92b27c8afbe596222d35ca350b3924a42848a042268d42ae66a1960d24c9fd8e27cab5c9e6221ac659fca30659fe9652d27929e421cf34991a857ccb43286988810f2788d142aa7247c69d2d13a2cd51a4c8b3246cb13985a7c32cb3a2865967454c869d153f4b23a106c788a1c51622b49391354f92745a08b346c4ceaa9))
(br 133
(k 6 8 0x46499132c72229a88d42ae49a8469332517246cd5221727542ce42354e499511fe2cd8e8744ceaa9)
(k 7 11 0xf908d3e5965cce4a09f22268d264f99ca4415643d464a428ea7cc2446932235464390a17284c4ceaa909aa44a934e26518d32a28703cd15527ca13131a65491aa36589cd454b2a44091a475112128d30a8d860b9888b97c8c3262f99ca1412ecb3a8857c84b95440851b0d1a859ac248885b4dc872151a2228d32cc33aaa67aa7)))))))))))))
(br 124
(br 98
(br 96
(br 142
(br 156
(k 7 10 0xa5a1c3c8992048d5fc0c29cf35592629d6616653aae1f1f0d615e9315940926ab3c8ab5fbec204c729cab4c8204795799e935a85295ac714abf18eb316633c87418409849a8dcd32f8a52057eab46843afc29499459260c35d1ad0ec70615287949aad4313)
(br 174
(k 7 9 0xad2bcab11a8facd5913a2acb346863c7e96ff15e59a068c8ab2ce3e126af2acb37dcbc2469913a55a360248c93acc2ccab469cdfe494fb1573f08b7dcbc5591e4194f4381afc266a517e67a74998c843a741d55e1f59e935a847ce6ab11633d0643b1c9d50835906c705f20c9e43aac43acc27a0650d3739afd1b13)
(br 162
(k 7 11 0x89a947d87b89abca714e7da26ab11ab31135596617e69a3c930fb23d26af2cc89aac9f4b1373ed8e5f9373ec41afd562747fa34498bf4ead5672704ad6467d2e02166539575952dfe11a52c045290146bfd7e2beab29c51d6f52afc53b3e2673)
(k 7 10 0x11363966185568d166578bf52811acf8997e73558f45295e20c8f1cd6626556550b329d3214f6f3fcb214ea52acc244cb329cab13b50cf38196593afd022ac2f87335acc106899cd020ce21c0c7338afd1a9d1fe53a5624c57a55f61e44792675059a3f4b558c28d8094b1ce26b5))))
(br 146
(br 86
(k 7 11 0x872cc1398dabe263fc7f9a50e932068993731d0623c21d02479a526cf166a5a069c850cb3ac9271f45c93bfd0e29c4ce069397c2fad467adf3989aac4ec499071722e89a1d5e22d8e45c45e731f44d56a5)
(k 7 12 0x4f51e34a4d5e5651311f3d11b899a446c9640cde23d1b49902cf538a1559391569b91943d754a6d0732267f99c39b5d420e64dd062266143afd4a22e693fd6606720e273905fd763f0155a342fccfa294a29cb30610ce73a28aa52afe562ac535ef4515440d7ea580845d13a290352a9c52afdae9d))
(br 154
(k 7 13 0x1f417f5d55a3452a746395659ab456a571b02fd575d3e829d0e7b8615fa7455a368a1e6735754b1909ea954e275664051f55c3c3e95e4e85facd1a13946e3ea715a53b3c978819c87d19ead8dabd262b419e5fd143da875d80a1e2fc7f7983c83db3c7f2097cbf21e97a3e879ca341850e9d558a18bf97a1c6388d1cc835fbcc798bfa78e610e7d17e8d9caad4b13)
(k 7 10 0xa2c5c55c3c24d5e1e6935395624d4235cb32ad1b1315a55893ab45790353b5c27556f3ac85789d53b5c499562754ef3a285591363ab50f17e53b5c8998e2ac9d1cd5d40d4e31d6f0a720e6f035fbcd4b19))))
(br 138
(br 86
(br 151
(k 7 11 0x64a6e271b4b88323a2ea4c49879176269b4eb3c6ba26204794e9135aaac1e4f77f96a0aa994eacc8985ea6c2f4f2b37f89b214b50cf4d9e50208528a4c36b24794789b20c5463ac923a934eabc2069b20e6e23c45937238f8b55985d204a52be26c7)
(k 7 11 0xaf08e9fd0335d5f3716a4d51d3c861a0253caea60c93cabcf79ba3c3c91f44d6aab032bdcfa8e91f44d4ac718e1694e974aa1fe1e4f747abcd22267bb1c9b90eaf52c946388330dee2d4c712624cc65eabc4b94e5581ecf33509731d1c42b25360835314f2b49b3e271b))
(br 141
(k 7 10 0x614e51d24a8fb242c4b516a933269a2fe3a24ca54ecac419138e9133dc4ad8648d06bf4ea6411eb129c61926af2745794ebd95913126af0af3eac457af50630c58b3c47936534bd959f6272bd89abd9285)
(k 7 13 0x2f4639470fac73fe9a5eacc2ccab3e8ab8e97a791564ad0146444afc52bdc46480d054a5d0fa7959a742cc7f9e57a44cf72fc79052cbd66538675fcac3cc053a5b48ba76a516a24d5e5582bcf79ba9aa141a022adae20c579a6d7529b448caa809ae649190c301206919a638b5c2fcc2c952a751f25)))
(br 90
(br 146
(br 86
(k 6 11 0x47c3cbfc7fa2f271568bce48f98e5799e1e5568ba074b206b4cbc67bdc5793a05f4992e53b3e3633d8e4bc4093946a4f1f33d5713)
(k 7 12 0x14d23489b3c57b248b859c5e56167176487bd749d809270af99a072f2fc1250213a87254c2095d85679994b10e55a2f59ada34f3452965fce63a8f089a1d4e558a724c47aac33e3681903ae9769a23c690f78b8ab29e274546893c4d1b07b8988fae9544d96621d7e26c44d9ea73d91f454e810e9d47b1c4eacca715d97a3e538811e51eab272bf0bf4e89d53b3e3af3))
(br 142
(k 7 10 0x33cbf24f511665397e6790f8f8871029511e11f4ba89e446afc5faa25d808a2d344688d5599f3989bcc49c791a6a29c8ff404f30ab33e022cd2b79d447da6f39a587f97c639564bc065e19ec7116ab11b1b1564bd4433e3633d8e4d49310e8155ce626ad)
(k 7 9 0x4a90f538c729c3269aaf1264b94ecf89a14808931567d0f629cba42a34248ba9d89bcc9c8f37b939978ab3de361ee97acccf2ae1e1028707b24e36af31c4e897a049d0812085f3ec6d26cf0ce22c9e33ca73c93943d2f43aae26ad)))
(br 78
(br 162
(br 121
(k 7 11 0xb329cbf07923cf75994f1717e48cf227a4a8f34f48c53d4e4bc8f59bde2f250a72fce7011662154e09242a9cd610aa743842a9d2a21e47acc42a9dee133035fc641274f1cd5659867a9c538feab3d88b52c1bd6655c9c5397e733889349c539cd32079a79bc408de3fa1e67a9d0b13)
(k 7 11 0x48c29d0e14e599ae2625e7facc80a9dee23289c9c6ba9e91c0d7e51d0135c39c74f22b6bf3dc5fb5c4694b010c2c914a48dae64c5c5f8e21ac87308a72cc5f9fe7348cf31d47c9410aaf9584094e5ea152a14e57a16262657e44c2fccf95c95ef1b))
(k 7 11 0x2062a94af3055bce268d889bcd4b3515624e339742e97c55598fb44e3644c8710e4bd3230cab21d2f40c642bd02c915623d865992e13255cbe0679568b32fca70d629cf21e48d29d7f0347c438ad1672f15659d2cf240c735fc0408181ab67a978995fc64a5c4de71d))
(k 6 10 0x44d5e44d4f1b11b31e26ad1665391314e8f08d89b1d5b3d15a8188706ba0464a3d5e34cafa2cf45695e2048f5388f59bde2e18ead1a6a708d2b58eb30813255a1931b5eabe2725)))))
(br 138
(br 86
(br 140
(br 141
(k 6 11 0xf7254af28c899eec71467909327d96639868507ba5ca3648c33fc9bc8c7d8c333cf335b69542c513639867d18e4ed0aa50ba899ee3dd8625e9933d9691)
(k 7 12 0x2cc8988f2bd675308f33c9d246af9e9237bcdc1ef376189d3dd66ff14a7b8a589b1c7b9fe1fcf72c58ecb1355189d13acf052a151e7f93aaf648ab2c4126af4089347835926af7fa147f8ff2bd26911223fcab264aa9d598678fe911263fbfd9620265ccc5293a15562b30ba58c8c91a6a2c47f528cf64c4d8f2f))
(br 77
(br 99
(k 7 10 0x274819fccf1668190116681c965e6b206a989d9191f1ac7f33c91a76962b62ccab010a5426a691c965e8712f5984ccde46f707f5295610655a0535678cf274a25a9394dd2319f2f25e8dc9d420872065e9d13a42b3d9313)
(br 78
(k 6 8 0x12b44c89c6d1112f44d56b50579788f1af2f49815d632f55acc9e9468988ba065e4948f83b966272f11f51a271b67833cdc84c95aec9)
(k 7 11 0xd71fcaf33c5799f2515e244a367cbc22692a8d9e28d2f57d4c5996a24ac91622d526b333ea607964abc49acc51b3e6e8f05aa4e567da261267f27d1f6592b3ec9328c4b9f65088564c4d9f1b064c966e4ddf624c916592747c7bc944592e57cbd66ff089a3f0958966488a724d6aab)))
(br 147
(k 7 11 0x14b3dd4f079a59ef1f15347847b0c58acd3b2b2560fec78994b3dc61cad1e31c49a26ab0c72989d47b0c4e8a555a8e3e1e47f9ac48a4cf71fe23cff2ad229d5984eacca36bc942d61e12d4898c551564e98f4f9289d6b86b89959a74ab0c950966c789cbc30e5630c6787b9dd86a38f89bac5f60fe20d3ec70a9d1c9335b3e271b)
(br 154
(br 63
(k 6 10 0x2ac89a8c1ecab8f858a7b337d8cf2ae26c711b958a34f4328f2f78f847cad1f4dc9526ea37db0c23e56186c78f9ae4dc67c6df6c9031c7d2f33d46324751f6cf8d9fe27d8ecb)
(br 49
(k 7 10 0x4b9e4479fe47d134bd8e6b18e59887254a36191328d569d2562762621d1315f2f5988d9feb50ca7fa459623dae55a4c12e792a863a74519e4fa53c97c4e12b125626f6325f1b8f8c74dd5346df62accb13a4a8c7579af2f0918f9377dc6e26cf)
(k 6 10 0x8dabc2c4939b92f7f8754bd3ab3043a8e3e1271f27e367fb2c65a3e116b17d8648fc97a3e64a1d6627c97a1e26c70b163aac518519271b658af23e6ba8d9244d8ecf)))
(k 6 10 0x811aea551cdc4dd8664a3c8faacc72568f8af2acc789cbc6187bb0e3e2c425586a37d8a3a82bd31e271b0822a8d248834a8c9114648a4c51b263644d8ecb)))))
(br 94
(br 105
(k 7 10 0x4f9372b12e5793f132ce27e2614a57275139789b14a6b2844eace4a9909d92859abc4bc9d419fe6e09f3fc6cab09f324a5928832ce5e9d89a8c59d3e44c2e92b3794a64cbd0f2b91312ef72267f28b0f39955284979eeb327c48d364fc05fecb)
(br 147
(k 6 9 0x1420a538a756613a2c29d8089d92ace5e13abf8da645585086f59a7626284c917efb04ea468e64c7e361229d13ac90c951d4a46cab275231f04fa44a54eace4aa3)
(k 7 11 0x11309561c7c978a51e626274ab14a4ac6e3ea3035c4d1f4b81a8aa9925546cb1f667941294c9898ff1666791b3fd7e914c8528cf48cdc16a64c4c5a9931f4ecbc2fdf6244c98fc6c3241ad931397831d1ca50fe67b26375f518c91feb516b2b12395d54898b5326367fc7d969b)))
(br 90
(br 105
(k 7 12 0x10f12759c4491a1e7fb2c29e3649d2f46d1e10f2f23d972b13e535292ac4fc6c598d72f519291934d21d97132564f99210a9b29ca332c106568f2aca536847a5428cf721cab47a965a0579e5928f28c10e51b252b47a953b25)
(br 77
(k 7 10 0x2570323e95cd47f901639130c749abe36850932fe5624e6e0bf1f2932b0ab2ccfb01888c72ac43a9410197db5265d20217f2b529929d92a3c4953a5f9015885d27592a323e46c489934d2e8245274d17e87a5621e036d3e9395349c8a521e4aa6db4da44d17146873243398e4aa5e89a4e3acb)
(k 7 11 0x44c4ab3caf0957d9661f65f8fb01254f7110957d9338f953958fb0b11269557cae368f058e231d4a8bf7d858e3f1123a47cb33ecbe021569c8cf8dc749d13a55a362be727d89a8c3e87d4a91d149589f546cb09f8991b638f7598951f48e8fb014ac95c6c4f99248c951e46cfb11f88c048dc4c64c954727)))
(br 78
(br 136
(br 105
(k 4 6 0x24eb309927ca3a9567250b3978b330d1f2b)
(br 77
(k 5 8 0x31c3a94a48e3a80946bf22e5890f5283ca3cea55acc11f254ac95a7afb579232a652a8d7ec9)
(k 7 11 0x2ccf70ab59cbc2ad670f166558ce3d8b347864a8cb1146bf8dbec28cc32fcb33e8872ad4a156a38ec7c20c7da4d5e18c8710653b3c67a3d8629a67b0d7e25e4798d672b18611ec38f861cad1f2462a7014ace64192529a8daa72b405868f24a8fa8d7e4748e9c44fc945583ca5b5b31c0419c8f5888f5fcad6727)))
(br 141
(k 7 11 0x266263dc7bcacfb26a69a331323c7d831a154d89a4aa364abc7d9eec319e8f8c733df628efb0a4ced1e4ac7d3e26c832148f6486b07d61a0c990636785561a3e56b10c94d89f24ac9399234182a8b1294ff2b6191910671106619fd32133191864c94b471324d6271d23e8995327667a04a58c850acf1992b2428f1f9384aa447d2949aa76558ca7d46bf)
(br 146
(br 105
(k 5 8 0x2c8f252a3cc70c94ad1ec31465587313b52d472e9553223c6b86f4fa8d4ab3)
(k 7 10 0x29464abcb317e2bd92a31011ee5fa5f2b59850afcb30bf9ba2691b5d460d643946c926e95b0c28c97bde023de56b3206a9a5e9d8a9a965635c911325526c1c4d61c5064da9646bf47c6423d861864ac8330d4a8f1ae35d4a5248364a8d7e29413f473fd22630bf33a5e5525630cf22957e8f0de5f9454f9492651752a8d6727))
(k 7 10 0x2c48992344e4e20d238cafc14a879c42e8de55898558c9190df2b69acc8f89b8989b20c508d61752341c4d1f35d622ac991564ca9464a471906f648815594a4cc7c31aa664850512815587f52933135f88f1bc8ba941be26698f78ca6566a3))))
(br 101
(k 6 9 0x4de5a46d933b043a8c850c24fb1e7a4bc992373b96c6463a6c8b835a165a1bcc7095d565e873692b3e92511e21d3b4598410e8f31e5a3fd2f1257fced1725e4ddfe879ea1566d3)
(br 81
(k 6 11 0x47b5c2361fe4b3b45d1eaf04f5928f2364c9dd178f91b7db0c1bd366991f888f723a3ea048f93b80a3e5e34c45d3b479764ab3139495ee1c5123f87f4cafc7d87f8f8369fd7eab)
(k 7 12 0x1a648acc1fd22bf0bf24e31da6b3968bf0c713d9dabcba2a691afcdb1905fd4c61b1e5b2715630cb3264a992b35e7b3b2e8dad347c945f98e598af23ec7438fb47d5623ec331e4e096a15665fb1d362ccd7043d4d1f2b69c443ec8c9a692a3d5e11eb1133136388f26e8fbdd861fd1913689b1c3f8733887f4ca457f1b)))))))
(br 94
(br 146
(br 105
(k 6 9 0x45c0a3249bc6bc8e8a13ec199c4c13e5ac9cff60c044ad3625d965986f1fc2ce5217c608a5a2acd3a9f8989b1fe79b2c4f8cb7face12f7)
(br 147
(k 7 9 0xff0b945cff59bdc5191b2e52228d6a2369f106a360b3c608911732d2d4558f759946c18fc0430cbf35c7facd322ac89b5c27dee8facde622680d0c44d3e5facc51e031f5188faacc335c4fa8e28cde7facd829d)
(br 161
(br 132
(k 6 9 0x2149712e5aa9c799469d25225c91215724e9fef70ab182b32fc8fa8d3a214ad28d4e26ea309fa38ad7facdee8d137182a551cff53861b04f328d3a28eb94a456a8f373fdee7f)
(k 7 12 0x9d14ec109d5f8c332c2156a4ea6def1b1824fca58fe4fed2156519668daeb042449d5ccb42acff528f748ce63f0116a17e67a97454e8a733cff60c0c19e912d63613e59a36912d5ee1926b9e64a6963de47454e8a710a7b94728e7b92ca54ea7c25b3c8f89f29c9da38ab529fd8313))
(k 5 8 0x28445d1328f1b6787346c284e7092372d7ba448091b3fdeeb51096b92e818cf40d469d))))
(br 142
(br 78
(k 7 14 0x12f2fc5fa5e65294898848fb4de5aa2d1cc94a92d47d4a9188fa55015a894c4e36a3145388cf16b0109593aa31f3786ba7cbf47c999193d40496c7d4af313e1bcff5994e2d47fa850e2d4a5518518fb61c9c95a266bb4d2ac1)
(k 7 10 0xab488ab5abcc3fd221fe9b5ab2c4a8a3848950a5559fe29495399fd8228ccb0bf23713659469b5aa9c55855bcc979fecb5a82eb2d4a8a728c955aca452aac0ee5994eb5438d330ca74abfd8301051ad4519966e1943ed221cd829524eb58d8b516a6589f29c8fa26a3609cc08d39b04b589c6e8e4dc89c6d92cf))
(br 141
(k 5 7 0xcf2fc99a8eb126679a86f719612ac3a884abcd36a1c7cfb)
(k 7 13 0xa1bec19ec11ee67b2c589ee2cd3af395865ac4cf7dc5c27432d72cf196f7958d72cc13b2f598b9a1a8cad06ba54a54e956c10fa28628da6855cb2e030f11709d64cbd39519e61822e5967992cc9468599472f3cc9705994661d8e6e55ce50f09125ea59b97301a885690ab905aa4652558ad19659946855cc046595a214c12b66e304cb94c26860c12b68679c064f1f))))
(br 90
(br 142
(br 103
(k 7 13 0x11b4052b26687a731f12a50d1e6584f25d5afb0e60ca39a4c4892a9f25e3663893224569d55617ef328c525613eb04ad4ec4c0e69d40d3718f1f4ac95a6e4b5593268626ea32ac051e2068f28d7f2712623e0629c3a95663ab44ab04f332e3e2b45f92a49b04cb7d9090c9a1c0e4a1e6659cca88a324d0360a3c4bd26ab8095113ef328c2553e49b046095ac71829d0c149aae268d)
(br 128
(br 105
(k 6 14 0x14544423d0ec11fecb14e3591ef313750c9547c9c26e8f2ce4ea31361233fd3e55a1c9d1ad374ad1e658a313a35b05674b28a6598313)
(br 77
(k 6 9 0x9fa5e612eb2c498baf32965f9464bcff11f27a2c943e903448730f647c0cf21473f24e2267d9ee5f451572d30c444e9fe639564ba06ad)
(br 70
(k 7 11 0xad30450e226095afb182770f2a89828f222569e689a9c4e9511e51e4b493a5f4525f515195156851a267311f0315f4b65f270de28d1e44d3e6113e4e84f558a31e51f4b60acc92849e8a798895d2bf45545e611eb308f28a742cce64793a6b60afc9488f2fe8a52dfecb)
(k 7 10 0x2bc8f2b4a332c304f3638ea0c2c10c2f34ea7c9791f79a4c4a88f2ccfb979460893dc44ad30626ab182568631ac93478a323d562b4c11e6156795688724d834b15a2ad832f08f4493aa35984e8d6c113a52a8d7f27))))
(br 143
(br 147
(k 5 10 0xad18e55a3cf315679a249d24a24d5a60d2c9509d888b360afc1571144925254559953aa3)
(k 7 12 0x28c51aac798a355a4c56a4a43e229d17e5988f3cd5623cbf21c95256976593921325445460ab31e263fd9751498a6ab23fd11aed0d3a17e8986151d748994697252478bf7f8ad44d573953a347f9566598e3fcab5385593a47c44f3126cb28ce6274799473f5452d07b6395649889aad4f39308cb31cff18ec92ac3cd2a9d29d2e9b))
(k 7 11 0x2cc9b92afb03ce5f432bc979fed34788f2872f59c945791a13ec169c4c4aa264ac65c4da6a70a312a5fb05f626cd39288117e4fd1c4dbcc1dda6c189840d1abf0cb28da628ccb46c4d4e196fb44c51c9c9792b44de644d969b12f3fd9695b4d2729))))
(br 146
(br 105
(k 7 11 0x111157130c94ac47bce22306269d04e54535a62938b89311e53a361223451a76272908d42a2e2cd0944e8e45e5629c4cd2747c4453846a151f097989b29c7facc3a87584a3c478a323d669d4fbdc13f337b8b37f84fa6c2a6ac9468d27caba1a3c4693e55ace4f01)
(br 77
(k 7 12 0x2268d226930932acbf79a741e6a53265a3ccc92cc7b2129cbfd1a46c46e27274991b0852b53f43538649e63cd574315a558ab79c9d3b1f0b37f8f66588d4891744e5623c57a153e24c9d1fe4ba4e849d55a51489d748514a9714588c9de6f71274794525e7bb1caba192f0af275993927e9c8c72ae5b43166519e623cad55c9e3f01)
(br 70
(br 161
(k 7 11 0x4b95651ce46596651b24f323e44e52a71461e7111e7136582e4ea79c443a9e70959bdc21cc989b3c09f35acd824ccc94ad1e2fcb30f6a713384a3de651a74538a71ee8f3fd9627c5594a5ccbc7bbfd665f5392d32d059b06b256546154b97bd763f01)
(k 7 11 0x46c89b3c276267994b59bdc246731f0f343a02412222fe362fccf3de125722289847d263dc4d9e1ec43a3d1355909254f744d4e17ccf18e4b94f1f23d961ef111971309f6095a47c25673319e5f8f74051e44c51afc8894d89aac4e8ab80a4449bfe3e1ff1f14b8fc040ea79d162227c8f8b94d7fbdd6727))
(k 7 12 0x5a50926611eaf8d8cb84a4c5a63684b3c9ca3605ca4c97899d59e47e02ad1661822acf71399a361dc6b2fc8f2ce129d0bf2ce0215ab37b823e7347946bf0f328e3eab1e645d3e55acd3a1ac51afc8085d9695a1cca34ea3d9e44c7f8ad89912226b32fca3146ab4ec7c4b4478479d4794fa7566f717e514b959856acc56946ab8fc04568f34e856a1cd65f9170ad4b49da1a571147b3cc727))))
(br 128
(br 136
(k 7 11 0x598ab7dcbc2ae870f4ac558538a7a2a1cf313e5991e53aae8629c5391ecb1ee97a56b3206bfafa3443eb640cf325eaba78b9959452e4979eec721e97aae869b15347855a34a298d662fc8fa78cf162ab26c2bace862fe572707b962439570f13e4395727ad89f13ef30fa49e8a87102aba188f2e656d3)
(k 7 10 0x10e6788155ab4c11964a54631cad28ca66089a94aa355ce44292e32ca3122b32ad1a18e51ce463a14ad4dcbc5593928c42985364bcab1232946a4ef3046a156623e8f252b39c8cf2e4ab56823686a308d59cbd821a63199e8519eb911a58ca5970f))
(k 7 13 0x32cf32fd0f4451b2225fa742fde623647c450f65ac4215961672725c85798af5691b32e1ef708ba228f93849c5d1acf065adb398ba363048d94388ccd3a2369f58899c448ba359efb12a558a3658ad3043392256992cb3cc2b56632ca7519e75f0e62fc9529d46304ada1c2414ea38d8f7798f7a1c3d1a18e55ab464a8687a2ecb46c949562ae1ef34da4f1f))))
(br 86
(br 146
(br 78
(k 7 10 0x227351592e66a2e63285047c0447ccccf8cc0c3dc7589a3218f198e84395443994618a1439d6ba102911fe47cd749ae430d0e106514f95655b4c9c818b91731117303a18599729719e9ec0e320ba7b99f431eeb335d1f93cb47ba0629c9b226539926b0f233d928f09f2acf27bacc32992d79a86195625d4b4fccc429230d659a7d2f1f07f61bde8709)
(br 128
(br 96
(k 7 9 0x11912710a63c0e328f0c7418ff658711fc855388708793b0c52e4e81aac93a06cf47d0c428f73a98e55810b5943c9d393ddfeb32669c87fda4618ff31d0e14739559fc558ab2baff59a368624c5590e21cd647b0c1947755a8c3c95646ace4f1f)
(k 6 9 0x19ec70cb30dfe6387bb0cfe28d569107b8a535d0d8e0aac73c867a4448b1c48972639ac31d2242a3c488d6b38c885244ab2e45a65e7bb1c59696a3c9e3f2d))
(br 103
(k 6 10 0x226c746c50a444f64e24f17465232d0754b84b90a759ac24444297132790942cd51910e4ddef273a86bc0c44e9642cd44e62681d0c20d1f3890e9bc9e7ac1)
(k 7 11 0x559fe96a4509156214ea2ae4ec10910fec1a1881b063244ca330d2d4241d4fe1d66ac18f89b9565ccb450e5a3c91b0904e5567fa185ca14a191e6bc0e32c19ea9c0ea3fb1e268b842b1c63c5e5a4ec8718ef312e0fe4693d8e758491749c2ce4f1926e4648d5c8a510659a358f3d0ff46e6a1867f2351927811e7facd1b434650a1feb3939d582f7))))
(br 78
(k 6 8 0x2333d44c4ce2751071a892d0d733d935181861849b5d93514b64e950c32ccf221ca36489bc051f9691f44c4facc4ab252f35)
(k 7 10 0x9b98ecf26e52d8f011567f9866588d9fecb539654e444e3663d459e0a535b1e02912a218e559e8545466393c63996978fc248c855c648d278ff93889ce48cc0d4e11b135953d10347a5411a49c4e3609f89cd5563ed13639d59e5745598f2d19e598b37f87f9d4a55587911e752958f2715663c0e02c1)))
(br 78
(br 96
(k 6 12 0x17f0147c808a19e6bf399fcd314e18f130c329cc79d881a9de73d358c7106ab24a1cd039ea9d0e2ac55c7d4640c28e4e81c0450ce71f5fc64558d74191e0f3399c4389561574b39c7d7e8d)
(k 7 11 0x30c0d3a8a665e545e6b31011933d30d1e4642a9a72f30d3205d9793f012a31f212c3799ac478993cc8f63a1c06b3fc7c8fa3d864b49908d97a4ef310932c7d66a30ab12393a652525b110bfd460654696f3808889e67349e3ebf))
(br 96
(k 7 10 0x11acb23c65bfc8c91ac70ff3b91eab036985038c9192327340d2a466263fd37272710f344cc21e6bf44ce67f8f82acf3a2c6454489d1632734e5039ea9c1e92f11f4b3f8734dcab0e64dcc72ae4e7f968bf4dca2a3c5fbfc5f8368fa8735b1c9387f2fce64dd334fc539845fc9c8eab8c8479fecb08f3fcd6bf2ad1b01)
(k 6 9 0x44cbf1e62fc5997eab31c65bfe731f07f4ca4a658c779c044a8cb9e97e11a4db1c4b92563a3ccb046a266e55a8e3f09))))))))
(br 128
(br 98
(br 96
(br 142
(br 76
(k 7 11 0x2b2b31a659a3c5284852fa39e566c714aab0a9638ff2754e11b5d1063ba742a845c9c8f9debac7077548aacbe4eff598530a7210fa418a75d559745f88b6381a47947b1c4592741afd523fc9d53c8c4795223ca9638791dcac83d1e6962474390a26cf5387729ca1a0f2114367c4d560aed663e5d147909bc90bfd6673)
(k 7 13 0xa714553c6423ca2a26a72cc44c92ad8c8aeabcb594a4c56aac559191e526a925231d9e539595684792679549a41a44793b190e7295987b3fc699fe34c438e6ffac9a4a294511f52cee52cbf4728aadac9e5568d28a2bcc72ad130e647afe921e689d145597f2740caca26122595f9ce324bd21106bf46552a5))
(k 7 11 0xff2ac2cd1a8ca741cd664990ba3a472d13a569452642fce613b2181c669a52c4846b4c8639ae33034e65aa519e5593a15d4397eb31031a57eab468ab048c8d47328d255835a4d4759a665b290af2d4fa1f5560ac9e51e2453ab30ac9863215b593c94b28a44ebb5934aad1a0639acbf968adac9a5391ee4b4e69cc643e8bf4eaa54b35))
(br 121
(br 150
(k 7 12 0x1171f58a9c8e95a15b1d4c8b2a2d622b4b142b1c2048f6788f618996382fd1394a344666a8e88594a048e8bf44e5299538bf23cc725e5f92f2fe727ba05661cc8ea04474d24ca3c8c8d2c752a444948526a8124aa58c85997e59244558495fa06520e71d2265fca5320f756b0c4cafd929d12f07d5599f132fe5249c9797f298e93927213653967132fd23294693914524ca56226c4bcf747acd92b5)
(br 142
(k 7 12 0x2265fa949939825e5fc945d52889a5ead40c642cd2b938bf818bf918a72ace699a8a743c86197ea54e85fa9461975561234c94a55638ad15a69095498c72264ab3cbf91a644fccfa5a265f976ba1c4ad126569a499132a5a2aa40a723d5a8123427eab15b4940d44f209fc952224d765233d52b5)
(k 7 12 0x2344d966c92267b94b166f72fd92a9064a7452aa63e192ad2a464a76275119246859a26c956897c7d132b55216a39c7d294648ca34a511f6188fa3c855fb253b451025284a54e9111353956b54697b39059a528d2f5222b27914b1904391e615fb244693205f9869b1952852b0cbf64d153a2342451b2913611ead59b256b25)))
(br 131
(br 142
(k 7 12 0x25c0e699539560ee998a88d11e3fd32b3132ab2b52e2b55e7925211eb3252af2381dd32a711e47c8f3fd32b339a449488f64881c647915e56b248e2cc8c8bf4c993031034c99321193152e82ec6411e8d59959559e4c90775587753913485669939a74558d22e88f1754a0c639a5c38a1c8f648ab0c96996655d2c59855d44bb2f0f22cd93213baa496913ae8ab44cbf8195209343abc47acd92b5)
(br 150
(k 7 11 0x1cd2e4ed4d478712b556b11622c66e204b129557390ad5589d2451a0c24893b4d52963190539ad3a9c8b3294e61666f46859941559e49110e9d3ba645793b5a824cd340cd6af14ac32fd3a23c9d0c34ea966ec911a1924cc844c9cc89a422057f034e84096249206710fa5891b395a8b12fc58a42af0b1a3897db50249992b3429132fc25966bd17e215662fc7153a342fc9359a652329)
(br 138
(br 100
(k 6 10 0xc306d162978f2ad47accd31a623d5e2bd4b3715e25d8625da62bc9925c56a3d66ff0af2fe9a30cbf1de6a2a8bf15347b0d4a9d)
(k 7 12 0x55ab41dc854e855c4d5b19055abe9a2b411eaf308ad488309753b4d8c854cbb4128223c7b5787723d174d54a941e485174a99b69a1264bb4d5ab11192e92217e59a44ce45839accab2b456974f26992f1cc19c7752974379e497c653a2ce9d1dc89925a5d4e829905f9669122cd327532bd))
(br 146
(k 6 11 0x8d264bd14a1fea72aca54697b2114e529325e859a34ad102bd9ca442a28dac80e6bf21d1ea58c8bf236524bc73103acd444be3210a8197473acc853212140eb2af186a564a7446a5213aaf2cd92b5)
(k 7 11 0x4ab241a6952fd92a90f28982fd4a9d6489d15ac954d449488529456a06325a8a511eb1274ad54d144688d0a7a990ead2f5021627d10e58ab48d479132c489ad55629caf14e57a44a92d6533914a294b111e42b24fa0f634c7b43b253a29cab2443c9921750e9d09159a151a123293257b21)))))
(br 86
(br 151
(br 138
(k 6 10 0x5d122a51fe48cff1f962244226c78c9854b4d12e548b10ab45a9477350f254c74bd0d618506478812f53647c47cad8623aa2aa68f282a6bfd66204a9a3d9ec9)
(br 150
(k 6 11 0xbd13a47a6ec90c95a85ecdd5e294b12644296ac9478994eacc23d222069923ec94eb0c4989b4dcb526eaf40852992972d51ecf0b19a93a2351d5aaac475022328b5894a204a548d32c7)
(k 7 10 0xb52a433e560f359324a98f85ad64c92a6274517a54858b1d0a156815ace43253a16667b256b2518e156790caa5a4699047974819ac8761b253a204c95a849d0361b241a4993c8b330ccf64aa423d022ad1a5488727619c5543acccf64ad68b1d)))
(br 146
(k 6 10 0x2b28f34c4793ac30af30d3a2ccc347b244e864b0d1e63a649aa3aab13212f411e67214547ad49d64849cf24c9929d0a9c9d561671f64ad539aca1c4893a3fe2a232915297a4666af7)
(br 156
(k 7 10 0x898f258d34588ab31e2654cab31cb13cd0431ca9246794c8c7214795885d0aab115e23caaa52f49190f156cf89d4e83150918ca1e21cd33f87bc64792d59e1e489ad68a33c3ca1c4699ef72c51e122832d4479e448a943cac58e2d444d4556502589e55735)
(k 7 10 0x8f87a268fb2519034c65ee89aa42759254a265645993ac92a63e0af30dee43b24a98cd141233c9234c8c32bd93514e9510f25155164a1ca2c4d5220559544a90795799e33c3fe8ab343b256b1d08ea048d18eb13c8f71224b879638974ec8d3219e87a9f352c4294a24399ef78c89b18620c9b57a7434cb37ba3d932d))))
(br 146
(br 76
(k 7 10 0x4747fa348eb4c9691a8eacc5065a8eaac235a63fcc759a1420c8f6198e2f52d5f91d1fe8d5383fe42730bf5ece431e5e7fbdd66910484ba8f618830bad75583cd2c4654a7f91f3feb32111a3bbdd4e11f3feb2791034565e25f5990974acbdd6630c40ceeab20c93a068a9746194159bdc40ea28ac8d7e9d)
(k 6 10 0x5a93b290aeca56b1d0f21e5565987969812d66794e88e9e56a8d040d2336c54c24852d4752224e6d04dc76735f966614e89134a945781ccc2bf06330abd3a33c46d144ed64b3aa227495aec756ac9))
(k 7 11 0x59b1c59a444b8b393a0691a8a2acb318645c8e429d0c311647954ba1fe63954618835fa764632430d925d1fe638bf31c47b3caa2fd3b2390879186c9a2aa40de8f598d75587d474ab2cd8e18eb342854e7281afcc70be93fb291f44d7a819c9eeb348859bdc20d7f234ecb49682cdee3c9f41e45916661b25525da68544f2a91525d8e88330c619065288b0ee8364afcab1eeb34e87fa4420d7e59a757b15))))))
(br 94
(br 138
(br 105
(k 6 8 0x1fe559f509156a30ff84c940faa3255561331d4e93523a3e9673726b337fc1c2748fa4648ceea9a6c3f93a64a7dfecb)
(br 147
(k 6 8 0xbfa0a6427546c91920a9d553abf13ab34ccbc2951248c5f8aaa54c83b93ea554d921329d2d44eb25fecb)
(k 7 10 0x47cff15f2f2b40d7130b2bf978bf3245f9929d0a53baae3ea31927fb2c48859abcab3fd5a24a978a733e473712564a75463248fbfd969b1561f47bace6e54c9d648bf2ccab9c8ab2cc599567fce4c9568af2cc2d51684d4c5abfc0faa3968449533fd052222caf5aaac1c51212aa3648a30a3359666384a760e1534dad4448bf3fc1dcb32f1fe120d61fea68564a759735)))
(br 146
(br 132
(br 105
(k 7 11 0xa30f71355cc3cff4d84d946b93fd974313e4d89f26dee1564dab455c1d2a2e44a90a7f51c7c438c115e5c9fd2ad711243cff439461960c234a355aff7bacc5791f51923136215471f5c8af1362a7434bab5fe6b)
(br 133
(k 7 10 0x6b9fc9f33c2acb526ea3a75ae27419d3b3759afc13a4aa7dae1aea1a1c951fe6b5386b1fe8759b04578d68f86b59ab49b88190ab95f84d94eafa18912349d26eaf26ebf13b0f598811cc399724e8772ba14a58abae9063ea3)
(br 77
(k 6 9 0x91a8c2165e2fe6e1ac7fbdd5a43d2f1ef3747d46b324625e5ed72067b8ab9791f4bc8712e4bd3a5abdd961730f47c54d37408855c857a15034ecbd462e45596691172a31ee48c35b25727fabd5b43)
(br 70
(k 7 11 0x35cb32b48f92f59891c7cb39ba8c8394e3fd7e12a5fbcdae156391a451184ad0ff998872fc409fe6b83a1497a1e7ba8d67350d64a9ee2ae5e27c41aac5593a13ef721dfeb36084892eb35684ea9c15c9d97acd4743)
(k 7 11 0x1124a9461acd7428bf32d434e9940d69728d0a2fd3ac91ae32c448d68528d66b50cb9786d0a32ca74ca1969d648a998651994c9153839e6d79a856a5c56abca32a252d03acaba9d2769784ea9cab2bc7a2b4cb7fda425e7bd366ea9cb425ca365b26867f)))))
(br 96
(k 7 13 0x7f9a4519661fd4e28ca18fea7328a72cc37b0c468fe1666f69a653a47ca70c343a255611a6914e65a3e12f448d28d59d4410e3fa9cb399a1f430cb4f8f759b4c559961ac5aa1d67277fd6452ab2113595586b2b28714e59bddff392065653534d0ba5869d64428d342e9681a4442c7a428ab469a6d20f78fb4d0bae86b8d69f29c4ca8c2cc83559ee51a467329)
(br 90
(k 6 10 0x3fca504dcbd975902ae6a69c1d0e3fd7e2ad47390b265869b2ca38e90b34ccb48ca44d96634e0e25c8fa6d961ac4d87765a7546c9)
(br 78
(br 144
(k 6 11 0x1865987b6986d79997591fe5287340d2718c289fcd31fe8daca6434c611966b8976999434cca32d1a6dacae44d84b946b9698819ad1f5f87f6587f0414c972d326daec9)
(k 7 13 0x8fd64cb28243e8e8590f979fe3286f17eff8e94a0e26999421ca32fcde2fdfe8daca6423ebf798bf6594125e6551ae40d7035f8bf7987fa3e871fe8f9ac4ce3ebf6590351b2441d0b25e8fa17710cb7b8d747d7e5190397d05720fe35ccb4da946995e6588fb2d7e13665d0c418fe5947c6b51ae5932d))
(br 72
(k 7 12 0xb32bd0255d047f9568d10642cd6a30ab3f91a2eb3549e3e0813fcabba99c51a2c819ae204ff59abe16bf1361b59656d662e43fda7674d63ef7072558cb7f826566ff27234cf344aac136f734eb2b91e8a30b34cbfcab04d9acdab946c844e502282505e68955890a174748c8f92f59a168106b2d86b598bf85d05732d)
(k 7 12 0x892b2528af7fa6411a7b9a6f314acb11a3f9a6994b87f0fe9951ae44dd9212f47ee226e834349c57c2c4a9ee1fd46d35c84dabcd326e3ddfea517e2bc47d36d31fe579a6b37b8b33dd46b99c8f72bc4bd66ff09b338b37b92d25ef75189b42d3557ae64285))))))
(br 154
(br 96
(br 148
(k 7 12 0x492240b330a7c6590635966a32ad1a4482cd4655a34d3591ee28ccb50c216a7079081ad46959689f2aca3468771acd72bc89aac2be267bacd6a910a38999615f1383889a0eab2266587f1860ea33e848eae83a7dae0aa24ad49b9464de0e8d59827cea8d14b24ad68709)
(k 7 11 0x2948999eaf0cf2466184a8c48445c7eb250cd784a9c1fccf5188919e3fc254e7305998759448a70fecb16f4fb5c4bcc646ace129d01acc6698919ae42cb4f8c35782548961d0c428e6cb5384f93b5525e7bad44e9213dd3e8d59bfc14b2da48919c830c1c1ccff130754188d274ee2754f430fa485133aace12194234ea32c4cb991f50d07ae986871273297512ab))
(br 132
(br 86
(k 6 11 0x2cc29ea74308d4890a10a30abc3e9fc42cbe6e196972bc9c8970c29fb8cb57207f96985571307d87d99546619b88d7fc744590a33caf19e57a166e14e8506367a5c12b433090aaf5c8af235ff23)
(br 101
(k 7 11 0x27c2e4fa123a9a533940a8c1ad722cd3940a5c5ca449481dcfa9b7fad40ca7fa6a741fc25e5e2cf2d3fc4d23a98bf25c7f54c56c7f519944b87f51b257241c4d9f4b322691d0cfb948a727c91ad5fe85)
(br 121
(k 6 9 0x25c5ca8c9107ba1a2635e469d051cde3a2ac3ea8e2624489a469da69245592f51a47391464893a205235a9744be261ae4616640c4ea609b2ce5e8d22633cbf91b25722fcd72cc6b9672148e6e85)
(k 7 12 0x44d232b6a79662be87291f687859ae4ab4b85cc4e722fc6532421c771bd67531ee1f59e3fcdd0b2f2660c63faacafa184ea35862bc9d1727f1568d898308feab6983f9734b11352e9a611221fc9297156a9a5339519290a650d06286af3194618d672107d50cb3948a31ec770b3994c95798cb35c8b39b8b3a9c4d0b07))))
(br 90
(k 7 10 0xc902161f1394992524c91232996c1c274ff448919492927592cb0ab04f559c44d94e55d651226ca309d89a3e9764bcc89a0e12f13659462b23ea8cd7948b334c47d3653b2dfe21e8fa1cb10af38c4c22e26f328d5739)
(br 78
(k 7 9 0x49c8596a42b91514857ec919212b61308b94b8b94283d98497122449928790c1c9091f44d215c8d323ea312347c288c3215190abf64bcc949726488921e1fe26b9092c9a8897a244f4feb907f3285142b2642cb)
(br 72
(k 7 9 0x1562ad120f49721653070d31fe525cb2c41dfe5590794859a15728d172558b9658a315eff0eaab838ad28c3f9073aaac5791f5f9461543fb4caf89ae68219651ca427d9656bfcab15a13ecb2b4d62ad7eb946ce4568b39c839d266e13979a255615cab1665584951c1c3fb2e52042abcab3fc1c6792f358fecb19e14697c7d1335ab5732d)
(k 7 11 0x26ec920f2922626da647d0f5190f44d5e44d1f2bc2bc928fa1ea397996106af29c1ec6b9666389a5c878a1ab662ece7f30a8e0eb91121fc519a45195f07949070571fd4737648f31363fb2c32992286a5c1d2f96a8c194c983abd73211465289f1023ea5c1f52e57c1cac8653ea8e5213e4db4c83abdfe227630b3899632d0ad89936d3136af11347eb644d0f3f891a1eaf97a8d7339))))))
(br 142
(br 90
(k 7 10 0x12451e5264aa271212858ab254a36981474394c0ce3071125845397e51cde12f31464389797824c9d7e56426ca3bad6d2f9489b29cbf7fb2c274ff1feab448a32aca4c2cd38488b09f274d61ccd32bca74a88b12547472964abfe52c1)
(br 96
(k 6 9 0x1fe9f2ac1a64211a6b3fe535506f539094e88d1a649cd3968aea7d1b47948a77fa54274ff2ae4e0e7372ae5aa5)
(k 7 11 0xa314699073116ff4ca941fe0e28955c1ccbaa8ab20f2996a442c893afd922064aca451b24aa84a9c51228d9321838aaaa27179929324ff192a565865a5f510af97891afe0634daf2112f2fe4e49d0b1fe4242c7f1665f8ff65c9ea2a54ca74469a62741252b377990b34c8d32432992491368590b9ba95466592d3241948d30956234c97fa555b09)))
(br 82
(k 7 11 0x4fa5f1348d1f4ec13ab329ea70f0d787a2615661cbc4bbce3e23f4115e619572f4ec5189730ca35c90955c3e867f16a4e91f4b844ad47991f65a76a220465a75164e4cb0b35c9564ecbe1e9b182b2a5ea08cb459418f92f2262ccd797d4e1f2726e5c9562acb328d39172858386493e5fa7440aade610653aac6b609372e444ca33faad5b0b)
(br 90
(k 7 10 0x5594148a24519471030b9b94155ce469a1611258d1c815583e90a60d1c8113b23b8c24659469b8f328cb0b2d3ac92720cf3689b42d5f393e82b70b34d033984903226a1a349c90a64c2c55946d3838519f5090a32cc638f8a387d6c49e8e64cbd960d72312284d1d8329)
(br 66
(br 148
(k 6 8 0x43c519672f2866996d59c1c84a0e50cd38f92f32c2c5a70787d1c29d8249cd350cc165c8c598a18d659db5462bcb334e0e2cc7d1a64dc240d6b34b8bf4d90f51ae596c9)
(k 7 11 0x21206b59ce4c90b332ecb0940d4ca69273795a0a39ca131fa393923f09408af0d284a8c9d64cdcb293941e822bcb39785393651d0428e4e2830f699bc97a762cf0b4eeca21e9b28e8281b591f15a83c2c65a830fa389b15ead0a1e2d5e42d7ea30d35191f4db2e4633caf1665f90b51c1c23489b4d2e4d8bf1bc879fd46cb1462cca3938b3469431acb347d0f4dcbd92b9))
(k 7 11 0xc1274b90d25cd3412365ae53a2070f48d83291a679835b4d43216b5a4642e9a615194d568ab2e43887193869d1e0f29488a8c7c64c0d270c9a690394c1c64bcd3a1475c66f090cf27caf489431a74784ca58295))))))))
(br 90
(br 142
(br 100
(br 103
(k 6 10 0x1354ac4c7db1c42e5a3c9164264a8f1036391e23d26ad23e15c896b80f3674de46d722292c7c1e68aa88ad96d0d1ea30a32a65225ca908b93a8d1ecb)
(br 101
(k 6 10 0x24f2f14649d0e21e5e8f04b871479ae761a68127e4fd1fa18b34febe4ad3f939850f45069a750eff10e47d3f51925a29272a65f29)
(k 7 11 0x2a3671a693d752910b5796669cec1ac9b579ae26c95638b324cd312a63478d31f634cd6c712559eba31caf34cd68f43c444a62657835a1c97a3d6624da7071363184aa3da627c7b15e6391e2be86633592634c599ae761c440d3626cd6c72cd0ead11e49847b4c9794540e4ad74e8b0a3c35d1e6b1a6585256ba76761c440eda124f69b49ca91034feeb070d781c9652a3)))
(br 84
(k 7 10 0x2fd0732c2ade6658f332c21c8f67a8d4a7119e55a520eeab29c55a4e0e0ea9325ecf4a596584bad0449ca5e65d1fe1369f638678be8f46ab44999e4cd3f558ab468ab44cbf3a83aaac6793d7f89ea5e5d55a2c3ab4e2a24c8b1662668753a341dc7d1c4ad4397e26cad3c9d68b11)
(br 132
(br 129
(k 6 12 0x1acb328c41c8f4494a3a94eab08b23d7e08725e5e37acc3baaca70755995653a3e868d24a17f3f79852d0e5e9b0cf6b8af23cada19434ed3d33e4a23ccf2fc5fcfde70b)
(br 75
(k 6 10 0x97851a96ce19651a94cf25e28e0eab3fe6a7114a9b1e683859cbd073fe4a5689d19e5996151a3ece8d)
(br 138
(k 4 7 0x9b0c7919fe8f8679c49b97b2c519a707)
(br 57
(br 165
(k 7 12 0x67d9c85a8c5290e224a755859946891d46b24d1a69c1c5f8a735cbf408d713e6785153e8d5fd9d3f35bcc1fe7152902cb0d34383ba9ccf50d0b5290735c41cd6bf2cc1e66b4f91f598af9ad7e28d9f67156598be49cfd1ac1)
(k 6 9 0x13b4dd4351ca1a77510a1b05fe3cccb0f346afcc7b3cccaf93e2357e304cb7f90b1473767d5c4d8e2304f346cfc42d23b3847cd6872544d51abf60a0e1ae53a046ba0e6b13646afde76f))
(k 7 11 0x933baac9b069c1cf3559269514a2cd1abf0a72bd020c159a353a1dc57d9d1e6b1264f9564790223c813fccf2ac3a8a3528a71d55743388ab10255a8c7f956c110228d56f38586b20e8fa4c75698538a742c53cdd468109329e6e7f8a3126b3b3a3c7f88fab4a31aef39faad1a4f)))))
(br 148
(k 7 12 0x20e799563fd0e7120e798d32fe4b5d14b40e5a1666bbcccb9393f052d3fae926eaf30d747e97258588fb2c4f54b24bcda68120e7994b50c799975db093f52c309a74592a34a393e0d70b34d260e67fa7c388e647a8caea251ac1)
(br 68
(k 6 9 0x799966326ca513b52841cf3a8a05567106326d278ac44c111a2869fa362208155bcc558c75291b25a8839afcb3081a3d0ea333c25887aeaad8359)
(k 7 11 0x1564543591ec113649cd32862ada74b1550b47ab4ea10e55c1c69bcc6988f938d38ac448592724f4520f1569ab50224e24f11049a3e4ef369855c9455ab4a588f2ce4ef3a8a043fcab9295a2ad821c455893c0d472527e93a07111273ed9e1ccd6c11665399eada2a36b279))))))
(br 138
(br 136
(k 7 11 0x6984cda7694e8cf2cd2724e8fb4c699d55a792a46987ba3e4e18c92a4ccf11f9aa4e871264bd3624e97a6cd3479d55a49c93a3e9b08f26e3ed34eb243c8589e4c616279938752c493a5eab4d8ab0ab589e455a25a6156cf10e7b9d47f91e55ac5527d27a2ad3a6489d0cb4ea5ac94d85597491bdd52a5)
(br 100
(k 6 10 0x9d51421e4eff13a2a67623d9e1526d174ff2759623cb313543936a356cbc2cd5a2b5521d48769c1c47a8a528659d44ea1c919fe2cca9a1e5e570ea51abd3623c32cad3ad149dc25a725)
(br 88
(k 6 9 0x12326cd30cf23eab2bcfb350d711e6bc266a35d524dcbca982bcfaab51952274519f5a70707d54848ec3492a64e31c9d10eff6985d2129d0f223d524bc979ae124eccf9c9f66acb)
(k 7 10 0x1f467956438fb47d4633c34e66ab89ab49c81c4facf8490956cbc3e9132cca31462249d29e26ab8488707d9c8ba1e50956aada7071094e48493b4eb2c167372ae5a4253b079a8a3063a250ecb4d8f705d1b4ab97826ab37f8b3639d4cf65cf552a5))))
(br 146
(br 100
(br 132
(k 7 12 0x9d4f4515461a7535c65a26ccf1ae7a0b93596655d1f3556a142b51e2b53642d2d1465cab428dae59a34579a68f35879ab48f9668d498a326ccb2bd3a42c8d67d2c91a5e41ea648c6bc3cff4d8469ac2ce5e9e9d6862b48d0f69d9aa5c85850d672f2bd3703)
(br 162
(k 6 9 0xa511e79887659d5361961ad1e7569a74504a0a5f1f136939a7113aab435ccb146cf4a4ae15c97ccc518f2d38f861103b89e52714b3cb4e228d)
(br 82
(k 5 8 0x14349c35c2c678f34e82ea3c7533d0b9ed4426d2743893a069d33d462a28d26c81c2cd72d)
(k 7 10 0x9d06b4b9372f2524ea8c274ff6592d478ada3d07b49048589587a0632cd710e99b4c40d46af308d349c2bd460af6bccd1f0bb48a323d1f43c9988f87a1ccf08f99bcea35909b34e1e26caf2ccd7858a8a7679d2cf2097659668d0ee6395e235669b978d7126d313e4991ecf4a85d23e32d1f35ab418e96819519a88f2ea7546b9))))
(br 82
(k 7 11 0x10b19e49a8ca193959a5a49d1121e42e664ce964ce4e81d653a2a3591115588765839bcc675fccc55c1d1a8911e519663dd37274359eeb3468b311140d1e9d3ccab4d8f333c798f33dafc969e655a8e16b920650d1a2acf34d855a8cf30b340ccf2ad1a8f2ce4786b26eaba3e073d85838974479662fe6683a3428c83afce61ac8f4ba766b09)
(br 70
(br 148
(k 7 14 0x4cd391460c2d347847996519a71f2cd1228cb35d27226ed31a71f14665982b3ae969047a2546c110e23d4739b69543dcff40d1fa18716994334c599a6f721e83a8cb34517e7b8bf998bf83a444e89cc2c59cbcd63052a20639a757e14ed32bab37bae46788f85a1e5b65e5b67e4fd0b50e062ccbf17e51ce451a1459a5c5f92f4fd664fdaea1c0cae1ee47acc7991e97b5c6b966bf99a0f09)
(br 136
(k 6 10 0x53a6629cb32acae939a7451663993a14e4e95b454390f0e73352d2740d57590699665fd742668f3feba872aeb289196699e65595d1965f92740cf3710f25fbcd3a2fe16304969e566b9)
(k 7 11 0x8733cab21e99d7447cff438c15f8ff296ab83ce42757e6092f18c85aac85b3cf316685ccc79c1ea220eb32fe72b90a33cd4e33c2d92eab478d328cf36b8a72fcd74fc28d666b9cd3925cae10e8f11ebf09f25ca779b5c7b9feb306713c97479661715be5ef36baae6621c43966ab5444bdc60f09)))
(k 7 13 0x27c26d0b59a4e133d1269d02a95e0cfabc0e133d27616049d1f0b2cea2b9085a9e970909752e129d0598b347d0743946ab9c8932aca315f0b5c8a714e6599e6b23c1e90ab384ab66a81049d3a750ea69ca68a169448f30b176b215667974569270f2934e9d57311))))
(br 136
(br 92
(k 7 11 0x4aa6c4da9444ce69f2ce4d9a6930d335c27cf2b32f8398d6b387a34124796483ca7d2f2fd1a1743e8f29f13e2f87b2149224c9f3cb2449c5fcacbe8daf98c27d0229c879acbf4684fa3583290be578811e51e1ec8f216a34491353aac2bc4993e4bd7e263264e29c9f23e16cf)
(br 100
(k 7 10 0xcb35cb312635caf4d827b2cb34b9f46599e6987b6b8cb266d71969321e699ac50d133eb3e8a732161ed36227456992925e8711a9765a742ccd333d5a4b8611c487d4d4a4bca19a70f1ee2b99e34d5b27a2a3c2cc59838d0d6735c4e8a22d4ac7)
(k 7 12 0x205567d0aa42883a27454688d2ce85a1a1617e55a344d91b4342e065145f12b2ba2e4e2acc79c9e42c4479568d10743e862369e3cc58d7c47aaea7393e822ebf3952a24428e21c824d0d02184309551a49c51c2c9b2164dac48d21619f0b26cba4920e7d9563ed9e658ba468e4fb29)))
(br 100
(br 86
(k 6 11 0x3da0f0b1a68786b24e27350cb11323d5e639ae866304bb2d3a2cccb35cec5989d6593548d2f63a1c4b8d34788f63bcc8f825d72639ae861e697c7d0b478a32e596cf)
(br 101
(k 7 9 0x25c8f09735d1457c93cbccf8987319f270e29787dd48991347c3199f0fa288f98c4bb3d721f484972a325c9b94a140cf519ad0a10e47c7e961731f0b951c3eba146cf43ca0c7e4e26c1acfa711e66790e51a352f61)
(k 6 9 0x8123c93ceca1a4f290d647b3c8993b4a54623d0b5781f52f292764be528d2530b5988710b2969c1c4791f4d88f26da623e6b12ed72168f67847d2e81038bde3e8f5984b9ac8f2cd8ef3)))
(br 88
(k 7 11 0x12e428cf81d0c11e8584cd4899af2723e29c8f21ed7a9a6e4d4a3a6ad726a8f5587d06d24c26533912951894a7655a8e6a0e6bf272ab20729468ab07d9cca61621cab10b2969c1cb4855c7e72848790ab31cfb39a08d723c42d14166727d047a06170994bcc1cc850f327b489a9cc9ac9e9210f9a9cca9a16122bf0f227530d349b1e7210b451464d8b27d10a9cc2652cb)
(br 82
(k 6 9 0x2969390a89182b918221e71226c13992e26f712050b0910f97887a3cab518ab8990f21f13a98ab0ab89a5e519f503390cb0e307449722ac4db2c6790b55a8e7341)
(br 70
(k 7 10 0x1534088794f4bd0f89c1d57390c13989bae28142847a14ad4ba730929689a5e19f136582ce5e899458221eb344d3b226ab83ae479897a459640e0e15c0ae5979a0f092e50a2db092e442d6d84a8c5fa1f5f035d3d438997f079c8b90731f54647d7f4713952ca59cd038492227cb35c9ad8329)
(br 154
(k 7 11 0x5599f494a4b9424438c618d9ecb0e26985d1c5570704917692146679f46122619e7dba847e4f752e89542a46522925d1c49721612f311328eb69790728d562b655c4c55cbc33eb633e5e43d1311e69c7cfb0d349c1d56a33ece442e4e33c8f8cf89d6d2f0933eaae725c43cd265587d91e6367d2c44d57398486598c44d4eab14b4bd1331b3d72ad)
(k 6 12 0xf332c274a755c1c248c24887d1567219e6b2cd1f7989365c9c50d5b2748f976124897247cb33e9132fe0e31e5d07daea069cdf5e70b11f7991383996d3))))))))))
(br 86
(br 138
(br 100
(br 71
(k 7 11 0x10f274879466113a5894727153959fc21d0a3c9469b23e9191687aa43a8a38f93d95b4c30cfe24cb3548cf246c730c2a6b6b31d88fd143f95248c8733e6b3754d472f0a9598632bd8654c21ea3374ed460d34b14d9ba8da7071462745198e59a147f851d9e47098c8c728cc33f95315f2328c518f2b34d8950a6a153b34a8c43ea62bc69b39e5a725)
(br 89
(k 6 8 0x1071464dcbc2e9333599620e97589ee1d49921c54abc9797bfc3de3e9289b1524da1c4b887548871746b4d8fe5ec7)
(k 7 14 0x12f41c44d4526d5e27d0f25f1921e7f658cb15e1fea70769a7441da6ff226c7097b0c92a8c9b9b8a31472541cc301d516319467f119458c6870aa21cca9fa2b2d3a1364b858b2d3ed37f8c326c8b3dcd30d3b3c9448d134598644d372f63c7c7f8873dd3d23e99cd49b030cce6a8b6389f24e8f9fc93bfd96fb)))
(br 88
(br 140
(k 7 9 0x9cc8c47d230b369bfe733b0b3a99539ccbc9c88148c69bfcf3410479784e9464783a721f483d142cc43b2d3a2a6874eccf5191cf33514609f22d46794789b9e55648c856394510744d2f9a92691c253b4d)
(k 7 12 0x7facc23e5ea32741961171f11e55c3d467d11e553c9451542ad46799c831a8ccf25e2cccf9b98f2d107518c32cc67a8c8e7984cd45053244423cb388d24f3270ff6587fb2c4ea7cc73e91128d0708522d8ecb8f82ad3f2d0a31fecb4f9e566d3))
(br 136
(k 6 10 0x579ee699849ca641570f1028b61855acd362742653acb1325594b3dceab3938991532a68f3a93255acc2763e47b0da6790c74394626426586ff23cf224c9933cc331ccaa9)
(br 142
(k 5 8 0x8f1532b1531f23e4d93254b1c4c8f2b31a654854d047959c1c4bd322941fe2697a658e505fecb)
(br 82
(k 7 11 0x63b2c4d844d8f5115393a46829912d4d89b8b355840a2d8f2d9ac2411f2f3085588fa69854654c4d51e8fcbcf74899628caf10e7b9468f122ff2ad664e5411239e84dc8dee1accf1fe274d13622c9b4ccc38f867c8cc34791330cd659cbd8f19)
(k 7 9 0xc3156b3167090478ca5e42443947191567959c1c3c843dcd2241cfb156a2c7d462accf0ca42a1d8e21cab1567959ce4918b33edfe09d91b4e5a11e4e89b2758f2308f967377b95397bfe3224751197271f63fd96599e42a5662cd23638c72cccf81cbca28ba4988124d662043f9743a9f68f99f2363c4e8299))))))
(br 146
(br 89
(k 7 13 0x24c8131c24d1e63a9632648ff204a59ca142347ba947ba66729109c9e426a79479260f28f2ae23193a8444ea790f2ab23210a87ac8216b28cd34877bbfd1ac10f2087429461d4f28f2ac3590e21deeff468818c24b9d42969f3a9e41e51e184977f8974fa363a31c429228729a1fe851848d9abdca35282bd0a4bbfcc710a8728c10aa5a3c973a9e59309102206121518ea12753c81764f2f3dd329d)
(br 143
(k 7 13 0xa323cab1fe55a7c439dd1ac10659a675306221029d08f2ad1ac1ac9e41e66a52ce432c67b1d2249d3a9911aa1a16ac8619e423da6559868d8ec242753221485b054a0d330cab46b062215d46b05399aae4698c73c8a598d2330c3192f59c31d2cfe4db2c51a8a546b251696d34e89b30c9712ec719623d0b67a8c18485518851d53bb3b4e12c9)
(br 71
(br 161
(k 7 13 0xa524433c7988cb41a68d9ac244ca744e522296994e8acce4879fe4f84b0c3a8850f33fb0ccf408b914d3ccc3095289122240cba7ba7532c70ab84a720f2469a44d4eb1906946c263a1d4559693a9e442885ac9a42ad1a3aae6221466110e7ba6a6390a4d546510c30906d6195651ae47b9466952b042bcc734d0a4752d0f226cc24c90f12f4dc44ea4393f454e8579466125c21cc61d49f69a1612c9)
(br 179
(k 7 11 0x141474c914660a346490f60855c1e72204679fc790cf428fec91868d84cd45589957891946af6493340c55c448d10a81a95823049ace47991d84c0d861fc91b3c4e8d6186a9a64fe3059f2b63c646494b40c84a06cf60885206309ed8f0b10f4e5823043cae6122e495a96c18894b4e5322e54506942cb41d4f242c2592d3)
(k 7 10 0x5c8c3222c74c8939e43a98443d1d95d15929d0c78c8a50f3115c8611e41ad8e1a5a68564cb430cab15d9a8d3a5846b4d0a69ac833c6b28e16a511a3ca5b115c842a6a8d10a81a9632c1085c0e9a147378e86128c40b3c40c64409e4429861848552d828d9a92f29633d0b3714b69c1d9309)))
(br 53
(br 179
(k 7 11 0x1929d3fc3059e232c9578f369ae48ea223cd2d64b1c489fe233034e861a86ff608991228d29a27d3a7b9471911a4cb4d0b5ca9c7f8579fec969857a749cbfd87072726486919e810f29910a2153ac93f8ff4689921e7fb25a6cb)
(k 7 11 0x172cf30c649fe204c95cabc4469e4b592c71fe12b40d4f31abd3a26418d4f64abc48b3d7206184a944be069690384b258e9b1464f863a5c25e124e9829fa784ea7c69a5c64a8ceecb1962653a305fe28c4f902528792151b3d13fa6bdd72a7))
(k 7 10 0x13ac95789d618c155848aac9f3258e8315e1ee916784aaaccf2958e2e4c71e45787563c244bcea43a75929b0f27b8fe6794d3249d4f88ca1264a750e32464ae410f2764a7546cb1359c90f3fe12274ff6587942469156a56088d14af728d72a7)))))
(br 162
(br 84
(k 7 10 0x11132c4a8ca930792a8ca9f06544d3e65a6430d1332861a55138c8c32cc5988ec708329cb361bfc47ca1bed8e9f3c9d4238b3478c332cb321dfe8d0a3318954bca32389b24ca31468f678c7114519949303ee867b6391ecfb294328d134f996c9)
(br 96
(k 6 10 0x12d0611551b590ff4f8ff1a68f24e7fa7cea29623cab2ce4e8dac9e40aba59a4599567f9851b091374ad1f44c494a89ba568f945133a861a551309528d1e7fa344aa2651a94c211a33cab3cd664f19)
(br 132
(k 6 11 0x7918e610a563c0c9d86112651b3e5e81b2411ab3a58c92867d8c383abc3265ec7192a5a8cc20652365e810afa1b2606471f628e3e25d4b83a7c28c9da58693252ecb)
(k 7 12 0x10351a04b309f3599e2229f4c902c70a34787f638a1a5d0349caac913e30c9f3a84b8c29f30ccb24e819274f996818c859c9c21e4ecb4c82f9454d4ec28a4c31c23d2ac328c879384dcbe064722644c31b1e864ad1f44da69f0ca5192e30b2d929d))))
(br 132
(k 7 11 0xcb24685d0cfb41ca19f61466183aac79875a183ad0e5ec71825188f2ccfba582a89da59e4324caa33083c9d447a34c954cdc1d465234d614b619d4a5aacf225c791948d43bfc469190a99b9fe790f22972d30a06811fe8d61879a04756384e9fea911ed30a9a1b1d92951562bca3329922451a1ac9511e7f9574b30891b1d2e174a1b1e06a5)
(k 7 12 0x206814d4409e49913b21e6ac926a3251e25ea19e4264cfa1a32954d433d2ac9638750caa344c3a932638c78c8ff468d331ccf64a56baa907faa51a31cab5d4f213e47d1e7f98e9515211a3ad767f35031e7f7593a06a58cb04639824e8553c8979566125e3214367b1c9d64863c6431e32c15289bc64c10cf349270ff034c89749c1fccfa1c0e32c719e1ac26c819ee86cf6392713e43b1cd34eb252b2d)))))
(br 138
(br 78
(br 136
(br 84
(k 7 10 0x14af71868705b3eac44393220ceabf18630d2a7b847b2d621545588b23d331d0994191ea55f99442996479274bd3232cea32c993e8c3264758e9e423e9b638fb26d5e0832ca95455f841afd321371f15e61becf62c43a923418febf6591d246698fc8ea5d1ec9)
(k 7 10 0x6194a2fc939a6c343849d7ea355a241867f1965198e92156bf1563aace4e0fa95a92b14d88711ec308f3a87d58956b3699e4555415257e5052d1c5662fcb33c893a3ea33dcb112b61873599e5a6990c38f8af288bf3a8bf4388f32cbf11eaf31865ac44c9964789951afe4e5551f2a68191f6591e51afc4be060d67595abd3608765ac5a6c9))
(br 101
(br 100
(k 6 10 0x2a49384bcfe554c8872143b9061dc8720e4e55073a9a6d4a10b3b083429d4418fe166aa8f91f4d10647a6552bf08f11e3fcecba1f68323d0a194848c7190ca7f10647aa4d326e9ab1)
(br 88
(k 6 8 0x1274644c8ff48d527d0bf27c459073b54a94ab92f319094391941e76524b8c269735047849094d89f07d47cfe796983f87fb99e4655494525e91c244d93b4793b47d2f23a96334d)
(k 7 11 0x116c35faa40a3358485106b30ca34d0a991d23418c8a0974bf17f3b09f23cba25c8f7b88f5fd3552a50574c6b32964e17e59a44a58c9a61e4bf1f47b97ea5548bf17e59c64d325e899ee30cf22957ea9a684bd6648ca55fc9cd30ba106655faa63a99)))
(br 131
(br 100
(k 6 10 0xc6b128e32c308f20c4ca76a38c9532a63193254e76a33fafca69325189328c5191e639a93b27e32af15e20d8623d7ea91624d54d4755ed3)
(k 7 13 0x2a47906b1747928e6a810a9a76429ac5d28e3212fa097552a50a0a3a5d549411571d69a64549021525d528a551854cbc69a8d32c308490a23284aad47354089aa249ac249da6a0b35328e83192a54a28d5313ea0c64a0a3a4faa532bf0f232861967530de2a54b3b8c9a6137a987d51c64d3a09090730e661a3d7e11d675303e9e63284a8e6ab1))
(br 146
(k 7 10 0x12742440d235f9861fd2f0a261c8d46164b3a445f93b59a8e83191661863fd2323d7e59c6459b4e9a991062567f478c30fe992762126b26e468f8992964ea35f8246635f9362770327daea30639192395a3d5ec9)
(k 7 11 0x10910e2fd573521229a3f2acc32ce32a521229ab38cac46185d49c5f9fe7615e3f30c47a3e5f9fc9ba6b24618c95f815592bf2ce4e15451d045995e6194a488af2acc32cc7e30c52922bf2cd474d8c88991e41b1cc30c92ac8330cb2bf2827bacd5299)))))
(br 84
(br 142
(k 6 7 0x4450732c65a5e5d15e45a0e65d042fd3228cbf838bf88833d1ebf14d3a932c76599428e9a4450e1749b98e934c88b23f2f28c51a228f32d9ec9)
(br 158
(k 6 8 0x5f9922fd572f1f66b91e48eaa1eec73fc45a3d931112b7b859bfc368bf324ba8f9d87d87759bfcc73a895a4e91a3d9ecb)
(k 7 12 0x32cd47bc448c9923291f11f235185fbfcc723d960cb2f17e59c1c99a5ecb84823c1cd7222b323d5e4445f966a31664ad8ecb0cb9da3dee25eb335c8f3dc166ab23d167bd545998e41d5623e771163bacd87190c310e45acdfe6391ec917e2fccbaa86194677146bf32e3e6b90947994ba3dc63a0e4b90728d87190a361830e5ef765994fb4d)))
(br 77
(k 6 8 0xda0cf47d4d7e17e9959a8c22d2d428b32a86d0bf2ccda999292522c599172d3de222a27b9d596c7)
(br 140
(br 166
(k 7 12 0x19e9923c9b8b317e6b47956a32721ad1e1ad96c715663a5c639235785591eaf83843966c765823e776197e59cdc5f87f61a3c5faad46611665f835abc97478bf2cdfe1672532d8e8507f359661fd862cc0fe5d47b0e6e116c309954cd661afc4dd3b92acdfe40c99186598bfa9c1c5fa8d5612347c9459b2d8e91)
(k 6 9 0x31cda64925059d4d1e55cbd461532ccda8f0e2c765cf4639392142151ec9a9847b267654d391570732e6b2d))
(k 7 11 0x123410af28d7e598a325c9155884b2d8f2d18ec919225abf1222aacd323264a0c2a331c55888c91224b949264aa8f3fc43932c765c9c1ec8f2ac83c2455a649a8ab448ab4ca8d7e2228f2062257e4d455a2e3e4edf6a311e5f9f6147518f9229961844c448f9f65f8c347a658e29aa3146733fc5f86d579111b5868f24a47cbf3ec8f88b1d927f)))))
(br 96
(br 140
(k 7 14 0xc706b84a8a999e689a2c29e667994589aaca307720ca723c6b438308e2c34a93751899944711649da669f9ad7e1acbf276a1a27450ee6397e31cab95979afecf3312a359464cd235fcfede7311f4ce8a17e89d14478ef514caa44ea6e559fe22d8e2fc9d3fcab31e7e2fe572709d9cd7e1dca723cbf5586b1dcbf12b2fd4339a3d8f03)
(br 84
(k 6 8 0x1567720c8f15641820ece6d47a1c09e772fd5624d8e1551e3d19e5f8cfa2841afd3a7f82e8d2770d2835586115469146908cf2aced1e8d)
(k 7 11 0x1445f99e256cf4789155a34055bfe4f45aa8639ae5b490cb4789d41a161f45d0ab31cba96c9c289ccfe990c239a064ee5a11e63956610ff289cc9dcb4fe48c0a2a3398c3073fe6a0d72d858c30cf09ec34788f1dd574b0ee1dcb3a3d8647cfb6786b0f3b3d7d7e7305fbed4355c0d1b09)))
(br 84
(br 162
(k 6 10 0xf323c61a8c2fcc3839e6710ca39a642cc194febf9f87b23d5e2fd3a2cc3dafcea23ca345c444c99e31e2633d461328323ccf1d57ecb)
(br 132
(k 6 8 0x17eab11e518c32fcc93882aceec3146bf2ec1c6396613a592cc274cf1fe768f5fbcc6493a1d5fe1758ecb)
(k 7 11 0x2acff31c1b5567f93a7117e59974678b32fd3a1665d1cd567f8b323c47b3c4e9dd8e990bf4e9fe10e5fcfd570712f21d565551e6185527eab0e22e9329d5f88f2cd132fd8ef30555f83b8e6bf4e8bf7f9191951312747afd8ecb20e175e665863c8ccb4c83ce469911e79b1c6793a2658ecb3290717e61bcc4e9fecb4690719ecb18e7f93a0ee9d91a0e274ff65a659321)))
(br 132
(br 101
(k 4 6 0x31c515462ccbf26d3b4b14697)
(br 121
(k 6 9 0x9d25cc7a1a6e0d72f1468f83b0c4789f4e9036390b40d46b311e39a0640d5142cda6388c91b67166236cf4b40d224fc5151a48d338cd9c496ff03092cd4b3d7d1a554fe59cb385d2d3abf)
(k 7 12 0x4dcff091a66bf398bf274afa584ac8d2f670c7a1833e3285d9d7f031865f966679564ba0613abf30c47d865f96623d9e55d2c55a5c55c0e4aa313a478489034ed3a7110e145192068d9da8d6613a40d5e4b9c44e92f8192e8d156a36181568d14b38ced3a7328c4ee322769d46c0d7f07)))
(br 78
(br 100
(k 6 9 0x8730c1cd7e1853b145868f08d26c4d94461a69030fe1451ec30a2bf9da8c1451e232a29cd275fb2c0d793a0d7e10635b0ca890344afcfe99)
(k 7 11 0xa6a2211d110cb1cd7e710cb43a26519868a11e6197f071660e3035fbcc23f275fb2c4ba061972f21ca392966a31920e658bf30d0725ecb08baabce4218e65a1c388c351aacf3a8a2449e5e5f9031965fc9d221c68a0d640cde39accbf097c0d7e770e60febf81a8c23d860aa5d28d664fd2b0aa2ea472f0ee2ab2d7f27a88c32bd2718e5fc2c7997e23c77639fe4299))
(k 6 11 0x659a4518ff65b247f8c355851b0d2e57a642ac838c7799a6920ba65b1e3224e39cdc398feab31d320f30f31ea3cc72aeb2890ab838b3166c7798c7659a43f893afcc732a664291))))))))))
(br 132
(br 106
(br 140
(br 103
(br 88
(k 7 12 0x2729f26ca31b46b88b9c9e420d4620cf335c9f3c89b08326ca79c9e68b25cdb4d09b4591e4188722c8313641a5cda20c9f12f0f0d647bcd0212e4d93443d2e653ccb4478a695b9a9e46bc0c9192f4d523b388723e771551841a943ccd5234bab48f9ae968f335e9a2b49a8cb99a47553cc549234bd2e4b606d7b6856a3cfb073b788f54a06d7ab9134ec1866a48efead11348d3e81b5e2a9d)
(k 7 10 0x13649aa4971523093a4c6a2204878f8831e62aa32262268326d5e474f344d4a23c89a7cf3548419372f0a7a6e2a20d3b1356b1c29eca2ca83226ab11e419656ba8d1a47447a35521564f94f131522a47353a1c4794e4fd0681a8d3ac1049aa4a6aca9797846a7c4e4d749abca6aa626b9))
(br 138
(br 88
(k 7 12 0x3ecb30ca195072d10620d8e7d035967134ee5a1334edf68323c99a76b34e93b28c8fa26c73ea7c9198e6592f598519b65a3ec65a6c65a3d3ac90979b69a3e9234bd350db4d26a97acd3ad709f598876583fe7697acd2e2273548c2cece23d172f08f4bd1f599973b5188b08330a7c5990697081186e232c83bfa749193b5992341a3d8ead)
(k 7 10 0x31cb31669f324639666b91328d92a91358994d28d2f6b83588f35d462cea30ea9b89abd929d16632ea615335acccb498c948c6b96665a4e9a32c43a746ba4e6a32cb312f27d6664a744f8fec71534bd35598a69844f9264590f5364abe2611f4f92f43b2c9da5e4992f4d53b4eb2546ad))
(br 133
(br 88
(k 6 9 0x85272ad08f20c87accd7ab8b37fa7421424d666d9c8c779847acc4593947b1d5a2bc9d6bd34324d75788f2ccd781836acc5991ec71aea195789abe732d)
(k 7 12 0x15946a0c8f60aac23e866b8a52b4d789abc324f35294d475522069529b1356b1c6396644d5e518c1152b32b50e2cde612a5c9823914a4692a9094d53d5789984ad55a4c54885518a323a5351aa9598d74e45650a40cb51d60a9c549561fe8eaa56635c4e4ada6c4d5e7514e44c40ab2876b86ba8623d4650e26af6489b91f030ad3253650d5747aa5136390f35cf315f130f3428af81a8d669d))
(br 143
(k 7 10 0x1ae56cb45690e55897aa455b04eb4d18225475548cb51c7410eb35494d475824745491ad708765ab546a70aca9ca315953aad8221d2f28d962ac48d5a9715a6492324e9a8eaa58e3fc8ecbca359a747f93922e97568a325c791b4aba68649ae974e42e56651c5e5ab1)
(k 7 12 0xa925427cd73ce5b2115a2be2f130859a84f9558e40d39273350b34f83ccd55697568f335c35d5f0320e5392f27d662b49f7d82fcbdae9796ac48eab24d5622a6262bcb3978c732de62b2aaa7c5589f599cc5995f031664a8b335d62971c8b30fb35d564bd665f16249856ac56665a3c588d710ecb2ceb289a7c4b88335cb344cc254abeae3ec479f6c70c990a26af32cf61cc8990ed732c89acd4e9d)))))
(br 133
(br 137
(br 103
(k 6 10 0x771367b17aa31564d94628cd62a7372a62369b17988ab24aa38fce44194e22a91275560f3154d8b52724923f2551ab4279314943066a92d9d46263374dbcc5354b3d87b4e94e2449aa7556d7)
(br 87
(k 7 14 0x59d3441aac41af4a6a42989312ce4a75123a6a5a2457a2f4b92c4912d48bcb6622f52da18489062f9945897aa19e44dad4fa19c3e97a7559ce4548a93a95d26a794b4c216b3116ab38aab42764a2b4a1a766a263531674b50e5ac91560fa753d8ab4a83dc5cb34e83aacc4e69a92842d765a6349853d1d16d7)
(k 7 9 0x1522b4f34eacc92a523a8a319e726484ecd44ec95e66f1467994798925a19ae2a454a6c55a448aa72ad3cd8e7f0c74895a24ca7126b36b8c71663aa345994b170a3588eb499c82ccc7568b36bd74244a35e8c728c8daece64a2cc63a4431d6230ab4c909d59b5e5b1f)))
(br 143
(k 7 12 0xa52b4a9143529627324639a9c45d6a5e9622c59e0734aaa58e9b08f07353cfc4e96a771213bb1e86ab11b558ab0eea92c58e931524e8a524ca73041363a16b1d53aa4195821e5525a91a56d650e3046baa46ba76421cd394b562b3089274bd2e4ee1364d17a27c944e67e274898e92245d5aa7678589924693c96a3a4b562652f42864b968818ea9d66a3)
(br 146
(br 89
(k 6 10 0x9355a3c3791e9d11eaf1e68e95a1b61e43d822955e50c5286d5a91a56a3eb28711a3cc879e66b9e53b2108e9066495b5711a4e95b4f47840a755e13abd10e5ed0c468469b5124ed2e1ea3)
(br 107
(k 6 8 0x3f99e2968f5aa6c9097213a87126956096aa710f11e67d2d6aab04e8754d92703a586d25448af481a7642af)
(k 7 11 0x2ac7babc294ac8f37bab58e1849d52cf7579595584e582cf1263f93aaf5184e98c4e95b0326a908a56096aab0873cd4a40d5e3dd5ac7a1a3c2d51e2b456a3cff6382e5ee51cdd9e286f71ef152862543253aa39bc0d5e9b1460ca4a91aa32869d5e92d21e8ea3d4359d8215e67a1f4b59ca591513ecea33dd6aa7)))
(k 5 7 0x10f17a2f54e5595e9529a2565a2557b2108f07547a6d6a23c36a6c31a4d5eb1))))
(br 84
(br 143
(br 142
(k 6 11 0x26c9315624d9e63893599e45586394f43298c73194929ce6554ad4995515a9316aa759a1c6587324d8e64a542cd123249a4a8896584989344ad54ea3)
(br 166
(k 7 9 0x274b15252104dc8e7e90a92750c9518ff32433ece4fa4cbe18e31bfcc90cfb393e639ae933ad7c7b8ad5196227cd728e1ee46ad3c828e4649ab56a2b451a9c539aeb91225691ec714eb34687b92a4d926c72cc58afe51b2d9351)
(k 7 10 0x1ae254ea2cc9b246a3a9d63551964ab24254ea1dc8f678b353a3421c792c53e2ce1e304b36b83db1ccb64a7427c899ed965988744ca35387b21d1310e468f2a36788710e4aa5e7549ab42cd923253a0a3b887549ad4afa8aa88cbaeb255b15)))
(br 137
(k 7 11 0x21eb353824eda770ea6ba9d9e8d28e1dcc721eb3469929d09f3253a1ae792359ead087acd4e7b8d72db0f6788d324a71ed3a07b64a755b35094a6ac94e8c948c3250e2d47967cd55b151ae2ce8e454f733d5a21c930933a88724d9ead5a8b32b459ca42ccbe57ac4579434c55af713e6395e2bdae9d648b31ae639669d29cf714615a5f14e759884997c756bb3d1b4d)
(br 125
(k 6 9 0x23497a529d2369190ecf1ee31cb967891b3d5a4bc67c8c18d6297c6d3b3513b1673764863996c94e8870fea33dd5b150cba5a5e24e522cccb0fea38a899a6e87055a3c870ea43a2c935acbd9f1d)
(k 7 12 0x14b94a9c46d1748e9ab115a21ca346b3c3255b151358ba4211b351ae64c6c65a6b214453a09b99755498cb2cd4f2114e4696a2bcb364a1c5595e6599295948cb21e6b9933511b45e6694d543cc9f324c24868e2d45799659b26534d5886bad459b2465893599e4498d7559963247959cbc6b8d74eac62b07))))
(br 77
(br 143
(br 161
(k 7 10 0x2c5ae6327c2f4ad4b91218d3ab331c4b8909e4c9a692f25e539dc5a992a38ed4429c2b53a7b888b14bdfe18f5d9186f1ae63c8cff19663966c9a68792d63a751ee2d4c70c659a747a2f435d3ab32d45ab1ce62ac6325e90b1c4eacd2f25)
(k 7 11 0x5895a4896a2d53e19646ad58e931925a92d455231305ab5e2e22a8ba3a811ae4555b11162c931a8c474c93191d1624ebfc5aaf5661629d2d4c71395898e454795a93ab30c93da8ee616a64891978b5246620f26d9cd3428e722f65f1d0b128e2e146b5166c997c56c625e51962b512e45546cb15ac70a322a795687958b3c4893a518d75aaf64751))
(br 137
(br 138
(k 6 10 0xb30af3a9064fac4598f291ab49493e2a729578ad12658abe5eb50b14f8b3978ad12fb3a755ec915a1ac7524d9251cc994d7c58a5e578bd419220fab52f53e2accf1672d2d4679e55a2b457a759335)
(k 7 12 0x1676d25e2d6634d14e5ecd45e96a16249ad5562d58e274bd5987f27d4e1350eb035ad1c29a589d4911f56b3907d4eb255f290de3f98e2b5472142165a3cce55ef712231caf2467218f390bda7bcc5884ea357a63d1ce602ca344893e79cb6da3eaf50acf))
(br 125
(k 6 9 0x9ac6c27d7b230b397843ad4b34987f1ae972f5632916209fa7ac6462cca3192559aeb19bc5422aad91bdc26e98c8d5a5e8f72472f24615a6397a5d7246c96c8c978d791a7562cf)
(k 7 12 0x5192d368895aac496839c5c58c6c42c8d7acf14628e371514e554d7579468d849cdc6b9273f8190397923246a312311e35c0cb3568c718ead13aaf2cd922d4bd6bcbe2a1ae51c6c2b4d78a8d606bb3af5472367851a8679cbc59e2a0751ea7cc7a1c8def25))))
(br 70
(br 103
(br 154
(k 7 10 0xad2ac8714e60a8c28c519850628d4e13a2c982a36bc9456a5e8dbec7994e09e830e6b514e4e506bd5185a97a9f29c51ce6183799caacbe29c5ea8c59cd75194e55db414639a7e8e28e9731878c12d49d14e41a8ca3a973104f5c946609335a8774eb5e4b13)
(k 7 11 0xb521ca314e5c97a568b52f45aa9c358f2b9126ada685355aa751c7c2476d5556a27d7216a41c8d5afb2465187bad456b1ca3479235392312356a8e3e28daf250244ad35e5e9314ea38f92f09328e5e94d145285aa4cbe262933ad36275f))
(br 123
(k 4 5 0x11f252d4899e61f68998506ad)
(br 143
(k 7 9 0x5998f5d18e0c6399dd561bc92af4ff59a742ccea4867656a9c4994e14eb551893126912968bad428e8ebd558ad6389329ca5a5eb531c978f29d14ea359d4428e2e122b93045e9824fc842762252c5d562ac7324d8f5f)
(k 7 11 0x439e72544cbd1f689b1c6b892c8492cbc81c4d06ab12f3fc6b9e64a17c4966a9f89acc3054663890a5f070ef1307f27e26fb1135eb5d562266b12f92a8d66226b931c9791e6b8958392f7d87f17e26ab25e3ce26b349ca435d7a3cca315f6bc4d6a24b0f41c4fa1f1359890c94a596707059a748526ab54fc4e66a7))))
(br 63
(br 161
(br 123
(k 6 8 0x27c18c87d4cd618d0713079a9ca35e864a8d62272a323e9756b2c2bc658649d506adae896a9465a2641ab672c7)
(k 7 11 0x12e5eb2cc710a81abc7daac31d56206c95792d5eca492896a7e2641c96c4e52a726a536428892f4d54d899119693b15a4eaac27e266baf414e639cc9f90d3487cb68e2746b8cabd4b4c994ac42b4b93d827d827b53894ae4c95185e8bd4e9dc276424b62658a9d5627cb92c431ab425a9f5889f5e87956992a365865ac58f1f))
(br 168
(k 7 12 0x9d22e3de4a32e2aad1962549f495aebd1ee2b5722b47fa7563550a69b562535723ec839f692a3eb90f77db1caaa0e7d89328e3ecb568d747d7a650bd2b5966ba0e4551d7d8cb11eab172931725ea8e3e79092a6e8fa8d5a1064e95aa35883693ab10fb8a84eccaa38fab59613afb0877dab58e1622069d92b5c40d3a58893162838ac1d5ec9)
(br 137
(k 7 12 0x2444e855c555ac715a53ac413e52c54fa13e6bc54a74e9445c89f28d7a5693356c83a7279d2c7b8b12f4ad8a8a367d9cd64bdf62e451ac44f94e4e92abd22aad6bcb425e879e66b162d7968c12e45185190b6743d3eb13e8cf18eb105f67c555a15ea710a225829f2522159e184854e5eea35e9945b451af5622bdee2c451af4ad1969d678b1196ad15a116a33eaf62a79)
(k 7 12 0x1628aab454e3679af4679ee0ad3093aa34ccf3538ad1335ea75963cc4accc87a75af25030a2aaf2ad624a4ab4984e97a58ca464c56a67983090a0f3493262aaf11e276aaab19279aaacb99c1c32e2a22acb6797233c31e669499f1b083639964dd9f15588568ad8aac556fb))))
(br 56
(br 161
(br 123
(k 5 6 0x4ba0c4893a0c68541c4c5795a2c4e6c708fad4ad5392ecb)
(br 88
(k 7 8 0x1290ff99a3e9d23e6391f4bab4a386bccd474e89d25d5b35147908c99484bca5f61bc5aa7c4fb1caf898c725e3f4d09f2be2621cab5b6222bc9f222649f6979489f106af1ae5589f43d66970734fbee8e43e3f2d)
(k 7 10 0x9759c742269f5583dc4d5e1fe9723c2ce0e52df60dc7331e269f03dc0e4a1ee26af998b513ecb12ec70eeab0f27face3e9d29256829a8527567218384e96a96a7c4b53e57ca62616a4baac8990eb304fad4911569d3992f4916a4bab63ea7)))
(br 137
(k 7 10 0x5b53e35d4e14e6b948a72bdee324d78acb42bdee2aca516a9f6796213eb10d71ac6bb3d3eb58a9f4588c719e910beaf25e3ecd74f88757a2e2aad14e3d8f20b56b9669f0b54f9475594ecf398b3428658b56ba7c6baacb307b6b966a71663dabe964bcaf33cb5a369f09f6795659d8c24c7b4bd9e3ed5659d1c27c4f9568b5a92f59b5e2a9d)
(k 7 11 0x11d19e7bab4539233ccb56b9669d05795b154985a9aeab2bc5ab2c8a8ab454f2b34e86b155999e68f13a43acd4e192930faaaa0cab32c498b525c4995631abe6651c930735aaaea6d710f2694f568ab1574743c8ab5d3ab358c1c15ab32ad261674b4bd3a48c4b9571b237472db29192a589f35e9315588c77b8558f627d1da5ad446d3e25c23ce641a75aeb11378a923237554bab59efb)))
(br 103
(k 7 10 0x2bc9d91a0c5e95a5a8ad11eb54eb2c25c9f5e85aa055a15a5ea464ad717a5c94b13ef712f2f5a89727497a1c4f92e7956891a369f1ae4195a9715a4bd069d58bec6b88acbd0621e7d2b5561aeaf16aad4982ea4485122305122248342af48aab41e55e4887b46c6bbcd6a7d4f83cd6a52cb6d4e1e7d22aad518bd0eeb52bc3cab48d89f20ec64555a2d5e6879f446d3e56bed3b13)
(br 123
(k 5 7 0x9f047a7df6b109d5a887c4d62cb11e122879927d13a30a0e26af)
(br 88
(k 7 9 0x10a15e852e88b3e93b6d057c4d074fa1e25daebd155275662f5ae55442b5cc9578b5214b313a4baac47b1df617a9f192215aeaf89ccc13ac935e0e1af4f23c4ce9e9f7d8c7274a32bc658ad9cabe83a7e2715)
(k 7 10 0x44d5e852545c9565a95e5d089abd167d21e2bcb3839f621eab2cc87992af8982b6c9579670725efb0c72cd3e0f66121441b255f1399a742bc4eace0e13ab313a49a8df628c9f13927cc95a84fad4af56a4c2cec60d6af64a762715)))))))))))
(br 94
(br 146
(br 133
(br 81
(k 7 10 0x43c26e6ecf0b35789b678b387a3e0ef375fa744f95e4dcfe166af538b946d4f13a3fcdd7e53d67073b3cdd9e2711f3b89b57864c0d670cea147d7e2b50f23a4dde6bf5394f47c4d9073767904a38854e572948bf12257ace6ef7)
(br 96
(k 7 10 0x67c4c8309f89aac41abc4a84aa6b291230b230d1d069d4fb5c40cf651d1d35ce640c9f41881cf52144d1644d5313f433f89f0b54ab5c102536ba2c67a0c27e2613f4347d0eab1ca9c53855d1cff3a84fcd44f55e813fcd62bd0f0ea813fd0e1437fa1c949437fa7deeb3)
(k 7 11 0x20caf26ca70cf538419a73d579212553ed728e35e66a18d741afc599560917bbfc3faac214ea35cfe9f6988994e22dae599e489b255ead0f75994e2cc17d3aa7878ab3f82866e9b678276ce1225a9d4b91666b8d69da7cd44ea953e46cb92acb508330a061066140cce35cb342a757ef3)))
(br 105
(k 7 9 0x9726c60aac3fc60d1ceab318265a7c16747838ff1fe9f65864c7d2f1932909b6493720ec95689f65bfcff150b9519294f87fa5c3ba7c948919dd72a38f8285fead172f34d88f9ff391433b9470f3cd9610f27e8e43e6b2913e658214c23aa5c7756bfd66f7)
(br 77
(br 123
(k 6 8 0x31bfe870f1232e42864729878974e51548a8c9aa4648d722cd237fab49b9372cd0227e9bc8c5f92f4325eb35c86b25ea125e5fd0c2bacd3af3)
(br 103
(k 7 12 0x9724420448e1e9d5082ea448f9429d64b2c408c95c8c9398979ad2e2853af30ad3086d274b22049d508a29849d64a8c2b97232ca335ce6284da284d74e891a26cb12f4893af33a8324812765ef313b1313a35c8c6491244e53311e659646d742db43cccb28d9228e6e2441ad92855c8a3146f34e8751e66128e7999285988ad48c4ebcdaf35)
(k 7 11 0xb59191d27e86cb15a32ca35096a40ca364c5410ac940ca121eb35185f8fec921e8ea859615ec932e2a06348e3acb21e648618ea8e3e9d2a6918af56894c3d1f12387a759643c5fa1e9d7992d235461af5321ecb28c9bbcd6aa7)))
(br 70
(br 161
(k 6 8 0x42afde62acc32cd8213eb311d8fafd469d0c313af34290f20d462aca356a9c568ad5384fa8d7e2048793ea321e4393ec10977fab566f7)
(k 7 10 0xbf35c5f95648d4e7b0cf6b96648ab4598bf2ce3e26ebf26e94acdee47c324d61cc9f324cabf12f81a4628b6789a6e836795913a34d1c4ec8d4ea30bf7b84ebcc8da6e4ea8d4e2753713ab96788528c56860c4d3e538bf29c8351b3e6210a9f2fc3d9e6a70b94b8c14f94e56b3dae4ccc128c79946a713e5195a79bdd6735))
(br 63
(br 154
(k 6 9 0x30cbf23a8786b64b2c648bf99d0c13e85999e6d70d7998f34cca243cd709da19af33328a325c9d3ca9c28d965f84b9464f93a65898ad12242a7c899e69d6bb3c4de86f7)
(k 7 12 0x35d1f44cf723f2f0bf5089d6bbcc4ddee1653a454f747cf2262bf47d920e7453dd42a31fe1fe9d328ff3c88da529b9bc4ea04ff50897a3e9728c998651d5428fa7592cb0770c34298251a0c474c9519e6bf1e6d723a879e67f8851cc8fa5d92cb4e8182a18ea9426f1d8fd652913e274a11e4ea1e52d61d1c21ecb2b52a2b67aff5393b1972f2e479a8f374a4538a765bfdef43))
(k 6 9 0x15e658f35f9ac64a674308599acc28d7e658a19fe9f25ca328e2be1e79a7566f726e27c975c851b2d3a25c89a7ca3988b515a970ea42a7daecf))))))
(br 154
(br 131
(br 138
(k 6 9 0x27cab25c4b8ad51ac48e842afd929d16625e726b9472b4d758b4c5897e35c3e9af49998559de262ac3c992cba989515a972ada62ac9d11d4e9443e92a0d653d7d5a792f298b25467f)
(k 7 12 0x972268dce446c8793f4b5191313f1b2cd2ead0b94de4215e6330c4dd5ed38d84f8deb3167531729b8b34098e26850699ae3fd6697568d70d6598b3102636ba5c9f428b51fd4e18c2e9967f0ba6098427cf665a5c899922fde61fdae854eccc6092e2ccbf1671315e5197ec943d0a0b31f5473913b30c5998c750c659a7e8e10f432ce7287a15624c543059ce54627d0f42a354f29))
(br 125
(k 6 8 0x5fd1c4e962d717227c9b89b3c8aa5e589eea3091cbcff4b9ee26caf25c5792f1b67ab42fc46d3aff8a8c97b89d27d9ecb)
(br 137
(br 121
(k 6 9 0x3a8aa4e9e4b50afa050a8d0fe53d3e4dd7f0b09d4d8fe4dc9d5f842a1e5fa04429829d59bdc2354e4d835d4c27d9d460cb978c75304e9dd1a2742750ab931d9d2e13b6713a5ca375f53d3ecf)
(br 101
(k 6 9 0x274f7136cf12e46ebe0fe9d2e6e29f08558a2a7b8519e49767ab48a9ee59d9e0513eb3cf7a489f1fe67392521463b8854ed0dee12f2f67c3c35a6628c97275ee27ca3085246623ea6d9ec9)
(br 96
(k 6 9 0xd713e87a5eb314f0eaab2869d4f8a350c55a533957c2c4f95e21ea359bdc2a73957832c6c42d0f96d0cfea70834894e13a7b1af1b4f86b20d46cf)
(br 86
(k 6 10 0x7f33caf28c5794551d4c1ed9e6bae46baac5587f0fea31569758835cc6971315ca6ca2a6ea367cbc2be167b887a8c3c8ea5ca5c27d567f58d0c1ae7f27d6243c9f2bd4e4c448b5d9f1b)
(k 7 10 0xbf10645536698b10c9b3a74c6af0c943c9f98b3c19e635793d4f88d53b5ca38913262a244328d6c92a70f6784193eb129ccf12257d3e64c563642c4f8651e459a168541ac45169e87a9c54ca2d9cd643d673eb3ca294394bde72a3)))))
(k 6 8 0x27d630b17220c7353cf51519e2e8cf29d0af32163cd4e48c4bbcd9e2469758ab44f89f678652d54ec1))))
(br 138
(br 105
(k 7 11 0xd71675793f131920ff379c956326360ff392369f32626a30ab079a4bfc459361fd47370977f85f255572f29a64c6e3e15651cbc55d3626ad25e1931b08b4d8b123b3d4fbfe3ecb25ea39fe51e521f47520cd72b56244c95214cb1fead12aaf1922b4ae284952b44ab2502a30a344c5f56aacff07)
(k 7 11 0x47d1315a134a725453ab4f2648a189a8c9792f474ff3263ecb17e8991d23b1b0672463f391513ed5e3f8b3c4d9ec95188fcbd2d0ab3fe9aa111b67b255a252a13240fec951a26276471f65a6c2ae260ff374a4ab51a370b))
(br 142
(k 7 11 0x25e9ba6ccb304cf0d6609465384192b030a346a9e8669c1ca19a626c4aa750704dcdd9e1361951b4553ce546254cf24651546a756855946a1137439464aa341cd4e598a72ccd613e734a8a751c2cd360839986872fc284e661a54508ca648813252aa304e98e8691839a75469b34d971f)
(br 133
(k 6 10 0x1031fcab19375156b50fea5064ca6b6294fe55c7c1731f58889abd2a29b1f52ab425459cdd298f8952d44ea9626c11432ac4f99f530855f95367cde26f3)
(br 105
(k 6 9 0x95156c112e4fb2c6595a25c9b8a55cce452a1e17294a5d92cb25e30ab63ef727225cd77989b2549f65843d464fb2cf30f38bc1d0a1fc9712e9517240a155ab1)
(k 7 9 0x10a5698279c4c428a72d6724bd5a28cc360c7c4295a8785ade4d794856b0e3f072469d8b10ad59bdc51d234295aa78791343d1f4a4ff4323e47e8e33c67c7d92878a196b292bf1f9c842972cf2865cbdc4aac55a2cacf3dd2929618c31ca6c627cad3262643e871f658cf09d679437bc4de69b)))))))
(br 90
(br 142
(br 143
(br 105
(k 5 8 0x9f23c47cf42883ba8d564bcea12ac12b4a332e2e9314a27d3b408ea23cad2555628e2ea7)
(br 133
(k 6 9 0x4e42cecf4b27a0e6ab9f94929e724e51f111564984f598bf0a7599273d9c8a5c9435cf463a54e6c127a31d52ad0ad1ac891569d3892a24d292b54ea3)
(k 7 12 0x890a50a340aace64ba745393a27ce622488a9d573f1661cd267f94e14eb324e0e24c91926a7568d70d72525435e724ba9d4614c730cf2f94e4aa4c4493a13e6e4a94ea3af8b30793daaca30e69d15aa7a1a3429c9da1818e6b1e8e64bc951e24d5a12ec924d961ae7323c9ba94528c98aa74a751a6c4999e538cf29d1e2cca724e0e33c9765823ce265b3c9311a6ba9d4619651b3c3a91e7fa4d5aa9)))
(br 131
(k 5 7 0x2fd1b0317ea715269a4c2ad3a5396629ca58cb97a4d5222e934bda715)
(br 125
(k 7 10 0x11b1571132c5986099733398954bd2e15631c6c31a67110a38da6e2a4445fd0c1c6872f81a745788f304be23caf4a8a965a4c55d2f4798244424697c451ea9a487930449ab66e524888bf8dcd423d53033889718c5faa596cf)
(br 103
(k 5 7 0xbf246d70b23592f4dd1e14b7994b91a35af3517e6b8d70f6bf28e6f0b)
(br 133
(k 7 13 0x26e8f2ccd71ae9bcf49ba8c29512bf022475479ae3bdbd5613c51abc2cd124eafe6e03caccd787aae922fc2249d5fcdecf4b14e4788f28d6623cb38ea27b574ea7dae7318e234874f4a3599ae2aeaad0dff03)
(k 7 11 0x266166658a5286798ff2af6747a357f33398659663cdae2cccbb3ccd2e4fc6483cd7e3fd1e8d99d0e069d0ff998b3559e62073d13d39a7c3fd3f40e7aaba1879cf4bf28c11eb3252a387d2c7face971ff0346839d0ca33cd230ff2ad299fc0d3613f1b43da6a7))))))
(br 146
(br 100
(k 7 9 0x2cc35e7a9b06ba3e7aaf23e59a5a0ea9b42c798ead35688f20e1d63ed315a47acd1a93196146d746847abcd785865a4c659d45699640dae571033c91340ceaaf4da7424d5a5196747851b2c4e88d98840ab48d35c4c48cf33587b8984eab546d79a89f23c47a8e16cf)
(br 70
(br 154
(br 103
(k 6 8 0x28f310c72e6ce6b2262ce6b7985951a9c35a62bf0ea1cd3e0cebf9c9374bde68f08739853c3d46252a3918bf28c4bcbde614e4189838839479ce66d7)
(br 123
(k 5 8 0x879e68f2741d5fe0b28f2fca7266b394a14949fe97)
(k 7 12 0x10744c83a6e8f2cc4ba0e2ac6091eb304fb04e679afc4b87117cbf2ae5fa3ce6d799a744f89f31d3631c1d696ab4784fb0443cff43ab48789ef328c21f4b3c9468f5991311e55d2c23e969d6b89d5fc2c16d564e91e1e66bae46ba3c4790f79aac9e43d0713e1e51e7f97e2b43ca3c9f339c8751ae53d6f43de73d11328cb234ca50a21ed722651acd2ea7)))
(br 148
(k 6 13 0xd74bc2ccd7878679b5078986b99e97979ac18e6bc2d1e35d9e87a5e83a1c1e69753a548790f35e9624e7221ea74ba8c3990a52ea2a1cfc7f9224fd0b17f437994329d0b33daf03)
(k 7 11 0x5393a9f21c87aac21f6740e16cf17e839074f85991e9311ea716785b3c81a75e74d079ccd3a15a25cea799feb37b82ccea852a6971ae79c0d4e0b942a9c639fe3cd1ef7698f311e598b399a7cd70a723cea7fa142668f79d2c4790aa5d4c4cde66bc0e1711)))
(br 82
(br 78
(k 6 10 0x5253ebf3ccab25c1acbf79c0c5f88f679564bcd4879e69b11e7983b966ab398a3445478a84cd1e5fbce070b)
(k 7 11 0x1ee8ab4c17e54d1e3918e89acc2c6789d956d31570ba3853b4c43c2c53aaccf878a726c0e25d53cd436a366384793c27a9eb623d564de070b09aa3dee08b8791e6b53b4de73d10b34cba33c0d69b34e7a14ed326cba75a384f68e4d0519acd38a8d326e8e5d4f82ea86a8a9ccf1ee9b1eed308f2fe662fca5a068f36c2de74d))
(br 136
(br 105
(k 5 9 0x2b452d1e752242ac99a3cba1ae8fa1ea3cf447ab4ea9f13e4f5e61ee979d55a93)
(br 133
(k 7 10 0x14d09356bfc35cda4555aab1e66ba5a1669f14ef34e93556a04252733cd4e1cd3a51d292b4f34981cd154f95aa7077a1a3e9d5590f17e5391ef310e47ab45591ed767974216262ac8fa59131e63cd47a6d2d3a52d5a0d739a2a81d5c4a53e5799e2cc8f55d2e7a75)
(k 6 9 0x174569d4398854da9c398b34ba74103389749eab54e174750ba9b4eaac44cb3266f314e679670f35e7a4f4f70d738b3d5a43c679567b13e79a1e730d640a5d3b35)))
(k 7 10 0x43c678cf3d94b1c54ef30f35399ed727a7b824ca7a5cf4429d61624ca31966b4c431a3c388c651b5d9ead19e879e60eeab6b855d0c55acc55a1667b5ce635d2e9d26a52d03858799ae35e070b4e83dd3e1a747172f349974438ba2bd3e51c36bcd273d04dc4ce68a93526d2e3ccd781a74eb29)))))
(br 138
(br 131
(k 7 10 0x51c51a269f35c6b92926cb44f8a36b9f4558e6518ab598b16ba7435d5653ab435c9f588648ba9307d4f8a36bac69a10e933255aa905d498559167d5884988b58d34ea08751ac5ae11e96a4d9214688a4c3ab255ad3)
(br 136
(k 6 10 0x11e56aa53534c9ec2c518b0a933d2664cc47a4ca39e8a324d5b5f549330ab53ab43aa2ea4949156a7afcf5a71f2628f93319ead5489532d491926bcf427ece28ecf9ec6e6afb)
(br 101
(k 6 9 0x44d5244da64e66aa51362fccf47cceb11f633cc647c399fe33c5d47cf449ab55222f1f4d847c7da6c9)
(br 86
(k 6 10 0x11b13d33e36fb15f2bc4994638b3e360e2cf97c4c3a89344c49a6cd3a68fb0164d73aabe369791b4bc20546d767c4e6ac9)
(k 7 10 0x679f6273523e1353eb3e26a52261ac55bed134f94522729253376bac44792667b244d6264d43893589ac5ae14d9b93b1f13b1364cbc19f3d7d8ab09d38b3e2615f9ac4e522fca334c9abec2747d4f66b135289ac4c5391e7513d0c68528df61ac7d0a37da632989a7c4f89f6991e22f4d0af3ecd546d75891f4dd131369d0854d8d747cf5931b)))))
(br 133
(k 6 10 0xb1a9c444a5822b42ad626488132652a39cc7c7984fb0435d3e67bcce615e67b24d71aec12b48baa69bbcd0a47c6bd5c27dae444ad559248fa2e7313)
(br 105
(k 7 8 0x3586b0d72927242b263e93087c4d4a44c89cf6222268fa049c90f42a3652a71967995a43c64c7d0af726e4095644c22e530707d658ab51c7e723cc87a3ecb39857b249f26e21e6b94c1c4fc7c9bb5d0ab1)
(br 154
(k 7 10 0x35c444ad4ba74b1286658d7889e62be732921e2149779bdc9c881234fa4e48525c31e5e79a34d6214971827995a4e6da8d6bb3c24e527b9396595a09d569af330f733cf71388beca188914a9d1ae35d56b10974e89753a3666286b12fca18a72b739a7c4e5307)
(k 7 10 0x8fa74a71e6f73244f54e59cfb7bc4464ca491a1e9d88fa5d47a68319926bd9d0f889034ee52b122e87881ca60e0932fc5e3e35c55c5c25c7367d9c6bc0e2648c7b94f114ec58a230fa1a3488844ebe55c4547588970c9519e66b222fb94858a5dee28c24d92cb25287d0e3e9b)))))))
(br 86
(br 138
(br 100
(br 154
(k 7 13 0x7b99648c6b9239b8af2cccba9a1ca98b39b9ae7513791aa6cf978cf20c30d2a33d468f13e9799ecb35e37192967b8cba998e9b87533e36fb19623d2fa989f13eb105791e63ada8e36032a4c7f51a3c2bd26b39bc1c598d713a63a1c638d74e8fe5e1ae9d31cafc6d3e21c40a4c8d98e751f66ba755e2745198f3914635a62275ae63cbc9889f6bc6d9f13)
(br 166
(br 105
(k 6 11 0x45d467f1428f9ae9312e5789b41d1f35c31b2cfe47d134fc6c65a0e8f93712e4fc7deeff09b9b96625c7b9628b2ba958fa26c707e4bcea254754991f4ddee8f)
(br 140
(k 7 11 0x47c32cb3439ef3707e2bccf44cf79bc8c30d2a0dac72756211e7f15e9d23e47b3d473b22644d8e18f13679662751b6b92346d4630ca346ca7c8c7fd8eba28c2bcc789a0e659ac41d0ea109b24cc328e6e83a3c3a88515228c8e6d43acea72f)
(k 7 10 0x25f0718663c7c65c9463883578af4991f3ed8645c34a3c9d0d243ada9299547371239b865a74c757e3e19e57a74c78991311340cea246819d47f2f0819667597bfc48cc72765f5192a6c48e5e28cf715e6e9e91757579af83fc6c5193b3b4cd2f1966194659cde0e1276d57c97c8e26a9)))
(br 142
(k 5 9 0x4dc99a6e874eccf051d9e72515510fe4399f5d97c7c4ee3614643927394ed375489bc5da707)
(br 136
(k 6 10 0xa3a973123e8bcf499a3e1fc8f8b8639fc9d4391b24ac767974859a6a5047c1cafc7e722064798e7f9a72f9288f31c63aa50b9888fd7c8faa50b15f8fb4e7a75)
(k 7 10 0x14b09723d621a68149ce44793a34c42a3c899eeaf49cdc589ef3b23e8385198ecf4d897b1c9cbfc23e5ecf18e3f99f3b8c88f45da6a51fe196b144e364c5374ee0e92857a6d1b1364bbfc7ba26c723e7211f373fcc71365498e77107a8a6248e4b531ae6391ecf29e4dd66839318f8b334dae1967f20691a6cd392d765e75)))))
(br 88
(br 154
(k 7 10 0xb341c67becd712f89b1c89a0e9725e6784b93a42ace0e6518e53df68386bcbc59c1e6f2d19e35a62598a330cb38384bb3df6790a723e364dcadacf2fa68cb9d8cb33cc7a7820d672f13acbb187920e31ee2619c811e613aa5c8512f59a75af19)
(k 7 10 0x4f444e5e91a6c63c2c31e461fd2f8389313f1b126ab12e51d2345b1e3ed307f23c9f9d84f99f1b23c22c8736b1d4a1466bcbd2623cc74ec8f88720d9e15c8347cdc2b91e4e98f2f91c647da3e85831e2eaf8a75586327cc72ae9b1f1567fc1da711))
(br 136
(k 6 11 0x54a4c27d3a7ba04859a6a513a2a50e34c9f3c92f47dee750fb1a55209328cee4794f1f41da6c30d38f89312f49b4dfe2a53513d548799a9d53acb1a685850aa4979eed38f8969433d0a991bddf6c7)
(br 142
(k 6 9 0xc331ca3146a514681049a855230c9369cbc5489369b2c1e4ea4093d8d8a94d596fb1260939b8a934eb72f6189f23e97a4c69a9469bfd9707)
(br 154
(k 6 10 0x4b4d6c72cc2ce5b0726e9ebec3ecb332ec62ad1b25e4dd237bbfc898877b99ec7b8c647d89f2bcc78985199f3735cfb44e361eeb335d1397843a4c97b0e0e81)
(k 7 10 0x47ca110348d1363a6c4bcf74893747c8fcbcfe46cff65857cbc7fbdd6630d1348c4db3c4aa06899fd8f1911e2862644d670b10a63966508ab31d3723c28cf7aaa5a1672f44cf78cdc427cc765966393088f0c72cd561fcbc2cdfe4788f63bdc4b93e5987f63c4c4799659a8cd2d3))))))
(br 142
(br 103
(k 7 10 0x8f26a55a8ad712f3ce6a21ca352cdc3253acb0cb09d65b2451a368a13aa925cc73a8c72449711ea352c7c4391a2759252d2f329374f51910f553a8c740c40e7b195280eaa98dcf42a44f97a7b379abec638c730a0612e8f31cd620648a3c42e3ec719635e0664a750e284c91672aa35030d78dd4464a754725)
(br 133
(k 6 11 0x7f98f0352cf42a4a59ba8c9b8c7a1a545998e51a7a1468f29cd732448d36c70f251accc231c2af439ebfe07251461e43264a52956a312334d8e9530863a55531f)
(br 143
(k 7 12 0xb30cacb254081a2b2d4652869984a94ac5c197192792e54a1c6592e23447b4d823fd52750d360aac1d5a65589ea3c23d2a6108f27c8c6988d51ce43a9fea9618a51d43a8a332a04ff65a9c554958c8ab325361669f32c65b252e0c3438c34a9d430ccb4ab25529d)
(k 6 9 0x13519664a5ca1c0c4795e4f8c94b8c95493d81c642553e15e95818b313ecb13e65b266afb0873f9a63c91a28647a56323fd031468d1022053a558f34e4cb8ba0650ccb7fc667aa7))))
(br 100
(k 7 11 0x428ead3167659ae3cd03a1865cec4292f2f8c8c341c0d6634fc4c52cfecb35e6a18665d0c318ea9b8fa7430889abd3a31c4f51eaf28c57a767643c4ea3c6b9fde6206c72ba2ce9689abceb0b2262b93d5c91e226976385090a0c3674dc4c8993d42b5d5e1022b91e8526a23e161fc7b2048323ea2615189b1264193713065a266bcd50a81a1c41841c2d0a81a8d3acf)
(br 136
(k 7 12 0x42ccf2162ae3e67c4c31c52e8e8faac439e655a4e1618e8d1fe63a1c5c86163bcdee21cab1e643956792354e216a167cf44b90a47d3d2261e67ad353935678b326c214a1a5d66ff2e444c4dd0cc2c70cb12eb37f97223c51d2fae9858ed37b8c727b031fe85859d425e89d9d9e0c6439e6619568197412f1f559d6861e644d9e1c5ee6517130cab3ce667b9e66a19ea118e819748194231cb33c9d6169d)
(br 154
(br 70
(k 7 9 0x13f1321c879e63cdaf3d0859eb0c11eab35d820f275598899858f0b08710a8f5983a90eb37f93911e419662cde66163bdc6394e1ee9121430a8e6e0eab931c308616397331899132149112651b05aecf)
(k 7 11 0x35c799563cd2c6b9663ca1442885438854e8ab10a799ea9c1d4f33090a3ccca2ccf24f475274a596f899466155c2c2ccc33a84f27a85438cb13ac331de6f7262479ae35e3232b3ca68b92ae26438798f67a156c106147b1c428ff35946b3858cb2bc8f0c21955eb30ee214979e83aaccc2ff2721e6b330b1dee10e3b99465972639ac7bd543a8a330a3d9ea5))
(k 7 10 0xa883090a7569c7c44c48cbea2cf18e23ccf51a96146428feb9266c789c2c2792e42897214ea34d5130bdc29cf7308d242cd320719368d31fe479a50b3d14e31e162cc79d9c79a043cd668f06dae8f330b1dee54d67136c76782ae3e4788f79a9c31de6f7232cf1e61fc8f5583faaccf9c83cda68f42c2e7b59))))))
(br 82
(br 142
(br 143
(br 81
(k 7 10 0x34d1518212546b04e68aa7408f8bb0d262fccb23d9e2cccb18238a4a659cc30cff154ed1461823e2ec34994322f0b30c28afd122cc92982734553a17e4f67cdc08da8a3317478ee23c77608679124ecfd7eab)
(br 96
(k 7 13 0xc30c74aa4c4397e0bfa49fd4f430cf272978ea9ea4c9e2accb33cc319e55895619963fcd69327aa7308a721c6399653a546793abf39c64638954794e5fc2c19e7723d0e0eac74a8cf2757ea908b0eac73589329cae9d453c5d2ad3)
(k 7 11 0x9283aaa52ac730c54afc21d661c4699522a49738a5586112a90e69d5fc1c2a566274c724a7f34c468a1c94fe389a66b14e6392269a558619e9111267aa48887392a757e8f0b32fd3a4b8c70d64397e9d8c839a7536698639269513b4488f67afd52cb)))
(br 125
(k 6 9 0x4445597ec10735fb2c20e65a235527643b25524f66b151861c57e4dca917e97c65824645faa596cf)
(br 131
(k 5 7 0x28cb317e7f0a32fc5fcdeaa55592a915b9788f1fd46d3)
(br 140
(k 7 11 0x61bccc125ecb24a659e63047991f2581afc2de81b052a5f84b93a5997ef313a4bb2c9c8734e62e2ac8f81b067aa71565f94628c59b1c639334ed3a29c9d9bafde628c638a39ba3c9ea9c31d379e8b3a87034eafd830b04f50647b0460986f313647a8e6e48cab04ed2339b044ed33398eef3b3a74919e7375f891a8cbf4dd96cf)
(k 7 12 0xcb2cc61966659ac8726a59c7f9e743236559e67fcd4e6156555e74381afc3cccb3052a2bcd315479a069d2cccb3067a266919e73518279a07435fa9c10347a748da8d7e65851cdccb2fc6b0c791a3652e6e8f9ab3c23d8e15618e9528e6e8f142a76089b9034ea8d664dc33d1e31de63d0aba38aea266e28cf333ece4f40d7f0b)))))
(br 100
(br 78
(k 7 12 0x11f370778c9374dc7c4dc4c3ed0626c5193d195628f2fe6e26c4da16271b26620e6a8fc448c91e6188cd35351073b5fc1c4191e47d3610e9da142c847d4cbb4d8cb2c2ce830c3839966b16735afc439465fa3e324d847afe1725)
(br 158
(k 7 10 0x47cfb11f7f857a0c9b13ebf8da142bccf19ebf8da8c16336c7e5e12b1f889534eccf45c49aa69d99e8b9b6361ff1934c67c2e4a8f067a5e7fd4d358c8b14d91f2cda617e679cc8fbfc4ed17266cf2ea3d52cb)
(k 7 11 0x12f20e658ba42cdc4d907548cb23d1341da61fcd392815f0728ecf3b18ea988f28ecf2f23e47cde3241caaa2617e47d7e3ea911e1673783a26d30cb918cb19f1b9b90732c2fcfe67a8e7641c2fd2a8f166cb067d4d1e17f6723e36a397c64db4d0bf598cb2160fec34acdc69a172547892a3d8f2d)))
(br 136
(k 6 9 0x31c9d1d49f11631cb332ceaa90b14ce9a1967514e65a867ad323e23f3d5489d4b53d0a35fc6e6afb155548a15552d69c1c2ce8e4f855d1e1725)
(br 166
(br 101
(k 6 10 0x2c69d13a2757e275661b4c70bf2c53e9d17e9123c644f9629b1178faaa24459a0c8fa7e32a91622a4ea4188dac53ed3)
(k 7 11 0x4194eb112226c7320d134fafc4de5e30d2a13f1f27afb5889b92a9120c399069f5f94b3dc41afc2757e9f92a3c4dd061531f3ed8613946e3292a0c40d9e4ea44a28cf8da7d7e4dc4bd064fac497a7566a31620e3132c4a38c88355451c65526992f146a914658b4d8614e519220b328e769f4ec64554ab419227f2a57f07))
(k 6 10 0x25a97a72cb23269c1c899139c867cf42fd0b1305190abf4fa73198d88d9f689a7d396589d1069bcb60f35)))))
(br 100
(br 95
(k 7 10 0x266fb47c1bd161ae834fc6c4194d8c8639ac1c618e630cde4fa2218cc38392330e4a8f10b4651641c83c94c622e6a4bc3fa17378191946d070a2c667635e53254090b20f354fa8c1fd194588cc8c83cd4c626d191f735439192a53ecb)
(k 7 11 0x1334d53d7dc44839068520e8f32c1f6c335e3629b1910aa6cf499a3f11478a6a3c9b137131ae83518a312a4191ec38392f534838cf1fdf73511ea923e9b12f4d454cfe4fced0a4d43f91f532469ba3e97a2c9fa6c6596b1089c0cf642c9ba4a7f51911162464ba7b8d73ed3e8513e8ca16a34182a73d92a5e89a14a69134bd0a889030c76792a8d3646cfb22e28cc70725e1fc9ba989bb38a331c951eaf))
(br 88
(k 6 10 0x1071f6518a91673583863c8d1b25265a22fb222b3a2f07aaa0c2668f2671f2669a93551e7afb44e3646d1f26b1326aa6c65964cd2d4a459d1c4666694d560e9f0429469f8d85581f8ea7159cd60ed7)
(k 7 11 0x30d1d1871b11d61c1c2a58659b2c237134946b844d3e465aebf8dcd45f8bf2ce5f1d5182157e59a3a2fdaf3583a042fe8e7da0e48c9accc54c7c97c1e3a1f6126a98fb1c3c9ee55accea1f6c7216b3266839522cd3385afd3f11))))))))
(br 123
(br 101
(k 7 9 0x1154b42c43265a7951ae451a267d89311f43a8e2aad115948f21158f9fd9214647d134d9e4c956a744992e4d93550e1e23449a6c4d9e44d926b9568970a34792f4309e8a92f3506324e3f2764ad46493a5691f15b318a8639727520c678ea9ca2aad0ea57cd252b267aa9)
(br 103
(k 7 11 0x13a9f2b4569729b1063b854a6d8e14a5c942af1464f542c1142a99c89d13a96ac4b926a93ad44eb042867aa94f84b4f29d126b526aa956c4c4b8a29c53e13a832b43c95ab59a89d0f2ad2e5362733d16a6093a9f0f649ab552fb)
(k 7 12 0x29e9b2a64f93927cc93194e27d374309eb067213c8b27b393a86b17d3526ca94f84dad55a10b2d25b0b15a20d3b3527aa964c4c27cada1852552a18b5358a94da7c548a949b24549234dab63e04ecd506b11924fad42849527535418b527536af16a96a72ad15a2bb31282a19eaa62608396ac44f83ca7d36b516a96a2a9cab44f82fa7cf61fc9f2b5362741927521eba9ccf51541aa5f6c7)))
(br 125
(br 103
(br 84
(k 7 12 0x1364a90e7510ed71124a9162c53627d963889b31c4f9aeb5438989d4a48a123c7199a7c5a982d72ecf4a28b1296564cc3b8e6a55153e9d08992a754d93d13a9544cf61731b2752624c95a3e99a26c743ab444c499e43c916875a85f21c51d1b4dc4c1ed3a9563824c8b268be7911249c4c49a55831d)
(k 6 10 0x22a1168396ac4b904f8851e5072d5884d9e55ac70a3d0e2651420713a2c655a46494c55629d09d4f529a28448f349126cb13f1313e56ae42b68a1e62a719aad45589ea94ab2264aa7632c1))
(br 138
(k 7 10 0x4e8f2ad2926589d38ad43f87f8d8b332e3ea30b31fe2e2765213ab335ccb3185d2b47d15a41a7556b108513a795983ccf56a2cd4623eab35d629b0ab11eb316d3ab2e7a2cc958b331e667fa3f3d438c92cc3fb2d462d445b24326366d0cb64a7562a9)
(br 88
(k 6 9 0x32c83aa87564cf4ae89b0eaa99ead4b695a18f191aeb5136479962956610b3129506a99ece435e5e99a2e4642d5af3328625d362e49d3fd1d5635c4da869f22e532d)
(br 78
(k 7 9 0x8cc7d294b4a911f4cd1e23e86324ff9aad410f193255a47d3307965cf5135a94547c3d87b43ccd52c7079464a9a28af9743188cd14ea79998a3c4ca394acc638a2aa5191192a6bf1d2f854a3b3d0c754c4d3e304a397c9e93351e269f948a926a475535d0978c89554d163eab)
(k 6 11 0x4688ece428e72c99aad49e8cb2264ab1cb3ae83cce63aa9055c7552c103ab2c1d68a9facd521d4ab21d3d4743ca375f13f43957355a88eaa4ab6084bd3f59aa444e6a32e7a96ad42a51359b065293)))))
(br 131
(br 138
(k 6 9 0xad0ad64abc99966b51922c59655887aac87a3a6359a74324b10c959d2d5f0b043acd5e0b33c8b357d2d2f8e8cb11d3cacd3a2cc59a1c4388749cbd5aa9)
(br 133
(k 5 7 0x89acc44ebab51ae8eb042ccc94e859cfe3b210a3b04b555853cfd66575474fc64d2d5f2d)
(br 148
(k 6 9 0x24d16b32bcb10b346b042d459956c146890a4ca714e5a9b5535d24218264a1f35ae8af32c3596d58ace8a9d12199a262d4ab2cc5996aa7468b340c4e859d3d62978c85b52eb1276872d)
(k 7 11 0x2420ff4396aac908ad227435a87f608752b5520b525c634662e50c4652ed755cb56228a196c99ac5c2ce6a54aad3b3311a192a28f28d5a83a95b450ea44d744fd261e5671d5488c952932ac4d5453894546a322aca554acd3a053a1d52b309fae8a98eaad831f))))
(br 127
(br 67
(k 6 9 0x4cc5a9830b09d64c549c81533d5986395f3da1ce6171914e14e4489b64a72b516653aa67b2b0c135936126b50e649a759612f3d16a54c74ad305671f)
(k 7 10 0x4ac8fb1ccb08fc853ab32424aa9c2d426d3aad8f95e2d45a9529d16a54c5596454c11253ca4c47e8a47e2a4648a9e65e90a756663166539278a8b3858214b353ce4a19670b8c8b31392d4a99ea9c2d5365b459cc552b195854a6c24d6a27a3ca4d5228b4324d3acb054ae67aa2a3a49d192a53a60ace3e75))
(br 137
(k 7 12 0xc135c304a997acc97b1c5aa3254abc6483faad296386f598a1a8a3dc643daa425b6d1f5932957a746382a67a96accd7378fe1f42326b64a743a8a1466722d4a9959af3d2864d8c935893255af2d57ac4242831463db5d5e5a98215a77182834e8a2a74b5388ad2aca3146d7938a327496a7a4eb063207550cf4ad2861dd431d12651b5d52cf)
(br 149
(k 7 11 0x25ab11294e89d2a5622c454abf1509d2a62a7508d2a65e47ca526b31261664da2b2f03a9eebe8aa528f4e92f20c3aa3d62c72be549192a652464a919254c5490ca53a4649eaa43aa529b58abc4788f11e93938b111e9d14a4e92ac18c93d22b1d35d52cf)
(br 140
(k 6 10 0x58abc4b6164f53a58b1c4e95243c9e93b1d60b3c4f52d8592d58a6c1399ea3ac14b6164b46b252a34e82530f4ed149fa9e87cb562b30a930616146c16785c9533d0cf3ccb562d7)
(k 7 12 0x590eb4b85b04c92c43a93aaf13a8aa1658b1c3050687838952b58e95acf192a198e13b0b4555e9b1294e90f8a96252d474fc21e1e2751e57d0c23cb1558eb4f85acc10eb305a9d54f9eabe165892727a484731ee870b2a59ed7))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [104, 117] [102, 120] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3) h3 h15
