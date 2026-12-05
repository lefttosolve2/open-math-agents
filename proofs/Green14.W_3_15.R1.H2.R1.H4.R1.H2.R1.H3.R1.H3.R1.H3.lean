import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H3.R1.H3`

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

def rootR115 : Nat := 0x80401000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000100107f140000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val ∈ ([106, 96] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([102, 104, 132, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 122
(br 144
(br 93
(br 89
(br 105
(k 6 8 0x3fd161ecbe348fa9d0879fe87458fa20e8753a542870f379da4050713e37c3e464cc9f1723ea5c99a1dfe99)
(k 7 11 0x3cc1e4539e719a8923809da630f24e97214e5cc8c2fbb532c511648e2e0f72310ef35392b76aa41733520f33544ed3189310fa39da996284ea3a990de23a6d43a9c14e3d87bb552eb22e4e82ca74499627d1fe91a56325c821e666d19437899abcff4594e75548bec5ca0a4cff1fe4f89ea5501579722022b17ec53ec8d32fd))
(br 107
(k 7 11 0xa709d264e629ca518a7ea65071b0cf2660e2748c9fa62a9462a66373324e22d6e5048da2d177e89328c45cfaa53c880c8c4f61f2722e7f87324e964b5598fbf532950b14b92a0e2834e8b70e3192554e2467d255272024194f19106fd4caf44cd173889920e88ccc4cd3d52943378993f4ca48d7b17418ff53c7fccc8790f919fe99222918cb174a88b2469916e95039ccc838da1c43a8d4ea9)
(br 95
(k 7 9 0x2928ca747fa644e857a026b069a7a0d332326a8c88ca74358b22473d32a65fa244a72ac9d2658b1b28648c3cc4505286711ff198d91711779a47190f652ae48ba9e3de3645d1f799310da3ad0ca3a7a7d91a65fa950c62867fc6ce2525192469962852c5c3a89d3892b1912a0726d19522b9075195221ff3346cbe43a65fa9f)
(br 83
(br 84
(k 6 11 0x15f1b237112670526691d3c82a232b17a4b47ed1cea2f6ca06d1c8d32d09b1d10ebda89079ecc422c854f8652665f4c8289b4769c50ec50f7428ff17d322647b4a88328c20cb62fccc37bcd0f1f)
(k 7 12 0x5b9a62dcd35290a34cb73f4d62dcfd20e79b4cfa1fe6b47d7a6909f4287f9ad1f4a83e8d621c6b4f92a511e63cd1f4a9253a2747987990f598fa55fa4d4f347c358718fa757b1902ecd42e8cafd25a368657eb1522b90f31471f7e87d47da60d69d09a32bf443b4c3a90ac54f851c7c3fd1f51bf57a99))
(k 7 9 0x48c9f95f1b43c3b8de5785295e8387cac52933070eea48fd27632525329f043e568b3b4ee45c3b4be22d5f1b0878790f3795f2b0fd4cc7d06a92368b89f20a549bc999587992d3f522549bc565fa1fefd4fa663e27c29686548c550d3e5305947dfa4fa660eb9)))))
(br 117
(br 83
(br 84
(k 7 11 0xf331462d549998b051113aa7627c88b5e2f3d0a13a9119985110e8b8a13a8f67a0931bcea3d62c744f8f61d52a27e4f61ed3439474ce0a226959cc39b4dee9d107416628f9426baf420cda106439b4750f751ceb691e94f2e49dc7e320be7507f13cea69509230e7471328327c28e76d73cccafd0c52881ec6f28a1489a36889d542ed)
(k 7 12 0x284699fb490ed6988f9dca333dfa9916627afd4fae44792648867bf5325c8879a6b32e47b4b14a588d74e89d3b54217ab734c959ae79bf6921ee8991f83b4c1e71f3b94635d9efd4c83f506b326a5b84f1ac509744d7ea7d7244c48d3e6b9e6fd8c9cc2ad6e2cd32096c3d8ab35c8aa9e7054b49aa5b1f8ca1421f3d21eed5b91d4f487bb5a644d0562a3339))
(br 89
(k 7 12 0x464a9132fd04cbf5193990a25e6f23c9f938828ea955484ac6469a64a98fa744ac65549190de41d0f45e7a7eaa52a2a44f55307a48b708f43e7aa92644c93331a325b9f626b10f25c8879bc7ea2d5222c4f20b2b04e626852c83ec4cf25cd052644c89d2437aa53a1bc899731f20e2e61e89d1d32c51521333929ea1a56a94961e27457d6e6914769a64a38ea50aa626ed)
(br 107
(k 6 8 0x27c5496e51a741be7a3e84ca7c4e97aa9418a92652ab10854587ea2d524ed055bb1420c955191724e8c98a8b828a320ca12562213e51c9c2548351c5dfacf)
(br 98
(k 7 10 0x8313320e0a2dcaf958998389ca3cb71194282ccf672af89a2c20d4a41c47c4d161fa774c85090647c4dda0651d5170723c45e3a45dfa8303da0e26ed57aa4958a94189992641cde0a294af2ac8e8afa3a2c41c5e26c7)
(k 7 11 0x13d132fd2324cd529d1fa938bd276b216e69b1cbd9c87e9d53220caf13d89c5d52f71169c92b4dd138e93a2728344d7acf24e44da634c69c4c69a653e0574ead38fa56834dc5593a5145b93e57d74eb1354bb44c9561564f9d48bcf48bbf5ee1fa20d5e951fa4b4fd4ca7d9eb9)))))
(br 105
(br 83
(br 84
(k 7 12 0x3ac453b12a62891acc4990ec512a17d271f3a8919d4f3246a7a770f44c9b2d0716283d266b304fa5b14a13ac7487905a389353e3e3cc9f9993b27cf30958f9d48993b4ae0ac5ae8f78e9b447d0f44e760ea4097c47d3e3a9cc87a7647e0a4b3ce5618a8fa0c958d85f1a516284258aa4ad0f36b150e9d14253d1f4ae1e51d2b22c3ad2e26ed)
(br 156
(k 6 9 0x4cc0443d1391881286233d29e3149ea86271d07d288b5d3c43ecb3b40828c4d190de40c153220355414a1202414a199a2c8990f8f90580accd29d26e95a3e80a1eed)
(br 75
(k 6 8 0x1acab2cc91a0e3bc82b3de68b14740447e772b11fbba76f37ec6479a0e8293b48e0220e7540566990ba7e9e680895a0566b9)
(k 7 11 0x27447e0279a84809da4ed243a9e6116a18093c1ee6f47c3be02f395880a276120282c7cf39d8f312b1f8d841cde8f859e027379cac3ce033b11f7993f1b27a643a90e1b5321b5220ba3a9cc6d59ae42859e22ca11429d798598f344c4ec1d16a1809333b44ec069241d0544d013cc8391f1434789a0a41d0548883cf5e612377bce02734c86d10ef306d4cc0441d05968c54049dc7dfa9113240acd734b))))
(br 89
(br 118
(k 6 8 0x406966928234ce43d84b8e66b43a847fa1e47c4f09f4b89a648f9fe47e1e2741ecab4790e6d116439d626a9)
(br 98
(k 6 7 0x274559f43d881828595594710f3354a2c4b49a1fe972028f9cdfa4e90f44c80a1e6f22687a03233fcfa99)
(k 7 11 0x14b4ecab9c9f441513a39fe990594586f03d4152752cb28b34895c9c264d6971fe89ce4fb331474a8de3e9334581de7fcccfa2f516a12969392725c879988745a54d61a49d8693d9567d0922acb248caed1c6b4ccd28b4e86f0efaec8c8ebfc399339187b0b28b7fa7428eb5c9cde9189ca4f6b7f9ad3301)))
(br 98
(k 7 10 0x8399e8b07943dde0f223e768b89b1c20cb29f132b91134e9de3bca176888a1e95bbca5c1c7791e3fa663bc8fa3c4d1627c528792274776bbd32ab25614b4724c8389f89ccd16226834c8419dea13fc4ad062addf0f0711e51e5a4a14fc4ddaa9)
(br 92
(k 5 6 0x3dccf0ef678ef51893549bc24f1f5186d3f41b4a555b3dde99)
(br 80
(k 7 12 0x9cbdc4bb3c1d5ee13334b1d3a1063593548ddea306b5e98eb711347d8e77aae027d1de9392e3bc23cd3139c86954855d1c9c8ef23cd3331fc41d2322683bfd7a6b20e938091113d8791d80cacef05e9dc6ba5c1d9e8b05e93f137b8bd6789f126fd1f467867c8cff35af602990990feab898ab2653e13e51880a1f69559e40eb13aea65de11f43d0628b1143dde27ca314683899d552ed)
(k 3 3 0x26454a7489946cf))))))
(br 121
(br 83
(k 7 12 0x11f06b1aebd8c85ec64a98fc144e4b99a82bc9d2467da589da5d729ccf5de33c9dc7e3247d530f1234ad5e2e56f23e4edde95a5c5c946a9999331666bc5e962649eae413c7f22e7b4b0a4a8c8c942b999877a6440942b99e8992e5198f9cc77a3e56519265ae970d7998a38faa636fd)
(k 7 11 0x59c3c4cbf42fcb34c863a8451b5c6392a0e6a377afe669d13d4598e6b8c70738da96fd5f86391f519f451e1e99040d052351dde8b59ac452c28556555672709393a475d4c8b91deaf09f45b5c39afe661667b1668b0a5bbd425f966ab8b9132ccef1de5fccc52d7f1763c0495883d2d2ba08b91465c97e6bbf5321ac95a0e77a848cb5d16cf))
(br 89
(br 149
(k 7 12 0x5cb14246934cc042c491d2d2e25ca957a9c12eb97fccc4c93b3fd114bc7c5491327ab9629593fcb71274ea4e024444a92d5cd063e25d3947c9c93b35d4142916b70974c93d5cb148f9239eaa54e25ca14e44cb148fa2622d4ea976c3c23254ccd3a1bc1a56e7ea2ca4a3244d195b9fa7d5894946492adcfd809012268b202276267d629012c480a74c52a5dac7)
(br 137
(k 7 10 0x9d24ea5ac5011264eb1491a8e2a63e8089f28e6762a6454a8e62a028b2764f4459473b9c93b5491f4045043d5c86516d533da5a9c2869622d4b4c89aa5a2843ada67a3d22d52ed0b1316762729355899828ade8eb14044987d4eb1516c7)
(k 7 10 0x9313ea714e5c8a91524cbbcb9aaa3b330951f64ea587d29e761267945877a872722caecec564e74b4cc044ca8e04cd2dde0f457a2d3b54cf54e4ec264d6ef29c4ee7ab9628bd45e0231422d32ef1de4ed4f53aa5db0f)))
(br 85
(br 137
(br 98
(k 7 12 0xed13276c3c5c8b9539da0e6ed4ca7c4753224c9f15e4f89f879ee830797ba3c3bce6514eaa176aa40ba328da1e4fa9ad744d6bb3d05f4f95e4d5115fccc27d524c89facbb6368b053438a9418508f31d03d3ca733d275160f55d0f28b07916682932728ca74fac7)
(k 7 12 0x2c5013b42c49d1db277ba7cef24e77a32a1a3e4653a464a3ac51f3dcfac7139264a924e549d5ee4f59e09145d8e7d2b24cc744e4febd8088cb1c2fe669385fcce3277a2d3a06b318fe9f0e643ed2ef24e77a6458c453f90f3bc5f4e87b9475d514eaa976a848b932b91160e6a122c2857b392e66a21427e671b8c91f3b44e67a76c3ddea7))
(k 7 12 0x1169d24a1de6e3f43e9331f1533741bdc4f82be6e95a0d5250ca3445deed11f7bae476a3e0bea92e60e13e9913eed04f528be2671157a2c878ed4f899a2d5f2b09f4c9db1f418991071727a2733ba193988bb5dec518a52c854e58e24441922b1126476e641b15162742c932b113345932c54fafc3e9429c90f8c9112442236339a728377835a3e9d27239a857a214991224d51f39ae53ea7))
(br 141
(k 7 11 0x2729d8f89c93254c4dee76a847bae4466724e5de07a5cd2c779cc8f8ef2f67a76ce56e474509d450a0d52a72724c82ca744ed133fd3b399984e9329f13b398f91727d397bafc3bd329987d589193f49a962ef2724ccf477c7c7e92d3f63e246751fa659eaa54ed7)
(k 6 10 0x17f271da5eadcef1daa926626b3949e0276a2c8093d538a17699e0bf3bd3b3347c4e66b0133d8f4b09d5f89cafcfe4063229c9ca0cbf17a63a856e29d533b))))))))
(br 126
(br 140
(br 93
(k 7 11 0x9d22443a647fa469535c7d9ae0fb5fc9d674903dd45451f627c874cd363e224751f43fd0e3ea55632b1662ca3e4b864a46992249508913f231326f599545997a4aa5d46404955886d246951234c9557f17)
(br 84
(k 7 12 0x1d62e5e63ecf34a875081328f33ab5d46a711b3acab0eb448eab3438a68f3acacd2a1f62062e892663ae2e2647da4612b599d984419ae891d67ea751c7c45e9aac899aac95a66b3166fba48959ae53bac95ab22054ef343b140f395a0c20df6c70eaab62899a2e95bcc95bacfb5387991721ea795917759274fdf71f0ea64a1e95ccd66b1)
(br 147
(k 6 11 0x27e77c7ccf14979c042058a4cc95d6c7d8a0cad0f99a54ef2ab0159ac47d867a02a32f5ae33c33d3379a8cab7794922e77a82a4ccd0159cbc4052a8d93f45df6bf)
(br 75
(k 7 12 0x2768d88bbbcb399a8c798d314e6bbcdde639011f73359cbc5981aeef53bcc29dded3246959f6999338face5e45c9d9de29e2f1f33d463cc4ad0653bec7da56b358a042671f0b3449330133c448a34c86bbeca340a9e5e2243ee7e3ee66b358af44042c6668fcad661decf47c9d93f91c045393b8fcada60d353a672b28a9da825145399f4199bbc99a3f17798a3ac44ad671f33c67bcdf695)
(br 57
(k 7 11 0x1d71f46c77a2f2303158eab798ef2ada67d91f75a372f0d74065e3cc2ae5e6794efb5e8ab12aeb8b85797e51c6ddf3311f4067e31de62cc47ddea76991f4cd17558d729c28e66ef8d853c74c71ae1ae5994e812563f177588114ec90754ee67490b129d46bd1471713b8fb1df76f)
(k 6 9 0x639ded30b38bbac5998efb1a67d9d6638a3083a8bae2e2ccd3236a377a048ea02276c779843bbc8f8cf638a714e4b77ceda614ed38d91731df631c40c5dd695))))))
(br 136
(br 139
(br 93
(k 6 10 0x27d7e5989f35c99afd2a5926a27e922cc951669fa0a2421c43b14d74194e4492aa9089aaae451829d0e4b9d47d12e4fa25662457ec9)
(k 7 12 0x49deebf192a72929eb5c7b844d2441aa58a58d4eab23ea0864a2c6497239d2e7a49caf25cc50893150e2752b3347c8795e4ba9c555521f592b195acc1cc97449723dd522e47bd252227a7bc8c5ca7b1f4fa56054cf566b13dc519eea76491b28daefb1ee8f8cf5c81535b648c999ac46492b325531f5981853e95a24b913d4193ea95382a67aa7057a0c734a841a254951b3daeeb))
(br 125
(k 6 10 0x27c2c65e8fb267eb314e4bc973ad6e0733aa5c152758f83e8e75f58bad660c628a55762c5572b0abaa6837ba160e69515398a7e838f8a91ee5597e6e11f599d458aae56c7)
(br 83
(k 7 10 0x1331571b266438d742ceb9faa41933f858c999a5e3ad332ac43cfe3e91acc324cf9186bcf4ab13d3993d43b4e36ef040a5c4aabd664bda65d84aa2458aa49e962c93a8eb2ec5d8735c8bb6486d54acc9e9763be96d34381ccbb43a245d92e52ce60ba329cc6d43ae5572b)
(k 7 12 0x3ac5dcac2ccbb95a1ccf17634dde3acc52ec25d931f0873c89764c2c8798a5dd05667d0c92e4cf2ad2b4f8eb2ecab176d754880b2442cdf491521cd922244bb24fb5f11d858c95d8a8a937d21f4b504649735f95a1cab59ccc31d7e42ceb6b8d32ecab95880c8c5264e98c2ca4ccc358f21cd620fa39e0d2b2b1019987912aa9858b14042c5529595a1c9793387aad661015999f2318a67b4dde8b))))
(br 128
(br 142
(br 139
(k 6 11 0x26a23e8764d2c4cd7e11f438f264d2cbf598599e49aa845f96653b25470b12bb4851932b364aec5ca922644dd33518b3458bf5ddacde5a44bd254a29c892e66af3)
(k 7 11 0x2aea5cd53f4ac21d66c90a4a62b39fa569909f2bca30d793a2cc77986b12342e7e95a5c5c94f4b698bd1932b5dd3c79879a9ca15e91f0a4a664ef327693899192899fc2c13245d667f23598f317e9bc2d8e2ec5594e14e8f1933f47d674b0955d84fa65a6f795d742ed593252b4f97a2a2acae4264da3eb256733))
(br 139
(k 7 11 0x59895a26d25cd74b4a55490f34aa92a50f25a52b2318e28c55d4b53a2de62ae53857d7656751f5662cd76c905fa8c6b9121a54ef3112b316622d7e448bf34aee92216a31deab2cc2457e598654aaed722fc45a9c3294ea30a31f512b317e10e8959aed9335)
(k 7 10 0x5b98e55cacd7192bf2665b899b58999d47d64899989339aacc13331050966a75c8b364cd6570f1de15e751f5664acb4bbd2a15d4ccac2851243d32ef988328d32fcb33cd64598b353ae49d9de1627d59b266b230a7449230ab28cd377994598b334d2a34ca35ea853209f142b35c8b364ccc34cbb3cd123ccd30f34cd769f142b35c89f0fab364a9e6b1f)))
(br 152
(br 84
(br 83
(k 7 10 0x3dca3409345190e6d06d628b13dd233a90f46c368ea34c8ed23d08e9070b9f91b236f37787d9665d9e69512a3cc39acceab195cb409528e167bc748dbbc4b8e62cc7ba4c9f2b3aa840eb0f598995d9e63ac91aedee13f6bc6c6bc3d4665)
(k 7 10 0xb30f32acb358b144aaec508ca0eab3146652869f0b18a42cbb6b84ad23968cb1f0de4187328ccb0b59a64759e6559762ad422c5de2ec5da1c77976a36b89925a752167fa1c5da8cb159ccc4a9760e6b32ecc728e1605ba0e568e9d5ee42d62fb))
(br 76
(k 7 11 0xb10bb53bdc0e6d3539275788f9af2d29629e3e655da545da4629ca18f8a74488358af4959768e89ea672b87843eb2919fe6523a919fe4aa7f2d1fea18f8448e62ee56955245ad593782ed1239cb5fe91994499fe91a8616b30d311f4ba4ef38789192f79cf4b10a72acbf79b14519a655c7e36ef)
(br 68
(k 7 12 0x292b30da5d9665ea9c5d94b3de3a4fc93bbc59cac538bd25656bb87d040e65da9c8d8479feb385a8e92146ef11d42d1f075859bce62166f43acc4767e2ccd33cdde25c8faee56a74acb4759a67d976558ef5185dc3c7dc7c21e835187321d2b0b5985e84fcfcefacc7c26abb4f8875e8f31e6a377c6c1df59308b312abd4b8b317b2b5dc3d4e650c73bcb23dc59a9e6a4bd7aa1)
(k 5 6 0x14a2957ec718a588d312e87bcd4eef069858a73163749))))
(k 6 9 0x1629795a9d6626ab35dc3c2fc21d12b35d8fb31def1d0f33ee7a2fc99acd627b845afc5888744acd7717)))))
(br 117
(br 136
(br 89
(br 118
(k 6 8 0x449733f177494e4a5a62172759795d95a72b729252d5d44843a2672d312643843964b91e887289334bc43cad42a9)
(br 78
(k 6 9 0x4ac4cce65d8459464e11e730df272ecd34914249e0a8911d9988eccce644d054751f938b141577190751cd2a17c8f22e829bd62a9)
(k 7 10 0x4991269c7c4488741552bb139449930b0893261642d6e225a67d112428b74a97620453a167229c95a3efb25664ccc53889a8c5d5242c448b953b4cba04aac5929cadc53b4cfb3d1524fd2527f3385844a7c4fa8c44aa418d3e3250e955d8a123e256662567f1909f91e165ba24254ea0da8943aa54f1d)))
(br 99
(k 5 9 0x25485a564963e05d44d7626266f733df71d05590f5d9288b899064a8ab24c37a0d529d)
(br 139
(k 6 11 0xbb0a358976d71762e54e6b8679da5dae45c976a70c936b5ea27f028aa4bb51ecf899af270851ccbb53c647b9764d551538588b151976d729e7a20aa74e82ce89d14f29f0f28f26657a8495a9ddaa9)
(k 7 10 0x579766314e5dadc33cd7938bb12789bb4b127b055b8cf3b4416ba9ca9da635c20cd30da2eaac69b3d124f572a79aa7c2564ea84588bb4a84a912bb43b5e6627e5db5df61d4438a13ac744a8ea23f5d4650e4ae0a6d0754a82867b2b8291f2850e9d53825675aa92b3cae4699724194e21cb795a85daa9))))
(br 140
(br 133
(k 7 11 0x18a9ca7ea714e23e5098aa79fc742ed06479ae20b3f53a7444e72968af9991f49489a734f11d55cce6a2a437a62bb3253910e518950dea34c94399c742dd5b50e3b059facc1855e6791d3251e3256692b1c879764d4a53684aa0b5120a2cca740d1525227354e8539673f1022cd46102b34ad463a26ab31769514e59a065b17)
(br 130
(k 6 8 0x314cf0812a58a0bb4a90317a8867ad32b1662aa206a36b53c5e671d04186f5dcfc2a67e2062f516286b8e65dcfc6bc9d9e2ec4191ec70818b86f20552a722e95ace669d)
(k 7 11 0xb322ea922e950d75488bd6d6658b1428dae25656cf11d54859d06560d33cccf4a9622cd46a79ac7c53a3e67847e571d45d760df1712d8bc7d46314cf23e2058ab39794d266978812a5ae9d1772d58bec2055e43c93a725f03ece526af5988b9fc50672af6391d5492726a63ce59e272325672f4ac4f9665589f4e59f3519e23cb34f881969418ec5e6713)))
(br 152
(br 130
(k 7 13 0x12505b9a68589962ace5a49d7a41cd72162a49962acc18b070ea368e64f50a2255b37c2d6627a1bea30710a2ccde69c2d3354a9e3b3f17a459322a442952d3538b734cc50f35d666a98ecac2ec29e1662accde0d72cc539666d37c2cc54c88e9b4bd2055317)
(br 133
(br 89
(k 7 10 0x2a49511d54a9cbd0f39f8f335e4e2a317878449328728e726522e4e4fa45c449074e54f3f8e85667f1d768992257aa105ba25460de5ba252a2725dbb5321a439a649fa1e5ba254e21e89265a72d08b23d2a1168f2bc2c62e6f0813795e47bb5461464ca25a6c9)
(k 6 10 0xc71064751ea9266254a98b88f638a32dd7aa1058abe2e132652857ad70ed58837cb4994a95d4b50245c6d06f7b83d45d431d5485d55d4493228d529c9942a67a1fd3fa5a857aa7))
(br 131
(k 6 9 0x69a9cbb0b12ed6e29e6a9f1929a98b1714e264a75daf45d9da2c4ed5b8ab21e8ea9da62658ab322e998958f8b3254a7193179e883284a75e8c523e34e7aa714e5da563aa9)
(k 7 11 0xa1224c90d751837aed672713d53864a8d762f5627baa46b8544a38eaa4d3538b116ea72ec5491d4c94ec559892acc1671d2f5121b451af552a79a81533b59ac4f71674109327ab32f56e4e5a62f552a795842a9cb3135539ae4d566bb26425576c904d54ea314eb348e7a06d41946a77baa62f0f))))
(br 156
(br 130
(k 6 8 0x8ea9cfb1275d98a50d4f85acc5d88f698d3132c559862a9d523dd6f2b1f64285ba175d2e9660baa12a58ac7083678bb6b8bb598599ae992a4859525ba84859525ba254ebd)
(br 137
(k 7 11 0x152752165496e898eb1c6396e28d9ebd0cf9a952b90899a823e3b691332d85acc48da64752d292d32dd66548b75e84fae4a90368ba9f559e66797a899aa9c1f7491262054e4ccb56623c911e42c91341057a2cbaa106b1e55e7dcb58ec5)
(k 7 10 0x29c2ddae2dd4e548a327aa1bb4315032d1a72559cfc47ced5c9ae3151f4945ca4aed5988fa8cf753cd45985b94eed2cc7baf64b2b142479ae2b6a153850b5c6ba3e50a9d7a11d9ba3e50cf750a3d8e28c51d0d3d064bb697492b6266862663f2d1425e89923d3d2f4f22849ad2c36d650e21f4326a5ed3d1f51c95670b)))
(k 5 8 0x11731c8bb5c16e69cb496c960e1da589765f1da2657725878b11a60934cebe639abb626b3)))))
(br 123
(br 105
(k 7 13 0x4ae3a76a7c42cab76aa423c834ac6b8e83ace49d929312564d557012162275d4766b393eb1c42e4a4d52b8981866a8ecccacc949288f99ce49980af47690195895888a267b4ad3e55ccced548226cf9ca3c4183dc451e445daa91daab63b144c952b91059883ec053215d3695d8ec05924451323a47d76c920a247014c90164913416732b4f8a12570523a85885c75354ae1f310c59f91f5dc4552a7)
(br 93
(k 7 12 0xe31f3ec214474ee38a464e18c719aafc244899aa9c7d93114f019590109122693174d646c504759323538a70c632616bf09f93bee2e14e5bc04858c95bcc6569522243c3b6224ae1e8362911272b97d843e570518a8f9f645e471122e43ca38e90f45c41a4651c748da46ab8ff51d74db3153aa49190f08982c6c2dd1223e87a266b2342e72bd)
(br 85
(k 7 12 0x132ed18a44e4f111da5c889a1ea0a0a76ce58b2b14e1e48914f3989cd44462e445da4c498c45f6a92169aa2e1139ccd4fa5745bce4a97d876a0c3ec4c13e83526660ff331cc3fc4c5ba0a88a0e72fb6295913a48d240fb1362848beced24a7d85ce57ec712b928b71f62680935044c4e6a22444c4d6e85ce54ebd)
(k 7 13 0x2853153aa447898a931d1dac914a50ce57ec70b98b8c54f8a94156e13950adc23b059c8a49059c97c4ea8622a9638b72a526fb1178096e43d4513e17aa129e035d9a82dd42bd16ec79c85f9ee4e5482de7254b1cb917a54a9c32488c9e2e63afe3629c53af43257f1724a9b93989844e6e76a4b395fb1e1605452ac939898b264f17216648c939889afcb79c8bd54b1df6a3))))
(br 135
(br 156
(br 119
(br 81
(k 7 10 0xda9929a7d02866ac799a7424ebd91c0435e464b4872bde65053547d3d898798bd9991636a7057ae636ed075768a72cd19a781f45d448eab3166c712d59bb50e264a1132b90814ca9c2057259bb55f0b)
(k 7 11 0x40a2d8aaf0a13d896974874f516a71da284c523c82a7a838587d2645cbb68608ba3a6ac510ea77983fa7aa728e9ab1626ab0bd20ac54f9011323eb14ed5584092d9dc1476a1c4b47d22c4d4ed31231330b3cd022f442d525ecf4f218a53bcc4952dac92d76c2d0e4eca394ef313b3312d1b4bd07b2fa764b0b82899a744cd16c513599a7a4b4bd22a9e26b3))
(br 149
(br 89
(k 7 12 0x62a7a2f4bb2f1119e8d318a8b97a1c9e93580c4c6986d2058a8596f051055458a8f85ec16174f10e25b5b62a3f4109a9ac5ec160217a874f469c15760db2d0794097b3d2a6a7836a76b30585c94053c2cc52a60a6da6911414a99e89ac4c204a92fc153a176319a687176795eccc2052f358590b9629b425d133504bae58a69a0429cda96aa50eed)
(k 7 12 0xa714f3d08747b1c18a6d5398f0517a2a5721dc82a0d8a2f54e33ca718e54b1626ab0ed3b98a4f5055384c9da831da41a9c3b5726b9e413b3353c155256d250b782a9d7abb0899069e9f49d639521e48584b4d59e875e90112f41552830ab6393f136297241440a6b1309d3b50e89aa54ed3))
(br 154
(br 137
(k 7 9 0x17a55b1c5e956b30ab0fab3448c70fab34ec7c359564f97a5cb3c5e869aacbd2ccfa2d6bd2cd1701166282ab156b33e8f32ad011573345b1422c99a8f1b6986d2745d1ed561b4c5275522034b2023ce8f3b11da5aad660d29d16655a2455c057aa7)
(k 7 13 0x42c5597679c7c4cda64cde6859333ce3ea7176d7276286bb998284c34f4948fa86ed85acc5594e6b9333b479a9d011565e90f2559d2c31e160fac707d41af409d9ad76614f8a976ae63e0872f686a7c2c449723e8ed1f50ebb599ae1ae6d3b4a5a7642d0e2174f47de6b32f54ea31af2f))
(k 7 11 0x42c22d8b13096a0b5b44d8a8092585885cb52576acc2accf8990114b4164b0b232414a392aed6620abb6b885c9479c654ebd176698a917687418bd2a4b951882aeca78874ee3ea310a8f8a34169ed324642c43c7d46bd538918a754aedae29ca9314f32b6314ed12f4150aa713276c7e76d30a979887415a6bb25a8f92d50d1f768ac8f251c7c5084ca04973c87951a0b1da7c2d673f))))
(br 140
(br 137
(k 6 11 0x494ef1464cd6628cb3538a78d8a521d173525a283337780d653a569b014ce5622ca71170114e4ed6655cce6a850c54597a959df2717a4ad3562859bbd1d0c58e89da9cda29c699853a5ecd666a9)
(br 151
(k 5 7 0xf32562a54ed31569d93a56ca762853b15e640454d4656b3)
(br 88
(k 7 12 0x4ac2c77bcc85acc8b93b77841c2e6b6f49c28d66bb0bb6b8499065922e9293245d258597524f430de3aa3e667997c938771bd767d59a742a5066b90b3cc519e6a953899a54a735c11caba86a99585d91c5d859177997d672d0a7798835d899a16631552707d2646fa194679aed66bd)
(br 81
(k 7 11 0x4cc166bb5ea5b530b38591f42d5229cd71611be66b35dcfc7997a3bd3a1848da9e3e67a023bc43acc779669714ea98585ea9c2f4fa1f50eb335d7735101598b30debb9f8f327e25e670b778539670b1666baee2f7508f3bc2053543ace168d93346c778bd21d670b4b91b2371f11e5988753c2d5215253d7aa71fe1b47d2f444cd50eb335d7767)
(br 74
(br 179
(k 7 9 0x99a2d4ef30f346dde10ea742842d0ea754b4c999e6404972a65621c699168508b3a92d4493aa90be1d4bda787543a5e16b30998f88dcccd32629abcd4e2d2872e495d5c4b9514395357d0c275699abcd66bb)
(k 7 9 0xa71def3096a9c9d77895a9d0a13143a9d52d32b60fa9d10ea79d8ef7989d47c4bc06561529312ea70da8e85d9698425d0e890fa9d85acc4d46993579c7d4e0d698a3ea79594354ca1cd4a19112e4f696cac9abcd66bb))
(k 7 10 0xab055a249d29ddef3172778ef53b4c22c855385c94e6112e898586d2f602b3089276161665ca4c891a6559ae77a76663cc46d0b3688f4eb4d4ea903cd133553834cf33693aa75491d1124c8a7549b4449f5664cc99b5c44acd7abb))))))
(br 128
(br 94
(k 6 9 0x45c95662ed4e9d1162ce964ba844cd6669892c15762473345c698a75d8559770536cc42ecd306f36ace0b25b4a2442c3fe16bb24e5db4e6299)
(br 154
(k 6 10 0x3289d1a62669d598ed1768a695083bddaa12ccf3592668b8bb3685da7cb376ae425689598b35d8fa34c5da9c42acddac9)
(k 7 10 0x3bcb324aed0aca764a988ef10659947171665d8b38bcae7a0bb95a7cc71a6ef0ba3e93a52c852eddab3a296445e6634c3be9693acc8b844c1566bb928892646997651b26626d08b9de991a6c910b34e8a42cd32d224cff82aecdb25a6869a16c705dc2cd399cac07b91ccd662468549da6ef0c914eef1930b598c95dc5e7a95)))
(br 136
(br 118
(k 6 7 0x284699e469966778b33bed289093a8dde20442d02972ed66b9043a867a164438f2b90ef558d34392351a868aa9)
(k 7 13 0xef539560b951bbe1642c25592216629bc25d02a75cd2d66059ae54e85699352ea35cf25c8b364a557648caf9573314e35d771754cf429d92216b35c90b4cd4bb490b152d30b929d52bb0a999899aa4d35d8a350c2e52ebaad34f85ace7f1d105598b32ec147699aa843bda64956705448bb2cc82895415661a68750ccc59c5c43a9d529d))
(br 152
(br 84
(br 83
(k 7 10 0x95c14a89de3262ea30b334dde959233262f3d10e0851b50f517991b106519130b13d43a0a4fb4e7e2ec5994644c2cf38bc744ce0a162af7992353c8751af4698b128c87859051aea30f39da168777885a46b310e48daea33ce2e48c3790e8282b16c8b58acc43aec17e0a43b4e572d)
(k 7 9 0xb31a679b145892b4aaec5e95135e3b0b11d42d662ecc523e858835dcb65677a646b9435986bcb51d4a842e5a950b396c165620cc718ad320a43962b316285a8ddf33091ccd662b6b362829556833bcd712d40a6a64ace1620a830874192ab3162518654ab5d7717))
(br 100
(k 6 9 0x31c53a8c3bd4ef31de53b4c34cef4484d56e4f5df4b539352671708b29ddef316e93cad6225444c747785f1f52a1e69753cf616b3069cac36cd52a1b53508769a5566bb)
(br 76
(k 7 12 0xd307faeda64b616b3082a0440cb462a4e7d21642d4e6d5989381ec83b5cb5770b34d2a2ecd35ecac1aebb93881628599468129617170a3256ea255753e90b368225670b0d328cdaa73165a29c91c2c799a685dd57aef)
(k 7 14 0x1de5ea845d8bd1de7d4b562b30da34e7e194a19a9355e82ccf35ed452d77a9c20a959e879cd63a14e8bc151d3697a47429cb32acbb368959ecac42d2a36c5c9ebbc2dcef42d66698a75daf6ea077966a73ecd44289a950a75d8d78b98e2dcc522e92c2d671d04bc2d66699762ecdabdb4869a16b3083598bb53cad171665594e29d0b51bbc518f3256d35388759853cad175da565a89))))
(k 6 10 0x3cc5094ed32264a96e4b5124ec9e96e77d2c77a5d4e16f2d589134acb710ad325aef76acc4a84753d358da3ea566a2542249531cd44c8874ab4d66bb))))))
(br 141
(br 136
(br 118
(k 7 10 0x106871a651a8421d7651ae428942a7053b4d129c8bb5c9514e5532b156106ab28d522ed8a28c3baed722a54f171f64e443aa506c71725082bceab99c8b9107374f53127aa8cac438f251ce5562a443a7c54aac54a72a70b254a85a6ef)
(br 139
(k 6 8 0x55a9c5fa7455b14538d76289f5589f324779524d4ef2a54ed751cf435ea229cbf4e8256a27f3146baa67abb)
(br 125
(k 6 8 0x9d4f4d70931268b5b862a7d5620ac526636aa49996e27ed22dc7f98ea2955dcac4e87f5f889aac2a5398291f89a0d8ac7)
(br 83
(k 7 10 0x2ba9998c0e6bf117139a882a7a634cd355d93d2ba9cc142aca59ac4da69f044a1c9528e3a11cd708fc157621da64c51f23ed751d74da21d05226314a143b4d3aa911f4f450ce4ea1b432cf5ae0eb1f10e3a88764cf5a61139aa753d2275d2c64385ae731f899b556ef)
(k 6 11 0x216bf176d7051cc4d785bbc34c44cbf55cd53e037a1e3a27c8b8993f8f9052ecab18aaf95a0c51b5d520a941a269d09ba2d06c50ab4289d9cafd8f33)))))
(br 140
(br 125
(k 6 8 0x15647d6e2a54e254254db055dcac3cc4a907054e96227c5f93ef320a8362b1c2ec979055d9cd4e1334fac458aedaebd)
(k 7 14 0x27d8a8f9772b09ca8e16ef1ae5daf4415762722ecdb0518b134f843c2c47cc595c15131394fe3ea314685a272d0ff43a0a89a755235c4d5394b5e70b77913216f312a2a66d82aec7991f5da8d7aa70bf35d050b16baf57635cc73be1725057af54e2f5ae4e57e2bcbf0831ade6a37789dbbc29e5a2aca30c29f4e97b35898c716953cac2851f53af60b33))
(br 156
(br 130
(k 6 8 0xa73ec2a54e998a92446d62cac6b889112d7146a153af454a16137495430b5f82866e143375f8a189a2c2acbe17e8b8993f41bed8ac7)
(k 7 11 0x7786b83d53bbe3e3bc77a9ddaa30a34cced77b4c7d8a96b8bd2a4a35397ebb1ae28d4e1428fa9c1164cabe7ad75e89b949147379983e9429328cc992afd8e2bca70a13dafc53a6a5b94b4f5daab13147d4e3fc7d13343133315f8ae9f4bd27542a377c2c3bcbf26ac75085cbbe3e4d428d6ebd2a4998d38fbbd4e26653abc9aa7c5654eef28e998bf20cab7db1d8b13))
(br 133
(k 7 11 0xf30bb20d526386395ef377b1428d522dca35e98e17af377a844a962518bb15ef35e844bcdde28c47d46bb23e77bcd52a716222cae9e6ef31cd21768b294813bd32bf04f6ce8b7795e5f82c55e5fc5cbd5db5c639de6b8589471708b1ce7aef538bb28c8b106ef12651b1d7ec9)
(k 7 12 0x2fc64952a727a09564d457ebb3b46b97e14eef14e224a962a1c7798ab113ebf558870b12657a54b5c2653e54b149693d545333293d64a544c89eaa2c94a9354fafd760ef5398a8709eb254e5da55a70714e5f8d73bc6397a12d99932d777c7ced518ed315a62fc9699295099a54a353aa44a8a353af576ff)))))
(br 147
(br 89
(k 7 11 0x8295d88ccc64b1c8c93b5198e13f132a69592b3be730526a44c9fa490595c46669d133888c71df338288f22c9927e26c511f889454ce0abb20a5d99228caec4e222748288f89ccc92a262a49d82b1c1f53a2e5133aa8e730b13f3bd46a289d13a3252a6d21689a0ac71dea30da4748ec8c8fc2d4699ae813b11b489564d2c254de274995198f059282fa7c4d62695a3ca9a6b1f26a8c94782bbe6701)
(k 7 12 0x1114144993e5d8c7559014a8b951a0a10151af4c735c7c4057a0a1809929ca3f0b6389c8808759ca84c963c2d0595a3c1dc4e9da8098a8b1da22cab62a7e6a33c8f1117699e2ad8a9f95888c2c4ad359ca329d232cf26b0115627d16c563c4c0a16798b390a32ad9f198989d172cf0c79cb160a2743e972cf31418e87548a4c4d56164a950bb62220a9f0ed88a7a82aac414d69aa4688a8e02ef))
(br 137
(k 6 8 0x2aeefa5a9c2058a4ae1627cef1de8511e4f9dea999c64264c723e63c2d662ccef13e3fa2c52b1d8a4ac67a168fcd42ae816292f9e8ab8fbbd4f39)
(k 7 12 0xb31771947c95877a2499266a98fc143bd4e2ed661931f043cad4ea914eef12b3254e62976b398c1c25cbb2645d8e6c911e8fc654e18a8fa0c8f04a90e51cc67e4acc9478950759fa8e3ea75498e3249507353aa4438e6990c73990e892568f83acacc92eece2d72b4391f325471924a0eb1f51ce5670b)))))))))
(br 128
(br 129
(br 107
(br 93
(br 95
(k 6 10 0x2751a4946f5295710b31646954ca0c3086f4e92545d4a4ca1c29a0e2655712399c1eba930992355e47483aae692453a8b1353b877499193f5324d51aa3)
(br 81
(k 6 9 0x26a8d2dc1f4b29a8db1911a27a5910e274ef35308870fd0a335369dc9aa5cfa4cc3c3e87ea652acf)
(br 88
(k 6 9 0x224951f4cb350bd4b90f3bc9c48e529083e9966a1f46f9e8419964b0b0eeb713a528499544c9acfb19)
(k 7 12 0x8d2648c91a9d08d9289ad3e32a50fd528879faa5274fa4488716c45e6afd0891661e9d3b89d035c64b2990892e66a8d598b30b337a6446437a35129d5ecf41266d2f5222f41c50ab34b82dcfb0f0693b9bc53c6facc653a1ac92a2e7704658b3b35a2d4a1e4a527a32a32a79bc858af33e3262c8d332118a5ba6a474be14a6b1079993592a5e1e1e59e4952117b3d12646c1c459955e48c7ea953295))))
(br 69
(br 142
(br 163
(k 6 10 0x3b8b5449ec2d54b27b6b579214f94c2f6d63f6770706d095a7bf55e314fd1e47ec653e0fa3cbf4449c56a8f2662256a908753c92ab708cabc9f33c1dd19224728f7e89f2bd6ea3)
(k 7 10 0x5bc848596eb513e5f99f3519f3f1122648916e9d5fccc3b93b83913448932743196e8913a4cb157f5d1214989aced9e2d429d3e1653cc54648999a5c1469096b3d9389f14a8f13ea797b1913e8916a2d5193253a193574cafe664d40d23cd3dfa3f63253c9f62a945f8894fb26766b))
(br 82
(k 7 11 0x21c4d4faa30a10d67d315fb2126a9c8c946899c848a90b90d3e9a4d433c9da166ba7c85fa6524e3be4a24a3f69f3b909dc679172172706b3c8654cc85fa28c7946925277211328f445de5bcf445e6a0d75992a43070a23c94d1df3d06b9ebf4b21e6a33693321c4e667130b23ea8e6a53c2c8fd1b59e6282b29a7e8e4c535cee4319)
(br 72
(k 7 10 0x6541e4231444cd6269f18a498d61bd1132894b14fd4d60eaf0899a865469172b25666b1526b1129f217e88ad1c4499f35445dea32529287722a89518fb5751526627cafaecd6260c5298ef3b90adc2648d629356786f252b74e88d499274ed0b0594ddfb1115e2748d5acd4d6bf)
(br 62
(k 6 8 0x2d49092ab709e11a6b87919225deb30933c8d64aabc44926126afa38af3589aa359e0ba5bca5471123599f350cf9ac45dea3)
(k 7 10 0x1fb3d1fb29147150997e86553e9b211fa9e94d90c64146cf3289d8c89528d12ef044c64b54f8951fa4697a99599462545e9fa99579ac575212dafd5f8bf0bf4e9c441e1e55d7e8d3bd66484bf5b8369fa838fd329e46b11a7eafd5e1425fa744d54232a3418dfa778c95ba254669)))))
(br 125
(k 7 14 0x4657ab127a4657a2c4da7e88f99a7c5887799d2ab704f42de671d4a6be9ba7e5b162974f8fd25491a959e24efd27e5b5fa4c64a2249c2c8db19a3927294931b449bf45898c4aa351e13a5ba3a939647e91a4a5266d16e475fa955f8b923a8911a4749123a5544d248ea4a0898ebf696589b4a5a548e91d5b84c954a5276324551114b192671d7e9653e035964ae8dab1a6c8c91a6e0dab194c45dea3)
(br 133
(k 7 12 0x5292abf0a11f6420de30ccd1741abc8c857a457e4aa4c43d324952e13394bbd0f4493309925dde87ac45664b218c827495284aca64ce287254bc3c1f46f4e9254b88cd65325abbc4b87b4c92a16a993584c9ed26af9e96d13d7eb3)
(br 61
(br 81
(k 7 11 0x8933c1b51a4ec942769a9ac938795e48d3551c3ccadcd69e6b7788ca4e591b495679f491a4a1e62ccf464c764e1b45928e3599e4ec856b8c94714b56cd7237782cc6493a771d09f33e77217ea641b4ca165353b90f33d12b5)
(k 6 9 0x56e2e06b9eae56a9f23a9e84cd1ccf90abc15e6b2564a1b4954ca4c27aef9091d7e9191fb1db585795e2e264771324e8af35cf487a256a24c770ef2b9263bc8d35cf44993b35c664ab3))
(br 53
(br 81
(k 7 10 0x1332311d99bf40cab6cf42cc5646ef09d8e8992c963270faa8a4b3524a43e6a53d150c9a7c750f7e91527a1329d4869f2377d2c5243ec853224b210794fcf64e1331932535318f309f8aa4a5a8fb354688f27c529f42263a8a87d90ad44f54f909194854a4752164a65fb3b)
(k 7 10 0x309214ca7c92a7a5f8974f8bf26a7ec1d5e49436afc2364a9f06d62abe96932ae264ce798b522a2b3079293587a3494a3afd11ab69129ebbe961de83a5caba0e9f0299c53e465de41c5346c9421d2e1728d4fad42e47ec747e91b591c8ef234fd64a6676b3))
(k 7 12 0x7d1124693a418954393e2d477ccd2eb319e2346d929332bb250b3153086d5a88f33cfaa3048ddf334b8b52a23accc46c953e2547d2248aa2e1847d2d63afd22a3e9235aa4aef5189f26a94a3abf2530f0cf9aa528ec952608d3b87d4a846a54b14b9254ccb54facc23c8d225256795d1354696e27dfb33494c223d0f33cfa27c8f2fccf5aa8e765b)))))))
(br 92
(br 142
(br 89
(k 7 13 0x4a9125d927251fa51bb44b926b50fd2d50e45c734a97c4990e1264ca5d8a157470fb2e956975bcbc76862c4c69a1c7918a5b9269528eba3ec23912ab12a9090b34cda9928e8e2652e0f23ebf4d35aa3c4645acae1621c3ca4c997e83ca4d8aaf169544da1e44ecda891327da55fa23295628890f295146909d56e9f)
(br 79
(k 6 9 0x3ec6b0b7899ec3ecf2bb24a1e5da315194c85fbf56a50c5b9474717e5952df65b26a28635aecc641d434adfa8719e629762853250c2ebf56b21)
(br 54
(k 6 10 0x10ebb0995dabc216995fa8c7d97e4787d97e892169926a42e8e8f2448e20c6b2fc464b59aa3cc623da6ab)
(k 7 12 0x699765b9565fd742acbb9797efd0fd5589369ad44c8594d5da34d6a07d47aaca3ae96c28cc6146509747d7e8a111eab69a1c5d8ab698a58b8ab2fc4999e5f9a6a14c8bf28cab1434ad26d35ac844387b294fb2427e9f693679762ec7da4d7e10b4cafd46176872643588318a7e9e656935788f2fd253ed6e95))))
(br 118
(k 7 12 0x5545fc9493a2e12b509668d9e84dd7f271669398a1ec775bc4e535d16a2ecb37e824cb35aa642cdfa5ba86ba92a725914649d7e0b349cc589d7489a965fd565217ea598a2aca32fe174f10b5fc9e4a6d19e45d461f45193e7913e8d5d852cbf36c949e9465fc5d5629641e7aab0838e636a350eb30da59a8c4694650afe764acef142bf938b50ba3ea845591a28e7628c915b8cf266ab2cca350d762735)
(br 126
(br 167
(k 6 9 0xf3aaa54918508d642eb2f34a8919ac93a46931323eaecb33d0731a6771ec6990b279ad6a33c57946bb3e84197ebb8bcd42fd326988733c5965685a652612e7720c579f441a657721)
(k 7 10 0x2652b230b5918479673d8bcd441e6626ab35a9f729077cccf34ac64778b38b8519dc6b20ca527a95c8d322ac27d1a4cacccf5ac844aca312195aad1e28c3ce420d7215aaadde42c519ac8b932ab2ed7e564acabb29159ada57352aa24e87210fa8b93210b2792e9312179a6a2c9ad6b3d599f727))
(br 158
(br 90
(k 7 12 0x9389ad3d3b90aac959214d59e5184ed2750e429aa3490bbd5610a2c88d9a89990aada6770f33be4249cef2e82da3cab0f3559ad1a9f093558f625caf28e8f85894a8e9aa47213589f5742bc99a3a4626439234ef35c86762ba9a89f35a3447b4e26b3)
(br 62
(k 6 9 0xb2ab29ea3135879352654629e77a0eab2ee4277095a4d5e5b9a62bd762bcb73bd469526a45c89dd52a2dd2344c4a52691c9e4224c2ed5e8d34cb71219dbbebab3)
(k 7 10 0x9f15e5d96e9521691a6a4d62613e553bc4aade76b326a4a94f0d73b90899a433b59c94518952c94247855976bf9385194e7628c52a6aab898ae9746985534cc33b26b1359c5c89885a473344c85d3c42d452a24c52926919ec9da9e771565992685908558d65746b59c8434cbb1acb390c8d1a99)))
(br 174
(k 7 10 0x44c2fd7618a47d3cf641c47d3c2b99f132fd571713eb50b33d97623c9d9ac9da26b35aa3433caf22eab20f3ba58ef5181ac93559774f908ab2dc35926af156cf899f47b90e2de42518c534c41e76b74a84a946b712b90c9d663dc872fc5fa7c998b6952b2b305d9574f9a8a797f351665fade7721469231598397f3502bc84bf9aa4688d3c88c9cdb25)
(k 7 11 0xb33592e778cf2bc43e56ab2ce961774f9785bacc35bbd47350b32fc7b97e4315659d2cda50c23cb34b8b335cee422ec2ce965fa4325121599f42ad9e49890a269334ca5a5e90a26ab2fcd62269313e6b59ad66a8d))))))
(br 137
(br 98
(br 87
(k 7 11 0x254a509cab2ab1ee6a8d474ae8a53dc5c5588d41d190d61ac6d55d3d267d26a0b348666a3cd51a4ad1911936984909219aa2e2fe668da682cc3cd36d3331425a4f3218e91d0d28d0fb210d26d13546a46ba8b2420bf99c749988b48cd521ac8652fe92116234da7327e52ed)
(k 6 9 0x45adc1e49947a3223e0eb309924d8e6785b22c6d47aac4f87da4c4696249a2d7e3ec4f88d2744ed757e8b5ba444653e12f7d9dacf49883106bf23c49b1d5610647add16a5))
(br 95
(k 7 12 0x13276aac13a919aa2c245462dd16fb276264ed559334d4b71a49a96e914584c9daab11d48a2d1e13319234b716eed598c728c4756e917d8fc445da2249d9168f2866a2ccfb0615986124d5f591427d9669a9a43ec8b50a451a146fb09d1f6aaa266649a2d6f5d2761d4b74984ca4d4212c5b59848a8c97a4df655)
(br 89
(br 87
(k 6 8 0x358f649cf45ea6a1ad6a27d92499c4959113b4934acf68d1324587b22c994985092b1d1f4bd17a8ea64d719)
(k 7 11 0x45933190b544a34d312b69bb49a97a8b93224d1d4d56a11b3d4d52b76954698ed468d3234ed4fd743b4b54686d234b51a6ed878ed4f9ac3891a51d6e11a64a6a872dc51c9310794877ac9926b9aad49aa42ed878ed2644ca4c24d1a6996f5d0f64c846cf5199c8935a863adcd31468d44d1d1e7d))
(k 4 6 0x44a443b91e4fadc4f91ec7232cf))))
(br 142
(br 95
(br 72
(k 7 13 0x67a2c2d526559164cd3b51c2c4596ab71565a8bb2ac8b2d4997e88b2ad6f55216274389d45ab3d0b0694e8eab74589922d568f21642d2655916a114938855cbc2c9593692b337e8576533b11655927495bbec2bb25264fb4989f5d89d1d516c519e3ec7d89d4596a71938b51b4b39428b858a10ee52516b50b52665e99d55fa1e694a4c772529f22c4fa658a6b)
(br 87
(k 7 11 0x38d542d52608b3a926594cacc528715a8464ea594ca3c4c8bb24c9e24c8ca66569508728cab3aa8422ced498935a8ab16a6d529213f4b31b48592b7ea32594c816b2b43acc5aa2d426b12131d265094a24d2ac5)
(k 7 11 0x554b9a5635a7cb50e24e912ab13e5a91215532089326bb2b4aacc859564588bd24c9292fd8a82d4aac721613276a14b535accab13a2149996a7e974d68b95a845591e255f6266836284caaca112afb07926506c5b9833c994789942d422658a7da4c3b91e62a0caa25e95bf47ea42c549c3f632648f29f0c53c90ac712742cfd2c879464c9389b4d6a5)))
(br 89
(br 87
(k 7 11 0x28c93ad499a77672424c92a5187d1c56b431325096a4ccb5388a12d6173d0957e8a10e64f9e450b26660f2959292142cfd4c8509e41e4b29309738828b24fa508594c9ad6b2b06b5a98a24cbb2864be766b7ec1c998bd31e7a043d64999993f5464b2b2f52a1ad4719)
(k 7 13 0x12b7e87551a84952e85092a7539827946471da55448991d44acaa9309342c9e895acfc224b5388890ed4b8d70713276cadfb2f0e65a8a31c45544a3c4c8ea28cfd0f655ccd12494ed264b5358ed265769f))
(k 7 13 0x1273f4545497b87797adc6798e3dd6ea50ee4f83ccac1e5170725efb5b867855a2d25151484f2ed12155a64ee31c63a651947cac4c87e98e773c8ab2dcc727cb20913bcbe922b231cb7a6bf52afb04a916cf2aeb226643075285a5ee267693f467ad35d4a845da6422543ca328b47cac5a4fd3c88b12945bf52a14f4acf28b90c1d5ec5)))
(br 147
(br 95
(br 72
(k 7 8 0x50c84508bb22d8b3513345a2e22d6a22f3992a742ae2e5549986946a84acb151628485b149aab29d21649a6aac9b64b5d0932ecde2b633ee66f4589bd6485a2f499086b2ab599a86b1175b31422ebaa13ee52fd)
(k 7 11 0x24c8d26aae859a367a11651995da2aa9909a9ad16a17e9a442cde24ab33145998a8dae8b59e8b517635a64628d634a2dfa55435a8455b15db5908b4782ca4d6a3b50a3f41ad16ed50837acc8b21659a8c6d2d51b6d11e266167d88f3ed460eec55d8fb10e2ecef733bd560994e8629e49936c94858b521691a66433d2921b672264a12cac590bb44450ba48ab9e8a19abf4d6a5))
(br 89
(k 7 12 0x484576427d07d90bf4574bd10e5ec96b32b13bac9210fa2ec6b4cd65fb1916a23423e163d8d649ad41acb2992a8852f430a344a90f3f5763f4d6990992f4d6b5ac8992f4909468d34923075358995d9bc4c890d751a5aa4cfb3d)
(k 7 11 0x55a943eccf518a333d4a2642967a14a6b7ea2d5e44455cbc55c841db2155a942326b3e8295234d4d7217e9daaf50bbc574ed6983ba2cfb5b8fb5d81bd76559b49d139959df3517658895d9642ed08ba78266cb21a4bf54a2568caac3f6568b08f22d624ad291d4195daab90bbd5ec5)))
(br 82
(br 95
(k 6 9 0x464c5264b53ec6288ca3d4623c76b15065512155bbc3b642147190c54c96a315db213b862c54235471916b214f9251327da4b190efa68999290b3bcc576c84da6b)
(k 7 11 0x13d4952146483116b7116cf1165b88c81aceeed90bbd56055bb642ef67a847da5645e6a4e64a534348f20d68b27cb35920f35163498a9370ab478cf2addf4f29a3c8793ea4a4c8792ac1e4eebb33ddb2b908a8d34fd059959fb2109f369fa45ac632c5))
(br 95
(k 6 8 0x15926a2458a25451a6491a69b45594212c25916c9106bb599230c3350919aa2d8a8d24a3162e23d25858ac99642ed)
(br 89
(k 7 11 0x1154844c9214a56b3d04faee7b3526e1ae568c8bb1ae0e2da5e92c4f4f27b20e8c8b52667a6b77c8c509324ad6a2d49e9423ca32991c89f2549910799a4a41eba8d5d88d62d644c8991d5fa16a87284993e8a348497a42bb46b242648d908a116a991464c8a334a367a21e0eed)
(k 6 9 0x21c41e966b0d676c841f49145a544792a1ec8325683a2d220b14595d4aadcfa1217791e7925695468246424a8aeca51958a2dfa23c22e42ef24a94c1ddac5)))))))))
(br 105
(br 92
(br 119
(br 85
(k 6 10 0x11f0971fc874f4a3a2c5c9e89ecee6a42895947359cc3c2d6da45d0506d5ac46ba4d67b270fa52d390b5469327349e8e2d4489b45aa343992e7d9a85aa345a8fa23e9da575d53a443ea5cbb21)
(k 7 11 0x21c1acfb2112a26642fd13599a0e09ec9cf62250f334a84f64e7f9ec6b4c9332666b4bacc07d9ec9cff3590f45c7f93d93a647f83acf64f333da8c4141cd33210da4e61e22e88d2dfa87958105ae96d33211210db0f25a1e76a7))
(br 89
(br 144
(k 7 12 0x43c43c4bbfd1b2517652c85c9c42d2ea5a4ec50f26b4a9bc519592ac17556976291f3fcd643cff0ff43a5d767d08751942b5043d468723c973ea9c3a8974692711e8f9ccda49d0f9184e656a59776317643efb27378a6ce55d25c4baedfe99)
(k 7 10 0x45c89cd4416564ccb528e6b6d24a5a8b59a9254ccb595a2f1d22e9a8bb28cb59fcf4959760f71f99899254da1ac43a848f91eab5a8891ad475d1462eca39a91325489cd51a14646cd45da548b913428955d9b69a10a43a849924a8ba549d90a1ae4e5dcd67b0f12a4c85192f110972de3f3b4493b27685a1d4e4f491d2e5625cbb23e3e942a70ab4491a43d0eb59a8972ed1d2469acee2efd))
(k 5 9 0xa592e7d079a4c753e91f37a8c0ef27519769903f4c35d127275b93349435add2e4ccac3d94717)))
(br 127
(br 89
(br 144
(k 7 10 0x8acccbb42c3c89511a93a64e623499348a310e9925cfb3b22628f13b58769a4266c27d0691f5161a4731f5325716a769321ecfb1f9d9dc2f49d9289ca4e7b2ec4c92e1327725e8e5da17253ec6499851e4a32499aea5e161327d21d7707)
(k 7 11 0x1dd1942c2f64a10f111130baeac49a91a2d63a0d76b4ecee42c5da7688a1725449258cd641ed3b3b89dad477ccd1214336c963305050e4e5da7289928bd8c9392ee7e1dc9ca25199ac3c5ad250d67d518519ecb526e4d68e8b898464a3b5a6451c9423c7d21d12b59d8b128c5188f8988f8289aa34bd4385b8f65191f5910e47c4cfa891051f51643c1e6715))
(k 5 8 0x1769f31c508a59ac62ac52e254c54f88b242264871f62b4b1193ea5546ef))
(br 137
(br 89
(k 7 9 0xed16a264b51279a98666539da9f0ba64811aab35ccca79a92b76c3c485320b7aea6b154492b5742756b3516f1516e2d4a7649db2147864ad4ed14e4554d919db2b232649593256a0ce892b264ad43dce66676cd61e7d)
(k 7 11 0x7d26420dda9f0a78ff212f91e13a593b53e53c6b1f58eab07d1cd150fb4b3249a9924893912cb7324fb4f07d9cc3e4216c35cad0f0872c9322c467a1c9932697214a8ab21f2b10f4ecb60da8955917350a12e827d2ddb2110f9586d1fc5b5592b2972139a453ea7))
(br 142
(k 7 15 0x9527c8398e4faac4a9170bb4fcadee42d0713f2b083b3d160d68ba174f4ac45c1ce74b25c4a8ee4faee42174ed29695b24a7a564ac0baa1acd2e0f212560a15a4cf95964c90b24c9934b09fc1d92bb9085dc5c4c95d64cadee951350a150e96ed0a1a58bba1b262e0a164bdcf395a7d0ea71da648de29cbb4d4ed176c94f893a2276a3c0c529daced95cfe160c926642192a77e96a37cfe0eb3)
(k 6 10 0x13a76a7c3e9dab10d64493a589295e822546559f45188955a74bd2229482baaeb29088b1dd46ed5098aef)))))
(br 123
(br 125
(k 7 12 0x24d7e2fdfa2ed6e62c742fcc98ea9453420e52fd8f81e4e641bf4c5106b78eae452848c935d96f1f5c893afc52926bb085575065dade3a9512751862ce451b254a3f45fa4620d4b4d5c84fae4a51fa3264ea314a17ea30e69f5caed2b1718a28d4a10655adc41b1626c723a4753d29e26bd)
(br 93
(k 7 10 0x1ddfb1711743d1f2bdfa0fd49e2e774fcac4f87914ab92641238bae4ee9f95b1418b2b4c8c52e44d647254f927262a511ab913579a468292326a62bce62958bafc2456ea185ccec5bbfe464d48ea631779832a0a649cc7fa3a632627f8c98ec8c4d63af34a848e86af246518895bbfd7aa7)
(br 121
(k 7 10 0x20e56af08333e56235569f023b5d4acad5e4d5560b4c755f2b256265571363b14959132e44389189cd53e085264f6af5ea9c398737e98a2d48d316260d6469fa795289d8e721024e3b2b39bf57214a2355f352628eb148b94b0afae8a739cae3afd4a9170fd95a464c62eaf1373f92b132a57e89962c745089962c4d8ebf)
(k 6 9 0xb75ea9c16b354f9278b98ebf17211a9eae64e0e248a9e6a29d1726447656b9628a126a8b8fa4cb158e11e7d2dd7aab))))
(br 135
(br 89
(br 137
(br 118
(k 5 8 0x1450c94283e9727710e8915e4397307a5cd495a7a314af1f69721)
(br 153
(k 7 13 0x273294148a8ff6287d22c675bd3425489518ab1127b3e823c9f2dcec2dcacab172225464e55e7b13aa6a7a6b308b7273192aaa5ab3070d23ea251621c286b25c93a6122a319564e4893d9f4ce0f72b41c3187b33a244ea7a469ad6b35)
(k 6 8 0x1723eadc908bd2766b0724213a6b2f67d9ac64579722154d3e87d4e97b2b17a49e5622d4349e422747d14e5e93a710ab2e52635a3446a56235160ce459f4b955e1e6ab5)))
(br 107
(k 7 13 0x36c648d0a737c5c1bc5dac9febd0b9aa90746a3217b1923513351150a399cd40b6338d7339a85b8bcf453c867629a4cd079a97a71035cce6a8ba342d8f69e895b0bbe9622f2708391271aacd45ea6a28e2e8d5dc8c1f5324cc98a6b17448a2a9ab122e92c863222c5da4625345a5a4f2526a5eccc4a94352e6a64c5e7b0b)
(br 92
(br 149
(k 7 11 0x55a9643cd493ab252c970debba292f0bb43a4f4b9a85dc9535b6a3448d8a266975b81bc875dc2c4fb14da25c7faec5d935a5a0b331354b9771746d349da2e9a847c9c972ee164d52512e5dc5cb5469335bcf49a92a4cd1713398a1e965153b5d93345e4efd2965d85088746cd52eed)
(k 7 12 0x1dac523429cde4c5053dc5caa8f28c87b41d1b351174a9354848bc9e9627e8ba553529a9ec86763149abf44aa6a90a3577230954d492c852e1e54622f4d4944697621cb551cd5124954d8c93b0ea484ba8702c9ec6f1ae969cabc9aa42970539750e37895234f6bb49e7b0b))
(br 87
(br 149
(k 7 11 0x8b96a8d11a990bb4696a2c8a750833ce4b53e88d62a1c99a8a2347d14546c942c8fab54983ea643ea357620a8d629e44f5265392526a485927d3f5424847d1b49ebf532325590f2649f4fd5a9ac7fa625948ca524ca7e8a082aed3f3324ea2c96b295)
(k 6 8 0x4a97a9acf49da2e9ac64aca6b070fd4a8bb1de8bc9c9a86b77cee7a277354860f230ed8b88ba43452423262f31a18469922656b3110e4291a4ad15de2773d1de9ad64a1c86330b))
(k 7 12 0x324993b8accd5124d52134c8c9aa4226b254482f535a1c96330b1054589912a870c52668aa69f5762f49aa9a5e932629f52e21c6490f454156a0bdaccd54d29a2dc8d2f67305998155768d2f44851a133212c5054e8bb25d7a690a2d649fc852e27f215157617b599c9f64a113352b21927d192694b83ea35772108746ce5db2b)))))
(br 93
(k 7 12 0x2774d3b642a52bd070ee83a7c838af232a5266569510e929328b87724a8ba66972be564cd2105331436c9450cf2ed3bcac3b9333b66a90c1d3eb915314b239088c93d485933b062c1656ff26648646b94f91932464cc4af0530fa6395bfd2a2649507d51882cc47d95bfd7aa714e4c8a9c9429d3d162461967a46a0a958b831d0c50d539a96e8310e4a9350de8358ccc2254e266422652a20c9758c8d7ad7)
(k 7 11 0xa6d7093cad5e5393d6ba542bd2747b1c5e8ed35c8a8459f672a79a8992d49eb5c2dd195e83262a1f673351153ec6516a79085792a4e51953cff5ea9c4f54f26250ce55e1333d15e951b572ef85a8c4798e5c8bd538a31467694362abc53ca79b546b9778c50fe0c63fcd5224d4ed1daaf62893c842e9da46cd5729f1164c92b53cfac70fe51c5b031c1c968c96e8b3eaf626ab)))
(br 126
(br 93
(br 89
(k 7 11 0x1338c8264aa4bc5d5d26b3364a242692b13b90cf4fa22e889642c87d79c64994a93121cbf0fa4ca551aaf12e49897cd5194481bd0e6d06f36c853221c438f6511e645e3f194a8871bd1f27caf135438fb45d2a49e42490978b93276ced1ab9037c5c44c7eaa1f45f8de898c85f8bf37c5c5ec7d1a14457843d2e3e8d11a4cafe16d7)
(br 94
(k 5 6 0x1bc1652aaf037a0d3a0fb97a254e565352dd2ad7)
(br 74
(k 7 10 0x29c47d075c9ae23a98afcd74591f42cf32329320e5fc8d3242c52bcd292648fc654f211198e8512771917e995288ea62bf29c995784f95f3313efb246995ccac49d223155e528959dc8fa0c959e691afcfb5c911295ae29c3190683a3e7dae52f17)
(k 7 12 0x95899294af83c840648fd312c86534c854a0c919642a557a9c1558bc9d220ca992355ebf0658589929e2ed70a524642192999e6870878c899a1d92a55384cd233ee4e9107149e3264a957e1dc225f6a32467d91d49e66bf0a5d0c53ccd0e10e9924448cda890da8d5fcac17f5522e8f995221338f8bf8b995122fd1b3511a23448d33ac995222fd234cc85729f))))
(br 125
(br 107
(k 6 8 0x17e5294e2fe4e8b1153f94e2944fb269613ec993a8c12f195396e4752abd2963992e0bd8ca22974188cbcc2dca58cccd16165332524a64e3cc939665f190939fd4b1744546ef)
(k 7 10 0x972f51716e10b51c5d7f27093a5d2a28c971465fc9e2e12f190a38f8a38acc45fc9dde12a1cd7f2b1421a4995fcc485895918bf55835a2ca111945a55e651c9d8ea507f51851c5d2a2ac17f31398a6a24b7a79294664ea377844a544ac4cd1a894aa5c8c85bc9c27e773f44a8d66b9))
(br 121
(br 107
(k 7 12 0x12e51cec1df15485474b09da64b5518bd146ef242485469f99c7c04ca7e4277a8c28d6ab3359214754f26a5e966b53dc9c2fc9f3bd4605394944cd5474b3dc5c2bd3253a2e5e893abd670b0893262a22a5e9df338c8791423c8ee2d513493242ccee4d5131d0a528dde90c664e0cb218594b49c37a6a29d935d24ea588314e5399bbe2e8b)
(br 87
(k 7 10 0x17a22e2e2ba872c4bd12e2335739a5656a70954ac97998a193895a9cc58a899a574512a5098b278bbbc23a9329e564ec4994f2b0b595c2d2e48d3b13224cf32b8a88b4ad0b31411d90d76569393acc8591d95814f1d4acace645cab18e59cae2abf)
(k 7 10 0x3bc6389728d4e22c8ca84992d45192e8959829d2aa31424c96ac75fc7412735b1d4212777aac22a8ba788b77b1d8a4cd4e2547792aa3142628d698b1d7ea50ef5582ae3e9f14b08a90c9d56ef117a595d45e4eb34b88bafc55bbc23a8ba269693acd46b9)))
(br 133
(br 89
(k 7 12 0x17ea11e4498b576a642858e1e5461bca5c7d2e892561173ccd437a2e9514341d2b9fa3e4ae4f214b89fcf48951ae441d278f85263a26663275fb5c4f66e277211173dab883a2ca39f8af943aba7f5d11dab93129c6b9ecac469321322cd752b07398afa7e45d2b486af3d27e0758ec86af074b864d245ad2312ec93a8b535cf4378751ad165643a927495a864a46752926b4cafe4eaf)
(k 7 12 0x4ac2be430724225683c863a57a9c998316434b051994c590c9d221472757afc2be0e16e50c9d7ed71ae0d745afe4e0f32b2572757857a9c5297257848d2e9e22c99938b98bafd4695065579aebd0ed4781332749946a512624c3a8d6a393abd7ec7))
(br 89
(br 145
(k 7 11 0x27e399ec4c91f3dd2c52e3e16e4f9331f9fcec959292651da593522e95133219da5c4f9de3bc77a8cf72712a575193a97a4fd2b4c8994ae620aaa6643190993acf450932bf0466aa9ec85326b06b5fa322baad9d46b9ea2e4e12124e8acf4b228c79256c2753144c8995192aa7256909079985664299939ae76af)
(k 6 9 0x26693a2c7691f8bb1c8fa2e132115134b7691f99a5c47c47d2a90ccc43a3e47e621567323e878ed2c8bc9d2eb909097f5d8e8993262a09737d151d314ae92aa78b8bf3164eaf))
(k 0 0 0x0))))))
(br 138
(br 89
(br 87
(k 7 14 0x91a6464ad491bbc5a8c928448ca65757e95a6438a56b59398b1d0ef4c8919a5273bd4249cef5a81ff3b518778c72390a66327d0852656a08996d324ec6b519f632bd0991e6ae1f56a5193b13b1f6464ed2322e26571133cd5d4c96a928fb47908c91615197f2319288cae660f25b1172117e49d353cccc1f4f2b5498909e469629450fa48cd32107938ccd768d)
(br 107
(k 7 11 0x894e93f4b044af666a59579d844992b579a5c5f8ff2fe6611b3f24eef79a2c466422769d1165aa345a899a251a8c9f66a2849d13b5396a49e2e892321edde5b9f408f9acfb3b45e6a8d9188b29c449deb523229289465de7d06b1f66a8d79a8c0c67d14ebd8c91a17b190de4b93551a3666bb)
(br 127
(k 7 11 0xfb3518b053245193544935838afae698a6aa49cd7e8d099b5846a657648446d2676177595e9498e849d46639dc5e962524c923546893485198e770b73beb2a4a242ee42639492f4b5859a4a6547193ec8c46822666b7465462328b63c4c2c889ae89d27689a369220a58a2451c657a28c5198e771052c666639468934863ac4a496e778bd8ca8cfafb)
(k 6 11 0x5abcd3316a564c9998b579c9cc5132564c95a8b54ccae8aca929a97666bf4588d49c46a5f195184596a5d638459595ac9c23d1a11b1f23e4e5ba32a316e5a92f8cb1cfb13))))
(br 125
(br 94
(k 5 8 0xab2dc49d1989b1c1de4e778ef3fd6e8ca8c7fa9c246ef4652e22499c65162c576d7)
(k 7 11 0x24e62a945f92751b5c57449e3a4e91b49488c917e62d254a0c944a8dae9f17e49d4a09199afca689d2ca8dfe05999a0c939e60f2f399a2c284d21f6320ea8ccf48d11b4d448a51125d2660eab529b19a49f41a4ee529270a3334fa74b2a36bbbc3fe0a524b708b528fb198987796e9103ea7692ff51848d132ac77a8d3a91077a448f1fe92a55f85fc74ff09f2dd194186509d3ec64bf45c4d8ac7))
(br 121
(br 107
(k 7 11 0x13b14613b19234d65386b5acd424f4b3dc5c1dcfa26629c7da5a8cd628ca70a3a5c5cf6ef2663994e1ed2e2327b57af493a66113278989c993350a1a49932707d99c664214e69224448a73ec657a2bca72e6a314ec98b89ad2ca5cbc9e89ad2e928cc9c299128cccdde8b)
(k 7 12 0x11622d8e26557270faaf11d44c34abcc99a828d5e7d8c8bb4f817645a567d8cabd7a4f49597aaf77a9c47576779130ff1d63afc5392717ebb2bd3e157270f21e51aaf7783eabc5881accf45d3d4a7708b5295eef03ba663abf15620cab4c83593982d3c3e9951945c4d8ec5))
(br 93
(k 7 10 0x3fd170c9466432315f2b08eccc57923233588d98afc8ea6617eaf2664620a9114e8397f3317f238bb142362ed712629446a464649d191fe49cff8fa628d998649357fa3b3323b2353919035a35fe91a658a9f13348d5e7f841a74a707d5663246ccdaebd)
(k 7 12 0x2324757e17e8d2bd27628b70fb1914b4ce6a93a32d708d57922bf519190bac513a314ba4891b3549caf2322d48b9a8b516a22517356ba8d3e1f4509fcb70fb1916e1f632a335d7a232ab0874e897afd16464fa4cb158f13)))))
(br 89
(k 7 11 0x18cc54ac2d67a264b53b6565fc2c2173d46493a172b3ea3e2d57f130b593864a644c532b585891c9c4ab145fc2c459325a8b59398b2b8e844e7b4b1325096a3bd928cc2c4e616628316bb0b18b1d93cacfa16a1d49ea157f0b76abc28c64a5464a64215da4eafd198584b9264c94c7b4644b83b9cd32c509d45899d34fa76adc3d98a5b93a2a3332d44ccf6998ec9e56ff)
(k 6 11 0xaf3fca151c2c1f55e50bcc0af3c9332b4651e07da6a3b1355b142328b13a9aa3262aae26294ed11349d4a4e9232d63a2bc3dbfdda93132284955784c9ed4a27522a385885c4c9d0b585c75e6bf))))))))
(br 118
(br 98
(br 144
(br 137
(k 7 10 0x8b2cc5383388f39a6566d304ca7da6ff0ab4fbdc22c45a7d4a22d422bc9f2845793e9194852afc45adc23cfa22d4aab1168788b8e94f48abcf22cc48a7c2acfabf4cc0c3da162bd5620d0f7580f6af42c5390647956d31d07941887aace2a59e8eb0f75596667a1c20c8f55a9656a9)
(k 7 9 0x3f54ad3054b4d4b0b1a634d66ff020e1eab1fe50a9d52294a92ad8e2730b43d66eb1a643c831433a8a9418a959abe16564910b795843292b115e5f96506a509f52867a94a4abd160b2a555c9e0640c9f1224fb4dfeef))
(br 136
(k 7 12 0x85a0ea943c7445c81b3cd219e55a0e24c835fc0c34cab77c9cb221d52a509ec3e1681854c0e0eaf1034997640d0f59840d66ef358bb1df1b10f77c2d0e0bb2ae9efb7bae45592b69854aadee55c55e534b0bf958b94f92b99cf492848ca6aa23abfa4da41564f9b57254869a7c45a9eaf48cb60713)
(br 148
(br 129
(k 7 10 0x43cb377859bbe9624cb72ecb397ae49e86b1161ad772f83abc2ad9e2ecb72ce5e2bca906b579532f83bac77afc22442a3d561cc13e1e895980fa6d87a24a15b8ab5f8a3a3b33106eb1065592645c3c91578a1126418a13d88d0b6890ca509ee961b4659aae4449422bcd62bd1669a453f13)
(k 7 10 0x54c6cd32cc2855259bac9596669bbc5c812f2b54ae6368992b31c559671744dd6fb0af5997611d23a9f43aac172874f843ae552bb13f138d82bcb954aec10ebb5cacc4d5662ad5313879132ac898993992f0ea87c4d0a26576b315622687142af2ccea0e2875daa5d707))
(k 7 12 0xeb1d63acd3548d33acbf63896962eb59c2c4f4bf40d5eef05fc0e7645d0b9387bc5dd645c9e97e968a79bcc72dcab0b954b3cbf3cc0e3afb0b9256d34f91d44dfe2ecd322c4753944dd6b31625fb1cef85825caf2e53eab0b94faec1331d59bae0e1a675956c71325cacc2e5761762edd69912b43ae5670712b20cd38dbbdfb31))))
(br 92
(br 119
(k 7 12 0x43c1ca5a7b1122313098d2c17e7a88a629f8dbf489c3c244489652b25b1349e2227b0f17e9ec9c4f8328d75d4d436a6b554885726a6b87c4e530313e88855423c77aed1ceb1312d2734fa5c460609a9ad5713217118787dc4498c6c81a368891b98a449e93d88c3dfaa3023c8928232aae3da7e27290a396a5e297294b6271181885a47111468189ac0c438f6a989ca61eb3)
(br 125
(br 129
(k 7 11 0xeb49c29f6d54892a24bf5bc74ae8a32fcb7a485b8e31d0a39ed6f13b081ee26b72fe9625ca316f135985faac2dd7ea30b7448b79283dadc46accbfa5a7cda11e67c4c969618e87b28eaa8941c3c9ef2b54ca45fa961672f28cbf7e8bb11247b3d523dd2f14697bac4793f132fd6f11)
(k 7 13 0xcaf72fd4ebb0ca5fa8c5d888aed7e4a5ee12789946eb131a8898aee8617651afe4ef705d8e641d25ee29265518a32ed7e176a33dcbf88bf62e9f1ee25e51bacf7554758f7226ab171fa16e33eda7975cae2246d07156519763dcebb0853bdca3aac5ca59764be364bdd63acfd7bcae52a92562063a235762669fc4427e531751888a4c3f62ea309f5bc4dd6b3))
(br 131
(br 129
(k 7 11 0x226b72fc9ea271b1134f95eeb050e3a87d650e13e48cd62619e9f5faac579524f53e3eaec2bceb4992b4ec1b51a54aed0e27a9ad1c9a86d5bd7626b30af8997e2fcab10eb3a596d0b3a5cf5522cc89aac3a9224f8933cbad6f11)
(k 7 11 0x872573126b138d8286879ea271b54aac13598c6c4ae62fd4f83c90f46d0f4354aec5d8bb52c9ac4d3e16e5dcbc499772b15654d4358d3e5d8af2ee5e15e751429f43e272954bac42e3a29694a1e562343291a94a1d764ec2ee568715313878bb28494a4c16e54a3e562dd354f8a987c4dd6b3))
(br 129
(br 136
(k 6 9 0x9f5990d270a12ce7a2bc75b3eaaa9093a669ebac861669fa58a9968770f675a7c448ce27cda51acebab7)
(k 7 11 0x27cbf2bcab0dab329223caf598bf3694b4b4a4a353f4349c75956518bba4c7b3ad3e1d651d756628c75a7c8f13eb336adc2251e23d6e11eab6795e4ad7e43ca32acee28f0f5988d16651d1f0f0b3758651e4f623526b70ba3296aa14fcd44f8936788d8aa9f27aaf4189e9551e43c4695e47d1d66a9))
(k 5 8 0x3ac4c5273ac5765293cadee9f095addd64ad563de22a913e95a1eb3)))))
(br 80
(br 119
(br 152
(k 6 11 0x8b2ae0f1309157966245470b08b5f89151bec0af24494a2aaa9fe0f13559471b090c6d5646d4659bf428c21d329f325fed3)
(br 144
(k 6 10 0x55966564fc0c0cb4732606af12b324af192959a42ac33b3e56a50b7959927d81c4c5f94627c22e06c95989f325a6ff15e2fd2b8984ec9c878cf958b32fd9313818bf28c2fd92b313e64b4dff25)
(k 7 12 0x49c44e368787d2460646d0fa2c9420e5f8bf93c0d5e46c48a36fb1570f15559946878519055e51d2b43cd222c41992491570f2929aa8cfa55422d7427eab3548c0e272923615e5f949519570324aa4b4e4e0911234b949294ae9292c0e2711)))
(br 125
(k 7 12 0x44ccf2fc23a16556f74894a1298ea2249adc3de631724e7e96f4975a7c2c87598cb71664a2946792f27d6eeba4c0c147497f88989f4ae22224858eadc9891d51bf5d6b304bcc92269f2e83dcbf1d1a4ea1665f13e2cd92411a429c931d68a40d1742c767b2928a4ae3a4acd22571d1a497a564be3ab39ec45d6a9)
(k 7 11 0xb319228ca4992af59c2cf7052cad1daec0c42cfd4591d0fd8ea2e0612efd43c7ec0c5fa0621c21e6b2987c4c7ebfc87a067e8b53f616af054a1e3a4f52516f492269791329e7a1453aa1e92a98889ea275d16e5753d7ed245788329d0e2be26a99489fa8a59297491135ba175d0b247c0ca8739d2e92fd98bad6707)))
(br 95
(br 146
(k 7 11 0x51bfe730b0b33be2613e64accbb7f83ea2c5d94657acc2727d5195eef1397fb1e1607d5197622c3ea8dde1924e4faa363bfc6393ea57dc544e62e63852a7e26f7162325fe5282daad1d272ff4491d3ec9592164c4c9589928c45946ff9c8485169d64bbcfb03)
(k 6 10 0xfaab2d4a315651c46071321618eb31158991577a8dfe15eb3176fd1662958efb0af28d667bc4c9c9564e54611a1333951c2c4c9164e546fb8a92b7ebbcfb31))
(br 89
(br 146
(k 7 9 0x43cc944844c3cc93ec0c4e62a878a321635a6606af09990a724f8329130364bfc3be0617664ac4648faa37f851addd6fb1768995e11a5b8c977c4caf81852dde26b293ec4caf878991124c9ac46a1dd707)
(k 7 11 0x28ca923c9f3bd11818839532987c4c4d427d1a4acc97e96f5d106a994829c9f5bd74a9888a92228eadc88bf5f6eb1fa07383bf434e2627ea49dea37dc55fe23b3f046a1e7f5d21629c539cd6f2d12b4750e21cc24ad1d39bf4ae8a3445135b9fafb759151138abfcfd0a3899fa226b7112fd75bec46aae234b73be6623a972ecaf7e82350e58cfc46d144494b2c532fd75c1cfb31))
(k 6 11 0x3dc44bac52a263f5d7172a427a20cc944c4e360fa4c858d23313ed1287c4d56272ff14f8a9fb3122a879397fa254625644cc5a6ef))))))
(br 126
(br 140
(br 107
(br 93
(br 129
(k 7 11 0x995c89724c993ec844c913051125c8813ea1c4cafc4852e314891f449afd3a548891027d51d8420d465496d08745d653a4f43146541d653210e9d17e992669b906a33e8a310620e9f212fd4a590b240853d06a503ad3d174e8ff4c9f6424cd2b21f430e24cd074f4dd0e2648982899116266898e8aa46cfa9d2957e6f)
(k 7 12 0x14f1f0bf8393b8fccc3ec3790f339788310f59ccc0d66f9989d7dcbd05a9af45c8b9538a75e8a74747d2e4264a25c8d66f14f1f598a78283fcfa995fcac28e8b8d822ccaa5052d8e36599f6821f4b909dc7d32eba789d264814c445a94459f45993b40ae6672105ea64aa2745ea660a2a6225285c94f050b9a8838d4dd61cc4e94e5ca2666870b28f9f62e4a799a8d0317))
(br 125
(k 7 12 0x5bc0c2756e4cd4eef10649aa44b8f324d5224d6e3bc4093f5497a97077976661de25e363beae5d17a4f79a2d4f2f083083a3a7420e7ecf19eb94f84ec0d6e22eeb4fd4f05050d25165246d22e06bf0838a94e29e2e0fa9d1068a9660611327252319e73325299a7422a599f879a04b799a9ddea3)
(br 117
(k 7 10 0x47c28c9ea9d0317040a9e2e4cc999338bdbd3e264176661476b8fa7428e3ea7599cc5b9175192119eb94f88fa4c1be928f837cbd2199a7567270a32bcd68283ea8c5996f334e845926af62899126a5041a94b990abc3e9211033b4fd06a367c0c4392616643a766620c9313a26526b328e3e22c936288b24ca36788fcfc4467e8bcf41599dc7e7e8ba8c8da625cc854ea9)
(br 121
(br 141
(k 6 10 0xc5146cf0a37793a628a92bc3ea8d9f411152bdde33c62abd1619e524448fb598abbd4733045a5c98972a99092f9593b07d2269240cf42b25d2a6772128c518c92951618c37aa4bd0ba814bcbddea7)
(k 7 11 0x1df1533c33ddf6b939174844e83ea8ca56796b53bbe6627b2719e1f5df3381a2c12145a9d5e22a67d064e29c5c8a927c8b53c842a4bd2052e33ca745bbe661334fa7457b144c899418a94747d18a3ea95161323ea0d46cf81cec48505538bf9984c917059382e5270514f49afe072b))
(br 129
(k 7 10 0x2773306b2fe669d0fa083999653a2040c24cced064ecfa5967a8c04ca3cd6bf41656930a33e8b313b8a9ac4760a51d1c8e94a0b2a32dcfb334e8a4ccc3e97e82cad262a51d1f453d1790a958a224af10ea9474165467d0fa1072162a959e8b)
(k 6 9 0x1331f0825c94d277598fa9c0eaa754c843fe3e1f43eb3e8225c21cb267d0529999412c652459b5cbcb1863ac859a0a533353bbc9993324c4b9c41329749ae63e4851522a8fa0a90a5d4eb3))))))
(br 92
(br 93
(br 139
(k 6 8 0x1b49ea229509f1b57e551274ee420ca30c7d2a970df0512120b613cc8290e6f6292f545f63ad4f514a789528dd68ed4499a4291cee3e81)
(br 125
(k 5 8 0x47ca34bc5fc0c4a81bc9fa3a3e818280de6d44a7c49a557f2b)
(k 7 12 0xc539af71f17e1ae3e9f17f2b40c79949484de25b4907d1958b218facc03ce3e651b532b313240a7e4248487414bf95a9c7592710237cbde6059907758fa544aafe563cc5197e4467a7d81843a76811f44acde3acb2cad3b8fa66434f0998f9522fc40a9d3e4850511f4aafe562541f50f072fe061272921e40ced2314e265054f8ac92c934450f1f20a439bd6733)))
(br 83
(k 7 10 0xa31d63ad031713e79bbc24240acd0646ceb4f89090e3ed1234d02ef799cc7989d93b9087b4acfb0f67dced02f3779211e6416567da056697025d0f40cad660bb0528df627dd610eef1128104cdde658290e51ca440b15e6a9)
(br 103
(k 6 10 0x9f3bc9dc0c77bcc24e9dc0de6699d74f1e64f95241cbf8184fbcddf3317e699d717206419e60954bccd1b3ac5fc0d3efb)
(br 98
(k 7 11 0x4142a656eb152f309740df6b70994f95912f1706582bed52ab11d11f4acad2ed323e8ea5649d034f9e60eb8f90379a544750f9d92195a5c8192b40cf33592b3cdd699a792340c90a069f47481c3c94a425560b2b99855c0c4fabc1bd2ad31e6eb1a65593395a5e2e23a95a5c27cacccd3f40c1499a4e758eb12795a5e3e79a55f6b3)
(k 6 9 0x51956ef22e93851becab4ba7c4a8e61465bbee4e4750f3cd2b27e2de4efb4bacc12c5d2ce20676b316651addf6a912b47e9e4ac79a7ca940cb39989515694aa45fc0c3ce5e4a93f49ceb8facdf693)))))
(br 95
(br 87
(k 6 10 0xef31cab25662acc8ba567792a46d2b3bcb38abcc1f4955883ea4c9522d8b0311a4c88d1627d4583ccbe995984ce423fe0695a2e5924681a568bac490a068bbcd2abb)
(k 7 11 0x3cc8b8b30de6d25656bb06b959174cd3a67849d2ba4a2479a55770312a3ce362554618a8abcd8e1de4abee4e3246794920c9562c760649c21cda22e8738a7c29d3379a4e8185121c8fa66568ba5576a50c722d2b59937126c58189f22c4a933230a72653e1cd231478da4d2a1f52759cac266561f66e2547da0c0d76ff))
(br 98
(br 117
(br 93
(k 6 9 0x20ca70ee2bd07030539ac934e8a723e4993747cde7fa1d32b303797c83132a78285997c831fe40a9d0ea90c240d2b45c7da2e53cf43f95f332c9e614f2114f2b0fe33c5e3e95)
(k 7 13 0x254a924247d53312461ae067d19e5794e102a70c2952b64ac9ca0a66a923e93827cbdf749598fb638b34bc5495140c162e2bc99acc45d33599f70581c742554a20c935488f09354a0c23a97df4de499fe95598a5266955b820eb699aa55e2043692324cea40abd4f2b0836391f558a957837a744092fa4a6457aa440caf0de7da78a2a062e9559824c6f2055f2b45d4ef3))
(br 87
(k 7 12 0x91a2ebb40c262a2a66a979a0610ea90b2955dcac1f48ea2e068f1175da07070368ea933787545848cff3ecec79a2c49ab622e5920a6f99cac1f4b279aed2ab3088aa65645ca90b2955d85dc5c4cc2e96240cc54554cade6a7)
(br 82
(k 7 10 0x45906cf12e9389f81881c759e2558efb0a7879068eaac22e8329d3e45d038791740e3a25e2563e4ed3e8323c2062aa795b4c679032a5562924abed8e53bcc819174386b17c9da0c1651f9d9fea790829e767f964998fb624afa9a9ddd6568bc7c8bbcd2abb)
(k 7 10 0x31c47d2a9712b270955994e1bc97acf1f95aec1bc53976818bb4c97a4e0a75da062e49e56f309731c3ec0c25c7323e7d4a94f2b5983e887d6d32b369825cfa17c874c91f12e7d4aacc48e421f48795a9d76ff))))
(br 119
(k 7 11 0xa32cc27e2a58b4c40cc7459a6276358a7cf533459f6f367921508ab1163992e9dbcc878972431579897c56561e68f8c93ce7a739db4d4ea512313245c9de628e7d0fa4f5330fb4745bcd6213d64acc45c9ec8c9e94733458951f427b23b38a990cc6361528acc656162599055092c2c92f3d9dbcd4eaf)
(br 125
(k 7 11 0x8ba9c4f899a3f1d5485492a9340d6e47d8e4bd052548ea5613e414de9599a74156921bd2a28c47502954e82ad252b49c7c3249f388c9102833e89f2668fcad2ab109f589495185f4aaed662ab3f166518e7174ac4f9178e905262b195aa448e2e95aed4eeb)
(k 7 14 0x2ec5649394c0cff0a92344c91a6527a21d1a7d2664f4b2955dabc0dea915e525214bd17414de40d3f332768bc7eaa0a99f8958bc7e3a0aa3ea4c3eac592159539413ec84409321273d3ed242bcfa8e89f64c5d76eb)))))))
(br 107
(br 152
(br 68
(br 89
(k 7 10 0x4544cd1524e99c7d2e455161c48fa5421e66b91164ba9e1f2b2222936b56535267118fbac8f88fd266625c872fc4b9bc8b1fe9921e7fa9e56bb10e49d2a8284bc9c8294ebb292eb8f9337f85acd61e1494caed7f0b)
(br 119
(k 6 9 0x3a8da41a9c67ad4994cc4cd9e518a333e22266444ea94a0aa38abec1337da8e2a1169f10625516a71321d47b20d4e7da8e36f3)
(k 7 10 0x7d9d625de61fe735da9c0a79ac6de67d91f20e8fa56610e32775a7c3cd165d8a72dc7d9d69311abb4a8f314eeb0de28699cad4ebb43853916f33acaaa824588b07521cbb3f53c6c1d62afb51aa44151627c4be36a77991f2dc4a84f85a0aa77584151643c32c6ece0e6954bd0595a9d76bd)))
(br 98
(k 7 10 0x93cac8b0a14f656a914e5c9320ca999088b23642e86a753ca99173306f459264a818ce26f29d0f2b54aec8f853a66424ac33d1619532106399170b53c8552eb15e2e53e0738da9caf7789523695a1d52f3)
(br 92
(k 7 11 0x2524c9e647dd64aca912eb38592b7da4c265e616a9f759f6cf2162a446ca5c14e6f33ac40ace563cc54bac46ddea321620c8794accca102eb1e6ef21675aa44c85192e6540ace7aa7031d3d2b4c9f610f2b29cfb5488123440a9c3987fc852ba7a6566bb)
(br 80
(k 7 10 0x1527793e21ca345bccfb0af4c97a1f683548bf4592910ea92d49959c2c1ce524c921459151f675ca53e1d69925c94a2d662528b3cceb1170b3ed52931d685951069399d490c565648485d3d2b2564f9673d4c8fb3cc9f2cc3ccfb7790b598972168d95d889ce56951f6bd9490b121859d74f09f459466502e9cd261a5163ad0f2b0ca1d6872e88fbacfb0b324e17210e61cd272b3acf552a7)
(br 148
(k 6 12 0x1d679b3cbb42c85d3c798de990932ccf395a9c2a4a7379e6fb216a59e62a4b33788386585aa51651d3242df68d12b87a37410bb3cc79a174f458bb4c85dcad4e1772b3bdf705)
(k 7 10 0x2fc5986511f39cac87a373d538733eceb0e6f36789329c49abca7acc95832c8493cad5e1fe75599ce162f439cac9ec8459a9e39d2c3297e5e8871cd661ce571f5da64a0976174731dd4f678cf2ee1e26695aeceb3ce3e2434f2665da1f2b85843d4eb3039c6d4eeb3ec18c889ce569aaec598419969e4ac8d1113a9326539c2e7aa9))))))
(br 98
(br 144
(k 7 13 0x93abc57aa45f89eabe0e8b0a94a47d2665617e57a9f4915e7d15e91294444b74883c8599eced4aef1474cd2b0745c0c4888b52a520fb49254a74c8730de7129c77116a5549330ca37d3d7214e4ca54528935caa63e2c25493295132b983aec2a4de20749266952e56e173035794e22ebb12a54a9e3e2a4bb08b5b917265769509949ae60eeb)
(k 7 13 0x3ec20a9f7dc0c7d8a72bde6ef152256a72a4e64551b418a9758735d8ef2a5e62ecaf27a45a7e0747039a9caf20abb1e69f10fa090f3ad423caa656284792fd0541c2a59e4f8a1a0ea15fbee06930bb4a91b7793309320d421228b4fbee06b70bf41425450afd0595a2e061172e54a538a49639e9652a17287255532b5d8999fc731052fe2a8b25cbb0a18286f4a89322d7f031264aaa5f711))
(br 92
(br 148
(k 7 12 0x4f88bbad4621f2b132eb0734a95243c87a971f4bc2d668909aa7de622e45df69f75b3c44a7a7d8af25c8da8de627a1ce56eb4f832a0c4f6365ba8d523ac4490e4bcad66a71464c8994a88d548308fa1954e25ca937a1c9927641ca7cae1e8d59aec858b375859c2c90a0aeb8384854b415d681a7c4ba0a0df333c91ab311aa910fa78879bc39a866695958b0a930325495aa5f693)
(k 7 11 0x39cac2650595d3d270b079961759963e3ccb33ae56a711f799d6cf07d4993229d170da991324db28266aa6d2544c996a2bb03e9330b498f33ad9e152eb3cc75c5c54c2d4e1f4a727699103175dcf43bd4e25c9312ea759a0614e631129eace160a78b84f4e69f24d9f1f75882acc99c5c234fa4f62e2249721d0553cad7642c8baeca797e44b3df711))
(br 80
(br 164
(br 144
(k 6 11 0x11f1fe88992454a78eacc3254745808bafc462a94cad270312b4993d4ad4ef30a983a3e4cd1f4e888c7d4eeb1662ae938a7274fab32064b8bf45a4e5623ab313245a4e0f0b)
(k 7 11 0x474244bf7dc5424e062fc99a8df646c54bac97a562a5179ebed4e2cc14ea959bae3e15259a073d116bf85c448395e41d2e29c52e57157987b0bf2ea2c3bd169d09f2fe56938189d0874f54ef308977a8e3612759a073d52c59916bf8585b91249cbc45d2a4f92759a065146954cf424e3f4b7589314e475272f0889cd4e40d26951034987f24d16bf049afe067789354a8df729))
(k 7 10 0x14f211528d9d646c64bae431f1e68da2a16d819645393e3ad2b59b2442ceb8f8a734aa6222069311b4f90b59a9c53cd44590b192eb8b89328df6104519a54ea922e7d88bd3c2654e40d26733ea5652254759fc3ea7481a161f5d69321647de675a9e433d))
(br 74
(br 164
(k 7 11 0x14a8ec0ca705fcf4b2bb13daea6693969a7c2c67820ceaaf24cacace1622c99052d067a595dc1c0fa4ca2e53cf54aacc7c5987522516538890a22957e595d85dafc8919e6f7d87d29c75c5e3f11111499033ce821767d4689929c44577178f84ad270325aeb093959d63ac96cce16b30b33e9172665aa0aee0e2dc9314e40d6e6f09354bcdf729)
(k 6 10 0x49a6422d9e42cf340cbb4c8cf24cbb54a94678a7448bb33d53111f653a2e28cb32ec95a4d171de24cf32ce0aa71262dca73791b28de6fb208931e7411e61cd4f59a3449a64499e4fb29))
(k 6 13 0x1151f42f9de3bc85acd4e16a5196f03032636f353946ef27c64ace92147172d45a992a79a8fb10553290b340c2dab1d26367dbbd4622c58e927dbbc959d6b35393e1947da355311))))))
(br 119
(br 92
(br 103
(k 6 10 0x12e445353996325290963889635566a7348c6c9392148c0c10f3b1ad4e45c6d55b4c12e5fcc63612ea79084c53b8da9da6f3)
(k 7 11 0x4c5e6ab13b8787dc9de6b31464c556d31298da1e2c6486762222fe6a9f39c6d5643d664ec98a64870ab4ee3e4ae529120a43a530f6989ec3c99843a64af9ec6c12f514f63612f3d9dc8443d3b53d4207b54c3e0b2979a9c2227da069f2b298bcd563ec90c0c94a230f3cd664acb32ac878877986b11b444e68748a9da6c5))
(br 152
(k 7 11 0x58afc2fd9ea317e3ed12ab1621e695678831cc8daac508a18da1ef3043c56921844ace7154f532d353855839a472b43d32d32fa5084caac398734ca9c4cafe362a61ef362a945985898a44a7da6ff17e2c4c55596612b4597eb109ec6d274544165632aa516c508b4f62a4f515116a98784a4e6bf1333d8da9de6af)
(k 7 12 0x819461161e7158b9f74955a845fb14799a693a225089ececa4b3cab04ccf606d34458aa50f3538599e6a750851e561f67b3b4444ce77290838b91681aacb313d8d88ba38bf2553d91bcd8aaf0c990a3e14653c851f13322e0669c56920994fb4d8aff)))
(br 125
(br 92
(br 136
(k 7 10 0x53c8912e5398a23e9f4751247d2f5dacc17e9bd253e19f4f09f67baeaa0b327ea34f5dc5c475122257e17ebb33e9f0317e4a45596e891571d082a4c52d2ac559d3d2e1054fb16062a40ce3cca526b316654a9dd60e69f14ea79d62ad292f8b3256a32f263051124aafd772b)
(br 148
(k 7 12 0xb78297e16f1b7b889235762fc134451763b6123b4b81a2e9f01cd0395a4d7e24c8f9e69f5d94b25d035ba5479844b14f7a392b4987ba7cf36789311b675d8558f74194b53ceb49cad6ea91e640e3a9196e16e9527c2de3a06f47d2ab795a5d8a414a35392f14f95c14eb1498ec0d2624d76b3)
(k 6 9 0x11f33c8fa24828bf152a717e2a60a898f8bf85820aa941adc20c8954aadee10537aa41ee5fa263a2060a9f5dcac414a713f82a263e14b8e93f79a5c9fa8e1648d2f42c44c1576b3)))
(br 117
(br 98
(k 5 8 0x20647552ab04488941d1d56c709925e938eacc2796663a06b71664155247d2abb)
(br 80
(k 7 10 0x9d29c69548b30d2a964c4420ca7192410c729d0669548b751c7d4aca41528198f473247b9032ce5e31e36b7948a92530323eab0837bb1c4be662a63eb388d244a952475662f4c7126b38f94b4fc4aa0b2b53895aa41071155b1def31)
(k 6 10 0x45c196922ed4994a5446ca99f8bb95cc447d334a6224a44acbb4a889324fb119e8acca42532b4a894a3f4912a4ce0b2b44c7499a3e12653cacbb949293e894cac9f91e4fccd1f44c4662b3)))
(k 7 12 0x1270e679946a70b72fe524bc4fbdc12b2981adc40d1629c931d4894f92abf8ea845d84aca53e8b8a48954faec25652b78184faecb793b143ce92388a4bdd4246cbb3dd4e2dca71294f962bb4a97b3102072f2fe92c58882654e2557f2b0b15fb1e62a5)))
(br 131
(br 92
(br 144
(k 7 11 0x53aa495c0c4a44cb144752ea7958970c54bc7616b32362cc53a442ce3a9785859b148ea9e56d313e103b0ca4539323eb163aab054acc7d26526264916290520c910a92e84cacc9e9f53bac21e9e4a4a1d44292af4893eeb2461665793f514089ac0d0b48d2f4f8b88ba0a812448714a0cac54887f40a7d4e27c2047f26a534909f2cea213e6562cc424d23a7cf532bb)
(k 7 13 0x21d32bb26a75923087538ff20a8148d332b5da7c759565d8bb53aa42570f9e820aa714b82a252f2b34ceb8f93329669c76164742652a42d33438994ce0b2b6293320a4f90ea71051267fa1e56995dacc6985fcd449bad3e2ac4153eeb548ab13513e489065d2fd56cf24e0620aa71266720629dd69f2162b30b579a681c7421e669d8a74ce570f598932664cd2691cad030fa53cd491c5d7729))
(br 98
(br 144
(k 7 13 0x59956af2ec5da64948b314157a2d52067d1d170310b57acc59b4c54932bb4a8b31323baec559665db4e6e2ecd31a65da6459976a953c740b4cfd2f2b599a621c995dbfc25566398af2ae06274a116e911665ba56521dcb34c83aa2cab23ab35483fa6576244489ccbb04993c733ba645d8738eaa54eeb)
(k 7 11 0x1d49f3ac439d6ab04c952872be160e69910ea975acc4a87327c0a9bacdeb33987321d1f5da55322acb32eca9ccc23e99a1c4ccdeaf599769504f4eaaf598329cdd622c875da9d532b1561267745d76255a656566818a912b45d52ab1524aa2ebb09bd751645e3b0305d9c526564859bd2ab3578af126b745c0734ad763ab328ea940c8baedd729))
(br 89
(br 152
(k 7 10 0x8fa5c29d12bb176d3037a248b9f97669c2c1171d8584bcae66698a7256226668709729d12235327d5dbfc958948a99ecad4e2a53f476164f49aca49487348d327d5dabc2a562859351fe948a79acac52caa2c4e69f8f88915d12a732a46144c2c1f495aeca63a08744a9c3988d44a64949124c9f576eb)
(k 7 9 0x4a48f90394a16a1099c2c32616d323a3eaee92ff03ac76165d8a711d85a4c9aaee521218e9934923a94885c853d64a9d42af11f9092919229c9342e3b2110b8e91f1bd5394a569213e4d4935d87d64ca42c8f264c867aeb))
(k 5 9 0x44cc47fa8457a549893eab09aa7e6219f1d3fc13e91a66424a4498c69995cc52abb2525d99f03))))
(br 139
(k 5 7 0x4ad6629cab12a4752eb36989dc84a7c4576b9052972832cd762ee52eb)
(br 144
(k 7 10 0xb934ceb15241572bb25234cab2ccf2176b35c9f42acd32ed4a34c1cc7d49d76b37f8559ddd627c5d8bb2ab2b82acd72990bb9d93225699aec26576b37f8264e6ab2ccd31334f832a6566bb5c8d3256732ecb32625caa5d6a7)
(k 7 11 0xa75da645dae43fd322ed729f1d6265562645c90ea75daa414ad315641bad32c71321855234d3327c5490593cac548bf4ad32bb7f8997588590f4b6561770b4acca872562569996a542d9522dca71029995c1572b304bae566172b3999052a549087548870a998c15732b53c444f952639660bb5ca7ca92cd4e3cc5cb4c25cd30970f5caccbb3ae9f29))))))))
(br 130
(br 92
(br 70
(br 144
(k 6 9 0xbb24a5a88324c5496675858d367875167251fe995dc1c5596634d9eef20e29e34e961a7474cebb07928eb2ecd30976985d9e47375accde2ec4b83adac5da5cde7facd32c5)
(br 84
(k 6 10 0x98b4c95bac69bbc34dde2ec41dd65ddae620deeb8c8f72ee231705bcadd681a3e858ab7b898bdd031264fbad9e59c4f8533f865379d576fb)
(k 7 12 0x59c9477cf477966c51de2ec894f892aed67111767b9d649424d3f133ee067785ac0c9298a5dbad6729093314bb43d660b349ad55e20c4ad6a3dd037da4c62acc0cb257daed3e8121e24dd61a65dccd0f0932ed5e59bae56818598b35dc462e16e5755e8bbacd30978787918a7375accde2bc0deeb39acc7faed322cc2d8fe27cb375ca45d8b3232cf2edd64adef45103b68932cc59aee2298cb5f695)))
(br 142
(k 7 11 0x11f23629da70718a85887b15a6b316e4a82dbed5226653aa4b36982dd2a4c552fb7bcac969130a9205eefb9ca331704996f29928a915269b3caea72c5898b72a4c50e26296e2dd663144bd66b74a82dcad53297d8bb3148991e8b8c50eacf7daa4950bf2ee66858cc0c2de528598a4a40b3b0d1da6c514fb0c2e0f21)
(br 150
(br 46
(k 6 11 0x27dae7d967272dc81966d31a6ef042d26b327e0e33ca777c84988eb34c85accd73bcde0a398c2cbb8b867cc5f69514e42ccf02dcada6a7778ab14eb314ebb12624ca795895a4e1e29d76d3839f6a9)
(br 38
(k 7 12 0x53a147d875adcc51d6698791cc9762ace561470b146d30bb4b93ec58b8fb8188590b59c3c53b4dde8120e7da0634dde1d66f17640cb362bee22216b32568baec7d8c59590b3162eeb22e2de565db4e62951d65d859aee1626495699ae1332b1671f0bb4f92a1fc970febb4cc1d8a18b030a795b4ddf21)
(br 98
(k 6 8 0x83aed3e1665d9bc1cd664f9d5332108314e7da4ceaa91765b8931d66f578731e4a78e64c8eb379d5663ec3aacc7daed3e95)
(k 7 10 0x2a454b3c54aec43d5208187b4ddea70d377a4254887a8c85bac43e623be72d3408ab2a440a7d9e34ca95d99442e729890b34e0e206b742df62170f13185a8cd3778698eb85acc9f16e85b5c519a6ef9085d8ef519262ecd328d4f3d549d42bce694a622dcd313195c2d263acd36790b11798a42549a7073ed7695))))
(br 158
(br 46
(k 7 12 0xbb1d6126eb34cbb83a9c3ad4e5aacc878a92268fa7c34ceb839be663dcbb3ac25d02575d6b3059c3e0e43cd3898b32d29344dd6a953927093939a6b35acac8c84fb3c85b5d6b0316a2d6061469ccccb50a334d0234d52a787bbc41c93b5dd67b8d78790f254859764acbb699d681a28eb35e321424f964899dea91662ed3e35d462ec89b4c2ccc5898c56bbad4e819c91b152ab2cc29d0e59b4cbb3ae2317)
(k 7 12 0x93ad49945c265af030b5498930931ee1ea7429274cacc0ea3da9d0a4cbbc2ce56818d78b9de40e320978597653a22b31a653bbc519664c5195dc5e8a14e81853b4c34d4eeb8bc4c858b3538bb2cca38bb5c16651c3e1642c3d8d6b353bbe7281049976af10f49976b3428959df33166759a65da3288c5e8a95))
(k 0 0 0x0)))))
(br 98
(br 117
(br 140
(k 7 12 0x1263786f59aecd79f8bb266a6aa6561b45d9e627506a9256064acd72ec9294f4d90d641624852a549b69b31037aa499a041bd5229d03398b84eacc31d3a8114e59aa229d3a9516b4dc955986f418590ba0eb074ace69c9bd4ea99f84ea044188f89aa42cea219efb4ea56071d)
(br 144
(k 6 9 0xbb1024a90345abc92adc9889395a9c57966538b34c8b34744756699a584ca3ab31222663aa73989529c59a65761769d14e2eca73bc755307)
(br 156
(k 7 9 0x29d0283036902af92c0c24483638ab29c3794eb38b867c0c54942c78ebec5654e2a4418d353a062e11eab14222d1eb71224095245abe0611a4115246cf447a2445e632b5995d0d248d3c2dc934799e4cd5f2b14254cf58f13)
(k 7 13 0x495271ccbb59a2414e5d87359cb52a9922e0379cd4f3f45e3a47626a916d7991d2bcde7d8753cc8e9cc379e6a92ecfb5985ba74b30da2752abb2da46d333ee3aa906d1754e5d9475646f57857c4d1d5491327f1d598af1bc8eacd6f5d95811e7320c8ba7d741cebb2b0835596646e8e11d4a9235d5bbed8e117131261135d5bc94978de2ad9e23a22d232f5bbee0729))))
(br 107
(k 7 12 0x14e45c848b9de29d178dbec29d162bc57a2e36095a0516af77bcc318938788325487a329d1024ca32a78b8a7264245169d116539329590aec2fcfb4182fcdab10f6af24248895abcda532641194a57e6d588bf5bbed2624521087a431d4e8890599ca7522b723287a4224b290db3948abd1627e102911266d5fa1e55c6f43e522b3259088ea046d486329d01b57eb0c95224aabd7703)
(br 87
(br 140
(k 4 6 0xa75492b3d22a4ce0690a628d1135492b1d)
(k 7 12 0xac88b2ce3a792ba4a88b90887a35672911d5596625443a9d7612b0f79aa45750f456529c82eccc4594f1b43d528b8a12352545c46d2d49d155765217e8d244a19ca2d8e10f244b145ca4479422cd1a499221b50f1429145ce607131062529c9530f8990f054cc61f0b59894a732515243cd24a446ce5228b818a9085a671549d130a185cad162444b5170f53ce49e94e15d46a7a8ba3ca5e6ef))
(br 127
(k 6 10 0xfb12b63892c660687acc3bd3e47d0744c4fbbd5227c6f0739d91d27cf69959b4c232a79089126519053c7d074cc853e3ec83a3295a9d528190f40c4c94e29c46a3a9943c8566bb)
(br 72
(k 7 9 0xd30994faec799a6ef10324d7e40d6e2064aa749ca7d76fb1a629d175d8f322e29e42bb14ed3838950b74ac6d1731c27d7613a955b89d20c4f8bf4ec9673037dc748b9de252888ef9ca9da62726d2dc49afd8e2fc5fa4c7d84ea2516b715996c445f841bec1b49d448b28b5bce60713)
(k 7 11 0x2a57659ccc5d9670f31c7996629d76455a68d8d3176b387849c6c2ed4f0b0a94a894a62a953b4e430725719017552ab2ccef99a361deab2ce1e29c53b3c45887aa54e5d06d43d4e811334f8a719e47ccd53111112229f99c5c5386d54854ce4ba408539532d88bbda6284791a6a913a509521424aa2eb25d08b26566810bf4589d4ca4c274a969c458f13))))))
(br 107
(br 140
(br 94
(k 6 10 0x79a2c59a2679a9c9f976fb15e5152b4854e27c4bb3c27e833994545a9df61214ca0c90912a75dc6c1168ea24b72cd3a5887da0c2253e50a2d9e2da8ea257703)
(k 7 12 0x4ac1468b89a160a32bd164bd2b53a05e624ea37dbbc205e71b05d94f3f59867853ce6166d10b8e88929e7a818bbac7591d5188ea8ceb4e8892349d13a226171d40841058beeda550bb2dc9927ca344c74db031624c845a2e5393422ca738d653b21))
(br 80
(br 94
(k 6 10 0x46c1214e65692a2d9f030ef9c91533d3e46d4ef324e4860642c24b593d91685a74a787acca38de2067b5b8b785857e7a7f08939adc948731fe730b5388316a419175929d9eeb)
(k 7 13 0x24cf314717098c2d6a51accef21623e455265393b2b24a564b798853cacef496730b59c3c28e2f1b1262dd4e49c94a559e272cf42e2e14e4e8b749ebb292730b59bac16a92c2c7da2677a4acf9c89d07da4cb742cef2e8cf24a93468ef4f442d265bc953b5d11d498734ea565303129053acc8b85cc63a4e4819d6598ef4592b53ca48588196669acc953b21))
(br 74
(k 7 10 0x20ebb19e5dcf440c81a375d14f2daca240fe5baec96c2c9dacc847d8b79592b166ef8793f089d756f2b75875946fb819432dc9592b5bc6c49946598eb42e9f0f29637a222b30b475261264e9049127d6f0392ca42248f8b753cad661328d2dd76264830bb95a4c44932b3858539f73f05dade8b2b0bd4750a4fc53cac939771796a245d86f3f91a4842ccdf1785a65d731)
(br 68
(br 152
(k 7 9 0xa75acac51c5c5a90679966102fb51bbc59976bd16b518a314ebd5d8458f6a714f2b14e77a2f0b59c3c4e56e9384cac4bb16ea717653cfd6654459c9c5988153c2e2e166bb11767a7c879173f89cc5e160e72b5ba9d7aeb)
(k 7 13 0x10b13e59a3481bbc28c9d22c9f226b3938b38592b23b035b90343dde14687a06ef8896481a2a0fb8aa06efac877906690a744e2e44e071d9ca0450d27206efac875a9d6e40d1b3ac4c90f46d4f5947672bd))
(k 5 6 0x2f441d669d90d6412eb38784eaf5d62dc36a4e0729)))))
(br 119
(br 87
(k 6 9 0x2845991911a166a987cc52a2324c532117153fa35430b04c516f34aac4466164649ca2a9ea524944acf6170f598a125250c3de6a7)
(k 7 12 0xf689252b16989d51a5422d9e206bf28c92aad3a28c7daad7aa1054a54a16781b5530f53887c9451ad41b61ea74493d28b190a78a8a787cc44596a34c98a7b0f53d64ba146699673d03697ad344cc429c5eace2a81c65020a79ea4e8916267c0e2208896f039489d2f4a19cc9414f2d44889878bd8acc5231323228c51c65f6089273197dc556648495a73254548cac60613e8923e58a55a6ff))
(br 95
(k 7 11 0xff2ecaf12590c6c09dca56f0314285c9e4a3dc951ef1712ac79892531dfefb2628da2e2850b63899a7a8913d9396e22d1533d4339091509126788d8888923a9508d48a85260e26d2556f2981c4c5d98e2ee42818b322679b1c4a8ab3cd8f1b4844e99e4ad2612abb7f845cda892848599e4e83691d76958ec0d0e14e8111b21284256f30da95aee362c4798a7c2e3a9323abb81a555f19)
(br 125
(br 117
(br 80
(k 7 10 0x15247606b71522a51a14b97c0e3ab311d0c723b035bc965220631e671d8ca748b96627c9d475522a45bca57aa71525e91d24454a4d6e13d54a0d8ef70bd9890311641af6529c84ec449bce49cc7427d1a5e92b8ecc552272256938eaa632cf)
(k 7 10 0x20e52bd1fcb72224acbd475122f455e668bc7662a913a514bb27b394762e4a455d524ecce5719020c4652223592731d44854a9c93952b1152bb11d5496e45e4e899888913ebb049c0e529c90344adc4e577279292b2571d12b25695a29338ea74b12729592b4e67ea71065388d3285f4aaee32b3))
(k 5 7 0x1310f798c5c7ba5440d139488d18e9d9c84abdcc72f662a11192331553828d773f46566ff))
(br 117
(k 7 12 0xa71bd3a5e95d8eca42a52a15d95d6469448a2cac509135d14e2856b3f94cf45b9a61ce528590b5dc94039cfd12b708343d12d353851ce68912b3d1a6bd5886f2bc14b37a267f1d1324853f42bce161295393f45d131d06f499624fc5d53cf55226421d52a711a29d52955dcc429c9fa2a3a5157629c9f0ac9be171d24a2652a2754ebb9f85da764319)
(k 6 9 0x4f4f32ec9f9769ec2d0f087aed0b4ab4c69854c54549272987c4c2eda6ff09eaa54e2a57611b0b17a90c662aaf))))))))
(br 125
(br 117
(br 89
(k 7 10 0x23a8919295a3a27d76952e41f5622c4a325576632ba27e2069527ca5264e8b910739a55768d1074652a2ed721271f224958e89d2c4bb29c4e94e690a75089fa67314752a5f9eaa49585c8c93ecbc9e13f474ac4accd3a4ad4e15f9c9f494cb562b7)
(br 92
(k 5 8 0x40c40d6e558a927d768d0bb33d2a8ba0641d535d1768185bd2d3e2ed2b2d)
(k 7 14 0x13d44c5c952dc2ed2a4b4206725dcf62f190659e92a47632a91464f8b12a59e204a953851c0cfa4745194e0aab129d3e4c441955533d4485d95f4a606b720e8ea7aa9162c94ab5c9e84e926b74a88d27b198b8ab13ab733e0627acf16e46bdc464f755a758e2329d2320ea4ab3c5392a9da4c7415f4a4aa34956c77b93f538a722cab6785597ca720d2b18f1d4e83dd06c764cf552a1)))
(br 129
(br 107
(k 7 11 0x15251cf45b8a1548a928c4cd7e51a84c6142bf28e52930950b7499467d9284a4b6930ef448b73bcfaa39eac422dde4f49e93d42c4c96ac53e4b45b1428b5fb144a86f5894628d7ebb14a5889f778a112e49916a52c58a2e44ac742dcf552cf)
(br 137
(k 7 11 0xcf16e4a5deb311d2567a0c9998ab7badcef9289ca667d8cafc8c91d5764a2cccf9ea842fdee1531d1532d67ae417f3318e31d564f8ab5f89f67ce63a272bf1395f99e4fcccc79e8cf2fcc719e4fae46796e5fa465ac5)
(k 6 10 0x17e2faec54b3c67b14224954657e4542f952f733d420b25f98eab06b255161649541b3c19e837b92a2725f2544ed257e916282256ef709325c8f2548954b3c978f74f89f67b15731d)))
(br 123
(k 5 8 0x4695217e8d2a455b16260a9559775d5cc5c628b7216bf3163a3154ac7)
(br 138
(k 7 10 0xbf17ea111231d422fd8b1d29217ea32cdde31c63a4a4748da4acc4c446d2546ef44863afc11b4963898a9275245dea3508a4afd8aff18a314a38b8932ec892c49e942a35484f92eb11424c43aa2f3d44a8dded7)
(k 7 11 0x4b53d0bb33d2a548cf24473628cf14a5fb158f1d17e2ad8a0c93eca494b1462cb44f906116a764cf5df13089255195389d475422669531cef5f92b096a5656bb62bfc17f2b3be5a1764cd5125d9ea93163ab90cf29cbb28e7a27a634a4c5152cf0634aaee5613154cb4254fe2eca354cf42fe8ac58b92d0fa174b1a8d124acf427cfe1f48951ac40a53fa7ca716353a2e7ac533dded7)))))
(br 119
(br 129
(br 103
(k 6 9 0x1f692a14644b516c508b2ae57251465596a122ab0a1a38a19ca8cfb130915589eaad6ab912b90921242a52d67a4b492a327d1124a8b5ab65b236873ecf546d7)
(k 7 10 0x4942ccb526aa39eb5c14948a844acc93ec96267fa748ca4a0fab3056cd67d51b5e7ab102d546759e845d25191425f85fcdc3eacd93257f89512b3d2248c94f928970fa952d67ab36bc2c43e7a2bc90a5d562bc90b5c4855e52aad162ad133fc42e569eb5e4ac5))
(br 105
(k 5 8 0xb325a4ae2a43992a725a29e1eb918a9483254e7d2e67a25664a9e5b1323e8a98aff)
(k 7 13 0xea225ae1af318ac6cab226b316a4acc9928a30bf518755981d4bf519f54220cb362abc98a4a59bfcd78a84654e28d195098a0dab516aa35c8bf7fce4c935e36146ab0c5a78acace3216a7d254a7b145a8b553cfa0c67d2554e2a58ab39eabc27ab50a71ae7b4f5189ead49a8970ea43a8e7b4f59ae4a7a4a25c8b9eb5e1f0b)))
(br 131
(br 117
(br 92
(k 7 9 0x4f952b32ac548379d43ab5d670b0b304f59c2cea2cd562cd2d16681c944a885599f459ad652932660ba9f9e869cac9f9687d1752d0855993e0a149975533d90a9c25566114b38b85595f030c6b3232167451675d46a54fa4b54ebb)
(br 107
(k 6 11 0x152b31662544d52aaf09ea4a8d81acc9e889286baa994a4c57857ccd522552147c4a47d49abd670b106598a94b51245d2a27b03254b33eac445d5215e59a4ca53e925079a49f44693154c5d2abb)
(br 62
(k 6 11 0x98a9264ac4a712a53aec1e5764c52512b5d64c2c44c58a54a742a062749529d7719129498aeb26161294990eaf5da342c53a21e8921f1953b4c53d2a4a53a474c98589558851ce675252a5c3d4eb7)
(br 74
(k 6 10 0xae90b9693b2508b29cd6a38afaecf494952a4a334528e25264cf549ae9046490b2ed1a2a517116538bb8bdd42ed524686f64d767a464c918c85a1c8cc5e5b3110e08faa35d43aa54e464b742e4b1d)
(k 7 10 0x54a9c2bb3d15725ac95d1632d98853aae3a11f1313b4913b2516ea7348bb29d0b0da6313f43d4ed327a29e3aa92350e89094d55494953a0d32140c42d075d2261bd06a9242ae898a1e8754a9e7a0a754c7c9fc2e3aa1)))))
(br 129
(br 107
(k 7 11 0x579f48d3141599eadb3311a5b98a7d0fa17f29468b14a56e4a4b962c95272b0b79e8a1119579122a4b71f52a57543294989e92aa967899c4c50afc968b6954858a8b16210ea99e8bf6284190f175c88e9845292d488898ea7a8b4a85cabc2e4bf9aa344855e589294aadc2e55ec514a4bc64fabb)
(k 7 11 0x9543aec5b8cf8cafc22cbe09167a2d2a12b6992b141f656558ad9272916e8cccd1616e7d16e9d0fab159823cfab315e2fccf2bcfa9309f9986d3eaac23cbf2be568e93e2252948a2d8b1324a5a8af34c95accab6285acacd3044da75d3eaad9e53c96a7b171a662813c9146d7521a79f576b9))
(k 6 9 0xbf2bc2933f1496b9933385acc55d3f59a5614959a24952e443b1666bb04863a64c2c1f4b9998929733343aed66d3)))
(br 107
(br 129
(br 146
(k 7 13 0x4b91d2e52ab311a2bc9e97e7521e16254bf1f412b5f4fe5642c7d5fd7446cf652931224b94a53c46cf5192fd462946d1f45fa35724acbf1733527a594aaec07d1b66ab9318a515e952861628632cf12a464519265512a499466b0b742cf22569364d74fab10d21f5722c6325f86b254bf3a8bf4f652484bf56c8992a5f8b62e6432b678972569e95e6b2fd1648495a7a9512a52afd76c5)
(br 140
(k 7 11 0x33c5d8556791d21e2ed4675cf69e7d05fc753d858bf5d8bf6293d67a2c1627db68759167d898812a48b0fa5b51345d7c75976870a33e87d45b3e7a28489112bb0fa44b3c36ae5138e91325632aa65b330cf45859cf4cf7589ea9429f3d3ea8d7717)
(br 137
(k 5 7 0x2245fa85175d075ade7ab11421427d4b64e54b3c2852d9588ba7c4ce7aaf0a199afd16c5)
(k 7 11 0xfab11169f21e5651d99aa4b511616b3d22e1623b21116bf27e4fa1e22d7f3d498a9089458fb490a9498aec2ca945cf59ea119e15d8595d67c769219e6f2ba7d1334850f5da1615e52c2ca967a2e7a9513d9b92a26e4aabcfa0fb212fc3ea55762932115e46d42bf05918ebe9492d67a5516c503c97eaf4984b926af5d89eaecb75996ab9))))
(k 6 8 0x1173346c2a6570f08acc51f46636a31259990b87acc23566908b324b21859198d8a91214ccc69511a2cc566669596c3e56bb))
(br 98
(br 129
(br 137
(k 7 12 0x33cb32ac2326b5797e1ed9e1d49ea3a7d5992d14a46cf44ae6a8e9f5573316624caf2cc9f358b72bcb313d3a99eada969f3d8a5a7b2d15e5f9662bcb3ad8af67a5369958890da7d55c9413eb33d87d55c5c55899a3d6e4f91923b2128e4f9254f4a7cb656285198eccc2b72da7a455e55c3ec844f5393ea3b3312d99a457e8b)
(k 5 10 0xb31671d13d4b5724b5fe1765798e2bd9f2b0eab38ea5423d4a7fac42ac99abe3a495febf))
(k 7 11 0x2fc89b1c237194ad4e2669f5faec474bb2430f8585cc3e5689acc10f195989f89b4c48d7613e8baecab69892a2ec7052cf4f69f22e4942767a5ca9c164a99e95e5cc5d3e22e3693d5491b9aa0c53d0e5363aae26f7))
(br 95
(k 7 12 0xa32164cd1f8dc4c18c756392727c4fa731731d462e450b1d56f724a2752d1332d656242519f5564a44e91250ccd17353191b27455bdd1a04ed764a24d6b2909d3e957333dd6e42cbb25b2711b9481027d4ea5b2b998ab28d9f1312a13a96c9616ff08b1f6ae51855d3e1655ca36781547d4487d4ecd445a545787d5d93a8199c763303)
(k 6 9 0x59b4c1d6559d6ba8e8b72a453a7e7a1533d34c11a9faea7aab8bbdc1f64a2cc9f2bd6a57469c745b9a73d7b88316a9f055464fa27c96c9d6a9304fcd56aab34d9f03))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [106, 96] [102, 104, 132, 120] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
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
