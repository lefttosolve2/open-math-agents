import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H3.R1.H2`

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

def rootR115 : Nat := 0x1080400000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000100007f140000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val ∈ ([106, 120] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([102, 104, 132] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 122
(br 139
(br 93
(br 145
(br 123
(k 5 6 0xee41b14398a94ad5ea704c8995eb3e8628e3e9b)
(br 144
(k 6 9 0x5295e830fd4c952a71439490715eaed0e029b129a7a86a49192a54e33c7ea87294a88c9e4af41c9f95f4380acc4c9522665a2a53ad7)
(br 88
(k 6 10 0x11928627e0e41d438083f52d35c1d4367892d2c33d152d8fa6c28cfa4cd4528aa38c86f5486f27c1e6ae1e52d51b3d3620c890d639a5413ec94a66a43d35ae9f5fab323233d3f4d89b15a7f4a952d7)
(k 7 10 0x3bb14d711a2bd8a54acc6788b2a62280a6c8391f4cc4dca65a141b1ca4266832d7e9314d61e4d4a19fb298d83f63ea715e41c4cd0d9e1fc678fa6c3d8991528d39b5c1fa9919d9e1329b234a957ace96950a98f854d3d0f13a6097a4b5531f538a914b9aa33012ce27c4cb3e76fd0fd609354ec3d6614596911406971f13a4c92a5eb3d3652c7f08d4ab3c54c3daea3))))
(br 89
(br 133
(k 7 11 0x67a241e469224b196d24958a929caba5644d265a26451aa66212da49e482a244491aa9be9bc4e98210f0f33d2a22421d4e4aaa6965f83bc3c254bacf13a459bc4eafd63351128e8a95265a2932d12a2fcdb19568bf98a9441e0221e8925a8d5190f4a87d4a44acdf2d588992557ec9)
(br 153
(k 7 11 0x8b25ca2a6a8d1929512a2558210e469bd52295322928ca9487222d73cd945fa0a13abf33e921623ca743f4de991924c87937a3602264a9538a92870f14359c8e46b3c318b17eafd2a7325a8889721ece82835d67a1a1ca78791143c549fab115305379052c47ea559e890790f28d22458858c653a3c9f602538448f36714a88c645893259ca544bf43265a3ca352a9f)
(br 117
(k 7 11 0x4141114ac656223495a1d5221c8d255922569aabc9292a9f26a95a4a6f3c95727698a6aa31059294e19d2a9f2d64b56224b5b829bd1351296106fd6489d095a8bf623291634ed4618d6b4ed62254a74ee4225a94bf42555246c46971f)
(k 7 10 0x2953efd26a4d55e67d5d0f18e2a29f7e8405fa9f33eae5449ac061eb105da2a1f0515732511a989913a4a90e1e51b350954395146c448795ec931862952a525222603350fd315124695247ccf4ac44f74b))))
(br 153
(br 95
(k 6 9 0x264c9304cf1ec2766a88c1c1926d4888752b1c0fea532676439116b911232a5262a1a0ec939a5414cfa4d4a50fac99d89d1fa912ce7ea3264a54e620ec94450e9f)
(k 7 11 0x4450720e1bc54c460a8313e3582a4de88c1506c51d66083fa248d9cd4a46d92324972243990ec15188f9ed07182a320e879113263e95a586f13f0713254c7e4223e4498aa91531182a9c27ea533e4224258947350a3448b2c8506a50a790c45523f48791a5199f3507e99e671fd46a54452ad7))
(br 161
(k 7 12 0x106ad2fc224f70a67952a6c24482a0d8a2526f0cf4ee6ab126536bd0f7418829ee83628ad16251a2471242836b8870f27f2bc4fcf7529126f4daa44489717f5743c2fe531b21633e534b4845799e5fbde6a5445fca452ea32b888cf2fc35c4cafe36a3162466ea9089b2a5ee831354c61617f518d94d4a2367f23a8dafd9295)
(br 81
(k 6 11 0x4c426cfe4fcdc7e936bf14a8797ed710653d1f53823b3b4b5355291b98a557e0a55f99f37131b1c7d370b23e0ee37c7d36444545526f26a88c7d4e1faa54d51122287aa5aeeb)
(br 169
(k 7 12 0x55c6bb04cf20a7b8c1225312edac3f5831109b29b244d906a508fa265a2a6621072d048a8a838297f31b5856cb5315289f9832d4c5930b0a8a7caf33d374d94e14c956bbac98860d25315f857d2531958989bd11295af1b)
(k 7 11 0x4a4954f93167c1c2566267a0f1f03ea632b46dee46c95cc51f4aa9cbf1624452a8db5c2b4fa8f9ae0ea314baeb9091f2bccf26e6b932449526f257118294f0a95799f2b47dee41c9aa634f0912e92a3bc6d7e83)))))))
(br 89
(br 133
(br 100
(k 7 10 0xc717ea32bc4b90f458e9578952347311aaf51a9c4588d4b9312525d57b141f5fa11651ab4428fafd9493f96ac45388d1fa9aa5ab121ee94b88f08f96ac49525b136384588fc04a7a8913969828f26a98c3d4689)
(br 154
(k 6 10 0x10108d80a5c99a02a33ac0cf4aa74e64cd1650d470f13380afc274af146608891de5fa8c734e95f4980d2c4fd2e57946e9)
(br 82
(k 6 9 0x5fa76aa43ecb3315e6384cc0467c3d47310c7958b12255b2d09d518419de4a9124ca8d9e19e792a489a258f1d)
(k 7 12 0x4eccc4ce32ad0fd5798f2b05fa8e6612744a8e630113a43c749992b40463946ad9885798f2b2b65a284c12744eaa463a241b60a4a9465fa663a4b4448b2a488d475523918e6298212b1d2572d4e8c5549a6fa6f0a2c3e5613a43d015197e556277d13a87d966657480a1ebd18e5191657ab6621334b95e2258f2b18e44ab65a0a38cd5444cc44cd465489528cc744d463a81))))
(br 117
(k 7 12 0xc1a8854a1c6f13667a5a544d53b7ea8d13226828a98f83ca7d1f4a57a9d0997e88920cd72329f0a38c8fd475531f60a9c378ad3251e2744b6327eb053e41d110ba3e94f0bf5b7eb265241c4f935958a5ca592fd1524ac9ab25fb118fac48288f186261628292989d3c41a265622531099d25030526719569192635b8784b52eb144d92c5)
(br 145
(br 103
(k 6 9 0xa1c3c405fa4a4991ae87a0279a58d7292a5a870190abc6b898a34fd8789aa932724e8b14193aae9b14155cf33b1354a4bd2ed2e02a3)
(k 7 11 0x45b24d714645ac48ca926ba1e9d136959464e94e2bca30fd4b946b164ca44cd6208929cfd64d2d471f034902555886b22d460d7190d6995786914234ca44866b192653a15a7eac489abc4688f4d9fa57a8d9224ea34944fe9b1915751a973560c044e847c04325df334fc47c3d161e4a91164dac499a1ee94b90112d249293268b1307980c855ec5))
(br 137
(k 7 10 0x192c528260c04112c98f85fc9e02a30c95394523327192324814fcb42148d0fa46d1593296283168b2b13a35c9e02af2829691f5881ac8956c9e022532b14b0108f9588b93a5223c8b2265aad62b1c4e8a9314bf0c556a3a64bbd163bc7793ec1116bf0a746952c95188c952b123e8908b47b158f33)
(k 7 11 0xb160c044cd1e24f3367a2c23ca2c160216282c7c58a0a9f99a5c465114d53a20a7b5388ca0a74a0ca7628c92744aa6a64b06024944eea3194d59f0f0a727e02544831d35b29c9f62899414aba1ee91014168a879e59eaf12a23e894160240454c1441ba58a4049541423542e9678ad2025512e52b14a92020df4fad94b8fbf562c7)))))
(br 117
(br 103
(k 7 13 0x85a32c111941ac441af495921157052563f5026397ab141b144ad5e20a8312b2316348a3aa35e8bd14691a3e9127c276232b58a6c1ccc14aa0a224911d448a548127c22e9a7d0954893efd252bd5888123a43e327eb048ea1ebd51a9c5592f2055e4bc20dfa954148895b93a6a8c9114d47920c9f2548ca05faa36084da544ea0562d7)
(br 98
(k 7 11 0x91906a920a8c905458872c552a70a4a6d026492123456d025e864a051a5d41a4620496a2ca925a54856d152d40c65291492065ac989abc35e664bc8fa9f21415062b626ab2660ad2584b54c15061524d92d4655a812436b116908ad8ca9626c7)
(k 7 12 0x4c55f0b23a4fa3e43e16a7046488a6a897ea8e3e1069f28d6228c1cd2a58ccd4ed726a42d5e4a54ebd0597e8fa20c4da8d1385820d3e4453651ac5aec90a98989b07f2bd36284a4a32ad47c4e162232b44c257117ea0c96a2223f118cab562c7)))
(br 85
(br 137
(k 5 7 0x96b1d0713a5098ac10c583899a758311041aa4486968b628f740417c7f56a248091956b158ea5)
(k 7 12 0x22252a7435c9f4ea23293dc41c4ce0eb129cf79aaf45f935538a72fdeec11494c5215284ad4341c3e6a2a5352667ed24a4b0622c51de33d362f4c15389112b0f0c780863b3d22304ef87d2c48ba686202c129d0720e2454ecf20248afe6618a57ba499bdd0647c60bbc1a6023050633d22bf5182a6663a506c512abf1360f24894ca35fb1d4b0b))
(br 81
(br 133
(br 95
(k 6 10 0x74a3656a0440a64c90f748874ab501408814c8a126448cd69a7b0814ca0264b04808a1254991de4aa44de2f47b97a919a896a629140502cf09d4895a0f3511029d8e835a6269232812660225592a5)
(k 7 9 0x9b29cc90793251e204993254ec123e3048947c609ef43183134783a9128f2bd36c713318f2d18e77a945398e26ddf3512d8ca056220c9abbc9a902a7609310914050f3a6628107d5094e2c494a453674cd57acf))
(k 6 8 0x324c116225ab110f3f9dea760b5c6094e26deebf1922b44daa44da958e3dc809eea55f827d3abf47c8ebdc4cd458cc058313))
(k 7 12 0x3a52e7baf4939ee50d2eb11437bafc131a9b148cb3d023de6a64833cfa0ff1b41d165d0cfa1bdd060b19a8cf4c502bd162c939abc1531f3984699f4b252f7a1b1c528bd2024a57a4a5212351162862cb5930712794a021f4a7405924a49f244516532b404a6a5aa2b258b235784652d859ee2b60224227e5a5362a958f13))))))
(br 83
(br 94
(br 145
(br 93
(k 6 9 0x4a4611069d1594ab0443d1622d8a7b91f5188b2749b1b423a8ccfd367574aa44a501b688fa62a32542a65f94ba61612a3fc85fa2cb212a6e928e3299)
(br 81
(k 7 12 0x89a04b711330a84227191d28fc2cfd408fd42c75c4d42751355654140881459422dc4d4ef30a85063f48dbbceb1d15ead04cd16818c8b12662be7281304921f49b2bd32284a5b04f7266a7a2cd30104599675cd4d253e430f)
(k 7 12 0xe92a49712a7b90158881081249f458952c589abc3da724c9d26087ec75014fc2c4d274c3d161a4e91623fd3f74a0c3fd163f4b142c8b9fc043bd2a2656274c3d2e232812655eb30e945890ba61e1d28b11e44cfe45c3d521ac950ea87ba52ecb2624e494a54b1858952c61e18b2113a57ca626eb)))
(br 137
(k 6 10 0x1ef292bc77a8c197332430f4e8e92a5164855f070e94653987881266879a487a2d4611995a055eb30a995a4212b9eaa63a0af54d1cb794bac3ad52a0a028e8ff47cef2de7243ca4ccc99a8e32c1)
(br 133
(br 154
(k 6 11 0x2ec408d243d627b9d24044aaeea67311660a7aa588b589d2b314b8091f5d91947d4f87a8c4a451aa67a2bcb1cfc45c6dd2830a19c91d5484b947012ee522ec438faa31ce3220c54aedd333)
(k 7 13 0x1d2bb17e58a2c22d56414953a4b1259cc237534cd1f8297e749628323e264e98e89f95ee98cacc4e428d37318d84b91b51cc459947398f8b127e8da6c98a6e99a8e3232ca59d2b328c418e652d6651dac59d1e3a810a9a660db5351c6d1f988834cca313f4c9d2b38e91b04e976cb74cfcb326ea38cbfc15334a8e621673f8e93709b74cfe321ccbb182a38f851aa652b7))
(br 141
(k 7 10 0x4842edff3112e989821055db04eba99cc2c58221c4cc84549330521e54dfee95d8fd43d0575a0c98a7a4be929a8eb306a64e53d778f7054aed0f9aa731f1fe82cf6baa303aa5c8c87d9ab05562ac4b6591f1fa6f0c5549d3351526090774bfd7613f3513efd415d733)
(k 7 11 0x11d11622e03071199ac3c306022a60a1826f4d61e47ca3c8422dd3358393547441d3a0e983aa517217faec8790f20a87bdd5226b0f20a4150f7bccd2e415351ee82953879bc1cc83b5a0e41d5254d82ff5d88cbfc7ea0e2324b7fa5c7e8ff8c8fd46582bb20e8cabc3fc58cd4d23f5324d6330f59cac4a4599072183882cac54c848fc748fa7220ca354cd61eeb)))))
(br 119
(br 105
(br 100
(k 6 8 0x2929ea1c8fc049e93d27b1b43c44628af2367a2234b2531b43848d2c3aa532346d2b0712a2cc815792925b6712d609d55216660d1497ccd1625ac54892925a9492494a227516ba5a2cdb13)
(k 7 12 0x80c8c7e87e9ad22033e4240bf5226b103132491121d050811b5231334895a1c43c443a90f132961b6570554b142228727b134165644c9fa5e878d91924a91c1ca0919a3a47131392728189a3f050893e9394e8a99e92b7ec44ea46d1111195c149ea3e99a37134f92b47c2652a51c8e02c1))
(br 133
(k 7 12 0x1664e9830f1827f0809923248736ace7e043b06022c50664ace664fd4b58c1ed665bd3c8787a2c648b34a8b3828ad58a5c1ad92234955149143d264054b3244a8c989d5c8cc3d66af13a5889125247ceb1b55c9ea6282c3d6e2667b33d7e13a811b48da46286268f9d40d74b91a3f0129e3e84c9f55e43c3d82a3)
(k 7 10 0x878a33d8a32c52933d1632457c0415ec94cc3e972317e62887cd4b1c45824c40c6d744cf4112fd6bca42b4f6bf13d88821e7b1141a1e4d4b112f439331f08926b2f7e87521e233d6bb05471b04f61e8b5988b43cc52fc4e61eb34e8c913d3d90521d170f13d8886d87aad820912a652c910611b3d4a49688d94d2d92b35790f1662cd133d29622637292fc8f91b4cd1f41882ccd3d87b054713)))
(br 89
(br 149
(br 105
(k 7 14 0x32457a6464a523267a4cc44cf6224b467a7f451162050a54ccc9985497eae304a92667e6d1124c86f54cf6168713f33d1f808afa7e870de9933c94873184324be6d25a49aca7b57132fd8582655e8faec544da4a4e6c983a5410ea98889980843aa448d769983c84405494e5020dac14488d205520cd254cc14215961826495742a7ebe216948fc419928f040a753e64b2e9e3255f13)
(br 93
(k 7 10 0x992520fafd465332111a608a50fa368aac1449191927fbf452c2d3209a8d22552871121b41b4df0b4c86d23443a2553050f6182879aa320899ab04c931831a24997e89695e9906d96916c946836a1c21e1e4f5fe2f9ed5295)
(br 87
(k 6 9 0x10e2549d67c648584948652255218ca8425632c112a6ba642143d9967a21443a058aa902da1ea5a3626514fd2029ec3d0ec9)
(k 7 11 0x154628953693354b042ad9620a892329920aa92da7485905325fe67854c1454992951fa628c954a1c549fab19f83db3c414878598a7eb042350ea987a2c4c98a43c4f61ecb5491113d47c4c4d58b0f0a9439330727a62c1582eb0a98292a25488a167eac454c15822a4b162846a547eac59297))))
(br 137
(k 6 9 0x759a74f3fc60abc608b720444b05a69f25299c041b48d069468db2d519291022a48b4685f22cdb2d6988d57b248c8afc3d521569d252a315f9ea52eb5b8af21ea96288ed3d5f47da721)
(br 145
(k 7 11 0x325490ff53e162be1ea4a8c25ca3468893688d21e6d54ba442e7e18245cd61eb10cb27ec94b8c935d462849f12ac9698a312ac92a576176a93255f2921e859620a93daec80b4d2a34c7e90769a32bb90a6432e1e4050f35d461470169885a3428e32812655ecf)
(br 133
(k 7 11 0xab0fd4a89cd3d462edd71f09d8f94d182aba7c3c2330f67867c645d99329a7ccc252bb324cf3fe67491012ec87d3c4e97680a54b110f4693ae98c888a6a37aec57c0425a731b52ac99489d25c4060ad30e68290f1b50ebb176eb8f89913244b041b69e44aa44084c912c13694f21e758da8954c14428859989734c4ea2cdae90736095e56c7ed3d161bd5732d4f998b58871beae5bd3ccb1967369a563b3f)
(k 7 10 0x49480c851f0c14f92149576494a9a9735087548a92668f218796b41c2c4a3b1cd42a58a69c863eeb044932bb808ab10ebb34e2211254aee0a0f61ee6b1d47c54c85fe1d6d327c21da7010cb69b244d64a4d5058f8a990aee0e11d549ec378549edd258b2c4a946112c1438ab65cd61f33)))))
(br 84
(br 149
(br 93
(k 7 10 0x21e6f4446bc8c878631cc7b7f87723663222918e67b8f9ae9518a4751b485fe87bdc888af1bcff98869a66b59bd11266ff8f88b1ed8b051fe06d9886d43d831ba9883b24b5a3683bfc304896b8c162c466642d110af62c1da687)
(k 7 12 0xc5041c838a7233aabcf762a6c9e90f16243c45ae48d0743d134158aeb2228381b6529ea3e2621c7b90f0b4449791127d42444439033d47c4c9ea624785f1d63f056082be63408ea4fc4cf72161927383a1c2b4664bc9f458a49b4eb0562b4c41469bde626b875a3c75a1ed7588634a441da68792975c4c22e0e3f5d6b110fa6bdc25c6d3acea4f53187c158acb))
(br 144
(k 7 12 0x2532329647d138db4c44c83a1e899d67a46c4fc1c8ec4e52eb02365f36a449fa464f60e752461b6369f69882b4d3d1ae9d23691bf5d6c506335e7a48c32de4d79484d3f4d75886d3f44592369a7c8db5c18d3a9ec3d8acb11151d1f8388e836d4dff3110616e7369c1e363fc1edff3f1fe88a6b0799899c1c20d3b0f7591b22caf3dcc50e6e926cd70ea7ba7a2753d749ae994a646bb)
(br 159
(br 105
(k 6 10 0x31499bdc8f843aed5d8da4617c8799ba494a3e3a6230725250883d14eb252918f8a12ecc5438a1315ee0c64ccea43c44a68af56c64658755bc75d30b26683874c761627ac58d85bd14914ce3f05)
(br 101
(k 6 9 0x10b43c48e224cd3d87b5c46c45c8c1d5fa87bad8a4450f6bac4f708e9ce164651d23b0f0eb119988ca6487d3646e9)
(k 7 11 0x58b14628b13dd055ba4c4653141a3a91841c6d0f16243c45ae2c50562882a4c6bc8d6eeb11f82935748e94c53d20a4d5d35b47ea6758f70838fba429828ba462ca69e10e5b9ce3f538591f23ef723a8ca220ea28adc7ba693d46532e99190f44446a230711f83a0c1129d8e8c588cf4b0a0e46d116ba3e951fe83907889113d9534f532e91d21127498b5b379118fc1666bb)))
(k 7 11 0x10b1a651c6d230f78da1f4d0a35d91b47dd623ebb8590769a1c0bb83ca646252a6a46bb182a3129a5a8ad385894c2d1f2172343dd74f11f85851c7d3d8d8eb1a626ef7131225771f31c6ebe1770b43c224f736c6e9a2a6bb2368fbac5dc2c8db4d0f5d0c57584f90ec521683b25a643d4d11a1c5924f91b6bca5961123d982a30c16291b6ba3e27ac583a1c43ba57733))))
(br 79
(br 105
(k 7 8 0x649823060b2b0609ee8f95c7c33e4226cf72324cc86021d32188c8c4c935438992dcc14a864a1c528a590ba6222248f932c182c6c459924a4a562847a744798a6d1d623cc536a1582252eb12991b164313)
(k 7 11 0x628fd1ee6d1133560aac91867c64892267f99862a6a638d874c8d1387b2c26a7eac59644d6e445133f41fb3d44cd582eb26a3dc959587ba1f2b0956487f609321924c9b4889fe9aa249ab04c71ba988ca644c9933d13d8fa55050fd46533211072fc7220e878c3594f59210f3d44cd6660c994a544a66af7484949299aba41cc9b4a87f13b1990a6646bb))
(br 74
(br 149
(k 7 13 0x2168b3acc91191233a932fd75b044b93acb0d68f807b41d3b1f44c4447cd74486d18532ff2969a90fa991b8fb24c61ec444f6c111255a94309193f49b7fa649a936c939847d932906d4d88fc1ce69991aec0af47d33231122663ea55d9010758fa24398a09ccea5da658225e6b27a0dec1809f40b73d60a3c41cda48c7d92d3)
(k 6 8 0x226bf123518489af297591d4043ae5244dd29169adc74a1e4a4e9488b76bb2c9491b20e7fccd237493354cd32a69fa7a99bfc53caf6986d4dc8d32bb))
(k 6 10 0x16e714645d9a448d6ee9176a513d8784392367c6487ba50214f5560e17f632468dd95fb29099a52d38392389ba522c522627455a52fd62a8419f193149a3e841dd64ae3729246a3c65fab1)))))))
(br 76
(br 119
(br 101
(k 7 11 0x15b3334c99a3669c1c838b31462ce0b0f15a59c1e669d232828107214ea2e0e282931674713d90c8e1eb133c50d5a2830f4ec9d879155273324323598b32baa69b459a2d4628c35e66b325693a1e2b4b399a4c51bfc43c4bc85664849ec3d620d2bd51c8d3a12351af482ab451a421a48799899a1cd6b369c04548b1162a98d9051673d2c4499669d878bd2cc8721f054b88c93a96ccc488eb1b43d470b)
(br 105
(k 7 10 0x4cd669d1665e913414ab28cfd275831f035a6d5e2666b59847d233d851c8d367f17d4d91f0afb3c8d6625d426b5e852e4a9cc7d19095598a59f5472360c0426d7a273235982971f1424dc8d46bd11d51a42484a38f84abf52124e4da8e46b380891ace0ecf)
(br 89
(k 7 9 0x11d147393fc4b95f0713a459214b8954855e28327183330cf4b51c044489caf53a12ac12f6022f5630f1824988b28d622bc8fa8d0f069459195e88ca4b473fd83334ec4c4b8afab92d12380d2d46464a927280992c11929727222c9d8e88ebfe02a39993927aae97b3117b194761f0b)
(k 7 12 0x9393d58abc9187f649266780593dce526af5fc2c246cf5e850c2ccf2462c49cc7dfed760929182ff13b13129a583f9bcff294c11ee363fca79ecc12c6cf2028ea96670b5fa8c0a5a5c2c85c6d7e29582ab))))
(br 144
(br 93
(br 89
(k 6 9 0x69c149d9a7011a66b94a3f5270708b54a330f09e916af0fd458fd41b3e0e87869a54d74660323232405a62a48d47c4a9967ecf5019590191845bf44ab4e66ff)
(br 74
(k 6 9 0x21e82cc49ec1c3f5ae65bac8e9facf0fd30a02a520e43d964044c55e4f89ea035d67c1d3621e80d0daf2307b1525f989011854a4f51b0614f5fb3334e0e27a9b35e46ff)
(k 7 10 0x13b1b236fd123839fe3fdfaa91fe919238387ec7c91a0f3d1fe8f8f748e6f5d548a0c7c83bfc33c7f8391957603235e8eb23669bfc4666e80c8d3e9b1fa1568cccd3ebf1234e9a621e6f20269a33230fe8c9a6ff5e891c641f5fed34f87f09a6f09a36a6c9ea0e7f9c552cb)))
(br 101
(k 7 9 0x19ea3107999ee34c34c9d91a8e0243d2321ea367af441c89a0f334e88d28c8c9233fe4e9d246165fe3fcd6d38088cc3c87a8d9eb30cf2cd461d69190135d672728e918b37fc653a35c6bcf41d691a3c772ca7447af552b1)
(k 7 10 0x8795e43ca19ae4d95f01918929070720e4f55d91c05a6b3101286f74d99e14647d2f0120ecf0fe22680c8dee15d91c059e9b69889ac4106d383a1ecf09399f23578694e86923e7f9ac91b3da70159af45289f838a5518579194eace26bf)))
(br 149
(br 89
(br 128
(br 105
(k 6 9 0x10a40abc6784dc8cda409e45646f85a1c2bcd627cc95d9451b59e9511f408a9c7d0b37c145150b4cd1e4cd3e5155f13)
(k 7 11 0x8b0daae9025ec3c98a7224e21e7f0b05f21e7efd45953217595352587b042f4d642c64c3d594385e9542046f99a1f0b2360a58a5ca591f4650ba281e537234642f8de19c6f1e59f0bab9190de7fc2e662971f7e89ea327e97c7314a8c9fa46a1e1ebb095466464e4aecf6164644092aaec2e8a5048d4644ac2e1e15d91cf5faaf))
(br 133
(k 7 13 0x2271919e57cb453c5899f3f458ad20ccb0fac94b8c933d5e20da629e8327ecb19e1f47957a5577451926585f255161059ca764e4b49d12d5152acf699051d243b2c529fe67a55766d0bb2f906588bb4abf420ccb25632989051d24acc6bb0f0b145a1e1cc67aec67912d34a858b04828599e962bb2f87fa2cd38987319e4906f5d97c3c9194ec3d9733)
(k 7 11 0x10569b043f5820a989abe529320e899073fc4960b0f1525064e27da609fb4d1e3313998794163e9d2324652e28e99c6475a1ea96590f25aa93f499913a3c6582b112a50e0a4cc4dc74fd23f197f8af4f5290fd439314a5414ac7c4a536246af69c960e3a54111b0523282c7c9295217c83255fb3d87aec24a9b5d89b4955e13723141a58959ec95a64661ecf)))
(br 94
(k 7 11 0x24649e020fb2358a6c75b3c47d365789b7b93a09180a6d9ed313e7f89724707098a730b465fe41430c3cde83569011d7053fc4f5fe2bc67858b13dd57808af83c8d36bb074a7c91a3d3a22c94bad6212e4653f2305f43bfc82a1e2c4e98c9bd76cb)
(br 84
(k 6 10 0x1a66ba4cc11053a52e4983fd0b43e62ad7b85f35d3a24675a7562cb1231fe37a0d5a48cf7131a9c7d290a2c2e46839fb3d4d93d12943ab41d6628ea5213183bfe7a956b8468ff43e7a6f27d96bb)
(k 7 12 0x19eeb182ab182d30d32669d5691924e8cbad62cb2326987e9f47e923489647f8e9919b536bb0cb569825786494a8711a246af69c1c67a0c4393ecb0ff468937eb5c2465299e3e515fe67833cea144fb23578a520f450becf3acf23fc91a7c4985717e46cf36a6d7695))))
(br 159
(br 89
(br 133
(k 7 12 0x19d1f1171d21e8ed3c5f96217e592b53a21c7b1e4439b44e8ff5ecf5762fc7497e9d2c6b65f17e5e9194b58233c5eaee8a10ebb2c552831394c4da2b3317ea8a3f46993987a8b1f48eba2c444a1cbf99c04878bb438833244bc3c438bebb7483790ebb58b2c7591947487458e654880b3da643ca1a0e93578a2cc519193290db1d11f50cda75cb57695)
(k 6 9 0x54aee66277018cbfc274bb69c1c54a32404951125dc15a62530775c7c475528c85daa49d8e999c65961528cc7dd70f13d7f8a912afd878d343cfd16c2f632b11a67e91947d432da560323))
(k 7 12 0x35c4d982d30ff1d27ba0b1f26294c1d5a2461d4476ba5fa1a3f0b23e94c1d364a48ea470f11d99a7aff6baec43dee35c9521ef706f8593d7f89d4b51d4f646e95d885cb44ec6562cb123578cf7589f41c50a0c4a9ee67a6da60ff13750dd32356a0c7f8a1c06469b5d8858bf809fccf0593a53e3a5069d232b10a1c3cde08769c75197f8b3c2d1921e2fd0c85a32e991aed96bd))
(k 7 11 0x2bc8f97e57acccf1a67591365a7c9884ce32b34e9ee34c4eace021a71f2171967a042cc599764db4e3e878bf32c94c1e36252eb16249d194eace266f1662ce728c901236bb98bfc106a1519a615a835d8d3202cf1199b9458faed3633c6787f33e02a30fe1fe027faec89a021765f8ca7d96304d313e60ac487a021470169883a7d0f57b3c0f30f44e72949398ca7485a1e0e622cbf338caed6723)))))
(br 69
(br 153
(br 89
(br 131
(k 7 12 0x274bb0955db3c89aaa5686925488d257633e5617f2980c2c35d0f404f2448809af3f2fccf94bf437a1e67a260f32980b144389d2b501378c52251e4043490ebb7f852d25252544aa1d9ed31295899e20a898793b2430521d2980844c952956bbc1a52e1a489b151e21e56c152937856b144687311a694aaed0ea9)
(br 135
(k 7 13 0x8d4d50144c4ebbc9a90521ddea322677913a6a0a559351de42ca995880cae6b4d414ab2f5623bd052f53a44c74d35052f49aaad8a8f0a3649525889ca049fa6a8d13a7b9d8629532b0f649bbe0a3149d2c57a0b14e97d9ecb)
(br 127
(k 5 11 0x14a4a97e58945052f4871133a4bfa68bb8290e7b043c2e9e21dde6ba8c2f53a4147eaf5628f)
(br 137
(k 7 11 0x24f494843d9961ed0b3785ea742acbd8c95285ac494a0a558ab294ad3269a2ae22c547d3c4e8205114ed26320694ed26162758abf03099c8fa3894a76725348ccec6296244c14a3ca55a2763a4744aca592ef)
(k 7 10 0x11e23a9090e94c04274a98ec15df2714f67a7e7788f2523252e254b15352947bbe0218a69b3e232306093b499388f2545d99349406ce1cc8720a5ea9a1ec5d4397c5249593b3e5610664a568f11db08ab33e229519e233391fb2b3251e3254749a78163474788cd1cf73b27280a3a87067c753951d3ddf0b)))))
(br 101
(br 84
(k 7 11 0x87c8d1d1d63f92e6bc44588b18391d4d61e89d3403f408f6796290f41d7623c2fa7d633b13f8d8eb899211e4952c60e2da9d0b19fbf4ad88ca475a9e4461e2ec4eb16422c4c577c1417dd225c6f27c83a268797d8a4c487c8d1ebd)
(k 7 11 0xcf10e20a89628cf4d49192926acf83c853abb0bf44c679e53e1a47d24487b3d46bd0225a662c153e24529252794640de973cb157a44c8c82fa058b0f18b116388e98b012764389594c1c314be224fb0577ab463a421d67d5e9d215590c9c878bd17a7d83cd4fe12b7599e9d256ad2f63259c649f4891d72b119758b2ca60e23d1941d9f2111ebd7e8889d6c76285f20a890d294c1c8288383b3ddeb1))
(br 95
(k 6 8 0x2f4c1182a30aeb158e909df1320e304a7b3d4626220d9ea35e8ab26260a8d8f0b2422b4b1859218d8910fd588713f4c54ec860ebb)
(br 107
(k 6 10 0xef2ac87b146098aeb2363fccf8388da0e9d23683a96420bf3f1114d6370f22220c9aa54898dbfc46a5a9e93d9aa529093d88c1d52bb)
(br 119
(k 5 6 0x106b118229ab12b616c70a519ea16082760aa962889b155ad3)
(br 131
(k 6 11 0x152c51015095abd0e913e2990f274b12fa84809628f5e89f2268f1019097d8aab1a6cf135b48b13089d88895c2c90b4c58cd59e3fcbd1112faa55a4ac9e9d3354858abb)
(k 7 11 0x19e2ee1e7fdac3fd771b17a4f8a36786f15aff33d7663cdc202859febd6982b5d70b638cf18e629825e99ed31276290b67aae568f18a60862a7d7a11e3ae42c50c52c4be47af5562ba528aea565eac5d62f485d7582a1276558be0bed342e9a34c699ac8f52847c2dd6ad1562ad8225eb12ac9791ead7594d21eab52b158f13)))))))
(br 146
(br 89
(k 7 11 0x12341c31e8aa5c4c9d20e2b4c991851ddec749e262333f1ff271fec7958ef23291d1e1eb109fbfd3a4ec2bbfd0769821d059390563bfc3588ca1d0549c3e560db3f15e77d2c7796e3bc8d64c3e4701046d450e8283d963199d81e55f2b256d383883d16462361ebb13b41da61424e93546c3e5626d193bcd343e46cf)
(br 119
(k 6 9 0x11346c48d1b297135b97e9d0a38d887b2e46224c9297291834789ac428c52d0f58c8d9618e64ab4c169c04658a1305a6cf)
(k 7 12 0x41ceb20e19ecb87c8c27562162cb2fd767bc6c579823ad9e6989124cd3404f735c2d91987ac596296829ee749b419f4b46e6a9126a3a6330f1057b8cf83b4d772b1011d68987b965966b9d29d5b889a757e19ecb5892b46c29637531fe83b4d772115a4d9967584ad1156bdda614a60ac46996e1e49d9568952bde26c7)))
(br 167
(br 133
(br 89
(k 7 13 0x2f4ab2a495b3c324ad93ac458952445294aaec25ca96292758895a52955d8dc4c52947696193294ac3d96f1d13a528c94ad1d4ada67e33d112924aa3e4e2b44a57695a29b444e722b4c912b1da584acd4569934993a8c8ea5625549a592b10e5f8894ac767e4ac4e9124ac7458b264efd139162c9948ad162c993bac9597f23cbe11195a32b1415064c444bf561157114a8b71931d14658c8ddf0f)
(k 6 10 0x74aec5d841a0ebb568ab2754227e91c1d1315657a0d8a3152b47aa45d9a62dca34ad061d6af898a5c8c9fca60e1fad328d1e2624d59ea35faf4a58b787833e474b43d46ef))
(br 137
(br 123
(k 4 6 0x2b4a9055b1496add8e89156908d33158ea5)
(br 98
(k 7 11 0xd31a6c73ac5e9a6638a12a5d74543c0b244dc5de44519958eb31e93270a99e93bae9070b33798eeb5e87955c8423d8e4a5661bc9f658c72ceb64315e1834548490c3ceb558879d6a96584ad3a6d484af20a4e4c994bad662d65f32c2fbacb36395c5e96e659a627566304b308d2f54256bac9da958e6b)
(k 7 10 0xef0ad59c9c9ca422ccb735b4c5e966eb24254a4e242b377896b1d2341c3bcb763acc4ae32548b35bbae5231c5bbac639d7212428cc3c2b5d650855d052b2f56727a3ac45ea1e2fccb939215b855997192dd8e48460b1c50848af4c7569ada701)))
(br 145
(br 103
(k 5 10 0xef4853f1762c597010245fa62a56b1659662cddf11074a8b355d9a707)
(br 93
(k 7 9 0x1014450f18a830a5a1ea2b166a316430721e21ee90fab14f8c513d87ba55220f453f4549d30f5e89d2c42faa5291222a5192f8a934af642cb04a9531141e8a20ebd9093d1624aca5fa4853526b4d2f61eb3)
(k 7 12 0x659671141c0fd64ca5470b7a397b0f59864952449d30f0958d6fd2b62283ca487d1d96b11662c5961fac92b42a52194b2e2215ad38381ae765eacc2ce7a90962748575497acb87b14908b73581a6429d146ad13a5192752cd6bd119288ef51ac59701)))
(k 7 12 0x121059aee32ff41c8c8b12a6422254611aa9242b1242c559c3c21ec53dd5a3dd5231c31c3ccf5891944480c3d7607492a58c6511a8aecad82c67688d45770f59cac358cb7b99e19680bdc65bfe3a1830133c242cb2cd76ff8c867aee0ed30b1314cf828b133e2216e59ca45894762c860e24e8cacc90a32cb1624ae0a152cb90b161eeb))))
(br 160
(br 137
(br 98
(k 7 10 0x28f27156f743c5f945579d624c64c061eb315e43dd2bd14757a1e948a5969472535322349938ad2acc125a93bac96a965ec718e879479385921e7918e895584fab444aaca569bbc2ba7d10796a449d2c8b314775abc83aaca53c89d3ddd321)
(k 7 10 0x2dcef2b42ce4e69848c856e9d0eb94896b1d215b8c9153759672917e6588f2fd67479390f49d2108955d1ca5ca5deb1052966c75b895aa6b3938bd1feb369c045f8bd4d852b1c205d2bd5b8b72f5a6f7))
(br 145
(k 7 12 0x95598f23bcb364c0495996778cb0bb69cac58bbc12a895289d408bb58acd9f1117604abf6032b56d664d44ad62fd13e4e95a58b14316569115a33d621e4e95e97d9618a58b2ddf0f05f878628c53f59eaf13b2f58a8099f0f59817aaf33e961d30f6284aa25fb2b1667497b351294d96626dd262c85764a414a9b5d966cf2f5a707)
(k 7 11 0x27e314b177a430f10121ec55690f41c87b3d621fe7ec75111223f64307020cd744b16a70f5d8bb24f012427ec1c112bb11264c05fa56c3c9930112639b2d8b0f59cac33cb3958326032b3fe3a15667cae220916299e5dc860ed30cf8881477eb2d621967962c860e32c2c596cf0adace5690b161eeb)))
(br 137
(k 7 11 0x484599122cd5221eb35b8892cddf3d0c72430f5b91d0b32f6473920e59c85a70117a32d52137232943fe5a895b82a646bd08952b1da6f717a31e5603a913474dd8f398e851bbc519d6b30a4ab56215b3944b1e5b0b12b8d8eb43e5e0695ec8c87a363ae5f059c87b9b477a44eb14d0ad2966f3985a760ab2b4a59cd6e5ec796854af46990f598c73bd0f52cee42c5)
(br 133
(br 149
(k 7 11 0x11e83abc49966c718e67b4c6395e31dfe67bdc5786d15a4d8b1419234aa457624d8e0b25341cc7698891129551458bf42f893184b12252ac759cfc5d9564a8c7778cf26ac52d6bb4191e254871627490e672022252a7b12a9da3d670f)
(k 7 10 0x26d8ea311ed31065195f1b08f0d228d529b5ec8c98a3a1471d63afc2bcb71fabb8da460e998a0c9ec8d7b0713b51c19301226b73f8e834962bd12a80a1e9fb3e46b313b4dc262955b97e43cc759cfe3a20c931125f982a38d89ea62b71622dd474d33e46ef))
(br 141
(k 7 11 0x5b9fa274fd2f552cb0c92dd367797e0faeb0fa8965cf44f50f548bd4856e1112a4fe35e1f3d9a82a5ae2a49365c3ea22241d49554cf46496225552cb0870899ea5552d72fdfabb24632cef98a423bc9db2c65923778c99acc61e224a924620ccb2ae8f217e84193732e72bd0af41849c3d972b0b175c860ac5043d5262aee5628d365f89721ea928d96f7)
(br 145
(k 7 12 0x16665af477976659662ccf24499301176659de32cb313f5893f59bbd9f111760b180d34bd33d661625ec0458b3c2749180adc5e833cfa2fcf562fd27aa92629e8a990b159607b80a7b3b15a6293d58b2ddf0f17a2430f65890af5a609387acc5eb4e0207957acc59b4d9e2029e9e48797a2cd9e9515267c857707)
(k 7 10 0x7b93190c3c1019bc75fe17680c860ed3242242cb196cf3161eeb20233dee0b3628bb33da7471a7018384ad44cf0a969bdc5987915ac969c063a2cc75b2c9f89fa6ca93f5febb1a634ddecf888cf1aea989ab1506bb0ad19eb11767baa50618aa92c488a9aad49b2c5d858aed017e864ced3562ace1f2b)))))))))
(br 146
(br 89
(br 78
(br 55
(k 6 7 0x87bac2c5772b44c8f92b88a0e34ceb89ca43be2649e562ddd61ec999d689112c169c142ee4695a0a839230e946a4e8ccae1ecf)
(br 62
(k 6 13 0x20a89163190bb7f83caee0e2accf8784d61e7fa0a89ce54993851c8c9ac3cff44e326305fac57628d9e9b051afe262ac97246a3246416670f65bbc448319e53e3bd1f27ccf5594ad3)
(k 7 13 0x699e51922483a1e9592b938bb7f92b8992b32cbb3995e0b258c3c8fbac43e7a58cad13b898c918d38f88087b5dc65fe13e8fb4e262676983cec8f9238885897f33838ef89ca48f93f34cef91a4e83895c6493ba61ecf)))
(br 93
(k 7 9 0x304fab10f25783eb25829515a2547d58c641f52a294438dead3c8a54487d07d9fa5b2358a6c4f95a47d0510f07192ff4a890bfc43c1d4ad304aa92ad3c81668aa5c44968afa592b0715e1e4a30591ea1e6a4ac3d928d)
(br 103
(k 5 7 0x48e02a169a8c9583e929204aa1f48d30cad42af)
(br 88
(k 6 10 0x41c2ac3e56c910f95825c932acae7e12eff44e5a23c464ab2b126cb3cb1c43ea21931396a8c25c734a833c3c3be26c728cfac1)
(k 7 11 0x28c25d3b3aca364b4c1f5de5b8ab69b0409b34ebaeb88a1e54d5d89b1c648a12268932489ca58e2268d22679578b760a4c04d9e65695648659e54603fd26a12a9372b638498529e46b64cad5e1467d192956084d9e464a3447d929511a5590e47e52a113d414aa182649f4adae8ad36a25a701)))))
(br 99
(k 7 11 0x4e55b1f192529febf083568ff4dcac4650228d12103433c9764cc88d0dee0fb0f58b2c192ad8fa0aeb14a234679ef1d5084dbdd5a2564fcf2ad82860848ce4792255af77f83dd4b8e8faa11fe8f864c7e96829eead80b4c51936558ab7598212d55a94c14992d294c1588b102dceda6ad16eab1363c856b4c9b2ad12a516e69b05ef13)
(br 119
(k 7 10 0x142bf1920913e8b2c994abc94a3e5f91f6091f4a4878b16bb0494afe36a313a5798220e932c4b730636ab101569012c5460b26bab44badc87946b10939994633d7e43ca4c1c51b3d627d4eb2c82a520f27d8083fd138f89580ab592202202a34ea8582d3)
(br 79
(k 7 13 0x5f8bf55c6c23f3f3dc83c6d3620e3263f335faec51887a367d5d891a6687a36519f5622c4bf4eb2c5d99e47d462ecc12767aeb236304e98f8bb4d996d30f70eb69a84759969d5b90133c8d8cf65a757e44ccb5889b17e65a748cac5772101d72949962af34d9207d35d3aad0e94661eb1658cf2acd3608d326a6993534cfa1631920ad374b2c298a512253748b12367b9a6913ea6d772b)
(k 7 12 0x1ae4063274adc35e36bf16e58b2c588ff41cf243cff8c84b99e9d74aec12ead658ad69867b2d5657867a1eb1274af1d2275514a5ae711d210f3fcc29d58c641855a64a342f99e57b4c4b95e2459e2bccf29a6d772b)))))
(br 153
(br 62
(br 89
(br 105
(k 7 12 0xcf13e9d11ec13244a85292a7fa1d7625d8a12f052ac52a1d12294a32559e4912e4e89d0bd8ca558218a9727c62a944fa0a679569d17667a54f25f1fe2748982a1627f233fc2053aef161479471f80852a1c3c9928f27c890a547a76273b08ea1dde1139ca1dfe103014493a4459ea1)
(br 96
(k 7 10 0x2750122219e024fd2b8ec2c2ae228791d43e033513f8097a2fd3b1921ea4850a1cb18091d49d19899544e9122b2a2c652a1ec64cae0244519a4bf42ad262fd3a4f52ec504ac3d1e2f52e51a2646616ef)
(br 78
(k 7 12 0x4a43f6ab191464ba04829192167eaeceb5888ca7c634a44fc145db3c3152eab3c97c3bd3e5598a31955575352969ea0a89d251224f494a442e6b195884fbac5fa8c9740cec859de18cf227b694484baac51a049a9e672163554d6330f077a8d9ea1)
(k 7 11 0x324439fa64b143591326b0f65880cd487bbe16a3232314ef898ef4d49ac661e12b1929b2b85b1c21c731bc8ccec9ac3d1a24d8abb0829facb58887b2d9e3248920a3cb152e196ef14ac519628c933191a18d8a79192589194a489509558e31444bf45895446a32629e57763082a24792b6c9629053fd0f2cea4919779962352b0b6390b46455162891624ab244690113e5f43cc225d924a9e5773f))))
(br 99
(k 7 10 0x4143163eff0b19fc3ceb0ad8281ad7aa120a8c87b8eab4ab80b4c34d5a0a5a4a4c52982a35f8466c660a8ddf0b1461a75d5589da8cd30798098a44aad4a1dea32ba2958a5faad82294ab15649a846295623da6ad75c4c2255a3de0a2ac4492e51ab4b1858ab15aeb898ab146bd0ab28d12ad2c61ecb)
(br 119
(k 6 9 0x35d821ec4ec6c5299e60c2d7ea31055691d12333d0649ac53a11d41512ad10b67af467ac546cb1460a132e02a30f29f5e889c751918a65c155ad3)
(br 94
(k 7 10 0x4b87f60aac2b49f4bb2c8999e102cf5f844d0f3c9fc1fcda67c2d96a3095c054223e47e569720e899967f23d5619e8323ccb518911e53ed31464d5626290112f070f274a0d5a1e44aac485a8c4d6366990f3ca7d96bb)
(k 7 10 0x51afc35c5f47cff20ebf4e9193f562bb067b2d625589d25c698d383b3c41d1b43e6a7eb5c8799ecb5dcac648d362889a8d7e274d32fc43d274e83cc15a6ad1fa1fcfd4e946b1658449930718a8c91b3fc3252b079aafc7e98a699291e4b19091b2529d99f0713d9d99f0f9ab2d769f)))))
(br 55
(br 89
(br 135
(k 7 11 0xb128c1e58a58b1c3caec51962c12628eaa42c460b14609ae56404ef12e54b144a9dec18590128d76870c1276562751a29b2b858973049d628cb77885b14bb256cb54c146394656c95a553acf0f2588b151879465822b67b2a63a479a0a6b2b4e87923576bd)
(br 80
(k 6 8 0x202a30cf275467b13a25441cc7014b98f2b12e4041a53aef5188d1133bd131d112ad63c2c415822757aeb)
(br 47
(k 7 11 0x16b27cf69d12a828b1315522f53aeb182314f22b552152408fc75a3c899d24e51182893a7f05b594f859ed3ad310b3c8b15481e4a985a1ccf52854ac4cf4ab1c274b123f01959d631596404254f2ad85a5c21d521ed3a1625ea5cf2bb)
(br 36
(k 6 10 0x65b1cbb090a14655895a2c458b5c8744a5c4695a21c8121562a322644cb1176a3948499125d9b45da34ad828892ed0ea9029a330b2ed0e2570b1fa85aed9ea5)
(k 7 10 0x6ba14c91965d88d94aa44b9a64e895a757a67a04415119392b11254aec82c45fe4ae0e2ec255a65db3c8c85192a6980af41e4892a577058f9194ac304a941d250116256952cb15215a878c88e95a64aa652ef1524760a5b51d2b4c99491d67a561751)))))
(br 93
(k 6 10 0x62962cb122bf052c2d7e21ead65b1c82889749213a4226b7056283fd0f21e56890a590a0dae224eb0e98593587d3488a17290eb469130565aa423e87a329d41891122835690146c4687948c3d96bd)
(br 101
(k 7 12 0x89b1522244f721ecf51af45e862bad8e2c6ef51ac44b83ca5c91aa6a35e84158a6ba5ca377889af52912e5f22628e168763ab41af114b8b14f9461ee748ef519630b0eb131ee4fcef8ea6b0fa68a347489a168d08f28d62fd1ee4f91349946ad94839a2675a4c49ab4b10da56b160a13e47ac444d3e21f3d47b157aa9)
(k 7 10 0x2c5de414b12951e2957ec71826790b047a5e9362c4d8eeb0478a12b5df0b6385e9df1b1226094a11da7b3c67a448ea95df0b5fa8c479122958207b34c049f5e86393ea510b4ad1e23d2b20aef4b9134faa58a3bcc9256778a589a16c706bb38972faf55ad3))))
(br 89
(br 119
(k 7 12 0xa31fe80a1e8990f21e966b0e62d8671cd82314409928f41c8ca0eb14b98e3fc1a51e43c0447c4da73b21e60946639070be232a143c046289f4ec4da67b05352e51c8e0225e0e31ca32c48c8aca063a9d87b2c2f449902648795ecf4872c52e33cbd17e679394a57a692945297a60a1d464a421d4a4ac758f0b)
(br 137
(k 5 11 0xc534c8c8c6629114fa525e94d18a9f23262a1d8223c4ea7da63fd8f2b18e315194e84fa75a721)
(br 128
(k 7 12 0x5ea5c6093b0f13a9f11f6391e27431cd3aca867a792321ccc613ebb11e4fb4e769497a9510f06334eb31f535299a97aa323e4a616bf18e46469509124ad1f4759228440a94c53c8cb18ac7112bb9f89a9ecff0c9449424acacbd609073fda68718e4ec5f4e84e97da621d291595763f3b3c89728cc70f643b4d4321)
(k 7 10 0x20eeb119878c78ec2c1e54643e861d2448f33583aec638795da34858cf21e0ed313d3a5fe0c6950f65f4a45d9a6cf888639eca387d6c4a48733e2212e4e97c2549d95a3c2557651b3e1612a8718a7ea7ccf838a6a8233e232b0fd4652a0f69d17a977491958cfe1ecb))))
(br 94
(k 7 10 0x89b1c4048fa0c94c1c94901acbbd4212a50bbc46d1350a0d3ed30794b82472948964274d6794fb2c1fd621069d628971d28356843874b3d069d1fa438953fac42c8f29f65aec50a2619e63a8467ba506304cf2b46990b67a85de1de971d2419decf65885b3d7ea3)
(br 99
(k 6 10 0xeb23ad3216899dea306092252c2d4665afc28e1675996b118a2c4a55f996bb0ef8587b0f65f21689a95a6544bf20d762269f0819ca5291658cb42c65a570523218da64fc4dd6ad)
(k 7 11 0x25649bacd328cc103f4cf47cad62cb196bf0933c869a6b077494a1fc5e652fd465621d2b11292f99e9314a58a5c4648e319a6528fd58a1e56bb17e33dd62b5a60d74e9a6ad1197584ed3b1990ac59613d64c1c8091f4a89590afc414b24a962244b190b2d769f06bb044a6362849129616bf51889a7c80a8c64ab5a61a64b946ad2528c91951ac596ef))))))
(br 62
(br 167
(br 89
(br 133
(k 7 11 0x30576951769712e3155e515a625c955d9244fd2e274955d9312af3b699b418a873252e579394ad1d325a62c458a5576fd1394195a2c4955d9274c53b4a592eb0bd30452cd39aa7434c9d41a867211258d24ef5689d99e9d224ef8e87927431b0576a318a1e5462544a9e576192464f2c557858a0c51bbc58a558223a9ad643ca0a51ce44ac653b0f)
(br 93
(k 6 8 0x25490c8c7e86375a47111064a8952c52195a46ff0fd8fa460927990c1c3c962234fd4652a1923ccf59631495c66b70f)
(k 7 11 0xa344c90a1e519fa7587b2ada6146759facb94a7451c95b061e49d29232c17591f1de8cc4c8ca5665c3d8e43d130fd3be1f2349d291fb1f51ac4243234b92b5792b638ff41d056990541dd6274af2321e642d315e47bac47b1e263ac9ab2c8989d659ac4e9567589727597471d689c7c5793d4e8448f3054bd6e1ec515e0a5bbe23235198e14b2263f0541da6cf)))
(br 105
(k 7 10 0x2bcbb0ad6599e47c90c4d8a404cb5da7c6498222635abcab629193159eef19e11d55cae0215a55c75ee28c1ee02ad14380aae3e1830115a55bdc5794a29556c589b1c216a321689a84ad7b851a0ea1678f732d7614655b2cad12e3dd461471f44e728ca86021193ca5c4b90b44d22af20e4792eab27d8abd)
(br 93
(k 7 10 0x2c44a60e87bac4e96257c8cbe90b217438e90f16265c2eba2c4af7ecac758cb95874a42c51fa43d459ab2e469f21683898a3a94c2c51c655a25c9f2427ba458a41c589ee25cf30f16251c2d96bd12b7f8fd4063e12a5320c51b2e1ec7)
(br 101
(k 6 11 0x49cfd58a7c24e7ebad3e5697e43d569d0ab5e8314f2bd216ef56a5c21e89b14f755887a27013dd5a3ad62c70c721eef1fa5ebad621dead18e77ac4bd808bd0bd91bbd9e2c63caf61610b67af5eea3)
(k 7 11 0xf660af4304d6c73bc0c6cf5f85e982cf2fddf0b057a0c7315e3152e51cd57a0f22f4c5249223161eaf21ea37789f1463042cb155eef146bd1ee284c56090122439b154ac789aac24e7ea32cf4f8cf15644c89a0d5ec55e8588ab62c4d8eeb)))))
(br 137
(br 119
(k 6 9 0x5995689639a660c7c252b363891a6d5e47d2951ac45789363844b1c6094aaf558af294ab19244a7da6c5)
(k 7 10 0x2ac62abc122c54fb4c7597e156af34d8b21182182f7518eb49c7ba6c204914d9d6c55789cc04488f2c569af48f8af808c1274aa202af4d844c3ceb3042da42758ad9e4c987abd8a1930124e11f4795a42c569acc589ee26e02948a59091f4a459c064e08959c05a62c4790af2c8f2eb304a52258ac7))
(br 105
(k 6 10 0x5e993010e9958598f2c53de430525633d6612b7ea7ac577c4495856bbcb32f6463a45ea7abb90c1c2cd3a62828d3ab32b6022ccff13b51c067220aef448bb31dd218ead27a4aacd931f)
(br 117
(k 5 8 0x11f2cc275970523e14959aecc513a1e562cb90c1c5e8c55983caec59a749e8feb109d59b15970f)
(br 101
(k 7 12 0x5dcad270975994695c3c2f4b1518fd5dc8c315661630f63890b15355dcfc88890aee0e222bb9182c4bd9ec8c2b4b1778ab2c58e2429aac44bb15665ed0c25c4baad8a588ab2c52667935315772b879e458867c8d0f5d8ff1772b0fd589355dc8d3e41c628bb7ec8c88a0b270791568931882a24499e58b0f59a742acb18798e41451c3d7af7)
(br 145
(k 7 9 0x2559f0f09d2561ec117a1e58a972021e52143d8a0b6255367967abc7797a94a3e80852cf2ef4050f67a8c878af43e4243e6a7e88f9354860ec50ce83a6d3e09583a029b0f290b1419d626092afd5991f2c462c3c4a92e579366289b9ac1d7abb)
(k 7 13 0xd71af35242414a1c063e256224860e9b18e889079095b0f264c045ea0e1ec509f83a1efd082a42c59f95e26cc5082b167ea59b54516262c85764064e18aff09b3163f01638bb405077e862d6c44992192af31858b25fa1e4c962c061eb3)))))))
(br 137
(k 7 12 0xd310f62abc13675a756e588d362c84ef091ac491a04915785b9de7b518af26ca327241c90a5677c8e529118a7969858a6c2455e2bd36c575af4588ad922d356862b4d4a15e52b15d6c704d9e52d588568b796ac452b158e0bd93c0424cf22f502c5578ad2542f50215a9b3cb14296b64aa25a6204c516ea305b28e9290a57271d2484f244b4c7496e4ad8b0f087b14f244bad3ab3)
(br 117
(k 6 9 0xbb16e2430741562d70fd58b2cc712e1e53a41d360f30f65af416216262b2cf32147e0e05d2f5624e98cb720a90b161eb3)
(br 105
(k 7 10 0x1110b32b54b77c9c18a9190c1c5d85694624536bd136ef13a4a9461e4894dace971f13e18aad779290bb5292acf5991f1249ca048095a4a5222b4f3075ec8c3c9928f85e891569671f82859b3e2212e254bd4dab4204795eabc62a0212a9b8f88967ace0f2b)
(br 101
(k 6 8 0x90bdc1667990c3c18b0f569662b459ac58e4445895a48c3d772b166568911e57a202bd2c5462c4b307948af57723)
(k 7 10 0x51a1f5b0894b8951e55e0f30151a6c33e1e608b133c3cc054620e87b3c87b143cc055f4b0c560880bf480b148fa03274b849d9e62c8480bf55e3158e1930119e2bc9d8098c2f4c980bf43a5060d6829e602c587cac47d1128641c3d8a0da7ea24bd4d92147c314f231443bf5130f5992b1629b12215f0f568914daf44450143cf2404fd18b0f44ace46bb))))))))))))
(br 107
(br 129
(br 93
(br 128
(br 142
(k 5 8 0x8c97e9d2548ca044d8712dc37a6d3a26d2a7909d5a88b4a94619ca35fa249d8bf1be669fa4699)
(br 139
(k 6 8 0x1252422fd33b59bc5452a58848c869b2304ec85221f49d58cd492962524589b49513ba693b7ec8444cd4d6a50a34d89b28c4dd74fa468bf26c3dadb19243354e84894f52c85fa81)
(k 7 10 0xb799dcc498955ba6b070b79dcf45b84aade529a80fab19a8b12556f2983c942c4b7294274b227b254d87d58a06762fcb153c5653b339ac649994f13b339a8ac89d9aacc4e9334d16acf045d3e9a53dfaa59dc84564e93e96a4fcb5948519f59e33c950fa2db292653ab13a64a43c26cdb4f1d243d4653e427d23299a689d1624e9bc51867a8d624e9f44e936b52667b23)))
(br 146
(br 116
(k 6 9 0x59d0c368fb192469b1224cad44092a12a2fd373f1324ad44da06f36a6c4095566b1102378a685559bfd238c8b324c59bfc37c8d365ba74589194e94d13238a76a2a5)
(br 76
(k 6 8 0x2352a38d445692a10ead2c8498debf38d0c1fea1ace7a1c4598daff0ff4ac8ea29b1fe2c47fcf4b22c44994a7fafcda23abf0fa4dcf5023fe4319)
(br 148
(k 6 9 0x2dcdaad0e22c96d9196e9d1265b85926e46951461c53a48d354ab0441d6e44456ade0a4d57e9112313a5fcd4fa48cb7568488fb351513f937232dd2ab1)
(br 140
(k 6 9 0xa32c8daad242a50fa37a745194a4eb044754a2463783d4dcf55a13599afd2111d3a90e67cf53a810a69b54a2fc36902a55687fa744ecccfab1)
(k 7 10 0x3eab4b50fa9d12ac1059a6cfab113a5898a9117e116bf4e93d2744dac4fa16e9d4a93d4146091752afd8a6920a588c1274b1998c1136b19e84d93d2ca04378a53f8b2b15692118252afd0562ce42b56e08d3ed7e7a22e91ab6a2242ff48c5fc5c75c158a1633d27a22ea51031da8ab49da2e82b167279)))))
(br 116
(k 7 12 0x4096a44cf5371b20e91cb45aa6a918ad12a9eade1f2912a2dd5a27aa929426d02549514b666ad3782acf4a52661e4892a94a4a522ad45895a473d253434d4fa1f4ad08954cf56b1129a09b50d6683a469996899d349b266a92dd3a26491aa67b2124613d4c91737a792d14a22d5a4edb66719)
(br 140
(br 153
(k 6 10 0x56a8c9d162a51594e888a0ebf5694a8b0896797e55e9e6f28a9e85fb05fa7d1d64467a9691748e8b3714a4e8ad11637a767a518ad1264d5029d2957e1b49d17ead1824e9f5636d)
(k 7 11 0xb24f50254a0c4e982589231ecee182a31463da75022c41ed3b2128e8e21f3d13abf15252c85160ff548348fa52cec9ec8e428306fa38599121bcf6ff9ecdd334f032a95063884c94a1bd5a40afc3292d4dd5ab1a88b12b53528a51c8e5317))
(br 131
(k 7 11 0x132831062d692691f44e8a94585bca56b6d25a9a9414a5357e93526b171228bca51113a4a5fb21459354a4fa0f24491b548a934a2c306923ca527d246999ea544ca468b8bf123a49533d8882ed14b1222bf054ad6db3d94ab424c49a2d7e445212672945d2ac5)
(k 7 11 0x16a4c8ff2db0f4ebf421d6a8d1325aa6c3795b8eaa44e962948528f71126b1b458589823c9f4234fd6091b549128b1fa4d91291a667a951115f9050b22652b3d469291ff3d4d8888af1be3b3d54ab4908bf4850f2434f4589e97f1148666c5))))))
(br 103
(br 89
(br 84
(k 5 7 0x11d45cac12a8b83a57491163bd1211d445de8b4acf49585199490cad1719)
(br 90
(k 6 9 0x1476d116ef12b389dea105f8fb494e8939de8b5094314a40c9cef4cc941ee7e132519ec3f5326b578939dea10bf4f64e7793d7ea6494a4e8ea251701)
(k 7 11 0x254809e43d92b41d1913d2ec3d2145a844044edfa6b9e87146480bf642234fd4aa6450844c5c4ed274cbf60206d5885d5083e9ad322849946cec2851a8b8c899132439e44c899ad923a599cb5919226668b77a8c949de4847ec1cefa4846cac47512ef9e88ba76919a4484a350ce438ca42fce29992809e7d51a2c308fa24a611f4b628d160faa312538c84f73b121388812c52192cae329d)))
(br 95
(k 6 7 0x1254653b3b0b69593a932ba2453a41c9ac948ea6a265fb015aa2c284993f84d5fb1749e0209d40cec92c6e32a3)
(br 90
(k 7 11 0x2421c60a83a8490c042866a415032513d4164aeb12941521a4a0e415de49c46dde899e90520a7d20a4d67aa19282663a871432180a2c8da3a46d42182525033d5849a8fe77a864a0fa44b043e94244a2e02a3)
(br 88
(k 5 8 0x18a2be322bc97275d68327a1de7d9287d808359d71726450c943584ecf5d68d9f632a3)
(k 7 11 0x1e495959d6932563f53d3c92b4aa2c8b89127a8125694a564a4944149592a432b03dced1b90c644ad2a4ae430745abc45892c1c6292b2b4652608950499256569311d9e9294753d43896cad3d4752a8b5487d2541427b9ea0e8b1074abf44a9052564a8cbad5e5244a9113ecf4508a15851a0fb1b77c9448d35929358b844bf63b010898e832a0d4a102f32b22767a5927aba93b353ec6546c1)))))
(br 98
(br 69
(br 95
(k 5 6 0x2dc40899c4d6e890b724e5224d5f070937ea66c1)
(k 7 12 0x794143c92aa908944d0556852a0f2154a7c4e856ca6262433b0eb4853b292e8f241c9b252894a83ae4a9182adc82907948913f63641441cdf29898eb295079090520b114645292b0f33b3da0f21a78949e49ea264a9241e4f67f2b6a590795c3c4de7a89a0aeb48425529959368395a91929055355b15a8ca26eb0fac109cc04ca56a32a512a4a62690c1e2eaf))
(br 77
(k 7 9 0x4092aaf0af88d6c4855f0115a07f56cdeb14b840ab44155a41d7e6f4e87908175cac20a7d409ec2c5013e9214f87d4aa455f250bf4e8b112b075489548441522409ec4864a236021ad2b070de46bad5f17)
(k 7 9 0xc12a44951952afc4963628a9ec95053dabc2745bc7f4e9ee4a22f1949490a2e1e73d929ed5eeb09735888b057e17e9d14ac13e858a5c2957e9d0a54f81f5625296d7ec11d61229f204f64d51154448cf33d1d627c592568b2995abe4a93)))
(br 128
(br 96
(br 69
(k 7 10 0x4f41ad6b2944c7ea6b1712e7790735c9421cbf4e8d61269aa8cfa1e46d4d54b190e25b89d294d62dd120f25197e931355f946890a34edfa2fe4e6b1c8570b79d875b5d1c18e76939ac9e2249325c518957ed1cf71d)
(k 7 11 0x12e4f89f4e962b307dad89f43e6653c8fa3a8c234b111a95162970b2589129f5988d3bc4693e5f91787ced4643d254996c11d92a7caf498932348ea644c89f266764f23a4951da5877a5c8724a4c96a9f9dd5d664a43ecd5134943ec644cd3b7e8c931c75466b15e27a4ac952622e27efd8ea4b4b44c5a82c9ac9592cf5662944492b1d1663eabc3692a24e6b0f24627b234c94b92bbd467b))
(br 95
(k 7 10 0xa53fa8c0b39d9846f4e96a5b0af4983691d484adc5dfaa55183f532af2d48b8fda5a4e154719da75666b0af2764a28c93a762e14aa34c844acc9f8894e9b56a9b0a329b134645a9471d44933474277335ba7424f6b1933b4c9ac5ba4d66264fd26a1567a484a9ca5fab52969f96d5666616f332d6762dd214948ba773548a760e8b)
(br 91
(k 6 8 0x294c2a30748de9d929ec4849128c90a764a9b123474919621653b214dad42254a25274c1ca523a895a852ced1926c8992a4a5d3072268ea253a8b)
(k 7 11 0x28c2827f1bc41cfe37c953a9b23a928b19d8894593643d46b30ef0e928e6a8ea256627e4e9173548c1dc594ec949a9471d0ea1fd161653b214dad41fb074e925469161d2909ec294a68b3e88ea147d235075988396717146589d3254745a8657e891c9cfa4ec8536af))))
(br 88
(br 158
(k 6 8 0x4e96b0707d2dacc4d9d616ceb9989b28c59a764a3ac749129b5aadc759124a89328d2714675c644a52356c3bab71b51bbcfac1)
(k 7 12 0x4b445d3a3e96a0b799cb42bdd659937170b394992609f52a2668bcb4369365992e51ca55b491179aa0a2dc5f96f3396856912a32cc8b96a9b0da26e0e59afc9996ab794ba451d323ae2e275451062ce562ddd72d99c641b4973052625c3eb05460fac11de5ba75661076494641d6a7d2b43b90725d2a59a745a89d5f9b5362fc49d7e5b92e1f582930b74e87d60acc2cd6e1de7d60a8e6725))
(br 78
(br 153
(k 7 10 0x146ad2324492a2248c8ef3393f1315295598a14949e912ef2771951b0428cb32d913081509127313e37acdd61c494a548c9134651d9e9d2892521132974913489138eab516b7056a4c49acca32d852a0e93232a311923a9ac96d6499199daccd627a898c18cdac8f232a307192a324dd2708933d7e26b726a7e93b8c9295bc1d16bf)
(br 90
(k 6 8 0xdf1345adc4d8f644d6ea1192089246268b5bab41c4bf9a9922fc4d8f6a109145ab56f250a326d921dc8915a839128b24692a6d6ee9)
(k 7 10 0x3a41d27f43d261d27f4d946ad08b44850cf51920b252556624aef46546c104fc966a20e7f26d9244d2b26c569d341038acc6dab907489472549afc1dd4615a913d9262b4e90f64d87941450cf64da55d7253789ea2448ab487a26e90914a8915690f74d041c63a3485f9c475a0e95226ad48c9516b7)))
(k 7 10 0x3692a46ba4a91133e8839f48d74abc36a5621d13549253a55e49546ad05692aaf1d656a464a1528921e7795e9520a2bd2a74a96ad45adc2b43f47d4c95ab357afc4ae3a3e8952268b0bf599463f55e7da4845a845b9fa9526a7e9f45196e5487e9f52b419e85fcae321467d17e8e8a33d91675a843e8b78ea564ac1)))))))
(br 89
(br 93
(br 145
(br 135
(k 6 9 0x8ea4a954844753ae91624e838ca52a1824ec053d44cd4274c19a93d40494933253c860cd54649529183354aa34264731e4ad0de899e8af30662264a71bdd2a9)
(k 7 11 0x2667a58d149e8994bccc92d2c0f24cc969652c4ca53454a89990abc9887d3b4969db3126690cf52a48632265d2132952c64acf22a2666626e9655d215789915e8d15e9b0992d6a22d66b630998c8af4dd5d9e2d4890b13a53d44cd48d24a1b5325aa6c1f563199fc04909195186f2d5d24647b2541e52a26c4a947354650246562979d84f63aa90b19f93d90c6532ff))
(br 149
(br 135
(k 7 11 0xed2b29ec453524d3b09529e7a255da28b194d64b53044c1498a32875384f5823c98c319cd2a3b438db54592d0c2b50e2528b0e7414cc94bb52a4d64b0715aad9213a4e20e938a74990f22667a82a364a26490c6482a254e1da710999ebf4608f28d4a9ec4b8ee2c47913254a2cde22e76264c62b27fa6a9d0be379fe993d81e4fa7717c2a4f26f3fd26cb)
(br 127
(k 6 7 0x13d7ec84a88fd9ec44539453f6a2485db1913222c712552583ccc4f5369089b8e88d23a9eaa49ea3b5188858d4458bb6333f)
(k 7 11 0x99294e24aafc4f5128c9174ac7c8a8b5132958f8cf0b59dc7d1a1024c549449331f7ec142a479569d21055ac7c96b3c4d94abf448bf23e5797ead16ae93891122eaf16d88afc99845cce2290b3c19e2e0ba39d24fa19c734cc7d2a0b52650f1f12a54b3d961321e431a56a29aabc26536bf0e24cb3e4b07)))
(br 117
(k 7 11 0x20aaf029d2b114a45acee922a49990a2f1f0ee4842a5db1913325438970cb8c9fa54a1c908975889a94b3b438fc5291a294529f4b5439324f8f87d1c43ea0c90a2e952972557c1c2348faa67a23490a2ea915229d824acd66252c38d4d350f24cd0e4a49490a6aed0a3538a294aa392d4c41a2e76cee330f)
(br 153
(br 131
(k 7 12 0x609fa5491a9513b33d0246a74224793a59ea50bf8ba429906712a7495d9e8b1214d59e1193c91d7e93095469324863e588953a4b19aa5c4f48fd651723e7fd251a3b47688d52a933b15a1f6931117f178c85aa2e891174ab04997e897182952966a222679c47696a1e4679c517491324b5da45a555287)
(k 7 9 0x27a8908960c4490c64485faa0a3a46489146bf9ac0448452afe324648ca1ca71bc51afe03172b24f5d28e89d3066a232878b91918335518931273565c3c4d492c4454a929ac54549fb21ab8a9262fd24a74cd546ff))
(k 6 8 0x40456a430526292a3a1e4aca764219e9d9ac3c5851980840ad5fa4644392f1f12a548a99ab3e0e08b8ca74486329912a06590c6532877f8a946454a33211162a4a35acd61f3b)))))
(br 117
(br 135
(k 7 12 0x8ba6b314f49ea7e16b3d9ac7c4956e23292ade524651d4a5414944aa4b358fa7404aca516a96596e1133d2b6823051523252d6e9aca64a9315a26a7d9ea32b11310df3d5481f66b3d8c8408cc4b12954a4d9623223a4e9cc6f44cf446913295ba9c234a99e89aa364a14f194956eed)
(k 7 13 0x8a899c644653b15939198b9192d453aa476a3a948409523ccf52188a84c92969e93a498954f42850e40a8d4ec18fbf48a92593a2e49cb789c142a56227445d2aed0a18b8cb8cac4de24ced126495da58b24b511958b0456a4a4ce3224b3f5ba753e0952272594a4c89bb55e12b3d12a56ac52124a9ead449962a90fd2367a90844a1d6a07e9727d3a1626f54b2c968832567a4e8a14f4954952658b063f07))
(br 135
(br 101
(br 78
(br 142
(k 5 10 0x1dead02466ba7a2444ccddf3d133250b79e82667aa9266b79f849ccddee922624d3f4d66719)
(k 7 12 0x2665bca422d6f3b1d23a67a92c8c4ca2648c2cca5d2099a2e333b24b230ef918a75bca44a52a51cd4d36d0e98aa32949165a86b1ed4e4643a4ad2fcf5324f4b5102a7208749431173b8c8a12567b4f05bc1e0222e7b5d07322e7a455d226b3d8093b4d6333334d6490a6a48480cd4e224c817e840a2492ab44493b4092691cf5de7d))
(k 7 12 0x91a648f8ef236baa093211a4c9573d3a6668913341542568909541f4999567aef4ca4c4a93246a9c33c8d2c66a2243eac5dea306f999294cc9903cccd1394a2d2626562264958819da2d9e1fa73232284899e91d7495495a2d4ea911a4c864cf49a993310da46ba44ed23778a39ac044152e19d471f44840a5c9aa7e892343da2d4e19c175424c9528b28d9eb5))
(br 149
(k 7 12 0x116a714ea92b6388ed4a8b19289553a5c2b47d9494eaf0e28992a10f6d44c94a543e92b410fb254982a67a92a3313252954e8378fa9509d24cfb255893d1625b55c8c9057e8bca82fd9e9ed4ec124a24ae94692524ae9389258c9251c4469254c4e28b5a94b4f55b2544aaac449d25396c4aa2d520f2a14644c8a12ec942364ae90d645a555ecf)
(br 137
(k 6 9 0xa7518a9459294ec7694eab2768b4eadc5395214ea945894a7aa7495334e889252ad11629d5f3d6482c491a9d2b3d2771907d0ce9910eb529c8b9ea2582ef)
(k 7 11 0x2756e2524ccf546304af28cf6ef08d274d64cc6b11a44a9ca22dc35a24274d68d1825495e931314966a224a7275de7b948b0c043594f258b86b4c874a4a9d14e9891729dd2a915e6b67d2c25c4d602a39984ba543b877cf52eb10ed4aa02a38f84aa6280cd42c49d9e93d80bbcd61d27728d9f3b))))
(br 87
(k 7 11 0x11520acf090a64b567c0480c5c22ca2c9490d0d4b499254859f070ed1454aa4215290a544cc9696cf83893ad4790b6950ef9ea32132cf4da8c269da26cfa136ed67c860323125839fa1e7258a849c1cfd4e9055383a4e2253454852a4844cd2e4b0724245d2713b2150893a856b0567cac8287d264a2a428b496524e93d539197688d141a497f2722e90c660313)
(br 81
(k 7 12 0x1010b5a89424f5199d88d3f4ef82846a6a77a24999db1980c7c10f159dbfc4150127c8ca0a26444ad41b5368ca2e02cf9385fc062ef305ba74c12325ba971f0b1274996592709f1ac7b44d2d82ef2ae1f64e2b85a92a4cc9ccecf809013b41ad6f337fc8c2928929d1a548a73b56e11292c9d192dd3e2dc1ac44a2d6f337f88b93a4cddb1909d4588976add7e4f519105358f645a245393345adddf13)
(br 75
(br 101
(k 7 10 0x464988ed9dc84a19e73d8fbf49087496e470123e9d8a979c1c46446677214f63e3bc8c91990c7e023f49d26a7e91a25a94a752b591358c9197e91f1bd533d0a9498fd2a53b2183ccc127210f38acf5fa2431f13a49bbe0a2849e9d2a08e992a744cc6d77892a7642991d22adde8fad60327)
(k 6 11 0x9d838958090158cec22e7ef3071255258388cac5fe2352782893c14254a78fcf5fb2b016d12359633b26e024d60e0539634399bfc2c67e38896bb52a92c1e5608b2d67e26e3f0124a5ac1de6c9))
(k 7 11 0x11f7e96280b0432e0a27c991964d95650a2602132cb67ad422ea19585bc4c8f9decb8091328e8aa3f2b82a7467a0e232cb3b45f9270795822afd4997c5a952cf798f32563be262745f1bde71513a2fe261bde70113a6589ec049296b0579b3e4e2771945c264937784eadd7f010909456eff0de7f8932d445e327e96e9d5f9192fc953a4b50e20899ea3279659114852aa967c1e668b)))))))
(br 119
(br 101
(br 90
(k 7 11 0x9ea8cff13f9ec4451bf428e63051fe1d33328c264e951c8e1e82a742267a51849646a3878a382ac446c74aad1222444bfd461d34d08744bf6665244eba42c4a312e51ba61f4d91c541471b44844c9d2b82b3c0e70f21e8fa5c4093aa3a188f22c439024c8409045323a8964a5c439324551d44a8e6626c3a4ea1ad324fd9e972c64e99e4ca8e4701)
(k 7 13 0x46d330899993356a2c919051f499498954155a24d5648c49ccc226668b5bc3c9290f4489510f49c155a97087c7c8eccd124943ec8c1b527338a887a367d07d13b0f99c54524fa15b53cfb0f9487d14f80a7a9292553cef0fa684ec0492a7b0f4cc8c1633ec8e02cf58a8c4cd1b458b11468b265fe2248f25c4f512478c54bccc9318a23b6b4ee662533349a2c58a661ea9))
(br 85
(k 6 9 0x12e4c5471f12e5049d44952c50a344851ad4a75b88b13d2e8e67912e890cf45aa58afd112578538a5a2d132911239c7c25289a5c561e224948a554c3c9eabd8b13)
(br 81
(br 141
(k 7 12 0xa12c45094d2c4a18ca9c45898a7a754a48c839aa6620e6a99ed354e1417ea9b312628ecf56a8904552950a4a9d2c4ee48d3509953a567a132a714e4ea8421d292653a588ff22d4e7d8c89aa2294bf51913a5a888a526916388a6a505027d7ecf425b1f455fe4bc2de7b414d5297ecc512c10fa1173d4a83a86945cf49acc5121029a9119ea256acf)
(k 7 9 0x2545aa244a90544d2c23244a754e7b1337492a52c8aa3a9493aa6ccd128b0ee4a87d29c9d508590b64ea567a22e324f44156a53cc44c96a3e9ac4c93d2754e3e9eca6ab6a594d5253d3493d3ea2d12c1))
(k 0 0 0x0))))
(br 84
(br 131
(br 93
(br 139
(k 6 9 0x98a24c52b44ce5e90888ccd0e71099a464f0ee46996328315a14a88a0c9aa22731072310695bb69248e6295)
(br 118
(k 6 8 0x26a870be44496a232b4d4e2c52961c44997d1512627b6d43c4656ad0498e72b94895ca4a19064f4e7358d92927b330d2489264bc5f43ce72b8892d4d64695)
(k 7 11 0x26b1b19e87cac2443fe7afd9589346e436316e2550e20c90a224f48d9aa54c610e5905d74cd44f52b213f8ab1d256c442550e2548955cf4be1d2890719a8cb90a559f330749c44cdd283162cb8c87ea5a2629348e7a952b65620ccb3a43fd239ea56429913d7495ab5)))
(br 101
(k 7 10 0x2de364ba547592ec521ead0c54b95312987cad2653d3e67ccc4a95a9911267962b51d699889c3c4accd5a15b2913c5ba553a26644d12b71264bde689ab62a67849c3c9f21ecf13e1e5273f19e4acd44cd9e33cc622675a67291594c666cf49c858a8b)
(k 7 12 0x16d5e18a67abd3615f1515ecf22a4aa26c545bcc4a8255db1b5b84f64233dfa2429e97ccf999e646d211270f21e4793f3389a2c1554ace695acada21f2b89bb58aab1132c445cf458abd82162b513a44d125692a8b12a9496d8c8892566aed5b89b08723c7755c5c56e5e4ce7a9089eca5214a93d89a2c1e487156399269544e528cbb58aeb)))
(br 135
(br 101
(br 149
(k 6 10 0x2663e226667309eac56a99a3c4e98a14d9e972665d99e8b27a4e84e91b29454378e645cf6261cc634a9194f562a7252678fd2b6821554e2b53d4c8970e948a249497c3785d62b3d1693)
(k 7 10 0x99a4658cc73d01dd12a35a94e19e9528d173114e45c645353d2a93d264f24645a86348d4f3d8d8a74e84ee7b312369dc644ee2b1345c846295a284892643192658646a79e83167b210cf24d1624c6353a56620979193b98c548aa668fc74176b50c6a7a1a6625c9929e473d7483c9d3331767f92699031d0c5bccdd258a9e333f))
(br 93
(k 7 12 0x29d124acf429e7b3f18b2108350d0e116a1c752a16a45a2418d46a714e959a8ad236a1a552f8b88b23645a56433127a445238a829e474b47e3a90ba4998e23b450ddaeb14674ccd064fd3528651bac222e99f8c128e6b3353c6424c439273d5688b0ad2265e93ad8793a4126ad43db4e2123399269903cd74ad49bb41dc5f498e6112638da2d2a2549eaa64c515224c131a1d4f2b)
(k 7 11 0x8b13d589da2dcc1538989d28ca9c9567c6c22d122559e2668c93395a2cb6a3295bb58a3b476b1626ab18a10649a9e7e32453b1642252730a79e95a0e3413b44a6aea762a4e5614e126a762ca40a74aade7a4f58b21898891132556e60a4c8ea7a2533f5ba9c28d6acf097a4d134588324d3d2b54ec59889918a67c5c44d6e62bb49e98a90a264f4ed5884d516b70dac151a9e32eb)))
(br 127
(br 93
(k 7 11 0x1133d315211219e93d113338889fccc9ec8e3ae926627f338e8a6cd44d84a97e7b218dcc41d24c64251a9c9fbb6364fc90a64316429fbb6471908b29cb53047e96a898d88923288b048c89ec6e6229d835339888844c45166714e2b4a71829510e74a24c71b998a79183a667111db2f044d04de4cb2d272b)
(k 6 10 0x9d916224b10898cbb498a326491960a9e36a30b147d155188b26444962b50e93191618a9ecc51527b3f3986351a9e36cb))
(br 126
(br 140
(k 6 10 0x3b4c51265396e3b4a762baccb14e659333b4c547dd619ebb3142dd46a7062d654eed8d9e7210ed4dc75a9d8a65829e3e875dcac75840bad8a0a344ccd7717)
(br 149
(k 6 9 0x14e12a9ea9dd6c132c46e5e2631f9e92f0e61cd5f1b0c649c7d2abb097a2ca7798bb888af25ebb3ae2e1daab29c538a798cbc5588753c7caf26243a7e36c5)
(k 7 10 0x8b6098af30a3146b72d5121e651b044bd46b75389eabc44cbd761d5292b2378a79acf427a8b146b59aa259e21c67bcc9eccd2112f40a9d8b1b053c6e5e46ca75189acc67a3cc45d4628c9353bac65adc8baed2a112a31e675b045ab2d420cf8d9d64a4eb9fa9c75bb45d92175c5d8b1f)))
(k 0 0 0x0)))))
(br 139
(br 93
(br 74
(k 7 12 0x10f1113b65eeb25698c6c7ea1e4fd0f33c87a26374320e1fb070ed57cc5d6830889db63838c17ea1e494b1c1d318d92b4c5d67319e87a6233d0f112fd75a8c9885f869244a544d25fa146bf26a295fa89808b12ac588fe4692926452a25fa8307f588bf33d567383ccc98838a649a95b2992827536cf19e7f1513b692485321376394abe0e1335d26657653350d2948f24cbb60323)
(br 64
(k 7 11 0x1470f4144693620e9938c9450ca3928a3988a2a2a9298e0e224eb1d6a350e0aad05293a56c95053f6724ac4488375c1692c51da3b68651851a9e660834ecce0e3ac53ccc52c845144dccb5175a8dfb1914e518a35289d294a35f841a760e2944765e5fa74b125e4ea8d121329b1324d89b4ec844e8494dac41129d468fe4da8e4701)
(k 5 8 0x4ac7e92f87882c95318dd4c14f19099294d7019791941e4227480a657f33)))
(br 117
(k 7 10 0xab1130513144a8cb11625789b26276a3ea356b24102fd5188fa8d3a465621069527c829fa102fd8ca8d9e262892553546412b3994695a4a32fd53b04255622449d183391134ec649513982a2d4e4151326a95559533cc7e8c9a9c84a4c1490a7313136569fa26d92414fd9c8ed3f632810cf4d90794a555ec5)
(k 7 11 0x2fc93b06021365fb3c26e0b2508967cc636a31fa888a38a85253afd99876a8651c944d562e909b5794695678830b14f8834aabd8a2bd271074855ec589aac3151614b3fc543fb155e14ec12fcaf1471f08160c644588b6095ec57e84d9fc27e9b5a8a529d828b1621e44da757e2967b13e3fa2d82a3106628a70f2c507928dfa304a54c51ac9458c53052a17e7b07962a2c6498a9b40abe02f3)))
(br 79
(br 144
(k 6 9 0x2322fdfa3b4b16284abf51951c6c9398a4647493b808ed4aadd47132324042e81c97516a15a8cf1faa35fbcc2547d588a75b9164b880a32b151b2c465966491944c49962494954ec1d6eeb)
(br 154
(k 7 11 0x1b4912d6a631439afe667e895224c12fc4c512fd51c6c5b84ce0e7d5892e202b151b2c98864cf63e16a8718206376add92952667691b4ce7a13b338cac60eeb19e4c652448898a851b04af0a33a62b271825f8b5748b516ac151c7e02304af25274ad60ef3)
(k 7 9 0x733f57e1cc4eccd8a31626ab1335692ecb18a4b892b155e24c9b23e2d59f270c12451624acf57b160a12627a8b53b04bf1054595ec57ebcc324c12d45896a9b838b526c33d6a4f563278284492a27af353b05faeb)))
(br 74
(br 149
(br 93
(br 73
(k 6 11 0x4cc143145f9f8f6659254cced264ceff076932677f8768ab9a9c42663efd2f8c12428b274791fa61267115f89d0712fd5c67678fd22c9914591c955f071fa5164a3a4793e879225164a5da3f5330f)
(k 7 13 0x10f29c4b8f6c5076a5e0e9b0f6559321fa9921e3b60eab38826582af468b120e7fa653620e879fe8729caf112ab629cc47c60abe361fa29e3e8118a7ea3f1182891a645799e20511b184cabe474149440a529a88b88ccc569324b562ed83818b4192a0a7ea045756d929599e9fb1115e53c8c448c10fab194cd44d6524c8f2ed878991124cb044dab5fe63))
(k 7 11 0x136b10fd6590f62a9c26d96558eb588839077eaac9b5f8659e64150f75a9c33e0a898bf19e8b8392987aad8a9d105798cb3cd9226d6207364b2c0fd8da1f314488fa670743cf2ab62a5c236fd5388298a46d117ea9dd6c116215d414eb3f65293608eb24c83bcd9e09739a26ab08b31882c9526eb0cf8292983bcd8aaf))
(br 93
(k 7 11 0x41cb10a1c8e0246d0118aff3f445c1e92590a1a74e23fc8b29ced4d883ccca722c4061eed5b8ed23e2748b83ccdfa691d614a7d202eda18ed5b90543d011164cc8bacc1d8a7905bc3cee405364ce0ee909ec3c0fecf96a7b07a183b5371b0ce8dc7c9ec1dfa99)
(k 7 11 0x17e5b8592b252a0e79628bf0ed98add471b16e15e45c1d8a09db25da52a46b751c4c6487f26ca30ab26e0eaf2668dbf57ef31922c533252a721e89bb56e4a4949930f414948b764c1d8aeb25243d92159839e497558a71d683a756e13683a7562cb)))
(br 98
(k 6 11 0x296670714ecb16e26283a44a55d89894aa155c6c1fccf2be3646d2b828494ed48abcab106a5232a78792532e0eeb0b72fcab4e90729483bad5f13)
(k 7 12 0x748f380b24518ab998a367828e02991daa12329d89afc404e952844e028c9c44650789ba53ab713133d4629ccf1da80a0e67d4c67a8c83ccd960598089d74ade261fa4da0e9d29c50b3c938cf7e93d3f4ca49d3f4da0f0179ad441cfd21f19958e91da52933198d8992945bbfc3f5321f4558bf4999e714e88352c1e66bb)))))))))
(br 116
(br 127
(br 93
(br 89
(br 133
(k 7 12 0x51445a6621d6b3d069a6c8c2d67b110bda2a1e2d230cfca343d3d0615697b454c81bd3536cfd4f1929a2d4999e826d16810d29e88b2be8a9913d4c9e57a41d3d05f4ca953b2113d8784e9121bcc243e7a992329e86fa7a9e7e0be9d0f69aa2e671d)
(br 153
(k 5 7 0x20ebd29490887296224fc9e97c9ea2e3a1171110ea783aa413a96c46ae13b113d88729e0ec5)
(k 7 12 0x8725ac74c89d92c649b93d9093b26e21e764b53d3d87b45d3e3218b6b27aad9ec8c98b3727b3b92c0c90a1e4d50123214d37aa61f514584f6428eaa44fd2d516d66596ba8c65320b12563262d149fc7488a0687a964a26c21e7aa95acac5493a2d536274d207e519bc44a9d4a22c9f9d84d502a72d57a4f49eaa29b14e4e97a9ec653323)))
(br 129
(k 7 11 0x18ca9232ad0af2964ac504b51333888c590a321fcb74641bd3a52b164b371519296a4844ed4d7baa325b495142e221624ec9457e4ab59e897a571121606725eff239ec840fb7f388abcfc22e8b234ac64888c65365e10eb8c467e9d89d91c969e9b27a4d62213d4d6369b11b4fb164a0994e91b3ed6e3220462c851910e18a4da750236c954abf)
(br 149
(k 7 11 0x13eb513ebd12a5a98c2fc4f8834753acb4c8276a29592c6420d324e8cb5e93318d0732d2b0b12a15e8b15a994186f1129165aa44494a9186d43c54eba9531c2469f65d3cfa2fc4e94a398ad274a544a0e66274a5044a448d9f5969f92b143e93231d2114b250c79ea6463ad5264444893d90892d453d5ac6ea61223697a9f31c1625e99d3e7d0a9a697a6f13d5497a4653e4658e992169ea0292ad6469b)
(br 99
(k 5 7 0x486031d11d4492d9889916a4ca6e471f2fc8789094f9fa663243c4cc744cc6646cb)
(br 94
(br 131
(k 5 7 0x4851b1358d822cfa34a9e4333034cb54e29aa71f49ea6e420fa950fa5aa6c40a9e6b23)
(k 7 12 0x9ba9e42e32a714fa9a6c4d91da782054f538cb2c2d422cda5ac2d1ba990b46d462b51f2a69f916a799cc413b1b5390b2b7338fa5c1f52a47d06102412b4a2a6a53e4253e7f19538b50fe99116a726a7d6589f13d5152da9a429f8712642fa04a2a3a51bca9c4f602b5132378fa12b1923aa29b4b50b785a032145d3d3723))
(br 144
(k 7 11 0x5ba174f4645a93b0713acb1324eafc53e161d49d29f011333d91a6c4e83fb144ec663627a83a32a720e9b32e469f02067b2347d074d8912621333d91a6d9623283a3a75107439324d27443a3220e0e42cf74d9b54ea91318f93342d1953842e9e6d4c5236588fc6c22d1d98a7f0b133234d9352bb0b48c2a4b796cce0e95)
(k 7 11 0x28c6316b2329e46e4a2fd6b3b10714d91a6c8da46cb4596a20e91cb443c74afa9a4cd0e6d5391d23b0b23b2326c446670723a20e3623b3723b4f0f644cf44d52d88c1e6623b1991a9c47442e9f193988b2650627b1d91b2e7ea9)))))))
(br 101
(br 89
(k 6 10 0x4ca7442d3ab501a53b2780a2c9294e4596a29cb509d9de8e4651d242b58594e9d39c3c0d243c9e0224e8e90f474d29d85a8c0d22ac3e7a4958a16aa123a2252b36a6602c7)
(br 99
(k 7 9 0x2dc7b8f74dad462aa47b8bd2d6022a58a152f716e54b1492a228cac67e6d0935a8f7315527b23218d4d508a15b9524f48ccb47d5887d4c50f445135aa245497a5a93d5890f628b51165a87f4caf60323)
(k 7 10 0x91ac49fa465f93f48d6f21092c8d62ef14e22c87a9e46bd24242dde132ef589012024f84d8fb01a791d26b0143d4f235ea8c43d8a21e8ebdd162c53202fcf4739fc74a6a5a8ea444653d1325ecc4e64c53d90c3d4ea9098d4d137b9238088926a8d53426c7ba4e564c53f87cf5522468fa032723e85a46a321648c3a992899ec6dde10f538a726603312161633580c8d7ab5)))
(br 89
(br 133
(k 7 13 0x14e731214c86f29c43e3a9939a743bc4397b013089d43c4051d20d7a64cfd4e0ca732b4c94ca5c264f24f51146452c844cc753aa32328ea428791d4850f53abc5493a568a9276764ad2123a90c9c4eccd7e2b49d9214ccf4449331d648ad1630f21e99881266625745fa0f3334c0417e6926d3b1d5ea2c4f5922764217b2327f270ab2117b3551602b5)
(br 153
(k 7 9 0x7923ac721e4ba745a9466393a7b146628a3588b72fd3b3b21e5a9072c44199241d0ec54b843b144b0554c98a7b638478f652c0c49d1e5f9cc34a5d3b2b16e838b7498369a4a5448bd53892bbca90da5293b34add6241d2b474a520e5f8bd5b9a53a8b)
(k 7 11 0x4b5259d92725ca931e560839d90f45c644ec945198e879325ec8c2a68a8798f2b9eac425caf10e82b1cadc3e5613f032570f09b81a5697256c707b26c64cee060a6a595abe4a2bd0f53b145a92e47492a5cb59382064ea2c749398b215784c8994dc758e5052529a4e97a7116a8d0af2764ac58788b25ca30d2a6a4b0f04fd371d4cb1e46242af24295c3c4593695b1e2701)))
(br 81
(k 7 13 0x2952a07748a2d4b53845bdd3609d3d94a535133377adc22c9b91af47b8535370115a4dbde461ac9b1de8b44b1c3bd7f1b1235889b14b1304dc954abf7bc0c5e88317aef1de17a7bd3d368b1013bd36b5131475de13aefa6826d026d5ea9d6e16a4ccc44654b032f4266421f434a263a23a995288eccc4c97b1b98bbd7f0b)
(br 129
(k 7 9 0x1137b936c9064a5d36c513a9287b42d6a2bc9112185890c4deeb54d841ac50b112225ef130d29991985bbd16b70b131656244af1f444a46f74db1c6388dad53624ab524a9145a9a26420c814ea6d4abf)
(k 7 11 0xbd90ad462890c060eaf1121f58a2bc9916e8b2d6023144c96b2316a897bb1c2d4ef5b85ac1c46d5eef5f85e96c1d4a6a769d9089d5ea2c8993f7797ab5116bf14b2425ec6c629075ecfd4e2f5214c913242ef202bd5aabd370b))))))
(br 137
(br 99
(br 89
(k 6 11 0x3bc34cef36855568ef4b422ddead99ac44988b87c5453e567988b8788b56b1487c0477a2a6289380a6c5a8992d62a11740ab6021168d08b40ab58aaf)
(br 138
(br 77
(k 5 8 0x22c49a64b50ad2d4a7a4eaf9591d98a5f011164c8932de5291857cac458814cc7676f7)
(k 7 10 0x24d966d132a92d4468a9284892e926ab1561b4629df6b3243f98a77a0516ad25a2d4b7315ee2dcc50ef43a6ead45a444ee9e558c52d48c8ab629deb12b2918ef0c543bcd02ad45845ab4ab7b8992848910150946127a6d249dd753eb12ba2d84f9326da6ab5a67d0fa24d325a8990fab14586b22c5597d42234559f413f5353c5f79a2d8a34ca31ee3149da967f79a2d5aaf))
(br 68
(k 7 11 0xf7369565a9f49890e21cda34cb50ef4bd26a3aacfb5d16e3bccb16eab8f8b7808a92ddef1d062a6e062ac5589545a444ca6def2d1365596a24415519b19a67d5881f56256a2c3eaac559265bc0d8a2dc2b6ba36b4e021966d1a67d2d4629a6ad2dc2b56eab16e9b2a5ef4d)
(k 7 12 0x16b290d3568754dbdc4d96a13ed30f740a6d5b0109b5b887116910f740a6d5a32c9b54b146999655848b4d5a1ac7f2a71f4d8cb26dee1a645956ad23e2027ba05169b6297c499462c4c50b734c7f4760243deead45901658b1314314d3a6c04629a6f73e85e96a569fc4fa3e7515256b141b55a8ec053723))))
(br 87
(br 89
(k 7 11 0x5a88c9be8ebd16a4951a56a4c4657a64a9c2d4a764c542054e234ad648f33256b0b0d326c8d102ad6484d92b939bc4863a815ec0426d074acb69086b0d72b8788d274a51031911a9b9295b1362053e4926252c862e42c7b09287c1c79a1f1953879a34ad17a1e55b45193211534ee0e79c3d16c5)
(br 138
(k 6 9 0x3242352211a91a6b145a826d228b4958a16a9b0fa4eb16429f0ba2455a5396ea9095aad2529c85a2d8a2d56eef)
(br 131
(k 7 10 0x119043d4eef648b509558a2d6e162ab14e5ba6d7b29098a5230af68a1e6bd90c2c81a4221f294c5215ec048794b988bd949312530312945c3c53a2ea091721a684fa067794d909f4819dead13617d1630af68a22c22d228d0ad27c9da4516444918bd6e5ac5)
(k 7 11 0x13a27445c0456bde0677adc9089b81899274a777b24234b227426cfa914f856a4516232ad54b147b94e62894c9d362d56ebd1ee22e77b2453af65204da7e568bb2428d5a49d36bd808ad24224285a04c98ba6c77a2e3dd0b909ed8b3124a3bc5b9924ec8616242b77b846a2cb7808458f340ab42ac8bada3213a276bb5b95c947987915a914851654d358aa5))))
(br 105
(br 91
(k 5 12 0x6591ea7a2dee808774e9235388b8391529c53a754b210f7928839fd013dd1703)
(br 98
(br 83
(k 6 10 0x2026492254966246529934f4589b4fc8426d026489b919664954a204852a480a2c97a44206027f83c5c56825e99a2cfaad324969553a94545a460eef)
(k 7 14 0x378929fe0606da6a447f8b88b1023688b204ff175688b25645d5a6f54a6c1169b246a6a4445a94da5151515b92a2b5d05f26c92a569394c3f32cdb4d3e83aa6c8b1317bc5d5222d17116a508ba2cda505173f9f55a9f0952a4ba8893617c8f2542b4feef1129f3e8ad52aac308ef23d1642ca9105ada6c81a1642d0e8ba94deb3))
(k 6 10 0x4552320258acc25aa78b8949be0645d034f8a77782c68a9f11651a94103a2c05165190320f174ea6d5a0a547a2e819de891463bd16b129d66c9)))
(br 101
(k 6 9 0x216475ee4cd1542c96a3af748aa44895621e4da2d6e29c53522c554826d6f150b78a8b726def4d29aa95ac843f91687890ad4a97b88d916b528e6222d0f136a391af442d46b3)
(br 91
(k 7 11 0xef99a1e4ec999ee80d36068b080a2d66a31465496a1154861e8e95b4b45aac14b45a9d4610f83a2d5621e8b14e2341d48999c76161dc55a253aa37789296a7b16aab0ad529251df2d11e3692956d35124b4a289daea672983a2e06911ee818911ee3dd1e77c85162168b116bd28a4597af7126809ef035a90b404f713a809ef212f43dd7b1f14e8aa3e4e55785bbd469b)
(k 7 11 0x449f4a587bbc1fcfa9f11252a2c26687c1c24e1e5f29516a9062aa6622d44da1e9d0a74e96a7f2026294543d33aca2e0ebd20687843ab51640c36a428b08b9be061133345853a674d4954187a953a21f0119c4991253a2c81a756a2350b16247a6c42d014daf546b3))))))
(br 87
(br 129
(br 162
(br 131
(k 6 8 0x992d453e3294ac41f64301081246424449bc64a3c869ec515a4a521ae896c449ac8519a789ba531917b214c89497462a7c9ea323149b90d3cfabb)
(k 7 11 0x92b1426cc55e880a6cc53e9294655b4d14118b2517a4958a8f95921504b50bb102c53ec94808bd58925192409f58a20440af5774f4d90117ab122245a4ac518a2b5165ac2dde9708cac501090a22efa7b14bf3e91956a944a55a17440ab5264ac5494a4845697b19a7a2c4a61e2b4bd2563290a6452c95764845e9e74f4958ab3))
(br 147
(k 7 12 0x18b2b0c53de9a4944993a80ad656496b624ac5a7a6c4958aef21e4896a0fac52741024ac5d2562a44b54d901315de9708b628c57797ea50b54e88ba741c53ab5858a08a39c56b3d11a4ec960243ca6a1e2358f1710f4e90f52c958ab3)
(k 7 12 0x31462a6c4e8914958aef23231656495214647b98e2458b2b478404c59a9934f4d90127490b15df4d1174857a5691943d21090a5271468f6b54e90f243174958a4a44ec8576b322e2465a43c9aad65222e7f8cc1c8b88097e3150195d364218b214d63214d90c045fbde4aa5)))
(br 133
(br 139
(k 7 12 0x59ce52145490a2aa52a2a4b24404c9314612d51a16b015e87322a4699e8334c26e02a33ecd42f47d9a9665f85ecd459879a46931595c9c2d48788148b14c93e8a1c3cb5324488a6ace1ec546895264a910f62a04c95690f21e812562d4a38087f28de7355ecc45493228d4a10626ca77994627566815e813a81b4a0c4e89f97d7af32cc8a9662054aa35f84e9a651a043f9468b2cd931d)
(br 90
(k 6 8 0x9b2fca7024cfb459089b28c468fa9398bbc4ad014d9464ad214d5e6bd1265693a121a3a6a715e8ad0d253a3592b3)
(br 83
(k 7 10 0xbb3cd7b350c97797b2915222c64bbcfa07b5dd3c9fd0c51de7075ec84468a79f483a35161a6ad2355214b4fe424861e8d5982ce1ec50fa4a52143d1ac97782ce430f29e54cd41fe7e8d883a9e8b1767997e424fd4f2434787a057b3103dd3e7e53cbf90841cfd47117355e8812149fc656627ebf14a4db248cacddf1d)
(br 76
(k 6 9 0x33d2b2b17e4ac8448490d1428ecb311371d40af49f97b1174f959464a5310bb3267f4f12a51531808a53269f2b8796b04da2c049590acc51931498815e8b34c459c7592ef)
(k 7 11 0xbb4ac125361250f79946bd17e43d8a4d946ef13f5f93b1673f778b31224a67f3123694cee0e263151472915a2f57f1d9b818a73a2c1cf71221ccb33ce8b3f11f0f9582ee0e41c2557664c85367317e4d9dea30a2af536f30a928e3a0e24ad15e62b43892af34850f6292105d5494a1e67956d143ce8a955dace9e8b)))))
(br 121
(br 131
(k 7 11 0x26a2d6571526b191262cc9b2544a9f5762649b17a956787d28e9eaf54f210c50b6b311653aa62a2029912f4d87d5da9645a9e422ed218784fe028adac546aea78bcc4152990b35d93567a2cb58aa333b)
(br 135
(k 6 11 0x23a989319eaee4218b318ba9c29721499195395d2428ed0c4587156d3253cf49ec9519679254ec8b62854c75194948cc8576b3)
(k 7 11 0x2368ba9c9a98ebf15222c2d66a54b1d1e4d97e26317091a493641a2ca292263c958b2b22a22a92ace4e8d8b13145898a2d527151364a8fa20d1692b3e570523a90890a6c90ace4e01f59e9b4f824d1e7d08162ab58e27c308e2b559c547b92626c5093252acd9f1d95846840b1eb6102ad235eec51fc50d36a722a27535257154d967270b309397d368114f355e9355fc762f01)))
(br 105
(k 7 12 0x62a2a67cac29cb34ad8a50d2b67c5c8b88ab1656ef0f6a58b39d91d09963c565619e638cf4a82fcc51d40a6cab19e599de8ed2c4d89b4089b67850902cf5987f64cec0de26d027d4759f2b8bc044a5418d8649763e91aa7266424048da56c5256cf8b880c842ec5d1f6434b4ae8b07)
(br 141
(k 6 10 0x87b149b13162bbc629176781ac9395a1ec598c1c4e93224d165eafc4d97e2f53583829e6aa0c1d0f98853cd495a6c87d0e3abb0bf5283f87f40afcef8a88ea9d9ea3)
(k 7 11 0x62953150a517a52d153162852a2d530f2428790f48490d8d1626c4b52b434cc1c6299e4c463c745e93a8e89d475572d98e14a6b5ac9e02454b522e9096b310b58ad160e2b4aca7480846cc65293116204a5478ad2744ea94d628b4149526c528a2a51627aa94653292aec235160de40af49da08a54c62e2954592b3e1eb3))))))
(br 82
(br 142
(br 93
(k 7 13 0x22285a6c26211653a1e6e17e864549da79b61642d1913b4387acc8581174f85acc59a9e2a4fc26de667c8cb380cd442e863de6e3cc53937230cf5997e22e9f0b80c84166cf50c3e9169287bc948b67a6e022ccbf14f45c44459dc4cd664cd5d4ab3e172b)
(k 6 10 0x11503bd170b55adc266ef8587bc5de62024061717216ef51afc1170b1130f67845cf393c044cd170b08bc659f0f4e891a2e77c04224cf8b8aea9e44b3d16233174ec2d462146d2744ae2a4eb3da6b3))
(br 147
(k 7 11 0x4d946b1206b72162168c89992a742053a9b13709b4ec95ee85a02a381afc19e9b5884450b95a068f3bc8892581a6d8a5bb4c8096a28cd322cb58a8b534e4a11654b145a8c533d530f0d32d6562d64298c2e9a22aa356819ce30b22f19202798a6cae1f1508f0becf8789921e80c5e0643ccf79c953ab3)
(br 157
(br 138
(k 7 11 0xa334c1eebb4d8d38b833d36bb95a2c1463dd6abf79836a029b4941c536b50f362879c05367d5d892c7c92cada69f16e2d45aaed361069d09f69c5d8aa91175184f99f235d8cf2b4c93cc6495aa319256b4c264be0e2b55f8bf9e68b67aee160ee67aee0e53d192bb314ae1eb3)
(br 146
(k 6 9 0x3ccb328cbb0b580836946bf7b98a01fb14db4d11217e3b9b47d62d7576156773bc8f1764596a9b20299acc8087728ca6c85ee99afd3b03)
(k 7 11 0xfa45c2d0362d7477943287031662cd7e2ccbf95c2c1666720e16ef4e90b286a7a570362d3434c99881ccd2abb5685898a40d767d9a85fc0ca334c1b606bb13f4861681a1e8b10f678b340d769914643d0334d8a34c1b5670f67c5e9b19047d767d1762cd1ab59a89ac8c2ccbf51c5c5997e2ccbf4e84dd3d335dc869b01)))
(k 7 12 0x11722f1b11795b4c29d3e548bf8bbcc79a36454cf1e63bcb36494d4895ac56985358b211e627cfa56c5577071e6454cf3156629b2115aa6cad770f0a35985fa8de62b487836a2e434d5dc048a8c92fc64ad5de53c5998b172d4779661674f167172d6fb154682ee6ac50ca6285f9665d9948b8a922de6c5368b52ecfb15ae828a87a2c995d946b345d5a4845a94645bbc1b57669acc62aa69b0b))))
(br 77
(br 142
(br 133
(k 7 12 0x5ea5c5ea8c5eaec9f833d673f809de4fe5648cbf090a767eb317a24659c853ab713f79aec2f60277a8e9e8b196196bf3bd4650d4f17e679eeabcac2a4b39e99f3f5da6446c91bdc8b5e89d17e67c6cf722e4246dde3dc8b16e5e9cc0be975e8bd0da44aed534316e5d952090ad297a79dd7b239fa9c459465e8f70bd9a8f727502a35f851acd9317)
(br 128
(k 7 10 0x19ec719e7baec4591f5d94631e8609963aac4eaf4bb95b2c638a131ca314e9d5e867a8c2659ec719f3f5985ecd46793233d2a2d2812657b3f14353a9f215dc8c5f9661173f25ca35e8a1c844595a1f4a7a2d7a33d333f5dbcc8fa2e4c89da46ef05f1fd031723e1d65650e2e12a9991b1d5a4842553f2b5d8678cf4cc8c67c5d66d3)
(k 6 9 0x3ccb713e23ea754aec5b867a6552cb0a96989965b1c63a3691c444fe3653849cacef9483cd172b45c5493d5ec6d9e166638a95dcae2a1de58d8ecb0bb9fbcc2653f5d8a963b4e3f05)))
(br 152
(br 133
(br 90
(k 5 8 0xbf14e5353d65aa44fe022fd3f5dacc22c7f266021fd76bd0659921d4895b9ccb39f89132636ef)
(k 7 11 0x2f4ad2eca30bd2b56e0f35eb3d521525ed142a57b215d8ad12780af5462cc4492a48aec8da8c679765eaa6ba8b17a3bcb32f5461222b68b2b4842f8fe91af5769917e2f63e2f477a2e9627b211239088b9aaf464bbe36485ee2f40da815eaec2ed7a56aa67ea71565697a598bd54840afc46d02bd3254717))
(br 131
(k 7 11 0x1e6970995496b1b081959662433f7989aa57450a95ec864612a48a7cfa242f3202236bd9a93d90c8d4e3ccc917e6793e33e472b247214c859cd44fb244fa4c64a8627d271b1665344d4fb3d4f84cca5015ec8d6abb0ad1222062ea712a2b54ea962835c041be02c508b80b3d6615a811f440a9c3f92b67a6576d3)
(k 7 13 0x5a93e2fcd38bd8c5d8cb5a8ab2a42d98ead69cac568c52b552f309925ead1265d966b59589f2cde62647d13240ab4bd051ad5de638b531c5ad8ca35eb2c4958f231215d97af31562423ea7d7631d5ad38f8c71165198f23146f3122409561ac40b14cf598c956b4e2f011e62b499126b595963093638935a8b1ad5772b0bd938a92ee7ef31522a4ad63b4e3e18ac718e244a91668162b4e2f05)))
(br 90
(k 6 10 0x4054347c9f202bd40c40451af6160da8981afc80b1c2a5e68888aa3f2b3ce0a073959e691af61631c8aa46ef26a4ba46bd80b2c8a8a88ef459ac93091d6cacc0ce29d808799927109d5fc0616b3)
(br 139
(k 7 11 0x20277ac43de9e5489156b142567786d80b4d0b5890b5eb3c808ad40606c70a385864a028981afc85a0215b8ac05466390342c4944e8cf69d5cc7b6c04aa18ec533d0b1a6518a35e8909466f4ec04d2b3)
(k 7 14 0xcb3bc8fa2b0522a4f6430b0ad8a8b33bcbd48477a8cc79ec040a92c59f05698cf2f646405e62b6c5404f7818b71a413ab734c8454d1417acf80a8c5b99e918590141480c0c679470b4c8bf1625eb2c33d7a5fa8c41477c5562d3206c73ed3c1df2917ef78193d1e71f82879863ab5a71f80d0446d462760613a255a72b196405a6ef29a6497f0358829af7a1ab7035b856d8a80c0d6725)))))
(br 142
(br 67
(br 89
(k 7 10 0x22e2ec549a6c79586788965bbe67050c78b82858f2b32e4e4cdde45d2b69c046789fccc0df339fd0d770f10f4b9765190f25c53836ad66f4caee7e13353c9aa9132569524aaed1633ca7a9c9913f538a367a85a70b)
(k 7 11 0x21655af41fd5a455521eea969b1c22e1679afc809ee266ef31d7e051bbc96cf2564fe863be670109740c2d7acb25612669cac24e56ad3b837aa418f2b9f8896791942ca98fa550615ac727d0b5f869a7c4853f69a759621f4342c1be1e53e2243e868d91f2866f85aa48d9e61be1721202224bd85cd54ebb))
(br 93
(k 7 11 0x4489522477a7b2ca7a2a44512a7053a25533511b48cf350c406461be174f538952026513721687d0d4e7721e85d3d9642d7f2102de66ad8f97e65b1c9a84b99e951969f6995206f65aa42f8ee67a56172b)
(k 7 12 0x479066984cc55964040be779ee02d356815b2b80bbc3be1e888ef34e02cb55b1c41422d1e31e3e53c05a60459574f90a9c4589d14f4f51bbe16157334545391250e42266a7aba8963899a2445a669d77c3c53d8e4ec040eaa7549df0b65adc454c713e639df0165880b1de628c4051751a2c419261136319f4f51bbe16bf)))
(k 7 11 0xf30ef51ac496822e568f79b1cb708bcb58a24a27c974a9dc8293aef5888593a8f5b9173bc82a2280b1cb756b4c22ea3858a68ef2dd464952d4d54d45a2606bf14620287a7c4ebbc88a1ec75893321f255b846c5424e2a99548933bc4066a2a62a8d12b87a174d29a8a91577a756acb)))))))
(br 119
(br 137
(br 98
(br 105
(br 83
(k 5 7 0xfe36a04c1116a92444b522246919488b548198eb2d13a48c959307)
(k 7 11 0x22c528fa2964a0f67d0b6326362b4f73314744993257f8590911167d58a2448aa60a9f07b3787b4ed0e22e7b0c33b528649ac27d12649ec3d91220725568ad27cc99ececfa41cad45acc24592294950594695a9129a2e454694e491a2a529e492ab6495219eb24faaf10e304892b6a3c1cea2bc1fd127d4f83f91e7907f88a243ca955aab))
(br 85
(k 7 11 0x1291123ec9c1fcfb0327294c3c8180ba8ba39f4a587b0443ca545aa452849512529e452b04fa0f2ad25e3048922b05b59f41e55aa545b1c5b8a9989294c5254ac9f14f94c3e2a4b45d2928d1f5825282c6527516254a7c4f552126b194c3e0eaf)
(br 89
(k 7 12 0x10343c0931ecb67d818b4a72949f61e9d092a527d8184394e7d87b044394a23c8329e5299cfa23c85a1d5ac70a56490b8b90f2428aa4a5913e5693b393048795a79242252ada2a7a28f4b92b24fa43c4b54a1ed1ac953abc31d3341852a242bb299dc1e1e648a2aa48798e152711e481a2abca2a1e4e98e7d29244a955a8b)
(k 6 8 0x20e91182bf13e5699225a90ced4a6093b4a60eaf02460e8b5f8929f43d94783a2ca75787d2943694d4494b0b22d8e93))))
(br 133
(br 99
(k 7 11 0x2629527a98a24a3a844b69294a722927d29512ad0ad9c8199467522a93226622cc2268e8b9e875262950a39ca3a2acb31f67a89061454752263aa11391d53622566adaea643a9924544ae2a8ecf5120c19ca57491128e97b31509152cc8956ad4368a94554d4489952852982952843a922284bf8ea248a94aad5187d1131d12d44b24175394591944ab56733)
(br 87
(k 7 11 0x10730453939182a745d1e4ad3913651af4c13ec6423e469c8a345e5a23e2aad107a2a72a109b5a860a6440993170c94dad4ea05960a8c83a6d4f311825084d92a51af460c5c4e582991154096660a9e3212d83a2a9b2cd5b570993a9224f592123314a8b31239ca52989d4915084c9168b9672d22a554f659ca55b4b)
(k 7 11 0xb713a418a52fe3a2d55a648464fb3932582b30bf2dd122fd42182a1139509a45b97e5acc44c57e7d3a84b512b708998afd2214a1f652bf568c116ab7ab828672c123a448a1224d2284894894ab71424485095a8b22a9d106525193ab04fa11331488b752afe66a3)))
(br 138
(br 86
(k 6 9 0x1fd7aaf0fa4596a4cb1c1168963899d24458f6a15fa8c5096e5a9460fa50a2d8eab1462648ca927d3f87d116ff63b4c3d8a5458c7558af26d3a31c4db4c9394794a465ae668b58926b3)
(br 80
(k 6 11 0x4e92b5ae9a5e85ed34fb4712b53d15331664c94eae95d3e92125655aa63a34c51a9d7b3115e699fe4a61f2517e5e88d1f43f9a6bd4f8519a67b22c538c73eaae8e34c63c165749)
(k 7 11 0xb32ac4a5825fcad0f13651d0f59869b049b13e87acccb1918251d5e699477f8b387822e0a34ad453af443d4ec1095b054e5993e99988af34cff0bd59c3e327d0879f58208b27522a311d51a6d6e6386395625eff51de44756a5587d0fb6347547315f89f14663c7422d8e1027d60c3d6689)))
(br 143
(k 7 11 0x2626094a305424b48dc951d136275230543d12a31464c4a587898a7a2964b0f60aac2b49b518304fb3d1829e8c192a245a93aad87acc6086b4481827d9e95ab10c13e93d474b50ce7d35a256615ab3224c1558992d4894db1c2c4bd3053e3054624ab131cbd4d896a25660fa4d8b156912b33060ad3)
(br 88
(br 158
(k 7 11 0x9b34c1fd36558b72b45a9f5160c94d9f44853655a555e2b49b136c969c1c4a8ab11687a9c69a54fac1087a18b528c55b1c64b4cfa890c9458c728c55b4c8b438d328c56a2d360b62328f19e1ec110f60a2c484f2458b6d319223cf24ecce23d16c718252e1e21d2345a8cfab3)
(br 148
(k 7 9 0xc72be8e31e562bcd31a6b3aaa84a6a46136d38389d34c2a8fa8b598d309d3eaceaaad21e1827d166918af34e0ebd1a6ada2c6426cb3368b30d248a553a26c91a444dacd5a2bc41d5ec908b59b1c88a4664b04fb25)
(k 7 9 0x2b450c84488893e856b4e5693c142b487a9d4a43cfa28cab2568b29e8b1918228c304fac714a43cc73ea2d663055641c528a73eb0422d3b5286f27c673eacda72503e943390a359d260a1a73b8c86096e8b182a318283b4c458d3067324fac19dace4b33)))
(br 83
(br 158
(k 7 12 0x34c2fd4614b51964ad21ebd3255e7b1565496a4acad15a988b53eb255e15a3eabda707156548ab5a88e937310ad3ea62bf519a68904aabc7d8783ec3d56274444ea495927d69b046488b4754669852cfac95788b1234a5827d2b620523a587d64abe1eb3)
(k 7 10 0x876088964a2c5f8bf3d9311164ea444587d3dafd1222d664c498c150f60a8c53c890970560b4c3263613164a6d5e24ac96985b96660a8ca5abcd38282b5164eadcc90c957acc6495e1ec42912ab56451c8cc93eb061f29))
(k 7 12 0xb70ad4493148afc41cad5f80b27d4dc9492ab5924944da648b59abc2a445aad1222c9b59b1c568b302ca455ab71112cd1251c9350afd160c94d966af182a3192d30b7559670fa7a2e136af11b83afc21e8dc1d22b7304a589381a1eb3928c108f458a151adc1423eb05074587d304a551afc8e88b34892a254a116bf3eace669d)))))))
(br 127
(br 105
(br 98
(k 7 10 0x64a5c9f276b309165891a3e9fa58529666b20a7b999bc32d4710548ab51232c528b14f94c2946f3c962ada48484f2b313b90abcb164c942790e24659a7c93588b32bcd251c8aab44ce2a53e430120232d5b493c84ce0a1223fb2d629f25e58a228a91582ab5122b691cec27ccb92a22ad22290acc8da422373d92abd927d)
(br 128
(k 7 11 0x264c911f3d92547d1d6492748d1f12747cfb0507d91a8d96ad2465095a13721495924fd0723f152764953d4cc8d96b10998f8cb9292128c6b18e1f49b51a42999191f4643e93b219d8b12b49ea249e9079088ea54d243b2666b308f9a4456967d5182260a7b08920b0799a2c8cced66c1123658b14d9233588fce45096669999190a39192358a6c48d4648d62cb1338e93d4764648d338a9ad32bd)
(br 88
(k 7 11 0x2f41651f4d89f4e547166c965a327d013e4dd75927d928550fd2469d9fd3e26d927d9ea249099213ac992865a7c2cc8b9dd1e329522a4e8997e84cc643ec557aa1031cfb3d8c89b22d2714559a671f82891a2c8d91647d36c91072ccfaa3a3ecb9289b12503f9d66f496598e7d2ce2aad)
(k 6 9 0x2f4b32b44d9962655a4cc60c953a196ad20ab314682b05131f18e5e966658c10cb3eaf53e266a18e844b1c3c9424c85254689264524fe793eb2d5b15))))
(br 101
(br 99
(k 6 9 0x133232cc4c96a894548c9124ecad59a468aac4598fa2c4b32b64ac523e26c5a962939585095b4d146bd08b589463ca66470114640459ab6ba21c9b24cb31639ea256b0b)
(k 7 12 0xad166174875ac044996645646b10ad2c4b3928995492347d152464593145443a24e60e6458da991168949967015ac9c4c83ccf490adcbf20e8aa46b192858a2c4a962995489b21cbf24a50ac4509155693d44a4d6b1b20242d121f51f16b0b40646264b50faad1493eaf456c2c17a7d4fa3a4f5414955b1b8a843c7d2342d66a3))
(br 89
(br 133
(k 7 12 0x1212d45aa8c439459e9625a8c99084aa9c4cc84b557891ac441d114a9626d484b545cfc256025694748d3b4484fd1689324ad24690a3a9ec05321330127a895ab1c326422b63227206f4ea8e9f190c74c96b3d8ec0c4d53d808638874589d51ab62a28c2748951afc25489a893a5ac568c72c9935f45cf63a4f428d7e62a0c62b24638f213264d84bf41d165253d4ec064333)
(k 7 10 0x9b22c306666b22a62845cce03211334e91d53860cce02a30aea8c9580822e430164893147012c58e9920257936bd13a6296216e8b27a24a6958a42972be033b2424953d8e95a48422ed6a3c6456993255889dc84828c99dc958b03))
(br 129
(k 6 10 0xad08b8eafc8ca4a136b715a971365f98e899eac42b5194c96a284ad12a4cd5a8b0899ead56e11d465424b55aa316a9b63851c6428cb59ec74a48998ca9446516c15fc2c8292b90857cae4ac5)
(br 133
(br 81
(k 7 10 0x101464ad23256c548cb0480ae28e8a74044c4d252a24a1a68b5182a75eadc5689b4c8890ea2663a44cc53d112a1112ad99b1c50a8627244a65436391526321a58ad273194f44e6a7310894c6bb438d8a1224c1202475133117a8aa444ca9444a62525319091b8a9f666bf)
(k 6 10 0x29a8b162b52fc6487352d3f0b15ec8d4e193234c9235aabc1d55a12b234c8bf48d6ac70ea90854a43332d56e0c257e7b3316aaf5f85897f3317e5093d44ad45093d4752a1ed435fa658e93))
(k 6 10 0x5095b1516a47d2a2d5420c1284bd98ce492a622267b1d1129153adc1f5314484f4fa34a24a5304246df31998a0a66ad112224fb3d143254c492c662abf))))))
(br 87
(br 133
(br 152
(br 81
(k 6 8 0x4654ebd1661657eb52445a83eafcf629d66a121e2baa1254ea53d2945e021f458d0f8ca054ec10c14a8c1538204ca8cc3d6612665164bd1473a9f57e4b49148d3699)
(k 7 10 0x22e21ec5a796b352425b98e4a98a7318ab185fb15168ba0c324fa4c96a538bd236c92645e992a72d6a64844ca56469b17e152c53254e12ac703dce4fabf4c8bf13d649f56a9320264864a9e424851d5a8c9264b5638266422656b0103ec854e62b26961ecc514e468c24158a6508f538c962854992a7192b5266873d4661eb3))
(br 142
(k 7 10 0x9916e970934cacc2cd7ea10b3828b35f94641459afc3ca8ec213649a6491946a72d45aace7aad1424c90350e7e3252e2544c993212fca3528a318e5a9924cc86462649b2b4bf15a9e992b559c04136bd264a718eb39e8a5133232cd4614aa318e51acd7f19)
(br 162
(br 90
(k 4 4 0x524ad19295859b264301)
(br 83
(k 6 9 0x25a9a8b191af456b246483ac84b12947b62a4c8c98a4a51980890a533d4661e64acc163195e9010593ec6582a3)
(k 7 12 0x83a54a1afc1e64244652c510f9490f32642b308c9d57a64a6c4648aafc948bf8cb04eaa32022fcfa2533d4652a50955568ad41d8a2429490795a0295284508c9809f423c7b9097e4852983b144ae2a0f25f9ecb728d0794ab6ba8b0a356851a858220c6094aa35f96620ca50ad4e696b3628484bf62acd9317)))
(k 7 10 0x508489958a5f92956d7456ad4296023e848c1ca54a9294848ca434f45d4220e52cac26a7d948529f6434f14b1762aac5b891838c94c88108d8b891a7cd4c93e9215aa6c2f62e4856a4e864c8490a2c90c5d8ab3))))
(br 129
(br 98
(k 7 10 0x12b48c3d95711091202c93d8839e557211227e8fd4f63627b2b4a61e2fd3d14b2b908c920f29253230b23c852cad073e852cac94c1cbb21a287e9232d20b0f21e4b68a1edfb1107ea96764f5051d6d62ccf683c869e8b222829231563d8a652d1729a28ad2932b4044f6465bca45f8a590b267725)
(br 128
(k 7 13 0x325250c93ec851921ea08c992ca458a7a22e5226a950a11f5164dac4478fa59cf646324649fe4a1f42f5fa990ff258c835a5c27a9b5ac8ca504f1ecd6b390cec9ca7a1f523a78b3a093d247215a864cd53b92c9c48d8e5f9920f255a94bd324fa15ac94586b28c5296626e46c7324bf4c8872fca315993a466b3256b1d)
(k 6 10 0x16448d07488c98ec940c93e8bf2c966ad458b327a8eab5194c895a871d92a4c41cc124664a8b29464fa29f0725cc105591747a7c6451653254a92551d42b1)))
(br 105
(k 7 12 0x62c54629323154f230a762c6c4ed8b171256282a662c58b9293151595c141f5626483c9534b0fa24639ca54f2b122485933162c1c8ea8e9a992a084b9671d18f154c8c992890a4b4b8393b22a59a0f4b145a59312ce7681296c98b84cc544a96235af449a2e1ce0e20aac9a4798ab1445d214ba0ec9958bd1218aa6517095629924c8995ecc44c8b12544d9fe2f3b051a427b4c826d4635a657a64c764701)
(k 7 11 0x2b4c9949194e852e621ac959ec3d4e4e4c912953a7624d1653d3d35c3c4ee1e1acc9a5c1d8a2329921e9086487d4ccf6966b1328b921304c59d8c78e9e44593218e7926682538995ea5424ebd3594b53a8e032317e2fd26254a1588bf2862a256fd0a998c3d8a14ec11313d9832923250c55471b))))
(br 82
(br 105
(k 6 9 0xc18acc49582c52ac14f82559eb38ec648d864c5e76c50995244753244c946396213f3b475671967822caba3d3c9dc958b030a733d826288b90e90b159307)
(br 129
(br 142
(k 6 8 0x232bf142146bf8cc2c16a63a264a2ac42d46b3146bf8cb3c678ab5b92f136599545196626536671561f5365053349566796386b10e679bc28d12992d57f01)
(k 7 12 0x2fc8ca4ab11365f941599324851955c044452149556c512b62899b16921572b92858a7e3280b3c5980ad5ba2e6719495624661615659c94589562fcb14195527d671967853d7945cb49689d2568ba4c849999325629332d46097f19019516fd5a94d4ec845b96a609214ec96033b))
(br 133
(br 142
(k 6 10 0x8b0674cd66cf10190adc2cd424cd5a1ccaea2c67ccd2a0674c92a324fb310ab2cc9b4cc0642c708cccd665b84da650112b192b44c88799a258ea30b58d859ad53363899c6480a6499a2546bf)
(k 7 10 0x45c62cb42c69a106ab62864a743c8b34cd3603210bf41a661170f31d671910131556598a9166992028963864d156d5742ce6663cb52a18aab156b70c945acc3247daea9a96b1e421265aa66c75f8cf224911130f1124c890a6489a6c054731))
(k 7 10 0x26662bf26215144afe3acf044cc61e25731474ad8a81cd7e9167898c3d8aab18a808a92761e43cad32464a1ec54048ea02cf458c916262c3c4c8894649b67c058e4549d2c44cc048c84dc752780b3d46b3))))
(br 77
(br 152
(br 133
(k 7 12 0x17a5b96654cb35aa5c5e95227b1d324bf5ac6c5e8bd2d6722f60207d2c92a369029919e4c8409d54ebd2dc0973aa84898ead636a31665b89517e4aa4cc908b19d6651dad3212cb748c10e2847d82dae7e226c6933256ac7)
(k 7 12 0x17ad391b3ca709334e5715067a6451a9d7a1131f0bf49947155ac6c16a5fc54cf8d82459ebd325a707016ac749cad962a4b319ebd69c142f45eb1c8f91fa98484b244932c749ad4a36581fccf5e86b33d66a331e46242519234c86b64acc1a4fa28e2e12251b3c7f0cf1fd47234caf5a701))
(br 142
(br 128
(k 7 10 0x12716a4592e0895aa4d8f2b1275188b17a970954c99ec728d672314e5a96616ab3459464dd3f26464ad58f0b17a64864ab43599ebd95895051a659eb30a32829e9ad32bd91b4c2b58e1f4995e851a257e1128b5b82ded2893256a27b3b24b2713a5acfd6703)
(k 7 11 0x33e462ccbd69c6424cc79592511f45656ad69c14928991672549c0c8b9164c96a16682d5cb531c9ba8d5a1929716e8b28c598cf48c895188963a642dd164fd578d91b51a9c2cd5205baaed2592a4c944ad67a16e8b40c45eaea331e330b))
(k 7 12 0x67c6c508b13e9155ab2c64acc4f4ad49596166891625e9f48fab467c95a70516a326530309d2f53d3f41466b5e83ca8d9f15918508fa2d63f5316a2d58e9328c2f4fa5ac8d9624ab3818991173e8812353d4c9924eacc8a8a3678796493a33c92ace7ab123e48d8e64ab45192246482ce4fa22a6b27acf4caf5a701)))
(br 142
(br 72
(br 128
(k 7 11 0x16e4cd7e63844adcc72fd470b18e2b45a65e895b85a5428908b51b3d7f0310b9fa4e2b66631c5690f3f15a8b0ad93a765e13ab71164ead642216c71272724f335f85eccc8b2469d51b2c56856c1499a8d7ad3)
(k 7 11 0x2162de529705fb2c5fa8e162fcb581b3c4a4895f844afd564cc8a99f1b12644c3d96415a62dc5496e53c895ab2c5092a44aac498ab63afc448bda796303ad85174f5fa8e173112916acf818cf34e0a2522372967c0d7f2504ea8d962760a1295b9295fa76068a9290a344a468ad8616ad))
(br 105
(k 4 6 0x12b80952c719e2b2a180af49994e4ed9eb3)
(br 101
(k 7 11 0x9d16aa1a4ccf31c2ccb52b52616a93678a12b53a2b4a32d49d44ccc46d128c9151128cccd42fd093958192b549cae7e064ad6c693064ad5673b16a2d4aa24d3b439391926450af464ab42a8bf2cd4256b1c5ea8c4991215a22cfa972cd92b5056a65260c33f409929d99c0417a5fa8451ab6662b4598a3b5a0431d6656a4d321a456a649aa02205359ea256b0b)
(k 7 10 0x5e8b55f9431522256a9315aa363c2c15b0b157010933269a89638b516a895f8bd2fc50ad59f031569d85aa7eab4ee02678a913254912b50a12242a632449433367a8c2a244a84a9998b5a4d322b4895ab1e16b3))))
(k 7 10 0x11b44862a2516bf16a628a15f8b52c427542bf45b3c116cf0a18a8a14959f1b5fa8c454cf5f9011255fb3e06ab1626798a2b4588bd5495ac582862ac4928c782ab42562e272ad82af602d30b145858b1666126a15a88aab458b147e97b3113b258784499eb12f44b912b52b448d622754690c3c498992f6662d499292bd91c5602cb)))))))
(br 101
(br 117
(br 131
(br 89
(br 62
(k 6 10 0x13d4c49ec848793f2912a58819d3ebb25d921e4b10c6954ecd413a9f8a93b8f91f2ec4ea7e5264bf425d120ce43cf297276522429764b148f906454975684bb1592d3)
(br 52
(k 7 10 0x534bd0895dcf426576ed1e629cb1314ed9f9bc698f35388c98a46aed0e11a54a333d27a5e91a6993b214bc7c21d762559213a4498b5d3b52595bfc9e9292629ea33214d69e12b3105ba9d4244cf4c5ae8b73144592e8d2764b0f)
(br 42
(k 7 11 0x264a9314415254f51227b0f50864a5c9eaa58a5327a2533d5095a112972a58b71092a7b2910f27e52a72c5422ecb15684a52e790f337aa58b4515a628892649d92bb44ed3a10eff568994f44fac5764ee1e53de719)
(k 7 12 0xed14e76b151914e37a544693a29e7a768592ecc93b58a20a4c9bd2a14f0f2ee33590955898a5dd1420a893252e3148923552102a73b542234ed4c8949326f4acc44adda12d769c476a363e2b44ee3ec9628893256a25699a54ed495190f2ff0c2464c52d4ce3cc7c988ad4c4a2c951a28b2562899162ed8ccfd764ac4ab25a687))))
(br 94
(k 7 11 0x29c1363c9a74f94869ac4a7a48991e64b916a798a545d8a713269c7e5a2dcd38aab4989332c479a9e420a754cf45396f49292fd11651cf33fb4e2a57cd31524c5fa69d1c1fd4eb794a84458bb5384bccc56a2cf2122b1116a112245adc89a9e5225c4b89137a2c45a264c53579a9d52c5)
(br 84
(k 7 11 0x2b429d334f52a27e2c4be34cce322228297c9156d544454e23632162a72d67a4455b1f17616b05448a72ed2a20aa747c97c555b311154592909f94c854e27a9329d6aa12824fc9fa3f2b4d93334d2e25c7e9bc2b4fe1d4ad9e88797c912435d3ba4d16163290b19490f82cad350938797648c854ec5)
(k 7 10 0x43c912dc13d79b4d422458ab109d24652262a73b51f568ed1a6a7588ed13662c95335d90f2446489d09d94b1522b70fa4f5164e922b109949ac629de614e5b93c3ce7e7f99aee4295126768954e8a75095a2549a9f491588255da13394cd4fa932329abcd769f))))
(br 137
(br 135
(k 7 12 0x8aa7aa90b525ea6aa62a2ccb5116a096aa994a4c6295f549238a8c51164ea36a994a9c132a949816eb0cf5168daa44f552bd53829d2a3ecf5254653a1423ecf519588b729cbd1928ca741234d458bd53aa58b21)
(k 7 12 0x1e65685893ad34f85664eb311ec516253b4c2764eb508f4e850ad4ad49962254a11312fab54e23c9e9bd8aa9958a4ab42665f1fd429d0de3f825d1d3eb10b24f5e65693ea7045aa4de2b4fec55e8ad047a856a16aa154a4c5b952699420be8b1a69f1fd5ab114f5983ea4d622f5425487f56b158f05))
(br 140
(br 135
(k 6 9 0x952c42c5321273d2c54ea91629283ce7a9513aa32c54f3509d2b52a29d632b12a1671514258952c5a69251e6a79e879a9d3b21)
(br 127
(k 7 12 0x15a4ecd6b109d95b155884acad3f09d8ac8576990ad628ad15a4a88759b14995dc94598b34389908e8a2a92ce7f3d4a9625189f0694eaee42a7095ac4ad18a988b1a1e56bb4a8ad132bb13543ac53e27e852429d09fa544ac853208e2aa1d62bb0bb2b676a359843acc4849559a6422d0e4a8553cab41a67634c9f05595a4d0e1a4554cac58eed)
(k 6 10 0x13a2a58a48c348ab2b5899e27c9593ebb0935093ab327a90aa44f8b6c465690ac6664fc54cac33cf391c854e2dcbb12150acc0bb9da558e9089512b6d95ac5dafd)))
(br 146
(k 7 13 0x15a44576176569933d4f869a8c284d228d3b0aa69a1d122ed153c89f28c5da55933d5982dd422247921d5a4ccbc254b307f5696a87448bb3ccf58e49c9d13ad30ed50992b72ecc590bfc2ed9215a31576959583153abb2de4252c9d2549e89da5cd44e89f5d84eca52b2b0995d98a2653b2159c3c4e96a27d7609d34a9d8a3164249c62bfc0933c902c595c3d66132bb3158f05)
(br 135
(k 6 10 0xc52b51d09d5396a25258a9d533d27a2a429d52c5589114acac4492a6282cd927d11233d1150d1b54a9c192b344ad67b350a92f6621e694952a70bda38a1948b3649f67a129325667d15294a9d8b21)
(k 7 14 0x58826cce5dad58e324ed599533d448ed2f427562548b3a4c452a27cb52a4126b15ab1c1123ca1c19c9f3eca622b316a4752953af542252a714f1562bf45d8ad29c53aee56256b52642c656a75487d2549912a50ac4ad4f89f15a992d45186b1fe46a75e889314a1a773d12a276232b10e9d84ea9c699f6234912a34d4262c856615a58b4c7915aed16243ad456887254d398a658eff))))))
(br 127
(br 89
(br 105
(br 118
(k 7 10 0x52676b14851d23a2644c93b3f48c4ecee430109528cc631c8f28e7628d214cc7c5093b4a84acfc50a77214c84a9473b0bb90a64d24dc80931265773b50d0f1915a4e869192875185093a4f5330113a9f3264313)
(br 146
(k 6 9 0x31c56993150c7414a344c041129f3e890c04d24ca742b4f264b144a9325144fa026d438d2324fab113d485054f89522a9ea650ebb)
(k 7 12 0x9521c2864291862c862628c8f28a9088acedfa9ca7cc78f84ee022028fced3eb1146ad121a491fada743c99295a09f43251244d19589762744ee262f46991d76028b24217721838c726250c863e474bb23a5d9a485836a433b5da1e321bc7721c91a3eaeb1c5890f3f06d27632838871f67a1dc91a2c1dcfb3baec860299)))
(br 99
(k 7 11 0x2a42351258a843160a9516a08b8ca55da690959f8ed404b145882ac418b2b82a4cf27d1012a98a5195a13f95976c522d2a4545ac7d0b16b0150a1c898a321e3e2b616216870f27d4993d495192168cab56242c5650e22d2a588554195b19768ad4c443c9412aed9d876a54b19584abb4d211a2acec76cad0f195d87d22c3e95a791311db214f61628a874964e242ed8c9560299)
(br 93
(k 7 10 0x5191990a645497a2a50b243194cc8c5487d4148c952b10fa794ccac4fd2a264a32564613a4588b3e8bd27e9939a5656a713a3c9fa224c962a7c968993c92123b010494c8589b5db199f89a8891e58b250f31f1161633f0ca46c853212ab10694c6429976c6676404569219ea028d3f490b14486021fab1a888d76c64232b13690b1628088d76c64c59090b5acfe5687)
(br 81
(k 6 7 0x54c4c46c04438699288776c64968ed8c88f80c2c4ee324661614f192869dc066b0f1325aa321334113ab58091f50e4b27)
(k 7 10 0x4c91f50d2b92a744944c91f82c053ab5132232959cd4e41422602a75a925132264ee539f4227254668e2d51985892d0c9ea331312b2b539cd3b0f12121e2a4649521dda5885b8698cc84b580892ac458a0a49642414875ac064e163194ac2a5199e9198ac4c3e8d224ca75ac061e8b)))))
(br 99
(br 68
(br 137
(k 6 9 0x3ec0525474575a6277252171d7bcc411669ab602495ef4d23e62856bdc56b169a0de45ab4a9266632d16e4655a7b854ab65a2d498c2c45adc5895ad315ac52a6ba152569bc699f456a2e9315)
(k 7 13 0x11d1328ec8c14699969ee69cc4219ee51a462b5a7150914768617e7ba6cd34c8919d85b8793dd8a69de48a2c48e8aa3ea64b618a147437bc3c2fea66994691c569a4751543c9424ad34f469a167d3b562216a329a91216875689326ca1a16875a8519ef1d24a28cbf3de3a216bf989b434e17394cc044ed624f44b576954c856962552471d928b70d2b12b5db19))
(br 138
(k 6 10 0x226ad1163150b4891347d253eac42b516a11015888b509a449543191135aaa45855a1a6ad8f8d30fa56c4e6228493ab456b4e4a26d272629e96256b4e02162a117656cc63299)
(br 145
(k 6 11 0x1011da96a3a5123e5d98a2b4b176cec5094603eb15013b692ad3c9534d23e80858c05164056abd0ad8584dab44a9471d8f8bb1a6b19288faecb116256bb6321e44d97aa324a27c8b9eac60299)
(k 7 11 0x4bced314b10d356932f701dd0e998ec047698a1a5431dac558c64569322b456a66022b454b163226456c04568ad4c95319a69ec5e96a21c591db1956880ad4438a1bdd0b3b4b2ad48845bdc5697f251eeb55087d284bd14224c38a1c43a267ba6e02b51168588b7684dc4dee3dced69ab44aebe256a24ac76d4e3254ca385aed3221625576136ad7ba64136f789ad55331))))
(br 94
(br 131
(k 6 8 0x18a5496b1b042cbe874c8a70fa9f23280a2e46bb091aec98a330145880ac44051546d0b43aed32d3)
(br 138
(k 7 10 0x1a6a10bb53b1414e4cd4d765189969ab434d4211622da7495681fd52a762c4c53834d428b29cd247d232d7272629f84f6436b9db4d33010e25686b5086991f5d9c4a10d38095a5dd4d3f21e21ca35dcc5322270f10ebb15a50a8d4f19)
(k 7 10 0x17669b14908a78c869a663b011461f451ab6161f4a994669ab57614e6927e44d1628cad69a66022a58a49c44d4f0f04cc66a6bb116d32fcc45392187921698ad132d3858bb34e3e2ec27d4558976990a35da9e321f4910b59c965191462ec6b57516116a3539a42ecbe34cbb1ac489363ea8e9a1ac69a4ea38ea660323)))
(br 84
(k 7 11 0x98c144c4e6415764c4ad5186348498cadeea72464492b0f795a26623dd5ab52623dd5a9926210f9ead5425344f8f743cc6a7628c514f0f053b1662f795c4c56829d7669a54ad8f8b55085692b1b34c8295a29d2abb98864a6c244c91d4e65da9d8b0715a5897609598aec9692ab14c895c3c8784cc8c735da548da1eb117656a8d4f19)
(br 79
(br 93
(k 7 11 0x24701246953f42367d9286d234991c445676919f602d31254887d0fb2311f3eb4d92c51234c898b4d0f190898d8891f4c5a68c5202273013ed75259dcd412a998d919244fd448b112241512c54984dac448a542c50f9a9fa7d0634ab16472b)
(k 6 10 0x1231015b87d5895a8b15a495222c4ad3e87d192a762c6c808a76292526b012b4c53ec3c3f51958843ac66aa312544dda44e02569011192c98a50892964993ec544cc8c92901494fa43cd562d3))
(br 74
(k 7 10 0x5b94e69853b1577191461368ca1669a6577311625d933231625b94e45839a9d92324b769831c9458a2c91a9c995dc1c48c45c1d622455a0c68b0f644a0e735384184f49c1d3118a9888324e0e872621fa62c1ce618c9991a9d772b)
(k 7 12 0x2d43253a5a91541c83b4d632513a58c644c841e6a4da3269aec41cb2b74e89b28c91a0ed33b44962a919554d60e9d13441d234d89dc552341da67d5892311398a0e93a64328989653626cfac95ac0469a4634e0e20e9d5f849cfd9ea03391018e90176a656aa1)))))))
(br 137
(br 99
(br 89
(k 6 9 0x892c44ab14588ad62d3c808b556c7c2c4589270f27a56c064e8590f2ac94a7a43e56952b58a47c56b150b405a67d)
(br 138
(k 7 10 0xa108b225425d101588b1518f75095a6f119405322c4b5315129311617e8ea0256bdd6a17e8ea02934ca6c49cb709b5e95ac545a5a285014948596ead0ad928ad45b15ee9105e8895696327162c5458bf2b45f9314cc2c55b15ee1464fac427d6227cab56a24518b1918ad37a65a67d)
(br 145
(k 6 11 0x12947c45b145ac2c22d7a1fd5a4863b0115a58d6a2f4992d6029b0b12b58a08fb1ad6162f4b107f42cd35887f5e96b3d47447d368598a2c4264febd69d76027d)
(br 152
(k 7 11 0x9a308ad3ac2c136ab2d532548912a44da655af715a22cf734d330116e5595a54b1407f56cb53227cb508b1fd22ad16a69916a1116998085ba842dd224d89b4cab4a97b89f2dcab122ad2a58a5f09f56869c955654843ab4b52a4de25a7b92f3eab4a910b43ad5020faa125a7baaca92027ba16b54986d156ad0f75aa6d6e89)
(k 5 8 0x7d5245a87d5887d2455a549bc8ca4a34925488b52a63a3150b404f73ea4c7b8929b455ab522b7)))))
(br 144
(br 72
(k 7 10 0x859daa108b2657b01152c514242cc22d469af6022a58a26462b25db3121634ced988b734c2f49969c74ed8084794e4fb4d8b2305fa2c7baf43f94ea9508f7928bd2de021524daf58b150c545850ca451cfec58d8a914298adcc58790b4cc1f562629bc459fda707)
(br 62
(k 7 9 0xc922a83ac44faacbf07727e4e24b273161eb30673cc599170f348b12c92726cb364ad44c827e02b1202bd918bd4049f42e2a4048d13b0b59a8c588a35e862a0e5916267079266be8fc05662c4b3648b129c9194729e9aed22a919fd3ed3)
(k 7 12 0x3245196b3117e5e8d34fc544a942164793258a5a901325a70708cc054606f3b6174f202649db5f69acc7b9a62d462a2c2f602a314ed39188fc043f95249c809e68ebdd164fa84548f745b162a18b290c5538fed38383faf45ea8c404a745ad4538a762aa6629b)))
(br 149
(br 105
(k 7 10 0x50a9cbd2663254eb309ea53072a54f2f02b4b29898aa9538a73150b599bc55848b155242cf75e86d1574cca78084c9644493301324da7d59a3c55c92274c52c47696243368ab48844aacb30a619d567d2466613c4e923571524955f51cdaabc154e9f)
(k 7 10 0xb30bd5f87d3153f1b0a3c9cda49d2223c8ca7cbf99a2c0a13162abd4797ef70a7628b314e4fb14fb0f2368789d2c4a7459157b847c9c46c3d66b52161bca72d6361bc8f7b91b0a756853ab62b0f22a98bdc3dd7a4f8f73791b3dcad1ef2d53b1522a9))
(br 94
(k 7 11 0x8122cd3166a32d45487baa491a8d4e4a4c545493c04f7458f31ee4588b50c056a9b0f78087bc0485c55462c4c50519bc7f5687f4fc54519154c5233fc05a67d26291a0e41c58ab4c596a021ee45c9ca12b47ba167d3162a910fe13a3fc056a15b152628ac05161313fc1e364041f50b5691980c543f89b24e8b80c8c4fa02b3518910fe7d17e8f97def53)
(k 6 8 0x2d493a2c8ca1629d1a2350b3ea8c4fa0229d92768ad0ad8fc04c91460c6a320a88a4a6d4ea7cfad3)))))
(br 142
(br 77
(br 128
(k 6 10 0x13b3cc4cc8c4c8ad69a7c4ad234593f48d4e1ef2b2de5229e3247c8f8d395bdc9fa05234caf44595a12b7ba161f643294885f25d421f48b246b5448439471f24e2fe7f0b48d32c7)
(k 7 13 0xad14e4caec9f14e3dd6a24e5d9a70517669a545abde56222f79faa42b5ee2552712a5fcfe163dc40aecd382af40f754ab491926a11115f9ee895a849c145193149a470b4c90b2d4ad76b1c33cc782c947e92b152255333f31e1719))
(br 67
(br 128
(k 7 11 0xbf192b50ad1768179a7c154ab448409da895684655a9716a3f8b52aa25423dc85902112b54989fc2dda5534d32c709722e4e135aba4f5134c31cd3509193b4d34ccfe164cc31d436352c4cca296b634b94b5d88ca8476a658e550ad5d8a16396b3f8facc8c94b4cc4bcfc69bdcde2642667e6d1328ca5c8cacd02bd)
(k 7 12 0x25c859fabb27c829fa20616bd04c913050892d67f0b3f52e0ad5ac2cfd5d946b320a0895aa85fa0ab3113d449da1429315aed4ccfe16c70cf3dc59b4c69b1e0b2512b7e867aecd329e26438bb67e27e995d8a169946b327e9aaf49f8ad76b1e1719))
(k 7 9 0x224449ee5fcfc28e16cf05fc2e561470b63ab47b8c72549a98ef78789f9a69517ec785cc41762dd122ddeec787c9433e522fd322fd3e3b43dd6e85a2442eba10b3ea5e43290ad7b94605f9fc2d7e99638275434f1465fccc1a6f7a38de2fc99bdd6f291ee216775190b5f8bf56a657b01)))
(br 77
(br 152
(br 131
(k 7 12 0x23e95853a56161fde69714129d7a244ad14ec94a96a0de5399e9554c6c2fccf95845932bd0992d52676cac1329585c86c648414e76c6c8b9a89ea664227ccf95a56464d422ec72117a54a433f79aec13d4a437c7e56a727a95aed2a0bea714e41521629bd520d254b144caed7ad3)
(br 128
(k 6 10 0x48c918324995dc85a69f0bb28cd32c88b146a734843aecd328d32bd25616a76d8c5a93276899a8d4c51b4e3e266461553f06d49a0a5fad48f9465fbb616c7)
(k 7 10 0x12f95b1c4d656569e6a9112548b53b6362432312390a56a73b632fd0d32c669d4c2a5764f8992a5e7212c61269969b1c4b85ad8d763145aa4d8e31ca97b87d24263a6454a9da72b8fc142367ba7ea75d8ab2b4bb95895a54ad23e8d8bb9f9eea712782946b5548a32ec51952a71055d94691a64b1a3651976b55e92320a2b65b6b01b50e1b57f6349a46b515a2dca316e5a9324895b638fbb58f0b)))
(k 7 11 0x7ec4505146699e71520b4118e8aa0a991155095a415155e8ad63ad4456564f8c52b51563bb44c8c776c64888cf31c67c860b25058bce2a23c5a9fe46678ad23eb14f9354550516afd14682ab4ed1321e5db0b48d8e0a1314d31514262c8c42d2e67a468a91f456827d2648f92e2662a42c7f91ad57b01))
(k 7 12 0xed2424c8bf484ad17f315a8c776c2c147319aa430f15a33c9f3e8c75a95576c4462a424ccf32d6921f4c52b57a63856ad553151e68888acac454cf4ec861f2509d3f4ed5a96e5f848d154e9dab12fc22b337e9db214f885ac49f88192a2aad1a62c67e34d3f909314d52185bb58e252b522c5f855d3cfa17e7b9656b350b5a49234cc557b01))))))
(br 98
(br 137
(br 99
(br 69
(br 68
(k 6 8 0x16e9b13622a96a22b1489b44f94a27d567d02da0455a7cfa4446f2dd2222e4b5e6815249da2e55d754aad)
(br 140
(k 6 10 0x1114bc0da6094b4d8082062a52deceb4ade74f0a2d4d4d4ae1f2514540a468882068aad2174d11e79cb54b17)
(br 60
(k 6 9 0x2c4af14534cbead26c5696e2b5e6b3149404d2093a6c04fac10ad4789595b330f3a7cb424cfa525233982bac928ad2f2a4bce5a0da90d3602a5)
(br 52
(k 7 10 0x5295e6b15eb314d528bd50a3c17aa14783e97a9ed755e2bcab0eb5ea869e53122574bd5088aa5af35299408d9cbad5e5994a22aaf3dca6c069e2bcb31422455f0b3dc579665bc06ba9b0da2858219ca6c0566bf)
(k 7 11 0x3fa5e9b15a3ad5e5997e7d22e79a94988af7594aa114ab106b5285697b0575a442bc35ab4bf4885517a6b17448afd4217aeb0754add6b115e15d49abcab3eb044d97e3ccbe4ac9b75a44932916636896a558215e530af60966bf15e75ab49ba283ad42ad2a85697eb10bf588bf55b04fa16214cf35794956c545793956bad2259)))))
(br 62
(br 85
(k 6 9 0x1e4c12242f91f0f33cd3d6660d643acb33c9823ac794a8894fd1c17e87acceb3c9255787f2fd25505829306d8c8a6c84a7933a2c648ca93253c912a5)
(br 77
(k 6 8 0xbf27c569b43aeba2aabc8a95a454eb57a4459a247586759859d255d1d659c9475a1d5a2b50114956c954a79)
(k 7 12 0x2b4af1ee9f14a5693d2355eeb0891e55a22a512165f27285bac4695aa55789d92d3ed30f243d256094a29492b044f51992bad5e931d6858da5882da046f4484b3c9290f294a0a1e64b2b20a92afc1e4f3a2c648283cc965650e1e2bcc11e5e73d4a8d3092af1255750e795296718257c9425282cad1f0f0af92bcd26b3)))
(br 139
(k 7 10 0x2be56f70a94655a2728d57bac7594a15e5296d3ed311a2a4ad478ad0de8d57919224a9152ad438f340454a3d4ab31d63062215a792a4568f3449fd4aab05e8f756cc447c1e6730b56bad02888a92b47baf6462326d2a447c7f569e54a9b)
(br 146
(k 7 10 0x3dcaf14a5695eeb12257444d34ad52b4c4a83ca1d4ab3232254f2989191e48952aac2455a578a52bd262bc47ab5a62bc448f2439e6a559895a9e8cabdd66f057bac3ca24ba122af0b7489129b0f244aac79a965a09348ac4a6a6c3c9e6a50794a91252aacda13ed32ac488a53ca6d5a53)
(k 6 9 0x52a3c56a0c4394a4fb4c21d2a0f28752acc3f9061e5190f244ab25d4450e234792254aab0a936912528a56986b1ff0b5981528f82d3d2f758ad2a4af0d629656d30d62bca6a9656b308f54bae826f)))))
(br 89
(br 87
(br 117
(k 7 11 0x9c99c53c81a43479e89cc2c46c5e3224e56832722a682a394b11b4794854ca5db0f1171867245e321c498a05522329ca5b1714b253cab4988ad53c53d2540cf6924a52d14b398b88ad3d3995bcc4387d3b438903254993d3b55215b254b54a51c8ba0498c851ac9)
(br 135
(k 6 9 0x1f5263254e76a77212520f29d3b6426b13b839e68b11e4588b498a524c92d5c64c1cd623c64c1d4f2b)
(br 144
(k 7 12 0x2353d2f44e89d9c964494634ed17468a749492ced174e845a0d7a27d0176c645660e3d8ce126854188d29b17809e4458a722ced41aa496a7a529013e822e7b4f29b17263254688109dc2e7a4da35dac9)
(br 45
(k 6 9 0x92c5482a4b4b49c9c879a2d25a5a4f2b12a4ecfa0932b53894cae4a76894c1c30673018bd5c1e72529c234d25491148d3b40bb69220e8b0a9838957fa9d25959072729389f0f33946c062f45)
(k 7 11 0x92ce4469166912522e564ecbd8188d8bc648b8459652a46b0422e92126593e9022146146b2422d2612956cf48d4d9e4539da2b41e55b073cd16a90a722e53a54938588ba049325627e0e953588115279a4c7992653a34f62343c9927d4d8809927b2528085e9bd5b071368c8795686f83bcd1608d3d88ca9ced8583c9f537492164f48d2554e4a64b2b12a1ad3e1927d4dc5eae49)))))
(br 105
(k 7 13 0x42cc9242ff23ea70f67589cc053613a832b4c90529e4a9569927b13614b0b4599c4d9034859307a7843c2c2b53a4ce0a7b20264a6dfe6f14a152ab296562a454cf485852c2e9f2b05e94a40c2e9e494ed7fc65061e5071db1926e0214922cfa52a24409d6a90bd3e9e55a27a56aa43e9e42d852c2d3b22cda75cac4a94a22ca73b5532164a3c4d8fa4649b8b8a39f60614a894e82ac7b99a1d829f)
(br 96
(k 7 11 0x6d5f88f12a10b2ae56673eafe668b0ab24c952044a96255902a73e88b252ed43c3c116812ac94a4c399129c8ab369194a61e8f3ec0c8f84a505a7a32831054092676cad1e5044996f2529c94bb61eeb)
(br 84
(k 6 10 0x415173788f19ddb030de2746495a5f47bac08f12e9b3395879275d64a5192566776876bac9d53c3c15a99c2c7b41c75bccde484a529e6495a49de6eb47852a3cf31473794a24ced43c1e1e8b)
(k 7 11 0x2dd250bf36a421bcbf14a8999a2c2949ea72949f64a2532512992d5cda22c7d45c528fa799086917e3c892d253944512a511627889338731033911e33a24b67d99c0c1052da3c672ac892728c8ce813e9211133914fa6c654b0f23e224414cf2b0a544a32f3378f32b47947941464a0a8e5bca61eeb)))))
(br 105
(br 79
(br 129
(k 6 8 0x2145ea444a5daa912556b2445855768929b47f3e8ed2c52289304a69191624d8897bc96765249cbde2ea5)
(k 7 11 0x9b2443ded68b246369227d064d34da6094d8a8910fa48d1c548fa48ccc54a9e0a0c1a08a92f6468f1da40525a0dfdef2b1223b5423dd52152ff9889e9164dbdced29e4615229d92872bc5090246a6c465627d8a91926c2a6564dbdd4b21106326764d8f70a2b266260844d34c17bdaca61ef3b2ac3b4c9988892a54a9b338a6983010be56848ce48914d96a62a94dbdcf717))
(br 83
(k 7 10 0x1db0124431b24438c9244c6a907f8391e8b0244d264a3c52a46af4bd2a10243a3d2f20e75a46af54cac529924e494a03073fa5e23476ca5193252a235112625298275ce4a2c6426c8b98a0ec940883c455317)
(br 87
(k 6 9 0x7d4949194a75bb44960e7594b2b14776aa4244c6454eb958959be82bd129485524960e15aed52c0c64a2276840993310f64dc8c46c1e0206f2fcc4a50c94e51aeb41e1717)
(k 7 12 0x2ba829bc2447f8ba044152940c93c5cde3fa549792f3791140d213fa2c294fe324888a53ae728c9fd02294810f653529379b606ad1162063de568f7685352976c0ca79ef2b23e7bc5cdea91221ef2b548fa0ad2465e6f15248a3c7f458259fc58875ce529489526f8baf417d162f5018ba562b52114b03136bd3f82548b3c9532112a5e9532b0c13e8ad52c0d1eab))))
(br 87
(br 129
(br 117
(k 6 9 0x9cc149c992257394b60a0d2b111aa1246528b12b9794b2dcc994c9494c5c2a67a928c996887992a391c4a9526497652ed)
(k 7 13 0x1213245095a8b2f44a52176aa44592545c54bb536910c92423264a8cda43265b17048d264a2b65a276654ae428cd351655a9495a5e949110918dca5da46521129489932509188993170a93f92513f2915294c4522ed4d92545c54bb55640454ab480a322a529389242a5190bb2956929809292a53e7f12b51cea2a5294fc848ca530f24a2a65a3b49ba76a3a7e529145c1c959da252ed559191db294e516c1))
(br 139
(br 117
(k 6 9 0x3b5525e896a730b15a64bb5029b1218392d79a2c5692128a9528a818c9926112a40a526489b905a797a4b50540c2e728d)
(k 7 12 0x46a04b6f72529c8a596a630b24e5e952464859ef2d495027b25a938ad41e964c52329507488858a57bcac85c643dcbe3254aad21707a2a2c8890120e9f76879a2c79aa54aab17a549da55c4881ee72852450264a34255220bf39465025499327988a6a4f01102488f288a4e17e7244552f791894d1464c8408681a2a5264a3450464d2e5a15aa9a2c460e9b))
(br 94
(br 117
(k 6 11 0x26c489394a5367d29228f0f548acc552d0ea1bd232922a516532b10648c84859e749a78b124498a926906f1d45d4d906a9aea2c292694594920b394088b08345cf552a7)
(k 7 10 0x41d154092754d223dd529b22a272913d85d55827e2a83ac4a9a4e9ca52914d9f44acf648c8d4842a4ea46cac3e9233a9522430745503534da9ca2a4293a1e3dcf3918488812451e53bccf61a45693e42c5b79d144fc8479c3c958ad24f4fa48a91a536918a9292450f2828aa620bf4543e5205b43cbf458cd4c548a94f8a948c860e8b))
(br 144
(k 7 11 0xa51011223ccad3723079123294d9414ad5707216949daeb0754d89d5380c6c94dc8ca528e4f61eeb76aa417d073e9da4949e8aa5894953d2557522649f449d2298a46ed4da7c838914c49e91a1f48da6c548893d8588da6885d8e53074d9150b27b21707295560ca456568cd343269eafa8f3d07524652a3c1c29b3908f419933da7a8f0b7589b1933117e7b2944f51987badda8b)
(k 7 12 0x59dee8316260aac1ad255096224b57515921648d252648b27d48a6c16c2764a96a44794d84b51759137298383dde72515642de72d5288b1162dbcd8203cd164aaea7b292b20f29394a8f0575a5475a1e28a8790775cf448cb448a0e23cf6575d6ad4591b15a8b24c3aa2a83a6ca29ec48d5a9ebad4ea9)))))
(br 85
(k 7 10 0x695ec548b97a8186945c1c8ba064a57aeb0fa4a97a7907f22ceb8b81fd3e889f4a53ae06890a5999397585d05999c44ed222225db174f849afc3ea3c1f4a5479335fa2c9f81b0490a628883fa0cf35285f0833f91eeb1e6a5458f743c95b0443e57070f74fa6c87bac8fa5687a95daa9)
(k 7 11 0x45a6c488a793683a4414f4d3b5230f45bac4589122dd6bd0914d92f12256a3c8395a4d9054a53a43d832525260bb5d6136eb087b0676a502c6528f75a4517031ee14b034987bc5c2054a3ec0d36041529a6add230317a90c5490824e529181c1d163cc7ba7c8b45c3e852cadda45c0d82bf))))))
(br 117
(br 131
(br 89
(br 146
(k 6 9 0x4e91b050f340c642bcff5da1e7984ecf652790814a4690de2acf23050e7d9e84aa7487b0443aee964c4692969f90f2eeba7d82a24568875292a12a875d9212552e0f28d2955ec9)
(br 83
(k 5 7 0x730974091a43aecb286b12a6f22e9ef313182a420812c69f358c84acf443aa49eac6530f)
(k 7 11 0x1db2b14145d0f1f27e1bd413b67a82ca4564f21bc87a2d5321049c3e521571511f174a4f245c94bb50e4ad1782db44851e23e2e11f3b3e91717719768f314a54552c93786f23caf27e8ba32f30af8cab51737044ca61e4650f079cf632485471bcc9949f69e10ebb24294b26661355dc645d8898799329769194a425cde47b262e95)))
(br 83
(k 6 12 0x79af40b2b10e649a464228ed30f38bd94244d390d3c21d221ec4b1bced24e56734a97b291761e6b18bc649a93522da64cc9abcc415214092137b4e9e1d4913cc4ac7f9db3f43aece6a9)
(br 93
(k 7 10 0x1ad0e4dbcc1e64a26b1940864c5d292522059325979171f52590c0c9487d3caf4244ee0ee4dca443c65daa91358ca524a5192428c986663244995f2b27697a53039292b253037685312957c0c64a3294bce2e95)
(br 87
(k 7 12 0x11927679c941ac283254c6a69b64c5c908929e4a9a45267992d4942867a58ca492a6f1925648c86068b079a2cf21f46b136b128250cd3a7a4652bd256909214d8204651d6ba47126798ad3ce825d22a90a8e3ce174f458c92b65325e2fa6e9b8b817e7b2976aa440cd3948b198d0334c2435358cc6819a7294886340c93878819a66b959192531709394c95e695)
(k 7 10 0x95a2e952b4488912b4f2bd12164916192538baa445953204958b95a0a99bd23295e95b2428b0778fc5d529b0fe2a4be40cbd568b112969a541fe4b030f2bd08f8baa5e60f28b0932f9e6095a9ca5daa92f412aed9481d9e49592c0e1eab19248852c3c4d871256529145894a668b5e92112264a333312aed25e25e79569294889d12a9164c9606b7)))))
(br 143
(br 135
(k 7 11 0x3b5529317a2872154aac90a7a242835e9254aaec9583992679cd6325e93d126952c449c8552a71214a5353c962465294a91507d64cf4b1486824e49ac6529539414d52992844ac66725250e7ea9305dab3)
(br 133
(k 7 12 0x286bb34c55af420c47d267a589194a8830f2bb1a6c990acc21ccf9f9392a5295e89cac443aec9ca5af3598d32744eaec399a69117a438ea5d922a990a9c0979cb3d62244ab2ee422c4ad037dae42a5aec7ea5ac90c1a58c125d63395993919c4b9eda62c5e71704f49e8354853a5424642a969844844ac6724852d64a5c649a6a9272c1598a511eb11d4912b58eed)
(br 127
(k 6 7 0x1daa92f429d7abb07da495226c2a50656bb632c71760b13ed255a5ac8f24b216489da0c9529c96bb632b3)
(k 7 11 0x2ec52b1cb317a678bd5597621c4399c8f59ccc19ea92f64651c959631994a9c14f2b698cf5492b069ced628363834d06254b133ced66ed1361229dac44e4cf58a6da619e9b25e5492325d6283638831e63cd2ad3538ed076d8d8e295a7393cd561e68714a48a6721102908a8a8a818ca52955d887087294a2a063294a544e54a64c8425e7212f3912a5292f1930ac56717))))
(br 83
(k 7 12 0x87cd42056642cff4ac2b6167fa1f3d54a1c7fa1e3f52b22ebb14f76c3d022370f3f47f94387a1d5321145564b27f92b45c2067e57c2c91bfd7629f3545c8bbf5e62749abb4a9a5254e4208139d0c79d3e6b3d87a5476a1e7e84a5fb2b4a823e472b10648d9e79c5c4184e59e832b4f38bc2c3ce9e95c3d1642cff3cc60c3d664f487bb40974595bf552b1)
(br 89
(br 127
(k 6 8 0x1625f0f258a0c2ec87a3e7a9510e9da4213b0f2ee7b251a69e82151e9526ea1a568740887a6e95a1d21548972869ba56870a94391e4bced62ed)
(k 7 11 0x95bcc57881478a59088f1bc79906a558c5c1628f27a7d9d88120cb1255e611f3b2b3299989d9e73d4864a484568deb18bc0c9fa9e05f58d6d37097a795e1e4b147a0e722bc3e9e49f93757a1c22d1eb156899a2e791572a5da8707d45cedaba55761025f2c42bc8ba2a5458c5de70b0b148490a943ecd5062af3d4a8958b84ed2b47a868325695768ed26b3d4864b0f))
(br 149
(k 7 12 0x162569e68fa78a545c20d62ed7e856c942b53621cad27ea8aa506ed7fb1c499062c606cf15b4089b33c16521819ad1612d3f47d58d6ccf4190f3f52a20c20eb6fd8b92192abc3f47e95ac71daa9978812a64224aaf43c13b5b92bfc8bbf42a5fe87bb52abb)
(k 7 10 0x15256b1c3b55242d039cabc4ea2e1daa9256160de579ee0640c9faa5febb2423b476c2d8e254569e7330af2b67a4d643258191731c45d5f0320640d8ead07eaa4ad63bce6e8f1e6486163ce0642cbb31c908f24a963033e856976102ad3eb1c2ecf31025dbfe7a90c0e4a31c9098f0b1522ec17c873cab58eff7685799e8315ef31630312a3cd025494a589761ec409e6d39bbf62e9b))))))
(br 127
(br 89
(br 140
(br 118
(k 6 9 0x12b12b42e7e970ad4052d8584acfc41d442a4aa7b95b1c568abced0f8590f54abc3184b90757a54bf9d90e27e95a1d52bb29a42d0e14a3da021ed76951768720256ac676d3)
(k 7 11 0x2ec6998e34d3e8785313a7b5d97c21da62fd3a588f2832060d70f4b98e27da60799e9fa531ed769504aa432b578730b6908bd58cae1e1024ad233da5495a1d76a713d5d93b0f33d14b2107d2b676b16981f4589835b9da7c58a7aad43c3d87b1faee065148195e5d98ebf12e63ac42754da3c865725))
(br 128
(k 6 9 0x4ab1c4db4cc12bc539053ea749991f76895aeced176609a641cbf4ecceb269246254974144b95a879992345490a0b33a49e4588ed908bf2543cc857611a76c855e2c49da9a76c85a6c9)
(k 7 11 0x92882cae669707d3b6561e55ac727685882a253e162494f349568b11e425ced858979dc8592d3040d2489242c924a7912f332993d276bf266870d3649523cc842a41129db5a234999c14f6bb15a2173f64892cac95a42c9579334949292590b25a625495a4627c9721e66326427d3b44689521d5221d2164a9c4ac829355fccd1208799cac1e6572164c957707)))
(br 105
(k 7 11 0x23c2c53e569769b058ab44daee061f41b5629b4f8ad63c944f88f17690a6d522b58eed13e478c717a6f1214f9215e923639f4ed4dc045287b9633b2324ed93214f890bb5522ec9b177335e87b24c8326d8f1f0bb8c8bb6487b26d5226c5dccd7b07)
(br 93
(br 131
(k 6 10 0x8da471906399a46c91235384453d39a46a764cac9193305399882cce4b2b449230c64452543ccc29c1f4c69599a472164a7c9a9358c92127a3892b2b10e21ce73348d4ea90a9538792a666bd)
(br 143
(k 6 11 0x3dd232423dd6348d1b4f97a20d0b48d8e7d0c94f98f2517a63952294c705364a7d7f3306364839a4749183190c6c9958c148c91c6443b253e3dd052664ce6260a1d5248c91d25191ee43aa57aa7)
(k 7 11 0xa717a13b215384ec857f331212f54e484c70d2bd4dc8c3490531cf224a9564cac5497a13a5292b258189d1e42952b25152ed958639e495a464f923638275133d486072518e46c1fc8d024ac8da432354bb5361da8da7c22656c718207e893064b035f93f17a54c6c1ece6255823047b255532b17a30451492bd4ac8d4f19)))
(k 6 11 0x1daaf10753aa447cbf76b1c2a5da256075399ef2b5491b405075eabd4e2b51914348cf30163a6c2473d63857d6d2b13d4855e4f47d63a6c5798e60afe4b03))))
(br 87
(br 131
(br 152
(k 7 14 0x1235d2aeb309191af479a464f96627aae9db350911d5163ecac919db171a52a246bb34d7b291174097a9083ce2e8110290acc48616919e6bd539572f4d317679a9ced17679c5d2b191766987d3b53e1db5743d2159b2443de691a560b343891a57452570f48459976fd2e9c459cdc919e695976488533aa5516484699664ab3e2e22ef31fa326430b24209f2b2edfa731925d8754ac8d4ea9)
(br 162
(br 84
(k 7 11 0x4ac56ccf95b4c3892af316617667ace464a52124659d3e164a52d19e95799114652181a2cad897ab62214c69a6cb367c5c4b5298189bc0c4daecb391bb42ece62c65d9674f12b3a976738585d8e72d2b5a626a511bde62f4bb0f349a543cd361d52b85ac646a7)
(br 140
(k 6 8 0x9b88b58af49a935698790f28b5ea541f6062ee4685c843cd2a2cd233cd7a2025dc2e42a720690c94798809ac816990334cf3589033cd7e4064317)
(k 7 12 0xbd91a9ced25617b419188b40642791e62570b48e424ac714860621c1d47d2cac481c853e1014951a7959891a061bda65f21669a828b9c4a75e88d2471713d9597a48a2c4991a34cf33aa9c4f8b324c49bcd827d10b1456240cf307d4f90ebb34d225910a489a495a46a09230fb0ba78959e68d48e2e246699e681a34b3929e52b29)))
(k 7 12 0x1fa39a2c8bbb4879354fa1695aac4ad17a189b14b5e9ac2f4929da9131a2e0fc4718e569591aec4653e5ea4a26b4b24b3f0959ac3d16f3048a1f3511b488717ecb43c94248ca5194592d25a7ec662e176649232d0f2488795492b29768793245a491d765264a464b0327e40519095348c952c941ee4a454b67d12aedab88132479252649c5012528ca55fa4a50114f94a32952528ca2c4abb61eb3)))
(br 128
(br 89
(k 7 12 0x56d2c3c92a5fbcc3b64292867ce41ed1b21254bf8bc0c8c8ad2fe5250e430b24a465e62548b8593512b290f341878bf12a9f8bcac4ad822ba8bcacbf348bf48593310694a879568f34690fa084ac8c3264303928952fc2fd0321768952328d1052fe7228b212fe32810ad3f54a4d42fd2b9aa967214b21919e49097ec98bcec4ae1e4a4c94850517a7ea72bf8b890ce51911a56b264b27)
(br 129
(k 7 11 0x14b215149090f163190b5a2e9b21a79211ee90a5f4592cac348795683cc965615645a94c124b2318e408fd459e69e22efd08b7e97ab108ba694f91c86328f03cd3e4245dee45ca1c8492a2f450c9929db270409e4c98b9598c846a2c64da6434f4b890cdd270b18c8fd536434f91a6c2ac838b92176845bf582bf)
(br 121
(k 7 10 0x1a62a49e32bd17ec70a724e8b858408fd4ad15278c84d96492b1c53af40d2bd24e7d588f231dee8b8acac40881568ad3089f254257157ba051a25440840a34d22348b64bdc4097abf9892b1627ba6e4f17)
(br 105
(k 6 9 0x18e5eac4951da53c8433c8f959da0cfa2cad4f0b27616282b3e564ed0524282a349586ba7c9c9d86fa5a6e958bd0d29526e3f4ed90a0686cf4d8cf4c498a554f17)
(k 7 11 0x22a2f45154f4a97a838784aa0a7ba340c97ba0d1b438b8f72428b2f495a54485164a97aa72422057a1ee90a362e9b91aec26c935394376839a6cae9fa830e630526a79583f5365f95d24efd95c85162428348c23290d3d06254b191a2ca75e92312748d365fbb58e2ec2059e9b0952f69e19e819ca0e2f0b)))))
(br 83
(k 7 12 0x5d8bd3b4ea508752f553211768d9e648c5f9294abce56fd13512b435d89e92147c2d6653d1779c3c34c485670f9592b918255a72b1770f79879a5443cf340937246599e74fa495b10f4ad3c4ad0e7f3d1528b97ab122e5e91779afc09254962bda7854d3440af65629a499d50f152bba1c861745)
(br 118
(k 5 7 0xb31762a5672309b90c6d0f1365f87b419a61eca1aae8159850c86630b)
(br 146
(k 5 7 0x59c3c5f8f663a422773d4864e27a5fa044a656954868b03)
(br 139
(k 6 8 0x53c79d9d2f2160f74581cdc8182c68b5b79a3c7e867bf65e14da7c2e4242c7ec8c4eda651616cf58a6c17b03a2a1e253457e90328a20c95a7c2e42b315b798bd81931484204f65ed1616bf)
(br 62
(k 7 10 0x6392a5997631d2b79bf42cde70f03cd249ea55664f57a2f417b3da2a54920bd4192ab3878bd27a952cc4592ab127a8190c2c908b14869a484bf29a484bf5e9e467ac68a2c48107b47d1dfa1e6b307959d6c22d1e3dcdc2f4f233d624ed02831430b324dad7a2c44d8d68169a567b03)
(k 6 11 0x24259c8c4acbb2cc47a9a5ea0e4287c2c2561e4ac4aacdfaf30bd4a97e2cc831acb1254bf1b8b3878bd1eca69549199ea6d1420e9aa5908509625526e690b19d99e79a95fb03))))))))
(br 82
(br 157
(br 131
(k 7 11 0x25a80a4a8c99e4dc0c4597ef312b4a90f5492546606ab0ee4a9da17f193243baa66a1dc8fa1e9527cbf9581fe5e5f9194acce2e07b8cd6492cbc45e5a9283ea7e32bf81aec4657e0cecf22d0f5483f4ce87a1c8c896a55929f125bf864c951930afd76b3)
(br 128
(k 7 14 0x8ba5c8b0c16797f0317ef32564594f2fc24a774e8479b58245cae06ab0fe2049510f0f22e818ed3dcb0a826496176cbe1e7727e5610e7ba0c959fa9527e3e45c97a431912a90b248187f8b845d34ed909e5361e699a7c183193264b03102818a71722e1029b81bb57ebb17e47ca5c3cbf3c845d3a76afc9592a9097ec9099a1e3e879175f9e576b3)
(br 140
(br 129
(k 6 10 0x19e3f91e95ab32d28aacbf44f92b6789bd95fa24a53ccf419e69b21096cad164d847b1d6633c36a6e9f26c4facda6b115b92a2e3ce6620d824b4ad6384195aa6d5c92cad76bf)
(k 7 9 0x34d3f55c4588f699772111e6797f3319e4b8b3638836983dafd7717067638d32ec8fb1cbe242d31a6c74783caed7eed054a0c9555890a0c955d883255670f16627c8facda64848f982955d8f343d16176b399863acc958b341b4c31c8754aedda10f4598eb31664a93e25cb327c9cb3d06d308741844d6d234aaee2efd))
(k 6 8 0x45d252ba31c5991ed32a5db0b0ed90c3c639a64e5215d8b399854c8459ce5da5245d993211665d85997da634cbb41ce62efd))))
(br 147
(k 7 11 0x2ccd3043d8e93152ab34ddb0b15259bcc87867a2c7eccd2504d916b15989b2b57f17818ab34c56656c718e21eb145acde7190ed6380f2ed27536bf17ecf818484bf9c9e453d361dc8f9592531cc15fc0d56182ab04ad628b47b1de622c22e2e811a49aa4a52539505fa22d25569e422f2122ebf3ca756701)
(br 84
(k 5 6 0x45d4d43c919e63ce66fd1e6679213de2e7ec7c4de4234d1722d0e22e67cb45599e5dbf52b07)
(br 99
(k 6 8 0x10f0952fc8776c2c3cdfa3ea668b82cd7f1776c04256464ade612b2b3ce1e25a9506d5fc5c40bb61719)
(k 7 12 0xcf5352334cf314d0e6875d9a62ec5da2441da6c91766992d99a1e2acf37ec652b2b081699762ec7ea1683b4c9210e96a9abb20ed364c84798c1558952fc3485fc0503392242fc95798ed09e95102bf85a1f1901ac6d53bcc9694d2a26d16c95d825e32a722c8ca54f70812563210e3faed930769c5c326168384a97f1721c45d7ef312a42cfd5fa24536020ce36a5a9583b2576b3)))))
(br 77
(br 152
(br 84
(k 6 9 0x31cbb908c72ecd38292334cf37bc5c2ecf334e0a2edfa485eea70cf45a3648576638a77ec64255a64dc33e5a958b81757669cdc6999e95458a19e691aec4899256b4d4f07)
(br 105
(k 6 10 0x2ee4679912508b30d2a712aed8fbf444c14484952490222ced1ef175092318e59c7c2adef173492164c044885ea2ebb2b4a18c8f32eca114e91348b344890a5490acd9307)
(k 7 11 0xa714f45adcab11241c4aa430b64acc828f7414ad8b8ab8ff1714e3790536af4d23cd2317f0b17afd8c88092b2568bd5c9ea5b2183a55922570720f57256fd4484abf4b1c14f70bd9f90b3cd23459ef010bd27e0a1e69f5f8894a496b252b0748aec8f881809015987bc06461a45982fe7e7bd0c5d916b340c5c47cbf44bb616c7)))
(br 128
(k 7 12 0x48d033cc919ee11e79af59ed3081a5d566385596335699f4639e61663c9927d0f264c55a691d04466062433946490b25a725091b1cbf819e617e8110248d62485929710556902c7598a7bdc5e8bd1b4813255a599bc7ba7c2cd1a50d7acf69c5c85897818679e4ad23e91ac5a6ed)
(k 6 10 0x82b4c192975998e415a64444ac16827d1a679c9469a16ed045e56b31168bbcdfa3ccad9f45fc5c9092b34d625fc960719)))
(k 5 8 0xc72fc33d7f030bd2b58ef312e4f895a06ad478928b12a5da9720282a7c5ea3e3ed3)))))))
(br 95
(br 137
(br 89
(br 87
(k 6 9 0xad11d8095a991014c99210b83d155a8b0ad94c942648180885a055ab512724b192d880a053622e4cc8440ad6169d132206021f5924555713d80c86322841ee43012b456b2616ed)
(br 99
(k 6 9 0x1272031922a33915648b522e029b0f20ce8760852947172665a1f5170b1824649b4c9013056a1e6795092d3064a45a4c2b5012a86d0aa5292b2d1f42a916ad8c93d10e464fac14b4072673ea2e16b1)
(br 81
(k 7 9 0x22b192dc19c8b304fa19d2d52c2c8087d14ab5a4a069b0a55b896a942b516609f6162241174b44c044c52ac94dbb48c88b5b90104b2929c98d027d29616404a1225051da8fa32859e63b48b80a05369d)
(k 7 10 0xb12d480a7422f074e8b52029d0ce871821025599d3a7d858695b83e95a49ad4484b58585599cfa9d93a2c4581f632b1404ed608ad15a94a024cd012ac9c8ba4a36a421025b29667192dc90855e3a33d765244529475da22ced112b580a6d3b03))))
(br 99
(br 133
(br 69
(k 7 10 0x949f51d1232d1193e8de498a37fd34464ad4789322428e99226bb6150c5421c69475423251d4548bc64fac115a47501244ad3f84a9b4c13a89907d255465a9b44a89cd74fac1498a12acad0305027fd74fa3253648a8d1331)
(k 7 10 0xfac12c4a50ea808c144ad4448f3528992d47d60a84304894987d2b489528f750e6614b799fe2eab1924494a1d46d1431522447602a54c90114aa11ee33a256a9b1012843e8da1f5827506d4d94a30494a628a99cfa89ae88a9129127644a944c5ee609f6661d431a262ea3))
(k 7 11 0x4954a9328c6091f44962ab2025191607d60a4cb12242b6623c95e6094b0155c9c495261f49345815aa550c05571906d809437b8f70b52663b015291f1165ac042baff4c94a296622d686f7448a50f73e88945a841272950912b525628d270fe40a333d80a6480b262a9b))
(br 129
(br 96
(k 6 10 0x92c6cab0ed88a0a49636518691f5163dc4fccc9ec055727126458ab52adc0fab124e521560215458a066719)
(br 82
(k 6 9 0xe255a329d04496ea32ac4496a2053a9b92bdc2dd46224a12b55607d4091d51c94a14dbb426e765b94301)
(k 7 10 0x48adc5ba6c1f5ee99893ccc7f76aac7b836ade3646ced3dd3612676c9c48add16b50f75b88b488933dced3e8ed3dd36a304456a7d142aa810d3b555ba451609d458b72713b1911691518409326491d286c976a8ca48b72c90136ad5375b2362b5560aaab517294056e2ac8b2667d09356a02af8c8b516a2d4448fa50d753b290fe579295abb4ae902204b216b6916b3d478ed16b3d50c053707)))
(br 94
(k 7 10 0x99c6445a8445c1c4c50107f50c6c2643fa862af74dad426d0124294c2ca9845d4d4e8bc660e49cad4662a24f01093a062e4c96b0b14b22d2b11517d03534da9e62af16e7b8912860215f0116e4593250a9e622b493840d26167d2521f6a62444da167da4a84989423ec662aa3)
(br 139
(br 81
(k 7 11 0x3dbdc8081da894f9f4569fdef270c1296031914d4c4a58083b4a598a54224ed988833cc44cc50152a05ee9b0ad768c925a811f464a451225491102488c915a7d2464e8b2bc225022648976992f7988a1204951da2331d409f582113310fa569122b4ed1131d9da054b0b)
(k 7 11 0x10b0f6204a5061225027b85bdc2747f9383ebb5111db27458c17b91113250bb48394a9557aac3b516204a54e8809da3b52a202ed40c1c1024a9d52785a022d557081256032776cc55e16a89294409da294ed5acc5ee9b))
(br 144
(k 7 11 0x29d0b40496bb41f49b4c992f71daaf0f3499013b55613230c2c3ccc2f74043c9014cbb546a5236232ab26c4cc2d5f0711b2524cbdd362ad3a46452add469f1194c96a15e5a8fa76c2d42136994648e9224ec048c9f493848d2448d86162744f9f632a18a8255014eadd190fa0fab599c2e0e2543292a1949526d469907bc2e3a28ddaa12be1d616768ed3487f24c3a859285270b136ed4cad6628b)
(k 6 8 0xfa9d3b476c04f7464129a29db6d7ba6c4e98230480abe3249c24d82f712d7ba4eaf858f71f494c1c98abd3695)))))))
(br 128
(br 129
(br 142
(br 89
(k 7 10 0x2d47ed9c4c8992a8931424c9ad8212aaf99c4cd5d762256b2b0a399881216b52ee7e4650b2de760995193a5ad6e4e19c79112550cebb1329d2d656a506b42919409253b4d20fd95a65253c8939ace620440964715aabc938b52ee7e2af3b1763f53a5acfc4e8d692c9eb624a9d2648b09dabbb444ad6569b)
(k 7 13 0x2ec9126c5a964558c96392b5a86b5d863946992ae9d2d422c6d5aa3caea6a40a853628c56d16b72164996f6948a2425576559422acb523c5588b31c9549a865614235a144cad45d9269557b04508892656a2644d48f45ad522cf232205122ac9b4c85acacab18e9b509270f32129e326b7350f2909193266a9f13b3f9fa4ad3b90a6a771924c9b45189d4d8afb4a04d6a5))
(br 147
(k 7 11 0x22e9a9544e9a491089769fa1254dc5eb6a508b7e9da4654ac11fa52b3c85891459735589d2d491295362949322c52a6d022d49117acf1daa5304d75513a7e9da1fb35488fd3b5826790b26c7695aab52a844c9462256a22e6f2d53a2044c9026b24d5e4948b8992264a9d145526168bbf54ab3)
(k 6 9 0x8f2cd3b3509d4d96f251da4ec84608b328d5a29a61121a6a653b1924a9aa32216ed6091746440ad45ec8566216ed25490acd4a24b514d4fd4648c90b768957ea944649ea090b3f4ad95ace8aaf)))
(br 121
(br 87
(k 7 10 0x262ad47452a0e42d193f6564c62e950fd5594f11e1fe3a98d6e2e12a4c96249bf6564acb52568ea631785b1c4547b4c83da663a45ca70f69998af4494bb4da7623b3f4848ead61613b2528a8ea72990852068a1663ab59594b2ee2eb3)
(k 7 12 0x3dc1b532bb0c714d63c2d5a242bb31dfa1338ca7c49576b39da945e88b8bd5aa6dee22f0b09990853cd6fd42c20667198ba945989abde2e9b5191909f4cc844d5224654a4d898a952a22491232a514a51a6d031727e1325acfe3e55d3f0f28727e9b8bacd764642ee2e28656fd1fc6094245d124c8992256b0b0891433f85a44265fa4ad338c88c91317264b585a958f1d))
(br 133
(br 87
(k 7 11 0x17b632628392a132265da12147532949656a7b63a4c5e876c9d376394b24e98d6c5289560876d8e634f8ba8c1852a1fb27474a2a732b2e72112a8ea435d4c893ce62e4651d0f721768bd28a769ec508769ac932ca1450893ce4d65ac4e9db392ca044c88f4e9c56ab3)
(br 99
(br 127
(k 5 7 0x4cc9b0f69323e4e656938a892b255827b99acc90860bb63ea3)
(k 7 12 0x304895aa4c5096a15512b30ada2d4608e44a8e3a911662ce2e126892cd6a28dda112b504ccdd12a31420da894c8895aace3a2f4c91925ea2c154b59b52651a649a84c9ec6d49ad419cb328d32067a9a656aed98a6c45d5a242997e84092a17e4299225da22efd12630546ed938b52640bba89b4798b8897696ab316193ccc1ac898ba8e3aa5))
(br 81
(k 6 9 0xbd266b308b9899e19e8b5e844d2d3315b67a63278ba444584a5173149d7a19f4b0bd67a63278b88fa3b4b09d8b8992256b2759a6c26479769374ec9dd2d3319e4cc9d664ed3349c98a544ea062ea5)
(k 7 11 0x4cc2d5662cc83c84304b559c9dfe20e32a4d2249c93acd368b10714d4a4d84ce0eff1fe48937314588fc742670790bfc474ed52936488ad3b60e132a57ecc52a2644a96a0cf4b4fe3a9b1171db3f369333b4ce52d3316b3696b3f8e9071217696a671da8b96a1b5332d4ed9f9ee76a51219d92199bfd66bb))))
(br 93
(k 7 11 0x464ff0f73fea66b13239860d4dfe12252bf4cf8ec7c5296a2d4c62944c912b529a7699e6516b3d0998e9da954d85a9331f7ecc44a9321578bc648ebf54a274a2c644a932fd578b5153abc5c264b53b6762d49598c1d360ed8cd8dfeb30d6989668f9221673b474fd41c8c8fd0e71951a624d48ea6b199dc5d4a47c41d3ab309560879224694e98dff33)
(k 7 9 0x892849524a8ba744e89b29512b51274d85aa663dc9dfe8b044a64aa08e7ec745a86b8bc9d4a15c939ac5a9db1f4d84c8e28c8991e5367b7fb1c529172d50249d3220f4b55c2d45aa64f7273587b1fa5ac1d26af)))))
(br 140
(br 127
(k 7 11 0x588b19eddac717b1b24228cbd8d8932cca32b58f0b13a4a82949d388ed4ac85666382653e4c52b218d8909fa49c6c3e8c18f890a95db63026495a89db633dace56bb0c7598adced2b07dad94a4ed6660d3c0fd1b1f6b60fd4a4ed664dd83255d94311641cac90856d357660889294c151d3e1703)
(br 87
(k 7 12 0xbb053bf52a5ec6c5e98e8d8a3a649497aa795a2e2ccbd1771783bcc5d89d13b534187b798c151841d8ca316250c851620ca2bcca3098bcd4f211063052679cad2a2874f14e830831ed4e1ed32f322aa35e9211762f49d3b6433f5988e92a1168128d5aed63c2c6088e893a2c965228a8ec5c294c151a434f858a28a58bdb492cac4c9822049552d3d7703)
(br 82
(br 129
(k 7 11 0x4f8ab8e8b31f6769d256304204fa9d4194f7995a4cc4e89aa249551d3c2b4a34493b178ec2c479333f44acf39da3a71598fa3cd274758220c9f4741f676f351b3ca18fa4cd3e1f495a79252871710ea7ccd121c4ad2544f95a275126b13a4a89d3885556acc53e16999f676bb)
(k 7 12 0xb31e6c11e62cd1785a8c4ecf38389fab44e9f496a26160733ce2f070614ee5a45c898e92b1e5db0b22e95bf52a03ecee67072669d9faf34f82262efd1e609a9c59f339dc1c4d5454869e7684aa726d1db219fa670b59aec5d9e63cc255e72d12a9dab4255131d2767995a146898ec5c4fc8e0be819c8674483daec4aa8e76204950ce898ebb616c7))
(k 7 11 0x224ed09d2649595aec63bcc1833345899a2e9fa541c4893695a22c769b52ab35d8ad112a12558f0b11212b0b33d8222420d2555b04cf4e840840c95129d1029911236902ad1824088195a55770311746e4e495172ae7ec760617b0b17af340d463b50311d76c2d8e40c8110340a742cd029503527c3f6a651a24da1b48da048a91b53c84fa24ced4acc5769b))))
(br 127
(k 6 10 0x2bc99a2c1a53a4195a57acc226664c525136319fa42c712169aa226399a56564cd25236858fd99a56424852b2421133d7e8899accd66bb)
(br 87
(k 7 10 0x15b2d1929a9db291671517a15a838b9670b1e68184caed661e481967290fa59b266b2525227a952b5764f51722ead16725798ad24ab10918b951929111272956aec56bb6064849f967292a6799671728422b49958952f4b394ab6174516622c4f52995a544f5294aacd764544a97aa712a2b47d59aede617456a2c26642768b198cf38ba54799294594e4caf4485322657676acc59ad61731)
(k 6 10 0x4f967150cf3b60627d032cc33d669b5dc94224264c23f51245dda9527c1ec8321e16225fab3079a64b53e89f2cd122428b86d95a6446d219e891969dac94aa6d7731))))))
(br 128
(br 89
(br 87
(br 137
(br 118
(k 5 7 0x7da491ac128a4a606204a589b4a68a8da48b521420a344291a3ea6e42c9)
(br 83
(k 6 9 0x48c28a3e8d28d64c84a4a4228a7b469a629294d14abc8617072920fb390559ec850f5ec646496a2f4925087d254bd8c8a4a728122aa2b251a235a72b)
(k 7 12 0x28d214c94a4652b1d1025298227a9926d927d08bce5021a74145d92ad22e4ac4096d3212a49d3e9990822d368ca048ca6546bd0bd8395a0a1abcac4cc1cad8584caf4ad938429213eb2536b502055ac9a092b57487a0690b2449e568c936c74c88d09ec84fa29290bcd2946b242c95a990fa4695a815aa4c4ac35947194c8389ec8d2056a9d)))
(br 149
(br 74
(k 7 10 0x1f4ae9fb3126a2368e49d1492881a2c64ac9195658229d172b319409645748e4764639a2e92891b3c9d509a44952620a936389f204a521eff24a8bd1445eae90c75764759e79090a36ba5764a18e5761f599e894cf416bacaedfe8d1764fab68a3fc9f07aae8c1a296c216d6aec844d99ec78e891cf5fa99)
(br 130
(k 6 10 0x234358a75754794a844c4d645cb52b68a8114e525594e982275426908d9082052143cfabb21693a4d0e34c5ec9cd6990cf268a13e91a4e95a79)
(br 60
(k 7 11 0x2ba8d10b55cc743eba7d2b45651d408ad0fd31e162ec4cb3e1e7dae83e93a56c3e825153910f4695ac992cf48b91543d17a285b1a64db1e3b4b11a28a8e9345d8d67d0932ecfb5d4c82ed32529f44ed768d2764b21)
(br 67
(k 7 13 0xa13242c86135a64a2a328111a5e9a44c94a0e2a55d8bd539cc7e89967838a344c9927d5da7c29d7a4655a2f45d8de8d11a5e9fa4d1fe19c631ad020df0f5e885156427d081154d6ad4c843d0ba2a32cf5084d61e639f583390fa56542206a29ad0233c5e95a6b4c8468faa726a7e9ad92b5)
(br 53
(k 7 10 0x2143e9293d8d2a116a57c16acfacc2e72274bd34a0415731a1441eaea5863879f56a2055ac90f61a75d3e8c9428852c898a3a93ad57a2b28ed1502990c95293a508590fd4289dbf4fac95a8fd2f41ed7a5a93440a745ac9a85216698bb3267a939f53321)
(k 6 12 0x6929d2546b3c42cfd3e87d5287d0fab507d308b3250faa746b244e82aa627b0a751e8aaca626f4683db3d4224a9d388939fa8b1167121449cfd236d6929ec9a27a4eaecfa99))))))
(br 131
(k 7 11 0x1424c92b212434b2ae50e42f312a90c8ca59fa256430b12185a46ff17645e9628e49696cf2524fe4a90aee0633c24b514d67ea1aede626b1922e564939fca43e8a12d51b2185d144ea1642c7ea33033584ea049913d4c94a1c4691325946a1c4969624b4543e7a791fe40c142da1e504ffa2881265fa955d8a1264a4a6a870919f5424d54a7924a4661ea28797ea559f3b)
(br 133
(k 7 13 0x4855d2baa72069f8c990a46ed06b2c835a0542124c1284c93ead4485927681ad02590fa46b256a410950fa4a8a38ea475d277214c87d33c9d272bd13940a64c98b8c97682147d35b256a9b28a6383e8c23cca4639471dae84a51d35b256a0a364c75da273058bab4476862b66e12b3f29c9fbb6b25144c98eed9e94d3b446d164319)
(br 145
(br 81
(k 7 11 0x1e433d1a5b0d28b0794a90a264fa6b1da3d859254b6358409325b1acfa214790a74696c34a2c6b2985a94e8130446b24833d102648f2ad04caf4d624e8ea548d1159da4e7d6794f191023493a23a8ba4f5b0995e993373581e63b7f142575214ccdd9e9b)
(k 7 11 0x43cb513233c992f5025b11650d3211ac924ea1a667a27a4ecbb3ea663216a7d21469a4e99132768c920cf44e90a55cfa1a4eda1a6c5293b49d594e8ff49cfb1935c8423b5b31d365250f31d5a4ec9aabb0f13267b1e7a0fa4694c468bb3e93a9b11a4e8bb3ec6642790f247532164ac9e45e9a4484fd2da667a21e63a6479568691e490a3a994d855ddb213f43b642ff27b2716750e7e4fdfa63c763295))
(br 129
(k 7 11 0xfd4944d66ea19a64dc84769921acbb568a34dc5c2b6cf2ee2f190ad26e2e1a69911ac92d33d0d61db699ba6e4259c5154d90c5c90c96333b232466b2494496b70f9e88ca7b3b1269b90c9c132b5938fd3c8d331c9fbf52a04735c9d4627719b392704ccecd65d8794d91c2659e730ad3d84ccf4ad358a34dad6871d)
(k 6 9 0x5d8ed8ca433b090a0acf4d9051368cc85760c9b095b45a58572cebb132205675192acf9dc5ca4867a6cb54964229690aee2ef3)))))))
(br 127
(br 105
(br 118
(k 6 11 0x1924fd331d1324ed622ecc7276b121e7f19025e764cd15335890b0fa2734934ced471f043a26671308727434a547d588695083190e8d25592095348fa2aa7a530d22a8fb191dc63a6d3321)
(br 153
(k 6 12 0xb148444d5b9c89baed3f3d0b11ad323c992ad10b2ed2e47c1c4567a829828924258890c2c06f35963215e85d82a2cbb838a48c7a6c4d05449a49e8bb8391544d1287)
(k 7 11 0x4744de772109d2c64226cad9c913130f264912568bb9d97b2309e9be4620e6f2cec71458ca3a879f891a76530d22f50e3ec649b10e91c1e422473f246c7123246954587d2567721aea64518f2448792255a48d621acb123a9564891b1d334127a8282b677450fa5b1b56212b2341d762c4a39a923638589574caee4325)))
(br 93
(br 133
(k 7 11 0x5693b3310263a644ad074c854cda9923a7956899475199ea1c3698e132c12d683a2e8a2bb2b879072d6aba0f3d99a543b66a48e7ab126e5163ea309ea3aa6d7d6741d16534264bf6b2d76716a4b94f079f876c649b4ac4bc1d3b21)
(k 7 9 0x4551f4849e91207946d660f351079e87913e28e9a89069aca43079a81bcf2a341d361b53f55cc7139b39259ba8c5353d4c89d76c86332309ea6c90a1e8d1219fc64a64f453860c7c306bf0f43a34b59da53643193d89accc4f5373f4860f2b))
(br 99
(k 7 12 0x12679136a3242458a34da645b8b74589922d3713056a7a2263a87414498f6991db192a9051826b2b44496a829333d12644d345292a4650e4cbb4e24142d50e1e53222e0b274fd372b0874a94d21d5a10f2b087609171399830512875a83ed74ad2434d0b12a9333c96b2b5173d2465a93f4cd5d44c7532146992542650e26487588874acfc4a9624853f48ece10e7b95a2c5888951b05db0b)
(br 81
(k 6 9 0x2f4a55ba2c908c19a89d07d9ab04c613b2516734a2d6f3b2ae9b23211930676ed22d6e275371314e1a44ea25da24f3d3b5216488c93334a2c4d8a723c7734a757a2349526a7d13976a6a89465830b)
(br 75
(k 7 11 0x133264bd1325ea0e8b041e665acd67a26aae9556290cec9b10f28683cccd28c86b4c8932666b254b109cccd2593c158227a950a1cf61e3b6428d163271079fa6d932b11d64907438c949c76d5cb50c9959db0f2868390764cce7a0b734a54c95884ccd30726676adc83b26430b)
(k 7 10 0x6b95a64b708ea0b3349656c120a15960c153ab52324c87723cd242c5b5b83254f2b42d6a4d513125478715384aa3ca73ecad830f099478999a60e0b3211133343d6e10ec95a92b23a476568ca0f0b24a5ac9c85a2621c829ec3ea3e570f113448878878ed651311b0595898c4d0583ccd828b))))))
(br 82
(br 93
(br 157
(k 7 11 0xa29fab12934b48415a6d588ed90cfc588ed90c3c959254660e16b2b2f8b526c9996a555443e95a792425acfe3e1db2b4fc8ca6a5520e8b0fa569e61e8709d4489507d4d91b3f6489292a611367d3ca7c588a32c49fc94ed3492b28c4ac9b26c84954c858954b54496d2545189b359f4f2cf)
(k 7 9 0x4499248cf345cf29f0e62f88943879a5444a1ed21e6791e6873bcfc4cd3f52d0e4a89aa6d471f0b5959469092a2551240d2345cf2cf12a519e63b59e28c95448611546d136a32543b6167e84322d37214c836a8d212559331))
(br 99
(k 7 11 0xfd5192a4dc8c47d36254897ecac2269a5684aa65fa1464aa429922443cfddb0b1160d651cd5253c84c52185a6487d0426d9e52535ad847ac657177e8792c445c552556c9c12a993242a94689478f34ac4a90f0b2dc4c97e7e1b495954a59e4338f29528e3e2424aa6433a2440d23a09e59f1d0ce2b4894588ba2aad4763e15b415361f13)
(k 7 11 0x24287c4c8191d958fd9091243c8b08b9aa3b031038ec848ec4d92b5076c7ca09db0f9d87723e9b0b5469fa8913685ab59211f4c51d0f245c9dfa4c51d85a248192322e4e22c8b9e677191163ca6d9ea3)))
(br 77
(br 137
(k 6 8 0x1bc8b40c45a06b50892b4bd458bd16a1e49da0c9e3ea31262848e92699126b58fb1c3b51e2c53e26463947173b63ed3)
(br 147
(k 7 12 0x242cf09eb3e42d30be4799ec713f4ac4ea87038e825646a312ad36780f31d41532c7037d4d46f318e4ed46d38fd04274de4f851916b12751e12a9911ea32ae17e86d367c5c33d4633d036393a33c1f562c969c941f49d5e86f24d3223d1224d92b5)
(br 142
(k 7 11 0x16a936389d6988951a3c544795d89569a7c12a34d03ada166f4e92619244da4246992f85ac8e4b3d0ad3c9dd773f06d123ab9e53245d460f323246a163828dda991574fd332369b3c8296a089264b59fc1467d2d760d6254995d99f450792652afd698ed2d49933c95c14929da1e4ee0f29967d2d8e58cc70ba91a76d30993c8c98bd2d471f)
(k 7 11 0x85a5c678678fa8c1f44aa642652664ad4ed8fa460b5266a31f33c4499f3f85b1c25491a2f514f89967844ad499099829542d51221c950dea34c99e3e4a5411330527a82a42f315a5e92127ac74c92b2f46f5ac2e7ebb06b2ec82946cf8b812b234591742b3e0e132fd414509924c9db211499c8ed9d9250993b8deeda5a8e3ed3))))
(br 137
(br 62
(k 7 13 0x28c19c8b64ad40932a91b0328d1e29c5aa672b29b033b61ec1051c3c959168f9390f8c8449395155d56c7e16c7063a429918e8909963ab63e14976b045169290b245e93264a328395a449b47691245a8cc74784b2ac4493a7b28d3ed3)
(k 6 11 0x1db0f40c6721e8b23285a8c116ad93a322b456c7e16c717a469165a90b4654e2849522cb5224ba47d0f4988d6484eeda9ea350b76b04324a708960bb51e1841ee66ed29d3ed3))
(br 105
(k 5 10 0x4fc4cb3d170bb4f8ed17617370509330b12abb29e7e264a74793e2659f2b)
(br 133
(k 6 8 0xad095cfd8ea10f2369461bced39a642657663a24499da5689a9db3f54512b50a1348f216a933b5324cc498bb3f8c85d12a3e8ba369bc31ca3a5bb512c1)
(k 7 11 0x8cc7c478972ed3e2b2a1264b524e7e8aca8327a1a5ca1a660e29fd0d6a7eaec23293a6435a84aac78fcac4b9461131719f2b6389f27f1f5dbcc99a762ee7e4ed3f7e84b96a0ee6d2d5773f176cfa18359775706b609515d91f5f089608895a87ead526465773f0895ab3e5703))))))))
(br 83
(br 94
(br 137
(k 6 10 0x9d01f6327f3dc8cc3cb755b0460936a308145c8c91b2b3d93927b19458319ec45c6422e461f54b60c2d4613d90c1c124fa8e917a1c8cab88ba5cc495c5536af)
(br 127
(k 6 11 0x2c54b15e3692e46582a320e4fc90a1f3141e5623f2f26b074e6660d68c899d666b2f1ee3dcd6b726b072929c89d3dea6b3a8e4623295609212630f42c484d64752b23216a8ccc26e4685a8d32bb)
(k 7 11 0x28c85855918b215532bb0872561e43d2112afd9192326c09b34a2e9e87a2ea3858a324291a5628e2e692569979abc47c4c91f3dd032b0b728d368c890d0c9b4cc8d761329b286266464d5234dd4351abe162464caecf72328b91713321a18aba969595abde71d)))
(br 79
(k 7 9 0x3cc1b48d7f895a3f1d12a5b94d20e879abfe6612a7ba6d1d1ee41d32ff918a512a7b9199aa431d79aec5ae569191f799174859218252d931747d230ad2559212b31285832b8e81b59252ddac12de26d3)
(br 74
(br 93
(k 7 11 0x4098c7395d0cd3040c1cc12962ef31da7e9e612369b249910b48cbe8fcac2b4ed1f88b34cff174d8591a49957cc40af26e873f85899918a334c3263f3311952bcc608779fd0e2e50cd33dd2323269a864dcfc7ba472f10252a46af14a48cd33bc7e571d27e27666918530e24d9cc1335127f199788d8398e56ff)
(k 6 7 0xd313651876c4da6b713645c45d371d2431369b24899e61bcc9193136993d4749ebf4f31ee326c21928f89b4e56c1))
(br 69
(k 7 10 0x79a16b5058a0eff2961620e9129626b70d28e96a52848d3683bfc2cad4a548aec7f88d579314d879abc2be628d294ca1eca7c2cf334c8593669c4cfac909ba8e1630456a56c9798bb3cc858f779abc4094a5a92128d929b988799a6c12666994f79aec69b263a2323b5a6c111a69b262717)
(k 6 10 0x85a8c48d469b0a357b3c7e88e92ba2889a366248d46af64b4c3e91a34cf35684d9f4979ee3dd361eec957a3448cd33cd5ead0d390946ed98851c64698f74be5657936c913350cf3439467ba263abb)))))
(br 99
(br 77
(k 7 10 0x3fc4c84cc7dfe2666323076cf6863b44f53276a56460754795f170f28fbb5470b1fe4dd2b1ef438b8409927d22a993b63e23a47d2a45c9ea65ee7f23a7591b4c4bc91cf64e2bc8f14b2f13264d3c25e7952d0e3b03099478b5508fa32499988c98a86d294ae91e8b0f27d2d42f8f734cda22b5352a64fe124c908b64c543e87945a94d713)
(br 137
(k 7 10 0x8a86b98a321133185a2c3588f4651626299bfc22444a44a545a3caf85a8c2e91507fa3a24fa0f3270bf0b2dd22116890b73c9ac3c9164c9fd4aab0d63dd3926423d172315689488993248babb234544c9565acab8a855a87490de4f9575da6a24fad3)
(k 7 12 0x3ccd32bc53c37a9f2745885a9556216a55d9a60877f95f1915ed341cac50d5e42e0608b21e3222c892948785c744ae16af28611c3c954858aa8b95c9de614f35cac95c9c91a1695abda68f1da5583badc51a1c8ea94ff5d8a32524c8409ad253b64e13976c2c7b7fa45a71f)))
(br 94
(k 7 13 0xaf47c8f91791a6c69c4c08b69946a14d95e42d1329e99b4c07f9186b23cde5bb4e274d28e40cbb34cde5bc75232903ebfd7645c1fe2622a81518a69b5627d6995f190839fde624649e26819ad361273fcd69109ca4ea9d6d032c52248c7b1b4fe9b12a12e91cac7f2069135abda61ac87091d5e629b24648e0eaf09cc2d06998a9a7e7ba6e4647d0769bfd7699)
(br 129
(k 7 9 0x44d361ac26cd68b28a3e89b8ea055ec914a23d0757892a334528727475360913d9564da844593623a894894a8f89adc1f47bd0e4a28ab18c84394a6b14a950fa26cd6810a54a903455792f10e6f2bca1a5e770813e8a3a1a6e3abb)
(k 7 11 0x2d4d67992aaf0da12e954d92257b4c42d1f4388ca1dfe5142663f1d5288b3b4790ffa2a65361e44da655ebb04d87f45bcc4f89b40a8c1ac7f27ca29463fa0498a5536146514d68157b4d9210628cf33ba1c7b95128b194aa0e1e485a8c8cbccee2c48588f9e632952168141a943f8990a352a063a2049998a6c919e648c41a952a20c9b40abd7717))))))
(br 89
(br 117
(br 146
(k 7 13 0x2953a2753e274ed56adc1198984fa347d9eca526113415124acb53d13d8c93d699f54e264691f4954e88d21f1326a8776b041e5a65456a608af226b549846abddac9079a58898294745d294a903089252793267b2b0ed4f87957d2cb5a561da9f099408f2afa5d45363b44693a7911227443b04c93ecf52109d0fb3da4a520fa9f64a566a15e7f93a76cec99840abc9f9dcf44c9334ec8632bb)
(br 140
(br 93
(k 7 11 0x234ad9fa64ed04ea05333e8a976cf4274fa4cc844495a768fa1daff9b89925d06b108d328879e8a90fa9927642a725225e7a10e4f14a3ea7e6615f0b4a4ff4c840cf49ecfc85c844090e46cd54e040cb5294c6c6998a59da7e2e4cd294ec96cd44fc5c2a5061b50e131aaa1e873982da64814fcfdda95)
(k 6 9 0x29c9fbb42529d5384acd5db0f10b4cd1676ab4499174d54e4d5172773f5893d2769aac4fa47c4f4aa21eab3316e4e92945dfa9ea9d3e2c51f29e1e0fb4515f2d0b1204fa53cf5e6c1))
(br 86
(k 6 10 0x99a7b2b01a7493ecf63e0fb3d3b657110b595845adcd311e2d55f2b25621d5269c7e931511644992295321128ba4cb42d592448549054cd144ca557622caf15f4b44ddb31)
(br 152
(k 7 13 0x2ee2ab50a744e52c12524997622abb90a64c91296096a44d2113f3ce16a8a2b0510554cf44f4fd6096e22d7b295388744ddaa11823050614f3d2aced10b3b5418f89a9531f43e7ac143853aec5a9a4ab22ec1828ab3b44fa1ec189a2499895a1e8b4ce5223e4f4fd94b041b47360b25123cc94c3c7e96e9f539291f494952a72522771f4a65690a644d5514a4c94f92957c5d76117969175db25da95)
(br 80
(k 7 10 0x34d62266694ec8421e694e85bc4dda22c99a757a3eca43b65613f330d35ecae2a09722d7ab129c9d908d316451c6f5ea0cf30b7769fa3ea7e53490a74543e8a7acc46562b254a93118fa420d6a3a1649a2c49ad434e8e34e223f5262247327d6ea71525bbb6533d)
(br 74
(k 7 12 0x274e269a9e3e2a234e3e226164b8bcb425a9734c8b2a5624ec8422cfa4ec445b9113262e544b7538bd20c57bcd1619238cec8b3eca412ec996a520a927e5694aee22ed093549121a434ac50b027d771fa4921648bb326527da792b0fa9f0fabb13b3eb26662dc34d248921e5bca487976a9538bb27e96b25db3d)
(k 6 11 0x60a9c60bb495ad45ab2420660caed245476c7e922d48b2dc152c187bb652550c12d49da4885a2d0f2de522d59269025c9d859fa4dd24a75d8a4c45296092944d927d)))))))
(br 137
(k 7 11 0x9595a8f10656bfc4f8a958856a3c9f4e92b12b2d0b74fca460c95db030932c4a73b48b5488ca953a14ebd11945cf492bb43b51a8c9f5830f0a742d922b4c915a9d25642d92a74789d11690ac464c2dfed322a4648c96b294e869cacf343c3eb254e09553cb434ca120c24916f353d14799932115ab58590b0204b69b2a50b56b25daaf)
(br 127
(br 93
(k 7 13 0x96a3e25aed1db3507d29ced4392a1da9510eb136cfe32043a2e9e53c649fa9e9590c2c9aa7a34c8d828ad2c4a4c1422e929acf62a25422e7a872930588843b4d359281f48769c9469a4a27aa945a5643331454ce7a58899cec4aa32bd9a84ca551990c8c22e660459a6673d4491127b4507d9ebf4859639ec844151a5448b9e843cf623334a92d2665ac455a1459ea6c9acce4b2b)
(k 6 10 0xad4ac4195b3304cc2d195e89a9fb2b4f933568589da44521496672b099cb52a0d23ecce7a90c2d92970c985abc588b1485331194cd561642d5a2173d2c592d3))
(br 87
(br 152
(br 93
(k 6 9 0x2b499092d2e8a50d3b4adfa0e23ecd52b87a1c4c8fb05032a36324f4613ec84a48ed8c88bc6479ca5825150f45c1fb239e89394cac91a1651d239ec853215d469fb290348e72345cf55295)
(k 7 10 0x3cc2d49595ca4959e67e9925ac2c649a652de62d52910f9196a64cf6564acf3242c985a9c85bb42d4d22f6324ac870e3214c90f5490f4142ca8a9651b21095a2d063cd0f4ad4f3d3b5422c69f296aba42f313d4a68a90cac9d92995c3d2acf))
(br 162
(br 93
(k 7 11 0x2f443a428d11a52c942f67a1864224299929f4466ca11930cb4fda88304fb490f3a3c96524a491a564657a8b1294852b4986b4852b5764699256798990e68191a9ca89233ce3269c967a95096a528ca4a87255054c87b22222e7a715488b264a7a7e8bc644a517491233ce7aa5c94f2ad)
(k 7 11 0x232f321e8aa4b2b1e68cc2c85bb42f4a185a1e49491a0a0b2b594cf65627a52e169579a9c46853cf57a2664a0248f2bd9ec64fa125a5a0a7d045a168390a0a8d3b49093e878b529d2595cf54242d192336509f4ae5a7ed441e4a9a492b4ee4b2912b459210d72b4c94e464d392cf52acf))
(k 6 9 0x2334716b0b0d61ad92ed25a3b65220c4ca2e710fa4c9db3d8c89aa3357929254644a64a8cd5c26b3d94a330f04c9f67afd4aaec2d67a4f65243c40d3276cf63252e4a4942a67a8cc3c8cbf52acf)))
(br 82
(k 7 12 0x87ac49d2d4495198184ac661ecf19e4555a15fa4a344f99e9b928892b467a0d2527ea4a6a7110f08ecf41ac4589da8fa1e11a614f88d3f42360655e2f2d3b59e958caec33d5215287b3d1629c4a90b4ad06cf698ed1334ecf3929333f63e21e1e224c94f94523221da73343cfd2a59e9504194e650f38a9f632264c94ac857731)
(k 5 10 0x19276a5c2a59ed310e4a890b2443a0a48e4248c126a32b4fd2a99192b54f890a644aaa59ebb))))))
(br 94
(br 93
(k 7 10 0x252910ba9192353aa491a6496a2a564b748e522647d8c88bcb51516e2873d91ca440cf3207239ec668a09b16652911e653aa4699e6256469998abc1e45663e9996853d33310793ed262aeb1a647c48d4f499689998822e6669d262a4fcd348e32ff)
(k 7 11 0x1154591353bac29c1f6927975aac1138ca528b3ac98a52137133cd234c8f38b9fe1612b2312b4c9531310b96a2a8cbcc4553154bad4eaf132578997fa2629279265d63fc22e92eb22e4cabe163ac265d69713222e7f8c87f94a6d62d3))
(br 93
(br 129
(k 6 9 0x43d6319048bb65216f299790f1027d9e92516f2914988a4a12a54976532f23226cf24952946532264ed54cf68aaf2924bc449533d88844cf4266a32f928952c49907f58c5c9e9f632eb)
(br 139
(k 7 10 0x1a72f0d3409fc92902988b13ccd3a484ab4c4abccb18ca943f9494c51923e8123ea94188ca945392f3b8311e4fe8179bac79834ed29910b50cd32cd251940848a8a5928a919a66b0b24ccc52a16491cc552af)
(k 7 10 0x28679a3f450d38cbfc5551f888ed8cbac5794f4d89b4587fa1d052254e0eb2f936935acc424a91d155e1db11495d626d0b7f848e525915e91a6446a1669a2662246b50a73b62a15543bb4a788bac0c6a78f891a9e62ff1319193148d3253abd532b)))
(k 7 12 0x75a163ad3e24aed819033cc4d8ed49c4ceb0fe44d4f31548a53ac47dd6262954d95f1714e45c2da9d5e75aa50369b24699111db197588b3b43b54b3b0af0de1128f458935aa46525243255f2509b57826c4787fafa2eaa5948ca5db1324a88a3222d62524648f2244b32576bae06b7))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [106, 120] [102, 104, 132] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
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
