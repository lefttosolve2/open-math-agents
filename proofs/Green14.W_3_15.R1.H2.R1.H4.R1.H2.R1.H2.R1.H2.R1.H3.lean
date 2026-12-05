import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H3`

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

def rootR114 : Nat := 0x40022000000000000000000000000
def rootB114 : Nat := 0x20000000000000000000000020bf080000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val ∈ ([101, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val = 217 ∨ x.val ∈ ([103, 115, 121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 123
(br 95
(br 124
(br 137
(br 62
(k 7 12 0xb517a7f1555e8d55aa6c5295a5aa04194d52ad9a1fd5a3f4329aa9b5aa441c5210ba5685138d44fe15731485fab921e48a22988812e4e25449a83296a8194a3b610f25acc5119baa49a9fa21e48cc552c917256890ae4b52b4127315cd44fe2f444ad53627b1d4a4224c6949563acc41bd3f55c9552f1)
(br 152
(k 7 11 0x2d464840992789d5521264890319529c4668cd5286d1e26abb56a2942fad453636789742eb3552891022052e0eaa9458b5295261461755357448fd1174d9744d9b522b90fd5c99a548559dacd3c82ac757eaa48d956cd8c849ae41fe3a76a056a3b5192a592951560f148902a711648a32245e293388811e2534de0cf4d4095d45cba89548812d49b9e4f12a224c81aeca448aacfead)
(br 143
(k 7 10 0x135489290cb394d553010cd5e8912bca35296a2d494c3c5299b550a32bcdd528907f1aa52a6d9a474912056a64852ca55295122499167e8891ec8b54840a2c8da4448af46690348ca4fead0914d926204714b876a6c56a3a4dd3d37aa4fd45840a2ca9a7694d55372525467a90d7cfeb9)
(br 161
(k 7 10 0x5e8bd335522054b191e22a64a15c8119af18c852b34bd2ca245199a4a51952876a056a4a552951024891220444922f18c8890fe810813c6323341ec8124e52f13fa44b2ad23215a8115a910a95e9da71948b8a444489b3abc64a112499028b08978a8c970da7e8f15ea6e42b9)
(k 6 8 0x2a49a936911224d552650bd488cd54894c654a7112240a4a2049194ae4928ed102cd94a549c8fd2b642122ad16a5e99a9b17a6695b19948a50669fd02ad15a66a466a59)))))
(br 143
(br 92
(k 7 10 0x2761fa71a4a4c1bcc244811e066d40a6c3f47f498418fe53512614dad41fd025b88bc65262768b9844ecdf15103034da4445e8645e322864c6a693245fa13ba89fd198a891544a8a333181a8c649da1f4714994346481d7c8cc5d025b87d204499c54a9712e4ed1d3f89b22c505d77d3784d92e5d2be7d0971cc7f81c7411c94a2e4f45ab50226c97092389fa83528879fa9722c4a9fd6ea9)
(br 106
(k 6 9 0x3ca941fa714b8b728d2ac919a5685792e51c5d4a25d6a810fe4b8c90ff315183fa5d6a891314d4fda99770e68ad4c254e717a1866cd49b15f27a7e7f9d8579fe0691)
(br 141
(k 7 10 0x4d49cd3c7ecc4568a9102ada78a92b6628b0a92969f030a52d4ad9a8759224f548b50fead0d240871194952b48937aa5173b0b716a2055a5496e52cb69e081569fc889d220c7f80aa6762b51919a5296a56adc20d6aa90419847554bf66353)
(br 148
(k 7 10 0x2041d3033796e91092465d2a514a29522bd04d94a6140d12474fd488ed0fb615352540ad438843cff3b0abc6663034089d9cccd11998c0d22ad101204a521e80cd6761fb1945e861fca6a444650238c74668fa56cc606a9)
(k 7 10 0x90c5c15b55888cd2b6033b1199688c9d66a4663a5844a8895496a56d36630305e9c54a1fc9156898c0ceb22a5460a52c74d46233b54824546c92f444922b52b475905454378a32bc46764463aa93288ed355f2a287ced0337)))))
(br 116
(br 141
(k 7 10 0x9aa9cab3f41bce25583aaad36cd136bd07520536b9119122fd4b84c4d3172f430a06754dad45e99a3366a28c2bf45669e4b54d83acc5fa0e248b34bd8ca942f5122242d112ab0fd489125111644af4de1d6cd408b55551915737528bd3352d47498bf4eaa9)
(k 6 9 0x14a5ab54b909b5cac2a90bd16a48c95316a9214c572122cd94d0c88833522ab14a818c854c44458af488af15d12336bf199b9250b520440a465b4f15255a525ccc62f03))
(br 128
(k 6 8 0x29613594d54949726acc6770f252556624c4a99dc5c1fc8b548a525ab9335021375f1b5222f448b34b22d452b345c96a3354a56adc534ba2259a56aa6631b)
(br 140
(k 7 11 0x2534b17a12555a52913591d174cd252ad98851a2456a4492a53551618e8b92e99a56cc62e24456a242559a2247f56cc66f03056cd6be4a438912bda38669fa56d3c3ad7e631b2525e8752f5594581d552fd2b6be1d45492afd14a54b34bd29e4a662ada98752f4172752f51747878cd15a8117a52d5a66ca44c4e290ae62f43)
(k 7 9 0x4d451d729b2dc238f13ea62a91524a47548bf46a97244481548b92dc25d4b48bf43e92998aa63611154d2c46d521d5729ba1c5c26288a256a4c4815c92922448ab66a2e56e14da7835a46971723a4a6633f4dd5303))))))
(br 139
(br 100
(br 75
(k 7 11 0x207310fd2db447eae42bf3111b21409213f53a242fd5cc4c4683aa2b318d972286a33f652f5075519221025c93b31898812e48d05939972fd28253a76871910f28e321f4815b931344a1c3ca34694d584a35489d1f45493a46b45417e87d13b3b8e6a70da3ea4c4a8ee7548c34948a507393a461a2dc751468d295aa3f5720da8d1434c51aa30fd2f8fd3aa96361b446a8c8ca4606e9)
(br 82
(br 81
(k 6 9 0x1c49508d748e924632890b210a712b8751c46d2fa4c3882b89d9ab450a4d51944894b449d13168b550d4686d2a5226b09d9cd1549935465124352225a8e9fb293550a77)
(k 7 9 0x20c4494e09eb90fd279f41d632d14993126288c34484a288c6486a32d141a74435194a9123448c93c455aa771fa389cd4e13c868891c632734988c8937493b8693d0691077aac8691ad53b81663274a2444a34e61d455a2486a324351968a7506af))
(br 68
(k 6 8 0x1de4c63248aac4ea9c1a2734e91aaf11540e624d4e20e7310fb5553139ba51a1724e97c8e9dc5c8ba215394e91b312222750a2e49d81d6e32a3)
(k 7 11 0x1d23a61aa711a214eea321a172fb47e429d119085346523aa35461f453a3446a8d521cca90a92dd027d08328ae4a2a429c91942a0654b453a23455a449310348a9c7a891869d48f8fb435059390581a74db3110d4889aa74c621a732625ca1a9d5b8d110af51230d54828e52f504124546e926248c351b15))))
(br 92
(br 82
(br 75
(k 6 9 0x6d1dc1f4bd908da7e9cc7e9214c5363e90a272b09fa7d398fd1c5069d1392163248441c05fa41519233413a4e293)
(k 7 11 0x890892fa6c5361e0ea4f999fa830611fa0eb4d3093d26b50d2318b0bbd193f450c42ccdde584858c9217e93d26236b695248686939017e9594ce324f41a74498d605939a4c4d94d54a241a46390931434f5131948f51968a14be0e2932044d9398c871535528aa243f440a63193c881137213447a852b89ca2a93224414ea8ca14eea3))
(br 75
(k 6 9 0x505014849c9fb0520226e4226dab4713a34adc1214ed54d1242fd828fd4657a931d2429aa3d5215e85ea6cb72a69a2331d2f5122d52681)
(k 7 11 0x26ca32742d51d40885518754d8710eaa3136b507151a152613ca30a31d2b2266735bc153a2dc519365bb54db310a3245560ee9126c4d9014a51651d1cea1364e9d56e274751debd49c54a691914610d524dcc63a28c9b6a89b5e898c74809a305136bdac88b11923aa926caea34088caf5050713460a3be3aa326d2689)))
(br 104
(br 82
(br 78
(k 6 9 0x12721a9b2222368a81964248469668a49e072909bb486326eaa46a244b88dc3c88a0286ccd06a90a7428e212675136499c418c6b94a1483aba7220e2319)
(br 106
(k 5 6 0x5196486a5a25ca346ca44b48d51a249e91a49e1ae9)
(k 7 13 0x80a2289203392231920228e222232d8c846ce466c4446c668a81091206a990f24696a19cc464714b90a5495e7a112611f635a047d934b0a72889f65a272889d24ce9a73468af25c91214a1a6673272206227490a5b1332b93339d359b291154852e1c5260d2272cd2c9535515293bee024a4a97a8b4a833d33439a35d31b252245d25048da2854c4428d534d24e23666e9349112673950e330d)))
(k 7 10 0x12911aa714682830a5d1514657a2622222896a9110974091aa3222af12eb794a543a9aa4d46d25cab94e891335392f19408fd1b43c898ce4da44a8d1a9d0af25e8e9a8975b84b9a6224360a0f6971314a48a4a5ea4a429c369a730734ba751aa9))
(br 116
(br 82
(k 7 12 0x27a4e69b01113114752123a28e7a25d7b190aaccd9a52cfb3487e99b4319b338c89b1cc4b94681246072914f5547ecf6e2818a92462a15538b3444aa6620e257102224ae9b091539cc3aa0eb71b0d6408913481d50248cce330d0792359a11a6b262bc880cce9a895481754d549ad22ab1022d4a34687122a8ea6a9ea534b3ed2225c8512f5b2424ba0446a454e24446a8c81ad512d5)
(k 7 9 0x10d3544a4ea4688d6aa9c11cf6ab11a4487a95b90a052e558253251d5029751af4226064b815d373112238a5e3625e1a20644a6c1d5224d51144a5daab523a4c66a5a48920288c549acc51a2345351b11868a32448d11a445227b17a88a255622409f3f3d95544ccc30830d352e910574ba8d02a9))
(br 84
(br 136
(k 7 12 0x25289a3e2264a252ad16a99a1e48a2662112ab46c98ca60226299a34a5a669129c3f4b54b94a3d9861b4d1121f42f632a508156cc652555318d9c44551b4fc4188315d6b4b9490f46e620727b29666f50ef988f50f29fcc6864c6362028ca1a69106a57e88b20c9b07d3991950506a52628ca26669d)
(br 128
(k 7 9 0xa6a6246ca48a91ba694d94af49889d8284ed0498ca48da534d46adc1ec89559134c653352aa87922448bd4a53514648d352e0e24486b56ca662812727e88a3f5ea26c83156489ae9a15d1b204e22527110294d35124cc8d2247ea5c4ba6c8d94113e667ea0d3aa5)
(k 7 10 0x50ce64b2dc7a8bd388fd39a944c51a4cc35a454a295eb0d12a7a8953d54a2442ecc512ab122ac83588b2fca6620d779448bd47413d1d2f54a146ad98ca4e2286b0a949723a8691a56cc5ea8110258438bf52e0832484f2f4e36108338d054a20c8b14b0f1025b91209e8352cce629d)))
(k 7 13 0x97334a5296ad15a444fd2b54a29a56a942756e77c441ae66d5b49e45592e11aad13352c9e7116e469fa669649387b2b69666aac3596e1d4b738c0d4b2917a22327297352aea5ca4aaa3f3352c6477a6a5587318d4e1d481354409aa8d2756a0790f35b454919abec46cc446a331f5694d414d5668a72ac9b26a4da5d7a2acd51aab52662b4aea3093a06a5ca55aaf0e226e9acd0af29ce6455064da754a89))))))
(br 130
(br 104
(br 82
(k 7 12 0x21e2229b99aa43b512a30e2970a38f93b8a899b34ed98a14325194b889518a3548a928c931b24293a3e8c84acec46531998ef9dc4499d0e5222aa34a4a946457946ef9b8464ee81d7c54d4e367308d5192e49d294650a4448508399d35530d0e2a69334290d4187d11f5493b8aa243b8de0ef43464ae855188c9c49093d34a152eb9)
(k 7 11 0x3254e12f19262691f63be628957898b244b9a44ec4451b458f839a346998a2546950ea4b90a454970498aa544ba2a8528677a2546b923e46c2e63f4d0fb114483363f4d19b1111aa343c8dbf52e0ba889f44dceacd8a85d16e64a1421e7b224ba4550f4350b43534fd25286c4662a9))
(br 100
(k 7 11 0x2de4227622779217da545289d3ec28d125292f1f909e2b910a24c474fd38a1489528ed157214452a21495225114ec6414e9d25478aa52e24e3be771152c34518a7252145aaa191f4ce32a34a87892e7d1568691194a555212b3b23216e518fd5410a51498d50a3613aca420d721046d0fe419452a3ac513e957454a74498d3a2542247d4e98c39972711574ebbc4a87d4eaa54b31)
(br 92
(br 82
(k 7 12 0xed24e9bc642d31f388614289320c7d8eb4ccc2858cd041cc548c6834e88fa25461f4774b842ccd0343c2a66719133b38a925ea681c7ce210d42a6c2761d4859993d3a931fa87a5cc33112607338a2a9321477a254608fa32571a50a3b9852e097a995f5353b77893278c6851de278c67d20d3b210ea27506274a6aa51301)
(k 7 11 0x1273b09b379da0fe9d5b8afa747ea528549ccc8da7621851a5423e7f7696e5851f49a74a3152322f6425ade209b2a6771f808a326d2915a2a47d2745daad649393b8a82887f55cc28b1365198e3eed98a2411b37a2d52232202989d56e8b4e91b51bac78881c9cfd9891b4dc49de29897493a328fbb4d21418f8fda9c6c86a323f6628fd0c4293a38a4e214715bced2697))
(br 84
(br 128
(k 6 9 0x275d72725a4465213b119389d0972961b4d8fcec53511335124344459b29759299884ea345595594a254b330b73885b9651a448eb948a9a254b1b)
(k 7 10 0x4dc454a54ad04294a1bae6e2a2a59484ebae36710a52de66a1a1a266a59b8abab4fd4d44a939448e2a5a9cc42764e9ba92112ad8f929254890fa9d2671f9885697a8d9c53724e8d8892966675a76321849894b370a59993375a761b1112944a620c73125e1af1))
(k 6 10 0x4c4b51292c8faad0aac9e764e4296ab3b8d8b53345aa966615593cec26a9daa8ab2754b333586691677cec88cce624ec9addd5f2bf1b7d8b52944e95a5a94b5315a4ea2c51888a74a59d98e3f01)))))
(br 136
(br 157
(br 84
(br 78
(k 7 10 0x27a7e972628923f152823c5121064f5054b3314a9888d2951d454349155291b317a8474ba8b0a5b0cfe3e2ba8eadb3177c3ca5834d5440cc60211b3152c22e37557a94152e1a475277786322ca094a20c8b31d863eeb)
(br 68
(k 6 10 0x3c4568ba5291f3a57a711d218e62405310af1f8d9250bb313a556494e978d34a18fa2ac579885e9bc458fc571a29898e3e9288ea94bd96a51a34bd74896cc5df37)
(br 138
(k 5 7 0x1370fe4c61ef513146a37011164894a14e3fc6d3746ba41f4913f83fa2c45a466f1f)
(k 7 10 0x44d1f569ea3ac55a95d25345a94647cfe970c2a51418fbae1b512c292a3e52e924950d3d52e1927d334244953dab44894e43d333da366219a46a5ad13d44ac354a11a8fb4531494f5435d72915a3d51a102ad1748d21e22c86a34fe44d234d3d869204aaa529110d46e9a7aa35d6334869293295e8d2f52e26c86956489ad4b01))))
(br 100
(k 7 10 0x434579567d12e14ee94355e1eb153ac97073354c68951a3425d4e08d4488d8ad248fd4546950a324446bd4e6558d114648ba5aa123278690d07344abddea50b78f8318633ecd4b70faef9888d18cef6883fa5c77a961a9d)
(br 116
(k 6 10 0x1d6a72ac55946bd0f212d278c2d53c4eb4888d2f512b515e0c68d11315518895a8a30d62b926cd3c95521b4b11a9bb3522a5)
(br 104
(k 6 10 0x19aa711523e89a1a8c948d244a4e225deaf04f29d414083fa9d1a9d15e5193a11b01454ed28e9d2c841a74af28caa95576966522bca325cd228c77abd12a5)
(k 7 11 0x2f40ee279df4b569335259a6916a1fc6b568b76682dd4a4f3bd3a7905928a712dcef528cd2f52e2f47f75ca44c455d2d3a2349d5a887cc445c7d5a122529df4b55448c7d7a890d54e89d5e87aa1a975a822a92aab293da443bcf6795684ead477ab512f1)))))
(br 94
(k 7 11 0x464949199a8a5999644e9224ccd6294918fa24244978c88b25c4e92e797abc4226262448b8f89b9f455a6e13b032ae96899283995643d3352a3a898c89cc6c75ccd272362962693d5499933a9c7e0250c94955a689d9fc4c3b8eb4588d22ea71b11a1cccdeaa916a4cd52286a31e47a9519baa52e11a46d02a32a5d625c518f2935289723e4b94ab50ae4dca5998a9ccceb8eaa512e9)
(br 85
(k 7 11 0x913243a636a912a44ca684f9fa26cd12ac94881927d4893f05998a9b474692b33549ec4655a1068d3bcb214e917489d12a9164848ccc48a6661136418fa9d54a94263014e89d0b2915682e93b19122ef64898a942e8ef3a54a7d14b1d2a61fe8e8d24a989d34d0ae0bb313fa755289)
(br 148
(br 163
(br 82
(k 6 10 0x3244bb442255e99aa4689eb150b399a5b9df458086b3f4ad336322bc358a93bcce1a9129a49e1a123194dd9ae9)
(k 7 11 0x30912af030a355e66a444c5155187d4555e43592951aa1951568844a348cadd929d0eb25d22464f57889325c46d2e8d18dd2b522644891225e2ad048d352a1bc7b3e93f0f5334913fd3453667310fa86bad0213a9aa7e9715a25d3b3121eaa94b5553aeb12e12b492b522254f74d34889a37491d689abc7a87b358a6cc50d28ccd1aa9))
(br 187
(br 153
(k 7 10 0x119408a746aa44a878a455a25ae90faf15a94d15a3e92a4651b31549ec9884ecc51a5488c8a998d754d28a24122cd5393a11686c6552eb10d96a1e20c7b21a66a4466ba6324042a44fa1c6415264d76333143466ba6e240464c3466ba5aaa5)
(k 7 12 0xa484ebbe1f4b15a525521eca52255e27475b44254f652b261a3246aad466aaaa57485496a56a049d12a4e95a529ce323a5e2244334a5a8a8a152913367f198fd0c233314494a49448c34869d31916a4889d2b4cd8ccc67f0314a988a5a78a94652d3c6861263d844aa5169129278ad69713))
(br 169
(br 91
(k 6 8 0x74ad4ad12ea513164a74454a5a7a627590d4c666a910143519939198d9198f90d4c4275d652c666691)
(k 7 11 0x71091535122a52e759a4a6a2a989d644c4bc9c22d2f372ca3e8d12e4dd5e41a94648cd4e8895a889568950fa66a044b9a552112630973d9d2713bc8a8953daa54a5715e538fd2347d3352233453b252a3a4892456a1ea77a32f1568a74542628b89a667b224eb548af2d49a9fa7789154d9c4890d54d4454b354a6f))
(k 6 10 0xb52a44692a2455a5a9534d0c91d2b52b4a93be9a890d250c39ad34b469032ba5c5788fa6eaf26f33379434cc999ece92ba943e91922e3e93a66eb))))
(br 166
(br 40
(k 7 12 0x890791de8956bc428cf24e4895289894e792253ad1137528f15aba48da1a4352a47d3149cfd3bc98add3ac923a8d90d93a664951f26ee9206234955388d254ff0da889ba1b2721b1f12b1b3092740cf146e2a20606f99ba422e3a4cea71fb89df3723f1b3c5121fc3ae4eef1333ae97252961fe2677cc4418ff0d081224e64193f54cb73f93145c7d3aa9)
(br 49
(k 6 8 0x225d2b51123354a26252a253ad121a4494e4a94a25452b448f9de894eb248f8aa9fe264fd378187b3aca63a48924a43e623ae3e9d2868f89d989d3373c6e2a9)
(k 7 12 0x19a5293b013c8569849d34a443891a77a241e48d2256a52ba4448d21a451a254a224469e53ad126e8da1a4a91b0c30d52822da28d2dcef4eb240f70d4683494a9111f4ce1a8d358914cd0d0e645c6cc210339a34a546cf1448345d644a342247141a94459a53aa9)))
(k 7 9 0x1151d28915ea722a4de6275886a8d9295112b515e518af649d22d512a51d2989ea1aca54c51d0d6225d28d9b9e2a90e268a2a204649a283528649a34349c64c7dd650c43eda8a94f3111db588ba9c7d129d))))))
(br 118
(br 104
(br 137
(k 6 10 0x252a31214c5aa232af12e8aa8e529522a78a421467911ac9989358c91907f3a8fb152249794a7444a2a4b8949949dc554625c3f8da754eae446844cee4225a9b1468d9483895742ca632a5)
(k 7 10 0x12717252d7c988a2a96be93ca45c8b92a693a75297dc64a38a52e53551cea13acd2943acfb9394354e3eb9a689bc0c15e9528e9d2968727948fb090c9d354e9aa50d731f9dc545c89394447d37410b74b94626cb742ca49ca345190b195288f9b45cbac64a528d0b21e2755ca6c7894d649479c897294a6bae532714a9cc653b0d))
(br 100
(k 7 10 0x2042bca389b5440840a8e531904ba054e51c3422686a328151ae42433b86a265591f08d98c4ca1c34456264a63f1951a54989318e9312e4226625cc7e2a11646cc6264c5152668fce44cd2778878ade962de3f4d1de262515bd861a12e75a5441a62b925244cc655a26329d)
(br 120
(k 7 10 0x3cc948cb34bd0978cad407f98c4e524a6320459fe631308b98c6445c54f2ad018d362acff318999a45494c4c94c655a23a0d3439486326e63130ea948757dc656a8909d92a3213f36a749786845a74a683998a249da9a5ea5e2629a4943ad34ff2713b518631613f936754ec4e2ab9)
(k 7 10 0x9fc9428d4a2dc714bc7c408973ae830d1515289b544714bc4c49d3a1fceb30c544592e25ceb44c4992efb388eb2525ea5d0250c75c7d0d0931fd3a4bbee83192523be3a13a55a533304bd4e3efb8c89294493927a6ad451e731929a92d061a22c7ea5c4e91657d3b4b93c224931fd3a518309b48c9fa5145d5e26117573ac3bd462dc92ca53b4e9462b31))))
(br 142
(br 100
(br 85
(k 6 9 0x3fae4951fa8c9037786f539153fa442961a8c87f25440dde7d98a7406398cd5277d9d221f318c81ce770f27e98c0dde89)
(br 157
(k 7 11 0x1721aa6398d342548931d844c5aa78bec989e2f515e5494a13a1f5527f1529598bbc173398f8f17a8a511a3f96e9174c5422495276621aa4ecc66a4c49d54c4c25502489414849a2953a28ca90fe912429ca767e29c9d0a95393a952c2379fe630d)
(br 148
(k 7 10 0x40c9721a7da2649e074d2065bcfc2548927632eb0934ddde2631fa88a93f445c649fa3f513784690a18d2aa9262868918ca756f5313189a4e7e8fb21b33778b0cc6334711b7d93386885464a91528b89897296075f)
(k 7 11 0xa912aa710351a24909e244e629d2923c67244e6244e7a1f4fb47c2562731a8913273034491f3ed0d1231913386a27314e94411a9d2088d13aef448972bca93887da37670aa2ea2d034884354e8d0e2a52544de6278a1aa914689089989e2435029d3183fa4453a544992a4490a3f522a509598a1aa91723bc7f868ef98a74a34d))))
(br 92
(br 82
(k 6 10 0x1f7190ef5196a7485ece425df7618ca04428a928903388a9748fb8cd042a4975aa060fd42906634a6323bd1925ca92d5022d44652641a747ea5c4b90f3f506a928cc44e92e2568225e5a49d6b21)
(br 64
(k 6 9 0x215361dea327e89a6cdb3116a2333940d461f71916a3e8bb3154a2444e624989a2a519289195e9672274749c5a53189a075f24b192de5297)
(k 7 11 0x3a5364ebc43ee321f4fb78a242c2fb3a5223ec9fba5e3150ef5193a0ba515484dc4ebe3bd5f4988ca2a54ca53f04354a3313a38a913f4ebc436a456f312625a90311f3a4eb154894709b3be2a6f559210ea9b1314366681bbc24662fd51838a4d2ed51121d5222267da24779f71525e8e2248f9df153787ea5c77c5526bd)))
(br 116
(k 6 9 0x751538aa1aa72ac4088d133869571948a944b8a57eaf40eb4c4eb1b7e85067f3325c4ce8248a941fc75465220fe810fe4650275a0bae1a11a512e22963655a449b8c69fbc62aa9)
(br 120
(k 7 10 0x8caf4988931ec978cad4928bd8ca44495315583aa9d9a44cfb252359f7250a23bd03310eb195aa247a9253d6ce24a9724a54e7a897d8851ea71125a3a249a90f44e8e7d988b751ca69ec9fa76978683d53a711167d1f6868fa7b29a26e4a9724a4f5257d85d4942ea4a7d98a25020f64bbd57aa9)
(k 7 10 0xab16f290ab42a9444974468eb4e90d3ed2a1d4890b24a93944d1c4292a1575744a9662511471bcb7296521f689558989d61a910eb2e2a0a94bd4e9471f6b70d647cae20d3aa5949c43ad0a272a53acd6584971f6eb2685147c6b1d651e52a9bece224afb2ae5e9ad1281)))))
(br 138
(k 6 9 0x22437926778915bab4234a1a461ac908d16ecd4889152ba4518a33f8bd2b456956ef26c56add22b90428faa35c90d40d4a2953ad1)
(br 82
(k 7 12 0x98c3dfab9344e911a185721849164861041a451a6940da30d13a3088d3489d3a4e23f466ba4f20b28d0771acd2308771fa4f388b72348fa1efd334b3450b2ab4892744d1f1df0f0c677b35120a368a34388ee49cd6912ce66a260701)
(k 7 11 0xc9344e919268c341f6f13261e24e91869350791167156bc4d1122c989d3468813afb9a9df0f1f64d87fa1c4de224c8d3bc87cd602892060d178bee1e1f70f16f1b26a5bc7e02206e934434ae4468610ee4a9d522c986a5c1128d49c57d1b592dcfd8d84ebbd35031a766a5b89d77bc42d572fd8784699a8916a2253a1c55a64bc6262b4a0922b93443e92a46b261b31)))))))))
(br 87
(br 100
(br 68
(br 78
(k 7 9 0x42c88a2e1f7033fcc4818fb85b4445e2240c6454d0344e3a2a71f29b1388890a3247e235522298c4e2ec51e290a0a42c43e431d11d1ee9b1162957222598c881c7442c5d1129488ca6620878ba17210ca10f37b690f3dc45a2ef)
(br 120
(k 7 11 0x13181c7449df7151294ec468fb43749eb111f6048cc6771d77c3c9da528ea2a265664a47d05d1f64294cf43ec75d24552d47459ca5ea25a8ea649177c2c0a342c54f92ce164a52d23a96ba476cc51a0874688da6a5b1106fa6842d366296bb58b13)
(br 85
(k 6 9 0x3a63a76c648c9117a81ca2a777d90311d2a9ddd30b0fb22285ba4ee3e6067f232464e9aa86f22e446a65b89836c842e8db1151b1427681c76d694922445312220e73b909dd4aef)
(br 64
(k 5 8 0x369d690a5317272464e981a8c485198ba5246a9c7aa3244cf546490ba63a99)
(br 57
(k 7 10 0x1c4888e990a343062a1b446a8e224450590d54415824d111484fad10ef4661e446420f48d51a94389ea3e91a1f4ed236aa4c446c64e952917445a34527a0e2485d2a5269da1ea74c2c7f1823a54aef3e88ca1eb33a51b29)
(k 6 9 0x7d1d4a30778fed1304fa991ea9e81eda2851c49a3bcfaa520a8e8c111d4c922b31da8b8c843a344ca771d06f06ba1a64da3d51b4d888c111aa3111344b221d6645a6443a465265))))))
(br 104
(br 78
(k 7 10 0x11f1231525c3da94438f63b5173a9274d51940cc450e1a88877a96164c41654a515d698c647e8a585beca5a8a14aa9b3c362e8311345dfa039c2eb721216549df11529171df1175889bb486c5c4ed0e3dc46627d)
(br 82
(k 6 10 0x97a29f44660a8883ec1511a283be8a7d949cc43d2e22c91938751c43aa2c24a64918c823a2c8343c91548418de9185c348993d8587d88820e2e85cf62a122a91172712241c2e1ad5)
(k 7 10 0x2527d1d421a7559a2a266ab9114be1e7d98c1486a62d51d67e8eb3f4fa97096bd4ba22a4b95942d66758695922e82a234510d97a5af53688590f949293aacc88bacfa9907d9483ac5497868f1434434eab3859191d6166858aca4898eb8ca048aa26f10b742ec21fcb7a6c35da21a434db3121e252989d61a973ac42cda4c51f768a58ef27262a0a528bd0d0b86c55aa91)))
(br 122
(br 139
(k 6 9 0x7ec65d660846d166281075182889f532314749f52eab14a60a2a5065a505113066622b4398c3446851a362a11a3ea6446916a9759131d65ad2c3ad0d2e1d4289f43e9844692e419c54b29)
(br 133
(k 6 10 0x1e255852cb4fd3a8b594a5c3f8b342821ef19ea6f1d4b452967293ea6459873295159b8991d515868b325f15788a545430ace528d)
(k 7 11 0x1ddf7370712aea24089ba5a9ca35e2464a8cd43ece5831314a408810eb4c90d52986824a4aba8a620fa9960ccc87a2a98982135022a47f3155614b318684c51afb789030eba588da8bee532f2521f55225230a2d4a4345d25e8a9b47d4c832cdc9786199c34f12262a54b99ca51b11)))
(br 140
(br 98
(k 6 9 0x16123a8bbf4408fd1d52ea9117262494e5118691740a343ae3a4c62220c97106eb8ba7440a1a2748ac2c2166e86bb6e24c4eb21ab3af84ebae2e91)
(br 50
(k 7 10 0x50476a44444a94690d18530c753249d2f061888439863a455db3723ea58ed428fd3b6ee8aca522b313245d0d3f52228654ab3290eb1746b045483051154ca51a12930c753211a8e9fa455db294893aeb)
(k 7 10 0x3f417d3a1eca74451b311331513218622a5132c11221224ccdd290eeab428992144561a9129d4a09b3714f290b33f8612448153c351ae914a25d0a10aa521e5568a8d3988512eb52350247459891989d429c7559a6260a344b54b2349245e1e3aa961a71)))
(br 116
(br 158
(k 6 9 0x29452c743c4ab0fe31b55224cc54428691c54a0e2a54c87ca15150ab318e26129cc548c5c2952e454b32947d4c9293e494a429716660c9c59bc43f9063c4d53bc55230b)
(br 59
(k 7 11 0x8ea1aa514e8d21a8e92d4351db49d69922685a2e294d53c446a17378e94d869344291a294978fe8da69176087d4766245dd72914a18c7f4c853b550d1fd2235497bc4911224c9fd1b150b54b888a2b2d22b0d22a75c75322228aa2f2d2263bd0b9bc7459a2b0d4898488a2e3c51a4748ec54813c522c5)
(k 7 11 0x1114a48509a185293e98a910fa992224287f2147d4c8a731425daa7112e3f9f5222262ce22f10fa53b551a2643f8e20da62cb4fd35a447884dedb11314e20c618e16f12168ba221fe2ad553a34898789fb21858fd8b861316223ac7eb06527d20d3c469294543ae3a614c83ae9b113f50d11675c7450e5293943979495466e18a3fd351da7c552265)))
(br 98
(br 78
(k 6 10 0xeb31818e3f411f689c8486851b0cc4a61d74132c744551f436821f43e9043ecf425dd7619088e9f4429ac86a0e63170a22091f4b87d988974c69f11)
(k 7 11 0x111899e244d029722644c31a271d0cb119b9e2205174461a2628ea04559f4eb23e86bf52ea922a3c44bc34ee0cb372044852d45626f1a7a344762a21d15889613f42167a3aec3214c502263750ca769318bd34fd14337c444c4f621d663f52f61868b345449e1a2434d4c626ed0b318e1a89c45e291))
(br 134
(br 50
(k 6 9 0x274a0a52889e2992229493343e3aa9085d052948c544451a3c511223294c88ed05112968f86b4c90e3aca522b307d4c89ca828b9da1f653734691122a93ca522c1)
(br 59
(br 44
(k 6 8 0x973c4c11533112e45d822acd552d044c8d546c549792fa0a229484ba948d90824a34a998e14548611d44bca5320ea8b24294a654b61)
(k 7 10 0x91264989d43f4ea970993696a1333b52885acc7ea2694a5ca53ad842d5324894a2948d538528d598ca452c5ceb4b14a25331294ea6f152305224b8b4983294453225c54cc476a52c13781d51a54cbc77ce511a588b1529712e598631d4f660a4444c631fe7a3c4ea2cc548fec194a66c27d))
(k 7 10 0x3064e9927444d294c84b8dad51d52271054cc53a49c6d25cc12cd22183294c9f44e932354c116e3064f613f522304529aa4c9fb411327b16660a4482282971133f52ea9129504f18ea645052ea50f1184764a4a509e976aa44e33d)))
(k 6 10 0x22e88cb49d3b44ea94aeca44a61e54d333bcfb8b9352a6273d12e43d132ac88a26d54888ba0761105476068bbec48a7aef26a54c4d3a5322e4a622253177d8910923aa3448aa62677))))))))
(br 120
(br 137
(br 118
(k 7 11 0x98ab5193e424f29167194eb44131349f4ad46b046883d91a93ab493b46524544f69e9ba52a386515a77aface322b5f29116a5364e0cd4b69b2716a57cb637d0cfe10ead2ce162d4c1262ad46892da44f6424ee4af9143a3a773114392943146621be4296d358a89)
(br 136
(k 7 11 0x2349d13acd2a42264292b145a952244a1a64a9568ad628b52a4c54b88d08da58dead12255aa42464e2192d3788ba5b15134d043d3c43d1d2e15262a2443ab40b6ad4cd866e224995142355a62a444c90eb5a5acc3e89ba255a2b456a9a8962be44b87d4c8614685595a5911a54d2d12c1)
(k 7 10 0x45446848ab5526f1020d1a69be52344e96ac2c2659a3d459a65190813ea256a2344689e9f532449747a9d23a63244a05824953d1d2329311573d3ed644c50a1170f2469681131469224b94d5ad126f0b32328b8791548845c3d51454ff4754c740de3a8752eaa4cd4490b16198a4aa93e848a4292a625d0989fd192da048c912489294c5526f5688b0cd22cde25cba8927a8c91256a058af9)))
(br 133
(br 89
(k 7 11 0x12e891f29116a232ed48889253194e9a496a3a8c90d3d490a4e9aba69a82839cdd0e1530d24e9bba4f526a9ca8613aa93166f193194923274cdd4394a34488733d61e1f58221c44652735689aa1c9a9dd6a43da299)
(br 119
(k 6 10 0x2529d11aa91569496e3aa443e8ad1a3472fa6451e3a4de22334c59a87d9d2a941535269a20cd9acdc9ad0e528913b50e52c1)
(k 7 12 0x3a522234915487a9f532315f207d4cbd44c91b0d0654651ae96098c1d5520ea9162929464993a56a465214752923248519768fb8e8ab26af588d6c475297d929445d34d4488d12223512ad046cec7548aa41f5aa569a2998a8cd26ead315f27723a314f54365a3d50d9785a9830d938b512974a244a546c13e66f03)))
(br 129
(k 7 11 0x1191d22258a56a4a19a9918e3294c44314c1888f511254c9454c344489154cc63b2f1322ad12262a92b44a51ab32222a4ed7d956893f8a69ab1d089354c54bc452226e7d932445d34d0613ba5c4452227b294cacc184754bb04494e988a256b27)
(br 125
(k 6 9 0x892648c91246652b5094c65024653246437a251ac10b5c543bcbc8a966bdc9cfe167271674b45522112ef2ce1ea91226092768889304d18a84a55a6892e2527744cbe32ed)
(br 157
(k 7 10 0x41476a0274c5427552568a94484b6b68aa258a3146289154a25d31115282a222b4c1344c576c343b61a88844bbc44ba5050d14bc369a4443b61a2b623450ed86a22b5608569a2992a4a4a0286a447498a2655a68c862b271322a4ad458994a5aa0c154c761a224549a219a54c751331305df0f)
(k 7 12 0x4a47483b8fae94c84eb44ad94c5401bd175348ca55a609a2122689832f86bb4315226083d55244c94349524489129e8d225d327a68c10ad45c3c2d5663d62a4643ebd582634c87ac548cb04a29828c8a6ad4cd74c9e53112621a3591524493311938449332116f27098a2e5f0f80897a4ea9304549594cb461b05))))))
(br 85
(br 96
(br 68
(k 6 10 0x217350ea204fb2910f52d553685d3ec445496a176331d2029885d1bdf70526a4c63a4dc16cef4b888817d885cd4a5c75d28d2228588d819671f5554c62649d0b7d885cdd0524294beddeed)
(k 7 12 0x3f4ea972143351d45cfb7a83faa42cc5e1a9921a74a34216e940427c647f4888699430ba51a832020def9444ed928f9749293e4ed9e9133a5173e489c4423626ed2988bcd43a50329203113b4ca0ea9726e4368299234ee2948890ba0a65ea7d))
(br 84
(br 124
(k 6 9 0x1ad0ae93141d4619891918531232913784de32831de229524a22853e8325859552232528296ba66e7d1013a65a23296ba49a414fa89)
(br 136
(k 6 9 0xfa9d18a7ad343d51a4e8ef878951f523150c57ea5c309fa164948c2958c90f7aa944c4e924477c3d4a21e3f9648c8779b8fee94684893b251339bba448933ada631944cba89)
(br 128
(k 5 8 0x992348912e44a044e91a8a90f3f52e21e8d44cd413d063b94d44a944d4a59d83ea966705)
(k 7 11 0x81245f71d12297159a093548a0b151120c295a086b225021069522522a52529a89d2aef55288d12aa511a1254b39044a454a254a2850a54a848aaf5344974fd8e8468ea2ea260b311122462a1021ad2319528911128d12e44a044652246512a58b90d455aa1844691230cc44b844e624944a0452898cee2a44a463ae9))))
(br 116
(k 7 9 0x115a387d9a94a990613b8ef40c7f1f2614890b216f9444348c28587788a3512b514a2830b0f642c643b9843b9fd32cd07ec65f221689c84fd4b8909031d0faf91374b4fa4654b534ba0b3370ef4b46c4512c5)
(k 7 11 0x464f50ca4ac347a92a454facd14a88877d2c7d6a88689ac54a53eb55322350507d4c5de46c451301092a44993e8fd1027699b194a82464b0b1db19448a093d8991d226ed3f5178ca542230b081aac0e6e111204da76d5492a22b5899538ca258af9))))
(br 90
(br 96
(k 7 11 0x4495a76c444c897265121bc994a89944444bb4cb2915a3d5323b521226aac45122b5f22627d1133ecee95194495318e9da8920616d0f52e2645d038f8ed7dab6521fa56a1c3ae3a9911a56875226a71711247cfb4a91a7e95945d5b298ca0423a94a668e23b190ee3e8ca56917a3ca50206956ca446c64196327aa66224a49912e4c9854a09132ca5db0d)
(br 116
(k 6 9 0x18489a6c44112a5264af2908b8f5889851a42c196b25bca452e5225c3bd2cc3114c822f1993a069152c34528a514a774c9271f3031fc3b87d1dd2e07796c45d67c98522d5)
(br 124
(k 6 10 0xad23285a2456898a4a7e9f481ab522d524a8098a0fa42ceb254044bb14ee42cc54488923a7e8874a5da9522e3f52ec58c85b98b4b22616f2998c0d5a81)
(k 7 13 0x599848913725ca1d2dea56a041ad1f0aeb356ca4224194f6b38c8eb1eca1ab292acd5a13c9728659d2dea9d0c293a6e123292743d8ee61a58651c52f0d09d888274e2a515a32c465214b296a8a510e43c46d2d3b1114b0514a274a52362214a8b2ce0b294482254a12f1943c26aa29c4f74b88844a960a9d20a15b4b88c344485695c4ba75661669d435d72904be1a7752b553301))))
(br 130
(br 104
(k 7 10 0x94a8a9526a5b92949eb22de8a9908b5688b529524a48f93735662a90c1949319bc652a1c50b0cd94aa5126f07559a6e869aa1a531222c11f698a252a2a4548d2584ea449cd4a830e23f6324654a0e2a52327ea54d21c5122247d11f43ce6cd0b73ac349396e6d4c90d21ad53f55297)
(br 96
(br 134
(k 5 8 0x8ca542a461468611252a254548c28d56c4446bb42a52a1c4951dd2e418952b51aa5)
(br 148
(k 7 9 0x8d529c46690146459d551a892328893d11a7ec654a950de5291546ab415b1f4c447df2474fd3ac652a14a712248e9fa954b95c7dac20defb47e7a235451fa568a19fb2746d642cd1acd8c8aea3446b360265)
(k 6 9 0x242fb47c7ccf444513311124c8652b48946c0423f53a195352c4b91b4314afb8bc64549f223e88d55121592a6628d1f2a5568b3254ad1346315a4aa9632444564ba5691f0eab34688d66c64cb37)))
(br 84
(br 128
(k 5 8 0xeb0834e838a951225f0f444fa1bc8d568468faeb32ca425ceb5b897234de0de759dd4b0d)
(k 7 11 0x4a4fd224d52b4949ab3103acca991c4ad948a1bae1a272cd1fab32529bbac529fa9526a7c9573f54a4a452c3441a75d671a08389fa2355b290715b94b0d1069a8895296e25cba9d98c6407d33692ad8f89513a892b6621bc1bcfe75ab61a1d66112a448e23ac66acccb2919a25244cce63371123ad2e41a763311))
(k 5 8 0x252ad2940e21668da29cc9d52c04434ad88894a1a8d3560299))))
(br 125
(br 118
(k 7 10 0x272ad08d9cc344c4ea8912246893a06910ee8d3e8288ca912355a2351329028a7642276890694a922651129d8a81664297a4f39869270eb2f0eb538c91524e2461a53d278aa067f12a40d4ab71278abbc1672f4294356c6652d1)
(br 142
(br 96
(k 7 10 0x12a465127326492a627484aca6322526f44a1a8d046c34ee435ea22f0d08bd2d534aca632a51d225325253310715491b0d3a4ee1fb417a90b2351254c97944992a7292e616e96adaa60ee952950646c5e3281)
(k 7 12 0xa5264449320a28952a0422454d0e8ba5ceb40b14a08835295f45d024c88d1d45054a512641fb1f4bcea4c87b1cc831ae2e81a992745c409332f868912648d2bea7a5ea991a6f1d64b93246adc98835d2dd68129648a82a5948528778988ca44fd0d6eb22e89a9a05d2a9))
(br 133
(k 7 9 0x5061e48a950d0cd4c8a6b14cd4094ae9232232814c91952b044549d2b30d4c89ca329d21a6f52b443d54309db4a2b4f5484893315132b31224653a37a95a20ca8d1bc1cc838b95911946d15de810b63990677a958329)
(br 148
(k 7 10 0x46a2426439a366a22a759944ba756e4c41ae96eb40aa414b50cca999a8995b8712dd312324a93aeb0e25ba5d02d115a468fd2b47d23244a347e8fa5691b5940b043b8711dd5216e7d0ae3993a716887e9cd2a1a2609d49695a891a29d4184eaa456b051aa5)
(k 7 12 0x12162ba44eaa486b041c5192a502534b70cb5968a64409320ca9968846502a911940b453b3511960919689211fa4b4fd2b444a36b319097236021c5218cd15024e43e94e1c4fd2a4ef0125a9c8a9a0b4453c644e5a28ca0c60a028d86820e828caa40b741464e24e4a0aa51941b453aa5)))))
(br 135
(br 70
(k 7 11 0xf50b339ab46299a336522b61a1ccc53344c4b33099b298891525c2b62a996ac044ca1625ea1c5e1a296eb4c49994ab345d0b9490d808893d4994ec8c9ea630ca4a8b34c55a449312ce332913156b5622a923246446622659b8ad22445d133bd013ea3e4949ac648cc4566659488cc5e1ac1)
(br 75
(k 7 12 0x11108189be429499688f90ba3ea771143412b613f5119d87189ca5528b22230485ca4f93a8a934532b31827a8a9316321524cc3676405254648cca48cc3696404d1464449328cd1454a324cc3687170957c9014c9524a49923e4a52f86aa5a2d5)
(br 84
(k 7 10 0x88a32812024be224450b263178ca944663a7c8634ee23371a28c88ca048ca963b0d25e29566222652044094a88a76963e48891952acc4454d98c5c4c62eef9990d2228b0a588bbe7622e2b275295671910252bbe17291174a55a7c91524a4a61aeb10a4a8ea4ecc5a2d5)
(k 6 11 0xa50ad8894a8a9aa9109d206522b28cc5c13a59c6617295288122444a9422519529029d8884e90d2754b296ab44252814a840ca54ac119a52856c6502245aaf9))))
(br 140
(br 75
(br 148
(k 6 10 0x6692a22238da54a1c53ad110d3348da591d3348fa368ac111a1dc71528a7255022347534446b04ca9109d889118f94b8b89d2971723eed68bacfd)
(k 7 11 0x81489d6275fb1d3b42066ef90c18e8eb76862a05f234468bac40a1a911da7cbf6e27503add2892458a689113e47ea0582871826689d8983990b86964711dd4a68a6416d2275a42315fa111a1b04d123a469fa6898a81a280e7397eaa4889fa0be71a2b453a30452b44a1a44fd06897ea6a5bae1b17))
(br 70
(br 96
(k 6 8 0x85a2f451668ea23370618ea2229488d14eb8bc3454e86aa8ef45d038f8770de9522e20e168174888d4c83222eb286759fe1a51d3511f4dd4b32c456729)
(k 7 10 0x16666ca41ce2266a648888916661949170918589188cdd8ae9262112e9408a72249d8b889276224c474941245670b133119b84cc74529d71709d8bc461a444fd123150594295a7e8a788cc413b4b88886d2c9d8bbac7e94a50491858244eba598459091335599b8913ae966588ace52a9))
(br 78
(k 6 10 0x812947e96194a6a088ca6667ecc4eb408fd13394c450b03a9645f999d71752aa42e859d645a51597abf4326eeb768b3252a585840a22eb1525f4b286a962ed1)
(k 7 12 0x1a4752667e9122b5f24ddd68123a7c845d8268974449a622768f93447ca3a296eb948f9224758bb0502950c5889da0eb5698a60c44ed328c11179395230ab43b51775b1502910d130497a465224e54a96918b8ea1a3171a27522a74a24e61db2f42c8fa4e5b93349eee15a8b97a17290ad48c5c8ba24a18ed43493a2efda0885cb48fc74fdab9d502a5))))
(k 7 9 0x94ba440912226e944532cd0889138ba05d2c522224489768e96a8d51c54a26a336227126a88a2532d109e3e5292a90320289decc244488ca4ca45d2916132c461a3a4d16a845e230d27685ca468b55faa9)))))))))
(br 63
(br 130
(br 104
(br 92
(k 7 12 0x28ca9099568fb13b7dbb49d895289bc42b2546126691f553150c9519528908549acc48527137592e84aa8c4aa6cde2543a90a8315a2e8ea6f4984d926ad76b042647e9a50a23e7d9bd2a2cc871bc599527e9a45ba64fa97)
(br 84
(br 152
(k 5 7 0xc953499a771119a444e72926687a5f0d3c44492e43d1147d1a26efb3784a97592d5)
(k 7 12 0x2b50d059a9b0d5ba6a8d0995690a236fb13732c6459a1f0d46d646a824d664b9d485868ba23688a52c10de41a6f152cd5a0cac11514a4cab3469a446d1f277694b87920c6525c96a1a4a535569fa4a537436228d5991f3ec6f4a4a4a6a8893b37cdc77bc62a7d2322c71f8888c88b8a9bd113287d11a7308face22609965225e1acd))
(k 7 11 0x7d81a5c4c52a1de733c51aa30a2c7c73262d54a8973c4d5435321cc86bc5822247889786a659aa7093034b352e89069224ca78a3582b30991f62a16479988691e44c4f20da6f0da7934c55461e4a6a2a6922a996682e9e48d136499a582ad)))
(br 92
(br 143
(k 7 13 0x2cc4b9671927681be428871585194b8792a425497a192654c656625c4d9526f276932ddf341049a75667c88c9364f09d8c912b34b83796e64d0cb6cee2b210892cc2a5126fb589daa715097a9a76f92cd2622cb35bc04b1889a98569fb214567649c3796ea9998972dcc981cc42147554890d0c9e8758caa5012e85693c3aacd264c5dac1)
(br 119
(k 7 12 0x12f43c78a3290921ac9923c501a68ab98a241da78cde161db377d83ca4ced1466fa1c543b4c94a9013c5213b53a4bcfb43d26b312621e933c9924dca4cbc4566e87aa4deeb13313655c9c42c84ba26c1d6669537899a6ddac1)
(br 128
(k 7 12 0x1192a61bc5693b1926eb2264ad2747d5bc6c609d612e93a9c9c1e29b908b38c93b1676b182585d69309d59ade4e1dcc1116eb2c2b30b33e9325690d4d8b3166474ed643191659ade375f12daf88b9d8b32a6662428b0f2459675f24222ca996dae870f1d65989d22b433ecb31213b8ca59498972a454a2cde06328a749722c4eacd6f2f)
(br 140
(k 7 12 0x59cdca2c9c18c4ea2dd67c8b0a749ca54499c56741139998eb2ce6e224b33ae4f210fb9382dc5d54d5d3910afd99cc44a93210a932f93750df2254933ab043ae4e9b85e89576c544ebacf913a4292ab3a09153f4bd22a4b9d62dd669d9082f859ccdf25d166756081caaf3398d3c2dd2e1da90d0e2a06496f27a187149d8449a15661bc2b4852f96693609531da5bd0e6215a4ed844996e64a14549bdd72f)
(k 7 12 0x2b61e76d0c3acb39491513a54bac978549469e5b9dab3a08ed075266c329608891824f2cc18d1259cbc7e8758bec92dcc60be5ba5c56b049e2825d13ab7325674f909274be62fb129a084f43d3621497a872127697d04ee2833d13d78a156675818e9b2743c2f8ee56cbe621212ea54379291bc9749a15830d)))))
(br 96
(br 134
(k 6 9 0xed24c690d3291434d8832cd26850a3328691dd5a8d2524652975846ca5264a459a4d92951362ac852d4cd3b8b5318a32d52a990e2568ca0de934282ec75314a8ad1014a4d2889951aa9)
(br 128
(k 7 12 0x8d0d2ad17a4688d56844af45e8d2ad2b8a319aa910e46ab4cb2925e1df3b4ce1ef1121978771114d51ab399877a9e98c850f2ceaaa63119daac548694495a2a4b5152b32b5262f45b51232a34a2ab6222f4112631de7a5ead48d2b50f0bd5a96656d7eb31b)
(br 140
(k 7 12 0xa9152bd19a890fb47e3a7ea54ad127a28429533349eb223ea19bd9a18cbd28ca92b45697a4d55946acc3bd5244566cd9b99414eeb24e4e8f8a32b44a91ab3a18ef11a64a6ab328a9789793a675394851952568c753146ef0c94a91146ace6e7326a9e8a32d449accaa54d7757ceb24e8a11a65104224ad59d7eb31b10a469331671bac8895490b7791d3365eab)
(k 7 10 0x539566d2f447dda5eca4368baf103aca4f9379291cd2614659d151d64a549093546df23365246c34c8428c934f4d3297d833673372ac88bc46693d34ca5dead19a29ca32a4e6325e22a5560a946c448e9373bce6c94a83b9a40d254d4cde469ccf12ad5b31))))
(br 100
(br 134
(k 6 9 0x2a4951324e92a0faf19ea324bc53d0d3b3ba5c0faf1549212e7114aacc29cb514ea34a8594e95318c3e95338ca55331)
(k 7 11 0xd51665499425daa328834f2241cc44a7642fb0a93ec152d57cc7ce278cf45491d2ae206b7b094d3d4e9613b53d152730ef289534a4822a6519e9033bec29d14e4b51d1dd3d54b552a1ccb528c6aa9cab27649e3e77a7513310851955212e892ad6a1d698bb49ba524a6631d4a9110a244cc53b19))
(br 84
(br 128
(k 7 11 0x56935a6a342ce321e28d3b9362f49d3890d1f275dac9da6cca46c7cca55a69236455e23ae5254cf93ace2224eb4e814c698896e2acbb27599f49da5e444aba98b33ae1a2cc4ee3ef921e37bae52cd12f18e1a4550f7888693a712aead4465331)
(br 120
(k 5 8 0x1660fa49eb3438aab53124e26eafa6e3a4bd274b89bc749e8ad1f6a3275992f18e630d)
(k 7 15 0x6acf47585ba34cd2742f9f25ba144ece493a36fd2727e984ca1671d4a8b726a4996eb33e44750d3a99a4ebace2474cd4dc75c3455929436162b5599b98450cb724f6b868ad4765271a8c646a93512e5d2ac4cdfaa18b797ca42e95a9acdc97c3633310830b33e99b495688325e94d25de4cc1dc9b3e912ef9884e89d5989d759a4949564cd3b3113a1667599652cd8c841c9c3356698cbc5993b4bc7e1b11)))
(k 7 11 0xbd1da276a1c5449c45c3eb3312ce02444b32b2566871577ab44855a2b4cd8c8b59884546f4455aef78849cc6a70c649d334bd66cd07b598ab5191666ab41567b9392e78ad44b9562acaaa52973e86f66af6028915a334ad2ae320e64e8ac8fa9d77ab4a192e2b5d71912e75c36222b44bc35e246d3343c9311a4baf44549e15c9d45ab47892e354417cad60299))))))
(br 124
(br 135
(br 140
(k 7 14 0x23617b1b5598c2ad6104c9856b5d0ad32956cd0bd88bc4948f1888b9336c2a999820652334ad559326b858f14d5478992d515350b74c97b0b1025c9e35fa1cfc5a9722e55a8a91305e99481b5cdc9bae450d477e97a4a53515b31abc6d5217b3346c5687126d7b4378a2c4a8fd2e42ebc43c5224a98ebe4dd1b2e4ea2aea7a4cb70cd2b6268dd1e5225c5ca4d7a19288d3d56b3)
(br 128
(k 6 10 0x19a91266ab2d48d9334d6524a6c29eaa42ad29488b54cab4548a9488a94c98c5a8795683cab4b98a9132e494a621c65a26279a6c6d528b0ad2869739850cba975c956b3)
(br 137
(br 120
(k 6 8 0x2cc9d93ca3abf3d5cc7427b435c94328f3d5694d51c8162c841bc9320449d253d56ca41f552314b99e95f1173b4d8ab153474483c8df3b4a440aad5b31)
(k 7 11 0x62a046097a5498a652628f9314fc9e51c9359ae444854a245c8fa56a44de3f49b194892b490b1502314264c1244819f966ad9aaac559aa33494aa52a1f455b36624c490aac81629294c46a9746f1524a53166a055a79102988c529a90a5213e3ab94b8c513b4dec31d09156ca42e45db09aa2052956cc552b5))
(k 7 10 0xa92b543129354f1548f156837aa4ad5ccec9b8536622c36b8eae44469e98b5666314ad15256a2cd50c98a916a08b3afae6862b4244b95065a94d3c1534d449365694f26c31a2437902adafcc63619a7e95a1024a526fd3257216a64ae45aab5ab3f0c95c9292631b16ab954a2e771f))))
(br 143
(br 100
(k 6 11 0x474a70eb8ea8c4ee7a8caa44b4a981a0498853ba4c51da57e5a95a78e9314ca40cafacca329d123b41c46548bf6331b08aa454e3a44ba256a54b54819431fb1b1128cc0d3b4b91540d46b9)
(br 90
(k 7 14 0x1aa5ca6c6a9729918a5c9128c93f2e5366111b968bd4a6322aa9dc6cb935506113329bcb726a5bc6c9491281354a6ae4b3af91d1d22655b3515a5e8fa8ec466ea91199f966406762cc5cc853f8992d4641a512244ca5cace369729a5693626b4f29ea994f9acb454e5b194b9350b93545cc069f2d11b354b996d06be2c256cc66f03)
(k 7 10 0x1671b29e354b9b5c0c4a84c553034485369ea92f60240cfd4f5735308dca55a4a4569537ec6d520992b516599535f1321fa511d553535c8949292e5674346c475525c97b031024c99a28cb3608895e88123b0346d52474ed3f490922bd5cd4d2f19)))
(br 175
(br 137
(br 120
(br 118
(k 6 8 0xb516a8926224aa33eae49897a5a972911222466e0b39ea464292837a46521225b0b6811bc48aae62ad)
(k 7 11 0x2256a6097aa324a9eaa4ad06323256af5461b4bd10ac5161989f4adac92c4f66e4653d8e83ea7ab9136c527aad9085a9725491e4a2d4a6a7aa90b6ad989745598a5e8929aa895a8a326d722e48e8b92267ad70e33124ac525298a4a7d5493713d45c8444923250912c9522866ba451627ca42451731569bc475522a4e20dab53351227aa929d8a244166aa66ca44f5232149413c87378b655cc55a81))
(k 7 11 0x3043b572568cd74ca4489831d1d215b5542c842a4f256cc4122ad15d76ae4e9949618e8e9908970ba6a95aa998ad45991b548b3314bd0bac10baa932953146c118aa94085d474fd3b448af5723042ea44ed1da2648756a0417566988972a5fa569dab95a8851521942cab522449bc244c18e8914055a66cd41363a7e9312150356a041845690b31448cd48bb55719))
(br 140
(br 129
(k 6 11 0x6bcfc2ae8a2e44056b453c6b616a17a9b2a5e255d547895679a7ccc2034553e5b1b2b20e996aa4ac922bd334a235d7337)
(k 7 11 0xab11659936b92a455b3424556ae92905141ae4ab54bf45a95a12f595e859a455d055992b348a143b8b550d669725a948430b46f10659a16822dc6f98aa5fb1b0e935d37319330f1a2d0c5497a2ad9ae935cee28a334951ad0c5e99ae99f89717225de213766a4495a289ba5eb25d25ac912e4a9430c73748bb5670b))
(k 7 12 0x2e4a999c0c15a8115a91558812456a788ab0913b952b57e8b53252d152558972a56a25d92fd748bd1520de4d9f4b928ebd4bcb42457a40c97166a996ad6031b02167ac9908b5948a92aa7eae42e423ab5022e491305daab04a53644d0d3753d2e505522454181ad64b0b)))
(br 159
(br 140
(br 85
(k 7 10 0xc2b5304565228518af10ad19522cd1224d8ee88aa49a8c515b3119b6115a6291311a98892b49aa9ec51115e99ae9b5c0c2f26b11256cc422622c5a9c4c489125655a4d561078a455b11aa8bd26a88b35d30b)
(k 7 10 0x3c478c2c42de2a71e25c8b506b66aa4ad94a0ca19d22e45ccb44ca523c65a8eaa478af60616a54d4c5e96a54bc4aca8ea9ae6269710e4c456b14dea18a325c994d515b092d4d6223c4bdb58b52b2ad2a45c4df431522a59a5eba61737))
(k 7 11 0x1115a8a325d922430b558204b594c2e6ee926e2a5567884ba6eb52acf181c942e4ad15b31222c5a98222c58e855ab663535a89b262a71322a4c515a62a1c489bd4e4dcdc628c55a931548a1c853149572971da2d4d52a5121124852548d55315683d3e87d26c8962aade313))
(br 85
(k 7 12 0x11b07d54a6a3c58a98c0c17256a4566a0c2c8da0624a94cde16e90c51532d8dc043b566334ad54e065045e95b0b048ab663538d8794a4336b2222cd54c2c48d4e67191515c86090248ab4b9aa856cd56642c81cd5d213254c444e6a659c858a224476a2b92164a6a2ad24292b15e22249ea6a99d542a57a4453566ba44d6a6c513548ace3313)
(br 75
(k 7 11 0x771e2bbaccfd0bd8892d7eba42e43eaa65b011314b4bd4a5662f4b3a382c96729a9c649b9419285a8cd548993c57a771376691b3a97a94ace330b02a65b0125a2a68285c945ec663623685ba52515254e5a244795ec666f03172629d2204488c540ad462aa4a9ae44a84324cca24d72b38c892ad4b91727d16a54b145e9292f48643acde313)
(br 155
(k 7 12 0x18a5982f4998cb34c13154e08b3792940a6c4650240c4a6328b37a446ba655a0ae9b2228313510d164d9e43189b818d731531459bd52f123246440dd29153952c913617a3a9169b265e21670b23a94c4d5244c5c5132517a96c6606b5)
(k 7 11 0x4051346446d4ec91368183a6372d253195489110348953196485ea53194c43344c69a44d0b94ab522a71194c5224651345aa444d1681a6de26f085aa48dbc64a46e021321bced94c6c4c8ad94c2e3283))))))))
(br 118
(br 100
(br 134
(k 7 11 0xab14e2455611d9ca8c68a74db3f2c2559462540da5968a749153cc428d2a2ad1f4e8ab48c542de5e94a762764f4fe7a8c9032c33b3b85bc0c5bceda29712e46850e32b0cc52a1247147c8fd3446c81ccebe4a67e25c94c0e5e8fd8522b30974891a2acfac1)
(k 7 11 0x2ac90c2c68a5226289262a0ae44e8a4d0d72d18a85cd045cca43ea9e4a52d4dd1331059d7e52d181c7c68849d31448a368c7c2532f98c76061831d055cf51268c86160b74e8a3276629529e5994647d3ab911f51b462afb0b92adf62367349c4ece4859891b25e10b318dbec8d972245570b598b928c4bacdd60914aacc48a9c5ba744a91f4eae448aae2b19))
(br 120
(br 159
(k 7 11 0x1f6c10fb4dcf6449192072959a443c98244849566b90f646566ad16a44cfb6aa2522ab02ae2642df6c1448b306f66a2522a72162ccab89848c6481a26791568962844aac89acd824657a40d132330b0faab5c85cc4c349730d2225c8592e527195aa5c4450392868c2c4495a68973157d9252b4d11a2a4a4a4ee628924ab9898d107568ae61a25c892669497a5f0ab89913335f67b2667d91d89cc6329d)
(br 151
(k 6 10 0x16956973431823055b11263030bd286ad8ac642454e0e2975a95a0f68aab5a228ca72b58222a9d1a2975cc343453a2256a5c8349730da688c9aa68a7444ad45193ab90f6ad9885cc3582fb)
(br 175
(br 152
(k 6 10 0x94c6c304b93189dab44e922b968c34304895588919a68983295384e92271122895a88104f94b0489569570ee45a444e9824b93d72266aba741a4b621a44449731d09d6895a42ca56713)
(k 7 12 0x10b40c2e6c292c4c344b9869292e62642c2045150e4296840ab4cd94c4d134d24a8584ceaa3188d68c2e3226719344495224eae61a0ad1c66696c644eb4499a428ea4a96a244ce328ea5a92ae48c8cd448932355a11aad215a32989acc0b3569a329496264e41dc4f3eae61ac1))
(k 7 12 0xc112953b44a1855ca58206faaca62aad0c18e92750e2ab9146559214452ec51519b9294b88925ab955acc46e2a274c12b451ea2b93142e556b38989710e224b955ace072513b5c8d190a522e490a5289a6851ca58244c275731d48529598489464eae49d8772ce52ad8abec2f4b9286ad8a8892345ca7496a6609365b48b74962a9159c64276466a71b8aa0731))))
(br 104
(k 7 10 0x4c51f2dcb3236819033f63e89ae42b49d988cd57cad7584e4cd2ca75662745115aeb13f4bd4f0854e4eb374eacd0625e9bacc59d4c5c9671b0b959c4d2f190ea455392763acc5292c828a1c938f894b0443ae43f466c64a222b3926a98c64ea4d51994a756623446d29456c21f495379294ee3eb951886a2b3b166870f6235661948d60ca55afb)
(br 96
(k 7 11 0x42cef0234fb314483ccc529569315cc4c2c9730d10b9290b5c8592e61b4109b9392e2532756849e53135c893ca4a0ae61ab5032a9ca325223662ab3e88523539091328a32acfb2986840a9c45652a311a27646cc446ca4faab44845512a316609f295aa5d722ac559159dcc443676235573908549d1548946498b346ca55afb)
(br 140
(k 7 10 0x2ac20c4ebecbf311065a95d11f7dce53a55acc5693a2cca324e9d7dbac4a53a0a29d13a56ca50655c542c32f47c9e42cee4e53746c92c4c85a36496274f05117a5db0cbd1f5992f24b13272b0c2e7e97)
(k 7 10 0x40d1307d4b91549459c4d0d48aac2ce2625e1ab52a210297b0961544ca25c9da08b0a74618a856c54eb0531c6a27e96e970fd2888ad84eab348bec8aa061235f4ee262243ca1a2772d89a5c86a2a56a45562830d24e2452f1325b035a9150fa5a83696a815193b6113b8aa2440cf25aab5f731))))))
(br 136
(br 135
(br 157
(k 7 11 0xa914e54a245554954b463e2a454a4468a645596a54a244c952689129d809312e7371324e94f55dedea6309d1aea7bc5ea1a2732620e2a95688d68ca4224c5649a22ee3e99b6154a744495a57592324a968b563f3f1aa3562a1b456c55e245468bac89404448ae4093a6acc43ac898d9e21123dda66ef554a2c568b52aeba31494ab5e23543aeab290a7bd54944c7444cb44ea526a88955cc552ef)
(br 133
(k 7 11 0x559322665a94ab454b4418c6887d54bbe2a1533713753cca2bca4ab6088d2ac4aaa4d159c9450c569925497a899f94335d822742748da7ca4a7aac668792444eaee7178af567190978bdaa66f15304c64d4608992a62b3777899274264bd998992f686f107d2a63a8acde7e1e34d1e2bd28ea7aad66f5)
(br 161
(k 7 10 0x29c224f578a746292a688957a8b33289d23512a91826493754844c95e22627acdc7ac6c779eaf1a3d342333746d82244974495925ef546cd5548556b2a2c645489d3c95d97bd5e2bd12e8aa8a3ac974e925788c92d49715af12b82a5d68a9e28b1e2efa388a8f59fa747abc65e99)
(br 153
(k 7 11 0x15d5254d29b4794cc552314f578a2c8c9ea13a55c64f564899688f5464d1156c1669370fd1935d98ca4988c58caac92a62d554862c6429ca94c8c55ebd5e33f0a9398a94e9e22a473274f12884c5527899a8d13a16535549a6523347abc57a182548f106ea94e91948d1d56b3)
(k 6 10 0x264cd12e24a8ca3e99668630fa9954a745eb5447c4e99b199f89d59ca453529989194de5e4dc45a5ab3c044b5371e2bd59c668f1b)))))
(br 85
(br 151
(br 102
(k 6 10 0x131315011524cc34f5132e918a1de1a7abc45998a2661a748b380cb4549154c98259859ba607371822a49d0ca475352ca45661dcc11514891a4eace1719)
(br 157
(k 6 11 0x55454b14628c12a4c9aabd4aac043b8c99f9830d0893d55331122449bc1d289ad8649530d9f8a998d8456878a5ac53a51298846d550d4c582ef)
(k 7 10 0x22552e9404449821528d27566224b362c6460a2af518a53c897494f56cadcb6023051556dea18a89304468a948acc2f4ad1528d59c2e33510c1245664fc1651a244bab354a5a4fde20992a4ee9745486b0460952b3858166b532a4462a6434a2a59a6245448acccaa92b498a260725)))
(br 119
(k 7 10 0x5468e9124b4d07d226a73125a98919a88275531924a4b3f091a8915153312487d2b498a26a73726a968c12a515928e93245651d54acc54a72c11d2304a97ac566e554e91830d464598a9749267f0b19221a9b2b4f6989272a454a632d24a244fa629d2f1449252530d07d1e30d4dc9d833b)
(br 159
(k 7 10 0x22419b27545e2ad15278b14789523c55a2a58a1f49baa663251524686d07d36d85320deb0aa448b24ca244c125a9956869304668c12eaa496a65370d16a789315484b522b36696b81a260cd2d4a94d9ec89a267613644bc54119a2f51d3369e44cde16e90a9468ad488bd475122ccc12742a51d44af42648ea249d54b1492928c11310bb0d2c9d22b4652b25959a441661a7498a990b3329d262aa59b19)
(k 7 11 0x277011ea929f485a0644d9ae92260eea9264c99db14629d2a89193a4809d34d309190faf564a247a91b09962cb6024ec4dd52669930b066d1e5b0374c542491999864925253360645489315359dcc48ca0219b192a5019a9253d466c65012c878a6f250899abd5013e93b98b042f512232cd24aad2f52223291549921d233478cce3291085bd5e2649f43a51948cb485a2699aa66ab3))))
(br 120
(br 119
(k 7 11 0x599129d039ddd6132912a916660845cdc9497a4c96cb2ad0c1224aebd552568f5224c151cbc60912304895489b9ec418de893055b3b15a2529b9d2a90992fab62a2b4a9448a3252ad6084ed1c94a7e8313b3759c2c448a92729fa75663787b29a5495a8910e949524eace6f03)
(br 159
(k 7 12 0xb70ad48a9c60a6429d12464f559a749b126548bd4d88cc2c44c4d4e6f0d2224b34e85d2355a4ec464e70b11a3488d28ccd522a4b52b5328316e928cd3a50d494f597854c3676334ada86f5464ada870d858a92f44cc35258193b1325488962a335389a5c3789b266a218a434bd60a9c96a3a5eaa49250e4a23428a644893ab30de0de591e50e4cab59b37)
(br 151
(k 6 10 0x631d29910d3d676554c52aa3cbd4e95e9030bd62c6481ba50db4a5c1f55223a3eaa5d21434caf4ad17ba8aa5eb1508d2a4ca3b91256a320bd51d0d557a856d961ac1)
(k 7 12 0xad18a5e95b1513ab3136c11921ea74a2d25a69532f44cab47a88d74aa62a6089d0ad48a1c3351a4e9533559cdc99815a8d94accc18c89d22a997aa0c569521eaa98a8a319b19495826f093a525eace8611a85ca462966b72f4cd8c9554a494c6dea40e4a4b52916a5493a62c94469320865159b36263d67697))))
(br 100
(br 155
(k 7 11 0x25422d3a22e064bad4489aa4e90324481a753111a4c9224ec54c12483bcbc454c71f9da9c21d224b83ea5a870514a63244c7d2ab30654a91a4e89d236524c8f52627aca48a98299248f54c47ac5494acd164b429e8d8abd51f3be76a9)
(br 75
(k 6 10 0x4a6337742c8690d85cfc236523d4e9435332f2a71f0aaca4d574a1a1cc4cc34d56890b46dea2349527632b7112688aab45aa2533f7a898ab6770a09dd52538d16a93b3f47e1b3b)
(k 7 11 0x94acc12a46acc8cb0531949319dcbc236521d6b74c9032dc894543eb054e232a70eb8cadd3a5b0c14a91527e81a2a9510d4ab0447e2a915391f29a60c34d512a9888d7a8fb29549bc30460c9d6a11bbba3f4d04946ca56634494cc4f508d948eb4ec6427f29599830d2c28cc7d5283)))
(br 90
(br 84
(k 6 11 0x25cbd23e5716617b554a43ec7d2e16e404f59da5ccb1b1664ec994bc34224de314712252e8112e44b54354e2329363548f936bd4493f42d030433bced2e15d6737)
(k 7 10 0x3a48c90d96a6426dd221ac14c93c5998209b8ca244eaccb6304994187b17a8914d4cba44c8574db066f270d5275122388937892a244cba66f03232244bd4490d3d43eca45ea249497b19608692f49b9444495c9497ad5748435193d5024e9c48921a629dd3297))
(br 140
(br 75
(k 6 12 0x1826698ab309f8911ea86cfe92a9166c1468f51a4d14e84fd1a5166ca410286cfd8a315296690d3151f14f3f4ea644a6162767e8f95397879304a92452f0cb3f928911459abd)
(k 7 11 0x1270334a999ca5661672960cbc3055a2069d3354e3344eaf49fa4e33466cce5f295996c0f594aa5d6448ad609bc6695a27ea754862a8c92a525eaa5122a29c91d54a8d82304d124a19b494ce52a959cdc2cc2cd1b1b5493a166ad0c1569593d459a3ecd0ad165669154a365211a4e95aeb19a46b053283))
(k 6 9 0x14e14566e908174b14d10c51e48974af40ee44ba57a1021de1b3f6286d334388fab768a644966e948388fa99869aa2770126f2515b9dc365e3144c97a9dc6d2924a2637b9dcdc74b569ea9)))))))
(br 133
(br 96
(br 100
(k 7 12 0x4a48aa522ce3a475294acf44f642ef046ca47523a955987d0eb3d25440a254e1e35f4dc94cfd4604d429133d091319f556e90652255615948aac9a28ca9252b3468e908955ace3b1905d8a9fa1d2631671b0932667e264c6f110a3e912ab8ebd42ac999ea52265292483ea64be4a4632c33f3be770d)
(br 120
(k 7 11 0x11a3ea322d64f29d155061a990a1d143bd02f58caf4748a28757aaf4448a932a3423566cd8ccd474a1a7aa7a132b914e8914f0d14e23546e9318932328d599190b23e966f54344685f1d52e4dba67f1d1022f481568751668d2b449a6a7d335a23ed432ce321d4bd0635195659a34558bd53a05d329)
(br 140
(k 7 10 0xb913f514bb0d156cd12a194d1215668d15a668a32a4ad2cc2a566565d2ab46cd4157474dcc62ac55a356643420cea4687555ba67f1d21a2ad9a1075924c59a7f1d1d259b34ea27f1d4342a5dead4093513559a0c5995266b451b291522b4b34696a28649acd2e26ab310a449529a91d40ba556bd)
(k 7 12 0x1292530d49c4a5d27a93f86a5c1f64a23b3d0ef53cca4dc95d21346526e1a475157aaac92a1a49440c36524742a66abd1128109a9f69e44a35d212f295acdc8a897454ef909151de59c96530f1d2689254345c8d186c85322d45a91a539566308946ace3a1a21cd5a9325e2e4adb088d2b50a810952b50226e2569f1d0e99fbf47d3a8a921aad469be52fb))))
(br 89
(br 100
(k 7 10 0x1ea8c972475e22561a9310d3c55211a4943d5f4892a6311b7ea2a244b91732d23632504d112a48d861a75028a147a9f4954987aa5c951fa5661a913a9193d5393f43c52e48ba4689ea8546ca40fa5d2152e23aef1df3d434194892ec6453cce21475acba522ab)
(br 94
(k 6 8 0x8caac123192e87ac3c48c652697156121a39452e49ba44e89715a2b6329107119a5d8ca768e3d4e99a9472335f2321e5ea74a5c94a327ac3d26f1)
(k 7 11 0x4e94f5b871244499463a1298ca4455aa4b57489d24c585f62ae329121e7d8a95a8fb5bca5721354ea0da27508695a5bca5222fa6692b4f12b1da09372acacad44dd194893746d0d47682a9748e91127a9d2cd14d86894a6a8515b9ad35ea4d45bc75d2a90f55bab5e226b1911954c6d0d15a53cfb43d5216ea939ca44d43d56f2954bc43d4b2948f14dd299aa75a28d)))
(br 138
(br 100
(k 7 10 0xab2e48d2744e964245564e89d5cd642a5a213fa1a6428cd68578bd423ab9112ab29cc6144ab3b846aa4b9112ab1a25ca767efb0913b84ac844cbc49113a3ed374cb467f0d0751e2991e2868d1225aa91538469123bbc4d151819489a7a4556e9)
(br 120
(k 7 13 0x344e96a97a2f4995c90d2b2f52327ac3c7d9d23ec46ba6f74f5498c3a5525c95a354bd1d4993a47d8bd4ba8ca6ac274aae8e152d1152e99a84c97af50d14cc3454ba65e770e96a97a28e4996e992f5720b2991f6d52f55a4d4fb1f67ac3c1d28d5ba0c68899869d20fb46ca5eb6554cfc5e8ac92699126bd5c899099acb54bd56929252f527e21a748faab978f52b653591ea74c7552ef)
(k 7 13 0x81a3425494a1b63668ab266b3410ab0ef4feeb292530d2b51a4c97a911f63ed0f4ba3217a971524ea3a5e93251a087da4c435aa6f2dc18d325ec65221f6a0a329921e55af4d590ae4548d533420daa8ea6aa94881572948b36322aca923ab9077152ef0bb3f48b55f6e913a2dd32264d5878991465693a25a2de52b954b55f6d1)))
(br 75
(br 159
(br 116
(k 6 10 0x3c4b0b261b271eaa1a6e7d8c919a51a089eb24cd0c93ead4bd78ca4648c9a08cd156c92f42fae4a978c744c8995a82fbc57a17cb76a83bd0c5bcf42f96f4f64c84234755a9525e8b71cc3aaad9319)
(k 7 10 0xbd47572f11e2161a6c8440891205fb295cbec7d9296483e9f6a1ca43ec75e2f5028b549b25b211294d9677ad057204f5ca82991531d788908a92449594d843e8e24852948cf478a82f564c348e90d4757211b29475522a52a50c274be3ac359319))
(br 129
(k 6 9 0x9488da5f414a61ac92729b8d7a7c64939413265e2648110341929379485497b4f8cba48ea528c929748c94be1af1)
(br 59
(k 7 12 0x3c5191e34d2424a4b2af63226ea0c7525485d248529789293a593690b26ba1a436d213240cb42d526494d743503292528e8d75ec65724dc8c8b92066f69748a1c642a49b0d161898f594da410249ca5ea10249ca449c85d22a61b4d78939464269fb0d143949d286da5935f1352f4b98c919435e22ab194359243494ba69a4650d24a90ba6d32f)
(k 6 9 0x3d65a4f496a6e42b93a424f3d869eac924e3d636f1094ae64a7ac3c1f6b4c8572649295a4fb3d5e216a64c8490da5d34f))))
(br 68
(k 7 11 0x949568109155af42d4bd408bd8c88116a992f642b908d5497a3546aaa5f62324fe3aa955929242ab3556ae90a97db44748cd3d65a19a81948e90b5a3a645a95274a063a3bcfb07d779f60baa974c75296a874b542da64ab1f68c88d265d2b50f5468f540aa66af108587842c3dea74831c75f626ee93ec7d9224ecfd4e0f19e9ac90848cf5e27d04d4fb3d90a3afb3d42e93b190ba484fa1e33f8eba556c9)
(k 6 8 0x21aab2d4fb1215aba47db444364e21b413a63a4344f546e934642c923a26c8e89b86a656a21a5c8d164c845cc753af1))))))
(br 142
(br 100
(br 129
(k 7 10 0x2ac4e57249c94cbe92fb0ca4e9aa628891414a52f615cc7c0ef3f47e827892f4a494a5c4a894add22b3b0c3457cef94aa221b3fa092f4fc4ba7f4f78bd47d91f4b848bec9757cab4a56612e59d044b957519fc6413b618fa5e25e7e1f72f13b1f18e9a2331f1df474be52152852a2892444e9255731)
(br 125
(k 7 10 0xc1152b33d54f262304b33be6e54c94cc454b04b3978b30949f6c2c193c3413455a53313aea216a54bbcb1972b30c154d4e3e22455b045bbae4f191524a474dae4e25262d4e369d844b54b318a5ca63538fc542544c52a3c512a329c2ae8e9bdecc62a49889d44aadde1e2630634ad344991a4bd2b2906548aad670f)
(br 134
(k 7 10 0xd55a94e245562632929a55cfd527b0514a8f14891f051afa5255d8552b30a324a1e23552c123e9b8a9879e21dc78bd67e505214a47acfd2e5353921f6198855c9c4a53d4a9614e5292673d3eaa5833b0586be4f15fb0acc9a131bf9317ad7cc71b)
(k 7 13 0xc113a8f8eb156b330667191379d94f8d931262f118278c6dea2e4a0b54eb8fc5435529549295993d4c498c7c44a6212f42ac3292ad662a583191564fde2f59987d2cc31cc636534fd2622a5176116a4c5520fb3118a246628955bbc25d8a1f5e298bd6770f))))
(br 120
(br 137
(br 175
(k 7 11 0xe955966cd13f2cdd2bd2621c63226c714c89924a98a04d544ad4948b09f53213681235d220512c1112304b3498b324a869d34db584fe6f0d1829f966f53a460a7e989f6b2304748651761a970f66093f4b9c44b9827d1565b47da629d28a242f8c6b3a3aa46084b12e13d825d24d3225c49acd7ab9)
(k 7 9 0x5a87d608810de40ad512494388fb0d4c825cfabd2b2499255868e995cd4410a37cfea6112b52e455b046097ab3a3c648a9667da7e878ab2d69710d4dd33b5c3cae089aba9b3b22b4f14da9cfcde0fb5911a4cda45591b312c2a790f12f3f7ad4460966879259fc668ea9))
(br 129
(k 6 10 0xbd2d4928b38ca442d4711f61a27eb57aa642764a6693f1f47da4ad55aa24535124354f29b274bd2e4649ac95662d32f98849512ab21a92a5e7ea912e1d49fa668e1573f2e89925d6eb9)
(br 125
(k 7 9 0x1d62aa917254bbc5488d608c128e2cebf5b8c8e90eab98ac9c13454a26b62e438aa6622a37b0e3536084cb04b92a61b2f1525c8a9978b3306bf1b1474edde0fa9907d60aa44e99a6096a63d5289318c12248daa5670f)
(k 7 12 0x13154bd44c552e91821d572183274fd530d077a24b9988992e435cc69f93f98aa5ea2e43da62a8a7ea986c3c98859aa4b916698a264a35cc14c4b0ace323046096a5c9475352f54cfdea2a4b716660dac748c12d53227449a65722625120cab54455a6c609bd533f86ccc0c694aa5ea1ea9baa54f74854931449732511651d662a4c6f587854d2e57d66a90fa4988d54b061b1b))))
(br 96
(br 140
(k 7 12 0xfd2ac4696a5590a66874a1aab54cfc558ab2361a7711a1125d55acc2cd1aeb16654d025c8972e56a46851e7ee92cd571316a2cd1a20459ae4ea25f53434b94c893a5e7725f532ce5249c448ea2348959cbd56fb)
(k 7 12 0x434e9112868772253574a3417454a048d86d044c854a544aae6524950d2e45ccf45c9569b3d6821568946c3c4a9525c8f528c54a5cab408ab4c83f636e91d3290fd74aacb90a97a8a92acee810ab3e92a7a9729928886837d6662a915259a5459956e916655a251afb1274c88115640c3d121029524e899484f1fa9749d72b5))
(br 116
(k 7 12 0x59d3dfb1b09fa04b9afc4c5482cd231b8a8c527e314a9449675f1125492240cd62614f8dc549f96148531afc4e5a1671ba0aac2a4cd558cd13f2835f86aa5d617a54a0451d669fa5c205479faae271913555825d02a728cb312e8a91240aad8a29c9bacc48aad9a454972c2b35c92f22ab90379d6c2988b389cdc51ca232a26d50eb224b3afc6d52fb)
(br 92
(br 140
(k 6 8 0x44d033ec5496a2d4ab40cc447ea61026bcfd31898bd44d3f16f1f81a5c4e8419c55247c54ad4ab4897ab3)
(br 152
(k 6 9 0x2be5b9fb1b4ec9d93b4088dbf51396a5c7e8a327440a5ec220512fb0ea2e89108928a5aa0b568e1dc9b22502ab0b344d5251e062a487a7e7ea5daa2a49f94757e2613c777ea5d02b5)
(k 7 10 0x5acf514f47ea31321a899022bf133d65a454b3a0aac2055124481d052e24d66b517a4093f4ba2a16e7559c3c4084f09e1c5aa40da52e54454d04a78932dec291599490c34f293512c6a8a449b937a9832bbe8f618abec89825e1b4109789cb55645486a5c4bc6c4b52f138784bc9e9704f4ba05f60d5869f627e8189a5d6b21)))
(br 117
(k 5 8 0x75264b1ca44351a2532f7ddac4690220d0a1f7294dd0d1169fa04a35f1fa4b9f753)
(k 7 11 0x35cc53f50d0c555c0c55c4cfb17a3ec629f6ab40a243baa69fa2649d1f24b3f81a5c5590d2ad294887ea745bca6822ac25ce65113f86a524e9c49ba5216e65254e655a44eab312f869593ec9c9fa974e8fd097a38975b9c6523f52f4d45991347558252417a92997a1428ce4fd4687511a584fd4b9443ec972091225ce32918a44aad0331)))))))
(br 148
(br 100
(k 6 9 0x9dc7cfb9e8fb6883bd3a891f6630f1a2235d315095488771a21dcd193c0cb0a3e68ced2e04332a44d18a88d2d44ba443a92a5cc6f38aa6630d)
(br 120
(k 7 9 0x2027d85bc052e2de631b1a23341bcb28b568669bd1215a6f24e63131134fd5a1f6d14b877d1c7da7735448a93445585a53b3b9aa24498de5bab6630f24a26e7d7489d688fb1f5491223ec9444cc55b15)
(br 135
(k 6 10 0x4c92e3bd13011124b9d6544fd3bc518a94592e6fac8fb22c55bbe8e20238994ad49875aa4975bae44d54e4555a27425e8e3acdf0d5491525d6ed1)
(k 7 10 0xd1206e91525cc3444c96a825053b4bc357243466886a465b157494780aac2661364f1dd2f0d5c89f92f0d10d48c0dd21729780ad47e8afa362b4b78fd34244895a8894e95b31808568eb0ca468df3f54b461a2dc5196e4355256ae4a390d275524ed5a5bb462afb))))
(k 7 10 0x49414398bc64b0f1034b8aa9d298c6de2535312625bc6df61733187c0449d926882a56ab91f6d11a2c998898a823bae48da06e920613d3f9e8b0ceceec91325c88d1d552d14bc348fa1a2a45ca65d2173011322465ae955850662b90b92668701099a1b461e15213301acd0c54cc4ac8fa5593154ba5e22e4d1172265a30d03ba454e55ba59315))))))))
(br 119
(br 91
(br 78
(br 100
(k 6 8 0x2226509cc5d059e8485724f24cbf31087c75059e84f8c9ec4c62e095b0cc63a45c3e9cc859089588842a5632eb)
(k 7 12 0x88aa44c94a85859c2e526a89926250cf6a98886ac04a946c3c80901548758b399c0452c8443937315cc141eca513305356023ac98a1d72fb21e3ac8ba5a02b50a92e63a2e60a35497a4b1109b5cc7482cc4da50d2f10e4dc2e2a21ead12fa5a1f11153050e254c74f643c99c744851d99c1499c2d66f1))
(br 84
(br 73
(k 7 10 0x7e91f21a56ccc569eb4387d3411ce24a9193f4b54ccbf3110b7d94387c54879f62450f8587885cccb298cc749497278c1666b312f45e324bc948b98ccce0a4444ce53196492f7d925277310719dca61eeb)
(k 7 10 0x829331d5920df053ec32875c3caec9949053ec8eb25aa9508633856ca4d5308f5344ea8d1aa1a23c5297ad2d1935859ca52223b33454466668a8fd4cd668d1a22c274cce32a51669139a0c8290d4a5927889512b318789143e2a4a45a8b982cf42e60ad121a5cc6487bd54a192194b9879e3334442e5293c667055990d464c9129466669792f37c1421b1d193299dc3dd68b))
(br 90
(k 5 8 0x222993241d532314e93269613248a6c52a2e070d1d2d50934ca62f1)
(br 72
(k 7 12 0xa2a5286ab4668cd2951585a0c2949da8662c44d58092925252b55a25cc3c529d24a5a22b5aa454b324d72fb10a8181ce3a2071d5ca1ab32228cbad32c922a1d2869b42e63b314553622ad50c262a2b115691d24c4692988ab566f1)
(k 7 11 0x23a2b93352c7a8cb0386b24b91155ca6c5c911415e2ad21a5c8ad43de2324b911d99bc44759256ca5661730543c7aa325cb25d69904860a87ca4d5688612029893130d3430c84909212430516729879e572a50993edd214b4510642e1e2660b29688ad265e2cd)))))
(br 67
(br 85
(br 96
(k 6 9 0x414358c24c5131109139c5c94a4e97927454a0c95da11a48994ad1467d2324be4a98a26230325e234758c85946537928612cc9aba4f22b3199f8e91f53b15a3ed143ed66530b)
(k 7 11 0x8eae4c92cc78888ba606891f64444c6772120492a768978832c44b0a327b1193dcc441498c46768964a744a95a2b486b2490ae4da3243ed0364a54b99888e97a6a9dab92b62a324ed0b93263a2f4ad88c0c2e4e70b598ad35444632bd3248a9e222264cc6065b44a445698a0de753b5723c4b9368ad314222c57492f78cd512a3))
(br 90
(br 120
(k 6 8 0x4ce430509b818b99893559898c0d131d2964498227492a2607110b927a898e8b3226422cc9ab06330b)
(br 129
(k 6 8 0x3a4649d31111d3b573310e9222993261a3b4995cacc8c9d28083a64a5b88a24829da2630d4de22c1)
(br 147
(k 6 10 0x297111d33126e4da96414b620ac9465013a5f689088a6488b261a3ed055cacc4e8918688ca744ea1a99416024444ec659213311355d2eb1114a888c35323b536c1)
(k 7 11 0x4c93ac913a59ae4c11313ae2e18305222eb8f84465a8ca6e23ac94463e9920288a744491742c829db3360a6eba6119241460c5e023ac86b044e8b330573050892cd72ed8c8890c244b0407d27cc4eb2253ac918223e9d23f0d75a66234b))))
(br 81
(k 6 10 0x112c1133454895c88a91f32a25830522e3add23ac6ac55a22146d07537885d1d3f4991f76c543b51d32a2572fb0898ea5e2260625e16b5c9d66f15094ba4eac18582260b3121644b0666f1)
(k 7 11 0x82a3af111598893115465a20fd2fc6662ed7d8bd1f6174b71d415e21a24f519344bf3123e8964a744759a11b11415825c91123a88a442b9332530323a2d9231448ae4ac8eb889e22260ac11163060a3ae22c94cacc27491889da4688aa444e9154889d245ab010eb499214d52922ad53b53ad17d875a74454eb4e913012e4d13060a4549097a6a89d1669194c2c4e93349c14264792253a6093b48c45e2ad))))
(br 107
(br 55
(k 7 11 0x415e2ad1d226280a4248687055ca9422ad522aed2f5564a4f156844b54e952a447888ea22891129b98889222e914b45ae54ab52764a6164ec8982b0443cf1948e90ab52c6429e918a8495298329858236527ecc4879e3150ab989d212999cc632a58e84ed16b50529129b22e770f08985aae22a9)
(br 59
(k 7 9 0x14b94aa4830a528d7260c1442d5215260cbd46fb17245449c1497a069dc455a4bc5188999c749dc4552f11114489922281b5448532b95287dbc4464f18eccc3c63a88c0d46132749aaa5222c14dad428e5e355e2548a99da16ab)
(br 51
(k 7 11 0x42c1d2a52a5073b12226a8d225462b4b923a88a16a9498fc4e882902f12e4296b93a56aa50f14ee3a88aa5161729d052ccd3b87aa5260a541aa460882a1e88ced0b44ad5365705c9530f49854c3d4a768b53a47896ab90ba1e333498894088cad48352aa63a16a4852956bc449ae44493652b060a106a53a44db06175f)
(k 7 10 0x9d132445821331154a0c11a7354a4c2657220af12656a43cb920a88bc55a2229916ae921e5aae54a43c28f193c66643e771d27687c45528b1035a95f4be0a2bb1557d3378878c7478d0e1e23a1961a8ccbdf6a3))))
(br 85
(k 7 11 0x192952349911b31294819e25e878c2ca5c45d28922a4496a1293a5114053152cedfaa91314360a0bd449ce2252c738b845d0a737d88aa4aed07d4c91a44c4606c120a414225e31d9791529453dd2893062e18a44c452f23a2548988cfe060a92e52a31533151323a4eaa5242889152da8ad1de22947d14b1d74a2616a3)
(br 81
(k 7 12 0x57c4c6871720675915a1a632f1a260a5229573331824c94a44cdc4dd0d1a2d55498222b0b20290a6260ccd726f0ed48854c750223a2a616e922ad16a85e94b450bd499da52ca481202d53c84a51d45d5268c543462eeb22ec132bec8b91774a022168ea0ab9206324bcd54de22264c520274a62609d48c9d28981ad481898c16661aa82cc488b0488c565e475114d474d34a39f6264c5224759bc5616f1)
(br 77
(k 7 11 0xa530531252e918242d530d2e468972355294dc7d434998f221b3337cc5524c49ba4e8ba770d60c142e460a630599898983054467645616f110b78a223c4b91175c9b662202889aaa91aae921a989d2b95288b98582b5)
(br 69
(br 82
(k 7 12 0x2b9eb291da889d33711744483549330d2e4399014c937548419cda22a61a4846f5cc144051154932222e9207016a88ecc48bc05215cad43a5fa445171a3050d13a6e6afa97290d18289188cdce61fb2145c81c75721d298c45aa1533144493c8491296379861ac9)
(k 7 10 0x40cf156c80a2286bac80a223b6322648ab4437ae60a45449a2b051331178ab4949aa2d41be06f18e90d3c48aa6275cdc345013c69a932328aa1a6f828f13f4b510d82bae2223a8ba2286cc44c60a8b92988bad92a9))
(br 84
(k 7 12 0xb521ac93c43ad3182992789648ea2278886a95313ad936122e436764c51d25278a63050b53c63a828a54c5930d99894a32a585d7c999d642c9894b33192eb278d53c478899cbd198693cb28321652a667588290586ccd0b219bc4bd3b8e851d3b39bae2e1314ac7498c359221a94a9448c5616fb)
(k 6 9 0x3a4c94a4d52e4f2a510d41915405f619b0b44515788fb0fb9db247d87364c3421b3b64b554a910a53ad722233f1aa5ca95311194465e8bbacc2294749723ed92eb939e2b5)))))))))
(br 135
(br 91
(br 143
(k 7 12 0x4c4405325499268ceca6837c44f999864c745698a1fa9768c46773f0489cc7e0f9afc6c7cd2c688b97cd0d2eb315213b316485994b714ec1854b454c572294b94c4949155ca629516652a63456882a6022a4c94a8996295a455a33b888b92628caa45ccee3a0829be66b90c5af91926cad98c6df28b)
(br 167
(br 89
(k 7 10 0x6897262a0c274d23aa2c265722658a2153a3aa5c49666123293d63615b297ca0a3c4b9414388ca4a98af9af8c90f148a0c549e24e9729713a2a4929f532253194951a4952273858fc3c6665c4f58d89915b297ca0a1e2465931d0f2184a742be6be1525c93364a4c4ea5c19319489ce164f)
(br 69
(k 7 12 0x48573174744ca6675c442e5d63562246df22a4b92949d1d62e54a6b07154973311f2c5b884cc6c45d055ca9482bac1f5725a98af9a2c0454852c85726488bd0d1b13a78cee222e4f18ebd488a3a3251146e6211d5ccc54a8a8a1c45d60d6712d4c90a535ae494ab44cb15f319)
(br 139
(k 7 11 0xf92955283073548c92e439aa5263f13246522465014e9923347cb14b9274b54d88089554972791d67cad45ca628c9eac94993c344b992a028c890bd4a1c04a1c64b213ab91a264bd5013e873324d52e46a973430d209f8ba292b1b9889d10701083409aad123a41ae5f6132649f2812747c9024cae58a97)
(k 6 9 0x29499274a70a580a6c8ea220994e9e3111e31d7a899267114740f1324e64f4cc2c2a5f2758a598ca6333f))))
(br 83
(k 7 12 0x11ad10e678a644051939880d653120499788b0c3531465929d0f13e4c61e26494a599f345085993299f94b8bc64ce404d1232f91434650d9f966f11a22cec22ce32c9398529f2631298ca1b3f37a44a58f2428de50ce646445e86733d855494cc6668da87197c88c9cc6f758274f13593c464f5329224e99c32522324794c9cd66a9)
(br 191
(br 23
(k 6 10 0x4bbec222f5435199790d948631064bacc8b98d2c688b3788549e27b808314aed14f145be6322cc3e51dafa2d1798ccc3c50d599010f14cc448cbe5163344ea5c25e623450b0d0d198b562f43)
(k 7 10 0xb5bed0b1e217278d7e624665e3ee534b232132f58887ac4475c64b29686aa0a355052ccbc869aa5c93a4dc5e620ead10e64bc0445e028ca74809a2d51ea8cbc66b430b3649a27892914a7c8f159d16021453c516f98c929252465e35f19a54c5e6333))
(br 35
(br 125
(k 4 7 0x29493034696a98b9eca5a5eb316697)
(br 161
(k 7 12 0x649f29520c7ca6c649e268a022a4a52754d078aa4c97acec528f18aa6622324f13443ac7a2e499a28d1264a90ea37ae65f0182945465f28b13aa388cd7df24845ca1b2f829253d616b31521b662404d11317aaa4b90a9408e65c93a98c654a434d5106b98a94528b194c5f251d2f17)
(k 6 9 0x1251672f3ac8bd2c8c88b8688b11d45c65f247494c048889194a3b1959ccc88894b551112d4a6aaa522294bae0247490a52a5202eb8691722c4b9493c5164f08d3c4c986a46633b)))
(k 7 8 0x2423160223a9786cec45a024650186878a2d017c88ec650120d67330ad488c94e8a9264a52cd064bbec7592e829f21a27c9527b8b83c506975988ac04c91a286a02d51e268832a64a980c148cbe51743))))))
(br 83
(br 139
(br 100
(k 6 10 0x22a475294852a485133d152455133125a9a8c19e8c52343a8fa46aa662f5054cccfbb0ace3468694848b149da66a91a34398c3452c27686973a8f9304a1a5d023ed4b50c3195298a74e719)
(br 75
(k 7 10 0x94cfc3064a18b4f8cc2c988f50b262c045498b31a7c6c5860244501356e63048926440a22a92620be8162c069f3b125888aac950d68840a22acc946acd43f68a3f69f298090d3ee334b12543582888c126488a6aa90f289809f24848acd49aa226ac94565330d68931135bf8bd3e535afd1498c363343)
(br 70
(k 6 9 0x2872546411298a74c22244ea662a13a8966c042f91933aa4a29458c8d65661a10b19529254650d75894a328526633b346aaa662d1)
(k 7 11 0x52e52eb22a4d5130130444862a75321fa4dc04f94884f19d82ab0e64c8f6304a94987b15a549a2734085d152931a26095262a047ea32a53382f66a88a24344ba88a74404d13066a46622991824ea9413139b44a54ea04be122752643451926d325d08ca455650d331120215a912ac9d8ca94628a54e8f93ad524c4f560a043ad5260a4c9e79))))
(br 151
(br 89
(k 6 10 0x23499aca3a80aa42ae3a82b04d111918a9aa331bb188c9a29da18792ac549a28da5c44448869264f21a8c9cd2224c3d532489cd522327a9cd2ec9)
(k 7 11 0x1152446a9433559a898089d22a9922a9106f66a25e20d546cc5a211b312524e9aa78a1b155487d0de3ca548ca2a66a44896098c788f17a864d85291ea264a1a36b2f18c8c91ea86bc5198e8648a94e9e2f52872513255a5250cc52b29d78c6622094a26622264af113178aa4868ded109eaa4d186b25ab3f))
(br 175
(br 124
(k 7 12 0xab355331aa78d0c1ab214a431966899e9210912a4df2956840c858a12244aac558ad409e440bc42a67a44b26631314996a629a9661526094ab39484abf437aa4636ac7c608cd4886f548a92864f2cd2f01019d5678c4c3150278d0e7e15678ccd4312a448f1428a1b34c9489cc8d89ecd499a1a5d6719)
(br 130
(k 6 9 0x4c5925149894a73355a31f1a22658230498b455226268aa5930d14a2259a2645994531a253a26478a2582534869e294cc4eb2cc94b055301)
(k 7 11 0x912242266af10c62951ad11263c4dea9262254d186b2432444bc642345ea28294b064a0c6c112e294c9338c939acc326873f8cc2c235669f849ace52868894640e244ca51940a5c26cfa7a9128caad8206344d342788931b046086354cc49a8992f526b324a8c889464a989cfde24cc608a99893ca698246d4b4ee6263112469192555226646696734887b60acc78a1a3c5ea8ccfd931d)))
(br 55
(br 133
(k 6 9 0x32454d34f9044ca64a325eac10c17a894b064a4f125a788a9e268a44449f2a91e2c19b98c326424f4ad948c93c5ea1a27d98a7515a6298224592ab1827dca6333f)
(k 7 12 0x20b432862b27aa3aa999b04f91925498225313405f24f0f12a63a4ddf219254983377d8a91378ea6a94a44c1a5a8663079182891d6a9929ea47cc58c9193ae3a2b4c5354a18852058b197c90d3acfb94cfc34421aa54c488c5522c922a44aa49ba0a254898eb046095210d22f93187aa1ac1262869eac903266268a93298fc44558fd8fbe67f3b))
(k 6 8 0x4cc8c9e27ccfc9b8fb9a98c4b952358e63f4a915239b249e2ac8d13139b24c73b24a2c2789f7199fa7618e6f0b)))))
(br 107
(br 55
(br 69
(k 7 10 0xf11f2a51aa82840923293542531948bc5f2ad0f956880a52fd52ae47e8e21c63207e9454ab998897225e24744c66689ca44c512f16a889089a68895ed0c4494b33078a5d8a5691546c62a04f17a85d2f5133b8885e931a6ddcb08d5a6d7c5ea9a4b535afd0c78a6a1c4ad949293549e91256bc69b130656295a3f4ad94961534bd252fd2b5724f42ecc494a62ad78cedf2a9)
(k 6 9 0x30448aac7c9829b1295a9729711d4baa4262f9548f942d22152951c4608a57c91d1955275111549727cb152e304f9315364f0f15a91b5485e94a7ca447c94a44aa55663))
(br 75
(br 39
(k 7 13 0x1524ececa1a7653e163f1fa161549fb3b7ca0a4ee22858c12d4a51e26aaa4ea4d47ec148cc2d3a2629abe51162ddc5297285827532b309d0ea815a94a712e6321f43aacc3aa0c888716aa2d524458b2f)
(k 7 10 0xb5304a92e46095337172414f9afd0c609e24c5723c6260fd94ae42256a22552f16a93150c9a935afc4df22f462a627acee233f09913244bc56a204a1c4457e3a7ca22670f9af9119797d5250c2a63a7ca048ca95728b05c953594d6261825cd0e0a57c9ad0df22a41cd1a54a2432d0e223e45048e9c632464f588aa48c91994b04504ba49ae616b3))
(br 47
(k 7 10 0x222a91435a92f548f639a6446572548f1828b985a745c88d6087354a4c4291a304b91aa35622a99fa8c5289da87114c8a52b5f213a4cad49488d829434edf24ee22ad78893232a55c898bc44c52f8c92f26244d7de31d14a408f252cb0a633b50de2f90f599a86405311e2f59dc45528b)
(br 124
(k 6 7 0x2e449a32a910249ab4499361533f519e4205524051952a0c2229894a9b54854c04b91fa85ab522ab)
(k 7 12 0xb913a56bc444aa42256a0e2a50ab52acc22d3f44966f15485d2049313d4c5521174b21632a55c859a4c46a8c469e29b60c74528a55989b60c2c5a8b52b5e25c844a6c9360c145a88aced2216644ad422666416869dab5e24545189b56bc58222426cb39bc2c1c6327a98224d66144bd44ccc49912294892bd0c8a8c1808f52b4c5988409ab3144ced5311)))))
(br 89
(br 133
(k 6 10 0x34926b925f2118a44ac2f12426086522623250b997e8e57c506bf59a1a6e252b0a237b0f92f5113ca531b222b98594d68673a7c64a09826489d2ac50e6b1b889e2f5)
(br 136
(k 6 8 0x11a8c88d47d1932ca48c82349939d2d529d2324a6624c69e2a480a6f63978f54668f1b132132731a24ca765f43)
(k 7 12 0x3a8c1a7c4d1b52c306369318278cd460a332f0f154a7e3043a932a918238a4ab0c6652182751825f89d1c8d87888ca6572225575f89b242e4c9192d143454c063647d214c4689932d1a32fa1c144a5358ca26203294c494a6a5e9fb19a591927a8c8a94489962cd44d416d573d89a32c9af85cc042e686334bd8dc668ef9)))
(br 139
(br 161
(br 92
(k 6 8 0x1611647c97a4cd648cb243e8e22628ca7506a510192a420fa8b13a8314a40a6eb24f1ea3d6028c84dc064a314894645ebd45e9193d54a504bd40a6e4251c93204c909d4da96625f)
(k 7 10 0x89609114c90d8c9317c84ea1b193d592b50504e2c98687c9c49b8090d26438b25a227413cf286b0499325ea26ab29c495204326630d0e29d8ca944be028c91146662203250f59e9114eabb318d8c94641c54d5285964cc61a3444a91220c8968cc5aaa9))
(br 125
(k 7 12 0x3f4711071931452a649aa3289092ca616081296c29ea9f297e94753c94965585022054b4b8cb044654ad116153e422c22969f297e97324ab0d1d4f1020bf2f52d2e322028ca058ab926253e528c8a7973a3ca4a7a8f19b091d2334123b3129e5667ea3ca4b224b0115986a4a29497c76c3190fda7ab24f5612763b29a59614044eb466aa9)
(k 7 12 0x11113ad154c9468c3452929435525cc64516023d66218231643254050d07eb04d1406534bb387ea83250548c17eca6022a5ea7d08e9649b54cc4445ea4c602c5a7c6c889723152114d5c9ab31808a929ab9324628a598c061a1527d11a5356144553310ab549722e4ab64b143e88d26aa92229b988b92ad8b01a7cec29e812b2a7c8572129a79f5827a94f316330b)))
(br 69
(br 84
(k 7 12 0x23e9292f86ca4389733125ef107ecc627192624c4f18693146cb8d352f808993f5a3052022e6620718fae44ee3f011133123a98b16e211db0974fd1c5131fb314a8a5d8494bf632f90ca68a5e11a8eced1b4a49d4a89dc7c12a9d9da3731131808f59b9121eb690e24abad314e826bd48978d0c9884ac7cf59db16e3111114a93144931275a2254652521d47197b461ad5)
(k 7 11 0x24cc94142f4de474bd40a6c2559220b3d3d48ec648e9214c50182a6d7250c4ec44d568a948097231592464c57c8991373551240be46ab240a238cc63a265f2b9a8862b2462ae40e3055ccc48c8812658af9908f94c44693662a331b24a989f3430c57cc4de2b5))
(br 159
(br 133
(k 6 10 0x4f47eae4f11e2264a52f573210a53a9325e86693a5ed0cb226529255f61e2752f42e6eab0a0440a3a99172b0b24a7c458b1926e18b378c99225a8e97b195c9154643ec75e2f5)
(k 7 11 0xfb161152d1868528de49bf454bc44bd52d17dca498a9e12f5497e1a2e444b263e15686b04c904faf88133898c94fd37ae42a61a92bc6271d14a548a52a47e4c8895e8bd978c54c54f04eaa52a1aaa9448a96898b1f9dc445c8fd0c53f6c2b9356762f55f8c88112a448faab0e23ebc4908710e2fd988fd3ea3eb91565c9e21564f40b1626f9))
(br 39
(k 7 11 0x242b996a6a989357cc4c3e5114a5fa6288ecc44c55329afa6b1b0b9929eb0b1f288a4a4451d414648a5325f282d7e6214b5f064cc6bea93f6524947cb149e8cb01222f513ad19ad2c5a9523d57a4c93182832c05f2484f50d5548795cc961743)
(br 84
(k 6 9 0x9ba867921689a868d99c4a9cca19ec57d0b50c98a6a94d1ee21f45ea248d9d4afd0d825f12d4c5f246e221fb1b1e3138ea521f288c6e3e2031b50e0a6f)
(k 7 9 0x3e4c92268da169ba86c1125192f5858c132462be626ab1e26084ab06521f495315f23153d21a710de9523af56484099cafa862f68e5f1366285ea6e36859113e505a19bd12b51137c9138ea0a415297ea164947ea631d3e41aa40bedfb29a39253e498c1686b9))))))))))
(br 143
(br 75
(br 140
(br 139
(k 7 11 0x13f434a0a7eb92067ea23451fa5a87edf502485455296e0b798d86075314a584913f5729485ca44b53f63a4e4fd4468a19288902b50cd474c944652a907541a945288317d92b975d2c4fd5127b693f652334688e2a54e8912f49d192fd5c9294d51113a13a752054e48b268b43)
(br 169
(k 7 13 0x3344e97b2128c38972b5172fd1453342c84f3892aa56090d275922d4fd549725d14a4e99a5e98a3f454ad44e94a5a97a6297c94adeaa3149d334a8a8c9124e98bf4a31116a7e9223f52d245a21747126296bf572ed172a2873204b9488b95a92d4c5fa1525b9729125aa32d6071d1322054a5c9314754625b4312db4c6d222f51b908ed4756a14a81122408e2b90a92e4c598c6dfaf9)
(br 129
(k 5 8 0xd1324a528cb52a45ebe44a6c2304b90715ca8cb50b996a46d71d)
(br 89
(k 7 10 0x5ca8b051fb1d08ea44b5172fdb5ca45ca3a7ca223b4c91da64a23830cd88d8c325fa88dae52eb2b62d4b7b1911282f956ca2d8eee17a4ec84b53f47ebe47e89d245a2edafc6c6697213ab99096a7e977a293725a5e9fab91fb297c87590d48cbc6685e9cc39c3522a2dde2343)
(k 7 11 0x14543419a9128ca6ef113ec294b9b48828b9294bd7cd7e42152afca5fa404a7c4521222a95a8b53f5210fdbbc9cbbd147e96aa2c44949213f572f9a1868a54889dab51374363a3e652a91f294ae5d68b)))))
(br 104
(br 130
(k 7 12 0x16e9508d53a24991924ca94528b73eae42354e2656e15d4a5cda4324a1a4ea8a668a235662656e3254a6d1324696e2648d59857324995285a545a1cb5732113b50e2e5155181a8c4c4694a9925253154854cc32d4843ecc572fd)
(k 7 10 0x9d54cd45cadcfd16e294b78085cce5fad514a9a9155b8b97ebb42a4b7468b74d5322a52916eb95292902f8eb38d454a5bc5daa2dc8924e89ca44a513af9fab976cb48a93b86a064d527122b7276fd768a1c34204755389d5cbf62e0fa4a94a5714a5b9527eb5454a7622c9))
(br 77
(k 7 11 0x11d629aa242815eba44894a5ebe440df28b8f94a517519177eaa47c9038e91d354bd2948987181bb65244cb72962eb92068e840e52b97685cc4c4d636948916a973037c815e9729112bd1827c86f4486f54cee22183291aaa93e46aba4b98bad45aa0225289404818d30d608436226aad498bf55214a2e9e415d4a7114a769a4308b5449bd7305)
(br 68
(br 84
(k 6 11 0x1f9d48e91d3e65a6f057dd294c74f929a38c5e5a405314460aa322eeb0ae205112f85e9038e880c0e5af94143e9378ec44deb5)
(k 7 12 0x2e460a42808918891174ad464a0a1f282b3496a0ad53254e325664157223a810d5809d33523ac924e1232798a42ed12274c456a711016a8e9117909d7015e90548482a8d820d553967313a592404bd3a56a8d1d206d8aae4ed10344d731d648b92623ea3a76ad5f20dea5aaa3292274ad622c5))
(br 158
(br 100
(k 7 13 0x69122751d67d10d3e85853a5a9048113b2121a914a88bc84915cadc748948418bc848124572fd2863e6262e5fa2e60a47449d435a9fa1845b48ca4a1ba541869c489913435da2e5f2484fd16a53d14a0c34a0a4298a74418fa3887eced432fae62ec5)
(k 7 10 0x549297e83b4e21db4b7eca56a1c43f47ea9652262fd54a560ac12422a43b4cb271dafd949171fb290712dcfd94bb65a30438cc60ab90712de521fafb50c7e8a575d2e2e0c52de97178eba42de0628cfd14b7eae60af9))
(br 167
(br 50
(k 7 9 0xfd94ae47ea522a63ae907eade2f0116e205fa3f5da45cb71faa9748b71faa916e7eae5f22a4b980cb43f5721fb29748e92dc94a5afd315f21fb293549aa5af98092f1017e98b3b13a5e9da7eca4748993a56e548a92658b4188ad4304a980880adca33f57305)
(br 32
(k 7 12 0x15252cb4629fac9193110b52a6030507d5e95228c7e9013a4e2a52dc1f4952f5faa92bca47c9920fd74b254e1213f592a71f264aa4475927cad58a810b5809522dc4c56e95131368fd475113eb15929d0c93e8a916e98b252a245052d6022d45a9c464a9dd2d50a5388b55490520a6f0e2a5122c97e92120afd5b83f5215bc147eb253a2048aa42c9474a0be58ab9)
(k 6 10 0x13a9685a96ec913aa9989f45a9822dd924a4d5275529514e5b87c9f4715a88ba049d54c045b8810e2d5549290e2d55a88135440b254ee922239845d92a71d6325faa90fd649f2b54088eb253ac5)))
(br 50
(k 7 13 0xeb50cb75061ab53142f4b72d533011dac10b723a4cb156af916e2646aa22915aba494a3a4052928cfd969014a44a4fa8ebe420d223ea3b115aaa43f57a9490116f296a9133f5298e89318a7ea05f213b94bf5da2dca33f60ab9)
(k 7 11 0xc92cc2528130ad4669822cd92202993256a7118209560ca4f93a56a4ec5aba592fd0993e4e95a90d2541b6621b4794aa7592b706acb44ed2986b2522325d62f49d3552d276c97e81c4f63e902615aaa44c91154896a05d2282817c9110f981a2e8103b45e770d2061f62240d4b8ba7592c5))))))))
(br 91
(br 125
(k 5 7 0x1226f0d5489ec8b96693132202995a8b31ec36a1c9494a3554e6f488649ec5ca1d3a5b)
(br 100
(k 6 10 0x1274b081a454e6f043a648191537a9d2214b40e628aa1c7b4e96c2b857297154c8475494b4e89ea32455a31b22b0d1151a26d4cae48aa747e3e4de8b)
(br 90
(k 5 7 0xa514a9914b888a56aba4498748faa545aa440841a649b3089b8184a50637a2d52f9)
(k 7 11 0x12947448953110732754b171175291d59d7c6894a2c729549bc4c95a528529bd721f2996686122a59b152214a48c451d11d3f57294a36f954a0c5293a15a8b20c4a632f96689910d8ca524c8f22b4a537a2da2141afa941d54a242a51fa0c3e55a529bc9d5c8234e645cccfd2667ed2c3e6667ea0c8188697333172fd459bd5305))))
(br 83
(br 100
(br 81
(k 6 7 0x4e8ea469ac2c8894550336a1c13b19225f645ca9af97c35662354f94a88ca34918a848c54f954a066f)
(k 7 14 0x195273f4329126d0653590d35446d0d81a1cb62333f3e4869aa21a6a98c87151353151921c0cde13d7d9fa206326b095464d13150234519868d16a9114347eb44c51827cc64ca8713d749a21f2e9345fa4358a4548dbe6326f27a441f6621f240c663a119219be661a28d7e86b06acf5197c9bd22a913f40d0e3d88d314be2a4fd46436a6a7ea322625f62a1c9e9d))
(br 125
(k 6 10 0x76b04475026aba47686a98a992a4c180994669aa23acd11ad5749822fa9a97c8e9bd52891354a4a51530511ad5809293b50560ab4102c1a28cd2a4a28cac18288106f94aa4c18e9db19)
(k 7 13 0x1a266a443d9119baa435946244c519ad12da743c8d151888a64d14e91d445525f146295221d71d549bc13b114c9a228d52232cd3449392128c994ce3224c957eb04a5a6ea91194047ea6f11548cd68894a6ea2cd44cc4494bb582650cd2960254a74f23443e52a44b04449467eaa4df05)))
(br 67
(br 90
(br 129
(k 6 8 0x22430460be5da9b102263052c31d648c176c9c649d280860a6df33523a204306c2c98b856a05f319)
(br 147
(k 6 8 0x26a888ed4467e5b1d2648ed326625995f758ad15b3115aeb1fa2c4c9d20fa9d648b93a44453ac936852e229975888a6486b2482ae56644ceb17215e52a9d2d824f)
(br 48
(k 6 9 0x3f47c992c510da593a444f94ac647ea32464c54c9174d96c7c8c92e53a23a889f2991929d628f923a3ae1a9927e9d8c8b90995cbe4434b9a5b05364f)
(k 7 12 0x3044cbe6a6464f94467e3262e5b2221db315c8b323331648ad265f28b12a31532172f9305364049b315194e87cae449b04123290ed5c902f9569364ebf42ba1a4087c982935c8254ad489ed3b19059c45323b5722229913188a7592132b97cb16964f))))
(br 100
(k 6 8 0x8e9b48922a44c648ebf422e2ec50689724458a994585c8ca4a8b96293d22b31374488a9f244c648bb1572a3)
(k 7 11 0x444ed334c113ab90c10e6278eb66a46227683989e917cab41826688b628c548c4566434628629cd23113b55a8d1fa62a3a27efd27f1976893232ed598bd252810814e89d68cd423602d509d68bb55a354e93448ea2e1fa8ccfd0376ae546fb11a11ac14c82630344b054628c27622993e43799a51b4428d121cc8349b055a0ed1753a24ced1bd47191da449f260a6c598a37c89560bf57305)))
(k 7 9 0x931528b2bea313a23a8b3054a1f288cccaf9f288bf5528315a22ca34c84ea0d7224d830509d264a941946119529db4b20b0323288aa516b503f5728b5288b13145c44f95487e8490c3213f54ab93060a1122329ebf572a514a22622a90a94590581a6d6a6f)))))
(br 55
(br 151
(br 83
(br 100
(k 7 11 0xa8a54789aa8d2168688d8c98b2121a1d5d20eae94351a455114358a6d2327a90d688f53460640c2629fcee1a974552aa307aa1a95226160ea958cb04249433151d2373108d9898af53ec4a9023451b0d51aa4486162953f4c6222dc8d1e2c58a921475f63048ecc4476533f45632314518b7430ca16c65a1d84455524558a4556f3d18a3894a60a2b190b736b461a91)
(br 84
(k 6 10 0x86c1444bc43c51245531469241cc6a90de2086f14489fa1b291f63c51986c75111f686b552e9108578a22829aa3555340c86d348ccfc889ab314b919414a1aa6f18a840bc4fb41582a3)
(br 96
(k 6 8 0x4144491d445e22628982cd4505d24849f89f297da0a225e30b10225255cf54a2b4cd13340912bd888a5aa6fb8e84a8632ad125b28e0b19)
(k 7 9 0x8caf52e2f4ad3c912f11195e8bd1b58a25c790e6788f16aa259ae91e223331255461aae94648ca952ed11a2355d242d5646c8e90b475aae97d84352ec50ab4bb34d109fc2ebe336668ea96321298aadc8891976b14474d5445d24751942d120ed8cbed1b27f0b4bb35e291))))
(br 107
(k 7 11 0x1aa75388b9629dc62a335310131512315728b0b506185ae45cb152e4645cc2d22ab1154892645888a443548d8aa0a8b7881ce0a9360ab42329155886a32c10eae92e52e234475055cc6516a5116294c1998971e3151d221aa58cc2c20d4a789563152f1148886a228b111a991145a5d6aa9)
(br 75
(br 98
(k 6 8 0x8d21a8cb24858b9868f11225a9d6b98cbb42add216a48c35921230d3ed731d0c928d524ed6a122a95e85aaa44a8fac927692a255711)
(br 68
(k 6 9 0xc91d23c4f5404e9468e920b438c9191e26aba616b52226a97a1f531222e95a88cc751105d1c60288c15d6a9)
(br 58
(k 6 10 0x2459260c2c4c4771f71960992a3192475d2254409c632a521a4a6026490d8c83bc2dd2b507d9393561a433b8e93443ed198ea548e9f48da3286a3a71489014646a8e30d21a85ba56a2331d355d6a9)
(k 7 10 0xeeb9074992d53b972354e2a5122468f13a4c93d464c2cfa0fb0b5cad4949aa245e214d32a461a2457221a66a44e2a910d5ca321d71923441572b71aa3ad7271528c92e45cc050d4644a91ae95a9194449dc347493b869f71d1014660a88a3aeb1d21ec7186ad55261))))
(k 7 10 0x30460912911124750d2f4cd60c645ab1460898c6572262c1324b93a8f11dab92222e62ac962a8c466624662a2350b4648ca4d821c48d448889daf162ab45c88ac64fb222c5488244c27b22a75a2d52414831d24a43ac34b98c8a6a42b982a2d4ab7))))
(br 159
(br 133
(br 140
(k 7 10 0xab1f2b52dc5484910a5b60866be4a548a9c5c8b99085bb152210d94d0ce95aa5ca19d247460d14e61f228ceb374088eaa466b061a25af93b51d5c874c74ed19b1115296be5562350d47496be46891d609d41a475444a548b34b794a542443b502869d42d5d3294b87314648cdc3ac3460946435232953844ba44e4eac51821949548a9d56c9)
(br 125
(k 6 8 0x5c95a54bc42b51a305da24448a25921930d2e45c9d2ab52c845c95a2a4869fab94b8a9122c90a50657e9d67a1e28156b054f29)
(br 134
(k 7 9 0x529aab909125d723f43aa455223b3760aac25d724dd820f59bca5d2b51822b4b94893347552182a70e95a9729730bc4254a912ac10ca2ad299e8909b5a2915393b2acb0ca49095694cf44ee3a94bd52ec9)
(k 7 10 0x68cb4408a96a88ea42b94b890a22952244b912c555b24568f94756a0c51a2c92da454e1dab909ebe4c914eed90b152ef105cca56a2832d47450d2f296486096a9b2a44cd5260a9c94929a287d0fb295aa5de2f50609f4cd948914449e912c18ea820979bca56a0896091548a9c0eb3d5045196b3794a5d922e4b5122ab2a41f4891b5224a51d60a9c4887d5a86d2463a156c92e45b51a3e912b590a5de2e9))))
(br 137
(br 124
(k 7 11 0xa909728ea6c50a9408c55c8911466688919aa748d7c4b8a74889728d8b530e9489faa955c647e8e98c8614d8616291112244aac8c98a8126290a32b94bad4315461120b68962aac7e8e962ae52e35431502971fa54e32911026aaa54ec9136488891362a6cd8ca442487d48aa54e1729b172712a45c8da2e6425ab152ef1)
(br 136
(k 7 10 0x2b4a30c536867136f144ad417a81a995640c9518a464c281a44a9648a90c9629129178a9c2948eaa4b52f4c54089daa462b261a4647eb24a91921f5521933b54d12c555855b1474a323c922bd2324958ab52a5e297)
(k 7 11 0x25d1918a869722e546242c53f43f52f19558972428ca454ec91727d848a9d92204b98cb445696a53892b14b54bbc412f534095625a9712e90ad44ba63195c862854a265aab0bd2a6a9408891fa519528124557197485cb14408fd31572970a9868a31d28ca44a9409aaa7097244c22454e2544e52a3ea5d8a12ec544aad9229cc923274af44dae44652e4dad413c92488e9494b54baa5e31d)))
(br 129
(k 7 12 0x6a8f564ca43448696ec9769257cc543a4c5a28a9aac56ca662157355ac245564bd4e9e262628c5538ad3344a92ec5b0d4e6f1926a629292ae6286844cd4b71e2c5928235d286d443a6e72910e6b08d60952a28875a8cd15b2d10f0d48984528b54695a294915157a8917ac58cc445a8892a5e23245a952f17a85ab041d552f10c53b8c57ab261a0a32454e558a994cc4c5061609530d26262d3e331d)
(k 7 11 0x11a54ca45188d76c54649724898276830ad4c120455a15f254874cb47ab2454cdc2056a4a58230494a459a16e98ca552122cd2a5571915a18a8ca44c1539375491955bc622324608ab668c118a8c95691789531118a5496a30455982a96489b2a5e22a455c46331d19278bb61b33))))
(br 167
(br 133
(br 129
(k 6 10 0x1150f18ebd4558c13e55a2ad4a3049119260a8c66aac7cad43348d9ba96b209248a9ca327a8ea5cab54c641d2915596a25c889f2b51d2245417caad2b25)
(br 59
(k 7 12 0xa710c66952518e9a6a9417229cad7896c4348842922f1122c951c543a5192d4648a72b5e2912d886f9232354409aa7524a8ea42ab749214a519415723d4b9314e9788e91d32127a7aca5922e47a98af124a94a723c642e9a68a53c431556c9222788d53c522a90da51922464c941642b98a88dba4314a9a08c55ac94749da6692162c65f297)
(k 7 12 0x50572649214a5d2a51d292be4325053c54ec10fb16af50fb3c5227e96ae994945928b93ed251e23c69a94956e990a5c74a4a192829e2a7608f5528a2c94244a52d4b9a2ca43c4e994a4b1b24a6291b7487eca5251d33d5cc852e4f0c15a8a9076ae62a529f2915590e26ec925478b34a91153e6320559ab3d475d315648f978a4419a9174a0a12244ba59278b054e63)))
(br 137
(br 124
(k 7 9 0x2b4ab0f1458fa748ab3c58ab51221fae9464a96482b5362b63254a45e2a71925e94a26cfd5a892bf5722d49e972c93c4fa2d4c90a99b8b594c65d216a81081226a6514b581aac9284f54e42b905b13c8b90bc58a97)
(br 75
(k 7 12 0x911197d98ab90fd3e855c858ac9051aa44ded3714082a4c59bdc5221732d0ab62b2642e917a2256a5c9921f4fb25ae954bc4156c93c4b20a9324f19da5255da4fa157690f19093516a48aa65b4d7487496a54a042a69a5ebc45494d40912ab62c445a992295a2464fd5c94d2e496a2292bc58aed)
(k 6 9 0x29c53b2474855a46321d24f40d92a50e9055b164231522c90e954bc63a1e2254f13eda2a323278a45db15)))
(br 141
(br 130
(k 6 10 0xa0a42b932456972c11534bb44448892947d14a60b5d363445694a5aa24c1468d10ad45ae56e4a451bec539127d54c04152eb3e4c12c9f605935d1729bb84692e4ceaa590a94bbec60b5ea719)
(br 124
(k 7 10 0x60aacf12d4b71033eaa45abf45e94a5c952555312a5562da972dca95ac04122ab1294bad5362ac96ad5522a44b5294bad4c97eba4334ad458b5294ad2ac44922bd14a5a89156ca4b2444ed152cd1525cbf44395694ab66217aa90bd4bad45e99aab098a5299b34bda9a9dd319)
(br 136
(k 7 10 0x7e8895aaa45a8fd648a978bd45056a2447916a890896baa65b0105c51ac9294bd2d6861e33b2f444aad52e91295a97a2535305935c66ba653775285935d821d3297585a95a8715d45ca4948cd55d4e6319)
(k 7 9 0x50c4492e234cd528a55bc042d602fd19216d51922a90fb5cade2a1f6c12625a9f6b903aa95f6e91eac97ec74344c117281bc64a2dc68972fd7d9290a32462b470a5488b94b868972977e82e5d69728c94a62918ad4e32ed))))
(br 153
(k 7 11 0x44bc51d18a4b5523a5030e2a90a554cdc809ea74d2d6a2aca525255bd5922a60a3e4469127ab05e3110a97e9da153292ae222a4b98282e5fb313b45cc1422d5394957115282e55354c15d62a6fd2063f6a70510e2f5af116085594b031e2122a51aea91aead94a2c16a56a1e062e4ad2a4a545d7c3aa52122ad4397b4707494e5eaa4a5b08bd14aab888a504f24506a97ed4df319)
(k 6 9 0x12118a20a1d2918ea5d531520a7c8124b5b0a4af98c828cab18b5396ba5250a32a582528a30c24498a9128c662303)))))
(br 133
(br 124
(k 6 10 0x4852912e2e444a7ac52b5e23c653131722448dd04314a9408ad4898337558975ac942c359516668983bb34a2b166e48545a18c12a456a45af19)
(br 96
(k 6 11 0x1e24cdd31d2832512f21044becc93c5055390d3a52f2914594a764f0929f73b50c244a2495db375398c35e663d494b5e6f03)
(k 7 14 0x12114e54b44559525aba4f118a5a862c74d57484e63ae93c5031e274ad4913f552354ed41494a764f0c58e9aa76a0a775c83ecf490b149e8ef0d23ae913b8e94194bd59214390ae4629297a8a92e61af1121a185aca51d9bba69a9714112f215c8a0a423bc34a8a82f5649a21f6648754f6831d0c6278ee81ca44bc85d21af031225c851485d268da632a5)))
(br 137
(br 124
(k 7 12 0x1229b242c5122a914a236913f55235c90a6ec55c8a2a427ea5ca3206912a557191364489b308616287d3a44ddd2610a9929d289065449375c9253f502c54bad43154618a1f552810fa7488962aac7e98ab94b8971224aaa54ec914656838a9cbd2e4b514ead8c88da66a72f4b52e453ab5360ea5c91256cc49493d8ea4a7d0ad48b5d5227aa6c845189722e861169b2b69b3112e1ed3653c958af1)
(br 118
(k 6 10 0x4644886113d6b3116a4892d2d4c50eefd988c51fb318ca5c7d8a52e5194bb4409f31539190e36118b4d3f52ec9136628ab28c4588b44ab42b54622522a79884c6336149462d352ef1)
(k 7 12 0x2d4ad2a5e2890a97d96a2d4468e2ad2a5e2435933116a648b522ca96ba94315d20a2e93c55231572584fd314e96485492eb9324b0a42e952890ae43ecab48a42e92c2a8a42c91d229d925c89ea5d522d49b1aea944bc69a3147da32a50895abc4558ab0a33f49a62a06323a43a9c47d225e2a91362a51222d4a464a54bae4464893152e1e29111a62a5c6a892a953b26631d)))
(br 141
(br 124
(k 6 10 0x6096a549f4ad13654a245596afd26e16a64d0dfae9131548459130509b4bad6870109729c7e8615ba2e8719)
(k 7 11 0x4c5e25ac04989d6fb1254c5fa304a92d454982f1098934617ab261a324b92a4eb2947eb04897dc742e4c1345f6304305e2d109ba089b78ae429c46a5da2c986868a94529a27e89128df731172eb8cbb45c982688eb3c4c924211aed9cb042a68230642d18685496a970d22e68aa53ac25e86c18089ba949b875a284966b045194a5489baa4c153bae3305))
(k 7 14 0x53946609532918254c742a63a90c143060a1525ccc5370eb4c572ed1454dcee152d745be4324c1a28eb305724de62a1c163217264cc47586491a549dd82304b91e2a90a960b249a2a4c90c93bb06522d474c64c952c741d7193c57264982ed14a295923aca55482d8a9519dd830586ccc1e3254363a20ac125216a8122491a2be63212e5354a60ca415ad77cc666f03)))))))
(br 151
(br 47
(br 75
(br 90
(k 7 11 0x117444809d33524a86a021e32540512444c93c5ea11744512d574a3440478c35323d592355d2b70e94062e3d5253c5318e8651a4811063e8e2409849e91d329d61a2027a99474a1a7a98474a2622a90b93a45061ac98ba3a32486a64e988b145ea1a8ea22768993253a0778dc44ed7887720a769a4715c8bd1824c6aa5c8eb76ca438972a52227dcfd0319)
(br 117
(k 6 9 0x3153264adc68992324c5345320ed8cb453ab304ec5c80c156e629053b632b9094bd62e8e9921358a89d88c060a093444cb29204b92222aa62c5e968aa7632a9)
(br 81
(k 7 10 0x99202465e2bd14ad111a859014360a43632235e2c111a2870b235e28c8750e2a52361ac91323890b3e87142912b902e84332a64ee388711e4889e27d2354e1316a9e28d449314650110132ca480c34d506490e523cbc4eaa91114c84cc6511549922a4bd788c923264a6572c5)
(br 144
(k 7 13 0x852168c98a9a8850f268cd53a9919219268a6a6d4e8e9345aa8d03c616e94657a6089912d88ba58a43592810c9264e6232d14eacc345322658a314c94eadc649263258a1f4850fa3d51942984c55b8f1464bd475053253ab90fb809d217264c35011f6e93b90d3eda211a5bbedea2044cc3468a74968791c53a42ae632a5)
(br 54
(k 7 13 0x17a334794cbc46a90b5e88162ba4d1098a3af13551a4c84cbc5ea26468a361ac91a21a24cc3592b31d23a44cbd59222a3aa65a2b70f18598a1929d2656eb91015c87da1a82adda24051d7488aa22e9038b451a5051185c3592a5)
(k 6 10 0x608e2892644c9a2435928d0c11da88b44c946accb913220ab93253ab70e21d2713b882bed0d68a94599724d47126464a354e1c4344e946502755290116e5ebc4c92165b8e2b926a204718cb453b69))))))
(br 125
(k 7 10 0x7897211319235820e31d54a8c4650140cf15a88940cc918a8cbc48c98ab94e8592149ac0c46662f151a1c21d6a528b511d49bad522e4eb16675a4c649ed3ab70a52253a414d566873355d20794cb348e8d598a75e223498a8d52102769e4409da6560898a3478a24435194c91944b0423546a91128c88998a7592a7)
(br 65
(k 7 13 0xc54cad47884098a4f8c9193156a3c498c64c55ca74608c522d6a11978ad423b590ea2ebb632b94e8a5ad4406960751749e9d22c855c9831952911052c751199c641aaa58687aa2e22b554b5c4c96a2cd52b7)
(br 165
(br 90
(k 6 8 0x234294ed86880c660a8b0c94e8549e2ad49adc35c2de530d31532203351e23c5ea86adcc526275c653a87)
(k 7 11 0x1824e96c59982222b3306522a4c186ccc5493aeb1352a6022a445a949914e16eb943a763218254a362a53b190ca398d74ec04688889a2b7549830d46c14414ed4590e22c49c143b63262a1d5a548992a4132ad262b92da756e27499aa476945889e454a344c9123b486a6582475113b4b74e96d4ef10eb2329d5b9192a48ca754ec9))
(br 175
(k 7 12 0x304a594c2c28da2609530d1352de0216ea916e99099224e6a514ab916e43a76320a968c345b9a260c645288baa56e9ac051b0518a274933b55a4c5461dab92b48eaa5ae21a1ce168111a934d43061aed53899126a903ccc6423686a88156973312da756ef1078c65da1d28cbc66a14a76c35056b84ca1c7488178952935bad47a91b2629d42e322745493a51a9c6096a235464ea1e1ac9)
(k 7 11 0x9d1331b1830d0878c9013451a5bc145bad48c96e112c11438ca754ec916a0b28d1669311154a0a153157892145452cce328b6b81e53240bc440a32c9101464789933151a354e274b52328b1e28ca8d0e3c44051aa70f14e94f0b1464589d4388d1929d22276bc54f190f14c8326629d43adcb773))))))
(br 39
(br 75
(br 90
(br 140
(k 6 10 0x13a9512a6922276824d1194a65062e461315026509932a1a2a36378886d2d72174ed3084764a812658a7709922d3a7108ebc481418ab216f13b8ca2049d38838bc5da75)
(k 7 14 0x20274972772227891174a026509ea52a5cee1a102b92660274984809d27510d5c8649d2d52e6a24e9013a464c34ea711e213b0d4c90d6484c89988994908e2d574adc52e023ecf14c63a1a480994406766127a329d61a1ea6518622a924a4a53d0ea77868a896e6127a928f1869d5d249511099328d21dc9d4093b2dd51308e3297ac2c4c898ae63a2e5da23af50993b8e30d648ab3a4c91ea92a6622c5))
(br 117
(k 6 8 0x111749a2b320a416321f69394aa4749926294a3251954a043a552d516e548771963240496c542de03051db193098ab9)
(br 144
(k 7 12 0x21b053c4fb0295922157277868771f751748e9304b992c2c6494a22e1a29d7a295da1a25cc948b4ec642054e529722e45ca2d3a7107d5c8d50da344fab93088e9e28c87182ae4c94eadc9296e2e516c5)
(br 72
(k 7 14 0xb91730d2a4355d2948a697a6a8bd94a6b178090134493ca61a4a63afb21a8886ac35a2316024a51d18b1116e444e2d574cb49e8c514e859533b085a076152cee689d49e9a2b786b2455842ceb6346d524944cb3485a068d8b67553bc413f85a86752d8bd0991d4bd8aa7f0bb18650eb0d2acb9a583aace3629475182529725d0ea4a4ca7887555b34bd1e25cbb6d319)
(k 7 11 0x98b24c13452a4c90d192e940486b4440c654a75099344b98c8c92e56e344b938a746288890d78c2c5cadc88992c5344b232452ba66a6d1d24c8951f592608c93a54a4957229cb90b982992a5388a52645298464a756e0a72dd32f10d54c97a52ba43b662809e2b913b42cc52de1a18b117ab2427482a94e2435114152d5bb44db45)))))
(br 83
(br 85
(k 6 9 0xee991024c8c564a7410b0d4cb04748c1183013264e18278839d85930d0c99eba6162cc3a49a2c8ad35a9443488b34ad474e635b063291)
(br 100
(k 6 9 0x2cc4990b4650d4c8f54648c96c174753994b3bbed2ac12324c5f69d23a22b0b9e82cce71b8c81951939875166b72dd7c1dc65b09a28cd2e1a2631d059983613296152cef0d0ca174e660c65f691)
(k 7 11 0x5489948583191322cd3b011d212948aa56609942d0539a4ced1ea8ca042e9da4085d205326560bec1e46aba4929f6994888724a7da6485a22989e53a2427916e992a42d8d516e991aa75a5a462a0fa217453287d2da6582f1)))
(br 91
(k 7 11 0xa927475966b91524c87b2cd3b0106d0e27b4e89309321e971507976a0a7b56bc48c9ea16d4b8687b21d224650d1ea3ae324a4d14561a8b4c9312cc75bd4599230d5493d5843dc653ac9101464a5458a5bad0e1928108156bc42b4717891964a74f6b5054d4dd617264a74eb06532522b343811978bb55a9116a75aa4475e264a74f6fb)
(k 7 12 0x2d4a916aa520a15242d4b4cc3452d32b95aacc748c54c8b316aa554aac444ed488998288e9da917d8182758ca5486a32911193ed0d48b1592232858ed62ae474a1a85a322e48ca5442d667599526216b90c30d62a656a3c441875994695ac648885ac4532c55683a61633459b2632192953aa44c5558b54d43c62b0b12a5690b8ac645c9e22d62264b153a87))))
(br 83
(br 75
(br 59
(k 7 10 0xb22eaa4c51541643c8ab35558c9265ab211251d4cd7888d08699328549946121a74955aa910a53560228685a36cd7885ebc4a58a52666ad5748710f12ca35a210b6aba446a770d648e91e286b258a6d)
(k 7 10 0xa51929299a165a28d068b551a528d12646aa959a710a5749214c87ad45927d0d5306b29a9da528f1434f5465924d486b24a53b46a9da91689d44c9826484e911a2d0da2132f11e2e932444686d1368689b4ab276427b))
(br 81
(k 6 8 0x4544c9a25498305182fb0591b50e3d4609d4d6152fb3bb243c99226a64cde2a10b3ea65820b27718d12f1)
(k 7 11 0x13720278bec468d6ab099329563c4ab26e55cd5193cb04a9068a35e24dd92232329ac649e2264ed324ca325aa777d88d55a44329564c5e22548920a788598ca1d824142ce329914a59b444686d43879264f633512f13253a232c93c4435196495a3c5a28d0cd306226a8cd7d8c18c89a9b5e24351964a1d225b)))
(br 75
(br 98
(k 7 11 0x3c45596ae90e948517aca648baf416691749723a4bb1d0a9194ab74a021d5e33510d46572ed16a166e917b19488ab3c512175520ef0d0669de1a92cb5194cc448896a5c9515591d1d6369e3150db117a8559dc758c8711ec133739d8ea770ee504913a9361ac9)
(br 84
(br 117
(k 5 9 0xf54550123b1908907b38a74652e6321642ca953580c147aa320cd8cca4ca6a905166aac653b11)
(k 7 14 0x1d489113350ba3d4ca175124050d354f13a9dc1d2888f1a6a3485b54833286ac3551334e22523ed0d9f994e60e6bd448474d549a6a651547b14112729474d54d4ca733a88eba50125b113244f51da8c647b1aa5e8d55284ccb6220ea9dc35927730a443b894a646aa0c7b328654488b959948f18e994869d2d53a8e94046ad4464a0288cec751ecc2b5))
(br 140
(k 7 12 0x17a609565ca24528715c9a29d112254831dd4a3b4c91a28d2f4cd064a54e63b4ca7559a4421ac9468c955972156895e8b921a613b54a0e28b4953b21252689291d5923453a2754a0eea55cbac254ea294891d4eea31e20e2b31dd721ec78a22691e25c88d449de4a1a44e9c5163c476994eab5)
(br 133
(k 7 9 0xf50ee66c342f4b57a84cad61af121a1cd66c10ea4ec753b8b32d5eac91ea21a779d9213d6a216a931272192ae45e9721d5920fa3bd445e87d64a2556224a78b38894f948ef511372acd544c9478877869d56ae9)
(br 70
(k 7 10 0x4acc44ac94298b538c042cca6e90b3608b374994434e95296a1aab53a9dc888b5788b574830c34f164bd4456623c4c97a8b5137599f6c12625abc64a182ab2ccb507d88af602444a8b24ab06d1ddaab574a241c4770eed52754a2226527566d1)
(k 7 12 0x91224173011a25c9930d3a4eea51724464a354b9808770ee611d61a0eeb9444458931d4eed574ad4829da444689924ecd5664c45c8911d5930d40420c9186b44e903ac362e88d0c669aa4ecd54a4050d3a45903ac359288d0c808d574cd56a71))))))
(br 67
(br 154
(k 6 10 0x4498ab5101304e66aab42335f1ae98993373ed12404c93c58aa31920c564a8d121313a51a89608e9202ad4642aa2522ab1e2649a23c4c9346626b8f13258a9d)
(k 7 14 0xab989f66b9668d1224e8b345c643c57a4663a4660a2d50b1665ac6526304993d5013a44c4e95a9572742c245660ba489ac61609d7190b38c9d24cb162215ac1344304b38598ab9167197688d146c518a8cbacc103ac64c54891945acd922d078a4478a241845ea252260992ab1e28c9929d2d88c9e2ad192b3458ad32464a24788f1869f70b22a78c647891564b154659))
(k 6 7 0x78a44b50f1488b35aaa47d956599821573516691549cc9a8c5466722ae2a112ab3ed52222a9314488b544cd5e2a3))))))
(br 159
(br 47
(br 75
(br 139
(br 90
(k 6 11 0x1433ec98a4a287297a87122632282c93e4a2ac31962a04628c5465929d35462a320ea40c65525059260c343164a81919195f610238ca53113721a1ae41d61a264c55c9034c5aae9)
(br 100
(k 6 8 0x1faa70fd6898a9d0a740a525cbd429d02484fd4e9722e58b1911a528a7409436a972e913a538712354a1a545368a52a5297e875235470d)
(br 140
(k 7 11 0x54bece914a2f48d295462a42c9d2a57e8bd0bda1a6468a968a7314a314a518abd9087aaf4a5252a97ea0429ca34c982252c1528fd54c34264a56887dca51d54a745e98a294f918abd908a52f45ebedfab9)
(k 7 9 0x314f909952b44354a381ba456e1a314e92b70d7eaa45496e859fa26490a058ab91aa2057a1fa813554a688fd28c859297ea9582344f514a94c34d50d5689d294bf552314629b45861662c844857a4a52152bf572fb))))
(br 133
(k 7 9 0x817eae4869fac1040a1d73212823a49d9414cc3642282e943652c91ea1b5d21726d868f594874b24598e95bb1429dd2bd099869d2b990bc40a962bc43b6c2b97d8b0b24b08b9a2bc5ea0c588a64a9282b927a7a8a2a94a0a66c2c986cb45c94a3b452ae64216e752948d27446972a309d2e50d4cc859319)
(br 129
(k 7 11 0x23ac923a316224751130cb48898a4c97a5cbc45ea3a21cbd88c642f4a58c8a5469364756e222992058b6924a7c8b78885cbc4c98e9b42e4c523a88aa65a8c85cc650d64a8c465f20c260d7d19948f5435258e8929d3353143b8e22f51240c6622b5)
(k 6 10 0x324a925a8ca948c9da464c5888c57cad4648993a4c910e4ccb62276c346488cb45da17b1988a747699246932265665e8752228ea6462a3a76accbd368c52bea718abd90892a62f9262ed4756af1))))
(br 125
(k 7 10 0x18a314b7175a9213c4629fa859dab94e8c90fd192c58b876c548585ae5468709d1194eb24c1768749eaa29832919260c84948f19a9292759319858bd2648d08d75a046aba4408cac110d4c91a235522658223321233314eb262ea7)
(br 65
(k 6 10 0x98d04a91eaf11825c9d22e499279521324ed53113b5e30d2222a44e972ed3e6bf1913a2649d1324d9848c830b061b4b5a8f532454ad56f17056b0486a7454adde21722055ac11729d2de330b)
(br 165
(k 7 11 0x3acfd43481ca4276224748ea3429d3614f113b53a5bb4bc43f54e23a933ad522dc44ed27ea9d3ac904c9530d2744652681137035b89d08ca3a88a661a0c299788c93c53a4f21a2e58a1931116e89bc53a3150d4d96d0eb5)
(br 175
(k 7 11 0x30481a16a1ca424d8245d0b54c3414e59a75a26096c8ba26226878c84d84dba56f171d27cc4cc23550d54860c34f925286ba41f3613090d2e58213a8740c6606b513a549130ed53c2e42264ad23a9d368ed1f276c4c43c0d6a26c76a9c5b8b74dad47685b9371d8189b3b62685a74b6f10b5206a320689a750e10b44b0489a754ec9)
(k 6 8 0x2748b90394b44c11113e626444b78b89b2de06b50992348ca754e21a28c9d8cc0c8c98b1343b242dcc54e87c9137689d88ddd4e3e44690243c4536f1))))))
(br 75
(br 90
(br 129
(k 6 12 0xb0ca5111c49b1d30b46498a32f91d2b71255c99226c7124a7d78a743b9113e47cbc4f63c51124af940b1442cb73e8e224af16283bc5d0b748629dc4765a8b9c63275)
(br 133
(k 6 9 0x222c52e490bc42e642fb27a1a5370d05ea6e4221c7d9485593321628a7a7b293aba49687d282789a47129ea1a0652f510621c9d389294d51140862be4ee164714b53513d94ba4eb19)
(k 7 12 0xee328fa3894d76a3b0d232bb96e09b78a970d9dc442e49d7aa1a3e51121a749eb291f24d4ea274b949c66862f4d50ea194771c533290ab355d3357dc5c4d6324d5d2151308ea77648b932492c64f18e83898ac923ab9465da204b90faa926c74c645c9e219502c57c8650951f4817e952388874d9844d8e29d0f61334b43b162313)))
(br 126
(k 7 12 0x1297a8aaa5290c2e1a89b24436228b8c9192f585888c34b989cb485874a52a92e62efb2222f4ed7d89d18a7c8ee8eae62719060a94f913b118c8869eac9858f91031d3b5111732d102559724eb2626304b97d96c64a32466222e4648a9c64c95cc7455972f921a4e9571189854994d51a264a7418a81299263e4a532506b91f6869aa528c9314935c8c5559dc8c919609a20e27aa05d2204ab64a9e2f4b)
(br 144
(k 7 9 0x92c443b5e30d464609a2fb1eaa1862aacbd2e5f717156315723253a3e43a5564ec5c5c9c48b8813c4b97cb14b71318a4b4c95c82f6c2b97d8c125ab90995cbc4133613bb261a21a1dc831f67ac90992f54e6296ef17487498aab434f112d434c262ae45ba76330b)
(br 72
(br 140
(k 6 9 0x4447ca3a88c4c9697a8e8a52f4c588c0c5499a4b51d2f50229d56223438686131573171567883ad8488875b0a9e5a17a336c7431d28e97a66d3e530b)
(k 7 12 0x85c3426ae98b90d0e254c5d0b94bec8ba16868ed98899354ed689251530d132c5889257c8f947426c3aaa4c5aca6a5bc5c549aa62c45d32d1298584aaacb9898b731457d174ecee4a5a3270aaa5a949dec30b86b2488862c451d818c526e263ec33652e917264a3a4465b0d85886c7494c2c8ec4ed2f1))
(k 7 11 0x71182388d15b9d4649024c90b1194b50238c7572c51a26487549626324f185a7488a3a4d49b222c58987ab24649732d858f93a4d116ec92e62e6d099495e22e4d126afb0d12e6d32d22298a1a16f11689eac91354cbc6063a4409a2608a715640b15929525a44c85c35920713aa0632a50b2688e262a64465a2465929d11d818f98983ed1930ca4584c32d85ae4b745)))))
(br 91
(k 6 9 0x52c568ad5385cbb47a88162c450b3553a5b085cf4a5c34afa971953952195194eb24af90345e96b5)
(br 67
(br 90
(k 7 11 0x869d25513afd1eb0b1da195323a8eb499114ec64222991d6c9939e2c522686a22254649f25ca4c9d7e895264750f12aa4c88a76323b417255d45931d1924cc444cbe58b4b1262b4c54c87d1e264b153b351e22e4e9132f136931262445d2611e2c57c91d21a98c4486a4d829b)
(k 7 12 0x30462a4476982b92b49d0ad68876acc1b5da9d5cbec539324455a26cad2962da9d821a2668ed62a9c9398aad4883164a6d2b48e90b76ae53af11d2222c54e842ddab91552205919632a70f2434e94088ca04c29b60aac55895539192a31d4441d632ab10d2a895196323edfa44cfb628fb3450d4647da1afd22ec5a58e91f6c59aa9d223148c9fa62ae47ea3262a9d3ac9))
(br 83
(br 85
(k 6 8 0x88a54888e9464f142a647888164a7426d2142b048593d8695a12a569ae322a8c91831923249c88c6592950a53348232445e32a526ba4c60ba792053691)
(k 7 10 0x4c97a2062e1d4992065276c64e90ca4653220616264930ca81949dac107126d32132c12749144e96122ed13a489330b7d90d182549f3130c1409270bafbc442d0d4653221694bed4b4a9330f5435193aa4c955487d18a814e913117b0c648c899d861a89d7c475113f62649cfd868fd8cd2c98a428c93585860cf4afc34afc66523a53112a4a4fd60cf498c35198bbed22c9))
(k 4 5 0x26c832267ca22172ed11348be6eeab))))))
(br 75
(br 139
(br 92
(k 7 11 0x242f5404495397ea43192333109d829297aa4a592027d040d85398c852c861620d1d5488ccb53914a204ca2057b297e8fd1b4932529887ac76429d5bbec2de5a6496a2147e9a4c149ba48c97a4c88cc84eb2d4969513e4bd8cbf5024b5312c2a0bd47ec6592c5)
(br 90
(k 6 10 0x4c46095244c945492964bd427460d0c9abed3226c60cd5122055301112388ca2f5210e244d5502242993253b191923253a28a8cc4c8cbf502c512d7e83a8fa3895e521371b545214b5aae9)
(br 84
(k 6 10 0x753143a95c49a6a889947da322f4ae13249beccb291d2d509ab45297d89d8cbac929013a66a1924094b19106fb94929496361d3711a5199c8205d35b4665afd)
(k 7 11 0x99112114bd46b042f4d5749a21fae9628d13060a133291a262a743f53a5e98254c7cd158a818c8355d28c98a99232909fa6aa34628c58ca7592a708c9d2c93143ab4532314c94eadc4f5292049d8c91b2744cbec5165290c6602252c97a90511ac91219abec2049d9cc65a24a4305354e5fa90a04d50c1949aac90fd94c65d2a5))))
(br 133
(k 6 10 0xa29fb297a92118259ca5d2c911d4a5ea1924c9725ec845e9832974bc4788fd9485eb145b94ae92e642fb14aa19394a6d217ae93145c8992f5e2775185297a5c9dc468b94eace4319)
(br 137
(k 7 11 0xc1324ed1928cbe418b3b21c9996c44af9538c95f6491d4b43a9325ec654a465112a71d5483e98b1118af95aa0464890a32d176862b249cc66229d1921828d2756623281528a54b4c9908a9152fb28ea9c64c95187d1c438a744c9521c582653a56b29152409253a51916aa9a38e9648b52a490a4ac57c8710a32d6ee8d26ca927296a76c58888d46492b15daf1)
(br 141
(br 130
(k 6 8 0x2deeeb91fa4a56ed107d1651a4d8b55484f5bc042c941195669c88b16ab34e6ee273611668516a9c966a719)
(k 7 11 0x16b013f49494a262b9304c912da9a8e64ba5fb1d0fd5c9e21a25cbf5f6252a3acc1fad13a8b5172fd94d4e32ed18a2d5fa1293e8ea2a65a64bf5d216e54cb60251d3110aa3cb42d4a9295fb298cbe4294b5949290895a9524c98b2d808a3a76c92522dca931676f17a8b52642ca8e13ce916ab3bbca63311))
(k 0 0 0x0)))))
(br 91
(k 7 10 0x3c88b9e603050da85a66f113ac914b8bad48da0a265e226d6a464b90b399a16f13253a5b14a46532184f15a91b2333316b171197e9cd52830fd549322d44c5924a48bcc5729d43813d729d16a4c5fa75aa526fb)
(br 83
(k 7 10 0x76a22409e48d9a2a314b94aa445e9626452a6259b44b69d10e4c91a2a53a3283ea64a51529d11b2229a94b174ea3603051358581668d8888d7696eee23482cd489a16810b330626edafbc418a991e28d132c118a26287226329d2d8fd1298989abd4e98bb04629178ca7696c9)
(k 7 12 0x8b18245acc6091a30498c060a22de2ad11346c60c5e9640cf19a84b606788b3a5c64a5b147d8f17498b354c87c8ed5c9e2c52bee94dad43ed721f4fb3156a3442dbc4c92168c8c962ae62a1daf132431592b50fd828c5649dab998a7474a62788c111998ad498c148998ac908dcc51a8598af12d90322e5ccc4789a264845d92c55cc55f6a3)))))))))))))
(br 119
(br 118
(br 129
(br 100
(k 7 11 0x3448905c9a26b2250eab1315c88b4953144889125599134b2532f48892a25829f0895c92243444cc56a60a6c44a1a2457213f48d0f1d14527f1d48d0e5fca5a210d4950f4b068ae50e5bcbc5c8fa4e513051a221c7f5c939494fa47512bf98a744f843ce44f828d853943cc53a13323e8e9b53b315b8abcc413f8ea4a6b43a45565041450e5bcc56a5045acc44344351f94d84a095994c950e5ba456695)
(br 104
(k 7 11 0x2b4a326229539808b713a872bca39489b93acd8a84aabc8fa8e3afb15e12944b0546568117495666e55ca3949bd4a087519e573051315c81fca3291f6895783bae54622b37091ce529288512c3155ca1d3a274af28d4abf042ecf231824e9225dcfe85cfd0e0a525489519dc8a9418e8a58b2af91a1e8e2744950e91112a2922af098a762213abf8a9fe6e21c91304248b244922af13a449fe4eab)
(br 96
(k 7 14 0x11e7521a8719b2904dd5747a7caf28e62568a52728d86852cc5730508d578ac95e414cf3720b274f92321a7751bec989378895a8093749c771318fa1d7209b43c9e1ab50d62142be6e892b835cdc3c88f22547473b815cf244c4494844cde4b5926e2b8891f5154368f3143844c164eab)
(br 92
(br 90
(k 6 9 0x7f12a4494a77051449668714abf0ab939233b91f2cd2343c04938ae1467526f0524eab3f9275f8519d50521a8ea46ab3b87109e95ce4414a251e3b6123a91bf50f31)
(k 7 11 0x9bc545288927c9b1fa872dd3a51cc4112794f95a11331404b0a02654e9232462263e8751bec9391e3f88ed84fd4384e6634713f3f836cc68e8751aac8e8ee48c28c547e94627c28a8cea3692b3145838c2491c04456aa22c871fc918fe5716b9c9fb3382cc53abf))
(k 6 11 0x2b498ac22cd3197897a973188ad49496a23e93ca5f648d27558a3274cd0a391aac2ca62bf0bd2b50efb07da468f2bcbf9388f2acee1f651e971f08f96c452343ad51301)))))
(br 147
(br 87
(k 7 11 0xbf156b51294153acd11990856ca5192250e112b584a442ac44afd4a918ab1194eafdfa25315465f6262a993734824946529523212652a50ca55a5252a260ad10b52ae020b2ab2d61a2530d15694a7721335f60ca52c04d108d34ab44a4ca478d10ff3155a260ac11297da1217f314849127ac186898a742766268a260ac9)
(br 69
(k 7 11 0x44982196469f08c9373186a122673182b2436884a02891b53e3444be127ea0b31247014eafc64972404c93685cc145f93b014490543582b5101415122fd058a90d414d117244c064620286ad4a2a52869730560ab43448cc051a435090869aa5c9de77015a84a6024a55ac1090ca48f12506d11015aae60aa5)
(br 63
(k 7 13 0x15aab119918ab2d420a9d5e95a122ab5a99b2344c041157da7556d11f684a1a3ed094143e97f0d4e90d21a6d20a895ab2464886a133d55886a332f212c90fb48c48cf33398c1468a02424a3ccc6d98afd3a16426cab849b48493b80a256ab91054356a224b94f886ad4fb21a1e5721e4652b2492e53f05569112430d2021e5a22b27956972173010933144c1556c1)
(k 7 13 0x2124ee028912f203054785a9f682ce47da0b4d296fd438a686d9c9fa875fae41f6911231516a80a0a7da250e2257e60ab45a84abec60c142329e9ae12609125c8b982ad51e24c5cad57ea509dc249dc15122428d6089d304689ac344da1226b4490d60cec80a1a4f5f7474387d9fad151d7eab))))
(br 87
(br 100
(k 6 9 0x48887a593b90c348c98b0913b05121a392113a48d2e1a2629d82c8c4854b8f8a5cde1a22498a760afb13e215222ac910c69d957572de42274aba260b0b)
(br 104
(k 6 10 0xbf8cc8c13abf2ae47010ab4de470516e9b88a93a4894b192425915796a0a9ba25570b2ceb788ccfc55d5e1628a9fa96878f9392420ca8966c54348c14552144c166efb)
(k 7 9 0x1052fc55888a1cca47eaeb505fd1c7da0b574eb3491887484c248d1fa590b2acb584a4486a0282846a530d10132929568b3ca53744c16464f4246026516a4e60aad16a4b556829054466e8985892a3f571159099a2628982cddf6c1)))
(br 81
(br 107
(k 6 11 0x5a94b7d85ad2e470114b84886a135f1094050f4b8f9095594140452ce207521cf34b2ae632b82915405059191948df6b9)
(br 67
(k 7 9 0x46455c2421ac15a8b94b51955c2c689722e5fa86c8c8ca2a0bf19455a2fb172173194485c91331316562328088aae61b479185aae4c10d1405f682a12898fd2c435828284490191a62b920286b056b33)
(k 7 9 0x4650123280a1b230c15ac2c609a2a5bec2fe1222ab922ad122ac1829f611301344a2b061757101959194050d9190d21a68bec2ada30b9f90143460a02b59985a9570917260c14fb08980844aada2157155cc2eae77)))
(br 153
(br 63
(k 7 11 0x44b04608c14f9314e92326c9ba469d649234544650598a468aa757eb90912e6321125cb060a4a48741484a0a85a5592b321a809158c9094057e2e4d12ae4a5395666ec182ab43261a2fd2380a124350521a82b2486b048ca4701ae9231669890141646b926241646c910d4db0672b5)
(k 7 10 0x48d0e4c57eb93044c57e2d58216b23304b364c340896bc7d235a97e294b335e3301098ae57e0b329696910b7a1e3eb95a9312cd9309044ad490acc4e8895a9673164880a949ba5286ab58229494a8aad6884f92d438a5455315bc7c989319bc8d7305))
(k 0 0 0x0))))))
(br 133
(br 129
(br 85
(br 67
(k 7 12 0x21af134468c442f4ad789d2244a3135809d29c9fd72275a3230915c8ad25491275a315172444b92f4ad48acc1e3673f92213591c049abc4b394d74c456a3a42b4b274d9546424e93455e8912208f51bd446d647d3a846d6488cfc1cc579aabd12c1)
(br 59
(k 7 12 0x19268c7462c44046da5457496d5216d3d254e91b56a314369ad47231720a341548992a6220e9a3a649568c549ea2aab878cf5051a278a22a33e8b91e280a22b547857947113c58a16a8d16a64d74495525ad346a98a549015acf5d2890af2d455ce9a8a8d120b93a68280a8ceaa5)
(k 6 11 0x23c3462a60abc5c9d2264e92e4d18a8359d291599fc479124287f3c857c44d14a82a4ff230ff2b748a93048f111344c13a4fa344c1479053a512af0d18289916a5497a89749fe6e57)))
(br 100
(k 6 9 0x890828eb374aacc4e8d14483fcddd2af0e9a38893a428912599fc225d2679ba7c2953e3a55e7709b91966b7)
(br 90
(br 96
(k 5 6 0x4dc7483ad666e8f11ed7088d9d25448aca8cea87)
(k 7 11 0x274c517223c35a1c774cc045191e1bd0ef108751ba41d5d2274e98886b8ee2e50e99808b723a870993b96e2e4e943c8de26d088a549d244fe1d24267a1d6333747892a444cc047543acc2461211f4174a2235cb710d3a9de02a50e9478e91e274cdd5e22278a8c204631d54682a3c6a9e2e93b90f0fe9b20a74a3dae424e92465e9ab010759aa3af126e4dd2db393792c450e89))
(br 120
(br 96
(k 5 8 0x9f06b334e9113374f95c23cea445053d512671113d49aa52cd4488cab27aa8cea87)
(br 89
(k 6 10 0x2f51d4a43363a27d7a4cd1c4c89927c7f3c8891525c95a7f8282358a912a5d21fc465293ca7d9b370734eadc2f4ad3352287)
(k 7 11 0x5ca6cad10e5ba744f8af4794628c51a64ee0b63fa743a94759d0d4ea8d0e2a4c52da9d5b89b27cad13e4156e2e50e9d0b93f874af4ce3b8752750ea33684ea1c8f152434c53a50a9f0d6af10e3b877428ad37a8ca3230878ea0a3143ba8c948fa87568810813ba8c94a0a74a7d523a451a0a7499b3721c3358a74a355e89)))
(br 70
(k 7 12 0x8a96635c4ac34b33ad04910a36283fa54a354c4497852c3c43c8d464b5193542968b2966c041b56e13a8f2dd4ad102250547d64ce08cd65133715e59ca50d43895415aec106a9a262a456e35552294a9338889aa86aa4fe1aa1d6b26721d4645454acc5496627c43a8c8f609d45497a6a8d566a26323449b8a33ab060ae9)
(k 7 10 0x1aad10b3a08a5354bd5c9a22b33723cd760c64294ce26dae2cc4da956f011320fe4e9126751c442cd722a4e92e682225232dda22b33723c0bb5944a1c52b5d821414a8b33f92944aa42255252b444a8a54792944b04df05))))))
(br 135
(br 107
(k 6 9 0x2d4222b52cce6990735994a8aa4413b152cce6454b33fae44c9aa48e5252884d04a693252c04f21670911239894accff114aaa4254b93f82a652409fd362951ec1)
(br 91
(k 7 12 0x68d74a91525cc544c8995a8c911e42902f14e8b3106a55486ac54789b46a8e6b30a980a94f21a264d74a94552b3d0b549848bc4b9166c92658a21452966734548a8ad3687359bc53b210f15689909d52aa6020e69d5c94315315152a568c14528735987329499206122cc41922a580841a948a94b29688569326d13a48acde2cd)
(br 139
(k 7 12 0x10915266c04409615353a23546a50cd908857db04609724d4a568c54808670fa4a880a4343449cc54a0c7aa322a4cd809a2649ad4a15629506d18a866a8c82a0d82af2122f602184848d12344ab26c2731922ae128ca145ca034d528856087ab04146ab52b462a8f)
(br 51
(br 155
(k 7 10 0xc52d4c10c140aa460a945293ec911e344c914aa91528a92978b053e79115688a5225524743c922549113d51d44c55e2102a923256652f160a8c45489789922b5822a4a5305a305044a06122244653a48acde24a494c54a5689190fa59ca582cd)
(br 163
(k 6 9 0x78a24a9276c91aa789e448982274d56888ea76851cd9227464abc8c912b529a9dab5e32108968a2a5485ec54c11a32378a8c809194e844c05aa47459c65e2cd)
(k 7 11 0x52ced290c9a29aa788b32944fb0652790d13044654a35566c942a2a1a262992af112b51aa40ab5e32109d23d4a15af13462a23d83050f14f92611954a026898329356f6304b6cd0d10d146a24c166929252d18a8379032935552183354ade2a3)))
(br 43
(k 7 11 0x68982305924752378abc478a93c5153f9e48a8c18c8ab264c11cca94562295060aacc9428e6225e22644c9e44c9a2608f13453aab8ac842029f3c85ea7caf78b340ca7119a8184a223348299aaf788f13442a5a30509f265a2cd8a85488f6896a41592af528891ac952b305334448954151eaf152214a94552a4a60a46529669fd8337)
(k 7 12 0x6295a314af445325c83fa5592730fe2327f3ca0af109178b34358de1a282a74af3999aa50f57888f27a829fd722642555e7527a4a49966a0a7f68c543c4cd4f841b355e1331513e4ca0a4652951bc478a3294b34fec1))))))
(br 87
(br 171
(br 100
(k 7 12 0x7a8ab3552968a94b312942a72890ab8ca52c111230652f11a22cd8a06b55a142fa76f144c84689830509159894a6e55a14f160846acd8a4741f51d9492155a149487d55ce446a7a0ab9e9f6521dc678ebc512e9)
(br 120
(k 7 11 0x2349913a415524891a4c8a9344ea1d448a0d6f150998ea0a0d155c768e1d3290cd948cd3a63b0940815d562da644654690a0a74ad4558eac50a1a64b6cd9aa245660a9aa3227a74a044699a3ecd652c1)
(br 85
(k 6 9 0xc50a514b099ea0aa915262840a0aa94494ae908ebed2d26b054483a9194ecd62a20a751ac830ea7752b44283154a5199e889909193460a225d2c1)
(k 7 10 0x152609d4810ea408cd4ea945494ad5146908c166894b049b8cd94a25d28d0a0aa42dd1e6ab462a3a44ea0d4a05d9b9945291a8f60c1423499749821d5a24244490119a8352983454088308dacb051e14a4ca0b0912152c044094ad14ebec828b320aa5356022953716652b55d21d4614dd82b5))))
(br 159
(br 91
(k 5 8 0x2d4c91e2424f13a56a64cdc3c50e132f1324d72309178992254ea83)
(br 67
(k 7 10 0x1599bad47d95626f395ac243ed9a2044dd12ab629353545598a44c456ae913a4dc204a3297d8426aa8ca7556d10ad344c5918912656623a9aa6475484629115aba4cd44bc43a4ca4dd6a789562328d26a88ad488aac7499af14489ac648cca4eac1)
(k 6 9 0x3452a6698a21295334336328eba5135f089244c93a91a30447512e90e94651acdaf99c788898c8f13b9213a474ad474b24f12d8669d49096a1ad92789de4656478cf4315e2649a32111944ba55747)))
(br 153
(k 7 11 0x166948a9345aa52cdc60c5c2dc849d280a955211252cdda24dd830516641459912cd80844c65d211f1945c33447d6632829d33760a342cca5848b3112a57490d11f171d33760ad41093adae6e48cc14e6422948934486b060a305d2c9)
(k 7 12 0x60c7c82a232319a909d29181ab3991c048c88723e7286b04e95a92364887305150d610a6b43c8de24547898268ce49ca5a8ad6421525476724965a3c4d18acf46098a6888948844b04d18ac8447672304a59086a94b198aba5574728a6a8831326b7884ec854a35448bc62ab7))))
(br 81
(br 171
(br 59
(k 7 11 0x15721042502a95a882a1481152d1558cd414a3c742b503290995a83eae4b531557351029ad35e2890d57d85486f5cd044c93544b45562e4a90ba993142da5caae6a891f6931521bd727578c54688809d4809e572204d57d840a02a95a842c84d10a98c8b92061221515749d556a5)
(k 7 9 0x2b2465053c52966b044d4fa478de3c42e8d24cb44c13fc54829155584651262aac42a723462afb47c5c5494a23d823062a3a46aaa452b444691ec18289b9aae9304a95a88135430672304d18aa3df64d51d415292129ad344d66e1aa46ab4df150e9468ea448bd8c8acd7c3e8ea6f94b05e267))
(br 159
(br 67
(k 6 10 0xfb44c647dc241725a944ea48d8a2d512e91157d89d22556d1156253194485ca53193ab046088aae4e911ad17d862ba44091d424a2b91121f53ad11123ab0556242b911144ba488b056b65)
(k 7 10 0xe9434475d3191d254ad48aa32fb0d12b28eba51a4456b371d26885291281099629131111523ae944b44255525051590862aa622445212831d749a34755862a1b112429cae48ca4222622e9119a8a823a4a53148988aa56a77))
(br 145
(k 6 11 0x9d2e4d54343386754ad4354bda4bc4788cd2d49a97a74bc50f6705a9dc5499cc50e2409fc897481bcea8708d669527f22a5499d82688751d2cd4e415a7f238ad27489232869ea7533dade337)
(k 7 8 0x47a1ac115960c5c294c1afc143a4771bd4a0e6671123aa1d82b50b68a83a9128760bc42d5d2788749a3052d54a424913445aceaf18a9294141646f438b5414ac9eaf1339d44c97a1bd59828789053c4df59949fd8337))))
(br 155
(k 7 11 0x60929549d4549a2d518299182669d2bd066c6582688a974a343055a2645ae46bd1d67a7483e9124eacc4c9296aab59af11664e4a984982264877889974ad42a4e93c5663c4d18a8e92722e4adb59d2f1918378a991d1427c864d9193a4df5960c142d4a99191226c82aa5820ae952b274ca42549f60c1566c9)
(k 7 11 0x789929d1e2ad2d4c1074972935a94778992b3074bc69a4144f887a3bc62a51c2b5e25aa1c5ab5d825b105569521aa64944599d68e2d4304d58ca0a78ab50e1826aad5ae6f082993293543a4eef1ab8c10a959982b56ba0c8099253de24650123292b24f1ac899908f166878ad44c97a7891aa9748992f44a582749723d4564b6ad3a5e287b3919405211522a56ae90f29485c9aaa974d3c21ae954d9daf23))))))
(br 98
(br 136
(br 129
(k 7 12 0x54932649e22a66e7f16a1fc895585aaacee6b059a656a1473baa556252b327c559dc4587b4eadd92951e21455235c2b28ed1d56774c80f52da3aaca68ee6bbc512a30b7489460b394a441669146abca32a4bd7884a522b31124a522af6489926e5b85f2de8f4d5a81932d1e8b52bd1c5a88951889578812648d07a2f4ae893fcdd56e9)
(br 135
(k 6 9 0x7f4696a2468a9fd56993242345d44992f11529591d44a54112f12a547338892a62e2a491bc5aea3)
(br 147
(k 7 10 0xad15a8b2bc264fe5787f25552ab156458ab3f8569669143a4274bc425487488979fd560ee955481ed234e92348913213a55ec91d2a58e9368ad475120ba4a95f3b2ac990734c8f1132569cc32c8d22873a566b5)
(k 6 10 0x87a589ba4699132a9112224774cd2d6a45d230fa3faa4a5a255648de2a31d252d92535158b88903fa1e6ea3bc4a5b241135b4562e52e8eab958a93c40b28778cfc548870877ad1de264d2e46af))))
(br 142
(br 100
(k 7 11 0x262af152274b52a44893aaf7dbac90a7e5049ecc52199961048abcf659c864f0d15654891579330991f6914392b275988725426e735a9375ba640c287578615ba742ba2e4dceea975c24299122645796655a1494aa4a38b7428719385154a567a58429912851d72790c3c95a4e2acee204915b8b7b384f87f559dc4cade5f03)
(k 7 10 0x87a0651a422549891527f2390a8d5643c3a9570324f215aae4484cd448992a5d60a34cd05560eba0aa432851d84a2890eb329415ea44174932890f3ac75a8cca997d84deb6990874cacc1339b9dc872dd32eb5ac24506124548a902af1661fd524a48157c9c398a9099b0a44ca12aaf40badf6e9))
(br 139
(br 100
(k 6 9 0x424fd08f0797eca521918a1a6642a7ca998c3c868877e8fd9084ec250d98853642fb44abc4256a0b990bf4116612156f094e840bf5522c3090e942bf440aa490a755eeb)
(k 7 12 0x27274a4f0191ad452e0224211a4cc8e034b55891a656a135173598ad2df6a3129808ab548fb14d455f68d74abc2ac794c42d533215c85195228d724854b336532313315808bd84c3c3ecb55c83356e548b951894a055efb7489aad612eb))
(k 7 10 0x989417e83ccf5e29081127fa6c84fd938989fa94cf413a6b9ebc44f4d7215bc3c78a824383f9172f48457d2cee21e15243939fc548a92e9594ca9a244a97ea2c2a4baa6890a45faaf9e878aa445cbc57a1deb0d))))
(br 128
(br 130
(br 147
(br 63
(br 145
(k 7 11 0x2e49f1828d05b46aa40f6711f5525ca745e9725685ea24b94e8224719899a34e35524309cad53227298a249cae53a544a1ca4a7cc539549643a56a25299568f126444aacad608ad0ba9d16a995ccd42d5325c8d74c512435318887b0fa23e66bd9c856d4f789aa86ad5d29b)
(br 136
(k 6 8 0x9d54c9889d2a62a2f4a9152ad598832ad834309d558890d2a959859a0cab60cec6089d569290ad4197f0d28aa8a7552eb)
(k 7 14 0xc12b49f16a9916a60a6c224b94d88916675a6278ae53a3c422b733ecab59a74869e28b26d525447d1d6b94c8ab1129d1d660a6455855ced3e2253a43132224b94e9648a8ab448ab60a6eb25d04bd534eae478aa6a98a83cae42c8e234aa56609d3cae41e4b2a975a4c2657a13a75a641753a89568ada62895a8ad2d42b4d25e9322cceb2ea75720ad3c96a46c3c4c95a8321e9daad8335)))
(br 87
(k 6 9 0x21a6689089569a2264ad0ca4cd128d60cd4549321528d2d4ad448a922a894ec4499c8c23d821c5524c874a3c993592923cab448a92653aa5)
(br 69
(k 7 9 0x992b47597ea916a2350d5495a264a94ec442756a1668f8fa895689d17f0d3c5525d172599d627e1e21a78aa43cae43bad6462b57e932522b5724349d468b90c1265723a61a7713260a3d6a0cd2b4af2943468a3c4ca7506a5)
(br 117
(k 6 10 0x15a528670ca5c9e53ec110d2e5260e2e92e48921a9947ad43897e1125b10d3ea90890fb44933418dc4490c54d12674f83cae51e17b1117456a650e9d)
(k 7 11 0x1234e9529f089126b95a891a668911e49ae53a07152a3c195129f608a1a229f5499c2ac889f68f24d122648f59893112bf1325c8e944a3d4a2ac558872228f5aa64a56085fa944696a93548b90ad449152cd321748f2cd733508f449531124c2d5122e4895fa953a73)))))
(br 135
(br 107
(k 6 7 0x9913a3f89d32ae44566a9689398a24224789fd3a2d4a509952ae51626c45972a560cec5284c9fd6a2643c4fe890feb94e84f1731507fa7893a1bc54723)
(br 91
(k 6 10 0xad14ad103ca968a0b3aea2a79246f14eae48a966528b575a644989347ca648c8fd0c2e69b33b8847e66a1a574d29aa52cc95bae8aa9)
(k 7 11 0x172295832925a49d0d2b0ad2d4a514a9d4483fa75724c44ea955215c7f14a6b60cec448891124ecad1e264a92b2a514a5c93148ca554a743ea86172a55be6252d1e892b9312624490d1529d2e4ab52cec2269a47c8cd617eb9112918b995a3d263048a983594c42951e4c98214b0d54835a6226d1e795cd366717)))
(br 117
(k 5 7 0x115ab85a952931529d5bcac4a44cc342e9329d438992524eaa452932549154eae56f23)
(br 153
(k 7 11 0xad15a5c93a1e2ad19a9d3f95f2308cd7c6f459e2565319488ca2a23d83592a690cc4ce8fd5c57d4a3da3e29a9cced4f464a7cbe46344992a55eb7132569522b4a92e90d2aa3cae5261442fd527b5b8a6c34b91329d528add2cbf3044694d5fa9454e46112a55fcc444889478439e4bf5c85d2949909f3c97eb94ed65462a50d132d51822955229b3529aa544d155f17)
(k 7 11 0x12303a69e6b919232963ed70ea359121ac9d0d266adaa289d1aeb289368484ee6b9ad33170d7908379d47f0f18aa42930de6795a3e23c7d9aa4e9b4998bd5c4547fab81321b5125ad2ece2d56f6f918fb15ca19ac4e88f2951216aa511e52a24ae1325496b2309990a94d74b8b92b52ca5a1c6893254ade3eaf)))))
(br 136
(br 135
(k 7 11 0x55a2eb528e1ab47338ae30455aa4d623ea396c2a4ada399d3a9f0c12a69a3557a2b298c0ceb9492b52c224992a4d649d0e2e113436ba8c1fd5252ce229454af493833a447f91839a94459063fbae7648ece9d2c8a3a76d12d44e92244a9491a7649c2451a52ca696a93589d2f42c8fe05d3c91a594eaa45352d5296a4a4d55e9170bd338af474ea2662bf)
(br 95
(k 7 11 0x131067a3c8c4e9131728e16b479188aa762eaf13a14a5eca50d2968aa7646eb02729d43d9e460ad439fe5f03156524eb568eb1d2895a8bd5482f4aba88eb9da4449ad4af52857a322764ece241a46aaa5454459fa5a851224ff230bd4f844af50e22c5691268a1e9241bad3b27)
(br 90
(br 165
(k 6 9 0x3ad034ca1c8fa5e19caf8c9eb471ea52c5c23dd6a78eb294bd8cc9c3c893a3c4895a7a8913d5d6874ca74338bd1aa55ba4ee2bc8fbac92acf0343a2e2ac8f11e79256489313ad7a8715e47ba64e89)
(k 7 9 0x1231362264623c43cecada468b1329da467f978a52cc59cb42649b86c8dd32725a28a878f93991847ba4435324653a8793bac4b68e748891829b0b6e993844a6c2250e6ba8c868ab96ba646274438ee6b16621a87919fe5f03))
(br 85
(k 7 9 0x26222647471121154fa64d7170a3d2e46294892762eaf0d12b64621ce90ff2f0fe1823cd65fa51c8e8f03091a74c1438c108cb05224ea1ce63055e1a25e9825926c4657a568b3549822ab234ecbcff27)
(k 7 10 0x3a49f21c2f65e749fcaf07921d3a294a93f443a44d617b2f152e93fc0c5b88f274f22bcad2750e74bac9c8eb8a89499c8722e6b07a9da58bd13a870fed781a8c24747818af2ce4e4e43f9d7279794745c21d3a22ceb35c9c51abe962961fe5f270a52b49790e9d93bad0719)))))
(br 106
(br 145
(br 147
(k 7 10 0xb50d69111e9d0911a244a753e5b0a51725ea7d225a88d2d424652791124dafd3a671e2242a514a9f468e94649914a29532775a89b2d4ad2757e8b0795693a2e45f8b33cab652334e91d2f12fcb55e88d1e4908f274ad532136b9264891129d0f22265e2757e90a45567f09d03ec8532ab2d4d666894a457eaf)
(br 129
(k 6 13 0xe929a7499c749de9e13252a2c9d1324e9fcaf08955932b50b93a89d28d7a670ea559325a9deb3470cd4896a0f3594eadc5a89d2d45acf4f207f4cad5d22749953546d7)
(br 135
(k 6 10 0xab0b52b4f25f99a7f19a089468f269a5878a8c44b34de670af28ca6348af28d562259b170cd488533c9720d145a949117e78a74d2b7242194891224ecf4f22449906d8aae49486d8aa2546d7)
(k 7 11 0xbd1e27745c478892d4f13b8ced7132264ee484cd5b8338f62949135a425ad1c234b54cc5e96af0bf3f8690bd8a9fc9dadaacc64ce2fc5f99aaf0b54d97f318b8f14543a54a5c8f52f14a6917266c64af5b878a744cad42656a78a8daf33))))
(br 139
(k 7 11 0x43aac21cab44ad42256a5597e9d29407727489a5a956a13e5693b335fa2c4c498c55f622a89112465292653aa5a58a2a62b511298afe66a30a555874a956a2448112274a957eaf132146b998848ae43594f28c79a3a662a4d52908b5c9333b50c388bfa6ccc949329d5289d2d44f94a7911e35e2aa30a37da62bf14d4fb35130f)
(k 7 12 0x13303349da3d14a3947accce3216efb8fc0c988274cd8cbc4fb2ad66334fb15eab1194e95e66afd4b2715a5c9320e2bf2e662334a32742b59a13a51d1cce28daf4d4484e9ac7906744b356608d4595e2748d489ac4e87122522bf07340e8e6ba8c19d12cd0b3534ce5b94d2773d6b9e54b0f1e27d8891128735e9699845a94bf1223fbec5287f59c645597e78c564e2d45a94b0d0e95fc56072f)))
(br 135
(br 82
(k 7 10 0x9d0f2b94ac5c93afb146a2a1a182b51e573430b95a89d2dc94a66d713a6bd2cf223cf52969d518832ac73252a92e57efd129a59154848acd6864d5219d88f9589d11935e829abd667610e6548932786bcf4d628d5628c99906a914639a257e19a8917ea9468812748aae449a6624d46bf1724eadc549338ab5cf34d)
(k 7 11 0xcd09d5c93354d345c94b53d255355323047d2d335199ac1152668b52b4b94a646146b933499aa69a8119a16d4d17e7b548d116a56a2444b066a2b4988bf3d912a924615e47a269acd0a95199ac194a345194b252a9928b9156519721e4a37ad0456d662a1d45760851ae435cf23daa42bb069a990c14788f66839ae448d523d87344ca57ebd))
(br 87
(k 7 11 0x9199a5faa47db047d97e668fb2fd5a2accd112bf548a5a256a8122a3a64e0fa4ec8413a369ada260d2d5630486c8d6a9914b296a3608c16689aaac9196a66a3c9195a5492366ca512224a917e91b353a8d0d67483ee9acd3a51a232449326b28c86ba56a1fa536966b2c2a6a8ce95581533341a7415afbb09d2252a2d2d33a6a257ea5)
(br 81
(br 153
(k 6 9 0x11e3995266a94acb0411e9cb36b23d66323282204acb044ea969621ae92633991ad41293ba25022745499a6b1cd1a2348aa44814c57a172409dc3353a225722a47484fa6b35026b091279cd4abf)
(k 7 11 0x2fca28ee5151efb24617e5aa2502454c15e81d4894793ab5102bf0d6ab52891ad43066a8d11a408812e4ea2e53abd05fa05d222d723d4ea1733517f594ea94da225091154f88a9f46d294fb246b53b9ad334b))
(k 7 11 0xad28294aa4b91821faa93354a19aa546c643051a48cc19a84e9eaa088d172fd0d727a76b34b2a54ab50a9869722468aae66a2e44693122502a92b652bf14a4188709d43ab4a911ea57d85e93a60a1d561f621ca5a3d7a8926ac111ea55a88aaf4ad2d4a90bd8aa74274da9983a676771fa9d2d52641a957e2a4ad09d20d4b19182436462828309dadd2c5ca1a74c8d4ab50ad2e66a15b2394afd1727)))))))
(br 138
(br 130
(br 78
(k 7 10 0x5bab48483ea13372de92aac444ddd626e97bae3225493294b798843e6f494c622a904f662d5449554f40f3239ed642664f0956bc4498eb43d6e2945b9457e21e93294428fabf908d748c5bccc459232d9233fc9c6b8a19fcd7266b7b58d791c3de2b9)
(br 68
(br 96
(k 6 10 0x222479e22a8e934db44697a568bd2328d4795743d1749d575925a2e91112f5ae9649ea76d4687f11e55c3d7b3124610f28d333ad649a56ae46888ca346f47859c6426cc652cd)
(br 104
(k 7 10 0x6f2469f26e11f9bc3cdea53343c499cdd164761e09bb5c74fe55c2957f3313788c3c9b9fcfa4a59aa912313e5299e6e2e50e2944ccd455a134b43c2fe1298cce2ea30ba1d2654a4889092eaad2a474f109a95e6e1f51d8b86b1fe4eab4c8bf0a5a8717359212baad4aaf)
(k 7 11 0x2ac355378ca52a9152e90ab4a42345597477b5b555214a8b0fa52952294bf5194573310a3528fa0de4ca2d5b211d24c443e632710f98cdd531109f264269573e94b43d236ba8d72424b3087b5a4e7d12351b5d5a03ea630f37a2291cdc1755174a7a98c9d52f1)))
(br 73
(k 7 10 0xad949aa9915af11aa55d272b5e2a9091a1e3797e8b30837ccceb2a42fe2ea315245cd751cc4a255c2b6869197f272d6ab96e6bc3de2b92465f8fe07d97eb98bd5d4614a9197e8b12320e663faa64ed1)
(br 92
(k 6 10 0x4cd0f15a3c4fa5e8ea4ccd47582b460a8c9b2624c4c13aa56d73799826c95b5cdcd7879bc254ad60890c9de323)
(br 104
(k 6 9 0x2131157a5449c7d55a649399a286798483c9f5aa0fb335099ba8cd233532ad137137277895614387a073737884ab49b9f622a9)
(k 7 11 0x35e1e246a1c3d3345ab4748ab21e39957112863ebc55a992529b8ad1533564e3366f19a08235ab6b9883ecc4569d21f6633788884aae0bb5593ab44de660f25d0f27d29a8d93ba5e2a9037cdd9a2a5593351a5b494d642e88f46cc52a15e99a14951574dd5e2bca993851bc53799a35d20d746d64cd1a55ac1))))))
(br 136
(br 120
(k 6 9 0x44a8c28d3a3fabc52d2157947230459269125e7f56c9c548a5c9d1217ea926ebd7a8559e49924e50e8e8924c9b84cc864617f27a19fc51b5d5b0f)
(br 135
(k 6 8 0x13735c4c9122a556951372b9ae15ab74e93735cfe790573466ebf0a9286a5a266e297371fd56156891567914348d7ea928e11f4b9ba653af5)
(k 7 11 0x2b49d13792a24e90eb28c9d54bd422f4b275463d5274ad2d297231a291a755e1d33748d273f8d14c42a4fee9152488a6a5a6b5195e0a368a1c51abd3a0fad1152569a32f08d54ba4ff3781aac529372955a0fe75a257a45c50cff273ad3a2469d0eb3faa5ea2b49d2dc0a32bd4ae911a4e97b31448bd3a474a122f662a913ad13fcde06bf)))
(br 106
(br 125
(k 7 10 0xa0c8c0feab2062b61e5bca57e48c9117e28cc546b90a9988a51234a48775a4c559527f48ba44885fa74ad1d2a93f87913abf8794735c224e98ea6b3748d46f11263f83c63a8bcf48eba5521563c90f3d03fd1e1e1fe4ebf4e84e8ff370891527f9bc74a68ce9bc8c2646da7a6255e3a27298da4794ec5d46d1)
(k 6 8 0x495311af2b1121524cd0da31d0f235d12929a32314191a5e2a491a45d2146489334bd233fafd730d2524a430922ab11d48afd722ac559234a57e9174843a468eaac4eafda303))
(br 142
(br 120
(k 7 9 0x3d443dae28df62d651d130f988bf7a8aba7e1fe4e7526e1d64efb74aa443d2f1f6bf093939f6e95485796e3fd0c8787f5793751bed32d10a36ba4e0909d2993fc9df61aea3286b0afcbd0ab4f4d651a661eb9)
(k 7 11 0x1f6a90991d651a445c4ca55aa5f6e9098d1e0640d7e12948afce94850317f0f06f2fc654890f55cd72af1721f3728a8df6b90749fc5068f03558224a95597433499941a1afceb6103fd0d56998783a5569112aaf0e99b89f25493a0aa49c9294e4ca9d057946ab2e921126bf33444a8ec2a6845ce73d1473774a94758fe13749e6a3a68e7f558e932a65f6d1))
(k 7 11 0x4694abf0bf48ba4c10d15794628c44abc2e537448791cd3b33146bd5fc242c2bf4c5215c98268c3c075b0b44e94889d90898a42b913ec113ad187852ba4c1156d11a26d1269951852ba494b049a8ab4a54d52894a953ad157853642b9172e909d24d3252b45d6fb)))))
(br 78
(br 143
(br 100
(br 91
(k 5 7 0x48d31262416460a94a9ecb70f25e4752a8291d0fb0598c0c4c4faaf)
(br 87
(k 5 8 0x4250d4444c4d12b8898b8fd4250d43cf4346220fb3eb44aba262f21095cc4fa4c51305)
(k 7 10 0x11748c98c14b51218b9214c60a485058789887d50eef0593a94849119388552e2eeb22e93927829211130516e1e4160623a88c9c689093f57254c5dd69f1058184c60a89939112228eb4491cf475cbd055487da1ed14f52f48c4492798c15727f0415f6899390548d162248ea0b318187ec6509445d62473326291a2c9f8d19190598c0d7287)))
(br 104
(k 4 6 0x4448d15e485d6465aa13951a6451a363afb)
(br 92
(k 7 10 0x23290a6275851c65618ebec465090d751c854a29519207318ead487a4e49e3229481ade121365d24ca51558c955536560fe2ecce7a512ae4ae1eb714d3f4d214a91caca2b598843cf6449665d294598d752ad64305)
(k 7 12 0xeb28cca49ceb56ad4232a593c140ad2dcf31187889294eb195f62228916e22622ad828bd13d4490d2c25bcf4e240d231d11256c142cc2450eeb5684aa1ea5a0b2745c49e6e3ae968744c456b0919a3c9f616f318282ddf6d50eb97849d473f9459b1d2465296e24e7f2bcb798c16324645b92b0f0989fe4e5253187c1622a9))))
(br 148
(br 100
(br 117
(k 7 10 0xd71917ed124e1946b9b87d1953e0cb2715d7ea90d6222bf17e82cc4fa24b1741443c0d1251d170a5c5df681a1c40d0ebf68abc7e92182895c24fd2127ea7e2eb922248903444888414460b313e92107b90c157248511242850f688aa445832ccc9895cf643c0d2ab7)
(br 82
(k 6 8 0x1094350504f82c9c2473d3594582c3c0f30f40cce9f03e9129f09595d567387855c914f99e06bf020a23313e9122068b9ac41afda2af)
(br 68
(k 6 8 0x4c43fbec0ae735f9273fc3c3f85b24a44525989fd0f0313149e0a27e1e1f698c7606b917e21e90923177d848c94475114950ebf81a0aaf)
(k 7 10 0x2bc1fe5e1fe56abc0c8b8b940eae95c3c689218693d43487b44fa9892b5c87ec9c3f8b635c3c35c0c2e5fa0eab786d2d222bc4357e435318bc3c958b93468a98c0cbf230d10a220cc52a43425606875593310b0f40c4d8cb2706193a3c999233ee4e4c606875c81fb0d43e7a989f420747358fb43b455e2546510d3eabc4c4fa3ec914c572444910b7314ac0c4c4fa5c92144486d843c8b7314ac3d6e7b))))
(br 120
(k 7 14 0x49c55d339289fa05a30915566ab2224b314d51d1251e628106697f1999ade3b0328e2266240e32688cd3ed03928892cc44cc49886697f312628919ab31cd1c2b5669326292c8c1e55ab76ac3c087a4ed598c8d122cc998a5a4e879f67b2356c1407993a06b3aa90f08744c264a43d278c92328c95cfdeb11)
(br 104
(k 7 10 0x3aca32ac75afc40a22528b4a24eb22e1cc679b899c5eaaa55fc2423291a1d562952324e9bc457f030af40a223354a27c7f5591a4c4eb48c42a06b09aa4ae22a55fc3ca3a4e28f0f40c75c9e3a49d0f11a32bae2efb)
(br 92
(k 7 11 0xa50eb5b92743d4a127256d749c3c17b277ec8c8185187ade6210a7ea9643050a587921758eb40c5292727829191d68e85bbae0b611329132bec87a4628d7a266a352898af44ce1e81a963a21ea516eeb0b755d4b2126624e1e48cb72ae517e828d4a49d5c99c9c87a66b738cc60abf)
(br 84
(k 7 12 0x12a669563cc3cfb0893ad022247152afc98c14559061d4a55f90514a7dafc1e54a1f6a55fd84e23f4918eb419f62561e9324e819052c2bf9985fd84d5879fa1e44d906bf38a944697eb79887dcbc7921a7dafd0319093a0c798c8939fcaf558b715e958790f0eb2ce328694f98c9c7593187ade0a4fc295fa3fc9c49dfa3fc0ca4912528529f49517a8998c3c27c839388b5bbad7f11)
(k 5 9 0x464f521e43c91c9e0aad19a3c843d0359ab60a2b5f627c7f5591110f59ab52309))))))
(br 130
(br 120
(k 7 10 0x2b25bab421c97a3e4eb927a9a8a6ae592890549731d5b8b94348f15c534ca9f93acc4d889b582e6564d97f274984dae487a259240d6f310fa2ce872dcca568b32b47d07f5991e23cb721ae67a07b5ca6c89988549724d95a7b192a49961b23)
(br 144
(k 6 10 0x4669693d64ba464ad26d2b3485d123348ba7f21d6a224eb0e6a55fae42dc7d2de89988898c895a244396e4c64e7b25693bad7249e1ac9)
(k 7 12 0x16b23e4e8bc8cb7294165d66115a3acb38c89524ead1d659c6553090eb22632c90a59b8bf0fd2e94b530792bcf723938792962e5b893294b78495324e9bc650f12652c5c4d97b232568cadc1442795d4a26cba48cfe43ad4448a20d25e9c451aa9232ddfa28c7352afd720f2951f415e72892325f9172de5614a85449459331)))
(br 139
(k 7 11 0x585313442956a2957e6892134592354c92945488f1ad92eb8cbf425ea58c82fd4b3164c349a97a3454a1a2a52544c54a79878810bda5bad3104f15e51a64e20d68f4487148572a55a91d2f410a669ad4626a854bcfd5845ed34e6a55f81cc832fc4190a6b68a944a8735c8af15ea968bad9309)
(br 142
(br 120
(k 7 10 0x7b224b31525f9662a4c92645ca142e4a9a6a6e470d29a35cb74ca7611267172d7518b32dd9a4c4895fc3c27c8f35e4648cb7978b9172d7518b32dd9a0b92dcfd311326491228f395cc8d0e21c43a245bcc57f03)
(k 7 10 0x207315aae42a4b94de1ed1161669a21a25e94b375f92743d6b0916a2fd274893749cd72345ea1a0a30d28e5bbf662bf548990eb5905198afd724248d0ea43843bf662bf68c641d69512290ae49ba4e43b461227a2957f314861a4950d4645f8b943b4443cc606c9))
(k 5 9 0x2fc6b0b25ca1d9219af1344438d698b260614b334b715ad792bc61e464bf1e34b164a6a6e1b23))))))
(br 143
(br 68
(br 130
(br 107
(k 5 8 0x93c4428c4d946d55aba44a55a2d45aa8e6214ab590ae43984697ab32b4a39489927c81a8d72c1)
(br 67
(k 6 9 0x2d40e988c9d6a730c94f8b67d896b0468b36664c4cd819fc66923446964c4d10bac181a8c24729609a249c609a34b8886523d92af)
(k 7 11 0x2949f14a55d3f030c14fc3c48454cc6d664854cc4e9918c102ecc6d688aa61e2e4b51d2a9819fc608e95a94b40d92af0a932911325aa5c84456a990735aa951e0a9889953e2e4b50c25aa94195169f15a54a6a2b474ad4a9888b306d4cad5927f074a956a14b29161a6a62a98fbbba3d92af2bc9c262c9478a599a8f518d11cc5a94b64a3d5f17)))
(k 7 10 0xc91ab191a221c43c656a2525721d2f64c741cc818e8cd0ae152573c9af11878a52f448857c5cd721d031d15a8e97a11f2735e1e102ad1d6bda5c456b0911e4f8d50c91a29533464ba55f1d2b8d5109758b52be4e2d44c56ab9344c981c750e21c528a58dd3e3250eeb1a22a535295d24e54b3a52164abe2efb))
(k 7 11 0x8e8649af0d919238288ea0afb939fc648c984874c8c46646c986828923309a2b982a4e8b1f691923998e92e50548cfb439236ba8c528c920a5aae448e7a66a0aa92b8c948454851185730515a735b85353128e0ab92a5af0f21e192688fb74c7487c464e0b9518e92e4c95aa3e2e2cc7dab4648fd4250d3551174ad50eeb))
(br 135
(k 7 11 0x2b46b96e9919a2cd7a3348919a51c8cfb19ab3146d756bc4518d737961534d524238c1452966fd3c9332464c54d9991c570e6b75fae43ea628696652859a556e45d230a5339e52107d3cadc5bafd22c90673acf24c498d5e0a669234cd461235192a66d1c828574a99b273f898a2c1950a918b90f16a9c4f22c2eb4acf4435d64ed5f53d6625663053356e112790fe9505f99a5691a8daea9)
(br 117
(k 7 10 0x434107278682cd2a41aa5fb190b91179ea9459aa493a2e52ba5fa14a255531784b242a64615331ab84f54ac909f91ae42c8ca3893e262869c4eea993c145996e5286897317518254fe3ba1a1de0b2704ab24ef170c927add52fb)
(br 81
(k 5 9 0x1330d1484388df31abc1444bc426305ab868a9498d5e2ebf3ec86a0a4467f23)
(k 7 11 0x5f859c65922fc3d53191b261a07752b2456afe12294b7262a78e9b3c8e0a41486a0b233fccc193053355219aad0648e305919f6a93d905152c93c464a0a8321a82c8c54bed660849c4ad10d9d9dd7ea520a192771fdf6a9398f141478a0ab31d23a5921214a9d2c98687f27c56a1c5c9d214a61649a25715256bc60b2306aa0ab920af156afd1727)))))))))))
(br 107
(br 135
(br 128
(br 130
(k 7 13 0x16609d38a22275ab31116a514a4bacd6a29452ab259a749713652a2d7a8912642cb391859a5d7a0ff235aa64598a75e86d2f5321e2a3468990ae2f51e78a256a22c9b27a4da3d4ac112e13a44a5e162744ea2c448931753ab33f8a50f232a756eb9)
(br 81
(br 139
(k 7 11 0x9d1ac275022d512573142a4c53c91a93054a94812256a2946d20444aa4f22a48946ccc294b5459261eaa94691922b4305999a34156a529a8d99aa5125f052bf45a9c49b234c5a58b51e51517293a185c98a790e2b51828d99a3c9a92640840aa4f231444aa51aa7)
(k 6 10 0x12e11b4d44cd444a943c5122251a456332f13581c8c2a676a1854cbd164bd3348c4cd0c978652268629489998ab4a646a9b38a69333381c44969034b8a9314f20faa90993eb1556f9))
(br 60
(k 7 15 0x972cc5c95244840a4681aa4b94b8a9235821733d27a9d23567290a940e464f4b55994d60a642a56629c8326c4e972972789b81a947e8a94e89d408b5304a9468c14c88b204ab0a59364f54a7449916b952c5c294a7609550ca44d1446d2553110a56094b2aea6929b0cf552f912e4c8b35a893116895281c52ea522eb727a4a52f8cacc59a253ad5)
(br 137
(k 6 7 0xa72ac5591e3fad49ea322cc81a3448d667f44a742254a8b093548a9558b94a49ea334314a5c9536117a5c98a54d352ef9)
(br 144
(k 7 11 0x2d409e9791a9a9924e2d49e4ba94398b34b859956912d4c11325c92f40a5c9ebd0994e847a448b22a27a754a18a9d558278d6a513244af56b171322f52223cb9608bd2e4c514a479725d4bbe425d4a25d322f4513c5222e44b94a912656a1565a9e2910e291a653ad5)
(br 53
(k 7 11 0x27453aa42e444b553a5a8895489d11aa92d566730f5528a9888a56a82a53a5ca951116ed59da2c48d5227444902b5304448b348ceaa99494d16ac10ff234c903156a90fd4594d3f5612ad525856b1752852b04b0a9aa97c8a5a945594a9113244a7448972275124cad5ab3d)
(k 6 9 0x244a927460952a714e5a85cc5cd54e9522449d599cc304bd4c9720fb3d4455229c32847a65eb0b278bd44444b5444935669714a4e9324489d0bea9296661525f1bd268b)))))))
(br 120
(br 98
(k 6 9 0x2b52111aa30534da0bb4d429353ea8d721f458498d34bb3d54889a4c44d524ed29408f28b28d5af9)
(br 138
(k 7 14 0x46a246a8534ba3188b18cde7f7c85b91aa711a11659a9a917c8b7274a36a88b2360a7f3c9234a41fed691be43f91b051eb1144ab44490546845a35461d54e3e444c1424c7f82a355ac11f23544494d56be67a0ad7c846ab47d88cac7ca228b519231123e88b24d5af913d44c76263544592e37a2456a4c888ad225aaa797aa422d52518348de7f24c144fe49d3454aac519d5f213a2789d459667f2de0ab9)
(br 148
(k 7 12 0x464598e211d8c9948d1f54e2353d44aa4468fa27a7d53b04b524a8c96e82913549254649aa25aa9d07f3d9324086a9ed6e21298d356b20a6f25f110917cadd4e22c598e646482cc5133e5166b1f246a8d26ad)
(k 7 10 0x97304893a932a904ca258305256609210fe414df2b56be4488ad4c8ad549354752f41512d51112bef9568449671d4443e95a1e513afbe5523e475265822327aa648925e2cc8989aa44cae448d5a24731448afa252f8cb553b33))))
(br 124
(br 98
(k 7 12 0x143242794cadc4c93140ab44d6be2275f0de39a55024444aa04995584ac2d729706f24ce62b95615b31408832ac98902799e888cac4a5fb310288e31d3f54d37d2ca0a633d4a89325cab17255cc4458fd23e5d4b8ad536a28189aa449849aa438a2247ce6990fe49ae52e24d233c84148c4ad3344c4556a3)
(br 83
(k 7 11 0x13d25c99055c851144af41e50216e7927a89a766f0810c6b73c8b39cd0337ca49ea528ab543786f8a9171bc9e2429e98ce6ab48ab48ca229a9053788ca7a7915f9ea5d021fa85cf44f4cb1927a9993d85bd51e0979ec2cfd0cb192b652c12524d543253619e8949aa95378899bc9592a206275f4b93d095378ca2b50226495224af37126408995bca4f2a9)
(br 133
(k 7 11 0x3fab45e95b190ab5c95a951566a8930f2949aa7f568ab5ccf42556624d5a1fd72c112b3d496a57593792b564f53f83e9fa83112ab05b1ccde0ea6aa0c60994949aa5c944fe951562b5021367f24d82799eaa4305ea449190895989eb99083e84ccad2644ae60a1d417512b91ea1bc69246750fe3a9767aa92952a97)
(br 138
(k 6 8 0x9156ca4d51465b89554ae42a2a3609292526aa455a535134a456b55522b489aa43aa540fa694ba8d727f09b5e8519fd7206f48c64379fd5a0de914455289)
(k 7 10 0xad0f28b0f2a31192dd16611725e95a7326a1732b7ea3297232194ad5192a3ec32a8c792567a1e4571be26a917a28c955495a0bd4c94b28d53192b5aa15a8b20c1673d2e946975c8a32a454854b54f27f02e60a8b568989e43ccf513549bc22273205520914c67aa96a8931744a8ba389bc0da7395840d7e06a312a57cbaa95ca5d131f)))))
(br 96
(br 133
(k 6 11 0xa4a7a126378959d52e9592ca4349024ad26b91490df3d4aa322045a94a8f14ab990bec10537ca54e0af9d46f9eca4812e52e494b94651f0322a5492e25e5e0795ea5e32f5)
(k 7 10 0x1e69651c5c2e4f21fd2a2a4975181e4955ccae0afd0b9445fa2242b52949ae60b1f222224b90a349c5df614a8f435ea4a4b982c548b88fc4424a8cc5cf3297e88cc5c54a2b117a88ca2b1d0953787914624cf34b8bca5f6264894343f52a1e55a44ca60aa7))
(br 92
(br 126
(k 6 9 0x8fc750b41452840d463b1918a0f21c52f2b15a2d438a5c4b8fe5b946569d82cc459840a5d8a16f312f4989a451a0a25cf2a54e84b966529e44ba8c2ce5612e294f32b98c152729)
(k 7 10 0xc545462c5d0b0c55a8c51e62e08f1fd3ab70fe5bc7e0b312464094a2a4a52b4263253a94a9d5b898a2ca308162a3c9aa46409fd6a1035f274c50d53493548d32409fc828814ac2d2f292425363a48454a94b712ec50799f8791cca38ba4e5244ca34744a94629643178a884a548a94a29a4f4bc8616fb))
(br 84
(k 7 11 0x814cc98bec2bf298988957d470312e52a26fd18a5392624ca7103033d5122067e89ebf6669d52c5c4a517448890fe5392729455f645c38ca5fad5157818f597c2c4ad1d42d2e216d559824e7f2942df64cc992f44c97b0b7ac248598a9483f92f0b252a7ac91531546254c57e88d12e44897294894ac2c1bd571511651b15eb11)
(k 6 8 0x1194a45a92f0b146c50978598af522285889112ad42df612e9fca50b14144666628b527a5a8731e57a9785bd53309)))))))
(br 129
(br 130
(br 143
(k 6 10 0x38ad44e96aad1574495a6abe40d54ba24a529d7a2256ae909d599f24d52e294b50f93fa5e823f43f53ab70fd4e94ab513a44a5e62b912a529721bd350f24ba954e4c5292628cae512c1)
(k 7 11 0x3e4e93c42951e37b04608ad2325b8b73f89f16e918b7989fe4eb926256bc53b291d21234d69e7f5c84a94a4693f3711246d3c479354f94f5760c545a92e7c848ce27f2d49a87c9fe82975c830af4a0ae4528479d52eb5749274650d07574cac4485cd64491b53e1b4b547cdc1733d0a5368975acddd22365c96cb58cd3d830b))
(br 120
(br 98
(k 6 9 0x449534d27e97044a7e6e5369ea303fa7d520fea93c8ad0af9fd161fd2e252ad15b4d4faa62623c15b190bb1348cff5f2324a6260a2ad9ba7d46f9)
(k 7 10 0x27aacc641128f08943cfd6a27d1354923265731d0879f913af87f0fe6b549274d52524621d6ead0fe91a7f196aca428f3f89946112752046f6088d13328cfac113f89ab62244c0de8544cf4929f49a8858cb042a6a3c667a4453f1294c4ff4789ab5f2a70b74e85b9469d29eafad64701))
(br 90
(br 128
(k 7 12 0x51c6f3ec0d64dba64642c4bc447494723a38a313db7bed4b8ba3c3a64e8987f12e26492a6cfee9918870a4a729ec8cfee9858c148ca58bd7c378fe29474a5c46cd59e85ecf4b906f26e7a9ab55d32385898a6afb48e2e464fd246a3097968bd4b646e988d3c4d83aa5e821d35f1d3230a5518fd43d2e2e3a494d2c5d546135b1ada9b74c8dab1f)
(br 98
(k 5 7 0x2044ca3b090a3122992065212e810eb318eae4254a35483fc8ca787f9fa8c4bc4d3311)
(k 7 11 0x1171ab23146748bd438816ac642054620612585315c88cca4b960c740f5389228f8b8b7226712465212e8ca052312ab78f9193f44fd232968298c75729d0972951e8f84092348cf63224447d664bd0612132952262221c9727a09f193aa3d822526a9bc8f1661ab1f1bd2e46437ca70223294a5d8226c8f04f478738fa5e827512e4a4d5918495322a4ea9711ab3a094f889fdd30b)))
(br 125
(br 124
(k 6 9 0x232912a46a89728d724dd29549fc9488f8b9351134faa66e4d432a524f502a91539e93d94c667ea727a518a91fe2613ea98bc042267f4f8204fea9102a72e52e4752340546c5)
(k 7 11 0x13f35a7d150d65192ec523a57d3f949fc27a949033f8ba9c2b448c55ab091fa8e81e53ea9464b702468f296a9fe2a28c5194f4bc758ab91272531908194bf51d53b045292e51a4e244a7a8e4606b1b522608b9304f2244c1296a92d94753c52d2d3551a7c7e879489822e4c12948d51a3e2f01))
(br 75
(br 140
(k 7 10 0x1aa5e8d53ac048e91d7ea742e4a98987551b145485cb562a1f2b92f60217313222a3629fc28d52608990a34cb14bd88874d3c548996283fa657b3f7ca9c3aa3a3f5f21faf9172d59e8890d54498a0e2a9304eb1d062ae63a7ebe5462f4d574c7c275721aa5c97a7f24426d7a0ff4f47d72879e8a9294bd13747e1a6a8479aa2a4e67f5ea65d30b)
(br 150
(k 7 10 0x51c51d522f5727f1724746a972f944c7c2f4b93f82f5d311a3a3f0107eb042e94ab99e8b9ac85494a6a8895cbe63f0b0ea47c751be521fd323e4a51377ca3a750ea52ca4996081b622e95ea9c5c851a6622c5)
(k 7 12 0xa935416d8223e95548a523ea974c2c23ea36082d93685ba57a4748f946811d24f4e98fb555247c3e5019ec2d728913d404204d585a02e95e8889aa9522a80a8c2f50257d1f455aae9548f921a4a52a9e894cf46ac34bd74c2c9497b151296a9323a57b015c9fc2555210e1fe830b5c88727a7f80a740ea95548795c8889944cae546c5)))
(k 7 12 0x3faa429a7f5498aa30a344b046089d2a467a589f0d63051e3fd3d1f51c042cca5608355129f548a79ac405aa89518599128aa3617cb3868916aaa4fee9044923015e889608d523e539aaa9202c1a585988b52953013144f91e9d088aa67ea723a2ce227f8981119b9fd1f44aa48091d8fb054628cd545488a9c1129f1667f5489f60c2dd319))))))
(br 125
(br 81
(br 159
(k 7 11 0x4ca9cc502f995268a89962ae4265154989953b048a898aa4b910d498a724e129194b542a6268c8a98b8a9425199491915a20aa4609fe2a2b489a2e711565cc858af9055c4d195698a24a98c4d0d0513fc5451c8625c811c5319a838a1c7524c6b13c81a5c6572ed)
(br 141
(k 7 11 0x23254cbc48ca55c9e253ca446448ca27f5c89f2528e9fd5227cb915256b55e21d48d2330545d831514a1fe4697a0a3f4a98bc04282b94863a91b1462844ad4ad12218c9f44b15e20894791525c9a98af14fd1c8c98b2f1291d463a39fd72ed)
(k 7 11 0x234a98a9058085c9e2f96284bae5da9f035aa62a0caf962cdc4750d54a32435092a5194f91935602425216288cbc4868978c89eb976cbc2a454a94f908f408fd23526c19484faa62a2428aae4f96286094a1948db7a7c3891a8f14b2f80c5c3b4f94dd23478773b4f94dc3bc8cfe464c51825c9196ac048c9aa628c515b19789195cbb65f57)))
(br 75
(br 159
(k 6 9 0x49a1c95848931fc878cca45cc5444d4e07d255727f07d2765d3faa62a2431546448572408a978c4d8af918a156c521a10f478cad5e2454448c57c8c578c4c2047962926277133fc6572ed)
(br 79
(k 7 10 0x20276cbc4665e898314fd5ca1d1329d1c232794152197a4c2a4b60a978a7501314629e25cbb68e2524a5da0a74792ae4ff1b0b60752e92a5ba388e9da4ee0ab93f94b17a82853a597526304909219aae4548895e8895cc261727)
(k 7 11 0x51c07978bb50b3e68f6f10559c759388ea0a949da7f23a76a0a758dd3c5381d602a51da165098598ab518a8082ec0616a93b85b278a946477242c521a8c85a93a5cc851982c045cbb6963b454a9cc52325498a5f18213e023b4a78c8a72d58a4a4d5549d6372f)))
(br 141
(k 7 10 0x2a49d16a5c84492301528a52e53a8f29c548c1122ab2a60217c5ca3d3a62856bc44893ab97689f8c597bc46aa44a90a94ca3a82b054e7308948c3c90e4ad1e522d44fae4a914ec18e84653a5a89490e8956bc42253eb97682253eb93060a7f)
(k 7 12 0x42ced24c30420294a45832f5393c195825c94722e414c14cc04849830b112ed5aa3c12989bc4849e2b74e98a24694a169907b225daf15690113af103bc8e02995a8b521624ddaad27448e123b4da245129f5c9131ab3d2528e894c4dab150426529f6aa25522652914e2153f1d15a1954e4fc15827f))))
(br 133
(br 75
(br 141
(br 79
(k 7 11 0x1094448cb0446572ed090ae65afd29e484ad86f426cf2f1251d4df4f918558bd2a4ca294ed5ccbe5a25e4863f572d290d3e3301099808ed505210ff015c901224b960c145e89ac15722a4bd4491d294fd2f41fa8332b04eae9)
(br 89
(k 6 8 0xf53a505232305ea304a09830520afd74d3c305ea16a6f247671ea448eb5b80891202b976cbc8c9fa244b97685cbb60b1f)
(k 7 9 0x7a86f8086f0eae982d3c4b452c16027acbc404e95489ec04f59787acbe5a159295321fd73010b92960229582e98293c7492196a0a3d41be43011da90c645496a449014647ed04eae90b52e45c94a6180c169e075549115abd45c98a1d54a1d491548628c3674ec748ba755ac065e77)))
(k 7 10 0x12ab52a249682b9182748b913d94972c196bf4748ed29458535adcbc4d58313968e953c356a216ecf2f2263c9d29f0d5979d27591c042f44d4a5ad8d591a6427cca39b0602305211355065eb095b198772c27f9dc05724043989f3fb045e94a5c96a3318227d7a528895ad441667f27afd6088f354735a9d5d305))
(br 141
(k 7 12 0x3d5010a93fba49787f74817ac1a7a5f010a548bb4e941c643b4e940522444fd25f01141278ce44ba552ab0b374844c0452ba51e1bc8f0deb3304e648cc1046ba5524e8ed4aaccfeb5028290acd3a7f5c9d222448cfeb91234489d2656652ad602264ad29c318aca4695598834dc74cd4a7a6e6f2865153da7a03234f9fd8305)
(k 7 12 0x404e913e2ce9e30459ba51b1907360876a5480a7446aa566b50b33056a404b9166b511ec1829013a41321aa86a64ef019189b6090159ad42d6021dc9b136892cdd21448908380acc59ad5721664fc045994e434654fba44c82e9e53eb960c14ff27)))
(br 120
(br 159
(k 6 9 0xed053aa63a3162209f5495a5b7c8b90f9af90ead1729d1614253ab5769fc42622464b922aa907d54b15f2464712243893b2be5121cfeb9079539560e3095ab15da97)
(br 147
(k 6 9 0x4f85555b093fca48aa032f14e62c44558972ad8a22c972bea6a74ab5c89f22a57e9a27e467f5684e9fc3fa5d6aed15a24ced5c8ad29d825a8572aea9a7c60972948b52b4b99e8ad76d7cff05)
(br 151
(k 6 10 0x3b515425010ad829db5114e80aa476c6412e9384b142ae2a60854c54c145ccc4ba32045ad4a74bbb58b1b)
(br 163
(k 7 11 0x475113e5523e55a9f088b153f1b07cd5e320ad1f5f315405522251129621c7d22485abbe58a4645a9828d1f2c547a8c2e4a9315f2444ed8da5c15b230a927d8a977c91d09f5c95a2d4ad2e566ed4445c87d5498a1945b10e6f568a92e454b142d89137ab6bef99991123262bb6367f)
(k 6 10 0xa929c970ed5a9463054e3e58a8f0f915aed44666274b7a22c55192e9f20a315f216a5c98a4154d4ed5aed8d82cd5aed183111da17256d0d1913ec5b58c515aedafbe6667f)))))
(br 130
(k 7 10 0xe9468b97ec7c8b8652b4295d260a345c982fd8f85aba4b91da71173012028ab06aea30b329497768ed8888a9114ba25198091540488844ba66b1f60c6c25d7a1fd3a1fd6a0feb54c85992ebd2948fad5d216a24c38c7d2e1234e95c8f8b525ddb5f3fcc423eb54591f4b8afa469d25cff015c811a9f80a3e8b16a7ea5c9b92e27e4611a5a92f01af9fd8327)
(br 124
(k 7 11 0x267190b7a3c9f62cdc9985c8d7197694e0858cccca762cfc1fca913e8fb146284a552652e63f4b0bd0bd8a9dab93f85cc7d522a4ab071a89554f642b962cfe46062ae4329729f23e8f4b0bd8a8b9768ab26455aa453a04448cab962cfe3297)
(br 128
(k 7 9 0x9711223e975cbb427d1747c46d5d4624c7f93c8c4ce5e8f89712e93a2493ae5da47c52c5c1464ba263eeda588fd2d2791ad4156a325e8e8b8a31fd1749ca3a5d3e2ccc12a47f0ed48cff2725ebe24eb311ac14543553a468ab235522762aa311b76a5e5f19)
(k 6 11 0x18a276a28cae48c98a266a35caac1fe4e47c7f1513fae52eb50b962847e62b97691111f4bbb65a0a962c7462c4410e55cfd2701dc713fcee7e274a49c68e975cbb632fd)))))))))
(br 117
(br 95
(br 118
(br 92
(k 7 10 0x4643ee32971f6b7119529094e9094b892a753514186ade07370434d53e10147a956a21b471fd2e4147ea0b19232534514166268c343ec4f8c7558cc053b270fd518fe2069d9b87e94151e029f14ab52067e851d163f91e029d93838c0d0112981a032713b9c93b2e89dc24e31926252901a689d5e83cc04711166194bf52f1f)
(br 104
(k 6 9 0x11f4a4af252a7819f6951354663e21b2b10e9f9392f49df64dc8d10f27818794648cb243ca33277ea7440d014351a47c949298abec47d294b93b014364e13b2747c93bee32a5)
(k 7 11 0x4644653a871195a97a9715a3354e4b89c92eb52f66a27c6322d3b335298cc7c5394a568a3a3e972956a2228c898aaabd949c47f147338ad4398d3b2705296a56cdc5e96b2915a4656a818fbe4579193ec4bc7d461275bbec20693addf73124e1122dd2b3120607250fb4ac653ac9)))
(br 128
(br 130
(k 7 10 0x15a5299a19a9d4392e890554ee891fe3606b459453fadd3aa90895484e9fd2e2756eb925e25e6a08b1fd3ab75c895cd491a6a7f12f234d62748d3fadc95a9d530f14a29ca52b452ad4a885d44453a94c2446629d4484492ea50755b95a0c68f20c7f2ea757219a7523494a36712821febe0d688a2c7f1ce6615b352944694b1141a755327)
(br 124
(k 6 11 0xad0b52b494a94ae1fd2e53c641fd73351121fc1c653474b94ea916a2a4916695ab713b4a54e5296a5e95a0fe975c889129668891957a9728eaf8cd94a9d531f)
(br 147
(k 7 11 0x44a94a915a204a752896a948fab440b34e33b14e5488d5a90d14ecd52ca45a840a255a87122548a72946509f21eab1b448a9294a740af42262a27c7315268a2c2b4a93488952d243193e0c6a554a0e76334691164fa448186b4fa9e52164b52b43196a890ba46b450e1648f949aa8b5106a4d56628907fa0883aaaa57a9d)
(k 7 10 0x112a506b5a835bd5528d33498ab42ab1b032d54fe9754af49aa3217aa91fd2e1cc8f21c7f25231aa56e9d0bdb38bd3f889253351672baa68e11b2911b4a552bd5384eced2909d23662a95bc3c4e89d2f512112ad1fa8c9a2465129d4385eaa48914a2f5121a432af5529d4b88d2f45697b353f4276764a502535294689d5eaa44e99a56c654f1f))))
(br 83
(br 124
(k 7 11 0x122b71d2a98a866ba6330315a5e9472c28cca5530f0e62068da1d2210e7f4650225291095949fc10e464ea9122636716683fa257a4fd03028d7d3b2f4de4d4eb1b08c9d66a1948ca2481a54df290ad4de764de9a3a91d2067d94a05531f)
(k 7 13 0x4257ae921aa087ea1a8d1fb41748849f624e87cf47dc7e76810fb9e8fd8f9d45b91a23e93becf540ca632a921e464a58491f7e886a527e9298cc7c466d72781b4419b19948d17e9298784e95a5ed0c568814e89d5eaa45489d235a2fd8fc444648dba41fa9d5acba10a38a756e7489d436232743d5305))
(br 78
(br 136
(k 6 9 0x2de07254644556e68bd41fd47212b792a3216f250b711b4754bd62b0f20a86a2a1530d4642a61a4a632fd05986c16672707109fb0aa52e324d10fe2328b938bd4baa5fb1f)
(br 130
(k 7 11 0x16e13398a14ad1c66e1ad4110a56c545296e1fcbb3393c640d63f90b2f5b8719b8633f4a089f7d9c64e16e2154a3ac662a23222d6f3709f2de621a6432799ae448531938872dcb0cdc3f93199c9e32c9)
(k 7 12 0x6893347e330326e9485366f25998a910e7f8fc248c9193463efd17a5b94116e4dd27289332250249ca08a5b096b93a6f1f12725d4a40cfb5bca4e3195491926294a3221e3f033f42de5e0674fca64e21e3efb648fd24f03424548fb64c543ee8e9b90d1471ad3efb93ca43189749d3e2a28c8529c5529709721ed727819190873fb261210ec97ec7da31d)))
(br 138
(k 7 11 0x1966ec9068cdca3a6e8d648f9324bd1d572a304397b377c972ad1728f8b997888bd5050fa5ca1b0f5b8fb1415cbe68e2525cc164e3d51d0b91f4a6a54e9309253a522f91d3059baa45c9f61277db242a64e84ba449d4a49d0364b463a40e224a56127694c644b90f1f0ad3f8a514aad8c8e90e93ba4553377c8b93a50f19a2955a74cdc5c89acc51154c9e0a89)
(k 6 10 0x25d3e324294c9a2a52d1818a9294bd84c75110cd21ea94f82a646294a99ac0e6e2b50e2e47f16a66c644088dc64ea5eaa52ef9))))))
(br 135
(br 83
(br 130
(k 5 10 0x1fc599c59a5684eab53249c9aa232b2d695d150d46c8dad64ad3288ca5520ca8923d8301)
(br 124
(br 60
(k 7 11 0x4f466c046099b3517a5699a7f27a2655a46d374549dc053d0956093252ca59b191292659ab726280ab223f3723280c6c80ca59a2041965240d7c17a7130652a693b4aec2a195e7aa910a2533d379264842524fa0b35324f502c5)
(k 7 10 0xa931632a317b2127e356863046aa52a9a38b39dcf48c9524652214454af512cd0a960850e7aa9252c14a96b18a54cfc4a68f03233175184eec2a911ec127a80a3291669948c97a0735e8fa996287aaf42e8655e85d194faa91293891b4dc95ca532c55184a4d59eaa4a691940b152a12162a643f880c6d298ca448084cd84659b88cc7d018da524c48fa53196aaa59a97))
(k 7 12 0xa92de1b09081daccd8f93b9e86f2befb94894aa4549942556697848a925319608949330313294a35a31d07dc94d59e862a0449696fb9484aca449e428c866c665279608296531911af56881d4959eaa519132c514a949e613172560cd46cfd2b11a2648d66c665247e1208da5aa5ea23427d32ad0e2469529d0a9409322a57a129a3c0d1aa305293a79236765e88d94b360311)))
(br 91
(br 128
(k 7 12 0x13aa92b429a794e91e28eb39485754b34949725687d132c52b642126a92459af910d388930f27f5682232946c9da79f40f29d0fb2946e9e24c7f959c48686b1fcfa651459aab55229428ab449aa4174fa9714f2cc47cacf29d2657305)
(br 98
(k 6 9 0x11f214b92b94a642652eb903fca52a8c91d4653d8493d22e937d822b414ccbdeac90b92052e4a440cf48ec652a25c1f52f210714bb3532f9)
(k 7 11 0x54a54cd0b584c342a67a4a89566c645a83ca5d726489554bec4c80f3114ac950d1f719548929f495a3a20a068c8909233d26248c65f695648529e4991f6c9415729d07a9f27d254ad4c8464f53fbe4235eb11548f5119949193ed3a9564899324d512a2544cc84fef94157315)))
(br 75
(br 98
(k 7 13 0xf2811215e87ac8532b9132264bd49c242e93217471126912429984c7447e5245e3212a9d2331d12a38a2f3d8487915138a8deac9172065b0cdc1665d9eae67627a8e9c65225466aa44aae69a10ab95e8711469eb244c501a692938aa4ea2d4334e2a90fa3882e9c642b94989ea329512b0bb4566aa4b5408bd03ecd529474e21f602a314759830ae57b2128240b3532f9)
(br 128
(k 7 10 0x2e8a31465d3fae451af45854d9e87d51aa45e8715291b4a552cd0995491b5e84a69652d3aa93c8b52524caa4bd518a52f44e89d0cabd4191f59caea966c4428a44ad4e20b99ad9c3ed3c14ce2275293e8995368b2b222895487116a89132b925617331a793523659b3aa5261664caf4535112c89d436a2a907d12b9aa74ba4cae4ff05)
(br 143
(k 7 10 0x68c2428c95849355ac54c245ae330394b5425295648890a55499295848890891529d28919294a93aa54cd68c742f4fe25553110a94a84c97b215c8b52f40cb3d4ad46b914a328716a8716685d5cc6526324cd2e46684fa8c955c97a7f16a5c97757d9b191464a85d5842e97ad59e8465ab310d59da536166aa512f9)
(k 7 11 0x172689c44a99a82aa54703aa569533505549721a282cd511599fc2a4354f245d46b97d882ae4a9868b928c5199af98ca4c1aa9f0fa995c91a24b292e4d50d5989a28895d522222229581a0a4c44a8f2d11eb11a3aa53a325191ea8691d334d544aa4415523e632b949823cd5649a2b313d7ca0a222650fa5794882cc4d11eb114ea1a23298a24d16aaa414697c0daa485f282ae4ff15))))
(br 87
(k 7 13 0x1013148098a6b081b24ae0def91aad1099415127a9a23d4d6c98a840aa44bcd6c90aef9628f923a2768912ac57c95e3f370d18ea1a315ea102c57c88191aa380d1c466060c97d9ad522342b8889926b4eaa62a2a440be42752922a8f51b258b17)
(br 128
(k 7 9 0x19b1918305094cd4a5aa4f20a932a8c6695a4a552797cd1cb38a92b42b4a9a5a74f223f3b2f4a7a3e32ca59a3345697a9d15a9915a23d121c4cac10a195c5691d3a86aa43f9520bb610fead3cae60b27)
(k 7 11 0x54a1249c5d2753d0d22e499f3192a29a952345350d7192a4468609734b8c952938b84a912c10d6a9172689929d93bec2e5923e6321a254a748bae5ea86868ca4f90b0b463b2711a58553177dc54475f60cab90f2ad098aa4f264a25f2232649a31d4464f1f))))))
(br 91
(br 139
(br 98
(k 7 10 0x4356a9903d51990a652eb915e0ca912bdf61025c91e994b8991328f5aba42bc934b847a644a8992549712aaf2b67aa328fa5a056af911e11d49bed3211e23e32fd11e184d7093ed3a4a4fd23c465fa7d84bbf4fb74a4443894a42fb35a755ec9)
(k 7 11 0x3e42652eb923213c8d1e4957daa42652a21a99439d212aa921a997aad43d5193a5fa2561212aa97db243a532568fb5484bbed723d447ba4b964c544651e3d45aa1b0919a42667194c909414fb12a23667195481e52f48652fb4157245413f4b3e91efd13125e90ae44fa5652fb0fd3592a1fa1ce0a8f99c65929d1d227d523a4748e94353ea9828cd3a42daa5f6a7))
(br 147
(br 128
(k 7 10 0x54933231d24659a970ad2765eb50c52b50d4a5f63ecc523e3225d72ed0974790d0f29d10d47ad53224c274f21f52e16c9d2beb3469fc1e491994860fa568ca9d9aa7d5227452851569520c6599fc9f23d3a7902c9753a11f2b26b4f0ff613ea5d7305)
(br 130
(k 7 12 0x4344f832acc711374a4fe4fa744a93756c54af8a0a22651c53ea78caa4276620e24aa4ced12b9893e18c6547a7632c923286864932504a27f0ae648a23ca3c9f09f3266290ccd3a465310611e53b218a9190794e95f4bcc5dab91925c96a12ac92e488aa62a2354ee9)
(k 7 10 0x16a91c444788f94866ca54e62c64e90c58c9d2c913d12b298c8ed5c9d2242ed094a74ed4798b1918ae964bf427d3a4658a27e2a0a9274a78cca45c9920fe9174c55aa25f29032a462ae9119455262553a0fe4ecbd8ac98e84f994ad0914fc6494a3253d194eb25dafb)))
(br 128
(k 6 9 0xb525a9713a0d63ca75332316a334978c8cd4844b99b1b7d9190978cbed72ed04eab53228a9d4a42c87f37c6d520d6a52b4992a43ca742425d4e87f4ca5d7305)
(k 7 10 0x64c5462862bb632274c53b56a3144e91d629db193d593091d21525c9d27f4b8ed315113a56a27448bb4c518ae909962bd5930322a4e9526489312e998769d14a4b93aed5c8355525cc55d30520a122c9119328e2a98e8649215cc141c67a7ac245cc653a26481a7474894a648ca069d64c758a2750503fc6d224ec6498838a5c918cae5dafb))))
(br 87
(br 139
(br 98
(k 7 13 0x16a7504a8ba751064ba0632a90fb46894a5c245194bbf496a7e7e821eb6910be9794bed02e92465a91e1531911f3f6329709cac31d0bb4d3f52ab540be440d09488910917ea8c3f5228710348a365209774c0c21c0d642a435b949dd22fb08748442a06e9488e94bbf5021b48fa5cb512f585230908525d22fd47843cbc8fd85030ba5191945442a2b2143bec5190e2329790bf53ac9)
(k 7 13 0xe940c4d481295115a95a1d30364c6421d923a6068d11a42440be52e4a4817daa423d921f68299553151022b3296081f27174933190e9256327eb448c8d574a0aa94b874a0aa946a9c82a3211f8c9fab58487ebec4cd064bc65a20d7190a79e8529ada2fb22305548a9242fd23e989257da241ad522431f7eb447e8fd3588f998652c2fb40cfd8fc65929d))
(br 75
(k 7 11 0x354e29d8c919444ed4498b091a2648f962c842660216719449aa206896489d689013e484b258a8718a0eb19355115487522ca91db1923a889dafd68847902c51528cb55f2951aa68a06152f919329448fd1039491940be58ae9)
(br 83
(k 4 5 0xa93a48c88ca05f2305dafb)
(br 67
(k 7 11 0x25448912ad10248b149d089608d5306328d1f23a4f96289d1fa8cbb5a2fb0ed80874c0c7c932449d3019a89113d94b04e97e884a067ca228922281a74448f952d22ed8c9013a447902f962ad4314516524ec65f613b1912923a8f489254eb16124944ea4a89344e94660634410b2948b14909a281a75fac9)
(k 6 7 0x2254674c044a9126abe43a606c90ed18ac93e5163e4609a2ed0d1979d2c981874b147c9d2b51197c8d131612224e981b24af37)))))
(br 83
(br 139
(br 125
(k 7 10 0x4d4d51ab3d1aa4693d40ca416e7a9f14b9493d408816ac7c3555a668408cb3d27c40c7d521326547c8162be44659a1373d67a8154848a058a2048cb548f468cd1025291210252d054b8cc7d2ee92322b25d11e932947ea32819e8fd27a7e94b19948f947c9e9464a851cf502acca4cac1)
(k 7 12 0xcd2a4316522a4e94f9378f8e913a51b451f0311f6882fa771f54bf4628668fd3d58ae92067eb44f9478e90d174bf4f98f8593a43e502c50e96899a344811a2a59e89913d7ca058a8f0d18e9aa1e4a5a7ae92554a2060620529152d529711295fa4edf31f8ca5c2a4d54f8c147a1a354a90a59eb05d305))
(br 125
(k 7 12 0x4f553190c5329126088974860d15290cd27d52d58cc748c89db351219494bf582ed10356826512329aacd3042a29ea04caad3f91d3349d903409ab3d2b48095a4a99a4a484ced5f9e995522044c99a584819e99440ab58a4a455e829fc6c27f3d5493f66b5632f9)
(k 7 11 0x769fad114634489908894a59a74c04669aa389faf9032b34d13a44a552fd8e8a3334a593b4a59b017689da025192254d2ccd8891d1a2ed4446abe48e9da88d2c7cc848892929475265f2cd0949aaf94a8f99092944446cd59da523abe59ab30a3549a20816294b297cc0d2f19)))
(br 78
(k 7 11 0x152f51530d109548d17ec7c7a8fd68a345cc1424ab09fa978fd90ca5723f454c549391a54ca5a2fb172548d12e43ca0aa94191a17303172fd15252d72fb948a93f48d27efb02ea228954972978fc647e9031a2fd8f8d12427eae4a97d88f1ac35bf4338d6fb11e2a4d73309519612818657ec7e32c9)
(br 73
(k 7 10 0xfd3ec4655284919304d1325fb45232326122c3197c85ebec5ea5c52b25fab911a2e52f0d192469313a4fb2e50d54c5474a1a7a8b91ea86aa45c9d2fd0a97aa364612e713343887154972fd152f58c90924a4f5ea0e232a8e32305d2fd6481c5d2bd1fa488791c438a0d2eb91923c8c98c852ba4b9255fa28d1ac10bd3c86b8eaa5f729)
(k 6 10 0x46c8d0526a46b242164e2e4d19a86b51d3554bec0717caa474a36462a43a552f918254a3494903425116a972978c8b90975cbe5921724759260841b55523717254a5df71f))))))))
(br 125
(br 135
(br 133
(br 75
(br 102
(k 7 12 0xab1560e24ca74abb09aa60c64598d59f8891127aa333f4cc249b9566a8912052144840c858a1022ad3760cb5ea26aab35632f91f2529022f53a2f4f91f2812955622e9122e59a25ab0120213289908b38e89dacc9acfe32f1)
(br 74
(k 6 10 0xd50fd949196aaa43f54d121a6c750252844c25196aae42a4e242848cf5aa12144ae420642c5a6be48c8b98e94a4f43f9373acb5f20a4a336b564ea6f2328127a8ca9652c1)
(br 81
(k 7 10 0xca204e2204d53ec044cb1478bd4a1a9e205eab91094858a7a862ca5fb3f075608f12f4fa3e4f11c58a14c299f4c524d7222b6544a7c2425f1352fdde322e53511ea514e17260a3d1281c1844ae4f926b0123a4d4812948fc1c668717)
(br 60
(k 7 12 0x5c8bd629130917ba68609734d328d544c04f51093d56d4e929314a5ae85ca94d5968f11aa789cd7b1924a6a89aa52c5282bd848b0aa49ba5255902c57c8f925ea794b29166d58087cb141c4896aaa4429ea50d2f8caf5e21343ea641c465599522a4faf91ea810f1a38f149af440a95833d10222556528b7132b308d264819aaad8a534a55c84d48578a32c518a8cae49aa257b21)
(k 7 12 0x14d5c8992e5173284794a9928a78aa67a354bd44c04a68653d4895e94a2f53e9fc24549e25c8c12e6822ac4eae54a2e4f15e85eae4f16ac64304bd808c12f6321564fe8a99628c52f5121132d474489134d13aa6a3a274e71729a9a9178c91744af57209923281388fab50fabd132265190b5a2be502c504e9c46d1f532555021159aa751d0d21a4711b53240d34bda789aa74bd8cae49f21)))))
(br 91
(k 7 10 0x2e4355a278cf45684ea55926897321334478a934435abc689725b4fa944f4a1c853e14f42cf521126cd8bbe44893a276422449d668c92a49d4bc569924ec843e4d55c9295492964a547c93a788f16ab34feb3)
(br 83
(br 96
(k 7 10 0x264ca6b1f2649e4a30a35499b451ea15a7acb5f3370cd488f92c319428993e4c91f24cb34feab1191599e9942bd02ad358529933d1fa324a53e95b593c8409927f16d2a224a2ab265455472922a8c844cf63a4be52f1)
(br 124
(k 6 11 0x26456a4448932a915a28a813c54325361549e42462a27ad554a54569921e2ad48c844dc90d152915a8cb567e56493152813262ea32421966e0abc64de9155891405aa2249f8899ac65e2cd)
(k 7 13 0x129354949ab150994ea521c5aab304a552465aa5e99b3f448a92f4d5265663349152c2424ad5669273354a2244c91aa90d544b3567010534c64cb35122a4991e4a317b218a846b3566f127a7a8f1449271ea8c9cd4a19ca92bc4892a735988ca8d2126e788896acf62ac9)))
(br 87
(k 7 11 0x7ccb52119ab32521ac7c98268a54304d18a87c98244dade2a34f895335673703c6c73d358649fc7319a6759c9c40a021331568866912816096129a486c2817c8b0be4b098220c7354c642ae428ca52d124e5494666c054a23c730a092968a95153e67a909ac4485f1f25742894a24d18aa8d9317)
(k 7 11 0x3048a8b92b4851731f60c9c4bc42a1295bdcdc4a4f12cf271833724e53c60c9e52324f94266f7b3c8649568515a449a26488560c9e42670c94053a5c9e2161a7ca4548f5465012c2d152a762e3c4b94564e1523c5826b1a2789f210b59609e468982959b96c788f93c4609a278c54ae34496be43063a92aa460868912c18ebc4c18d13c6d7159b8529f2a94548acd48a9a27ca162ea3)))))
(br 124
(br 98
(br 75
(k 7 10 0x1728928e48466bc51228d7285236448a9225e229b350895ec85725d01d59ab34493d4d4b0c749eca55207d49a8c44e3a9097572710a96692a4d51d13f3b243172e90a253132542d4ab299132133455cf69a8117a474476529323a80cd5460b98e9c49ac048ea062616132cdcab4a4819e85d24c810a78e97a5b4fb6b0711e5265bc5e42152732ac55a059a99)
(k 7 11 0x11d2b5613fcdc45ec33d08915e52225724a5e224cc98b81c4ae850ca649fc4d5e24851d64a266ea306745d1232445512a6cdd3e29a8945ca6a052aaf1264a419b4d40cf52a4cadc9e88d9e23c9024f4e6a949889a7a78aa481428814652a161329033d09fa2e9332a8c9ba3655b3532a7))
(br 83
(br 84
(k 7 12 0x3d5133c48cb546a97e4b43567735276afcc55a356331f0bd0bda3c645ae6e26aae96e8ead8994715b615fca412956a0494a6a65898a3a76ad5f91b66c044c871304994dd022634778917095224c998d7c991358cbc5aa0d53c6621e2752644498e3a94d1c98a3b1714607f8ed8ca3329aa45ce73bb08994744666a4d532d52628ebc6873d)
(br 91
(k 5 7 0x1e33d3548b89ebc4c6ad09ed3480a7a6345d223c532cd)
(br 140
(k 6 10 0x9110aaca3a3c478d0e7ac13544b91228c949e5324853d42af44495e3c4856088bcf52946cf148ab43567645e864ee2a4ee025144295a4ca86f10e278932d546e8e46cafa764cb563ecd)
(k 7 11 0x4c912cd0ab9e95f28f0356a44a29aa78a2e968f1908f18e86099a6f8089eb249eb344c8a3ca606ad9a9c406f4d67a911ea9966850cfb3d22a3567a956481952b3d0ab42bd58218c13d22245aa6f236245aa5d15f31848cf55651c2fec3512035f94a042ea655a7f))))
(br 128
(k 7 12 0x5e88f1e47f609615346ac5546548a912254a7d7f472321ac935493b4a4a95f95f171123353b8f859ddc5ca53174988135447b04b91aa8927a5ea668e334c104d33632a53889947c6685e9953293548a68b39d87d9485c8fb134f533473fa5c56929548ad908b52a449ab57e2a449a459ab7)
(br 138
(k 7 10 0x1229fa38cd4bc64788f15f95e0cd6ac7d2ea90a34f8d52e52e3c47a8f144972975494352d6e930a1890ae490ab6d69f9b84a52ac115678ac2225aaa924213f375192a534934d4d59dae52e2b495132cd5b84ab2446447a5566c11aa78aa416d3e1d4995352a5197eb91e2948b74cab68e7f)
(k 7 10 0x78c64a91fca6a8cbf1465f953171729a9521c44d2f632970bfa391d1f4ada5adc4f85197eb90d5334e248573194b96e1923295e9f16b4ed725a8b524240d465fae66a1c56127a9ab55522e49eb54abc7459b34bd8ca5d131f)))))
(br 139
(br 128
(br 154
(k 6 10 0x791524f95e479ac3993a5c8794f91e2e4735fa4c52e5214e974c828cbf32a5d72484911945792e8d4485cafcb714aa7172973cd34449724f453afd53310a914f90a66c21e57228cb911a891e5ab15)
(br 82
(k 7 10 0x1592a454cf4b48d5a5a7b190bf2e68225c5bac827cbf23d27778cc9c5153b22b43ac844a345cade9b21060966b24497254cc40d653dce4e5868ea78b0aa51949c2b4f213a794b94e2a4466ea915fbf69729)
(k 7 14 0x44af48d11a991122bc8ca5d325711a4c9ac5e88cb0532a714b3c9315181e4a34c953150a394b05315387b23c8d073538ae895f89385e9536994d2c334bf5e9322fe52594bd1c2f6322e5fa548a72247e8b94a58a97a68a71c410d128d2a6628115229a7929a3ca5d32242972fc98c6d7a3f4c52a44c54e5f9273152f7308c9fab92a4c54b8549e4a360d2e52930b9a68993562a2e4992524c9652eb7)))
(br 98
(k 6 8 0xea40a5c4862a5b840ca440894d351549c852eb924228c9086b94abd120a73cd045c8f244c862ac9)
(br 138
(k 7 10 0x2fd5252d6e2fe6213ab790ae42b929a38b91729f23d264a4a953b04a0a625c8b74a8bf2dd261255f8739ea54f55385193e12590a629d5398c274d598a3512c917e2bc975485193e6305fd854a6aaa512d1)
(br 148
(k 7 11 0x25c952fc529ac25d7e0aebf9a8518d69f0aebf5287b14a4ca5d6eb9039afc97a38af232a3127b0afd4ad1035a7c8f529190cabf15e8d44b241fa4c4e31d5f8710e31917efd4b96e2dca593251a5d5229444a8c2454a15d46bf2dd920ad7ea3254a8c0e3193c9469760a4c9f92f9891924a8ca248c91331649190f21f4acab49f61152256328510d938ad1933d7e8790714093cc98cd2d82a7)
(k 6 9 0x13f17a6acc454927908476974523b0d8cb04465122541cd132124319528f54844369719608584d5b9c9c1129d244c6244e27312660aa662c9)))))
(br 142
(br 138
(br 163
(k 6 10 0xfe5b97f3117ea08d598b2455a525cb040b49fd9254cf5127a8bf5cbc412933a7c3555297448b919a5faa428d7254b542e8bf6ab24819614fa64fed1)
(k 7 12 0x3041fca778aa4609374c5929526e3045594ec906b4f8d54b8f153aa6628904fa2592c501fe43270d6628f126aa3484ff374f84cc856eb90648b9324a9304d62a54e9f9bbd449d3e4b852521254a39ba7cfe2656ed10d5538c9344f126a49a5c2acd564a9c789a25cadd660d5689414857229c909fd93431925c8b978d353f3b))
(br 98
(k 6 8 0x4fb2448889a05524bc8cc7c40d1c279215e89540ca57224e978a32568f29a6a5c13297232a754849929a3a5cb75c8672bcb707348a9d92b3)
(br 143
(k 7 11 0xe64093a970b7949ab310d566acc8c8b7464a92452a49d1944c2429d2a5282454e955985fc9d19449372964a60627492ca44ab5552a727a5fade62c90fe549192254612a9d09594a628912b194b96e2761c50359e52971fa12e9f9396f4d12e40d6f315fae427a9594894a9e324642b8a34b9193254f29448975cb044b852d577ea5e6215c98a5d12d1)
(br 148
(k 7 11 0x1925994b271fa344a93f8fd52a5c51864a15121aca3529662a4b0c6454a552e10a2d889294ce344b90e2a94ba7d7f470a93252a358a55fadc29489305465f8b312ac12fe4e2cea31e259d72bf4b84aacd6e9304f9fd192dc992f5e212ab326e12b1912a890b6bfa3cc55213a8909548a94278710fe398e2914aacc2fea25b9520e3478ccc5921464aa24448c94ac6582a7)
(k 7 9 0xcd17a2ac630eacd44844d3532f11477886ac64f15981be5ed506ac4ebe1c57af198aa43c51212e810e2204993e912f15490d112f12ae32c10952943f86378a269a51c57d2b4b112f10c6a9989190faf149c4aaa58212ac10673e8fe254e6910fa1fc734aaa566c9)))))
(br 148
(br 83
(k 6 10 0x11a9d2fca31127ea1a2955a13ea580a4456a029915a328b34c438a6632a9041226625187104198a55522948948b244e92f2bf4b279194f4ad359460634ea245ba457ef1)
(br 91
(k 5 6 0xbf48c042e53e12a78aa566930bf808ad12e95549920f2ad2fde29d)
(k 7 10 0x22a7f22a52912a309d358892a4809e29d3c9152949aa2546670b3226a20f13c8d69d1e259851cc451b462a7f9acdc19d12499520d65b089358ad232893c99d3a535151e264accff271a24e93e27de20714ea7cae29a890894fc544fa942253af193afc5a9322668e565350b95197e4ad1cfe4b43f9f48aa34bd448bf1a29517f3515268a953a0e319232f14043f506b91e2a30715c87178afd2697)))
(k 7 10 0xb30df31265531911209738913318cbc40b69d1fd3e5b852a449915aa68989fc734e94d518a698c3facd9a89538d12d27916a5ead28911aa6a64534feb9286938755b8bd9ac2413b694f82f4ba66a249959c652f01))))))
(br 95
(br 147
(br 118
(br 92
(k 6 11 0xaf9b4fd33a3c2da1c1159aa3e6323e87368877e9cc262633688718d128a9fc4986d0c6894e94ab516e4985b1b421e067f16efd4e8871e33b5a84496d3e97)
(k 7 11 0xaf2f418d3acd2524e68ab50a74e8a525d6ad50fa3887f44889669195e83f8a757a255a2329712989a3a8ca256af11295787e8fe751fa870d621912224feab4e833a74a293b4a64236a5c4e4aaaf52b440a27f8a9211033f9aa3ecc4d12730d3684c4cea714e7f44881089468d17e868913033fa755ec9))
(br 138
(k 6 10 0x7496e4ecfe9113e244b93a4f109f488fed1a3c74344c93687f48677050ab56c6aa5caf48a4209d64cfcff231920b9a6a4ac990952488893441e54ae92e44eaa52e344e92a453b255f17)
(br 128
(br 145
(k 5 7 0x13a36a5caf0b51b52e1dd5e152773fc143f92e1fc529095aa5ce213e6725c819fd3ad5)
(br 130
(k 5 7 0x2766a2a49daf85ad64da891525c866d64934d513310891129d2a4e61b52e0ee892a55ea5)
(k 7 11 0x2e45a8af46a241953a2349d2b5132909d3985c9b52ebd0ad2e66a5ecc41229329c498eb751226d3989d0714994e6d4b8acd15291fa6b29d5ea51175699a5a9174e87117a9f13a2457b2926a36c5d2e19c14f294ed174889323c44a9d3a730771c65229e2e97528710fe9d27c4893a5a96f2904494f354bc5e62d5)))
(br 148
(br 68
(k 6 11 0x38af4c9344971a264abc408f61c57a53aa43254e4b95f21192528a51a53a5685b5e91d2f4a554a44788871d2af1022da5e3e49ad4689024d53148e0a275aa20631a75927f)
(k 7 9 0x78ab41fd7278ad445c7493b689dd22a501cce2d1528f13a56a43438c75729709140cce21c6b578195925cc0cfe1faa90ea54b443497ab94b8fd32490ae48ea42d10339c5a2910fd48572bd52a745481c502a94b91d3a419d2257b254aa7))
(k 7 11 0x1198eaa454912225aaf120a5157a408bd788916aba429b1d06d7e91938c5ce6112734e952224fe274a52255ec90326be89818b532444b54225a264c0e9a1a22429d5ca5c282b94ea941929d81cc474a42294c94d42e66ab5cc6064fa260b1f)))))
(br 139
(br 87
(k 7 10 0x2a4649a2468e93263254c7c4b855e32a5097409354654a2955329688d123e8d2a5929d102749294d448a0552274409293b90e910ee8d64a9c56855e8aa516a5686912e814ecd4e210348a95fa2441ccad9a8771cd4a8914e814687513aa50f639a34aba06a2a055301)
(br 129
(br 83
(k 6 9 0x19a52a444096ef908ca052e66ba455c979a96e40aa40d7314e8914c62a0a32466a54a327ecfe52c9)
(br 128
(k 7 10 0x1250db3d28b291525bcc42456a549720dab94e9315654544cd44f90e4b8a32951e21c27a3c36a5d3a4644bcd5131f1465a897528a5334bd146294bd5acd512295233f4318fd5ccd53a570895196a0f3353f54a4d4fd4e88f0b59aa26ea16a515123a5225ccd4da6b)
(k 6 9 0xa9152648e948cd426a575192f1f07ec7d2e2951d26a5bcc45bc5448a465b94b295c88709f290a92de63156485292f19192fd4548cca5a29d)))
(br 81
(br 128
(k 6 9 0xa522a9d23254ae4235199cb54296329a953451123884ea26320f2a57e8a922a7ca446aa2438a32549354a5faa5ba8568896a9733514afd36d2c1d493252a548dfb1b)
(k 7 12 0x6aba4a91392a6ae1fa6d9fb2423257918388718ec6521ad8f91f2d51b67e1124e5a274c7474993211a27494a29592fd1260ae81354c9448b91212ba249d52c6444be6971f0a7172934b91d11d38a4df23d4f91931d4d43452e8d10a528a72e52efd2a63611a64a74931f25488d64a9c388f91526497d4f5f9fca4225a2334aba4248b251a1a31d29d5315))
(br 75
(br 141
(k 6 9 0x7eba424ce23466a5b9522e45a94a53ba5fb2916e2247524553150b22948d1d481b682d926595b92914a5cd6494d15fb01)
(k 7 11 0x1531f1f2931fa68894bf48c8a5949025b54a74355d220552a71195a84096d52232b50b594ba44654ad1090ca4e27e85b8e3294563ab94982d45ebf6522528fa9438a3a9390ae42a51952b453a0fd949aae95393906a9b51b3524a9cc6420672baaa42d4b9ac89d29e6a2f4b94985c97c7552bf6034b))
(k 5 6 0x4047e9529d1154051a7ea4c7ca6a325fa20552a7)))))
(br 143
(br 75
(br 91
(k 5 7 0x68ca449be637530752da7c354758082dae5da414262ed9483fd053182ae53b03)
(br 84
(k 5 7 0x4a4bd5d4af14ba984e9d53e252751fc7381c745ca361d55746ce22e51b749fb05)
(k 7 11 0xb97ccfc5cc0c6a9a216ad574a345a9570755a97b03808828eaa51298087182ad490af5d208dc14e23aa95a23b4449da4ec143e6369fa0640e0a7f5ccd417ad580844c6c710b544b55f22d4cd14e44af5d20eaa52743347527eed5294b4fd290b6754e9c4355da956889d2244e8d54e5da951f22263a4e9da715cc64405aa7483aa75a24a51d4148089d0a30192bb572fd)))
(br 91
(k 5 9 0xa70da9d4384c5929d4541053ecc4b94e9b44a45148951505314abe4ff03)
(k 7 11 0x2aea320a7c8fd0f93f89144ab4808898c8c97e8e61b4b3a24fe9d818224ed68a547c844c0d929108cbb5a259d3f0fe448da345fb0364a755e87040dda6aa2602355d220631a04bd07f2071940abc44b3481903334fe19b1b8ca45f2464fd2522531d2da444e91d1129d819fc1c5221b51a545194a912a3119235021ac819fd3aaf648af0814a5130308981a37052062133f40e520ff470ff5f8dbe552a7)))
(br 118
(k 7 10 0x21a112b58cbc452b448687f8c85ac6696b9068972978c878c4c64973050d517af13bc66ae43438844a9d924a5a3199fa8c8c8b52b5e21fda213953a3592af0d615af1344c921c689355ca5cfe08d98b254e1fc68c756f03)
(k 7 10 0x424f10f14c5531b0a978c0c21274a5d3154c141318cc6d1246dd2d527e2dca98db24518fe578819fcaf438a523b4713f8ca4d2e0b94e878a763681a5d6e04ea25aaf13a425d318da0682aa48188940cfe11a895189d23a714648d2a55ec953ca45784bc64448fe4baa4b78d8296324652f4b0449fc84a5e325bc6c48c973fc0dab01)))))
(br 87
(br 139
(br 98
(br 100
(k 6 9 0x1f27ea7c2730d36a2a8d1fa106424648cd4451d0435c86464862a9d04e4cb45297214f9215195111daba2b214ea244a49d8c90d1032136819d3e43a751243521103a6a4b293a62a91)
(k 7 11 0x156752464ba5e89a042072325e5248d52227351219192121d2f2940c0423a910b748ca4ab469552432909194bf490a528908923a97336427e85ba5d234d0f5368914866a246533f40ba4113235592128b4b2544aaac50519a28da25541466429714d476422e91d4aad502f9))
(br 83
(k 7 12 0x232a5224748718ca4299216176324092742c4893d336431952894a0474a95fac11fa4653a40aa426a913a932408912a454a648180844c142ea642b2a394a05826510266915405d213b3522674a05528d073449220fa991194a58290a2486a32912a836a644491ea50ca91388464eac1295fa2647ca455216ca347c7490e22547291d290c551ac9)
(br 78
(k 7 11 0x157102fd28a7ed6c29440cd67f0b28a28a97ab9fb1f07b296522045aa948d44848c8c5bab49496ea54c891ca53529513334a28a5abc1553011224e55212ea99a8972a4242714b90b44d4b28ccb354c93f0cd4b9c4fd4087320c6690b419394a4a225e32710ba0dcd666aa54ad113f49e528a9193290d4f45bcc4fa4644564247e3247d1598a35122242ea0c8fbf441aa5a2c9)
(br 128
(k 7 12 0x29687949f29121a478a5c34e299129918479c50b534fd52b04529054cb449aa0aa90ab4791a54b342055a204409f2b5488811f240a45520fa36b44ad21a56ad53210d4c8fd48ad40db39689154895283529ac3695a668e93351a4a6462a44c898ab68f2ad1ab52b66a0fa0cea346ad4a2aa494ab4cd4085aba4549f4ad29a519d28d3354a89)
(br 68
(br 133
(k 7 12 0x829a44a582689d4609a2991828d1522ad8268974161abc7529608abc75a215a5499b577c91d1278eb04a9335d281122122b5335d255c484e6ab0eaa9335a3351617c891485d202fa8e7290aada2a504a5eae94544787755d5c74a4294c9e7a07755d5e3a115478e6a3102272a34796139ba51ac9)
(k 6 10 0xe915664c8447839c859210d828d12932956a91a20c13291ec908123d92334b540d579aba51a304cd4d4a51d2812964788d40b2632415351cc464e94ba05531f))
(k 6 9 0x2ea6a44d0252cfc4094af902454b618689ea1b3f8c889a5e51cfdeac90813264a3e5ea11d9ca3ca2a533f8cb0410647d65824a51949c3691dabce54a2462ad1))))))
(br 143
(br 148
(br 147
(k 6 9 0x82b24689da64a44a6d1448a0221d92324ed60ad460a0a76993211055493d649214149560bf45a881629822254a2249e98a711946089f449f592e9)
(k 7 11 0x4049ea0a2ddd32d1d26494e3244aaa56efd1f21da8759a1626e5bab4d182c8429e0225ca7548f9204ed3258a8c8324d13a68a48a429f5bd2c42d2a748e92323a563859bd4e324fd3a5090ad7c9a2315d30b43cfc7c881202ed5a9a2225921da62a443a58a8cad45498274bf52e09d64d445a889649d335212c59b854a246099519182768917cab444a32c9538d1414549f21fda2953a56f03))
(br 78
(k 7 13 0x5ac7420b2742d128c95a991458c93d2244c9943a92755ca53f4a24cc663a224ad0a5ab9fb1982aa459853a4eb327c56a64a9828938cd4148746a25db0112310e99075265528c9fa978e90b3f51976b44244a220682cc4fa20c9094491a1d8a4848594e939441fe2a8198a4e5618ca1c98c15121fc47c9c7ea1da2c9)
(br 71
(k 7 9 0x44be4e926447512112ed809d24644b90e897cad44663a7c919225379193d2a7195287540446a0a8976b04439053a474a3282d8c5bd2ea60a79e9f453c642ba0a43a2566c920a254cd415da1331d0754a9330519a2560aed32843acc5bd4d92d1)
(br 64
(k 7 11 0x6522442d0f3f1f23e61623a54a26129f0c51925aa244396aad7cc0c3a474c9c848c974a333f8588934484864a25d28c9a29f1928c9a3038e88908744c04d118a449a2c976d1452c7ec64448a9a5c2444a3268c0e3a23281ab44652ac50c54652e2a54e1fcc52af1943a25f214ec912162be453c65db53)
(k 7 12 0x1531d41476b04828899291527b0962b24314c98e8c93060ae9192264599d63a1fc84a92898284ad253976b445285694a5a98a897c89926ab531444a95d24143fbe55242c909f274c14a511246bb5824743f935295130512aed68935294609a31d1a2112d19a8a72254b05085a0a896088968bb68a73)))))
(br 147
(br 133
(br 89
(k 7 10 0x7496a671fc43d5c4393513aa53248e21c52992671d8a5324125d32926505192608cd80905689d4977b0fe4b8609a2653a89a9dd320c5749dd1a528689d468a0a1d48d628f1449dc7f6490c304d13a9212d53234446932e92e8873a44056a9920aa90cad19a8d13a54a2248d10d82a4274a659273)
(br 79
(k 7 10 0x6d0e954a5cc91a2649d2a50d6c11926089641a1411252d6e0212144b15e22259219291295a20dac5252194c9a288d535e28974cd47eaf60759fdec244d19b9615553d948c52b48978dac9ba5278d6cb709)
(br 59
(br 82
(k 5 9 0x4a95b092420eb6186b24358a98299b0101d532ab434da2ae4248b443354e4a50516b3b33512e9)
(k 7 11 0x19278b142b533011323ab44848ad4053274891156996883aa4486a65926d0829d266a65a23a4c9132d1132f1ab8669a264a66423a4d116e76bc474b2523151013a88d204755499a19af1424a9102e962a5c13355414b5848cd808abaada226447a3428866d351a817489929a74a04316421d499978997499b3515a6299aed7882667a929045d2528aba59289))
(k 7 12 0x16a893141953252ab6122533d252ad2530d608890874889ca04a94b84399b353b512c50a7409322250ead78833b1462cf48964833532529933d097629943c4812666a529922353d94a25d21d2812aca5334750654c824512f176a1da33f))))
(br 118
(br 100
(k 6 10 0xd12262b2107721c4d0509d13ad13147d22642434c51f44eb448aa068943d6c4365e24a894389d0ee4fa260a7f27a274918c8909742da1c60c1512a7)
(br 104
(k 6 9 0x4494a4e448ca582553f443448bc490ca44894b192a895232912956f5b2ae4e4da4a5229089720d6e415fb6f13a1253b335121dc9f8a84fa15827f)
(k 7 10 0x10d4647e87b2955b292725143590f295689d66a246295a2b6324649483b9ec978cb141450e1447b94ab52213e6b1742ca1c81a3253626b5043a46322534d89b141fd3a53b3512f11e2246521a490ca4fa27294c344a52301329390ca468854fca55a52448c050d2b4b24552114b94c4c1954ecd0ee4fc1512c1)))
(br 130
(k 7 9 0x98aa4c12a22266222582c90fd2627f5493164898aa4c1182c953ca43a4a9324c116e598c94d676d13f8ad11a66a24c90c93fb4643150c13a4a928a0ee8d3683351a899090ede183611124c9a22ad53353f8c14d44696636a954f01)
(k 7 10 0x12144c3fc5413a449fc4093e559de428982dd6d0ec51524bd825284794b5f0e34d648f12a4c9192d118252859a1ce964a9e52123246818ca52a93a453a460ee7b122b325289adb258a3c460a542532164b1448a4233499324fed10914866e948b7788f19dba62b1d))))
(k 5 7 0x4750513b01192ed0ef0b13e628d176d2c7693148cff03))))
(br 91
(br 129
(br 143
(k 7 12 0x12a1bd2210279255054e9ec9f056a454e4ea1c549324053a20ab9404f93a4ca153050952659a3548e99552f91526aba67a3e4d51aae91f26ab342b6abd053154c1632212254b394b54989325cc149ea62204d566be55a1da82ab4991aaa9689fc1e58a2d32f5c84eae60a2d4a92e4c57489531462be4e99e8b94044a8a922eb982a743e52a74b16321fc4abb5a297)
(br 151
(k 7 10 0x25c2792e356029d1925c858652b93452e3c44bb44c921bb43d8b94752ec515a244c9598789d2cd1da4eb244a662a92da9c828245924eacd319498a2cc5ca5e020cab9324d10c9488f12e4d14bda41e5e2689934d1e2649a2344ad5ccc5da7f)
(k 6 9 0x27a2e60a9d29c7897268bb4848a79e9d23f4ed152a782a7c1e29d59853cf466b163a2bf298293176898c14c525301919fc4b8cd20ab94e94e0b6e912a82a7412e9174b14324e94889d2da9d3f17)))
(br 75
(br 147
(br 79
(k 7 11 0x808fa3c9018288ba3a813c4d574aa4849e24c88d1e21c4670b67594a448ba528107111f48996529974b142d86a932e9414909170fb297489d1f60a53b088aba5212651711f4a9411e6421031d0ca3cbf452d35299f5d32909914480974fe7e89d90c169e093a5d3d1f8cae48288fc16021aa82ae5260ae8fa55dad1)
(k 7 12 0x2a429ae65229b0b4a5aa768992a4b93460b6f0809e274c2c4a9d3296a8404bab93460a474d51a25c9d2254e96aca41aae9549a24550b5cc169eb3252415294e9722e4d16a90b133011729d314628a6329a36723a8286293a991a475949016aacc9f2f09d8b8b942d01132415729d59a3c3a4b9a68a92e45c8cd68c745c9a2d50fd54919195722a49968c15671f))
(br 141
(k 7 11 0x1062e4d149a7c2e5014e8b93e58a18af94047eae42e49e66b45274f152688851f51d5c8329ea8cae4f14e89310ca7c144897268b56024758a464f107f24632b90953aa5282b45db2f20a315f29e8f90b92a60b013285c9da7c8ec3c8f94aa0a9f20a4c922b38c827d2a66bb41953e59c15a31f)
(k 7 11 0x35448a42b92d4549729d032903295cb148c86ac650d68bb41d2b59492f1fb4f4557204cc8652b94e805b3aa453f2913e27eb6812b64cae44fbe58b170c5848ed102c57c88116ad51f22427ea062ec57489d22e4a4f9414edb099572091628935c8fd6aa7c629aa548c5274ed5cacc5c98a4ec5e322e4d512a6a8b35cbb5a31f)))
(br 141
(k 7 10 0xa949d3c768a74062e1929d90864a760a9f0958a84ad7c3252b1d59894864a462a950b364cf64648e0a27ab3121255668abb4464ad90be4549f3058f880b544e8daed09d416032305cbb43b52927886c9489014152954ace5e7f)
(br 89
(k 7 11 0x1953ab92a43c4e9669295489490da28d152252655c9a2344a946c742553d3a62a47cc529b2912a74c563a5253b0ea28ca61621a9554b244e8344f13a4689d4870b454465414c52b2954b5411fa09448ad3d191953a2e465262950ca4c4d16aa34466829884180a755305)
(k 7 12 0x13b3d212ad10d76813d47cfa9d649b60b3113219464cf53a4a4f14055a0b585a0262a6485aa4ee4245491964919849453f230264a93253a415720ca916ad8c19486344f13b68f7b318c92b44359a990e97883a5aa94a0a43b7aa4ee3c4e92e4c91a248d9212948ba5aa274b9829453f15)))))
(br 83
(br 143
(br 86
(k 7 11 0xcb053b432b543049e73232808cd8287eb05da19a912a72126a4e4ed4d6be5b491a39fdf31b04f80982262a93060a244c17681bcb6a920a4c99a409fc21c7f329514d46d37a45f303031a2602225522066f0489967f2926a18e8eafc6c10b9f9bd22d51522bf093f881a1cf226a44ea2858db3f2d70337a05f224c7ca528ba0582a3)
(br 140
(br 129
(k 6 9 0x4a52a4a546a9252c109954982cd17a4f63a26b1b66be4294c92895754d53050bd326c2a98519fb5b26247d5c48d4e3a102a93268b17)
(k 7 11 0x4152915264b54829da6a9cc7e953829da15f66a45f23a46498305192ed3e4ff1b0ed28ad52d922908a2c14ed262f98d8a3c6c8ea0b27598ed19af913b4a552669d2d59f851e8b4b8ba5c4edda7c9454c65212937aa4c9264816a86aa8b5b0d59dcfc24c814b98264d2e2ea3))
(br 68
(k 7 13 0x1527f090c5d921fd52a30811bd5213d6a99af93f8812347ca0a9487f6a902a90fec95187c9fc7ca0a4a43f946818eaa4474fec981d443241fe26f91926a8978bba67e19a6aa0ae93263620aa91053e481548f966ba44e922c9406073511d355458b921129326427c92984cf41934590a12e99fc2c54992304e60fc574b82ec14829dacd20a27ddac10cd809d2d5098a74a23a5053e9056ab24ff27)
(br 158
(br 50
(k 6 9 0x8ea448ea0aa90cd389022a5225183890248aa428ec24c902c581be42cd1593848952f945546c91f2648c97683aca5051221d59af91273fb252ac1)
(k 7 10 0x8f6684aa8daa1cc8162be4254246a7030c581a044fd2ad57caa4152f91fa93ca4fa41447be43f68e3f45b52ca52ac1182549034b5221f25e9bc5e9533517a81294f2304992946287385af44c97aa909154b5462a4e7e96385a052ee90fa4a9024c5154e9156a9278d84eb1485a5546c9))
(k 6 10 0x152f93247c99276b048e87f28d921c449b35f2c50cd11740d46992a52e8a8a32f48197a2f546a9335f24a49121693a658301)))))
(br 81
(br 71
(k 6 10 0x11acd07912e8174af4145566527c99502c10751c67e13a4498c7127b1b399194f49aa26722323891a892321d5fac1a5895224f52362ac9)
(k 7 10 0x988a9264d52052f0112e4c92640b042faae4a4c52529eb049ec9182648c50996aba48c8f94a4e22f48d35662a912643532c113244871469314eb24be20424c54a05f21193e67a5665281609944a90e43438cf51921a7ca528c9952243529099608db3d40b249f3f))
(br 75
(k 7 11 0x389522058af9081909297eb043f5566a88c98262c847abf502e90c12a474cd4ea2a526123193a5214c842e427eaf4c12a47cb15024f12246490c2c48a4329608d511d488db3d0a590ca42425f40b15d212948994730be81099629215ed643ba32a52973580cbc2257a11a89669f212727f35466421ea817eaf42949aa664248b35d22944094a91094a7ae9408e952bf5828f)
(br 129
(k 7 10 0x29416c6d7488d22602cd18a528a5749f291132469024065e244810f92e8899a96d3ea909f2d89c9d2809b48ea464e16c8ea46321029f25252a3dfac11824e89498a912749e0b648ca65e18a8ca442253a4951931436ba52267182488894e96d3ec9)
(k 7 11 0x2668a2255628a993292114b9ea446d3f592c1079132656089e9d2869b4909fa9d2a4908917e8da18c714846d122fd9eb05933f09920a6529582484fd0959e9128ca44a293d9093d7e8dac164a3c06d46b35127c8529e4ab245d21227ea8a9f5484867f3d3d4a913f9ea45923a4cd304a90e9b08c1568a97aa2a132c10c17e952c99e93c2a67a80cbc669273f5824d471182fd64a3ce71b)))))
(br 81
(br 98
(k 7 10 0x652ac4b83a9952612e918c81f5329790ae42364240d1b918b90e290c6d26e913246a4617aa90fa99085a42bd3eae52f010a932838a5d72236652e88547e4627e6508e9c4cb1b0fab949be423485908771b52248cf938939244a590a8ac8512c9)
(br 73
(k 6 9 0x5149d43425e3ab90db0103cb05fa3888d14a60b2438a5e3b2923a54c54324db3f0c17e95225c68a344b982fd0e232aa63a808c12a62b1b)
(k 7 11 0x992348115246a941f5323e47e9b5025291b0307123274a055222b615c847d858247c9aa3f472c225e3e2e66b4f057b0c6c5c98252d2e02752325482bc0e6a1478eaa4688a3cc60615c80c0e9e485313467f358a854ba4748b9909a3151a264a16162a44bc641b92f03122243358a8a5355d33f8fa244494a48ca522a9aa46655c88926b15272a568842cfd3cae48ca3e859312350b8aa25929d)))
(br 75
(br 73
(k 6 9 0x12924ab91733f1523f5215c9213f5d21d2bd4288aae4d19a8175732112290ba58b1b1d2224652757a24438bf47ea755224447e3238c841e652464d18fbf490848995d23f5212eb15734b)
(k 7 10 0x204e92daa420506c10a52d8a541c0446868cd55229681cd60227e5488ca433f5ccd616216b90d52daa63e8917a296832168f93547e025b202fd548711b49494b80bf4466968f95b05f9fc2d1f9ac85721c45b26a52c842e51d8fbf5a29d1f240cfd74848dd321264915e8f91f28c9fa5d1fae95487c9c4259614d4a67d1f248885ab73547e427ea043a66aa282f4db359089d23e817ea0d72c5))
(k 7 11 0xc915ca91530108948b14649013c8d13267a82a42344c92ba747ea0a31642748b9488913f5529326a5486a902a98f8369fab92f42da942ac5b4891a16d12c10d611a4499444a04b6a98083a5025b1720e933ae59291628359fa6710533ae49a844cd4a589881296960ca3ccd49e2a4ad17a8912244a94b70108aa44fd5c8b63148933b253b03))))))))
(br 95
(br 118
(br 143
(br 104
(k 6 9 0x224a51255c94a2951a970b93694e2e52e28a9752adc5794e5053a274af0631ce52a74489527482abeb94b9494a53952c9c3552a48d3a2469d09d43a5d72fd)
(br 100
(k 6 8 0x24b291394493507d5c9c52e2e5f36108d8696d2dc4bc9d2a274a30c238a5d7341129255020fb3528294a0b270fab74e93512e4ec9c4eadd7331)
(br 92
(k 7 12 0x12312f413e47c901224f9438792527ca047c9c492c052f5f26215736a6cad2d42af3148e029d4389d1e43e4fe812627c9c52f35051988b57c8f90793f87938923087b3ca4c3311234e9293cc052efd25224a972968225ca580941415290db6b0bd36d4e63271f207f3086198a541fa613e8f238a952e0874a67e8ad0452c04a5aaa2c2611c451a08fd1447182cc53ab7)
(k 5 6 0x2d52f5f17a25d6b351394b6532716a262b59a8518ad5acd502f9))))
(br 147
(br 104
(k 6 7 0x15e5593153a544bae48e87f29d2e4741feab11448b9436469d10d36911416b6358aaa0a594354e2be9d2be66a5)
(k 7 11 0x4a59a4256a4457b5519a22d5a5e96b2316a2f4b54b83fb3445a4aad20298ad512f11551030d849e225aa0a944b96a3f47f4ec8e021b4fd125369fa9d2d55b12e274ab289e22f4ab369fca0941b5aa6136672d48b91cce62b9078a264a29aa714f259884ebc4998b912e36a54fe29a6d53cc61ac9))
(br 155
(k 7 10 0x2241f4fead3c4c91e24bc979fea21f3619aae4649723243fa5eb9a88ad324b99acc4788289133164897cc573250a588a2a4c64a44ebe12f98c4c0eab93fc56a229498c556ed109722a3c64a9b125989e2b75c88d1311b53a4badd9212eb906d4d898ce4c925eb93fa749c96e46a95a30d)
(k 6 10 0x2f4ad081539154eb442564ac9123454146ab314e8388d29d4bae429da21a3254c50d64a349883fcc5727882f6628912eb980cd403fcc4f14ec359210d2aa78a0b314553a7f5c9a2b7))))
(br 128
(br 139
(br 53
(br 82
(k 6 9 0x14e712a416d529f13a368cd2e4aa7e874cf45138a3caaaa2516da5566a938bd1464ed5e32891aa0523ccd44794f27388812ad5214594df4792b5fa9111e1b5468d)
(k 7 10 0x224f90fd48912bd1128d119448ad2a5f28122a7c8a2a62a949c5ec651311038a8c11eae9d2463217294a2caf5489d2a48d26636a45fa0b94e9133317a4e5aa6d2be4f2310e469020b540aa48d988469e4918a9093a45e902b93690f0b5236b674d2c23eb71916a5c89d6a8a95ed551335))
(br 83
(k 6 9 0x872253b1115256be425c7344af43695e4ba3412e8d12e9d548a0cc55a2521d26daaa5d7a8108c9ccaf0da974089d2bd121cd22a5)
(br 68
(k 7 11 0x444a517b3908f8cca454eaa12f4f4dcc445697352322351e2b288d564e49c631c42ba6c5a9524a4d52d64ee99e8544be2ba6c2bd5215d3693d5662554275725a97a8f084ad5aae99ad6c2945ed653535415d361cd534daa88d29a54d4d88aa443d55a6a229b9884d95c529cd1e0ea5e91ab50e6a52a46a8a95e8571dc7352d55d33312e0575198c735286aa52579185a95ca7aaf192526ad566b1f)
(br 78
(k 7 10 0x1ab2345436897549355cd6c24694d06b6454939459494b5666b5b10e8a94b33aa9641e454973411255c8e355ad8b9164459c4aa9729b99cc43988614a739981d4738ca95a21233a89b36af47ea95728f08b1726d918b74d62a135515faa91fab94b839a5c40a6c5ca3d4b1f)
(k 7 12 0xa9262810e9409314d51ea50a594925a0a7a9a9292522e64b411225a871529733d06d5ccd51e13723565271519194aacd04296521b57335748a90e2b52e4749525cd06635b0b9479d28a84a536bd98891136218e68f52ccc578915e8810fd4ba456a102f90e69754854af57225c9b0e2a6a3d4b1f)))))
(br 124
(k 6 10 0x2622053594d2c224ae2dcfe53cac4d6ae5bc8c5c89b5a93526a915683a902b512d3aaa4a511252af52e334283312529140ab4bd2954e19a2047f56cc56f1f)
(br 136
(k 7 12 0x14b4cc94a6695a9e98a9c98adc4d44e9fd0e4b8bd1d3511315ecd54e2b452a9c98a756f2f15a15a6b4883295a388f26890c5e887689653a2d45390e9d2f52e1e42f6624a4bdaa9c48f0714789acccaf408af2f4ab489ac48a9d4a4b498ab4aa90f9886791a742756a56a1c48d3199af51327)
(k 7 13 0x16f2704eade4e8fa5c25cb7879331d35b14143d226b19a8993a949a92e5b83a8fe978f9332243a8b52e4ad9497a559fc4f9ac4f435a94ad9489f5e9c40e24499c7faa87519c7f4789f2f4ab11cd69d93c8c46a6a4d49ac550e27444a34a8a6a7f4b86b1fc3589d13abd2acff239389729452a468aa756f2f))))
(br 83
(br 124
(br 143
(k 7 10 0x23252a6a89236c90c94d4fa3252e2dc4c69a949bd2a18c98cd512a929a19256d35253283e8ca6f26a5b9d2cd16e194dead296522dc1cd6e9a9b6369111d519254649aba5222331d0d6319f5520e6358da9122ea3047398d64648731abd5a81)
(k 6 10 0xae5bcac8c8a9928cd2a4bd74891204a519a146812455b351523a522b794874c644c4e98cca44487d548a6c4ce948c56a7370a9928a91569108ea8d52819e8ad2327ea942055248ade5317))
(br 139
(br 116
(k 6 8 0x46c4415c88c56364f53340aa4579294cd1522a6d48b24448399c66a8884ba8d02bd1124a50a3995e1026d3f52e1ac4a56e7e9cd22a5)
(k 7 12 0x232a517a2ab314084c53a5d2dc4495547d2e818c82be5325046ca6631988aa4296321d4892329d9888e9f49aa241f48d3f52ef50a5aac64528fa469254653b319482e91a44cc4a0a62f58a8891021b431a247d4ecc444c663ec90f512952c66aa08d214918ca94d619240aaa2950a9b10264a2252c64a90a394a344089139ade620e6b70891b497a8a327eb24318d639891215398ca963ed1))
(br 136
(k 7 12 0x15e43474aad223453aa51253e8d143c5ea1ea94641cc674ead6a9c9e62234a526ebd74a24988ad2f5191d35125c19b199983a4e6b748a9452a2698d4e6e2633314a8cd6c1d33f8ca1a98dac4cc9152d4e4e234a52aa2264a74d4443e632797ca42a7371292f5532f9286694a46cddd315)
(br 130
(k 7 14 0xe90b78f894c7e327483aba48cc568216f370b596e7ec7caccde329d4343796f299892f25c8978aa44b91211f449bc46add5225c9b8e61661a8552b443e94a2630d2627d4e88fb440ae754b9520633f9453b314a84ecc5193a44ec7d12c9)
(k 7 13 0x4657af10205131f23e204b794cc63253421e9d1f6632925e4b931449d41c47d98af5e2a92828c8a9244de5b9314a44ec7d1a25c2831f1e32fa896b4be4e8ca75022528d12948add270812463f1952b441132fa68a54c4892629d55855cc62a4942cf253ecc50d3f498c655324a234929f47198a1b2f49e521a254e629d2a64c5253453a11ad12049186d341c46349d1944835a749152ca63ec9)))))
(br 78
(br 143
(br 100
(k 7 10 0xff231463fca455d4d98c15271193f41f662634f8a528c5293d3622a3691c4f45c5c4548a98d1607d989441f6626d3fadc5b8fd131298b9359fe460fd91c3491ae4475237eb448a8b78ea0b313687f2bd1287172a090d12a44c650216c8e9fc1f56e6d9887e9b44a8fd3e9d5a297)
(k 7 11 0x23a91a1d170ad6aadc9194a5b92e47444c14b616f053f8144e29705b9fc38a5eae2ddfb052c225eae7ec5e32a9098cd57a10b194bca8a2a8ca63393f54a4545bc8c91af445c978c8b745e822de62a58e809730a154b410753f6463f54a25e6a294fd0fe529c41c4389feae7e9456f3182ae421e3a45c4ba331d40835c5c469fa9721e4613646abe55e33170751c4a923a8bc64b687a5d4ad1))
(br 138
(k 6 10 0x6890d649fd352a4324d1aba5cb71055c931649a24447f4b8b93256f0f08ccc5525c9236888c9ad0d4c592262c90468f33398aa43c93154b4623371a21ad920b7a0ae452b45eb17)
(br 153
(br 82
(k 6 11 0x26247848a3cd719119828a911f19888689faf50891c49b9888935838b451f198b95c48c435528cc141536d68a1a8cc466e444d14650d9399c14139a3d72b7)
(br 68
(k 7 9 0x444849e26488f88893993054442bc5e63131e264a4649e3a11a4d85ecc553370b6788b5aef4d2f4cf2788c941ab2341447a63119b905444545112f488a44cf2393951193612464086b1cd93314462f19)
(k 7 11 0x16f1d213170c982a2216e466225c88d13681445a25f8bcc48688b1fc49d16339373fc643fa4a49e1b115490510e33af5724c435c6449e2229b27988b73f4db0d6488c9ac8b91c4d95c4689b3a9566704daacce57a1da323)))
(br 82
(k 7 10 0x32488a24b9344f52227ec345cadc2c8fa478f5465119b8591a28f097ab9faf58bd6c59cb795aae11f192b6466af318b88ca1ac926238a72b9272abb448697b119b95c4666e4364e56c23eb6fd2b7573d62e6b)
(br 75
(k 6 10 0x43c5a9fa8b84466eaba96a92de1f31232939370718cc5eae2e56a2e5fb5b1026a97a1f50d649a221a98adc3490271548c92f4989a5727f)
(k 7 12 0xa896f2f28287a3227eabc66b717035c6468bd5318b8b719c338af55e2e93d6c5195c55e327e90d939ac5b9192a3099b8b911148c364e7f28c8c91902648a89fd0e4d5233244c64a4fc441aeb298c64192889fea24966a1ad318ca1c88911a69199191155cbd9895e6e0ce3fcc4988a9c45235acd62f464a46b71993826ca92b8d72505923eb62f49135c662e89))))))
(br 138
(br 63
(k 7 12 0xa92e4569355c8ab2e4ad97a1c2b5221d32f0af292ad522f4919d448a6a875c9a21a2a32a4ab64d5c3e522688f95485497351212749253a5f2919187485cb542271f43ab4e97ca466a14695234579569125a46a1aa96482ad6d98aa454b443351a3342aeda8d54ba623370f948874a1b4d21b2923e4244a8fb319bc1552b7)
(k 7 13 0x9ac7c1525ccd4c98fa5c344ae2a65e172c912e878fd5c099db6a7313460a7c83a632910e954b46462629b465923a4c91193a5f264a466a0a574a3468a6c928829f48d74892a34bd98aa6233705195d334d91154846b24668a31e5364c51aa50578d898aa2a54d415cfa46c466ea9748a5136c94d63f17))
(br 124
(k 7 13 0x16a5e95b23324a50cd519222956a9b2be3a54a4f646a912398a3b19151388b519aa9989233513955d4a6485c8e6a51572ba05525844f4af578cc5c5789aab4af4884d923355aa1c5a836ae4e2204c92d4fe26ab50da5eae5361748e8fa2ea055297)
(br 100
(k 5 8 0x1170a32448d8bc649895e529315cc1428c9115c65949aa244a325d731d)
(br 104
(k 5 8 0x11d4144091a3551d416a2a32bc48e0aa920a1228f2bd5f8ba4ea5)
(k 7 12 0x919029721c98c14d50e60e65725d03170a548d3645ea29aa4e29491a6d2717b358282b6633512da8a4e52c765226a2b5aa5857b170ad98c141c52e18c9a94a718bc7632b90b54663a828356331d416d62a30549ca8a33175288e97ab911d2f5729b1722f65240aa45e9ab1991c244d56a5489f2a57a17a66c654a2d4a56a9312bca31234d662b5262a907398a960ae9)))))))))
(br 135
(br 83
(br 100
(br 151
(k 7 12 0x1294544a5a262c4c9498a68cc44a52e609295991d98895d44304cb293e89d3c51511b2942d124fc46acc1529d059a8a3653316894d4c52b62c9445682475e222b1798bd47a9a262a0a25623aaca626b68aa4c549e530d)
(br 130
(k 4 8 0x1111272dd174a91744cc495a3e25662d12530d)
(br 137
(k 6 8 0x11547ca6ccc2a26fb3aaf2910d3c6623c5324d462cc5564c50d344c546653471fa559310a940b169af9)
(k 7 12 0xfa629eb1728a868c14c88c98a9d24556232ab8894d2adf22ce49e1a8c8d149d198fc7449ec218361446321376786d1e52444a0c941be3e92ca47a8b38c915252c1252b392d66164c41ce6262c648a982358e64bc962e95086d1d3246531132c5888951ea7512ac57c87a8c1929d4aca3a96a66165641bece8ca1a2263f1d09d236322331d4368f3194894c9519232c502fa365299cc62ea3))))
(br 124
(br 120
(k 6 8 0x15329153471022b68e20652c52262167a4758262931568429bd115e891264894a49aab30b10a489124cd1d9b19)
(br 85
(k 5 7 0x132c527a5353589a4426dea35a0a89b043162226d824042166fabc6522cd)
(br 60
(k 7 11 0x1fa8c8999ab04c51619e84c9f6023d51942d3d0a54492301669195e89923298a058b450992f6329893d27ac13144c62ead28e82932cdb09315b4b72633542c98b169a88cdc2dd478c844d1e024068a15a5ea8d050b7a6b35171fa5e95a9e94d66d1e6226b4d0fa56a3262d1e2729)
(k 6 9 0x42ca93043e8f51f5820faa92657a4a47528a99628a294d9b9d48cc5c3790252ca52a5152928a9b8a93165347898a93060a97))))
(br 136
(br 128
(k 7 10 0x2b4a91fa94b0456cc44e95a2b4d11a29d2a51a2629d04e9fd12ab2e846aa4c1274ad3ccbc30532264bd4b94d4545493a94cc51aa312211955a448f2329d2528ca94f20b28caad293444c4b34eaa51acd)
(br 140
(k 6 9 0xad2f498a742f6b22b663290c58b95611a4ed6652950bd3152e17a46ca6624a582a30912f499bc84d8b3594c53a8598a0fe3da64529e4598d198a3652cd)
(k 7 11 0x2ac335570b10b55933152b298ca425d3225d52344992a4c124e8915a688c1264bd44cbe66132c545c549332f8a94d1664ba644cd14a7899224c1b3aacc18cd13359b9889264449becf3785885d9d3111a5ed647883e8ae993c8992a4d146b365325)))
(br 130
(k 6 10 0x10d0a598a1b29152449295684f65ea986bc4a48ab98931ac859159859e48908fa6329b58f14365ea9378236624bd66a95b84ba648921625cab97ca54ad1)
(br 139
(k 7 10 0x3cbd44c90b4564a11b1d98a52d118a4b8206e7295866256440a5d31252a5688aca63292ac1e50252a3d83190992054614a910c662cbc48b35562a45d22a98a8c928a9a6a52cd4689a96e8d0a7cd62a564b7a6a642b4c5a6a628105693cfd535564e95526b3194a94f301)
(br 133
(k 7 12 0xcd4549708d94932b313d335325eab2474992f51e10acd5591d06f8e8651e6b32523a336b31994b043a9154747aa2aaccdd3225a9929492a3359475563343356652a3652d114d46932534a6a9499a28a5132c12d22669a529832f14acd5592714a314ad304a53ccbcaca8c469126088d2254acd94c041533d7a8bd1833525693844d34c197ca6022f4265826b17a60a8c59b3632f1)
(k 7 11 0x4343796e97881a3ca416159e3f472de528d2ac28c408de950c1a568f19949291131955b04464ea465154c86f26428a04a59484e9527526492919435259f8912a6632946846cbc3f6268cd1d56d123244e521aca34c9195e88ca04890fa9960898ca52f2aeb090da6d1c3a93297892a62d14665220432a667a6b08999a5e1a3314368ea3548890c126561a3c659af1)))))))
(br 91
(br 98
(k 6 9 0x474f112eb911798b24809e26493d7c9e42d6224ac59d8531445196491929b311023ccf5f295094c46027c929233113e5e2cd)
(br 78
(k 7 12 0x46447566a587f2359a1fc6aa5d2a1e49512a66c6622a91524c87d4c46aacc8f0569ec972391f2f3c9292a44c4f65987b4d8d547a3e7966c048092a2628523e59a6325294f22c31f0798fcc60ab920286a621671924659c05313c8262ad949ec444d28c8f22346994acd9a2e60af11724c5053e90d20b1f0573a85131a6622e9b8a81e6c3058fcc52ac9)
(k 7 12 0x1eac9064a5d2a66c64f111ed10b9478a911e9911e79978d52a4a566c0423e47a64da1eaf123ea90fac913282ae52e2b28f11ef547df20a99e9e4548755c84764a8cca59295152235a278b3468c15662b2790a9265a30507d548d12b52223d32cd1322632943552265054a5a24c5374359226498c1572958a84ca3c3ccbc3c52246b36027f)))
(br 75
(br 133
(br 130
(k 4 5 0x32444b04919f260a82b9)
(br 74
(k 6 10 0xeb25102648756084fd02609931d8fca44b5eaf923a2e4a9304d5103259e93721464c94d513b610eac1acc644bd3794844d9d4f2a5564a63311)
(br 81
(k 7 11 0x3c4bd0f1354fa993248f855c04f13eaa43e93225a8ea64e227a5ec645eab28eca502465e22576753d5780ae44063e3d4f116a5ec047a896c1478f5256a3aae2a499a7c04fa751726088d474b240480c5cfa28b01474c98fa244887d22519889572574553e0228b1917a64bd5e2c5)
(k 7 12 0x62913113c4969e2f518a2243168aa92e49a18a9909d388fa32aa44d4feb9226aa1f54a2648926ab947c04226227892d3c5ea224c528a9d182529736d4b4478d55998b4d80892941495722cd1f60c64305ea4498af9037accc58cbc42e51e2e4a53e899132d559c067a79))))
(br 143
(br 130
(k 6 9 0x344b924649ca926a91ad6fd26e624c5929d06ad45f26084eb245cc8c609525cdae6248c6ab25a289)
(k 7 13 0x10d202404a325652d51721825cd7ca93165251d5f688d12628c8234a9466d74732652890949c592c55184f632511821aaa9689d446854b44c13a8c1344de2e502528abb142af61629c593294ac746a8995c8a326b138084cad4bd02563a7194aa44c97a26a8ea66c2b912ad54485aa04994dc5e87ea3a71549322d43caa503290ba389294097a26b014cae58af9))
(br 63
(k 7 12 0x545524121b0507554a54355e25647ecc545549925c9e478a5225225e8198ae4989251561c6533197b263a0797acf48ea529aa8f137c894a544c952a388b14355722e4a94145ca547ad04917c90d28c98cbd05648c92a6224151168c54549722ccb96a9478992b29eabc8c96a629487191d1d462c6ab264bd0bd344d23c9124c9355cb565f01)
(br 163
(k 7 12 0x464648c9345114d931445528c8a9324b90fd44459b56329516154931586a2586331394a742cc3e51154a2428b4b549720aea9888b36aa74f21529b225464c45eca6270119278a2280898c650113d54be4f23e51d4448ec3498a9f01518c923a7ca23194a9291292ad925ccc498be626c5)
(k 6 10 0x3f4494fa59d574dd4b98aa412a44cc44a4f9b0a4a276227d54c547ca2e2634b8885c952296a94e9e5139ac044c63a10264cc53705d548fa28e03357c93719254a5622c5)))))
(br 87
(br 139
(k 6 8 0x304d11f264bd447c644691985a242a632112a9465a264a74102b57c819d2944922a364b141533db3a9e264f95a84c93542d12b50ce3d66685a35462a48f12944a359b01)
(br 147
(k 6 12 0x44aa4c112966c0431489548629aa2254a6b3360248c47a9488a0a8968835c048960aac1326b8088940582b519a206268098a19b0185bc489898a260ac9)
(br 155
(k 7 10 0xf91114c911549116899232454ac2f944513150d1949598ca0a0c9a895325252a3c66229d152112a36488ca2a94d1d111934d7cb1488a32444c9929191a260993252b89e99b19a291111325112294c1478953356719ac8d13c4c922aa6be5eb0b)
(k 7 11 0x8ec2c64c547c992c527a4459b190a52049926a895199b01252629113e45199b2980d9c4a582225931f182688b0cc59278868b5462b2652325f3130549d4ca2a556469921e264a74c525264c3424556244c12255946c05461820fa9d54aac4498a7a92d4a6028d668c1345013c462b2431592f911a7c8d16a8c51129d64ca62667))))
(br 155
(k 7 13 0x10529af91722a4b9245f2415924be224d51920ac114a48be4359194898298b2454c4513151318b919263055c84560b314348bc659213559ca5e2153331531514a9886759c66229d044c464a1f25297a675144d5832514fc1a8c19d664d512cd0cd7c9820f246b051e2e46699d67598c8f108fa6ac2f97ac2c45e329492978898c5d920338ae89a5a8d2f13254a32cd8889e99b611934d445f2c5)
(br 139
(k 7 10 0x11111262b24f511e295314e8c962c64668d6173312f89d13a7d172239aca38be2a53a5ccc4f30113a7a92524b19859113e5191194c546c9628a5a8c2a4fa40b342247d3153166a349389b9e88911e9d1525c94a6b9a85ccd6622e48f152529f45c94a2e4c1478a93ecd42e66b312b9e6034f)
(br 147
(k 6 10 0x3cc04c510d465014884ebc4c9404feb33049891d446324050589a3c8ca163251162866c8e034f0b32950b3c8c1829931f)
(br 163
(br 51
(k 7 9 0x566523e66301064ca61a5647c9133180a8c42cfd3d5013ccf43151e789ea8692d1f33128a316632980b34789927c99a225314f488b36322b31142d3d262cd80d3c8aa6a14d78b16620b9789929d1727c8ab4c592c58e85494a568892448d6ac042b5f253592c51e23c5aa64a765313)
(k 6 10 0x4553127a66b148a92d3551e2766262c644c4f248d7926a8f315315192d4c59b010bd98878993318e86ac047c992c51e2585929d94c4c80919405aa11329202d57c92913b3108994c4d931f))
(k 5 8 0x3251914a64c4c929ea227298ca6315192227297cb147ca470127a1f335405194969f0b)))))))))
(br 91
(br 143
(br 130
(br 104
(k 5 8 0xaf26e378994b9fc516920715295b45948793244bae662ed13223552a7)
(br 152
(k 6 8 0x7f56a8a9482e9fa974eaa42c2511f53ac91da4e8ed275922147d12a3ebb48cac23f8517ea752eb9)
(k 7 12 0x991d207f4ea5612a91da2a4fe4e84a8fa32a4e7f4bae4464e92b552648ad0de4b9f20fe6aa56324555aa9152e922a5143e82e96d2a7f4bae6826116a29c59a755a13b3d166ad08ea5cfe538a2aae974ec65520fe9d13a174b4d84fe975c91903aa54b93b52f616489ec2454a9df216a2da5c2e4d505da2aa52e7f29dd271)))
(br 100
(br 116
(k 5 7 0x354814da5c4b93e1f5324ad193452a7f04dc8e8a23225d36812e662c51f2a7)
(k 7 11 0x13a314ed276c295a5c5384ad2f2962931769bc859da25c94d7e3a7ca46474ca1da7ca3a2829895e529721b23959fc23a9776b442e52e5794e2627d12e98ae53a2e4c51db311dad13c8a727e9d18a4c53a8b1312b9a21d437ca5176288ea53314ea5d2b4b04ea5494a9ac54b8254fed523a655981f6829d9888489794b14b927225e52516830d253319584bbb45492a4c8d54b9fc48a9da32f))
(br 90
(k 6 11 0xf29d3b4e21326aa746abb55a2658a2651d12eed4ac244ba4701098b14ed4abe48c8ea2129914a2a52e75a0843656974b52312e9b8089912348a63293e58ae9)
(k 7 12 0x334d119a5498a3fba4549a21414a4ca4a8a09fdaaa923ad166862c5cd574c64849315c81c63280aa476a027cb148ba526a9dab91dad13c83f9194eae50e3b4d518af92324a4f9232d53f8a0a2e4c6528ec653aa9129959174a67a314a0a62ed968f94746aca462c5e32b912976b452a42cd13544c9f2689722a5aa7f26a466527cb15d297))))
(br 151
(br 100
(br 122
(k 5 9 0x971b4b34a8971d323455320fa4aa5ceb0b29c22d3e2166d1fcb54b932c5)
(br 104
(k 5 7 0x4dd661324acde2a7f10d1fd2e4abb43f88690d379b43facd22a7)
(br 149
(k 6 10 0xed31457899274e6434434da5f1cd2f0b084a5e1a988a2c36163a62a02e94d7297275da12f2912e4a93a512658a7f0fe4e86d2cd22a7)
(k 7 10 0x45d8a4554f31262598b3538b385891768975343f8f3316288a9fc2cd22ed2748a84a6c29159a9cca22a7f29c4a8b348bb45a88b48b14ef250ea48d0b4a53a166917698a26529454246167512a25522ed0ba48a9cc53b84b9d43aa5242d2948a9c4fcca9d07f25c774ab1421d1a25d2a4e84b9675f0652ed3432a1c1c473598b33b8cb2948bb6c30d))))
(br 120
(k 7 14 0x9186bb486c743b4c592899a74c542c5c922ed86cfc1fc54d253d748b920aa92b4565333d13275868d52644f9524c9d602404282a68f5a4ab27f23e165250999c353a62c8c808b5344b97688f1530d075548752123a91f3d5aba423d322065254bd4829dab9858ed444235d32962a5c2a54e29e0a2d4c52e4d11092e5291e6de1e60228ab5db31)
(br 90
(k 7 10 0x274ed314479311aaad3d50d4e8957689962c2454969528972b4a998884a1ca921a9991c04919054a4d511e994b89712e47d04ea0e232899479aa9710d47a941d61a6ac8e02217292469911a4cc458ae9)
(k 7 10 0x3442a4d53f98ae91225798a23d3a3149d2b48da1aa915a993fc042e4fe1fe022658a2e4c54446a932354ea62ba4438ea435330185876c04809730b0e9549015c9153b499689fc1960274b165a970a7549315c88f4348a9fc2949794972ed10d54a9da225c22a996888aa5d720fb3d434d1455527f29dd305))))
(br 139
(br 98
(k 7 11 0x1011194dd2257ba480885a3e320f3194a8914dc489328f0da4f52d465227ea049a9f24cae5d2972027c8f94652a25caf2b29887946a227c8ac90d328f74ad41229f13f194a84fcdc4b86d3f48b23298a453e57a04495314f9164bae5d2c9)
(k 6 11 0x4649b93f4bba43351a8c891ba56b0104fa55922d5ea17caf12e470972f93e578af0bf3f99cc4488975ca3e3223447c6443ad6029d2627491e23ce9829194c4e926274a7d92a7))
(br 130
(k 6 9 0x25de24dda23c4eb0d13e25cfee92625984bae51e32423e66f186a7423c649d29f9ba9c4b99225da2ed)
(br 116
(k 7 11 0xfe62c8c4b9235a866bc4c95388d0959b495648f14092d3c495cdd2346d341fe46234969f52e9962c447894a2d43f87f64acca59b8c91926289f3acdca6a1a265299ebc52e12e7527c5a92e8f2522a486a64ee2a47896a999e9fe470b)
(k 7 12 0xd12e45c9d425d6b0112eed0c93e8c94fd72132b547a74a7094aa4b93452e5a876a172504bca6c24a6630d64864ca4a70998ea22c58c8628d176a16970c54ca12b510d8594e21676c9495ac30d3fb26ce951238098a76a161da85c2426e47015a90b12e5c95aed17247a74a70b36a9da7978cf4689291670109988b1632434c51293b66e7b4c4275aa4651a13ad51a28d94acc356022331162c8de2cd))))))
(br 87
(br 139
(br 100
(k 7 12 0x11f1f42a27374874c648d8f8f5119496aa8fa8d05094a36bae985a24245528c8f523f193a51a0f53ea64518da89244449ea8ca6274a366e1d27e9cd2ea715247d123f48992851922898c8632a4fd68a749888acdcab3d4d60c62448935a7c7ca2c44aac4e90255a5e262343293a445568913a915188d24529122810a344aadd2c5)
(br 90
(k 7 10 0x4ddd335135206c2295d319091448897c83ac651f609d30b0f54648ca46129d14624481438871238f91e994e839a1c8ca16a3449190ad8cd2c939597ec8cd611b4b74c04223094884b92a817c8f922255a35d2c5)
(br 85
(k 7 10 0x3446094168bd4528c147c64245524648cb04d112241582688d152ba6168908ccccfd5490b07b99aa4fd465a29d0a97e8cd468cd2167eb442744ea649135aa6821ac46a3e33010fd7486d4648891a44546e94489d224972544293a449194accc74a0288bf552c5)
(k 7 11 0x889833744ba47498223e629d289294c1a591f314335121dc7b62ba447d12c19bc648f854c653a62959274d528c536526ab360323216628c53688929cd52328888ca05d2c54887ab050112960952a720a68a74549f274b15fa97))))
(br 147
(br 90
(k 7 13 0x2332942c444714e9258583f92343a750b31489a1aed48c248ca1622711628425230d2128976bc442d0d9789d314ed8987d2260ac920a4961647cad15a2cc35dac12522665e4a49991899304892473d558ed4462622444a52aca3444a04993544c92344c44425222b5824251f44bb50f01122808c144492c2d122528d08da6c458ae9)
(br 100
(k 7 10 0x11d4a444a1aed26676a1610e53994628c5b99dc3f8a743b461b2f0448f69d156c58884ea9a86ccc3469a91948989f4c534492a25db1313a8c853a644c4fa9d868a76891f23f190ff3144c1415c92c2d124144ca0b0b11a224fb295383c51b4d12246ca58ae9)
(br 85
(k 7 10 0x25499a2488a462447f94b444aa0a66911222d1112c1928f130452b461b0b1124344cc9192a258222466a265968bb44c89d244fd6886b548369227e9ad4a112489ac46a1d82294c166c043f9122331d2262759a4ac4552c5)
(br 75
(k 6 7 0xe924676a0ad121622253538c1345da53494c449508d88ba58a911824a5135491112b298c9d234494b044eaa60afd)
(k 7 9 0x893043b61a80c8c548a920a9d5990521662c446698aed44866a7497a0aa9919fc42c89bb66e475115988791a44182cd8ea22112cd1fc89888b15d291788f123298aa4e9112435dac182874c2c3a58a3a6171119aed08978899c45522a4a574876ccd83059b862ab4f130462c6466c06468d)))))
(br 75
(k 7 11 0x86b24c51d2254e914e44c155244c870a7389130518ae96491968d14769023b4ca3151e1d5aa9119274a023a5019a91d4b49d4063215c609bc7ca02609d273859013e4c90517cba58ab5076b44f94a87c9a2c989864b15d2324a9252c13460afd)
(br 100
(k 7 10 0x9d2244b48ea5b2944a8c44ba43e8ca3a6326888918b131a21f498a26c30510544ba4af370d1768fd4e8b520a8c9452331d246526514681105a891a8ca7512871d2a2a0a2168ca461a948a923a94b1482c669607f9aa168934474c666ea7)
(k 7 11 0x3552a52b44c12a41153fa55a26082cc514a9fd52304a944cdc255a2609521b47f28aa944a9c368c574982334d51aae923276876cdd2944b050e1d28e8a982c654e8d13222494a55f2112a3255822249974848be476b04225f260852a25d2579b89146491856bb56648d32216ed44c0441512e90ed4652a569323a43586b6aab5222451942d12f90f98093523b1942d122b48976b050eb5)))))
(br 83
(br 139
(br 100
(br 143
(k 5 7 0x23b193f460a047e915629a28ca75371fa1b468bf53a22674bf50297)
(k 7 11 0x52c629254c53aab1253a6162744e5fa8162a5c0c57ec96963144ecc546119a8a7626112c115640a5dd2304912749498b4b1254653a0a57eba522ab262205d22058a9727cfc4c65223aa94550b928a925c54cc5ea4cc6d0ab27a442453236a5dd228c3ba5d8b2f262628fa0db310dae9608c523a3e91262c949898b190c540956e948898b1498913254653a9f))
(br 85
(br 96
(k 6 10 0x13f26274a7c82a4a80c9c9895a929ea8085e94a5b2453374cd47aa020ce9f24a99d0452c15d30b262748bd33531266e99f84495b31122e94f93323a66a451f190d13d452c651e2448c88f9ea95d2fd)
(k 7 11 0x11e890817eba413f40bf5d24cb1422b01464c54ca745051a5ea6a8885b13733529193a409e5b74d049289d8cc4532cd13252892a628d27f0b3f4989319fc6452a62296324f4e82788d479b4fd4bb4444df214a7cc0452ba423d4b19668810e98ca944091952a3da291))
(k 7 11 0x13a5b11e23d3f94a6f3115216ccd4e91f23d46890d14ea948c9d24788f47ce923f19a588c9d24799e6e46447b44e946c1422699628fd4c5253d582152f527b1f7c87ea0493a64a56885e9744887560cd45e98b1104daf4da47d297e8fd62a05d223d1f0fd47ba449c9927ae952b460a265313a45155340b14988997489d1297ea058b3f12a748ba4f5053a66a5285f40c7c629fa30440af4c551a3e3297)))
(br 100
(br 75
(k 7 11 0x216990da8910b449d4829f4254f63c8fd3a9053a4fd3eca44e5414a5059587512a74ca5054da32415a30d0f9628a33a83e98b1d4c8c523a48946511fa26d8aed94a043e8c542cda28268cbcfe7e82ecc60a9d)
(k 7 13 0x2348912a4489b3eb04288e9968fa32a44a91a298a828c93182a74a08a9688871f5823b51d48c347e90d3f4da2a2f942d2923a7ca531321b2f232e94892f25295415522448d12260c35466f07d0fa6518281489461b47b1fa7d4e84aca4a3548c527231652fd768c112a3eaa4466629d82d2c769f242531224d1979d2344b09329d828688d136931449830525a36be54737))
(br 130
(k 7 11 0x25c569352946f6692ef90de1852ee921a25c234b6234751752f319a8f9464e91d30d15b295047e8e73137aa44de6a1fb317694a2164d96c7c9d26d28cfd0b67e946a9379353b44da944ca8c2963629652fd4bb042b47eb044a90a4bad67eaa4de525297688d25d4ad1)
(k 7 10 0x97c04949273f5a31d1125e90b3f5823f5a2ed1525e9293052a9e8a91367eaf5d2f91350de52ca59a0bd10299549833d18a5e8bd54ba52e0decd081a592937aa4344c13a8d130437902a951a5e3a474bd17a949fb3d152629315eba5f319))))
(br 98
(br 100
(k 6 10 0x1ac4bc4c26e7742a8c1446d9892e3e83bcc50a25c4d622a34488ca7485a5d02ab0899d26d0e940bf52e23a98a25463a47aa26749c47ea05314591912335c9498c4c7eba522b9)
(k 7 10 0x51c04489131909191ba40cae94491f0fd32ba4205d32d102204ef195489e97a47dfae91d21f57a3a5032d0fd40c6572972323a451ae47c8bd968858caa6622360226ea79dc9d25ca912e25a46ba51951a26222747c8e93b8cea90e985a5d02ab))
(br 78
(k 7 12 0x3f411359336028d08ac96222622a6467d22602ab23e98a2247c9992f315cc14559722b4a92e499a622ac8d3591e8f946460ce51a34ab4488d5288faa42e63efd4bc643f63e2e489928549f4b926e8291a899884492a82c7c5c94a449ae32c9)
(br 128
(k 7 11 0x1f42e5527eba444c7c2248f11ec1ac86b25289668bd1948f17a549468917a549ac52b55d28d0d6354cd8f8c14791f4bc649e91e74a6228c9723c9acc4e9a7a3212254cf54f1467d11b3111a7eba6463a4a3465120b9409124c89946a8ca08f98ca448a94b53df244aa4d6ab)
(k 7 11 0x5c9832509bbe4c155bd44951f2e87ab050252897304a59b8b92b2c12960ae9156528ab608e94bc643051a82992304c97a8c92ac9b146669828d07d235561f60aa9748c13e4c9192f504096d525192247c645e86315d824dc971825eaae323060a2ad92e985848d7331262c115248d828d065204d55186d11996a3aa35cb242357a2f494994d51d251a055215c5f0bf0b5ca5e3e89))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [101, 97] [103, 115, 121] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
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
