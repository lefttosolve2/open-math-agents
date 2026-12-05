import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2`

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

def rootR116 : Nat := 0x8100080000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000002ff200000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 116 ∨ x.val ∈ ([103, 123] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 ≤ x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([105, 117] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 125
(br 102
(br 139
(br 89
(br 99
(k 7 12 0x8eab2441fa341d48d26a812b84890a7526a810858d96e8d2fa6c1d4813245d2b891a34be274a12acce53d6e8b0ad889da26a80a0475326822441a48548c45861d4692de3a2fe3f2dd1a7f25a7a85b9a63a0be8512a48bd4af4683892b3108d7aa45da2c65f2c73f27a92d2c5696326a7a9e5234f889ec245da1e4ea4d5022228eadc7a92b193489ca32691ea88ab59221464bd51a8f)
(br 120
(k 6 10 0x1933108124cb78794a24623251232d014a64d3d2b39859310fe48cb42550b39778bd2949cc94a38699ca56331d079284898e840a5440a84142c344a94ce5447aa25921928911a52b152335)
(br 141
(k 7 11 0xed4444f6029b222c5152468c9319112f43abb5375113d8085e94142a3c9b24e3aef04d96cc62b498b249335192143254b5da142968c9a4926ef8e93d4c5511361dd86b19638ed252d9a896a6c96b153588a44444e6234a5578a527b113b476a83254d87762c3c5560224cc9a48ed3267a14b01474c9a0864d04648bd2bec75123ab1d266afd)
(br 92
(k 6 9 0x12d2c7254753122298a5a4e462a5b4110b318ed3c2447fa891d1fe172b12f8883fc3c91928a8bb65af521e4052d5e89ca628d2a250a632f769414be220ff572972f17a8f2de3a9b)
(br 169
(k 7 10 0x7322c911163d5224984abf50a670fd429dc76a3a2325b1ea8ec3e8208d2c96e6247477bb5229d25a80949404324ed48cc62a4f480cbdfa8117a7a8ad294b61019e9ea8c97ca89de8c9ceae52476cb45bbd5222324063b2f1264754942ce5fa8f)
(k 7 10 0x142672da8c8712056e77881504308e250c76d25b08147563a082f8e68d296630f131768951a4a4dc63a912322c677878649da143198e99c4d95d223d45253d4e54133a15fa2c70f14940bf496935889421fa81286924e4a189840a6ca1809fc89a021ea59136952227acd4ae55e3a47488bd49caa335a4a46faab))))))
(br 97
(br 86
(k 6 9 0x9309326e020fd3babc9b4ac6c7e98a44e6a26afd2452aab07a9b49116c204b67a9fd36d50d240932132fd1fd561ea9540536c7)
(k 7 12 0x3553663c04911fa8a8913f44aa4c474da488bd7ea6e362858e1225e9429b6aaa43c4ee2f57e1dd2a404915089517af14985ec744097b0107f80b544a871254ea1b4fd80c6d36a51fa7898e29495314fd18af131e02af1325f91b4d891508fd0a19a9fb391fb0117e9140848a1480a858e0a6731dc3d4ea26e02fd0f6c72324da452aab))
(br 73
(br 120
(k 6 10 0x26d6e5c97a752442e4ce48c942dcea489933512d3a9225459212b194953187bd42dd7e5c8b72e5de1de4dd55195e85ebbcb70eb1915e26d6e712745bb252b1d)
(br 92
(k 6 13 0x1250fd409933908d3d4fe7e9151ea7f3a87691aa91153d6867ea0488af61e488f50d2122a146c55934915a22a8164abc4bd2249515879fa9907f4a97a52ca0ded521524a9fc91778712033b4e5fb1d)
(br 141
(k 6 9 0xab294529da5047eaa63ac10ea1c61e295253f602284c11527ec063abd2223be3aad14a2951a4451d9a8ad7e8bd23aad77b246495aaf)
(k 7 11 0x16d24a4ac64ef10226ca15e96c2dd2a5685e92b1d4dc3c56a4426d522925064afd4090f282fd4a91d3d4fd08a8e9930121e205fa9544efaab0a9478a54a94b5b91911f011423f51f1d5e8c12f47a85fa58a56097a9514abf3a840afd224545bafc5596e950bd2d8a52dcda295fa8f648a51dec915277c755b53))))
(br 85
(br 137
(k 6 9 0x2169aa047a87a91c9b3995242d3540a44192af216722066afd12a568a12b45ba6ec614cad26ce6c7)
(k 7 11 0x255390bf2e51d5490f1ea914a8ad2558f31102639725f857a6cf51dd2b2508d2457e568c9244fd08ec74acd431e9e40454afc3f50254ae4204ed324a63ba54e7530d24d4fd42863a3463b5448a85360c79289131e6a505fa851aa4098ea1b18c718e7ed04639fa690c7508c71fa8142a342452a5498ed59d8c924462941969fa811227ea55eb23))
(br 77
(br 137
(k 5 7 0x24498a4a9685ea3cb78eae4a085eade3a2dd1ac707f429425b97a2a450ab45eadd8ed5)
(br 145
(k 6 8 0xa51323f502b912a1cd02ad14a2557a12a8caf4f53ad0431d6e202b942891508751fb015ea34409225690a103012b5421d4ab925b1c057a09548adc4aab5ead5)
(k 7 11 0x5245263b390bda08b2204444f640af4a5808b948c942ea227690223d1b52cc43a9223bd5b352624c4e626481294bd1724055e5e9cde20f55c97a736a876a22488af26abd7e9ec608a15c98e36264811ea5e9d47685f5e8af3c9ec7a97a50b545097a57a358f43)))
(k 6 9 0xa92845f0bd548c9579cc122a911b64a857e5b829a74889925ea858e1727898f013255f430a18aa722a4e62e4d51226aafc5bb1e7723))))))
(br 119
(br 142
(br 80
(br 141
(k 6 9 0x1494dc8c5d98c2fc488dabb2f891438ad2ed36930634d85f19d2626cf6244c743acc4e6a6a482cdda49cb449ce69f13)
(k 7 11 0x12b4dd768314ab330c4187f598d51765f17e5cced26618fc20c438b9a7a4e5624e7624c43accc39189aa4e26670c3788934d430de2a58492d126599874580cbc2b5266196612644ddab34e8c34cc99accbd7893330cbd6a9ec0870df3b63a0c935697208728b3b33a4d7a12a369369314549c4d768f))
(br 94
(k 7 11 0xd59983991ea50ea9ba28bb2a44487952acc249529b8d84a972931123aa6c49acca2254b3172a2a369b30d044e849afc8f5289911eaaae53648d3714a4a8f24e90b3359bc40e695215724bc955984dce75708f2cc9b36c6d4a25b2330c234657ea4d5301)
(br 73
(br 84
(k 6 9 0x46dfa354964cc599727f3f4eb3114a329aa2e4d546cce2e47ec6ceb4115a479723f637012366a9153557291)
(k 7 11 0x39a541cc6d8dafc3c537ab86d0da22a6c958d826e36912553abb04f6a8f14c8bf1229b4e864a7499bc52ab7048a6c8ba487889132a7446933ab891a4a6c8a1763fa6d2ab90a0a54918d83fa948ca551e2668da944da55e22341fd36955c84a9c4f1069a4a453ab3065a2a7a3566a194d5368732e46512b2d2362546d11e85a2b2602ad))
(k 7 12 0xb22cc91add229b172789229d2b42b4b29913a568b09e29d598489e280adc809e2b34a8a518ead0832756e20d4a8b9d9a46494a2269b30d5226469106619bca510661c055a770bb14991a6d7230c4dafd4a14a64c055a0f2750ed4da34a0a62489538093a3251e0ff3578a94254a2254d32d5256685))))
(br 133
(k 6 8 0x50417ea52de4b3b1358c8a514540aecd592824586d50b63f883ab9ab358aa844d464d163209b25cb7a2aee4abd)
(br 118
(k 7 10 0x19250576932f49889da44294a146e82bb92c4c548992a53129e98a0491a6a91968a292323498830c3b0854a6ec3a3a6a9108f349862a65730e6abb50c542765699864ace362a5310955b95251d3559a465a31c8993a2ee36639c57a13589aec9d141227355dc6d4319)
(k 7 10 0x9317a1925eacc489fa9326e0211a5eb1c20d124db542b5064d939325265ebf62651430c9ba29459589364af6322053510248b54528ad9a856c4d456aa4c408bf2b4c39a8ad116bf2923fa8a9b106c36aa862b23))))
(br 99
(br 136
(br 154
(br 97
(k 6 8 0x54a6c51cf248976355069510e418559365d4889920483871a1a0c206869b5da8446d2a1223ccb421d42a99b8489749920626ad)
(k 7 10 0x89a5489a845091b44d2ac926653e26ad1665584caad0610655a5489a8576156950632ae36a164d045989555899418b32c6ab48858d564651b59a5592152b30799987959a5499879a1a0d5a7b0c54f40ea79a7a5454c966616e3155a832cc4c92d2a4ea9b29e53e762868eab89c740e2955595211341aad4244c2dcc2408f250a0d5ad5))
(br 159
(k 7 10 0x2ed86a1116558a10f661a55660c33564751569fc928d599a460a647c8ea220c21c7b56b5448d5ac3a1a6c92892ccc92accf6494952b5860774aaac56a6daaa904195d365483da0d5a244ad15a835984c95240d04999ec4a9a556c51664cd250955d99323a08559522555b333d8a12b491a558719)
(br 164
(k 7 11 0x2bcb920ea10ce809866aa867f09d5981e5aa9d478a1a27311073b20f234cd2ab70ea328750f27b30e862542f4ea4292b23808ab2ec2756e811764cd2a7915691285aa9b16e57848995660d29526556c50ea45432c94f6156916a850a45862ac4891e652844a89b6a9e63aa9)
(k 7 11 0x12a2329561c6d130d54e87b30d2a356bf4314344d3613b136a8a79671b50ca7c4d2b2d28651e2725136618969e48f418ad476273b07b5994212c3c9ec54a32ab4a87b18c3d9e5362544aaa45b8855ca4a2a4794aa6c13a5492d2b198e840a844d8ed8c9195ba546aa750611ea1232956488ea54f50958c841a556e4d95c898a141b555b33))))
(br 118
(k 7 13 0x951864daacbd2bc214bd9185ba74992e4578a2950c39d93596a463b07095136812c2919683d91b710af41a862ac7b0c238a34b1a056741928a90ee9526c918ec3c12ab72ccd201c4e75330d2aab186a912254accee1669d12aab10295a6dea193312055f1512a2a434a5535488c525464cd43251a629064ad4d5e1c57a2349d0e29882aedea9a0d332a70fa0a542344a9ed664cd569aa45eb19)
(br 142
(br 80
(k 6 9 0x1752311b41c6731a342cd1a0feab6aaa423d7a898aed1d23929233252b19123ab889968b32ad522cc918f289aacfe4948344d36156c90d54591ebd3191323d1b35)
(br 94
(k 5 7 0x23c3c5015ba5412cb73084ad1cb729323809e29b)
(k 7 11 0x18a3252aab122b30b31e899234309d682a9122648a3a6a99325562ac4ab0d5218aab0913c506b734cec2cd8a12a510de91405520ea913c66a2b49d1e2992d8244955990155b14246794a9e254d4948adcd32d0aca4680d25362cc4a8a2ab16691157016284ccc44dc05fa2544c4f14c9922269b48aacad9aa1410141add2a1062de62613c51a2e49516e30d139acc461bc532144f140592af)))
(k 7 12 0x4d502ad1029d15a26d6ea3a64848b72ac64ab62a2645b95a4ab565a69166928255563255b357ea02852324951a2b42f87161936bb28220cad2264daeeca136bb61a0430d222acc341a366a043a767fb28b346c55924945488326d5b15405aaa109d232a1479862129d2325d99280a851621275071204ca50aec1d6e24a9866ac0536bd))))
(br 94
(br 142
(br 154
(k 7 11 0x4a9e4a98d9aa28a8f3544aa7a249531b3889ba366aa54c34109b256366a8a918c1d47145adc3cacd1f110c230cbb26c92089aecaa4ad4d1e09ac36aa84528a547936295664f426a7abb508774ac9b4652af1)
(br 149
(k 6 7 0x91a6c80a4c608d580adcab8c9166b7a28b71163db26670b09ba292a13689928a3c943ab0451e8a714e8a2a55e319)
(br 169
(k 7 12 0xb33244e8ce5549564a4c4391649880a1e3aa4ef6a9113a2a1e9986b0d6935c97e3c49d5994f41c9985f49ae424d1360a028f0f13c94a1c53ab3bdadc142875988b2cd4a1424aacc2fc9d99e82b0a2d920e25c92a8b2cd6f0b038ccd0f4e89d2fea11d68a2cc8f0b3479c51352887cbd2d19259927334ac6429452acc52a3c3a893145122dcc295a088f608554caa90e64788f32a9602fd)
(k 6 10 0x15ec3172932cc38982508611d5726a897a369348d3a9b2f62e51b928bf26cea1b5aaa91aaa2a1e514b923c9b898d513660d164628a950c225f0f514e29d59adc2e67626c64c065e2ce6efd))))
(br 136
(k 7 10 0x57a5445976a12fc49431cbe1e8086ac8c4b9432f5da6c92aa4176d59186320264a2c648f2b397adc649860ee29a748f11647a85761424a9474ec656635447a5e3564a494dabb0951c53a28a9ecbde25cc3c5c9256ac05373f136598a93d82550216ce29b0953cacc44e3650cb39788185878a4c8161a857623c23d2623d672f1162949559c6d9335)
(br 145
(k 7 12 0x166525370916612a932cea7191458583c50e4dd16324d419eaea8c96132b166274b328a8b8cb24a28a2c2e4a0db5146cf1060a6cda85aa661d163223c2069292a6e1211f190e64789b40cd5fabb24a968a4a6cb64f4234d584c94da495fb01)
(k 7 10 0xbb46c49c3c326369687ec4c3d84ad36c1978932cc40a569ba0c3e4a266a89334e9358d9c44adea46e4a54d1b9aa8632ed13d958c908b64ccd2b0bb78cd632050aee8a28a6aa6e66274b95148159cae4b0b))))
(br 89
(br 154
(br 136
(br 100
(k 6 10 0x1d54a56a3c4a87624626ab3c4254c71b12218d1e4bc42d2313559e21ec4a98e36671420e28f52839ccd1b48afc9b9458983cd86665585fa3271226638d9e293)
(br 64
(k 6 11 0x3c4bba27693d877618a9b1a444bcc62fe16bb2364a8c52a66e4b4a9316261e4a185ab44bd0b4889544d5ab712d19d22122629dcf525e85ab4a24ce0e83)
(k 7 12 0x24c55aa45d95a20cbb7888355a8430d56269372ad1b0772d23655d44c21873723a619571b42e2a910933c88f568a3aad5223c3cc6c1ce3aab489d4488f29b8a92451e0753f8e6339c43f87133a84508ee499e422b458ea161fc6761a45562448a8933a9e63617e71315e2a5)))
(br 118
(k 6 9 0x1928d0c21569338857c549695f1b40a541c5564690211333a3aab4995ea908d42855d865a1571944dea91122226853f8c344cce2a64a883b0c5502232711dc4a8ef2d0c6c916331a26672ee36a1)
(br 142
(k 7 10 0x499e4a910a152ab96855d5e62511525051a64984a2a6e8d93746e92292aba3c7eaac24eaf1b989c42891a2ad316489b498791568d12ac9a488f2ae5a91052a44c60712b8ce91033d954a53d927f55a842b28d9e85f88599d86a524d1296838a94a1256caf1)
(br 133
(k 6 8 0xf122a8112599856a948129ec93fa8478925408409e3094950a0cea53248cbc492a0543571e214248aacf164833a0c950cf1349502f5)
(k 7 12 0xc317e8d18707102295e309524468813c5864251532489a3692282711e4f112a56a04c91928db2a4c7890944d032d2128a8791fc61a367899eca0e2789638da451a2371564913113091162d8fe33aa661c5502a10a124556245e23c51944d922550911e254a133c4d02f5)))))
(br 164
(br 118
(k 6 11 0x156a1145af9fa8192c3c968813d64b130b7234c53f455aa4c23f4e212f87d7d431d28e2e662234e211b5f3f502234a926d43151564e972474bf5485da6c87aa54311)
(br 136
(k 7 12 0x284911929517240542454929ecc31eb2f4885fa748e83cd14f597a4449ae4ea2ecbf40a6c3c977474a29eb2f48833926b92ca998c94065f45246f14a897a674710f498b9a39d4a3a1e814eadc2053a4a82fcd2f148b148a92526f152e83cc74eaa9)
(k 7 13 0x1094048ab2424ce224d6e3f43fa6c714a88516e935c85c8ca55a4d52127710854b5562a4c52dcfd32d65221748f20248b145090a2e53715248c6eb2202859189d2acb91231b49d7c1c4b92269149adc4896e18497a369bc0455a369149bf51a564bf4049312a12d22c51014a93a28e9d29e89aad22b7348244cb1b2e4b708548bf5931d)))
(br 149
(k 7 12 0x1eb09232a5324578817a819e4a5152519e82a1145a088a88592a04f1acabd4a3d5930b10112ab9499412e4951414ac042ac9d03f3fae5267515ea55490112221c9b2346980cb452abd8a3c417d922ba4a99d4aa111a1c4ad274f15288d1ed92af858af15e9509d50850d1de3258cc748e91d8a92d3d58a11b15a882ad2af51418dc9632ed)
(br 136
(k 7 11 0x28497a469bab495131494a61e3253d8b928b0197850c945c9d6a29b056cdd3d9187797833a948aa448aa545fa76630b06d509455683dc953a5753d515255284e937453c52b1913a1d4a29e2a51ed224a8ab1944b4ce4957e9d0ad1dce645889cb4ce8340b144a913406c217487204969d572194858f6619dc8aab66ea9)
(k 6 8 0x20d01142a5232c9064c55422044c52ac97ac2ca09427aa5a4b6263d4a18a84ebd4a39474ea8632ed)))))
(br 84
(br 154
(br 106
(k 5 7 0x1168f2b44452a56a4c1c488a54a18e83ba6c1acbaa1489111e448a855ac3)
(k 7 11 0x1112bc48b144989388ab48a8912b6263148895e49ab66e811535fa3c4452e4457e0931d222ad578a1050c76ae889b4498779694288a444995efd61c6c38a16499422373330d1324d113a8af1fc85cce562fc9509a2ae61a4a5b410bf7e85792757a09c447838b14753f84d314951c667112863a11e5f8bf61c441bc6761a8522ab))
(k 7 10 0x87a26ed24a4550f7690f1da2b647156aa842e4d54d8d512d62c046aa4414c7b356670f55858d5624a969ddaa9161c444ce3a2ac9b76848d571d0ab21e9b928ab26e2aed136d55091d5788aa12d5232ed1615c87f608d515b370a09d4feb98485c9d4a58087112a92a3c9d8cc75272b))
(br 142
(k 7 11 0x10b464c5a2aac9b4cc215564da66531565b8ab3b8bb18a85992ab428ab2ed42631016283094248aacd53c66a28b3b55e1616f2d14a34abe328309b809319a8c10a155e9e4d95eab14260a745d95357bc63293)
(k 7 11 0x16f0f0d51ab2d177357a8c9143358a843936f58cc8c98858e8325878a8936b9093a9a6a4daec4192643c91a9ade2a236a9aeca794154deaab8cbb45784e841d05722bd566ad8c2dc48a04a541cee4a1422bd033510650b262a0b7a0a64558ab40cd45d826e46bb98b541e44ce9e8b55b25eb0b))))))))
(br 84
(br 142
(br 106
(br 97
(br 99
(k 5 8 0x870309dd5643a22951315048ac44f14297a9b0449ad3e4d844c6d0ea1)
(k 7 12 0xbb0ee8522442a6c26e38cd4ef329429313650a1c254ed0874a98476a1271a0844cd443a2aef888aaa5c77a6de26d12e4f926428951364965e4a994973b8ab25d9627d421743b94265cd425d96a58b837886554e72d4e5de910de504ca7889b2b52618c4da7e221575746c789c50b3b844aac9706348995961973728e9d90e9bcb4898f3397781c5361753532a162e7f))
(br 73
(k 6 9 0x22ab91421e4715c90eb70195967108f99a1d6e194889e26d0ca915dcd41424d9733343ca6284889e27197af49b9374f6361373fae62a139a7a8e7f2365ba443c8ca50cce26ef)
(br 57
(k 6 10 0x58c5d934b190ec712d6298eef14a2ae6a0e2ab3bd8a157575d98e770c54d8b95584aa45762264e4f1b1a6d8e8517618e1ec6f9994c38cbd36bd05892265478ef11677ccc48d4d2e4d448bbd56cb)
(k 7 11 0x36b2c36ae43b8c72dd421633522eb765a445e9768705ba3e22508a12e57a10a8f284a52e55622cef2e4a5658c712563a84388ea494ef3d91111b38cd4c614cdebd4dccc2467623ca12223ba76a52564ae76b95587723d761c43bd8e852f5372322228522284855c88511e7715a96af5762941fd6e45d1e2251755a4596314bb2762ae22c717628f1b639dc63a6696af45e8a7c6c5363a853713))))
(br 94
(br 97
(k 7 12 0x778da6c46cf1388779ccbb9ba4c469428712e286a625cad3989a94292d749acb63625c3aa1d7212e6597e4dd544b871405365f89765cd5e26d25e9a92d4bc38cd4ea2fc32a6e4a11b015cbf44294a62844d6d379a9351d40f3355689762cdce624ca12fc9b78825cf2c512675136855cc8446835a34850c635a253e11aad0a6a14387519536c7)
(br 73
(k 7 11 0x1373c44492f32d4c3bd0a464ca92a3cad0429e51e2b5251d54287202195013066eaf0ca428a0a223bec265176a14e9251d4909114e9941c49d4857627a8636404ef26a3be7a08665aa9c5e29b1e21826f8d844c6c9d13a4be6e656588c99c339532a719399951ea51072b66e3f5219d8779949b99880bf432c9480a1455642999d4a61d48510a3a9c4909e2aaa965eb9)
(br 77
(k 7 11 0x13d2373507b23ccb3b18e27aaadb4f138850b1e4a1d463d1c8d9e2a57781d48531c6d2f14c1bd3a8f5cccc3f5331619dc84274cac747877a43332423f68f358dc4c4e8975ca3655de26381beae53464a4a432f398a509d929bd8323)
(br 101
(k 6 11 0xb9116a517252ccc2951e29437ae52f1306f242a5a988b9df472266f445350a232a942032d3051937a6a1bc339454b534787b26e4d4a599c2c3787552d4d2e73)
(k 7 12 0x21c7309ba3697c845fbf4e735172b724278a022028f31a943289d4dd2e508f15f832a951e444a50651d4a6b75cccc3c43990f53998b921c5c829a5d8a5f9ce424dc47a94872e5fb2314225b1313548cca48d53379cc4b49aa8e9bd762639a1d1ebb)))))
(br 98
(br 101
(k 7 11 0x2e4295223d8fe2955e264a9a951665122579725287b26f0b0c13f4914854b533996745d53899210eb1b2e5869721e998952264221e99a6e6f1dd623f439986973a8909fc90c4d3225c6512a7712139a254aab)
(br 87
(k 6 10 0x12161d549dc4c46cc73989ad4c25a229accc29c4d562369161ac4618f62a6639ecf230cde14511304448534a88989c8556ed06548439c6d860e265599113043f8e63b9c556a5)
(br 136
(k 7 10 0x194ab274c7137aac5430cca18689cb6361136314b151672d4cd56226b3136ab63cd49b8ab61ac611b1eeab378a83d8e643acc9bb0d1396bbc44e920c65a6274f969230c3838c33dcdc6194a294ee2fc9a42c6c9da08afc6c1d6829ec8d2f11355852aad6625cab61cdeab21)
(br 66
(k 7 11 0x202608791bc51909ccb931c40536ab045936793998e0ae9fb41227214d94556ed18e848c71864daadfa58522141525faab0b396b1e02156ed48c6f039c8ca34115643936619e642990e63298e0c6899f43fb0d56b1)
(k 7 10 0x30c9d31c0f29911251398266427361aac2369b9184ca6c096794c8a2ab3983d9329b21c32a45661e46515d454fe9092f7eaac7ec6d8749051d233ca64e62cd2243895405361cc9b8e6ab132588653ac6d872d)))))
(br 86
(br 73
(k 6 11 0x24289a0277994a112a444a177a7424355194eab914246cb93043991f21284a2051909de7310e48465285871b274289de90ae4ea1229099532090c4d871b15e05154ce72161cdc9898290ae51b75)
(br 97
(k 7 10 0xf3352a64d48526aaf4689aabc853cc84ab877488fe1fdde6526a4d4ca3a82427746cb44d51aaf249212273550c6c42ae4468ea9d8489828d26e96a76514289922e898771cc7b9ba3476ced5e13d91a6f6712d4a8ef328f33b8888921c44cd68d136439d542c7)
(k 6 10 0x1d542c70ea0e6af4c88895353e4223e6b132a6731e50ebb2024c8ea136750e68d4284c8f69126c8788832a643d93754ce60c27f1dc731da7b63a355e0f6af26c1d5152ea1d42b3)))
(br 82
(br 101
(k 7 10 0x9d08d45d53579cc4ea2c5991642d3b119999fa4646548d4c7e89cd4d231739a3c4788f5f88d2768f14142aac46a74ee1269d0c6235268f0933b913478faab8bb04a09015041be6e99bbd213289723d7eb9)
(br 87
(k 4 7 0x1943992661c6c4ad26f12acb3)
(br 136
(k 5 8 0x4dc4d97e32c6c2fc9b9998659bc497a6e4de2a4dc3fd053d8dbbc126f19d8b704d3fa768321)
(br 73
(k 7 11 0x10d254ae36789c444d0155c849d2362772b78a54a993a17c4ec6492bf62e2146f236428f2421fc90a66674bcca4e53328e99a3c8ba432f4d94b4cd21958ef21e7ea423be672f06f90a668f41e761e5410be33bbc9ca8317049378f29b283070be234794ecac1c4492f8fe4c49d33996aeb9)
(k 6 12 0x479829b0e6ab30c282b94d9210ceb9558b96191718c95a82b9282bb08b9de4318c7355afc95a2e505729b0b94db0c3b91e0f12e8a27f5f84acbe2ca3478a82ab5caceae85)))))
(br 118
(k 6 9 0x21556af03ba1556c30934e89d24a89aac3cb1d0a9b25613946b05118a8ef272968c14462a931590b326cff498aa84ea08f3795e3bcaf2890750d046392d5049b77c452ab9)
(br 126
(k 7 11 0x1864999675049946629085b885195274f25abf8085ca4c24cbf5c986cb22a4aabd828d04da745b93acb3a8c72344d98625aac21ea72d16e2a67331c2e8deab9aabc3988f3783bcd556cb4a854ce6cb19614d768f09d31d662cd1e8d09a92cee1619a92cc33189523c57a24772e87d244af30cdeab0ab48855cd4e661afd0ab1)
(k 5 8 0xcb24278a4ca12aa908a1a4c44908f13fa34508b946b043e90e44ca4c8d3643cc74295e2bd96b1))))))))
(br 118
(br 137
(k 7 10 0x3447d11a910aaae64699c442853b0fa2857349918ad344568faa12466b150bd9f941999332f66b191728d9ab25172314d54887d142b91a2fd1aa915d93f54d3b87cb42f4c54f8a0a157611f355689b1373b13b11f353d8af46986ad2a9412770f2ed4a4ed2d4d52321)
(br 97
(k 7 10 0x1379ac5497c64123219b9493bd2197c4496a5e88848cb6a650448c46431b05c9ab2f27e9bcb6228aa32294d531c96d4c3888d4b5226886d24543358dd64484ad88863a42751a25ca44123219bab62b3b)
(k 7 10 0x45c1674924e5651d51126d596c5497877cbcd596c44445214555a4446292b2d454498ad2543c956a9b14e7218789b246ab22a8893918b0f909cc88a4243d82935284d9272508b26d422923548da8cad271525e24c9b6ac45733b)))
(br 106
(br 132
(k 7 11 0x4ad1111aa888da4c8c4990f8892324ccb44448cee65a56f14e8934684da16652a28d5ec948989b6192665861b451a27d331764db1d7a4ecbd26e89c455b351538788989b30eced10c56190f2b6673f15b44d0e2b66f358884795a7315ac32c2aaaae9b06d31c7f4da76472d)
(br 136
(k 6 9 0x13d2ba4b44eb1cbb2b5373122a26677a1e5ab92625286d2ee4a18a912b44d53f36aee5b1325a2e4da6382e6a226cde6d12ac75d8a113f65bc44d93f4d66e2553f3bd0f2d48848b144dc87969b55ac3)
(k 7 9 0x2462ec3136529398584eb2cb91269b98896a45394c42eea232ca19cc2d8613650a741429f8bd748bcb6272514a4ed315c8ad2442ae733b142450a14695b6361865cc49895ab944c4693d4897656b0e161430b0b93f8a52e5573b09b245564b4ad3fc4e4715)))
(br 94
(br 154
(k 7 12 0xd69f2b50124285a9413b5b65b114866e3f636136bb222809b42fd4b2178845d19aca7c9ba02ad17638a4a8087132a6d8ec3216999fa9091948452bf6a614b213f66e15b334863611e551f421d5ac3043b0c3ea7d429b63c4c5690122cbb42d1e15a40b0c7313e5687330d77210bb4051e56bf66e4442858640537234cde21364dd5ac310e4d89b61c8d8f09)
(br 146
(k 7 9 0x9f404888fd4866ea52428589f8895d1b4fd48602b92229083689b7ec5e361fa90a7d015c91113e4dc5d8ec314a8d89f21e9b5c89f21e1f488a46a14fa6c4fe46bb63c4c5ca6e4ccfd1424d89b61b1e4626c9f2ec9b8935cc3c61b1e2309)
(k 7 12 0x9f32d4b2123690b0c7892f88c24242935c8c74858615b2189880ab2c32024aeca404a4880d265e9b242c362c2513918bb4041b4c7899862432f30d735509f5ca128984f9b52161b16232d080b1646213238c8c331462c249795a42d2f316e2b90bba0a9642202b914180c24a0c4c899865cc5e5afd)))
(br 126
(br 154
(k 7 12 0x48c8524c39a2e58cb398abc5680df0742c8d175582148dacc5d8e2c468a34ad4c636c311b3298e31d1a2ac8d1568512a42cb4af08d2ad22cb5889318f3b4b42bcde1873b32a046190a2452657a355b132269b925558d1046b1ceaad15a930b147859d5e6e30d568591c242fd0a5788d2fd96a5)
(k 7 13 0x1970b05799649b064a18ab99cc5c8aa4a2aaab2346292b2d12d898d184896d4d3faca1646113969f4a508532caf9c89cb0c46cee4a2ce5b598bac44292a26c27c63c06470924628e85559178db0d8a226849d444c4c556c33aa5455863c8e12c50535585597f23849868521261b2c1be2eaf5887d4245662eaf15648d8e8db0d1a4048524c32e430b196559258da2623c659269d202ab9dc5d4b41))
(br 98
(br 136
(k 7 9 0x49478cd42ab3b4f855a7e4a9d2769b98642463c4cc39aab49992152890aac1965eb309fc3de333848789f46d484ad10232a3678a45873d2661367527d7243c4dc8ca393f879624dcb92aceab38488d9ec55a7cad0ab63c06261b521404ad1e28d8bf399174fefa1bc8119440bc51b9aa45872d)
(k 7 12 0x101898559fcc784cb4186ab928c321e90aae7a49495a433d18717578a0c9430e2f3d65a949187d929130532161289c8e5ab122e1cd0226c732accb52890a643c62e454f1406767d0814b53e56d644b4ca4b56232cad2772d40a448aa421755e48596a5618ad1572d13b56abccb898cb4b4ad1944ccfa96aac9694af131e1335))
(k 7 13 0xaba76172659668d30e2e08d60a14af32e1615e4ec4299657cc54b17212528a55650b2358849d5c788c3215633b1a2af32c8093731e1231d0b57863a350b89824557b8a34246e24c9951b11346b1c468ea4de762269b94d425fa0586ad9a84c61e6192513f3b36d744dcff3d07324c344b3858732cd633187931262b15d9092e53e9d1664f9372e6162fc5c86563cec408872058ea161ab62315)))))))
(br 99
(br 142
(br 97
(br 86
(k 7 12 0x6d3044b66a9111a8509125a991ea8d3392d1e48d0feef9b90910b214e52d91d9c1e485558654392d488fd4f9364b51526290a1490bd44896335469244d89b5e93926b213f5ea0f301177210957eac65a7526a76a221828d3bcce554790912c66a8d26cef3f6ae2733526a9b18258bf60f3b0ee439065752146420e2a46e27354690714f8dc4c1dc87a7c05361194199ddea1)
(k 7 11 0x3d4af2847a9de27c997e8ed0ea46bd47ea1536b90215e335508c14a89920e5052d4ecee4d55e4d5ea957eac410a9b5588da6e8ba149b3bd42d508d4f812e6aaf0f246a7d2a0ce8d1de87508789824d5426d1e2608f15ca1536bd))
(br 89
(br 98
(k 7 12 0xe6991114c92a469844a91a44cfd091cb5417ea27214c89925562850d22de4288a744c92a2bc859a8859196e15a8d2649690755d0b232de4210a48cb796a6602791574283299c2bcf27b258b1a667b07e8d8ce658894511b391325656142cb5da4441ed1a41bd56e91)
(br 86
(k 7 12 0x8d2028726c1b45b9e458a150e485014d93507b778b19ad9d0f22ab748cb4454792150e1fcef2dd2256537110913d9923f5322144d6426111576a451aaf07e9d446c3c45522b741890cac468f27e9d490922308618badc96a7252e630f4a8910ea8f13a368c220c3fa3522b789bd411a41add221353fa355e1e43cce448c5485438ef2ae29c0536a1)
(k 7 12 0x2dc42bf44d50a233472dd3a1e31912b45de335098d4d138a9e2b73f52af511a22ca7a267f5b888a7457a45da11f472340fe9dae83087523523154e4f1a3addea3d446962857eae4244a14e5ea778a0a02997e82455eed13950bd51a0b74884ac98d4d22b78a8b778bd52ac9)))
(br 77
(br 145
(k 7 10 0x79284a4a744b532bb0d250adc3489d4850a1a56ec50c5a48629a56ec113a3c51a314953c4d2508c53f50ab91823490124521969150a321888691d48d5650a2149d3049a98542ad0e62df2112ac1468bb509e2bd)
(br 137
(k 7 12 0x17b11a7860af47ed246a95a5ecd68f1b0fd3d5723d51128ea5a9ea10c1aea6a88ced5a2229d4843990ac15ea3c5097a13a3c9232d2bc569156aa84bda78c50ca9d13a48982f509d6aa84bda583092260bd47a93a6aa844e982bda38305eabb8c52b4d5b3a0e76b7)
(k 7 13 0x18ab71ec5bd1c184f15bc5c1ed07c1a2f2b0ad3560e0f2c5142d50956095a1e4fd62984f15bcec1eab926aad2f62e1728f41e767303c93aa15b9214443b521444913dabc57add8a564b73b582304768da90ca4791221e6229098295142ef569253bc6096e8d0ea929dea15e9111e32d5657333)))
(br 65
(br 86
(br 87
(k 6 8 0x1fa629193f5923f51b571fa1fb5346c1c54d3b7e98a4d51a7b0a12462a54d3b0da910d246a54c2b7)
(k 7 12 0x2dc246223f4b77ad8c8b88ca3e6607547cb4325fa9abd6a62432d1df11919cc143539b8bb16f159595d4e66655c77c44a191a1c1de46d4d4b1d43ac4496a727ea6af526a77a851e1b5212451122a48a42a128ef55bc4c7e9de314ce314ef1eafdab8fd838851227f0c97a8c148490984d22424a9a458a16b6fd272244c242bbd1e1b42a8a1368b3c4d23150a13e8955c8f51a4a1489856f3b))
(br 98
(k 6 9 0x9f13eb103c91b57398b1305eaab0a62248d2749122f634ccf6af12a222611fa89c55322563046144a5434a455eb7)
(k 7 12 0x1eaa11ea4aaac3d52a45542b71eaaf089a856e57b04778439352dd5e957e93526a4556e7ea544ea923f44291ef19a88f2343f922b70898acb7a9bf52b4711e4293a1fc9dadc8ba2654c3dd066e16f419dbf52b5d7aac41eb13508a111e7a9fd6211178a2ab1778f503c515b891483a5522a15bb542bc1b5424a5532a6a3c4d2af55b89d16285057a548598c1c58bd5fab9)))
(br 85
(k 7 10 0x1132662de26f516e488ef2de26d50f1235ea2bc11ea689bd5fa122b76a8f564a542dca6246462dc3bcb7299f4918991309a246268d1ea898914ac647a8a9ac52afd22248bbce6ad29218cee0a685898224d21e48d3bc24e64cc269cc4e91b137a84ad4c222534accc29c4d5ec5)
(br 93
(k 7 12 0x4e9420955e972fd1fab1076bf51ead39d4c1929d0658dab5fa4f896ab496af44c8f55c89f274995e8bd588f564bf42b4bda3bbd1e274a11f491115143397ad1ca3aa6875bc4c28abd8c8b12e443ab423cad43af5fa2268f21d6f23)
(k 7 13 0xb111b4eae47a97229678cd57aa1030b155e1eac91dac55c88c8f57ea541ea957ea328f2347eb2562730532dc48b155e3d4c908f8c9de5b91a64a5446b15622dcc53bd723549a992bd50ccc5e86a97a8f10ea11924645343a5562274a109da75de651df2b1fa62c1d7323)))))))
(br 118
(br 97
(k 7 9 0x790f241d0648abc41d1b4295ec104450a9b4faf44551122af50f546c1d3e2229da470725a5ec6d36b90bd262857e84abf636246ef136057a29e5df218889da449d93b48994276614a8ef4ed235515e7a907254b926a90cde768d8a84abf47a9e488a4632ad)
(br 122
(br 89
(k 6 10 0x12a324b946c5462846c55928519226641ab48bb148cb24f615b1919256adcc5a98ad4550f41c90856d462b1746a442dc8d5c9a29d)
(br 65
(k 7 11 0xbb1364556e27c54e863da755ed10af8ab2451d224651125b170f69157956c512187951494a9a87218b89b8ab040b7a9cb61e4b62e8889527460a7c8d15f538aae48889d8c82335348a5446a062a45d332328bd4c8bb0645cf62bea69dd0e42ad)
(k 7 10 0x17a5ca7c9d2ec6297a495825c9762b4b93ca6c4e956244bb2f4b94d98c57888ae444572ad4d88cce426e1e88a15573305ea3c3ca54c52e53e5690f13160c5c6097a569175cd0d334d919090a349a267194aab44cd36c110f90b155673)))
(br 92
(k 7 9 0x2bcbd13b9ca5a9515e136af8bc944952d879294c52d8d84fcb5258bbf41064c446b05373b3482ce9f170c12b5073b08d2dd16234b741d4d5f1513e4892d0f24596641d7496aed3a0654e9a4a189b32a7e2b11)
(br 87
(k 7 11 0x314c913e568f29b0916299255892a770f2b5373309b255a22433b628c1344c54f9924ed5a7318a4dc8d5689164acc304304ad99aa72987a2a266ad3162244488cdc1ee8627464c56a7070c1344c9a1c5e621926295a4518a569a4629824555a8d09b6891744427487a1c555a4458a7b24212a5f8ba2213148b44ad8aadc2b652888a9ab42dea6d18ac1e7683)
(k 5 6 0xb322a4552ab71222ec38aad3ad516e45d0ac122e83a2222a694449da152aad)))))
(br 136
(br 94
(k 6 11 0x9521f090653c58ab913e4e9e232666f516e8483990f4313b137aaec918f514325b3387a0341354849e242a7cca0f531c3d012127aaec514c29f355429b12a5087a90a789c53e1e26d21536c3)
(br 106
(k 7 9 0x254dab72ac123354b586a121244e5ab11061429b5b8911069b5581e52347adc91896c4cf29b5da745d8ab2ec5dcb522275ea2ec5bc4c6296e2466a83848ef1ea48e12830f21425748a12244ae9769d96c4d36106910da3c92d2ed1548a6c2465a8abbd86ad)
(br 98
(k 7 11 0x9f254db1522a9106d4f922f113e4c89f48cf42ccab4284fa24998484fa1434a555e1014590699041a14ea1b4d29b0da9f5c83daccaf27c59906b148cb41a5722e536598f527d562bcb91729907b579ea8141a748489189896c4d363d49b5589db442149196c4c8a87396c249a89190bd506ad)
(br 86
(k 7 11 0x48c2dd06b913e3d966af2623bc48686831e86512a4c507433d85c94241d0d234f8a122eb348c98a7691a0cae9b1324854d4aa6a2aa832e5362c458a54990ee1a4ab20cae4b4653f9de91a881dc879bbbd42c307320cf6040d7667194ea122871716f318a91744d3b4cd432269da660f4511e430d06a1a1a6c898419ee869dade42f5)
(k 6 10 0xbb4d95ed132443853d9253458754d89b918a7ac56626d06b9050b267a192911a20f6b327d926d4a8909d45764269081419660eb435db440fe83a1ac53af5)))))
(br 139
(br 122
(br 100
(k 6 8 0x41cc446857a0c46accab94bc406d94d352a28683568950e657a0c94a62b346c54286834f858d069f2ae52fd)
(br 154
(k 7 9 0x2b489a442c586162ad89a146297a18a4da0444d028556c8427d7a08541a7d621d48911a6112a2bb218994b2fe7318506811864189f2548f11e8339ac55afd0b3468a1186ab6a8af2ac2451ab362859a449f25a1f6ba61a0d6230d7af1)
(br 106
(k 5 7 0x5895a226ad4d8ad2ad8a2456f2d0c55589b25296a0d6ef1)
(br 94
(k 4 6 0x78929486269b1213c536730f14853ec3)
(k 7 12 0xb70ab2ccb7968b790b1423cb7968812de42b908d59878a356e13efd151485061fd228d5c8a148490a2a7ea055b290fe5593e17d06232495fa83478aca0d191438a94d789fb2508d8a9e220dfb290837e9514894794885accb4ba22c464fd47a0cde08f2575d8cbc44198b151e22458b2d2b220e8220e5a2868394bf50215a4585f4e94d48acc57894985fa609e21e24ee2b4d48a0d6eb1)))))
(br 97
(k 7 10 0x96a64a12529b29aaca528d25a102852bd1a50cd4255822157223441a556225b2915e13e8125a990834295e8daccd55afd10a96833cd54227650c555ad51352329a8d68d12a5cbf53e234c13c44f92156a1536bd)
(br 92
(k 6 9 0x2269b09b2cde2c513613a9b5ec9426e76578a7a365215a832cd622b5931508ab269e0b12350a57ab5065989922a5790a8d10a4092146af536fd)
(k 7 11 0x2b44296e56b545b8fd16f2d568c53552d10afd558d548842b1496b5448434bf492b053e25a9abf5215693580af537130d6399811933b2dd063242352a265a20d19da0d6264bf4203134daf4495629a88326e26c52f878cd42b4919ab15151132cd5a64bf69eaf))))
(br 145
(br 94
(k 7 10 0x4f89f28603090fd4796e16ea11fa8f84aec83a0213e4855a731474f95a4d6028516ea1942bb8984ad1b25101569cc80bc444d49a2a6a929aabb84a6c56942232f12341cd2afd4f8f104acd4c2bb2363f52183a1536c3)
(br 106
(k 7 10 0xb72ec2b522ab09d50a6e72968b7122ad2acbb16e568a3a75429b8ac4c4552d5590126b1550850c555ac3047b455a13aab13641a6aad3b8ad2dc458ad39b145d84693a695b81e4695bb451356a6e5b09)
(br 98
(k 5 7 0x8acec2c62a0a67316e5a1562355b352c50b1326a4b5154c8569dc599564585339cb56309)
(br 126
(k 7 10 0x20d2ab109a9f5560f28d4d81e66a8d0e68aa6494a5586ad1a25c93a4e4649cd5a2722c4e7134a8b13262a690955c87510189a55625684266aad2e41cd1330cea44d2ab19c830e6aad132b914389ac5772d0bb2b455b2420d1eb18985650294ab44c9352ec83a0d2ab1618811e456a3420c8d56ac49db257285)
(k 7 11 0x4cb4423652b905323cb78488316ebb89ac45b972c90b726e760b79dac44de77358485b51e8d2dcab0d246a6c9a9921065d9f49bb2a84409a24e891252694acb62626a77cb429a8d90a6b3b26a28689a349b4dc5150aefb2a8586ad)))))
(br 122
(br 137
(k 7 12 0x9b23413ec32ec5c97a9ba18bd1928da8d244197608f59d451a4b420e8647c5440ab4bd08d2b62ac98cd4c26d5a2e4a8a86ad4697b21058ab4bb9685dab4bd908d53246a9362448546ab6733516641820daa91276721062bab4c92c4559068d8a810c83488534ed4d76b7)
(k 7 12 0x10a4e51ab92c4d513e284c35daf44198630e6e9988330e86ad3244e816e6da88812de4248a357226cfd057d4d06b7081619668d568bb4eca198737083a18832cd6f2b58836a544092aad0af419668d64c5420d3a11a4eac420506ad8a88d2f5e215b2d2745ebc66719))
(br 106
(k 6 9 0x45456976142913bd562ec3467650ab4bd4d868cb4bd13a1064da462aa15bc4c4e52d898bb25aad2862ac3)
(br 94
(k 6 8 0x25443d1a9b10f41dfa3f536b9060c95354692d16e1f66b535dc4c12afd569420fd4aab55e10aad2ed36237470794a8f142cd53ec3)
(br 126
(k 6 9 0x106ad11a254ad41895968b11367913620d5a8d3250ab908d136855c96246d3b56b0c43ce6419861864ed0695608879ccb31079da0d7213b41a045c943418b39ba355a51456c5459a1592af)
(br 86
(k 7 11 0x286839dae44c446cec5b91b5341966af16e4d95e2445b8692486948a043f96eb1969923248110621dde21ca1a76835b9365d08720ea64f8419f563355083e922a11214d89aada8f2dc90d0d073b1664d4b741abd1b1313546858cd48d96935171379025c66a8d9d821d6240cd4488c21be4240a3542c3)
(k 6 8 0x1624c5934341966af0419bcb7588832cd1a20d92b911a2ad8217659a05a22ac83142ef08151d07432dd6220d9313)))))))))))
(br 96
(br 94
(br 77
(br 142
(k 6 12 0x5bc4d330fd4ce4a52846ada13e8d7ec9495294931b26690a8a1fb258d9cc52849a8576398a54b9232436d42a3c89a2e07150aed269d0e22160214b3348d2af1)
(k 7 11 0x2751b0bb91d140e73b52856c64a4919779968b292368ba1e2955514227ccb45898a52874528b1390bb49594591878cbc11ebb9fc8c4e9e32b8c8569cc9708f91aee42f51138790b42485c4d7642c3b4e69f147898a0c652b526461de95d05710ca8185aee8a12ec313e85a1f450ca5da1f139483f62ec31de76c4e3725))
(br 97
(k 7 12 0x3f6528e91d4848e86f94bf4e6950bb508bb1458e9cc25e9ea8b1d50bc6322b51a2eca512946ab5fa9323a859234750ba289521680a3aa1908a2877406524a63a957ea5c8e925476d22249525c84a348ea1642485290792548994a47190ad429130b24aefa28ad11d8d89723a7994a55fa9f)
(br 73
(k 7 10 0x4744f95afd39c242155a0e6fd1fa4696f1d4aabc5149d157515333988f255e31d8c9191dc1e4e6950e6ad23dfaa50a2c95215b9177e89d1ccf11454cce7238c85b9fa908a9bf4e68f16e8c8bb50a7497a665bbc63af5)
(k 7 9 0x2165bd14a2a3c478778757ea3ce7090734a91d23a94c4d2ea511244c27627234b889c750b2167e87d8993f3f50b39c8d1ef51134b894c4c8e9fa859cd2aaf1ea1daf54e94244c852023f5922a7198e9cd4a3d43f50b8991d39a952ecb))))
(br 104
(br 118
(k 7 11 0xaf8d86589bf430d134290f0a22bcb727cca50c4e8a44c5162620e1f3b32d4b290af294f58b84dcec4ebd61e10a7aa7cad1364bc3c26d0a13b417aaee27210ad27c2dd221f53b27536a18989b284b77a89f2dc77b2c50a4c4a5313493e9b52840cec2049f4d87d5bca55e2bc4f9264dab44193677a94948429232977a858715)
(k 6 11 0x44e1eaf4ed5b2915e48490a56af32d17232788f19dc8c6189310a3eb0d4250c9330d5e121b6d0cb79d89118685a0d97298a9091e3151e28aa431727aa68f18a93d1064da7427506f198c2deaa5))
(br 119
(k 7 11 0x849622dc39aaccb52b14918a1176cb2631748d4a2e452626618bb44c33b0d4aa108352b2e53150c394826ce71324a294c990c5e7630c39a6641986a50e64a57261c5d96fd08507320e62a52e62e32c20e2e9b09b3185965ae45084da8646c38a94514794c542ecdb2503ea15565c80fabb94c5461c95422ed374907355842a4440a42ad4dcee26ed)
(br 139
(br 74
(k 7 11 0x106a51731309394929618a6a94c99d89d13a56ca449b26631515e32caf5883b937214648ca3741528af94bf4508a52dd5e14b1914a9708c9cd4aaf6588516eaf4d80cb949ddfa4da32a5618294c9398949c5e24ec6492a92479724e84654a791195295e4d95a8d39bf5271d073454b9a684648cbf50753083aebc56211939a94b71629d0835b9fab911949bc63a11e5ba0c933c592f5)
(br 64
(br 122
(k 6 11 0x4ad3123325041a1ea5a689d988a6c644da9b0f92bc44d8ad26d8629b0b10facd0d0615b5504dcae9292bc5626489b76c54ad9655bd061434f5071591843c9f16283aca82a592bf44e9fa315db21)
(k 7 11 0x26cab20c4dbc44dc4e4ac50af2e55a1862b53d15a3bd0d073b2bd4a0a541ced8b1514a276a52e53612141a348a8b1a428d92a6d5e09752c858aed12645458c94a52b5862832589856a9446873558ed5cc945664aa49215cc5676fd))
(k 7 11 0x2e55a42d4b1508a9930b5688f0f1508a147c654b1d1625291320ca58eb1405fc951ab923aa54989b192ad314a557892ac4c911f1d2e41cc935c88324d1ea59dbf45c94228450ae69223446cb9a1a6cfd106c557bb462a4a2746d2c4c98c841a74b913a8ebc61e2b4c93b6a226c930eda1a0c4da444749d7884dbb5727f8a92349497c75fa0c3a0a9462bb642f5)))
(br 79
(br 144
(k 7 12 0x3f47e8fd456767a861cee16a50af858a57eb2456a2611a56a149b9d8a51494dc55fb2918a23e7650955504c526dea15a8d0ad3a84dc551afd4989b2569ba463f6a69309b8d8fd26e5e9bb0ca098a4dbd4618e685ced4a14b0b13b52bf5931d09b58d535798630c8e94389a6e921fc1954189b1495a4697a6deaed)
(k 7 11 0x2e449abd5a2bd435289b9189b294af85c542967657b1413745568835285292a9b2be3248c5295e8362c74127433157222b3147536ed0295070962a324d84d98c274b62b5925754a8385a3a173433148aa6ddaf5))
(k 7 12 0x4d85bced062e446a95261373b9185354aaf85c548aa3257441d345d9411768aa6e5cd3506a532616f505cbd56e578b129420d4b0b2dd761ea9d3c457a343c5eaa54d8295e31949c74276fd3d454d5e465970b5299215e8d1962b676a519614aad40676fd948932dc5c88324d5e24d368d32424d5a3b83cd75412ddea3d4cb24cb215e8330c47a4c8383ad4dea73378f50e6934da963b21))))))
(br 93
(br 94
(br 126
(br 100
(k 6 9 0x12313f3510a0aa42acd324ec7497a6a0cb3526a892044a68a242658ea1566af129a0a029082266f1d4a596a52461c652f5)
(br 50
(br 142
(k 7 10 0x21d664d9845693647c0497a3623cb324e6f2105295f532482dea68726cc246d134bc9194a46c9749cde4248ca9cbc5794b3780a249b89da38de4dd1b9a89f26c9d91889067a9a1d4a23691a6f53033a9a752614a5554949c6e422948da6e0271)
(k 7 11 0x92c3d1b0e32924b0b040cb525a084d9c499283459a89bd049f16e52d4e46486171314a0c32926b51a284d4e31b205365681c66b1b68b0c11238cd44cb449bc86461c52194bd49794522680d4c13f6347cde4709))
(k 7 10 0x46c4db0c6895a2053647c4c61ca42a68f8988f14a8926aad0c3aba9ea3a6e362b43d6268f9bc744e861a4d5a424274ada9c4c44ea6f5479212af354dc8c4a8f5a191d49851e3a9b9194114b5326e909214e91f1d24a90c2c9090247c8e2626c21c778d894d3d4540a558697)))
(br 132
(br 135
(k 4 5 0x1371113654d6f1d16e196a5205670b)
(br 144
(k 5 7 0x1cc5b9368126e8c935516165b9e459865d148f85848ccb454da1448d2f4d9235b923496169d)
(k 7 10 0x49454ca9ade571d2570b0b752878d4e6a928c36acbc5994223e168c8875b82053b491ab014953723089cd489bbd251de3bee65989b3bd872f889352a6b7142a9bbc509df37093778a15bcae3a49492cbc59cae160ce8385547c6444c871cd1f0b15fa493f898409428f92a6c2b48f438be899490bf2b4dade4745)))
(br 120
(br 122
(k 7 10 0x4d450a6c30e8612a9b136c391c850f474143459481e52a61d0e421373f16e1c4954dc86471112aa2a3a2a2a12cc8f1422a695dcc97192374ad16530b061945a1cd61626a49a5656255211360e2c35089b4ad164719)
(k 7 11 0x4a967111670b12e4c9451454852e4648cd152735508d52228ca4246eb3351214a6164465e91d1536c313a58832d354ca1c195322328738a956629e8b24c459274b12e464ef49b0d4216e58cd51e3bc9aa6e770c67796e85d3c55e172b123a292f87c652a48c7113597a570109395a46950c3978938dbbd371d))
(br 144
(br 122
(k 6 8 0x9a93673113329432913f4d92344d6e2a7238ca3c83825587291438394389cd4e211f238c9e42de1e89a222de3a44d23464a1a6d2e9d)
(k 7 12 0x1532324dacca9a4c9487927e23431670b24a0e22b6165ba1c50c93afa1609d47cfd5f91a6e8a42d2316e48d36ed348851b485c948c9365bbb54b1309b428852369b34840a6c850959a9e54a0e2850ee127353ca54254f2ad12e498daa10718d90242a6e8ac313748d2f3991e27a938d873077529431b31852cac47c8e16254a50da8f24624e269d5b897ca48f065afa6b1b12324cca85032c6ca149a75371d))
(k 7 10 0x77937130b750e26136a185bd442e822269b50c9413689a85ea136a185837c4c38a6e47192161e5aa57850c9529137237ac444d89b388b726cef889493bd431d1432de1e8ca22163192dc5babc274c2509662550191a6e3a16e4dd544751f353548e8793b45bc76a62de47451365bc3e2626c4d96c56942791de185514d9b5872d)))))
(br 104
(br 122
(br 133
(k 6 10 0x1291b4fd13e29894a85093c4fd349f4d51316aa5222a7eac4d59192921f3188a7422264cdd298a95d788d54453a48dfa95)
(k 7 11 0x13a4d86d1f56f1525a16e913e89b1aab73689b4ec4c4dc4d9535bca62a4b44ec861e05bd4d23151534893b452865bcb44e89d4d96f2189bb44e94594850a1476a544da7643111624e8a2bb4c3243134266a22258a74d52423c49d2562a27627430b1274e28f4d92d3c42c495479f4d55b87323c9d11e4eac45153258b25fb23))
(br 106
(k 6 9 0x85c541253b1111156b0c0f29b888859369d24ccb8a943122b796c4c9684b6232f25e65a230b4e85bd143ccd4122835bcb55b09)
(br 118
(br 97
(k 5 6 0x25c7911b7eabc7e8af488ef49936ad1212466a20489c6d36243294bc8acdddea1)
(k 7 11 0x2768b1128f1512b1b0fd275114865e9b89d2549b0959abf63626f15097bf5664be864bcb7a9c3c26a32d0b537ec6e8aaf142136a14292a5151b1424fa1e8504c9427da99b62a0b726cf2ad2544da16421f44fa144d526ad0afa9a55fa4a44d6369f2365b8fd2dd960aa992de5b53489230af378ef49837c64ef3f4af53090a14534d9457ed044b5fa25a7d77a7d3b13))
(k 7 13 0x2c46742413264d155e48c122818c88177d4c77a7c87ac6272915e3be13110836490f88840ca4c98991184c2c1a62610335619622c5358582dc9b2454243c9196c4ca99025b8d244e16af25a59542c394885abca2c244d93777b0e22ad0b161889a64c94984c91b58b0d091674093b139689506557a6457996b132616fd))))
(br 119
(br 86
(k 7 13 0x26aa1085a046d245212cac3509fa20448c4c40b0e5b2913742ce649a12554a10834a92650cdd871112f888a14649793790c458614548ca44fe232189bb426ab1b0a029087ed5c3ba44abc8526264b716e911354c89b44cc33a96f219688525a1e68a46c5c8e7374be4275226b788859d3c11f2b09f1b499669b0b31218d9de9e4d539a3c4c97b0d431d)
(br 118
(k 6 9 0x32c48c4c8e898c759623a95968328ea19c5326d2b2d8981e68a9d25a1bc9ba2a46221274f29e8893712b4f8ec6c9886d2465b131421231d49cae2ab9)
(br 126
(k 6 9 0x236cb30c1934309364d3e36b923665849994950ca4dd96a5162264ca1a65a855c9492c52111e97949484a4a46364e6268525e9b92f29f1b4993765a95931d)
(k 7 12 0x12903926469a39451a521255271d0531cd3252495484ea46d271119694931888bf106899f63ab107d5099606d3ea84cb8589d2446d0da4de42b98891124c4dd964a9224c498a6e95a56af154244284dbc52a444cb368809b46711711284850954d522cb64d149595732c939b832accc39792b196978938dacc8dd8d1364c863aa5))))
(br 89
(br 86
(k 7 11 0x872bc8e91d578837aa548d91f13079889135095e444ababc41a863a11e9512aa2a6294a562466a837ac2c474ca4d52146e2648d1d80a6c294991d63a2442a32d399069915e96a040eb1d969137aac66afd)
(br 100
(k 7 11 0x36cd50b1572632185855ccba29cc1b521244c71b0b39c6aef19ac7488a3a1226d8c894a8a85047a452b1d1393c63a4aeba6d85bd432cf5488950cb4aa4632ed04bc31c6e929114948c4c404e64a48ea432f46d22af246f51398e9459494997ae50a4dd2915e1953d65c6c44c852bc4f6a6cb8dc854afd)
(k 7 10 0x9142c5097e9b13a0918d9e3358ea944a65a25a957893f17f492546591148d1f192929f97f0b4ebd4969964a5eafd1112c53a24c46e42a58e9072431108f4e8b196c8d1d7a84ed25da0cb52c749f88e974a595bd6162bcf5236989024c4817688ea4c8125ea590995fab9)))
(br 144
(k 7 11 0x1291271d1434bc44095a1a6e2232e1612688a7c952ae65c2e3aa52528892909da1c451d4dbd43d65222c9192624d234ca14958e84f9167a9966552bf48585c877206270b4e8b704ad5e468da16a58e86312ab776842c7445897c750ab901969eb945a95fac90f576911858f5474ed25a265eb357e894a46c34bc444ef0b222445eb3f4d91d444931264189320ea6af12934a3a12283a9bd56ead)
(br 79
(k 7 12 0xb935428572ed0ed8abd476a3a7a9631914a0856498deb0b1ea1e4a5049c54f248bb5723d4429eb23122936aa6c88a3a212a886396a45ea09589cb44787348d1355bd5fa28a78c7448bb42527123d220fa76a468a4441b52b0b78bd4a495e4752344deafd649111e284bd45154a47483bd52a630f222a96a231d25b133d4da0a52da46f10b65285f4a9e68a2272d44483a26f548a6dab35)
(k 7 11 0x11542c569ab450ad34962859aa76cc42c53a489e20914db54b1968ad32418e86b11632315348bb62a87891122c9246b18c88726cad13653078ac4c9ae8d54e98c295221e2b1326ba4e8b126aa6935a8a455a8385bd485a320615899335789011aaf1a285ba332d0c92c66a85c548ca16f13690b464871629b2168c9363556e6320e85a324d880c552d5ba0d231d)))))))
(br 87
(br 94
(br 120
(k 7 11 0x2127a8959aacc84a329312b7aa6a253192c711a296326a9330c2548562d148bbd6429f0a7c862f010c5909263d54559b244d9664841ed3654c9b399272f7ac3c2dd2611a5b9458ca4d2a12b38a4d3626a24c4997e5642c8d9ba1f570c94d6424de8a4de1e7b26e24d369ac6d671d)
(br 126
(br 75
(k 5 8 0x3444991768ab42869b4096268c3c44844c6e4226d3558c742b4894998701)
(br 66
(k 7 12 0x23689096499c43c8e228c84b125212654d670726e82588515db2d68c3c0be38acc9a9dad13c824e3b2111b30e6a2371d499c4a2a12d132a7c9aa5214a792aa812e6424853568ab42cc499029b12640a6aad4687344c45a2e9332c045c9354a40be519092f80c756645d1b20329173212423891b80c7526c9)
(br 57
(k 7 11 0x2249512ca524c25476b44f246a7c4ee2f01252809a24a53718b3b90ab45165229642c92523d62e808898e953568ad21e4f9c48bc044a93e56b44ca4049f2b51a2031d102529eb2914a62c8593811124a9291131d405362248156826b01389a2950713461e26c9380a24ca12a9ac049f20240ab51a29456a4d9213e6489556c842ca6a71094a555a8126a85b44f35d)
(k 5 7 0x2248d08126a79619169511d4051246cb94690140a6c2e51a20249448952e4d13c87ab250293))))
(br 132
(k 6 9 0x44b146296e9b972ad0b362c3c92a6a103194855a2a6730a2b38789a8409450ab395c2c4698a42c3c94ac50c53cd142958b53398b34e8629e5731d)
(br 144
(br 66
(k 7 10 0x23b35294a1a169da0212a5cc2c49a6c44451aa8f2c58e92c2cc59926653891a51488c758a11d44ccb1b4da7c1cca2329120ee35b0cf22944dd15022228ea6d72ad1132e5660cb1d2b4b9468a2acd8ac9)
(k 7 12 0x11240a4ca191a8e91d8095a9b15a6487acd53e7913e64a7418b6126d3e2cc9326d5a2cd453159218a468a29ea9f9aacc4fb0c27e6a4751a2e4c92b56e93101474a2a7cad3291d46a6eba6108d4f89b56885d14a53159215a38a948d13e56a6eba3253a27cc911aad192569bc286954f992226a50929556cd4f27312626cb78e89b8088d3153e24d5a97))
(k 6 9 0x88913a8acc99a269713e44d5a4461e80887d548da23138eb148ea028d15a1cc9344c88d161e12ac5172b716f118e9e48ea563b51127d1d5991d27cc94992b126314e689a8b0f0935b96288c765a9d)))))
(br 104
(br 118
(br 78
(k 5 7 0x4548aa0ccb26c4cc2ad4cbe456271911ba290f45d413250a4ee2afd)
(br 141
(k 6 10 0x3f55ab332454ce64989b13e569226518ac959997450c9a09290c542d05354f9154d4fd316a71318a7e893254a15683fca45c49250cd522c3)
(k 7 11 0x2443165b1945487a2e8a93589bf4888fd4b6268a8316a70f44d1519226cc587c84e7452222149d9ce421873b1861947d4fcd62a444ae92e254a527c7b39c858a21e56993131929dc55fb3721e52843d0219542ad21e9521e649b62a43cad0ca9f22a4be2ec926d0a15311e271523287a2e45e7243d174289f30e2a7f26c32c97aa68332add2329)))
(br 126
(k 5 7 0x11508b9e62aad2428a91b8ba648b93e2048aa2e9d41ac49b8834e91b2762ec9)
(br 122
(k 7 10 0x14a8ac2c732724461208395c2d178aa5a81052a0cc93689ccf52d3250a19496a0490a2aa528a8ab25232907d8a88a94b246525d252649f616093649f44ccb62ef121611558a6c78a730b9494345c51521a1a7c50d1739827e2a296434345d0659c3e229d)
(br 98
(k 6 9 0xf19ac2464c844ad4a204a52466a2449d64c544ea424d4c98a83ecd52d78c5c324da56a124dc9ac6e2a20c42c3c26d02ad968b304ed453dcb502833253b11)
(k 7 10 0x1b420cfe369e27d2865bc44418e21867f9a8f15bc5c4892b9b85b9b491948911f5e30b09aa0c64cde160c39aa17378889b1027f0b7a9913859866d12a16f454099261085a0506598a561a4652ad0c9a18589fc87865b268b1926e5215a4f8cb20d924ed3187d0e223242c4a56599273087cc5620fe87d0ccb5291913ba19fd928322252ace169d)))))
(br 89
(br 98
(br 100
(k 6 7 0x40c5444bf44491af11218e9ea4ac7ecbd1ba2a148a9152a673909214d5e2a524276a2246c42c863a4f48dce43f50b2f8b88aa04a991d3dc6e6a91)
(k 7 12 0x4952d25af51e2454f1514f51211950a8a91778a45033512224248c6e6b1d26a1ce4248445cade21e448a4265097aa679909cc9d8e88d838c753b391539089d206729ac543d66af18ba94455025c896a053a27cad2944554a2150291274ca4f49d4b5e31109f4094a242890e6817e90a272490ca40ab4409ec2a335484ca40a1522ed))
(br 100
(br 126
(k 7 9 0x11d9bc548ecd445d02f50658e945808f540ab426f21237358a89a9c50115b45c84e6a5032cde3a404911ea819488092249c76362450122a812a248c6e6a44c808a214445a4cca24d731d908cb53d2f204b90731fe9e2fc6e2e85)
(k 7 12 0x4d5390e7212162250146e6af1078d7465c86163c40e2f1ab8fd0722e9bb2d1b9ac54101428c3350e70b9088d46489a6f0b22618481a2827c9330d16a218543358aab423a94a353523a26a8185a167223485cac4c617178a895c2c9ac749aa94263578ba35e2f512122e184919ac551a22a8dcd51709a9962a22e899964240a350aed))
(br 86
(br 154
(k 7 11 0x1843d4f67908da88931b14a46932264a54450114a490954cd44f27304ac553252c4de0e8dc5522650c230c2b9ecf210a5148bd5d2d39bf44a90689bd4928122a4dd138d896cdc3dc4cca0b61fcdb1521502a1)
(k 7 12 0x544834545662b0b1431d04dd4249c5423626f51eaa5948650e6a58e88ac2c9b8884da32475fa65284216362165e53cf594a35db211194994a0c242c8539768a6cb55108d2065b4b7a95142e2a0a540ce5fb17))
(k 6 9 0x10b1331109bae8850e70b4c9024843ca4c8146bd43990a2151d4c842a2a525eaa7ca4215271d46bf4275174d848c551a195faed))))
(br 139
(br 98
(br 97
(k 6 9 0x234a50a6950a5909fa222854faac4689152bc48aa42789fa45446bc44bbf6021b4fd2153e5691b29a96bc52281)
(k 7 12 0xb92542c4c92428d5c8b13247a9928d78a2c22c957e8a54e89d244791da64bf5722743c93a26caafd25a2e6426117255921a9a87154089f222952428792281089929439aa95e212b5c93a950b1162957e8779089f2452b5c8c94ed4e3a1354854af112d162fd486a6a1a7c8ca6a8a9593b65a50c76d4e4212f2f7ea05ea8309b5c95620c20c534dae47eaad2a08ca0dfb392de3d4eda9c8454cb741cb50313))
(br 86
(k 7 9 0x1eb4344d0146c3f5069d22a7aae4a1a263f5132e526202fd6181374390bd422739529eafd03d3b68616d6f1541a0423572253433985389865235261da12230ade3ab9418a79153f687291357ec6d8695)
(br 92
(k 7 12 0x20d629509f8a94f4a93a5454f468a7a556e22a910a1ac6538a9229527536ed12f50c48aa247602b0cecca040c9429c551a4291d3b52b3b1629488176d0d364544989364a148a8c942a04298b12445bc05361952695a7bf450d1a192fd092a53438a894d45fa5246d9694390a351611b214b496a423250afd40887a2d131364b52f54e1e3b63a7321e2de3a4fa4c58d53948b17ea0d2af5)
(k 7 11 0x91274618834abc46589f29943418a196e8332d4b1521e3f840a0d222ad29102918a88350c5bcb53a2869b13e40a0c43ce654cb750d069578bd4226814693a2942ae72488a1bd506816585594ca98ab808972c87aa769aaad3e73122c315350e52834abf4458ed3d44ec55061da7a8a57ed4c46935215fa7aa0596c9))))
(br 144
(br 98
(k 7 11 0x3ca0d5621f53399e2a50a54192311153878c348bb40fd288513caadda1cd4a1851b1d13b50d53398768ed46a769b8988884ec7592769ec5299276cbc528529733b648f513ab9296221934576d0d0629452c7410b553c4ba56c449785f8dbb5869f192122a5122c98e9da1228ebb65a46c8ecb6661728d05d78a94a2972c90ba52c44878a9a05ea1e4c9a2bb6868b)
(k 7 10 0x9f0959488511a9f11354d6e22d26958ebf44f902244459028315344d269f4684fa762226449a363af50cb19715528a9a76a522a1274f42ae5fa22c8344d152148a90acb76b24468792056e205112522e48125261a9add063b52f54c5bc748d49873276810fd40a0c3b4d24c8735293b409e4184e68d61943276c32c6324eda18c94988d9e5867f10a184854988125e8da6e7361a34a1a6d3ead))
(br 149
(k 7 10 0xf53142e4c97a94a2531526b1d5688aa048aa12b122ac929452c758a830f55c9152031d56a4c2b45693158a0c56a4e2a46416f5341927157a8514f1628c5102ad2c45b95aa58a8b922ab11e2a57aa0e1614c2c4f19a8f1528a51732d0b15cc556e831155ca4e3a95)
(k 7 10 0x26c4dc74969e2f50a650d3611d24a5455a1506fd1397a8a58ab240fe838a9452344091546cf27f6184ee2a89a0489c05faad11d514c223455a24b184820e6e8d937899fc409934542840b0d2220c52b0de2c5)))))))
(br 78
(br 89
(br 122
(br 77
(k 7 11 0x244a092da3ac4bd08da3897d7494d1eaad1102444ed68895bc5621e2815ed24409425042c97b4b22b4727ea3d74afa174958c948ea524fd4b8b9265b8aea8eb12b51f1317a5243f99562951418b8571fe561232917a469173ad04ed2a887c5d110b196a2e1e47f49c76ba0ea5314a3a9627f2dc52517b6a3e8eb9)
(br 57
(k 7 9 0x3b51108e81147788a0a5f0f40af499a1e4a67e11d96bc62eb11325e890cbc91afe2212349247218eb1497a3a2945e8ad9489fa0a062e2e4ad11ad12f4aa91da0ac646fd0bd294813c91a1a2a524a978fd94a042b67f23b78812b43caf44e64694b44ce4a44a5fa812523c68298a962f0b)
(br 137
(k 6 11 0x5bd2d1a2999962356e930b18c9fa6292d11a77658aeac4ad3f51e5b1da5292240929588ad498409db414a65a2162e32da27f242509110b74cc745bbb5223f5722431d4458a4a511282a53b5a267)
(br 47
(k 7 9 0x969ec76a0c7e97a68a4c7896e475fa20488b46162227b222816299c629fa294a4c46168b2222bb1197939858a5962918b917455190cf0b958b73f50b12290b143093378af43d916257153c4feb18ed3c99a562fc345fa679183c5627b1fcc512540bf62f63)
(br 167
(k 6 9 0x11145c3f8b145c741fd626288eb1422c7f5bac523490f25e962950ed9c8b18e91711b1d216d10feb148b2c3391e14a889b47518a7e99d164451d0b148c5c8bc2cfeb9)
(k 7 12 0x1ec8309ea82a4caf262227917265a58889e4a49a2ae90a652228ebc66667052994bf859fa52d2b5b9414451d62a2c20c479066296f0991a528e87f4a448e931d17b255f87b0bd4754191bf49992b8eb14ce1627b22a7f23aa0a42c5252a0bf62f63))))))
(br 92
(br 77
(k 6 9 0xbd4a4ed14a3c57b1d0fd4750a22c90a357a50c5c22cd21a57a1cc7f589112f4ed3a889a628ec8c454eab7142ed46cb45e8fd45652889da242750e24297c454f1aaa4a8f8e89e3b478c74fe93)
(br 167
(k 6 10 0x222c51628581e54a6716291948b142e23150659272948bf41d526398a1234feed11a195110cab7458328a78316e50848994a1768a66322f0b3f8779d45b916338593fc547ea15271d)
(k 7 12 0x4743a91d5e9e43aa844587fb190b3f4ef3987522c7f23b0b03fa7e2a4451313f157688b1478a9e27f8ebbc25b11a288314a8b0d27f8eb1432d4a5ebf6c2651da14b098e9638a8bd858bd116418ff1d62cac629fa20dda08b62caca4d2e3a20c67b1911524e707)))
(br 82
(k 7 9 0x21f5d98a3b111fa1199cc5e3acb08ba44458e7218e8778bf909cc8ec54f188b142529308385b2d118a844e428d13965a271976b44474475fa79428409a3090715f8f31d398bf1948c9de5b9e48c9c5e2bd)
(br 77
(k 7 9 0x4b45fc44fd2227e83aa35dad122276ab44b5624ac92c8d7a24c929df2d88c242848ba472d58a2243d7a43c3a92246b44ad76c4c4a9de53c2bc4d4248491122694458a16f173bc85d2495588953bc215260eb455f9c488a8eb12844abc57b1d)
(k 7 11 0x214cb2f4a497b1d1a25688ea34996289f4757b2317a568752f5de2246922690877c865a9962c444556225a524d2c5888ad31432dfa8aac4216d125ab18aca5113b6261fa3f9de934448aa843be8a4452a2562ab716e0cab765a22234b7a491132d2ab11494ca4632c1fe92695b8a4a429988b163a91)))))
(br 94
(br 77
(br 142
(k 6 10 0x38a9425e32849e216e952fe42075355e2b7295df3328a285119684bade43132aa9e92e214abbc45c92a97958a2a4297a48fd2232d515df230e62325b7888513c479cc4ceaaf15c94293)
(k 7 11 0x1ab114652d28296a32fd25a919ab0912d28b25485724648cc85ea42ca4a5aa2a4b2384cac388aacb5722829088b073a1cfe22b9a28a0c94a0a322872f0bf9fcce2345232f10f15bcb79e28b25c979ce87217a888ccc938492124296ca6270f))
(br 73
(k 7 12 0xd50f12dc2dbbd431d11d508e709142242b73f4c243d21475432dc99c65e225cf1438d139bd4484f15f8c9479a21fb4113e2fe3a73047c663af138a94a2a5292a4210a496ba4bc848e9eaf14692d25745474789c45163a90a122232d42696242f528e99c75e2755b888cb42da660eaa112e3990b11a2c75de13e25e8564c85fab9)
(br 101
(k 6 9 0xb91338cbd51309d87388bd5094587a90b849cd134bc3c3f5723f626c9078a1d6e1de874b8a5324b731842a3ca991129a5e263c4b11df1112e5fa9447b24e71d)
(k 7 10 0xa1064c84f13163aa50b7969fa10afda7830943294848799311a287e98ac92dc8896e0cac92dd7f332364bc8e3ab924225cf18c919287212c53e18c3796273878b74cc90c8e3af510b9585296f0b16f1187844ade3a3f492a5a25e8b2b0aa1fa734bc764709))))
(br 104
(k 7 12 0x4d926f50ed428717a86a9da41deb6d0d58dbbd261cc8ca4d96a504b622d58492635536ad2264b612222831073b11e45906cb088a0e162327391c243f92e65c4c43d2e464426ae3dcb50648d132d894c4d429b8a84d99713247097e89b13644441d7617311110cb8794341c2e6294c548788ba0d0f4dcb410723a0bf5eab1)
(br 119
(br 92
(br 73
(k 7 13 0x12309f3f8672b49f90923291094fc441231711b159485562e9da272164bf498a2e4b62688898923554e4a2a632b8abb4649165853e4448aa848aa44f12292360d3317e32475298913242999cca8b0be89a769f908484f142d9432c67399114852e3a90a78d540ca7325e42a509e2d8a64dc7ed25da55d4f0ea78d1cff152c81a434d5cde64c8424689c84de3cc44a13c52b1d)
(k 7 11 0x8bbf4858a52de53153b4298ed5fa9f111da7ecec768a14ee3b3325a7e885a294d2be42d1462a7242a2b498e8fd1458ec467723252889fa445474ec428b796ccc214a18b8b74465b1311b14d7e0b24a9a65b238e86922aa125b1176a6c2dcc98e9da31876afce6cb))
(br 88
(k 6 8 0x226d509b998a11e250b567284c7441911848cb20c21c9ba4c8e3a26c94a86271508d3267626641c7596fd)
(br 86
(k 6 10 0x19293444a10bf49a449185093d269b2527ea2a9683263a9326e42488c9509234a48e98b211aa2ad8b2d88c4c284b724e3a454484e641b162309)
(k 7 11 0x11b1e232c938aa22a50935289185949c6d371d0ea4894a32c1a4a1446469b0bf4884f4da4e3a0a124d229b89adc1967324d7e126b744dda17e9144c5f99632c8590a95fac911d658c94b42427388c25562ac83212909cc325564bd0711222849218eb2d4ac5))))
(br 139
(br 92
(br 69
(k 7 11 0x4ca232d162525216490f21e48d562315222ed106468ca48592fd0b14a5110e62c4a6c924e2a2444a5964292149b25fb4f25243e2254d921612fc54bf2dc9b76cc4294526364bbf4c52dea63f5271d0938e92da08fd94896a434111b29444ed2a858bf4a1a6c7ea425290f3f5214c92d2e28424e3a6916eb11621a5e254d4390a96baf5)
(k 5 9 0x50cfd22a7a8a9a869dc85fa9303f562f5418174e650d4941ac4851a5361e29b1e2b73f52695))
(br 122
(k 7 11 0x286f122626de2b704da2d6e444f148441a2c20d1396a423c6228155b1444c83408934aab498923889318e88311a919491913626d16b79685091e8b0e6950aec9686a495d12287d25021ec6314d2a9b0be50c95053aba0536837889192e8b136658b0ca54141a0412f1d07317e8e83a0a55fab1)
(k 7 11 0x812dadcad04a9072d6a9430b6838aac41cccb19683589da106cb6a826e2a26dfab104799715196fd589cc939da945b962528bf2b48c9fa2559252ac4e6324ad19652936b1418b72b5271d1da7e840bf452c858a35426d8a6aa056e14296b54256721069596996fd5891d4844d96e62cb43267296bf55b13)))
(br 144
(br 92
(k 7 11 0x969a4cb5b899adc37bf5271d1060d23ad0d362371d2b5271111d49b2462a5a25ca5287117a88a9eb432522375f11b2fd4d3b8e992fd49a7c41dea0f545657234c90b528a52768d29efd12ef59490b3f59214f4b9934314a64b1448d2e48ef62baa51d49fa1bd62218aa517ec92dc18a67529924b56e3f57f3309b8d85f8fd7a9cc9b4bc8c25d6e46c12e9e977ea4e3a8b)
(k 6 10 0x20e8ca562a7eaac19649c545099649c752ab729427e224744c903117a9363d48eb2d6e08350e227a9968b52b14475113258a3d434a6c9316e8eb252aad))
(k 7 10 0xad1198e8878fe837aac424e2a10f41ac5ea85ae45586a902f52e4a541b1425315588c51364894249adc318488a13ec56168cac63a21687b5499878a6cfe2ac78a6cc64550b1223fc6506b17a8c50b17aadc8598a830ed456863b478c765a428ed1d4913c44a68696ac5ea9b1da1e4a15ba4d7295)))))))
(br 94
(k 7 11 0x2034f12b85877cbd338884fa027391c2417333a785bae4a7a550e4645892a5cc2ce628596284a296eb949c7487888c3c85c76669199632cb949bd429492779724cc88d0c99a5eb987850ccc9524621666b98e909476029b25e8ca6a8e89f22f010a19ac74da4644be168ca7c2866b1da290127c80a6c808a7c2c9b8ea8642c3)
(br 98
(k 6 9 0xa7c4496a22779a309053e5a915894a26a6acb41f54b114f9a2c322222c9b1621f46d52a0c41b0e2e1cc8314ac34f88ba95a2f5)
(k 7 10 0x5c986a11215c9871111661a222232127c950e6b9a224dd3348526ef5cc745291a4f8a7c752a234a7c741fd069aa7c2465a254c38e90f2451b175891745452afc9186d2362eb768bd44d893528254a58ebbc12d4dc5dea84b456e08726d119a91177c7445e5a25499cd63af5588a1031a866a9f11552b4586d5))))))))))
(br 101
(br 120
(br 94
(br 142
(br 97
(k 7 11 0x13543926a10652026d0de5553f9a8da7550a5c10b5586a2224d1110b359d92726c214e3358d9354dcef85a8c4b916405262aa9310136a42972428b1264b93d404e28588b9b9966a0973d4283890b3d6a89fa5c99a4c1bcff459354b90d2673d4dd1949d4ceaa9)
(br 153
(k 7 14 0x19243d0d0eb192fd6e11f0d1331949d9443d0b5c8934dd545097e4db542ce8e11e5b2fe2249bd42dc5b8de9b1ea8f21e7a92a1370f42d55722e4870613aa6d429706f4d89b10e4da4d42c10973f8214e246c350b4650e0de7f23446a5dea4d93524d0b425dea3065478fa1d449d55724f49a99449a144b8ded51d536a9)
(br 132
(k 7 11 0x13526e515534d44e952ef9ea4ca309ba1c4d9673f7f93d5b851a5d379ac2c4ee1a2dc3f8b74ba6e7e09b328fa4ba668a26ca925d0a6a8990da3a8973ea848ca6e3faa66af314607551bbc9306951bfe8a42c51a6ca96a8519424ba1c58952519f66b2b)
(k 7 12 0x4647fcdc2a45fa8dff2b13b3fe6e06f4aa6a54bfe568b1e6518f38881a6baa31662a6a71b3cdfe177531ea11eff42c875dacc26d5226d76f32165da8d3225d53152f30ef8da564ad3544616a33ed3c0eb350eaef8d854935439371b86897135368fea924e24e36a3808972a4f523679a6e1e26a4a8b328deb11324b71622c45f1d5462a477a8e22649f61741))))
(br 122
(k 7 12 0x12910f1464e8aea8d632b21e5da64c38cbfc1439faba26d2f2f04da2c99a1c842335d4e94733878a364826e43435dc4443d3625494a56995d84c9cc88cccc34b859cacbb2330f10288ccd3a132c90bb9ac645d993292ba1f484c3d021291d4fa30a04c94bcad470b)
(br 132
(k 7 10 0xd54d4a380c9c9ec3d331359384b8a35dcd6330b1379683fcb53d1375492f359390d514c51335492f4d899aa587358cbcc2a44d9ff2d628a34b5aa1e65b42c5192e870f34b885bcd335490b519f66b2b)
(k 7 12 0x9a9472b21b01222f30a95149dcae1a16e64c361622c951e74512ec588ae425e1612e51c2cea25d191524bc346281be66c5459355152f117991b80b0c46d110d2a2c85aa1cca311b464aabb0bb2aa2c3ce227d2222ec8b8cd3c4641f66f0b5db44465215491b51b0e6a3ccd5143458b354c951667fa7c6c5d9e62a6bb28a9abcd33191e651b0e5aff))))
(br 106
(br 84
(br 142
(k 7 11 0x4fd3343c2dcca244af9b8af4b93f87a2c28c93329358593f8793d4dd3f4adfe99146256ff42ea643d0b4ade62c4d726e666f26e3cd331af379f8b0865acaaa9128e570926e0c665216888fe999c67a1bcab217550de5598d120ee4d10b3d90899a6f0b77865111999bc37a6c4f47522616ab2664c47585a5e7ec3)
(br 132
(k 5 9 0xd73ce9b2726f1513779cb45d93f445359981950237d341b586d10db3579c944e8d73fe5b2b)
(k 7 10 0x238df2513d37c841e66f30e621873d48c2c989e66b851cf5fe35c0e6d1a18d179a56ff92c3c4c9a22ec4ba62f34d90f25e9111a4592b4c8def3578ac9268b0def36b845a169135c97a4a23662f361c547f90f578a1a66556b93307f9af3796a2d2225a113339e9541958a4d53f448328d6389125d9ea458711)))
(br 104
(k 7 10 0x1f49d43c4ec2c8590b619257fa84b710b4c8849fe9b1ea485ff0b4eaec848bb2841bcfa2ea44a3a762a1ff432de1e061a444a5212ea0d433d21e5092a0df29455227d10f3d902399462128141a7616af)
(k 7 10 0x48abc1b536468711fe8d57a641ff3d47493a864d974879fe8d57a84889fe26d761435f9649b5ba741369d5b84da169d5d8a1c4479a870f23b0b578bb28c57c7446851bfd8b0f26a7a8a3265338ec2e569508da8ca12c63a16327146d716229eb18dc74c38a8b12371d236d730e221321332c8daa35896f1d1228eb0e16ef)))
(br 98
(k 7 11 0x1213bc28e4a80acc2cdff0f1eb0b0c37f854b0c7d858518c359bfc61c2d1b352164b5fe24aff599de4543ecd41f4918ad34849190a395c25ff2d54ac47f8909bc7d85b2496857a045c95ec9458a30b136a5a9113343c92cfcd220cff3d5029d598409095890b4ccde27e969bc96a7a8161a447f875496130f061cb67e244859f4244dec39abcd522c464922b9123090a348b0ddf11)
(br 122
(br 104
(k 6 11 0x2545d9f4599769d16646992ff02e8fa910fa992555e086a146d1f656992345997e4a91ac9518ff2348117646841accbf40ca53b0b)
(br 100
(k 6 8 0x42c2aca385c742351d8aa224761e13527f1d4291a9985acc5794628d2a12ab13e8a34591d0b35d95e51c2d3230446a8e670d)
(br 96
(k 5 9 0x2c42666f58c7437826caf09d3eaaca3a0cad022149d2563b0d)
(k 7 11 0x99c651513a5dc2d0f11a4ad0f3e9434a8955d80fb2b85a05462830b04dc7623334ec344090f42d2a3fc85a1e814691143c8e896abb192830f7fcac1567f88ccca0a1243e670b4eacc2745ba648d8e93350e2242c0df0b95c7422d3a27666a1c452a2c49912a24d3213a9345986276671d1334590b4cd2b118692b0939396f1d13b111338e84eac48d1069995c2d66b9))))
(br 134
(br 74
(k 7 9 0xb111a49c8583ea0de74558abc9a99226d620fea2a66b188b5c1214da56f3a0825e172b6484583a933455d9e69b88ae44990b0dea9958a913a934d9820b29d648a291987a2c46cf34da57252363290b3b91b4d90b4d657412323e9822cc9b54ccd631d)
(k 7 11 0x266b9115689335cb2464c9c929922c4a0a6422e2ac95c8b90a926e66b1325ae12f4ac9bc66b24096eb184bcc93899a4f255cc444588b6488896f330b799a13550b7848bf1168f0bf49d5666b93a90951c5566660a4d0a24e77ac54105fa6ca999c4443c3a9fd7293026d16bf99ade4b1d))
(k 7 11 0x1ae8eac4c9079a2e22444f34c8428b779a2d932110921295bcd622c48b2641fc3fa4e57098e85cc3d2188aa48891a4750b4c82d93292c9c92a56b9252d72570958acc084cad271d0ea287214cc457225697c246bca493c4495c7562ef0b32be5208385abd92d1))))))
(br 100
(br 78
(br 104
(k 7 11 0x4544bd0b8aaec22a76c650b07d76bf5771304ae321ce4f455890b5d88caedda127a2c653921a8ca4222e3689aedfaff1455f831c9c49d063a8fb395891942c4650b4791942d06b18aa9449cb1a289da4e4e562831f54a14589a1b27465da44d270c63d8633b91741d0c44c87cc4ee14b1741c2e2a12d42c4d1528a42bfc8ac2c58c5dfaaf)
(br 139
(k 7 13 0x1728e8ff8685bbfc0e71d55a44b976a54475465c8c12c4af0bf58ae61a2842dd2a4667291305da484c1204b11462c516692bc0b745c9d1d32a44309534592258ae5fb552168c9de22c3b8ef3eb061a52d394f5410ef609f458a2dfaa510f21642244419333bc863a18c8328c5597a40c4e5a0835c94152c849115657a05fac51062c4a51264c47eac6a625f4b2c686b9458b72c43990649ae52b15)
(br 118
(k 6 10 0x16f1d44c272b72ed231917220c5bd2cf348c54214f37f8bf8a83cdff192ac25e26b74ac847e890bfe3216f4546496bf44aa8a2decb2189af447636ef1ae454b21728d242b7465e70d)
(br 69
(k 7 11 0x90bfc5cc4425aef48622c50a12ba8da67115e9de28d5318b3390c7446d1d778a50659bc748dbfe42fd093ae562489434ec54e3a85093ae4d7aebce43151ae2ec7fadca5093cacbf90a22b92c85fc449da949994b1d143aebfd6216eb916ea1a5617652cde32ff35de70d)
(k 7 13 0x3f41de266b87ea4d72bd11d15f4532858b5cb93ac3442d117782369785b1fe56b1256f3a2c2c1772b4aadc8da52fd0b16ba261dcb10818596ef3a28589dc85a4f2b4a8ef52cce1a7d0a5b08b97982dde7454091110b90c741cd4b0d7791d434316832d0650f332cfc77a2c445291d6292d4750a79c857a99)))))
(br 96
(br 118
(k 6 8 0xff3bc7faf43fd1a244da40935102ff3d57aa31133f5022267d1fe89a45f277aac4d51a86844e6a8527a26b133ba35f2af)
(br 139
(k 7 12 0x7d0815191557bf425546bd0a320d1a1464bcac57653198e8831573b7e8a312f2b4642fce693bbc7fa264d4ef3f67677869131cc9708c9bd1ea308a3f5198ea4d7aa51224cce622a930911b485a327325d2a25c735ea3d4a12e8157886a3a950814792abd5188a92ea50fa297357ea0556f5)
(k 7 13 0x2f43fcd74a88e92128e767fd754523a7f9b54b0d15e5e8bd3bd4afd17a294589469586bd44ae167a8ef7e8950e6254774ba961a44cd723a7aa8c3f41ce770d948fd8ea957b33052bbdfa475ea1294aa6b1d12712f0b8ea957a254f50779c87794a942c52a4f439ac4ae9fb29528a512ab17ad061a7d)))
(br 87
(br 98
(k 7 10 0x912a63f6671d3b45194f31820cde4e52d52cc6915c844e427ea5c4f4ed9091396897232837ea45031708b9db1b3fd1a2427ea2d4a47488a3a8b077468418ef2d3f503170ff44e428bbb522b3036a247e9da851378aa354643d132044491a44d0b214548da2699bf52ef9)
(br 82
(k 7 11 0x54cc646d1b152669d8773d501a0a32fd0da46899c9c80a363a1af2946c4f6a6ff7ec844888d21699909ea47494a368d12197a3a85a642465e52e37178a8a1c3c8ba668da2dfab313249c6d45850a2c404b136c5e2a13b3b92f170a0cee02125628b7ec348590b8693d2868b88520e166d4362ad1)
(br 118
(k 7 11 0x1ee2616f137ca2e910f903db46273548bf412725e27213f445d13408ca919a917435ea151599844d5665ca4446d1622719195661952246cb9434daa18aa3434426e91599a2fd8d88daccf90a19b89928686d18a865284fd121454ca7aa347ebe4243350f99aa44c64b5fad1899273f4419428d0c6244a146d2e2e85)
(br 122
(k 7 8 0x318633f50244d171fb0b68a4448887c2d320c72d0b140bf62e1fb13454969fb1707ea05224cc2da2851194550f458ff455320977ed061a184b12047f97291171488915ca1b1510220c8aa2c81488814bbf62e8d)
(k 7 9 0x77998913e916f929e2052e2870f0de409575548c5c8d9fe4d52d899159b89ea0490bfd22d11337c8fa1f290a14434f99dc548dcd51649d3529f1508132a1420e7a117153285cc54ee8ca4422c53a794310b133ba5e2e8d)))))
(br 93
(br 118
(k 7 10 0x68a452145444d2290848c662a1b48e9ff2110646cf37f8710f64789a452ab31663f44090aff3d57a22af54a91b44c9523689b448d895c65fe2327189be522a31724743ac64388953456f13031cd5272de5644e320c72768c5522a1)
(k 7 12 0x13287132b91f44881b47377a64406a677a2e424ac979278ea168cacc2032b4864e8ca2e2a22c990ef459b442cda49d171586a94465fe859158ea1a23a8ca1699599153fd1107d4895d4ac2da2f516e7f889cb480c750a4744a90aff13247516a590af42f48597ad151894af449bbc2371d779f4464a9a434f8d84866ea7c6e3a237537fa2d4afd))
(br 94
(k 7 9 0x31462bfc2a88d9a98a8e8a299495315fe1173531485917629e54b21236958ed10162c762642d1d5282fd1790c742aa3b2d7fa144b4817683099430a02858e81a5da8126e4dcca5fa15fe1ac94aa26122ed122e94a05ea0858e88f2162e6f11e32a2d4afd)
(br 98
(k 7 10 0x1ea52a37172543f5fef91327689bbf4afa6e858e92742d173b48a8e647c75221231d2648aa4e485153f51f17528ed1164cd538b9da8f7a85f0c242a3c4764215c8796a647e8734892123b2d42bb5feb3)
(br 82
(k 6 9 0x1bc6d8ec848bc5423dfa86a2c87a1a8a94143dfa4748ac348ea1a4a5178aa3415dfe15e6624eafd4e36fd45842e3b212a68ea17154cacc4a6168690d24e8893b859b62ad1)
(br 122
(k 7 9 0x85117428ed45d229511a4088d8687ec5c7ec2c858fd8ba35a2bf042bf62e11e3f4be8545810647c5e5a7ea15a2b1135489152452a1137f8ff48cb499873107278b9a2fd2624891758c551a12b94c54469fa50cbf172bf1322e6885fa0abf0b07f7fc3d0ab3)
(k 7 10 0x1cc95b5c45d66688f9113173456247445bfc913446888b7fafc3fd1d4391734522214ac9228ea2daeb346bf44890a1f2854088e8aad723a3e51d8ca452a0e6232ff9ca4446bf46ba6b151fa6b8afc6dfe0d143d7e26855988d2157eed)))))))))
(br 95
(br 84
(br 94
(br 97
(k 6 10 0x1fe52c2c7f8a325e2e3fc38a33170fa529730b9c9d44362e554a58dc049a93590a5a4853392bcc444ca22d2521475295721fd334861a1463f91145d544690a3aa6afd0eea58d8a322dff1d)
(k 7 11 0x1014450b26aaaa324e8a14861a1d43f5466f8dc749b88ec35364349b9027d519333993708f25e667324a4cd2b86a6de7091e643c45c64e64757108b3ac6546ff1418e933484fd2672d1333ac76ca22d1712786ccc999333793345c76aa07f3aa1f4305385ccc4d9214cd1ef392ae4a5aaa1e933266f38c92e21743216232738eccc8ebcd362331722f531198bd04426b68cc2c389215050a3ec7546a5))
(br 82
(k 7 11 0x39d4ca330d110ab61846b04ab51c2c26e56f31869987fa1679d343ce6f351179d9431472b7fd058250c689332b49c99c2479902c38cc34187358d8a31474321f3330e2e2ec8bc3e16fd1e6998de6187d4b8731e6998f51e2668f10139a35561cc7d0e679a668f588469cc4cd0b090a32146d4791a6f11a1fa7310d39ccca3a09f5831d)
(k 7 9 0x88ae424ab179c2450ce626de6ff07f215623ac741e69b588f3888a99ccf38ec5445c4cceb1d3fc1cd222adfe61a15624740e75324b338eae45c9433987d51bfc9a89aa46b22acb92461651d397f8b93fd1b8eb0d1afd)))
(br 96
(br 82
(br 104
(k 6 9 0x87c5c87c2ca9857948a326e8ca0e1715051c2cce252a38781cd1b3b1ea2367693c5c4ee730b4192b103194a5e70d133083a0cac286733ce768d1072786a2aed)
(k 7 11 0x8343ced10911eff8c884c5cff7e8731e6ff12139ced1a1cc95a1e42d76a312549c6f859393d50949e2e83212f3266958ff46a4eed40c34434fa9989bc561620273133849535064ea3050666739d90d3ea0e2e1099da0c5550717093c350941ccc1074184caddaef))
(k 7 11 0x2c4d10b91e6ff4690906d39bfd628ec343bd62172ef0ab24a31a8dfef93451afd23a2449d11d2053b0d58bd40a13e87f46ae45cbbcd18a8a0cae1212b5da6ea113650a1455955505029d23a28cf37f83bccd155ca361a27499aaca11723fc36ae51a172752867e8b946a0d1d4ed562eed))
(br 78
(br 104
(br 82
(k 7 12 0x454908f31070bbe893c25154869ad51e628c90a0eab1121e2361a3bc6ac9e12256ef129a9c9e2b7111784a4226c8ba34519070b92818e43110a0a0e431714627f3149492ce5070b7ad6c86838d54aaa1f118a911555416ad140b28d868f38886ad2d558abb426d024e47349c79c261a0f37fce5da42e2b19)
(br 122
(k 6 10 0x11522aed445172230f22249dda126a1c450f6aaec43c7f4189b1170cb254b61e731fe1fe228ba0e861363f5071744666b11112644961eaaac5061259ca05470b)
(k 7 11 0x12942c49a16d51da7e90d4687ea2b1728699c45623f51585849c545dc45aa03fd1d63153b4146a1aee22d598a6c42d7a20d0b44486bcd6245c95bcc4955540c2dab090f34d88d07d3aac5211630909b58d161a127a2c3521465da143233533985c517a1c953141ac5fa245452871112b85a4f0911a49c85aaff)))
(br 94
(br 121
(k 6 8 0x23aa528a8e90f42d11928992172590ae44e52b9284d984993b642ff24a528a5858a510239c956e49486ccc9692d92cfc8ccad3709)
(k 7 11 0x186671123288bb41cdfe5c8b17ec5c86941233337694346dfe3d4a58588dbfc92c2c7f94a5cc5ceb39216528ed42d723b48ca2c9309b50a3290a8dfe282a384cac22e889cca0a4d724cd2124b0b45dea1cc204858b932a324c285112c6868b7f93b09b88ccc4d9470b84c3c425533991112e4dadc5b875889ce66099a39c44da85460a5a666588ae44c91671285271d))
(br 106
(k 7 11 0x1ea50d3711267092a6ff2662c4589d491938ed162ffa18f547543213332456e1cc4dcc41cd2327143319433990651bfcaaa1e96bd44ce4e85c2503171da14a48c9e2e242a58589da9493a462209188a43554b63aef)
(br 88
(k 7 11 0x1228896e11a8350d337a93350dfa8b25a4693b1074328e88ccdea3f51920d4a848731fa837f93345c348faa2bfca506199bd49da6679c2502286634a4a988cc5e875910f399153d6528eadc2ee8699c4443c7ea0e86ff45c344d9fa26e3a22c9b31842d174462a9122e4fe169d8fd99a6c8b8655551984a9506ef)
(k 7 10 0x4694a42cf34cc85111264444cd6e86c74ea5045bc75321430d17687a2224e3b213488acc4a12e291434474b25b9ff2146a2c8590d13315949158887310a4c8ea5b94b331215d9154888a9fa654b44cd1684d54b2938e90d09395c5450c74a1c45daef)))))
(br 93
(k 6 7 0x3d4a1036a85dab907e90ad17aac426d0226d0b68840c3448be572136d158b545c9621db2127679c25021fa84a0c484fd49ae5dea5)
(br 94
(k 7 12 0x1f43ab0c22c81235fe4f63a1fe9b8789ac74a58087fbd4a51eb0f3cc847f896c34ea8e91d0beff878a0c5d1d2944693baaa5aff80a145651d619217f8619c4d17a8c313738bfd0a2028521e7952bf445e1e8e90f24e42c067610b1d0973e90a40c3e16136812949a879529ab2714a3b4fa9728a6a9841019ad052d2ca165709)
(k 7 12 0xff109869094b62e810c32451a3f92d455368b23a4892d45586ef1da214ed9092b3b61209a76c847693b9aa17098b8399273c859429013b4db211231577a9440a3a24240a15fe10aef22c4e50a816187ca428d47522a103791a916a88a98643d1548b544450b87bd5323b42aad59c895a2e85a0e1a4a47ac2e1e852aa3b4db150694661a8892b6a937356170922e8589ca1e8d6a86d8aa454ad1))))))
(br 135
(br 104
(br 106
(k 7 11 0x152424f5859093d57aa309d1eaa385952bb07354adc455323fd4220c92bfc5093b112224353d276424462a71a184a9435d122215433d01ed7539aa899212813c9429d8584ba941e506a107996a542849da0e5a915b83dccc8492e7344d52af)
(br 122
(k 7 11 0x5e8855892d46a8c3054a4cd7a970bd2c5367e8b12cd1a9d1462c4a5578acac44e4c1aca82a51e44c6de9ca353b0b09d52892d0cfd588f2272b346bfc22aaf25d4a3e97a1e53307b57976575622bd2e204b32ecbd3cd0cae97650e2a167153cc2d3b11)
(br 94
(k 6 10 0x1364b8ac94a9d9289d968c13f5f20a54e869204a560c9442cb653131665181021d623254e8f386a6d42444295e72f4bc24468aca353660892a6d76ff)
(k 7 10 0xa2c45291622c42644c506b1a1abe2250d3b2aa2bcc19dc2c9752a74236528493b26428683acac55e282991668d07d9ca124668ab17f93309d419473b054cbeb2f313a5489d2a4c1a0bfc579194e846c4c579473b60ca54b0d0b37f89d092d653b0b12a495194ebfc495312a5fe8d5882de267f88146cff1033757a55f2fd))))
(br 94
(br 75
(br 107
(k 6 13 0x216a9085c94d554d0c081929ab0b1aaf9183290d5549ced6528d588ccc8c9f28ec4c0d554c44f9a18225528b13a7799854be48cca65693)
(br 137
(k 6 10 0x504516832d27e242a0a74ef2512b2574113a60cce1a2741ecc2528fac192ca41f5824cdfaf91fa5489b51c6f24cb73083aaa54257c4d98b672a499908611f5831d)
(k 7 11 0x1ab0b2563b87d1de3aa510b95a662130bb1bd424e66799111e72112b84aa6c6b9242153114045293a771e73d5c886c75170d55496e62c441aa7754a32f3149b3a5e4667e9bc2e12109a090988a429d7a9cc3d68644460c740fb0ba291d86c245cbd66610b40bd445e1b09519211414ce1b1d25e5150d9fc25e69b)))
(br 80
(br 84
(k 6 9 0x35c96a3a9b0934363a136459271d6b81d4fe9b22e8ea4c8b5cd54899fe23a89a4d721fe8ea4dae2230935cb9216ff236328a33ac75372513d4ad264cd25475aed5)
(k 7 12 0x8e9fea2a6c1fe9b9cc245191622c935c87b0ce936b95d1138493350d174522e1fe12750ea50c9323b131ae3d986ba426962042fbccd70fe519d673254da74529ae272ff51945294a3c9536c10c1424fa22d4a037c46868b1091be32936b849d14a29824ed0479a2c475fe4ad13a292f2061b091fe8487d608811e68b4ec9536bb))
(br 70
(k 7 11 0xd73d47a8b949830a6d6f4108b7f9ea23a7a984734e536b10b9798b945c8b4dc843786f1f6264e50112d4950a28717495fb5106734895a76571bd37217f83791d30bf440c8440ce5eaa307d08ec96729b51b0424a7d7f925475ae22c0b2772565f92a4d72a9)
(k 7 12 0x13222d0952aec077a2a5a7aa651724288885a14a507385bd50309598b71ae529197aa64529fe3f5eb170ca3bc25269d079a943550d79c24d73fd161096ab5c97a9435e5e4353d4cdaab949aa49ea5615195be6264ac9ea32959175d256a1c5dfe42ca0a227d8490b0e71713b8bc8490c45eaa3))))
(br 106
(br 84
(br 149
(k 6 10 0x8bc553b2bc49ae42646fa6c4c5651649886a5b414cdf285b5c1423b89537abcc64592619c5f1bd46ff216277211165192f1b5264bd055186a5b09)
(br 139
(k 5 6 0x224b0c3417e628ecf4578af9d83babc737fd0c4742fced4a849fea3)
(k 7 12 0x4540df13a08894f6671d0ee8ea267f9af2511d44d253286baac97448f344cef090f350d1644d371e6899961224c84a4a9bbcc2e4a545925989af431762355e55c4cee13b42ca324d336350e7b2126e89931a686b8af9ba63739683fcd7a1a2c6ba645c9116bcce7af90ff426a22671d286c21167fd0c8ecce7a1273b50c2355e4995713039a5d722274750c4091b3b57bccef0d)))
(br 124
(k 6 8 0x18a0f31718c1e66679a2e7a1228d13146b1444d1a85a64ee2670b1060c2831bd42b711546b1656af)
(br 134
(k 6 10 0x276798a108b8a9c6860ff3787779c845088b908a19ca1422e767992f45e871546abc97aec22d4a4244cd4a8b2555eb7)
(k 7 12 0x2dd0b4b43150b4ec9450cf54ad5e28c62a449d92895abcbb4c93b4ac6b8529dd5e2baaf7a8772c29ecec296ba4ebd6234309ed0d5ef345c841cd6e424ff1023bcec212813bc2c206123150b7accc10b3d90a2a25497274275024a89d214ee8d989397f89e8854693b217ad0d5e255433d42bd030b0a5578af4ab154717))))
(br 98
(br 124
(k 7 9 0x9b1faff08d559462c499aac25d1ab94db0455889aad3606f4a8fd4daad7227a9b2628e8999eaadfea91fa255727f90208b7ea04f22e444dfa814b87e91d54ccc476671705b9e666a09f5564c4ff1831d4551aaf)
(br 139
(k 7 12 0x4ba040f25f59a648d08b5988b5191d5bd3b41a945794a88a761824ba963b1b04c91a8ea5c3b8c12a4de9b2228ea2e6614a9d1623f502af418af59ae4254305ea810cea9167579de66ab13646842a96af418af2a5662548515637aa546ff)
(k 7 11 0xc127515042d064aff060932b9296821372588a3a1eb4347517211fe22c465fb4152884a9442e131110b399134c8859cc89c854b1d4b899a7684a94494a30de4cc4e824b562ff212929464b6671113b518a0a4aff89a664249990c7556a90b93d4af3cc2a532ffa68f52bcf308d5192d4e8a526552ffa08733fcaf1214c9029d2123d4528d3094eaae221217fa3446abc2655646a744c97252aa63ab3)))
(br 96
(br 124
(k 5 8 0xb91f48e95e6b86f24d7226cfb331724663a28dff1722e2a6668a9171364b91d54ccd2afd)
(br 134
(k 7 10 0xfa8c93a7ea041f49b102834e8af0de9b1f52ab12828b94145d724947d3ce264ed1312b336b8850a395c5ca194395c95fe2a48c837a5d36958ea3494a3a0ee54c743bca666256a1bfc9587799ca682475292533304f25d3625cbb3b91323aa354d04fa0ee973f440c648e91d4baa612136851ea971fe632127fa3a9da8c3d6668ea4c8493350dea10a779da0e2ea5)
(k 6 10 0xf54942c5eb2b092bfdfa24a99a744b93355a95218eaa452849a164ce32a58e850d334d92ea50b94684da8c92a4d4aa91297f88325e3a957e8499fea52c490a168c9257ea05eb17)))
(br 88
(br 122
(k 7 11 0x2ec3fd069d156454fd215062668b2ac42d193f52a45a0d3a286ff1fa8151c5c2ec45d02a33087e9168322e8d2ec2f902a3429092327e896a328b50517a1a0c8d4ec3442d0a3fd1a3f495c2d760fe31c647f85f8bbf49890218eba575330b2ac868a0dbe5a8aa353ab3)
(br 126
(k 7 10 0x425fe3fe329d0488fa4daae3a2548d227257faa44b445a5a92d0c4fc7792c4dff0d11a2bcab08357a543ba324da3666f91fe4ec8527695578474ff4aa6c7fc653a2b6a1cec28325a1bfd1a2cc8cccd5717)
(k 7 12 0x116a91193fd53171291175d95a2e14342d1992acc4ca532b04191b3185a87174ec5428e6145d5e22d1752a1214b4309c9dd5e8d428466bb1d2ba18c733e83b9fe8ea2d4a8d5484191a2727f235ff431661f51d42556a911a32adc2356e21249495ae9848da662848d79ce4a9af92d49411a7322e4aff2727fc5e869b1457f8a394b338e8834cc29506f384c653b0d)))
(br 122
(k 6 8 0x14142a6495a1a909214562e8d10b4c9414451d12b0b52aec29444c9790a36822350d2164b89146c5d218e845d0c5bc5c85ace229d)
(k 7 11 0x4696e1bcf954cac3e6a21473aaa6824a44091b41476429b117888a122f113a890a2d1746846acd32142752640ee4dce525a088aa647fc96428d86a7448536859218e88ea6e1a23a5b91b210838591ab308d90c353a24280ab28d2564ce2f412b242e23150734d90945d261f479a2d2e4c52146c7552a51598b88bc2c8b8af59a365223446acd178e84ba4cab22e9509142a2a2453154a35f2fd))))))))
(br 140
(br 98
(br 85
(k 7 10 0xfd1124551af90ed3c9fa950ed4548bbf52aa323a294ff4444c8c31d5987720c33906818ba74a9a663f626475f2c11fa1faa59c8af2965644495df44e4fd4a85d449114ec947ebe44489b30e5a1864d94b337e9d63aa9)
(br 75
(k 6 9 0xa5474ed14a122af76c84106af408af2953b17089234515068157be44451d4eaf4579112570b5285ece586294994452242d530a551a2612353399534fd87372763aa9)
(k 7 12 0x4847cc543b5370be90bfd669122a7983b5358d90249dfeb348abc2062e3fd1d0598ea4452922f35997a9d23a26ca32be2e28caf7cb0423a47613370a548891234fd58a3c3f68695bfd662cc909f2731221da794a9f2ff0a59084ae5a9cc5c4e62eed488ed3e40bf274e687177ea055e47440c5cf9608af11a5286122d0245cff2127fdbd214cacd3a83)))
(br 94
(br 75
(br 78
(k 6 10 0x474f5142d710b3b4d19c9ae3063a7311d5288eccd2f6b9429308ecad3f9291d8b88bc8532295a21d490aec50b5ddb1308ea2cd14d848626775292130429a85aef3)
(k 7 9 0x7a8ed528f536c843ce8a2964309226fd226529ea30cf53c8d122e817e92b0f595c5c40c2c24d431d84a8c408f51ea8eb0d2a26c328ded70f63c8eac35083f4eb1d1e6d10f2254ea1e694ccd1d3bb0d4ac123a485e6474754d91d12145cd439a37251d5ae142550fd6ba3a6521227f378e9d58613d479b4792047e9d54aa9))
(br 80
(br 93
(k 6 8 0x3cc79a2c84a8c0df213c9133fcda45a94458ed22ce22265b40868a75093a91d46c3692554c4cde9b13a4d8ed1bd1e296b350d161090ea9d8e8db2b44d26d7)
(k 7 11 0x4e426a4adfe759cc241da634794645909212754385b28a849454269622e8e96e72754d88e91da2c24498a645c9484bb5ae9d1fe61909126a530cea4246f0da1b526a526c21ccec38e89b798848de9b24a84a4cc36bb044587fc75093a844c741bc9acdd16f31264dd46756186f0fe37a6c13b558e90930e6a4de4a9308d9bc819282a9bd379aa2daea9))
(k 6 9 0x1eb21272125a39feb18ebf4589a2346aa2c4d19292108b40ce5ea9d0733cd360de1cd871d51b047986f13337a4c8b6b87535cf321a7fc7586a9)))
(br 96
(br 82
(k 7 11 0x3bc74a10ce48a3aab091558812451d2848b090a9256167a899b5cff45dfa3cc8bbd4858972a666d728695a2eff25679c261a04ba3e564a4a11fe758ba54858a39588f2347599aa63a6f1e612a25506fd0e71d8b8fd07746c7552252fd7788e8a91dde612e776ba348113f8589724e671faa29ce861dc39a548199a0e1ac304ea0e5242c4692f2b24e8308d499064bbce1ad1)
(k 7 10 0x2c4939fe10258a0d867ac342c4bb948bb20c917cbf44cd2530d175887e9bc754b8c350c7454902212ef43417dea495371721a8b840c953648aad629d0ff35c0de49ccd1730d2b1d868ff1fef926293a0c2aaff7ca444cdf2d71ae618958b8acaab337cc75fa8d))
(br 104
(br 118
(k 6 9 0xb708d0f346c4c798f31e6839cbfd3ab314215348c9c50c4cff4a875242a09232712f130a9921b2a4506ff4eaec529532762a30d134b9764dca9903313fc48a9450d4a3da7506af)
(k 7 13 0x834a452824e57a169141a96529d1455895e03aa0d63457f8f31e67fa0e12084a2a83579b450672938af24e7f897a6e99bce12b14192e9d0ce798c313361bcd2ea952c3415e4253a83588aaa74107554e562245528d7f85da55f2fd))
(br 78
(br 85
(k 5 7 0x1de2456654a641472b7fc24849133fdfa52deb17048cad663f62e7784fe26fd4cd5325)
(k 7 12 0x7fbf44ca4aaec541232723a7f94b391163d49159d2dfb1711d45dfa35d0b8abbc7a94a7ea2a296730d11e0feb36b95e22d4aa916677916848af3fc99a731d4261aa124e848737a94a50dfe4cdae10225b251175d7fa12f545656454fd778f51469923a445ea1eb5d7f94a8b137266a579822ca352cadff09868849331173952c3428c917f88184bd426cea51c817a94a3d4ffa1bf62e83))
(k 7 11 0x2ad0d21a488db1522e9988ba4556fd0fd41aec24499c75faa90ef45c959e70d8484598684c35175788b425764748bbf5222ed42a521a7c8da0a515673177e81ea61418618e8ef45cff9cbf5464548abd4778813fcab8b9157cbf5220a31cc8b9b837a8dfe86a2aa50a52462e4e5fe3fd378ebf5528d))))))
(br 85
(br 150
(br 84
(br 106
(k 6 10 0x46d2b039c7484b5e420e717425235312b489aea31214d62e0af2ea4622245371af218db0c35e1a35d1d4ae1247490b5e23332564d52218695d6458942488c590cd499a4248ade3a35e2313)
(k 7 10 0x7fcac7ca2258b5c998fe9d202474d77c844d2317112424531f4c34293744d2b1d58bf428261c053251c51cac44e0295bfd62406222276728e9a8ef88cec9b92bbe92b4cece28d4d4de76b12227f9134cc4cce70930e6e599d63ac5))
(k 7 11 0x1eafd40ac4618ff0eac34ab144088d215f23b48d06f489334ad06b71f245ddafd4a82462e86bd41de1a7c90d45d2afd5889926a1327746be44d90d444f244c9b2dd22956a8832628e933476423fc309631d95a558aaf21a45c99c353645ca3a730d7e91345cb7122ef6a8ff3548ea644cc4489833907418b93b88a058a9d))
(br 160
(br 84
(br 126
(k 6 8 0x4951313989a3626713267398b9d489a770135c1bc7f99c44d2a4d4ef4292d621124dccac5528651ae5288d619dc6b85139a2462a6ceb1d)
(br 106
(k 6 10 0x92a43131af11424136759c90995895ccd216bc349984d1864248490a7f33889350ca518b131489276675d08f26c856293b218983aa6f3326651cae131d)
(k 7 10 0x1090eb3327b2107d4e8eac108d35d1d42921929093a8d72bb1d11a3aae52a2132b35c2167a4e8eb1d13d8e9ae2646f95c8495a8d4b0d27295913808a314a9d92892a421d6132b9e86f12cff1119dc247fa266191b4dc849da2699844b0c5f4de7d51ac41c51e44832a8cfaa51338483d9c9d63ac5)))
(br 96
(k 7 11 0x44e42c51358993b424f541bf442caf9590b3f52541825c9b76a148e92b769fa9d1064d63a8d08d4d63a4749acccce0cf33419faa53bc344ad1b10a9ac4dda4acff2e44d8533e840a6a7d1723ebb6571362be484a1a7e88346ddaef)
(k 7 12 0x953bc429fab10474ed95c24c377895a9485112fd4ab144762e1dac57c8518fed58682770d419aed53147a88d474ed6283bc35aa859086a94a1627742c361222e8522e9522e7cb15faaf1668b8610fa35cc30b424af8d73fe17398689488319dff0d0957f913494f540c5dfa2ddaa1216a87ac84fd40c5c47495a3b093487320c6752acd8a9d)))
(br 84
(br 142
(br 70
(k 3 4 0x2430d24afd186a5)
(br 80
(k 3 4 0x9986fae986d5)
(br 170
(k 6 8 0x7ed64931aa528ea7c9bc609fb25075628b92bc95a45aa484a32454a4453b09090a258a21489245aa214892454ac3)
(k 7 11 0x454a31aa7ea443f9463549d84a2ab10d584c84488a5ae83f9475d4e429982fd92851b543f4e6c5242a5848c50c69fb5448a42a5619440feb14e9314843a8fac1529130888caa33ed3c598a51f5472528e2266f52a233312e4a91232890a5c9096288a247ac3628908fe48c4d250653f8f610c5324cdf330f63f9124887f0fe771eb0dab69))))
(k 6 10 0x14b151630d3549e90930daa2e4a530e2a545334e53d1fe356132b868ff425fa7508d6a858c25fa9113d1f258cae1a24af97e88f18c619ac9e8f944521869bdaad7))
(br 96
(k 6 10 0x1264d4813ecac42c7eced028323a2268aa4430d0648a1412335898918a9d47f9358990648a35da10b1d23489bb43fd139588d1de3a7d62be42567d529da294ed84986ef)
(k 7 12 0xf540bf41230b4a8d7122c377b546181f63b0930dde23b2b4ab143b51d6288d18b136a9212431d18b15958852567d07ed650ab111a4852ad586846922fd1fab112a22b3d434ed4291a4ac8d3b522d522a2547ea248d8e92145656c57cabc5989c9fb254241fd427d868d7779aa3fcd52431102ca95de59c758a9d)))))
(br 80
(br 150
(br 106
(br 84
(k 7 9 0x242b90a3619727518630ceb1d22644d374858645437c752157bcc4cc7fb0e2e89a2a1e63fd13379864222caf11345511474dec39ba4424c51936759291145875619152831322a8e8ef4d6233726646dfe89c84ded7)
(k 7 9 0x344bd09b6884dc4c1d536ff226d75e824e5699c7448c4d6e9d13548a424ac7fbce1a45cf34088e9172dd22651222de3b2b4a89b4acf322ad727a4da56917c8a3ab22dc812aced4516e1762a89a45a2af))
(br 94
(br 84
(k 6 9 0x3a977372421b46f5d8ff1ff21275e61fcea9b090c064a0299fe6e9326ceab91fe404f39088b146759bb0c5c9fe1271312549c253a44c9ac2492a6b119b88f22c7f11d3fa4c504f947553329be42d7)
(k 7 13 0x186790ff8092b1ff391864da5ceb09089d151d4d91335cf21f49b1e45192b44e8a5584aec898ff4e6124263a2042be4bc264af3095d65fe1de999862244513768a38b9178e92b44d33256f3849d5361ff2b4744391e4748ec25264d9d5721de93a4b0911d499fe76c4dae9d))
(k 7 10 0xca95abca09f2b910d474ea22d1a15e7987b136815dc45a2475172cc9494388b44889fe469174a511938b994d2b5b91145440aec8abcc754dc35629d1ae2ce2e7c89b12659bbd761171716e46acc1d6c24da1288bbd3a22a24f1544d22af15e123278a89b89aeda2ed)))
(br 106
(k 7 11 0x6bc54bd1de688ff24ad75ea74244835852b12b50e2a8b909152428acae1a4544d62ad7115469da4567a917c90b4543b6268583f9bd3d274ed8aa45a2af0aa25c5763a4766659d2b92a4c445156b9e68b5c88d13d474ded757885a8c51c35153cc22a9722cded7037c2d110bb159ea443d8a33aa2a45489aec7586a9)
(br 94
(k 7 10 0xc31d54486a3b3911d4957225d86a924a24aff1fec38eb043b5251465492f35958a91462952661b063b0908f25d7224e61a5d8208b92ae449516c354bcc908938e90b928ac9272584885c944792e3fd271d0930ea979ac25821267511e499111870945cd44986f45c9552d721614589b044954642d13a2c24fa0935489360c751148442e8b096b86d22c89a5d4abb)
(br 118
(k 6 9 0x2749392b77c248686bac343599f22ccb0a4c1bd26bb77c54454486261fe2a91578ef5db443190d2565dc24c3778a2a6b131e65dc3420d4a12263578ef61c55a2c1)
(k 7 10 0x77c25211fe85b0468884a4e3a2ccef34562212751deb13462212123aef5caec77b04d152c54305e65d90b2129d3067a2bc3eb045492742c8eaa4a6b91e68487d2b32758a74454da116b15d982a5958589f418d15106bb58abc10b4331a160da8360a95a30d)))))
(br 84
(k 7 12 0x44446a3a255f2fd23a9d121799133e8a33cd1312179c24276371d4d880c7495a03255c8f31544dde644e02651099b9d5860eb41113a6c047ca4a9ac845c9133cd3330e6e1546590c45aebd11330d7a51d018886f08f488e68998699113424c39b9d63ac51862127ca2ec33aa5630c97c544858711425221273326ec38e94148461c55092861bd2199c45ae35c48c5426e664dd2290c25e6d5)
(br 92
(k 6 10 0x26511474f93b4d50fd3148ea34d5908952648d1ea629fa818b880a34206a6d58684d96e244857eccdf2af0b75e88b91d77bb6620b724e3abd2268ba3a9990877aec77c76229d)
(k 7 11 0x26c45d021228d4cabc99adc6a8ef3f46a8fd355029b4e8953556e10eed1227a9177ea04d51273f5da26daa9d16e9957b441df0999a2623a8b922ed354889138ba055ec502053721898f31113b51d8992b84a1c2ed1d204d18984bcd584a04d179a6c90b5d3a3b4d12d646aa7134748baa69988e9f440a6e570907d9ca3a80b0d46bd))))))))))
(br 121
(br 95
(br 94
(br 102
(br 146
(k 7 10 0x13b1354fcd64dc8c23b0d3fcac4b9023d8d5368d5167373fc2c30d410c3518687f2dc9b8885bd051185d14848f642c46d3661a88434fe9307f869ec2567f86a6d4242c9b1527b88ccc2a4f68589fd151b435370f)
(k 7 10 0x405371370f28a26b09264b6404fe3547b26e672b14527e224b44db549bcd6132313d4d6222a44ad729b868c380c6c499361334dd7d0b04d3c9121348950cd6124ac1366a7b02e67af1428fe9b4c8a53fd0b0997886d50878a6c7f38cd5871d))
(br 84
(br 77
(k 6 9 0x84a3a65314751fe3fe6a4652b8e9c446eda48d219a852c6d2b86896c86122433b4fd2b8ec0430d41428858e9dab921e4853343d724ac5ca3a96ccd0f8687318c51cadfe4850f1fe8ecae3725)
(k 7 11 0x43d251cc3166e9289bd6c92a6f3b3983b6567d7f92127c4dd2584c2c23cde3c4fa4cc754aa324a485378d884cd45ca6f1d2669bc961624a90c2c39c6d3e2660c69fc446b9bd6d3b21a9288e9ae6f0b46d46c3))
(br 78
(br 77
(k 7 10 0x242ff10d96a46214d590c251d23a3548584cac4648cc85da8e9c40d2f110a6199a3a2161276ae4466566b88cb468a204b113f29a84a294ad19c895bfc8da16d714329ae642113113443fac44ba84858d542efe818495d27699c352b0d32121a85b5c42ae491a7659e66214819fa5685c24c325)
(k 6 9 0x23c46c84c2cee2325b4790b474fea511b42cee4ad1b10252c2cfed711d52895c65ae2348e93b92a56b75ca4c2332b7f8c50f195c64688f184c2d4aa3))
(br 81
(br 132
(k 7 11 0x68a3492a84203254da0446935465024dc8c98b5b3c9cc35461cdeb64fd364de160faff2029b95a5c95a6e32865434ff0fe85cde6a4dd8a40491a4285cdd2b6a88d136811f64a6126a8598a9292b27ca50619c9e4869aa42c59b166ed12f92b1ff2d1ab2326a62cde02851358c90b4ee3a26a8ca167d26a8ea94a4a029b31656f1)
(k 7 10 0x95cdc26b119bb0c2653b528993b4769e44d985fe26eff41d0b085d14d5ad86b9b9e58721202909018e896a369bc4496a430724a1c6430b6184cd2331a6c9092d80cadfe85080a161a14a9912b4d4e27d8e91b2332b7f890a335b222292634dccd3b11d9bc2c1f4714fc6d86f1))
(k 5 6 0x1092e495bfc5ca6c4d919405378d95b2e40a6798ecde16c3)))))
(br 84
(br 66
(k 7 13 0x9b24a5c84d494792344ed544dbc418d36b98ea94618c38885c9ff091fec3186758eab49a94a1e2a59285966ea526a025cc34808b1849111623dc952d7f826b119bcb488a5b25618730f6912168d9fec32029b8eb14485fe5d8ff3890d09092d278ae9b87bfe4a14ab314abb1ee6eed)
(br 80
(k 6 8 0x9b135848b36b84fcf635a8d86ad10f92a3a0f640c96221fe8d2663f90930e2a819ab348492b46436c75fe3fcc326cb93a866a3d0d1c495ae62a1fecd26687ae64aed)
(k 7 11 0x8f0cd3da5c314c6a31223d83da451eb32969ba861f4912e4cd296766b835a2452a45869f13746d9a42d1b4f89111b529ae245867f5983aab42951e0eb354fd22c5518ad295764d24a0d18cb15224ecff1257fbb59a2430b1da8d8cd85a5d8633485a36a513f6295a66a446299a6192b46daf2d11a6b8a9a371529a968c38eb15222368d66d2566484b92b4ed11d84a4a76a957677)))
(br 104
(br 106
(k 6 9 0x848484eea585926425369d08510ac324296b5e1a292c31863c54b3b8589310d429e33b2169d10a1a65ac584a8c42c91c2536bb)
(k 7 12 0x999065164a9b137092324953685b5cb293b424b2a76f12aa4689dcd50b78a154611a934444e51a4e59242de33b4e894cec1fc8d4d51b11b3b49cdc6b9373c5214a6768360a94235ae6194a4450f4350a3fd76232ff232d724220d2586a2287a6d3a21e20d3786a944ed3786bfd82ed11142888b0e5a788a54461228ca5609254b4528a584c453ac5))
(br 89
(br 102
(k 7 11 0x9d10a26a913d8fea11114d5224ea049aa344e8859370f25250d3542d027f5094c9284eb163a06d1fd43354089acdcff4692326f0b43485a3b2b26e368ff3552c2426a9109b428fe3c43b9353fcdd23118582054252a148d26c16cee3d936918db0c425071370f1fd1a205115293526a8121e8520e95a6e7f508bdcad3aed)
(k 7 11 0x115215aeed13542d0a8a915215daad1da8e84d63695cb44c9da853c5fe4dc42bfcf184b14294ff3b485c255abb1091366bc962a1af252570986876bfc8a96e85c24858b13b4fed75687cc44529fe9913695c258a9d))
(br 124
(k 6 10 0x9922ac33146b9865db541ab4149536095d068b0d494a7a4b155c91912b869ab0714241c2dae9d09d26c51573413e87716f2d1519592d8a8b787a4c8da7e314b93b93f114c89f24586cd)
(br 79
(br 102
(k 7 10 0x24c42876c55092da6c4db141092df254094a5b9dc2c888609e287a5a8521e43e4aa111d30c9949676546565b4dc34318854d8630834967695a6c222813990ac52d91b18a4d20d370456369b50d24284f16188318b3784a4b3b3689bb0c88c952335)
(k 7 13 0xb108d4990b86ae44e9e20c128e772b21642e423c66b1d09b95860a6e770d84986a514621b090738ea6ac146ab411aa52e41433591a569b60bb40a55dcd4e21156ba12a34683c97293132854db5452842cdc4b68a295e33b0d32b84878c2c969e33b2231b618a34e852ced353b582c5))
(br 59
(k 6 12 0x10b30c26a2128d8aa4d5a13b8e8970da8d939456763b1cd1a9352b0446e32304b9468ff4ec9d82dced72242c96bc2d069d0a0a3a41cacfe13750b0c205114e94a8385b342963225c92a74cd29616bb)
(k 7 11 0x4644292b84a350b5691b24a9b25a8a8abcae133542daaa32125c94a4daec11aad498ad2e49b4294ac11ae4d8ff35efe20cd764a742949589d9ecfea19a8228ea429aab92c618d2b2d93aa14d834a4c505272b1334acb69b5b8495363fa8492c4616cd))))))))
(br 120
(br 94
(br 89
(br 102
(k 6 10 0x4ad2349c9a9b44464e0a5a7abb378ea467f14a4ad145caca4754a14a79033954fea19ac244de3a22c9b137451fe4e4de36c3)
(k 7 11 0x8b21262cac9585ba793268865216129b0d142e6a2663aa514a5c82f92b2d7f8a792a9b10a4aae432a944dd4a998e8a517296b16129d13523a84994954d90923a8b52aec519093f84b69f1b29f27af90921693a57450a4c9d2b849167fa5840a9e1174b83c9c4694a4d532314a584cacb64761eaf))
(br 77
(br 149
(k 6 8 0x12da0c24a6945a0c344a8d5296031d10b3f8615354621a710af84ae484a1a8ec04b77325aa2a3240682688ab99a6096c9d84c8c42e8a7fa3a435095c88ed042dc260297)
(k 7 13 0x25d1925a9ac44516421bc9799c342832186c3c3e8ee3f9494584d4ae8b2229a94a7f50935468bb1fca31763691b3f91b51dcc8e173094751126b1911d23b3346d2f3891ba491b5cc348e83a90a52c3637012d88e89d8cccc4054984a23270712761b1b37d3c2d92a187352132f26a2dcce323552d15238a162dcd64e09d6ac9e424bd218782a612d50d5849ad2108d35666a0846a04359025b84cd64707))
(br 131
(k 7 11 0x26aa326aa9146d116f5745198f759ba844f93d4d546c52564ae761239d8689ae4e9f9aa949d9465d86a9bd162127b0de4acb687a2d8aaf0c745850ca7a773563a2cbb508426473549d1ecd0aecf45654595a430d45ae425a1ae6aa1315460b72f49c42cdd3e1bc5098b371378c8a5909dc3548092d49d219bcd542276a3629ad16c3)
(br 71
(k 7 10 0x42d0d0fa4c8a945c7463885c7454c3516b91358887f86b342ec8b8c8bb22e3aff10ba291d09f28cca68c9daa1473d2232d62863916a314251cf462c6451b466b090a38689d8e854a171d435724749ac359a4b5351471904ca752629e691f5471d7f87fcdd2325d4b0a53f98e5493a93152669ec528a2c650b314d2464629a5450d2a523a8e132b)
(k 5 8 0x3343792eaf1723fc4a9aa9aa858e25c4aa8ab93155e8b0a5848cd3fd2a2a57293)))))
(br 106
(br 87
(k 6 11 0x92a9e4a98a8b052a4ac58a92123aa2dbe1631e12831154b5354851631d216192b116c7629214ac1c4755224a849325b122a923a85a565690a6c4550995a42d7)
(k 7 11 0x41d2121683b443b909255252153623cff11e4acef096388ad0c50c948a86b2428b26e5b0708da2b492768dc94ee41d1547542d761aa4495362164b5369718aa309b22ceea99581072d62c24ff63ac454a1618ea919a953460e109919231bc83a4d533512634a1683c8484b4536bb))
(br 98
(br 136
(k 6 9 0x4f44a92540b344d84b61292a7491a5a92b35673f24a9ea5a27d9ac71074f8c3424912945288340b35664b422d2d61cdc42445b0e0e4d9bd5335)
(k 7 11 0x5894a9f3448ab1c64860cd4d1529621631518630d0335548b32c48a962a9a49dc929622cd92084b351ab39aa1426ec35486199a146123fd071465255b91c2682b3468b36487f846cae12b321261aa483841d66567fb1d632d022e97358392d494a532414b0941e4e49e168dcd56626c598c9295165b052a2c52c25674b0b3a2cee4d9bc28cc78aa824564a2c427e6aa584a0e56af))
(br 102
(br 89
(br 97
(k 6 8 0x10b4742350b352929a937112168e893c96224b5432e294a348d91294a066aa121649537888674751b23641e536504dca687119a92546e1aa5)
(k 7 13 0x21e9aa048da1e8d0814dc44408952745d936a188895bfd1b2930f4694c958918d857e4a12a8daec7602838295431d858c92944fd3752c761a29ea114349c7f26d43250a12064a6508138936850d2951069ba4a86a6aa588a2c8e9254e8859133540893c942933d40cd51a0db2b22295c950d07f3890720f23b293744cd54b09))
(k 7 13 0x23ab920e3fe3a85abc09392a348ea6d0b5c90714b091070b57849d1183b0c143234460ebb083849116b94b186296128383abe6a9f09b8490703f9dc5b9da229b6192d23c4954a498a55092f2da1e9b5d92b13f0b08524d324cd2588a6d7222c255026488b52a0c9688395c1c264a59ab5c9284292b35408951e5329b5782be3a9b41d6f0d08d5c87b2128311a4a884a0c959ac1d5e04d676834cc1d6ec7))
(br 82
(br 134
(k 7 14 0x28c688995ca6c8493568acc4d9374ae124cd2b6b92b26c99b063a931625c89b6184dae459a6f1d5d91d60a84908d75196e07d4ea6ca3146c3034a6eca4aa2d6216e8b06945a6cacaa572142494b91c4ee9b5d91b21268cac30dae2a47d2cb09077b2b0d371d608bb64cec0b63fc25062560e4ad6624b2b46c9aa2daeaf030e6f1d486164d42ce9e61cde3620e29e9d4dae426c9da0d16b11ae4db0e6711)
(k 7 10 0x496229b186d714f4d8c36b8c31f43eaa60f35088ae516619ae30e0f2126292a9e4ca1261acc22c549467d589820a9aed6445d35721469512a83132b357cac908b95493f4d9211364588544586a96b89b28c952a457a2c99a12c10958589354ae6564fd2b2569bd754f0b74ea645d9529aa570913f4de2257b0d671d))
(br 134
(br 74
(k 6 10 0x14107d4192ba2ac4599365b820d5f2b29e9b60c740a32bcfb351271d3258209788a6d62d70a2cee6e6b90b22cb3a78a0aa464c2e5625741176c94460e1325b9274116e49c74928759089799c4536b9)
(k 7 11 0x92a6c20d254d9831d0b728e5496e8f2cc409062de4a9b58c246088d2a42064a9b58992d70938e9928891b11b49ccc6bc86ca0599371bb2d0426d271d14190a67114284cd64c929b2b193218a8a950c475269b136b74464ab9))
(k 5 8 0x35c35e4a24b115cacc4ed2520e995cc84519922542be9b2558826cde919271d325732b)))))))
(br 100
(br 102
(br 89
(k 6 8 0x11b0142c3b8ca9e90b4de9f11172524509c450ae4b7150949af0b2832b4187f42e6f0d14589a1e097cc52695129a4836d447f9591b9aa862aed)
(br 99
(k 6 8 0x454bb22a44c88a2d7a20e89cd576a11154688b50abc446663dab42828311641c565650423d769989816d3257a0e0eb7)
(k 7 13 0x11593a16b92b4b7020e5693569721072b22d5e5d8bb2b45d916af87735c95a0e6635e82af9a8bb1ae12e7b3b9334188314ad745abe1624c9692ba0a16991134ad26952568b5bc34499762228f5b88545424e95a4d724553ad757844e6a93106445273356be41af1b4b6024b409d89c9cb7478544fa9eabdaf452365051f35888508d757d04968a2d06569905b959ae8b0ee478936bcce1abd)))
(br 118
(br 138
(k 6 9 0x5da54122b70b748aed2a284bb04d2565a9159c4c44e1a44c419dc1ec839db1d5a102ad25e8dcc452d1b46c4d66af095499464355e10b652528da5a8d22697a36af59b5c8696615b514c58eb9)
(k 7 10 0x11b071670f042cb56616e5dcb5a3131352266895ec50bb59a565a1aebd3442f5fe89a553b1911b35d2b4dc25d37176b34ac65fe2b4b72cc2dd2a11a85599195ea8c0f6555688559abc15396a452a122955baee27210a32edfe6b95e254899af215153a3fc9ac4d830d))
(br 138
(k 6 9 0x2955eb31063155e16e62a75732b0c55794b5c8b9478af2e4a559d3c21aaf5288d42d3ad712a176a515aaf2e61a2b4af16e46ae58e29442d76b92264bc8d42c44d012a91a7b56abd6699)
(br 134
(k 7 11 0x1767d15a2dcbb4abfcd716656abc579ae5c8b909768d155a1165dbfcd72e52a12e42d76991666b8af2ecda8b3454b21139688a2a0d5e2545da565ba3c2bc57c6656837f9212dca7a421768f20e8b0b5c8b9294d108f1f576b708328e8a504d190c2e260bd9b9071907d20d5f0b6ba745155a7f887a55458981cd264b9767d52856a4c4a8ad5794a6f0a2ab4a5499f5aec1)
(k 6 11 0x227455990742d4a264a56bc8489880a4daec1051c4c90a22519768f2cdfe29f130ff51532b35791b20e89a329d6bcb44885e9a31317a2448559bfe5a4b55e3e51117a68cb53ac5)))))
(br 80
(br 150
(br 102
(br 89
(k 7 10 0x21e3fcfebd1fe6389b86c444fd025051a5e844a2a819ac244a5354687f5ea2250529445354084d5027f2a49a8aacae3a53e368d7fa2c1029b1027fa344dd1356d03352d91111b3548842a04a92358ec32267f8653fea23fc3fe935f22a8d949899ff51469494d9252555207f89a0489c6c95a268dbfe6aed)
(br 94
(k 6 12 0x7f2269718e4351d254ed958959fc3fb1c3fa7e2621289cadae9312ec30977f8950aa3fcdd1e354869aac326ac78387fa031d1fe9bc451b6ba2cbb23610f9296e1a04586c953a44daa9b)
(k 7 10 0x9f02db560e1aa5b898810812db5441a5656256d5204888f64ad167f13e4c9354085b6aa6e1aaf13621e9b86aec3b9163b49aa0489b55360d545c1c9b61aa4409aa16d0708d95a0c445430a6205073583a2d5e5d835c4c354a72b30d52c7)))
(br 106
(k 7 11 0xd131c7f9ae4dac444d866b844d26d720e89a6d3abd106106950be9f121619dcc7898318ee4f9ec4a91d41a2e0e6b936af24a8989b6b88dc4d1d244a31226b638a7c94d71164aa6f071214dcee1dcf627cada769ba8cd64dc4d86a9)
(br 94
(br 107
(k 6 8 0x4bb0c486021bc659b87d92a2c495fe24b218da6c2428b226849132563b2b49849a34769fe7f59899c25369d)
(br 77
(k 6 10 0x970618694f7fc249a9353fcc223713474ff36aec3fc8a21301494869fe8dc4e42a91214352b3a8a787f9f92f095562608ca436534ab2ff2429fab25654134c4c95888dbeb62ec5da8d33a7c264a9d)
(k 7 9 0xc70a39b98f0709ba5c4688aa9518791b4a91353c952c75dc4c0bea32ee2631c4b86b89a8c458571fc4597d46b308b5984851eb789aecd2ff26e2f88b8388b6385195418c559aa1a0c62acd58f075d85197645cdc6392e51c4d52c3)))
(br 86
(k 7 12 0x30d090b32a4c71529d2c61261c7423ab34e98e30c63c257618e84a6661c7552750faaca122ccc70bb3fd119ba2680aa63a85054b0c95976ff44cfa406121dc9f1134dd761473761aa428cbb7facc2cc52d866b548c35db1e3b351f25498e204b313620566af31d322a44eacc8ca6b0d11d4d6565db1e121470d11b43aa452d1b57acc839192333589b1d8715)
(k 7 12 0x81236261aeb315e899134ae12c72561252da6e9e6bbe44d9112dc9b3445b9f626464691f416c5f14e4a9b7f81d45daca829b1665d936b784c35629d10a4e952488a9275ae5b84d4fa26b2948c4d7609b89848cde0ebb2a586ed)))))
(br 135
(br 137
(k 7 11 0x1a3391a226cd1a08a96ac846a93226c52ceda32902a536bd334d5a0c7415b219d8b331c4f98f3b94c544fe2a8c82ed53374ec0d6ad54cfe3a13b8a85d9dd830d346521a250d3685276a50d126d0a26d76215536527e2b6771535642ed17a0bb3bce45dcfee62f6322a4cd054c767ea1c345d9434fd5246d9a50d3f4eaf53626ca53542a56e10a9b24576ed09b5d9594eaf5a325)
(br 131
(k 6 9 0x27214ac1a8c345c92914a5cbb61b151725897a2ed4a2f50d76c2488a528aa1acd1da528b931ca59d89dc34b94d94142486bb55252c63ced6e1465dcdc4e98e57d2e331d)
(k 7 10 0xc142c529db093342961a76a3a66cec43562ff0b98a876c861a03faf64b0d6682f553257fa6c909216889d2a44eaf64a08d428b29a57654c85da09b5ed044e9532513a8a8b94dd52ed8e93d1ff3713abd172a52322a66eed2828ea5e2966f0d14a26c4da74bb5ec96122f45da164dc44549674d89b2ee868594c8e91142e4b090ff4fe4a9b8a49ff25a1bb59ab3)))
(br 140
(br 94
(k 7 12 0xc335c3b626a52267f9ae529b44967255428ea1c4cff90c9536495ae9d1868e91335c484c789b0eaa44c9b116d706ba2c9b38a6e48626c39a8c313a485fe9b1861f51627536d792aa47f87d1fec38e8ff1a313136d7226519364bb0e6ac12669592b4ce1a24c9b242bb528c318e48d765f1fe6b9862a6af3718f139a854642a9186c70b322dae53d474da764b09)
(k 7 10 0x2558207d7c98e84ac53b151377f8b2a2ab184899b0428d1d60b0cff4a8bb22a3fe528eb054b0d1f26395d30d3354935849352ec4d612832127f986242bb52cde1a29eb335c6193584a0c2c4f99583ea86f90fa61b1e5230c61932c79ac4e2aad0bb3b93e4544a62a9122a9d5982ae5db0e6e89cd5155487fa26bb27446e267f8756b8ff61aa5a2ed))
(br 145
(br 138
(k 6 9 0x11311363b3418eb14e8a96a894acc59a26c766c9489966276561498ea6b2b44d8f0909ba189b152bb8985451a4d94954552b99591308d2929aa6e528db34548a99f8a9a4ae566ed)
(br 102
(k 7 10 0x1111664fe2252612ed0c746884ace4e42495a6676a54d554c74959764fd2b2669b5e8bb26c9e937490bd17294c4ea32b59895a0c41977131434091b44d0946acd8f2512b35c4e51b929dab38e91d83859bb43553725898bd1fd57046af6560ff2b59bfc95a0e56b1e1335)
(br 118
(k 6 9 0x2f5fe5cc4d1123a6b854acc9baedfe2ca9d2a4bd122529354daee272111d83854c749491d7fcd626c10bb5997a2e4b2a15522ccc12ec609665ebfe6b09)
(k 7 10 0xff899ae52c84958a325ebb9b8bb63c2489889ae49b35d52136a31726b936a90a3959165db1caf92b4fd369d84c944950744d7a44cd726c9bcce4209d598bb235522a49aaed8ead2929594a26e4a4ad3731e6abd848275526393535c9b5e89b2e54b0960c7447489a3abd4e913475521ae27536bd2e642d5))))
(br 102
(br 99
(k 5 8 0x1665e9fc84a3492a3a619664951d35aa4899518689f474c3888359073b08d59cac8b2ee1335)
(br 89
(k 7 9 0x1352232524a9ab0ced2224953529612294ff45909769fc888ff4261a14b0b8e888b0ced257099ad5c24f3584852a6b2b86a221da95216a51ff358e895bfcaca6b0907f5e87f52c342f5354094b0b0ee32c464b69)
(k 7 13 0x3b5723f83fc764e8595705b61a347f9aa7c5c9864d57608399b0c838eebb858a53fc341db2b498914586b22d86a913e4990d4451d4589ac250d4442ec8b1ac295172b93a16154d59ac74444da22cfe2132b2567b2568b6b87f16c8b2ecef25b48932228d86acd63a8b2eeae1ecc32566ba4e66bd)))
(br 106
(k 6 10 0xd12f4c71135e98f21090b5d7a9d068c34ed8987b22e3a4888b6b86b216908ff868ed8ea2d72484859a32510790c3422c8720eedaec7586a9)
(br 118
(k 7 10 0x84af4b309184a42bb12e24cc368848626975e90d26a93c2452a6b134f92712e3e923355db0444ca89f4c312a92ae61a496221d485116599865cd763a4cc852af35849092ccd723a84b0c2ee6a68a4642a9)
(br 134
(k 7 10 0x61ac4b9294618c32e58e5dc841848531d1a2ee6b0928685a742350a2e4469f446b0d2a1f44697ac30bb5ec266a21461a5c3baed4ac10d14255a4a98e6082f66b093fc2047551c4cfa14c951ac4aacc4aaec4aa2d7210b1d147350ee359464b9162aaf483a5586a9)
(br 142
(k 7 10 0x8513e425672742c31cbb61863b0d8231e1335135baaba9087b24e6610e10eb36b9d61210aaed941bd1163d54438872e863b04ea31ca346cd586a92129c9fe1726ba7424daec193a1635cc318675172619af255485dc24ae88b6b88d08b32d7586a91265d946638936b8a325d86c19aaf490899a12932ec4fb0d82a5)
(k 6 7 0x1112268db0411655618bb52c8425ca92ee4228c7f0d6c135e4f091762e4d74e8c32e4d754861a8cc72745c9866baa61325))))))))))
(br 135
(br 89
(br 70
(k 7 11 0x24a96b1494c542dca545893136b7a08911269d2a64a27e9126ea4c85db1d232435254552d4c891cb5a2524af09d68cb5db1305ec848dcb4c224abd3b4d19c9410bdad8bd4dc949289d86b4468bb50a22c45c35250af3d9168dbb552ff15e2bd7a0f645af6de3b51352d2644c76d6e5a0afadc34ed54c244fce21374940857cc49b3089ed06121dc9b24a8ea524a69371113a5a364dd05dacd)
(k 7 11 0x2b4c542c2e5da2dd5a0be8b62b1c2c4d12963214a8b6291185a743b55a22d8aaf21614ac542e1216d4b76b344754a2831d628b925a8eabcff5e84468a52c748ea262551357c5425f454b55e7faf42a4c72763a1ff1d96b15321118ea941a4a5153118eab488a164450b52b345b8a514a57d6d138c9492e53785af456e5a5263a5eb16122f5a279))
(br 131
(br 70
(k 7 11 0x63abc608c57c97a0c156a0d8e25aa368cec18a3b50d68ced462a49118a1526aced5b093358e6b17a21276b1d5e7b11d4c55e689151f33109163c745e9a3096294b15f091aa4a62b3110d9c8c743612475523b50d8aced728b04cc5572335f22e57a275154745e8b14e95f0908584b061a9b)
(br 65
(k 6 9 0x52962579fc27452a2d6260831e96ad57c646893b3b52a276c756822e770d3454a264f912a0799d96d32c766adc569f204aac4ed57d6c275722059a109294ee9d589092945eceeed60cee1a9b)
(k 7 11 0x17b131825ea94264ed5d88cd14d545abccd0d615f192a4f61526ac2463bb576ad084aedaad106a88a9aa29a4ddaa95d8b7121475aa3b62aa945ae415f379da35b1e762a4639f2af45b145c95a0b7a292999b35f2254cd266475dac12528eae61a9b)))
(br 137
(br 77
(br 94
(k 6 9 0x212505a276c84a3863a19473b9453fd7d5067f2528657cee424b1504d19fcb434509909418e8a3334849a29d9691b184a31468503bce68ea1a7e9d3364a8d)
(k 7 12 0x2144754a4255a4ec4690a9db05db2109d588c1348a90b92de82cd305262e476b050a24b431825898c76a7d5e2ec50c9d4684ca1682b9046ceddac112e46ac4ef0d1298690d31451e52cd4cbe421446a961a495290ef3b768c50429dc9f5dbb65ad1))
(br 65
(k 6 9 0xad0d1569632d2bc18b1da0a4a1ab417c9a34b172628cd31d5a35431d6ecd31682058cb58ac711a5bc36121830d768b130476a5ac521a76adda33b)
(k 7 11 0x3e4bd25ad162a8c25abd8caec1f2c52f476a7696a246a9daad25a5e8ed9db4546182ad49a345b8ad3451a1aad131418ad5848d568ab65a0c75698aa3428b730463ae4ad499ac3b55a688d11a2849daad4b89d304a90c146ab44252523aed5494b24a76c6d1ab9498ed344768ed568ed68c64356126891d27c909a2d576aa57677)))
(k 7 12 0x42c212d185a14589721a3096299b113fc6690d13ad1588ed345822358e2bb2d1daaec74f93458b3b115988f96682762276b442dd9af9088b364abda2827ecd92af4f90275164fc44f98a8975ec857224ad124a46af5fe4bc7904865e7976abc504458eeed90a5b3b09d2a64a13ab196bfc5e9f225525a0b361a9b))))
(br 140
(br 65
(br 87
(k 7 10 0x31d2b4253b150a294b334253b0d1f28e91d4354ac108894b4586848889c55033521aa58487cd2c3e62a86c2d86434a5b1d2176ab40da8189830a2a81599136384ec4df22053350416291638814ec94234b163c2656c5)
(k 7 12 0x274b7122ad0d14355a34484c354ac11130d74eacdda0ff95a26c713784a267f8ff44d8e4eacd8a344f90b3849a2a30d139a563fcd130e96c756886c24d11a2c521231522c72564ad364ac456572726cd724a68c4cff2da75632d0c75685698ac7488c72cc7c8ff86ac53b11))
(br 75
(br 94
(br 137
(k 7 9 0x5452d2169b9820d13ba569b4e9fc7692a689361daa913795aa70947a8c688b10e640b46126082564a5326410536d14ed1424cf254850cee478a950d369d9283c87954d95da28630ea73518695d365b21)
(k 7 9 0x939254de1212aa31762a517377fa3c22543908ff5489085368d142090214d6268cad3a257454748e88b14cd1a2a752a9b0b4a4245aa66a2c4ad11e9da287d30c47a2d4a11e9988f90aa422d1e2c5210b2d14da764ad7))
(k 6 10 0x8b4ac544dcb444d454d9aef92124d94a2667fa8a8b30d2b0d04da555ec11ae528a92dc25a9527626bb76b441fe770d196a22d79b89f2a5093b4d189888a5a9b34488bb52aad))
(br 94
(k 7 10 0x3447f98e1257f9b55f212269298a2cc86a6d2713673518c563c2438962688d1aa8535ff2109b4089b588d726da3099298a9d12a0e67f9864da563a146c344c4fb5c39a6e6ac126e4d62628c7f93549626734795518335495aea9)
(br 87
(k 7 11 0x529094d92b0d22a6b88391d4da561ac113521a59a945998f152f92d3b42d848accf9948f98d94b2965b63c56260a331e631507728aa44d8899849b37c8461b052aad03fd2a9b959130fac1275f22b70744d8e1444e8ed639fe6125a8aa044e51521292a274b9aa4566c5)
(k 7 12 0xa5549151ae898ff44dda8ea2b654eacc5493ab7152ad136959f2639093fc9b35e1a4262ac11361da9d59889b1c3b66240876cad354890944da2b36289f344b3061a5444da2c53c922c7568911163fd664da743458a6386bacc86a6d3a5b5887fa26c71fe6ba4a344ed89acc46d5a76b0c2cd226ba4d532d)))))
(br 75
(br 150
(br 107
(k 7 11 0x354998b6af222ad12b434d124a14e1a68a6d3a42489b455a1370d036a6e12d16aac43e95a2a4d1084c855221a56d2b84a75629b92858c344d99b114a84e9fc5795a689623453b45153218988dabcb10fe0ea9b90aa602bd)
(br 137
(k 7 11 0x26c30d2b0d095578955b952cd09f84ab451861c84ee0733bc255a15a731467d3351e30ced121619da631dc9acac14e1aa28a0963450c229c864a26b0d275458487761cfd36bd1624d55a2ecb7768770aa4a90d2050a4ea6d7ad1)
(k 7 10 0x2d6a9af612418bb7f9873724e24ebd2de122dd9a12abd12ab117aad7f8669626aa0d5f2b0ff2420ee954ed157a1aaf98a92f13aff8688d2047c99a68adc2130d213154e88b42484b45aab10ff86a121217fc352a08fa0c750980af6569b)))
(k 7 11 0x172a94d489915355722a5af2134435ca9849a24262a3445494568936c1152b9768b106ba4d52b96a82b5ae9f2a59b491360a926c8b8eae6423b5a311054a2c51cad1e16311173090cd9293584c053615184cac8889d44509929254252180a6dae28c5196c4ad466b06b5baec4e5092e436d168212b4ed1562469258ea6e26bd))
(br 94
(k 7 11 0x4745ca3b07068ce55105ba8b1e4a2646ab4643130495666926d0a3fc92ae4d7549822cc6aa6d2566c044e95a519664b525545352cc3ea8e56256cd304b30a8cadfe6aa8cd618a5cc1c544d17facd1649535354c11826aa8c95a263448192a753709)
(br 73
(k 7 12 0x33444d154249566876a4552045d35aa4ae3aa990ae441c9b1532b84884cad9a8a8b92365ca6c5caa5dac10ed908ed548ff4244764a455da153514d6132b0ff7692b26e134966acc2a47fa26b366895b343fe56ed5cb1c182ed83860bb4d589a12d1)
(br 66
(k 6 9 0xc711541d728b162568c73458aa30a1bb476b45825ca6c13a5c9ff098e909262ff768c5152ed33692226ed2b4639fec518e408ed48b365ab3)
(k 7 11 0xcd3444258ead11363ac46b9da6895a27491629491233566acc6092a2e4c190876b05a222aa30ed608c58499a8a9214251556a0d8e116c7334d110963ab431cff629a25249566ace5a6917252c90c55664e5152c4ad2968aacd8e3b4d10c53b6723b62a9b608292d78d8ff45acd5277)))))))))))
(br 97
(br 95
(br 102
(br 141
(br 89
(k 7 13 0x3fe6a94d24448809cd1a49916234c54283a97c570f2316028e8eb494d9199ad5cada6e0e31d3a89356ccc284a538935224a56287917a7540537451491c50a498715ebf49495b8ea5a4f52d8888d1265c4eb1d28a8a98a78c46921257fa33570f1408932847746d249bcb4ad91938a6f119a8a926c9a9c5f291)
(k 7 11 0x912b42853701122222710814dc05428b15a2244da054a1dc6d22d430d07724448a4d5af91394588b26e024dd010ea80a4c9b52af426cda4441c57a752b6662844d49a52c45222648d202bd7eaa4143498a9158093545426e2e9a9149a8a97ccdc4962e9a89aa04896296eae2949aa84bd1f2c5a295b0ee23277445526293735136f948893287492f5fa9f))
(br 133
(k 7 11 0x1251365153e45d0c4dcf1869f21a5452951d77c1c495220ee1e53e9909f9aa443f922a98e88c9dc4d5667ca449f56c442653e1029f56bd436a8a2cd0d116ef9c95a1e48123a928a54d5259d840cd5297a9b486a6a14394a05df454f8948a58e9aaef08b838ab33833a94d5b289f88cd522a1081548675288b50888aa4a5116a18e85b14550a23290899b9fa22c85a2c342148b9bbc53ebd)
(br 157
(k 7 10 0x1e32755c549014dd7a475df090ab4dd527cc547c90127d7a1173754c443f88ba28549de7b99c3409127a2d42549562ac4d8a577b5426e02284a577bc6ae43428516d53c68717048aadf25e952294508b69b778549226b122245566718a46952489cc4189ac75de4d4f96296d3e18aab2aa4a6721daef2acd58e86abbe02a111148aa51707)
(br 145
(k 7 12 0x4253e671fc4f9cc19d3e2229a94994d0d664b4bd0cea177d2c7e96619c3891d4051a779943bd3e456028113e8ea021359bbbc7148b55421095e99488a04ff54a2c50a228387ac1d173bc41d0ab32f65245c50bbc80af5aa9b092d5c7e9ea24543354f85918a8111a0fe8d62d2484867839ea19d433559852a444889133a8552ab)
(k 7 10 0x3c4bd14a1ed524cc448c89b2ac559527b8b85e9ee3a7514a29566832321feb33be3a50c525fe6a9ee2e07b9f8a509a929766aa4acc5266ea988a44599de1ab170812861b2947418a9159953113d848acd56ad)))))
(br 84
(br 94
(br 141
(k 7 10 0xf92232d2821746d7cc94b1adb3508b8e88b6291d4864a474f14866a4d26e8e89bcb490c758a4dc9bdb478a0e9bc766a7914f0cf1d4593642d0127c9b36826e2e45c744d916b93f8714049a90a2adb438d64adaa6234854f867195171d51d5485a6e909214f8adc5c42a7d460908e2754062e7f4da948585c9dc3aa6e42475622143aa6c9f23a8b3883a8cb1d07548e3a52d0602fd)
(br 133
(k 7 9 0x3e93752c3456c7545bfc3fa4ab90ff46902ad24a84a1a0a393a43357887ec95729f26e7e89bc9d218690d12e45bfc14d2e45ae64ad7121116ff12e458fef1339371729b22e0e2230d3fc429379a94a3abc5471d)
(br 157
(k 7 9 0x8b9b52110a14b01409013d880bc490c34fe9b24a8e9373f90d21b1d22286b5e664e49ac74d708162a6b0190a2c4241f4854fc443d9171d9b82960317135296031d789374045329292a6e809fc92bb61aa3)
(k 7 10 0x4451d1fe0677fd6e3a4351d1729bc44ff6ba2c869fe0f1518f13d9663a24aff6ba6c3f5721948151880a3a2046584cdc0fd33d6e3a2435b80bfc474ea9290ab9459194750135c4281d4a7013fae53723))))
(br 66
(br 118
(k 5 9 0x5052d4dc84a1a4450d6ba3a8b21a9b1118eaac55a6e86cec4590222c9b7f87527d5723)
(br 126
(k 6 9 0x7fa6c8ba3aab23a1c458c966a35c6bd6c4f9af25a0c6c9289b1175b7f9724c42446758a832555c8c1d4ff688ff2631b8e90b4743a9aeffa0d24134759a8adc8c90c6e3a2ad632d)
(k 7 10 0x1231733b444236aa9e3116bc34075aba6d731d21a408519229885190a363a13b9bc5622ad0ff9692d26213522819a848cb56225a9f2b62256c45a433b42c4c88b589358889990c6c18d36ff13127e96c45214c8ea58aae3ac5)))
(br 80
(k 6 8 0x122999ec40937434d69f08d1d63a8a87521a7fa34819aa8c9284f9ae7d8a89dc555a4645ca770d4b5211569dc54eaed)
(br 136
(k 7 11 0xfa1214de3625c8926e66d786899b5dda20e51c2d1b4ee3aa50992466a2648da462aad216999218d93e4b60256856d0c52c6d220fa9713b4cd1b8e95a890711763a3ea2c4756252a447e4845184852d8eaacfe9911d8da5c132ab2431b8ea2c2055a1ccff46e3a236992368196a449ac5)
(k 7 10 0x46c3fda30b048c2e3a1d66aad045c5646ed0ab918fd2c5358d8ab8583f9fb1b8e9dac51fe5591d6291d7695a3b4b322c62aae4626a59ab48091758a6a8eb16372d2422ad4a1cc80a3a8b13e1de9bd5c4c94b218ea02ab62886a2ddb3b)))))
(br 81
(br 94
(br 120
(k 6 9 0x458754dc7488886a03278e89f1aa62a6a52c062f3b26e26cc58084fcd44da6b1d38c6c459de4ec9d93526d6d371354590a711321d50aef8e88b1f40c735ada153f0b)
(br 66
(k 5 8 0x1111fa711024748b9ff213f4e27526e42ddead088b14889c6760b6298ae718d85724688996169f)
(k 7 11 0x2d97c6abbc8da3a2b6233711b7f91b1ea81838ff354818591d4ec9aa3a52c8e02234359d48d86ad6e171d2164d4e29f10b46ab4f32115a0616aa348123a4de02286728b2029b9186ad252504d503236ac040f29f93cde76475391376a9fc9b9e41855a8185c2424c32a367fa34e222d2342c38c6cf22168da7c91c0532fd)))
(br 104
(k 6 9 0xf510b6aa847a9aa42878a248d1aa889da856288da168552a7c9d9fa264a56281a647091df1514977c2daa910429e299235ea76818e2aa16a90d4449dc554ad7)
(br 98
(k 7 10 0x475112acf126a88b547888955899245ab213e48b8858e845956851224289145c4646474429e31185bbc4c8446461b67709222f14492d0e2268fb114888dc748d9410eb553c617351566ac8c4c8d3113b50a9f)
(k 7 12 0x10127e8ba049084dc853578842c35ae80a2c8da469f11591a16ef202277018b88da353e445dea507c9d51d8584851a9111b01242d74592d3b4779ae851def140a84489421fcfd4993740485a2af91ea3d5151ea7f42e9280c5d02454fd08aa36933d4c226a40a42f53c90a8d4f850a043f8deab0815088527c8188c2ddead))))
(k 6 10 0x2e5ea629ab173445c96252c34ad936bd111868909a2a16a98a1fe7527c9bc744d98a45cff015ec6c5884189f5cc354a2c49f629aa4dcb926e5cc741b5459ba7d7b0b))))
(br 120
(br 107
(br 106
(k 7 11 0x484ef2eca122a88a0e8d89b909117789dc55a2a51369989b13d26e927723a9693d90a863648d218389b25a4d8713bc8e1248c1dd23929de9b15991a3aa18a8911233d27b1d0ef4962a214779767a9b14338a6e4f67e4b53d77a2622a9)
(k 7 11 0x13524268cec13725549434de6a9089b7793b26c9a9de7d68c8c202c14f9662ac9b4549326e80cec9da3711549332033b77c741366d242a90ee46d36c128e762a426ca358cec4d92e1dd731b88c3422a22b2351a95a22670d34582f5))
(br 119
(br 133
(k 7 11 0x5cc441f576a111125e36a42a15dc34339471d1229e91151b14889424f450c7552d5094a3b3b528d510329033a953e488a546577351764e54533c7542cd0c1509235184354a88cbc466969bcd4a2ca5234f851a844be320cb451f6529b5d89b28491aa4bb2464d52350a8e3abd)
(br 145
(k 7 9 0x2851122251c74294918891151b145250141d4223b115185093715123111371d54b54968a326e7228d3e314a38889b8e8c1136c706a94b5b4da8e02bd0bd5994252835a7c2153e9b1425eacc9aa960ecd)
(k 7 10 0x9b92cbd4a2a4d5176bd0bd50b360214b2f86c745da3a474c714549936bb5e85ea849e89ea451d44aa5aa4f52d2458b11125a58d524a96b155626abd6082ab2f2da6ca566c5c9489aaf4cd0ea529070d8b852b341d4519533d4daf4668b31469b5ec363b33)))
(br 89
(br 102
(br 82
(k 6 11 0x8cc8c48919113358e88917a9ac649b9183fa6b3785d5c88a1a253558592280d0c4461a15585a0e6b0717a41d374f83bcd5231b24aa1a0e2f6329a935246360a138ce4226b71d0a14466a86a0e1667)
(k 7 11 0x2168520f354089ea9285137254d44dd3ec588a4441c91bd506515254d52246d0b4f89f12750e4a913492742d1121642d3e16c8b41d230cf0b41cd502a113e8088311b48a03253d65206d50c963a23284a1683a0c8d8a13d6169f2328da164b60e919aa34405364f87a9454599d42bd))
(k 6 8 0xb92c420e8363a3488a1a24d118e90d57a94428b19692d888a54d448c444f9222429f26a9146c2d5ec50a8a3b374fa0227e16bd))
(br 131
(br 94
(br 77
(k 6 9 0x8b13b46cb69f2164d6362daec8dc04292c12a42928594b1d3e4841b45b6098e51cd6023d4408849947d8096d2b6b6d14e3351424d52d0e34532d257723)
(k 7 12 0xa31464caec11b295188d42cee0b71b26b0b48ce29f2464a4e2304c728cea1c4a946c63935548c738c8c669530b4f91b1170b1ea2421c68a8b116771ae6b235d893ca46aa5b230a31ac848aa52a2cbb91cd602a108d2145b2a53e4d5112024fc8d46c509f22d52b9))
(br 106
(k 6 10 0x1065da6cc546c3d44c96d77230a55dc842469b3689b2228925ac548896c8d76524a122296b1642a92465585dc8d5208388ced2350b1c3151b42d5e48d21217154b55212396aa576d1)
(k 7 10 0x9f484858aac2d06d113e5d8a2a42bb5089f24283578bb88c345d98e48d8231d7226438a948d0992354613ea352c2da2f5046c8cbe48d0b41841ced1b10a7ac8d36102a128a20e6aa509da7c4be8a96aed43118692317648e522ee22a163b341bd228088d246469232da953e234a51164fc4642091bd54657a95a2c5)))
(br 77
(br 161
(k 7 11 0x314b10c13699a1748533436b061aa51ea5e8a3354f53344baf6162c441a944baf45e94b1786ce4588a9888932233d4b5aa66a4425e1de170d528296230d668a90d27ac2c54c45aa0d527ef591c4438890a5291d16930b5eaec3564263828e774d0a93bb14d53362e2961a434868b6ca4a59ac5d7b01)
(k 7 10 0x4342e61a0c68ba8d7b0b1722a5aa66a442b6b6a4aa96a90d10aa95290b4ec5482f96c6f519c452ae57b1d21a354a4af616354d114b0d06f38af636bb24286935204792ae51a962e1a4a11ab2114b0d21a314a590852a52978baf63701))
(k 6 9 0x85a94d533452b142bdaa62c845c99a25f3b528b93345153997a96170d0cd35542c7085b555e277154347a90d57c2d4ad1))))))
(br 85
(br 145
(br 119
(br 81
(k 6 8 0x1158eb14ad07527d01628409bd5b2d037a3a956a82c93e850ca404de2147d4faa58a2a296a151556c446a95aa1)
(k 7 13 0x39c1d2224296c1c76a5b114290720f2d20e857e89121488cbca18aab441e5a8a87922291568216228acbc8e90b0750b548a89ec45154b422c891dc858e91d96c858a14d077692147513143151214f9ae2432f8ec4412a4288b3b9431d90c1daa4ec25b078ea15faa909aa855a7e8a124aa2a42851431528a9cc1ddac1))
(br 89
(k 7 13 0xee33a0e8512d3a94225a8d42888a15da0ff378a88d2c49920440962857eab48e83a92233a15fa11a7707f3ad25da05d1947145c748525a7e87ec9496a22a4a2e3a4b6027762aa459e4a9b89a99e0e41d0945c67a488d26a62a0441d1a4da44a996862a0440a94495134de7e40a9291101a488b8b98e9508a9748129522a9889110fd398ad3f8ce817a863a0c8b23254885294819a99d42cd)
(br 107
(k 5 7 0xad15a2164da55ab210777687124a770de3ba843bcfc26d0a5088520e953bc85aaa9)
(br 131
(k 7 12 0x21442b14bb1da7e8fd7ab0426c834287ea5aa2a7281305ea0b66b19d42cd04ace52d8e9fa4cc2ed2afd3b833b34d550aa46284abf4ad355763f4f5608fd25a88b149ea5a2548512a772863ad554c841dc854a9da10a214ee8d26c204b19aa762043bac52142bf55a21290a349b077aa8a112a778eaa5aa0f24291d404e63f48d41a5410938cd506a126d9ac7)
(k 6 12 0x3fb3460c8456884a348acd5aa44423a859ac719a4a85266aad3b442bd433b345caed3e0ee5099d520eead5ad8e2722062a62a7c4fa2e6a88562a5450aa54713)))))
(br 150
(br 137
(br 84
(k 6 10 0xcd3144298b5919a62cd42ecd77e9016698aff16266935142ff46c742863a484912866ad5142489762854118b218e86f12a851ddaeed19a485aa3558f11)
(br 102
(k 6 9 0x910914a93540c5c508fe205370d11a4a902204855087f2229b1433548acc4a511a89118c8990796a93246a84aaa041744d88a466ac7)
(k 7 11 0x63a3a5dbd44292231cbb7ea54b90fe4a93e1bdde3f490a3a102850ee9588bbd760b17ea14a5935b58b38d9fc3c922205294751142a6c2463a4ee22ef63ab4214914d826e2279242990ad6392a91122296634f9461371d4e420cc6790d69163a866a0915086f56a8dded513e08535a544fbbd46c5)))
(br 141
(k 7 12 0x1526393e8098a13ea95c89f4345199a7e952f92528eb1c6aa528ec852a531f2203215486aa44954058e202c783a6c354ad908d58688689526c7790b5552d707907f8aa447e92a855686bbf4ed0758ea02c55488d11aa924a80a844f98e9515292a459ab3)
(br 153
(k 7 10 0x18e3e50d668d531c4466a435353e632cd83a0c12b1d2b6222b61a15ac783a6c23a857a82863a7921a8ea228556876d1c19c7562c7552284752442850645d235515210b574893750c744a87f4888326d42ad66acc458ad4a8f9444fd3b48687988b5552d7)
(k 7 11 0x31c88a4286cdc44552d718a6a8f618a810c7569aa62c465eef0854d876c7552405372020fd41b1d631d0d5548812a58b119a863ab4cd3b454c45f22b43b5aac70de76aa42155a5d8d554c45de28c2c50a66952c717258bf61b07))))
(br 140
(br 122
(k 5 6 0x424fd3048693659b343c98226cb366c2c31caa31cc53c89f31d822cc9aa671731d9b13)
(k 7 11 0x1dea53b4518c707785bbd7622ac74884f98f1d22af960ab420e6631e2610b9ac1c1c5224a93541aceaecd19a3e6160cd4a94c41ccc5298a3e53566c2e0e18ecd0bb20d9a950a94fb1626af095568c5548f915a48a6ca2c1c5692a48acc59c6c2556614a4aacd2212ac71424a94ab341d0631c48acca2a555b330ce54a2e23a957c8a9152a513e54a6452a466a264911069563c4d9b11))
(br 155
(br 133
(k 7 12 0x3bc56be41dead519ab0d13e2c4285dead355761aaa1314205114f9dead51c545696618a56a8ddf09028ddf15568ef6aa447c89aab53e284ad77b04286b23e84fab41767727cb6a186840a2283244c513e3f922ad7c89f1353e6b27f12a4f95a25e7f48c4445a8566cd18a45576455ae1ac7735d0d222ef8e8cd27c3baec8ab5c6a3548aa1a5263a852bc125aca3a6f6aa8672a9)
(br 137
(k 7 13 0x7688533622ad109214c186856c540ee8552c7456bb4f53564263a3431c8d9467f5689f2544aaec4a93ea3046c8441923155095ac76a8ed0773fa92ad23af56094524446b1c5095a7d13e4a8a163b559b3513e27c42be54627cb366b1466862a7c31cd66b9bc7f4286b3155e242519ac6f50846e3a869aa76c844759a6ab1ceea9)
(k 7 10 0x115444314a98ea232118ea2a4254c348486a8c12a54b218684753d62aa622ef21aa2a52314ef26a31ebaa913e4a891778cd62d163a4343e9aac73148e946488a163aa62b07088b35661ab212131d0d5429830d469111671d1ab2162876c846bc448887f2851159c7553330d5142cd234669aa4d4c776aa4a62428acd45092188aa5ae22a3fab4468429171162b341fd0a508c53b4cd88aa5671b)))
(br 137
(br 102
(k 6 11 0x3e49f2a44d44d693333f48db1cee4e4bb7aa5416d0b0cf173b88d42d3e5483b9eb3563a84888c710a67508677aacc2d83fd2d333d89f2847e9dc598794f96c0eb473bb1e369b)
(br 126
(k 5 7 0x9ac1d5e2edea9514a295eac10a942907579eac5)
(br 84
(k 6 9 0x444908776394652c342ba90a14af8eb1490857ce5334861a13b2851262d744a942838953b937218eb5452e3a8d88528546474d7998a1224a49dc8da6e42ed)
(k 7 12 0xd53d43bdaa1dea362c749d95e5c863a85ab0d07793e851064fabd8a26a953147aa8cc72ec2866a77835a8d8a869352951a146a176a15ab2109ac5dea6a8858682153ec576c248684b90a5d9dcf91214689b42a7c428a15dbbdda1214ccef0d1da9f31deac1))))
(br 141
(k 7 11 0x214ef0d3e41fe3a76a1a90aa486a02cd0a96a888c059ac707f19ca144476a3b4f5489f19c4ac4480a8433d3d9ab30c11768e94aa9868f90af8ec858a1371d1218eaa5aa09ccee1a8eaa45c8854db05da2cc9aa54c57ec1c909fa354ed02ba15470d0428ef0d41dab213f552d7)
(k 7 11 0x152d71fa8e98218262bf47e8a93061aa5152629ab1197bbc3f47694b3994854bbc889dac78ec1c45d114348694288c75524451d668c13f5111474e5eb21838d521a8393d4363a3b420e44c34e2d588aa5af33107549820772154aa91dec1868c17a8b335dfa28c41dfa222b33bd078eaa58a041ca49ac7525ab89f4465e294a133acd9b0b)))))))
(br 80
(br 145
(br 102
(br 119
(k 6 10 0x116838cea522a41e3a51501244ad1da5e99e526520e28b0b928ad8aa028109116d3e475154048ec1d1640494c1d36d511d4582fc1d36c7)
(br 89
(k 6 11 0x10b0f29b26a49842a0f494d50f1b13e0f3292929a95a80a05365b12280a2c8589ea2aa2c9ca92b64f4f5a5cd50b4088523283cd6366711a20288d0d3724e3622271235162028123536c7)
(k 7 11 0xc702fd14f5859522ed015ea2e1012fa1d8e9b08d26d3e13e6b26d52136bb1aa9f5e85da0c9b63c4c4582d97c5307d4d952571ea84a048eb553e26c5da022eca499cca405aa8b153329aa9f5e8103355da0c4685f38a2c4691d428716a8719aa6d8f07)))
(br 84
(br 106
(k 6 8 0x24c4751735a8c4991d23b0b5188aa4444c7516ef2361ad3e09590c751707216d70d75e91556891485da35d1342d1145489c86869b)
(k 7 11 0x46cc71134dcfa84a05111465d859a363624c9b1aea37f8bb26d8f1d063a1c44d0763973213a83288724c9b5c89b639d63a404329594250226d8f071027fa423fc8151883946bb63c4c2ee6e7f9218db5e6a4246bc6c4d9aeff1366bae41dc5f4db1e4abd0b34de122cc4de2ad711d9ac1e362ec9b08556acc5d936d77f841e5a954944dc5572ed))
(br 96
(k 7 10 0x226c746cd42349b63c74f5046e3b2125235c778dcd53e11b4dc55a277a949a9214d8ff22a27cff89a6da22e44dc1c4dc55deed1451773583935495ae25c3baec92c6c92aeb2910e4d885b5d2e41c44a6d774532842d2ed71ae35cde25cee9b7f8ef26a92a6d8ebd)
(k 7 12 0x215aed100de9b8aa05de214589da26cef40c549089b2062ad568ab4779391ad070ea9b90845c1c7fa6e12bd04dc74f52b6424a48d87720652d744c3bcdc3fd36f52422148146cff4dbb5a21fe408ff4dc84499464dc812a937095eaec20e89a151a7783690a7511342a35362268d1458888317d019a9214753589a6c0bea34dbbe2a20e5dc84839161557626a612ed37095e8ef0574890a8aa6daac7))))
(br 140
(br 141
(k 7 11 0x1a286a94548a99b8f935c7ccdc639664d5377cc4e2aad146484968a38ab44f22cc968b311c9b8ab4522115569ae7d22a9154bb47685d966951215dc4e5a0775dc1c9b1254bb5d824d45da9f2541c768f9928ed9ac4c4ce6a90b5d52bd20e59848892a2c1c5e9114fc4c05f2e9e53e2955a44522b39a8bd4461a44cff12a077a3c4d379ac458ecd)
(br 133
(k 7 13 0x6897b090bb25d7ac114a4d55b151355eaa412e1767d35d459aaf5820d124a948d048a95a22ecaf28c919aab62b2917a0a38aab45daf4f21099aaf5528115a7a8a312ec124a9aaa57aff15a5189f1769b176ef11d52a0d822f4bb2b4ff564446671d54c348e852c75de45c22e9552bbc19d4abd26648cd6524dc20f459b96c528a956cce1a20c48acdfecd)
(br 137
(k 7 13 0x9f1826699c6399a23ac7518cd3045689a99d9a4a51d2f4f960d149a9f2304cd948ed335fe9117a568cd33b1e966b15a344bd2b5462b5222f58223a76cdc56bfd521665eca42456654bfd9a7b0c133456a465230456aa5fe2f4518f545506a5ab58e9b152768ad182bd3344a8c15ea8c779f268a46522f44dd52ed408d12a454d3f51af5fe1328a9eaad0933c92554af4494954d5325eb358ebb)
(k 6 10 0xcd0a93360e2f4c123a869daa9335de2b44353756aa44455a48b35667b17a54863b352231c2961a4458ecd418bd6ba2c304cd948c13343b51d3aaa61a106cd1de41ab58e9b))))
(br 150
(br 141
(br 77
(k 7 11 0x242bb2227ca3aa908e97d01af94344c4297e96c71255d8754b83aa1c2e51d1bc973ac8552bd15244da21d572ed0ad63863ab4a4a42912b676d0c31e3a475730723a76c4c92b5d52d522a41c9aa2e8688163ab463aecbe9291116f57e6b1d3b6264741963b4943602cd)
(br 84
(k 7 11 0x5699b1118e484c756c748eb54ed2220d59098f1d299114a921769dc4a845cd6b64d46ac84c7298bd0c72988badb54957c8474de9bcd437a6ef976c1c31c91668814749b87badbe511568aaa451d76acc8893510e4b917215e8d14d5217688ea226f27c4891d3fe42971a24888e9be428b28daad7)
(k 6 9 0xcd09127d9a68c4c5eb5c2edda31cbb5e9aa4745e92a59bb59b0713e23a80922cd598bd1aa76a8daf271aa10a2066ab3568d141cd7518d12b5072cd8e17a63c1c48acd9a8d)))
(br 137
(br 93
(k 6 12 0x88b44bd0888752054b9ab1d5a4342066a88b1d9a0db215e851af440b45da9b0bd2da4233463af63a88921194334b690a04b976bbc4455a31cff5e8b93fddaa9)
(br 77
(k 6 9 0x1332022048556d14910ff568869ff215e9216a91d76aa456a962993b13b56a0e0ec70d58e837b55221d602204779bd5aa3)
(k 7 11 0x31c344c72f9aea33bc5989ab34cf4b28a11ab34894b0ad4895b42a34a5bbd8e1ab2757848b54953b55b0d54898f4b5482a522d50eabd08110ac7469214dd52ad519ac3b442922d55783390648acd9a35c204b356abc202b357922cd4684890ad511d3b566cd7791120488c3456bfced23a28d5a3fced1db5915b1148b55527b)))
(br 157
(br 119
(k 6 10 0xbd2b418f1d4455a26f2f35c97b1d7a76899c348ec1daaa913731e120ca6a98f1d83933252c786b343b6122f4ad8892f8684508eab4cd41b1c418c7216e65b0835699a5e88576cde0ebb)
(k 7 10 0xcd19a63a34202bd35466a0d164a4d53450d22a2e6728eb1d1a23ad543435b1c5d93e245161ad8f3754c1c2f5761dab920ed554b5c1aa912ee4a2b4bb86a020de41c450da18d56b88317b010855c9aaf91062ed730d088ab5065cb1e0e9b))
(k 7 10 0x2ccef0cd5983fd66af3351a26eb35488521a769176aa3aa923acd779ec6a89abd4ed20ed5335063be3a17a0df116aaa5ae8b1aa8698e54906222cd20ed5488336530d10d77c5c41ab71156a3a152ff10754b55ae9b))))
(br 133
(br 81
(k 4 5 0x4895a6b17a45c1c4555a2b5aa2b437b563aef)
(br 72
(k 5 8 0x34454843bbca915eb38aab414b2920f1d7782ba948d9ab342b5f26683351d35cde8b1ad52d5)
(br 54
(k 6 8 0x4348ab449f2128aab4869ea4348ebbc5288356cd62abb05da961a107350d641a953ec115e5d86b4f92ea916617a773bd760d6a93bd3e4d49abbc34902272a8ab30752c3506cd)
(k 7 11 0x3555266a2c608ef10b0d66a0c2161a8e982668a52f49a8864bb353e214c12a486a3aaf5689724a8ea2aa96b88ea2a66a0c2b4cd7788b19a771620c70752a0e1a22d7b455d924529aa13f15568869a2f510d3bab4bd5d841b44474accd55a23b3510642c354a9f10e1f52ebd608206b29f1162b4206d2bb3b83bda53f0d09f2055a5dbbd9a5b))))
(br 141
(br 89
(k 5 6 0x3b446ab4c708d8ea229ab344451d5699a21c77122af22ddaa9)
(br 107
(k 5 6 0x88b44474d53b5532123a17aa988856aa44f8ed45b462b35)
(k 7 13 0xad43b1c469529f03564263875608ed4898e6a22ac12448533466bb51a2f4d55947b2ed1515a5dcd44a921245aa2f4ad3366b111aa4a8434691518f3560c740af3548891476425dbb552770c12a61a09f609530d0c1ac84fb04bba299a3e523357689f22cc713f2713e6386a98e6099a5dc4cee1dcc715e6099a5da7ca7351574ee6a9caa63b07)))
(br 137
(k 7 12 0x669833520e45546484c721290a2aa321266a2b0746cec639462448aa3ac7090a2aad4758ea3468a30ea4893e2bd5a2b54721548f931d350f52b58f43a59ac122d5578ed2f58228c9117a7ab04cd388b330419aed59abc6ba8d1a435151215692148bb4356422b491a5c75527b17a8883da8677090cd57a6689f76c1c304ed126bd90bd4e2444bd15a0cb5d5ec748ea2a488204ee7b90bb552bb)
(br 157
(br 131
(k 7 11 0x3bccd2a44297631d9b2909ac459a335aa5140da40d55df0976856a8d4586c9c63880c24cd9a8404d5669068b0da488e29f9382f4a55dc242960220c8b6ab35de0cd329aa6b065aaa6a63c25531d066a0d1602da0c6b9485b1826b8eb1d1a1465d9173511d35b1d5315)
(k 6 8 0xaf21abb31c7a9c484a2a3061a4558e8d12108b90aa622234a98ab5c0ed90aeca98895131d4515b21868bd0a597c745692f5dbb612ef))
(k 6 9 0x35642849294459a48876aa476c25ae28e3a8b1da8487f9da83252ad868912b4a9888b32a484bbe3a7b))))))))
(br 140
(br 65
(br 102
(k 6 9 0x88a9421a7cb052aaf2220bb30c461a1232d77862c44c126a4aa45f22444a9354c84dcd5231163ab424d5a185114a9115284a9f217462a52a59ac4522b3)
(k 7 10 0x4aac450e26ada96296918889b137137aab412afd2456218468a42639e4688f589bf468911639de42df29156aec488899fa95295a24dd0b0a6102913dc4d8a1227b2965dc4c8aa124849ab45173e5230b56abc1f3154355a52885a54858fd455354093744df2ad12145cd143616a55789511326d02ad085c34c74aac44866e2870b86a95eac1))
(br 75
(k 6 9 0x2455e5ec6cbb0ed2f4f63b43053ebd8d8ed242205fabd5db44548c5588912a452b36222edea1217fa26a947424a811f582bb5ea6c0ee8d1d5da7a91110d60bd54a113448fa4db04898fa4daa57ad7)
(br 87
(k 7 10 0xad0c518e9aab5db1b0cd4566e90a1b0b11b4f89f6283d8a5a051b31cb6771828d92945d0b4098e5f56c4c63879314cd4f9374889ba527fc4c4dc4a503133dd2c2a49176a522a4612466b1b081484be5452139c2d5ab3)
(br 94
(k 6 10 0x7fcb42c481568ff4dc249ca0e778ef44d1b568ff4e536fd13e3d4812c55ac708da4d5a25477ab5462170929685c753e4db044091daa8c19a843c6d0b22daea916646cc74f8e22364da7d82cd)
(k 7 11 0x454c248ab445835ab468b5cb3a585326aad44c4d55ab38daa48995a2a4d1435ae4db0427c63a369aa4566cd15b46d4b4555a3bc9b102639ff1346c34626b15189166876a3ab322c9b98e7fc4c344b335ddb1b54cb42055a435366b826e26ad6399af5)))))
(br 75
(br 150
(br 107
(k 6 10 0xbd2e45eac4172bd888f94461a254896a85eb55362544d5124a936d51aa286d5909dc4da6e2229acdcfe44501369fa26c8990af636a9)
(k 7 11 0x1a2c5588d15d81fe86a55527b09f5e95243562475112f4ed5c9a31b1a25caecef1323a152589d48b9f290a447c9118686aae642bb1f2292fd4857b018d86a99a5ec450d242484ef1ba18b11214aae44461a669daa91fe2e4b11d63a16d211de0214c3fe7ea35daf6269b))
(k 7 11 0x3444a9a21fa5ec2c3f5a25caecef131433b8ed3349098a2a5216a99b4388812abba1ae5170d55db45ea1fb3921648622bb19a7ea430120251576298ff2429ca8a8151c4d7a9b0f5608f52e44ab564221646c368ba9b90b54931da1433b937216ac45522128aa22d5152ed115424ff35536f56888d89f8584ad247fa8b2526a90c0536c10fa448ee9087d22489967929de16494d54daa57ad7))
(br 99
(k 7 11 0x4fae47784e5fa8aa8e263f49aa8e0ead2cc519261dc9359c6c589075c8b1344cd59a2c4548522aed5c841d09769aa8a9a46a9228a9dc41cee44cef27883bb4be85568b94742fa26484c183a7c4850a60ab57a9b)
(br 102
(k 6 8 0x41c60bbc609078d9aa9b10a24c9b8b9072149377a94a908396d3e13e80af66e1230b41c539485e9eb0b1ea8b7f814d3f3d10a5ea6ca4c1e36b3)
(br 96
(k 7 11 0x2b44f8419572da7d5a8523a76a2a12aad28c7ea7e5235e360a98ea2a7ea7d733b0d16b91341d21344909a3372e6764d636931da34452a7dfa8a82dae4839fe526364f1728dc54ee3fc68ab4b94989f0ee32a367fab4b942a6c549462553e1026b0409fe6b9ac4c7ebbd5a2a493212949358da7dae3f52523a92c6c4d5256bbfd36bd)
(br 84
(k 7 10 0x21c43b5cb31ab0b26e7f859d2c33ced72485aa6b0fd689075c8d16aa2c6a88b5c8a4a3b0b1ad5a1cc3f8d70bead39c6c409723f4ed7f9ac8b59a14484fd5c935485aa1ab131fe6ab5e960d583b4480a0eb92cd161fa8ea54ed14c7e9da56ace36930d51ab139093580881484aaa4b015c9010589de4a84c2c809adaebd)
(k 7 11 0x26c4f9dec52c4454fd0be83937214a8790d53c9ac852127e90a90c1cd74f86aa6ddead226839ae424f59b8f59490735e3624221673131366bc25aad1030903397a835a129cbd58a0d69f6890b46c309511396ac84f22050a6b56835a7c8b4dc8146e0e4b4fd779091fefd1fa3fcd536ce47f984778d52fa1536bd)))))))))))
(br 93
(br 145
(br 104
(br 122
(br 126
(k 5 8 0x11e7f8ad97d3abf09f89af421441e829d5f92eb1042a7d2256c1675327e27454c9351f562c9)
(br 133
(k 6 8 0x17a64ce45e949262b12f4d54ec244a8fa0a394ac53b151064d8ff1f85b6529aaf44ccf4aa27662f1)
(br 91
(k 5 9 0x324649632d12d4553250992589f411ea160a1211643c1de2bd1094b9e2d5)
(br 77
(k 6 9 0x4442c53b15113456522c53a7892144dab431da5889d2f407a9da49e2d5848d788a3c3c5323c478d057a1069d58911425aaa3)
(k 7 11 0xbf1925fa1421592193297697aa32c42c57e1262c4e6bf1216a962839d88389890c3d156ba744898290962518f151450b5c28a78a7cd6711da5e9aa589560e0fab1142bd84cd4419665f8bd0d55fa76423b420e86c90bf38a7cb18a8b12f45fb56122842f942a3898649da5ea8ca1274a2a524e8ed274c938a7c51a124eac45884f9cc634eb560f27)))))
(br 106
(k 7 10 0x3fc548835bc4c2169d41b5c7f93612d4e9631542426e7e90c45ae9722a969154244dcb56221248c9c4aced49a6c4550b3b89b49b5d3abf04da744daf61223c9b7f89b2da4987724d369d10949aa5aef1)
(br 94
(k 7 12 0xa1095969219a851a764a10e8c954649c42f8e6b7051a75429ba28a2a6ac97ec4c2cb21494fd34843acc929fa8f1429b858fd58bfc49e0e899fa44c89a0e4da844d89b50946f19a89b136a192c244bc1d5369d212b14b8424c131a5c1b49d8ca4c2aa3c23c8192a6d42d7)
(br 118
(br 107
(k 6 8 0x2164226e5a991494bab4429269383b85742c3d368ca747f82ba157ea922a48515244853191513a7fa0c5153b254d89b24d52a1)
(k 7 12 0x26e1429f838a12fd37271461dd22254a12a43f6ca928fd26e8a9da08a125c1529996899206ca910854e9520ee9db2a1c508a151a6cae1658ac642154671096d4d46fd1469b348649c4a926d3f131fa204c9b28939fa9d2a68211944d3a54d052626a23e3254a4430492a16829b508c12cb213f4d2ff))
(k 7 10 0x4a4c91629b12f9b87358c2425a8ca6652136a15891942d931304792e19c71419dc8513694a8562d7136285669b92b2233784885cd450a1625ca134ca44292e2529b50ac6264a452447cdd43110ee4289723c9b50ac5aead044d269d153899fe8512d89a5c7fafd324b4899fe8509d89a5c42afd6221442bfc969625193e12642a0c774ec4d92fd)))))
(br 118
(br 84
(k 7 10 0x426569b213070ad355463560f130ad7f9720ee936ab5c898899dd721733b3fc1dd2a1dcfa42c4d1e24c9112a41d1e4450f484eed56baac2967623dae1733f23b218884dc749bc24d7141848c18ebfd0abf0ff84a3a14709475ae13e6d0ff31c3c7f95640a8cfa4891142496a5488a2626e1f251132fe7e5855195c5572a1)
(br 94
(k 7 10 0x226424c13347e9a51e15b27243196b82564228e92692572f4da5c28e2613ecd838c146454c9f89bf51e3f4ff3d44ab3566c907a9a6428499a3fc205261a52ed73181a5ea6b94b213048c907459194d51ecd3894511ef54243fcfa1b51ec12364089793e6d47b3490834a3c71a0925081a4a574597a7536a1)
(br 99
(k 6 9 0x26c4191e59883a0d36cd1fa0814869288a0d36ad1fa23b072932f12aa29e536b90fd4788cb34ff59840bf572c9)
(br 89
(k 7 9 0x7fa227ac6452b34889fab912640881528fd56afc04942502cd9a89120ccd8c8912048502bd253540b34408cd2746da4ae536a122620e913d44894283b35139a8ff3d4455ea9112a50b36322642273548a15fac9)
(k 7 10 0xbf2845f84ba7536d522a23b15063489151fe6350b366a1298a97266c3d3645454dea11f1350b36323f43c92e9b1fe8cb242ace24db56429519a26b0744d925c8334bf271825c86ba1a0f13508a11070fb133d66ac9089cd592fd478a54d4286127ed8c305ea528a19ac9d7e304b91ea6a92152843e4a85608935cafc4799a515515c91b204c19a91b90a85369f)))))
(br 132
(br 94
(br 80
(k 7 13 0x5bc4cada924dd4b1d22644d6e52485cde3b4508131cfa4d91312e47b5c80a261bd829b32880cad0744d375285191e97a3223e0f5b09b63c045151e63c4c8391e51cdcab3513b5253f7fa6e3fe1e5192ba283a9029b63c944ad377888924c83a2d3a4dd2527ea9a6a1a64251c4d1ef5)
(k 7 11 0x11335cb312128cfd28a9085551cac3e93313478810c1a2a1e51c95011464e94947c4d36354b12745889d2c493451370f137216ba5ca29ea9a935839353d50b2a6564043549a995034912e4d5022f83ecd6032b4d8991ea9a9e49aa0566f1))
(br 84
(k 6 9 0x10726cb311183946bf8ea940c7509d4998eab45fbf4899ae18e51a6c51b5de2242b923a4865a4eb5d56d5)
(br 99
(k 6 10 0x12b5b8a49843aa853626e2a475fa5252d136a19aab492a2a2b5498ea223c449a6cad0aa4d85526d02a19ab341214191ead5b936d5)
(k 7 10 0x13af514afd17217536216bf26d3ad5256839073d4cd5086a9c466a42fd4787aa744d63aa52227a8719ab54cd26afd5f8a526afd13578b342da5610b455fb55369f1fa2922fcfd40ac53a474fd5287a8b18c9fa83132292692663a1ea7ea3d62bf22226d498e8819aa855a2949aa050f3f59ab3))))
(br 146
(br 94
(k 7 12 0x44c4fdfe3f4cd1f6268f149a28d57a8b723ca389858a74cd0ff878ff475461bc8e9868ac195a6c1f6168c81f58242c3c60963454db5c44c8ca172b4e45f7a9ae44d4342ca1cfc85cac87a26526168ece489cb53644c7fa3a9b136d754913126d70ee0c6ff46cfa474de9b6088998f1942c2ce168998f352164e9025151e4d6361c48163a6d9aa1)
(br 154
(k 6 8 0x142f117e4a93ec10b127d82f506bbfde2d50772fd627abf417f57a091346526355ea06f85d5c4fa6455e1689a0426c8189b1d42cd)
(br 149
(k 7 11 0x1aeb121e26616255824650b26c4eacc8796e5161628a8f8ca5562f52266b8a99d8c1232f17a84ab04a98ea941430b408b328450a6d4a14278a2aa8a6c2ad8eb71422858e2852b1908526d430b4cb344d87a93a66a556e546163c552d5)
(k 6 10 0xd53bc4c1428114299669aa9b017e9d85ac5ea14240a6d9ab304754a4ea853627423c8b4ea32f55889b284692944da059a2e44649b889191029b50b344db558e2e423abf42a22a51566bb55533f))))
(br 160
(br 94
(br 107
(k 5 9 0x10b2a44d8fa4ca5c388ce149486369b26e4ea4c9a9ea8f3792133532a1)
(br 137
(k 6 10 0x7ab0450c1c35936b712e17d42a323c599212426b1023f4e6b32424e8f57e8f566a3d9214a4dc84cd508485ea8f4ba6426cf53347abf51e515351454dcb44d51ecd0a32de8a6689d90bd5426f)
(k 7 9 0x47485bd464a563f52b6690b3f52b7aa3c648f12854a26af13249a9928f26aa17ac1c22d927888b1167ec9d4a1b4fd669273f4789fa997aacc6092a808cd09d3060f1d1074793af519b0150887a221c602cd47495a2225e1e1326b83bd5e29b)))
(br 102
(k 7 10 0x16f131eb191eb0b135475427a9b45b8f54b5330f21644d0b4650f4d85fbf45091e23d37139aa7c26ac9294a11429b369fab31191135ba649d1138ca85064652b04aa6592465431347864a54a1598419e2991354ca8536c7)
(br 106
(k 6 9 0x1e24aa6c7aadc968ff09b7a9af0778cd44db1c7a9ae1bd360da9b4c86f15b255368b528204991bcda9b5cc845c8474de936b844e5a4ad1341e3ab922290b5d5620e88a6c43d1137b5de2a9)
(k 7 10 0xf106d45acc954d44d6ae88aa44a916444df211136486390ac92ae9da964217e44d92850bfaba966afd24e295362751d1632d183214a8789830b18278a6c6090778cd5210bf25d6264a42fd4f89b1fac910f4e9fab112a4da422546d7893a7ea6566f5))))
(k 7 12 0x3d5e250cd47ac845c99a24deb2b1166a87ebd4cd4f9ac6a919669217a89ab3427e6a90bd60e3fc8cb345b915858ff8cbd6568f1aa1fa90bd47eb353e54afc668499077ab547a98e24e56cd10b3559a41c4acadeabd788f51ea0aaf578af4217353d57a4558ecd50890b54cd5fa6c5eb5c9693d2742b543278a83fd0a5eb25fa1e25c92117af188a2a9b2569aa423c52b1919250a2a255e30b3f5eab3))))))
(br 137
(br 100
(br 118
(br 119
(k 7 9 0x214db2d142c10d14e868a14c150d1496a6a275a2fd25a7eae454652b4824d729f274a1a29357eb348ea5228f210de23cf61f5565151b49cd6ca4c4478f7291faa2c745bc86761f4550599ee6a7508fb08fa68a142a67b9493f0f74f8ea565a91)
(br 126
(k 6 7 0x2f4938bd9ba7c93ae49088596866a049910a96a466ab312e26ab342855166852a64f9f5322433b4d49a87d42cb5224b493a4296a0c90885969dd3ad1)
(k 7 12 0x1b42f53550b345e9a2256429d142284ab1eca325b354a96523694aa7154d5a225a7559a447c80bea396a452a2649128ca2a5a9d6880f69596a45665526a599317c84fca5a21462a2f536a54879428512a5994324d3b7c89368a462a2f44dd0a9f0914f87d5ea85822544897aa11264d542b3669c44843ea857a2844a52d3ea45a210d7ac549d334509357a8833465a910ff34841a852d48c852ab7)))
(br 104
(k 6 9 0x5548c648cbe448c2c85c34a29219a88512a2749fa2c465abd0a2a164e9a89d858bd215fefd042ca6720da42ca62a12ab7969faf5)
(br 160
(br 62
(k 6 11 0x254ef01dd2ba2c2d3a1263ba55830d0b79681ed424796f1d60af42f485c3582f50f58593e0f59c8b7a2c2e1a28a42e6aa123d7a0a1a2ca5de3bcb716eff63b3455a1a639defd)
(k 7 10 0x77bf44852d4758e1fa85d14b986a7477a945090b3b9f20da1b4499968aa17785ba74778851566aa163b346693a0f53d8a2994f547b3542bd1ea2942556ebd9090d4e89a94a3fd0a4d5eab37e94527cbd10db49faef11ec70da2de1e23c8c84515caa8363a559a99))
(k 7 10 0x2c2cd19a1faf547af4334fd5cbbc7e97a24c8f6688ca3e3ac70f53c8368a551cacc78a9372ae421b455b1d9a9511d52848c552d7a9215e91d2430b7eacc42d297aa3a216cd3f43d4da951fa77869514b442cc150d157a4b485b3488c345e8b14ac74fd7787a8434f550aacae3d563291de4b56e7ec758e7d))))
(br 85
(br 118
(k 6 10 0x8c85c95b537e91915a5cbf4eef9048b363224496b5448b356e276f97ea54304b97ea7c2bca525a914a9211f5422543ba4cfd2457225448b548547aa442942244a14455a183451028a8ea4acb572ef)
(br 132
(k 4 6 0x3d49abf4cd1faa93bc8592d548ad639df11)
(br 146
(k 6 10 0x2c41dd531d4a4608a5355521aea942d3a254893d5fa3f50b2167e9dc2dd0b95a549f0b740942c766d04588a93be232d12a0ff4452ab14e94a4749f31d9b19)
(br 160
(k 7 12 0xfd0ee639529d152a508f54b547e90b3f5027c98ecd0b9274a5869ea1ea957e88e94a47aa5aa11f352170d3f42de56879fa9527c1a56ec766a645483bc9d58952952961a305ea6a90b4d4770f59aa549f0933d56ec766858a3ac73bc968b17acd5fa7d)
(k 7 11 0x10b4b5190a29828f28e1696c34a912950a3a23a88ab65aef0f5588549deb18e9aac719a2549f8589527cc77e88f549153d4cd0f998bf4a9878f51fa7aab4879ea4f88363b363208363ab40f29563b346384ab1d9ab712156bbca9968484915bab4cd10a5192d46642952a466b1c96bbe9e99)))))
(br 80
(br 150
(br 118
(k 7 10 0xb3095276a6d106d12a691f6a6bd19a524a4a6acd4f86d334a0a757a204a0a75a29b1363e86d245a2b709b1f68a1f54610ad70b67d09f1ee529107d244f61f491a9a75a22048513b8393b4796c9aa459a5242da048a9b4955cbbc27d7248946909251724d9d4952161ea9)
(k 7 12 0x58b1cbd09b3bd9a7a97b411ea3bc4daccc75686b9e57a2a6428f2c766a644e84dac55a5e83eaddead124aa0863ab4cd4c84dc34f55887916e519f49584ea6ca99dc957aff1620fa774a8d10d1a29f55a0c2514da40c945512192a12750793db5c1ed467d5e9350b327e6a5b244c766c44568932dd8e2dd2a5497a0ca3eaf4f5a085998ead1de26a4a9e58ecd19a3caf5331d))
(br 140
(br 118
(k 6 10 0x1224a53a90bbc4e922b304ed96424d5291353e923538ab44294f54d49d15d4d5ea6d9087aa753584af42f64a8a92a3fc4da74ea40aa41274154d2a5988f779552aa4a6bb0f5e847bd66acd)
(k 7 12 0x1291a2f92168ea9459932688d17c9092429926ad1858a2a734f8eab427e3a12a9d58909162c756bd4a287d9c87d30452c844cc266a28649a7428dfe7d265097a87d0faa311e3e526909b47f98ea92ba1bcff3488124dae14136a3a8f20440c2c934da764abd22215c8f27cef08ad4e5288a3a9ab1d3226494bbd1152888a52f51293e8794cd1488a1e0e29363c941ea7da289363cd57acd))
(br 135
(k 7 11 0x2f49f90bb4455f21a31594a3a2868d9ddda21a8a85ec6e4b291828abe4496371d2861de76ed49a6c0935ec963a4741ed0b212428ec5450526344f72576aa48694190a4a7c91506da2a830d0f6345072121a7fc95da29468c55251263ebb652254bd2a4c713b63c1e3ab7)
(k 7 13 0x7ab4449a8a51af5110fa1f4c12e4a586860cd57a4459a3345eb063a1470d2f4c718e5e8b127cbd31cfb4119a99425ea13ec13344fc5450d6626ac14f97b4526a9113e5ec85da7113a6689f040b34c13d9470d12e3d946bd3e93526b69287450cd9ac5532454f54d4bd8489c9830d0aa4d6baf52522b66b1568c2c4461a4d57a0fb5d8e9354551d2444795e48c85daa9))))
(br 75
(br 150
(k 7 11 0x424991fe0854cbbe3a4344ebbe2209f4a93aef76ae44093e778ed8788e85b76bbd22cd0fd3fd5386ac4808b7a08d73bd321269a96f4126a5b91e998e81f51e4968a6d28d21888b71ae47a649fc95fe1028f1fa28cf29526ddabd15a5e9ea3d4bdaf89aab4778aabd17ab7a982764a5baf62213e408b72b89f2dc8115ea67d15e4d8fabd0ae4093e21479244813d89f1ec812dea695232779fa4da75dad1)
(k 7 13 0xd13d49b068c95da1124dd063a14168cc5f2fd1f23d52a1daf56897ab70f93f4ed4e8f922a7eb455a2169519a5692af915a12af97e87b0ad2762a4ad4ddad15781da75255f2cd888529f4ed27dea12a2426924d1226d032516223d022c51d54c93449bc4459a2a72908f2d9470b16e5191f1d609f41ea9ac855a514fd4851e992221e642484fd40bb43fdfa1029b1dc408af4e92a7b24e4a425219ab457b19))
(br 135
(br 60
(k 7 13 0x5bca4f9136549215bc74f51f22dc9b94b348e9eabd152d502a4b79da961a16f1d5e823a935ec6452a3a7ca6c26c63a0d2ab76689b136ff7a88eaa4b76ad05091216a9157cb44344f5908ad12d4852abd22a96b463212d4c922d10f6498d148506955b94123a346333710a49cac354855692b2112a5c9a32d5492d4aca1a0e9591b3bced36ed)
(k 7 11 0x345251666889db44f590bb4344f909d255a2ed57868ca51d3b65a2c51d166ed7ac644245699a99639417c90d3d5a23e4d11dd2b7692950490a1aed4744c93b50ddaf949a6c5989dac58e688c78e8b92b44a9419284ad4e5ad1768ed0934c93b68cc5f2fd1f20c29949430922ed4a8f535449848a4d32cd212ad638fd25290bb484a42d51db2d2bc6a86126490a5a9176bd5a2b7))
(k 7 10 0x9d3f43f49d5989528eaea758ef511d7ab04908694458e7ea123e48128cfd166779157ca442dd43579eb2176ab43a94a4c9da4241ec7148bb5661da9177876c45f2095496229963b34949f2127293e55a09d2555ef97e88aab4949fe2bea69529657a2296a75dad1))))))
(br 133
(br 89
(br 100
(k 7 11 0x7b22a812459aa110f7a99a9505710f7a97c77ae8770e65c97d0a0cb4f24e8333a9415f3d14257c7478c354a1221cc5f579fe48572857e888a6248c5443d2af1282fd7a9370a19c495a865fa2abc484e6a509578bd57a991fe3fd7a454fd2f5ead1)
(br 95
(k 7 10 0x4586bc569226c91888d72851168a74a5122508408d34927ea585f0d31d9bc4612ad036c95024948b24a9188b345092210699568428ad48d243f4914ca128326b255893521b113fc4c849e82fd58a75a2f5)
(br 120
(k 6 11 0x2e415e99345098aa741072b5889aac52af50ce848f54ca94444f53692284b345166e38a1e26b434dd2b3fc255fe9a88752c7443d2af54c9a20a39bc74515359bcae12bd)
(br 80
(k 7 11 0x46cbe4a9de2744eaf4cd92d7c4a8cd778bd26acd92d2c668a52055e335ae7fa0c1118ab448aac53a21a8aa2d0952909569095e8309227b4242f8ae48a2d9b371ea669a23d4cd92892b5d09335023d457cdc3365e204b9a1a6ed78889909e474bd2fa2d4a474f50bd95c95ff0f)
(k 6 10 0x3346695a52abc50d3a5699af50f55899a09d7aac4978fd3d686a54589d33440a22ad0af97a961215b110ff95bd53235cad15e6b9fefd1114ebd5a22f4991112959a7ac247ab44f30f)))))
(br 81
(br 119
(k 5 7 0x11184a3a9d11d44612ad0ad88a9414a7d789190a595bc612bd)
(k 7 13 0x256957abc450a6412ac97ab443d47a97af13266e3d4849ea7f8f5a0aac7f97a2c4bd7ac64345ea4257af1326568f0a1409071eb430d57f94a1ab25265eb2b4a8889ab090c9356a6838874fe861621bdab0f0396abc486b2656f568a0c7a85ebd65612b3f15a7a8975ecae3253d4312a508d17a88725d7b2b78a6c6a8a91aad14288134484ab5423444da866327e221324a5926ab45eabf))
(br 65
(br 104
(k 7 10 0x212b114250d5e8109b5fc4457b243255e7f9af0d0af8aa1e3fd098cab46b97e10aff13aaf64bf413a4acdc2766343578a9a869d6b87f929495216ba757e04ed031543d214eabde2d513a2c6ba2a84dbf424efd4c8fd58a757e2c427eaed0d3b1113ad58786acac2453329788a125592f5)
(br 132
(k 4 6 0x2224451d529212055a2859aef)
(br 146
(k 6 11 0x244abaa2a118266d042a36f55deb1916e529ea7fc3c528bf6ac8404eae4a50decdb9a866e0fd5c99a52dcc8899a52d0d7f0d088afd194e9fa6abe44e98227491142c152840a859aef)
(br 160
(k 7 14 0xb760a4295242ef23a2e4c1324649f68a1e2b1324da9084acff243113a932b92ae204ff4468ab1162154de4adfe57b253a119ab9074be8a9d25655e3af1057cae8a26cef2067637b044c8df2152c34368a5878304f112ac924d5c32657450c1529926d86bd45890d3e592fd23a325ea2e73709b284a5369fb430b70c9b9cbe8a14281294db2b8690f464bf4ac4c93b437c89da948e89b86a85decd)
(k 7 11 0x4a8fb0d0ef8a91923a51676f186a945fbf43f66e092f195bd44acef090c34fd9dd0d4a1f46d3f5eac921a8a8a1c854a3e5214e8692bcf5485e2d5081509facd0cd5086ac8464bf516252cd3f4958d5a1c852a485de99)))))
(br 161
(br 41
(k 7 13 0xd53f485088bc445b269e568bf9284968a44642bf095588954cbc4458974ab261a242bf6a8c97eae47c962569fa242bf6a87e8a192a5d7ad70bf4f864a7cee3250a24abf17e87be45fa7e2243cd712e9b5e8c913f351254091117ec936c34a29379a8d726e4abd50b344b8c926e1e2fc2fe6ac94f850cdc50536972fe1a19278ca49bc644d943255e8f13247eafc2566292c3da2f5)
(k 7 12 0x3f47c9decd13a52bd44d9de1dcef26de26497e26acd43487bd4fda09f43c572334f55087ac3c669aa435ea5ebc5362f49717aa16b87eae4d5142cd3d57e8b077194f52e5ae28abd19a5ec653643cef1ea66a6c909ea6690f4dd7ad75086ab5ca4a22b9334f55fc946a9fa2f4d56b835e6ea13c4c91424eafdead11ea3e44caf47ab45ae3bc238d12f61e524b937a6de234466bbd9273))
(k 7 10 0x21e7d424849725299a5ebbc5494a4b89b8a984b544ab344ad2af55584de6abd232cd17a68bd542d71aa2e53a116b9294cd5088b1424eb45eabf1722e44ab35ae2e4951fa7ab4486a3a66bbd922f4689dc908f568c1c4e94a6691d5ebbde23f45e9aa7a8356927a94d56d717252919568a5334bd7890d3343e9331d64bbea673)))))
(br 141
(br 89
(br 95
(k 6 10 0x2c51d19258bfc3f652889538e9fe26c498934dbe48ac44ff68a743d9267f9353f5aead126a50812453a444c925288a6a81508ef4d51d2964acd)
(br 100
(k 7 10 0x3be3a86a9438af477a6ecd065499190ce891954afd0939df1d52890aa69aabc4bd728e9fe857e9451faa51de485017ec743f6a6ff5ea6410a7ed14ff5eb443f442bbd220914ddfa85578fd5c848a549ebf5fe2f4852444666e23a1e950958ca6a77a859aed)
(br 80
(k 7 10 0x3fd629d21a4dd0f8ea948894a9bb344b5356b94566936bd11d528ef26c4dcb5155684dc84f15ea644e97a43d9a1729d2f5f23c4499530f8e8bd26acd7fc944462a1af15568ff26ad75eb443343db5dde548931024298d362a5357f94b13548b3423a6aff8c8549deb926a77b343366aaf1153db5e6e35c7f99b1910a274cd49a6c495fe8eaa61eed)
(k 5 7 0xbd1195ea64d11114753a5291d444a56689abfc45c757af1))))
(br 81
(br 119
(k 6 9 0x96be51109acb542ed25aa092d5052e5f8f9444ed98a6c7687d2648cbb622a5142768ad156ed88b5c789424b4ed568a13c57b1d)
(k 7 12 0x15649d9250c744c8ab76a9468992325da14264c9ca93f63a12a54bb4bd7fa3c9293e548fd355a22b4d52a5fe27d4abf0bd3b5422f4d17886a95af93b51d21e5fa147c9a2568d176a8478a1e3e4ff1e31d4baf65617aa163a6c1db5325a50cad2a2acbf1db111daa1548ad3542652e0c70f50bb450c45a2d7))
(br 73
(br 119
(br 102
(k 6 10 0xa9c64f122abf17e9d28a514da638bf295fac91375086d244a0bf57e1bc91788a13c5410a5284da63c04fd64c74232995fbe46489acdd42ed)
(k 7 11 0x68bf4285a2ed1da4b97e8eab43e5411db1d378bd7897e9b11d78848a64ed56890c341b4bf7889990c74fd64a944b4f1889f24b5413c4f9868f114a4cc84c70de5088b5fa5a64d3c4854b418e89da5aab23a7cafc594f9116a7c750a53d1d52b25fa22a4dd22a12824892d7eaac4e8657eb25dab9))
(br 95
(k 6 10 0x23ab9354529214d5aa335364d5fa9f09b8ec349299249c9b19296a4afd5c95a0e2912e44ea6daa13a8b0be5c91938a659af908abe53626cff7e84ea6daad1)
(k 7 11 0x2c643c742ae6a8cb343b51d54ae44d4fd8e93e1fac963855b34668cd64c9c5caa4638cd3b4bd7fc66568f0c73448e87956156af1aa7eae5f20a52464e9aa84549faab1229a9fac98e854ae44a8f94ad72ab11e4a8fd5cb248e9f217e6a1830d5290d3e48aaa572a176c1c768bd33486925638ed28af9476569d484388ff92c64768eda1c3d420cd6a9fe8ecade29b)))
(br 161
(br 49
(k 7 11 0xfd2f47ea4268cb45297a4954166a84345aa6697af10a12f5de68b246494210a6acb4bd21a5ea85365c89b66be41e30d5c866a635f232485e34f1aa43d9b414d822e42d53344b88b50af5ae1aa242974aa6c6ab5da311066a54b92bd9249caf116d728e486be87a6d42ed)
(k 7 13 0x1c49b9dbb46897a35cef88bc43b4e22947697268a7ddec9242779a226c45ae4cd7c85ca2a13ba4a75aa66a2e22bf145325a26395a2fdaa5e82757e64bbcc766842afcc97e8bf4ec4b52e2057e64ae443d2e274995f992cd7c813abf869aab909f9da6c4b57a17a43d528b6ab5c7c9164f98ecd888af116d726c2a572669ae4da845cb25da53))
(br 169
(k 7 12 0x23aa93c48c8953b5fa54aac434fa232325fa9d2a5160fd7fa75a2bf17e17e9f295921931d3f42b4d742bb556ef26a8c9da284558a0c75427d344324ab4a9724650d50bb5de285193c43c5aa25ca15ea2c43d0d528a12aea543d9a21ea96a97a2adfb410f16ab4425552254a52e52e2447ea1e96a54b95590f50bb5ae63)
(k 6 9 0x4d4fd24a4ca22445da2e682ef1a25e8bd445369a83e97b1177bc41229f0b910ad14fbf60e444bd12a444fa769a29f2addec908ec950a4d4fd3b9414edde355a2bf))))))
(br 118
(br 135
(br 140
(k 5 7 0x50a6c2f64ad717a5965f091366489b66bd47aaca7ca822cc7a9c5372544b542142cd7aa0ea6ff)
(k 7 11 0x12f21c43b34f52822e4f25048122ab950b5c5f94214a792852a2950613b0d5ccec4ec9d9f2a3b98790f2436b3410931e49299a5ca868b2f12f9096f418794a88acbcf95ccee869b115508b90d56b9155ca4c10b0d2acd56ba8e7614237a8dfe214a535612a906892b3b09168bfd060af3b276a324c254839dd0d36b7))
(br 140
(k 7 12 0x17ad708350642f5097a4d362a6912864e2b47ca5ea16b8712a649a444a92910ca7d84da4d855d5e6aa166820d67470be93d4deb1523a54dea668a32857b090cd09529642a124263bd506242f947447dcc5f8d14198f534983d5229507b9ba8496afc4b4f547a0d6612ac92f546ff)
(br 100
(k 6 9 0xa31214aadc668ef49e5b0713a4a8b77f9ea5cc345c8cd2e69626e4aa445f96624d2a2446d50b366a20c4899aa12425188348a542d6a1a288348ae64e20ca125aa5a556f15)
(br 95
(br 150
(k 5 7 0x40a6c9934477932136b33bd42cd09d284c61029350d364251577ae4a9)
(k 7 12 0x41c20e9b55d0a2a265068b55365c9e526294d71362056677b3449ea63e526b950c5477c2449cef418a95986893b90c9c848b983bbd2626a3890777a4c54acd433704598d421849d4983353e68c9c83bbc47527572d9070b950c3426c4d9decd2a6b950c54da14a9323a8aa12a151d5454a0e13a509825ca6c51aa61a4d4ef1ab2114a6aa8e1341))
(k 7 12 0x952e45e9730915348947150835c91d19b5309fa8ac20dea9a9ae62a2e612475fe22acd1093fcfa6b922630f64786383c9c425ae55d7248aa4294914988314f948de334919aa4e2a12290a0c8a92290a4e12ef9ba845045098d9a122b912625546d7548a109566cb56e2e4529724b5af1515a23aa0a4d72474ad6bc25deab)))))
(br 142
(br 132
(br 81
(k 5 8 0x2944d542286324b51963952ad152d51194d89b0ef9b9f54226c4dbbde2bd)
(k 7 11 0xb91195297a294bd77a84a2a324851614a4dab4cd778ab4645689aa659aa163a0c459350d55fa6d194f81a64248ab4cd778559193bd42cd3558e2846aaad5209d60a42d728a13b258c92519455294308aac19ba842a51e4d89d28aa126ddef15ea4c6695a49c9bcd4294ff274b64898f19508a526abd788588d2ad33483a957eb3))
(br 146
(k 6 10 0x9347947273bca926a77aac4e9de549822cd353bd9abf17a548bd17aa36099b190af3d632335def1)
(br 160
(k 7 12 0x26af1354a50956494a7796ecd16e15e2757b19106b7a28b790c345b85ba429531d06055ade8a90a545b936c71aaa9498f53347aa3d661eab32a4649424187b4b9569551bfc2ddea24cb75e94a0faa55f8b7559271eb2d4859307)
(br 167
(k 7 12 0x2acbf1425152d5597e7d1527788acd4a907b8abbd423bd7e4051549cb73bd9214248c542ad2b019692d2a4cd17a4ab0632931525e92a49c5e942a93bc589525ecb47a8c15ec64549de3bd7af13ea8c7899214278cd4a919a509e3199b80bf1956a657eb3)
(k 7 12 0x1192aebf162649195296e324b723278a94da2952716252c646496252adea6831192a4ee294cd77919284529aaf16b8d55fa4c9aa6e8c93778927465925facc3bcb74652a25a66add19638a924e455dea12fc9396e77b2490a032d07fa559a54c6431c952f632549def1498bf22a90b249b8c72c501969e3352a47a94a3d47a9edff1959864943273bca922a808b77fcb44e953192324d95277bc54699)))))
(br 127
(br 140
(k 7 13 0x588b29f2ad254a5499650833ea1275106ad25459612a55085894a832cd5f0d142638c74996612a992bc4a850a55932da99f2cd24a25450c954625458cdd2559886a6a712ca968a39acdc59a56a6bd04aa64bd4984c8b192af54633431d9ac90aea55e2254c74eac50621e9520c1069d58c9566f5)
(k 7 12 0xa31aaa91ea92815a9168b54cd41adc18f356689a92f2d16f0f3c57a15ab72fcf109720d6e54cb5ab0911e354bd5194542458883a0aac668a384a8a9dafc4aa02a090184cb66a17a9ad4cb11aa5888fa99462f4b124af950cb428eaa3e5422c65abf07b4c9a2c99387c97aa1182bf2ad5215687a4c4ba1ea314a354d13c8d5848c912b4166a0d6f0d))
(br 124
(k 7 12 0x4ab5e1ebd0d15f88334454ae454b5e1ed521e3465a17e9135cb915e5ca64126b950a5a2be332515e233456b8ef15f1948b453a232912bc49a5ab90d54664e126ef6bb455b1508314725ac84eb468a254bd8c8a092d9290f275a35921e559824e8c95ed155e2ac95495ae14396a6c2d95320cdb2717e87aa5730d17ea08972acbf8a86d2463217f4109196c542ad27190e28c8835bc3d32cd)
(br 148
(br 140
(k 6 11 0x1ae3e834526d71a2af4e868b5c20da2af56c543054b0d1aebd1259786ba66a64d49329ec9295422949957892c3d7acd19a54c254fab10f14aa6458c962af5)
(k 7 12 0x1ead11ae2adeb4109377835daa529c4498cdaaa6c53d4a24d9aef5f87a9b49d335923d44ed4a7a9b45887126cef529ea7d24a688af1a293a6849b5dde9d78c545c9a235ccd2e57e14f5299b159b8295826b99a9b19a7aade830d15a5297a106af15a5297a9b3356f0f))
(k 6 11 0x132459a3154349ac2450e1b41125424ee0d1ac94b3b1a2af418936b8631ae3ca4d5215e835bc3c35ca98784dcec275361367d275a2af8a8a94d612f1))))))))))
(br 89
(br 133
(br 102
(br 69
(br 100
(k 7 10 0x2ac58494aa3190cf4f8897a2dc78a672313324652ab7aa545ea2233911112f142a9415c819a9358a8670af273fe7e4348521a5599d4a1ec3289c99caa4d4c27f0ef2ba8d308f51ea812e4579c88d0aea5a89b49aa4652a1)
(br 95
(k 6 7 0x26a4d5ae8d1356ba0415735468a0c9502f50ea4e9420eb35488752849aa45af111022043286740b5d422043accc38875409fd3abd)
(br 85
(k 6 11 0x83acf113d4102f595812b3f348ea214b719d4b118e8f50b29ac45234f1ea0fca13d4fe4654f4dc1d69f3346d2b3bbfc4d5427a84a94a295533324622d7)
(k 7 10 0xfd4749890248bd44768284af45e9ea6b9222229527488a9507191253bdae26b25489293fc6ba1a7fa950607e8149c4690249519a1bfc8881fbfe6a91256778572066ad79b840bfc9399c4d8ff2966a9191a8448e56274a10cea5143238e88d0ce8116e338daa5418a514b3510640a6af544522f1))))
(br 132
(k 7 11 0x29440a468d26aa0aac2963a0cea59abc425ea5878ff1315292b495030f468a514b3578abc2dd729a8b91573540bd43fc3f9e27fcd51a3d44deae7a9e3354092f1e26752a8498a6e22b3756854cde3a0e72f4c537878ab4dcf19ac444e94a2465bd0481468852049f040ce5ea9d295e226c9f05bbc47aa4a813fa757e1ec9293e4d5ae7f1254e99d42bd)
(br 139
(k 7 10 0x3d494d2c08b29a5a84204a53f8f5489193d51da5bc412af5284fe2f44fabc8aa844a922f51222527f5098696c904dc754fa09e214a649fd4214248cd481142266734a9314d522c97aaac42877192f5488324a1869e2bd15a64bd4febf24a8e9254551d10252a6d42142a53257a136812f43c662c97a88d2b256e62812945c93dadb255f0f)
(br 146
(k 7 10 0x4448113588aac8889d5eafca8a824d5ea57887d057a8d09595abaa08ff48e3a48d7a8882a2d72463694a347faf66aa10f5445022757e56551504505029abd4308e243d02bd4684290f9988121cac2347b2049f368ce2ae99ca4ff1239ca66813fcd54253)
(k 7 10 0x10d1e21fd57351927887f55c740f2f98791a64abc8784ac75e26497ebd0bd789311066bca535468835f992f51525691d10a3e5070f4e8a9192f917f354888ebc45ba0cab4ac442f4c9889114a5ea0fec98687b0c9ae91ba2944a98e8832369492b78a34bd1062bcf655b266aa1)))))
(br 87
(br 100
(br 76
(k 6 9 0xf521f21089ad84ae87458694b43d457a91d3d53526e95a87455ebc4a2931468771cc21b439ba2d4a4846d0e70f56c541debe3443462a9ad466e4561efd)
(br 104
(k 6 8 0x409e33d13d45502fd1fa102fd48b149b9025083cc54fd22a7ea153ead10a4faf47a90a4364278836a2c910d278a162aa5)
(k 7 10 0x23a7aa8a8515aa12444288d29442a84a58a341a462a2450f7e8ada1aa521a6295743ca37aa34bd789152f48eb1494a5e28de2f530c5c2442e61e454f13f506f54684d515485223d5e28d6282fc3d375e9170e678d743f50d9795d22b0d3c47ea16863c54683256454fd3c6ba1266a284f186cdd4a8b)))
(br 120
(k 7 9 0x8d1ea86a644c441bd43d61e994e841a74ad82ea7506f512741c354ad109141a22106d1135485068b1a2146d141a754a1394ae6b091228b2827aa2e45e130f46b149b9112948b8e84d613374f9091099ea6f1d10995bd61ebd)
(br 135
(k 7 11 0x274243438889d3f502c522e20612ad115568f91ea8aa053ad10ad8b92513af5455a2a528a4c5097e9318a884af5ea3d4309a2c550ca97f915133569a2f526e7aaf6222f4994243b91d3d4bf17529e4474d17a94a13268c548bc755aa105691562cc4f50f54957b09408f54c48b4254a2645e98a612b3092a5fe8d)
(k 7 9 0x4342062a0db1552b44214a54d5a226452c263a14ad18aab4206122129f1359ba458a4753545c48a64204619bc255a2748891a455321099b93589c55a2ad5091d4d49ac5d091f23fd1a274ad40916c51154e840a758a15b092743692251a871552b450719))))
(br 84
(br 80
(k 4 5 0xb935c8ec3468888c262a1d51726e46c263aad)
(br 136
(k 6 7 0xa545487832a7422e6ea58ebc426d3a21a8b528ff4248794143e431d62aac0998ea458a22a915688aa4b0f35c4cc754abf)
(k 7 12 0x10f06bc556217e3fd56b18ea744750f468d75fab47891d3fd7e2e556c52128e82b5fefd26e5c8b192c748aa4a2e5254de3b0f4690d09bc254a4cc75e24347ec244ddfa92a1aff21a7eb5c7889126cd79a8d791925435fe52c75564950d1257f8bf6bbf414b555fa9135d7e78cd486ac445d412643fd5a8d8793548c848fda0bfd5635c84932915fc769285)))
(br 78
(br 80
(k 7 12 0x113474b91ea3d49b0fe26e1eb916226d7ad79294c20e1a7a8f52e45ca0c5897ad72464a246d7244ce1d41d536bd0f52f8ceb1519848891a0671fcd31d568aca23153d5623d5250fe519d4670f633b5d7b0908545e3a6b8f57f9151ff1d0cef558892bfc48cbe671097fb5d7a8b22635c9192875244205f258b5e2a2564f541878bd12333a06725f244272bd92a8294b5dead1)
(br 94
(br 95
(k 7 9 0x963aa2c204f1a48b192858a2c7f204bef50f12061228d3223c42a8c939fda2a524e7a9259585f24b090d12064af5878b104b459c63a9b1491c5253b8814244092152b44fe10968bfc1c4ce2fa0516d7)
(k 7 11 0x2221cda2f526668bfc7aa662068268b5c346ba3d503092127a9397f8d11ea816b8f5212505eab724250da2ff878f5163250a37ab445c84fd04409a3397aa3afd1fe89a3b2123a7a94d92c26468d2128692b27c88a46426570f7a8458ec5299c52d6f172343fd0a4a95d7a87f529e63af1))
(br 122
(br 104
(k 7 10 0x42494ce4444be286b1399397f9416b9113c8a5c94215ff412b3090d73fe833946c3c0be7f91193a0eaa455331062fcc4a09ff258792924a94a82a59c820673414a5aebf10f107294695b4c83fa0c28c6798d6d4af1)
(br 88
(k 7 12 0x5f13149541a19ccff2aad71164355d30a2a84c6492a122054991884a82812134987a347ea8a49666282879cd322061226695bfc3b8cf4f45aac35cee2650621349434ce424fe0be832ba9295da4c3c8aabb1d45afc9982fcce3a22e832565227d1d1162f9472b43e82283274a494ccd0f2122ac8d45cae92f1)
(k 6 9 0x8cc5d1d0ab0d2bf84c448894991a1e44c39a0e32991221e3414694a526225055d11da09414461f494c878a721e331879fb411e31140b142dd414461e434992951129e999338bc75e2b9)))
(br 136
(k 6 11 0x434c50a5aec745297268a12ae8993462a1a3153cc3c4249b8a89922b095689b29290c258aab09bbbd0d8e84ca13154357262bc45688aab4418ee8c8f134902c5488c54d90924287b454abf)
(br 66
(k 7 12 0x1322c6126b8b126572314b9344f2424ff08b988ff90ae4b13451b0f1023fc9b6289ca1234bfc399254254133b5d62ab1361558aac5aebf21af11fe8e9ae2e458b5c58bfc58a82909a2a5212689e4908ff629093fcd7588fd68a361e2047fb14194697f8aaa82676bac55643414b175cc75e357)
(k 6 9 0x2fd0d1726895635d7efd11a1aebf688bf58c94849134243c97ed7689235c8d72b242646ab2fc91922879ae8d3c563150f15ca123e4879ccf17f9230ab39bfe3ac5))))))
(br 94
(k 7 11 0x23b0f23ac91febf1923fd132671d918733fe1e04c97d0a1a64aff2957f2123a4e5ea3fc92bd61e47468bd44ca957e132399a240bd44c916a564bf491892a04ff4de1e2049b90327102611fe2966e855fc24529fe1374f8bf95cd6122b62fe6e21dde6522e3586b2f8bf4452377a144da5422d9221c854c9293ca963a08787a048d14a4c91b5b08d3593314a64caeba5f141206460c28187a55eaf1)
(br 122
(br 120
(k 6 9 0x2c456e3ac910620da20d28328645cd19897d928d099648696884e5a2345935b2695d06daeb249986995a86436b6d141a94083aea94da10fa48d141cc51ac510da186711a86d0d3256d4343e2e95)
(k 7 9 0x8a88d629171030956a0c6290956868ce51546846b4484ab5432308ba12ad1fa8ab45022c4ad4e4fd7fc3c46840ce54a20cff6288145c22b4540c255abf08510a8b08594a1ad19c94f252a2a1a9921f1721ad18a88d11e85253510469ccc2b121e41a044ca668ba444291e86b45fac9))
(k 7 13 0x22a8484c96f43bfe1e4d448c748e932ff5f8273099aa35e2c5212424ff8797ead1fa47443d328b9a2fd48b2410e32917479fec58e88bb16124950918a56c761e23aa510946b15e209945d2245d4b1d64d5c3450f4742148b8e8f186b254a04ca163abf23a10b1d908a58ab249ebc58a34420442a957f0956c443fc48a2f1d1ff09064903136888184c555aa1)))))))
(br 141
(br 102
(br 118
(br 100
(k 7 11 0x8d26a910ef48a547e8e2234fd06548bbd3e2cb314753503dc1ddf2d4aa14428411c4891952208989a148b4aa4c4cd0f4aaf420485498a89849aa051aaf0852a3154691525632254857789ba331507b4888942c4e6aa1)
(br 80
(k 7 11 0x46448dde54c7452d379a88d2269b3bd0a9f04d90b5124a8aaa492a271995897a471577848e67651074dd1342cb47f90219d57579ab5c4552544c7fa56328b84acb5371aeaac65de41d3720e9ba335708a4a90b2d9aa4425ea9a83199592550e2f0f)
(k 7 11 0x9f1369a9fe9102c98a7b48cb46babc988d226c5935c4fa044da450a27cb19fe4da4527230af9489ee044653d49513c0a4c7ccb52221492a5689cb4afa0c3c4c52a9b94127e4a2626ba35413888d4888f226670ce9149844e82a913e4da6a43d5262a043e6a23e536548f98ca6a919691712a62a263166e8cbe622ab)))
(br 69
(br 100
(k 6 11 0x529422852b19091a54869178aa22a1a18a117a88a563235cbf223199a9c4284a5255fe4f6022ae57c5c57838a8438abe9ec78aa344294a4983da2f0d50bbc5e95efd)
(br 85
(k 6 8 0x11d10162d141d50142bf491119949f23163a88d3c9a91147a562a519a7bfc52682464fd948fd8e9494b4408e2a19a848aa622d7)
(br 95
(k 6 10 0x508eb451f2165ff2b03a926714e911549431d0813fc40d15430111a40a3a284a9888a12a5fed71361dea4c5450865a4c951a1428d9a84e8caa125a751de629a4938e92d24df23e5353162291)
(k 7 10 0x389ff2b35c555f29aa448e8934885250a5ea6e03230ba889fe35e323bc9b1ae80a344d5224d5af192d88d4d493295119b892c748e892c7535468ef52a44428574d8814758f0191a84809ae4742db5e661364951b290ff46cd477a6b1d44522f1))))
(br 139
(br 48
(br 85
(k 5 9 0x1fa9a9cc5453595bfc8084788e8528511ad9514d6569b05b6291d4d9514898f4f)
(k 7 12 0x143314a0bf43f53e10a5ea6e022565f202af87a3426cb6999114885e90146a6c42a6a9f919110bd92a234387a8480a3a40646137011369a98a77a7cb6476664d51d4452226cc587bc449c214b699922ef13e49bf6aa23c8d2462a13e49ab66ac924a3be5a98a6a2229aab442b24a0c044da870f2984d8ef39cb427d7b251fb35ad925214d2bf))
(br 34
(br 120
(k 5 9 0x2cc9415e8d2964b430b7270915fbbc88b142ae562457f35)
(br 135
(k 6 9 0x1250f92f511262a0a96b69b17a649715954a296225061a18cbd0af26e82a592d0c204af4d8913bb149e891204c9a484a8814dd6e82fd)
(k 7 11 0x11d1351569348bf49a98e202937eb248ea66639fa1d5014cc27d013c952fd5f9330efaba9499a3a8531c55cd44f50152bf593411de20477b2477936a12d89b2aca11dec9998c96389515b5f8ec5f992ef495232d08f27e7a215353f55a244fd3388f6385924a854d45ebf4e60fd80d040b62bca5223f6028d0e63c929445227ea7d3723)))
(k 7 10 0x4d96c27c932dbc427c77a4cb6c914224d92325014689b3f53f231362151e1ff511ff35958c931e9eab11e4991a314ef428469ce6a2f51140449c7536222ad11ac9476662343889f64a14a97eafc26c4067a8dad84a937417e8772bcf94751162849be4c92f51110a4dd5e870f)))
(br 146
(k 7 12 0x1493fc5f94991af45f9e20bf465226bbfd1a5ecd4a097e3bde25e84d8d75fd25350ffa8a6a2be332b46ca41269ba488926e46235e252527246ef4d5424d49326aa11a5571d0185654dd0d63a49495e86bd245951abd7f8285aeff9a89a97e275e28113e6ba0287a3435e92466569aa86522ac7e86187a028d15e49bc446a4e9aa863a53)
(k 7 14 0x2f4c908d2f442b25fb2907721c7b26c952c29317a4989596a361e1fe4dcb43bc3c91558ab64be426d2a62826cc5879934915664be68a232ad136d7142c986c44898f91270d4d87524c49a34a10eaab54893324bd7e896a3496a22ab62923325df1d08d32542122f1326be043b5d1b079188f13681234932222b4914adfe7b5f89b23d070714d9ff2b111398eed7152325260ef5f96c4d5735)))))
(br 87
(br 100
(br 98
(k 6 10 0x4722cd211168cdcf685068cdcf68923a475168b9da8d0fd1319ba26857688905fa28ed98a15a29f1a24dd0145a944d51652d0f8b935688a59ec3da15da91)
(br 82
(k 5 10 0x10107890a6b438e61fa6b0898befd879cea6454fd3c526991fa4766e434fd80a2c8688b2162ad1)
(br 94
(k 6 8 0x24e9bbf42a840913617ed1411eb689a9622c7ebb4d19bcd489a0224d727690149e3a1a276c4e6a50468d7ca4c3c97a6a8ecddfa85)
(k 7 10 0x13509145a2f150b94595f4dc4f6a70f4c83da45a28507ecdc39a97139a89ac4c86a6b378a89a9349ebf40c6919a87e9aebe87c4c7c9a24851a091839a2639a8917ecdd0aed055a2889a6f219a9172264866eed4288527c42a8440a4c8ca6413530c4dda8d8a842902ed1379aa643d8854f93249b45faad))))
(br 120
(k 5 8 0x4444c92968a74a521e4554a4050f295fe9a91788b1488a2e4050f7f89bc3e3abd)
(br 80
(k 6 9 0x87d1d112741372554a2aed14a2a254a140c74542a7c1ed0a52a445283dcdd0ad776b44516229a94a26e7b265178e844e32992229a94ad18a850e42852a48a93589c644ea2a2350a23a7b54cdddaad)
(k 7 11 0x950f968bf43f5f2888998eab42ca9652e8a0a69318d2a1a2fd42af47e95245a2ea517a205f22963ac51254f9256b89f1534853976a458a22a2466a991524dc7ca6b1348bb55a08549885a9bf44c898c762ead0c24b4fd4a8f91271d11699bfc2e5013bc5d0a45d1d0c249bfe4abd1250c3417f9f24863ac5113a8937254a544e4224291628915cbb61e8d))))
(br 84
(br 80
(k 7 11 0x474f944412d7c89b8e9d445a35729d03da344d9d63a1371d8b9a2ad13556935438ad7f88526e3a22296c4c92a6a96bfd221049110f3ac75ae0d744cee299372d0d796a547ca821b48da8c94489378e92b6bc5572ed)
(br 136
(k 6 10 0x13a4754a62bc435c91568d126c1de7b2c65a2663a916288ea6486b454abf13a4754a2644066289a6ca52e4a79134b6671d629130e6899371d35ddaab)
(br 73
(k 5 8 0x52c748ebc445cd1568ff44dda5288b3b5728d14a4752d2343ad05daab)
(br 66
(k 7 12 0x7fbe43fd331d098a92a0bf5fe51c4c916ff2963a24aff1a2d744dda49c9291676c747e95a76bfc688d176b5e468d0912e4a58b9fe2c4992963af1136529ae132c51498788d6bbf5fe22c8d2c44d9ae992963abf1f2528f95ca2629252522fd7f9ae1366bc8c4d8f1928d726d32459741cd8aff2963a26ddaab)
(k 6 9 0xb935c4d892ac5ae235729d1fe899f22fc8d2663aad17255bb45c8b1264ed8e8b13b455a65fec51fe8e8b11631d4e8bf0bf4cc755a48cb90b126556ff09b55c758b49)))))
(br 78
(br 80
(k 7 12 0x3aaf4ad2268e93922f1523a519270a7393faf4899da928eda2a2ad13a8f944468c548bc7448e8aed56a6c768ed68a441a3298aa3a4747fa464dc957a0818abbcb2c843f94b8c9de49536bd14b8c936d176b5c4688b9d4fe494634d9170f9a1a4e0a6754dc95262f47fa342f4ce934595d454498d74588d1d49318cff4b25a8aa6ddab9)
(br 120
(k 6 9 0x2c445d8b1118a445625ea6c92a9487a4622d0f88ae491b5c0b92cc958aff1263bd32215154688b26d4a2230d5884da2d7b1d)
(br 95
(k 7 13 0x8aca4454ad49be5111325898b1d08d3e5a25897a888a09f2d1498c598849af491ac63a9b093af5322f48ac45a2a5090c452d6289b22f27132c58e8a517a9b17ab10ea56a15fa344348d14daf426d7a3e5fa48ac64aff10d5888548c58ca5a24951d1361fa8545bfc92c8d7ad7)
(br 85
(k 6 7 0xfd1df171fa77a640fe9149a22ed10d13715a4915888ff35c14e4a9b96ac44465a3991d3e5114d94ac5)
(k 7 10 0x4447ec5c7ea647eae45c94a6baf45e94a4cb147ca225eb441ae7f96d6226d1312576b5da20ff92a44a5498344eaff35d7a3f42c62a7ec9c3b522ff1dea4a4222d255ec748ab5e464c41cdfa914847e83b90afd96ac43f50a44c76b5e5ad12267f9f222f218e84dbfd1d96b14127212c57213721345fe504d16baf61e8d)))))
(br 99
(k 7 12 0x990fd7cc3c2b442ac51a508851db3510aef0ad42bf5931d26a7783b50a3b62a8d14255bbd5a43d8a31626911134688bc7496a468d284899172663a23a8576aad5a24689890a2b238ea34223012031d2231342aad8a9b085648b1325fa4b5393f455a2e76846b45fa85568ab0f32d13248c76cb51a22e809577ea5a9b55a158aff1fa628fd4544c899969263f50b0f469424541264f46545a650afd3b592b9)
(br 94
(k 7 12 0x10f19287a64ed26a8892346896cd54221e9922d931d080bf4a0a4b1d9191d50896c04fd09991c757e9b0f226c7f21cc23f6329183b4c6878788f21c44d012565a48501429a59223a96a4a690e6575fbfc132fd1a2855f8733f41c5017ea1592a504dd924fcd54a2032d4d5fe43c4394a4da2e3af1)
(br 80
(k 5 7 0x1220fe856b89aa449ac548e92243a1592ed04d9ee3a474ff8b840c55a22148c91d91c55daad)
(br 136
(k 6 9 0x15a11d93a2a910699695a8ea158abf0d156868c554a24e910ff44e5a4b5218ea148b9a31562b241171d4354a244ff4f58af1)
(br 66
(k 7 14 0x3f4d123ac506bbb5a21fe8ec5cd13b55a3b48e9da90bfd8a24e20f2d455218e9fec50a4c9cff8b9daad14a939aed191a3414b175693547447532ff62afc4d480a6aff1feb162bc45288b9a2a58a9131172665aff0918b90f0f644ea65f4c9171d6288b9a29135c515fe6b8439af538e87fa651734523497e9211af150fd6b92a57d0f89cb5dac9)
(k 7 11 0xed09b35cff2dac435c693b46ba27354551a4ab24648ff324d249c9b1234da2a698b8c90d79aa35a2ad083c8d139a9238e9136491376858a3b233b5363243c9e28d2c43ca644699229236984f15895924f1d4d53217cc976a45fe2c43cc748b8918eb2426522234bf324c22c4c978bfc688d164bb4d2c5))))))))))
(br 149
(br 102
(br 118
(br 80
(k 7 11 0x16150447692ac9031522e1415c9ff2587894d2c54d845c9029b8ad0c8b8339fd2d0ab3dc96262274b0ae5c87b55a6e2a1373fcff4184d449ba4644d152a49bc250226e7b7f889a0e5052d99aae8512d3da4444d0a7f1ae1fc918999d57350489ee261095862aae9966e1333dd1c4a9eb5d4e8d726c83254244489fcf61fc9133c4d560f67f16d094d5ff19)
(br 100
(k 6 9 0xb9204fe9f1354287f9c5160f648e6b3917a499c44667245ea2513fa5487889cd5192dd2610af92c3352323f96e9596898adc2551744e97512273522618e7b4ac65ea91)
(br 95
(k 5 7 0xbd4c452682a913a2751a5050a2868ca75265e9c443d15a18bd2a66a81)
(br 85
(k 7 10 0xfe8d0754983b98682a911a5447cd548d4643fa1e20e1242693414988d29341429c422e87a272d6283fa3444e8296aa66a8108ad45354648c99cb74984199cb71f240a6a5b26a859688ba27512261ed2a41c65ea91)
(k 7 9 0xb725ac51133fc87488a9a45eb1926e16e3da465a106917a8f524c850c742a6c4393624442d45fe8b17224ce231502545574bd074896e46215174a47a8a93e462a0702910f55c8c2524e25487fac74340d061e8d)))))
(br 69
(br 145
(k 6 10 0x4551714a26b49469355ec2450a8228612870bd475e22054223a47612b93c42e6025b142910b6c746a6c7a89acb5258e9254653526b514b62e16f1d16e47cd612ff)
(br 85
(k 6 10 0xa923ac510a38cd4969eb191291f3511033586951315358a85bc76121f32d12af58cd3ca8a6a8cb5c8e87f4250da887b1ea8f9a830a0240cb56e3d632ff)
(br 95
(k 6 8 0x2f4a92528e9fe64a848f0bd7f88d948ff2dc930c5348eb198e8917ca747888ac9ea622b434d6524d50d26b097f88bcb5f281)
(k 7 10 0x2864b1928294a3af110d5c92780b24244714e98e47463a531950880c5c8ca6b1d78849e2f0123a978c72e62f1564d2c4d4c7a08e24888cbfc8ca6b1d7885053584bfc93925254a58ca6b1d509014d515434528bd4a9431964cdc8c89aa34c915ea52de3a7c91923c8caddfe83))))
(br 132
(br 142
(k 6 9 0x2e57f4697e2e49a88d1a58b4955d0423d7e4b43151a52ded57012ae9291a5e8448af3884d9ad5d4af11231ed522ac83aaf559a9194d57a1ff273489ba330d3fc33bc49aaad4aa1)
(k 7 11 0xb962c5c4294962cb42e56e4088191bd45089f7890f4553d8092591855c5c559fe370674654257c3682a51e23c6a28c925595fe4b52591af431cff288c23888378899a14419fcc73c441bfd42156711fe55a842fcab388ab5089f78d5d4a0c2bf14af10f13fcfe33a857a3d4aba927a8f598a82ab07fb2a621fe82bf0834488326a8444bc50335))
(br 139
(br 48
(k 7 12 0xc96392c78a6c64846d44c578a325b18e508c712c4d65e5b8ad4796d9278d2c26d8e3c4ff26cfe11a649255ed451913f352dc8c45446c9531a18c9255258cc3c9a925349258c89b434f13fafc2844acb63209594a34c925a42be6a22543511d5048d49ade6aab)
(br 34
(br 120
(k 5 9 0x2964a7a9fc16d3a80c9c94c64639254350b511ea5794ac518b35)
(br 85
(k 6 9 0x31c9989296c674887ca6c92c4c64bfcfe3258f51050922f5898a13d52a2849192c643d502508a14a941214a1388712848129640a464b35)
(k 7 10 0x86a023fdf25ed0c4ac648995238922135408b74896e46172639ff431ff1987a348ea32a589b1fe8c8ff9a96e461ff414661ea1063a54f226a714287131d222bcc721e869fe639fcd6204b723cc711e63a4e8518e91cd4b6c91224291e1029d26a8ca449aa14b64d551434febf)))
(k 6 10 0x1025e91af1324508bd235e26496ca8a6a17cff11a9b2dc8c1ff251e2508f2bd09b3fcf2f9326862347a9fe950f146c96330f21e21a66214b199d8e2349b26a4058a85274b6ab)))
(k 7 11 0x1413c49ac4c326830d1514d61a44c8d8cca464896cd4c98692d50e1e26aaf4b632f9096aae6a0a19ab24f1868a13c4969424b66aab7f88f2dd6155e331d1e29a90f21eff0a0bfe27350bf5462a0f6a18c8b787ca51a21abf286939294da6aa15e87fa4ea13c457943198e9192049aa3a46491a6d355ea8440aac2da3a80a2a143a0bfd2987a34a725)))))
(br 84
(br 118
(k 7 11 0xb90ff87a1424687a5aff489ae0d70f5ca4c4b489d050a5288d0f9476aa468a525475a0a4c1fc409dceb2d5caac6b8a0a5aff23a46b5d0abf23a84884ab5fe12389ab5366b937242a8c8d0f4b4ab488a9a3aa0c247ca3b2d05eec31d96a54a8c94a48bd9d6c2a8c5572a1)
(k 7 11 0x6889934626274ad84899234b111a5f9e255a962e2b4b97cc545895e43d7243cbf2ad4a264a092d9aa34b1295fe21e46956b97cc348485caadfe264b13e50a26cb9227230ab4c962ff9687fbe452bc55ec507fa2e46274a578818f4b8b88726c8d84ab5421326bab47f936c52957e274aba94504b9428b996b15571d))
(br 78
(br 98
(k 7 11 0x495153d45ec247a9a292a129b09996c4c899254d97243d5e21e96ae484bd53243cf114178bd54a1a3093c57b172121a64a579ea2269b1a4b9968a0c9490a832d3d5325288d242bf23284a1ef15ebfc529231fe5bcb51a1fe692955628ca526c968d2915fc744d9724655ef9)
(br 140
(br 94
(k 6 9 0x44d4526e899233464b091fe3fe8a0ff68afd4a4dd1349612226a17ace47a8ff928f93fc4264b1d509452947fc957f2723a7f94a4752a48caea55eaf1)
(k 7 11 0x3a8618ba131d3e4a29132be2a7aa644c5094092208148a0dea4dc831ea17d371350bb4495362b3256b892a6d133e45bc748992a92bfe5a1e2ae909184f140c94469331314222d569524e899fe5285b13c8b226612fa0deab109b35df27686ba2652bb444e52769f315145949f22267f9069176841d954b25499254542274b6b88ac4d36ed509151153da648abe441a955ed1))
(br 147
(k 7 10 0x141041c365a5ea82ff21a8a856c5c4d8835cc34acc565af90932dec215a939bc745c9253d54a4b4f55897a16c83212bd7f88f25a505eab10aaa3af63af1058c55258b90d0d148c55f20992c65a50ab63a3fc86a1252a4b170f18ba125290992c757abf)
(br 161
(k 7 10 0x22ad73b4ff0f583823536f51a20aea176b5e2b2303e5a213638b45db156b896c35febf1da988f909b5091aed6b8a09a29b1631709b5089b2e51aed7a92d5043d5622c4c35d24a7c94196a14234b192a1a34483235da235417ace5ff0f22a12534536f59185891a294bd2c4fef58b887bd5fef1)
(k 7 9 0x2fcb91c476a8484ac48e90f44dda226f5226ed15650c76134b1fe212a12ae3a2f4b97683a9133da85ea6121276884afd6248d0f5cc543fcf5878953b45f90987af4c23b5251413b60f1d23a76a1ef508d136a15ca4b09a58235722adeb631727a8b196a6e2b89)))))
(br 87
(br 120
(k 7 11 0x4c843dfe8ea357245d1d11543d1643d5b2e451a0e2e8d64bd426b178a8abcd63a26b1786841c35a2a514a2829ac251a32441a94388a651a9616c7b18d0650431d361e8d8bb1426b097f87f2928096e2e45c3cc248b885296125f0b68b8e8465eb173fe1ebd)
(br 100
(k 7 11 0x49e3b454d490a1aa524e4de6a0ab4529642bd0811fe614683fe5a28e2e8d48bd43fd1d90845c751748b1445d5a52c96a428ecdd0f5e88ea5b131ff0f7a8812e48b9a2ff62a14528b96288d4651d4c83fab4f9688c507aa34ad41a1f2943420d1ac709162ae62f15)
(k 7 10 0x121244909851523b09212bd18e7f87b22d099bb148e9f211a7ccb62e8488d474f922d8a1f2ad22a86a95a2830f95688ca86d15298a0f97fab48ba947fa863fe32bd14a7cb14f21fef51158ba12ad1ea848855c902424857faf47c9fec546c3c102d17a842c354a4a44764e455099acdc8e8f9204ff9acb44566e10246a8c4a62a7b898d141c655aa1)))
(br 99
(br 122
(k 7 12 0x2c458cd51d1174250645d094684552283768474ed48a0d8a424455069158c644298a3fda23fd62122ad06948b14242a8a455a5c9a28d76c3c848917688ca456226d8aab11a235720d17fa358a0fe951fec50f6438879068b7fa3562f111a6888b9db4b0d1469db3948815b1fea3171a2ed96a350a3444a9722fc5c1851a4a85ba5522ed8a8950ff459a23fc1ad465f8ba35e2c9)
(k 7 11 0xff32441a1eb912d7f9358484892d68c4c9ac262a48485454123154ccb44565a2dc4d98491c5543098eab42350a10aff6888a9228d5c88aa4450d2d42bfcb964bb48a9563fced879e2454919fe76c3c474ed4daac46bc50a425132e49888d26e12132689a45b89c8c84bb41324f3c88d48880aad0b1d0993c81a5569924a41956ed42884a34b178bfe5ac5))
(br 120
(k 7 12 0x21a8ea944d53248d1a4340be838ba354a47441a9420d028d5883454a4a9fc86a2a8789520c989353597e2e8d64bd43fd1a48c84ac4c90d26486958bfe5a21e8d21f5b0b1234a58b84694b177fa0deac509b8e88ea14c5137358490f465454244dc74aa81c50a4b3268a4a909629a5fe247350874c9171d528a0a6b1748c9188187d242a6ff8789b91a55eabd)
(br 66
(br 100
(k 6 8 0x4748ec84235ea9bc54769223b5ae44dea8111d18aed4894a23a8ba471522e545db137aa3c90a0248456cb63a2272d475ea0718792d89d45da47476c841a51e43cb58aff)
(k 7 11 0x810c57a8d14da3c424ed569252a3095e98aff046c5d4a768ed329fe1ea3b55a5ebfe863fd8b0f0be204488837a9aeed689233b44b62e2c61276bfc43a055aa10d77682066b09246ed569094741e54184a94318389a4beff5e89b3fd8abf))
(br 138
(k 6 8 0x246d7314ed11d6295a4699269048b25da26ad1122ed0819a9db092469b56a844361e21a8364a3a46652314c928462b445688d40ac646f5)
(br 48
(k 7 10 0x192ed1929a88d3263aad046c8ced3251e244368573c85f9075d849a5fec5091425da136ff2131d3b55aa11fe15a42562838c8ad314b1426463b458bfe1e2b4878c54196248e6a9164bd421dfe47491a1e5fbfcf50bf7fa6e422468d26e7fa847fafe12bd)
(k 7 10 0x2129aab489a12c51094d55aa10f226a797f89aa047fa347fa847fa6a7984af443d024d61a9485e992245db0f7f93549448bb444d369ab4440c2646f5017eff84c755a135849a2ad1092463a4dcbf16d097fb165a0ff969e42866e45c80bfd7f095e91d1fe47632831fe8bb25eb27))))))))))
(br 137
(br 85
(br 102
(br 118
(k 7 11 0x13398be46489b48cd48ea4a1dc9b41e6aa1073468814e9415489d282a949941234a091a813250a1367b1529a99c33c1d4349192505524d4c943d022331709a4a902214d735489070958c8c935e6a7b2329a99d432d040a7d1d3f9493e68a464d7476664645ba333f3e52311042cd5424d5022333325aa8cd522f5)
(br 48
(k 7 12 0x14b495090c9479353e56f3310746992a126a7e935848326a25ba6b299987711a8ea6e4b490d72066a103339489116e9acce3a464b764cb43265a2449f2b4c99a9358484fa3a9b18f1992875324691634884d96f654d4c556885649ec6bbe45091e5bc766711)
(k 6 9 0x284929fb23135b4a667ed2494881284915466a99bd49c8a18e9192dd932d093204b729682464f5296462a4a49c4a1292969ea819a8629a62309)))
(br 84
(k 6 8 0x3ba2296a74a529207342ac65afd12d12d4cc7622c5282508a0867508eeb9a491d246221730f0755cc743bb5e5aed)
(k 7 12 0x2124890af50857ab24254912de2e1e48aa45321632325a7acd51184ab425a99399ea0d23cadc854db142de3a1431d3d4fd0a12de3a88cb62e848f51f2fd3bc3d4e6b74c840d24f5444889ea91136a110250a227ac65da26caf9df4924a3393284c44af90945e3245d0d255fb2d2223f532f55889b13323b413493240cb4283214cbd41ccc21cc6723b2d4cc458a9d)))
(br 77
(br 80
(k 7 11 0x9f19a9126a94ab45196c5184fbb4ad4044c9db1dafcb42b44887b56b36521a29123a45ced34652ad4e8ad63894ab4a911794917409dacd1228e9294451d56a746695ac796d2c90a1a5065a929f23342b62a66d2e5210d3fcf65bccc5198e998e87fd0c4084eca55b3324a9484e9fe86c95293dd1ddb0f0768ed3f9d468a448e9daad4e876c1d9a09146b3446a3aad638d11a29d3b4bd109344ed2bab54723)
(k 7 11 0x1a4814a4f94243da4612396b1d8a9918a3f50d7cb4445522669fe2451d4e8c723c7fa8cb63e51d19a33523290d14895ac7a590d093638b1868c74cc744299a2de97292664c9a2ff15e5269643666968853354b94bb61e2f5171625ec2448bb4d105b0b6ed5c917122ed94b346688ea2aad3369231484b3484ab46295ad196b1c31eb62b4d1348993b4ad3450a102b12b4d17a88095b295ea8e468d))
(br 165
(br 61
(br 102
(k 7 10 0x9113a0fead94a862e450a91c492a528125a7aa451a0e69525a7aa45920fe48ca48ba6a77952811528c94777a74a98ef12257949353bca94088bd0c6b89119e8f193bd3a3750bb44893a3e4ed878a0bb4f51ea2755f194684d51ead3b59247511147505da2a6229d0ed496ba2b6921fd7a9aca54261)
(k 7 11 0x1fd42ed11a2442462a8d76b24265921024d52976a84fe3b48e9db3722a76ca51aad11a0db2d64af43b59245ced48b141daaf468ed50aa4688ed96a223b5ea204f93b4889f276b455e1a32d2bcbd3d51a2f449a645e9a3290fd45532455a2f91a246bb61e23aad2f4308618bbd4929298a9ead121e24b196b887abcd7245a223b3328b2956bb5429d))
(br 45
(k 7 12 0x274c708156891668b13453b191224f89d17a2529aab48a76b34fea118e1844fbb59ac90c54c8a14e99a671f28e88d0a19ac549aa45da223091354c52d4692d4d542ed66862a658e474f90d18ca0c7c9da3b6823e5a28d2123e5a2283191df2d76a853b07099294889eab13e53a3e5112959a4c4611eab11ea56b1c2048a30b351a3d49a9ea2149a9dead30b35928f)
(k 7 10 0x43c528852e5da56a844754a569455e8857698ac91317ca3a24cb9468b950aa4509432dca11fac98b85cc8c4f95b11848969ea8d08d4f8854a8f548b2448841a047aae6868395333a85dacd11a2b48d0f54b55a66a847a99a7eb262e2847aa35a2c7)))
(br 61
(br 173
(br 135
(k 6 8 0x10d162999612c56e9d1521cd929913268be427492b35421fad1578d11622c5a29d335eaff152334428a154b464a43454bfe66141508a968a765aed)
(k 7 12 0x2dab51d09d2a55a2b59b113b45789d15aaf18a7aa5a91334b62bc912a492a3a768ed7aa7476b35423d4344ed5698aaf1428891d44490a64aeac4ed7a8ed3455e9d0f93089d76b3507191323e5a217b354b4857687ea5a5921a4c9a276cd4855782ba849aa6296bb59ac9))
(k 7 11 0x25a7a95e4e9293fd226696c9689aab448b155e5ecdc2bc911da8a8ad7aa7476a6acd17a2355a103353b59b2d2d8f94341224cca62aad2f484b3445485568d72b53a345222b4915488cb5d9aed9ba8448a6e3f4bd25af54c899be47aca47ea2a62cdda276896a2a590ad949db350bd0ad215f2fd122c56892121448c55db37578851de9a90a5b25a4652d9bbb59ac9))
(k 7 11 0x11d19b113b428cb631ccd7a97a0ad245465b508ad12d3d6a6a31093455a2bd8ac721276b3507191da7e86131c9aabe4206d39a8cc7968f99c8af18ea31463458f2d4289889196bb59ac91a292851952998e9f20d142c94102a3214cd2a6a72d76c3c3c91a508993b5925697a224912148d688f51fad11daad2f5025499b23)))))
(br 85
(br 102
(br 139
(k 6 9 0x8b1fa5b9cc204854f8a5c447ea14269723f52af539879494710ae4f9cc1d6824f9fd367fd9c888b77a9254d42466af5b188f2023ad04889da9f071404b68d4d89aa3447d05ff5b)
(br 118
(k 7 11 0xa96b85fcdd3d428d750cfc4748d83919234234e248c748e8d746d95269688ca3aff0676bc1d4212250c1deb3517225464a149308f49a34e220e8d4d488b15022148b19c7f9fc27d0a3fa6d4235d0f0e31d1ae33a848ec455349)
(k 7 10 0x4449a93756e3aff2227f84762223b118ccfc83a234902bb5e0f3530ccc5051d4284a9032947542136204a7638896735c4a51b0f0697fc7414ec627c8e93e5d4d9af11a49199ac94465251422a4c588cde7e18a690c57a9d4628c534c743163a8da48548e28d294569ea810e23594a40a866b09)))
(br 84
(k 7 11 0x2e42c65a9b1724dbf44b58a24c1cd62857e9db0914a11b093b5721164cb14a50eda490941eae8514a49509629193bd0776c44e618a9914241ceb0918a7ec945260eed4dc743b51a5885090a7f18a929dcb718a529da45a3e3aff14a1dddad7)
(k 7 11 0xd31d1eb171491a63b0916e779fa4262a485497aa64464ef399ae4dbb4119524ef92b5e2a103094b5fa1e3193f44dd25eab1242a48737a91d3d54a50490c75fe23b254db1476839ab488a5a46b1612203091db1d15a87a028487924a858eb153655ca11417e98a10a96b164a2b49176d9dfec7)))
(br 77
(br 120
(k 7 12 0x28c8d125345ae9d0d74688d5885290f46b4487892d25aeb14ebd4408694054a4f96212527d019aa14426032d2126893e87bd51ac505516e817a850e827f93584c0546bd04e96ca1408a15285ec04d7a08811025310a478bd204a7170a540c253e1af0724b0f24a24ca180c5c4293117273299315252587a026bc251acd17a56d1698a024c66617b198489d2a4cd4d64a495df1d)
(br 80
(br 102
(k 6 10 0x494ed1254068615b4913f2513f92c04a683ca4468715e8ad40a74439252160207176a35220ca7f4fae42c684c04ad4089aa3a83a451ac7)
(k 7 14 0x8d344ed0ea8e87584af44045f7f87ac5cd13b652ad0b976aa4203098eb1c515255e8b97689ca4abd345ea1463fac444642589a2f524e3d50941e72518febd0fe51bb4ea444ed34522253251253462ab124abd03a9031568bb5ae107a3ae484a4abd1daef8e8485eb1122a3fac51d11da4bb55a9d))
(br 70
(br 99
(k 6 8 0x8ebf484a2a48bb47eb448a931263094765a26283c750ac51021db0f41d0a49b34849a2344b63b8ed3450aad)
(br 102
(k 6 8 0x1d50f2442053e6b84ac5e0224c83bd48548ca4406823bd498e9263b443e4a41dda84d24b61fb1742445ce645c057ab9)
(br 78
(k 7 11 0x1fe6bc94a49dc495023fd1542692f50f53fe824863a48b142c64a849312462e77876c750f1db3916298c2515a48839eb0921e8ea2e42b90f549562908b18489ca42f524b0987892ac5213be3a6baf4989ea2ca7ea4a7ace5fe3d525849096b862cb498bf44e50942851c257a3bc942fbd61ed1)
(k 6 9 0x15a62a1440922628a4c556268bd47e9ea8ea12bd15a4fd49484ad34891484ad2c5ea17c80b150a2c5214057aff))))
(k 7 12 0x12da0b1468bf45053af5149889298b911848ada867ac5c3d50349a0b3431509908c533509a4c74528a5264489a44ca158a214a2d051d5e8ed47552444d12f45e8ea0713faf5af411493497b1d092a04d108b9172d2c8cb497a91d1fa8ed54a49df45292f51392991f255eac53a24a4fa443a89d2963a122734fa144753a9328a4751240af59abf))))
(br 69
(br 127
(k 7 10 0x66b244c5fa7ac3d0104ad0632a4a622322991ecd142a99bc745eacaa0962334bd344b1468ed18e84a34b14890917e46b36024f4f51eb43465936b1da668425a28d325fa3369209154bb480992474c929b354216284c3d1d2020a647c263acd5e88d4743451a8523ab11358cb35eb5b)
(br 147
(k 7 12 0x58992f19691d88b143c63aa50c952af4a9ada474c94a8bd2351d32692b58b13251d3c6b6f505fcb58a7e8f1234a18eaa44696218a81234a51fa7aac5063d47ac2672293091ea2f612553be3a9d2322362ea08a58490745c7a9fb099c90927a7ed06021154b4f5a9c5c88d059211ea5d045e88d508a1a4c263acd)
(br 67
(k 6 8 0x22a4299464a044257af111a648c97688ea128d62b1c468f184846942b93c63aa90854682de227aa32956485260f0923277b1d42cd)
(br 57
(k 7 10 0x83a62b947458bd45e8c988a6a234fd4298ecd2224457221478c44bd8e878c459a17e4690a3f5629d7ad6c4558a76a3a3b48e9da2751ac58499a18a76ae50916e548bf3258a77c742de3a64b362211b092123248d7eb357a1a51d2c40ef4358a0c348b758afc5c9a2428832461258a3446b35eb8b)
(k 7 9 0x2925e89d3c4a98891198ae47698a5e854d24ef5c8ef28478af4549df1152c747e9da4454a1da2fe3b116291d4057b0910940915465094689147501325263b480a12813244762a84a369223a80c257a47622cd)))))
(br 165
(br 53
(k 6 9 0xd73c45291a285dab908d3989f235ae1a48d27cb18f13f64e458b86711ad704fcd5e3078494358c5293e469cc849494d519ab864a54a524cce83b5ddacd)
(br 102
(k 7 12 0x8cc9cf508126aa52351e5260e6b883a344e91e7908da4a6a812929aa848b090bd2062ea4a6a193494d55a24a893d450a6b1909996ec9a49199aab6ce455197792726b09838bd20e56d2478cd5ae610a177a0e41ec623519253353bdaeed)
(k 7 11 0x18a76ae5093d43f4ed5ca127ad8d2735c49483bb572494ed8e83f5a3251255ec650784876d9d07345ea0f55b9fb6717a688f5a4c1c76bbec61eb17424d10c22e5323d61214a7aa3da36705897a8f8b9154c972ef11da48f568c1e4e424ed10746d24ef11a2cf258cb45ae9d)))
(br 102
(k 6 9 0x10b494d427e9277a6a530a12948d4288d3c66a3c5354fc5c3390a27c8d13e594d48539bb419d4a0bd4694c674f917524568a633cd54309)
(k 7 12 0x35cf52e4ff17a345ea35cb9969e4314f54c9a276a4445cd17a91d5ebf43b4d14468a3f4ca294d71faf5409727fa14345ea1eb173458a3fc7ac5cd15ebc44647a943351eafd1fe8d5684c9e452932bf2344d51af162892a14a1061404d1399027f9728d10a4d4f546bc57b090c57897e4688eafc2e4d17e9da8d42942a9))))))))))
(br 85
(br 137
(br 99
(br 98
(br 77
(k 7 11 0xd5204990f97e8f98a8b78e91d16f4140481969a441e46484a7c6d3ba086a94c4753580923355352371d90a665a850ff4d51a1013056e698e9012a5aa214419029d0c28d08514e827d7cabc226425058245d02f513a274cd4087f204855484765a8525aa907f2db353311)
(k 7 12 0x2831d0aed6d4f8ecb444bd51109289dc76828523b2d3ebbc8b8d5428693e4d515b110889755e184a93ea7d121010f23fd0a66d04d31d054c755e96b5466c452a2126912d3c9827d0d2429357ab351a6b06686a933414b4fa8511af51414652d4c9194a9a4ce2bc184d211d5e8d08ea233b34a656e0f9354a0a5ab13ea149595a224ad9da221165a69182215624ce229bbd41133b23abd4683))
(br 86
(br 77
(k 6 10 0x1f2889ab330ee334911ccae3f4cd2da6488c244cc6c3589913cf539adc4e8b6276227a9422228ecb50a53)
(k 7 12 0x770b13561219a774ccdc1627d50858915221dd332d2462c466a665b510f9213238a9ea0c29122e85212f50fa849ac3e9de6a8d07c9f62a668911929ab365a336221dc5fe2e84a0c5311aa37ac641a47d334ee246850fb2d25af58b8f525a7acd612fd08d0faa13594d484c91214c8d545d0948cb4488b2a659b110fa45522a13d506b704765b4f3ea12ef))
(br 77
(k 7 12 0x43d1d448c28acec4551a455f207d8d96f3b8ea74f5075a08814f9f226a40a227cccd0911d2aa660e2a47ca3a934944d5f27d126998d84a44f474f948a4c23a734cabd6ecd07909f3ea14a93349da0a5a23a26b1d9690191a660e19a7d0756691d96a663624448b341e47d31a756ed5)
(br 74
(k 7 13 0x91c64ef15277c348cbd441ce6106851a45aca673968835791d45deafd21a1f48bc64b77ab240d63bc74915489d244a95b94125a9177b54127171f4ce4ad251534f46636839531011d636264cf41234444a14cc7419e6ad53b8c9264fd23499c1d061d47aa22c92221ff0f27d1d4c850a75931923a4d5116aaa49a84cd263afd2981934fa59aca0864c46660d534ccd2257a0d6ecd)
(k 7 10 0x16ef92c4fb1513a5450a26a7560825a63429f592f51221ac48a0d6e27c4291a45c7996a0c8a9f4454fa35a5a919a828d2d92a45ded50776a87aa3441d06494f546ca44c95311326a2123253d48ed74a98c8c927c4091a1f53e234d54887d649aca0a3a2528ea1592771193d4ce4253383a0e6acd)))))
(br 84
(br 87
(k 7 12 0x1dc495da9b06b8388ea54d53bbe52b18a9090d21a66be61e45dfb0111a6293635477435170b1354c6474a72b9986aae45063a26ddac59090d2a63bc746089b1de42ed879643b43e8cacd3553652c9b628fd494669aa990ee4dbb63626490c249abb60e3e4ed18a76c848ea8e9a9dafd29a7c6a8d54da44768d5999fa0f999b3499a42d5839352431126a90bb636d7)
(br 80
(k 6 10 0x6f23c6b14c07f4fa14339f5da4d443e4a8abb59ac111190a1e4459a0eb0d0c23ac751710f244cd37937252be85ccdaa11b3b9d44dc3c9112a6aa5a2541ae563ba4e1e4b5226722a6a89b3a9fddab9)
(br 73
(k 6 11 0x19d4a29487bb4a094b1d3e536c11414850f8e9f24754a4951147499be59a22f1d3e5fa4ac2831d446435f0feef6a84761f3b4cc545498aa228ecdd2d0ea12da8cae664352b5252d87d05dab9)
(br 66
(k 7 11 0x23b2d7ea1e7324448a3c2370f28e1a4555d42451cb5aad7086a3a8f5284749f43e829b76b04868a0c7488871a0c3488cb5aa3e5fab91de25aed359351327c9e4589db41222809da4dd632d3e86aa3a8f5c8768eda08ed96c84a0bf446d3f0f282969fd36c5)
(k 7 11 0x669228f1aab111d4b59a6a896ccddab926a9990790a5ac525a8784a9af3343d154e896a6c1f51d39a5a957e90f6a8a513a475da4754a9b19a3b53749609151f2889fa9523a4c51d455f20eb3388b348687d8e9fa47622a512a283094687528295a49338887528288a565aed1da4b61e23c30a548d90b557277)))))
(br 102
(br 124
(br 136
(k 6 11 0x13526e9a9fc255926b880a37414644f92a3b935a7b24fa4ddda1dcd711962a7d3345192515358ca448598aa08d72b63223c5693a772329aa559333)
(br 87
(k 7 10 0x85a329d2528ca6a990ed8a90f428712053a1029f4ca6c26e2de5715354fa13276c551a2346bd04c942ae44293a3b51a26c83408ed4fb144c8532dc4fc6e820c240a0cd7998d720e29cdd197e85ba6c4da326f0a69903b94ebe8cccc464c240bb61e95)
(k 7 12 0x5048ebf49995a489337eb2495a9e137419989d2449520696b710162860bb61e315353f68224499a2efd64847b04b917247b2445dfa35c9b2b66a8126a7e96e9549898a347f54498bf42151a4d9fa2b66ac11337eb24ef490fe16c911feb59da7fa8a163b5fa23c8d1369322aa2aaa859fa814d42348f21e9b3bbb5822043b6820fda0ce5024fa158a24499c2c4793e48bf5933b)))
(br 79
(k 7 12 0x1fc910fe9932424a994d8993fca4488b93fbb4266828e92d3d5dac51ea2bcf5948c92bd2d8e8f5285db19109505ea24b290532dd050264c2c1030f475114d911326167ec34508c54c8c118240b14a146881324c513662a641f5421eac14d92d62bb68a132c52b4969aa3ea84fe25a7abb5223253b12aaf3d5fb3511a5691e4d8773f88f488206827b14c2da3dfb17)
(br 74
(k 7 11 0x11b2c6464c58dd048e9ab2510aa5a6476a330f0b7928b776a443d8854192642cee1417aa5a534b86a91d354c26314c298b730a0d5f330e64b4c925a9b42c4b88357ade662de1e7ec345b8a62de526a8ee1246494d1e1ec9b16e8ca3d2215e7ad05fb17)
(k 7 12 0xf5266c51413d89146cd4929eb0b272648f53149ba0bf46a94a4c86aa0d4242ca8ca485c74a093685c44d55c8a56084796c4cd454c9430b3f5920f7290fe878a09938999adc5062efd0a4a5a7aa3c9b28682192990fe4dab4a13dcd43e88335e82282a2a64a2a74a164c2d030d))))
(br 96
(br 119
(k 6 10 0x4550d0869f682ed0c53f62e1fac93e842a6c1d542b901dd1b1556851d06561f285649f5db4912562a1a4954122ec97e864a14649dddb3b)
(br 79
(k 7 10 0x4dcecaf2741a4518e842a6e760a68d2055ec53d41373b26aaf7e8b923a7eabd8a325350819ac85eb1721a2b4c522ef5588ad08d26d5a62cecaf0ad588733abd66b0918a1fa3f6968d5c85661e854d852d1ab91235043d8fe2dd2d0a9b5089b10a20e969a9368d13626d024493742b155e4dc216569b2568e94190b144baba242a2c8d3742cd5eaed)
(br 124
(k 7 9 0x4547708587a2a9b1364e8932bc5798c773ebf43f4ee8a90d276fd8bab4495fe4084e99c7ea3e7623a852340c28d41a055ec50fa428c510a9b578afd2c8526ca5a2b35508910919aa4c4dabd022bc5685699335509f4236a2235fab92564ac42ccc8a90b3b87a6ceeed)
(k 7 10 0x194fd26d5ab110a848fd9aa34267513f62e504faa51fac90a12b50a43d094684cece7b08d2147d3dd05360fa46d04c99abb457cfda0a6a1a4b9294998b726e1e7d9487d0ce41d04c985826e1e8d1eb3576892b1464c34ed162a0992326923255efd28226afda58325fb4115b199994190bd62e81))))
(br 78
(br 98
(k 6 10 0x1367ac84fd2828b857d05216a992324839372188a54908f51f464a228babd069f0593249f578649f43ec441faa5c5d128cabd06242a09851110656a1e814dbe49d91d32521968c94b622ef)
(br 100
(k 6 11 0x2452a90bb41424aa45db1504bc84484a39d9433986a2b0b2dc1f4ee1dc448fa10b333bbe49f6bbf4a2a428b896d1521869fa28aa10a12068a7e89725a7325a8590b5c50a45daef)
(k 7 12 0x26c1a4934da5424d36488934448e91d88cb4e6ef01c4914849e9b4a850c94908399649548cb5ded515a1eb334a8f512d3d4ce57a563242c4b5eb190532b5024647ad04534a72d4abf62e2732d1ae43c94a2287cb5375f24a8a8a32bc3b902a107d50cde730b11a26e8226cacab45692a2b4eeff96bf61a07d858959f4af8cc548cbf5f2253154443f62e3f545142a392c8ddeb1)))
(br 87
(br 98
(k 7 12 0x1072104f41bf426d024489b2050a2042c9072124b1546be41bdf210b2d454969da053769e4858ec84b248496896a3a85a0cad178084d4f230adc44a8d069522e768448ed46c24c204e52d9aa2276992a329a0c299da40a6d0a9f)
(k 7 11 0x109419224093e850f946bf443e2a4890d15546666f945dfa9509b8d96e2165ba5486929476428ba35ea10f2452a2451b5112ab77690d45c1de66254859bbe5fab9135489ea7e827cf950bb43b53e2e5f2fd4294ac904350a48ae5f226c42923354f8aeadc5bcb49693685a143ea3a768b796a452ad5))
(br 98
(k 6 12 0x850b242622042d05113e9665aef0ad234a49f2889f4c210945cd2f5045692a8996469b82cc2539a089a984634dcf5969f50a9f1fa1865a888691013ca8226537969f50a95)
(k 7 9 0x18d194b522ef08348a544283f50a9f7a8444fad72728abbdaa21a8a8f945dfa77a043d5fa222610ca96a16129f56ac450885768fd10aed11ead408ed2b53e4345bcb4f51177aa444752d45dea8545424296b5d0a1eb1525a8548bb52ac9))))))))
(br 145
(br 107
(k 7 11 0x7d11576a8c9d1159aa16cd06a95ab13254624a90c2d3a455092130b46442d09428ed48cd59a9f1aa4553a4451551bbc1db15495355084990a99c7495c9488b3487a4227a83c86664ae4a25b2184b542450f3bd2645443e5667508ef88bb57212d475094290f3bb5562a9)
(br 119
(k 7 11 0x51622d511156992ed1923b6222a454c94ed0a91db21889ce3a314928832b4399ddfa76b046aa3a7eaa676a50fd608c149463952223254eb5441d8e60bb662132c70c76aaa4274a96a9fb250214a983b558eed8ea6c629153f48abb582222c512d889118bb546a883b5488a96431d3f4454fd8ebb552b9)
(br 77
(br 149
(k 7 12 0x3144e8b766d043b5156088f126b766a346093ab108ea158a56884a14f57683f8f240ae418cf23fa842e4833c8fef51da848819285b80a159a9f0a6314b14e8911da9724c49616264ed87a0e8566a5441dda474ed568772158a2028ac744ec25aa20e850a683a845ba4d9ac71da132c5212d518e90a1292c74848c18ebb50a1825cbb4d55081d682cd20eed0ed60c7463b5526a9)
(k 7 10 0xc51da2c5eac12020e6914051acd1093d51d242ed42848bd4854d59a9f101629fa405258e925768cd23a4fbb542a91fa7a9da424ed66909474932847719a769fa9f5483f4d5848a3a93098eaa6423b4999dacd0cd38c244ac748ea130123a2b4c535613211da4449923a9ac24ed66909213012122a5db1d6ad258f07))
(br 95
(br 84
(k 7 11 0x1091253b63a474fd3b612850ed848c5275218e91d27d9b11052c743b69227452c74fd92c247ea3ab94285cbb5436318a4dc7d11ab976846c544ae2a84a42a0bb49a851c967e95c754a24a9f4749aa859b3b0e6484c52429abf45263aed428b933542ff)
(k 7 10 0x7aa32ad0f58c8f562a747698a2149a9cd157ab043f88d3998a2366acd1aa6286abd4ff0d5848d57a9ff214e824501469ab3b0fd348914051aff66a2c2b418c7342b16122b49d8c539a14917a89d8fd314e7091fa8a8c590bd53a08539c24569dab9042cd6124d4c53f62e76bd58218a7ec5c20c60922f57ecd59a9f))
(br 131
(k 6 10 0x62982f533462aa45c81c58a8b7a83bb14b984c841da9520d9ac70c530462b36122129f40460a131d549093b462a146a90962bc41fcc5848ed4a916cd19a8e91d849daa9958a49070921276b358f3b)
(br 149
(br 127
(k 6 9 0x19a8b045add9a1e2c551a545698a4d4b766b1c13a4292ec529863ab4b9339dc315463b58218a1eb3531682811258e876c75229566846a3aed11a8eb35528f)
(k 7 11 0x54bb44a91d54a9422ec53b5823551d3b552b90629829f0a176aa51e3049d3545c91da4b14ad3bc2421335212c522a84aa51ecd18a9a90919b3510a6087d4e99ac54f92af518a2e4f53b842a94c12a447b36021dc529353559a2a573170cd2958b250c7469aa3366a2e552ed8a8cd09f6098e66cd431d9ab7146668cd4783498266a3d3e638eec51da6a98a5b8b93baa6133b))
(k 6 10 0x1093043d4a13f9facd1266a8889eaa53558a3154660c844ec3ba224ed11629ce1258d3b66b1c609222133b6690931476b06421731d13f9294309334848b990cec2e4cd214a119b498ebfd528f)))))))
(br 133
(br 81
(br 119
(k 5 7 0x354b12dc17ed52b69f110b1a9f1d88a940fb351378ec458a2849bc455b09)
(br 95
(k 6 8 0x11162a7ca915a6aa444367654a944292b7c91654bfc419394566e458d532478a062e26a64ced3ef5)
(br 131
(k 5 9 0xa0cae76a50609f43e93e45cec64cce1a95bd4629414cd06af)
(k 7 11 0x3e916f5192ff2bc6295ef918a1cc7d7a89ab155e9f2122142066e64c54f17a89552886b24ad314f57f84f92ac557cac0dec5356120a9a08812a49578ced4a294ad315fe212c514ac10958ac64454d245d22c90c9388ff4190d4abc5ea0c17ac34a908e992fd428910c945a944094a2563a7d8a8911f61254cec4a9163e6b23f4f5214c1314fa54bfe6e8f))))
(br 153
(br 84
(k 7 10 0x2e47f95ec533466895ae4a70712b52972355228f111629fe4897252925284879231166afc4885cbc63a4944959aa15fa0e2aa4351d78a82851aaa10c6af95a6c869199aa56285115f91d355623f4cd354a519a14b4186c4572d7)
(br 74
(k 7 10 0x1eb2b18a6a88335e423552216248c1cd77eabc1627d7f95e2bd37418f583888b147e9ea7f8533c622b13553621ac96ba742987cbfcaf15f2b4185bcad36325111354a6725683b9cd930d4ae0e07da09930d4adaecd)
(br 124
(k 6 9 0xc535462937418c54d895a6d82ff18a56ae4649fa6a92b1729b0fd9ba0d8aaf1926a8c94eb5c6b9114d8d79b87726c88b5d7212931461468c92053aaf20e6bc4506cd)
(br 69
(k 6 9 0x41d06355aeaf20e41886bd4ff5f87e94986b25ae9d20e0f57fa563560ea1418c91358e99241cec6493250bfd7e10638b2488ae5aecd)
(k 7 11 0x192af04ae82ff588bf2bca5106d764a742fcd72b6224acad35c5fa0d3220d4a2649713a50a0d92cd0cd14953536f17a87899af55f864abc17eff35cf5588ff35d929d0f1326765793b7ab04298b9838325324e94d7e4d9373245cd05ae0a13e8c2af136730de9d41b361a81)))))
(br 65
(br 87
(k 6 10 0x13b1f28689f92a123250d45cbc6690d484fda0c1c6687d7e88b08b3ea4afd868c53346291966d05257ccdc2de8a84866d04d507a99a7f43e827db191520ef1424cd18a66a128396f5345cac55cef17)
(k 7 11 0x88b547f922434f541ce61427aa23634d8ef6bac44854a1f2ff42a227ab141df3b529417f9211217ed05aec90c94f8ad31433a950214a84bbc9f4289f5091727deac10e66bac620535324431927f2329487ac3e825064a9522e560a5399fe992221f53b64a7c8b2825fd8c10a7ad065292bf61a4444ae7688d05f2cd))
(k 7 10 0x5c922294913354222d45245eb4f14f13e64d060eaf1ea5c8851fa429f5926a8fd355520afa0c34245172b66b5c2a63a5692212b1d245e21724344ccd4b966d04908f9434fac96b90d31427d8ac10a55c90962bc4274c18689d8eb25de193372b44d59a64a547c922a2a434f24215ec53252a5cd04a28a9304855c860ab4c5848d548bbc38a6e4d52a434f558890c25415c8fd0b957b34f564b5ea673))))
(br 81
(k 6 10 0xad3142a676a508b26a64be44abb58aaf1fa4449bced4a3b44a952c57fa3c548a9528a97fafc4794f5f8bf569624748ec454aef09f2a48e8ad88bbd624343892aed464215164fbf592d7)
(br 73
(br 119
(k 6 10 0x2a6829b0911663abf2b4c910d03a9bc8b52c744450d47682d51178ebf43a9224dc4a8eb418ebb552b9)
(br 77
(k 7 10 0xed549014744758277868cd182669ddf22a4c10a948b34474cda0d8e2e3b44963a80b54cd63d3c435da7c8ed202d563c1c0912a63ac76a8ed23b2514b01608d53046a91d76aa5720ea80d044a5aaa08917cd444b4f14a8e33512a7cc659b2b)
(k 7 11 0x4d4475fe3fd42c7668c1334a78ed7faa5722e4a50a5282ed5caa412b633fe6a8c952cd47cac5295e23b0d3e48ea1a10a537cbf4869fa22e3a0ea29c752b76aa573071fe474810fd7fa3af9609353f4814344ddfa4089bbf47145be59abf)))
(br 153
(br 77
(k 7 11 0x869f26b9dc304ee7c8ff475532b31c60887b048bb350227476b042755ecd7c8ed294cd11d21eed60a14a1135669aaaf548d50eecd639c4256778687ea1443d1d6295ac12821dd2b96b35f23b4f93541de9f1d1f276a3b2b54ae445cc54e98e11d95b1456b1d0a2c4569ae733b92b1da2a4fd58883c3c95c758a35c3ccb5aa1da611af1113a8110d6ba32879c59a6321e6b9cd5e95)
(br 107
(k 6 10 0x19b3523214dfb21172648853f4d55793a4459b0d1625c9531413891d3b432c45725898eb62c46a9dab92987fc7656a9)
(k 7 11 0xc560952b90c6a7b34628f9669358e89ab347cb14a6af063668ed548ad3366a172a4d04f14b4526827882768ea7a565a5362bfc8ea227c88698a54ae486b343368226acd78862b365aff95a3c2a5723b496be59a17266be52b3b8951f2c5324325fa608ed54ae494a6a2bd390af4ac3df231c9564b34a70709a98a731079a93539b35021fa86b35164442963a47622732b695bfd52bf)))
(br 169
(br 57
(k 7 9 0xa518a4ab341faf942876aa4eeb90f938876a7cc95c88ea530f4852aaf1172a54a11a48be517668fd14aa95cafc6a9da474ed868a93350d192fd9ab5c64860d1456992fd9d87eaa4529fa76b05723f5ae4b452993173b522ef)
(k 6 10 0x2e48f41cef0c97794a20ea13148f669734f071628cd4752a5c91d53c629aa12b353f445b163b411724abb60eaf1522bca9869fa2bc43e3aa96a91d19335668b912a5cabddad7))
(k 7 13 0x21a7c9dc9f0f15c9926099a434ed336a29a9fb174dc8694f13b257c88e9724d59b254f84694a5488d6693a7719a4f902294fd54a162ebf0ed7e8354a957bb46695311868af2a43b8fd4453ecd9ab5c8ba3a7685cc5d1d282ed429011730d192fd3b43b5929d0fd8b9dac19d8c51da3b58aa927622ef))))))))
(br 81
(br 133
(br 95
(br 122
(br 104
(k 7 11 0x27484a2a78a942dc990daa522e81789154d498b541029d78a2b29aaa444547890b719d840a15151354a676f1b1846cd511282aaa943c54a4e91a8193a7c86a522529ba468d6a89f5e929454a0cfc6310a3e8f138a7d4a09d41d84495aa94a6a9140ce4408812349caf49ca2aa54e81f54b3178931495ab0f040a342fa16528684dc919a91f277e820d22852962a214a52f5e2c9)
(k 7 11 0x54c8f3c44d51d78b54479e2c90ad3561243e2a262d5325e28126e4fd17419170d21288909408f110951522122a578cd58a45c81212a560848a640e248d46529da4e78c5d929f09b3081c5368b9c85f26c92d44ae9c5fa2b68117d251275693f37848848fa6307d4ca7c3e8c93589bc76ba40a2c8793b295358e92964c5de2bd))
(br 94
(br 82
(k 7 10 0x789fc9091d27cc9a09e28510a3c92540c248488144440c65520eb2b27c77c34948eb1d789f456d198b909275de56cef7889ea4b178787112584a0492c842763a9abc6560e27f215929909f3250a435e2484f14964e3c612d1)
(k 7 10 0x2b66a62cdca2a4a15a619bb548892b4749ba7e6af112526e35c24c62648ea4b0995833c243a99285458318a195c24a92568ebc4faff24a7f92524aff0ff3c66b09958fd25684c961e444a1099789525f088d55414295222d3545d2b789c44e95278bbe3a9b))
(br 136
(k 6 11 0xd10d13e847a44425229f122ef132a98e8f93448ebbd3ac51e21171d508f9344ef4e84ea2c8ebbd22d512226eef84ab45488ac3c86a2ac96890922ad14f90914f9ba7e91c75dea5)
(k 7 11 0x993542055a13f1d628d16a8fd64a444d51d6295548daa9b1aa8691d54bfc2449ba055a13568a347fa658a648d1205aa4dcd52a49f1e264a1a1b4ad9adaad1528c90f110a78b461aa521aad2127891d4253e3fdf23c50968b1413aff1fe5ba45164952142502425a210317345e2d534cec68868c559247454bfc40c255a11a235a2914744089145bfdaaa1))))
(br 100
(br 137
(k 6 9 0x7aa84c525415efd7c92a5eccc4a945254a15ea6412ebd8ea1a4ec41abcbd7e91d12f0d11e162ad5061afd7ac5c2957a7aa1a10a9aabc2dcbd2166a9cbd5fa2744090652ab62ad1)
(br 131
(k 6 10 0xf53e47aa545794a254bd7accc1e2f52957a990889439dc543f90abd5295b4ac86a2a7ecdc6b1194dd5a4e8a52761a49dfa835788697af121b150679393991bf5ead1)
(br 71
(k 6 9 0xc52f491086a2c8aa1b1722a86b46765ea944a97a434bd4589f22eb22f5a2106c10a56097af18bbd43d4a58693e4597a17aa517af5688c52f4910bd68a94a337)
(k 7 9 0x8b4454a266c17a95f0d1fe22d5ef91274ed4a3f454e4e276631557842bf4af7ab4462868b152247460c349b9a3153c4855284662ead0f145b147889bab49d8a8aca744ea2a78a961ad15789f0c1a0932950f186a2c94a1a14a9578c5c8aa1a78b45eb2b))))
(br 120
(br 94
(k 7 12 0x25435b14247354a98aa504acad021a3234acd6f506b7a89aa8b090953ea5e56135575171d0b17a94a6895d1ea591d4fa2aeaec746a91e132b15d3e8f568a129f9ba3c8b85f8e8f5878a52af2311d3d6467112e9595a6c8b88ba6f359587d2643ea128f10ea113d4ad2e2cf4191a6e3aef)
(br 98
(k 6 10 0x22b5d52b441f53e3d5a28f0529ab21458d56889108d57d0cf58ba6c2be4229446bd5a30722a428234a5458aea9aa568a0d5e20c4781b47daea95069f13720d4ad17acac44612ef)
(k 7 12 0x20d0f9da1aa511a20e0ef529e8b9a277b5426e8f26c295438ba0e2a10947506409532b6a88f2baa1a0c11c8f50d068100c35d959f51741a7dea20c4ed115284593f372828b93e45a0dea8f116116a541a6e1a14a5093788c75deb10688d157a962a2bd1d2564f9a220d5ea5868479072b21e478a1a9452a3d071711752a7c4092b23a506567d2828ec5d4a9509f11e4dcac4fa2e43515276568352b45eac1)))
(br 135
(k 7 11 0x27613f3157a127ab441a33b14a1a2ad4093aaf8a8a50a54eabcff62915424852844092a68895346ba2048b262d18aabdaa3141bd0222a9d68b044089d68ac46881b49daeb4612d57acac3e48b9a29d8a8852bdfa3e4d1214af62858b45ea24aff24625e4af55e834676569312bd3b151f27fb1412eff92af44257a2c428672bd4e892982bd7fbd6569b)
(br 140
(br 94
(k 7 10 0x2c49b15b0909b6089d8987d7fa127ace4848ff47aa413a9b1f6267fa122123ec4dea24aff075439371d1379aa4b0954a84929fe8e9ea4c9134744ce568eb04fa26e92cac9b1362727d47c4c3291e4e50252bbe1297)
(k 7 9 0x21a2563ac122ab11390eaa98eab408386a756213f1d5698b110ad898d6256c52b53623a68a948ba1aad11789a5627cf9272d19bb14a9898b46871541abc0838aa2c2b49d41a7d621224b858c249d41a7d8a12b45d06a516252a7c1153ecac5bc351741a0582f5))
(br 145
(br 80
(k 6 9 0x115152779133d5a2d523a3d5a2b1304549a2ad051657257f85165725899397a846d0f073bc92c4c54a6e3a1372b1ea2a65656c4e12bd)
(k 7 10 0x849a2ad55c3bd6246b1423ac52b5df11081295822c4c14f92b3f4849fab768bd43f5258989b15192cacad7f83ea3cad1fa909829b8e8a19a2fd7a8429532b1aa9b1aa3a88f3453e4d4d556c4e1224a8ebbc8483064a0d24b84cacfa8f0a8a8b250d5b3c265677a6d2ebd))
(k 6 10 0x57d147f9d4424d141a3b15102455a2f511d8a8d14eb54455094091568ab486a3a7a8f922a4563aa93455ac126a928a93e92b476120fb350faa90a99ac255abd)))))))
(br 141
(br 95
(br 107
(k 5 7 0x15a52aa426d0d6aa2c34864c74d542a229f14a445aad1)
(br 127
(k 7 10 0x11a40536d509d06990a344848d274be9b6aa2c6495a27434a344ea6daa62be4569fa62aa4234a98b9363e89b3f4c5348fd4d51d23b2b3891d4b6020ea26ca51e890a74fd214d3170aaa9469428a526d3a54cae4abd)
(br 82
(k 7 9 0xd51de68a2f151df1d0596a9174f91568a4c4550f688a9808d14f868c550d1224fc9454c062f3b11543552345aa07d62c5c43552d14f8ad3543e9331d77c4494901283258b89f88868cdd01496761fb41484f11018b9de929bc548ef789f4428f23293a78a663abd)
(br 77
(k 7 11 0x1fad122e2366a264692a63a7c8a934622c5050c95014088aa22911331d10a629430145888a748ea85de22a9168b541fa71282ef494435253f6c63c5254e8fd38c5cea234496c7413e478b54b18e269808a91432513258d53010a93f69251c6f4d62e3c65671222274de5052591bbe3abd)
(k 6 8 0x192d10c968be4469f2ad12d9a8d1649f2fd26a45e22c5111779f24d4810a137a762e2e31568b5435490a6ac5458c54f88ba3488932c5548468d317222c50f137849d3e2a88b55df1d)))))
(br 100
(br 107
(k 5 7 0x2644f89f57bb43f54a76a2c769624a4215da7ed4c7ea7d5ad1)
(k 7 13 0xa15ea64568975e8c557bb4529153b4fd10ac557b4418c950af56a7dda0fd4e95a215da27c912158aaf295a25f12a2be664c89113e639423e4bd62abdda17a4d4c57c89ac4ddaaf17a86a2aa568c1c628ad2f4de4d4fd3163a09ac9c855ec4dda08ca5a6376af4305da045c74ed93a32695e834af58b2b7f9193b4fd315220c6bd11d5ec5c8689aa768ecdd7a8b2768890d5eb454a8f))
(br 120
(k 7 13 0x4dc5c6bbbc6b911475370d1de2bd11868ef45c22e6a549df1d27626eef88c351e1df114da94224a91114488150bbdae0b69d2a48ea22ef4db5448dae8e89b4761a137173450d0af959371d52b04137175895e344af528a94adfe22e87a6cef88b144a98a2773552834bfc3e91622e6995c751e4d453d431d779173fc35471255ff2b43c8b877cb64625b4f7fc049589748ca177c7536bd)
(br 80
(br 94
(k 7 9 0x26b0713a54bbc49ca9478ad77876b0414ceaa93ec4c8c88c9a51eff14f7f8ed2b475a2861202978e92d0c327247390eaae92544d1d9cc3d3a23b2328a0f63d92c3d822b5010ae6abfc3b65a3b61f130ea80a1e91c75529b)
(k 7 12 0x11a4d847626912469b54b54889f2234469f3138a8a93bc91a6daa21e91a6c37bbc21ca6a98eab4778d16b8d75688ebbc9b07d68b5c40a2e26da2ad8a8515f21d6228ec346b93648dded50639de7d346265791948d36345af154eac422e8d0ad9bbe62a13556be61a31c2573345d52454468eaa963ab4958e8ef1a254c3ddac1))
(br 75
(k 7 10 0x77c8c4f8d5689532d1a25492d77c44479ae4750d1de68ab6221a29b044b55a2d796ac4c10a5909211f65a0fa21e5b131fa80a3a8c9114766ea57792d54c8c92146656ff26e4dd218ca951e23a8cd3ca7c5c76a527f8c1486323b4d11fe8eaa47fa3b2196cac9c95a3f51d9194f44d1d96bbd36bd)
(br 70
(br 135
(k 7 11 0xc10ff638ed7cb14ad25a3b676d115a628d124d826b0fd4a8fd8994a6289544dda0615e9829524250521aeb163b070ff44d6231c63b04d221a76b047f9173e52176b155e1daad1dac54284e4c1929f31311396951275213064a23292d0dfaff06f83c757a9b21a34582d7)
(k 7 9 0x2dab4c51feb10ff60a4c628c756862a44ad4d9aeaf1f215d92be626139a7a6c8f7faf4639a234468a945498f1d83896c9c3b55b1d778609a43458e854d9ae202ef0794858b073fc7e95a1aaef808c724aef8ea6d7b23))
(k 7 11 0x1aaa914a76b04689daad2f46aa3a3fdf225618e428576b143f51d294ed608f94746390a31d5eed568474ed57a557a17a63c74f911d4298eed62c1c889da1da7b21d5a1f2fd474ed5488e9daaf608ed11363a2f1d2628e9daf962a6cd7)))))))
(br 77
(br 135
(br 99
(k 6 8 0x315290873e8ea4cc74578ad10e4cb16762b542f91151feaf62909252d156862ce51560a340ea614384267649646610c242a651abd)
(k 7 12 0x205630d1da50be410333949fe1ec3da5dda1fc8d25e46bd1da60952266ed4a51d2c61a315f210da0a46ed3e476ca5a23e51d48c999f28ec342364a99bfc3048599a8f295e98c2f4f9a2a1a7fcfc285da7a8a521a8d22af92a254bb5822a30d3d56210a7c952ff6289d042953517cc348c83087d4bb0485a8ca44e63223497a8bfd7b2b))
(br 140
(k 7 11 0xd12b4b10d15896c5898a4b46396d5b1115a3052a2048d63bd4949f27a9da115409a2b131d5aa118a1f263a35224188d56abc48d5a4a64e31c5ae46ff9c848d174ece4a90b623b392a646ad509293fc2c4ed369d425c743aa6a529ea91923a29173b5fe94ab52ebd)
(br 145
(k 7 11 0x3448eb148eb04569eab12aa96929a09454963a204a294592a2e849d562bd15b968813458e3f4f53bcd1589823443458ead18e68b04d2429393f46ac244e96275182688d584ab4969177f9096ac057a8d1a218258b45ea235da0814ece515344409a2b10eaa96a884b1c2c62a6ab455a1da0aa8f31e1249c1b87629ce53a474d5549d458a3a6aab57aa1)
(k 6 10 0x952b4c50ad68ac456a023fe568e8f6256ff3188bab47fcaed6bd08d4749d3b56e0d2832a43b62ab76a89d45c4e9aad15886ab440d12fa0e76c756818cc25489dce4b64b9d48487b474d554ab57aa1))))
(br 157
(br 100
(br 138
(k 5 6 0x11aad4092aed21a76891ab5fa3b56e2c4f92758ad1)
(br 156
(k 6 8 0x2f43d57aa1254c518f3323a4d460a961a14aad7e89d62c5c2f5ea4d4f52961a18b1713a63c8dfad1)
(k 7 10 0x17b353d417b2117a68cb66a7aa34688d15897a3d4d756bf44f8872757a51496a75a2c50ed6089ac852d0d1769eb514696e1a32d076ab57a4f8ed68c858a31c76af45eb144d52d8b8bd76ab49a9ea62b45fa7308e8ad76c845e8d156cb51a15a8e8bd76c842b48f1ad7a27c9d68cb58a2f4d12047f9064b4be204bd47c5c0b7236888323e2e9f15a20c6b68b1dfa85)))
(br 80
(k 7 12 0x8a87aa14b63d45b1bc68c3d3735ab48a91540846a0cad22ad76888aa358eb11357c9da26b0d3b44250f48d8f1546b046a8639a2f50f54a98e245a2d59c8c712a43dda245aad18aadc43890a5a8d3a81bcd62fa355a1d4ad05341ca1a6a84bd4ea45c8d56c8c1eb512fc3e72bd1154755a305da0d6c76a8ad0ed568a67510f4dc14e6f2d3a9f57aa9)
(br 135
(br 70
(k 6 11 0x1525e87d60a543b49f2f44b51d449ea42506c72d860a12c735b143561276ab4628b76a8d52961a7e8d57a86f215dad1)
(k 7 11 0x3043b5a2455827f22a345623458efd1ea769aa254a50e654e2aed12a48b55a2b72564f8ed7c87d4cd092658e2c4d51faf91aaed68b14568d13b48abf58202fce4fe1ea6897dfa951faad5e8d52f4769aad15b8950d6852f5522a4485daf92f4d11ab3f17a769f2152689adab2b1322f496212909a2d53e499418f935b1d8a79))
(k 7 10 0x2728a9524d139455829315a609a48512a45c7d4251e1ab0956af4628c14f8c1314ad638c11faad35c7e9aa608fd3555b396884250a4d4fd41cf59ca3c356124a468b5672ad5e96c272d5688d1629096086ace4a92149c90a6926a849cc84982549f57a6b))))
(br 149
(br 100
(k 7 11 0x18e4abd4485514e51ebd17ac51ea86a3a3fe5a18ef5314bd30ccc5b98a3157a990f593aa29c8bd0c72aab448a547fb142552231463d450af596c5c3165a2961a10a91cb5ea1269d14249ab4568934ebe49693a56c8e2ad12421424a9028d8a8a13448aa556e3d5822144d58290a5a873d57aed)
(br 80
(br 94
(k 6 10 0x3d487a1c9c8ff48c97349093b449cbe7796c769ed0e25c6398448dfe63b04358f6a93e9d4949da9193725a8488d35673239aa4e5548ed1535272f58c92d22e76c8dde1ec3b5232fa1d52ad)
(k 7 9 0x354355de4d49ad4d2346ab423a916aaa44a48d7a8f522a7d245da22a8343c4e8d18a953236aadc4a4f98a89abe61a254a98e9ea344a92a254c3ddac12124249ab462a3446ba4e77a15aa22a42b1c4690ad17a87cc9c4a492be62a7ac6449492ce51591bbd3ab1))
(br 135
(k 6 9 0x6b20c7f94a7a8c17688d3e5231ea54bb55a0553d51a9512948d1aad5ed441a2af8a97a345f22f5fe76c64354ed7c84692e429526b7f83b4d542895344d32d1a2f52f646c5)
(br 140
(k 7 9 0x58c755a4747fac48e9da7f9a58b2d12a4555a628c50d18a91d3e58b5341abc4693a22e8ea0d8220c971621ad1ac76289d304b1254811025891ac756bd423d3a9b9f20817ac8c7a92a3e95aff9c95231460a54344d6ad1ea848a93054a096c13ea3d2ebd)
(k 7 10 0xb108f54cb78e9da7fb144388f474ed202ff3eaf4568b11ff2d628b12dcc57a8950fa3166e7f9ac3bcd28f5e8ad0d248b145691560a4c5b962424d15689115a48a149f92a689a58b2d16e16ed162bd492892a128f2b50e0d19cc25ea0c30926a92b04a93eaf51b23)))))
(br 61
(br 173
(k 7 9 0x2f4c510d88ab420c916a962404ad5ea843d4bd1eaad4086897a17aed77a848898234562834ec64868a15497a43450b54bd7c8952a46ab44579eac1142bd76c3c378bd4c83165b1168840a5c6f0f540a1b35215dac9)
(k 7 12 0x2b4d709127c6b629173bd5a6b85ea54c51dead088b455ad74bc646097a4a4f9252ed5682fd0499be52968894be4d16bc3c6097a808ea1dac1489175683d582951aaa9122d11193d4eabd17a54ab4be1da8aab4917788a9aa76b45aea113243c977692d3e4ed22a489eb29688ed09194b44d615aed1624a52d56b45aec9))
(br 145
(k 6 10 0x768fd40b4468ab4548d1a2b141a24fa05eac118a4a95a649424683ea35022951ebd091969ea429425489cb44a95b8f51a2153354e55b092857ad5)
(k 7 11 0xc715a768a91eab76a97b531226318a404ad474869f57a9708ea5d7a3e68a314a1102af102f511a4baf6a618a609431d3e4509ea8d1091bc7d46af58f191aa869a2354ad0f546b14d16390d35486c952d76831d8a6acc5f30f22e609177ea6218a8897a732225ea5c8e9fa76a1642434c722e0ad7ac5ceda99cc9a91e86a5c8b91763a165a34672c9))))))))
(br 133
(br 120
(br 65
(br 104
(k 5 8 0x3d421e4aeaf1512b9dc354a2861b47f2829d95a95eac118a4552913b214adaaaf)
(br 119
(k 4 6 0x22b094eac486b045f96ecd)
(k 7 12 0x5c98a314a5608a515e8166813a45d75eab12e4629aaa0abd2b2b02bd11a1a2d8a15e8b6ac84286b12562e4c1a1a962a534a514357cd58a23ab12dcaba86af6a8b707b25c3d8a69d588a56094d475732b14a5b8b92529aac45ca94b745857b144eac487b0503437ac5c4a8a54b82062e29d5c529417accd3a14a9d16e52a5d72234255eab11ea810faa56091147429657411725bccd9b0d)))
(br 145
(k 6 8 0x68c54779a23bd62d5084cae9288b1477b3412ab119a4aae6560a6cad4ac168bd4839de334ef4fa1e3fc45d14f51499ac26562333311e5054584cae3abd)
(br 153
(br 72
(k 5 8 0x4d6924aac4b916e4444092af558b542a6924a972c51115c96ecd)
(k 7 12 0x10d1168b9debd1de7a8a53d61a9d16e5c8ef2e57acd135356925084aac486ae5ea14c66a6a4d4b2bf12a5c96b3fc84cd692975ecac2e57a111a1a56bd668255632b3448c85cd0d4988af5eb0f1626094f5e8a913a549161f4b62a49d5fa56bd38895ac4bd2dd2a2a4bd2425e91b86d3c2f4f529cad7208f52ae4b1142b712e528975baf5df1d))
(k 7 13 0xd12a4bd1825e9c42452e87a543d62eb941c354cd5b8a54457245d1b12f1d5ebbc43521459a217acd8b86a9ea5ed243d4bd4ba54435624c97ab917e588975e9727595852c5cd1222c53341625c9834d12b1914b318b860a95a2f508b13245c65eabd8788b264629aa66894a6ab12e440addeb173452343))))
(br 95
(br 65
(k 5 7 0x35434477c1d4a8520e434f966c4416250d029d8b899c1c998cd45d0e1a05893c8ba1a75a2f5)
(br 145
(k 6 10 0x23ac5354117213bcd14e99b1123a42445b453a345aa26a9f3bd9aa119a12245a75a2f50c6424fe07af5474299d51610f35e4aff08f92c2447a371d548a1ae46acd48ea1292cac0fe998ebbd9abd)
(br 153
(k 7 11 0x5e8973aa3c354bd3ac1c6a8812dcff5e8bd3be3a292a1881b3af61e167a4a4a7faf5ae5310a508d17ab041ea815c8b9868a1778d71aa8d9c43abbc408812dd113aae43a97d7acd2228e9fa1734186840b354246cff2228c8b93be3a5911d8d9115c9fe3fcc63351d299d4a491b92b5d7aa9)
(k 7 9 0x2e55266c5c8b08d2158214540c9445ae59a9f13e2a51627c275528b92b5c7e98a7a917668f51a311928fd3d48b9f2cd5c92113a1fe7aa8a9d45c957b0f1293fcd53887f94a851ae66a844f89d68bd44ba1e5499abd9285ea34812147fa2d7263))))
(br 135
(br 161
(br 94
(k 6 8 0x1ae9d2e44e53af516e49502cd12560bfc928ff35c9cbd53a5489194b254459aa1088bd52a3d4fd5c88db5c3f572f52ce45a9a22d2188d14a4bfe4a97)
(k 7 10 0x7c9218888d11a9d223451a2ff92b14608b149517222d14e84854b250a5acc5d731522e2a4b11317cae4ee2a4b94291757bf47f972295824e88aac42948d7e8c1162608c140d662ab98b8c115e58a75a2f512527450532b995925282b98b85cc45f2cd))
(br 107
(k 6 9 0xa595952295a27cb047c87aa75a2b10979284a64a889fe53125a4c6e663341f6921f45392a5c0a69792aa646bd)
(k 7 13 0x7cb14262a2a055e5c8b92c440ab6b22e4d13054b151fe5357222c68ac53af533462834502af2e42962e68a762a304b914a9d7a8a5254a094192a12813e59b630ff4257a24a8114cb7284a2af59a2e4ff0815e9fe7b7accc4950962a2a152a1668b13fc345629d19a19b414aae5ea1fe4a450d159b251390a6974e99af514992897a2c257b23)))
(br 140
(br 94
(k 7 11 0x2795e26aad35d1d39b048e8ea48dae9d11b38982cd0d727891b5cfe0a648d132dce414cd191b5d3a44c8dc8c48dded7669253fd331ff1311b92c8d52a107aa8a84c8d134ce568e85328b234cc3e87d99bbdae077d15827d4255a97)
(br 87
(k 7 13 0xcd2b43150258a5c95a2e86a428d0c17a8914758a47446b5d9a11a9556ccc4090d345ae5b8d741e66234244c1275ea27460bd61ab10f58bab49aa2e90b1446b344e8ff62b468683117305ea27cff2569d6292b3e49f668d1484a1a7c4196f2b45d5b13)
(k 6 10 0x8eac4779a2ad18aa91525bb344556213377c7484a27152a55a22aad13e68a95820da4fa1aa566a8445ca2a670d5884aa1ab766847a7c9593eb112b45d0d41a0582f5)))
(br 80
(k 7 11 0x13daf25778f50da2dc55a2b11deb912b849a23092e14cfe24a27b4438a4a536baf413e6bc957aa9115468d152852c7484bd43f9454fc957ac11de09936909409532b3bd720feb946c3f8811fe4a77b5d7acd)
(k 7 11 0xef0d5475525c8ef23aa9589dc909df111725896ef50c13e8fd474c244d2b17247a371d11d334a93eb5e82474a2cac548c229b5e4a4951311ea893fa489296ec1a2cae12bd0ad1deb9428cd345ea1632534551125476566ac2521286fd1ae849fa1f63a2369f92b04504ea6b8b9236c14fb357a8d))))))
(br 135
(br 118
(br 94
(k 6 9 0x609a44a68e7b077a390d4666628ac148656f9057b592b5b894d1d2b1dcf64aca3abe778dd04348c63d8973a85165246e4b4b0f697609411ec4a4fe9f6683d8ea4fc9552a1)
(br 96
(k 7 10 0x5cbd54913b8aaa48d94551d438a897285532108d526862a41ed2e1ed527799a562362b4a1234f6779dc34a4a764a53b3d9294f93b5251a1533b08142abc12eff2764a86bd682d128a2154710b3357899a972910a8acae924ac3290a8a9de76f9)
(k 6 10 0x2528128410290be4d127d5e54b14668cd7c890bfd0d4a5a2b714127d9a5049324aa15489d2821d542a98691d13a66ca450cac54a5628a9d2a438b35153bcedf2b9)))
(br 124
(br 104
(k 5 6 0xbda2a745788d5ea1451632276af98bf44e8ad2dc4ea865315)
(k 7 12 0x12640abcbd17ab716e5e9bc336522f4b795c3407d57b14a998bf45e9264655e2f56e0af668935157a7b06362c6c3eade3a0fa5ba869d10a17a49a545ea14c2c10ea4aaa4102af2f6bea196ecd868932f4af15e5e926cd18aa909d609622dd1b282ff629f4588935c97a617eccc4292b8a8c5042b1662fd13b56c558e5489316e579e45ba359a99))
(br 142
(k 7 12 0xb93049f26426642a91620977accd2560814a3ba7676b9152b10932947799a4ac18d8af24d6f0d24246c612c5214e91b6693328e8dc95821841ed62909bc909254cd82534b933273252662749746e4ac113ecd0ea46e4aa950af417b5d24e365b8a109346942b714e4a17b070c15ea7649c6c292ae9a4916297a235822f542b73e90746c6295e5e92650add32c7)
(br 148
(k 7 10 0x50ab58e2c43dab4a515e50adda31518222a9d24a6888d284fac13d858a54c707d58a7425d153e9a2c15bc348c85b8f2115429916e8d638609ecb786b34494c70a668a5d0a4cc4e6670d2732528a8684bd165ad14e87b1f4d12365648da7d4259c5bcd23ed24308fa8ccad2f256083e91a81404c11323d83fc94a54fa859abd)
(k 7 11 0x2e49d066ae68295484a934433572234b111a58c24d112ea2d053abd16e3142de82cd22a84ab53206d4fc9484a4a8d5eb1c08563abd8a5c8d13f492c358215a25a692158ac72a53221a68b04b2aa54a2a44952b0f6774e897609530d0a1c3457bf4f54e952d15883d6b24969a9709d929526889cc94d12a5436524a8dac44855e264d142921029ce6b2d14e92560a357aff)))))
(br 140
(br 80
(k 7 12 0x92be4d11f27aa0d3ab114a7ab041ea9f57888a6a9f2a58ecd23a45d4793883c8d17476724b8ff2431b548329174a4dac12523d58e124c73fb343b63663aa53ebd1824d5524d4a5668c1514ff0cd99a8b290cd4190e2da46c7145556668ba763a768275de6389d68ca44c9a2f93b62a1829f2f48494b8bb1deaad)
(br 65
(k 7 11 0x1b48b9da917ab14498f563b342526913a66c448bbd58ead1a28ba220be4ac5deab114a58a3a8b98ec1129a585699b293fe563b642274c116ead14b7fb162e18a56a0462bfc76a0e9d7c8ad16e31b14cd638ad0a65ba546393a31cff3194d3fc9d3db15a2af)
(br 75
(k 7 9 0x548ad8b8ad68ac41531d588f93447716d5b11182588cd304b14abd4335f23d562334f61ee3a11ac12c45b8813db15221da315f23e5a27b56abcbe8fe276661a29d3a8b1304538e83fa6690aa4689293eb055abd)
(k 7 10 0x246c52b58e6915a5b18256a4c5899a334ad63bd42b58230484982212c14f9b58e1d53abd17a3fd8a3e59a2c463b363a3e4c730463b152219a60ca4668cd315f276c6d3e18a8abe517183293fc30b1d5aaf))))
(br 145
(br 80
(k 7 12 0x15ab12e45c92558bbcd11094e4fe1ead54764224f4116d84a4ab13551da2af4778479e47f4f8d51aa9f5eb343351d6a83f9d4917685ca7d1d117494fed55eaa4769a25ea8219a68a9447af414cca4957216d1eed4f85ec944851e48552ed8eb042348124a992a59a4543e91568a4492a2e9d25a14e4a68aa5aa35436884ce53a474c2549d492943a3a7d7a22a9ac2416eca455aad126a6ac5d5ac7)
(br 70
(k 7 12 0xb92c45c962ef34484814d62689d5fa90af4779aa2542450b1710a3b526ef5c880bf57acd091929fa1fb174d53e24a9abf5de24d2a424ed908b4c94ed3f5a23b476a2b2915affa49213f57ac10c5354cd1aa66a0c6299a739d8cd49862c246692242a65721e4d11fa4262a3465a69122849a2772155a4251d19a38a4214612309d43f543a3a7c3062e84ab57ac7)
(k 7 10 0x529daad102529dab92dcbd0ed5c97a690a51a56e4b4f5334ed5c8752525c9fb015ed045488f5157a2a4bd928a976c744953a7ea222a65a1fa9d22e957a81d4c57ea3c3f62e3f54584a4a535e82f4f529a75a2b1)))
(br 80
(br 99
(k 6 10 0xd16aa4501172274cd5e96b0d1949aa8ea233b5696c122b76a97a1fd3b568bd3e8cd2b46697a5696d322b5a34b081668d16a8995c90750c2650983ced5a22aad1a23cb556e83)
(k 7 12 0x27cb1344ed2b44f8ad68b54bd1725688ba2220506b112945c7758ab61a22e76c74d51da8eae5de222ad68927117939fc8b9da974e48bc757a9d0756a89127dda08d94cea0eb1d6a9fc0ff3aa1cb0c74d556ccc8093e569da1aaad379012b51d4bc857aa91aa20d17409de3555224476d14f52228b91d4adda5b4f90d204a9222768ed7aa7d7205b3fa7d7acd))
(br 88
(k 6 11 0x1333f53a611254e94d090c2505294453b0d18a4eaa4475524753a2b4c24fd2b15b33494a684af43094d3d49d3d89d2556e4ad1d2995b1722e9595ad1)
(k 7 10 0x76aa4d13d8a92059aaf2b4102af62840abd9a2b5a2b70a93bca68b90d3bd1794869888549de6f16f178e823cb777c74204a64796f2b76ae4a0a42889a2204d1484ff282ed9582a47537c843ec443d96e618e8a91523f9f50980830c84888f6266874863aa93455abd)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [103, 123] [105, 117] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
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
