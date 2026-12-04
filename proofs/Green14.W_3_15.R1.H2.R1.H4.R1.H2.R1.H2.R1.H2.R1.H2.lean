import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2`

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

def rootR114 : Nat := 0x2040020000000000000000000000000
def rootB114 : Nat := 0x20000000000000000000000000bf080000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val ∈ ([101, 121] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val = 217 ∨ x.val ∈ ([103, 115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 123
(br 140
(br 97
(br 95
(br 139
(br 124
(k 6 8 0xad2544a936b51294b5314a9294c4a9cb512a90e62d5025ca5c2b5022b652324bd2b556286731ad7291)
(k 7 12 0x1594d4c91564ea8b1109d5489d688bd5c89d09d64d14b9ada5c4f68a204ab4365a53ca7d2c4094552d3a244e644d0e5299848b44488ea1cd12a912eb90e25c9a29db48a2a04ab1a29d2e6b6a504ba95a2234910ba46a1a97648975c84695b2915a6111a8ea1a7523a4695a89548389cc6b13354a0c2a61e890a7688835c97c908d187a5d3b31))
(br 129
(k 7 10 0x17a64ba43453a32513312b6988811369d1d2ab2e69ea505496ae94b84bba54a1224bba5f22950d2343aa743e4fead98cdc5c9224d4c9448912bc9b5282f4fea71414c4813fa549b149569025ca45f21525cc7410271649a25cd152f1f)
(br 169
(k 7 12 0x1a254aaa225d286a9426f0d4883f9ac734e8a71d2869ec6b54bac344b92b4f1488831ac751a25f1e2b74e88d1fc730e635906a52a23a9ec8954cc43d9694b890b24b93c4918a8af2a49524440972977c80ea4495a913f5527b1a2549fc5ca5e63131511d55215188aa51215e852a4578fd549227352864a74b9192918a8a907354a542b4e6917c9315152f1f)
(k 7 10 0x868b93c56a21b4b1e34347c78c4c52a62435d7375482a4a541d2c344f1ac90d3c6634322a5ec7f98c4cb1ab71f4e98c648ad29522111436a23aa94296a23acc45ca1aeb5494f51c52a2a7cd0c2acf12e6bea3cc62677))))
(br 87
(br 120
(k 7 12 0x117433e48911a0f699ac83da64226229aa34eda1acc4c8aea366221e995984a5274b522b388889045c56864bd139896691768914c5f2ad11a4ea6a7c89aa75121668d093a5a8d59c4459bb522c5040ad52e4353250d1ac1051e5298a5b132628ecbc88a3b273f87122a4751159c9c8ea5b132529a94796c2d222349d0e28b2529aace1ea9)
(br 100
(k 7 11 0x12d25b032627cc4cfd089528c5468fd18a8d40d142691a24452cb44894afd234e24b4ed235123b43051b4527a0eab37e8a5acdda9132ca47498a3b512ab1d61065f454eb628a2c4439cc487a05129d08d23e91599821c54a296911232d484909024552252cbeb22446294353a348b85953a744e94e38a96630d)
(br 96
(k 7 12 0x9ea3a891f2ad0c22b56a4689ad0c98a868fc5d2e5647e95346d0c52895294fd4b91b1739d14244953a9021cd4a102891345ae3e74966958e86514a47cb33aa55fa204a55686522f1f12a57502e92cd1b291d21d31d23a8d44aac25347059c7cc311469294c9112632910f42c75021c47715b0e7434ba9d4b0d)
(k 7 14 0x13ab31668903dacd6aad102475122055a1454f4fd4aa058af912246898a355611aab11a52c356ae91124b8aa924913f50610224489294e285a0c8e9fa9726247ec685a34348ea4b91146ace522223a90252a0c3d94a7591159a34aaa5e1a23a444feb322454dfa3da5c3aa6a889022225952a0d3a0f9296668798462912810a7d4c8d44846a1b333f4ef6329e3150d3bc2c8698a0ff4f98a7556a9))))
(br 135
(br 75
(k 7 12 0x6484eb454a324f93c56a23b0d22427a74a5a6e2f51247d31286a3da54b4edc5521328ea945ea244c86952a75728b02f95997c36964347caff4513a5c8c986cc6871727a648329724e97c1949d2fc4e8e11d4c8ea46ca42648d68a7438885274bd348bab90b6aba582e91a5ebc44c9e268a744c9124eae6861d42f5e2b98c91e4d1b19fe6eb3)
(br 83
(k 6 10 0x8a9e2193314553a08d3d88d44cc4f95490d3c582630c914a4f4e86898298ca50d429294355252c275934339c5c4bd222ad0a468f6274f1182ab1a254a344a8a946b24feb3)
(br 91
(k 7 11 0x52c0c262be507171525c894a559231462a64328e278972a91724c5e2ad7c8649525cd0dd64a50d041cc6b28ea5290ae49d52a2c4e9724444ecd5e2132649293c93e96117430611d5534b41886a4486aa4f123a78a74feb3)
(k 7 11 0x9d788eb3e5151f22f531122f9acbc55a2b4891294d5e23c53a64c54898adaca3a2b5022ae6f2065278be4a196b9bbad528b22a44486b252a53c46d1c5691a4463b3715912a46d8d930d549115644451aa978888aa4b1952194ada7a455611a8e91d88aa453e8e4468651d119bbc53ab3))))
(br 143
(br 75
(k 7 11 0xfe2d9d6484b53ad17371515255212265274eb2a56763282a28b98e8d143468a74b9599411325a85e9cc9d5296e5cd162f5b0a519252ae5d64d511a290d274b92529aa2345598c94462f430bd3f686244fd54a5a137505525ca4496ad4fd8e9213f6622225d0e6910b92e9231719268cb68b53)
(k 7 13 0x759f28b1037cad413147652869bc28a1a44a0c409d61135398cdd16a911a21ac94a8835493ab31924c8769929d5c84cbe4c109b985324ebac75c9c7c983035a848ca4205f32d1f31726a5454588bad5a8711a648548fe8d0b340cfec99b9032da8e9034a55398aa445473a9886b26069137a9c2d54a7c8e63e4a514a3f458993f8f92cd0645494845aa572f920613174a04b945a94deb7))
(br 151
(br 75
(k 7 14 0xc1344609a24ea945e93ab905ebc468c34733baa61821d59277558bd1d4748d28ec95520baa90ac97556c1324d1599fc2962a938a92e4bd3a4b3928a54c4e91a25494b0d2ccea4c4e92cea291156435826893a3a57a2f49d5c873172610e29d52c843a4712d28b8681d6b2649db2959ad4548ca4088aaa4b34e8ed27572eb)
(k 7 10 0x1d62b31578ab4758c98aaa4569529b89515964aa61a11a76b453ab318222486b04ee2b2c12a4c959aac5c87f26e8b648c51928b4c8ed32478a1a995a90d2cc86966c90c959ad48ea1a46b0556133594d50521a789d6ed5685ccc456831bb4c95cc54eb4ea1c68931648c92626f22a598f14c4de7f548792144f242730de16759559fd821920d6c121a39a95564f182325662cd567f1821daf18a9bd22a7))
(br 167
(br 63
(br 85
(k 6 8 0x262a92444c606474912a33154a2432498ab4bd48889c74bd54be43e5554c6a6555313a4eec124a2a66e444c12a4c99381452d4896e26b3)
(k 7 11 0xc146ab4206f930502b50a1ad5324c4989232d13248d655af122a448b7758f159a7429ca9998f93acc1a28a72d4ad266a9948a70917ca62ad0c57ca62a9789bc15315304eb1117893ab393878ab44eaa6668304091aa92b6622a5d62d481835cb5e2ad12a568911a4ca254ad989d24758aa97c8ad2a4632635360821503488c11d6c94a95265152f11e268a756737))
(k 7 9 0xad12d45d32b522a22eb998a747893ab71e2344f122a98b253aa70f13056a0bac1558c122c891f2c556815a3a552f9172a545ccd6e09298a24eb08912a432067399b0421a8615b339891d235d262a454e6f))
(br 63
(k 7 11 0xa93ba5cc13e44893a2f4f93268ab350c3c68a608f12a66222dd63c4a91e2559527711303ad8a93c687332a64e864acc32b0556788c13aeff2712ea98974e82dacd5630459a62ed47492a62f978c4c609f225cf915a74a1ac12624750d609517caa4ee1a274a5c62be6061f2ad08132662a945878922bd17a46b04d117a2f5e2475055495112a756084b8ad48bc5f24d5056897446a1ac919268bb56737)
(k 5 8 0x1434cc6092240d2f370f1989220b52f5f25923a7cba4529525ccc52f13))))))))
(br 117
(br 100
(br 78
(br 91
(k 6 9 0x2d8c68f93a67530911a49747a662828f87a2c3f95e1cc1b69e5b25d1e3b57f2b15e4c541878b9d04a09a4b6a8a98a351f17)
(k 7 11 0xbb1fc43d6a5c952970ee8b98a344a298a31984915a85745d41315722850f2946954a3c2a4f6418ee0f72b18c479414bdd2774c87b25c315032b18d6a1ec99a5e7723e637682fa5c2d8c68f28a2e74fa0a5e7711a838babc479063b831a84b9768832f6959021527fa99145c90257235a2bf))
(br 92
(k 7 12 0x3465e0dea125e821392294a8f03342942af272978b85aa3c5a8a58ba5c47abc9a2bc8ba5cbb3d11734440ad52e13337d4c7cc5d422fc224617ca3d4afd097a3d3211747aec62a2d421432f25440916206a2b54b869267411424893240cbd5eed)
(br 71
(br 82
(k 6 9 0xb53d9177c8d1238a99ec5796b2f3e4e32d142309a22d4d145cc62bc97ad4e33d152458a99c56a3e62efd22e68825ce268d456a8d)
(br 72
(k 6 11 0x1164cabc4cacc7cadcb516e45c8b579661ec5d5acf494895a6e93ad4d115333a983298475134a5b153316a5bc9e822bca0aa62efd12e4bd66454975796eed)
(k 7 10 0x62a64a912d7ca84265662349e91a9721d6a2355f450b70de8baed42578d154cc4598b711a5b88d8baed4215d30a644496fa988da2a5d6a1161eddaa12644c6a6a2a355e061a0a7298a35524111a255da2dc9796e5062ebb50850a2c50bb55e184d1037a6f4162bf55269)))
(k 7 12 0x4c897468ed4aacc47d0e17c554bad4a9099234e211a9744abc47c9b9a2769fd662456e26422b5146a455e6518a50868afd4a2fc3f97e6b2843f9335fbf55273044a565163e975a8bf12ebb5085098afd5494125a76cbc768ca8d045cc4e21d2974493d4b4fd2349918a8b262ed50d4c4cd155e81))))
(br 82
(br 151
(k 7 11 0xc12049d0ed509024e850a2cb527b173443893d8f942ed5ca5c11d427493aaf08b5c83e4de93609a2a18b5345662bc46a3a9ea2a6f50b1c468975449d1028d345522745092eed5c88ea5b4b2a250c14ad95da5959a1c3d6a8f)
(br 124
(k 7 11 0x53b051f43cbf0a2abdfa3f446d152a4b44cd3760d749a0f21357ea79e85fd4d5a8126e99840922234fd30952892669ba856a8f14f9a88f2fe6e4f62e0a11c69e6f99b1c9585abf43a95f30d766e1064bc5e7a04f9e9fa6f23e66b9)
(br 142
(k 7 9 0x4346390d998c74366e1c67aa10bf408af23cbfa990f21aaf2fcb896e87a3e9622f0d07186ccea2a923e26ea75f8959bca7254e940849d44508de87a9c959398ba66af11f4cd2b4dd4ebf868af2fc57a858ec1)
(br 70
(k 7 10 0x31e66304bda86a70514547830b465a344a79c8a28ee57d170d09d5797e47d4caf87ba186fa7b1e67110b50df3715e0f6615fccd5243cbf2bc4355d2ece24a9bd8223ca79bc1c5371bea2bf26f0f68ca4748ad60837a2c4ec3da335)
(br 61
(k 7 10 0xa10c799d7c18f2da5893ddd5fa18c799c44388ae9c5d217f33548fd21e99c358247d0f10699afda32918221f3d2b49d68cd495863d7e6623c56abd0fa5c5c27a8131d0d5384d54324e9a9b6deb54789711e25ce244ad440a855e30495a6eb53b42862683b444a9a2749424790d54ccd7f53)
(k 7 12 0x25c39a9c4494245d3c5b840a2c88add6a16c631334b56a6b50a3c57c6f2dce6358731ad2e0de5bccd1ebf13d478af7692b828a2cce2215eb520ca58d1a1a5c20d6a7688368afe52344914848698f334e468d1431cad68cd43f52217420d7f0d68ca454897689334d52274c46ca1acb725c409da4ada2bf116af0af22eb74b86f2dced3457e50a3ea669))))))
(br 91
(br 92
(k 6 11 0x2a69717e87893a1e8b9da97256bf34ca49994f95a430513a4345d2760a1424bc3447a753217e49d1e9d2565992e9176d043f6562147ea86664f41aea6a5a5e2ef9)
(br 84
(k 7 10 0x1354c55b5d3f426c743e6a626273469538ea3c4a9662cd1a2629512e8797e712ce3b291298793123b398b9294745797f41958378b51be3a7199c3454c25d3240d06b217f5312e5f95f412366221e5fd0423cbf39d2e3a1168bcc423d2e5fd04d29d)
(br 98
(k 6 10 0x5151d4c847ccca2a3a5151b1726b0f40be41fb532570d274810914c51ac7a0895a6353266c77c88549c63a5623e2eaf24f5f43e3aa1)
(k 7 10 0xfe879e445d8e18f11349333b6a6a122e63be449d0fa19174ce1a195414749147830a3c91095478ada1a05f20f2f908f209273c8d3112224689d2ba9aa34d2711293e4c2938f923d2e917488121c9110224e95bb52341102f921a639a49388f9984babcbf95c7542b5))))
(br 76
(br 92
(k 6 9 0x8f11ec5ac9269d23ead25699847a0cbba2e2ba5c9baa66f94840abc2ba3c9726695a3e2e6be9866e6fa0c344792e5089ba5da215147ad48326e9ca5cae2ccc52bc8f1661435d2736d38a5e5eed)
(br 86
(k 6 10 0x3d91b1107f308f21fea626f0f3da5f590ed4d66e2671186897bb420d673528699c458e551353b66e4e9118692f10e3dabc7f639a44b9f24b62218a732a51525e6a91)
(br 90
(br 71
(k 7 12 0x2ba9b102c510288d14869114e91a769043e41ee1b593b6a25087b25a8691b45889542e91f4bcde499daa08e22a50225e879bc932929bbb54247ca5aa72788c742c6ada96196a66b3163a13352e3a6b1d61a4e9da91)
(k 7 10 0x9d4dc2ecd64349d1db37ae9031f22ea188b9b8814a65e13a40aec86ca63e1024ec4c2ce969bca61e970ea2cc7693a4089e7ba587b21c81309130814490d38ca52eaf07b57876a24c50b3a7a4c9e0de930f6af30874a1d76c7))
(k 7 11 0xc72b2a29229d18e4ed2c2b91e5153a9711e4446f468ed2748d08f8b966554baec2451a5086393b41245660c73791ea15db142cc598b363abd1a18eb33141bd8ea18e843acc50a1e5149bc74dea712b3097694abe1ac104dc8162a3d064b9514a511256314d19bd6434897488314de87cdeb34108f4192f1d8681dd5e15d1eb346843d1e4b9a4888534babd3aa9))))
(k 6 7 0x5850d26697a3a8f2b450891285664355ad113a3c86f23cd22668f47e8231c2cc59a8696b1a5e5eb9)))))
(br 92
(br 142
(br 91
(k 7 12 0x14327206a99171f050c5e7a959511524989130a3c9ea842656140942c599be422ca91850218542a522e93a56264ed2a6add04adc5e3e97041cae9e87854a0c4c9da978facc1074f4595b1fb538f94f95822dfa24d1e850de950bf479b45093a5f13a54916a5998244e35115243d0a45a075711e52ccca9ce62f31)
(br 82
(br 152
(k 6 9 0x1fa97284959060e430cad434f15645849afc4da2cc70755faa4df3310fa78971564ba1ea21565fd5d3331e73171395f916638bf5d88fbf52eed)
(k 7 11 0x4cd3709731c8b76ce44297b3d08b9c8c2548973884e57e5152e718f9676109a2d4973089709e95ad4e22561850eb516abf2a69597a978f89ea731f2b7334ae1a12f4391e23ce2b559d4412e5f978978789b9bd7e1366f126bf256978fb0423c9721cc21764930447a1e619b8493046199821eaec19e85fd5cbd9c8bd2ae63ce52b4bc10e8b2f4d631cbf40ccea2a1))
(br 94
(k 5 10 0x9306f2053649afc122428a5cdca7ccd526f24df28f2cc47ca13789b47d0209a913f52697)
(br 85
(k 7 12 0x23c5111211259a3d0a6915e2fd2216ab3479d41d51e99182449322fd224c52f43d2e2248ba5ca7acd1e23cb315e60b16d65d1f23061a2a507305422448922ea7a1448936245527598887285074c4c1629bc17e479d49795e479848e2bc4b89747a2423e2e614d85f9d4b55485aa3c2d84796d0f3088f5aabd8a811f2838bf6090f4b8b543c5aa3d669312224f072268bcc55e23d2eed)
(k 7 12 0x2744896a63c1c52d06b30fd5aa5c40850a3c9715e4b9bed60af50c1c5088f47de2b30da48a5dda23c831610852ed8b5140be437b045dafa516d64e5da978b850c1cc10bb0daa10da8f23a5c9591e4ac31c9d5e5749797a1eb3ac86f28459cbc3e4df1f0a137a1ec712f2c71f5aa1e971763e56a4ea3d2699)))))
(br 124
(br 94
(k 7 10 0x37a849913242a4c2666f47aa426c932ae2e4c889a9e930ea44a6c929561cd36448d68f37a44485458b814c6f90a264a23d134ca5c4dd33878c925cf1478713245b86b37bc48aa661b4c962893071789226f63a869e4dc6f137485253791764a3e268b)
(br 126
(k 7 9 0x15f33045a2c5c8f82a4c34f95848cf4a15162e0a130a442bd068b2a666b70a1a78a2cae2e4dd6a116a12be66c91295450243d1f308c920ca1a7881184894ad295a88f47c41a8b2928b2b8b854a3c6096a324a12d4c254d3e66a5)
(br 86
(k 6 8 0x8b4cd4a4cd6f4f1764b897529261166b5bd0c49976578832fd4a1e28b5bc7c4994f574a5458ab1573312e5dc8452d445296e1173349d762f31)
(br 158
(k 7 12 0x713044b91757845d434f5b93329f1755a14429822166621516a513345d1e4592e17d8ba14715788b142409c426c37a2ea1a7a1450899a2f4f47c956e214c1067429833311f2511e53d0a21d831755885183330a7d5d0a21d831752847925899448f91350c5c2846f4796e4bd0d326d15e4b897117418de4ba5413661a7a14478a5a668fa7a6259926915b8970dec1528b316647b1caf0d641a4489a5d325d)
(k 0 0 0x0)))))
(br 133
(k 7 11 0xa586a5c2d5664b8b5528b53248314a974e89704ca4a6d4bc5d7a8f0a5399e22cca1c5d2f0f1075b89712e8f4341752eb34c89d2244cacd92af04ca2e4eb24ed57899495171929d12e92a2ebd12e4ae2aed47c4c828b34c8a1528c52cdda05098a9195c54a52cd6e2dc59a6445542598834eb24838a18a966ed5789eb24bd3b454899a1ed14ea94768a52f6065dacc2653a5e9252f66d24a9176c551f4f)
(br 151
(br 152
(k 6 10 0x117082c567a09d4295b59ae90d8b85493a45a0c908da87a5da2a512221b4121f5d4590d8b836a94428da97275a2c92a22beae455222ec4e88b36a3c36a5cc75289131d26ed)
(k 7 12 0x1332d51e63a945a98e1dac79caccc115e0c6af31d421da87192af598ed176c92f58b071764583b53264abc5e8a176a3cb62f4aca94a8a82c90632ed1e57bb4da13a56a64acaf4459514cb24578c92651eed48828483ac8ad379262cc8f76a64284debd05e9bd42a563c542d5822d56629448a42c90c95051e24cc94894190a6448bb62a14a971daaf15eb30ed43b160f27))
(br 160
(br 94
(k 5 8 0xa4a3e16e55a444ba664f15054d2e8b8f88b62c1c458ab4788fc9d2eb3)
(k 7 11 0x852bceb0d166204a12cd8286c144e90f8a90f5985d0eb0d2760ab70c58391f315822bc5ad3d6612f1f05d2de4e49d0facaccda41c1c51e41acc21e8f5ba5d3a45c95a3e9386a6424e8f91f4cc550723e8385d87ace7a18a47caf3aacd318680832e97d233121e47c8f98b274cc54439064ba063bc1d3ac9161989662443697b54d231f8a9310458c6af5098b27093a456e49c7e0eed))
(br 52
(br 169
(br 118
(k 5 9 0x22c5b88b4cabc44c9d31d4a5984e98ea51fab7988a18aa3c5ecda49d6a2da5bcc5fa97)
(k 7 11 0x22a6f12b45e1a8a9fa8f11798a6e1070d95a66bf10d59a2a1d556454b31fa975b8b725c45d337ea3c2d6a268a62bf52ca42e907378a15586f23e97106bf132688a9276668f52c142d53345e7a2d4970af98a2e1a16f2112e45cc53a23c5292f5b7eb240ab1cd4b172651e22490c5d2e14a6f2dc455428f24e89a5d16bd))
(br 178
(k 7 11 0x6f1a24ca668f26695afc5a916454fda78b559b24296664ce0eaba2a12e8f2624bafe56ed04852e9918e4bbb51e1e25095d3b52e8f20e6f45af499907455421332b132b313307688d1126ed98c142de622b7215e8a12744b906712b7212424e8e33152c5c2b420e9efd529662b62a2cc56a95a2056b450699a9468a2e99ade6329)
(k 7 11 0x4cc5f256bf25699a3c4b84ba3d0f45af423caf43d165a87ea5da2c902ce2695a5d1e49d5e11e4bcad7eed17e4793a5e84ecc4a521ea29fa976485fa9463cc4a5a5ddb170a545927508c91339ea95a21928b3444e89731d4aed98c144cd4a454b321a2fdda7ea96a21dab31062a57e4ba95a2434fd0bf52d7452c5c4192e52a2c20d4a56b4431d064b8b75fbb66329)))
(br 169
(br 34
(k 7 10 0x8716e8326218a9111535a949992b8aa869e6f16e4a4ed14b3102fb262f454bc7c22eb75a52e19276a444cb45664a489274a7d6c9e9394cdda94ddd4a294c912948a4299142ed8a899a52a5122345173148badd3ac912225d6e25d4a24556ed98a3c489122744c53aa5419312631509d4189d4dd3d13b31368b799a951e10625a944c62e76add2ebf)
(k 7 12 0x59902b70ba5ac14869664358253e2a47ca78ba40abc2ea3ca79bc434b35789d47d660a99097579154788f22c975b84c48f44abc47a5d56ed23e5b97e1275aacd15479150de23dda45cc41d4a59b532b3579310db4522a68a2f21166fd25693ad52ec911608b36a43152cd1e06d47a65173b52ebd))
(k 7 12 0xc1166b71425a8ea22c5992ed15bc14938b325e5622e8e2626112e791c517498b51426d1e556ed1668389795a2a8b921344c10b350d5e47c9c599834f12b5792147d660a1c4b32a2a7c5486b06529920e1d5662149d988a7cc507036d45214cc5429e6d2d51e24e95a655eb3a386194b24388795084b9bcbf0a148516275662652e8fa38adc862ebd))))))))
(br 82
(br 142
(br 96
(k 7 11 0xd66f2d4a703a9be3e950de2fd4ee917e8b8bf9991717ea71322fd4e1d4de958f8a77485fa9d427322e1d53d1350f538751849917e818bfa9a9c5f90f1750aac498af308a911f43a4d3225c87aaca8a7aa113d8fa669589b9bafd4e25cbf24d6a4e54516a309333d14e438875084ba9c5d94eaf38d462f0d17e17f33a890f4a81bd1a7314e8502f8d74f30a1d42c7)
(br 84
(k 7 10 0x21ee9254469074f14f4882550daed2d4f87a645f8a5c3d1e43d0d4088f11e71436a21c53548841abcbf2450f98c5c378a78ea830712693a30a3d6e13a8d21a4493a830c2ab578a59cc53cd653c891d6626f5fccc1c61ab5)
(k 7 12 0x86ad42fcab1569106b6390240d1eb544be426aa2a26222fd02e90a7a968b296974781ac8947a2c40a5c3992e91a989714e47a2e6e22c53d3745aec4491627a81538894c9cd8e4dc44ea73d0accbe960b2750d640cc689186a649c971866e9ea3c3082fa2d76c72a20f6999ec356aa1)))
(br 137
(br 71
(k 7 11 0x3b48b14b8b93a157174b916c9116a92d24451a3a4a1446165752b485357cad47488b29c9ea2aed1da42e5a9ead5423e47ca1e2448ba7a9c34a164693d7cc5c38ad5926d11645d4e768e942c38912b49ecae9faf95aabc5e9da1c46a4a84a8e2c99e826e7b76a7ab516a4b91563af54299)
(br 95
(k 7 13 0xb50bb25c9d53b244ad3d3092129cc738902f909ebe4c25a93d2b54ec109d45d9222e7b235824a48d0c13692254c754098e4eda577689172ba29e7a56a04c77cd0c649f22b48d2a4c93e62e76846d155314e8131c9d68cc4538578d10f6b54bd4d023b42dc5d562ac7c8e6a70f937a4d8ea1)
(br 87
(k 6 10 0x8914e716484ca5c8d60d143f54e768e94696a132893b49ead5428106f22e6129d4210e612256ac70990f6a7648749ed6a9d12a3b5313a5121bc993b542ab)
(k 7 10 0x4ea1c21d4221d1ac722e485164897a1a25092353538bb2167ca6e2d4509d2bba9a9d023a531285562842d54e8116a54aac235a222b3522b5326a8d509294d4a17cb1e9e6f0ee5a9a22f4d12049d458c13444ea349bbe437ca54e22c49cd4d11a2346528d12653d4e44a5215d50a2c93a3be58f0f))))
(br 147
(br 71
(k 6 10 0x11251ce297ad4d108d999fa12f53234b3688a73451764cc4459a2324d12a66615271344a15a8a59073325a9117b450e946844943433dad6220c2950b538b243b6a6a17eddc264ed48a4315)
(k 7 12 0x8720c691022dd3a8d28a29d1a29cf62042d6aaa2a76220f64e8e69ba9c408e641adca28ed142bd4093a97a98871329720e531f05096aa716a97408a716a974e85a93d572f0c17e82351238b2446b068a284b516a769a45a8ad3f4ed509ec308a7448a7829da3a652a2a350208d64952891115aba53a0b28928556af))
(br 152
(br 104
(k 7 12 0x5396f4f0a15392e11b455bc7c9ba52539295bc3c469da1b482cf68a234ed94afc2354e25c8d60848a528d20ea788d25e3f535b86d234ed5fa044465a0c26d21ea94692917e5bd4e7a2fdda8f11e45c4b8f655d1b29878a911e8514e4592ead3065e4a488a5ca922294b057f0d1524688d5fa74978399a4214de43cbd4245c29e9e6f23c42a732f15d30929428e70f4683691a6127446895214f6a724d7ec7)
(br 118
(k 3 5 0x22cb725cbf21aaf)
(br 139
(k 7 9 0x2ac3597630c34358c239976c71294690f4e89d0de7186aa43a6524442fa1f2956843e527b9e91186b042757e13b53434d22ba9cc365e23c9d0e3292530d46b24488af4793d1b5564b5522065d929aea048192eab2ba1bcbf5db1d5af9)
(br 83
(k 6 10 0x7106b428de558f21cd7e811563992e2ae069114244499afcaf13540a531f43cf618f5d97b0454e5a25e99d4c87ca67a4688d4e88b182508af389ec94a3487cbe1ac9)
(k 7 10 0xc71934756460ca44989a3a8a91d6222af0d94d94489522a5123ad4c5688963875578a9cb444bf552f916e57873638af8bfa9a2294a3443d8e5797e7b60886aca16e73a9afc46a1aaf5498421ec73e55a2a55e10e578af2b32f63a845d9362cd5ea915ec9ae822b2f0c28d37b1c21d02204a12458ef911a4e9faa911e4eb269e8b)))))
(k 7 10 0x8912ead25af90e2449114eba44ce22444917489d122fd2228d448750468f7773e4c28f1773e4c23e54e7338b248f84b91b175d8bb25c4b9ec5f895bf52e735390d21c43be4569ec1d90d31ce24aa34c2c1)))))
(br 87
(br 100
(br 152
(br 118
(k 5 6 0x21522c52c22ab39246a6892424889098d7e1b6c2a1)
(k 7 11 0x2849105f2e8ea9d25217d3a17e1a8d10d489531b415ceb0d50862d75454a443e865765683a668bc351a6f0a9314ba142811615091548a3cda103534a51a18a9108baecdaa1152455423889162a361a8b023ea694934ea4f4c52e88123cda0da23ceaa10ea91868811d44b8a9879ed3a2748f102c50974787b18d3b532ab29122444b24454238c351aa7))
(br 162
(k 7 12 0x2643acac5a92b4eba423cbb0f6754c8a745d1a23d6a7115311f0b9697d4e9fa22f210b23bc451a890b550488941444c257d4b43c9738a9d1a13d2e8da46a3c38c349088d30995320ba52d2725cda8f29693a066548acc3f512435323f50d0fd3aa5d22166890b34c9951ac11120973a86136a3d2223c40b151af9)
(k 7 10 0xfd48891b0ad4468657eca47e84891232bf65228556c11da1daa1558509a4910635098b594ec1c558ab4884bbb476aac286829d90c54a39479490b54cfd235821479aa742d5394866b5383825d1b2125a36aac4c91a48ca428e914ca744d64219522ed8a8fd4f44552146cd5f313)))
(br 76
(br 96
(k 6 11 0x9aab25152a514858db5932a3e12e891956618f5950cf45152a2563e25448943a2995661e263db5428d43444895868895982cde263d64434c737c5d431d)
(br 86
(k 6 7 0x4a43c55b4b96b2ee0e1dc7b10e2d48d3dc4567452524e8245daf18a8acbc44f5f2c75087721c7893a769ed6713)
(k 7 13 0xed23e40cf147c7423e89948e91e2a18987b45c8bc744ad1f51d17a292d45e3b6947a5c96c1c254894688f2863a28425c6147d165af90ea449160962b9c475478969844ba250e5151320678cd45168711075868da4ed6444e96ed3dacc4890b5592e59a1a44c48c2c8786548acd1a1668d2ac974e84be1b0712f52e1e9712e23c9d87ace3aa9)))
(br 91
(k 7 12 0xbe8d3c5071fa8e8de54c95d151d0de2fc5d1af90ed78a442528d262ed1e2f948ab49394524686749358391d1fc8e95a4758a817cad41f246c5ced98941454639f31d03f6a663d04de1f2c70b64e97e2e16336d4d1776cc58a4748ec1c40be56aa1141838a12547121a5055350c1c978e8569a5630ea25cba3e55a7127662a9)
(br 96
(k 6 8 0x86a3a812845fa3448942476661b42d64d50c769e6f0c57c8c54081be3a7ea84ea474bf10643d3c629dd1b1713623512b5)
(k 7 10 0xed3a47e91746be48e88b91798ba62245d1d3f492a2e8d7c889cc5da8911d4c66a8888ea6311308f914183a9f3114f7ca0f1d379072c68bcc5daa112a2060e2351d3b5127488d3f44451f1d24447847c74fd62a05f2b508e91a77b186920f1d4c53a55c4c62f0f1117ca0e236633323b0b1318793141e669d309312248ec2cdea9)))))
(br 77
(br 142
(k 7 11 0x839f2b72ac4795678856e2e95a852e2860e1e28f11e23e2278a642ad1e4ba445769e99a6e2dde2a17cad4315517c8af91e5f9ec2e97e53d1e8925d56a926a8890256c854b9330bb389234511f1268f99a7af11e25490b377c8c50bf4ea6ea183af48b90f4a93722e54c7c539530f868b5629421bc973a4a15e826a267f1d222e6f5086f62d3c3ba2f0f2568bafd56c1)
(br 152
(k 7 10 0xbebb0f12f942ad14253df262929444f920e18a5d3d8fd37d048693b175491121e18b0fa0a045fa3582ab1e2123293c5f2234a09daa13c4a29e2f96290d3c4235225f256789293c52a56929434f146a5da2b7)
(k 7 11 0x26711153411e25f0ad4c9035591115250d057a7f1e22f51e142bd9084a532ad2ac78af4fe2b4ab2dca0af523150bd8f8c528436a645a956bd3fb04264ed122122ed13a8b509e2bd8a8bd1113c57aa90ab888bd78b141fcbd45a860e22e812643faf45fa35821b45aa3422a7f5098aad27a9aa6e15b4f95aac92945958b511e50a228b9baf5f313)))
(br 72
(br 137
(br 85
(k 6 11 0x76a2f3122a2a4bd2b5f34f06f63c3c2b54e0ea7ca1eb35a947929da22460ba4609f2a998ea1126548b51e28abb4b6b3a79fc8b8c918f2507b238df1750afc444ed599f26497a45d528f)
(k 7 12 0x1e2ad1e2b518a5496a43c6521e3c4c737c545393d3fbe4c556863d2c0a932c76b225e6aa3c3d662d51e991661374c515629bc949f30f539152a4b50999e94f369fa25ddab347823e2ea11021faf939a9d7ec91f21426f8a822a6f50b1d261e2a15f878ab478a852e0b525aed3fbc56618af125c6493224aa1768a937c54545520ea92a7a6f50be51ebd))
(br 142
(br 94
(k 6 8 0x23cb316a23d5623d2e8931447a4e3993d2cde23c4c723caa1567f2fc45a3c8193d789bcd60de8f3c52ea1)
(k 7 10 0x12ea109d31d8a13a6391ec55989723cc5548c712f47d0eb3076ca4ca972d2175113b5667ca3d6a990b378853cfeb310e8f7c90f14f599fc4494f59a3c53cde8bafd520f909a7553ba437a841fcba8960aac31d4223ca17c91f22e93a3d2e04d4292b3141c93a5c8f931a7acd5218ea141c41acd8ab7))
(br 71
(k 6 9 0xa0a65110977eb24bd062c44ed5b92d64cc40ab9789d1b6a6a713a9912e53d56ed648c926450bb57b15)
(br 63
(k 6 10 0x15a62a2a60a648a876d4e0e235663c529419291668d5048fd4d2eb720e8a8a72dce641d022dd3ac916e16af159876bc52ebd0ed98864a9c928eab5598c929ca9bb542ab)
(k 7 11 0xab192a71925ea0e971563b52e264ed3254e3b4c98393c26427481a0b248d538ed4446497a76d4c5a97b414b83990707454a9a5d6f1f0f1598f12d49912fa5881afb254e2cc730b57697af116a814b864a9cad1da78a8507454b312956a0c9495fa08bda9a5d6e5f)))))
(br 142
(k 7 12 0x275d2ab0f95d96641a6414f7cb1d563f5073e445df2c75ba8411e6528a95156c5408933e449a25e220e59d3c4bc7c59bc44449311eb7308813c52a24d122058af94c8971f2628b325dda17c4b9fc3b4b68fbba641e263985f24badd42b523e4498a434c553863cbd1f598379270d126f131d4211aa111ac522e94cbd56c1)
(k 6 11 0x31d322ed922969932478aba7ebe56a8f02ce2250b14c10c750966ad1114d60e6095d1e2ad7cad53213abb11eb31f2b56480fef963a844dd35235f2c5324788613c5f2b5305574f)))))))))
(br 116
(br 135
(br 91
(br 142
(k 7 13 0x4fc504cd7594b3b14b33117314b94d9175fcc43ae7e12f3f4d875d2c489521e35b4ecfd7f2509d264b94089909b6692e8112e6291766a44ca2cc30a5e82244990ea23d32b912ebd78826e7e45d1e6d294b325cbd50cf4369f2529630a93eafc4892e1f46725d3a9b9f82a54b3314b3b45c7c2659a22d721228d285f20734554205fa767e63a3c8b78ae42449ea05364cb34da334b95988d2854b4f)
(br 152
(k 6 9 0x3245c94a3c592690334f29d888b964d046889b345e20b23e92a59b342cd9ad194a341225d1174b9b47d5c8b95488d045234fb410a64d89e63ccc94c5d9af9)
(br 117
(k 6 10 0x335f3454345067a172f913a5cd06872108db985296a6914af99eca4a6848ad652336224a51a2fc5fd6c336520935e93261285722744eb34a940d3e8325)
(k 7 11 0x4844ea1613a8b46ca432516528a5a2abc8fa2a506421665052ebd92859d050b948a7ca5f2b90f9034d167f118f8972cc2668af99688584dcfc59d3d1b1113f45d2e0bd3c91b4f59d064a0b1cfd2e529666914a59a342f6812469ef90f9294b3a7c2e52cd))))
(br 82
(k 7 13 0x29a97c54325aa7ccc44f5f22fcb56ac844ec444de222fc893464222ad598a523542fcd16ac85112ba346ab290ae917316ac545f92968c36a28d028a9d66c46662748bcf45393b3b90888b44c11f2b9988b51828d948b93048d27aa18ea6c8f857a1b2f8a84e9f246c442362e6ac566211731137117313b86f4497e512363aa922a90837c766e4a521266182518b91750c767b0b)
(br 100
(k 7 12 0xa6a9c1f54e8d31444d314b92912f3d456162631562ae42cd2e2d4b3468b33f98aeb12f4c5aa78a1a1175d22b3d4c409145b562a0899dc8445cbd3178d0cfe45490a533d859212a31525e90bc453e272908b22a609de770d11522a772fdaa5754f78cc51a25f151f28a9e3314b58aaf)
(br 94
(k 7 11 0x55985512849b83f92ea16abac2069a136975c8a909baca849e93a2ccc3416684bcd5aca844be6e5c83f952976ad44498b32fe8e234a926d2e26ca9315034175c947c94d3e5361414ba6d720aa40a9c599372cd1a205474da5dd7211439289726e8a47c9bcb426cc226c7b42c75a353b2566c4444de2126cd26e978591162850a82d504bdb4de40a2337172f154866837cfd2f4504ed063e204979ebc5371d)
(br 106
(k 7 11 0x2e48aabc1ed5f4705093a45a04990774cd455e7f05388b4bbad6a45497244a79bc5f93a13b318b839d3c3dafd8e1d699274ef4713a8157a342d4928819ea5d72454a784ba444ba04ef250993b88ba5cf940cf55f0b0ac94d48c95d645492a62204938ea5d721bc4e9ec469023e4eb37d3c4951d75943277518a9944ee3a3e51596878c54eb929151029d989dd5ea9)
(br 76
(k 7 10 0x94be4599f254abc4451a495524349d252971454da3d6a2049b3e58aeb1369089b8690b9495d2533d7cae425c9b5c82174f88c544990288be5561294b6231527af957b3427b0b578b325c9b5c8614544ba7453d2257acd521566f204599563e4b354c458b1d)
(k 7 12 0x16353e4acd1825c889b051a2e4468c140b3617291315781ed366294f8589b1674f46c942747515c7b5498a26c59d3d1b3166c444a43e93662cf5720faa911a88b16628994f2629b92da79f488ccc316631766be412eb9046902619fa66c14d93d4dcb909b40a6ec1858af0814e8ea4488930c943a8ba889027d26689a6e26ef930489a79bc92a63175486f11260a0423c9b548af28a7d44c458b1d)))))))
(br 95
(br 139
(br 142
(k 5 7 0x434afa6cb6a662acb8ac34b48aa44852e5053a4cd5227aa79874b48add35)
(k 7 11 0x15e99922a91333d9f2436829b08f25ea6a0881245f2b712e2a4b54d90d494c916e92a1b2d48b0c2de5213654922f992844529468ab295ab150919489196be59a29ca915e8d26c234d592a522ae5a9161d3c294da3e4d52959a3e5114a4d531d1a11ab70d246a94d54e8a92229da0855aa65a244ab2e4af8d546a94af96e9d09d3552946abd9331))
(br 129
(k 7 11 0x9899b2919a13b41988a0b357a334af6a88910298a5d872517230d9a2dcc929662f9094a5d864ad2952c344959a9889147d871514a26ef92959a4953314a2a5122a5454bcdd8608d55b349baa45ba7499a966311)
(br 138
(k 5 7 0x182a535454cb46abc47c8cd2e5ab251aa64864b55e31f)
(br 136
(k 7 12 0x11aaf6497a0f14db0d6a12246aaca16689fb0d527b0c9578a98e8b51e25656d4c51d9baa586891424e863a34b7a589d2859a54d0d54bac4c50da588d33446aa66ea51314e89712ebd2d47599aa11d6998fea927e1364b8febd75a7682276a514e334975293354552c39b91d335e31f)
(k 6 9 0x529d72118252a762ddd72913629552152eb2956f1d16a3ad1d5488ea5d6e25daa12ec364854cdd4b1f1aa5282d56ea5a2857d34c116aa59da3a274504fa5056a3faddd72b)))))
(br 120
(br 138
(br 97
(k 7 13 0x245526f1362dd225483ba4464973214bcfc62853c9d922aca7235822acab83e8ca2e8ea9720cabbdcfd527f129a18992467623aa93141fd52d507753d1ac989834b1448932549fc64c864eaf18212277225926283051a629dd56314c11314683b9d522c95384b8de910c69f94dbd94d459fd532f)
(k 7 10 0x46cd4b9095c2e9f1d23b130af26d1a037a369e9154972b709b5d8910a79a91d37a855e08b3fabd52d5097a75722455e2bc52e4e25b4f89a454ec923a4d8fa4b535256a7c7522226910aa19522af648ab0a926e26bb0658e8a3c951a1c53a1fc390fe6f3eabdaa12faccf449eb25bc757299))
(br 136
(br 68
(k 6 8 0x11d92cfe26ab1662ccab21646a9ca6ad62623489d3489cb55ec916a2d4a9378b50fa8eaa4fe24293d0c1568da6c4d5ec3)
(br 89
(k 6 11 0x13f0a1a64b54964e1de269124e92b34549321567f488bd23433522549fd2ec32864b6262644c91ac393abc4952d11b27475223255e6682a4ab3fa345aa64578ab3fa45874f)
(k 7 9 0x2845d96e9d040b156e2dc6f5e9869b12254a7e2a4910b5898ab669873fb095f0c35a97a3351d2c71355cfd367b26e9392744c3eb0e7e4fe3e2a489986b519a61af4ca44c55b343f952c328ea1abcee44d1f17b2716e5e8bd44d6a2a46161cfd3697)))
(br 134
(k 7 10 0x3458625cb35c8ab2dc5b8fe9766a6430e164cc4ba644bb0c9b5c88d30d8203a9fd873f4cd520ea2449d2659a54cfc5153f4bc7d6f1d0fa9d89dc2c4bc7c85cad720fe99244b51f48d618d129a8d27e95c2e26c9)
(br 137
(k 7 11 0x9d234d52f42258625c9d226d74d13f5495e2a4668971fd86bd08d2454e1228d57956c9a6cb415298d1c2bcab4e89127e7f54d35ab2508d648ab4e88d1367b0929a51a895a864abe622ba68a6446b256633457840abeba8d60ca45e98253d3f27630c30d25559fe7f5f4d9371662ad834f1594c8ab25d873f858ac902498de91166187599f9fd531d)
(br 133
(k 7 11 0xb330425c5992e919ead43256611ac960abc2cd92224b35a84d94e7d23582c316e578ab60966cd0975b8975356a3256613bad966c929ad55781f52ebd0979eb25720ee972241aa6497a979f8b557cf5872102cc633fd7e4e306662cc55b069e1573312eafa641fd565ad5b4bb0e7e2ccd52f427ea92ccfec39b8ab1827d1664ba6453d826f29e6a8974cabe571d)
(k 5 7 0xcd2dd3519a57b5466cb45a9825799b2909d4da6a9499331))))))
(br 100
(br 134
(k 7 10 0x95c2c95adc99a5697a164ad6eaf013ebea7528af87785a9490c545092246b055f3b048a9c2448d30abc539667fa1891182559667f13b4c922af09194921a2a5e162bc8aa4485a2e8fa5d6ec31a23444bd7d1a27e972569ba3c95abe1713)
(br 138
(br 150
(k 6 9 0x36abc5b9424bd5eeb15e2bca76296e911d65792329018c8d1fd22c35382aa8446877538fe9157b54264a157922ab)
(k 7 10 0x156a51124a8af5297429d4a15e4bc5cc35c9b445d5e2bca594a345b82de42b916eeb242758b798abe2e15f3153a745c9862e4c32624bd31b4abcb61114c55e9d18657b54a8a62b9369134ac93cf44c56e9d0a7978b7a7898a7432b555e8d488c32dc4f56e4ca3c95a5e6193d8babdd74b))
(br 136
(br 87
(k 6 9 0x4a4968da2627757498cb4fb6114b4783ad1b4b9487d55d3c4a51a1b48da68971cc4ba3cab96a24908a392f4d939559492949e2625e3e266aec5ca0a9eae9f6629d)
(k 7 12 0x12eb5131a7adc4b51eb31763153a18a9d2352d5a84fd3abb29cab1f2b53e84792eb512d47accab48c4c558a6aaa8d4e8a598c8d42caaa6f2747a941fd665294f538734b8c529e7f55b0c2ccb794846ad4b74788f09723d6a8d1fc0fb4f98add3aeb))
(k 7 10 0x245aac33ad2d15e5ccc41aaaf2ddd629cab18aaf98c5c628af468a71f45396a60a366b1316e758579874515e9d95593cac52893a5c8f5c82acfe4bd7d864ed2757cf616186356bf4d08f2bc47cdc57d7e4e6313a27e9daac2c2049d4b91f538b547854d135515f4e94cc157a362721))))
(br 90
(br 136
(br 155
(k 5 8 0x9d08d2a5563e4fa25c96a650f13093a3d12435a2a506523e894b84b891549948188954aacfec3)
(k 7 10 0xbd4ea5c4b9564349d4cabc99a3e47c8f93bac4c88f985364954f55b0c1d6b71d661d0e52234a7adc2369eaf29ec3928ab0f62adf2618893451b2515e46ca62625ca797c4eabc7594a8f93d2c938225874f5598e132af30cc7a189f8fe46b0c4d8ea46bae1a1ec8d0af1fe1ac329e2be9657cc59faae272d))
(br 134
(k 6 10 0x4bb0ceb1d616eeba0a3444d66545d62164dae41d6b25bb0c4d94725ca90eab795bae82991860ff130a93fb0e7e2452e09768a344b52e9b11f3791ea975b54958a722697688a196e68ca696a5)
(k 7 10 0x14d4d52918741172f909161a4e14b92a5b4f11a5b86296f4b9289b2de5aeb7cc5c53d379487c92e43ae42b3033f92ec30b9172b3938f9a2d064a2e4c3097478af4e9732790c2c95a962643051b4b948f92344e912d50af6aa845e91b513464a11af90bd449a33590894a341952e94a6426cc390af4689221fe7e75b565b13)))
(br 85
(br 150
(k 7 11 0x152284978a9a7a462a2a6231d1033f9115e98a4dc4be2a27f37889fd52c311d2628ed35524544c51b1162abc1225b8af958a9122b798be62e122972ce1a2a4991328ea8447a441fd524c8d55089b1327f2dd234f8a861cfc9fc94afa2e9fcc48b9f259d3c6183fbe69f3788b344d542242970c39f9fd7a111a8a6a2cebe7f66857a44598e67f54931204578fe15e8963c458b13)
(br 160
(k 7 12 0x815bb3412a46b356e334c762953317cc5c0fab928a1fe9ecd948b9334669fc5786697a9740d164a2f457cae420cd30cfeb304dcae7e9729e29f2b578408df2b9fb063b0b03fb0d5209326cb790a5d722d22a4813fa5cb3668409524fd371d235830d1314d83faa58622e99b155e24b0b4dc92a63170549dc9b98ccd9b11)
(k 7 11 0x334fe475530d13311a628f93fd3d9a03ba648d66898a3b3f549fd871108f548224de47c758a0cd7ca649882ec75820cd9ab1c889dd2b7c9f42445ea24a95986096e7ec33fc4c53e4a24a872223e4ff4f668305119fa1c23c6f5289f9fc509bd834f8e91d0fef9264a78984b89fc75824fc94c0d226f17a122b3669254755208d2263b3f609fd870b)))
(br 80
(k 7 11 0x3acb32bc4798e43444b1d5ecd2dc7591d222cd47888bac75c4d8ebd1031d7135e8564de40a26eb3e41c851cfecd226a7a34df1557b5431c8f6688f1bd721d64bae5aa0cd92a3b0b09f9d67f1be3a7cc4c4fcfe25cb366c457a25c8fa9c3054e6f21a8e90b5ea3d4b37)
(k 7 11 0x10d204fe9126451532af0e2409174f52b4c8c345d22b7036a058611a995988d10d66986995bb442b30d45d861030eba8c550d38a655ed511143481b55860f9474ca299a2b71113290286b0c34586d548aa430e062043f937218993f07f93d0c3fc4c61cde22bd))))))))
(br 134
(br 100
(br 137
(br 95
(k 6 9 0x12e57b0c5292ed126260bb51709188897988769cc60a5e435f08d88850ce62e25c9161850a5da2fd0fd2462e0f6976887712a489ec87a5d86a9)
(br 104
(k 5 7 0xb326230c78a44a58f93187a9c4e63e9490f22298d7d1a2d50f54939485fa97)
(br 149
(k 6 10 0x1594852eed16a4852e0917696b59789fa4c4f1548ac8eda6bc53162a3c244de3c56a4a4c14c62eaf)
(k 7 13 0x4a454a534d252c121f3108f29ced78a622be5227e9712e4896a3192938a3c388fa769398babe1612e53c85fa284f110f57d4e8b8af76cc58b3d1e29c8b32d45791aed9090b949941db21153314b83aa5c98c5ced9f8a945517216ed47846a9e1e25a11b5f98ceca5a8e4c521afb0c4c52946bb498c5d5e77))))
(br 97
(br 152
(k 7 10 0x21e9d21e910814e91743d22c514b87aa45794e12aa73f88aa748ba2a915b88a85153a745794e9162cf457891538a72beaf4685794e8d254fe15f5391557a458a252af117579174565e9125e1d67e7f549dc5384b922a746853a456e14f0f0ff2f54b444a93a2bea74684a8fa40c36cfcfe0fb3f4ba756e0599987f5361ea1ca44ac5552bf)
(br 172
(k 7 9 0x25c8aa44489fc244f18aaa42462ac534456e8278891629a32d0fd4b9152a5430651de7f0b06587bf52242c25d22b712f4887d3faa5a32907d4b96615e3fa643ea4424616a53b850d3ab75f8910fe992943fa75a321)
(br 162
(k 6 10 0x184c588cb425e5a97a229cc5c57cfdada761666140d39328c19e8912945b9fa975f8a52447ea74afa867ea5da31f10b9e9430294c2979fc2cee12e4ecfd7e1668d2dda321)
(k 7 10 0x2dd7e9d10e538915791f0d18fd35527b0fd1dcd19091f1fb21a687f11f54b4447d52bf9fa5c0fe534b8949fd522a41dd527f5787d2969153b0425582788959089d5c91f29c6525e7723ebf48c54859fa60a421232944457c84ee43d21122a7688912a57ea5))))
(br 92
(k 7 11 0x1e25f8b768c7c4e92e57857c2cc5788af09d3689d4b95eb7166c5a0cac4e895d04b585c8468915578ed27e1be42b522a83abe1612f2112ed17e88aabd8a123070917693245c54a0a5613341909414ad213493f3b616975bcec4b95e294ee0913e8ed36a5c244eaaf10f8b93f0faaf958879f60e11eed0519c9f57e9d5b88b11e22d5f2b10e2849157c5d8b31)
(br 87
(br 152
(br 98
(k 5 10 0x4cc912668d11e4f4318aa36cad421d495975528b25e87a5652d0f83a9ced0bb3688d244bf17)
(br 84
(k 6 8 0x8d12e7514b3305d3f8959c4ea8b0373b88f234a15fc5c1bce24e87b3a86f1e2958249ed7e18e0e5946a9c22e754890799897d84c1878b3304fe7d)
(k 7 13 0x4bd174cced1da8bdccbf14e3e9224e5154ac31a06bf5082490278a9ced1da8bdcc94acab99f4458de53965508fb2b06f398f645ced3186f0f6a73b4b23b4fabf4681bcea53cac11a47a9d4a489740de99a2e754894a4138d0c3a87f3e91a20e7d4e86d1f53308f3a977173b542b7)))
(br 157
(k 7 13 0x8d10f3291aa90ed20a749111f4b5213f49e1db213b85a934a0bf6564ac46c845a9c69a97095ae271948bf88a42a52ba3c4a1245da28499142549a48592e91a0c54488915a8992d485a9d4a2832b1dc50861999dabf468a718453a64418e621f29319fcfac114e9990fa09334b447e824b6227d5b92b2232d85887a748d1e2a0a458b07)
(k 6 8 0x1118bcb43da823f44ba357e54e7b1f13952cccb9a16176ed182f1a18b362cbc27460c2cfd3168242c8d1d459b15e32b)))
(k 6 9 0x1321f4715a9a29716a252fd2bf0b60888a350b68a9c4454e68952bf06a9dd4e4cca74acd109d68a668bafc5f94e4ed7d1a45c1f57f333455331)))))
(br 120
(br 76
(br 142
(k 7 11 0x9b2ecb72b249836a4d36b52e4a916e2575924d6a5c8b7126b50933b4ee24e565bae67e01d4fe7761cfd52972b24982fcfc87a3eb75c93f21f374ad52b3026e7226ec24fea2ed3e89fa570b27e4fd0e9b49952c1)
(br 137
(k 6 9 0x4952115210e652b29b5a9214955b3f0a2c7d5ab3304304fe2e49db05362874507d95d451a16b510ad9f9834516612f5f9fc8616ed)
(br 102
(k 6 10 0xb70fe8591f07507538cee3ed15ba5c95b0416f4516f418f94315f0b95c14159569ee7e1ec579599fc2e0e16f3f41e4a2bcad12e83ade3f11)
(k 7 11 0x1f4b50de87c1cc12ec76859a3d6a4acbb60d142be564d96e26c2be570b2de0a47c47c2d2f7684384ae833f4b9072ed5f0b27e2ed5e9b12547e7e47e0e23f418aade76b905d5493f5ba8a2dd722dda22de0a2bd3f8887f27ead3445c93f5689d68c845c83ec555268cbeb2c3))))
(br 97
(k 7 10 0x3151a60868a74c19c9641568d2669b6096a44488d652226cbf4e9a44e85f4d89717e43d6e9d82897a5c26d0e5b97e9d12e9789737a45dab906f1fcee68a0a2969fc4d2d8890f21f3b08d60ccc5fcdc0754b9dc3da6cfe0ea975fcfc27497accbe3aa9)
(br 91
(k 7 12 0xd13b4349a3410b5455079da6220e98d0483c94ed2d4d222a8b49483cc552af1418f89d89d41d3ba0c9413a6d246771f76ae45063e2831f4cd2588b34274916688b0daed0da4ba6c488ed368ed4bafd724ed3f2cd531d)
(k 7 11 0xc11823c8b32d4d31309d5f95a5a86960a6c274b5244c14d92f20c8a9826f25697a5e16b91423b582102cd1dac19c8a123a7d2d44ce16cd314d2095c2cc1315db1310b88b34f24fc3aa6c15f2b4cd2f85c142bd8a12e47cae16ed5c887a670544c4b9661d4de17e752749730487accfa26c755ac7552ab))))
(br 104
(br 95
(k 7 10 0x1829b2e44b8975c8b92a59ab71314d8246624ba6d72d50975c9314a4b94e83fa34348ea4a4fd4451a9708d94a22eb54b0c40d3a3ad3b7696944ceb4ec24c739990751949212d4968933920ab920645d0699846b04b5a8ca536122c3097359a56e11ac113326763949a552a5)
(br 135
(k 7 11 0x12d2843496f2104ca5d86186b798c140fe37a35523342cd86a92e56e14759bac072a94b95953b0cb90ea27e3aa5d8627e8b8ea9766add334116a528a7618975c8758651d52ec311a5c8a725d8652cc552d50cd3ad3212e6f6188f528b911aeb3543acc12cd52538a3acc469aaa94bb0c25cd229d82a5a889fb0c1a54b3b14a4b8a946cc56f29)
(k 7 13 0xc354a341156e11f5b9fd867587f2dca988913334eb94a645683fb0d52d51865b952a50eb176cd4c959529aa1fc76bac5db344c55ad5272a59ba8444c1bd5294badaa4444bceb41ca54ab50949531f0972a6532f25e54cc54a04bade8b1f1832910b5296f2116f315c9411d5511832910b94a94b2a565063e4c49794add9a1fc529532f1522a4de5a4295325cc842dd33454bc7d8705)))
(br 96
(br 76
(k 7 13 0xa1629da0b5284feed9081373f8e9bc6187d2a63a7f1431f88821c6f859363fad653370fe4744d98aeb3788712eb930caf23457a6c4b9fcc55a81fcc59fc74c30959f4fecd2bd57410eb1fcafa8876cee56335458885dd148f8fe3194a5dd4452a8a75bb6422171d19485ae653050b9a088d4ba2a52432d845843fa6cfa5cd46530f)
(br 82
(k 7 11 0x3b48b91a2a63a235dabf17254c3c548c25398676c14539da126b55cc844da16266bf54c44979423b4769ed1d2a430a2e76a357e17e95a4c5797e6115f475364752f2be16a715e97b0c85a5e42e56ed82ce4309da61a5e14e57cac9b5a90b23b1f13316a71266ad3094eaf82822e8d3b8a74dd4461bf61e47499aa475bf48b9134eef2184a8bb51798a357f29)
(br 97
(k 6 10 0x12926ca9129669527f1227e8fe549374115e2a4fe8d0538a94b8651fca74dca50215a4b8ad3fca51b0f1da5c8578fe950c23fa6c3889b349729794ad44289b548549bc4c5525d4a8889db292a51b05)
(k 7 13 0x2e54b1730511a0d2a14d972bf07d98a0a04693662ce6d6690814d98ab9131998c5a0aa63a2a43ea043ea34548a926d731d17e87c4c3f832a047d5482be828185b365226c4ccfecd44c21c349529b8ea265047f66cfc4c51d4d8a5a9e26bf2662967d94abe22142bf474628fe5fc4c9ca52af15e5fa1662ae5daab))))
(br 92
(br 144
(k 7 10 0x4745ab0c4da644cd422b2fd5aa945085454abb5a8fd4bb54408c3528fd6aafc1ddaa1025292ec34d84eb0d6f0f13217624d2e991022bd32ab858813545096a994d89fa5c8120e25caf55a656f4115e4b8afc1c4cbac61a5c18586a54d861acc438de47a9441c9e41e821aa38ad457a6656978588512e75ca45f81c656994ba756f05)
(br 152
(br 130
(k 6 11 0x14aed04094b3312652902ed30d7eaf84bb0e1e9b10f6a81bd7ea599986a903797ea58e92b11e5f8df3343e8217f2b76845c3d86b7)
(k 7 11 0x4da947e88f4d9da24457abe9b3144789b41e7e4ad0757ade82ab1415b90726cc324c4da0e50ade3a4bd1d23b330b7569371715ac3528fd2825689783aa5ab0f1da16f3345c4eb0ced28834adc24c4d9bcb794a2ea5075a5d6eed3c8528752756f1d16eed355422acc3354a914d3a94d4089776ade82bf))
(k 7 10 0x5b9faa5186eb163478972ae1e29430dd6815f8bf17f5708f2bd572b5ad44478fd5452e3545bb0d7e544fd2dc79878993b4619aaeb0fda583792655b54eda8a5d6a9113b5f89121e2656b3b09354a162456f1d4b85496f1d5989b3b45faddd741)))
(br 136
(br 84
(k 7 11 0x1bc8f0c2af186fd19a619fca10996691f618a5999d70520e4d8978989486f23e66b775847a6d4a23e9716625d379f9fd86b512e52a628388ead4b79f89b4791330c619dc30c30cb27b9fa6c66937073f91707726e6252ccd0757aac8ea262a20fe9123e66eb5b94a0b3511134c697296189b44c99a944fe664fcfe2a27f2d52e4cd4ac39b899adcc3266a5266528399073361bad3abf)
(br 76
(br 90
(k 6 10 0x75adcc513f43a262dc9fa5d8650cb35788baddd6650b362a162cc9748913578af10e3fcfd864b51f75ab43f8bb3694a282612edd69b09fa4e3a57c9b04f9faddd707)
(k 7 11 0x2bcb71139f90b50d5e3fab42cd3f899d62ecaf20ec566856c4c6387b3f97662b366ea1226628b742c96a9462844cdf374b6160fa28cdc44cf685cb4ff3f11d3f842e7e7f2be5b0766aac4cd5e8f8eb41c3d9d72914a4cd4583c7d9b05))
(k 6 9 0x44ceb294cd05f9ed3625aa58596e4c457cec4856b3f09b52cdc4d9035bafcd3590695a93127612eb59fc742d67e99bad6e44caf33557492162667b52883aad8b39)))
(k 0 0 0x0)))))))
(br 146
(br 120
(br 136
(br 97
(k 7 14 0x264af2cc0fe46abc5797e7b44ad427eb38e84cd0f538fe5f87f449147ccdc3fa745787f87accfaa902dd67290fef9488598f67f49c7c88d59adcf22cd3f43caf0f94fcfa4fe867f4c88d10f579fd122245aa1e3e4b33f9f44487f59a4552ad0694887c9f491548559fc93a1e89abd12c5)
(k 7 11 0x132ad132b508f1fd56a9112628992355a314691ec3fa3552911125698a1a4a912e13aa983a667622448aa431a664eaf1320c52a67eab15a993d89118e53d662467eab0a29236956a651a2b4a90a9a6b15f31316e2853253c3f9373f09b49a65122cc274b3559f44eaa2a12662467e8954c74598629a52909b49cf6469e556204489a44695a795b87d0f6a12b532cd))
(br 137
(br 118
(k 7 11 0xaf1734d0af13abf6a9862fd5194a3a3345fb4440922ad186b9a6a6c59932559862cc59b0da24ed470fa5fb0d5a49c5695e4554d5a57f430bf2ad135f4fdaa7f1762655e2ac5a4f6af112b3668b36883fd253b4a55a8d29a1567f29c0de9144abd86c5)
(br 106
(k 7 10 0x5347ca9b6b115aed1c2b6522b69a2bd0fa38ad2ac48a9c989f2afafa341fd565a95ea6c9c8e9159486f2045fb445aa269a29b4920e9923aa6850afcab29e6289102f9afa6c8e88115a6fa690f1226f23c9da867f0fe4094d37abed61227f07b87abe8ea9)
(k 7 10 0xa91527b4c91528eb316a6695aab468a7a345bd67a1a042d4ada89534761ca44993215124d1a89126995a87530c9924d724fd531d0912655a2b51a1b461974930ab30cde49ad4a6a52ad4d93b23b3f52c3796a3f9574d51d5226ca7047cfd3140aad8af9)))
(br 135
(br 142
(k 6 9 0x19a6aa24668449fdaa992b62fe7e56d4d25f510e64d9873f4b94f24c61add66204d5296a69661fe7ec344aa4619324995225cb30e6274d23acfd6eb9)
(k 7 11 0x3eaa4cd09d1f55266ca42bcb933682b716e1a4894a45baa55e4a494add9a8d0b75c9295059a99026e92c52a4d10fa50cb368a66822648911259d3c628890b3689128d54cc66a102ad1662b662a90b3a78a9346633503fa34ad59ade52c30ad548a7131449327f08b569a229d128d07f448a6a24a3ab662a9618af15e8d0a1558a157cd59ad5))
(br 138
(k 7 10 0x1293548fbb4949da6a8a92861fd529915a5093254b5676af0914c89976851e9291152af6ac9c4c87f6a81fd12ad768225daad31418b4d48aa65ec311f5b84badd3a30c932ddf22441b491a0a6c369860d24e9b4c724e53e3e91a0adddab9)
(br 131
(k 7 12 0xc534457aa4262ab62857a747d5499a26c54abccd46cd41f552688b75c8af112508af3eb366a9913625e993155e234790f2244d2b71764bd5e2556e99668a3adc2743164e49e3e9fa456f414bd72ed0a9040d158aab2dd5e24ca93143098ab75cbe40fe93a495a548a6ab45095a54cc5360ed34a84f91359da4e990a3de551274fea95789a9daa10a1769e45d95a891565d93557a659ad5)
(k 7 11 0xd12e4cdb5d05293b535131468cd4c6522cc970b9adcc6822e5f2b716a488f95799ad51321f27d1f22fd12c32656a1764ba644ba841fd564d56a896a84ba6d722cc9f9021674f9a89fd9c44d3cdeab13657b544693f3789f9fd3ac3548a10ca5faa42a4bf8f82fcda759fae56f1d))))))
(br 104
(k 7 10 0x44488a6423d6e59bb4d5222768cd9b80feeb9bab5aaa10b96aad4669724a488952cd2e56e22294a9c76ae48188d8b9729d12927622a961907143136aafc13aeb56846bad665c9292e423652cd5b84ca629d132549724ed052914e5484cb346683fb35528d9489b0b3669fc4caa4335660b33fb35528d4ec45863acc32e5ab0f)
(br 124
(br 95
(br 92
(k 6 9 0x5d081262915583aa45866d0611263ad0522bd03aa458626ea0a457aa9117558895e91752d26fd0fa409520fa41d172e97b410fa41d17a5a4d22b7)
(k 7 12 0x31cab05b9f5569118623475adcfa16ea593c6aa8a9726f031295ba552211e9b3548192ec344ad4638ab908c39888d2dd0235498d2d3748ab4244eb9b8eb5b8568fb312443e95a814dd8626e7d3f44c67e4c6964c66e9155aa41d73722675b1d7a13754c74af27e122fd2a6971355840a6aaf0e63088da5c4daaa1))
(br 90
(br 165
(k 7 11 0x57b14912842dcc5759863155e08f5bbacc318aaf2d850bf45c96140942c543c5c489722dc50b155f0704b9566f2bc44a3d22314bd355431318a9b843c4c62b0d563ac5b89e9163862a1c3291262c4ceb478752245691250b155f11)
(k 7 11 0xfa628c5445d6315733f06145d0357d361f56e2e61615e812e4bb62d142063e98446a268a11181a2586445d72d0a19f89b2a62223c87216990a7c2cde42cfd40aad727589742c25cde2b2912044498b113fc0d8737))
(k 7 11 0x9bbacad07f61aa424552122eb4c55ad517a2dc97af5d615a8bbac42d02af6a837ae45cb548884b9bd7275af66ea10c54fe064ce0e8b87ea44c50fe88aa63a8982f522549bc9f859c2ca7abf039b9fd86314fd28b0b0bd5b89b0bd9fadd2e54d057216e3eae445c7d5c8fd548a2c5d02c514254cb55eab)))
(br 92
(br 144
(k 6 10 0x41e4f3d27411541d6f4155897040b0c4ed052e9b1d6b7878970c28ba744ea6c4db0d7ebd16a5593625e16d5)
(k 7 12 0x59a967ead4878fd5a852d52b526efd16e4fd522a6a2195fb0f4b9d6811866a96a9b8619aaa912e59a2b0b3f48eade1e9122a2cd155491545c8aafc52d668fc3d6e45617411562fc4cc50c3c9b8a187a6cc53f6b2ab17e8790f50ade3a107a0aac3f55661850a5c509070db03a0a756ebf76849a5c54aaca0922bf09b76a85ab31))
(br 136
(br 84
(br 85
(k 7 12 0x10f9bd04478693f896a6e7f0ca44a3d232722a5060e0bb414a662af1221f56b1311e5f9410a146a17373fa662344ea16235667d22a59a8459b161ecd14193a669f8730c52249d3babcb308f44ccd3f87887acc29e89488e64dcfe6f1d0c521e89578b1cdc2b73798cfc5992d4c5134f3f8b693a3e85d98a257ec3)
(k 7 10 0x87a645faf46696127e99bad6e3ad336183e8d28ebac4b84ba66c2cd12e448a382ecc67e7fb0b0e1e9d1863ac27696c35f88d13246bac8590b4c91acd03f9f53213a7d166ad348a7d248917e5697b44cc51ac387ca42ccb525e3a668910974dc7425d42cd5e84fd12599fc44966b50650de895a84fe3a8987a5c4b89d9894f5b5592cf1d08d288bb3144afd8737))
(br 80
(k 7 11 0x1d6794e98eb7093a44638f6eb18e3f93b53e16cd3c89ba6c26f2747a16913ac638919bc7512bd03ecfcfe5f91d63869234898b34fc8f93af5222255e23487a6e6907b3f87b4da167966aac5e90f8e887a6d9a3355605aa1ed31d09717a7f9fb366e2bceb1d71d1d642e2a2bc7f83b358e99)
(k 7 10 0xfe57a248f33439ab485a261fd8623c3fab430d0b96a827d6689fb1c9d22a1872d9f9fd8aab1d629d862528d3ac5395e3fb0d5a0fec36288aadc8aabc4a49d5b95e7d156c507f61a5a42cf2ad66c3c186759ac30e6f1f216b35687b2f43d97a8d13657c2c2352e5787b3f97ac308d47a1e5666f1d4491d16683a4447a6c2796e3fb0d8ab5)))
(k 0 0 0x0))))))
(br 137
(br 120
(br 118
(br 98
(k 4 4 0x89a4c9c3c91229ca6abd932d)
(br 152
(k 7 9 0x8f14ebf11e3546357c9c618a15584eb0da22bcab17ea16a89724cab156a160822d86792a329569fc378c12e57e558c12b4b92fd861426912329225aa9b156579a22ccaf648ab142af6a8af9567f143448faaf609694a55a8d)
(br 92
(k 4 6 0x25c48a3e172b293272a24ec4b95e47cf6171d)
(br 104
(k 5 7 0xa72cc2b67e17e9d2b69a42c7f59c844b8a76096729)
(k 7 11 0x59b34388b325aaf85b2493a3ac129a2fd4b1172794a3ab5059c753294894aad9a6a8711222ce430b648cd1665ab2692951599681fd9a48c2c6ad64b4c84448c14fd331d9e83e83faf4d534c5422ad5ac8d534c842d4bd93c4692a10890f25a8459e4893fd264e0859fe932b293278a84da169ea6417a46a5cf242cc323513499085fd0c8a92e15f434489330c8d60d24388d54d893aa27d3fd5652ad)))))
(br 104
(k 6 10 0x15a4c67aa6842c9b1427facab43faa65ad5053d351a24448acc1bd22a996b243f97e286ad30c54b252e2b45f8fea99885494ec360887a6421e8da2b256729)
(br 97
(br 98
(k 5 9 0xc915e244491a4a9156893fc440fe9b7ccc43f88988848a9c44abd932d)
(br 92
(k 5 7 0x12e8789b3785ea6d7f2113664cc48790e26d7e2a4df1d)
(br 86
(k 7 10 0x1fc57949117553fc444443fd64f2235124c89b089aaa7a7f7cc841fe7e2a4995662a16ba4b551144854c45672d0bfa1966354668fa81aa83f9bca38892a4ded523693290bf116bdc3d024a4204fe890459fcdea96a85f8dea926ca38ba22cde57d511175d409fdf331)
(k 6 8 0x97192af192a707f559ac2bc7f94a3a7c9f47c8af64acc4a4f9669822b31d0bf8791d574fef9548774f4bf648cd102c129a5368ea90af46b251331))))
(br 90
(k 7 10 0x4fd450c52b68a2b69b27172568c935426df2bdaa8f92e69a216c90a14c992d59ec841230b1a43d8d2859aa891f67a3542cd326acf43f9ab4956ca434849a8532216811369344823e7b5927aab10b9ea4d731d)
(br 76
(k 7 12 0x47c51df3154846aab288cb48a89ba9f0b8eae45e929252f93ea3a1823054e4bc7c474a8be572172972167cd1d668f0b3306522b5076aa3a1bc9b7cabc1bd5e0deaf2ad1222a7cabcc122a7caf542565290911f642a8be55a7fb581f4fe335aa15a3e9feb32d4a6ba43d274b45687d60838a16ad59ca4ac86b378a140c769f3d)
(br 83
(k 7 11 0x444fe7d216469317cab4969f2c51f21f23daa58a0c1a2a431147488a5690a3af93eaf44a4f92d6892164e53d4c5f2a12521fc9196a62a937863a844a4f956a4448aa5261f47ccf4a68a98e8569feb33140b543887d8587d1aa7ca173d4a89d15e4aa344f6527d9894d047d1657a368b1112a22caf46cb4a6cc44c69a88a458ac9)
(k 7 11 0x96c4411ab33e55a60ca44d9731d0fe1227f5591d11d3fbe5364451d3e51ebd057a86928e8ad94b54a2a5296b242855e2bd522526f568b30ba2b4a937c5495a3af95e9152cc62abca964883a2a7c9fc1fdf2ad25ac523ab91152bd424b5314a55a2630f54b56ba8b)))))))
(br 100
(br 104
(k 6 10 0x2cc2353abf24e2cd1a13a8d4b85db5457d3a6ac7d0f53825d4a35542176d553a357f210a932854afce61874d14e46d143ad4546afd3b1123e9b9425f8c32cd4e204ac8fa2ee8a9d06990ae52efd)
(br 98
(k 7 10 0xab1535797275a842bca7408eb50bf461cc41454091a3ea9ea215f394d5422bcab30c878bba2a9e62f91073e90748830e7e8fa629d25a4eaad0e2629d2ad5e2e6652623e8d245cb32d4afa28b555a251f11)
(br 92
(k 6 9 0x1291db151222d46ac5cc3908c33b62b271da9485ea7b5f27aaf0bd8ba3e430b0a6a3d165783ad43558b98623caf06f8587d555f24f4d2971390f94bcfeaa12f7112ef99ec5c1dcbf4bb0e42fd)
(br 152
(k 7 10 0x153122d5444a28a987be42849d6a857a24a8afd1a24e54d4c4497e8d8882bca7a28af29ca96a9575f7cc5c57d0f5395213aa95f8a91dc38cf42454e5493abf3e8a71c4579aa2bd3a8d44b0c2255e09d5fa9cb312226ad550abcc6254912cca1388a72cc538d550afc44a8a94921244a16aabd1aed)
(br 80
(k 7 12 0x10b15634bf429caf47d177e83ebf66af915e2bcfa3f54e2ac25e729d8bc443054a47c4bafcfa5786515e608af55a244eaa2bf8bc844b55e1cc8f122ab1fad55384e4faf917b154b46a8d5458bf354fafda78fd2350b76d242be1645dfa1aa6315f0b1373d8d2a99aa4dd53354c62be16ed14a23caf859ab1790915063909377edac6ad3c4795e15ed57ec5df33d)
(k 7 10 0x910ab9fa5c39956484fa59abc1328f5288f59891514ed1213e8ca39b054e63091949f2710b51f31755917608af2ccab76bf423e423e4e21565a9bc3e6428f8589130442d4e5a885aad862d4ab16a59a344b91f0b76c8429e8a2428db68b5156c3a6c469295))))))
(br 135
(br 124
(br 152
(k 5 7 0x2b4a10ad468f250a942ad4a2349e93daea85aaa7152a597e0faa92e52e15a8127ea5aacf2c3)
(k 7 10 0x285166acec18a1fd5a991822b4c540b0e6e1263fab41267d3fa85ab3516a608bd3067a13237cdd3d508b5284a91562c2b528676fd5c86f143352a29ea058b1d1821957a4f5424d422515113559adad5a30c5aa6d73210c32d55526c4d87d3f8c3182a5aa8489fc48a3692ada880d2a938846d2522245561c481292913f8c360ab66b29))
(k 6 10 0x11d55b0c8e9aa25d86b923a30c5ac7552166c313261a346191a5ac75832916a4c8810feab112408ae976185a852a3a5ea5d869b5cc844e9aa061a9c5995a4ea5e6a990979a91aa50fe53b5642d1))
(br 95
(br 104
(k 6 8 0xb912d2529ca36421a48d061225027b88a9444448ca49d5389493b115484ec452152b0c0da3da6ca129642274a72844e93550cc5fad5)
(br 92
(k 6 9 0x14a4b926f93b48e9214c5867683b6a32909d12ebd61c84909865abe6aa9b1864a461cc5f2186912d63aa92722f4b512ec3908f911e24ea21271d50bb662fd)
(br 124
(k 7 12 0x2d4478fb3d286ad23a9aa8455cc41531d5083ecf48f93d4a5213eab42b4a946cc42ac633e92252a854e354ad5a8cd19a5a952952b456cc587370c32ad520c261b34bd2a4b54486698254c5c3054aa719a54b0cb54a8619fc970b21fcfa8d26a94902930fd2a5514862e2a5865a9110ff213ea255a4ac18ed53e86331d4aa7023d2ebd90ad41aafd9c8c79887325cbb90c5d4355)
(k 7 9 0x2629d14e478639b8a763a943f81fddb3166aac56463ce6aa4849bc7692bd1073ac9bab57a559290f6ad252204ab4493b3161aa45a95a11aad9488d1da53cdc29ced98a045388d47526c7063cc4fa56ca54a1db312b44a55a4a6aa4a4ed1e44a5da8d989f429d178e9178882ccc43f8e72176a8556c1))))
(br 150
(k 7 12 0x25e862ad6618e3faad8a4c4fd1867f18ab52ad521d6af08952d553112e988ed458ed9f845a7ebd3fcdc3acca53d3f4dd3622c991fc62bb5128f11219a7f5e8c54cb1c29ec78395f9888f1da7f9faad4311222529da08d378ff112958e2b5aa0fe90b556a1da991cc16699294ed8fca45a8a561a052ed1)
(br 90
(br 165
(k 6 11 0x895698a152b918228443b0692c58ebe4768ad7c82d8f6172569dab31f27d43abd8268ca42848f112c58e86898a871794e97c1ed124ca92af0ca44a3e4e3b4ad3465311)
(k 7 13 0x23f515698a132a11fab93163af90871fd822b4eda8ca48f9490c36288156c7ea21da8f29268a5c5da1c5d9522a58b1d9f88fa5c1da56a663e871323a9492654230d167f0a143a3e4f1120e7c8133114a63e87182689427f23e4e0358d28955902c1132a1344948fd8eae40fa0fa89aaaad5a3f572f94b8a11aab93457721))
(br 80
(k 7 11 0xb9355db310fd7687f60c744754e1fca5355a22ccbb11d3fb05db21056a5d074c44bcfcc73789f96666bb43351d6095a9923aaa9394860e3b67ebd3f82f5db3f4c51f1111d4e4fe0ad3791ea514f3795d4795d3faf51625cc70bd63a3c5697a7f4c93106f3e90e3f54b391825ec854ef9)
(k 7 13 0x48823afd4b8fd48bb66290ae409a9f4ad61c8462c741e66254652ed3fb045483fbb4c311a7d2a66219a7f10b378fe995689d1fcc708d3fb0430cfea962c442e5214c4cd0fa98a450b3f47eaa463b14de1325b4785e9528925290a62ad1024fe2298b14fef9))))))))
(br 131
(br 104
(k 7 11 0x2cca0a16b7132cd0b76682066278b3425c76d056eb98f878b347689798ae64f0504eb251a5b8828c2b75c882a645cb542de9a5cb242759282a964e4d48797e46a9450a1ed51765997211abf4eb25d72117e25cb72fc8da2897304b540864ad446afd3a2253163887ab4bf26a93a048797e11abf64a745f855531afcb51ac77584baec4b98e1ed7ea510263add9b11)
(br 92
(br 144
(k 7 11 0x4747c9aa8ead4829e3331428faa247edb4120a2068247c4c9aa4754a64ad49784cdad538fd052e26482a0499a82c957c9c1bde22be6625e9721c418f143abc20a7d4b9e26f5a864926a4a5d2f1266f0c93eabe830b1e25254582850c761e99827e97b6a7a7d13f8e84bc9e7a1b4bd12e7db6984b6a7682b7)
(br 142
(k 6 10 0xde82a644c9274117eed0c59b83eaa4b73145b98aa1878a92de0a4ad372a4c55abe416f05a7862aac9327eb7a08ab26e5bafddb31)
(k 7 11 0x879e2a0c7c53c5aabc99ce45b8b357d064e1a5272dc5bbe4a28bd3b6da5488724ced9390f4cd455bd04498de5299249dda2830f4cd455bcc63f0520a0c564c7c48c9e8219276cec31677411db2b21662cbc5449ed053276c9de2324d54142756e649ab412825064e54cf10f3052c3415bbb66315)))
(br 152
(br 100
(k 7 11 0x2a454a949e9566a9123c58aaf22247eae3e51148855d0f57bc45593731b535753b11a0854afc445054eadc5593a6aabe667d2422ad21456a69b94118a8d4bde26a8ab27443e2a90b554a18d2110f3d8731ec63a9a74628913e87543d3a46bc49588d274c643d27484fad557a9c4e9e23acaf15657bc415e6350b562aed)
(br 120
(k 6 10 0x4d42569b608879f55266c1490be4468cd2a60a18a5689166c7df2b70795b85bab62aed22a5083b55ea13484d95140ab49aa85f22ad33136a73b51226c5391537abd52d5)
(br 124
(k 6 10 0x668953168a81142c714e5fa8a16e56a2c2a55e5bccc43cbf9ba9d0226653a34b763a943e8b726d4e2227d6693312287a227d5490f62aac2a60a5f899ab4a19082b48946a949aabc09aad57aa61ed5)
(k 7 10 0x5fcdc9d0ed488bf1da7f1da796695eab26a6296ec726e1335f91d87add3a2a623522879f53355aa42b60a6385fcdc3094e76c1488a3a76a1e82a0417e9346b1d4a14a46c751120a88ccc52a2282a3aa723a46911474fa2a58b410fe415418a9378ebb556c1))))
(br 98
(k 7 12 0x1426f3b5418eaac3acaba0b244c92726e63c7463b354225a5849b27e878ea656a099aa4638fe9996b340fe999f84e4fe60a1e6f1d1824c952284a92659a2835557c9d562bd931119a1027f102609bc3f98ea115e539420fe9929d570f087a589fa1e6eb58ebe42f911152bd3f85b91153b25224e4f9044bb4b593aac4b52293b255e3b4f912255c459af1)
(br 80
(br 142
(k 6 10 0x31c29672ab26a5bbe45a9824457a3042be569bdac6099a1bc66bb66f3f5582f4ab37926c10bd9da7e2f66f1116ab7639ab49)
(br 147
(k 7 10 0x1d63ac918ab241327f2bd562bc57a827d29d492662be833d64c842744e97c5e9da348ab3e9fc3253a1fced55abeaa19a3b55eaba4c447696a14955bb4ac96ad52b2bd3f8accf46a85ba227f5ed252213d525da971324d60a524ab76949889fd9a2dcd52646aad41a463a4bb55ef1)
(k 6 11 0xf7518fa5af118e4b5aaf91921354c8eda4b55e31503ed563e96c4423f357c88108ad565ac788a941da9acb5e252622cd0bd294c7099a756ec990890a7496b1e22eb)))
(br 86
(k 7 11 0x2f5051bc5ea0aa72d4224b52ae4e54882a65370b34cb1c93aae931118e6a8d58f852b1e224b51166be47c9522771f5b90f2ed324851107f2bcfa5987d2ccf235499aa6ab591596a8890bd234fa539e6221e51576d264e1332d4459af1)
(k 7 10 0x475050eb5ea3b2110b3ae42c917a6491d5290f66be42cd92609215a83ea645987f3eb255e15e9966bc441532354cd7887894190c9c90bad922951d335f2474cd1aa2dd9af90939db1166bc427f1d49d562232778aa45ab041d4fa75b269295)))))))
(br 143
(br 120
(br 136
(k 6 9 0x3b4af16ecd060a6c9193a3a1dabd66a84454999d87b234af0ed2a6b3a2a464e66ab45b9925799ac5)
(br 138
(k 7 10 0xd515aed0ad4c8ad768995b8c93b44a98b4148c9c7c856a2d52284f92a5aa0b79dab5321fc76cc498b1592af11243c972dd322a6631d08f25c9b3787c91d34a2d6e13a8b6489da5e2de3b5109b2ddf2828b78ecf42de7a24d37414c84b9232713248a3aa0a6c8e85fa7491a0adddab9)
(br 130
(k 7 11 0xc12dc5e9da3e63a142c117656952d52de629b04f2cd8228a7f648c1354b74a8f95087d5155a2dc3eb2662af0894e96e4c45e9db49508b32dda23e493204991f2b756b3423c8725e7a26cde7688f2cc975e827a5e8ea82c10694dcc454936f9499693e42bc9d98c9d921219da8681d041ca3a1da45a76833113d34487d3e82b30a7a2e662668b9ebe56eb9)
(k 7 11 0x1921415ba444c97a64ace4e2cc4c95af966cb42dd5a3b46acf47696ead04b56e9748b464e15a992dd9b291da68a6a3465226c7cafca9344b9a08b72e420cbf3f922af64cc41128157c974c8a15ba621da4592e548975fadd731d16e16f3b9081928b7c83eb240c6c93eb5662af132cd9a81928b9dabc3456ecd9489a936991f2b70a95bcc4264b31319d8f94c69e8b5bae63b0f))))
(br 100
(br 92
(k 7 11 0x914badc4b9872108790f4ba06b798be49c86d09745af6a23b66290830cf945cee1e1dab73146286f2652b3d15e5bafe8315252484619da68cc64e48427479769a3311314852ec33e56f051453ae729484bb0e1e4ecf910329266224d19dc860afd)
(br 117
(k 6 9 0x54b544b8d55098a68bf4225862cda21527f25c9a98a8f13d57b55f30f28227aa16ac542b9869887d235a228454cc450cf687a82d14787d1765497f3108f5a95221d761ed414b87f5fb453b11)
(br 97
(k 7 13 0x7d22294994d512e415153f8c14564e415155b87ca0a7122a7f44cf41fca793952204454b69d5b8b329ca910225d3ab7b08454974eade7a02da5d3ab713aa95f8d5274205522dd3a530971fcb78789d82cf44b95212eb74eafcfa0971fd4e8114ad509746881a9cfe9d44cc488854be50206d27e7bb087f2bd13114eb1425d661fad51fa915394a4a44bb55524845287f25d53113f53ad1)
(br 87
(k 7 13 0x414f920a7f094d1502829f2fd13a415156a9054564ea113a40b144498a2fe061f450bb60aa28890fa76afc82a226290f44d144f4da3a9da244a93e98a3151361478ed20a879f6524443a8f62fd173b4c76115f8b881bb4fe8911788b1487885829335155d53c892fe227d4e88a98c4551a6f22b173b4829f5ab31)
(k 5 8 0x6289d98c446ac54284713f5279e8bf2a45f8bf2a4fa9d07d8790f8ab56624ed050a94ec45a2a5)))))
(br 130
(br 92
(br 91
(k 7 10 0x1454bd0468a8230d4a21f413456729276a287d2f493a76822949717e9d61c84a2a661bcbf25da20e451769338e90f08381d5d3312e2fd3b45a085fa748b25d873112e50d334592622c98c3cfd48453d3145cccc2f9)
(k 7 10 0x12ef94a45b461d352f213b43065226693296621aa810976aa4c61a96432712ea088ea94a1b06522f541354528dec3908931338e986a5066ccd2661bb662264c32d458c9e45c3d3315a5ec85f29b05e927417c90f9489321e99a9662a912620421d86c1948d514a4ed2ec390849d2460ca4528c161cf5217c85492e9306f2fe6661a944b9262fc9761bb662fd))
(br 104
(k 7 12 0x12e8d3cd144bca56e2a5ab3116a304974c89bcc552304a911e9712e9994a943055a515665484a8c144932a72b4a50fea939852aa4294a937b045494a13345328b32a4ae97948a96ab0c264a515a52d14e626502264a514aa94782627f54a5cc121e3040ea32b0cfea94bacc478974ca9652cd)
(br 124
(k 7 12 0x2044f502d50713055a508aaab460cf502a51524855a528a9304a50a921c6f3494aad949aac327a1265bd25431d2a207f94d850260b341f437ab55215753d53295b8a11fa99aa48f0ad45a662fd4e815282ed02ad28426cde61aa5ab31)
(k 7 10 0x1ec5299b530e65153a94b0c9498615d9b49568578b31a5864a59aad0a9ccd4a4a49d61cc552294cd0f2669533150c442664ea293751622224a9152819889930c57936445861faa730d4a95040bb54a10e4f2cca961ab652c1))))
(br 135
(br 124
(br 92
(k 6 11 0x61932970a9448c54c87ea5d7a6f0a1a6ca93f52e4f5326aa049497e1554da7a614ba9411256aa4fd4b8b55fa4c8ea5253d664c516b7)
(k 7 11 0x27b1d3342659ab7142a508eb142bab5d62b59a3f53d31425cdeeb3357a2b4a72fc6097e1826f53a048f528a1952950972fd533108b2ccfead040a2d525994ec561cdc54866aa4a5448cd2a4183494c53b61bf52a2dc45dac48982cd1873109e0fec3295173b56ca425cbf5295e2bceb5089719a7f12e548cd3acfe4f56844a940c73557a846692ead0de6191256aa662d5))
(br 136
(k 7 13 0x5299aa119a19a9d61b444dd4233422d5a46b0da3490d15284eb45868926e2f4cd478759ec5bb0c4fce7495688ab0ccd6282752ec30ad4b93aeb12e4796ecd68a64266a59899a4ce3a1861064fcfe4bb0d9a52a3b6115e5288325c999e587314e84cc744cb34a513f2ccfe3452e1a29745b0e6ea90ae96361aa66226454b0d5a334a50654b8a746b0c25d8666adda329)
(k 7 11 0x3f46a89317ea52de3ab914f12ec37e852aa44fd2e59adc528936a86f0a922d4a59add86fd5cca426489408c39480de975ea6c12f6d22a8b9dadc14a5ea5d36505295bb0cd55cc846184bb0c2ccad9abad324a54a2e4a718652972976a8c3355fad1)))
(br 95
(k 7 11 0xd1242b90b95565296a3a24c90a5aafa9424552669415cade62f916e6898216eb98e9351224db54b90ad9a8d596b351d26a4dd4a30d2d09566973415bcc5f3030a5284a0b55f22f498bb48b986f91da498bd0daed5bd05731516e2a58608d1f54ac12662827d5b89d4dd86a998827586a93e4529873756875af5311d755099cc54b37508b73ac5bb344994e2a4f6a516e5293754898a9ca54eb0da311)
(k 7 11 0x23a6684b91e91474cd5e89b1da43ab4d152c4417a6abac6aab4296a66acc48ea6e053cdeaf8bbadaaa17c90368cb43ad1d7c828260c9d7212eb98eca48ebe60624e8ea842a586c53444c856a65228e8d1528c11223ea3aa915a62a1c9761cde22b5))))))
(k 6 10 0x2dc11a739da947e96eb905b94b4d47a7f273ac3257216ad511ec975c5c16a5bcfcc11e2b32964e324f10a6c9d1f055c856966f125e3fc159b0b))))))))
(br 99
(br 118
(br 92
(br 140
(br 95
(k 7 12 0x4c50647a7418469069a8a76714ea4c13a40d46128694343440cc66e48c974c62e58d4b4cceb83a7c4990e3f51e1e4a8a3c1ce3a9323a87089438be0da99a3c87a887b24c879d9866206b23ce5020da40ce5a245d234bc3592e47bac439264e439ccd1525f5147d3c4990e2f907a8cc44b88acbd0749cece2a5)
(br 151
(k 7 14 0x18a42d15424bb59845c251547d844792e2165daccc543d444e9764bb442be8610e572ee1a47bc4204913c478a2c859e24884bc2d03515a87920c4bbbc4b9c53a931311ad2e25c4192e8f4eaf424cf6081369130941d15418359ec8924e937892e0f33113a8f41d0575a7c1851624cf21c43591f515a9391399898447a04498d6d12a29d9c52ea5)
(br 130
(k 7 11 0x1312665054f4c44c94aeb9ca3c9f099a0c4b95f3b7d9395993398c1c4de122cc3d926979d825cc23ca5493a089729493409a2254348e224cf29d0f6a598bbc4f81c53eeb05d1c4814fbec8fa090713e97295a213e4e926831265b95a3bd4a4f9e66327)
(k 7 12 0x1151f7330a52869f7dc9c4dcfb9981ad229894afb93a1c7793e3be1a13e77899296b32715e2969f177d85bd3c78843bed0720d6eaf097528975bbbc8396e9f4a89353c52bbc3ae2e939274c50d83a7cf34b09ccc438bae2e14a4c5064bc5e1224c40a62a524623e2e9f7e893294f125e1612278c34c52cc568ad16c2d9c53e29475a7e1a629e60f3d))))
(br 120
(k 7 12 0x5653227d5a2dd2b274150904ac9d1d7dc2c13f9dab225d272b0872567f1d1268acbe1627d8a0958ecfd6f0d10b4b89124a93a556e12a6f21b2f2fd2624acd2465ba4f0522b0b0af3ea1b2f4c84ab1498a9f1516e62c94ac87920b0b3e8494713c9252e9f4c549c9d3f07)
(br 130
(k 7 10 0x1392dc2633377ca427298c1d3e978d14c49f7e83dca433667312633977c8c1264cd6f3183909504c112f5292b4b897a957f3177c5412e7dca58227d296887795d070714f926830ef4983dbbd2f529074f9e66327)
(k 7 12 0x9893f273f486bbc29541283278485998b09838994a4a0a5f0986ad424e0e1264fc1ce224d1514a49c246081ae5ec143931505270d779177eafc45d0d0caa0c75a222aef27c99a2a93adc2dca2870ef869e43ca1a2dc77a1e2b4b11507999c1d6ecd1154754a45d3ebf988ef3444fd0e2bc609234fa5c5c939de29eb728298bbd2b151de4fafe52fb))))
(br 104
(br 102
(k 7 10 0x2acb717e24e79558ab4e891aad3211ab324e3faac4c51a52afe5711256918b749c0d2bf90bbd4b050a55b96613a52ce49fa65570b01ae4e951f53e4e4ef5296625482a947891d7da656e0474fe9d13a5f8fe8d2cce44451a5ba161fc4b4d63ea7e4e7910b3b8fa3793e2727d3fa655707)
(br 117
(k 6 9 0x8b94e2ccbf4e95b190ad919a613ead297178c8a55fc4417721468ad295178c89f6984dd3946a32a55fc344aa5e27299a7698a544a93a1a435a9531569672f8c88d4644467229c99a766b8ca957f07)
(br 82
(br 130
(k 6 9 0x1291a6485de6908599c6434d195f84ce528ca350b7784cc85292431997cec4c8d33ee521de47a352f27e3327)
(br 95
(k 6 9 0x8eb4c469a625caaa5b2b77c444b5de0ce39ce4ef8ec1c4a49da3b392895d4ed1d11147442cecb33946c341ee729989cc5d074ccbe22e611a453c1ea212533103398e90d3ec0e3395392d49c1e7719)
(k 7 11 0x25507434938934b5de83a1a9711a83a1a4b52785849e4249d2a35c4496c2ddeab24211aaa91e870d6ef889170a2474d73f4be1ad314f8b91d1a70d23b0b4391d4a89fa3435c5c77a7693c2e42fb1074a86d11b3343a5e3ee4211e59a1c9ca563a1bca5a42ef1666992f2f9d89f564950972acd70713e11a55ccd0e3bc9f35bee4f19)))
(k 7 10 0x46aac1a52e4487da25569507da63394649190b9f92e592167da25569d21a7d8975b84fd765525d66990f14a4990494952b195596e52c83a5cf15985b90c6b1565bc644484fbed830b2627889f2552f8cc1e4e91))))
(br 96
(br 134
(k 7 11 0x4bcf2ef126438d68286b0d2249f57e8d1219f853c2d2914eb597890a5dde21c49a357f3b24697a72216651f532234484ca3ecf13ea667615a9f2948297e8d98abc2bc874c94a0feab2fc4cbc45594a5797e8d3e85a9568762c745686291b4b5a88d8284fa357eeb)
(k 7 11 0x555aabc9f93c840af93c85f678c2c78c1c17ea57d852afc798384f88bafd5efb17f0744cc4839297d849e42fb5781e48da4c4441cf224f5982cc48291509f93c15f7295285fc45d6ad1f623a6b1e60ec5))
(br 120
(br 102
(k 6 8 0x1e45796e9927e4498afb11215f274452a11a5ba544fa245b9120feaf2ecfa999285d92244a7c468953caad8b07)
(br 87
(k 7 10 0x233071274489583897a2497c1e320873292a9986ad4849318c885a0eb748885bec839f5121433fc350b2322aaacc55f7270a19ee1b2f27a8290b97c1d32ad2163ec98c664e9784c49dc650244a560ec5)
(k 7 10 0x47a6459a547da26324bd3f86ad40874c91997a7f0d5a856a16fb132316b30715927df64bc35af4b514e4fb160f1993a449e8b52b49f4397e938bd12eb51324890ead9787148c91ab4c504fab533370995a83da329956cbe1a24e9797e49cb74aad45f96e224816a93d4bd320794fa5f273e893cf48ccbd22ad12a27d122dc9f48b160f09)))
(br 132
(br 72
(k 7 10 0x4349e8858b3a0bbd5a282ad2dcef86aac11d4ba4eef9e824e0f276284383892b415b9de9786ad425d5a62a622b4979cc9786b4c409de41c9ea964e0d6a51328f4b97a0aa99628a091585a1c8b8c245d0b399174b93193cf445d2e93c848a8f225d7a2bc9752cbd5b19)
(k 7 14 0xcd25eb51116692f5ab1462c8c9098a242ad27a95222c55a8b50a525e5ead315a612b49c99c56aa3e966ad82bbc0fe5dad64212f2191c345690e82825d4a4e56a23c4b976b3a8cbc95a469391e59c14e2415430eb5a97a4f54a8f408eb4f45d81cd7a5acbe929a8b53566e12f179e93da1a3c9189797c34778971d625d0ebb97ace4319))
(k 7 11 0x2b4c5077a1e1a4fd193bd2a27e2cdde8762c7441490a4eef569053bc7791f27476324761aa521a21d124643fc1d2a0ae4a90d90c8c90a4eb524ad324f0556abc082c9d1f190e227f1d4ac356a24e95c1469c9450e470d24f1956bac2bca1aae4a07f83aad8acd))))))
(br 98
(br 76
(br 102
(k 7 11 0x4444ad0788adc22274c550707974be56f0f049e2a53d3f91d055a41d6e22ab774848e83154d484a3a8a8878ba1eb77cbec5057648c4593748cff355691541c455074591541cfead88a8448cada0891a0e7f1e54214187a1323455d243d2305f3d8ee17ce644cff3f10f13f85cb4e6143133fc1e2212940c3d1128240bec88c1c56c4df2ab)
(br 137
(k 7 13 0x16a8c8fb84859bec0df1953a34b574a448c96a2f4ad2ac2ed5ab58489d0b348a6a8d2f5d223a569451913e2b50e652ac48d4730a341750253d0e4695ab57cd4483a2a758870e63acf2bd848b93ac3ad7a7915a877ca8442c818e848a343f92f39c76324bc7f27c539723ec3e5207f5a93d50c748d14e1fd567d7cb043f8ad2844787cab51d4b69e257472b67eb5439472b4378fe47ad52311)
(br 116
(k 6 10 0x1671943c26ab32dd1b1516a2cd192467f46c442edf62ccbb8881fdf71529c24e1eb348c747c88ebee2a167414548abe448a82456c31d87ae44662eeb1a6444aa16a8923ab3455df09)
(br 132
(br 151
(k 7 11 0xe6ab20e759a687a3213d5460f0f23b19498d31231910e5ea86b20fa2acb52e97b51919541f3373990e244a1ac8a09e4bb918839d68a832c64b527a4443a866aad1422d4454e6aba084592707455a6ef)
(k 7 12 0xfb039d75174ac1fc7b569df27a0c1c49e82b322e92be426e7d8b38cc750d0b32ddf66996a50cf4aa49c9ba8450c644feb2fb56859ad4d312726715acbedde8723a88855d043ad078ea86ba0b39ea1b414442ce825a90750c75de95))
(k 7 11 0x246b55691b110b51427dbe495a6e40c444f85dc44f9a7a5f19091ad4d3acbbd0f1d12986847c5c4a8bb2ce5f078c82b4f22b65f170ad97c65f2eb1077c843d06b327c39a3e321831901cd8230cee830d27e204c19490743c818cc752a3ec23a618b9f6f913a1f2818ec642d65251d2f8cc350eb9)))))
(br 94
(br 116
(k 6 8 0xfb3ac7dae43ed123ecd23e9310fafb3c5729f10f3e4fa1e47da1e8d7a9d6a713144a1210f98a042630f39a25eaab)
(br 137
(k 7 11 0x7907d4f91155be42453eb909f1fd1213e49c9c5664b158c87f14f377c89f127274549bbac7da1e4d5111be6e738490f1bc9308a9ad169f1158ca3d72a11114792f4c51541c5cbe51607f25e6f48a2d5a1267d55884a32911223eae53e1e483a2a7c9f54ef1)
(k 7 11 0xb90fb34d2206983cdc448d3193ed43091565c8b93ad42f920e24632f120e788eb7c8910de23278a447349a861243cd323278a7c3e509928f98ca85732f024f2548a621270750c657246483ae5e2142eb7c8913c41ce6a1ce4aa10ad489390dead2b27cc95422841ed22ad78cf61279)))
(br 85
(br 96
(k 7 10 0x1426929e3e65f193a42f90b4f8359472fa356a10f8e9f2931393a63a43e5224c8a9fdf28d3ec4c22674c5cfb4488e9f2875091921a2d632870734483f8e7293e4fb130fb43e3a89ba51aaf04d5f2851f274a044ce22894f84291243d031d4448ba1e97be526f5)
(br 80
(k 7 11 0x8bc44978733c4fd9ea2af90d21851225f231fa898c8d34ccfb45df31d11a1fa8920e958e9e246492a2e8906995a3283a5451d0b959478bc4e222730b22697a2e877cabc48d0e254fd3491d13a870fd2b4d3138884dce649c4c7e84556a1df309216839078493927e898accce0e6942622cd)
(br 116
(k 7 11 0x1de1e1670f7aa268d0f544d1af9048c9387c741861e8d06146be66244d097892d2671d2628e96a8d0c222e872bcba45cb5424d29d88a243342668d5799af98b830a2eaf3d49fa2e2349d99b36221849d3e4474c278a242f9297cb34449f2f5879233e49c9e2890be2349d44d1e2681)
(k 7 10 0x8c91a21e7349cc49b94b8b9514fc5a91b3952e27112325790710f1723a8ca732f0f30f7a83e86b46843ad47d4987353d46263ed172630f223331393e9f68d66a041662f9f4f912587a263e60ecd4688d10b83a5417e5215a7d7cc4c4a4f987a223e62607d46be60ecd4088aa2285a1c7da2295049be67b090ba568fa3ecb54693f2bc46ad5098887d0731fd0288a34438fa937cc4d12f1))))
(br 91
(br 116
(k 7 9 0x19a8d4751110f46a3a11b15888692327dc743f9173bdf61b456e2a4387a3522af15e3e43e902fb3c572222f14889122e87b3448c648b893c55f61b51587bd51a9f1f65a9190e3150da244cd59c3c4c5232ce4e43e2a0bf2366c451a9d)
(k 7 14 0x12a8310793ad47911a07f1bdd69522e75a1e3a49c93a969c9238ca0e8aabc1fb27476468aa1e2221c950fd439a441d2b1184a8423a951e48e85194b361e107252b3a0a549d27df61194392b1d50ae4455f6839118ca122328aa0e9557972444fb4344fa230766bc42e483972cd4f821632b911eeb119759e4454a7a3b4b8b847666a5c5e3222f4f7da1d42f9))
(br 92
(k 7 10 0x30460bec28889989828c8a098491305f623283cc4c120e44d827550c748ba4e3a43f5831987907465420bb44e3b190a28cca5f6811291f5d20ba611fa818c91d065749f44ceba56d294ce965da05f619c92a9a5d226cd226929f5e20818c88b206266b11630a1d42f9)
(br 124
(k 7 11 0x78c4c102f189ab4272814688d5d84091b1356bd446845a84fb1167d8faf13d450c255a87112226897888122640bc55acd074a0c41ab48390644d5a8d6088b1e2ad11a7d0cd99a0d021d27d9178ca0c4bdea9285d206aa8cb4c9ca96669068d109978ad22c3f96e2666bc5124f50b0537d853978889034f8ba1d42af)
(br 96
(k 6 10 0x44c911f6f529e86a0e47489c454244489ca61e435137884cd068125e89a363211b291198e88394a55f611a40c3c4751a2332940bedd2af)
(br 116
(k 6 9 0x23487a047d11169919468fb2230f8aa441bc4fd157dcd51a4fd3188845e224fdf687ca419a78a0e1f5b40abc22489a05f6bb)
(k 7 10 0x6f24ed315e11a5754f8ac4e6a1ac6921c919074aabe3a41c698488ca0eaf21649d23131134490956a1c849234349bc1cd2cd88a84102af0bb83b366a24444a1266aec469194092521e4691343d02fb44abc44ccd40ab65210d217074aabc4255a41c49eda895792313102285765690983b3622f1)))))))))
(br 93
(br 92
(br 82
(br 95
(k 6 9 0x3ec4f927131313eca1838fb44c3c9425ac1ce335109899512862efd2624c63a9491d4be42ef10d3090d2856a1ed2f476120f68ed4490a62f90e6a18b89f21df719)
(br 80
(k 6 7 0x4cd510e49792f77c54931079f93d41c8ac665e465de971158988ac4e9e22b139e882d5d158386d23a45e7a811e6329f)
(k 7 10 0x3f50d41c98aa28a9322751d848710f94f9ae2f19212233094b90920e8c9e53e4bcde0ad3dc2422c93979bc9092f49e129777c147790b454de4656d08738c553efb13d8c92f474f925f2912f38c66c221d132132f25e4bcd64bd0f19a881ece285cfc13e0e86cbc3ee3a8593397bbe42b5)))
(br 76
(br 119
(k 6 9 0x23a8ca84a0a3242d074364225483c863ab5066cd61286a3253c9ac9e2a4dc45ccc8ac9e3afb1194252197a4e49c9da4f21599274860e24f212862b05)
(br 140
(k 5 7 0x20aa79bc8689325d662cc4ece30d37cbc12b433690d3ed3a9f03acc30d5a89526a873693a8f)
(k 7 10 0x247092128abec2b53d918b594c4c3ecb59493b4a65f0d2124f54f22b2f7493f45df63c466a860e22a91c248aa2efb2430727e979f65096b1338cd489a0e41d423a5075a90926b154748f02ea5d3a8ea7df627a83a7e0b27089a1a6f27a8f5a8a13450d13f078288ecfc8acbc8e8f997c4c97c1de21bc568be8712e4490243a7c68a3df70b)))
(k 7 12 0x891e49aafc21c7d225f64e6321f69785919285fa1f6f128478c2ceb1d09ac24e28c91929a8ebee1627b13464a11124dea294bedfa811554657e475f617e6d335e22fc4ccdafb4087ea04859d542f911385a32216971fb239b840c64499023ec2e0e12e7d28498875509a3230fa3a8d13a4f2932826897426731465292aa064f05)))
(br 104
(br 76
(k 7 10 0x1e24fd2f0d25f0529efb25e26afb9f84bd5a71236464fc37cbd6617c4be4642e7e6f12e83a469f1f678882d460e7f3ec4c7485091b238988ea860e28491a361a13b514a632eb07491f1128627f235bc352e4dc8ec1c85c343c9073fc45424bc89c2c50c1de203fcfcef9ac849fc3429e7f839df1d7d92744c93a5f232a25252111a4bd44fa0ff5150c1e0acd)
(br 106
(k 7 13 0x2d48590b7da329d09d4993e1fa952b446a750f130fa2fd4e2244490745d3f4bc40d85293ea5d6a25d5a22674ad43f53e49afc4fd277da32874ec241fb194e8875690d13e86a52a8c651a29c9304a4e30997a5c4661286a3d6aeb)
(k 7 11 0x3ec4161241529899f42fc8d448f64452e87246236324a5115fbac4464e4451a85b347ea320fd4650e817d87a93584a2271464fd5f88ea2435912cd46a74748813a63a49ce98287ea1674c743f64683c162623291c7511759073a41fe1223b0785a0485c4493a0f0513542d128d66a8425dea25d076683ec2446bd56a12ecd5687d3a542b7)))
(br 80
(br 102
(k 7 10 0x29e56a645450b4cc3414d7a455332508a9fd322168a9fd7a4553f0708d89911276a7cd60e8591127a9748c8909ad5cfe4d53f074c94f3ec1fe17075ebc43489ba472711289a0e7f4083fc8d412463be0b154c8939de8b5286909f8398c4953f0b1e22266e9181bd13379289bcd60e7f0fe8ea2a92bbd7b09222434155130929f1107f27d2f9a8fb938fb77c553225e4f64e0de77cdd121fe47094457ae9)
(br 82
(k 7 10 0x1be9e4fc4c1e53f0711593bbc53afc5fa5e8a8898ef97d244153e18cef97cc444e6e4fd277dcf57b091318b89f2173f2fc85cbe262dc89c2e0ef91de978d65f8bf498899bc77a5e394589ea0437a254e22a6f0de1bd163ca5d5a1126f0da4bd030513e3f4d2409126b1121f26f10937cbc9f9e9e57b19)
(k 7 12 0xfe85af45eba40fb413a56e11545941454fe995688288b7dc54416267dbe4378ef7d92f23a6f9ba243787949d0b20eb74f92327a35c1c9a9e282a47133f9de4bd2726e8911323749f57b091132a28ac14fe24241e0a7f5b86f07c9551d8ca3c424f923b191f2e947add6a212794852f13388c1c3f4de25f052a29ec8d3e3e49bc24ff13082cdcfe2a27f898849fe5e27b0593ba57aeb)))
(br 120
(br 102
(k 6 9 0x41d0b0b742d2a44a7ca78951f4719e9134489510b24b353ea7e0e9910225e163e4815b86f4bc21a89cfcdf0b06f9fadc1ed2f2823dcfe1a0df5189890c2d51839fd32ad)
(k 7 11 0x10b4644644be32654c91944ad48c8fa08d4488985a32995a825c893f87c9fd0b9f90d9785f2166f2527f3ea655a4555142d7b1308aba4fa1f4b708908f97c663a86a656a1d2991d27d5e89792a812164be32872f4b7097224fe1fe0e1bc899fc85a1e7e50d0d21c48cfe7d97a655b09))
(br 116
(k 7 10 0xeb4242132f8c93d93c1484bec233094b838c257e9d0fb2fd3a2133d212891de4556efb4cb348484b6a27f46626246899f43fa5e29c9993bae0a3344668e5b85b9df0966a74a727e9390944ca8c9cfa9f7daf4888d27c91313b096a838a3c88a2488a5c1ee7e445d69d5e9214a47cd44a8a7b0921aa08e211f2788bad32b5)
(br 124
(br 86
(k 7 10 0x10933446cc41a52ebd0717d8318f2a75fa94414468df190a78cafc5fbed4a812121c497bae324244f52ecd83842c8d464b2599bc1bc9748eaa7f898438ff3f07f9fc244fc8ad3cde48d2d27f213fb35f699)
(k 7 10 0x123464484d2fb29c7588cbacf544ad44b9f61b57e45c1865f19090cbe32b515598853a353d838b523a98c5e32bf2324093d466424d45ec644f94e8d98bed12a50cd7d87590eb5928b547445d1a4bd6aeb2963299))
(br 136
(k 6 11 0x7590e9084793cbd899138682797b1321d12232873ad2ab521acd2323ae0e25c8d8985948d48d3f37c4e8624a8c97c899bd661374bb347599b3f8684ed274ba95dead)
(k 7 12 0x24227e97c3682ad17a1e55a25e715290f1915a22a1f65e93ab5de24e59ab6330513a86877a257a13f4b9fc4bbbca09aa85a6616741b79de44c90a1e7e6f5684ba0e7d28271254890719aa0a25e82ad66bec2241767a951433ece643ab50225417d0ead0fb8e97a4d55a1f71d77a26424f494913227556a8eb1f6879aab445d6e919aa45c4acfd2f94c34e2b5))))))))
(br 133
(br 102
(br 104
(k 7 12 0x529053c60e414f15ca7c26478a7e0e52adc1bd4ab326e9787f242fb13a4cc34869094e4998e92b436226d9f84893b5901cd643ecd6a23a93a9911a1b47d0fa754c8814453b398381a526a10939d4fe9d07594a4444e528d59837cfc3b8df2f43d4aab)
(br 120
(k 7 12 0x4fcf90b99ca5217a55a045367e97a4e7b0913e2b4a15584b4b5ab321aaab44d6aa9ea847526a894cc1c5c8990af4ca844867e6a9f2ad3f89aabc4f566d544bec11155926a1348f25c8754bc1dd565b959568ab4987d2bcb92dceb3f2b24fe2215f113ac1d330d)
(br 92
(k 6 11 0x4b9262665209d2268650a66422f4f97a8285321f4a15ec8440ca64b0f15e4f84be8244e12974e90d4ad27050de2aa894b97a25d6efb)
(k 7 10 0x99c352515a2b42544b4fead9faae1a4fd372a22acbd9bc1c9350a642264a4dc952b5568287f27a9512e454fead13f57a25f629a7f4bc264fe4fcdc14b2baabbc4c94a264a52f67afb156455321130f1564fcdd7b2550c242bdf641482c4c4549fc853248890a5a9929512fb5682ce1e7d87d45cfb0fb3355a45eaf9))))
(br 92
(br 73
(br 105
(k 6 13 0xa5083c84d152cfc29424f213460e345ea2f64a4fb394286cbc8a9ea274a18cc3c0d152c34f59f82154a871ce5e14af54964e8f)
(br 135
(k 6 9 0x13d1419eca450ce627a999dc8449c93cf44c97b2f848990ee13cca508f2bd90c941e57a4f5f2f5266484a1cf45ecbec63c4a15049914a4ea3a5ec242e93a8ead67719)
(k 7 10 0x17a7902ce132f0d183c9cf3051399788f9390d1df1d2949d87397a4f05afad4344992d65e4751920b07afbc48e84c9cc52ce56a2131944c5296660c341a27352a2aef139b1a564567699c1e0a1059e90586a3a99789bc41e3a9ea1a485de21a2857b2f13d4be12ef8c897be49fa5e990899f53e2330997af5e227c43507a089ed8d1984cbc959412568ca53099dbbe0a97)))
(br 78
(br 82
(k 6 9 0x11ed32528ca5c23d098c84b90e47c65a60713da5c89a328f21d6b5121e7d88f69895a328f5a884c14b520efb1f684a2f194bc844e5274792f465a6d1)
(k 7 12 0x8c9f6a0a5c1f6979ac144f90e21c414e28f5a87723da656444e6a829c42ceaaa1b2f4fd0f410e243c698ee5dac905a387d10e9dbbcd30f6719ac852e991426989abed3e2850922ea1c852ebd1217d942035c367e8706b8aa3da63ed072ce0a11f412825e9333d1de872821e57a2147d1de874cc84a3a6e939324ae123ec152eb7))
(br 68
(k 7 12 0x34cf11e22d51e2d42ea5d673d0877d9e2232789746f4d52ead0b57793f43cef4bc743586b1e61e22b353e49abf412f294850244d217cd3418cca24e9b94c6b4bc75f612137be43ec743ecd5e29f0fb1219aa5d3ebd13e09f909e5f648519698870778aa7324e5b90a3d6aa5)
(k 7 12 0x414f12cd2a21d0550adc073a0a5278a551323a86883a04a106f83bc4fb05578f11a6509e2951427d8f978c4c308e70547a641dea10d1425df051a2d33ed0e0d395ad495a84425394bd6a425054750d69b451ea52729385364ef5879272728aa4e43d649f8bd93c4df641c41e7a869e60a41c379378ec4c8ec35e29f))))
(br 104
(br 82
(br 147
(k 6 9 0x227112d4ab13f370951ae930f1114391e21294cf494cbdea83b4c448ee4391e18c5b1ad3efb20e10e4f91e49cf54d84a5305)
(k 7 12 0x4441de87a147394c1434e1a77877a75f7210f63590f39a72414379a72f3bd262d53b190ef909198789ba1e7e4fc9490f8ca5494a665261f05ae826e8391e734ad7d3f9cc7434d3343e2225b6f94834e7e871a6954be72f50fb4169a25f19276ba1f73f2332f9c847cdd3f0895591e4654f0f0870de935a887d0d3f1133755bbce7090b64295d84836cb5199c8ab0ab44cb44855637bee7e465053ed3f13))
(br 122
(k 5 8 0x6083ac4c5f075979de879c846a244b512c110f44a0e9539897c1c3f93ab311144b064eab)
(br 132
(k 6 11 0x25e77aac2856e2746a913889b5573f14e0fb35c749fa1e9793f89b549fc4439850cdcfb438f189a049c8889b47d39bbd56890875090521c9155855a75aab3)
(br 137
(k 7 11 0x20e6f29c4e5293f9264386f4cacc969f61f4739b8414fa73839274e43e922f19790d0819cc7450c44244993f84c9f491081509cd132d26a86a42fb044cb5aa204892645092a48933598ebc67eab1224767e788559f60e11250aac55a45829f)
(k 6 10 0x41d2924a7d84ea64d583c84878fb9393f7889920e27cb77dc9c4367ef190877a7e93aacb74a9370b37dc9c5a86114273559a62b2ab788732ba9ccdc286b24cbc61b3f0895a839a733f55bbd0f1d)))))
(br 96
(br 122
(k 6 9 0x971f2fb0895393e112b53ec5aa27194baf45391921ea74b84665e87a9d6a25a8c89f9ca9df6a526e2948aa2ef99e88caf446515358f2f9232a59787f27d2d14e8bc647cbee26ab)
(br 137
(k 7 13 0x29c2bc7f446e69915e2dad414b3d4362e435329714e4356a8baac284ab21a50a64fe2853f37057ce5421fcaf5a8af53c1424d421f4938685590d43cbc439fc55abd6a264bd2bd4ef11424bd4e21c4894b2f2bd6a0a54f95ea18bc6444840a8eab3f8ab2955e16c40a442d92735a953efb)
(k 7 11 0x2f511040cf642fb05e92ab52867a12f2186a321e33f4650f1d0a79092d3ed2a4145393efb0f99ba0a25c87a9c9da4e9f7da867a252fb5690520a4a65ea71217da0b1d8686f45c87a5437a1e43e3aa112a879054f49ba7c4f5217dc3d2f9da9e32a50b53c4ab3bc2952afba48f12acef0894f9294c8a12554afb9e9112ac475294a8fa9920a3c5054ca9e1a11d7da2444aac2554e44a644a96a50a9632af)))
(br 120
(br 86
(k 7 11 0x5b9fc4f4fefb16a3e5f624f153e43eab25652b074c94e24ea2a6512af055c54f92b288a5c839377cdacfe1563e5327f5a8af27c6a9377c9fdf61aa7c8fb2f1f24cabd4f131154f64e21c2661e9fcf6520fe4fcdc2233f3f8995787d4449fa053f271aaac8acbe5032f89897b563309)
(k 7 11 0xb32bc20e9557c640feb329e260ff070979be26a757a842269220e811a4991131671d6a932a12528e8879271d4c913475aa899e90744c1a67f1d12b416264fe3a998690f1328ec2447a5f1320e23a8d44abe32b512249c8cc242127f24d2212f2f1267f12e9f3ec4d42bd))
(br 124
(br 122
(k 6 8 0x8f226a70fa52a269111340a224452d52a244f885538899fd223ec4452e9f14a8990288aad12ad2262965e8891312e4991952cbd22bd)
(k 7 11 0x2b49ec85071f65a92127d0f4bd4f191a65a883c14b524282bed5a2428ac648750846512b5a2abc2855a21e9fab6522769fab64215a8715a50889285a72f92c245594a3ed25123195e85ec656a4bc2331597a7eab08d8cabc83a32b527e20a932965e9baf54212e8acbc9fa320af90cfdf68922a82839c266e1333f7d9fd5b13))
(br 132
(br 80
(k 7 10 0x20a9ea32970898ea643f555449139ea32a510e89a0a1279a93e894089710e227274be0b1507da6e879aa25320e67da328752ab47da3226e9f4fe7a0e652c665e46493c944652652cbc29c9327d4a4dd0f3ec49c652f3d3c839a4c8c91949a9493a5e3f8fb158292f27efb0529271597c644fcfe0894c9cd1e4fcde26bd)
(br 72
(k 7 11 0x57c942ac3ee4e4b9e51244d4134c89aac7d9563989ed05114b9e5ea035a4d2e898caf46a852a24698ef7d8a52648987a5cf22f48abbc93a2afba08a515952a5c97c5632ad14a1debd4495a15a7ad344dcfba6a24535eaa524a7a95ab393889ab44be6e2261f250bd3ea2e7d85d254529ae1ea0cf44f54a1fc8925e6b5ebd452a3a5ec652eb5)
(k 7 10 0x57c948293b1909d3892a2431d07325e6a8e91d90cf512b50fa2d49744af42bc8ca0a3ca9d4a226ab15544ad49e889908891fe4efb9f8615987f1f51325243c7f9e93a790fe6a87f274fb0513a44a1d2e4447dd0450e5f190fe7795197c162aad)))
(k 7 11 0x22b0511a4090ed510e4f841cdeb54989986b87cf52f21f214154ea5043ce435c3e7a4dd3382c74599170a7aecbc8b8a797ce5215284fa949cabe0e24b2f8ac4c4495a0e30d0734555e93ab6424fc5aabc43d4ea54a841d3f96a32ad24e1666f8390d9fad6264745784367f1d49cad43d641499fc1e3a0f3415552593c84a68999f85acfe0e8c85e94ab59bc4d4311))))))))
(br 138
(br 96
(br 83
(k 7 10 0x3e44291144bd43a4ea7ca443a511226f948a7c8c8a13ed0d12a2ec655e1cc7f0c63f9f6269929e978f9879197aaf47c87ca866a2aca19390d24f791353e5221650a43533211f2f510a25cbf9484b9432f7c9c632a5)
(br 73
(k 6 9 0xa1464e914211aab74c740feab3e8ab2853313085224504fe7d55bd43a90d46532b90b907d89a866a20ea19387d41d0d4690714246d3c2853e8794f3794f4ed7f3326632a5)
(k 7 12 0x4747ac443a5331312da3afb57a34889de1318b8fa48df6af46aac1f6263ed192328d14246bbd5e5ca643bd428c89727cab899197aaf42324660b330a13a51a234893e55a8b0f99fa4efb578af23a7a9bc468749d5227abec2863a12794a6b1313589ba51a3a4f544df27d559190fb133d57a4741f557131125085d21cfa28489a351d4aabd327f)))
(br 92
(br 73
(br 76
(k 6 10 0x1193c44eb4c41ccd11397ba66a69a326f1195088ccbd2b6993a8f08cc9d3b9091989889c752a1f469a751d74838a5c38a859b0f10f4650510e66d052e11d879cd42474bd12790a75a6ef)
(k 7 10 0x16f0f34ca13c4698d31d2a11d2f18e9d43be822863a41c38c4cb70f189a0f2708f4ec653f0521e3341c6267d4fbe43e8f11e28cafd2225c308d6d30ea308e2bf4e83e4e3191decd0ef25cfa3a877a4b2f464e6bf50af48c91d779191c52e4644750f31047308de8bc84716984e9443e5a68c984829098c9c57e4352b3bc69c1c474f939afc434d238c6542a5))
(br 78
(br 91
(k 6 10 0x3bc77a1c82a7c9090e3a487369054651708e9a50b0f358fb23b0f5043093128c14fa3a4a54153f38a5c06b8e9d4694790543a844c92e4c5514854f4ed1628eaf4fd0e0f534921416332743d1ed3)
(k 7 11 0x7da333508cac2989c66b0503197d164f90e1c50520b19419211d2a0a0aa390544d199a9c52e14f97a4e46683053a43be664eceb21eb6a3c85a6991f65f90511ea12fce23ec9911e1ad066308331afe3225dde23c6b11f052fda6bd10e0d719414e21334f9c44253343bbc4490a27ce3195f83d8d69704cd4632414bf9893390a3c22e6b1f64225e8b9ad3398a1da6a5))
(k 6 10 0x78c749aa32f915a668fb46456a1c1f2517db36a24649aa3b0f34c9a99a8ebee4248d1d10721cfb3578a641bcef4b849cd61bd7f194faf48c86b12f35a3c876987134cef2127dc657ea5)))
(br 80
(br 102
(k 7 11 0x1327f0839fd332508924c719a92327455a4e4e06f4b91ebd2944bd7e9377841511559a45584ad334bddf0556a643be0a91af4ff090bf222ab468ef222475f67f13f3faad320bf919fc2fd270f08d3f89aa66875f87f55bedaae9)
(br 94
(k 7 10 0x91378e7192749a91a8ca9c2354e1f48d4649d20c148984894b078892f3ed137c8ef226f120e24ca597b4c9fa4e89bec939df058481268b9387d9c44ec96269120e27e4e22ca74265ea58c9ac778488913fbe41fcdf19898f907344c654a24af97588c8a51cdde22e979cda6891f44ee0e5067e1cc37a447d979fe12bf)
(br 106
(k 7 12 0x11d2bc0b33e95b5993c4c979d67d87d4f4398febf2b41acbf3e87f56cd626f90fe4984ecbcad7583e69e93a1cbf44c226989bd1aa714e5590e9d5787da673d23445ab44397e93037a148d35837a148d5fa9d4b190ab069c5d277da1e3a0fe890ff354643ecfeb389882cbdd628f19435052331349c1bd1aa7087a3a755ee9)
(k 6 9 0x21c2127f2269f34c148c8fe44d565bbe48c9137c8f9445128d0af9a877c44212fb464e7354390944c7c9d6416121f33589a1cfe990de1cc559bd7e24e4d6329f35891232464ef7d9cd0ea5))))
(br 76
(br 86
(br 83
(k 5 7 0x75a1252a54296322a3277dc143ece24bdf251de31314a444912964e758488fa46c3e2721)
(k 7 10 0xcda8bec354718cc247d8a58cc84579668390977c4451d11579133e8f9444d584bc444e46505f64bd138c8714bc95a5e99bbe0a3bc66c96229d0cd7d9053ee26252fb46483a324be1a21c38b35f7411277dc16120eb90a0b558886f34c50cb6489073e9f72720a4fd2f2d90d27efb43c2437a420f9a89bc974383ed0e552b29fa870912f3e6a27d2dc4de27f))
(k 7 11 0x3c4fb251f70d0875988691aa72755e4354b1912f4fe1227e7f8988ca0a78a4c4be3282bad6611b1941438b4cf10f12330f3784692c6f69a9c0e34769a755ee91091f64a29632bd156505f6829f288851e428913a3fbec3e8e24f48d9189387853c8ed851a7f7dadc5b8773faadd2cd))
(br 72
(k 7 10 0x29c928bf84c447aa26f90f93fadc558f95f84692f8cbe54ea5046c8c46c3cfb5b8969f67f21e8b8fa7da355607f55ba443d6ef57cb34505562b5f6141569fd7e2261fdf6ad7c9131215590f2778817e7f66aadd2d50b79287f2dc8d7a8fb08f97bd47dc4e3248cfb1debf06b23e5e25cab89897bd49d5fc6612464424f989ab5e2bd)
(k 7 13 0xa746abc11ad54eb347d9ea1863249455bd4235eb5110f4bdead30429c54b195e85f93e4455652d0d2d0b0d0d5138bec3edea242a8bee268d0fba88a590c655a1477d95ecd7489f1134253ef90f93e95e8d21243b55e289))))))
(br 83
(br 148
(br 82
(br 104
(k 7 9 0x6f13f1311346a3269c5c829194793f2721286927829058c89e95a8ec248ec35a72f11d4c626869130eb0d9791347439cce2ebf26227e4e4c51a34e1a354a5ac71d2629d88f93cbc9d88d4766295262bf23a59c4e330f)
(k 7 9 0x4d4879f72715a7a9374be1ad30fb56a1a436228ca644495a2244851aad899134d4d37a86110f56a44414792fd5a8104ca5d5a718cbe4938fa3e54310f4fc9d5a09f9e95b2713d2fd2a43d5afd7d8fd86887d8ca1a623ae1b37127bc9274bec6525339bab4869f643d2f0df052fe66579c632c1))
(br 106
(k 6 9 0x5abac74a122b50978a247c8ad436121bc464de3a5a6f9579d69912a2d5d6d122e4d4d11a6e9878d18684bad456bc61221ee911b130f189ab5f291)
(k 7 11 0x1e2f93eab45f8fb0858cafd22c103ea2612224817a8e92241ad1a4bd273facc7a846c4dd2f94882362684bc4849ea4244dcff1348be55a2549388e9cd12f512e1671d504f13a90f25cb346a45a21fc4dd198e9110bb1993a4582ab21244c97c252e123131f6a1a6b097c90f44cb3232eb6893d232953444ac3443e7a0c63fcf626869f58299)))
(br 158
(br 82
(br 124
(k 7 11 0x12125e60c3c4d61e8b897c3c4265f35899c49bbf44c62ed303c97e632767591d0221e4748890dbd122142cd31879f67934cbc9f6246babf087bee7675a5ce21824d102388da970d68521e998eb909854319)
(br 104
(k 7 11 0xd37ac3c69c350504b9c66a4164e24f2f475a709159978491763a11d39afcadac69dcbe1a0e299cbc2ce5e4fc9e0a4c49d93e4ed270831397d645643956cc2388bf40932d512e5990225d4b9884c9cc97adc761f19)
(k 7 10 0x1c4fd2732f2731d0971cd3241672bd12119d0a1852a1bc18ce6890c6484e618c7a815f837a141cc9a8135b54224d34650247642414e22b3190ba4b8f54664e8ead52249cd31059c8e31924e9f1398c9a62546b93c75430926a9390f7e89f0a18ea66422428ea0b279c86b11cfb10d9bc145f90f37c749ba1e102bf127359e53e97ab49b8309e4854f9378ea849a8935e935409c632c1)))
(br 94
(k 7 13 0x10f8eb044c61e4dd053c4fef90ab938839f3373f824c97a1e93a5dd28123249dd27ca643f9318ca244c65e534ab93889a5d318c8408df2f3f9f2a139c2449d172630f749273ecb512e13cf20fa989e45aba64f0f60bd482a127c87f45dd2eb)
(br 106
(k 6 11 0x2243c5323f542f91e243d0d749f291018c731bc9b074088cc3c2a6a14086f34d33077885a9edd222669a644c47d40a85f2af1262d450c65a27c9d2eb)
(k 7 12 0x913ac409f2ad0464e993c14bf75849d428cc7442be522c111989874b05ea2b41ccf6d1848849d244b44c11e2225193a5820e70968a063a1a2508569cd030982889a0489a44899eac17caac57a265f48ca4e698d32ec1d052b634cfb83cd61224a485f7090917d90f484f13ec4df22cda211d68878c74f93ec4c46493a33053286f1fc6350abd8299))))
(br 82
(br 140
(br 68
(k 4 6 0x15a5ea3b09242f908e9cd7ea1)
(br 78
(k 3 4 0x2649786bac97ed1)
(br 168
(k 6 8 0x609a35523c689423e4e27a9ac42a4f210716090d4c8b524e8d6891d235430509324482a3a85608912048527242a35a22048d13e37a1542bf)
(br 178
(k 7 10 0x2b51d18430d748ec9c509a26084fb04a13cd2c107b18e26b50835c3d0d608309ec7708d2acd3b19ac7168cbc97a721430d2b48d5791775a762f64f210ad254471c47da1a396087923437a15421cc4367685111869843d893398e5a2bf)
(k 6 10 0xd120af90d1828a3d76230d0fb34cbfac89f82a22ad0d182c7423622286b2156379435920f3513bb7be64213ed113ec123aa18282fa76d12b2c106b1bd0a39a857e4d)))))
(k 7 10 0x50c445694309344425114852f8685f94307242fb17ef59a888a12b543cfb212989a305939c421e88a25a23d47da0f2115b057ca3423b3923a56c9e1241c90bd5f222c5f20a2262286a128e99c9c8f54351d849ada2d3))
(br 117
(k 6 10 0x2b4d1083a12bd9b89b8de9935632a1111a590d12646c64bd74ad460a1a7484fd2c5084fb04a137c1d378cc142b532424f922ee96ab4c3049aa22d18c97abf)
(br 87
(k 4 6 0x1073e48cb0483a12748d3494e911a56c65f2d5)
(br 122
(k 6 11 0x156f9091225f2b50911119ca1274a04939d28d07374a2556d1040c657e444488f9429131923a88c9d56c123210319224938fb8c9e5821fc4093a43c7344c643056b2721e88a35d2bd)
(k 7 9 0x74a32c11824c4c187b4487a223551198919445824bc4fc851913f1183c9c354bd9c871788d52f497c1e4e344689324f8b56ac9c56856b45aaf1488892b48eb44416a244a644c8811a2895a8910de812a2992255ad5079286623faf4e709)))))))
(br 78
(br 148
(br 104
(br 85
(k 6 10 0x47489a4e91226978775f87b87a944b897c35139c91193bd4598993a45988a1ecd1f67a92f2a3378489aaa337466262273766889bed19939fc0d6a587a225a55584bbc49d22529ead3)
(k 7 11 0xcd2e425d9a1df0f0714bbec87b4d7225f1911b0f59a648784ba4eb584b54465de4652f43d1a4350f69846a3221e8f69c741a68f97886b4d0f335a91343c69c45190879ada68cc741ea9f23438c64ef10d4650ed3359114351949ccd7ea5))
(br 92
(br 82
(k 6 9 0x7796f3323a1a46b5b8fb1f71d265de1ece29708ebf6421054be668f25ce2b51f63f4ef8e89f3be66bf16a7d890c3c4851f054c90f263052630d9983dc8430cc63ad3)
(k 7 13 0x5f9d4127271277dcd4e23edfb05087d05194b90f34cea1e4971d44f92743e825182adc878fb4d60a0e3058c87d0adc1642ef1557d875a5e5d8690d24f0f74a2644e3243d354647dc9c93bbe0a714b87dc9d19087919478cc749ec57919139a893a3c97a39c56a1d30f1de97a4675c15a699))
(k 7 11 0x3bc610ad5593d3d56b270715a877a264a2d47107d1c52eb73be1a434fb2241fe2692a1b231de5ba4eb321a5b9de308e29756875a262ad9b0d2128995e4949fc359aad88a6489966071a39ecb303dd1ce30557888adc2471146923435175baac88afc25d6f0f668990e2598554d31144abc21a992dce217ea7d145797e6988bac88bd42be868c8f53ada65b8a5d0d192dc9e4651316f0f1eb1193a456ae9)))
(br 104
(k 7 10 0x34e223accd4c9096aab48e9d649e12b50fb242d34cae4698feae89fc450e355118491d44488b4c41e728d7a9111221ad317aa34446624be0e7f93911223070e987a0e4e4993a6228d66aac2885f0d6931598c9199796349e428f10d445a677a1d6a2244e51935b4d5613e49c25113bc48511474d6d3035c1d0d0b3119ca343b89f24ce2888d544485acc657ea5)
(br 116
(k 7 10 0x1d684a649192775c14536124fd5e7a88f11eb775c447791d415a647449dd7055bae43ed5e444475318787b88a35563ad6ecd08cbad095a887b3509558832327b103091d6206630557b542f892a630f1de5bc245fa463dc459a414ef2dd7217f1107f93c15d6bd)
(br 92
(k 7 10 0x9ac849ac64465215a8935fa942fc98c1c9097efb8caf448449cc64e2944f9274797ebd8cc1421c935a882a128ca4d7a08790ad44850ebf52bbc4151e41c83c164220f21116498fb47c6423c38a4e63055e8870e28f1164790d1df0543cc44986b4392f9c88f4be4f2152b4ca09f611ebd5091d0a5878529ad1f1921a83c85a620f4114a27e0f2113e50887d049f28cc60ab7)
(k 7 11 0x4697a9112341daaaf1aaeb1190bd8cc9d2257879464bd7599a494574a53ad0547c643ace2568ab66c3533111428c8bd7796e4148397aa19c8ab17a7914a3ed2307d49c1c7aa949eb524a8c9de82879121aac8d5a99043ab56e5ea864e15a7915aab05f91a0e126ef5ea859b09)))))
(br 82
(br 104
(k 6 10 0x414f544d7e7116a82c9c5fa224bcbf86a0a8d17e4365e4164f1927a8e8bf88a0a45c9d88f8ecbe1ad31a6236222668d24f2f4760aef)
(k 7 12 0x69bd430c648c9ea43612910719e9de86a32990d38685260b1d7784fa3afd288b53d45aa4682a1efd17e87a0aef133868978e9177ec647a8f99e887d25fa0ef7a97f3386853d1f198eb4cc221e7908cc35329703cc36664cb4c99afce2b910f2fd7250cfd8686b09f468de8797e9512f414bf999c632c1))
(br 90
(k 7 11 0x27e3448997860c34892e4e917319879095fa5c4944bd0f59c6460c363a25f25436122449511a890fe7d8985988d0fa817ccbdeaab0b35c88991975ba65a0b323e32b921e89a32958e875adc75c661a99)
(k 7 12 0x226749f50d21a1e477c14f13eacc4b8899f477a55564350544d66d11a20ef4b9f225cf987ba41f52ed14c8879e29559841ba4879e244df27d3440fb233e5d20fa9768a6459a5556cd24e465d689a1e226e93448681cd7e8d1fe267d55b0407d4bc761e3bc74a1a49e0a8ca0c2dd198790f07d9da4f0577a5c8eb4d32435133a4cd24e89a9e3f5130f26a7eafd1914f5b9fa9788c9e49793c153eb9))))))))))
(br 119
(br 93
(br 92
(br 100
(br 144
(k 7 10 0x1371314ecce4bc7c1a3318288c9ee13271263e8ee4ccd215f333dc1c4f42567b4d8489d9364bc7e1a1673d4360f4107782a0e4244bc1e9a41c5292e1dc973dc253a41c529dc52e129786cbc294ee83883a1a9ed05174252f0b)
(k 7 9 0x12f3f53312f0b0574a89895c7b8288f12eb597c9c2833d8692912ed12673182c7c5053186849d6a9725e85a96122fdfb1711e4b84bd2f5b41c124ea428492153b3182812662771023da5d2a284fb1da81a8a1ee6622e971ecdb3102ba5c7b3687b99c1d7f19))
(br 82
(k 7 11 0x10b4846f0c199a4213199d5cde22b277d91d26c4cd2182c1c908ed2c333ae982255fb1950a7c9091d4ce2e20b3116a99c6497a67218382d63b0711d37c5d3625e4346799d5d3724219e670745d3ebf105464c2608e23ec7dcc48aa4f193688ba3b6923e8ecc44762e93c248ec144766e9da4f197e85fa7a81103193a56a42c8ea5e85ad42c7514a65e4be4f0910bb189f93bec8ea163ed1993c5e4297)
(br 76
(k 7 11 0x4588ac9d3e37bec455d24de12455278287da6f1d26e421db0521a8e9da958c88ca430520a1f6429f83a844564e11790c5493a2e7b07d284f70757b4c4491d26f2149d66b511d7d90928268c760a8c9191a240c164e22a4563ae9464da0812ecbd19103053a56a50c8f8d34662eaf20e8f82592743859412a30997d8c2831f8291985cec84a2a8391582c9e4297)
(br 79
(br 130
(k 7 10 0x1a28907ec852e7d1124c5153e93322a60d5cea6f12e504d10de5fcceae4ce0e0f2fb1fa9793a4caba663444de63338e89899c978f89712f313043cb464e25c1e49741cfa4ecd6425d262839829092726ca120e939d4849a241c57b0666cd2d9091f7290ca68c7d337ea044dd078c860a632f183338a83d85d4bcc507143153064eed)
(k 7 10 0x8ac9c05198c3666bf0954dd422c73726e970e93a8bb277d8fb40d07083d04d1ab867999d57f1d1fa8e8fd8c894a2e99c3494a3b032421b63b075f84bd1f2fa5c8ec9df6810fd84850a542860e41e4e798c91722b277d88ea2b571634bcbd3723a8cc1c1e46d4dc5d7eed))
(k 5 6 0xb541493bec5aa5c27497979153f5338b957232b50758ccce0ebf)))))
(br 82
(br 64
(k 7 11 0x21a4364217e7da54ad2630d94b044c94269893bb60a3b5175f96b1105a9f7051f6bf17e71549211d4891335112eed13b49d2eb55086f20a2be528d1fa9722e7dafd831929a286c2262b0a84922dc971a6a1909fa5ac24475f65b8fb369090218a69785bee42142af1dc50ade66e9)
(br 78
(k 6 9 0x97131828af6984ecee33a7d7ea910b90a320ee3ec861a1f68925e3d9052fe227d98b248292745493c65f63ecbf25cb538812ec945a134524eb5888999f6c925e85ad642e9)
(br 134
(k 7 11 0xbe8b0c93ba4c5485fa148d609429f11a3b882a3516af23e9fa668b879234b5324a19b9a60ce8ba1450a357e9b19241d174d88d117509a6285175f9ed5e2847497ea90a145838cc53b46b053e2a4e92856e4911a8b8a122ec949890854a34c999c1c5091b17578fb2fc54a343ed268591ac93b88d2856e73)
(k 7 10 0x41c671dc5494274adc3ecbf549d24150b6491942c56c15821f65fb04c93a6422fc5fb042fdeac97eca41c632414bf8888ba24612222fe327164879224848937d9c5d212a56a328d10745d1a4dafd8345))))
(br 102
(br 104
(k 6 9 0x20a2428ea860e479054ba6420440afc8ea52d38484750276afc5f8ed50cde0e23c4250276cdc83a648fa4219652c182a7c41c8fc152eb7)
(k 7 12 0x25e3f94190a5c4bc148a92e83b4cb0937414b0a6eed11226e7fa89da814f844a3d0d135449356290776cdd3224b371152253145c44cdd1f3316197a4e839333b51d266a8c966e7f5ea8486886afe52768a14360a2857a4852912e948a182c3532c10a18e90d42d09408fb5b88abec8ab4c8e87f4861286a16974c90b0fe99c244dd3384bed7ae9))
(br 87
(br 100
(k 7 10 0x85a244253220485a0e771ed3b0d13220e4bc2c9293f4c5073e9ed3a4f242132c18c81a47b4ecc4fa263333ed122670d42483a3327266348f73150c142628d097408f63b4399313dccd1b0d8381f53a50a048910297057398ee4ba362ebf1034144bc2c7b4487d4354212e416627d2168120693a667b4e8bbc9d32e9)
(k 7 11 0x4448169ba44c50740a224448174aa474a321598ba4f2912a74a04ed7d933102fb3b60ac10a1252fb3a483c1552b710512e69c86221a72124f05849111a6e922259a0f055487ac34509f69512e93c158299))
(br 122
(k 7 10 0x2f45a9a711222bf3046997e5bb44689a65056a28288ad48aa0ed325cf2222b520ed34a89720e68b4c43622b590a644c92e20e9b20e8ba1686a667a1cc9ea222cc7385a3c5b92e44567292528ba76304b5399370d4a89b2357ec9)
(br 77
(br 100
(k 7 10 0x20a8f22e40874c45052ba5c4bb04242579bc1c4e9272a71742d02095a0a173749cae099c86830d83c246092e4ce0e304abc1d2145c9b92f2707d20583332b917182491fd3308922e974ed14274ed5f87f1833382a433734899afc86c851b31)
(k 7 13 0x2b42251e8690784ad44c9da0bd27e6f2720e41e3a3b663190979385ea5e6f098297ea113e10284c141be3298af512a9044a84b509d4763e93a5d7ae902856f31368445a682a7d1223a5aa3c7492a814bb4450849d0225341142ed9bc14839293b66e4362ebf9889f4c850cdd313a57ac1))
(br 57
(k 7 13 0x1072fc26220a8988a3d5220a8b91d4d5111be6e891319bc643a66e7f50af445e2a2f4b5448fb4dc9b8908ed97cdd6a315a7073fa6429a98a329ec9cf61334eafc549427f83b242862a24c90a64c92860eb7)
(k 7 12 0x11522249e0a8941d5223a88cdd17252888a9c9e0b3141da29f22a838b53452eb7082a251e13efb2d49774942bd1a65089741cfe25e42990a124e49cf69d988a10bba067ab5097afcd149cae4ca752e27a8f13d47c9c4852720a5d6625c7b12e3fcdc90c360ec9))))))))
(br 98
(br 116
(br 136
(k 7 9 0x34c27da6325665b88d5aa441cc87a75565a8ab69c240ee3fcdd56167270ab23e9a2de5b035ab0c4e96e29e48ca51a52cb75a88bd8484a2e94a25a61dd1728e8b8f68110f11b2da3a2e895582572d47a444968a11a34d347b9391798a7592af)
(k 7 12 0x16ac327caf44c0c81c2c103291662ad2944b255e1665bca45b9524cd059b0f24e2ae99bee1615e5597c2055e55a24938933383ecca46a456eb387c7430c03bc3e3a9d48adc5ba6a0a7add22fb0915bc3e52af10f60aad1a1f669a1f5108b1fdf6093b096f1d87a45331509f2ddf669956244879a71d505323ec98c3d7b09))
(br 100
(br 87
(k 6 7 0x1071314e9230d13a24e7f48c247ea0e4fc50ce61a24483a8613591074ce1a28a274da2756a5788883cce134b)
(br 67
(k 6 8 0x1724256b3320e2acb588898a74b51263faacb384c9c84850c2450c357221a88bd43f87f83c2556d3)
(k 7 11 0x61aac87855bd61a4cd5b84a3c167294ce12b711e5990f5b909098c251eb921221261c3e62b74e847a124c4c34ec3c9892310f49e82797a887a4e8f5cb4d573d1035587a8f569c34459a709478549870d26e8393d4a4ab3ee4f093fcbc8884ee8222d0798c35720599fc4c516b79e8ef0d081ade97116192716e55cc4479275c9567b0d35596f072060c39eca61e0ff3d93ace1295)))
(br 132
(br 80
(k 6 10 0x991a6bd26e69bb4115aca3cb75e927769e4889151265bc1e3a2acb72bd311565055f0776a54579a62acb73493715a7ed2cd3888d34c893cdc57d2cd376a1c4553520eb94c9dacd)
(k 7 11 0x132953345b932216915057a791522ccb7488549729f122b78e82dcf2915e87316e939668b15a7f4cbec52c955793115e41e1f4121f1154aac5492221ca9888ab24c938b7a5a45da0fe8710eb311652c73438ff074cad42a53e23a88aa55612f47aa42a52747aac9f5e81528f2e6663fc541e47f55c1d32d3))
(k 7 12 0x41c3b55eab17a142953363b0f0952863a22a8f5eb4c13f0f16622a874f96e8b13eaf7d8a5c3c7e9315052aaf5590f3f51720687a2a9969ca421a43d73413b43361e2e446abdf7294f90f27c873d476a52af55b0425a8aa72a157848c60cdd32b51225aa864e1124cad45aa2c558b550abe961daab2d49969893ad49116a54b0c5a92b41d4243ced256448893b8859de0ea955abd2b11))))
(br 118
(br 92
(br 87
(br 95
(k 5 7 0x8e86d3f6629512e4a8952850e4351940b5413144cce3225d4b4ce2e12f453f43dcce46c9)
(br 130
(k 6 10 0xfd91ca483c640fa99c55073089741d03412124ed2349d338ca84918992ae52c103f4fa4aaae8e1429f3263e1424eb266731)
(k 7 11 0x48c91b242cd1f328fa2b71944a5c10391a24ae85aac4568249d337d9271f7338cd64324da4256a49c84c5cae2d44e92244b248487b8ca86674b141559f649cb584893a46ab3ee6249c41d15508b729e877dccc435315588fd5d274bcf49896625e1a49d3350843ccdf74b8ca54cd)))
(br 75
(br 147
(k 6 9 0x1299ec14a49419ec24488d1285fa142fd6ac6441cf65253e4551916b092128cbf4425197e9195ac14af6f0fd9e99a2a66497a572660b1f2128c9094156a2468ccf42bc15fa93)
(br 129
(k 6 9 0x257154748289521e3a98c8c4151d959311ab459195c4892f8aa3a27a688bd5fcc6466b2568ec2c8282960ad13e8a0ca5aa8e8688fb2f4f4344fa19c7d2bc16631f)
(k 7 10 0x14142c98c544ee5298c345063a1ac5aa4e5e27b1d85c24204892f8f625e515098b9ece6424b53f48bd150e4ad23213170e65b9234f9174ecf76f2185ac151943498c544ed6936917a29175ac2448d3b8c83890250c262efd2b88c9318acbc3f54582a1b230712849184c5cd74b)))
(br 129
(k 7 11 0x2629f2944fb345ad595c6669d1364e5314fb04939279b89b21cac93383a7cb798a8449d1e5b86b438829dc359272ba168760aac4351f4384fca5a6f3161a1cb74e84163f3148d16c9086983391555064e8ec250eb509486798a74c14f82bcad23103334d86b13a60ccc143338a8a18e9cc5089ba7d823447e92347667314e99d0ebf)
(br 69
(k 7 10 0x41d090f24a95943c6441e322950784ad44c61a4c612c90b721e2a2dc878cbec2131541e824643099b236884fce486ca58210e61a7c4e93f390e2295831513ecd98c140f29f1fa878c852a0f190a543c256a46498c25924c498c5412a994794b4fc65f61f73347c9351c284f66194a4ca3c529927722a304caa0919508a122a8398265bda7e0b27)
(k 5 7 0xc90d649aac6491f5a9422d4917d86b0d67dad4c155a1c2860a324fb489094656a8f)))))
(br 104
(br 82
(k 7 9 0x1192ac48bed0520e888b7106c31872782a2c8c8ab358ab27497a2e6b90899243119f882a4c88a0ac193a5c2fe3a0978297f4588848a5cab0c3459824bc1488a3abf94c0c1174468a4dd17909cc81a228ca757ed3)
(k 7 10 0x1032063552f1d20e81b34192913360605782c7c83a071d3352eb712e609071aa4a4d549a5d2212982b0586ad14748e0634e3a0fe1b5a61fd2e15c829fd829b1fa8187f4660e9193888b04445294750e4de624c5222168760c0d86ab))
(br 96
(br 134
(k 6 7 0x4cc648439335fa3672af09752899ca42bc855f3b1034d81fd927d03eafd92a15785fca448d295fccc41443afe064b9ad4b31)
(k 7 11 0x3ee4e25cab85c843ed5e23eaf82a07290aca93114864e669490793fc8556a102b8ff273c82b8ff2724f4b2fe92156c303faae9327908af2aa4b8af2960a15e9f7d87f55c9c7d9031331feab2782b0e52ad15e5145fcdc4cd7f295289f0c920b534087da34c911555d3f0594abd1226cbf5084f521414ff2728f0310e5fa0aaf0fe445074b85fc451741d5e10f47819f4414fe818c921c83a2ebf57a855731))
(br 100
(br 87
(br 95
(k 6 9 0x41d19242a2c3425cfa44cc483a3224721869294fcb6a4a8927213e4a6a9f6629d021cf73386899c660e4cd1945c8b90392d84d50a3c967f0d9892145e12a1)
(k 7 11 0x8ba168910b47d2f0d1313e8912645b92e9d8692745ca2c2d124f166274b383890a742764240881a96b3489961a41c48e430d14f41d3b313e92514b48c647ec848ba0683cc5124c5031fb1904e9ab598cc1c998b390a630d22e9387b99c2542872324853220e42cc4fa247210a2ce4fb3144834c9c86a4f214241ecda40d1fb093342cc54305))
(k 7 12 0x10555b4c56505559594156e4cc7f5fc0c0fb48a0f195a9031421fe63051053fc1c4c62e3ee3283a4557271190e2909230d4b84853a48c34246627d091819a6205212452e9555893c1c47a5c5560f1920e4bd214bc356a12f8ca5d035984bc14414873f88769aac46495c852eb72cc8192f12139cdd0d4bafd43090895a8771127f21a20a7f246630355825292a45314ac0d66c3))
(br 132
(br 80
(br 102
(k 5 7 0x98c9c8ba4eb0b4cb324e69898c9e6ebd17a474bd27e6ebf)
(k 7 11 0x26e45d2769a7cb713e9707f9395e14a732752f0523249d564be1a2744b95c448f640d664b9fe6e871a624ca526e9f4b95ebf0972de3223c970f225cd6a52dea622e52e0e7325697a5c8ec0ec21668706543a5c21c734badcaaa966e08bb4d4a4cd2f52e0e7322e24c8797a5d0386ad49b84dd1ed311e978c8d34c41fa97a5c64f249c4665e52e5693a5e0a34c45c1cec3199ba5d7ebd))
(k 7 11 0x1fd214b97b190b312f8a9668b2bc3e8fe2ce429756c145e9152941f6429756b4c8b9379091727e47967214a857d0c4bd54b35685292e8f2ce3245c4ba071d4bd2186ad49e83c9fc93d055a2bc972cc0feab9394b4baf63209f2acf33111f1914a1270d4bab5a62cc12a97358894792159cf441e4e4b92725d1e25d67191174be96819211272f4bc356a91))
(br 80
(br 140
(k 7 12 0x1ab3b17a8e8b552ccc1aabf8e89721c40a1a1e48525daabf52b4c4b9225288b25ca5156914392f4157a26c911230711e25daaa55ac9c8a8d5938d59988ad1c34e8f3b49e420accce0ed5a5859a649993393869aae4bced279082da6707a5b552a2dca54c5278289da670d2ac52d152633383b557eaf)
(k 6 8 0x34c859024861a971121fd7e34cf3310bf869a681c749092d4842fe1b1d5aabc27491438a50feab27cf20a54bc157a14b595256b27))
(k 5 6 0x4fc9c90843a442ae932193ab42430d5785291f1993890c3440d3f86a563ab5)))))))
(br 78
(br 148
(br 104
(k 7 12 0x9f3247d9a6ad13e21e8f698932121ee1e8f2328490981a1d92b91039189f44afc3b8fe0892bafc77399a62627f1ea39936772cea39224dcfe8781864a252393aac81a1e6988b93e33c3d190ce8d04ccf61e93b258643c69a1d564cc7713655d374cd3e6721e4450ed30ee2453343c0d7ea5232242a53d527888a52ac2bb26122e4ab109649fe0614a9f24e84aacad1923351d4cae61e97)
(br 100
(br 92
(k 6 9 0x5551917efd3a42b95e30e1e536673113b49df60fb309ee1222c7da2ed310d84a5e5e2bc84a5e162947b61c8444a461dc8710e74abcf691)
(br 87
(k 7 11 0x21229490c2455d7f312cc345f890c2452ab63fcee1a3ec8494b888c33561ebf0a305989f4479457d91730c829f41768a939021748748bee7a444fb2fe4a3ed0598a247da8a5364e3ec4ccfba2d6c5161e7dd35125152e4843ba454a0912061e7d21f1724e8bbee62e9)
(k 6 11 0xaf0f3ea2eab12eb798a6c24e8712a1fcfb311364a9313ea5d56216975bc243990334d0e3a4989f52e40c3390f335fa943ea6215d0313f4c6068726240d27449fd565b9272fd4ac3)))
(br 92
(br 105
(k 6 8 0x49afc475fa186661e642871217d890c762e9708ea1c87a0a4cc918cc9d1e10e90a249aa467b57897c152e99)
(br 75
(k 7 9 0x1193ec49df62625d84c1445e1e8c9f64c4989f65d82adc475fa3ec27b61388fb98c761e4750909f5fbee42a520aa8881ab649c15518788ea764f4caaac3c26a8ed84ca0ca56c9eaafb15550e4e24e86daeae2dc5ba7d2fa5c164299)
(k 7 11 0xc304fccd4a5b98703099a4c4c666a54f852c2c2da7c4c4ea52b0d6f0f02da7cb7878c310eaf0939386787848c5d33c9c8757a7c21d5e069458ceb387adccafb14a1d4a561926123332665b4f821c9b98a12b7098a1e66a502f8a3315b94ac38195ebf)))
(br 84
(k 7 11 0xbf4142bcc32b60a5fc64498bf528bf4156e16e4cabcc318682a5e5fa9632710f2aaa0a2bcc30b73ed0d99a1e7ea96328105296ebf24e5bbed0f3c8fd8287310f4cd6e1ccfb4cd7ea514a9b09f2ddf6af0af14733afd4a2fd6ec38ccc47a94a6187d2bc4b87d57aacc34a8a5132af16698c24465319396ec38284fc2445d06a514721f1755abc8191522b3187b0d7f11)
(k 7 12 0x16e82891484869664b99a2ccf30f087448b759a2a43c27c852efb059c86aa25c8a94b4bbecb3b0c155a27c9721c7a9275591f5561e3d5a72110f49d862cc4b9675584c162299048bed4a5981228d87a0b47232a55784ba0440a3440932d32cc2627924a8d87adc5285bcce0612eb7262a587afd9ae9)))))
(br 138
(br 136
(k 6 8 0x3d448a12a11095084d4f34b1557a9872141532ad14b57892932af698bf1d298c14fe1ea74c9c1e53f7ac944d95e45d4a2fc9561cc61ea9)
(br 116
(k 7 10 0x5cbec5cc3d2691823e66fb2669ea630f5bc7439936264b7578a116f315cc1482a1e105a9cc4e23ed274764248a949384b8989fe4efb6687da9450c74295f6cd5f88ba347b264aca2e929748ca955ed5)
(br 132
(k 6 9 0xb928499922a50939065fa4497a857b1927e21cb7999354764efb25e29497a4e4bd27b0a6495a66b73885f8b699ae66224c55e5699add4305)
(k 7 11 0x12fa89332f4d5416621aaaf50c6426471528791f6bf5e9272860a43c8792e21da60e26d4cc8ec3d7ea517e69a1e3344bafdf6bd186458c32dcb6878b71a65fd1c52d4e670598861c148797e2fca6a1da643c8ebed2ea513521e7dc74a591d49d59a1c152e4152f20b1d69a6642b9))))
(br 133
(br 135
(br 144
(k 6 8 0x4253b0739a8b79ddbc2644cab4c984905276a522ec9276995ca5c569725986a94ae95796e2642bcb7a1a7ee913f4cae52ecd)
(k 7 11 0x6499b251a216f375088babcb311aa508d52adc9ba5ec31d26a3344b99b3d14ad1081b09a216f3750ba63a2845bacc5450250a6e9792c244b8d55986497351244d19e9091664bc742a4974087340d2268a95d3190a93463a30d6913661cde4a47c1ce6f1d15e212739bc95d311))
(br 129
(k 6 9 0x9a850af69b0916a16ae984c4486a2249612c91d21733d84c142d942424a19b82f4c99bc24b54b93d41484ba54a51c61cdd6719)
(k 7 12 0x833ec84a3264cdd071114856a0a55cc85f61d31d14a0f6b964c8612970975ca1a12eb92770d2789fa7721495d227a92c2408940ce5338eba42de3a9a94a2953f64c85f6266e90e9abc242dcb341c2de86975cc860a16683c14409aa64ba4828a574c242e4c91926125e8a9da124eec7211f62a5064148383cce32af)))
(br 143
(br 136
(k 6 9 0x10f10f61b2424ead4c8a568892abc57a1ec364c848795e2664e1458ca632743d87050979f89714ab78784492e25d4ab59390f089262a2a5e4a8bb249f94a534a5938a5a2ad55ee9)
(br 140
(k 7 12 0x11d41482a3a61a048ea645792e59b54186af988b94bb245b9035c8285aa1f6e964abc30e0a4bc99c1592b99884c92782ae56621c1728719df7270b54396f030e97dabc57b4d4a3b1726189a92182ae53230daa2d4d30ce9f21caf52834d0f478994bae4438fec30fdada7a7493182abd928925e16a4ca944b932b90a593b0e0a21e818814ba95d2bd)
(br 116
(k 6 11 0x336462bd9303057b24d59884f55ed51f65c96e2bcb9354a55ad36422344c94a29572132975bd863b0f1618e8a6abc57ced930d10f8ea8a2bca515e52d16a22bcb714793bee6305)
(k 7 10 0x4f61e50c749390f618a524c9f14287256b799c14868b91f4d524efb0fe4395e5bb0e62c902d52f2381a1e7eb44354a58790f097879a6a50974f8b534c975290f14b276195b4cc157224e49d2eb5186b724e49da62de1e345174bae41734d8793b25e1a2e50d1873182abd9321))))
(br 152
(br 100
(k 7 12 0x125434748875c90520afb579ec5c85cb445cbee3212790d36122dc9396e54a3c3dcdc28ae60a40ca986d943f91e5f883c951945d5e26caf5bd4c41d0557b548794d8491714abf8685f8ff3708957c9c872de0ac3)
(br 106
(k 4 6 0xaf0af82aa44657ed1018632af87840abe0ae9)
(k 7 11 0x186a92e40d2b950adc30d5248c932fc4397ec30be27cc328add730510510d8288ea2430d13595fc655234c8ba34b72128288b96f0f4163abf7488d46484a3a56632bf6886193f0543c27c8ea1e06bf11e4750ed35ca948297e14abf6189b508a69e427d12bf4144996ea184816d3e61c3c30d1e43d3e5bc145ba843396e2b881a453e49afc5f8774991ed35c90f24c7f23c45d3649afc498f246addd2bd)))
(br 144
(k 7 10 0x6a90949d92569050a1c264ec95c9ec2d4fb4ca0a41592890c95ca3a66857972c97e8b91275cc660a132b93244cb361b231725a819d86c910e5bad5161ea870875cc9c74b35a61f6e907da263286b255ea50b524e57b4d32828d11a6b9528cd6a83dabc3e9721f4a157c9d9307)
(br 104
(k 6 10 0x4951d23a1d30f23abf11e3391d43ad54a17f0710e5fa9593091aa48a3a1a69925e3db2572193092e60e1ac873a481afc23c87649a65a9553557e21c87a06bf74d654b19)
(br 116
(k 6 12 0x105426aa3ca04b9212bd15e5cb2426d7a64a24848b78ecfc8ca1a2e60a2dca18ec8ca885f8915acf61245e1a2fd052363a2fcaf2dc45c875f8995796e8110e5f95e8e8b5aca4632a5)
(br 132
(k 7 11 0x3ed0511952afc2fc5f91f2f5cb244996e829354153215e5bad45cafc43cf25a91d5fd854a711f68ca0a2957e112875a8ad2948ca26e21f6bd17e5ac76c20af2dea697c1d928121e7d97e5aa3a1e4b511283afd7a0c34bd1e5b90eb51ea8ca1abf5290764a4440907499075b85790e7b14b4392f5fc1d92a1)
(k 7 10 0x143054349194a3ec4bc7dafce2a515e5297307b0861c145e986bf0af6986b4357ea524634cbf528fb2fd7ab908957986528fb5cb26a226419cb77daf43ed123ed0d91a0ec948843c743245fb555e0f6c92f572324bd47523230d5578bd488bd5cc1d4319))))))))))
(br 133
(br 87
(br 68
(k 7 11 0x1113ec5a9338e89756855ae4c19ec643ee122e4a58c91943cfb94a229516a4a5821f6ab16a8ea657321092ca61e424b97db344ed1a4cd458e9452ac2659b298789aa349919a810ab3b90e8ba95f6e91562ad720ee43ae6d63a50f51d1e43c74d5e520ababc24e952c143684bd14fa24b2d25cba2733d829252428ca4a4968b6d10fa3a2e4bcf5d2c9)
(k 7 12 0x2ac4a854943153060a2a4a110294b059a27c94a34992ac2bb5460a05d24142bba5935704c942c12d9574710d4c82d5424cc65aa1433f5590564c1c16b195089ec6582252ab16b193ed7210da0942a914309282509f6b9232879194b50f55c444f6321f71994b052a06514b0d8caa44c90d3556a84a8459a1a8390950b245987d1433343e2a4e53383ae455e52516325cb060a2e59a75))
(br 129
(br 63
(k 7 11 0x222b520aa93444b8bd32474a3282992abab84cad4415564cab459b249ea0a12e7374af66f090975e96a549a22acb364bd455855b256612a648c93a522b326e87a256a2ac3460a4ddd28926eb354b0c415123a57a20b09568a13a566cd)
(br 68
(k 7 10 0x1869f060ca4608e94259a334e961cdd3e670b94f8c31cd567720a173052ad821478c8d196aad224152d18652cdc74aac2232d9f96c475564465a4f5aa1c2e425622b58e8c1325ea23282ae482ab4b508182af61297)
(k 7 12 0x50ae450adc5b8d143aac282ab43d731519255a94438ceb30ce15715294ee14a68c1461ba56ea9212505d220ab768b341a220c8ca3dd2a55b8b311d465a23a622a543ad41ea8c9d233b0e6e294619eaab43b042d6320ab2ce824965ec97a8913249791974af474a4a8cad61297)))
(br 135
(br 75
(br 157
(k 6 11 0x1114248c89ea32bd2de12485927321216a958ca0464952608572127356ca48cb548c905336522329ed5e42242fb1325ec2512b9)
(k 7 13 0x27b192c6414c944c8450919415520d51b94a39936a91414daf5d227a9522f2913e4cc84b1921286e939a4d731d12546492c452af5055c96c616f25398112735a8ab56839a4d73214a67e2945e96c5b97a9b0c9ad8c94a929828ab2dca5112bd749ce6f091414c9822641cd26b990816e739bc746ac849b8b36ac9426d6e60ca5d22042857a5b9cd2927a9488ea6b4344ae612cd))
(br 63
(k 6 9 0x2a43355329186d52ac28a6ac667a90864cf5ea1d2d566d1c5a9823249930d5234430d66c93067a056ca582c311259c260a17b09748bd2b474a52c121274acd9b37)
(k 7 11 0x3d4b9252cd60a7c252b98aadc548e9668ac9eac12a494b362e0bd4daa51e0d1829d266aa4ee8911e5b9665e861a3d6a0bd44b0c40bd58223c475a305052af61224447a949b8eba5523a5090c14f96e810d154966122e93456f293559a670e95499a33466a0a74aa526142b92942f512a90d126ea3c654a51c2664274c5d12b5478e9334748e9548e966c543460a6691926c8e99ad174a956e73)))
(k 7 11 0x4dd9aa1082b0d1220ac38a84360a7a99b37608cd83aa48a90711584c155230d823548498268c14fb66ab44dc87448c360a0eb50e98e911968f56482661a74b342cd92f507358c86b2642b9a083253b90ae4f51ea4a8b990c756a242b90b990b35f607574aad4913d0e6e98ea533709929642132ad94bec5c9ea245219eb261297))))
(br 138
(br 63
(br 106
(k 6 9 0x1055650e5fabc57898c9d2f61aa410fa395669abd3212343c5264efb66acca3a4eaf5087dc9cac898c3e8eaf2324c60a7db0d52e9)
(br 85
(k 7 9 0x127415331112f41533091277a9278c91924f0950af4466121eb470f588a13075f846887c44fb3115e84a860a42488b0d1d74aa40d27d8782ea227d5790f6184cc3dea1f52f4f4445867d87d4cc84224ad61c164ec1)
(k 7 11 0x264b311aa91114255233482c2542bd10f0d34cabdd21053ee4e87b0c93a1e7d8fb43d864cabd82334f50af8299a9f0bf414de938fb334bfa3b0d5249cc10fb60905619a43064e7aa34939274b9091059392751e1f112ba655b290c354854982c3468c32bc7a8fb84ab5330d)))
(br 73
(br 92
(br 135
(k 7 11 0x14d4a47a8e94664e0e3332f6624c529bb9ec749226692e1d2a513393a9f0545a7c9e94d99a3253e5249e421425741ca3cce62d5095b0899d853174847a7e9990882cc6531d0ad4c8ad1f4d54889935423daa4ccf4d62144b9f42a4973093e0a07da7b54bd3c8d325d7e0c228c1454c74994a83a97a6a9335b23a4ca559b41)
(k 7 9 0x919214ce0a4848ca445b8a543ccdf68b0b1a66827d866a830514a2b4cd4ca3afb9391909e66d0449e828caf4a09f6d548a5c8c8612b4a9a085eaa44590ea5988bf0a545a1d421169788b8ea9421d162b51d0aacd4ba644ba6612e83a4e7da0b5642d3))
(k 6 10 0x12ebd0914b9a61a610593ca52ead88a64668d3558cd868a56aa842fd4a1a6a51f625e1eb3094a449987add9ae908b19a3557ad39989fa5ccd3a5225047ac45053a46ab361ea9))
(br 106
(k 6 9 0xa5262c31052b4cdb08cd488ad1f7518c8cd17b190a9879a61bd164bc1662b90d3529031f6a5668a50977db3566262a924586e9)
(br 92
(k 7 10 0xcd1f66192743d2355c7487a42608af2129748c53e1e6f4f8c161c143695a668699f6cda88cd608525f71d0973e8975687dab47d66c1642991220de7d97e4ba463226abf3ec4799b0543c4db4c82ab29aa5e62bd2664c61e27c7d9314861e6f4595117b31485a6a5)
(br 85
(k 7 10 0x1424152e48c24889a620625f194ba4612bd13121257a84b64a4e9878a509774c74a5a32bd488af30c45d253a65a910ee4f8ae27c57a364a3d62e45ca395d870f88aa40fb48a5e4e105abc0d0f61887c4443cf2bd7a84d1059e8919697494a227d13544482a421de1f4798a355ec1)
(k 7 13 0x2854a21e3ed2d43dd28cd852144532af14aa912e939ea619053ec9734e1241622bd1862655e21ec325a4c9861d3274c51a4159aaf6089b334af05fa4466b04ea46b0d52234438fb5792e990cd609862bc974c95d5a1f687b0c419f669a42334e987abc45d5274afc2bd1a69a3d4b29))))))
(br 73
(br 148
(br 105
(k 7 13 0x22ee934426909869faab24204f3352e998490521ecd5484bc242664225e12cd68ab4528f21dd5214a79132cd13d43482c754a13babc150945c84a0b2756a5e422b456c24438d54bc352211999c9cbf1564c95a66905549de1e2acad11d43a94849f68ba5dfab9)
(br 135
(k 7 12 0x12e17e9184ab41aa91558915984892ed552b245289b82aa41e53e2dce60de1bce70554830a9482aa43ca7cb7458a29452fd6d3f27e73263271321226b17612a093d2af0d909092c2ada65418297f3b4bae44c5522dcb3749091bc5b9cc37a2e206124ca5d72cd)
(k 7 10 0x7d92f1ea8ec8682b90d17ac44959f7090b3a9eb9828b77d8ff331922cd0632445c442427eae5170591852922c92427e89f48ae421d22ad1093f8b94a8b982aa5f607d648f55495a689fd561f43d5524259266acc415114c8cd5488741482b35a2ad0c984a0a474475f709488fb27b192af057eae52f27)))
(k 7 12 0x44552a54c48790f548a569c74cd0d32960a66905888a914a5059a4baf452ad5d22b411f051d31152ad5a20a969a6ca564d1424ed325d4a2d5fa34c4bc9ccd8291916ae987b544652e0a15a953193a63a3a59b0d052a1c4fc9d1615b0d16b0513182bf52e05ad360b270a54150d909217ea5da627c9884fcc5214495c16b212d7319399c19d66b72622833d7482b56ad514556d0642283218ca5e1eb9))
(br 75
(k 7 10 0x182af334304cd579941d2a93055e8120a8892730652222b58e860c3d0566a6424632889314745ad15d221ee966af41665ac9d1e4094511a7489982a3c43dd2232b582a055ec91193a50593874af42728768ad63a66b5443d3264868c0c335329884aa7c9968c3e3a3ee32474688b59eb54bd23290b25fa304fb127516c260c6493cc44fc84292fd649324fb460ab9)
(br 67
(k 6 9 0x16b3788888a3274ad60a0a574ad5f7271928882d5072710691cce0a14a66ba446532b90a6c164ec97dabc688e950a3213261b060a2bd9214b1d4e45160ae920aa2a3a204a16ac656b03)
(br 87
(k 6 12 0x3a5053344968ac921ec31f65a8a2ba498a8b056493e6705cc3cd31825cbed3e304b93a4a130c9903ecc60a4a5d2c90e941592d305c9d34d40a6a64becaf271fa88a427499b17)
(br 79
(k 7 11 0x10334ccd17a5ca6c26a88b0466aa61ec32762f482ae5366745c698fd8c8a57d8749734d074aa4b9a6a042e6424c59b351722e4d133a961e34432b043cae45ca045c8d133a960a4643064274c3c749a30534e2327)
(k 7 12 0x1aacd16a445313a4cd5ea6c5690f4450554864a54991324452a74ad4ad0b59be0aa92bb0c1524db4c54c3d722f59a206b5618cd11aa90a3bee628ea942d54a2e5923357a9b33a2e32482b4c8890564ad45996a990e93357aa111a408e94457aa91053f5925a8a103dc14e945b2482a4274ad61e20a733a4677d90569a964e8f))))))))))))
(br 95
(br 93
(br 100
(br 139
(br 87
(k 7 11 0x98a74a114a0da8f509c4448850e2319b542434d5528a14ec642950e479533e51210f574bbf44291ea911225c893a83061b530b660d044bb542ebe5029b096a53578ca4a4e529868892fa7d85912d131926676c368a4343e50da290d3695790cbc436ae10e37cfe8a3b55190bec6a8509b61b159881b6a299a2a8f22b0d4a5ea8d)
(br 77
(k 7 10 0x1310a52249e16d2f4510e4a5eafd042bd48a688f93d50d2a23e67b5fa28b6c4d312630790cfc83a1a0aefd4362612f297a89d2e446c34d50718a95e63570a5848434ba3ed044e9da690de39a348ab56620d246a9486b05eb33)
(k 7 9 0x8d2a44bbf48c9fa21a6d07d4bbf53a870fd4e88f5489312e7d50c241cc8d11a8f54bd44388725dfa4ccfd0e27ea3c9750ae421b314690d979f21aa39a24276621be268d538fd07ebe573134b91921a8d172f911990919a883e8e35198b550ea5)))
(br 131
(k 7 11 0x1ea8d2a426b6523484b554199a6c24323103334d93c8aa12456ae455d6426421a2eb0ed8a88abb4da758a9284ff3bbd98c44d313d55f4684c5aa5ca945ca843550e1a33146a766a2750d0f9928a12e50da098446925485aa13aeb306827d4d89b1fc869ed533f21a434f15788ca1d7229ced11a2bccd361fc2549d2950f33848b9435ea2832546450536b9151a09418ccddd703)
(br 155
(k 7 12 0x3d4eb0edaba66529335c91975c1429d33529eb1114a464fd5c84dcccd17ac343d887a08a56a83f9d67797c242ae4b4395252852a6357538a712e285d6d10977e89d0f6a175bb6a609d43b45093b67f13046a9dea5c94a2844e8ae977585299c2354e631823554a759bc3f898c65d64c4f56095d36182a72a24966a3ae321a2eb7ea744351a6aa950f03)
(br 143
(k 7 12 0x7598c7b098a35366f0634d84368b4128b25579292e42831131a75d7471fa7c95e18c369193f512759845ca62759053ad3648ceb7e9f45c911466623f5d6d14e8d50b26121a829fa7d1316abed4a8713a78a1a81878c0d133ac40d02af2e64a44c4ebac4d9fab968a5c1f27888d4e8f96acc5362744491a551827d1120f68960d1482863819e26a8634ecc55e1428d0c646a74a8a4298b554aa7)
(k 7 10 0x29e871512e538a7212a53bc4c42484c35427f1318a87da4af9898204c13babc99a961a8d0a52750e3b52e1124e91a98abc99a42a55388d12a2bd1aa715e75a745c9aa86a94ef1915e7591307d2549d84c9519060a355e52c34ee1f446abd4ea9)))))
(br 106
(br 92
(br 77
(k 7 9 0x4a91742851e330d3cc8489847c662e4846f2d63e4845ac7c299db31839c484a3e4c4a8c260e23a0ca9766c84485f25461a6d8b889cc436c5c99a322333398c1dda810814b913449053f46d25e3e3f4266a8c35026d25e2ed1)
(br 79
(k 6 9 0x424fb47c2dc4c484f22127c9549d9e43e9da6d38cd444e2e6890725e3a2061a55c8ba0f337693314a40c34308e240bb4db19232a793d8984a913191db139b814519a8a6268a24989f63efd)
(k 7 10 0x83b4c839fa22e4ce0e6169a1d5e9523e1c438c860e2330730a4c34d2a1fa7d3d87110945e42d34083db4c8aa1224e32710e24251724da7215688910e710be464e2815aa5c1c45ac860e117425a67eddc408ee389a7632125aced2e4848aa12510e2b51214c66efd22e1446123830cc481318e3191f686a3240e6e485198384921a8cd449ea62f98bb4d0ea5)))
(br 104
(k 6 8 0x1133f47ea1c262fd43a9c8b8fd8fa6c2250e1fa890fa40c252e2266d25c7ea2e8491f89a2536b50fd11f81a6e3a1fa8726e2620493093839cc8ba6c839367ea1e129d)
(br 116
(k 5 8 0x3342bda64dc1466c0c8ca6f092d48c9099090921a3ed3a3ee7b19408fb40ca8a329bc24e2a5)
(k 7 12 0x1510fb2699b3d2d44863e4c65a263173ee7a47d3d66a543363e16c9899b211fe7a24c8da8ab44d83fab61222683a33452d48ca3efd14546917969fb315289e9554b6631710e1fd5afb66a2484a2683931109838f29b34c711364f853a6cd343a24848af44c99c260f194e84da1222681c95198ea256a21c23ecd4991943a2484892c24fe6989890784a1c2760eaf8ca055af1))))
(br 82
(br 92
(br 139
(k 7 11 0xf521b2923a26deb212beb4cc421e3221d824651d909193b51d9892499a321f72923b196090d21b691da8188799c66627506d3f53e227214c498a1251b486daa843871899ed6a25c899ec769fa564da9f21a4ce631d8cd4483a668e91d4d8abc4c40a6d3e0908da713f6267b4ba848387325cb58e88ccbd310e260cf4da568388c31912147e3250cf5faf9)
(br 131
(k 6 9 0x11d2127696b2304fcc5db0507da247d4faa422a79286124cd217d821c7b38c856b352667c899c8d1d84843bed0912643ad642d311d10efb1d6ed3193316a9721e0621b093ec27331ab9d699bb53f19)
(k 7 12 0x10d4647d87dd5e324251921299c34fb69a1c849f607da047176a12558c9a69716a1847d4f90520ab51f6829035acd45a93382bf428a988c7577d838903575ac650e464fd34c40827bf4f6b54bc7c8e89f1a6415fa1863287998142fd3da5c434c681a1d6a0f63b90efd1829cc344c67286931285fb197686992f2f2667e83ec4c9e2268cd15214ccfd3d9d29f24250c761337)))
(br 64
(br 116
(k 5 6 0x7dc6421e670d42453a6684cdc21e6621c977d91926d4f1f)
(br 124
(k 6 9 0x4249e8d394bed192a29ea5228b311a73d1a7297d92d4849ed148e95b298cc5c4a88d335124c6a29ec1c9092110f577d96a4b418d5a9ec854e4f49511daba5b192b6531f)
(k 7 11 0x47c5acdd0d03b65e8bc35a70922e29d17a989727e6f190fa13e46a5a09b178ea263226f1186aa43ee5211b29569594e4a920699ca6622529b2a61a55c43a3b3741c83a5e4b4712b51d8f899c45294bd1d86a9c4b93efb1511d66255e263ec958ec5e32c1)))
(br 78
(k 6 8 0x11a979dc8b933424ce9b0718ca221c47da12891f6629f24229c54cde224545aa6f094a51d14e9bc44e2e9)
(br 134
(k 7 11 0x3c8475338b85b97b4e1234dd22064fc1d174de32a109b2343b8f6959888d25622a91074bc7aa8a8ec5e324a5fa54854cfc7ec5d1a0f29309f4bd178c9528502ca9d178ca1c4a6cea89428d1d83e8475298ca9cf6951198ba4c1844aa9c8ec5e328707d548fb45e3222e9522e7d94a3492c1)
(k 7 10 0x1170fb66c1c45e321c662a9043c463ee90a78f8f92b5318b8a7838889f3178c9d2c11f646582465d254887182a78f89895ea91fa44d5a98a32c18bca488a628e8a75086f12aa70599a9fa8ca1d8221dd337)))))
(br 79
(br 92
(br 118
(k 6 10 0x2af1921a424fd8c87126c689825466250bf627371131b66a2626d4d86d8c850a5cc17ec5c899d60ea40d2c4c493574cc43a266d12a1c502eb8c887133989e40bf31aba053707)
(br 64
(k 5 8 0x10d1827c9b44d51d3e91922e7dc74f9369c49990775aa421a6d9b8869f26d8b85323e869860e9b)
(k 7 11 0x455171522a6a30d22e86c6445df60f18f9f517818fb3447d839194dc989428cc7dfa16c6d0ce7122e55e0f1920e4c4da9b10744aa4eb1d15213568a247d2324cdfa3447d2766a871fa978f868d152104c4fb1f68bf40ea9b91cce6e4d44cda27b119999d4175527d83c144392e3ee3e424fb8382ed15210c2fd28a7e8ba379b62ef9)))
(br 102
(k 6 9 0x3c445d0768a74789a240876a14891a2869d2816088ba0e8150a6c9b9f2254a16081963f051d71114575c1da28d10d47de274845e229d689094349bc4542d3)
(br 96
(k 7 11 0xfd4650d29c7eb44ed0812154e76895235a31d10d8b88d205a2434a1768f111b0d1193463e869d2818e878a1a5d10d42bb41247986a34948a7449d26892a8198a6cf52262063214f290874688740c363e345192225450276c360eeb)
(k 7 11 0xfd22e8393b848fd899f48e91376840c25a620a889db377ea1c8ba3e9b1118fa0eeb1fa26efd899174d90d75a8422684cd4d33f4fa234d3112fd4387e9191f6231f11a8cc1dd69d11a4e87b3e51e4ccfd20e88bd4788f14447b41e8a4c5fb133e9113e42228ba3cf12e8988fa8ebc4ea16d02894d84e9f43d8d6a707d4e88126c7d86c1dd6a9))))
(k 6 10 0xb57898268c4ccd15a5a9430907725e32b910d8488e99a9d689821f67126c99c64284f66092efd5cc5c5683f89b5ac25422b49b609a24ccb51338bc641a54199a6d7307)))))
(br 118
(br 105
(br 104
(k 7 11 0x474eb2dc9d11140e3e8b8978e9116690d75a844ba5e139a29cc9ca329d4a62e2631f1398fc760625c949214b945484e71f8293747c47e4275a5c5563e8ca76222144692e3ad0b290eb42c6426675a063227675a14924bc53a3f3b474eb2cce61aa5)
(k 7 11 0x4c48e99b371215293f4ce628e89775937262759e59b1f09ba5f0d242999f6d5528fd3542166636a9445daaaf9884bb546a94b3312e8ba6efd8e92f1fb3775c6412e6923aa512e1cec2bd27e6e29425c9f56cdc4b9261cd6b1786c244bcaf56897c257a2548923e47e2284a859af1))
(br 117
(br 131
(k 7 10 0x16b0d0795ba7443434a3a9d5bc243193f1911a9c90d4fb048693a21b394654ad112546492a3337508d122b3116e2a2a1a0c945b935504c7194eb242f53a47d3e454a0c951f4d898a744ae2a0c3411e64a975b8972748fa94b723e4c51f4ea7e32b9)
(br 143
(k 6 9 0x9d4344fc642848d8690d4fb04434fd40d3a2330d4f84e92f1111b0d4654ad11364c66a4d44fa6e523049f868978c825d3e61cc5290974fc65fab90b95793a50833a6c1a5369713a5cabca0a8606c9)
(k 7 10 0x90cad42294d116eb906d508b94eb25fa1432b84c64a38d153898ae57a0a8cacae972859313232464c31414792eb75c85ca749c89ca351942a95a24e529235830d24a262b9324324e2508ff0989850b241c44a94b394bae4285922bc285025293e975cc26332f)))
(br 87
(br 100
(br 80
(k 7 12 0x22b1f22a86a26243318c897173152668acc63e07f204851ee333383d4c86a125460e469fb3f10d8485460e7f98c0c40c98ccd360da39cc51b1727e819212e62a9891942442a068acc62e14e3fcc44566284cd43f8d51aa85abc660e63)
(k 7 11 0x4550323ef13f91741d3626cca48d07434839074d88747d0315131c1cff313ea7441d0240e628c8a0a72a2a048f8979fc84354b3311334db061a8d1367e87f2268bc84f19288fa2f218c88aa0a83a067f22e274f183a6c8aa2e8392581a36628906d3f52e266814d83c63ea0a1c9b3f53ab9))
(k 7 12 0x7f15b1947c465ab0711961a2486a1212140d4d0d8c909559071153191508525e62fd8f898ccc20531ab98e0e25d3352e2f196aa84408ad94929869293ed3111b0d1364688ea6c98a35130755b0429a8cccd367e89b83840a6cfd03acc52a254755090920f3340c65aab9))
(br 129
(br 131
(k 7 12 0xc10ab608b71fda31d14210d4eb2410e9d1a5925ea84fe3244392e4ac69474fea15bc242d49d438734b84ce82870da47e8a975bae4156d14684eae4d15b868a7442556a13fb349885e9fd3384892a3ecd788cd0ab448ab2b94f316091f0f3330f27f1334e87f989430964886cac4bc8d3128255e631f21298ccd729b)
(br 143
(br 92
(k 7 11 0x8716e9f05bcc4da9b131368a530c9f388c31866d295363452913e33955414a143cc5fa3c41b50e1b4873988733cc56e9d14ab510e4d8fd06d19d9a9b4fb04438872941b662a1186368bd141afa068b254d8d14741a4575e93e41587317e8494c341344f14743c8fa2aaa09b53a253553c5052ae624db4130cc56e97)
(k 6 7 0x9b09f44b34142975b93950c25e52b752b444d9294c54a3c494a959ac10ae7898216e5b1fd3a2dc688b798a7586c9))
(k 6 10 0x3f511474344c98b85093ad18e84dd3ad1325863c445d565bb459a2dc0ae6d8ba6c45dfa4d96e9d22e45d6e4ddfa975cc942940fe9d6889764b0c2759250c244b8975bae415ca74db066f0d)))
(br 75
(br 159
(k 7 12 0x304ad0cd17b13349921e2869a48132434af612a11723446ab3513126b98393117250c4e133515a2961a2530d21a49d7da264a34295a28484ae12a114261b2452b443449dbc63eb98690914ad121ac93c4368494c3413c68ab983adc13a61b44b98ea1226f49424294e6c113ed1212c92122d325126a198ae626fd)
(k 7 11 0x14309172514b584c1c5a992295a28d212139abad290a95a21596aa944fa2f09509074dc3d93e284ae4dd17359b450ad57319212344a2ae60e1a31d1430906b36ae62eb723a8484fa8626344398c94ec4d0924a8c850a4a9389ae62efd))
(k 6 10 0x4dc5099307142c116a3c45ac6542689831d19268b0c21ac9256a19b8355565696e9d0b798b244d656a183c2420ed15589bc45090ab84c1d42cd))))))
(br 83
(br 143
(br 117
(br 79
(k 6 8 0x1118cb048e86b1ee22a90a98e88cb0474d354a0f2c1244a988c344352226c35a44a5608488fa6b54ca423519749529d)
(k 7 11 0x46856c0d0d408812830d749034dc81a05f2435671029d88aa4466528884de3a869d486a355208186a232b40d3ad1222435114a41cc818ca531d6084f40dd24751943c4ec44469a623b2b8cc349484e92b198ec0da24dc253038ca05f2a509d549f251ca5242a0a3a8113b112829ac0dd2bd))
(br 87
(br 100
(k 7 12 0x891fc8c9527ea66196063f8a52750e28a989bca525c3f9aa1be1a6d4694c408f930478a24de9b1154c430d151a548529524544551b215146d1dd8c8a9522348ab554b33a992920a3c61b4510da2cce567b0f93e94a22a30b55422627f1f4814e91321b454c50f1021f3135091574830ce51590939456636309d98c0d1a63)
(k 7 10 0xe631a06811293893a2528940886a05d20f733888751f43e95a817caa48c840e3231a05f21127307338d15d20f7192041f3210e24754523a1e324a5fa7360a948e88d3f66223487254632a29ea054a2328178890a5a879214b53d8ca9456a441f66a24287985154687518c597ea85f210e21e9740a747c8f931a844363287a95d2d5))
(br 105
(k 6 8 0x2a4d5083b44d548c74214879fa909cdaa1cc8ca2a8689f87b55d21b4909cc358e69d0e73b13a25c5ace5022d50f2069139c75a2a5)
(br 129
(k 7 11 0x102c12dc7c93578af425c7f4084b952245f27d2f5e20ae6718d3ac904bd4d298c9f24bc48be4e60c6c94ea946097a344548f148be56e3e486a52c12729484b922812743790e489ce32d152c741cc81489d2102204e68925c1f4ad98a6e1f439ab44b8ff1d40be55220a8ea24970738ca95a22048c9fa6f2742052210536cc53a7f25d92c3)
(k 6 10 0x3db24689d254d92d510e5e96f1d11198a2a262d132656c30c9475366189b294c3278449f29b0e6a50bd325366194a9d0bd4d87361aa4c62269113523b11549829b1aa20582226d14ea953f0f)))))
(br 153
(br 135
(br 82
(k 5 8 0x30c13ad1102c14f99c0ced14fb4c354813dabc354931ec344918cb0e2e34448c756e73)
(k 7 12 0x3545baa427cb798b441fd56c116e549820f6a95e8c11ed9230440aa53e3a498b443daa4c18ea6c1565d2f449b54354e681449110a94fa044d87b54af4c9192d59889f83c242349b245a26084eb4440b043050226e22a94f83daa57a4bc8d25eab0f6a930592f507b748812347ea527b64abc868f121ac98a82055a5ebc426c4fa347f4eb44449173daa42a6ce2de062246b8bb2662c3))
(br 131
(k 7 12 0x23439c64549821cc4699d929b0811222dd3ac9294e63249f4dc24609a212260a6d92f507b648c96a83db24d5848bd206456a62a61ac97a9fc6a9090d6d152b4c2361a464e63d91929b3124af52742988d2c87b548752047b235370d649314248ca1246662c96aabc5084ec4435a355226b211431906b68a34689ed4a2a57a304a9119689529d09b6091154c353eeb)
(br 139
(k 7 9 0x98a44f5648c930c61a95a22749117a6494a9b30dd24f21221c54a6cd5988d110250922e9223311364384da7c42c7502245ab0952b4c11a7b548a108143632c125286ba54a0a584ba5aa1bc8ca628721a7aa628d1829b0713f50e449cd92af)
(br 151
(k 7 9 0x11561aa43562a1ab194247494268c354ad30d594887688bd354c9848c12f4435828ab25ea40c504f154848c34e964c55867f11521a949ed526a850c348923286b04749ea1ea8d2849186c5592212f50d58aba469c34868e63d90d3bc654aaf)
(k 7 11 0x111434508a586c74619a652c24504295431d848a12a468b0c68894a6d82a586bac4144c583293243f652a5868c13ac61931a9a941a2c3295d67a89d182fd1830d2b663291364898215250addd7418c89f42468aa28cb0cc113e468464ce9d61a962303)))))
(br 138
(br 135
(br 100
(k 6 11 0x4698c3a53a465aa86a941e4609661a4a50d3549d0a186a355e11a38912d552cc42bcc63c4a3bec6acc454c34ef1313d7d88992a321aa899889d0fe952343fa461ac312f4892f4c61af5)
(k 7 11 0x2529116ef12f44d9224c49d3c66a3ac9b889293e4f144586262f15e8f51f278b0c92a628690d94bad6ea912226286975361112ea6d562ad4ac109aa25197891944df211aaf1a611a8916da39c6620c6af13ed39da95d2d5))
(br 139
(k 6 8 0x123093d454b0c43592325aa11ac948474a1a91a5abc262c936827aac989ea92ca523031d235642d3)
(k 7 12 0x30c48a57090c9369222f4435867ab24ff0301d6629d3c43aa45524349d528a51f274a448c87f31a85aa21a8d11b2110e2a4de13a3551ae92330d3ba44436c6819fd92af018d5ea16a8e94854ad310d649aa0fe31931469e22451986b244654243431a8592d55791d13164cbe0611d29542d56985b93e86aa5d707)))
(br 148
(br 135
(br 117
(k 5 7 0x206a928ea508e91b190919bc3552b71224e89b6083e9ad529f)
(br 82
(k 6 8 0x1835513e9acc434df264982fb0ad6082463b3168864cc4fb44c643f592689830d232698d316e739d8635784b8e71934e3ae9)
(br 96
(k 4 8 0x13e3f4ab8ea4408598974814f87d64a6caf)
(k 7 11 0x4650d10246b4448b5486b24689096486ac24689531d44d6c78a4a16a56bc457b25f62a4c98691d74d3446535788408d58c96ef15691d23434c8d489360ea9b1fc8d61a75a22443da6cb70e60fa812352e59d173db0d520d54897443632950b74887b549f4618c354936186811f4893196e9d1525791715d2e8d64cc42ac932dd22244b75a91316f311865bc6552f9))))
(br 139
(k 7 12 0x192848a58e9cc64c4c4751a488c97eb0c4e5f24358221b39648f9325523a448b248c992c12a696af2622d5f23e4e923ad152b4c11218c6b52a74c1182fd14ab51ea4663a912787eb0d2e262a91d2a51227eb255f03)
(k 7 11 0x2124354ad31a2608609f430d52689830d95bac648814b94a4346490d619fc8ca1a9114afd988c93a452c35ea186892945696af984886aa4398911cd52b70d674a1aa575c0c2a61a2a61252c82a13512121830d64aa414a64d4e5b195791d1026494b091928ed44204c961aa60621c54a4422612d5121748f5436124250d68a95a72f)))
(br 135
(br 100
(k 6 12 0x5b9b50722483a627d11283a6c3447d224f198b0ca51ea4d94ac109e1265b9dc4494a30cdb17399352dde29114a14a9d224e618e961dc6378abc1c4fd3b823345399aa711aa61bf439a6e2e97)
(br 124
(k 5 7 0x1fd562dde2910a19b8a178af44b8952855e3f522d50a540903559e2c1)
(br 116
(k 6 10 0xc11d627d3a205831d044c64b7399ea2048ea25362044eaddd6bd03d8c68157b5427cd58c89f356422bc4b8e657c665e122732328ba5c45e325bd2e3aa5)
(k 7 12 0xa5344f10a14c5a241461b5449a6b1d78a243ada21d69f6083ad221e3313ad02d10eb40956c18e8a15e90d15940956c1085306b20e69110d60a063ad1528c3224262954b88ea5d4ad108398d0252a85ab1909b957352d48e8eb9ab4502464791e2a15e91d0e6c327ca10ab9aa5e8eb454b09))))
(br 139
(k 7 12 0x46464bd464839c754b0911d8c97a64c4c7488ca95a20eafd64b0c0f71918c9d4354a26c631230d1fa9d64848be4e91fa48b25aa1d28ca94d509d31b2696af11d6891d2624754ad128632344bd26e47632a584826b3784a32a516a30c9b4baf5d22bc98a44c17cc0c8e9f2344e9029a053f090408e70940da31d3e54a23aa5262af3a42bc9152be5aad3)
(k 7 13 0x84b4c7ca325e850be45e8a52f5430914a609a30d95bac3e4749433592852bac869d2c38cc0c89a1a13a86a9438942d532632436c62f4f943450d3578c76063448c8e98eb544e63223a8108190a6d68c3612a569cbc424508c186c64242a598d421f491242a17cb544c5254ad214d9219a89d43450b5632c9578849f3251831d4660627c4f94a5ec24c1758476127ca94788a57cb55a707)))))))
(br 78
(br 143
(br 117
(k 7 12 0x1ad2f113eaa4b90b6919079a90288b44465215c8b57481fa348f1293a51a215038ca1c970c6435074451935a7da2a517228e4bc945052f03445d2bd07122416d3f114b852a5d7211a4094a88a5da2c308740c635091120719282469fa548e92e4c7253090314183c8454c4494a22fd3e88191a2ba6c8ca227e91981a1c7e92581a5da22328705b81a5d86c9)
(br 75
(br 97
(k 7 12 0x15d1d16eaea29fb032067e8a5474e30f0e64c4fe0d3252d9fa4fd431ce1f11087cc421e7198cd4b7829314857a4fd1910f39907310e62dc854ab921e2c64b10ca096e7e2248ca043f8db3181b2452a1a889fa4fc9f8788ca9606d1)
(br 104
(k 5 10 0x8eb5487a0626c7d89972c909f87854c76060c93a51a3890769c8483c4487c767ea5)
(br 90
(k 3 5 0x4642de3af13a4b9)
(br 125
(k 5 7 0xa910f8e8b766bc416f315295e4551d66ba45b87e9a73f528d31a66b1fa699cd7ab9)
(k 7 11 0x2a4335d25cadc43d0374b5421f1198b243357a19ab71a640d36d57885b93f3f15e27e3b0f3c55222287c74af029cfe222a4b727e1ecd7489090fa0af57243c1e4a70327f1316e7eae4469fa28a7d54abd93250fd648c91d264c34898b727c1f55ec9a2c44326268ebf67e2e4e917254e2345173213f5a605298573191d226d922dca5324bd8ccc4142458cc760717)))))
(br 87
(k 6 10 0x3c4a390340ba48bb0c3e8449fd860fb473388f081a298698a0e2e26c7f07d9898e0e30c318da7d2342991a206789f4c73511319186fd43b24868c38c8890c67d6484c506478c71721dd2a5)
(br 105
(k 6 11 0x66a0ef122ee9083c642231750cc536222a166849c1c15d27175caf49f172688d523a9b1315ca3a9327e2ea50e9528f114ae9668570fb1d0d68ea9e39a3d72b7)
(br 129
(k 7 13 0x2f41848cb450ec929445d7a26c3f4fa465a287648d152d3c788a5505d222468a9652cd013d3643923072942dc8750ad6322dde211943a95a31d0a96697226c48cc2b95e8e908299c873ea2eb9232d15281fcfa68a1c13e2e294fa68a6d921cc4d94c7490508f39d05726110e338e6749927d5bcc44f96e3f89895c8ca6a8714a21c1b51e7398add72295a203ecc56e7f11216d3136a1d92c3)
(k 7 10 0x20ed50d1464e94396f1d10e3a56ecd1a2889921318ab256ec32ce152c34f84db245c85aa2536bd28e2d5060fcd14da942a59a4d5722e4e923a89b454a9f338a524c54a325c8b95283c4fb3164a6c9f8386d29474b341b592c3152295d25c8a52d86d33874b3464b0cff3f052a3d726183edd2a5334b933a7d6f0f))))))
(br 153
(br 131
(br 104
(k 6 8 0x9323275a7c7a99a464c927dd68d14a15d563ad3ea926a3362210f2f3ad926a9fc17d26485114650ed3)
(br 100
(k 7 9 0x43abc578af5496e14a531f5362a25b9f4ff310ab398835784095c98b553604f116ca1423ec0e82735b834adc871428105095eca4fe826acc4ff0915215d363f85c95c438af038c887142485253e9fd6eeb)
(k 7 11 0xad16e4fc44a52f44db542ddd6668d39885ecc4eb8c85056e810571a4febd84a844c55e759355654a27c1fcd228536bd25e4fa96120a12ba6c46a94848fab704495d362355eab1d69f88aa44989321e824f85720c9f262935e88cd4482c848c8933485b19d3f3152ae46a841926bd5c89b10e5e9567f0b95eb4cb76691924b111728caf44d9358cb5612f1)))
(br 139
(br 87
(k 6 8 0x22a4651298aa420d52c308174b548c90d4655220c7311aab21dd2a521a294898c85094c9b2a662c9)
(br 105
(k 6 8 0x26224dd2a51d2cd086a331d4c526b903454b0d8e852c359a2e42859b1198a1c668a58e88cc341a48d52c46629b)
(br 129
(k 7 9 0x17a30d3152c244091a2ab2952b447a84daf4a5356122a42ad9a8d0e6b70b6504c927a6e62e91364398626e4608127a6c5596e732ae8730d4a30c5e99252a6c1925e95cb7879cc30d6e2acbd324a5172b74d93e6319)
(k 7 10 0x16e2a506c30ae9b0a58c9ea1d261a9474a4ce214b193d42963a295eae9468f52329891a40a24345311b98623298a3c7ea55488ea4c8d0e946a945e8da3a512444c98a95d36424c914b190da52ba56e73))))
(br 155
(br 117
(k 6 9 0x74c75295b8d13a54b0d1521432b8c9d30516ea08b78e8b761c241f6a24954130e12252b70d194a961a0a92e6522e4a182adca510e3384530cd13fb263303)
(br 82
(k 6 10 0x7a9a220aa9234b774c742a4d126286ca5114fc6410da8c2433cc64621b091a2f521aa19fb319490d11a5b90ee98887326c772dc889a2184d198a1c4c486c44cec38cc0cd3)
(k 7 12 0x34c7f1a2284c93f9a68705bc74c986a0a3c61216e730fe4d85cc756ef187892c245e9024656e64cc43447f438b94dc8e066d1aa136575e881cc4cd469034746ac2556344f142503445194f91d424cd212889fa0c3318cc0cd343911040c24d10d240bc4c9878c98189b2067f28698aa6232508f2533181c658689)))
(br 135
(k 7 11 0x2e4d13245e8d125ee9529c44097a20b1d4bc9f52aa4748f533474a95a28d34c57874bd430d37310789532561cfcce2f4cd126b913164abc749fa548698c8d146a94ef4721a11d3a93eb9172c30a09e2416629f5c8b932586518a850c245eae461b240e6bd849415ca3ae90e64d9255049f5c847ae63a3252561bc4da43454c6423e3223c9f98ae41cd1e0fa733bba54ab7)
(k 6 10 0xeb24a86a320d5749f7094d5193f82e494b454b0d1d25cc15a68711a212f5152e92af19758a92944650d54b255e2a4f119ad12f475b24fe77)))))
(br 138
(br 139
(k 7 12 0x32474a126d16e46937210c3549093691d3d6434b0469935b9086494aa90e26d0e946a4446c86963541c5d2a5212234751b662c9ababc5c9d24c592424c9172f5262e9ab86b48c0c334af262f55484756f292f490a62a55c85cc950d2522bc636a81cd874386cc59227c27e228e9d466a344fa3a46a94c9064a8f3146b55d30f13154843e6290a944853152b55d211d90a9572d3)
(br 131
(k 7 12 0xa916eb93541260a6b734e62b95e8f16a8d311a89046a859a51d3f9889f3eaa6222331320687cc42345c98d4298bad93250a554849af490a62a55c8d5788af64bec9593e256871529fab8c9354a5578911fc6acad2f8182e66abd232a528297b25d709)
(br 135
(br 97
(k 6 8 0xf12e4c9172548c9318af4717250c78a227f51d52971113c552262a50f11b51e755c82464a90a62952e592b7)
(k 7 12 0xf13d494a3a4754a1fcd36aba5411523a51a3545caf4c91528d4b9111e21dc63578af2e4aec90b936889284b92baf4548af64a346695ed5a38a917ab9324548bd489729f1d67a8e966a356f250a508d5794ac93b8509d25ca4c54a952e2f4c91d264a347491978b54749925c95e8e3d49488da3cc42e6829aa534f1731d0ee244b94fced6efb))
(k 6 8 0x324fe2aca5212c9578bd11984a94c9759dc3251a30cd521243586c93f9253c4a12e5a6870d52f4c9928c92821fe6278aa5862947f14a3f913295535713e5e99252bae1297))))
(br 135
(br 91
(k 6 10 0x30e32a91d646486a5d86c924a504c3869f6b919a7594ae90325865cc0c5ca7d2e324618ee4fae4308c93e96ae97595c4c5521f6691f6a55c8cd74c7466986f1)
(br 75
(k 7 10 0x262e910d3a54ad11867f1d22e58624ae964a6c92a626489f5c88d1fda3350c318592295a22bca5748c378c64295861c53e42592fd1a2204fa21b173ecd15287d232759ad3e435314ed3751c8190d9f9fd86a9)
(br 139
(k 6 9 0x1368cd6c579a72309b13e61aa4b630cc9152ab399a63255e891fa549a63f468b4e1a22242b4434c35d5d52474afa5a263223b1923a66b4dd2a5)
(k 7 13 0x187030b669a7ceb112758a907d57b24c747232224fe324a54d8214894c46b689748110d464d6a54f8c31a2465869f192eb1064d86b4fa966e186894c44d8a919254c34e95793178cfc618e95298e8e6710d649d26897256c7f1a6932120cd3faada3570cd5589a9fa46c955f47988244b669a7c2a6123eca957aad121a23e8d6a91193a55ec9759093ec464d6a3b454a77))))
(br 139
(br 129
(k 6 11 0xfd55cabcc4234b72a68a5a9fa29452ae42354ad17a87aa3a9716430cafa28918ea3d318c8295eb572d5d35b10e123312f8d313ce946512244fd3a4a88eeabc654a3f52e6b)
(k 7 11 0x2a488d145bad430d455496f092127a986898e94696f2116e618c3648619198ea94c95cbf4444e99885291a40aa5ea26c61aa47abf5063f63b3f0a57aa324c523294c93e8c92961a74898d1c86b25231d264952fb9f8529c51921a3d5d28d1114b956648f54354aa9a5abc3a50d668fd8e9119884863ab90b59fa42e9262a29190d6fb8eb454ad3))
(br 155
(k 7 12 0x2d4d14696f211525bc24fd0c31ac7f86a133f0b92d4d12961a34622d324a688fd0b7324fe7ec94488fed19892514ab5345ea0ae9b21c9116eb516e16e97649aa7f848549127f084a253192cd51961c0c5c95210d61ae48ec245aba484a06d15283a4d130e3303232fd25e618af096490517254c35090c3ad84655264b0cfe30cc92e49296ae92bc0d6eeb)
(k 7 10 0x86a334711a54a32c91f684a243ba94439254494b0307d91968a950ed311952919648d34650e4168eeb0b5324d14691314b093890544d091a28d1fea20c992c24556ae75c4cab8ff0d54a32242fb11952b45a697)))))))
(br 138
(br 63
(br 131
(k 7 10 0x233095089b1d48d54b2413154a6c4fd43095e854c24af64bc40b784af5222324fe1266af54247582284f51334fd4309648669117accc4c50999cac99a5f030c984a3a2f51d17a4523450b26633f54aac5055a122ad7895906357c654213150abd92d5)
(br 91
(k 5 9 0x30c3e50d54b340faa97a8a110d3eaa5d63a40a28d929d23d4fb7caa59a1f6868ad78aa5870f)
(br 163
(k 6 10 0xfb899eac10f13e87d236627aaa411a77609d223552cd0a9559e2bd0a97a9d61d27aa1b331524351b2557b242859a1f28ca8450b255ed515e5684693164c3499a1eab10f4bbc552c3)
(k 7 10 0x60aac469aaad0936a992a11ab1f109649aa3555a212c91923261a78b0d5232450b54c38f864c949fb0e1e970f1548ad2857a244c119a84a84a90c124cee7d9870f5581f6f942522ad27e818a0abcc6a16a850c243d552c30869dd22468d550abd9357))))
(br 73
(k 7 11 0x13c770c92e537172dc3a4b93b8e90bd4dae62e3a48e87d7cae56ecd0286332b848c9212d5256b9838e93d46088d64c346494a5bae62e212d51aa6487da94d590ae43261a6aa34869e21f3215cade7e2b4a518264c3448bc46694ad50d51925eadef2b987a5c5683c92e8bba54a434f10cd3c92ed550898a94a09e28522e354f22f4a54bc8450898a826a9850a294d53cc3d72d3)
(br 105
(k 6 8 0xeb2b4cd19a84897119ac9f29b5caf48b8fb21d1e1071741c875ca94568cd50898a6d721f68bc3c98ccd4ad5)
(br 75
(k 5 7 0x26cc92f46aa34425e2233096a8a946483a2e16df7355ca7c6497a26d7251d112e487bc552c3)
(br 87
(k 6 10 0x3e62e9b23446b042e911414f93e91741e3a11198c3d1aa914745c4c5118baacf154b0c87a2e3a4a3a2ea94790f28e43e631741d56a51f652861494fb30e324d9314a51ac9)
(k 7 13 0xa9494871723049143c7c445523e45cb263e1929b3045594a61aa4244a16ab35d3171368e9aa5c8b9356130719211747a945ca7ce227cc332483972bd4d85ca7c4daad821825ccd45ca6d9a1314d99b290faf1246b9262bd17a5c83bd1e2645cfb8eaac1dd0799833a3cab7d855ba62ea50f151ccec354c3c2b6322f5363a45eae59a17217b25879dc52c1d52eb))))))
(br 143
(br 68
(br 75
(br 97
(k 6 8 0x1d288ad47ca0a4d63a474bd8c85b43c8ec0d36b90f94a4ca3448d399721ce2240d0f1d63f92c3a63a55df28896d02a9)
(k 7 13 0xf944415d422068795d53311d66123a66a271707354bec88a263a51175ad47e8f91a7218b88ca42d37dae43f57211351502af206b98b8b968b24688fd21e7ec74cd5088cae55a464fd1198b8d17ec756ad51a67e85cbacfd359133acc22e5138b91308cd8cd64fcb6b97d8548eb445fa5b172759ada29f))
(br 87
(k 6 10 0xb5a399c870de1ec6985b549be2e1f4b51f274becce43a043e4e92a62e8f0574d84d9fab999846a064a234fd7d813d373928b038bb242b4cd3250e3e4c92a62ec3)
(br 105
(k 7 9 0x1333ae22a9098a152654925263174dae43c59a24c2d632416629b5cb545e8bd549d61a30f45d0566a7c545fa9099a40d11988733548ca42b9119415726893e0e11154ccc839fa82a22b513efb29e2366275866c15364fb44cea5)
(br 117
(k 6 10 0x9b07ccdd7aa927c2d4b94d8a16488eb442325cbf672b5528d14f99c32606608f9668889fa3a4d13e606a55aa1c68864c657307)
(br 129
(k 7 10 0x152bd32423c7ca0e731f26899d52a514a2951e2f5362950e2f53153c82b049aa453eb91421f29b5e8b922ea922ec14f88cc5c8ba44143198b90eb515248b454b1d1e2308d5414f93e8285aae91aaf1928e912d48be62e4c4a4c744dca5a2cd1315489f8b8ad2d50ec3)
(k 7 11 0x2f4d514254c743560ecd15288b0cb3854ae4cd09abe51154b0d3e1fc324ae3264a5aa6c9f838a91525a97264a6c7d8319cc31aa56a26da2a50d542868cd5e22e5822e4a53ec475364d57252b447d5488e8f14c66ad166a7ccf0f))))))
(br 105
(k 7 11 0x1aa78a8441d423456a9b1aa74823307444e74523b2909f9cc978ec35a2a509778894a1aa5688a122ea574b34489173d8730a126d7b3110b1d838792147310b1d0f24290f484e7075284894b452c61a3059dc843468a8ebf52eb9)
(k 7 12 0xb7474cd03e54a5c9ce0e244b91d25c9f2cd5bc3c19a5cced134f8811823351d295a264c34649a2d52261f2ad0d2a11a2b766bc4528f93055a3545bbc542094d04f18eadc4451d38a95a273089cd6423463a434f94756e44d1d7eae67e97)))
(br 135
(k 6 10 0x528f1569824959a699dc52972668cd1334dae4b519aad1d24c6661c4918ea94e7170b92d4cd7cadc3ea327e909334912327eae55a5a8e91fab90ee2331d8b9cd4a244ad324569d2cd2e56e97)
(k 7 11 0x3044690d44d095694a2356aa8a321cc5295a3d5134751a8c88ea948eae5fa4247cae4244d15a9731d5bd2e2e9705cc347aa1b0912242b4468a5d4a2d4ad12226285244976885dc974fda31d39a94434fd21b333e44b90b1d52ae62ed3))))))))
(br 91
(br 143
(br 102
(br 120
(br 124
(k 5 8 0x459f62ae5b4caec20440e7a995d926ad07387ae42561e459f64c666c5)
(br 131
(k 5 8 0x17262cd45c94525aad2e4d14cc14488f22b533110fe4b8fb1d85a64a98ae44ace4a22665aed)
(br 89
(k 5 8 0x3143b58a56ca44a5114a98a569e443d035ea0a10e41c0ddab9105499dad1)
(br 75
(k 6 9 0x10d0ad4cc4434468c761a2649b2b6223b6173f145749455685681ca65a3451a2ed828d386a2c3b52a3b5720fe995690d415a29f)
(k 7 10 0x9524ae92e4176e940a6cad0fe2b57611e2b4debb11d6895a7f9b8938788ec2d1169a6449456d04d11a25cbb49aa3a136b9769b6060f2ad13ab982cc43f95e5d8b9282346a2998e8e907f9fb145da669b2b6222b4b9176d18283fa742d93a9f878b1a7c9d264a0a4a4c8e9264c536a6c4fa0a4cab45684d9bc5f4cb460723)))))
(br 104
(k 6 10 0x3ec5287f59c3c20e993fb4c7d92e06d4c95b1141425e768ec35a693222949114144bca55a20a46c8c88a461fe0ed310545d1e974caec12e9912eb9828b97d89711e23d2e9910547a95a6ed)
(br 116
(k 7 12 0x2747f9984ea6e06274bb4bc8c4b9f212f4122a4a5417c92e992992523ab0a429913a4c92f419e93f0d632a7c478512965214a4e94c949953e8da783e58a6d294974dc3c4e84e91e8d11e5cbe44e97315a781fe2a87a64a511d48cf94c94a810f29d9e8bd081b0c74f932bec2453e0ca93549231292832185a2297173154c91d44494a82889025f0fb3f94190a22974e8fb12abb12e47a754ad3)
(br 92
(k 6 9 0x10d454f912e4766213e9909d4bd064228298b15f30f0977685e8ca9d909f2fb2827c93312e25d3b4540c3c9073ebb66225c4ba76430512b09790a6482ab52625c1460b311163ec853ad3)
(k 7 11 0xc515a970de13e95cce1b050455073fa564a12e9d5691541d8b0f045926504fe7320492a755ad3056a5e7e9992721b338292527e13b07a2883a76670d28a51445ccd3aad6989512a839154a493274cb25166499614eab61ea9047a6453e1e7da045849b87a4c7daed2a4a48124c40aed5a20440bec9495a4f93611e409fc734cc3d8af9)))))
(br 116
(br 82
(k 7 11 0x1271513460b030a94fa070f1617d96a0e68f68b4c878735a80ce8d68cdcfb1221ccf240c3d1642c8d1034589142d1d39b45a6a70a19b88b6985acec8cc761a23a754a53d40aec27e0a0e28f8c898c142057b194b84d9a43ecbf0b1f6538fa9f3c91a435052529113b86a1e43c6b25e17210bb2be7693c456a9d)
(br 92
(k 7 9 0x8783e4cb0f45854c8c8ec55a6514a2cf4a2cad2e9309f4761e136c98191514f26e1ef9458f93ecf1122c957b148ea0a649233ec1f51e19526d32f8bd14222de31d22a40d0e4553145b24da504f14147d916bd22e3e8959366945b248e832a2c6d9e92124f4195a652e9d)
(br 97
(k 6 8 0x970fe4595e1fd2ec91f2119a2a1a7f4baa47c88cc0c1ce8b2b2a2a09d52eb50f94588ab24fb5783ebe56ac5)
(br 87
(k 7 9 0x7da1a78c548ab24869f2b511e3e87d508f954aec1053eb26622347f3262a2347d204515313eb243e8c926469a2ad52e9d21e2068d3c44e88d27606c943e623ec88bc47891a4eb262a25421f3146a05f2c5)
(k 7 12 0x44443d032759246417d3ac988cc424b112d4c985a5c9aa22274f164c548a8b51925e96abb116649415356a9d4b85db247c9762071943c94bc4c948b144b976bd2467888d8790f25d7a22e3ea5d929d98a6c5d93a2ec50a5da224687a745e86d2541bcdabd7886d50aec45d3a255a2974d8f90ea49a5c24ca73692ed11f68ab15231d)))))
(br 130
(br 92
(br 78
(k 7 13 0x1670f2aea293350c648790f5994520f338cd0434c4593e9596d45186fd938ed0714bb0e060a28b0a2c3878671165113e45af667311454edf6998fb8593e49e822863ea5d872110f40d3249d3376933095a0a630f48516f1)
(k 7 10 0x43cd32bc4749f3e4a0a3a1e53f270f21e68a4ac3d16282858d14fc84fd13e4c94545c3d2e344ad264568992b48b4112f0b12f1d69a4ca09e298931819313c5072964e3f434498984fb451313e8b60f3317ec9d2e254509e2989d4989f55eed))
(br 82
(k 6 9 0x40c972bc436064faee32a1034c974e9c4958caa45dbe4879a61864fa5c4fb4dda23ab511a4590a39b4d4ed1)
(br 97
(k 6 9 0x49d6651438a752e465f245497889454a44ba7662a912e90a222a5458ca1a3b447a5ca90a25492e2065125cfa9d98b2426e949fc8b5492ed1)
(k 7 11 0x4cbc450be45a8594b883aec974cb4493a0640cf13253a16a56bc4d132464a3af9458f11318ca84869e21b662d132498be5760f2f123af90f14c5dac90c2788ae93881d0576d14ba6c7c83e4fa1f4f1a2ab532464f9508788ad8a9f27f12a28a65256321e27ca2d5abb21a25d458c87d98a7552284989f50b3e592af))))
(br 144
(br 147
(br 92
(k 6 10 0x10f04f995f68b16383b4c7d87daf53e494fb8588aab48caf682971198aa0e43cfb34c43e4a7d90f4551941e82975e8d34654a29a974c51541d929d)
(k 7 10 0x1a6ad1a6878a59b8bd8ca8425e162648d1229d8389b5e88b25c76abc889da117153b51a85a455af11320d26188843d22b39494a3c4fb34ca52229776b440ed4ba6c2ccfe4990753a45a212e9d50868c453114154d3b073e84ea5c41d0b5391510e3fc1d3a911da53887c544f4da974eb0d2ac9))
(br 152
(k 6 8 0x15eed1764daf45ebc41a6fb76b4434d4a27c9d5eae46195e2ecb91761f53aaf8384ea6c4eb0e1ec91e23c50f53856a33533c576f9)
(k 7 12 0xd139c3c13a7d13a95649a29701769983ab5e213a3ea5d92af1a658d2e3ec39c3cd31a68788f8c90f9fa0e3ed195287d9e57a45cc34fc87d3592974eae41424ca752e28422c874ca2af156897274652844b9f5922d43e90f25d2ac912ed161861ab4b50bb40a1aa10e669b454a43cd310da09a687a5c1e33f4b9a627c4b8d74112ec387a75733b)))
(br 158
(br 92
(br 105
(k 5 9 0x107294117a29fa6b4b8c94747d2651e0264a30fa0a3a6b45a742892e2334112e40c2cf24752a93)
(br 135
(k 6 10 0x3145993e45a4c5ea065985b4fa745791d23a670de3eabc8e9323c5f23c5928b6287892f1d3253a11d78a2d26950973c4c91e2f945941097a0ca53113145b24648998ebc53a6b)
(k 7 9 0x46483bc462a4e3e527649073e52778a2c628ed2754223a9893145bb48ea75e303087629da21c4a9f323508693e5923b4f91da7ca55e2af0f13268a7e8c90992f60719103458869ad32f1192fd4e885a1a7eb251912728926868938593112a6781bc5da97)))
(br 100
(k 7 10 0x1670f1e3151e307232a2a6e789a4599294ac2c839074550b4b85d9e2f91f28a9e222d2f0f98a6c4c5451f69d3c50d349f2af08a893995669110f8aa74fe4552708aa558a4553b0f45886c54f95783f9da951314aa752ec3)
(br 104
(k 6 9 0x1da971e294a32912523ec789a70376cc44bb0c789a61ad2e232974a8951572452e8750840c951acd2975ac745a91969843e5249d0f40e32b521a8eb4d4e20686a5c42d0d35b4ddaa5)
(k 7 11 0x12717b31131a9a1aa51224390d35c7443d8a18640b14b0a6ea18e85d90f62a042eea6a198be44ca322b6521da9aa83074545e9da9717a40dda174ad2f5f3314d92310e21ce25092a972f63a25c7cb1442d327cab481a1e4ba3a28469769327ca555ef1))))
(k 7 9 0xa134c7d9a72924e2652357830d3aa94bc44172c55787ec8e6248cfb26eb58ebe42e5fa888fb2d45da5e3ad11f24b90334c76a5d7240c4ea5d864a51509d4bc464ec91f26892944494bb41d55268c75221b47c99c8b1f28eaec344ce974d841e1ac91274588ac9d2eed3e4458d14bc75724a51d23a2e5db0d12f1118a4ea22245db0724e98a3a3b523153e55ef1))))))
(br 135
(br 98
(br 116
(br 117
(k 7 9 0x8134ca44eaf43353219a812f53b412522f6622659af92527cad492aca0fa40a6c99276824c5f2c9232928a1c74a0a3a5051747cc6c24b4458ef251f257683191671d9b87914415e77989c422eba3c99a8108b29e6226c779293b0ef4b8ca46528d)
(br 124
(k 6 7 0x2e4918b999a6c91ad48e881948649f430a5440a528d98abc49898abd0214457a0498936794a88ecdd312621e50329469292468ea527f081949cd32cd)
(br 89
(k 6 9 0xf24a498a4a94d051d45ae44e892a527946b34212f18893264888a7498bc4a787fae99b294687d9941fd3a94a363a91)
(k 7 11 0x1327f1eab511a3c53e910d217298a75922e4cd1231d4c89d29e3b93e3c52998a44b09174954f88a62cd12938abd1a2229911aaf13e262a793f2946a44a3152625792d7a92566829a9f78a448593a811225793f23d377a88f66a36222e440a6c3c5364c5729d5e89111a5ca74479154eabd926d))))
(br 102
(k 6 10 0x874f46c542ad498abd41cd1b0720f09282476622448112226e830d94ae42228191a624c60e2e4817dbe4103259a8349032588823522b3949f2f1)
(br 158
(br 60
(k 6 11 0x913ac117195e8b394ae42cd2215d49e83074c8a10912e56675a0f415ec242e483c257af10f18393626a5768307848a0a748b5c82768325758b33c478966fb61b24619d6f9)
(k 7 10 0x75be447529465861f283d04b584a6475a844e907399ea0d21a447986829d75859a6475881146629d61b24649320f13b8613c516c94eae4788a109159ae63a20f094c8989423ed024c5e2af7c838d049b2e4426ca7cbac45b0c368d22ce1622c4649e8f22a14ca27f61a459295))
(k 7 12 0x2bac91921f2f145ae4324f95abac7c97223c8b6488b8cb0c7887e9d6320d24fc9cc38893329e3a2336550453b0d9291088a3b19509114a5e24757246499c1df2af107495e28c883b24f909895a83cccd2911f2738494d4a441cbd4ed057213b4109d98b2486c245c89aab523193e5d605364915534b320647a75e23c55b251d64a5667cc658679))))
(br 83
(br 116
(k 7 10 0x5a9534f7c9151525abe4e6f5046b262a23494b4446b256628e9bbd5f2910bd2d5f29b1194a450c748d488794e8534e6910e68f3e48d5a846b4494a0516a51024e85ed056a2750d8a8514447124652eb)
(br 130
(k 4 6 0x3c498be4c91f2a53ac83929528a9619d70d)
(br 144
(k 6 10 0xad07352c65250a15e884a84d152869a949a927a0a3b074c89121461bc5f23e50720e7c9cc93a449b0b33e93ac364cf4568a53ae1b291220fb43522ad4c9424649b30d9315)
(br 158
(k 7 11 0xf90e66194a99212a108522d4ad11f241cf93e9ea61b24264a1849e21e2917c88c916a56893120f093e42ce4e859f29126c8a86559b0d929514a0eb5694a91286122f5e26891541d311073e8e70926c194f159b0d92424eb0f156b0df279)
(k 7 11 0x41d294542825ea2c9f83a53092944953a8c886aa652eb24a22af1569a215aeb2cca58cb0c6489126e0e2449b30df222d4a444f132496be4a5858f11f278aa4859361fd86c98a8a913161b241fd8606348b0d92b311d54baca5949093244093e4a5158ea44a530c94bae9695)))))
(br 78
(br 148
(br 116
(k 7 10 0x2bc4c69ecd069122651e69eb919228a98b25361a4c927a995c9170f19ea659a9712e3c8692359ab312118479a08794f840b4c2b9e41366192a341e48d3ba9e99669370fa4088b40caf412628d649450ae7d222692456aeb09b5a91a4fa3a465114849120616a5)
(k 7 11 0x1869532478ab42cc9f3cae449c2652e52cdd73211222b5e264cf42b5865c875b24f12e67a3c47585157986a90eab903fbac9761b252a2048d2644cc24b90b356bc59b2515a0f273488cd0cda09e5520ba504d32114447642829c43aceed30774f9e5720af26cae46cc4c364c342cd86186a97594a5c84c4c23cae4f19e857986a91d612315159514913fbad86c91923aae52b19))
(br 138
(br 116
(k 6 10 0x4ca4a98a3aeb13246abc133618e899933434c52588b34284f14c4991594c5e2698e8265e33d4c60ab90b990a221dd223ec4ba64e23ea949ea9e4d95e4f5d6544aca7b0b5c8579724dbc662c9)
(br 120
(k 6 10 0x1192b4c913164a6c1f6a94aabc2655ac31194c9923243b91e14d1935a64458ee47877359a64213efb09e3bb24f22832522d1d4aa0ab9)
(k 7 11 0x12506b1f48f66bd483a32a119a335ea41498b360e2829ad2e32a92821e66a0c3ac9e4bd1431d12b059887927c4b91e8e9a47d986a50d61f48f69842a326b1c47d23d2e9990ae411e7da6291088d3e4ac34a89524aeb5093108f98a42c38683c92b410d63ca1b3124a86a1661c8572c9)))
(br 133
(k 7 9 0x3c45351d9ec249e9732124e33622f52128885cc5e4219b119b8a119b114856725090c5d1e1595cc854a17230de281cf52159c642e49b8e93f13f45ce7374b84bae488a429293f8eb35664641dd031d23a4ce3311077a1a321dc8f9ec854ae9)
(k 7 15 0x1093c447a824fae50d0f22f57264817a8893cf250c94a5c36123245caf6321926188f5c91914256c249b2e4c33ccf464a55057884daf4c94443995e262bd4d973412628d047a7ef14d9731d749b44c99226c0fac92f4ee4fc24a093eb93c93126365213410c998c452a444f14c4b98289a97b090a24c6b2f124a2a6631166c1c436124c5720f3598c931445192344795646c75d2a5))))
(br 133
(br 58
(k 7 12 0x59c94f523b193c47a8b325e4ac923278ae452b4428612167195c81ad73151428c9ea9705599c619fd22b36489712efb7888ca94b368cf50511d689117ab34334f18e89112947522b92a488a52cd8a88ea52cd0c94752933929474fe915988c8cd8accc536228a88123e7b270d12055248c744896a66ca54a51d2949c9fa069391739cdd2ee9)
(br 73
(k 7 9 0x91242b91e25cb348484bcf45992f215c89912e59aa44b966b966c940859ebe4b325d731916a5485a92ac912eb99e88124b1109996be59af51521f57223ab94a59a19b334a5f24b8912e49093d93a4a94b3566e9)
(k 7 11 0xf93c4d11e268915649f33d1423e55a68c84788812b5f268b344f4cd9b9293262a29e9130c549a2cd59c94475221f295579153e4649523c55ab361c6434532204649a222a59b267a8f4a84fd33093449bbe59af514d454a6c251d48847c95271f249d2f377a91d45490a52f95788124292aac50e422667af10489a2b39289f9a2b38ecdc6885992f371f259d3d223e4974cca59ae9)))
(br 138
(br 73
(k 7 15 0x494f588a64f93c42329178af474936758911230d7ab244a474c35d644423d1ae97aaa4584f554824556f57c8469f253d1749543889e488aa4869569114f55a1a94a65d2cd1924c6522b47d09722e7a6b192053a7c9422caf07167195e9e41f4f3051a645a544957a1567325d32cda08cd0fa83c143caf53e53cf512b0725282875509e2e98e87d04593247d0e42f512b19129a7bedf2b9)
(k 7 10 0x993e43e499578910fb436b29961bc4465e2bd23a1950d619f2828f51f49f15e759ea8d3e42cd3f559e31d74aa4389424a9d24141dc6d46ba55e1d28d75874c35ea0914861a9561b2411f253d55209924556f57c888aa4929f62ae9e9128e55a1a94a65d2cd))
(k 7 11 0x4941029575c650d04da449975ba48292aa907d7588c85774bad1ac910d3ee12ad21a4aa7a74845a5c86a7a3ee42749a6821e41d4f2912a4974f8978e8953ec2629ea5cfae97cae44b8b9758eb1734f59921212b3868759667912e27cf2b90fa599363b89b1dc7d2ce9e9112e25dd67ca65d2cd))))))
(br 131
(br 87
(br 98
(k 7 12 0x2227d235929d10b78992911d61724e9847c9daf11ceb21cc85a667596d021db4b123ac9fcc6a103f8de5ace440957191db0950846933559f64756a817c88691a96c4442d22ed27af97893313324e4767e5ba0aac474dea112576bc572951f63ed72444f92e5e2cd)
(br 93
(k 7 9 0x40c455a9906582aa4444fa21d5a54942069909f5929d066a5e22508a12349da8e16c32c6667055492142c90a35930d13a4683fa555227634e7e7f1322a51b4526321569312130d3ec48d2156a1a92a659af1)
(br 118
(k 6 11 0x2d4156953350588a640ff2756898a4ead48bc4318f14aa0aa11312461a3e86350a0ac9141998da859333ec9894b49d227587d936671927e42d22f14a99a09f8cccc5053199c9e0ab9)
(br 78
(k 7 10 0x5c9926d2443250e82bac4c8995c8b9285932120a1f556325a67d9fc2b43ea1b114c8954154241552415721dd050b62991a8764ccc7899a3c4c990890b4d05324fa3c455ccc326561f4b59fa66d386895096464b92da1d42464f10c993c85f70b)
(k 6 10 0xc919254942ab13f4c95264bc48c9f23ec9fa4e99788a13e44f64ef15a8f11e30554905648d32a4829a67dbe443532f1668a120a41666b919b1121a50b243365a27aa193bc4eb0b)))))
(br 79
(br 117
(k 5 7 0x4360a8ca644650d82aa486a8424e509e5da0a193bb60ab9)
(br 147
(k 7 11 0x314a12a433505859dad11053ec66aee669e848b461662a044849120a7d33532414cd54a740f2fb4151611590a4d2eb90769c49505f76a8476b44c54887924d0b3141e4934bbb5722b4b90ad4c90568c2c35bb45cb159af1)
(k 6 10 0x2444c50d3460a24641cede2cd1e23c4b97698a8b1364a8495da244b962bc59b0329619af19f848c56769714a3459a3d4a53349b9b87d33482aa53a3344ba7e5f26e1a12a4958a68b35e2bb)))
(br 63
(br 102
(k 7 11 0x25a82ab44e93f559f425d7685c3455b14315567d9a70922a2ad0b20b1588aa41f6ad9097623afb132ab62be43ecd34c8952669fa0a7d91153d3f69a661604dd0b3ec451d4caaddad1095b7895ac84bbe43e55a1239ebe52a995d82773f4cc344cb46161a3270992352b257689d2458af1)
(br 130
(k 4 6 0x8690d46542474869f55227592eb)
(br 144
(k 7 13 0x2856b3f176d1064a76664dd330e68694264cfd770910d5d9a2f513a2f454cf5aa8fa7dab53222a85ab5e22048d26440a3ab510b48af54208d266a2bb12278c2da227425566275429127a42d3a7d64c9c4c97a2648d13abd5083ea7592eb)
(br 158
(k 7 13 0x5ea3a9123aeb16a9a8b58e8b50fa7da1aad0bb49d6a55b16824647d876ab4c58c9a4b79034ce324ce2a2d4ab93d051d488456a64cd274ae829924e54e32ed055c9e821f4eb9b8d6bd12a35c7543090d22861616f99a7f530c593d042f542629a612f117a424f562be48c8c5788b7ccc284d27ccfc2ccb7cae8213a7d284d3278490b454bb49c4a9333f7a89ba848c89784a75d6c9)
(k 7 11 0x3ad4311115045a0bb543093e4216ed93bc424e9fc4509509f215b330f234c9de2c508ea657613f8ea8447502869e299858a13ecab3c51d76b441f53a7cb243253a284d13250e22a2764ac93e4938d19fc7522475d695)))))
(br 159
(br 39
(k 7 13 0x3e48110d2ec2ed0ec5a59522ee42121a090d8eaec2455a4352aed10e24d22c58488eaeda2315f2b51ea549f223abb6887c89d90a4d72d30bb4d862a6ce631502242bb17685bd45da6e1a42cd3126975c8c51db311213e90d176c534c24a0933988d325e42b94eb2449a162ec2ee62c54d84f52e934ccbb848629db252671512e4ec857212eed3147caec2465a90c2d9af1)
(k 7 11 0x3e47a9d6c915a5e96af112e7598a1cceb25dda5d898b25090b985bc4f99e9e43b56a4e878972ed1e30b4b8528755cc2c5ca75a61f2b53444eb24f15da1c1cc613c4b5698b91925cc552e216ab3ac789929723a7899242d335cb4d3a1a2d328a4761ab5324f15dc84689f22e4d169834e669d3b4c513a4caede2cd1e269821a162d4d6973adda33464bad8a6f))
(k 7 10 0x859e50520a5a94264972eb14a509262664ce0ad1122c913d48bc54e13398ae48ab2466972f14eb4c688b54c843ad4a13253a21c4e932cd78aec278a1758b52447c9e2cd21264a32eb628b919a7323a3c59b031325099246572eb768f9172689e213da2a664f53b4c2d6222a632284c92e5da424c91231962bae9e6f)))))
(br 139
(br 87
(br 93
(k 6 10 0x4646295afb24a8694f8c9f61f223d2ef52230d3ed9a990ee479f63e5a6a911ea107d21a8d4c90d314a09f53a3ad311d71928642c9)
(br 98
(k 7 10 0xeb8ca12a10dab91d699b241851e45431a146150be424675c65421d7193ed72256b52e4a5a843f57240c6420672fb7ca547d899d04fb5cb34102eb468235337ca05563e56a11a91272f97d88f2e4811d68d1159988685a442462a40e6275a7592e9)
(br 78
(k 7 10 0x3ed5a992124cd0b8ca848694299b244a531699416492eb91095093312f294455212f1d3b572951325c90b6485aa64b97a8ed11e52c2e322e498b25f721123247251570d888919a711548fb262d35cb34484b54b94a40dd6295317d9212236913146b2464a3a94a62fb8a8529d6b526275b2432662ab1113bb4e6634c7d99315102264c947a5c485f68ca9616e9)
(k 5 7 0x2e48c9155ca54cd10d465325087da332164898bec43c6572ed))))
(br 79
(br 117
(k 6 9 0x9d252f5434263294eba494a7a4a53d49976434e996a5c748792548aba61aa113a748a914ee986b4c7693a4a4e95489d3b57319)
(k 7 11 0x13a62c8e323a4b97dc9c3e58a7482458a4eba63225453ba543030f57c952688f93459a2a4d1295f626d42bb2162e4cd76854bd4e9464858cd5da047d8a58c92942dd29d23276a161db1949ae64e1729d61a5c7488ca9452c242754ae9a788ca049d0919493ae9938a9344255260bf0b4eba44ec359ad3))
(br 71
(br 117
(br 100
(k 6 11 0x3b488aec5da64286822eca17cb143167a768a10c34e9428713d4cd3b217ea224f4c57cc6422a955dbd462898ccd3ae9)
(k 7 12 0x19af90c54eba4749265da32a90f54f519358b976976971197688aa54e954876c2434976a094b8ec64f962a844a4ed869ea4a4ed4f4f5848ed1424ac74c30d64e8875d82362286a665262d2c475433d8c89ba52a72327aaec584f510ea5c650252d1950b15f22224cd1a9d222469337ca9c848617cb15d2b5))
(br 93
(k 6 10 0x8cad4d11424753125da2649317ca6c25e33092426291118a94a42f95a9523ecb5132976884ca1c2d96a454da9564bd4222f54b8fb7c84ca5da2cd)
(k 7 11 0x3a56a8ca9457c838c8a764cc43a4f564c5413b313e6324d87cb15863ecc91923258b2316aa50a77a87ab24e9485f71593a2c6199a5c8ed29da27c853aac29e127cad5ea0a12364698a74a711a988797cb163214ab51223d5275aa9c459223e56ac52327a88ccce6246509509093d488a956a9d74c0c748b9324485863a4a0bd51993a651d0b9324da90c54748e99fc2d3a0c9929f68cc9dda97)))
(br 159
(br 116
(k 6 10 0x698da4bcdc26d6a649a64b95b14356d2e431ea6b1a7331924f54f69c2cbe9d09d244b54d864a44b5275d6c5)
(k 7 12 0xed314bb1721d6c92e5da3258afd186758c930ceb908a9176993159b11090a7ab9699d66289b15a62942eb5dbe431652081346525c93a5f177374b929274549a2bb2127cb156a10e4aa4cc50994392abb64bd42e4c92f926326164ddda1531d068c752685ae45c89368b35a6222689928714225da264a6d762d4a12a4cd1334a4ed1233d5ac2469ae5d70d))
(br 167
(k 7 12 0x232a53b42d5f28494aa70a1136819e8ad22a315f2990817ca950e0f97da659abb1761769b2858a18b193e42a4d340ba54eeb2628a9d22745393a27a9d8c9e4cd0c529d225a9154253ae97589d454ed0ed6888ac2d72870c9424b9a0852b44b98e88ca961629df33d0ed68b342454a244a12d5262347ca1694a44b55390b4eba5a65f)
(k 6 9 0x1313e440a1a435d22d67aeb2125c8b94352e17266cce621730d75bb41d29b1334dbe606434b9122434f27499a9b29dd6c514a285f22127cc84cd4d9370813cc65d6bb))))))
(br 116
(br 133
(br 138
(k 6 8 0x11a1a4b94eb245c96195c144b98a25d92f11e20b929d26c27aa7a2bc789b5332444a53a13ac9789fe9efb)
(k 7 11 0xf54f6ce2466e9f1525aa3caf1a62d45a92f053ec2d4ea4eb4d1e48436923374144ebed3e3ec38a0a7da755ea505cd9d3723d2e095669233708d66992fb3facc4192b4b84ad2ef511a4e89d90d55924844853a7ad05a60fe6d34c3aa5de244464839a3c973a93a91109b59fc84a7a7a84cc24da52ad66f3f))
(br 138
(k 7 10 0x5cb4c1fd3d8ebc44b88d276462a44ae669d6992d0f546ca495a9e9d648578ff432663fd3de31123253de26489f27573050c90912863a9d23a61bc4fe0fe8d0fec30bb1427fa7c751e2669107799a7494aec4a4f1459fd5e122c52e53efb)
(br 98
(k 6 9 0x9f122b31922cceb94c0c4c9222cdf67896b0916a324b5a3899a3427491a3a66c99887f11a64a748e91a4fa442ce9da087f46ad6461fc9d252a3a456711)
(br 93
(br 148
(k 4 6 0xb54e94b0323b0512e13ab534869b353f11)
(k 7 13 0x1030b9a5d53408b529a61066b452e5a9d51e284d307d579d6c9123a78f547ad53b111d7051233acfe2955e19a4de3b2320a2d606eb478988da40d0575a3c52abd3b331094451e4dc8295250911465034fc81bad328f07d4b9d616a992f4c92f95e9da09030b54ec24324a7ad53b1134850a3c8ca2282a753f5114a8184c93a5e96a97296124c4eb1a31d14268a7e0b3d))
(k 7 12 0x324b51725ac14344b54693f111321fd6a4654f2ba3ae9eb5888b5829197d888b24414fb3c9a64697c3b91617e07231052d48d478b557a942848d478919fc4946b8c8c9236628f8881e66e7f22246a3a8f82bae669d10341511648b511e2453ed35289d09164ca5662d45096a4a5a7111522329ea3d6a464a969c15d6a7)))))
(br 140
(br 130
(br 79
(k 5 8 0x2844c53a2762a4a5156194aa914ad1075d0498ccd3a3ad331434ec862a25c4bbaddab9)
(k 7 11 0x2d4455425c8a12e5d69d2828a91d4385092ea9325d64a42629564a75867f10e2ed311435da5d154d8a111a2863aa9325d614e454eb4eb24d1618ed1a2a75288ab4ceb282264c3133218a941484a1282bd99a74295164b8792829d25dd6ed5ca3c989f64c6661733176832aa4a1143315d8c913a3faa45066690ae62aaf))
(br 144
(k 6 10 0x8f4593f233aca526275a9c7594a5e8af4c4eb64aec5c94a2e45ca7d7a64c542acf18a850b25d6ed)
(br 158
(k 7 13 0x30cb31da9f0ab132b98a87f59d0459c7428475ae5da3acb364bf459859a3a9130cfe064a7453ace828ea445992ec31a2a5478f132478a2d5e12329122f14fbec2cde223cb35c9420f2a15d8b3539231e3294758b03)
(br 165
(k 7 12 0xa72ec4e9414a54e5d9e4529d6223312941de22eb4e8eb5d8fd445232cceb628aea7453a34fb176539925cbf6522f453a44eb8aa3c52972489231724ea94eb15a52973291e22f5731514a5c9d6ed3ca7c7698a13a76cc4a51924e9db1599823d420b71554a5576af)
(k 7 12 0x454a9aec5698a599153b542314b31daa1348a148c569431518a56942b3a79fc454a5398a1325d645481a74509a2ed698d15da3c47a6299a2a4cdda48d1562976af192316464b88f5994a07f27e6ea7c8c27622eb176a59984f9869d1671d0a52cd5a5753b1109f568b38ebec6195e528c33ed72fd949113f45ca9488badda274f12523b57278bee2a95)))))
(br 125
(br 138
(k 7 12 0x15a2c27aaa4912851e5843f9c4414fea92445860aa14e8569427f2bd570913a618c34795e122952ac4884ea458b29a79eac90f5479332453e42cb095b33578b0a7c9390ae4122952e51e2442b642b94f8c90c364b142b291768914cab4fe216911fc0fe9956c855ef1)
(br 132
(k 7 12 0x5ea0aa093f312942955a27cab1fe7aa70a54f92325d1e0d23ba3caf27d3abb0cd91b142e53e15e771729f528688d1829927f59c2c0ee7ea7a952e47ea7a90bd448b451e1a298944b31a6a51727e9229712e954f89893125e82295229d2ecc5578569a29715268992b3192344ad82cc4ff29)
(k 6 9 0x2e53f211a2a51e29081528d66b44c93facc187316489891d27d27291670b3b5721527f2eced0931fd6652ca5a305)))
(br 122
(k 7 12 0x122d385ae433576504295a65acf4cd85b44858cd9485da34d32d4559233ad6a95047ad53a948ab8ac8422ad32ae823ac9491e55c551acd4c84551b2321652e52b5246689238aa16cd54c441fc4fc86aa33682244b98a81fcd285d548597a4c8933157341558a7245216990b0ae348994b94b2927e2069b3d5ac245da7a2ee222648d8a85dcf494c4429d1f150da8a87f59c2d2ac9)
(br 146
(k 7 13 0x78b34a08a778cf423dd60d3689426d11e326a29714b5088f64bad761e269264c9628f1137509e26915a244eb509e27929275a65db1116a34cc92d57614b50993119985e9a664a5c649e2b39ec24143378497211e5ca5c478feab325670b0d31e419a8f698ad25aa0b3556990cd6983fb3556a98885ea861234d722432b53c9891e6289550a745092aab12185ae59232456876a452a90c45e315)
(k 6 10 0x11e66c4498c144fe133d11e48505398829433719aab3f89323da61a63aa3d4a1567f59c2c34ca5858d308f5292f370994b84b9e59aab888a54c60aed))))))))))
(br 87
(br 131
(br 100
(br 67
(br 98
(k 7 11 0x7f78a9c5c89fa126129b150c74b868b347c4bc97d2e4aa778a445c909868b93190d10aed40a849f89e1f47894491186ba14f152b3190ef25a385329c7d98931444919f73b27288a849a9591f74dbb8b514c7da987d1dceba0c94d2505111a4914c51a4c53b1092ca847893fa0a6295c965e9d)
(br 93
(k 7 9 0x2641f6628d0992968d388a50634cc94fad50e21c5a60cb3b4c831d2cf514e3ecc51b0d0da3e82ce7a869b4484c649521699f4484c6389a6d54cae417298cd432c66961f64643492a62894685c8fb2714e16c633ecc5a69d)
(br 83
(k 7 11 0x206b1c34f126a263634ce32d503ebc64e0592cc6350c36321c418d43270b3434ca388631549d50c65aa3c424f2150a322cc631b662d50aa98c351b4b13a56517869e20fe76a5ef193bec4c53a7882854b2f2361a2850d0a18acc5aad3)
(k 7 10 0x3e51927a9691af11199eae45c891788f11b5a64683ed66912648693f1a6630deb36aa84ff15069c94a19084c5a6a1759253ec69a127da84fe4c40ecfa918891f5f67f0a175a4e14c7d98b4e660fafb24282a466307dcc5124c5428d8fa7447e4e2649d0c6a113a6ac7e32285310a18cb54f14351a2240b73f18d3a7d1592067e354c62e6d559a84feed))))
(br 130
(k 7 10 0x4ccf4ed2741e2a9539da3c4ed4e9f44e8a8a74544faab10f3ebc67a0ed3d8ab1f67ba9a74f198a244f6164f54e24f3176895c2c98bb5561f43ea9daa14f2b1da634ea84223335493985860943338c89ea9d333b6630d1325088f9673d1f5120f1484fa995d8811f44d52778a64a11d65aa6dda1dc909364c5a67b1317698d3ab9)
(br 137
(br 133
(k 6 11 0x990fa8d2243ea76aa5098a5b2425c9216a8b915796b15e26f07d2853a5c8b978a5c4489ebc4abcb4fa508b555d8aab)
(k 7 10 0x51c46c940bb25a3a74468a18c826e63154668eed0f1274f643d151364e91b3911af111a1ed3a5da3b1412f1952e7a7685098a7b4e89e9f43e92f4e91b3113a4bd224b53146b15e22cd3126243e7a7d23227b21a586387a85aaa707126cc5408671cd1a0eb97c95091313c51a62bb4f6bb))
(br 144
(k 7 9 0x13629691264c67d132408993eaeca6a7a27a7d4c5e21b4859f572890bb4d88124a1f4f72f0fa3f9384091f3ed333db4c6398a74868fa4f43eb5498c354e4344cae57656484c3425d3151cf6b94e89d24a25f25a6a7b271565c897d84545f692d4d3a78cc5125d)
(k 7 12 0xf518a7ac54629223b4ab3d4c52e6821f4b978c94879222358a0eb0b315ea11ac578c340fb27176d39e8bb92a1a1ed8b09122448774e8972b226717a0a7486a449a18359aa8a72254b1924a62919315da0834ec563e1da910ed44a74fe1ec62a744894b0d11a4893d87b554e25c731d67b1fd7731)))))
(br 106
(br 120
(br 118
(k 6 9 0x4d40cd3d9fc5250f15509a44a92756c24568cd2567a5149da6b6992a644c55a5a85383fced5a870fe4bcb68f966954c8a5cc43189dc9cff59131aba542d9273f94724e7f3487f98c4d4319)
(br 93
(k 6 9 0x8c9092da7448e124c5098cab420445a355a4aaa448d216992d1a7211a628a3fd46473d568951027d9282055a870b39ea563299)
(k 7 10 0x1f48b34a8437837ab4baa90fa9926a8a8f94656a2b47d2541bd21568d39eb353204aa667aa1464eb0b09e1427f438ba4552146616121242cd56a645ac663e9d142262549ec9926287a38285a6879a91924a549f24be331f14234df210f31a86333d408ad26498c142b53250a1c4668a46616143192667a95050c667a4852d85c4cdea7)))
(br 124
(k 7 9 0xa1243050614c8ad549431934c8c8a1969d42a496a86324ce0a255091458cac7214b854cc5191433d8787d0919e95331285a6a70a912a818c8954c52115b519189515a9913682a32b94b8872aa98a5427a9598ae5a6bb)
(br 132
(k 6 8 0x152d3232558ad5aa742763269c5412a43902b98c897254a919a504fa9969aec5596a25e9889559ae632ed)
(br 140
(br 80
(k 7 12 0x2d482ab3332b289a4299834d3218c8b2ccde878a9fc474439a64a254873096a9d25a4e8a5a067a25c81242999be0a0eb59c54474b28b8a54586f598c74b10231b4d0e4f451e5a9ecc48f90f9ec741ce5a9ea952aa71314690a455273f90225d573ac2d913ab93b4bdd7154cc47d3e31c9c238c653d2d0e0e64914745d71ab9844293130ccc40a662d85b3fc9d2aed)
(k 6 10 0x8a9fc9d29c8ac4c4cea24351da087f29c9d388538611be67515045d94f3156c14a09313a93a950810874c9334a985da1ec8710e9921a813b44a90d439214cb4d76b9))
(k 5 8 0x76893c8490c14829453d8954388126c950818f8fa9990b4d76b9)))))
(br 85
(br 98
(br 74
(k 6 9 0x3c485c749989fd06124653124e9fd057251d0b1734178bb4506164b5121da849cc6f10999a1d4221e99d051d0df0b54c441ceb63343362298d366644616f9)
(br 102
(k 6 9 0xfa7d9db39139444faf91f20faf946b04998fa4e83ac44f92227ca0536a91024dae4205e2849098e9da0d28723499a1676a0622a1)
(k 7 10 0x23278a82811529d2344088928440a7478a968d8888d4f50b7c8f111a4f9fc78c2dda444b9232c124a9588d27ddaf12ec4c2342d616444ed3e4fef14484c51a236228e9114e496bc5da896082dc2d335c9130c23c5db591198ea227c9da3e5113b6127f24e3b6b211662274ed84ccd4287)))
(br 118
(k 7 9 0x255090a4c9d2af103fbc43c616954c84fcfe992ae0b2993fbc448cff0950b34234fe8688713f89865669fc13ecd3fa654213549e630513f3fa1c9ec2d12c126613182ccd36284878c9051059ca671910593bc616b9)
(br 133
(k 7 11 0x9908ecfe1a226993e4fac12261f60aa9111548f51e2889f532cd0a989921132f14459aa11057c92d88882ae5e2304f14fca57d899ae51127e66bc61a2e4954148c89978c4d4275119335e25084a99b112271954a74152445832d3c45cc14fa3c52d21d055089523a5c9825d2ab05295f689)
(k 7 11 0x42488834c4542cd0812853166895143058c850b3622a907d82882a6c98a3a8d6093144c8ea541f45d99c155226444696464f1ab84c9e24c6234787882cc466a0b1199aa53a465312631341454899cc512869ea27e3243b04445320fa99609052643491a4fa7f1150b34ff15))))
(br 82
(br 78
(k 4 5 0xb534c8cc2466886c16221c51326644c1632a9)
(br 134
(k 6 7 0xa14448586124442e66a18cbb44653221287508fb4144f63a25e171960a9c0958ca35822228d54888a430b34c4ac6542bb)
(k 7 12 0x42c414b534e220d353976ad8ca6488a1634d76a91da464fb5d8b553b0482a320a97dbe45aa4319222909214ce330b4490912a49c9ed5d4319769091f3051337ca4284bec849f2d31da25c8d34e6234e3e485097d9431953921424242fb85be4147545f28d34d7676cc484ab444d3d2543ed52898593147c82a3e858f99ebed4e34c539f68d5dc668a81)))
(br 76
(br 120
(br 118
(k 7 11 0x12d10ea128b0d25e0b72f8c8a8cbe4a26d190f72742e7a22691a5f5142c828a72250f27a2ab48289d97a4e21c9aa5e5b246324d848cbc9ec9c24e7d82d1616b920a9193542e5e4f64e4f52f25f138cad442d124b42172dabcf54249c91a3f355c82251b450a13d9fe4acd)
(br 93
(k 7 11 0x44ca2c1486a2a9509546a1a0b631a1cfac108f9cc7f28b05bb84aa0b45a387f485459782d9fc96a425668b0b222acc650ead26a48d350f7591f4b6434ad1239a9f68a07b56d142b4e7591f642b902d9f6436467fa89114bc88cb47dc8616444aaa7b21495a64840fb1fb6ae491a433d1213ec966acd)
(br 133
(k 7 11 0x21a7502d9fd5a4ea1c698f91d4de49cf924f3543cf449d459a89dac8a2be5594a886cfc8695a5c98cbb2f27aa2c845155a5161a1d469a75730513d9093d4b60a46490a32ad88c4c9ea1a4e89696ba2c15354488696c569bc9abecd33f8614f47da74514de7da2642cd)
(k 7 11 0x26a7d0879f60aad13a09d1f66b3d4392a2242249d9a8ad88c9e4215b2715a44d1434d3ab982892c440fa5b5ccd48296d4f5554966a8966c7c4eed6a38939a6ad88869ae66a0b6632a4d3174874e84ac3c56a454e4149512a21cfac110e2ea2282ab4ff15))))
(br 92
(k 7 10 0x25e66bec979199e99ad32b23ec14829f60fb216990534c8e99afb8585ac845abe49e89aab6431923249e43058fa248c83dad44d5233da5ce231827e4f3d8c643c85a69d20a848fb1f68109d43a26910874a905254eaa18cbb411c714384fc848724f2312185c14434f61c50f194b8768fb0513e9522a8490590b35420daa2881909cc6320a242a1669eca0959097177d9053ea1da6bb)
(br 78
(k 6 7 0x44c3290d2b491996a3050a94b83b55a7f5ac241c446b3447d3ea94b882ab41f5ea56b35a611f42ce27b21d6b11)
(br 134
(k 7 10 0x424c10a1acc645a99a82ab2254cd88866c44eb0b14282846a550587897aa4a3b0490a964bc446095154c16aaa7099bad098c84aa0b114256a60bb42360a85a1212f1166905548a8c8c8ebec508cb056090920aa91d612a8da28958eb0632bb)
(br 64
(k 7 11 0xfa3ec9760837becd356a9c66a3225e0a5556a222ad222cd699053349fb0496a7a66be5f70b12e15188ab5a6bb212ed0fb7ca322d456b4c568f966bec56a7a8e99aa120a9e99a7523a3ed82414d3568f966a26161f47db0490921424657d8a8a7a6369ab54e424143135ac65db53)
(k 6 9 0xbb0d35d9db0916a6694e34d76f91121a6bb6695b21066b4d053e834d5a5ac2cedaa92115a54c1469b363f111f6113059e8b57a91f10b37bee32c1))))))
(br 92
(k 7 11 0x8cc2cc51f6bb18a3ed0f25f198f919858a10da05b32a068a20642fb5dc748c935788fb242f18591919af112aa15d84a8de668faf112a43a858af923e2427d3ed338581f66b41296fb1821f48150ccd77051427d84cd364ce4f31828ab8bb9988375984898ce19cb647dd68112e9120a43893a67254aa8632083859f4891424a9135708933885cbc5098b27ac96c1f63e4bd2785a45e2ed)
(br 120
(br 118
(k 7 10 0xc530425e93d64d284a84314cd96a2426b575095a464336aea10b689a258a25a89609245689793f55e26c52ae9fb35122a7272d24acfcac95b5725e1ee4e9f909abb3542142691133367e89609fc8ca12225194252a55d3f42e2691)
(k 7 10 0x3eaa60a4fd27889fc6090554866cd51144844b3482aa53b1f07ca22cd22682aa4fa2b4a94d4f97dc2c4483ecd5421fc46bed822247d44c449451fcfb0554aec20440a1c92a12cd9a94b0fa84a5485c4c84b36222248156492d341126f2eab4858fe7d12a97a268d11684b35f2c5))
(k 7 12 0x2228284496b41bee164c446c648c92afb5d826b0598a25dac120a4151985976a91f2464a5a5e8999af946b141167db060a0b6309f644d16c18c92141460953198588ca8441512c17684691350c658b5310942d1908121e323b612c550812a818caec8c9198e91988b149cbb582222cd065285770554c343ec46a27191f7050628fb0f6687d82c45529d))))))))
(br 139
(br 116
(br 98
(br 100
(k 7 9 0x2acb92144da041f50227a5d2627d55a24988611247c8daa74083d2146d1851e8d0eb4684a6073103bca606eb4082161e8121d1e4bd0b5ca44494aaa9b114490f444918a891205d622b110774688540c3e629d)
(k 7 10 0x22446b0460a230f2444c51a4c6229d037be5f6b9091469f61232923f113e5a642c60ab649c334b74f85ca61e810f93ad024c4eb4687c8da48a05f65ab0ca091a28333282989bdf23e451cee8d608772747d1318794d2352d99a262223a949249cbe44fd293391e18341a392985c3c7aa22475124758219a81a225f988cd4748d7cccd02ab))
(br 83
(br 106
(k 7 11 0xa54c44ccdea5bac2132123eeb8ca5c26690a9440bae32a127a2453612ea528632b514b89a4e98b241528d9888e9d7254c48ad0cee49464cc69e2644e91d50a043896a49d42a514a98b267a081adc74f90712053a94a7aa51524e993313ae330f0a98a8389225375a622850e21f153e43b8deeb4c846c544692331649192324d274759f33d409150c697cf4246629e94c389421c50e07326cf49d40c654ad3)
(k 7 11 0x2a486a340f68d47897868a0a5d3a9910f10286c652e509192253d11227a8ca3ce3291210c63dca511389229d1ea4a6330d5aa944b5229993d908969a6894f4da2251a22c8798c31a351e10f9ea944d92e9890b529827d24e899ea98a365244c489828aa1e30666f586892d351529b1313646824652771b47311a6369cc53ac9))
(br 78
(br 100
(k 6 10 0x11547c51d339888921e973ad029b0fb8aa264a533455d623e8aa671115194c3c8a8838fbee628d13324287c564e2568fc45d651d3310631c7e62d303ed224f64315939214fe270b)
(br 82
(k 7 11 0x2a494a62711114c5523d2a28ea4288a524a43bcce628d152485314a51afb071226aa244811c48946b4c8f8712066611a4192e716ac6451d1288883489094e51929b210a3d2ca8c650f318d34649f2904faec443da5ce2b5)
(k 7 12 0x2348f83db4d9a8110f47d531114746899d048d266d30a1aab3f3b83e97d2f0b13f8ea66a940811b3187c548a8a998cce22ab266879118a94111d85c3d2e34dd628e85a5c3da2a759214bb4d7250488a830f07d54aaca3a228d2528a91d90a22d3668975643891e12e7194d1c23e8e4bc456a991334f5d6988714b8b51d698a2ad324ea78ab0ee8d98c3d19a390b0e231cf44f5d64bc648cb4d02d5)))
(k 7 11 0x46aa469b347d9a6a50e2699363e89746b244c94a7d9a62fa8d4f5930b08d11ab54c887a34b55290b26c4b8939b62a2a29ca4287df6168d64a3c468a526687a355234d9214b3d121649f4a69133d66a8d23287c7616ab1193ed8655893bec53d570f4689910b9ea944aa356a534454bc3eb0c90a4e87c2c25b515547ad34c2154c13b9028d6490f081529214cb4d9b29))))
(br 102
(br 80
(k 5 9 0x3b4d503ed72ed98a1ac1173211255d93a2ad8a27499b161b1109b7685da04992961b09)
(br 96
(k 6 11 0x4c486886d163e176f50eda2cc44d912a2a531f4365a9721b0f1124354a1130b3d50d216b94c91afb1ea768850ca434ee8110a267414b5029b2358aab)
(k 7 12 0x869c47aaacd313669869ab53a25cd35d89191e8d08d47aedea86c447a8ad0fb56846a3cfb7aa65760516ab2140bec8f9f6265ea8d052cf502d34488f0f546a041dd1aab62be408d7abe494cc51221a98aac43dea34e1a2530f2acd323663114e88130c4c6221dc40a6c9523df2ab62aa43b4bb36a422761e1f30b25df61f2fb47c4351f5db55a621b411f698bb440881989313e47a9f281a0b1556b9)))
(br 74
(br 96
(k 7 11 0x47cfb08340c64253234663e2048fa17297da248692e508f92348ca05f6bb111869232846f5c88d10f86a326f087c64b6fb40b143ee524a6322051123e205f7294489753b0c7d91d3ec8d44891c34a13ed761cc6f2854e992320eefb464a11f28ca5d760fd7c84b1ce32972854ea5)
(br 92
(k 7 12 0x5da5c8c9f6508fd4bc748c8a13ee165d840a0c7ea858af91fa7d8978c91950bb43ee3a3ec466c220547a09d6160a69b4fd50a6218502f96289142485c648ccc5daab08ec851248448e32a110ed35d8b53aca176a64103190f94093143b4d76465dad5)
(br 124
(k 7 13 0xa92841864c91aad2d469a96521ccb54090b55a2423cad4c94a3ac75a5c3ad424bc650f28a908a14c632d36aa9c2b53234c81528a3a6240c649734daabb0fd16c8c9f74540823c9ca1d02b5619154cd3122298aa42d9fa53caa98a84ada6653d1385a0556c5)
(k 7 11 0x21ad531452c6431586b50ed1daad69840bb56a0e68915a4351976ad6229908ace58a1da444ed55b16120999faab919d6c513a294eb25dda0493990f30a954ed58ca84475566a932528949d48d04bc2e3a48d3194aac75a64275d6d50ab448d35da963245446a944bb0c30d3321f154e91562aae22a9))))
(br 67
(br 100
(br 98
(k 6 11 0x9d48c5423e9121244e2286a767e2745ca1a918a8bb34c86c56626d048ca450ce5f64e5fa54d232aca98aa0da9d0daab61d2e2289102479422fa97a27094ebac47956f9)
(br 83
(k 6 8 0x86a34fd21a204d57c90d3566319115929ea868c18cd2c9890d45919a58a54c51593bec5167a454f9928f98c8a58688d0e6a50e69d244869b662d3)
(br 93
(k 6 11 0xb93d49e9ea711ea155f72711113aa2c851213a8998a1a227114c5517aa3437a464b9f6fd07da74ee0da990976aa94e22948d11f3ed3146a75120da44a351f1909d4c5124c632274a58689d295f6d3)
(k 7 11 0xda7dc9c98a34469f6d308f469214f63214540972977ec7c47a62869f63ac971a67ea24ae0eb92a6286a34759f686b4e2a04794298a251a69c66664844953144a349ea431907d9f5026182b4bbf63e9d1fa699190aed39782ba3e6346489a32fd21ad36a84b92144c947dcc475a63194351aed))))
(br 92
(k 7 10 0x23efb036a65f6bb1233b56a630b5244f90b54495b217dc2c5d9f244dda7dbf46082b5331f4484ba653a14590a5d76226a5c8c974c5db191f64ccfd509312668126252d028f28556c51126287da747daed322edaad3)
(br 96
(k 6 9 0x18ab50c55ad142d491ab63e9898b29112859ea224a13d58aab1767e941858ab1572962c34514ca44d4211d408754be531f448ad23e86a357614aa153865434811125093146aad8b19)
(k 7 11 0x2b486ad4c510d274895a9a648c8fa5c568ad769254651f44ad62299046a663229c859ea3ed1f8ca256a3ecb51fa85a321f6995d8fb53ca45db555a23c23622ab1f6699562ad6a8162be47c8859da53a06324261a3b5322755a1da4653988c347ca667eaad8a0b240a74758eb52cc669bb413d31b4d4a75a9c53be5aaa1))))
(br 137
(br 46
(br 100
(br 83
(k 5 11 0x1214b43e531379214c5f60f5464663d51921a049d4352f570973ee9a98c9c30c8da691930d834b)
(k 7 13 0x9ecfcc13e4468f94d840972977e89396c7eaae16892223290b5c87ec7c12e55cf6428cc2d129d1fa8ca3e12efd12e9898275a6cae4665e26c9d136916a9314650d4689730616ed0205d7194244d91ef9a889d156892362211ea998b1494a4296a622a43e8f94dd4447936c513f90c2c09bb7a067afd2784b8df2909b5cc842748d3b896c34df31ab921204cabb))
(k 7 13 0x176a92524a61ac10f52b57662be4858f92a54e62c647c856a3ea92e53a2e47cb057621ac113eb9768bb13243652c1252a9968ed0b30b2524e91ea78ca5c8580e7214ba65722948c91b1d15a98bb4938bb3294a195322451b296082b67f0b3148d7cbec548c12e5da444b93058a2e496a32c185aac8c88cae5da12e47a64b94e8b93058a3054eb5))
(br 32
(br 100
(br 118
(k 5 8 0x11929650853a166326d0309089928eb8c88142cb0a34d550c8429e4e2357731)
(br 133
(k 6 8 0x48443496a7aa1aba5c628fb508a18693d84817d1225d433d90cfc3e8ab4b88d39b042347d3168a236722443ea5c449224bcfe7af9)
(k 7 11 0x23290a62d5131469faf9262619454c5397cb148ca5e619aa7c825e5e6a9f2712be4b9aa7ca6d763ad2f30c1b48150be428e8f27672539773162cf41f48d48a42434979aa7d03bc36ae909d68d5d9233ecabc35194e9313ad8b291233192f272f930d161aa7cc8d3651c2ee4213662cf5f2810f9409ab313783e5fb3d11a234f97ea24969254351a7ca6d2f1f)))
(br 140
(k 6 9 0x5492e8f3ec3e5f650c2c608c14c94a4c475a85aaa71823ed725089d1828d4c94a6aaec50986444813e556156c146b1455847ad5323ac8f274ab355423ad72ed)
(k 7 11 0x484889f2c529c7c8ab2351f4e87ca34888c1469f2ab628c12e4b512788a4284a8460a35da304a52645c90986a84608d57ca3577230bb3b4c58890d13d47d0d4bca485aad832d099123293b572252a515a21a8d9488d98bb58223e94a349c93d9fc2c40b15f2fb)))
(br 100
(k 7 11 0x12e5707c9d657b7b144844da04c12bbb43e4c64d92e205161f74d1f731938c335696a7077abaa6a78c5262979f35107d4c4e262cf6be2249907c9d66f13a97a9a0536bb0fa0e25cbf67a14e4ebf4ca444f92633d628c51f2fd44897354f94dc7c25c4867289ab84b9233d7c8f54650d6090d18b093e45cc867f0b)
(k 7 12 0xc10e260952990ad5da945491f4c529435832d1da2954e102a55d8c185c640ca81112ed608304f962a2cbb23232bb5723058648c276429fae45495af911d859dac14cbec448b97698a304225832d1525c9f2315831985aac7698a2e4f98f844be44d912c18588ca954eb5))))
(br 144
(br 39
(k 7 12 0x529db1916a2ec52a255af91098c823dea9d1193ed3a76a3e895a81f5a7251da539767cc651f3ed5a9916a10b76d1455c75312b5f629cbb7a852a9c52aee32c10de328f98c885bed5615b1923ed33ed321a634d2e994e856b544cbec3692e4cb4d76b913fa28add157215544ae5f6224275a6fb988989763ac99769314e9f44d8bb47da67ea1689928892753113a29ced31a3c539314e9dafb1d698c7e32c9)
(k 7 11 0x2d476c642ed5af908f7a9da56492c9c8cc24859da8f8973ad4e47cfb5dd155a991274742ee8a4a64ead7d846bee6216a7da9cbb7a852a9e32c128a7d8ed05da2a8d34df689989511d73d2ec989d6ed093c2d56204774ea264a29c9d1d69392d4f4ed98847c8f4bc2e8a898cb244b919558fb4651f4c90b6485a92e990e64bb253a3ec47d32d31fa1be3e7db2576b9))
(br 100
(k 7 14 0x2e4c50b9224a2b15f32507320c7725c9123c5c91e5449194a26161f7290e70b2354e29d8af5097489820c18598b4514e62bd6822ec8aaa4122a74bb4c4eb16130d21e3d447c252e1c48f27447a2438922a752862bd5f22528925286a9d8247cc575c6462846bb4c5ad82d2d344c0e3e22c4b9f48f21a49df6772257625d152ec8b40c1b52e7dc9c224de39b4c3151e6aa5269c3d4f31)
(k 7 11 0x2644c90b48d646996a25cd34c8c555a04ed1f6699aa55cc43b5f64b423512629dafb21e98c3652c11315398a2664c54f0f4e852d661612e25d329d42d72102c51eaa7099295eb0b60c643161e245a63142e61662c3c4794e62ad5ea1aa52a9c3549ea951f0b08f4cbb4c58cc24628a92b4c5408975c8a72ec5a9a6814c853976816a869cc4f513353c654af9))))))))
(br 147
(br 116
(br 82
(br 78
(k 6 9 0x4650510554bec539f68288faa6329713227df653b4c8fa6685a522430f4654e8d0a74ccfb9081651aa728aae9f6223ec3ba9d22c904bc2e7ea6889888831ed2251d0b0f6a725ce2b5)
(k 7 11 0x43cb50b585d143ee168124287905324fb1170f34e6621e3e0b65ac14a2becd343e168f1121f4890e33d649194f58220b3d4087aa33512245092238cf48c88d4486d8a81c60b459eb251e21e8ca041c67a468c13eb2411f3d234e23ead65202451a770ef2f8a838acc649dc90a5e639ec3c8ea7b196aa9c28b4b3ed92223456989ea52fb1128cb4d02232d3325aabb))
(br 100
(br 78
(k 7 10 0x11304bad4fb90c2c92aba51c4da5e8a12f45574fb112261ed290c627aa73bc861e1333ecf73d828a392e8d0a65a9a4998a62456a1b54e7b88d3443d11355053e8d310305123111292591a3d87b234c70f5394121f4d4141dd1a4fcf7297dcc44c9f6264a73ee422226129a9ea632114d4a5f6919987895d989223553259c48d74f6771321ec8d5398e1f15)
(br 98
(k 6 9 0x448b51f4f69b1314087d9b50e1f66d10b9aa627d3da4487a2221681a9840bd4aecc48a8f659a465225ab30b5a3a2687d3487cc48788b1867748c55e28d)
(br 83
(k 7 11 0x7b44ad45454d225150a182844c168b3d4788fa168928b3d409156a9b427a90a04f122685a1f29609f440c53c9194c3c78c4444652f5a69533c46ad44aaca6624848f21e1dd223fbc42336d87b562a8d)
(k 7 12 0x2cc94b0443cfb20d1a29e8d7885b1330f6ac544b45ad36a62d44c61e7d9a67d3d88f619031e298c944a6072d0c33ed034d46887cb46d0f59487f43de28d8a83e8f1b6a346186dac93f3ecf6168912e0da810ee4167a7d5c84593d7d9b49f9f5422168893d90cfc36c5532bb))))
(br 106
(br 78
(k 7 10 0x454509330f0a13db4c1846d4ca5c21c7b699152cd1a5a87b1c52e5d0778a931244da4b8388fea7071539dd664cc87c943890f4b942a72d4f64390b44c5a8b61dc714bacc7892e699212ce1f154cd1c3d8266a3c3e62a74694213387cc5a621f3d21f1f42d2e81)
(k 6 10 0x4fcb3092dcd6b2d93241422cb3549330f4685b43d431510b43d1a40a6210f4cca4509333d5981ee1e3fa3446a645990f46a862aa717222b194c83d902b90f6a9265a6bb))
(br 76
(k 7 9 0x971ed6a2d454a5e169d29c475055caec42d29216f122285ad5122169721694bec48616d310b94885a5e22b54e8948cd9abec90b4d773f1053e91a4453a05b87a743e88d1f4b67f788699f64461e8f01de8f0f69888c3d2e9d668fb41482a757315)
(br 97
(k 7 12 0x14f53459d5d1b1578aa47d81f6168d78b04b505d2344754d46c2de2414414973ee521fde28d60840becf1669112356a890f146982a7059c451a23294a05f65a88924442d1144a048aa1614759a2a9188a35e2c5)
(k 7 11 0x3c45cc147d90b78a34276828c9e207f7db043ed82c50a98aa164c58af12827da751a2745d9f6c12e60a5d1155498a11ac52a53b111055d83c50f62a2c4650f62bee5243c44860a9b0f62a2c78a224d511416627d14d62982fb8f884bc43166a94bec0c244b344192e9d848449063db15f74d3061681))))))
(br 100
(br 67
(br 143
(k 6 9 0x274f14494311464455f73d0a2a262225a78a252e485154c498d35297dc4c78911509215c8a53045cc54d58c8c3142ed112b19f45c93a3ebee6305)
(br 138
(k 6 10 0x1eb293c4d50e21e29159912509fc98942848b91db31116a113a6ac26322e5ea3c5f757131143058c9ea28294d65f66accc2764a3b63227a92a24a12e5f721)
(k 7 11 0x1313ec989f719098c15f648d318cccc4f5317d9231123c57250a6347898285176f1ab318cbb42b3237e8465fb47898aec8cb34c612045bf4b5a3c4e22c514a465823c4d51aa6d9888cc144a65b1129a98c2696534528db316993d167192b282a134d28a7887d94cc5f6a729e848b9315da485312625cc145cc25f61fb1312f0909d44c464a2a21334588983137a83ba7459a645ca2c6a8fb3a87145cc632bb)))
(br 130
(br 140
(k 6 10 0x4c9422d57b448d55d8b52622246560d14d553cf46088b5d8a106594b054efd22a989215451f3ec40d53a8cc51248cca2668ac24fb0d598a9d429d1214c921449720da42d4d422843aae662ed)
(k 7 11 0x2d583132461f74560ca42d5668f9233ebc43689b768ed445397e899c863e29c85bec18d154e957099ea8476a2a485617d92909da6c863eb9036d85764bc36d4cd5538fb29d3a26dda4f4ed0fb3da757214a2e8da2947b4ea9cc306d9e87f4ebec2d8da3fbb51213644a66a713620aec3c63f2d06a9e31f4e95734c7b5d94507136cbc7f53cf442bb4fb31))
(br 137
(br 46
(k 7 12 0xfa5c98a471da9718a22c44d34c176a2a57186224b94e86199c4c656598a94595d8a465db4708b1ec3da6d8a25c4869a8aa625744c7c4443ed13214b67e314914862b0b11a409164c465454ae25d093b4f6bb10f13d44c8418d1e4e9aa918a848c94c525240bd69a18b4d11248986979ab3d3b662a7)
(br 32
(br 118
(k 5 9 0xf111321091284f6485134d08b2b8a6a7a815da8f231254892590c547895650b04609ab31)
(br 83
(k 6 10 0x4a47ea8e0a13da5ca6252f5a298221f2997d340daa598d224a44e91af18786d2748d90c543c4fa4e8634893d20431a74d53686d274a39aa8d1f64331)
(k 7 11 0x848fb7e9723edeb3f1231521e528da4684c4fa2cd1a578f8969f73f45616892328a83d8c66715c2e532929de8e3ed158587b1f68a8fb9895c4c6be978fa7423c8b3a8989b5021b4c3468ab204849f6619ecce4ac7d22cc31f661a46811868fcc4aec511a4091613a3ea6498a428d24698a04ae445313f521424f6bb)))
(k 6 9 0xc518a471da9713a2e4897698a5712e7d844c85114c6bf1f1ea48484a42b93d4c59f93d1e27da443b513218ac2c1864b9d47a98a81a6897a45218a83b5227529662a7)))
(k 7 11 0x13d3b498c3c3167b0914d4c61243c898ac9462894cc4c5849294fe16262ab4a62af504a6baa79892327a76cc612274ed2524e92998a9df654c59abb0f8ac648590b7d827afb87a266243c449314ebed723b53112e1ed3ab90a6ab3158789d8889d85a264a1f691a74ed1566a93b158c88ac6498a324548fa5d315ca74a70ae8c9fa8889ebed2585a249f21))))
(br 120
(br 118
(br 140
(k 5 9 0x1fcfb13d4896a1aa4fa551321cfe90c8c12a43ab4fe186ad48a4315)
(br 137
(k 7 12 0xc52b44a96a4c55b0907f9896a568849ed8a910d51a6924fc488fe9f84a844694211aad292a13f96ac112a4fd15494919833d508fb25d234555a990aa07b4c93e5b3f949468ab23423663571f6559fd822167b133211325b098a7cb67f668672447f25a4a5313396c4889f2db0c85aae27c4fa1cfeab6292113f9ec24aaa9b29187495aa249ea622247da292228a5722b0b5591549532b9)
(k 6 8 0x242892655a66c449099a4f52130616122972543fb360630494a2499262b982c7c5c8ad4aa4222b4f55490d2426444c867e60cf616fb)))
(br 83
(k 6 7 0x10511546ab444d1ac512ec112a25449622ad8a83ecf582991312ce26232b321f3124287c54964949ecc502d5)
(br 98
(k 7 11 0x1133ed311134653194913919319aa3494a268c90f9282d8f60f74585a1f29465f6812323364a0fead89c44424b5899f61fd0b4c489d1d1a2330f1193fbec1639eca5f70b40884c4ca3a2b2511940ad622ab22666885b3513468157a6c4e5289408a6855d351259c4e22c3)
(br 133
(k 7 11 0x19b112433f35459ad466921415724455a12eb3252c19ea64455aa264b5829092d42b5865ac14d527a992e82d5434d305022844bab623131323048923ab9132ad2e8cd28422532b99a85095a19b4d4488960cf502fb)
(br 143
(k 7 11 0x4a44a50544a0443d9a2a43eae60b351826681ee4a34cfa8956c444455a2225aa5c89a0ab3147415724455b154e8c11f687ab4cd10266c7443d9b35102a38b94793d94c144756a5155b1144a641532515a992528cad53ad5)
(k 7 10 0x2cc9189959cf427cab3f987312622655afb1865a87f7dc648893a13288ab49d90925152c30ad90a1e99044d864cacc4c9de1e9da38951331341430c99898957db044f911222c34688796ca13ed32ad0549764a48c2b5525d89b54ff15))))))
(br 92
(br 118
(k 6 10 0x3f4a12acb52122ae624c63f05082aac999fa48a7e5203dbf60a9f98bec7d96a48942559aa2ec7d943334f86a957411aa998daa12462a0a3bf4b64cd0eab15650b566319)
(br 106
(k 4 6 0x9284cc8c818c9052432509991c65a6bb)
(br 76
(k 7 10 0x3ec978c14567b4133460c148caa22330f6088ebed05909051058e99afb8588ebecd346490c163e8910e4fd235a87dc843ec87c566a2e947919c52e3ed1f4647d86690f478aa472169a74899654763223b19508b315a66a2c9f073329192da1df64550946491a2b21698a0982fb247190ad8c85b8fc860abb)
(k 7 11 0x43c4e8832ebec7d87daee4646432bec8ca5cbb1d10b3161e2ecc58c9210f63ac2c23a9496ccabb07e996521fb238cb15f6811351745da84818493326684902bb8c8448fb358f8858c14c6669090b7ea2498a469d0fa3a8ba409231748132aedf70520a1f555102fb16a7dc144a61ea0a0a4fdf675859232673130491830d04c12ec74a39294748ec66661f72985a058aab))))
(br 96
(br 85
(k 6 9 0x1f7211f68c9198290f331128c8997a90e3d59a7f1f6504fb7ac2c265424f5494c51228442e264f53182a25f6ed2324650e66846ad410e898889f94bb626c5)
(br 148
(br 125
(k 6 10 0x4a9d40caa7225194aa0456bb4878ca5a8599963216a731fc7723a8ca7a574aa6456845a9d2aa50f642d0615a4a92315aed8aa34ae485134142ee0a81091448533f976629743f95a62bb4ca9f)
(k 7 10 0x186529dafd4bcb4448ad16a894bc14668814a8954c94a2d6893153f0f0ed9885698aed918893161e25a9118653c3d2e30c61a54ad3156b13022d1a19532bb14a3f5025aa9c8e2649f2942d52f058f8b508d61932655998b19))
(k 7 11 0x3d622b514a23e62a1e231926229cbb8cc14859594c9da2ec5aa32a752bec4861e15aa982911414ed18a76a3488ad62641427e0b3115a414ed44c85f60fb85a65ea1eab50893b66305a983f53f0508ecf52e5aa9c4b9f6bb1167db163281)))
(br 84
(br 136
(k 7 9 0x21f1511f87894ace32c31125da946294722a98ccd3a45616ab25291885cb5194b9421fac542d5713252224a18f92913e61c7e6230cbb29c2b532539869d8cc1487855c54fe0c38fcc46991f4561f251564c91af54e840b4ca130c8a9333daad8acd)
(br 140
(k 7 10 0x4cc59a9cc50d52961f1511a94929455560a794acd154c8b3177236a8bb52a54455aa1329d29cab1234c9862054e8d05d2ed3efb94c4c5294e48d7629d15166651aaa127289468918c398ca48114ed556852aec2cdaaa77e9151322ec5da7df7230c3294e2b30ba7e8e22ad2a56cc455a853b05)
(k 6 10 0x34c92a62fb1f642d29559326a94a95125878d52046ac3c4c956f513152bee661eaab156fb3fb3487827ccb297d9153150b55943130ab50929205f6354669fa56ca66305)))
(br 80
(k 7 10 0x18a76c4c478539db1344a9447e7e3b45d9dacd47a644e9257688922a953351362aac03fc54ed66a3d3221653a3d4a1f73f45440a74ed22276b15570914e768ed5284154ea54793a47430c4498bb5564144ccc25aa749e9477e94759a2a3f54aa71238993190bb5ab19)
(k 7 12 0x69a04a5186c50fe85844c2ced5591913a53bd54ab50b592b54b78b314e7b9487121e48a267aca52e69816d3a71252d312a455eaab6692522a2052176c65aa3d5330fb9f89d59c2c8cbb56a3b52513a255db1908f2cd3af527e1218fb4d0220b232cc5a9a6f520b1f24713948b324682b4c90a2643a5d3aad156568d321e4e957159288aaac5d8a2d322a1f543918a1a752e8d7ab362299))))))))
(br 135
(br 83
(br 106
(br 116
(br 59
(k 6 9 0x75a2a99081978a9a3854d1cf69710b34d32549bc4b5314ed2f8a8a59492d4944950d48ca4104e24895331a3a3445440cc53a4a436c55222632904198c551ac9)
(k 7 9 0x9934c3daa48fa261e2c90f637aa6628d1662b91f4a515318d323498a52631294c51ab337d3c0de274f671598a5458488fac92baa52627c94a8131cf42aa624f5022948d10a4c51a6f09927498a34a1a39ed6613146b24a5142648a59ea051719))
(k 7 11 0x1f43e67a948992a48ca84c98a98c2a4998c91918c7b50acc78a52508ad8f8ad28456aa4c998a1b0521a2b5f24344b9f2ad0972ce5f195492508d389223288d3ba7b0d04b9672f5494a4851a4ec65925d12584837acde20549fb31a78f19e8a956c7df22644b96628e8d98aa47c86f59bc4a39021bd3d52a863295))
(br 100
(br 116
(k 7 10 0x12f96bd46291b312329087325d0398a744487d4c93d5289927aa54793d27a7d3150212e529dc52a62630c7034ed146293d529313150b3e88ac4c24922204ce3ecc51a40c2462a544d3989dc989318a98d3b2903ea6d193d9453d682454d34665e45459a2b3b3d51b0d040cc53a4c4fa4a52f252a6cc51af1)
(br 46
(k 7 12 0x51d214142a4c5459313d5672f1034498a9d147989f24c60a263259794b24a8ca5e43450d31f6620fb2f9284ecc58a13a8d2632f8cca4306522349b2a4c5989318284da329718715908c5194294e257d1a12e59d8531305522058a771a6f513a5291659c665f0d)
(k 6 9 0x9d2427cc7c98a3e3e67b452429289d1f28d5366297bc49a89d8c9152cd8b2908f1f4b32867a2521f5e33d8f8a528a6d274a2a52789f6621f61b05)))
(br 82
(k 6 9 0x1ea8cc442e8accbd0b4a52b0928a06f40ab652f91291294ac661ac127a4e89e8634e8e6b5a29192361a27b0b0715ac6439b4e52e9)
(k 7 12 0x20a46902f108178b1411a63898752228d4a888c7c949e3314360aa9094a54de788954343ebc4814bb042ce3213b193e4274b38cca4f189a0a3c47abe444652eb1293c4deb34a83ed14f1434869e28d12e9d25e4ea1a78c55d2425112b675d1484a4282c34ad9118a913424917cca4868f94abc55a25c4bc8ccf4ca4a8fb2909ec752af10ba8e9218287d94c358299))))
(br 75
(br 78
(br 143
(k 6 11 0x619c48299a74aa459d7c548549ec817494a648a91d27b4c8c92a587471e29892a28a98b24997495c354cd78871235d25c8f115b0533429ba5529f)
(k 7 11 0x2646694374a349b26292aa464952234a94f95c59d3e43498936e912a66aa4fd12a4bdd319adca450ce91ea8d2a489c6532224a96183bb2464a6c264d5325113baa64a186a9136254cd54c95130c34aa27190c94d8a535632e994d1c8ea124f652909ea1093b9672f13e619aa958c8813242a4cd4c9922356747929471f73f4a48ca827d881296132f0b3a3c95d30b))
(k 7 11 0x3b967193d5050f54652547d5211f94b0d8295182425117ab344451a649f6235194c864c948b060a34a9b3a7cae3a4f546447b0c4c992334a93251b25a390908f618ad848c34ac6426481949922ce8f2525e4a99afb15664945a390997a523254792ba6162e446c4cb5c1446ba4cd1050aee95a846ba64ac91d2ab8a9334ca2a4cd408ad2a4cd789255ca7c648c1444c9a28c132482aa460952cd94b0e3e89))
(br 163
(br 59
(br 98
(k 6 7 0x3d488a545c88d60b3494846a2622e92663d682928489bc9492d3c6627d0b3a288d3c6622748d75c95d2c9)
(br 78
(k 7 10 0x15246c95e224a40b4c8d74b541eca5355d23a444c94408e98894a7d54aac908cd08d66c962244e321742ec4ccd788a919a5b129242d58ab4c859a619b15295aa45552ab1214a5256aa35d29904c8d592c4c824642e5330d21a34d125cc94ba50c94a627d115a1a1a4867a123158ca641869a448f198931564d58a95111b1575c95d2c9)
(k 7 10 0x1f552ab08d2e9d2c91e23364a15b13256322adea18266aacf13261a1ea8d156cd096d5325d2990cd948d35c9e2528f16488d1825d254529822955246ba556890c24c86f11e994a8c91f288a5488b35ea2e45c99a9935459912c992899121515254f59266a25d30b)))
(br 51
(k 7 10 0x14a6aa547ab3418254b0c3a4cd50b5474b262a7f0e99996a27e59c4c3c4b58fc14949e2e964878c4ccd61a24508b5748749f5522d54a464558a69ea32e96a88999af161831c9494a6230e7e31c4c98a1b0510b26e7e4a6061f4c6e964a7446542549415c881749823c4f9089789f2cd61847be4495e2989741f536205224e848ca4f146ba592c5)
(br 69
(k 6 9 0x4a9424a4f1569ea993544c61a7a942c90ba968f1568f12a5860fa4117592890f97885494278c4d92c5)
(k 7 13 0x1a654a3c64a6c5499a7b06f549aa64836a3c5597286a529b19a7b4cc5419a7aa362a4d8c93a4265d222a92ba5112233122686a632930aa4f69d1318898617447936e964b144a89d4c9926304cb25ea3249913164c360a1129918b0d08d7cbd59a2a4b9224d5182c31198588abe5ea994a896a630509d98c45291294653ad503ecc52d4a5124a5314eb248a929223154e92d4f4cd44a65d303))))
(br 59
(br 171
(br 133
(k 6 8 0x15a994252f2861bd8a9512a66bd44e89d4c87cb3497aa55627521648cd15a2b59a99325e2fb14a28319978cd354a532450c52cf59a819083e4a59ea6652e9)
(k 7 11 0x568c998d45192122a5930d0fee915626454aac608e9949e28d324ae2e5193c4c91563a51a48d3578992574e8f13543a4fb54982ab13a869aa05d899d25b788e941556990f52e89974b24ff1512a3d59a474f94a4817495d2124a99a74cc4815587da7498a5a94ba592c5))
(br 98
(k 6 10 0x8d4cc7c9724a5e29512f7a8f1928f93051199b34e9129444aa153253a66217215240bd5f223582cd23a4088d88ba666ab11e94a62408819992922a94ccdd2c9)
(k 7 10 0x549a62a55634d3226488c94fb46992570ab5493144455b051a1928f192ab2e5a7330ab234d52428891378a6474a62c91723a5aa1330d494895483ecc4e964ca4ae3d50912588aa4b920ac91112055234ca94c8a9468a92354a22ad364ba6669d)))
(k 7 12 0x64c35193a4618c3325e25c84f95d3a2a44a4f1a7a7c2ad82414cd54b0c86a3274b54829d2c93fc54749f24345d30c98aae3a06937a7cc3948f59a93512a669d31d13e33587294089688d94ba592c519a9084f9026a94a958c9ea08940c842d47da7ca5d30b074ad4fe2d53a52992304a912a50b34b912a669d42059a74b14234a17c91d4a5d2788c519a62be4a92e4e9a09f53f1f)))))
(br 83
(br 100
(br 137
(k 6 11 0x21c90a8a599bc1f4814d8531949b51c811aa78cc4de1d5211b4299366f27a4d9ed2e7dd8c4367296a621e32d242245e33d4c6be22c7e8e33d08d3f4ae890ea378f69b4b9394c445cf5f757)
(br 116
(k 7 11 0x2066f0a5ae89d3550d5d8bb9088cc367207f69a74d58acec102d33ec6f4487d2046d04da06a64f06d274f640c0c8b4b8869f58220b4f4f48913d3690d38c654b4504ecce222949d828a51534b51e6a9b4a9a526aa343d8c69d8c8449368c9a681031b4d1af106369a760731)
(k 7 10 0x10d0fe55e32fb119869454c6067d84661a123198acec81a1b450d381cc4bb2f0891f64a9e81f49f5f8689d12252c3452b563258cd312544c2c195f71904faf84d9f52e69c368a45663210d31ab15484294c1869ab339d8609942ccc1789c4608c132c643063289a284093a6aa84528da1b4674ea2435576819e2549f66305)))
(br 106
(k 7 11 0x26256be4e9102549d31912274ad444c40c15f218dd23a459a63058ca84599f2f11d21d6e95a898aa49896ae90a3bf662a18c88aaa48aba4456261faa12a662f9829152722467a48662f9789bc7887ea544c8a550c86323e4a2a64a982827cf440a6c47545a9c65d29710252952415e218c991313ae328107121a818ca95d2d3)
(br 82
(k 7 10 0xb50ad94a5c5a92ef91296088f15a817c9d305142113053a56a304a10e9a290540ea68114248505609453add30d37860a5460c14609f32114581ba52f191125687b182909ccb31d243a2e32fb22211a4898dd2d3)
(k 7 12 0x32c6478c4c514658cc14599d67c91d515e2414f188a54454eb379a64bba4097455453ae42d38883ec15297c876c549ebe44bd15e2ad23aa291950921415194b9293b5f64743e92b4578b0474837aa486a5244b060a1fb051d319152859fa82875242818cb052e54c9d0c19e876b06422a48d74d8df6c3))))
(br 75
(br 118
(k 7 13 0x264c10fac915f609928908978ab4325425c8f130450a64265e2b9328c109d64c8511172a48b313cc927e7af14489f905a2bc4449332156c2c113296089fcf4fb35498c15721425ccf48284ec4ceb90a2592fd20a6684868a99354508a14c912cd78881a0a7d2853d24282a2592d317222c8693c4583e9bc9f131425c9313ec15929b1d642e5a245fa355154b4eb9785cc560a264a5324d51ab313ae4319)
(br 78
(br 100
(k 6 8 0xe91d7211722a4fa990b97e945206eb8c936b50a93e92134c8d44a7a2044f44c1a49e40ba537250fd2a4fa46512c3)
(k 7 11 0x89334e91e28c87182ae416cfd7d878c4ccd3a64aa90b574a9440919232b578952415251d6b574b541fb058cb0ca0905389a626b0528e2d66a82c2cd3908a2a3afb414a29d741748712a444c948294569ba4414cd3890554921335a6ad8891d3348e99b5715a4d5722344fce6d31c59b2110b5c90d2e63ab5789214747495b90d145154174bae3299))
(br 68
(br 97
(k 6 8 0x232f920a8891ae93348892d25b054665211d96c6502c10fa1d30b40d0247b248899a334ae3992d46502a9)
(br 100
(k 6 8 0x7142c8d1fa3ad458c91e3a44660a1f5d3452b913414464de43bf572b505d44c40ba536699137e88f206f12051b25)
(k 7 12 0x54982810fa469825699af11f278a3282ae45493b5151d2a4ca2351d2a4ad7885b1fac1408ad474fd5cbec3ecd390945398732427d22282d15e225a829e33d23b192358221688c850511a96c4ceb232858e99a8ad4b60a88d1440cf1828eb4b50f1d5a8f947505135475e24860b0b12156a3a75c64d35c92d3c4584f9484f19a9a6fb1e234e43050c19492d7c882a0427e0ab91ce4278c2d9a99)))
(br 93
(k 7 10 0x2845092a234ca25502c11419ea32b91d28ca94295d2136486326f49572d527a7493d7e919233211733d10a3eba68226c40a84b992b24508e23e87d6a8e93048eae4ca2e4a11f4609945c9456499a710a0ba4da90b4e7a242d52523ae8234e42b911a668b9336422528895461a2bc55a1d2abc74a3a0a909d345038b550d74bae3299)
(k 6 8 0x8999aa93044a882b261b2b125415929b252265e23c4d5335f22ae9f9e3130f13ed15933d1034163a304c94168b19)))))
(br 67
(br 125
(k 7 10 0x64b14fd04a54b3f7c9e30b048cf62aa2a5a09daea2ac913aa599c645c95a324b9334ad448e91d278a24ad4685d912c97e828672c93e4f14558b671d22648ca95f2648c9a282354ae91fa6288927b253a1f30b4647e827917058cb257222519076c2d354651281232ad1318ab25e357)
(br 145
(k 7 12 0x15a62bb6524661ac10ed8ca8431542b929eb3ad2464c548935464c5a28ad315193b6aef10ed2249d8ca944495a224a11f278ab4fe3e49ebc66a28b051e22e60a513ae32992264f450c14fe40d131f3059a9052727ccf5fa1114a4f1a7c4c284f186cf58a116a3cf486972263034e89da2c1632c9)
(br 65
(k 6 9 0x232c128482ae4609e25c9924ce32ed20a648e63250516b194097278a242e60a788ed30e322068d207193f5929d0ed30e3216de243461c5592c5)
(br 55
(k 7 12 0x819fa86a32c90ad5d9126a99276bc4869394356a435921025c9ab4f0819cad4c3217411297ea16ed8c90d18253df259c2de357222445d28c8c18299225a82b04e914a609d7190b38c98ac986844c14c95c8509d32d1d21fb477cc147eb242ccc25292a166ed1d543196a8598917cb548c84ee2aad3f905305154648aab5760928d0812b67e7f44a65e387)
(k 7 10 0x3e5111d23e4fdae8ed314899c8e996ad4314d574852d14d53ad6a1dab914a75c348ab5543190f94c8a2a55825c8613345c9ab1550915334b9515130504ec4515173059a8bb415fa3a58a1da62a3c989d6a18c882a747eae44662282d1512c9)))))
(br 163
(br 51
(k 7 11 0x54bc43e9023a8e94648cc8d3a76a84254cd379da8d0a17c972415e274ad43a8a95d9dad31a6305da28489112e95aa947589b225a61948926caf89b91906262d46984dcc606ed8293f57c315224d9126f20a5145dcc515a9878a44a123cc681b4dd2c9)
(br 105
(k 5 7 0x414929dacd10237a4a5aba4909318291524b3113aeb74b248a881a268a22458e4315669d699)
(br 100
(k 7 11 0x3ae2b233c4262a122516818f12a44ec544c9314e9522a517572630320c142cc54a2e263c462aa68a18aa998890a14f1097966c5a2aa4868f162a3290a6315b1911455d60b946489a2a630581974b189d758449424d9be06e9)
(k 7 11 0x609d2b5414f10f93a56a829e35f48c48481ba56a484e98c83e59b211215cc55038284592a7499b6340de21e2609f363172668f1a2c0c74baebe1e313414cd0ba4652a3c60a14278a2d9b632264452a5abaca88f166a330391a6427656226829ec469e2254cd509fd663c4548cd4c8f14a9426f1525c94278c8e06d5))))
(br 79
(k 7 10 0xa09bc8999b231aa3e4e9408e98c89533646a12460de4f4e940c2e82f1242669d2d326a918d30c1142cd3f9766fa08a921ac113144ae6670519a112cd7890d28466bc413d2dbc513056082dbc4225368c9fa78c1572ed)
(k 7 12 0x489424a99a74d747dcc44e92b050ed4a99a749234d4ed82a342d4c6284f62329d4189128495224de8107d1192060aa10f92a502893d8bb1f274a24dea510b4368a98844a05311da98a6e264c4a5204629126f74831a8417289278c69b226a284d8c6549e27d98a760ac9))))))))))
(br 83
(br 135
(br 97
(br 75
(br 89
(k 7 11 0x152609a2979d40bd8caad825d1523c48c92f7aaad820e23ca34259d5a335444232991193cbc57a3c42f8bd3faad82548991e5a34703c8fa25a351e2648d255aa2247a9f49555b244647a9a2789aa8d64894a5444aacf16088d12cf1141253314ab55526f)
(k 7 12 0x1274bc4d9a31f12a868a9304ca1bd364750d68ca450df2434f5608529030904da750279265a224f6352d933d10d3d5928c844b0464c94f513d5291a4e97b193464215264c9413d83190c185a96f513264b44f2304a90c934686731194a5a264a3d2b170a9324d13d51947c3c481609a33d3c854c360a23e9bbe5112521fb294661ac123205798c6652204a551e3ed111f4c48cca50d28b252b03))
(br 96
(k 7 13 0x27b190acd5d4b8cca442bc50d12109bc65033d233293cbac898d1408653d4d11530d086a32595585d294f29b428c90fd0ea3ed0264cf4cb19052aae3294b4464c352220a651293a97a790ca4093d78b25126709564895031a4416a7d5a46511689ea793250249ca9096be511465662a53f372323267a7e881568fb2909564c34ca04344acc26285454869f5584498cb317a262815692f8690d99a7de27f)
(br 84
(k 7 12 0x7d3d4d11a3290c94a9cc4be067f23e11aad0fe9594d343d482c7e2244de20e705226828ce8d06319d3a788e67998a248688d949aa52d058889d0fe9521a9121a4c52a7a9ed921cca3a0a979fc4893c889129f78c544a53123298d64e626294dee2647c4a912354f10df2956cc60af909110537a24ce3546ab247c9aa1a33546c4c469aa25268c34d564cbc989a286c14feb30466534b3ca0aeb)
(br 72
(br 100
(k 7 12 0x8a9be263c98c93a42296968ac5d030c50ca959e91292862cf61a21a4ea56320c731689cc6292a7c9124be067f0e24358a43438c6498a1ad15290d2164da32951174e8dec58a93112b3d095a2c65f24f0316974733855cf5210c5868689951a55cbcfeb3)
(k 7 11 0x89194f9112f10789fa8118c9e23229612465f27893ce63c48cbe48a94a27b037c93cde444893ac2acf1818651e4c6f93fab484879227152cde2c511a448378e7192354a2648d295664f41bd2990a35d6d1))
(k 7 12 0x464ad3cc4418b299883fc55320fe82b551215a92c24b34545e894b1503313cbc44683c99c3c91a6aa227f5988926c2c9134bc75949127f222791128c833c4e528d98827d2990a35d6d1073688909e2891033f9213c513250fe4dc34c5a6846c84f12335927a86a962a26c3e9123c8794d8d1468796299c9ea3224a8ca058a731153c4c64152f819fe62c9)))))
(br 82
(br 96
(k 7 11 0x1314bd292071d0953a4ce759311d27a9d44655a74cf4869fa7493356ca4f22528ca2d6a474f942c4763224f2f42d1d748fb7ccf44c87d344953a63b294ba0425d038e8d193827a44977e8e93d527859172663a62e8199c3c90a4a50b4093d36ab)
(br 90
(br 116
(k 6 9 0x9bc649da4f211aa345199b84f22e771f14d88a33331a249d421cce22771949e5e49c93c24acc652185823c9738c6493c85ab3d0913451a21a9112e4791a4d9c4d1a4a6729)
(k 7 13 0x13c85a3b19216f50e21c4978e9ab0d226244a8a05eaf904793d6a9c6324a46aa4521868ab11997a3d0d07323ce33d7ab241ae3252485c247ebe423a8f1033d358f3199b88ec661a08135c65aaa11190eb8ea172911e45cbc94c4c9252497a168ec242748123e7a90a2719089bacd64bd1d27ca4e222c949568d2524f6327aa3cba416224f489a1b2921b0903ae7a71478974690245c65aad1))
(br 94
(k 6 10 0x131449d247b247493e1e4c6a113274919508e9a29094644649b42e7ae9408a105593ba4f504c9033d74943194784d92185ba556971316481ed3681102ab0719890b9090b889e442e4288b25d29d)
(k 7 10 0x689fa7340c3a6164f1369d094c36327e89ebe5363d616971313c90d22a7c9ab318b90b1ea68cbe06d311e1ac49e166755846ba41ad1ad14e86aa844795f1b5aac913a6aa3516b313d4a50b1aa971199ea52466166aa46122044a4f2469569125248846a4556245aa977c88b1293786b4291639b4c235564a509133196aa5da2ad))))
(br 117
(br 106
(k 6 8 0x4a6262cd431916b090ad90a7a2628d262a9898a12d4ad8cbe44853213294c851a2355a253135ab442a5265091a13268d0ca9379312241fd433d5e84a68e8d1a23468e7b2526f14248a4d6ae9)
(k 7 11 0x4740ab2937a3423d2e4688f4343eca4dea92227ca1a505113e63ead10d94b04436524a4f94a8f9898a0a742747da09f22527745e3ad313a8d74b1446888a353a2a469a7468c355a2b43ccf49ec341d32d0e940cf50d3cca5829f222848424f33d748f90f2c10814b838a756a50c51e7b2713a276823d502c53cba68a3050927a6293d0f2c539be431502282c539ba66ebd))
(br 77
(br 100
(br 96
(k 6 8 0x7b869e49e9ea74a248c855a26627a87f27a8174af49484a52e8196845c7d31262f19e85722a98d061a95242899214b50d4a5d23e427a0e98c9c2ba5c98bc67a7d)
(k 7 12 0x78a4281d046289d08d62a462a2440f2e9a0a744a5a6315168d9897c1f53a3d56a1e2b546a168911746902204f1378891d48d1453d531448fa10345262f174af4ae0fa9092a4c5d3412327a9d30b55a5c4c6663f87498ce65481ce9a635a92e56498c1449d337aa62e9819ec7aa264cc4c52144af5d2629193d489af440b166e1d2f544c4b93d3c923315588fcc5e2f9))
(br 94
(k 7 11 0x12f372ac9905d1544d8c847502979b827a247d55b04f1137262ab7c8b52327caad824f4c54c41f6631d78c4c849134255a0899b8812752ea90a95686f38bc6630512e3044493ab513a2ab0b40a5e8a25ca3a624ba242247d2067a99b05564cc4f64e9724e8c93d8eb044f533a692625ed6accc5e2e9)
(br 76
(k 6 9 0x4549ea26f920a4a4f18a90544df2a920ed3113838d37cb147aa3a3c44a9ea628fa869e44347d90a0a89aacfec1)
(k 7 12 0x7934c3e502f108169b447c85d0c294a060aa9078c4df244d22548f108d2f9f28174b1415a7aa1a792e88ca6289a3af12529e88fa6661262869d32909aab24f939e33d3f894a7a4f27a9497d167940b0485898a52817887aa26917c8f122e1ec89a6ba4899ea74be56a3c498be422e9d748e97ca058a20a8889794cc5a244ce90851d289829741f52e4744f094cc50d3a4c51949e9f3fa0582ab))))
(br 72
(br 100
(br 137
(k 6 9 0x1154f4772cc3149e7318a8aa52788c586a2c3b92e2cd1545a3498a0e8ab548a8c118c789c48fbf67af9)
(br 122
(k 7 10 0x3148d22a7ca169526e18b171be1a1fcd3558b3305158588baadf33d1159e93308c9ccde40cdcab7c91ae90751bc7ca63453990213c62a2a4b1a26f8684f0e63ec2cd30279d49a3e8ba7f5587322a59d8d1f2f)
(k 7 11 0x315074948d126345561e31585cf41763268860cf6166a8b346c8440a8e18c9ea4b15859aa950b3469aae91d21e33d9283acf4559e32515694c662a45431632a6ca41f4749d4be368bb3d988b324cab83cbc37868ca4c521a9ea5d0709749e7a43652b3978b3859076a9f309)))
(br 106
(k 5 9 0x1d29741cf904852927a4de2125434de49ca6124240a937d662a94bc40e2f19ebe626ad)
(br 76
(k 6 10 0x3c62647a5c0da46a3a4b4bb4444e52426b627b2f20741839293c4ab0ab88bd446c4e2a3d48aa7a5251994c4df2ad046ba62a0f3094460ec51a2628973283e8fef527a1fe3ad1559132064bc761ac1)
(k 7 11 0x234409194a51378859ca53584a221a6811022533188a35d2c51f244e52868652064a64e7940b04468891d244d3507094b44e93a91ab31138c9d24cdeaf95a834e5f29217110fe344be8d08d7aa26f9569292529f25204f749d4818cc747492f3a5ea3d64f0b23a4a4465033d93a26fd0989d45d599274f9fd82ab))))
(br 122
(br 57
(k 7 9 0x5aa24216b5315f28134428315889f244488c1c1032f69be58a9912e2227954879264a97c8ab15218b314e9e4a68897cad493893d14889033785a5dd2bd1a21f5a64a915628a2cc498a04898f226f0b74a5d7a1f32f2f55215174a2497a823ed0d2a2e93dd350723296be56ac9)
(br 62
(k 7 11 0x25c6990b4bc4425622a916a26e55cc57ae90996297a132c52d44b952bd47844d16c52d502314b555be41fc971028b9b89383f98e161fd8b37435321fa859d29705d449327f55b045498215331698b33f886a4f313e51622440d6a54b4c7ca2c2ad3785a5c6a264a8a24c1060cf4c5a0a164f5137ca044f66244df28f4349ec9)
(k 7 10 0x13a8174b14ad102c111231499ad5022d5a212e811f674a2582ab04f1e51911940912ab608234f21fd12ab10b4ba04a39024b947446629d74af420707454fe2ac559fd8228abd2b455a1ac14ba64748f94c67a628235669722c9ead51e16a2d51e3a52e812647da621fdd2895592f2648aa361ac9)))
(br 62
(br 132
(k 7 12 0x2f4d510d9490b9293d3165ec9152648e925f250a997a1a2655b291594c90b5e92564cf52e4848e8795e9ab2504bc2d7ae944d6c2055a4dcf15e8ad6a84be4e49d2f89cf43152a4e87b549dd933127a4ec5699273978bd27a94ab64217a628c53c49764cf41fca95698b2989be41529f3c8649e65e1a6992d43183cbc4febd0fe69b267a17aa90a5cd68288a644f5414a9324eb258b07)
(k 7 13 0x8a9aa12f83cf49ea5f1511254cc60a2a63a2d4a91aa8aab4c594bc48aba44a5e21dc274c646a26621c4c583b244a4c9978f12643faae3ac10ca5c48ea6a989fd1248428ef1354ff31569358a8a908b468ab27c993f952ad948558fead079284f13faf4c90e27e825aacfec19e8c9116811933130441cad988ad94bc58af9))
(k 7 10 0x1a6810d18bad4c523a4e91d7c88292f5b283070556272954be55a991a24490d224d1408950e2930ba37b448912637a64466168156b541e64a8c890c9519858ad224534f9898f2a19e8f96284e9528127a85a0a890ee42d279ea5c628f19ecc5d2bd152434d15a93141d3a859310977e9a70d346520d13fa7469a5450af44ba0eb59e84595ca0a5f073e58ac9))))))))
(br 143
(br 105
(k 7 12 0x40d1120688cc507474888e93260a4862a484d520a54e42c983868c144462ae98e82a476bc55a62a7c549d2d505f4085f46846ca4f1354dec998a6c354d19e888a664274bac469323f512435213f5022421171174a629d12a749159887d90b559211e475026aa5f1924f210718ca1ac92168e881a731d9792790894c760ad121a9091943672234479270b3564e75ba56a04fa17194090b39b455aa5)
(br 117
(br 90
(k 6 9 0x94894c347eb55a21a230486a863aa510250b56333d23a355a288862ce5f3132222227cc654a45d19136295a28cc35aae9)
(k 7 11 0x1212b490b546a94a354a51516aa1a999089989b4440d326a9035eba462a1a6a9211392a61a7eb4481ba4548a57e98a22674af512294c59ebe66ea115a355072830d6889baa4c5748a5354529ab213a429474c761a6a9bc2ecc152cdd4212ac30c368a9468942d50869da99295a2254a522e99285aa355f3210205416894b0361ba52f19))
(br 147
(br 75
(br 82
(k 6 8 0x25502c120696a0ad12526aa0a9097b190fd9e9a28c93a255aac909d8893d222d19b9f61a26d0f6b58286acf51d2bea99868eaf632e9)
(k 7 12 0xe94457a1fac164a24608b364cf45e932ad1a2549d211940b04a915260a221fc8cc8502e95e83d8ea3ead417cea3da742b8b5468f6f1354829051aa3ec1e427ea05929b08d0a625a0592344ad3a532344e91cd29166f10c9909d2d549a44206bd749193a552232651cc81608355fa88c644cc15a24acb320a74c0d92c3))
(br 125
(k 7 11 0x76a52f13a41168998b2494b042b4b5789d222d92871524c4b36498239b0c1db1526a5ae830778899076a7ccb2960827d83291831d3b5218c88923b1974863242b31218c874c651a8b64a446089ea328b6486327c8b16a18c9f5d9168913e45c65d2a5)
(br 155
(k 7 11 0x284d10c344ba4414819ed36618c348b245698630d7a44454c151a17b05789423a44d987050c38289174c0d9331105688d19a8449f49130e2221cc30fe43a4592b31a21fde25091116a9b5e986232650554da043b5050ad409da794dbc4889da48a853e1033da6c9130c3c5165d8fe8764b04305d24681f87343b4423468c2cd54387e3dba56a1039eba439b4488a0b1950847a2d92a5)
(k 6 10 0xe90a535507908a574c64226c13a57a6a9193a54ab51112ecd5528fd60b24306222d4914860e1831189bc4988ad1d2bd2a4b5324648b53268a78b0536619193a464a3c4ca32730b574a754b05))))
(br 129
(k 7 10 0x304a940c142366a305daf11e2549f274af4aa9da17af112e9d8289774b24a2a52414a98e7190e94093a9b4b8d12b482c64324f982a6e6ea523221de2434f18283e4d1828bb937058ca952f1d07f5147e87f549be0a1d2911fc2760a98cdd923a4979d2c90c913aa93fc1448c648ca0afd2322a4c13460b1d1d24349523298c14e96490520afd20a295d31968d152ec3)
(br 93
(br 82
(k 7 11 0x24244a0a2429ba050d8ca841bc8cad4fb40921232972d498bedaaf91fa508859e4a11f294ab494c360a7d86f15a3792e810de4b8978ec3632c116a4ce0a2430b7d9330815ea1aa1112508e2b51375e93a6acc4508a199c7632e926e515214ce322349b899112272111b314e874d45211193686d455199987d90cc5aac9)
(br 77
(k 7 11 0x1f2b50d568c147c90288bc47e881908b53f4aa3e878a5c85b068ac920a2048d7888d10540a6af15e82b50244953052343a502976a878be4416ae2047d9086f99b559331017a6aa2552609be0a2348a8895497a2f5826f7896a1054488174af52f1d)
(k 7 12 0x8d3ec608f168a644c51578b547d86895af13ed323ec5aba4d13c5aa1b48d27ac51126088da2bf59244444ba45e9aa0d5a3c545ecc4de40a22f11f6788fb222f15eb047e911484224f628a6f46bc70a3c5213f58298b24fb13)))
(k 7 11 0x1e24347cbc5926a9bc3249f82cdcfb1d2828f1183053f4de41482a7e6e3f5f71d1370e6869aa4dd0d609be0a0df2b64b0c5e91a414f96490530474af63a16b1913b9093b053247ea0a234b58ecdc2d4c90e923447a9a049d193458cbed4a8b))))))
(br 131
(br 79
(br 117
(k 5 8 0x5db44a915b312970d0ed68acc2be2ee9719869aaa114243486c655213d3b4f33106f99c358305)
(br 93
(k 6 9 0x26ca5152688435829b294f3051099b94aa126e2c73752c21e97338483ea222335776cdc3ed2e26f12663150e13a409ab092964efb)
(br 129
(k 5 7 0x9ec9e6ea1182ab11918b2f848bd2b2ab25ec51033d21248bb64ef1)
(k 7 11 0x9121c55bd43786f1e5e2262c155a6c8293507d9998b113b5e21aa76a4542314849e27d0ed62982917d84db0460a45572704d94ac13460a2b49b2443b55a7d102769222331346b15e207f78bb4a53043c522c55086ac24c10fe48bc5f63c43447978c24a518a20505142688f311938c5234794d94b372327aa123d6aa3e4813c4bd304f252bee668b))))
(br 151
(br 82
(k 7 11 0x2d47d956c13244685096a8135460bee4e8b19246a4f031634ee322360620468a742faac8c992d593a5c12ed57c90d3ec97609424849d23298a42d527685c3592bb10d8491598a4e06b99a42c95d9193455a3e486b2486b44868f96aa856ad3)
(br 72
(k 7 11 0x32446612ed03d592fb2acff3316613afb2acf14c85655af1345aa4251916a62bc5da13c59a5c7d9567f64c9c1a27f558c518b0d115544fe5486f62c252764c0c4c8f1425aa5a9096289e98b0949d92d3)
(br 122
(k 6 10 0x304d11820f3333f8c14b893a5d7afb15260ad4629f26892716a970f9999fd82ab18a548c57c9a2d310d4b90d698d39990325c86b4d6a1253045d448c134532ab20669c34fec9)
(br 132
(br 62
(k 6 10 0xc505e9e6660fe995dbec2a47f5ea845e9aab513224f3d4557a2edaa1fcc576bc4315322d5aad309e8192e27aa890e99a424f5d9333145acf5a64f4438de4d10d3790e4f556792ecfec9)
(k 7 9 0x62aac2a29ebed5a2ecab2843fb4d8a9912e6984cb4d765ab542567a0fe95988bb34ca98687f5089524c4c93a7f62b248183456ad545899a06ab266d50fb49c68c0d3ac93f8d53146abec40912b518a4a93ac95d8d512a50b243261a50ad4515322d46d64b15a687))
(k 5 7 0x2d502648a2a929776bc41324f1fde2bb07f18af9156c13463a87)))))
(br 63
(br 175
(k 7 12 0xc91ea84a3b3d415211e26ac4c6a9923e5091ea254a184b267a8289935484b2642d307d4b94208d56982637d93d0fac1788ed484609433d414f15e892c2c85c8498c143c6163d4f73d64864c2c205e264cf489bb5aa1933d0789927b42e7a7944d572718a28498943055e850c65091a250c85aaeb)
(br 167
(k 7 11 0x2347591a3f07ca128b2cdaa2cd92871aa35592356127a89b212f13c8d57593d819bc4155a3e58a3e5096a89e9ab093d592d30c942464bd6663264e59a06192f54251d40c84a2a3e4f33349e7a1f3334752782a26ab)
(k 7 13 0x13d064a1e826ac65210ad4c97a24b03648559933d15669a1c55c85f211687485ab3317a21d5621a5098b33649a64f4c534df32b0ab7c88ad0434d92f99e899234f990bd4908c1829055e921465aaeb0f2828d52824f606598d53246a99359416a6ab43c9c4dc6f5e8872cc6f6a8c52cd5713)))
(br 55
(k 7 10 0x1cc59ced1314a142a55a90948bb413252c24b52122444ac86625ab267a1f3314248ea558ad30d55091d4151960850ad482b05da1325ec244cc658aeb11aa0a3a26cf5474a918a91ac91d0ab6098a912d67a17b4114a5e902b50bd549830523427ab58cb55d61b5331253ea6291212ad11d828c99ead47c85aaad9278b15a74f)
(k 6 9 0x16a4688d3253a5048d78d2c52c4d98b3d81aac102c5789f2688f93454a1e27ccf5056a82ae7b09043b15225ac9d92d3)))))
(br 151
(br 75
(br 72
(k 6 10 0x2327322af5232464e70921a8ab0c8e839ab612d30e93d5563a4a5bd4e6192e961c0c2acd52786511960a04d51313d5196093d68836cc47d64aacbe0e94654ab53251f27)
(k 7 10 0x4c5093d4568fa1d2fb4654a7ac9c858e6a5b0c3a5195e99217b09324fa1f2991d2bd0d14c9275eb25ea1a65f206699cd131a274855cf51564c9d4a1aae9344a5a0639b25866d0818e9939ce122247ca045490b46582bd2064f52993b25ea3a4d13d489c64748e94a5ea8cc9d4ab5))
(br 105
(k 6 11 0x3a5194c48a9f31d064c362a35450bb4488dac9989f3090e93456a0e937d3c870d11d28ca1b095a95a5fab8bb2b4869d221a8168ad49e4664ea5)
(br 93
(k 5 8 0x5ead4c91f47d8abcc4c13e50964a1c8690d21a509be32227571928cc9df6a5)
(k 7 11 0x60a96c914a60a96b524a30498b25ea4c4c18caac2d5d26488cb245aba54a1d254993439893d3b5294e41024cca4eda1a964f60bec8c90d466127a8a121252982b51154c612c91921dabd32662252e93254a2f4ed32582fb93a2c9b9271a26098a4f558f909ec254ae918209f0b315f252bd56a122c30c161ba49492739855c9c1cd822ad230b122c527bd59303))))
(br 79
(k 7 10 0x93a84244a560bec18a6d245d246484cdd4210e1f33d7a89174b0557032627c94a50860a95f6bb1a25495a57c6894b4b5d8c10a55dc6542eb040ba522109122e9988817cb150e1a254cc474c542058af94d8ad52898c6454c35d6d3)
(br 71
(br 117
(k 6 10 0x314a915268aec3a42967ad161a5c62a844244f5431910d425199eb444ce32f90e24693312238cf632e95289eb449ea271927aad8a58cba5aab5)
(br 147
(k 7 11 0x1ea748d5a5ad4c92ac245127a8b574bec5095622d924f4f5344898a19ec6481a32e95aa9417a6ac65420a5459775f649562a4909222ecdac97dcc4649563a5217dc543a429632d16188cba4fd0a18cc857a23255a4446c843d69afd6483455691192f51a28c93d74a956a97)
(k 6 10 0x1d28c8e7090e6f51922f4c9afc4c689924851a8c8c97eb0d3316a3e5923e88caa49922a989337c8fac97a87cad4c943aec16b097485aa1dea284464e952ad45aaae9e1d21a33d8ca5d8703)))
(br 55
(br 167
(k 7 10 0x26ea10f5608c548b242947cbd5023e476b2474a94e6b50f5368a523ac13e56a23292c2d1d48aac44ca5508c12944498252bf41f5317a9b5923d509294f95aaec7c9d2464e98485698b3d3a4689f2425926d2122ae069198b4c3b6329b87ca9488a127c9d2bd5a8f96992914262c4ce9468389a25a943133a5aaeb)
(k 7 11 0x2127a9cc9b16a649db134cc8494b133217a87aa63214d87c94a4c992731924d8fa284f952a04529f298b5626bb0e97c90d0b55594a6aba61214a325233d242730f94aa4274a6e62d322674a3216b134649eba502344c1182f93a43a58a990f9899d2bd9b8c11d23a582a52661a1195ac4c27b195aba5aaeb))
(k 7 11 0xb522d033ac315d65090322d925ad2c11931627451b58232522344c13a4f95a91952c14a917c9a2123313e443b06333d16a48ba606ab14a6a8ab294d5849f22ac42e32a56890927b3164881a4455b147cad5d2d3))))))))
(br 131
(br 79
(br 93
(br 120
(br 102
(k 7 12 0x9920a889daa107d1423ec4dda4453125ad11120faed4453325a8a34444ed223519b896bb5111db2548488c7ebe1f5251db314f45c9123edb4449721327f50d46469b1324244cc951223e8923e236427d6889b1f57217aabd3c92a233b1023c95936957484fa9b50cd42227d3463e1f4892aea115750bb42db453396933346430b03ea242da064a8484cc8d98917237c81fd1a8128622204a12e5dac5)
(k 7 11 0x2b3194c9dac109942d1976b4476b143460a6a8a9316b242e2213f3fa65da7d2664ed133f84eb44c543c244a8a93e8919f5253b542494ed6287d2a4a1112c52f61217a613b4790ed60a34768f23b60aa198a6c1f4ba2745d1f66a1849925c90d34ac9b5f24541f68b1f2af2348448d524dcce0a20a3c97c858675663262a1c92a662546d91a6c859578c92562c4ddab9))
(br 80
(k 7 11 0x48476c2489a42465213b60a9b2422f61276b345494a20a574d834b14999daa8b450966a0452888c2c84a22c566905222cd4d90514b99a768fc65d70d1da3b4f64744d98b3d3b502204752427d8290527a8687d8aa944de4e4dd36137333ae1249632ed3c855e7b13132eb2ae75bb44e52189c2c2667a243053e9218e84cc653176c9c1da6d3d902c54a91d243350f684bb48e9da90c8c76c159ab9)
(br 75
(k 7 11 0x6689552b544e886c44896688cc25aa991ea668cd4091986b0466919758cd434812744ea26669d699a891333443632eb76b4451521242fb0fb3b66305938f924e82c86164349d14a254877696c22686d453d409133ed4a21d1349dda6d23e4ee1a76bae32b9)
(br 70
(k 7 10 0x19a43a741f6d5528891f622a918a26c988898ca9444b35aaf9266416a2768a526e323358a2a276cc452c6466b166e264a520a9b296829daeb86b04274d503fa661a4ec750e275ea2623e96737668d5435d6d1)
(k 7 12 0x3e43eaa49ba1ac128224f31306661374cd3660cc5dab91da66941282ed13193a333348572d11822a4d184868a75ea2660fa5d93d0452c5485a3293bb57213ad1242688c53450f0917a7c982265a224ebd90bd41da7911999c14be1da792548cc164e08b238e2319246d1196896d0e2041c5028720b2790ae4cafb)))))
(br 98
(br 135
(k 6 9 0x3d4911ea22e125ccbc4891d2449d5ca54126b98ca124dc3faacb97c9191270911615aa94f612f978c4c4757278a1210298aac2ccb9206629abc5f22643e8fe50aa622cd)
(br 129
(k 6 10 0xf13d478a4455942123092e5e32f076bc4a15ca542e476c248683fcfe6f11509574cc88a132719c455335493226476a861248df27f55884972ed21311063919358fbe5e2cd)
(br 69
(k 6 11 0xc12e48d0872224d5113b613133366e5ca8448972424b94399a26c87336aa22abd0a15e972ed89bc4284f1849364250e5c85ca847c972f1668c12e48d0b966a849b33)
(k 7 10 0x43542558a913b5ea449b21de3091f621d56f50918659bc45423e453e462665b11558205f2ad78b3460866b051a4645ec2499c44ed2054211589aa43b50ec11da266a9266222aa9922276a8612cd5584697a54a445693d5e9db0924a848c176c4c88a1276b35e327))))
(br 118
(br 92
(k 7 13 0x910cec108fcc52260a8447d362627947e4ef10489e47899a5ee0b1f9383c90f190ad78942668712929eabaacc64f227aacc65311a24382c9c564f23c59a82a6e668b22616e323c616284a99ab1f1e2859b424a79175269193a5c89825e2699cc64e1e5050f24aa4449d069d12f4e5274993d8fa5e32eb)
(br 96
(k 6 10 0x2235950b344d8f166a2c4750e3459a23455cfcf189a5c2ae3a28444bc59b03222408224a1438aca92a1669fd561fc4581a479aca84fe9b1331fd42cd78c9c4360aeb)
(br 94
(k 6 9 0x33466aad43111568c92726ccd0feab50c2422c7f9390b22c49d42459fe2644d362969ec9d131f4466124653d9393d89a852213685909444999393326d1321288933273fa859af1)
(k 7 10 0xa589189b44489093c54268b3426f090fef166c0c8c86a93b1968bac4b84394ad593899a2c970a14fe267f8884b8fe3e94b276888b262aca7e7f0892653f3f9f424e7944cfe9b78810e4dccde28b24e972321171326c877887d21d427f84850933868a149c68a5daa10ed14ec65d6ad))))
(br 133
(k 7 12 0x4daae5a829e2cd031a3cc959b3714219aa93e932ab888a10a14caacfb60911414812743e92266891336b21f48725acd88aada2304227113e888a659abd0fa2659aad2423366a0adacb360ad178c9c668fb5ca761e2ad3047d9e24eae50e3c4909f3178983366e548ab4cc447a9f6c1049bee42b91055c8ad09d9aae532242b97dbc64e97)
(br 138
(br 92
(k 7 10 0xd554c3cf146454c1459a3e4ce1e485f6829e33520a20b1f45a94485191e61e8290f78890bec2a4eb565064bc644ce6290c154a9d1524e8f21e51915305758f103e91e4e794583c8695060b27127232eb3caa52e93)
(k 7 11 0x7d8ab8caf45e9aa2b5f61fd562ae229908ca2224f11669fd563aca56aa8482a1a6a9054d92252898a1ad53ec1fd42ab8484d87d93aae22a921e49d2e2270f1427dc9c4c5367a89aa859b333fa1ac1035a841e4fe7d5e8931fc8b03e933591524cc449356c9d3622c7d1bc4c8fa17b0f379fc1f516938989393207999a2c439fdaaad06b3f95a1667f3eaf612f1))
(br 143
(br 78
(k 6 9 0x10543d5acd07d2f41fd32ad66bc48c899668a53ac919e2cd59b445299aa905064f217d893c861e4d5e2107033ac90c3c52a5e321530f1214992152c9e0ab9)
(k 7 10 0x12b3378b046084f64ef15ea44a508cb04a9869192a5aaeb0f24844f4f3197590505ec841f4bd23c164e794596314d5056390868d8e0b27232eb4bae460854c6412f2d4150f66be5aa1f249daa3e5051356ac94d159b35e20a6c864efb1f290c3c548bd3c9174bc644fccd7cbc44d841cc52125e4e12e711169b262a9152d187c157289))
(k 6 9 0xfb2ac7107d20acd3fc44354fe2227f3e91166bc47591166b44445053e882c459aa9212788f514a66cc5521c420b3144552a58caf48ca42294f249d1982866cc44c4f2a50a598c1552b9)))))))
(br 143
(br 92
(br 73
(k 7 10 0x78c2d19216698ed7888b45ced8c9e42c7456991975cbc8ca922a68234c98a824667727a28a0aa4a0c9e1f0523258da61a627ed53991943d6c829a63463363a2856e82d3465d641495b54959663ecafc949f0b04faf9675ad5f95d064f21)
(br 118
(k 5 7 0x3ac649aa505d69b42c335f6a09e25154182c9c9c88b27aa0c164f19)
(br 78
(k 6 8 0x428f24b22c939d6175524d9ec49de2908cd174279ece2282eb13da6991059890b8c8b54650590a949387b0f7273ada6069438f6b545d36c9)
(k 7 10 0xfb2d4d127e4d96a68a041e5194166222e9b90af40eb90af53617a9b929a253482a428ccf56ac90aa2b4cd389a63345451993cf44d64e75c86d633478a1e7e68a641374110319439210c341232d1242b53d813e0a7b232464721ece2874c899136870955a9ed924c4f927b194141ed6a8b88b7dc854abb))))
(br 102
(k 6 11 0x43bc4d14eaec68834ea685a76227c9113e5e2ad0992ec44acde2132ad15a4caedf2d51da4e8c13e576a51e2548f944888a74d51f6769274cbc542bd)
(br 117
(k 6 9 0x29459b544cc44a902ecb34ec85322754a25b492a45d967210b390c65aad122245e32909150b39ec641a28d59c85aac9)
(k 7 12 0x3c4bd054a74ed568c95db54788a98285abc4a96a8bb2a40d33d4a87d4e905485aab5648b52a4811da1e5262429eb242b642bd1f876ad4889daad43bc42d4a9789922d4c990b5523270a15a8b51823e481977195aa1d325e8599195a952d16ac7420ab543e3a1dad1105499dac1a29190d19ca32ed132485827caed02464509a23455a932624c52164aedaa2a44c4fac93453aa5))))
(br 118
(br 63
(br 159
(k 7 9 0x1110adacbc450b2414286a1d821568768c743c55a15a87508c921af1978559e3279ec242d4bd50855cc5821572d68a120bd509669116a14269a88ad0d2a185a1c2ad824bd0b2355a42d7a7d78c4c26e49de2a15e8d5598c10998eb4556cd)
(k 7 13 0x19b552864f531a25a8f156889344b51e284ab6aa3347896a8750868a12ad75cac465d6b30ab15691938ad849d6166c94a878943273245e992eb82850c4498b045696655b4412646932ad2d43e942bd93bc44c96a5ec2626142bd2ac75acd9b5f10d3556615a77938d13245996a3555a1e48750c2606068942d58cab4849a210f1964acdd72f))
(br 151
(br 140
(k 6 9 0x42435696b91665285722a45e72bb49d726d1275697259a442e51da588ba84b30e2bb8484993e4eb51a25a8d1569724b423d2c8b5089d2e468b5566eb)
(k 7 10 0x3342d63ab916b0909fad6131311541572166b964bac274d55d909568c94256a22a84a62bb122935c84c60ab909178ab4849e2b52ac9c2d57222a9ca4eb9648cd1598690d8aae4a4c9de30b1318683e922ad2d5e20f12968a489d6ad1d6b36884c5d6b32d5928d))
(k 7 11 0x4645694a8d42c9b1665e9726d07949a169114a4a8f189ad5030d132566325195a91321317127195cbac4245cb26261a278973450ad2e52635a445692a5cad45d95a24d725a9c64e21c9515a609a2649154b4569672516956cc5e3133351a3244a89ba862666c4410f0d49d720fb4917248c5450cb62666bc6173f)))
(br 133
(br 159
(br 144
(k 7 11 0x3246a94a27ab564a544cab4789aaa1182435431d0a16484ab2450bc56b13142aa85697644cb456bc5322f4993e5f6cd050c5da609e1bed69978843a4c2c693278ab3e50e7d2cd4916321d330da083e4a543d145e94b631325297aa4c9df6b9)
(k 6 9 0x4dd17504fb11d86ad425f4112fa0bd61ac90f596be44a8a110d96ab51303acb61acd4c8152ad14aa1aa9eb135ac444f4ad4896a1930d133155c8bd15a86a229966911222ad07daaad626f1))
(k 7 11 0xcd44c3d58225a992d45687d54d5433532a18885a8cd4ca84aca22a4932ad78993270ad294cd96849ae6422cc66b4c485056083355a9920ab5788a91e2335567d226b50a1898a166a66222d4a12449e9254f642829f4f564c9cff5f121528f93c59a08790d144c8c99296b635c892d8c2b2b958e42cd3d5a616aa0b24192177672ce83253ed732104cd9d725a8777dbc64f2f))
(br 138
(br 135
(k 6 10 0x294c90a524b11549929d1273ed41608f526d92262a0b24a0b0493c4552ab0b32a4a58c992d51264d8bd32626f11315e9924d4714c8c926a991f6a54e9272262f4d53caa526b9)
(br 151
(k 7 10 0x5e9aa1aaeb54c64294bd0ad75b56321fceb69c245051955b0482898bac3564aa0c85a62cc52a746a94abb24e32b917a898995c8ad2a456b545c8fabd84bc43d4b9a0825556911aaeb3d469ae64a3d45cbae2e1aa86972911aa4ebac54a1a35566509fe12c9)
(k 7 12 0x3e8bd324abaa94341a9878af4d51e26ab2567271923c4d33ad3284cac6491378884bc4c91125dae4da35454992868c95c9aa78a4d2212746972fb24e5cb2424e4ef1132559e26488919221d326aaec27a4d72d390864a74264bd8495223a98d04fb60889648991f6c166aac0b364a1e4e8986f1928784bc44c5093250e3264266b54ff3f)))
(br 63
(k 6 9 0xbd3accd1d70350a04979930d03ea66261933d8484bc9d9ec879fa659af103ea1b2f81890c24cd9f866be484bc4266a284b455a19af1126d115175b2566d5)
(br 151
(k 7 12 0x43b45aa5cd4484cf4908d55a8c95c8fb424b54854a2e4d575c64274f12a29eae66a2262e5d735279211d7193c4f913a5696b0915140926b96a890ae4f91425ac2427913142eb8bc654a1175c9b42ce3286859cf612b513d5c9aa4b45c9416acf632eb649c4669d63accd192a5a8a34669723e5095282f8a5a2ae4cd14a871a3273683253a2b5aa1b52758c4597c4c6c64f5cd4642d3)
(k 7 12 0x2323c4b920478b54a5109909d61aa7d5ab25361e27c9926d040b34b94c8992e5aa648f922ed552c85a73d09d3c55a5a89d3c59a504f91a71d5c83e56a8cae54a3c4928f989a42b9648990fac93444750e90ae5ab510d13253a335e2325721e226d3a48572c9a08b98e95113666bc4529324991d4950eb97c8ae2429b4642e59a90d44789925ccf5aa5f))))))))
(br 135
(br 75
(br 133
(br 116
(br 147
(k 7 10 0x90a948a87dd84f5a683cc950945e7a9322214252bec5c9ea4d9869abd1ea9e8222897aaf49ea969ab51214a56a17252a7df62e62ec117a3d5924c9114f9251e24e9aa10a3897d72fb125a28652e6929edcd26b3)
(br 77
(k 5 8 0x559725a8bd8485e94b1d8bc845aca42e59222f4305c984817ad1d7b25)
(br 57
(k 6 9 0x8914790cf59a26e9ec5c44a7b3f8491751c40cbc40a23377aaf49093d8b9190bda6c95eab527a4952f50cee1b477152bd2943bb253ab9)
(k 7 11 0x5ec244e94712664cbd56f51093b9aa479214ea945e9324854a648929dd26b90d52f61223c9d17b377a8b324abd6688f2754a4a53d0ee54a75722423364abd1219f9257aad42a53ab9b192c7a99266864bd42349155871285aacd5993d1122041f499b1a4e7acd0ab2748192bd57a27460bec7aa3b174254a22f3d2121f47792d8c3b8c9294fa24ca538a75725f))))
(br 122
(br 102
(k 5 6 0x1565cd045e8895ca045062a26eab96be44544ca764b11)
(k 7 13 0xfa35aacb32e43264a2f4b93264f0904dd56c196be4558b95985eae4559728b91e59b245687d97d375eb063209fa74b92b682991022e45c91e91172812eaf440922a50ab2e6b69f966c9848ab2a444ad424556ad15ab91727db042657a5687d45c9ebed82790e6408b54787da12895c975f32f0c18e94a848a0c542965f1915a205832d7c830d532549c6096a61cde22166559d488a259295))
(br 140
(br 97
(k 6 10 0x566d31755444972fb22e8f2cc8b93e598b3294bd14a2b26559b04b99e9e40e2b94e8b92cd173e4c91668baf513210815a9521ab2d23460c7512166c92c2a914ac13a959444b93253a95)
(k 7 12 0x2952b1d1aa23e2e5684f9aa958e8929f68bc857a2f43ee764ed7b212c650e4a8bcf5261c492af492a2ec922e7da948ba5e4ee42994eae49786b9b9370bd7dcbeee276b94f811e50af4ad2e65e5f2429b27a23c3ca866e4845eda686738b92f25f774ed6709))
(br 146
(k 7 12 0x8e84ea55862b4948ad2553aa92859b1122a1663a8414ea5423cd559a2586c902063b374be5209d61a862768f5908b93b472c6935e9aa59c4dc5cb364d1424c49af4d5a689313ac98ac9e42b90895a85ea0497a4e9332572112bd1114cab46a97a4c93a4bd274989d64ae4ee2e44bd725f112c317250c9d3e1924c9873703a933599bc9d6709)
(br 125
(k 7 11 0xa9304a51325e94aa11562acc32965223ab52f46096ac30898eb35e214a44b0c1e26aa2566cd7c844956b31422052ab5112bd84cf45284c92252cec264933b9cc2967b271565e9274c94a39c861214a6ac24356761e293224e6f966ab44ee42243554e88ec848ab344d6426694a9db09094a41cd27215692929a9ac249513584b3413e61d55f219466d5502475325ec8512b9)
(k 6 8 0x2d4304ea2a512c324266a84334bda08f90d559b2586132f10c34ab256b3d132528a93e44ea659aad23a09394cf49ec856a5841a5372120a50c7d90a25860ba9f2f49e95a993248295a9ea4e82b9))))))
(br 138
(br 63
(br 97
(k 6 10 0x60922264c947899304fa304c91e512ab1aa224bd7890d232468fa44bc4a1aad8224a893d49564acc4453a868f11e30d3d459c665e21ac11eb1166a0a3e486b042dbc626a9)
(k 7 10 0xcd464f51367599b1f1827c9522a61a156c17a9f444d5213e5d1e28d56854baccd6a8a95e8b326ceb3d593251e21eac111d60b35561d2cd6abec3e8cd3d556495193d57a3ac909e3131137ca22cd0f93c626232d5435d75140d5a99))
(br 78
(k 7 13 0xcd132ad20a226506872324c8fa268ccd5323ed1952ae4789d264a343a62e558f10f6b9648a10309927b92ae57a14ac919247d473494ab961a6c44d0d49652285d229499094c4e8e9d87a9732597d4464a6aa11865cd06322f4a53248fb0c5e9866495c6aa6a2e5263554a831d31d98898bd4b0c7c5e9864cc962227c5ea6c8297ab9226a3b0de2a9)
(br 73
(br 84
(k 6 10 0x1253a4869564945e95a9978c4c3a61a464e96abac132ab35632a50ee3261af51194754a355055688c9e2795eae48b855c464a475f62b532cd)
(k 7 10 0xad17a2655af119274b54305123c55a3ec4762299325eaab1214c8bd7886927ef2b90f119ad5598d5226f156874b547d1aa82ab4cd5c9c452860bc466b55663d4e90fa44b055630489bc55a8d1e25e91356956132d51aaad75846aadea354ab5281ab21569ad7319))
(k 7 10 0x398cd4cab45ea3c4c992f10bd232ad24aa97599ad506acc49b5e9251526f1677dcd53e1f49aab4cd1355699a714cae47a8c94743248eb053654bd62e2e4c90f193b547aa344c57a888d52e5e2a91929b9284ca3ac12e48d2a5f6ab08f192f119278b5566232464bec10954db25561b47d0d2649055ea6d7250c2e99b4747d52c3))))
(br 143
(br 78
(br 84
(k 6 9 0xc31414d97261c14828d18e84c9865723a68a7e524a51d78c4c1331d6884cab44d95b251324fb4622cd23223b254d972e9)
(k 7 11 0x25264a4266b443c59a1aa88a7c6191166a347591361a65a2b31aa07f90bac4453ecd4cab44c8f134652486322943e9124ab0c688929a47b909e29b64846bac389a290a95d2b50cd26d428c88d1455056a9b74af425505989a23a4a0c14349052eb0c90a5224e3a28290d0e0a8c8f104f6184f4fc85199aa648c9a2a5388692824592161af4618c33db245a92150d8668a9536b9))
(br 68
(br 97
(k 6 9 0xd5111609a23251e324d16aacc828c9234814aad4536428c8794146d4745d3887ca7f434dae41be3a204b9172f98985c9ab311aad14460a4a46abe59aa9)
(k 7 10 0x344335a23ad3247849e4acd6aacc7599a3ac78b3532335aaad0cd3a64a2a491152cd7d8e9444909d28cbee8a12575ba5aabd057648d548859a343a64294be62625423d924457a469194a44f6aba5d644d052563ab50fd7c9213ed7a4145455a6693d8cbe51d4c854a4c9926a9ebe531464d16a83f51d8994d15a5ecd642fb29a549fb2519a8e8aba93057eb453eb9))
(k 7 11 0xd566acc3e4c93e94274ad46682a5d6e95a8a920afd1527ed6c82933455c9941f478a857a19af135566132f1324529d6e95a95d4947116a92bf5733d0b57587152963505723aca521a7d8bda0ae642295d31914a4c9f2354f91aa7cd75255057229435532eb071a085d465f22829f2324f6aae642127a0ae60a242b920af115278be4608715c9e22e5532989860ca4f92e4484f127a646a93294aa59aad)))
(br 78
(br 84
(k 7 12 0x2e4789318ecbc9517275986324c34a85d5ee5e44488ded9b2507f24c6195b4755e62186c9a085ca1261d2dfaa8852b35a30d19251d862e4c3a58a3b0cb90c3389a2a597c646493b4c8fe498c91fc4c9e293978c930c68a64f1a392711961a2cae1c47f23a2bae44cab53f13)
(br 77
(k 6 9 0xd116a51da25cb0ca39476894774a941fca091361d1d561ed722ade24250d4c47d3a4869d2b52e4aec9)
(k 7 11 0x41662b91d230da221a1f6269956875a6486a32c35a8d11d268ad54a1264d60a9f13e1ecc326e8ca7d064663aa52261219eba49793f1393824cbb2f127138ca657271125465e2648b5748e923ab5166c329459b35a28d0fa354cd192689f58630c92b34e913e3353544586d15982564a86967092324ab0d6a354d113f27e1266a655a7f)))
(br 140
(k 7 9 0xb3166b5166ad1822cd6ae918211ab354832acd6a56c4c265aa113554346aacc4c91a48ba56aeb0c12655a388c11c5d2a5117869f65991d05d8eaa48b98227d22a0cf4d61f6a510da0b54f22b459c7626b9)
(k 7 12 0xb51825abec29489aad82192ab2a51331044cfac933566424eb44d6a0ba91335532505a993097e87719a6554c345a8d52d5d6528669aab3065898528fa4f122b39ead64ee902acf43353215c9984c4ca6a3afb938fb0adc253b86cf5057e9494747e91d2ec943ecb58ec4d0d24acd54ae44261a4243f67a90cec4264298848bc67b277d854c959a1fc46a6a1c4c13c64f451495c8734caa626ad))))))
(br 98
(br 102
(br 136
(k 6 7 0xa113a1fd5a9915a3baa44d88356929264a993c7c22e8160828a74ab4c8652625154bd44e9664dc5594552e9)
(k 7 13 0x20416c6722e758eae4508512853309081a085ccc49122ec10be4491760a063ae9059973259abc42a4915c817d5681245d210a3fab41867f44acde20cf5709b2b6d699cdc8f87786a64205562061b1760ca410313949293c6623c63e183294c4f53b8a930447e628e8c194929306fa6f23e0fe548ce6f1f4c3948c38ea04306260b69930e3f359b8c14c498bd62ef9))
(br 116
(k 7 10 0x5ea74ab17a2229d30556690814e97a111329e289549f4609310f19890289305529b2221463a11a9311b1159a442449d23a7c860c7502a92d878a4c60a04ce3d43064640a0c8ea528a92691902653c516b9)
(br 137
(k 7 12 0x4a4608548faf1285f28b1f24a5e27f29a4663a3c6522b4b91294c63e4c456ca4fea97c9bc8e8c1948619fcb5aba2a48e8b7ca044e922608b9244c1279093e4c1428c154cd43c646a6a6a116b9424c108b2451a1874d40bc653270c18c9099a848ae4a9166f11f6c1949310fb29142788fb548fb60cddf267)
(k 7 10 0x1e2c3102559353e54278ae4789729d2443e5ea49c4d6334f50572c107c9728b2f9194242633545ae4305f7299388c9e335618205f2102f960bd4549e2c313ab92ecbc6186f2040ea6f204cec12757295))))
(br 78
(br 92
(k 7 10 0x3c42b3272d9fa831159a92622c6724613268c7e6a5b788e91d31705d449d6571d6774189306e619744989330986bd0ce3ba94f2710f24188322674bc63a3a474d041dccd99a3f312328f91f899d2f15e8e9226869418fbc48aa662b63f318281de67310772da0d4aa9)
(br 84
(k 7 11 0x47d5aeb226759f474899ab662262ad8891168b343a6221ea9bcce62a51192332947dd61e247c8b1059b9fe623e95c988fb05d99cc66e4d5118f8dc99a521e53398a2a67448458ce891f4234ce6b1a28ba0d4ac3)
(br 94
(k 5 7 0x66bd41e4997a882c2d130924e898ca61bc4938d22259a1e54a44478a22cd29616e9)
(k 7 12 0x1fd12d5112d1033a528ca35a2a5113112c3788a574826a8599c773c892cd512f12164691129612e966852a22444f31f42c2ea227f08d758cd3fa16770ab948c36a88f9e6225299da2b322e66a4e19b3549e5249ccd858eb0fe8c9058fb0cf5115a1a4a5863ecd889130b345440cc64ec302ea24993fa16cd788c33ac34d0248ceb4cb35a2ad))))
(br 133
(br 63
(k 7 11 0x30ccd1dc48a121dc2ce534f66ba430502f51825e9360c1949e34f3459b1f17a47d523a47dbc62a24aa7a3ecd598f53a4344e93365278c7d83271522a474b05ea24ec11e297af52220ac14d83caf47caa43ede29792a82b058612978a227cab459b44688509a2b388c9484a227cbd4889025753f8ea522ce7693ba59b37)
(br 105
(k 4 7 0x1ea509e4cd24c82a241530933512ad)
(br 51
(k 6 9 0x52acc78af4284ab1a274bc566284f115678ba57acd088bd444c959a26c8924ca574aa418652cf5f61e2cd3eda2112c38c82062e68b34a5748475d2812adeac1)
(k 7 10 0xf13a4938f5464e98bae43d5f2788f15c91749dd2cd29e3d4e993840ba62ec114a5e8e914ac3548cd3d47aa32344f52566ec360878b0ccd1863b91593a443b87b4564ea95c87cae45caf43c55a5e972cd10540cf133586187193d4e98bb045c89bb369e1d3174d917619374951f3a47d9d31593aa5125b))))
(br 138
(br 139
(k 5 8 0x56ca44c536618a97aaacd51ea4d5f629662b9252868c1244359d23ca2c6691d74aa57293)
(br 147
(k 7 14 0x30c8c9d34f223251866713d78a427a9d22e66a2a4c12e8f58895c3c55a1c5722e522669821f66196c3ea2c5c9e267549ac8c8a93d622445193ede3331aa2e41f572f19a874b5454ae54a88c7c2a4c1948e96a84657a917887d19a2f4cd508bd3c99c6a9e21aa529ad421f423af4f28b5ca4c60919549133ed5a304464f5608f588d3d562a4e96a8a91112655a44d7a9b15a44e9ec30a15ea45e27f)
(k 7 12 0x19a899124d9eaa921a78b04488bd3355244ae4354f15e972549f4609728b2327a8d50f2b91724d53154bc512c3172668ab2e5821aa94a2278c94fb4cd52698a93043cae448952eb099b3552d349878af4a93048697a56a64fe77)))
(br 143
(br 68
(br 147
(k 7 10 0x13515260c446694a123115e931445528f182f11e28c9d2d503ca4ca59482956b3ccc66a4c521a6ae48299a3c511568e920a74c457a26220b314869a8b19a82aa5724745c955535032924c618795c92175cd4619d7116095c68882a62e95e888994f120582484f117a414ba529e57267)
(k 7 10 0x2f4c12e46694a354f15984c55266c148e8cd9abc572d11522f53634c68cd59a2f4c11354460a3e49898268cd59aa9618c11fa9aa2c82868b3468c4e6aa95c866b0498af423ad154a764d4529e4335a3054dae4cf37))
(k 5 9 0x2f445ae4464e95e8f15691919aad548ad1f7293c5820c1335423c9f6670eb32a2d7327))
(k 6 9 0xcd09b2cca58c8a9869d2c11e23358254ab449d2224e654586520d5226a7ea335711975c5c8489b748fd22cb38c8fd7dc9cf2b9)))))))
(br 93
(br 80
(k 7 11 0x4459a52c4c9b232eb08d2a632344aa44d364459a8f0670dd9a295fa22284b353619b114248c937213f62737222848cd68848d831310952b353626cd10f24ac65d70d24a3f5218989b86866cccfd4866e49cfd485f61f33d474ed22675a426b14a3adda7907ea42abcf626939d676a5632b9)
(br 105
(k 5 7 0x62c24668c540898a94cd6abe452936a90974c509439364359ad1)
(br 125
(k 7 10 0x1fa4492ed10990658ea2447489264b69768a1c62952264484ca891329768982f50d57c982a51198992e3c897304f93289fa1c9cc4c98c9cda23297102a89a260995fa10b3f5194b8f223a990e28123af932c4c8c8f22648132c9e42b9)
(br 75
(k 7 10 0x7aa648684cc35eac107ccf490bd4e2121af8cb3d3d5fab909910d4ca36269388fd7dd64244ad7c6a9dab97eb4447cf57c9313d50d6087ea543ea6446b35a32d01a52ad17585553147d2ad10f94a912c14384392ac1528434369aefe8fd14276423e4ed369fb1314a76923a1a63272628697f56cd64f5218fbad7319)
(k 7 11 0x44c3ac8992a62cd08f66bd428a89899eaa9129356623358a7abe49893186b04435d67a8d53b5514a43ad215155135a662613b1166b443448ea62c1438f90c589b05361ac951aaf921a3e52ac152844a9435a642246589aa48fa1ac105535847d2e2286b45d719)))))
(br 105
(k 7 9 0xf9424e91d2cd091748891d27cd3c7ca6d9aa91d67ca12244a11568927642464a5424eb3c847e232566af42a662464d15290d84886a4c6a8d186bb421aed6892188a75d6424498a92658a2763f1110b86899a3f114eb459aad)
(br 75
(br 118
(k 6 9 0x2847590d466121d70d3554244d2713243632eb68ab44c50e938ad244a58999ac11d6426261a236922fb93a1627a75c7d13092ca696fb7e9270832e8f24ebae32b9)
(br 133
(k 6 8 0x1f63edea868812ac559028974b0c13a2ddedf64865b132125c8f52b4b94391f26e123378cba5870325a17ae9304b3ae5f727)
(k 7 9 0x232a91a254ab44c9210d6eb3f4ba3f4759fb1952ae449d133355a49ceb21a92bf43f432c764efb24e75c6572931566a972172f59189ab0cb949df6444e924652ae4a94e8242fb5cc9c1f2695cbad271519a3f572618812e45c9529d8988c8fd4eae4c3818afa24d12e4889f2ad15b2d09d5689d2b7215cc65d71f)))
(br 117
(k 6 8 0x10d1ea4493aa90e94eaf421ac176ab43e572152d5448ad1f2b98a8c1262b976a84245726089cba5522a4868a594b0490a52b9498a90a98fab44c94ab94e8d54349d14b4eae5db19)
(br 129
(k 7 12 0x2627a98acd17a62ba43159a33552315f23b50b5c8989020ba9eaf5230908185840b358af9305ea274c50f9a08f940982304f948c2dd2ab0c5669f23b57223af91f226e62b98f90b74a845298621d722f4c3748f90b97ca448e895224a1ac9d2c185843ab4bd294a9262b93a53a2749118248a542f8a9156c14d98648ba58b19)
(k 7 12 0x15a93454549825cb14ed47c499114c4c11828d628b976c64464bd3048cae5da1726b21ccd62a844894a464f93a57a5698223a930e9919827cb1490c541e65298a32ed47d72fb21a7a83366284c35421313d5f2ad1f2bd2a443a4252a62315f2b90c349cf24392662b047c98262a345c9369385e972ed3c8b9172c543a863333)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [101, 121] [103, 115] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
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
