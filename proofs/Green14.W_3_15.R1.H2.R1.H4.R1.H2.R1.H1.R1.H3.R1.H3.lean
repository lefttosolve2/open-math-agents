import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3`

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

def rootR113 : Nat := 0x10020100000000000000000000000000
def rootB113 : Nat := 0x200000000000000000000040041f410000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val ∈ ([104, 124] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([100, 106, 130, 118] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 126
(br 90
(br 103
(br 137
(br 155
(br 98
(k 6 9 0x13ea331c255464f8731f52f1f2128508aa3b1b3e8470f26093c8da5cc775a129312e498933a8ab2553e25ca323675a4d5a2ad0b3ad06af)
(k 7 11 0x20d8f3b2bc8eb2c18d5eeb05baac3b8c6eb57996274a38eb46e3aaf051d751525e3acbbc9f47591b578b11228965832e727f03ed3672ab8482eae44b9461d4ad49bad3b1d6bd23615a3aa4dd627c7555abc24c973e87595ea724cea56b2ca73115a15e9f24ead0954b8faf39a89f292ad8a855996af9c8931ecab0c14b87d57b2c5592e2c63d49bae3b1f))
(br 140
(k 6 10 0x32d074ec75cbc1ee06658cb7f85e596970cec7498911f56f3f27e9796f331225e91b4995e65835db565229310918d86b57c9e9a28c3ec6c4b933819ed3b4711b97a4ef3)
(br 160
(k 7 12 0x25c32e63030b72065e9389f51e6225c65d1c4089719ccb3ace463a8e9fac8419e48115a750c797947939a53149abc14e5592ecb2bcce27e9392740d4ba3cc526910c7b18338aa57a04790af2aa24919c891041a04989e5264b9222f102448539e662489148190351a768eeb146798772668da5cc79d91525c39a2a42cab93d8c75d1c106c797a4f395793151c518f65b8eb39819334c5967d)
(k 7 11 0x4749aa4ebc9ac5e66a9c85196f0332d3b1fea3a669dd863a7d13b8e8eb9285196f030fa939cb1418e5bab5472b2919284b99c4ba8c99ade3a0f6731f0938d8976583ea4d4612ecb122ab5b825d976d20e24d47339965ba46122dc5ea8ddf31))))
(br 88
(k 7 11 0x519374fc7c3bc83519572720e8f84ee0e8f88329e4f2db8849e5aa713f65a8eb673081aad162173912b1f49432e8f1929665c74e6ff26e20e1a8d89512e7512a9f8fa3247c4a94f0314ebd1464dd4ecb8ebac8f84a94f278587d23e958e893c2c9da8e8e94d53e4f074191b1070b4f89f07fa0cfa3cc7446d3ba693b478c8858acc2e4e8ca0c85a369f1121bcfa5b89565c766eaf)
(br 81
(br 117
(k 7 9 0x2969d91d1264aa7e9b1f10b23b039fa9c5394b10396a12978f8978dd1c558f656497498930d27b4be364e5062349320462a2a6956cdc081acc2e7210a810fa931a55a28e8d1bc6912a41af48f82ca76322771f0f2c59ba4e3b27)
(br 87
(k 7 11 0xa713e0fa9f8dcdc968fa568694fc1c466668192f4de160691f52f9ba7e3632d372f63f310854e63e8dc248581ca0547418851f46904b13cde338b6b2a2a8156c9c32c236939b944fa47c5b9159b9f4d240c56d3b0747c2764e81c64316368acdcf22ac2d91b9ba4d131d)
(k 6 9 0x4bc6c6584ba7c4bc766f1f26a98a3e56c8320eef968b0c753523a79d356d9bc9c4ec41c2e4e46c5253b42eb3279b8a38cb5266f1b25a65a7649c1c42889314d21e63b49c9c60c7e9673)))
(br 151
(br 117
(k 6 8 0x4590341a7447d221e433a563a19d5a9311642d0618f3749abc5c863840c7e166ba59069f1352b8ee1031f33833c7c8e9269ac9cf2ab)
(br 87
(k 6 10 0x20e81a2c2d89127cd620e20d8e6b16d273b09f244d613e6baf84096e9123a569198a8b729de2932d85d18e9310a8b9bc6c3189f2e9162449f358b70ba5ba1493cd5070b12247cce23a952456eab)
(k 7 11 0x7787f9bc6c49a8e5396f031162167f22ca75990355a8e0ba8b1fca7059c1e962ce3667498ab5bc9c458ce4f95624c93aac63a7cd61030fe3c4ce2dc6d3a930b62348520d8e81a9c19e3653d3b63a7cbab9)))
(br 74
(br 165
(k 6 9 0xab2dc5596f1d0ce19d3e55835c6d270731ae768ec7d2eb922a117398f8838c845a06ab32e3aff0cb23cee1272711d4991d55c7c55c2cce32c9d11d8f99d2eeb)
(k 7 10 0x75cdc1e6c59bc9c11e9d3164a1f4c59bc6c27cf39a8f324f254e66e40c2463615aaf85c9c8192785bae5b1f06f25e368f83dbac9fb2c2bccb3e98b1b9bc7451e067f91b11d9fa8f031438ec9cde14d4ba6e4ea4475a7e3e0938d9172779c643ad3910b9389142dd72d8f8938af9d93775c7e2a40caf49cff23eeb8c865ccc35957271963fd5703034add561131f65abc8c8cb1ee6e2ac978fbae3b67))
(k 6 11 0x26e2fc6c5bc0c17a9daca8e19d565b8b320d27270ad8d2738d847a4c4796e33aae4f0912649c8b11f5bc0d56ff15a4988f23e67558ef42d3eeb))))))
(br 91
(br 127
(br 94
(k 7 10 0x1de910919f8e99bc94349221de911a696564691de919f92b9bc644691249855d2cf223c19c7fa5a6f1f4ac74448951e63a254aa10d44d1f3f8ee553bd23390794fc978a189b4cc221420c7789a44579e6a22ec9b8af859e440caf41a565dba51331)
(br 85
(k 7 11 0xfe3ba34a898a811a61fc618192e7d11a4893c0c69120c4d99d5e6988ccfd5522b4181848c7ccb122d31068ec0e96790af40cfa23aaf14b8ec0d8a2bcbb2a2a68bbaaa96678fa5447d2e1a55e47d25466061a576e9)
(br 166
(k 7 11 0x267152261a75b3a48fa54cf3913632c9ba589326e271d11a39852e27311ef2721269cccd2bb15e25c5799e561a657c4ca5c7c1cd5f2b4f8f7424d35d9448c91db983ec5465a971d4ac97a571926e19d09a5c7d2a266673044d95765abc24596d389895c4c3395f1f0614892b3ec65d247c99a969f23ebb11941a962bd1f4bcadee63)
(k 7 11 0xf639ab43d8e6bb0fa4cd310bb414891d50430cd52a4c48ad04476669aa82952248a2ab334e43c8d24bcf7488fb410f220dee304f7508834b897a571947d1d4ad2c25c917b8a11f4917491f4ad2b5f2d92b10365a544b8cb57ba66e63))))
(br 87
(br 85
(k 6 9 0x47c62c9c93a0449d2b2b21210244ce62618a812243e8d72b93a0c28c8a98a95349153150211f22c5422b14f21a45520e9384597a6e4b44c748e844c752a74819c691bec7538983ec4c44a564e91)
(br 94
(k 6 8 0x9323c4ae628aa1427c35a0cd20d6698ea5423685cbd1341869135369109b3489b988348f737a6d2244c35a563a89)
(br 166
(br 49
(k 7 10 0x20d2a44c41c9d033e915428899ee4d48a6c54e3e24626cb2aa49c91a393749c2e92a58cbe3b1b1d225dee2068ca147d5888126285244a0839bbebe69a6e7d8992f0fab18e8a1106489267d122f73a42062a9509537ac64f2b)
(k 7 10 0x12711b989398990b51e4e8307d204698d9314de169f24e49cb11dea38d89bdac9ba4c9fd4e271d0cb8988923e9585867095348933ec9c2ccc65644c89cac1fd2f1a62a1fd2f98a131b10a44cfa4ac2d3e51))
(k 7 12 0x4c50944c12b1b44cd6ad06b8988996273141b19ae369f162254b18f89115398a15ee2565e1225f0857b8d683254b19383e90a3dd2249d1d4a88558c6c4aa5e1f4b1778b193cac4a92258b2ebe3dd1f49c8fa4e4e5627bc8c20c958dcbc2b51d8d92f49e575f2d91323a9513ea3a3ab122693cac4ab2e6e63))))
(br 77
(br 147
(k 7 12 0x12f47ca79034b65e2563f792b69793785a3e28f3f4bd0647e3a4bca5d1d222074152c136628fcb5774d11f44c2449f2f81aac244bb4e4858958fcb52523f1d3084ac748da462a19c8d8e92565abb122f744af47b8be4651e46d251265097b139f88ea348526e8926e8ca463ef3)
(br 142
(k 6 10 0x46d3347c526368191b40cb72f051cdc8cc4dde8f85d92d524c31b40e5f4d23e09f2f81aac11a732ee26077d54c28d518ef47d2abd02f49530963378da262f63ef3)
(k 7 10 0x2969992f4cdef1940d0b1ee29261978f729281cbe9a4bd7b1b1ee8d89f3a47ba469a55874aec5da8d7b1f1378da461234d2ae3f09097c668e18f2f40e7214298bbd1f4bd7640d561de7328c98a3e46e5ebb246f75e92313948c7c91bdde713)))
(br 72
(br 137
(k 6 10 0x1f43ecdc60a1251e367b85cccf1b34e5e52e3f4d03f9eea149af43e94246465977417b8bb77893ce63ef310d1f64e1f43f90d27a4e7e979de5653106730d263eab)
(k 7 11 0x699768da065e90355cbc778cb40d5623d7a798970c655c0cbb8fa545588ea36ef47d2a246f37bc247b8a3a9ae912ea3a9af7958954dc5251f7bd36363a44b94ef75d8a111f5da548f85096c47aee32f77992f3dc955e847d2d1f40c2f3598fa555727))
(br 132
(k 7 11 0xd32369711f6390769ac412e9c97e3ea31357785f8fd2c9a94d8f85b91bdca684f1e6851e6979a8f39cc4c4aabe42c8ed2e9a09728c5bb6cb51312e5087f49947377989526e95a3ea323f1355c9c51877a8d7647d374f9273bc9b9df1f2c44f97713a69132c4c612518a4794349a58519632b968a13166f2714689bbde673)
(k 7 12 0x31cad1d09f9889fa0d8c23e9f2b51d8d8a140e5665cdc3bd424fd2f4c606284cb34e7228c60a5c20d424998e5624c8d98252ccea1236a325c50b4e3a3dc42e7e1863669a841ee639594b358d33dcf685d5c85a3623aaf9ad0ba5c7d3f4d1466592f1464b9be062b63eab0b2a3b3f3dcef4984b87f93d044767e77ce54226f1d3dd9623a8dcde3ef3))))))
(br 85
(br 127
(br 116
(k 6 8 0x1d65d9395799c19caf9c8af4f9dc45867579770709cc8d197589d9a576504aac951981a9c48d13ab95e466062475150c276734b5349ccde3e97)
(br 88
(k 6 9 0x25d032067712e2f8eb2ed033092729cbb2da3c475a61bc9c9dd5ecb17a8f93934d2725d363e83acdc55e461f477aaa6f3925c4ad639fc9d5e67)
(k 7 10 0x93c1c4193e7723e5e88fce43bc54a0c9d5e670bd9394155606a709f8389f3b865a3ccf4b05d9231f4b84bc7d5a2bd961f4ab97652d2e49d5f1f0978f8a6a832757b14ce25c4764f1523a474f2c50aa3c8cb33907699851e9515e2b49f2be0e27cee40cbb5389523ac113aad4b84e6ae9732c55c8ea734b4bc7c4762a1de724cd574babccf13)))
(br 119
(k 7 12 0x919e6475a69b0474fb3751ae48fa46af11e5184a9628f91bac978bd7983c9d44a9847595eb147883172bb3cd472724697823d2b234bdd60af47a5457a8ca5c8c5ecbe4f15137102588eb51a5e3e05b4493a79a8c20cf351cdcb293b3ceb23ce6b4b93c24162af9da124ecbb0bed32be3a1469317257cd4458b157c8e4f0723e2b52b3cd822a697c1c49a3e97176568bd9787d79c9d4713)
(br 131
(k 7 11 0x12a2552e4ed2347d3f4b11d3789728d3f13079246958e829cdf2f0de95938499fc40d2e6f27e269123e2ed3e49d3b0d29f5188e9bc9f89ae428ce92c428de281ced09aa819d03131411062c4ce7d938d38991384cd41dd9644cb133c8e722a69a92f91c9c96c0c81b4e3aaf)
(k 7 12 0x4f82e522c1122cb0d240a8e6e32c8f4b88ea5cabbc42b3399b9e30b0eb9b8932564e4ee5ca06af2f2729b91323a95a993927cee22a955cc8cce4ac2b2919ad232f23a20d622c52a8f0811a506a32564e428d029acae269783e8911e48111e51acce4505021f48f2566b2b8581f627399199e4eaf))))
(br 79
(br 127
(br 94
(k 6 10 0x2345da4a690af3b8af29cc48c90b4dd19454d23dc95488a7116579d6628529625533698a72ed3a34e163dc8aa168eb4c4ad2a4dabe6e6714b0ce7bc8d761e4953dda68f)
(br 157
(k 6 10 0xf67917457ba425d5e29c97758973ad772b0851ec3b9765e2bcbb0f6d38989b8ee7b588a72edd2751234549fc654e5d84a9dda68f22a44d15a692352c89a2b414e82164b090c53dc566ef7)
(k 7 13 0x14b23a952aea5ba48594e3acd352cee5d262505664c5414ebdc142d32bcb93394e34ceb3b8852bc95c4d152969bc7dee0bb2c8c31f4684cd2f57913466ae8fa542eeaea5ba455e3289a2a8fbdcd20a121696bb10b4ae6eaf04acde3a0cea12be26d328d34418ee5d89121737598b325e4ddeed34994d2629a889b4e9a3ac89aeeae611d6699dd4226ef72ee3e48d3744c850b1858f7759dd5e75)))
(br 123
(br 157
(k 7 10 0x52e629ac6c236631f283150b1316368fa2652cd38ad342ed2225c8fa1abb455d648d7257a74928852e42faba4babe361a4799f5318984d91a2c4c525946858481372f14ec61a4918d86951abc51ae62b37)
(k 7 12 0x14b49c6d1f2334748c47c5c4c626f1f24ceb1b978b323e7591a6c95a361d646af15e15e9d4de4a7984d95e63136579d44dbce470909b8c845abcbbaf8a5a622be5719a6925123195e87b22cbb13a7520e57af6462571948c488fb414d5e713041cae1a256268d820e962345d106a1d34c65349d29292acceb1911faf9065786f2457b159787b2141850a632f4b8abe579155ea7646eb))
(br 99
(k 7 12 0x3ac2ceb0fa46d234651f7583ea155eb102163683ced5e13b92c7dd6e907d628d2469233a91f8e90b1264d8d641ced5e1d426d3b85c945e6324962a837590b3ccafa971f0f3a88bb4e975732f09b9ba461f4ad2151a2971f11b9bd1c759761fc8d204579427d0fa34d36753386926c7d42cbe9a2b42b4fe1f65e759d805d45c666e1ac8b979f449ae5e713)
(br 131
(k 6 8 0x14b0fb131762ee4625ca3246bb9dc245d8bb8989dc7d2a102349273b51ae489a5e918bd1d5238d85e8b13acc4b1a621dd7a1dceb13859513149c9e29d1d676af)
(br 119
(k 7 11 0x10923e2371d0a25ebae4611f1947c29d3a9bc6e7623ebb79a5434d36277197586757ac48f9e6a31766988eaec11b4566e678eb4d360eebb5c84e99dd72f1a6518eb2eeae0f3ab85dc654b142628fad3a3d34ce4ecf34b8989431b2ecd33ad4f13)
(k 6 11 0x17f169a38bd9199c971368da160af1b9dcdcaba3655eb258a2617a9b3ae5e1225ed1d0b0eb5ec8cce46ceb42d3b749dc4aa5e4bc4aa5f4d33ae49d8512f68e2f51b2125ec2c8dcee6ea3))))))
(br 94
(br 87
(br 73
(k 6 9 0x21479086d1eb27516244cea3bca725eb324e833c86724f2f44c33ba5133104a9279799d1212c34e8e9ba8c8f967273cc743588f8f33741ea62168d99c48cd6859390749e2649ca38d68da15ee91)
(k 7 10 0x9b23e9524f5944c93cbc21522f71319ba0e3a52f22674841c9c779798e8e0ee4c64f2f91c2c3c84b22d0a2627523a989bc6944833a243dcea854d8466b231a3c4199d3a23247a0c4d91f1d4a8f71664d89b4291f5925e7bbac4d9064a99d22ff))
(br 127
(k 7 10 0x23ab144da69b1ee26d9659833a55767f0be7492b7b8f76581cd3b273dc7b9442469b379332599d76244499e49524a8cbdda68f0f21d4939e6324e50d09b4197719ac87f22c67266818e9939cc74bac1be2674aee620de4dcc2951d6790eb33ac63a28f374541d30341897d4577190f226e674ac7474a4e23b379f873214bba8cc4d2a7)
(k 6 9 0x1261bd768981fe32f31e7134d9d6f713606f93a6de626ceb11d4d9d6d349bbc44de61e71347531778a38f72629391bbdd6a7)))
(br 121
(k 4 5 0x974dbbc4da9c9388f24cfac7)
(br 127
(k 7 11 0xcb8eabc47aec11e7d57847b2c8190723ce6a703992d271dcba4652737abd060f7378e69d0f6975dcec2167bb2d1e17c8ca069b4b84fc9fc9d42659474de067313f40d969b53847a2ccb27e9da8e9ca6c458ce1dd966f14227e9ca849b6588926cce1279fa73234792d5e75)
(br 87
(k 7 11 0x4ed1d39b898c9799624b3f4e6e2751069b9973b11f49c93a0d2ba68672884e93d2b34c8488926e62a73a8a3a6e4a99c2748b23e72c711e4b52333a564c433cb68f2731c2c8ea1648e724ac85ce493c765e1e47da387d2263ae5e12a44cde16113319599c51e4e10b2f119a3c9cc68312b33a4e518811067d97c769a1e48924e7d24e53a6e2745b48d1f1d1ee435374664e3bd2f12ef712f2731a0e7693)
(k 6 12 0x2269d88f9187585b1c6588f24e8994d4ee3a93639f448d764b869a4dde5384283aa0d1d508a7658a73dc8c53c2c4ed474bd0647c8f2267791347d37659f63a9363bac51cbb7b8d332c69a4dde9b)))))))))
(br 105
(br 94
(br 107
(br 137
(k 7 12 0x438df2f10e50bfc264c6af04e696777f93b4ac4a9132f378f6ab10b1253c90aeba38510c539a6495a6228f254c696262659b88b8ca14a620c8b11609e8ad05d66f216759593ad16859787718a4dd2f42c44f69f1324891a4a844a7c992848aa54a227c92a56b2b7)
(br 123
(k 6 9 0x119379424d91109b216227b59cbc931362ce2a928bb2969b0872154b4dcde32ff04b4ac42a96ff10b2f8c82acbc9dbfe2a0859789b9b956229f)
(br 151
(k 7 11 0xc25da6e27e971d045d55123a98a3150b110bb6289d3150b192325095530a2227c9d286d2275731515b9c84990e9da58c58c8559769d92c1c30895222c59c87f96e692e62a2cc2464a9fa58b302e479aacad26af1319293188a7d0b0b)
(k 6 9 0x49557070b72ae9f92c2c157378c89baae3aff16e28f25859478382ac8b9bc6422e6f1d7f9371378e831697378cbfc55c1eb2870ff99a8e2dc9f8590b3fe2a2730720e07e3396f4b9bbfe3a95))))
(br 127
(br 142
(k 7 13 0x23c1d562296774a8eb3ca7c44d2f8caaaaf16214b4a96343136990751e56267122cb4f8951d67957cdc55976478bb57c1caaa968994b97891ce422d565dd2e0e1361847958d7419d433945412d56456ba0ea30a7c3a8c2ab0c23cac6aa989650ca93196eb12a8a8ea3299d4219d8b4b9ba1c4565e0d68d2862619450c569622b4b1268f2725d887a59ad2ab7)
(br 140
(k 7 12 0x9b1374bd36af09b2de5e26c4dabe8e830773993722725818b342a444dc8b087b7cece614558d0c8990e7b8ea9b22c58b2d0a48d3b1a4979562a0b1aaa2a62cbca18792454262cdc62cc6969f22621e76162a399d072dc2649527cce8713e4585f43845d2d5347bde5ebb)
(br 146
(k 6 11 0x559335d8c54ac1c27cc241c5993f0b42a0608759c1d762de2b2f15e439470ce8727e160ab9ca1c9cabc2350ebb83ac41e48d43a0ea396f130bb27e1a27e2af7)
(k 7 12 0x8684dd1e6f452869ba922ee62c504193e8558841a1cb926e4d8be5ca151226caf2ec42d3e8562877a1caf1420cf370a13390a874d954eb5514716e6513e851764fb16631305b90ebb3584fd5483a26bb98858cc4514ee57c4c284ce1e4add1477d5495578a10ef3a8ef4ad5523079cc8c4390d2e56e898ef1df552ec899132ace6461a45514586aec86a6e434ab391de2bc9f13e57a0e6e5cd565f15))))
(br 123
(k 6 9 0x12653d6f150b78ca442eca317723438915b90d0913d96ea1136c54fc4c488de4988aa1a933f88abbc2cca18acbd0e1552f050bbe5e91c5448d43134353eeb)
(br 119
(k 7 11 0xb949cdc05575c451d4fd1c254b14f89b13675a7e5f1b04d9d69f09f58abcce18a9f4654b15eb13bc8c2ec9b10aeb4f824a5150b314fd1cef130ab4a9468997213991aad5f0712f8a8853148ec562213bacabc3a8afa298b1112b2ce9f75c5427479ac8eb2ac9b97c76460c31d8394748c35a6228d8b59246a38a1122ab27ca397bae2687)
(k 7 9 0x2548aa1c48c4c455324489942915519135448948ae4a88951065d8d6858a8bb2543cc5420e368597642cd68544abc55a462556e8982ae0648d76134615bc750e47428e6259a457223a91841d1d6f1b12a44833c8e7248d038eaac4be624c53989c2c19d590e24acb646035a54ef235587726485224955baed5f07)))))
(br 91
(br 74
(br 107
(k 6 8 0x9bc751523b0324b0714713f4b40e7a8ac2c4f8890a29f24b574287fce43da7d4213e9c8fd5e4ae0713)
(br 127
(k 7 11 0xaf24644d5ea11038aa267d02aa84819f62a9283187f15466aa8314243956912162269198d969f08f92a320699aa9aa189835abc3190ecb91aec5799640cfa1f49347826669319562accb52d0e611371f627152c5431d)
(k 7 11 0x17c6340d159bc6c8c9478d92246d235dc1c465ee3dcd6454456567b9ae9eb915e4e60618cab21c25f553e881a1caf47d44092a89b55eb183c74478a18e8a792c5f2665a68e9babe36919237bc2441d5e4bc8709127281a1e5e675095f2072f29640cde9123a27e5eaf748911431d08750996f7157428ab81cbcfb13)))
(br 66
(br 76
(k 7 13 0x11b1ef2b27e97cc485a374f05dc1c4de5f1ba282683b3e8a32ed12494b935cbe62af26a25f2b27f0b08997aee622565dabd4225e6735947088a06ab98c4b97cac3987f41c2c419acfb1311195a0e0fe9f92c891acbb8992513f1315588a4b2f85b5c2253d1af1348c4193f150ee2dc961609f9ec4c92a26890d797a0d76ff)
(br 67
(k 6 9 0x4c5552cc1eea32be5f2b097c2d4ed715e978cb7fa262272f9585d48897a2a7b4ac4565f0b0f7136ba84196af50976b1)
(k 7 10 0x4bc9125c3fd132ea844f95e2e4af97ac44b8af35c7f9ae899754215e9721289a7d622bcff0839bc4c89b5c13e7d899fe44d1b57ac4a35f1463fc8ab5e5e3fcd718c7f93d57931425ae510891853e6b8892e9f626244499ef2b146d75c855e5e9f0e7092aa97a56b9226147a2a7e3646d192ee0e2368305f8da7cbb97abd634d)))
(k 7 13 0x4c430c7485a06d72228ebfc46d1d43481c4ea246cff35d13448b1097caccb50865c751358a1c1f53d89897c4d1d8193d88a6448e7a44aacab4512d3096210e419770724695bde120bb97c4419d0e23a4f1fc39a7cfaa110ecb8997227c32ca189a46bb1422ed3248ccb55c75fe4750742c574bb8883f97655156438ca6150c4daf3513e29d0e35d561fe6b913034c8990ff81a1d6325)))
(br 85
(br 107
(k 6 10 0x3fc839fe9d0a19a8de14257cbe0e284957faec4489ac4d2ab90a12bd0212a44abcde4be222bc3092622a932bcde88cbe162849fa5eaf83889a6495142bb11d494ee9d21a449e5fec5)
(br 127
(k 7 11 0x7741c4fa5c142878eb044b90ebb10e4f88748c9f162cb8e834a5c3591e875da3403ac8d1d2ae2866e679cabc43a459628499a762be468f5da540e233a1caf9b9334dc9b99d2e21c3ba748a8ceaf0ee19d5e974f857c1c9712e9509d4fa1d76c5)
(k 7 12 0x43a3e4709060996912e4be286a599681d7c47c8d2f43c742849fb2d038e92f5dc4c97859e4739246bb05dd6d5391c752a4bd232ec40e5e9fc758aaf22a8892f8e89721c9526e43b161244475c545c897a1d8a314cb58c7646246912ec5d9962eccb2f8974395f1d83891122c10a197aec4b83d9d448ece9f43b1626ef)))
(br 88
(br 127
(br 67
(k 7 12 0x1ec206cb8e88ea6253e4b03246cb5da34a1aaa23acb46a3218542950735791951c9f14b88c752ec51422ccea4c50d42c21a7b9da17250f71325f110eb1ee7719232cb4f838a345992a5125e98c657685)
(k 7 11 0x23a5d8851ec428f6bb9d8bb2345ca14c54c88cc450326481942672144d9ecea971065d9961dc972ee762ed322549ba6c9720e33aeccb3aabc25d8a43459ed29bc4c39c6511142aabdd0a10aa1176af444298f725c773dcec2bd254650a232859bb2cea0ee579431325e1deae0ea971de77190ef1d10a62c45329f))
(br 119
(k 7 10 0xa5a726290a1972b25f110f7134667687222216328d84298b112770946656254c58ea4c0aaa14a8eb2370944d0a2764be2287089a228519e568dabd8a9f12e6595e2642bccb42a1cce12e5519695088a1d2e57b163a0cb8ea1c4b94eeb0c29b196af3a88c9d6851114391b57b153f23)
(br 123
(k 6 8 0x12b06f89cec57cdf23119445724b485445d72f22246442c45d62772b12a28443a768562c8e120f218b238ca144658b1128a4a93721c9b62a86269f)
(br 131
(k 6 8 0x18e931f48e976b910322d0b32cde97a1c0a2bb978931ac43b2c4e92abb9183aa14254c5898c53ace616af)
(k 7 11 0x10a1972342d0e10685106c549abc62a7665885018c67a3d150aaf8da169f0754f88ea4c46531429310df4557a7e3619632e461f6769f8984293162a7e173f09da153e09f42a0713438855c88527443a840fa834298a93041c4d0a9f7585193e1e526c50ea2ab1b4189b8e24dd31299071b2630b22644d06eb4fa155f2f)))))
(br 93
(k 7 10 0xc513a62d1c4dcbc1372f8e91b8493b286269518a142c52328597862cec2558b23848a10ee7b0c5abc8c3dcee26f70ce27442a844b8509d49933b162652450c4c50c8c34955429433b7b9132cc4453242b149d08f889968d438cb1194289999d5ec51197b88ca274d33a852aff)
(br 89
(k 7 10 0xaf284204759783ac9532851377484c64a3da165e9d08ca2a85445ae292854542634942c45d642646f71373a86bc2d3212e6ba16761ec888af1f62b3b15e42c2c509571254c9744f42b5e5e25ea49114ca144450ac54382666e8511a88899429429b08597badeeff)
(k 7 11 0x28e18e6f1321dfe2273b48d0b284e913d50bfd2a26c890e98da464f51189a8425f157587d35e161f5471d3158da758e25eff14677cac97875266677fa6c4a94613b151d2979194968e8563c6c2165e3382e90e51cbd8e24a9509c9750b2f6bc2d8aaf)))))))
(br 120
(br 137
(br 91
(br 98
(k 6 10 0x224950569772f4dc0c26d2e3cc8751a1451af4439862634d3cc872e8f321c608db4d34a8435d4626d8e1a49560a4c5d8c61ae41a169a2b4bb438851e57a19cbb12a44b5d56af)
(br 74
(k 6 9 0xbd1464bae44ba1ca8a2a49d1dbcabc4755e4bcef43926a101ee7ab92464a2eca4a462a4e449d4452f0b598ec7c23eab518ab5792f29655c7d76d7)
(k 7 11 0x6bc0ccb10ea1142818f640d76659946b84f5322ed571f0995db5ec623ec11966743c941e449a463e6b89115ed79e83cabc5092624e7957d951d8aab4578ef1372f5d8bb328af2ec49a462abd23e264bd3c897c563640c79a6c79b2d1b4b9390ad43c944dd1515638cb1424b9ac5693c31912912f42853e1455a6bc555e85)))
(br 94
(k 7 10 0x62a8c18b31c2895316b291aeca2a62a718213ac32acfe1832310e4e982ab7583150e4e64eab5183b94f591862753f475dbbc4c88fa1a9123aad3a9395150a49d071378ec7d2a10d49c9c9da6ea4c7e2a214254852b85dcbd0e2b60f5320ea30953a8854189356c9d8aaf)
(br 97
(k 7 11 0x1474ad1b256a399c46d2b4e8b2d1d428512b2c947338a399d42c50b646cde22e46ad176142853152e25cbb4f84ec9448e7298a4a8513e5d867509254c55ac557c1c2bd423cd7227c4cabcb2a2aa156b1c4b9763f8c74f85392e8528e4fa846392e939fb5c4554222aa124e49e2a92abd3a0a156b1c35916af428bb03ea74a12c92342abd8aef)
(br 85
(k 7 12 0x23e6b8ef1831f126d75691f1ae5254b54e3e91aed3b250ef10291c7d761238f942ef35d5b1510735c8f95b5920f235d891bbcaf609d46b923578ef35c27d3940a471f5d88fabd96952064f8a31398fa5c2b52eeb12e25e9cab5d651a1dde1463389f839bc19c91d5d7655ca34fc7d5e0dea10f39fa4c1ec8b5d9471f075cbd2712a256a66737abdaec5)
(br 79
(br 93
(k 5 9 0x284ef0cba3a7691c1d251de9793b48d2f57a7448e0e508978fa5451d3b48d5ec5)
(k 7 10 0x4b9460fb076591510e8ab2c8514748caa5650a5c47f659d58ead1960aa9731d254689d9d649b5d3a12e5193ad74aae42e85d9286bc555a1752a21426f3d569d491a544292a2b4953ac1d964544190b37829a5f3d919d4508cbab93b48e2a856384d9166f14240892ab495288d36913fa393b6b8750cea16386b42eaf3d0ba3793b42d1b28a8d8aaf))
(k 3 3 0x182d710ac7))))))
(br 81
(br 91
(k 7 11 0x41c41d0b1e64dc7c2252247de71b2bd0a17b2f47c42abd8b31236496068f9155e8579374d8bd2449ba5c7d2b1d136489155e8579158da448dbcd0a1e6b92bca11e652e3a565231f4a88fbcc42cf221506af62c9c3153349433e962bd572783862c649292b1d818456968501dcdd424dd12c515652e2a5651d81a563ed7)
(br 103
(k 7 11 0x40a06d74e883a3ed742acc539274dc4096c6f4e855c7d2aaf23a4d5256b88fa06d710392c753a2bcf315e65c742b31f47606d74ab047591b49d0a3ac1bd228ca732708f9be4e9b9264dd1fa3c752a0919bbad1d49e2abd127799275e92720c9f23e8dd1d5e47cbd24e837584651549c9c49a3292c1c258ba2249549c7c3dc0daec5)
(br 85
(k 6 9 0x3145e92a62d9c4a83cd658b2722a8e84392eeb8f85052f49a6b1593bbc13e955c81e58b2757c1c24a9d2563e23e955c849c9c52d270712b49c7d8ad7)
(k 7 12 0x10ab98fb5c2e60e18a1d6c5a3ceca3c2c8a9596288db160e8f9153142b4de8597a4d5e24ddebd0875e98e22a8dbbc2764a4ac1d72758a3947958852551528e9b9be771f2c7070629be3f0b0953168e07d9dc5498a14953166e4ee0f1b5785998a195731f05ccbd1fa5842a4ab312a92ae4c59dc1dae9f))))
(br 74
(br 87
(br 103
(k 6 9 0x47527197478cc0c2766f8cc1c3164f0b1373e98b1b1965b8914745ea3a3ad666e35d1d4548eaf432e7a4e53daca44de1226f196812dd2e2769f35c5ba445bc75571f)
(br 91
(k 6 11 0x17a8ac7c48e0f450c5858859acc5454bd418bd112ab48885cf51556c9c8fb5c8d8b1a6e9fc563f1d)
(br 85
(k 6 10 0x4798b3dbb919b3c8cd721691c9caca3a35d3223b233391d6588735c991de4b94c476468f27227eeb9199c545394fe3acbbbc7c4be4648d1f9d91f6b8c535e4f07)
(k 7 11 0x20d0b0c520d0f2311e6291d8fa4c62a0e10f3b29e9ccbc75c8e3e6f0cb9193b2b3378d80af1b9bcec659153153d50c8c144995c93b51d9651ca3c6d7a6f23632e4646ccb9da5e3e1d69dcbdae47c1d6771b25aa78c5aca8b230c5acc2e0e9f))))
(k 7 12 0x33c3cd2e48adc2f455aedde13abd67897a3ebb23e97099c7d034b832a2b1f5da1c4795527e5dd663e915bc741254b5355dc7d3e11f5da7c5daadde3cc8323e145264fa743cd2713b1b37a5d9e47c8d91b49c1a62a186b31d8fa5d6eb905e84bc7d769f24621c9da86978faadde474ab23ebd06f25cab488974fae59eeb04fb3c5daac52d76b78f8a71595da3ab78185b9572d1565dcd45b9565dc960ed7))
(br 67
(br 151
(k 7 11 0x29cb72ac3bd565bc9c539ae5585ea9ccf93a2c538a76796f0319e3bd56eb1068e89b27d7211542d233ad0a9f2464569685add5ac71070c52b63ed75591f274c54f91f40d6e2dd7abb15358d762e6565667658e0e4744ec960626a751168524e9dc5445883b1b16163149f18a3baf441b3dd6af)
(br 172
(k 7 11 0x33c2be6e25cbb0ea6290aaf9d88531462a76670719f1d13e25c5689d5e972bb0569d465a14c5ababe0e0eb1977c8c4283a90aaf5e84367685abc3fa155a1deab11e4d5dec321655abc6090a578855cb3d3a2742be162be1aad62c9c5685c9769d9a89d1de32d3ead0bb3ad3e559395555ebd3a812daead2dcbd13a4bae4569222ab3b3ad7aaf4282ad373be724de62ad1ae2be6e77a758b1f)
(br 165
(k 7 12 0x61ab45599ebd2cc0ce3f9ae81ae59e0bd93a32ef618d73bd569d049e2ac31d6ab779ae1269d6790323abd3156ec10ad8e8a9addae35e0ebb08d3156e47d0308fb5d665ca15322e53e0f34298ab750885a0493a3f472160b68ac763e4b64eb718a47ca660c8d5ac7)
(k 7 10 0x10b33cd70eb91a32ef1e6246c3568ab7792b083478cf0b2ad5e4e54727685bcd9e0ad57c2d6f270b7468d7156eb0ad389de65abcfa07556b2e62246b32ec42996af10ab74883395e33d3a450d7678af5ba15731f))))
(br 151
(br 46
(k 7 10 0x24a2449d1d68da14c74d892a74c74fae426ceb2e53ebb1366b8b96385ea3a9b18ad75dadc6785c92235e2ab733d0a4ec8328444942b71264d90b45506cf6289b9062dd415552315127419314eb157aaf)
(k 7 11 0x6baacbd19e539aec12dc3156e13ed70ea5ba6d5ac71321d4b75693a13749b3c9c906115ae42ceaab628aa9415161a8fc5420d26c55eabc0ce9f41d762e59e13eb923ebb6b8569729f638778ad5cb1c5e8996baed6e0c78a8eaad0755686f38b1462b3c4489956841c6d0b42adc6b85093a6f62aac22a42ae64649cc524e839d441a152649c62c1cde106855baf55e6b))
(br 60
(br 165
(k 6 9 0x3ad5613b2713b1961bbc758c55591d30d66cf156618559e667a756660b5c315aeb7186678c5216c35b842dd66ba7cb730d5ac7)
(k 7 11 0x33cb723e1e6cf15a79ade4e9b0ad93833de7278c9270ad93b1e16c3216778c74f95618aab67baca399e465e681867acc62aacb78fb5c55a4e22aef918cf81856b2cab1314e92265b3c56ade3e11e1d43a99e85314ce6596f1f22a568a123cea428511d58a55867678ad5bc9e16af))
(k 7 11 0xcf232ef35c2e4ad06f56b1cef0379c48385abd860914bbbc0e35948d8aaf558b32acaf678851821068557c2d6f2704e8eaaf31c25d665cb5d3e0d742ae59e15f271725789aa3576d75586ba3458d0b57a156f1f)))))))
(br 85
(br 87
(br 98
(br 145
(k 7 12 0x970ea3b85ece60e9512b2eed2510ff4bd075d9134bc4e9263ec1e734124e97a0e419e41d6779e50e83a4e0f31d10e939de4be0f393a91555c8ec9d06159448da8720e17c5b8fa55768f0f28aa4e10e8928440849348da955dadc2edd6c1)
(br 140
(k 6 9 0x2843e9063aac41b5624dc83508814e91c25e5683899a1ca38f89740e6e226a11023c85151a74338da2b31d3cac64f651070d0bb979fe5191d4e84099c929f)
(br 155
(br 96
(k 2 3 0x93a0c75)
(k 7 13 0xd723a4f9136b8fc455ae151b1c553e35c9f9ccbc1543d1e6b22b2798ec1c11d409d27112f9c9e53a504b5ab25e8ea79282812167fa7d2a07d9cda41f47b551364b9e562139a9a048adad11081446732f11d93bfd426711d389393c8508f31d20c3ea7cde0ef3cc7484a3ed74988e94481a4e1c4899c95481a569c9ae6d88a8c0d719c8a5ea3a794a89ca047911549d066d508790da564aa8325627b5d12b7))
(k 6 11 0x13f1fe839139fc95330ff0677fa269f0aa3ca26d78a9070eb37c4e720d72dceb899bd772f1ae222977f9df2b1ae4c52b8892b13a4e52a3cb5e16216672ecd78392f1af0728c6b976b72a66726e2727))))
(br 74
(br 145
(br 93
(k 6 8 0x50c9c5545b92733d9cd64ad1922b3d47bfca887759d1e275421ac77aac1c2a932204ce44d0955d5126b59388892056f1f)
(k 7 13 0x32c59c969e99c9e9dcef10e33c7c1ac672a967388c61586399c1c44a7ab71554e4545558f9615155532e6f1d3b8369228f1decb438772e4a8aaa89951555d654499a7f558ec7cce5152b2668324499c756f150537f89d1d60e2328eb2cb73fd07358ff41d1e26b2b4e422b67a89334feb31d09ba7f1d338cb2dc3ac7a67bbd563e97058a3c97a849ad9e0e8990b9e850c1ca2c663b27))
(br 101
(k 6 10 0x1131de83a3f2d0ea89a3a5091374a3f3720e4b5198fa5c899de7f93b8f9133bc4cca4d8d558ec7cab87db1bfe6f1520e8f92b1223a87533cddfe4b63b03)
(br 79
(k 6 9 0x95a2aff42c99aae6bc4c92c1c35e168f85dcce0f2d1fe19c978f8bb83c6447d7a28c7f99e2a3a52f37)
(k 7 11 0x2232b24b0713f9ac4c8f9d2aa82acbca319ce935d7a12b44dae27f0b8fcf40e4fa5dd228ec556f372064ee0e49cd78589dc1d0316e339af0b1fcb4488798e91d28cb7aa891475d205b97e3f551e5ae2ec910bb89ba493a0e89b5e82257273bcaac1c83ba4256b78593b2b72742e0ed71ae5dc7e5a89))))
(br 94
(k 7 9 0x4d2c438a742728f24e83588911065d87948915120ee79224489c53b250d65185c9ad132828ca8d22554a09ac35e825bc4d1224f0d25e8f1231f23e89b5cf31523e5d9074de060cf2326c9d12347a265e2450d35c489af193062619c3c892aaa6791a3d6275)
(k 7 10 0x790978ec643b8fa41cb44b841d072725ce22aeff273072ce98a1a4b48ac64fa2c51350c9ccec310620d4221c910816bc951513220c91389d63219c6b21c9e90f2710f0724e6b92521eee9acbce9a084351f4950267162749c65abb))))
(br 93
(br 127
(br 140
(k 6 11 0x21c8885bb046750d2c5cc7c43ac43054235c60a1cb146847d6522bd06b2a2b1954c14c942c513b47ca5a2c33cadae1d54e2f48329d0e9d0a74e84392e5bc7ea21a4bd1549d19d3e95)
(br 160
(k 6 10 0x4548ab043ae1a4f62a3049d19e26a112e5396e339134f62b0308712e20c8943a7435e262250e8d2a8d744c4593a1ac8f60a1cea24e97a566710e9d3058a4e52b11)
(k 7 11 0x23443b050908d2549d4f88f338713142fa7458a268d0ca0ce5baa86946a552e5b8ad2544e9554a9444953a4a972651519a9514252a92a350f1f116339271624a99d1e2554e2248d2456e182262674e99447e3a9286798a350ebd16e5382a99d2a14ec12d93aa1)))
(br 119
(k 6 9 0x2564e83b0ceb2b2488c175c4c8fa768985e92b59938b12557223e956191f0771bd3b2775c645e93a2e4eb09d3789d92a6b275182de132b27661c1c9aa7a1ad132712e5bc7d2b2d)
(br 107
(k 6 10 0x16f1312a8f143afa770701548b1429d9a89122c93a74df418993513a5097b4b26b2d83cbc142c5a49720611c53b254d4449439a8895ba565b1f)
(br 131
(k 7 13 0x489868f2322e42557a91a5a7c09596a735f4ee3e3f881a1cc3478a5a67191871f0c34acb53e81052e5e9dc74b913a47c9f4ab0e5b351d28992a25b2723f4b12d3ba072f43adc2f50e0714ab0cb7212929094a972878f9252544b5094ab0c588c34aa2d1e12a5c895489c48f86796867468ab9858a4b57a8712261a753f23)
(k 6 8 0x2544c4c5af9034b51e8709aa34bd306264b437c4d232f17a569134951a25b1d4252a12796c9513255231f)))))
(br 81
(br 107
(k 7 9 0x49c548fcb4425112fa5a1a52d4fa540c31f13d4220f2d47c44e9288907968b5cfe3f394aadc1a63e2844492b1f5b9071e72f21279cfc7991e3ce5e0f34b4259f2710932a2a1b49d8cc7d261168cc7c8cc9e22c5)
(br 91
(k 6 11 0x4bbbd072233747c4a98b2712f3be22819153148f98b379ca3a5949fbbd1f79c4c154615088aa857a23ef311d5064e0cf133bccaa162a1c5eae45085523e77c557a284bd2252a91)
(br 103
(k 6 9 0x978fcdd0711d62c9c40e0e2b64e8c91d18a8a92ead22265a7e6f131158ea2624e4e4dd0765a44818ad03ea3e9d8ec9d8249c93c0c4764e9ba4d8aeb)
(k 7 12 0x10918b1d0c58e92227689b2c6f27ea9a4d5a972760facb2f62626b3b998b9135afb2c0c2b9acaf6969f12b0ee4b90f1f41d7218b37111a5a5c628ee4394b4bc7d078484ba0f4b8988725c11543ab412d8b1d9b92f1f758ad475390f221d7a22a7d11d50622c5139316b2bd418bd25ab90bdaca22a0b155a30424d0e454debd48d4c9a97a5c843c454162bce4eef))))
(br 96
(br 75
(k 7 12 0x11f2a2aa93a1f58aff113778c53a41f4ce47d2dfe751073fea221ce94e90733c4cbfd8a0cb89b3c439d30710e49d3f1653ed2c878ca46ff3ac743fcef919073bd96929073bcffaaa4442488c9c47e471377bcc839079189183ab2dde8784843c1e3a26a88a467912377a1e4e47d0d0a5c7cc577c8e2648d3344c81ba4889153149bd563a31515a087922a444ea691074dd1317cea939ad2dfead)
(br 129
(k 6 9 0xa718a24626454c58eadc939727589132e26cf1554950e554c517325339550cb3a8a721d3b254552224a872aa928a721e2b4156893a1e3aff)
(br 117
(k 6 10 0xa58a77486293c47e6e2f646610ea93a4429675282c527ab50eff0ce308aba6e8d2b49e4764ecf08fa4e8744d2210f1110f1349d5aef)
(k 7 12 0x2463e52dff15095bfc4884ec45e6ef43879922ef25679c4c2b52b7f85ea444d65aa0a96ad3cdde872388ca44ad86c9c438791133fe6e5393e7e3bc43a26ff8a8ef26e15b1543bfc8e87515ae97fa2643c1e960fa33d236187517b15489e422b1d244750ea0a1a4d2e2aad7f850a4450ab43a98af377a1e4e8b))))
(br 75
(k 7 11 0x629631d222ad938629631d2444aa7c96ab63ecf0558f85452d91ab572126ad62bbc918e99b88fa5a722c49bb1539339222748fa553e4548a8938e94b1a613370d249c8d5aff0952235f18acf9389d2b49da1cb91168cb163ed7)
(k 7 11 0xb908744c599af3d9294124cff14f238aab424e87246a761a540752549ca925533a848d4391322a877791f12f2563e506266f6baf4254e91038e95a877f8a74544bd072724412362a1e4ead77893a6e6192758c743149525ab193a06ad678670ee8f97b154f88faf4c50c52f65e4663f1507719eb2314de4ac9dae9d))))))
(br 80
(br 145
(br 87
(br 88
(k 7 11 0x1391392eeb73510e47d149e865a1c659d7379ca324ac9c9775b1772f9a92f196419f46592f85841cbe6f312b709aa8378c69d0cb378cb4f96e3accb4acc7370ea4fa1e8a850bb9aa3aa29135b51d5167227c832ee5e95084a14a221c41a15d6c5)
(br 79
(k 6 10 0x9799ceb3c9d420e5e438759a497c74f3151459b87518e7fa1d9646c8397845937373bdee27b1519643d1626850a2438a2a125142b1410ecb216b7087359d65dbde2a628659e42ea467a95)
(k 7 11 0xad20c6290a4aaec41997370836286b32c4193d3baed2a46ccb9b98c42c35cacbb4292a9918a214d620c4a9ae1665a1c4e81d5065392b2707521d971f12a29c9532cea4cbfe7a454659329531420c773a8774cc2c2890219cea9d11fab863c2c8b93a1e263149d272ad0eebb15a214811753b3b06b22ceb56a1c22d2a56a645d86b13abb46ca22765b46cfa4c53d759d5eec3)))
(br 99
(br 97
(k 6 9 0x4c8d2134cb351067ba263050f150ef23eb620c8f368ef1664f3c887609d423c8aa0e760cb1d439071d68f23f1311ea728aef3aa748c84ca0c9cc4cef3e8a74d66223ca727e4fc4c439623abbe8a85)
(k 7 11 0x871453a88f628933e820cbb37a14272e929cde750de49b15d619ccb3ccad11e659d489a147b8f34751623e12c543ac444cfa214c511e77a653642c4291f62a6c42b2d0eb721213285758b88794cc4e1622d0915a9b9b913116c52624bcaa44c3ac74f284ab50e9f))
(br 93
(k 7 10 0x11e97861a563eb713e1d2b712a9f4884a9d28f27d870713e2dc9f488b727d361bc9f7584ea9c1d4b74ac7c1cd2a9f61bdc5b91a2dd8a18c60a652a1827bd157a2c42f51e2f54e20c955bbdc5b97a46b04b629d660eab12f45897a950951d586971455ea9d3aff)
(k 7 10 0x15a8f87b19cad7784a9d52e53b0c778bd6585e92e25ca74ebfc4a89d53bdc4389cc55ee1ef454ebbd86eb0871eeb31fe3fca2bbdd6a75e889c1c4a8eb5392eff2aa56bdc75887a5a2629c56a1deeef6191d0ef39bcc3fdef5527a7bd141968a20d1d2462abd09121dee4ba544388724cf320ce64bb156ec1))))
(br 155
(br 91
(br 87
(br 98
(k 6 8 0x5685d419412133d95944aaa566b8679c842e73314282ea0d834d0ff2d93d4bd131d95725656c9e1687)
(k 7 12 0x794f43a4794c8cb43c5435e2a1445d0d79a8d751519b29344e499174fb1589828a241450618d3715978914247fa648aa121cc6389cac2892284c2ca29fe1442698e26cb9e841c2c4f906cb06320cfa8488325e63a2cad6285085c567246c24f1baf92742d1ba691310f0b9e93436ac5064f4b11444190a48d3448a1d9695))
(br 99
(k 5 8 0x4d51542ccb26af31e662c248591d22aad215968715a8a9154284749f2f27d8a9b)
(br 96
(k 6 10 0xaf9e6a34f5451e6489ae65093a1cd732883474d70aa918aaf43fc9135e062443db5d4625e9e950594251d3cc833994b25679c4d0904b8ee971d49d0e0ff4cc74f34d820e9b0325e8fa8c959fdaec5)
(k 7 10 0xbd0f344a1479a5ec5216798bd3cd2327095237155e8651e65505d156c6c5439150aac54dc7425ec53cd364890b46c41a1c4e4fe9913f9588aa0c918dd7cf33ec4c3bc799fd0a57c911def34a88e8ba873cd8b0925e40c4767ef33f88a87b62a6c2dd2e3ed7))))
(br 94
(k 7 10 0x3fcb306f24e2ad71157b8ff28a8ab5d6635cff53a747f9153bc8ea2aff4388a88e9d456c550eff5984ed2f7bc548e91daa8ffa28f74be2ab36b8eb0f737a5e4be2ad723a8abfd4ec106531515438eb539dea3)
(br 88
(k 7 10 0x3abfd2e53bac25e877b94e77a8c2aa069c84acc70b1094aa32a2a7c9889f4e63e8cbfd0a23645a7c144eb7fa0c2150ea313643a9a6762abc49d2f2b50e4f9e621665a1c9f3ccea13e7d1398592f4ec88cc48dd153eaf28e85bad0a0f34bd161e4f74267685a1c4e6162153eaf1164bd0e49bad8ac7)
(k 7 12 0xfec56bb041fe2610a62a2c97c2daec70136753cc741e4eab293b4be2a62c4c3dd353a98b0908b4ee3e79a261e616d75693d0cb3cc541369799cf27513b3fe2a952764be364bce98588ac6c456270b4ed8e454289022e8757fc4c859fe9dba4859ff3d65a144e5450bb312be176770942b155e9f))))
(br 140
(br 91
(br 98
(k 6 9 0xf72bc899ae638f75d984899e46b8bb5e8af2ecd7938af3dc89b5c339825355e4bbfe57451763fcaf418bd0ff3395f4d15e8789cc421cce21cc72bcf20b643975831d)
(k 7 13 0x29c5eb2c6b92751977651460ce7b9b5763fd2744d23150659069b35c873085db0caf588d73fcaf07baed86578a36bd7c18e5799e26256af58d3487a2825e7bcad5e4adfe83186579feef1e63ccd7438c70731ae56afa6c4cfa48a14578912365dabd3e3fcc3176af12b60a1c2d90e7997a917b8912bea689143abd9695))
(br 97
(br 127
(k 6 8 0x254cb113ab8979f8bba5cc475a7e35c4ea5e972b0bd1d49560874cad5e25ca7162628a729a8f4ac75d63dcb111ebd314b2a9a852557727)
(br 119
(k 6 9 0xf71eebb1824555e3dd769518e20d5e2c493bdd76851d65da4e49d3112b5da4f45588af1e6c70cebb8986721cc7a5893aecb288519c7ba2d1dee9d)
(k 7 10 0xb13a45968f1322608f5d9e68593b1c27e26d7095478e9378856384aa7d7612a83214a9a768ea0493a766f11b2ed2a748850cec589d1d5f0725a51e4e17a6f9f9132631b4cd3e2a688ccd2713149c914298a32ceb4757bdc6289a1d4917b8474e6af09757a7ca9bdd2a13b8a8754b8489bc9742abd971f)))
(br 79
(k 7 10 0x1ee53acc31562c718a46c8da5665c4c758c589cbc97a56ff22a25443c4d8a659673b42abc9da5e51dde44dee25e2c4e99da155e47c4a90b2f758f70bd1d52b4748895a77450df6312f57083d8cce7bd2dfebb)
(k 7 11 0x1eebb18e778c56bb042bcc71df111ef2f0cb578c563d1d0e10ec54984be6289bdcc7136ef798aa92b4ee8aaf2621332b10a4ac9c23caa57cee8abb7fac4779ee2ecf74d851c1cef3dd0e51c4d8754554ec12edae0f74790e598939cd4e29daec111622c6bb04fe274c15384ab051e274f7136c14c4a5cad2f33aedfebd))))
(br 74
(k 7 12 0x13d0f741d1f8495e3dd1f75aec3ad761098fa0e9f20f0b57ac449d223dc4ea368fbbdd6274bb6baf44d4588df4d1763642dae13f1b7b9272571177823c9f2eaec579ee9d09cc755e5dac60e11e9d25cc11074793e2052ebb11d3189143abe3ec30ba5e8878e8f749c79a8c9121e121ee27e0e4adde53d094763ebb61816e3ea307f8faedae2173d11da690e217071fac55eb7)
(br 66
(k 7 12 0x1ae75b1c26ceb7baec7493d4bd023a52f4f4baaf0877b84f90ef710e20d3ec775865a7c6594f0b57ac48893d077c9d1fb2bdce93785798e1bcaf2769f7b94c47d76d72e85394c839de595ef5b408af0af838af7b98e8332c5798e79a9d62c31ae2126ba8c578bb61bdca21e46195e40bdc7ba5e5d3193d1aea3212f779877984c712b26abd0e51463b0c144f74192b65abd62b7)
(k 6 10 0xcb0f75d8b156a7c20c57a1cd25883395a8735d454eb0c588d71067791d63a1c3bd46f346adc4f847aed865baf4638eb5d831e3a8714ed75b8659df651ee9d618ef1deeb1eec335d7a65))))))
(br 75
(br 145
(br 88
(br 87
(k 7 10 0x1351368da565dc941e68a8c9d4a3aaa0ff33cacd627d1620cb97595508f555ff452567fc6576851fe41d0e21d6e2ec5da144399c95976b78f87547a542de3a1446321d060aa712153e1d6850eb61a3ceac5)
(br 66
(k 6 8 0x31c7fa3247cff4aaec2b41eddef3638958f71f13b8cbfd76b908f28a756385f23c2e6324ac7c3a932ff5db0c23ce91ec8c9ee84bfd760ea4cbfd864b4a3c6c532ab1929e4793e77d158eeb)
(k 7 12 0x11a31cef3ad149531426cad1768d9288d464ea21ceb6281ed3a0ce3dc75251728ecd50ebb4ac7c2aa753158e2ec8f7b83a98ac7778c708d929452a92af79682ee4a9d2b44951aaaa327515a212c73ab142dc5b8f6ff5da563e5b03bde6b930d8e2340f6c38f93e955d9dc28a5ca64f34e95a21c63bad8a93)))
(br 91
(k 7 13 0x5ca144b51147c428f2af22a54428852b49557857a565a1274aa0c0a6cb1ad2a9f0478d68f8449ae6aaf4aaec314851e45d8d69557ab4a35f25615ef78d81f47956abcd63fc42b0c56abd769913149e7a7b89b32e265691342877a3e9b4abcc968c52b5362b59625449b15821ee6b11f1ad2a1ad5acb5788d10ac523e19485454d2ad1fe1ad5e8fa557687)
(br 97
(k 7 10 0x749eeb329c2ed55265ee43ae4c50af288af3a8af3c88fae42e577072bd0e16657ce4599729f10a5789b1c63ebb7ba7447d7623ebb34832d3eaf0695793e23e7b27c47a3eafafaeca223ebb27c83996af43865a9c8f8e202b1c4b71f6593d0bf5947abcea95)
(k 7 13 0x47deebb0b943845bbe26c712a2550e42465c4c65bad8e1168f996c75c8b93fd662e4851fe7b90e132f75ca7409af78890ac50eb2147baf98a06b3490a65a1e0e1a4857fa557622a5513d659d42e4464aa991d4d6758991c4755da7432d0e898bb7ba14107389acbb898ad2150e020ed34528a7428ab428a15eec518a758510a2b9358710e2c50e26b5d8ef0713581c9ad0e0919e9aceb1f65a555e9f))))
(br 140
(br 91
(k 7 11 0x7b9feb30f32ed82489943ddfe59889c6c7bcacfa10695d94cb28e419535954d95bdc8d9eef35c82ed1ec32bc79ae56285079256855885d88595a1cc30b644e3644e567d4cb140af95d350621d2257c9595393d3495aa6875d88f29b1f799131fe1a586bb06b8dabd3e1228eabd9695)
(br 88
(br 66
(k 6 8 0x3ac499e6b91474ed26af15e8385dae63e51483a0ca7869473cc8faedeec3186419655541d483b2d16564f91f2273129651ea72728b2b2caa2aa257ced76ff)
(k 7 11 0x1def333cff1e61cd9e499ff2523a30cff5d87bc45e61dd3e26cc32e4ff15e276bb7f903309564a9d1e6678bb7f8a2bfc4d90e495457faeccf30d3a14479579d41d55e47c88bfcc37b8759727faecaf4fa5420d8e4f9863ad9e26f1d7f8750ce6d1e55ec5))
(br 97
(k 7 12 0x2cc7ba9c899477babc748a72cdeeff0ff7bae4c5126578af2ed3e126b323675abcf220e8fae441abd0e2e44295f470af9bcff429262e63ed713e49dfe51c93d4d5e10ab98faec88a3ef37ba744f87bbcc9f8f87fc7c839fe4763e9f5d83aba54e0bb8da56811226947423ccb8f9d55e95)
(k 7 10 0x1ee8f851a15deb91ae7b8f78facc7791147deebb0951168da158a20eaf3ac95957264aba15d6ff599071ef13244eb13a6292a214959dabc4ed0a2158a4abfd76264550f72aa349d9fe798ff2bccb8fa55729f0d71969523a24dae8d12aa7609130ab3d13e4546543a748e9e6245964fa55723143a93e65a555ecf))))
(br 103
(k 7 10 0x27688ab45b96250e22f30b12b61aeb1d63ad9627446ab45c95a6517258a16131f13d4195a255ae274b18e843962b911d56b2c9386f32cb78e87b6b8b175a563f0309d568ad11f5c91f56bac2463eaf4a875ab5463044eabcad7484fa6a92a74468f2ad186579728509f57a55631b)
(br 91
(br 121
(k 5 8 0x95c2492c9c61a1484a4ead095bde128ea361f48f93a3e95)
(k 7 11 0x58a14425277ba0e8fa54938e629e2b64e955c90308558c6d5e20e8fa55860af2e5628518646d5e9531d7c32895bdc4ad72b14290315e15f7993a6e77c6c938af30e37070b9a78bb9389f2ee122ec638ec7d2b4d042abe56838c12544acae3e12b1f819274cc2ee4e214958fd2c2b4659728523a47612958f9df2baf927222214ad86bdcef23a48976428b143503568bb4ac7ea687))
(br 97
(k 7 10 0x83a1ce9102f71071d2f7418af3dd0747d763dde6b111f5787995f271731f277074388db1c79c7c5dc1d622762be8e8320e8f8b98da7c50e0e2bc858da3ebb1765995f53a3ef321a4ee0e2e47b8fb5dee9d0b14f51e749ae1d31b7b8d71357b93ebb2c418e36af8f82bc9f8d8af8fd446b8815da7423c43a9ae95dac60e95)
(k 7 10 0x31c46d0aaf172578f741caf43cec63bcc3ac7b8890d446563ac25572d72be3e15ecb1722550e57aee0e0e6a7ae4eb10a144634aabe3605da55df1b10e2b546215622bcbb35d2b0705c95e9d2229512a855dbde7635de69f))))))
(br 70
(br 145
(br 93
(br 79
(k 7 11 0x1362f5fe75833975732f17a428e2848c717b074ec4c17a42d5ccb0994757b2f7f94b2275717a96cbe0e2e4227574cc7d8e8709941d4e3fd099288fc9498d1626515255cbdc32d09067a8c1c4cbdd0e20e7b87b8fccb47a1cc295)
(k 7 11 0xa73791ef71ee43b1c4e85465e3055a20e47d153a877f8ff23f1341c8f7b875bdc4e895a89eeff53af44392f24a4ac7c7589584a3dee214cb2f49292a2b50a555250ce47a0f455e8aba2d96877f8b912532d1e274998fa1d8eb117a4c899398ad132a7488bd32c8f997352148fa54979fe8f96d361ee8f22296cbc26286d457a65bfc899093064a4ac7d0eb7))
(k 7 12 0x10a5143de8aeb5e8f30e69f59a7424eff10ef75984c9cc938e6598f34dbdd6ec110e1cd1114e4bd66855c839936990f242ab56e214428a73ad1c554b66590aad09908f9da3e65a1caa10f1f32ceb1d0cb11e659568a1ce4a1deb942bcd620e644c268aa9a4eaeb42ab439ae53ec7))
(br 93
(br 91
(k 4 6 0x309234508f439af251514c962850f74393695)
(br 79
(k 6 8 0x2151f2ae19e8e518614abbc28f4b43925255724ec9da4a4ad1e2707092a75724c488bce2610a4cd2c5c9326f75bdc898f7379134bd0710a873dc30a5696ff)
(k 7 12 0x8f838c78f86b93158bde5e87097ae58e2e449cde9b2c5de25e8fcc4478df2744deef314e11e95bdc439457bc953a24a9d09ba9893d4d4b2599ca3aa6f713d93a9623e93cf6be49c8fcf531a9888a0665d1495d5525a38f797892a75519da1d62ff)))
(br 99
(k 6 9 0x2e461172308a36084fb5c872e53a22258bcc798b12e68ecf1969f2ad146b9665b8f327cd713e49a069d5c879ae563250b35c93e2e56e049aaaef5cbcd6285)
(k 7 12 0x12b7fd14488a5a7e8ad75e8cf0798f3929cd3ed75c87f9ae9f02f68b2b35dfe3fceb1d74b4f8b928ad779bdd669d1ae2153e35c489af0367810f038e89589b3cf709b2464a9d5e89d8cba3a1c53bcc798f34764acf588488bd40d366bc943bc913cd366ba1481936955ba8c1eeff07fc957ad759879a6ca384964f47489252563a49de624d036ba8d9e1aea3137251464760624e8323ef37ba556ec1))))
(br 78
(br 93
(k 7 10 0x172c72bc7b11e5787b95f2597a1c4295e2bc3387547c0d0eff0ef35cde35c1dd2791c1d0e25ed718c87071165d258857ba4c61452c99d0f277faf46b9ee247074792346d07115254c528c9d5e2631341cf70de2568f277785ec8d2b051578b147c9dfec3)
(br 87
(k 7 12 0x40c23c2aa8e7695c9d0e41d2748c8d88546e2649dd34711b93a2b2f49849c47c0e8f3b0a3cbe4e9b20693cadfebd12b3ad0a4ac63c6ceb8aa7c428f78a8b3a0f3b28f1b1632b93b0c1af0728e4e18a6ba8e06455274d89fc0dd6cf)
(k 7 10 0x11323b2788862c744c8ba40b5e06cf22a49d1510e6bc0d9e2232745435dee8561a9c27ec73fd864553e12a7d6783de7e7fb0c49b3c8aa7daeb91ee40d9e1d65c9868563ac48189b2464e40dae21cf320e4548390f4b89843d1e0612243d64145374793b3d46bd)))
(br 94
(k 7 13 0x8aa64a712a54491305322154e58aec2c50e4f89f3cdde28f270958989593a6c8aa459e0ef42a6cb922a915ba8c3a86f2065da1d154885ba4f671bcb11628f0ce3cb14348f2e94a883b0c839ae9f1134be2a02ed4d2393c4d2f0d2288b35962adc589d227c9125f4d1c4864ac74a6c9528bfc9fa0e9393b51e062564dc9e2651d370c5a3c9dd258e5e4dd3b48c74d1c93cbe365ca4d0aaf)
(br 98
(k 7 12 0x445033ea3a6b8f740d362369913e67a6d8e1fe8187bbfd0a995dadc4f99e44503136951366ba156ea305350af710a9f2461f5ee124c12eadc7fa4e81b3d2aaf19e27c9327693a1c49bad8e1fe81849d364e7d4c44acff49ed2852ae95893cec9b7f9e55eb1)
(br 74
(k 7 13 0x49d1540c74a6d6ec119e444850f793a22819f4e95ba8c3fc619fe8f588f732c7fba48f5baec41c856189b6784554d8da149b5b9622dc57d677b8c39390e5b9bc1756e8510ab135842adc28ac51e0691450ac317625e93d362ab722acf2c5d2af)
(k 6 9 0x57946b727c5c91531d6e1eeff2363392f3fdeeb75da6425eb95b8b716eff5d89329caea7c49b0c4c92648d2f4fbac1d75597ae58e0a2a328e5967625e7bcae9a931d27fa7d5eb1))))))))))))
(br 90
(br 138
(br 116
(br 82
(k 6 8 0xeb16e73a5622e73b4c9490b4de76af4f9f42be5629c298632eabd2215e594fa742de4e2ac9f2de3e13b4fb4e2e2dc93cbd1715e4f92b27da73b7b93b0ea1473b4fb4dcf0d)
(br 91
(k 7 10 0x26efb21a07d35d3656f70ba3487d14d96a3e695682a34d34ab55e2ec97063a68673dcaf45c632eab523270bb368ba5688327cad5790d2c652d3757ab4d225c3dcaf948d2ad48894a7c4f92649c3d579ce2ac514bcad392524a6968588f9ef4ba68939bab4fb13)
(br 85
(k 5 7 0x6284b9a67d9ab9c34c9f8bbac3e9224987d9a9130d23ecd5ceaf)
(br 79
(k 7 14 0x4ac26e7d9ac6c0a3378dcbc73a3e7b8c73dd262568f9699b9f48d95a699a89ba3e7db1c3bbdcbb3b04ec8dee1173734c4ea6f3b48d8e236af0236519f4a234cd55e7f15e9b0d2272c73eb14348fad373c4c41a269293b25e9db1e3e48d3529a928ad91a6c9195d97b4dee48d0b0fa4ed4934b4e2eeb)
(k 6 9 0x9115a2b4c62465215a9b3ac4c2b4fa24f2f53535318869a47d0629371328935544215832734ab493a4652af)))))
(br 123
(br 91
(br 166
(k 7 12 0x2ec9f13f4bcf620e96ad1060ff23f275d93e2971342427a2f27569a50a12d47c8fc9cd2bb44a6c1030d176564265a08334a14814f849a5a6956abc424ff14b94a3f134f8ff1072713649a97135689f49c27c978ca9618a30a7dcf13959f447e124952f28697c7dfe083a5cad1f1f6262b457a3e45d072b10d1f51f498c71b26c23e5a8faee4e91)
(k 7 11 0x5b3ea6c84a269f2ec578fa10a3ec9d36ad25a9792f9392f4b4526365dc9ebe4ad0925eff07d80977272d98c46d064f8915d87d2be56568b691b418aba7e2639e567d2863eab6c64bc40a3691122bb15f2b256a1a4ead2dca49590d0baada18a189ba4ab52d9382dc34ad7fc5c06b93a1442a7c21577454d8428f29f5785792f50537011fe89a7cfa224b1a7d4a44c4d91f2709389bbd22bd))
(br 79
(k 7 13 0x34c9126c4ea9448c837594d43459af43f98a26aa8cdd0d4d87f26e9b52cec20d234d9deeb1353f93662a771342c6c1f636698eb8b8af0bd69bae5e09d1f55ec5047c954ad39da8c579fe77828e76af3fd8a1d489a76a18ff979f43ac249f8ff9ba7626f3b8d8ff2ff23a18a6a96ff4ee5e694d824d233aa6c97bbd72ad)
(br 94
(k 7 10 0x60c8c499769109b739271312653bac608911469b49dce464ef1830124626c4bd238dc9d829149abc2ccc123d5e6585995f2522f1b0cb49946ef9593b5855112593a3c5450a30a8c1d72f4d9decb2aa276afa8b0602a51762bc9b60848c64d30bbaea6d96ff)
(br 82
(k 7 12 0x4ed2d43480b1c0c72f24f3b499ceaf05798e5e8bacc9d91749d3b2e91934c52d2b97a2e2eacc2be764bd3b45e569d92a3c45e5680a8c34c7511e5798dd64bd3726a9b9d441ca5fe7389b34e768bb2c48c97cee6e2be562be9d9860224e631366987f0fa63106d349cec32e02ff0fe20d3620da7178692b22e49a0d3ac1)
(k 6 8 0x60abd012127f88f212ad579fc568c12b45351f2b14d9595b1b57c9cd31278d9964a4899ff4d4bc59cd459c9d5a9b)))))
(br 137
(br 91
(br 62
(br 166
(k 7 12 0xd31ce49d2f8ca44a5867035996693fc246593635abefead29615e519b9ce31d1f52cd339e1b39051cbccf8d8e7578812f457848abca38d92f3719e77d2c4a9224bb9d82106a128c40a7da72b12f6989ca66ff4fd1fa58c134e6f1d)
(k 7 12 0x14180a3b1b25e4d54595b042b66aa092f196ff07b408af27e360fe5d56b9e522b477aaec111fa59a673ce5564e5416791b1454e5cea5a82c134d7b6315a12f2b15acbab828cd355a04ad9789b32d2b1a6ab23ecf2f6722b456a3a630a318e5e8eaf4cf8dcdc9ba52a08ad9789ba96af19ec734e730b))
(br 128
(k 4 5 0x4bdcf1d2944095739c8b0d)
(br 73
(k 6 10 0x86904a5a6e86c240ba832f4a59cf0d57cac1a4849769a5ea7c23f1b5e895d34bd86a4405d57a06121752214b4dd9f634acd2ad1e29193f3fd1fa593f31caf46e6f1d)
(k 7 11 0x1414e5231f1230d0d2ad21a5e85ea9a7326d7610a2549b3c9a55a510af11f3fd76690d22549ba861246d1f489769a26c26d0a3c9148490b4ad5e811ce691564ae9a918680d6af40c2485a6e39c86a3f4b4de9a6921a8fa455a31462a3eab1428fb3c47cc512ad39bd363a67))))
(br 103
(br 101
(k 4 7 0x39c3ecdc578e723a56cdcff354644dd5f0b)
(br 96
(k 7 11 0xfaa30eaaf08d9f52e25cf655cd4539561ed2eff15e349721ad1f488a31de62a5cfa8116ba5856cde364d4ff5045451b3e9433709bc6cfae73f846e6b2b9387d1425797249c973ecae3223a56abc39d5a6924e4b98e474ad739f58a93)
(k 7 10 0x2849129c9707d6287d9aa7c1f66a939de4ac39cfa9f62a4c2733749ce75792714220d8b3775893203274dce726e73cbc9b9cf393ea8c46cb924446dde694b8284eb350c541a058e1269a9fe971424b93ec7a5863cbc858fea147c24e3697b166e4d4359fc49b147791b9a9f477a45cead)))
(br 115
(br 101
(k 5 8 0x31c5597a4747d2b43eaae6a7f0a58d8a563a6c23a7f4d8ff5590d1f54ad3)
(k 7 10 0x12909157d3486a76a514e2955ebd21a5e8579bc3b9744d9de62a4e9a9f09b25eef14a3eb4e3a8083e956ef09bce4fad34fa8c4d8348a23bd273ad343f93662ca55e1f43f9de1f46962abc26b4d6393724d358da6d3e1f4939de9124e9b55ab452d1b15b275787d056c9cfaaf3f82527d2055aaf628ef34c69ced4a29c245deaf5e877a94a7122ad314488af498c53bd2e3c83fb4cef519f556c1))
(k 7 12 0x3fc4ba4e93608ff65894a4d46af10d60996a7097a0246d2f8ea4d8209b8ea4d0b65b1c1fe49d26c112749a8d5e30449bbc8ea022ed96ff53af44e52732c8e828ebf2b4064ec15783b94e3152ec107757b2dfe4953923e2457a1dc973eb042ae51c7d2ead77aac29d3726ec7978c521697bbd461de9729c8da464de161fcc542c9ba469b97b1d5a9f))))
(br 151
(br 91
(br 127
(k 6 9 0x9f2b4bb1de568d32ec89a698c568a51f4912165da04ad2eca42461a3ea3a56834cfb4d474ad4aaac1f5222447d3c9debd)
(k 7 12 0x6b05b3e97a33ccb868519f41824159cfabd9ba031b15a4b41765a915d89b2ec5ec6e0327137404678d92d5d8a5cae06404ef32d8e40cc72ee3e304489395862e5d28d4a1825685e96cfa2ec0431ca32f6373747d361cf1b093aaa8a52c4a8ba7da6c0c0ee5d254cf2f6373715a1847960c04a586b2ad2a65c7d5f1d))
(br 82
(br 81
(k 5 7 0x2ab3b41b4c93abc75a4e1dc8ec9d5613eeb49d1d8bbbc3be02e7)
(k 7 11 0x2bc4b602c715e638939ceaf1274ed3ac792a3c738d323c8b2bc779a71d63b2c93885c9d5e0feab2bdce24f014758ec115e638a74b49bd76769390123e80cec63bad2718e699fe13e80b1dd631e4f254786993b3feaa3be8634c7fa2d42a725a9d84dc04a78eb1c9695520d264dc833eabd820eeef1a6e70ff4591d69a9c3bc9b8eb1c319a685abd965d))
(br 103
(k 7 10 0xef49c8c98a464c549d024dd19069a283ccde3ac520327499015151d9aabc5693e46460c9cef2b5260fe77a4e9311f57cd52ab90ef4650622ca39b88f08385ab420d01239dea3408a68bb191068e95ac515628c7731e6eef4983ea6e1f50a4dd5ea332c9398e28c939bab66aeb)
(br 94
(k 7 9 0xe73bd2714e738a3778e791a4e9b216698cb11749cde13e7d49a8ddeeb0de49c9bd164649849dcf2324d1e1bc93a4d4623a9b4650b10191c9d82af0ab29c93a32858914dabd821f49126c771a6e729d96ff)
(br 85
(k 7 10 0x26caf2443fe06475a657b2c4747d24e9157873a451d0e78ebfc1dd2786a3a24e513eabcf2c11de4d8e793831606e71cf277f89f75972ad1a611d969ddde22e938bb4051d304eeef5c8eb474e749d5ea3)
(k 6 10 0x63a44939de18e69b2d371d18251860947374363625462b0480ab469a8e3a4064eaf092a02c12b55e69996ff0ef31dd60ee8b92563bad1e31cff11d63abc63bac5791f63ae55a2ae34e2eeb2bd469f))))))
(br 165
(br 81
(br 91
(k 6 9 0x46c46e9b373bc1f69a40a365291f5dc9c2bc7d2952796927a691f86c2417a67c6e6e19f1b9394917c4da563f1d)
(k 7 12 0xafaac4de769f03eaf52655c9c4dd3e12e27292abe168fc248fbac2964b2755bbc28a8ec6d0b9b88f87377a5c1f66a46d8a29a9a9f5de85cde124ad1f23a25dde85cddd612556c244752b8da4a2547d2b55e75a4c15f2b8dcd64ecf26a4a9966989f7789327ce623a4349d99f379ac6c80c9c1f53ed317a93bbd5e23a6f4d892cec40e7693c041fe6e9c91f65c754ae7))
(br 74
(br 91
(k 7 12 0x6b739debd0af9688dcdc9bbec15e778dbbc57c7e9b0926a968c118292cb4bd1834d57892a372d2f418e374d4891f17aa6a457605355e6b47cd30923ea1a455b2727211f57c24692441a5065d9b426755419224f9f69a1f4ef5e8534d2fb47d5aff15e3edce7f8632f4cf15efb05b5792e1f48169bfe6e15e3d8f867d94b0c6c8f8e7b6d364f1d)
(k 7 9 0x4991e24d82af07799d5e1dd96ff24e3bd5a3bc474eeff65aac778ff478ff25d5a9f11e2bd826591f3fc2b4c17fd5cce2ac6f1d6813fd2e12e49b043ad26ad93b3c24d5e244a289384a7c474bd57a3e3624cab33d5a1273bd7a2373515a8ec9c8eb1526af6088da3f1d3fd96e7))
(br 91
(k 6 8 0x1254dc5ebbc57cab39e1b091ce8f867c6e6f1d137ab91d2b68626f1d2b4bd43672ff136a184daed1db084dc74ab831abe36916085ea464a18d434955b27)
(k 7 10 0x65bfc478ff24d82af03bb04578eecb7f8609dddeab0ef4789dcdd5a9f0ad759337f87fb04ee08b7f91b57b04cb9b855ab4499011271b57b064ecf12b28a9f578af0ab8495f254783fa4a8dabc57b3c7faad5a24e23dfeab0ef5e95626e809f526af608ab3fd96e7))))
(br 81
(br 91
(k 7 9 0x3bd1b083a694a5da03272726091f3bd3649d1f4ac8fce473c6d5f1d1829c88350c95a3e8bce65a15393a2e838689bc5ccf8e885224af0ce435066d14e779063bc33c7c4de367dabd2a5d13e2371d27dde419f69b09)
(k 7 10 0x26cef2bc77a2ea523a75a4e14d939dec14e55eab1de13b24e36b91a6eb09ca0da6a58ba7c4d4a59d8699de9f8489bc6ccb14a9b04f8af49cde36ef8eb9c9da16658ef1decb3e91f49d5e4dccb26e77ce5d6cf))
(br 91
(br 87
(k 6 9 0xff4741ac35af583571fe4763e4249195a5ebfd1d9bce425a56cd6be15b2794848c8d455e9371cf29182bd8ec6c40cfb9b8b1bee4e475033ee3e0639bc7d2723ae78d88fc743ecd669c9e574d)
(k 7 11 0x1170d3a99f74f0e78d9de4b23b2708d9f74f3192d8b93747e9a47c33e7e9723ebb27e8fc0ca791739c971b8e821577431564251f5dd3496a9a5e8635dc6e4e9114d5d89ba3f032ed2234cfaff0fa5688a2e8ef47cae40dfe39d173ed1f23ebb40c77c6e3a2371d11b8fab48faee4e9b))
(k 7 11 0x5388eb9d5ebd0ef45dd64ec77bac73a3e7dc269a1deeb5e88f9cf093ad1e9f039e36af4f8b91de6955850dde85bad9ead1fe46d5e1263bdce0ce9b7fabd7a3fc49ae435a5624df6af67b04569a642cef679032bcd35589b176ef19eeb26e6993777bfd7acb))))))))
(br 142
(br 88
(br 117
(k 7 9 0xef27696b1ccf25eaf0d33bc9f8b8a6cdd9e3bc4048381b3caf978ef45c8b98a2bda677d347795e67cde72a30ff5791934cb0a72ff5389cc8c29b1947c5c8c94d4bda677a4d8e119235471715f3729d9ecb)
(br 129
(br 91
(k 7 11 0x4dbecaed7c51d5e4bd372d093a5a8652ec250d099284dd0c7d24e7212e41a947312e9b8b817506af1cd9f63272296ff3991f3fd2f23e9798c3ee731752849c5c8f92d52e5e634d96c52e4a1a7133e88f25a1651f1705d62e618ccfc96cbd1f4d812e964bdf76d4ac1dd2a49b4d5f4d)
(k 6 9 0x1f469a9463a2e678679cca52be0e31c578f31992a3c4794e3145664eab5787d23262abd9ea31363fc7fabe3231c7fabda6cb))
(br 132
(br 146
(k 6 8 0x12711f074ec52d1e2ad462ed6f1f1a649cef798d34d8a32dc93bcce6931a69b8b733e965d8ff33ce6cb07fa3cb79189731465c7e6e1a70747e96af)
(br 156
(k 6 10 0x2bcb793bec31cd31a6734987d6595f070af699de52d238f8c741ccf2ddf74916e2dcff47e9633cc72bc837d8b734d970d1f628c4dadd4233cab2367dadd5e1f45199ea16583995ec51965bc7e9337)
(k 7 10 0x41d1f46c6796e79c9c8ba361272922e67cb4679df3b83893798bb16f4b65d8c7785bc7d173fd963bd1733d3b8d92724ec733cef7996c4de2e7799e578d349c732be0e33c77936a10a7939de937988bb4cef6583ed2aaf127578e634d6da59b43988faec93abd2a5d13734e4e5b4d3a59f56f4d)))
(k 7 10 0x49cef7989692f45e765b4792d5b85bd2c5bce596a51de3ed2d9399623c935babc14a9f3bc2ae0e1f43eaae4eaf5184e62ea7126c72bd963fc20d4220d96a524e24c3ee4e9ca56520831ddf69524e186367da6abd6ed3))))
(br 81
(br 117
(br 103
(k 7 11 0xde32cef49c7c4686977a9c47e96788695392e44d03629df471e2628b1ce49791f9cbc5de11a4953b598cc5c5651a2768d114d220c41a344065a4b6b2a59bd7a47d0124a77bc49789d92c654b49c9c24a938c8bd12e937787b073239272fa4d8a2f4928fa539645e996832b51b37)
(k 6 9 0xd349c5c0d26f4951a579512743c4de69a6e9377af4628974dd270de4b5454949bce4ef1777aac113a697b47778bd54413b4592c641869a4b53aef093534b39cb4e2e9f))
(br 132
(br 103
(k 7 10 0x13714b40cbe8d26ec526eb711b78bbc52eda4ad07419de5654d5842dd4273db66f270469a53524a53a6e939d89b94e13749a25dee78d8ef659272ce31637370694696e59d27071074951a4996e65c7e967324e24e6e40c9ad2d2783892c1c8dcdd8a26f1b4ad6eaf)
(br 91
(k 7 10 0x11f11f469023e8e4939de8fa249b89354e0e15e937392b8fca446c4bcac44aeec69391f23f374dc5c4489ba3f2752cfa4cd2b14d4dd135923f4b57aac7794b83a569b8ef2d84acaacdcfb3f3bd261fd3f256ef5089f0e64d87d27cfc8da66ef29dcef3)
(k 7 12 0xaf3bc24e9377c5cf3296af8a5478d30979ba2f630f3acc9dde256629a72712593bbd5eab18a2eca8d2cc534926234c534e2e25abb34dde3bca5c1d5e9f14a47caf27ca51273e99629572ab3f8f140c479123eced271cca7468a72953615f3949da609d4f91b4994499c5cf32ac45d267981653b5955c9ddee7)))
(br 120
(k 7 11 0x3bc778893bd562367f39cef4fae41132544c7f7388da256e46ddea508d9bc8dbbd7a1968f1bc7b0dea711b19c9d37af4a5738a50c24dcd29525e7792f818ef738c18fa3446e6e895ba6c4f9561fd9e40c4dc4dce2f486b9c4a8fa49b3c3faae4e7788926e3ee4f6d0694aaf56eaf)
(br 129
(k 7 11 0x47c5c5391957af45c88f5290713a5349dacc9d5eab10762a3241d2b47c49b14a38a3c1d271957b3c22630602a546852c94a1c064e25f0114397a9c2c896bd06192a72a54db9c46c8cb069a3047720c8952892c9d2f27e9794e3047d25e835ed4c2f48a4fd2f47e9a7b4d855a0425a9ca249520d9e20c955e91495834a24962f52b41d355eb7)
(br 105
(k 7 10 0xe70df470df2fb18e7a58a5a4c97aad5f0706f52a764d87d26e731709d15e5cd45ce09da7e2e73a944a502af9c91712657af48ba7c5295eb70a59d8ef27e260debd2953624cef0fa9f57b9cc31b0ef07d5eabd263bc77abd5613b0d405ce0fb4a87d49abd6f27)
(k 6 10 0x13a6f5395ebd0f329452af4fe46b9c45c5e9febe29679d248087fa5af4e79f91712780af65e4a449af55eb716e2dc8b1ce9b96e62a4d5ecf))))))
(br 137
(br 120
(k 7 12 0xa15dbcc26c7f60a9c60996af1264f897c65e6c715e0fec129c3f92ecb097658c132cad63d451a12a559265451aad18e24e36cb4db9c4fd56ef0fe1427f25cd61acc247c9731d038b88fa5431e5e8fa5240ce747cc28d1314cd2f4fd1b4d18e8dcdd36206639771719647e9645cab9999c1fde6534c244cfcbc91294c6d22175292ac25455a04d615691254c35909530a4d5eb7)
(br 129
(k 7 11 0x19683aac25c49c1d8acf34c5584ea4d9e0912555ecf658a72bcff107aeb3d831918a6989ca6c4d95e33e72c55689734c2729357b1582e72623fd8a26cab8f93915e9fa0f4d3e91b4fd07272ff47d2645c1f49351d5e5e67f4d27f078c84dd1ca5bfc534f64d9572f0a69ec9bae87d26e8b5f738309f494a85a6b7)
(k 7 11 0x285e64f96ec70af5b8a14b860a929363b3c3156e3159e4ec9f18af333c79add8f370a10c2af4a45095f5f26ebd5bb4c2dcaf33e8e16e33d2739978af33e9618462ce66e136cb2be948a7254a12727d30adda629cb731c4b92657d6e7f0c54992ecf0cf9a96e07567a4d8aaf60b9ca59564dd9e23ec70c555abc18d06539560a4c6d8b3746526cf608d32bc94a2ec7097468a724c978cb3d96eb)))
(br 151
(br 129
(br 91
(k 7 13 0x32ca715e53b3c23d5e5294e1f6af49820d4253a44418f665a9427a6c5e1964194e9119653906a50ee3ea6cb72915e4db142929b96c042bc22a6d8a1f69b809e43f91f2f895a84558f74347ec69394b7f8fb0797d93c3ed1f1f6528096d3632cab11262a02451123ec7d4b65262d355e95)
(br 103
(k 5 7 0x23c658c560aac7b11e29d1a234c53d9749398b47182568ad305724b64e2bd8a93)
(k 7 13 0x2bc60a96304cb69b1c69996196d35788bb4d4e1966f11e26cf75f52c65a4ad36397424e9324ec15794ebd0a58382546b69c1ccb18ac1578f134d4eab15614a7f539a624493956538999ad016389d1d5a6a50499acab6989362abc049529269d093ae974499e64a236029b478b312647aac1bd6663a3417c95478b953b4c24d5ec5608c729c53927272c557a4c7faad5ae7)))
(br 120
(k 6 10 0x15eb709b275ce578c72dd0665c342aca71573346cfe0c149b3dd623e9f2f5763051f136e76382ed36bd47d6f17)
(br 117
(k 6 9 0x1fe5599f2713e67b1c96c5c2bcc745d3e24c52d272767ab41febd2ad5e1274995f01638af2ac93a0249e329367b045e99ecb)
(k 7 11 0x4dc65c34a29962ee5b0103fa4d9e0c65ea956e24f01638678bd9386349d6f0157b042ecc12de2e2942f54a1856f6317a55abe0e39c5b89b294b79c977178d8ff27694835a74ea931de839febd21ae70932f4af83aac6394e73b0441d433eea215e2bca12ea0ca71223ed5e9594ade4ed3))))
(br 74
(br 165
(br 91
(k 7 12 0x54461a6abe0e3ed437fb4cf124e0af93c1d1fa884f3fd122a244d34c62868fa2434b155649c48c7c498fa3484bd0eaaff94894922e7091b2c9de70907f17c67957634891f4d92b4fc2ae567db9c23e9b0747d5e29b2b47dff03)
(k 7 11 0xff09360abc7f88d3150334e0eab1fe3160e9f14d4989391e7da4d5a18c81b1431af5823cc81ab55646d07305a634c34d270965b9c4b8fb3155e3cde21fe9711ee71270781943126c124e8f12e1dd377fb2dd6cf))
(br 179
(br 117
(k 4 6 0x2bd3e67ab42729367b04234ef4dd9ecb)
(br 129
(k 7 11 0xff29c60abc2be0e41caf3fd96ab15e55b9c2347da4c4b9ed822be0e23596cf0961fd3f22e9f99e8fd8c7d88f2731f5d95727489fe4fcff47d3619655c1c498c65ec6d392327d8ab3ee3e2332d95d355eb7)
(k 7 11 0x2472739d7aaf12e24f0157adc6592e5791b1f6af20e79aed3e1f71b26eaf0fe3ed1b5355f2709b468af7d91b22e79cacfb93a5c65893cb4fb2d8ee47d3648c7fbecd2bb5bc24798e725279ade12304f32dc33d827996f271e64e49b5baee2e27c6595ee70bd4d93757ade36f1)))
(br 91
(k 7 12 0x25caf0cb8d9375787f11b3ee9a1a556af93889204449a52e48c8fbed770908fa6caf30bc44262e7f87d976ff0be18d1e37a448d9f6af93b4c2449b8b867c6ca4a862bd9e5dbc8931227b26c92a72ab24a9ca3ebd11f969f6cfb189b1febd23eab1fe405224dc5cb6314219fe4acfb579368f9869b03)
(k 7 12 0x7f99e73c0c8bbac559cf0905da7e2e34ca397aaf7390313f49bad9f1b0fb578af236f17388fbad562bd9ead14e5355e29c7f9ceaf5e84698aa687b4ec0c23262c5d274dd26eb0bd24d3a62a031b67b0440dfe34d03559093c5ce1378bbac11a618cc0d9ecb05d91926d3b1778855bbc93b9e12f3))))
(br 91
(k 6 9 0x26ea209341d44559e6c5848c58196c40d0640d1b499035e82ee3f0940d5679d8c698f315679b161337)
(k 7 12 0x6395ee733c4f99e40d5633d062ad6180c1c41d5624ed312655c0c5987555c25cf2508f8198e1ce839f6af3acc74f881c1c939fe23e06e75591f3fd032074316657a070716657c6d9ead093a4d5e2cc31526af738ff41c23e06e75594341ceb062a4d5f1b67b041768d4f849d270967855967097398ef3)))))))
(br 134
(br 123
(br 91
(br 166
(k 7 12 0x25c8327ca5ab447d27a599615a20d2f2b7f81e67fa58e752d0a9f1e6658a2cacf373a5e267d26632e3e1264fd2c65a5c44bc42f4debb898812b54b25c41aedfe47c49b9e4e91226938691f48522e1be267fa359632d138f8ad3cc89bc48f89f3ce2697a152773a6c31933aa8691bc555064090a268fa63489295695b0d74b1023ec6d3e10a4098c4b90610a4098cbda5a4c2449f319f656af)
(br 45
(k 7 10 0x25285286a59175da6c95879cacbba78bb4cc949e74b22e4b5e72b2f92945cf34dc242f496c5c73c054a4a497aec18e5e73c05362f4a5ca5232708395a0252ca5cae525eabc949174189b32e021ce8552c92a5e5622e8326d76ff)
(k 7 12 0x2b49f1964690a9b136529220b2a526d0a6310a8fa5a73889d1d531363fd1b4b65ca432e561f4cb47c2375f52e6a8589bcc4289b2ee4ebd04897689097a0d015288357936853184da445da257a4b4cb0e79ac4de626c3fd2748848a027b1ac5152d42a0d4a50441cb5371714a579768088f26d22bd13589bcf1e45)))
(br 82
(br 121
(k 5 8 0x96c5c65cac65c946394e49496a9ca33f92532c42a9d1a4dcec92a520fe5454542b9e6b13)
(br 96
(k 5 8 0xa72bcd315e538a732d2e910539a64eced2632e2e8309aabd2701)
(br 116
(k 6 9 0x25c31abc9389249c97b49d42bd3b24f2f49927197518b8af10acb7fa0c12f1792865c5c15f47428cb4bca6a249cd325e7f98c93cee8a912964b83ad1494a5659d450a9f)
(k 7 12 0x1ceb18da3c789017389f49da6a30d395906cb1a622f2734c52ce7638635792b69a7449cca24e4f3a893cbcff39cc2b347893c04831a69f5189b34c7fd8d972509db4d06808c734d6313e3aace4a13f450bd979019d9ce8b91439d4e5b10197a2e1fc6918c5f4face3614f3b28e9da4c9d8fe9f838738afd15518b9fe8d1060afcbe8a96986029b08f488a723e56d325e5162e20d2b5155d7fc659685))))
(br 79
(k 7 13 0x12c7997c698d34194e92cec469a61cf3534cfb131ce494a756853cec53b9e3623f2511af3848690e757d3542c6c3090a5dba4f389a6c16263136599d53b2f6364bd134edd21d53b5689d9fcc551abc4b90a2773526c8bb4e4a2355a2a247c85af8fa48859d44d28d25a8ba6d19276d374bac4eda63154352d5a2ec57a5c4b907192564d95ee706357d2dd2ff)
(br 94
(k 7 11 0x26e8e8f59946e720248a4c4d8a320279a6cfe53c4ceb23646d3623ca303e98c75479474793896901a5c9c4064f2f11e8c8a5a15374749abc2be4e698a7136bb7492b12f4dd2cd3608a717610ae7a3a6d96ff)
(br 88
(k 6 9 0x29dfe49ba4234d35388d1ff1947b2c6588f20279a4d8e7d1fe1771739d462edd2798a39e6610eabb65a6c21420cfae9318215074d8c84dba44db2dfe3a5011d5ceaf)
(k 7 11 0xe90cb28e26ad12e17d664c54e910a3ba4a3b2c46cd297ab4f32f824f4725c94cb4051e20279c94e92b4de9b0a77482facd5a10a9b1455450aa765bfc6595a196ff44cfa1967f05f3fd66538ff65a34d3488749134c5961fde661080d151e49cfe8512f569e6f14d87498c25f27568ad8d9d55e93))))))
(br 117
(br 103
(k 6 10 0x8da5c25d8a85ce446926c111acb1423ed0a29d96b11192354e196978f89747d1323e78b168e29b1910620e730b1e2c58b8495068095a8d27292954928c59c8692f506f14664ea3)
(br 127
(k 6 12 0x27c1dd56c132c5153f4e62e5791953ac426d7645c77558ab4b811b579aa325f494834f83ba56834944ad0719578b12bd964a51715b2327e93c654ee9)
(k 7 11 0x628ab2f4e913e55a8e1613f0b0c64993f47899971f18257c8d34d961bd461a4ab28e42cd39ca95d214542a4696c6c9694ae92324d9a6cb58869ac48c925859251073969a8c464d39f8d39c8545664ea34d34665ae94fc5c45d8245d962b5132468f896a3434b4c96c662ee94f89f4053927245d06808d34fa148fa4e2368e177272364620c9f11a4113e499f62ee91a68f88d918d31768d8bb2d62c7)))
(br 132
(br 137
(k 7 11 0x24c60aac5593f1f182798d36593f1718224d96234f179b1c2ae55914af9564e54757d364e2a2999a74d8b848d363eb733c4a59609131abccf28c10b1b52c91a6ade8e2bccf19e578d34fa8c67b2c57a9e8fade7208b394d42bd234d0c72be72234a32be9693ca44e64e9aa9a7524e9aa755a4a4a78678ff1bafcd5e6e7)
(br 88
(br 146
(k 6 10 0x8d49cb713ed324e34cb7838c727cb78f8b734dfe6787527cf3739cc23e4e6296e69abc8f9fe1d49f3cdce9b)
(k 7 11 0xcf0d373abc6395e4f97707136f32367991715e73c6d27a68b74b48dabc4791b5bb9e720cf579cf1b0bb69c1c6798e73bceb65f03ac1d5e41c2de0f1b45c8396f27a69073cc2ad5e67a8c46d5e49d173fcb6b79c8ff33c83abc5792ba2add0a8316e156d38393b48c16e732153ee78d84dcb48db9de6a70732bcbb5b8af1769cbfda647c9c977170759cb9d36cb))
(k 7 12 0x196ff41c7f8ad2360e9f24a428ab569e62ad96e70cb15679b14b6b7024b2b93abd5602764b3b4686962c1c629a7174f8af1371725a25a83af88357c9d1f5b879a245291a9d29c94b2dce234b72762de2e8f89f39e367320e6296eaf0fa958af4ed0649429e524ece65a73c9d9ea3)))
(br 120
(k 7 11 0x31c9b16e63a9441d478ca4e5e56e8593520ec52dd27928cf2dd96af0bd7396e2769f20d4a4ac73c6c95d148f86f24e0e73cec5b86925642d2b41a059e4ac206568355834a9c51cd2835ec9d5ea317627546304a353885ce4126c15e8a355c9d5e3cca8a1642de69f6384d98aaf18ef31566388124e7557ab44db2c7991a29536a3738bb3cc4895e451221133923665d1d5f4d12747c40912af9cc2d6f13)
(br 105
(br 147
(k 7 12 0x2aca517aff091609622c4e952a9c07597ce54ac7226479464ec31a530b7487fa84a525680a4c49ba449a8d6212f49c6c24cf28f126a35e83ac95010679c92580a8d56af12b5792b4950147901518b112257a4c488eaa574b9c74a5e2465220d62112af1f491a684b512af22e5ea9474a46162845391e45cbd41a94899d2910b1af9565e8499023a52351224b1a6abe561d2915d8ff2442af0b51abe02b7)
(k 7 10 0x4953f1741ce7518e731cb71ce5ba7d62a512573a0eaf037927397388b9cf2b0a38b8cb39e5f3916228d3e6393927dcf3b52858cec4e5624f8bd5bcbd070e939a725e54d428a3988e928e76e75784e65eb715e4f8af29a9f428af9cb9e271b))
(br 99
(k 7 12 0x315015b99eaf12d9387565a9451c9327c93add3627cb720253b3d5e7912224a914995e4fba421485ce6764064e083309967491942d0a20d019398cc507749cc667add5eb10f34f96e1f4976789f28eb713f3b07f9dbce9651d4125e244afa39634d10a5693f3b33c97bcdcf13)
(k 6 8 0x15142e2ea7091a954e4bc62a02a35b99f271d23a4c624628e03275e8516032f28d6e24d9eaf15e28e8fd2d6e2bc7325d9f13)))))))
(br 150
(br 132
(br 88
(br 121
(k 6 10 0x17c639ee8f33c494d626e51ce4853e90732c83aed2b39adc6789b9cd8f0b22e25dee9b16e1f4fb2f89cdb4a70735bcac1954a39c951e1f59f27)
(k 7 12 0x1568596e8b99ecb49447d174d9a645d1f5b8c70a7399d6cf19e8fabe1615e67a8c91c1c95a16b793ce4989568b893abc7d6782be16cf0ab33e4e85a3e4a3dcc7216cf6588bb4e0e41c3993952c5c42ce657b3c4c5258594f2bdf649657275ba0c494d351a0e2141f6af4a9744dd0b9c9f56e9f1968391f49c254ba92a6d6ebb))
(br 123
(k 7 9 0x12946ab49391af3147839230b64ecee4a25c8514f2779a942cc77a764a1773b8395f4ec9b79a7c1971f9481072795bcc8a45c26bcc65a0f292d88945c26d5a25cafc0d2226d771f286a58174ad378c6915dc9e9ab7)
(br 81
(br 78
(k 6 10 0xaf85b3c15eab33ce7a5976ef13e738ef39c85abd5642c39bbd9f1f136859392eddf1703cd4aef2bd561068120e92abc4dd259d8569e681859cd9f27)
(k 7 10 0x22e830835b93e9513e790f3528e71ce57c9cef5589524a835b9b48589323e9f2de9a7d0ef4956e0fb394959e22eb707d9cb3cce0ab938ef8badc42d024ad275b87346b3d065d893b9c4de2e9592b4967eb70ab93a4aef06993b3de68911715a79c9e6e1e65b99f27838cf2dc2556e256729f16ebb13633e1693834a545f46ab63f29))
(k 7 13 0xef1de57c1c15e9d83a7c55a0e569962cde6e7196166f393b3c3ccab928732bd371259395f0b44adc2bcf34984b95ecb1ce77bccad55857ab445cfe77c1c5dbcd3e47c94929509f62ecab8fd8c6992e1a494975774f099a974f2528bd8d2e20e067d1e61e72b4183ce56859f6830babb2ad232722e939f60f6ad2463e24b3f12e56c7e063bd1f5da6c9391f4ac9a44893bed0705d4893e1755b1f94abd6e95))))
(br 117
(br 139
(br 79
(k 6 8 0x4a4b10959c89d92a3c7790a8d90b1845da764a2ccef15647d2b0b9ca8c4284d91f85a552f9cab4216be2bf632cd36276321a44a9633ece459a15a6e9)
(k 7 11 0x47b1c65bdc4186f20ddea309365976519313a44d97c51996749313a5366f0aaa626f51bbd4ebd0972b5d212a8f2725684e9dd76a377aac32c8f53847a9c63ce4ce08f8d87374a9c9399612e5f1f5d2c7418cb5dac44951e24d8212eef6584bab31f568ad09d56aac488ef9c95a9397853b2d620ef42e72670efa69193bd5560a5e08985d564a3bc98a6f0b9ca0c47ea24eab546cf))
(br 133
(k 7 11 0x15d82272ab338aba8d3e56abc5194a28e49a8d7a538ad0610a530c95393ba8d56ef182479de0d6c14a60249442cbd3e2024fa1562c714e4f8c749c4ac951e31ca71425392b3912b016092526e2daacd5d2733ce49f0aa49cfb015181ce3f5915f3729c1ee5ec714e202815193555c9d5acf)
(k 7 11 0x12f2ac304cb4895a2b64ecf1276393b15f237b923778ef06090aa563c9e5e10af71ee9da5eef4f8b124f2f67c6c31cef0a53bcaf252c780cbd261ef2f4f874c7cef5589749d2528c80b2c979229588d80b059f19)))
(br 147
(br 123
(br 91
(k 7 11 0x50c57c6ca185d8da5f0317679c1c8b8838d85ea3c9720d76236832026b52851e568095b1b5785d98d0145d36450ad4d9294885eaec5d94af383879c6c52cae2e50c8f102af0b2174bd47a447d0d65052f8da96025b08920c855d95a46c23d7656d6e2e2568320ead57847aec23cc71b47c5d88fa492b2ed07170bb79c1d234d)
(k 6 11 0x15b071255d96223ca352c5c7482155e2bdd3470858d9d3179592f14a2954642c6c91a77078095a931228b84dc5d5a80b9c1fcbb5e85ec6c5651e8cc5d3610a929fc42a0e8b8858da9d4af3))
(br 129
(br 91
(k 7 13 0x9ca8cb14fce94bc1f43ea3d6297c044965e74ab417c469bd4647d2a5b562225d245c633caec589d29291925251962a3a5f1b25f0b418bd085ce562979f6024bce956abc25244a0c309124bcb3015189c823e375f4bcc70120e92894c2e7242d2597a0d62a510bb2a822931b28307afaa60d394acabc9bc4bc669a2334d0c65e99f1b4943069a92c7eb223cfb50c85c965e177291497dc5dd291)
(k 7 12 0x28c8f236106e9a3a5e12b404dea323e16af0bb538406368591b106e9a3a5e9357af42b47498e912524de9a5e962af8db9c97962ac8274de91405820df2f5684954d9589d42e02af51aac4bd824944ae168316701518a34bd5a2032f25ec12b57211f590479ad8e46d0b42cbd22cf10a928a72bd0618ec108598d8e5d8089298e42d4e8f5888593940556af39d46a5))
(br 105
(k 7 12 0x1190b39f6af5ea544055eb116297858a9c97abe17070a52ae0e20eab156af4aa3c2f506136ef29c739ad224ab042adde405ce20273c6d070fa20d4a5e90155c2d5ea31262bd62e908f1bd2a7489106345cba5190742c85c5d628352828cb18dc0491c1c808bd418fb1bd2a2556297c2d5eb7)
(k 7 11 0xa71190c701216a352848ca41666f18e5f015eabc4b90729c975c90157b3c1ad01528e64b8bd0ee31a452b0bd97c055e4acf340546b70af6796e02ea6d6e0dac12141b4852c9225d52c065e748b712547bcc2dc8580abd62c7))))
(br 92
(k 7 10 0x2949f0c75285d67a14bb0af25d9e9528c5398e1771741d562030725e95c5dced318e41d5615b170ad9795f1b7388d42c4991a8ca169567c0c1752b2b62e2024bb2c25d965386f4dab51a20c46e770128ccb528af4ec9dab53ef7)
(br 87
(br 129
(k 7 10 0x25e73a4d1f12f0853a522e78db4c4de361ee74a44ad8f8254794895f26f474bd0610b474dd2f80c6e8ab7131a6907106e95e85ec1e765590717b474dc30a563dd234d0832469b315b9073044c69acb29ab767c649b9254de5e0a767a8c41ac6630b)
(k 7 11 0x73af4cf10a18529a5adc6796f010839ce914057a5299f3b10114e80cbcb13a50ac72767d85197a5896f018d86591f2f85858af4ab097a15012456e4a442af52655d160ed316e978b710b3b8d877a769310a9893509342bbe769f08dd1e9a98ade0ef7))
(k 7 11 0x3a428ce98bb4c559d25898e7382c4e98bcfc749631f5bc0c5356e2c48d8852ee9a9f24a8d93356c9988540cbbada369ab78bbdc2328510a9cac58e16e2dd064fc5c8389f8ba8c4e4b18593913eb11254e53ea38bceda6106a320e47880b9c48906a724ac7978e751cee0610309f59a163611a41d3c4e93e9b92c5c5450a8184fa463f9de851df258391b32d258bcedeea5))))))
(br 146
(br 94
(br 117
(k 6 10 0xe927e2e7f9233fd177ba6c28ee98b9fe28d9f2727252d3e27337273473fd5e52cff67c2c061aa966a38b9137b95ed31ee2acaf12aa760898a6d962969d40546ef)
(br 123
(br 87
(k 6 9 0x9b2ccc123293a3c7f8a2a4e327796f2b1465b8a2a6cb342a7c5989b24d824796e9109b609465b83696d1e0c649c9d6701)
(k 7 13 0x27c1ac37a8c8f468ea2663ccbb8fc4c2dc8f2ce02798615dc9eb2348bb286f328e2dc8f5dbfc2153e21461798b75dc4e8a9b1fe1473fd1ebb0fe18d1eb32de4e91206a594b40cffb48891122dcc36f2274b0b748c0e8a10a44cc29f0c2f3ae88f20279a9c4d91e44adc24cf33f82b89631a249147ace4ea5))
(br 129
(k 7 10 0x33c9791f89adc2ee62405ce1473f25e74c9c8fc4d6e9b020e72e95389b34dce112e9106a344d6ea504c4ea5db2c2175541976e953893a2ee92c4d339d1e11e4a936911d2554f269a0cbb5bbfc8ca6e42cc1106e925680a8c42d2f80a3e4e0d65555667c64d38392b4049b11ed37384793691097cc4e949ab2834056eaf)
(k 6 8 0xb724422e93a9dd2a5202af16f13073ced4a12698c1d5e898ff18251b9c51abc42d123fe86b71fe294ff838a5a44a585a3e4ed3))))
(br 78
(br 82
(k 7 15 0x44cb123e9dbdc276c726ca77b8750d6ab8fb048588b9add6788a09cf018192315f4711934dfe24caf919ce1a69340caf39f0675109a3a562be033b1ce206c73690678c5dee14b39e8e4fa02c758a3c579073dd3e405ce39c75a7278a7e2e39d56a308bb9da62771345dee29c7fa3e8ba7caf758af1cf2b24e539fe34e2e1fc9b34dcf3981ba41fdee23d8e3de3e226f122e89bdca1c25cef3)
(br 115
(k 7 11 0x2ae4e9c9013cc74ac481aacaa46d39404f3a2a6c74a0e2075908f588eb458dabc46cf711b40d1a69ba6262cc59b3c1d517748cf568f179a4c44d5aab93a4446d033d93e50c9b0f32e8f33ac9cd34990344c31cb360bdd1ab91625182cd1a67a44166f760857bdd1e75a382cce6a311b52ce68f4f89333c899ee752055a1cc9b18e7bd0c7bacde709)
(br 103
(k 6 9 0x5cbc4315262acc18f9620b29351c241034b569722551348c0c24e62a4e96478c547c8f4a89893784a4d46eb0c58992a2567f174b123e9887f84a0546af)
(k 7 11 0x79881a3dfe69a6c10b31a0dd242481bfc84a4d1eaf1ee849d63fcb911e51c243c62e2ecd37b917205460c35d5149174bacee4243ad669118eb94982aa13692e43dcbae9084a069a3de76a357a7c8184bc24d31ff034d877a8c2edfee97584187f224a24e51f40a8d5eab))))
(br 86
(br 123
(k 7 11 0x2bc8ba0659a6c8ba267f84dae4ff44c26c5b22ceb0953881a6d8e26c23d37093fd668d15e39cb9113a5da4a5c2457972f1a6898abcb93fc578754d8af1ec9b8f98b099b8eb11a4d86962c25669f129469022055e11b29488f322684ca69611793a6caf04b2aaa1a3e4da3653092d84291349d0934a6c34902af11317650e0647c4ba5c2452cd36994a469ab7)
(br 137
(k 7 9 0xf11565bc9c75b3c26cb7788e733e132917241c53c9d5616dce4259e7519e33d562de062ac79a2e55adde22dc6396f1b40d0994893a5c63a7c2ad3e49d263bc75c9c6b4bb3c24c9f5c855c24c74db9ceb1f0976789b73857936e781840abde22ac468f224cd2b70d2cf84849c33d2d264bb3dd6c5)
(k 7 11 0x202eb4242dd3657972788af2e6062169f216cf758e723f29316134b081b3d5e157033c572093a6f0b8086962b3dd641c42e96cf15e4db9c55824e966967b1612a32168b893abcb924f17788b93fc4d95e931ce53aac5c9d624d5ecf24e0f2c57fade072f)))
(br 70
(br 132
(br 166
(k 6 10 0x176a316e42d0347c79936e717639de68951d2c6795f5b8a373a3f1311e9489126d6e16e9109b94a7c539224dbcdcef710623c47b9de65d8bb13f49c7373bcd36b1)
(k 7 11 0x11f39c758ff49a068f89f3cdcef712633e0673a3ea311f898e72dc2cc9b73bcdee47ce751a241e64dadc40d0627ce6cf5184b93e7326e263cdeec508524d034189342ce77988fa6d76b12523bcff5589f678ab10b5594394adccf8188da7ea5a8652d1ef3051d54f323cdc3cdee51acdcf6d))
(br 117
(k 6 9 0x598cb3a54e910e953a0c7bc042024aa3c81ba5fe23ca377aac7fa3e45d6685a7c32d2a32e26165372164299642e068327c85c0546cf)
(br 120
(k 7 10 0x5289b2ed278b89b296072f2067388952a8c16e58e63174d9724a53b3cc1064fcc51fb19315152759c5d4af709fa39172ac5d92948adc26d0a28cb749a7ec613e294948ee915bd8e3e2ec7393f5bbcd8b13)
(br 129
(k 7 11 0x304e91d2b716e558e953c4c53956405ce4bc94a4447e5211e9896e2ebb05942d4147c056e9b182166c17384bb2cc167ae424dee8b87b91f89ca5222dce7958e724e9dbdc588e7518b723cb37bd1602a50b4addd222eb77b84a56ef73a47b894d75d363489691543d91e979583151fb183dbdcd3a6add76ff)
(br 123
(k 7 11 0x2dc286adb2ce71265b9cf278ba6c09faea4e764ede6808b1967451cf278ba9432e027993e2cca2c05ceb90854f8659268fca56e2149347e2e32d1f798e718a8fbccb639c42a7c47d6ebb069b4a8af32e4b4a469b1316625ca6c9c65aeed24ece72867390a29c8f5db2e8a0cb5dc4c404bb65c66baff)
(k 6 9 0x10718f1718e47c2cff2162ed0b8badc8bb9c1cf274d93b49cc118eb122ee95297208563a7c49bcc62a3eb711f48b3c4acf3a6b9e271b))))))
(br 166
(br 46
(k 7 12 0x162751d657a0426dee75869a7cb75dcc446cd33dcf34993eb923633dd62dccf81a448384f96e9b20eaf9782be0e9da7c988835792748addee18a9f13648ade26f128e28de6102a36783fa0634ca451a042ee52952961365dbdd4b94a456e15739d1fafc4c26dce9b8b726de25dbdc479e65b8f709523e36899e6e716f1f94d2d3e11e632dcd308f418832553eaf2064aa6d6309)
(k 7 12 0x1a50911b3dd3644cf757a12753cc0c162a4c97898eb4a8eb20546cf10240ceb4252a2bceb3fe5e3c4bb3ce26ab0e9256065a5ee2262ee068d87fd5442aecf37b9a53624c3dd1b40e8b2b578f384adc779ce0cb39c9331627454c5ee8186705bc9d06935788316e4dbce12b1))
(k 7 12 0xb119eeb0eb16216f3133cba93418ab10397a267ba4cea3dca323e02af0ea226f779929144f35b879cbc79c4d5646c898659d68a2ee62f71fe5bc0d629b12e55ae4899371d70ba390324ed31fe9da8ef71fe29caf85bad063c44989389bdde6a5))))))
(br 132
(k 7 10 0x28b3de6c10a32de722ac89b3d82af19e838cf5b9e6136f342849bcc3bd566960a342ac89946cf9c9e624e89b3d829d0af2ad9e5b8692ac9391b83839c6c46d573ec9e6ecf5193b3ccb77b90731cb71de83aac2bca1b68578be3fc6cf39bb3e26ad)
(br 117
(k 6 9 0x18e57c4c0fb392b55e63c2cff1de4e55eab057c4d1b4ad3951857c2c1f55f136085195f0b0674995e4bc4d5acf)
(br 137
(k 7 13 0xa385abcab13655b9c10ac74f96e678c7738b727c95b3c9d13e5b8c167ab55e13b47d8e9f23eb712b5792b3bd2e1e69363b3c4b84a55a3a92b67a4d5e5b87519ead3ccb4a729f63842a729f69b9cfb1b0c726caf7393b10ae715f070854d95e0c2a2ad2e74ecfae94f89b11bb19f4ad0ad27c3e9ec9b73d356e0fa9f0bb4f94647ce74dadde6f7)
(k 7 12 0xb1a7d2b2ecad5b99f1b0535e2b733e1727028d4b4fbc44ed3ef7838ab0b749e5e15641c9d46f18589ca57591a5274c439d624ad6e4ad9e1d33114674ced3e7d13e9d13b4f8f75b99ead8dabc057d35d29f11fa6addeeff)))))))))
(br 98
(br 120
(br 134
(br 137
(br 91
(k 7 12 0x9b294338fea127226d1b2ad5a4fa5c5e897d3542bb10e1ad4a4bca7a5f4d23e73ce536c71ae1ae854f88510ea12f65e2849ca149cc248d93e6b9a4a58fa8c25ea538902448bd42827e7213e8325d5a71204569e426d7a85ac88da1463296872acce10e5ea144bab526af)
(k 7 13 0x49ce749abc30dee0fec37388b1027f27cab09cc7ce755a5cbb6b893b0c3aa36a50ce8d9272771b738a5979fc4f8815283aa5c165ce5b49d5c499aeeb5789b071579421450a9f142a563ab46b8d24989d9755e2bc2731f4bd26d75584fbdc24d0a56abd7a2bc6395ead034cedee8ba7c2771f9ca5ed752a8c638835791f18e1c63e932bdae55b0427dee1fcab7389f2ac2ad2647d4aa36b8429769f2958ef3))
(br 146
(br 123
(k 6 8 0x13b849ae1bd5e9f0ad57b0c8f9ce21c6357adc4bd2b439e631c9715aaf13e43a8e762b463bce8612e63b9e2ea5)
(k 7 10 0x1e6b71ce34ceb6b95eab0ad3cdce2dc49aaca527c2dabe0e27c4795aab0bb84adc2bd5a4f8c73adaea58fa1c2dccf2e849ced1f468850d79da34d22764ed5f0710e4ed3e21d6e295571fa5a8c34c5ba8c569e6c7528e7047a4d56d3156bb09352b1c0d2a59da3ea36b8cf2945599c34a6252a4d5f2f))
(br 65
(k 7 10 0x30493adc6bbcc558d75b893add9e24eb716f1b579e42be4e31caf5b98279a1c1565babccf938529ae9f1366bb3e2ea3073ab58646c60946f345d4a2364c5398ba848db9d6e4ac9dc6d5ef715a2b45ea8e6234ca35285d8a551cece76b834a4ca50b77b9fc3054b451eec70ba2dd7a17a67ab25d214d252a8d5f2f)
(br 56
(br 182
(k 6 9 0x1076baac20ed73ce4695a4e870c34e92b4f84fc6d2b5791b49c4f95f2b52bdc3ac22e9f52cee3633caf0699d95ed7958af1565b88d67b5e4ea3)
(br 173
(k 7 8 0x18e57a942adae24d5e7903fb0d3a236c335d3e30cb727d5e2cc799ae8f0fe639a69f12b2dabd4af719e7592b28e56c9d5e4bd2b19e55c9c16d9e4bd2749cedae2b445e769f1e68b92745d2f9db5d4aa3)
(k 7 12 0x2347595e51d0448e0e97a362f45b97aad93893a367f618a32b5d61865b9572709d957074bc7daf591d61073cd2f46aac46a8dae25691af43aa255f4516e27c51b3e7633cb72ae3e256c32568da4646d079da7c95a36cf2ad5f090f3304d33f8b741d2e23f3928b0757873a76c710e49956af9787b234e734c4795e5b10e8ba5dee4ec5e92657ab4f325e93a2e2345b2ac978fb5d46a5)))
(k 7 11 0x39cb716eaf1ae1dd5e2ecf318ed74dcbc508b3528b7578b70b33fbcd36f70799ca46939073cc57adcc1a591b09f35e63170a5a4c5599f3b6bc9d4645d271ce57c6dee35c69a94af16e5e8ad558d717aaf4e8b70c7569e6e74d9e40fec34e8c335d3e15ae72f53613979a74c15292f0b71b57bdc998cf8d8799af318b89da94af22ed79786785b5b956d7156ad93a8eb65f)))))
(br 146
(br 86
(br 82
(k 6 10 0xab089a4d5e559d439d167b87390ec71ceab6095e810fe21d8e35c8498224e7ea7aac6bbdd2e21c9312f43bad5e157031ae932bd4671)
(k 7 10 0x28c5bc0c4d986e710e20e6f4990230cf2af1ae579560feaf6182bd2e711ae578c74d9134b9e56e55057b1ceb97927235ee13ec7126af24e9d89828ce76baac57b0c22ec74d843c4d2e2ec4db1d1ab73ccc46b9461d55e0b63f9d6af619235584b9c44d8c7469e56e24ed7276579d62be968708d0973ace42addf3d2c8b70972ae92d70ba3aabce3130ef55a8d2709))
(br 78
(k 7 10 0x1ae57a7c57b0c9c9ae21ceb609e6ab055b5e0e978c37b879aae261846b91b57a7c579aeab51cc413b28a8d5e0f73f9d6af618428b627c6f5787149a8d9e15e438af24e27070455788fa4daea355c247588f186f78b93e0c2c11437ba2655a2e716b8d7226e7166f77981ddae45d3e61156799c546a5)
(br 70
(k 7 11 0x1cd26d70a389a12bb1e6147094facc27cbb848f3098a8b1781a3ebb4d881aecab90913f4b8f95f33e06a36badc84936759132760ee33ade3ebb20ed313ea36baac518c722e49a8d3e24c73b1de628c24e0e21ceb24e268bb05aea5)
(k 7 10 0x30c5da6c2dd36a3206838a38984fc1d1398abc17689a68849366badd4623cb728c955590718e35da72f1e631cd7758639aec149c4c4592e3ce86f709323e872adae24de6a3529b41745bc0c4f95628c28cd26724d6f1315605b5788f96d765d5bc252b3d))))
(br 138
(br 86
(k 7 11 0x5593f232dc97a0420443a5e518e789a4cfb4d07d5793e3bcd73dce72ec7babd86212a122684b1c3cabd6e5d15e12628ceb97abcfabd0970b6af31c5bc6e264ed437b88d893a19c54610e39cfe39d16c70e2639d6af0af13e9338a8e5ea5)
(br 96
(k 6 10 0x5d15ea519e559452accf578a31133deae51abd4b2b16ebb29a55d2f07d45cbaa36785d5b82269321e7673d5c51cbc51a754ad7)
(k 7 11 0x1741f435a755e9f07d5791f112936baac33caf2e9ee44d3ebd0610e29d5789da269f5ea94518e757875b3c89b0c24cbd7398667abe5613aa52bc2be7624e26bd1094ed5e13b3b276bd52a8d3e30d771b21228ca6abc5155ebd4f8254baaf113a6a8489af57605d53542bb29a49d1347d172ea8daeb7)))
(br 154
(br 131
(k 7 11 0x35c4dcef98942af09f598951aed33046ba8d560f76ba5cc728c31de66bb054a1244a8ab33ce4429469f0e2157234ab5d5e7d0a37997628c7b91f518a360bcd4a17c639c42dd7628582950958fa8dae8d0cf2ad5e618c31fca34f855c9c51a94c3798af1eec35d85793e61bdc2ae468fa548fa8dae9d)
(k 7 12 0x9f6ba8c6bbcc6badc2dcf36b84f96ef37b84ece4518176eaa330451a167a049b0546cf4ebce4e2dcef15e4acef0fe3cd833751b3e37090cf2dd82698b71864293d5b87d60d5d5e14760abdd6157272125348d93adc8f9099b92b3ce4ecf23611a3ed5d1b848ab75bbd461d45ba7c4bd2752bcd8f0b))
(br 132
(k 7 11 0x93aac2eb3c31e168f8f735c94a4eaf6189335d56156efa1ab449dde0a12eabc1ec8720cba127274e8d746a8d9ec10af1dea311ac708524eaf1394842cbb390a3a3b5c6395ead9388d095146a12e8ef0a36ba56867b05d5092a4f8ab6b885a1cab56d5e3eb7137638b7146d731e2635cc70419754246966cf10a5091a638952348551ade4ef3)
(br 137
(k 7 12 0xbd1ae9f097b5d563bcf75ece439cc7388c72bd0231c3f98eab946af3e8c73dce7156d713e5e9571f9887389f63851aac9f6bcc65ead05d2b55e39d56c111f5d8a16b8d727d274a4579de35d5b31a682b536c713ea3042a7d7a56abc579422bd7abb9786398222a4c2ec42abd02ad2625d0875d8a2a155ebd9cadc4f845aadce2ac24d56a36b88faec8fa8d6e0e756a7d8ef3)
(k 7 10 0x4bcab1d66bb3c989aeb71ae4f85eabc28cba4690ad75b8ababc67bac2144d9468d5156ed7608c318e5192f41b5de71909cc9c93b3d4624ead6398616f5716e2dd5ac70ef98841cc4ad93a8d5e3bc9cb3c67b0463ab5d70b)))))))
(br 96
(br 115
(br 138
(br 107
(k 5 7 0x24c43a940fb57515261062d9f54aaf02d8fe5d4a94a1fd42b7)
(k 7 12 0x3eaacaf1353e8975b849974254ab339f55e52cac778fe639560c7509265d0c74980b6b7a6944814a9f55e2749d96e5583d1452cc655e7d52a0c0c71e87d41a945b93357a56aa2ccab19eaf3c8b72bc21d565b88757ccc0d6ab528955793a7f14a8990ec750c745589a9338eaacc7438126479a4feab7f83fa4d5e0e2970ff49c8e44e727f10eaf1161166543b1d4aad))
(br 123
(k 5 7 0x1ec834acc72cc07f79a96267fadc46d2b1454ad35064ac3a95a6b2369da0d4aaf)
(k 7 12 0x13d23299c748eb1c4c9feb303ec4e724ce3aab0976796e2271d07f79adc8e88b1e69389b1d4a07552d7412a835b81465713255274d0938985293949c4e4aad075528b750c755f1b13b8c874c655e2dc55b3c6395a2ae7295abe2624ca52228cabc89addae2acb72b436889a4d5aaf047aacb72be563a5139c8c756a945296e126529b55ed79282dd4a7b226ff12f23d4a23c9357b1e3b03)))
(br 85
(br 117
(k 6 10 0x8eba44691f284c22748d2864e23b27569768723a4351d50843c75feaf22e44d0d21aa19c8748ab1749c9a9267fcde3a49517109278939ccdc9a8a39bc9d5acf08fa4b0949d5a44d7621c9928672ef)
(br 129
(k 5 7 0x1272731333c95895cdcdaaf15e7fc542dd3615a972dd4a1266d57c94898a52bd471d)
(br 132
(k 7 13 0x2855e69c9c5787fc76662ec2349d5d92e57cce461de8d698af34e7a08d5bc7c9aa3a0d28d92c1c568ee4de56ff20e799a6efa5a1c5b8976795e2be4669c4c33cd233d3a22e6d1de65528ef2bd4249c8716e1e68749dde679f6474351aa3)
(k 6 11 0x111285471d0794ce3aff2725dbbc33e3a21c4b849a5c49a8cfacf142b7898a32562267f28d5aef528a11e469cbd13093a1cd210f27529134bab443aedfe23a269a48e8833ea955f15))))
(br 91
(br 125
(k 7 10 0x8889b508a157c74578ba9c88bb3dae31c978af35ed6498f6a38ec0c2864e26e2bd06a124e4763e8d5181fde6a12520fef393a3f3d4ac2449d5e7f9090a3a6c9d0649c93c7c93abcff5d89907a9513657932790af9ca7a2bd2a51a863a284174fe5153355c4ccbb4d57a542842ea56be8ba8daf15)
(br 140
(k 7 12 0x4f426e26206bb7fa3415ef74a90d5090d4c84fcbb3cd36136bb7fbdd1b451fe899e620713095bde8a9391349e2aaf419f41428192b57c4c8da57274192779a94509130fa52cf426d1aa381b5c638975191328ebb1d)
(k 7 10 0x1468d0732bc5d4189b1cde71b1066bc54899396ba2a45c831361b616d70ba9c88339cac8587395bce133d0a34d8f69585b1ec16cf24d15d5198e5d8a81ed469b1cc678c6af8dc748d8f37b8f36388485b88a3e9b5d91d1de3bc3ebdd5e8308d4d89557aed2e212f335cbb4548acf4426270d0b663c754323)))
(br 103
(br 125
(k 6 8 0x1af0321a8ebac7588a9e66e9b0d73fcf274a5c4bd064b91d4a88cbad0d12b154089bce52b35c9791574ab4455ae3ad1b8ea5526af)
(k 7 12 0x2727b51c74af1369a95e3cd0e1a48d09e9397435cca4ad2720c7b2ecd43d92734c75470901ecbaa38e85d2bd060f6348871ecbaa36b84397421d4628d266956c541743d8eb3984824e3713425393fe3aeb03ecacf38987b8e84989d4c91b036b88e9ae8d1ae932566b82ed763aa17582ea0675a0d1d0ba23aeb3aa855f19))
(br 82
(br 105
(k 7 10 0x97bdc22f117b91721ddea3075499ee7789d10695cf50d1f71d8b91d7fa5c40c932867a08797c45030d64787d1ae5e9312644d0ea18eb1c519390df27051d54fb158886d10ec707b21e3a97509391164b90d2168bcf4da4bd1751c9c4bd8e45d471549836c948f25c47b1e06d7)
(br 99
(k 6 9 0x1ee81b5cf310e22d5a25e93798f749daf2311f3bc1c5271391a5c3ce924762622cf712645c4c4763e8991577a1e4622679a2c13c7f89a4ca18eb4565e79a1e6ea1037c5c37bcd46fb)
(k 7 11 0x7d9fc7fa5d0323240d2f7d88ecbd42eb2228a94545646142873ce32f720624d2e45cf340d064550324cf37da8c8588ab5d2625675bdd0e127569ae3aa4c6ba5449903127156ba0df63fcac86f21cfa26b134551b49c8c7f93b236754990f194b8f73ac6b8da35dd70b15a75bfc7ba2a23a6175a1d42af)))
(k 3 5 0x88a32899aef7))))))
(br 132
(br 105
(br 85
(k 7 9 0x1feef0ef3fcf22ed1b2709346b5c13f3d7f91744dde1b5ae3fcef47c448b9176b82862e93c7457a268ba7ddea30d73e84d622d7468bb24a9c8da1e55ed786945254b10f23fd2c3be869b95fa5a8e3b07)
(k 7 12 0x11b11d5082ce7a8546c448b87d254855791746a8c4760e15e87222f74789f0daaf51a945793e0ef35e3a46a5c8e8ef35d1ac71ae6d0af27c5793ed79ea16221d44b95e63c740da7b7f8ff4989357b5e0e10b24e4e839aeaf0834762eef088984fa4f50d42a7d46b1))
(br 125
(br 99
(k 7 11 0xd25091f3cab44fbcc234a18e8a12a886c9d1f3cadc21c4de228fa7c5087120e22cf5689f295e624e8f9e4a526e41a843ce4e8fa356f3d087569e649c41abc8ec7d6e15a2769ba3f11469a4af4fa8cad95a6b894a72a1868a116e4b8f3519e481a3e2aab45090335d1a22c9da66972ac463a142a1ab493a3e81adc2848d8fc4493bce7ab1)
(br 87
(k 7 11 0x10ea111f4389b9d59e7911d26a50c9cd755a8c9b8958f833a1c2ea149b9b5421f43ea544551d8fa1c4763e9bb3cf2b704f51d5ba545894656cddae2671d05bcf6672b7f91d0a24dc9550cf63f11056c9d864a56e474b167c6c216aa1c5ae4e8679e55a2768da4679868ff12b4528e3b07)
(k 6 9 0x4751f46d5acf20e445ae41c1fd5ad76184693a4283fc752a44547074f886a8c3cab43fd06a10d79e9464451f43a342228d0fea11e63a266ff273272731f9ea556ebb)))
(br 145
(br 99
(k 6 9 0x4444fab4f32165dadc7989727d5a2729b15a46942bb5bc4c5b8f32dcad16e26c9f5dc951af71117995a3ccd74988f2dc4790645ab54221a8327c8fa4a23c9d90e7b88c7475b5c888d750ab52eb1)
(k 7 13 0xc31562adaeeb20e1ee222227b20e56b5c8f5084791d2548d2b49d43c1c2860e236222747956b5d562144392a4eaaca12353e2ac952b42147bc447b92b1f2da344aa26a15baec588a23c84ea1ac32c50a12a58b0d1e568b10da3ed54790da515b84aa746d1456b976791fe6ba2211d4ad646d21a8e9e60e8f22636887528d74752ab75590709d8ec4486a1486adc75ab542af))
(br 85
(k 6 9 0x27297044b3cd79288e95aa10d736a4ca59ca8c1e63a2227d24a4acd788893444a59c9b42964a4ad1d23aa188a729d519114e435c20d4b399e9b44a8453cc756eaf)
(k 7 10 0x13528c35d46272cf56bac9e8f34749ca1cd75188b1353ca1c43a944db3c46d2e9ea2a9f56839c2c46d13a2a069b5bb1c8daba33c95b0e7a21c445394e8da1a4d72eb3d4627c1ee83ad8d2c31063c90e1a546cf5681ce562146d9ccf43cab46790e3cc756eaf)))))
(br 138
(br 105
(br 94
(k 7 11 0xff3dd2712a7b8f23494ad70ff5d93e528e727c5dbfc4793f3314a2edfe7f1ee77bae5e9915e2269f77889a7c47abdcf1b12f5791d49dde4bc42942877f88510b2f6b87faec7fa7c5093ed77bc445792b49c75a4e2aceb43cbc5285d0551f6d73975c5c89a7dde0a543cac89a7deea3)
(k 7 11 0x11d1458d91d35d1e475d2af07ba15fe24a45e22ff5d897a367f236c711d2763663ba49d93a6b9dea357a7c7383a4fae711e3bd46af95874abd7609d88bfd3e3bce709d43c4422f39445dea3040c4dcee98e836c444e92688a8daeab03eb5d1e1ae8ec4435d5643abd4628c7390e7488751a0c1ea324f6221ee8bc4546d73687395f2b14674c7445dd251a7c156af51b5d3aa5))
(br 93
(br 85
(k 6 12 0x2f44a8a15ed142dd2a519a43fcb75e845048d394ab5c875baf4aa2f43fd0ead349393a4a18d775c8e3a791de21dfe578a128dae9d)
(k 7 11 0x9d619af111d6af09d4f96e27533450f31d0bd0837b92a89adcda264f23dcd745cbd4ea84899fe15e13ef78da758614d509b56e35c97bfc428f2b75ec647f9173fd3e26421d5e6bab493ba58614689146a10d73fcafa6a5445d8647c4ab0ca6abe4e254a32bdae29a957fa1421cbd938afd0dae7f847cffabcf4a38b9e56efb))
(br 99
(k 7 11 0x2dc569134756e226ad52a5c28d9e4f8579d64db3c2268b23e168ba955a4e52714d30a7256c4c22651c6e6f1d5ba8420d5a5b86b99e2bd4aad15eb7438ad35c57a7c938a18eadd4615e4ed06ad15e9f15eb774bec26c4e942af296721f48d80a285a6c4d6e74abd3e2dc18d6ea111e5ba949d8e89d21c8da7c5b8b74d90f2710e4d842a6cd214d28da5413ec4c50c748b8650cb2f43a955ae7)
(br 117
(k 7 10 0x1eec307490efb56b3c3ed5ad71d25987f926cf56a5c6b9392b51967a8c678a33a54a2b4c333d2e097cdcc6ad33c4dcf756b0d4210ead28c474ad09356cdd9ee97dabc748ef5182f5dea3146af9c81de57cde72a313a47d5ee98e8cf091a1dde26a7d4759e9d077a1ca35293a40cf2975684e8f2ad0ad9789d9a91f25eaf52a8daeab)
(br 123
(k 7 12 0x3fdceb30677388da5d3e6b856cfa3fb9d5ac311e27cc37483ed34a55b8ad30c9f13e56a8ab74b89f23c4dd8652ab44f95ab750814d95adca206195adcfa8316e1450a05b9469b2b14213a42d14a31b1d33b3fa7c3c845a1cbd144a69f4da0bd3c9f4fead73abc13e1a4af2948195e7d41ade32a3)
(k 7 11 0x29a8335cad2886ba8a6d31adc1b52b4e56e4e546ab0835b82869ab76bc641aead6783c9471f146d75bbec2f50a2aca51f61e556b7998516726711e273135b8a574a0c4f6225356ed717a52ab4da2f43c8734a9254ae5e8f0ba4a91d3cadc898ba2f4f2ad1454995620cab52ba4fee7))))))
(br 78
(br 117
(k 7 11 0x15b2346457a37352370d0cf7d86b8ab578ad67bec2f57656c8e5e34cfb8dc7448e2615e81aac99132fb17b238e86ba8c5d95e5e957230d7558831de57c74d75eb4c678cf519233dd322648ba8d4b1992857af47bb0c8eb3e3615667c4d1919e0eeab2bcbd7fc75d345)
(br 123
(k 7 10 0x132c31aea5186a109b21ad75e86b8a34faf54ad30bd8995e2b4af15e7f6180f62631e2f2511e4c8cb0d52b9c4c8d339c4b9a67faec8c9ceaf4f8af11b42a46bb3cc11141c657673a6586176ff1769b35c6ba847f98657b9c5193612f8888f92aedfe41daed35e88d0b220d3319038a7d7ad311e165d24c8c379b9d4b45)
(br 129
(k 7 10 0x10769a6634c57b3c1367956b9d8e3ed471d0af35d422ae4a15eab15ecf1ae63b4c0bd3c9fd5e2bca563b9e3b391fe578af6789b107698cf23a938c874c646f73abc1a69383b5d7a0bd8e9d220f1d51abd5628c7391e6b98e51a343fce739c654b45)
(k 7 11 0xe703dab59e9b0a19c8e7499191d2e74fabc79a944c95e1d247b9c4651d749460b31943abd4a10e6ba6421d760e2936bc1c3fd7642dae8f1de21c8ea4d5ea35e82f92f5794537b5c11d3c9bdae9923a4755e1174997c49abdaea35587388989dc5d46bd4fa9473886a3ae75e85e9cf2b2765ece420e51af4f31d49863c4c8eba4a34fabe36d3))))
(k 7 12 0x264739429b0e973942af15e16e67abdf61d29b16e959d25e92b8895924e4aaf73c0c15f45286462dc1f53e4dc4c2862609f3d88843a861aaf73bdc284af918106ad67c35f6eb11b579171ef1335c39e1aaf4f80ca9f899f4579116b90b45dd73d1d61d6a1578e724c9f28daf0d588a327c9b1deeb35c44507aa886a16a33cabd7ad3))))))
(br 94
(br 138
(br 105
(br 81
(br 91
(k 5 9 0x21b2f8dabc4355e80c9c4bd393e88da5e858c27d4fa031324e272874f62e4e48da7e5f1d)
(k 7 13 0x788a4aab1b9da949e8711a4954f567958499f5550ab3d4965eeb11b49a22af26e07d4994a4dc749f0a18e9d689a1e5e2952f93821d26133553c54b1d257272c65147d9c8554b252cde3a24c50a1e564fbae2eef25e3ac3e94a165729303c942eb9783e9431777a1e564ee0244c9d8779f4b397bad3ef709c9f62625f1d13e8ea024bcfb133788dcec9da27391251559bc6e769f22e9693778c754ae7))
(br 91
(br 162
(k 7 14 0x176990955d9ac8e8955d9c41f54221cd70fe835287b9fd2ac111d11ebb4c88335d4a44d426d15f8ba969784f9f6261aca5835d2df644d424ac74659f650a0c20c8f4c9424aaec3ecaa9f7f8478fa9911e49539359f695578444aaa112f25f392a9251139ca4aab35a55ae791fe25f2b5787f95e791fe5295e6b1fe57a55060d6ff0514aabd76294956b8ff35c155ae953dc6b9193ec4d3e85)
(br 153
(k 7 10 0x57a025dc9c265e2509172bcf2a5a5f1d097a1c83508979ad4a272979548b9f66b4ab5c4c942254a1308a51450a584f22ac4a94242aee5e1aeab12a50aec1e5325094a5c9ae96ff15e6b8d75c885808a6a14fb13)
(k 7 10 0x256025dc9c20cbb3c8bb2950aff10a2bd4f27291cbd2ad70a5285068e8a15d843a943ca85ae6d0d64bcf795a022e4a5434a125e7d898854a442a97371065d8554fcbdfe2551714b4f69f0b296ff07d4f94a50c4dae0f28dcdc7fa2f3d4bc50c4e3a7f)))
(br 123
(k 7 12 0xeb3fc4ad1ea50fea28857587f07fa1a641fe76cb8089d1234bc2cceed26d1163f943110712868ac16ba6c23e4ea292f6b92f758479330125e60b5dfeb310e6b88f7f84ea1c0de8f919111be5ed711effa2aec7f8d73fe2209b955fe99142155fe215af11a284e94535d0b230e2929df2f24a494ef97a65d69f)
(br 107
(k 7 10 0x12313e55bfcf21e52b4525e2167a1b64ea507f529424788b9fe9b27c4d9fe6b4284fa148f3c8514eb23d4279075d554a1ec14a1d3614592a7aeb4fa165f1106f3fe8a4bc7f3fd420fe4ac5c5092aff14299cbd3625e9d25e3fa8566c1)
(br 115
(k 7 9 0x4bc10b1b07f3eb2d3f13113b588e93f4591a6c4aa4e1be2648e8a237234781665e59e366f06ba2a360d72b4765f234cabc27cab33a0215e59cbd3210e47aad821fc23aa13f8f2ab0f20fb374ecfe9f65bfc47857906999787f23c4292747abc89a7e361fc8f6088f27d96a5)
(br 119
(k 7 10 0x9f7f81fc9f65bfd2a26cab1fe9f97cdc499563fd1b57880c8c5dbfc3caad1f2702ecbc954d8c132d56196ff2c64f4f22852aeb4fc5c2944293f2f4c92f49c97bfca5a5f450cea19233d883284ab1423ca7e5eeb888ab608246794fbac52a323054225e9f3cbfd9687)
(k 7 12 0x4ac6d1d0fb8d8790f2cb9e8cb444aa9973d4965eeb25e24e361e52f88abc4de5e1e50e4bd3e27c428f246479284ce2330127e86870ce5d91d20cbb4387587f9b9553f2f4c85165e870f2445255da032747899c9c5292a8c8f219c9544d42876083e8174959b9fc9b9e4aa9f10a5588352a320aa9f3c87f1e44de3ac150a1d96ff)))))))
(br 120
(br 91
(k 7 11 0x11f44d1b3fc747b89f8991f33e4e25e8f9ac968f2ef23f4b0d7270efa184dd545292b619bc6e3aa3051c4d454f8711e41ace23c9fd5a44c7dc9c47d0baa91fae90b56cbc58e4e89c6d2244c8fcbc4893751c6e3aaf25e48d2f47c692444a94626226ef033cce5e24495a1c7e3abb)
(br 101
(k 5 8 0x5189ba8dd6cf08cc4d46e71461bc9b9372465e9310f2375bbc7382b65e6f5c986f7)
(br 96
(k 7 12 0x73c6cf749cfe126ad49d46af0cf39c3ea4eefa59eec3246498ad2aca3056a4eae51abcfb1303f9dec3091bde3228e4e77abe560957bc8d77451ce24eaf0fe51b3d2691c745687f738e70fef761893cbd133dd4e51449d0656d5d5e1ce77a0c126af38ab546a5)
(br 141
(br 81
(k 6 11 0x11944c67bac898eb4747d1eeb919e7391d4ee2e7ba6c7384fb9e77191d6efb59bc2b49dbdd27578ad27d7249cef24ecf4891719f272869bbbe3a9313b42d5e2333b45cf73bd3e49d193bdcea5)
(k 7 11 0xef33c528a52e4eb4f84ab3d228ea7489986bb2568e93212b273bc1c527575687d11d2ab3b4c951569bc7ba4e5ca3a930834295a2b532a53f8e7264ad19e73a46952168c8a6c364f2f24e1f5cf132468c9de29aa4a4d2393bdd2226f2f3bdd6af))
(k 7 12 0x21d565d8eb49d46ef3dc5386b1d6674743dcde919d69f091a6caa24c7924e6f24f130deb935a455e3ac538eb779ee6f48d762ec49ed21ee85daca53f889a7b2742d2275abd5a44c4fbac3bdd639cef28af7b59bc67927579277b8f749ceb77a4c73a1a4652742d5e7ba95472f)))))
(br 96
(br 115
(br 91
(k 6 10 0x7f28c1ad325092aff05199c8f4c8a32364793346cd67da0d2aaf03596c359fc4aa8e0216c7f1f63ea8d06a51421ec6b4ab5c558d73fd2744c7b947390f655cbcaa77851c7441947270f631c4e3691)
(k 7 14 0x24438a948e91f46d4b2d23e6b8957f9e4659565183ea8c97a448da949ec8c8da460fb2b7bd155e3dd862bd2b14a3ec06263dc57cbc4bd5e7bc05fe14aa71224bd4aaf6bc6423cff5091b23d4a22c8314a7f12f418f2915792f3fd664bcff5592d1f434856cb4e23eaad472707f6191b538a555835a643ea8a9508f55a943fcab0d679a58a09f6269157823c6b1f5572744d46ef))
(br 85
(k 7 13 0x2ee4eef24e0ce97c9d22af14ab72962968f6195e3bc55d2f93abc47d2f2bcff25f272a9deb7489e45d8fe2ed031225dc9d6e49c48cb748c7d5e2bdde26723464267373bd4232c49d5b373bcf28cd2dfe8708ca1dfe49c16632a5578af2edde176a10aa77a456f13086a964e44ca50aa915b85bc4c22e97cb54152c9ddea3)
(br 80
(br 81
(k 5 8 0x1543b8e637c6d22b713767826e37373ed6f1d19e4987d4dd6f13)
(br 63
(k 6 10 0x16f1d0a55389b6796f2735c6796e7f90b52dae3fd27438b735d2a3fc8dade261af3b13665bfdef37046d22b7938cf2de2616f6325ebb7f9133ddaf19)
(k 7 12 0x30d132465dbfc296322ed6ed71ae5ba3635d16255762ec9b2dc95bbc8d93677cdc95a468dc65ee35c4ddaef71ae7f86bc8cff7bc647fa367badc7b976ef2dd147f99e25ed78c819d0ed710ecf4d8732edde19c77a26731ae4daed6f33196438cb1968f7b91f3fc8caeca5a267ba161bc4aa3e4ec314928697cddee9b6b87f927032164da2d9e1eec32edde3dc7daed5d296978f793a271b3bd6e91)))
(k 7 12 0x30c46d229315780c8c529225186b256b189128d2f48ecf1b93adc1ac5196e7d89b3c91828d6e7d8992393bbc33e062dc9329c9d0b73f95ea5899332465ed70af67842d5e836b96e35cb7132498ff24cb716f1b48abcf21764db5c33e363fe3235e160de9193abc2aed7819764cc49c79a7a47452369157add2a11f8e8489e48393add46fb))))
(br 93
(br 85
(k 7 9 0x15e6b9fe7924e77a448b9ae2564e15e8f77c447f89511e48c9dae23c95245dead01fe2e93baddea314221d1221c12d4796d2aaf11e5081ae46a5d152ad73c8a1a725523e3edae7fa4e89ab48e9fe89bbd22b7)
(k 7 10 0x3bcd722623d0d939aeb719635d1392885264439ae3bd6e9197bfc6ba4e445de264ff8c8d73dc4f4a72551f271ef199191923a91a329b226d704ad55ae7911b3be7205d93c6e9a35d271ef2356a456ea115e445ae7f81e50e46d221e63f1d0832153611f4311f1b4887957c9c48942244794ab5c93a662467a3cbfd6efb))
(br 117
(k 7 11 0xf73bcc313ed733c7b93719c52e7297a1cf777b2c9d26e3f94e42d2714349cdf3767895a3b1124c1229c9bd9f3777a8c6b88da6d9e57946fb04a90f23778a19e44bc3cd0d0eef12397b5d5a2bc4bd0e0f27f09cc7ec68ecb62e14a88cb64e13a47127399bbbd46ab)
(br 123
(k 7 12 0x226a313625e8dc654a0a52451f275998649c8ca4e136404d69197a648ca4e26d1949d3249d1f1b14a245365242968b26e5e8dda64ead0ad27cd60b6914dadd5e4bd1b2a21975152cec4da3247d6f13202568915bc9d46e7)
(k 6 12 0x46c555fe6ba9a8dadc5bbec08f9c9548ec7c46522ff5baac1565152b44d01358ff4dcbc9ba271ba8889c6e321af1304ceaa89308832ad22950967d88f559e44e68a554798ea8d6ee7)))))))
(br 120
(br 134
(br 82
(k 7 11 0x2bcc124e579a6b7127459192334b091acc9d5e0e29120da70714b23b274b429c8393d155e23a7120da61ced307141abca74ecbc0fec15383fc6cd3738c14bc34d2773c6d5e15a41922af34d6f1309f20cd244caf1a69f308651366115e273278393b44d1b49d2f739c53aa30799fd3a5194225eaf16e5789d539fc910e289a8cde29caf12f579865ba441c65aad07f6196ef32d89127da6f7)
(br 66
(k 7 11 0x1cea32dc39da645d4633cb729e4e9b10e1bdeec3083d14de1462dc717b9bca28712dd4679ad86f5387913d48a8b2f0e72e90749cde5ba8d06af15e45d4e4f4238de49d06a367bac1fd4604b3f8d337a8dce28c32d1b739eed34f851cc4afa4745538a3304498d3a2cbd1b5783cd374515e488af4dcf56f13)
(k 7 11 0x30c5399eeb0f72dd76284a76086796f470f7498de5bc4c4f99eeb51839cf765b4c839eebb19ec1132af2264d889a85a611a9b5d84be26bb489392655eb72ad142bc91838f71eebb798f734c7ba459626cd32bc3dd9691aa8c311949ce2af3cc5d8f769b2e8a75)))
(br 142
(br 137
(k 7 12 0xbb28c51b4c4e98225546a715a60946af19628caf1460fe3787f4f9f596d3a292306f69b2cf309dacaa31b4a83fb0430abc25f513f936a31311f546d352b9c5da362ec8dabd5a2729529546ef0bb27ea59fc99a72a3358488febb296a3156af8f87f08ba7e6b3fb4c35922af0da32a3e4e54b35a8d4a07f609a6a114b518ef45d764bd3f45da625e95579ae8ab7)
(br 139
(k 7 12 0x2dc5d91f998d34dc99a9cfe75b041debba28eb34d26177455b83f9d6c12745bb4d4b2f13a0733f936a76089f69879a73595d87f1568d8917db4c4e69e20d364e50ebb5ba5424cfe3ac3789bbad271b778ef27da65b8d3273471ac9cbbe8a19e779cc9f23f391a7470ef3993e4de726f09cbbdd6932725c8614dadd2a47c6f23c4e9a67f09bc6d3969a7c418fe24487254c2b709f979438dbbd4aa3)
(k 7 10 0x12f33c8f8af48e4e2965eb7060a3629547274bd5e15e53b040df274aa8c9794e46e4e9313265829dd6956087106f38a554747678c114557947470eaa288dabd2a255466f23697946a573843cf42ed0e2e5466525e49d2f47d46a51271972f9e9f628ccb03d9febf398fa556f03)))
(br 82
(br 81
(k 6 9 0x39cb716f1f4644e52f93879c9d6e77c2c23cef27675a7e3624475a7cad97834d3f2b4c475c7e720c2b716f2779c5c2743cebea39866215f0b466764e41be52ad3ce4f07)
(k 7 10 0x50cb72aea18ef29caf56b043093a0e2af15e4f9849da5c1c609072dda623f3911f948c31b1223fa3e27cc30757a54739de5396e29d3a2b5d62dc5ba0c7596e9f698949295ba54949c4839f68320e5ba7cad57cbc8d837abcb730c9f83893a32717991f41d5af7))
(br 74
(k 7 10 0x2b42dd46f30a3b3c679bd46558611758d95b29236d35ba445189d8d85ba8e3e28d0a1fd5ab924e8c847e7297c9e1606f8f9f7272ab3b8d86b3ed1f11e7da3e9d15a5254f48d2210a37d5676214359be8b2983abc53891bbc57c7e160cf27e3619e77a447d9ca8cad1465d99e53b062eeb)
(br 66
(k 7 13 0x33c9f0ad29d8629dd6c122e3ad3ed325e5b8b74be3224eb727675cbe164bcf78d89f1069128a7bca60eaf0ba20cf35b8871bca70dee728aef106b75c91920e9dc2c556771b578e712241b3cf31e6679074392c5790e678cf2bc974717251d1b4895a799bc4794e5799e93085cf52226de6b7938778cf3bcba3bd270b0ef27cc31775a8c30ceb2a9073ce624ad729d)
(k 5 6 0x28ca59ee28576c3182568cf12685bbd46eb065838a33062f45))))))
(br 96
(br 150
(br 117
(k 7 10 0x9b56aac55abc1bc4f4d91124f1742d4211145e5e9b2bdf648d1722f2f06f97acda6d714e2232742d2a12a9b7db3c146d310e14e6f4a8874bd4aa10de9194aab8b923156a58592521495061439a650a9622ef)
(br 105
(k 7 10 0xa30a37388728c955b8a32adde911ce1856f1d139939170ab28d0f27778778d6ab1178ea4ea3738a322e870c29510e4886b4188351c9d6ea50979ac8ba5e874e9421ac3fa1c05b47ced1743a5e9b5288baeca587f52add2ad7)
(br 129
(k 7 10 0xe7156509cea705d8381ad229512285295ceaf15e539ce5b8af11acf15ee7272b74ac742be4a29caf2dca7cbd4a2b24f56f2513d4bd5e5ba940d66f578835ba55220b347d6e910b72bcde2dd3695038aad5e0c26f738835ba9547270a75088d27435a464a1f44d89b136b799d6491428509ce875289b2dc4d88326d1d5bccc4d8bb5ba452ad7)
(k 7 9 0xe733c80adc28e4a146b74ac9c428cf2dd2a9b0a129dd210b50b3ca739d2ac31ce2854e1424d907275b841ade5e12741adce751a945b92f4992a4bd4a33d2f26e9b20240437a56472714a175234aaddf62146111942ca5ceaf))))
(br 146
(br 105
(k 7 10 0x81aac97acc5d8a54d92f1fd4622eeb10eff59bdc7f8a32add628caba1bbc21ca55189110eff59b9c738e70ab37a464e126f74d851a4f07206e7276f7528ab2752f1662029d5dbddfe8f08d2563a46c4051f2744d22264957f8948599ea3c93a0d4ab712f40d0e7f8f7378871ee6f28213f40cdaf78ca953612abb2166b12a35a956e1fef71fe6b0ff4bd1a21d0a9b0de978ff7ba7566d7)
(br 115
(k 7 10 0xa30e94ea945393ac32bc0de294fec33fe862ce4e1feb3166c3256af8c9015bbdc2455649ccf51842c655e24424632af2d248b5cde232af232b308746922ab7f86bc6455d0d4a14a48aac6b883529235d46d6f03)
(k 7 14 0x87598ff5b8a292256aec7f90eb36bbdc3fd766bbac808ef33caf2de9674a2620eaf14e5796e67c9cff13652b5c49c529224289b468f2d75b8d76789fa6e5b245ff5d819012451304da3d7624566ff0ff5992f2baa2bfd36d77bc6408ed7686574ad9ba1dfe26c439d2a5539133fc20cdaa52444894b5d5b86d23c93a0e11f19aea455e25e74cdca72bc27317aa8bb245398fbbdd6ab)))
(br 134
(k 7 11 0x851427da949399e2dcaf918cf2bdf7450cb514a728ad72be4617657936d77dbac4294a1fe57cac2ecd7468bb35cdf27a2bdc3ddd66b85da849d0b7488d74d8b7518b73fd423dc43bfc3dcde43b5d3a55a2821c936bd14232ff7b92f6ba6d0a122ff08528c9193adc48bdc4db5d4ad3)
(br 117
(k 6 11 0x7487928a8d43bfc45dae6787349c74852a4e554392b397fa845d8a1235555594e5785da35af230959b84aa6d9e1772f136cf25eaf6bbec9795525e15672a12ce6e4bc97acdaed3)
(k 7 12 0xab142a516e951fe528ff2eab74accc6b96e50a329e8b32ac599d4f241cff4387faec8c8f2b74ad14529395b9cea31a652830d2a538d37392726d9e2541852b295ba8428dce6784d44c955ba368a1d42dce734e53450d38b9cf51aac6c8c869a1c57a448ccceaa0cb20d0ed309143a84898a1a4488ccd0e106b70dee751c654a19e5bbecd30de5b8b7998528de7351b9d2b03)))))
(br 105
(br 150
(br 66
(br 107
(k 7 12 0x10b4049788f1132f4d8934bd5e3ac8089bd6475cbcc2870a38aa491fe76203234bdd6f74f9474bc4047125e8375a7d63110874e8859fc37a756624ce742d5f070c242d121b4a8a7aa5358979850e1f71742d2ab7)
(br 87
(k 7 10 0x9f5190f112162c52f88815d230b12a97a4e362369314a4392f49c2d47270fb4a90b5188da167d977271f68dd165eb721a495554c497c3636e70b74192348a0248ca2946b728ae78d92f7d84aadd7625448cbc58cc61707)
(br 117
(k 6 10 0x13aa3196b11fc954bc4bd964f89f32e1a2468b92597a7e22f7054d6337859438fea325e7b9631fd469f8b84050ea31464f65e28a5925e7d7ba7e22ef)
(k 7 9 0x1ce12c937786f5ba8c1471714711779ee46c8da4e5d48dce9b0ef4388f5b8a32cc8f1461128f93add22146e71123592751add0622e778fe871638b8e79da8c07a4928c7f88bdd3ea51014389b25e8ba8dde2369b12283a02a37384c50e42d17b182e8de914ad0193a8d6eb9))))
(br 78
(br 81
(k 7 9 0x39c21e3b0729a476232723a41e969392726caf9ca5427dd657883abceb12621b5951cdf27488f75cc948388ec1ce7a584da1c9f30837a3c32a1c73a0e4e18439d065908db9cf79d8499ce8f939c672a5)
(k 7 10 0x3ac529d64d89b43bbcf71725285dc9441a94b12555e1666f24c4aaadae1eea51768714558b5cf70720e10677a1e2239c42e4e9cc1c27dde7bc454a1ceaf07157c1d2a1ee73a6c73a0e7ba9493907498594385d295ceaf0f786a062ee0e85b5e4a8f))
(br 146
(k 7 12 0x10e1bdaeab25eaf1235589f2bcba10eaf228af4a840dce83a4e7ba2435e173d52a3c558954f8ef39cf752b2c1b483abc32e2e81a950e4a9ee21625f031860e87254f7a5adc23cef939179e87bbaca396f278090b24e9dc04c2a3)
(br 82
(k 7 10 0x13d2dc2c8de39a96cb27a65c2c27cb78b9ce93c6c3791da592f42e4f0708bade7a49d17519ee15e47c1cb713d434e241a8c4388f519eecb2c85bc2d1b1121fcc307a586ba625193165c5c419970d14649d122dccb1c49530c1cdf39)
(k 6 10 0x10e7baec5786111b50cdf272168bce54639c1be72ef658a32bcab1ce439574b030c7491c9cd75594748d5e6f8393915f4746ca19ae8194353444c6e4e22ed79c9bc83a16a38af0df278dd2d6e95)))))
(br 78
(br 146
(br 156
(k 7 12 0xaf39c3787f5290e2155e14a4b2ac599566f24c48cde43926851edaf0715e27caf598578ff033ddae9920e6b90d41d0343881b9cd7a590b9e9ee8f22e2bca5738a3abc8ba8eef1364886f57a8e52b9e4e26ca3a269122627c7f8ba95eea3)
(k 7 10 0xaf15eb30bb7b8bb839ec4f89f59a642be562bd76294f71fe43a2e7bbad3e851de7383cc9ce786837a45ee294af22eeb3dd3ea30bb7784d977277f91b0a58ec0dce51cbb838912564fa945dbfdee8f04fc4dd644dee2be0640cf78387fc0c7fa1a83bdd1ed7))
(k 7 10 0x52c6c4aa36254a148a6651ce435cca4a9073d8a546497cf41aeeb4f9953221c88cf4954791b4e49cc9d474505520e9990739e3628ccaa59c852b9c29672f70858b8419768f7f897a7cbb7bc441e55e28c85438ab24dae35def0722e83851a949b14aaf73c6e8b0d))
(br 72
(br 162
(k 7 12 0xa31392a91a50a2e8cadc4e6b297a4623365a5c1c65852aac8f2aaaf83887052cf33d9c954955bc0c0f24aa2651ce542aac6c358712150e5188510a9c9556e4e4659adee1e4a31cf138dc3444c3bed3171de4796f199e8b716f414489528c4356e73c4e362bcff52d131fe578579e56e892262e45bb2e5f29047996ff35cd73d819073fcb320ed720e8f166519ac5188f52bbdef25)
(k 6 10 0x47a5421d9641cef3fcb74a94aa119628d0a2dccb52c347ba26518af27cb71af4b44c4f86b59bdc758af80a8c7a4f47786f52d5e8913e37a54479d4f325))
(k 6 12 0x26caf15e59bac80962d70b127cb37f8b327dd64d8b3578b16bd14448a358cc47b835a24a31ea9435c57c6c2d2afd162e7b9176bbad3e3dd3626c57e8a57deeeb24e73abd461847ba254b0d))))
(br 117
(br 150
(k 7 12 0x659d22b4ca1568d929171de4fc452abb1273be2259467ac4ca928cf0ef8f8e94e49f37c5c77c444fc2d2aa3049d0eab778a10958faadae5799e0decf3ec77aac57956a51df2551877a85969119e27cbb7b8a51ccbb779172071f24f1b2363ed2b4d1ee679de284fb4a8ef52c4442d1777c954635c6b99e5522e35e0635ccf93a5455c95d29d0bb4f95f3dcef538889d2a727dae49df685)
(k 6 12 0x4abbd96868d71dea355a441fee914674aac29cbb4c85d9eea70f746a7caf23aef8889f29cd774c8c13e8d97a2251927748a386bee8a9d))
(br 123
(br 150
(k 7 10 0x5143ce8a9d22e5b9e6a30852b57651892a6cad5ba44b910a1234748e4a09d214ad83837d7c6d88c8d76d712216c4ab5c4aa4576244c320ed74ea8445ca59d8b7939452448da4ea52e407f86a9de6c34e92b24f25091a28914064f190b7958e920256cbc1e68e9dc964e0e29124a52a74858dc355ee7)
(k 7 11 0x16e9b27c59c8c2de4ea3176599ae4ac4dbcc123257facc4d922495febb1e63cc47bfe4ad78ca7429d3aa10b78990d57889a8c57d14899459391b4bd2524e5b8f33957c35223fcc315b59c9c28a6c5c94a7f9862bd1e3cc4fabdd23cc57cac61c5d67450af48865528a525e95bfc29636a711979b0c9392b46e32afa2c353ae7))
(br 87
(br 150
(k 7 11 0xa3c1cb742d34428953cc44215af250a3a15265bba410f1983849c9e5e678a308597a0c24ca3428894a9e56efb092a2229672a3939254ed1983939263251124e4894a9e56eab052ab50712a254f2b78e9310a237a6c9286f52c9c2252a55529262aaa4a6151ade360489bc5d0ba58c6c51add0b4d079246b22c5af250954acd74e81bc3692d07470ded742ba632e7)
(k 7 10 0x35e4a495234504ee0f191e48c8f2b7a2bec0e3198396e23c85a8cb720e4c56f4592847633453a48c93992a8d3aab083c668a099a2c653a4651d2324db5ca5ab2a7a442444e90a3ca8eb210b593fd36146855bce64ae7))
(k 6 9 0x911fe32d6e29c92b5c92bfd3b191ae5bbec4648d13bacc9d0e5381571f4a9250be8fa564e9112a4c50a9b5b90709583a4a2548588c5c5090e748fb4aaddaf2d))))))))
(br 86
(br 138
(br 120
(br 91
(br 99
(k 6 10 0x8ea0493a964752724f4b2990b23e14a50cb64f4b3fa1c2e62e48e12f709fb2d4d86a3e2669bd3543130d626ccb1acbb89852cb4e72be4e0daa10af32d0e990e74d95e810bb509ce5788765a463b2f)
(k 7 12 0x49d1d05b8da945364e47ccb8ecf48d9178f88fd0e1246e4ef71ce39e1a5088ea4c25572518fc4c22e916b88b976128e818d1748b5c254256a68745cbb0925f1d8f8ef0bb091dec335ca6c4d4225e8724454d2348c24489de2663f1d65aec3884ac24a540895424f214a439c43de9a438c681127474aa9923a793f8339265d0f29903b1972fa99de8715723b4b8fa5e4bd4b93a2644d2f8d98d22af))
(br 82
(br 151
(k 6 11 0x45873a9cfe49d5e39caf51b04a89277393b24e85abc939dee73793708b9bd0d272ab0b25a55516ef5087d2771f44c3de76918d726e5cc7d13a8a6c3dd728e9d69dd0c86c9c868ebaac2cb6c7)
(k 7 10 0x52c859de93c4c9ba7677bdc39d173f8af859dea318e898c77b9175187f2bc7ba3c24e76558f78ba8e4e28c8f0a3558e763c7ddf2515e186e7899374edee1ee73ced1751c6c246c7a590b45c8fa2ed73bd461af2312650a3f170d763cedef43))
(br 145
(k 6 9 0x2ccc705463b2f63a6c4bd8eef0af35c25ddecb7586bc952f42d8e9f1ce6b8a1a1dde39c63c9ca1bbe7a39cc735cef898af1ae8d86fa1a6ca1bbdeec3065a5c5cbadde2edaeab)
(k 7 12 0x31c9f1de49dce2edaeab15e638d739c859cf3d1af133dcfe10f4377b0c25f134d8c7578af28cf72e44bd3644e16c71ce18e75a663e4bdde31e16cb4f91735ce72125ca2675bbd5635c77a173d1ce6b9df1307f8dbdd876b0d739e3a3dd3215ee72e8d7a1860922f72bd362bcb31aeab1133dd867f938af858ab1468e9d6cb2267bb0dde93))))
(br 115
(br 99
(br 91
(k 6 8 0xf709b9789b265d21f6e948c74a6a5e23caf26c419369174c9c7bc24285061227f658429449ba853650451534d713)
(br 82
(k 6 11 0x60a1c60cec43854d163da1e1210e7b10e6b9d935899fc1834b4391b8981ad22b316643a2e5e21c60ced472707f8ba8221e5a44ca30fe874b89b9b435a15429b22628c50cbc9b0ca7b26684b2d0eef)
(k 7 10 0x91a6c21dde444a14dc7422dde48d371304dba6223a52f91c9c46ca34743fc4c2ac266a28489a15369f22626c51c244bd3713b584bd378d94b93a129b8887489b899fc4395e226854dcbc9ea2643889a855ec19ab3c8f8c14e89d21453e26c1508e922c52ca68727a1ac7574a3e4e203271d31d2276b297110814ecd4fe56d4b0a6a8517137792315f7b9d31b1ee1fccf74a0c3494423eb623c9134a8536c3)))
(br 96
(br 119
(k 6 8 0x46c8b116af32c84a26cf24e89aac9991749cfe2668b12a3c9fe9647ca189b0c439175594a14aab938810f65d29626a3)
(br 147
(k 7 10 0x1ae8b19e52a5c2aca54b8a12955f33043c8cff6194128526558af2ad4a91087509260a18da4d9e0832ecb43a48745994479e58644d2f10e47559fc40935445561a4a09c450975261268bd042e8ab38cb54aa3)
(k 7 12 0x24c10e478ea048995e4ec7dc75865d1ee28d0e30cd78b889c7d56a50ff4b9ee8d91b2d844cff4baaccf18646d5e12f136798e6646c6bc7c8f95e1f4d767c4d4635ca30a389b3c899fe44d9e23d8679049c4d9e55824e9687658ab126cb3494aa10659f6274119e8fcb4ff35)))
(k 7 10 0x2367d831a4536165b49b49149adc438cf3c881cdd275191b1f68da263c9fca5a26ef618a6ccc1a4da4b522952360d34d50c4c4de36795bc2428cff4d849abca694b97a44a39381bc879da959629a8d851b49229b07920612488fa7f13b1559ba368b3fabd862649493214499a69b491a36536565b09b46d2b94a456ef7)))
(br 125
(br 116
(k 6 9 0xc393abc61937579d6cf08fabe91c9d76b71271fd8615e915b8af23a75b3c49d0e4f8fec303fb0caf48ade6e26ec316e8bc7433e6eeb11e578af5bc9d06c7)
(br 81
(k 4 6 0xc712763c2c63c5c5daac45dd62873b42d8e9f)
(br 158
(k 7 11 0x49c9bb3c11eae55cfec326654d0e107574cd9e81adc1e62e1e5fe24e4f8feff0fecf2bd86eb1ae2bc4ab5d862af2712ad7222ff0d71f5baec939276185792e950fec36b89710bababc4d91d4ab5d9ec125a26acf2dd0649e020b78f99e9720c5b8b74186f52cb45b8b79b8b741a850ec7)
(k 7 12 0x35c4e92ecf08fc0d6eaf15e25caf67b042131f2aeff0fe57b5d6ebb2be9387592757b0cbb7f8c127c5db0dae2bd0b27c4de6a88b0d8e26e7940c30e86eb136338af24dae4bb04c767894d5494cb42166d2465a50a1c20d9e7911d8fc0c9692b579ae0c7337f92d11d33a5a958faec8e8af93b1d6f4b))))
(br 85
(br 117
(k 6 11 0x1223cbfc3cb5ca58a74a90e33ca727d4b23e9523e77a1d3a33dd2c307b4a89548849bbcd751ae447d3511f276b88f9e4438f3277f8a323e7926a8fa2e97cb5debb)
(br 93
(k 7 10 0x10e3fa4f3d1732f14e43887ab8b9154fe087348678fd04a193bfc88895102a38f92d2849d9a91148e4ed711f0d2ff11f96c75094384a834cb50e6d11d4a899c5d1e796b903095aac7c4bd1f8e9ae93cb522b71864891f5c88eadcb930e5aef)
(k 7 11 0x48a1c3c9d27fa9c48b3c0e2877f95777a2c7f9114d48bb3c34a2250bfe66292ff44c89a847909ea2757b1d041e59e4bddf2d939fc7491f49c939e4e944d9e267112ab5726e7944dfe52c7f9e51377a5c89849c9d220be26b4943cdd1744c223410353fcb4d250c9ddea3)))
(br 80
(br 155
(br 99
(k 7 10 0x2164b9664bd166f2ae3de8642c85bbd963dcaf136c12465e872267b87ba94d70fe85c4d0a9f26a8889b15f0b9e93542c9b898a9a22ef7b846cde57c9dd2c30831fc899bed623685abcc30a393a6e224bc328de3ab066acf24e57a12979d21cc41c6ccb26e26b7)
(k 7 11 0x779131e4fe9f26a4394642d3565b3c3a90b4390b9ea26c305d6787f438d71967f89adc2956d13733244534e6659fd6f0313e65877a1c32ddeaf61bdc286d73dcfe1de976595e3bc3dddeaf61828d2f77b2d9eeb12e6b86f1d26312742eae97996875781bd167bb5c77a6649cef48abd8611b93a4c3a865d2d0e19735899274d5d2970871fcd23a8de44446eaf353fcc6af216174659a8f649a8d9ec1))
(br 145
(k 7 10 0x136d7122ef24e6ba2630c9b3bdeeaf0ef10f0b5787bb5c2464eaf1eeef61b0444d5e1d29b6baec12f43bbd9642c439437bbbd86eb1ee42e2623f4925f1310b97b2ca188b97bbd0e1373d3dc47936e92164dc4ca1867899eeef61821d0a9b2270b4fb1c8987796dee2128524e7f9ae8e9b43a4c68ba457612243c7474c9d090e643c4d8eb7)
(br 119
(k 5 8 0xcf0c36098e444a575a1c639d6a318e938a575cbc31d4a45d6e45d86f7)
(k 7 11 0xaf27ac718e6b9eec31ee63a7c2457663adc42d8e31d3e24eaf176d71d2c726af7618e947422f6b4d8eb35d278597460cd59e23f0327a74aec9e9d2c70af2464e84bdd6f490c35784db0dee30d8e216c13acc76790325e8da56f722e30d097baec84a4e9eb1d6e830f76189b30c9aabceb6789790e85b1c43bdd4a47d2f25ebb23ac705d84bdd6ecb))))
(br 145
(k 7 11 0xf73a487254d72bc3bdd6cb038a54e919687998ef49d22c10ef196c135d0ec70d71decb7594332d133a58e9f1223c89594a6d245ee44cff2bc32d2257a648faae424b6368e950d22695d90923f133a58eb7)
(k 7 10 0x1d71712610f27888939df118e877b066a183111829334b3c5c8f708ea4f4b439d2c723e8b91f45cf7848748917bd4e4ebb34adc35c49d0ec710e65bde7611f43b1cf75b877b2cc121275a4e9d93b32d0ec712763a8c65bde2ea5)))))))
(br 146
(br 120
(br 91
(br 158
(k 6 10 0x49c47cd7369530ff5f5bcab1d0ab9394d08f5f23cb335e06122af2ec970714a90a48ca4a3848aecb0b2ea68708a24576ab8fc24176ef3384b95691499af13)
(k 7 11 0x23b1f49c93c1c47e3b032625c91793bdc1167e578ab2be4e21ca52ecaf0cac70f249d2e55a463e1bd1f2bdae14a5c9b4791335599691122bb1ce65832d2e878fb1c731323a6b91d578912ee1232c529038eb1c81abe5e1fc2451b3109624d1b097b87390b5f4bcaf0bb2bcfe639171ee9348c7c57b5e2729))
(br 119
(k 7 10 0xc345d1d1ef0920e31ceb9788bb0dee425464718639c65a4eab06f2ac9d957279e87f7bb0e13431862952783855986275cf4b4f427e76f784a3c3ad76294bb09b73b1e2631c9f10e4d94a21d96e71ce5d8a365aae131f)
(br 147
(k 7 11 0x5998ee72ac1ee7f428899ee9e917b29fdce2268d9fd5ec31ce59475558d70b93aaad821ce3cd3b84cf48bbdd660d7899ee7f61a4c89a2e31c75c5c1c5ae45cfef3146ab1c8af0f389a5ec73aa945998e44c7bc5c57887639d54a12251abc84acc86a26c77384898e6f18e73a3c44d2263abd8747)
(br 161
(k 7 11 0xa32072f52986c70938fa2e45e06d72364b821d566bb04b38184a5372f09b84cf58e1fc13b038ea128714b3b14a9b07f81a2ed751b9c13709126b9738a32126bb04b305b8b881ae4ea94b1d4a35cb4a366f21a8b9fd86f7)
(k 7 11 0x23a5cb2cc12ec979eec7206739666b8a214b1b8bca41571f8489f39e2639c4f90a73c4d036bcf4918ab14ae781a2629e1e73123e7ef78b851b9c31dcf1f25a658e78fa46f711b73946978639d49d7bc346b95616663a95cf030cb8690d738f7196e78fc4c63a260fec32e43fa5f317b84b472a551c5ebe9b)))))
(br 115
(br 96
(br 123
(k 5 7 0x2cc7f8a721d87432aa424ff22ec3a19fc598b361c9c8f98e42448bfd668d)
(k 7 13 0x21d3b4b13aa33fd230cb131334b887639474313352d13245234b9135188728d2344d8e8d1467fa2612e52d0e21d46cb8fbbca5a26195464b43f86b6385551a367b2718619651c269625c9389c6c3fd1e5989ea5ca36b852ced1d42433d46d73fc2ccd72d92213d35a1d8e51a36864053d27433d474310e97946b322651b5e4f03))
(br 132
(k 7 12 0x14e2791f45824d433a9e73f23e8b3fb0cb311f59996a321a598952ddae52c75aa8228ba9d96861a74619d4f2af0f221c8f7796e1e49146843d0d1b44cfe2472d03fb0c874e9949e9e49e99e528f6722764d90f4348c58c6c86a3f134b8b12264ee7a7f10d898b1acd6e4e49c52a6c58adc588a521c9b9e93b7bd0e06c7)
(k 7 10 0x93cb41e65ab714a44d2230c89a453a29457ade06186b126229676444b7276a593c0e5ac70fe2bcc326ca5638af26ca551894add274887facc436b647d0d45cfec34e8c747d170fea7b0c40d6e4d96331117435034d863c3503a1cec1226f1fd86518ada962cd3b1110f0d57c9e5af7)))
(br 85
(k 7 12 0x96c9c13b4b3fcef43a269719e47d2d32ddea322235d432de3e41c6b96f1f11f9ebbe5abb10749c84ade5a47c8f10147c9c97aaa47a9c9ba26ff12e48a2649d46cf60c0c9e8b326a064991742c8728c8b8b385cf50118635cef5d9e428c8722a765a2ec6ba3e3bd1f96cf4918ef96a761206924d2f43bfc3a8a712734a1e86101969a421e4f1147845e727f06993a1e3eef09324e6951b3d82eb)
(br 75
(br 150
(k 7 12 0x11b090f7a38d73de4677bac819034246920684a35822128d136a321d8e2234349c88bbc849268d75b3c2be8bc9e06114778659775f8fa1ccf3ce120873cabcb91e70922e49de6917badc51917758eb808ef10f1f0d79da2f0327635c91c7d0e8bbae7a0ef43b2cb77ba94849ae26cb908d9d93b3ce4e4da8c9186f27e7679b5dee10ab91432de3e93c245c93b52c0c46a0693b5d8eb1)
(k 5 8 0x2dd22f713eeb04db5deec11d6638c752889b1d1a44cf72356e08fbdcd72daec6bb1d6309))
(k 5 9 0x24410ad758b1c5dbac08fa7ed72dac5760b78f9af130e65d9aef72c58f090f721d8ec1)))))
(br 134
(br 120
(br 82
(k 6 10 0xc749ca1d2c93bdd1312e39d8e579065386b96649d1f6395e715187f1828309d9fcd7969c4958c73062ea77b857adc79b1cc189d442171315e9c9c58e75)
(k 7 12 0x619275142c8e9aeb714630cb7228a331d1a27c739ee93b0c4bc21eae40c9e9ab72367a49c79cb45ba4435d6f31b2825a514c6cac34ea1489a0e49dae7b8f749c7f7392757976091abe169f14257b0c93b9d8e39cf7246c7234424c37b91f48d8f432ae2469f63c2d9675))
(br 132
(br 115
(k 6 8 0x12711f65a8c93a264d60e8d94b46cab9368dc4d6eaf0ea44c9723656eaf279a836a5c9c8a32c64f5b1224f52ecb24e9ac4d4ac7)
(k 7 12 0x8d16e4a475ac51a8515e1e69732d8e2bc8ba4ec74391741c55c9d4625dee58a942744bca4659434ba1cf37b8ab07f4bbdc28d569d14663ac60f350bb5596e55cbb3ac65b1c759760e307578ff41d974b4393589865d547f9aeeb14246b1d63231ae5b9297f99e25ac72bd4a2ec96b1c3cabe6a3fcb733c3cccf9a8d250b1c49d8649d4a678a55babd06fb))
(br 117
(k 7 12 0x2ac0ea1c5623fccf80a15f7390c718ea1528a50a774bfccf55851a94cf7db04a8962097639ee9f2ac2ab3c55b045592e2aa766a1ef4342c7dcd43c996a1a1680a347db0c93a6a859314688d6bac449ccb3eca1a4e97b2858a5e6a46b3d0a2bc8b90ec732c539963de0235d62851ae518c735caf1971f43b054b2d)
(k 7 10 0x3ec9ab9c57830ca558a140b1ad9f66a9d73ce44d95e13542ac58640497ac54b2d19e2269725b0152b04186855ba6a2dc57922c39381fd0f3115f3b6584895eb72952e1fca313644d6e2854ac70b7aa94a912769391714b3b08348b0d8e10b2724e874ed5f2d03aabc61d7c551872d9aa75cef7))))
(br 120
(br 82
(k 7 12 0x304af31c47d03638fb57adc608ef63d0c29e664cd2e63bcc124e740d1f2456e29d8257a546095e47ce712d9b94e5b40d8f2f2868b8ef10e55c7c4395703050dce6d5c91f60c5ea2304c711f939deaf94a8c15eb727ef3b28b72bc9ca96c7948b930475abc60a8c5ba5e798b73cd2f4392f2db1ea313)
(k 7 11 0x4a497d4451a5eef17663863cbe06b71de31e4e9ea960c7a1b9e06142ef8987919653a1c5d95e999d629d8e9b063a1e128dbbeaa750d711f6b9debb32d560972be3ecb4f8af0a36b95ec11134b91f2a31351b2dce4cc1ee3e47c8fa6c2db5e0623e8765aecaf23e3ed1f23e40e876514381a6640e968dd56522bd039ea456e95))
(br 132
(br 74
(k 6 9 0x2bd865b9e4558ff35c4dabc81a3e2066d57addf6305cf5508fa46bb2aa344b80ff2761a75ce30c94adc5ba5c4a5f683b9d5e30c4b8fe3c922b716e5893aab5d855b5d173bdd72d)
(br 82
(k 6 9 0x18ee7081b9e7a4b448a855e0ef4bb2dd6284c12444ddf62848d73cf58e87036a8439a0636bec1df5536a5d8eb10ef63962558c77d860cf5cea3)
(k 7 11 0xbb31c3f9dea312e638ef5dac45797623477abc35cff7d9debb998bb30432e6e9b0ab6b9ff433bdd64cc20df640dcf3d0aa77ac58e75018eb6c758873b1cea1d5824f435cff3be66bb162a31de6b865a5d9eeb1ce4dde65189d9ce93bee7a23683a8488942d758b1caa2665190719f3748d8ea11fe6795e2732d2bd8e31cc333cfe4b4a16bbec35d76445d6ab2663054624f3d63b9d3b35)))
(br 96
(k 7 11 0x25463cd449d514a844eba751869d9ab9c1e4972365a1d6aa28425cea186a14eb9e6acf093a855e25aa8a3489a858e73a9431c8ba5c53aad4a31cab12acf7d837cb44a8a32854b27166444a53fd2e489462958e8d73c0c27293b3c4395e2bdae30c9e8ea8763a95422bcc715e6b98ea50832352acf7d82733743bfc9ab3d56eb)
(k 7 12 0x30d420e989ce5ce9d13a18667a766a49c971aca352cb418ee74e8d714eab12a4bd22b703190e971bc795b843add4aaf19e5b8a30cba1a5e8752b1e5b0314252840ccafb4e880b3c6788148d569522e45c97a1d8ea51de4bd273bc88a5f019a9010b657b0d2a7919e33d2e3bd2327d561572f1de97a4f119aa765aeb)))))))
(br 82
(br 138
(br 96
(br 107
(br 81
(k 6 10 0x4b487087789a72f1a613f3e8fed34988fa5c1947d8f9eef134d0f3b27220c771fcba47d0ee7047435021fdf649dce10e3da7e4f10e4997c409fda717)
(br 99
(k 6 11 0x10b14f69a3e26e462862e85a1cb5849ced2342eaf131864d8498faa1cede248da6f705b4992d4d91622d42050974f79dcf437c34438d72d12621e5a9d22da72f)
(br 105
(k 6 9 0x45c7442c344d91639d3b4b9f44652673a7421c8b26e5e5b91e26c8b7fccc3ed6e73a16126b93ed117f840cf49eba62e7f)
(br 75
(k 6 11 0x44cf70f737c8c49df67491f23e0fe7dabd7e261294ecb631d0c8f87f9d9edeec31198984ec8d197bbfc55e262af133a4eae7206919fe87)
(k 7 11 0x39c873a56e5b0c326d422746196de2f71fe859ce42c63618ff4bd368b1ce1574abec89bc485a2e5ba84117573aa2e5bb9e4e26c7d9ce45d06b71e21167545dcec3998a13c5ee7f2465ba768585ba55f609d96eae5165e932dde21f6b715731c2d420ff1d2322d8ff3d07f2d90341cedceaf)))))
(br 142
(br 120
(k 5 7 0x47c578af5b94b2ab3773a2651c6c31e2e2dcc78f8af26e89b9c5b9465787563c7ec32f)
(k 7 11 0x57a3eb707d5baac638953a48fa8d6efb03eaad6ee70e73f98e39c73a8c51a5ec71eb4c738fb47d17236e74a8c723eb745c9ba3ee75185ba8cd323ee797cb45b9164b95e3a52f698af1d33715e184fa87998d32dcb62bc348732e87b1cc9ab7488af29c4dda6e7122b71ce39d5657913082835b9f4fe0d622e6f2f1ce24c7d9bc4c9ea6e898d36581acd397c4ccb3ea1d8ea1))
(br 128
(k 7 10 0x4ec7f8ab39dde7d0b77dc3428c7f7383befae74e89731cfb8699418f3f4d439d5f3bab8e7978c32467db1cab14618f5197b9d3a48c558af31ce789cbc40c81abca31fdcf3b9ec64438e721d562bcb731c73a1c9792f3f9534bd46ab938fb25ca315e4b8939ad463fb9e772d)
(br 72
(k 7 10 0x1437d957410832769711f65aaec71907f5398e5788b98d6e31c9da4eaf22eb72ea847d9564651773a7414717559f648cfb5091f3dc6195695c9c7b95597bfe330d1174a88b90e51add0b2a685a2eef8490b12e42d42c7232e79d843abcab28c509f6b711753887558ab21d5e5b8af51cae4f2d)
(br 65
(br 139
(k 6 11 0x16f331a6e90b628af186bdc61874c34ab9de47cf54e27af73a56e7313f23e7a1e2f78689595565cf5de970d3439d234dee9d0b74a8e749dd2434e734dee7f1ce96a1a174739f4fe39d3aa3)
(k 7 12 0x8cabe5e5b8693a30cfef70fe4eb9c518a32267f09e9fd428cc9d6e32cc31e28cabc1355eb70f14655e4656f5716e619fc5ba8dee2bca31458c9c42d94655adc958b723e6644d46d31860b795c4cc34c92f4d53d555399d89cc4d567f7385ba8a2ace73f8cb51db53d2468da5f55779f40fe51c9d6e2bcd31fcab21c9387f9da8dce49c21e13331fc5ba1693a8ddf2d))
(k 7 10 0x1fcd307f509a6f739c7da26c727434d0b50cf42ad0e34c93b9cf7478cb266d33dc65956ef4b8e73bd2f44cf7538509458cc34516327d10f2d57843b4c45da655bbc1de7d55abd4621c973dc12ed3a28c33fb9c3f8ef4668aaf1ce9d1a629c97216af09a7f50cf4eb2b))))))
(br 99
(br 107
(k 6 11 0x97b4c09aa17379ea5a85508af7d83dc5c4b4aa9433d42cbc9dbdda7111174bde227d2e3dc89cbc5cc5da6a3)
(br 142
(k 7 11 0x1a72f25a32a1c699ce4384dc04ef97a3c285a6739e21e32f898329a6508af78cbd0e991de509ce4bc97a1c3ec4da6cb1f634e2e1225d3c4d326e47de269c5c488fe999787d8981f5a6789424b0a1659f69143adc25a32addf616e77cb45b995ce11e3eced17088ae4da3ecb45c966779f689995a622677cbde2a3)
(br 128
(k 6 9 0x22e3296e8722ea322e444cb2dd0e45d4689a5c9784c96ef7618a5a3d112dca31372f938b732e26e7)
(k 7 11 0x859973d9ba84fb14128536e70a19e850a161a4eb4c7b8e78d8a19794642d964347d9974f143095b87d9ce7f0cb50c2c23d2e21d42b79ca448c8cb5089ba271b28c0c643cbd0acb6991b23d864bd3d4b44a6261a713979f5175b8f728d2f1ee34d473725e848509a72f1f669a8e770b10b6597287aa89da8c6516ee71135ba5c1468907a7d57b4c8d91e42d9644d0b5ba86729f))))
(br 87
(br 91
(k 7 11 0x78942631e2872ac789a650a7c55b5c13295699370c248cbce9558309fc3f9b49150828e362ae3f2f78c7474a722861217463428509a663063509a6614f8d30c2ab6b9f48e91939def010939af5f4a8d397880923277b8fb23a6b9c497a147da6f399492f4044e48ea127136a0c92a5e65a450e11f8e9af2f06b419ae2a90135cc311212255af252126bce5572d)
(br 101
(k 6 11 0x877fa6eeb122619017fbdc276eb3de324951110e9f77a5c7b87fbdc7f8c37b8853a4428ab2f43bae32858445d6873dddea107721dfe4b5deab08ea1e460419433775a1dfed3)
(k 7 11 0xa33a48dbc47888f4452f3a48e9ae80a8e4e4bce98cb9c3de364c885badd2a108f438990fe8526e6bbae5e3add235ce751b4c49cef7b8318598faf13f8eb51632f78d8e711f75a551e2720ee9140636f74c919232237197bbadd2c3)))
(br 105
(br 91
(k 7 12 0x21c81a2e73939509fc8890e1114bcd64bc773d1ee634290947451c9e5a28465c3497a4a50bc488a066587bc44e9509b43fcfe49e5e7b946858ba0c7b9fe4b6521843a542889fc7ba14a38ba7c53c74cdcc640ca7c2c88942ff4388189f889433d142e98b92f25f170fbafa9e50ca17f8a18b92d97a1d0a13efb39c8892d42c5d46d7)
(br 89
(k 7 11 0x8713a3fba44448543bfc3fcfe75897a1e56f708f888478a71bd329d256859791743437a2e9d74946e703fd1750a16222743ae2e859794525eeb7b91712f7bbac8b9ce9d7483f9a4525d65447f9da14f71259db9d469f050cf50a0c6a122e9dc3445dce9d7484f93b3fc5d46d7)
(k 6 8 0x14621d96f7097a8ccb7b8439471107d43b2ddf2b1de3fcef3c53225d9624d1111743b2d471d25e1ee97cb50a45c448877bcbd46d7)))
(br 117
(k 7 10 0xf72acd71174fb2c7793e23e9f1e32f45c8faadaea31ee4c8fb2ad1e1fc9f3ecab748f7156e94e8929aef151acc2851e65877b2c47996974a84f92f17748cb1d265a8425b1b4650a23f194ddd21fd3265a5deec3)
(k 7 10 0xd71012449f3a6be49d32b31ce418d74650a0fee725d32c30855b8d712796add2e2ddcea31ae27cd75991b09f8dbdd860f79da2e13a713de5ed710b4ee3627dee739176bacd463dc7bc5c46dee9127c39e3689c746b8d786884d0ce78e9272362ae871d25ed796a8d6ef1))))))
(br 134
(br 120
(br 96
(k 7 11 0x97abc97b1c2be0e518b72be2614e9d9792f15e4ed867d0d32a293abe7697a4c2deae496ca34e77177ba0c23f135b9134bd8e4acc344d1f4edeef320e26cb78f8f345c43a2e8f2bc4996f1f5195b29c6995725a9abcc871a69351a765e23e8730cf323e97887928d32a271134833ecec938f38f8f39592b20c379064b8b669c9676937b87b2dc9315f3f9a73b16eaf2a25bc7e26d7)
(br 91
(k 7 11 0x31cd32bc639a657c4c5793e48897245e6f71ce35c8342846d06f7107134b81c4d689bcd8e10e83578831ae1fd1f799c547510876395e34c43abd0610ec7798852bdae24b4b0f39f95e69c4cf7489344f9ae45c9f35d0a227173dc874888508744e167da458e122ab049418ab48a1d5e1a4e747caf1ce4911741a154689)
(br 97
(k 6 9 0x11b1ce0b73b42d8ef328620c9f232554fe9109157a663627caf0f6389d49906ba5caf93cee0e0bf9fcb72d1173fb9c8c91b38827cfd3627e9b46c1f477afcecfe970e28c93b3fb1de6f7)
(k 7 12 0xe72273b48d0b11e51c9427c37a8e770710e4c85b0b72734cea0ea5bad8d39d851a7c4c9d6172f038a45a61c5e62fea7bcc35d8e5791e839e725a591f45d1b1aef30af39d222770739d174f82be77076b8d739d1f799c4839ae47d074f89d9af1f7390779c954612734e4a8dc5cd71ce8ba7c262e72625b8b85b39e5657e368fbcdeeb3))))
(br 96
(br 105
(br 107
(k 6 9 0x870a71368d4650b3b24e7b821e5ef79ec449fa2e4bca30a39da2e97c664e29695cbc29d2520eaaa0cedee9322e20e87a58872168ba0ca79e83188513d0f5d10e518fc949ae5f2d)
(k 7 10 0x21c4b4a193adc97a2e9dbdc65883a2e8753897a9c5964e9332e3250919284b723232d1a1fc8750b1c971d18e20e7ba2f3f4b828c8783cb47fb2d1e25e93a1c93ba44bbdd4e44c438f765a3c89bfd4291050cfdd24e52797853c2d1725e8783893a4c438aea733b49cbc9c8fe538cb4bc5dee10e7d06b28c8793cb493a225091342c5d6e83))
(k 7 12 0xab41d173cc8f8c78b8f383a1c5b9073cd2ea30cb4b8a1578c72be272318e41c5bc9d46fb1015b95e3cc912858e3cc79c6457bed4689893a3250a9c9dabdd31b226465d221c48aad5e2accb1422749155ba5fe3ec4891750a1d1363849c9c439d2639468d146fb6bbac4b8cb08ba4f699ea52a10afa294e65a5d227989312b4991f79a5dae3cd174ac4451ba3a572725e25e93a5b5c8d8858bbad06f7))
(br 132
(br 105
(k 7 9 0x13b57a8c7ba3639d175182850a75296519ee9183acc20d0a45ce7468852569392b8bce525968871568da9c9cc4d42b72262ddee048a1e46af838851465890f390a2ac50a9f8b8910a143abc45d064fac5fecb)
(k 7 10 0x4d8fef36192b5ba5c30de62ccb751b9c3dd8665bac51a3624f2d24ea1839961ce959077d9972d19632d0ea112d36aad6eaf1963cd2e32c659e7130714b8f346ac6461e6b128c839e6717d92522623493a1e4aa32dccb16232e2e2c63689bcdcec7))
(br 105
(br 78
(k 6 10 0xd72369f2728c88796abc11b173dd3e4edae0a79c9d48ba7e2231d0735c9dc655e3a4a323cf7738af0589ee8528e2e9f1258b8ab83b5e5ab3)
(br 72
(k 7 11 0x96c1c1972d97896cbe0e216369286b0c6438cb35a8672c72360873dd1e2966151cb64a39caf1ce8f15e73a8e720a750ce5d212b3ec6b4392f45dee45e37450f792a361f6878387b15e6b98c7d8f635a1e5f2d42acc55a2e518af4392b32dee74894b2c18cfe46d133d93d49ce6a19c8850de23717418c7270af17d12a322e93bdc4bd0a9291735d279ca1e5ab7)
(k 7 11 0x43adc14f8bcad6e83046e76c797857a1d1b738a32dca29d6b18b875accb77ba7c42e5e4448bc1d255895b22e4f4f7af95b97c441c5632541d6620e8720e3ed0b97a4b175bb5c539124bd9635d6e224979d444b5d661ce7b87f8ba5e9f16210bab947275ba0c2168b9c5624ed2f1471741d66147175bb5e5a2bc1fe1632d0e21d0b4fb1c639ce39d3e24e83a36979d54eb30ff2d98e21e8a3fadd4339)))
(br 117
(k 6 10 0x8328422e9f35d666188094e92b5d8e2228dc650b57cb47d845d0b1b28c46d5ecb96a44469567d91d18e7bc6c55ba63209f63a2eb112ef71472508ca7e2e7bc465a9d)
(br 123
(br 115
(k 6 10 0x3f98ea116e49d66236618b19dbcd8e4ed5f2d12f4943992f46c8d42cb43f8995bce58e49d192dd5e9111a578650af95d143a9332759842c6c93a32990fe26c8f9fe5a8cbcd869d)
(k 7 14 0xb7236c732c4add283a36af079c458657a742be857985ba464e10ab36b879a7449d6e1258651d2f57d2957a15060f3658c353a1446ca720ccb42abd421ae7986b923070afaa745297594ecb6f33899646c7f27c3fbcc1ede6d71969142b0c49d173ce5621539494cb48add2f2d))
(k 6 8 0xe70895187158a0229eb14bde72d272469ce25c59a354689a4448c97cb5e625a8cac52e2c5f656ca344c9688f46ac5ce9d)))))))
(br 120
(br 81
(br 91
(k 6 9 0x25efb46cf31f68dabc5589bc4de6e70ab488ab3dc7c50d25938439ecab8f855a265f032ea4de364de72465379792f2127f8189125a50e721746d1563da89ee3f17)
(k 7 13 0x69a36ef1093f9de06f97c5cef69b9ca893a0be4fa74e23f873cbda6d70e244cfe47a3e698e757893a8e8fa5e9321c69a06e7226f328aa892546493cbd06204b61fda7176bb04496323ad3b3f9a657869c5cf36b88f9c481a2f253cdceb31de3ed131271f9d91f4f89dc7c92c0c9dc4dce2e47793b69c4e5e494b90d33e91e4db062e2e4c111360a35e6c7))
(br 137
(k 7 11 0x1ae25e7f73b4c57a36c310e34e5ec70e76193b39d1963bcc29c972bca59fcd3738e71a72f3cd8e8f89c9e67f232c7232979ceaf25e73b4daec111f488d747cfe6388d9e634d569110e798e747d567f0d679b1eb231cd312e63c7c69c0e2eb7)
(k 7 12 0x8f0af31e3e4946b98f438188f14e63d0e2ec10917d8fb47d03a188fc0e96b705b94e7f608c12dd2e45d8ef31173ec8b9fc2449a2ac7990347e72fb10648c6ece9711f819f624636af5b82869b81b5c34d426b8d373a9c21da64b91739d1f3fadc49a467396eaf60a54698fb284e740c7d9ce819fc3ec81aad22af5b87f35c81a9c1a6fb39d1f3fadc75abd82172871726b1721748992c0d8f2f)))
(br 96
(br 105
(br 127
(k 5 8 0x20631a5c7535c469038c8eb50a1c50850a1dd681cbd13)
(br 115
(k 6 10 0x1090638fea13ac6c07d43aad09458ab9fc1c50c4c8d92d46ce69c8a32ae4e5549ea267d27aa13a52f170a8cf51e1bc8f4886b21c4bd3b43a3d8f03)
(br 107
(k 6 8 0x18e518a38ca4ca112623c7f21d424bd2788bac7d8632968783851ce52f8bcb49e91e25a87a78a7a1d8f03)
(k 7 10 0x40d2d27a97d54978fea124ee90752464610e37b2e2e44c8ba8ce955897d54978fea114293ba54e24c8714640d0eab47c1c978fb27f071471722e7dcbe5a4bc21e0e93a3c4a60e8b9fd4245c9791e9181adc8187d116a10a13a9ae5e41c24ccb3ec5d46286260b29b1ac7d24e1972f81a3c89a850ec7))))
(br 117
(k 7 11 0xaf0af91a2e28caf97b5c2bc3d95e6f6b98efb043a2e6140c9193c43a8dae26c8f0d64799648a1d8e8d03a8c2876587f538873fd5e21ce929caf6b8cb2329191965a6f2f2331312f8c91391913b691332d228763a8412f93a0719234a14388723337578e93fd4eab)
(br 129
(k 7 12 0x25e2556e31cb741d0f2916e1c4b745d4641c63d3caf11b1f43a5c5796e234b74388f91e8d0c2b751aac5389b6b843a0cab578ff2bcab29655adc8b9fecb488b735caf47e661af170c2b723e65aad461968f0d643996a111e8fa5d8f190ab5784bd172d922955b98e24d172ac4c9561ed172acc2b751bec21cab0dea311ec78c8a32ac579561bd47193880da48a1e9eab05f23e2e2450ec746851aad6ee7)
(br 141
(k 7 11 0xe90b783a2e18ef30b7aac5d472d079a2e97cb56e48d8e8d0a78f33f94697cb56e23d8e2dd5efb20e91897adcaf31df607f53913638c3579d66ea1117a88aaa4f1712797bce5a0af3f9d54218f172265bbcd1ae7)
(k 7 12 0x7f0ff2724e1964894ee73fe669716eaf09146942c714e52c93bed6e29cb722d277383a8f39fd144b64e9111f5ba2e7f91727af31d5cf334b92d2aae73ec939295ba855e951ce14349cfee725e5a0e730aacc74687f8fe4bccc5babc3f923270919b89b65b1d428718e5b92e2dd562dc48c9dce25a7da3eb731c47a3e4e82791f279eb9d1aa3)))))
(br 132
(br 81
(k 6 10 0x31c4ded6b73cc5b9de3bd0757b9c9716eab1de93a2e21cafaad1783b4c39cef69873bbc43a2ed3639944f9ce27d6e1de8197477c4473c958e8d)
(br 105
(k 7 11 0x8f25255a2eb70978bb2c20eaf6586d0daaf050cdcc62862e7f0c655a2e96942915ba542ccc723e22122b38381ff4b36ae436a5a18542af65846a445565a508fa29eab3ed1a611277d8cb7f8cb8bcf412d579b47f196918388d285ff4b5ba1c638c7838ef10eff06d43abc4393ec765881942972aa508839486d43abd6eb1)
(k 7 10 0x3bd1747b0c4bb2c3bc83cb4a1478445422ae5aef6592d06d95922a11964dd422c48da72957dca4245427da1c22250cf4da48aad6eaf16e799967d88f07f3bdce49df6f3142cb142142917dadd0e444f316e47a5c2dd9629ccb91877b2cb79ba843d9e65bbed62c7)))
(br 78
(k 7 10 0x22244447cb52e1e72d23479a8df628d137384bc644e62efb13226c8d51b9e06c71563a5f64688728c49dde7fc44e95463222f1b097d0d8e77c465aeb1038387b1ce53a668a39d461af0324eaf1454ce5e74946e75988f22e93a8c99206236362bd0383d4440ce759ce58e22e5590e31d63071666390731d6231c8f43c4439c43b1e222ae0e167398ba8e5ad3)
(br 105
(k 7 12 0x4e42526f97a972d023dff039e873a0623e4e21d5e59978af39d461cf397484b55f07146748af83b9e96b322e2bca1938938ffa1a4a97a1e0610f0327aafa525590343a2ea19c81966f83a1c8ba8c3ed0e3ee4e81a732f0c655881c1d0e41cfb9cd2e5ab7043ce542478a15b892a1c9c86b1ec8781cbc57a8d66c7)
(k 6 9 0x55b2c4b9427388728df64952d25b3955adc9c8e7a88fb39d5e1968796913057addf67391aa38db1c2acfb598cb24e8cba58632d8e31ca30ef57b2e5aeb))))))))
(br 78
(br 138
(br 97
(br 96
(k 7 13 0x63c7ce73bc6b89735d76951428c82552f1f39cef998d70d74aa5c77aecb62ac6b99ea1488f125cab39cfe2858f3d0cf6b91f4652e35de2558d712eff33cef31d424cd5729dcf1309347c838c88cacdce1fde21af193bc5d9276bd14c7043d7e3246e4e77a4542f7)
(k 7 11 0xc718e77a3e73d2c73a3f1307f789ce13eb38cbdc5d95e4b91778895abdce8f099579762bce74a8bb31cf10c72655ee78988ca7ca298ebb2e427caf47e32122af789ce997bc6c85a4e778fe1de874784bbfd27156ef75857c9cef5d8a12ec7dae58e42cef1fe8b9debb12e7fa2e77bac96942c79e87787b5da8480b9def11))
(br 85
(k 7 10 0x699d6991236b91d23a96a7c97b5dd6e9053a4493abd320ee48bbc1c65e4bd1f40b5d4611f48e3269b5dd2bb09777889a5c4e6267f738e774913404899139c9fc4e66e272e789b3c4f50689bbd461ac33e3ae94d8339d224ca151b3c899d251b9c74a9d2220423ea393880c9c508fb1d3f88103aa865f1d69b9c4ad1f44d466994528c9193bbc4894222d031dca19982a9a6a18ebfd0ec1)
(br 103
(k 7 10 0x9923ae91424ec16cfb1b26dcea311b3c9d235ce75184db9ca11f63a5cf1d6389389f84a3a6ba8de2b31112652e255f6265e2b90e71e2878488726e3a1ce7142c9b6b8e748835d2e9512e1fd3378a1d721268e8936bbc44d8934888ed7455272ef4387b24daea12263bd274883e9fc718e89a9eca5a4c22ed6a5a76816bb9d46c1)
(br 79
(k 7 11 0xa313b46546e704b676a39a89da8ce98ca0c4c92f1c44ee367d518fb23b1b74b4c0fe977b88b9ef1b7884c9e44cbdce91fe8bbecf1758979eeff04ad031751b5c28ce98b888cbdeeeb69acc3ecf1518639ee973ec4bd5ef14cae4639d617311172993a6461d2eb13274abcff2e6323fc5cc5df63ac9da8caf788ff2bda6bb)
(k 7 10 0x52c479d29b0a23ac6c51c04519d31d0b64994699069c750e6b9221327d037c64ef4ca4444e028ea1c4790e8bb5d46c111d638e95789126e2e2446b922c1136c72bcea24649c9c698917bbfc5198e789011d297cae321aca369abd32b3)))))
(br 146
(br 120
(k 6 11 0xa30cf4d90eab069aacf36b869a45ce122579aee70d739e6a69a7c8eb3d4609348a12e713534dae9f7bacc35caf558eb2bcd34faec93857c9e262149339c265223fabdeec3)
(br 105
(k 6 10 0x8e9224b5aeb30eb39cff35c6b91775bdd663fcaf5da7c3d81165ad77487b3a5763fd82ab0ca13639dae8da2842abc1eca398b5e5ab1)
(k 7 10 0x3dc810f731e4e4dac47b89b589143dd665d8d758a34638c730c5798e4dac42c5762c58e8d84846aecc375c8c4b57628d5e1828711796ba493a8dd6ab20e4794628a48bfd09256af0fe2668a49d2229c7f79b0dee132c342421e12b11ee9381d4993ca5b5b25a26cf3478dabd8ee7)))
(br 154
(br 96
(k 5 8 0x28de2d71ee176f74b8f7788c750b0c788eb28484a3af151b3c838eb7f875a8d9eab)
(br 93
(k 7 12 0x1a631d0715e99918d348d2f43843a0ed33ad097fac448cfb839fe3dcf134d0e3ed2d758a2a32973c4d357a7c8391b1ef19236838857b9e643cb52e4b4af7d9073dc79b1d4241cf778b0c2bc51b5de20e30728e1249dd6ab)
(br 99
(k 7 10 0x2124c89b67986b30876193e1ce7da14a3678e70e79cd0479284ea1e532af09f8da4646dce0f2a32026ba15a613e8ec6ea2202619ae851f65a3ec3eb9c43850a5a8da155e4b5aed39c823dcf1b0c335df691c1e12b1)
(k 7 12 0x3ed194b412741c465aeb14626c83abcd70af679ce23ef323ee76ba8de23fc51b9cd769825d62ff35dd624cff1e2424d73fceb4b9a69f0f16bbcc2be8a519e6e77bacc8388778893cb433d2f1b758830d78384fcee22973cc12e9f8da0e79c648d9e6e71e61e67f8dbc5eec3))))
(br 162
(br 105
(k 7 11 0x1eeb311746cf70a2a33a5663fd769f0d7839d23a5761134050eff60aac31c4fa5ef73fc7f92d6bc1cf61d5d2126d721d460f7223174fbac979267492f1bc9348d5b83b5c49a2241d1b91abc4f97683bfd0ab1)
(br 123
(k 7 10 0x42a5e2212f1122b0c1766195e6393936b11761ae8558a3452c851ae75a5c445febb11b3aabd3e12679b5c3aabc939d2ff5887110aa70bb60a8449e222ee0e4463679a0d871915e4ac4991a3fd3327599273cc57c6d86e7)
(k 7 12 0x51b3c7389339d224d896a32b16188cac473a6449dce7557b1c39e368388db9c58c8d8e1e62768d83c8d2d5d8a14b4cf2ac67a3583090cf465235882cd194f81553f195dc5c7da32ff1860832f86547ac58e08f5888f43aedfe2c59f278883fd568712d49d9ea36088ca46c7232d727c8c962ff07fac632cf1237faadd2eb)))
(k 7 12 0x30cb331caf24e69a32bb14e34d762ede6f11a678834dae14ef7619d65d2365a464e71ce61bdc74bac4b53e58b4cf1ac8c3186539173ce32f722e67a3645c8730ccf53bac6b976578c72bc8725ad758b4c3ad3e28d9e53986f1988578f761cb41264faccaf0f37bb0c69ac65a7d0b14194e898bb27d07136f37b87fa7da630de3310b32ede660c26ca85)))))
(k 0 0 0x0))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 e6 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [104, 124] [100, 106, 130, 118] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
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
