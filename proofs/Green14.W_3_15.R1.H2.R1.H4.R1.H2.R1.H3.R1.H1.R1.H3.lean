import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H1.R1.H3`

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

def rootR115 : Nat := 0x4080040000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000017f100000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val ∈ ([102, 122] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([104, 116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 124
(br 141
(br 98
(br 96
(br 140
(br 125
(k 6 9 0x2bc9712e4eadc4ad3315aaacbd160e72b4bd334baac5794d569762ecbf25e7fa56ab2eea2a9c42abcea931453a8b74197699)
(k 7 12 0x15b4dccb15a4fa8f1309f5589f698bf5d834e8e8328e9f2eeba99113a38832b50f979510eba8d34419475353e24cea45d16569a84cb4c458ad36aac4caec3a8da5d9a69fb58a3a0cad1a69f2eebaa709953899658995d91f23d0f11e8b558751526d156850ab88a2c1ee229909aaa5a6214995d9853e08f45aad5f33))
(br 130
(k 7 10 0x106eb11f44ccba8cccae88313a9f1d6ad2eea2a705596eeb4c90f132eb53849932eb7d8a714f0f23c3ba7c3ed523ed02af99ce45d9264dccb458932c49d53820d02a91434cc8340a5c9d15e41976937d8559771f19623c9f29da65dd1d3321)
(br 170
(k 7 12 0x1a655aae22dd687a9c156a936855aa4ea272ab3ebb432c438eaa71e6af498851b4771a6611e6b94f88f204750ea3689f42a9ca98ee7d2268b55ccc3e96b4c85dc8cf324e2e2c4ab25c931e641976997d80ee4595e933fd567d1a655a045d8ba9999c5455854e26ab45828a1cab1623fd56499d54e196938b8ab07555a5c2bcea937d91f51d3321)
(k 7 11 0x1522ecf35b887d3479d15211e71514e9990f76ce5560ab34ca742d34214f3ad90f3ce674522e5f48199c54b2abb214f994658af29d2611343ea63ba9c2bea63bccc87bb55632cab2929914e8b9f7452722acbb2bec2a4cce2a79))))
(br 88
(br 121
(k 7 13 0x11b453ec8b11e0fa9bad89f0fa9b2569ba3cefa2ad44d8afa3e662229b5a84ad292a32f49ad62622c15546c5e8a4a5159996a93778934cdf6af11e4fa6e7d89ba7d1616a8f094a5e8f5ac4c5abbd26c7041add3243d365151ec305265699a5f152668fcc489a3f29409290be3b9f67323e478be17e2ab52569b94997c352623c9f0e68d2569bad622ab)
(br 101
(k 7 11 0x4bc97c14999f7153fc22d4e31d1e3fc63a3d074709e478934bc4994eff23ce64bcef23d163bc30d1f4711e0eeb57f8a6ad5de9333cac29cf23bd16ad1da10a6145ced6394748c3accc88a0d169f09b242935a9861cd4e29a931272f48c24e2e5a94f31ad89318e515528f1193085b54a7c4f95239a9e670f)
(br 97
(k 7 12 0x27e8fa2c7dabc318af5b91e26f45266a2a43194c95b1fe5551f4513247c64eb4709325cee4187553841a2c5393c5b6427596a978f86714e484b53ba5dfe20ca7578830ce490f257d06eb2d51f2b1d61d71f23e8f45ab4226ab29246626634792b4d9132672b11143c7d061cc7915d0eb454caa54f0f)
(br 85
(k 7 12 0x22c991fe8508315e539cd0d4291f3fd324cc32a0a3cd950d4786b1dc992268f5acac1f4a73b489ad51e44c16a6389a3c7720ca7429574cc3c2056a4587d4c8774dd1320c4cd132da9d0a9f02f94f35444c631c8b418546aa47a2c23d0f9a9fe79b29510fb29eb2798690f31d3313329d0a40d453ead)
(k 6 8 0x19cfab516a8b0ea3b43ead56eaf1064bd1620d5e1474fcff4ba0d8efb12647899a3d5a116ad11e53c3d6eeb)))))
(br 64
(br 85
(br 143
(k 6 12 0x52c279ff3516a21e8d2d4a7390aca34b59cc449987fa5735155234da7598f397d8eb6188513e899728f2b56b510ff1f76d468712660a5a9392144587324c41a2c977d986711fe99aac848796b31)
(br 153
(k 7 9 0x1e6aabed1315a95bfc292a2b2e2212e3bb2e630f10641c79bec9ba0ce21ad0aaf0992b537418b9838ad26aafc46262a497215969f20e898566228b9b8831c48baa95f3fc88a725aabe5644531222989c61e57c88cdde68f)
(k 7 12 0x21e7d839a7d361e7371da5ad0d1e23c9f6588317c95906ff2229c88398c3c34d36659069fad90c4c539456d621f4326ef38b879afc9cabdf627c94a635513e57ce490a6a9cc3dda21e5691779a3c446269f5a9ac2d43b66e7dabcbf16a2bc5ad45f72f9c8851da44d6a8f0857d88f5aabc4456aff9589bc5c95ad48babcbf1f65acbde611eeb113479feb5568a2c4417d6b390cb5aa2f3126a9cbb61e93)))
(br 90
(k 7 11 0x19630ccba8a5c32cc34b842a4d5e2dcc34c86594761a5c6988f61a6432d0e3bd322be0a939c99c6588f6188f1a69932d270f1f625e8fa89398888f5488f11eb70f6bf4cbcc56d865b85fa65163acc3479311962e8cb2bcc608ac332d0e82ce4979de47c8f618676597e1f72f57d4526ad2529c84ce529317e7ba89494e45fa27458887b077a276f4790c79a4da69f)
(br 86
(k 5 7 0x15efb22a30c9abeea2132cb30e62511f645c2fcaf49beea30505747c6904dd466a98d6d8679)
(br 87
(k 6 9 0x24df65cd54619e43be2e15149a66f37da3424e2e998f32721b5e6931e7337dcbc30cfb22f31aa8c33c8f31495153717088a6a9ca4de6fb46d6c3c8d320d1aed)
(k 7 10 0x3b4d331c79876a5d969f09ca0dd60f6993ade63cc936383ce229f3b44188f43d364cd3e996984b936831f643e2e26c754ca4c8895b4ca7d96272651390eb314c9e4419961d4832fa3e5fa1f5561aa479883275053cdf62758610f9887dcbe435510f20d2197c1532b7)))))
(br 136
(br 76
(k 7 13 0x6584fb4d4e32cfb3cd6e4cd3922c28a7ca6a724589cccd214fdcd562fc4da3e26d1f5398c4d86353a7d768d030853986630fa690f1f6c0d1c4f97629e1f33a2c649f99611f4d8ee47cac2eab45591369a7c5c88722d96bba683b847b4d3e61a482f91e5fbcc4d916bb1363cd7e89a7e8a1de72b5)
(k 7 12 0x1194d85355195c6556fb232a7274a6956b51565d9960e679aac559364baec79976af17679b1df60cb4f977457689f22627e6ef312b32c7b28d356a4ad0f27cad8ee3d8e2bb53a341d4f314d3aa7c11e8b999f6ab21e79b0cca19629ca29f0c395a1e8725687aaca884fb2e8a758c898a4c56a1c8f1f56aa9))
(br 144
(br 76
(k 7 11 0x48cb73b51b3914b2dd5648c933b4ab5ad941771f4996ea390f27cbb5a9531365b85f9d49f539725dd1e335d0bb29cbf3a8538cb29d76ed16e5392b5dd1d1a43c9f2ec95a6e89d1d6b451760ce5dc7c7117e779776b49897cce4615697ca56e297294cdfe2265f0ea930bb2f9271919669cbe8f55)
(k 7 10 0xcb4fa32bb0c3478e222e28a4d0aaf1f66184e4c69b27dda3b6523ecc382adc3a8ab24c9f9c823c967f9daab1171d6aa32e0a9338aa4308ea3eca714e41468fb2d50a45c5b9262565da3556fb20a08575a0cbb46a9ce2b9))
(br 152
(br 76
(k 7 11 0xc334c6993ea716a4faec569a661856a2d7e5d87513663538bb34c73144ad9853f23232196ab2eca73c8d35a847dd6879e4e20e63c96a7721ea928a4c1d6399dca28c8addad1a1ac732b6659de775aadc19c83558b54f8ef27d76ed)
(k 7 10 0x32d368d0cb28a4c30ced4dadc2d5263b51722ef3468f34598eaf0bb21ecb2d5261dc8f61ab41866606577996bb8b9da9f0ad2885a944999c5561ec87144919d5862aa45c8a7109f43d9621ec321e3a8e2a75694526a9))
(k 7 12 0x51535186499054cce414666498998f3759e43cd6e5da3533150b711a4656e9b22e0bb1999a7d123cc699e631d3365a7d521e661adc61ab41e6fb499860f349bed17469163ed8eaf02bc75aadf62ed4e8d9aae412d33459da116229053acd5864d4455142be6b3323e47bacc749aa4e351)))))))
(br 118
(br 101
(br 79
(br 96
(k 5 8 0x1729121479065519764d52d5cbbc4297d4b4830ab40d548e2ec832c91ed3)
(k 7 11 0xbd2044456e5d9569914731c65319261e4a6c648cb1d7a1651950cc75d88d444a71ad569108d265020ba32d54498d64ca3535037d44ba4ccb42a25d266863591f1948850d228d28e99a8628e99a3d231988ae48a8ef98857cc65d9a82e8fa9b106b7968a6a2291214ca12250d3175a6c9aa62ef3c830a642e911534ca910bad4686989e447a1632b1))
(br 93
(k 7 12 0xd398838a8c99a18a188e53a440d50e51ac49da66321265ba445b8a78ca6448ac49e2c48ca64bf3f11934c41add3213538d544fdf719518c108b18df69153bfc262914d846522bd18e8d51851cc49711a246a6b74c86b26b43146499064dcc562ef)
(br 72
(br 83
(k 6 9 0xb73e9197d8d3248aa9f45896f313ece72f16e69a323aca334c922c498adce73f156468aa9cd6e3ee32ff232698264e669d4d6e8f)
(k 7 12 0xe2930d61c46b8caf44a535aa86b0ea358869924e3223c934dae4135a60d6ef4b8bd11e994d89b1214c532ef49ad423c4591e992268e12f57cc69b11623cc6992185c8fa9949adc22d6e11932bbc3ea35461dc6f132ef067a3a3d364648d2dc7d8fb2f3fc8b932ef49ac418e869d8d39986334cd61c4b718c49cac8c838a726ba1b1dfeab))
(k 7 12 0x1362651e30d2eb51214486115d32b72ac26c8f39847a6516b1069ce521272699de815a8935c89b08bd4d1e935899c639461a6c1538c1102609b4a31024d582ff559d41169694790a656e3044caf54614663bfd5650c979df311de33a3c2349b39875a65164fd2f3fc8f26c63a34328faef51d544dd1d6283))))
(br 83
(br 105
(k 7 10 0x264911224cb042bd322aa64cfc42a270f3bd826b0c62dc999089593589add22264918889f8ef3710a9acac48b25827d1524c8c3324e228d220734e471a9cad13609370b5a68b59ccae228f0bb4c8b528d922ec3b8c64fa462331)
(br 93
(k 6 10 0x919469112226491aa8ff1ff539595328d238c9ac95a4296838bfcaf9c93608b7fce56e10a4ccfe320519f9fe712466afb0b728d2a46851a34e213e85106b727e77a8d2213e8d2dd192a651bbd3331)
(br 97
(k 7 9 0xe2a907d12e7154b0426c632dd626087b2dc5567e57a3ec154a0c2c496a72a9aa80c67da9cd6262c49ab05119584ad4c518e288aa49693b8ca6ab11214d52d4e552c18fc3c1f5620e6519c52a23e4b8e647d46710a3388da3eb0552c9)
(br 85
(k 6 10 0xc10909d71f27a0c898950979a98c8b7f8c118c9da2c1b65625cc6464b745d3427d4e3e910c1b19371833589a7c47c8fc667654e7210ab10e231b066b0f)
(k 7 14 0x1f5552aa83324182a94983a8dac141858a3cc164bec9691a2c506234ef4d458c661e22592a3122498fa192489f5162268f19248bfdf627e1332b87a4c4d61f137588b3bd3f08ccbe9aa29f68f8a2a3447e9a65989319c898899239b49888e458c65d1f431a5265aaa4425a9cd6cfa4e448cd6aa4fe3f0f044ce436cd448cc4c65eb2546b7)))))
(br 92
(br 93
(k 6 9 0xaaa645549b3bd321df2d60cac9a95196a470713e1dc5f27e0e0e24cc3c2d48d48a7d361824a5229f25a5a9329377d0c2be5a2447f9c66a4fc1b6aaa6a6632fb)
(br 85
(k 6 10 0x1374cd5f5f3fd1f0fbaa875479558fa444b96a2d51e2669713288982732d63f2b12b889331233b8c90747c5898343968389ce6b0f0b1a6848ca52d04d48c6532162464eb4d516224b5829f)
(br 99
(k 6 11 0x51d1f4d88d4b42c49196a6a51d1f1926f1141bec1fe6b19444c3c9f20c24d3347b268626a96d549ab25f63252908958955535231905525d632d4463ea3)
(k 7 9 0x40a227b19223e324d4efaaa8c8c992fb21e4468a19d4347c9348831a4493097488afa2a0df60f6fb0863d8d7132264789f2be9ba3cd67312b3ecc6948fb24532937589a90fa1c6424483b184cd0e1f2d11247d0610c933ec94c7d23550fb1071f48b2546b7))))
(br 77
(br 93
(k 6 8 0x612c44645987859286b74fa444890656c83269214aa6418c77272aacac9aa5a908912667343879c4489325189ca65a615348adc852729da64b22d4c72c48ba444896a54d3b39a6662ef)
(br 87
(k 6 10 0x3e92147c4c204c63d881aa89cc44fa98d6c898ef4de7226b1387898bbc5acdca2a6b136495c2644ca06722aaa3c4d3e44e1e1848122a51ac5926b1324d52f899f618e752ad172666e93)
(br 91
(br 72
(k 6 10 0x512ac41b1c89d1c4f9438791e7790c43d073ecefa99468995c25546898bd2585d16b4d14498af4388b226a66a620c4a939195dea3253133186d55c7c0ce19eaa6d31e3e1214463e6d1de1e4f9de93)
(k 7 10 0x9f4e49c8da41939af8835ec848ca8a2367220d2b98828af487cae421064fc542d69a9ccae229910f3bc9f20cfa20d0f288891f48331915059398ef45cad32b107d588b1319312243eac42d6a29528875a257ac9))
(k 7 12 0x24c8924498b24ada8e49a7c23c9a4a9de484b2489474fa64489131c51e21e7727c8f0918c9373bd6a574caf424d1e5186493f4324d6a0c938922a35eb1c2d45a8b564ac51e192b531c1c592a38f844ad451a2251c9cc7ce2a912d3197a95ac61ec304e48363a450a4c95326b131454e6b649cac6386b24cef43091429331f8781e56216522b54784a8ca2c88523f1126a4499226134554cac53eab))))
(k 5 7 0x16343c9aa628fa44af14624ca35a90f57b4c4f8f61c4913589aa4521a18c90b528e9ab2a6662bb)))))
(br 93
(br 143
(br 83
(br 153
(k 6 10 0x1fe9928c9690a0ec31cb547511925691a12ac112a8d3249caa2ab38cd4ac911a889909931a26a610a568e260d6535326771913b6091a648c15e890bfd32ef)
(k 7 10 0x4d5390993248d77cec4388d5fcfc2349e29aa3a64e628e739096b6327e27828adce62dc99318608bd44adc5fa66424fd3b2bb354b61e13144922244e6b75ad4c13261988998889c9c5820514a9c44ab0496a6642c30b5194c61228898e7218e6a0771bd6ec39f8649c48d1dc639d8bf119236b22a31964ced2d4c42fc8d368c916ec141cd6a6a3))
(br 92
(k 7 12 0x1deff1114b6a24ee3291162232c9518ef0e260cd51949919174c14f98428e5241555236430913346a421473f2a6236b3338c933162c79684e92a8725d2104f3fcc6a317e558874a8951bc9731a44244ad41946c79abec58a525564212251d267fd54519234d8c851d3e912a6a3c865a99042cb6a21de999094d05d48d4622b5)
(br 95
(k 5 10 0x2541267120d3a4ab041264394d4c427cd55671255f6912d4484a33889d4850609e933fd2a99)
(br 86
(k 7 12 0x244531161165aa450e6b1623052616eb5489dc1dd229b1824cd624cd314453222c8ca64a8ad522244b516261b1eda5f1863ed222ad0930d4624c8b232a8a1c4993a24d56779989722cb72acc3639c4182489dc989624898c922c44c89948a2c46522634e8609dcb75585ba442e8c31225d444c62456eb163a0c7da12305864453216e915aa5449894c248accd6224532ef)
(k 7 12 0x27c4996e64c245350ab50ff5ba644c9060b151c2451891485e6b50de49a65de1bcc738851c24c322228c9124a64448bd266622662222498a656224cf348ad6b6244850630872f58f5341946fb16244b0c262b7445464ed479087348a66321c4a316b310fb38c8428ce288b244c5215ba229917a3ed6e4fa452a9b)))))
(br 125
(br 95
(k 7 9 0xe2a326c4d90e9509a9c522ab09d254ad8c9361169d18251a429526a5264e2ad1636a44e29312351e320551c6468b939154da644e535888f34887332c1b4e2f322e7fa6a1bccb638951e67164a8ea22bf391c42471965851d45394fd2738a462a8d)
(br 127
(k 6 10 0x163354649082acc7519688928d478c82b4a331a4c2c50a8d2ae6ab90a3a88a3cb6324e56e9ab2c4ad5341911484c632c8528ea220c6322d2d4ad6e2452110aa3caca3cb63228d212e455a466aa7)
(br 87
(k 6 8 0x2622566b5117a4c8995392a192469b5734512a5e962214c153879a35732114e4a95157ca74688d15b3548d5314e11b354ad7e3333)
(k 7 14 0x399862648cac4232a3a8ae42466a54632ad438c310f3510e8d5389aa3291234990bfc650e39ac4468a339826a714654751438a3135466a29193ae4a8986244c39a89193893264912a25452287112c38cab443a6a56473112c38ca9c5ca4224f152992122aa38c8b914638a4499a2a6cde2c49913224e8cac52e08531d450e4cc216a2912d49549ae44c87161a9c5a8b5245925886d25485499154ca6cbf3f))))
(br 134
(k 7 11 0x6187a642dd6a4c8b7538b732c8513653a653e2644cc657e910a73a9e62d4a2c6533111095c8991329143c4cad53627c8b136b565ac41368c93ecb3bd6226d2746465a7c4ca4e8cafc4c92d8bbbd231520e2d53628d4e31cb577851cb50929cb55c8ef1964f91777a8c4993e77b1c22536b55884fb2cef15a55afc558a99456ea71de5f8a72fe0a5ead426d3e5f8a32fa6f24e9377c5d2351)
(br 152
(br 153
(k 6 10 0x4643267e192872bc14d0b2baf9118c85593e46a149186d27e2237a65a6a7087d0c88d7d1a43e320dea710e37a649f69b2c5e8b1ac917498bd13e234de9110a37a64c9538933252aef)
(k 7 10 0x4d4b748992a716e64877b2676b530c58832ac4c951889196b15a8ef17acb2fd8f0917a4684d996b10a77797e912e8a72fca9a86cb0732f52258bbcde13e57a6cbf11a54d36cb16232c9b48bbd2616a6386f489469b0a338afc0de5f9c546a764c5c488b7618b75a824d236594e8d12232c954985fd0e469b0a31369149bbe2e1de991deb1162b50ef44b1e1329))
(br 161
(k 7 12 0xb543c61a1f0713e4462e5a83bc3c9f83ae46392131d86245322c45bd456a13321292ad972b5379090734890ab505756591a4572994f91925a90a561e9b094a42485371742490a1217e22b59f85aa6e1e02f98527332224849098f294dc5c4490a4ca0a3cc253ecb1639996a24c3797d55527218b933163291294d5724ac8612ef14b4842e4ad498994dca62e0aaa651b2111ac78488d15a910b994a656abf)
(br 170
(br 53
(k 7 12 0x8b9c44b51987a2e7fa444c9194d52242b0443d6a8b877569172d47fa65722e4991194d5fe910b7a99a699b054f2b0be424e228d5a1c490a6434d0ac1136698ab9aa454f070b74d5199f8b72642c6668d87860933192dc99a353e14e4cd75fecb053c649b4888b247194c8539c4b911751a4494a2a7fa651abf11a2e446a6d6222a4f992a72d5170c9539173fd7333488be9bc94adc99bfd32ef)
(br 35
(k 7 10 0x2245ca14998ab2b445cdaa70c39a92d8ba8ea2711722dcd33bd33030b2e33474cc84232b95ad3219677a4c5cb4d6a4ac9f22c69aa35d27e4ed3577a5779538a732cb1a469b146ef8b845c9f42a6aa712634d1931c8cae53ecb126265722654e24d5aef99a444986d4589f0d34fa9d0a4cc99c5c27d0a18c9f378759aa9d2210a26a9c4ce3277ae532c1)
(k 7 12 0x16a4cae43b96f071224693209145ac448a655aef21e5a90f619518b9212a22f906b10be912a27110f2d56227d235b8389922e5aac49686f8ba45de9b1726084b56eb545d2208d30ccc91c5c1dca69bd36b5589330df4728a69a332316aff25a94add32cb11a08d37a47172d52206f48a6d193bd32bf)))
(br 53
(br 179
(k 7 11 0x1c4699369aa449aa5ac116e469173fea22dd6acb0a79a93584ab28b84ca4499932c196bbc146ef1329b4887994657cef4ca44849c51abf26a425175184dcb44dad44dc25a634c4abbe67070b9998aec8d7e28c9f132429ccaec8c9193e39ccd4f190af085a8bfd4e5a8af8b8b515ea769815ed34284f95ec19aa9c69a329aae6672b)
(k 7 11 0x13518496b0496a6a9113226522132914451abf0912c5114696e265a6cb02d62a96a65224a5620ea489332d60bbc60922304994f97e4cca72a6a3a767fa6596182a71933329a9977c6429d1a4a546234264c953bbe6626c4d67ea769c1c4d54e264b515e7fa9ea6156c110e5596eb516e88a65a643cff0c153d7c1ccaf53c644293253a342154e57b4c3250a4c8b960bbe672b))
(k 7 11 0xc316ab91463b96e2345a932d35cc1c948b52665a23692266631327b1cd194a8b71466f1ed5aef1624b496c5d228c8a334cadc8c2fb0e0e1ccb52a6a8c5c87b0e569b2121dd6a21c9f998a8ccd09037d4d234dc5c2a26f2dd2225296a6d62b5a486395b2c3987b5184c9c4c10a348d1a27d6a26d3291a4a32bf))))))))
(br 83
(br 143
(br 97
(k 7 12 0x369c4b72a42227190a5c388c154bac60a329a919182a9136305521dce297908712a5d62a4c1519d44a8b1318ab1464ca55362642247a12b3524ceaa316590a5a9a89d9cb0552304955b88529a5ea24448b728d62608f45497a832a6a68a93066aa39d6330f2224b45898335a98439191452688aa5d618c9b0ea44aa4609131951ab460860cd6a64452e12a75152870308db5131a2546c9)
(br 85
(k 7 11 0x222eb0ea48a5c4790b5115149825d0fafd355188a6c608a6c45224450f41911a98256b1a450f39d35260e6b13049344667190e22a23ba142349e4f8c6915c84fa3c879164fa1431ab56229a750ee544da1de667160cd41ce1eb7)
(k 7 13 0x21eb70c12b456a4c1b5924190548add16fb099898c141bac1d4e220d7a24454a0d32153390da4589d93ec69ca451a2f45457a8d1164e51a27e835488b4d9d5924e4aacfc23331a684c8d27720a1969a8b18eaa4a49918e729fa4431830a357ac92a60fa9b9fc3d6ea3)))
(br 138
(br 72
(k 7 11 0x3bc8d0c65493e15b194c91acb11aab2d644d1e3aca344e1a57d2d4ddf6b71d62a48d1328bbbc7790d97a7eb75187da2224c8da8aa411d83190e6b7659bc46919549de3ad0d1494a6ca7d2be7fbed6eb11162dc99398891b8b71ce7e4b82727d77a7eb71325b91764afd469b)
(br 96
(k 7 12 0x18ca93bc4199273091aa59616f2d4ddf626eaf6196c27d1965820cfaa92dd864ac8f1553786f1dd066493f6b5e5a6464af8a99f95e8312ac97dd14659f61f48f0afa9d54fb8c9de11f4755454a0c9f325a7330588d30fab74cd55063bc2ec655a2b47d8eaa90fb38a5592a3)
(br 88
(k 6 9 0x8b152736584da648f61d1c549de3ad1e5b84da2cef27eb751a0c26c3eaa5961d67d5ba7c232632a5462256ec912e3bd333ad1618c9b3bd46ad)
(k 7 10 0x13e890895188947b2448d1a5f86994649d55522fc869f69c8b714675af6aaa9419555343ee6675a655a28c2dd528316e55ab423da622f372128bd549ba3d464ad3728df6c9a89c43c96e6988327d1a30cd313e8f272fb0e32b5488d12b3734c69a3ca2aa215f51a3495a4bed9311))))
(br 148
(br 72
(k 6 9 0x116524e698adcd308f9a9fe554b5698a934d1965ccc469a632cd32ae6a1ccab34ca35b877a4ca690b3517f470eb47851d14fab789831a5c2dce6cb0efaaa8dff7914626cef49a4717)
(k 7 12 0x5d2146b1062e53e8f28e2a51e2a4fa20c2deaea3a7e260fa4f8ea9caa44690ab928e3bc51afd064fa66aa2244da648595c841465baa45ba65062a45ba653e16e5156cc430dfe32c47b0e8e28cb716e779ac5b8b72a4ef519f4318a9458a9839de3ae56a3a3d0605b659568b1135bbad3e0b68b28d5ab1))
(br 153
(br 105
(br 100
(k 6 7 0x131075358439c48998a8c448c2254a93893b21d222be63256871d6228f0329bcc64f88f12e439f55254d2ac1)
(k 7 11 0x61d1ea2710a35497251d554cc848c9524ad731106f23e8e23cef95837a64852a6aac108f5489961849a568f212a888f26643555c86f23cef60a0c44e5e0c66f222ab4792b1825cd567e44dde911224644c8853e95947cae222ac48a1c46932af132c39892b226992ac18d1e8987d23e56c360c3c5591e23d829f))
(br 119
(k 3 4 0xb9264c121eb1)
(br 140
(k 7 9 0x2b43697a31c3c368c63a97ac912b479114f89f0e27387aac3ae562567d9f95b44c30a232b578a9a232b87b0c27d8213f5543cd62be9dc3e622449f0e72b2570f47b2c49832ac5224fc6f5695620a5e89acaebe8320a4cab42a6be1c4c15eb255efb)
(br 84
(k 6 10 0x7306d438e2568f61d5828315a3a9322b60a9314644c9ab04b115541a572110f113e864d7e62c325e4452b9f89322298ac52230c931bd5a23d3e2341bd86518992c4e67d2568f4c61ecb)
(k 7 11 0x95a1d0508f45ac443916c90c94a92b47877aab0c5661e12eff7d87f9628baaaac5c9621d5921134ad822b489255928f1827d618478fa17275aab0447a1eb15598c23d927d996558449622c458cc592a317a4e962ab162cbaf822f310c68f38b24225060e28328c7b24d92fb11e4f9feab1224fb2ea28d)))))
(k 6 10 0x8b2bc97bec399164ac9ac4d3eeb04fc4c937589f126ff2268f45811e3ede4fb31a445e4fb3187d3ed527539b2c908991824c9d55213247c657a1f697224898e6579f48790f6495e4ba3cc6c3)))))
(br 88
(br 101
(br 153
(br 119
(k 5 7 0x31c126872af3baa8994eec68b2464985be46656085e9bec6a3)
(k 7 11 0xa321e9327c95849946614f86187a3c43d265546f0593bc3d4618f5f51d2b111a295f96a129aa330f479c431cbe146831635191749a44de107554ad1e0eec707717d8eab08caf4dea30e65189363a3e1e8d0959224f3b93f31cbe20c24e8e1947daaa44de1266f0915192677878831dc20d8e4586551a227d4f89f24441b1c1947d4f84d19523552af2b12644cb644d4639c3d1ea9))
(br 163
(k 7 12 0x2a52d16e4b53eeb0912f43e9dd362a5194796e730ab9230d378912f889dfd3e7f9232323cc4d1e8b0b750c8994344cc64449939aa51e43c3b8732f8de22d1e9108f3199d360be53529264de9129a94a0a6749ad43fd1643d363fd0f0ff3ba652616a8b0b54d99d1ec31160993b86337a452624441b1d1efb)
(k 7 11 0x2ddfe911fe126458ceff958a356b0c7786b24c1954663d6d3e22cc71dea356c24568ad4984cbbc77ab428e869f91c5ca49119590d554ff23d861499ba7c2dd239bd561213f2f8ad3791e24d3e9b13ea904fd164619d26ef8b8ff4fc5bcddf715)))
(br 77
(br 97
(k 6 11 0x28ead9474b94721a37d6cce9084ca2c675a864d6d473f1474ba4225c49945a399d6a1e664dbd468f43c4b8978788b5a85a95a64d6c43cc938c65471f)
(br 87
(k 6 9 0x4ac28a96bcd5d4ca121e47d0fb135ad1c9593e09377bce2e2b6f313f7db25461e42ca244f9137989f5b84fde74d779f56b15)
(k 7 10 0xef242414f348c7c45946958eb1e6a38a87d4648cc7c4bd198fdad229925f091194789128e3e28c48d1e5efb0ee4591a0b2731dd2225e631328b449053cd1322b49077878de4fd6c4569aef3ead44995a4c96a879154348886749ad51e16a8f2b4994f84c61f0913153622991322449f88ad63eab)))
(br 86
(br 97
(k 6 8 0x20ca31828f1265191f9a86f0775184f63c7ea2710c77d8c74181c63e7fa8cee47cc110a44d44639e51f1913a23d16b7)
(k 7 10 0xef3ac7f91e2328f31bec8f88c91999bae263fc31a328f7d88accdde8b23e4ccfb8c8fb1f71f23e99c4cc63ec50e12a8ccc3eea284c7ce24253377a8c4b8838488f47cef459d63ac2458e83113479fe44c8331e3e8b7dadc23e79b286b2131f4cd3e1338cc4425df623e673523f0d119889334266a9f3193322c8fc34e2ab))
(k 7 11 0x4cc81479de3cdf69311e7988512da39478ca3df610977bcd26c725251c93a29d64de12324912048f95e63a0df6b709b9f647c64ef999171927dc7c43cf326ac93884f98447c8f31b263216537d551977ccd8e47c8fc2441bed6ea320e4788523e710e68d848a323e9712b38abc388c68f7d88fa34933fd32ab))))
(br 78
(br 143
(k 7 12 0xf3a8bed228b25679a1e0c689a324abed229b1224a85763296a6572a30915b909106fb5c9093ec48a2d5ac70c754df62c2489827d0be6095148a2c9956aac83a264195d21d324d42f4e649d1c4844aa466af31e65590f397d8c71829ca8e12bf2322232b2f52e4e44a9572115255c461e2dd8e5187126479baca35f827a2a811d6232715187163d443ca331125a8cb055ac3)
(br 153
(k 7 10 0x30af43ccc251abc519517d98e4ad133ec8486397cfa3fce34313f195591322218f11a1a0c60a3d86ad1e61272b3cdf623ca19dea33cc51cf346bed8e43cf308f49984969e64b95e243054b51947a65a6b9)
(k 7 11 0x26b13157431e6610af4d9055691315651d0d7e811e62fd22146bf9184ad36af2b479afd022bcad2e4a1afd271728695a265f8c231ca30de9b16e56afd02c309b3bc49849bbc4fa354679afe2e2fc44cf35faac2b6262fde6c70812fd1aa38488ca0c9b102bf1828f6186f16e8f0815198eaf27e9ba7215f5196ab493947968b7071489468d9cafdf715)))
(br 73
(br 138
(br 96
(k 5 7 0x192a30ab48c644cadc24546698830ff7d9d552cb15e51864a8e4e0eac3149554ea55cce32ad)
(br 72
(k 6 10 0x2dc11347cbe77ad4fb5bab48b9565696e2a33f2a26f3fc45cc7a4aa2ef5ab2ca48f3266f22a27118e9b12751bbe2e2ac93a8c468ad2ace25ba2df6bf)
(br 136
(k 6 9 0x57a6e9b32c2666ebf17e4c9f42bcb5959172aca922ec916a999ba3c2fcaf4d856b0ccb2bd524dd6efb0ad5b8b718e714d85ac9e9a254a92b42b50e558bf79ad6a31f)
(k 7 10 0x192b513665aa4658f35b97e3ad5a09cb2d8f0908f65ccc65bed5215a64a8c54b1c578cb5495b1717e4a9522acbf2bd5afba89c45a8c72bd361e6b55f8ef0773ed6e5264e77ad55a15e5ba6c4a87796ef35aafc7d8c3758c33ed55325460ce952ac5b8f345dde5d5aab6a281))))
(br 143
(br 95
(k 6 8 0xb50b75aa445b891568914ca2cc7091558ea56d3f2d5e63ccc9244ae15a8130446a448293f799c4da3cc38a4532a3)
(k 7 12 0x1869a652444f99248ad4464c951a122156ab904da44232b948d7532132448c748a5e9b1e6955a860a7cc92b451db61228c64922b50b94889156c1422e6ead891a3bcc2d55a48a65f6b718e54c3ec279dd52eb0e2a30812fa2d5ac3033a64915a848ad58e2333144416f515aa04459515aa44544e28cb055a04f4392f33424aaa6490891a8ad572ab))
(br 72
(k 6 10 0x10ac7899deb9172569decb1434da26132ff6597eb50224ad9889f1beaaa913e9b1325455aef658cb146ef26d7f17)
(br 64
(k 6 9 0x15e63a2e61a6c5553123d523fd6acb0a34c85bbcd6abf047bcd6a8b8a3d0ca3d56124acf34292b08f82bcc84a43554cae43be662aaef518a924e3badd6aad)
(k 7 11 0x2b465aa432cbf3ca12991522fd320eb092142feaa995cc8426c41b2d5244d5550c4d99c834c8b52b477996a917e77a6662510f35a8f32dc9b131a6883b0b2d52136af2fc2d536670b77797ef316e834c865aa4af1de79a8d0945cb512b57a1495945a18bfaaa657261)))))
(br 143
(k 7 11 0x9f75ab43ed7a5a90a9b0ff424fb5c91a2b2fb1f6b964a8c2424899ca3a5c56b1d06254fb12a8b79951484244b5a8cbc22e42950958984bc849131d06fb0972428b4abcd362648c92a638b5265de1844ca042ea46f29b079992637d932b951adc4b98e43cc7548f33256a204711e6953254611ea311ec723295cc55ac3)
(k 6 11 0x5ab25362f5960ae9b32c79abe4e5fefb5ba440b589946c730c325465aabc44d378498657c63abdf6b74d84faf448ad47dadd96038bed92a31394dc8f7db1ccb1e62bdf6b730d5b51)))))))))
(br 117
(br 136
(br 92
(br 143
(k 7 13 0x50428cc17694f3d14f3511931cbb4e82eebb1960ccc2468207727d33414e876d34499563b55d4fd05832709f26cbb4189b09d679328319e4ca4cce2d431a66861225a93e589274d2654626c379dc4990626536cf132bf79cfc1fd8224c990fe4c87f34a7d3a256fb09b679bca73282ad4f3514f3d46c8426d9e2357601c68264a448d79aec4991e4db3cde2568f28df633cbb5a88f28d4f51)
(br 118
(k 7 8 0x33df74743c51c9f899472edf73309f54a3227ea2a7c4f932bba1c8ca7a26478a0b0460d1420e8e2548d26d7751a1c9c3053fa68cf2dc93a668f3eeea13e7b32c288c6b713e4994b1649b3d8b547b3ea32b)
(k 7 13 0x12313e8684fa351f2b0cb4694e29e8eb12428b9439185a9434cafe4e16b43436562a32b7daec479f65583fa7d963ec4cb4d3a32d430be23299378fefb5d8fb23d4f3314387a2e141465325456b439392f11f33035d1cf3a0c841414653e992d686868f30b5a8b251f278982cb414c94e5a9ac465325396a8f2a30d95826e8f2f24227e8324ea32b11e08e479fe861549d144c99a92b8cccdf6cf)))
(br 83
(k 7 13 0x4cc899f491cc441976fb22e32e6629ec12de46d7139899193048b34e4622ed799a5635c568c16b9a72344c30cf219582459a72b06526679235af171824ada70fa9a3c19f139a89f2333f1524fcf646226d330c7daee662dc61a3e562ecc323c9fa8e3e9d24216287cc62e27c8f3ec23e326bc5e6611b3313911b333c871459825323e3eab22e91838c7e724ad2326a186538c91951c7e7f0d)
(br 101
(k 7 12 0x97a66a907f54a3cc71822656e18e915abb44c5334c89fa569986899c5d8ebb1314cdae79a1e1e68d22f3f4cc09346b5e2e08d9ec8c46cc53379d150245c91a573f869232a71726291bcc5462b2b08d22e619e67b0f11715279305ae57d5179ccd1e263171f68b9e7334bd8eb1)
(br 95
(k 7 12 0x5698d5328c9c840932a36bbb420e9e13a995d8ab09dada8c9f93e2d4c7436784c4d7ada8c4c6725d840956996bd4c2d4c1a48b523cab275322a49d2acc741d0ddb271f653cfb4e84ca75760ae41aa45a9392d51e286bb4ea65db23145938992768e4849ccbc274c62744cc347d1da8f4fc9d9f1307f7984ab3c9ca661a2b58e146a1b5c264e241a2739176f355867838d05334704fd0e4220c999fbcd3b1f)
(br 107
(k 7 13 0x28cb72ec41ac40e2a4a6c4cde68358a0415223532ed5b917264932a271075a89824f84fcce320eb510fac1648baa6c9f3cd244fa0d628f0b724e20e7e995d9172a213293132833cc9c26cf2232993ed073f58c342b653d27277691724e998832563e995d8479063eced38d4449d1f7694554e2e6713d8f8fb45e5e1e7173b64e54d171069f999e562ab)
(br 77
(k 7 9 0x1635449d16a56b1c31e3e4ad1f7dc5444d1e49d1f558b52a58e4ac87a5689a456eed044df6c756b3c5a9f643c9f7689914589c5c31bed9e22aad063a1c3c93a3e47e2ef310f49e869f55ac47d89f24ecf1f695cfc5a9331f868fb47d8e23f17286ed19e8fbed3abb)
(k 7 11 0x4e55193b3c22ac3478bb11e30d06cf86cac4cd6207d5598e1fd1947ccc4e98e5461a3049d13b6516b5147c9d9f1312b0fe4e98f3f5d83faac47a26c799a2a54499a724bea27f227350c799c659efb0b12ec20ea2c3868419f499132bb08b2068220e6ac34e8b108b5888b4c88b31c9c3b8be899067f26a8aa72272fb30c8ba89c493a6719558710a613a631c4559fd1713091299334791661a0d8f1f)))))))
(br 96
(br 140
(br 143
(k 5 6 0x2fc96a8c2e499ab526ab0995c95661d0c9b92743d56264ab27c5da4d734d)
(k 7 11 0x1629a926ab1353e9f643e869d091266aaa188324df6b91322acb74e90f49ccb0ee419972f49b14498fb126cb35e2e13a55926fb93844d5a5392b3251e2b4a76bc5c24e5624e5efb678a92ac58a3c4bcea3ca4c9d62d4429cde3ecd729d9e116a74acd73251e11eb90d647a9cd74f8ab2269fa1856aae5e24cad2ecb08d747a9cb09729f1164f89f35d2b47ac59733))
(br 130
(k 7 10 0x1732b19e50e6633d7e33dae2a49d22ca3a658b271763159e2e4cb29e66fb095a658a4b52b53c3c35ca732ea22429362c5c5389cbeca7679274d4538ab458ab51d333962823d5acf15a11ec59caac5ca7c9aa9e6713)
(br 139
(k 5 7 0x186a735c55cbc6bbcc7d8cf2edaf271ae65865b5de721)
(br 137
(k 7 12 0x47ac5965f83cd3ac55b84991ead28d9e282c5559f432d622ae3e2dc799274cd1f9caad8a8b1464f864a3cb9a689f28d9e5550f55bb44cd0fa688f33c47aae72a71334f899132bf2dc7699ea30a0a648f62aaca084c902bf76a7e861a62f67aa71324d55355b167217f1f33de721)
(k 6 9 0x35ccb29c6194e9e8b976cac4e8a7558cf3b4a75cc7c5b8ed2871f5588fa65720fa51d04996b84cb15961573953c846b94e0b75ca9e8e1f4c316ea79ea3e27c157433f9435bae5db2d)))))
(br 121
(br 139
(br 98
(k 7 11 0x24d567113a2b4b9499560f2931965dc8d334118e15329658ad2a48f618ad2b216a3ca64852b6fb4155a0426c939e88faacc708155b5c1e55147b2e2a0d6c711a811972394ac46187922d9663830d1e639e55a31cc31334795149b2d52132544e29328250465be87146a055731)
(k 7 11 0x8f9fc958819ba3d861fd1363977510b12751e038a3ea29355976b909d5e9560a99b91f38a8c23502ab58b5c2a298a7d7624d6227ea8897d462a9313e2a298ccd1eb154b2c8f93a3f92f4dc1c65a90aa31f498930ae19d26b1658ad0ab2762abd0678f8a496c67478994f8810eca6a2a713fac5ae131adcfc1330d4a6b64a9215cc7d769b))
(br 137
(br 90
(k 6 9 0x8f2a2b731d1f0b749c5cd46521e48b13656d462a932a2123295451acf12612681558bf23c479568122d322245595a81a8b144acb0cbe2a2dccb19e22aa2a2d5147b1652b1)
(k 7 10 0x28c5e9729f17e16e770cf41b1c9f5c98a9d12655a822ac930b78a8ad6798b41b196118a5f8ada3e81063d964f1556d053a7d2729491533c3fb1682506422ac62afc8a98ab7338bf15acf10255b14a48cba2ac4f23152117f291725f9155b8ab18d8b414ea640b7a0c555a15a54835d3d6f1525290847d3e2a4bea2b1658a92dc1fd1f40aac11f4f8aac58a8b))
(br 135
(k 7 10 0xd3628992d5762b4b921a5c9029967a6c3161a4d44ca6c4cb149d5d88f3158603ba058b414d55618b414d451d414cc85731f0fe9e89ec344cc8486cb5761029b24cb71fc8f628d30915a9628f28296c362acb)
(br 138
(k 7 11 0x27c8f35cbf08b6289927c47a2edb4f141558cb588ab15220441a658abf08f24d5256849a3d62cba7cbc15a55a67490b12b53e24ca0a05574f6bc9c23d962c4ad4f88f13a7d0939ad1e8b5b865ac6662be69a6c47b2d6a33c58840ab6be8f61cac5f98654438d049e8c50c549d5a81a0d853a4e45a8ad61d4456d362b4ada658b41868ad9064a8e29316a0993f98b5ba0a05571f)
(br 134
(k 7 12 0x2d42645a8514ca4e7eb716a11ecb61ac42d596264b55b84e9527f23d86c5172588ad6196acf0995c89953d6e32d6a0459fd3dae96acb1474cb5d620999fb2c1fd32bf5d89922c274ad16e5fa66822dd633f62c8c0b51950361948c39a85d1c4ada8856cd44cac29b0815695d4cb1682152559c4388b5408bb2d522479c8ad1867f0895aa6c54586712a26b8994dac65b1f)
(k 5 7 0x33cb919f3719e58b5c67cbc5b9865899f2b09f4ea6e9599733))))))
(br 101
(br 135
(k 7 10 0x96c342665ab92628692d5cac4051b0aa54e2c21e61aa7247171464991ec358cf4126a909323cc6b11525aa068a24c5696a8113d4d926b109395923a3a661a2c48ba4c86a3290a6572c51a634c4cd851e2829916e9ca4496ac61b15)
(br 139
(k 7 11 0x15aa71164b8b15397c538588634cc64c55d9bc465622c4a795a3c5c8ed0b991a66bb246768b999ac6321633354a7c5d98a2ecc52664c533b5ac4ba1134cd629f18a58b5ca9a66bb379154fca946447a7ec5058b5d1e4fd334fd4526314b913f5c9369125a9898a4fe32b176d34769624985cbb42a56a5ca4c76a6649ac52203291e40a4d8aa905751847d4ca920526b16b84d946b124d5b2f)
(br 137
(k 7 13 0x4cadc4cea2b9122b517a31d3e27c8f4bd6e1414faf4a92b47dadcfe1224cadc4bd22b52b5271515a132aba3d3e29a6523d0d2ae9cca522a70815a94e545521d53231ca8a055ac50b52e65611eb72e522244264915ba3c8102ed4666b94fbb49592f1bc4ccf2af933979fec629a91076a3e9b2b0fe53ab6a21bc99a9a7f23c4c87f23cea4895b2f4594957c94a649493315133212323fccd3eb1)
(k 7 10 0x936bb14ed4bc5dccc1aeb12e5da2a4ad18eb199c643f8c3478c70b1a7c66671513f5c9da16262d1c2c458d0e8f2d14e25299245760ad40933616293d4a5633f868628a9b0d3c244b11233916361949945053e27ec30d08327d32485522dd220aa63161a7a7c31519aba5e8b58a3e2b23))))
(br 91
(br 137
(k 7 12 0x2fd3e99132568994dac49aa424849194bb44d89098d3a49d5156b14116b1048bb4a7afd466a5441725d27e4eed8c8ad0fa2b5f66288b34d1f271621628b34d1f2b8a8992a26113eb11da53a46534d031d8b5156992136b1314c9a285890247b144e8ee47bb61e26c7d23c4c8faad0818785ad455ac58acbc4f847956ad1f67f1324bd36898a84a5228b21ed35384851699099126ab338b5116ab56a058b39)
(br 135
(k 7 10 0x314ed1da172eda1a3c4556a54dda21a4eaec1deb65cb14b193a524992ac3bae65aeda1a6c62844903150ab40b168224d3209969a3c4bd329d12138922ab76b5c968a922a996984c4b1a297269cae9aa7)
(k 7 10 0x53d374ac62d0c5dbec24d8a9485364e97d444797218e5cd364e274b997bb5f7191514e6561f64c912bb1024cb142ec5dad6523ee8f43938bb3144f9365fca6470d25aa688f26c24cc347d36563ec8f13e45b5c2c5aea317e47d4cd393847bec2fd1669cde462568f13295a6c31646bf1a649a8276b5e5f15)))
(br 86
(br 151
(k 7 11 0x49d465a898914ce331f105409135f98e0e3391318b8a0ce6268155b1447c99a3f4f5588313347c4d8eb10498935c8b196849ae666fb8c849a64b5878ab26c4da3ea326248a4c205564d8d75192d47c9b49d462e2d5271228ca83332327d96b5118e3147dd45033989b3c3254624618b4140a657e113a9a6e2d6c28167858a4c5a8ea815593320c589021628b64c4d8f15)
(br 161
(k 7 11 0x5cb3c5d8c963957337dc640febb28e206a2cf95867a045886797e9941d1e4e2fc58cb6462829908931502b52a22a32d58838cb49da0b0e3f0d047d8aab095274b991aecb58ab20d02cf4c8bb33c55b156a1414ec7c8f61c3c4cd3a102ab6288ca6ac758893c353924e99c642ac7b99cd59f13)
(k 7 11 0x33d0247d570f1351354798e3ed035167811eb51e59e2668fd05568162c4c899239bac2245560c9389231f63833df69b2660bf1f61833e6ec926e899e52d7d9fc18679116b52eb1503150fb2664e24e89226938fb40d459e1c430e8289071538548fe811467161d463e47c40bec9b2a62a1322831f6194125705499c45f8b56792747d5647cb561a058b0d)))
(br 81
(k 7 10 0x4eaf4b11226490f116c958b3cb91da47c89b3d22226ed1db1564afc1c5051db155f85251e3e8ec56d15769f614940b3c8aaa28f8b9c49fa0d62d70c92459e244715d876932bb6b833e4e8fc34488fb28241c7d023ece315141408992d59f135f899242a910d34d3230d527121e8f90d5fa454f39)
(k 7 11 0x43c8340a4c9b136b10e641887a333f4b5363151949ae40c28362847a6d6a23c43d9e62a6d72d313145d1962843ce69b58b5c44d0f20ad76283ed1f338aa69ae444cce87906c50d362b5d26ab0c5828831024ec8e2a08194d14a390248c5462ce626bf))))))))
(br 135
(br 101
(br 138
(br 96
(k 6 9 0x162651e51913348cea5483accd62187234cd8461932a7851cee322649362851a65a6ff0fa3fc938c83ea65a61e43ca64889268b9f58aab)
(br 105
(k 5 7 0xb526631479a4ca79093388aa44ee429591122699d851e2dd115593b0aa35c8dfe99)
(k 7 13 0x43656a7a6495b0c88ccc244a93bde6998b1958a0a645b9de264938ca44398fe7793b8cac61a13254c8dfe28cf30a324d62489111276154ccd8f3f1e69d8b52dc5891eef9190d9599c1df23157334c83ba6499c64efa091746486bbd2211ea98889788f99cf4a6a924cd23b0b144cd2b47bbc5866719589e44c8ada4699778b724699049bbcb7adbccff16eab14f79a66c7488499c479adc4c98699c65632d)))
(br 98
(br 153
(k 7 10 0x24c88a7c20d3e4651149b1c88aac5895212ea940854a7c8ca2e935c8464c214d529f16254a4d8f3f16224d522a43bac51e16254a3c974084c552465629363853ac45891945e62932624f477a0a05567915213249aa51e2a57244488cc556d30b0aa51e12e3f9054083fd05329f5c825e5653cd43692e3fc444bc5d56c1)
(br 173
(k 7 11 0x1e6a1a6493126810933ce2eab0938bb1cd315da19e624d8e69cbc45cab5141e6830d06788bfd2643426526b91314987f40aada72b07f4c96a16240a6c3fa4c24e1aa73c85153eb9608931029b29c40a7da723)
(br 163
(k 6 9 0x282793062669cbc4ca624be269dc646196a4c8634153b338c39f89329c5c9fe996087f9029f172a29fe9969c844367e51429d620c7414cc34f21324fd058216a8f2e5a723)
(k 7 10 0x2e5829f1125489f24d620d390d3d567d0511e4d3919211ff23a788112155b4c48556c1a0a64102554c83ca055626c93079409fd621fca6a4d52c30f3408f3888979189f5d9212a46726279242c149c5c869fe61a461272b44c58c8cf244523126a9698932ad82a7))))
(br 93
(k 7 11 0x799822e5a7211320eeb10935a89f4cae45ab1e861630d31de72d06f6993e25b432de1b231a628717588ef28291adc8ba12b18684cc8c4cb4dfe22eb163849c2424dde24d3646c5c34d2b484da50ca1c8d3e995ccf44c96229cf2093444fe1b4de990933bac444632504b1968889fe12122ef0539d9fd829f5c88d08d4888d58cb44489358c658f33)
(br 88
(br 153
(br 99
(k 5 9 0x23c9aa8c4fc3e8df2d518771225f55a3498a229694d44612a93bc498bd3788f24cc319)
(k 7 14 0x4c5194d4ef1de8cdd4c107f4f92d30546096419e6a93bc77a337518695aceba9fc468e254838d9d463fcb43a8fa464ef328710faa93bcb61d4813fb051e29c3b9532d0a9539265f1265390ce7450ee204fe47824cc27f4f86f1fd3522e30c64ef51ae4478993b8a79a8810794b4e677469178c8389cc9f0fa770e24b43eb0432c24b68f549311193ba4ca5cd461c444796a2568f61a04feab))
(br 158
(k 7 13 0x23c444ce47aac63a7c63a4c4852f48cff28877c8cf216e4f286ff9692d13f2316e73a7a64518b99ce563062691a9c79842aea60a051124e8613e4d92651d0e47171362a56e26cb721aa9538c125a730c1a19dea3478a918c54a6c0eb2d389124ad2d32a04fec310254a6a4468623c9328c5ba149792f89a767f5c92d10b2f86888a7c8f1e6a1a4d8f09)
(k 6 8 0x1138ccbc3ea865567e3fc4ca3d832113b53cd4baa1a17aef13261bce8a63cc41dcb93fcc7a18b530cb723c7731de72d)))
(k 6 9 0x4d87f1cd6e69a645b895bfcb0c358623d0d69aa444d5269956c106b9e5524d4a94b4d309f69a3213e759ab0460d851e4641fd833534d5733)))))
(br 121
(br 77
(br 143
(k 6 11 0x9d2f4b909dad92ab72ecab1418697225aa0d6c955b83bc953c89f2565b412e57601dd027962d0556992b64a92d22290ae576505394b556b5027676276c6506a6ef3f8a0a5b0d282505129d4a956c3)
(br 138
(k 6 9 0x49d23156112670fa9d5b92757d04113212c55eb530c30d022ec9eb0d3a54c61d1d1e16f530afa09874716a13361a0c8e1aef)
(br 103
(k 6 8 0x2e440a1a07769c85729925ac305cd1c5cd0e4251458c365b07056d5e7da08409f45895ba0c3612173414264e2c4af13284ae64313)
(k 7 11 0x1fcb70e288c24c32f4485317785aa456e4b4bd61d1c254779693a5c89d07796c34b9839211230d4c5de0e24484b687414c9092f5630d2822f5629d28248612213438bae67abb05f559415ca8e2e5762e5a62e60e2c43193e40d0626204af34c5d9415789f69c8c5d8a09fd5669cc6b6c5))))
(br 98
(k 7 10 0xc7479861a69f30e765b056a3c9aa75865b9131a663d6d26274c14f9ac4f941304614e899182305729f83898a64275125c9829f1323c8c726662264e29377aec204f269a0e29aa0c552f899112233d4d460ce40774c9e43ea75020ee9960d0427c99adcc63eab)
(br 92
(k 7 12 0x34cef0f669d0c2dd174267a99884a6743213273bcb73588ba35272133355ac450e4227a27c4993f094f6872704f9bc939ec85debb143908a1c853549e26cf09f24d9e23437bbc379329d1414f8ef378ef4cb05764f5412d5571f)
(k 7 12 0x30c618b52dcd63dc5427d825796e1ac7b61a7427cb724cc34e88522e619c42de5a98a661abb1463bd86106cf106c39d8a323e7f2dc4d61acf31cd610d30cc777c548698ecf3d83fc1d151621dce21827727c9930cb53f96f1f559410ee9d0eeab058cb5354c61b070b16384c9232d86bbd76ad))))
(br 105
(br 96
(k 7 11 0x1869d2ec4c8995d8bb2ad9eb91334e849933379329d5db5c265764cd2b2ed3e1028f0d63b92b3fd1347a6423e5689bb556c51054f8ed4f5de2d7694f4254759a90b53959232dc978973b20a4650a9a83591ec30d6b7a9cac3160ebb4e849b14264da6b5c847b0c9993526b65959ad56a7)
(br 136
(k 7 12 0x2a4991c455c1c62855b3cc52ee0eb905256aed01daad3256d52c52ec3b8a08ee99628908ee9967ae6869b2661325c9acab0d65cc8eb6a716e538a9628995d8768774cb14479762a4996294f3355b5c33ced4d84c9c58a2454e2ec47bb42dddad70ed30cb555952292b511e6baad32c509111e99358a961a9ea6282c506b53cf44c8ab47ccd732b)
(k 7 13 0x315568f0475c84857281629da2e4ab8991533ced95a6c57840b1556d718a5c956a70ed17acf4d95b539ae20477bb45eb3c4cd5ed7276a79ca8c4541c5562ae56ed6b9131313b50b2b53adc1864c9929b2632b2ac9895733538132b9a3c8461cac4354e5cc8c5cccd7650c7754c61cac43656a72ce96a5650e42b96788114e55cc4558ab3896b0a74d97723137474cc858b07)))
(br 97
(br 77
(k 7 13 0x448995d98a5891e2c53a26502638204c7a0c7cc50794b502cf2c55b43044adca24f4cf28263851c349d3f9571f063c7c63d0d46ed3888a87f67ab48a87f678ef76a8d03390814d4b1a9877cf65a33d478982ed2b0d274909023294e5ed4c53a8e76bbe4621b1f19c86aee57070bba188f4ca2e52c33d8c58c40a74fe5dd4e5711)
(br 83
(k 7 10 0xef51a0ebb20eab1527784aadd772313a608c155c4c9894623ea9156b109ec35df31838ef1de839f483c7cab0c68c9de8f60cec319de62a6215258cb49d5b90d23f2105b9cc9aabcc654ac60e08ca3cf22a53b5318aff8887d47c76bfc3ea3e9aaac8c93dbd86309664bbd1999a3d832b)
(br 98
(k 7 10 0x4ac9d2ac67956811267f9024e89d55d0c588ab40a3c1522ad3219c812a53b2b4184e95f2b08157aad1f111de5d858902970c640a7439867274d65da6656b710e26556156711335597d2e1df2b2ad1f07)
(k 7 14 0x14d2ec5dc1c47835a8d3a5db041fe6683831e7628d4b4a9ac20d3a63aec4ce6a31e86ab8f8ab0fe830fe8f1562ac9d5dc7c60a23151020e2589028386833a0c7f55b3e5633c8a93567a042048f31c35a74ab8fa2a50c8167d0423e2a20c419fc8f4eb049a8a69fe56b189851b04448c14ec7c6390260c549da56b116260a1a63aeddead))))
(br 93
(br 145
(k 7 10 0x47c5bb144ea6c4d5462b6ff5ba9c5687f922bd5b8ff4cb5c418c5538ff6bb0410653932c54e84fb15731113617a255329b1062c536ad8688335c5196e9b4e8a0a6483212264b156a6d73431621372d4c84a9da9b29cd714e4cb153a18ab511238922a71092889d426861ae39adc9ea6e5a998688713276cac6081ce5a9b4ca7d7307)
(br 153
(br 131
(k 6 9 0x95132a731435c9523ea79a92d7784cc458a9d1116b860a9e6a62aac29e3e4b4584e335446861832d77846c458ab9)
(k 7 11 0x9d13aa71de504e2989222c4212d749aacc728229f2d275224b50958ae686ad143315724249d3149513a84946b98f93147d3515e4ec6457b154e3fc48846a87092bd32ab6bc447795649d1913ec53bca60d6b909513a712e6568ca9c26572ef3d85594e1dc9f5cc7c5cbbcd7518ad314d718aab14f3b94f4189977ae686c1))
(k 7 10 0x5c9fea718aed1fe35c5cb1582314d72e4ff888629aeed2223fe9a995ba4c48855b5c6babc9d888a70c576a0c93608399269d11fa6cb420d3235d4ec15bd4c4f58224c8889b5bcf42555612d5bd061a29a9ec44935cc7d321565cc7d6a26c2dd369d182ab25a8889f60ae5db43)))
(br 137
(br 85
(k 7 11 0x7124431ac462bfc6798a8128c26d9e4858a29e6a76c1c8493a2662a135424e248ae5da1229d53890a645a8994e6828162adc5b972264a74cd0922a62d04e227522454c518a790c50c52d9f6829d19e4ec250246413e792766653cd50958ab48fa2a2a6102932466aed5c94e0b657d4c45533a6cad8a2751526aa71419a941408a9a04b74c94ec59c89a93576ae4a713576b153ec1)
(br 77
(k 7 12 0x2c4b9115a092b18d6250502af0b55062a768af2c4c76788aabc3e97a63b3e72a322a638b943497a9c25e718689d5c98e0fe29ce4454fb2f40d0447d0210da0a04b197c259ead13558a423b5090fa76cac5393584c859f070ed5c98e282894545c9414cb14a296ab11195cbb4ce204990b563a1a8922ab116222481a0b1497a42ed5788117a6f29c244c65ebb53a1414ac7c479415cbb612b7)
(k 6 10 0x1268f1dcef31ccf139579821418f93576add7233d5a4cc409633d1235bd042754f3913a41572c1ad9ac8a8b97699e0fb414843eb054e7b1024f87d53884ab58f3b)))
(k 0 0 0x0)))))))
(br 147
(br 121
(br 107
(br 138
(k 7 9 0x1512d72b2bf4913f4f2823ed1b6114d958b1446922a4b12be9e0f2ad126a92667dac6c28f0815696e45d622bcada7ca427d828f8af2dcc19585ba2c3895aafa78a79ec9b099d3d5251d4160a2c41beec29d102254579c6568f895116579c69e1268107d88ac692ab)
(k 7 10 0x7dac4cf0bd2653626546102ad26eb745862a2d571f09b2ad6226caf2ad8a12640936af2c453d02ab94c5c10295a594b57956156992bc5195e55ccd3a0ef35a8cfb1379ea529b26649aad620d6a30a3779ec5e95e8b15a5e93758a6d9f090ad2bd9e26420516ad08d40abc19516a96289ba6d6215e8fac44cc38aa4506668145b155711))
(br 98
(br 136
(k 7 12 0xb122c1024e91f4f45adc4de665cb4c20cb9958831ec9b22e26af23e5caec2bc609fcfa09fa09fd3223c8328223c8399cdd1313799969a7899a0c7d16ab08b9b8ab22e26c7162408205a68f26e6e1022aaacc72bc589028b8994509b12b4f9ad1a40d4572b5)
(br 138
(k 7 10 0xa896954506204aba4cac5b976505571f15e3041fd02af2dd3a5354110349558585029d2a58efb08f91e8b5b858a3c9d2825aa055e16a7f27c609028b558fb14140aac409628b63c4c458b569858a3c9d08bb088b3f98281578569628b638933044ea6576ef)
(k 7 12 0x1064d8c145adc1c440a7d16ab09d7787730572bb16a05a9ae9e1fcc18f91e8b5b8993ec15b5140ad41fd8258a2d561033928260cd445a82156812c56b295786b3ec3f926ab0ad409628b63c4c544bb4d8205164dabc1fd02ab8988b2edde07155cac9b0f65dbbe6317)))
(br 92
(br 143
(k 5 7 0xfb0d64db3ca30992d526ab0ab306420c277a094109f26e82992d622bb)
(k 7 12 0x22e6999f2b06f8b860cf54984bbc8493a5889726d9f1314f848af89884a2e4dd4f829849926e45d1195ccd3a1370945c2362e20612ab5891316b1118f0967a3c69956106c70f6445a7334e90913eab31d621ec9b0478d69726e43050d62d4f64dc459e27c4f99f114144fc2413e6f24e424cc99828a0a7c31c6a9384bbd77431620c663c2576fb))
(br 86
(br 99
(k 5 8 0x1332c4cf84cdc5894f8abbc4551655c4c22f31589095d8a0a66830aba7c4e2afb)
(k 7 12 0x9d11f2c3157d9fc44e5253cfb2262c69e8f8a8a0aa28913a951477d9fe3e8b01fec281478ef0126635aa3d0313949134acfb4eabc9a8932129b136af23e47ddea3408ef06327cfa8326d3a3bc8496a7f16a16a64c4cef84a8d1ecf077d0c389de4ac7d3abb21226e27d5195ac6222c51712627d6313949764ad133ee2a282a897c3fa0ca088ba89c4a0a6b134544c94f54428d344f8a341459515ac463eab))
(k 7 12 0x16b152265e858503155ab3c1268f8a93aaf22e849324253abb15e2870944d6e1214493a952ae3e256b52267d8958fadc4093a44ca2cad1e28a9d28ab0a05f6af109264b5899f68faae2a08b47dc445d148aa228b9471f5317787f1f626275f6af1172bd2688aad6245509226af1114c83ea62ef0ff3784ac59e45d0947cef2868fa75769b)))))
(br 105
(k 7 10 0x44c89a6c5a8915cbbcd71de648cf9c8102ed9cabdaea30bb6badc679764ac89956cf2ed7222695aa477aec4ae26ab22a828ab89a7d8a42451c55aec104fbb55e09f2451eed5a9764acbb08f95b3d722669f136559764fd0d2b15e33c2059eab478a90999d51eab4584caa42651eb51360b540b3d1eab4fc4d8a3b4c52edaf11)
(br 125
(br 96
(br 93
(k 6 9 0x5f08324d5a0ee93629bc18c4a8ef4349afc0ee93628b9a86935faac8c98a22d7e48d2aff0fe419560be5fd0c42519a6a5526b9)
(k 7 12 0x324ad05c9fd5a9318a23c76ae4fe172a69446b8a241a649cc144ad729749848a74d720a4cb1516b7192316662b6462c482a04b9418d72674d4e526af0933b6723b57215f3324c3f95e834e58a2727f3fc3f94d999339ca4d5aab076ce48a9dac95f84e5571f1561ff4d64c5496ac55a19249c54479069bac5aea3))
(br 91
(br 166
(k 7 11 0x122c724c5da8c2e4c77698a31d6218e24572ed31463ac4ba146ff17611f4dd8d0647d46c744c64499762e451b1d630902b532449c4b111691498bf156d751c5463a7245463b155a3b45c8a29364863a243391663c54ed4887722c5791651b1d6313)
(k 7 11 0x833188f45d1c2270545b1489bb46b86b972419fcc7a385198f197684e932559fcc76286f18e7f5dd0c519652249d3fd32275564342461ad710d3890d3fd06ad5d9da4349907722c993889bab69320c4598f1340c158b39))
(k 7 10 0x9cbb4af08162aac24d563b53357b5c5f8b9262bf76857a32ed10d41ac5ae0e2bb176d7226132715d9dabf9ca8c5460a4d6128c87fa4cc7226ab8fa2a1392fd26559c44568250c93a88a8ac3059ca058a31cff28f0d0bf5c89d0bfa0ae53255d0d761723faec4647f5d8ff558a3c6506c714655cbd62ad)))
(br 93
(br 145
(k 6 10 0x426533f27c1174257343568106c513f434ca7476a1ab9888991229f13e9d13ac560afc5b95a4ea1ad7)
(k 7 12 0x276227fadc888ff5b853556b7272ff17250556a98677fc453276a0c629ae5ba7218a6baac9caa30d23eb918aff88a4c56a225b917445327688fc45564151922ec11655aa43115c89986d0c568c126a1de224e451c453a639fe274ff4aab460a2244546b98f842686ad0ff5698a1ec51a642994620b433da7d72c17784aa6455ab4a1926c109d77a8daf33))
(br 137
(br 85
(br 86
(k 7 12 0x15105aa5f51beca48f8fe67895ccd8b412668f863dad9e2d5055058b39122a0862a2e9e4be1a2a2812456a1c4a0a0445a44c19ca4c4261a283398f8c1282979624cd828b62cd4488489028b4988b16b515063e244818a88162adc17c9f23d6222c31c9f3cac424517354e44ed04a8ad63e47c8f13e869fc8ba8cc706b23ea2b56787d0fe99099a06828ca2c5955140ad58b11)
(k 7 11 0x2229b182bf19e204a0a6aed5c8ed4d58a0b935a3eed0994d8b9266e2cf1824c8c1298ce4d49b3d8c128a99b8b16229f18a3b41ad2e4593ec56085c91eed21a4353647b3c1027f4d89f0c14f9fc27c813e96aaf358a8d2c8b1825794f45ccd1ec588cac2d4b72663e678930994ec7c26546cf5f8505165aa044596ab70670e28b5b85063e8b88a644c89f9986526b6913799a3f412670545b058b39))
(br 81
(k 7 13 0x769ed3e64ae42729d23e64bb48f93e4a50d47d2264a4d163b4948fa86a4c649025461acf3dafc0ff414098222b0d23c2c3095049194a2abf499156488b58863a3c88a726b09da1a1a7b67ab45f9118f888a759e33d5a05ba26d71f09917e81a0b3e722c4ed1db1f1da4362e2c48184b3d929b)
(k 7 11 0x409628b244cf0eaaf21a8a88162891102af0c54365ea19fd9e282c927c8b862cbe828163ab4768a962895a3ced15258902c557840b158e1023dae48bac45449d42572589fc56b1c2058a9790d3dabd9f1107698a6d0c59cc8486ad55e1f4bf0fa5fa3c4e9630d08f4c962415025fb1423d228895b9cc7d1647c5aa12931229d17240b158eb7)))
(k 0 0 0x0))))))
(br 138
(br 121
(br 119
(br 99
(k 4 4 0x8ba5ca42b5162a4a7ac5972f)
(br 153
(k 7 9 0x24454b04488d7195632918a28d5a13ec5698b12b460a8dae264952b456a8d8618a7b2a72b57a04388c32ed82568c32bcbb3058a1466b1272b22dae9d1a6658ad146b16b8b095a81145458feb16188b4ad5e8f)
(br 93
(k 5 6 0x991269186cb4a5ca4485864f44c96248cfe1b1f)
(br 105
(k 5 7 0x2a4b51415e89957982434815ac8c4c8a96196b2b)
(k 7 11 0x5ab3c398b525eb186b2c94a3ec329e30446ca6568fadc47d36256ad679ae1cc498b591c359633c5a96ecba5a5c56e5e081679270d1af5b2d72311630d414dc7e7e1fc13281619ae6b4bc45dae35cd7230bf2de5313a5a8c22c3d96e1ec8b40d2e522972904348f3fa06972d8b84ea1a9fa6c15a47a64f6434c523d174b918734a416345458953148f61d2c398d74e82d58a7f40d5e56af)))))
(br 105
(k 6 12 0x5787d9fa9e09d14681adabc40aae5ed7054d3d1e24c54932b507149aae5ecb0e2409820932de8e8f33ca2abd4f4c8af182ab99855952c561888a6c2228fa3b2d6b2b)
(br 98
(br 99
(k 5 8 0xcb162504b52ac56a2d03131021628b89845ac5972f0a0a053a2c59733)
(br 93
(k 5 6 0x1e4cb2668fc448f996890bf4cd1f4c9c447d3ac1)
(k 7 14 0x26465ac465aa42055a6d0b1206568f9f67f1f62c596b512b3ed9e61841c7c8fabefb5589f1e53f3059633cc314fa4aac2c51ecb45ccc408b1296236ae8189835c8f8ba825a9ec8b26c276ae2743fa067efb91840d041c5564dc5c2db4b6ba268b055a0626b597860d14b51ae33c7f41d5c24ce252449916716b91f4b9586088d88a0c9591608d409c556d70c11c5564e94917c469c4236be8340bee66af)))
(br 91
(k 7 9 0x505470c72be8e31e9f29176578cb35c275f6bfab8fb2ee9e21acb0a34d996d79fc8c26cc30b15461a2749f6ba2e7e35c2d5366bcfc409af4b57cac3584aa8d3621a8313a954582467f5b27ead10d9fa55771f)
(br 77
(k 7 12 0x484525f71748c5aa2f2f23e1f6b16b9961f6712b59e35d1f0915683fb2d6a12138b3ccb58db48f83ece2b1679ae2567f65d451625f5b0712c48191bec29b457d96b2b578cf59d5b15b2932384857d6e2ed715e4a8953fbec22ed738840db52b1f51cfc3ee7e10d123457dcfe460b113291ad92a0a29938c363ebb)
(br 84
(k 7 12 0x113409fc8691e4cdf6af25e7db1c559f61f63eaad8e0c3a3a471347c89a5a91a3efb3fafc4ac9fbec8ba664ed3f4cdf6a316d57a2c57a66ab38864a8c13a5157a4c49aad2a1fc7dcfc459f62bd573341b5c3987f868930d73ed0d9f9fd2e27c5892e8f13f959fe6605451a58a3e8f1311a58cbca7ccc89a4d8ecb)
(k 7 11 0x2bc97c4c102b5579872b13a5dc7c408710b53ed26815691f11f40bed3a44d1f3ed22bf058992a3a5a3e2be56d728e95a5ecb0a3588b1558959c55e3ecc910945cfb51a045595e3ec40c5d46715f9172d4ab12f63ac5962128b9f6810817dabc97b1c8faec45cb15192f4cd2b5791155b5ebe8d)))))))
(br 101
(br 105
(k 6 10 0xb508f4fb04948b54784fa3d321d45853e6bc85115482654e35d4617ad754a3d83230ab33855b04ea28ea924255a643b54747b053f132429c9466087d314b5548a320cad8fe2f68e9f0d69daed32ff)
(br 99
(k 7 10 0x2b4555625d9daa30b12a5063b546ff18b33051d06478fea9a9858ced37518b12b4c528e88aa666fb1093f8714983168290a669f0459456ead44899a7cad588ba99c5183fa32bd4f94d589475b8b756a2d2313)
(br 93
(k 7 9 0x12b1df171262dc6bc64c5918c53be2f291de9585fa7f6127eb10bf8ca46470d0a7a451a5889f18290a64b18c98a244b1071869577d93f35a641173b0a34cd06ae2c4ad26424d33619fc641e4c14cb1646ff)
(br 153
(k 7 10 0x55449a22d744ca38ab88bec152a327dae1628b2a6c1478949575511660a3e260b1a38b12adae56d85f719161445525584faad822ac27d6254cfca088f2ad6279093549564fb04fe2a4731ae2a4b14fa3d16c508b58827d82a92d44989bb5d46b132849aa4b5398a92d454946c112b6192324ca36bac51eef)
(br 81
(k 7 11 0x10d0d660962ff0a92c521465fe0feff9bbec588b1468ff548ad0999da7e33130c3539091864cb04fe5886715a4885723d628b13ea9b06332312f5887524449ab47fb5d5212688bec5fc5d2f1ae244d7548d73fbfea235d0d77d2c2c61a465fe2aa6b9950d1393eaaa6b9391db5535cca2c61aef14e244b1869af1991917246304b17fdb46bd4448962162d77fc65f73f)
(k 7 10 0x24c2b682990ea569233f96ab104da454e5a89351cef1233f8ce3ab0d5265093959f67306b2b5191625a95aef918b12a48cab5f6ff091918fb3985696e710fb91a461a1f69330c4355221aad628ad2456e2dcad16e5aa3c569230d77c8c153472476f478b715ac5a7c4e9697))))))
(br 136
(br 125
(br 153
(k 5 7 0xaf28c2bd1e3d946a70ad5388f27e1fd3fafa8daea9156a69820feab2ed3215e83282a6ab4f6c5)
(k 7 13 0x28d1a6bcf4378579162ca642bce2a94d8c313246a0d8a28d220b74aabc55a8daf3716e618bf30e7e13638a7f3904a9fd5a9fd8d462dca32ac538b1adca39ebfd7623cad30ca313da9a7e8363c7c6197e4fd464dc22c4dc5c45d5e6f6d5785ba7577230468996296eab5d85390691856d2d26315873713a26d561fd0213a46b14a7ab8ad1268fa5d4d5f2b))
(k 7 10 0x11f56b148f9ae2658abb23e3145bc7d561368f0a4a3d6ac518a4796f1f61cac4fd365b883102ad116418b2996285b8584a246a658a9d5dc8c4f9ae062aa45a95e4fa666e9b26e4e8bb4c91ea710254b5e46d3))
(br 96
(br 105
(k 6 8 0x2ec1f495a768f9186b23c18c8b419f626a71131272b27d522564fc4d5613f1348d4ec5053aa453a54378fa53a7646274a928c4f93751ccdfed7)
(br 93
(k 6 9 0x539324abecef0c5919f68f8a9cac27cbf62c8c9198a5bbeeae9d18a4ac62ccdf618a932de3eab2762fcb7132c5918fb27c48895a991f51bbe66ff)
(br 125
(k 7 12 0x2dc488ff3f28aaf23e9ba8c55ccc1571f5183fcfc9093f4ad233fabc57957330c9194fe4994ea3548d72bd6e33caf2dc99aad8b3902b502c5558cf0fe54b0cab4b818cc553b3cbf18aab2dd1618a812642d8813fa3c56906950ff2ad5348e322ad8a5b91320c40c8cfe8b5792d106569ae64aa49b824532bf91adc1aeff9d8c999875264bd91c654757)
(k 7 9 0x99a7c54922196722a592a71021df3367ab41ec64ceeae48c9cc7e96bf1093b49cabd7e4655a4acaf25620cad4593f3362aac5b95e15747abe5623c77953390a93be668315223d1f4ab24193333f95f2b53877ccc23e66af12b578a9caeae4acef1ec1e5de8f999fc2a5198f9198982dccc408eb2377a8d5ac3))))
(br 91
(br 125
(k 6 12 0x47d2b18e832460e2a331d2baf98c1535798f374ad1f40922ab1864dd1f48d46126504fead5787fc8d76990af122c79b8a3156bb0ad11354d3656d451258889ab522c78f858abe574d)
(k 7 12 0x40cbca992954dde224811634d619a72b102102ad20d320a79cb5da629c7fc7cd75dc8c4d8812658a2b49147c77cae9a1393fafc3bd16a709d5f89b2fd2264d2d4624c484a3162b54d9f45a956c50ad4594655d5c4d939629921c48156d2d5e22c56aac3bd1f9c8913265e9b639394bda713))
(br 151
(k 7 13 0x6282c96a9b578c72ad5a17e992d6999daa9204ab9da99ac4549323be8246846a82bf40ce45f98e91067a057e31d36c91222a2b51df414096226d92ad51c4c3894e4188129d922bdae12b578595aa6c95a9c2acb5338a741b1532d3)
(br 81
(k 7 13 0x2edde6bccc3fdde205871f11f5488129cd76985e9c48111f40b0ddf2305795646a65094cc4cd04c9388a096a67bbc33ca5c7d86579929b23eab93b48e123be82bf4082fddf414cd231309dab5020af38922a70a74895f38afd1a176993244c8bf64a445f92357a05364cc388713f9123fd4f3b1865fc8d52fb)
(k 7 12 0x8f926ff7789395a46bb12377826e7f2bd8b2318f1f07b9995395bbd02c3156102ef314479fcab99867a04434e240a6d5e27c8132423d02c30c540aad8f130af2ec2bcfe6787f4cd269d3fc7faac64b1ce21365d4885f9568b16a48cfe99abc418cf2ae2699b1d02fb))))))))
(br 132
(br 105
(k 7 10 0x2d4a1a1ab9136cf0b96785c9e6cf077d0d72bb90879b3c7789999aee530706bb2d1e5c841cfe578c6b95d883a6c5db5c2e69e5db2c27d96a794888cdc8886493f3760a9c51a22d717a5a97611ec14fb2ddb231822e447b068e264c32dd06196b711ec14f88b4cd92222af3049ba52830a78898211ec165a7c6084da772f47b25da13eaf132bd13264982a710664ae59f13)
(br 93
(br 145
(k 7 11 0x11f1f66ba3eb720e79cd451a42a9921b7d0c83883a184d9ae47d4e65adc5b55590d0d3226c83a0c9aa86cb58ca4588f3388b19a898a6479a24428f344ac41fd32799c56e09f4d94b4a8fe994c44a9c432cfeb1a1c347994b51e0e47e229a8b7a7e7f23e4a67e1bcbf1327fb798cb7a7e86b9)
(br 143
(k 6 9 0xa3304504c756d0c4dc1c838b929c5cc1ca34684ac445cc1d364b5392acc75bbec8385cc1d1a18ead254a0ae686162ad2725cb05df33)
(k 7 11 0x22279a872107f2dc5bac49acec5c8b558d0e521ad292e45cbeca38bf3bede558893bc95949114d5475cd0c9a929778a1c453551d733390c1c83831d97211db29a184d9de31e873d1df2d15663cc47789b3bd2729798cb41c46b5c27d72659af4328650e52554f30f7072c7435cbbe6717)))
(br 153
(br 101
(k 7 11 0x11e6baac55a9c9f95a6b9163cd8eb122688921ac8fb44d26162f313931f5557d3f13a1855b0441d3eb915a4f9aeb19a9fc918ad48d17aaa7250c63a3d31799ae2b49f1118ba46d753907195230ab31cfa1d47d196aa9f18e24cfe1dd114f91ef325a23c9f329114a5233fb5d62a913e798b115a58bcc1626551b5e2eef)
(br 121
(k 6 10 0x2868f096a75862227f5599f073ec478cf2ae0e15e24d9f217dae41ed721ecc38bbbc8b9460ef58a8cd61024993aaf1352353aa37d85eb3c5ea75162745491738ac556d7)
(br 125
(k 6 9 0xa9305472e42ad62608c122260ce55218f475ca0c5189a9528f2e54ec90fe2e49d548899fd9e4d449a22899fd564458ead0ab8398226aaf28e4608b47a9c4b92651ac409eaf58aae22d7)
(k 7 10 0x60ce49f0c11de811027b67962ad26e63972c92721356091f88ae53e15540a227f4d55aab0af8399211f54983392268f9de88a0e83060a551ec95385391f1f44c83cd453a2683a3ea923e4791f2743da3cab3f8ab63d0c5550241d438b9398fbbd5ac3))))
(br 99
(k 7 12 0x519c4ef50e3ead0ed2b686cb13619e2263f3919ec9518978c958c9d282898fa6d6e58543222408c344c7c519561e49ca5e71282814db3c55d1655d464d556b1568b165c4c6781351315283408ab30ca3324e2ad162549461569b2a55b11089a68a0a2672b78fbec16eb930913156bf408778d6b917244d52cb4992f3ec3bcb794ab44bd2694b2d623bcfb12656c4d9ef3)
(br 81
(br 165
(k 7 12 0x172c90ef32e2ed70a1b2e460ef58ab62616ed708d4d4b7408814eafc40962ef79ca432e4644d926bbb417e88c1c5fbbde61e72989b3c619135f8c30b196889274ab9cdb46199e1c467bbe73415682fcad3892ac30bf9ea822fe731316eb9649af1f)
(k 7 13 0x649e625efb6b889a7cd7658fb2722a59313538cb1de5b8ef2fcd74090735cef58bcc2c46b0ad589fd0229d6f130bf408b72b4d75894e0419fc654fac597239481293fd0d97232461accb94993137689da5ef367d5c324ad8f824e8717658a1b2ca19351634365ca51f918d70fe97a6c2fd025892617e6ba4c26cd75797e49a044d9aeb1adca477b3de613a5cc7df73f))
(br 87
(k 7 9 0xbf41c7117e83aa4b708b2dcad9495626d390b54db2494ab697131926b8d790853b2626097d4daf2144d9efb1ae1ec9b308ef2fc55b5c9b4088bd6c255ae89d2d263ecab1f6b91234c6225ea6d621372f44d9ef3)
(k 7 11 0x11f41c8fc8c434ed91b2c5f91f48c9d4354e3059efb196619235b83fa6c204fecb58858a6d9ef31074d8cf35de61e650e4729246ed658a747ccf7d85e9db1f33c6b8b967bec25277c4d9ef309cc7d2956889ca5e6ab16ec30899dcfe76b2e9697)))))))
(br 144
(br 121
(br 137
(k 5 9 0xef2c45cb3c17e9d24e528f877afd9ea30fa4787796b474988b9373d51d6267abc5c9965899ec7)
(br 139
(k 7 10 0x3bc55b5c2bd362bdde26d7232cef12e63d0d27291f615e8d558a33ecab6b82e67aaf4d8811df33266c765ac44585cc44994d8ab99c7c264e21f64f4fb2a31f35a35722359632d432872927454e7a47e7e12f3fa1ae53613249ca44d9268fa869d23e58c93a1ae5debb)
(br 131
(k 7 11 0xc335cb917e204d34d8fb8f851b0c57956d72e6669d16a3bd6e1ac3fa059630cd72e52e3ed461fd47578b90652acfecb99ac44593317e77d2d462d4b9698fb2548326c7dae55ecf091224999f89d389de244b52657e0a298a3ea1b0c1ad3b3313a55bed2a2642c49f99ca59623e4f54541686990ef34c9ba1ad49f88d9abed72bb)
(k 7 12 0x995ca4cb5948b513657bed9f2f0b9578ef1af3f1de5cabc12f5ca6526d394857a6cb967cac779a69b8d39589d304ab34cbba18b92ec214c14083beab2f49ac59733045a0d612653628d729985589960ae5771f1729e8136993ed76235633d9181968d7d81953d3fb2c0cacb3fb5e66b1136cf9b81965ccccafa8865a367ab10d35cb3e5626e4ea6c7dae45cccc26cb51339e8fb4cea28d5caee3f11))))
(br 101
(br 93
(k 7 11 0x4cae462c8c20ab999bec1bc2651abfa98ef99a460c53ed1b3d888c70e22ea22b918e25d7226c734ccfc58972c1a1c5c9592318a779a733949231de69ccc4cd234cb14fb5cc1c1db3bb084cb16224f4fb1072b26a22cd39ec8e0eff)
(br 118
(k 6 10 0x156d713235d46639a6ff08b628b569855a049926e63a444fd62d77dc44a188ca8daf170fe998ab165a628c55ccc2c8b72f49937a22a1b4d221fc5e95660ccc2456e558915e88d4c88160b4d3f13)
(br 98
(k 7 12 0x1fc89a566735c4c90745d0230d179490745d721f6839cc8ba05173f1295495620c2ea7d722ac418994fae6c61112653eb99f81bc2ea653eb913eab608d727c24dae4fcfc20d562e53e551325584cae53ec13f82648154a0c53b5c2651e20aa940a7d1733226152fb4181bc42a727db18812c517134fb1c2656a1fed71fe935494e4ac4cb5d5648c5388126557133fd3ed3)
(k 7 14 0x27e67131af170a31ccff4a67e304ab182304ab3fa7c1fe224462ed79993d41c2ad3f1369a9c839f641d0241c4ae8e833edfe27c83a2ed720e8bca54627c836388b31c60c14519570751c4587f3bd8241d1331c8ba389f9bc773bc499567f31c63a2ec6911de41d113fcac898771f460a3277996c62c3192051623313639070fa32aa260c4cfe9f1113288ba3ce245e32779073fb5e66b1))))
(br 131
(br 93
(br 92
(k 7 10 0x1474cd0ca28c553888d0cd35acac9ea8e1fcbf27e8629c991829f62c8ca3a6a1c4c1265a61cca39fc299edde4d63e08582d653513e5a93347a18c12ac8d2658b33132515354692a23499c44ff48c12e7146cd4c6fb)
(k 7 11 0xb5cac4cbec26d321a662a654f230c3958a7256661ae831329518aa791ca44ca8618aa730e5626431582a7067cd5de9535e6650cc535e4626cc52dc254a25151b114d45797f237da7417e4ad0df6958950d388a6aa799aac4a88308962b0e5635c6093d4cb1646544bf15195a7ea7132c57d84cb145593277a54156913066a265de62a9e66ff))
(br 105
(k 7 12 0x2668e7b4ad722adaf3316e30c994d89cccd5630cab2644ca6e56a70c3579475a95612e30d164daa4af29c40aacea14eab0a72ace2c315653947338b52acb299958ab6bb1426ca715e53d1cea26d0629c45aad22099a05569930c30c0ee33b1502ab4cad4488994da9e56cf)
(br 125
(k 7 12 0x20c4fd06d707330d5e518ababc61cfd06a7186459230ab22471358c353cad5e6bb149f84a9734b51c7ca982065763418c561b3c2ae560af2e656ab628cf28c7fa6aab2442bd1a15f559a8c154a0d4e0bd41abca30e262aadaf33)
(k 7 9 0x5a8fa29ccfaa87528e9f4ad8a3142cb3e96af14e1ee6652d9ea30ff1ad8a3145ab3e9615553cd49593ec599aac26e52a393951e2622cab156839989b3145893a1fea95391329d8a970512a54e112512d4ab62abe56c3))))
(br 136
(br 125
(br 93
(k 6 10 0x629369908b5593a275361fe995f9c49f9ae1454e9567fa658a832562dd820b74ea7e634ca9c11657aacff4c8b760a548fa565456a4cd1ab9)
(k 7 11 0x9aa7f1f33c26d9eb9146a708fb1c2cabdda2bd9e2653f31c264e2ed33d7e152af3045b982186579c552832454e28a55a5c264c155ccc234b540abc235565a952c762ce4595562aca745867ae41874b4cd3d62bfd2e2d446db424cc3b2b3c62ccc28840b14a746cf55f2b0993054e588b13b54626467a044c8a9558cf3b50251578a70cf53b0453832cdd46b113228abc3898a2651657aae66d7))
(br 137
(k 7 10 0x53845a658b390cf2bd8b2b13e29ccf9ca8c235622d4af6797e4d54e22d2b25658d3e5953545ccc46a564fabcc762aac57d6e47d562459e47ccf518a39da7d141408b55cb143aa574b5785ab158e9b04cad44fabdda2bc4d9325aae59e2a4959567d538992accf13645d1c5595e678a911a5aae51f2b1526089b4ca7d8ad3)
(k 7 10 0xff1ae25460a9cb98faec418c552d565444cb15fe14eab08d4c96ab914e2ddae11a5aae49ea658aff5dcac2650631656038a657e9d0992367ab905397e994e9434ad72c535d772318a132c50af9bbb5364ad4e2eca918a53976996b8c535dfed3)))
(br 96
(br 137
(k 6 9 0xb9156c50478fea7619351433fae44fa72c555ccc6184fb155629cc59cabc3b57e998edab84d666a79ca8c5c9da2e59e254a91567d538b929c9caac4cd5253a7d8ad3)
(k 7 10 0x34c91aec2ed5795a5e8f8950de91a5ea70935599e50d76b999bec5c9a661827c995caee3e4dc4993ad72ec2be6e35e5ecf47c55883579764e54e2052f177435cccdf7050a728ca1b5df62fc99bbc8c98afb1de4a8bf2c6ef5cd0d7717))
(k 7 11 0xbf35dda57853d54d799bec629fed30ff6991f7d80a89c5631976bedae23e6784c9229347ccf5f89d1de44abcd353c4e72a30ed47df60a1987295d84caee3f2b23efb82894a3ea30ab62b1cd30934da3e34d4e30c19d263fa3eab15e63a249962ce626b7))))))
(k 6 10 0x26ccb2e44e8479d67aa713a7f972bb05c94f4f48a83293b432d7616ed7122cb76c6416e5cd04c31e6b529e5232cf30a7ca523075d85796af316a6497240c1d9f0d))))))))
(br 100
(br 119
(br 93
(br 141
(br 96
(k 7 11 0x4cd0a48a7c18c6b06ba9a7a734fa5413e41d4e168794543c41cce722249a986325954d4d4ed84a844a9123fd222a6912a61d63e9523e8908b448c225491226a61f4952267a639981b4933b418379073b6990b12b451534a8de41e6a2f49584ccc9ebf498a2e465319d90ba9898c2d539aa44e6a7)
(br 152
(k 7 15 0x18e4f4ed42c4c90b172f56a11b0b12f1748d8c435095b8914cd4c4f97a4cb4c2c68a112592f61e48bcc20c933cc79a34869e64984cc3507535b8b721454ce6994fa544cc6d4c89910a4ca453ebf0953e899c2d0945d0a0da7d22c94a55e64c8428f7332450941ddaa1063468f61cc36923535b93b13b9998c48a0c4a8dad31da1b6a69e9cd32a7)
(br 131
(k 7 11 0x13326a50d514cc53972ed9da44a109aa144c9633d7e93b5a9351429599c244e6162d4b88b54aa667a099318f69725686264a725506698970d6398953da7c3ea9e66f114207350bb417c7320d42fd2468642450a64a76989f2e4a728450a566729)
(k 7 12 0x45c7ecd429c5ea85fb291393f66a06d49a6653bf652891e2508f1878509e226ca7adca4588a7a8c65fa173511e611afd424855cac42654e26572f12125ca852e2555114ef10ed8ca52252fd43e12a13dd34277330e6ed8c853933429331985895133358faa724a24632a17f89529cf323299868999262c4a179c3cc72d4578af1cd4229c76a861e639ee133f))))
(br 121
(k 7 12 0x49c4345095b4d8a156d5f2921a5ca5cc18bbf41419eab62652b2d08925e831f08bd6d3650cc61a2858e0998fd05730f10d4c89324e94a5d7212e7121f313052a163292e48bc343fa1f314d84bb1c9aa631717263c9cad87b20f0d3f849c733d9272f9fcc74aca54309)
(br 131
(k 6 10 0x34d33285ff252770d4c44ce4a12a4d573338bc244d6560fb2b4ec4d54e4acce4a42d4330c4c54e4b532262a760cce2ef104c9fb2b618a14ada609139a7c58ae44ca9c3d97aa124a428f14ca566729)
(k 7 12 0x9994329216ff21ef10a750c9cca61616a63c2e12224931e34312ac387adc2561212a50c24e62551714e4ac2c06d98a25864cd434ac3de2465fec111943c33a871f6990f47c50e5278884ae4f14bc5c45de25088ba32535c85c94d1243c94c64f75b11907b9ac2572cf11747d4e46542c1998f134c94829ca4a1a66f14bc5c499a622f514a541448d30a65ba24509ee9b191e250b0656fd))))
(br 105
(br 103
(k 7 10 0xad122b90949ed5a2b53e24aad4d847ad447902ad1334794ec196c4c5ca5206b91b05e23f537070a75c96a16c7b2829b56c3406d94a5c7f5093b3c54e5a897276a71e647dfa9b5c811f40a7c4f98240a3cb73b21a4f9260db2744d1e7b10d3c8fe389422767f40a6d5b09)
(br 118
(k 6 9 0x8c9522d4c14f95f1b0af929aa142af29b198d8a760c4c17b23478af29d198d8a16a84e53b47a36a760c3c4ba622769aa7a99a5c4b93e1ac36a9d335796b318d88f46c44e762a49aa7a6d8da9d8309)
(br 83
(br 131
(k 6 9 0x12b1aa48de26b0879ac6c3551b6084d6568da3d0d7884dc8d2b26b1b98cf44d8d53f6561e248a3d312863729)
(br 96
(k 7 9 0x23ed511e6a8992924bd2b2d78c4c4bde20691d6768f8fc244ac9ea3f3b2995f4f51f11347c43cf4b73b47c3c1f6769a9094d4c221c9d9ae631ac54c26a612d351073b8f90f3f40e73b5492f4ac267b1b)
(k 7 11 0x25d0943c5c8954bde284a1e9911e84a1e4bd298681f6464a52e36c4d0d78ab423d57245121b5e248d1f869190a647cdb414c61ed513b8c91f1ab0f23f0d4491f4b88f0db191e29ea530d91bf48ca6253626277194d5fa25e1225c4c6769aa263e1c4a6a46f116a6a933319e850ab6890992b4db0914211e56cd5123c4a136bf6531b)))
(k 7 10 0x11ead07ea2d5a9707eced1b24a4ee824c96c86a4aa69fa8b56a7c879fa265721415e95c995aa6c09ba0c3ca0c348dc255a5c94d212993cd6a172451b456c6c45850bf5870d266798a125d318dc265293))))
(br 97
(br 135
(k 7 11 0x4c4f6f115e4a9313686d0d6259fd828f123a0854c352b152b7988997889912a8f60cf41ad2b4790d0fe8f5382dcf39899c799fc48cce3f4f33fcf536b10b12253653840ab4c1136f315a589828f3f85b95a8963c7c5786391f4d5b88f83850a3d82ed)
(k 6 10 0x47ced0a1919feb10b17ec3479c24305fa14ec11ee12142232c158bf460c2517332124adfa12991bf56207b23e971320e465093dccc839170a194c1dfb2b53860c4ddaaf1fa23e6d1ee12c7))
(br 121
(br 103
(k 6 7 0x24c5c9ec589729b1624598efd05ea6e4e2c5162d458ca50d09b93ae52e17a49916a105b478973dab58f09)
(br 88
(k 7 10 0x2370911625e122628b263098d8224ce4ba6e1eb72164ce3621a84ae52621afd2127f458515030f4348d8abab7177eca41527d87cc49283fc1e5243663094dabc868fd24a44c6e529884cc9ec6d0645a5e12c7)
(k 7 10 0x48a6c5aa5c7ea2e364c54187adc0894d89b98a830f5b857a1afd15a5093631eb70915b285fa56c36afc36adc54942c784c6e529327e2dcaf2851260a522fc4cadc4d92644abe620974d8b95798f4108da6d5e26d6f318786389b9ec6c5b98e50d5e2bcc750ca4638c75f96e1ae93252639fd5f310ea5b9ae2b4a163a5c5b91b57b06130b)))
(br 133
(br 73
(k 7 10 0x10f27e21a2d686f1578a1abcb93c61ead02553294bc67e09584ca58e1120e64bd0d7278a661eb70995798e998af262752661ed512242436a9e520daa7136914c97e0ae9b638a193986a244653294c8c8c8c6424ea465324253394cfc8b8f62657e2c49953cc55f1b)
(k 7 11 0xcf262b7113679315bb1c63c949198e2bc9fa5c89b1d6e2dc29c9998abcc76a84b52926b17ab8fe5aabe0ef104097ab79184cc8e4b0f15e44a0e0995393b5b84c97ab5a9cc4a9a524896b07399075143b56e5f93f53a45061d4bd4a53f24a266630f1ae494995ba44788991da26512bd98ad6471b))
(k 7 12 0x8dabc92b1c1e2898790f3c52e2822d5e28963c7c41c918bd94bc55e41cf107325de248ca51f8d91f87a9c878894591b103094b82c92e91c9443e4694adc93b5494c1d5eb1041d1948c6c398a0c7d2f0f5b8d51294b60f0914592c3c87a531b57bb42c4a2ab64e08184ab58ecf))))))
(br 99
(br 77
(br 103
(k 7 11 0x44c4b50989ae422675c5d0907b75bed731104a62e1c64b43579095c88bae5d6125a1c5d372128ba3e2263288ae5f6fd1435e830c9449502398f7375791742445d094690940abe26a31252be860af92a12811ed4614388a172545dd64452507d308f2184ea455034111116186cbcea1471540c262612b41c451328641bf489c2457c55f6ad)
(br 138
(k 7 13 0x16e8d8fd85847ad4b775a4c46d425b8bf2bcad09baf55eb78589f0b549a6e8f2fdd647cbf1fcaf1422bd12672b41132546d4931a3c4892a409514491e57addf7532128b9da2243a8ed3dafe162eced0ed5f9ec57a25f6a310d20e3e1268f1024c4eb1f8d931204a11525d8ff119582056e4fd471f23c5495a7f7db0c408af28c4887dabd1f4bea225b492be82b7449492bc3890248add2713)
(br 117
(k 6 10 0x16b1b44426eb52e51f1716e2a4b547c4c2f5fa2d4bd898205fb172a425622b549c7c7d88fbf62e16b4345c8bbec49a862d6c71f88aec46e32ed1aa44cae16e8b23eb545de30b)
(br 133
(k 7 13 0x3ad7d194b4579e329a1c242371115e78ca686b523293bec2727e8b58dc7d0f0b52e5fa6a96e51cfcae2870f272a31471b141adbf55e16ab7354252b5adbf5e28923e89856d0c3b5098fa8ebe0b59fa1f4344c2d6865b90951c7de297075568226365bd4c5b97e9323e5fa8cae0fb9c9d48912651d6c50cf65ec94425170f65b9452651cdd5e28c5b88b9d55b4308d256128bb55e331)
(k 7 11 0x92add5e47c4c2dc519fafb25a9c9071314217b133eea298c6c24ab7356b6f144c7c4ae1e1231912e2f4b598c26360af98c642be631b7dbb4425f610ab52843aa46361871b01d58631cf6870f23618e865192b61c7d2e3f423e638c9fafb13e1f6838fc6c2de56465318dc3d12bb)))))
(br 95
(br 117
(k 6 8 0x3f4ed1fabb0fd458fd358fe4cc3fbf4f35da84444fb3f8889ec7ea228f7b9daa915345a1611199a0c267113aa2deead)
(br 138
(k 7 12 0x7b07f5091356bec24d42bb0a1205161424aca456e4f178d881153397d8a112b2945c9cbb47ea22226911c67275859111c49508b9b51aa10fb45e36915da8c4793138889a4423c6b25e8b9c495498951c5768d5184a9fd5a2168da4c498febb5087b0f6293337d9fd52f3)
(k 7 12 0xbb0fd355260949ae133911635c6cfd51c2c569762eced51bec5d8a315e50a4e16f3129849e63b5f624c3888d9e6931d52aa3859113548d9e6a10fb0719cc2e4e3ee36a35dcc4146ed7d91b7982532749a671b12512b098da8d7624cf30759ba4ea30af4993b0e2af2b67dc9d4628c1f526af79cfe167b)))
(br 86
(br 97
(k 7 10 0x23ca88fb98c6ceb0c243542081369374ad4930a3d6e1118f9f69513b3ae3e446562548ba05f68f3fc5422a75c64fd4588f9f6895191b21e2de3689075458408eb2b3ecff150fd4463e8abad1eb1035a1c7d9d68313589a2d422a298a231f44c8ca2298bed2af7)
(br 81
(k 7 11 0x233132827ea32fb0d618d16263251fe8b8d8d54d4fd465f71f11e1fe8b212978f9e646c93a328b11f96a3684a5c5250d969498cc56262830d22a98a32897dac44b9251ad1247c4fa243fcaf35c56261393a92b151fe11d5e897dc2c849098593b2828a883206126b42e26cf)
(br 117
(k 7 11 0x1e62216b117b8f38aa3c3dd1547bec125256231f06388a3c18d1efb9991542de614f5897c4cd355896e8f0c6232892c4be464b722f0b35a7e268b0cf09aa3d6267bee320c68cac4f72828c84798e6acf8986327cfb11f44cc679a2c7dbdc23f330f799a3cc24adf6cf889253ec9d9e68b0c223c9f45d262a83)
(k 7 10 0x8aa36478889d52b332725363227247d4e2b1316e5890911319277310f7117b83f86d478b71fd2a1d553538a9193f499a57112273513b3f9fa8f67a0c184309f67f12788a2a3ee12cf4788f10d84a5c1865615e7f7dc544acfb88a264acfb8a81fd1efb84b3d0622e89a1a891fa89a5c12afb9fc2c2f95e3f8fd2dd1e2de8f11eb742e261fc7ea4e3fa3c1c4fe957dc5516f3))))
(br 92
(br 117
(k 7 9 0x67a3d1f44c4451e8f847c5e261ac8d9fb1f102464f17e86f0798b916228f49ac4588fb0fe41bf4f35d889bcd2624c8ca22cf1271b232253177e86f45e22f747a847e96e46c39c5c3789333d6b110de92a2e24ccf5ac4d1e9f)
(k 7 14 0x4ba1442652b71ec4782047176a5c8c9da898f929252a6a764963684a2eb107fca51f92a2e898988925c3fd126b1093592544c4e16a308fa5c7b23e14e56cf8884ac84ac6869727ca17e84b91b44c7d46bb1177ea1244e368588da2e84a5d625d9133f50f14289c259ef30bb2125db3d4224ebb122ed11b769ec4fca8a3f4d8c821e6aa6c6636233517ea2546fb))
(br 93
(k 7 9 0x30c61bf42988b999868d8a198c9330dfa23684cecc3212455867751c7c8ca523ac3fd871b8890946d460bd4563f1b0a68dcadfa8319e4ac7f7587fa0e3647c19dd67f26a4d4c65ea0dfa24ea797c8ab3c8aa4e7f7980df279f88d20e2a6d11a31a2546fb)
(br 97
(k 6 10 0x79a331524c3edfaf712e7589abecaea6a838d92542498c6c9291b15222eb47847c6c9723e899f61f7254363315518eb11275a2a8d7985d0be41a3446e3e1548595a5c7d8714791f2372b41badfab1)
(br 125
(k 7 10 0x2768bbdcb113b7b99e1ee7f215623dc43c541fe2af333d5e830fe7ba167988abcd9e33c44bf48591567bcd7a1d67e9198da148c91b989d6d50cf4ee3242a3c42e622bc8d1762a67bcd628b0e24390a4691e2350618c8d1542acc420ea31923222efd2362a85abd12a3)
(br 117
(k 6 9 0x23c88a0c7f1136a91b478fd227118ba4c1c4505177ecdd1e5053389846626505fa88cac19e79a16235d41ac422c8aa0dfabd)
(k 7 11 0x71252d51620afaa31747c566e1b46b224929094bac63e4246b8588da12b121a4a527151154590b57a248592543c9cc24d6cf89a8c8d91385845af441abc57927138a80ff1595a0c8aa1251893c2516bd67888a1a8b2121fb2b45a3c8892784a2a8d8505fb0d1171195a0c33e4e495418a90d84c4d62f3)))))))))
(br 94
(br 93
(br 83
(br 96
(k 6 9 0x1fa51c24465fa25437a2f378a87b28cb7849cc42e2a54ca38cbfc999338fa5647d3191bc443cc643ca35b87d4c51f858508fa43d13530e691a66fb0eaa38c8a1225fb1b)
(br 81
(k 6 8 0x8d91f4c62ef123646e2e712544268242445ce31b9891b78a6445e2a22f15a888bc567e2475945e121bc8fa7e831ee36a1)
(k 7 10 0xff43d09266a9a2e4d89f47e161cc3ed53509b6331b08dc2d3242c9a9ed424c4e24d41fc95989c4919314a6169978c1c48d327893348c44c5ce246d6f08939c5d42fd13f8d93147cfb2632b13139c6ec622515217312624c4da4c5131ba981f4e686d041461287cc43f92a47d3146bc646b7)))
(br 77
(br 120
(k 6 9 0x8fa36a32868d90d43d0991897213238fadc4dd2b85a1e8d8cf07146cd49bca62e24494a663efd24651895848a30fe38c8d6a2cb312369592b91cf48bca53307)
(br 141
(k 6 9 0x83aa27121e254995a8b513d39c3ce33104bd14de43c92bf53ea100fb494c4c70f5b89726e893793e91)
(k 7 10 0x11724a8c9518bbf4918579c64a2de57150fd2de562bcd398c3c8593f5445462f31759410a191c65fa3cca384892c2c8ba32fd24709282989fa5196f1539cdc8aa12425463ad095b8eb33c892440be994fa3ea17e89127e84a860f2908aa1e7127e915b8a334d0f143098388fd048bcc48f8fb98c5450c25e61c4578c2891324590644a8469a45fb0d)))
(k 7 12 0x7b26ec10891fc8b7e93b8d87ea661a46ca37f87ebcca31e70d3bc7c519fa26f0b39a3646c47cbafd8689fc551b28c45939a9a56fd7fa0c1ccff46d8247dfa1826f33de63044d4defd4187fa0c869dd46fb04c9a71586a3643492bfe721071b12a418ff0d8484c9fc9987f519a7250fe3b8eb3da54a19a65f085cfd2b2ba0e5307)))
(br 105
(br 77
(k 7 11 0x929e6505330f263072a2fd2624c447a864a43ceb3f6821079890da09c4615a8612624c64a43682711fa79a12810992aa1292a84ff151d614647c962a23ea3848a324a8f8784fd4d2b8dbb41d648c4ca28a0c95730f4c93923f0921b0f0973dc4d464c48ac3451c25e604c903413c66f232830f0a8a061278c7dfa4a5150919ca63252a652d2311e4cd4cfe1035351c260ecf)
(br 107
(k 7 13 0x2dc8690d7ea369f09f4a9421fe972bc47a7d13150fe3055222c458832128ca82989152b3fa656e2655e12ab70655092ac11414a5fa8da253f0b09f8d88dc2d0f425322a49510998a644c61687a456eed)
(k 7 12 0x3f4435099ea5241d2b8a9fc3048f458fa4ad134ca249288f8d92b44d82ed1139491347a1acf1fe8d83fa0dfa1ee4de16899cd1b3fd8223e8b0da45b3d1e9f1d620ceb8f9293ae0e1fe869d71f0ff92a13078a8494ee15d063fceb35c7d13769093ac2061623f0986a0c86c4c94a1307137435168f67a8c265ee265096783fc2c47bdd6e132cf5787f3ad46b9)))
(br 81
(br 103
(k 7 11 0x2a257a6c54d0d4dc3c1557e45d372708ba053621a8ba057e45d430908f8a91327aa8cde128691327e994948b048e6f594093750c2536544fd0a12061b095fbcc359291168aa128141840c95431fa3c60f174d8949e28d5386b0a18499449d430d038a2e723cc45ce5258a89ccde128108194a2e93bc57f0b22621689d45171378bcfc8f85785a2d362624fe520e278ce5162064b0b44d7eeb)
(br 83
(k 7 12 0x1c6a250c541ed430909994bc454b0460a628b89fa0c13f8aa84f19c894cfdfa6d1e28688ace494bf67e7b5fc2c183338c8a11434121b313062a2e48ac3612fb11a21b534fc4fd7e7b2321f73f3d8bf2a5178ad44e2132a922e4f50b217395457e1d53d1f75145552719888f47d3145c9525298a65e22a68ba7e6f22c9f9ed421ec832849506545aa5831b)
(k 7 12 0x40a1abf17eeb03fd0ceb5c845d1a50d1740a6d5e20e235fb171078a9fafb0e23c5fa23e719ca2c3892943484ae542494839339ca4b151399f8b936c2502789314a49ca2c45c95d67f5fc2c45484a73074089190983a05721c44c51f8d8e69110b3ec8fc6c7dbad22b95b8859ed234c49aa17090ff38898c1ca8a7f25509392167b40c5442d022a6818a84961683a066227f0794bad7eed)))
(br 121
(br 103
(k 6 9 0x4250d0b94352e45a848492e75915424eb4590f24aeb12f095ca6c41899868fb20d722627108aa1f4138c341c682b907d4c4a18fb418790d0e3538a891c355384a0536af)
(k 7 11 0x10d46c46c4c636674d91b45adc8d8fe0e63391f45a369b5b88d9023ed0da090f9886125647a1a7112ba9a04fe9b5791754d0d5fc5422eeb3f87f2e422c246631b8fa1e9b5b875a6c759fd7e0c14592e831318da24bf2e4206825150f9884962a8112754d03313f88117286d053144a6d5f0b))
(br 117
(k 7 10 0x3b50b085cc6364fe5307216fd1320e70b60a7c3f4c14f9152173f2168b1e245d72fd4db3c494fe27c33a6dda0b948a7ca911642d15505293fa85fa47c76c953120e26c83a373f85a27291421168146d3620693154cafc769f64544c93f0b6b839a4489a2c89a641f68244dda9f5f9234ac98d4ca9a7f0b21ea18e61232989bb536b7)
(br 125
(br 77
(k 6 10 0x67bf43b4895bc9c5ba3e071135228ca3c98addda53c6c85899262ed8d90b13f4cb3e1207323cb65a9c428271226990e725aba062a11240d0411281a0c2c5048bd44e24952f16f456832340b3dfaaf)
(k 7 9 0xa91524c9fa1bd82a7038a3cfd3054eaf24a8d951185fa5488f06b4cafd5e2244c636ed3dd6e0e3330a918e631b091cc636b72662668fab854a3d3f849312dc8f92f99c6636c1282504e22fc5f9ec8f509454dd1b60bf54e8b))
(br 137
(k 6 10 0x7691291848944bf8a9158782897f1522516236893b52eb721ecf0ed8d8a73b6121029923e2a46c4954138c568a0898a9845062a715a84cb3c8a9da67d061e1294ca9de2af)
(k 7 11 0x24643e86af17e1ed5e26273539131b15e22e1fe6294abde21e25aabe37070fe25c41c55076b84ca127f2867325c8b6782724d113414ca044cbc4a19ae86a6a35d43b89e22af0d22ad750e827157bf422c17e7e971453f4ea44abd0625c18512af13e5f9375787ec7de28b9193f27e959ae3b47ea266eaf2468ca62929ae464a9d053195c3ce6b7))))))))
(br 134
(br 103
(br 105
(k 7 13 0x539073ce1241cf35da841fa9b1e6a18494eb907153ad49ca6213681246fd13e4dc3c8790b4ec9b8f92d43e266fa084993f5b11f08a1dd6c0ecff37a98ee4fa6c4786f1fc878fe774d88344d3f3b8484aa8c1dd029f07795a4c27c9ca06568f5a83ccc48392a714454ead)
(br 121
(k 7 11 0x5f97657a64fb2728b12b5797617e56a0c53e8298a567f0b1422bca35682db23ababc4bd23aba7ea31dc9ba2d370917626c2c536a3123a092f6b9f6af4089bac428d6ad745bf4226ad255463d9761dd310795697256d5e2b52a1fcb12ecb93bd04b6941899133bc25370f)
(br 93
(k 6 9 0x26e461329b27e95858bf3edee0a34d87f28d7f231072b93c4458942131a191585a653e43c28de32d4ac1c388aba2d325f891a6572fd)
(k 7 10 0x9ac3d2715e282af097102afa0ab61e505392a656c57d4e7309255469b08b93a0e4e4970c240abd5a2649fa5c4c91740abc505628b7e8a7a053109b4094339053cb6aef11365389b29cbf9fbf4569174d89ca22992557f2751c2c2c5fa41c83c544bca0c8d3648d155852624697a6ca745bf55e0b5889fa464fd0ff3556a4deefb))))
(br 93
(br 74
(br 106
(k 6 13 0x109084c8cd353d0407f919a7091a6f717f270d3539c6d251a1f3122e7b89f28e3711034d4f0f3de8208753a24859d6623dc8bc9e5291)
(br 136
(k 6 10 0x2524a67e26cbf98c2c4d8790a26728c7b5fc8c2873f9593d11f4fd367591bc41ed7e4fdf6f71f6538995146d244b52f839a9d3e5744c9876529c978f85f1ed7f1b)
(k 7 10 0x69c24948ea1ec758da8c2865298883c26c2f31294ecf3989e243c78c7c4a60ea7b0adc8f851936751373b5b885c6d1514e5a9870f0699d54e8bbc451eca969179ea6b0983841e7e41e1e8fa6de6710f3a090f21e4f97f1b03dc268685c1c5bbce624c4424fef3094c5617075092313f4c6171b25a50d0b9ec1de299)))
(br 79
(br 83
(k 6 9 0x122d52568da642450b8d84c91248c6daa0733ea648aa36912256f532227e88da22915b88da45aa21707354b7212fd1fa85a331b4cc8c4ed294893146daad3)
(k 7 12 0x8d9faa1a641fa999bc1c509122243991b32a456e1e4916a95b1159ba0e7313150513430e6237113c4d5ad907a487f0baf13541f4a22e9ce6f234ca6c519aa26efd5094328c8ca8b234cafc225fa22546036c3e82891071b62e916a848d0ca197e4dcfc78a2446dfa4a511a192d1fe17072868387b5f87f1e2894dc8d32b9))
(br 69
(k 7 12 0x354f31e62dd222dc2fa656b3f0897e9e617c891e6714cabc2dde22dd15225331f2fc3686d1ee2248c9706f3ee9e1963e5f99c4a4adce47d97f412a8fb2fcda9917e7b7e848ce2fb0ff1f0ff3779a842467b7e92346daa22447cff91a456ea7)
(k 7 12 0x41cf32d52e2250751ae4075a1a5679a5d1523e87884a0ca307184bccff07588b51aa519e6971467e8fb79c54318eb0748a6c1e2a30d342de3071a6d53f5120d596adc96a8c42d3b4c56e42d0747d0f6ab4d22a727694853e52f7889292768ba5244d6ca08bf94c55fa4249fa1e7b839090e3151398ac7c8fc3de6a1))))
(br 105
(br 83
(br 148
(k 6 9 0x8ac4cb72b450ce425c6da5c4448885a573f257317ba12d51163c912488651746d50bf48488928496a449585a5707)
(br 157
(k 6 8 0x97244a122a9c96e4555a455237e84492ef70db1f6ad041bd464555a1164a944892456e112f74f5ab31)
(k 7 11 0xdb1b4993ead3544c4912266a2369324622b7256444fd91895226364adee8a87ea0e6ad3e1623f4b0fda0a232b46c8da3f0baf98c22e5e9189aa17394888b2373523f23038a556e4e55b0b78847d13390e248adc4ba5e8592f8aab448bf44adee8fb5682036a2e3e25deead23e45a444b9eea9889d41e288cae0e2233f4c5078d838c6d07444fd919ee5062a87)))
(br 123
(k 5 8 0x6183bc5461077989e2899d847a2c4bd16c311145a12973a898c244093eb511345b0e52ad)
(br 133
(k 6 10 0x989e2ad0a35c879a4c9727c6b915899bd5b411520fd36c7ca0c4ca0a22989418ab5c3a851ce4fd448f38aa0c28cfd448899bc7f3abc55a8b0895190713151a249356856a7daeb5)
(br 138
(k 7 12 0x849c4a90714092a448714dad4839fa1fc759c841cfe7584840b0c3f9766243c20e771f1471309d8833aa8c9b4084d9fc93083519d5172f26e87a46fd045cbdae23c972549b1028b24e3ef3a0ab449a82798569fe1214645ab456a4d86a1)
(k 6 10 0x1094ac939fa26cd784c8c504a0bcd295689b212284b97eca443e82f391878a8294ab4b94b9390b57eca45b86314675569aa2b6ad798752be9dce428eb64dbce1f4108b5b83aa774156bc5131f)))))
(br 97
(br 123
(k 6 9 0x2a4991f6fd08b549424548dcc532bf15246c88aa5324444a9114caa56e25e8d8a19daa5faa727229c8ba32fb9f88dafc46d17368f6fb236a7988812852f1528cc6c7dbf62aad)
(br 138
(k 7 12 0x1e67f03b975629722c225622254207f84a369cd7d02a315a51a1e9c85f92aa38dc6421e45a36950ea2fca736a6487a368998851a6c578fead408ad58adc46c26cbf799fc8da9e6258aa44c916106a4ab5022b4a75885d106930ba36a9d42fd)
(k 7 12 0xbf44c1073f91bf417e4badca39f84cc8e1e8d879d051b44c7c7e8891f73f51851c1c4260f0f109389114b8849c488c7d471b4a89fa7283a8c48ca11299192f119f92b57bf483a465092b98c3c4e54227e91bf622988a14463f1b54a9c2dcf32b4f10a74bbf6963ccad3c422d424ad3628c9753bf67e1c4fd2b447d2e3fa6c838f3293074daa61e11f7ea2c45ab425d5245a6c4b96e51a9e36b1)))
(br 121
(br 87
(k 7 11 0x5ca044fd02fd15a262894d871548a92fc5b9417eab43ecbe09a993ed2644a6d02282fd2567d9fd431501d622a0cfe561365fcfe5235e364e44d9ae44d2d40d041168356cc444d1620f314acfea18ac2c7d92984884a0d426b87ea2b171fa8abec978fe186b656d2f094d89726d523f48a89fdb65689a6d16b1)
(k 7 11 0x2d4b1084a5d631b0951093f9c41fd02b58a840c24262718aaa562a30d74267e0931129ba0c3c88c6e3e1373f1368fc6e16236931f68f877a7a268b0408e2ad458951168951b5c49851a549fa3e8b44a6e2a43d1b1464b9370923e9f91b1fa3fcfd5a8b58adc499292370b085a04954984ccc47d92a81132a13fc5546bf))
(br 125
(br 123
(k 6 8 0x9122aa90fe53a2a9311541a2644d2f53a2c508875488aa052623c7b1134ca8438a2a41a26ad45abc899151324a91b53cc526bf)
(k 7 10 0x1464fe46fd1fa5b923285114c5531b1aa5b89b20e8f2dc8391241ca73abf55e46d092254611b45ade8eb1123518a3222a0cac9e8ea266832357857a245b94622c5fa8dab3193c2c5694e3f5271271b5f85fc6d6e4c498a82ad08f8dac484a36b72829c883a549d922a798afd461328bcc4506720b191d05fa8b22e8382e8eb0b9c9417ea055f15))
(br 81
(br 133
(k 7 11 0x20e9fa369908b8fa6c3fd5745929263159f91f8da9c4e5128aa0e1373a9428b4189911222b294c60f1707ea72899ba2d360ea7ea368953abc7ea364a4915067e0eb270ea53c6e6246c88c9c1d52a53cc4184a153893a366d25498a82889d5333f3d83aa548d91b4aa9c94a62408ff1783820491286734f05392b1b98c5c508a17ed062abf)
(k 7 11 0x4a45390f2bd135b052e83098f81ee86539630994c8ca7a120ea4cade821225f94eb79cc5445e0e1d4896b87ea24212715ba54445359fa461b66283aa54e25c78a249ca6b078f8b52628c919153319da46a70a92854e5553d565630912798c5e2b1b))
(br 133
(br 73
(k 7 11 0x12709891b8aa64ad14344d327b7b8d514110339369e2ad089ce62a1546d50a6516bf1ae09995a528bbf68614e8b14e136fd3550245a64f629c56d4e99263178dabc3dd4e1e2bf4595e1ef4f2266b97e4aa2c53deea708116ad65222aaf1319c8af88c9c2fcfe8c9417e85f25c539b622a1cfc4fd4e2048b2626d5fbdc53a3e5fc6d32b7)
(k 7 10 0x5ac9c8393f1b09f3992e2471f0752666e8f929266473f45adc3f8b726516bf0b1236838f6a95388aab455d16b727e22e4622c8194bf68218d6a1fd1509f3fc1c4093e7b1fa4f916894c9131fb4315398c6c7e8fd509027895398c1e2eaf))
(k 5 8 0x8b2bc1ce1e2226aac493ca55f232822dd6253a5c212a0cbd1b57815e8187d0484ac48da456f15)))))))))
(br 139
(br 97
(br 84
(k 7 10 0xfb10e44d16f70eb3b9f6930eb44c8abed26a123628cfd43c4b8bf1b58875204329027f8aa6ca8a623ee2246deebf1f61f6a39b8ad28e5243c94dec4dcfb4985b4390f4dc8c7dbdc43899306561824c947317d9ce36a7)
(br 74
(k 6 9 0x28d1b3ac51847ab5d71f040ab4fe2b4a34dc5421c8b143409fd5af70ee43d1b4daec2ec608c184a8e6e212a39487f4250f4790954428d428893d11f51389514f5833526e36a7)
(k 7 12 0x47c7bc4c3ad350ba8fbf5628f2267884ce323f9257eac51ead07f8a8fd46c15e368f14647bc5625da6c3c5468d899284ad8a88da84ad7bafc23646e0f350a34788f22cfb57a343ee8294bf5622c48f9ee7111e1d677499eefd0a38f84a6569bc544de2aeb478fd3dc0bb254de83157d9fd5a46c3fc54f75f91f15b151165185f224fe454fd20e7edb51f4bac53681)))
(br 93
(br 74
(br 77
(k 6 11 0x11b3cc4fb5428d0742445662eb9b9aa2fe36710e2237314b5aa4fa44237294f64646e2a22b1f4b89928d9e4a48fae44fb55d71111146d0707f4499f434c847e22755191f2fc1448991a7daaf1)
(k 7 14 0x798eb5183dd09919d71128cf335c7c3c68628e3f07222fb222519e6304f33b8cf22a7f7d9290f394c543fc242453f1b83a843f8f31e68db0526264318dad50ee318e6c14f83ece71b1e2cf0f1264fe3b878a4f3146ceac151afc8d91f7891b1cd3246c47d1333049318e28cc8c736a84f94c3edaa8d98c839358d9cd824257911b9a83ab061331284fb0c16a9093056378c7d46a7))
(br 79
(br 92
(k 6 11 0xf11e28920ea107e9b4ee444fd35912a30593f8a70b29b3988952488964453591b4643592353c44da991364c96348d53525715453d468a4ac54144875a4646e0f2944522d5)
(k 7 11 0x4dc2664a5fa739bc1c1d661469424490720e73429230b250d07a49074551b9b9cd321da9491ba1c1c488a244c8c47e46eb6aa6c7e98241c48a8cc1398fd26c4886d42994214cac18d899788838da9924683a44c16aafc4487ec6d073987ec6c1b499cd512f11224d542736086d0fa36a648daa641cc19989b91a442326d1fe462628c9b53599a25aaa7))
(k 6 10 0x79c7c4ddfa79a36fb15e678fd15e8907d94dfacfa991b19e8fc44d526e67a3efd919250ff3747de69b0713c5320da1c5831b50afc7886d13136a44896a873354f12167ec6d82a7)))
(br 81
(br 103
(k 7 11 0x4da04212814dc9c4592a3992527c83a56520714c922bf29c4c5829578841d13569ac5684b5354c5e30757a6c3c60e92afd030b0c1226ad478f122647dfa8114140ab5360c192a043052b1108f4089ba6a896088156bf5aeeb)
(br 95
(k 7 11 0x24ce23ac6c9f0ca47a36a908f5487f23d1b27c870722a12653c2626262d53f5157d8f122af3212254a798b54a0a528abf4949e3078582544aa36521f67e9ccaf13f278aa4c848a19488d2a50b98a9e366d1e212647d02fb24f1b8a8fb07545c6d4e24efb7688d8611d5e212a756aa2c7f13d8489524a651f6a19c6821d438a4c7f98a0616c1)
(br 107
(k 7 12 0x11f2c40b53f95f5b94c54609da7e91110c3a902c12bc1b4c13f88157cde2afb1024a95113f312bdda04fa8a5289305150999c51ea9152569129f588c123c46abc4498295038a1c8f36838a1c8f60aa54f1b0f13041ab194a5fa898f840a2c505033746c3f502b58a883cc5da2931b43d07237154a41c51ea9089a4a7d62eb)
(k 6 9 0x89085a048aa84d7072364091556972fb236455f63eced0e2b145a3c2c66e1e3130fd46ceb374488499515252769078587dcde2a8940a6c3887515a716087e9378da84da24c8d8f17e9d512a7))))
(br 77
(br 87
(br 84
(k 5 8 0x22676a1653a5c29e362a70b7ec1c3f42651198bece6525e71514e29e52768498fe47c462b23)
(br 64
(k 7 10 0x3ec33e83131129495b5262af307ea24cfa18fd3c60e7d92341ccf89884c2c55e1248dfb2914994c55e76d0e27e8fd6a841cbaf394884c8d3141dda1e67ea247ec1e1641c50532569fafb0be3f8a126471398fb2648f0b6ad8fe5d44bce2a55d2f25ead1437dbf4456ae7ec1d9f53)
(k 6 8 0xcf7ed4c35c738dc2c7e8a78dc8c5aa1242de31307d589153f8891fcd785bcc4564a50dfa4c5158d8734c496a629abc60e3c467c9e269f)))
(k 7 11 0xf33fc9c44c3c2256a10f38aa49f5890f53c6c4c541858a0a062a236839e6951318da0eed5a856c6d073ccd51496aa7c1024d6a823c87311458ac44e2a958bac42c7f938a78dafc569437ea0e7da262468b13e40bf43f8e647d3f23e4a264958885448fd8d1e817eae45c87940ab5d6cf))
(br 73
(k 7 11 0x22654a2a8f1ee8abec3ed02b915a3ed8211e4c636fb54a9c11f2511f113f57207f979fa812228c8fe7ea3d5a08156bac44572f7102fd7db3c50d5a2bdfa14357a058222a2a4817eabdf64543e95a44ca5e6060a059ead75b5c929fa3c5820a727cda48cc4204954c95b151317b93ec18d85688157973271025c91ef71fa123317b8fd8ac6df646c42cfb8aabde6bf)
(k 7 13 0xa947ac411ed74fb3c7e9ee18e3649c56bdc23def531114c5eed50439cd4f1b5f86094244d5a53d152f2a6fd0fd7b87ec8e2a8f0fda98ed292f729e471b578525fa58b3dd62840ff1542d42fb0fb3f9628f22a44b5de68b))))))
(br 84
(br 149
(br 83
(br 105
(k 7 9 0x46cd51c450c544551e8d9ab1920e41d2250ca485a1e4a60e43e3627e57a3f0b23f0f6acc447d338a838a3e1e4541ddab0f9888f47c3acd632c11336b8a194933478d7305292441c67e30e3f330e247ad6363561f11)
(k 7 11 0x139444889fb2915e7b87b87b543f55e8790f89a369b1165788b11147abe2a464d57b8631071447b3055e8311157a4c13699579ce36fb2523f9451432957847ca14b95f2913f3052e4455eff7e8ff87888d94a2a663b61f39129bd931b294b4d672af21e7e9114c44c4e3073066a589ce36c3))
(br 107
(k 6 9 0x11eb116eed1d6858af42de68b1f62bd0f8587111b388eb6abed6276a6c4b8b776b4c8c93334c6abae2234e1e132b715ef38591111f150f38aabdf693)
(k 7 11 0x79becfeaf1823f439b0526c30fe22c837b8eb22c1b51e4c52940ad47b91575bed2608f8aa16f3075859ee42d1549bed5e25c8aa1612e7545bdc4c91143cee444992d51e936988125e8d93946e3e3f42fc6e529361ab4859152630b4c849c547ea8a9bc2df6445152d48dbb5a63f48da5cd312f0f2220ca40cfe2a879fd869b)))
(br 159
(br 83
(br 125
(k 6 10 0x48d1113788a3226311263378a9cc9cbfc0e7338cb541fa6526676925062224949891dc51621cd50c61c49543abe7b2f67e893afb0461a64e61864f0553d8e637a6436a1c9a8ed9198d471b)
(br 105
(k 6 11 0xd57bc446ac3d0704c9ce6e41e522533147dab0b15b9884b17e3e11f3ab04aeaca9ecc61e26b3126250ca60e4cc3194230c9b98d6c1943b574c6398c141936d71325a84b9984d9d499aec7e231b)
(k 7 10 0x1ccff277312771f0754d9079dafc48c69438634b8710653aa2c329233a8651fa0d820e28707527a0cdad708b3551b4191f91907398adc6c3993222c7394a3eb74992935441e7639c6c4ee366a8971b6531f252a151c2c83a1e88a52445fe28451a6e462468f87383ca6761b4493f443e7307132609fb1f27288843b045ecda7b50a62af2720c67b21d424e63ea31fa2557e14337419ce36c3)))
(br 95
(k 7 11 0x4463ec31338893941cf340bec2b652424fb48d02095265d6832364a5d67da6c409338da2c22d338d91b2673132832cc5027da8ceb0b12946499c45d64a4fd2dc3f87f3d83fa667b16e3dbae531161bdc83a167d881465d6ed)
(br 107
(k 6 11 0x8b0f34d8ff51bec7991143dd67da4c0651d47127c2506237110aaa8d06354714dc25e62d45b9f5d622a6aa6c4cc7f41a8df6b112a2dc51c6da67d9d6ed)
(k 7 12 0x24ced1067dabc11b3ae5307305da12951a371f10efb49b0c46e2a1d6c37b8508fad38582730b409aad330c7988b46ceb6183ac2da6838f86994615e7541c2e0e22a8322a9322a7bb0df6ad1628a85f0f6354bf0941cae8d53f6133785893881195fb0b0937e91148cf33fc55f62d5a611f69879c7cfb3fc5446c94a3707338712046551ac5869b))))
(br 83
(br 141
(br 69
(k 4 6 0x15e5fa3f0b246fb08f9d582a3)
(br 79
(k 3 4 0x26c9886dad982d3)
(br 169
(k 6 8 0x619a757244699463ece67b9b443a53230736190f4d8b72b48f6991f23d470709524c83a3e876189320c8727643a3da620c8f14238a1d46c1)
(br 179
(k 7 10 0xaf47c630c75f23f29071519a661850b0ca33dd34109b28e66d5194511136a8d0f618319f47908f2b4d5b29b47369cc4278d3479294ccfb3f55e5f93d87c8c2bc97124731fa878ed861ec38a1c389d5461d443e7a8708f8798c3e8953a8eda6c1)
(k 6 10 0xd320efb1a62935f899af0f0ad354c1ad8a183a26af0d383c7c23e2628eb60fa50d6cd7213370bfb8bee46142d3142c323ea383830a7ad32b6c306d1c50e3aa8d824f)))))
(k 7 10 0x51c4c579470b34c2274d48d318786094709246fd182f79b889a16b7444fd216999a707949cc22289a2da63dc7ea132315f077da3c23f3b23e57ca61642491bddf62346120e609a49d8f743d1f859b5a6d5))
(br 118
(k 6 10 0xa6abcd3084a16bf9c89c8e29b35e36a3113a690f12a47c6cbf75adc61a1e75850d34518c328ce3094e637070af4d90b3ec8cbadaed50c311ed38d97ec1)
(br 88
(k 4 6 0x1093ec8db0c84a16758d549ceb11e57c6df6d7)
(br 123
(k 7 11 0x56bec24c8b7dadc24c44e76859d68322c9491675a3d5ad3041c6d8244c498fb439171b23e89ca55ac3236253333ec8888f899cc4a666831fa4ce224091e8b758fd2366d222eb1134465222c758d9ed86bf)
(k 7 9 0x1d68db0c6193330e22d3222898d744e6644513619311432346c50c4e13290d72fe761cde624698c265234c69936508b76bca457857b4daef34988b2bc8fb4c41ea61c5169b13620c69a2d6e34c38a0ca9a6c38a2d5ed707b28e6640afceb0b)))))))
(br 79
(br 149
(br 105
(br 86
(k 6 10 0x47c5aa529322a988796087d88a9c4c9319d91394bdc5a85b89a22cf1fa7b9312a7398589baa73946e2a22b396788abf51b94a0489836a9e225ad5785bc443d26539eed5)
(k 7 10 0xcf2ec2659e0734cc441cd32fd222d55d82465298c6c47c456a9b0ed5a84ca530b5bb5c368e646d314451e43d116a847a36222916ac7c4a86acc5220dad544cd56e455111ab1346c2226d6aa371f046d1e43daa891ee47a36a13691343d1b4acd582a7))
(br 93
(br 83
(k 7 9 0x1e25ccd48f86b1b5723f47ec7c9b7887d39a6423eff91841d319aa449939adc7e8ff3c63e28444bc66ac116e7e891c4448d23074d911267072670f9a88d1f4919070fb1b31a443dc88c6d51319b63ed5)
(k 7 13 0x609dc3f5fe4a47ecdc609329539c1c2234346d32444d53b87b264771424a511a194e0eb92223f53783839c1e361fc2ba4ac1e46f11577e876a625f8790f25311758a18a9158d9114dd1b1fb290b24abc60e734c87eca51b08891b488d47d1664a4566e2528da4499a49cd6e1d71126278a4a76c1daa9b))
(br 117
(k 7 9 0x454b514939811e73a49f4b588ac444d7212589a3c92a1e8cae55a44d8207b4cae622cf1361ccb50ab9ae268b58843d365c9cc30551a38b1304d7137688f7b91b1ee76b54b928a8d972512368a8b9888f789ca526b7)
(k 6 10 0xf118c2bd5a4fcf75bca41cd6e1e28b938b71cc2465b1cd32b93c61e43cfd22c1ce2a93a1f2507b949e25cad4a0a5218d72788e69957876a2a2e59f0f0ad264b6282cf878b15aabe269b))))
(br 105
(k 7 11 0x356263b4cf4d90b6babc8f9da4a616b70fd246d54daec3548157d2912950626898f8d744c99ca61644c89b5444d1675889986768f7b913227090eb88a120fa6d4ec9b3ae268f67ab4298610da9515b8d91b989654a6469110f44daa78a256e22c4ed1b36b555a1424ac2d133c422695224dad5036c250f0b7139da3c28495399133c8d744c87adc6d82a7)
(br 117
(k 7 10 0x1da85a6c9292976c1c53e16505627b891122b976c4c7891f41daa47c4a5db075caec44d1e5d91311f4ce221f6268f568ed5cb3c236ed42d6e222cf42d5a2148d9f441c2c7688399c1d62d70c2146a1a67111e25cc2c60a4a3ec4d9e41cf12e5760819497307305dabf)
(br 93
(k 7 10 0x26f2326f1b11b48d6e25582a7091bf47eb0636bf12312b33948a714226d2260afe37070895b97e08fccd2360a254e43c99c1d1108953b052af1107489092130791884c8c4692a3f5231b07d0e69599c1d7e22443ea69111a4890f1830744ccc4886d44c8d4ed50246367eafc50a4642511a1c1cf60a707162888539b5231b253236a848afc3c5114ac1d46b9)
(k 7 11 0x4797e93125425aeb11aeed11b0bf8dca5265891b2fdda679270a73b50748c6c3b4e65799f0f4dc4c51a362fde25c9072125fa8e762b45f9ec538fd495091eea728adc93a3678a0e1ec48eaf2557a6c112af5c97ea3948579ec18513102b957ab41074130a120d6815fa8d9f0b)))))
(br 83
(br 105
(k 6 10 0x30441cf7455827316e83ca46092d899313061e83a3c6090f9889194c6c9fa3e30626839190da2463f3187b546a83ab062626a8f1333147e0ef1)
(k 7 11 0x1aaf70c71b2367b90f85a4c1ce7e78a1e8da6c8f8a147dfe3fc60a2283bc44d61e2663e465ff1b1ee46d1243d8247c8fa22ff99b54c64a45ba0e60bfc88860c7e0ef111f789414453187b564608dc3d36991318d89b83b54c110f9a9ece6bb11130576514ff8786d08d478e2889829713141cc19a9ce36c3))
(br 91
(k 6 11 0xa08d322e621870f46c8b22aeb2ee2242d8299045c6d0f34e3e2632743e1624c9711e8b1027f8a85a88f0fe837dcc5eead0b55d88a91b76bae5e0b524636bb2228aa36978f876ae476c6e1e9b)
(k 7 10 0x8a911759fd0f21e3ccfeb513222a7f1e297568931fd6ad31a634ced3ec698fb34cfe994d8889e6975a8f33ecf71e69721e8c95188bac0fe994d91ed356b3c46e628888abacd321e444818a9fd5ac301fd331f888f120e3ad0f46e22850b946e2241d1178a648fb55363accf132a89171146c8aaa29888d9ec3fa66530707b9ba367fb0542bb))))))))))
(br 120
(br 94
(br 93
(br 101
(br 145
(k 7 13 0x4e44cd3d34933211338388d9f6172904acd50b34d0e3a8fe3c90b163353ec244fc2fd3e162364e933218785acfd0f84d0c1e60e8490b13309a7909464fd0c2539321e4993ec2d3e424539e49987cc429cf28489ed0d0b465330d)
(k 7 10 0xff4d44cc341f4594b8999647d838d31e49998ca450c9d8792b132d326b3383c844ed33878a71295ba6616305ff191224c84c5335d42412cee4384b21d3f3383812e667905bbbc7d9da652e28cfd1de4fa0aa387d9a89937ccc3e933ac87d9ac25831b))
(br 83
(k 7 10 0x10d48c710c39aa4613313b239ad64e21d7297e91f2744d52383c24918ef2c735af98625dff1b51a849191f4d63220f3316e9ac6c98a6b238482de3f09028e6b1f38c653a26243c699ad65392461a66b0946542c110746cc6399863f47eccc8ba531b3788cdac90a3f3311f8ca530b23f0711f9ca7a94c6dfe1829fa0c41c6ceb5b90d23e98a1ab72522dd1b4ae6286c2c388c228652fd23e8694d94c664699)
(br 77
(br 76
(k 7 10 0x1174ad1b2364ee0f1f19e48467cae8a4ad1f46eb76b23634c8383ca445c8bc7dd68d9bc1065f98a3620e0e75adca290948413495a2c34a195385cc6ca4845654d288bf1958850e430715ba1c367a4250746484a0c1646167a548497e5323)
(k 6 10 0x8d19e7589a8bb2926b0983867a3f2946483c2646a3119424ea4a5190fe51c24fad511b51894c5daa22c8f93991a52b55ba4422f297e8c3464618ef8bca48387f91c2546a1))
(br 80
(br 131
(k 7 11 0x34cef9892334e7a45cc34ce6a4cc418e32134d6445a7a106c34ece43e90b34d16418619ac5f20e8e1a7217f8c33f4619fed320c5f91a6477a2e91861c6d239ac2422e993f83dbf47fa652a133424c39a9ec3fa64be187350772f935679744c8c333bfd062668ba127b2668da8ca39fe9930ddf29)
(k 7 10 0x8bca405399c3e6ac10974e5462cb39272990eb3b8bf297e8fd41509084d0cd3ac8699a9dd831f1fe8f8ff8d895a329ac3c95a3f052461be3f096084c52130a648f92b7fca5fa830ff85851a5c28e12426527b8d9192368bca5fa23e8bd64879654ccc53911b9ac241ec6f4ec6582ef))
(k 5 6 0x1072dc94bf45ba644c9173fd358c959236b70778dcd612c1)))))
(br 83
(br 65
(k 7 12 0x264e246936265de0c2995b8ff1827355c6c5b8d52dc994d8ff48cb751c4c3f4d530434972a39a8b92646aa8e467f96f0b1fe2be0e43c578f3234adfa099cd61f2b44c87a5723608710f28f1fe992327eb0636c32165c8fd3790b08f92b268aa9986bf64628c8d1e451ae66aeb)
(br 79
(k 6 9 0x99133838a16a89e8d236a8582ab10d91a360f23fc8e1e1fa8b2623e907306267f99b2c8392945c9aa531b7e8fd304992dce6264132cb46a1747252b78989a9facb26286ade46eb)
(k 7 10 0xc28d0cb3ca5430cc2a111e3c83ca3d1ab1242a0a6a8c9aa28cb91e6720d28ca1c51a3d829d119659094653a23c465466a8a3465827d588a31d660aac28d1a0e3334f51ec3508ab28d724b2460cf8bb0d1e4e4fd1237ebad96083091d68c8cb84a558232c84a32a313d6195665a3c6199660929465ab2b1166a8a8a3313296958c18db0d1e2328b65d1d622aceb11b83a4675a8d7275)))
(br 103
(br 105
(k 6 9 0x20e11f3aa8e12489074ca6c20c41b048fa56d5858a3b04608ef51ce61224442d0677ce484a6c90a4619e56c383a8442490c1d32b9)
(k 7 12 0x2644c48113f234cbf48b93284b54b193941c94a72ef11627281a989cccd0977a0d421169143c4dd164dd8e425df394d893ce41f48b4cd191173948cd46a93547c9aaa7279ca057ea311f6a982519054350b418fd5c88bbf48bb542052385a1e86a653643440a6b0b1394d616fd5fbac43d0621ec1959de28d0f838a128d7e48d2b1467e8a383c3d36c3))
(br 88
(br 101
(k 7 10 0x26c418b93c8fa9f10f4cd1e4d9fc86a2c4d8849330d24e50533424fe7d4f9449184db0e3606b1f53f333f899cd4fd4592126b0942c84a372921eaa8fb3351c1c2668f099418fa3bc3a9333ecd51f0f8489f2748b10b41a64164ea3c9328f8cb0441d051330d1f5161fd0f5184ca667f21a8320a86a6a7d4f8bcca536eb)
(k 7 11 0x44c836abac4cd0941a2644c8375aac75a361338ca532b12e75a0cef7e935106fd3be0ec30a3256fd3ac84c1d56b904adab238986ac8c94c1e163f4d51aaeb2265aa13075587bc3c519fa9713294c1d869b))
(br 123
(k 7 10 0x97226c130c6a9825cb4c699aa50d6e28689adc8ba12d5264f6226b7212d54b89921269b5443e26b791a6c4d9322129d2128ca1a87a6e7e1d45acac16b3f9492b898b51d61a912329e8c32dcea4ec3d2e27582cb)
(br 78
(br 101
(k 7 10 0x20e911061d71341cb299132c3089a0e91966730921e14691a7c8ca468694395a0c12f434367253e52594cc2c309324d61230cacc25234649c9332907f20d87352c88c974814d422c8ca653f4709f3bd8220461cd60e91ce4d626ac113584c8d1f33)
(k 7 13 0xaf08b48887c2616b71367782fca19cca4849098f8ef99c6c2665217e999cc2e0e60a8c50885c1c1c63699afd16ab045a8cb7097c7e4294a657eeb028d733337844d196aa0ea14588f96e911d64ba0d32d31461073528628ddf390cf298390925677ce519608a14d851ce5333ad7ec3))
(br 58
(k 6 12 0x424c109988b89a45561339a96f29063cdd131c517390eb9ca0546bf1198b8bf2dd163f53927224698ce56e226c76ac25029b09fa3640ca4fa1354fb04559468184b2c28e2e25491a6ccb28e12b9)
(k 7 11 0x1172264a60e8b4255646491a6495a262ab2983ccd0969a848ba122dcd34cae42ad222acb72650651afc848d528e6a266469b0a3252272793ea7e6628c1647d26e467fa7c2193169add320ce9113f48ca448d2921a656a1323ea7c91c3e12cb))))))))
(br 99
(br 117
(br 137
(k 7 9 0xd50a16a8cb5a97223d6e9307513388a7d5a5b8ad6ac2c1033956840923290ad2469e97c156ec513e5c849cad1e244b95b929465aa0f28c8fa831114be928ca2d5a12f48a4c49e8e11e35d3c7d9491999a7d96b1)
(k 7 12 0x16ec5284b145c1458c341072b16a4ad16cb5885a9732b172559374367c44948aca6afd8685895a610835895a8b252254d20fd3391e935cad6231f0c500f3118fa7d26b91729b82a2b949bf424d731195ac444586ad4787e9aa88d4c234817e8256c65cc7e22934dc5c284b97e9aa568932226ac7c5ad0d363f499c457f0b))
(br 101
(br 88
(k 6 7 0x1091334f9270f13e2528149c2c7fa1250451cee1e24c84a8e175b1094d61e28e27cde27d6e5989884cd6174d)
(br 68
(k 6 8 0x17642d6f352122b4b789899a7cb712a40ab4b585ca485851c2c51c3d7621e89bdc4088184c2d5ad5)
(k 7 10 0x10f31487a3288bdc5ac2c222f72670b6aab44458a4ce169f21242d725a90b122bb2e53e28699c4487894c45ee85b555a286ad222232f7879114a51985a4427e16b9a69ec4155a1ee3ddab0f11a6ac2d2215662c3c9ca124fd2b2b4fd94c2d033116a075a188d426670f5d82d5022668d5c8f30f082ae69b136292917256ccc489295d95a7d0d5569730920a0c59fcae221033f94ad61697)))
(br 97
(k 5 8 0x10f28c3f65697588a35d8a32571167a84889424489b7b8949475b07f899de5bd3562ad)
(br 133
(br 81
(k 6 9 0x7797e8b4240e2912e57e4a5de7b22645c4a973098f8ad2e4b14cc569630977a5c589aa2b4b93593915e7fd34d5898d54d894ce458d34d577a2445d37212bb4d9decf)
(k 7 11 0x4da5ccf1724d886a4d435f9ec558b52e5261565da8449ae63e0b93da4d7e1d45ca525aa3457a0536fd14d25d624cc5890988d0c88c4d56ad156498892ae262b4952522e69a9377840a244693140929535130913944ad536b70ab5088fa26ab5684c522ab0ab4a522ad2857e05dd0e6a40c5c1ec8156c2536d5))
(k 7 11 0xbf11f2fcef84a8c8891f3bd62ad09728e3e1fe915fb541431116a22e89509728d142b17e8a6c447f93350d2eb15691920a88a2e9b6acac2ddaa9485095a6323494bbcb716f4d58824a5ad6e52b735536252b724c5b956c512d22ca1c24444ff29916795693b15b2d15b0951ac52f13)))))
(br 119
(br 93
(br 88
(br 96
(k 5 7 0x8f9252ca5c3e89728d1243d1b41b5c13345cd6362654d4d632133473fc3ecd64acb)
(k 7 12 0x12524acb0b5484ce3f8aec6d169904164a8b2ca1aad117a19294d5fa4a5358dd6c32cde42d6e4a485c64b22dc4f926cb2161f636a39ad3450d5a7e8b7858ad3f6664a4518b92a2897ecd443d3356890d65294ccfc9996a2b61e4a53551844cd5fb4d8da5ccf23685a765b8997f8a3c86c607f4d62e8498c4ca1283a190b24a9ea529ac6d464944d95b2b6181fe7f25d5b492521968bac8ff2113b65cd66707))
(br 76
(br 148
(k 7 9 0x2de7f07116a59439fc2c2f8933fca645cffad851bfdaf1b1093e85f52d4245d1b16f0b2168dbfc42d1b7f91b5bc1cb371256a1a2e3fe7e678348fe6597e5926e0f212168d90b41d6e24a8dcfc2cc1dfe95)
(br 130
(k 6 9 0x96c5d1f21225c898f96999c9441d1f969331af4792964499318ba3e27e6986f3fd8333929b496a3f0d053c1da62872b6ba3e2b3071a64594c83916699fe6721)
(k 7 12 0x14343499c5c23e9395a670f1438f86d2566227f1f86c2c418fa1f4ea51d121332aa2487a66519f53e19f334592d49485c6445d0b9690743e4a42e322e613712285bc1d1b43c99c5c46c8dcc5194b4de4668e4656f0b1254f6360e6419470b8cbfcb22364ce2f310ff51e0e87c941bc9b85c64db4d)))
(br 130
(k 7 11 0x266a129c50b3c56d739aa7c4e93b4cd42c32524a672274892b64d612a12e666a3139489721b51220e7924a95a528961ab443d21448504a6a733362a24b94f890ccd2546b2c21e61cec55d4394a3f0b44adc2561a6669f30d421653949441cd53a1b44f9873505193f358b8a38f9d4518d31fe4951f9accd3e272a1619a512c1)
(br 70
(k 7 10 0x10942c3d92e56d131b2162131b2130b44adc4ce1e4ce16cb0b92262e2e4898dbf4217174268646c3199f2569850cec87cad8618a44a8450cec398a761c5c50b3e670703da847fa263614e84c6c29d130b5b8892670b659332671704ba6d222247b50c6dfa1fb354849552428cfa6294e4da44539967914628717424c333933266c334d43236a322a860f29)
(k 5 8 0xcb0da4aab424cd34cd3e24d2a25436adcc356a2428e0e32cfd4990b46d6e91)))))
(br 105
(br 83
(k 7 9 0x214a32b449bf507212898b910ac518b2983a348d8ad368c144e8220e49b0e5246c94c4c4895b0791a643063e099839834789849a64ad0c5469864cc1c89a3ec195c1411944e8e4e519919d482a268da7d82d5)
(k 7 9 0x414828d74cc7c84a0acf065a4ccf8281ee0f2121282c7ccf4cae44a8c3449421ae4acd74aa4d3212b83b0d8aaf1494960a3563e1021bdaa2053216483a05869d1fe8288146e129394889b0c4e5124e6664cd2621a8961c158aad))
(br 97
(br 135
(k 6 8 0x1351961124d5828f9dac42654e26b2b0b32358cf44153a081659fc0fec165a8d621832b09d2252b60cd441c44b060a4c9b54f33)
(k 7 12 0xb1252ad0fd948992b61b230fd58a0e82cac2b6a5c4d239499e44c40c8d5aa30f6534c1a582c9027b0b240a9b4b94856b14102ada5ca6462c40b1206af07162fd5088156ca47e905135206af2983b1656af16251c60ce44d5832b538a10cb20f55418fd32c45d5950c1e56b14589d3054613f48d0740ca4a4c144498283ac44091342532183134650958844d260a7f107408cb22484a32c158a8d5b33))
(br 101
(br 88
(br 96
(k 6 9 0x4251b246a3c3c3f917332128d892c8e1e4ad4123291a4e8b2761464e6b9fe669f0224fb358789ac6e124d51b4648c90593d8cd72830f9992346616a3)
(k 7 11 0x23286a2c435214cc3c24c9b13233a7e1e13e4dc3d333f929464a3c35165109f8494d5a891a7c27e4641882a9ab54999e1e424496470f13f333f92b14d49c6c7ec8c8ca0a84ccd161ff1b4244d6370b2468596a4d63684c3c87a364d612d751a248d9234d88490f333f892c8c28f3b3fccd160d7290ea86a532342c1f4de41521b193543ccd4707))
(k 7 12 0x43d5ad5083a055a56d075c9351468160c140fd49a131b5b905146206670710740c244ce323f63684a4d5b2911b1270f25d321234f9270f093999fc24e0a6a86f48c934ca5d5a253091229915784c6c8493148d330f5b84c636994156a1330710722502225aaad12d25b234cae4b520a4c448cff3ace50f4cb05470b08b5b8791168121e20e8124e670556825693a4d334bc156ac5))
(br 81
(br 133
(br 103
(k 5 7 0x99ca48ca52b1b54b52526a899ca672bf17e47cbf28672c1)
(k 7 11 0x272465296aa84b914299081949621fe7527d33072364a55a4d61e27c4c9643e9165a932819ca246a962254a728532c10992e636244990f6264daa72e6aa232536127525a98a648fc16c616a8906744a64224754cae4aba9e7208cb554e4c51f849d48c89522662994161eb7272122d5122998d8d54cc1fe99a6c6cf64a446e625365a94a660e3544641d6c71b9ca6582bf))
(br 141
(k 7 11 0xbf47c5ba9c35e7a9906bb063e264891068787b21c996bb054ed51324994e2349929c56a4d124c5075f89d24c49c24488996ba9d6f2922e35e5235e6a22f490d5a4cf5299182b73584b5e9a16a9b26a4d6522b24ccf5299182ea6b09a6b5d2e2e4a74cd29839334f4448fb352b4535172673584b5d82b1)
(k 6 8 0xd521a4192387a6445881608d53dccc3061e6aa0b1f2464bd231831f5bac427c93448a7102ad284f60a74cc1d7e0f75b52d6f29)))
(br 133
(k 7 11 0x2469908148d325fc6c2d4a294e5aa34b10fe408b591a655f0717e45ca707f91a655ed52324e646464a09225ac8d2e163452af09264b557853932912d6364644ca0b1f4c52387adc9f83da0494d0d5e2c4992d4102ad9494d4cafe360a12b4f7331231b14e12b0f4cabdaa2d412e993688b489235acfc426524c929265222656b1b1194c69a8291912b314cc3d6e93)
(k 5 7 0x1432924611b44a4c14eada5c8e52af091c3d6214e48c6e5228282c3c4154187a5e3eb7)))))))
(br 79
(br 154
(br 105
(k 7 11 0x32c4290b46ccf23e2242d96a7236958cf4d862c6daeaf12526ca77e88da4489112a76a84e98a16488b153194a448488d8590b46e0a8965aec1ab094a894b2ca74891b4150942cd710d9187ea73294161617ceb35e36a744adc46c8f20d8a22282c7cc56b898c2cc511b44aed962370923e6b98a08f47ceb209a53a50c44274d23c88da3e6944c154ec1)
(br 101
(br 153
(k 7 11 0x48ceb43c4e8895d90716183bf5627d21e10729aed7243cfe2ec41e525cac5fa41c4a6474f4ae176706aaed22274896088391cfd588b15cd5420e7f58b5c82860aee1646c9d14ec1878589643e9a4892e60ec5)
(br 145
(k 6 8 0x10d49d1b0b13c912495733d1723e8449630f2ed4e0fab184c2c42d625383ec2d073f57614e5d8fd58c6e4a2ec224fe51ac61329)
(k 7 10 0x1270b192a122c4893054f1b089123313061656c98c95098daec53d411073f9f5625dbac21e3fc261622d8a2a67f2368b1274ad163ebad628321e053d8e7b0f7590529d098583e91262a2c94aa7254263693075a0eb11257fa1ebb9d85887d5dc9458977098d8589127d0b14493160c2616a3)))
(br 117
(k 7 13 0x5b922bb14947891c5c7d6a96eb112392889608891f4308de4d9121cc934cca3354fb492228d93383a0d62d712a244c167860a557641c8cb0441a67110d23ca33254eafc4796e274756084288f07e8db54fb1958883a364796eb113ac1348b11ec8f12ac13c83da0ed52c46a962c12dd12a719e2ee0e28e3e478cf42c4795950583331fab13085da16bf41d1f378c112691adcb1a4699a3d4eb9)
(br 93
(br 145
(k 5 7 0x1425cc1c255125c844ac56e20e910fa8fac5aa9b16e608989298fa25aaa7)
(br 153
(k 7 10 0x22e8db042e5820d6c151c7c888896a8a1254349aa8960a9c254b9316220b2cf2e546245aa236692e45909334a846aa5582bf1124a97224b730c75b17284c4542224a72b688ae58a112a76a8c52e434a84538d529a24956088fae54707)
(k 6 9 0x41cfd14eb70a12557e1cc5353b044a8bf41d72a306aa46623f5824946aafc6aa9c5fb06a626c6a982bf4985c922bf51c6c6088908953b548d91613a44c14d553b06a64946aa6d272b)))
(br 133
(k 7 12 0x4fe66bf0b9a0d33678b9266bf3dc442ae362e48599c1c5385092a2c89544a6d5e2857e5cbf410550a2d7e28446d8a84a0cb923611942b14a199a9d56c11392e6822c439ae48953891cde123148926f09122448fd246367ba1ea749adc8fa0e20c60a543aae57ea3)
(k 6 10 0x4e8a98a12e667073056245c838836097333628b9129488f331058a1458b54e7072a61fa73b188510a5b0c55f9cc629428b99b054e1829d12a6093abf23eb923e56e0e0fb25212b76bac5471b))))))
(br 134
(br 136
(br 145
(k 6 11 0x13d23246d72751fa69a3e1e5192e616870a726d77171765a8fd1d66952451c656214e5aa3d72cf0bb49e8e15e29ccb26d76612c475a284fd730ba093f46c8d9465dbf67a99)
(k 7 12 0x73b1926bb34c678cf13267cfc53b4e3e20e2d55f391365dd5c20d333f0cf53b4e5626420ccb4b8a367ce64f0b0b59ca7a19632d775322e93142d39fc6c558aa3f85caae16658cb5b9a662c4c5389ec6c9ec4e4214e28d733d1725d8ba176992b453ae4eb398f8d30b98599e5cd5344d6345075858b92d59f3993824d72cf0f665932bb28ea89513f682b11625ccf656eb))
(br 130
(k 7 10 0x4ac5bc4c899a644dd62fc5f97244c4d4624e75c4d6f0b1134ad27758991333185b2c758accad3110339122759472d85c1c4882e6765bc1d4675a4218a5d18a69ab69242ca30a385a64b51a642e8e498895ba9e731b)
(k 7 10 0x1d6a38f826e46bb65c2c7b9767591f8590b65adc14ebb9192b13653c8e16fd0995da1e099abaec9ec3ca227b2304cade474175885bac62a32859494f6cb238d81733b17253d663e95bac177371d6a732eb222683237e91f4ac5b96a84c6c3aeb3171fa759470b1729ea923149ebf50bacc8e0eb1)))
(br 139
(br 93
(k 7 13 0x1fa225aa60a9c4ad634d94e51a662e483a6d622fc9b6adac26d321745ca660e2529ba66997e8a12e4a725583590bf60846d129b2fdfa9310747dd647ca89835324e561471f0fabf0c18fa9c8fa0e3047b9b95195a8460b1667111fa629113048891f7ea644488926632d55391f09f96da2c7e224dd1f7ea365160e992929895d132958fb553723)
(br 117
(k 6 8 0x9d22624f13479134dac44ce22a7162609113553611988ac47eb054e05d58bf44ce568fc4572cf2522222668194bf59e1117ea9c7ec7c29dfacf60907090a6d1953899c65270b29ba4c4562d7)
(k 7 10 0x262bf0b92851b5fb04fd13f33dfa46c9888125652af838314629ee226a8abc2e0eaf89a6c24d7e35e362e4898fd93a36bf85a8c5894e7b911628a7162fd2522c6925cb16664ccb926641d2a818584ce9ab13546093383a04629ee0f6a0bdc5c92e60b164e25cc11832b14d52582c599c4626ab)))
(br 144
(br 136
(br 92
(k 5 8 0x266cb26707099315772333c2ec4eccc95b3c49cea155624ec7d32236fd2dd4eeb)
(k 7 12 0x13318ab514f6592b46cd323ea7bad4e14eeb898a73147d19635dd66f26e92912669b9073ae2634d4ea10cb4cd8a2fccf3144d97e4cca7ca596bb488ab1a6cf2ed424cc89a670725c91b3c32e66eb589646785fccc2fcb32947d221fa69aed42196fd2dd62690eb588fd14e65b4d762ec91b3d2a0eb4d923266eb65ac447d36bb19ebf2c8ab162eb1237e9234daec5db4d4299))
(br 130
(k 6 8 0x10735533266cb0bb26c51adc9ca66c583c6c4d8bf2e4cb9386ba4c83ca56eeb0c59c8c529d2232d394951235ccb29d32d3)
(br 106
(k 6 9 0x16f1316f0728432d6e5f99e32d295d8b722727196fd58964266cf48d63191135f853bac91a6c93a32cb5891b43d0726e839314654e65c8c8c9965fbfd7699)
(k 7 11 0x4daeceb32c3ae3f1310f1612661f23226eb658eb48e3648c32dd632e471b7e899bf42ae675909ea66ca196fd99c8e0eb118a6989194f3d1d7497e84cc8c65a462ddd7392671b898bb44c244b1265371b1fa5bbac8989b314bb29e36b50c53f57689889addd74f1762c5963145fa64b11d646d762c597657ecce0f29))))
(br 136
(br 105
(k 6 9 0xa12bc136c565942bb18a4cd2550b04184574b2756090b4cc99d2529408751d69d3cab465875ab53a67850a3e9b5da643c91f285761426d33d8a142691e49914d1a49936a144c9193a93d36c7d82a7)
(br 93
(k 6 11 0x7eae49b1194c90b3f596354b112a659e491a65367d0859fa8ca64c153826eba995c8c127a994ac7c919823d9394f44ce17072327e93d8fa9c3f93d36a6d32a10b93d89b2e59628582c5)
(k 7 11 0x7b0b13144596a41d330b5787f22c4cabd9e9b0a6c3ce60f70f418c5182a78d8c518a57cc153c6c588b562c9e2614262b047f10a2c949164a490681629ec5398a58982fd25666ab09d04c9fcfb0b569721e4c15388da448126c204ab99964b962899a1f070ce4590f49c629af333fb0562cb08f099d364e7e9f5620b51f6921fd96b16b8525625ca6c99a3f1907549a46fd53823d06b12d44789b3dae59eeb)))
(br 130
(k 7 10 0x5db2c24ab1409252531b49a6c559d6266b165c9c2ec9cc4e0e2ad5a2e45c94ebb6091b43c5c9596096246d073053940ccd96c512624d3955ca7608af2ec40cce0e1125cd04990fa628b92c4c13fcccbb139408b914f3949c3d970b15a225820594c9135d2e88f32c449831b498af21642e72525398dab502d3)
(br 106
(k 6 9 0xbb227272462bcf715f2989a6c539ee94b4c5396232c2c5965923e48d4e991fe6092a895dbf4246892657658a1e16257ca62643c2251f53aedff19)
(br 148
(k 7 12 0x9b34c34d030b0af3acd389c9409591926bb34c4e503338589734cabbae26cb15e58862aad6a409267591916ac57fc6c698ff24d7624cb1758d317c57a0c5da54a714e2ecfacb85869a04ff3aca9ac6494cb1a675a9ebe938dbf444d2518a564ff53c6c5898b335591b16325103336593324b235d8b12edd707)
(k 7 9 0xcf226f70a7262cb698cb2b29b2ec2c27abb7ea321971914e1370f65cc617231ee172758590b65853bf5195dbfc4953629c69bde26262cb8584dc2dfb411962e4acd5c5db2e168d8eb4ce0e43d130cb939273f61f41928cb46c89a4629ccb85d3632b1)))))))))
(br 134
(br 88
(br 69
(k 7 12 0x91a56c324f130b528d1225653ad4919f88f1229b29e4627a8f26aa3c7dd71b22e48d134ad2e24f2b679472b426d9f2b75c441771f2332b2f891aeceb33e6e2365da253f0bbac8bb30d332324626e16cf19eeb418891130b48c2b4f244a32eb53bf4568ad5d83c912bbb68eb44549489111d7599582b6b30b3ad4f070de133473f893cbc992f89dcfe0e1d4992468da4e49e8f6f111a4a324ccfdd6cb)
(k 7 13 0x2b422eab28cc38392e2aca310695b0d9e28495a3c9b2b42cb5c61a0dd641c2cbad975904d946c32e95b4910f4d82dd464dc6dae147415690765c2416f1b5189fc6d86256ad16f1b3f57610fa1946ab1470b286519fabb2368892f46d1156c4c8da261fb1b95b0d2e06726b0f8daac4d90f35d6e85a8c244e65aa1246d0b51b2c5a87f147354462e4ed3584aec51e365db0e0e2ed9e77))
(br 130
(br 64
(k 7 13 0x226b720eab34c4c8bf32c75a3683996adac83acd33b936b710756936af16acb27e8384c9d5d6bf9cc2c13149906995f96e559a62b4b565bdc56856b2d6a12e65889ce4ad49ad488a2d6e2b434e0e4e5d68b272b555b1441d163ad7e20f0b578a33ad6acf)
(br 69
(k 7 10 0x3158667a841872b1863ad0b678cf3ad8b39509a42ed4231475569e48391b41c5d9ee67dad356185263634e5ead499074bc62ce475ab42272fa097447d5a44e5e515ba242ec25e26b78f8c332dee23683aec83abcb708383afe1699)
(k 7 12 0x146bb146b917234d12ad1115d85dae55b1719656a9c448d2b50d215b1729cf214e69c1c62bad72ab21650dd620eb969b3c1d68993f47da6a75c8b51d647c9fc6da63ae26a744adc2ba6d3ad8a314d229c629eead44b0c2de360b5a192798b2dee24ccb26246dd6bf24e8dade1699)))
(br 136
(br 76
(br 158
(k 6 8 0xab30c89a162acc39599c5b9fa2fe168319e5790748d6e2dc67d0d0b5c9d48db5c8fa3642d0733e562369fc2d433f646246fd1365fc2d16bb)
(br 103
(k 6 9 0x2869b30c4d83aa55772302e4eb398f8d79193916ad793820cea4eae4c395bac41851afcb93aa564fd2b123a2a2d770b)
(k 7 12 0x27f1b1426585b8fe579d52b2314641d56272ab13abf7589fa5c8ccac5093723256464c22365f28aeb3aa55771f0c249d3f22d221855a117235d85cc9cea16e5c95a2b55e05117cc23aa5577234ae8229c5f9745c97e9d07bae8cb4b8bb28d2b838ad2e4a7116bf759d6730b2162361de86cb0759cc4d2ef7)))
(br 64
(k 6 9 0xab0cf5595f2b18ad72b41866bc6e7e91869cfdee1d6d767d245b98632c9b3155634c3156acb30e7e057cad86c51165ac2e0e17f0b758bf2bc75a56c321675ad59f39)
(k 7 11 0x3dcbb256cf61a84256bb8bae4558eb678ad9eec32ac95b3e3213aab48834e0e7599eab3ca2c489725a97e13a915b845b1441bdd8624447da707053afe1624c48a9c9d8fbad563ad0b0c350972830d35596a126eb34d732b35d9e690eb5599e33c67a0e75aad2a146bb29c2fd16ab0d3272a4c6d4e52426e4675c6516b7488eb33c758eb558eb67c5c34e0e6791b2748f99ed375a9d7275)))
(k 7 12 0x13967a8c8b93920e84b4d9e10767a84c561abc38862c5cc3429fa1c4fda485f98a8b0b6d1c57d6e0e7b99ec39ca12ab139225163158684adc3ae3e44e5e3dd9609b879d6cf0b565bdc21ecb91aee860cb4f646bb3dc7b92e2ee471f5b891aec2ee46cf7e84a8ef2d07775ab44fc448eaeb8fa573909b29e46136af95bf45d9ee24d239fb2e1699))))
(br 139
(br 64
(br 107
(k 6 9 0x10756d1260ac458899ca53162aac111a495a6aac53624a88847ca5facf304a4a52b15187eca494899c4692b12364ce0e7eb1556eb)
(br 86
(k 7 10 0xc54a5074dc4c28651cc5074dc2c7ba3646d0b51afc21e3f947438587bd243de2685c258211e223133fccc58a16a3838a4ac489b151f75aac494a0c25620d630686479fc2747fa1936f7316224ac91c4c3f87f7ba6c48e2222caf83b14918c583bf652c3)
(k 7 11 0x9b2d44caac44d0b558cf20f0b51afc44435536b1758214fd94a22c5252889fa3f51162936b1618cf3dc2c60e67a843050738a523f4cf30692c555885c1ccf19ec320e30d1ec52524a53242c41e5252623132ca6d5f2b0c555855986c5478c52c47b8fd85abd370f)))
(br 74
(br 93
(br 136
(k 7 11 0x53d2b2129a97e0ea94a65367d1d64999e4c875a9c4d652a8c1d1aa127e5266a8d951959299183f965092933599b5c4d6c608d4b89953d8e66122a0a6e4620f3395c7c31857a6c578fe6ba4e461dc2b67e8727e3c9fcda2a2d72fcf615f071571f26d2e35499608ab1263d9a4b2a52990d65f9ae4d9d59f43)
(k 7 9 0x24a48d35839230af44a4c5c8a744cd5fa8d08f99e9ba19fa2870714e33d1f4dbf65246c2899f43129a1a36bf2867eb5d269911a18caf2ae8617eab11a44a9e661ecc10a746a254611a9888d8fa9c13294a127fa1b5c2251a2bc3fc7ccf4ca6e46d5))
(k 6 9 0x4cafc236934c9aa1aa41c94cad32af89a6c678d5568cf878a76ba8c5396a1aaa71fa26622b5095a4c9b88ae59eeb08d19e35d7ed59a8a0a64cf3ad2650c7bc4d073ac6bb3e22ab))
(br 107
(k 6 9 0x29c99b14444af33ec633d262bc7ed4e362fccf0995fc6c2ae226a91a4cc1e66bb0d5539051faa7678a70997eb3d6a266ab24d8aeb)
(br 93
(k 7 10 0x33c7e98a4a5114955b1f222919862c485a6525151889c54230d8b070de5799e1aa7eb3ea661852dfb1f0993f8995787eabc7f67c1e469b1260e27e93260a4e3626ec13f44899f074444eb5438a6666bf26a4ce222847e93348e22714695317f3348daaa7)
(br 86
(k 7 10 0x519074c9270b2266a88291b4ca4e16bf13321658a8cba524eb888a709975c7ca6a36bf498b1314465273ae5e930f2508b22848f938f78c9192925962c4626ab03f52699949110f6bf26dee2b3054458a13c9793641d8a7e97c95a267f13744c83a461e6234999a3d62c3)
(k 7 14 0xa3538888fd4bd1175a376348d134dac453936b514eab132949ee629073f4993561641e26bf13226d62222c506733d4223d8ab16189d33cb1060a4c67b0cee47b155623c448fd589114ca6c33d866286aac4994d9655e1fa88b14429fa6aa4633ceb88ac44655675b042c51e6aa454f2b))))))
(br 74
(br 149
(br 106
(k 7 13 0x232eb1234cb4c2790b879fead0f74a50b33c918518599e994d907222cf5584cc2c26e4626616cf69abc538f61e55614e7b136cf13f43c83c7d4e27a87a175946483ca55e99918af15f0b11235d330f4989aca4c115a4d95e67907559e6222b4af11f44a9c859fa8ca65febb)
(br 136
(k 7 10 0x1294c860a4e16af06ba4d5a24d6a11a4cb5d4ecb14e2760eab07b508b93a8388713ac1d561567132c509ed1a495411d499ca44d85185a864fcacc3e4642cb1a6d438387560cf532bb133558b92d5d642c711727524638a3220e164da6576cf)
(k 7 11 0x186d2a8912bb838b97e9033514e32d6a32d130919febb46c1e4a2d50a1fe49b2c919fe28526bb08949abc42d022ed2e2ee0eab7e81fd963dd56579a68156ca426247c9b91d0cfd5d869bde264b4fd8588b1fc3dd5642d9667ad441c83c4d3633d562250720ecf69abc3f6168391f11f7ec2d263f44667f1b2b3077faee5299)))
(k 7 12 0x11355a9d332224455629dab1f33c354a78399e41e2633c5394367932bf14eb7758af06aa454eb76982adaa9d29d974713246c4eaae3e3ad9f0f23e6791b9482dcd2a733e221a48da0f296a841da71f1a67595ea733d32d7053a2450ca51a15f0f16f0713383bfd3205bd3e0f2909b41d0f919237fa65aa2849991659129509a41a56ab92662873f7582bd6ed712957d0e46287238da6622bb))
(br 76
(k 7 11 0x61ac4cf0c333d6267067aacc358a0c41d130ea61cad1f58861c450767a6c30c99a3e2de8eeb4e888bad9ebf13a5a96e51c479d626e0e911117588dade0e8358b2c46ceb41e521d6bf09da25a6b78f99ed7069a371f8292312e34d9f1f8891f1a62de7ed72fc69a46cb7f894a8e3f6576330c94ccc50c8c296ff6593650b4e0ebb)
(br 68
(k 6 9 0x16f3989889a3675ade0e0a775addfb291968982dd0b2924b358385399eeb09dc7ccf4daec41e52cb7eac4698eb51a3613662b0e0e2c59632ca74ec51e0eeb20ea3a3e20ca36bc6d6f05)
(br 88
(k 6 10 0x1fa5b88f3ad076587ea0c52e0ebb509a46aa4e30cbb7e8b76291341c83b3c61ca5362227eca40ff33354fd94c1c444fda7a66a3bad96591fe89a467599f19)
(br 80
(k 7 11 0x414d533c5f9769d0ab26e89b0e22c527a2fcbb4e9a5191aa3fe3629dfa1d65dd3c30cbb9199f371564ad3761a0c5d8bb34cd2a78891b0c3919d7113562634c33b0c3daec5da0c3acbf62c4c5d8bb34a9e0f29)
(k 7 12 0x1aecf16e4a5333accf5fa74579561969726c4d8cb4b9d6b72bc2da7183aacb2c50ab5d8bf67882add8a15707176558d3156fd53ccc83b3d1f34a3232c83b54898eb41d96b70b75aa6c3accf5fa8c419073ad135faac41cff6596e2aca303ec1ceb46b2c83a4675ade22234697e9076aa9e5291))))))))))))
(br 96
(br 94
(br 101
(br 140
(br 88
(k 7 11 0x99a7ca314e0de91519cc4588721e489bd4643cd75393f1b0a744922554fb45844d6532ff10e48aac4589922cee0c387d5427cba61d0c17532d70befb41a7425e95d66369393b4ae1e22c2d9fb1b26a77c3e8e43c38d050510fac941a38ef54e46fd1ae1be1f17998a7264a99bdee8f)
(br 78
(k 7 10 0xd70a722ca213e5d4cd1c4492b7bbfc10ef7239531f73f2664cdf67ba1f77a38b7c55332670991d0487a125544ad234c90f619662a1332b7b84792cb0d54d70738b96667590a78588f50c859de878ee7b21e6bc5e660d647a9c87b0def35)
(k 7 10 0x23cab132ff2367f8d322c99132ff4fa243fd3e245562544c9fd470b07523c47a4556f7112224997f9353fc399fe9126546bb0a9ccd1e1e6627d86b8ea8b2668aa3d523fc1fefb5dc553221e8f176fb11b9191ba995399b5d12a7)))
(br 132
(k 7 11 0x7ba3cab24a26f6723c85b5d439aa7424725107354e9448ba1645eb245dda42e461a6ed0ef8b88bbbcde768ab28d033dbe9940ef5da8c5d93348daea70d744a7e6e29cb10d344a7d1e43c9f0fb938a32ed0fa198c4792748dae13eed30e867f4e89d204879f5574108f26246e72ed4c8ed2c5024843b64f3908340c95354e89d1766ba16a7099cd53a47a7c11e6d9aa6249d1b9caa51305)
(br 156
(k 7 11 0x3b4aca6a539355d91b76c1c2a535539ef1314e274ff5d84ecd4d37bc3c3e889a18a76b8539da7998c2c10b34c9a894f94e08a8f14e99d65522a44c8a376b4c265fe27ca376bbeaa09f44b4d0b3be8315047aa5ee5d94e28c4f8b299768539a46b91e23d5265186539da711022671b768f7619653a186a926e8d89bc9c759a71b76869bb5fe9f10f4791b6ba9d1305)
(br 144
(br 84
(k 6 9 0x47a7c8bb5e669d13e22c8f2b8c33f8c310744eaa82a2e8e41d053ccd70ca9f99ac48aa7a23c479953e54d3348daea7)
(k 7 11 0x41d3a651f42668f4e9c41953a26651e4f415892b2ec50d1732a7ddb491fe7d9621943791b3fd167698c5da66769353b53a494ed7f9fc5d90546e663fddad34f8d70b66321e839fe7f1336bbf54e8913e79a1e828589770f28e76c1479a26828aa97176519391513eed13a7faeda699))
(k 7 10 0x76a1717132548a9216a73cc5451962811338b9411fa778ed939a6798a820cc33cac49aa9e1e8f0a727d123bd321164f91e99ac49aa46a75488f0b147aa4589da9f1766ba1ea73cc6c589da1a71516276c9d1b061a3d6253c3cf21fc47ac552ab)))))
(br 107
(br 93
(br 78
(k 7 9 0x12e4650e11ba4c3cf72322a1231b8c9231c4b79092316f210aa77cce12732169089ac2e1223e0ce9967c8c7d953879be3241437c649aa362373599c25de830834c915459073fc6f266423fc26aa9c3d066f26632d3)
(br 80
(k 7 10 0x42cfd4842ec54459233d8859f6572129e9ec3f9de6f39cdc45632698a6ab3092663e20e1e5648ca13357793514e41c3c318e641bbcdf1b26a48cde4c84b9171b1df159c814d1ba9a6669a2c999fe42ff)
(k 7 10 0x84b54849fe2324d612636aa2562972420e7238488dc24c6950d54b87f9fcfa1cc8cb55060fad522e858958d9cc39919255ab235788b112730c239a0d6e9907316f23848399ab6510b3f662612165bcf5321bc919ec39adc48d339cbfc8c863248378c73320cca39c6c7ea3648d33879059c92346e1212c87a37530defb8cb5512a7)))
(br 105
(k 6 8 0x454ff1fe89099bfd12a92323fe429d08b4487fa2c3f9070b4c88a9bc99242859218aa2d3ab711b3fc4860a9d8f87fa249d8a87fa8495095849d441a748493a7fa26169f)
(br 117
(k 6 8 0xcf0b16a93b0719f050e69cc2cb721642e4642c878fd4f8fd9fc6d063f505112548a11e5329cc2ce6a7)
(k 7 12 0x1530fd2799f3f2dc9993397899c64fd9f9213f59e971239085d26667c8c819f895a9abc4e840abe1622a8dd1cb723690bfc51d1e4665e7fccd4e15e2be67191122055efd67a2c85a2a8493310b848f69d35427a8384c6c10b84a0e367319e10b99cdc9d3551247d151157ea165d13b3541a2d3e09f859214253a8b5b899224242cf4a91b44a2c85893c2d026a89990985a2427e12b18da0d5ef3))))
(br 83
(br 93
(br 140
(k 7 10 0x3dc87cac9f89d7bc8cb0ad7330898d8896191b47e4646cef47e664b26a8d87ecac8fc6d864d49adac82a6b1b999dc1bcff508f7256ff2668594ed61beae132449f56e2648a9127d1de7f95b37a8490a1e4d6671f8dd4c84a6a8f91f4e8acc549d0e54208f8de733fe2a7d4ca8cb191b61875264b78f88dcc5330e661cfcde578398c71b0634863651cfdfefb)
(br 132
(k 6 10 0x11799a46fd0f651c2c3ea46b70fd458feab21620e2864a8fccdde1f7235ba749a9f626b2547e1612a44bf50b12a44ade46d511f112fd1daef3293516e992260a21f0b3f427733ac9da9abbd431b)
(br 156
(k 6 9 0x8a9ad1f0d53f9063fcf21feef23f0b3ea6491a364d4fa42c85c6c87a16d5989372671b3543bd8699bfe3e8910707b20d3b0f1131b9a828dff1513328dff1b779353fc5128e91a6a7f9f491bae16a1)
(k 7 11 0x43d1b1fa1fb598d90b46c85a6b0f3f5aa892168a9fa0ef508ef3c95e36246fd6aa643ed6e23683cd5421fe3fe0e8dcd428e998fb32d663623f597fbf4a9a4641add1246cd53fc4183b4a2ff3eadd3321))))
(br 65
(br 117
(k 5 6 0x1fb1b0899ac3d0b1529aa173903fa266a224997e91b2755321)
(br 125
(k 6 10 0x42c9f8d595bf51b2ae15f579994628f331ab3f1ab2b7e82e96f2f48c9fd1c8f95f2b8dc644b88f33d164cea69fc2491923113597e96e4bc57a7f235493f25c8fa5f1b2be5721)
(k 7 11 0x12116f3943c0ef98a330f6ac2c8c8a9466aa264a19cc6c3f85091e9784f8fa2e3644e1eab0fd95847cad5e41c8a9fb552a677ce4ab20a9acae662569d2ae1e564449433942484a624bc732bd1f9089ac4d2b47d3187aa44c942fd1531de665662a3f4978fc6636c3)))
(br 79
(k 6 8 0x47a62792324d50b34a741ce36898732167ea2c7f99a849184e9aa7b8989cc4d5645c5ba730b4ad1f1529cc4ce6eb)
(br 135
(k 7 11 0xf611f4d6322548726662d585898b55d620a50c25194e636a309d998972328f89aac8491b2ae622ae822ac7ba8e8fc6c95bfe320f6950a14c5198d9568702daa5198da244aed2a99468f1e83f847d2b8daa4fa9711b8ca5418c4baa48fc66368907f558fd46636232972327f95a3c96c3)
(k 7 9 0x4643f59f091198d87399aac1131390bac8a844aa642144a9848fb2bd332267dc6e32c31fa46d8646dd6558eb2c489186a990899962ab1fe4555e99a36c38ccac89a668f8a9518711fe8da244ae6e4e9fe2422bcff2da2636a961885a25d739)))))
(br 80
(br 93
(br 119
(k 6 9 0x2b31b21e2766f3fe361cc9d1a661a6651bfe2b390e62666f4e86f8d851a64c37fc64449da4e49c88925d6535133449066f12e1cd06ed8d889135999ec0c333aca0d3b09)
(br 65
(k 6 9 0x10f1bc4dd1f3f91b0aa3f9fb1f3ecde7326a425daab087b0c879be720b2288aa6f8c8552428798e129d)
(k 7 11 0x2ca725d21eed2328d8ab87cd4465fa0f3909fd19828fd34c7f8491b4e4999468dc85fe1746f0d27320a4268e9a84fb4eb31b2124ccde9d10945aacef1f156116712364d5fe27e6e891fe9990869d1d2304ccff2169bfc0ee9d92cd6724dc4d5a67d11b9a9dc17d567f84c1c449323f64242cfd8482fd1d230c6ff28e7f8be389be32fb)))
(br 103
(k 6 9 0xf310969a7c799a641877a1c8b1a6879d6836188ca128351a749c9f625ca361819e43071db1314776c25a68f10f485e6758186269f6990b43c9cc4d46d5)
(br 97
(k 7 11 0x46d0f2a4ef1fe87b4c20c87549de25c8f69c7c43e3223c836990f28dde3cc47c3c46cd390a1e75a0e3e1e68797c43d0eef04b1ee1e8f116424e64b8c28399a74f722a20e36152830894788941c3e423bcd322654d0677c3e12ed)
(k 7 12 0xff2328493d858ff8a9fc8f84cc7d3377841c2daa7fa248ca429d11390a12ed1fe272ff8a88ca2d3a425daa308aa1737354ff3f88f35445bfd122367f8ff210ca47a370976a7c4793e1f4fb489353fc84a26f71e63cd131f509a39ff153f9133ec2268ca44f32f8998fe8fbccee175068b4e84f9fc3e8daa907f4f8832747f87c25daab))))
(k 6 10 0xb77998669c54cf15e5b9470b2b24caec43e1619e46e3e9f699861fa732749ac6c28cfa61932ff5dc645784089d5bc2d462bc9d619a64d4b726a5bc6c1ad439aa757709)))))
(br 119
(br 106
(br 105
(k 7 11 0x11f3b4b927c89a1e82a322663e44d9e43ddaa31329889913b2668e7523695a3e9f8c92147e0a2649593251d233ac860e4844864676a6455e428da7e2621c479323b50f2b0ed43c6c26a76a0e3627a76a1c964c4266633d47ced2dcee1ea7)
(k 7 11 0x4cc8f99f3904cc8d4e5053599a3e265da4e4999da7b67c8427298c3c91a6a7eb5d4e3fcd70879a8dea71196bac6660eaa726a29e9a465fe3fd32d78f9311ff3976c6c15e5f94f2d03ad3533192867229c264a157ce44c92a1d56f1987c2c4c4b157898c2d7e25c8b2424862685a8d9ef3))
(br 118
(br 132
(k 7 10 0x5bc3c2047b5ca7c43c35a3e9f5cc2c329431b11e9d90f50b0c8793e21f3b46d4ed3093a3739518d322f330a35c8a9a8e87271724dd4332c6d3ecb0bf4f92150917287274853a2669f0591ee5a0c7431ee4e995c89927c90a9cb92424cd214fa8636bb)
(br 144
(k 7 9 0x9f43c50c6c1469d8790f50b0c51cff4153e2370f5084f933132770f1331b53b4c958a12666e2853a30ca1878998d91b2fc4cb1426669947594ca85febb0bb5893e51834a7420d3a9913e5dac499a8e0acb)
(k 7 10 0x9991cb54629cd3172bb13ecb7f851cb6171b0b98591b31450d224cae5761769f0a99da9da64ed2b23d870f123a48d324695b0d52266bb5f82a72d2ca64a365c549393330ccb0e6519030b8a851b2c1cc5094f3b4caec658b1142995dc2e3731)))
(br 88
(br 101
(br 81
(k 7 12 0x22f2122e87a2a247338d88717699c5c999082048321c7d8dcd6135521e859538491e7fd044261615384a06670510511799cd53a0de3accd1f192828292735cbb8ba6646d0b2b282a2f338c827cdf370d721eb31b23627d0f35e6685a061265)
(k 7 11 0x2128320b333f89da8e83133230b7331354eb0e1e8f105242f34094348d33479194253a2468f274ce4950943c90a124253a16489485050cb0940cccfe9f13a7f88122a8cc8cf393890a33238d88ba0e84a0a8123227cf384a748ba328492782a3e668b06f3fd3226a834e83ce42a1a249d3fd3ebb))
(k 7 11 0x8115f1b48446daf09082a058a8b21e85884c3c54a6284d5487c663642d5a42445cca45c4cbfe4211799cd43cc999c6b265848994d54d8cc6daea31062be564ae1e4acfd4cc47c3c4e91e23e9d2668f45c255ac30a7a37354e9fe276121fc565358d9fe9713a42c4ecd636831fe25c8322e778da8daebb))
(br 130
(br 132
(k 7 11 0x30c13f214d43da059622c592a5869d10f2b5862e48169c7c2649f28d334484d6868fa2437921a3a657215990a6b334eaec2757615340a8e262b4b96984e9732744de6cf1165789f5d94610f4fb2c3597e47d5aa340899b2c20e6abb1324396e495029aa8d3a12ecb0b227e6abb16e286759a8a1cb51f40a8d730b)
(br 144
(br 93
(k 7 11 0x2245ca8437a744ccde29cc5284e6314629bca74e8d34ac508a13495741ca344ccdfe3cc1bd122ae79a44ea224d3335ca7c53adc4493a3fc9d50b0c4488929c1be66a318a378bf143b0a0e8f274e8d347c1ac595f98a50ccdfe0c74334cf347c3f8f62aea19bd3e4ad393cd072b249cdf4331ccd7299)
(k 6 8 0x2741428b51972cf051a65724ed4509995ae54ed313a4ac7fccd4e4ac3cd46a167b0c2c9e61725d2053e618b91335ca7d8acb))
(k 6 9 0xff44d1f0cb8c85193ed38f84e53ed3628f311956972d36788ca74b91197f93a5ca7c51e32465724e5fe995dc9c29c27da626596c505ca7d9651c2c4c8995caec164a94eb0e730f)))
(br 76
(br 160
(k 7 12 0x30caf0cf17f15359961e6879ac8332cbf85a8c79865c5451b3c4aaee122bcbb28c5d9471585cdc578a787895c3c9192b61699968f0a769a1612d85a8c5198acb14ed30d327af390aee1e42c53b4c87b2cf30de24e90d0cf3a3aee12b9051b4cbb8fa160a19cd2d0b0a73ab0cd3216cb2162d72712aa399aee2aff)
(k 7 12 0x51c2c1124a943175d9472de170916e658a769a3c85843c87a7ad73786b91a9da642c4191f6ba9d46425390fa508a32c939464da6f146b75dc6c858d328ebb84869c7c51c2c1b4debb8cae48fa16284772aa50a8e2a34c3a8cb4fc5451c2c7ea4e8d84dd1b51a4e958aaee32ff))
(k 6 11 0x4e45199709146c316e3cc5bc6d46699871f0cb25aa39c835d5a579729f03fae666cb1434de5aa384c2c32cd34fb14212d35689cc4d0b0ad85c2546cf))))))
(br 84
(br 144
(br 118
(br 80
(k 6 9 0x1138db0c28aac0db1b274ff6183f9b5572b08da4da613a8309e318ff3687b4ea9d8629e95a0d1355c3c23d1b759569f)
(k 7 13 0x95838c151e23e95c1475a570f41882ce482a0df623c8321f2d27e26ab10595a2613943e3e7721e8f55887a272d23641c153ed32262770f44d2b08921c7520e3646e571f61851415d647d1b4444fc4c47d3a6a88fcb6370f25613e3ac6e3f05699391059ca0df6a7096a7d567d89f246a1a3e8313f132869bc15d6bf))
(br 88
(br 101
(k 7 12 0x22c811567fa6a19e0a408a727d120e24ce6b1928e99c151e551063ecc31e68b38a7445d330c7474795614e5591711747c8d471bc7b6522e5588f22ed753cd6aa16495a8e4510fa3cd65a7d0fb3f94e22e31b5d4645487d1d334447d9238b87143d4e29e8e45e67652670547840c5ca7106519653fccd3e65)
(k 7 10 0x46cea32a0a8312b3993e2568b41887a0dd60fb358988b2bc971fc3f95e837daac8d84163632a0df61167513e49917477583ec6c832567d87dc8c95a1ea3a26364adfe7561a9c8f88f27cff9987f9cc7fa243fe67235388da0de624697a224452f4fe36a715e9307f9b891a226345d1e595fea37d844888a65069f1f63ed1732a8c43e3688a9dd6d7))
(br 106
(k 6 8 0x84932d335c558eb6ba7421c889fe919d5ae1d48da2e1273d878a188b5dd61bc919d4368ea9f0eb3d0994193e2dd1120a933ac7da6a7)
(br 130
(k 7 11 0x20c41b0cb91d67d9e6bf09920506132558937d9fcbf7982c9a4654fb2c133554ae367d931126fb3a832b2cd34fa9c6197e34c558f349bed723ec2765687b0c9da5613249a0c9f0e244926758db4d4f1f083499d610620cea8b2643f95e8fa721fc3aabc4c9031f41bed5620e8fa2c99075a989f126758da9da620c8d9fe7127c20d2610737ccd3e8126596c5)
(k 6 10 0xfacb1a67585165b5c448d33adae5cc7c44e668b899b4ccb96b141966947d3a6289d29cc5288459f69d0eaa70bf32d3a6294e9f0bf4e87562aacca22a9313726713559869d1ae20d864fa9d4311)))))
(br 154
(br 136
(br 83
(k 5 8 0x28465b1413ed3106c3509a40d2d350b5435c833eac435c951f46591b69b163234c49c7d7275)
(k 7 12 0x5caacd70a12e666d308156b0c3e92a418cb2ae668486ba84950c2834983c956592e5193ac2c2c8fa106ab2fd422e4ab30c1f556bf1863eb2c6188355a86661d6bf34c3eaacc38fa7423c936998613ed3106c30c34189d89aad420faab5f87d26256a4cc365bdc7588323c7fa567d65ac4878f321ecb8b820d5e5fbcc274810a134a3d3ed30419d516464faab0abb48592e60a22c6d8cb2e66c5))
(br 132
(k 7 12 0x23c3ac6c5598627ca71ed969d0a14189d5f8931729f274896594f0b186698499869d65bdc1f59632dae0facb35e162fc568ab87b2dee811ae42c36b4d4ed508f8791b3a8fa2744ccf7ab9f49f0aa23cb61f5561dc8323c559f53b0f6593342c8da1646e66cb6bac45184fc4c8f5589bc8c51c6c1b5a68f1f54e2ad7e30cab11b699569f09d6190755c3d42ed)
(br 140
(k 7 10 0x7f93af7658cb31462a9da627c931965f94e9d315d65121622455a74d7998d31a651926eb2273313a4484ea8443c7d0624daf0b53b5411e7d558a30519d50f8db0c95a1eeb53829e16eb6b87123699a24879ee99a3c61a7429d12459d596b1)
(br 152
(k 7 9 0x11762aac35e2e1af1b42c7594669c3d4ed50d795889698bf35ccb858c32fc12f0f61b2dee41450cf355849c3ceb65c5d8a8111721e959f5566b851c3c8b23687b0c759ee1ee8f28c9387c5d96216f70d78bbac6ac3c878ea3e90f3cc6d4eb1)
(k 7 11 0x11343c1d54630e1f1f18a6a94f0b0832fca7858a32ac69b146989da569d61a9e1eed10713361caccb0ff95a9e1e31427493a1a573330c23e860eaab95895aacd362bb4998c5ad8f715f3395a9e362850b13e1d556c530c4e94247846cd29f62a9e2705)))))
(br 139
(br 136
(br 101
(k 6 10 0x11e650eb4f91b6ba1ea707b1865b8792b35c7d0a387a3d6221ed753ccc2c4ca3cca4bf46bccc55c3cf3151fa22e4e8d86ba2e6627c40a5c8f0ea40a4e1ec5131499314ce1ef7)
(k 7 11 0x95a4c5cbccbf13a4993327cf39b8ed2762623cfb3cd1362899bcd7e3dc8785323e5679b1493a668790f95bb572ab1262668797d3a1132fa755a2b54ec304998a8b7991b455f611eb11aa236479ce660cab1142d59ea9dd6d7))
(br 140
(k 6 8 0x1270b3dc55b141969f37828ab4999ee8fcad270514e4ad0f658eb32c7590b65d35aeb11d635e46d5)
(k 7 13 0x31449a5b0b0ab498cb29d322fc43d8a7bb2d03050566669f3cc87a4d5643c9f538a71f629dd693236204caa36b81bcabaa8eb1270f3cd9424c8f2ae1f4d21f0565ac406558a8dae3ad2353b541270f6594e42ccb6b8448ca4cd1e7985591e49d552d87b2c46d4643c32a8d96d75891f13365cc60a11f29d46d76a85c94287aaddb09)))
(br 149
(br 136
(br 118
(k 5 7 0x292a704f91f1b0939cc3d56b91260c68f4f89d6183f9b556a1)
(br 83
(k 6 9 0x187571425266f331a62bc24e3ed31968b99c6c1323ad25f62c59661bf43fd96699870f2366a81a50ed5172759e8655884c8eb1b3563eeb)
(br 97
(k 4 8 0x1423fcad8fa4c0879997c835087f65a74b1)
(k 7 11 0x32c93a1eab0d32ae3e8582bcd7798c565bf4eba7a2c49887c2d1565887aac47a1ed332c43d5665d3d8a9911b4dde610635e365cbcd5e47c8f0d523d264e89d2048f62a7da624c3ea74b90ea0fe8323d325a5193eb15560d74997c24e36970b94987d559fc588594ca3c1fe6e8d87f156c5274b218aab274b97988b1fd629f65ccc2b4952e52624cb95b9151733318a5cc6d56fb))))
(br 140
(k 7 12 0x7bb2c186ff8fa9c47d1e498cb7fb144edf643d864ec7fa65963eccb558eb126cb23665b0caba6ac43ee3e859623eceb23ed353b541161946d53a7cc3186ff14eb71ee266a2c6e3e932887fb1532266ab1d6a71267fb2d6305)
(k 7 10 0x1fea73148590f53b54699861867f0c5559a661c3e5aed19620d32538ff1fe3cd5f1b0a761c3e6632ceb14f0f7b862a2ca715e5bbee1621eab0ea24c7555ae4369d687a9ddb0511b2ae1e2ae165348aa17532161870f65aac14e65d565f1b5891f1066594f0b1968fd4c2658aab828891569308b85b5c48dd63dd0f8590542d0f69a9dab31)))
(br 136
(br 101
(k 6 12 0x5c9bd0922c84a667f11684a7434c7f22cf399b14a71ee5393ac30a212a5c9e44594e314df193a9372e5e69314e14e9f22cea1969a1e46579ac42c8733fcf208dd1cea6b9cc6b98aff0832ca763299)
(br 125
(k 5 8 0x26705568b979a4c518a379afc4c89728d623fd26d70a741905569e6c3)
(br 117
(k 6 10 0xc31da2853e20d871f045c6cb93a9ee20c8fa2d3a20c4fae5dabf03e8ca8358b5c284d78d8a135e463544c8ea58c6e62126752628ca64466365cd363ea7)
(k 7 12 0xa734cf30a34cda647c9bb5de68b0ed69876a85860ed49879ccced41b4c3b50656b0e3e5f90f15b47d0656b0c21cc3ad89327d05126752ba998fb4d4e2c48b099a5d3223e9953b4c328fa53a8daf1b09c95b372dc8f8ed9bb4d062bc7b1e6a35f91f0eac5284a30ad9ba628fb4d4f0b))))
(br 140
(k 7 11 0x14e65c2c1d6168a8a724d8b1b236859ae0eec565bfc1f46527d0f5389d1948d9fe9f13a7fc3d96126fb3ac7f926cb6b875a36a735c27ccacba6ac43dc8dc7d8622c4cc6c0db1f8da9da634cbf2668d94669a9e1609bce6168da9c5b8c527532bf758b12669330df70523e7d8d33ac0aa8350c2c1063ac2d0569c7cfb5388fa9c99ac499bac28d6249bedaed5)
(k 7 12 0x216d51f68d97e3ec5fc2c7d8bf85a8c5398669c3e5aed0fb1d651cde4e14eed21e75b16370522a8784fa1ea735ccb8d90fb28bf3ed0f1454dde71f828d32363ae3ed713b8d88fa0c20a439bda70f85a9dab3123642c518a387c6c29a655187f246a37db5c939338da462889d9689ba36a332b2d621f7271871f46e0a2845094e5fc2cc376847e167da9c798a77db5dab09)))))))
(br 79
(br 144
(br 118
(k 7 13 0x1b533133faacbb0ba929099b90689b4c3acfe226eb5b820a3c910eb4788723f058da2495a3e990e6329134251b36a85a6a71762924cc9c50d330544dd6bf07322c17543134c853a65761fe89a0a9969b14225051954644c82c6c0b23d4153a7f9563acbb32c9cc641450e13231571325689bfcfe11e2ca748da267f91b82a247f92782a65a62368905d82a658acb)
(br 76
(br 130
(k 6 10 0x24ecb17e49d96398cba1aec53b4c6585dafc1ecb12ab2e4e32c5d9966f8c9a7331465b87f2dd761fc5cadde62569d9568da9da71f11651d1f3991b1075cccd7622c8da0c2e8df336588da9da6c5)
(br 160
(k 7 13 0xbf1625db2c355a6a71d6698cf2ed7e3ac848ded353d243acbb5f86b2ac8abfd960fecb2eceb23ed3538cb3ac53b4d1f191e629da66586b47d76950d335c69b2d3a32cd3478cb7fa24539333cc65d0c939338c9ad762ec89913a1bacf36785bbccab2ec519563fa32eb8fae40e675956d3538ab34d9e0baab2e48abfd76a121e2045d444ff998268d7232fca1c7d7644cff1bc88c7da62141ad0fa197596c5)
(k 6 8 0x3cceb29c1464e3fe32cb196c51e6144a1938a712a51285fa177470a75dc8cff8c9a6d528e1af2734cc599a3e34c69b3c2e8d39eaec29da715039aec42916ab2eb154311)))
(br 88
(k 7 11 0x3cca490541bac8cb143f88b6283fd24d2083a398a1bc6599a149aa46322748107f9999612314328de7f23c2a91e20a799fcc532cdc45c6c62bfd12cb21e316360ab4d58a850fe896584cd0a488cb19225d6a7)
(br 106
(k 6 11 0x19e84bcc67bac2131b037c6547334e889a8d9e4640f7094a96576bf2848f9ae4e91f4a942266bb34e12a70eb538f314eeb678590ff1f0da8faa23aa4576b9)
(br 130
(k 7 12 0xbf13a0de631fe8db4d12cb29c4657e2747f86f3191b69a259634d4f511465b87f2fca72e576224b979846d12a769c7c2fcd720d1729dd6425e669b3c2ad9e5d89d09d31aed7e224aa8d345a75960a134912759967f2371911f8db4d4e1d43a9124e9542ed121a53a3ac48aecea630a1a24ba3a9d6659fd7333142408999648da6e8914e2241bd227599ae576236a76980ff335ca044585d37a2596c5)
(k 7 11 0x212d7117505125cc7c448eb5cb3c8991232d72c52d2156c55084eb2c5d85ba2d3abf2922dd0a104d34ea9c2ad9e4dd763f4759fc8fa2ad353a84d2176a725455a365d8bb5382acf33fccd969d286121bca71d6cf06f65b145586f29dd65d8a72e8a734875b3c65b150341053a45766283f5d6a733cbb34a857311))))))
(br 154
(br 132
(br 80
(k 5 6 0x2ac5d94f1b236479847997644c142165d558ab0ab36c6da6ed)
(br 92
(k 6 9 0x79b3d0b0bb1dacb3aa746aa542eced1c8a1c2cbb32e828907f558919fd963cd9e32c415414197e1fd97432265f882a8c7f659ae1681)
(br 68
(k 6 11 0x3b444e1644d9e698cf34c3cd05939338bc2c69869c2e0b1b6b851c2c519544b8de7f13135e16d365a043b53365853cec8b1dacb46da68f12344d1b69899bcdaed5)
(k 7 12 0x11ecb0cb29d56355ae19e76b4d1e850a732cd29d0bb5f8ed6588d8bb9988120d46bf2664cc7f76b2d3a590756990b3dc590d244d3342ac5562fcd70531bd96419d4f70838595644da6cf10b5191355996b140879b3cf71e61ac595588116597330d60eacb2c9af0b4eab44e91e8d90b13785cb50229cf707b2c8a730aedaa95))))
(br 140
(br 88
(k 6 8 0x22e46d1699aac21556c508375b5c8d90f46d562147511ead225d6a721e29c8b8d89d2ac55c5e66cb)
(br 106
(k 6 8 0x266255d6a71d6cf08bc7d334aaec0d353c3e3e14f0f67828d9f1399a24678a78f869c3c1ac8f53c4e669d)
(br 130
(k 7 9 0x17e53c2c4191e4ad4ed31ee13abf29cd7858ab2861445965a74a1ae4aba228f99bac4e9126289d92820ca29d15a5c9d4aca24c55382ca7444b141965f9645d97eb9889d43a98a2b4bf32ca7176b94e946671b)
(k 7 11 0x5c8ab42b142ca745591e5c899aec5591ed3539336582eebe2ae8355ccc698414593344d7ea78d84a8b1a3c499a71b539731f1062e48353c2c2545f996594e88b29d1e11ea75586f29d73337585f95733227170d634e3e478d36286b1a68f3ca9dee75))))
(br 156
(br 118
(k 6 9 0x1761fd572b5c8bb34c44972eb53c3c55851cb63675c1c5ca862e63e2acb962c2c49d4331616256b90d395a9e1e0ab2ee563aca383ae4a711234847314d340b2e3705)
(br 83
(k 6 9 0x2acd22e4a234d0b4ac0dac534c6d4246c8d91e1a655904b98f9d4f3110a9c2c34cce4a21f0b1a6f71ff3395899c3c4797244bae261d49d1e4b913321f1334b142e8d334a263705)
(k 7 12 0x354811a628ccb409aa8905cc7ccb87a0e3ce16172751024e89d24ec55cbce2224f0b17e4188397f1b5c997330d3205122ed3b25829bc6b82ca757e4cccf4790547d0b568d33cd0b4151346d4247d0b33c85a267f831cce37053551244c1070b34c35906f332e2232e0a27479a0a812664ccd2ab89c9c2453382c6d8a8b)))
(br 136
(k 7 11 0xb10eb7b862a76660f32ae4ec5a09a45097e658bf398832fd566a832d627b99eeb19ed3478d33ac65bfc41e3e98942ab25623e95bada68f538bf33c4aaec43d1b4cd96b11fe558d347a9e927921e11f3b8999dd42bb176c50a19e641e66a15d8bb32d8a538b851c2c5faec62b2c0eabf859435da3eeb28247d265d93347d3a32d2762bccde43d1b09128666bb05d1d5220fe753cbad4eb9)
(k 6 8 0xed24e87a363acfd43d1b40875c1c2ec95b4d4f0f6aa2447885bdc55bad1b76841aaca711b43d56cb588cb2547599633de669ab50279)))))
(br 139
(br 140
(k 7 12 0xcb1d6859bc5c8cb4785caeccb4ac8c3155642cde17275c7cf791d3411e65d764619653aac399bc3ad1e9311f23a68d7156a721623c771be66cbacac429d76759336590b32c5dbdc92a66ebac86d49c1431462ac499bdd5611f5ccacbf24699a9d761772743c958b1195ae0eb4587ccd962842ad425c9dc67a3c50a3e47a9ccb13347b5dd71113355888a46a707353b5dd611f91a9d76d5)
(br 132
(k 7 11 0xab172bb35c12a2e4d599aed7e3cdae35447a2c11ea367949506663faae261568d8cb1520a88ccc23c5d9954699bb597270b99694225a89156a1ac8cb35ca75889323e6bcb5318285cafc4c4daa70b298b2ddb0b23e9ba9214eb14467a246a72848f35c40b2e82fd)
(br 136
(br 98
(k 6 8 0x32cbb1431b176558cb328b3491762675919679a268152556991133cd56266a70f31bd22775d828a8193a66972ed96b9)
(k 7 11 0x3ccf72568f91f53881355aeeb50c558eb47858a3c1dd3a329642c5965f8d56b91e79a48cb254a11568f4c8ab17ebb32c558bf49976a11da7b99e8f5cc9c29c23d6253b2cf21d65da5455a9d322fccb1d665a3c569323ccf2d71d66597659a48f725615679a4ccc2ee869ba57511771f0f224cbb50cf572fd))
(k 6 8 0x32d022b4a7216cb588bf11b85a9ccb769e432d1e314d721643d8acb409273cca32edaa890d72fccb938a7204408a755d646597e53bb616102cb1da40aad8a99))))
(br 136
(br 76
(k 7 12 0x10f49d1b1642c9278fae4214fe46cfd21e93bb4daa103fc4e4e87939205498db1405f36aac7e9cd420fd35c7d7246cfd23f3311f87d654ebb0828c528964b1938914ce3656458d0e1ecb14220462aacb97e83f94262aacb99381af33aca92c58dbcc6290647887a3c9d23eab46d4e1b48f0a736aad42d314e508b129e36142bb142ed1e6cf47d72eb)
(br 92
(k 5 8 0x21ecf2ec2ca3e32c62aee368787920c630cb2ca3e7f2ddd6ed0c55d9d61fabb3ae3ea7)
(br 140
(k 6 10 0x11e8dd74589ab2509d33c5098aab2e8c532c55ab4ea6a8cb58a2c7f9566a88990ed315d35436d655647cb1a6a2e362acff0955d9a6d58791b23e67b55d6a7)
(k 7 11 0x62c1433cc52e9aaa13b4459da266c532d246595a53823c6d6997c8310f46cdaa7508c51a646d8aa1196ed13a3ad0a2371f50a9e7218a8b13a2ac659570f3ad624cde74118a3ad4e65a49a4938d32ee1e758d5574811aa952160cf40ab5a7590cf5692758d26660932e9aaa10ab858fd2ad62ad45836aac46ceb58b2dda42c46d2675956fd0aca3cdaa4b4d4e79))))
(br 140
(br 130
(k 6 11 0x3fcb75653308f2e4aba396e7f853aec23d4ed37b87ba3e994cc699264596c28926918d829def592ddd75d1124ccc2354513ad1b458ff2bb47564ac926f72366abad4e2dc7bbfd326d)
(k 7 11 0x2ac89d1c5cadc29cc5559730b1a67591e5cc8c5c94e628c56584291b8fa9ccb5dbfc43d96699d614e47906ab7b89d18aab1eeff428ff8fd042adee8d933494a732cfe32ca7879d6196ff3dd0f3ac7599655bf68214e7321e3ddd68f1134c95a658f743d4eaba6ac43ad0f678ff8f8fd99848e3ebb0b7a0a46eb266a386d0dafd8fb4d4ed5))
(br 156
(k 7 10 0xd347973231565cc2cff06d2061e85d042e4a7878d389b547f90232cbb938a724c8169840c9c53b4d9e49c53adcd37b82ca748924c22d5a5ca0453972b7858559168156424d332de4f3746d8b0517655843d8abb23f0b16eeb21682b4d4e3fc3acd33163705262628b30b6590716e5d9570f42c9396e85846d5665a058a20431503712cc1572ed)
(k 7 13 0x14911e8d956cb1fa85a2c3ca9c44840c9d1653c141fa415a6a744b544550b46d4e46d963551b44907a4bb483a1e51d232dced566168295332d022dc87b2c87a0ad347893c1420ccb93c2c42ddb15102acc3d568d887b4c91bf5aa99)))))))
(br 139
(br 64
(br 132
(k 7 11 0x2370b5189d1dc8f55b2c13355a74505470b5f855c2cb165bcc216bf4988a9418599ebf519413f535618a33dc4d54151c2d9619e44def3513342e6b2d26a98c148f8bf47c5f91c8f998bf85851ccd974155ab4578af798a0d6c6506558c6d4613351ac596d7)
(br 92
(k 5 9 0x55b143ed0f55b3c0feab7b8a310f3faadda3ac0a68f939d63dcfd7daad9e1fa878af79aad8b11)
(br 164
(k 6 9 0x3b49d5593515643d1f2758b2c8a99e0fe7eb3d5e0e2a3146cb58b5c35d46619960b27b9fd569a87eccd151622acc37b8ab11ec3679e622ad1621f63ca4d5e11e65c3c9aa22ad1114cbcd56c5)
(k 7 9 0x61ab424dae3f98aaf0956b996a31ae62c84659ae35d5e216cb21e79b155632c51b5cc59083dd972731622990b1658ab12651ac61e2bc57946bf21e58b2de633cc332c30d1e790953c9fa62c455a2c47987ebed0b49abca0a0a286b132a8daf59))))
(br 74
(k 7 11 0x511e432cbb4ec64b90bb3acf23ac2fd3abb8c8eb23e1fdf6bb5cb3c11b49cb61632c85b5cbb848eb3dc6188f65c3c6594e5caee32216d71ae1faa735e46bb0cb879ae8f21e7987dc8d76b9a08af29c6194e65c3c2e526f30eb6794ed70d71965fae6f6bb88a645f95e075458e6132736bbad4e43c42d7ef30cf3d932d7518d7266a728679a1c8c8d73d8bf29d332315e51899a866b98d0e29cd73dc4576d5)
(br 106
(k 6 7 0x3b4af33c67a1626438a7576bf2322252210b19424895da9c578cf51899a75761fa8cc4499cd54ed7)
(br 76
(k 5 7 0x9d32cbf1ae8f10b7988dc2dae2ad1b2128c85d7ecdd76a11965f89d5d9131d4592ec88bcd56c5)
(br 88
(k 6 10 0xfb8ca748f11ec30444b2773f88ca131f2f844e671147aac5251913344e32ad3cd56c523211eeb29226a88cce32ab4889a9fb112671910b89c255aa71fa5386349cfd316364e8c54cd194ad1ecb)
(k 7 13 0x2ad272245d8c324d1321062c4d561969d30c5694e62aac4ad4e24ca36bb3dd63ec65aec49b5e43191354ea3e6b9762b4d785c2422aab3ca922fc4cd56a7196bb1d6cf053bad095593a7f9a9132fccb157151ae65aec5f9aecf938ab0f25cd56a72b4a17e853bac95853aac9d569af331aecf0ab7eaee3215719142538f3525566962c442be362fd3a3ac5faed9e17617f27889e45fc2556ed))))))
(br 144
(br 69
(br 76
(br 98
(k 6 10 0x75a26b705d5091f2fe361751123f054eaec20a83bacd344cce5d8d323d133a8829d4769024d1d68997506ab)
(k 7 13 0x41672a31053b5f689aac7698c8f99e8ac641d556fd2268a8eb44ddab72463ec6ac8e3226691b54ab7eaec3fd7611551d06b120abb8c8bb69b2c698ff2327f9a71f33d46236bb5787fa548da0c8d9e622495274ff69c7d6ed71fe8a99e20dda2fcff5d8bb4563245423765369412eaedfa1562eced44dfe5d176769b5a6a1))
(br 88
(k 6 10 0xa49a4890e21f46a85d559c6321fcb71f675bf4d244a0c3eceb2ae32910594e84e9febb9a847a0e4e17679c2479a25fa0514ecec1c53b058cb2c2bccf32d123eccb2ae32c5)
(br 106
(k 7 9 0x465353b626ab099a1d2a55927267194eaec3cd9e2542de3641e669d5db5c5f8bf559da256d34151941d9ea10d7288ff48ccf0eb331c87535c8da46bb11b41d76699461211355cd47f91341e7a44ddab7142fd2268393a50b4cd2a7)
(br 118
(k 6 9 0x2741f7395faaca10b72ed3a28d9634c3fd139dadd4e34d426915669865c6d77090ff699861f705678899a641a9d6e89)
(br 130
(k 7 11 0x20e7d906ab2fccb0911a446469479f67555a9c5189d5f84eaac8cb0d4211b8caac28d0922636b712655b4d4f1f14e29d2229ccb2fd3a29d121a48cb0c36a4d42bb1e6318893f828daeeb1aef3938eb12f49bee322971f4ada6cf133558a18c8af2dd12c5)
(k 7 10 0xbf35c519571f0d784b3c55a26c52d2156bb1f689b1434e6ecf5082dcd3539d4810cb2c8cb9396e9d286122ac5596e5d9969d1fa0ca750caab5b85599e8fa75a6a726a2acfe7e81571facc5495a4a273339ba262ed4e9d69a84d311))))))
(br 106
(k 7 11 0x1ae79a8c4254634d6e9d1ae759092321ac5b4cc7c914ac849330f69a9c265e625687a9da628c8ca9dd6cf126464fa1ae750a32757f3310f1f8487b21c7510f1f0f64391148ceb095384994f47232b28d343cfd9ec8c69a668fbfd32bb)
(k 7 12 0xb947ccf03ed4e5d9d61224cbb1d65d9f6cf5cc4419e5dcf5155088318633d1f29da665c3c659a6d722a28c69ae59ef314e3ecc35791347cd723e5cbcd46095d0cf38fae444d1f39a9da67507e9a737918d38f90f3ed1f5c83ac551f7faee8299)))
(br 136
(k 6 10 0x14e3cd5e61927679aa7914e5d99e33c4d53abb2dc47abc759339a87324e3ea73ac642ecb733df6b910b33cc31ae9357887c2d155b85796f1b1423abfcb95d8eb2367faec3f4f22371f8c9d54e99)
(k 7 10 0x30c4791542d5e504d342d4e23d6ea9a3647c7514e57a363dd1547d1e23ea723ebb7f90b1f6bb09334d6e5dc7d734d8ca641770f1ee87c2c4990ed31a699538b72bc49899a1c93265a61792654169c7ceaa710f3fc3d90f353ec4c90f1f53aee32d5))))))))
(br 92
(br 144
(br 103
(br 121
(br 125
(k 5 7 0x11a7e8ac97536bd09d88aec20c4167e9b5e92aaf09788905469fa4ce6ac7)
(br 132
(k 5 8 0x12e9b0d32ee6e4de0e26e27710979d889abc971ded34d90716b93a7699bbd765310d3bd372f)
(br 90
(k 5 9 0xc70ef6395f2b12b44d2e4f98e579ec445055fa0e11242c15debb1074a9ded3)
(br 76
(k 6 9 0x43c2bd37130d31a71f8789b274af898ef86d047595e50cbb01da6e8e77b4e0e3561e8d0ef4b8ef1df3f5d840a6d5e47d1141da6a1)
(k 7 10 0x9531c41af420d8e18f2775976a12bc408af5e8488af38af447da657a06722562215f0d44daa9b12a508694bc28677a74d26f27e6995e538283dabc4faee0f331625e8bb28634ea69b8f8eb2829ab1c5ea6a9d2be262ecaf17ad383840a7c2e93ea1888b2a849f26ca1a4e4d8eb26cc737a7450a0e4dabc5784e9c4614db4e0b25)))))
(br 105
(k 7 10 0x3f4538815ac442129b40b547e93206f4d95f1341c2667a8fc3daa952269591341c4ccad5e20e47c9444d0248a4a20612d510746522994daf41329b132bb8388d265fa26448875245329b10748a9daaef)
(br 117
(br 106
(k 6 8 0x49a8419d2aab24a25b0d4c8bb8ba6c8fa264ad4344c83309131367ea04419434dc8d329f1fa0aa835e8992453ea7)
(k 7 11 0x9a84fa760a27cbd4cc944c9f61334322e4ad437d87f4ca6caa49c8fac691a6c2ed424f9364cd0e7e1021ec6748d0429c9f2a86d3d837d0c8bc4c3fbeccea1a883ed8e6f29c994ec444f91113e48a3c48976fb13e5dc5ea224a7da6ca7040c5d114d94e910e648d063da7e7e2fc20ec71f3eccefd))
(br 93
(k 7 9 0x10f45cfb13247e661429b09f4cd0e4628699b1df7110b17785f8ce9f919f6fd0b582a227d91141499222951093fbbe662644ca7e470702448d1fe0f3311a3fc8d3e23e2be0f3322e1070d15f434cc8d2ad5)
(k 7 11 0x31c57a64109469433587c1c11742502979389f579174258f1104692a409d48324e9f57b544c89f58a6a4a487cd60e09f84ccc4fa122549f33c9c5a92a4fabe2249ca0a8e9ac3c3a90651d114d53eaf6aaac4ac91151889fa8316327622951fabd4b92b2227ea0c88a5441af55e20c41bf49595e5093a12241a04754dc458efb)))))
(br 117
(br 83
(k 7 11 0x41e529920f050fd34d4234e0b111637e96e0ea9169b54888889d56e0692dda7393f41d4f7114689123c499054690f4351f3ab4daaa90a39c88d6a85bcf48dc7e1e1331b26b07354a8a7e2fe36fd41af43f60e106bf8d850c1c1cd231b6a84e9ac3f4c30d1fa548fea13d91e43d072569313d87a224446d2661b231112f67a57d4f94c4d6e9f)
(br 93
(k 7 11 0x22241cfd444cb1f66746855c948fc5daa51c50cfc94cb532950a18884eb2e0a2fd1715127622fb468fd3cc49b2d62c70f38fa0e658fd07f488674ab54c214679c7cbf22e4151245d3346b2cde50c46bcd070fd3d91abf2323f89693a6b46b2c8f86f0ce8d9f92307fa3a534396a6d329f)
(br 98
(k 6 9 0x2644091a58882a0532cb1f607f47e8e87a0532ab1f62370528f2d141a9a86774cadc3ed1a32cfd5883fbed6ec7)
(br 88
(k 7 9 0x7ea1e79c5c51b2c879f6b71223f87f518fb55af41073fb2e662448132e2e23c7f20c274553fb2c3f8cb26c6ba3add329f22220a8f3cc4f88f27e0acb446663f489bcc7991e4fb2e2e25c2233347a0df6c7)
(k 7 10 0x44c4450527d9646c1853ecb89ccc24f132dccb86a648989f2a2f365c5c5e93e2f451a65a63ec3b92a992528bb1c2a4de4cb4d271f196267054458e5b832cbb252868f869a0a0b114f89f1050f7113ce66c7088ccd8efb468a34cc27e0e7dd844f85fbcca38fc957a2fcb71e66991f51843646835f8915baf44699650d4f5b9191fc8cafe668fa7d329d)))))
(br 131
(br 93
(br 79
(k 7 12 0x5ac44aca8e4d5471b2224456a51d358dd0c354589425d51c62bfe523bc1cd32c582850ca68d0a6c588846afe6b3313951d3d7ea6a3f61a50929a18a28fe9962c8c4a5357788724482a25364d52327aa8a6626e3e50c451af3)
(k 7 11 0x444d52c447ca13eca1a3e1ed43290f64bc451a1fc2fe8686943233fc5094746c453234caf26c5789b2bc8f431330d1331f6aa543cd339a9333cd0929e521fe34c63a39fc4a9333f8ba0f7337fca53225c519e6999dc999fd62ef))
(br 83
(k 6 9 0x414992c443e0a50af636a30354994f9cc978daac5ebec889aa18a50a6450b55de23eb71224690e3ab5552d3)
(br 98
(k 6 9 0x1295a9470e69f4c91b7d8b52662651d2b1329f99aac4ca46898ab51e36878ef122992ac299564c88294c993fa7e66cb047d474091aab5a932d3)
(k 7 11 0x4dbcc51bec5b85b4c884af4994db4c94a0a414f332d3e16e57bccd332c65a3efb468f31338da8c879e61be66d332c99bed7a28c8fbec4cddecb1e62ca5220b435eb4d329d1f628e2f4fb3fabd3646cfb518798af8b9f68112e28e6725e361e67da355ebd21e265478d87f99a7d5628c999fd0d3ed96b1))))
(br 145
(br 148
(br 93
(k 6 9 0x11105099dfa8d16584b5432cfe5783a8db0d1faa10da46cbf435fa644462e849113f44ab544464e7e91746d09a1a657e3551b538994cd17425969f)
(k 7 11 0x889aaaf1aa888a79c8bf8da8c2661a1373f1269f8489d5f875234991deb11438494142517102b547a1a9357bcc4465651c6b4ae262d5094d94e3ccfd354a7265ded301de7b4ca742d5024a90954a4da61329f518ef22e84a7c27d329d152265de223172653ec54b869d5c939a7131524fccc50c6a933554fc24fecb))
(br 153
(k 6 8 0x162ef17a4eafc5fbcc1aafd77b4c3554e2849f5faec629622f4bb17a1fd3eb1848a922e79a7c4fb1622cb1e63cd1154851997553cd7afb)
(k 7 12 0xd33ac4413e7f13e97659a699026e12af7984f8fe9965ac46a8cb11195a86af0da594f6bf4c8fd0eb113546aa222463644682848fd46d4e1ed7e465412234f65a653ebb046d464da7d3228c225368bbcd5e2649f19ca31327f658b71172661e45c3fa653ecb132d362862abcb70bd41a1ea30ea6ab4d4e444d510fa19aa88a641e7414c9aa2848d132c588a7d773d)))
(br 159
(br 93
(br 106
(k 5 8 0x10929c11f8c9b53232d1f1fc9b48845e86999e66d46a7c3093223743434f647d2e95)
(br 136
(k 6 10 0x1e6bf13f050d24cad44a85d4fa848d16247c8f9a4388feb123e7d99679a358e1e64cc7ccb4f847de68d4aa5c264f332c79bed1a50c266872b4cc4cd1acb0a12d6866589b8fbcd3e6d)
(k 7 9 0x11b212f318e948fb4a596424fb4a5e68d18e3bc9f51899bbcc726663a348fa7de70518e778891127dc95461acfb659253ec779f69779ac43cccba39fe32c2671982c6c4151a4dbcc65bfd3e21a879fecb46c4a4a651d2a878958686982bcdde99)))
(br 101
(k 7 10 0x5ac44469e7171e709236a3a72799ac79a123cd6b0d2124450945d0d4c85ebec4f91a235331199a744cd471fa9f3cd0f359f6b11171115aa5c9b1118ba7d0245d2908ba5d8e45d3f1146887c5cfb588409de971334ba7d32c5)
(br 105
(k 6 8 0x77926991e6b52563f4799ab0577ccc4cb14799aa1b5320d6994b86d15924d32895181fc971b4d6995bc7c5b836a45aa25282a22b721e8fb555220a87a644350f36b55dea7)
(k 7 11 0xef06b44ac4934cc4ceaa87a9c4991243cdb1f11163862906c72c69ca8e3e17a4458e830bdaaa8e66fb24a2553226d1b15f2b17f1f49877a6ea1c245f9de9917e415df3347c5798e8fbed3a2647db1c435367dabc82a224ca3e28c6b779367da5d62f3))))
(k 7 10 0xa33547e9ab2b25226d255883153eab4cc4c4c87ea0cbb5897afb0bb7fa263f4b717a998fb4c8297a4c90535477a65764144fa658a4252b45c27d331394b2c7d9a632caf3bc1dd5669c7d261bc7d9a48d1f68faf434cd2994e84261ecb129469294cbbcfb11a34d331f5d87796e47c5dbbe1e89a6499a3e3bd271718e4fa2624ddf093ed62f3))))))
(br 136
(br 99
(br 117
(br 118
(k 7 11 0x8335cac4fafc33d3619e832fd3f432562fe6626d9efb2567dadc93ace16e9d26c9fa19337db2c8da4e28b1f07b18cda234f21ed5250d1948ccec611a3cc9c8ca871b16b1f9c87b14c16279999cc33cf6830f254a72274799393d0f34d8da4e568f)
(br 125
(k 6 8 0x2ec928bb9aa7492adc8f883958659fc971494d50695a3e66b112a266b14189993a7b4b88fce5332661ed072b4792b24a8fa5681083959d536cf)
(br 90
(k 6 9 0xf64ac99a4e95d0d1f46aec4f893a567b47b3c216f3899366589f266f32a22045daf99f2b4787e99c95a3e3e93)
(k 7 11 0x4da047badc478f350a4c3585da669f658bb33c49c7d3627c5484fcccf250a4cb191949d5189a66cf12b39ac51e2269b11eb1142133544f32b47a4ca7172665892f7b84ec9d9e0a7a85e69321a4fa0c49962504914e5ee2459e8f898bb13541a743cd3a1ed769f5f89311e5da7c489174fac5966f))))
(br 103
(k 6 10 0x8b5147c5c92bdc1d51f092130b28647e6624c83286498f70f95aec20e4a9989b848bb20dfafb041c9e6e1ac8342626126b5959f6f3)
(br 159
(br 61
(k 7 10 0x24ced05a91b1b5f8b595aec2d526129a1c253628c2ed6a768bb84d0d7f0b0bb2130b5fbcc628c52ec4fbb6864ac62a4c84d0e1624e932130b24ebb315e658c4abcc3a88d5d93b0f99b2c54a16629dafb)
(k 7 10 0x1dafb11f4ad1b6287da13432de169b1daa313e424ea7b83586b12263a1a7dda16a9b1da20c5399a7d8acb1360f33c8633cd1acb4faec798a30935aaee3e2130b4d8999463f50679ac5f62ec7dbb44ced6c52561ce870b3cc378d62d61a23446ca29122e154a68162a4d9697))
(k 7 12 0xafb2c6587dbcd1abb0cb3ed6eed1f65d8912359623636c51e61fe778d83594329316264d4a98f88dd9d43152c565a4c2268fc6d4644d2b7991f5d91b26b097dac44252779a36212cb3ec26657a133535a4c7d9d61653d2b1092fd3f435d82a4aa3cd5f271f62a56b1b6292b212cb21f0b2571b3edda7b))))
(br 84
(br 117
(k 7 12 0x5b957517d9171565bbeceaf7047b2e2e23c95b4c47b2d6a272f77da4c2fcb77da7427f1b43d2b1471f23d261ed3e12b3aa4c3aa44fb23d6e24c47b4c8346a9c4193e27d0f5589497f430fe898e649cad6eed)
(br 131
(k 4 6 0x3cc99beccb1f6a73b48492b538ab629db0f)
(br 145
(k 6 10 0xaf07553c6d2717e216a334d4e1aaa74253624c873cdf63ed092127d9d42d50994a4c9d0b53f93ec565cfc578a73b61f2b1260fd43d26af4d94646c9d3159717)
(br 159
(k 7 11 0x3ec3a98a53a6c85a8c21c8d53b4c7d9093ecfe7b98acb09b28e1679879a4df623646a9da64cc84c2cfb0b594a1a7da4c9d0675ab15969714e4243b55e53a4ca3858bf799a645d091e73321a424fe3ac2c9d0913cd6ac565857a36c53b4958af79ccdf67b)
(k 7 11 0x4252b45c2865fa34a184a570b29c49d3e8d887aae56ed24e22ef357876abe3669b14658932761224c9d315f62354e44cf332c97beca7868f31f679aac8693a2058acb8b8ab13362b2c62849b1596b511f55bb4a79590b32c419424ad178fa4ca731495bb69a97)))))
(br 79
(br 149
(br 117
(k 7 10 0xb111924c9ba8b3c126671eea2bb19628e99b2d3a1accb27e9b5d820e7e9b13b1967a644c8f63cc8f67ad448c631ee861ed42106d50b27b03c9564e8f08f1ecf2a8a6d9e1fc831ec4e60a4e51a592668f659470b27f2266b24d6eed09d5b91e50a3e46d1348c9320e1aa7)
(k 7 12 0x15ec52ec3b596799773f1e6132b1315562666a9dd760eec565a5c1fcaf559762bde6cf15e2d4a15d8315562bd7665ccd2e24ccb15ef39f8af2521369929e72bb91bf45783d9d52633ca19ed560be50cd63fc8c5311f91a0e730ed3cb541e5427b5d90b13a859648f315970f0b562862aadda53976133318f6bb3ce7e16262aac628c53b526cb1963baed2f1b))
(br 139
(br 117
(k 7 10 0x2c9368fbb447ac4137638f93349c4ccf647d4626cf0a33cd3326c56d33799ae3e58c4dbcd3383aec44c734cd1e7e8a0a7e914d84cd324790c93468fea727ea893a5893f769532a649eb70d5d8589764ebce66cb)
(br 121
(k 6 10 0x11b2bccb13365a741faab4bac426d5ec514124536658cb0f24885546cda9b11a3c9221e4da6b91850bf4288f2cb3d8552351f4ba0ebb)
(k 7 11 0x6d1fc9167bdc8da8c6785333dee41c99b3e122869bd3636ab2861ee6e1ecbf1471f12f079987b2844c9228f9ac7e98aa70da1fc916a8439b4731fd09245329b91aec1227ea6693089d464ec54b89706d93bb5464cc2369199a46c587849cf64bd0ca198b331fa87a1a62c8d76cb)))
(br 134
(k 7 10 0xbb2763eeb03ae47498ca82226f70cf89c9c488bb42cf71b105464eaeb9ca640915dc8e3646c3c9271f23e8dc4c46d3f488cf3cc8dd6a713f8fa467b91306ba1a7f0b0793486b3f5031f2167ec8dd628c67c4d230bb4889b3dbae4e24cbb29cc513962c1636b5)
(k 7 14 0xbb50d450f0f62fd7665817e89944f651c9ca6c3e1632c5dafe3632cc5122bb24e8d8a18593a5d98a7b1969741de613abf32d130ea58899afd3a5dd0c99a3c122a0bcd3a5dc7dd66f1366589d03fb2cbf3c9430b0f2a1942bb3d93359c85d0c32e67134b9133cd332ee0e17f0b0a64ceb6f324e99c4d9f0910f859335d83dd6e364cd1b2371323c4895a47c7dd6a7))))
(br 74
(br 149
(k 7 12 0x10725c93820d2eed8d90b156ed878275264dbb5d6b712743e164e87f236165d68f76b2c3f616af1fe126b59f8d53b52e1229996b3f15646a5e360f68d09b9e9da4f4edaed0c234f64ca851f878b51aa46a5c9ec8dfa0fe8d1f6508a13ba4c9975aec55976798f323ebbae829aec5dad6a216a26e46bb8783f8b52a89d1fc55a89ec569323daec2a8fe4e9271fcf2274791fcb5a8a4c5462e769f64ca6dd6cf)
(br 139
(k 7 13 0x7b9f675a6c768fb67aac4252632cab24dee2ac24deefb04dd14f21564dc4c93a8bad9ead03ace649bdd970f0a33d9d64ebcc24c33922871327f918af11a7f1f612263a1a662464646caf79a1cda21ecb15193846964a1849278dafcf60f34ce3eab2867da3e8d4b90f0ef1f23e7d9fdd61fafb07f4c8ea1fc56a6c933c9232320e8fccd9ebb)
(k 5 7 0x33cf32647b8f33ad261d6f36793d4a576b5067c8dd610e4ccfe3613f67cbdeefb)))
(br 134
(br 59
(k 7 13 0x3dc53c6c8d9ef133cc7b8b52664ecb23679aec53b4c26d4e0a72d672a38585ac6d7608da4577171468d9ee9909918a8149ad5962644cbf5e6236a72d5a73f41c47da644deecf0cf3ce3e12b47d26bb2ac89a56cf8b84ad2e47b3c3c9224ad1f40a4d6a23633e2f3527220e7e48ca434d5649c7c4996e67cad4e5252b4a4a0a0a949193ace532eb)
(k 7 11 0xfb3ccd31e669917659f73f1463ed5e69c8c798832bdf669b3c4fccf9c8cb33e2e2a29331469b3d6b2711f4987da5d6245cfb196558f357ad58b1b0d34d8831966988b96acb9fa452e13641c2c9cbecd367bdc4c8a7ca51f49848c9d291f64a533397b91f45c91a56fb5889920c91a4ead1459184ca6e7ef3049ad64e12669ad63f391a6133391f65ad45263ed174dcad9eeb))
(k 7 11 0x26cfb0fb26d6224ca2ab69b62bcc46de6bf23e19d0f629f6838f71fca1133589da7ba3cfb0b55055a79c7dd6ab0ce5192e759070791bd1eeb58875a3dda1d70f7b828b5b87a5d8acb095923273dd5609b24d5af77d889aac939fa2b6a29329256a1e95a6dd6cf))))))
(br 132
(br 88
(br 99
(k 7 12 0x899fc8f65a7c435e665a4c76840954435e65d1d6b61d45ba3276975060c74d125ada04caa30408e25bcec4f95b1b1df0b5184795a7e91f5ba0df621e47a5f1310d49bbc9fbede64d44d447e825da1ab447ce2a312977bcd76971fa3f57644cfb2ede6cf)
(br 94
(k 7 11 0x11211e6ac4e8e23e1e3549f43d9e9b28c4793e0fe33d1c9ea9217433c6e6b0f83aac0d7233f92322491a3e1ecb13e47840a5d56136418ab47d1c3ec8f4ba0e8126723579332170f3f44b84967efb57a6d9ef3)
(br 119
(k 6 11 0xb7056a5ccf41e269b040ca55e26694abd26f30ca3cd2e83a8c4cc93878fe1954683b2c50e6a37a1a4d4fd26653529499da1fa4f9ac6c43526f34b99e26628637354a60ebb)
(br 79
(k 7 11 0x2324b6e226719a49036b1961fe0eed09b5d8bb28d972316e10f89b3c89abd3621689a25075190711e569e475559075d8a191e7941c2e8aa47a2597351e66599e3cccb91891b550732cfe3cc56cd432e5a1fcb7a0a6ad58789709a2dc5d9fd192ea254646cf30cb94c8dfb0d)
(k 7 10 0x32c6595651ab44d95665bcc3cd5e65826de6af25a3ecf3a0a8d1226ccb0fe87aac2b65aa383855c3c3f652f34b8d52ac569aa7ebec43d36f3678a319f1320e41e6abb21e51b2c33e5e27ea394bccef0d)))))
(br 80
(br 118
(k 5 7 0x23627d0f83a6c46d0f83aac87a8c1467b779350a394bbe0ebb)
(br 148
(k 7 11 0x31ca32ac33d07869ded320e7ea7e34ccf19f534fd7a126d38698e8312324c839fccf4d90733d569f03dbf50746845e46954caec2fc9706177a8c25dded331d2643448d32955d86d0af4d86d69c3436bbc5db1d9ef3)
(k 6 10 0x1fc1fd0f34e0e2bcd3126c779b3c798f32edde63a34859764b849dde24cbb63bcd9f0529a19ef3a0849c5e7a9914e34d9e3dca733c9d9c87f33c83aad3e33c4ca82612761e12e49d8e69b3de6bd)))
(br 64
(br 103
(k 7 10 0x2bc4f941569fc2657b0f15ac70c7569fa6ac2c8b8ad25f0d20f1789aac1faaf9197a23efd136ad63bec13649cd426e5f415689da829b6a87e92748d1f6aa6d7a1134351f4dab5ded32e2226afad84cbec24afb4b92f48cfb57a6d7a2bc2b7414dc3c4db4e1a1a72909b23d2f277789f24d8ef3)
(br 131
(k 4 6 0x21e43d1b5195627d96ed)
(br 145
(k 6 11 0x3f4aaa9e9f17e65cfc29f6d555e71716a519e67ec34518bd69c7c04dadca30dacb4fdc66a4e42dd1b3513665947415ec2c21ebd45d367d9a6f708bb55365f88ba6c8f13ebf5183fa7d96ed)
(br 159
(k 7 13 0xb55fa3e9323eed16e9ba3e1fa4d61eaf2dc1b56e56b1e8646c1deaf31e366b1054d6364d62e2dcad94d0d1f4984b6869b25255636ef056ca6862647f3b67236afc4b8db1f51c2c358a38685c66aa0d5431e53430bf5198e6b85bcc5790b3dd8efb23631de62e33509927ca3359f7410b50c7b8cb68613e7f28cd7298590d45cbd4a44b937417b89ca8c8d89985a7ddacb)
(k 7 12 0x3b547131263d917047a19439cbbd470b17afb0fb9a886bbe52f31293b485d05467d857cd435ca5e6c708fa6d7a28c47d06879e69b868672b4f347dded310b1fd3e7db2c32d3e28cd332d1222e27e4ecb3ec948d3a0c7d2647dda97)))))
(br 160
(br 40
(k 7 13 0x3ec8310f2f42f512c7a69562f646123a190f8faf4578934bbbc44926c78588faf5a631df6b71ee579567d88faf5a61f627e46955db542f53a18e9d3a8c741891af45ea1af717a9d8790d3544aa657631c3fccc48cfe43c5eb1cd70b2864d6663549991aed3ecb12a31c99868bd0bd99b1d3a13f4ca544fcd4bd85895434255ab351324fc8d76132ef31c7daf424e5e91c359ef3)
(k 7 12 0x3ec7b9dacb15e5f96ef3132768b73b4997798e5e899b2d0b21af33ee7e7b0ef5b8cb3cd3e3bc79c35322ec951769f6a87dadcd313ecb3cd7a8907518cf32ddaa286bb1965dc5d32434ed1962ed1986a648f9e66590d4d576d54f869b54a391f87adccb3cd7b231a67d8bb34daa0d59aa7cef31c4f936bd79b3c7988faec79b3daa3b4228cf2ee1a51cb736a65de33c65bb58e71))
(k 7 10 0x869ed0720e5b94665976ed14e5192a26a4d60ed3126cb12949bcd5213599aec8bb2c5d99ef34fb54698b74d844adca332d3e2244f936cf79af4288a3768b724c7d9e6cf2168d996ed638bb19e7523e3cd9f051365199646d76ed778fb176699e613fa3a6a5154b542de262ae3628ccb2edde42ccb1271b63bb6a271)))))
(br 140
(br 88
(br 94
(k 6 9 0xaf46c6395efd1aa7e84cbdc89c3cfd67a6c3c9227e8fb6aaac48a8c1fc87a3d3643cc72867f4f9693b5331db1b28e46cb)
(br 99
(k 7 11 0x3b63685a8c37aec76a6acb063489170ca8718d46fb0929db1b51876c6cfd5d896adcbb063a690d9da2ea313f31c6c20e76fd7da5c26b433f576cf041bb51e1357da0d5a3ed6e11e93276fb7e8912ec831da8f1179a88a86a4c24e2e4166676a7d96eb)
(br 79
(k 7 10 0x3f55e9b2164d50d8da8c879469ab2c659336a932bb10b518ed2644ccad135584cc7cef5da5c4d9764359616e9b2edee3bc4894f0d8d8bb266cb7ec8c49492c9c56c3e2624a6ac4d563f499b5576cf1231eeb74c94e415da29d337e9232276b13347b2c22a66fd8b8539dab71057694d8bb2c32e66ad1133cb566a3547e9971710626ccb48a6448dfa8da9e1aeb)
(k 5 8 0x2ec8d9175da5ccf10f3f51b4d9463f51b2259613344c6c99bf576ef))))
(br 80
(br 118
(k 6 9 0x9f256f743c2672b4fbac95a7e4ad3f4a97a43ceb97a647587b25c8bbae1ea313e758ab152eb87b547793e4aceb5589f3bd771b)
(k 7 12 0x1526393f1b12e2a5d6a319e638c77584f98f2529cfb8d84994eeb2edfa8d0f77d956698fb34d9e2acd329dfa27546bd21a2eccf77869956f73ad1b21a5ea0c7b99e5592b435d69f1de868f73f477c6d2abb9485da7d8a99075d449593f29498a92f50f1d69f538ab34c25d2a0c30d4fbac4fc3d9ed5))
(br 72
(br 118
(br 101
(k 6 11 0xef226bd17a9b28650cd6628bd28df6c71354f84f9fe6b23c9fbed7a1b48f7789f3bd3f0a327cd662bfcfb63c6c22e975ebdc63899cd53eeb)
(k 7 11 0x19efb09f67bac7592a5ea36ab0f74fd1b368bb7797a9911b7788ba5ceb5588fc2c9497aa18978fc6cfb63a8c4acef879ee4acef4fcf7858ef1464bc7cc50da4f8895e84aa6e5663d3447d473f8d89ca56a92367baf458cf7112a6c6d065351b51b1df62264d51e9f27e479357daa4858637db1dd6b7))
(br 94
(k 6 10 0x8dadcd314647d33265a6659337da74266370b24663892c4c63a564ae46fb5b9563f4b7136996984da242e96e45cde9765bdc3dd32264fd7d84da65a6cf)
(k 7 11 0x8f216362a597330eb5ba36a70eb3dd97171333ee364e87db1d8a3f4cb19632d8f2516ea71d62a5ee1eecb3ad237ec5e528d0c533c8a86952152ad1a67daddee0a323e4a99a7c539f6a911e999f6c78d853adc498f74a56ea911a498fb5bb1c8d9ee176664949ac2d4642cf7226a75ba7dd7051d62eccb21648d8a3aca1bdd1b94a6d1f2d691c5c758eba0c353e0cb699fa8dca5de99)))
(br 160
(br 48
(k 7 11 0x3ecbb266768bb34e3e67cac5d9234fd969f0cf699965dbbc27cbb7699ec72564f8419a72b2ec859769f4c96e26596f7077c2d6e19697d748b91f77d346990d65cfd320898fb4ccb12a2253ebb6a88597669a6469b559f0f065a4cb72b58e494ad112d528a47eba86a653eeb)
(k 7 12 0x43c24cb71bc999cbac76976224ed87bbc3acde28c7596e67a75dac723e7699e26444adccb7b85b8a3d0e26099a3a6da665a261ebd0c77f9333b44d98ecf316264ac41af4c77d8bb4e45e92a63adc4352a26c975e98ecb7b825450d36bd859a6b70952f512276729912b5d85d94e8969b547b9124e98acb878ad112d52642756e659aa4ca7c5bb1dd651))
(br 168
(k 7 12 0x8da9cef0b77da1653aa429c9d9f8af22e31df69b0837da9d120fb7ea6d9ebd17a2ec2dccf7d8835ea758e18f1b3ec2acd541bad52ed2668b9d627c5493e27e9f8d9eccf0c72a5265b91742d3eeb7689f45cef0ef6988bc3576890cb42cbba1853b4cbb8f869a9e1a2a5f73f0ef69b3c24d4e24ca32dd2a23c7da1a95a4cb75490d4fbadaa61)
(k 6 9 0x4ccfb2464ba1e43dd62de7eed19e5d8bb43d3217667cd6661770f76bbc1d69d1354ebee0a43cbb12643cf67599e9d2a5dac707dc8ccf41863a0dda4cc7bbb47b95e51beceabd))))))
(br 117
(br 134
(br 139
(k 6 7 0x11e1acbb4fb2c5d96396c1c4c98e26596f31e6b19ee9f8b11e66f4d4932564ad3e13ecb79a06a2fd)
(k 7 11 0x4b48510acb3cca19434d9a63dd6ed517a4f8519dc9f498a34084dc2d6f3906797649ce5422dd22588770ee42eaf3f0911dc919965ba7e872d16d4087749889cb4f75bce682991134f8b70d36a8a7c4d6e9110b2a4d36aa867220ca334e0e13e36a85faa70f319e3149355ce423d9efd4082ace49ca84910819cd0532b5))
(br 139
(k 7 10 0x5db542053f8fbcc2a28f27e4a2ac4b66a9f6a8c51bca88f748a3c96aa29f6584088158d1449a6a40d45e713236545e6658a127d77070cb09328e3e9f23e62bcd021028f102c50bd14681a8c7d2226a930799aa7c95af44acf346a0562126c72ed42fd)
(br 99
(k 6 9 0xa111f49ad4658b53b65705136498b57e9e65bc2c5b8cb2de9226a8f126cb998bd2344da04545029328647a3f350b4a7e862051eb79288127c62a56a4a4d6b13)
(br 94
(k 7 13 0x51afccb4ac6a94627d965bc4c3b522544b12664c8b732dda91898b74d617551624cced2c4bf82a0e20c318ee912829993258925264c29f0614fa4a76cd47686f13c7f16e519dd22494ed2a3414fd4e261845f93e9fa6617431aa519072c6a39fa571f0ab28d2246d1341d3e13253c2c519a7079f835626cf29e56a1)
(k 7 11 0x24cb71765bc1c5451e50c4c4d8815b91b544a7abe3b6a2b7898b78391b7e889b2c7991e7e9136a9843c91a1860b251072dc8f488b758a9c28c8f488811271b63632c8f99a462607b9ca048991e8fa460eed9aa7c4150744d9611eb712224d42d55389f09365cad6a2dc5196e46ca16ac4c5588da7e915b8a16ac1ddaa9)))))
(br 141
(br 131
(br 80
(k 5 8 0x28c4cd3e27e2e4ad176294eab14ed328648e2e1227b9a88ba652a2644cbb5debb)
(k 7 11 0xb70f29696a28cbb76a7ca1a2e47d121464caaccb7692b099a5d969f62a04448bd4cc5157a9945d3a28c478678faaccb768549173b53ecb34d8a3bc69aa54e22ed53b4a189b3144dc8e2e50d2328ca1afe6a9f0a7469321469f13e7b265daef5da446595616e913f499cd440a6a2ee47174f8a3266bb778578ceab32c82a8d7ab1))
(br 145
(k 6 10 0x2451a50c94ed29c999daa91da5397e2c5333b596bd176538bb176a15f997170ad3ce2e06b246aa50a8ddaef)
(br 159
(k 7 13 0x314b51dea10ad136bb8b8815ad0c5ac7c28c76aedde3b4b565bfc5a85aa3e9331502065a7c54ad6868fa4c5a932c51a6a7488f31e6659e5621e6b129c6393e408794a9529350bf42d5e6244b55d9460f6a35e8b5549251e72b47d8f05)
(br 166
(k 7 12 0xa92f44f9434ad525e9ec539da2273329c1e626ed4f8ed5e8ff44d252d4ed638afa7c54a3cfd17a549965dbfe562fc54a4ced8ba4453976499251764fa9ced15e539772b1e62fd771714e5d9daef3da847798e13e77ccca71964f9df179a8245460bb1755a5d7ab1)
(k 7 12 0x16b1f16a8bb14519967786b47c1ae2e76bbd2626a9f31d173bd762d4ed45d8a3bd4e912567789f9294e3cc9f0f24acf32ebf62eb10c727e4a7694e44cff16afd958a73b5de3cc5dbf62ea122e5557a45c63c4cef18e5a9132bcef519ac7f9fa928cb8b8af34ca332d6b514088b94e7514665bb48b9054f8a73b5ded515565af5223bcc713329c7798b17a8cd4812f56289)))))
(br 126
(br 139
(k 7 13 0x15e58c409cc41d02ab24c40962a34f8f70fe287514b9eeab24ca348857946812c55b0b13e628c548962126972b44984fa4d8f2ba89eecb0f74893524d42434b195f355883da849591aec11a932ed2212e2be46bb508cb0c565b1c2b6937789331536af40886a4c8109b57c8d62f3)
(k 7 11 0x28469a9c79a46055a3d9ed332d02b5062ccd9626647ca14acac5ac34ef5d88faec156cf5ac34ef2f5a70711a34cbb5094341c578819faa42860ea1a72bd09f3085dc1d432b9985da67512bcab88da89422ecaf246f74fcac286a63dd3e2be56bd0794b99ec792850aa450af42c4f225c6d50c354e15286a444aa1aa11464fccf3b8d3838c71273f65a056b0b))
(br 123
(k 7 12 0x49b561abb0cf5e881102cf14eb714ed586b4c86a5617a8f354b715a1bced5ba5c122b74fa562b62f2315a22f436a86a95b173b51ecf4d845d1f2512226656b711792848bb5aacf55c4c20450c8eae33e8624cbb8b8204d686d5c8697e4d8c75dd0d5a2a49348daa434358c226d3253cac9584a95283a794f3f5bc2c5ea7e2f62626c8f8b85ecfc95c4c2a523171228b8815ac352ecb)
(br 147
(br 139
(k 6 11 0x3d833d22d515e4bd4367ab53619ed508167ab557130bf51c2c6aaec4baa24e933244c712ea34f8a325d5a2470d5db2c658af1623bd269709b57c8e26f3)
(k 7 11 0x79b3c6a8a979cfc245da1a6519bc488cba9a645354624596ed5e8799ac9b32d8e3cc4e546799ac5786f264ed519e67b0af34ccf4ca9676a6ddf1316e14665c8cb75e85f9aa65a64659e6b59f85354665c4e6b0b15651976102ad0a3859769932d6b0d))
(k 6 10 0x12267c4d0b2670714185cfc4892341cea20e51ce467ab502245aa1aa3ba454e15a815ac34354a7868d5091539333907b4c84c9ed9ead898a74ce0eef))))))))))
(br 88
(br 132
(br 101
(br 68
(br 99
(k 7 11 0x79aa45d8a0a16630cb4d24f17878b548453498cbe4ea979a4c5d90b878ca43c43bbd06a32822887f1e65324c63af91b1531749e9245e664cd1324a7ecf42aa26a315b1fb4fbc8b71547faa87f1e48bbb687273594344c6b24d33479334f442cb6a31e6535295068617e6696c9e629f)
(br 94
(k 7 11 0x22c37aec7f099bcc09637d36de99b5d1ea911e398736a827e638d9cc919fdaea705a9de6f10ba1a467f5d93d8782d50fa69aa671538da1e731fdae9b10f2ec93a6648e527fa687f9290f24e99a2d1e1fc7e8febb152174653fccdaa9f)
(br 84
(k 7 11 0x20ab2c3cf32362671bb2a6ad703fbce520832d46551c3e361cc19547290b543cce399192d46527d471b6b8f3094c8d468d8b51be66d70ae99c3d1f4d1e62b70f3ccfa14d98c6c9aa5240d6d193abf44cd3e79828d4f3123e1e28d0f0a38bccdaed5)
(k 7 10 0x3ed1b25e3f91ef311b9faec5d9e63ccbb1bdaa4783f56a9326c879051aa650e2b56ba8d031706ac9ca39184cdaaa3768fd1aa859faa34093303d3fa4a1fdfa8125228dda1547f99b566a0fefd24683a4a6507eccd164cd468f90a7c4865226c9f0caa313e19546d713e6bc863628d330a38db5cf343d1e22c3cc17683331953e7f10fad90615b5b20e0a35cca2ead75aa8d02ef))))
(br 131
(k 7 11 0x35c673bc9f0d7549de4ecd73ccef4f9fc4f8a9a7c54cfead1113fbce7e0ef3e87e9f6aa9f3ce668b13f1167f8693f548a9ccdde25b0d266ef5692d1de654f87f0fea92369f6ba8c227355593b86861947358d8a4aa5353be670f1365189096b3f1fd160f348cfe9b5e8831fc4dd2979a6ca31da5ba75de1e49193a4cdaa7d1363f9953ebb)
(br 138
(k 7 11 0x14911f2702fc9e929f11e28e362671746e92ef0f327cfa4451713a4f91f3b12647bcc4787d4f97e92c70fe2ec4bcfef308cd665ead458f3778799fca34f8bb27c51ab497bcd8f0d2321d51e265062ac8f2923ce629f27e4fc2c4d93e1fd1e63946ef3eaf448ce21f4919969a0a33ea6432c453e1319f9fc4f8ef3f8ef47ccc4193e127779c5264bd3347b1de62d5332223be667f25e27f23a686588a8daea9)
(br 145
(k 7 9 0x10f1fc1fe7e1fdae4ce1ea921e26d76bd2b642e1e0ca7d5da7c4f97615b4fc9c4c64f4f21b3f948ad2ec4a4bdb18fd2a527aaa7cf399a2c41853cccfe1063fa6d7a4354f4fc4fcfe99bcc233339f90d3faed1627441935436621fc8329098a0c411f5aa32ccd3e51)
(k 7 12 0x3dc639ef1718e498ef2b4f731cbba187f2ede7272224998e0ef0d31dee13ec779c3c0ff2917ad59f8bd93a1e1f58f0b0933989f4588b27cf2264ad89ac66869f21e9327861d6eae2a48b53c6c9398e46cc77782153f1790877a4c3bd169f4087d18e9f1264f94f0f1264fe22d7548991d42edda7d2057b33)))))
(br 107
(br 121
(br 119
(k 6 8 0x9b8cf226528103ea0452d1317519ac4b92957c2c578cf25e7e51c9ea6f6b93a6c4cd5e5b854840cf55e891024c4ba9096a974d84a5035b16a6b133aca5c2e92940949252813588199c55471b)
(br 94
(k 6 7 0x8d90b2ea7c496164cd0b8dabc20c46a3d5e4baac495236a92f1ab231aa2064b3f578971067f93820d5e890b59fa5e369b)
(k 7 10 0xbeab21622a7155936af0389ac3fa6d12a326e8b8fb46d6e2bc7f25c1c523578d59fb3d3609b9fa8d1b3bc3442c9b578fe5191748d1b86833d5e9b16f1b90a7c518999567d26c89a4828daa899b91b2628891b236656ac84518d57d8444caa38dcfd062bc9b267070af4d9468911ba392f86851c6c9b9fa5c4be1a1471b9fc54e2a9)))
(br 125
(k 7 10 0xa3247070634d8af559471b3548d8a3979dc2ac97a7ea38d9358389742c51e36b2c8d3228d1b1473f88855ccc9f9fca36aaa42ac4ba0e3625d3348c57d4e4a25c57a6c4ea0e8daed322242da669704d52e8999aedaabd)
(br 133
(k 6 8 0x4d94e44b548d95a2bd6e9f09f8d9ab1704b91241aee36264972ac679433fa6daabd15a5b898a665aaee36ef)
(br 141
(br 81
(k 7 12 0xb720eadcd43296a0d54d865234b538a262e8111f1ae4e25c893196e9f11e4f8839f89909fd356a329c60e0ed5ac5c47cb68c8a7468715a8cb4d0b632b55124fc97a7f332424467f1f07597a7ea74baa42a5594194916a81318b51dc18d4e4554d99a3c549940d7174a6ea56a05120ea4b173ac98c4ccc7350639a85d40ca52eef)
(k 6 10 0x8ba049f11ea922f151025493e26b5321e8fd0cce15218c719ad4d4317a54ccd5f072864ccee4fa5c20c225364d52e637787d22444a6c87a0cef12e43d12107234db557abb))
(k 5 7 0x1de28723247070c651cfa25d12264970fe9b91b557abb)))))
(br 86
(br 99
(br 75
(k 6 8 0xf321b1f26a8591b4cca0d0d7625f0d1774379bbca192f458751c442e6a8951949287350e30d55c4c1d6ba33c33e2699d3e6a44e1afb)
(br 103
(k 6 8 0xfe77cec4ed133fbec7d83fbed1ec326a3f93e0ef133ec899f6834eaac4193abb08379a1642e3e77835a248f26a77a0e26a3)
(k 7 10 0x23679a86831569f23c8da1622ca31069f292285028f8988f4fd0d7d88310246cf386a8c8f102a1779132ec8db0c93a5a285def32fc5423c5b8b7869133bcfb40bcd161334788f89a3e44c97bcdde8b6182ec35355d9150e23cddf5b0fb42e5a3bd29508f32b7133ec8fa2677c2e828125244cfb3beb611e6627cef85cd54689)))
(br 119
(k 7 10 0x9742c297294bbcc102f30f386a5d364d529434812b20b69b40bcc495030b51b3c23d02878891418a86767a04142cf40a6d461354a6670714140a249fc3516c326a43ca32263620f354e9071079da6b1b10794bce1abb)
(br 134
(k 7 11 0x9b08fd061e26cfb3fb0c8a87f83aac44d563dc79a267f4db3c2ae2a48c4dbcd1367a8ca192f41df64be2620ebb798c33cd4129dfa26abb44ca099ef3878bb25d0723626de715519dc46ccf7994612e67c4c8ac6d569f05591361cbcf3177073f8f34bc8941d4625c5d9865f2af0729dfa8b)
(k 7 11 0x42c89835c4d46cf08328d3367897147078d851b3e26ab07f83883a744ce6a8f619334548fa5c0bf3344e6b075589b1e628d3389ab20f344e4e99d262220f330a34cd9e83c4e6aab4f91b4cc99c55071ee3f51626cab3f912c31134d83fa6d861570726c478d650a831351b3d0317))))
(br 83
(br 79
(k 4 5 0xb73548dc2c4c887c1e264d51526a45c1e36ab)
(br 135
(k 6 7 0xa344c8686324c4366aa38dbbc2653621689518fd41c8690d4fe3f1b61aa40978da3d862268f55889a470d3544bc6d46bd)
(k 7 12 0x10d1072dcd58985eabe369b113435163557aab1de46cfd5e8b754b0c7ea360ab7ebec9a96e91c6c89a4648d358dc351642c5192f1b7790b1f7071357da4685bf4859f6d51de23c99356663564248d0b7e9471b5490b1237e8bd6abec14954df68f3557a77ccc85abc4553f25c3f5568b8693348483a42868fb9fbf552354549fa8f5ec6e8e83)))
(br 77
(br 121
(br 119
(k 7 12 0x4bc44a8c3fc3c9882ecc6362a7319389d46c3eca50d9f89fc95274c50d20e2a48b44ca68eaf20e27e62948892b64867e8aa625d24e364e9214a490a6294974930949fe0f4786aec9fb0e1f48a9c48d91e40a1a8928f31b8adc435164bc21b2faccfd464a492a43375d822d1f470a33ea064ecf)
(br 94
(k 7 11 0x45433c1c87a2e9709747a1e0ba32a24fec324624275204a3c1ef212e83d1e922052351e620ba8125e9195ba3c3489ab71b44abc3e912495370fb5b1fcba43caf1259b9fe8e07d57d1c2bceb5b1fe46bb02e9fa43e4a81a99134c4176b32f1fb2386923246486debb24a91cfd279b92149491d8d5708b1fe6f3f49daacf)
(br 134
(k 7 11 0x2ea055e4fa247e8fb1dce24a4fb13e174ff3744cfc545479b89fad8a3bed5b4b887d048795e5d994bf3127ea3c8c51d5e51e1e1dc6aa7d770713f9193f4be0e28caf89c549fa1e4f89796da3c1d3745887974579c49bbf4d54089fabc9f14738a2c9bbf646cf)
(k 7 11 0x23d2f27e5d9fca992389a0eaf20e5bd3f07544a462ed5d279bb3c2ee0e2bcbb4483f95f1305d5dcdd9e9f1135786a9fd7624d2317c894f90725c4b8893fb0c89a0eaf40c5c83847c5d2e1379f9fd8650c51e0f211f62227f83cfd5ea9))))
(br 93
(k 7 10 0x38c1c98a0e67bf49891b9fa0e67b54839377e9236a9073548f99efd8685bc8c5bbec9f89babe471b2361fe470790a2c0fab71253ea64e6328288ea3c8289f53244c8daa9f20e858fd1fa831128aa4c2252e20e7d3ba8e36ef0491cd121432322494c9494a470710643cfa1cd131b4c8778ff071429722e8590791b3d460dea3883919d424a466520e246a3679f4a195b09b197e9233fa25aabd)
(br 79
(k 6 7 0x47d150ce43caf24a67a9c1c2ad3215e815bc2c1cc47b3c48542ab4c8af07f7b95ecf6a8434e67d2256f13)
(br 135
(k 7 11 0x10b30c28eb71b1465b99e83ab625ccf89867c4cef0d1072662625c89c1d561c51328f0723e5199586a909abb50b8d84ba0f1342d6e61bbc23e0e86a16226a367907558a9c948fbf4518cf076190b20eab1da0ce8fa38978fb0e36bd)
(br 65
(k 7 11 0x678af839aa2bc975b9072dc67b54a0bf4ee19e992dcd51f6fd45c343f8fd265860ab38bf43892341d3f32b555ea9132226af6aaf485bbc7ea366a8b715ed515efd15e9fa3e67a8c83a7e679dc8f8fd619073f4d5578fb67a2e1a1fc7eb0c9192342c677e8a9a7e656aabd5242c147155bc6ddf55)
(k 6 9 0x2f43557a77c2c5b99e548d55ebec1aabd6795f23067b55073f84c9aa5bc34efab923157071aacf90c4c3bd6e838f721a717e9210a938bf636c3))))))
(br 93
(k 7 11 0x2370d236c71fabd18e3f5112631b908713f61a28c378174ce83a388391bf57b1f2364dde63f448dfa48cfef38691b19ef312ea35e84b8e2678fef312e44a8d8efb09f908919fcfd4d61a07f9bd0ca6bf46187f20d47355ec1c519fa1354e93594cce0e2b22f66a215da6322a348692e8bd43d2176a0c4ca4c839122529ac9d2ea38d82161a7f1464b917590d24c45198f29ad9741fe420be7f86a4de6ef)
(br 121
(br 119
(k 7 10 0xc730c26294d6cd685a8c31ccf97a2c26f595195e1c44b97433eb2a30ba8aa2d8e25e8b6192c5782e9415662ac72b2a0b3d162ab2912f412b657d649887d94a8242eb2cf518519ac454cfa0a2d868110b3290ba090d48512565414362a93)
(k 7 10 0x8988b619150ff0755a046190755867cdd1345845b3c83aad3f2107da26cf22a83aacfe2bcab4dcfb7ec344583fcdd4620447bf5861fd15116564813fc1d56bd0831068924e85b3e6e5343fa169721b15216cf8988b20d5b24f4f10d0be8138abc8aa3caca22455027f11a85b3df6c7))
(k 7 13 0x89a0e12e5b50afd8693311f1b2364bbf57a20e7ea2ddec320e41cfd8697aab1f646ca6a628a99efb47b1c10a31915469fac38d8469fac38392341c619571b8688da16a30fd45b0dde0974551e455471b63d5433d0d46c20c898d8ef85b1d4604ba0e36bd2368f8a389b1c9dbbd86226cf06728d7b0755c3c3f447a2b1b1fb070638ff116787f83c4d569f))))))))
(br 140
(br 117
(br 99
(br 101
(k 6 9 0xad2ec8713a8307f4189f97c999fd5a8b26618c4b0dea94185d1bc8718d228f0ed4784ae0b3307982bb50622283225224c50d5da4c49caba9f134591144c938b89320dda22f13446669f)
(k 7 10 0x22c47b0c61a271124c4cd1e4ccd5446269f038bedfabb093479fa1272b243133edaa43461aba0cf2ed461b2b88a0c3eced419333b51e1f637926837e96ec5286478a1cd4a1a66717d8fb1493ca3d864d42bb338894f23d2f9aa2e264348fa564b276fb1414acd248861d0e924ae1b111f63ecc37b94346d113ee3e0f248c4431a7646d2f8299e6199cd506ad))
(br 84
(br 107
(br 106
(k 6 10 0x39926557688bb2e668f11f42e2e7d87176a6c8b9f676a248d851c6c792793e3eced9fa0c8b8499967e127334fcaa1cca30e68903a93e7e4fa0e36a7)
(k 7 11 0x29d3313538a9aed085c8c90bb6369909aa46a7106ed8da8c9f89924d3a132a728e36b714d8aa5299b2c1568f9990d5145162e49dda28b1799a3c45e66cb3c92719733a88a30a751996650a38fc34539465b996739f820ebb1f3ec1cc834fa569fa9c4f997333b63711))
(k 7 11 0x2ac87a3c0fa8f48a1e286994fa6c46d114c94646c8b4fc1ee8da44e645cac48c328fb2b44ce649a7c7b92b8dc3d6ea712f49a6a4fe4625e6aa2d3f3788b4788d222650ca8f4884467ea713a4ca664354e619fc94a2a7ba668f9591512661a2e888c39abde1e24f4f1271729f1513a47824e56791bc7511e656accd3ecb))
(br 79
(br 101
(k 6 9 0x117484525359988b222993b5069d0fd4462e8a92b4d4a9c5dda44444486499548b88590bf6668f13526a88c5e5225a90c4dda5253510a32c8666d501e5264fe4717949235062b0d)
(br 83
(k 7 11 0xab266731134cd563f2a68fa2691a565252b08f3599a3c559234cd2b47bf41cc8bab89320c7322d1ed521a23d319a84790a4c9cdaf1b14945a262152621e8dd4ca7c8c2934d2a71b444ca534d528cac146bf13264e6b7)
(br 107
(k 6 8 0x16e6abb5330e69916e3b53345daa4a55115a1e51f33889338dd24868731967e27eed2663646daa83)
(k 7 11 0x8f03c975aa485568308dc855713149479350ab9866a9d26ad50a2aaf413c83f985330d23e9aaad0613330cd44cd1e13547ccdab1789ab49a92747e2244e2e50c47e1b114c889b55da21a990fa8b9da48d32d55d811f49435173cab49f9165262ed50fd3564648d4344e22996789956c399293dd221327395d24246924cc4d6e9b))))
(k 7 11 0x46c55bf453b54399aa4e8fe2651ecb136539fa6a84eefe8f4fd970d08f11eb74d888a3cb75390d2744c89ddfe1a1ee999be2e8f65a44478a797ca726a88a3d563559614f3f123659fca79153de6e8f1fa88c7e1aad11b3f58a56894bf45455b114789b10d9fa9c4ba3d6e53c474c43fb1491a5288c3425f5355c7bd3cc615cc33c9068f65911083539234db559f2b))))
(br 103
(br 81
(k 5 8 0xef35c1fabb99a1ec3177230d55e93e2b58e27c9ab1e1f1309d7785ea0c9b29e1f0b)
(br 97
(k 6 11 0x4ae66c71479085ebdd3313a45a8e95c850f97a229911643d4e1170d3dd0f21abb4d91efd1ee778870ce4d4f28310e26b434bd069d23d8ead)
(k 7 12 0x21e731eead3544e9aa1aaaf4f8993557a13248a3c23d22bd7ba1f131ee2bc57847a44fd7ba6d7a051e7f2341bf47e89b7ba3c24648d4f3f41b55162443dd1e8307947ab58efb023deefb2573345887a66ad1117b8d58789595a47c4457b5667134f8833141f6261e441a7497245f6ad63aac3bcbd37a4627e221f70d265fa1f6fd4841330f4857ad76a887d0c7ea66ef106999333ec7b9f683a1b1d5abb)))
(br 75
(br 97
(k 7 11 0x1210e31b3f42572546e4220c90a1b2b7ea2c4c9463ec8f236837eaf42368f8788dbeca31c57623c4461e8d9c42231b2ebf506c72363f51b9588344c9083ca0dfb2b4589954b147e91f3f48f45892c3ca33f57a1d47128d529b2360f2fd46ca31f68da657a0ff7d84d1d6369928d52a7)
(br 93
(k 7 13 0x2648d9fa518ff4cc7c8d8a33f61a5e841a147fa8d8efb1fe4cdfa2663646d46ef2667e8fd11bb18fba19de1a14f445353fd469986341bed8e24d0b21b1b4cddead090c8d1648c49636a3112d55e8b73b4a377a6c1071b0fb4193344b557a46dded7)
(br 85
(k 6 11 0xa346c5eccc3edfa21a95a92774c91e1528f89b1415efba18f72a6269b1f64cd13458a34cc99cacd718a9a9118bc4d3e47c8bc4c28e3e46d157fbed8ead08f2b5163557aa7)
(k 7 10 0xa721ed731c62adc3bc77abdaa106ef5b83aa2c5790f46ddeb789a6c22f3b63844cef56b1e16048ab64a76b1c4f8a73b49977812cea444c6a754b5e36a3242548479d45b9faa92f424e1a444fd5497b2b578a31323b476c6d11518a31471b4cdaaa90838d9326aaf5ae24446cfda384893b18d12b762a0c8da5a8aa66174ff2a2574cd46575352770d41ab58efb))))
(br 68
(br 101
(br 99
(k 6 12 0x1464f89f49c5c2429311589a1687a7e82354bd99899a7c4f97687a4e2e6f049cac51cedfa4edfe46cf72aa56c5456837a7c37ab69ac589a2c4194648898a2b0b4fbb44895afb)
(br 84
(k 6 8 0x87a3cff26220cd77da671b117939ee878c38dd349990f46a5229d17a6bf451e7e45cfb938fb8d8a78788f0eaa70ea9f24c879be66d5)
(br 94
(k 6 12 0x13f4cd273dc7bca444d2345a668790f455ee8f0f743efeff0a727c8f458f299a1e1cc98a2e421168f48c6c27d33459338d89f29e1ed508b418d51ab334f87dccd4efd)
(k 7 11 0x379fb2935454dee99a3c2451e48d3f8d841976997fc842da1e7e8ed2647f9fa8b2c83b64e99a1e8f246769fa87b562e22d33244a343e6a48c247274cd168f26291c6c4c8c57ebfe429f1aa46c2cb566213248d17271fb331da99c6d0f4792149d3343c76c6daeef))))
(br 93
(k 7 10 0xff21aad1254f8ff77a1ab72420de9b5e8b724cfb0b74595f23869fefd1860994dc85161329b4f851e46995e88aa9b252653377c6c7e9353fd4626b3326a832662dd069128d5ac71166387ea7c7eaf5362f5aed5)
(br 97
(k 6 9 0x63adc31d6f47092abe4223e6663cac459526392131e8e15e98c8442b1e571b21a5e9524cd4728d8e2f453a9aa98dc3c22b1b5190f7790d3dd1b4588da2c8da2a8f26a7fa8d8ead)
(k 7 11 0x10f434a931c2bc48a7c8b5b9aa494991222bdde3bd2145ade269b047a6e362a4869ee3f5218da2d6e3f4b71fe86a361fa9b5e8fd54cac5eb5d5e2444d48f89ab4355422dd5a8363bec7d8869de54a0e3642e1e3bd3622c9f5787791b4ee270f1f69a9fead638768ca6abbc76a7c13f32b554e76aa454bedaea3))))
(br 138
(br 47
(br 101
(br 84
(k 5 9 0x3f4919fe990fb4cce2235fa11a3148a8327d0f4cd643f69e99ca43148fa791b315874d)
(k 7 12 0x27f4130cfb11e3ed3a176997f8949747fab61a8b2263390d5d87fc844fd2791a370d45a7c7fa363fe42132ff266619da9d2c91b9889d27c4ea4dae43d1b4cd1e30e1aef1250832ca6247bb44e922fba989115a8b23e262ae66c724695a5e9988b1fe990f2458b0cfd2f5053a834cca213238cad2313a3ccceb220ccebd))
(k 7 11 0x9f2f45eaac9598e4ae1ec30af5e98efb21a3ecab5498f1b0ff7d8ab2ed3e2ec479f6c35e887b0c3fd42bb778ab2668790f95b0e5e3bc2dc349593e48aa6369921a1f40ab234ca6d7629c8d91f1f15e99bbc578bd3394e19d3624d1f2b6182be830d31c8f7dbf455845b0cbb779132ecc3638bb25e8db0e1aad236236bb7784c9229b2ed3e2ecc3638fb30d52b7))
(br 33
(br 101
(br 119
(k 5 8 0x46c5188695265275070b21a22e4e3b63620d0d2c68f35d47230a99497b33)
(br 99
(k 5 8 0x141494ed1da85a369310ba0a9e7693b11a41cfdf6a318a7dc4c525212a6765597b33)
(k 7 11 0xa70ea993ecc313a4785da65fe047c8d065d0a32eab4919d61a8b0fe7e95987a3613320e4a9d13a99908858bb28e474186a7c27efb4cce27e88327d32584fd256c34ce523dd3fa6aa42448d3b8a327d061d51e27c264ed3b8993fa6c3fcee3b4fe2753e831479391b9da46998fb8692330ced95a3cb229c37a0c4c8d776a667f1768b1f68da2691a6648ced95a3ce2bd)))
(k 7 13 0x1232267db1ca91f62b455a3d214f8c32ecb709d8997685a8c8f7790f1f68f292ad638c329c39a6c5da1ea318635df68f5ec942f4ef15ac78990f21e4fd2143d332b21aad61cbc2ad4e9298611ea9998a723cad1deb74883b506d714ebd1766bbbc619f70d5187d9868f1592e8c33ee9aad63c6c24a8f29d562b448d5e87a6cef5d92b256a715a21e8f9588f99bbd862a44ad1ebd2764fe830d15a41b1df6fd))
(br 101
(k 7 14 0x4c964244769869d2cbbc27476a44b2c707da669322ce24e93220d1a1fb4f1fb33948c535e9aa91224f9164c94e4d8a70bb4c9fc3fd768b3889f1fe572562649b9f9cc3fa56ab12246b1c7d8769c44fa66aa9d41af41fcaa1524fbfcce1f676a3491638c71f6ff4587da0c459ae1fdf6714ec8426448e768bac863cec4c9273f7d8752b4f746d0f6190f1ee63c2cfb1635dc8e830d)
(k 7 11 0xc309f579569b0af5ea9c559214cd2b43d872f0a75ea1a26ca75489b29d231b033a0c45bbd8606763a34bd0ceef5d8c36292509f91a82bb15657bec19e1a77b0d36fd1162edde638c308b61cbc559767d8c761c6e1aad1de638bb3ee423ec4e916c38688da9d52b7))))
(br 145
(br 40
(k 7 11 0x354b716efb21a5eaec3fc94c35162f4ef434fecb176568a71229b2a56ef705b4cc2dc353e29ccb5e8af4cdde1964cd7453d146b997335489b1de7dadc2653656aec4f8a93bccacb48c6c2ba998d9aa2ec8b658b746cd513e15745ac7415761acba380fe9d45b2e672115e116a12b42de527ba369b6190d2424f97aa10d52653e1228fa657a9b5d84fdaa4fe528b46cbb09f6accd96fd)
(k 7 11 0xb71df1b04ca2cbd57bec245ee7785e9f72713e54c6d213f55e9b12947c2f68e4ae52af7e847bf66616e7eaa4bd7b853aa636c328e7e8ef08b97a8f355fa8b999534fcbd26676bbc41894c355a20c794fa2e4e2a49f1da9489f3be66121245330da3a2e36cb1324d91b5690d6585b9329b0ea4cb2d3e3f448536d51fe1c6427eb2d7abb))
(br 101
(k 7 14 0x2ecc70bb22cc77dc9c1d4851e49924c911764895324e568b8687e9332b0eb0d23d522a58ef70994998609930e1a63d1c5498ef7a188baac126a94cb544fb1e170f2223dc48c2d321cc9127c48a2c39926a953863bddf62568b25687aa586484c776c6c22d3e63847bbcc7ae84f8b5b5517059088d1327f22c45d169121e575297e9e57a1568da648d1fb2941422ce23ab5431d226ba566ac455333)
(k 7 11 0x99aa4c7135266a988a7c9aaa30d156639aa0914daddee1ae53aa435d230d3bcc78dc2c2f48dbbd322f5ae2dcd52428697a994d88b10699b1d5abb15e638995d8a92f4bb16e6aa0d361525ea0dae1169135d4efb0bd3bdfa4bc23d16639defd22299c3e563dc7eb1df62ec8b08f56b1c4d90f53aa636c3))))))))
(br 148
(br 117
(br 83
(br 79
(k 6 9 0x46d0710755bf439890c455699091bf53254b549a8892864286a562471146d528f0a94d4fd91816d1ea91454cd2d6a9fe263f43caa526cb04cc3682a788b898851f5265250d0faa9264e6b7)
(k 7 11 0x1112dc2de1b470fd86a0c91a2241ccb3f455c44d59a8839fa89908b732ca3946fd3551186a444588b0e73f6591b4fd8620f3f4188dd4c8b4fc8d88f4586f8b81ce0f479fb2d22236830739f91e30cfecb048cfc8f398feb79582a28f2d43ccc62e0e6b5196792be659fc448fa7f1b6baa428f4d3f596227476a89fa56fd23645b5506236d532daebd))
(br 101
(br 79
(k 7 10 0x11509b132b73f6470d24eaf87d13a99a384cd1d5f3fc4c8a87d4ac3289faa4f3238884d4fd3ecfe0e2924ca3c2a96e6b26a2a8935b86f549f6274f11144cd741cfe35441c1c49c4c988b21e51e3e87d23ccb11549432234f41c1e51e504fb2b7eccc4d9fa26ca93f6462266329e9fa672314f4adfa939a87995f9992635d365a449d7cfa791361f48f549962317)
(br 84
(k 7 11 0x7d45adc6b97c28c8b22e9b48890a1a8b28f3f419176b9bc4152622286a46833cc8aa1a88cad867f21a41449dae7995124e57111e71311348906f7a7882a27553ccd71116acae6648c911268895140bcc2376f88b5e2e8f)
(k 7 13 0xb5256c31113f485478a8a3de61744dc45af17111978de1ef2b102f34784bc7f2cd545b899c44fd354fe7d122c506f489337990541a3e420fe3cede8f18a1beb62c3413fcfe1a8b1320de830f241e7e7f5d84693f7e9bc7f51886a264fe47410df174daf4459332229a96e8b4793529eb73e899a0c37886cdd333f9f47e89e891171f4b5959170f27d21a1e692b579a3d26c7)))
(br 107
(br 79
(k 7 10 0x1171464dc4428cfad50631bd36990891f5aa45cb54796e1f4734c97c8b93224cde26649aa4f21641cd52795a935223270e64453251aa4b73e9124351516e2e8791cd32b51e64c9aa48cb588c5d3749099aa51e5194113588ccdaa2233f223214353283)
(k 6 10 0x504b5093dd56d2e936174234b555937114785d44547170a33e906998445372b1473f5a81f62240a3c47a6c5a91147a8e2ea917622f1b4d83e906bb0faab26daabd))
(br 77
(k 7 9 0x991f56e2dc55a661a9f2a447d075daf41e70d22686add1621a9921a95bf448e1ad510d95886a6626b74f8958cf9bbf491b557b411073f91e44d3e05d88a7c3f9112ea05e61fa48cbd6a92b44e229101e693116a889c45329f678fd41c83a7d7717)
(br 98
(k 7 12 0x5445ad651f1779aac7e81fe1a8f79b0cb705f23c47d4f47c35e641c41c993f656205e68f61841bf4f36786b23d6e8b0f347986a905ac4d1e28295a0dfa5b88b24c4351345a0c8ba1a1495aa2e9389a3de6c7)
(k 7 11 0xf3177071fa435e68f0c3a1a36798205fac30fd61b1c2ae2e8693363bcca19fa9f4789f17a7eb0cbb8397c45d5663847b1cab4fc4c41d7a0f34458e8d11b4458efd959110f34451341e667f0c345889a5661a9f1163a3422d5653d8e61bf642216f30bb31e6e95bf40c645b3c429329f8584590a3eb1dfb4f30e1a83))))))
(br 101
(br 68
(br 144
(k 6 9 0x4f9e68b28e27231173391345a5e0aa8b4cc545d8d7518bb4cd160fe62a7d0a2ed1b11b5b98a8b4cc1c1e8a22ed1a48d334ac99c1cfefd)
(br 84
(k 6 9 0xa7236c31e66b8d737ccc959e66bc5c46e0e28e5bcbe2653d338587bcac49bcc1bd238d946d78bd34a791329c6f999238bb548d845d6e9e56c4acf3469fe6618e8d9fe3fcad6a3ce2efd)
(k 7 12 0x9fa4e8dbbc8a96a92b1c39a4717047c8c6f4d98a46c3152791c5d3e1ff1522e99c6dde1258abfc5b8ff2de2b1363d244ccc59f8de4788bbf428e2e99c6dde3f49287ec8c9328e2e99c6d3e3fd3344d0b45d8f352168b899a2cc70d78b986a32d6367b9172348bad5fa810bb31dde1fc792d4992268b93863a7c8d0e6459225aa6e3629c8d1fc979133fa6dee26c8d14f5b26685933839fdfabd)))
(br 131
(br 141
(k 6 10 0x4d9462dd7d458d75e8b726622c6761d1cd754cfc2357a28c19e56c335d52ff22e9992354d213f47e98b334587ec94ce26a8bc2cfd0d799aa5469f1234d9234cd1613f335d81dc671bd3699d5546ef)
(k 7 10 0x2dd871524a1fb4761cac2dd6a909253fbcc3789d779134edfe26b23908a921afd06545d3e56c2e7ea31de8b92358dfa3cc22c9fa7c8e42bb037d8d7a4c437d54d7548fd2a53e10e3ba75de17c51bbc3f4fa9f5d85f1bc988b23eaa4c506f9f8814fbf42e8de40bbd161169aaa44e886bd17b2f06b9e7214f8fd5e94707337cc48154cfc9dbbcff33))
(br 138
(br 47
(k 7 12 0xfe5d98e491de9918e23445d3cc377a2e5918a22cbb4f8c51244ce5a5a8ab469658e48ddf492224c889d3c3eccec21274598e3bd774f45c4ecccb3211130fd45c8d2fa089348e2f0d11e4191a4cc6745cb22650b3bcfabd1112566ba4c4fd17238b824e4e8b31c41bde9e1166f2aa9593e6b94d233be66a9)
(br 33
(br 119
(k 5 9 0xf31172309328cfa48d174f0b2246835ea932512749893a2ca391c5c7995a51b0c619af33)
(br 84
(k 6 9 0x3147f93f5181e51e8b9392b7b98f4f037a9a654992b13e47bce221bc9f23e47170ca27cd73783f93f2b3cc3fb5e221bc9f2926ba3c9f9fe4733)
(k 7 11 0x2163f5fe5d8fd7bd0449c5c8894e3791e1333f8b5479664249d6f1fa79cfcff24e62cbe1a8b2368b83e8ca691642ed36939e6923f5178687d1fa8b8fd999644cec29990a7c2448d3b9334186f3151e2b4c521a859fa629f4d24b4b5234c51fa62a4a8328e88cccb2c711e4191a0fe9b26691a3c92a66832c9134ccff0f32342cfabd)))
(k 6 9 0xc718e491de9913e2ec8b7798e5924689a6619c9d2467fa2cb3211ee1fb23246bb0eef731e824fc7998e7ea4c3bd17238bc3418a4c9dc7b98e83a7898a4d238b83bd267729e66a9)))
(k 7 11 0x63cfcef267110c79fc2c53d338591122e2f2718e2573331e162b52b8b8a0cfd4307f9fa5f2b86bdc6384aebea99992527e77cce1627cef2564f92b99aa5fa5545aabf118bc6c5e95277a664353321a45e66fd0adc5e2227e2627e1b27458266167eaf4a0899909fa99a7d761fa92a7cef15a6b93f178d88bc6c99a3645c90a65335da7c4c4fea90b28d9fe8989fbf52786a2ca323))))
(br 121
(br 119
(br 141
(k 5 9 0x813f44fd265b86b942974548940a4725026d2e44abd0218aaf49a4717)
(br 138
(k 7 11 0xc72bc4cd5f0b0819996e578859f58e930d71ae9650449902a185a8c4794611eaf296a34096ec312e5051749c929873f518fd265174955e9b0ae136509750252d1e2b48f08f99d647e95a81618869f44dc8c4d974266a12ea059e24c8125e4ccd25d1260d2a12eb1486ab228502ad6390b4ac95d5c95a173f18b4b5ba2c9fa6622c7fa392628e5922f0d5691749d36bb)
(k 6 8 0x2468b26d5e67c4c6793f48cc386849a6497102cf828c32568b26c4cd42bb83c845d8bb4ba4622f5155c91d2c26c45c8e8261cfe1afd)))
(br 84
(k 6 7 0x10711747abc4551ec7132c312e25c49e26af8b84bc7c7f61a6c4ccb58a90b41c4bc449a49c9fccd06d7)
(br 99
(k 7 11 0x454fd4cc4551b4ce564564a4ce6e8f2568aa364464e0ba3e83ed1e1a88cad1b7ea0c8d8cf9387f49c40abe2b132165b9fa2050d4cc8ad251e2371107940bf422dfb0d41885c54a4a2f2711b41ade26ad086b3d15478159a7c56568b418a7856d3d165ac5626c5)
(br 134
(k 7 11 0x54491d04d716ab719e48d075d92341d5e50d5105d4cdb67e9b1176b89b2de0e42cb70af6296f0735c9fa6cbe0b751d3cc3418a3132af89c544d8c322c8faec4dabcbe33ca308b4daee6e1465793719f4f4588b61cfd06fd)
(br 144
(k 7 13 0x226af022692bb2be2e2ed1b17667c8d112dd329f19e45c974542224ccfd86579770722240b3cb20cf2e96e9923e9bbf5128b1565da3e4ccaf95899a22cf11627d77079b89746caf25633e6e83a2d0618657a2c1fd5e9f89a841572715e9b2568dadd3ed7)
(k 7 11 0x9289b5acfc284ad4098b3326626d5efd18a5b8817ec6c8993e226af27e4609b5793f230af2ad8a4d84558a4dad44d9e53f11a48971371541c3f48393652d4f47c5622c314244c89b151e48d074545b6225d28cfd4dabc17e4e4942bd565f8ab5d0317))))))
(br 93
(br 107
(k 5 8 0x24e1f48926c838d90724727106449371b6aaf4569465b856ccc8aa8e36ef)
(br 77
(k 7 11 0xfd26230d179fd0ccf187071faa988dc458623efd41e4641c41e3e67bf61a2568fbf4d546c91c1e428b1122d5255b9431fb23256a4a1a284289f642734c8fd4851b1fa19e44d262e92c8daa9f0af92a2e619421d45d4488fa5c8fc8c91c1c3f62e92b3d4641d1b1bc112737ea0e41e37234c92545c32a4aa0c8daabd20e20f2b7e89a96e8324ca305d1bd4649c5e36ef)
(br 86
(k 6 9 0x41c418837e8b73f60e2571150d07282fd3bc34929359998649418e866197e3e52495a3e47e37350fd95c3506c707d1650d8a89da870713383cd50d7e9150ef0722a20ca3839742ca2636ef)
(k 7 11 0x3f492c6c8d85e84997e56677e9467710d31e222f4c78d9230fa3bc341fe6795a36c7091a565d33af5fa8326a20d7a2227f8be4354641c2e2a1fc5e91683908868c34ce6a919217fa2c99a4a9f0fe3b9062f92517c8333af5fb070998d88da0c4ccccc38390d45d4341c4cc6ca9841924c7a192641d86677e890ccc2152e44c6d46ef))))
(br 97
(br 86
(k 6 9 0x629fb230f246e0e44cd445a3626dee448f767a047e9433f5ef0d09b5193f52d33458a310d8a93f4ce0e8b7ebbc8d91b4499e11eb70a396e8b898b795bbe2ac7)
(br 149
(k 7 10 0x629deff0a797adc458af16e8b4cc1c6284ba6cb22da8b31d43110ef998ef31e4a18a8b31e2225e9318a54c453231462a5caf31d6f150538674daf4539065baa49226ca129c2dd3307908b708f62936675a98f1b0973b8548b297418af7791119cb70b533c6c2dcea408f22dcb2974d8af08d54a5d4e1f486a142bc9724717479648aa468390725d061268b0aa812f4c72f8c77799d42fd)
(k 7 11 0xf789adc44d362a54f1b08b998a92f6370721a7795b3bd362f45ba36a953bf448e2215eab8391341cef18e77a3c89ade2a41c116a183ccc579073bd17237e8fd0fd86a6dee08fcfd32a911e4caf47eb1e361eeb708b3be6707045c1e4263c6eaa83)))
(br 85
(br 137
(k 7 10 0x1172d42a51e4cb144597aa713545d3e6391786ab49592b5aa4a4850d152933fd325187fb1d0d56c549588b28e424ac5098b21998c52f4a90af4d95262a7e370722215b1740831643331aa4851788c9c4d91ef74f841b54a33148b9353eab58ecf)
(br 141
(k 7 10 0xc716a638d729e2e1af332d5531118e2a656fd11e9592b45d5a256b545d3649495ad5ae2f54e971176b8c52a4ad1254d98a20d528f05f2f542fd95c5414e62c851616a9b22e5ab5c4ba9d7a35c2fc5c7fad55229c4d94e910ad17aa19294efd0c529ce6b50be7f8e62b52e57ccc56a8d3f07)
(k 6 10 0xd524e99bf47e8a325677569366b94e971278886bc444d95af713353bf66a1eead15afd40b3c888284cf2b7e91731d0d56947150ad5192b20dfa4d4a92f66707)))
(br 81
(k 7 10 0x4ec2de2a8b121a0a6c8693377c2c549de2a54f1b1de17a77c4d9e2a48b21a54c2c41d531b53a449f04dc2e2e1070b4f9271030b778631172aa5ccf45444cc64cddf1b226455df0b63ab48389a98cb74f93f3fca4ad5171fea754892c5499c8dded7)
(k 7 12 0x6aa0ca718ac710286845c34ef5691b21a54bdd4eb716e2de4ed72e22d4549f6566a8731267ba2b2b4c88697a73122d512e45deead6792722e20d2377c6dae3dd350fda089f5ac348dbbd6e3bd2713e25ddf1b0912d53ef7282242d541883c94b516e6abdc2d60f2124b15958b511539a6449e8292a0ed54fabc5695e3548893e56c5e4e22ead17a29b542b5118b8a89fd45928a2a7d328f7bb3e269b))))))))
(br 136
(br 84
(br 107
(br 117
(k 7 10 0x26cd52ac90a2a1e6cb0fa38aae668f1064796a469214ad17328ab23c99a566512b4cd1eb538d440e23e9cd6a29d1a13e49b2c9b2bea714e8332cfc2ba664fd0620c51a9c4cd1e53b2d1a0b72668f28e927d28a23e9a715ac6c3b5174d841cc455d242ae927d4c8869aa9b2ace225e99a7a98c5c53cac1ccab24e2e24e87a4e561cc932ae67494788b88399a7c1fcca93133959338ba3d9679)
(k 7 10 0x7f0fb9fa5626cab236a332e2e6508f2ac9b8d91b1947d51ad479a56518af908af28c57aac51b2e6687c1c4c8af7d90f1327dabc264b598c6d5649c98a7e33c6c4c8739983ca373347873539270f6597c49e160e2b57984cea23ce7e2ad5f217d89b1325a8a4a3e66ab13f7d8715abcca49061c53f53a8e3697))
(br 101
(br 117
(k 7 11 0x13197bdc6389947ccc8da461d499416669f1161fd364fd4e26c9fa9d224fc9f9167f31d061327914e9999432c153f4718e4fd4e0c32ca74c7434fe22f1512620cd23fccd1e41424e2e999e4539338b9953f2b03fa751b3e9473de8645cd546e6245c5aa2f3d3dd1f0f041ccd3e4ccfe22f31256a7ccd1ef3)
(br 47
(k 7 12 0x41c2ad1a5913f9193f99d2431d1a27f333dd6b311054598e9f2667d93383899c9e621d493a369991d1c3547f9983fcc64e23c5aa67318d9172d58f2b0c79588f274ab31e664ce0e13a8da6462c5e462acc719c5851e1325ad8d3330d5620d8e791aaf713e5391a5ac6e630f)
(k 6 9 0x9f2467dc84998fb9fa434726e27e3645cb563cac4fcfe4793f4cc47d3d8ef30911fcb528e7e25679cfe4229ca39bc9f28e959e67f9986199e1f07)))
(br 83
(k 6 8 0x7ba37130be3150d4ad2f0b28e07141abe56fb12b12b4bc6e1ec327e4f89f8654f8eab7a39354c61e1061cd6f1b4343ab5656eb)
(k 7 13 0x1325ac6d0f09f51e362d656799f71541c899e6524f77d9da256799c56a9707fa39e68790f3cd1e2653e43cf38bbac8ba5621e45cfb9597c87a5cf251cf7828f31e6fb32abc4c846e7e6725c7f9589fa5c7f7983897c196868f91b95a5e1ec31367d8fb41de6106f36384792b3cd6b1513244d1e970af9092b3ce6687c1d5612b4b9c425e5687a6483bcd86c5))))
(br 76
(br 79
(br 144
(k 6 8 0xcf3acff19e75aac628cb3adae136eb55d2479a664b8cb29ca3a6dd7052d435ccf7987323dd65d88399e7595556a1)
(k 7 12 0x1964cd31515d68f2749ea631b26693aac6594d54d56509645090f13aeb2acff12e4c5d71baecac1ee8f2ac8ac6d3632c1e5968f16a44c9b32cd73caae4e22c45b2cab6288793375a3c3ad969d3fc8a8d775c6c62a368a897454cf93aae574923e8593f95a467b842c55bf4f25acc45098a6ba5e360cf4d99623d6b49939491fb414ac1e693272364fd1b3de862ae4e20ca7858792aca77ecc5d70d))
(k 7 11 0x19c7f15665c9cf741c3dd1b49d2155848656c561a5c6190b44deecf113479967e88f46d3649c8d1faa12c8f746c48b144d99633cab32d1f27a490b091628af858c54bc6c5ba16eb13647906658eb2d693272624b9d626d9efd868bb454b6c1c47baccf0590b2eb5b847bae4ecb093658c344ccba38c332c83aac61956cf95b14679692db592c875bf4ab33d060feaf2accf7987f957275da86428b))
(br 164
(br 60
(br 99
(k 6 9 0x3dc89a5c5d88f61b3c95847a2e26eb26a3de86938459263b53e47c9c499c42a6a1c9dda24cf3999fdd6cb)
(br 79
(k 7 10 0x5591f2779893906d523dd6d707d29cd7759130a78d9d6631063ae26539fd56ad1153f8d71765f938355da6b8d50d7999da8f2ac9c868d51a9fdd6cb236798ed91a0e236cb0bb2fbce2a48c23e4f133cd9e237310d78bc8c898ed659af270d78d8ed6acadd69b)
(k 7 10 0x1fd56ad08f2f9d6cb1e63cd5e3cccb9385f25e362b5ee18667ab4f332e1e1ee8f15acf09ad732dd69b19e488d55d9e6538f36588f1865f25c5398629d5647bad5a8b0c64d8711229b4b84db2c7da2697226cf7b867aacbb35c5a916cb9389b12351d274fd9667a2dd70d)))
(br 44
(br 70
(k 6 9 0x4b94643cf3579ee9b35c879ee51b2c2fa5e3cd5e3ccab6283f90c5f65a2c3ede64ccf31064cced5597d96c7)
(k 7 10 0x13549ccb15e67a6c9396e33d3662c843dd1e4e8cb11eeb22695a6675aacfa9f18a17c4ebad96c70c34b89f4d9966504db2dee32c9b13365c3e0e116ab2ecd725655986c511b8688bbedee9b4b83cd169b31463c3c7dbdd9e25e99c1c99c4d2b12b46d3ed71334bd2b4592b4cd3ecb22e2a7174f92f32ccf45a6dd705))
(k 7 10 0x15a6ba5c7bb3c2acad0eb33d46d71d6cb8ba043dceb9a96e0b790c1c9aa4e5f122959e6eb6591533d8a8b14620cb7759562dd4e46c568aa9fa36eb6b8274ab87c1d1510d276828287f32bad9622c79997151e6cf62a7c46d46559435d883759863ec499064ac45bcd1e56bad963cccb3ec22de67db3d8ac7)))
(br 60
(br 172
(br 134
(k 6 9 0x15e9b42d31216515361c58e9712e67bdc14f1b48c91b2d3e1f6cf568cf15e2bd9e9b32de6fd14e14514f3f67a0e4642c53bf66209f50e7e9b1363fd4656eb)
(k 7 11 0x13355d4d1b2162ad970f136eb15a26c55ab461a5679a3ccb2c8bb46cf332c2ad5a3ad1e35c75a6cfd79996594f8f335c3acfd55986ad13e879ae05f8a9d65d798eb41d5a9b0f72f89b75b2d031712e3dd9e1c4837595f2164b99e75ccc835682aa7c99a5e95bad96c7))
(k 7 11 0x559aa2ad5a4d89b227273f51e659649587ba66ab11ec356977350ad35c55a3c91a262ade69b1d699b2c5d8eb6b88b5583fccceb65cacb242c49e26ab2ec83b2c20d56354ab4d8ab478ab23d4e22ed565bae6a9f11e9a8fb2ec95bcd2e262f71e7271767da2661cd59e75895a26570ab939d7331335d82ac837bb3df611ecf6191f20c47c4dd7355688f2452b4cc831073525645d2b9abad96c7))
(k 7 12 0x46c65c3ceb03f8c545a84b22ac4acf3a8a8441ccf558ad61b1487a3675b5c839d6cb40c5c759f617cc5266ad8f81ace2a1316563de6e2b497a3e8da84508cf62cad0625e23e56eb65b1c67a461426b94e978d9ee08b41c8c2dc7fa8cadd70d075add022dd3e5399630cab2ec4b9465db3c838bb679dc20d9e75b1c23ca37d88329dd6798c719e63becab2eceba19fd4321)))))
(br 84
(br 101
(br 138
(k 7 12 0x224919fe5a9c41fc834e824c8b2a93a5119447916b53887748c6f0aa4e9c41ce7e4e9f5327ed9443e7697a661e72f24679cfd33b088d1fe39cfc23cff2ca2c3f8ee479063e91a9d4c899a2c46cfdfb59)
(br 117
(k 7 11 0x20a710a7af89f35d0f5e8bd9188dc3e760816aa7cd78bcf4106d53f4714587f20c6f04ea0eaa5106f27cfa41c148d4c8879fd8620f514fc8b27e87c6d4f4704fcd62629c9f8385552f489bcaaa568f0d29f35e361aa83032b551ef30656aa7e0b33)
(k 7 12 0x10f2664d5598dbf446e1e2d60a7e887849c6e2f3d20a4b46787d1c0aad582cccbf310146c27ea7d165184c87f28d861e12653c3c9f14ed78d96535449d170d0677ec6c146c213a7f4c9ab0fa391799c8c3546bc5d230a730e1e6bcd67a186670b530de6730cf1b07fb0e368ba384893e6ba8c538de1bc694fa2c35d7a829e607da3a6a9d559fe6707)))
(br 107
(k 7 11 0x26657beceb106559d71b12675adc45441c1df6195d63ac5aa67078da8c5a9f6f31d61daeb5b899aac9996eeb0ff99a8e361178a87fa8e66fb2668bbac8b8ff7d9353fe66ab8391727624e7e48e66fb799c47987fa5c4d947238d8fb28e9b266ab83828cfc41a7447d47aac6dd6991065395641de61949b20e8307321e838da9dd6d5)
(br 83
(k 7 10 0xb70af95a645b932fb12b6189107157a0df675c1c51845c1ceb5b8c328c3ae8e41d05aaa0c5192341d8645d053b5d70f38861a5c61c1c619f72314782bad331b0eb4595e09f379067d186919d4b5186519d644a3636fd22611e49995d6d5)
(k 7 12 0x33c6c79c5451c678dc1c7d96a76a5c45ced389aa4cbac09945d473b646d58983fc1d2b7d877c5cfb1334779abc8fa8e46d4647c38d1de64fc8fc6dfa237234cb0c75838aac87a5645b0e0e41c75c6c55a1a7fa0e2476541636c34c95527c30e7e10695b0e462ac8f75d95fac5))))
(br 76
(br 69
(br 98
(k 6 8 0x236fb20e8991eeb1f6cf23641d1b339232dc44e83473a84ae1b2f25e82c6d06c31de3f896c3475c15064886f4150d46d3ecb1f63edfa3ae3651e0eab)
(br 101
(k 7 11 0x21a47c54ed0e23fc7faee2a2ec3fd1e0e3fc76c6d1210d4168e5975adc41a5e43515086a0a7f41bad3a145aa1d70547820ca249c55ff2721a28f0521b232f8ff449231224fbfe2a4bd2b2473d1234e9ab330be618b1bccc3869fe6ad1e0eef)
(br 77
(k 7 11 0x7e9ab2328e751aa8da7c21a6ac8cfe1d68ef312f1def39f91e51d1f8db0c44e8e8a91547c2ca5f47838b8a5e76cdd0d1db1b448ed26e89a1b4775adc799fa48e0e48c4563e91bcc91c1e1a48d4720f453b6366aaec979e62c67d9e64bc8f91cddfa3cc47c8e0e41daa1872b3ac97bec284baf30a250c8e1acf)
(k 6 8 0x15661a0c9f0d5578eb4555667bcc7d9e68da0ebb11f4dde619cf31fe83618830ba9f5591f246fb2467fc1d76fd1e64359e3cd2f43433906ff61861a0eff46d76ef))))
(br 79
(k 7 12 0xd72dc106b78da8c398d5938733555e0e6cf07367abde623ef38da6c0fecf4d839add4e46ced1e68dc34a3c1daeeb073839de2a69199c612467f0f39ba4a48942144fa730fad54daec538af3ac57c9c7f5088a9d667974ed4d91b62aac518d52acfe10651bfca1a4ed59f9231fc7f9aabb28c6abae5a1bca3c36360fe510ff074543f8b641bad3acb)
(br 94
(k 7 10 0xa31464b88f3389741b0c839439fa36bb1d68da9c29dd62366a93a7149d76d720e7593f7f93f0875d8ff2310e3fbae8627441a8cbb93b2c3f87f6b8eb23ebb0fd91b0cce2eca31fc6199c5d8a3c3d96679cc17648bacde91b567e246d70fba98eda18d591aec4799e2eccf9188a9125718e8ef357875ab31f0ce83a4675d1c0e6d775bb6369b)
(k 7 11 0x8a99eab30c4b883b2e1f2d12741d969d25626de63ccd733df62b2a09e7150f33fd1d973f1078f8c332d07a3c6c6a8d521a6aabd3621ad70fe3554643491a8ed557a6de6146670fe519ff3f274af618354ff2c9074e9fc3fe7e4ea8d963cc1fde73f2bc28cc332e7e57bfc9d5d8974bcff1ae8ba5f3141c799966b8d799c8c91bb636ef))))
(br 68
(br 126
(k 7 11 0x65b1c25f417d9e70d196ff049cfe2ea3a5e22ecb29e6b1b15e2eccf2bd163ac759e68b2bd1e17a45b2dfe0a39db2cfb3cd1763da47599610767a2d1b31df632e8e08f53bac7f98e46cc728b2d3e1f70d46c7fa36cb5d88b46c1f70d4dd1b45a0c8dabc639338bb2de759)
(br 146
(k 7 12 0x5798eef9591b87b0c3be36a30c751aeca8ad2498efb58bb22d1b31e8e2bcc746cefacbcc17b2b619f62f48b27e36a715e4f9161fc8b28c8aa0e7d9e6af408fb27ef39b9051767994ced8da6c8b88b8aa7e28e0e415152627dc1e6e22c7dcfdfe1134acf3a8c5424cf387cfd8e22d494c45d899c153ea3c1e36cb)
(br 66
(k 6 9 0xc328c83aec619e65d9963b636ef20e658ea32d0716f1b4197679a2c2ee0e798ef2dcc58d887a0a8f20b1b20aff65a7c3be36175e646d8a43c62c5d96c7)
(br 56
(k 7 11 0x20a7fa1e8db2c15ebd22d36f321e4ed0f5b90f658a8a6c20e76b731486d0c4adfe86bbe3643c619517d96b0d79d6444d86435d68d8c38399625e83b0ceb14e619db1b0b58d98ecb87845c1ccb5d8519d72f1d61fea32bdf7071fecb1655a8b54089b5e8ef1b6b91b2bc0eb4157a04338b557af412d1e15f4140a2c45b2c2f5f62f4815ab5de789)
(k 7 12 0xfb44c7d9d63ecffaf861a5c9b29cd722e763ae5eb70c735dd651cd73b56e3b477aec539db0f22ed751c6c3ed3628e976197618ccf1766bc5d4645ccf2ed4745c1c13f1345c3fc1e6e2f5fe3ad8e1de63a44999daa38d8ff41c83a7c7faec46e2683d1d16cb)))))
(br 164
(br 52
(k 7 11 0x156f30fe418ee3ad1b237254f9dea309733ce277a3c28df65d907799d6b70ab8394782b546a8c3778a322c45bad6ea708b389176a86722c9d2c22764a438a8b71aa13b3382bbe0e505611464e9167120e4cd17aa886a4ca3244ca82b55d6cb)
(br 106
(k 5 7 0x41c939decf10638a4e5bbac919338391724f333b5d6cb22e20a8ba39da22c91c5d9e9b)
(br 101
(k 6 10 0x45d1b253cc1fc99a8c8b46947828f32ac4fc5c26cca558ab46d6499c1487070b51568d8a863aae8e18eab9984dad479a2e262c755a36ca44d1776822e8e99c1e0a5f2ca27dda1464e9c60aeb)
(k 7 14 0x24675c6c76a0a9190575adc5da1ea3891aece3070eb33eca82bcc2eccf5192314782bad6e28f058388393e77ad482b0c8a88b67bede7610a33ce2a2dcf34ba0e6782dcbe2dd2e838a3679e68d14733d1e5196e79ad6ca17c89a5cb77685b9e69741c79b3e0b250fb26e46679d63acfbb0b1427e5a26c9f156912367989733d46815a8a3a6c8d9d68f17675adca33ce0ad7))))
(br 80
(k 7 11 0x14f073cd2535492a366a9e628cbb0cf5da2e0e1070f19e33d070d1465dc1e86710834954608b2d61a7d9c525799aa1d699aac45aee0e7f19e116cf7990f28cf304fcbaf345c1d860baf32666194679c1d76ef)
(k 7 10 0x4dd250bb30d3aef1d62ba6628cab30c8b839c43be2a0fe45aac92a8e0e7d0b7328a33e88da7d0a28c9722ce28307f11b20e0ea30fb2ad068b3e8bd1f675a2ce2a710fa3a6621f473b5332889327c41a2c77a669d8a86520c3b53a459c5d6274a38ab99a7c2153e116714e9444f9960ecb))))))))))
(br 84
(br 136
(br 98
(br 76
(br 90
(k 7 10 0x55986699dc0818dab5865f1563cc8d9317bab5860e63da3c269dda73744c2269b11b3dbcd7e558f30c22fd02ad6189b1eda74903f89a8f4889b23c976b88b1ee7f25d5acb06b9231b2367b9a6799ae8f6587fa5697116ad3cd8623c4d3cc4bb5d5671)
(k 7 11 0x4a53113a69c844ba1e2acc3338714e94d27d0f69cac515f643cf7618539070b26c27e6e7b69894d954d65cfc43cf765a36116c3197270e71b08361bdcd391865c9c145871b0c3868cb45e9af713665b4cf623687d3432cd33ad145111b4ada665a452f190f332cd33dd1b4843cc83619a73f3d855c3e0e2429cbed130b2256594187fcad1b87b0c8d8999231b9588329d4990b4c48495ccd0f29b2d2f05))
(br 97
(k 7 12 0x27f1b0add654d8dcac43bcd0f12309cc6d073f2372b3dbb48a8d3418673dcd31570f087a365b5685f29cf69d438cb0ff0ee3f50665cfccf1b053c6d5a95b4c65c3d2620e6712b3b97e7b0ce4193f79b2d166906586992f3f4acf683116f313f45d2b4b9174999cca2b417cce1155a8b10f23687ce4ce975a83dcd327e95abcf683252558872ae72878439599c5f899a0d5e4c61e9abcc43c8a36ab54281)
(br 85
(k 7 12 0x7f3dcd31a72b0cb4b9d44c60a8124211eaf1029795d3c3dc83c8626455e60eb0722a838d28f09aa053e798ea7b99a2c8788f959ae535078989f1029721e9321e0eb334b9ee7d6587529283a62811265122645a85e71712b4cc8da675b3a899a577d8a92107b458f30e32b57cce0efb09310738a2cd235c87a566bb2c7d9ae34cf34ad1f1511e6b86988f9599cd765cc499a1e69c1d02b5046e574d3da0eed)
(br 73
(br 101
(k 7 12 0x8b9c62a3d99494a4629e9a8bc65050c70ce979f916938678788793e978d832ccda67518e4b9f64588ba1f3182a043990f6390f21a4ea3697232878e2c78b90f46c99a1ed35393312f3f097a3c6df651031e9b493493f0c787cc419e628f2b502b5)
(k 6 11 0x22c673ec45bcc1e67fa0c6528829e1646df679944ea0fb41a63051161edf665408a70d78bbcc3a8a24fe0afb38abc8587b22b172d5e6c711e458388eb1b23d4e26c8f29d6a4ac9f9eddad3))
(k 7 11 0x11b2bcf713063cae66103174d840a0ed745857a4f0b2d51717e256c741cccf6f311e08b40ab48f2b69ba267b5a88b274958b645a04798d245834c56568f0f39ba267b9982852b91a3ddad3075698919e68b10248cf345c9c4b94e4ec3cc7a784bc8cf32375b29e2e2743f9163d87b4e8d34787b639a48d91b9f893a3683639d445cf33293182a0666cb)))))
(br 83
(br 97
(k 7 10 0x1334c52b20b1f0973acd27693312e7b9dc579d73f21e7f9d64d55f2b3d895a368d5b91f3ed0d08d7e91b3acfb8ccfc4d87f34c973ae3f2b4ca0c265058f8d394828a4c997f905252991d6518691926a3ae32829a43d90e47d0d419453aad)
(br 91
(br 117
(k 6 9 0x2731b27a94c8c6b8d346e721448d9ec8453e268dcd469929518753989ec6d29989292530b2b71b48e1a09939c6c8cc8daf3f09334d1e2267b24c4c91e4893a7311ed3a5a6b2b)
(k 7 12 0x14486a3f1b21af70e61cc998f9af0f22a22ca9a0deefb04893f6b9ce364ac6ba4d23878ad11b98a450f075244e73f7bb2c1b63652c86c2c7fbec23e12cff9fa44da3dc6e7223f1b87820cdb1b6ba8c47c4891b31257152594b26286a3f0b0ea4193e48d3148c6c27c8f244da4c51f28cace623c8d2564fe367ba44be41e264fc8aa1f2b21f0b27e1a51e3b5221453246c6daed3))
(br 95
(k 6 10 0x1074cd4745922cb1d65087b32a8c4d9d646d463ae8e27e8da8c46c9d4367eeb418a321aeb27e51c6cf74884e92386bad5a991336581f53a83106ad22691b2c329edd69f)
(k 7 10 0x699fe754147f9444ea7c2570f8d9fe27efb4e8f786a644ccf643c8b9f66bcce324347b9a73182b544886d21a6956847bac1b51ed34f86ba8c489611bdaecb13e6ba3d1ab513f4ad0d1ae9911b9fa5646e1a6ba4e1620c4acf64795a9325649847a4d5a24dae997d88d12b3886d4391a3ab5423d5a4ad0b1371b6ba65a6af))))
(br 118
(br 107
(k 6 11 0x34c0e2d312b524aeeb4ca6c2352aa30a34a88f38aac8588da65f623da6af1f628c8b08151cfdd6bf11551a167d895c55a612ba4a3c698d3a49f48c96a7114649a55d6b7)
(k 7 11 0xaf2b38a3c4892a1fce2ab2267da1e50d133ee42af10f95b0c43e564acfb4b8fb8a8a1a7c25e7f27e86256794663ed513e8f75b1c47889a3d3e2ac6aa7c69c3d5e2bc3dcfc9fc3c1d72f09713aeb41cfd0f3dcad86a122685842cf73f758fb0f6c30834c839a7d6e2ac458a19fca43dd06c73dbae8e30d0b27e6393f0f6c73abec31d06286c73abae72bf))
(br 78
(br 101
(br 97
(k 6 8 0x879ec9f9ee75a2c8d856a2e667b88127e8375afc9584ad328397846c8533266f39f85922e99d0e1e972468a9234bd0f4add620c28a1299ca42ca6499bce7e7f)
(k 7 12 0x27c82d0c4558e27c23d8e938b89303dbae869f1aa31d1a8f999841fd3e5b84f9e6b74791786a2c8c8833cce222c7723c51cf74cd163f841d1c99bcdd6bf2c882a2c4f8fe9192e4cdd7432367b9d70d56a644ce6a5b897559020eb4f96e653a93256c99c1c4a5357ba66eb829f47ba2a4d44cd2345afdd66391b3dc8aafc41b1e721d6f74544c8c73d9273356818f4f8accde6fb))
(br 95
(k 7 10 0x133392b49b06713e36106999c828a2c7f56b0cf3139266ad7d8b72367dab58631d3307f99c7de71511542d5e2ac22c9955987392b42ad5e1c4e6f399c1c7d98622d6e15786a0d3211345adc4853f0fa2cd2506994f89910620692999328b08720e7e9ab0d5a4d44fe52992528d93f8fb0c3892a23ea1c853541ccde6eb)
(br 77
(k 6 8 0xf34249f8518abec7991541e1241d157daac84b5445612355f6c723e7b8f312e638fe879ec91a0e8aab502c3)
(k 7 13 0x7b3543ed06f30836ab4c7d85f0c695a0e0eab079c55f64552655823cc27da0dd6c70579ee879ecbe20e99a2a8fbcc95a7e13390a6a631e72b0959d6849465279cfd022569f9444de7e959851a7b41b0c86899a56837987ba2a937d8f313245bac8a9ee75bed6e3ccfb08ca7dd63adf6836384191e2665733699153ac21c75a2e0e5f02573343ceb31d4251408513ac7f4ca0d86ad))))
(br 73
(br 101
(br 138
(k 6 10 0x832b4792d431ca27518e8ba5679a1e43ca28d0f24c8b545d1a8f26684a2ed726e8b8c3194799cc90bfe7efb)
(br 123
(k 7 10 0xe2c723c4a62e7da1a9716a9c863c6471878b5204d5568b5132c345e1a232ad7dcfc45e7e4d41d4e241ce4ad7d91eeb0711f699d1cea1ab3f13f99b1d0631d170a2951a671878750ae513541fe0a1dc9497d6a815684d2b426ad52331)
(k 7 11 0x31d0949c8f12a34d5a1e71786cfc27e3669861cfe1a6b8b547c8c41a9219493c5e1a6ba5c2d51e6bbac4cd093a96a4ac6386f759452a1a646cd32f9845116a8156cc43892b31c9fa650912a2055ab5988b5869096b9f70b)))
(br 107
(k 5 8 0x1d699424fb0830a295799a610f3892b2b8590b0559c62e2547195bcc478918e6f39fbee2aaf)
(br 77
(k 7 9 0x339229903791e8f93532d31159590bae89fcc482d0e12254ad0ad89bdc7991f158b8f722e3ce7e2968d94657157dabc11eeb8b83dc2d1384b1c6998e264ce0fe40bdc9f8818fb4d5a18f1520a4cc7e1ec3)
(k 7 11 0x23c4188f20c47c55e62553785a261aa830f38992b41a3dd6c71f6456568786720a4ae527b41b0c4783ae9e99424256d33acee2051eb51158d9d64bd357bbed6e0d598cac86c4c40895b4cc28f08f7ba2afb5792b25689a84958145d67720e371f1d64c4eb7b8f794c348f92b12b46d073f94a2aff0999dc5f5a88750a0586ad))))
(br 123
(br 58
(k 7 10 0x5ba2c4356e3ed8e8334c28717899f644c89c24107316abed8e9b1322267b5587b26cab7d8ad15615663ccd3e7b29e22df6b72524a441cc4899073986a65d6bf1a61fdaa4b917639332668322a3d89cc35d6995f87dcc4bf55854dd68b262a18533f50f2a6eb3ed3d0923697bed6ecb)
(br 63
(k 7 11 0x991aa4cc4c25e26ab16e1493da7256ccd7eeb09b6397e136c72dc4c956bf48846b1cb7418c72dd5afb06526441a367210687a65361fe869d69905f459368156b0c55986245aa2d50221e94cccfb4684156e55b547da342b53986a646e26ca9a2cc3061cfcc7a1a1a4fd157da0c50d31999154d5f69143ca2cb)
(k 7 10 0x13e8375b1caf106c311631c9aadd062dda6132831fa75a2d86ad05146c7b041a64f645ab58608f3d89945ab44353283292419325251399a7dd6bf10545d022b456a058628ebf2bc56a1ec34ca6c758fb4ce7e11b3363823d6a9917e8d25e98898a0e7eb74885b8b7488eb4ca0c9b26626481355d68b5693126c8ba3e1ecb)))
(br 63
(br 133
(k 7 12 0xbf35c43e563ce4e4fcc798b2c559963ac98c9c2ae628789b57cac255364357e49d973f4c9230f72704cc357eeb45d74578ab4e4f35f9ae0b5949318acfc31d2e4f87d559e5973327e4f45799675988bf27e95abe4632c5f8c73cd962fccb4ccfc204ab5798f2b8abec988cb2fcf61aa9b2dc4dde6bf1026ab2e7e17eab04fcfd31a1a269b13f50d2e50d364fb2d8f09)
(k 7 13 0x22e6b84c6133f27e98c5c4595733838ab8f8b711e6ba2eaf31e56f322eeb12b7987909f3291e8b9987331e12cb12b32e623cc9b102ad8fb0c48cf34acd72b56e618244cabf0ca9b28426ab5020ff569e44d8ce32d3f4895ab54c8cb12a41adc5f9965b994793a8f311e79b1c31cbea389579afc41946d726e6389918ef39fb2d1afb))
(k 7 10 0x6aa0c34e32b731c8f93e47df620e4cd74a1c241578acad56fb57a6c6991643c8b34d060e6950be38b4c8b12a38a6c3f61a8357b5c4ccf68392746e1a2bc8b14f3ee2a3da8e7e3ed8e13e55a0c51a0e8b0f24643d9e67e990f39f98f3375afc5590f34d6e4cd094fa1a4cc265fe6ac3cd395869a7ca31aa97146bf0e64ca12b79f846964a1a63093ed8ecb))))))))
(br 144
(br 106
(k 7 12 0x10544c82a27334251f2263accb839238b92335c83a46cb84869c1c44e2eeb8f820ef32ad5e63a84559d6d7061418614792b3ccd738b2e669d0d734e7e2269b919d6ed11e4d933459233fd060eb89a4699a7c4b9d69987f91b5d9612247d066ba631b2532327e83a4646e52cb21a414ed8f89dc7e6291895c7e0ed321e9191b43e7623c4892b0d35e5276bad6e083c6d2b4190d3ab4d5ea7)
(br 118
(br 91
(k 6 8 0x11f539ae20d6111f53ce58625647e370f21e20e36d769cfc8f8d769a2618f3b7dc54898899f71b5391946c4e8a7698a78dc3daeeb)
(k 7 11 0xaf1ae8494387b4c4e55663bac638eb879ae29cd714e6bc8ceb0a71d71f879ae718d869c7c47d86a72fcd70751c57e3fd1b53bee72a307fbec82bad7e2fd2323291b5c7794e6b8d729c145ae87a6e4626e2ad3105629ae5fbae5e12ec50c569a9c51b5c26ca76989729c8ca6ca36b8d77dc8c0836994f0562bae3699))
(br 148
(br 76
(br 83
(k 6 8 0x9741b0c519234dc6c82a5e8da0ed304bcfcd346d2225daecb13f20ad39c9fa1a66f27e69986b78393f35d1f18a8fafe36eb)
(k 7 10 0x30c3ad135f87fb0d968b1862d5973f17e4dabc11b41b0cab15661a262048dc8d06eb5f87711ef335c7f84140a0c41ceb829f46187f919fe1dc7f5b965969d08f20a26a0d962d53634ceb1d52b16af30cb919d6d74aa4c4ba462acd332e0e1968319669a7cd72445928869996595a93f1a665c1c2f90665bae0ac5))
(br 126
(k 7 11 0x17e235968b1e6af1e71701651b3f65ad495b0c2bcb7799d623596891564ccb5659863ab1415f1726e1ee87097989b0a133cad8630c9b1871f3bd238d88b23f1b75865246b51238d875c6d1e8d65a4c6189fa368d658652848d16e194a15e91a8b14246c6dd6a7)
(br 156
(k 7 11 0x28cd30c545bac41c829f53a628c549b2c5798a116eb5f9131570747857c1de6518eb18b0720e24dd70565ccc41da618ad39b8459fc933162622444a4cc565ad4898b74e89734c44bcca34d98a1de20446945069d0ef41c2bd06779ed3af322677926a3508414fa9d24cc50f34697a40a2596c30c37591e0821d512d30fa41cd74490520bad6e1059fbac3ab4c89a0f1b51848a3596a7)
(k 7 10 0xeb0a735d09918a775c6c22ac33ad7e6b91b3ad4eb70ff6194e0faa7489aecb0c3898b724d2384861c4e2af32662bc75afcab2dccb1962dccba39e6c34e98a46ceb1362de367511b3ad6e910b775a7d4f07))))
(br 130
(k 7 10 0x26e30ddef31e6559f6265d6bf2ae77861bcc9f8389975b2ca3a5632c3ed3b071d665a5620e759beab1b4c883a74ff11e5fa0f1b9ca9c8d8897990f3ce0e0fb34e0e28b078da9d331f08151c7f881559c60e1d69320427e0e99ce5963ac75b2c32cdf070b31b23683bfc8d8ab30cd383c7c7588da67073ad9620eff20e29dd71b69d1d32c5)
(br 94
(br 83
(k 7 11 0x22e722469ca0d0f8da8c1c4fd236b741923236992dcfd6bbec7f94621a7b28c7da56af2564ec3e0e7e87115e38932830e24c8998fc3e36c316e4d60e2470d7e9350835fa1ea3116518e6b717e4f9af3314628e6b1f8dbac9c94748d358d89b2762a44c8ac8c47ccd3e1d75348c3791b9a87f91ccdaecb)
(br 78
(k 7 11 0x7dadc35da7071f641a26f30f30c2834c8d71e69945cfb38b2c8388323de623c41d069bbcd7e0af4191655c1c8f106996b879bec41eb220c7f918719ab5d9733017e6ba2d56619c60e23c8b88b5597e28586717996e1074588375afd331f)
(k 7 12 0xf33f46388f1c5a69b13345de6d71fa1a657bccfd4d8fd16eeb34cf36b86f23c33b1c6986bd1d16ff65913116eb17e6b85f9af171af333890689bcc7e9e63f489bcd7ec30ff9f9163cd233387fa64891f58699b2cff15)))
(k 7 10 0x1e643cf3659ae710cb2860f393f475a0e286723eceb187071aeff388b730dfb1f1390ea879ae4e50f619c60e0e32d65b145f91e41cfb6590730cbf8f88d9f675adc4f6464fc1ccb1fe8388f276b78fce430caf2449f197478dbf54e8d))))))
(br 132
(br 80
(br 118
(k 5 8 0xbd699566d29b0f0ef69ad40e2a6c6e1e6ba8c5190f21f1b5584fcef3dccc9ac3d8707)
(br 94
(k 6 9 0x10f61a74a715669a3c42e7253a8c9c84e913392262269b358583fa262375977ce43fd362af30f729e6a31d1227c8328cab30ca735e52fd)
(br 130
(k 5 7 0x9fca672a3186ad11b0f73518f31858bf2b6ad262c71073f09356bbe52f3)
(k 7 10 0x1e6569fc8918656bdc388711ede6266c356a7483889cd4ef7986b9de93518c7216799fc3bd8e61a4dfa13ac31869356ca40dac334e0e2bc9d24c3bd5e7f106779262371547b1de608179bbca730c3cd26c75186bc2cc310249bcdfa3cc34c7b79c2ca722683913498c32167db1d1231c8f1ed3a53ce4499123deae3ec833ccbf30cf653bf66a8d))))
(br 152
(br 106
(k 7 11 0x32c65984558c77d9a71f15e28d8e698a9a7eaf07540926c74d826e2eaf1064daf5ae31c5192e5bcfc25d7a2046f6389fc3d6e8907b9f98e9310f5e8a9c9d8e4b51916e519f9fd970b1f66987db1d3618ead2768bc3d96f714699a6a4cd0f4990b4a64610f1b66a91b2d7a46cd357851a346d04f9af299a8cb1070b9f9847104f91ad3879456ea7)
(br 94
(k 7 10 0xfd28c5bb5c40b2c13651205e6204a33cc408b74191579afcd70994d52328902cb859fc42de642dfa42cfd23c7d8fb459a6b76b8c71338d98e40ce44098e4b93efd65a24132d77d90f3f4996194648c9f0ee86c3ca9a6691b5d96a7)
(br 130
(k 6 9 0xd313943d4ea30d32530b3ed4eb711e50cfb1eed3408fb1470b63ab431c9b3bcbf85bcc47a1e0d3a9a043aaac26c9f3a83a9c526c78581c526c77b828d0263ab652cb)
(k 7 12 0x48c569ae9311b53849c6e16ef1ee538f729dfa2b4658cb3dbf44bd575689b32dfaf740cd43cca732d865b853b0cb77e8cb30d5a3cccb2dc1867b4d9ae65bf4a22dc28cb741a9cf313f3bd6ed71e642daefd4689f186f3216d716acb1864d4c7aa96a55596ad408b70a3a96ef798ad32d232de167f0ab5f89fb0d2334d3665bdc799ae35ca25aa4c34d23568d3a39ae34d1a27cd728a9d3329))))
(br 64
(br 176
(k 7 13 0x32c7ba168fcfd0748c799366bc546b99623e9b35c7b89728e16cb9fa0e26cd7216cb91b543f94611eaf1dec37e98e0feef48c5b9473f41cf35f893c35232670705196a933dc4f9e67f868f73ecfd961970d083799973f22aef6b865cfd150435e665cb4b59f9ed5b2918e28c61947075f851c6d0b1a651c8daeed)
(br 168
(k 7 11 0x23c7691e4107d8b785a34b56b8b565a246b8d7859ee27485bccf635dda4fe0a71107578fb638fb42dae27e6bc2cf765b5432d0b196f79a8cb9496a82865bdd0b47d0522e3ecf7354a67e1f73547d2983a2aad)
(k 7 15 0x4fc19689a19af1b48c2bd365f893c15961c4ad0cb2bcc7569aa8915b237d846a25236bcd45f8895685198f35659aa4fcc7355f72d0ad7d88bd0c35596fb9f89b23cfb91bdc91896abcc3839075f92346daeed0f6838d7157196a331e5a4fe0a5aab513290715f8b51c5ae28cc72d55b15)))
(br 56
(k 7 10 0xf723647a9c539ae479bc53adc8795a6ba4c5396e42d26ef10b0f691cccaf2de7e47c7ba167b63b5435d4647d0746d86146b720ec37784d97f0b1371b63bb49b91ea1a3e274f747cab18e93ad91f0ad6198e932de7e50c5397e41adc2fd5661c1c69a3c27eb78db5dda1bd351273fa6693216af11f838cb9fadc7d85bab59679b1dab51)
(k 6 9 0x5b91e28c8f32d3e2254323de74d14d13a63cfe0aad1e65b8831f6419ed8e698fb34d4e1e67dcfd076b82b67f0b03db1d265bca596d5)))))
(br 80
(k 7 11 0x2acc314429e72a308926663bdc49bad86ad1f643d150c3538c744c6c9ace5463ac4994ec37ea34999f6538a751861a9dfabd1a65595e5846994f4d5e8c30a75ec6d46ed041bad2610b3ae6620df6c744809375b1cc3331d71708363bed3a2bd4e11399c6c55c3ddad5)
(br 72
(br 118
(k 6 11 0x8f26636d30fb26636d70eb0a79fb4d32c531c42c27e6d225471b10f42d1b9fb4c45636fb0e6479350931cc8f3f8dbad4e4fc8dc549f8a78dbadaeb7)
(br 148
(k 7 11 0x7b9d635e9ab732cad17e5b8c524cf765bf45195a2359628cf734c5191b1b2364fe9a235faeb5ba9c1af1b51824ca74697b616595a2ac5eb2dfb3307bd3596568eb48dfb1705f9f5d669996236bf34c47b2e4634c8d95acb498f734ca70f7a7b2dfe0d356a4c4c48f65bdc32dee69a360fb3f75a9d6e99)
(k 7 12 0x75a36a71d48d8a7236bf3ac2c4794e4d9965f8bf3abdc3ad4e5f997151a6658d332d1e24e3632dfec54d45b8fb658fe2dcd332d1222699aac4ca6c45d3326afb3a912cb7baf469a362fc4d97f1b8588690d9fadc2256f1b538992b420df634d4eb77b8758ff69a658b05)))
(br 152
(br 76
(k 7 11 0x2167b9aa750fd46d4e7bca4c50bf32c8a9d61626c75afc3a90d56b2dee236a31aafb1064fa1aeb1ae4f93356b2cd3538eb34c308eacb629bc252758587da0c5590d46d86bf12995b2dee3acd33dc1d69b1b1a67ba372953adc4195a42cea6291f07557c2daa1d67bab4354ab389d4c5828569ae510ce236c3419ae2667ba36c30fecb27ed3569865293)
(br 106
(k 6 11 0x75a36610c33322e145f71f065c3e2e18eef35c498decb999f70b075a1e891d56e5444fcde34c75a3687c2d6e57986b22f4af21e75887a0da6b72887ec6e52a7)
(k 7 12 0x61a9acb186a6adc938c332dee4ce3624c99b2cc328ab4658eb539459993f3bd2b4ec1064dcacefa2a9a5161bf443d1b859ee0a785adc45cb0cce16cb1962fc9fb2e663accb538cb61bf6528d0a75b8eb256f76585b996f74a4ea34c7bb0cc70c77d97e3ad4eb724e99856ca41d5862b5270d7b8c524d8ecb28c142fd6e65841666cb1c4fe1aefd266619f685b2d1232c43ca38d9c435eb294bf54ebd)))
(br 56
(br 168
(k 7 10 0x3aa8c3dd8649b2c29c7dbdd063ec77b2c75a9ceab70f73790d274c75b88da4f0d47d26ad11529d4630ca71166194eff07f4cdee6f658a329cfb5baf47d9d646ceb858893ac699f66b90b659bc858ad82a4e66d50ef8d85fd0c5598efb9c87da9c89a167d9d6bf5b8fb6a92b14663c54eb478b73adaeed)
(k 7 11 0x2167b9d49d16e659df154d48594d137237b87ba67234e84594e4d996751964e8fe28cfb53a0c539f699b5e2abd0eb7d90f0b7569ae53bae1614e32d273f1967512e919d69d99b548a9d629e3616f1546c9fbad0634cc3186fb3ac3ad8e9b0fb8a9d6bf9c8c31d63ad86a726e1e11b5bc545bbadaeed))
(k 7 11 0xb7235053b431dda51905235965bd3407f31e2b471bd8622a75b2d2634cc33acfb5b91b53414e937d9a6127333ec44b0e373f16e49bae0aad14e6b8ad29cd7859f618f3365827e9dc3636a727f3369882a4c56b1c7daddd6d5))))))))
(br 80
(br 132
(br 94
(br 121
(br 103
(k 7 11 0x26c83a2677a8c1fc518ff15779134cc97b4c458a31fd3727a9a3c44cef227539c92f44c77c9d2322721b087f49c77ccc518ff3f176458ff6f1165d84da05475392a744da1635e4e26a90a2da62757624eef4bd5b51828d035f27622e4ea5a668f3fcdc3f8bb1327f26e89a8d3607b51cbdde4bd2369c3422c8393a161359991b257d893a6a8328e2620ca32eddec7)
(k 7 11 0x15b8d91a77b0c4cd1b77b4c469dec70ab34e0e6b90d898479029b779fc9a93d4550213ed331d130b12e2acfe24a7f49cef519273bd8e4e463c944bcd61622c971ec234ef61a3c778f63be0ea399a741fcbe27c5f1fe6e18c9b2474f2b66f7d8ac9fc5d48c495564ecd60e20e3d9844952e9d0f63489ac6eb63fa24869598d92763c55debb))
(br 81
(br 93
(k 7 10 0x3bc779f48f91b274c79f9de831063b9233fc1c8393f43c3fc5d4e273292729d09d9a9db0b24f1b779ec2b33f8a90726dda564ed7789da47158684dcfc48e0e7f2471f09b8da66ef9483bcde7d20d8e9709d31d061f50b7790b0ef99d653548e4a3be0ecf)
(k 6 9 0x48c77c2c46d0b8aa4646d233be0e9d2462fe1677b3c6994e4e835b1c4ec2ca99deaca6ad367a0c53889c3485a26c767907226cf4e90714d9aa7a90c6ddb0f))
(br 76
(k 7 10 0x6789753b5c4f887c4c8b6788dc2dae9b1ee678cf4191b87b0c6791b768cf43c8327c4fa2a679da9ba982b31b8fa528933c35e36ed77b4c919fa51d23246fd0fd3be6707948fb25283c8e1a43c9f14e7789f3beb612eef6b97454d3f419153f54e225154a5de6f2424f61e77bb636bb)
(br 71
(k 7 10 0x19e44a7c1fad75388b1fe26ab18e2747e88b8da9c45b3daefb26a41ea6778a72763633d8e1173314f1b19ec79c8a720e9d107319134d9deed87b0c0814dc3c45a7cd74489f7b83f96b396790f35ddad3)
(k 7 10 0xfb0feab27287b0c2470f1873321e8d1fe6a1394d53a61ccddebb1de679430feef48c8d89255cd576d317e2acc353869a7dee35d37121948619ad0c53c5c86a3694bbd7613ed31a6918c734d130b17e7d98626da6252bf91bdc1de7b11b9ac1cc21de7b25c8dc1e5211a3292c6f11b699751220c1cd068920f2991aeccefd)))))
(br 99
(br 136
(k 6 9 0xf724c7b88d859773113a50c9327d769704aaee3685939102ad2edf646c4ac2c46857aad3f85bede7150a35d8bb79a1610699ab42d4bb20e669bbcdf626c9a90251aae26cf)
(br 130
(k 6 10 0xf33dc79a4c5195a24cbb79cc45d93a970bb1df0b21e103419cc4d4656529216899f7351a445d355593626c3be72a3859257da055a2165dbbc85c4c1964a0ff3390bede6cf)
(br 70
(k 6 9 0x30cbb23c2168922685c5489a16cf9c976a31265d9126789d224cfab885a2ebf0935f976ef8abcc28cf38593a42d125d85da8c7d976f3678c32ec8f0bb67a8c9f35)
(k 7 11 0x2250f518ab13d5fa4c9d225e656c2c7e88956bdc49419e2739518fb1519289b97c4d5a0837dabde6cf18619ec34791b17f0b26b133bc8351845e2aab0ef44b0c7789aaac9b898aba6c4da2677a8e16cf5689d0bf9f92e930ef85a2493a1628cc377c5489a1677b3de729))))
(br 119
(br 93
(k 7 13 0x930d2c3090ccd2661a8c127293f867c852934bcc798499ec7999e5f60f219483d9131b0af1fde65199e1fa7995c733d8adc6d331a64583ca456cf63cd9e83a766a8d1128a85d8d8f3868a31af211e6869bc24e7b17d2a9394a648a88aa6b339487b25c3da0e8d10a9f13b4a52a2cb3f90a6636ed)
(br 97
(k 6 10 0x2275b51b3c41d3a3cd9e8d0519a71f448d36788f08b56d04f38aa642b63e28c45bcd9f0522641822ca3448ada96a367a055a2044681ac7bada8d029d13520546cf79ca443e0eed)
(br 95
(k 6 9 0xcf19ead51c4c56a364a49d33c40ab5470b135206524348d129518a346a062a205354e87f11b8591b4fe524fe2aa34984ea1a42d1326e5227515216899372940a8d9ef3)
(k 7 11 0xa6a2ad312642d4669b3c13985a8c40bcd9f052361ae4fc6da6ed04494ed79489aa349907f28d418aa0626132408fe53ca5a611aa0a041148d505027f0949ed1540a75e604493b3579a343cca344a648d846c549d225e61fc8951a06164a451935878a34a469a65ae112d34fc6ddaaf))))
(br 134
(k 7 12 0x4ecbd5a839e6cf067ce451867aacfe33d36ad898a30a34dab4fd6191341c8327c3f9266789333eb61fc8925ecf89ab5a630c1b4fe2269b67afc3f89b67abc6782beb6cf83b4de7290f722a67a6e264543dd0f4dcbd433f58620cad7d857b3de6246fd24225646f35d833e725592f2b537131ee7eb0c12afd91aec41d762bc0bb37b6aed36246bb7ebce5299)
(br 139
(br 93
(k 7 11 0x992423f9371141c4cbf4f30d71af33888ab4c911839c4838fd46a9c7e91533c7b88a0e20e3dc45e6246fd0ab3b55b429331b13599a470753a7c3d91115707768f32360fe49949ed1a0f683ca421eed3daad3295)
(k 7 11 0x7e8ad8dafc8797e6b8af7e88156867ab6269b08da262231367a055a3b4a76ba8c43cd720e9d24ca78d81fe524eab626ab22224d3222b111467eca44cd3a7b89ba8d9f3540a1ec3046a8c2267b409fd7e2548123456c55937132555f294e87f234711363f85fc44e28107f46a562a1569aa523f93607b9aa3444a05aeaf06d4095e16a813fafe16f3))
(br 144
(br 79
(k 6 10 0x4951167abc1fcbf0814dabd9ef323626d9e29ced24a79b3d6ad314e67aac798f3838949e650e232312394c1ce611942c15113b453a65078d8a1c1d56bb)
(k 7 10 0x12f3579b0c6184fe52f35fa4ca708db0cab8791b2adaeed0f648c4fcf71b7690705fc8c1fcbf24c1e527b4691114f50d6591869d960f29236ed4caec61855c6c1332f41d1167bedae1f64a5ae222fb41c4ddaf2734d6acf79829f2394bf47d9294de47111562fcf61db194cc6c504cf7dbcc558f30ff231a699948469cc9d266ab156d388c1d768b))
(k 6 10 0xfd2b4730891fccf40c4c35d02204fe0f71367bcc7691367b4c44d073f883c4d9eab216798f714e67ccd563f420f3344d56a78dafc8da4629cf64a51b8383dccc4ccf6a70a799c1d56bb)))))))
(br 140
(br 94
(br 81
(k 7 11 0x44d9e53c549d3b415da64553a67a4444d9e29dfe42ccf4e867c4d0b11e4ec8cff8ace453a26858cf6981ed871510b53b3d3a274d327f1b76c3c938ff27f238a89d87867cd4ff48e724a4ff48dfa1f73f47cef0de7f9da919b4539353b5de7b07fa46accfe2a949da77a5e36bb)
(br 106
(k 5 7 0x18f0b19e31d06266a733daefb14e4eaac2650b4493a43d9ed3)
(br 126
(k 7 10 0x1164cb4c26c19e3e8b11f22c9b2ea65a68918e5589b0ce8b1369969986f7099b5df661a9c46e2a4c8f6264fb30cce2828927715267293788da648dac6a99a66199dfe10d3fd1b4c8f623e9b0e6833eccf150f626c8333ca646bb)
(br 76
(k 7 10 0x7ba6c8784dc3deec307dcfc91bdce64fcf77faec26c19d368f8aa522436126e9b23dda12f611ae77aedfed31213ddf64ccf743d861fe970fe9b11ecf69cbc06b4bb4dda12ed312e45b0d121124bb0d4e14e891f64fc8c3ee8e3ecef8a933949bc8a912ff26687981574da4c52390bb5771b)
(k 7 10 0x63b3c2459ef71167baac1ae8b998cf639eefb2664561ec318643dda7b9330ed48d4754cda9b8a84dc4d9ed30d323e99b0d123ec31e2ac34e88aa2c6bbec878fb4bb0d4e26c41a9c22c678aaac33a1ec30ef36848d362687b4ddb1b)))))
(br 99
(br 106
(k 5 7 0x25c3ed468913a56bac7595e49c20dd67dd447da7556cf)
(k 7 14 0x9f3092615aab4ebac2ae267d8fb2570f618619064eab5d6cf04faed2e2ac61ab44192abb758a3226759f620d86ad679a4498ad9892e23c618bb10661bde22ad7585d93330dee2671175ab45da1689a8d9f051862acbb369333ecc38d82672520d77117584ad1775aec2fdd6049c6cff3ae4a8b99d760cebb61ca5fa45ceb3ecc347894aec46d771521621e8dcd57689272879355db3d468d))
(br 119
(br 93
(k 6 9 0x9330c4e666a31337e87b2244fd1592a67298da34998a6a7e36ed1fa8a8698de49bf6528683b657214544ae9afd7f9290852f8f64fbb63699)
(k 7 11 0x4a5414cc54485aaed1aa43d1b4cc2c768ad43e163b5152664a54e76c6c9c89abb61f0b46876c3cd74ca8c4a4a70f61fd3eed6a816537151366a90f8dbb532d31216aa362651b8584cc54cf42c2b6524cc6d46bf1059999e76857a64a32b62a29d297e88aa1a993b61ec3))
(br 79
(br 93
(k 7 10 0x99c144d94eed12529d1a76875afc144e6a73dc448b88b99d1afd14d7e9370e695a185f1fe958d92b22a2fc9490cdc44656ad885c451b2228dc8e6f0d4d88dc84a183c8ee470d5f8ab3fc919a6fd0eb958eb86c44399fe4461a90c6d4e99)
(k 7 11 0x1131164cb4c11b47c4490a65a6a721e7b84c9fc8b1167bc462629ced2429969886a42990daed08528a9e36ab11345823cab9ac4c4cd570b7b8c5094cc5155391310aa762aac938d8ed1324a94f0d75afc26e997ba1e8d8485328a9cc8ac6c67b562626462c6c62a2a67c4d5611267a6448626d5236227216abb5a6af))
(br 74
(k 7 11 0x1db2113a6794f2b19e234995392b76c3c469aa46d0b1da67aae1e1ee3dc6794a2a2ad9e99043b4d9ed595abcbf0a38f91f958f79a83d88595c447d9fe8da2e43d1b9aa8dda19ced5448b91f45e52fd26a4d51f8ba8d1a1fe8da2f4d45475a4e7e8bf47e2e3accf1fa8da9c7ea371f95ca49b93343d564465627eff909218dbb532bb)
(br 69
(br 134
(k 7 11 0xbf11b629eec32ac958eb9cb3c5598633c915f9a449a161469333df661893445d605f5d97e931d64fd1fadb0e37050fd4455e31462afcce21675afc7e9153dd1f75b0d5a1d6ab0cf75b0d061372fe467bc444465653c9b47cbf9188ba47417dbf41126d82c6d769921633d7ed5)
(k 7 11 0x17e55c4cbb15a2b586eb15e48856e47115d855c449956bdc156c52ed322ecc58885d9b6526abf4629766794619ea31762668faed86315d71b82830d1f25186276eb55c6dda17e6720c2ad8a15f2546ddad704fdda8abfe4a2243ee7e91bb636bb4c867abdab21))
(k 7 11 0x33c679d6ab1a68d8fd7b830a528375b0c3ed1b28ceb5f8f746c629063155aeb55846ceb56a4d7623e2eca3adc6cf72228dbad870521e7b9d61d679215561eefb46ceb5388d9d6ad5f8eb11162a2b1b25e8d9d6f761a64d5)))))))
(br 76
(br 134
(br 98
(k 6 9 0x30c619562fc977ea2c22d5727033b0d6a90a724bc6c5693e2fcab1fac39cbdc0e65f4287e9239097c8f8e241a5d16bb)
(k 7 12 0x1fd5f0b13e75bdc4c64e7e83c8fe93a55d61f48b25642bb1d65f94e262eb49d1b2be1630dee28a90bacf71d727678f746d212627ba370b08b91a62fd0bf20e62a2c9d76610bb3de86859fb3d0bb4d89fc2dd63ac0ab75ce69f0b7b82ad9f1342c5fbac8b89b92abf20e9ebb938799d6bf106759eec329c4de2e22c95a7aedfb29))
(br 139
(k 7 11 0xcf236ab2bc8d8cf579645798626c62965570f1562fd261fc8b62bcc2fc4dabc8d926ab768eb2ad9e5389326cab22d8ad71ee315e633dd61133f99eaf315569f156498bf30cab7b99e62ab43f66e26efd3985920e67c855611b485154dcdca708dcdca790aad3e15c3acd66ba537b0eb4ccf3b4a4246d21a19153adfa93aad2abb)
(br 144
(br 79
(k 6 9 0xcf0bf2bd9ef3116eb07b44d8a678ed33d5e46d4ed310762849d5f1334d9eab0eb24a45428c8e6e9b1e6a198b0723669a9ce62bd1b34d56bb)
(k 7 11 0xa33ac6197f3f0a35f99c53c6c31aa62acff9587fc9e7e50d238daec2adda538a32ad9e1fe7f28650e468aa0e735dabc41d8a05761b4d9e3eccf578cf23e67b4c33d8aab18a67afcce24c57b3de641869bb416af393b3c41ccf7d9a6c56b819e9f231a70746c2f8de579cc5f99e34e0eab2567e8aca970769bfd768b))
(k 7 10 0xc322a538ab67abc217150fe8f95efd9485796967c9d0f3f5567f94349c9ea9a18652fd8daec799d667833a05a6538f33ac459d6cf19e9291b89b4d6a26d151e669b3d5e1a6cf03f96672c5558184be34d4e273372c92a73036a9d0a2563e2caad769f))))
(br 148
(br 99
(k 7 11 0x18a49bcc4953746aec5db0c79a168d8fd95862bccc32ecbf3116a6189f30d76970f392a9e9b856aed0b1fac3093478af18b4f41bce57150c3958a38588598a90cade61229b1023f9063c922ab156544914dbdc9593655c8626cf0c38f84e8fe8b8989f33c89a4d6a4ac234c342c7d761e72527e90ccd7eeb)
(br 79
(br 93
(k 6 10 0x3cc8b9fe8526e4949533859234514ed2f94e5d1450a18a5f0957e98abf0d23ca9cf67324e908f34593512a22cd39bc866692953237434cc9bbce2e4ac8a9d721768791333acd32ea154eab)
(k 7 9 0x11722cd30d3768ed45c90ccd16ab2362368f69a9c116c5798a77584b916f3216eb6786d22681434768cf8994f2169ad42670b45899c2dee266931165aa26c529e36226ed29ca794f0d75afc9291746c67bdc7699f218991b1ae83ccc8393367c4d561aa8335d251ae4dad4ed699152de5aa2e20e66c50ca0be8b40b3de6af))
(br 134
(k 7 12 0x116691a679a0411636ab5ee33c679fb0b519e64e4f31e6bf75845c9cf714eeb55856d169312748516ab5dd3c19ead8997633dee2edfa75c5c7b9d61ee75ce46299e759a7214086294efd08329dfad33dc69bacd2c3)
(br 139
(k 7 13 0xc52267ba3675d4489c9c629a479a467b9d69b8ab1d67eb0cbe3de265915630c6babc9b94ebb46855974f22d4ab1e6c320e6b94ebb349b48d8ab3de2644d1b3f5e7351ae2ec1fd76f39b875b5cbb53a27210ab30e563adae11b5fa4de61fc678bf33d462fcf6691ae7986b94e6d51859124f68d5da546191b559153f55e30c33e2646cf761d455a2aceb6b8ab09b579155fa7428c7f5fa4c57915a8b15e681)
(br 144
(k 7 11 0x23675afc79abc8d8a7758cf57aac758fd959e6c31564986199ea31ecfd3487699d1abb26e53a262264ab0e5633ca709389afcab488c3798f346ceb6b829cf72b0852cab69ee673720e91d3d7641ccf1e689abc759073ae26bf01ee6f3310799a474f468cf069cde670755aec19d8a6792b768671ed76c32c8d31074cdd6bf0939a9fa4dd1320da6c31233ccce2fc8397ca73daecd28b)
(k 5 8 0x2acaf08d544b58d9d67eb0c4690a234eb46c7fbf4f6bb))))))
(br 156
(br 99
(br 137
(k 4 6 0x2acfe49bac859d6242ab7d8eb5a8af3dd86cf)
(br 155
(k 5 6 0x2ec79b1462cc44ce1628c51aadf60da9b61c547993385861c541753662c85f6cf)
(k 7 11 0xf305dc7d2b999e68b0cf579763ccd555bec4553a2149b5d895a6d9ec317e2671f4ac33dd679d3d165a867cac1d6ab5d93a3ad9f1f618bb33c67aac47d7667b0c1024ad3390aae2a2edd64cd1f15661cad9f6d7d9c423675c7c5d8cf55cad161568d8bb75c7c5d99e1c48d4ecad862eccf1fc7e902256fd2e8bb46c540b321678812362a9d1562046967b15f683)))
(br 79
(k 7 11 0x4cc8b11b399169313345b3c42c41c54fe2ac899a6d567abc24e4847b99aac22683cd4899072b559a516c50e606d348ba8b558ab0e645557210bb0d9baec408c58689333c35e1662893a2d9ef324286aec678d734b4e6e24cc52423acd386b3e26b526a3ad0b1fcc511b62cd469a3cd2a7)
(br 134
(k 7 11 0xeb45aac8f8c375a4c5795623eeb61bdc4995641a9c49956bb05aa048b75a5625620dd68b93b3c618f733d026acf44b869b0e0e2fc859bcfb30c7717e5da2d9e9d08325d8629c3cd76c32484ba1cf32accf458ab1ee2fd0745b0c49d16cf3487daac4596a7db3c43956798af34cf767b0d02c5)
(k 6 8 0xab24c5fa74a71053cd1a41d56bb0d35582eb4e6e6ab3c6190e8299e26e89c1c7d8c334e6ecf55b14678cf619335f855851e3eab7ec5429cf619ed383a757669))))
(br 60
(br 172
(k 7 11 0x2ecc310b87aac8588f205a6578ff2ad769f05f95ef33acbb1e6ab3f89f0bb2adda6d21e5f8cf57a05371721627d4e5d90b2ec4f976d37b89329c69b3c569e6bf13ebb75c34368bb4b861cacf7678ab25e8fa5641943999fc41a6c4cd7e8fc2dd6c7)
(k 7 12 0xab19ed508f2746961879c54ed559aa17e5da4cc31daab09ab3d56d54ac5c5f97649cf724eeb5582ecfc98bdd2767893bdccf6ac345f9767f8e61d6bf479155583cd7e931a6a711ecf1173cce6bb17653aacba26689aac8f768bf2aced226699d6cf6aa7c4b90d255d61872b3dceb1d62ae2679c9d9e3ac23e4ecf34855bac5792755b3daac7))
(br 144
(k 6 10 0x1e6cf2ac79afcc318e4faec6197e28d768d1565f8c74ccbf4e85198e1e6b53fd445f9869d679da31c9d5dd0c8f8cf4593e538931e69f26ecf29d6a33cab0cf839ec55a0ef327d76d3)
(k 7 11 0x3145591b7997629cbb2d5a614f1b2edd75111e611566190f46c859ed76950f75f90f3cd865d8bf2acbb3f8c32ed1a1e68b2ec6193e5d8f345c6c5dbdd8b171a68599e34cab0f345b0ccf6290b34c85c8d2b7583158669cbdef0d22a5f9157da5e0c3569767121e5da548d9f675a0e3e11f1522a0ab79c54eba89c44e99e5d91a85a548a91562a0e5633e6ec7))))))))
(br 132
(br 144
(br 93
(br 74
(k 7 9 0x79c351b21a51daa3bde623476c64ef8d9ec2cb476a91b76cc41848d6aa52236a1ca56e266a1ca4a1aae2307236595aa3542f8d52891b44d74838d38d9ab65a391b25a2f8a2d57690725ad725a5a8b73f4b0c9ca30d0a25a56d03b35ca36196d0e5323)
(br 119
(k 5 7 0x1413b476a750d0cf7ea86798aad1d4383ca44c5db1b)
(br 79
(k 6 8 0x438f64d234949da5593a7d12979a4633c5f0a27d398a1bb4516aa6c41e668d8511344123683a6e46a71270fb439487d3b5aa0fab74653acb)
(k 7 10 0xfd2dcd30e62dd3a892326994f11b39cfd6ecb083a76660a09459646e329d91afc2b8cf399aa2531b11b94c1ccf137949db23b68cf1e689a09a69b04ed0c41c6d1248c31d0cd3246b73e81460e7d23646c761f4e6894d89b13a890975b9f5964ccfb27f1b41c1f56e8c88d7ec8d4ebd))))
(br 103
(k 6 9 0x112f334d3ebd21e21b134f92f51d133ede6af17a4fa9c15328a6cbd116b579845abc4cdfa2bd36bd7db5c799563ed162269f35c7e9de4dbcd46bf)
(br 118
(k 6 10 0x53b4c26cab8991f44c5e96a53c8da64c48b8d91320b1b48d969f136558a769c3c2d4ab8d9312ac5e96b232ca2d6471b699170b59fc6c1a68f5ac8d96d7)
(k 7 12 0x3ccbf055a7cef578cb5eb5c798ab8385bbccab6b8bd2ac4fd2e25c7f4f90748daeb7658b72ac830977792a12e9fb2cbf20877adc4a9deaf44bcc5b956699962bcb732e46d749ca428d6e2dc618fb20a5ec6d6e894d97e11b5b96a55b4daf1f08dadd118f83bd5ed311b41d2a77b0e8e46c69a36ef13648d867daf50646c698a334d6e952664cd2365af5ae2ac4ccfecb34d3ea7))))
(br 119
(br 64
(br 160
(k 7 9 0x15e56d6c51b2c14687a258615a8969c7c3cd5e15e89518cb21ef3988569e72947e7f0b15e2dcbf51856ccd864bcad69a161465aa4c5b933578b75196a8909b23d5e1368f4355a4357e7f79c542724a5e6a35f96a30c4bc7d8989b8fb4d5acf)
(k 7 13 0x67d5ca394d546996e3cd5e2dc79a16afab89733c7996e89518af76cb446ddab50ad14693948af859da16acb4b8799472932c65bb60e10b0513fbcd36af2dc556268d8a3858a31fde6bf10b17ef330cfe3dab476ad62a2b476ad59f610795796e21e6bad57a1a6af2166991765ad5da16ad30b576b2c5b95e32cbf51c2e0b31))
(br 152
(br 141
(k 6 9 0x10b2b66baec5a94e1648b9199daf5295d9bc4a55e5d96a930bb47e9a232a32d4464e6bd8584a94652b71a65b8d3579764fd534bc39d348d5189f2ec69b5d6aed)
(k 7 10 0x2d485abc8a9262f4d72568ebb22a5d8cb224d785adc5d85aaed96ed14735d7a42d5e32d0b5b88ba1699af449a557613383aec24de6af21679adcaf290b75d89da52bb658cf0b751e1e43e2ebb2972979c3424d5e5b853c3d860f329e8e499daaf1dab5698b71336bad5968f))
(k 7 12 0x46c8f4349d16a5f9766f0479ed2a86a4c5392e3ce2ab741428d6e32cd346d6a45485c644ac6d76ed08cc2c5bc7d126785db2e2a08933da6799774715a57976368514aa4c42c51c4e2a4b90b47e7eb7948cb12e28e2a67c4c1130f4a5760ff4b17649c5c51cbe2a67bce1a2249715e619a665893a66af2dc3fad5e71533d1f41)))
(br 134
(br 160
(br 145
(k 7 11 0x32c9b14b7993f65946b70bf7994efd18643cd751c7c28d9612ecb146f35bc5451aae2f48b3545e95ef34d8bf26c57bedfacf051c65aa0a222471b6a6de6112950b2a54a22b4fb449fcb552c144894dc3e86112459374fa6cbf29ca3a55fabb)
(k 6 9 0x4e51950cfd21eb70b7263430b7a1bde1ecb0f797bec4b897abd1503bcbe1ecf4d8156af28eae7bc556f130a32bd265b865c3c4dc5d7644c89abc1feaeb78a8bf05fa8caf97a2687a6d9ef3))
(br 152
(k 6 10 0x246a71f679b3c3f5192d68e49cb70fe79b2aec5964623323679eed50b750d960cb07f3c96b43939fabb91826ed2bb2dc3cbf5e729)
(k 7 13 0x15e5399f2f0955dc8c33daa20e2b646c30fe19e7f5696e1471533d371317e28d3644d075bbcc5b9464993f24e9fc8d073f9eecb94896b3d150898cf79abd361972341d6e2bc4b99eab30c2fc9b57bcc91a0ecb3f8af30ccf2fccb518939eeb7288c31264499ef31eecb5aca6e281)))
(br 139
(br 136
(k 6 11 0xa732c29c94a6693c4d5665a7c4a5433f5863dc9d658a1b2ca1b0c94c4d56ad16a538a755996d717e5796a4e8bf32e2af30a4ccd7e6591b1cd3632c9b1faa74f92922a2fcd73daad2abb)
(br 152
(k 7 11 0x6b97e5396a1aeed55c6c2fc76b5e36204ed6ac2c50d5ac320e4cc99bb48ca87236a8b514e9f1ae53af476a5636bb22a2fc4a97a9b5d857b5c5d946204febf85bcc3dcbba1856a4cf71462d5aeed1aabb938f7176ed8c85da4c6b93eed1568796a51a0616cb)
(k 7 12 0xfe2acadab94743aaca41e6bf35c799aecb94ad4658d53b53685cb4659e617ef332c3cd165eaecde35c32d766b9e6954984a51e5dbf494976cb0959493a26d76f319622c539366baf428a5576d591865a7c2870b5795623e99d0cfd6188b6589b1fac367ab46582d5968994a2a1968985bcc2d50b32d1232e4667b5d0341)))
(br 64
(k 6 11 0xbf3b4cf1db0551a0c989970f0578fe9b8a898c148ad061608aa4e98a464d226829b67bcc2173182849de6cfa091f42d6e19ef312ad315376b2d6ad7)
(br 152
(k 7 11 0x44b4dae5dd4c85cfc918cb35d6e35d762dd23538bb16ad776c6c8d8f32a69faee6e19e5d8832eddb37288fb112d326c54d064aaedae0debb3b42ee3685a1eb76587d23646e1621ebb28d6e7e9048d91b27cd72eea651539cc679da3b4cf196a7a9a3c679763ed0b538a70c244a5229e8ebb3786b88d2ca515dd4e46d5)
(k 7 12 0x8a9da94a363ccbb20ca71e6d710b919da1ae7f5bb2d3a1e6659bc5d89d5f8fb5399626ccb24e4d8febb6bc8dab3f04ea7cf35796e27cf36783549d91d0cfb1ab1f5d83ed6e8daed4e27cf324e8aa46bb65885a6c3fb2cd311f44a46bb6bd4c34ccb4f8bf798a732d760e69b1e62753e5db2e862ee3e54c4e99ef31365392a44aedf62c891a751b0bb6784191d4c799965dcfdae61)))))))
(br 134
(br 117
(br 148
(k 6 10 0x1433cc9cc4ca32264a9234fa9c6594e24e9fc644f936794aaec7ba7e089a2dee4eafc9fa9e9eb71e6419395f94ec30775f8d7478934d87993e6b8438e6615dbf44fde64f9ae49d4b4fc795ddd52ab5)
(br 78
(k 5 8 0x569765b8bf8591f8cc8c5bcac2ed96233450c23cd257f27)
(br 58
(k 6 9 0x22c466473f6789ca7f191169fd0616465494c441a27397bafc9fa364fe324c5277badc9f8a593731514f21bc79156bf0f2cb29d3ebb)
(k 7 11 0xa097f0b0488f33156bdc6b95a48a9c32cfa24e794aaec35cbf8585fa449f17f397b8b524ebf6789127d4e4ad3f0ce3c9569f5d8918cf93afca09277badc2ad3ebbb2934678a0c2c61996f70f2cf5687e8719f8d793b3c93bdd6a13ebf21646d234ad1f8cab54e5f5650cb29cfe39a7d7661))))
(br 123
(k 7 13 0x488fead2ec5dad45a9766d0cb938bb2d6530b05696ac397bec5d92245d5a2ed6a0ad6589150d767914561c643dad6360af2ed41a1a6c41893176832fafc41926a703fab4bbaea825ab2e16244bb2b461b2c61a9c26d7e578ad4649fbf5867b15e5b9765f7dcc420df64a62630c30e5efb273136294e18a9116a569dc89a2d969705dd0d362fcad116bb418a1c5c4e55b2f7d89b1565a89b4fc9e26cf)
(br 141
(k 7 12 0x29d2f1f0fd15f192331f56996464af47d3624e7ea33235f8369e498afc93a333f2331f4a9311232311991afc4eb2c26319a9a46a74faec5686d9c9391fb31bc84e8eb2327f39048946bf2bcbb30851d75453acc6324c4989853d5ac2c17632cbb48d6e325a890c14858ab2eca727eb7190bf1e6a3b0cbb9f88b2ec9fadad4f60bf45c645f91e23cbf458bb4fad64641448c6423d16122cb30cee4fad52ec5)
(br 147
(k 7 10 0x4faad8a2bc3caaca315a4fad59f1322e16a3b8434fa5c35d6a8b62b2c22d6e116bf1134dabcf21964d98b391364893e6bca56b0b020e3f394c65632c4aa4c185292751683196499067912ab585867a6c8cafc5fb2c146ca05f1ed7f4f45e52951572329d5f8790fa9d65a7e46bb)
(br 126
(k 7 11 0x5fb0c1e6c561879b5d9eb51e685adc2ac4acce41b0d8a53a5c4fd4e3cd9ea314e35c9b29c26c50cbe953c9d45a94f290714d94f23858539af0b0d79e879a548b3abed9eaf0f3ab923a584a9853e48c8bb3c4de466794e9fb19234655e4aca7a6ea5c2c9711f85b3c5690647d4b55d365fc8d16bb)
(k 6 9 0xbf33ca72bcbb15e11657c1ccf16b3f5da6c5784dbcccb9f857c8c4a9e691a873f5dadc3eccb5a8ab1dc55a2c2d5973f4b81ad3b2320e91a2d76c5))))))
(br 139
(br 64
(k 7 11 0x7b8cf51afc3b4cf6b891bb5151f6cf09f3ce2a76d4d054dabc8d8c332dee454eb2accb9391533c3ca0af74d8fb1493cb0dfaad091659271d6cf6b861996f719667a2a3cccb94c9c94a2a30d9efd56ad42747f22a8ba0a0a12e49cf743d9e8aa434120e98c155635c5fbcc6b91579a26ab107455e61855ac31274592e7bb2d6ac5)
(br 79
(k 7 13 0x1134dabc98a8a8d94592879a0b214551b9b8cf4a8fd4654ebb1e6759968f0eb8c95a3cc3eaed9628c0c6659f64ebb5f853b2c31996485493594ebb62a744550f1317699e8ac9e561ee5d94e62d3454d36a18f72ee4e62cc4628b218a53d4d37158d8a3758bf29ccb242c51ae5f92a35d4e8547c5f9964858a5999899bdd2711a316c7218985fa74bb1498ab15e6ab)
(br 74
(k 7 11 0x1aebf05fa4de632c8da6ca333daeb511522b1b4d98614f1b87894a4de63cc53c6daeaf0c3458f35789b32dee1e63646d153dcf33ac5a87f3cb0d1ead15e369d6678af2fc49146361ac2d5ae3f99e234cf579cef6bb11b3adae32cad7b91949c3cca3153ad261d630c9b7bab4d75383ea626ba3ea72bc3ccf6bf5d82b6272723efd46457a6d9eab)
(k 7 11 0x2bcbb1ae5db2c939fa16556478fb46daebf05fa44d75a8d73cd5e46c735da6c618ea2c8cb488cb7988f46dae32c9b46c41d7e9d5d8bb35cf31652155b148a88f2adee4cc32cc34e91e55bde3232c5fa745faac8f176d7938c32ecd723cab7e83de327e8b58ad258aad))))
(br 144
(br 79
(k 7 11 0xcf1da9b19e4aced33d36af0d346ccb11eeb768759dc7d4e865a36d31a691bad4eb722626693a74cf51a36246cf4fc8fc6c3192350d6e1651a9d75afc3e93a46cab03546a757e1f48dc7c8da468fb4d4e47c41e0a5909146937289f536bb093b3c9746d5622c7f2469729c3f92eab65829ce6558ab4ecac4eccd1b11b4d94e283454ec8d760e63dcdd131dc91a2a9b136bb22a26d1367aac1462a67a9da6c5)
(br 69
(br 98
(k 6 9 0x1f65fa83450bb838cb2266b20c8f4badc67a2644d86698715d8a9bed1b4ccd36b8cb1c522b50718fa261645dbee2a1766bccd1311ed3838fb34d9eab)
(k 7 12 0xb72bc5b95eed33c8381455e679cdf68faec769a624c41c54418eb48bb56e1fefb5db2c1d52611f233ac99bee2a2dafb769073ae3e3ad233ed9e3ac75a2727156fda391f3ed76bf12e758b734c9712b256515bbadda49cd325c69c1d761e6af1d69589bbedfaab1f693ad59ed7))
(k 7 12 0x519d6ab12332cfe519d6b70cf6bad4bb0ab33d6a0ab76bad6e1d69198c91d4c55cad76670cb14e76bad6e28c6719ed75a95f1ae8fc9d4316a671cc5ba4eff5dcfc5396e5a88d50d7629ca1aee46235d71b1da50cd7236fb5d8a70d74dbb45f91b7d8516baee4616ea1aee0e20ef3176799572b156fb8a8fb12928a6c4daad9eaf)))
(br 79
(br 85
(k 7 12 0x2ecd31763c8c54593a6995f331da5d98a32cc54b8ed3166234c4dc4d9f270659e49d2be6632e862eca6c2cc57faa6136cf69c3c5d949628bb3169a314bb119ac91918b5f28a9e631b1962bcd34d8c5408f34a83c8a269a9ccb2044d9e69598853bf52734c5ab1469a6cf3a489b31462a34b315)
(k 7 12 0x21ecb3ac67a92d309d19e816987f0fe62a043ae86629e6415192ca7596ad081454a4a36c57988123dd62b4c523ceb678ad26c759496292767a3da6b50e64ea268d91b43d964544ec9d1b7989d13acb35c36a9da629d150c6575390e69ca34b5a9bb5d6b71ae22a8794140c2ccf4dabc18a237313150a0a31b2563ea722a1239fbac98c56524c5158da6ce60632cb2c3e9d6a4a9d3abb))
(br 87
(k 6 10 0x98a465f1234d9ae5141c4da9c1d42f8a3297ea1f0b2527f8798d9562acbe3fcb2c6c4daeab49fb2928aec2f94b26cf33c89b24d6a4a51b289571522a94956cf)
(k 7 12 0x1d6a733cf222c7f65ab4ab05187887b2cfe1ff2746c3fdfa9386124e365145818c9376c6c1fca246ca5d6b71865b9963b4ab3388d98655c7d29454619fd5a26cab2362dc9b75bb5ae116ab67ad43ca7e0e73f0cf4dc54a7a3efd948fd07d35e1f3f41dfe14e3da347927e98a2a4cd0fb2996510beb58d91f21e3c88547e36a712746e3e46e1ed733d56bb)))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [102, 122] [104, 116] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e3) h3 h15
