import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3`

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

def rootR121 : Nat := 0x2000040000000000000000000000000
def rootB121 : Nat := 0x2000000000000000000000001fff400000000000000000000000000

lemma r_bits121 : ∀ x : Fin 218, Bit rootR121 x.val → x.val = 121 ∨ x.val ∈ ([102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits121 : ∀ x : Fin 218, Bit rootB121 x.val → (108 ≤ x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed121 : ClosedState 218 (rootR121, rootB121) :=
(br 128
(br 100
(br 69
(br 122
(k 8 14 0x2dc971fe8d9270af1bb291b97b043fe3652c84a2a8114b2bc6cff9facc3fe2a55cb53f5334be364cc1fe6226c8f67c9c0dec14d9563f5671ba992f0fd8fd4c88a3f373fc998895a89b2dc8f2bdfb1b9faf44be2a8d88f2acb32d444abc7f9393f425150b547a7e57c6ca7a128acbdfa2be16c712f8d98e2249311b59a3457c2cb62842f45d449829b0c7938898daccde24d564545ea2a2f5fa89216b3038a54a18a966aba09334fcc108917e7efd1fa85c6e6e2245e946558469c55f1515ec107f4487f2eace971711227e576084495d15236c1518c111f51a256e1410f74b9fca41fd1a8591fa0a05662848f91f94a8d9e45c1c485a0a043dca45187b42d131b57c0c2bd1f818a3152810a988a3cc715249aae4e2a4579532f4ccc713354aae2af9)
(br 77
(k 8 15 0x16e7516e81182304f95ba742f5f210ab7449666095c4e8204bd9badcd62de661dc5aa145998244af4ae1dc852f65e02eccd7a9d8f93c2d9423f47ec7d7a294a10ae8922ab50a12baccba2d4224fd40acce23e4892beb35b881a66650ca890b623e979964217b5525432a9457c2ed565e165f31599a75826f05725e8accd7a1478d94199a5ebd4b92f5289090d45666bd7ca3c142870caa5608810b65095d6623c811bc6095d7a7f0b310a38a5c86be4ea1fa651c48587dbf4ae750ea12f4ce4286b04ca6f44abc3e5212432912d55e3e97c355e484fd4bc0aebd2be42fb9f840acc4a9422161292c840cab74295ef920a3f66e1746316c5747af64e0af0d15252d245b966852849f897bee422a61aaf15ea48574bd0b909414dd4d07521692579c490a82897eaf636cf)
(br 68
(k 8 13 0xd31fa1fac78aa0aa111522e7f42c93a6e97bf58ea5097bf57a428c7214505fa85af52eb5126a690a4851721b1f69865454857e8fd1fb031213d8ae855a86524e1d5fa45da65760a8c2d97a42d0a12f7e8e26f0a58a97a7f3fe2e4a49687f8fec78ad0c6385540bf682b310a18ea50cac13f91545d2750ce210312652c868a08f2163a36851c490a1ac185893a43652668bcbc90c2c43486ccc9ec5e5e0f72185d7c8b8a4ab32f8696542c5661b2f90bec94a362d4554097a4a61b417eabc505fa7d92a22a819fc0bd7cd7df72113d217215ea8a1a52a1bcfb428f98accd3a3ec86a42b929e4dd0d7d95c42a064349bcf44e8837fcb4d3531158185d3f653411a64192d4cd274ded67dbe546b7)
(br 158
(k 8 13 0x1569d08d5790ab519e57956a50af3f54a2bc4b94a67a156a8f0594ea42a8d1a19e85146af5a90b15e7fc5d2552acc2d48d5183fabd4a0fd1fd4aaf14a40af51e6507c9828d126855795621a7cadd3a0f63fabccf5a9f44853b0fa468b74eaf64a2bc45d2132a4dfa0cf8d9f44ba362249d1b0da25e66bd11b4bdfa85b1c28c932bd6717067bf4b7b2a172111345e4e90be50ab90b93056633c599fe862d4598c796a761a57b2521459b064e31c498feb31561fd6667166850fec108546d66cf858bd0935c982a30bd4e926ab6985123469242f927e7facc3794f2170d3fb0493a36cf5ba54638fd59842e42d34e9211467ea6f3f0c7328b93d9826f49915495112bcc10c73fc8e7baccfe21693a36bd4859ea1)
(br 59
(k 9 15 0x22e1fe8d8accd2f2668b92f4cd0b90d544fe064265e858819a7454362f310c74365e40e2e4cdff2521a2350d8a90d97899a5f15266819a7179892f1fb0b9090324c7eb3c9da66859ae4b6707fcce2a15f3b4cd3f4be4245d2f4cc578cf54cfe4afb15e7f88d9fa1215f5f2a5ee7e93f4ee422133f9690b424fd97c4cb5a1640cfd3dea634c59bddfe194a52761a4cd3f3dcfd095aea4c69a75571f24a4682e91acf19e5528a4a54560929485454959e651fe559297e8abaa890bfe8a2cc8fa5ecf3e61a75548b912554a5cf93053a2a47c99eb71525b85160a8c9f9f2425132752eab4a87ea5b114847ea170d06954a1647dfa93c9493a42fb52d845b95e15ea10ba595824fd9ea92b92111747da6a32dd3a28c23f034868a8528a8a90afd5c83e68b2710b93abc4861642c5724e4e22a937ecbc4552169921282f993c7c96a2a3691547e8a908a0a5e94a4dfb3f28a5052f4a5faf755896a430b07198a7e3f95f2721684cbd8e25a5799f47253172268b91396a4234cfd94cfc3f6764b545456831f0ba3885760a160ca3aaa4a57ecbe1b7311528caf1a685aacda24e85aacaf3d84ce2aa92bc96a4e4451599aadf24cd271fcfd2745093a4aa8c45e5286abd822bc93b1c7b8d27ca16ab528a52a4948a586abd9f4f)
(k 9 15 0x19eb52ac7c87f598b72cc8f67aa4609f29d166a515625cb323ccf5485ba3d3a1528f2cd4a6908d295665ca4c5592e6794a4796624aa93e492d34fa49572bd12e19e7c966755491a5a88f52abc7c8f95b956638cf274a3818a519ea9888869f21fb254859e4eadc92933908c12a4ba2a4c186a8c8faacd21565ba54485f267ae52650467a7e295fa2960b21047aa59f255e88d2a447a9490a1ac124a9092f15241cee1acf08fa59562e48f7d886b3d073f578571ee9faac2749560adc5196e4f16a21642295fa3f54527427642f95b8a512f8aa62a1639bc234d34e8979213e64e1c4fd9faad265f142262bd638bd5b9fc40d2713b4ddfaa2c6d6e28416e46ca6068351b3c2a4c71fa848c18da2a472d67e4c52981a2e2e4a127e306169791cb5908a90f6679827d86abee6650a32dcab16e5b152529a4bd0c128c713a8feaf4192d4ec5493a2a54a5b0cf5493abd16a5487e9d47f52abd1e092af59ea91f2ab0a97c8b52a59e60abcfa16ca331c60adc2dd829d16e7f0c7378609f2b73fa4c40d46cf4a8a14bc5187f24d5e559b4519112f55640d0d579ec3d98e518af418ab2bd421fc57bf457aa51ea50d28188b9fd4225434aa4bd5b9315148bca50d57b04529155b899c4499c7d56f905ec9c3f57b1b5b87ec3441c0d4628a5c907031070d57b3cca294f931c609f2b723c8a9825287d2e5f2af069bdd0b558931fd5e7b152508f91530d57b3ca74f))))))
(br 90
(k 9 14 0x2225e9eaa9038c4441ce2bd529ec41883b4d1e34ccf4aadc4357a3ed8e1c47e8893f8a2a4a6538b1d1e2f506af10b869522a489216815e84789f9f4952484a9fd02bd3d8a0962979ff1b0d63f87f25b0b8386b1fdea7b63a5c2f4a921635b1cb94b8f50af20ef73881b67ea99d5a6bd08395c83ac6225057a25deaa9479411ecb72824fcf6d320f0b4aaac7e8978f667bf4895781adea8f15e7a8af7ea262e0fd67a04b91fa8981890a7e8195c8d07b3f91b4859f270f646b4d2a24a96a0707036a367ef512d14a6588835cfdea8f0369fccf46a5552a311a2967f4b833cc78587b216853fa5435a163fa5c33c7f939faa30953f92e46cb957846d5e5951a367a25f3b0714baac49d4649c7f4a9ec49d039d8b9a5a342152e4f64f0b8384286b46852d1a5940a8c234d697216102a36788524a91a4e7b18f0b3fa55ea1278a8c7969c48507b63a9416ce25c90b63a5c15e360f61ee36579388112fa5a6e4351ba095dfaa344acc83a2a9f8f62150d4fd2e25c9090d9f832944711e6067b3f921057b291b03215120ea6311b2ae3f53026c44f5589113acfc21d464b91b4788f27e653f8870ca7f81a9552086a373f579eca521aa987319c631667e9720627e7b699531568d8852351f3f4b9aca992e23c65528951849f964713d9fc579a69f8978fb9f99c9fabe363f5214f4ca4552d1377ec843795f1b398a8a1b154b48522a4be42fd47a257a47caf14647e361fc8f9be0657c342d97a095889eb3f5191f12d8fa8f2912d424ff371293fcfe061bc1f47ea24ce51c7e3628e97a375b48d3f2349fa8238a255e570bd504a9a5ea0d263e4fc754baad669b)
(br 125
(k 9 13 0x5b86d549faab152484fd1fa6b5ea6c0daa955867aa419f214cea2224cf7eaf53673077869523e4a4a230d5890d5f8935b8b1182a91173e526b7939fc0f937b055222e0ef3f909fd623e48ba1a7c88da2a226428f5ea742228f7c89360aa56ed306d0b18ad24958b852b044cceeb11123b92ab7172608999219f9dd62d312f52bf61a1dcbf17e6d1064a92f4982867e652fd1ac107ec34ee7f90d3fcfe27649a233f4788d5fa955215269cfc34ca99fa5f574ec9da4611169cfe671512f49a2e12731829498a84926e5b956853067b277ca8c4851b978bd29e9ebe64e3f44dcbc4daa425f214e899a24cf4daf49091511e4e9134593be49e4548ac9c85833e0b615165f2124220b611134593be4137213f65f0d3b889274558f6a524a699fa8109b0e2d39989b34e420fe1b5274593be41ed1e558484f6d34e87c98210a5744ccc1fa7b8db3d3624afd2ca52a4a26cd382c8490a66699fb0d49af455892a8a869dc446663f9950633d364549b21aa299526a99f89d2243f51eab115515121fb0d3b88911a698897e95ca29fd02a3182448c11fa895e88abe5023f6161127ca04fe9b27e9293f98840ae54590886cfdfa0fd5eae54593a4e2eaf13a1fa8d93a3fa3d4a2472724e890fe9d578b111132aa49986f3fabd062744ea844455285a555624a1de66ff1628f2fc2867e11558d251e4cc429125757c9c23d4a24eaf44bf546c7)
(br 132
(br 122
(k 8 12 0x24e91ca4519fb1b26e94937147294d86d28c94bf636a912f92a4e26e469b841abcb326c6b8d80ba9b3fc9d1ba9af4599361829b398b318259a6cfe24c9b46c588bd2a526ab57859a04a5aa44690254985471707f4d9460b13d9829b28e6e1024dabca309b28d02b10a340a845f96e9516e51aa6522fc9faccaf26c2b8d6a38dc0c558b34a8fd49d0b1fd422ac8d9572712f0b588a308725c8faac6c1474d8baa6ab42d52c7)
(br 146
(k 8 13 0x2c427e9390a5448449cfd2e4fd9ea90934b8fe2e51b3fd464344991ab957acc508651ed2748d0b49b1c0d390aad2a4cc3f8ff41c9b2ad473f1fe6792f83c855212b0d5981e4711f45d54aac7b165598953dc2d8f2d0859374da5cd30f697a16af908af25c9bb3dfa49d2342cfe1fc85a4c4e9ed8e13663d1c4bccf4dd4c0faa95592f4dcfc7fa5ea98ab26c3eabc4d9fe7e63d365a0933e8734a8af2369b42c844fd1a4fd0afd246869fe7f1424ab1ecabd054a4c54acc548bf46a8cd631ca797e2359ea38d83facc53d264e91aaf24ea33d8cf2ce1654d0b2c41fd624fd5e7b26e9facd3703)
(k 9 16 0x2755f0d136559262373f2830d57aa42ad421ed26c7137031522a4b186846e7ec71827ec5c2c69a609fb21012e7126eaf4191a530d578b3162c72a65a1529315e9d28c59a6e0617281a34598869c58e81ac4bd166498ca2534b42c4baacee4850d4fc2b8fd57acc48d2f86b3d36a9b29d446cab26d5e46d2124e8da2e46cff10b5c9ff6590cf52d59a0625ca98ca9b09726ea73d12e12e5bc84fd5595346d37655ea142669098e49cfebd9e8b72ac3facc55a16c79693d4b460a3469aae1a72131e5a81d36aa1b41cc39cfcff60c845b891c34ff599fc83b1eca05edd4920ff3f2cd174850b3d1662cc92304979984fd83659089b216bf2dc7faccfe42cab1567b166595567163cb48a2f490a2e59a1459b043896560c3486a0625c3dc0c60b4e42156599c58f2d37a54558ab7f8af8d8ff0da2349b57c6d6626cab156ff09b99c6d7a1424a856d4fa08c2ab46d5271051aa5568dd358e07149b1c4091aa31fc2c48d38982af12a4bcc7498c14688d26d1e26cfebd8b9234cd2f1524d982af2629eaf426cea1d43b9c497a6d524e8d309b979bd2b2d868a8c6c6793656d7ea7d0415e9b53d3f8698f2d22e14667c6e83310bf28cd64dcce0715)))
(br 139
(k 9 15 0x94c0c4bcf95e82acbcf952927588951ea8f54b1c50ce246952909251c64eaf21a6383f512c743526112c74a50d3facc6088d57a8c1523face0608f49aa4fd638b714a5fbf54b16ef90bf818bf7ea3546699ac4a89d28489578c70a5bd4ff2714544c0d6649c515127aa9e1fd7f030f92257a3f5ea2ccfe3d4de2949d5fb1c5c8bf388a53287abe4c13e94549d213f512af15e27a44abdf260b4d270b12a50840a8489578c7598872147e9528f1668d05fbf4b7ad9668910a34d122cd1a6b51c6c2a58e28a852a4b7578932bc4787aa1c98a9e7aa4d8e23d46a908f57ade2a53c47afc47bd42ce82b712a2950b0b8d87715e9309523cae8586f0a65c8faaf49d3c928b742cf44a854ac51e2bd26f59381ad4a8f115295464bc50afd8e454a557a4dfa1025e8f93ea4c928818a90aa12424cd212291b49c3890b334846d37a55a6ab1238a8bf4ddfa514a321a3f92511b113068a2348151d8ca28f9304e644a472113f59912fd578c12fc4494a4556222a9d5e90d2747ea7a4ea1abd609fc225fa10251305232247e9830d8aabe6613c8f03ca05663d6467f1f2304a2be69e1fa8144a46af938790f290a4abf07919c46912afaf8598e6792bd7f451fa3789e51852af4fe09e3fcfc79408f9224c139cdc3f8b73c91f339379f8a31cc859e57e22523579832926e448bf5285ea964a125a2d7c44d05238aa760614a5893c5e87eaf5121bd82731523f57a5999c4786b102575fa8c59842cb6bd4485cd025ea26824853391abe362c4469620e242abd7a890fe5586f1fd7a4550d29f4557be43f8de0de9d7c91a28a7758b05a69b)
(br 146
(br 129
(k 8 12 0x10b2844e98ea520e5299ea907f4eadc4693a236a12169d4185c8fa42cee9d07f40a84f6af0b63f8c7528cf2a4af31c9498e7f5090b242cf107434de7f4aacc0fecf2bcbf19ea796e7616cfd19ea934cd61eab324e7a8c7a7abcf62fd4f1ea5facc4dd7e4369ea585a4c2dd3a5494a2e4a53d8af2fca91ea83acd1aa312a5796e42d7a5884e9bc69abe7f0feb104eaf5a61fe46af3d84ac345183cd7cfe0f6611bd5e8128293abe1fe6e1f67e575982a9fc588b13f9945487f5ea754a9b)
(k 9 15 0x25caf12e57bf47f28c578fe172852942ca34815198426cab938518a355bfcaf8afa0d162a47dfa47ca12bc91bd63641d272671b057b3e36fd3eaa442d07bd84d8c36993a360d32ea5e6619c33a5cd312e67c6dfa136612361564db4caf1fcc33309b8dbf67ebd09f9dd3a5492a156af28c57947412dc9f92f99a6c4a93b47cee47d36d38a91f14aaf0d39d97a57ccca38d84d95e4baf41747d4b9662bca0c6d9ea92768f8975e95ea57ec34175054e90b52841da646dfe691f5523fc5d2948d9fe851fe7d5994d236699bd2a29425d368111b34cde9509b2eaa41752e5195e8dace3e09b34d2e34cf69d2944b94657a045f96e9514a2e85da6aa44b93f2fd062955eb39d84ea0c9b136999fc97869998ff33e364f5071029b3787f26cfa9707f4a9425489f9ed3ad309b4e8b946c8e0f7474ed0b07d4dcbe1aaf0974fcfa735e8a5097126af11b28a6d0a1954a25c699fd42bd2163f8931fd4a236ab27a83ae50a25caf3eacc294ee2857e11b67a3c9320cca1acb33eaa49fa3625d3f26d076992746c4b9263fb4cde95b2c843f52197a0e2cb21938a93f4d62427f3f42c4af2ccff273d84fd272725e5067e25b07908af1be4ea925efd558a1106bd2bcf527f271eafd8d8b12bc4a92f4baac2c52e4aacc938bf4bcaf4b4a3a976590a4e16c7))
(br 153
(k 9 15 0x31c2a5a6b72bc4b60eab26c8d91b63a0631c4d86b55af65a851525898e21a81a747c982305a6a95b90d08925da71b42d5e1b42f67a97243072428fbe5564848d91b9692f42e42bd16e57983031121dcaf2f52e2f5830d242f94dd5446eb62a4c74b84da0654c4457c6e7e444af16e57c358215e55857c9d37117cd1440cc7588c71f22c47f60a6d521f281a6c7cc2c5e98f1b5795331c504bd5792369be556f50c73e64e48cc78d8558ab46d36bd968c740cf92349eaf431c4daf4a9838af172a32ac9b7c8a946d82750af2ac609129b5e90b909217ca16aa2a48906554b040caa988be68a18e235f2af0fe57af42170794923304f988aa5ea1f2b7284699062368f6389d2357ea91821724ebe50d2da36af15240c7f91ea93e4819d8a931e36274812a4f92068d35a8c13f96cbc9fd055224d7a14271639f2ab015f558dcfd7a224c18688d818a291a4eb05f29b8a885c0c4351eaf216c7236358a95fa8c4990e3e47b95ea947aac2f41957af93f843afe069b529841dc9b195821754a1de2a2dc55a1485b052a1faab283114544d92e4b65ea0c6c4dc845b92e20ef720ed31fa97558529827f1cc52a5d37535e81c55e890ab17a9b3a92a9713a136655489b2dd2ac113634ca93f68315071559fa4d87eaac5e8fe9ba98972bcc185a961a11e6b2e4699574b53ab709d418d32d87785abc6990d21a8aa757a5b95e9b0714b87126c77578a97b92145423d5242c45a6ab7c8235526b42cb712753ca7a4e16af14a0e72d22a9d5e87920e8aa756e3e55e2750d12a7aa2a7321aaf60a6e062228aaa51b2627c94b0b12d429522947ac9d1b15f1538aad8e6f)
(k 9 15 0xf746c1377b2d8ff1522a33e36fd11f7b8cf938fd8dd4ca292a7b89512a54867aa55f458d825d52718a89b25c57a24678754baa5fb0d011a7157cbe2a2a43dabcab7b85cabc57a6c4aa5a8a9ea194953d68aab93be42d8fe7e90d3f55e1f24916ca4a2a67bf494972af1fe4e292972bc44a1a5b10a57d145092e57bf636b308929e7b4d844a6c7c99ea95f89b5b8931129d2849b13a54d14fd5791f0491763f290b6249fb1b04d9d5524ac356703055aa4fd8a84be2aa93f6268588aacc579ec578a12249559c2c42e627ca2aab938af2a47b1422a52aab10b4a89544ace36c71f22a4b37ba3681a1a9688dc352d207752487c9672740dea2f4a92cc57966f709b2561a7ac0c5497a7c8cf3e53659c9cfe46cf720495236a91ee1665b0cf54966af8dc3415e4d87555c464ef90cf5b89d2a55e3d4952a566222f922493a7e16e3e9bacd3703a290b40c55842abe172727e859531b638af434c72cc26cea24e8da6d6667aa5fa24e7ea6cab0da26dfb1b13d9389b13f4dabc6d8d8828ff9fd5e5abd18227436aac2697a304b69b08933cc14dabe367b830536a97ec344152d0ab88d164ef9060aa43e68ab14d94507ba2cb55f030498f655c9e461ecab8db1e9e7d))))))))
(br 88
(br 90
(br 84
(k 9 15 0x1fd1f3fc671022052e8394a8f24652852c6e229f24e2245293f7f99e3616d0b11e4fc6e06b711220d3ed308f5292e4499e33c53d4731a3ef64f89d96c2253fb28cf4fe831b8f8970cf295618da4e8f41c23e36d18889ba2a6b149a58cfa0c244782da3d9e1ad132d13e27c8f52835a3d120bac8d4ba7a3c2da259f1b8189723635a244492e5252591d95117aa8c4f8bd4451e23dea2349f3683e922671a67ba7e871469f1ee8f838889ea651c52eab1a67f8893f88d559474fca3d3c88bd49fa5a7b88112d7b9c69ea518e2072d2d857a591524e63c75f640ca3b1e468947b2c48e3e4191f4393e3f87f2be9b9f68f13f2b90d438fe4fd1740c81a1c819754e6367b98d1f23448869234463e222714798c5ea235317a0e6bd2e8b2bd41fcbabd9183a934478fe6512746eca46c7e7188cfd2e27c7f13f4b93e2228193f40e5a3f3f9940fd0332c96a365b38a3d4a9b)
(br 99
(k 7 13 0x3c879688fb2c857a95127b08aa466321d42cb02d90ea565884a5cf6559c44fd4b0719fc6d2e5793e09696caf52a3c2f4f547a5c9f3d841a843d87b18d1216c2d9c4449554a8f659572713e5292e0f6af44c2c20d4222acb1ed1e1ac36c6c42aac15e41c9196926522231b2be72849ed3ec5)
(br 104
(k 8 12 0x96a370325c8394a4b885c6cf73d8445067b69a7c27e6723c62a7e3647d3f27da61ea714baac8488da7c2fcfd061ad1b3ed1213991c6c3d51a42c258a4a43ecab96a373912d4fe767d9394fe368910a819eb099389fc451f27ea0a128507f4285b8fa25a6a317a46cba1fe8e12481a3679889030671fcf3112f4da2523e90d3c93c9f2366988f818677b9ec47c86a525ecfc9e6d9189fc8d11092889d52e17b3911f9196e7324617a4f9f8b78f9243d44baf68e5b8f513fb0a72bd11db0c0e468f4481c4b60e25b81a3d4a9b)
(k 9 14 0x244658c557a3ca325c5189fb4d5e890449cccb11a7b071272893da955e0be17c3e9ed5e8d08d20ec557a3d561f68907dabd121adeb270af44b4d47171254f50d91a6e9488352937212949094a6969bb154647c9b9fc27f1b24b2991abd36294b70e64191d4953d4a491a94f6af0cf8d87b578cf84867a0c895ba8d03030ba424919fe593d9032425b46c3586b8da8c484ca4082a96d1e7b2ae4e41c90a068da849081765240b3e068385840c52cb53f2be762bd078587ac543ca9636835b9613d48d87ab3d072229194b4dd027b81ca45848a99f4f8dce426f238188da161a839eb096287929e525399ec8d150ff444f73d8811fe7b0b23cc6e2a831294e4f6454919fe409ee9e049889fe4dd2142d027b9ea85a622b59047c0d2912446d4257ce67a4e4909ea5d93c8c48ce64890d3cadc9f81acf7269e47b9269213465868d342c3ccdc5d36c441259bc0d0d3ca95369f1a626d2d2e8e20ab4688d1c46393a3c1d52e51c6989f8d9ef233da6c9228441e4e8f11a284f62bc8f38a6c5593e11a93a3c834b893a3d5e2bc415379fc9c4bc6c9f93793835c9e37234d88d2bc9f1238b8489cc7f9f93f48cf69b699667207d42a7c1ec8150a5c22a4b99f3d41c2acfa50502f59391a8f27e0754ba3e8e0ea8f0fa46c9539918328fb2d494ba9b848af25c4dc8ac9d1e0933f23e361ec491c42d85b388974de728fa384fc929cc6d0d09631ac21ee633888d18e728f91a6d12bd))))
(br 125
(br 99
(k 8 13 0x1271ec214fe3dcfcff0c59f84ec544baa442b15feab1111132d7f85092d214a1a3cfe4e222968ee215a33f266424a996bfd8aa312d484d13d9552952526641c54e218c0b747524a131a8c51e5a25d7a7b28e3d831a254252b2e4e2461127c99432c568e194a396d4b2d0cabd0658ac4423a891119fa9e5552d2768f152669c94796a94cacb54a3c4fd178a915446661ecfe29e40a0c8914a8f54853d06a162a161f28523c3fc8c5588f1c506519053da04479463da964eaf)
(br 104
(k 7 9 0x11162bfc8f11e9b24e4d9fc9988f548a3a3d2f1215ea233f4d93f17a8f11eab93a5c8da0a24c23e36a55496e4353f085979119fc6d8a594a547490c1423e467c9379fcb64ea312627e7f4d886a6e8b9fc90a3626f2d88cfd4624e90955416373f10590bfd2ed3)
(br 124
(k 7 10 0x13727f0d27e698654b54a27ea325e9fa5c5c84d9d556af26ed3aa84dabc2bc934dcfcd382c8414657c8e7e27a9cabe2e23c3f8554e28157d3c2f49332ec286840b4c9e93640d7d5f3f99c541dc1de0a96cbd4651c9696182cbd2e4cd47276a487796a8d1e22a828773ca5a8f0ee9d3f9154149ea9e14a3ecf6c29d27a456921266da7aac98ae55f27)
(k 9 15 0x89296deaf34c92c9c34ca5316928889298a5757c6c6988da8c51b4e9228cd3889212429ca8d5f1527e4fd5e24c5067e8babe2a2dc57b16362246513f57a6e12484894c441672416433f1175783f95f399dc55a646c329418a94a82ce4792664965f091263fd4614b574cd5eb715957c2c33d363f95e4fd1542546c51152be9e0c190a2b3b4cdfe12f5b4cc5662a328794b58a82a4e7ed33bc3415f318d89da7e65909314e6221d4c5a0857b04cf26f2128e91cfc4fc7f8fe832429fabeca750af9087f0fe2dabe1a88a9424d8267b165a2249b0ee0e29733d36236af44d544852e0fe57a2457a5e9733eaa6506590a946099ec58e84467ea3a5ca533d533fc908af33c46d4690d95119fd843f95e51d112bcb295e88cfd2e23d3f28c7f528444af32cfd9e9b9293b1468da6747133b38556668da3d4f1464b9a6ff33ef7410ca7fc841fc968ca34926a3a38909468f0934b95f0d46e464843b926a37f8932bc1fd3acb10ea31464b8975593a5d049a5caf998cb24cff3f82e9fe7724d4671a08438a3b2c6c50646928ff96d86233f11151849b4ca0a8dfe222a3478fe11f211fc9357c5e2aa90cf4d84b5219fbfc9b69822a9b99d1c456de48e432711e3b91b4cd372f153115999dda6ff01b549b6a6e36cf112938832255249c488db4724228f09929598accc2446d8d860c8d5990b3d3624c8ad6454973112674722a9295930642ff69cfd2e266ab0f620e469d1124bcee2a4aca22d39fa5c468ab54a3c9999e26667d250d3ba2e2421b5218db3ca4a12aca23339fa6c0db150b982c84388699532132c367e8ba4d5ebd))))
(br 104
(br 105
(k 8 12 0x1fe3fa7685a4c2a4ee9987b3e4b62f51f27e7f838cfe3e773688fa5a774e85f3e47c8be2427717cdb3f49aac3c8bd0e22e9dcda0ce6d20a898f88bbe4891293aa4a628934462e7b3fa6c25b07a789b25a7b1ac6292146e0a46d0b49272909fcad849d2d5b35836a4d5621446c46365f9f9072426d11b4291b2168a26d1b16e0a898fa8c838a390288c1d270d62fc8c359493d8bf1b9f8891dc49a426b46c1d53348424ce26d28ceeab1051d556234811d47e9b8f9532224991b484f642cfc3da129995b8d8655a4328713ad541ee7705909ddfe971564d92145c40a231b25a3fe421e6373f09351937233d87b032c847fc6cf6834b8329453ca0b27139155053e91148d0b42cb5f212e2d87b11b5196ccb5505b32d142da160b755535458da149192396a4e8d8932dcff90c15129f)
(k 9 14 0x11b0f72dacc2749e14b3347a6c9495218a9b2a63e314a94785f161359368f9387acdc359368f8485f0c52d90a225ea8f8da8c4251b4688496c849ac889eb1b54965237550d68dbd64e17a46deb3f47c555255e9337aa3d3624ea313a27cca478c718ea548c63c9e965b0a5c8e7e838c7af824d8e4fd2e4e6b0a53891a7b12397a3e4f94a93c6c444aa11f237a81ecb28f11e7152a6e5a9709b9f82967e9b4b8930923e4f29f0919f27949b1c5989313e6ba5a5c4f93f27cd61ac9b8f947cb435cfe76a31293e5465a491a3d2e3ca6e4e27c524f29b13f5b9496294946a8c28e8927d2393a5e360fe63a4c3f8f29f14b2da363da5c5a42f5024a622494b893534499c52511ba4c44f29b7bc1427e8d26c3da7c4791a1ec6d4d99e364cc99a368d075908753d66617b3f4be369b25a7a8751952d908a0dee36a925e5955f8f8a3a668d2227547849d9492a5b3920a7ac8ce3274b84b99491bd4a28719693f41e4a24c8d8284fc8c46be5eb2708d0da939fa5a11f238d8933d43ecb612c551827cb449c9c4993f0b2223fd261965a7aaa44452d4f8ff49b158eab))
(br 62
(br 105
(k 9 14 0x17cff1fc2673f3bc342457222a90c5c90cfdfebd29e3fbe4304ee7c83e5223f9dc48a052654adc10733bfc9e8aaa060e5f8b8399222457a3697e7e27493266908db1f0da99a424cd21839331b5219fbfceeab08941e8a5cc88bfd1f8a90523f15099bfd1f8a8acd552d50436c167e7786888c6c4dcca409571f0779fbfd520ab2aa6b8bcfdf2a30f2548da2a54645e429992128c65a22829b50e2f50322291c5c369554b582778f86d22222ec13bc341de668bbe4928c12250586af4fe9b04dccd218a9214e68a137111418aa0a81868869fc4d9266d24b21818849129b172935e877234892229b5492310ba2c9c5164e90c5c32c9b8aa5a24c9baaccdf2af1028290b505058da424849ba37090ca4850289a6890d643cc450529228c82c86727b1364e5213290540a267e121aa98a828a992d844252d51a4f4f06d88a6c214f24cd259ccf646274792a492a9aa29b4435967f054cfc8dc5e9a4e4a94eccc868ab54a8c928ab3fe67218a88294585c9c93a4296a2b332723c921aac5df29f)
(k 9 13 0xa312284c0c7aa2af90fe20546b30fe4d8b946d5ebd11b5787f59811f1b3fe2a9296c2d8ff359338dbd54627e819fc94abd96a91365193e274ff598b326c735e849c9c59a0f0b6394309f7a97219ea38dc9c7a881abc9f8da6c32c854564ec79189f31c4f566850c78589f31e9e27cb32f5214dc9426d7a4f98ef59ba842f4a91dc5498a85a7c62a1a42d7a1b5522a45063e9b5999e361f32711e4fa6cc51557c85062a9299d2236aa5ee236849f2c513750622282678f84fc8dea454f996aa5462f4931f31102da050d2f4a98ad04518f92f4a999a4218a4d91a81136bd11ea98b933484a34fc8d5e54c428f22f9232047aa4d5f2720e7c8814f89357c2c4890e4b5fe578a320e5d4faa41966d2153e1b5153e526c563aac2e493a3739ae93940848bdc2dd231ba48b726cf78687f0f75ca457a4550b12640a2b27638f71fc5ca72a3236136911fe7e5caf44dc348da0e85a4ec71668390b2dc9396f075cc864a48ccf3dc5048dd252246caf9caf4515399388123e93a4deef922a2aca38d929246794e43d956f993b1e9f05))
(br 132
(k 9 14 0xf64dabc51bd4578897aaa44291b7aacc5988f24aaf4daf4328a4a831b8aa4a628a94dd1b7a83d5128f0f54950236abd370317a5998e1129f2ce9618f278d91b7a859bd486966454f54967ebd4d94320eafaa45e851cfd53548a906b32a253e275674b07524299975525984ce4a655e90d91a6c51e4263c2e5a9725224d3e27566495535e862a4e9315f4bd270b6387b32dfe1eb431668d8854945e93ef53dc9c63b1445c428f7034f966494c53d4892cd8f0b10313f32af64a40c2ea7c338babd7a98a9b9b881abc4f9666598f4311b4291b31e2a1ed1b7ac9c1b53e0dacb63b142bc7f455251b6061fccf5e9664fa6e46a1102599175e885936bd0f7598f726d0b5e94c7f8be4f838a6d5f7b3692d32c38abc1ea8148d5f170971c536246af62c3404b995373f9288d428af25c8f7aaf66615e7149438a148589724aaf4d86d25d52650ca5488f38bd6420854fb1432aa54619459bd40ce51a0ccaa909724cca3a89722a9322893115ea711961b5427a90e1b526c563aac26c2526d205370326ebd12e5193345d234dc34fe24a650898d972bd27a2e499c6e2b17236496530308926e4652d3348e2f0d5789322aa132c6584bcccef0d1262acee65aa41dd174991b54d2ebd7f8c131446e1a49e066510d3fd0a3fccb3d0c13a90d22eff428cb3287fa158a771fe4542e8ca429ec24cff3b881299b69e194859ea84194f653491c945d369829b0cb5364246e1a4354d25ac13a90d42891a66ff2b6998a71b8aa253ed3)
(br 139
(k 9 14 0xf594c9c4d9721372511e57bd653030bd23d3651899a6d5f1b27a4698a93927948c728dfe2bcf6252af1156289393b1d9624a62c0d274d8c515e4cd3e9b8d83d9253d4c54d89f85c0c31e171b9ba84216a13158e127151214988f26c8d99c8d5e4445e95e7f945314a7c5623410c599c8e3609b315473fe8291c6c24d8a21662a1d42c70932062a484b91eb2711599a3646af22aac4e9421fe770be8f9fe8d0cb2f4be91102a15583ba46ab222a12755e4cca0b143fc812d84096e82454852891532a243f91b3fc8942a853e13e2f4fe9384f266af46c8c40cfe8106d5786d4f929515153fc45362ac9f0d6328ee931262f4910ee9355ae4102774e88aa35561029d4393d242488da6511aa09fe774988a9e5414fb2c16d3e485561272192843b2c3caae2aa1038a523c9f293288a911af914232949564e27936813f5fa29e48d60a6c8ad3)
(k 9 13 0x172bd236a915d2dcc5948af5c8cf2cc5299e8f54c0c4d85857a9b7b89f99ea98d8c717a63ce44d92646d0d31e4603f9967ea9a6e22a996a5c25cda4dcff4a4fe136f746d7a17294c8c3f9664fcde06137379092746c59c2c91b2d8ea10fe4e4b948894a6dee8d9614dcff54cb946d7a26cf7868af136529267fa5c7f96eb990893296cb1973922252ccb49ae41b50624cf2c50cb5292749c2d8f05046a44b249d1b18af74091b13662bdcaf36836dac7b8b1bde8212e6596c4424c47c44af7ba3723548f711a237234d97248c911b5533f5e83cb143ca6c4452e599418aa46a986857a4cff13a8d95f592a64249c7925f0b0f2c50af49907b59410cb2d888af91aa58eab0b72855e55936444ff4b8236949b542af11f4fe529b81869164949b49c9230d065286b3214f8971429f26c1429741eb2918770ee9f2369da5dff3911a4889d5784ee2210aab4edff3f4bae57a15e559370713e488af469b41373f88a5d52d3)))))))
(br 94
(br 84
(br 90
(k 9 14 0x4e4234cf9cc543f9233694a1fe7f4b99f2516e4b8755291267cb4113217e8a50fa971b44b8da7f2164688da3cb72ba267225c4d91e6d928e423ce21c4897f833d1e71116895b82deaa6511a36c94722769b8fe7ea3ca1116107939a66d1fd1e71116a8863b2c5ba2eaa8940c74388cf7e92748c48e93332373b4be2a3f4448657e88b26c15cda2aa3c47aace3558e844dd441ccf3e85ba3513611127196827cfa27c9723cab46863a7ea991a8f22d026b0c73fe5a31e469b9fc8393f7da6ecf92dc49394754e6627e7eae899a7e5093f38c7448e7f15a884de369f12e67bf51509f91bd51da492334c919fccf9c87f95620d8f0711e22c7f32a9426d073e95323a4fcfc8593e6b1fcca971073eb3e5b111164f91e2ac9f16e8b0fa408e288a3e9e20d7e085a7c6f3e91a6b0492fc9a44481329d52e23c08d47d8c718a88d92e491fa8f1c6b66f0cb4b8cb47a044b86f18d3624e6f12f2d8e2632351f2308f65835a3da61c49bcfd16b7448891c440a3c8da6e4793744add9f41)
(br 122
(k 7 12 0x93a0663a7e9327246e9a89111379114987f24c8b4fb044f9269708b99e364598e4b88b49df2ab1377ca4a848974bc99be49f5587f9568da7d4224c6b46c999f223e2eab206cb46c8c2744e92e652364a0da8d848339b44eabc48b1d56102919b4974dafc22327455214591b49c36c8d21848912228a848d1e6b81da450893b2c864a2368d42c499fe9f4fc8dd4c46a7e306a71124223cab8abe666d3)
(br 146
(k 9 15 0x20c4f91e49b4c4fe5aa0863d069eab1564f8eea111e488229c506bf24652d0b5f8f722c41b1d5606ba9a3da631c31d072311a34afc88b4c1ae6620d8eab1ac1c17e3bcfd564dd3617e9b08ea057e698f734d568f17e9f1564f9233ec99b4d1e8d3586593723136bf3f89b1eeab050b1ca640cca2ad372315efb08f27e6e0ef3f7fb4d266d11e48855c7cff2826f22291a0e9f3e84451f3317efd1564cc9691933889ff3f4681bd1e45971484ff3b9a4814e89b09f1be2291b2cfe1dc104de3f440cfec26549a5c12145d843ea4640a6d2e29e83a2ca9a369b5093f04fdfa65b0a2c51e36204a1242659fa6df6204f71031b5fb3c4193f4d8c70d265968f748c20d167ba476924e3dcda99a4263d5420cd22bcf731ce32d558654b4a5a7e4b4ee0c735a3c8324c8b32d842052e205169b7d89123c40cf7408259c4813fa6c3fa0d7ea5)
(br 138
(k 9 15 0x11d3e48e94f7caac8ba6645c9fa2f338e9174cdf2d307253c8f2bccf4fd024cdf2fb063b2d1218c3a9024ecfd3626c99a2c999faaf31c7ea7e14d1e2758e27e931133357a0c4e8f99395e1149d9f99e977d88324c8b26c91a2491a4e8f27e24e8fa7f613b83a93a974d91f0b6af27c93a7e8f44ccda6204419d45788a7112e7713f4ba6d561d42e8ea911f667a044d8fb1bd234787e7122e1d44d378fb1be8e1077b34e465ba257f410758682bd3f4991e5597f3322c7c89fd04f986bece2092639d47c97484afc4349f3e666d327e8e8c77cbed1220c1261a7f91e63a5c5061a7f91ed306b9f8af25d3f9989125d8eab3ecb4459274cc46cff44d245046a609fa5445988cfdf613369c6c4587ecfdf61b62eb9aa8608b93fd97231123599e2be66fb1727f85b47b4c1ac9799aacfa8d1964fd365591b4fd0334d165a53f29b491124dc8c4793ed32fe66536122249b2fc4997e4fb4e2e33c88a928d5944ed315249b1d7d89b2fc3b97eb917eab089136cf4893f25c9fa2ed3999fb1b156498ee5f85d44b1e82a1)
(k 9 16 0xfd7dc3433c8925e3a7e9948d08933ce216f1b2fccf25dfb410893e45f99e4495cba18e9326c55a2c3ed8e893887d13e46cfb4587fcfd2e6560cb408926e37417d97e1f6fd484f926625ccf7ed061a1a67d9dcbf06d25c927ea6c418ee5fae44b97e46cc10af408e663bf5f6890b74592615e8933d3622c7ca4c9b6997e26c9322d56718e831df2931f2699568b0571ce661cdf63ed8e89182638c72ad3b15663d3e9a434ab31df27d9683e6ae63cb440d273f91d46d2748d8e25ccf7ed0491846e777129a60be65a34d231f2b716e3e5267127efd304c22372d2368192f90d35411129192f1d12e5591d69be4df3319e8e846e9b3341cc133c24e669796883c84fd5591d0f9476672169a2c508fd5588f2068da6d7e06d49c75a71724224e8da249324e48e6646d9e718e94724c8933c34b046998ef99692f15331e173123657a7e4b82dd171b67d04448934b8b767c75fafb32d5413650c4e99ec1459965a11e8b916919940e31d99d541166515e639c6672d5587ec748e87196c446111e4dc5d7e1832106598bf4194c77ea6693c74908c18ed544884fcff32a0c328d2489dd2e13a44a0d5e266c10f92ea251663cb5f6a5)))))
(br 92
(br 105
(k 8 12 0x22a328ee4fd2e1ed7e9322e1967e24b3f3fcee112fb4785d24a42a4c46da24cd3b46cde4fdf68f5f834a3e1a5fe1dd2637ccc1a62a8286992c852e1bcfb02fc54ea24317398613ba4c485f2475254160e484a09f22891b338aa2d6e9d12245890cfc9511a47a14909fa2347d27a859988d2669568a5c4fca6415a291358b4a668d15522e6690a3c1bc8f9ea44ea47c1225f8bc8c3bc543b9a2971274ce9ef916e25cee25cd62b87322c68a44bf3f49aac999334785b246494a837a551228e7b0f7230e6b72662aa929ee426f4e85b05f3a8fa3291216d1e42ccc44a0a47525117aaa7e7b32c844fd174687b1bcca44bf526af)
(k 9 14 0x50495594a0d5515126659168aa84fb0fb3452e5088b4e9414e4d12d84e95d49d058e41c49becd190c145987b32c8b5084851248a7c2251668a5c6392e45a860a7d98c22cc7aaa4a22d1b2bd5631c97112328f6af7d89331c8da1297103485263dabd7e28ec7093408937dabc4e9161f72157c9c5999f1b82c2c8a9ee22c91b464e81891cf42ad0a1ef698ea73551f71513e27c7baacd72536842d9493a365447da14498ed542bc57d3c9fc264649c57cfdf71515e15e49d04923dd279cc16ae26e7d859a763648cbf818659573f7bc9433d163386b33e364e5ef051ee93a2e2fe0648c8dc5c3dd07559f482a2c5592e5fbee7f154889f22a92a7497093919f6af2ac2467ca4d5e4fd5555a1491a4a8ab2e668d045636731128b4f8730909228d9bd1705049d3337a2516fb2fd3a244489cc11f2746d22908a0c56668b55820f2590c14498cf22516fb09fc8d5513f46c566690816c618a8cb330cb2149aad5eb710a4a8849269732865255a253d42126952148d126a11337baac4687b4a83da4d4255cdc428c72bcde284c268d557e1cc8b25c214814b916498814449346cfc5fa8429e8b4a86545c4951b3f49845a548ba7e9344abdf6fd))
(br 68
(br 90
(k 9 15 0x2ccaf25c4bc2cd32dc11d9b86fa9da65a20686dc67aa492f26f1dac893a069fcdc45d0391a7f1ba0a6c3d863a94529ecfe469a6116a55b89714181aa69f84ce1a6340cb648c578df1b5993d16f2d4766e9b24d848e8573fe5a22d5e16e46d5f1d15f2d15e3fa0496b1c8e857c9d433da3d4a4b51d20a8aa5a5563a4551d48e828f0f78e9033de830d1214b5151ef1d478d33de1a11a672bc469bc5b9cc338b631a3c11a39a396e578dd2411f212431b82812d1e40d3f2bc6e2a27e9b9ec91d047bcbe1a5849fc353726693aa31b8ed65367123615c8f5b642565550f7492d25b613418687518c28f2116f1b4d95c52891c3457c6d367b2128d96e52c2e7a26c48d36630a9add36571234d94a7b21a63a125b94b0b11b31e4642d6f4196863a9449cb342cc69712e49cf79b9033de1a48ca517eb78da6e3a8525e4ed2f4de421f64866e9b13b14a4fd3737909eca59f61bc8115e4d95c26ccf8d98e579ee428acbeb220463a9431d4a49d2f4cd2f59133a99338d98efb09731c9fa671bac8b32bc999f6974096f551025b881a4822cca63a94971ee8da7e9baccde3a4dc47c9c38a6f1b26623e4f4719e4749ba671bad899c348188b2ce931b31e2a6f0ce3f832a3cb35087320d5e1671b42ccb4ba044cd2711b9fcdd36b7a0bf434caf49cca49cd3478d37f85796e731945b95c4d96e18da68f8d98e0c70b11e5793631d2746cde570af46ce627e8da2e9b47a347225caf15e730b72b93f45d5f1b12eff0af93b1ca23f437a6c5095e46cd34dd36570af26ed38b8c7919099383395e9b15ed38d9eeb222caf136d3069d4d1f2719e0de9b25caf2d8b749cd347c6e0a0e249d8e9ba373f0a7c6e2b17084a3e4e8dd4c69aa646c9667c368339)
(br 130
(k 7 12 0x7b9a69b1a69f05b96a72af1ee27eff8a9373e44fd4e4e5245ba17398da2c2762a1661bd3a9bc7dee16b44c8b4e91ef9102205162ccdf539385b1a6379495ba4637410ff8a84ebe64e4dc5b9a7498d89b10b26d16a5127459a6b709b978a5136cf0d386a4e7eaf90bec4788f8e8a8d26360b38fa37417b9510918dd2486da65a08ec6d6e9b0ca22d1ea501fcb7ac9948f458491945d2b2c169a7e42d1)
(br 125
(k 8 12 0x2a68ba6c6791e242999274ce3a7c9bd3a8b2362167cd56421f3338ab4c13669afc7e9a68f8d9fe3f58ea12424fcca1fb3f8a82de428bd54908b799c553a25f210f99fccd0b266b727e8bb4c97933a0bf61a19e99a6d2727e4fe9a8b933acb4c8b9064cd16b71599fa662ab599792f0ee45d25171033fa0bf6360f696c9cfd42d8eaf04848eccd1e9b08f9388e9f26f99adc4dcca1951efd4582dd0cb742c32bf55e0c7273f47ea16af23a8590b7ea2d8ea5)
(k 9 15 0x26e04f9fcce36732cc3fa7c45d338a9ea9d11e424a093f84d5c4fd174dcce36af0cb4693642c9b52485be41bd36af9688b18e9311a319366f0b3468b34d87f0cb24a3459a6cdf23a088d99727234235669b02da7cb3a59166589d23d3685cb61211b230923fc96a831b2750a7aacda2971364589ba2ccb10354c9f9ba6e6626c7e98e40d1b4dcde2ea089b13e4da4e7ec6c658cb46bfc4589f54596939fac78a87f0ff1711e49d0b6394d4748ea6d0b29a8ebf66e8b529331371b11646a4e8590320690ccc8dc5c46e9b094d845ce50922f417ecddeaa108aa6d3a6395e0e657a6c9bbf63616c5293e6b09216e731fea63dc9d2bd1a9b9991546c3fa341d49581875256364351b8aa6c1229b81873136918dadc639ee578af2cca18dbf68225af746c5bc5428636fd0858184da150d8d8c746e2a46dfb1708531d3e5790b4990d4b51511b2bc9d8ad047ea2b594dcccc209f8dbf44fadc8d93b0b2366790d594c29b16e4b61631d1b185fa950f646d1a21a4ed7d365bc56120fd4b9d44f92d2462de373d4da140678da6d6e9516e8589b819ee25b033dcfea568afc859963f45063e90cb490bd43f6827cc5516063a9ccc4d927172367fc542f8fe7f8a9c251ef5509214244dc541be668ba7499a1227f2347e8226e2f0d03d4a396e928d42e665f481a36122543f51a9b8b90d4fca4a7e1bd3645cb733212fda0c6d5e4851725a45d21aaa74ff2430d24e90bd4485fe4ea1665a5c7a91e2126511f45a12f59b88b9948bc561b311ea48539141ac9d468a544cd0990bd6fa0929514d96a82853d6923f44e93645cb7338ac6d3ed3))))
(br 124
(k 8 14 0xab2fc49e2afb0c75f84cdee9b2dd56434f569855cf45bc55f6511ee2164e868d31a623d57277a8c73ec5bafc5b8e2ab8ad044e9561167baae2a8d04353ed325cfb1f63eaad0a434c70b724e7ba7e9b3e93f38aae2a34cb31a6b71232de7eab4a855ccc5f87163bed4b2d0ab388f524e9b0d34f8f755d3cfa1344f9567d1c5164544dc843b937277dc143d482a6c30a553e2661fd4a9b045b4e669f328fb3dc24437a553ed386897136328e3051164cc954fb4c34d6efb4eb045f82db4c8b1fc69917334f9051ee9f3987b9a69f23a1ac7f96a0aa547842d0a9f12e5f9054d9a6f78681665a973ec7bafc96a2e8ea46d34e8954144b916234da3d666282f54b50548c9d56d1)
(br 132
(k 8 12 0x12a4dc5493936468ff2765a972364e89b2550d57bec1948d25a46cde2352d30a553ed30a25f9a64684dd0a1027f2353abf11a26c8d91a5a975988d9cc468932765a971237b92ebf07b32a5a24e91da491cb50a25cc146b4d3e1fa49d237a93327e9392a34458fd1fa6b4ba5425d369d558358b33fa7c24a429ae4659a6c1ed1d3fcfe3aa5c11a479ad564ba056ad10f6235564dd361bcff4590b266929ea8d2064ce7e1ed23505ea4cd2192a6d3a34cf50ca5f93f484fd9296b1a68f3f4a0cfdeb371154848ac5da6ff1fa27cbf85b1d2613f54d369710224a2ea6e367f89b216f59ba2c45a16b567822ed340d4c4592d2be4fc8d96c708b3290b5f96a57481d3481d664a24e90a2efd4fc91a3deb3711d455253051665bfcfea1)
(br 52
(k 9 13 0x8d0b734d2b2d166454bf3d557411167d9a7051a64b8af27d1ac117e10297598d30b748e36475fe8d1a7054f85bc6c51cb74592f273f48e92a7aa5a82b4d56d10fd5591625c93a2d9e11669bfc22d1e7f98ea5414fea10d345a2e2fcd32ac8b45eca09a5312abf23e91bd68234cf7083b4d566f1a638a2e0a25cd313e5293b05608599bc9398f171153d6822352742e0a8b22e45b4c59865bfcfa127a99eccb37849d0782d4d372ca82bfc52a2a82b1d167f1ee1ed2e2ce36205372431b2ca82bfd16cf50ce4558b75f9f6495a60e25311b5b9a67eafe821fc5988b83c9cd3828fb13ed32427dc15823ed0516ebf07f8292eb307ba4e7f828869418d9d47f69a7c1231b5ba4e245274cc4ac85a60d6977eaada218e8b33c20e8b4e88da6e8b67c9c24f5324a8bcdcf63fcc70ca7acdd1620f05659fc9287722c48516971168f4e8f50967fc95153fb4d4359)
(k 9 16 0xf711b7a87baae2a8d22a52cb44f93f31d567dc148aa5a829153f50246d271a6bf1669b0cf8dcf449cce48dee3f63715acad425c4fb4e5ac111b2d59e455171027ead4fea113e5993611a969f45064ab34b86f5f8950fb15053a0c94a0bd55613e7d0fa95123a0c9488a82f56984f9bc598839bc8d34d3e15d07559f60a42cfd18e338978dc9c83a7e4db4c8db3d6a3fc63a4c8154ca99a759236a9d041a73f9b84bb4dfe63863a4c7fa7cfe1371b679f42751b9094149cfd6389b2cc92883a6e4e7f1ee93a36cfa99bc3f50b63873698c70eed34e90b1ec9b07b4db4cff1712eb55091b136f7236b509127636ab093a089b13655d047b40a5c2049525c9124c504e29d55891d053ed36885f9564551a69ccc31d234b88d5589f69ab226ccf1564f9366f2367b94e0b2509b23446a755646d7e27da71709b27e2a26e4e698469fa85a5cc718e33c9c48c37a47514d89b27e4e296171b1074fd56d335859c6d9eb504ea7da6c113f54cfe2375333ca99fcde31cd313626da67f8b93f3fcc7083c164f53236cf5aa842368527ca55f96a2d5275583da44851568d4b89b0acad4f548aada626c5a87b69a7cfe1eebf24eab11b48d3ed34eb44b339)))))))
(br 82
(br 104
(k 9 16 0x49c7494c0c0b69d3fd66f716e13ef75993311e4453e6b51c6c1369d60a5c15285b1d268f91d08b4fccb1112f1f48e4e44446c7e36ab0ca2a49b4b8548d35516e5113b349524ed6e655190b6391f122a286b4b88547d1151a348f91f13685a1512475292531f5491d56490ca4d3558d92548c1ec9b236771b1263e5371f07f6291a23553117b84098e9ea1a7c88131e17691514495231ca911b2eca6162528f31cd27cd544a58a1a51d548fe8592623ac52dd466523a408f94ea6e2a4f9a29498d94594a3606bf1464588b5b89d3fc34995826388bbe45b9833d0ca60c764e12f8e91b4905b98a54ce4d7118dbec4487bc96528e8c743442d8e894284de8b1b3de22035c94b32928a51525948c723c658eaa485a5246e3a8981ad44d96e17e559a52e26cb75190b6388faac156695d4ba5149f1a62213b34a8d832911e8911fba98218f518e893214c1a2be64e13b628c5a49a42ccc19387511a615ba1662ca42dca39da3e26c46ade92898d925224f9083609662ce4e1751130537297bc141948f1464baac85b1cd64e8ab628bf46d1d4143157ec71272dcd662aacd211ba6a72bf2744756a4151b4757e8f07b42d7ec74495711bb89944851e8d86b1fc9325d8e1ad566902eb1eae216939ac349c4cb1d11a27849b1eae116c5116419ac93093388fb349fccb11548bf2ac5594f418f71b0bf2ac81a369b0bf2ae66b72e85fc0ca3a9e1fd33a99a6222744b87b5f995836d0fe4b8b52ad8ea6832a5d822d5ee81d0c54e0a1066b1fc9ca256a31cc14b95355c9c939538d8ab2fd8e81c2e5207f519947d92e9d2cc4788b1f6a332adc3f93611135a3c4da169d81afcab17e55b1df32d)
(br 125
(k 9 16 0xc11423fd828b0a35f95e2dc4155932b05166917e578810fe7ea3c0afafc752f4799e7fad41bd3a4751e9b9feb745a24285563f889519110fd62a848d9fec116e894591b1392368ad34acbf5128157c5c5b949146bf62a163160a4fc5f96e0f6bf62c6eb20f642d17055245192e1dc83195166912e25493578fd459e58210a8b146bf1464cd1b45adc22e1645d1b7eabd130d1273d8d210588a72969ed8a2fe16087559391dd4f45b154222c8e9154b48b9fcf6af15e23c42abe3b270a6abc6595eb53d857c9d378ebf4262939ed5f0b44b1c2be36938652fcb52bc1472d17f1b2bcca5a9c457bf4c19092724ccb0ab93a36af8b896a8c53d274cd1ecb6389fcc51d051a3cab3fd1a2362e4758f1516a54e5a2fd1b1b88aa43fa7e24d3f22e9fa8d7e1fc4d97e9d6092d08f54b2d8e4155e28c25a7f27582126a35fcfc559463f8478cb11f11a7a2d6e25c7f1369d60ccc1175f99899d7c99b167e4fd398babc08f65994a7cb55248d3362b1e2a2ac4288f063329fe5ab709b03fd3e8a774eb04419122244551b61478519dc204f6894e9494f54f55abc0f28957b1e4ef9)
(br 90
(k 9 13 0xbf8698e5985ba0c71819967907ea7c8d13e40cc75fc2cd6117032cd9e59136598cb6384088b32bf4818b37f8819ecb34098e793f842cb242e068b13e40e167facd9ea113740c949379c88ecddfb2120657c34ca4748ed253740c2d89b2dcfd9bc34584fd8ec851e598b322e5196645cf6af1ee90b2c2be9242eb3031426592f1ec8ba1b0b57ce48191d4a596285039bbf5020af7ea2c0b68f93b2c358854589fbf5971d10e5799645c2c24f59428cb9c9fa4754349cfda79ed8e8912740a5a0a338a048f31c5a6761363f9fa8652e8a96996060654b9d46b1fe3dd554798e89659214348d93f4e52526c7c2fc9b92832d2dfb0309b3f4ea20c8b25c8f358fd44b2e521367520e20d7e9125a1370d8e89b40cc7859c494a4a8688dcfe3a26c63a070b13641a7ca2c766e10608fa7a6e3f8e93f3f11626cfe4789b20d3f039699622a9)
(br 139
(k 8 11 0x4da530314657c54445464cd5f1b18a3f8909ed5e7f8af8d8cb6389b2068dacc44b1e6ea118e0caa331dfa11b112863616e31d8a6915e8d15e3791e2bd1aa924214f38b1caf8abe646ab1361f2a5c549fa96fd518934850b21a0ff4b485027b0c54088f54aad5e2bca12a42147b57c2c62953150af4489342cab50bf58e0c550b1ca5aaa998aa9ee16af8d87f2748594b42cfec709d1527cd44fd35a8c274c735848b1c9b8ba6585a4c9b8f9518428f24ea249e3e4791f29d3fa6e06bf)
(k 9 14 0x18303434f91113e64e8db1d3711543462a7f2d549f2ab102a9a921361a506c18691f4542156e57c9c93b05f30508f196c75490d094a3b2145aa445be426d5222a9b7ca758231c6592981826e6e3149b4ec752d13b157ca364640c1fb2194abc38a4665b1d422bc8b434508a13888b62b1c31e2243488a429f98f1d9193f4842eca437d3430c465aa907bc451f29e86a7b232790d28a7b8f731e4711329222bcc78a863a465af95587f12655abc305529483caa622137533f849b055f0d0a9359378590b49889102792a537032162a556c722a456069089ea5a691028698e7922aa28a9a6ca9aae5aa98891b222ab22260a6c9089b81adc86c2c9bbf652615fccc2ce4620eb3216c75588693eb731c2cac24860e0b36141ca6b382846c0c18af7869694b505908b4ca6066907f3161a6391b42cb30c785a4c6b819e57e244fd25222dfe7f0af2fcd32110246c2057f37ac84dafe530307f24cf2314fd42e52c75090d444c727e6388d94d0346c8c4d93f26e3e31cf78883293631d1b29cfe460a628cd235cfc1ddff2109128c35a367f1196aac2354621c3fa54715984fc0d362373f11b5193703948f72bd111ef294848887159b1c4886b3288d8a8951c5660b63fc45294dc0cde1369725b1b23623556af25a88b1c234fe1c56616c949fd370329afd5325)))))
(br 85
(br 124
(k 9 15 0x53e464fe0ea912a4eb443ed5e3d5a62dcd347d053d53a414f5049cb50563c2c9b266b734d2210a8b20aaf10ab706595f17a6b4d721231a693aa923969d431cd36594d9699499a2ef554c8426d61054a8d26fb18f4f918c71967a82d98ea9578cb3d58a116af15262b1d27419781dd4645cfe3e1a69323431ca343916469394bd3f49aa49f98e699ac7a8c713f4bce2afad8c734cd631cd3136af49851cfe3e818b91f18e91096aa58e53c54cfda66b246888a1a4e5e8fa5c2dcc52367ea78af15ed31f73f0af7dd3e221dc9b137238f8af314d37aa0667151a61c43e9f63d62e93578954744e5a7454544e4fb0504d1f60b1f11a4a5536993391a0a2bca34ccc7a0bd53a1b41f6827dd141963a8accc2166f1f68a455113d666d328a99a2c505057ab1d8a27d170be8b23e7a926b70fa53cf538b1d22227413ecd311a699135ce82af0579d682315a71107157a3e1173734e231d22e7d911a28248e31f15e1d4e259c468315063d3e2a47cfb53d2a3ec919c457a9f113acb454da648ce248ca793ed318f2d3e896ce4969c411ec59bc45168bbd552093b0abca084982c7ca791e4155e14fa0c163e850d399a2a29f37a288d08e4f9d54f0a622ccb15a0c4572314a2a3ab2a4c2460b1f13a1ad2b2d0714e50245d1f49a462456ef508e88b34e8ac54683c88b1e683454b52b1168c9c2758a5c95210ab9a28d326c54afd221d4653158e2228fb1462ae4a927a4da449198ac711124e81a29114898f4f3e8498b9246228d34ca90de0db1f4089888d40d0622c54589194588a349b14d88a5a1d465aaaa43788f88b4c65832c8d418f88d0ca69a82b90658ea9aa988b1666f7)
(br 130
(k 8 11 0x5b85acfc36d3c9b69c348d9ee49c7ac6c4da1af79289b08d35a5c83936f75a8ff41cf545acc499ea3489341cf5236bf85b1c2428b24e4dbdd6615c37a4c59a0f0b07dce448cbb498a849e728aa2e0e3fcfb22cdac563a845a96e2dcd3102c53de1a10a8b2bc45adcd390ae493a363691b16529518c734d1b253270b38d894ace4f1f11b4d896b1e166984face4e6b0699a6422ce4e934880d6f54464e08135bd430c46361a6912365b2911118a69d263647cf511b1123f59939e56a2dc8fb4c34e231b24a41c23526978f87988c9d72d1)
(br 136
(br 104
(k 7 12 0x8b0b53aa5e3f3f07e409664b8469ac750a93a96ab3a08794764618e952d44ba365b27097469ea50493c8d2a08d59d0493c8d6a282691fa5b9e523266a2ae45366e2ce8291aa44b826c8d3c9534159a46b53a93906d9ba833f48d8b1b11a3a84688d48d3f49994a29d5725a5390daa96291b23a469b427e7b4d93f4793f468811d53f2306b4793f96c1d6ad3)
(k 9 17 0x22c25449a2e7efd0f545a47270812556a2557e3f48d2d4d71b0b54093ed30b59f827d365ba162fcd2758d9ee102b569c34a096a7e9161ea5f27e4e45c1fb493ad045063e4f9feb58d846a1b250fd26e52b57bacc3c8ea4b4d21e49f26ebf85b1c2663ed414cd16505471506d254d21a73940bf58a4fc45a4af7598454d22fdfa85a4c22d392c9393684fc55291fa8ace50202ea0495a0a5b150afa797f2341cd2c563a8491a824588d5a8af49c99937368d71b1451ae3611a958aadc8d845a04579168d8ab1412662a046d9bbf447ee6469263a87b41cb53151540b4e2e2d43aadc5a9eec51f65abf45a93f3a842cc4a0cfceed386ae44fa82204328f26908f91a7c7e91e11b2ea3e9e1d57f418b88ead42d4c52e8eb410792d646968268fa4a8e2399d462976834f0ba1d4ae8e88324c8b3493e651f61fa872eafe7e23af708d16b1d9fb4c03e9acb52e8ea9f16a8d9fcb60e22f1b3dcc70f79298a4d88d3283f5acfc638b59f8ea3d4d22bd3f46832cfcc70659fad63a4fd2718a7a8f55ac6c4767ef74fc8c4fe2a23636fb0530a65d2367e18b3f998c511b158b89f23c4793e46cfd6ad33687dcfcc72d46393f5a974929f65aa347a845cfcca930e25048b3ee7e6390726d6a754b9252d47ea2c2d67e5048b37c9c8b87f97e75a08a0c7cff5ac6c24e969764a1d495a096ac707f97e7517e95a082e9072fd1b3f9289b89ba0c7cff5abdd66a9))
(br 142
(k 8 14 0x2042053aaf09534c843f5161b4fd7bacc7eb1c4a846e2a83a2c953490241c8163b141a50951849c242de5a3f63e499e4359268f863c8cb7969a52a24f1f4e8918d72d5ab444a8953a91a126859ee853f502314d3868851fa811d64211659a4c7eb15422148d10a752849f8ee4550d485165987ea344bb4da293b28629a6126d38ba0457a7c7bacd961a7174344fda693b463eb90459fe49b14953491f4082bee68f849dce7f41126459a49f87157a3e8132899c5d3f5f8d308f69add233fc69a467f9a44fda6818393723e65827ed347b2d026b1fe28cf734e3e2555e26c8d659d4328ff63a4cda3fc691969d196838ee4d9a2750b9328ee1d5a2934b85f9a27516a8bc543f4b59f8c73dd7e8fd041752e1758e4b6367bbfd66a9)
(k 9 16 0x1152d54f0fd57994456667e9dcbf1fa5a8934b87e9dd162d5092263fe2a8da3e8b1225a91346dfaf7a4acc2e52a0ceaf47cf523e7a95f2340949292ff22c9ca122d572950fd578af65a3ea49ea812f8b93fc950d662a04f6236ff47cf559c5c25e4e46e9249dea2cd1b8f831636792a65ad12167e996146699966b0fda08fd2a65e85a4cca15e8fc2ca494657adc2be2ea2a1a68837c5cd1a6b4c8fbf52a34c49d3e0f72742cd323d966b5a8859fa912165bad4a949c5ba8c27d52c71a2d3054c24fd49e2e45e16930b734cba9d7a8c726663cc53f1eb230ba48deb270f534cda14db99eb173dbf58a494b516a9728a2be4a5a9b43f64a8496a4fd161fb252d5eeb3142579337a891ce4f59383da46af0b3a58549ae46f58d8cb3d459a4dfb1718a0da51c252646e3e41d2310769a2f090599acc5a59331ff3991c6dea2165982d9756a2cd6e6b2463d8d2c51669396b451a4342dca32467fb1d532d15268bd465a8a2ccc7969ea45d1b3d463a7e48cff1bc83936b54b8b559cb55247c246a92dcd390bd5a24918e8ba4245d215c91b34c63a7e31d2e244ff59cb48bbd5522429347cf568d3432c59cb4f54889332d720d3a2c7c4bb2c63a7e41c7726d2e136b559cb5525d0b58693f8b85fa4ccb3d56616a971968f9ea5057eb354bf4eb29)))))
(br 91
(br 130
(k 8 13 0x9f11637d045180ee59489728d45cfc2149d6090b2168b27d1227cb3122c113e5f88b3bae434ca32bcfa28c3ba45162bdf622d6a898dc348da7e858b93ecee2e566252912e489083a157246cb544c748f99e224b957c2d1630415e815cc94b54fc8427469a7c9b938af0a34dc9c93b4cfa2bd3f216d313a408c1242855c9431eb374887a86f44a74498718f9ea9110ab9a084fae49d2469f27458af34c459365189d2e4a289b316728157c9df6f909bc2c448b9608a0c2df28b9392712149d128b25a93c2da620c6b2ccc12e44883ab049145a2636182448917cc9c2358211af50aea4a15131b4d846ca44f8a3210fb7c8912768d949023ed732709116660a36525c88d44c6d46d1)
(br 124
(k 8 13 0x18a345ea2be2a2aa62a2b3311ed181a6c2e606cb1a22831f0fe498d141cdc22449a449d8b8c507940a549168a6e06bf15e09da7c5413b4f8aa3ca3023c81a7aa43ba762a7f116af9989d23cb28659693a7f10aa329e4488d4789b4e846d1572af93bec999214cc88c5c0ff034ce3a0ff038b87ac9d338adad16266818bf969ea9d12d9b84190b3d1a253d22f51123ed164e4b6669f24229e7d93a6627aaaa9e958babe1610a7aa7c9091d9994f4cd17a29174ce2a22b4f7aaa5960953053b1d4350b11f3726f2104ed3e671511e077a7a744091e8957c9df6d3)
(br 70
(k 9 14 0x6b46c8b32c24d168d88f1dd962d4d6d30a334cd634cb58d8d365a2428cd3358af26ea334e3629f1145b048d916cf11646c8dc248da4a84c8d46b30af32d1206b4da8c7a86b51c6d7e07ac9e529b32c2cca91acc5888a37a89b57c6e461125c8c18ec9c5189b28e2257c6df62a45c944255725f0889955247c934ab044990b578a965a25a71711216a96c6d0b1092d5129b5f8a9112812e428d9f1b9185f0a95c92ac16985991b60d244cd8259aa424da64ce46b98882d5021368116a425471b4aa248a9164f99e599022bc5b22d2ab90bf678a296a519fb1b1a65a9fb0b1156996acb44aa6822a4cf15296a6e4ddfa8916a47c67a8cb38d84dcfeb38585aa24c14dafc678b327ea3146cf8d85aa244ab05360fe9f24a7aa04598f544aa5972312a54895288be194956089528b17424b544b4e53031a61173587a9ae7f1b518d307acfe364a6069b08ba7e6b31652a3288146528b00d6772996a8c51488cccd651b4e0e46c9f40c930b5818e69b12d515412168dd3552d32521947a9acfb1eb1b548bf4b4fb34d1ba2a8d12062c6c8dc8eae699cc99bfc9993e4aae434ca2a6cf2594698fb34e374554869d149f5cc4425aa38d8a38189b06962a8e4605b4f9475509f2d8fe51a543285b8dd15a72960846cd6a306b0f5504d71b51afd66d1)
(k 9 15 0x2a4d1216890a319689206cfa08cf8582d8f535c8d3e810cf2cc7ac8c33d4659d06360b5a0c6c4a93a62a6c5063e2ce6f0b818a31668398234433a253650499c5c306ba306665acde17032465998227ca92ccde48d6a3054148da31b3aafc2162253f453289190b839fa11f8ba070ba69bcd14a94142451b45ea19685a256a1a42563665a7c6895232cd225499aa4d185c1c22d520ff45a8cd25351f2fcaf85821299c84d1a6c2ccb1024eccb9fa2d3e8908b54890a2ca9344d28584aa5b0b0891a283aac6d3ec13ab4c304894584351b57a252a68828dfe1fa8b57a24579fec133d5228c5c95268c6c153418b8a968c0d7e12a4349522d3a2548b51ae43889a3286b46d2a2560ea909322c3888b24d7355548fb1ad1b2532d1e52ac16990d1f69ba8cd11fa43916678cb44aa56a1126099e8b1334598222d9ea9041a252a33d52af1164a8ff549a22a44352145a24d132a8c0b3a0c2e0612a4eace361121131b4ab4546bf20e091b45469522a459174fd034aa757224cb0a9e83a55522aa75214aaa7582d334868a8c51c6c2da164dc0c2f88a8ca8b17e32a8c32a1a1fa658babd12fb216658479346522e81ae62a21457a549d2fb4c698658a8be22c93a069fb2c2428bbed46af44ad5031d13f4ccd15189f28c92aa4d1125345670b0b3489829b8184d966549bc4f8a3918b32e4a9a0c5c429524ab4636172679831b034a8e37170d26091b67aa446d82d17d8d11f6434d151ae4197233053e9108f838936087d9950224c9f1170710e28ad149879252654cd2d45b04eaa969822c9b3aa7c46d3e83b444fcca1066540832d03969d60e1028b67aa56b11))))
(br 103
(k 9 15 0x20a8b146bf082bed124092a41484ca542af17e3ed5e475422bc5794228440abe168b82ae42169728c7a9429f13eaf4084291b57a2cb92863a1eaa12e428caf3a902891025ca7e0ab50fb4155e44444c15821d457a056a2042fc1ee22b5416367ba7c0f6815a875205f62aea7c2e0aaf5cc349495e2125b2bd7218b2914628c889ee52af126b9508fd42ca125223612a35f85fa9242d29509729f02bb2788ae53e750a3449235ca345785d1ed3e5192788885885458f69f0f6af2127ea8e82815ac0c518224b65fa8e062844fd039298abf14240c2ba8546b51168d892c8cbf05b51ad6068d948fb2d49b234236122248d5a8af4dc8c5a91b51bfc609724dcff22d4222c91c0d1a2bdf6938e8f717e1fa8b7d814cea8b5ac6c4589ba2d4228d7e1ad1b2fc4b85346e6e8b5a857914628715797e750fd459a5f73f11623c9686591a8d6a2d57f0388aa422aa38d91b9f91b2e6062e4549730392a122545ca367fc947f9728dc447f925948918df1b2e49f9ee8dbfe828d11b40e4a9b925454f5a0a0542153032524a5422362ec0c8123553251020a98d9153d5027fa8d1b095f8f746c469368b2363fcfe5188d9ff219292105d4dc6c8dbfc3fa9226cf542e428145a844352157916b98288dd2485a84b9216a91460ff9090b2e9ed42244b94fc14889464882fd2245c45527512240d522a416d461bd5e898d9fe1292ec0d728d1ea1fb1ba492547e06284a0c0c81d0c83824abc9ca867a48d4b7ac9c8195f0b206579eafd9490b09e9eaa13c97254d062228c484fe5043dd4e4e85a860a815aacc57820516b32bc4592e1ed0b22a93a428b57ae60a153035f849a2aa90a9204b990abdf6f9)
(br 130
(k 9 14 0x31d42af2cc1a489908912261a2349d7cb0446d8a4fcc1182f9938f783ae412740982f95788d891b2e4ec75c8890f96094244abc4bdf242e3644460be64eb945d3c3147d22488a855e24e26dee5263691112509bd6603d99646e228162a16c74347b885d664ef95cd049087ba425925231936468f27d598409fe7f0fe5f95f2118a8597ec75091b28d0d18a32c934448193b1c204aa20617215cc942cc9b2689b3d4fa628c59c85b09b3fa1434c409fe42f52c88f1eab321a9b3c8409fc45b15420d6c74848d42c8a88b1ee7e83b1572b511b6998a126691742ea2449a228d60828cae7fa248d9fe8d03ca064e2967f2968d10d2da6dee26ca4a363691598910c542e367b9a6810de7f9022ea3e1fe8d20493a361fe7e5d7a96442cd38d88f5664e1fe9dab3252b2851a68396634cf7117b9e56a16c8b46c566370b02e98eb2918a38f8f725ca322c46b052616ca31828b88c9d72d1)
(br 124
(k 8 14 0xc545c8b344a913a49d46819eeb315260abc818d17b8cb8aae4658c12a65a196af13ab322ab9a08cb4b44e95e5c953413e8b945821696b32e5a2972067b835cfc8ab1c2a4c535a1611e7930537038b8c568afc32d0b2e90d4de2213685c9c4d9967bccc93a6685d3cde32d0b3e88ec9d0b24e081b5cce6f11459a240c4dc44cb8b84dc5cd119645888ccd064daa582217175f837a743eaa4658f61ec3dc9cde49cfa1127b26ccb8ba055ed3)
(br 136
(k 9 14 0x2068dc5cd12bc46ca32ce2e18aa368b0434582a92068d95e236d12d996b924a609721f48b18ecb5488dae43a91ac168925304d121a639a2a996a5c3f87faccc7498a962881acc1ee4a7aabc49606c510362ae40f71762c6c14f99b1596c79187e93f92ae4929254dacc3d8c14591b22dea30536c59ba847b91b638a98186b42c235829b1fa609420754191ac1549866614242cf25c9530309b5097254bde4a1522ccc14dc0c4d952234a9358a362c6e2e31c1d5522548d2a58b1b1fa62952f768afc41c7b9693f10383cb4628f74dc8d222925d5087b26c316072d1fa8587b62c6c4dbdc4d88162a8421662c6cf740b449226c7b8feb323c434c7204d64a9ec40a844da0e0fd8dbdd661faf73db44f21a32720f0b103af91548cd1939fa859ac86a2a1ee6e434a3103ad9ee46c55c875174a30ca7a937231164d8ada3cb931cd626c831b47bab7234b637151ee1ac5b21d0b96c1c172ad9ad1b51a5d52b503a94162c351748862a2b175084dc5d5e11550c5c3151ad16094943481124791b4ae9028d89b86c8d150da1fd02a110246cf22044da367991b456a2d4348ea32d02c511724aa1628f526d6a6d25c26c8b43465998bf26e2e28a7568b0552d3)
(br 142
(k 9 14 0xd12bc1fe126888b18ad15184498b1b4355ec111531582a915e6585b0d6504b709819a2b91521ff3313a7fc25825c8c168849c8d84b0446ae42e4c1494b63590949596a917254982d191a5c2ccde498b37f89318259bfcd2408c508d2543d9952662ae4c1136b39b8b33fc3dd665498b1b2069090362ae48d8a965b1e46a10a13491a214fd3450224aa95784a94317424d10a12362a1dcd13a83ba847562aa582d3054c0d1a2a4d22a454b1481c2cd3408c70b949c0c24d4254b4c5c8815494e2e10b4998aa12a4628d62071b06d28e066b919fe42d268d12642885a48a934c9fa669b42e06818481cd425484f0e75760c0c54a1af72463d982d3152c7378c53f47ea5c3f526c70ea49b4c48c93468d340a8da2bf06b5c859974ff48da23f45d21440cbab9344ea1726297468bf47e946314ba3d8a31ec5498a5d3f573032bc3f4f62e907153249ed8aa1083d4e1262a1502b5)
(k 9 15 0x2e45c95268bfc688cb5cc8c5195e5a9a22bc91c0cd15c97c3fcd6659a29714632d720b991902cb57a24449a2378d13de46112d14e851afcb51a23dd039b8f78dc8d021471b7f9252d4cb5cacc3456609596c24d160865b1cc10ca7a9a21eb2765c8d521ad1b26c54b1445cc181c2c8b9262a4c137bf57e224af11b4492ea9032c85124a9a223e6599432cb552c169834e0626cd33165a86c8c16dfe91aa4d12065252112ea9969742bc6f59952fd5a9271253d596a912a3f49b2a47f928af7a88b11b36aa4af62a841174963684c0d361eac7167038589d0da3dc6d8abf07b0ca7aa8c32a8a629ea5d5f88bce4fd18a4928c509ed5ed30c53f4b635a1645966698fd34d463f47e9ac509fc57907819eac53d8b93143297e83c0ca118af52ead5022cd2d0fd3593685afc5995240d723d5a2b515e5a91734582d30d12f8d34492e83903598bf2072d34d822fcd317c579a68910396c1c81acc40d7e40e5a69b06d66f0c542d7e2bc59a0f030b335bd56a3d4af0dac52d5a681172599829684dbf50b5f885afcaf1a212a62dae2ec169a4c7b8c58d860b4460c5da6ff0f768a0645d0316b27316962d4184d15185b5a95c7a8d16285b69cccf78d8c14942dad4f5060b454630606c51822ccb59682eacc2ead5eb27358b51eeb32bc266af4a98ac14d91722ed31ea34caf4fe4b0365c8d1b29))))))))))))
(br 124
(br 125
(br 138
(br 92
(k 8 13 0x28c99b3c099a2e7eab62863a3d6267c4431c4eb4d1e2c29d4595616267925114baf48b85591f33a78b12ae7ecb026a63abafd4625656b3c56aaa67d3e6617f2b45c95a674f698548559934951a3e4e08d5e8ad31838ccd52970489c5560b0a5ce33367a2c249529992b2fd6190b4cb0a5634c54aad1e5fa8e7e930d310b49d5c4591e6d0554e234d1e81b088d60d165623c554e25851147a0464ab66608b44844a2d276111a234c944d244989a47d3c28b61498c126890d345160a46d851f2b93927146a2cae2e2c4ab3242acc990d6c14689275925591a571a657d1a558af330d39992734d4615aa949cd390a4c9988d95b3e7eaf)
(br 134
(k 8 14 0x18e16ea32bc4fd462c4fed31522ad62c78bcb445d5e152bd2c4932bc314d2578c52a526a32c2525822bd92194ad26caf32d627f9f832e8ea9112c514a32d627f63c8c4898234d622c481578972ae47849ac4c59fa8c5b89358b4c589022c4816992e64abce227e9115734cafb889315f3f95ea59cb052b2b18e518588b760d5465d85493f858d545b963614781c55a932929b25c1c56154a2d9e0d3a4ac424cd3a4b04559824d4549164d9265599e7132d5b410a934d26126c5a3849b1438996a9918cb9ad867e15e8317a5596e56a441a6932f4aa8f2afb09c4a4ac419e8b2927f5b90b57b069f33)
(k 9 15 0x2dc9fac4bd1334867eaf09354851cfc17c833f93f51c9c32ca325e7e4fd5f3358bd440962ad22617b13448932bcbd102608af44add2a09560902534a8db4e2930935492b1fd3340abd8a117499475b17a3052d24f414e56e9526622eaf4ce9e4e656717a8bd2264fc89a04b757ab4459524fd022a420e668157b141c4839389351e6617b3f91bd6c29d14a5e8bd32d6e5785b95f111462055ec116e408b711a3cabe2216e7915e1152667a468d324519cd83494a812a813f9273f2fc24cbf3889d23d7aa91a60549ac81459a68f93adc2a444952c94793a48d274ac4ad4138982c9256cf40abdea2bc3d582b7182a51112fd4a1ea49a2d6e20c8b2723c9ec9f8951167195b3c8b8f2525364187945add5e8162d1448857a4e2213f51a069211791a56af0811c55f330b1a6858a0ec20a347ac69209a3cabca794625ca358a3ce3277a8a322c589976156899840c467e8b049ac67ea31022c4888e281369461c44991ab112b3d4e28199abd8aab13932d4a28c832bccb588af2a454af41c499a053aab27e124711765a4fc46abc2c283afa3e6623c479c4535022c28fa3a0e4eb17a8c92ac57899aacc97a89722eaa7115f13162cb5687aa748b2344fc8b0f638abd1a266f54ea0457838abd021168d88a9424628c8393a668d57ac58ac7)))
(br 147
(k 8 12 0x4f45e95f312e4d11215e956f526a346ca2adeb09068a12c796857c8cc92929b8ab31e268518e56a2e2be26a59e9311a2c714663ae60a12d389069d05f84a2e42666ab099a8c7f84cdc12e51d36128b84bc2416d1e83a3b1deab11622049d4d96e25d720b93d4be2e4f537a2d56294ab6384593aad25a7aac413b6549a5a7aadc45b1cfe27a892543cbd4448959895a24c8328a4d126797aa74204a2cc52a55c248db4f126649e5eaab07b5687b44b1c9889591663d054518f3182893134226c3139aae55f0b0de294b13f8a524c498931dd4a9d2e5461a28524cf528c24d02127573d53a7f5b90b24c1c4be6d0be524f537ccc4fc9e1624fda293126f52fa8d56294a311342d494286f7aaad8e42d132c2a5024ce241d85029d10658ae41ed4ac7151504e2545415c893588930c79cc2d3340aad5ec5)
(br 144
(k 8 13 0x9fcc44d67f3d156f50d32deca968ad2e66a2bcbd2adeb0710798896996ad2e432d5b07aa923247374bc91c1c0979f91f6532c45ea11e09332c4ccb3fab45b863a14cb3f8b75793769a2425e7e578478cb9fc45173f96ef59eac434cc75f8aaa2e8122e895781c57ed3117a990517a64d14e6414a54eabc57b1c69897d14ab57a56621fc97a5c648b73253aaf0fe2ad7e20a6f112a53255ec7568ab1a641469d552f2f0bd24da6bf26a14b97cc4136af2b8285f95a4ac648974ca2d132faaabd730b16e2553726e93568aca22b17a8951314aadc5b85b99552b945826f117aac424d3a2a66ead20a44552089cfeca99a4d114166a85ae52e27e9527a8295a20cab93f9ed152a1372f09b41cfdea811924fe0a44e7a4b44fd033d4a883a7e89cd50556841c1c41cfdea9d1131170baa99282ae55ecf)
(k 9 15 0x53d175bc34434869ea98a756e12e45d22254fea52a4344712562e9d5f89d106499130d57c2c28c730a325c8ba4cca7f275a21224449351cfd2f146af2568b9fc57c2c04d92e75216cb3f88cce1ab123a2dc26c38982a92de1b2317268c76ca126968712055f0d3466a17b237a90d414f509596e854b61aa334c1532396b1c4449b1967f34cea0feaf16ea321ad342851c45eb3d27a3261a1a72d4743296e69c350a48caf8659fcafa7c76aa48c5366e5598f117accd622545798f3526e5598ef518f2d25f1385824d62af26a2af054f432c3526a30a32bd1a28cca2bd565c86997e51cfe9304f9b8b73fbd4a08f2af86cac5b82fa4c7f0609a29386afc434f597ccc0a30d429ea4cc2fc6586d45273f518930869b5273f4cd5e32caf63c8c24eae063345272f08b3fcdc97a6f4b51897a6eb1699234dd8e2dcab0a397a4c3f8c7a7c445b956cb2be671d6281fe7e2c49bab4b9aba5c8990d2e48685b20a9aaaa8b11a7b5ccaeae1732b1263fc4e7eaf1722e62215e5bc34ad12657b14b98eccd9f09))))
(br 105
(br 134
(br 123
(k 8 11 0x12913f2f0bd53e5e1266d12f5597341959f44acc555897a57415e82145397a56ab5ca2c17a9f1721c485369faab1364fac65e10a3f4e21b4fd47aac55c9b25e5e3fac4589825ea7e5709026e9395a7d7a107294acbd27696893222839b93795afd4a1067b0e32b25e9b0ee95a229f58b44065a5ceaa95e81bd363452ebd1361bcd149b054a4ac7725c88a5e2aa4465b3f57cfe9b588a94b4428e32f1724b52f658e26f0fa0e2cb54842ae52696a228f558a9222bd0c23b90a1a32d88ac442d06256934a85295255222814db053f33)
(br 138
(k 8 12 0x6b1246d1fca33f48b4ac4a562102589f47a986c232c9b4ac8b16e7d60ccc3047110260a5460ae65615e8124c1f68a369ac2dcaf4096226c7d255822c4e27f918b109e8ee953f8a51bd362553ec10771855e4ed495889f60a06674f16215e934088124d1632cbd0ab7aa04175065c8e265ac451936458950c2830957aa053e172cb4bb06660b928d26c127ab184865aa43e8bd4ab0464854a4c9d5e9c45495e25d7a892e41c4fd578304e2a37aa06832f172112fda08a79ac49dcc96a575138851dcc9f8bd3f9ad624cc9312a5189b4adfa2e9734ac9b38abd022663fa545952a5ca4c266931fd2abd1165ccbf498b1294814dd244f94549b2d8317)
(k 9 16 0x16e5110a5f97a6116e714445ba44988b738a22a92622eb2413e851c57a5bb44344a94f97a0de1bce29b2fd4a1ac35a556ec10a524c8b916b7488a52dda20d232a94294c295041a95a29d60ca49b889a0832cc238abd2f0c14fcde6612aa917e5b89557a245596e2255e7113e5596e2dca55fa44c18b848912106854157a9f2ac5b8c12dd062449b9fc835fa95a30b0850a5889824299442aaa529c460a221374fc44ea29f5d1119f9ad0a7d998851339b9941fc85999c4890ea42835d1616444750d685999f44f936498859983ea7d22cb8b889274712163e8e30507f4483fccce2a513e4dc831c54626f2b45cfe1073125c41ab66b99a168568ac45796e549722558227c55d3e931264fb2c4f533ba9d44de568ba5e45d5f48c44cb445d4f9694f91d942bd264b9234fd56668558857a24c1182a913911e71549a2ab09ca969ba7cba32caf9192f1a26515e3f9e526b162c245c8813052a5285295f4f0489f4893453e27cafa7cac558d15e95f2f0cb12a44af53e2f4cb5288157c5e1622481057c5d02ab25e958931e66632c57996798ba958afd)))
(br 122
(k 8 12 0x5fb4457c8533050d15b92f2fc4492b4aabd322bd53090998289934455851ed21befa91c857b3383a742660608199a7c13e990e2a9999a2ab8888f28c54888aa66e264a994a7c146623888f888cb1946d444889c5520f3394447168aae12c5032a7e6e55820532bf2ac175124084bd3365a2498902954cabc84909344999bade52137608932757a9f13a344344ca40a243ea753eb7044952832544aa65020bb33266611f4994eabc9b83c9c58a192794a52a13938b15a2ab93c2c5e80c2cb99a4d522dc5b95ec9304a7aa40faaf3053e5048b5ba068a20441996a9152b7948bd2dc5bd0c608b09c42553ec15eccc409821c4c15e881304715bd3d3a12aa4a044454d95a92711922550218b094cce32f1274cc4ab24e25249511a93a667140d3d5715)
(br 152
(k 9 15 0x7ea657240da30545c5f95e688fd4bcbf1327eabd2a2653312a828caa33f5730922e22e3fabc8bafe064b45e84fa565a26cafcacb957c5e669d13e5f87322eab1fa4cca55e094b2d02b712945d02af3f921037d164f410afa2c5c5e95f3322e1bc9fb5cb53a14a2953a9f26e0e6bd32e9eb709bcb62e84890a7532bf07ba98999849945d3a28b17399333f652af4493712aab04a913374fadc4f9035293abf68849d274f12149d272f1524eafc998bf53c514e32b45d261270912b49a64a2c5d12af5cc2c84a2210b445a2a55f882a64424829850a65832c243bc152623d3f88aad72f706532e8a94a6e12139c153221626653058482a6c984cf55505599555192aaabe2f4515e1264b9472f25685a52af84c157223a4de5aa52164a5372e62f5504dc0c42cb62e07932cfc32a7e234509728a9b2ac9f26893214772f90b4189728d730568ac440e8a21288a3e667e8fe518516228f6597228a3fc0cfd28d7e222d12641bd1740abc42d069b99651432cde22a94f8479174fc0d1122224c859bc444fed12163fc5e06bf2221c6162062eaf5287f2664449b99717a2937212cb3fa6c88a0a84a8c8b9031330994a6e9f22e84abd6248c7bc1c2be4f0b082a4d359392b10a9f91c24a2a122be67171024283ba7d3227c4f91f5f4fcca0e2991453f49a8117285a08af24e7b88f1dc5f99d7d3f46c4556c5)
(br 131
(k 8 12 0x22ea52f445a1665adc264a540abc8b902242cb4243aa6652b10ab0b6b72bcbd99860cb42be2f2185860a94ab7ba54999110999aa7a82abd218585784b9470942cf428eaf4ca2e99d1490c15621629711d23a88cf52937929475054451eab7bae440e5213aa525ab72ae1617a4b5115fa95ee2527f2943d8b995a5c4b50aa31112faad62d122240d7e65972519354a447c44af26657b2d4a2664a4fecb28c40972af589092662c47184abc4f53584b2c287354f61299c4556c5)
(k 9 15 0x991630922a4090958d24506168a8b72c4932f47e902af103498ba125f0932156e4257a13f1742563370a55b8815791726e40c2562cb1ee21281049a8d02c18a835a6442d3261266849334259242d33212162762e911092657e217414cd170bf498ff095b885c2484c848ba1249e174157a041fe2e848e612665c5c5252651c247ba16994093345d3ac19ea5424299828bf2be2e102fd264415022052a3aabe1245d054e8bf32447916b71925babc45d92a316e5ea741faaf3e86123caf99857bf4c14462e15f3325ea384a4e2a032cbe935592f2f0971224ba4d32bf1124e9324b89d1848aa427e9f44f505849fa90a64e61cc1cd3230a2484a2e5f22a4260a18499aa9c4a2915486aa4860a7d49abe162a48ea0a99024dfb0997881036a15033d3f4408c248c14389031547aadee266445333f042a4ca317a42a5e132f084a167a426aa42d17a291711a38c2424eaa4cd1a7d8a8992930982abd62b90b92c4a4996ab8a860a7c8aaad1642c7ec46822bc5c84f95e812c4c1a494765c542a51e55a6e2bd7311998bf27c5263b05055a053e5fc2c13f279aa7a505fb114c8af1722c471172c1a48b9888b92222bce2ab65c545794a4084f95e8155972fd8b8b915260a0a9f1729a9fa214af32cc23f40b74f4bd268f2bce226e8f88aac5192626e933f8ab126b957849c153eb184b142fe52968b12e5ee1fac507f628389fd63038e85591d5ba54b913ef7016d2a8f55b145ca724b4e242ac6120559733d849fa93162bd03293a7f58cb62e1733d11e294b19b846a3d56c58884aa9e7f09d2950e29496a7526bf2ac1123edb4be0aa40a243f4aa444fd409f66e274732ac814aa7e16d1)))))
(br 100
(br 132
(k 9 14 0x4b6162adee098a2c9755c2c26d562056e05945946b760a74409312051155bde7a950b19687b962ab95863abe263dccf24d034b66e0f73ac4d05b09533dc4eabcc71561027515e7bd6e565f0959fd0260a2295157399ef370cf18cb7399117bc4e7a1539ea548599e26e63cb5635515e2758e4dd9e1fd57116c77bcd49b98e1b93744d27678a9abcc7858939fc4dd26717bc1662ad042ccf90a4c9aabeaa3dc4beae9310a90af48a8ea204b119e85c850aaf10b90c467a52d35838369471522b550cfa88cf88cd44690a3f46796285b285fd5c58c448a8ad3a90aaf398857bcf6561d49509fa5e9399c935885899eb715f0ba9a1424d8e2055767cd493a8648527679ee25ca5abc49b1e170598ae4306ca9a8579d562038aa4ea3045ccce6b2b6783892a1c495bdcac2827595bf409d60d5e569687144d5f357b815ea904d9d55ead38d0457a5ab116e3f9364190215a9315aaf38851a4cbd4ab062b0d0a34cce22dc5b9c61a15271638832224fd829515a7131cfe1367f136af07f548a89fd5b3715e938af9988b25caf3aaac4dd2e4687149b1e162bc4dd1aa321a5466ead6788f20c5190b2f8972bca315e47ccce2ab1234acfe4fd3d5187199c3413733266a39880ca9b3f91f3354cdc24eb61c5560e29785b1d62f5)
(br 139
(k 9 14 0x81a5b314349e85ca26aa21a2bc90a8d13557e89d2e49bbd6071f1039889b95663ab65a29657adcab26c4d957279ea1a31c38a6c99aac6389ba6e63037aac40ff27172af0715fc0e6214aaf1565c844c4cb957c9e7a063a255f3d2e5fa15a4acf44595a4a8e649d562bcad63cc65a31c52abe1a18e255573105fd14c715a459373798c0deb0b28a6383fd24889828b1571f4a911524af13655c7cc7568a31fa57aac5b946568fd2b5568b093d45114591157cad72112af0d6a312b4bcbf11b2338a6c51a544d91622c9ba393335a3c2e85797eafd454138871255828108152499a4e579c52628caf58aaca1ab649e922c4af28c56a2cab38b1dea141ada929b136182951494d956712e6668b272a087158c58db65a2fc99bf49ba48912c4ad27e7112657cfec17aa8c4896209385cb48b38b1c26c8f2b489ad8ad224fd26e925044d926c105b4dac4e25cabe1b15)
(br 69
(k 9 15 0x2ccad3293d3d513414fd558ad1c5378685462735415031115b89ec4420ab66a82c849a895d4521aa92182bf57220a812670d0b5a8cad4160640d05908908ab35415fab94484495b3516f214150d16e56973034ec7c4dc9d262909fab98f9311ea4e871215053f5731f8189ea542de6ef513d579657eae6220c19ac7e1acf0ad5798e27a852b572ae863ab4b9044d055e95a3f0d7e89bcd42ad2a255134dd5b3d1024e98e274ab4a87f48496b1d5b3102b8decf18cfda7ae44098e6788131c3aaacf231cc6f59391f4dc4e94fa2a6f3108340a6ef523e2759e57ae6060ab7aa1a8313a3d55686a5410a3895aaf95a1ab90a92b44e95a4aadcfe3d59f3799c2c5c8af0fe57ab4b99885cc163e25aad172569d456cf42547eab5565cc7e222ac4c68ab9172af898af2b46795e8989e95b2d88c2c568753891f4acfe0feb348aa41c49126b118f857d0656fd86bdc8982cb0489d149eaad2a0545267155c7d1331d5a1c449ab48880b6af56d4511a7cac59956505113f5462828953cfd4456e544aad04e2485512874156c7d722bd4107120d5f33040ab4951c526ab15e5587156b1dea3021c666912921c4ad5788315557cfe67a554999b041fa85a9e7115549c4cb9978890b7bb9ea7113338ab41955213656ccce2c18fd061b15)
(k 9 15 0x25e8fc541fb6352cf58a915486162b4890715c88124d5b150935c91321898b9434f54563eaf24215f1309d869eb2f8ab1c3d59e33e260ad5ccf42b4ab63bd62a15eb912a5689d2bd733d0b33f92d2be8a4b4af63cc45995e1d5562bcad63bd6172704eab49585a2a2b4af18f157a85995e811029b15a9d8fc0c47d7e1070d54842cfd1d61a8913185ae55e122710e242d229523e4564eb955bdc1727ac464e7e8b913689276060ad2e66a7a8ad3d4b988c9c8fc0d9e0aaa7ab990abc57a42c71727a8f58fc0c9a9355c87f2bcc70b957cd67a4dcc72adeb27858b942c5cc445cc4c0d6a92ae3e2a4fd1faaf95c35ee4ac869515cc7c172cf8885c96c9b20aab8f83f572af85c9c2e59e1faa8a8b2b8582ccaf9aae63f0327a8889d2e42da222460aab8f82a5571f0af4e6162bcc19a8af7ecae1af7a79f45c8b985824d5eb9888b920c9b12e57aac4dc0e3e18f23242586473509555a932d0f72c5575583857c0c20d5f0b0734d95e162af55c45ea26cab1569731c55936af10b5792b3f44ad5f0b4988f95e711fa8f55bde1a146b72bc20d82136c1388294a938a4c23ce2ab7b823f3754a6c67a8cab7ec348a873182389fd3622a8f07f60a6d5222a88ac440b05462164791242ce29329238a6c2050d4da168357bd42dd3a05b95a1a935790725715435463dc4ad26af55ae4c21eaa92dc4e89d85abc8aa065ca1a2a4d62e441972af85a4c13b038f857cc4f58587acde2215ef58a8a48fe57c561a9b18e578771157aa1ac74993112d85a2aad4353a054cb69e1c531afc4415b358882466a71868b92b5fb1f7baacdf33))))
(br 130
(br 104
(k 9 17 0x972564fe26a331c2b65244c56ca54663ac456956038cfe564a62625e5f93f579ba4c4fd1af55185895b1363b1449c2c27ea395863a4e2624e1605ea6e6e225720e731098a6516c555cfe3efd08b2ad3b5c9ea22cab8992d18e518fe89a4c518fef525644d2b35937475892b4dc28d5663a569b92916545aacc789a4c5889ba0d4655bd58a2dcb929eab0bd314ad15a812445697afd9b95624d729f0a7a0e522dc5e95a4993641a7cb39b9fc295164dd2655845ab4b94fb1e1625c25d17290a88f2859fd6651858d027f28d3615a5989f2256e81062ab53e314895b99517370379227ea269313e27e26c54587d0e23b8fac527e40ac546ab0d627cb15585ba2430ad2488b0c75317ea4d16102568fa58aad46b98fc9c4d8fe5b84dcdd7e07328cc747c8c5191e20cff295884797e5198f2307f5b8849833720d4626ea35fca49fa571d62831e5b3717263cc49b8992957f298582f8b337851d257f290ad17e932ce16244294b127922a0a045b962519cd373709351ae63f03136599371726f20d3e12d40d069ba957e17b371062c4bd9ba7c40885a7e6eb3098a4d3eb9938c70c53d8bd2e4b69f13eb308f4d89b3145e9668d2e53e0e2a5122b32e57f2b09f26d6226d5a2149131d6610a8d5ccc64613e5f8a5968b92fc488fe8349c2c4d4b94b8994dcb95fcae1a26e3f5722f4b945a7c4591a08ba8a35224a50d4dcfe7eacc16c6f868a52f44fa445997afd9ba6e3ef7)
(br 132
(k 9 16 0xcf264559c40fe51afe065785fc0cafb08f76583dca355c56928113a2749767b049b95665847a5caba4ac4658a313a51adc5b97e992ace20939ba349d609374a53926e24d574958b145792e0af5592eb1a48979a894a3438a5c4fc0c6291af726b2726a204b1a48972c42353e4bb049aabe53572d8f708b25d262055f297e87e96f2905867ebf5bc5449b154615e4fcaf2fd6f2933ca3c2e42b9028eab29498b0c2ccf0b7b0983295784c962c76588133cb1a48978932be4e63a6b0b0fd4b95ecf25642e5e9a83eaf438a4d4d93c54939275198e31d9657ca5721623193ea3172559828b162c715acb04ea7d126089ccad62af62c4c3dd0b4c8cf598f72530b2162059e4fa755e33d0b5b84b9375324f371279bc2d7a50d232dc9320490aae40c9351cdc50eae32c934cca56212728d029315e81857a4d2d93881a5a65a658f0b065aad0215e5f9265f18e7118ecb4cbdc2bc93206bf40b3c40ccba1849d2e9bd1d0b31e5a0db291ee93946ab49ac55a2b4af15732e5232e6eb7045c9ca331d261fcc728e061fc56b1d969908f27e062ad5e40caf518af1fca34983b8ca9363ac58a0d62dc9d431622bc5ba8c4cb1cfd49ca428c9f81996578af3f4a30cac749b142bd03908af29655e5697252909fa8b93b3c2be4e49ca3a96af9092706597a4cbf63c2c0b69f2acc791bdd7331131938834de42638ab2bc40d3f9ba8d4718e2c6a32762856d372f4ad3711e41a6f27678ad10612755a4ccf56a0436865adcaf3f9462fcaf196b790a64a3a8618a795689f93f232dc9b94f18c9f41c9d32b19482056e579635731c558c72ace2058a7cb32bd3a55d3d062ac45a7c5b9fc56962c79bc9e16f5)
(br 76
(k 9 14 0x48c89c9c1fcaf7a92f2115a40e628689591655addea0f593c8c93a06b758818290ae656fd0b95f85fab4b9989eb03055ab66220d3753deb2749ca428caf14157aadea0cb2ad5e31cd4b75c8bd2fcaf15ead095abca795a8bab92144ae5fa2049d0de4b956ad1061164dabd0228c8b146834e857d3c9d2c556f51461fa90a244ba4d1622c772c556b99393717a8315e6f1024eafc658659bce64eab417ea3359164a5374dbd432d0626aa18777ea4c7e9ad7eb981c7c5c84a4c757ab44c55eb97e841adc94abc2bcc7378c74b94155ab4274934b86f2dc53cde93458379ec4c4de930eea7aad5eb9102388b79b8b7418b755bd64e4ac5465290d54aa9064857eb916e5797e31d370e64e98e6f2fd5a27caf13e832fd733110620d3a9b88393832cde24506b72bcbf94bd6070b0b126e41a7c419ea49adcfe1ea8323eab51898a4d8e42c51a4f2b055a2cc749c4c3065228d2798c7dfa48c51ca494a923c97f2b13a3044093a7f256a39a83fadcbf28c4d97f5d94c7c8fa461971fab93f18f575f89f1967f3f43fafc65b1e9f3181b141c4cb578af5f8714d4658e31f1fa26cab31e4617e810e27eaae3f491565f8bf31cab388ab65cc55a24e4ae162931f305fb2928a8fd049394549e167ecc57231c4ae3a772630332c4d9963f5571f628579c4419961ac8b15acb8fa567f0af379375f9561bcab388579bc36aad962c5069b0ee65a5617e7f8fb1424e6e2fd065c8c71fd960cb2e68a97126a7aac9b972bf95c2e1af7)
(br 69
(k 9 15 0x2f49130412307183379089bb04918584085ea0d3ac120690a463ef514a4a4fd22626cf59bc9d6e4e4713dcfd5584dd298fc0c8fa2626e6f2760b1430521146102c50fa617e89327643618f862c7c48b3d2112949d02f783ae42756e42d7a2ac44af61a2dc4de42cf12b4de4f0b0e26082256f372042ccbd41a74ab9384ea0c5bcde071f7a8939fab718e7eaac2053e49840c9cfd5ba2428e4e49d3ac1628c124e7908598b3744e4e8124226f274091f489134dd273cadc42c9fa4c9fa4f1f40aad5a314cf091306e6224cf27e562bc569829f89c2c3895a2dcc22ad465b5231f25613a44a0e3f0310a868918fbdc4fa7e51c55ec293979612b455a8c918fc548582bce2609136d1025596ead8fc85734113a5695333c938bd67cdc49cfd5e96e832a6cb9882764eb7388cb206939fa9f14aaf26e8a9fab7308b729424cf59388fb2c449ea835787155b148f90b7ea2a4de4ead408b313793adc0e30b55bd455c346389bc9d6e55ab5224dc27506659033f66ec51372764ef54358233c5a4b648c2cb493148c7c85a3f0312624e628713096c9155bdc304b61849155861584c10ada4a463f15182568cf45498c2c55d3f5b95a235831f4fbf5734f)
(k 9 14 0x206b3206b71134eabc55c3410b4e8914dc7e0633c2453655c7c305665589d2456f0b93bd43dcc75581c53a4da042753e7ea255ec504fa04fd4855e2ad8e4dc4d9971f8183c8c748cc455c7c5984e8fe811e4c14f8ab63cdc4995f1393ab405b49cbd1f5798e9081dcad2249385abc4e8ce33d0b2ac56a4d5f13049578b62bd571f938245571f7bae449d217a91f4357a2a31f49d153f4711eb215687f22aa33f4c762847e0620d3793bd46391f226c73f55ec509d31ce65189f2fd5ead409154349399e49e1616e55c9c4ea6e41c0e3ef54891f15e184c50c2af898a38fc9c28cc713530abe5e0ab30d864e156a32463f152160935596eaf8fc841c49215e9327cab3092742cab48bdd72274ad2bc819ef3716e579847b95ecb13a579153889d2bc939eeab30ae44f95a559156385ca1a8faadee3dc56c0c7ab1d3a21695a3ef71ea5cc9c16d722ae3f150835463efd57a047b88fc0c55bdd722ccab08359c0dea0b91c93638aae1a9123e6392347e0622a868918fa0426d0b86a4dee5448aa72c52e49b906f593ac69e7d)))))
(br 95
(br 123
(k 9 15 0x2bc26e3ebd1124a98a2630b5ca7c9195f89838a463eab02369296aaa0afaaa4d7315102608c14a8935cc36560918aa22ab8f8b93142e4c58882d922ab8ac7c4557a4f945244fd28ab918e7ea22c555c4c24d2d8584fa6cab8f8fd2be570da09f440a82296624b488a27353f50b11e4098e31e5a7b0919aaad5a11a4c617455c90b0714dcfe7e8812e616930fe7b07f40a6c36889d05faab4a81fd2a5114a22298bf52a7903d9fe3a0f70b9493595d2c9889bc2e221d4a548cb4514ea3066a3f47f4ad061a5046b42c7b23e81a6c4dd4188aad8a990569729f819262244c9830d102aaa5aad9a8b948c2055a0e2935ccac206570d8a8ad444c10c149a22fd05cc2d263d9369907f3f65691a22bd0b636895985faab4a8449529f1114793a63a64578a988aad8b091261370d2756623486a6c3d90d9589b8fbf44ee522f656244c796c2cc54f8555379da070b47c6291a1948da286391b3b47e6b130c791c444e4c131420c48a4e730b32c343f89d1fcc7838959fc41a6e1a10d31e0e7f88891137869fcc785cb54ad1)
(br 129
(k 9 16 0x4999e62a6462b441fcc5252938b87d346765b09526ab98f91f17315a791f33cc513a5ca5226a7ea549d135a08a3aaae63e2758a934c89aa4c4a95a146935cc54989154d55a5cb3c94a6e4dd26c58483fa94b70a527546474a8cc4fd49c7c5284e8e6951c53751b15a32b1ea9a8fe3d552305353f52612755071266624b5a2a512d5053af53f42629d2e533351a226a7ea4d732b8f8b917309117505731f11a54bd62a133311fa20483a7e8f9aab4909292663ef52e59e1332313b8ea5291c1c8ba9613a84a8e47311321c612295a32b09ec4488a66128bcdd8a6b12a989177a9a23454a4dc4a8997ac5d264244a62ef58a8265ea304a0a652a244c12666e930909be824a5378b895282814ca244a8959884097b417aa749b8b7296522953ad18f8d129f1509598c5c68a531f0d11a2a39494f263170f24eb468b2309fb46220d6a31fe2e1823c912b7266133762a6c15eb99582449d1fd6e24d33292baa28af28a5cd3eaa96cc62e4d483282122609a32d4a87ad0507291ea3d6ba908954c4f514a4ab465a9d13255526b98f87f09d4c63e31652344f5a889da28c14245b94ad12665a9b1418f8d11a27f1ea913f6528314a4e92214a79628c1424da2b48125ad13f89963a4e6f0b)
(k 9 14 0x3d93695c548590b7e91317b0d3d62b4b29685849cac85d2dfa993440ff159587aa4d151eb0b04d65689a4d5a09f7ea4cbd5c9eacfa5c248f99e0934a9133d1358fae483bd53229652d26f51eb1f8b917062a649fb4626304389a243582c58ba4c4dc255a32b62c443162e689170c555a56d1aac7dfa1272f25ef50a8d5d3f49c4c0ef3f55c7c24d568695b7a9494b4525270d3d697178a84fe6a1fd3f2560a32b9ad5d2a931a245c4ccfd26f50b73ba2252d234bdea21ac126a48d1312b2b5ba044ad6eb949c542ac9e84ccf6af37888b72ac9912368a35ea25286c5c4365e89838c8d5595d5c1ee1a899294365611ad155cfc257570a33f4a8c14f855cfc4fd5da33749b144982b52688cdc4ad270d9a840cad0d8a913071abcad11628ada972f7ab3e12a3282156f524e2e17a55c5c5c93255d063e1572d03dcf697171555ca7b4185849c5c2429549a644c5330b3142562e4c50d8591762d05fa47d0b4ac42d02ab04da167ec351242d7231449ae48f91f9fa0557410ab3d6b62ac55bd4859570db18c108155bd4409830da5c5e2a2ac930fd49a5449bd44a9eb0b07f8697228c6d1c43d4e2811469d55c54ab9319fb1612af1ea2ac55bd6122e5fa45c1329355c4c8b8f624c7aa2243aa449a228d0771c5269955c258a276612a4b924448909548e21035b09d409534b8bbd40e2935e8c524d562349320613138a84a53149a2299222d117a57c5c44cf597824d734b122408e2f58bc54126bd2be2e51e832128e978c55566251d2f7a8f59bc244c91748848ab4f54c6b69b84c94b313d4e268cb616c7)))
(br 85
(br 123
(k 9 14 0x54a4f1d17298bf498845a046f8eb142b5160a2ad31533350cb37c2c958ad17b4f4592918b1d47e6618a791451f15218e6f28b2c63a5647a4d330d1024986f2574924c47502478b931cdecbaa88e9bc37b2d8a31c56a63570e22b502cb9ac243f4abb163a2b64ea78c58486f23c9f43427ca24686f27c8f32b16661b49ea4462bf45c89b5693d49d2a5283cab5fa1164f88b379958b338fc4456972628c531eba2be0e11a3898b45889310b962cf42b4b912a5cb153e63c1e6610298a5449a22ad292aaa2ab922244d2b4c55ec584c8c20f4948888a1699246620e2c706f85a444cd3685ac55a2c44d44fc466691088ac6662671115ea54cc2c4c93388aa4444b6267116394f14f88ccd227186cb444c2463f15226fd1fa42d3308584a225b25e57bf50226cfd48cf47e8af8589a96c9abf6120ea30abe23314a89b42c9795efd07157a7444d0a27d4f8887d195fa24d111bce24da4424dfa1f58e991964ca223888aaf5220c2950959c55e75455fa15e3b9d49a9f44886f499958ea986842c2488a344c90a88c2c4a61610b3acc623452222151185c342932789849244718fc5572454899bc197134ccd457c8c434b71f0cb27aaf8994922695abccb868272851c61a5b8fa043091a0ee4f96c428e7332668b5c93107328cccfd31d320399d662fd132c754c458b41)
(br 98
(k 9 14 0x23e7a98e9923e7aa2c13e8b8fb443458e2047acc427dead145c2d17434185171ea99345461bc993458e344ce15a4097223d52650be2653e8d45c44265170c23e9331f13d4cc45462658e4cd0b0652fa4c408811c55a4c4cb1f13f4cccb114591345d0d47423aad45c7c6384a932a30a2329ce7e47c6545c45a2fd044617572224fd26fd0d17aa23334584fd5c0caab97da255e5e9308f38962235a2f51350ca46cf67e23a652349aa3b5b4fc45461326f0989bd32cb0de9308724d62195524c85f27d1b1163c2411f1749a223451145dea223330de936387ac5c55e0e7accd5e08d95a3e88abcc70610814fabe3e13eaf7accc1ea712c54663c5e2a0a49eb4b0658bccd1e292b14444c949589a2f54f92b22b1122623e564ada2939fa8c9f957ad8a91b52653c7acc666af15e1063ca6596155a79c46534526c784c8c4ce628f82da6663a044eb45ea47c3c9a2f50b6af0f59bb1e1608b2a4d15198e930819eabc4f8d151c7e262bc5c969689135796c68a8cc7216346274508f459320be4c9028b68bd6222bc10a49c35110d22a8be38bd516444851c55f330f524e5e4453e25e932bc8527b115c952a3071868a7a4c4bce648cf2cb4cb1e120712d87d51c7c8888b38ae44440e256c9cb71f266f545838c7cf5578ad1c51363a062a43421b4940a148b88b31e5e18e51c34569a3139fa4ccb1466384c95245cae7e1a24ca8c8b93c4495a7a3e9133791309f93cc4889032b54abdfb41)
(br 88
(k 8 11 0x10d4450b0c788a16f526624d115198e11aa30e285b1deb092224468a3445353f0923e344a6c24639e53f117ac9c8b9553d6660ca4dc342a666f58484cda3450af838bd24caf89cf4849494fa2e9e91794bd64e0e288abc868af7accc145579c5ea2bd7231d5b170719595a869eb098ac8c266712226526d0b868858e24ca5c38a8c93a16c756838c2451854abeb68f838aa667230579c62e28cee598af63a4dea21693994a693223e9728cc738bd5a32d)
(k 9 16 0x5c91f1bc445729f93a2c99881446122644dd3f1196865cbd1f5644f8998fc4682971ea25a99569a2204a51ea659be5e1ea68cd5110cb4092d25b3788ab53ec70338e2812427ecc52a8691124e817a911132815c8529c43894a88a665aaf1fa988af29e0cf412a49957c9dea095282b957c9e262633f2bd4186820428a46aacc55e95102ad04c9bc4cd95164b9654bd4657ae45c92ad116e105215492f23c4aabd0268bd61249c26684ae52e44d2d11696bd64e10938bd44c8e2d163cbc4ae8245d024bd1753e62868a0a96a7c9dea27b174ad72af858f517222cab972af9e9eb41262569ea4f6172d04a9726895b574589915aa317256a2c328ea4ab467efd0d13d4195727a95a2b471689bd1617242a428b090dcd16bdc2c688d18588b4fe273509a3c8a368845a4616f5a0845a44abb465b278f85193d16e9acad5e8107e996824092228c974fc969229fa9ec71514b54154abce30d11f53e22266af4b4e21c45191757a550223e969163c9c522f5059d052d22d22ad1094b93f45d09519111574fe56715784595ab0cfc22d5b0d146226a31c4ad4595e14677116ad93c7e82b98aa4c5b941578b74885064f1f2830b45c85ccc9aa5b0998890a2b1f122266632d568c70715496e9accc506c240922568a317a53e5ac725aa0abce3158690948490a64485155789b999464cd159391a15a8b8ad85b1e6e0af31e172721699c244a95b15a0a0442cb79390b63a44578af8a8a0c563e15f4114193c7c4b58e4b55f332831526848e66af31cf2717a8c74b4bd13763bd4969ea22ef59984fcb4969eac78589542d138fc9da29d))))
(br 75
(k 9 15 0xc756972869ea8f88698e892e57b1515a5cbdc9393f2bd1f0f665a7e2a172bd7b9f41ea86af4b14d99641d0d23f15047bd62a86af4fb33126958b9358b13d99644d0725288bd64e2b4b97ba6444d3a51513444f55894513e59cd49ac1c26e8b117bb44136bd8684d996bd7a82e4ad3466a9315ef5948bd2e45995f357b8cb111568933dd732b0b9499970d182f51727aa1abd8a95510b0d12b5c89b86c549b89fd0e52f558c249098e3d50d6082bcc131deb150ad3053a63a6213ab32bcc77ac2c2892254982292c167885a24a912ac15ec36822168895e589833d216294b183ab48889d31d3785cc4588c12c62af509156885936915e89bc455224c9d06f4ab3d8258c36664a48f15a20dea9d162c708f31d5b11262569ea2b53116b9bbd53a2629b996ad63c2c548e2a292232cff0d4c8af10b32d8e67ab42873342cc79890b90af4434f542c859c4cb57871216c7216cb56a64869ea3dc63c2ccf98aa467a5213e9bbd53a2669d09d9aa4ccf86b0494a6e6384da17554555a1d499a6e1a1674b26f2b27e93a669b26e63c2deab18482f6129d47c9ba1a4d90d2744eaf566f706b93a1a50c28f2b93a14a68a3c9d0a38bd6124352b256295373788ac5a32d)
(k 9 18 0x11f2c4c518a7d16262a653318ed10b1146c54c82c5364f18c4ea7cc799851ccda3070d10afa2bd56228ca2b04514faaf62c4458a528f83d9964dabd8a0b3275121ec9b6289c93260ca52a5cabd1f32d119ea5a3142bce265ac53727426ccb5b9622c4ba2bd33297ac5c2dcd12e52d12aaf9495558828d6e224992da8157ca428c41abe52b17a826ed149a228ea8cc70b9959368eabc34494ac5464a55ef562c2416e125111c49957a566227caf5c84dadca568884adc40abdea5144dccc99a2e609333d2529eae4d12124c8e268a66f54e8d14753d13226662256af5c82d98e4448551a3da3450d196a124252d999333449b997179e88f0f665abe52f55889ea549ebd4d12824c9a2892c4448af282b715e993052a688d115e58a65eb2909b9e941585ea68a7465a3a2666ab98f84d9969f31c4fa8c16c359cd3eb90fe1a26598e794251eb10e6518b628a99d7c3453339cfd1f4d8791fd96b7129444fa3d6121964dcc46593b3d196f58babd8b0320645d09519295798e09328c42502659fd6e5e8959368157d844ad5e3992b3f92b94b052a40cb1206b71624ad1f60a8c426260e2814251795abc40962c76280c12da7e121f63f0313ec71094ccb63d9968f95745c0e293abc2656af5c84eaf442546b711140abc32e6614632d5f118ba12b110328d665782ea04915b9174fd4f2bc9fa9e5797563290af07f848d64dadd021fcaf14623caf4d9973358d85eb15099424136af9985995f3584cc512182bd2cc83a7a958994d8a4b0652af4a816d36b10fa63abd8a264930c1424b69f0932da56af0af84acd720b65157a223455ca7c4d50740d2226a1028541d11a2a7cb6b31263d96259b1da2f7))))))))
(br 132
(br 88
(br 104
(br 105
(k 8 13 0x4387d2348917248cbe851232fa85462f5364c443444ca5465f4987b2f47da366328e7b8bf53086a16ca15694a4e0a4864b2b4bcbc0d71720f2b5188912581a2e7b4d892a6e38937436bf2b4b9fc235564991b4948d8afc9666774bbfc4b9379188518a42a24ad831527579b88599c8e1a126652228da143d9374ccf23fca88f73746d0b230f246d0a9792853565444f325253050499945d44b145961a1ec88c2e6e8da16629f)
(br 130
(k 8 14 0x7f87b49a472524649cc47f91e4d93e498fe1fc8f3fe0627eab46c92a4688cdd4613e47c8c0fe6d92a4d8f5b083a19319b839893519313fa8449a5a9756898d3c41849d96633f0fe4bd0e2246c9bb1c50dff030f6499364acff3f89b2dd02147033d4a1ad2aec443f98e51a4d1b3f92ca4234b726ce62cc94a6e9b3f9272be2ae4f2d02faae4e9350d2e4b4969eca10f68f25a971564787f246c53da4d8e4bd214a44be931325257d3fa4cac31cab9384c64ec77da4a11ac795a6f2d127a79273165e31c95a4b299fa4d474713e2cc29eb39bc0cfe51ca127c3f93e9363c2c5992648cf626e5ca4e164d98e13e3facc4f863acd270b1373fcfe3fd3e2229f24d8e7b16a40d3f94a6e4a21662a7c930ff369293fcfe63acc94a6e56f7)
(br 125
(k 7 11 0x18a5f3fc8f11e9b0a6a233f4d9fc549472b64e0931de67552d4f538897ccc1c56a222717ad1d36971479690d25b4d2bf115950a1119fcdc2233f9ec6c96c356a48c8dd654d27eafc44a693f88cf5ea21a7f26e8d92324e1b2f26e8d8accb61a26e8dcf6233f62a8c8885954d1de8f2daa888a5c8f2856a27f112844b5119fa8d8a11f470ab28e4f4d07b479434bc45eac7)
(br 90
(k 8 13 0x479479ba6c57e6e4368e40a8c4dd4628f374d897a372544c559464f91b4dcdcf74d129223372529b8ec5b85fa5c6c23b0d25729a59ad4643436cdd3655823696c458a9f15951ea251c57e5b1162a8c7b82b8cf1b2367bc466e9b3dcfc1ed3e28e86d2d4611ac728d5707099a4ea325a365588d222713d8368ea534e3114d88151cffa592713611b2baf92ba18428e32b2ae4f4722623656214651c6864ae4f1196a5c5b92e46c7b4f94756c1ea9f92c6c2ae81d1eb2a8c343d50d4967e435254ad1e1a4814fca5461ea8f1c44f92e47aa45e88bccc47ca5ea8d0b64b525888a4a8deac555892ca50d1ea8687b9ee4a8f27d3723)
(k 9 14 0x554598f6256c74684452e59cac7ba067b3f840cfe63ace1651d030ba4793f114dc9417cc746892a232b1ecfe0fe63a7e1649433d351113e5d4dbd40dac74992b519361fc2f86d3fa8c9f3db145097a8889728cc714663e3c0e64fccd2e5189f63c464a4c42fa62930da8ea4a98c458a31c0f6655198f3125deaab126314f61cc3f98a7b4d82dbdc3d53a3d652889fd664ac7b26c94c9c9b90794b15463d48d49cc511259c2d8e1529384fa8e7b222a3c1d8aa328e2168724c598f68d92846d34839c5ea2350711a7b62b1d56494714441c66697a6c9981dc7155cbd261570713331c51dc56592cae8e54d3731c8588d7c8ea5e948f518f25a387bc9623430f5949ee26d2b2acc7a3c9d2f2d0a324e971ee5b1fe5591a930bea1216aa46d0308d2d9294dbdc5b827a35365589b4bccc88a5a4d88f5594240d1b22281ca51aa30ab54847c0c47a8422929595fe9346b1e4a1fe8d9cc9b0f6c709ba14932f92d24d1ea309ba36734f88f51843cad8ea108f25a6913f2fa4c47a85462228723443a849363aad8a13ea314324e88c852f4713f3993f4b8a6a7d4f4fd4729136558468ca8f27c559174fd1a5f5189f4bccdeb23)))))
(br 134
(br 105
(k 8 12 0xff1fc628ca5aa24448ff3bcb49e92399ab655d028508183a464a512af0810fe1948999af50a15b23928225fe57aa4a79fe7762894d2ca7c8c2b47d1c4ff2b15e1ddfea7ccc9ea6651cbe2a931964997a24d2312665a04a79dc3e912bd3f9310718b8c91c65f151030748d5e9b12baf95e4542bc9332aa499af65e2f47d9ddfe9707b32d1b419313053620c7514198a158a293153e93740c42cb4456823cd24428f2183373fb2d5a2b4c12148d9dc1027b48eb6958aaa835b8da8d129f)
(br 98
(k 7 11 0x77498774d9fc4fd26af27e1452d3b8ff24c49aa4caa30891ea5792d7fa0d46c713e3dc91926af9985150441dff2d1322672342a7c32aa54632c852bc933684fa1c418ee65a64918da9363aac4d81ea714393944a8c918fe9b1968f5488f6387506b34a648da153eb5)
(k 9 18 0x7b32c578c74b87d4f8af3d54665ad4658933d54624b2b065a0cfd5e25c525fea312baba6656492d967e933b8af11ecb63bec8a8713a8bd0a34cc6e12d5fa5a572d32819547237a847947150ea5062a7118e5793e4b892bfcaf499070bd4b64a38a5d1e650fa2bc8f38bd5562bccb2f4678cf25ce2449d4518a4d6541479121d496a5759112a7d04e31508f558ff1134751847aad5e23d9628c9fabd26650a4cce46a3bd5f6454389d45791e2bc8f2cd2665057d47b2cc4e2f5648839ea8f27c4c92e0e29747aac328cf3e91223c89819eaa332d6aa90a93d4564babd6789ba7e978b5ac7074ac45a38cf918a99742e9dcbd999942e95a389d42e88a48cea1d57a4bd2b4cc791d4a39ee4ae66713bd7e5a2f4f50e2970da25e66f70e296a46af55891ccc20d259f825c7538db6664b47da49dc9fa4c3292ebd0cf0549c6cb334b93f4bd462044fce2773fbd47a849ccc9fc8d0648c999d41532399bd491c54e24fe4aaf7d898bd47acdc2be4c6daaf22b03329ea8307d579374fe072525e5788f2bd4645c2055e3bcfcfe25ca32067f098bd495c56aeafa382bf5795a3655d3f91a4aaf67892abd030cf25e82f50a3cc6ca19475a0aa496aaa25c54b3e82272a0c5425ceb2d45c96acb25af9de6671649374bc38cfc8195e1f441a257b470af51c8cc95aa6c12665a3ab29e6661523ba0d5e266a39dd461472d2564dabd0306d5c856a4c2055e9b38c54518af4d9d433d5e24cfe51bd5921969927c8391533dea3e9471ad1b23afb44a8c4fa6d6ab7)))
(br 122
(br 99
(k 8 13 0x9f1069721632c4697c718b84087988a7c8a9473dabe4e45529292389e65eab08d55885cbd3f0ab25ce61ed6b4725846aaca19292574793a16972e854966ab0a6a7e4e9fa5e9749cb4205562748d27cb53d90b2d512125446a215311afcad1b2d6a68ab88a53270e2568f6aec2d2f372564bc9fc6ea2197311064c5564bd1e4e1ed8a16698a04a3a5e27e6e9385c145062a8587f1528f25c629750bac893a2b4113792a361f64f4d15f0b4089fa5c98a2a46c3ec9cf68fa38a30be3da344547b41e861950754a3c478a950e7e9788bec4c51a23c97388b30ea3c8e297ae88d1272f9074d05f508834b974ad10b8287b9b90711f1525c47a7e20a627bafc9424c8f8a8be24cf62d52e71408a312e8f11e4b9c552c9)
(k 9 16 0x13f8da530509b28c8ac909b32d5e518a307f51cdd4228c469364853348ce2af5584d9fc3889ba6d82a3648ada92af32c266266af8a9c51eab26e4cce2a35a89b1925aa8c28c57e469b3d8a12d5127f1428296a8f29626c99a0d92534a39ecc1829472da93ca646af10649c20d6e93ca546cf81a0418aa3558855a891a0ca125c51aaeba03ecac9b5acdc2b699c8d6b1b2464d91548d8aaba4825c738593733136958f67f12e5193349e82ab07f9489b99c8ca4a0651892c2c81a7f293fc1428cfa508b741ad5020fa46d064dad43fa360732ea0c3f8e7374da841119bc9e568da5c9192e4daae429f0835185092f214e82d92e4152355cfe4948351a044bc865225ca329290c14a3c8e3629290a5d56b315e5988f518a3a17374a44fe5248637234b848d5e4bccc598ca23ce32122e8392ea35592525f2123646d32195833f27e46e629284fcaf23e372390d945192e4dcfe234655788d262659fc45f6106af12e236559264b9c55e083cae4a38abc9747ccc20e521829b9b848e6e9b389fc195360cb3f418654783f84347ccce2a364827c8fa484ad3f526368f38c54a68a355a5307091a6e9b2369ba8c40d3347b2e9a8911b3193e10238a3e560e28f20c9b9fa5d6aa908d20c9b1fe4a19e97106af7d88315f4b24a24292a0e8e88c1441892cfc49503334dbeea60be4cd1e9708da9899c953612532ccd1e4550748cfaaf558af12f23d364fd2f4b899aa49b57bec92a93050a4a3cafa389f0aba4a3ca4a6e67238d89b09f23d367311e24d234fc0c4d8cf958a94f888a662665d67a6e7e9720627ccb3c89ea669b32e7e16a4ba6ccb479fe6ebd))
(br 146
(br 99
(k 9 14 0x2169727e7faac15733afa16c941493a7efb15f81a6e4dd230a931646832ce3631457caf904654698b5b3d9270f2c52d44dc1962230c8cfe1266d62a859632caf24f4906d292ff46a8448d494fdfe1ee7b4553f579c432d493da2a5754991b15574f222114553143d9667d1664b9965a0ab5ea3432e9b271670b3166e1ed155654d132c513f8a92ea17dcf410e49b155628c877d9119b8b53248d0fb46ae424d2da3a227108d24cdac53d91107155d1c5c942c91119f94757d1efb8a8a917a5785149a34144cb3fa84b928e1eeaf3d8af2855659505144b9499c432d0e4991e508ab1ec51eca82a4ce2c59185e88d1c526b910b1fc7149a852e2acc92344b91ab9046c8d0536a92712ca93a1628d1a29eb796cfea159cac5091140ebe4bd2b097b7c9c359961f556a9156c5968f719733152c591825c8fb7caca6c9c6495f54e2225dff3f246316220eeab28dff337dc1c59888a3df625a8f648369fc62a8c48d0eb350832cf6992161b58a8755848c3fa7e7fbee871114d114e251e4e2432f85cb52ead)
(br 94
(k 8 13 0x2164dc148d20a49936ab1567fb4c7f08dabdf646cff6992b54c7b8a926d5f3f55ccc69a0b21054aad1e2ac398fe69cdc91c6c69bfd3e46d3748d36b526e25d1b318671cd1a4dd1b19c4dd3e479cc194816787b2051e974d9472050522225e0a206975316627cb34fd039e8cb2cca8a4e565ac8f06588a4640cfd3737196ff3f895a5c88a469f46c4faac4f92eff69a844992e7d9058581eeab9b87baae47690fb578972bc4ba3d57334687fa4cb4a661dd3249abc7f9534ae6690a5da6b9)
(br 129
(k 8 14 0x18a6d2a43facc7fa6ea498a20537388b32bd732b41c4795e9b07ba99fe23c7f0fe90a7c29a9b3f9115642043dc44ff4d4f9b4888409fd590ff4d4f9feb39b87f0ff3fa7c94a3618a9f9b9fe6d26e2bcb333d1a27caf1fd368191a844d8ff121889267fa7c42c509fd3e51936813d88325656a8d9e4a4a1bfd2125250dfe9b9fc9f9fe94a8d6646c26e7f290b72569328c9b314fe12329aa8c44fea13153f372be9b88d2dc49b167ea1bfcdb0511b2055e1ec65aa51e314328afa4ecf3ea048392d52d9ea95187d10b50949629ec629378594b4de7a83a0d3e57c36cdc8da53234dad42bccf5c93f949fe13652d5f48d29579ec284ad51b3d0226d521fe4a59ea31fe102a1949fd66c9094a6e6e7f929094a169936ae55e3fc4c4da4a4284db4d3dcdd3ed3)
(k 9 14 0x6d1fc40a6618aaf368aaa0a5265ac551aac96905a490b5ca5c9985b42d3736836cdcff12933e0a813fa8491822ab52e1f48dd2491a84dad32921568dd2485abcfa5248150ad45355a5c90b558ff09788cdd422b27fa856a444b73fd0b8291b4dcff69c842accba79362424b54632d6b6595865196b5368ff4447d956af32ca99ff498383f95ec920e16e56b56784b4af4452e67a6c96c1c49a367d85196a2bcdb4f1ff075589bc44931117d92d3eea60db238dabd373f1263fc5190c3251e7fa5e5a10267926fb24696aacd316599b255e146b53241b55eab34ccf0afa9a6e7fa5e232b38851aac88996b50a369896a8c6d5591132d6b2b62aa45243fe0a1973f5255648d373fd426d7b94929242d3e444f79f8f77f9b485acb214b84e9361949d3fcfa56c14c91fe4b49d3fd5a9724240aa62473f948408db2b4866e29216e56f77fa84fe4144dd9226c7d49e0b110fe4dd1b4d9471fc9bb3e4ea112b49e6e7fcb546b3))))
(br 98
(k 9 12 0x28c44435ab689cb546ab292b529265b4c1fe5b82929146b9918369cc228da7f28e6e16c999cc42abc2287ba4a8c829b55606b55a6e8dd256a1b54910536a52cb06560cdda72b2924a433cb74912922cc60a2bda62635d20a2d4d395844c166f494f92b52531137a484fcde630511126c9327da64fc9f9bcf4db03206658ff7d89f4a4ff6993111341ce298cfc23ce32b257495592334c65ad46996b070cfa4bee3a13f51bfc3fe664a4ff51b4c264719987113f389450751aac23ce25252b9182ace28723e0e28d121ff2b67ad65aa922a958a4c555606d88cfd1d9b94907b95a0eb51498a8a924d1198a0eab9694929238cac55996224ad898cb83826d24cb0ab549c6572d26f1d9186d2b4526461f479234f64e427d0e49d24db2b0f224c8a0719586e53d3f27e97a527929a4cdb318282fcfd490791b49fd24ee8d07720cdaa10a14b49ea5b119f93d0839fcb499a47497fa8c48d122baa4c8d1146abdf6c7)
(br 92
(k 8 14 0x2ce4669a0e7da14649a617a25d66ab09728d66c920624c95a5d7ad342cf4698d32ad5e518859953e10af70ff42a5ca3598c924624caf649f66563d5425c9f95a2e4ac4fd2ec91464bbed8e4c60628c2bd922bdf6c7097a533950939578d388cac146d32ad5e34e23172569ea6303408b30c718eaf2dc8d95c8c1c54246bec51a06d3a4923292fb15e4992ed35ec54a490b2165bcad3e1a7495e849b4c7bacc49a228596e598973dcb6abd2742cd35ecac24c9fa489f98c0cb624eb32630351834d43a387325c44abe17311479396e25da634c97286ababe172b908fb1272b0fb2632b8a8fb0f649cae8f27139958af93e1955e9398c2d8f05)
(br 86
(k 8 15 0x4b9f655992204ff69cf428c979e87fa5caba4acc3254632ca4a5a9f69c5c65a6e6489f69c0ca4996136f72467f9fc4ad263fe9242e5a9713685aac4749bcb40b71d7bd249b87f94b2e56d34f82dc740ca819b929919fe7f0fe679fea312751a5ac90daab032cdd234f8ab46e7e7fa5d6610b90cb427d56cb10ba6a3ab9885c865a10ea127d966563d543f94695869c462e0e23fa858e34e060cb4fcac13ed388997170971fd42c740cda1463fa46c71664b58e9709b4f96625d2763aac7f895c6cff4fb4e931503fb2c40893948d365a7e564fd2b26ecb6389f98f573ed3718ecb908ab996811266d1023dc88cfcdab34849b9320653f93f3736c0c1c52196b1e6225c4dbdcd30fe26cf269c0c518ff3f87fd0cf24b956b331e9305)
(k 9 17 0x31d210eabd12e46d5e204ff63bec3693e0758bb2d154087fa147fc557ad31a67fa6e40d023fc9763863a5c4de8e9b5ead446cc75e8812f5a62f4548d35ecdc3ab1e5a126c72065e9032bcbd8db4c24d479f97a63bee2a1b5212cc15e93408db032f45e94340d4c28d21598939fd7a17a8f27e073782cc43fd6634cb38e863c756a31c3f96663c4c7b91146d9e40cc7136cfafa872b8281c666af2f4b32569f1278990534e571b05eb4e0eff25a91a4e2cc7195a0e23c632347f29e95a0e717db1e2a26e9f2cc2f656206523251145e361952d0fe41902c919250e22fb63c54948b6204fe42cda54c54dee939112067ea49fca4a8d660ca27ccfab946812a69b95e54d3e6d818446a67f5e927193534de4223451e5a4accb49c9c27d270b63c16622d42d55e5190738899aac7fa8cb5a4c5420523578813fcfe6987fa2a1fe0a46d6b491fe859059b9b42e865a14b58e9571967f82a065644d071fe82a643fa168590a7c1024dcffa496c4750a7f9b5ee27cff4b848652242659ba4c9bb244a62a1972782893c166e8102dbde56ff3f894a6e4d93f959fc19291c6d37a889b9949d22a8193b3cff51acc10649c9c57c4d075592344d4349d07659150da1c56648d51659fc4168e8ac9c8a88ad7e0a8d95882cc424cb33f93e32ebf2b85b1eaa44ccb0971fe6e698af34d969f0cb3f92e51acc5594d8990b9b93953596c710b558cb69937444ff098a0656d34f8d34de0628e4dd9f2742c9b9fe7f59a141a6811a74932e2e1fca359a065252d0ca20cdac929265bed8e18e2acb463bec7fb4d7b150fe5791b2173734cff4f8fb32d8e26c4da3c4d87b4b89b47c4469bfd7a1eccb1f644cf618eaf659fc5790665c2c32d035793ed340ad67aa1))))))))
(br 103
(br 92
(k 9 14 0x14226b0b5790b88a7c49c18c6d9aa430b3f52e23453e0b0b3ed5ebd091a34c549d3e24e16e469f358af27cbf1059397f3185c0c0c67eb255e21655d214ea5c7e8c946abd7a324b581840e52b54145787d4b942204a15a85097a975fcd449d2b5a84ad6a979b895c9cfd0fac582c453e7b054c8e0615e9f8eebd0fd4852e24a82c843acd4b69f13e16d1a17a64a533392c0e961fa93af489a4e9f40cf648cf70bd64abc49e4299a5c3255e16e2851a9d24e46a5c20b6146abd7a03c9560b27157918813060a8d3153e25c81a85525b9582aec99aabc4d51a1414451d2dcac8891b3f57aa4549fa16e46cac3295246cfd5ebd7da4c152875086709f95a6292a350511a85b245093eb58182da847ec14c913eb57b84d4b68d2d4a48fdb089d9294b42e620719391a5b95c143687b4285b4687e921a59ec26a712dcad26c957acc476aa4464a4ad4f9a98a25c2053e4cc0c468851c5021c532af24a9ea2a2a65231532a126a6295242c4f9532b9bc456a2f50313efd217211034844eaf6c213efd2d69f250f74693a4f8bd5252e1829d08d1c4c549a8460a7eae25e422229f11540a856b2b828bd40c81ccc5ba172109e8c224ccb6590885c8452ecb330c2fd5e8afa97332d499d3e07251fa05b2be831b5bc343b93d5e95e1dd3a234710712dabd422345bc843890e5b89aa1a715796d2610a3896c6d484b54bcad92264a9444a791222a929f48f226664e9254caf48896121b2b2257a971fa9f92f4748d99a4c435359988d0e25b1ec57959110a1236ae99cd60e242930e22698a16a28a25fb350e27eb265e13249bf432a34c5222a99fabdf68b)
(br 80
(br 94
(k 8 12 0x47a363fa7c26a6a2369b9349d8585fc4c4dc9b2b3fa5c4d52713b0b4ba0c4b89d4de4e1832b495032066746889c5499c9552194f527c9b9ec1964a8a9610cb254e925415fe26725266f59bcacfe93092a4f373f84c52b494fe9d46cceb30f53ee7a988a9cc449d1ef54187fa3715236b511b05a490b12f2b24e25e5685cb45ac1419d3a4791a23d534b09f88f99aa4ba09aa95abee4a4f43fc14b51523dc653fc943f96b23e4e85bd66e8b1254b905494fe20b491214cd1654cff254789fa0c7ba7e0bb3f9092b0ff3f0df6f1f696d4e67254e8274f69704853347a04ca15c2ba3cda3dc54e4f6b2668f37a2c8284fc84a9cce4a23d3f7a9fe6e26afb4dc4c48aa0b4926a5c9fa469b93790c96369b)
(br 89
(k 9 14 0x7fdecb528ca8a526d095c96361ed3a7fcd49889fbfc9d92a6f2112b7fa3627f259b8a4cac85cdca5a4693a17258e92344d373fc2764a1fe6e275379593790c9c37c2e0a6911b26b295194926e94a2c2da52af46c8da53033789fcdc1c66a9d498a32a40e25b40e568dcd5fe8d1138a9ea216b5257150919fca942e0725083a092742e9691bd6523d5231368593f92cde2244c44a7a2253da992594d2c4acb610a338e32b8194619e36bf1fe49637230b62d4f6224b5458b52143dc45577b8570fe6d51cde6a17ea326e7f8a4c4cf6459fc46d2ba99735265e17ea346892c6cc622c2fe267b14f51d37a5cacff3504a656a39f97b7b9258da6c989119ba269284ec95eb2710325693bd56a227274dcff0b82a04929ea3d525a894b9e8aad453d3dc4aea22167a8b0c2196a24d67aa39b93f4d49b1ec9bc2c22a92a05353f89ecd4f536da48a8817a90b9ad5c32c8424e653d95d2a53546915415353d52540a8e524f4428e33113551cdd1324e24e57b296590c96362567f0438fea392aa5fec9)
(k 9 15 0x59482a244da165d27a26aca2e91224b0513f4dbee364acf594abc829323ed021033d41e6a27a814dd299392985ad422e6e4de523145253762a2c57a6e0a4a646314af1fc9b26e8b88888a0b374a5260ab96d370512ebf0fe3dad5022fc2225542d16252813fad488a468d89b40abe4215e9b22c45a3c3f97e26c8591648d363dca55e8117e18d6a579362d53745c6e6a9f048eb623a949a494b26567f49848cfe81518932561358aa0a8d20ac545a8d8223c8d91f11204316968b1079490b40a0c4d4c53fd293d836ca51b4c9272b27f40a8d6a49c458f641c944094b3d895c951642d072907128c3f9ed029d16a2d51618b4b48d471b5782d89d2aebbca43de526d11a813fcac8e91b4c91a11b9ad044fcae4d6568d40a8d7f030c9959f6102b5a488ead4c59b87dabc53c38cae6690b243492940ad64a227153fc4de6a8aa4ac912b3ed372567d8a5cac8b9bc74d2c54988f18b3715e5262a2be4a810719aa2a09722c7f9f96595ccd2192b253621c95a6e928498c52d6932b08762cdd258e9a489a6e46d7e8d1112072992929235418a895a2715253255aa0415a819a9138a86921c810fe8d92b2546a9)))
(br 100
(k 8 13 0x5497a1265ac0d022f426e66a92d622236af116329263fc9fcde22a905fa354617ea32d53246cff54c0ce3251254d83d8389d430a53254dabc1565215c26916ca0e365206573aadd32102af3042f49aa0440c955e9b1254d88124a8b3eadd3a2bd030e2970e2995a88a8bd928ea9b0752d682609f41a449cfd379089b22d821364595e622cafd306826504bcae9b57941819c5530d05bca532093a0d03295181c536af0a395adc40ad61a1f422d6e99106af1250a0a475b40c355e9b5e89b11a29649d06b540a8d66f526a13f7da4c9b5789b2bc1fb299ba8dea132af25c4b9ee930e29b3b89d102a3125434d224aada04713da4e062361c6568724a8883a8759aa2a714955e9b24a9b81c4eb0da092597a4d52204408e28726e86875137889c47aa05464a51b21a714955e9b1ee435373f8978f6812470d57a4d66ad)
(k 9 14 0x9f1eabd0929f4893d57a970449ea24d2d079abc6e1a8b5b8282fd4b8f53cc355e10a92abc2249b57bd57afb0409fd265b8a09fc92adc838193e11b98a244dc3428a623f47f86cd5253d57a504f50e240c0c7a87aa226b62a7d46bf112888e23d4419353da170340842d06f5222ad3153e10638c3488a5228327282b747bd44b5032be42253217a8505ea831ea96cdc7a9c61a8910388b151611e4f506f51ea2365723c899ce4240a257ab51663e8a3928ad24a869029b1259988990cb44de1a4b64abd4b83e9128b26a46dfa22c7ea5e1a16e7d26e4abd099204935691b2764a0e27523aa09961aaf22211138a2d5e0869c6671d09fcdccb1149b15f623406599c94c58889bc3423ccb255ea6c22a62d244c9c44c91b2581840ab496c94c588a8d7e113212520ff23e3a9a9c656264a09c61a48448d4b94a064b0309b832d4697253e912bd2164dd3e256a322cd24dce223a96a264de922064aa356847cac7da9238a6e8b62c456aa91522bc9326d7a3e84995e9f628a92f44553554ab45e915195524dc345ebd426e89af5124d444ceaa9569ea2a49aaf61b2d4b93727c20d470313a27e6ebd1315189a9268d4fb1413b2d24e5681ab428d0656c4f9025ea0d3a2169f13a44af66ef58288907ecdc8344adc7a95e11657b163b0d08945889136f5040a0d370d57af4476aa4362a24d8aa97d89916e28e6a8115a264a08719aa0462a35470312b46e0a3d8d2409351eafd0994492b46d1ac551a7c56a1a629114daa57ec1))))
(br 98
(br 76
(br 96
(k 7 10 0x2a49b1038288b509a69f10d40d060fe9f22d0346adc24c3fadd2a34d3e1fa831067f54afc3d61a3d5038289f0ff27e6f03468f51fc444f58da7cff699032067a9633d4ef1b1f695a6eff0933d6821dc4d96c341066b4fa757e2e48d9fe1ee6e1fd3795a549b97e7fc0d42a3)
(br 131
(k 7 11 0x17e69c0ccb1565f96a56c5f9470332e3a711ea658f55f9a631c8198e8d18ebf34e6b312062ac3fb2d8e0f67fcb4d3257234a8c72064f98f5d0de4acc7919fe958e85f8ff5187fa8d56951724cd568b0f5398fe9f0ab22ce2c79aa847f838a3cff5a8a35f88b1524fa8d5627d1717294c0e464ac2fc7f95ccc54cfdf60fe47a2c0e28f5aaa5a6038ad5166593355cb40de8b56bed8f11)
(k 9 15 0xfe24d4695126c710d27cc7558c75f83b98eab2fe6a18eab7f98432c519dd565f865cd4ff24d8e7111e5597e4a8a381855bdc7f4f89549851d469527dfea1065ad4ab458fb12b51936b50e222ca33de6eab0a38dafd2a2844188d9466eb508b15f4d5475b3de6eab146bf4f8b50e29baac0b3371c656bf0bfa38fefb63c445fa1a17eb50e25fa8d2a142699fc4dd7ea34f8858f6bf0bf51bed8e27c4fa0c63bec6598e3fcb731ccb38ad4236a34fa1a1c6061dc9363afc13f373fc8eb1e9222c9f1f6c79aa867e8917e13cd31ce66156f7256d31cd6a4a4ff4344357e4dad465adcfe21a959374282faacbf49d043f97f1125627e7b1fd7ea1518558d31cd366f10e41afc5fa8c20c4e9ad7e4d9967f548276564166f0332c958a386851c350a65886ccdeb4113734c4dcd6a31fe560f694cfc54607379295b4cdeb1115b3dd333987fab4fea14f8518f74cd5671106958f7030389ed7e1bc86a6a7155a4c2d456c16a207b55ab682cb0bf1ee924ae5a8e8cb0e32b1ee56a8e7b92c441e47f5f9961fc65bfe4a1bcbf1fdf61c4791fc7395a858f230a3829a65f83dc7f28e82bf86851c14d31fa1ea49c34beab458a32dc9a8934ad29445fa0ee5f51aac2adee339a63f89aa231b4352951afd2a56c88bdc9488b1cc86d06d65b8819ce461ce233325282a22fd142698515b9fc17d1a698773d5115591b4ac7b1ea889ad7ea34f89f28c7f5481173556a84c29264b55b050de1bc8893e37b2cf62233f27c4467e7732cbeab0775192624c77558933dafd8f31)))
(br 91
(k 8 12 0x222ab09328288aad5e4593e13e5b81a345187d07328a34894fc142761a0894f9a57e4ac26e9f36947032069d82846c95bfd462e55e9514648cbf17f1341e6a255130b63f8e6444d7372e6569f2564dc951b5360e636a6c99a6ea35f9372e421683949729bcc60b0346b045a8ab2d44a91248d075a9a63a146bf0a34aaac41c4951d51c8cd2b58884fc8cad23a8591d518a34fa260a2367322c8d91e3049bcfc4a66e8da672339a6c23a88cfd475f8bf2573f94891933609132b27ea5844cde572929e48d7e3d5119fc6ce6a320a888889b6621174ad7e9fa8e4617ea383aad1ad1)
(br 85
(k 9 15 0x1152ae51a67071ee579472315e45c45050a21463aa0a520daaf22c3da8e228d11105d3b8df333f55e24d11235464cc839a451a6657a3517170459a63a0d27b2467f9b60a22d492541cc8b9ba0a6d889110a4cce228b222af8b81ed5e459a4458b607b95a0ef742cc35724683ccc3de469b931698af3dd5782937889b66a9f12b918958394920f351266d12b4d5f61b67e91a0e698888720c931272322695c544fd134ae2a44d374fc8327e93369a60a1cc338711dc989cc7da261de0e679a94441ea63fc9ec467e0e723ae877222bfa493d0e6bf3d499c1e6a5f0d22fc96499fe4fc4b48cff24e0a2570548c5fa4e522bc9f4fcff889b51ac711115e499074f51588a35162621b5428d0af11657cad1b114a846abccb0da82a842e935414ea17c6d46c453eb920e3f6622569f9c43887119638d3cff7dc542b6a338c1e3a24b3f1259f8872827d10e4591e712e93f28c547d937989379f87aa7e466d1f64b53e4fe3b0788aa4928e24fcf624d5b09392cce460a3254b438bd60e48c4e66a1447b1b64aa14b4256a391bd42a5ea7594850974ff15b508a331d264fc934b667230ad1c4d218f2556d43078e8f50a323e5a1b526ad1ea49a624c449bfcda51c7ac8cff3da349398e10646b1e4623469116519ec31c8a3fc939b9b67ea18284a9cc4ab1cb78fb4b68e8b0d2569424a84f28e3f46a8c0d246c960a6d0829a6a12e9053a85111e6d0e623cda28cc73d9851b31055d7ea79134967ea334c4a93346b1eca157519a75b1ea92ccd3e8ec8c4fd462a6d347896d1c2f93f3345828cc7b2cb51d1d52a1ac69d6c699474726a928a39c65b3346c1e22d1)
(k 9 14 0x344c11a22b582d31a2608c16985f96ad11418692d32e6e10d42ab5a6c11379fa2a608cb46e463fc89236524cb56c549bc8c0feffa49961164989a739bb06561fcc722ccb83a84d31d095609525c8690329d55ac10a24c5376086536aa5a62b68dcdcadc1c3da37230ea52507348a24dcdaa926e91ae56a4c55f50443a3a3dd334fe4a7ac8c22cde4c48ea6a7eb04e642d5b3dcf63d49fc9498a7e46eb73536cdc69a4612b8ec8cc19b8cb304aa0fe9326e43b2c7f8e63f51e7b56869cad1308b608f73748e366950c444a498c45a69189b31c4da36735f8398932dc8d720a2731118d8f5444d6a310a46cd20d72328ad5a234c69a4d152ba28da32d0fe5192d95d04a0a9225451b465a2fcd315728e37379ec442e606a49a21ac8d9fe950d7372e6571d1372671b3992346d5e22c44cac5fc6c969263fd375f9ad461cc3995f235ccd5828d1353f89fa2c499a4da0db2b26b1b093226af035f9234d491c6d5e26a7b24a8189b22e7e0ff11959b56a2261fc7395c544c515458ad659b58e2571113528a7428a3446a84895c82e51a26f2936cc44488b1fc4de526d5087fd746d1271305b49ae51b2b17e28d1b3fd120e65d2528d9fe6d5092b2565fc4c2255b51cdd1a1fcada8d3a1cc4aeae5b28d73356083dcf6a11420f66928646b526228451a7e693dab424d4689075569291268d51b05a305))))
(br 123
(br 100
(k 9 14 0x12b69aac0febd2150288982b30f631d560b35fcd42ae7e9ab1e262caa0bf44ea53051fa2cd0a60cd42fcc19aa542a495948955586942c8d63c56561fc4095735226bd31c44d669a9573f47f428c78a860a34d307b5f9fd2b2b9ea84358c73d9563f52d2a42ad673515645b1e26252a9894acca3c561755182408fd10a8a9379a9fd4226aa16392b3d95ab43f57a638ab839390af2156694bf440885508b3a0cf4388ada8c5656b904d527295f92f23cbf5588acac579563fcd5522169d15a235724dcad2e61693083948834e972af8193512a5c9565b17e152ad3a8bf2b4954dc5faad266d0659b860a343d9b4652a64de16ad25685a56527f598a9a6b1312a38aac568a955891ab4f75b07b4a8e2468ad9a8932ad532b22a2865e2ac368515552a5ca4d7e26449ae4264f657d16ad57c2d8f3125260838abf6515f2f988579c4970e2b330682133410af4c8af2a70356cc42a4955985b29e95a4d5624d5a262992d4ad579c415a932065ea556657b066a15e810714b8811c56741126c17e8ad0e24a8955e81b6572f49aada70d)
(br 94
(k 9 16 0xb53045a840ad67a26c8d34d82951026392a2665ac4553251522fcd32d51234cc2152bf0b24488954ad4d340826d2b4a9129f60c340fb254990a4c89e863a4e0b2b4342a5565f9a661a08b3216bf23a06ba8c951b2322ad327a868c78ad04699fa3f69292c150209f98f3748d1a82c9622b9040cae2a4756525a8ead46088159a462fe2631e0f350ff2686191c1496893d05358985598f592065715a49271a71d25b1126e4f97e1831d13260cd48eab315498952d4a5c55027fcac2d515a0a2222b414de6b139e93d25a31e0a2a3114d51d9bcfc1b6d27eacc1373316c95b1ea3232b2206d263c544993f88a8e918b34fcaca229aa46a3d44598afc75359fcf66e20ecb63859a2c4de7ecb7f9fc4fed2998b37e8d3415235c87eacc888ab9aa3b3f9b8cb24619e7eab2cdfe41455c8d8e61097998858938eda448e069fd84ff3f8ab22d8e9d92a843d916958409fc89095cdcf6a12757e494a6a471311a7e9ac4b846cd646234fd1fe0b2b1830b0975aa0a8b21643488cddfa11250cdcfe7b1373d891cde564ae1ad34f817cbf3d91624a813fcdcff1053f96a434ff42a7c9a91a18c8d5a87fcacfe4144bcb645cddfa9711a4b4fe9d59825d234ec9428449a044098499a764b371251132f5ac3536d1)
(br 76
(k 9 14 0x284d312357ad42bd360fe69a16a1252af2e526bf142989238ea824d4fd34d0b94aac5f8b5568ab8382056a28557139e85593aaf0b59bc443fcfea1928bf988bf414852625acb42e52e216b955abc9285fcc66a3f60a4d4a4c151220460bfcfea195a7c60865ad55a2545595b3598891abc1fe2296afc1164d9573f8888165ad64aa910534d5a2850534d72246a107132c389b66292c155e0fe36a4c20c5ca6e9398c2c569055c9ac496520db259ba6d7e25a8ed841c69296a6b07142408814460f3d11e7f9022e471204d7255ac0c24b2b3d84495a9ba2c4d55a9bb2d4242c96838c955e7b5f891a0e2855a28663352464d60e0eb2d3f491cd66295196968710e29328647255587b32c0e3250e2ad3dc8c968e3070af3d92d4591d26f3565a256a156444f62ae47250cb2fcab509720f6bf56cc60ac7063b2d2d18f415591d12b4116940a825ed4b4ae6260cd57e2245fa065799681112a89c56b0d)
(br 85
(k 8 11 0x141205111fa3f66a31c65bf6523f446b1e233111a2bccb4089fccc1a67eb531e23250ba5853165859d045a9c63a1facb4d51d0757ed04b540c348a92b434b31fa86abc599522cd02cb948436827508516693ab93f2cd962cc469b42a4eab50c2fda4a063a09338902b38291516b2508d2a482bf67eb388ae4549294f5310bf46c8c3fcbf469134ad5217f2b85c558e31c6705b95bfc3b8f2bf5981b4fd82885234af9aa7c4d60e4745fcd4da7eaa446acc91a0e8a92a22a92976221b60a1b4711066746b1cc213583aa49a82057e7fcd4b6b316654915414aec951a495310ee33acc4091b079ab1d3aa1)
(k 9 15 0x12d2d460b4c5c84490abf34d8234c5f9ecb31163dc1c34cba4de4615a7f3f4a97f93716725255272b50c745c826a92ca51d3facc3f9525253723509032849a95485aa450a6d7e154a90b9549ac55d296885b2572922a8b13d2ca3a44d25949ed427f5a84c66a8aa842b48ea56564dd2b868aa9359bab6064ae92c12d5a6811120ba812562ed0572246af2e424e1626e734dafc3fcb6b35087e98e42afcb513a7facc2fcb92d4bb29689354f43fd268195e9526a455354f495d56527fa84818bf48e56b90bf48cd39ab45828d09b5a97e6391e988d3136b5568bf34c5f9a6ad6089b9373fd6c5696a8b2526389ecd66f0b252263359ba6d4211685cdc54c8d7249498a7a9a89711ab31ee4b3726e5998e194c720e89a7a6b5acb41ec5aa6e4b2368c4426f351a703568af216bf0a4ab67f40accc7508bf0a194902c126e9498ead688fd1fa6b22c81c2d72136bf2d41fcca1ee527faccc70d645a16b907f9fd6631d5a11a935c8ff1ad6ad1928b30c2bf2b55b0c25986156cdc2fcc3250c2204fe4dd362cd1a7ed241fb3750869c0c69d5d5ac11374989acdeae2b4b5968b32b4b5a4b44344818584b9125d0b6c14682894b55e5255d02937eae65705)))))
(br 133
(br 68
(k 9 13 0x752348110215a813d4469022b58f359ba849698e4c53781afc3051a253554545698232caf98cd424e9bcd54156982f540b4c46c81a04975997e485351ea55e26815788144c9490331236f5609a212baba5c1466a40b2c9aabc9ac0d73050fe116b92569aa055e3d4d15a809598ae55e4fa3426f0332ca08fd9bbd53e4c55e81698d31294d4b59bc0d7e27caf26f0326e8dbd4579579aa062be42b91035f8d34fb460ab71034860a243050c72beb660cd5722fc51e42b916a5c8d340d7e4ad5e1ec9363d6eaa173354845c96ac71a64ad2145d5e8185a9ec9363d6c428bf2bd2a172d39ab067a2d4b7069ca440da71badabc2765a5090382b05ea3d44f97e46d5e3f9fa9512ac70af2fd2a7aca42bcc77d84fadcb92528d972af6991b40c1546d49b1d7f35057ae64249d3716449d5e5fa046d486070598a640baaf4b89731d7e0e6af69905899157d8b516b3704cae55e4fb4c34d729b98ebf16a102b517f214b8b55798f1317e5798efb9e83fa6c819a68dafc9f6891b0fda0863dd69a95236639a67d8bf254c796d945ca3663c5424e63abdf627c3f572af698d34dc97a6f1b31d7f350fe81a4224efd286a3c85721667f27c93abea62a7279bc16623ec34e4f5331c82c6c142c7978974d5172dcfe31c63a4cb707ec9e8231e9a31e6a5d4fcddeabd)
(br 63
(k 9 17 0x27cb7142af16e1bca92855e7d84dabd9245da7310de7d89eabc953d59212a9f69b042269ead696b30cb5a96627aa15ea5c13d40ad449c4fc0e7abd508c927c5492a569a2b71a617606bf13e206bf27d42bd98895aa45095a9f192549114f9021a73d2229f50af52e4153545c4fab42853e5e8bd22efd44d2b3d22e4ad177ebd44145095ad34fb458211168888a84d15e9923245e93ea134503270269119ea04bd50898a4b4f2d5921255096abd68c0d6737045cd34dd027b20a8892b4f4f540ad44de0620696b329a4d62a59869a6e6d29669a6e7b1039b957a5acd02ad5085096ab3688699214d48182ab482b448a9379a92782a8582166d112ac15b8ad2fcc120a16f4f6990312a7ac5d7f314c9371059ba849ea54818b3a7c948b92e29717095a7c9d66f512a9b8af8b8952a4b3a7cc593291664b82dcbd7a84fa5d5a1dcbd20d7f314c8bd20aad17b313d5820b39b97e810ca26f2526a263ca4d420aaab52550c545b854abc3dc0d5a2fc3dabd433127a25a95284bd98b059217ebd68a746891525d4226e498971254f52f3765a857a13d2f596a107365ab43eca3c1449505afaf542196971379aa8496c155a24d7f314c8ad0717aa4a5f8ad45a841c5525697e2b4499c55f311525a8939c493bd511569375fa5c28f253792e51d7e9bacd92c7)
(br 78
(k 8 13 0xbd3445c8b92857a68c9c256563262e2e57aaf26a8185c9829f03257250c54b6af9585ec54b309f5eb05ea3045eacda3570bf8ba06688bf2bd7a494f53ec57afc7dae4578bf2be2e9a97aa117240e4a56b262a1ea9f1525f9312053f2b1ea17f315c8bf50af52e22e819bc9727c6492ebf60ccc2e59225d564ac82cc4559662f52f25978ab12b2dd73054f84c5252e53e975f84c97a2843dae60a1ed9331064cc44ad93255497a4fa5cb357c846493e204d126456942c9559962b40de93989f6b9156d115ec93d84a8e2ab1f65fae445893204206ab174d556a127222d425c95ac98a856b243265b253d44c849ae4ba4c4f52e67217250af45ca65972f15a549729f17238afd2e1a33932c9cafd66c7)
(br 73
(k 9 14 0x5f0c1549666f262599824b881142bd345a6bf0d3414953d58216660c0c5e9354466260b4c93a229a8812f440cd67a9750860a2c2f5119885092a7360b4da29f1a612e69ab49092eb397859a842b5a64baa450893c155a4ab053e30450982d313750966975f84093254bd469889b060a1138b9cd4f64ab4a79a69557ca445898b262e68917344b3a788b17a6d06497cdad30956497a54c545ea5c8992eb39797e2643eaf47aaa44a6629557aac0d138aac599bc1ec3ab060a9f4583052529f314de0a9f2fe06152689bc204952f4d12fcbc3050abf698bf2662f48182a7c20a774ad7a5997e266bf2af054fcd44d495c15259797e4153f214b8649a73d2b4bf45c4c57f0312a28ea7c9dfa57d5529e5688138c549717ec1999152cc16e2afb34c40a2a60c16af2b2525553da0892af4ca06540cc411d0ab364838cac55e56c12cd4d28e196973182c855eb9142193315497225c4c52a4c915509a2ab0c99292d0e2c97a9a2a919232495c152eb914268898a4a9e9ea6f64ace5e263054dc9baa412f2b26268cde0ab94f85cc14388fa0f6655cb255e092a62af38a34953441f52e0fa7b57ae41319589cb262a71369151c52ea1020b2b36a84594da9598a657ec7)
(k 8 13 0x264a92dcb326c2228b1321a2f52f52a65b1e62ab0bd4a8c9568c77aa5c3d552172c14c93134536116c9598998db312cc59b45574f18e18ead4b89b065bd552975e831d5a972624ba6c254ad2e4f54592e63acd9232464ab4599965eae44b98e31d973107154838c54b34c592f517ad155cbc6084d92e7d88aa2c9789b255a1f68298e55a649488bd6c838d95663b2431df62655695988444b7222cb1c556a90c14191a1c47b2cd3656c94cad2ec912946c4aaae6260a65ea12b8aa62ab3244457a445313066a305528d16e56982698ad4adf6950c941662995cabc3052a12d4ba0b311a64baa49089aa5e0a4f5a6c1568409378898eab414d313769aa446e0a17a5492a56cdda6c17a9153052b15e8198f3122281cdc40a0688ad44d55e304a7cc607055c8444f6c72d50509e92af560b4da29f)))))
(br 138
(br 100
(k 9 15 0x1425caf45e952af40c4d89ea633507b4a95b2b16f031824d89b22d6f0da390d172bd40cd75715a5c90da085115b412366223455aa456a4a9b5085f90d40cde9b2dd833315e284b92562e20434b04af0814aade1a204579ec8d0814aade06a308b11643906ab50843a84869428354883a0c7b1f695a06459463dc9450ae51ac724a2a48156942254ad097c5dea4ccf54a86d569c42272f4fd162a54606d47a5f2b45da6a1558235432b1521465fb052a1b44bce68156cc49f8a381c94284da28d022b4a35490349c95b4ca34abd65225c98c0c598d32aeaf95a065b22e2be0634c5f95eb75eccc9591640d0222251284814aa8d724bc7128e51ce226cd33d84dd5d4b169a7a96d397cc42dcd35c889972612055a1665b94695146a912e51a6657ab4e34115a28d2a12f51a54ad38b061a041abcb34688f54bd44691154a544a90215e8146ae43193f06947cad5211f2b46a84a08f62acb34a8b927eab12f95afd424aca12e45facc95a4a1b5eaaf4689294f869eaab25f2b549c58e931033055a40cfb1829c92b2b17a95a07255082349550cac889821ed5a1174ad82a1445034acc49191195a0725152282958b8a925446a828111a4fcf6a1818a91ec4956650a3469a5656f59488bcf45997a0f6ad81c95fe11a5a87154bd4888e2548811c566951160f547a0471102953dab408a71b291a598af7d8599c4ad45a858e1ec2dca31768e3895f3ed2b3dcc43d89d0a3998a33da56cac1065608d3568c141840b052a20cad9ea57c5c418812a55f2307d90c97aa8a925c54b06b73338d061a7f)
(br 94
(k 9 15 0x11b2acb531e26658d43ca825a9347d0bf3f98e5ac9426a9f4be6205d89a7289a0c347da461f65124a8d988835345ac950288bd4416625350213f330355493e5b5344bace822229708d288c240844656af2572724e27cbf95adeae5b0e6111958c65b5784acb6af698a934d962acbf0be5482dcad5ed315efb5bccc2357e82b1d26494bf0c782cc44b9f64345f9f7330ea30b1d52468bf3ed6f414eae47da0a1365496f2d3ee1a7f90d4989727a4a9ea8696d3a21a1530d96a5c3fd6e57bec14137c34ff5488da253ed3998f51a6ff26a4d64627da70d3fb04938cb818cb99898b2da63d45991e5f93f490de4fa0c4793e5fc4e3622ccb13369bedfe1f68b11e4f92e98952cb63847c9c4d92e3044d9ee8f571562fc8f24a6f4dccc478ab5488b23d1ac74e8ab25c175565c8b94bc9c26d1e7f89f2fd730313626ce63ed162a52f3302a9e51e7f9034acf511eab3fcda17cb91613685b4acf28f3fe66d320a8996b24b3f44d5611e8d2a6560db27112a965b1d264cd2714757e66938811a5a72b40c65cfc609ea9291d415230f66591f0310220455145264ce473fb0a7426a7e478afcad17092a235f95cfc4090534a3d1627d4141449d3e92c8d96c719692bfcfea1)
(k 9 17 0x4c51d1ea8d0d32fd122d55a15ad30a32b6c3237aa045a9269885ac94cb569237ac4417e49aa50225723888934451a26231cd488a360ab908136aae5a98e22ca934caf15b6f116659b4b5196c72b82a4b65ac0c9716aaf2569ab4cc7ad84d63695b4c8b26ccb998495364b9172532b69afcb311ab912332d52c749889a0440acc49502b53fcc718e82b2c958ff3d8ff6584d4949ac4d02ad3fa8420aaf2d9164e85491a5b3593540d1313a2848d2fd055ccad0d4989d1ccaf22c65a5686a6a9748c46afc206563d61ad3998a94b454afc9ac14526aa9e87fa4d2a8d25a7a90d49b4d4623456c14698d35692b4d543293fd0d3fb042049511b174d50d2d90d4d49aa366649c8d5186f1c49aa358e071a3abc1c55e475973326232cc2408e223aa0a048d50b1d5211a93a8cd345c3491ab31493781a67f11414e2494f54ad353fc3b86d39afd1ac710225e8ea04e210317435a61a72944495c5c4bacd1ab913143495ae45cabeae23c4a9722568ba7f1138abe6619475518951c4a12223891d235432d07198a1b4163aa526ab0d24f9314368216a9f05aab47da269341408fb16a7dab63a22446d2998a5440a62f546856b4c4a9eaab11e7fbec2d4bf959967d9fe22434f5093283035f840a8c9f69881a060a4f4aba06812a4519ff4946a240fe51d057e205a615f1b3fd1a9560888bec4ae3ad31f6256a323aab13386a3ad321a4ae3afb49a04598204b72b4f89d2248189f95a0547050b38195e4e88182555f579596c8890398a5622df73349a3572b7)))
(br 78
(br 153
(k 9 14 0x30432d2d609fc9aa4a7a91d658c196aa4bf09a9c49b4083d50335475a2143250978e9c427e0e2055e1ea811ea92cd492c752ecb54aac10d45b063a5589a8256aac126e06815fadc40955494f5548a114325152f50d6919f6b99a896b04b904bc9526429eabf0ba3892520f3526af55faada28d05bc867a2a47d97eb7868558ad3f8e22ad6f212a45797e548bf2ad6f0daa8bf12e5f95665ab45f9f6b910641c71558309032341d7e1c52e146bf60c366a2fc4f95232d8e32e07230ab2fc8d9ac1c5fa5a2ad5e1fc56aa59697928a0c8455c9c579565f983352342acbf83828997214ac4fcd52e60aa5ea9925a508fb6089b6884acc4d117e3065a24cff182b77dcf4548d13053612a513056f0db287da247d982a1046a5d077dae460896a5cbf2ae0e235f6d1089a09a24b5830d9a868a34b70a11429b2de5a2dd4d4d5f707065548b72357231c7f509a3230655497232c20469659fc9b509a2979284fc8f4dd0426d4268aac2e86b4cafc608508ba4cc968e30682494999abec494cb549363489ba08ab2a47f4f8a13449946c8deabd1654d61a15ea92f4c740e4a26c508a94d61a8326ab90a25966240d022ad429512a2858e26d7a16e4dc865a16ea30bd2fcae46a6e0725838ad2e44d8569cd2396a544a9425ca573504bd535493673908a926d421525792a5cc844ad522f536a1b2c94348af12a92af5369ac352e26aa12b49ac344b5652f4fe21b032f4de24c9b5f8499fd460bf3fcb6771ac165166f5ba5582c9)
(k 9 14 0xc1284bf0a1485724c583050c78297e9918e242b314148d0282b1d4268aac5c95a2b58e4c498a0ea155b24938b3578b328427e6ab9166f5156d1ab83051659a84f5182207254d441a0e59bd57ed1518b912b9a8f55743fcbf3555a8424aa14b49bbd556d163a348690daa891a5b079a8ad7a9072bd564359243535019596974f9035f92b1570757d542fc4bc9f65a5d32f590820723929eb1b2cc25e569325e1ad3e50b2c68896b441aa866a32d2a246a1246cb928cb7aaad8ea90a9346ae15af51d5059094616ca324c54a842550d60850502a35fc0c5095a273358690392abd929b08d919a210749d2f2d60a0a1ea32d5a970cb5786f18e9756c1481856a4e56bf4c8953043061a40e4aa92563065a41c7b81ab463a068b8c19589b1ee0e40e4aa112b2fa0e4ae4a24aad31cf6af649fc2e66a4aa4a265ea2b4f5242a955828d32f55f865a573119651c0c32deb21242b9828812552304aa6e07076489508195d2ac90938194624ca364afc5cc1582b7))
(br 122
(k 8 13 0x28d1a5f9a6b72acad1025b88b31c45eb681579563f4c7598b325e6d25e1fcd33da055a1663da0431cf65596e514ab246992734d5634c7e9a6a35f8c92acd32fd6e204324bf2ac9b34d035b4944c55669a555e991364f98e45cc755845cfc4192b270fe2b53f0331d66344b31ec9707b8ba8cc71370334d7ea1097558979693f12e59a3495cbd9228c32cff3f11aaf1969f91846d3c90abc9b9969f21a90cbda6a9)
(br 146
(k 8 12 0xa932465ae4468d3548792359221a639a72f1ed333108d91863ae60a64863aac63c15968126695891ae58e3244c9730513231d7254c8e7f111a63f4a31533313e97a46d3958b92fc5c97e9f12b1b66e28e46a9064bf5163face7e246cb0cb91bfc2a52e2a64659cad8ea1099d2d371462ad8f23468a331e0a1725ba35a618ea11469998e8d27f052669fc8c4dd1ad388b44414c959a6691859a347b09998e8d5c86d4cc3d9fcc750a7e6e2ccb713646c8c2345c9a2b7958a14dafc3f8a151c142ccad3f865518b34687f3db267f03)
(k 9 14 0x90cf4182d39ea5a89b45310a95597e648b969c34818812a52131e261565f9a71d95864aa4b719260b4e1a18254a24559a664ab4b90b92a556648ad2e5a70d0a923556304b969b44eb551fab2869bf572688ab16e235fabf3241029f60b4e7a4754d14264acd23123468b72357e6491d11d40a7da6c1aa9572bc54b1c8b8c9908ab68c9e260c72bd1aab28640d6ebf16593b248196532e2ed33f662264c915e9b04cabd5659592b73f464982d386a542e4d1558995f8996982fe62995090d12b316490d0ad55b4495a84d20a34aafc5697286b4c5c9665f87f34d2aa10b34a8b32fd42568d35cb24f6304890b32ae7aa118e444c195ae425d5618ebf89b44166ab2fd42688c718f4f2fcaf5c860b24ab156d31573f0c2304dabf24669abd2b31468c10b63d996458c795ae463895a5546d113130512569a211a555ca5a9708d5c846a8d2abf10d609314a896b055a2b475255a2d3127b69fe3d9a64dcd3206abc8e5649d0331c93a0663c8c36afc5fb4e62a14fcd440cc756d3f5f903608c7598a13042fcab27e7e8156c598fd4fcdc69b2d5a3f4c713e3f5666388b5d02bedb574fcd415e5ba7eae519fa3f58e811023053f4598e598972dd3f215c8b32dc28d1a5bb04ad8b79bab46992e34cb6638b751ae5a24d4b3172c714b4fb46261b43f44195f575c9575089baaf2344d2756cd49384fc9e6a1fcfd9facc4bc9f4091a13e81234959b542c71322fd4214240a7d5a13e8113f355cc0c3da5e2e45caad1a17256d2d2b4fb466305))))))))))
(br 122
(br 100
(br 88
(k 9 13 0x4c5292631b136558515829b2ad5e1f725043a89827151c5457841a8d6e15f1707157bed3620c7109b57947170a30f2af98becee146b78dc3485a2e9489b23cab8889b07dabd36c11115aa5e362d49b11a3ecca19537251317d96a21afb445367116a23533222b5222fb9fa0e2aa907fcfc4da9717518a0c948bca4ab9394905f51c5c4b947258dacc8b845e5e57cc6162d51712e42d663dd7459aa6223fd1128f27166a942e3620c2833f11b49afa964a42ed24a7250ad96d4b3f85b11a6b5192508a714989155c5c5251e222a94342ed2506b51511533f519270e2468fe54cfd1b478890a99fa0c3f9528f57bee2ac718e1028312d63d262a146ff0b7518feb331c454f60feff47d6628d9e819283f95e932dc9f95e0fac18fa6e1a2cc9b1371f136af33ca298e8d89b9bc5e62205494341fd365199e26c2ea0d5f330ad26e9228c9b9bc5c4188951936b513f41a469b951a489b1666795f4342c39d45024dd2354c965303)
(br 103
(k 8 13 0x519171145482a167ea2a5253f3f42d535419114a907446932794822e7e7ea8dfeb31539889ba828126f318593724b31828546828f889250a9a250339445fa2bc9f96a26d5e711665aa54ff8aaf425c99a6d5e5184b9c56a077a09c55a2d4389828b4a88f94197abca09118f94197cfc4589b568a09f69b12f7da4d5e1824dd043066e41a2d47337ec34398b32be1608345c7d25a98b742e1a12b151519285ba167522428ea3258f83f506a32b4958aa0408ba48b522d02a3102a116a45a562aff061568b522d460b7499475b16e834c8a31670b095cfcfe4ad4645add2b0da084ca8c20d162ae48c2c4192a8b4cadc508494a891a968125448cfe51a8447d160f683246579fa464ab31660e67b49946ad12629240d0452d2340c951a247255088b24a7b4cabc24e7ea8d0248ad65303)
(br 133
(k 9 16 0xc71fb0d41cc10c781a367eacc4d95a2f90625c912a4e2116ad3052b1521a5998e0e2af95a2a22a83966ab15ec7938c78dc445492a2555a132af31e0e0bf99c352e23441aa4458be912229559ca42a4b72cc45cde2f92eab9388f8b72ce9e8b29e5f94f09ebf86a64559664d97f178d841adcb3106bf81897aacb3038a4556bf6389b1325f1334d9c4468fb54a0d5f3117ab4854b4c55a2caf1ce6249d8215f275984bc9c2fb4c22a71a2a52af9582ae6294c9c608818aa6215b154c652af8b892c548f97e578e62fe6f3115e39ca6060bf4bccc23ec1a08bf98c0c5489756b4c3e881264be2a5064c42b68217faad06671538abe1a4548aaaca92cc8a952255666f16645542bf1663e8e2af63a4c12a46d415ead53611622da71f5b88325c4c61a94c0c4b8b54a9071b598ad0106826f4aacd8e45c7ea564c62e4c606267313f6a6811662653345e631b26a1035b8b81026f8bd6c8381ca460860db42056a205fb5ba093398c3449b1d5e8915215331818a922abd15f1722a98c0ce640c49566fd24a4962f1524e8ace44595e113534d95359857c5e2a2ccbf24aaf1a65fd4c284ada89133781cc5023f51515e4b8fd60896c0d6656c56cce2b4113315efb15f99c5c5995f4f8acc469a6711869074ac2d5a62b6670d07ed6c52e2b2557c5c1a7315b9155f92709bad94b92c5d5f03117a591793941494a0a86a5c5e06b3948b522a5f88a9c5529322c49abc8b917ad9294a91740cfd2972792acd8e7f)
(br 138
(k 9 15 0x1470d1fa46b1c28caf60ccd170c15195efb2e22ccbd31ea2b516e56a663f44aa6c8d8b87b2349511a811fa915aca446a5e1ed2f458579468d8b91746d0d0715695ec77dcc4a4845cfdfe1165787f9c546810ff51a562e3fc2bd1f3fd468116e51a560625caf15e7323d7a28c1c57a45d02af15e3ec8b51adc33a2e10245a8caf97860a8c7da2eaf99bf411697568815789b5a8fb2d48b51b4e1a08b38ad4285fa4aacc28ce24a916ad0f64cdf6af63d0449488ad656183334d8aaccd2b1fe286534b4590d31df62cd0d116c708b63c44d22b4579c4951225252ba88c724e63a5622b52062cc9fc0e527f8812449563c944c61a63becf62443ee7eff142c711763cc4578a5c95664940b351a5ad48b9f8b52a65629725818b322e2f291fe598b32d48b3ee7e9585f2ce2e15efb63c451a116ff08b7fd24bd09b5e8af1f6a32b69b4095b0c15196efb4a9492962beb6819487da8cb37fc5c4a89b116a34089128448d24951465997e5796e81948b7146508a34aacdff0314256892a0456d249559840a855ec710240cde47d332b8f62b4af04d22c9560a8d6e26c22d46892d45a982951363b9164aab5a629241ced1717a26e2e2457f337ec36827f24e5048b152fb9f9253ee5627ea32bc919f7114bc0e2af5e8a32bd02182a34ad062e45c5e92a2cca32b430abd0341819230b3a0c9c22cfbb2a5f2b07ea2c40a8cafa0c5d561521fab345cfc34e4a45cac978b72bd1b170549032522e7e142452545797e8d8bc0e5217a4ad04a4c9c4591192cac5069f03111468af2cc285faaba0c5d8e272913047d8f697cc42055e2bcfb22d6e0e244af455982951f64588b30ab5a645c2055e1c55b33276458569beb72f7ed061a93)
(k 8 12 0x27e468f6918b32347b93c4450420682a7acc978be57a25fb1725e25e8bd2c44ccc888b32b6833f7ec341ec1673f7ed061a48c6517e9115e5fd062f03055acc4d93745cfd2b9385ec9e0a1179b957117e8568ad60d044fc698886960bf61a11b37091abcb3305022cc3889a30b061b411239291a12340abcb3a0ca606207411034a9315e860d061a651fa3f51a3f50d9c903988459365191a22cd3136afa2aa303a0a0445905938459a7297e8af264b52a694a6f310992d54628cd616f6b4584cca360c344ad3537418185992b29133318d95d131f)))))
(br 104
(br 88
(k 9 13 0x4fcab12991ad61a4fe22156a92de0e54494ade0aa30714d89313f94c8d5248c9382854c8e0e16a7daa5fe0ea9b2a4389360cb233ed533f88a5c564d244a522d5053ec7f8ff7da0b513f8ab222b51fe25e22fb54b1c2dd2324655ca60e26e63cc43fca61648c47a6e891569903fcdc9fa0c9225c55a8d332982828c671e5565f20a55acc3c937958712053647c8f99c8f9e5569788c9ca49371468f9885b27e8fa8e524a48f48c91c941ed4623c7f4dcdd422dc1ac7b9487b96a8c9f8a3cdca6cb51247c8f91a6d6a2529b1061fc8f8fe6711e794d92926f1f51a24498731fcc7a3a467f9ec7f98e42894c9449a0cfe47d46b382c0c42d567d89793e4dcfb9fa6c88a622d652c51566393f0b3d885a433713651ad44f87319d3629b51252a4906b751c1427e176635953546fb448a9039d1d3347a6c47841692ac93f94b14bea31fe4d946b7051adca949e522a4548829f48522546c5ad888b16669f918b714628e52a3c8c4d8ce6389196f2951c156609fca51f82a229b14747e23272464a5257f84793f2388aa52f1b)
(br 98
(k 8 12 0x129819110f71b25288aa5a6bf09ba848291b88a0d823f5032069d1070d24620d8211b112472920a88d6cf71b5fa8c4c905445a621a88a16d30f64e448ca4e6234889a4358f69951c6d7e2fc236c188b4d52091c6d032924e52637051379c91b34953115aa7c20a8b93860912838d811b0308d5fc6e526d30416b0581a3640d1b41a253611a41c9c5f88d2630b82c0c5f8ff093573f482a45071b4c893a36b508344c144a420d831b5fa6448d07416521122fd3f369062fca6064a4829398893f47e525f20a898da3546b71fa1379cc445a8a341ca636252a1127829e4a91354463646c45bf449caac6cbaa32fa6662414146992349e1521ed32a34fc6c4b60a24e9f88b4e462349911a40a724c91138c9e0eab)
(k 9 14 0x142829a6a32d4b310d415a659a7c2829b28c51a7c8d8284a5368d11a50547055a88d9373fd169920e8688d82a8c45a7da6b70fd9b96e5980de715ac341c537236068dc15360d64dd16b71169f20682a1a9b69af48192e2f4ff5089949c5996f03828c121a7ecfd035f90d2a4bf105449115491141440e82ff4cadc1170343682468ff508c12253ebd6984b96682c9c1e57ad355827eb74cc342fe7e91c441333f5f9665bc149184693eb7106b382c9c06791a356e2dd7f031114154627c90a650d0da4c91b11089468574cc0d6ed394a4c4e5414681461ada70790a3634d03a0afd3220eab12755acc4f90740d1a2068d956a920ed34cafe5249c9bc6d03121868ab83a06d327234c83ce55648c86b4d3f335ea74183032525493ad35f8598b35ac9d1b17ec7088aa582d34f86984e9764e9f2069387f2cc8d92746da69f98a243f97e4c5114fa642f8fe46d3e27d6a5f84e91b44a7da7395e8891fc5aa045aca4449324a56a1373a95331167295fc0c98a528290544c6c8d8938f97e24afd4b460913374a4fe1122066d49c7cbf54849d064ab049ba4e8d91f46dfa894fb4d6e17ad331c4895249d8eb30a9639a631c94c1cb3938b30999bcc6367524e2fe66638272c79ac9e0e46ca0a52c759a75570b)))
(br 96
(k 9 16 0x11711f42da7410819384de164de3e8b81c1441419e49bed2aaf04aa4da69f284f210b9ba848fa4f0513e2071f21b15a08aca7e66d326e8d96e1cd532827ec351b57bed1247d1713f0b48c8a86f27e66d30af85bed52bd12746c2de930d12e1129b57af48aa36a97dac41069d9388fc9e0a09717a54a0d3b2785a2e47cd34146997e9d2161a66b0f27ec2e3f3781862a16bf3f61a47cc52c496c2e369909ac2d1b17f0d4c859c9c4cc6c4c828d331b4fb14cf8290b08b85c1441616264919a7334ec6c27d411424fccda7155ece469941282d38f84d96e890d32dd128b828a934c3fd425f9553f5a62fcd31fea1a085097c2dd124ea0c3f9a624d364d82c7d322849721a7fb4c3f95269a7c4d820d3745a245093641a660a13a991594d9263fd3f3320686d05a71f142284869fe9f505a64fc6992eff086d0512af7dc557a20a11305206a15ed04106691434dd068982a2c4589720a19c9386abd7afb0a340d7e50a659e1265bde4939529712e4d9265b90d4154956502136af0cf4da5d7a3fc57cfe1ddfe57ccd52fb58c845e93f4989f62921678cf2c4992a5374351b18a8da864633c8f89933e425062b3f2161470d67835a8d3f3308ba7c9962c6d7e22c990cf459332709962c6e0a2a454bfc0cf24d5ebd99bf41024d9533f588fd2bc0ca9520d5e509633f67c8445942548a14c89b12ea958c6df62f45e8958999b9d53f0b0f28589f8f8bd2a42b6669f9b854c7e1a1171f7fa4c102204d21948154ccc28636994fb15a711)
(br 136
(br 88
(k 9 13 0x5798f171465793e5e98e54ad445e6625232e671757881079a2d2450d03290975aaa67f230f21e53f0f2af5e9332bc2d48620c714b8a325dff3f5486291b3f0af46d244795e11e651068d9faa58efb1322a56a7d8a91fc23d52970b53ed9e152b519e7fbed2f51998fb0fb23d293fd4422a83a3df6a963849946a924a31ca97da0c4d9463ed8ea104187d5ba7d46638639965190d52b5063a0d6a4c95950df63ed3616535936b52a22d441996cafb54a5e7e12995c144c917949532313345d1e26449aa67efb57c84408976389918e795594919e9fc846792ebd13f5aaa43d92e5ab1e6e2f44696a3c8bd4787955d2425caf28b475ea644f95e9b85aa5d1e22eaf55aa416aa99f8a4a7caf13eb5908cb8bca6462f42bc975ea6490ca60b2716a45c4fad4f61321373f23d52b54b8b50be57c5c4fd2e49d5ebd2cc45d8a21ac599a7c0715aa5d1e25d3e57aa646292b3252b513e5ea660a25c4b8af8ba0425d36bd09fd258ac714947820cbe96a71a8cfc23e93474baa5f71b)
(k 9 13 0x3f51b31cab24e8da72bd0b37f88ba57239498e5597b1518e2cc4cda6bd116c79c8b313f34e2abd3c891aac639a6bf2ce52932724a539408fd1fb394a58e11b9f9fb371a62d5064fc5ac9e6f291354183dad4c79bce53ec50b30fe45af67e1395a97b37167299384fc8f2cd166904dcf74349d6b2990b3c32c32e7eb74688332d3e7d83aa5c8abec7d8cb4de66d38589708bcfe2a19729938bd2be672310b4845e91b15928af08f8aaf666d313f46a16fb4989188b5a9a45a9f70b0519973f2bd2722e20c512866656d6b1b9191510d9193f8accda69f62aa482921698d33489fc86822fc2be4f2341427e5154b4e5215e9717ad326e282755589f2f5a72746e16045cdd6a5f9f73f34c918a326e4d60a8b34d3e34d53270b5102bf2b69f3d821a7334e669f91c6d8a28c5aa2c5096e25c40a8d7e1169f5947113745add6b3f09b919f6af1463fc9f93f48517375a8512d5377dbf42bcbd5089b9ec40a8c47890d966e8b5ac9d9e99))
(br 88
(k 9 15 0x434578ff63c5ca493325e1a26612462964a9518a92358eab8bcb4495528682a55650a8e2f2305ba8e2e25c40a8caf4f8cb25ca690692a8d522044fd0665a4aff18a859758eb50cb5256616b0b638ab48e2f27102548a97f9491ff179684ca2e1847d266924fe4aa991892acc42e4ac782c6c2c9172669216f250af65c5d0220c2bd061fd672511e57b2d5224b2318e1ed0337508ad085a0e1a990b327ecf4096e7f8b791c960a5252516c358f6133490b3254dc8c48cff3dcdc174b2509434b51b4c85d3ca0c1753ec713e5786296e9f2bd066592751a0423e968388f0fe65d3512136659fc51936225968f1064da7e46a95ac0c28e49847ccd4191c348dbfd3240d1b09bc960683a2e7f26e137378ba242b52726e664dc9b8bca426c4fcdc93c8e067fa654249c45e522bd329b047c1e2e4b64a0af28e5b074caa5562cc891564bc942dd065592e2dd3e2368325d7a998284892ec712582a0431d2e4f87fac89f5b9a41fcb71272e96e9f1066587b2accb93b1ec3290675e90a8903fa67234d8835b88f49c83857d1c39cce469b5ea647f87111e46d06ff4b93f19e2a4a60e23683081a368fa38b2a3e66711fe8b87f23e8e25d1b99a6646a95a89fbfca4a6cb729228c971464bcfd1b07144abeb2810711369957af42bc4b9feb27fb1c2beb2918ab28c4ba3c27e9738d95fe2748b8aa4ea3cff16a25eb33f1614fe46af8aaa5f721)
(k 7 11 0x12f2dc32e0e9f1561a6b71a6ad4fc7d15107968972acd310669afca25a883b4c4bafcb58fa642fc56b4ccb4f95617e69ab4b72acea2ae2e5a85f9570710665a5c918cb83a2e34d26512d533290fb4492e1329f9185f9f6565353fda7531164d95634c9765cbc9f8389d2244b8ac96eb544cdc16eb544a0ed38f9172848bd5523049cbce21c4a2508a192b4cfb1a634ccb978459a49f3fad62abd))))))
(br 126
(br 100
(br 103
(k 9 14 0x50626b314188a5247d139a93714149c4e4226d1b28313a48b544d664cd2981ab42aa99578892bd6a58444abdf623e8b11145a26485f6af5e88b8194f2d51359ae4214a59e9361299fcec94abc89a374910b94d8457a3615a24ccb3b2be7f41485524ed491729fa2c7fa3ea3085a4c6c389154155f11ba4d0502af5988b46caf15e2cc578e69b8dd0457ae57a2454b09924d5b21152204ff17f1b3889356d06072511540a520af2c9d44dcca5ca2c26444a9506093b2a2e6e4bd0baaccc41916137154085698533250af9e857a048195e75569474ed2942d3344ad48d85ea6c93458ad224565132f57bee422ca8b16a7b42c4b89e994b945c7c4d89b5e96616a529a49345cdc117659f82bcb9b2a2e36fb8884ed03519368111e49536a90af4c84bd330af1b4d99415f1b4d9d55223d611474f5a9c40ea92a6c4d9dd5e057a6e3675548975a9f42428b46d6e59881081909d465578af0af46d36655e90316645abc2692ebd5aa240eec19989728e7e0a9519a63627e938189925c454e292a6c97a269357ab6830d)
(br 123
(k 7 13 0x5caf42d68dd24b914215cad2e6235d45856c456ab3059ab56a2cc8a93d2fe6aa1a0c4c44d155090545572143372362d62b4914249966b9948af0af4d626a1a0cac4494a8a8b517e558b559a445995ec1948b508324c6b1a52e559662cd175f15222d5a598559273315a8b529491673d5acde222a49583b9f52e8aaac1c62a6089724c81126c144abc12657995524491118293152af3e8af5aace830d)
(br 133
(k 9 15 0x2571515b9a8c79ec44305618fca48f8972f90625caf31e27211324888b2bd362448326c9095e8b52881a441c4ee5e87157a2d6616a99c844cebe46d454ce6f1125e5f88125e7157d052f0d09731caf598a92f4b317ec70c740caf59d04e245481c4445c848f9619b88192ca55a22ca0c0cd311669aac9e90334e4b292829ea4a2bf253786d5fb1d424acc724b2108b50a5240d17a8a222b456abe431512e27290d7d4f4592145d4f57acd720a7accde4863e5fc0c970b32e4de5fb1c4852950606c114a23e9756b4c4454a3e9411032527a88a83135683ec448aa05724445998253cad8ad04e2af86a4c6393731d668a852c5c93accc79e917484c72429490334eb72b2531f0c788849942b3294c194cdd5a15b034a456942c718e9709c92145a858ea5102286962a2810ad309224094329818939c53b40caf24ea163ace4a1c45495a932449b25c51e4220e224dc92c855a18f1138a944460640d1644481157a09c55eb326a9992b26715a091590832a9652c1869fc5e93746d6645d8e4d515a082bd8f13908204c7adcd440cc79bca48f9f631e272156841a26af0ada268157c5ca58ca25caf409218dacc5a9665f88b1f68122e7dc855ec79e89a935b092b45d02af1619aca431d324b9331271711649ac2fb57c857234d611a6b08b32bd8329155a38b9999f72113612e45a4d5a17a9b25d6a40d1b206c1598972271522a5a8772f4aba04e75b08b8a8cac157d061a89)
(k 9 14 0x4148287b569055cc44296925cc5c2055a5c8b31ed4325121444c19b94f1032524b033d8893042b67f25a08ad224b93052524260a965f0d16638840c88a428b5999449459c14af290699f946295a6ab5085990245cdc45aac97ca55a0d232d951740cbd08d4fd168192b57acd722acbf13788a42ad25c2b5168195eb329452b045dd2e5dd4a609a434d334964260cbe1a2cc8b1fe194b54088b5cc5c97c3413f46e9257828b5818d38b85a95e1b2917228cd243486a0d3725e216ca9a8a35aae66628c7f9555ca2c40a6e9b8bc85131f1217fa5263a7a16e59bfcc7a49499582d516c77d87b50422cb545e52348b53dcacfb5692120640d04639172f4639ff03a09c4b2903a0890d95417f85997e8d94a864a092ab6667dc84388ad909a481929959ec5488b28c9b818815793b45d3317d255690345c25d5b3338d061a11746b1c2fd8f410fb24b41a292594ab46991622e81c965217f131652b91b2563a8448a424fcaf2468224b210be89903415688ba672f045aa65e2bc60ace9e1a6579a55b4138c345092228425655a6a04d216590a5325116fb3d886ccd170af8bd4422e2e0aa48d964b219781f67157d444a516a11f71146ae52605798eb5257173ed73510fb63a84244815c8c186ca415e7b868579462ab2f41c34a691f0af34caeca97ae6668b8a309345abca4ab30d14657857a8cae49cf6c77dc8445d025e8a4a84ad6388d9feb32f42b6922fc93242af9eb1e262d42f56a1664da4881ad5069b0694b88b49ab452e2e998671a67622d262d606a3096459f615e361f7332671ba481cd1b4b8c7499bc33a2eb5ad8bf1f645a4e26af86d051315))))
(br 104
(br 98
(k 8 12 0xa4b041a67eb5146bf2621434960b4c1a434afcfb44adc2928fa04f2548d23daac1166960846cd3375a88d9317b9ec50952c15f931142c1698fb5b8c70b540b4c95a360f6a12d5595a67e692160d3379faa55711292989824487926e25693a0881cde62895b897a568da3f49045a84509b6933f08ea3f499f8a1989e55705222829f6698934457e1fea111639c455618ea31415f94182add1222228445a4d11a0aac31e26176360ef1b20649b1c2ea8e3a0f746d0a7b88afc40d0b8ea22d3116399a65f881adca39b88b2fd8e444459463997d5705988a0a621a693112221fd6e2371151bec46e82989034451f14288c6d470534c419a64c51151828e2341868d37fafd8299)
(k 9 14 0x81accc106d9f927598889a43caa23ac745ca352eab11d9f8795992e264b960afc4f8e627e6e7f956304d21573f25c9bb05322cc97304242979f92160d946098573050a320aab5c8b72f46926e55a629936855942bd2b69da56194116cb0555ae52e255051a49ba642344d2b60ab960b4c4c96e5e85986f23ab756536bd5a8992f4132a35ccac2f66e9b1320671ce6e9b5ec6d7e304b711b5f895237375b851235729916e4b93e4dc8146c5ac3536bd6984cc6c4d9325bd6d130a38d8bd2ccb7458992f2bd4dcdc22d3e56434e568d917554cae417b5326a2609a9b22e6e28c24d169f5ccc4819a62f4b534d0234dfe2f4b716e5f9669f8d8265169f12e4fd1b5f9a6a35cd260a890b94f9115589f2dcbf31c4f8fe2e64e26e5cafe06156792642fae5a62acbf63a4c27d5a5590520ab72ac8198ebf4c952759885e9e48107555a2c869525cc0c5593e54c6c2a526c75985bbec81afc1d449a556e26e752553ed308fa7eb24dd1b4c9215cc15822fcd31665cc1423b035f9f66984dcb9459a69f82adc206bf2370523623f5b4c66a82b4d6e9916a1fd662d4fb5b9054f8a08b998c0d1b5f88f90598adc8da1a196629f69af5130b0898d8bf2d626059c4e92b5098aa6362fcb3306268d9a889ad45991b5f88dacc7b5acdc26d82d38882d498ab63e92d6447d66892365a95a2571f1131b59d2447e6288ae60a1114c5730511b5083dc4d1ba085cc7e0a46e22bf4c822289a367b50afc829059ba4a2256a9b2268da22236bf34d054484d66ea0c4d1b112266d25cc35114b89ac450521ad360a7c92844d0427e37495a846c9b492e44dc978fa260a1fe86cac3fcf32509aa26931b5facd7af7))
(br 96
(br 125
(k 7 12 0x9091d09595c452149ae50d21aa5011a8b9cc5757c6d120afa0a261abd242484a9152448a9a255ebd988af4444c89541527215c857af41954a255271186c2c2661a8b84ca5439903492e656c52368a91b26f318891b22a22b598d854c6d13315e83c915a0af41ec296ca8b8dc461a41424d5b371054489727a8b116af4ac6c12a895e94b0d22282ae642cf)
(k 9 15 0x1354752912b1112a991eebd1294f9ee524991174fca526a51168b895832aa4ba8b08b34c5e2213e45c452952895a544ac9b88a7d32c521a9ba222375947452c84958938690d12a4354a1bd8b039bca481893958a533c43b15521ccf721a31656614fc466629286862a8d039bca499a068d89f2a58b118b85686f4a89315240d2ab7949d40df314a850a7cd23144aadccf54c445245b927294a9032a42be36819be628da08989d485885c0e6295206c50a08cfaac0d125089b3dcaf19ea34a841c0c88a8d8b1b08fa8d2a2372b0f73704acad3751ca58aff0aa28c934aae431462a7c42d269588828d2681a545a54681b143149549a074b9488192624d5e950fe3b9262371151b16830d4cafc224cf8197a252ad26e0af5e9cc40e1667a051232ca10cb40a26533109bcc49bca606c504a5029f6291126aaeca521498236629f67ae51623e9f2bc9bc0cbd10b4a662a110b2170398a42b913181b15330514904fcdd32c588972116ad116c51168ba544a972b714242d494a8a32fd8a12abf5ca64081a4984994a899295422051722d5a20440a2c9962a7e521426920a45d7a892e42b3554a942254934157299115296920b4a06929f5698a22d731118a2b4a12e52618b05a78a12e4b4a544fb15323150b32c24d7265da62f298f894a7c44af44f97a6f0c53c847e0a8122abd448cb2dc2168144a7e525ca2c8d94a2168fc151246c47d6e5fc2d2a255035c84fc0d8a999885686f45d2a45d8b2915a62c44948894fadca482d865349fc0de459e52a9309532e2e1e516c594a9426e9244af61ad3))
(br 92
(br 136
(k 8 13 0x5589927cbd4b966434b35acdc27d6698c145e9314c84d52f1f45a2e2568b2f495c5e2a14234e2e7b042a2c9f99a5c8bace6e27c45accf7053e568b9f94f5989998ca495857a346f23e95a7d1715828d32bc15f4f45857d3e568b846af67f157da4c3289f88f1ed3e8b26299508204a99faac958caa6a7d6a434996991512b55cfdf6264c71159584acfa4882dcad0315a7a7e0ac51524f81ed2a54a5c0e71b3da7cb327a27d3d86a2d6a13eb513e8b82817a7b9fa5c24c7b9fabc5a95218a2a62aafa792132a2df6cf)
(br 148
(k 8 14 0x499429886392e9392a3498a4a4aa645990344814242cb67b40a7c50912996299eb512a22e9346886cccb510d8a98b174088591a895b93f49481cc490a2e2173181da532d31326985191659c7d6a28413e8195c2c4c8815ac35ee13331166a11314c9171330b5090b45d1b3516634d0d40e6220481cc454a5c29acd432549899262ab0b545d024cb4c1ec8b2ad024c532a16288fad59f370af598c50ff2be4259a7e05b4fc54b3a7a4d1608aa058a9f5a8a1127214c89f4844fa5c45b3c488b74596ab38f8cf1494991f42d2b40a6a9f15e6388981a666224c6389fa4e073109fb1d269704b91657a043ca849149acc2bd662049181b3e4b05)
(k 9 13 0xd30af858af67bec3ec699f70b1f71549857bed9e8d1122ad8a1bd7e40da615f0b2569333df71d17e7d9a649849d5efb2fc81b4c5f9a650a4e1612e81afd9e19f35214859ee678bf44a54c58ea64698d33ec34d1625caf7d933511f65f9a6618580be8b50b4c958d32bd3f5fbee2a2648590b4cb4c2be3a25697a4eaf85bed124cc4ba6422aa94592e4549f9948da255efb67af440cbd8589f09f44af63e234469224f942bd0af4999e2bca124cacc0d3e818a89586b22e0655d7a8918e818579a6bd15f0344c2cf708334e0663b153242cf733c4098ec5928af15e8931c15757cad3f2257b1522acf7dc144cd7a4c81ea164d50b4aa65a60af8aa0457a641955e2be2abd7d897a9b1f17e22d5f0b5a91f17a85bee0a42c15e2bd02fb8ac741ec9750a6425d7e4bda625caf0a6a2d5efb112578994bb4e16102d33eca18aaf4348af09722516d39793e184578af45bee164fc55d5f57a7e8b8ac15262640afaaa2d3215e4aa242255e652fd7afb1164f9fe47d032bd0215e9f1439ea2d32b524a27d6a116af7dc159f21)))
(br 136
(br 80
(k 8 12 0x8a85ecdd674918e59cf4264a95f96617e9963cc42d4b39b9a62525f98f314c8b55e895a07371032ce6f291f6c75289fcdc4f8975e89f09fa4c15671f0c74ccc5ee34c2d65665c1482a94698c795a62bd18efb8a9fc7b9314f52a24e9fa2eab8a85253ebf1164caf5a62a442e6299262598bf948b39ea5427c8b2f6661164fb4c56ca62e2f485b1d32a59b87bd0423f493c8b394a2c8fa629982855c55f693045964ba4a4af0493dad502256b545c8297e4ada622e6f3f2571534937548fb0a4a7cd28b09fce5f6c70369a48aa067227e6d94c5c8b93f45e827daa55622c1fcd230a7c5f9649ba049512a818ab2fd8f314c8958b269a6e8b2064588b63a64958499164f8f7492a3291a7399bc5c5791b4e62e2728b63bed4ac5)
(k 9 14 0x5292e899f6ad4c50d17e5a9a682c7c3ec4aa6ebf0ad5a97e978687d97e69ab431df626f0331d1b5fa56630b15a2fc5fb1e6250415b299bad4989319bafe1af726227a952b61a1359ea54ad13d4a95b0d9b8ad146819ee1eca38da541ec9b25ca34f84a93e4d9471ba0c357e236952f45a83dcfd5e998af15e5a9ec2556e5aa2e370d7db3c1471b5f81ce830d282c75596a34c21b3f46c8db1d46bf18e415023ed414a8514ad298688da7eab8e70d98aac434e225446d3730a7c9b8e2c720692b53d81ed8ebf08b1fd8efb34c1ed8f0552846d4681afc4091b4f91681ad59ec522a454b097ecf5685997ef7236cf15e22e7e18f0b04ab3eaf1b5fc56620af3fd3f2fcb53aa5c8d91b59bdc12a758d91b5ab3e1a13f98a56ab17ecf628ad0999e48b46e1b0b21a21aa55f8a4a530d5abdc9f9ee0cb0d8d8ad4356acf0659f92b1954a23626c6b9fb3d7e0d73f22d6ac59b84bc3531126468ab46cc79895b152365688ac6c3a8951c62b3f9883aa2cb29a50b86b3c4ac655291b67b15f6a9))
(k 8 13 0x86a4aa0aacbf2d4fb1665291224abd5093f2a65193f1b5a8a52f57f1f0ce4595e16e5297a7f0bd9f8bd3f99c86894cad2517b0da58bd44a2d6a2f45297a672bd7e15ea52f44357b41156638c71fcb0a4d5f1d7dc5445a3621a752255e0bd86a2c8fc6d6a2631b132af5f8434ea2550d49886af4a544abdf70b05ec35165786f25e362c251e3725a583497b1b9b93f0ea529325ec6d7e21a8b0b2a6c59516895ec6c44a1a5053f12a5967e8b8d8bd294932053f32abdf6cf))))))
(br 130
(br 104
(br 123
(br 92
(k 6 9 0x26431d2634c38a3eb496d2eb10ba49a4622cb5889112d4aa48cff04496cba4c582934451a4acb330430527294c6169f)
(br 148
(k 8 13 0x20c10f3f41cff250914dcdc83c2cad0914d82848d20d827f0fe16d361751a91598608de1352e7f34d5a1113dcfc2e9fe47d4940a22b30d31269220c469ae4b2305b468833fa17075aa7c85a62838858c146c0e562569f2350b0ad63a2c468c72fe167b18e5a8da4450b1b4feb313e8583f8b6c1ab86d5aa6e6e11e092479b536b511a3d9a62349f4d84dc0e16bf23e2166d4985fcfc81d454b3face4a2230d49446cb62447f4b498c0e16bf0488fe4985acc85a0e26c7f07f2449da966d49c2e1ac141a941ec833f90b638972563da167f5987b1067f2d41dc833da5da616a4b9a6492ae48d6b37030aa33f86a0c5a83b9273fb4c9536b1)
(k 9 14 0x26224e758886993711269062b488ad4bd92a7c25e3e49d1f88891ab51112734c9b88a0e621114f90b49b1c49bfe4ab102b8f67f42d664d8d3106929fcc7136174753facc26e6e92ad4bd4f8b308f22d8aa512b47c59cdca8c94833f883495a60fead3043dad58a9f34d6427e36136b118a8d9829f868a126e38a6cb309b9ba7c4d926b18f84dd4abf1060caa52366eb323e24d0a47d5323ed2b198a243f98e1fc4dd124943fcdeb29f5e8930f6ff31c3fa5d6227cc10924dcfebf0bf3fb1421b2d4dd253d936b108b83a6e22c7b92b1e221368126e2f87f4fab448d3e1cd3649ac48581fc6d4d8f73750afc49885a2d5a5fb1e62992468fa361bcd325c628c545b1d5a244c72a207f3d9a58aad1a6444f62360e314c711a2467b62c6cd2b51454d94b4952b3f92b7f95122636b34f848d1b3da8446c268e31f44a6c1e499269073092346d129f2ca1a47fc96a21ff1f46d12b35e8889ec1ed6ac52363149f3d926c712ba292b7fa3663acc409fe1034507b92bfd2ed311f4466e23c40c7d11a292f27d1f8da6d6349)))
(br 98
(k 9 16 0x23ea5a49a48912251a6444c349fa5e85a3e28e0f2907b11b0711e45a94d211f38a8d32ab1625a85aa2cd34f8a9cc5114789f93e9326c528abb053e09a49d656e8b23ea39b852a8cb52627908faa25f51a65561e42ad0b98a658e15685cc488a168311f546620ae4f96e8b28d8337126518b72a64c6969f4583ea8c8b55c4e5327022e3e9f0772851f51a65822d4a385b93f2dada3ea34488f2ac8fa7c56c60d65469988827eb627ca360c4c91a7f250a352a7e22ca360c7e5207f94a699fd440f27b5887b0daab2dc518893eac67e25ab191823cbf348eea331d4b4704fcbe4783da957ea309e2f91eab123295115187b5aa7cd20f6bf13f5197c8f0e69f50831d562fd3f4bd46fb3b852afc9f1564fbfcb75b1565889b28d121568b0e23ba8d4b1fa4c6c60a620de3f9ecc756847cbe3fcdc9fa62388579bafd4616c42e526d1fc3f91aa331ca48a3948ad89b8fd2426e6f294689f93ba89fc94a62a38e93185afd4a26e7b137339313ca4c14a678f91e4dd1126f4910669ca4fe9b2624dd1b2371fa488f09b1ee6f3f26f1f94a8d624dd251124fe1a2168908d48946999bcc49591f9b91f8d85b20dff4908b23e9bb18a30914d87d51a3420d464dac66e234b14c458a9446b04b626ebf85ca56f03)
(br 133
(k 8 14 0x264ab089ada0e1dc898fca4276a527d1224d071271f94856ca4995585fa642651260a4d7227cb111641e52a52e4284b945956992522fd325ca4d8f210379fd361fcd34f89f2b2b30895984f96f576085b9329198a2e6e2628389320d829f15a339079689360acc27d82174ad5991f24d6e8b34e52265290f24ca5293262d35582cd26ab20e2429360a7c22d323045f4990755b4d7227c4a55aa52ac3f95658acc1fd669363c9c4ecb117e4d93e89868c12ccb109b27c99a08712e642898fc6c252b32dcde0f644ac494a94c70699072952adc4854f86a6e4de52b33f8a52644c94a8b129262b969a4c9b929528714dd121bc7125244cdd829b129244b59b894a94deb38f84a42465293929731f0fe07f94a95064a4894d9292e47f25ac749cdd7f03)
(br 88
(k 9 16 0x44525524a4aac2e531524d31721ecb33c937969a711958a4a628f91c0c1073112688c4ed21571109335957315cc9c2572d44a221470311e5192f115c851adcd31365b9a67d25e2d4c747cb6931b10a388ffb48c726c2dd46638c7a88a331e7e8da0c93a869724eab4c87f9573f40cc746e921cca32aca1a5d7246cab126b903a8e2ab2e52f2f1fc2769392bfda7211564d81ca2252a6cb75183ca0451c9f0faa34caac485562ad46b99382e656a311a2e656b3071449322050d3ca6e06044cdd6ea30679ba6cab2924da4e978d89b40c2f903988a39095b5a45193649c84e2892622ae4226d1b3fc4b8daab3891b0ff2192a644b9114d9027f838a5c0ee6d49c855629451a2433a5a978dd2440d214984297c8da4289518ab46c3fc9344c852eb969c7c8395a20cab4ca8647c51cfd365b892a3ea324a4181ed4659cdc9bc9483a89fc9b8a30fea124ab520e7e154678fa6c28e6e5c8a39288927e9b5a89b9fd3f0b6ff41ade0647c8fc94928978fa6c4fd4626d6a41ade360b355a471307f418a355c1c1fe864982233f51aaccf31938b941c9dc7c928a525c898fc6c41932498929fc29489a48a592c7d370304ca263e16f3f27e7b2ae0f2d0939d95b0da939795b24e7e0569336d49cfe5627ea30773da56972ae0e26c528da93132898fc85a729)
(k 9 14 0x52b04b986cbd234ad130fe4d96e1733f0b99dbfc20d82569732f698b70995f96d6095a23b3f0eb2f5cb4e57211562ccb727e6e418c122cd35c860a7e27271825c87fa7e9b9fd665448d26cd35f89fafc568bf4cd947f8bf34cb39fc74609468d5bc0c157511d455d9532294b726e89b04b3949720ae9918269182b926e4b899147295f8991a5562dd733f14a156ad34856ca4ff2ad3209934a5c1dd323ab0572d39084f8d24ccdc3c932ab182485662ae27290ab6992906927e4555d949f4b84b8e56627ca325cd360ae64e4748d17e6918248cd35b8a35fa6428ca55f96634d1d2356f29056b4e4660966b98182dc3494935490b7a4a1a711362e51612e15d7e5ca64a51372e57eb75187fa64c117a5b97c5b8b7868b77f9c411635a8d32b969c84282818982dacc2dd022f4b732a2c305029b9b84bb4c698b6a313234c6f5b837add3e8b5cc9c2354669852acc469729316ea3958a528c698de9b972b745839a345e8bf26ebd17e37adc9a2dce2574dc0c2cc8d34d2e4dc7109a38d253626c699825fa8d321665193669d254a26c6982ed257ea31468d5b85b837add728b11a5ba8c4d8b616cb72f692d34fc6d131f)))))
(br 100
(br 146
(k 9 14 0x9194a7f85f96e4d9167f0aea39f89b2bcf61661fcf73f49c0c2f64e545318182ad2e244939a5676590822c9b98c0c2ac9b8389b116d34b8d352c853b1f21a0813facc1667f83b1c2747f5e98f3193a360a12463eb30bf4898e31d3a47d2753cff31818a12950d12e244a15994ac70ad2e52e18f5118e4d5990d142c752a4c5f9074c55e22d0331c5e98f0718e5e88b8fa5eaa1dc8b1654a9d90c2c8884593a9b173692d57a15151922b31365aaf63622c50d44488971fc57a36b30fe859368b50d943b85ba3eb94593f0fe4da84b95ea764217ea313a5195c22e86939a45467e939ec509214e8b348c2e06cf033cfa9b5790b8d898deca32445796e2be1627f1f69c84ee07f4d84dca55e7b21aa507b4196e2b546cf8181fe43270f2489374a4ff0346c46c3f937034887f909f56640c9892b90c9c2075f5983ed7d269789357c2d8eb1)
(k 9 17 0x2e5492bc48c6c48bdc7ba3e3dd4288af4569728fc0cc7038d85222e49d1ee9110b7b8cf8dac6723de230d0304b79b90721679ee2ccc126ecf8584d96ecfa4841a6f2109b2dd9e7bd263e3dc246222de42cf24240d213dd6667c7d721831f0e288bdccf2429c8e229441a75830b8690b4a4ad22a0aeb32acad8fd248a90b948cf8885999f118fae42e503679ee40c2b50255d249393534e06b98f8514c756d2433d0349cf64d65eb98a92724f3717ab926e33caf5cc0e173123e6787115a38972d37b93117a5cce6170da7a2c8685cb1d5e4360631d0d21b034bd264344c64e8da421124ac8b5ccc606572432f8f9494c498abcbd20e98b1c559113da5f0d7b8c718eb91722b4b963ca460a06306730d20e15e7d23681a0e1b2107f2bcc7939271065cc7e0615a5797f03a7cc616991117b99e15c638d20c7839fcf71518e389a6f708159b3e92051accd38fc8469a22f711659b3c1164bc7e430b5c91b4844d91f69ac438a228196ecf07109159d4e2269bdc2b6062c6721135b0b944a64ad90c2e1ab50a12e44fe1a5cabc2f5362bd0d2e5171b678498895798f31097c34a12f869a4f3113b57c350609924d7aaf31c9799e8b5cc8616284ad24e85ae45254244572bd2165887fa490b5c822c9d5cc853156b1e2afb))
(br 92
(br 144
(k 9 17 0x1272dcd324e5b8bd69a645b93f2be4e69c94938c141c60d056e16e49a2da729057adc579fe9fa4c57b1c8892b163271a73fb0af5f7150b181865a64ab282932c55e2cc44a2c9faac2ad1624cab57af428d3222d3e1174127d26639a8cb14144804db2cacd29749a2c225162749765af44fe82ab08928292a4caa9f15e928ab4cac64e49492a2c9f1824e88b236bf09f22d5e6f44d0457ac56e504ab2c460a642bd325052658a044492e12eb12764a2244993a2246b58a5d32bd09fd053212e99282b74e83053f4c9a44baaf2f04cb06562651256d05268b69c7c578b5818a125e4fe568fa5c2d54247d2eaf45824d5ebd0af3796ab311283a2c8d88941d167d98e6a2572512e4952b57ad4496c22cb4b838711264f9a48aa04b50851c6220c66915db29c526224af455029795a2e4e15e4e963253ec17a6f4ea2d6ecf28e34c97a2c8aabccfaa89719eaf34c1358267a2c6995e4585ba2e9a1bc9922d2e22d6622d9f558f8972cccf30460c7d591a657adc25e8f97e992bd2e1bc8b59983478685f95acf1a6224cf57cac47d16698990ea9f57c1c44840a5d9f0d5a92b2fd071a617d5e22c50abd9e611478d9a61324bd1cb724d5eb1296a389f33eb21ec9716eb31670323e20e4ecfaaa764a04bd5e56af09d4b8972fda6264265029724d5ebd25e67824e62a193467a4e1d44ca24cfabd555e8b08b57b1df70b)
(br 136
(k 8 13 0x57916b31169f0915993e63828e7f251a69981ca415e8d34c3eace0618e1ed7a15ebd2ccfb470975e9671f93ac41ed073066a1473f2bc3da0e8b638911469904ca8cb5ada3e9f28ec78d851c94b524b2309f4fcd34c917311314cb0606c517a4f89159895a6e7b27d165b80b72b5aa7d8a16b2b2f42d55eb32ca5e83acac553153e8b9384993ea283dcad227d0834889f2da2c5991649c95b153eb581b3c63848cd63e17b3f1662bca7a8d3f35147071264f881a367b4889f518a357cacfa204bd122a7cd43169f031615e862d3cada484891b4f15a9f9ac7c67c1c15757a4c4688d62a7ccf2d9572b45806b409ee569f09f95b3d6a2373507148cfc58cac2bd8ac77dc54589662c57a2931f4c5250ea58d0d1a40c8aa0e92af64e43425d62bd69855c345aa7c4f90745b1d8af7)
(k 9 14 0x11511545c4c4d4818a9ee22b4f574a1628f74ccac8a9eeb304998a997bc344b94616ac52dd0b578b78d85b244b51030b7b8b098283a2cb515e6590b8395728491116c18fc9c958c18f93f33e4b1b9a8f749c2068258983450cf2dd1642c85bde4a9128c7b8af21693a859eb5599412c4c1183572d44fd269134e1a4549185acae2ac51077b9358ac2c26448cfab12ba93b095a1164e93585a64b183c9d8e19e59c7d0d142489465695d032adc95a4ebb1f435828b18a42cc52e95a09f95974ad67ad434e7e608d3918c1858a32d442d036948c51b063e17ec186a64519262c4c705b5b89ba7f2b62a7e4650d0b04996d2b48add660bf2b5020f72b2fd42b523e7b8832fe7e9167c9607290b247d021970b12e5195745c7e6a2bd250b724e3e28450a459e8b59849ac529040b2d3e1335957892a7caf49c2d8e3ec99116cf11641d6b2ad2b48c7c3ec8b2d92222d8e16c9131c7d9332b49c2d7a25caf15eb32f49a97ac70cf40a921265085b2ad5e81958c102c9d5822055a9f9a81a8af3896c2dc711aa457a15b35216812f49c8e29363a2c4885b244e263bee2a0a4b3d16b3122a289f2ad8a69c3491865a658a06fac97e9924e16c77b93f33c5793e679943d99f4f2b4bf1ee6790b13ef74890b49d8e5315a4f8a2942cf23e929151830b102c5a7a7cb623eb70b71964acf08160a4a9f489468b1475793e5ba46126c728d423dc42d3e8f9dc5b94628d3e89418af69869a4c699ac35c7cf726ea7a3f0b5fa660731)))
(br 96
(k 9 15 0x1030312740e3e8aaf44e8a34091f42c9d4a5375b92140d9e1cc67a175319689a7493a1667cdd7a8b065a571f42e4e7b91f42c4accb42d3b275ea4228d530da51ca451cde069916e67867a5c69adc4ae16a9abd7afb1ee4d4b313e458da51c0e521129f236bd05ea263e294939491f41d3767a2c1ccff2527fa4e3e999090342ccf3dc06fa09f6895ea74598cf24c36a66072998a8481834d13214c53e42c48448596d34549ba270ba0a243fd4f4fca5167dab49ca5226e4ec9d1546c32e9e41cd3294588d91f3ba8d32224899969bce529035a8d7e69942999589bcc49bca427d1f26e9123e9ba8e5209f9ba8c5b8915fa06629981b1419e7131672244ad948af2ccb715e6993747cabc2e068d9ee9f2066991b679eebd4482dd0b16e9bb3e428914f4e89f2bd12224836785b93e5195f1b62ce4294d2448cf2b489908a532c62cdc8981ca5160bd15e932dc57b3e428909d528a5628af6784b95f6f24c969267758ce5f62c48da070b10620d3626c835fbdc5b87f11357c2d2e27c48606b71218fa06a34191f23681c2cf75fa2427cbf7b93114f27cbf98a4606263030ee20e06bf51b15330d)
(br 88
(br 148
(k 8 12 0x16f0d18a42cb786ce4434f2ad16649cad20ec5638a89069b42cb786d3ca1a224d826ccbb0865d851195c0c2848f958cb2ae0ec7628d353c69c1c5ba3c20c9123e06c52165b9f440cf22ca6c81a261ab50919fea19082249b95a6d9f86d91d2436cc60626283a4e85a8493a16ad24698a0ec5638ff1dc56b1c9b2dc5bc2c41996106774da16f72463149b2256a1dc3da6c8941c0e1a991662843fcda52a46c542d8e42cd31965453632e161dda70d0fe56942b48fab320e32cfe24e16c77b8859a74b50c34e76a1bfca1c7c5baba1b41b4a6b318a5b86d3fab49ba8cdc1ecfe5b87b629a6314d3958c52dcd35683c942499b436a0c3e927231265284ca4cdad34dcfe0725)
(k 9 16 0xdb6b55af50331def252625993f34e5648c4fcb562cad8e1e4bd2cd2309726e1a91ad40ff4f9667b0b586a6c2ced234d225aaac55b1e7f257b8b54c43c96b2b27e4fd2b6783dcec2b4b53d9373f7bc960628495b1495bec5a92b5189f6989f0da9b11a43537a89f6a32569b9f6912c859a6cb734cf27d8dd248da6208d9a692b512ba49f6c7628ad87da38b525d9f1b13669a36f786ce48f818b374fd24592626d81893a067bc9481a3626ccb7ba857a2364c64ea124ead26292bdc83a7246cf7a4b158e48d1f2dc63a46c524662c0c6586d24a96c1d3626c9fa0cab62bde1a990fa5095a08f2ad5ea112eada184f9f424c9727e4aad6987f2369b2dc5ba8e528a3294977f87d4fb4c31cfe4d8b734d0726e1a51cd32dc9b92ad4fb2c85793642e1ab5024da657c2e1afb09b2cd073e893a859e13b2720ec734c93a7ccf14741cd2af85c967221ad309728c9b86ad485849abcd35ebed1228c972bcd3263030a14792e5790346caf4d9a6bd12593b1c4d9121131b3fd4240d1b4189f9b5564c507225a61a66b46cab4bc7c559314955e25d8e434c74989f5bc2d3321))
(k 9 15 0x2ccc72ac9894115e8b18eb5a4a4a9f0c7a4af463855accc793a0631c8fd04fb8a853d668b1374fd3f2594a4c2cc454fe3087babaf4c717ab50b54f97b07a4941988a88ff30c0c2acffa8d244fd23a8b1c26cab9f8b340c65b1ea32992bdc2f682236b32f4f646d3e48481c94d29c8459ef371ee2567f2f516ff0bd2ccc65049f4dc6e921255ac0c4589fc0e4a1fc3f9ed6ab31169291b4ad6a9f94b3c3dd1ba488b236b594883a2cb53ee7212945cfd272929c9f64e52907b34d256b1b958a4a5325102123294fad6064fd074dc65cac8d9ee2373f48ea23ec4693f2b8ad244596b29083aad165a8a9a95f73963b14509035685bc0d1b8684fe4a26cb786c863e0bf2bc4daf43d956c738c942d44dafe06545074957a4c465c1d8ea11a63f8cb07f4fc96061967f63ab42ace21ac41a2c5697e7b0de5a83dd455acb3f8559b54115b17e41cee0e9f05acde068d9ed370d7b847d3111651c1e6b272471b26283bdc2fd225a8ab27e7727d462fcab12d83ad5ef0d17e29e92a6e9f918928de699fc48d2b495374fad4f622c7b52c0c659461bd1622d6a28f3f27d564accb16a7b8193f2929194b478d93148c27e7155997077bb1d8a99))))))
(br 123
(k 9 15 0xb33f936bd136b1020d2d3d9a65225c85acc628f24b50b949ee2225c9483a8e29788a6d621072d14b81c944d8b3349594b553115282252eb326d7ab505ac2ca926e5218a4dad44daa622494628ea832e5320264c1a89fca9949a495952628854da7c6296a2527f26c48b165a7b2729689ccad2524a41cb6b24cc9baaa5aceca589320c6f9bc0c9da669bcb6525a43f95942cb6230b52895acc599fc49848ce5670b27e22499b489992a6d7abf0b5948c12a43aad62223e6291f18b2d9ace41371fb496a08b629a462aa65b111360d29f4187b0fe23c9f2d9361b4f7374941a47b9d89113f694ce16835f91113647c956b295288896b0b0f25b0b613185c4506a50b68907f2d6524c53f2b698cde227b0a63fc7f418ad14142ae656445293da5c1fc6d4e5299f929309293b93325a5a8f33f12f1f88a6d6212e7916a8913f111454cd2e0f7370f75b4953e07b35964712254b390a0a15254bae57ad3)
(br 129
(k 8 13 0x10226ceb29216bd03fd65114a616a502d98ea9479594a4c5236a9518a50f28fc8c57cf21e6820c6533f4dac45c9524d824d6e167254dd063e24aa514aa926c1947549ade5223a9b14641834a8c2ba6e6e9912d26ea5a5b2934a3aa56289907f4c9264dcdc5b926c10919b97ab3125a7896c44a889326c831327fae92d19cc1b486598ca66ea585afc0929b652ad4997a222c50834dd7f0b18a5a8895b820c9334a1737034cdd3f419373fc957f295284a5312533f36912930890492267f293f889252a58fa6d62d3)
(br 141
(k 8 12 0x17a52ad489972bf09f5e94ad3135699564c94a26c4f972d35e855cd45e94ad38fa745e8ea2449d5992d5285eacca527d6a1822f5129f69841a24c7304638a596a222e57b315fc2c47e5a14b2d14a2968f1147d5214a8f14a9b2ddf625a8fc9447e4b0b2468f87588aa5560a59c91f23d129b0894d89fce48951adc4d92e4f91147aa56a15b215464d8854cd2f2f2220ee2fd044bc46673f08951936565114bc7c514b53c93125c42a967229497548a5282aca15129f69ac44b6728e93b47c4c5235884f8d2d32fd4b2dac85a9a4a9112b72ac4f91e26cf254851ad44fb4d12b118e5192f9695631c304d23ba3ea35fa668227ca509b10a9f23d6252ce44591ea918e2f89cd052d558c70f6a35fa6622c5)
(k 9 15 0x2dc4998a69044c2cc59c841d7e41c2c1c67227c194719cc2cb634b16b209fd64d2c58887f0fe690aa35a244987f224d21ec9b2249b5b09f15b0b15a693f90b314f7370939784f97f371832f85a0e52a50a58593a27c38c7c4c53f0b44af4a0a2218551226b24954113f1154885314a50a562d5c1c48962a3ea311252ad6720693f86941a9448d466286b5296a8994ac44d94a152938e8ab1129b5e81365baac5bafd2617f51aa9d425e771ec7f26e5a06955aa49b49a94b5948bd14a5496e518bd295254dafc28d4a5ead41a5419f8a94eaae3e5055526c949254442528899506a5549372d13629454995462a58e1d4a526c7fd452efb08f24c49b1c928e247a5c7554aac5293e295462ac96a3e4fe22a3548295072265a4ac429ae7ea35b82a6225ecfd36b5588ab13e1fd4ab5088d1d4abf09f0b196cbc2765ea55589f112a55a8931269925ea3a957ec7858b70b956a4c1525c9d5271d05cab43aaa52711020c608f7375fa4e52222bf0d249cbe1624c56e52349fc898fa94449721a4b912e35936898f89f29616bd12f4a53348d3f2b48f97b39aa844a7c44a469b17a8f8a988a5cea2e441aa64a0d24493f94a4d1f23e27e8322526652b22b6532d52847d12a31069f13f88a3e9b5aac5a721))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 121 (by decide) [102] [106] (by decide) OMA.W315FirstRed.r_bits121 OMA.W315FirstRed.b_bits121
      OMA.W315FirstRed.closed121 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1) h3 h15
