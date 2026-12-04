import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2`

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

def rootR121 : Nat := 0x2000400000000000000000000000000
def rootB121 : Nat := 0x2000000000000000000001001fff000000000000000000000000000

lemma r_bits121 : ∀ x : Fin 218, Bit rootR121 x.val → x.val = 121 ∨ x.val ∈ ([106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits121 : ∀ x : Fin 218, Bit rootB121 x.val → (108 ≤ x.val ∧ x.val < 121) ∨ x.val = 217 ∨ x.val ∈ ([132] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed121 : ClosedState 218 (rootR121, rootB121) :=
(br 128
(br 126
(br 95
(br 102
(br 100
(k 7 10 0x619f6a512e3ec979f92b7b95ea10ab8b98618237986a31ae47cd71ae2e61a94db0310d46e5e46d1f7d83fcbd860855d8fea50a38195e165ea8d123434fea109b5d8fe1b5495192e898bacc9e86b2ee9221e06579f646c14a6b4290e28d49448ab3fc5c95bed42c7)
(br 92
(k 7 10 0x9190e285269514251af4242d749a469f23e6b93e4c46ba7e1a3dd7a6f14225cf7499374fc919e606b52629593f25f1d27e28cce6b91f51c49a173f4bcc57afb182448c113e890bb2245e9ae661224a912519cdf4de1ecab2544549735912bda38558f6952429caf41eb1b305767ba7e4717)
(k 9 14 0x8ba834922e61ca49b91f0d7498baac9f8cea307bc34436522ee922ee6f173ed4a7718622ef52470322ebb3dd560d21fcf31f1870352a54234b25589c964975aaf46994b4dcd32072394826c6b81926b514ac33c840cf591d04794a8358d33dd766f19e46cf735976a506bd2c67cdd6b59103206b59ba2e7bc8cb29f11a2353e4a42c8f26f4a857a543c88d294d34914a35d1a51ca515f234aca62e254b37db0486913958695064607ba6f4137986958e8599836b18ea517a63d1c99a6e8f9e4528bd31e8e690b51a54a31c2caccde7f0b35a8b37d8fb34a4e9212334af4b325c8bb1c5eb4c8fa460c755d8e2ef70f6528c77d848cf6595a88ba661a67e7baf491b1c3c8b2b3379fc7b9f631cd35a89522b0d3c8d2939c8599ac60937599bc6183d9bcc34a8ab63d1c29f17358a7c5cfe1ac639667f9ba944a8b3358b331cff230d74f90d40d1b27e818f74fcccde25cc718eb35aa4e52a121a5e9471464fc8ca51474cd424a89552ca62e434979ae7ba6ebd0cb46d8e31e1a3dd1b5ea845d937818d74de36b313e35e061eea15eccc359363057627cc709b398febd5090d2544de53495287f14a50b1c60aed671737897a84950a132c98a2e8da574952b1c6392ebd2568da4625c25d3643c6e5e5241fe92a12f62e12b39053498facdf65648f9632af414a5599791f6b894b5e070d04dc6cde23659206555289749d240f60f7379e9f74952881c3526c7065a09664dcc73dd260ce09667acc6c9ba2ed311af74d87ba7e49c75594baf56a89)))
(br 80
(br 99
(k 8 13 0x12f53d234dc3092e598612155699216fb14e45429556854cabcb695d52d154989aa2596184c134865a6afb2666221cc9146990ab919a448d3331578a4a24a49fc265494489fbecb6a92993f87f2154eab0551e5324e5350f3495aa4c57a92cb52c4c9b92f4dc9bdacde1f6892666a2649aa929b879224659fad5264bc4acfc4ccd44cc8d5e0aa40cf24ba4c3487f224aa1650aa703c9ae928ca6f1709b99692b526afb52c745aa2e2643799222e7f52ace3627297db49ba4e164743c9313090a99112428851850e39c5d56192990a54c68e4c67eab7db5c8992126a90cdd4e182ab10a1ad0e3face2ef5)
(k 9 15 0x28c24ebed31a6c30a58da16af1ee518c36995f310a7265ee14eb930c5ca654645c42a64a722ac357c4c57860b4ca34c84d63e9914a34cab9ac5e3a1a660a6425d47177a9ae2bc912949761c0c21d7214b2f898a4cbe3a6b88bc74d781842a6cc30f7131353db5dee26a49c752e21d5729d1735c5c9ae918d7308a745ce6f708745e3a265ea26daf031f60ea49ad4993ee3a7a9ae976082153261cc460a4640c9b498999ac748da3ef569a7c618f70de3d4854c9f73f22646dea5cc8c29d177a9ae3dd867b0f761a5d462469912345d4137932ab14a51ca54bb0d5e0de7d91f539cc8e9ea53a5c4897235cb94ca8c5192b3092b256613eca7398f5216d781a4d820af21d327d8af18421cc293a7ae48b839b0497538874cc742bc874c94ef503dc7c8f9eb474bb0da69523a266d730e724c44bbec991178994112e454b2fba4a443792353a3215532f50f6264918a88fd1d2ec305d48848d326124461a5cee3dae5461ee9112ec313922522d70e68aa464b832a6cd744c756a2644992e48c743ec9b244613d91739ae425d32f522a4c48bcd4f64bb0da6bd0f58b8f535e061aea51ae9b8ff1d0fe4381bd4a7f6bc0d6a4c44d56a4d9ae61c74f54b93113f8ba6f1d11b4fc9b246998bbd45a932d7519312d43ab0c4b96a61c7c4bd3f4c8a55ab5c8a90a6488dbd6464e8c91551b3fc5d5eb3))
(br 58
(br 100
(k 7 10 0xc713ac3099639294bd1b09740d32c15984cb1c4cacc515414c9864ccb6ca5218bc0d46d70995984cacd8211b68ac58ef522a4b83d51b170cb8b9862ad32778189d0c14990d35d563da658e22e3d5868d15f5067e1214bb0d4197a1a91a6566af)
(k 9 17 0x28c2658255bd44b899558c751b5c2f5465ab0c608974544a98eab18e7b4cabc488c1558d7186a334e3e31d96162448a348c4cd74c57a2d48ba44c1155638c14aa655e45cbd34458b1dea15e555198fa9cc31a65a89957c348f825e7ef55184cc7d5eb315e4dd6a48912bd16a12ef558897abd32c7097305ea47d2f5791f2373f4ddae4bc9bb5d6a47c2cd2e48cbd870304b9573f12e81cbd8227f1b32c6bc0d6a35c4b92a1e53af563b46b24b048af4f59b9398f89b588b33049e8c18cb5cf58b8609667906b40d83191a2898e93126eb310a81a268212a914c4f51825ab5e520a334e3e7aa542c5eac71ea48912bd09d31c91899ae7ab468e18e35d7afb21aa730c122d78197ab511d19e59b5d6a47cf5157036091b4758ed1ac97435ccf5a8b363836ca4688cf4a9e52209d256068709bc0d66d71194a922f51194aabd8234cc106bc0d36b54490344c45d032cd4669bd4598b38a9ea3d6069b1ee16685638cf23e9bace06d72aa8690d156c7988c74362a554ab6091b2371950566af4c9bc6897a19635a5e062aca389885272bd28c34e5628c5ebdc979f868a5e071d4c5362f49509b5393d5a8bd31c952d496b11224692ac1156818989ed8e28c9ca06ab26d2a2832f45c9fc7d66995784ba64608c153857d742f9369f2cd33210c137857547371a66b26eab26e9b4cc0c16721255322549112a4f566995784cc851960c5c4bb45eb2311d5a90316a9f112bd488af27c6bc0c9098ea73ec63a3ab56088fbdcc70878198e4bc744744ec858ef50976098ed7688d126c699a25989781bd4246f74a9664fc8f4353114197acd8eaf146579130cb0b638b34b90b1466b81b5d3293))
(br 47
(br 107
(k 7 12 0x13316b0320663c5c5784a93252b1c2667eaf8b9ec24e7e2f517639331394ec5d5eab094cde0651c81cdd8e4cd1757c2c4cad64fc68cbeb24f44a93a5c8af3d53321a393f4bd92344599a32f8c8688de64a150313264abe8227c2956a7b28c4e93264acc6393e27da2f514d8ba83039bc6c2958e122448ff3f518c711ba3a5e3267ea34288acfd2613f44b1d7afb)
(br 139
(k 8 12 0x15e9932457992a51ee40d4617a35a6ca329da611a4890a325630d57ae415b64c0d466984dcd669c0d7255452992c52cd5f4517a32c32d0aa56383da149aa72bd32dee1cc32e46529928516648ca5589233957c4c658b342a0621515091628d644c0cde304b19ee60a24818af2ccee2cd3727e81d55467da6434cd6b99a9151f69716646df68540d4b1d15e324b9264c730413260c0d3a59aa95b1a31b2b69ba9e214a0a46cf0313a52b1cd613a305322472948c0c32546856289f95e63a14648af4c89d60c0c48cc9ada5d66f5)
(k 9 15 0x1a31b1963ee262d42250a22596fb52828d0a3d8fe995788db45eb3f1a225d661a259a5d2623a975e8978187f0ee7a9cc4ccfb345267aa5c29f1baac0d820773988d9dca74291d30d2f4913e5989768bd42e62a4b8f5282911367da64b99faf430d2f035181671da89823449f2cc778dd24908899728514a5c9de1a192fb2d43ed0a995987747442ae5a3572aa21e9e55421cd74f8ec0d761334130d0328227347283314c9864646093234c34abcad4e9506fa096242c9b4c895a9d72bd05dd0532b357cbc5d868aed2231c970898daed4a226d123ab30b352b1c5c8c72ce3a48ca532626bb23a5cb4c264b58e89fa8cc70c98daee262cc5a9631331b53b1d4b4942857636172d19fa8c858b38da5c8e972d3131909a21333144e1a46c3455d89d5d66bb49818b3f4ca8cd31134754669a449f9a6b95e9190d626b2b0b5498b5acc6cbb86d3e06236a313268aec48d324f98e2357a6b0d3859762644db4636246992428da7cbd14ec735d5446d3e5e962608bd27d333118e24481a657a1825dc75a2c57acdc50662658a0cc6568aa4627ca50a3c34d149ae4c31234352b4a83da658eaf8d949292378af4ccac5a90a4ae929f099133231621ed332b57b1c4497256e460b5489726b95af63a182a717ab530c9fa6e12252cde36244a5506570d246c5091a835753846d5d5d12257d053261cc626f7)))
(br 168
(br 104
(k 8 13 0x65a06608935aa240cb1f5da643c8a32ed321e4b544a6c628caa085e926895aa448d8bb8f84dd768d12e858c91f3dc8f93f36864c7d0344a8c8b9374f53591891a7d9ebb2324d63e26e06c1a784493703032a5e3e24c8981a8c4cd2f32aec49996b58eae4234d2304f222e12e67a363ebb3057228c8ba3e12e59c5d1f51a3592f5045d1f9aa8e64a5c97a3ecf51b0c12e4de06b36089d2242153224d3ab363812e7bacc7c44af56a4d434b240d72f8ca3a930c98dbd464927031353d8b9474ca2b68d9ec9b11b3d9966e8cc7d46d7)
(k 9 16 0x45cc31a45195e0d6795298615e52b161a771ae16b59194f29f2f423462c5e0622ea5638d70ee4fa443162ea523ab53c8d73d48d0d73162ea50d790d6632c117a31d0d2f54e2f5f62ccc745c5acd406b97966bb31ca7528c75ad242367bad536bd8e8304a38fa065eccc2f481a958f1717afb23e6386f2449ac757ab56ba245986563891a1410b575dacca391b9b8ca69af53631c6516663b143b93e5ea444f8773ed8e21446d2b63a4eae04d59aee3e2949f2ce0687176428bb599570b32594717818f734c7ba8d7a9b8e89a9dcc72cc3bc744788d2f63e2aac7988bb17723599c447a3e12f53af491aba53b1e62655792f0aa91a32cc57b4711d5e8659882bcd33b9962a598519a71f67cd481a958628caf0ee3dca342a7c24d2e09b1f5189357acc3685aa3289237574295e49b1c2cc7f19ef7035a2465ac8658ea5d6a16a7b24d8e24d5ebd22e47d1d486b6608b32bc8ba3a8cb053645d1f4de16283378dc0dae9918a26647e6aa57a89d2949761857835c5d1f51cd457917264c3519b5ae2651730c504819471744b5c2362ef5598206894e88ca42554c857a071752b5c26b1752bd58ec918611b1f538a34c846a9d5e2ac5da946995e0d74f35d829930c5284da1c5d8d6ab176a58b9195548926a47e4644c744d91e3b86b43d3cd74c8d3619b60604d4dbdc7da5c3c91a933d435d33031033d4d7308d740cf58b9f61ac8fa45862249aa46650d691c0d32a323a5666a48d352691d49ad4978f5133039b9211374d8f521e9f358f86d4d48fc7452bd4b58c19a88910e6d52a474f8baed3e3ec610caaaa3234a9c910d64c523329311b485aa86d21632991123ec9aa464668e9942917235221b49121546d31324643b8f69904d9a6628d53abd7ab9))
(br 36
(br 179
(k 8 14 0xbd3045e93eb507b1cd2a505a2bb18e81853b04b527ed12e84ec0c68aecc737a1c4b93e29c55bdc6892a971570360847e9f0d0f73063e65c5c7b996535395163ed112e564c943c0d762649729da6b903062ebb31d560f66087b305a2bb34cc7538538d64e9dc599e52e22e63982ab0d33052a48a9ce622ebb34c274ab60c0c2aa64c7d76d131c45d76b343bd413781acd8225c4f92ebd12f035a85ea7c68a54608ab689929d10b46d0a5ea069963b5c4b8b325d6a33ca3a5da6c313f8d9198f8ab29cbb978c11969718e7b0993d89560895af461a552e4ba38912644c9b446b042ed32b3378608bb4bc0cc72cd920b32567a24495a0bd4489bcb51065d9963da9c5989893f12b398f9dd561bd762f4b33da6646af)
(br 190
(k 9 18 0x1131317a68a6c5eb0c4857ad717a2f49f3988fb5d1d4b861d051d0895eb5dee12ec32466792f1d2669bb5e06b51ae04fd5d4739c6c345726ba5c4cd31869a24353147656f74988da66d12cdea1ea133558ecbd371219bb5e06c123e282a4c365e0ab1f166939b91f98889126998e949485371624485999e6f48d333932c2aeb39b9ee9310324d3245d131d1373dd2665cc53627c68c7424da232c934f8d12930d3bc4d22234951ee659378fc3412a4499cf78fb447b9971725e9b8ef035c8d14c4485a3371a24a967177aaec4ae3e32d1f4f84ca7d0321c5253e81a463a7a846a9d0311f4c9f68ba54bd5c8bd26429c978fa2eb961b4c16b0d0aa97acd26658cb9888194949cbc25d27378e89d7a84e5a264a745e926892065e926996bb1c469224344ae8e499931f126d74b84accc29c994a98e556072f6084bc6193347908c3266569513a4e532c798895c5c515921e48d1dd332f5988d2c49ca441de1a29e5681a2eb9131a38869668d20677a09139ca6646af)
(k 9 14 0x4e5194c4a2a7a9cc5c4dd6635d134109d24495608fb345131d23646e9e555412d498bee7e2f50321a5e98ea717ab59b90d17657acc2bd32c716a61c0e5e0d75eccc5388cc0cbd5acdc61a1a5e98e2d4c381cbcbb59091538a730c9957829e3e7ab045398695a2ed309961a563062eaf4a8c312e39ad4d32bd7a2d47f12b4dbdc9768826662af14e275a2f51562ad32d763d1c7b8d35391f7d8266631b46498a331f5790334481a3e40cbd8a8d32bd038c81dd7657d361b4f0d32bd2a4fcc5724dd3118e97c8497c64465474c94e68c7dea3ec0caafaa8c7908c740e329904ed36428cb45ae4ac34caf958d32bd7a2245550f4f35e062bcd763a64489722257a63ad416a8735e064dd7635d8e1acfb27f1f35d2ed18ea4c2f5326896a16a7b2ac4f8d1434eebb8985ebdc5d8d14b9ef1d21a958f74fcc5362f41dc974cc0c5dc5c4c8995db45ea11f60bdc4ac9fbece64da5c27c778689b9dda21de064f51353e2e45cd17baec4c96a53b4d7204acc6568b8b986a9cb50da26c7931859254fe31cf61ecee9957c8c468d74c89b206215a2b93d5761ea852658e2345983d8ef4186a655e35c6bb1c6bb453ac9)))
(br 179
(br 14
(k 9 20 0xc10a75c87731cd2324579aec138a5c60831d038cb044b976c938a1c5798640cc16b8c335d921eac1232d11762ee0665b250e9d0c13b877146bd5c93f46c551848d88fa3691b449a94191c5caabb34c918d1a7b05ea1a22629a9857aa30975ead58631cf71eac11825192f1b6b81957a974e4bb5789d182b90f74b9a6c30c75e8a32d49d30606d74181a5771f04e982d12cd76f513a609a65dc0c59aaa5dabd0e991621ea57c65821ea4648351976d1348f535caf0bb7a851a94d730cee4393921cbb579b4618a36b8bb4398532132af13268aec23e7b1dd76c111f51976615ca5414a63c65ea55453c64b55782c8d2d76894f17633cb34d481b4dea8713a5d98e5aa948b88b9ecb3aaa3228c3da727791abc28caf3d92e5991d28d9e0d71952b5d32294870b38b932af15e4eb5d9212abb14ed30f6af192528a73da8c32c47d4e7b09991992bb579ae975ca1446c555d96a47c4c96b036088528c7d94f42b1c9d2d54a04b30a5464a72d10c968c0c819a240cd158caa40cd18d8d17baec2654653b4c2563281b04acad572304345465a8f716b1baba143ed8e46caca74975aaf42956a4dd6646d47036ba2417aa327cd63dcd32bc9d9c835d06bd0da774c8b12ec7b9a6615c93932d492f5122949f13e53ae48b9a28912334cc25d8f52730335a644f8a527eb227ca75c8cb448af14e34cd6774cdf4ca22e4757a133177a86ba7606a30f78eaec8bb4e822e47b15e4b912bd0cf618bb1ae3a6ba7d6a91)
(k 9 16 0x48c5d98ea70bb2ce3e9920629cb53ece640c32d0344b1e9e28c4a9a2bb1ee3ed1f2f503518f75dd3c52636226463de827348865b1c46d574c99627cb3099aba66d18faec9789d3794b0343c745da062ecb58d93112a46d1503609a62f4d17b88196b1b206c1206d3438d308baecd34a8559233054ebb18291a8da31f0d3438c155c0cbdb1881a367ba8c47d03338878d9eebb12a8197ad3a7ae4818952158e29da60f6612153951848da3370ba50647175d81dc7b8da8c48972d31a28baee9e27c971bc2f63ea703066ab90bb91ce63ed12362ec974e89524583173991b40c484b340c9bb463e3062e4dd178daecc7236d343bd4338918d8cf5a8a340c974e85aa3491236977b85ca5ccf69b0c7ba36224996392246d8231c3098e1cd824bc6dea1324889744ad442d1b44b1d7a2669bc2c2cca39bc6e06d722e6294e1871f4cc8a9831755899a3f0331d96091c84ee9932448b143696a246993b92ab18d89512f4cacc479664ac5d76af))
(k 9 16 0x35d669d2c44387b21c7d94e734ab045195e7b9a61465ac6cf714ed3399171967a8a73de629f5d8c133e06196bb40ca29aef723e98b4c378f63ba46af9ca442ae619aeb325d3a2746d5887a9af330957a95f2f1ea6bcdd8319176818bb2bc3798630b4c81b052a2067baec53b4c53abcc14684b94f1f45c69bec7a97a81cdc254bd8b8f734cee3dd3e81c8d22b912e5d9ee698b95664221c7b9a6b935e7224445cf75dc4c9b30c58c9d5da1cb64e46ba5c246f751895b0da71f3b88fa9e870d3438d3a7ae48bb0c8db5e063dc7b9a69b1a6b91319ab0c236cf5a98e4851b4bb5d7a25d0312e4c4c31b26a345032469f9b8a0c8e2ebb081c8e6e065488c33528f218fb4c8da4640e5e465238b92310e6ba7e6ec17a91b4cc8698f47098d566aa3c7c539033f8b35dcbc4e4da3b8b337c5c599365d9173dc8d5e991824886ba8c688a521cce345174eaec16b0d6ba631b0d74f8b935da2f7172d38f93105abde269112eb9048d06367b93163b5d7a1a28baecc7262d323e2e62e18eab89bdd96890c30c2d78f8b37a8992360610eb3206b9166f55d87aa958e1214c9b55e31c217334ddaf034e9032bc4cbd582c9))))))))
(br 107
(br 100
(br 89
(k 8 13 0x81cdc5a88b6093d4559b27051ad5191a321818a3214a18d851a1466a849abd466947038b850c84a322ecd0f245d214559b5f939fc4b8a1264892185a99a22547033d4a12b845b35262d5154845a9a31b14626d9a28ccd81844b3542297417ac5cff3f1365399a2d485926cd45935434d10d62931b4359b414b8a521635a14a09a2930c329d412e99aa1236294a78b8a724c6b8cbd58e2b74122e5a9d450917345ea571177a9ac46c35d2deaa751cbc215151fe368191b4bc5c93f3ec852e46c2849990c0c9787d90a5d82094a92895292e2ab494dad59a3448316a5386d68a5c978b534677191325a94e2768d9eda33751c7c4850d4c89b25f194f56a4f56d4562e0791475d204af2722e15d1ba4a1b2fa088f9412d64ecd16aa33f849e8279282cd49893c4c93a8d4eaf)
(k 9 15 0x25c52ccb5ac545a8a129d835f1824dcbc4d96b3f1139f95f4666624f5faeabc2928fc554657844a8c33512b5146c105cc54c15199aa114a9f99a0fea329d82f522a9fb2c5199a3354a29d822bf3d53e2aaf45c5c1dc45a955622c9b25e49a9d821154fd16cb5a844ae497a2c4bd169313f8b8fb3dc5287da25834b979dc5c8993bc7d46335151369713f304e63dd2e02e67b3b3cd7e2a25cb92959a8b1328ba827757c3427435b0d8222c8fa429719a9fa6d6a04f4c90d455162642fa2d7217d6b3f0ca116895a9fc9a9294ce32304992d66f1f518328ef5f266aa8833a93c0ea40ad506a3142528ea22d4149b355f03047d1a9713a44aac23c4bcbc90cfe76818890a71acda978fae54640c8f8f621c7b4d9573f2064fe3e975ab44142fb9f8a19788b24c49a84458fe3d51ec35292f12e4bd8246dee51a8421622c838dcbd82f55382928945a941ad169740d6a4843362b271a22948ba8289a48cd2243090aa55082262ea57acbc6889099aa12fcfd5624c8da4e7b13f3064e28e2a2959a8b0f62848aa763683079334fa50aad5ec7))
(br 125
(k 9 14 0x1170a54fd962b28933ccb86a2c9f12ed1135475194b827e898aa2e26bd13e29c7f09f2ea2c95508a7035cbd2e7705ca3479458a5cbd2e9386893688a71bc8ca4c98a325d049a7d17131131331b988a18ea557ac10b54d956524b52e61a13f44a2c0cf1b13f4799e37a2d129b172ab0cf5c8a4a7ea123ab544a5d7acd17230cc514ac111e3fa6a0bac14a8c32e502a18b8c5035a965ec116a27e895c8a560cec1e53f5c92f4cc4ee533f60a4e1a112b53044351d449139f9195a88ea325d60cec49d3f5c90d4751960a4da2a304c9133f5583fb054a27e44aac688cd22735116a544ad50a2945583351f495291327e879a92740ad5962aca714e9f13749ccd255566f08711ea327f133369230531334b24c4c14ad1c21cfa2259a8e9152253153a044b9398a855a1ca344cd44795622d8a2554e254cd3fa95423044fa7e890c14c8ab27d129504591ea144b357ac7)
(br 140
(k 9 16 0x40cd111740d4268b0c25e8b23e49a7e4222a8318697818359269768ae4297032862e67897a150347da2b314a46d3bac850a942cab993a5f1533d161968b8b8a310a508409fccf65c9c2b32f90c6d6612e67db51d19e54d13595e840846d4f2fac9592057a237598facc518975eb3da22bf4709d1ad3e05d68d648ea04fe5663eb328eac9731523e3f8a14f8a14589dd6418c1bc9f45d7cd63fcf502a502da8e7648490947274589927c43a429716616cb344a8e36cf81ad416b2746d325e81968193acca58b867a04a388141a8e0619e991022647b1155aa06768d88167926b990abc52855cbd7a0aba497a6f1968120649d96a55a91746cab12657acd3225c40d3a4c926b3688bd0a749d16658a78da5c93a5f150ba1fd2f4092f49acc22e9253d174383fa04f224ca790a9542c724eb58a1097d2c50c6e9f49638c7117330af292a11bd162846f4dc9c5254228deb4b8b86f24c5d2664c88b26c8311297a9d6446e5e93c4d7a28c972969391f4b9dca5a4e4baf40fa974ca4da213a5087ad54a593b4ba4f654cd1c49c73276974ca4ca5a4e4b8a146d8e25f654544ce76971432745a9411651d2e5e456662668da4e9f2ccbd25e9dabd6a4dc22ef62f4f5a58d12f44c8faa78dcbc4c83e975861e47d68cec4bcaf458b94fccd2f59908cf26e9f0a54f9296793b13f3316a68cdeb28709fb5926ac94a0d6a5107592c86f33da33d0b5ac94f30c8f99e7d03a96489acad453cf699a4883368cf68a8ca684d95f6349e8e264af24c4f99ea59d8688cf5aced33acc8606c1)
(br 90
(br 155
(k 8 14 0x45d12a304ed355c96cca4da7c265364d45199a5b44acc25e929c89b0f6a325eb24e49392e8e9bc5ccd459946811664d8815189fa1ca30be9dae52f592db444f845b3c9b19eb34c8a319e8b19eb35c89f99f0d272ac86fa4837c6e1a19e8b9aacc2cc8b528ab27aa5a4b1d1222444a444584dacc20d411ed46cf3c87b44d6446d2e1ed46b968a145188533453937214591b2367b9ec53a2c9b4f82059a8919a9b59844c6c0decd44acc608cd2967a328669bd128b63a840f24ea3cf6334970ca9ea94418d6c14f816eb29f24221eb2d1335361a35925c51da240a2453d7246d12a50529953ec1518cd204525129ea94609125ccd48587f9389b346421ec68d06362249b3463f5959c0c6096630536284919c94f0c1359ee9b4c855b1c2ad8e45c4c8da3e48855c4d1f9a88b2ac9b8ebdc5991b4752e23a6f4db3512bd)
(k 9 15 0x65c3466c0cbd25c14f1313e6b3dcb240cf315206cf17a9a92e19b3913e409e62a19a4d65e9b59a84329364f52e59903206832cd9e9922e8991744cb224e8db3c2b33f599274759f033cb448ba1a196ab639a219f0343497acc28c9781b4493899c75ee27e9b2369766af49645c93c4c7b881a1e7e40d9f1d087638f75ec566a292c734497a3693acca122ecb2b65263649e26474b4c9c93c55ee21aada6c972cd9abd0b33ca3646d0e26d9b0337863966cd1ee2369766af446d0e6693f236cf51c0c3de4e49e2644ccd8bb2d02891965e98e2527d26422cb36591b29e6b81ae48d8a78b8c10ff154fd16116a5639661162dc5d1b4fa8428c9733e066598e19e49cdeb9599067a12e9fc0c4560645852a858e455ee27c50b1c3face4e4a48ddae7f3d07f4f90331d4a40cbd6085e9166393e591e48193eb98ad3ca62e47b25c4fb3c1fd161ee7b19a4554e8b4f93963a849f92e5299e45d0263b2c6192e4fd4623d3f14a7f458996393f3043c9fc2e62a529826b4f91d4844fd172967c0c33d32bd32852b2c5191b67c0c478de81c3427e8b6588bb2c8aa8e06810fe6788db3c528cb409fe7e978a3116819bc3794a409fe2eb321a9a86f24ea5a482dacc334de8b5088f8189ac5c5293f40c9d96c712e599591bd564d51d8984beb3151598aa273511612c6f55c75ee23cb309619c65408b337a5d9abd448a32248db3c8d93e4bd4951acc8da5c4b91719f2105d4393f40c7547031139c855a451d44af5a34b))
(k 8 12 0x45c852640c8ba066551ae426c458813d87f1be828966acc26c4d9667f25c5c91346d17475128b66af48b8f53dd4f4c917538613350314f214587b9ec8b1ee9b5e86f1742ea6c0decd8ba25661ec818c25b0f74d9174d4c2669fc4ca5c40e2e174a58d8cd8985d196428b4fb0424ca32ae3289f53a2d8246c9329e7a88bb35128b5e94129c204fe504de8959b1c2257a27c8b07249b447a87b68b1546142bd0b34988b5eae59a46c7a9395ec5c8b8a52254ea11262243c9bc98a7d429909d2361453a897ab458e334f518e33567291863d57a9134431c63acd4224cf5689e46182bc93b9cfc46ee7316389359a644757a22b2723613b314564e9f0f79a889cd422c923c974bf3f1425ea924d5eb2f63a2682ab)))))
(br 103
(br 125
(k 8 12 0x115172b522acd097c75195e89bc75a20b59dae44557acd9fa5c5397244d2668845986a75e84f626b312ed15a815124662974daf444acd9b1b23a89849d5ccb8697a11ba4a1c438ef5709ad5d0e22666ad4cf1f099a48891dc668cd46a6eae5ecdd6623a9718616a938ed5c1271dab821d73579a84ad8e731f23e46e2617a8b304246931b8ecdda2bb0c333427f3b94a36b98684b91b4551d66898a329758ae57ad313f8998666860b0d4e3054a13f59c4c2d47959a94cd4297ac7)
(br 105
(k 7 11 0x2ec26642c127e146999baf45e9871f1220831ee9b4caf54640d5e2bc86a6d62c526e2bc1dcbd588a7abd2a9930cb58f86d09258a427baf40974a897aac863ec328e7b886d766ea7a2d36b92361630d4841629b90c7422c8da767786ae490bd66e1730d077465865c8b12e461a549f4d8609733b7ac863ea7)
(k 9 15 0x1ea9ba3e2f5374dae45cb2c0d25ca2d821164da3eaf5e8b912a26d62af8698ea70bb1629b8e8bb14e26e3ec17a89b136bb5cb442657a65849d367a889a4e9b3d57622d572ce89c9d5e99598cd2ec65abc598cd3dd362bccda7a2c4d8b312a9b57847cd69f2cd7627cbd7ba65722f44c972af5383dd7a608c13dd771313249d662648b5dbd48f957276f749c974d94f4ed2744cf75dae5a28d0d15e8919ea990bd93b45660f559a6453e06b92261b572d15d9030a38985dc7d722ec49c9d36d1608b31666188fae4919732753c842832759997035782cdea5ea06a30c390a06af053b0c53bd65e14ef59b860d2e26c7418273038fae4cb1822868fb0e4263a9c658bb3053632c46d4660c7d8632c8dc7c49a064844ad663ec15cb452f1912647c47ced2e5788f4591f81903107371217b95f1311b2ee6e277218cc7d3e2bc1651957835a86932bd722e4a7abe1a8b0854591f436369f2f424d4a2c55ec75388d93493846c832791abc93b0c49e4644d3b9ba942f58624d4a2261ee432724e7157c649b833a64a72365764e932bd039e893a4caf13d50e4f038cae423e81a932710e538cf3b528bb26b2740d722ec97b1c14a67a4c9c3fcfca08a5a4c6e264fd034348da6f49206a366a256615e4b89793c0c5ca422e45cc664e12f2781a2c22522bd27e4f424cf240c664e44c4654b2744acd9623ca732c25e061129765847d2e9fa06894994912e53d65231d23e6592610a26f492f8f79da8c429269f3e8a748c4c44e4e44dee2a28daee3e23c35c7c8f88ca1e4e7bb2d2e22c12f3b35c6c46d168553ae5a2b5)))
(br 99
(br 101
(k 8 12 0x3d47da1c2e8f544e6aab2f44643099a6509f939e5f6a526a3ee922053549d3f15695bde3a2ac8ca962627a9ca054908ea067e9766ad47a9130792264ef55593f27f135ab4457813f275299a797d83453b2724e9f1264399b3f2463eabd5648c44a7f1d08949b348a8418fa9d2328f91abc9ea729f93922519479394f42cc655ea55a93f2465a840a74a78babda6b11419fa9e24efb449278c8b529e52512fb1671913f53e7204f9fcab7dd25127d8992b44ca7c9c24e9f588f32323a4c67e4e4438d63cd264efb1624e62624235a2c3ca7c458f34f93c654a262b104fe7b3991852ce633133dc558b314ea58c85314140c64529e6472757849cad27256a7ca48b9391e64e958bd24e8144d0445a7a449134989e913133fa2e4e43fcf43fa264e16a812f529a7c8c988448ff3f91844a3c40a927f93bed9aa1)
(br 89
(k 9 15 0x991622326f4c992850d12256a49d921932f45a4c292fb24664cac899f94128255e472b2924e5031997a845089340c4de2ea09f6a14490313f44a4c4be568ca856a1325596a64a142833f55868cbd924fc155123a9172f5aa4c1932b9f92b16a408b58dc665ea189a1c18a499e5194c817cf2857d889a249324f035a897d5c24e7e97d2452516126352a9454f5498dc9d924dc958598c8894662f2f4fc29e6e1633f7dcc4449574e52327a9ca93199783f8fba4a267f1306b24c42a9cde45cab879a4becff2750a94559f6292fb089d249ea93035293f2932f49ad51216a8ba4e4f54a256b522689a4a1421c8ba254b030869f6821f49fa5e895aa4d9210344c9c8b9f63b9413ee56224df3f0c944837a256a226931126fa0cbc4dd2f48ec64e4fb93a263254124efb3b88114989c5c40d042062693bed127f50b344794207f8c993032929c9928ca864e2644c92e66b2464c0c4d68264856cde6b09537a9e32a197b0c49d3997844cd62e10252c5c25d022848b43850a962e2c481142a553853a85872f8c87f23cafc9c3464e346362262e89cfc3e85291e5397443a262e21c9388b43c644299b13a09a21d4a561cbd92f5053cbc53c9c2b8fe22d4f2350897899938cd44e473d22666913336472b0992065e4ae4f195a9232265199b2b256899ea8a83fa56b566cfc4ae8a216267a85aa4d9b2f0cd50941238935a8499e449b36be0cd2067a8ca2d1b91c9d92af)
(br 83
(k 9 16 0xb544a14182b532516930ab9182fc662a43535525121fc64cbd82a11f68c845a5f1364855c6452512b5428ab16244ad493b252625625e6f1d13997c4d272929a893b04f795a374f1f646497d263a2732f898a5cbca4a7c8c84abee9264d7e4e4644ac8c26b1347696939499ccdca4b269e8b24e3f91d49ca4c4e5eab50a946492a53c4b9832f4c825583195e893a5e7b94623d3b1529427d2f41b049392b97a5d42c30b12262f8a532a2424e6544b066e08ea552194a733750889305a62360ba3792640cad42970fa479428906150a9446d4b979179b8392c656c18c82a92eb126a1acdaa5256939139a8a4c648b92789cd65ec164bd43698246c51d461bd8252cac958692042a8b2127909543d34a9517235084ae325288ca2d2b91ac449838c6516c15a89ed3d2b69885a56919cc4be36091d5d171351657152d21431b2bf2b8a81c47d58a2c6f1635f608aea42285468b91c9d92af)
(k 9 14 0x23b41093182a337d3cc31a68cabc64a3217a893062e27c5f1165e8c9465834f9ba0c30c9bc5e9623a57a2c4b8af52c5c35b0e5630e168f1564657a2bcc35294f27ca6c649ab2583130ab4fa9e26a9fc5455a24518b9aae7e224de2c43ba3252512ab3f939464894f9f6262726b12735b048eac444cfeab52860a8c35a7c52a3c4e94a6092e1ad3e1e49d47c9d860ae8b28c4f54164a7256d133f13993a9e449bc45c9cc9cd6525128f139408206728b589567f66bec558a17a94f529410a545a84d357893256a111958bd491a32af418d308b579ea123a7a2d4aa14788bac457b04579ea45e3215f1960932ab29e246af296567a9233044e5168ba9632a1898b12842f9625e943130c193929227494e4ab50a95f6c508f49a060899faac325765aa14558c92d5122acb560a4e261f6c16191318217d13370419e5124791b4bb25ead1))))
(br 123
(k 9 14 0x4dc851722e2bd7aa711f5cb4426d5e27d32226af47e2e15f212271715ebd5389dae43053f1368a3486a2e2658a087244b94fa471f2f54eab1125e9434f51f435215c889a2447d2e4f646b968ad42bd1f8b88f15e8f9de1a14b0d6291722e294b9869dc2869748e2e25e1aaf538870775391e8fae5a2c916a3148f92e2bc9723e9d897b06967786a9c14f1f4bb4592c323e86848cc14ca7c95c5c1a491a6536bd8e91f6190d27c958c12353f1f22a265764ad8a28450a7d831d0a18b8304c93baec8693f3b8fb0d4e13748e7e53e2e9b0871bd36474993b87722e86a6e9f2b13b868a18ba9c4ee1a29f154757a8f1764d92b2a2aca249b13961a9e30e7677869230de1bd1d8b986974a8ab26c991328b986975ec7d72d319a2257a0975c9131717252a1a9094b23c5ca5c7f9f88f1fc8bd062a8b19a1fd2224e9aa3a1fe829111d3fb3512bd0449fe265cb456a2bf130bb4e94e578b915e5cd152e30cb92bea526a9e92e8aabd171722a2e52e5297622b1322a1dd2f3b57c34538c34e8b94bb459204bccd7211f2b47d9b0d12245495c745ac7d9a53c4752f335caf4a789fa1c9712eb98e89766c5da6cb)
(br 87
(br 139
(k 8 13 0x4d54716240966cb18a2c596ab12e29d822c5962cc4bd2159ae446b0490942cb378cb2ec65976b314e5d87ac859697408c529c59aec20c2c902a158b2d4b19143097a1bd54f4a89b5889b08d5cacd9a0a72cd321545999a6f5ca36262849d1427ac8450973130a79ea8d5cb349faba55c55cfe264843baadea4644f8eeab053c8516a1939392e4b516b1940ac5972318a20c975383fad56623c336466092e9b10e1032389a9c2829eb3646b35d8972cc4e9e413d154e92353c849183aa167e5d8b328229e6b2393c4c44cf51414594140c9e46535418a87728a9ea2d4ab165b244099291883325238f9762464565677628c92048f8cda7aec48d62c54d8b116226c8ea8b2b8aa46812554e515212464fd2340ac4409421368158b3596d3)
(k 9 15 0x13f3049757c539867718657d970315944cf59a88a9dd1322625e7721336beb317a6582a290cae2a4ae62b933864b2c32e66b94b846a554e3249930c30cbb4aa9cee1dc908ce272a32c4ee7b0b95e836a64c329e4331058a554e29d7297aab4c32d2e3d46692a971925c8649dd7640d974f3e81dd6240d76b912eb34c859b2d6a2cc954ac4d8cb5892a89c354f230b530d6628cb11454e58695958a3a6759095618c3628b52ed7259d9e061672f12e9ca8ef51325a8b36184b8fab32554f3b90c6429e9b29c2e51b13053ae49946ace462cc4d89559c0d218c91329c4dc0c43838d059ab36488ca84c91825e8a112a9790992a70fe25ca709537b042554ea18c8a70de257131e4cdaf81f64266a352f6508d294cd9ea3242d35506564727a0fb214b8feb564acd862ac5256621cb181829d42a525c162a545d1e431904fc4e6a16ab13360627c3354215d628b29c1fca7458a759ad6432327e51d598a87f29e462c52181853987131e48759b259727))
(k 9 17 0x5c966b504ae96b35a859c9df7350a18c91f285f6a5099ae45ca5c5caac9ea9f0391b2c8f8c189865ae42e52e8106d5c9824ba9632206b90d126e3a66a26b35a8b9136489726f1518f996810b98a9673518245a3e22d96a57d903196cd1667d858c6597270cb459194e91f60c4c8984da2d1b4692ef591aec5898a2c5964d5862ec91ac59ad30a17d99217afb4b84fa842aca19392f191427ab258225d130a54793a4651727658a1a5c13ea560bec22582ab12152b243ecb58e8b34d48b898b54654a172b32952325c8ea9e89ad43f84ba0445a965efbaba1444d126092e12e8161af45a92e6491e8e891a34b532626cb14a22c264d7632529ec6e4624e4dc8d2e1828718252e47135588744c46912d122d92f55d8205434f1924b98217c4ab0542c310a25c9ab054265c75a61cd2725c2552193893c84fe0bb210e6999598da552f1912ec918245464b0428f2b8da5e32305172362549960af5f6a304bace4ecb0877aa263451b5c89927cbd9884c9129552889264b91724f97a3b99582474869a2b93d53b25e34444af6b29b0b96892a89aac4a8a7ae65e264345172cd3339276268d9184c93a5e92e60a6c9aa2e5ea244c65e14944926268d02967260c4e2e224c15e995f645c9f34420626891a259ae56a4bcc314ab30c310a46ae69a1bd82132a391b444e9821eb23518812a2a597c5c52854676b98a89dae69a49c1f6b29760c86324855130d130c13bc3444836d451a4e8f544e46d125e9089dd457211a609dcd189844a47357aacd92bb14f5c915618811034f30e1a0914e5731729f0d588c126c4ecee8a982c34c460bd64226c90bd4c509924d3614299465eac10691dd322f9422529ca327da852e554a146582c34ab4e3ea7)))))))
(br 123
(br 105
(br 92
(br 94
(k 8 12 0x23c5fc8c4792545e7e9733c55c47ccd05449172465063e8ba8c2fe2e8fccd2e48d9e851361ce7e4789d9964d9573f23d2e30d256789392581a3c4fcca1ad1a2048daaa5cdb2101fe8b50a5e4209a9fa6c5053655a3c46a4223ed250c55a3d1fa0a5cda2831f14136a3c504614090abf51c542fc8f50836c5c9f9bc22cae244de8f0919288f45b3d362448ea4aa09b55645c8fa3b4116344889b4c943783e8df3f92a2e9111729840a3cff458fa23e9b37ccd2ecd)
(br 129
(k 8 12 0x32c3696a9b09b3684db368a26d6a0b5aca6cbf3f0da45d22244acc8412a36aacfa0d66d4c987458fa5c22d9a2143e856a0516cda2891aac4089dc954191c54da1565d133232052213681494999088b0872b44967eab2e89916326caeab919b465a056a8f0ad9085b484912b42f88147ad42446d2290e22d2590a5e560b595a4c8b28291a86bb83b3c2c4c3266b22d49925c4955512cda9b919151231d30c48d371713b47ad48e8b59dc85022b4568918ea6448c2fc7417e433b40ad526bf)
(k 9 15 0x41c126a16084799e93126a166c7425cfa305324e4c137c7c608ff0da8f33cbf9d8aec754224aad20e369835d06f4ba4a61d363e10732cbe3693b284cb4bcfc9d9968f196ff09b23e762351d50b3d17210ff4d94e1bc36a057e1029b3fc4dafd4226c668cd3fe723268a2ac9b90a5c4b93125d764e422a9acd0da51c548aa9b214da063e32426cdaff0de64a5c2146d4d836a429b5f92e8165c5c1fe67a2cb54d8c15385397f330cd2f8895f8bf6099e504cd22a60d3ecb2b499254853313621dfe5fc5c47559438b2a1e9e4551e12a9316a815f9212d59f2b50840afc4550e16a9b25e7e14e5aa0490b249347890a2a60a9cb55f849a2cb567cac5185fb343bc564a19e8b12e770813096abf90bfe7624499b3455821d9a90cfd366d2768b89b22dff150da1b62e3248199a5d962fc668ff90a5cc10ad47936448914cc5192339137214b8add062a8114656d2225c488db3f6687fa766d908ff6093b0ab51d062a778fc3453d4e26d2305aa9e7d8a8cd86cac29cba484fb072435749845e7ac127b2109b93a5715508cd48495c346788f2b6bf9193f2fc8f1514797f230cd1b51f6995c56762d44797e1572b66c352129e4fcbf23d6b1526226c64aae9e4849fd152e1029b5fc5d96f9)))
(br 102
(k 9 13 0x45c1bcee49c3467c0c45ac423c7f4589348d3ea10913b86791f694a90243481509a4102a14f840a851f8b8959dc4f91533d02a112e8ac7e1a29a9ba046f0815ac8c48d36678a14353e47da48399e91ca60679091c5436c952981a2e05aa4e533719e4fcac9da521867727eb31f86a2425699c348fc5d2e23f0d47b24379f223e818b826e9dc3523251238fc5c4e4b24cd2545cc344af53e27f0d45c45d03032061bcc3869698ba255a16994a4c49a04468f92aa4692345e7a895ea6c33cf92528e9039ea8a5948a7d6a4344a8910f3334f84b9a4895ec948e9338688126e06c323e95893818811263da257a2044ad9e791ed3eb50f627ca4a7227a9db4a05371750afc379fe1765aa24bf25d0206949902ad2ac568b540a847f8fe22f3f3fceeb1868ab2b4a11293fac4455252c8da8908f93a060623a9128423c4ceb297509a45888fa2e970ff1550ce427f258fa2e5a47f0fe40d1eb58aa257a0bf23e5694ad5f2cb)
(br 97
(k 8 11 0x9883fa662a67a6c3789b67c1c326ba818c98a89ac541e62aab26d3f1f23e67a0e47d074e8819e5071564d93f1f8ab1419321176911559a8de4347d64b053b3b89f5086094548652ab4ec4e87760917435221929518217336a55927790aee3ea7050a072117b330aaaf4f71fada962668fa7c2054225d394557b1726a2363e47d219bc0d364844341de2b2140897272894566b1f121476b611b35242814dc0e76bf)
(br 127
(k 8 14 0x2f5329f0bd8fa8cbb0c14ca1a2ec2ee92c18b97a9b064a5e4217721122bd478910ee13f15509e42ee422f5218aa653613e7b1ac8ba2a4557a5aa6c5e91ebb8fab48a82d9769116a9b8f81369d246731f4742d537155e8adc8d8e4949dc54c1112b5868611222f4b117a4ea84d22c4a13cc94b512e5d85ececbb3489f4da66420d74b13ebb27216a8d8f9394549d27d4225d394557a9b8bafc5a95a22a6d274b513640aecbf8b8ad0779c88b8aac4b58684987f5085aa3c8f9fd331522e1fe2a895e8992845a889589214c5151236956a2d8ecb)
(k 9 15 0x14283c541327795a0ec112b8a9765a89d8d65da549f60a9c5a82850222cb549cfd62126b12ec47ad532cb20e2f63e40c20606b5132bd4785e847c0d7707678bd1034795abb0bb3063e9f628f913f210a19bd7627d431713f1f5388ba065e97c8f658838994799f2111f5d847c0d8f45081a3d1640d8eb5063ab48fa0ebba28bb60b14524a18398a18f075a89d89f9598c18e9327d4329608851a43062f1f5da9c4997a18e5e9ac7b5086b2525f1333b4286f2971713e48652a7398a72652e16949ad44c8995696a4b16a2d6765b142545214c8815a9ae0623e9f45c27cde8b89f5a8814cc0d76bf025d074c98b41a285ea5ca745c284d21bd335f90850d3cbf2b447d3294c1d6acb8ea444fa3e10af95a853cee6f47caa9358fa7d8222e23ccf47e42bb067a6522bd0a1458a14fad55a17a6790733e8a912727ca7447e6ac10994f8692657a14f3b284bd7cc558a242b12f4226aab547c8ba065e97c133155ea3d96065d7576990d24999645c995dac422ebb588bf32d33150995f8a72849962a141fcb1659396290d23e42a7c4fe73175f847e4b2117e1dd1f4fc5d76910cb0debf9091f31440942bf0bf40b2e2e7ca748b89910e37926a745d2a2649aa4650c5c4f4ba86a9d3ec198845e42b108bac642911039192649d034889f50ad42862e24c855389f5ab041f6424e94233c379168f2428baed2214e772f5826908b4e94240c659175f99f21489075a87727c0929353a54a160ca433d7627d6a1bc589431713eb55f9071eccf22f153058a7916a1e45ead64217e5ac864623e2f6bf35204958bd2d4a38fc8e2a27d210a35e8f31517ab53d8cb2fc4c48f6597f2117a47c8f6597f152d4da4543cc859e1314aafc4152a4fb14a160a663a9b)))))
(br 95
(br 98
(k 9 15 0x4c92368a8c48da248d8ed726291abc1469a925acc0c92903b4aecf226b0322e92b1d5a5251a26a9527c57b1d038e8819a31b18e68c4c819a2a08f31f2823cc5c688d19ba3427e68937236b8cf6188d2473589af41773f3689ba0b3114631cd757d34f65345d96d3752c36729111718703344f21870723e1e606a54c88bcc5924951b226506368b992af40df245c45e6228dae4d627230bd40d1a3c88d414d230da26d17a50a622ac4ae4a8b94e81579131471f6b8830d2791428161be40d3239a9324d4bec943ba65f21371f1f2aac0da2a59ca74275422050d186bd4885388129672a123e4354e8b89aaf50d40d17618bb08d5dc5c2048d5da9cc3a4a44b224452d2b4ed5f2504894ba2abd03172768b987033c8a514a638d730ca54e89d09d9ca6a9da954557a05f20ee4f8855ea8cc71032f5869d10a274ee48c8d81882913a0a8d7a914c86b986f940c52aec46903368d730ceea3276959350ee31ced2b7ca0628b354ad318babd931509f40e3e8684a9cc8540e3a434868955790d27daf393084a91aaf0b1419465da4446a6c988852bca11a627390afa2be62e4344a9221dd0b1d15e214a189ce424485639a452be54e123394d44dbfc4d63e4e646d7046a3ef99a821a5941c0d1f9ca95a226cd711f9acdc0ee8d9aa0a9d29235ca59c9379a87fa147f94a7798c341dc953c8ab28c9b5095982c7532c1)
(br 154
(br 90
(k 8 16 0x46a7c4d8febd8aa440d6d726d3ec11ae528cf295422958248d232913657915618912965224c8127c50a9463902af30c1eda24fa6eb27922e8f89b35e7e44c4292e819771d83913678cb196c32b28ea6c46a462a3fc4fc4c63a1aa511e86863a2e8f2848ac34f665abc67a2ac311d143133d90335b5e9624d032f481a942853e52c975ea06c31033588ea14a12f4f6d70bb4f890c1d7a9b9b8bd11d81a9411ebd31cf6af13e1ad7a9b0d62babd3d8aeaf5034db5e46991361a27b6b90d22ec321a8fbfc6389b5ec742f63a2f63ed7a8865a07174751fa28812443db5cc311f619ae2f523410bd4d8bd6bc8e2a8916d46915868509158f996a51768aa6e2644c4e8ad36902a31212ca355e44c4de43030fe1fd0351c7d86f9)
(br 96
(k 8 13 0x13d28c6b95e8d1fe8ea8435e462546ba7e3e61131434a1528369ac7b6b86d4355e2bc7915ec90a586a84fe065256ba6d23a40e1b374d8349429b142ff142d70ee4aabd1a9915e47c4a676899519bc34ca1a42c8d27ca944aabc255f24fa6eaa21b3b47caf6491544c999133fc349d2b2a4c7542a70bb7f8592a31f40d4a4c5554d81dccb0d1b44ca548692a8d5788691a8e9ec5789189a3aab26d431712b868498d68d8f82451b1f8990d0915da35fe2433b0f946c7c0d31faa88d91a8daed1)
(k 9 14 0x6893250a8c5e93250bfc50868a8e46d724650abc3451a22e68d561aa51032bc8192ea18e88fb0d133fc7f94abb192af4687f987371fe1ecbb57c8d5a2f44ee3a5e91d2f6462bd1a990af468998ea84688d12bd1ac9428ad17a8186b3191a40d362949b5d8d71314daec479ae98abe46990c24c9ae47d03619175d8992b48d57b24db21052c5cc3505121e4234c2f90550f31da0a8c1845544b1d4222f232821b51a23aa117a81d05469b23ec30ca3c87f31d424681551a50d744dc5e4621a850ca8ea1a6d2f48da0abd3245c52a1a21a99368c722e7f56853be50345d1aaf35c2b46d3f9034688d51b0d931515a5088e97b15a0856b2c32e62ab0936585062b1355a843d9561f30d23b452068bc56962f682af3f8bd05ed062b3d33c1b5326897a1034c97a5ba0921187039ba8d3613235df268a2e4de3f4514126453a82f938c54346b67fa26989031a2bb9bc851a911317c9969d89d9e63a23481d04818cb6185957b262e09741d3244d0430ece34676c98f8aab0caaa46ff13b3e51e11b3b6b8c745cf922f2350c4c11a6926cd711734946c34489f45c99b454a0f29fa24ada5c2a922f9a08559fc7f96d6b8d15296d22e68d35228d15b899fe264d16b86f34536a391c7e720c3989af5727630e3ea72b24c46950857c5c98b0cd744d93551ae7f9863253114ef99d903558915d8d13e537370ffae94e689030d74c94e68cecd63e4d70a2a1558af3fc710c9266628d5d87ca9c50c5cd14dc8e424ec47d769dabcd70ab81b0c449929d9f2244c350d2c5d95647ca153a2f230ff22eaf22f31284d7ab91d30cd781865a4459d12648746493448a84f98fd062a9d)))
(br 77
(br 168
(k 9 14 0x8bb0448d4646a64618bb5289991ae421aa522e8d6085b6692147c8fb350d5a89122ec120a8a8a386a648699ab52aa8fa624ad1f86ae4daf914222ebb5c91a1055da648fa065791f5dae4da2825b133032848f8b98b8a52e606bb06d4c917133035cabe2a1179e8a3a8e1a9914e0db4123b23818bb8bae50a4750d22a8f8af32c8ec7e2e4760640e1ab94888913329ae430d1248d7303186f9065be54a508cb40c358e637c7d731766a0444886a1532515212430323e47e2e7921a4988d81a45721727340ca708d7f86d91a648f9431760915214bb08546a64f912616e2a21a46c7d76b95a8b51344999ea11225abe419d8689123819333e4de8b8f91f2932856ab966a7c135322aa8aa05722648f91eb95787f95e992aa51ae50a11740cd6b90e247abd220ca428914762a991ae35d2248d3345d2b10a4bcfe3a895a83f9864ad3735d3d2356a8913f4089fa4533378970d6912aa6d8bae59abd1323c8a0aaab935d0a22e1fe8511a6d90ae57623c46c7cd71fe819470d489050da4851b552361b642d729a09b4d46c7c47dae4adfe1e49ba35059dc35822ed591ae86a24f924a45e7a5763e11d1786ae56ad1)
(br 175
(k 9 14 0x4544959a47491b5d6b3f34466a4a3349191be499c348e86bc9499344575aeb591c0c574c1454cd1027ca75395084cabccb22a9ca8663171a26b9422d4a1a48c13448ba86721e4bb21a6b942c12d5322f4205429d7cc846881b532af8a85ec5c50c0c23f179cb446ba62a2be53a22430d13030bd28513171458bbe59a1f281a6450a1a98c5cd16093945492cfc4557b174340db25499395a502496470311766923495179c94724b238a931a2be4a291f43672d1488b4923a4c0c4c8cd44af444c3481912a4b448aa4aa2be56a1266921a9ea44a55148f9423061b130791a45da64c65551f2862eff1426089d244a17c81b4debb4ccc6428d1f2688f927c86a464ee42d16081fd42bd3e59acf27e8691b48e0648cbb8b836c0c81abe2a40ca6c5d0d23f452067c97a86c55222669f2468fbe5032068f91f7c9431722e45e7a86a3ed160835c0c245030d12247df20b632cda48d0460cce1a6f042cc6462247911a449b45ea44de0dc8fa629c9b49140c5d9a0ea3c88ed54db0322a92be45751f92a7ad10c1999259fa2a30515296070d5a88ba065f25c8193311aa7aa9b445cd142892cc44290355368852443e6aa6d46aec8e84ca54d18690d10642d54da45c7fa644ee1a8fb451ac107cd551a27f558ea7a27d0386ad642b9)
(k 8 15 0xde91304b916a5c98355172244c137a2e304892e56b23146a294511ab9669824544699b3f1558bd156a264b910d66844d176592731a2a445a983551324891f60c1492a722931f35e2b2336be442881ce54548885246990732161a81ccd82086c7d12b90852da8492a662665b13f49d368253646916690324ca11328510a4f448a360671126206755ca7a5b5aa7c505234c827f1d44a5c12691c751303b49232467ca449ea8292a664cd862d3250d791cf56a89048c7d17a082ea446d92ae59a2362e62ecd22e9d13a224a16686f45c9fc949995f0d48d0422f4d48844942489bc3fc5d9a2bc4891250c5d3b239caf4aa8d7918d71af2311b45488aa88f55673174e83e63755237051764b94146d1781da4ada066bc8d6a13e81c6c8dc14aa9036bc8d82d1)))
(br 70
(br 168
(k 8 15 0x32490b445293e5ebfc359428ab0c4c9a230e2ad71211926d52868a1429c92a2e53d34c98a9b429cd142832e2f313fc53cecdb215caec81836d361a2e57a17a36a6429c7fa46bb36ae44ae0647cd77cb262a12e36ae429cc3529733b117649f34508142848d76b936cc642af0ad4093e0d6ff5e8d7688b3c6cf940d2b1f25e9c521579031321326b5cc8491a7645e628fbe49d9210ef375c9ff0d0d67fb45769114a579563fcd72e53e1b4559dc6b9fe9f4c8529565dae498abc47d7686bfe2e21af914aff0d64852628b1f4fae428c7b8f89f206a38db5da2c11f2265fe2f49dbe55e2f586344bd6b85dc7caf23e95b2c86a3f371175d9fe9dc8572b514a23d5e1fd4245d3e14a50a249bae450b260616a890deb95e8af13e17b235588f57c5c9bad5f2cd)
(k 9 14 0xf91fec30f6d727aa0ae48686bc8e7a2e50d35e4b69044cd7b4c8e7a0c9aec5e62c1099abb179885ac8cb4a6698c5e7a22f6922e4de06b992b34558cd659763e46bc0e4a081324a59d93157be435c0e3632c35c944285d94af917681176c9578911228165cc62e325033463f451a245d5e4ccd145d8246cf945d9a48c488a53fd823e5034355e2f59b1b1173e4d1608f91571766c7e9a0d15cc6c2ae3e8db347faee6e1530b2618bd7fd9da2494cd0832c942af7c8af30e071b1f214ac335e071f176559961564196455a855e1425366898a04a56186b2ec4893136b2dff174ece42bdf28197a3e5032f4d650a1a282f910d7fce63e11f35cda40c0c2259a5caf45ac345d95e4ed4a47daef9928ab0b5319724f54a66a266bbe4143259d9af031ff17918c90bb7f8bb64c5e631522e2c8bb7c9921f264a9c64b44b59d8730b5ab94f550e71f236558929cd77311a232c935a8d12d4a75dced722851f4341f317aaa3f450a6c6d235391f92a662accb2ec950f656d7665a062f31578989bc48972812725ca949893140c65b453ac9618aa8c186881294c998a0c930a55a87ccc55e7b13115e488e6a1919263e54aab10a39b2c5c9f28f83e4ee3e4dea71922bccb7cc5e62bb898294e6af25c4e96a830b51da4c192a56897a609ac579ec5a87757b2c2e469688af1a2934aaedff21))
(k 8 14 0x32d0356b1c1c4895aaf4869f2434c740e3a43486a647ca9c7cad486b4676a50489335b3d88f117479431d1924c95b31638508a14cc744c9b43c93264ab6061324d262ad7c8a53044ce97311f2818ef3b8688ea642ad1e915eabc0ef1f8a8a509a992065063e895187ca06ad434bd488bd0a54de3ef95ab0c21440cd66d4c8912363da655e3442658e68ddc7c9a2c1528c7508d10af3db1d6a13248abc11d4f6467b4cad57ad71f22d55e31c81102891378f91798be48bb255a31c64c0c328f244c3408a96e76c38fa2ef95288fa2ec921a5ea455645c8ba041bc4555b1c8b8ab91899a3ecb44af542cd)))))
(br 100
(br 101
(k 9 14 0xda63132428da22d5a7f045cf50730822e7a6129ebe8d07d4c94a53825e2eaf29c5393d57d7d1abb14e3e50d5288d15a4847f1e61a0fe79469dc3f83096c7f4851a4352118a7956a2c97a567c862d152f8192f28b3549e2e3e60a5153124eb9a09b55f150c3af8afa095f14f136885785896d1e2be6a630ff5d95e8d0da52b162e24eff25e0fec32be6aa0c0e2a12e53d7c5791e418a7af98c61883458c3689fc57986539a20a73babebe8d90a7489a2e14b179e8972961a8a8688d7819f2a8c7c3e65f151ae2b44b9f6a3213f812e8112ed18bcf4b4c352112b369171514a3fe42294b91726ba2e2b5112f8ba1a2bd3b13d53c4c9fbfe435f4694b57c53846c848f5294b43c4c2067a117153e51aaf11a57845c54fe1c48fa2a894bb0c8689722c8d81b5e6a23c9727a9084bc5e7e243431728f35e2a8b03f92f079ac0c8392e4d53d52b464eb5)
(k 9 15 0x2be0f21334b52068695e550ee478909dc36a3d5e25c7ca3d6a8d18214a469b4c111a9d7c88d90847df286a347ca7421a6d52b0411f5c9b51b213b89921a8d1f29d304368fa50d3a274839b51b2157a9c11b454850e29dfe2341aca746ad572d10a647cee689071dc4e916af13a57a3c14a7729e86a2eaf36a9e2ac513a6684e9153e56a66c7cfe20c8108d8a99a772428b578bb1fe8aa5c4ba06b55c88fa8c25c3f92f458fa75a20993ba8c22d4245d0346abc2be2640cd18f847df28341e2a9d628770fa4a84dd738f9dd1abb15a46abc3b88911a775d8a5c347ca2e6d57c54508af2862e2843ea6aaf0ad4563e7f11f8ab15f268a743f87d2744d4c6a17c8a5cd52724ea14ab054ec311330c45a96af5384554eaf30c15ead8ac4c08ab35428b10645abd5a22cc108b57c554f433885799a8f19b073447f94246c48d075a9834b08ba1c555ea73fb1c2bd1628c1323e9726daeabcc62c44584c9b6baaf3f86d0ee81b0c468fe4bd8a419568b1034690d1f26d5395d2074f14b0d23653e5e53c5ccf4a7cbdf281a3516af10a0a7a4d4ea536b1e2a206af23e8196231c8ac0d5e7f20613c7740d5e8d1a21dd038ab153a29c3bb0c9ac341f55e285860fe2bcc73b53be423ec351853d213d9f55f0309328ca72be6a48d1515f1b3fb1d8227aaf13522a8b57c343ea7a4f43d917430ab3087d9ecd55ec714627a46a8d0ad12da68a422362a8684eabc4e8894bb0c83112a322e6b035a88d9264a4f6455170311a0fb3b498f649d16f92ac22e2a16b233fb1d9ad7))
(br 130
(br 98
(k 7 10 0x15ec70d791af4959761ed866bc342bdf22bc4fd7a1dc9b7cb5e469d08fa56a32746b97652586915e8619aea323e61972bb13b8f86da7a56af7c85ea929108b286567cabcff1222f47ca729d50b5d8f150146774cb5e1a14ed77c91d256af639a2c1)
(br 77
(k 9 17 0x990f25a836af441d5e8b4cc84ac9326696b0d098c84914c96af924a21421686974596a50e1a2d53b16b070a0a44de5ac7df2b922a5a8989823b89f428c15ecdc2657a2e53f1f2465ea3e25d23578de214bd4fd0e421831f50e1a4ec90c8c378852f53f431822d6a22be4bced4390c7df2a728a50e42485458f82f643430da2f5822d5f31f9381446d2b697306433724260c7dfed107f25e3e1425f0ee3457a7f17a688cd7cc7c304b58f8b55e9429f2e866a443061a688917c85cad4cd1213e522bb4fc7c4fa1a49d1525df2a11159e972939492e4a4a265e47c66a2a9cd3ed64dc9b92183d7c93a2b4f2a2998914fc7eb2bd3784fc7c5a9830d182d112e8a93960af5fec3049df325077909f2c34883cc34f966886a2aa2a143e4bd3789596d16cd3042f48b958a7a57157ca4495a6ea1a4a2f587215c85e8ac9b48521a7950d7721090ae5263fe1a5eb05a2cf045a74992858630c1329d9b45daea7d82162cd2d424d3e11daea64eec18684eb0c5198618c9f53b05f20da4990a47d46c124e2250ab5689151f29104fe2a917ca7446c266ba68c8e7a8e89f94f2346e72c106f1f492966721bc9fd0512245f2cd1239f89ea462a27f5d4c88fd44b4923a891f48e2b4924e0db691ff518e893d662b3f44ad448850ab29d1a2c134959304917c849cdec124eb54cc857ad723a8a93995825d72cd2d61a25da2454569454cd72cd23e28aa8cbe2ab57c86d33c3695af91425c93258a2c678b93452e2c499368afcecff28668c9cf2bb14220495bfd169d1150df07458b97cad642cb)
(br 147
(k 9 13 0x20e8d08d334b58395d16acd8fbe4496425aab46084eabc4caf44c9075ca36422351f11ab911aaf7ca9c50d6a90848d1b212f54e2d52115a91242bd838839f2b50935660f2117ac18fb447c8f91272b5c85cad5a20ad90b44b95e8af2ecb50c12d6563e5762bcf94849091ebd45ae45a97ad183b3c304ee1dc5095f0756899304a127d4e0bba1c84b941c2e6421131d4e44ac8582a75e848982770fe4f8cd3bab456943070894b91f284ba5acbb37a9df247c6792f2123e14e35c857ac168b0c6096a61883a3ab94589d558669825656b1d29f390b5459573f0b9a18659d957215e82853ac30519f48d8a8af908ab66ae45198653b042d89f359862bc4f94e57cecf627b15485160e29155af5f24845e8bd53846ced46c117a51ad5a2d720e2bc5160eb52388aa84ad13256ad49d2d8af2b457a642051ab94b8b4a729d1421fd564e4892e52ecd1415452b44ad4349325cc857a0975cad5a2cb)
(k 9 14 0x20c8b95abc9099a6889d23e90b054ec30a734582578d15a86696b250f645c5445c857ad719a3363e1ae66af62a35c264ad45abe42cb0af10750b358e13f1f618c3688998c13e63683abcff08fc55324888fa6486a2582c35389191b4c99aaf10d1b54e47da2c11321826f4495e11b1ed12c1538c133542bd142134a1142bd4c829d16bd44ad5ae264ad28422a8b31d4222b2143490a2af94cabc20ec7112bd50b3445516639a231c6baf50d4c91f3451219b1f7cad596334af22a23ef9669a211f7c97a9d2424ee1a5eb054ec30d1418bd2d45eabcc32d8d10346b3214563e494a72d646bd3d916d717a4355e484f91f3155a88aaf4f966b2e867f1fe48427cad3587ca42af3bc7c2bb4390c1d7224cb54848fd1447bfda247c5a95f90cec50d022872191abc4297a48468d463eff538d111e4188b14390aee0e10621d2145cad5eb96786094f0d14ebd34446d2117b1553860c34a8a92bd15160b463eff6183e4d128b215aae4378778683bad66f7c90d23ea8be502af12f4ae2a2adf2cd0bb2d61a25f155e9a2ff658c111fa8ad445445b357260be47c8b541e4a293150937c8b544d463e5249919a898d8932ae46bd11f0b72346ca3608a725ca35ab45ae8d))))
(br 90
(br 77
(k 9 13 0x1169907f98c6f5ea9c869f227d260930de49d450f411321b51a484a8c34f29f8f8a52869b8a09b63e870da8f0f241ca59b87991a7e06b92b25c8accdc3fe6eb9438871bc21e7f3744837ae48fbfd2e44d1f2270d7c94344ca8c7e46d10434b6b94f84fae60622a7c92e8b1f240ccd9ba7d425eb0c1e4992e4da1e493a64b98a8bd8395924d357c8335f31328a23e7e515f3172265c99a335f30d1358193f23d7a1bc8345c568e22cf917a819f27f61850be445845d1e4b1bd7a890dab923e1bd72d14bb2c8688e826c8e7a4f48d9aa1ac13353e242a551d291833522a4b9121ed3f41112608aac748d4f43cb353f238183fa849183f8d7238aa449f842c753d27f1591b0426a9ea3ac19b88ea432704f3593f3fd74358ff0391a6440e36545239a86f47e1a30491d44a48979fa07698e89f92c45a066f2069fc8e2a895e844a5d2727a23e8986a1443512bd28e948972268291c0da2d7)
(br 147
(k 9 14 0x11f1f22932381a3c41c47be5263e63e0812f90e4fc1c41e8291a3e06b909f898812e4872525ca7e0e26e91c0d1f17a2052324d730747b448b93e7c85ca35a25ea9c334af264a5a05f252c99126a14f9370b635c8483c0c8385b1ae969bbe424df281aec8187c9f47ca425583a2d7217aa31453e8d69309f5d8ad05b9a9f527070bb14a9383a3da2cf04fa844093f1f358a1056a7e3e6b5cb0c284c1143292649da47214f85b1ac113698da5c2847d194898d94111232c8cd6a324632a0e44827e7aa1226367b13f11d38b3c176d707a0a2e0620e9f29cc3122ab11641c839ed1e991160c6976193f5a445a7f1555a257a40cbd12e67867cee6e18d0391a8da2d71fe5ce2a264892e5354b84796c9740857c1c8eb3c438fe47aacb48892e4da224b940a5e062441c5229908f2d8489fd563344fc967f4ba257a11e83a74a7172976893f1499a8ba50dff1507910eb9226d2a511e4f51d5288f19a892e52e8108f24e3a0fe918a89120ed74c9350d7389351573f3fc74279fe244d74793f4d4ff3fc5512bd12e33e2683b4696cb)
(br 154
(k 9 13 0x15e143132bd0207f50c4c28696af4fb3c2267fa2d42050b3d074b57b1c41e061f250c4e96c3035c4d263fc4183ea15465741fc5b3e8d74b49c4d9e06b438a2b3d073ec4d76d114248d5e45455c4cff448af7c8639a2449c4bd5da9c8a99e3f8e2b1881a250e17745107224fa1bcab48c56261768933c63c55fe41c51c974cc5481b3c6791346be55e1f267c0c459f222d32508559fd13152aa976184890f1d30cff14e112ff4391e3fc4c8e915319513890710e8987f6195f15a4a533d0ff8b8f98981652299224f98aa342f4f98a847a644caf63a1fcf934626cfa5b2c27d8248e2a40c68d2c3043da853e1ecab639a32394897226cf0a2c0e3e89a3b0708b4297a13d90d6e0623a7b50cdc33d3d8ea2649438c760f4b0d60e2c73d957234c83454655c7c8f8bd91a142f4d18fa46970cb63838c757b4b23a28e3e91c0c5e8c722cfe4690331c4b91655af6822f4c791c5512d7)
(k 9 14 0x2bd3ecf1168192357b1c44d9e5db442bcff458f648ca55da9c27cb631cbd61891c5468c94f645516d721a21b2f8a9172b30d05ed665f1527a86ca696cb22a7f8872059a11e7b8188aa2c7b57849c4da21293dabd4e1aca59ec89b459e6183353d4f96cc3246486065e94e40cbd5092568915449ec90a2a8b6b840cf24c9f240cf944c54669fe898869f32f8ad2d9630c57b1cd115e50b5c3fe1a639a2cb05e9fea763986474d112e8a8a725e3abd13b8e88525e368fc35ae25f151031d12f12e55cfe3a8faf4d165a246395e618bd4348690d8ed2d96474284cb8eb1c246898eaf4a58cb3891b47d130d6ba6447e2a6894e25f1548596f9a89fc1fe57a059e41c9f2058609f8f9ac9d92113e40d463e81a3c81b0c3e50d25689a0f214988b10d95a0d5e4ac90a870781b3d7221cff11f3589d9413fe3f5147ae44489340c4850683ced727f9412873d1274589b3da2344458f941da24352136ae4bd5387fc5d1f0d13e68a2f4d1a8c942e6d2a8c3447df25e8f94f47ca0689a1c54948379023454a7fcf62e14f3350e618f957c5e4a3fc5794b0319abd14f14b4397a56f98a8ff86d2d962bc8dabf3d2244c92343448e931544af4282b99287b91a530323646ca8ad34186a4a94b45ae8d))))
(br 145
(k 9 17 0x1071174855e66d0c8ba42b91727fb44294b93fcbd49cd62bc8ba4457c8686a711617a9899a8f2bcff47e2e2428b06f8fc5d722428fa0460af54e56d4347da29b14e2e4c162aac2bd224c91f44e2a1dc4889960a6c30536af23d8a057d06265063f1523e47c0c8fc5c4f883a869b57850d5e47d753215f138bc857226c27d8290ae411e24537398fbfc9092a26c6b60c4da24bca32448b9137c9a29d17a47d27157137cc541ff3b34891344a6ae50a3fc7d5e91350d2f2555f2153a340bb5ea353211abb9099a40c22b2b16966d757a90a6c6088b6684fd36cd5e892c1e0625683abca1a7a306ba9990a357226c4dc5440e2a44d32a33058a09189936bd0475164dcae2a11a8b90abc4db04459078189b5eb354244c25626bb226113489135ca3577211134f9464b851c4d064849dc4d36c168b3c66a2644d4e2bc5e8c157c4d8a41c2d88ac4cff33517430af459562ac9d2271556cd40a79595b15899fe14995c563ac550b1c4d8cd3456216c819ad720891266b9a9329f09f26e670313d9994e29d36f90a33e93ad16086b0c63fcec4c94e689ec4896218d4e3052168a6d7a19a9f0cd4fb1c2f59a6098e9318aa318e6290331d471b15e29d822758a334a75e9ec628af668f927a4ca7d822066f27a1fd32c11399f96d4ce92cd5ea6d423444da06137157c8f966abc13e57c0d9ab9122244b912548a6e2a13691224688914dce53a27c5cabc4fe72449f29b66af4136af8189b5e9074f49a9f29b4f8f92f451937354c87ca6c13daeae4b648a7c8f93b40d9e4fa8da2c14684c851c548aa75f2c53344857226d22244a112250ce490922f9266894e8a493d7c93f5ca342467e7ca6d9abd22a274215431562b1d56d7)
(k 9 16 0x2e43d897242f94daf45c87b27e9b5eb344d4a74a88e9ed7a0f71d0f73d4f88da428eaf536c1010a4f97a9bab89b90946996084a923270a896c8b4d8ff0d125488fe46d0d47516bd66b3c3161a24e772b467a6e420aa4d98af91075392f214e890a1a8d13e2f63b270b64889740e4211d6ba26631dd473512e3b9358193e9b6090366b0c66820d9a335870d0cd56c4e860429f31345c842266b53986c19a84ae73131471d62b1c4689f47d0d40d723049143446c84bd538b90b94fb058a304cd0c1334de3353ea12420de4b8fe6d335f22eca6a1ac1334ee3044b9832112266be448983354fc7c6099a27c7f314d6304cd4dc0c4e99a1127f60af5860a190b0d132a26682f4a189cd54e7f23a142c189b158e274a12e44eb144492290af4c70bd468bd4db35ae2ec0faf962b1c9b0f965abc3e58a5e98ed712eb90cb35d1a4d863b5c7c936b91f263b2e8a9107caee3e5e91f31cbd6b8af11f9c9b4c7122bd65865a648fbe58a9d11f2bc9d6282e4918f97aa723e0db1f5cb15761730d18af913a26d22bd6b826cd71fd1248af44d6064bcc54d5f2af658d7113659fc50932c563c545e98e7c82069b589b4c72f44dbe59617b471f29317a1bcda9b5cb3682ab)))))))
(br 129
(br 95
(br 102
(br 105
(k 7 11 0x21aad284b5024d593c97244d04ef1f24648c2863a91a056a09b23c35c75032b61c1c10f07ac8bd24c9f918a11f28161820487449f3591264fc8d6b370c1224de1727ccf5374089f0d6508b98fa6e4717)
(k 9 15 0xde4de4a8ba842b5022ac6b0b39bc345999681509e4568c32468fd053a2ac8fab522f91023e54a29465a849d3791721b3761a2425f1730e2a4845989d359768192b2453caf5d85d8af49ae4c99282f62e8927a4f49bd160e57be422502368a2c9566c9309171e492a82891964bd235d91f1af23a0be41671b0d659aee8ac93783fad68915e519421fd66c961917495150a1928cb2ee2e48cbb8aa2432c57aecab8b96b242a5618895ad245d8d7499212bd6ab907f32c1bd5ebb2ae2e167155abe4498a52843faccd62ccaf5db26be8d1668f9865543061b6d25e4a6da1f25c99351a0c7d0e224f92e4c90c9929866701b6b2892e64a224f9619252cd93519b9154a5230bb1027f1acf21ac8144972142810feb364c941e54a1e4af91ad42246b3c95513d3a26e89339332aa9d64b0e0e1427908d59b249b844c8c448b346c7d37a08a89e49d304af999bc4889fc8c91c6d12b56b8c127aa89e44f522f9166123693c91541d72448aacbd377ca041ac7f3ca52449450d63fcf5f2a52925c94f9e8893e4b9a885092240d25255045089d48ca42beb61127cb5e9e5a6bf3db6c8c3f8a2a42815c859c952146841e4a5154f8aa04518fe44acea21463facc4fe4a81b6b262e9b06499e5e28d8629f2f13a508c31f2b532d550e11215eb364c94b56389e8c199969324cf92d3dae0a535aac30d4f35a8c3e4899eacc99859a24de13a893e5022252914f9ebe54b550a2d56521674592b262e0b58d8f9204a58bcf44fd6a61a6618359aeca4186a32d4a1ac99214359325664a4256b279145546b22a30db4a24c952c966f0b))
(br 90
(br 107
(k 8 14 0x1394e9fc971721fd4215ccf0894e95e7f9d89d87f4c88aced129d26e9188d18e76c135cd41fe2e9b891db4bd1232acf43c9831d2da8e9239e9d43453a294688db1d3cc94d6182cf12e5195e7f11d3c87f4e852a0c8725d825b0f248d070e3151022e9fd3a0b69f166971124dd1aa3609ae76106359398fdb4a088319e529ae9f3d2b2bd8dc64294fe4dd2e17a5a502971223c93a578aa8d12064a9d2beee45d371e4afb4a94cf09b93d4a14bb6a94dac1418509fd1f4dd670b20e4e54128b375991d6089723f1526eb32373f27a8eb06b22bc9108735b044ea848a942899a93723a1a2609ac799ec644c8f3250fea15285ea3ab1294ad899112bd3f92ca314a1ad220b291226da8d22e9b87f9f8894d519a78971fcafafcf6469b)
(k 9 14 0x5551924285a333707ca570b9793d1f29d4366e9701f240986da9d8c82db354ec662b07097858934d48ac660e216b32c412ca52051e8f89d599c42cc913794a2750263849a3465c644086f49b4c9b8396432c93126b34cab68aaf2166981b4814bc2e5e13657242ae9e41ad2f1b27a42d3586b04408811b50ed39b89b27a8ac660e4649f9830d2721a737929379e8bb136699ae6a0a540cf53585c5c4953d85879304af9a8ad4f63221a8110d9a9b5a687a7885a333d22e4d423a06322568727e67a0616ad12641d362b90e1b48b9ad1f4b88bd7d3542e7e0a536a1c35a5e3657a3410e9b264da12647ab502d3a2ae4204b3859159a89b22b35167aac2d2e2e50b13aaacd49a89d40c6426e7226e828c88da3444a768a978f844a6c4d5f2871f2a317a5994a4d51946df27f28a9a88f1029aa74bd7cb4c9aa324d4ac94aa2c645ec2d3a564a58da5e6e4548c8f9859a7450699ac5f2862a59cd4be86b53e7a4a51909b9cbe53aa58b840c648cc5435a6a11a23c6b568974e95e818c879275360d68f26c1ad1e8169d160ec32b29a9a64d65e4d49fc2c67983198f90b246af860a24304c6b99acbc5ca32859363048e57c7d2e22a60a258e1e48913a5789121caf3fa64b915f498799a96d24335aa9411735d486469b0793067615f3ba58499e4409a29d2bd1fa2c643591e5c95e4d849a474109ba9973358f87947c4d8811e52643a84afa968f958992e4bd10e5ca067ed3838285a68ca1c34d194389957879265366f16699a7e4f5338c9a68106b494a103fa86d3558582846ba5aaf3d05f286d3338ca948c860accbaa867a465462ec6b5ccd62f1d))
(br 96
(k 9 13 0x9b2aa8ca1cc71358fa4231e3a4de32f50af20e1635846a8536d720e41d4a4650b5c91f465ea4650b14626b1913751a353e6b6b984143379e95142c9bcd61a243152aa9d1735d15d9b91983cf4294c9978b917652926919bc367606b9191faea3462a7490a36859330aa9a9f34f8ccf44d88d93723a791b035a46a323486770d6b8d326a26e359269b276d3909b4316aa8ca75ea126a142c5292228daec511f4fa9ed309b34caeb14f23149b18e4db4d4323095225761b4d64853310a36d5d3655d331af5d6284fa9f5731da75506bab951a78544da4ac7e67198ea642ba6d9a90b9e820d8b1b09ea6a9141c2c34846b149d5282bc8c6f48a6dae29b19064d74da4ecd4166bb4d8a1106d72ce173d7a93d4cc85929629a60da4acce326f1768598a27aa8cce32a50695d9122ec894c8bb5c8a18ccd63b172428ca7a2aa8725d37868859646b1368589ba6c4392e8d9dc35722748d2728c91949a8c136599c86d4dd3b8ca942648d5190b3154a234a3295370d23648c930d6a54d824d233785823546552e416d064d93335a96333d6b8d709ba6cdc4dd8b2310bae90b26e9b1f22e1af371364190f1785cf44ec85ea5246b891628246a2c5919e45b666908a524eae5744ca758b5513b4aea210e6bd3c48d335199c663ad1)
(br 105
(k 8 12 0x3d447dea41e3a9120e48c63a855e20e6388741cc729a75ea2466d0f99ba0f215c8499725791d5152f1f15a4a97a514da48450a4d237acdc47c5d1be8b0748c94081bba5e3e1272b47e0e2148f93b909b43e490c8e6e83836d163e915c8488af4bc7c36a421231f658579372191c1e3a41c8d8ad2346d8fa445e91f4ece424df21ac36aec9b9182595e4dc8e0e4d63f217aa644e86f2058a0b21dd333527e818f80da991ae6a42c4daec4d9ac1ac8326cdb1f40d157206b43a643151fa2a4483c84408990dab99ac563b17172475424695a2644bae4da0794d86d2b27995c1c52e6b178a821df2242a14bcdc8a9377ca6b171214d890d654595c1d3a1369745c50a6a285f22852f3709b8fa6e4844d8d74595c1d22c3)
(br 87
(k 9 15 0xc524a62aec369669a82764a61d561687081658649371521665aaa64c864a32c2cd1abb2570b4c84ec2d8697122908c9a28535eb392825994b458c8c3628650813e4b31325c9b6a34102646195a968a909338ac650e0c6bb13628ac94690b242bb514c32528a4991d0e3455d99699102143216493ac34bc7c6584eb2e6a22b25628a2c9616c713619226d32578d8598df4109daa9330b11a0da8d378f91b5329b8f8a5093859369113648cda0de835290b24a9b7ca74518831be361b43c922369bd3715a7b5c1e49918ec9928998e933506322a29ad049da671924a54535a0a468a19733093564c962c945c8c7649459ad04566660db254ce77198a8a5cbd2325e25e99918f526525a5cd499c66430709b6b8b32968a2164db5c468a30a6c341d8a17735a0d152229e8ea649ebe426d416bb2442c244de9b6bce43c91a236aa8c899d9d4f47d92205353268241c9ad0523454e8ad234a5a741b5ea32e3a6513d4d5ea8eaf4468fe35e1627a2866af591a4642122f9264a2b243268a2ac64a9ebbafa34ada9e0b1b686d48b5e4628a9d64a6c508cb4c89b648ab3f8990b2c914f36ae5773527226e462974564b162b17)
(k 9 14 0x10715597a6e184914560f25115569378689341c9721d3a991074c90b4ea2a4d68245d07546324944aa648cc5d4a10745d233c98a990998bc841518ca262e25c8fd5c44c5da29d4d84ca5c909a30711f41c44c5c999a84cc1c9ac5d374148c744d852d151a9e89ad061a4348d06d4d91b4548886a3b571191a29da3468a6eae6d236911079288cc1d1d8b89b235a279908839e46d10d4650a20e9b2351936a641934f4686b1e4479b537178aae447d3d4c91b48ca0a9a46c7da24945466b170934d6831f46c3166e123534f2a09b48d8fce5224748d22e469a246d326d20e8b91d3291726a10ead8ca64d1ab9e49aa362949fa8a464248448e7241d177ca444b89f9ba0e25c8f8b90b4650e9920e25d079b84dc7d17a08c526e46d14ebd49a89ac562e2a27f0794eb145464a68c1c3162a21662aa3552a3194ec5d4a274a7a2e2860f5142ca8a2a83a46c54884de168e8ad3162e4de369115a5e87ca84569e66a45cbd8cc847ca6e839373e5073089bbe507378912851910e9ba32a0be62e1f29cc2c9cb15a29d7a9194943c8a34ec5c4d462a762e17b219b848cd41e54b1911548b1429592449a2388fe3e58a9da59ac4dd6653e322648aa0d8b1b1514a5222453a59c2daec7))))))
(br 107
(br 90
(br 140
(k 9 15 0xc151cd54524a3066a304c9276a520e60cd69e49460cd59e0c19a89d3067715ac8af48c8d95ecf23657c5433e6ac108db3da26493560a349198232481565358aa75460af67ce4c122a9d58db433e6a204a10c13584167a66b21f5592b31558af493a6628e6a0c23c95ea516307079458b157b3e8a49c296960daa5a7ccc1295553ec1102afa5ceed31d0295164c89b25da222c9726d826b0a545835b45367911634460a2d374f37852b0c6893a9728c2257a68a6c3787950969688a10b2d11425c5594e9e6beb33f8a513635c8c4dc1c639a27908952a0e1fe2a8b1362f60e1127f26e2a9d478a548c8aa0e8b1629d13759a2a52a471b08b26cae22c9b99852ab33314a9a97b4f26a5edacd6c14f94711a454a390307294b33f93a79246a39475993aa324648cae242296167b2469b2c90b14b213284b906a548cc6b15792327612f3ba3927baa2ca389f28e9f1b09945946284a7a0d3e49d2ec10f21e56690abd9f3d)
(br 77
(k 8 13 0x1e4cd0bd589279e85ea259b4711251cd48a89fc551b47c6f4488fa252e47d3f11d47d12d10b6176be49cde7959d643447926566608306435f27b0ba383fc6c44a5d3f27a4c91f19a6f448896887f27caf84f859bcf2b3216c1ac92522e0ff3b9386f524d185cf50d04f9e5624f50d44b354a27e99224911332112945e7a51a42c19acdc1bda22249913ec1139af91ed135847b454628413a8f689644f9274f6be790d63fa664213f5e9fc2a93a4fc9d1e5a28f28e18c995eabc2643cb067a9f5882bcdab124e3694248ca458ad2ac84fac48e9ac7f939e42a86d3ca368966c8c8fa2a5a61a27422479acc35464950d5886f1fcaf12368a749ba770d9084a493d04b66f1273c9fc48cea50d4737abc578de52a2a44a2d9ac9)
(k 9 16 0x15e4f91622e671529e839a32506b928cb22cb313a6b8b8b332c4f8c14b9ae473d045ae53e57b3433d660b9204a523ac1a5a7c4684951da59e4feb32d84e8b13355f4104bc85a33723a4de433b0af1424092519b29529fe2e07968a3c948f2a1224679c63b4b3d89e83ca52649fc8966c5c409419e94b5066715034696793f99f1d13a4f49eacd1541cfe67c851633d1522e90cf428497324fe6523e8a8cd8ea2597431325c89d8a98227f414dc9bcf4839120c14f9ac89468c913a9fa24fe27f1d67d2d0e48c4595e6099e5ea3a65142488479427f09a6b4c8cf5ccf48ec1e421826b182305733d0fe6508a9fd3a609174743fc55168951cd40d7073251624635cf4cd13f408cf4f6471d01ad829f0d1599fe6e4f647219d8652242f8fe67b444f92e448891ad46b113e33d162e4c95196622ca344b345a5662bc972cd9e13e6b2767f9b85cabc9f09f35a8c678893face473d8d8cf19a8b0a13facc5899aaf324970fe57844c743f8551e49d2d8d64fcaf31cf51e15e4ec852f2365c9c5995e4b868a7b210449a2b33f8a54786557c5c3c90e304cf45892a6a9c9942959a8b19e32a0d5f4fa588f18223cf2224c143b0c66866a24d137866a24d13face6f0b)))
(br 100
(k 8 11 0x86c2e4212b213facc1f642b10531f490b45629d28a5887728a8326d4613a7f08b62ccc31d3a36ac431535a7841a76320db4f28f0d45a8e2a0b932d745884f2c6ba7d28e4dc34418f61dc7f6587d1dd369d90abc618936388693a9b13ac3908871599aa544363f215996221a8a91509b4ec5e6b3f1324dd871f5188d1272108b46a8cb157b043e9330ce278529dcfeb14d93f30426d2760a2d4613ca30ae2fa2c8585b2826728d371f0794da6ea0845c96be6f24248d158b93f48d2747e8252d374fc830a53b9ea4fd375f41e4a7f5992546ca087f246afa364a7b2522ce4b0b1294952748526294a7a84fe8b11548525af88b418a2c9ca3ca43fd0460cccde45c7d91a6d5ecd)
(k 9 14 0x62c6d0b051d363628e3e42e522548fa8e6a0df1b29f179e91f1265ea7e42c11ea45d5f49ca7c2e7a2f4b913e4dacc58a964acd24e242b93d833e4f216588aa42b14d8b10f665d7d8e1ac630b635ccc35b4447da29b6082c5964d9f46296251c548b9338e858b2cfb211969d0793f98a2cca38d89381fd5f279e9e493ac596c711b1ecc53c8970f7273152a2bccf5189f0939e9e4a34db044089e90279225662257a1f451c6c7b1334787d3fb2e4e0f27f27cc106737917494feb328299867b4af44f83f9e502af4db35420813db14cb09d659733d25462a8c0d69f1664cd2aafa5867b444d89f35a441ad3e57cce7a45c24f293e52a599f44f86b5993a9916d4ec5b67b4546c11157c837a6ca32529f608a31519e9fc2d9463fd05255984cc7d8ad2493ca409b8b8fa819e87d26e2af9578932cc9f2bd72cd46c8c588bd2c52e46c32d1b58a1542142294feb3091a3c9f0fb4d90ac4f21a2b313268ac43f97a24a7f58a0c216933f83caccde42ccb47a853a474639969d0b98a93b3d29a2e4468cf3ea862a2853aa312e0fb4d0a54192e9d9c84b9b44189b3c9f62ab12668b849ae4fa0cb92ac4da20c4cb2d3a10a4eac44c89958a5d7b215784d98e599bccf0b6638295069d99a7c369866893b4ce3a28449a943e89352be4d19e9e433c9f2d8b327cda26c52a7e6663a1c528af13eb913e3452667a967a2bc9f344992b2a15e8acd54d109f41a953b210cf3e91d4c92eb109b2ce3e5788b678a3abc588ea1746d0d645cd53f4f05894a6d3e9331f11668b3d061a31f1a2cf4b8619a2550937c9a29a8f98a9f49a8da7c91f33da2a546a8d8319)))
(br 99
(br 101
(k 8 13 0x9d8caac8ba6a8589d8c90746562b513d2c62ed316a21caf10f5114a57ad63227d4f2bda62a319314629a6910d331562af8382ec7fa8a44629429d2bc48c9d2bcfeb597c744ea3269bd44882e8e3074e89d2bd6a166af0974e88f2bd6a51cad27642a58c8b527a7912e5aa7423d6a486a20ab3e9425acf4f22853a911620639e9e54211e12250cf4fe792c56aaf9189f2bda72708f1fe4e1fd271420fa7f93c8d5623c48e4e7911e42c91c9c91a0e7f50abd6acd)
(k 9 18 0x30c464c3609bcaf33ca7a5e578d367ab4132a5558d357b147a99a2b4d13165e232908f93e83faada23344fa5c27e42f914f8ca2ec15084ebe48ba32c162bd66e83052c74f58ba4e19f1d2bc3d976a5b348e94ad15a9a624eb5055618cf93c6422a90ab5861215696acf93b4e5642ca513a3e56a2b67b1ad21699a2c313a1f32145cc34ad0b508ad69bd493942cd9ba3c61992187216988319a24cf35d127379acc30d6564c9669fc9087f35986d3558ab0ff2301e4f635ad5761e43fa7557271921334964f213ca944843f9e4a787f37a755664bd44f93a23d6a1e40df2735a7556648b51e41ad3e47a7632c310664823cf2b5324f6af06f205275a855c9e461fcaf64b342acfe678379e5293588f0ab3791e6b33e4e29725485ea1ac3d890cdc44cacd68f618cf0f27b57b4d5a06b93aac1fe3ab503f9271d5a87f1ad56a505053a7f55bd46491955b0da2474f51ea57aac7a8952c55ed362c1c8c9274bd6a2ac52e2e97ad45088ba4a79908990fed14e80e45d9e9e49ec6c1c51e224fe9d5ac9d4a12393a8415b0b27a51d5b194c8a5c5d2f8e84e9ec8703d9e6575f48e4eb516a3e95a2467d16aad93b255e037a764e929218bc649ab25ea24e6f18249d3a306161129d1830b978feab0cf3c8952bd8226f3d0ff272bd3b1924e2b4fe8a897a249925582c909d9099e4dcfe51caccbc2af3d4aeb3378592106b9bcf4af33e325050715e6791f2b11e3fcde4eb56183e9fc4dc49c8e4e85937157413fa8413785a4ea544849c9d0b2965790b3c9fd42b525e57861cbcaf85861ca5630a12964b512bcfe514978fe24d5f2593b259ab3))
(br 103
(br 105
(k 8 12 0x4551d22a9096b470ad90866a42ad5ac9c53d726684b902b9438569215ca5c8aa425aabe8e15ec512157921488af66ab43c8874892e578cd45461c868eb93b849e4248ae44892e0c33c923213364ead28e2649099aad93ad51f2b03bb0d822e4a114d3d6722ecada2d9d220bd1b52eb90c5a29225aabd6223caf11e244eec30915e95af50aad753249d6a2574725d86b99089491e253413bab412657d04fa24d6ab966c7c588872c43352a488913e93220c871ed6aaf5c8910f260922b910eb519a5a8f6af2561ac5acad16c3509254f492d2c61c545c847aecaf4c89586b489768f61c8490895a4693cf49aa8b2140ad42855e2d2c347b355b07)
(k 9 13 0x12193b2c5c9ea166172993460f2193a3447cb332e2a49d0708d49d6649d9649c45a860e9990abc5792e314ee3463e1272bd16a183b045044f517079388f850a2e0eb90a8c960e5064eb346b3461a0e27a569e64e12eb98a85699652d07599e465879839fc2b446ae50e314cb589b42834759a8c24e6f599964554241e4a32cad15a46a8587215790749cf5045a84835c8b936862a0d474f11f143075cb0c1b5064b88351b45831908f8b323e2acd4742b31f6197232e3b35065cbe2a0d72f8e8a7c54659671d9a897ace174b26a2be8a3051b28a59d6665abeda9e9150ad57d14344afa2c763f194391d2bcb3ae46894a61845cbd3f5ca3c465a2216832326b5cc7c85a324851f23f195791f4bd8608b9acbd3f8eb2d2e19a9f24297146d119a8cab47c84c9b4aa16c40c65233c845c65235c8a3146551467922da28f1468d88715ea38e8890b6564f923c6c1271b2d8bb37c7d9a4f468c7452a2d1b0932388e95a9923aa137abe32116af91acc21cf25782c55f598e93d14a8b081239214babe3212eaf91b2e4e30c9ea42b9172cd059abccd2e62a294718ed0c166798e9861e48748572575454845c87ca1c8e9e566475974b57cd4458f21bd5e0b35d99679304335665ca2c09e66a2d661fd96af91c9ca294f49e7a3463a30c3ca42a5242b945845ae58221d212e40711e4aa30d151da5acc9ea96cb57c660eb5))
(br 87
(br 131
(k 8 13 0xb393ad456966c916a9093b1931422a1b49da291790a5c48572ab8c84dccc91166c11515c88d4d967210b946b36460c536c5521136cd64aec4e9924cc50a76321932727b195a923324998db1913a8cd14648accce33152324f64eb53c81fc9d4766a1325a9064f23324515274ec664248c8aa431932448e4eb55882e6a20ff3d2d49ecce4f2366b2c488da32d0e31421d96990da40ac45664a8b8952c6822e5174969691a28c50c532cf2589fc5c90e12725589b62a24b454744ecf465a1c8e902b15a8a118626c815a9235d992ad0aed1d1f2ecda929458b94724d6ab924695a4e8f84ca74b113af5a3b2e422c4495212d536c924a2549b8b9452056ab923e30e8e5a8813fa859ad3)
(k 9 15 0xc9192c512161c64a687b1b6b24859291b4c65956242a2a82cb6488f2cc59b0ccb8ca1c2bec94668a504a0ad59a2ac4396651456c84eec91395a895a294527643196181726da2ac521129368b58ab35a7471414889b32e6615a65b268a08d65d0465c650e3045cd152a5546597256d1465a4a61b4c14585acccb61c664206d3bae5629718a315a64645db244899ad38f8f90b57cc65230f95a52348923909233e56ad34789099ac913a3689518ab14886d66a423e56ad34d84a9469d305210aea3643230369233ed74ad9094130c504de23c959ac923e6493d48632b55984e96266cfc2063e4b966b505aa067a58a4319097a28872c56a90b242c4cd3692ed316a589332d59a23458a84c927a0795d8ff3d51eba992aa0aa7b1628bb3ccc4f4aeb590c8d97271561629748ca7b24589159087f2ed9a2ec91a2a36ac45cb369ed34d8ab07ac86323364619a9b64aec28ab95884d976ad908b911548d729b66b4e3e09da2ce4c10f55ec840f546d9e4266c8cc9232b55984e95c468916294f464929dd3a3155b4513af509d2b56a2751564cbc919ea2752234e8a2756b3d0a2b24d38a8d34886f324389a6815a850c6450b4c1b68ac94ea1c56d2e49e4647ca6a2b436983689b3ed159222ad32b6939eb1912250ace265eb2322a93b253b2122a534da27ab534d020fa6d6485091d5ac64c95284e8a19096b273d646b10ab26c812c56a2d4f517250a6c4845c8aeb59ec9e46137232e4a127e919f28169b359717))
(k 9 17 0x166b515b2756660cd45aa9424266d44d62d48a96a66a468d4798a484c148c91ad53649c4da4f192322e536b559aec3d52f24f2146843a747ac863229e11af54d8224b94685b508913ccf64f2366b2c3363e1fcb131458b353617691242439231d1127c8de4094f91b3596d311f1fc9b23f198e92f0fe3253b2193899c9c9b13393a845ca359a284a3acd2f09b8cc7c2e45666aa19089d11f4ceb25b486329f182125486a293a7d4264b34afa6a22e4e2ae5e49e6e0d68b28b218c86f116811190818c91d5166a79569ac56a753e1372f192464c94ec852eb5618b92752124266c8c0f2f530da22357230cb98a8176d69ad05234899aab162204d148848d22ad3444c87949a469b8e86d2058648d9a19a7b242669b4468934d9e572b513a60a42172c11727ac84544facd918a1a34c55589b294cd0794682351e4d966799e88b9092366ae56a9f1217a9359389d4568216290c9c43a42b95a8f516260aa33b03c9f596344d6479212e5672708b1f642608b15aa6e46454c323e659662764b273d592294909212d5028f08d16b1d2cc909f5729f0c1ac9155156249e431f8ca5d7632c64ab46585dc85ea7f23a13abb305ea12a7d305155ccfc5c9825889292545e8ab9172f51355cb0e431f19a3e4990c350b357a5d98a133212962ee420f22e9024aaec5dc864e9112a132bb90bd44f52226e939e4992331f90b0c3d9021e5291028961b355a102a589990c74359022648190b0c368f244902cd5a85dc751f1022d8da43c54619261753750d235d8c38fc84559235db3440a964384f0db1f17727476422ac8ad1c8ea7b232059ab55ca3da707))))))
(br 138
(br 99
(br 105
(k 8 14 0x132bf17e7da845f9622c4b54cb2c2f55a2c4459ad4228cbd132ad16b0fa34cfd623044fcae49cd6999a5464750d274b543a85f627c931f6a112646c7dccd42875f8b52b4828fb4397e9906924cd6438a5a1d7ea128693a462744c9428724e4e4fa9fb5850a829f142176825aa4e7eb165bfc3255a5e92b1fe6790713b27479ac93a3a8714e28eff7da8d42c3095a3d9223c95c1532146a120eb16284e926c920a9923c4c8a126440906c951826496319274f58c6d4e0594eac421e364751995a849890747847a627bad88ea85312633f8d8a123e56995f8465fe7ca1c1a42593f7f9653ab1098cf62e4cd352426f8389a89da3a1d051054653b219393116343282829f43f90ea17fa6596af)
(br 98
(k 9 14 0x9d4997a2c445a055f13162d709d4cbfc6b89c9f42be268b589822ba95abc35d139caf45388b57d25224bc05f1fd16915ec4c65bfd322bcc115e5e889a56bd9c845c4c57cae929108b3e5266590713b13196ff5ea64df051665387fa65462648b588588ff51a44538915192b1fe654648b58a169215a871fe89a0a992c59611942ac428c51a0dfe991054f94644ca341a457afb08b24cfa27c936b8a324d5e12f899af1b4fc8ca2c8cabd0a0a3464faaf608c129532ab14e2753235d1911943a650a10ab1304990bb538bb7d946146fb29c993b95149a469235c27ca39f9139c82fc4d32915e849a563da451909d40be55ebf11e1a4d72bd0628c20e4e4f9a7c157ad70d689a9516294af2fd0e0997fc345f9331d42817516438bf21d322fe931d226294875f8ff7dc35821f6870ff7d8935fc34ad139525161f655359131fefb518935faf5224ac839973348c4acbf898772fc3b9a5af390ff2bcd31929e7d95e0aba7a32696bbe53aa1)
(br 140
(br 107
(k 8 13 0x5296222d12294550a72aa2c4494f1b508931f6852858232442a2444ad44854a44b043488b116931fd4aa126cf4156854496a0bf1b23655abd6214e52a14af24d820b54f8a77fa2d1b126c11567da36870937f95ea327290ac5427d1421168da244284d4f4fb44b06b211b22c6d5395689284d216a8928457ac44192624d421746b4bb04fabd0a0c4c8988952d5cbda5a36284bd7d9964953314a15eabd04fb89be45bcb6d2e5e52e469994b899137dcd4e223ca544ccb0cb99a267dcd423ca5a58a5918c322e267dbe4fe9d)
(k 9 16 0x1070a1958bd11f2b14353d7a4ac4ed3d42a70cf2e8d64855eb39792f06b50cce0ec31f62bd662bd5a256af46d420abb7860916509f4afa58559f457ab42ac3ed2cd6a132e9f35838af15ebd08b5a8c1124b39f31b17a8b419567d08b57ab43e8c9126b5ab88b57acc57afc57852ad516cb1322755e17b57618ad13561a74d22ae61cf4ad528a7aa68b12b2ad4f6f46c2bc27d06617cd5cfaa197c4c0fe60d24fa23d86061459833d528a1042bee9232445be52150a94608c116260a4ca116aaf38a427d1166087d61838ad55ebd14a5e83791ec3508c92855e9d538c3142a50ab5296a608529fccf305422d55e7d1f630d4257a756624254d214ea944e834a7542af658a121c3ea2ca09969d08b11e9d50b0c36a945996a0fe95a3d9228d42af56c9c5e95e7d8af2f40d713a58bd5d87d526376716222d49a5d0c429274d57afb5392309352c6c5d97a52a366b12313b354297afb5f8fb0b5aba4c1f50a60d24af598abcbd130690c1359f6261ad4b4b0a5a58a5974b1a18a55992f1634314b4b839352b2a4c8c618fa528a52f27d53d2e268b07d5397e1a47d27a9ca95661f57a506931b2721f4c1a4814f4b458694ec4e6afb508a51f69d1162d4fb4eac4274ad59843a2c9d7da6449d134395e14e7da74d20ce5786b45cf4ad52a8596ff))
(br 147
(br 100
(k 7 12 0x24c3293aaf0b5214059a4c6d0aa510a5aabe7a16a9307f52abd9ab316224c0fea526a14af9e8af24c49a259a4eb5c9fa361855e60842982a52e8af1a46b95e7f0a7618a3579553a3ecc3112b32ac4ccc6388b340a42226928b24c2cd16558b32ad497d9fd9aa10a3a888b66834a8c1628145b346191631a742ac7da2d9a7f508a1116b323c41cf647a743d91647a9c8394b599fd5ead)
(k 9 15 0x2f445976a70d28d97666acc4fe828db5c2828bb35124cb2c50c52a26715389d244892647d659662c4896b8275124cb2cb317a44d4e335663349d6b84cabc4ccfd9671a0aac4e922668cd19b3f1223e93a66c4cfe2747f0712754345956a71562744eab5171313a57a3653c7755b5c22d5a0f94495a5ba1822d1bb9d64f99e885282cda4acc2ba9aa4269ac88b2c43e82c8d28b3fb3692cb91a84508b38d8cb29ca123a38a455e294d72cd8224682236579c4d70fe19a7f57b2c60ace4617acd1666bc6c65a74539964956644d3f6bd641fe369f89360d24335162ccd78d8bd10ecb4ed04274823069223660b5d6227ecb35c35c7fa4acd9b2344847abc1648f4e89d2b4a395b4b0f6478ad3fc8d5ecb2260e34b43acd320fe57c4c4ea4289a9c226893e95a66840ab55eb37cad4539ae2f49d2cd8220e57cf49595f2bc489824edae7aa727ac3116578e2438af1565f4e84f4de9d0d745af5834f2568399733508a11763faf424e563d9764b95650a9c508a12d55eb3093439fe0c236d744e95b2157b2d32055d0522a113a2acaf38850a74559c626a72829eacc2f4af2ad2260815e5545cf542d77cc143f8893e5ae504b5598b12d4a716226485a096ab3a489d1fe71048aace2ad0d27c89d0e24e9442751eb544b5d7a10f49292b119a2d4b133469458652d67e21ccd4ea2424562294650e23f93ab543a0a99658553342f4c2668b8cf4aa690d221c812a8fe9d05ea2c711fe479545699a7f0715eb04d3590873f98299166b89ae349821acb1162871822259ab32a8559822acc134cf422c8f35b34e2474439f41a5162cb34ff49116608692453a18455a441ae7ac11229d3889d35c51b04aa14a6b0fa4e95a873fbe542fb))
(br 63
(k 9 14 0xbb44c485498e8225aebd116a1132af8b8ff564993e65e30cd7196ff44c6b9fe89a742b532afa0ad47f8cb6b91315acd5585e95ea7089899fe57acc899fe6689957b2c658cb44b5d6a35c57aac7f93f6b93d57b2c899fe8b1566594f21aa4a24a4ab516cd50c8c35d0a16b3f1622656aff65822c9d7f9aeb123a6b9fe872464fc892b66313043a2e1aa4b3542fb2426098629cb30b121d16a17f853c97a46ff4587fa2cab7da859a3049d1ec50bec8b6b8b108f3d91622d4b5988b6bb355ec91fe32d9a335ae3344fd97415588715acd7d8cd11eaf35c7c932294d744944244d77c912655f91b48c66cbc5697e9902fe46d75e92f48cff65a256a0a72b522691f653daef91fe1968f978cb41e627da660a3ec83abc7dbfc52636d70fb7f9ac449966b8ff7da1c5245790e998e9aebf065d3e467d82ce2e24aa4a060f4b11652597231174fd4940bed12cd5084388dcc57eaf30c2956650bfc0e2a52256629645abd5a45c6b0c222aac8b08191bed42cd0fb50923528da2bc5fa84894e822d43171f72366b5d93511761433f89844cf47fcbc2e6cb9fc4c2bd9630cd721d13449f34b5a8ff35c6596656856a645e996895a94313918a521c5a8a1a0c4c5a942d714a43a261ecab16aa0b2d5e2ac57b2d429912350626f95f82256a850875a8ff2747f9f2b5488ff4cb2c1ae7fccc9fc4d0e1f24cc4cd75fa85f629f0745cfb0ab52d7eaf30c3b8349174ccc2a5102448d29d9e8bf7db5d9335)
(k 9 15 0xd7113458ff35caf65845c4cd751a844754f35e2e2ccd715ecb9793f898a132cc32bd4f0c32bd5aa7cbcff1ff13a58ff35c5393f448c267c4e46b50d74091350850d2c50a9465abd325051722e27523a7a9428597132828ba464e850d2d82ff16ad744afc194ad488cb2fc5697ebb0bd7fa9d321668515a4eb2c6baf44fe262757e5119443a2644cff35d7eb544828d5791835a2c9d99bfc518d62757f1726667cfd42fb22e1273f89883a858645d075786b22c2154a50bedaec922644cd756435caf33eb32f25eff1ae898cb7fd056a2bc3e5974f0a72f4af32d6a1327ccf45593a57916ad50c4c0c158a2d4e19a8b5984ccf4ad132b565bfc348ab285f213aab17ab544b5e4608948d336594950b349f93f98c4c2f54e48d961073f2748b30542ff03056277a49254cdf24c4275965eccd12d77d8c108f24e4697c4c5994e15a8b50bfc4995a4fc3fd6656a2d42cd09322cda22ca124d9ad710e5889366abd9235c6b913a0aac3fc6bbe646a115a10ecb7f8cb898bd27ecb3fcd744ad4a08d75a9130cb2f6a250bfc5991e4994e50abd3209da0c4df2bf02659650a1c44afdfe2fdae021d32bb659433f89bec60850cfcc1898bf17ea75783054b0d6bb266a71))))))
(br 105
(br 139
(k 9 13 0x3b88b20536a116a2d28b5889926d76cb0c923e50992cd2f55a3fc9f8fb7faf45885da059a90c7d7233596970995e8b13fcc33363e182a32c58a182909629b26ac31361627f7dbfc44b354212358a6c1e55a0f243a65761b42b4f34558bfc48cff5694228aff58b35969f2926597247c5c8a361a84cb3192107f42a1ccb47d76a70813c9320d298a8a831dd9228479142b107795a8d8a146771565dc7c2d65655977075c8c92e45ca0e2e63f2107fa7a3ea306d5cac46488d28a815cb35362425192c64962518b52c4515f23246951502a39598c90aed4e3343fd62335453c8a094b3cd14a2a47214ca7c48479a299af965abc4c996292815093513a4289d50a049a844a867ebd0f2163a8943354cc75362848e9e48f8a18ea62992369590262be55e2f45797a9923aa11338ea6215e8f91f4cd431d3ca0586304a113a5098339023692c14f88ed24a1409e41367dc7ccba29828914265a3e176af28502133c3e057a997f8c10813f82c9fc26e3e358af94c8fbecfe819c83fa04f2a109f2723fa063e6583fa054216a9b5ea259a28c46836a659650be45094d12126a5657d76135f7458fa044d92e0da9b0d69729af572bf)
(br 131
(k 7 13 0x4ad72930b94799e464b97fa8424ab127eb97fb2c679211824493305132bf98905485692d49096a998e84caecc532c9096249d334fe0a9b2fdfe113054849995995afd862422d57e99578bf0b5a4a842d57e89668cd12e6693f5f9b44b95e2bd6225d9a32d7f330a16788d2655e4bc8572bd)
(k 9 15 0x26651b142acbb5c9f207d33526b93145caf6568f0a32d69e9f9f24f85eae482b16569b0c65d8a3105479b42051e23c40a84c6b595a9c1e66a132bb29e42cb19a5783eae4cd17ec34b8b1324286b22564dc8592c3242349213bae54e06182c84a33141bd2751d464151990ae428d7228d9a1f73f13f4c532af30c2d512cd13f4654630e42b9a381854244b0c44b34908da184a09b430c86b68cae52ebf5e851b145fb34132cb578bf61a5c6299727182415215d9051432161a9d3f1f28a2859a4ad7226c48d72bf1365ccac66972fb4b882cac2d572fb43814e3b91e9fcee56b90ee7d83ea8462abcb286da78872356ab90af5cb3656f90cd5f94f4d8778d9f62bc5197e90b0c50b34b995af68e102c33349094e0c39dc84eeb919a30d2e53a7c26642334928af61c84b519aa3a384d986a324a61c852ebd8f8b90bd5682d542f92f5728f0f26294f0d32b28d7a28cb97c8bd1324fab52b24a4fc7e429b16a1425ca2e4224c85256af242a17ca9e4ecf02ed328f938b92d4b12b6ce2fc5f8bf314bb43d9c1e596146991e5f72711f5f82332792ac406d1e6babb93a6597214f822c6d47ab4a127caf1f6a316a8703bae63e284b97d8619731f04fa8666fb5fa5e1a3ec4f9264eed26d13b2657e65c844ca3e7da8c26cfb59c65a2d3f478b90a4bec9e8f5f82e51a44afcb38cf458a3272b58f850bee668f338bf5a48f919305f6a309b8fc84ef4727e16b194786b23cbb2429b8f8cd2d48c972a3112608a38ca7df6274a1133210734cad44ca329f65c9c35936484999461ac9b90ae63e1732530c36a3635a657e224ad2629da6a9fae4414bf33512434895cccca37da5d7aff)))
(br 93
(br 95
(k 9 14 0x13123f3b44c0d6914c9735127e5444cb06ae9b26719032ad48fbecf205148a9d822628fa9c4ebed122348513a46b2c7da2652c46d5dfe870c54c6ae9b4c8651343ed9659c79141a8d5ca09f73f8f9b43ed962d49916a4cd5c60cce3e8d5ccd4919f626b572ce53cecb3abdfe31442d5c62abe5e25ca7172648a757d063e13b5cc7c26582ff14eaba6ca58b93fe66264b9306af351820ff43a1532c54f8a0c7c47d4e7dcd448992c53bc34495357d80db1952a9c25d6a4caae9324a1723c9b56a1e4974c94ecb21a6290d3164a16736a3cabc35320b29d2442058a6d53abe5e0ee9116a4654ea50675a9221925acd4a8d049aa83193686d11b4b86d234ceb50daa79dae410ec5ab82451a7753c4cab89b10e8d5a941136afce5f6cd8fbe42bc5ab363e08d4c9f65ac7dfe19a57cbc528876689957c7c8f95e3ee36ffb388932491862a143686742a6c46abe829909b3365e7f8cd26c8ca1e3eb5043a15fe1f2773343249933a6c4d662878fbeeae0851b5365295e9926a2949b4cad60eb31358e88d242c96689b26b1d18a4e51b11a62d2ea2ff060bfcb910ec5b38c91f71d2628698a21c9b5984b936817dbfc26cd67da1ab9a8d5d0a1dc8d11a9b2e44db344e9358e9515c84eb259a2a35b4cdff410ff1e4912e66a19240b367e0817f89b2348166ce43350331192244b940cd6c6fb0c19a9511225ccd53306f46966c17f840a6d9b238f8a7ae44fb3424699abbfc29452dfe910f2b94fcd43fccd3c93a91a6d962e4c923ea88b91dc3b972328b2919a8505238f91f511326497335ad8c962925544cd29e8fd7c336b7234da042468d4c92364acc368b6abe166468d668479675f272c5a2be55f17)
(br 131
(k 8 13 0xaf18a9f11248af41367921d1f5c8b932e2e5e89b3fc4c90e3ec4c898ce3cae56629c8b89390ae47f99e3fb2cbd14a668cb1e572b3a5ad425d162046d4c833ae56a1164c9e48d23ab5a48ff1664d9575916a46891a1d257a1a465966790ff15a27d9659d664e1175f46a64102974d88b29a813fd1ab990c1422d366195e7f9820a55ac9d66172b509f4e8b5459ac2d57225cb559a1c3151a5e966c10b50ee479f57244caf1ff57113a5ad566799a83eb043fd1f4cb2c4bcff45ab41fe994692e5aacc3fcaf3e91e1b47d2868fa353e24e8d14d97c9566b990c645798a29c9b47d72668a515e99136529742e52e57890a1caf4c94e8d1322e54e6d1494384b9b57252ad412f6352e2e5ab3566c9)
(br 139
(k 8 13 0x2bc5cc7c5ea3ea705cd2d435388926d665e8b93fe3e0a711a8f7fd2d96b515e2bc2be869b05e95f21a1a9c3053e59d5eb30af34b2e4e32c659661828d4dabd9a1ac8fa6c8fa9c336ae4f6b627b5b19b1f4691f5aacc1329f2beb63489b29d6acb7fc8c2af3d5994e2cc0814d9875f97a42a78f853d8a8f0816698a9b29690a9c9ea1a2959ab35781e67a48c93d2d16ff14f1de96588973c93a53cdaaf65b2424f492f6be5d63e2c47ca942964e4da144daf51f0a5a28b9a7a4ecb4f8b3058a3d679e8235333d5398b49166b196212e56acd9b1f0551e50e15b4b23ca745848cf4b126a939e53ecb11227a9bb48a33351a5aaf5fefb)
(br 127
(k 9 13 0x64a9c9e95d2b6ce64a0a59e4649d578cb2c4b89b29ca5a46cb5a84d94ec56484dd5c45a14abb2df70d22626c4d8979ac8d0511a23643198f91f7d91941493a3efb6288d2d443a1afb538a7243194149fa4efb65a7c46413f054c8994656acb27e4653efb938fb4b8c14644c9130508982a32225197da5c51919909128d0aca760ab553af43786f25e8fcd56a264c5828504b5ab9be324d51b1358fd5ca898a9acfdf60cd5aa0b3f3ec414fb466c65ac7ca08cd5a8b58c864a3341192b58f82f9195899b232b25899b1f7dd5d2e1128d23efb10e5cad4c92468f89797c648c846a244b91b19a4c6d4e2345153d496424bc642b2a88cba2c85324f6baa0c144bd214699a0f2cb9eb240f2b9465265e8232794394f73659412e4c94663eb505c91351518f21452d50ecb16abd9f8c911a4499223582a3192b109f9e9e49e88725d12cda4bee4eb3)
(k 9 14 0xbd1f24842351ef95c8bd27d8b1318a3e4a1c86321234593f213e60a3e5929b1218c8f9828314da4ebe592a723282992265194153ecb0993351a25e2d8ff410ad90a64f24842b5f249642798c836a643fa8af908c9bc37a3532aec860a07f4389b137252473d3ca34486326d24acd64acc1578999a8d19a97918b92f44cacc43be499987218c8b909156af416b93c8532b3122998b924ead4c986f9828770c33b9962148d5cbe43351a3364a4cacd9213e7ca448990e892e44ea1a7c97aab23a2e5461354e6c68d89c8c598652d5f224ef95184696ab311260af448846d8c9d9aa72f989bec3e5722cc2ad3a4696af9438972d45cbe4bd518af30cb90b525e772790c644c97249d660df2122444b057a225130ba4092e91ceca185d2043492343a8a83277cc1430c4495146ae4a514a44d2146abcda14a8d26c544d28909b348eec54e83154a243195c95e6d59857c8e1ac953c7c2bd134857210da7ae4cdab80d69f48532cb2824cace4e47cb91215ca3e9b17a435215c8bd48532cb4b84857248536659675708fc857265891a65672724e1f2b98f91f49d96978c893acc2b4b97c9666f05cc9d6665a2c49df25cb0e0a0812463ef91278981ad1af927c7cc663eb910e116b94b8b92f64ecb12f47d19438cd14a990479ea32b993acd6a10f132ae23596b91722b57a26a89ab4b9335f211943879335375759c7df6cf)))))
(br 102
(br 147
(k 9 15 0x12ebd0fb7f8a14f8a10ee47b255ead0894b8896493e3241fe92fb7f8b50fec957acc1493c942b329682a460b12e51f172f45e967497da2dfe284485723cc14ab4f8599e48924649ae52e2ac48cb2b522e2cc48d1721ac89f246599fe92a12562d5238ba42b957b2c30c40ad5f21f25ea4c92a6c8385ed3d234da2c22e422bc57a4df2b55c81e48d7c987052845783fd254212646abd72b559b3c2e68222d9219689102b93256a2343f87f23f41448af64ad6921163fa84fb122b912eb526625e8212ea17d8672bc4d96651d16895ad257a41491972b524a4f450a6d16c9908af1365196a5999622d7a890a14594611b2357ae4579422c5560b33d07991a6c5994665a256a0fe9b2aca37dd24459462ccfe28c9b2ae922ccab29e8b1022ce929b57b262e28c378a616cfa4dabc1f57a5789b99a5c8f91f4488b5c88926d7a2e55e2e4afa7c1424d72ab146235175995615f174d87729e9329eaf45b24519565c8ab5ebedf2d7)
(br 77
(k 9 16 0x32e0b071f251e2e8291791abc262bd2cd0d21a59ad4c3ab8f92f4b3a385a8c350acc508b544972bd4b8bd4342cc89aca4652ad4fb07d96aa32bd66172b50bd51bee7e17a59d045e966b52927c97afb33d1c7d8f95a8fe8708930c9fbedf22243ed02a132566224b95ea5e3e4ce0e07f48502a132c91af45097a2f4ff331024b8f92e489172975ec6c648c93e53a6082a93a815097aa31f25c8f90793e4fe81918b313a23c9d3fa0592af8bafc25e361f27d23695a0e8b30e0a21a92a5e461174717a8fa5c284bd458f906d5caf52f3f7db3c5e9624843e96a7dcfc518ff175085acfc40846c7ec71711a45d4213eb15ad24142b59fc140fea18b97afb2c91f48d1b24a5acfc99a362052357c5c5a8b32be467dc34f222d1b11f8dacc4596a25c8b09646e46b5266fb5ecfc5f8bd5a8bd7dc344cd7a22e8e5f91b28e467dc5d12146578af45c5c2bcee45c344fe4a1473cabd6a2be2eb364864c5c458bf3262e7dcfc2be467d8af64ccdf2d7)
(k 9 13 0x156d733c25e9facc59be5ae2b4b53e59e97142285053490d16ab33c992af25e7f85aace0e2fe2e23e296890ee50b262ebf0b33e6468f852502a18bb5d460bd3d9562850d2cc28e3ef97dafc2d4f62d441966c9458b57db5c5597e7d86ba0eb32f542224f95ab2e7e12359a8416ad72fe2e48e1a7911f599966b88fa2e815fbe445d7e22dae1c483ab4a159b255e2bc3e55acf083a848bb255eb30af7fb2c27d6a13f44ad57a0c945cfd662d452e2e20b07a490522f2390a8422e428bb255ed7a19fc6788b27c47d6a7da5c2d656909f2af5c81497fc6d1297192af0af28d4216aaf5cb3d661fe8b25c50e42598b25cabd96196b5166fb2922d4fb498b527d9645cff2e57b4b13e524c9598fb1f64ba4df23e44f92e55ae57b1b0fb7c97a2f4b350a8c2cd9211f177cabc5e85e9f27717b1713e27cab5e99e3616a93172bd4b864accf90f648ca555c5d5f5f5f864c944f5928b196b516b4915e16a898da66224b91f62be47431567d899ae5175f9faf4156bd8d8a1172bd32d16525460593fa841b53391ae459916c957c5c0fb4145d5e29f0515ec9459418f8fb22e7da8c3e8a31fe2eaf918ab1562ad5f5f99be5ae8d)))
(br 95
(k 8 13 0x12b46c1fcc55192b2ad5e35e37230a31fe9e44cff538ff2e62f4b0fe31546fb0d745d4625c4bcfcd74990d234d711b17578d708d1f68b9fd4a5cc6c5c9aea3062c5d1aaf3bbe47f922ab8b5438a51370d14af9539ae8b89dccc99a2e5ad2c7da347d88d5c9fe4ccfb6bc652e14a49a341bd2246932c51727f8fb6bc65469f12e3ec03d932598fbeeae8ba8c25df625d6a23aa18bc6d3628c5091d4b8a151ad5ae1424c8afd153146c5c86a3a3e47146ad55eb3)
(br 107
(k 9 16 0x28490a1a46abc579425ca7c468fe1fd421fc8d57acc938fe46a7212789a7f5944af42361a21a2253a7f1428d458869fc3f8b557a356629c9b1867712e30cb54d85aabd1ab3133358b329c90a8490a5e9b2ea2ebec90c95794645d33142a70a71dcf64dabc234fa4d8eea37c825cbaa121a26df28ba3428c9746caf4193d5088d5c93d4dad53e23418d2e4f47d4da845386b4f93d9c9124bd212c43193e2c53d9fd6536b55e8a3112c90a13f89b2c68d11b2751c5c0f2649fc5ca367a1fc9728d121464f86b5ed64c94dad56723192518fe17264d756a49c9b04ec9d86b320e2764e8b90826d433f27f391595aa257a09ba18572be7a2be9f2709b57cbc2849e93662a74bd93a9c2f44da764ec37cc146196a468b530cfa143331469d1461c46b142c322e9621ca31ae668d09d2347d51ace6a1867d27a4ed3a9f0a16189d99a2e4207f4854e618972866649d33485351373d5ad645396629caf898b5589139aa427d5e89b13e8b116af0fa1427d5181fe7aa29476b93a9c1f49d2f4a193b0c2bca325e51a6cc64ec4697a6b17a46a6d3e17a9ecbd17337cc64589160ee628c993d254627e99a4c999332d50a4cd268b18a1e4c93f8975889b31546778689f14e4f84fcf42867aa73fc9c1e5164fccc5089e936a10fe1f49d939dc49cee939f93ea37c848e7e971128cc6c1129f4888ca7d6b2711958ccd7afb)
(k 8 14 0x17aff1277fa7caf0a111b1f4fae40bd3fc9d3e11f82c1c8c9f682bfd2e11ac94143fcfb191fd5eb317a328a318d4249d212423faccf91424c87f44af60a2bc0ff4b869dc174feb3649210fe57acc2427d8fbe44c942449211fc4ba8cfabd8ca9c4b95e232256835aabc9b7c846c8c4bb0c8686b46ad53e15e41a341428d90c1c8c88d82a6d1615e51be49f20a29e93c65059590583a2d8a0c6592e493a7c388fabd21a5e82f52e6b48490a2ca35084864e8b2f4715ac8c49df21c57b051420c6b50a131a8cfa1c4a114d5196a7d5ec654e0ee9b17aa714a7f98a5c93f17b574d94e8b0fe3fe325389faf536434f95ca5df6cf)))))))
(br 141
(br 102
(br 105
(k 8 14 0x15a2e57a4f850a5cbd7dbfc3e62e0fb2b1f22ee9f174d8950775c9b45ca5e3eaf12e28495abcee09bd661a25caf30e567756861a1a7910d2f45ea1b1f37ae53625c869f2122975ea6cad0972d61a26c22522975ea85f6cf0c1498408774990f593083bc7c1dc8750b3d8615950893142cf5cc9412ecf50b0e4209ea4b594766ea11871f0594a63e60840b3d43214f8438ef5712e679831f142142b9564c233d8610f3f19e91a7d6b3786867964691f65acfc0869a5865ab3e921dc1dd9ec30f6b59ca849c89bb0d3e4dd6a890a32bcc2378679fe977dae57a16b4708151849c356b377c848912a32b42ed4940816692bb304894fa149f9f21ac35a6d7244af4a290d4a89b2544aaed72af102948c14484492ebd2468135a862ebf)
(br 133
(k 8 12 0x47c64acc162f5828935a92f0de4e4bf5f5089ed5c2f986f56495ec70ad8284de1a7c97b054d8c70de31d430523e10e37a866eb559b3c284de678cf2cd5e166b513655c5c5ab1e6e0b54d89b57c3412e22d36cf9caf42256ab331e0a2d490a2e45aac8facc45b1c8698e26d66af64b5c17264c7e4a6189bcc53f26e678b59fa04619de1a484c30819c93735cf64bcd74fd12b559897166224eec31669fad42bc9792ae57a044a8cee325474bc7c48cdc979058fa6eb57c8d74dc17a50b5e6f2515e1948928526b56384a902971464b90ec70b3a583d9365dae4234dec9aaabc509125cd0225d72225214c5f2bd0817c86f1228794835a8c9b0d69764bd62ebf)
(br 147
(k 8 13 0xc319282844d15f64ac44c7ca4a3ebb4bacc47c8ba0a2e56abb59a7c4163e2f45cbe6261f2c94d856b243e60a14123d1592bb59abc95a262d4a12548fbe55a17aa117a7cc15361372bc468de61c7e8a51c145252b51a845689f5c8ad172a4a732b50819d265191c49a8b1f4dd12b559b3c1565f15c6b7d94916a6494313192fb568f51233ed2e55ac4292ff7d8935aa247a8f55d87a9bc5aabd26c91254f491d2417caf95a9271a395f282ff4992b4dd9ea159b1c5a8f5519493d5563d53e136c9137235785ca7caf0b567a2c48972ab16a24682a4458ad67248d053ec9fad5129b5e93f33c2869264a8a284c951d0464c9464c5c648d6678c94d88f9bc52546cf44ad5664c4559933f12e50912525662cce3471ad8ed7)
(br 77
(k 9 17 0x5aaec4b8b3648c98babc7d8bd2947da042cd1b5f8f8c317a0ae49a2566b50bb24d66fb10d2ce82618b35a8bd14544acdf71fab8234a359d0419d66c30895e815cb64e4cea8a2566b51f225c5b14267598f95457afb27e5993f3e451ace82166976185cbe425ca344acd6a12e224ceb33e5f71fa38b317a2253e67166971769296a4bae42d5f21133f5e88fae4bb4f864c94c3112b559d466e2249d1ea2ce8b510895adb43d4bd5c9924b95e2f4a1448a12bd3b5b0bd2bd726493a2f513330c1286729487aa447aa05f20e6bd4484f1429d6495c7a8b93e4895e8bd4b85e93f570f54097aa317a4f17a97a8923204a50f54097aa31665ea5eda6b14a4099210efbab82cd1a6f5793748cc97aaee2ebf08baf93717a97918790fa61be4122bd37848d3d3745ae422e8e22c50d466eb3828953e4b32f4a392f2505ea852ec35f8544f21e6ae1435745acc2a279142a8a244bae6af0d0ac95c974484886d23a91a8a5d72bd10548a8af97db3c508b15a8bd7d8918288b9accf0cab117a2ce2ea122e45df6599c8a112250c5e522f50d45cbf091a0c14272a0c7d664f41bcb7395ead5122cc3599f0d17e8691723eb55988b5045fc5c9197f333ec91a3e48c33cfd7e2b35b48cdeb55ea24578818b8b51ac8959b26a2d7)
(k 8 13 0x2bccf11f1234fcdcfb67ae445c7a9f68707dd25121b57247cf564a5dfe28282c7d1757957257471425d9473767acc7a942284895195e22e892428bae53e2843ecc32d6928914745d5e30d2e22546c959828d43390979996a890ce4b95eb95e8bd47caf17a193317a8b357c5c558bd51beca2ad5f2bf044a8caba48c957857a0492a2e6d0a38b96b4959867ce44ba243a8d667ae57ad705251295c1490b25664f81254bb24b58f8c91eabb8bacd5e22612b57c14ee7dae42b9053eceeb36781ecb33796aaf167371567d9863ed762ed5e770c9908af7c8ab5e8c355c61cdd3e67172648b35a8bd2cd869707cbd491af5561ecb31ad2e2ac7b578b32927717264bd42c89529966af5dc5d7f5f)))))
(br 96
(br 107
(br 140
(k 8 13 0x13d139a69469ea9c2167ab508d3f85d4bb0c2167a4e53a368294a12e828f4f3d9350a10b4f162af3ecf41b42869e7d9cd3692c7091a14fa0fe63ad34716227cd7232aab20b13ece69a7a9334bc9e89982d441758739a9af44e4a4a5e9a14a7f9fc4bb3d6747c3f8b34c8cf2654b493b89dc144b93e566ae55ea614e59a66933d1361054e1053e1ac3fafd4b4d428132833f96a28e551f52f3d07f4cc157ad128a18699bd6aa23e7d14a4e89f2950ad1a68af4dd339e94d13782d64b2933aabd57b21)
(br 147
(k 8 13 0xb516b4902e85d5095f3d5a85a9760a27f3d6489e8fe53abc0592867a7f5acfe475d13d5093d5785992b3d64828c7f598509fd2b3d918a71467727aa17dc5c7d89f2cc4756a64a0a8b4289f2cc519d43793ec35082ce7a91ad40de6daec143e87d9eb255e273051175767ac97ab1c19f3d2bb1d4b8a5215f61499ea156a0978fd7427e767acf51d82b440971beb30509f4898efb15e3f98e0fe9b2ccafb4c8c266b22244c9aea2246d2b59e87da6e5660a6f16aac89526c89b4c8e3a1a2469422c46b5ac8c3f88b4884b8de8b6381fcb29b2256a61c1672bd)
(k 9 17 0x86aba5aacc1a676d12ba0b535963491635d5e89fcf49fce45fa7b5d6885790abf1132f86c8c2c4ee294854581fd47496884b90b2f13fb4cf57afb0aecf57a0e64b90b3d68a1a12ed194c143685f9b5664f424673055e8528678d69728e473d247056892313e57d2c33caf91a8c44c144f8ee59afe1a4e42962f3d14d51d593794b37146908c708986a429f2cc35af67b230f234546fb14a14a579ed8e096a3295a222e68a346f59afc908c35e9a225ca13c8d1435122f5214342149baf54ed14c8639b45ce7e9ba9ebd1230d9cc141b53d59836afd3d63822cb33ecf642c93f8a3acc429ea234d2d12428689e9fc4f25cde3450d52cdc4f62e27e421dd211124fafe1a09f5a9ad7a1dca497a7308d2f47b34a5da3231465fa1a68837cf57afb13f5ea42215a2159689acf221a68a5d1247cbd0d6651cc68a1a1fd5d90a15320992d67ebd06f48c36730527a1f6420d73d59b25375118e599425e8638b33ccf55e45cc73448b9a2830d12e8de45cf6b35f8f5116598af63cf457c35920a13254e4d87b5fc5c3457e43592b317a29cbd1576496b0d59a5c1fe2e5e868b3d6a1eb17435928b10e34566285161ea7b5fb1e6e4e42ce3f210bd2cca795e8ba38af379930d25ec71661cd3620c6f53b460b0b14691850a8df614257a557e48cae8a7d765213af59cc144291d50bec4e4fb264f645c9941afd8e28caf2730501e67228e5e77a4bec246af8b9f6106c70eea34cafe1a146fb12951c141331d069aeca49da3e265eb3951afda2c5)))
(br 95
(br 99
(k 8 12 0x16a34eae852166983cd258a9309749a844de1610d49a658a126a169a1c0a148a4d8b13139628ab4288ea15422844de1662c748cc4d26a50935293a28468931aea4c127498ea158a2843693a50cc53969bfc86898a1a8536898a3b5b85a32434498f6a71558ec5d8aaf1191fcd39c89c9935d30919216524f962a332f18a23ac506f5d1224ebe69e069429acbe89cdd4e1e4f93248e96698c2c8e9f2c58b86b2cc9cc2c294919cb15a2f5)
(k 9 14 0x98a351d0a53ee9a0a7a6c7e8b1913213649abca6a3a7353b1421d724de3ad30d31cd0e26f3d4744da1621da75d4c8d323a34c859a71fae9b44d9a664a754f2104ba3572898c526ed38e8a725dfe4c452ced13132ff26e53a6c53972899ea10a4ea9dff191378e8997a84ba65fed390a7c21d4a10ea12bcde25df62625795c62a1d3244ca50ca50993314754e276b912f5f09bd45769b0509cd4e9c932c51371e63ad34f89915e7da34294d29c8457d932c514e21d72d33bc345757215da3ca453ce6260d2579225c9b49c972fba6829cfb978d31acc59ba4c23572770b546abe8a0a59ccec2d4a797a6e51c53b16731386869cdc9ca7426f5d3692151450ce53aa77abe486a6e0bba2a351d7f846abc43a6c28d373718affae89712e9b7d91d26c4bbfc4991a4392eaf5aacc519667f8b37a90d31459a3a9b2164d8a327d8af59b8a511f1f27f528afc7cafaed727fa3407f9dd349dcf54a2ae6b11b1f5cc640e73b5289bce5ea7fb14ee2e49b18af515546495b15fe13f5531417285a6c663e7310a1de6e13a1ec9fa6d663e59c9f7faec4894a42855a94ee554c54dd1f7a9fd4e47c7cc344d91f0ee8f91f35ced1ab94744e8a54dbd416b190d64154d8fc84b346bfd2ed118a07f2ed4ac534e3a314d37f89194a64cc4a88c526e9234cde52c744684faecb326cc513ed3a68d38ebfd0a34c698952769a0734fa6c3fa961b3109d90bfc1fed3428d33992f1d50898931515662ce1a8d0b99fe1a0ff0d3687f2ed675112a59c2c2546d988949f28da2a1a8eb155e2cc5c931284b3a8a6c68966284b38ea630b1498eb15eb17))
(br 99
(k 9 16 0xbd464d323227da72b18693c4c29a9cbfe3219ec32728ebfda64a5390de9f93e2acff3d0d63fc764efb10514a2acfb198988c8559de4f497d85566eab7ab446882c4be43974937a84fbd45753982abc33c67abd163fd3277958f52bc2c5ea57c1417e6eae95d4ca842bc7a97d164c8f568aae2624428546ff142a57db1408550b14d3a79631a74fa4897a9eab3eca13244b96a29eab25cb5a49431d5284994aa125e16a93678a107d1b672932154b198983ec64d30d3276723087da6ecf4ba848584bd2f598caf5860558c96997c8292ac39bd7c284276730562a3252d3d69d3c85939628f94e5428294d29aa5090a0d42534fac38c93d64cbdea18b052d41bc5090a8397c64c9579053ec50b144ba9a5154d28a2869a7da143ea5e561acf51f43ea84a4bee73197f919186415223255e7a8d32d4c927264bd4fb5d14206f3fe0b391f3197aa741a672465eabd1ea64850a4450b0cf52b89328461af5324bc1be46978b5679f426e5d4894a15586a13ee9217ab53255f3d246699f695959113692f66e7a833d26284de5296991cdc7fbee931d93a9c93a320935ac750e0c29386f97a85864bc7c95d9cc9c13ac397c648caba42d279eb25ea414fb20a5263b27314186f54e8974e69b197f84aca730d2a2566f4cc1442a4e8ca46a113d43532574aea2f3d42b248c82c8873e8f2930ea999ead55eb3)
(br 103
(k 8 13 0x5aa7d130c3828f98c84bb0da6771234169e20b0d23aa19b890a847cb4d3211f909f286a5c8fa1a7cb4d869b1f23e50d4c87749c4161b3726e82919414ef2b45b142e4c51f25ea6e6e3fca50ff26d163fa84ee474ff0d33bb0c27a6b4157a9b1457cae52efb22623ea38289f24e52a8d6a4dc9bc9c4ee6f230bd2e4852ee6e47e4f054d8544c54f824e3a416a2bb4dcddf623eb90e645a94bb24323089986bb9b8b910d9baed370507f22d4afb3b81f50d9ba6c17252d36322e4ff1dc86a6e0b1f0ff8c936fb4bb445163e518bd3e50d5789ca5ef92f48b7d8a5a4e4f6ba3e52290a2c9b88c98c8c98b2b4a9161f4c35ea8d422f4a2c1414a9b45cdc49e0a1f6332b1f25e8bd8cbed2e15e63126d10893995ebd27c388d19ba562f63214b3785a2d6a1b4938a161a3a9511d9ba3f210da3ebe4485268fc35a6a7)
(k 9 15 0x24e06f489dd365297afb142c30c54db4c55852c9c852f5f612b3d648a10a152bec5193d7ab258649d5f10da5a7b4f1624752a851463f91d4a88e9753ea169897284fb03992f21acc14254f912f213e9214e85552f2112e37a8d7b190974a8255213ea1a9759b2486a427d8a6b44f94847aaf6321bca290b4649b90d660a64aec4a83bb0cf50acd74da3d53a9f90a1ad38fa9c8c91f82847e8ad12f5177d8c519282a6c7a84c9be0a8cacd0e2f482b4482a32b31195997a465a2fb4b91f2924657afb23e5ea5c2cdeac95390524f1922e2843f9de4efb0bd20ad18f92f484978f54ac534ea4ec7e431911fa28bd4ae7305598a12540ff4997a0ab31058fb448caf5f69723e5097a0fe4bbd4a12421fe72bd829921ea9d1463f92b4baf632a7618772f44f9215ea6c25d7afb69bfc1f32725d174d905324ff12e574829934593a6464c5d661058fa5c4cb254e24e3fd27828970df2711a4c895a3a4e4bbfe322649ea5d92b306f939fe3e4bd8c81b532b364a9d86af)))))
(br 105
(br 90
(k 7 10 0x7ca7c619fec71267f9864750ecf1274f8af63ab43e55e3e59eb90af638b91229f24e57b1d9e09367ae48287da2887a7abdf2a719e12650a1e7e23aa1246af8b88ba14a130cff4f827d9ec319e8bbfc9ba2f1d5e88521c215459fabc1429391bfd8e122bd0b3d162eaf21a36ae5f2bf)
(br 144
(k 8 14 0xf530d5ac7097568af2e425d42c367cac25c2ed320972eceeb9285873767a6c0da9b1392ecb9929867757850af4648aca324caf4c97fab4999479295d534bd7fae52e24a990913bb0c4c86d0aa9b5369761ae59f1f1ea618c32862e1865c9314ed1d285233767864b0cb909927d7664cc4619722b522cf8fa9c6185c8a17ac9463a667e27c2ed2218e4fa4542137234cc748e90d264a79dae42864a4c52313af9539232469f4cbd42868e1429f43502c39b8bd1326d274369454b8bd98abc4a97a24a4c94f5936ae45e8da2042e64a4caf49f4bbd42aa6d9887913e916795317b470f2aaa052ec38f80f94e8db6b2ed022be473126250c762e18497061aba7c284c2c72626785c942614b8cf0da5097248a5d7a0db674f8911e58f2519e13f1f4bb0c5d9622ecbd5c9431718e4f8bb2744f9b662678aea7b6791a65febf)
(k 9 14 0x2bcbf15e2e4af28d2acf162628af162509024abfd7e0beaf205731718af91175788babc1bd2abf33d730d0af33d723fcaf2661269751ae57ebd0bd5f867a9c3dafd5e0faa17ab1c678c35f8af2fc6195e93b3d2a314bf13e5fa842554e5fabe2e33c3d51abf7c85fa842bd4e7a9f58e30ca10a7a7abc53c7c4ba6e2be2e30caf3b93e4c53b5652abf31e1a15e30d9f2b15e358af2c4a33b9eb1f08bd3d1f5792541461d3461cdd9e9b2ce638ff53e2e53cacb0cf59b9174c53b1424cbd67ebf5e84163eaf12abf12762885136579869714f274ab3c4f9495387fd257e102a74ac6285dcc502bf57c5c9595e3d467abd5a53cf52bc57a92cf5383cbfc4a55af50daaf5fb1c2bc539f682b3d721313ed2e5d9b47a8af24d728d5fbe68a91050ca4c53252a1394ac7d5e18698c7d7e1febf1fe2057ea1192958a32554e26339272815fabe2e0fb4bbfc4e58aaf0978c89125d234c8c344845d86891fe7a986979cafd7a077629174d905063a28c582caca6a8a51c5d4eaf22e22ebd2858627262d144a97340a473157899494988f250d75eabf7c8f518a285eb2b17afb1860de40cc4f97a9233e55ea70a7a62f948c7cce55e1433f14ef97a8a1225230d33112f451323cd74244695e9eb397fafd8e9d)))
(br 90
(k 8 14 0x15ea710e6195e324897facc50bec5097a4994a4395ebf1665797a03dc169e9e97eaf2f4c24b8bf3245fa250ad714233cfa14e499433d52897acd5e1f6a11396795eb3618a72ccd127457ab4509a214abf2aeb390cf45397ebd7f83e87f29d5752cf44e8970fab3186a59ea84294b39eabc9ca421f52ebd6bc6455c9799ec329643abd6627e8713f3d966af5f8b327aa12f4294a159afc5f8a5cf4bf59abdaf0b0933e95a294ad057458d63e48ea94fea17d8cf28af9156359421a297145a4b3cf949a440bb499ea3a174b11a26b4993d47542a50aec8d62af5388723a524d19ea941fe262250e3e5250d6d152a4c568cf618f9524fa4bd498e8a4cf54aa10599ea325393d466261e48795abd66116538fa29c7f59cf414a89a4c749f94a61966a10c92867e14e7b9184ccf566af11950a7e9193f44af5af27)
(br 144
(k 7 11 0x1e43c94264ab4d120a50992a7142344ad64acc2f90e8e864a155e3e5eabf142284f2284bf4c87d27592d70af15ec95990d474091a298539adabd7e13d57b24132af2f5173d84a9327b59afdaf0b11335c68bfe7a0bb7facc5894ad73e859b0d13142ff12f3fd2ef556858b5c6b9ff3d2f50a17e508f92ce5ef51ea579239ba5ed70b3619a22569728f3992bfd3b19)
(k 9 15 0xbb4c94ab335ca11662c4b3558b3166d7829f62ba575667d5086baf4539ae5fa64294d62ad0e5fa86a27f0285f6ff2bc5994958942d70a9bfd477da94d19e86b9f7492c414f493ea8452b469a1fe7d112538992c4fad75ec647a95e284f52bd663d4af5f850acc589325094aab0b350956af1a24c94a50afdaf0b1f65f8ab3ecfa2aca1142bf578a12bcbf08ca0cab589b42c5f6558ab578995f9edae7ab1468885a4c7cbd54e42dae0933d66e6bc2c0bb52d24815687936b157e29c2ae4e62a15f635c6b92e6781dcfaa77cc9c7c87cbd57e6bc2e0a1f6a717aa114ed71f64154e2bcbd6b85d2f57e1a26b9427a9f46baf64e7f0c33d5423d4d1285056b8af26ef526e4bd474dd56d75fc2c5786b87b7aabd067d94224c9f8a71869aaf14e68bd46b9425786d4994b0d07b6b9ea89af57ec59ca44598f91a2c55f9052fc7cc645297e6bb243e6321a3195f99261119598a535ce23e58a794287c9ae59c147cc641f2c5a7afc4194e42d7e1f50b465aec9578c53e4aca52628c57cafc5f9ae59a4e7cc143fd1229cbf7cc65ea27e4c57ed716624eb340bfc5f9a27c8a53fc8cb0c5997e68b5d2e35c50a9c4b8f247542b3938fb2fd775718a20ca1146c95388295b3c943235987907f3c83fc8cb34cc1519325ae214f907f91d757eaf0833ed8a25caf142c3538af232ff5f8a146448d065fa64896baf4344f2344a1449f23fd592f48114e5997ef98cbd6a215e7aa9cb9a327aacc7f8b3579197aa84898b320dae106d70a13793253afd5e2bca115ebf1061a4b661b5d7a344a14642ccf950c14508f93794e68afdea7f1226b8bf1425fb5d7a09348afc408bf7ca855e08182a0cab14e294f968afc29df2a17ab16729d))))))
(br 144
(br 105
(br 95
(br 127
(k 8 15 0x1726d9899f67122254bd2c44b99aa112a3bce4d225d073c836af430a55731f0bb30a7233430ce57a33cbb8693f370bb4f8c133e7612e9f2769c996304974fd763e26c6b13ebb2b61b479184bb4a8bb4f95b126cb63d7646990a14b89c9ad7a8693e0e66692e4fd6e3ec30285733b678a119e995e91f48d3e28450a4d8eb526e4b851942499627b09e30d2e9b09321cc241c874caed2a19c9196b0709935a5d7a099988b250d5c4bc7c488915da461eabb4b983374f95b1ad8f330af284f60aaa5d7a41c9750d2cd6274791cd3923e5091f4a9555ea5d360cd40c1d3147c2750e6b65898a549893ecb12e25d02233534fc7d7717)
(k 9 16 0x66cac21d6a10e990e6b513a3989d3096aaf3d58f3f21a3e486a5d8666861c342869666ad63a0d6990d2bb027a663a9b23a574574da5da9cb59d8615eae44ecbb26d322ed4ef516acd91cdc0da99274ae92ba5ad55e15d578a75c9b448d5e50a76624ac4ea858617215e5cc8d326d0e629e469d7a99a14f1d2e4476aa264c34785c8bb48d326d276622e59aaf04caee622664caed1ef513a7a839a9e3a0e72b618c366a852a29cb528450b2c2b495a469dae84ecc45ac7696af15a4ebd58e0c2b9136285ea1b573250711ac8f4888323c975c9361855e992d45a89d4bb0c50972cd5ec1c2c427eba993693a2657a1dc5d9b453932254bd48a5c122a74bd144e899368995ecc55e1bc9916a53c3420a619f933494dabd5c839825a64935dab49d13b3c89924d775d0bb4e8e64da7c5c84fa5d399993b4e412e76974caf5ea0b936cc413ead3c89f5a89f2f522cf0f24e97a2b32b39c1c122bd27e6a4ac9626a7a90baaaf49f4350297618999bc4fb0cb506961830cd2bd27eb249a84c1126235333796ab91058392e19ea15558641d6a8166c7c206aa48c30eaa81508818f8b99285d8cd1029ad2e0eaf0bb1ad72244aa8d68166b2cbda161225c983639a90b2e4cd3789fabc3d92e09a35aecdab9335031fa28297075797a1728165d541ce0e4b8972e66aa18e8187554d4b9a052e6688151d1f9cc2c132589b47ca74cd5784ea05421226b2747c9327f5ea6c4689912eb93699a15e994eb2c264b94d63e11a4ea1c2e4da9b6588f88d65a052357aee6317))
(br 83
(k 9 16 0x30cf51823d4cb478a13d4cb4f93148c468da284c92d53af957c9c64837aed221f51d6088ea7d4247448e4e9f658919234e8649cd2336aec91864a746d989457cb2d5f1719648ca132e3a2edea24ccb09560972f51261adea245966337827586a117663bd51e262a2b2cbb16a12ba2ad4fa1924f2ed3a196959f45360b3116a4cd54daf90e65087385891a64915da5424d6a65891568cb4eb1d5f070574daf59585ccec1dc6d60a6c5c82e9274b8e825e3aa17acae6e24ca1182f504db0445ae5265095f43262475422e450ad51e1b45ca34498d2adb5cae4e23ac130c49c5ac758222d729305ad2e3a02e9ad8e0d65d31a445ca2e4ea114336abc28572568da1425d1b582f583b3c03ba566d4ab258628a9d9b57223cbb0bb186a19c9321369564a745d96209ad74734a93ec315a7aaed325c895649b662196af30cbb09d24586186c95da560e2b44c8af589726d2d59e06d61a550d10d4dd542453e1ea9f4aaed831f)
(br 101
(k 8 13 0x12e9f09fa6502232b3cce47271762c4bb8e8b1122bb93840aec91ac59a1bc98c8c9f89d15a6998832942698e866aed6747e8a81262f957c5c5d95a1773f47d722444893f66a849927eb95e8bb1a45da971d232b5a97450c2668992628d5dbe55f0722e2d5170ff074884fa464e2f43fab5ea41c488913e91d0fb275aac48ba0e0d24ccc5072672393a755ec705dd9d1f928b98b91722e6d9f91f45c3499224e9f1dcad31d328ba749291f49d3227caf2ee2e6d9896713e49d673b98e9924e63ad435977179181429d33562143192656a24d728b19a52d76af0792655a5a9620fe992755e0fab549b1e0eff)
(br 92
(k 9 14 0x1ea2c52726d7a102cd24d433f17603bb0ebe8baed2a5ec7c0e666a6cab24c30d3f4a916bb7a8913357a24abb176c32f63e8f022cd622d76c14da0e1169b1ec2327a9ad462f44f4d9b49d9eabb2631f08b24d3622d77074793b0f236a2c0c6bdad9ac7a8995e845bd5768f17a50a1a22cd65da6c459263d5770713645c319253bd6cd622e9b1868ba55771f4bbfc3d92648d764fd364c4970cd5abe6567f8572ee2e3351717a7b0819f917265621dc20537175d9b4254a6c36661de4a2f4cd06f4daee2e978f8970eacd2ec2046f4a984184f65dc8c3e60a1776b574da990da24c91184b28e6588ff5d9b4cd4a8589b4cd5ec94474c21b4e626d9a1cc97136cd5894314c9b5dc5c24d02b583abc93893a841fe7786a6e6e23aa3a4ea103c8feae93a6e562f44a91a5e99aa183822c7760cf4ad08f36af42548d6092b4dd0747cdb5d4c8a29428b254414c2414ba25c9b1eaf41a430a4434a357a20ea145837c7d074ab3421b374ad1f4b85ec1d0d099aac7d3641c46aab1f4355e6d9282f64e8f2562ee0e93895244469e446aaa6d8fa6c5e9071dd2a1dc9522d823c8692f43b9361e4811de565d4ba858610241d16a123e83abd6acf)
(k 9 15 0x2bc3e50733c911f219f1f4f9b532bb0af33c6910583be52241ccf20e3988cb3e4e49d075d9b532bd1864c9561328fa8cbd23e8e97a9f7f8c32ba938ae9b5761957a9967b044ac83aad8e19e83a2c7f99e996086693e5f3048fa5c9ba56c724a12e694cb3c3085d17c4b26c35bfd2e06b7fa5d9a23c45b3df225d33075e8cf3fc3359e06367af52f1f15e13aaf3989d4b88f13745b3d2966c1d86a10cd4d8cd8f87b246bb16a3b8934fa6c64a623252f2b16a648c966977170bb2ba9397699324da49d17176773d857d175da44993252f1f578691865d9e49196a991423bb245a9862d4794d99a9f0912657a2848b9dd929717630cbb08f3993e5da64938dac998848932bd03c99b2545d2ac922e4caed2f1f7f92724e619eb3727e938f54bcad8e244a146424e8f23e93a7cf226c10534a3e4f2b4dc238ae2ec733bc7d22c305658630cff6389f93a84f2b515d4d8f52469b938ff2442ed1e4fb0c938239b5769b9b94b1ea57a5c3c91947c9e562ecaf1dc2ec8d48af41e5029f186b58fa659e156408d222d32bb23e2edea50b0c2758630d9ac917630c992ed22bd22e4599a06937bfccd6487fa643fe4a8b932915ea5c488bd2ed325a8770ee91047c9cbb48af586cf0f264945a597626d9a0da4649e995e830aec1dd76c30da994aabc2657a5086f23ccf9386b06b50a2dfe06b93a3cff24ecf6183e916204ab509e5ea2845a8679dcc2990f65aa74264c29157b1e0ead)))))
(br 99
(br 140
(k 9 15 0x24caf294495aeb11ae3fd86a10a789853a85fe2c5ae2c5a285186284af898a77f91742daec10a5c5c5dc4c498d65dbfd7e2bc17d42ff08f1fea18b9a21fea12656aa565858982999a2850cb4c942b51820d7174cd0aa56b8d130c3c96a6086950b5c1e5625a94228596ff0d1498b329c64b450a42d1315727116ff508a11feb51627965a94ba16ab3182a7142c30b53054e27da313126529621fd4245cab2c50a22c85a856a1ac859fd82d70bb598b3166d1428b31a293116a15abfca5a1624d6a297174cc2ad62b56b8b516a8b16b0b53abcfb3d14b1ccbb6182fc9f52c4c67b0c959074ad16ff50893a942656629542ff6590b32c45e267fa8b4b20e5992565c9ca5b3d5e116b129497a4e61a2eb3296cf24a8b88f32e66f97a93d19ec33fc7fb2c184cf9aa7a41c59b3e8aaf5aab47f8bf578538fab114e42cfa996b85f9ae99284899fe44cff839f22c5ae7d5a841c4c57895619273fd133e9eaa713242d42284b53eb5d82bd12f6194b4adfe29cb327a0a19cc5e9b1324e29e5ec313d68942344a1838a11acbb5f93d2ed66ff13385b5eae09f38942c303d9834b388aa284ab34b5d7a4ac6b9ecab0ab8ba66851ae20e59cf416653a967a615a91714eff1679aa7ad791d2c6b88595717899fe44cff31ce42cd458b87b2ce4a959572757841e8a41d2393abc14e690d3075086959bfc508d212e6924f45388832844ca5caad717e1febf3194d1178984ba3e4e7fcf4e2a565895a96a10f9a5a0c2ceb695a5c3faac60844dfea131ce44b871165827ca7c45b2dea9d)
(br 133
(k 9 16 0x41c899073e55e68a3c83883a4c8ea854a8990720e67c4d5ea714a66868c9d133352649c93b34c344d422d713132ad0f24c9f30757acc3c9320c35298259cf5075097a0f6609673d0f24d5330757b5c509171a25aa2e2d60e9122e878e8bd2859a344294a32cd4317052aad422d527078989914b0d122a113289a8c41cca1830d5aa4c989ec2d4f6b357828522f9294b3142594ca9310d4c8992d55e2be2e7b0f926526bd6b89fc742842cad4798e93aa523a4750d4291d5a97a13197a7f3932d3aaf0ca2bc8515eb53d89d2d57ad70bd50b36aabf068c1ca490ebf2ce7e32c9fcac50a5e998b39f8b3a5c1d5e29297a67076184a5430712b50acc4fd42bf0a197b2d9a564d119e23d5ea717a1bd5e0deaf569a23e49f8e75950c1c4ad4252d2b57acc1073fa859a20ea120e9957b2e4e4e45e99b31292274f27c9021327cc94d149cbc6597a29caf3287c95f250b38693a5ea64ee264b55f9a3476bc149f89d2142157e9fc4c1824ea9caface7a56c9d4a2b44ea8586166852d4afb0412ab32c4a5142c10fa99a2e68a143ead6be5fcf42c4b3294c149c349d6b8afacc97a7e4bdae5fa4c6ba0e1fc8b4fd6645d335fa859a2d4599ae8514b20e9ead54e09f0718213d0a5acf5ae7d05296b476bc349d0c241cb39382ce8a6149ebe2cc8f11e53ad49da5ab46b8935f850a2c9359b355ec9)
(br 147
(br 100
(k 7 10 0x7facca70fe55b5ca10b5a5a564ad4e48c55c1daeaf14b5983ea2d4e5d8a715eb315ed73fcf42bd4e22c7b14253955ae9d10a4988b24c7f508692d4a15781ed5e599fcab6bb341567f2754229c2ccaa538ff4b4ad5ead)
(k 9 16 0x1a33f07ca74c17aa7c5e89d14ac17a8651e55a1dca7689667f09d569ea0feab0c14c83799e4fa2e0e29deb6b9489913ea5c1c244f24ec947c93f3048e4a43592653be4cf2e8793053f6b9a84fccf2d7074583ca2cab1ad829f8ea843048b538a74ccd16b8cd59943344a72cd762f4ad29c4e852ab4f29914ad1658bd2b4599ae9d09f538795989965cf449996d117a5396629c4e95a3ca65967f558b345c45d662b62633d33838949f33d0ff29e7ab32ba2a99a4e84e97aa734c1c28679334feadb5a2c668a74e9132cca73faac08b34b349d4084994e633e8cd2529d388489ff3d2b4f215d2bb073e933569e434a66cd3fb2d432311d335666b9a208b3063a3ea9c344fa66acd265e8ad1357c8cf27c489be53074ad42142ad17a8f1424993d2b4cd57acc5097a57a9c5694e599aeab14e59aee460fe8f1f26b123133073e51eaf0d647b448e8a56084f57860a4ca12be52a714a3e99a1a2a51a27d335264fcc14bc5699acf1fd420f6679267915a8ea64f90fa2b5324f0934c9f29d57acc1073fa2d425e87b2cc99c1d5ed7a58474b23ca944789957acc2667a3897623d263fcfc3c8ff4cc1c3d8f235cc6265294f4e2164508919e9e45095a993fc8d96b51a23e5ea0f933d228b1ea9d0f97a986c153955116579f4579ea9d132bd11e35a4a0bb1bcab48be457a6662ad1563d63a56b442be3799f374fc4c9f34b458af4fc7f55a860e19a539fea119a5695d49492ad696af09d5389c9e64a68bd5665547ccdc274bd4c8bd7cc944fa7e4955eab6b8c12bc2b6b27915e4ea64689423c860a9cb2acd32559589d2d4d12622be6694a72a113a4955a790ff4e8bd4744e8f27d918a2bfca58a7a2abe0e98a659705))
(br 154
(k 9 15 0x4f4838af44d664f596791139e9664f5ae226cb071284fed783844d66af1fecb56a642b626f902d4fe991763f9e63a2657a1a2f50e2ff19699196694e9070f24c498bfcd74cd447a9af251324762e1e455a660e1fc3f90749ad42a9823fa6483a9e26a115e6b8ad274b589be696bf1323c93e1a2f53f84caf443a266ba7d7e20e949f2f522ed707c984d652d4e1170767b0c359265397e45c9929cfe29d9e2749f8bd3f93e8b0feab3087f33c7ca9d0b1350850c4c7d0c344d42790a1899ae990a189be56b370f914299578a1107579e45e963658bf32c5bd573fc1d5e998e813a6f4caba2f445956af308bb67dbc5e93e1427f558bd5dcdc2ad5e5bd9613e5797ea70999e95a5f9fd43170bd5a979509565d9973f898d129c5dafc26576b305e54f1345a845a942cb7f8b50995a9ec5e8eeab1425ab2daf230e68b8a5c1d5e41d862d452cfe7d275ae24c6b29e26c9)
(k 9 14 0x12268aac17691539a2bf09d6090d35d2305156459963995b4dcc21973345d9aa11565245997e55bd6966587aab232dfea13087b2accb4b865ad4619eaad5d9e41eb175f8cd659236b855bd66e09165b342d59aaf196d71175f856cce0af583be45390520ad12b4a18390d16a9195783c7455a96af5f8bf16a1c57f4b1428b6b8ff17e4ce0b0711d578a12d5fe27ab56bc8d969908bb357e3366e274af1a259942ff15e598af568ab50b360e3344e8a1668ff3ed2daec90c33b87d2b57a7a81330d89ab44fc1cf55090734493116a12f42bd9a619176b929898d10f29f9842bc998bcf50733e3b4b5a829ce71d196508e6cd0a19887915a65a663aaf14e56856aac3355a8b509971313d5a8b53d996d791885166cd30c45c7b5994e3360eaf1163db5d923d50d05ea2dea2b61aa10b36199a6b9374a626b515e3e59a6b856b2c2dea7838669fd5a8b27e67845abccb9ead44f6de2b67eab89c8ce343)))))
(br 100
(k 8 11 0xafa5e3e2d48f59aec1074b93d41ea2bb1075dc9d66ff08fc5cee839072be91c5d3627452d1f271fd862347f1fe23e4be0e8d2964a4f49b8baed66af06093a1646557c5d7647d2530c55d2e5d8ab8ca8157c5d36145556ae1955e9b15e61be4468ff8b986b3a8883aec59abd3310757b0c4fe3e57c5e16bf08b5787d598b35a8b322d424cc59916afa185aa8c3fa76b324a7b1821fd6624b650ca470feb557a2cab9387f0770ff3d59a2c4ed1f9296a99a5c31a2e3b8935987d2847714a6099516af858af03f926b3938598f67d57c943e90a0b27557916b51499384f1955f1708babd022acc14a8af45ccd36d7)
(br 95
(k 8 12 0x304f92e4609f219635ad572971f25c8f92e49194aab32e2eaf0af8b892a2e7ccc43e4ee9d4887f8f92ccdf176086f18257c5cb55caec275764fcaf50982182bb18245d02af2c8af0912062ebb7c84993f3051a40aec5a8812ee2eaf5ca6c2ee2e28caf61ab217b3330c50c5cfe122c311a1fcbb488bb2ae3dabd03177c865ad449abc27caf8b86b5aaec45d7a244b57c8bb0af37ccc2bd771740a6d735127e2d55e2669f8813dabd421464bcfc998618b96aaf5c8c34bc5ad1cbb142286b6b3cfc5ecce0a24a6196b3b14645cb530d2ea124a5aa2e49440943171727cad4f6af0c31a5427c8af5caf6970b)
(k 9 14 0x4b8fe2e57707136d70971fe0e12e3fc9dfe0c14f9667f27a7ac9c99a2e9b6b85ca5ca330c9f8692e5294764e8b67a84469420d2a1659fe0a13fabc558b946aee0e0298b2af46ae493894accb912995abe0ea167826d2e46c1c2bc2e64e9f83b2c2ae4e2f4b12ac304af4fa8536d79983051ab30f94baf44d883a3566af09b4b8b946bd4284bb4f85cc9d2e0ab93a84509728d57b2c4d89389d4dabc13e3d502af3d82cce5294d9fd42d78bc8c33c5293d67b5c57a4e9f13e6b9276787f57acd42083a2e4ecf12741d9eaf12741c49e46b157b2c59851c9c91a6e7e1668399ea1458a527cb110b9ea0e8113e07b3fcf5422c5372357b5cb220ecb7c87f8cb47e0ebb35c4b88d5d849a3ebb10750a2e4ecf12342dae1668d12b41d666bd2d9eaf5cad493894a84b94b92712250a5d862c459b0465a04205164788d4fae5762e450b0c5d939083a5d1ab993acc272a110745ae64ecb7f849d42b316a3fc9192b59c9c59a5307509072532758b2c4f891c9d1620f0b1029b196598cb7f86f8f88b1f60e8d5dae55e22cc31395e95e20d072bd162bd86a10d22bc9130df2ad16224e5aa8c253073d64e8b0ff1872b34abd42b313f4b84fa3576136810a68d579374ad072ae7a95e83d0c7a895a85662baa183c9c83c2c95a6e2be0e2bc37c964e9b4584bc2c50a3f2720e1d48d59abd6ab96790b06f275824892941d421bc9333ca1c1d73270839a4acacc34abd420ee408fb273fd62154a32bc67a0e8b1162049357c2d7325172143292e60e116594dad5af05)))))
(br 102
(br 99
(k 9 17 0x16a44d070fe8f64abc505f24c5073e5564c51341c3fa3d92f51f6282f58296a0529e692fb14952926b54489313992a2e971493faac07f8e9e692fb5893d0135763fa167b49095ae93d2256a92a4c928a323e2e1e56945885a5c89a163fa2d5a27e6f1fd2af51235194a256b549abd92b30b324448af43eac60a28cbd7d8f50937c9f4b11ea589c55608b44d2444af4af5a8b3146599574922685a4c8388b9fd6625c794fd62f516a2968f5293aaf64b5c8b89c9f491a2e0a2749fa4c1c682915583ca943cab49f8919e42ccfd493faac4789d5593d274a523cf2b1116294f22f52e897d8932944592341cf29108f13d2a8a8955168108f9193d475f7495284092655093204a73f4ba256acb0cb8e86f988438deb330c318d237a2e7a42c8b3ec45d5c7d96acb1f63ed972513a65c75024fc61a7445e7a1fe4a3ee3a8b5e82bebb233ec5995622cab32e461fc577dc5c7dc2c91c1c7da163fe0f2513759a562cdf71d3c8ae9f70b1126795e83c9492c142ba8b35cb30b559cacfbab848d167d9a5971dac87aabb312260fb35d16631ae558af599fe2e22d2f2ba7f1f73f2be173d15e112b32b8b32acfe1bc599fcaf858ab83c959211da5a0a9bd5cb58f264d049508b2ac976b8cf246af598b325c479263fc8d9609f9ba468b32cab83d76520fecb2822ac24d6acb07faea2e4615c6b156599fdf7131ae25ca56594b5999232e4622c970c68f0d231a24529ac52956599fdf7171666582ca2cb59f95e24c691566586945c8eba48ea215c6b16652aa27f7dc7692246cb08f58bec7d8b50deab0b38295d91a2ca4bee2614a55966fb8b9fc899ae9587f33d3f9b84f6be2ceba7f2cb3f7dc2e72a1)
(br 124
(k 8 12 0x246b33d43d447a63054596a15b056183d51eb969c1c11ec95690720e2828d08d20682c9899418faed7222e7aa342068261c142148da0986c92d566af03eabc8b5c82bcdf410f257b0d5a0fe519bc8b30d66698af5054515ead11f2be0ab35ab3c599461265b0fa7b26d5e4b9ea0af24d1ab9558ab2bcf522e518459bc8b9fd661ea8b26d561bc89a2c28d1a3f89d4dc5c1268d274b648cfe7d57cf5922f424e7a5ca8c5c97aab7d83faccb9172af15e122bd2e45cabe827d04dabe9e2ccab2f43eabe268b04c4cab9518bd55bee0ad7)
(br 139
(k 8 11 0x35ae52e285865dbec4b8c95d9492924f57abb1fdf6b30fb5d9a614544becb52ed1ecb05e96ab33d57612e55c8d9624615a8148e6628a910ee81081a2a2576cb69a7c4c5a62e4a1898bb478a7b244c52332572d34d85ab25660a558ad428b3f2725ccc502d32665a8b97ac8d96af02fcfcb3a38cb26c65a2428c8ba383dd2c9b3fcfc52d424d8205425e9fd12b35a82ad465aa66af146102a12f5360b6a1599fc5e8579bd2a988aba48af2ae52f591844962a50a55a9621bd7a9b2ac8e85ba4a8df61667f28c3f83067afb518c14d957491665597345837a46b34dabc2bcc14d9462bca31425a54ba09fd6655bd592d7)
(k 9 15 0x4bbfcd3049ae5a6af0ad126b969b3c47424d715cad41e55a1164da044ba4d730567825d12102af25d73056589c905acc7da69f246564af35c50b3cff829921962e437b3cc97ac4c2eccb4b956192bb37c7c9ba3f1da08ab1fe499423fccf44a725cc142ee0ec9929f620e41e3e8519e9308b13d45b3ebea120e1fdaecb113af95f2b59e41c9b5c9254f592af5a825eb305172b53244394647d2eff1725a8b564abcab91d51816d72af1428b8288ed653928a24d168914b57ae56acf958ab19ea13245582d9bc8b0feb4c754264d043fcaf33d4264b0c64850b5c24d92af0cf32647079e86787f579e45919e6ba263ab5079284c18ebee92b320a659ae1a7074f423c9765c754222c5096a35caf24491b06273d0a145986284d77d833e47695ac769233c1f48b67a8430d820de458fecf50acc91b2c858b155a4607f9f9f44fd428b8289f99ea109b9fac56ad79c8415865aacc48cb54bb2c6591ed309730cb511d4bbed663ec8ead469a7d96ff0d320e8b508a10feb559b3c4b88e8ff4113665ccc85a3a8b50837a7f412828b8293f7d84b93f4d89b25d66671698ea2d6ad74489f25c828839bd1622e7ed71254b82f8d69148c9589b48c1516cf20e4b841cfb2b5788f107475169b67b4d72bd))))
(k 9 15 0x2c49f146953e48d0a75d85794258c5d9609b2055e53c5d733d132509622c48c956a19eb1c25c51abccf5caf431d423d4a14a90545cf90cb4f8cb63aac2bcc79fa463d59e13f6399f0b0fb29d43179ea54fa4f505468478cf4da8c65ac426e8f85935282f58fa5447937055e8b918aa717262abc0d2c3568af5cb3c28d8a58824d4ecf8ea7c7d8bb4f83793f3153862a6c98a9d5e0f2af1629f65c5c8288ecdd0b58885ac596216af0cb85ac4588f27d0af83c758a27f0b12985a0af50a733e5685abc42cf2cb56b1c1aca307d57c154e23c82a9c42d0553b3c3ea9eaf5cbe68a9120e5785da9c4cb149ab2d3e284628c54d93148d4eaf0bb7f8790fab1578890fa791fe91ac53ecb8b84c91245e32ff2bc26ccb7f84ab155f395e82f51f070c57aa9c11e42cef2b0811de0aa2c1d8a0b2bb12217681a2a543e98b0528d4eaf7c88f41c5ebec3d49ca457a4ac4aa0b0757b1441d5e23c94913077aab441c893e5ea4ad5ea71fe48891a0eaf3c885cc44d512ab4381f6baaf8293115f0726291ce562cb63a7420596284cb5395e23ead48c2332b53b3d3e5e8478d620a8f57ab44a60e24ca167849ac55ea710e8e9262be160fa47abe463fc4c8f6af83b2d8e0a16788711b0526d0757ae403ed1502af51851483d74fa9309b4acfaaf82a9df2b517a3ec50af5fe3ec7db145ea2e9b4f8b92f41225aa2d430711f5c9ea4f9f2414a35ea6d9e41c4f89f8ebec8e8ab838a37db158e33d1f47424c9ca859e630638e91f9aa7c9ea6a648853781bd358ea142ea853f1712a465468283b9ea6f27c24542464facf9ebe41dc9310b6793ea19e836a4e0a1432916a25543498e867a85860c62736b67c2d1d7ab1d4ec1))))))))
(br 124
(br 123
(br 107
(br 130
(k 9 15 0x16118a4a572c118a142c54e850c545cc855e3f47ea849e893205fab931582a71fa6099a284c59c862a742058a5c8fd50abcc18ad3d41016e7aa2c8d82d11fa16548ae59a142c33341bdfaaf938b924ec39082fe5ad191cc4568cd5584acf531579455c88b3443355a5c95e6f0b94893a34582939486099a9b18eab1735d09da7d82d191898a8493ab4b990c1c60848b34c1a88c10b92459a29d829385885cb4a5a72c113985b36570d1a2648285365d24ec9619722858a2e462a9c2e4ba1493ba844890ab964b0c4dc955f895cf572d17e8648f2a10e25e992910c99e8a7568915c94162c54a0c845c992256b94c864a433b12e37cad4efd57861c84509228a8c37ecf4619fb310fd9ea8249e62c54e81ec9b14f1514efd9ea8415e539c6a30d1320df274554ec524e6291a256a730dfab90a724e62a8c53a6eba11aa312ea7a884ba9cb97eb458224eb92a22ad222e6827d09b8693112232cff51568fd5ca659b1f062abd0218aa3216c75090b0a14eb0c3e9424e863a8616bf0a14eaf52231c41cbf28cc750a742853a1c4de2b4710e241c9b50a757a50c3a8714ea6c3092e1bc9381c2d7e52c7340c81837ab4d1a5c2d8e91968af2b4bd1b43094d3aa445e97e1c456b0e4e093d1cd248a8450b0cbf4d92f15a6197a5fcec5fd0c23d7f4785a764325)
(br 100
(k 9 15 0xad20c314ad3dabca30ad3155ecb0f665b0e6a17ea12b456b0cd196c7c5499a344c39695e4cc4e89d2a55aa70fe5fb0e422ad214b6570b1515499a0c554552608ab66c7c304cd3e9a3239a8142af152ab8f9bc8fb0c5f898a755ad19682bcab3ecf4b915e49ca9559973310b4e84ea54ad54b0e43071525189d2a49ab3437bf55613a1edfaa128c31463a85faab5f89e9277ea84b92727eb155e51457ce49ec8427b270df2b57a3efd538147398fcd44e8a9276733105fbf5425c95a42cfd24f419ec858627453849a742766aa35fce453895afd46fd68c4c958a74691f4adfa3355a2831f4ad720a361a831f14f2b628b90af89a2c22ebe4bc91abe5615e638fa9c938519dc638fb0e7b150af29c5595257b348595262ce4688a9a08a9ab89ca9e76505963054157bf65618a54ce449956cd152409394dd2215e7d30ca7608974e5a2fd8f853aa409724c9a1fd2b3a9c5534107554861aa4ab2bc95a9ce22aca744a4417e8d3f546d196857d4e47d86913042aca71163babc54b2e5e2443ba8c518eea98fd062b0d)
(br 95
(k 9 14 0x2466a26c4ecd67695c942b66a23448cd4a395868a74cd3046892d9ea449ec844c8274919ad6d864b5a2a34dc7caea62304cd9a8a14c65a25a910a19ab0462a76820939ab049aa5a9d688504d19ab04cd13a6689930d2268cb63e26c4d8bd62a744e850a75372d929430ad286b255cd43049d5092a2764a9b90c1c282932829b9d99a9689ba5a9112268bf46889b136d19b96ba0b044c8bda6e82cd8f84da444ee6e5c8c517268a36dac1136cd15e2be8226252d82952e460cdd32093b6a8cb968bf6570d09d1c656106869495089d28d8a235731fa082e49da0c7d86079295226b0a191aac4e8bd48891275429b1213894263d0c26d5e274a331d42c592c54528c133468b1d263446098515315461a2fd2728a98a345faa395813aa19a8a17ea4ca31262858e48881135a5a4d3a51c941fa936089a9fa934e8c53f546d10c551b0cb64e5210c5a0c544c8c35092b68bf4509221fa9122a7ea8682484fd4cabc315463f5420fd5098b5d4c93908d9da3ea515d9a9faa168b04a0b34f6123254c4a509d4c9422bca124d2222a911428fa74cd38cd4508c72862ac515d9a98607d50cd49b9bc98a4e82fd55c4c7e98e66861a74cd227291421dd03035a94a149956c74882bd0649a04913445583eb1d0341d26a14ec969631c9ccac13ad1499393f54281ca455a722f450ce5034ec966e5ac3898e4e849956529c452a5455926ad488631269d07924526c750c942864a98b0c528930419264aa54eb465b0b)
(br 85
(k 9 14 0x5e98666c9c98aa454b1429e62fd18a484a961cd453e5633451aa63e3f4cd12665aa6620195871fa8aa41446554936cd3f5230d18e27945928cb2f51e21a7eae4cd24ac717224ab95492563b2c4e58e252c77ea84df0b19a5e9312a58626ca990861a74c70a15e98663aa64a15a31d43258a92523c61850c958e6f0a192abe162244cd8e669c4669533101c4c2af658af1527eaa66f5e8a92667114f0b6391f27c8fa94afa9e8f9bd869186cb430d3a2633354849a44c70932f5222f4c54ed164a26a54a4f25152b99086198a24d73272b29a8b931492a7a5ca44a3b5c7e2a3148faa43163e0919ec9d251725e98a22cbd3153a54d66be6f0af2a45cb343795ebd938af7ea4c6693f638a128c8fa744eaa5862148fa74a962cd62625a850a35cc545793631cc39aa445e889b1d3248bf4639225cb34224c231ce2112c731428e3ec39a8611468f06114c5738abd260e232cbd30895a3f5145572912be2f65efd1064cc8aa532f3898a44b1cdea986d045e98e235416686397b25548989429d2a58a484a9093a865a908a0c9552bd26254b1427e66cd09dae99a1f4613351a495522a58ac78385c98b1f18ea713631cb954941146a162c962b23)
(k 9 17 0x2570b41d1f98a4230932264a7488529330d388cd10b54cc44c5532124a1ac934c94e9156b2c5492a0de4ca455a0a74d9971f43512bd131548e22164c61a4c60ea94a91542d0743512c314a41d7ad10c14d9964f4548c730d3b2590863c94c103d8fe49af45eaa44eb1e4b3918e1829b93bf6163052108b568c32b64229627cf73d3452b60cd44c8b9458609ec6298ecb22d4e2f4c168bf6262b32505193a9b6185287f15a9137abd971f0de24a9b09b92aa57a22c5ea6c13b254d86f65aa58619f3557854b2d8f07054b2c51b0e3e0fe48af426d46c328654b1e4b151313789b0914799e5d24d7a4947ecc49d048c953154b3d8627a81c943794e4ccad5e0af2e861d64de29d4a49c946194e5495f3163c2e5aa107b0f6af18aa318a13948c957a2666289d50cd5829b8f868af4a93341acde4c82da3441cd5a2c1142418f6c7092cad1a09a9f5826696d062f4cd314f6af1326292548492952a15e899cf4c526a90a85829b8382bc2be733162a745ca44a915ecd15e2bd32c1146051cd4b64d4d69f60b44518c52f5211a2c12d815e4fcf6ba4acaecf54e68b04f6a1898a314262abc2f5425c89b28d8b1f0a1304b9142c58f8a130446ae4c595a9c4d95226d4215e30a858e2a5722e45787b26cfe63946a162c962b23)))))
(br 104
(br 97
(k 9 13 0x434316266594f0f13d52b244361e02a9dd039bc2d7e2173d1421fe3e65c359220a9b1f482af68a9105089786a6e6e13b81c2c4dc357e236adcd4a8842c1448aa303aca6c3f89b8dc9e3e41c6490b5090aa76381229b37c148384da8c3894e4da463e9711f53b25772d23613250c37d6d4f48a9c53a865a2fc28d42c98988da9c53a6ca114f0f0ba4c4df052364e535adafc0d6a748b244ec4acb45c8df054b83b93d0ca7753a4592bb8fbf4928262fd50c4c285fb1f878a198b2540c4d98a9a9fb1f09128e4a44e6a47d317ea857e0c59c9fa3f543130a762853c3e6a29dfb1f648bf22e33ca72fe16a1071a18a19385097f3185c1c2962ea186153e6a564a9cc5fa2069b93c7e5a9d21607b4ec4e6a14f0b26e1a4ec4a676a741c9a8a194c4c8693d2766a143357ec7e1e4340fd9ec9cde13e5094e1425d215373dacc7e0ac1)
(br 137
(k 9 14 0x5142b47da59367f13757e8a87a9c24e86a6aa36086097aa38782b5225751b3ecd40faa193d042b435a1c3f9f66b4b0be1f4f624cd64a4851293ed2d069f14210b3528b293ea8d6acf051c3c4a61a7e90f48e6aa1608a12142350a8b035d2e5292a162143ed74418cf3589f33d5d3ed2e6a1f5fa9314b92a52cb5ab1c47d4e05e9ad23450915153635b045e531a2bf53e10f351fa27c4e9dca74891f09d3b94e8fcd50e8d87821e8d358a0a8a8d37a9ca2a9687a1c14e8d9290b869fab90de26b5f4f89f91a6d6a10f4397c7e9dc3b88fcd4a2b143bbf50e9d08da291f4e9355a87732c4d53d4e5231f7ea9d92bb0a76586126d4625224ccb98a3576177431967f05b5da6c52d265d83d51c2e720b65d9694dd0c4997a50c2c2964ac507d4989326d4243c9128e3f3528627626d77434997b454e945145576872524a9492513729aec344988694a18c613ea4e960f29b5d89b03ca4c9e20c9187b5b69693309f6bb355a9430a1a5c2c31418546296935a9f6760f63f8c239a349d09d9c9f5424e4528a33ed763f3509ad2d4149862ce53d4d4574fb29508930f6505265da34c52829b8fc35820bb8fcf43991f5d84f13a7312650984fa24c8d9cd4b23ebb48cd413246af4a1519762748f89950a8cfa284525428fa8c3263ebb48ce44991f1221f4c2a151855d26a14e89309f48d043b99655d268d5dcc5fabf)
(k 9 15 0x16b0714e12a56c0c52606b5324a6ab24a84096b37d349eb254f058f84fa9c0933ba06ad27e5a970aa4695a2354f0514ec90a5a3e4a2f4be53ad60ebb1055e905609961598180de43d665b035a89516a60a9c4aa4a9182c7c8f91f23f2d4b88fa441335153922fd82cc5762842563ebb142505054b5769125a499393f5429d5fa6c1b41b4f6614356a2d43244287b30ad6770d538c10be2a28d9687b1ae522364ab583825a4f8592d87897abb29087a9c8f969843488f30d461ab56589ec7c5a93a16b5d9483f91ab51269d96c1c2874546a5a2068d2872d4e95f11b0725a1ac8357ed30b5ac942347f96846846d452e0fa358bea31ecc26909bd452e20e9628cc27f5a92b4a494a0c36a1ea708d0fe970775192661a8cdd830d0cb3251a14739858a2b2441cfe4d8419365b24e172d4ecc57ea5091a0e8d5d88f9273124e24c4f90f0f15393949534a7266af059891f4c61abb7e8878fd82c7c87c34cf0469fb3d8f91742d0341d1f94848a4c4d86d46cee1abf6090b10e47c0c26ca79dc344a52546892a3e4f071055064e2770da89fb1f23e12681a3e8d948930a5d455d94cee1a4350342c49849a6e068d92afc8390711b0342e4a034d44fd49cee1acf145949298689742caea8a9b92b2d6ab9)))
(br 101
(br 137
(k 9 15 0x2954efd0c35761a2e5faa91862627f668539327f0cd9fa9e6f63833492a435f548c70fe63aa58a4c448d7caf7e9bc2633f7ea4c2629906f2bd0aa12458e2bc910fec3548a90fa91186379c59b35a0aac334c35489113d9a9fa950919aa42ad3155e122ad08f5c93245aa448a420fa569ee620fb471743ea048698a5c8a9989be82af18e5795215a6f48a9d1a1dc1c4919ab34334fd9893261aa4264912266a7e98ac7559350859ac8415b3545c544d4c645bf415b35909353162a29dfac717241d5e21a9153856abd1622d86a950c3c3093542e7211a61908a092250cd62a0c6a17e82967aa12b41fd0b50c542ab2114f3150bf492a621ce421428d42e7226b410fe85c962a916384a95a136469b5732106f1dd1a21a9b1728da0a44fd5d83c913352569aa042b5328b8ab61a442052a24d35559734108d26e2e224916189aa644d522ab2e6833166afc17f318b8909b4fd27a8688d98a454e0855098b39122a0c541233d8588ba833d46c84489721d4552148122d424f52b62bf55e4853121a9123c3f50d5088b1417ea3d8a22d5aaf54b2492856ca49a94b94c344681fcb21fcd6adb4c95225147d15e4d9154888726ccd22a9132895a9c9b1fcab3ec345153654ae6824a42a69725056d2ed3351539abf44d4fe878fd12216c37a1cfa7fa0c554206134bf48a929aaab47e8a93f6aab90c2454a9a0c9642b5)
(br 134
(k 9 16 0x9bc3c48c942a697548811856a25b530ca4dd4264aa454cfe30ad5231f1530fe7733d2e43ca708b87b3d4247d921027f0814b97e6114240b3d6a12e7116a9122a96a84455054b4e24952d4552b508186e2a8cb50f48d1c9685451b0f4b43fad5222d53d234cf50cd45450f549fa564568b2919684acfb515aa045481d682a9388b5505021fcfd0c246aa54222a710c6a148b255e2fcb52a4325fa1530f34ea27116a43c69cad2d2d6a2810bf2c95a2728d21e6496afd17ed3b888d12d456f2651a671a8a443148a9855e4e4b8c553d22a616382fcc6615aa854a4a54154424cc9a09511274187c5461a66fd0a934e527e8a15062a1172914140c7ca0caea2b55ccec12a4dd8d5226d721565a88fa0ae45c937a0aa4c22a42c71f4b556829a7510ab26d7224d6306f97a3e95d6553413890f4152b07f4d4fd578b95a83a9c495ae5534116a2d6828b85acee5751408c32a4ad0975495b0f11f619294bc4daa287c7ec6ab1722e6668bb4c2a2ad3f9360d6aba090b26c4a4accb55a7f61a2ebf14b45692a093529443ae6a25051f0c62b58f29b182cc548fd26b2b548b344c92b50857a6457a865a10f34e7aa127ac917e26c14e9552afda626c294e3510fe51cc93a95f14b4730c2d5e45d0f5dcb52209b508c364b14698c387887c5d1a2b60b5104da866e26da641cad29446942af30e1e11ec564d740c226cad07176ad5783aa7ead618cf4dcb55217f3750430c8d548b92bcc3186bf50899abcc396c3ca08b96997e57cadfa1a71709b3f499559721dc3aaacd354d0443d4a2fd5a0e23fa5c1854aab0c2bf4c8bf14a63aac859363fab5222acd315b0f54cb42b4ab4c9722b47154c159b31)
(k 9 16 0x15d98aa4b54b45550598b345c8b95a8b915aaecc552153316685299b55186a11a6564508c3a394a64ced533196c3c286aa2e68a4f47d17654ab4308619bd74678a3cb45450a554c2555530557ccc13461142cf54b0e632122a29ca98796a4547e8853f67b0f121408ad10254a86b2242a164c155e1f4991297e90f5062ab516a4a5fa43c54d062b4f5c8968409232d3255a50cd412a31cf542fd12a27afd50b144d9fa1fd5a10e4bbf572b52b2192a721e37906af5686f106af21e829fd8a22572a96190f08545d9218e1e82c84568632550a45d232d18a284c60de53a060afd24243d2d489fabb037abc90aa2c364a5a0de2254b2d14f9695ac98b844a3446d352d2b61e534ad09b30d5b510bb5693661cb60a30d4f06f5ca24a78895c9360de9b61c15faa998840afc43ec21570343e8295082a06c255515414a907f2d65a82a06a2ad0a98784bd062a136136a79bd534182ae40a948a5452aacbf8b85795763172fd1125686f5caa41d8a0abcc68d878ad2e44b86f5c8a99bd5aa982cc59b1f1525a890b4cb512d48830cb45d8c35f90afe162445a8d32fd8ea18a850cb40a918481ac94aa196c2c54a42509212d4a9315030511f488fa6290b295431510248848afcafa1640ad4fa62d155e34c2ec6169c844688d42e425062a42c5fc5d2169a44416660db418a830c1642a911a56aba0d343c5d0ba2846d062a2168acee42b55c88107f81a1691284c5091558b94860a1bcaf10796a661ec8190b3d42a91024894225c4b936bf5c841d16a912218d430b67ad58634cb91a68b88ba16b946846c2e72908d345c1855e51c56d7d770b96a44534ad9090b172d3ae91742d070754da84268eaad0c7529868996aa66325)))
(br 98
(br 137
(k 9 14 0xc32fd460aa4daec4087d8aafd3a43cc35482a5862e5770f08f5db245c8c94d58663aad0a11e918c32a4b937aac0fb155193abf5e8b9037c557241d030f08238972ab07d5153abf115469794f4a2a053a1c44154b255f4115e87861a255664820c7326c37aed7eaf11f448bf14eaf40ce418c81578bf29c53abe72c94e95d15d8f95d57aacc954854b0caf0c337a4630e3e57aacbf7ecc44d61e262a343d9e4d52563887abc4361e43d9ea90cf2bca327b0f6193510228cc7255fa745593d2fd5e52b1e722bc2ae82a343ccf07f318811fd3a07f2a98d46bf02ad064a22cab29646c78a94119293cf487a4f3921f311326195e13655987394c53abf24629cbf98b1dfaa10af638a09f4a718e57a0cbb87891b1d4229c9a88391b1d5626a990f640a9c3488bce54a455393ec7c1fd321fa7b1fd4aa10a54a863c551746abd7ec1)
(k 9 15 0x3f44dd42285a6a910f2ec143153054ed30d350982bf9da946489ba7a5624a3ca84813f4c15fabc2855260905325761472b1fa8aa3ca8a2a285fa60a6c4d9519590f3b8c12a5422832b42a9da6b91a628d421a687a9cbf8a85fcc5fa284698bd82899b3d429b1a66487ea1f4f50a9d52c303f6629d22ac1528c104098ca553a4b151927ecc55e060d04de98c14bf28243c8aafd0210540a6c952358211a4ea9d9248cc94141bc4eb254f0f3f662af17e22a7ea9d9211aa714f3187a944c4434df4155829ea764d4436953418a90f4158213305325fab95d9412842854f0f3245057e87853a059243d429d09cc35464341475986d05560a19cc35925042b44d9066d98d460a4ec5dcc49aa7614b514e6368387aa428d42157591927f1595f8b964a8e821411733d519844f54151a860a20cbb1073b87c54277318789d27a9ca859228450cf426d533182bf5871f0799285e95f25a0848d7eaf988c349cb914a21ec38f88f95f612864f35156698af0d634d37acb0c69ae47f31d43250715789d8f9a60d643b0d9230cc750cc449e6a4ec55992af1871f98830d571f86d455215e34cbb5ccf408da2c8d5e34e4f354358307))
(br 95
(br 137
(br 126
(k 8 15 0x30491578c38f891306929518223f3d918c195893254499f4399762ecc3550991f51f519761768d57cf642b90cd5e8bd309354e49ca577115f4de360c244af4af95d052252457e933514d505272b15345e7a46e6b1f60c3429d1209f48d052628cbb0775da9c6693ac38f9411234684e94682992e55f3126a9892b2574123e2ac518a3319ec9f30c91c0cd4156c71861f6baa39e84a9267d31c1f526b5aac844e87d51cc4c24ac4894e09f8de04fb3527aaa93da0c843093a2754f31398911323193d1852a7d0ea264c2c30a3858309f556c70919fe7a2683dc8c733aabc8b98698a7672139529935324295d1c4894a3ecd44f6bb2309f488ab18c4ea42771569f3ed062aa1)
(br 133
(k 7 11 0xcd27b212ba6682461aa1143319ccdc5e98e1b45768e615797617250c856a15f3166d540ad30cb586a442bc933e85a95d3ea4e1ac11824e98e45cc3488ae98d6aa1948c727411aaf3e8935e98e3ba44488934e8c7126635aa864a514929869d336634b)
(br 154
(k 9 14 0x17691156cd14e28cfac1121519764e8a32ed2230d9a4347d608a32ec495769111e26ca33ea629d07f56b3453b04484fa56a1ab534cec488a33e8336c2ae9e456da53221ac153848ab460c356a098d04fa9d2d498b343eb24435313ea46ca22a9114b21b1548ad43e8ad4c96acd12a454fac1a4a4c18642204915062a29452c848a8ad90a457628c9115656c543e931282914a95b214e848c543095b215a91517655c3c61cc426557410c2b52622ecaba0a459a2949b1226522a7d14e9560c7c48413b5d9089966cc4fa20450532cd11540ad4454fa9116a283153eb061a10298a74489414ec8498a82cd1320fd4ec14a8cd0e21fd23150a73995b8a88d5dc855aaf0a33e95a1cc1861b39488932ac539cc57ce53a13aa70aa4e89d98cc7ae9f5821fc2bc7d30c7b319856a1865524486a362355616a9f4de0426cc32a8af304b55298c1567f3b85b292ab638a32d4ae9865b26cc64f9f62aa1)
(k 9 13 0x182669dc33662af28c90848a862a28582122bd5a886a7b1522b2507d0c248a867b214c55e15f31669ec8aa423366249430c8466cc54aab13d908a0c5415a912e430a967b218f8af12a45ceecd0ee57c8662bb10d668cd44857912cd98915334e21762ee634509d4de6286ce498a1acd4552247d5528e8da2a94c35821824ece44e96b15508c1263451418d8af98b344c53a172af47cbd13aa13982355f312829ec7d77210912be1a504bdcf63e48440c945a93a60a466327d4315afa6c30427ad4cd498e6454908938aa7449b0498b3424b3b2d54a618a1304cd14ac72d5267f2d8a114a56b345e891122892b4a13fad4f62431f2f49ca2aa124247c5b434a19c9213984fc7ca18ab0424c48af4a113e5b8aad42d9225a8b5498915eb35361cc47881378f64fc7c9289d244de15a92a454e77056a464a4856a93045521afa9c2454f493b83d8de0ad48a9cee2e53f1514b218f890c9526710912d42e503218f891264305214fd04b549a6d7743))))
(br 134
(k 9 15 0xfd13685829cee8d5d8932bcbb7ea442049b5095e1a68598526b50bb26e3e958831f41f52641984732448f95e6d94b044955e0c2a10895390214e929fd42a50c2b98a89929ca094e2864aaf034ee2a53085f20d3228c9b2ec69976a553cb45dae2648b8c9496a9e164d82847d166368fabcff154881ec933e8b2910f6a12a2544d23fa04244a16989757551053a26a261349291432d13730d4448943153fa94948a15062a1a66125681a8ae56a2544d906b514226c7f48a9c29e6a4093542d26649f436a2a1948aa85324a5155a81dccb51193394554ea523e28351456561b50b34c4c96a8d94ae5833b1424ed46294b9204a1699fa0834c831ca43fc7c4b93731cb4bd449844dcc23e818e6e6144a849d897859a617cfe815a82965a5e942d31fa85abc9b9159287ec6d0b0d3308a5284894bcde5a107532d49b25afd8fd6429946358af418a33b9363f8a54952d69ced22c30a18b95f2250b928308e6a52caa889e34ce61a685a94c38121664aec528a64c9538b88bb4cbb538698fea561a5e5a15e12b2d61a440c2a59689b4992b57a648d92657ae45797229c8da16c3488c330a85fb3112a47d3b4c97226e4dd4a4fa244c8935aae45c87f2e53234cfd4ad04c22540eea53f82db0c529852a890de1854a1567f3b83a9fc6149830a555e992e66225c9f10631a645c8935a94c528932a2975a9a44c4b634e1e9511747d6a9b84dc7d174a9fd022e46192630d56390ab8f9265ebf420c61a554a1867724d5a559fc2565b4f8930c34acb54ad317226e9f2565a2d4b94988fa37494dc96a829511ba0ae57a9b4889123695095579f4559721371f2bd2b171378d83f936af24e5226d058f84dc7c5ca4c2edfa3f93685abe9e18c2697248a6c7f9da6582cd)
(k 8 12 0x142c12d46096b291425396b2d1454896b2513d608a15a8a19680c28f389432d92955265411221c47d85c968aaf1419490b17ad32364a2ecaf90814f059e91a4a4fb456084dc9442cd30c136a6e529086d216699f64b455aae45d95d2ed5e4f545073528ad5dcb457a5b4115e908612bc9b96c952213b2b28996c944945da9e5a50a6c28f25859214dabd3b311420a169cb52215950cb496cc48f881a454298903206711f531a2c953a47c24481a2c956a0fa34ce3252e42e52e48850c953b5915e26c9fc2d3b3190b0c0ad9d86f57c8d1f9a8a2a54a2a0ab91735d948952b65a25aaf988812e56a4c44c49185ca42ace24dc7d86cd)))
(br 92
(br 131
(k 8 12 0x55a1f3d10b50a1e43e3f0d21b050978589f4dad49090f989419285d8294121e43e772947e1aa92428685ea2d0d5488d2a4435528b87820e167d24f2121a4da42a9093cad264d89b61b044d90d45b360a27c57a16830b624e5b469529324242c8d2a64a5461a8b5ab3c2a445a35262434326c9e952ab08f4c92153a4a8d918a912145898c854e8d878a911f9ea1ac11314cb3446c860a14f216483696d488c3294844f903479218fc9418526928a0d463f0d5aaec3064e919232baa910acd9894513136d7442a8e49d34285833d10f3ba06cd9481be9e2854a0ab26cde53b04b549ca61a2f4a908f81942b59287d2af3d2ba9ea8492a7b030309f52e27b2747af642d3)
(k 9 13 0x52487cec82a6c4150a3255e16a468c9234ef3b11a3269eaf87a9c8281ad6b512772911a29dfb3d87816b51a7a342acb5a7aa45aa6e831f1520c19ba849bad45a983054d860cdd0532429efd29ea99dc3d4e182282489bd6a9b0aca6d15a084dad6a2a927a4f592fd8fb0c6084db040bd37a6e66cd82a1e2768f10b15f5141cad6acf12e6789bcec335574f4787ecc445489978891de1f3b2a25a849ca5824a5fa4a52f21f3b8ad3d4e28250c5498a769b893a78a992ccc37a6221c6fa7c5d361fa66cc4a887ea84999fa93b28ab10a54a9eaf4f22a17ca70439b54ea096a8f16acfa8cee56d32824593247d3e1169b0de77579453f43795f21538af091484ee8b12147a645062a4f642516624c5faa787829e62fd1314f64e23f3d7ec8c24c9891eaf0cd37c7e4f415592524e92d8486893a3d26234a926e3f4129a7e8fdb091f4d95b215a8b533486857d4e8d19a9ec9e8315053cf51b2127a4f642fd648a910d4fb042ecfd0bda0aa4deab10d143155485dcf450cc5fb0f24249e2a28dfac9049529a7a84de3f61e0d6a90ba9b3f63e20c9b136a14fad586484a9142334af41c3c5d93e297273f5262421212d8c3272a68293478af42cfd41ad59f13))
(k 8 13 0x2a490abccd19a142835795124b272431349ad44594e1ce629090b4b4a91525a90d41d44a58419ed5331578a12a442ce654c862611642c7f55a44559494f647510af419921dd573166b1c15f0f5499a9088787157a34ab4885285f495222464e244c798cb428f2598c84558714bb35322a41de46878774b956915389b226913356abb0bb388c75089392785abc3caee4241440d8e43c53aad772d488a12164dcc45652714331388a14dc853a13f271424fa6d6a11f38d44828cf1c49b96a44829562bd9331669030cf27cd641cb4909512b32137c14948418d669a8a430f32494aaa15e69244244c796d664aa10859be0a0e645cb5421dd0b64cc552c3)))))))
(br 99
(br 122
(br 144
(k 8 13 0x35cbf2a4a0a84568d345d7e1c4c35492734d1726a69b0d42107370de4b90655c1c1168f9b9270d6d312734d165d83a84508838c91746556d799a742a49d32e322a465c666e32d272be3064f3782835a8505152cb26a93aac65b4e0e44c56cdc4de4e69a842b60a19737969a6a994855c9c244c126aa19b933698508a1a0aacd393c1c578ab2fea293c5c4eebe3066a938a11969da44c169c3e7aa720e89883aad05093aace256d1b0f5390745c14b43544e25451b0f658ad1079a84ec5e867124a4c437d0e2e21f3153a357e2268f24ab320a87a9c82a1ecb54aec82a1e43d19418b324449d1934cd6c1538792749ba0e8994e91568a711989a4a41d132271934d865b26e898d3928c134d4e17a79215866b013d2eb0e1e839b8d350c4f9372ec9c2e95f4b83a2d42cf)
(br 135
(br 98
(k 8 12 0x8114ed115e23657c4d4ea126a186621138cd045994e5fcc5020f335688614c4418fb9bcd445cfb5f96613c8549d4e81083504a79ab46a215e505662d689c154e811f622cfb8985d11e6953a848d96589b46729d09d50a8a14ea19c84dd338cd2c8ccbd05a88a341456d0665c5c24d465460aa798aa429c4cd0653aa429d267da6844e8b194e420ca79797e2848389cd53a142157134e94b279e94b10643ce421c8ba888b9ca9429d2643aa43790e44c874f88b504a749a161ac1)
(k 9 15 0x244a0a630726a54a32832329694166bec3eeb641cfb419394b66ea103ece33555b44466b66595b3589c9594352d5486b698a98cd6c48839d655260bed461235112d5092d608a7cb50da88652347527662a91520d74f10b0d60a62d326e2a24293aab98c9e0a234d30af34e72a124e4b51a06b96a95a6911514e51a2847da3444ca538aae4e0d67da04a149da69d0619f73969834cd6ab4ecfb93b067aa70792b65a4b453cc45994f514e865cb459c9c65cc59a2cca76481c65a29c5f9c5139aa75a20fb68a261933d53c9c688a52b5962744ea5b3d29e9e9a22fd0528e635153a345066a29cbf3366224e346873d9682959614a8d3254f3d1439691729e62bfa89c52223696a446590553cc4599056584ed4749e630553d4552bb0e20cd9889d68d6d662b72d176204916695b4ecc460a5a4c53ad15f8cd156274a943cb4244c1344a1968225460e689559672dad97c2fccd9884d53abf8c8752253d3344893a5dafe5a717d844cb417c895188955b443366296ab45e9520914ed4444cb55a8f13a2ac96a75a2bf9b8911a24e5429d3043995b4dc4e983192ecbc2ce30cc1b59ae6e13b310e72d26339ad8c30e7334ec13b314b4d2244813268a60c9df6a3039cb6b60db2d24e1f4b9a1587399bc1415f394083d8fa976092d4e496cf4ae9764ee733148afd4e03ca254a68cb450c539a23aafc1ae668b9f668cf65a910d68b8d353a0aa907d92646aa6622b4ab48b35970b1f68994612d839f64652789b05423ec619f72d1133ec939be8220cfb4086f3ed22cd5688987996a84688234fb668f281344be466261a28d2271941a75660ba518c335cb456a441125098cd15183e96650c9e0a89a7442c5550ad3968978c89e9f435916a193b054ecf))
(br 141
(k 9 14 0x143050a14e8615488b1f5822ada2c50d194845b04d162c4c544a182951244a1226d1948336a271129378fea8a444eb457628494919a8a729d040a1ea2a9156518a54fb058afb08530692928cd274be19b31345764158a45d5e3350524c10ea9295f664aec4a5397da0ac5a78a1344c51a30b97acc6190b9395e13950cde2628f251471426f94d3c9ca32152c311a54d3ea21ecc385860ce58b3782869a5aa50af1a6a59ca8446457c14d34092d68894a263e95f3950a74649a628485c365a292d342d514a60a9126618a25c8da892eaa28493948a18992d21ad341482ca5134888d0de93024e52a8d3e0a8318ad357aa482a320ba359475b4de1628452aac868fa52b4d8ac197a9c9a846a75a23349d1f6688be29e3fcb54e3ed3138a46a22627da6a69a442ed31346a28c9a69d3365210d21aa5aea4435b0429d224eb453f24a192cd9889125ca727466d6e5b170aea9c4eb46764950f378588cd4539284989134de72d126e8684eb466a2849d9cb058abf)
(k 9 14 0x142489832f53c342fd42415522444bd2250ccccf92c1c1ae0e28df641d3715223d0d48839abd4260cbd4e244a9658529f612ea553a444a54e12f9ca9d3aa13057f0b20e24b0718247bee160c151a32fb15260c1d8a27b07182978cf3ed470b04895260c2e0e30439a3c9f7dc154e0972acc998c1c6489155c4c44d764b43fcc616fb0ad0e2ab0e2af85b5c85855d0626b366c9c122bf32da213ad19b882b5c479a337938d31a69d1a6a90a167cb46b9450509a29d286915f9972d97817f3950b4c1e5423a854a3d132d0a16b84e5a26d5fa766f0b9285997e810836b86130e6e4dd3340d444784e97a836b996928d761aa46b94213aa1928b309d50b5d872d0d72fe166793362b06321522fd3b0b09d3357f2908f314c11ae9da59513057f1905fd6cd62ccf6284b3558b319250b5c488ab44b2c3a93a65afe1612ecb0a8d3d22bf5dcb62f03))))
(br 107
(br 138
(br 140
(k 9 14 0x2269d09221cbfa89c45585597f515293b40d3a6112622d66578af538a7484715295a1445594e614eb248989d25f51308cb25aa89ac8714129d5f13388579c4ad15656a7642a914e2774f15ac30d651a16a715256beea20fa34b1442a94ad4585fa4c2b592418a79f4fb5fcec61a66a7c0d3a1062d9f427506a70833089d1265b3ed2c9794b89a2c92a670b57a04618a7c9d2f4581bd5e7f14aa7428ac946494a797cb41965d53abd5227b234cc53cbc14ea52e8a54692f7e8fa8b092d1ca7cd541468a5226659fc9d996a79eabcc228eabc4c92d3c2f69da965da398617f477d88b21cbfa7db4b6845974a3538c33ee266929e2bd4628c932ad7e7d4ea849392f25f1345841cbc24d7e57c4cfa09dafd26285067d20a97a2e9e1467d1162a4d6839987d1067f6192f44c499424bd2e27c3ecbd073b06f25d3397c2d4e0fea510a284fea70a193a7ca32fdf6c1)
(k 9 17 0x12755d3b4127e5f87f1fa93a46a730c65a5e2ae4f419ea845398628497a2d3f08b93abe82ad0652b5426082754260c154e30440c149e8aaa127eab156bfa0b1432c48d1abd308652172d15653b25220bd4487f5fa445fb041062feda89a669d29d1a2269d0c131a9e4e858bf3fcf54202bc4d3aa127ecb13a44d420fe9fb2d233d568611562f57e51d4421556518bd4ed042f682a910645a04539463b90ac127e2acc127a61828276674f2673f438ab5197ea162bec2bc9d4685698aaf0719da169d5f9f615ebd1c485855a7485abce2bf09fa5cfb2fcfe2ad3aad488ab3ecc512e4b5f6ad5494f2fc4eab5924f54f4fc48e7aaf18a2168d57afc2fca7468bf3f94b2acfb938ad2fe169115a4895e21ca396aa490b022b5220c545ab4ab4383bc9cc551855d7c4695649c2cc55fa75432519a225520cb412462149313e5594ebda0a24c930830aac66bec9694155866d0466d45f6a9152126a966b24e2197231523351338aac3fafc44d522b54e25a65ab4a93fbec5594e5495ec925e4bd5606f5455a52d1df6224af648935fc2d220c51f51b2312653b2489946fb122282933eafd830d))
(k 9 15 0x9e8cb83c845fa4a17e1f696c18cc0c5061a14a22d4254d2ccb142284cb22d1a206a1304fb418cbf4988af28449d433d90852e9e53e4e8bc65fa0f72320b2504f9ee6e3468a30c5fb467719818324a124aab90c1c1ae4b030839ea5a92a762b4a11c55629e8310617a83496966b81c66669d19682893cf6261424bcf44f54254b2e32156214974a676085688c9a0cecab4a64f1927b17041b04d62ae834dd1615e9ba859627450cbd57137ea9c2267a2bc649f68998813b3ccf54268cb4c90af488aca85394ec149693a27566bf2b25f9421e4bf68849cdd2521d524cc2867a5fc5d251664b57ed14e8af2fd83198189392f9ca6aa10b32ae5e5fb445f887272a58af2bec393c14bf508a7166a125eab2fda3311374bd56304d16484b662993457f0d7e92d2f4cb17f130c95489922d9a6595589ab45f992059c5d7f1350cf44b97e828a7649052fd43310915e95a0ab4894214b9ea455e7d0f2ad648932ac3895649abc3e89740d5a5e9e57e0eaad1263aa841d55aa90a19e85fa84ea91968244baa115e5087b56b243e8b3166af3b8974bc2ec9d5a83c14508e20abafa8672bf4ec9430e26284a52a64a284996585eb2c5497b254985585d50a144baa54e14f3314f170fa52c948986f25d4e154a5929753b1990c2c344a11a29cafd052a64a17e3450751146a914624e6e1f506c18c893c14bf1413465e2169945d7f0d26268a7a34497a7b415584ccc4498af409824c45395645c9d433d1264c542d18289cd6c346730b10b4c849a85a3315fc4c32e268b852942cb156852a42962f4b0f6358d19d997039b841853a16ae8b0d1a8aac498d61ae92182a8a4d4741d2e5e2bca70d12d8694c48994ea545a84a09a2ab93c65fac5))
(br 137
(br 138
(k 9 16 0x3e99a57a472f112388715788b2bd421f453cfa9360c3c214bd939198784c9524e9c4a4a043eb05662330f24b3f122bd5688cd2c2a50e465671b07f919234955285a6b3f08b2766a29b474d6330f0ab448fe29ca49667f8d8b514a3e984914584fa9c3e9fd821bc7f0de22ca3878fe574ec9d42fb12f4e9829283fa16913061a14a9d30632496920858b6818c9f48cc6c2461b3f21a2d443d6fac91ba7a922ac5babc64fac149866a2455a16915e859a648596725090a645395753d26c18c9f42047f59a16ad05594e49a167d6090b48c355e1263fad4c113f85abc3250b1fd5649892a74265567f5795425eab3f89946cc1236b549a943f926908935a88cc6c85956af308a71234bd567f0ae4c923a4a4d822ac9314655abd3a7d15627e86a92ab9aa169150afc24542122b541519135918a58ca8429542435230f458bf1fd0b15b192a443e1a43c7f56a449aa162b446a9e322e73d4661ea15789928219b41548fb2acb52fd230d1f692a245d8fe449522ec143aeab30d5a9f67f48ab451d0b448a92d439afd2626b410fd578309f4915fc8cfb3fa867ecb059952fb2ac4c9529332c3088527532275027d17e418bf2b4b64588ca0cab54abe822a42a5f66914f499521bd5a5f9546581bd0e40c9456a2caa34abc4fcaf13d8ca2cc2a5508599468d1568503ed0556282a79f51a106559f63229c8c93ba09f57e9307f21e8ca2d4aa10a7c651a294935f8bf55829d3ca7c651624c8b53abd82c5)
(br 126
(k 8 14 0xc912f9ca84c1192bb26f0b0a92661ecf13a60899262895d820a0ca539f6ab3997a84aac844fd374ccc616bf08b21eaf508895d89fa85054de16cb0a14e8991313ba74c35d905157370a14d53155cfc82859d5d053ecbc50a6a276624e4286634b3eafe161670f14ec12329d2d59ed114a142a514b0f0ab2fd26508bf57d065e5064605fa84af1f68f2f0af2868f2709d1f526579429187d2bcb8a864f3d8287d2045495e2bcd243d3748d4aa115650893a5eab3eb467230252a843e87d53845a92a55087d29d5ec112665942214a90a1459572757860a4caf3ed044292750833d2749accab3eb46322a49914e548a957a0c12f9ea4d3227b4144aac5793d42d164c88cabd4ea11321cc6150afc41444a7eab2fd2650b4662c5)
(k 9 17 0x57cc41933157ab47d848beda25f82ad052d46096a4ea846087d2456b4968c9e522d4668a154cdc4dd4e598a9152b350bec7d8935a859ce44dd2749a44c350b459e3ec2fd5e464bf98893295a22bd310935fa84d19ca7482941559f619efb2bd42a91054649cafe5e414fb15f190af4193949afe8e414fb345192fe52c162c6c49d3948927465394e842cd45a44742c6527608af232bf1522a49157ab49ab4415caf9389cdb468a466a54a842a6823888c9f5822d4a9508992d45ac657e334b521a44942a965a4c344a10d1a2a35224e8d15a8d127242a85823ee4e344b514a2bc933eb063246c50bec57b2d52a79481330d46676b321a388b58cafc6697aad1220999aa62cd389528cb2c468b58c996d15d89d30498af49aa32438a95391941a845a99aad139508b53346689943aa67619a5496d5eb31458c891274b53066a2d49e83e90ea39ab0542d167844cc4a13442be82186626884ed0331262a1346729d0b2a4e823ed4252841aaccb29d5ea908b528a3a6ad11395194e7d0329ad164994ea59d88b0a324cfb41116a757b058b0f10b3eaae22ca5c2d5e4a4cf2970b50893aaa57ca4bb2962457a57b3c57992276330b568ad21e8ca361833d55a9c4e95a8caec3349111e4892765126b5a594b091a5a84bd8b8bd2d67f0b5f856857c64a115d87a86919ea9c234a91fd5a4f632bb056ad67e8cc2d9721)))
(br 102
(k 8 13 0x25a98a242069696a8baed0b44afc43d12cb0bb192a4c9e6a43c4ec0ccb94842cbb38d446792750d0b9ea465a192af0ab264c385cb430d7620d9f0f9884589922cff632ec5a91e4cb3ca1a1664a4f3d19e8590b578992ed973190ab4659662771524e85cb45264e67a162172d87cc4051d6e5a5ecc61610bad8ff2d8aafc2ccbb988a58ab2d1227b274549390743c1fe4f15388939bd5185aaa0e2bb21ecf0b60de892049a43ce30b98cb42ee5a13f9e89922e9e71176858fe918ab2d5afb19e454678cf4190b2ece32d7d84989367aa47da8225b0f32662890c9528cf1f69d92da7c55527159844bf44bc7f44841cecfb48c54a4aec489312466f0b5f81c522bb2825041273ba09c55242d0f16b2f071879f65f8bf2b56b3b48c55970d)
(br 97
(k 9 14 0x8bc54828215430567c6c3094e2648d8879da859f0f053b067629ccf9686b33e0629ccf82855a9d0b10b50b3e4240c43d2233cbb40cf32d12d54c142ad7650d376789d216a99885d847c0d3b25156a793c855b0713a43d2d4890f13b276088cc9c4664e8f04ea244ec66764f454c650a4f460c657b0f518274858cc9e0a33c8c8c19ec3c54a0b1519e3888744cb56627a9d2f51b13f1a5222457b151521e4e21154fd64a527a29d466940871089379a48599ea9988a74f45d99e28e173129e679dc23c6f5d99ebd48cb55a28e28c879ac3c4f64e8d919031a465a4b52760cf61ea7041eb32d4793146456a332d060a9e722b33729e5b3d87c2c4393d4648c8d39ecb61e086aa42eb4c2a65b19aca1ca7a33058db3c9fa1e2933f05654ea38c88329e7b0f9d91934c8c82a93a8354959106a9292cf69a1d05a788909a699826b0a9245123593b2504ec64699833d5193d82a9e4f1550bec4b4cf7d85dbed460a733e6e7dcb60a14ec1166528a2c648ccf53a53a148689ea74cf1199ea9d82a10a31f73d4e8fb1424eacd9e0e2fb5d88528c0baa14890b0553cb61e13b0b0cf27632b341e062cc2142167b278ca9dfad1)
(br 87
(k 9 15 0x22b2f0e2504b5678a353c3c548a17ecc41c61e4154e14264cbe2a25e82c6d9f4f1423060a46c1069d8dc1420d025098251d6e321830f24a5388d13a838a9fa29c30a0d522147d0fa8d60c6566c5038a4ca71023e8a15a87da08274b6a5a064b5b8a85162b5b3143ea4c49ad44ee2aa787881a74a7206c54c62e304a5a749da36a723681903609fac509314f0f9d8388fa938dc569e2851b0913054f0f01fe4a53985422640b283499f58224c3fa0d231511b53a16285fb3186afc50a328692522b1908acbe4a75858186168bc845097e69c548297f0d1154853211ed32355248452c544f5030f4c543195387ea2aa122b2521e14a1850ea18a9fb1962b2c20b3b87893a2c10f389e5054990553cee520713ca64a92d42428b93a859e05a9ee4b4b85921050953058787d0fa46cc642a76587b33c153055387b67c3c4e8cf42d522741ed3b2529e4f215692109d9889329d039dca438942494a5cc6430b5f90f414d32fca115b32c69c94f214e92c9e0aa911653a064d5190e253cf50593b058b07)
(br 82
(br 147
(k 7 11 0x8ba4ab31023f5424f582a705a855cf52d8ca756612d8ccbd4ed118a26685cd52525285cb65e03cd458a9d1765986b53cb44594e28aaecdca735b067a0a153cf5252b6430715a3058a2ec68c2cc518a568a795a7f50c550e1769127413e7f50c542b5226889111669c554208b1fd42c5037c3c9f50a9d826b18a31542799e9312b44dd3ad107760b1546fb)
(k 9 15 0x10b43c96aa442d3d50bf446453a85fac51662cc96a9e1ed10bb2b45da9e4307042d232d8782ee5b0f4390f10f85cb546fb21613d46a44a91768590b48cb61e43dfa34d0f10b234d3838286c6858ca9c5688d8caee42cb21a284cb8793a0e71743c1c61ebb10e68a2e878a124da643d970b08393e165d90b20ebb3882d9270b68a765a093284cb858a8cb57707042ce29383a764225a990a730a845d996284cb53c65fabf05f96b0b16b2f8192112d142d397c55961fab31a650982a708f818c50853067aa787b444849ea4238869cf4852d54315978a1176629e49eccc90ad45ab461ecb09696b378da423052d069cb56b0b182c58192d126c10a196ad46098a29d3ad18796d1022d54224d834f1260c135a4cfa32d6a0c150cb44e86b60cf54e2864b2f8aafe320c1878c127287b446b97a9c628a17e829d42fd4565e0e315132bb25ea73161eb327e1423ca6668cf61e4b4314d3465431597b2c538126a7488d15a8a760c2c9cb163634ccb2ec60a9c53b161e10b978fe9112529d713091942c30b4c7f5aa8424d6a0fa9353b062abf8685095a629463157f150852a65a2e33d8a838c65310718cafc2fe5ad14e845b05190a360c558a304304f64b4e61cda6bf53c3df6119998b332cc511a62a9e532f21a98a326286b24c498f639a9c5aaee52bf1193153a29c2454ebb969833d03452549afe5216a92afd7617ed12a4c162c0e0f3b))
(k 7 10 0x13322c35aad0b33c38a92929255aaec55a9c4154e0e29294f2f19e5dc160ed127a5252505f60cf6162ac1ad5651d24558ab51c962a42c9e9c42ac7f8ac955a26ea10ab9ec2c27b2d38a92bb689252b50512d56896c3cee4288793ec150cf54efb))))))))
(br 105
(br 131
(br 144
(k 9 13 0x2eca7217251254f497859f48589d49448cf5769509713a9fa86162854e2859ec31768197a1769957b342452624c615799e22e950af3893d27aaf4aa65762645da454e2ec85c940b6b2c2d5e7d19e8588124d76954e90b33c26d9e12e9fb0e169d50cc4538955d8af14a324a8a655e1853d4885d2548d54a9c5494a15e992453d4aaee621314cabcb5057c5d3398aed9acb17a5f9454f4cd57893cf4594cb998bf2bca99296b0b499652baa6a7aa103696b4d4f6164dabd4e3353d08d66abc19a9eafe0743036afd963346d27a8d57cc4262929b44cb355e234cd4f6068f5d8b559423eba668cd54c0c66853a3662af099244a9988a947af4184a99889e9764ea167ae42657e2f447b0c66abc26d2e4fd820a999a8eaf61a84bf4e8c132c5493b291725f8bf4e837a5d2760cf54e32cb913f0da49d1d322a43892a99658a3a3572af0a9a39479988d132cd5ca3c5293a16b9fca4668b91724732cdb4703b369632bcc7234cafc91a6622c77a390f35821c8d549174747a9d7626693a6c2ecaab3532af0bd4895d36882ccd9a2355eb911a2e881b0d3a30c26e8e4b061b2a4c619757aa10c19386b39a9d9ef5)
(br 150
(k 9 13 0x26cc12d4cf05aa3e1608754d659ec30669c4c12448f132af5d99e04aabd3ac33044ab3d42f5044c9d2221e915296a6089120a224c1286b2cf28e9ec3d86414ab2a486a1e4ad0f4e93343d0554b0c21e875489d10f4e98429516294c948cc6919e843e62a919291a8e9182aec4f6462f28b8780c39ea54bb0f7d83fc8c51d1622c639ec3d42184a7c144888b52887a2d0a1944b935020de1bd2e63294bb4acf61ac17aa9c5e97621ebb07f43d76f55385aa44991314ca5430a84509d42a4918690513248cf66250a9c244cd8689921ccd19a710614c8992467a9598aed5ecb0e248845d7685abc1765b52a245d9362ed5e71136a114e2650b9f84bc2c40830a7aa54aaee2e91988cf12b52942a72d492a3225662494319033150a758642c4f52952aec67c0c4c646255223ed234090b40c67a528598d429d1234c9f618d4ec17a931086a448b9fe16255313ec5552a86848b2e63175da9407f30a545d9c66222ebb40abc48ad59abf)
(k 9 14 0x119152c51334d53d8c865c165241432c54abeda9eca460c668ab90c1a2a6e10647af6662bca194b0c6794e08b29c7746a0ab95d85fd742bd8a5faed3a4bc5e997052535d14e20ac5578af65d455331024516bb1765493d48a9e8a29d82f507aa3caf5d857ae4cb94b340c338a74915f9726685fa74cd7a8cd1224a59abf12f2365211a8f9a92f928c19e847ca59ab92525142a51f3f92bd57619abf2322a4b592ae59e4647a88cafd875119e4d492d155ea93058b030c14e88f2bd766782be669d0bd7aa4a6096b0b33d42142c12d4fb1f6448a92d51e2d4479427557c2c608a910e82ad51e036a3cc2a9578fb1517aa065aa3c4c4814cabd9abb176498b517653578a920649942b5478a9304cd4db3d721526093a87176858b5285f63ecc9305eb2f05496a60ae5262a4b557894aa298aa49d305eb050b9468b9828a13d53a0a5878934abeca114282bd5833d5387104accd3d5793d53a0457895abcf553d449293104bcba8f5ec966694895494a73d435af498c2c97ca68a3d54d19e3894e9d0f553c16a2a91364d4f5414458ee296ae22c81415eb3d53b058b27)))
(br 95
(br 122
(k 8 14 0x1420e6a72ed83191375399f0d0fb14260a9e5ea3925142c39bc2c33e5f210c542e9e315f62168103058b5d1d9b460a529f5384e9826688713ac39f85094e911429d334ef0b9bc6c24a93314cf29e2464b0b97866a649d0c15287f24a9150c2c60b166f0319a9c89d8c857496a7cdc274cd258cd57d1c3099a4ea1d3210e9d6186686093aa1a3cb5f613751e7643a64508874eb0c10f395092d4fbed9e544409433909d4c9f6c1628244ee43a74a515e24296a941852b351724ad1d0e995d898a42308614c672314466a31b1319cc2c308614c6ba315319c9ac9cbed022423ed0b9c98d4221d769d1398584e6167727ed627d4a1b42b90e7727d7691236204633592d7d93b2374f9c8911fca7a8e875db054f0f)
(br 125
(k 8 13 0x12f25f0d0cd97c2c5d840c2d4a12f0b0810fe43c2d3d52aed2229c12f31a3c2d862250d1473104bb2d120fea54aaed9b17172668c51425297329253318b825d8221d6ab90b5a3b0c86b359f1b10228eb55099a25c3697b475c88929481284b90a586972cd8bc5424c9d315154389f18d4e14265c5c9d98843a844ea5a712729525a2749150a9d862325466a94ad494b05155c84c8a528d132d434b917645d464ecc59b0f)
(k 9 14 0xb906d90cc57717098a465a1851790c2c449422d4909b5731525a22e9d908a7264a17e887a7429f0f3e9431522a909153061f3d09d2ee9e928a15a8611c4813045a982a153cb4538bb8b81c62f2d4e84b9769912665942a77ecc54a4852d0fa508b513d528faa740c54908bb7ecc44ed4f8a85da748aa854e0818aa856a276a7997152624aaed330f2423e8859f4c5409210bb4ecb66317578cf0cb40aec1b46797681a6ad42ee1e22f3d81b042d6560af319f46d2f65e0dab50773e8da5ed3e1f15131878cf29e6e5aa2e26e930a1308e6578daa7206cf0951b65297a62bba7bf5722f4a11dd2b062a7485ad6073716a2970b908989429d968a7256c57ec5c7e82d66f0b8194729e2b0f61c6429d6a21e3f94f1514eb5509224548ac943047f8a86123737858875dad41b4489832f968a13062a2848aa049110236906c187a9d4a42c5297629c12e9552c5e172d04fa569112b9ea16a153bf6621379dd446785ab3e76c10bb60c3ca4aae508a72970b33c57aee9efd04b94e4bd2661a0853abc5194e5aced021263a8a745d02b512661508932845a94f3b60c55722e4529728121ea13f48b88110ea18588127c1866ea167ad48787727e284ef2d07f52c5e1691618952e4b521617315a0840a1d6b2f0ee2ed0f0f052b0c4b50248ad6161471b30c40ad59f3709b3f8a32bca5858216814aabccb5dc5d9b0d)))
(br 103
(k 9 16 0x33430e6e6099a9b0958d6b53065ea70a125c43a6c9da9e5f151362054e236a79bbf422c12c466b28b43ced4f0f14e10649d4e81a28a7103450af539369d11e4daf5522f41e54254b0c41936af1525086d4dae45489d13aaf4089d50a9e2a2844d893cf54eb96089b4dc6188b5c82765e8157a9dfa0fd284a953abc3f5363050f13b97c5440bf54eb90a943a1e53887aa66ec386b145c92131440ccd90ae4628576426680f365b5c84cd61c3d7a485733741890a84bb2e51e05ca5ccd95c845c8c12e657274353609d95c84306572712f60c3421b3760846a0a6b0814eb1462a5a27b6b1023e942639ab064f0b062a2e7613ac530c30cba4e502c18584e5826badc3d4ef504de168ca8414743ad5431502d50ea129eb282c6c152875084890aa11128ca544892942cf54f0f6199a01b4e72f8cb04bb0c312a61a32c153c3dea28aa728a4da5c950286b30d548a15aa1ca7848982932f68b050a94992e10e9312ebd4db344993b5392a2d486aa50e66c3c103494292643cacad5422f60a2569366c5572fb)
(br 135
(br 125
(k 8 13 0x529eac130c61c54cb196508a161860a8c17d832f7ab1444827d42c19e88cc9c62cec1278ca856a62a1c24f1960a5427ccb5d84292a35c9d833d5288b1278ca148ca842050e4644661aa345ced724b49891228c60a5632131296328125a9ca541bd2ac19ea144a86351898a744aa14968438c7394aa444fb067aa1618c34b409593cf5769113751e7a4658a1452564f3d5da74545279aa324c50d10e4dd4761cb6b24344ea1ac597aa428e4e979334be1a28e187599b85fada5431986a396818676a517ca3b0c2f94b279eb05eaa7)
(k 9 15 0x29e29f294f6ae414a317650c968722aa7a6e4f2ba5d915ac946829dc2b25343a0a8b9da9c4dd1e09dae65ea9276c122a2bca3a2a74409420bb40abca14e8a560cf410f3153d722858621440aed5e28e76fd5389ba3c50972142abbf457aa66214254b0c2063241516414eeb92ba9ea9676a786b141929dcf54e5c85dc5c7720a1233d4aa9d5e15ebb668bb0b597a429ea9cb908f284c53c8264ef4745c205fa90952a74aabe32cb13747933264c51323a88f1dd7662abd9613136aa45da744ce32c10a9305772d0a94e52d6189d2453121b3928f2d5d92d17646450cb6b33342d82950894b5762e41766248cd6bb48885a46c5030a24911c662bb4e88b2ac6b2ed2349d833d0ab2a5925c9392a58a27a969ac48e7b0d272c560c1425a908a19ca744f5024b5394a93e85216a961886aa5215c91b4f43e831cb5430b60843c6d2f4f58b372725595221aa94857206131a1c3b2ac184c66b25e9c8a196c2c42a733d60820a81286729d0d64290548e72c120aa9629314b486a629513a1ad226090d12b310c66b96cf49186092244c365a98c144393d3594798c85775b1326281ad773d489314bc8686d23663055485465a912353d90b2d4ef5))
(k 8 12 0x9d13a6f1f45d8814da9ca693a2e4a78acac19a9b1430b20ac5958c518b2b12a97848b24c58284acf498c16570b53bd4335761fb3d2ae27afd455432f04f5fa87a7abd4e30c438c14aa6ca29fa3f61a1fa9b1fa7795abc49d82172fd2621fb4f5cc350a28c22a8b21572fd50854c6d15232fd1457ecad5ea76282553643a42bb33448854a6e42a7232628a13147ec669e12a48a9c5dc8662af658c514a65aec9ea5a4bd724b6624f42467a9f08ca7a8127aa5428912d5432f93a9df717)))))
(br 102
(br 107
(k 9 15 0x938f590c1415f2b5fc342bc22d73050b957aae4f1315a7a93d15f3122ef59388bafcad17ef5818559922bc5786f5ea6c4faae47070af98857aadeb1799a74998ab3262626cc9192ab8b82bce2f509b49a660a038abca34ca2ebf21a28d12c9057a64895cc15fa12d0a3a0c4d3aab0995055a2827d0af4d94655a65ea24ca0aad73059390506164a8c9aa5a234a89fe82b325a1463fd46822645193b419aafc8289328d92243412657f2b182266c12445055e717a890b255a484ad0a0afcfa4ccdef54e9412f42467abf44a6c3fa0acb81c7c0c93fa6c5e9965ca5c90aae662644cd72c91295cc14133312b65a828ad2e59321578fb2a4f52f44b53d4c5213fab40f5a7a2e0a2627aa2c9ea62255ea7f64acc488c998896a2d5a325ea22d72ab0a7ab438bd4a7ae60a06f2268b98ab44c4e2f514f49ae592af9394f2e4f51722cc9aabdeac923e5453da787a9fc9b8bafe070b21a40c2bd5a5cc9c47e0614157ae64e7d1217aa1a485728b82844d32a309594741146998fc0d7e7db3c7d8a0b2566505173ed7e20a7d20a12640d25928b0c999a2e03fa6cf248d2454b2e831f15e126af378ab325171307f65bed5a15e8d45c8bafc45c142bd16c914624d1619255c9ccf57c4c45ca4ac33391a0a28c2bca33ecec4b95ecb27eaba0c7c2ad1624c4fe56cf4b823e4e9351bed724b41fc6f91d041c4910579c55215b3f48d0526ab0b91268fa8c1fd02afa0840abe2ebf13322d221373324d8225c30a8c49a2c5c87156abe82c90fe19e3fcfd2e33ccb19e971fe662fc7f07f2a67e9351bee1b15)
(br 95
(br 133
(k 8 13 0x12d2bc45e4296aec439379e8875cc0c30d2f0f045d5eb917657cc5fa0b95e976102649763fd555f1790c4c30d2a6597222e951731f27ecb5d8992748b98695098a64f6ad16a5dae55f0722e0918fcd49ecb43393a1967f25c49a1e7e2449715a38865cfd2a20430a2451a64ee2056747968892b64aa044a96c4493abd32e2f3187bec8b84c57a8fa8cbb2bdfa0a39ba245aae496a049aa5a5c42d54f499125cd466e9122ea7b0428e6e4b62f318dc349aa5a94851a048fa45298b89129e2463e4e66e2ab671473798a649893ac325226e911462453a810eac998c5e3630c3089d278614889960cd43ed2212efb60cb45795a13d3a272956489f93afb1462353b1748851a0451d6b96a0a934ccc61ef5)
(br 93
(k 9 16 0x7f26c44bf65f0d040cfc772ce8f131125c8abc4cee4548dc350343c7c2aa98cfe8e13d0c21c5314ad1e6b0f7a818d418a8af7ecbc32c5050e639a8af7ec3e1a4845cc544abf47e9357a8fd89d5c2b5960db554148d5c8e240cfd22a48cb50fa786d20438a4c3d4da4ad1c81a1e9884ac3d037acd6828706b5c8e2978f9310e32d0e2569724ecaf2445cb044e95f31b5cd48f82b65b514d647032462766a1fc635697226c7f28e711313fd5c5c9ea91b5c860e990975c88fc862615196a0521242b98381fe1e4d49b3f65e932265cc7c5453248902cb86ad42462a545fa9889ecb450ce25697298c860e57c46936cb2629eabc90a7afd899510c12e6c68da6ca091f32d220ee9123e9560bf61a09b8dca4a8a1f310914d8658e291a8cb4244fe4d91a4c93d27f439189123e44c5cabe7a8d1735127e6093b4337c85eb17117276629687728f2d29e2e49693a9543a271f9a9412455115f8faa24c52a5c838d45ea8d1263048ba45ea9b8d917226b1c7c204fe2a31f4b4e2ad026e2f49969970d1515063e32d1f9aae62afb)
(k 9 17 0x43caf21e30c892b6070726a1fc9b48bd48d93781818d325a8609fe6f0f899411473713153c6098d325a93726e9926eb553dfb0f86a4c8985c8fb7aa349b8d8c115a6d2d430a7a3b83f92f2138a646587732d1ba08ab32c7118c579478990f414c96a2b45692271131308f2952e5f735878439511bd564dd0426e829aa66061825cabc485318d8f282a645cad5fa43c506272120a8d8ab3261e26b1b43d2d3252b3104abee1e3ec81a44fe2630f4b439c84e2ad1462655e1f68d26e364a52d11a38d0430eaf3546c4689930ce2ab0de1232d4862e61a6e0616c6b132ab0a32ad321c58644c957dcd61ef54e84e6c2a09961867f13261cc4911865ab2c488b332cfe09d30cc52afb9a9fb0f1511f7314689aa0ab94c428c37a5682a8c35367ec6c4b53615a790919a9fb3f16a48d8c48cb45c94a1b4911fd5b5165c0d131f0711fd5a2470343caf5c9412b449ae4a08264c33b9fd5a15f4f03ba4e6aa1d0573478982469289a8c26aa8a5ce223e2c335879c4fead14625d0f49ae5f6282505fa122a0c6d372f2826093615f4f19644e5f417ea4c418abd06266593f2aca0ceccb8f81dd2260a0ca3c4cfb32e1e1f6a5d262e7f86c5423eb98a8c12e4fd868609fb0d1353f66f135184c8f260a5a6b0f59084ac3461bd65a7b05b24ca330cb59d816e76498f644d469913a4cb0deb3521a8fbf42b65a12aad2e45ca5c3896a5ca4c4a93ab39abee1e2872125a9ac7c9a96a61c1e0614737097498b346936fb04aa26829898228c974dc3636cf)))
(br 103
(k 9 13 0x9b37abcc308361c3c90ad430e62908a987854c856a0de81057d5d024ddfa0a9a0a2455d47a0a6e818dad41bd2a24c6f448af54986224b0912815ac3e1ab3282358fd4189f2bc4987749d5e6f266261665da360e2bc489524d95e6f09b25e822a61f0d11617a8b136af99c1e0a1495dc9c2cd52132935264e6724eaf2a246c4cd26a9a0c349aa062be1e2be43075aae48685da442750737b044895e5e86f60c9c939032832740acc113a0c9c48c84de61ab40df419384da8615e9b939bc27e868b90ae60a038a26bba09bc41d769912d3c87f42d06c30839986b20c8d4cae44d48d49e26409351772737885a0586b387bd4043c7ce2bb25d5a1373323ebb2c22c33f30656152c18fa5d721525ac353106712687549511122257a8faa52e21c4563e4c4915ea5d36b91764d8a94d438d45314996d4d45cd45314bab636152931128aa5c3d66a9685b9887aa62875d89126b414c52e0e33525a98aa526ad08725a7f08927a7a9e66a674a8a0cd419c7f7a89cbd6c28106741a0e20c8d44cc53a2c3354352d09d3ba0f3154ace1efb)
(k 9 16 0x216952628915e2261f0d0fb8792d0e244c3c0714bc7e4e1c4a987cc53a2249096b1f25aaf85c1c879f62244c61e81a744a8c943d3aaf83ab40fb4bacca987917026d2f2d1370590c1c2ac559f625d6735166a98fc3d3a11f4f5823ee630f192878c90794ac3d66af85bd48b9410ef0f0c9a7847e7a8d11eab071184819eb26832715664c5d5e2bc2ad053255f1f23e578c12bdfb0f064abe2e0fda7c5c9715a8babe1eb386882a9eb316655941829931325a91818290d1d3699127a088d90ae60a234b964c7c5588f0c12e64e2bd1ab311f4895e4ba6e4626cb964c5c27c579dd7227e262444855eb94784108d5cabc9392d60a4298c5d670f7a84b64ead2624f5824095a4d5ea9526a3d51f44a2ab97d846c8c90c14c93ec4844bcb4c98b8609fc8f12b0f7d96ab30969f67116b49a8896a64ab13247bee622d6064a46193331878972d642ad11e2652e469234c60a6488fcd56a1eb514c51f23e8f7d84f8b547c8e062628d30423532af8789723446c3c235322be6705324b590ae60ebb2064b8243133d51b235d8ad2e45697286c54187354487d22444ae4cf1f1ea8baec4688d4495a58c569667d13e9909f2ccfe2cd12c39e838c54ad266a0cf4bb2257211fb0c54a089ad862a96ab49a83bab4b3388ad489033d0b32a5125d9630ab9e91256cfc59922549122a49156cb617317d8910ee599c42b4b9488a91dcb338a4c7e93b38aee1a4fc2667b2d27e2b4b396c2dea97878186a99893f0f42c43d1a0b59dcd4265ea4c51f5cc852ebb8392d23e45e630f21a7a90d25443ab63e839fc2e63e7a9218387ec7c4cc1d2d4b84cab4b9828952b427a814b87a9bd1ab912e85883a5447bd51a9987aed5ecb))))
(br 126
(br 107
(br 87
(k 9 16 0x21a24e26c521614ec18f8a72666212b53c7c22ea79eb2d422447114ec186cb44e8a35397245c51c558a4844e89753cf495a8c1233d53ae4978819eb163e115958a0c5539117279ea9c4553d53ae4a0b16261fc1f4f251a4c25d364f62651a9c40b161ac921a89a562575510d95a27413e886a071f27281c2d3208aa863e42e1a7f1429d142c58bafc1364c8b913253a845c9be9f2785849927538bf1be9f0b07d6297255c37b1453c7337ae54f1595837c542ae734e68f310c5ae947a0cbc42e62628a1132558b9315176b18b419ec9e26122b922a49e8e64a8450860a4d2a2566f2acbf5ca6449d2da79314d88118e7a5986f25c2467a53e632795a9e3f05126143051932f6292f6784ee3e2e64e95c14aba4f2f13697a56bf3e8930e2cf2269788193b1428596958933165e2529333c89b164e6f022d2b97a26c1498c94e8816289d226c1679f6821726f25cab206bf17e9d33d322fd1313d81845a84ab93b162e157210c53c8ab32547490936089d6499e1e4a362a0c22d9e156a349ae490b2e661c45ca04958f617516226a965a844accb26c4f64e8b23b244153644d336588ac4c5064f2111a5c94551d4193c16566f2762428b1025498290a6e668305cc16564ac4d916205836b938959972199a5d4f19)
(br 81
(k 9 14 0x142629724154f150c56497e23cbf49d4229e5b1718a45c2833f95a4d7e0a0cbe7715648a733e5b0d06299e833465e142c58b88f30c498554c542c50a74992f50b04649511172f429424bd26b9998c930c1fd422847d49b04608c127e6ec504fcccd1498a13058ab90c32e4c14b8d14b49364859ced2b50a9c3483eb0526cf93c64304285825ca2ca7142c38a90532455992851822acbf68a4c459315f9173f8a08bf68caca3cc67e23c7f93a858a27ebf67c4c5f972314b98a8c1126b9106284c13466ec50c59bafc20d8293b3e330313f5c89b6093f24c9894268b155612ed111729d4268b0429d42c3968d114ec314e4dd2755898ccd06c5142126a10d149a5cbe26e6e2854e41b0410e5d2054e49860c9c95ccd2e4cd062949355ae63209549b0425cab49ae4628a160a9c1133f5c84a91a4bcf5822ad8ad127e25cbac382913127052aa2e94b1717250b0c3d959258ac9ecba44c95c1526d1186346b3035f86b20c4489eb918a448ab30c5c2858ac3136959174ae66a718a2fca73489dac81a47b1ac9e89226bf29d2210a931331b5499faa2895cb45931f)
(k 9 14 0x61c2c47d870d2168f8c398844e62bd14eb922e2628b89b166ea1061c2e62266bd30e1a5c842e6e89a2d8aab23e898a09c61a29697a264bd1350ce489d058ac905388b12ea75e890a2d72285871547c4d94e459666188b5cb3c458f2116a189b164e1219b89341850c854ebd050c854ec314b22e6e1428b53b1429c7f33e42cb11f4b867c844999e8745ae66632cc333cc518622d72870c38a8c32e4cb8f8b967c86071918a173058a99e1374dc7c26c22e7aa786b24a59174d8932f4a145c66662cc688fa9311934566538a724c8b5cc141ec416566f539364dc2e6326f1055398a9f459374644fc4c13f37498b3464df053fa844d9265387f0fe45a9d42c99384f5425ca670b292539731502567b2d858618b353a8453ae42ce4e96b460b1f0bf499151a2cf97861c546193d565a31f12b8f93b97a9c2793e29d265eb3e4e126a5284b912b4997a22cbaa714e5cb3c0ba935ca7e6719256a588cccd4b9dc352e5b53f1058ad3c9f2fc908a13465a648498b99aa65173457e314b9172c30b32e67ad182c7ca7841a6e3e4f84391a52a6d7e414345371f0d6529729f0d18fafd261bc8326682a7c41afd8a2a44c952b967c6606c1)))
(br 95
(br 137
(k 8 13 0x45468c7c53b2c5e9218f90d2862b1b073678a49dca18a91526a738f862a85150a79aa2b1f87b044fe168a8774dc8da9d2631430917a5c2d1550849cfc4dda2cf2724d9479891750839a747968b145097253c557a2d4d142c68cdc2ab0b9cc5c989570f2428a94e30491242989866f1b8fa8c4c53a4e5178591f4f49aa629e9cc4c53243495488cb50ce54e0a745c959ca8453a2ec1628c52e45caf43f93a77049b04fa1267d264918697248c31a9455a75422858b570cb3ba56a78aabc16629c2e4919eb44ef570872cd3253abe5e28e53abe1e17252d5c98931aaa0a872d4448e6378b9244c14f8c9304468ca911212451ab93ba9c20a64d5e7a10f0f9a84690e4893b5798848c8e72d18f89cc7ccb25e9ea72254b990abe2ebb)
(k 9 15 0x132711234ad4ec10975398a2467112ac15dc5c2ec678579f54ec1060ca5771719e5db46324651f12668c6c9aa33030cf12953c7ce62329381b041f4a106d6091b48c354eaf06112657b06521ad572be5e24497a4c4692348abe1a14e4c8a710ea511e3d91943a64c3511512be7a912462548daa84ca34958cb04266321ed5729c919e9571830f9ab463ebba7ae414e62c5c67a530f8c8cf28c48abe1a284b90551e443a75424f453c3522af12e4e97209ac6cc24f4c53ca549d68887a5b0d14ed148d663ec318696851c67cdec65753699172a730e1a26f1b13f51d870f6895d25cb926c5ca9c4e4979b92a25d4e22572d110f9c91b3b91b2e52e53b0e3e25c8598a42d1b53c3432d4e628b5a5e330f17213aa1619320974ea84b953c7d5e15e53ccb172af87830a94910dab98fa9c49859d5ca3c3d5e2ae9321eaf868579c4a79365790e95112a7ae44a8c657a9e3e9908da9e3e43c1dd271b055b183288746c3d19a8877226371f5cb457731))
(br 103
(k 9 13 0xaf0712055e61c3c979861948989ad460841ccd5e1bd7618298ccd2e177510539dd533127ac1879191378ca0453d832f5a9051870f304bb08d5389929e32244978919ea62a782abc4649fc56c29088fa7ca76091957ad626b92266092f182455033340d5e14eaf0c35994f19079579471f1465788360c4e1e102c130d310b3378af5c8bd9b94f27182305722044d9bc85906a7578a961c7c29d2626d315e889519821366f106a757c4e0ac508b5c853e0a46516b90978f90f0798fa5e32c30c387c4d52098aa4b98fc144aa3e12a3bd1ca789c3c4ccf24cd7214e4bc7c4ce0a4c64289d1d53195790543420586097a8a0573191725395f135ab2c30e1e09b609772727a9889526ca732eb2c3186254875d8a730d470f097538975c8305372714ec35189ea5c2467b271224a8675ccc57705172b58f8bb17a2549d5d86f17a9760c9c11f4aa5d4e5d81e52b1f518834eb0c47ccb4b91a12f1f12e24e4e9b12ea76089712e932349d89dcbea2815aae6324144f94f0f24e47c53af61e30462af60aa324e1dc8fa1e1e24d4724e519be0abb1660fb4920d3e2cc832be41a927d519354e5271231b53ad626d1)
(br 101
(k 8 12 0xb5246545218c85292f194166232626bb0a7c65766189193ebb89c5c25ca8a9e7a0955392ebb98849813f3b46b4486a628b5da5d7223e8ca5c82a9cb56185cc54c52ec2d516a789c3c3b898b14bb09250922a79e853a56322841c4b937aec22e8ec5232324ee23491232a18a88d324a12467aa7898a794e53d7690c6409164cf54e48c9eb25763252362c4e2e20a4168ea127ac9095a38a1439fc4157244e2ebb20a4150e17305324fa25427b1950a1d86284c90a19cc4e2ec509ea552e5a837aa49146862a7a81484916488290520a5346d3c90898aa60b2b26299a431912a23357247635990f48c91a55233d50a9e3eaf)
(br 97
(k 8 12 0xaf45c304af53c3c27e3e176828bb1924ba8e331f2324ee7a23f1b142c189c3d4eb911f11f9890250c4e1e3245d9460814eaec50a8d92284bb2a4648a350a760b1f13a4c5198d82763ec95d8c9285470f538a7c3c4ae2e254b312b50a9e4f19022e8f31878813244594ea193c4c46437907059882a507194091314b3d14a51a7b192621e483b5c15420834ea048ca7a44e72a164c7d5ec511951849d46245766f8288cc9c4164e732322649182aed56284378ca36a449d12d4893abb6491908dd44c1085959863264a8c5665a5653b8d848d6583054b825c4bcf54f2d024f2b4ba8d4e23e975dc642851f51b262e13b1f226bb17613abb8fa5c5184392abb28e3217abb898988959ac6d2d28c2866248a744d5565092ec18fa9e1ed1)
(k 9 14 0x1830f26c53a94878c925e5e22ec98991725d2aaf19291923578608a3a8c8c2655e10e51d44c153c663e14f57acc11a779d85d57a9c25d325a93d5388715e9ea9e9f1f8785ac7d170c18ca4613d4551660cee1e102c941490a631b122c18fa9c48d1a559922ae48cf4a7c561e4650f4c88c91524f3d9187727a6f87a341b522c95389ec8c2467ac98babe26b902e582a70a92649d53cc63e29c40abe26172a70b953c7c57a822f51f53a2f135590d22f1f08ba06831310286a2646440c4d5e2949d13a5ca063ea764b14488915382154f195c8818a8a5d665444288d11ac98cced4eb98784ba5456485cf65a4f60aa703792f1912260c144144ec8d1a2752f3153a6c9893b07b9da8c87a8982151988c12566a11ac19ec3c9ec153e15646cf460a629ec3c16aa34be6a9eb24608a8a04855186d234850d6651365e2367b1923660c154eb98f8609dd1707721e1f1f1278c992918459a48d93a852f61e2d44696b0f4144d6364e922c98fa9e26d1))))))
(br 129
(br 107
(br 96
(k 9 15 0xa10a98fa5c11b4d4f63246642b32fc95a7a0f641cb5ea13d41cce32af057c8c68afe0e20aa1294b9146af052b447d1b6aebf8c91914f8cabc68a9ebf858b907d17333a7c662a09109b9eccd42137337a9334a9bc42c9b4667a14126bd65a12182a32f55ea64859366484dcf64626d375544dd057e4f4bf29b2128e327d119518a38291926c48c2d7ed18fa4c4d837a6c26e3ea3136bf5084f97e4d17e519f44197e2fce2a58c88589f28e32832421c496a56669712a51851c7e7ea1216bf7a84b9472d1339e9471909b8fa164b632bf68a743d51f4a8a590b9ea44839eb2123ea3508acada30e3ea1093b0e7ab9146d1095938af85bd60a2848fa8d7e1a28d2fc51a8422aa33e8a350d24485425f9c4485424cd5e51a0c4151a16d219eae632cf06f12a9f09b99abc46a8e461334d93e57cf427d1f26668b3d06a38c845a7caf11f4c93d235a2a3828295a25b135529b447da28ba8d7ec5)
(k 9 15 0x26495308a59e485c1485afce21333c946cf50cb48c946828f54951942c715f91923282b140fa3d4e29ca6e3e494a2c6616bf4084e63e95b141848141c6440c95920f26f07b92ce5331170f7259ca8d429d142284c9628a59fd4513a3897a65cce321b48f9fe0a3144998413681929b48c84da848589d4da064a7f5f8ad18ac92e48fa4a25661b6830c7e6a4948b6293351e32a151c541fc5693d50b3d9632e463d4a36489303f927258a837a747aa4e3e9b0f58ba3e06f96c953647d270b5f85cc54a7c2c85bd43d92d8587d265371f23e678a4c7c2769f3985c960a9117e2b5920acc7d42cb23e4ee4a47e16bf0914564ac93f882a447aa327910b82a324151941ae48fafc5c95ac9498f546406f4dd0485c963e23e9ea050b8bafc8c87d1e4a592b253a28492c1432d3220d72275431967c844b5ea30c831873729e6292d67b2e324a46197b0b0e256543150c350b164a49447d1238889274cf50b0cb902b4ff258aa3ec94392324a2763ec928232ccf23e67b0d432d4a892c544b5871f232cf142c55185793e498d6bd1ea928794b596274f5255862bcbd5c92517217b5965c659e970de578fe2f5262e4cb12b61a324cd4b47e4b2d678929eabd24a7a8298e2978f91967b0d3aa112a50892a853a56b2642a9))
(br 122
(br 103
(k 8 11 0x1a31f32c4e89790c648c8cb24459b465a41cb92cccb90c3c9693a15acba8972489a30506f48838a7496a448389aa1e3f214c896a75a2bf18a315061732143c5ca0e3e484b93160e2e44e90646a044b493c863230cadd061e795984ccb42357243ca3c6533212459623f0f0859fd0f59cb48f88b8391949e572150abc15e838c8b90930e29712aa335a8448632859724158a838f82766a96a860e2171f48496c657ec1)
(k 9 14 0xa5087216978fc3c23e9b4b92d274c5485530709130e5a62b2c37850e43195284dcf521918b947c4ca2eb332c6897212d4ab4460ae63e09960ae56665a5e1e49487cb48798227461304d196a5443d222a29d2827919691968ab1234da5d833d136478a0a361e2e5561331f26d251829532c22c8d87ae52f2183aec2863e12d4ac3d6624287a8442d428f14287acd3a47d1741d8a27a82a424f491c862e4f445e435b1355c8a0cb4f21e52b4f87acc5c891304b99e92d12d4bb052a1849112ac1828414de4ba6c244de4692ead0991851a5592e9506d4b91ab990c7c9284d98b232ad0f9e90f4b52a56c4a972ada1e8d08d26e8e972ae43075d9171219193d4862e28248a544cc14132791bca0a368f2187aec41552c565abc2b7212a24da463e2841332d8f9290754d9972d8ba4616628adc5d0722ec5095244995584bc944890291c5d371f1424892e495194b62f0b4e84cd04d122e2870708d9ec5c4b51a56c7c8394313557d063e6d4cc844648da08a2d04a0c84e222e9b11743e5a8768a746892327691c9411a9d94a5ad1839292872114f47cb62e5044ace42089d688e245cd14acb44a9720da4ed04e3218fa4576132a0c642467a9b0932ace21bc1be5b17345369d13d1372d8b896a544a90e9b24225491969c63ebb15d4f49bcb53212643cb5a20509d49d48cb62f0b1262ba7d26a9ca329d4c9a28bb1582bf))
(br 131
(k 9 13 0x96b0cb51a25ca3e344b9608c12d448d151f57a4c4a52a92887abe7a4f44951e57c855a6888cb4492a320e293244a19da3eaf26a8fb0d7e9d0bfa88a2abcc354982c516a22ca111627b194997ec107b9098248516b55c84f916a112a5659626b214b542a91721033b5fad5862773549c509722b4b993ad43148b3794516b3b418832e4c50f25aace9656462d1597190835092a49d5a22d8a234b511a5acd445cf5722845c859c652a62d15970f57b3c9192e6496a24749494b512f2565a23f2d2d4c992b452216662a34b50914855a9713d96a325aa4abf529212432532c5164abf1414692e24687a349759848d157e9511624521468914b891233515fab4a895260b155e2acb50ab9699227632d121e64b15862d53516b2524a4d61e8ca1c60a54234b5a2afc9288ca4a8da2c841268c88d5061e91c9e4248d0f23e43d66972acbf60cf572bb)
(k 9 13 0x5cc5c5cc7cc30c1939458b882c9c648a343d42c38fabc24eaf30e0a2ccb903cacc8340942af30632cf06193d5cc7d760955196a4148796a2560a6b5dc7c8292e47d82c308706b8fa5d6ab967b44465762ec97090a5c25b192e52f1f54b0e1e46425e4aa91194b90eb5232143191215e89596c7d2e21c54a5c4bc944392f195ab0d9e16a4bcbc3257662c5c4b6b22cc4ab168a52c5067a4b52a90d1e1e2ecc58bc64142cf95a7a28425e5a9510e27a3892acf4b976326286745c2d50655a1e9f1f57b2c8da1645d0b186cf27ebb050c5e161215cc5d76af22e2e4cf1730b5ab464a1414c922bb30421e4a8aa6ab50fe62825d9e5cc2c67cd56ac38f89910ed112eb51a2095a1e5b0b5acdc9d887a7a3e3149093abb8babc53d1f29e92aee2a46c47d26af102ad5a91522a8d02ee3f574de9e2ee2f3d60ae48fa2e6291f8a84a92f1f45d3a2745cc8404bd665b378593522e9bcb63e25d9ea11174de168a9154b63e815ab0e32bf))))
(br 96
(br 135
(br 95
(k 9 14 0x176a745462c1c454bba791525cbb53896a856b1908aa4c4aaec8ab153224d6a0775db154f0d13a25d4e28d8ad109329c4993a53a5c24ca33b93f158c83ba8d8afb0c58391517653e2a9912e2ce2ab50975098a3ea9c4b818cb35a935a79f62a26453a544d52d4ad3d77458c8454fa4aa4cbb3148a9763198aa786abc8c84994e5dc655e1198aabc7d90d578468c236a1e3ebba783b8e22d4fb46a5c46ca40ee68cf52ea710627cb60fa46a7b1911b0d4bb3ca79a27dc2c3e89346849a35f61268d86c541b48d8c93d8388d86aee76b90d1435215d8932e4a18a9394546896c539a2bb8f93b1a25085cad526434af272a153ca44352628c488fa7b50b3c14f0d346731f0ab53c545388d47da2bb9a8538b91f45c8fb4b49ca45c8facf12657aec2e52651d422cd5e166a10b651aae9314eaf3ec56322aca124c49aec439f64f5454e5a22ed4ea50b30b7158f853c55267d2728a94eaf62c4c12b0b43883bed411667f498c513f370fe1f4c6a75184ec6450946cf1324de3213a43b440c3695053a999ab16960aba7932689f66794e7f1327d9370599865a87688fb29e4f18d4f0b082a7451cab0d4c9137d89f2aca313a1dd4a8325e8768857a0c9313249a8d4ec59c8fb2821263d9c43d9fd4e689197dc7ca583fa64a734676465f6cf0c659c635392d8b84092a59cb5f70b4b93507f90cf4368791fc9a9b532489354652b0d1f621d4e216a71433eea29e9c5221b4751263d8fe4d0f643885934fea74c8a392e43d0c2db0d53e8f1923ea1c2d2b2d068cd519314ee3445398c8c83ba9e6ac543a7576f5)
(br 103
(k 8 14 0x8ca9c42e7a2f6320aca0e7a4652a9750b0c538a33e841c7c515170744d5ec51762ee3e244a723e4344889d3ecd493a733d5097aa309d3b90ebb8988f8835ea7c89a8c839f64353d4d626a11065091f4352ea761b448ca6a8a84849dcd50545977073ed134686194e464af5ac4c9493b8cbee9a09f45977070a730d4257c4c2e86b25d154fa1627d771f9e85da2b3d14e68868a34ef1386ae42ed27227354f91320d46106a3628830fb4ba7d7212f3b21c4b52145b0c4f8ee35c7c35896cd4c549d17070bd4c89aa8da213b3561c4c8ca5afb5086b3ec8b18a22e16850fb47e160d189a0a8312651916a162ce428c8b50c9c4588b4ecc318641c7e16187197da5d4ef5)
(k 9 16 0x11b1953d2a86abc12e992f843a64fb8987da5c8729e8b92eaf4abd43ed135293d4147dc4dea08d389454ac1c1c49546acc3d4a5a795646c4d5ec523e255f61dc2e90287898439c493a6a5f2469ac4c9aa54598e247cfb4aa5dead1037c3437cf63e2a30d24e55cf5ea20f3b0d6344ef1f46889aac86a3e8987783a355e4344f50a43532f5133265ea435a31f0b3a284cc7cb39ea1b071ea93bed2eb9064c9d0d23e89b4522255133154a434c5578fb2269d95e0ba978fcf489a770d5c913062d6c968c5a0a7b1f829bc898c58284894a7f35aac2cd0d838599fe3e27b277da5c10e45cf54a27a71488a5134969d49aa161f6413f8e33d4ab25eaa713a254832749f7d8950a1cb52ef521a12e957a9fc4a8978384aa5dea9d5983ed2ebb5c8952ac83172bb0950814abed7697688899133ec349e85dcf60e4ee1ab9172868a3cb52907d5ea8c2f62a94c4e3212d3f97a1c4329fd0a9512a4f8670fa975e8950fe7d13f592950b190634b8ac98d46a19ebec4b91f4345290d4f5232d34835cb49dc3482a26216839e90544e1a7f4282766a4b6669e98d0b50851a7a690df4525a254858cd657ad108582a6e1a2852ecb327a9f8f9f6156972ec9b92d2725da7a653263e899fc5d98e6a1fc8fa5c194754c93a4291f3ed2abb8c88751c9089d9a8fb9c85189b1b2ecfb96c7c4e90d25b594a9464351f29f2d82ccd524dc3e8a14ecd53923e9bcb425c7daeca3ce65b3d85bd54ec3)))
(br 138
(br 107
(k 9 14 0x42ccf1fca5a1c4595e3fc4c19e85bed2e1f4febf09b2e91a45c3fc8c3fbecfaa322e999332664b5059398d4e15e51a3427e767f1263f89a41a6e3e25d274cc5f9fc3f8a494e7f93a8df61169aa8c18c8b53abc18c7f48d4e6195f52c7f4589f13e7f7dc9e273d08b25e0a5f8a3146bf146fb3e913117052fc8999e5fbed1ab90fe25689a355e2354629c1175746abc9589d53a8e0a0fe8d22ea35f89f11a3caae4f6668b09f0ca50a9e4e999fc524ee2354227c3b87f3ecfc3eafd26a37db142fc7db3c7f0e25c8ff4b4b826ca7488ff231223fb2411a7d3fafd5e29c9b0d64dc8c3cbec4d8912954ec9998a707d53818d267d46c8c29ccac91268bafc12d529dcfe0fb3f49bed470d10620cb997849a9c7da5c3e9723b97a8b08d4f94e27c46b3c9ea0a6f458a727c5cb3d2f4512e1f4b9458a761c843e87d29516619f632459a5ca113e50bed4e7f93893a6c389065cd2c296b3499274d85f9fe9e7d2424865e24e2620a7fa7a2c82845c14fe1f642a7578126b9978b993867a849319e49abe268f9f45785d274319f542a724e4ae3ec317e0faa127e4efb5185792e9b0af3ea2c295454f8579f43f95ea545a0c4f84f9fd4a57846b14a11f5474913620d161f4a59088323e973590e1f546a710d2353e43824d5e7d51ae66719)
(k 8 12 0x2e42950d22652b1486ae63e1195c82e47d51c65f71f61a9c2270d5c91f44cab23f0511b1962abc999195a88d41452ca757ad62610653abc2350eb90a15195f1308d5c8b98fa270562852d069729c53c4c89ae5f6cf16a538b5176a78c8c53ec2d637198f83147d538592cd6a0faa72d63f1907f3e83ea4d6a2447d53c355e0b5468a30c6af3ecbc5788d8d88d5dc7c4984ed269746bec46846a04635a849a3424d6aaf07748aee9f0d5c8958ef4714e077126a33ec64c5ab81f5667f0b5ab94ea35090d2327d2d41f63262d5c958ee31a9d5f2f11a2ccfa14eaf9e87d1768d5c82ccfe5dc8c8daaf41868a714a578b33ed5c3e94ea362c7e26bf))
(k 9 15 0x7a8c5254b93d5f6bb1a25ca1a7a882c9c68a1a31535559931323282a1ab91218c854633338293321ca30fe4da67054865af58f90d242f512a2844ab24fb51864cd626908831fc232a8ccdea6f13313b2109a5dcb5ea12a1bd0a48cb5a35904acb5eac982c7d86a71138f90d5c8b312d464a8c163ea71662ce2e4b429e6612ea72565b058faedea2328fa268d2ad8aaf1454b63214ebb0614394f0b1516894ec5868538b529e3f1912a859766283bc7d4f0d578fb14e4dc9785a3e14d36c7d771913ba885a87336a6d4e0a79dd46164bca8ced770d5c8b9345194340d15dacc77a387d2854e8cca45990e24ca1256af538a39bb1482a1a29c344fe5aa6e539849d9a90d4a43f93729d47350a73f93729d473962c7e260da435224ed446894e13b211f60d148d454e4ecb53607f30b441b47fa88c2a72766a2649086196a9c51c4aa5c39936a796bee331f07f5990e4b89c85dd4e5b1f5384f25c25d3643cfe6e4dc4de1b2d8bc2c97a6e4bd378c80c2a39bb4439aba5da9e6a0fb3fd1c57946284fe8fa9c29cd151cde72c57aafc508a75a857c145096b138690d0af286271917289c158a4348f91f4d88fa6c4ba9d865cc145d94647e0a24e9b94ea350893a8c9f29d6b13688a6c645aa9f0d2928f942284ee9b89b23e7353c4d7e43425b594a8689729729e0ac31369b9492731f53c4df6cf)))
(br 93
(br 135
(br 122
(br 144
(k 8 13 0x41c4a8c71f2268f25a23c635684b46afc8c91ab3232464c222e8d9eb2c0de8d59857826abcde4fa354e8522654d278f9076788fab72d0fe38d757e2bc616588c8e2af1738ccb48d26a51d355794123246d1e5b1f539b453837a6a8c91aa731847afc234d618c9f8f91ea738a748f9418988d13e710e3175f88b94a57cf441d162be2f5165837a6b1f27a569fc558de7109d2fa56d466256c8baf26b9e89f2b63e8d53a442b53d3888b1175122e53837acd5e45cf46d11729caf22e7a9146ae48f97226517478af2e517598aea2eaf6591f0c28d8cb9693a4b49d8f89f276cba8a354ea9)
(k 9 15 0x29c3161b410995992a658628af46a654f3112e44d4632c62c4d3e4a94ed11238392789a861b48d9a8324e24aafc4695ecb11649d5142cda4f51aa7989131a2bf1a295246cb0576628fc2cda1fe1a0af22e7b313451aa79ca4462a7214f3998853cc44c54f390c52f90553d451223298afc478a0a1d7ec51394693162a9c8c846a9e6217153a35419c84b9051f68746a9ea289309131f69e91989a9c98afc9e94f5138871151216a8cc4e2bf0c62acbf3893d46a9d2250453a345f8479e448e8abf388fb18c31ce52a06b38aac8d1224690ebf5384698b3989cd5a29d09da2939488cb0e24657253a1c4ed394d54ea311f53c16a21c42355e9514557a0acb1454a8c95184ed146489d49cdf5182a9e62a90a72161bd1ab34c8cb0de64a0aa7548951e42254e9d32450566264a965931224c90c91bed6ad8b59bea2a953c14a2152871412173d4c97c4cafc54a829514a1ad055053254b2c14643a353a27a82a2448c21e7a829bd1b314c9923248fa630554a9cc232c5490ea71513c827cd67da754f3d09f4eafce20958f88b83c1446a1611b472e75121b5b08da086f51cc9a8c7e0a18c4f8fb31c9c7dc2c3886b5287164d467aa70fe14a958587713e27751539ad1acb2860ee43bed1729e160fb38c5c468e215c873b8714fa9ea2bf4885f9462a2bf05da8c1456d533791b3d53a444486588d53a167a99021eb31f4f5434b992224388bb3d4894f09facc7d4311b3d3ca5449e3e0ab8392e5390f1f42eb249c3bb3c4a8e297055c7ce246a9e7a18c1c4e68d0c6875fa75a32d))
(br 92
(k 9 13 0x839f6912a4869277da264855183ad42ce0e49d317d859c1d9e43468cf4262fb4350e4553d89a2c4648d3162686c6d4e85116598a92d5215397e14ea90b329d6a5fd4459851d454e5fc561a26a628bf8d916871dc27a8a98a8d45a9e2612954516a92524a5164bcbfa8ad60f3b08f1dd5211336953615062a1dd079082b54e29ceea926a8cc86364d48c95b15232184a95ac34464c5a695a12f3b86a8c409233d15630cb5a6a7b210da1b62a21c2389f3989e35ced6abfa8c7c2a489c5446c853e4b90713e5148cced2e6b20e45e6223297232b59dc8423286a662a1dc46a7d22276975aafea20a93b88d83b3c82a4222b0d243199da5d16cb13d07798a360e08b27b410ee488da37a9d1b1309912236a9d1b0711a29c47a3f411971736c66422fc828266326d5fc7c2457f0d0814688ca36425049ac3446d84da0a746c3523138a8ad20e10529c1d1386aac53ca78681dd666929e0e0827705194a2a8b0a62e8dea789a3552af)
(br 137
(k 8 13 0x45cc42253b1f2f4468b52a61a16a4ea9d4a484951530d57acc4e89d4852a2449d988a52644c94e91126b5869152d43b9269d132af8cafc4f94e3248d14f3d14f0d488990a78aa345387954c344c94e9557b2c9aa52020abe528d989354a56a21ca713253abc10e798f95e8115e2bce221caf2ad04274ee4595e1dca72be1a918a8aaaa446a4432cf229498a451a8d829561554f27f2a4549228d57d7642ad11b2bc274a921440a4d0e11ea9579545e91913a934384141cbf0615488d275031957d168230ca705fabcc217ea79ca743268aaeaa662c50874f94e234c513e5389da34c543d153a14e8526b1f5a91f4c4710a3cc529a284e9dca79ea340ee9d22e7b2720e538ee8f8a765cd522d1)
(k 9 14 0x712548b2d4234eea713a2565a47d2d9e93d25496a9d5afb1315e8416a3434c65a2f44f4e225c9f4acb5f62750520a27d2b2d12d4a84692e64cb54f3d8fb4448532245f6262fb5998a12b0d4644893b0709186ad41232d0e29d4c92d275f7315f89ebecc521a4847d97e2fd8a9d8f8a3c1ca3ab2fb22e3bafe5b310bf4e89d25a1c4c54eafe322628c8c962a745467a546322fe632d8383248d489dc8586ced4e2fc4ccb58c87186a5c8f88b10290cb6324b55186a9c4851a0ad48a342548948b254e122ad2552e10b96a457f3165a944f54e09146a9d5a1bc4151a2629d5f83b90e40a629d64a9d8a09d1b592a70975298a5692d22e53c852acb25a4c53a20407139d6d029d53836d149da62a7cb429e62514a738a741c481a7c5532bf8c8cb1454cafc48494a4296956a99888b13d909219697a9913a5ae4254a9e3295065cc522555315492d11e59d441c567271215457f314c84c4c69d24431aa54ead0c953853b249a88ba29e498c1552c583883b145441e6a32d10e3cc54e2b32fc459920e28b548a54c8c92a27148b2c409522fd22a713232cbf4889512ab3192a70ad82b2d533186abc8f89512d4ac7da22bc4aa3c2f41c43093b19accb52ad10e28292ac58388f97a3465a7109d8f9315e8a38819e89727eb2d196a55f61562a440a0e4c49ea063e9d64b144291f2165a062cf6624d431cb6b31f4eb448ca7a9891b0639ea629d8f8839122a6322a49156d64204714e8634887142cf65a2329ec9d2d153315ebed4ec3))))
(k 9 15 0x7193c950d314cb1233ee3e65ae4246b9868214919ec9df61c434a052110264b1415afb31482484d31308986dacab5022058ac30fb40a42a52262744ecf51249d135699691232465469ea421b4a91534114751484ce23351192ae91a1dd5a25cab4bd1386d0636b98fa9c2ce32868c909946956245928f0c990acc204c90dab9a0b162655c122c938a322a49156b2c1e6468c81bd4e8182826cde2754e8164b143ba4609b29e269127b2164933486324849182ae63eaf16a16a871c44888fa1c9189ab5f64644c9f65a923136591f25f0d296938a933c4c244c315ab589c1432d2e44c37aa51a5ac64898a4c6d330ca4d95b3f0d28cc7d0efb5cb3c14e712063286923243198f853933194344ca4248c7d5e2644e8993c8ad27682714841322b56a87498552963e2749929d5e8114e0486c6778f9c64a23e7da1ca72862bf1f9294e7d9dd5a55ccb192770b2af47e1a918988d11b2111a8fa048ca1a1f67124b2165840c950d578af1c44089341102388a72d67751233218f9b4978af8ba1627f4389850537255b4ad07789a363e22ecb26b1f7d822f412a95f2f86a4572bf))
(k 9 14 0x12185b0c5298654c1c5f8bf2a6521fca967c4c618cf30e0e25232e2a96b0df6584cf1222a543290a733eab210cf2fd0e32caf53c5626ad1667d8409214995ead1265e95eb30878aa862644d2d1f6ad14b41a6e908cf89acd8614a47d2d61a2489897275864552614f0b0fb1557a0442ca74565a14e632cd5e4553761829d5f1589a857e112bf29c4b8814854e5fcb41fc975f8565428b25d9ec31022b433e425fcb542af65c648a94e47ca7119498a120cfe53c557e2b2b31154988aa045098d4ebf14e67b2d5e15aa703d90e7f9c8919488d142658af538932bd0e7f8aafc24d7e6591f32caf408af26e439fca950b3e261135193b46cc2bf1195f889acc5e95ebf32cff150518bd4bafcb3448b332d52226b312ebf32d025645662b1919689aa542cf61c34232978fa1647c545218fa2a9314212f3b5349d893a6985218fa2b192528a8971b4308daaf8cc2d7e10d54a32972fc4b97e44c7c47d5212145a5e331511f4652e1671957c2d964144bafc94a2afb26a90845c9ca994c1c0af32e2b6119632eab21468236c26754c4ca0aa21599da2741545530d15e32e82226af8a85fc342a4932bd0e47ccb4ed7e81a8822d9689d36431967ae45ca2629c1ee6b13232b98f9192e616216b908b53c4d9621a93a521f428c7f3ea84cb9a82143fa850f359c843a8ca72f4cba2c4c4352e428972ce3e2329765ae59ed1)))))))))
(br 126
(br 104
(br 103
(br 140
(br 127
(k 8 11 0x17e2967712a8b4ba9c8d8cb1967545865c9c9ba2d0f3c8c32cc45ae51a1dc8f1261ad0d3ba9c4d86b819314ee371f2764ee968db5d2ea911e1aeb332d3a32c731052c57a65a2d4e32d1b08343c0d2640c930d781a0c479ae8b4bad42a52610ea90419e53217c834ec0c935988dd244092646c8b34ced4ec704d9d55232c8f27421d3a9b17232d0eb346847aa45988747a756a17a8f095818d646d371f4b84388781a6460a369b24c81a5c989378f99625c8781a757ebb)
(k 9 14 0x12d1771f32c25e3e93c0c4e822cd6b55497432cbb8f9bca891f81a4c5d8bb31e762ecc73052631c5dcec31cbb35859b1ca32ed032d13b638c12d49d5da4c2549d5db2d0f13037c6d524ecbd0a75fc7d1b5184b51f589515e9833323e1630d9bc6d2e47d4717e2a290c6cb7c4d1b3724649937474de5fd5c2c49d9b93948d2a6584ec8e3a975d85eb04659e42757a2266595443a757624cbd60a346092d47d622c49d5e9969793a6c3ba062554e5d85391f40d7e992068f8f29517e469022fcf2bd518899274da8c418bd1dc952052ea7608b30975d94f1f0a31cd4e2fcfb47d2e1369544ca793af4cb176599965fc0d3a10f1a475ac9e48f9363b94e49c90d1d9697059937593c83b94e694697429c7740ccba391d12b311a4878eb598f9bd52c310f3c89351d1601a4ca979d9e4538fb32a2eca24c8b12749a7c0e6938d8409ac40a4d16a72a232e4e27c2a93c32d0e24cd68b46e76975a9331272f49c99962234b59e8fb0ee49cbc99aaf3749eca8b12a2fcb517e4da5e7a25d631b14725cd62050e1269f234995f84f9f49758d457627c9b2ec1bc812793e971522ed3e1ad2e55c974d96c09f26e3f575d84daec8b26e545598fa5e361771f879dc29c8b8d88fddc870b6308d73b4b89da357626ca714f6593a4c5fc0d82b908fa04935c840a5d4e1673b22c2ce36459bc45a4c4988b8dbec498a761824e7619517655ca5d5249c2053f1b15226f273489f08193a9d7a8b0d211669a38de23e8740a5c4e859516710f640ae4242751a48720676834bc0d6a153591522b210e7d20e8e545033b5a9a41033b9382ea3497206371f07d6097e9313a11a5f98a6b16a8f0795a9827da4840cec1e49d9d9834741c0d46d7))
(br 125
(k 9 14 0x13735c9704163e9798ae48e842b5e3646c35e371d4b8659271d13f1335e72b51054751607598c7d1d4b8abb0c30eae25e3f31113628974d88b5c89751d874912f4d8a3d2516d78d84c5668713e5991627c9723e8798ae44b498c7d0e196954bb0e1ea913786a3e1129712a58cde3646d3913725e3610f0f4163f315c84b8ef1b06555d0f439394bc7d86304a39870f1324dcb9256731f7a8ad973574e4a8d244892e56c4c8de9abd50f0f0a492b573b85aa446512a13359379269ad5d0e55d2f1f0b925d2a2a444d24b926e0a12f5958885a2ca4cb498a829d43cde3a5053923e4b61e8708fd8c98a729d43843aa43791a9d3bd1c09e6f4d8c146d2630459c6c48cb4fe47c2fa1f2d2829d4396523f31525390934b0a9a4c6c2353a245530f3bcde26bb2168788d90f96aec1dd322650eb38989d042c4e724e489a1532b309ad26368e84ea565aa96188ea269d226b315944e5a8eac5eac7)
(br 137
(k 9 17 0x13e2e536f72825e966a331c7bace638f74f8c71314e4eef79d84ccc521133393aaec519762ec9d59814eb34297aa305b186859db1cc1418a72cc52c8d7aa8c438fabb4485ea7c9d8854eacc4297a56deaa33c90d0d661cb4cb5488528c53b049d2f52d1825d8c12f45193ab3166bb4c8bb5c93b28aaec7c7bac6cb54a36620205669d7a84eacca796b1c968b37a8915ea8c13ab36385cacc59b2d520997aaccbd5195313ef70913ba75768d065aa53e21c9db1d660fab107b7aacc59af546799cc3c5197621ea33c89332d5227ca731ca311232d72bb10f2ed12628ea43c9f9967546aa662314a3166166499d552c709bc6cea25a46e6ea937aee93050d790a629c8f743c87a9d8228f4912110b31a497a27c42a735396bdc4291f2f6621ee730f5192f25b0f24c26a9f132b3438b127290a829d3bcdc438a33389d3bd1ca98ee07b4ccb43ed253ef75dafc2f4854f8bd07d42ced464987f658d7154910f74fc914286bcb696831771d44835cec9da4ccb5484f89db5d4649d6491083518c7539a4439ae29d22a9196498f79dae64247c3fb2c5d98e9313a4886bcfd1232c933ec744ee7e2f61e0fa9363a0e7221c932cc96a962ce3663a9c35c969adee2e4429f6362e5769f16623a792048ea2493a76696b846d123497c52d133b3ea8e92b5)
(k 9 14 0x1eea92f444b0425aa38dafc90a4e51c149197e103adc8c56ccb8193313b375dafe3a28c4eaee162cc5dafccb0bb5f8c759d0c5663b372b62548d538952cc48d3a51e5abf5d8bf29c5fcdd473914608751d6d6608951cdc11b675188963d6d4e658a34e448d4626e5f5da657f3187bd42c5ea25ea732d8614ea92f48da5ec16b8658a9196b912e699bbfc28c97106b210653897ad91b9bd649dae642d75a93730cf50a34c96ad73fc5a92f4dd76b9085304bb25e6e6185a92e51cddae4c5731b5f86585194f5b0bb4cce5eb2d05997e8d5c853a245da644c952c396cc61e0bd17e8553a8ca91374c97ebb1529709b1f5622ecc15f8bb2a4c198863a9c4ba6c638975a89b32d526990bfc43d4e9b8a30974ca9d8217e995dbd45f952234bf5d8a909b4291abb2d44d8799d89fcddfe9790ae6470d0b9819034c44d97609b58aa4920c38da9ccba8cb52e2ec61aa429cb34c952a31762e56246cc31ed4e2ecc12e4d61529565a5c58972538d613a956593d166a3468b928cf3398789712e49936b914e1ec6f4c89b35d120974dcdca7b387a91b6bcdca7a883d8e6f530e1ea30aaa5a32a1c43e5a918e895242990999b92b397a81969d438954bd544e92f377f867304819fe32d44a89828dcdc8d98225c27a6c9fa8d54304734fc3d72bb5f844a9c13344a6d2e09a9790ae425c4892b21ac86288525d7a691e692a30c10aa3fcce60d4d1222491a484f832a7cb33396726d833110a4a963215caec25c923a83ac9c9bbfe4225c5d8c14bd9c3057632d2e750c360a7f0f98aa60a0a734952ff13e539464b952d70977fa6e1360ab91964dccb8e8bb40dfe4ddae0cebb40c59c3d73391371ac9713f3ec163a4dd055c88da5cb30d21f4891c902a36bd256b1f))))
(br 107
(br 123
(k 9 15 0x61aa505049cad46bf05363e29b2d28626a35f84de4296842c852d89a3f59146c903e93d82a163e27c3fa8ca789d256a7b0a32a4939534d0bf968bf2a5425ed063613651ad4bf0bf4296b058f851afc53946b514e14d42afd46548a728d6b2d19229ca35a81eca342cb57f411920a195a8d7f398980afcee3eb99ca8c47d46bf09b28d0ab586a245a89da8c9da4d7216a5fd245fcb4b4972a4af6362d7372b22269b2d02f94f2d4deb2284a72e5932116a192b512635ae643058f85649aa914ec92dabf2f464ae43265a5e93f23645cdd3b2a4b932642b586a5c49d4b23e895a91f5f8bd18150c4d0da084da4e4bad428493398ff4bafc2e41d5224cd663f0590b045483d952c50dec30378f64fcd63624d3526cc785b05420999095909795a9e3ec10978f92b2571f51ae60a1270b1417f89b9ac6c3049d49c4c8989ba3f358da8c51ae57f31)
(br 98
(k 9 15 0x9982942a713a25a50d1c939f84b4e6692742731349e8ea10e6999884be729392fad927989bc1a65a7a91746d1350d1c27e7389a4e9344aac5f87923f394668e0f2bf4982157e2fe9f1b10b1f64889ce4a4a27270be47d6c93a731f28e1a59244d260da228ab2d47489d0489ce6b6bf449130f34923f39272a49398f9742f8da932929c9490f7392e8a117d26bf13249850c4d1b2731f3d9492272d2851f55b267e2363da848f93a47c695093246c49c4d2727293c7d12ab0a147d1246d1fac91347e8e47d1349afe62a315624c47d1343986c92ae7225e47a3eab9893713f131264fbec1763a11345d667244d1da090b46c50c4d1f98aad12a914624d528187331c831269889340e32a38289b24c9f09f2e87f49a8df61a447e6e7dc748da26524a98ed041cd32126690e693a654618f0b46c4fc4d533110e5463a11622c8795a9c2ea8e631950881a6c2567363a069312d4fe369ba3e47c98a32a1a38894f83d4974b40d32147899198f9cd0349a8d7ec1)
(br 133
(k 8 13 0x2ac7db0cc908b378fe46d319b821e5e8b559031fc8b272f564acc1bd5981855c9c5fc0c3ec962b303379036491b5391f22d5640d7f494488fa92671fc45939227493fc9c22c4de729d3797e25b39143493fc0d66b50a75a845ad41e4959c9592546b968a94e65eab03ea3b3955afd1212d4a88997aac25a49a24236729d55afe6249d3720a49d216488e9e521414df5f1ea4989321c6f50849a660a2856a1bca89127722c19c7920a4d932f07f23a89a628924cc9508819d43ca4d32113310939bce53abf59b1c9884993489069539125da48a949d0331c1fe4e63cc66e1374d92752d4f495a82cca7ac9731f0de508a163cc60a07f93a6cc77d8274a159c6c49b1c4188fa6f594d92149c0d7ec1)
(k 9 15 0x3045a8bf81c740c95fcb5462fd82305eb1712e304bd7d92b4de421fea92fe631b1375f820d464b97ca9a2e7f27c50a0640d26bf60c6446d2e25cc95c87aa34970813fa84c95985248534c6c44e4e8da242064e06f8dae50ab3059917199381bcd72f3fe36975a8ab22e184858d9ec45d1355a248694b4ee321a46b1bcff8da5c06f4cc647f92d46cdf052d50a7a89dc647fc4c1be5e7fc6d42b36380f7378985d1be36a101ed5f4be274934ad450a37050ea1478d9d5431960851ad53112f3fe361ac97a8e1a8ca5c9789bc6d423fd0d5a88120c9724c4392621c8322cbaa18cb0666a715613a8ca5d8646c8daac4851350cb48189d8dc656625c90a2653acd9229d031371032b31b3790341593494d90555a24a49194e8695389d10f3320a46d4f49648a73d91d27f59415569705ca4e54a247f8d90523b3f2b24ec448eb59a4c6d2e192acd249ca321eeb29d81acd6a236b312e7b2429b206236a7a489ac8444d2429c5997e37594bcb42b29b24e4ba9e92b50738d90d46d2e17250a4e06bf14e0994ba9eb25c859936891372798c1446c7b2a681a6e6e13625e57271365f8bf5cc0d261023fc9c1bca13fc6c5987b206569753c65821514fcc92f93f233514bae4489722567b50afc1732b8c97e1ec82a332b50b048c96620a9ba32c12cd4223460a056a648c14cc206565986d2d5931b4ba9c0d3496093708dcd4819bacd4217d51559510ab9fa62b902dcfd2ec18289c9ec9caa2ab292815a848d25391139c84da4a849b9555cd457e46c42c14348aa48cb445e66818b52fcb94dc17cdaab9fce5928909cace6e5585587b2066f395a8991039ba27395f90356c9bcfd21648b52fcc12cc508815a992a78ca75471f))))
(br 99
(br 122
(k 9 12 0x1a40e7135595b4c425e82c187a242e91ac911b499fe1e5131064bc6eb21270d43cff2363fe1f31448599747d16687a268564886a5c8787dcfe1a89054c352f210a987cc68eb112d25d31348594e897589172ac5263651e4e5262efb2d20df2dad89d9c8872c446e6a9598c3d122630f262fb5495149c167518b9432cc44d6e1e89cb4599531b64aec5587349d8214649c4d664dd131770f13e51bec8ba1e4be2693aad1228ca911744c97c7512ab2fe9246cab2fc4188751d530f9890d0fb28e97aad123ecbf59c4c44853acd02284a929c44d12aba3c3e72c515217d123066e304b3978ab0fe47a7ea97d83ca54c15f8b32a59210e93855a1e5e87a2411e7da1cc354cfc103137d9136497e18713979132acfb0bec9938a732c43d6d4387ace7229c53cdc9ba5eab0b109537d7e4e9fbec21ca32c454912957d93922566254b112aab658a91a437a6a8953c3c46d0d32cd221c5f9cafe630b)
(br 97
(k 7 11 0x43c2161e7b0a12a8559693a2770d8da5c21e82a650a21419d328c9544e53a2650b3150acc4c8d221e8350b048992d7d89690f50aac82a1ea7988a13eca76089ca74a908f7da1e9925e4fd2f37a1ea108b1fca79dab22348522e26c959c2c25d0d10a9693b3153a26034c3d2a977daec26469469826494213b286630f32626f7)
(br 127
(k 9 16 0x65ad44490a46d2e0f64bc656a692424e5218983ecad394861a1432b2375b8c844d16a11578ca1e8311241b2c19c552329d65afe62127654ec91c0c0d697818f613aa8cac34c6d26bf256465319d83d91622d2f192773134a9c48d1612345ce450cc513130f21e532081d451b8ca0cbf498831ac4595c30a4c899fd422fc830aa45a849743acc9c84593e49c8c50accf24489322c4293b312ce32cb9eac44ecd20b53ea5c1f6b7234c57e13217e71499f4126bf21ce2274992f94f515992312b312cd96043d0e99a8d6ca714ebf152cb8683ece54920a8797f31132132bf988c95251227455cde9959cf626bb10549942a48508a72ce9305292bf958bf2861a13213f41d6d530514ea1050c4eae1831346e92bf989132621a48754a0c4288724d3a40c36a4d621cd42bf0a1a88a1608499b47b34a9c215322068321d26b38cb1464931828695496a24269538909eca1121a4a4d7e17f17658a7256bf16250952cb8689a85fcac7d9ca245fb04548a94694265893126cb5fcc49d94229d762c4589f4539a434a85162af31284989a45a9427d49c8e26f7)
(k 9 15 0x25ebf2cccb2922759687bec5f966959f645d0f0b3378a94797f2b26e2261efbadb142a54920a8f32e7e5f8b12cca92fd0f7dc2c40926648b524cc94484c992855993b284cb2245097e2fd9731a394725e8ea5b5b0893ba1e2757e43c46a5a899ecc44cacd764ec4982acc5428915624d42c107949acc968832acbf9788124e7e4ed2d87d6ca48a14485fa4c8ca858220c608bea1142bf98d1d8a4b5051821434959cdc3b84e53144aad961565aa4c40a84a914950932549bd66166a13ec22662a49374b672ab2fcfc3b89caaeb39b93182cbc4dccb9889fb2c9fcb6720bb44aacb310aa1a4afe160b5958bb1526b96a244dd4287b04304cb9b850cee1f317b820cab27e8b2bc8c6496a4e4f289082a46573c8a124e322772324d3215c8524d92b308b2b8a30a12ba2c9ca8265aac55885418ab4ccc4be4c49dc649d99739368508571fcf33944d1c918b5292c94485a8de9d12699598b11969d11617f193253a4cc8c24d322d69289a3aec1235faec48e32b1132b342919167052fd26c50a127566609394165e3249ca925256a4e45bd7749d2542292ab64cdc98c142ce7219662fb9f8cb09d30526752924dcb2947a4cfe72a15fc2c26b4117f3944832e824d49350afe620bf505429328d8210f58a2c5da7ca317e930b627d16a191bdcfb13))))
(br 95
(br 93
(br 122
(k 8 15 0x28a7443cb3207234e96421f2d4a84bd54214be4bcb5621318da5a95306926913a4984b61e8fa2f772591b56dfe43c4b5139cc7c56e4317598b3a07371fe6745c9d12ea3a2f2d2264b61e47d3781ce44ea3626d6344e2e2364ecf5ff219190b23a25ca78dbfc27e6e2352d1954f1f2ce4a89f9b8870854e97d4f0f9888bcb44b49a4e87d9e9373ac841b65a0fa3d90ec532cc448e068994721b337f87f12e7d14762a7a878787fccc9710e328ea55cdf478bd0582990ce8d8a3c8447c7fc5d0a0d31f45d1b511ff1b4b881d9c9ba8f2127b1b918264cb2160ae48fa3650d4756d1f45d1b4b91b47c43c36c5d332d5991710a48a2f2d0778190396ce646c9)
(br 127
(k 9 16 0xc50f74fcc443acc3dd3e59a4c918f798b2c4c89b5c85cb0526173232a21735130643378193148d970d12e59891a6c546629f25c56d37a888731443c4e7ab3ab9472364c53a27d824c51b59d5c2ceb69749826e2e4e53d4bc8c608546468f182872a8a9d44599753ed6d2f378184eaa3230428dab1a89534ecc597190874e830a54b111a43a763264855247391ee8dcc51213e893252213e67262f75c8b929cad95b9ca2458cf79cc8c4e8b97ba373113ab309f13f315c8b92369213e9523632c11554d53d4c87ba3689306922cc4a932c18c8ada24b313a7bc8e7211b44a54cb1054d93eb998876ce5553d122c911b3dd2e60ae425cc1225729ed24a287d21e5e25d232ce7b190b329c9f2a835c8cb30fa974e84ac8def39089609194e8b914f198d9235549089fabc15ef312489730412e60cdeb29912e59b244492e5988d60d2446d2e21d3759855276464dd831929a918b32a8b312a974e8c956cad92b237bce426465c653a2335712e49a64696089729e362a749565057bcc4ea0ce439194b9346082650a870269553260a5d6749126166992253e2d4c92648d132714b8264a69f488f70c69718256d534cd034499d36464c140d330aa60d8c4c99244d6d0e1364992eb134cdc368b12749f44b2c236326489ea153223a2a9316598c9f44818d2e44cf425cc68d34a9c9a919a6919989170c6a73dc1124698d4e206894d93e67919192333110335c8c8ea329a90345cda2348ea6a8931d6d2e13e8d13f551331960ae6a31f)
(k 9 17 0x86a3249d5c49a5a658cb8ccdc96996f7089aa82954c4fa466e51c7ba32b38eb572452a55c91658891a46096744a649f53c7c2ae13e774890f51a488732e1e216244972ccc1a8d2456d12cb8b93745c37926878c957112a716a588b112462954b5448268dab30da3294f314c844a9d3a1a49925b491271960a1c54d124c92d9c90508982d8c4498b2d30692918fc74197398ba1a474a8a368ea72892c64e5ee8daa34d1ee3dc33c0ec723242c18f858ccf1f14f9bc6c4dd33a8a368ea5c81ace0a78fd153d2a9038d9174741dece8b899236074fa8c8c8184c9f49529e8d8f87d49b06322335146c1dea30f3dc9b9ee11b0d466a2935240f69fb1aa2879eecb085b19ee14e4fb051b3dcb19ef7d2487704f9327b09289466c6671054648d9e899c1512c1246f714f1cc9baaa331bb381b44f85a349aa1755069468a7429753ec66a2162559dc9f1828787c7e62b901de8f1ba4a5a21c379269f0c924d0eb31626093a32449992759e9deae13a96997313048692324d8a9f1823a91b48ca3b04fa3061a42e627710a498934d8828993265a8524d0eb39b82253f4d48c27d0e53cc455d0eb31239ca421951b416624916344a36599822cd239c9379091b2924ca341dc60d4eaf05989d63e28ea6a4690c7c48e72a3d5c47e72a491f1227721d3a609245988fce64632c772cd3a609d62e0734fa9c96a1c8f8919693a609de1e27c9125a1372dada242829390b044d48f92b179ca4323126a98a311a9d2c4b93b83bd244dcb49a95d91c7c44972934fcc5ef13)))
(br 96
(k 8 13 0x7ab151f1ea1fc758f81ea999ba8d8a53c6c24d72f70ff2e6326102654e99bd4fe3fc4398a4e8992e54ef5878c504b62d24b91264c862c5c96f514985a2ea3a1f13518a129286a4c292a149c4c49ae5ef4b0f55387aa9dfe45c24d4e524b99fa8c9f85caac50a4cee224899ff4920ab94654f1b8f82263e1318da428fd2542ff0a7a49314849aa434950c4c8f846a0b3149ae5ee7311234826ca7226631f24d7217224ce624d0e4dc7e3a1724ca9c5cc7dea24c4c52150a1af713e24d724c4a49325cc85ee17331173051725393a1cceb198dc7dfe970c58c88711249d263e08ed463e935c89d06f4cb14485419ba4dea10e4d8b94645ca33494dd271f315ff03)
(br 90
(k 7 11 0x28e3e8921a216322263ea73dc207238c8fb8590f28d0309343936126895ca5e3f1d23e538a716629e931f8d88710eb129e1e08342a243e9220eb5948cd25cc841f4a1348379268544d25ef1314e65853c4d1911259c7e3613689112b11398f8b38ca76061395eccd1b40ca8c341a5631913729e728c9515c8b9172a3a7b198dc7d2e224499361a4f6126b94bc85eeff)
(k 9 16 0x1973948425e731f1594bb0c3990a1372390825a6c93136890a14dc8e731323e17c5126450a26273111740e3a6191b2364dc8c91c5dea2e4a1172970912ce4e61e4da563a4c5392730f8988e93f9ca622c73964d9c40cca53d93512b656d9212f3f0cb6798c3d72891ea618894a8911929b9b90f89a763e44c9cbd45e886b0d33511ea89a4c30e729d1379c9375c850cfe2645c49ce5ea7b13a4ca2645deab3095c0d1f9c843e3f3940e3a1ec9352c1f49150ce6268914b12d9cc7d0fa3893264b9172610854d82167f1f5c8509ec9348a244482fbd5329d9bcc6164c44c6a26d22689236970850d22caf53652442af57246c98c2deb3714244a4630d1d2668d992f54bc5c2a2855c9316181ee7b234c5eb0f22e2e4c395833aa2b9192c33d84497444b25360c22e4f54b9134d1325c89750cc6360912e4c3b3cc61f1f5388daf457637370854e66e53c7c48d324dcf25248bbec44c7d231d26e24cbd21737273179f83dcfc378f6915094729e1f1310b2f864c7c4cc3d4e24d23324918ad88585a66625f23a4fe269194924664a16367b9b8c91224fd3264d262ef51928b84e63e89d1d179f90b47c8fa1ea706987d1e62c362848cd32d21a85a3691a8491c7c9ca9e86939273458f891c7c95a4e62b914e5c84ccb66212d4d539ad9ec56eb2970ac9a4992e637318fb0ca4a1a0c9428c948e732d62941282c515942cb6622b7318787d10a2168226b5b9ca24272913d818d33394dc8c4ca9248e733150c4deea3))))
(br 93
(br 123
(k 8 17 0x21e64a9c90ae44de42ff096a9ccb87cc47f9050cb2e67290a5a828b93fe6e2e51e1fe525728953b269a414912924ca1e564998284688d268eea764b0c4ee423267228a8db244ee4305a6ae426f214e59204ed7263adc860aff4b8ac84d5cc158245cff918205724688d918a79ac3c5c926918872cea7292145329f7f94922426e6e1d54e65aa456d3653a64429534c8a9a667a2654954d12b9378a4a2456cbe2435b59d4e99153a29532c642b94bc16631f1398f88b7f85c95c30536304d6994f8a72a43ea2429e473905c9bcff21d4e0a93bb04894fcc61e22491c8425b5b44d256a087c7c879deb68910e4588f8ef5b4491f91a9d9313)
(br 127
(k 9 16 0x224c14d91f47aa49391f13254cdd0eb31519b927099a8ac660cde3e9f1375e9964f52727b1b8fa9c41433c8e3e224a8a3ec14d889658b959891a7c264b99ba2f512322e4a9173519199c8ca751e2a3310b94db044cacc18245d5e63132a23d82dc7c9b608a92645450a65cdd671915159c3d0e4349d54505105a8c3c8288bc7ccb8c9ec21e622374982a24544ce23f193d90d2731f24282d44db232323d61e11b43e7aa8a1572b353a344791f5388f13b4de335943889a3e8ca6c8f91749e328f11e89a1a4e63ea791858c7d134491947c5ca7c8fa9c2e51647c32c9340c66a28759ad42c5668684ec65967a86722e9d8f84de731f09bc7d134ed34265160999bc7d19a8acd0e46441444d9d17a686b4e6462e5671f2428f91f449512749127a8b91966cb1139cbd54ec91ea8690d21af58b90f48d0d1212c497cf4be53c65662f4459191a4f5a8ac47aa743d52aa70a893a588fb038c8870ea36ac61a9b13a2ae414b12b68781c66a2b39b85cc8456e725c9519e820537394a95158c8c2cc6b172b12069d9c89d46e42c9262ad88d264b90429556687069468a74c86d1547d166850aa8d5c9ac5c95b2aac6a226d372425f2427129c954e82e4bd35a7e3609f35cbc5c8b33ec84516464fa5583191325c8649129b044d24aab313e265665f2f659a9ea213d5a93f1916a244b94fc86362e49b29c205724c912b360c163e97)
(br 135
(k 9 13 0x544a8a1c44c879cbd4a8ae430df68987d8de897a88fae632c1055cf49ea3e95505ea1de27231667d9270bf572ae77898b9659373eccb998b932caca6b37a8837d653b2273526b271624892a56491d5e2611b5111ac15c9dcb3854aaeb2408652366a878fcc47aa268ea2e28ea0bd61a055adcb51d096aa28764bd48c93b47cf5a8ae5660ee5c877a0c4c234c989889a648922645b2682f5918226897aa32ab6084398648b049aa8e275222fa877a89d1ed862a33b47d728d044a1c46ae4279a44488d5c9de3e5e84aa645656756d0e897aaae62a70b38f95b2a24a93b1f7d896c7d2708f1dc899b8ac9f6894a94e65cc5224ec8b13b8d859a1c40858956b6206d33ba890327aacc7d83192a22a3372ce7626aa321c46546589549ac6caca8e918652366ac18f95165cc57229c98c7c5c9194e52afb618c11628f15b2facca710e378952b6a32c459a1c9689095919962cd3713d51a9d3212a43cd4868acddc588c14ad1c87b392c439bd13310652357221c9545843a7a999682fc8c872553b3915b9689ecb48b9cb25ea97)
(k 9 14 0x4f4c9729cc4c26cf530e5a9713234922065aca246943887174449948d5c8a4d649088ed46926913e999689cc4e46ab1122e52e4744491a42902b959a46b50c15586f48cb50d20c69540a5d3606127662ab304ac9464e52a976180ef512cd022cd0a9710a40ad44ed239e836d3523a8a357319037b051212737b0461aaf514c9520cac15c84d987510b9a69671b12a26c9740b06320ea60c9c265564b8dec323660ae642112b904ba64892fcb42ce3a1a49998d444ee9a59c6e930522682882b0cf54b90512e525124e9dc244898d9194ed9e9a465513d43bc4e464b4f5112234892aa36466a2b959b2425c43c74236a229f5142ae46089556d2ec38c89ec6491d3c91a5e90d8cc11566492ec313661834cb5565a8438c34ba06331d8f8752cc3aa3f2313a44a461fd1f60aac5c88fd25122e566b51969695f48d2d8fb2626133411324864697226264893f91e3063eab11259889968598da9912e910da2aa2682c97a87db043d64223eb9242f544efa6f0c38f96a172b330461a5e320c3969975147df68111f44d5644c97172b35a8a8a5c43972b37dcd4306322ae62c7e2629f1932d7227a9927b217ac8d3f17))))
(k 9 13 0x3ee3e09ca563e97878c947dfe9d3144cd1f42e1e0f58dbfd1f43cf646c8fc3d6643c2553a415210eb598dc7d2e1bc379931f23249e0a0f650d9e1f3121a32656878c943cad8c949e572d256399198690d64c6e3e97518a1132a0aac3f903193fc8d9052928cc9c82a32a350882a332720a8c9fd5648439d255907590c144c92a46cea28d03194bc7c869ea2f4a11572725c85a3ea9988bd1464ba86330f60a9c142c1097a2f5b4bcb44ed2ec953860841aa4a714e54a86630f10f5494ec989846d4e29c4eaa53697053cee630f27e98837c841bd3731548b95645c95331608a92e4564f6a713117359379fe9b4bc141dd465381dcf6a74bb263ef705cc7c025d663ec34ea5e1e32481c7dfe16727096b0e3e970b325a4ecc5870f53844e1e23e8923e97116b393a9c5989d8193f23a4351d9f9032731f91a3d622cc48cb39ec3d4eff5a8891633125d0f32464889a3e7b20a29e1f3113187882a1e3ad65318fa5d861318fa1e975caa48f8539a4c92a64213f3fd26263fd1f293134488fc85274bad5eecb))))))
(br 140
(br 96
(br 107
(br 129
(k 8 13 0x4cc17f494dc5ccf5661494dd325ac6c2d6925ccad462d45e94751106a14dc7c16a99d7d465f88b4144dafce213e5fccc1033d8d8a3c55371f4188da2f1f04fcad464dcce6e9d23e1069b17f2b4569e2fc3ec56821bc2e48326cf220c9ea42b935a7caf0be3e85f50972a31363586b36afe66930a909951d254215e79133050fa4f87d52932a34189926c4ca6e9311752932835fb145a97e08b5196a890935295e204b525d467d236bfa48b51f4bf388972669305b4f9334ed2ec308d2d6964ccb610e90cec90c9c43ccd2e8b5c851d173315e5e902459322bd212f4815a89f2bc36902a3a7ced06cf)
(br 99
(k 7 11 0x1bc3e93b46d02af07d1769290a848b8835489394654a854e4ec9dc342bce22a437d2e9e28d4f2b49ca45e921508a12f422e9e5a8a127ca37dd25122262d47d9dc842247d2864f493f9494347d106a494995d3d261bc831023ed12bd07120516af242a153c5429493126995f8459334950852a8df651ca12bc8b9f6a94186f15e49a0c41a854ec5)
(br 139
(k 6 8 0xc50ff1fd47628a93d54f4b040952a395851a9ca94d85496caf45ccc898af22c9b142a3628bd17ab532445a854f27)
(k 9 14 0x9715e50c9c12e35c9d272924e264b529e371f0ba4995924cfa2362d47d51cee3e09753abca107da0a4e4f1509f20d9e037906f57da9c7a82ea5c2ea2d12cf9787dc562625c5792e49c9782c7c27caf1029741889205054db3ea6bd22a9992947d3336852e529302ea84e6a70a5116a1a5a4ec514b15a489392f1f14733276a495f15408930814b8449722054f0593c7c112c9a49492bd0315598578e64152f1f45406f25e3f0593a9d7a29c2e5269f3fc5385ca4ca745696274c51424595e4ba9e372f44c22ca125299ae526628ff53861ae4a78fa8d532b24e618651422cd26579f49387fcec4f917273fad4c38a857c6c2be83271fe518a19392b57c541664fc9e7649e562caa915259a5e371f5384b8b945861916974dc9c2f56a61897538989ea52a0cb945d2c25d4e26c57a5c8b3888b5cc6d9e28440a6c4b906a70e29b87f24d4228d0624d72106632832b53aa433ca77a9722e526545494ed4a20ca715e49ae6b29f0af3e9065c89f4dd3a27c41abd2f5384d1c43d4811c52ea70b2a5dea8315eb967a2e67211474ec53963458a0c54979dcbc1754f2b5787d8f54cb14a707d9b97253a4c1fc938a92b4bcff53a5e960814bad4990a3a397a2d63e09f41cf5313fc5405d97a5d5e27a979bc454a99da0c97a5e3ea725e14a9f132a329caf4183ba657ec50fb399374b8979097e22c4b9f68115ea597b3e3609753897a9ccf51bd495a4c46d0625d3695abc0734192f2f53af42cb49978c533c4dabea69584b9bccf2becea912e8f897df4de0e65492ef54083f96caf528af1fc449729749a7c528a313e97a9ccf7a840a9d7a2e4c90d63c946fb25e974988ac84a31418a8419749329d2f2f57a2e670d))))
(br 95
(k 9 16 0x14b2ec5393226572256a757cc424c8792ea7a5bfc25c5d9b54a508bb29cb13e8974cbd425d2614b4b25e6e29dfe3fcb9454978f877284932ec4d9729687325d43311763ec973c932f51324c62a8f88d23e895dbfe1a2673713253c7d1312e5dbd44ba2a264a75dbfe4229d4b17247c43bd4aabb1ea7fa5e2e9f26646d4e3d4398a767bfe9607b47dea7fa9d2e3d5330fe368b14f4fa19e3e3d4af3aa647a9fe3fe3ea75d8931a6cf27a1863e9491fa3aec3985f5da1e315429695f312964b5768fbfc29cbba391f33ca3a9aa0aecc25054d58bd61a11daba6e93226a13fc4391d53c7c378a353abc24eae2954e2e499a966ea38a37fd2c998ff53852936fb14aa78fa5e5634caf1a6998f5a5d1c7a95e7f92d1ff1f0fe39abc0c2992c4fe438f62bc873abd68ebb15e47ca58e8b147d337a91f7fa5e2e950bb9ba2e1fc972ed0e25c8fa2e21a90cdd26bb4d8a32928fa5c52526bb7f91f25c8f8958baedea0933e9325ac5445d2a22e7d10e954caed5eb31564987724d4a578ff5941cdfe2554b2d2bc7d87d8687d9087b3ed2af55883b90f4994f29d42a52be521492ae5e506567d9cc498a18987729253a4c4aa854a284a4a4dfe2949d285eb4b629132420fa89c8526a4bfc498933e91a2568d9f532af8ab1c3b90e8ba6e10f332a212bb5d253225d6a1594392e9599c7c14a979489599c5e3a4b4a0843aee2f370794d862aac43aec49a6c9b90e6b3684da5d2b337a83d47d90d6c4ba548b9178fcb44ca3f2b13622e9b8f8a0a644392f170873592e7d5dcddff03)
(br 98
(k 8 12 0x8b90d45d4efb22e5790d53aac8b8a53fc4d8952054a7fc5d3e1029b294950815c9ea3d63f0d102254818ec5d4ed309b698af0995c89952ced313d5064c44c8af52cec40bd4528815c9ead3538a72e414ed397bd5f620e06cf0f512aff2be563fcf512aaf59855bd4a111551d16af898578de95052a2d43131267a95e254deb31269583ea4e2628ca97a84a9f48b57a0e9e2ac8995e20489d1dea831ea1029557ace2e09950bfc2567d1ccab49839a5542a513a509520e68340bd4284a91168141abd4e12a49cee2268b1169550a9451e5a958a793bd5f6c7)
(k 9 15 0x1264554e47ca794f2f45d76af117262a7c3c4bc7d4ec312f2469d8a756e5ec78a89795456d2f3115e538934b9f576ff0b36185d98652c5d3e678c30a58aa858e10247e2e08ea052e9523f1769897c359e9b13b276cf868d38b90f2264aa858ea51520e6974aa2e13e2532797c5ccf0d328c4ba56568bc7cee13f492a497c34879170e7498fa554226463a1e83073a38971ce3e9519e1ce3e815eb0d4efb16212ec312eb38f845c9758abc21da64bbfc2bd9247c954bacd76089869f6c92be3eaac2e8fa831473fe1a90843cdd210fb4a8fb8987d90d1e2ebb0c312abb878834acbb8bccc2ed474eeaaa892fa68a313351a5c5154d4ab4e56147331924aaee2e0544ef1ba3a769728e2652ebb1475db4e431f5392f09797ccd270bb3ba4f531375da4e30c97a4e9ba2d2f210fb5d895204891f6b14bc3435889639330814bcbdf61174b34c0ee63cc6b618f5b3593b8fa5e420c739a0c9d92f39b4c25e51a25024c8811c499225629786a9d9ef51262841029f2a5278f9cc40942a31665484849b1f1174ad2f4863ef540a5c051d35031f868a147e2ed35380a340ced2f0d1f64ec4abd52e4ecf55389781c3c47d1a53d0e47cb34b94eff29e53abc8189092a977a827a3ea727a94a3e9f3b8a72cd2112e9544d5f175d8a747d1312e2bc4ce764aa5c9f1265d92e43d1b4f9aca7986778f8af1769911f4bd028db0c34c8b4391f4bccd36102af15e45ad42e8d69712304f22d0f3b1eb2f40b4d4e13b4b94eab9572aaaba5deb2f7dc3499c0d9eb9))))
(br 88
(br 99
(br 122
(k 8 14 0xc925659a84989515990367a0c9b90d54662bf147509512cd9241a2ca38bf3d9121075159881a0d9e4c4a8acccf45d0443ca7c6ea21a552296a8c3ca59172f1073728f1b308b3166850a5a2d4a59984868b330952832ac30952c911b5465e2a5517fa5e560855fa94969168da5ccf90a9c7f829cfa2faa2b36492d4a4509923245dafcd64092f5152889096bfd2753896a435b5fa5c4588f2fccb438bf3da968f17131a892d15164ca62e9392d679294b43d94e116612a6630f2572733e8efb)
(k 9 15 0x192185434f45c4191729d4a1068b2b6793ebfc958a124c91a8e499f62620d1311b41acdfe1072b15645c4d5e4dc24d6635917131fe44d16a134c9587d8988b57843cacb31262ce067d7fa0e9e0d236cc4a51311a506ff03694269d355e34d4a166837fcad4e44c44ca791abc20e4659bfc69889a2d42a58bb1449895d5d0304b10a6b97a3a4ae9ea72d4a8c5d4a46cab2ec8aa8f2b2465994b21143178989ccc45a94ea5454455325a94f0f28f17578974c489a4c909068b94e6b2ca969ec4b852c852629d17359573dd6c5a8adad44ba9e4229f3d506071b0a7a88499f441926b52d2a8a42a74b68f2b113a0a9e8b9264e5238193196aedfebf0ff4394757851d43273fc3fd2649e8f2ba7893d3cd32fc50abc59a1a908892157eff538ac927a3a2a91abc508712862a1642aa8512ff10e49d1e06a9ed0c8ea3d1251ca6a7a811ff21508a3bfe1aa55a853a8e514459432791abc29c459a64659bfc4f916448479c4a891e895a847d1c449ad7e47435a8eff6995b0e64f502a7226939fe6b24e2bd0f4750a962ecb10227696c3c64a8e598a191c5e2629cbf0a7254c5458951a651b161f2d095cb464a2cd35384a94ed362cec4394e3f947103132549c8c2a74584a94f0f69a8451c699173b8691d0819ea8f278bb2d4afb))
(br 95
(k 9 15 0x40d132364bbfc25d038e91533c8d8e6236894da5dfebd04cd5c9f9981f68337899330bac8e6f417a833a645a8f54ca7c3d532b37f8612152d32c12b1f1b4aba169eb91f64c851e6299c3c99c7c2baea256664ccdcc2f526e2146d2d65a26c9886191a7cceff8689504ba5666f526621c974cae42563a17287a7c3c53c99a94977acdc27aa0c6d0e4b891d04b59bbfe0644cf5166c91722424a92e9d7ac8c8782aae410d0a4ebd6a2a506b25ca8c8d3e4a84e9ac972a21667a5559bfe2ebb11f32c939093e25d7a4840ff3390a566106d12bab9966186a429f5284a97b2b14b170978f84aa962f038e8509274f0991b69e8bc0c4cd214aeae4ad218f843d3e0651c978ba544b898a5df64caf57226c97106b509f4c96b210ee5ac349ca6e48d37a08cf0d67722a67a1d3725d325ac0c26c819ae4651d1f2ed2f177fb4c8b93212f1b32d4e45c1c44bae532154978b9b6064ad0312399c849585d9b64228f2191a646589b32e4295a9c4e4a5a392f174a836a6c7b25ca392eb52361b47b46e424e43da145cc549795a9c1394c9ee464bc5d7aaf)
(k 9 14 0xff1fe2562e9708b916ff0ff4abd52eb315e116af648b321e8fccd2e3d5f62a257c8cc91667d89b3fea257a5e2eb91174f90d11f52c5d4e25c48e2eaf098a770f0958ee8503fa89b69f1f86a9d7245c52a2e45dfe9f206254832469b8babc15f3129452c7e1a14257a962ea762b4c4cd0d528bb2cc5d9ea5cc8c8797647da6a58b845e4e87893a1e8b52ad44352152a1e8bb4d4e052d1d1f0f0c920e2a8b116a721a43a2ebb26e4550e2ec2ed1f52a7e2ed311645d0348c5e91681c5422e06a54790f11593a2d4eb57f9471314ce1b0f266294c914aa181899a8643270a593852c9e0643cff86ad4698ac94a7aa630f3fe1a052955432790a9c29c8e8aab54088b13647942459e499a7216a50a2c539425aa064e5f9190d102c543c6292a8b0c5458d324eb54097c90a261e5139e94729e4ea152c5d5ecb1723d4fb2d4ba25c4bbecb54086992e992d5fe20c45ad469ae44cc9b29d2ef590814669b14b39d8bb65a9434d4e2d596af0998f9f653c9729e795789b1374f3ec9d91657a9da6b91965d8a72cc26eb545b2e1e315a6ff1373c95e5d8794bbd61a20c47d7669ae4b3083458a52bc875ab2e06cf)))
(br 80
(br 98
(k 9 14 0xb922eff29c2e53e11b7f9ed4ec31968988d843a27312e5172b40e2ad722a257150c98f895236a97f9ed4e29cf5206c30f64c586952624ad1740e468aaf57e40c47d038aaa5aea31ae43847e7293a952a14f1322ac3226d75488b17ea70a314f2f2fe2a254bf52b0e1a35c93915295ae8b13da3a4ec3818bf44d2740ca90a949d3989a048997f2312a20465a564e25606a58babc22a52c354e14a5781a5476b1871527a27c9da2e5ea553c3461c0e1e1ea61c3491a7c4ad03528a561a547a94761af57e22a86a06c37f91d20630a96ff1161e52a2fe0622c9530a9452dff238bb4ca390229dfe0baa9153131179b94145d067d88bd6e26f5126a3895d1e62d7042afd324accb56e2eff448a91164ad4eaf1161a5f62045f53b5c6593253bfe2a2fccb29c45a2e53abe4624c32d13a3a2c65895559171712a525132557efb10211e731fc8b204aa1170d0fe51d169530a9d4ac7)
(br 83
(k 9 15 0x8bc748b9275e9661a51545bfc1cc978b93d485661498ba1b3d48516a50a58d97abf08a9fe52c851622d3e29245c6c93a362ea5d661171520a90a5d7ad70893991b23e7f895879ec43cf65999c3fe0a47d291fe9d46d2a976188d9172b24e45c84890878dacc46e5645498cce42976baa40c97a9277dc7cff2368bc3cf64ac5ea1efb8a87fcac46e3ef511b8fa1efb4b822b215ca2c206564483265a206372b4baa47f87aaa45262a5564acdae2e4c33d46195446cf630d2e950fb4ae623d92e30cb98aaf57ea323648490c6c484954b921252b325d532b7a822ac990a2ca908bcf495c55024a4ba12f2b525212a592b36b894a2b2b14a4b8a395a557e49c262973fd5249e265fcac8f9fe5fc3422c43a04959ec5c48dfe14a9508d98aa4b38f9138b88b27ab312e91a2a6927a8acc42ce7aa593c8596af04bb0d2a14a955f8f527c7ac7e422945293f2f11230e2a22c5f9869f52c3c48d2f1473b1dd7225ca5618bf12ec37ac7e1a1165f996a512932c65a54bf52c762ed310f49e8e7f8ff196af919493fcd74491b30c7da42d74b88dbfc27293a0596af30c499920de4bc6dfed759835d3c46d3b90b5c49e9ecb1fea7afc87a4efb0d7559277d88525c731fe6734caf6594b1fe6bd7caf45c5d4a1ae254c961a5c175ae1747a954309f592b324f230af8690d524d64357e25c7f24e7313222cd38e9852aa5948bf1967dcec5197e65abc4ec6b979f6c325f130c3113a4a95f72711646d7e29444921459a596ff236898a3938a3a5f130d24e502205930512640a8e5649c93d2c93cac408d210d4b208811f48322cba205473b90b5e2ac7)
(k 9 14 0xff5ab2c196b35ab5c1aebd5a88bbfda6bf05abfda63d4b9254bd40c5e966b513e5ea0627cbd4bb4d7e1292f52e47d66a96b84bafc6594f5fa9459a9ef52822fe0695b5d8e93059abc7f8a92f4b32563e976198e0c961b1df61a6ff31c899311524aa5c8facd8613d81c8c90a5cc724e4bacd6aaf658c715e4998690acc4ad0331d17919664b8b325d869508ea24e630e063ecb530d2e12f313d4c399af57e2a4bd17a7b102638c35497a970c3549335e98f3115240d2628cbf4dc90b2e3eb36ba7425d0321e4864eaf116618875a8876989d57bfd9630c579874f0af9d94f45bfc15e5ea2e9e08724cd2ff2956acb14908ba394a7f2764efb638bd146b913e59861a757b3117b1311b81849b4d3e25d662d57aff15e24cbd52521898871f4358a31ae3665a24a4a261aeb665a36937fb1d7e2364f4579473b8f91328e4eb324e49c4397efb3f893a2d26c70c72fa2631cb5658a32fca3c4c9995ecb4e89729e2e53e97a2c5ca8c3797ec749cac31d161567fb1cfa116639a48f9fe939fd6a18f4732d8632cb90de4b8fe5aaf49f13aafa5e8b99c845350524e561165acedfe10e5196d4e8feb530c2d53aafa38bf13da393da6ad4c38f85195f4799c0daf15)))
(br 92
(br 144
(k 9 14 0x1157f97eb517e2a53111622d4622d5f156bccc1669712f3fd0a8b6b82cd1622d1b4bb5d5205450254c6e3e971165488325cff429264ac59c6e3ed71322157abf5184551a42af4454b36488b2cd6a2673b46d06117334bb5d5e09da5cacc55031f69a9c8f89895e25c8d204a908d2069a9f2cd4f1f0af27c35a5e3e21c972bd662959613e995f845a14f51522fd3e59c7caf53bfed6123659158fabc47e62bf998d30b3a5d5e69847b2c57c4cb345d94579130711946155d66ff45cf4102cb0a5359024b967377fd462ebb046cee364588d2a55e2768122da60deb325cbf1fe37a464babc7f88b9bb4d3217f1b093cdd968b14e23d16d3027a348122d4e24e8b6588332c8b265aeaf2621e4af26e8b658594ca8b32daea99988d26625e767946c6ba2c4b91346aec116f52f65e02ed443bced024aa5e3ed3618bb34c69c0caf1a68195e2bd664f97c598af4f8b37fd444b8762ecaf34c9e8191b5493747c8195ed74f91f40cbb11a4c91540abd673b0a74de767f8ff26f276591b49ccb2bc5962a9ec0c5968e0e44d456b3336ba2d6acf)
(br 152
(k 7 12 0x15e2bdaec50995784ce0a8b54b3c4cd1b25299a2dae24e546371f51812e898f97abf6984cb5c49c65a1cd799b146b97ea757cac8791b4cdae22d1b678bf266538a74bb5d463fca703ba9e1e7fa5c2154e7d9fe3ed9e5fd5c8797e43df6cb5d821d173b1965eafc5d986ff0ee29d1621c5d92e959d97acf698cf19e8319e2054ed32fc29ccb2fe1e6bccd5f0d)
(br 168
(k 9 16 0x8545966a70cb86b3c5f88aafd4e0979dc3453e1b3d4bd9eaf09333e0629ccf868bf17e9333d7ad31fe9784b93e3689759a1cbf8b836a1c4ca668b9374ccdabf818ff19e4ddfe479868786aec5192e598b334c519a6a70a7a8c873fd66bb8b835d46c51661470f3fd2e25d7ebb17e69b3e0646c971269f1564b8872fd4ed321e8b8977f8ab45c4a69e9d94d56cfb12eb3acc3c9bb3c2cd2eff4384dd237fa7c528a5a79dd7ebb024ca54f8eebb34cb38782ce770f1a659c7d4e1158fa6f4f14af55f8933149598659a9c1ae6e9189759aedfe28e20c973ee77156ba8e1a611ae08aa1d1659a154e13e3582cc8b49ced1b4cd0f0d6786ba668bb14a716a11ba7a670d11665c0d0e97b3d5e26c9718aaf13b8788525f1f2be2ea705a9e4999599ba1e1a81b3da627c47cff8689ec7e2ea725e7f84bc7c25cd39dc3c4b94f9bbfe1a818b52949ea5eb3196978ba1d763fc8188bb24972d63ed721a6ba4c8a899a1e7fc347ac5d2e29b2343d176994d15e831fe9745c57acdaea700ee979dc3c5392eff86a0625c771f64bc7d038baed4681)
(k 8 14 0xcf81acc67a2c45d3e40d7e44d16bb06d8197ad31662cccf5a8cf22ea73697aaf04999e790d74994e5d899c0d9e8ba592b2eccf89aa44b9661ae69a5cb3538a6acca6a5d7614ed35350367828c976b95e6984babe2e46ca32bd66a709da9e1e7f89f25e063fd0f49d661274babcd38baec46c8daecaf11b4cd368f93b53b4e1a51d271274595ed781b3e7a33d0319f0f13367a2c3ed3e23e6f3254ebb22e29cada7b17598a74cd9eaf14a13999c350367b4d8a4acb31a6a70978baeccf0a34cdae6791f40c81a3f175d933459a689206879334590345d7633ca76987d29d174cd5ec524e19f535e8d781820b5f1474745853c155ed795c56c281))))
(br 100
(k 9 15 0x1eaa732d4a35c3fd76bf8187aafc7aa9d8e24c3d58ea7053a34997a8fabb0a7528a551b156632c5994e65bfc314bb598c722cd353bd42262ad786862996ff196c322ad7549842d54e0bb7aa9c52b2cd786857b2cd702652eaf0daa55dafe060a55ac5457824d32af8a845ea2a55dafc6b9ea3d4af5f882b5c7aafea2a763852a9c5289797ea7a2ad74989353b1c35c4cafd262935153abc49caf0a565bfd0e292a731caf8988190aff1328babd7ebb5987aa9c7f9366194a4bd5eb320acb12f47d66252b3539038ab5d5271047e2ac308fa8d2e6998ef55385d9a6a70a730d52af628b52a486887177138ba9c4f54e4e91348d8aaf658c7097112a35ac7cc50a314ec740d6a22c86a9c53ad55e53503524a4a074154c55ae28cc724e1752eaf0fa4d9fe57aa2bb043aedfe3d54e10653a8dae147514f55f1f1367f8a76195729d5e2bc53a8ca92d5af15053bfd7630c329452ea9d5ec559a0430e3e2edfe14b1f0a79da2e2eca793abc4e845d1ea9274a55d8578d2a90caa553bfd96264a513a5398e2cd135d9f57e2744093a548579f56622ec7093639854aa71525282764157a9c15e8153ad4a532c55af21)
(br 107
(k 8 12 0x32ca70a76189712e9d5ecc429586438932ce8232c4ad2628d4ec798ca4294b32250223651cae622945399629d8697065a7586b390c7c51e569990e899274cc44c57a9e9b2b0fb6389db1ccb714092740c29e3657c3465d16820b34692ea732c538a7618a75e9970d988639868319625d1620ccb998c725d4e25e7fa2d6a71093295966590c5419640caf47d3341a94898c740d07154088fa8ccb0afa3c4c9998e1338da1c3fcc2a386a0e62c508b6588197a26204458b38d95e71a49330714deb228d2f98c6e1a2044ce967132e06137371c4a714ec311f61845d6499ceccacb0b39da366584cd967145ad642cf)
(k 9 14 0x8ba6c5eb3cc711f43e2a13a8dc7d2e2370d31d9ec30418de7fa1f3108da8c99a37218fa5d4e4c58e2622472146a9d76f522a0954ea5c4eabe3e4a44863646d2f1f252af538a530caf0fb52853995861c55f15638255f6a510f47df67a84a54ef5294ff4696a87090bd51aaf5d959294aca42ff2068da1ec31864a55f3110e30c8fa1e368798efb67acc1fe49b1ccf4393617acf618c31666f578af29cab4347f8b3256835788353b0c57916cf15e2ac145fe834c88353b1e6233cb315e1bc8b67857d058e2bd4f0518630cb353913678439671329d8efb1fe29e1e44c87578a0a2e7da1c53abd8e8340b1433c629a5fe31ccf52838927a4a06cf618c733c6399e730d2ff18e67a9467b0c4354e33d863fcc32bc4cd8657b3e821fe87c3663594a88ba9c988e652b1c4c58aaf21e7f89d2bd8f1524e49e92cf89845b3c67b0c5a84eb1d4e618cf45516ff133629153fc81b3e8214e1bd8b2b98abe0a09745d4eaf15e4c4a57faec30c49d869753820c9761a744c440ced2ea757c7c22d5e2be3e2d4c315ea728e93a2dff1514e349362d54a13b8fa5c254f225d3b2761838893a3e974ab0c4b91aa7578af4dc9bbfc1a4a58aa6f2745b3e42cb)))))))
(br 100
(br 122
(k 9 16 0xcb18a182a79eacc4d54ec71355d84d512c12c459aed8f1315e608b316644b1c4b966af1662258e35d02c19e8cb14ec718eb358836966af62889a3cc516244acc1c52e4496629cbf2cd83355dc5c2fcee59a5a45861639a625c4ba455e31d5722f4b0fa61a9615e5d4bc3d8234caf22c4adae5f916c19992307d60afc5987d60a5625c7596895cfcc1a3b1d620c12b68953861225670f1820eebf1969729e1e7fc8c184b14b8a744853a2582224b30891f54e5fb067a32e67175d850922bf35c32e46958e6af14ed31664485797f2348aed8b0d1123fe7a628bf17ecb2a2b319640cb35fb1463897d6e1aa7878b3166af10d50b1c5496663aec5f8812a4b357b16262cc49d670f20659afc93b5c226b312f59a9d0249d3712f95a9c5f8c397a7e57c4d42c78585d9a6a7146578cd69a8414ea3618a7698539d444cf6c557a045d8c5284b9579ae12ea32ec20cb9489b57f030a129d8627f3b284cd6baa45d8cd28c31586af4083fb34a30ea4ad4eaf50ace3f390a36996646d52166294b3438a912e9151aee2e40cb318653a471f0bb8f94e59841ac59614e972ce8219654ac647175789130d3f2bcbb216658bbab92f45cc3a5a5c5298630c2bd77174b831522a323e8babc9b8972be2ebb36c0c858cd25e1a20e3e334af2ee2eb35f8af09fa454612e9157c342fd462fd4157c0c1470da08a333542b3097a5851a9453a5d2214b53acd42a96b86b9665888350d3cfb17e53cc250962a7097a9e8253c5f94f1674197a9d425053725659a2c1f4a52be5ea727efb58c349b9864fdf70b17e5985994abf5d8b3448af508fb20c4bafc2a506b3588a52243597e710973597e54a8486952b153c5d8f29)
(br 134
(br 144
(k 9 13 0x50abd86a725e9b92f5390b13315256a75784ad4f2f6189f8b19ba859a2173f89b1c588c7538af024cf55e7d5dbfc0eed3538a71a68184dccd5ebb7f87fa5c7fa268b4ac5397644c2ed2f1f619ddeeb91a630c4ba5a4ecb14f6bea757857d4a5351557cec548a54556a1231557c4dee16a699410b2b557ac4578a526d0ebb1422569122cb530d524dcb530d4af7115918a526e91a45764ddeea77fb2c538a78f899244a7579ee0af2ca64912e45563e5c8a331c4caee6f63668c7182f71761f491305ef410a37bb0e2618257896cad8ea7052cad464ad2e1632b6098ef72665386d1d53225cc72ccfabb7fafc9b99624c49ced3224c30522f7a088aaa4c113b41996a5998cb226419970b0af418a565bdd6a12361538a516ab33042cca5639332cd8247d335055e930973055e0ea45a5d6a25c614dd4af716663848cf55e4f582a73e866b04519154d87d53ad41a4cd8a982a90b54791632cc215245ccd2618257a2d4ea52c91529432c7730a5c7b8f72bd1699a4c5789da8caf95a9d72d7)
(br 160
(k 9 15 0xc30c307d58b3542c71a61fe7b9dca16182fa8489986a91764da56277155393f45422e2a91aee269157b143361e29e9ea9c4f50e10e3bd5e2666aec8999a5dc5d5e02aa4ca197c547d12f94824ce253cbd138aabc2bca153b0c0e315549124bc4dcfa9340d620fb290ba53ccb1550b358e18e6695e2bd773d0af15e509545db365f157facc578c30fa455222ec5dcf55f1387897454c322b137b822c9b91ac4508af3dd52411767b9f42c4a715ef795a2a2c4af15ebb15ea791a45fecb11a166af50877488911ee284918aabc2462a7bb041f54758889305ee156af8ab1c2247d5887d60922bb898454f7489dc454aa7b966a140c25d623dd42c7206bb1621b522af14e589ee5db05fe15ef72ec3ba4449a0624d66891821945d127138a89fcacc77ba859abf15651952578579f582244a92ccc12259a31cc132c899462467aaf538266c151a240ca939796b590499c5520ba81926a32d512cd14e24c9ea9d5e29c9b2a4772bce244a462a2d4539563055293152559dc4b952cb236204959c52e2048da462a22b3b09153c6d2b60abdee112770ee9108b8aabc48aa58ad7)
(k 9 15 0x32c57b5c12653c550f578fa66accc502bd1f7fa5c57ace7a3dcd3166af62ae425d962bd8a15f3d14e89315ae35c85c5c539862edfe6b8c5578d766c7d67610458777baec44b4c8aabd720eebb30c7b97669a9c29d13879a614aa721f1361abd8a10ea72bc8795f1317653bfc454ca14aa707761abd8a5cbdd9630c2259a5392d27f1f40d4630cb9579dd7e146579dc8b27e7b9847b94e578772fcfb5cc543dcc3528da22c7b08317cee45a949585f2e4ee5f9b5461ee22d465fd7d5ec50a33b8a745a25ae910a3152f725e7ba26af6286195ec512e29c95bdd161ee66c7ceeb96988715f1312e458af3fcc354bdd9625e3f9154f54eaf598b91eeff1123ee2b1307b44e16af0f74485d1962acd07f668898ff0b57acd7e0af52c4c17e8915e4bd16b389c2c52bdc1854a669133357e7dc558ea10cb7b98e23ecb57845d8eb366865abc1f4879ad66c711751d8ebf898a11f429d8ebf16695942cb7f83fd1645c8b7baec659fe4b93b0973bc7d4ed314e458fa2568b29cdaaf5cac47b8a10a550a9da62ed7e1770f1163d966a12c55e0cb2cc69ae61ea70539dda665bdc50838ac4a159b1c29c50982b3162cb87abe7621c14a9754bdc32d5e47d0f538548eecb7b8775fa445f8bf628d30553ba8cc7538bf7ba840faa759b05860b1285eed32bc1f4a794f3ea858eb327e294ee30cc7186b30c73395e1edef4f5083bcdc5087b1acbb3bd3d82bf6685a89da95534b16a29552f70bf5195e0fb5f972a32bcee27f4b07714a4bb2dee7120657946c5548c522465a074d156539467dc54519ee2a4ee659273f2bd169115e3e8e27b8fb1674b3dc22cb39b8b3a59f52614b3ea4caf53825f3b4b99ab30be4594b3ee760ff4b66a8ca744b05af29)))
(br 98
(k 8 11 0x27253891ce55f13122968a4c554244d5ed70a7698cb26c47e2aa75d88aa471f1239cc4d5e811862e448a8c1f596b19c858923173fc24448a8ceec35f861a7230cdb1f17e8fabdaf0314e7da2620ca720a4194f293ec2854e2855e29c8aabe8313618b13dcfb22e538a745d5e3dc95a9c8aabe8313659171232923e4ae262bc8fa8ccb1c652a523e958b6cad423ee523eca1a4a83156baa429cfb096a1ca72fe83135d843a94a90a75ca0422e4da5641a0c4d5eb3)
(k 9 18 0x304a0b3433682a4b1c598a4b357e524a517ecd63bec2d502294ff59b2c6594955982408813058e19a8150447e92c159b5c45ccd5189cc5d5e07bb347b9f66b411ee2954ea08ab8b8609667d336ab21117858ab454c17b87353d258e30c90abc4854eb302454eaf908af30deea911612158a2c4553d53acd5e1ee11a49ee71553abd531365885ce4859ee1f54f212368a80be8b4b58e892da9d32c5195e28d8ea78b93b4dccb0a3af89749d5e7fa9e433d08aabe0a5f86f22d0b4490b4552622a60b1ca97b8a315e175828b10557946b316d399212ab1c456daa953d241371730e4211729e42af408bf41521242149a7afcfe4850553abc4c94ea30859fe2ecd5988dd24f74848bb35531f053a8c9eabd6652453a058e548938c79ec544d5569fa2a60952f7a0852a9c7b9d4a0c547bd54518ff63845c54c114eb3a08578a563a9e2f3d90c4dae152c314966afc524c14585199b1554b5c4559a1ae2c59a819c8d713b49d4ea594893c2c29d865b5ae5299b15a4b1df6a10cb7b891ac55e7d857a9dae246bb1a6fb15e4bb2c5195ed7408bf22a0c22b35144a8e3ed7818af1175d94e22ebb57c4c5dbec22c1032b53abe160a32bd0250cae2a25ccd103a894ea314eaf8fb5d66196578932fcaf47e0640ccd28caf14682c7d66d7166fb9488ac0cb322a998b52bdee1fe8b166af539030a327aaf53ace3ed705dbfc61976f72bc7b93d8ab5d162eca7146d715f5d9aeaf59c4e42b9))))
(br 96
(br 148
(br 107
(k 9 14 0x14663a071712a1bc4adeea75483f8df2740d6663c2c27ac34a92f0a54f96624481a952b3d485421372f27e67a1697cee1b2d0de9a89bacc9ba972b26e4dc25c559bace3f3d50853a7c4f844c7d6681cdd7229ccf19f0325aaf14ec70a33dd039b87f27e973509196a966f23e81a5a1fca7a5a961ab50a16281331d50a4e9224d7218f0b24d039b94940c93a084da170309759a2e45c50ad6072d8f8a118f375066212e1e59a9340c95903b5d04546172d2061f4b90f2cd49d2e1abf061a54b95984acf4b530e06049d153229d5e950de4aa8e22c378af45a5526b90bf4a8af4594e23ac740cdec59585d47c9314b3694b4acac4ab1e630501ccbaa7508314b99fc55260a750c6d2a52d1b19e508c513b24d8a5c942a38acfd5217e4f8a551b144a89f2fc52a8d8b2d1460fea54f8a3548a32fca727d2aa18b8890ee9514e2fd464f845cb54ac50952fcde14f1745445d2abfa394aa1638a31fd2f0b52a4a711aa3a393d4bc3fd2d4b3b1462a445a9e8e0a74bcbc6294f4b52cb49797e12e3fa7c8ba58951e4bf0be16e76a39fa4e1afb)
(k 9 14 0x679035fa64414d395a9c2ed035f9a71718e538a731ccf9892313b2ed4f0f5790f23e87a3429e1ec30777b821e5d3ba854ed305a94f37698699ac831a69b29e4647ca787b3d7219b171870f117918a7aee1eaf24648e6261b1d6614b3dc46aecef5126e5f2965dc3c309a63989f539eea126e45ed243d375749bccc3fc5c2653e1ed2af7509473dc8bd248192650cdc48d761764dcdcf749a56822ed1f0b93ca4c0f2952e5262d2952e576af0774acf79ba162bd66a1a7b340fb410fa5ca35261770f17695a47415790f10b7bd247ba541f4617bae44b83b9667d66855bdd0b30cdc4dd0b7ba56a750cc57f0d16617261c345d9225ca462ed4b174f869cac9d93b61c3412a52d263a5264e2958717538459dc4ed2eb90a7529864bd730d6791f1428fa54b325e12a9729d430d12e8f966236a589512e3fa854b498bc74508974352624d2ab95f8772fc3ba540ee799d93b14e3bc9e5ac517e05d4aa2d8a254bf53a844a8a72954750b0d8efb))
(br 144
(k 9 15 0x156bb13d5ab3c918a5a2a996383dcbba4c5c9ea9c2bcea1d6961d5762bd1f66a652a0fe7b9261a54f49093668f747d498aa654245c499421368da9c8baee3e9f5cafc44c91cc58e12ebb7f85dbfc14f3b3fda6f704592e9b9187729c9d94e9ba3e9b69b3d7210eb923e33cbb9ba642e54e0af63d1c58c8d33310931e4692e56a1a450ae54e2eccd2965d99b3d176b114724e83154cc4c0694999e5dccc52cd2a7a482ed9a4d0b298ac4a4c55322d4a5976a720626c6b8f8a795ccd72ff5fc344cc8b13d8599e8fb0ca74141267d27a3a9be921d457cc49889366cf532bf4a89312acf0d2a701f67a4d94e9114ea5a4932b514a504fa14a791a56a12ef7206cf282934cafe1a2d4f723e0cb511ee85a565f9d6623dc254b38fa4c1fd8e4fa9e7a9923e30d3314e99cde62a910ba385fd05fe2626f22aa53fcfe14b3d28e1d5fe4c8a91fe8b34cad4e18ea722c8e91f3de6e3dd7e9923a3dcff2fe274149d2542116a70971428b1434b5393d67ad4b0a6224c4f86545902a795c14206996784fccd26bf5cb5c1413cc359e2ed1f5984ca744192acf6b8c721a59a6413a3ab5e668faa54e132a72e40799ba2cb94d90d53b3e461869d23e4b8754f5ae5c8690d27554a9d4223e25b1f5da9cc75585c932bb1365cc7cc723e0f25cc3536cf19e13e992e63ea76989baec6f13a4f8cf4a8ff206cfa48bb5cccc58891294489a44aae5771718e1769f5ca9c47d5e698b18d8cfa588d934b327d2e33d9a27a9bac44e8a149c7c35b3e0626643475a3bfc2794754e1a21e064cc4cc9d2c8ca871d53f370b327eaa96c7c1ec751fd2a1ec754f967175da657ef5)
(br 107
(k 8 13 0x9523e9ec6c5497a2a52b0b2969ec34266c5a5a7a8d94b8593d42c5e9531f899333dc8f9ef1311f3dcde528f79ac6c25c8b5e84cc9d6663c2e6ea11328f89910b93a7e895e889a16996385e8de4ba9c42cf73fd2a49d4b50885c9cde10b5ea242257aa74ba645994f29d0242cf70dec54aae6570521a8a8a12be362e45cc36661ee3363ea32bc8f89ac7d2e285ee9f0af85acc4adee89869284f78d8449429385b1c3b9ea4995f0d4cafc8985052628e8ea18a85c9531514f93c2e5604592e898db3c93c2c6695227d13155e85493f525131517f0b6392f18f0b066af636cf051cec5cd1d1a224a9a0c561afb)
(k 9 16 0x2fca9051976995facc24caf13f43d2657aac17d322a54ea1638ab29ccf050a9c67cfe1ec35c8a48a124d8e8915e7b91f23e50bdd3e28c49aecaf5981ea4c85a840fe91d6d8a859ef5d126579431563a647b87ba852b4f8abcac579435d0a31a58a44a2b4963a9d7f1319e578132a75295ec7558a911334a2c89a644c952a75088969867c8c538ef0f0bb8795e34dee09922e469b44d9e8d0f721ea769a85722ec5790e4b8a761c3c43cc32bc8abfd3218aaf30d52c759837d0437cb4a110b26c5dbfe5aa71423e83ba44a15383b9261ef1b3783de267753d051218a44a9cd349099a4caf468f722a4fa9d42b922a2548a85d9f49b336af414987f972611eecd1ee85a5c5069315508f729cbb0fab10499fe7d1968315578ff0a732a5c2d86557aee5a995fc3433c9f69887a0d8e23ec315285b1d421864351f69bfc435a6cf4d847d2eff31c61c3d6646c67c2c8fcad0d19f2318eab0a963a8428ccf0cabb448b312a32aed3247d52176992662c569a3aa61b0f23e9590f8688da1e8963b4d4e085a9d8e690652863e42c4ac7d6628ebb26e2ed4e26d072326685c6e1a995fbd44f85c986978684faecd32cc28d0593a3669cac7a9a64f4f561c3d4e1630d0894b88b132449869708b4daa61aa70335371f4b889a361ab96791f21625ccd8fa548fa1e5d9494bacc454ee254b94b897c3d4e2e444d32a49de8f0d5f8a72fc45532a105ec3d4e42c29e1f4750b0c349495f90b0bfa4c5542a521e43d475890f6790f24e87a9c1bd12a127ebf85bd58efb))))
(br 92
(br 144
(k 9 15 0x13133c186b29722f370af8bb4c679360df315f8b35a8f761c145d94e0ff25d6af7038a6dfebb33e6e08d2d536bb0a75797629c4c94e770ff4594e9b4b96acf91855536454eea723e11a93266cb25ea198a76f70958f94e11aa73b89ba464de768d26e794db3c2553b8f849ad59630cee0b12ec2c4eecf9ba2c4bb0cb54dbfda648c91a2a931325ab3c24c49a456a3dc679ee8fb4cb561d64428bb4c853abc24aed1a3dd433112e2a25ea9d462c4a7578cf69933197371554bcadee4dd3326e1967d234ce7ba7c99a5576ff5fc347b853a95766788babc4594e8b92745d5e29d177b88babd56bb09b5794ecf9184faec8fa9c2eccb52bdc348a627e7acf5a88a9ee2f54ea31622f54eaf0672bca9bdd2a47d1b2ba5abdd3e246f78baec9fa36579175d99ecd5fc4c15b4bbfda612f1f26e4bccd7e246bf58811659a5dfe3fd1757c8c22dfed309f9b8978f8a509f9bc8e6613752a471b2be2ebf5d81ff5b46957230a15e91b17b235789f5dafc8fb4d4e14eaf116bb1964c9434594e9714728f335dafc25c978a59ba2cc3116a78689930e06d367bd4538a9152a526653a5dee4cc4bbdc459661feb351a9d422049f1ac5599635a944091613d429428b5288fc6d66152598ff45a144591b3fe56a1a5a9c117379eb3d6a264c32d45195e7b852a2aa32bc4fa5e66931035ab3d7e1864ad6b150b535a5c7ba2a8fa4ccf098abcca2cc9708ad1cff45966b5040a2d2eaf95a9e0ad7)
(br 152
(k 9 14 0x10f61aa42a60aaf2ec5744db3caf5eb4c6995e2ed3e59866a0a25c6f7baa4698cd2fd2ebd99986cb09ec3d767b8af2cc2ecaf87b3c48dee28cbb4f8af5eafd3243ca30b38797eaf05597e87c7d3e15e8d59aed4e14e679ef0f10f539eea32ed871311f2f4ca4488b28c51a9cc53dd4224c30bdc47d469f23657af57e024e2a9f2ce9e8b044c7cc530e7e459ee142a759a8c49e164fd2b8a92b4c895af54eaf82b5c2372b51846a9225f51524cab35d9a617655d12b30d3458871756634cb344a9c8f94647d769f02cd9a9734d133f87855af495a8c9488985844a3c9f1474f14666cac49cfe2aa96b88fcdc42c9345822e933713621ccb575dacc4d88927e246369b4b88905452ecd8da2a9b69af45d89f2ce1e48ca497b0b4544a90f0f458bd1130f1364d526112975eb363610f0f0878aa2c414cd8f8cd8da2a979faa59e1131f1a70b2c435d265da7c339ae454894b89710aa75188ad1c8a8b12263e47c3dcfe169769af57efb08db3e46116a72cc61b2c531967787828c9749b5c5e840a5d36cf7d87ba8cbb176955f8878bb5f87b99e8b30da6770ff698fb6b84bac57e26c8b25c4baa44d8894bb4d9ebd19e669ee43cfb2fd76162bf266f769b2ca20897db5d0f0897da1ecf0cb87bdc6785999653840d74eecf2fe1eaf0ee112ff919f624c771f6cb2bc65a6ef75f8bf14e770b329ca6448a73bcec3b89f5fb2c298a73b97eaf87aec5389b08943c55fe3ecaf0c322e5e9b25ea76785ea6caf29d7e1368b30c9da9deed346845b2cb318a5394c2be439465f539dc10f1569bfc69877253375189f4b8fb214af588bd2bcd353afc6187fd4c30cef4709996e1e9bca57e0be4ba4c4ac9b45a94ff69bdd430d)
(k 9 14 0x46a7ca942d269110b49a847b85993ea12bd4eb5054bde173715e3792250895a380f31545abccd1ee4fd164b946a108b8aa4527050bb598b5818bb34c28546d78b93f33c0f761cfd96a90b53392e62acc5a987038784ba54126d79f99f032a4818ce8d95e2bc6b92ea12c4f254ace0a40c81952b515f1725654a0653a2ec591c7c8b82fd77179b9036985f99f0315e2bc47d5e9712266a357612ab109157aed7f1791bd43d4d3539ae162d335c508d358c5d2a256a12fccf24c5f9aea323e878bf14f8d916a8bd62ebb4f88da1ecf28c21c49cbea258aed6619e8b0cb9fc3c4fdae678cb87d2c619966b84a90e82cfd9e9113e46d4e25daea154bec69887acc9f5a8bb34d0f35e961770f196678cba594f8793eb529e29cc33bb4dee3d54f264891763d0d751867a2da67919e7b9ae958d73de9e5f8bf16c934fad4c222457b14931ae5f84bb4d4e3d491c7caf29f0f123a7afd7629f0f7ba344f8d35395e30ccb43c97225ee29c896b90326e4b9ee935fad52219ecd11791abc3b916d35882465f2471f69a9c91abc32cb329c779d8a708b53b4e9f0f10f6584ba4ca798645a95a6f72467b84fd26a334c48d4eaf3de9e14ea32bcd37aafd430d)))
(br 88
(k 9 15 0xa5224b30cf48d5e954c453a2e54828ccb91c5d5e29c29c95918a727d4b1769b1421e8ba558e0a58bb2c2852ac793867aa45f84fa962ed313732c50c9c3c83492a8b1fd433b52b1d8a33cbf4ac23acb2368790f8ea854ac798bec29e1e31ccf9181de1f4721e0ef5d63a8e67c8d961967925c53996d324629c53b2da614ec563a8457ad42d4d3678508f2c563bed4a48c5fa4c48da6cb1965fa46af0f714abf69853924613ed8e17e125970f1972357a86621e42966e22e46a1024cfa773c8795589f698af31d6a22e9f13b2be569eb1d42cb66c3445d2e13e12a54c8d5f176584b54f0d3ed9e21aa71664354e0a58ba545ad070d9ba844354e2ce2eab25a25cf29f84b99e9fc368e1425927e51e2e53d3f8da543f9666794725e7f0d2e8629e453a854afb638971dc48d2b170a512b238bc0c2551f2a296cde1a21a2bd2b2312a96a962ebb14e46df651ca8942a58bb1d7ef511715ea72621ef315d95e994a9172d43ea3a2cd554c532c718eaf509131fe66848d5f390bf6382c6a79cc8d5f3d89a84998bf15ea1272d353cc5960fa5299ac7142ff15e668af14a66a72c750898bdc48d1509b3c9f682ff698276accfd9a89b1c528af89bdc52b3c1a53622cc713d4598e40a849fa2a679667229c9b54bfd6acb057a854e142af4c82958ea70b234ad41f58e0fa48965315d93148d5e99898bb1f4b51ee57a9c454b25396b59142122bb2bcb252c96aecaf98a65febf8683cb3c8b8a94aacc8684ace633cff869a4a963a9c15f176581a52ea72cd8eab26e4de2e5053726e5994aa794a8451e2e13d91c5e521034dc8c429ec974c84de53332c65792d52c5c9b9fe45d664c451e5acf26e8bc8d2a995d846e52a714a4de531763afdeb21)
(k 8 14 0x176ff14a29d5e29d3f6182d67f1542d9a48d2b7fb1cb09365ab3c3dd5604ecc587058f9150ab8abdc4b9226687bb0c18657c1656a798c7d4229c10b0ca935acfd9a57b1c57898abcc34b8c35ab3c2d54a988ab2d62627e3b9372d61bdc455165387ba9d4233cf70f7b98f74dc556aff86b2c30d3630e5619e7fa3ec3988933dc9993f0eb1f61cc5563dccf4cc34922a707726dee5399e0de7f9d43fcee4dbdca738b0c3789731cafa38a0b2ca0b0dee4cc4b9674149aac3a8cb7b94e335663dd4a1fe9b0653f88b53d2e2a1959eb5869410f7274a724e3a7fa3e9709366acc22abd99863a5cb35391f1ee8fbfd873150b5c4cdae6388bb2cc711f27ccb6bb0d3a30cc72cc2cca13fcd747c8bb2c8db1e5a9715e4bc8d4e0af8bb2c8b9fea72ad76f5)))))))
(br 122
(br 96
(br 144
(br 103
(k 9 16 0x3450735c68afc0ee41c3da21ec66a2d420f65da641ad4ad15f90515945986a12fc4e94ad11866890543c4f9430745ae4e34320618f0718f13091a2e0f035085d933035f883a2c89a6452cbd2666e89b0cbf27a2eca312ea15e93ad129c334d19eae61f3510f414d66b90525d7206b47e1e975392b11329e56a30a74b98e29c99519ac539ec6b8992e60e8b50c9c27f375097e0deb9266462e4bf838c3899372e60a9b113538ada9cbb8788309561c7cbf35e061430314a508e426c8b30c4ba9d2a2fca71af034c93426c954c89753ac61a2649b087a049941831a5426cca1249a812652ea70619e6a212ec33aa857a22cc326cd72fc25cf6458a163a9d3b190cd86a06107039588199b59838cd4c91f04ba961a830cd45c1d862751f11f1653a1349d4ac145284acac4094b3745825d465da54a112ea561c342544ea2c4cc9d4a0690d35952a2c995dc1d362948e93a5ad9a5d9fe8385b1ac4aaee06995f89e99a1de1a9b0da81a641b4408db0d4db0c8690543656414b38a52066f0d4d89e94a5910252c3466a860e8b5c88b49c8c9730506b6386b284b945c1c22c6d5c8a5172814b8959cc354ed3)
(br 93
(k 9 14 0xa93b8714bc3c55c4c5589d4bc1c5583353d87a7c3babc3448699a7738a5cd38f84fc3c2a53eab0a0d0ce29708b1dd2ed383ae42a33721c9b9bdfe47cb957822cf2b141c13a7d2a30d9b8d12f63eff4b845a94295374597a09c9f66e9d43826987510ce93c7d3eff69a6c26517578d14f84fab6993445c9be0a43c3c9a24ca32ff45c839ff491164662e9512a4cae52eb30ada6ea98791921e3aaa63e11982c7cff13d2766a166992e64e1330d132bd276330f4b88cc7c5c8bd436324e519264ff0f55854821d2a41d169da38999e84fcec4eaf2a0a1eb70f119232a50fa994a8952a4994fc7da6a70b98385cc1c5cc5d378180faa74ccf61e13b5919ab920637a662e62e27c9d68d0ce21328b84ccf66a9512637a2eb328ea8a6ad13f89ba644fa9c27e6e275fed145c2e62e4b54127d32cd03ecdc24c874c8df1fa091f09fa886f1f6bf3741e6612643cdda20fa6321c5284d4c951a49be2f034d9414cc4fa9c26c7321efb171fe9991f21e8fa7d4e8bcb426cb3a39379992351cff1bc4deca6da088fa541dca2851f54f0d8c88c8de9d27c3fea64fccc11c7f1366721d2a26c874fa640fa43a652a47d0f4fa9da6bf)
(k 9 17 0x9ba0c0c5cb344e6828c9f466a063349ec0d3640c1dc9b0d8ca643f92e1729b81b44829350a14da644dab7410a14d952d181b5c2a60e265724f8818ee7d19a2e53d81a657ed309783854a5c9f0a1264a94bc1da64dc54c1d8e12340cff5489f8ca5c54a0626c9baa5fea16b903137818d31a7377fce43f9a69904dc5e07195f89f27a971033fd524e4a950841c0e3230c465069982b5c2069b9c889b453240e32bf0c3549424a93e03bb353e995fb4e3e9d12d2cb190a925da227719546d7058f91f12b47ce651a84959194b63e977f891aa42a65aff152a12a22a6ca0d7474bd1f4b9ff19233056b886a2e7f22e4a84287f9ccda86d453d275a24fa6c4f81b6cb1f86c657e09d2e67b3521b190bd2766a4e4978c896c6c4bced5210a2a973359eb0e1e28496a5cbf4153549c4adfe8690d4dd4225a75434a8af49393e9d82aa4938c349d3a4bc254a926d1ca586c649697e9ccf58e49c4f57e2fe5f0d08b2e52e9386b54a1a5f8504fa4f1ccb99ec1c30e730f1022653e13635a750d548466770d52c7da6a7116464fa49c878734baa412e812547d5e852cbc54d1e1b1953863ccc5790d4b63f031474191953c140caa946506246a9133978a58fc65051664658eff53a5dae1f48187b2ae2e4cd0c29ce645d2e5240f341a49f44ecfa9981a6c8b93243cff40c8fa8f170e20e71f26a9e5a12a51d0a9910a31cfaa786c657eb1)))
(br 140
(br 129
(k 9 14 0x4cae4955dacc06da8a2e9b06d28cde53d5b87acd760a361c7c1470d47d3645c4dc7d66bb4bbfc2cd7643c87d650520ad32661ae1e51b0e3e9f023e4ba54b199a6c12f0f4aacd76af0c68584de668ba0d8a42c8bb1566c718e19c8725c36abcc741905106a321e9993a51a5441b144353261ae63ecf13357841abd8a106a50daaf6790b1124e8da26e671f33d0e2bc61a162848367af60a13341b146187d25a4ea650630d1b9bc7c4ec8b47d06cf5183eb24525329727627e6e968bd297514b44f89f2bccf40dd6668358b5cab89d24ca3a8a6a13a47d0b40c7485d36721470b12651aee6e43d3714648eae56e1ecf2ae102834dc953ec7e8243d3721ecf26f0b26e2830d1724ac76731f23f2d4c847d0b2ee9b374d45da3e26c8785cb62e20c5da1c4e9468119e4e9366f1ae6389327c9b428c74191731d2a20c5b1ac8ba6d02392922ac9ba884fa0c41aac40a6d8a6788504b9367986a544290e6d1464d92a7d5d8519ac43aec638daab1023ea6d3b5715112ab18e895103518683e9aea313735d466b0e643aac1f49543aec9b4ed0666bf)
(br 135
(br 134
(k 8 15 0x18ec510e25e7661b3c1ad9e1dd7627c6792f671dd4658c7c12a975d8bb106c7629331264f92f2f2c59efb049d6d8a2c44bae44ba5576b31761164bb3c3ed2ec323e99b4c9c821da664d4e660c21ec8744ce68ebb0c93ed774b4a822e7254b4c9a87d498934488964b1c8da76b5c7cc5276adb3c4b8de64aed4627657b1cfb02a50f5b69b141aeb630df6cf97856d06af2a27d2944bb3d62a704d4c8bacecc20fa408aa36ce41ecfb40a5c40881a8a1421c52b1c9f358633d93b7d9842bc5d4ee4fcec9a29b1b14dbacecc31f538308a7aaccd2d0933ed45620a79c8554bcec3d8a7498554bbed9e16535a64528a5154854ca0c20c934087da4d0aa7628595326d0fb264be5c89f53a14588a5539f453d539994d25e3e10b7929f694b4b6a5a53ed27fa3a5576bf)
(k 9 15 0x2948135956bf0a54e9f70b1064a966b109d4ab3c1467d5fa6e15281419418989f44c837db144e90a448adcccb3af234d3a6b1122fd3a7d2cc96a72fb1a641916c5409793ed1306d3d916a54a8c354a9c2758e22ca31139cb0d9e2ed661067d3ec41916cf26e999529cb0cbb53af4296c36789f2e44fa8c27d8667976958f862b1e2642c5050e4baec254b985b0d6631c4e8a36298e7d18a20d134e8cf3149d4fa657e2ed0b1674a99e18ec38598b370bb4a8c72ed0b51d3c5d8a50ee32497acaed2a0bd61aa4b32ed471f18a1b4c24e89d215764cc42902c563afc629123e844da43fce53a5ec4d4f350c5638c72edf60bf3712a20d6251d6c51e5a51e4efb09528e164bdf6c30bd518fb4aaed4e2b62c54ec5167297699a95b29e5b0b1355c94725d2abb598ab2744b933a5ac45588320696c529a2766a12a8326a529027b428538f69514e3da052f0b04c5fe9f36a6a4c51d274adaaea9a9e53e8f2d4aaed7f17))
(k 9 15 0xa73ed9f2b153979fe14f3b14a1b48914699aae8153cbd9e1f653a149514a4bdf63ed3747d4e815fc345f8adcbc21ac397c2d4e7db1c26d9e0daa2c1417b334d8952054ecf958a70a762bed8f2706f5d89529aa312ad3416562f4b39a897272829fc4b8de25592a3102368d64aa0a2a28151b4c82aee1a2f482812b3328d4ec386c7d5e3ec3b851cad2e1525ea8d4ec30fa1f66d968972a6a75ea6abb7f8a7825e8f2d18b2f7dacc1f69b26607733b3a04770e69f5385d93f4f29c48d3f339b855672992a6a892a4fccc5554d9c96b0da9f29a81a8a9e3f0d5f8fb41535053bfd35968ff4d53aa914e12f61a0ca725ea7d2616b31f64be1642ca8a7295a9e0a133a9a0c97266fb58af4133052fc898583ecda99cbc9c8db0523ea3538fb13e57946830a34cafc414a341a9d8a51c53a6651df75158c35ae49c8b17a9695186a9ca8841b5c3fd2e5f96bec51e1a3fcfa15641d1d0517eff14742c354e49c96bfc29d0229cf65594b477db144365e18d372ccd761c2c21b37828519630d1870521a436b72f539f60c2192612c52e184fb42c357e2fd2f6bccd8f1b)))
(br 152
(br 135
(k 9 13 0x4fd531f17b0b0cd4fb4c21d5285b1c2f5067d88317a66a666a41c9c99afb86b3c1770d2a454b1e0e33c4367254b1d06c523e858a942c28d06c5638973ec7d844a8d0525cef370894ba55760a1459770712afb139528c542d468367b4437992434d14b8224c98b8a321da30b3158e42c4e4a962b1d0647c0ca892a4c94b87dcfd8f0b0c94baed2ab31f642d8e214cf2eda212afb1a662c3485b467212d858bb1773714a8362b44509762ed8a344952948185c5c14742da4a3ce4bb29655d4742a0d8b0d0cda289f20c5da56d3354c90d45c8baed5104f532955dcd46387f8bc2d92bf1239e89ea6450a261614621576996291d5485dd4421ca3508bda291d2f483cf6d28917a1b4689669d2f6d29913a0d32850e51d463a5eaa4c99a858c9c42b0c4a946bb042c2d7e07d378caa325485afd769912e5db241ed621930b61976a98b95f20a5da24a3a7a2ed1264cd421ccf10231d0abfb594a4e45fa141bd0abb4cb14829051bcada1d7615b44a1d92276c5224c99cb4c24c853492f41459e66326b6876989528d051ad861bcc95daa61aa7)
(k 9 14 0x11729264acc8285ec2d0750b3c3ecc983a0a07f31a849715e59b2616d723e14e85b3c26e3e4a99e33d1f53c1e5607faa66685a7441cff34b158e31ccf14e678cf27aa791c1c5fbfe1a29c12b1f4b99e2a54e63c1c678fb6388f99e8925a99324a7a5e8faa431ad65287d64a5e2959ec753c2e4ed31922fd4e27a9f2a2bf5d8c934c45d3669afc69cf4548fb6b89b5f86baa592b115134d7ebb18e4dd4229da6137539a4308fe26e655da657ec586859b244b94efb1a2bf1a608553b1d172b653b44995fb147d8a1315ae0a995cb4a1324fb5382a58e2a44fd2e9b6bbec539aec9589172b25758ac75fccc315a269853994a17d99235e5b1f7f8b311650a5a47c28d7717649a6a725e28cb114658b24509932f9b853b2566c706898f375086b14a5992d53a544b50d53ac457b3592d714f6b93f9b896a6428c28ed652a665a818b9175989b94a9f9a49bce58e31cd70c75090db4cdc2ee2f2d688d726ea72cc588853f87f5dc5c25e2e4dd4ec764afe171b))
(br 156
(br 135
(br 134
(k 8 13 0x2eccf1515f8a33ed1309f25d124aacca884cd1e263466e4aafd761a3133ec295a27dafd9e47c20ac344d454e7f0a146d3747c3690a578d2c7538b92cc64a9d76a911f045b1d42fb678c719e5d9f4fb5f89db3c4292a2fd05a892f4144a97250c6cc241513330b3c6d02448c32a6afd3d933d0a92547727e9e255869dc7d4ed30de10e8314f9bbeda61dd5e47c68c4c4fbed9e27ca394789bec4f8a14390252b442ed0e9b8d11dcb3a3a657e10ebf0a37dd6c2ad7e358be43cdc2acde458ab24487689f683093296b622e8f1363869a443b916a110569a042fcd3488bf18e45c4d0a4b54a31c8b509a43f94628d9e0de855da6451a264386d82aa54ec5)
(k 9 14 0x21650a9cc52269d14e8598b3d1662cc85a4ea153af4316265f90b59cfc5997f030fb6790b12aaa9f6d32a54e22cfb152a76287dc2cc50fb62acc8590b598d331caf62aa67e53cbf0b330d0630d2b1f44c2ccbf8fa26a79a861c7c2bcc741b145498ab312e9bafe0626a7f2fca72b291a6a4b94e28e9a9fd7ebb1132869aafc52becfecf1062cd8e4dd1f538a526e5f27a3093a875fc2c294539665fa0547b89139ab15a32d0b32854e47c859a644cc367a84c52fc628629dc628bf85a1e9e42d86b39f862afc0aa6385a9d4344c5990628d722ecc325d674aa265f85197e89a854f1f9a8fb2fc9a9a6285529ea9c8986b7d94ecf050cdd4e7dc2c4488b1bca7a4c7da26a52c8a7548bf2cc54a0ca74084194f4f44e6ac563863b14a7c2c4a8c5ad90b31532bf0ee4392e6999e2e58625462a657f1f81854b1cbf12e5fc7c2a542a72a20aa97448972fe5a1f65993d3ba7cbf26a973caec3189aafcfb3fb3c7d98e2854e17cc729c508f2875fc2c53889a8ca76788329d132273529453a058e244814b43fa8455946795fb15a31d))
(k 9 17 0x1af0b19f0517e7da3e4accf2fc28e4e1f667a5f275397ec7858c717215527df695b1d4f27828cf17e6187f28d4f1f86b4c59a2668a562852d1465db249993e4f4d64a8aad9caaa4cc951b4e1a4151315f53853c365b1f5791f1f682a9c8fb4c8993610ec925d66414c95384baccd17daedfe3fc2ecc529ea492f0b4c9f6b30fe6983fa9f474de16136859a7375d830b4c9527d3d42c698ee4fcdc4face59d925c87727d431f538fb28e1de6e990e63f89e3b89f4c942a762c34869372749baec86a9d3614e51c40d366f0d6287f29d3785b457e1930d2744b52e64847e6ac98682a65f0d7da0aa712f4f92f539461a2a52657e08353c360ac503fb445496697968d10feb35f85f88b9e94b4bd4e29d130d6494f15e53d4f0d82c2dae1525fc1415569cbe1a284fb43486b4c434a16195ea98292f49c86b4e7aa70be1432d325055395b5f84b8a764a0b2f2fdae434bf1165fb5e6f0b1ae5257e1a2bf9b92f4dcab12d68afe2614a53cdc344a79baac2144b526912854ebf06953b4e1a09f9ba4f1d15652a265fd1df620c418a3c4d428b03dd1d3a2fc9f509222fca927d02fb12250952a782b158f1b04dc757e10559bfc9bafd76034636839bb1c8e8af82b5c48eae9991b6395b4cd23083a7c6dae345239bafd8a31c50a0a2869e3250557b5c12283475ae53c6bb466ebf858106c5829a70d1429190b82b5c1329983ca8da2c5099abb4c6bc2e3abf67828c9d4da5c4d817eb29b4baecd30955dabc42d42245a6cf0be6493d2545498aa350b5c4dc919e9721a3515d93a4de16132916992d20c999a33762afe3f03))
(k 8 15 0x5faec146d70f2c77d97ec51375fc2c42c51922c55fc0c2fd7662a26166c735c628599fdaebf8582258ac735ccf19e2ccd785848946d74dc48c5d8abf81cb46b97e04ea6d46d705ca4d36bf8f89ba4637a6cab093a3f057fa5c969171325cc7d36bf5d86b94282c9d9e0e29712e6397e9d18630c61a24b99aa4ea70a33f88b52e6a1ac8b93b3c2e53e1125ca7e1a30c972fe5a434a8c74a3ab32d3f8b90853c93244a276947459a3e5fa272d9a896a242f60a96a64b993aec558ab33c28d134153ebb44810eb342afc3590e1aca39fc8ea5a875f8752154ebb4cb161e34c29d8e2ec53889255767f59c3c45dae2ccbf5d8bf34c2ea6c5f91258976958fc0c4d8bf5d8334955d91258a6e3e17ebb14e0fa4aafca75dcd61e2ec2ee3e2ee1ea769c359341)))))
(br 102
(br 100
(k 9 14 0x13781afc5fa1a24eb389b1c2461ad710f435035f836967036b84bab4d730c4b825607416bacd131f0b357887942b35f8b36b8ab2bcbf17e44a841fd2a4951222542b3638a31036b98e51acc6baa42adae40d7e9115e5f9030feb36b88927e57acd0763a865221eb312b34d5a4d966af0af28c7f8b90f59afc1d5562a55e495662445988d57c5c898db5c0a325c918b9d57e2fcaf6b9073ec1bc4a9d55657b5c8b9f692ace4e24a28caf3aafc254ea30d12b387b1e630b125598b38b8b312e59aa63611f4d8feb30b328e3e13f92accfe57ca60643c7d96687a272710b2a61e41c2a68e3fbeca8aba44c2e4f3120e4951759857c5d0d859074dc83c4c89d264e54ca58eb113650446d7f314a90f26c237314aafe1a043a546d4886da0afe060fb4c616911313888dcc50748aad8e11b4103ee0f2711b3ec3d2b3111e49487c5d2e2932763ac566bb)
(k 9 16 0xc735c5792e6b9671f0cb8391315e4f8df0761859aaca148e2e24a9712ed713e4bb0cb38f88f8716588f32d8f0523e3591e6bbfc20a8361841c14d74f8af35e4625c469567f27c4191a408f6af65c1e669d18e858a0a92c7247179383f98e4959ea122e1fd2d83aac918b32470755d260610735e675142c9b86886b5cab1970513e0f3275790d11f1740daf2354867a6c2bd3693aac19f3750a0a25cc720ad7091a8516cfa1a4e691ae83a2e20f3324717a188b45d3641c83aad0513e4b9432393ca48395e24d236b99e15e87b2c81b5c4b8972bc81a0e91a2d42cfa18659aeab28e4f89f9189b1ec9f22d9ea193a6426483aadae41cc71330f1238b8af4caad96a990ac42ce2685882acd9e34d238385dc8e2e2bc8bafe36176d310520eab5da7c24eb191847e826d69abc4dd415d869cdd1791869a460ebf0a19390b49e0a184995f90722c50a65a6cf8183fd2ed30f62652ebf0af55ac49395641c9b1c52e1c448cda4b89f2660e9b5f90f0995f903579334f91627e2f231fe87a5c828af13f2be8e950da9f4c90545c1c57a4a48e2e45acd1a24e255968fabc86a46bf1fe97095928954c8ff45c1da6bb0e61326b1ec86a6d2e26487cd43d97659c9cce43c414f6435369717e2361e2ce0abb9f82b49f2ee06bfa8826e4f131064d91b070e22ed1b0f08328e839ecbba18b39384ce86939bd370557848e86a140c938a193599927aea864707057d1cee246714b8accce0e25c99a8457aca9b142b32ca94c1e4f0545887d0c5d886a6eb71f097868bb26c4aabe0f331422ed074a8930614aabca181c945f84dd1ca1838bb0eeaf81a6427f2b1073786840c353613346c8d6912240c141ca860e8b69b3e42b9))
(br 105
(br 100
(k 8 14 0x4e52d0a748c1c23ea7878bb18a3babc15fa7cc5239e88298c82aeeb65063e25485a82949767783a9e5b0d04daec5dc1d2e142408a196a146d06d978c582a455f0309b9f739244ad8584be7249e630b25e06b94d6c94cde5b0d21694c1c1ae0e576622241ae7aa59cc3d4ec704ccb60e0ad82abe3e0e661a4e97196af11e838972bd5ac78590715ecb5d93310eff1514c60a43986af6290510542ea225f0b25f0d4bb1c24e96a569785a0a12b3986c7c868ae98aa88aed458e3161b3136c3c5461e3148698f2996c1d4ea9)
(br 92
(k 9 17 0x5797e0bf56a659f030cf43e06146a70814b94abf23eff33c5d91252c3e1a17e67c0d0d48ce43ec47aecc57f9335782252351c7c86c3d4e414a324e53abc8294530e070794aa422c86aa60e434af2944367e133032061adfebd436b6970772f4de40c55a5cbf4892554c1e3e24654d0d031059fc7c8f836a349965c3c434da14a468e234a2d0d4b8952469f9b4a94786190d36a5e3e23c52a1d96ff0614a88fbfc47d33032670d36afc6188f93547b0c911852a0af2fe534323caec7ca3a8626b3750d2351d1e8fc0c235870d3688f494c35490d10eff20a2b4ab1d4690d2ff3ca3d17075d91f43c2466d9ba1e1dc812963f0d11f5488b2a22367a8105dca51a24481a09b429305998af94aa61b075389511f4ad2ead21a9b09329497308ad1366f4a8af24c8f25d7b33041cdc51e072b5e94a25e958779bc35362345dc34a515d8697aa183a2c47c8ecddfe8394240d0752826cbb83a555a2068f08b8789781a0ea15eb0c41d1d0c2ad378a720e8d4589922e0617f0f2568f8995fc0d0508b26e4e818a130c1d7a910bd4766e8f91f29e1e2bc93aba9b08f3093247d86bb2862ba7947a2c57936bd8384bab4a5107aea2c2ee0e8f91f478975fa6483897958978fb0e0626c184ee971764bccc20c6b4b840a5d368b046aed365292ec30a8a052ea7869b59f21)
(k 9 13 0x8690d87a9c14b0d53afc25c8923a8697ea553b1c8e93729e1ac515e85887c354e29d8a18a53c35035f8c50619751252a9d8f2d15e4b59e2fc93b3d7a4e5273fc879fe8917e7d9fe970c329cfb96818d02a79cb3d8e2bc4b986c723e47e46bf12a1f4c35fb3e069d0c313261ab44c85966eff40d86bd678618c32f52f1f14e9385fc949bb0dfe494c381b3d3b210a3146958a386a5d86133295869541481c9d5e3ec25d12c311e10e714d95165aec618877db15fe30c57aec9b8fb97b1457a5ecb0c586843aecc344a9e1e1f63ee669d11e7d8fb65c2c9b906658a57db144493e25c89498a324f0540a9d8e25c41d06af2849b31c4fe1a4bcc783b2c4b87fa0f334d8ff47c2bd430761883ccd8e11e4c58e06b97b1caf83ccd969d099a4b2747c9bbfd1e24b1f13e438a58fbfd3609991c1407b2968f2557c3c478a3a3d162bc1b461a3a7e8f92bfd961364949965abc30a3e949162566651ca89ce4a8f83aec4bd8e2ee3e47e1a2a22b68ebb48e1e2bc732561ac9b86b0c56e8e4d63e8688795e8d91aec1ad2997a1e23440c355ecb83a9e42a9)))
(br 99
(br 144
(br 84
(k 8 13 0xa714ebd10f4150655a2e6890514f0f9697acb1661af2d46d2e20cab1fe398963a94a9768c3447a0e4ac9ba0d078295604b96a5cab6b9052ad963fd3723c7fb5c569ae82957070ab8384795e6182b2d3a24e13b5b7fc1411e55a3919978a8cbc155964ec9e0a02ac36a35b07395cb5fe97097a6a8d968868e66b2b27b82857c15970753ccc275a243424c4fb0cd655c1d4213f3735ccb2cc0cb4b8f6936894f0d44c30d423d8c313ed155997079692b32c37c1cc30cb1ec39a4f0711ab349b445987332e0ea782ca48790513b0f5390525a4eaa30f6582764b0f528619e4998afa35a27fc14ab8387fc5c12d46bfd4e235a30512510ed13c8a74e868b2d2511aa7a8c3d66bb)
(k 9 15 0xa52728182eaf4bf40d2e9d05ea2c5ea0e662b4bd6192b12b41ccc4784ad06af8991359c9459a2c2cc8395916a712516641a2765a5a0623c2dc4c639cb0d3acf0e25086b97e415973345c7f9593fe0e82a9cd243486a06a12cc86afc7f87b2ce061667d86b5c4b9562b27fa0c7fab271a58ad5dc1c7fa0622c7f9f60ecb3c93322c5299f130fa1e64b0308b2ae830714b170d24354145e5212e5d20e9317e92a2ea53c9c68643cab35c92acc928ab898cf20f339ba8487956cb20e59a8f490b5c1d5624e0b2993859d05170ad2fe4a8b88bcb54a23ccb1252e9967f4b50d598295971714f0d4288ba4ab30d74b9255997449cb32962ecb4ed1c4ea1a2f49d142479ae5fc0c518f235cc30d4b896afc4bd0b0d52ccc4dc9da0d5a4dcb34588312e41c94959668b4eb3e32b111b5296608da84710c2388b28d52afd2211a9388d429a45290d469079a90593ca54e2343fd2e4b4ab839e57629c87a944a4938fe7959a859e4344360a692067fa0e2e9e43485d20689a0e933cd0c21f3d474f32758867c4c0cbafaeccf3895b31c3c2accf0e246aee8218618cbebb9ac1c6790f41ccfa193333cc640c2ae0f3333cff5914349e0633e2619e9ea361f3926e33ccba1a4e19f430b355c9e260b19ba84a1a4eab1355d996bf83ca53ad1))
(br 104
(br 135
(k 9 15 0x9894ec923a1075d8633163b514489ea34c514246d46629d089aec9a98c5f9668d4e947588599566f628246e33d2c46787946889aed8a14e588c351d765d2266fb4d05122250bac842d2798a9c226a346898912a34293108f5194f5148aeca08f2b164cb446d76434828db1da890b2ecb1106c517662c34564a8b254e32576629b6ba1635112a5890f5d4e9471475898b0513f99a8e32c8985d665aa909d5389aa7576678ab2fca714116696a6347112ff4d53a23cbf2cca764aec44d76538528be9d1e566cf46855a54a10b35082cca396a254a2354e850a35f89897ccb2fd561435b4c54e91061a9d422ccf221c2ca957e08744dc47da873546855beccb142a705f3cacc59877528772fafc729d8591b0fb4394a9d13a1dc8f9f89512aa732cf610e9d4352d475121b51d59aec21d3a10e23cda21d3a4dcfb44d665a08f3998643d663b0b54889a253133c5095253887598b34c5574708d15287598a767cd45385fa265f29d66810b32feb6112ab9b8ab8994e29d2254a958b39)
(k 9 14 0x29c828fb2fca764aec4a57ec51f642c4f8de5f8b111abfa8bee529d27a3ecb35d927588bf17ed714a1e56244ace162148910a2facc5fa958a159a898b0d26e4dd7f0b988a7bed131665f859c9e2617f5149df68529e5357e9392e3ed769194cb45f93a15664c9c26ac948c34ff53846bec46afc2fc4c5fe86a9d22c95d8bf0a55fc4c4f97e5585f598bf52bed8a32464acc97cdc59835a449d4dd56d716607762d6d4a9fa6e13ab36bafe173910b8e8892c46bb146bc2e5a1f63edff331666bc2e621f63ed8b474cc9b8b32adaf0b9c937192b3156d70559aea32c66f0d3fc315461ff1d43562fb1f630d4f3fd6705a8896c4c2353f0859686f24d1b4f59c14a3992528de2953e9fbee52a912955844c7441d7e1433722e9b94183afea3294e9054742750d50886cbd9225eb382ca5523151b42c043a0d530d9baac5d8b34be16c913a2368d5d859c744dd4b1b6284ea373785afe722aca911eb11622c54232d56891764bcb4a3cafb5d62274276a2b15fa5c5a51e162c925dae13aab659372c49d1261299ba4d2226f294ec2c5248ba6f2948b157ea5176069419fd62162bf292c9286166290b1262a8feb1314f20bf85ce5291298bd6d3a35c8ba4e7f23c62d3c629632f54acc2a2bf5d98a14247ac43599655cbc4e87f234c548afe530717695a0e1064e8f2a159b3e5b03))
(br 100
(k 9 13 0xaf236b1085cc61e27f0b1355d8579f617318dafca685dbfc9b91a1d4db0b9888915d85a6a05197f6585d74da46cc61ea7098c6c4c63687acd762053127a46ebaa185886afc468869fc94a7a86a3636a71258788d8d836d448d06d46905434ff1b53aec2bdae49457c3c92c6d7e35d5b2ba86cdc2a26d98857d76b70f53c2d23390ab2bc2ae2ebf04d25502b30898b91622586a1858b35d8972548f15641a842292ad714993a3244cd717e16b323285949464a4c2d668b58838c2c38d4541127a094129916b13c8bf0d75589cc9455c5d7f0b11785885c5daeb10ba2aca5379318baec6b8975091229ea135e522a2ff1625797f0b9895b1565dc1ca6ab73906d8591b3187a9d232d1518c8fb25a576a26b1ee6243519119519553ecad82d4443c26bfd47318d9172cc87a9c29e361473aa9e5b0d5890f41c4b55187cc49884da8acd7621ea7294a8a5ab306f2bd2f53853cbdae24ab315a968ad1b6baa787cc4599314a84be631b538b330c9b95e97a1ea7968a186ce61629c44d4e6ba9f2d14ead16641c61ace5e35cb357c0e52a9)
(k 9 16 0x13b0b127053ec2545597e4bd254e7d8fb17e7da962f2d0a78292d7daa45fa0a415514e90554947142a596c0c8e8972948986889a245293587a9e1617d8a1f6b3226890bf86886975124d652a731416693226162958a3ec61c0d9e7996833e4e29cbf4bc3c4ac92acd9f030cf81af42cd0a938ad99f354b8cf1bcc381cb4558a353a622fc99af52e24a53c3d662cc51a9cfb2824ed8628eb37dc4c59c0d9f394e886d3c7f9512961a87a9c5f9ae5994251c95196ada6e86d461f171477f85dd4cacc361efb0d72ce4a7d8ff4589714a4b96667a2c5292e59c5cfb408a399e5292eadbee1a7916696aa22ce4a998b4bfc9f54d517d8419f6cf24aa8a5ab316625cb3a39312cdfe4b54b1787892acc20d66cf4b45999e5ed46069d5893735c25d42599af251666b821d12d785976c30de2162c61a972ce5e1ecb3a79312845090d4b86f205672f618a32c5ae10250acd5e12d58d1c58859a3577517fa9c53e8e4b4a8aeca8b15fefb12e1966b9670b3150220b4720441b147f89782b2c52865d7c276b27fc94c34bb5c564ff92acea211f2520c4ea5cb35086b9ff2512e5994a7fc5d6303153ac91e255f64bd596589556440ab35b0de49946accc54e4944a89544bec618892764ab30a8c5e5ecb11a4a87330d46a78584ecc42254e534a5658a321d67515d88325ecb1064bd971710e408815994afb166a76289d4cc295963fd6717166276a3acc99a8ea596bec9681861aaf41886cb52ea758c3d5319))))
(br 129
(br 84
(k 8 16 0x23eb926c4aa4a4fd234793624a48e2f2159abc688d13253648487a0ad1478b111e439279290f48e2f2120a43d0ed159bfc5599215996aa2ab6888f2bc929a30f1a2ab90c1c4d814682d44a12963290a7c90abc464d14489d4da5e3e47c82a42ff12a414c564a42af5982bd932913e5dc860ec31052ecc55782555f1724664c1e523150f2a2ff25425cb3a89517fc163225da208ba1ac957ca45288f7f91748c87a955f1958848d5f0709f2be0f3316691907266a54f90f24e8bc8c86c1d5eb124621ea541d3e43c82a1e91c9c8796791c5c87c1d5ebb90b2c10e5188fa166f6198a58cb45898b236888332cd119661cb430d3aa1908c3142c529e8fa1c62a8c17acb91a3f2114a2cca53fd96484895e9254bac6322bd1f12d599293452b0b15e3444b5a2a551b1425d2513659c5cd196ac592d7)
(br 93
(br 104
(k 8 12 0xa1cb4324794692d0cb91a764f390b31bd1a51d4345851d33439684c9c48d4ec8465972ac8564f29d3792d64d44235294e8559271fd2eb19692707993aac1e5564ea343fa4e49894c9e469790c1c908b311a9d87849d6721828b3243053250e27490a1a9b24226d3b1f1254e91f90acd2eff19605cacd0790a364615192a7432cf32d11a519962649d2356739025d97273c821d32b32751b218783cac4b382b3c5ca361731f12f37948c92829910eb112a4f483b1532588b15445f26e8279968930971bc9ba0e933cd0c4c9728d08d2c5fe45d6691a6e420db2325c26d0b5443266ec53692e67a8c1935183aad2226c15b7fa5d234dc8450e429912642d0e4b966679fe26e8fa6cc591ce426ec64dcbe4dd07498c591ca53abf)
(k 9 14 0x65b3c4a9234e84d9c48b9169596a5cab28291aa24dd0726e83a6452c5e5abf0a55f8cb2fccf21e8bacc879fe67c34f212e9519ebd09567cb5514ec6432d255999e23c92acc0fa9f23e4e50c45d1d5ecb8795650c4cc7c93c1c3facc7f95e4e88b3ca6d2e24c86a94b31265290733ca538d0c4b94a45c96c956641c9748859a467d4ea6c9695a428972cd2333d3b195fc845052e233415f90710747e8b2341446923a2afd220ff45acc11ead8cb3c126af27c4993e45ac4e30f030ea2a1a7ca3a86af83aac3fd0a0c299368b11326d568af1178c9ad07318879276795ecb2870722e618914f90f4654136c7ce214a588b145986ff4da5c3889912e52c5d0a2b5250ad4b89b52c5cf21e4870992b63e14b512be867113386c6446d325451d8ba6cdabf12e529662ce4a4591f33d0761848d0f8bacc5799e8b42867a1e919fe9921ec3369072648399e8b48a3642b91965997e146b32fe822cc505669719682abc3fd16136af6584aa5d66b114142951368b3166990daa53085992a8558afe5a20e2553665a5c23e9b82abc3ea5a8688fcb50d1f52a4b421b3747e1662ce483a2f2936afd22c9))
(k 8 13 0x518ff2d484bf106c5095599ae22cc390b3c618bf9192930d6628292accc367a7425aa109996b5d9e48c6ba0e8ba0c919231332d83aad961234aa744d8ee915f835d0f52b2c4bafc41996cf1235f996106d732d9e9d8c84bc6422e0e117434650620daecf23241d5641c8ba5d36bf28e8b9ae5264e8c9195283e9e527838712868c9ae8367b2e42b1246828935f8b324cc5122cf9c90724e26d2e136bf83ac459830c650620c5091a31c948ca64f620c43d2346acc4692791c1d1622c83a0c2661a434aa205252648e97081245164ca3596cf90ae45445fa86162858a32cbf14ad71427520e1c5ae931425f9513cb144b9ae658a135ccb42ac65a4a494b5c6b86d5fc2cb10da2fccb969272fc22d465f83ed260ad79cb1522c9)))
(br 144
(k 9 15 0x5f967172a27d15a51ccf545968b3f85fc9447c5c41d968b389e433d5a19ecb2b45fa74e20fe4fa0e67b2cb393a646792e45ccf65827d3b2545d7e495172656719096ac50a2548d24446a767226e65ab69d0cf9aa5425c8f4e8ab5889512eb10cf3b88f8385f30d2e9dac9c419f3527d2a25cff0839f45f21ea24bd65627f0ee4793d4a8b32ac3bd6d3a1dcb323c4792e2fd5612e6b19e4b9dcb3ada7425a56d28d3c853a1453a442b8cb4b923839e44789153a742ad223690733c2ce8e44e468d07d589c4f21ac8f17e714ed0c33c5ec7d2d26a7a235224b43f91b3d428358e231d1453aad3b351666794711e59cf51612333d073cd14ab4ec9d32d1151368cf2ccf21326d1e4c30f236d061a29c245564fd1b4bb441e95136a7c4f51e3690755a2c5684593eaf9e8932acad27c4593f59a888ba7cd122d62793889930d1b22e53abc8b344689e48399e599454887b33c53acd0a369d441c839229f20ed122e6895b3cacefa4ec0de772cd0a554db4186d44166d1a0845d04d15152229cd114e35a2ca0a2e25ca768acd0b3d46ae425a8d226ad9e5515990723629507a8ae445d4a5cb2d3e32d132270720f2d0d1369661ce0e9d20f1f08d658cb1a26d9f96610e39c94b983d451e41c83ae425646a89238993f8f9511321948d92d1e0e8f1323d94a294de0c24ec944ec5d1a0f32545ea2cb043d1d3254499378ff13a21d1b479292332e2eb3579511ed2325aa893ab30da41c7b2cc6d308b38d857d6d079686d48d0715eb34e8b341e3e1ec21e8e9a95b7f84157acd07a8a354ea9)
(br 104
(k 9 16 0x1054698b3f1928b0bd92a3a869e4468f28e92520e2b66f10e972ae3a89a8a7412e918df699e96217f6962aa211e598972fe8618c4b9c5f662da5514e88997e9d20ec54889f21c4f94e6f234ab16261a5c44d1a558874ba743792e55a451227c9d2c4c526a9398a9909741d47a19471bcb1a894793a6a10ebf62da42766b593c93d1468917e53b14b11635104c97c875f859c1ccb50d5b4b9e45f9462fd3d44d4e9164cb42c4c54484b94e4b1666594e6f4c89712eb11515fa8d920bb2d06b29d1a3165a9914e2fc3157ea31052a8892e8c536a9e5ac94889698cc510e4b4c69721662aac51853da5513ed0e8d1f625cbf3182fafd8a1ac91468658269bd4f3d2fd5996a653a2a2b31fe2349d929964b49d4aa3c1dc46a3d07928770f637a3e6e65a7c968bed2c86c151a46d514b592a754cc44c86594e994689728d92326ba09729d728d13e53b161a18a8908d678adacd2e538c55fa644b89bab69751b265a1465fd445fb14544893163a869945598a4ccb433e2625ccf7d913658ee0d69927ab95f89753a345f91f0eebf5195d4f444cdb2d4354ec94886491a87146226269f2962cd238988dc352d64a9d5229c972fc44d564d4bf318bf858a72fd8a5f25a8e85fcb68e33c979a84ac9ca9235fefb4e93749c59a1c0eea92543b9fe7e47d1349e462e52721d669f0f61ed464f8c59184ca1d66bf15b439354f9135193a42cb3c9d354ab3c9e88fa54c64b455c344acd51a564ff21ac9197353fa5cf339)
(k 8 13 0x3c97e613145197f518689517e3ed175995b3cc343fca58ba756229445d1e6594e23ccb29c4395928d4f5b4494a45d675112a3ed0e12a8d53857a5459a1cac8a2a786857a562f3114a2962e59ac55319085a7a9598a32262a718a4a8af58b2c98afe5a2bb3126209a9341350ec54c91341308ad92b1758cb5664d43bb1416658d0c5fa26c5a09350a095b98a9ceec548cb61a262a8acc162776593159abc488b38c89fa2f2d22c82962af98a3ca895145caea5a4b4388da8728d8b0d98a9d52c9))))))))
(br 134
(br 96
(br 107
(br 123
(k 9 16 0x5191f215034da24b9132859473fca8cdd37210fe8f94b579472a281cdd3640c5295f4b8593b25d0312e5393e20d5f4b9aca49d868ce4a8a73414de5622b3b2bc94a9494ad4a491b418c79b849a8c94a95a3513f846d2b998b968ce4546569dca4264d14ce72172d19893b546534b10a1ed5e1ac51c6ec62d47f926a32be9b410a8a0e364c4a8ca4d624ca52d4f7374689bce451d04419469913923f4151b458a2bc528b5578b1264a581a0c94852da48d998794c9a2938587f96a27e824d252909a24ec6893f1ba0a0c25258d04fa12485335329520620494a54fa3348514a51c0d325a969277214e44ba07294c5a3374dafc4c9225c861cfc42d33511a2a5cae622d440d514d94785a64a6ae6422bc1bd3720c954d851c0d8a24cb9172af85a645cb0c545366293b2f437a4c95abe16a79c89328f03041abca324e762074729d374dd4417295344a5a9d270b94c145195e9c8a32be621864cd26a523e30d412f881a657e1dcfea30b5418a0985293eabc113399d92b4987d0ca8157a9e6a24c6f15e37932830d61ac7f9db0c32a56a754861a5c4b912a717f030de0faa55f85f1bd4e930a5a4cfa24d4e4a44892653a04a941abe16c9)
(br 129
(k 9 18 0x4fc8c28d1a20d36bf10e5f9464dad42d536141526beb6a349b51b244d9524cd3e1074f246ff5189f29e7fa8d731925225c9ea6c408f6a38c88ca8cbe4644f94620d373d08d51936bf11951c16a226d9b1f136549194756616a9b11666ace9e0deabacc4bad63e12eb316a9b5fc2c2a6822a6424863214682a349088d51c64be464344b928d1a8ccf48cc842bd36bf13268c16a215290b259a11a4d8b9a0afc33682c91461065f8f2579467d0f25f89751ae6821476d15e7d0e241a944f97eb999c662a234c907d5f9a29b068a8d1a11ad18282e537b6cac9b5fd442fe673515e28e3e0a3359f4b906d52972d15fc66521525990516719a79bc4c9a31f23e20b19a7abc5b4913466e2445c8fa36c669ebf85a4c42cc913f194184ac2d7e0c71b526af06b49853e32938594146536bf0af498af8584ccce488b73b282cd4db24fa2a2bf2a48297f0b09b9b9068ec653225ca31334189f38cec20d5e0654b922815fc2c368b6ca49224664abc9f9da6d6ab116a5f84f56a4ad7e82ce49197e829234f49dafe6b29468950d1908d151c8d52416160b544a8cbf11d448bf2bcb112eb511653c8e31a8cfb49162710a5858af2c448c814f92eb5081344aaa305a91715b385a8fb159ea42a59da0c25d0e2d84b9ad6a13eb58284b9073b9085b42c935fae632cf132276a36884f93651cdc5793eb90b92967a5888b3449951a0e3212948abc51d3794a8c4f98e51a6419e8394b460a13626d5e6f2162952619c914d824e767fcdd469909126e6716d0620c529273751b457ec5)
(br 141
(br 98
(k 7 11 0x28caf146d108b3454a5c8a7a5f3113e26546b90b13f89951a94204a7a95162954eaf41c6451a3229d2d28e53abe73050a72329f26c1fccf4bd364f93914b2f519de9224523272a596bec4f8c74c8734d81a6721de327f5283492a4694a6114afb0f6349224694ad10d23ba654612aa4c5d5ebf)
(br 103
(k 8 13 0x891f65fcc413437a557f39068c8ccd14e4ad2a34647214b897a6ca4b34999492d89ca82a3a925b66a2df6a903465a45cbccd4b828d13395a89b5fcd44585252a44a5cbf968a7ce60b0b0b9334389a25cc852e1733d4856a2c4cd7d9392260a27c7709b9bb44b95fd444f9460f73b4b84fc7c458b94fcecb625c90aa44b897a434945a944852eb93b854a6c389129f0891f66e9716a4587d4ba9d7a08aa8cfa5ca342e4a545ad4388459c47d5388b5ca5d5f19)
(k 9 15 0x7953cd1a5a42b513623e97598a92649ea95071915e908b30fa41abe7ac91362556653d5f0518e688d10b695528955789725566bf1f65f82927d1463ca0e9689ad44dbec3b8b2bf9c8a32629eacc9b2fd921f4a514a8352c295063ea8c3e94abf8cc54599465492f0fea325a9b5a8a326d7e7d84dafc8bbee622cc34a8d92172bf13e51d3c419732f8c8a925c8c92f5aa6c4b897a0a66a14de12b4b414feb30c725d66bf85882d4419a206a2a35f8b35a8a32cd93391524d93e2cc9f166b94bd054b82049b6d1027d151408bab951c663e8910544a7a909a22773932505a788b08385cee5e10719414fb232b345c9a9365493d8ca7c21d6a1731982d3c25d36548b524305858832d44f88352a2c27d0635b1c2e8de35a5e332f428b54149bc64829f65aa7c3f98e4656a4653982d3c31d067d9195a8466469a98c6f4bcbd7a484a3233050879c89f21e3239946b512a549662a51951b248c9411023794b1997919828d1232a590a5e3e0a996c845cc14b5052c852e204a541883282529470b931cbd02972e85aa049951c6429516485362951913645aa4ba2649151b255ea707917e993e8650a740ce51216a4b5f7390b53ee9214f052d44dcca3e89abf3ee73514d896a9c5392f4b9513f9514fbec4a94e0af98a9d36c9548a72644d94b57ad42bc3f95f4f9cc141ed8e4a90512eb5408c752a424b662bf13b1671f1064dabe724ee9229caf98b2616097a5cc931820cfe51d3ed7311321fd4623e9d8c957ce43f8773cc55367d14657a6627c41abd6a2152d7d8af53a9632b1)))
(br 138
(br 99
(k 8 12 0x13925e710a36192f5391689252548579f51346c8c44e72949620b3394a54e2c52f3fca744ad442e721267d9489f11aa32d512bf10b1468d448a35481fea344a3453c2c53851a354ac514e41aa67211a770a3348e21466944cb652fb11a28ca7448892148db685ea243890653a143ed0638a36622d4a3146588b141a4c5786b5e8834989358a9cfa314438fe499f4711f6a752c6429c7f216af488b32fcaf46889a9c49ac4e20d2b52c48c8c33ed1aa326249a9d12c9)
(k 9 15 0x64a6ca70b54d94ebd0fb4d94e1f69b66aa44ec9b5a81c52141cee324f449ac5f69f14b3f99e1367f24d9219a9b27df6292a513eb914a27d0a29d7a8313e1ad361726b53ad44193652c9353b243c85ea6d9afb99a2c16d66458c9618b133c909fd6a26c66aa45f8715899a549fdf616ab316a890b33f8619fcb544d24548b52fe16186b327cfe8316a22cb5599c416e824896a11a59953413ed26b90fe2cc8b979fea7a58a487fa9cbf9d98c8fcac5894e9b1264fe7633ece66aa44d90653af44d51930cfb448612969dcd414a5b9dc64fb4187da32935ca7c1c45aa3283678b527ccd4488cb3cff5381e527195ca2e66971524d88d678a922d8a27c911f6cd4492d112c905498b3f9dd044ad6a27e671911a23552225194f92307d46952335374125719409363e3fc7f1662d6432329613b22d367f0ca4da9c2cc8b9da6289afb242f9317f8a91317f9928b3fbec4194e224225fefb3251611a2347f3fd6a8959cb4d20817daa417e7dd5cfb191197dac430d2e5f88b648589740fb493cbfc98a048ca949db25f67f17e22491252a57db14ee29c538fb190fa8d095c64fabf14ec907f93e894688d089a92ff4496cc9549330779fca58a1ff574ce32fb49a8c48845ca4a999844d1b29918815242469b3150ba49e459ca4b95f90b14e204fe0ff4b3e8a71fc45c2c9b2cce44894a3e8b138ca467ae56a22c9588345a8c2e455d267d48e7608b499f4b9a5d0425ca590946a71231bc31a04fa29d724aca5a7c53a2d4ab502fc76930c6839d8b12a4538fa814da561c48313b41d2d2b26d3e1f4a514a127475c9e420d02a345cce3219a9b0e28b16645a4c19a9b8b96ab10ca4d88b116655494a2bea58e28b48a9d92af))
(k 7 10 0xa0c7c5f9933313364ac42a44cc8b54a6d2e5fb3c3255e15ebf12ac999c2c25d4a548a913d9da57195387d192a914a4ac42cecfb1958852a5ea746430d2a1bd4f050de5286f2954eb50655392a24c9eabcfac912a3d89549afe16c7)))))
(br 95
(br 102
(k 9 16 0xa34cca7a2a99a4c51a66cf1120fb0f113332f92914f94c3d334a8991f5035caec4a849a554a176955787b16d42f7067a644ab26622267219267cc5390fa45cb35093b1ec89a9e98aed2b299a8649f43b92a99126378774ca672913351908af1262ad328b8a4a2731325f67712e2274145cfb50ace2a192266722763da5652a52763dabc24cfa4caadee7f129325661bc4b459b24b646ca327d431523e94c0d1246c57cfcb323e3fa1c4a60737498449734126644a636d089a4a6e1b5735111748d413ee9289858e82815cc549b96d1731f41c3e8df3794c0c5c8fa4dc4a97307173514cc85761465ca044ba6e0db47147379cc6c4a8bb28c5c9b53321678829429909950a244990540ae49987d264b48915cc5c4a8991bd7333b191f23f331f44fa5682a644ac5cb64748fd05479bce45c86f2aa4c56da0a4ca54a96b26a9945c5c8b92dccd3f297ba6c24d465092d14296a55322bca15c88915e8126f1b3dd924ccfb45ca792e9ba2f1b0b95793b4abde724dc8bacca5a6e0ff5d4cc24d4257d2dee9594864a54b90b9409074aa66430b1392c894995221bd1212394c5d2a19e49a5426f413ea2e7da2546107390fb67d2422e7daeccfa485da7e52650939c89345e5295528872827da4c8ba7c24e721ef1794a55421269522e811021dd26a30876787d1847749a8572d3)
(br 127
(br 123
(k 8 13 0x57942284c2449ec6b0448a34cc56633b2d2a885b112a39ccac8ba6ebb1262a2612724dea2892829ca4293958485a2b90813e9324e49bd4656a335849a8ca1192a52bcf623e90ae42947d2e6433712a449a3355da342644ca8cbb98b142ee922ed724751f23f33177179c8499625acee42d31322072bb4821503a8cac42ccd7211297214a494e9b9735122e89c566219c4ad5e81a8c53853a24da29d461bc7d29cd148d3450d334acde44c953e89544d054c9132e5a25b23a8fa57379c88984aa64d19d93c4567663276594b19bc0c2d67699a6ed3098a666e4ce92069689e48510399a82815cd46429b)
(k 9 16 0xd33326645d768923f3913b67a3f19099ac45ab3c3ea66bb69c849c83da54d35889da9c9705b7da4ca31f6d367814699a5cc43ed0aa5c658a12ea50c54ca1c29ea226489b488d12a4fb4e725c84ca1c9f26e9729c53967478ca14464c54c9f626e632ccfa9312a5ca32628a7a8abd770f0909dd724d80ce4d3466e4a9515ca6d1234c5a93799a6d62294d1628a321c971472b6789518c8d3145ca7c2e5323e9a29b2a299919173518fa1c5041f49b1ad73518fa5c57682688c5998992327d23261136d1a8cdd77030bb4c9922765dd3d3327699bee7207d266774f25a24e76fb8c8934cc49a664d093318af28cb331d1a126c76986314667a345198ec54ccec5191727da62660641c9f99a6c13532505193e89128d518b9171364689a994f89945ca0a327d59aec48d766993b2af2351863134a5638c799bee92077a3a8c62936af13619d8abb18a315f6c7898810fa990f65da2424e1e5198e102af1123eb1c358faa33188798e31cd6a5a58a30fac77d89f5dc6428cc78cb143249f99a6d4e2d45787d96d261acfb5185b18d771915e8d12e51b4c48946908fb2da6c25d2606f49a35769f21e578a0a5d260d67d06ba7c654624ca3699dd7315))
(br 137
(k 9 14 0xb12ad0b14e1129aaecb1a3890877a4d1d9e0a79ace458c863e4dd5731d4747c8fa45311a23ecd1a393751d1f5392f51d8f3962c6c4fc9f4c87f132bb28c5aabcb324229341236993ecfe77a38932ecaf9fc2beb3a09231465dd05325a9f69b25298a827db16ae246205299689fa0cbc326764f8ef1f538aea6485926b514798bed4114f2bb29968c5a0cbd8f151215da3e4c62a242bb45451d77690818f84c94e818a859aec7d96e8f393f93107716655a24a79cc7c9882e4f62dd1e72cf2820ef476888953aec1dc6353a8229e63151568a8b54999e33c9da9e9ba4ca73182acee59d1cfe0eea734577299a89128e28e8ad5d3331106518a74995e31cfb106d129d4a2cc9316cbb15e34a9c16d5647d475db450f3911563852d2cb65597628cab2ed4e52cab2eda2295f72962c3c0a148da44dae448a2ac9a090f1a34b0a7142d1a5868a4c4ca2eaf5dda426c935884da1693276a54c9735d0a143d4e0fa891353ea6446ae6831510b538a7399762aeafa9e2ac99890b216a115d50a83150fa5a9a252d153f93b31c3e522649f12650b444ecb63d976504a096d374dd0c2f8a0a2e6896c3d8c6c9508a718f4b9d89913ea73444fc7ca5aa6a7abe1f35282344204d2a74891f5285286540a9d5e1a25b14b3750b144c94e34449b1d42344c718ea1a5c2e721927b2ad15126398b9031a049f4c9a33d42a2a9b0932d8553d8554fcb5a7d36235774342e42f7)
(br 142
(k 9 17 0x13d4a55120f0b0b526ea79d907266589f49d929aba9c4f4b25cad52642ccf21694a9d42d327a2c53d4d84de42093a797ca19ccf5a609bcced3315243c95e22e9b96d4299ce58a2e42158ac72922bd4e1dcaf5d831cf298d258b17a88c71735795f53d31a4c5c286621266397c21d2a5998ea19ccde171b0895d8998778fce4b4a733519e5d8d1418773454f513f80b693b5ca453d4a24d0ebb0c725c5b4994e4dc9529d765c86797653d454b3b0ab14ebb5287f0f697156266d66896c2daed0f1f14b9496252d4e2e42da5576af8c858c6452927290fb678499f4955894f3914a27ca521d2a5388729d72bb698872bc4890e57aec264a7438a757a1429d2614e555282d976990a12ab44a74395f3962c3c838898f9766784aa1cc799885ae443cc7698cf47e83390a8c3d7667a3e22487ac451a1e63d469e2eccf224b199c6499a164dca4fa162679765460e21e3f1923e4845dd760e9b1198f98f0b07720d2241d36c54c885a321e47d509732933c0cf9da56878c887859368909b34d0b41ac56a3150b46441d2642cc526d4b29216216a5678a562a0c41d26546161264e51221ea31f4dae5a303042a6c215366312657aeca54c8aeb1450d469242cd322440943515c899a0658840ae6a29b42c4dd3ba483ba068116aa8a4d72d39088914920ca7a89fc8b8795a45cc14a1a7863a866f0b1422e4de06b50a9410a4d40ae54e14a4d2c4fad32662862e14f4aa64a7a9e0a2676753c2e4b71fa083e9127b126950932154e4ca7ca19ba6c5783da554228250c5c4accc4dcdcde12a9ba6ca54c85790a591a452a854ec59c94b23e8b9dc4152a5a48190b332d53e19e5ca7ea29b29652d3763849a843782bcdb4f49c152b0b0a112ab949850a9cb552b4e52f7)
(br 152
(br 87
(k 8 14 0x3eac4a7216628abaec8ca9d0b9784dac50b272c52cebb8bc6c5c8bb5394929cb93262e0b317141233338389b8b97c2327d4998a8312d505322a7078c86564a9ca08635394146576b9408811f4a1142c917699598328b34911a64926830b224c7b4c992a763c54418950833e97315499190938ca5562157176288b8fa13531a1c7f4ca544a8da3bae5760634094a8328c41c6c29f3b319ec318c93b862a0476bb53c3c204932954e22e63282bba4935294bb10b26cc626d76a713626d76954c8a745c53c3c504fac72565220440a6c318771bd768d5c8499765f1292c4fa8322a3f94b0c68185a9d92f7)
(k 9 15 0x16216576344879654f190d13489bbdd0f949510b3210b3150874de9f0f13729b518d8a78a83bbee1f578c86d1f40e65dd94da9564a4c316363262b490d21ee8aca43e9f6689a51a2725d87720c3ba9caa42c3c4c9a22154f2110618e7d53c56322670f3dc42d4f21063c2e3629d3757def5d455933b19e538d34f43f92e25c851858f0b1a6cf0c239b163618b3712ea70d353a161e10a9927ac90d32ae6e1930b34ebb297b843d8f3318efb07f31df74913e42d8ea78aa848593342c85b1c63c1d178a843c2c17653907513f8858586962c5e363248d14631e8e8bc6445d3b9c976c58789dc6485bec85a9c8c8c534c5da72d22e05983bec41df628e2f492f8a34182c8fb32933485574faec935388bd44a4a6f33293151332ee2e9ba7c9689321666951268a92b4dd1796a9da622a7f2ec68a5c398d255c90ced0aa718a5d8c91fd0b2c4284fec52ee9234455e7a7da154f171a253837a4d7621497126bb998215764bda434942a38582ecca9f67cde3629cd10abd0505538d14699e852523451a10653c568212939a9c53b460a932929b894cdda2a17ba6c1a73326e8b8814bc2c5462e21d37498eebb0775d8a73983bcdc9bcec3ba852ecf8d85da6ca728246a4c25d1a50a7c69a364648d97a2e778a88524c5b08aaa2a73b85b2ed3f3b17649a34519424ec9d9767753b4e1e1a28d0a7699dc378d15295634541415368521634e82272892ae812546892bab92b99a1e90a160a11548893411f4488d2d146a4c498734f8d33ba85eeb9))
(br 157
(br 92
(k 9 14 0x23691d445ac937ba6c10b34d464d1a24ca24617b90f26cd342ccf29c344a74da16f78d84f27c871dca71a246bdc44976499ef0f0617b94e3bb4e3e14e4ca82771468794e999f6a091a14ed35aa062b3911a3b8cf0ee930d6bb878499768d0da5a9a29b42e062ec9306896d2652a8e9b0a5b45270b7b87da547769ca42046d27d0e28cb510242b448f95e6d27d4e2ed1f33cee2d50b2ec16d9e5457707818892ec0b739448d19e83db3ca713e3ba4c5b56b3baeea25510e1dd261dd4ed38782dccd0f1333ed2ea3a8c25d9e49ad45a8d3879469590731a9c9f29e2af4f51a1e778ac644094a2049942c4c8f68d26cd3678a521616c7d0c68528eb29b63246a641de46d15d82aa347ba2ad323e7bccc4d92a25d37282f7318ee9910e18d2e7b8973dd3eb5137438ee4b90b235eed14984c9b423f6ba88c68110a2bd023dcda9b1ef0b1411a5262ed4b40b4d4f21)
(br 82
(k 9 15 0x698c71a4639656a23ed311f33da66953868cdc639ee5da2b431ee1952d53a6d0b4c84d8c785a644d8c785a9d932119e33d153161e0fa5a933159792b7b86299e1a6b13158f1b1a71f454fba48b14545899eb509a8a98a9918a7bb450621f1f42cf70c3330c262a6487bed2a0d3316364ae1653d2b264c98acbcaac7c545153f98a3148369c3c43ccaaa92142d421fd0b64bdd4f3905a9f69f1de5e555ee2d50634c83c545765e83c0e9221e7b8c581a6490a1e7b90b136859ae06b59b863c550f10a5098ed309f3290b50bdd4e1557ba426d062d1d32539f72d10b316062970b7b8a769d752a1065398b0f15597a0e9b88d6787762c0c879552174b5389b2867b107079bbdda3290c729cb52fad19b8d11a3378185a9a3370fa68a0ca78791f40c3ed2a1554f0f9c829da72f17651c3c40e7aa890fbbcdc52e0707968499761b59e9919e58ad41b59ed10aa14d5e67a1dd0f31eca594294d54434cb21dca36536a9e4231cb518e3ba64fb18e7d0778f8b6acb3383d244c8839656a8318e18e59428af15ec5292b6939546fa43e9a4d40824d8f0b3ea9e2b19)
(k 8 12 0x206da832520c6b18ca5443d294662a7b863c6c5dc0c51a66639231516d26bde9243cf74aa6463926589ee13648ac48ca4d0631c63903151224dac4933de92b5087136998a84d2550f0c9909078cc2c81a1f29107599195258f1549831d267f10731d270b20e9b588c946441e06465078ad2494a4240d0f8ca557624d1f4ac4192a6113685ac5150a4d05272126a31c46a829549ca4576524a4469369223506c97b9f44990248cd218c48aed323dd0b1ee87b1485ac41549140c54318f74d8f7858638aa648d8c5879357b9a6724549a8bb62c3c0fe6af7948c72849918a8109b8da1e26d2b1dc4cb1e2a7d8c88aa64a10bb32a442aa164d9f592a7)))
(k 8 14 0x15114233c99aeea224c53abd1f2848bd453621c8fa0477698811b45797ca185ce40e62faa28123e579b439a7d4e27c6d4391f2ec36b3cef1917650926137572ae43a4ca0c7c5aa82af1262ed518f8bb29d5f194089117623e458c9a6a33bc544bd76678ee85842cd397ce48fa2b41282a8a2b194391924610632bb9bc0c0da35a1d7647d0323e57a9c5195e9323e40e6e4550ebb8c8a724c5da1da70f10347d361a2932aca3a8229cd1a694d8ba6c5363e8b8a395b4c2450240cda2bc29547032f9430b9c8932acbb12626f5168a6c1dd26d30d14995e50c2e52f7)))))))
(br 89
(br 99
(k 8 14 0x10343c87ac49fa6f0b3142658a908ab2d497b262a2c44566a54a4ca792d68b161e27e85c845894f0f296919f687c54fb1303250ea18a9053243250343cfa8ad0441e764851543e26b50e24a952464710b53ec4e2b4f4985aa4c1f542991421f532c9538a910e37a5445cd248d15089a2e8e49c3e628d62abc87837d3cadcc67a1ad5b9790f8989d8c926cbc54c4cfe25cc923a6f12e548972550a232955793b649fe164bc4669e4665f3d1190a99ca528ca84c997c541927d2151d4eebe579473265f2125298842912699695e1ec9ecd43db26770f53b0c1a5528ca062a61e7d821da33b3ed036284ca9c4b88964ac421e64a32a79d86badcbc466b72115b879235096a225920ff317dc4e2aff)
(k 9 15 0x82a5dff0313e2e52e19a978fc3c47e3645c3ed2eff8a88299a8da5c334834bc561e7f050c855e10e4a9927f2721f63264a431f8d85092aaf13164a527104acd652648c947c47d927b086ab3ed127f0ba4392a4b844c547f07d2e92a975e88ea3f5534451e7628f3ba5ca50a236a5a1c8da529557c64a5a42898a39933b9491b8faa61ea7172474b9173153362e0973ee2a476429b12e27cfb8aa42b92424fb360e2430745c8bc8c6688ec1e429714e3364283c1489917989213e99ac95785782363e6f0a348633374389ac7c82d445cc849b8a34863f194bc0c66a4621c90c1c2f81f643415c94e978c898db432c659228d13335f7157f864868a5e3a872a28c8bd5394f344a794f8c8c568a14a7a4d0eff1034688c9e447da21dcda8d4f94e4bc87484988d19d8fb2435b7fc6441c35b467645468d45fe8d4bae425e6acd12e10e991f592414cd26266994254712e52e3254f3d08d948f264837a35721bc8d549dc8f865ad87fd6cf225d2b190fa5c95752e628ec1e8219a4acc49891d8cd6e2e14743a551322621d724d547948b98c9e49e8878999ac9a7abe1ebb))
(br 104
(br 103
(k 8 14 0x44c5388550b0c4ed4eff0ee2154ea508ccf5f64f44dd164bc854e0fb9cc74538a32a3219bcc5361dc4dd3628d4e970974dc54912a751a844dd3653c14fb61890a0a7729c9da5d7214eb509b9b94e137373f93763a8463bee271b0a19a91f14e25d0651cc49b94e4f521419473b528176774f8833ed2e0d69753ced72276830a12a5165dc1c27c9797bec1c490aa676a761822c4b9173b90a9dfe284294b6214a9618f69f29c3167251ca529d52a31679a94610e7754aee270f0978e9fe294ee294c383825e76a541821d1aa929441d1a4196a9306b8fa5d7303049ae42853ec38384a66f3b13987b0c9da16b941894cec90bfc316362a653311fe2a4a12ae90a1663054d9214a426cfe51ce494a82b509f28cbe41854aecee30c9aa8d425ec3e26f7)
(k 9 13 0xb91f69b055ae63ea702352e9b7fc0c2f53e47c2a4f277438770779aa1e263edfe1fe428e246a5c4a551468aaaa5352363e9f5c8910778f89742ae54f0f26e538468df2948442a43315c890c7dfe21c1527743a34ff0875486b27d1ab987bdc1726b25e1e859073fc12d7dcdd072e53e1f4713ed2f0f5d92d1134855628d4282933484a38cc7c4b94b25ca93488d86b9da0c974288528613d069920a895e894a8c51c6451aa5430f5393328c28d529c8a3949841fe7b54a16a7035aa50e17c6b4f8bb4b91313e6b508a52a454a850625c6947c34af494a7221552a153c3c908b94a531379330b94d91f53c85ff057bb0c8ea06898fb44e161f739226a50a38d6a189850c4d227f88b52c3c529ff03628831465a8831463f93f371354193551c3d43137b8175433913e4993d42d571313b97a260f73b44e1e44c97a1f3b908b57ba942a642285eeff085908970838da42a1069418f70f9d95f20b4f2728ccbc2ac9752c84429530f96b0d4ec7))
(br 98
(k 9 14 0x20e89a7caf15e89aacfb1f62ad4e22e8d2ad5f1b20e2330757c0c0775cc1d131fefb4f8950712543cae5170744d5e0913b90a579bc2e50aab53c3c2e4afa089929e0a21c5c9dcaf272a787bdc295f62ae99a6c2854a439371d8b826e9eb923e53c5063e6f4dc7422e9b9a94b317b8156330f142f72ae96a0e2a4697b90f21e7ba84979ee6952cc450843c653907a2a90a29f059daa61e2a442a3e29543397bc745190a21d428390528e3e10a6f2949da3e817b8850ef311194a50b630ab2ecee415174f29f1f1054585da52873bcee1eb95384548a2e5ee3dc96a1cde9b3edfed307bae44c65621e32af418b9294a31033de56af083ccda634d0515e50d05ee9b3791b40c4fbdc8c942a30b944d262831351c3d3210355d5e771733714a5c9199893153c5ca3a98cde3625e874dda69b1338c82a5372d69a06262a5262a0abc94a62a893ba0ae61f07458226a987ae434d528aa9487a329c90f5ca7c44e36474ff69a6df610e3ed633328c14a8b28d431b1422bd0651857a0c51d5e5c94aa145c3c8785490b314d88aca439a2b1921f395281b50e82ccc4588b43a770f5cb4d4ecf0fb518694a434ce54e3dc1754243d2683438a140c83915465397d939272a12728cb4d4f3b0ab22a8b838d312a265eea153cc54a12998a0c4c5565048cd2d1545c1c2a4912528cac50650a9d5e45ca71428795653849a1d0699123509567d8fb29c53a145783890ea18a86b96d3c8987ca49fa2ea7926528a59b947122938284591750abc96a955629f3b2ac49922830912be9e8b10a2bd06a787845d3b9688b50a95f739898f714f0f34c83896a8df62151553c65fec7)
(br 92
(br 103
(k 9 14 0x11f41d4f5dc64fb20e2830726e5e0b622cfa46c650e1424db4c26d2efb66ccc8c9a650457a771997a26b51f689882cdc69a0aa73ee6636889a6e69a1c971a6a75a8cd44c9b94f231334d94ed319afb989372ae5ac7c24ca12ae77246afa7a772f0a72d55f058cc6c34ca7ad50e1195aced2e16cee34c266ae99c6421e9e25cd6b58f866c8c5a986d32660b65acec8b9ec660f0308326e6626c9f2d8334b69b30c499064c437ca537338296a295071332d5272b26610b3361a6da6f71f67f84fa244c9de262265393b7da25521dca7699132347d94e0f645a9cee2a29322e0ea918641cfb4994ed3948c31a6a709f7d94e89050aa4d3539dc5083bc551a7d89f1dd7623454a54abc1517079885dc1c25d771f3ec25d0322cbb8e8afc7c5d9170729e773d2ae116a7579159dcbe330f1a611a25d865a9a73b8f8c3126579434fad62613225d0f358977fc7e321ac21e065791942d2e15eb57b89769a0e563fc1fe57a348daa4d395a2c91a32990a98288fc0e32285a6c33b89330caf126d315f0b2326692357a1e2471d818a140c3ba4da68b10f1dd1a14a8b69aee0e1428593b8cc6c0e236cee3228494a5d530f0a94985d508a59889309a8129676d3538851869722c45866a2d420ee6f29d2f2314e8f8cdb2a53050bb2944b9659bc6e762edff190ff3ba3e2847f9dd16116a126f3b47d8623e9daa4549b4a553b4d3721)
(k 9 15 0x839ff1508fa5dff03046a728c96c41a5e3f0f10623ea8a869f35821e9f4686b54c7d121054bc2c4faae0e13e519ac8f8de7fc14112a348552ab3b85a9429f16a40e0a894dbdc46546146a1282828974844b8dea38cc7e3647c2a50b0508554a85ee27c50aa48cc7e1ea71074b9561f64663ea7077414a7c663eaf8d91f41c53c8c5384393e27d2f1f29dfe0b68712e558af27cf33312f505ff2183c647fbee2a1dc8c90e4b84866e5790e8d186974dbfc53e8225e4627c4ba54a0986a7a668748633078187742c1dd07a0aa490a0e30c57a3e6f4d88924490a154f057b92928220f4190d0c132a7a7e3e7d8578909c53e538393b13557c4c455351ef5157d3cee8d044c7d3e7d89f21e0e53c8b45cee53aa44389f4b857d3cee0beaf0792fa7cabaa2a79de0e7d93b47caf53c661ebb13622a9b5d90b1acc31560fa7749cac559770718606d40b0c8924e7e1ac93a789899a978b5a7a4cde45dfe9b7b91523a4bd1f5dc8424ca5204be4ac61c1c205869b9790737840a8d334863ef724228c83a4e2a41c0df1f90a6d7623e3788fa247761a6deeff4b915115a7a8c50cbc24c50cbe430704ee56932922632b9da065e0de1be569312645d2b379dc378bea4a7681a7bdc4a4ee2167a1074f50a879888b2a6c61033d3dc21cee45ca69e24c2249e811464394f82a2c498f7454bb26329439de770f05d4ad2628cab11546d4653d3b87a42933b8a343d3b1467bd04b525e8289dc3d1551c652140c7d4ed3))
(k 8 14 0x21e9714a3352628dfe24cff4fb4c295133f8c31921a5fea32163fc4e2ac712f30c8aa94ff69825e5f310b2cbe629b18e0ef2f4bb0c4d98f138d897cc53b272ff12e3588ca5d2ac314a49c4e1e1a6891363fa644b926a91364dd162544aaa52f3966b3c14acf9891741d2f618cf22e2c58e2c59f31146c344c224a9638464e264b1d62262a926d1951bfe2a34c4bca36193d69cc4474c3afb1c98a26cf8d84649eb4e624e463c649eb4e76a5153130cf2ed12226cf548cf2ee32ff054a8e622633d41c4894798a251996869a248aaa2a90284bb1551d13394a42262a94b242e92a5189542c667612a20547195eb0e1ea7)))))))
(br 104
(br 123
(br 90
(k 9 13 0x14e6d2bb0720620e7e8390bae883897419a4a59fea2bf0bf4fd0683820d5285d765ecb10f20e41cdea2092830d6cb96b3c4b98e5f99e43d379484799ecb548a711e4bb2d93212525063e8184dc7d035f854a4d9e19e750cb33d532923e5f9964ad9e41c52afccb0c2388d2cf94d4456d434b843a94368e24acd29765846a5ca55f8cb2bea8cdc49d059f219dae45f90626c65aa4da31c21e5abb448b498e31cfea5948bb126bf0a93f9761a57e7b07f5f996a59087d2e434952528935cc849d93b32e1e2965b2967c4c2d29b23f5136844a0ca763881da57e09b418548875ca6cdb3f6583ea24b9196a9678bf12653b2c8190365a6c33cbf2b2cb348cf2b6bb14acb5cd445d99e14d349eca509b9a5264dd1ecf65aa642ff2d2224c99684b52e899a85192d47d2e8912e8fae6a22568f840eb75996903b4a253619e8511226cea21cc91be5b035484ed3f2bb3726e9fa5eb26907b2a269aca6c40d3622cb9529930b20e40ca39fe694b88b678195628313ba8cdd4a25ca322d92a9908a8d2d07136a5cfc9bb3c26d4a42c4fcecc220f3b4b93fa589727ea32167b27e9b0cf548cf4ba2cd32d04b52f353d9354dc7c4ac6b519162953626cbf083478835fa94cf85c0e52d7)
(br 84
(k 9 15 0x9b32c4db5c2693713b4683dd64db213b92913645d644dcee5e0db3112f36d6596c31131fe1bc750fe6998cdd363fc9b25ccf6587f33cff6391f0ba90a7ca788b83a2665b3c8fa268391328f318582ed66426f20e4b8978f90718f354f8911ec26a5c22c30b2c7bacc1cad8d24865f313787b25dfe18e770ea22cd29b06945b2d9f3761a843792d9b89ba4d764bc3ab3d9641c13b90a352ecb0aba569332e42cf5c91f31ccb19695b3d3126e5398e4dd9e083348b136cc41a66ecf65c85fe0ff4113e679060ee65c7d2f5925247c9ba7f29065b3e6e47e7f211079f907196cf9bcb6b226e53a0f2d13767a5ecb989bc8195165a3e09b4bc7c07f45b3e6ecb90bfd8705025a8933ca535c4cff10629dfe52ced8e14eff107438de0ef3b47d1ab95d8a720c988a7a8a426920e12e69419310d30753cb429d1a4bc7c89a0e41c974189dcc50753a858618ea50a54793b2952eb908d5391e494348ff2118f313d88f5299eff0710d2a1678a10da8d11b07539631c5210ea22cdf2f0e21c67e7f4bb0d970f1fe1271304c65a90cde768f5281b522773fd764853144c9c8589ee420915391e6d9894aff6589720e21e266b2421228728c9da5e3e31e267712f1fe7631c369fe5a831294e457cfe87c867656ca7a77070da2698b31969070f6978fa9c07f36cc41b6628d21e83a454e4e43fca43fc8414f2136d6429cda3acc52ecb618830839d8ee42c1fd069bced27311870726e23c8d9fd0626e37a4d8e1063ba2d86a511b4193b24d1f53a5daec9)
(k 9 15 0x18652b1c8991329d86314a56385ca34c55dc3c5c820e76a50fe4a6061ed319b94ec30cf4c4a5b88a0cd4c542cff132e281a16b91319b937529724dd8ad7518ff18a58b5c858fe2bed746a958ebf09729586142c701dcdaa74698abb32e1e23e7729c62b5cc70c58fa2643d1f0dacb53aed9232ca110b1fd2665a944d8f64b88d11a9b316e281aec899368598a13662d344ed8b31b8853e16c32bf3b8189326c64b15aea35fa44819739489129626089a9c2cc518a42d0aa512e112a542a6e6220c5cd374ae76bf13798a6c2f4acb16722624ad4abf42c4d9e1133913667ca413685afe7e2269bafd9f591360f7395fa944d9372bea9ab3135f8c553cc4358649de264d88918a859373710a1dcc242c8544c4d7e1369753a458612ec331426e7e67a6227e8512d8a13626d359ca154abf262a088d9a8244da52ce53162b25ae1315f962d7142c30c35090744d3915985cc57ea51ae7913151842cde498449b5933141d4e20707297315689c90794a8453b243f98a24c499468540e1665afd4a916385fa644ba443c99219e794d898afc53b2523131321bc97488a764b0d772d2262064dcc93fa945c93731136294fe4b617135f8a714a295314cafc8994e8d1421be0a2448540d7e9b09fc4d7f0b618a52c452afc1e5622957e9b6b84ed4ec313b53bfc29d862b4bf6b84ecfebf52d4429d86324bf17e8552d0c898a7618d7828a7648d711342a957f0b638990cb24532ff0ff2b73b87ae43251a29c48b258625c4b8f2428da8d5cd0c3fd313699e2e4ff4b8851b4791377fc0d7e9b17264898a6c91206b95fc2d7721)))
(br 99
(br 144
(k 9 14 0x13d64cec9db0cff0797fb3c9d899619fe2644a4999bcec83c749bb0c12e992b2792d562d71621e56aff3fd442c49e932a714e5ab3e7626e9112652ad63a1625d8b12ecfab3162a5176cf89894cb4bb14acf61d0c32e5a4dc52b2e3a899ae41cff0c99d89dca65ac313b24d2ed7539130a732c870cb8296a69a8bfc4b8989acaba38754b4ab2d6a2d725a648cb5aa95620ff59a1c16acb1ff07a8a44c35d93744c3b8875989d9a54eff13b478adbfd134eca8a76b559a942cc7725a34a9d1a4b8539dc539bc53a148750b0d9ea90a7428b54cc998994cd0aa70715ab3e762760df3156443e76a542a9c59a0e1de6e53b3d864bd3b46c40c852a2939194a21663370a99d92646c98cac5984bc96994b96b3b16aa542a9dae32c42cec95879ad93110aa565853cec52b2e7ab105f5994e28e854c596bb016cd279116a79d841cec41c0e56cf7fc64325422fd0a15307969196591915f5999619f5f53ad453b242154e9fafe7632d078e92b10ab319e96c1c2153b4b65ea76185984c993650be5299e58d665b3f898b311ec91665291eb50a9648b35a9bc96aad0709922d662943cacd2624c5aa154f2f1322cd2652afdaf0b)
(k 9 15 0x44cc3244b5043a258a1137da1cc367aa433cc54c4294e241a2653ca44750e795480d6a733d4b191fe528c50e2cf20aa7348c33fca58caa6a24646299e83176588a5628f35b116a7079548a9244a514a3cd6d8b139ccec488a8a956a252a8a455208b52ad4a95885a952ff11354aa2915db2c2c50a5489c90b1916665aa454b140d6a959b3c464e69c8bf32d224650aa79d853e5254a9c488b324552bb11a077a0a1d52cf0f254a6a29cbb56d222a54ac5898691319daa44c6768511211aa72a50abb11a10e3d9133729d1354b3d872d0bf2c50a314cf8985f262a5153132323150b54552d7ab85099285a82a90bf528a74dd5213eb113f27d62a96bd44192c325ea553853a957e43e262c40f6a32957ec542daf399d8c51512c53d8b89bafe162c46b152b3085cde62bf9d854b1626a511222497098a8ea29e912850a344aa54e1dd762648914e3baa244aa59ec31162ad7e21642d199ea154e12ca514742c6442c2c4ee5e4faa5624c43c90a54c8c54a958ad796c6c4b82cccf43c3e3a41ccf61823e6e24c7f1bd07196b925232d732c2c6332b7f91d0f28cbfc2ce16d75a82cccf2961f1d0bb9b966c315221e8cd6cbf32d764ad9eff18a20d6242cb16496a3150b5fb5e7205aac6b68f09758c1c4a51a0fec95492933d6ab32164de5262a4683afc449665d8a52a59ec30a507fafaccbf85859a4c9712ea512e52a4683a3c8394abf58893246a314abf62b5e5b03))
(br 129
(k 9 13 0xad2649b20e32d7e91121838ad67b0c4684dcfd7e679192763891b5141c91a0ebf17e0db192352ecf90ae44d8b3172978c89ba2c459b425cfa26c58a5d72790970f29b5889b2cc914c859a34bf10a368791b51a21c8523536975cd4642ff043843d4572bb30e0e14acb21e414a8a366e20a87a3c9b08d9ba1eb343aedfe167051761bd670f12ea50ee243054792129487598a3c850565bfc3b837a1d660de878392e20a8b25d96c3282878598478ef517fc851a1514e63e6b23c52ab2cb4bae59e28c146c52163fd62b341c642b2a3173218f84ad2390ae59e12daca3b1f242a8bfccf58a5c9f8b1c863e242b3858a36283fa4ca30755994a9b0da8f9fe9758b25aea91192e576119438875caee0e27e872d29c8b109fa253659a1d520dabacdc659374f566871215a447aeb3d9ba3e978caedfe13741e5b2942c26d0b9f8cb26d194ba0f1d09b1371f49891a6d7629616b904bc6576ff5f93f2729f9bc54a329310e4652e1072d43d19119419195fa5d079da94838a50b687aa50e464a911e4657f3b4bae41e539166a927245c650e1c4b90e2b120cbf4bbfd9e26c5288f14a448a547aa5464a4324ff1b28eada7e919e46486d9fa461c46d52cb536b1058a7b593c841ce5122429e9fc96ac54a12d41a957e1166f2fc4f4de64959548bf22caccb54a7f59c2c0bf3f90eb322d4a21d5210645c652e14b3924692aa43487922d071951b3daeb5)
(k 9 15 0xa544cb914a296a229632b12525ca321518ccee0ea7022e32a54791315b39ac64588b9da26a53fd4ecb25229e7232d5216626e974190f2d1462ccd265d441a4cba8a72909528b8c81d4a754a6aa108b5089723254a2d96a58e8538a912134a9d1629c831167da3e6b2fd2f3b11622c45ced2ecb5c854a8c6599c14650ce66a2cca354a1c4e66a4688754a9e26232fb10a25d427b1664854e8b14e162a745b2dfecf2265383ba8d1310e4b89f3bcfe3e658468893ca7c3c996975e833d33352344f94ec526e8993153b0c4ed2e25c59a9d1ab90fe9a8a72c4ada5c4c97258ace32ff42846ae45ca149ea4442a7a8b0cf899e465853a65862c45994e245960f2cb3fa65fe0f33b0cb7f8a756e768d5cd443248d916428973cd66766185992e8510a65a2c59996797fc66425644f92e7d26a9c8972768da8ae44394e04ed0f511e567197f907087539c49d95153a35728512e47a260974796653d45febd09153827e8d9dae52ecb5a94f11b53c4c21d66ff07fa1d66838b9478b946c2cea28d53864c4c9113e51c90abb295451ab93bcec5667e5650511e5a8df3f0add44ee798e8a8c1513488a7619135652127e8dd741e63a9081ed1e4f9e423e0eabacd45731f14e679071134fcfd51488468de8b23c469513ca7d72cb548992628156446b249f99f3510a98b1456d315393567aa43b9963157e1dccb53a4426337448a96792e08948a7c4faa60e0a9acc1c234c52a50b3153b0e5abb))))
(br 100
(br 102
(br 107
(k 9 14 0x2cc8da8c94a4c528a0a5d664c42a89b41518186828915a812445295a5055e714982bce2a505f4089322ce2ad3fc549895a5a881282715788ad046155bdc81894c0d260774c55a1dd4a7115e812448195e9316a898a92d3ecaf0af4fe8303049c567e9995e2bc59d06075f58a6c2bf3b929161945992e71a08772be62133b1a7e57c8448a43290de4593f7d8afc964226c4d9542bc8b599942bd022bce2ada0c55260cb152371f45c4d91e23c9b57ccc23e6694a826112e47851c7d034dad45251e4d9268dbed62256931060e33145abc9483b9174f2533398897a0aadeea9054972937b8bf81849bdc8fc0c4babd622cc8aabc3f926295122e62a9112e4da5a49a3e1f55eb19c8f718e3f8915fcb49998e4cd4f7ba4c1525ca4cde2b445552714587146d32af988972069b0c792a6693106568754a8569667f2c64a26cb35a89599cb420c9b2ce5e13d3aa5e3f1b0fe24e5e8b1624953617275458408fb251733349892a26ad1f4b94cabe430b)
(br 95
(k 9 15 0xc74cd0347c55e1e63a4cb8a062052abb14a24c7b50bdc1e461878ab8f877134952bd035d850bec409221554349122838a861cec9b92a256767b1421d89141aadee40c878b355c7c31d322254a1332d4a95ebb0af4c857cc54a0c283569173ec31df65f1f6968c745d3b3ecab2a8814ed5f2550c54949498b8295069930e7631c9da54f6f7a19fc81848851ace83034863e1fc81ae44b87f8ba8caf08ba4a7d9fd42b38a88901565f418aa4281ae490acc506064b642955da6c5195e3dc3bc55220fef71ee8915e4b8917b98e494ff155087712a55bdc30e7f03089638fe31c3fcde06266932bc9726e4a9fdeea1948c727e930814b9253fa7ea10a183a2f2d0bb24d4b28d331fd02af22e9b93b4953763c6c2acbb4a8971fc913b94f13b4a9733349861a5c4a8be7f508a11263fa055ef79893f0264aa75518fe19c775d9152cc1fd327757d1c1de4a5c84ab0d258fa5c1847f1f64a4ce7ec714218f250811d57695968751327f57c1e430b)
(k 8 12 0x34c10753e7eab3fa1622d0b58b1c579317b8454f74783bcc5214b8479367f57c1da6263351424c65a578a17d9fc458feb11421fca998bdc2be6225caf90c2d8ead1317b8774c55e41c3ba0eaf9a91f1213babe1648441c8aa429740abd362ec83bdc5d8bb83836aadee8f0da90845ac4bb7f83bd04911428fccdee9711f23c9b177074088bac44baeceeaf69ae42371f449355d89709296b154852ebb838bb7f8a52a50b10f988819aa164d8439c54abb5788188b40cfeb124225606bb0c258861449170d28b28261508b522caf0afb4cc4e315024e627129e44861276fb3fa862a14a715dcd418447a62712841c64a5a8a11c438cc69e938a86545c23e2afb58aa49d88b0de891fcaf50a521172f1433f2bd1b98889a4a9322c9d9869fa0e9590c2d8eb3)))
(br 138
(br 99
(k 9 14 0xff116911fe69ac48788b7f9dc4fca9898d32a5fe2248991946cd351a9d86a12761ec6b162a77f898a24830c28f1a634a9d8618641bdc4ed067f12b52e42a7578b14c48730ca50d3989a44598623c8b5287f54a85f6ad1161c4a19a8a1469414c4ad285522c40ee8738aa454942464459b4a95885acfe433b262908a7cb61e4c65f135282a662909a4a11625a889cc4b1285532d0a53b871348469a4a550a2dfe153310fe45c84458a720c8754a85860d254c845495a2b6899051990984ac8a9898a9989c41468322d4e3f83ba9c831fc8754a855eb311a20650a35fe2c4465214c93b0a79dd051a234ab0feb3509855e11a8987f0fe8d9ca32a114e7fa272110e4987f17d1329e626d52849abd03126a10993eca79d93b579fc5086557824c7b57c94fb126a79d8fb89c2d22bf14e578b32bca7989131c4a7046abe8261568389fc9329d21528af1c5215a8612d44b52e478af1b5270b5888323c6511e2be5271032a4c9738d0423d4b211ee3ee7e10e418833fb0c47a9e760de872348f9695e2bc208f7389bc256f738a9d2731548831dc9340cafabd212064fd264d55f411465496220d4e2fd264d49588b9dd7d0b57cc4558a0bdd5e3dc98cad4e7114a25d6a24d5624d4e2d449ac4ab126a785a2522d7)
(br 105
(k 8 12 0x12f14f07121539ee1eecb196a998a94658a32c5211970f53883a1ea71961be0e32cb18b890c1c235970f53aa662af0f75685790f0723ef76286912156abc509dc4489d95f31409b440942908af4bc4bd1b0f98aa54ec30cb0da4bc7c36a631757836abc1dc43a2e770f0a113ba0a05461b56216a4acdb3b0da7790c7d4e21c1e4b514e6da0d3c658a72c55f318388fa8d0f21e50ca4878369de9e29e8b1b65e53c3bcee3f412868f88b196871dc5aa3c4acad408da3ba9e77210ee15a8b65cc5eeb901fcee972bcfb56850936518771b55e28d53411465788723d5331628f720650a1c41d1f36a5c47a0e4dabc0d66d4b936519dd7212146abc5a88b52942870a52a4b57ba3d96ff)
(br 93
(k 9 14 0x23e4d94a10e10e989c536a90be3894f197f8792a444d53310f21324154c844394f8988d3c90729e8ca0f0f20e44d2fab91323283a1e1f31549c55eb30aa152f730c26ca74084396d52ff0459c552afa08a514a40abc7f9ee5388f11e4d86f43d4e8120e23e1e459c55ea998881bfc47bdc97a3e879eea708990e654789dc7cee4d83ba1ca08a63bbdd4e4c46194f4183abd22c520e879217b8a914a54c8429516b114e21ef7458f743cee915790f0a7141549227787abc4f516244a929ceef78984cabc2be3283a942c41dd1a4111e459c55ea921e1175794e777b843abe0e43d0706d45d5e41d4ef762a466211e29e0e4daa45486548a62c50a735962264b543c65fecb058acc315324da06267f9215284c94e62bfc9894e103314c962af26658a62a536849a0644c5f136a7578a762a042bd1a8583de62a7629dd22bf14a3ee162bc10f45d0d5e15e8396d334da345594643d5ec5a08379168d42e4210e971e48b0c646a043a89b3c91940c856a3148d20657a6c538751ee7126d5e8b06f5389b14e57c2cea12e7ba9cada062993b4b95b40cf6af469dd2211f0729c53bdcbf2829083bbdc97afe62af11e57857a3e4ee5f4121f317b9c440caf24457a2671a08cb17eaf98cd4578a71021dd0748abe823dccb10241d22af98b147b97e53d5e7dc2c8784ca1e0e20e8fd8d1b5f88199c8b7f85397e810a740c84b157c64dab9)
(k 9 15 0xac94624d1f3fc459fe4229e7f266a098562d72424398a2328b588589b49083fd0e8287848a4c7f83cec65bfd7e0fecb2fc48b158608b62a45410b94088326d22bf141308c548a8c45922294913f91949c8442d066586118a912a64ab16babc47d6641e065782e52e44d4f0f08b58abc26d0e538a91591c6328b58bfd96216af04dd6682871193f8892e682a308b2bcff21089518968f2a34dac5aeb51214c5525c82e491a09dca71025054220c539dd22af051cec8b2844194e8391f4ecee91a09072768786d48942a798aa58a262a520644e164ed0362a4481ae44893542d02122c529f0b3bb0c2e68261885c84b11e41fd4242e5218b3b2e682909845190b0b73b618c53da44ee234266764ed312454e7f262206831ed22c52b244d225c862973690a3539868ba466290c2d02af5f8a1d04388791fd352368258a4218b4b0e29a93162d040c75798c5c4ed8ac3489dc98848cc52197a0638848994ad3fa6a186912844ed1348d0455c29aaf0f48cc58a8b032d0489c84a0cd516b512220e916185794b29589133fcc322661d0e4225e25c413ba0eaf30c5791e14397cecb9bfd133b93b83a46821168ba945395aff0712b5322bb0f4acad4589715a95a0f4b12256a0f0f538a1c3e2eaf0fe6290f4fe0e22d5ac398aa59618a910ca56a56a7053ed28198a829089a91b62d045398a40ce25cd3d228b1862b51610248a9c2fd22c3123419a81dd22c315f48a2c48857a45174162a8c123419a88b13d45c8616b5056a2ca79087114657d3ca5a561ac51cec51a7a9c1fca39d845d24278ff3b3b89122d96c39888324c8f22d4f1960ca38cc5164b9dc4fc775599707a0aa5aef7))))
(br 144
(k 9 15 0x4ba2653853aa51958b2c29d5e618af4ec5f88b2bd4f1346853abc1dca757b2d52116b908b65bfcc308fab6b936986af8caec6189ba957e32c42d0f5fced5e2fc26ecb2fca3a6eb38caedfe23ea91365a9252d552b10fe30e3e2cc8fa5d6a16624cb152d1d5f0b6bc0c7f87b5483ba564ae66d758852962226b59e8c394acc2c4bb29e7657a26bfa19331662c5aeb58c8c305ad7e76494a74fd315784ae7e839d4a761a26b324a538be244a74fe762cd3f24a53cc55e89afcb485a9f430d65662a4246bb3d16a2a526b1206498929ec8b24d5e6152857aa66224a770a918526a50c23b857d2e4ab397824e933312557d2e0ed785b1c63898c6c3694a4b830a953f3dced7e113a6ab6612d596226cb07b5f996af17ec72622bca55f883a44b52526d5caec0f652ced7e4c59632d867fa181329529e76bf16acb04c5073329d7e65abc15f330daa75fae5130b56597e0eeaf5390707757b2c8192ebf48b0c22d4a4881ee769914a8b08b5292e83ccd5e27aa527a56972975ab5e1630c16a8f9d8b114e30d6c22d63315788f2bc5aa96261627b295fe1ec9714a4fc4d4a52a7741c3f9074c54ead61b2c26458a9cc39881d5867719653ab52e254418839996a185166510665916619dd4a1870b0994cd4123e654192aab162cb83b5d52f70f7152a7619fe21ea716a1b54ef723eaf13f15f334f60e0daa77bcc42d51f579071165acf5762ecb57bbfd9625c5292b1dcdaa71312946d53c3c47d4e5d8bb14eb1133589b6630711f3b8538ee918389730c589966d9882ed1e539b453a944091657cee29cad2be7736a5e76f706d5793347d2e0af9eb2c4ba6c4799657c1d761dc1dd2f1f11ecb7bbfd72d3)
(br 90
(k 8 11 0x15eb321625caf58b5c29d5e6382c5fecb96b4c44cff2bd4e15e4e54ed35c88fc65290b9498a757d056625d1312ebb226a71528c8ff5389122d5eb165c3c619072c55e14125b195991965aec232a543ac5fe1197f8c394a16b36382460b0b12d2252e2254614a7f25d36b16bc0c5c93b44c5289161aa5961624ba0ecb0cb40c44cb5233520e58c2dae12e83aec53b4c1f4f60fac311ab94ba0ecb08392e40d13699a92b1970754b5e82f7)
(br 84
(k 9 16 0xc385acc57a164b4af58b5c4b6261c55e5891b4b4af5387f8498b196b1d4a227414c483a32a5a5e899c55eb314e7f88f29ca0c1c2772f44e82b329489a0e9120e4bd0559a2620e8753cc55ec514a4e5197f9291e50544c89a0b31116b157b2d770f18e29d5e47c7b41c588a762cc4658a7618c529ccb57ca42bd9662ce61e4c42c55e7fb2c15983b0d4e4c45653183a1c8b94eb15791f7fb165ad30c52cd5e31cbb3158610f4132c65ac4c57f86f2bd1f42c4a8ff51b1450459ce4c2b16bc0c25331618912947f95f4108f122a757cc49888f7fb4c3d94a1dc3b9ed07a08a728483abc7798b0d8a5742c6baa544c878fe25d4214b6141d22c325625b075783f92d4b9058625c9dc1d234112e8987b7f897618650eec511e45ac54b3911e23c3b95aa77f8968c5aea3d4a0dac50b9a8eadc5cee959478391356cb4369170e262c3cee10f3dca55a4cc6d95887ca60f5d57853cb56907741e5a914cc7f0da4b88d4b60e29d5b0f61cc5962956d13b838c352cb4294973882667565a767183a4453ac414ac5b08a758ce4958b6aac30a52cb31435863922755587f0ba0932ac97b69c4ea9165cb60f4116230c539866d62837a4c53abc528dacb15f1b13b32ce215f4b85ca6ba1073b22c4eca2388539873bb293425ce2289d4b12563ba0e276a730cdac596cc5aef7)
(k 9 16 0x14e2bceeb90ee1727757afc44caf9ab2c5294e0eea50a65f92947d5b3b9b55ec50b93fd7e21642cee36afccb0c33bb1494a160fb0b5882a916a52666d62b5d5f0311b42d4214e40d768d15e9da070b5f8af217036bb1c6591f46d7e2ec6385cc0d763fafc4c55e3fb2e862943692ac344ccb25228d12d79a8a722e7753c53b0c4ed4a44cc39f8b117c752841b572af25663cee62bf32c5594e1944b8dab957b5e1629c4a88fb0ceebf0ee17c36afe06d711622f1311765a3cda5053330cf614e772066d52abc81861c7cee32cbf5294e1eca514f45e626d57aed8af714e0be3ba3eaf0bb3b87753c3cff12b4b9122562aa2495a3e973bbdd722943d90f3babc5d98653bdd8a0b157c3cf71eeff65b4c7f9ae314b1162cb21662962d71ae35e0e52bdd5e18af70b16596662abcff1ee58a95760a585b5d41052b5e16b163882b5c1dc8b6ba0ec503ba06c56b889c2c398733ba06c55f845907659c43b88b9dc53ca63ba2c1dc8f4594a22cdb4b98a0ec557bdc3b94340c89c2c9b4a9030ee29e0ef70a787883a9dee956585794f3b14e45c4c4493b44d4b3915e7fa274117e518bf1dd5e32c7753cc50314e578bf276775283bcfd07a08838eea70eeaf98bdd8abb14a988a7468a744c9b853d2cbb7bcc6163dc1c45594e897bcd4538bf559622acaf388978be5faac49a9d130b6bb1c30dee2edfe1dd170772c68298c1d5e28307077879ee256730eebb83cc54e27a2169ea9e0e2ec57ac62e7bcc44f50726d76ff65b4d232d))))))
(br 92
(br 144
(br 105
(br 127
(k 8 14 0x294278ee54c1c1aeb69703d9dece16b3f4ce0f151964d89b22a52a4c99a457e2fc9b32c8a99b07578bf41c9ba0e8fc952e32d0725d16b112530d2e12f03478568d64da5e3e2bc4a94a5aa322d46d4da1d961264d94b370a53191581a1c81a5d7e25c99a3c18d3f3096a45a4c4fd0ecb0634fe664cd3f92abe0ebb0773694a22cad1dc5e83bdad1661a6d2e2945d936978f8a50b54d9b43b8b54da3d964dd331153c8ea368971b4fa4c51530840c556b3b5fbdc0a52849340ad676276970a92f6b69d9768f2765dafc61a6c298838c9368b1522a5862853b12a3c88d36a6d16779b88c97e418d6970de619dc4b9869b8f8a93343c93330d529b15e2d526bb27a9b8bd24d5799a2e0ecf)
(br 103
(k 9 14 0x23c7712e5a942bf11e45c1c47c1033382c1cde41d169b25e83a6e4dcc212a4b81dce3414dc7d0737850cac95a6e9b14307458ad142bf5a845d0c4fd1f3b89522e0e4ac875380f502bd0baa11024ac7d36a908f21c8b50ad426c8f0ee978fa066d61d649f95b978bb46e6e126a9186772f68b83826c5fa0e95a09bc2842e8ea95a4d52a72d43b9362865683a2eae0eaa93343dd3749cccc35e92b0a524d6a61c1e071d14215e95232464d27108b91821d4e6197495aca8441c9b459496186b17487ab54e8154845a0495097a0e9bd664a4dd0745a859b3127e7ba6e1069723d1927f2b14299afcc23dd37119348da4094a479232344fd42933bcac949ee0da970da438ef3f3de56069919de6e9b458a90da4dd52810f74dcda50a32a5618a50f756a4c9fa6e7ba3c5289310ea510e33a8502bf5a88122c9597e2791545ad45a91e2695e234ee2c5166d1262848d2e9372330f43aa54f3b)
(k 9 15 0x970614bcec4946f3b86f4952f59232466b6498772a4a0a326dac81b6337d2828ca4ca0a33598a8466766d2d54aa702eeb2778f8770debb6593b47d152ec57aa44f5159da2c8a846cecda7753c3c14b2515e4d8a54392f33589151bc4ba069124a47e664ce626111f3ba6e4bd2ecd2d5264945796a52a1c1026d2950e1b499a052f2f0614bc7c49893569361852e2c49b3694a2956b375d90b06d57c5448cdc9ea2b0f14a1846d0db598ac7c918da1b515879158f9dd4ebf17e5790b4cd1f24a99afc928cd99abd6215e4b92f23caf54c2c97c544596b1d4989332c2048b65cbc30eb31f0b5498accbe06187598fa3c29493308cb40c933e849a056abf0a6a47319995992abd760ef1f152a1042e0a912a526244a95089110b468baa911a6d57cc45095222d6a3690f176bf12b94a165dabeaf1d53c1c538a73997620450a2c7927614f3b40ad41028f21eafa9e76438a941285032ba7927ea908f29d0240c2fa2ca949ad4205520de53aa5273108b3c8a140c1de0abb488c312650a9d53598393b196989bc81a7698a0422a8f8f887a7e8723ec33b88f26d962fc8f81d64da1969dcfc658488dacb8e9bc2fd4e4a89f94c771965d896bf308911b42f50395a0e23d96618e8a132e62812be286b1c1cad9793f14f2f0fabf8e8658aecad4f2f0fa53c7c5394157cc2bf9da4c3c8aa1dd861e438a4c6f56823c9b41d5247cef2523ea7122c32e9150934597a40984fa162558de771871f0aba0b2ca091f2fd870336d652e0a79d9b4a10afa3f3b4b93b5f9e41525db2d038e88f29cbf9dad54af7)))
(br 123
(k 9 14 0xee45b2c25ccf65c142be764589722d864acad65ad49d845cecf212ead41d6abb095a369332cab5f8264ee45b2c959970567895b3c6792e8ab2c4995e4553e22b5f81afc5f915afc4c6592b30cbf32ea2ff5a85fbfc5fa6e26e5356e1f3b14787a0a4144794e2055a3bc3c204c63699e1b54abf9d833ca59e95b0f19e5286f36afe27435da345583c90a36d0425c6da0abc8e85dcc66e0af40a148392e9115e6da0d444aa061b49757d7d7e2150718658abe9711642b3e0a15f47294ff1762946f25d9657a2c819035f8935d95e9f5aa6c998a74292b29cda256815a842abcbb10a5a92f2ac9fafd77071ae17f3330c5e9162bcbb3ba9d0a41c408eebf35c3797ec34896a97133579595ab3e0b0b0976599e4d92b196d7838619966d0958939fc759647d2b6ba5c4fd1fac837b0c37926d7afc1d5657c65ad432c9b5aa946b86ba4c9598596970558bd459966f17a22d429f61c1c359961bcc34d8c326d3b1514dbfd161acbb22c931fe4b91e45b2d6acf9b8cb08b32ca737b0c2354e4a450caf4ee566165a5c85825cee8b9584bab457cad9617645cdc2bc8f459966f838a125c284af3a9bd36cf828a514a1bc8b4bb2c1bc8b65b3c658934b849b2d9ead15e619562bd764c4545276308b4bb0caf65c1e1ea9)
(br 102
(k 8 12 0x4bad60ebb2bc22e0a2bd6a2472b1373ba0e8b50855d172b116774bb3c16abb838206a2bb5f8811764bafc4fd1b3786f5782ad449ba0f2345a84408978d83a9026f578710bd9994741d5e81252b2a85170567a6c6b88da4c83a2c57a6c23e9b37916970de46c972be561ee0e154af4d8a1a6e9b23657a064acac91c1d16a108f49881a2c9795a0eb567aa42bdae16683abc4b95ed7083abd424d91f35d2ecf829074fc5191b4b8611b57657c948395e51e0aaaccc28caf1769740ad57f0b)
(k 9 15 0x41ca946427e32bf13b27e32a70f62b6766591615e65c4c29453d0c53d7ca627d5a5fced1a24ccb41d523fc2cc9f2aeafa2e7a296a229515accee32cf1ae2169741c22b1942d2e83ad44ce3224a45a5d52d74989189b4ba0ebf20a8cb5d624150b08b0eea8cac266becb7fa3435caa308ff36a67190a10cb99a5cc21af1920a918d706ba8bfd2f2b41d163fd0543c438ee83a849592b659ae9761aa415f4342c15e837fc644ed598cc3c3fd598ca16bf4388b47c42d5e478d72b23acb236bf4b8a98384b9175f42c4ee7b196bad59f0308fd45fe25e0e41e965589b0af97c2d7e3fe460cb4b97e4cd5f2f0bf266979dc7c17e57d1d2f98c1c2be8e8394e5f90747d2e29d07a58b513e27d1a5f842acd2e2a49f3386f3c90732d1626c7d57d06aeff8c832d1f4bb3c2ad238ec1c9b9078eafc0f21b51abfa889d867abafc5063e97187378cbfe064ed3f22caf11657aac9f916b508b494ee839e45787922c574a79e8ab8aabe2622caf9d96b48d4d15b40d666594e5fbfc1335b0ae22cb34b94c77b9ceea28d2364594e44caea2d2529d5e29c468cb3794eaf5689294eaf83aa48f8c3988b7aaeadab34114d8fab60ee97262ada9ea229c539968b196798adae7627c9bacc539b42fccb2ce827926e2d73765a2caf7fc661ebb))))
(br 102
(k 9 14 0xd710ba8942bf19e33d534115e5f89767857aa5af2320e216b56b82da8441d42b5679552844167f0b24683a6d7f03048c1e0a25d962844fa457e0852da859e2d48392ecb14226e935ab3d5225c50b3cbf16217f05488cf508912856b5917e2452e8aa4e16f70a1505ee2cc3da859f0f15e5f99e10747aac4493367a4dee0c255bdccf1128a8a91dd9e9317e67c8e8216abb2fc5d97f0f037c1c9755926f74885fa4c1ee1e4d4931ee664cd165ab3d42126770937b92367a2d62d303aaa5ae17a508a157c2c579764dd057e176bf0a3a5ca3a2e66cf15651d570da38cfd2e2a546d77d86d25ecf0bb57c5c266cf50c1da62ec34d76bf22ad71524d92e5f84d97e184ef5769b3c1373716625d365f93734cef5767a863612e57aec4b907578935e8a13b857a8566cf12e2bc9341c50acc4fd2628566fb67aa42fd265882051e4aabd762bca10ad7d97e3ba4d9ed38784991622d36cf0859369114596508cb0da9ba0aac5d87765855926cb54c3c4d845aa50b2ae28e8b116409be669b679ae43c26d1f3365c144c92e4187755840a4533498a10de49a54ab85148a8282a0536bf1339d9424cc43c5d9609b4092f43b2cde50458956770b12ae82cb102a1ac867d5c5fa449d9970f116558611bd2b3349b4def31)
(br 138
(br 140
(k 9 15 0x147416b99e8b19e87946c3146878bf28e8217f0753cd799abc10f596785fc1cff087acb3c46cafacb5e8215e4f96645d641e465a2c3cabeb3410bf13e59d667629f4710e5197f3b94d461eb51fe132970f30f0a721eb2b59d8acc7c7fc8c2d946264c317ea787825ca78fd656b3b4084b97e564a759e3e8789317e43cb53ca060f3b15e2051b0da21ecabf2be3e2d47d9655fd5d9e102790f2b583843a2c2057e5ad3e790e2af87d3c4688b3689f22cf22967923f5124697d8c87abd0243c458da8791f5aa1c4b86f22eae5aa1e7938bfe822aeff43c2146595e6d839570fbab996579b5fe10a8b2be1e8716625dfea30cb15e8136afe6225cbf0995f92e6d2667f847c3e9e0e30f458ff7d9e562bb057d3d0e4ccb526661a5d7e16a368a32d46d5fcec2d4a3408812c4daaf53899986970815a83696a815f9622c426cde9da0546a78f85fa1c8f82c4ada1ea68117e589767710e58a2e76a7878a343c87947412622d65e3ee1e8723e7d946977f9291fea7cd436a1f3129ea09415acbc439622cb4f15e5897f5398cce0ed3)
(k 9 13 0x2a28d196a921e10732d530f282b567858926af5f8af28cbf282b56bc0c2d69629e79878fb41cbf22644d1a2358a14f3b0ee4995f4fa8c3d220ab28ebf3b90f20eab2fd5e43cbf49d3c51d9e1dcaf87c4e8226c3ed363ee167958aec0de49a44579b6162766bd456a19f131766585095f434693635ccb2ad53471032d6862d55293a081773b83a2654596a987bdc43d420dab12fca0cbd0f16aa0a1ef79d857ad50f16af71ee4995e610bf9187ba0e6149d04a0ac47b92f3dd9e21ea733d1614f0f3ba869ed306ba8d8a35ccb5483ba446d28d7e0776598a116cb46abc9d99e12e559448d2b4619170765aa61e2bcf7163070b49dc579b6161b455a5e91468f70da2bc5548cd682bf08d7f95767a0e55d7e3fc55c1d2641cbf65bec2bcf74b956628ab54829dee5fa14898ae9ddee1175d9788729cf7adcec4bd160e28b14a777b97ecb0b6388774d4ff1bd0e5fabd1b0f5d857cbc2165e2157f0715af720e2edfe12eff588a75f8ff09b2fdff3b06f3fe82cb7b8579fe872fc10eff65bded26d055c1c83bfd0e10742b3cff588a093b30a046d5fccc2bc5797e7fa862e277411fea17ba8c41d163b97e17e58aed5e2bca32fd7a3dcbf6585d88745a9c538ee2bea732d16f79dc3da731))
(br 90
(k 9 15 0x28430d0e2fd1b511960c29332e8250867a1ca3a8aa441d4e20e87678cf45b4c549a657869a1e0e2349b42cd35f8d321669869a1e568397ea16790b6bc0c32c9319ea15489314aa16985fa44a5abc33e8235c9145b2c12f5924d230313e41c83996cf54867a4ca581a86d24ec83b0c9f94a53e0ed332caf1421c55ecf19657b5c529269f0a56989b41d1f6199e41c93107a7c7ccb558cf47c1bd2e47b2daea9a8bdc4dd1f5f89329c508a754a1d9e27ccf23eb3166448d32bd4e12e9312ecb5d8bf17eff67a045994e2cc8b51cbf4f59ea11665f8bf2cd2613b40a1ca310740afd4e0c2b31669729cbf1161843897d673b13e4ee9a17d662fe0f1f0be2a483a7cb330a4c5fb2d7622c9f2cc6b2767f85dc7d3723e27c8b2a54e2ed667dceeb2872764fafd9f51878bb276cf09741d764e59f3d0839febb4b9ae46cd35f8d367a24599125d834d0ebf67d0412e83afd2621cbf1fe25d7e51e7b3967a860719)
(br 84
(k 9 13 0x82a0f3f11a82abc9d95a4ee0e48c6f23e89ab50757d04559334a51a41c8d57cc48291a2bc57d3c46cafad96659d9f19a083bd1c8b46caf98ce43c8af23f075587d9b6321078c8ff658b341d5e79a58772768f29d475125e8f95e544546ae3eca797cc59e20ec51262ec935792325e82c1d4e4c422e0ea167ca447d3b4c54e13b2850efb1dc44a32a767ce4539070fb36c65762530727636c659e11222632a751d461ed31ae25cb30cb9991643d86cf5086b9871f15e7faec59a5e8290f34d0ecfa0836849abc9f99b5c678bb33cc220ebb21ecf4590f21ecf61a1c619fe12f196ba8ea30308d4b8751a68b20e8f9970f1a6368d70decb4b86f67865a5ccf1a687c1ebb6b2bb47a090720e6593632e1ecf50837c1ccb33c5092b6b86b9873f41e9e1ae891966ba5c498936b86fa7c1e82ab12e368c329e3e0ab30c1c932951e256839873f47c5294183d3cde23c9b18623cc26d67b4c4ee6e14f3088961aae3e4ec29aec3098657aae0e27656a5c3bb3c61a7655c1d970fa88cb10732c1a5169b99b3c6b88f4fc910df33658cb13f3328c65a4586196309b436d6493a0aac4cd9e30c9321513051562bd0746883a858628414d425dc1d9e25c48a826f0a528a2c468af4b8af575168bdcc4bab462a521bc1dd1a50c9457a2cc3a8c1d970f2ae9d847985960df2b518871268f1966f136cf0c54dbfe6629ca14eccb878659443b996613147f92642a26720ff3b88f659441dccb7fa3441d2b0c32ea6d9ea1a8b4e62f7)
(k 9 14 0x50481141147514b97f3b03d92ebf40bfc276a72cd462057f310972fcc212e5f99e4ecffad986a215ebf146621173b2bc4bbfd62470972bca8a9d0215e5394cbf151579dd228d26259846acd4e0ee6d22522c523226e8fa5dfe678b15f826e7ebf488205415d91958a5c6b8bb3161eb333c5f887aec934b8bf6ba455f0309733e662fcda4c465b3cc58787729c85c14bf10262c3d762fc828a120b315fc2cc5518ab2fc829054da2430c6f4d9370ef0585a5c284409549b0ab5da357e2260dabf1dd768d87830ebe9b0775f9761ae5f57c2cc582cc522f7067a2d1729dee10350aaecf0cf45bdcb6262bf33c678b12847fa2c3153616d7e8198bde6645c45e16bf102a71622c4a15067e528ff14f95c1662f7518bb15e5fac453962891ee53d3b538a745a9430d7e538a7458eecf19e508bf5897a29c4794f191767b99e2eccf2954ebf408cf29d16314bb3dccf2ae9da9cef31878bf14e214955fa24619ee0def73ba5c4cc8ba7f0b2ed7e0eeaf176bf1163ba9e1e0ef3b32c6f1435929e5fa1e55a5e931365f93b3b996ff7bcc522d3))))))
(br 88
(br 144
(br 107
(k 9 14 0x41519136bf0b34c94a20c9b33d2ea91074c5966794606d4dabd56136cf4b89da8e999053e8934cc2c9b5f838823cc23bc949965aad52f71222b47d3c8652b52e132ad091a49f57e2369929c12d3253cb432891a7cafafaad522bc51c934c94e9714e4c53241c9749c142b24994a7992859d1c83a62934cafe1608da0cab4284297cf27d1233e85799661246a3a166232d4b3308d9564bd6425d1f312950a4ed1b0d29754a9e32c72164d90b2369b4c896c2c38aa442ce2994b857a64998c74c95f0b1264b427d06439265791f330e34130932a955b34247493e89f14a83b1ce233427b233fca581d7d361492657a11e5f9ec9763d1c5392e8120623cbf32d8ea5858ab14ecb02951ecb38cac55997070cd2953e41c9763863cb4bd14703478692454e22a4759e52a3d96650fe51cff294b29b5484dd1c9d9464d9f48a88332d9f5923657883525379da9448cff3e92345497ac9494dca713b3890ecb52b1e32b5)
(br 95
(k 9 16 0x9b7fc5492a944da5d07276988a51ec28662cba1943267532764cdbc24497418913d8989852652d7c998fa4cd1e160da954dbdc4743ea4b133c89928f252555e47531a887907bd05372a7253c9f42ccfa5463a115a999f592a31d4c4da2a29f48a65361ee295133cc944c513a3896bdd2699858a54c483a2a599311f532ff8caec3c93f3de260f69348d5e15e610f744e4a795287d2944ccc429e0f1da8849a449fc4c2627ba390714e7b49abc308899e64a2152d53a96164c411b9da154ea514eff8cb1c1b4fa48e861f4a1149a1b1d4a40c9eb1c32dee41d8f518e840bdcc78984fd8e7b294658af8393f4ed497bc74244a57b8a3a958f138587d22b5948c87a061f58e31cb2a518e1a4a565bfe3244cf71ee528cb8e9ff034dad41b4fa4fd221f4914985acfc4992e53c56b243e461b4610d231cf32512d4882ccb51936a9c524f234834d8549464fa10ec727d424dc41bdc32d26c70e641902a72cad54a29414e59a49338c9b41a64a5aca553a46624fc6d1e41dc9332ed652a521ef491272936a9ca485ea6c93348f742ccf4e5292461ee539f9038399f493287919e695087ba043da4c4a53d49c1c9ec8c81a94cf2cad63a41c24c9f3cc543c8c3331220cfa49b4d214a1dc9f3ec54f32513b21e2a6791533e7232c3e94b378cad5fed3)
(k 9 15 0x4cc74ff14a7fb1c679368e8bb13363a2dfed30996789183faacd35125b0b639a6cd08e8ff3e94b0f13626d197fa5d7642ca921e3ea171312510aa750a943c83c9f4a78c89929d52ff638348ab25c6554c941c50b6384dcd2a167a2d9ab309922a67a2dfe11e9922ca719e7fc1408f98a6536ab7b8464cf2968eff26247454cc4ff828770793bd0c41d16418caa9879255042a6634755bdd5e1223e94b0f153130a554a32ff5d9230fb3120f1d0f250bfc8993d508792b25653191abca538d0c55a0b0b0851e54a1e5ff19156151465069929dfe24a831224a932ab5794aa96383fea2c720eaf15e2bc9954c3c0fe9f83947217075789e869a89fd0b63a84838a89327f42c48932a96391f31d071424d95231d074cd1c26d3254c8d5eab668f707f42d154668e91b1c19e22d4f1987867aa5ee1526521e23c8732c658ea5052937571374741d5e41c95a7b4327e83c2c498b19951ea963b3429e7a4fc54c8c54a958e4ad3f295ee4fc9b42c53936a983845952a567c7429e1e1361367f54cfd15295ee4f50b63847bdd9f13107285323dd034d9033dccf31ca714e63c1c3dd1e2454e652067ba6d5231c47942cf19e6921e8194763a9632ff5a81952221e815aa9c27b5f4cc7e22d5ac712f7b89f122a712254b1d4b3114e2a60e2d43696a9b0a9838b552a9c3696a2d67e877b8590b3411074894ab512a3294aa963c74cd0ee2a49153a3e4552309121e762851998a958e5645ac7453cc60eaf04dbdcda1267731c9f3c9071ef3f10e83d4c8aa6e1e491334a99f9dc4fcca3b95a839864a41c48d073ccf42958f1515a4fceef74589fa0e34a32870a541d02af11649a7ac75abfda6cb)))
(br 140
(br 138
(k 9 14 0xbf20ed306d5f99614f0f0c254c1da620e5fccc11669a84c254bec5450a1175730a9c699f6cb63840d7e65ad42d596196b55faec4ccb6ab2b55fa1e4b83696b1f43d4ed30c26997e0c2bf32e6617e69a145f92e699854e2e26d2a48b272d37d8a705953afc5661e97b2d6ac79da94418c7458a10c7aca6252b4d4e264b516b5916aa508731d067d09b3e85952a9c36853b1cc3315f85ad6431d6b4710e45a66a52673165abc43c8b2bd9612eb332c36afc65a46fb5d8bf1968b21e9dbeda63ec6997e2a48b34df6a5638c729c6989b4194ebf045d1ca721cc7ac879349534e5514f54acb5abfc4183e8e2af9989b1c44eeb22a54a2963613e7d13bb8a9427c9b3a8cf9dd64f21c50b57a0c4db2d6a10661047ced1b41d3c41857a0ccb30ccc2f4851f4479a438abe768d95646d2ea7152368a52a2852a232c839daa65a29636fb1123e8c62a257d64579f51e4b4a7c6c47abc9790ecb52ad58ed7)
(k 9 13 0x29cc70af9194ad71fe18e45bfd6641cff65883a0c839664ba65af031fe5794a3fca5598af53869cc429eb298abca565c3c13e4b94f2315ea56b8a13fc4995e26f3b529febf1fe4ccff0c6639173b52b2e1eb5067a9d5e2d54a276a56394d5b47d8af5a94ea56b8bb34c5d98e69a4c32c53996c70a75f996d34289da9c29e76bf32d6aa50a54c57e474428db3116aa565abc679a626267b4d7e15b42aed6633c5d95e699533129596ff878a51a65796a16abf2cccb87c74678a959867ad596ff0a55789954857d1c419968d95ea52762bd0665b3d6ad781ce4678cf14e5a8d216abf81c1c45da629c3094ebf32ca987cc55e0fb45d425fb1c43d965fb4c69aa4659162fe062fc65aa5a61a6a7152fb638d314ec721e34d9e83afc31e1ecb5aced4a1f62d596a51522fca3bed77310a97d829516cb5ab3c678cf5ac0c176bf14acb2a62e134bb18f07294a97d8bf27a97c1ccf5ab4dfe16aa505494663d65322b2cf2b2a55ac0daf2d))
(br 102
(k 8 13 0x156879dc5d936cf14296aa22852d85b1c284a79dd16d319e0fea163848cfe54b3c494fe54b1e0687acc638b57b8568eef724707a88ab2bc20e7f2bd3750956c78589f246af041cf2ab3bbdd3614a83246ab18e2951eb521e14a8f7b8a557995521fc879dcaf077878a58ba7da6cb246264329e5264b8895a8f72ac972d41053bbdd034ccf22ad325ad45360af328657baac25cca8390332d1e3dd034d90344ad55212d49aad0512e25a9b52ad616d7)
(k 9 14 0x2cc67b2cfb0793b94a57aa22bc3fa961644c7da4ccb2bd36bf030a84b525a3f98abf25a19f0b3167efb9d84990b488b552cb62628452896b53142ca1662afd5e544af0ab5390b216910da2e8eaa97dcb4448cb548a585ad5aec719632c4957ea55d8cb5781e6b231d2631d4ab309f31cb55286533ca557b2d5223a9324649a444551620cbf53abc3ca958b0f20e43cb5678b56383ca5ac72164dad57e41c9f8c791a0e4b8b552afd5e2cc63b2c5293f488f25798ebf20aa913f858a565ad63a2164dafc42d2e42cc53c8c542d7ec719ea91960bf25cb4af4d896a9616b56bc0c2958e21e2a27f26e8e52abc2aca18a94ac7067abca58791326ca3abd56a91524d90744d2642c47aa49b52ad5962d4af2763da94528529dd5f5116a16a96d643ba4d224b4aaa5a5a92c4553130a9e935792d206b552c2c3c8954896a67a6d7e052a5d9e1dd7e2fd8f512aa82a5a15eab11549afd8f0b030932c755aa442d8e32d5232c9b1524d997512ba4bc2d4ab56bbdc8a865a44509522fd3f33d6b590a7548cb29cbf41d6a938e85aafca710f8a865c3c67cb54e12650b1ccb5ad64494b55f99653a632357857b2c548659f6a142ce422cc71854218ecb13330afc7b95b87a9cfb9dc5432d1618e67cbd0f3dd4e25ca712e53afc2146d4394e9bb3c36b1df72d0c765850a06651646d5f8c729c63b2c11597a06654f8438fea12258ebf9dad54ad3))))
(br 84
(br 144
(br 107
(k 8 14 0x8aaf453b1c30d1f8584ad86952b59e32d29071498eb0b33d9a256a70fe47a0e0ee7597c2d8e0adac92c6f24ca51362b32556830d659653af425291a394a27eafa6dfe0bb59294ff38b0dee33432e67151962659acf196a7918ac99ecb30c65a2a1267153b1e329726623d2f47d3f12b96897a0abd26494af9bc4aabc0b33acb65e57c2d8e12f410acd060e4b54ac70aca5e4a23a9711707a0af42565a0953ba5cacc1e82c37baac338f252d034592352ccb9f8c747c63a066f16623c972ccc214ab3a59fe1627d4e0ea40ab4b312b22d1e4955a22ce223c9722d97036782f51655995072b4478811fd2e33d16cb20e0e3593fd2e32d4a32d9e471465590613f3f906971025594a2ae568f65985eeb5)
(br 101
(k 9 16 0x3342655f0701de5a97668992b26f57b1c28f037f95e16aff0a157c3d07668ff27ecd0ab2e99aaf63c544752e0b59da5a4a6c69710f8abfd9a41c8abfda62850b44c8c91a8e93310f3ca6432ad67643e26a50972d45aced139f90bb1b345aa32295a6ff63a4c52a0e26c2d4d34da3dfe16a9111a5aa958e1bc988827b2946994187d5c8287b4c498925529de1f4704acc51a1ec811fe8d69c1d5ebb12348822d769130c2451aaf8789721f1309da47518abfc50834a62b31ed1aaf6390726c47d0740abda6a724629c539166916aa5116c31253ba0eaf8784babc1474ae0e8b50895a552e41e3ac32ae4ac2648b3bc3e8eff81b3c2ae824dc4bced6a23c97941399bda65043d92eb51cc328ef3b8792d11b63099879a65ac7423da64b91643d3223ccf11e679956b3b5281263fad67e9781fd6b3f2589922ca73b837c159f1d27e34d7625ca167cc5360c2a6a5d1512e22e1ecf0990ca6187a949d895a0e569868e4eca1a2c234a1a3a872511a37a9e1e176ad82cc4958959bc30a060a194a714b3b87c755e2bd1515ecf0de15aa39ec51cde4cb3d5e13245a554b0f11e8a87b4553652ad42bebeab898712543d8de3892b071dc418ab414ee4cc9694298d1e0e0f70f0f70556abc4c52a468a9c1d4254c979dd2ea712e5a84dd3f36aac9fa5cee2a2ab263052d53620c8d2d55a7f0ad469420a1aca63074588b0dea14d82047b508e29b4bb3d8626ea09867b15e618c39bb3c9592b0c2a8c94c3988c34ad9f050918a8c75299e14ec70f65299eaf3b89f9ec57926cf12645c555b0f14a23d9e26c22d5b0f8a8a50a734cac9ba8ad43089b5a93b63b4dfef7)
(k 9 14 0x48d8e264a734d76af14e2161ed4eaf6384d94ed32d57626c4c8d353abd9f1d16a454cf2ed8e136cf11e57aeda6ff1a62d49b136af34d9ecd08334d5e22c9b116216af41984379314f9adee2bd763dcaf2ec2ed2ad321e7b8814f9ac2628169a6d9e08d37906c71310c35937bdd0f13196a3e42cbb57b4d4ec321e7f883c2d5e538a7047d0338ad48cc3d0e53bfc91a0a5052515a468de8741c2551aa787abd7648c7f86f8e94a24a7741d5e1271d10eff0e2a527645b0d6b0f0b5529078e9234ed1f4adfe0a1ad92b472570761c0c22e6e2373756841d167538857a6c43e8e57d519b8af83c943ba4695a0e46c95cfe6e8b0af4393745b0d4251c2b61e8711b56cdd075ab359e28456ad50f1322b56b1d10f6797613b56d2b5ab3cada7695a9cd2ff1562ae4a24c7fa76715aa94678a142c50b3e4a127151270b1420f6654991ecf5ab3424c0b73b46e1ecf4c90b11a21d42cf928832341a53146a854eaf09f9dd07858950579fe770ee6f4292a1bd473fd1aa15383b92a8d02d9dc989bd1a26e774290f4dd0ea167b0d8eb3)))
(k 9 15 0x2ccc516653cec53abc4bc50aa2cf59b0c858ab20d8ad723e15ea726ec33ed9e14acf22e5660e45d5e5659f3123e6393767840a855983b0c22f31628fb67bfe5ad31423158e1661bd4f515d8c5698a8aeccf1316393169b141c58e5449f5d99e62b2d4a4b49887159997511370f263d2ea2c502d4a143d452d599514b4957d996cf7f8bb0ee41ca5479064a845b3d4ec518a678955395129c98a5576b303caee9620ebb262204baa733e5ecb57869a1c4ba548392d0a14392afb67ab441d2a41b142852f2559eb332c8f84c5f6a3a88cf41c2ee0e59d665aa761c3c6399e62819f5959c3c5d98b0757865d44438cba8b3c5296665c3ca8c1e3a1670f31c4ac1c83887a85052556665b3d862824dea265aec30d4225682d44e24b52a2a30565b3c416a24dd86c57f8639670b3148598667a1c6299ea36bc0c5d99e34ccf262c718eb3262cb5288798e53d4431e5e12e41acc69a9d0f4110f538c518eb31a6a743cc55e29c8f903838a787d64a318e41c59b1d0650463a848798f31539972f618c520ebb20ecb206315a60dec52ccfb0b5599c4a75d89dbed8e870c77d8c74184090f98aec1667d9a676c753a8c6397630c83628bb598c7262bb53861a85310c7698d398d05972f7f8cb1c55119741186870976196a41a8c46e62a0862926830de2956a7d9c50e20ca751b1daf15))
(k 9 16 0x11532cc311512b0761b14658cb9094620ea7acccb3cb3c5399630d0b098c3d8627d4aa75f931628a715e7fb147f91742ca7988a752afc42d7e22e7fcc45f92b07629074c44fa954ec3968cf3fe420a762825d3f333eca75fa943e88153abc53d7e458bd21ebf7dbfc878bf4b84597c43a0e0e28c9f09f87a154ec38ab4c2fd1230cff13b8d8d65fa954e6282ccd64c57ea53fcc30b35790f2cd861acbf52a9c7fb1422cfb528cf7f9e65a19e53cec678a553abcff2b27fb0e4232cfb53c8714e65afc5990e29d7e851667d8bf538459f6b332c314d6a714e65afcc33b18a2954e4a5475045f8a565a833b083438cf29d665fd3cc2af10f7d887a0d6620d9e4ec8548434d0a6b28d4ec311630cd626457d6c17d4a8b5997e2fc0d2a39da966b22d4e2159621c51a9cbf17ea50a32fc53cd61e28cbf21ca59da46617dbfe2ac708b539a642d154f48a9154853d53b2c87bed8e11669b031554411669e062aa8cf47912e9c8639a7714bc639a7598aa06874859e14e6327cb326f0321632e2a53b1c4cd4e4cd8ed35f8bf41cc717e8390763c2c455a663a9c31d060a787ce51520f0359996cf5785f996932a2579464395141d7ea70bf4b87da1ca59cb3c8fa0e11669a1caf67c0e3a41cb317e972061668787883a6f0326ed35f8b31f68763a247da6e65937698613ed8e1970f4b89728c8b31cd320e63d3c659a663d662a1ac3d91643d0eb32fc2bd0e4b916cb81b3d8617e65c0c1759d9f665afe1ea7139698c71465f8a3a1df62fc8b65ce418d7e978788756cbf32e06cf0c729d6612d639a68728df61f6a75f8692cc43a2cc765c55feb5)))))))
(br 104
(br 123
(br 107
(k 8 13 0x47c8d0972b57264c9c93893975865451b133231034da457e47d27648ac92c98b2481a632362cb41b57e589722e41a53136b255a132bf2c5362c4ad93c8414e98c8c91a0f5107b1e646c520e98c2e5a1f4ad14e24d624c50756c2e42c706992834992978f853c7c81c9452d3e47d2d4b9c686246a74688f29e161fc8d4850b0979694281c950649d0b14e9f92e2859f2512f0745864c7c2243491323a491fa8a3492a572751842d242143a96303a4881c8e526d0d23fd234287fc95590693f8de91d2529819ec5947592a7a8f95925f1b47c4957e37a3f23a492b4fd1f1035f8b19fa3f2394a5c94891c0e9249d518fa2536b50bd4c98a8385ea641c4448e29b5ed6446ae63e28c9917228451c0c36a4d07b6a34a1a4e85cf65228ca75344d94e27cf2256a74caf642224b909b3163e85cf448d465ca3662c1)
(br 97
(k 9 14 0xbb0bfac82fe0759379fe911764b8bf09b5ea5c2ed365fb3d220d24ca9c539315fa8cdb21062cb46dac9fe2ba6d2b44498b2d0833f92e6790318b2d379fe6915aa14d862cb41b49898b2d379fe771312ea854e2433104b551379b6624b512a725c1746f4586d4bb3d96a909b3799224f6b24e628911e5375918ac99684a52e81a6c9889912e9bac9935106f4dc9e4214937a6c49d313783ca6cc5ac8c529d932d01b54eff4685ca5d37215d8649fe19237d36b27b0939bc4fcba37d665a8911a1bcda32c1a434d6ccb379934da8844974a8aa66f0fe62b265b31151574ee1dccb4683bd651b262aca6ccb96a5d522e46f485291365386fa686f14253829ea26f285365d9e85d8d69f09990a9c0fe4b8da8937a6d7b591722a4b9ae89b132a72a4b99085ca3662ff60c7c2fc9753890ab44f94ebb14ec110fa0a424851643d0e0612265aa1acaa4ba2b4c11593d9214b4928ad94a4224e6b96dad160d7492841175f4fe632d85896d6496cc596a937824577210ad9494d2b6420da5d8d729184c596aa59307)
(k 9 16 0x20eb5092c1d6a9329c3146b29e56a303053e772a23aa9a98a3c1bd52acc9425d92952520bd519322f53e55316b26497ca694d64a9e3e2552529c9292b670ad8f97b2183aec25e42959590df2929a890bdaca5c2f6b29093d94b063e24a8fa5d9617b212a42f6432b67856aa4c10972426f33d5acb06d909514850a47d82bf0a99689913256c9996a44a929ac18f8ac9a41b4de5fa64368eaa990aee629b13b40d6a25e4226cad2928d2764da4eb508d4bc84a909b9e86b26290a6d1ac18f8a0a521274193ad4c11231231f46d1485952093a1d140fa534f91e24e3f2746c860e234235762352f2100d73b4ba4c0d6979daed1a8589711b03485251131f4dad44985d47d3685824d0b35a0f29277211214d93b49c7c4d97642d2149cc51ac15f846a5c46c1c8389b28ab4a428d23f274bad409390a352ea9658ad056c1d1b210aba1536c114fa1a164ad032830732e4eb50bb25683a4c87a42cb4684ad2665c855aa967ae42a45fb06822e426d72c111254b2c6285a9534d0a9368b946b0682bb8f8cf32c314a14d91f5d98e65d4447ea2b59284695abb046c7d766394d65aa428abb8fb06622a4122691e52e4c4da9b17aa731ccf0993685aae51abf1313698e5a836cc42346d9bb3d52cb0ad285366585ea6c67b2e4f2b05ca3582262a965825cd24c4c14c8c15ca34369591e4b94b8b960a6c2346f98982a95dc7e42ff)))
(br 129
(br 107
(k 8 11 0x10b2159c2c1233c9ed5ac5091a3cf225cb348e42b106b4b946292794d84650697232a3232465fe51d292331f919929b5883789e26e794b4fe44a6c2783cd752d24b693f84852d379fd42b385838846a2d729724ea312e51c7c42e9211a975ca532512b518a3a4a38972978d820e8ea325d171967ad42fc4a972cf9086293f49afccf94851a645a94626ea1545368910b1429bacc84859365989726d6a0b69bb15472911ab98f82f56d4756651972933145088351b3e32c1)
(k 9 15 0x16665aec10f1d0b960c9d7632cbb61c7ca898a608b108f58ad5962ce9bacc8f2d44b967210b54b982484b547825cbe5cd1d271821528d306a3375993d21d231673765c64a894d938ce15154d344656a515522648d2a6a2b313646b050e2b62e447359361362e51a7959c849085f8cad4c14bc7d76ff122485721368cc85fe47d1910f1231f4fe8643d3f85a328711211940aec934bae42831f8d88f91b47d76978cbfd6a09b4ac7d192168c88cc763eb904dae5218f89baecc58cbfd82bf12212eb912eff173275a8b93fc619722e51d08da8bfd0eb3097618a1d45fecb54856616872e44bbfc32ca325eb25cc9c21d2730d465cb041671d43859c85fe10eb324e8f25d7219c6f0de8725d86a9958ff42c949215cc9c4b959859fe0bb32c6ba1a5d7212ecb4a41ad2eb993ad430d465cb042ecd61aca4a4a4aa1e3a504a493392997511965991a1bd5a15a6b4bc85fe1dc49d0b37a1c4a9969761824e8aad0ada2c7572a98f8c32e45985691b455c8cb0a29bd0e4bc7d8632c4bcac4796623c8d65d443b91e2b48d5988f22c8d65d15fea9047aa493a4c975c82e52647c9c95a7a45a1c47906977fad44a89325cbf7f88fa85862a572c18cb3ca8897d9d4f549220a967acd861529082aaa6a2b37f867c9c60850acca967b0c548b32a59e62bfe562d4c130c2fd2e598a8acd7616a54acd9e62bfe32c7))
(br 99
(k 9 13 0x2cccf049a5ac5958c57d92b176fb9389498ac12524a42a526c5a4b3e26910c14c9522a220d8a4ad5134aa6925453d27620e7ab5276a89f632ff0a11374a552b30a18c9fec153896bed76142a73ec08553a8446acc94bed53492262a5667dcb59ec30a10f659a1459d0ac18c8b530460a865213e27b194bad56216ab314ec1858a4c8c069aea572d51942c162b5c8e9fe61aba5a99619ec3968142ab93ca46493196aeccf176c525a4ee521932d5d99ec3838b53042ce532d08dd7433d4229c8759cb652a91824c448ca65ac589c3c33e560a755a84468713ea4e0e49c54a4f0b2922a59e9494985c1e3a20e5d25ac94a44fd319b85d152c983aec306564ad6629223cab9f9741de7e47b242acb39f873539be0f0b25a4b4832855a1cc49d1a1e4348f32d56d94de1531d15a41c792a65a2a543592eb3d862ca46a4f2b034a36a30711956ac4658bf0fab315acb8c9550fa1f50a2344c9f5975183aec465661272712650cce0e11a49c6449966a923254d2656cf7f8938ad8cac4569625a8932d495a156629d1960856a4e7398855d6496b2455885599629383c2daf21)
(br 96
(k 9 15 0x1bc9ea44b91195591949d45378244993faac2697a9709a2e8a15e8da6facb0c07f3792ea78f829d7b1914e465214bc7d76ff26e47cbb31428f5d62ca519899194ec90a16536331f5c8bb12146c7cc50a7399726288d5dc65febf0c35089b5e89ec9c28516a70d63fc9b50a5e5614ec509ea532751a86261574b552771525ccdc4dd86465fe5ca5df6252a72528ca6c54ab248893d7653131465392e0bea329c2697a97acb0c4bbfc48529ae8979eae63ecf09f2cc9b28ea225aa39382664f1f538892e47fc759e05daca8d8a2650b9092d226a10c52d88598b5d5f8de49d2f1f9484285a942a7b3cf46299e8d0a167820a653d53af632d72267f90b5c83b8be1bc992a54e4ac7c4a4c58e89f29c3b8be6292a1a54f1d8fa444f4bd3f91a6285498a6d24e629525d2350f1317aff27611b3d8fae5760a312abb8fd6417707116a793a44518a35d87b28c54aed0f133fc152bb8fae59e0a75d8a92ed9f070bd4b45463b53538a324e3f92d548de9f25c3f9422cd2e4b53d2f4dea7acc7d870f)
(k 8 13 0x2353b2f48e91a5697b072a24a4b946a4f1f1923c8a71e4c96190704f96d8b1326244d074c64e85d646290b475278fa272923e89a62c948cb437a467f91f8e88d997674fd5a32d070f31f23e8993f83ca6ba064a9e770723a29d871f32ea247c44a62a724e64c1c8ea62870de4f99e6486f3250f1320e53b0e5aa90a761a4e7f853b0c538a89b566ff5e84c95246d44b96583252e6794ec30cf5491b1e51ab98f8a92e427ca754b0c4a51632ea32783c843fd12948a75ca1610e93885cfd731f1524a4c99391f5cc1c599125c9520b3b6cb496c9e53135d82ed2eb96590747c8f90b24aa950a1c1770729d23270a727c35a5c4f92ebb152b38f845a5d96b915165bfc2eccb93848cb5125c8cb548cb4b432eba54e5aa994c4d9eb5)))))
(br 144
(br 107
(k 9 15 0x9929cc713a42d0763891a0e99668af216c717a48cfa48e3ab509748d074c90726d6acda4a8412e996694ead18f3123e679267f84ea549f16a3e922bd0b517a97a485fa74bd9ca041329d5f97a930cf25d36ff7b9270af93a5e839312ccaf1224bd2459a6299a389ca74839f5270b638cf42c4c89985a4c2c89f9f67228caf25c85b1d3347132ff66c9441d8e3dc83b1c94962aab354223e1fe92b5568ad12a9d10b4e95ac7988972cc59c2c2843b9f4ad2cc4e5274ecc4a5c1e16c71365981f562b38f8c70a163a5d0715a1fd4225d62b385b364ac917a14e9d13a6794ebd34893ca63a47c45b3d9a4b442d8ebd1921ee85d649913ac950b0e62c10934591f15eb110745b3d9a1829316a92b3e062b467a2a9daf4cb15e5e8b556a2dee2c51f24a24aad5ab3c4563ac1083a2d6a1e48a91595a8c41cfab5256c1ae8c10e2679832baaa620839f4aaaf15ab592bdc182998fa4a5052558857c94b516595850d426f83a2d9ecd938cf4c50740c81c9481a4ab523ac108b09358abe4acd85ae4588bd5ca4a454cf0fa50af4649634d5a84194e29eaa9d06f30cb53891533d4253af5824c49198298af4ad08f5a8a791879275667d13b3e80f73b479f56a6484ecfeb50b59d9969d12f49e960d29d1f6760aa8f95a9d422f49d27695a9d83151074ad2f3885368eaca85966186123c3789322cb3a5abc4b9832f538acad497a0e9d92c2d8f19)
(br 131
(br 92
(k 9 15 0x12729c65916cf08b6785095e49c5457c2c2528ba1a62cf8eb049891fa1a4e24aaf548238b559c2c30e7e5a9964c6ae9b2a49888b4995d408599174d7fa345a8af32d16ad12712240a934d468af11e57a2e1613e7fa2caf8c9f62abb1762eca147d314d8bd26c5a9362f516cf30c5695d4c51abba18af24abb12f28f3112f435d99e8b2f61612557a6c2855e8b30c22c9f9294150d5e49446a7e3ebb2824596a57b2e4e04ab0c4d916cf5091f1d24f251766595961cc552f7099a16af58810b5aacd42494b54f9254dabc2caa14d8bd091a6eae1becaa1938a9152b30de4184da5a46a157a2d9e2467fa3419d6ab319625d36156af8587732c34abcff46a2d76cd0929855a24461a6a3a176c3a29291d45799e9130461ae898c743a93153a349287530d3624d2e0df334955e2d4579851e0e65d9371f2164da4c278baaf53ab426d9ecd5493f23cff11a66b3c7f99e1f4ad2f88d2b456cc47d53a4c7f92f4bb2d16025cfa91b2893c7cff2fc85abcc21e47d8aa4c24c8f548952444a98525578a924536cf17e244cd5784c917434bac57ad3)
(br 86
(k 9 15 0xcf4c467b0cff1961331d26c8cbfd7649c92a32ff6392714e67a6c3e8c74c93131ccb45bfda632c69d2469c9427d96699273fd8e9966ac429cb55d84959e53b4ca494e93b1c3b99e92a62bb48867867c746791533cdf3165bdc2ed25478cb2631f5399ed34d8cb29c9989d8ab1c4e9255d85aa4c9b67b4dfe23a13b5598b2c26418e62a765b4c6991618469d043accd2a2648b6590f262ac9fed39282ed14ff07731b4d4ebb020d3b3333cf63dccf958b385899932929fc4ca75962467b11acb0f68f53b1d5e29c4d8ee43b3c458b6879a6af18e31d422bca769d640d75b19f2b14e59c2d8e05d4db3c39a9da61374be931d21665cc4358f6458cf4d997597b9bc256cf2ed8e33da6ff618cb0b36389765861a0d25132cb57c2c929334958e27caf6185793f330ba7fc94c365a745a88795e876186108f26c7337a764acf66aa44b88fa9d522744c869a764a031946a2d30f6c753aa55e29cb50b58fc94639554c59614e4eb1e4aaf939330972bc9b32d3a58b4dfe1591973154bdc262a754b4c1851e7b94e42cd32a447c9c1ee4e7bcc53ac7619332d52515ec32cc20d522d52514257cccfe15f2585b1d9ac9)
(k 8 13 0x17a3e92abb3043e895304c96191913f378c9a5c2d5ec706791f4e962a93264acd0f734e3a0bd92b4dfe34ca718e699767d10b639a649442a5576999884ea66bb60885b1c7fa559209598abc69976ff0af63b247f95ec18cafc474ff698c72ec4ab4ccd1763fd8e6689569a66622ec2bd2a4eb4d271a6ff3364a09d98abc31cd35ebfe3215e1554eabda632c6414ed34d8b10b17fc7cb30c64ecc55e61a55521f42a5ee275273fda69564b2c1fe4a63abf6091d30c49d36618c957898a3aaf2b25653137992c354b2dee1968c8a5acccb8594b152cb1970b8e89d42ccf04b18e9645a9c5894e3f93ecb93abc256a78a93f8592b5ad5967b0c6784e91b192632765bfd8e18692a74b114908b4ec9552cf092b26163253a67afc948999875518e57c953a15e4f98e9924f2958b2d9aa1)))
(k 9 17 0x34c4eb0464982a2863a9e624c4c18fabc5a992c31766984fc7d82b90a78a99e24a9d2f56233cb92c56a19e2553a2754f1b1374e973036085ad6d2b16a53850934ad1f6b7156391533cc124a25d5a494b55eac5a624a9d2c4c112a4fae576ff1522c55e7b9a63fcb5093d34cf81a2aaf22af712e59b354234c938972cd6a579a6c919e7f88aa9ca2d555e19f033dd86a90af25d52cd56869a9c6999a990955d9a6c90955799a618c3255362bc7b99a184bb1bd5f33037bdcd34d8f711ad343d5ea706f7bb0d5aa99882b59eb51662fd2ecd0ad6797e4b8bf33aec153155d830ab4b567abc8a8bd15aa94bbdc54a628a8951eebd2a52ed35c82859f270bd1ed3a23e7ba4e6d6989d57cc43e8cf4c64e050a759ef74d87d176938bb49d326d69bfc5784cc9d8e7fb3425c2c4da4e95b317b856cc59e15a2b69af715a2cc4e95acf50c9c1569d4a85d9ee610f62e9029d56cc55e2750f206cf13a5084ecc4cf56bdd860d356c7c4d869aecf71a69d56cc431d5ab315a81856cdd2b7bb3dfe42c4ba74579262cc974eab59aa90bb7f9315789d04ed355f270bb59bfe064c4af1625dbfda6c91ee3344bb4c34ca93d92ebb0a94bbdc54b3cc215ecd58ae64a19f2715aaf08b2a55aff2e428aaf8f8276b2c3678ad2c48f94259a469d04bc7d522b4b112e91a855e2a4b55cb3e4e2c42ce3e8aa742856a49d52cf0b333d239385cace6ebb7fc0c152a722a29e62af2e63e14e264a75688f12b1f4eabe4e28ebb1164c64f15054d356b1f7fb4c24ea18a88d262ad539312cc2671593a853a4c5622c4569765884d08d5398d43157fb1e32cb)))
(br 140
(br 129
(k 9 15 0x9196660c9c2cd2530d52264c38a982ff1722855e4e8b9142c3548b960b3c49cb34dd526092b7fb1c5496a09d54a5c3692a54d1e8a4ccb52cc2b68a99aa46d8a836a744b8bb3156653d3391aa450962b59386292358abd8e145544514bb2754b0c5a9152d54223b3351456d1c4a8ca389432754abc51c40a8b27548a928456a056ab9678bb2471515e515625089963a7462857d063e112c32c459912bb09930e6ec5a8a2a55c4591f61c9d9e5052563aa4454cf3882250e47aeccf4085ea3a8f5884595ecf45542b57fb2c25d5e5c98612eaf30ea2324992e4c38a86195ea112e22a9740ae56a26c4aa1c4f56a9992ab9608236815aae4c19b8c72ec18eb133e7213b4dd765b28c589b49d87d49646c7a8a746391fa091f61c5433c8dc55022f53d19657a371550897454cf58ad49b88fc753247d6ac17fafc5887b504bd1924c9b492a8c5e8cf518b136ce464d153a32451ae428d625c9f458973418a8b10b348c59ce54253c858919f6a32558a749da5646d2b508a1a0987156388913ecf0ad8a8974f4ad67a042731540b244e947678579962ecf49d0f2bd0ba5693a4f57a690fe22d9e272cf116634097a7d0fab98aa8442d479c8a39fe89b48bd1652947c3f83daf51e57d1e464f56d09d2bc79419f62a2bcff24aa311d5153a57a0ccb67ac56a22c67912c323a9914663a744ead45a8718e88aa8c9ead5728129e1136d5a9b42d512504e29b88b26485a3e4e59eb541af582d7)
(k 9 16 0x3eccb18a7d89d29c579fec50c5579feb165b1c057a7662cb9998a32cb92a63e28b1f3158209b4997ac167cac2bcff5897215acf3155233c2a59ec519eb905abfd62bf5e8af09dd45454e54eff11f33d862088324e71a2b5c6297e6b82d59e8d5c8ff33cb90ff55caf0a74bc7d2abf23ed7a28cf0af67b5d7b2b60850b3cc316256860af54e4e4b112e54a72cf50bfc5898213ab33055e12e9cac4bb7fafc2bd523fcaf60b142bd4e4e8a716691a744b9662ce1662ce542166919f4a2a74216464bad5622c50b15e50a9cc518b2b10b4ad4ebd60b5d8f1b06d48dfe838a695b3b16b3d8f9070fb58942ff35c2a4c3266b98f82c5733383871132459f6b17fb4c5799e29c817f96241c41b1411f317fb2c3155e314cb7fac4588c54795e5f8b128dfe2a59eb9698cf1862d5fea718657acd83535e858972cf0a9579860af25e8a99af5731f0af65973271ae172cf2fcaf18a2d55ed74085cb3d5233c2d54ed75eb0656142c518a56a65412d493bec498bd2fa764e8c53ed160fe4fa2c4ea36bf17aa4a4efb509f420e6210254a0d42204a14c5922934b59853e267d284c122624ca10f641a754ea9628a75b47d4c4286aea9c4c1ecab52667075f86d2842758a4c55a29d42a965abc569820c2ad6482666f23cd66794e4ce930750b0c3d8d6458162509a47d53ced661331311a578b15e88350a9d8a0a353cec5898a3594f1b2ed7e0b2a75422b44ea857b310c5358ad284fe2a4bd53cedf61325693a46cc4b109d2c853a355222d7aa1658a1162508a92c44f4aa3ea85f723a4bfc5693a274308691f4348fb4f9ca9d421f4fb0a732d1f4f58853a04bd608ad1f65a89316b3925291d44fab107f29cfa29c134d23e9fd6aa1a4b5d8f15))
(br 100
(k 9 15 0x3142453162a741b54ec16bbdc7b861cb60ed319a7b84d89d5798653cc5a611f69a9df61dd070ee4d93183aec1259fabe3e2be0e24aaf29c579259692d95c1e62d3628839fe266ad57cc457bdd96a9085b5e7a2e48394e7dcc42fd072bc9fb5c35d472d98b062a44c5dc1e1e186bf3ec4c64e87c1c5a90b8d8b94a5314964ed766acc254a8a16938b366a84152a1578b1152a166ab48a8a1668cd19b0b5f8af30c4561693840abda69d0274d2a78a8991fc9d0513da9d5e1ec7ba0d86a902ac834cc54fe2a5ee1563fa6616cd56cc60e2541fe958a91867f9fcc62aad060cf4cd9392707f66d2449ca94e8a95689d27e939fd9b318aa85f62924fe631515a5264b1b0a79e8619f653c56620714c55ead20e7dabaa1256532712a22a772bd5a2bac13351550895166609498aa867219a56c5461bde630b6bb1c2be4e7f8142b357b2c66afe3e42c1b55ec50c12be1662ca46099a6196b1f0b38589f98e9d28685ad48f8b11fe7ecd94c95af03)
(br 96
(br 152
(k 8 13 0x45427c59bfc4bb3c26e66a78abec2446d116539867f44b5c9385ea9c7f88d57b162a0a97fc55f63150b6b82f68e7fa841026953932c589b1c4c84db3c96abd5221e6798ec52fcc38982a55ec72fc4590f4c887c7d0b61acc8a9a64558622ac38e99a4545dc3d66b98381263f912b32e444d12bd8aa2c1fd662b27fa257a7bb0dae1a66b98f270977f97e6b8a319e3f93a46b1c6b98e67af46798ea9508cd5cc55f73f17225cfb132a12e5ae49c96c7c137074aafc3363eb90a9969278fb15a6172812cc5794ea917e14ec563c4c244c7538c72e5860a953b14468af66ae6670713e678bd21667b0d8e1c57e31c9b142c3538a72fc33552cf5cbec22ca32c8a35985395e51ae5021164ba257a2730b234bd14ec563b5e2a4541454a95266ae66622abf31d4f070b9255322d29ca54c753b5def2b)
(k 9 13 0x5e97ed65393729d0b17a24ccfae848d754f275091b42c638a730d23274acf4668aa4551a0c646c0e16b90c722e6e4a863a854e28d72c516643d2a23649d0b45af4956b82bb3d93a16d7508a90af85cad721ae990a14f91b5f850a8d9e57cac16526349794f55e4f54227b2d13d4197e932853224c48a8485abd4ec762c4c5c85392ad71ae93a8446daec50cf8da2ab995861b4c85a4ea124e89a7649d42146538d32d13ea16bb158efb10f16707053b0d8efb24e8589929cc77b8459870b81b5d2a10f599274f58f0718efb0b55990b08b1f8192742d8e216f724ec7217034ab5d4221e2ecb347d53070a9b6bec548cf47cd78d8679a6952a4d77bcac30cb593a17035c857aa443d6669c1c5cbecd70a722d9e046a2d5e956b82ce3abf11d54b3c83abc22eae51b5e2b2b1260e250a2c69a9e4e1c49512a8b29d5e49d3b24ea17d84594e9315d8a8e654a849592741eba24d4eaf89850bec539432b14214e9daec55aec70af15e4fae42fc4f89f51c7eba996bc0d8b29))
(k 9 15 0x6598aa912743d9ab304cb34b56bc0c7d88ab142cd97278991b45498c9cc56bb1c1966bbdc7b88ac760ed39590743c6bb356615e6292566b5e060a10bf36b162a4543162a7d33567130c58a90b315221f4c557c1c20e81c949bdae1620ea1938368fb1562b5d8e931f64d84558a284c593b1e2631c34d2763a06cb07d1e46d6392d54b155e12a9b09d9296b030fa5687da5450d764e2443e9f71562b1dae10f41d274f92763b2c7b96649d8e524569514dc9606d766c8c6292a8d866a6ccf16ad709b48a55ee1ee916987da0f152d433d4249d0f58b356602bedabb83c3c46d0f8f9f643c579962e90fa38ad4752b49d060ed319e1435d83bdca082674950c1d9e65b35521eecd12315eb366c7c518494f645a16af4889149d0b668f70e2cf19f2742d6ad781889a0ea9091a290733d0f4e57a1f71f0898fcac85845d159e62af483c3d52d30d335d3948952f71495986534c1a69383996f70b31bc69966a730e0e34df68d20e7d8c332dee266878c329c6fa2c1c41c9733e7efb69ab5522a451a569f9845f89767bec33cb687849abca9a5cc20cc4799e8b43d53075ec54999367b847d966ba064e2664cdeecb15e34e0e34c49cfdf6cf548679ae8b2ec20e6ba068aaf28c12f3f1968b2be8a51c9c83c3d662c458b4caf216d708b8388b6bb3c5899e85c3c12e44c1da627e579a6935f8af0af998408fa388df3345c1c69826a047d2452efb6784fdf6972bc48a2daf155eb3662b9)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 121 (by decide) [106] [132] (by decide) OMA.W315FirstRed.r_bits121 OMA.W315FirstRed.b_bits121
      OMA.W315FirstRed.closed121 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e1)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
