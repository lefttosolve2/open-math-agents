import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H2`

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

def rootR113 : Nat := 0x420100000000000000000000000000
def rootB113 : Nat := 0x200000000000000000000040001f410000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val ∈ ([104, 118] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([100, 106, 130] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 120
(br 102
(br 131
(br 140
(br 79
(br 117
(k 6 10 0xbb2ccc347c8f89d244a55992f5d8a5619dc7e8c35292aa114a186a9c949fa96a9a9c50d2566851425c986cb)
(br 172
(k 6 11 0x52c528a534a8c52b1c73996910fe5194248887a743eae4a19a8cb2bdca6297442d66578c743d8685031caf2aa56aa15f2f4ddca4fca343c65b1c97a16af9aa6452d33aa98a2f47b2ee5efd)
(k 7 13 0xe72bc29ccb489722974d06753997551c94d2165215e31e7e8dcd5333111f65869429323e8c5494ce2f65a30caf2f47b17abb25acb978879478d99c3150b2d9489128cc78588590ac72ee2f63292404670cf29266ba929250bd8ba528596857c942447f42946a507b1fd4242b169b13)))
(br 97
(k 7 12 0x1d665a5c52b1c489562148d07332cde91538bb1cc245ce3145142ce450b2d2e63cfc5294f2f0a72adce4d54212eb30eb59a9d0b0f14e2149aaf53a5089cbad0f21e850ee42a76c752a3c878c55094a3f5392b27dc3d0aaf)
(br 85
(k 7 11 0xcb0ee50b5c4ed2735e3e65a5caf0eb4785e997539f86bcd547879ec0fe35e1f353b87f23d4243c62b5e3e65a34758991333f0993a88726a9972d5d5f0b048c7e660ff3b116d79f89dce53f5792905daccd61ee7)
(k 7 10 0x65b95465384bdcaa10c797b2d7617665cbc55cea5b5cb0b24ae757a642731711e3948b63c8c1ca692158f0b5992f14d429330b04f22d0ae757a949a9665d8bb23c87a953524e2667239d97555388713b3ec8b2ed0f2f10f0b106214a59c93587b9d5ebd))))
(br 148
(br 98
(k 6 8 0x5995ea510f429425288557b0c598a3578af226a15da7c284338ea95166ae1828d284720ce772841fe4a50964f6ab)
(k 7 12 0x22d0ea712f43abc538aaa3d4ac30a561aac2f487aacafa9887abdce2f4a1618a118e8d95e9915e954f8af15eab08f528cb538a52155ec39398c45cf31432f5d95e27679accaf528538f72f45d7a2bdce2cc4aaec2bceba98a12f4b399cd53e0ea9128a9aa4a992723da95567f10a2ed3229428cb332877214cb39edb451962cedb3560823d4e4faec23d1f43cb643aac406bea8ace4a8d))
(br 146
(br 76
(k 6 8 0x5588f4bce753b044f8a727caa27cc72ae3e47ce76bae41fc9f6591707f3f54e47cbe06bb12f39d4eaf)
(k 7 12 0xeb5995e9f18a2354e57b0c49ca76189f0c34ee4e7ea1d5e30c9f5989f13e61a9c43abc4a83fcc51f35d3aab3c853966c308f5da7c554f36195e23566a534d24a98f6738cb2bc570ee659ec62b9d5626a7f3f4448ab40b153e2bcfd0b30af9399d3b3513e5595e4ecf352b15873903ae6a3ae2e7f10efd0ce47d968d4f8739741edae9528e79a3e1ec7f12e711dd666ba3556b9))
(br 150
(br 92
(k 5 6 0x12abd1ca42d2aab11a23e6ba566a23e9519651b96169f)
(k 7 10 0x50d2713e52c2c6193ec50bd428a721646aad824d479c7d0b0c162a4e27cc385d54d3591767387f4f9860feab29d1a39c9f2869a8f393b0d123cc539355daf4e712a428fe226bb46a7c46a2693b0cd34913b48e862ac3f9469d156951d651af66a4bc1c54ac39382cd4ac70b298966a714663859a14bd75a7c21e4e1ca8727eae6389513e8951abe1605dc5e6e4aa7c3daac2bd0244a958b39))
(k 7 11 0x2acbd30c7f0af8da470b15e2bd7a42d560cba9a9ca52ceaf61c9c2aa62abe1642c25616ab25e85a7e3e2aca727c2558a2668aaf91bf42aaa70bdaaabe165240eaafaac2d562858610b5ca7ca487930485abeaeab10b5790b3ad3ebd8f8af43c0faaf5caed39918c30c3aca7e37351861329f8989f2f51f9782655f39918af46c4f9971faa89f17a4c9d5472ecd79a8ab15f3744d8b31)))))
(br 135
(br 96
(k 7 11 0x8192a524a45cc74b4a7211b5348ccf258faac4d5295992950b0c264438b394b0d0a25245e4a9928eab8191d4a5420859cc04429362166b295ea9c2d966132bb4393514b1d85894a4a22d4c408f3414749aa730b559292528529494a8485a2586af2b29c855c9c519395594f35156c5948af14ec308318c712521ad7241a34c5a789d9caae4ae7)
(br 126
(k 7 11 0x23eab30cce8d81d532ab30d5e9703daf54e578bd216af4f8bd6188197a50a9cd72bc2e63e2655e9755cfc2ae3e508a75e85ece455ae49ea4a9957c8c579234391b214a1798a161846922b9559194d57ab3)
(br 121
(k 5 9 0xc32ec216925c8b98f8c542c7f18abb9b91f92acc2ac9b5997626aa161a5cc7)
(br 141
(k 7 11 0x4d53d4facc465292952e4a54ec30995d829e7a9f5992961a844fc7c4f46528d3e314630c662a15861194ba469f14b0b4cabc42a162cca58c8b33ae6a10ab32955e2328f21652a6485a149196627a8575cd54ebd035e4a995c9232957a27ea72958627a51a7c92a648ca955ee7)
(k 7 13 0x11f39cbd09f2f5669d0ab3151942d4a0a54397b0b59abc75885abd4a39c52a46bd11335cf6919d6bb11952a46af4ccbc2eca3875a162eb34f8136759549d8baccaf5289b0a743846d5e52eb39caf61825ceb4a94a7740c52b9c9188152abd562bce717657917598af62a7c2055e5caad4620612e3da7435cf655cfdceb92ec91abd3325)))))
(br 126
(br 107
(k 6 9 0x142bb2bc4651312e4edd71f5c96647c9dc4d5e930b98f83d91f1332f75ae498a7eaf898b914d44a5eaf8da7c5c862bee324fc9f2be2626427d2e1ddd6b94663eab)
(br 99
(k 6 8 0x27c2255e12357c2cf34fa5419495858678f865c2c43c7d3eb909f8f91f40caa25f035d9231312f83ace53144c2d5e99)
(k 7 12 0x9191d2aa7585880c8c98c2d7a19d1d4044c8b9266465f132970eac12368991348d3b808bc979aa9d63a44d014c43ad549cb16168949903203131234ac740ea992f9351327560c2d56284c16185e9330b099254cb85834e1699132aba39d45c92a24695558d34cc7455d322651b09998c2d1251c559975346d2e42d660ce65cfc516735791a7e3eaf)))
(br 133
(br 99
(k 6 8 0xe513153abc4f880c9d5e8f852abc44a62b997a8c5c88ea9566f30ea7294658d314f89ba628905b9187598a655ecb)
(k 7 12 0x3ac4cb4c8d86f9c956272bd2cda6a32725e9322ccbd51895cb53160a9c909574851b4c8465ca8ea72a52cd461d49527c225a6aba659610ee51471d6084c642990994490152a8c5084c53a4ace55647532cb0266f739203573f9394750151b064eaf0b953844c844f64299578b92bc5e97220caf52ce5462aca728c242989eda69f0fe51ae5961fca30a53f8a551c7582e7))
(br 129
(k 7 14 0x8e8bb98a6469a6e266631b1562ad661a6a187f1555a46a2c9be6247a65772512f4d847aae4e24c9b2acbb69b041831d5588da4c65982ab938c129452982315129397abc57848a94998b8af151989d64c57257a64a5979212e4af65b1c6395e4754614e63946b908f8eabe4a172a7146af8d834eaa62ca495c944951e5395e51c7582e7)
(k 7 11 0x1271464c93952cbcc7236132af146b997b5c5d8f363c5c47846e7697a95466591346d8228ccb14af36384bdf689a8c57831a46852e434d46af4fc6c598935cbcdae1564f9dc638d78d8d346d3e850c728d7231d1b59a4c3495626cd349b0449d8226e361fca346c2ce36d34faf62f01))))))
(br 137
(br 91
(br 87
(br 66
(br 133
(k 6 8 0x4c5224c55b532027709356a0248824543073f4529234d41cfc465159b91597a5a20f4b17a4cd8e629f)
(k 7 13 0x1cc51dce53448d1df229a9197a0c80a4c5e8894ca522434773886d1d86224a6c353f97892d1c4c53e568a148d35f23b17a484c61530d3f4ea0f3592a52914af95692f13145507a5a7eabcec34d32f96b82290f2f809ac73a5e7c8a6cbc8fa6e97be53e0a2794a4f956a029b08398d3e51c9b488510f3594a44c4a2f9569074be02cb))
(br 82
(k 6 10 0x1294f9ac56a1c93956830e653450cdd0614283858610c2ad25f1d13253512d70df01359567f07f4a89da166941894a7cd740512a306f4194629a83858a6a4a449bd5691)
(br 74
(k 6 9 0x7ecfc4bdfb15252156f2f914193a5a94c1c7e8fd8a9297c91522b291232d83a84494fd448fd495f225a94a7cbb2460ec51fa4ee2a4952d4a60e47525297297cb5c929fa4750b9fa2a47448ca5f31f)
(br 98
(k 6 8 0x1313e5367907ebe4c14190ea10ea25ca3338754a53e13e6b1faab6ba243ca5221c6f8387921c4d9d52e4a51291)
(k 7 11 0xbb45447d0d8aa4410b32a1d321743e454c54ba7f24a1762a32a1d224c5070a32510e4c89b28835c7d53153cab49fa62979214c5012629794793c369a25e939ad8227f1d11228927317e8b5aa681a4f298387924289264911325692293083245ae1acab8faa64a04dcbdfa2249924616671325690b5ca4c35897aee8a5c8a6a52a148aa62a75)))))
(br 143
(br 105
(k 5 9 0x1294950d1969da161bc7f559592a4f73f24b311562261a85a94282a2a25525284ac549dcfdfad7)
(k 7 13 0x1cc7b0feab11b3fa943fa37150e6142559fe3a1cc7f79b04456961314692ad72e49155835c9f2464af914b4fc54f21e7319694735cf3147505f23cd4a9f8d8a5156f360a8c0ad81c94a3a3a9dbf4f6267170ea4a95b0312a7995ab915a79a947e89fac72581a4556206b1ab481c74f34d89f0f31d52a2b4955ccfc1e52219c7956896a52914752b03658ad27c4954a0ea27e527b1f26348d1c4fbce3697))
(br 151
(br 105
(k 6 10 0x4ed4265c7440d324aaec7c865ab41eec6859887c875254f69f508ad4761a91106569224f9123589f1618e9fd422b31d86a949d87b7387b21c3da7d4221b1b1ac55e1a7c9ed0ad7)
(br 93
(k 6 9 0x2068704f3ca6c40d0e1ed224c4a10f2c54dcdc9f97a254ee3150d8185930cfe8306d196f9468349b4f9455424942c73181a7f4545532284bd32d1b2627c98b0321a4554262cfd226f)
(k 7 12 0x14d48a146bc545293654c0c8186b14b0d808294d628aa586c05827f266406069d9362f46bb14809ae858d89b27cd7476be1ed2746d03276254a52f63681d84294bd8698a9b0f61fe2e4fa4e8189f40e36854188da94809226ba149b7389114b012770312a8a90d52c6cdea3)))
(br 159
(br 107
(k 6 9 0x2863673069295e69d812a52d05073b8d9fc4c92a156953b83fc1d42bb11b5090a27d173d84a9dd5615283132529767f14d429ee76d3)
(k 7 10 0xfea92ec214f323a7550a5c234809fd821acf34941e662ad2552eb9101132f33f8869fd522a45693e851b48e9fda620c8b9ecab13b3cd42429ad2ea50bda39e6284d385859434a1558a38a179a5d96056b2de651cf35dcc49893b42e5aa11195db160e34c528d34291a214c52c9ec69c2c50aaca695a3cd25988a12f61a62aee2e91))
(br 79
(k 7 12 0x1426b9cf1b096d2c4c52951d7b1b8391b6b8b929aa517a7b42caba8e1ad0dafc6dcea3050a2e73cccf62e4c3658cb0be35b9e36971f24b84a54245e5a9183aec50a165d894a853143486a16a57383fa8e53529ab9edaed3)
(br 167
(k 7 10 0x1534bab5470cb306ce2f61b0112d528629fd82f3142928bb154629425db04b398a50c6e52294a1314276a09fe025dd9e5b070a6a6cab32d334b94613c9169b9c9685eca5214b576143454b5a6157454b64f17)
(k 7 10 0x2349103ca5af3939314b62ea307920f2d81896a069b2ae4e2cf2d32d038da5c8090d48a2e3f52d4edaed30f28d8a5306027990346c8d8d70124ef3091819314b696bb8391b34c388c12cc74304b301738819a7454b5332669692239aee2e28cd30ee3e50750aedae7f)))))))
(br 87
(br 101
(k 7 11 0x93a7646416e472734e5e871211833d4c64e9fc2c4dc7cd5e1651c3ae8e91a1c92a6225ea69e9d5fa253532623ac850fe9550c641d6621473acc6a691bf48a93f96a630b83a7c27e7ca561651c4aa5da62ae9f28a9fc75477e8fd04aa5e8e85a45012a685b964e25292d1d0112d85b960eab14216c8aa461628ea1262ad7e850bf4914042253ae507521cf294ab64ec3)
(br 96
(br 115
(k 6 9 0xe6a521451850be55a4be024a497a93154961f2708594a5a15645c3e2aa912d52a2b0b094a4d5a4a61ec5)
(br 97
(k 6 9 0x5da025b2025dd150b15a3e942fd14d15a809cb57a58e5404fe2b5fb2708b938a17e86308b8aa4a7524aab1164490b2912f45a1d530f)
(br 85
(k 6 11 0x1fb4128e314a5a0c94628629533ed5d3729474948c5a084fd453abf63a3150b0ce3abf68f1f0879cb4b28c8a0b39f62a7ea4b0fa09f255cfd85c9c495ca4952948cbb51e827c81f5cb2d4c61707)
(k 7 10 0x3ad1651a94404e593a6441d4a395074c98c52a3a3f5f21f3079d90f48d3b125549fa62bacbb978979314b60e8b85a1cab9fa8593721c971fb1d3963e202fd1cac51257e8e562c8c96a630b838831fb1d10b0110b2db965e93))))
(br 126
(br 97
(k 6 8 0x1f443e2a25c5d90ceaa10faa9a1e42cab46e4e9d09750922c52464953183854ab259262f993ab48d89ebe55a2b445a374783843a2e1e85)
(br 94
(k 6 8 0x17675a1c9f1f24652d839ac0de992168e2a69f8acc448cf99385690b3110b1983b143ad3e9089dd262a2a69f51e631f)
(k 7 11 0x1251ae651f4144caad23e6ba542b4c61950b43a7c9287d8a951534378eb4f93b43d1443c94ca1bd1f35d2a991314ed3f8a87d35c518cf1f4aaac4dd2f48c8aa4683a653e41d56bb1120eaa93e55a29aeb1473b6b8459367521d0f097d3636d7123459768588ba9c1c44a8d3e0f9509535323f4728d56c5)))
(br 131
(br 98
(k 6 10 0x9321687112ab2163788955a7c3f94610e4faa43cbe64a4ee52ad0f94bce74987ca52879468b4f894ab49f24492a530f619673e451a1e8b25eeb439314b61685)
(k 7 10 0x31a7c872ac8aa64bb06b10f5ea2e46558ad61c9c4395613e8ad357a35c8a9f443c9f8aaf4559234faed3222c439ce6b12222e1ec342c649293e27d760fb154941ae8a4888aa2e1e8561aa49f8a12832727e72cbe2a27ce5186859684393ebd51e630b))
(br 86
(k 7 11 0x24e62a1c4b98a6ba4e9323e6ba7c296f993b0c26d724a47905babbe58ae707cb153e08b51df327619031530d2629b936495314364e28f254a58af973c6c4993e4c82dd5c91514459764dc3e4624e992a49389f4d9530f42e2a27c93a654a27c5718a8735dd61ce9b1372742cab9d651b15f32f)
(k 7 11 0x12f0893e58a34c7cb168e9f0f94f8a5122f95eb9c494c52430da393d4a61ec312724f1f055c9df2d75c869a7c5286bc9572e78d88dc9c75c650b12a9b1154d8a5a393e8089b87af44f90ebb97a644f92642c9f0ca43e2a999787f26e4a09f8a9314ed4ae70d342c85d1d2287886a960242cd34fcbd7a27c2255651d3f250d7498a5224f942cd74f8eb43cbd8aa3))))))
(br 107
(br 93
(k 5 10 0x21f070a187bf44e8775489fb154212d45a2aa9274a17e95ac307f1bd4299)
(br 97
(k 7 13 0xad0ad1faa110e85878b90ad3ccdf27093a7f4d21eab839e71913f7c972fd4587cab44fd2642bf4f33fa743f5073cc41dce15a42cccfd2fcbc8d9e683a7d1627efd27ef33f8ad08b56b9c3a91622a8b48d0e8587aa49d8f2027d3b255c84fc95521bd4a71232858385590a9f7e8afc9c5c84f54cfde697)
(br 98
(k 6 9 0x11f439e63cc8bc7d2f49a8c28e5228df211241a14e73f450c1d529f1160aaf91e52e1ce8b0de97838891422263ed313e43e8233aa5fa7981d67c9c479928f97ec7d46ab)
(k 7 13 0x9339c3f5d643d523cd3f43d1f45843cdf073cc8f912fd4baac24d1641cf34ba3604bc95314991796c1dd612a9712e24b474bdd67712f75a4dfa9f0a5798a292e296f93ac9dc549749844a551555bf63e23eab2328ea4ae78788724c2553246d4ae73f88db9c92aa473a9679c649692625cab8fbf53ea3))))
(br 115
(br 101
(k 7 13 0x83a2abd1153fab43fae49391d1f2ad0a7a2c04fec1127558809fc48c7c57d1a8ca7d7221c4fa3e8da349b09986c9d5a9706f2f522216021c446a447d26c21e927924a98ae42451a4dbe55a1f48c90b8a9f2bd23285ae53ea314e4ac7d5592b07f7ca450121a55e4698a2a435154c4751fc9b2448a9f5f29f5e84ba444c9f55ad3)
(br 96
(k 7 10 0x23e3fa948a901438832b54aa30a2a5cfa6291d2243e97222a7d44964fe8f83ec551d157314fb2918b2587aac34e5e4ac8da971d404fe2a61ea725e0a92391d52c04fe14a4b929455527d23b6710e8e8a98aa861ec3)
(k 7 10 0x46557072324da3642e0ea30912b54610d4c43ec55f29f8db4c989075592551ae4155f23c87f12e9f43e0e07f4d90d4b93ead69b142961e46c4a52e274a2a2aa945c3e0e1f32743c24f0d7c9fc94a1a2370d8aaa55ac3)))
(br 83
(br 135
(k 5 7 0x94b0d031324e982bd0f63060625e995ec343ccfd05b1ed52856183fa948ea1c7e91554b0d82a1)
(k 7 12 0x4c606990d326d3286c94f3103206ad28cf398ae45d9315154628cbb79af45152d475421274fcff0b9893f4c4979f34528abd86b044b9d62e4bd5188d1230b0c37e861b2d1a2f4eb85d1c46b967e32c7eaf465c0c39596a311abb97860956e525ef33f91b17aeb0657e8fe32d1abb4f8978e53fb0448aec4b88d5db0d4307))
(br 79
(br 131
(k 7 12 0x25ca32844587d2544b4fac551af44b9464c5d6253153e87f262eb2623ea8d7a4b47290b8a9f48589728e8e799cb315cb2c2a6362a51b0bd2adfa3cd533f17b0f4583890a8b2ac2347d5cb2d2ec31172a4fa1f52a62879a34395527e9f43ea544e92a23663493b91909591bf492875494e598a5e296fd91892a45e68d6583ea544abf4c55e84ca34a9115a687d4cc6432a2a4abf448b1542bb)
(k 6 8 0xc52f456894ab442cf675a8d7ad30a2af5329289779aec628a92944ba85863cc7e9e6a15d84daeca346c8cbcc4bd418abf57b0f))
(k 7 12 0x3952679ae4919e64fd26ad13f79aec22acb25b4f3e8f39898a0ad32cf20adafc0c3895a3dc5d0e5927ef33f9030ad9892d3eae456b14deab052c6cde11265d1c92bce7ec31422e47e9255c91d4950d6098b0308948e4a7e87928cfd62886d151515246c9492c9c92925a0a52c53f5831f55846529839e648d1d7e83ad1494c54a560a85870f)))))))
(br 81
(br 107
(br 135
(k 7 10 0x14a8714317099928872669613646c96b64949507f4ea36a55cb9c4d48e907a9c7caf24ae75c9170ee5088957d4c548af4483ec7cf34162aac4768610b3910325ad829682294998e92c35d4e96958429427b8d9414bca52bc3e9424a54157aad8acf)
(br 131
(br 151
(k 6 12 0x276a5a4c9f13ead13eaf2be0be57a4ccf27c92a1e962bdf6c50f6464a91174b438a5c7caf39d3217caf498af4fae410a35ccc35c9e7604f42c9df65742bcd75327e96b704892a4693d6ebb)
(br 165
(k 7 13 0x11f03bae4c78f95e930fef30f954ca3845d050ec58f8a3b155eab0691e41a48d9d9e72d46cfe504b354e3e14d16cd33b15635d4d5eb71725b91b264b93f84950a4aadd5ee71e673a36131a3a6462aae3e9f2ce0af8c8e52be4a6ba991b464a9c958a4651513b8aa327113b8dc04468b612234a34d6264f932c9566cf)
(br 172
(k 7 10 0xab08d9dadc1ae76cf0f333e4e3ccab33e6618e2ccff5f16e73abc62966cf9dc649493b39e7223246956cf99846cec23676650eb4f99e912767b96c5c7994318a4b57333558c531c9d156af9d85ccedd71f0fe2bd1f5b92945d3e11f5290d4d50a4aaddce08b629665b39d9f1b)
(br 186
(k 7 13 0xfe5799f292529a8a524ce79ca5b1715645cab75c7c0452055f53558ab798206a6ab67c9c738e78b8e767c6c21c5b90e6957cfe31d1e08a2e902ab57873a94578f22d92e5c8af63a4c73adc8715e93aae3e49d1b0792364e8db148dacd9f3b)
(k 6 10 0x5799e1569f33e660d640abc20e66cf9dc6431c7f2bc59b3e77150cf9d8cf5589d9fd764d44fcb5d71715e2bd567989dabd6e0b655b159f2713b4695e4f89f2e5cf1b)))))
(br 139
(br 125
(k 6 10 0x529765c81ed421ed0b4f1a73b5b9fc439768f0b71358dae65a9f1d64f92d5297624d724c4428bf2714d96c6d6f2f)
(k 7 11 0x4bc20c5bb4cfe24cab478b31ca3ca36b76788ca0c5bb4e5f3b2721d73992c7ce71a6214a5a481ecfeb90fe97adcb323659b3e760feb973c044c50a4cc8f47ccfa189516ea507f13ed35996e8512642b141e58b1f9c9434e442d145bcb45596e63c9c4fb4e4a16e4ea5b5f16c629275ba0ce734e5ef9))
(br 143
(k 7 10 0x1439dc9408e8727d732f15647696b718a314274ad9dc56921f33b09f54c6e4a13b27d6f154a84ba4c9f13e9d16e4fc6c5b8939d85765e9dd2d0f152ad72fd0cf272f9628e534d6e1a739598315d7390a5d7d66990a5a35665b98af9122528c5276b334869234a5a0aa64b0d)
(br 141
(k 7 12 0xb92644a65a314d3578b997a7c28485a690194896a7cafa38af16686a034f9d8892144ec997e8a58093b2661a772024ca7e5eb713e5c886a958a53c9f5bbcc5995e4bc971673b2be1a80b3c9d9322bc9f4bd4ae7)
(k 7 10 0x11597ae4ab21acf0cf938c59788cae41732f5299f278095708362cbe1af31e652a1a8a82153f19a390d2e45798aab07714a8aced5eb73ce4e294262850ee4fa956e21ca513e2bd4a83628f30934ecd4e51e6a55cc64529762153b5b8b757c365efb))))))
(br 117
(br 103
(br 98
(k 6 9 0x4968a9ca0c8dbf49c9392731741c34608ab2267221b4724b1741846d1c38a4b1f45d23032868b8912945295ea6294910f2af2f682252c14682ba9495a1e5e49494a4a4524a869c4a3a1cd30f)
(k 7 13 0x1fb1f22e2748d86a1e43c8ea623990e43cf93499c831f29d9290d20d0107d1a51b0f32893a0c41c34389070f06993c054ac124e1bc838b9172425163e7181846ce29f22e93a0e1a46c1a61a8dc9e0220c34a847d2569ea3e5052f2a6a0ce68614b39869c4a9a2e9b8792746c255224fc7dfabd))
(br 131
(br 79
(k 6 11 0x6515eab11a11a42d8d1b8baa62346f85acc4bceebb1faa9953235351731997b2c8d851eb71747c4a90a4ec3d1b38829667a3c7d1b7e94b1e434a0c8aaae16bd)
(k 7 13 0x2f47b15e2bd325ec2c056906bd7e8fe62abe5e0651a5fa3f98aaf9d857a44a5ab50115e8385a1c628a70b94bdfa8593b62abd22216af4be0242cc52a45792eb956a4c37a1e25b474ee3e5d8ad19d8a40d3b45d0b478fd112c5119488c587d4c8ac2d5eab))
(br 135
(k 7 9 0x2f49b464a4a4ac50a15389cc357b172724d5395e89ca1c214659ca64286a4a1e42bd57c2c5c98a40d1f9290b0899ca4a4852911325a3b155eab14a4e8b98f91b4290b5792f46c8ba5e8d9fc4f65e9cc2d7a9f)
(k 7 12 0x85885a7cee055b152a27cab5cc2e8e27cad1fa62c947eb2d0f1f2064983fa173126a9cc357a4b40bed342ce43e5a7251197c92d85ae496aec4e61a0839cc34fe859312b494a5a9aa1a98a571b12b7c87120e1b3969af53f17))))
(br 92
(br 135
(k 7 11 0x42c439258ba17030953953545616af28a4aa4ae70f340d1f639174648cc7459c95cea510b1fa85a1cf38f90b41d1b495ce42c8a92f4d49ac2cca9957a7c476062a67d58c5694ac127e3e20e8a9f55e4643054b1d1824acd4294e32573aac2751b9a84ecd56649d195290b4bc4d5fa97a7e2abd)
(br 143
(br 91
(k 6 9 0x4945d0fe9915548af440d0b43887609e646d3e21c9925c25c9a711a5caa51253f6d223696a7c9124ae5838488f71d7c89f276e52c27ec762a95)
(k 7 13 0x489e649d5aab13346d192968dbf48da32296bd2adfa6783a7c7297a2322b5fb3b15a72c2d0e2767f0fb438f92b50721e76fd122569cb0b4987da0f191478dbf48ec2d3e09f8a9f483a5556af0e53d8e585872a1c569cb0b5287e99515254a527685b95261f683c64a910efd2630b4fb1c968912b44d5969f52d1b8394b49c296632d46e16e7))
(br 131
(br 152
(k 6 10 0x216ad3cce510b7e848af4e55bd3c4397a9ca8e21d5a72abc51dfa52d1b5b91b52e169f12513ea59c8ab2bf3b10f17729fc2766a4654a3ce4a2dca5a7c5793e659be2a1fc52addcb2f)
(k 7 10 0x12d26697c552523292a362b48ca4a8db94fe2728095d72adc728fac7979351ca56c544a9cb194955f3b26a17a27cd2fb96845d3f2d8d9331569d8bb8b93f2d08e3ecbe2a1e61fe774b92d3c4893b4be025684ba4c872acfa25e85ce4ad3cdf727))
(br 139
(k 7 11 0x24d2d2f45e8529cb313ed6e59c81a1731739032b4bb206e5af9fc40496bed6e31e064544b5f680add7a73d3c8da724ae8a988e74b69e3cc80a633926a14ab742e631baca7c0e29322a1e662bd5390324d8e46c809ac3054a72cc45297a40dcafb5b84dcc4f9405cf2f)
(k 7 12 0x5ebf452c048d872cecbd35a630b0a7af636fb2362641954a878ec0c8c8a510efd2de0622b3185b1c8590b20285bcd4a2630b2024050b79cbd26405311e68094f859ac7c94f8a94a5e91d81bed6e1f2fb4ec22a7c91e3606523cbdf6931f23ee2a3e5155eadc81a2aab0fb15b313289ebe52a4c62b0b57c9c494578ff1d8184e6032714b1d2371926a1fc9f52cc616e7)))))
(br 87
(br 147
(br 133
(k 7 11 0x9130456b1420c91629074aadc8a9154e8cb4a8670fa8362aac45456a7307304f221e80d24d210a3ea0cad2629ea45f2bd20e9887722e6a555318a90f4050a43d1d4052a990ee4c41f673533e50d2f9394aa924bc28ce4558e432a1d064e50d52602a5)
(br 85
(k 6 11 0x10654d1d65c541539cc1d03229158ea742462abd083d04f9474f2489a6404831f28ac7437a456e950fa43d01244c2a5103419535045287d44d1e1ec5)
(br 103
(k 7 12 0x32c928c59c89dce61a2972f2b6a5997530a5358fd40cec4a86b52ce60e8313b32d1b7e8ada768332c35845314b61acdf533e60e06f8dadc534d2484dec581a442961a46dfa2945ba56071d1322657a0d2bd4291b237794852a40d1b52c041a481a98838c592d4ca1a0e9298a8b0994d98ac7a58206a69b316b70f)
(k 7 10 0x32c8098afb1223e4c118aa5418c110307808a53e55b3b0ada58f940d0d40636254912b5017d82258a9114a60c04839827cab67693132529191070d21b153e57a43d0160b9c4a8528797ca2a958e8892f4508f95ea148a8a11a60e950494490aa541883a8f3b2629b1121dd4a0ee41a9662fb0be1dc835292944c6d2206b83a549d85b8d93b7da9602b7))))
(br 157
(br 131
(k 7 13 0x528855ec64559311f59efd12d1f57b0b1591a52a25a891a54ab70ca21d0a20d4a21b1b4b44292a54d4b191538c933158589324acf40d1b7e83b912a50ee41a1437a556e0be9321c8192a929bd8a911ce3150e18af949ab4216892662a2dcc59288113231d032f10e264b6698cb944a467d04fd2dd0b8d87708716cd22153973d9c2948573ace3301)
(k 7 13 0x837ec844aa727ec751b02727752c651d122809cb0b1fa86a031b10d9c9ca8e9018d8e598c0d6e4847ec746592a568529ddcb0b63cbc8685ea6c6090d52ade062b495182831670185b9c3b8ad494cb438fd0a5455ca775b88724c48a628aadc7eb3d8f1f))
(br 142
(k 6 9 0x80a9495a18c133e36e719e2956e3f4b7818a57dcbc8a8a1c2d4a24a9f15b9ca4ae7598ab216a56088cd2c4d9574346d9f0f1562de961f267a2a85add2a1f29f1153e92aab33d971f)
(br 152
(k 7 11 0x51c5693eabc6c538a0a44a5a7c5bb9e361331b2922f54f4b85c1c16e62c9519a590d0ef197d872c9462c8606272b732c49a9e360913ba9221c42af506b714e2b596c785cbc818b78387d9569f7e855a7c5e90ead8583169655c1c5b9570392834d0b4ca7c7eb3c229153eaad971f)
(k 6 9 0x18acf90c0c0d6b7314cb3ee5f0718aa19479289b0d2559074953ec59494b3ec7dbf42f59e9b0fb43b165f0f252224852b6a69789f26ca08ad97a8e4a444b3c99a9d2cab928ab33d971f)))))
(br 82
(br 147
(br 91
(k 7 10 0x859ac81c7d0d21617c6f1ddf61cc8b97c86a3e379de3669a4446e1a7d885c5e9e206c52ce8ba06fb11d4e5a62f5830d979070ab60c0d9e8318246453e5a46c5d1d7d92d85bcc868fb9689697b4f33cb3a1b2f8d83b9947d952710ee3ed0d419a58301)
(k 7 11 0x27685b041031f31f38aacf360a5c9c90b15a41c35a647d0342d0f40582e72068681a64a9ca2e1e41c83a0cf325626d3a434418bf3945c3c9ca5a4585b1c637015e82726f81a0e8310d3e9364e50d41c3cf30a91789b4ad0e28a6938c0582cf10120e85bce5a69873a2c73a16d35692510367a16495cf0f19e499ce85c0421e063e5cead10ba490b80bcd82c7))
(br 142
(k 7 11 0x2b2694693b47c9cc0ce247c34c5d36cf10167a7234d3245d1f7cb9c4963e51c8da1f176788790342d0f38ce48b89b8191987c95ceb310b17cd39c91f0c37534e4a124f934d5a1a4f90614391f67a6c8bb4c26c5f4ca730b60b1c4354346e06034d3df72d0fe2733b67c0e2e3ec868d37dcec7da1a98c0e5e25f0307f4cc2dce45c872acf33044bb94d319e3e68679a7226539729a6954963eb7)
(br 157
(br 99
(k 6 9 0x67c1d0b11f8692f4e616d31172171f0717ca16e76090d42da6ad21a85bcc47c8ccbe1a1bc8d13234adc33d67198388ca1b2f2329cc7e16e5)
(br 103
(k 6 10 0xc11828fb9497bcc72c6c4aa4a4e8b345e36274b730506274c1798692545491a41b0446692b372c1c4a5314963645d0d4190d72c0c97a061cb198389cb062e08d8194b59c1d174be3701)
(k 7 12 0x8fb04608ad3cd0159a3c46e020ef0d4c5ca3952d4e48093172d5d1ba78f307f8db9427834b9525a585f12a599be374f8391b3cc8ca2a86826acc77a489cc65154ab963e42d0d1fc44a1b03042a66323061b3915d839f681898c5d0b435a68da449c88ba32fb4194f1f68fce52a20e1ae507dd5cd6436370197adc6990b40d0d47d6e24b1f59897c644350397adc85a0e92b050634cf9569174be02e7)))
(k 7 9 0x10745d1f22e85d247391b838bd3044fadccf8ba0c207258f88cb3c2ddf32511f85d260e24b0746c83c7d0b73d2c4651b838b727ccf1578da725f8b80d2f3968cf53e3717ad84b62e45cf3859a6935919e6390b45c48906bd5b9ce1a71742e924346296f0740e4b2f))))
(br 142
(br 77
(k 6 9 0xc132c40e5e878cb2563ec71f249566e711f6392546e2e24b0f7384c93b1521ee560b3c4ca3e1330312560a6267a3ee54690345c8b9cf4f1f28acbccf0f6678998ac7d2ab7)
(k 7 11 0x7cb1c46d158789dc648d8baec87a3e49487a65ce47ce74f887c64fd24a72a359eb31322ce4a45c819f72f24b1f7294f33c4fa5e4b53ba7bec7c8ab1ed9f1f4aadc5b8b3454699765b99443c92c7d66e54c90f4e9393e452d518185dd7c8bd85f214e73be53b251f220c8fb2cfb1510b3e84bd2567c0c8fc3d1ae5609291e487c5414b81b9c93c5e4a47d438abe55a87))
(br 77
(br 147
(k 7 10 0x3e460a641a4f98b931859e6454f973af480a1e6291506987b158211b7ca44408991a486a7281a9c3c45d1b3492b0123287a02f35eb3c40d0b2258a3ed2a31447df241a567211b17236fd42de619e958084bb141a48d4b885316632d0cf629e417ccf42881c7d2a33c8d62c6d22b7)
(k 6 11 0x79b3c31616216c5aa8c59cadc3956e33c489e672ade4a65c7c2157a2349c91f79a1458d229c8912357679b1428485348929a51ae55b834b959f172725b885555395e95ae7))
(k 7 12 0x21ce731445447ce24abe5cebd1264cb1c16cee33a3612a133394284297b17a7bec07740d331b42c344c6164e5477d90ba79178db14be1dc868fb41af44294ea10ba454973e5f6952624bb14de31446cef250be1a52e2370337a563eb702ad2b1f20ea110a4a89550c6d6e3f50f0718da141acde1bce25ba557a256672720d6bd7e9e40af395ea2c40cd246c6d8acf))))))))
(br 74
(br 107
(br 131
(k 7 12 0x87d05520f3594baac94a4a7e8cf24ec6123a0aac8db9cb6af07f25d3e22ca910e4ed232da5d562ac49526ad2655eb9106458f63cc8b1ed4a1d612317677412daa41bc5b9da46af498b92bd3ec711b5487ec9c4d6b31b0d76326a948e79d9299796d5eb715e23c22a5547a1e7711ea11fa7cabd5612f5494b1073f34cec94a842a4d2ac855d2d232d1418da4a9491597abd6ebb)
(br 135
(k 6 9 0xc72b425e7e9ed7657a64e7123579ce4c8e7568b915f41475faab097abdfa1543d88ec7d5625e9957bf572cf)
(k 7 11 0x5cab4b70b76997717149948bb31e3a1e69cd95499088d97669ade5a2bc5d88b9fda657adc4a4cf45d6f1b8abec5582be4eb7172cf0af34d6e1ed733b7d827e5eb91a6b78f83cd729f15e5052f1533b8a841abc9db4e7eb709f5c8398c6793ec972826f57b3e36fd04855f2f4c85c95efb7e8d35b8c779869adc49b1c5baee2e132af2ec33e5a1a73f9d8a5136cf57ade3701)))
(br 117
(br 99
(k 7 11 0x48c8ba5f032062bc4f8af80c2c5495f0397a648aa0203fc7532878188f2428acbc57d0c2bb398ec7e16ad32c4fd5227b0b4dc9b8751451f2f23b1f578af1a457a1d3e27c918d397abc93a46858a92be5e8f13efb10b1271d5791d2730b56832ae53f1f4c847d3eb9202a923e918678e86b0eb3723b2320e5eaf67bf452856a962e40457ce4ad27299858b92bc8321701498948bbafcbc468e31742d3f07)
(br 103
(k 7 10 0x4bd5e9915e5c887a027c94e4fa157b1b1475589799d5e11f3b84fc7d2e7b12e4e91b2cf2325e91a8f1f5799d7213790c6d15091578794fc7d7afd0975c89ac7d5e04f68f1b13a4bc7d3eb91194fa3a4749f8d848be51d2464ba7e3eaf7e88fabe06cb)
(br 87
(k 7 9 0x4644fcd4fb08797c0c4c90e475262451d5589ec8c5ecbd474fbf4429194851d4c8911729f17a677e8b956c2c5e91e21c9f568ab2369f42c1950e4557222a90d0cfb5ecbd330f0879d8aba99291257ed1d3e454a526a7e98abd18a9326a21c998c88cbedfa9f97935272ac9732d173154661707)
(k 7 11 0x9191f56aac8f87b6291e65813b3bcd51eab5dc1c23ecb5c89ca524ec1ccb23e2b4aac6df6d35e92517afb1330f125a387b3ec7d9dcbd2862e3eca59dcbd2becb1fa8ca865f075da7c0a1a3c1c83c5d762857aa7))))
(br 142
(br 91
(br 87
(k 6 13 0x11f19f0105d2262a484a52264e9ca364865efb14a7c99e1f28f25efb09733d964d93d558ab43c7d22294cf6387db3e4303087529218ac2c9b99e81a1626f1526ecf7d9593e4ac922cf4563efd)
(br 72
(k 6 10 0x4fe1680cb4e71f24fe16cb0cb6793d7cc0c7c9faa10d37e84e5a73f858d30cb949573f2b2f9156cf81c7c2727722e97a9e5b96919174fd5093945c15b557ccbccf8189ca5cc734e3efb)
(k 7 11 0x1f71722ef9099859f63edf2a511f8ba363cd1b8092729e679431b23f397d8fb24a566731f8191f23e81a1c46d9e8fa6dfa971f21fa8acbd36bb11f4c99e2166b1fa67a2b1f0f68a99efb5c88fc541e5f6cf4d8969ce8fc2c9cbec69c0d4ac7)))
(br 99
(k 7 10 0x65a7c40e5e798cf0cf2663e9f7e90b47c85a7d96b910321e81cbd322249f1f68a8aec7cfb91a648f94319df6cf7e8455330b65abc32caf4f873a3e34d0b154fd57c8ca1a3e2bdf7154c8d31a7390732aa6445ae54aad)
(k 7 10 0x8595642cac956fd8f843a423fc0c819395663efd67abc3f49fbcd2e6584f91b49bf481b2c3d8879fb1f7985663efd65a5d9e21ead03fb3e0685b2c24665c7d56195321948d9f66723ecb67bf55eb914226e062853e0fd559154cabe1ebb)))
(br 147
(br 87
(br 126
(k 7 12 0x8b32d9f47155809233b48ca4a5a9a9359ca4223287b3c43e6b07acd4c48d2618aacc1ccb5591b454acc1d6e236b70fa34b2d9f4113d4c9073ed0e405150fa3598a7dc1c89499150d67dc1d6e46d2343c35a0d9f2f16e55a768188b15b3b2ae0e16e67d6636f9135a7907aaa924051f526425c4b717234a1c9aa6448aac55be6b22ac99033aad8a2b4915bbe67b0b)
(br 131
(k 7 13 0x87c54659572914b15a65ced0e2a47f314c74993b32d561fd9e40d531012ada44b6b2a5a449db1d6f412ae6385b2450e1019aa66464a49912950522cb67872906c72b294a82915b9a42dcb63f95a2dd22f90c72462a969011ca48cb6b30b0ad43a161bc65adc6590acf48856af4808559c95ab72d84506b5b96c3a9154cc2d8e1f68733e1f2f)
(k 7 13 0x4059ebd0f95e8930a587aae4a8f206879033ec2aa9eb1d2180c2c5293d9189b679654962b0f9787540636991262870f918b2c0494a4aa54565e7c892c3d15738a54f52145616ad1224ed2f3e47295a8dc55f608997a7f1b808ab4e5252b2aa92d4953d48c6c4952e23eab67c86063953d1130122a80c6c9094a16c7f245f33985adc242975b897485561571f0919cc859e45616cb)))
(br 92
(k 7 11 0x23e48dfa0f31f56a5c73b2c46d2e115563f49b25de64c8235fa9765b3c8f883033aae3f03096a6b07455f60bb010bb0b359fd523f473c04fb1397d8ab8393b3cd537e8ab81c7d2eb7072a6c8fa2d3221c92b9d5a0e5499154dc7c40d06fb2028a915859ad6ec7)
(br 82
(k 7 10 0x679a68f2f4404e54991e494d34c9294e449c9480845cbe0e85cb5e642c94c0ce756b1c47c7d8d67f5491f3cc1f32da7c6d251f2283073e63e3e607394b93915772aa41c65a8ca4a206fb47e7291698448fb42e726b26d8eb7)
(k 7 12 0x196e717aa717acf0cf25e99549152468ab9d5ac722a6787c9e4739f247d1a551f63963e694badc31d525e95618a50a0c2b307156cf72c0c7f1064db1c3ed1223df2d307ca82638d9417d9960cb389593cc7d564e4cb20e819974139cea3ec8fa6c4785316e3ecb34a5d6e91))))
(br 157
(br 87
(br 131
(k 7 12 0x18d1b10f192168cd2c5d95a4c9194a515141a5c9446617395b8bb1ca5da64adab96c5d972455295e915494a5a078d25292d5e82264ad529fc54885629158588532e322172d45525273191030b71b4fcd273ca56e910e549899678830d25b5b85b92648c6456c5616c70d22ab2d7ca822169aa831b0bb245f319ac85b40c498d63792541d8e5efd)
(k 7 9 0x9bc55fa14ab797bec3f4b767c0c52a2a3f49110a5bc059e24b0373c6c4654a8a85ba949b8e597c558e14a8ac6dcf0b1397d8a5122f9858cf42cf913f348fa570b93e62aad19e7c91546d3f2ba45fb1f))
(k 7 12 0xd312e5eb3c3ec729e680c6c96a4b035488f97b4cc466b25b9fa370723692c0d2e4944e6330b11997a72fb69adc42de624485bcc1ae0e4e5f626529465398fb956e20f291331556b1c47d5632dce26d031fc404f37e996976783ec72c7d527f1f627efd8fa5d6e3cc47e328aadd030b772a7e968992b62b0b12647c41bed6f071f633d0b799764951556bf58eb9))
(k 7 11 0xab2365d956af32c43d8e9b097c555e4552d839e633c4cabdfa19f1b20f15659f42bc5796e4bb3e36858e724b038b83f49991abc92b9e1e6b15e2be6a8a8fd22eb796bec0fe9d4f99e1527f5b8cf1facb115999418dadd2e1ec6587b32dfa9f0f67e9f6b721e7e84c96e2a9b638cf2f44d97aad2167e84fbf59e26d0b55b2c43e6a929358aa64838378872dcbe2a85add5f1f))))))
(br 67
(br 151
(br 87
(br 129
(k 7 12 0x99216b70915bb2c87aa25486524492a1b455b8fb43e4e177257ec1c34d0b3f4ea428b71fa69cecbb1a6cb92be43599685a1e08b2eceb257eb04418992a4fd358fd458fd0ca41addf614345484911228365b3c4c99624aada8880a16164dc8ec0483495fa10b2149552eb065498651d6c14588595301494d6216c11121bc6548add06a5)
(br 133
(k 6 12 0x3f50f132eb2624048375a7c2f5fa2421fb2798d250129cb9568eb404b94c8e51cb49404b90caa760a2c5494a568264ef594ec3bcc66e08f6094b270ee47bae02304992b5720ad4c96d96c7)
(br 125
(k 5 8 0x2dc939d70743c22e1f3715a1dd6e830998c8cf87ae4449192dd4a2ae992dd9e2b5d701)
(br 135
(k 7 11 0x91d151d0c756935435821827741cd6172990a72e62a52a0ead26e80a4a49529a490129e1ac145d2c4c9458a819533458389960aec0ba6322e8624a999a8a1cdc6095a42c04a1c95522663246448c958aeb)
(k 7 11 0x1170111947483495fa264a529659ea31d80bac52d6365a767588b0ad45a9292badfa18267b2e1b1f1459188b2445b98b453f6c61bc8321a4e501394ada496c5149191b2e4e0fe62a4e8b119ae91949e1a9119622b351f327315163153f45a588ca922666b3720245535197194fd2dd707)))))
(br 99
(br 82
(k 7 10 0x47d191ce39cf6499a70d15a2b6064653185a1f4922e1133b0c19ccc616878b7304ad81cdc6b93b8b8e787849ed299296304d39dbe42d9a6a98691d1827524460ab6072508b378c1328479552d2dc4c952c12b4b70105b7287b1ac9b20687a165b6090f42d16b9)
(br 86
(k 7 10 0x10b136a48fd929725b246435820f2d73d91742df2405d6850b9988851618e8bb26ec7257c865495d660c0c43d033d98249517435f226ca949e2ae70c180822df260c75278688ebe41e4feeb3060622b3149e16cb)
(k 7 10 0x86a073b2ec72a06cb42c8e90142880a158220d8a2ed0f196755ca6c65885b2d729f02159e60c053643c8a98216cfb0b1830d61923455ae3f481c94929d515081c95153ab057223260bf49b9062464b030c12d8853cc05d6a9)))
(br 93
(k 6 9 0x2e4bd17a9f0acb05868e9d70f03ecb43fb2d3e40c5e94b65a7dd629c9697a9f61c1c25aa983932d71f22a413d524cb5e0e2a52d13256cecbd8b856933250f95692524a32be4c14cc7606b7)
(br 105
(k 6 10 0x2571749d1d53b04bd14252a1a858529433b09cc353152c2c35d421fc8552bee2e3eccb11294a7245e6292a1aa50cb5093252c7606b7)
(br 117
(k 5 9 0x10343d013f57a404a4c3d82cf13e56b2c4f8a4c1d5a33d52c3)
(br 129
(k 6 11 0x52b043f53a54ae43944d89e42c992b4b69d1fa56a2d7249c7ec7582a719ecb131b28ad2e89986893c1ccf24f31658fb2e42da955249c9c9cb3147582b7)
(k 7 11 0x1962de167dd9c42cfb5bc5c4d89f6586b32c54bed6e61ccc1fa839f6b96782a5cf0761883b0cb96b8cb1866097a5c996cf06095b2383a16a793a2c285825e860a6d726b84eb9c4caf41428b93a3ac1538ac94929d4213693972ad738b920f595ea742d85b48d07a4833eb29d19e6719e33e928b5088aab5cea914e29d7a07d54a2c22d532b73949216a750b05870f)))))))
(br 144
(br 101
(k 6 9 0x3f869c2d6e2144c5130b57c9c31e16e709d7596e5e8a3bf55e81b3c8584890b72adc4baac85a2a3cd3b4bab64e2b5d619f0d19f0342d5f1f)
(br 121
(k 6 8 0x1771735c548c3568854fb1c4b9671f12743552598975b8b72a58ecf23a33cb30ea14f5942a85870f)
(br 91
(k 6 11 0x6395f3b0af92c348ec5c454af12e4758e57b3e6e112474ad8aabe4e8f8851ec8d29f1d8bbec93a3a8f95e2bd1d67c0c8f82bdfa9ccc486a62a4c564f0b)
(br 126
(k 6 9 0x10161bec8a9130b0d2a38b31d644b16171f0b310aaf4c8a3bacc3106af548c322a9956b1c18f3b8fb5c9b8a92f64e17a5985357cddf631cbd2ccaf8f8b32be06cf)
(k 7 9 0x2bc75c3c43d175da7433e0651e1ea915e15e698d38bc0c3ae2e3ae8f0f59823607175da6431c75b0e4e2bcc718e57b961621f3721e859e58a43c24eeb87d1c8fa073b04ca3607179285ec3c48e1ed721e24b034cb1c3ee7691875c3d864551f85abe86ad)))))
(br 165
(br 131
(br 87
(k 7 13 0x49c4994ac10c52a646ad15a5290d49522b70932958248d5a24e92a456e331314b52567854c9519a3862c95270ee59c644c8c549d1948d94608b748d0676314a932c45a14319522a9ca99919a443e6a2a4c54668e1233115262d16469f24e12319a39271065d88548c66762631949c56b1646f90a9316464d456b164ae724e404e52b4b610d93a2aad404fe4b442aaaf957453c35221671514a62c65d70b)
(k 7 11 0x59cec67a2c5ba3f0343c5494e1ca911fd6f2716e678e71673b49cfe1ceab878a3c7c9dc960643c469f2cf1969f4589693165a7d76b916627c5c966cf4588b246b38792d5db5c1fcbb9d87ea4e91274a924a93b048d558b38582a63f4742d3eeb))
(br 135
(br 121
(k 4 6 0x2a4a5053b0494acd868514e8e8cf30586a1)
(br 96
(k 7 11 0xcf05dafb0ce717267986274a573d050b055216daa790d4564e39cc3a2c8c5794e15661ae4a773c7422d864955e1ac9b638c32beae3f15617b414748ec2ce753873a958e093a64d3231571d20250cc592b9d5e2ce5b31c2db9caf6194c61850b0d9e2e4224b94e95250b0dce475292655e67)
(k 7 12 0xeb1665d98e2a55f2326a8e8af2cccecf18e57b9c6b95e8e94a4764623aaf75894b9c57a944a4af618af73acceb06b98b4961a3e738b33155f23928c3166e718673c748ea2b0b17a2a5ce30cb94e8eb5151d49cb957c8e86ad23a8589aa14bd6188ec2d660bd619729d91854b1c4e8c35499d9efd)))
(br 143
(br 101
(k 5 10 0xeb4753b16e63bf408d7c98293ab58e758f93ad5f0d072a83315b99f03)
(br 91
(k 7 10 0x3f50d42c8aa16609fc28e85a82c1988c18ec0c28f034351a26303436822b5f21cab92733185832a64ad2952503aa94b64692d394cab98eb1c43503a0881ae63a1235f51df23e51d4c498d2472ae616af)
(k 7 12 0x14359c35030eb628af02dbaeea429cac78581f2c5579694e4f963c350392831e1b2318ee742e86ad15e4758e1f2c52a42951d92b1e1a152cf81833abc2bcb929672569ca2e63ac785b044745999d9e0d746a644c93eb921619c794faa44549a17ceb4fab58efd)))
(k 7 12 0x57ade2afb40c8c8ad2963a2153e23aa523aad23ac157c2c405e618f1911d5bc55f6196b781b3c4548abf4b77d9194348c842d3e1ac779b5c928ad304cb808ad32e1a16657c945694360c760618f1d050d4ac78eb0616e7042d8279a9460885c054f7e9e6a91865261673996ad63915434799fb0b5b80912b62a86d356efb2ae0ad9ba1b4d5bc2d5e15279bf433996182a5186a979c059f27))))
(br 158
(br 135
(br 121
(k 4 6 0xb90975989733d731f1292b4a761a148e986a1)
(k 7 11 0x3165285a3ab3206a3a16eb18b2310b475d6202af91d0c75857c8d5212b73acccf1725d95f234c8e71ae2a5868eacceb15fa4c8d5b250c342d6650c9b3ed9e29eaf91bf450e46858bb28273aac478c57ec2d5e2ac85b957228e1554591aac4d8a0d0c7b53b3dd63ad0b26b2b2867ec8c235ce1a434aa54714e4d9532342c9473a720a72866a54caeaf29618206ad2a8eb391391d54e5cd0e3ac1))
(br 143
(k 7 12 0xb7122af428a127675cdc35c9f5497d8afd16e939d631c2dd9f2715aeb142264fa2dd5aaf65c345b8122f97ec9d575793112756be44d9325495ac10c193a34548609d4e55c9575696d8e18256b1dd70b05b8587cb2d47085395827e9970b578172ab32e8e1cb0b60848a15f32704b95f4739597311254b95e25dca60c756e3ac65abcb919612ecb5bc759f03)
(k 7 10 0x1cf331d692865b3de72715e57cf95b846b04cb2dd9e05563ab431ceac173c0c759fa48ccf3ac2a59e57bf64e16e246fd57c9df71911d819ae40dce31c5699e578eb53b048e9017dadc31d1e578a72bd9ecb93c349d8c12b5d68e88e972c72bdce32c17a50b069eb70fd305521835732c42a028f56b1c10ab710a62bf5f255c3e8cb478dec718afd60abe4f0b)))
(br 135
(k 7 11 0x3ed2b42c57a9485acc2cd0b8f95eeb11d598a3c3457c75d7430c323b0b5991915f1d0bd2bc3dae63f3567bf45c8c7528a112f1f0fb94a15660a58fae49488550b0d9ef326a5c8c3938274afa1cd6323acbd2ec5690ac313e7388561abe5307085ae63e24f174ac85a2e08d5cb9e5735808799a475a34e71490a9286673583a6e0a72a4a19ad5e56c394852ae46790b578c33ad0b50cde3ac1)
(br 143
(br 101
(k 6 8 0x9ac1c6789783c9c1d56f03262304f95c860c2d5ac713b2770756bac838679f275cee1a33c3aade0615af930616af)
(k 7 11 0x58c7322c971073f9fac11f26090b7eb1c4367218aab25ab3838c57e8cf2ad82eb15a40d0b608a942de627cad152c135c56abc6b8bd4f95aeb8382f5d657a7cd72b5fb490b73cceb7d84e582c713957bae1613985ade063150315a5b8672dd5f0b7ecdc608b712ef37d8b72bc5692d60b1e1618f1d060a963ab7818a54b54509799cd60e18e579f49d276818af85a8a2bc9d9a995fab9))
(br 139
(br 79
(k 5 6 0x7973b1ceb12d5d8852ecbd75c1c5d852a158ef3)
(br 71
(k 6 7 0x85adc608a92456f031038e8f925b076baec41d82eb16e3055216c850b6f3202c15290121a80b9d5ac7)
(k 7 11 0x40cd31a6911824ed6e79b1c608c740e8640c81d0d6e3ae0e4e5272062de4e9116e79b1e9e6f2ae73a864b4f923b0160881c7499be56e40c59976eb8390b276f918ee721a2629bc2e72b71f22e51d1cf3980b0493a66f31d63acbb172ab99c1ede2f483cb47990b6098e23a7cbed0b5bc9c96c0e9e7f)))
(br 131
(k 7 11 0x26ea18853f421522809cb579d9430fd2655e23c4cabeaf3b5d8478c357cedd63ac7f1d69f1ca2e4c345b3e671908f2bd8630ccb679e62dcc31868f20661b3c48a823f486a45867cabe7629c53a3c61bac5c931609675b9fc8b1227e931524244639cd3ef65253745abe1727)
(k 7 11 0x4ac7e8cb79c9c5596e2dcfd2560ea729659727679cf031fa0a567c9c3159efd798fd0fd99b3c1756e3f55f277dc6435ce7958af1cec727627697294f97dadc678cf75b2e4f0d1e64b63a256c718ecb305ce32c698c134e9e262c13fadc2a473996ad16e79a94fe182a51015250aad2a51ec716e2b4fd7c89ba62c718afd60abe4f0b)))))))))
(br 144
(br 60
(br 87
(br 76
(k 7 11 0xfd25e5bbec1d56f032cab694e65c2c32ca74284064e87cd5452fc8c27e3e7d8ad2dccb858a2cbd2587c548788fab56e27d969715351565918639ae939790f46c87a0265c8c65a4a35e032f4f88fa864065ec785bac21442a6cbe26c8abed0f9b83ba160226d1b53996cf)
(k 7 12 0x56a7c42d1e3ad5a7eb0c40d1b3ed0b5051246d034badc35d8a23c4e92e63bf4cb24ead6189109162a247da069715b155bcec2830f40d8a23e6bb15fa041c0d12c55b84552593a7596ab10a7e85ba3d5a49d0b13e45522b70ad2464e8fbf4be0eefd13ead75af428e6bb16b22f450522c52da34820e5f0346eb2857e88dbf42f906fb07dcbd07034056e27596cf))
(br 97
(k 6 10 0x67bcc4edae2a59f1b25e4bd1b1fb156b98e3f435d531b67bec639ae2b6467599f011523ccad63c2c29eb2284ab2f51e2acbd568971525e88550b3de70f)
(br 107
(k 5 8 0x9324a7e9e69f13ead1fa678fd55b1450956bb1f61eccf8d91b5488a9d4ad6988abed76b7)
(k 7 12 0xbb115126e54c95ab715a539561a6b29172fcc462a2515126558f365a5c81b3d6f270ab33d8a19ea92168ba464fab58e45cc722e9f5d8cf46c3ce4e15a6340e3e405038b99e9722a4c5158baec8b90342d1710b146768bab445cea99988c567b1d6e9b0c505562c95560fb69977174f8207258baecbd538a914ebd678a72022664a33c8fa7dfaa921659545819964fab58eeb))))
(br 53
(br 87
(k 7 13 0x2f430cab92a3c4f99e127549f5565e892a44a913e67a24ea30c3aaac48af51e49d2f30cbd15234b3d0afd1220bd14617270c518a5f939af2f4982a4a327618590eaa94fab45494233c972850a0eaa92364c616c544adc5590a2dc9f5682264eab4eb2c46d0b73842ade4e46e1e43d2710acf39c919d61959f2f8084363e81a1f5323e87a7ce721a5dcbe4a16f1f49d0140c1ca8948d1593c2d9699)
(k 7 13 0xbb1ce67accc718e2a59e55c9c8b8b71a69216f1f4bd17928e72ecc718e4bade3a1527e95aab2f45eb3cc715a2852eb793a6c2ec5dc5d3e63824c7b62aa59eeb1761e6a9679ce10a27cfafd27e67bcc85ab58e31c79a84e787b0c1fa24c9f79acc55aed3a2370143cd32368fbf4b72ed321564cc944fc6c9793e6195609f8db159efd19e638cf61bcc42add5216e852767d91f23f2586a4d5ad7))
(br 39
(br 84
(k 7 9 0xc70ce42e7eb715a3ed3e5599e10b449d4855babc6395615ec74f862bf59eeb12e3cd563f4f30cf8d9f633dfac54f8508ab449d48d9f6855bb5c51dce3edae29ce7878c713b8db5c51c42b5e36cf7e857b1c7db5c949430f5686bc350142c97bed6e4bc435af3f43c514753b90f42b3de6c3)
(br 86
(k 6 9 0x2445b885619445596e24c9f2dd5e6b857bed0f61ca412eaf13e49bacea0a786a1e7545eb21fa87b0c42adca245c57c0c93c3e5259)
(br 94
(k 5 7 0x2dd76a10cf39d869d1d67399e5ba4411962bf43badd2212423ca7a38eb136cf809a50aaf)
(k 7 10 0x1d661acc35d12ab09f678494eaab47837906cf23d22236cf42abc10b3a93eaf35d1219e40e2e9b0ea67abd22b7094b0d0a18655abc5586961b5dfa2bcd71ae5784babe0635d3b7ecdc5da9d6e16e8565a8421ecf4d91b43cab1fa79a7dae5d88f09f67bf44fb2d5e174510af33dfa33d96798e44992757886b3d964d5ce0cb9894473a1e3f59f598c965869d))))
(br 87
(br 76
(k 7 12 0x75454852068590b918b77d90b878939af2f46cb7379560aa569cf0b1f647498c2dfa56c9d1b2370fb697c8f8accd6361fa5b56f157d826e5ecf87897d9607370a3a7e3647d2f868569772f8192f87c9491a3e93a0618e93c5447d3d93b9616cb)
(k 7 13 0x1669f1cec32f4818a3bad5987b3c6197a30c54922ab92a3c2a58e3ed1f4bdae1d6754f828c9d8608962c9d562457a2249d2a441a459efd0c327cb227e5224c3ea7d52ad12228456aa62a24441a859e21441956434a3c0c0aa3941c2e62c544adc5b89d55823efd4fa759ecb))
(br 107
(k 7 11 0x24c9f0d349b1c4993e16ca1678cf19f1b7e8cf79b0c2a58aab1864f90f13f1b4c89a9531b31de613e2159f1b07b9dc7dfab314255932bb115508c524e69c3526ad2021fdf614b2d9f67f0cf398ff1b548a12a47dab5a6244991157da8576b7)
(br 97
(k 6 9 0x79a8475af449d52284fb5dadc28522464fb24f0d17b0f4e8a3bf44294222ceef354b3c2a636809252a61ee70fa4696e1668d7995ac7)
(k 7 10 0x1cacf15ac70cb72adc678ad638670e6558cb63cfc40e4ad322a6785f56b956f270d32b58e5b8e516e549559e2745b9d47dc54599766596ee58e8bb18ae733c3ec8dcbd76b798a6c2a68e5d97a49469af4bb8b92b43c4faf59e0934cacc4f8aa69aa4858994fab58eeb)))))))
(br 151
(br 60
(br 87
(br 103
(k 7 11 0xcb13699116bd314488819f6835b89360849c0450a0ca74289f24596451264c8990b72662a915e89132c3e66ac115248bf48099653a64ea5b1f62648580a0e2771f3ec8abac628c5ae89f9ac6dfa142830ea62a2c9b214285169987cdc232837589aa0df60fafd42932435969d)
(br 94
(k 7 11 0x41972fd43ca2a1e2e5fb231fa87c548ca1a85848c2d0f2628cbf646315452330f0b65249f358c327d16fd838ad3f445976998a97c45485ab87718b277e90d4568af90c339cb7478bb4c93949b0412256c2d162e5264fa1e4560eeb)
(br 76
(k 7 12 0x12510fa8c549aa2a7d20245418e2a7cadce75689b17d254045bb2c30526a73a96c45536539822f9511d75924a27e6ab2cc418c5f4d94e3bd150a247452632510798c555a136e71769f24cfb370eb65a747585f3a843603654287543cacc05313ae6a21f514c62b0b)
(k 7 11 0xc51067c98ac110b2e55a404eb65a7c8a8eb1d73987927839014c51585b0c86a3649d318592549e0e49501609418aadc2167cb1d5a216c7658c5214808eac149863bac42b046389f23cbe4485f609d46295a455252153a51618c110af910a56944449828a9d56f5f080a14752aec5609013ed0b1637e9157598e4652307618a91faa11129115250a148aa0e28ab46091248b156f3b))))
(br 97
(k 7 12 0x116cf31c63bac2749f5c94e5b9af1b1ae5b8eb35cb78cbecac8cf3ae3239637010ad9d84fae44ac9f42aa4ad63c2c33d5211e4fccc918bd4fd157613521515af97a9f758a711a428d7498854faa4ad63c1ca48c727d52515595389ba7ccf0757e98242a9d4241cc10a92d91d4e9d41c49b5494ecf7388f1d69f2b2285825da9d7b0f)
(br 107
(k 6 11 0x9190175a0e9320e9f5495ac714e3ac839fac74987ebac7ea0ec74fae446542bb05b0b63dab426636fd3e422ea1266627cbeda622e8d244991f283a8576b7)
(br 117
(k 6 9 0xd35e877133171426597b075da7c405524643f99626e3e47ab5321194050aa910765ae465ab53ec713e09d31dfa9f1829b5c887c651517263c0552cf)
(br 92
(k 7 10 0x4987b5ea9c0eaa926d26c721e6583eb2d7632c43d0b3a9ed0763a7c24efd4e88da4e932068798e7b22d4e1fd0f3f4c74f915196754db3c3f552304809caa93f89113b92aa49b81875122ad20e9f098c0e2e6790b3aa6d8eb7)
(k 7 10 0x4faec34c5b46cfb206bb4c87b3e51556adc196c75694e1331915b5910345d0b989f2d321665b1d6f2718a33d8221e9f5d89933cbb10b48d3210b0167aa47c87b3e5324fab58e2628ec0c40df28a9173ec928c548a8b0398aec7c982679251d4ad8e91709992997031399b9970b98b1d6e9b))))))
(br 53
(br 87
(br 133
(k 7 13 0x2f58233c9c7e9d624ca5609195ec1cb70fd93aae6393e3f4850eac12b58625ac15290749d7a46460c9d6f4909fade762f499224a4c1c4997a4cb04a4a964e31dd7010ee5b93e55c93a4532cb15a1d4ad4997a2ae7729e394759ea63274c8394fe992256eb9)
(br 78
(k 6 10 0x759fa9310765a7c73919041d353b2cbf442aa60ec30fd404b220df25caf4498d72327e9953e2e5ce99)
(br 45
(k 7 12 0xa960996c31ca9309339c76394ee990fd4096e1727d1f2814989339cb74cab45092232cc167831dfac149873a2c2e45153bab93bb3c059e774c856972935b9d448a92465155c8489d4246554ccd602bd1825b8639d70743e92434b1c1c4c95275c3e4a152c10ee992de02a5)
(br 34
(k 6 9 0x202b716e5e90f1d72540442a0d4a8f15a4485498ead17ab741a7c2b4c22a4813388a97a8318e75b4d0a93094a6a93a2b072dd0624f071f283add96a1)
(k 7 10 0x4c96f2552a243e5292655a52a044999e4c84fa6572659f44050d91842bf442adc80c35f649e0616efd0916796ecb22a1319a995fab90fd3a90a2dd4b018d91549c2f4a53fd14fd15a5494b52b1c5284f932cb8a88c95262a964aeb1fa4660259569464c59291965a460f4d)))))
(br 91
(k 7 11 0x126b92027291d39499885abc05822368aa169911aa95c885aa5867f1172370d3ed0ba7885906859387da94992a5aed31525081a51ea9265ae1f28d4daec42d52216a927d7222e85a3480a153645c92c3472c1d0126252501938e59dc2d4ac7)
(br 99
(k 7 11 0x43d828d08d3cc85b2d729f172182e7618afbad3ead083a349b6181a602eb202c3085208d269b5c910eab9498b920d3ea92528aa321a6938684b4e227e33070e30f1e64eceb8ca630ba489f46487a2445982f92c635c47c3cf32d9a6a992845c1c96bcc47aa4ad0d254b060213645ab443d362173945b0572a5)
(k 7 12 0xad28516214ad758a15db0c116274a975c1d861365c9d71711a5e942119a5b2c65a348ca85d7075da7c5e99641c11695a3d830f61b9c4590a2857a07732bf49b5c861936a110749d1622d273ad2643d36a5608eb314939d62861e83b0c40d0fb18932dae552cf15210a8b2b48388b87aa5861868b27d722a4ad26576d7))))
(br 87
(br 117
(k 7 13 0x5855d594639730b0f9264b9318debd0c117a62a2d0322a81ab66e2e49120c4cc758e3f5195542e63262ce4ad8385cbf51518b076ba4c8f9f6494b97e8ad8789d2645c9154c97b352a492bf4a693b198394920cc72e6169f13787925083509231983b0c659f68180ee5b4da661e0b9639ae930919ba2c2663a6b96c8aa0dfacf)
(br 135
(k 6 10 0xa1ab223b154d9825d972992925c8c14d88cc54c141af44766e2d8c14181f4b6994db3c7d9198e8c10fb41b3eb2c3)
(br 126
(k 7 13 0x46d154746b8ee8598a8acc5191313164624c8b7d9a6274911f6993797c4e5553a90355e3e8cd24aa9764e55d455352068a867e2637559891519f1b6b8fb46e3b3713a54533251265e89aa4cfab9112608c141cc735c9f10ab70a260b0e9a35cc7182c310ab79d9033ed9e2ab070592e6aa91a368acc4276aa62c657a83)
(k 7 12 0x233158dc34fb13f5bc2c52d39869151d6ba13e61c667f0717a49a0e7383a90a72cc56f0313e618755ba247da0e32c8381b3c35cb64e4e535df60be910754d8ee5b4945b99ecb868619dc9f85d5c26f1d4c95a4948332e1a1264c96c569328b0915b93ecb83848a0c609f29b32e062929e8cb86c9c3e51548899112937291556cee16c7))))
(br 91
(k 7 10 0x98a3b0323abb1012a95a234ad8eb1c262a11f6a9698ad2a49920e8aa8576d71522a483a8576216a963b0c1fd320ea932355226d070f64dc5c3a9cb0b1264dc7d8eb910a8a8c33f9278189b9967527e8b89fcc60725455760aab91372720ec31257c9033d8e732e2aad63886b5c6ba636505f32ceb5520725698a917232d1e41a6441841a4ccb2f881ae5293dab5ca91)
(br 79
(k 7 11 0x196a15dc74065d3d3acf3f8cb5d8cb1974f63ae4564b92a6362f61e43c5e87746942bb838f324c8563b0c5095a2a5a62a58ed7083b2d5a3f4cb1268f996c72a433cd74990765a75721074e9dc2360ecb285761325543d9063fcd5729d20ebb34d7aeb)
(k 7 11 0x15a28576c304dae59641c2f4b94e9530f61b9c2b443d3617d0f45aa5862b4a9292a1142995db5c4590f4d9d6455223f47ec0c40d27329fc11f32bf6aa40e4aeb18222e7f26a92c3d3a9b5c835d0f62a6c3a936b90fd8d901759360ee8d0ee5b28516c354b3c23f25554aa26a673a8c31866b8755ca4c34dd66ba3c6b8e734d32678c161a6d5226c3ad1e197273acd745873c55369921e8ab0d5ac7))))))
(br 60
(br 165
(br 91
(br 133
(k 6 9 0x23ac14c63ec71523f8ad63b0c7ea2a40c3a9fd8224c9b27d8eb90ea62896c1dca8aa4420cea568ad27eae0898e9d43b8be996382f9d4c513256c5522af)
(br 131
(k 6 9 0x564f95041fd5227d222b49f63ae42827f5487f5db5c7393ea085d93f3517656cee6e0ef154968a2649f6389c95a92d0492a5b4725a49ced22af)
(k 7 10 0x911228ec7c35cb94763e26c505ae4d572a913b6bb4e36fd15e39c9fcedae2aeaf2b27ca464e2732515ecb8fc34455ae35e3626a8ea77159b94f0ad54982489fc8a9f28eabe4e18e9b2bc67a2ab98fbec09173cee36283318f8af15ee71233f0e2579362ac9b5cc7e3b03)))
(br 103
(br 131
(k 6 10 0x2acd704e6ae7ea75264c54e45475235561c48aa74c74fae44f9194d4ea4e81d5528b28449d353a98a936084eeab19515154d5323e46326a8aaa49bb150aaf)
(k 7 11 0x26e53abc87a147d8af8091d818c3287271d723136a1c542acaf29e871d87880d5c2be3b0f8db0457851c8557c6e0281b2c18ea72a6024761ef31d61868e9951510f46a6c3cd354553a63a7d721726ba4c504d29b27c48e3235c778da1ec35491f43c61862c7dd66711f339972721ed75591d23af311975c8d0323a61c3c455355c898cd53f61c6c8db5d4efd))
(br 79
(k 7 12 0x47d0f1f231c63c7dd70b1ce8f8b92bceb2661f250b90cec3879ae24675aa47c9d6ad2e58efd0af2261e739af1b031dd70d3f63ecb17244861a261e31daef323231e6a858a9a29234946395f1f24a4966a4d64685d3c18e5d97c3aabd96569e7315c8ab3cc91b1dae2f48c8ab92d4c32e4a2e4cb8fd1c5ec2dd707)
(br 115
(k 7 10 0x54b0c93087b0c21e5f9190347df2c756a6c305726b8569830f61a9c5699635e0e43c879fcc360aac43cbd5691546d254c8bd2660e4050309322e8a494ff07101474fe2658f0b10149516475254cc3d82af)
(br 87
(k 7 10 0xc141c93a0e3e53a990915698241ca72861be0ec70fa3a90129cc6c14cc2c1f2c74c8bd31463c2c85a660e23b1f152628c591c1c8a90731d0a4f4ea62c2d8293051ccf0f2172760996182453e4405830b83aac8587cab4cb080d5e16c193875a2aad14245b061ec3)
(k 7 10 0x4c52653c46a173155ae41d455172609148d1830b55bac5e85e89b17a5560bacb9559433ccbd1fa4286f60a85870f09b29e167984dae4182755c90775aa52610b43d8279a9c85a1ea92b586c71e63f4f328307314839e6b94988aa3687bf48aa1ead3cd863f4f347c46916629770723e50c3d56d7))))))
(br 135
(br 96
(k 6 9 0x2b54eab11a8eb3c26d9e29c46a5c46b9d56b90555588d29c6290a9b67bac216167397a1172748d1b4759e2462d95d1d39c55cea62c2d56af09723d5e4d475495ce5090ac3)
(k 7 11 0xc70e75593eb92bcd723a17aa728473aa4f6c31724951b7385cc945cbf5563f58623eb930de6970a92e49992a362e5e6172af7e855ab4992f461956c59cc8c10ac32f63617a9f15e5e90ac310347e7240e4aab56bac30c4289162abc9aae5fa2e5e6cf))
(br 133
(k 7 11 0x6585ebae6e0c1559264fbaeae183570c13a87cb0d0a24cab62bf64eaf0c15c8f923ac1578911fa9ccc41d4e53f8af40eae315fac10ad57922f993adcabb9c568a92b63e08560a4d5e3f53e2dcaf2a4abab676061cfe86ad0af29e7e12727abb048f8ad2a64efd0c3569225cce4ea304ad27de607cab4b793a6c1d453a14be2028514e7560abd32c7)
(br 129
(k 6 10 0x1d66087ca3a3f68f1f55abc8fb1c4ed413e64e1394b8c7609257cc9e3a173313e4928ab5cc763eb723614557adcc11321257ca6d5ac78eb9c93854bacaf2e63e2be361cac10ea72ade3acf)
(br 134
(k 6 9 0xcf35d231ce2bc9cb3d824e56e65c9c4ed6e7585b93e67abc56bad971f18e6bbcc24c9f5788ec9d6e2ddae2dcd7182eb0993a98a42abd9e315cf1b)
(k 7 11 0x33cc710ad718ef30f993a3eb7062b1e4648c67bce4e09f65abcb72e48516ec58f84993e12e754ed86af14179a8e9dadc2dcc3a3a76d710a30c9ba7e6a2bca962b3e36fd09733ceb1d73b9389bbad2791925276f38e89330c60a7eb715e42b5c4286badcc372b3e3701))))))
(br 135
(br 103
(k 6 8 0x46c95ae0eaaf5ca6435cc3548995784f8f7352469aa3572fd0975cbcc618c35589724a9aa34755c85ca827d0a94b932751ce61a155ec1)
(k 7 13 0xb9182b30e7599ae2447296655d830b1662167560b9d5e9911f39d720ea94ab44b87ea367d59a655e75a7c4b8b348849dfa2364a24f1f799ca9739d7215225d731f15ae76b891bf55e474235ceb908f3a9573eabd82ab15a5494215294ab447942c1578ad05ca355650b05cec3))
(br 143
(k 7 10 0x9b1264f99eeb10b608d7798b733c4f99eeb35c3a8cf42abdfb4913e16657b3e07250428fd42c7ebe4eaa12165bab4ab922818b749e169957b2c26b1b4686392e8d2283aaac92860aaceacf8187d18e8d0b7578cb3058e7518e5bb9616b9)
(br 115
(k 6 9 0x2e4af1724c95b1d1962be370d08eb4cc7568c73057215a15a60b1ceb1d46d5f030c75c855d5a4c97cb32028eb055f0b)
(br 107
(k 5 8 0x7e8c7798c53ccb77dc645b9e70d166578a92bd6e2ccb91352151aa913242abd9e13256abd3f1b)
(k 7 12 0x2368685ccfc7f85b048da1a5ca5c3f5827ca8e3e5564351b5051d3e56e618c132d1b3f64618afd2366596eab885315fa5f0855b885315faf909ca0285394fe1019a9d5fac185abc475e60ad65c7616216a92bc548af56b0c235362a55e798ad2a48d85ade4ec721a15e54a8eeb9183051b1d818b70a927c2348a975c897758992449f10a9757d1e3646c2e446aa4af8dc0465c342be360eaaf8ec0e4ecf)))))))))))))
(br 105
(br 127
(br 91
(br 126
(br 140
(k 6 8 0x22a992442662a7d12e1b4b30d6974c897489d4439628fa2652c5093ebb978972c6768507d9b8bb1ae5e9da3e95)
(br 137
(k 7 12 0x12a488774c9941fc73244d74ca344b87325e9212b6706990a85315d895115a49f221662a113142a65ae51046cc532262bb47450b5e9235df226a994c49a88d0c13ba663b4904aa863a98be696297354bc97cc6d21d44a942aba099c9091d3589125cc18f88d0bb4688d1e55b352166212a770f2bd262856bd6432e6a12e8a9e4890979a8775a62a999089f2ec4cc766235c52d428188d65c75f27d)
(br 143
(k 6 12 0x72aaaa5ab2792c458c9427cf2cb02c4ad3c91240d332515acbb48cb256972121625e960bd4f9ae27d5a72cc427d1da5c54f24552b491322b489264d627c32c7b4f92ead264f2264975892b39)
(k 7 9 0x12f0b397dbcaa89159a63030d72cd319bce44c6ba24a9950672a580f2ad988ad245672581c84a0a5e2b4b32845083cd252ad70ad97889266427d9b93b54c2b67769216a0d2c5e95a509332f98c5497881a9265d2c4ccbe62196a4a1c7c877284f2ab025487508ef4ba4a666f1d))))
(br 144
(br 114
(k 6 10 0x8d0af9f8494d2af1e62a2bd1f4ba54a685da5e7606b34a5c914981acd2970fa5157ab4928a485157bed1f8a96624c3eabc35c7d2e99079569154c94912a36a669aa1)
(br 74
(k 7 9 0xaad7089488db4d1221ed521066baa4aa23c488fabb4745d952d736cfc1f69fabe720915da84578d2fb0fb48c7e9a972327d9422b47dce4aa2b4479427daecd2272792a5ae4643c91f8cce4fa4e49950494932a11e63b15)
(br 146
(k 6 8 0x910973491f48aa43c83b9670b35a644f86d4c91f4c522bd1035990d1ceb3809315da341a4994882acc48195e8fa5c8fc54f235d1f2cd52ad)
(br 138
(k 6 9 0x27cc12c2a6982a10793a84c65ebb47432cf3393ea6410f392a86b348a6b5c8f90d4dd1f3ca33393eaa44a542504348faa1548971f69911e4ccbcf2ad)
(k 7 11 0x568ada08b1156c12644c93ebd0f62bd2ead3c8992b4c146821d76992724c897569e42cd3291272808bd226a15db04ca152b30449e6b73911347d534d11d7da3e142bb898e780b04eb45202568992b65e22456a5e7212e4e4aa7d0d6284f62aab459a725a43ec669a755485e942bb4058335)))))
(br 114
(k 7 14 0xfa5890b394bc5c81a3f2902b4f64fcf4952d298ac62e2a448a72b385c94488b35489ca94a124e9994d4a65ea935828ce42ce5e106999d4852891aa92850e24e8fce492cfd313c879125a0aa42154b3958c34252a54a8f22c64a10346ca65e2548fa96731d23e12b4313206b3bce52a43cce964ed394a424a87548f24cda65f15)
(br 138
(br 151
(k 7 10 0x1529f15aa1264529554c85d9af4154942871762159654e966b1529c9322aabd7c9e47390d9ca5244c9dc7e833306d13e6ba154a4e44391f35b5cbb5485d9ad4210e35ce49f142478cb3590e4c4fabb4c8949fc850d6a911e4c9e55b69)
(k 7 11 0x2947da687db5e8626a4650a8fbee727f063569335483eaf53e17b454983193e3b9f53223a9924c9fa18bb35c85ce440d4a50c750e09ba768fbed4a253430f3398e9fca18fb27d53156359de73334ad2c18542a08adb486bcdd332327d0a135e5236835e52a10ef4199aa69a2b4a94c4a093f1f13f4ab5e4b13))
(br 129
(k 7 11 0x4c92a7f24a2c68a651e44c89943852c9563690f6529324f5254c5f24c498c4d0d09946c944c9257cc750e4c5253c852a8232a1caa8f9a2a4a7923e959ca444aa3e898bb11fa294b3986844cb3412b486aec14ab1b4ce64aa911d494f243448a5f2525ea5c750e2ee26c1)
(k 7 11 0x176f912e0997dc5d0b7c9e4569321f29325d6252da455d4b1925e9287cc34a1c5d0e15a5e8ea791313e57a45d4a42a1c8b8cb8ea3242a3e959ca444357640499a8a2552339449251f7394b8868ab1566b8cce54aa923a2ed0d4750b4389c9770d4765ec1))))))
(br 101
(br 87
(br 82
(k 6 9 0xcd25292a728e9228708721672eb0e6418759850f15042ce48ec550e1194e50e7513943a0d9a21d2327)
(br 76
(k 7 11 0x47448be44051223b451698cb34db27021e32859cbac3acca087938ee9d3366a3ae4a1b43ec8ceb4ac841433ca7d0e0cd5095a7f13e7d1212e8f21f59a5713e8707f484794f8909b4cd8e9de6e3348e9b43e95a8ec864f15)
(k 7 11 0x4a48990e22691a55f2fd0950d24e92a430fd3aa266e2250f1512a254833a84ad5c8fd1cc659c8acbd0eeb0fd23b15335422426d24e3b90f15202454774fa253a2424e5fb231fa27e428913e8ec54247394ddfaf94aaac20c28a02779d8f92047ca54895584e6424e5fb230957ea24272957ebe47ea7242bad0eb1)))
(br 93
(k 6 10 0x8a83ec5533370ae3364e4ca3cac88d4c921232fd08bc953a1b49d7e90b310957ebe5628707d22e953d84c5f31348dfa0ce264fb3707990c5e2a9f)
(br 86
(k 6 9 0xc115715026556499fe2ae71179c917264759e6420f33148ceb7e83389d1fdcf13254264fa8bc84348993e84cce5ce8b9e62a9f)
(br 88
(k 7 13 0x8e92380a74cd40c8ebf4404fa27663210cd5167219a4ece491c0642e712547501a2a06405d6405033ad9a156406aea2c8c892950311942bae720fa6693b3913b1d0f24e92566c0642232830cd465393e66f1d7ea1c47d7a48d0e10b398b8266725757a790f675a764213a6690a872628caf5fa9f)
(br 94
(k 7 12 0x555392453d2548cb364e8f1199c88ca729d4191948a1c51c9143894a430345436a8e4851948c9d1ea10f2488772730343881a45f233443a4448a0321455ceab1393362e2747913aae89524a6566a240f3398bbae42263213347ca63130857cc65fa1decd1fa3fc64184cd3fa845542fce4aa4944dd9afd25e7f779395c499989e62a9f)
(k 6 9 0x24a752464e7383ae4f1d66a3c938f94e4ea49d22872264749c9f493a4a919089aa4b214548aa3a771038f9278ea028f6689395549606911153a90348ce46690b93c042c9037cc750eab))))))
(br 96
(br 67
(br 93
(k 5 6 0xb30fa25f0f59a144951e16647c95330308f7ca5ebd)
(k 7 10 0x1394043a922a508543d0154850a071d52a6c49532133250999292e1e3a845a1675cdc4bd3325488429ce8d80acc94890c0e82496161ed25242ef07d5499e7233486c9caa9274e64b034888d226a12f44566e50e4b0307792b9e1e11a751f2a4a4c8992792c0c93903a18799cb9c52626a18e8f90ca4691d3ad24228ea932f44d61e1d5252726590b9e02ab))
(br 75
(k 7 12 0x3e922ab0ab86d5c8aa3afd15207b55cd6ad4983eaa44055240d766b4c8c522424b4139e4e3b9ac738809f4ee790ad3f4f2475361e5228d55c842ed322b448c0d4a1fa8d4744051a3e9dc47642225fa48c0c35912e755c4c4e421542bb4c9014989cc75155289ca3a24b21809dc4e48f8ec7c4e63e89b9d56cd)
(k 7 10 0xbd2944845ec5542bb1218b8a0a7321404eeab09916b1ed327790889c552121e9cb349ca261df399091d43c8fa4b39669dd56e7093338bd5d85da6450af4f215a930a15da642853607956942575daf473846a6c7d3b91f4354d11f3ace47389b15491a0c964eab90850932bb0754769251cb2a732721e48b9e4a80aad9a8f)))
(br 126
(br 94
(br 140
(k 7 11 0x854dabcac92626ccd22e869f04bd0a9b5791e25f5324d434f95c2ad1e26c91a549192c484b125537535789794b9bbe53e6702abe46d2cd322cd0a28481142671364fa145d93e2862a1169f276bb7cdfc6a14c18b4b9b99c4f96627df34325a1c7c94225f1525ef94d9374ed5625f1509b97be53e1f33b4bc5d90a66d4d66d722a5888a9f29b5795619a91276d7598cd10a48a6d3e77)
(br 144
(k 6 10 0x56856a4caf3726e9f13e770eb4ca1c438ee8f1155a63e51e6226250c566e672624bc678a9159b8511a44cc2ed2d7)
(k 7 11 0x54d3e79a2850aecaf27cd24dcd727d9a13f3722697b5df31513e5d8eba3959216991a479439152cdae2cc599d69f669470ab89b5df32526e13e794bc979549bb362a087112af3cac42ae1e85b364a1e4b15643acf29110b578ef42ceb4f966cd8fce44be4a1af2f2c63e0ce9f21c5793e5550e6bcbe2a13ed71de2731)))
(br 88
(k 7 13 0x3982b9194c4ce39a8477ab8b33ae3e0cd33a847755a7c15c729de761f4854dc774c8e50eea2a14951023e4fa3e52aab33abc4c5398f8e52ed3b19aab18a72a662614c3c9377caac469397285562a663a12a6718a994ee329709ca63210c510ab3abc961613242acc9cc8e1e10a9f132266627caee264e4f91de4cabc7cc0e3a0e64bb148513e5dd5c5dcee3287)
(br 93
(k 7 11 0x2274910e3ac648c8ceaf0f9464eaa109581a3215e951aea17caac48d1314943c54439664fc650a19a9f23c466ae671231ecfa26f1918b2166a5c4de3a8ca26d7508f9089d9e5e9199c59a1c9ea464392366a26971154c4a21f4da4b88759cdd5e44c92a433b1553395510a92acd0f2f12f8a8af25c8790cde0699)
(k 7 12 0x27c1e4ceab2841dc4ba7d560a20ef5544ce6169911d1ac40cf635c852e485264f88cd5c48a3a56cdc9727d5e3e43e60666a6487a243e54244abc216e5474ee4389f97490a25ae7910389889266421e4998e84fa66329755b145794215e509d4ba10aeb6688521621692a14383b89d234912b52e285af2121c8cb355627c729dc3990ad71ae2353d4b9ac5791d24492b960645497c951942a1d32b3))))
(br 86
(br 156
(k 6 8 0x1ec8a8798eabc4852eab12eb10a215cd739e5e12f0327c57a664240ce721562b312a2c50a48885a3c9f0af27e432315e4793f1512155c39aaf174fbacf2bd)
(br 144
(k 7 11 0x729226913b4b93e40d562bc8f22a9f5e9e4314d73c897ac8eb15eb3878468bba99acb10f65882bd2e6baeea64f9e6d29911e1ad2e579264faa45d850aec932f51e166990f2bd57857acc3acf2bd4f8bb2c49f24c4889f3caf5af2f)
(k 7 12 0x4a444cb14c897ca44053294c4d222632f0974c9565e8b14e9d7253c82ce532f1034792e579264fc9553450d79791398a022cc5d9672f94893156794bc5593e4bc4c40cf655aec35e5eb30bb215ae1e52eb192b944f9434aa26265410c2184a9598bd5dca65f15)))
(br 76
(br 151
(br 89
(k 6 9 0x5493e1ad5e5721e0fa9d214de26c6b57b9c4285d90b0f37b5c12581b945d9cb1536892c0d22495211cf190a7c0e4a8d5489bc3c9cc640ca4d9bc54a2a2a72c950a87)
(k 7 11 0x35c9f1522844661e854fac48a90a4889d335211371e6d245937152724299a8abad3ebd10a8a9151d66326e1e295254889b4f90b23afb2ce23ea65b66abca788528443c0cf61aea110e4faf447abe467c8af27c4955f2717a81a1e2abb))
(br 102
(k 6 10 0x1ec9f11f75af444836b9446a33214bac44b87393e7f25c75a467962aac27e323ca3e5550b449692b233d5455d0cee42cd61ceab47abc628852f5ae19d1ebb)
(br 88
(k 6 9 0x4cc5b05559c3c4b9ae3b8d759a744b84291b0f25cd759aa46b89762841a7479988bb25c4b8ee6ba742350e6baa5672109f2be7e525399192e1cc851528190a8723e90a5c2a4ee42b5d66e5)
(k 7 9 0x12ee512e51ce53d8778593ea90874294527b39454809232157890bad154faf44aa624b8a939472b14d79e872b14d78986b91e469b457a5c1a487819ee42bb232468a939442eae4b87b6b9012749173c84d62a47586b87a1485a1ee51222068d5490b72cf41b6323285d9b473a069121ea946c850eb3))))
(k 7 11 0x15252aac72912488cd5288921e6b9e440cf244b942928d3cb3556106879aea52063b941729aeab21655a7d52c5054922ab1ce54a364214a8524455a1e809caa3aa50e13e55d5c2a5574766acc2a41e48abe52a54abd56bb1278c8f240c87a1c579564f9f279a2843a74599f2912627c9e43e4f33d9c85dc9e2a1129d0b38ca44579564553e799086b22c35c874e9664faec73aad9abd)))))))
(br 91
(br 107
(br 126
(br 143
(k 6 10 0x2b23ca7c4c4794fa2459a44468e94987b2cd22ad0858c8f2455d21b47939475216921d498a92851d2a4c5626a1242216621d45513189a1512214a359a64215394767e4bc692929cc762a95)
(br 133
(k 7 9 0xa1254990ea1fc734c9135ea7c2785e92af94553eaf092ba6de2784c8955ebe53e24af91d28989590a255f4704ac85124d52521662296992f5f21fcbd215663a44faf42be76951494c696909d2a18ad3c9ca2a278bd4f87c985394888357898a8424efb2b0bd418f69f0a1a486b4cacd0b2f)
(k 7 12 0x27e6e146892165f11263192669d8892b4445413ca849da566f150953d8750d23d91aaccec4a93eacaf4f22449ba7e4f8792165ea18c84c65f4d4ec9da54244af9792abd4492f0e73f26290a242165eb34cc6c2f4f61ee8e4ec7c95d1cd13475786d11a4fa1498a2457c545da6ef9af88545414e51a249f671472b0f69f9783a8a1254775e9ec2bd12ab112112ab3b885455063dcee7f13)))
(br 125
(br 138
(k 6 10 0x9f2829ca4c8713e4cd5e1f36d53d3b3f93308ddad0ba7a767fa5a54afa9a94a764ee4e1494ed2a7f12a9f8ba8c0db4d57a6e8b8a6a72952b4a906da6a869f21)
(k 7 14 0x4654aa915a3e52a52886a248ca948bbe50b391474be220af51d15222226315e27c8f88a95531b0a35290b09c9bdf3174a91b04bd5324a96722c5131114248a622d3651633927d4b19093d352f8c851d1d2f8887f1469f4be2ef94291109ca0e3222e8328c6b21e22a554cb415465122549d4a6a551298c8442a720f285284ad9891d1394295f0d15e4388551c654ae5))
(br 133
(br 144
(k 6 8 0x2449a8a915641a452a890911b64b310875483a9532539522b30fa5681c9e52a49d4f4bd4225ea79f55315)
(br 138
(k 6 8 0x12a52ba42955250cbc152e9a795e4ecbd263172ce5e6d13b7483cd2c56ba49c861748a55b6d272a566e1e47ca54508a4a84c2b4ba69e7f)
(k 7 12 0x5790d47a945989f23d4b1b16616d4a0a92c6d25296c7f42895112255f222e6f52c9d233915e2ccd21ad4a4c497be443a94b62620d643da54b1915e97be4da21c953f86d2cc2c50645cab3585b43a95524c4f90b397a1c44a727ca55232d11949c88a332d0b65784396d0a264ff39528438d6851b47f24566e5)))
(k 7 10 0x90885276e53dcfcb309106b96aa69b1309f93e8558869244790f2854a84e52d4aa44254ee2547557aa4a2a5a85448912a44fd628559c6c2ecab45d22095959bc255761428713eb12543fa8e568596851a94518da2a8f295256850af294bd286be0f69f0551ad2a42d7dce284bd97c4e2af9))))
(br 87
(br 143
(br 133
(k 6 9 0x23290a451d1194cb944e4fd12b213a93e5044ace492c85228903cbf66a92844d7a4cbf53942cc4254751bc35a14a99c91d9684acedcaa5)
(k 7 10 0x568959cd049c93149cbc90d1c3e8f23a8993f91d39490d1ce62a715294c6cb048ce6821963a92b21a38958eaac8889597897a39534755625455a2455a5c2469a2c6635f1d22b6623a63b53658b12144e50b312244752a58a5c1e55b159dbf48e9154f86b2c5ca454772442449f98a2a13f31455124555a939b84e632a50ad9d9398ec552afb))
(br 147
(br 133
(k 7 11 0x43a0d4aa9021d4aa9419b5572d24065a224e94762aa326274892a1d3d4bc92ba6060ea5f1ca969be7e17a51a2425672f93ba442451d394da132e5142ad8a8bd1d42ace50112a92a45132122a23d4a4484a88f52b9491a68a51261e4a935a54ea2a444a54478a9394d6a5438871bc7310e39cdcaa9f6989dc2da3d32c7)
(br 129
(k 7 12 0x88a1aa903e8d2a51d55272887176b144d0a2ec74a8e5daa458b94db450634a8878e8790fb2eccb97a1e1a21a632eccb24aab89852c35d29105892a838d93b7d92d0ee43a4596c702834d48aacfb32d12534ad494929d45d95665a552f21)
(k 6 8 0x4c92a50922bb13942a2a44d231b2222c44aa463632c2c66f1b4483e92d5150a4ac6df3011ca12715569154aa022730d0e5a69d31522b3b3b8f9272a6c34a69d3150ad8aced8efb)))
(br 115
(k 7 11 0x202ab10a44d221e5130959bc762b1b0e6474255d31512b21418930c78a9f252a0c8e8935689dcdd21418ec5091226e792c5214192a4b8d83aaa492a3a7923a89a452155c0c2248da96722248ea26a516228d7a48cc65a51c36d3d310ea4acfe4248498ba43a539518a09429f90d3c096793fa2613e7f74cde2b0b)
(br 151
(br 129
(k 7 12 0x17a7c94a44a4444ccb3e912990851d4e565a842ee268ea5418c295227294d968714d484454ea435d88ea62cb31a3c245124a91d8d95a244e52b662931391527ed55132367dd1512284e9514479d3250a990879a2c3421543138a858a268511348af4957c89317a91286624b444a7221e6289da4245d2588cb43d154a83)
(k 7 9 0x9ca14216730d23b1511d7ca7a8c91513ebb21662fd11d142bb8a91522a8328c6b13ebb7ec4c4c490c3452a8a98c44529f31da98891ca96a9496be53efb2429c9ca8c8992f66222a8389851c545ecc53e23c47cc58f0b))
(k 6 9 0x5053710a8abf4262855894af90a588856ba4308475d2839da562afb0a54851565a3629662244ad1234122a692c6770325a90a321d4aaa663a19699988a545452a2b1d10e2949f58cc66f0b)))))
(br 82
(br 129
(br 137
(k 6 8 0x25a85304a912f95a3a21b2f419b45a439912618a9fc5490d4fc3f8df2f0ff1f0fe93ba68a47e5a91)
(br 116
(k 6 8 0x13105b4444b91e41c364ea90b643494a1b274c4dac124a9489f8fe4e4df1747e623ec6f08f92c2c32e531f2766595985c364e91)
(k 7 11 0x98c5c6585b85c9c2343ee72f99395945e3b5f106489ca8e894a5a92a45122a4912632b474b492254b961a1f463acc831ec24506244855396e721ca8506d988c78ea45972f0729b444a727f15ac78a87ca521bc96a3d1f9ca4492aa64e1fc4e65ec739423ecb949f23ed1f9ca463a9513972952b1)))
(br 125
(k 7 12 0x42ce4c147413942a770d2771997846677398b89cc663ee523e5262e45c97c667610f2f12e1225b9cc5e3b2d09da8c9dba62e4ec9da543063a2a4a315a7f9dba63f1505e8b142c5d0b10a28c419ca858bcbcbe122a30b72d1462c4a341a142552251af4de28e3e0e597c344392a455d32b0a4cf4d64ab1d1f27)
(br 133
(br 147
(k 6 11 0x4393c398850695490a5ea8c869d291418a92448519642cacc74397c4298e13942a0d4647c4e5cee94b5226f0e94b656b487ccb49ca54aaad2e94882db2c9510e3a9ad8e8f)
(k 7 10 0x4650a48ce425441a8e733b1831d1529ca224e51b8c86391f51ce63ae509120d4627d6243843a448b91797a7e8312f4fe32e59d8ab21e3a2568509f52d3f8ca44a989cb4978da13bb7a7ee913b74c5c4f9cb2f3f93f27c98c5c21ae59d8bd27e632f5184a8992545f5187f23c8797ced8f15))
(k 6 12 0x12f09997c7428d0648c9c4e40c63da7d6243a1460c765a4bc65ba62a244b38952c69e8312d37cac6086f48aae4f1710d3a4a1939112f4e72572760842cbe2b13))))
(br 137
(br 72
(br 143
(k 6 8 0x12d12a2b4992a64b2104ca5d9651ccb3d8a69d34523a95097afc95570303ea666225531ac8ad49475255d2fd)
(k 7 10 0xab7cc0c74cb5170869d3034b64e6f12724e96b9cde42c3a656e70cb93a5b172fd3c858bb2ad0b379032148e956658858597c4c60690a5a749be2f3f19685a5a32d0b10af973a7c9685d886c6ca142d15f24644faec988a17ca15fa2b4a715a3d91249495142857c9fc1ed5a2eccb539be072f))
(br 62
(k 7 10 0x4fc2d011124b881a54db2109f4fe4227e5a28288a425f8188539c4b5ce9f4fe02a90851cf01a28939532140428cab73be66ac11d23a67e4f8a397842932264adb4cbe0639c51cbc50c745044ccc34d73a7df31515a4f89f508992849f5d8164fe99818a111995976992b4444a34ca7d0a25c4a92e25d331d1321152ead10b4492e3da7e3efd)
(k 5 8 0x49c7c92b85880c852d8bd3c14715095284cefd9591540e3a2647ea55772f)))
(br 142
(k 7 15 0x42c819f242e2a60c9c728e91d2992862a25a81a3583170995d8b37d84aac43c8a71768f32cda990fea1142c181cbc5684fe3efd22e7e88fb05f6819f3452a84c9b44e6067e9f64394674a5c40e5e5190e1fb0b74acc19681a665e74be4ca3a423ca13c8fd74cfc3f5d2b3097c0d0e29ca13c9d2c13a88192e40d6699728fb40c8093985865ca53981cfc2363ee5e9c895c5dd26f52e5a7ebe52a91)
(br 124
(k 6 8 0x40437c5c468a35ec3474a1a5ec945387dc5c50c2d0e29c96a325f51a1423c6f818e905398e3685a3c85956539be5a95)
(k 7 11 0x17c2fcbd1911a3065f0d0cb8ba3619632e7f1710a739bc4aa3d2e0df1746d83010993a48910e909d24aa5c90a4a5594ec1378952632f1d31f10e748c197c347d897c96d247e83214789511aa0cf49885cdcb294e61b2f13197a3f211524a92956ba4bf0303cab64a29a74c85313692d1464ace43a51f4a93192c851210f6522e97a1a8f8992ad1e74c95830b)))))))
(br 115
(br 129
(br 102
(k 7 9 0x8f8890f74aac92a52455254c956bd2564951187ac488a1e157250da90c6d1e4844462a52c741574392c3d324bd1b24aa522a529570f74abc2f82c9de1e4ac62a3a8a9c42469f2547839a651d1214c96952a0c8aa3a476aa7524a1333f3ba444f50e8588f55c3d4ec1)
(br 96
(k 7 10 0x2ac908a79784883ad3d1e87aaca743c74122ef538a0c3c8a9f49155c4c4e4f99ea6231e3a2732545423e4a88c9c4bd0620d2f9ccc4878c718f3d47a5f1d4389713177a5e87a9e262569c8a71bc8f48a1f25455d2a5)
(br 87
(k 7 11 0xc529485ac44b452d1622948c5294a2922bd08363ac6731b1524a8a96284f672859ad4a26c36a8e489219cc6d7a1232555a3c87a024952223c12b1d49c6c3e4f29b6392542c42e4a6b59a64489522cd324e54a4a43cce4308f3155eab48aa4a909154954a4e49113a4aac492a36996391b14448ca44967287ac4a52ad8ae9)
(k 7 10 0x2cc3a5565ec4c0e94bab58a5e92f59a4422a995689122aad11e56921245331d598e92643caacb11d29cab44ba26a962892a3c48a644e5228aab57a9b087a1d6663858967114282457a2a58e8718e954782a49143acc4892ac74c91512258ce55a11f2b494b4c544292331315d2a5))))
(br 128
(k 7 11 0xad474265f28784c92a90a6e4609947c9e16af0449f327242d792886a8c93abc48b5e72bd12185a1e8e90b4841628588894d6d470f6bacc2f458cb62612251af42452ead04ebbd36b193b2c23d56117aa99447c9546484a325a11ea393a1e3a15745146559ac43d35518972a43fa1f35559f626c1)
(br 124
(br 138
(k 6 9 0x8e93e28d4a28c4fba532c7099978a57486b94ae928e2eb325e8d94614628e8b1b57a4e236658a0c6cfa9f899aebd13a284a3156519f6261decb14e63cbca314693ba43ec4d4ac1)
(k 7 10 0x51af421b255ea74136b12ae2f390ab8b848aae26c116249d3a6084eaccb1136246766ba8c59ba44ac9f52922cb23a25e591f4a352b062f2d04f93aa558889a7c27d4a49d1348a8c28d1348886ce53a9b5e844d7a9126e10a528eb3986820e730d5ea755e24aa31d2a51de518a553c4d831b))
(br 133
(br 102
(br 96
(k 6 8 0x272486564ad258789921ee94e496a2a4fd1f9cb2cfeab0de4c50623acb20e6a4c62a106e992a8c1662a4869e284e915652933319f8a13a61ea7)
(k 7 10 0xf71124241ba44c87b43dd2ab10f4f829e1e4fc9532224a510f27d1227e632551867146832429f65ac424a8aa653e123194e4969318a89990a7d9613f3121e44d3f1914a204711f62b3951af443e3227ca5889312949bc5487a432522a9893e24c6b9fc6d3222a3f0c65293e4fc9f4cc6c4851227d538a99dd222441d4c4661e465393a5073f14f3e8835293144a7d46af))
(br 107
(k 6 8 0x8da232d0f2215633903caaca9479332122a09f8aab44c6428f9284a93263242486629f8daf410a54c461e24a999084287b52ce487c544887b4ec85d2b3)
(br 87
(k 7 13 0x22a7914a8a88529d66a3011ea52258f279c898966a3968639669923c87a4ea38a8b30bda3a3c989669990c9413763c9e7228c2c66289a165a31ca38a88f266431110d9f8ad6393f45451a96760f29f294998e93f14658932c7486631b0a59c84fa264221f1548566e9)
(br 82
(k 7 12 0x1d3272331b13b8daa48e847cac51c44519d31d938519d3254761ec118e8e8e90fe47a8e76146913061e21c8f153478dea3054a3d0e43c6f1528f51b1e4f39059c450a24a872551e2329caf449676b3518bd1134fac596063c9d319ca3a87a1c93a7254a8d1360cb44a88e95b3b21b2715a4193f31518c132e2621e4c53b51acc21e6551b05d315)
(k 6 9 0x2cc2734f90a4e2747d142e98a9274e49ccf61ec10cb3065a32c21d5653b045e98a54a7e420cb4faf428cfec18ac4c628e9599253158230460cb6262b4ab08f55946bd03791ea311eab92b064e91)))))
(k 0 0 0x0)))))
(br 107
(br 126
(br 85
(k 7 10 0x1d7475ea7c4f89f2268eaf18a0ea3ca7c770ee7b5ecfc3c88f5e95e262bd0ceaf9bc2c6692d2f5121228723ae93356624b411d31d26f0b8ac3c4b9424a88892e9d89985c84cd59919122244f6892a64fa16444f6790673cb357a25450c643d9460facd4ba641ee2644546892764e63a4e531859e58b1f)
(br 94
(br 79
(k 7 10 0x66c7c8f8951e4cd19a892425059aeb8d91b3e45094b3ca82eb2d6759ee27470a4c45d612db5a2c7b2225252d30bae261ec42c45f611942838bacf26314f5553175a0c489113c9ee372f0eb4c92b4b5f23c88545492a5af925a9a8851865eeb3493925a929259cbacf94882865e266265d29e4b66e97a1c4be2a11f49929e6624c4a0a62894e44c52575a659b0b)
(k 6 9 0x23e930f95d8bb5988da1ebb092d6e1e224998daccf646457c7d272f28e1ce3e89a5e2659a099244f72f13150a1c50b35670b))
(br 79
(k 7 11 0x858eb0f3374be221d6793a4292eb3c9d27512e1c44d255d6998f98aad12f759f6264c5132893ac2169a4ccbe360d2850eb2ae97be50a5698c75a2a7c9d43c8e666a6616af0632327510a51a665e232850631ed0a998d850842cbd325d09942a1c5095e15f92d650ae910a50b3616b3)
(k 7 9 0x1663e4b35d846d0ab323687aecf72f1d6538909cccd5782bdca32ce42861e8f8e9579cc97837c95d224b2f25697c3d0e8559c2c56866cbc8a92f12a2fa8e771f11f9ea429799a4dc2252a12a3cce5332f63c2d5e93))))
(br 133
(br 116
(k 6 11 0x4ca244fc5442aa6a50cd3689d3f89f435254889eb349c857a94b6a166f192731d05651a8554a7210aa510a8d66c961e27c43caf3995299908428af4e84766e7f50a7c216d288a962ab3)
(br 86
(k 7 11 0x149264445d659aa42a4558ab87d264a4dc4be930f49e22e5122a488ba7cab13ebd3c9271cca124614e47c9d4b759e5320f29f54c843c9531509d2a491a08b322c57a7c932f65e2bc9924cab122bd35899122bd4a89d215621322649f9888f95e991ca42a7dd6c71224c5154795e4c515262eb4faf4f339)
(br 76
(br 141
(k 6 10 0x1bc4848cbad621e490a62cd224668799cbad7a9f03c90a9f5889f23d52c706327e721ce420f2a94858e1b52166abc728d612f37b1c3ba74a9202e558839b9642b3)
(br 156
(k 7 10 0x10aa71d69f11252abc2a43ba3e7955b142548f318573b8329253cbad3ebd11f1e49d095978979bd4e2628cbad3e85588a55483ecbc4650ab11f2759e49557b1c10b3d10ab1878eb31dca9089d2a457b944dca78ca165eb3)
(k 7 10 0x7299b2502bd62c77286d3ac36abd9b1116606b59aa46395e4bc2a4d74959b94cd9282c459cbe92e527acd88c3c334f647c8f31cbd2bdd6599272a4cd8889f2cc31d5f2717a5395ecd09f8ca4659aa65f21)))
(br 71
(k 6 9 0x4bc928a52565e930d2429254bd2618c9512643cb64954988a1d4aa927290939529214e5563ac9f24aab063c3e4a2ac8788a9552c5042cf44fcbe5a0511e49f42cf6728a844a2aaf27e42bd)
(br 136
(k 7 12 0x2728aa4c669153354ab30cd87aac2c5ca3c8a52f43cac59a9f08996a7254831e5e87ac54e27214f2f96843d661eb1096b1d0f1fcf633487cbcde4bc9c8a9a4c3d0ea5598a12f437a944e52d4f4cda993d2932f63a4d5e4e44394d89cb4598cd5e9fc54843cb562c72724e46693d58cb68e4f54921c9ca92bd97bad3e85)
(k 6 10 0x13b43d8eb107f334f63797a1398798e369ec6f58acc588635eabc1e49563931224a9628244eb8cb3566044d653131b1c9ca5a27b578cbad624657a9f))))))
(br 125
(br 151
(k 7 12 0x2643d91945c9ca92adc3d0ea3222af075a1d523ad5a10a5f08ccfc36953172fa4c879112153927887a948cbad5287518912329f9127ca1452aa53e464ad44420d469f57b144893a4459a4650a4455e3ac3ae232d09e30c853ebd10ebb)
(k 7 12 0x6296256a229312d0872f50a8aa433788823285a6ac413285588b154c44759224e8f2bd8da7c5e97624242af53e17a58a6c4caec09b906c796a1562454eb54a7e2218a9f2861d73919a4fe727b8789c9273f2f849ce45250b2d4fac546222a34842f47f4d9264fcdc5ea555b17))
(br 124
(k 7 12 0x435150bd28ab117b2742824a855ecbe2b110ab3ae8a8ac4c17b250b4cbd3251c9e8a2f4749469d1365186f5d84bd3ebd14e4453eb11624f65eb328dd6859c81ed0e97a94bb12f4d93ebd09329cbb97863bad3eb110a4e43f93e8559a8c0f73b4289d0de4fa1566e9968bd042a7d66a30a559ba62b17)
(k 7 13 0x43c5893b59c5c2f4cd918af2f45e932588bd66c8e1e4ec90af62f250e5588b166a4e24ecd4b42bc9f58b962617627d62e58b872a64214e55899b231ca2a4b12359aab87c445995e1ed7a1ca991ca7b588bb2cc2f8de88ac44e936242669ed66bd8b83ca14889570893acc72d48d1742ac44b52345d0ab32521d45998d23429234cabc24a994e844a3d9a42af53f1b)))))
(br 99
(br 82
(br 133
(br 67
(k 7 10 0x12743c388aaa63150a921673194ccbc6296649d0f51895c54488911d55f2720657c3d1f250a9395121cb2f43d6627d3912597c54e513ea947c448782ca1448a732f43d1ec10e54c51d96a064be2a0b24ca3c3a92272abe4ecb)
(k 7 10 0x236852b4c11d6938ea8f15ecb15e3048b2bc929968f93856d252575cbc32e328a93b47519729529527627ce54282167288b955a13e9d65ac445d1f9ca5a45e2a4e48a91f9cc5c57a663a43cad1263e53937c5c37a664e2727d0c12a6361ec6f9c86f17e5a912b4578f62928c9c49532cde45c7b2fb9676a3))
(br 129
(k 7 10 0x8f26c4acec8e9621826b4ac9113260c765e9310a569962a4cb2b52a2b5631703d91e1eddf111dec19d8c132e2e43d2b26f392767b11d9da568f166153253bcb248a642565b1ed1e4db0410d45672af3a81d51ec18e8af48b2e5e87)
(k 7 11 0x456222b51b26f114f88725427e2256ac41ca5f3d88da732d4449ccecde1ed3ea38bbec88847a1d2f75875c45152c64627df61224fa8c4fac63621ca3032d1b9691975a153eb112d4d9594bd9651b062ef9)))
(br 87
(br 79
(k 7 10 0x10b0fd3a5f61965195b31858fd09b3cab458b2e465f0b128cfd8d9f642e6289010b3197d341e532079a2a1563372022f91241a7636146969fa659f616f910609591bf41e55a4ac2e3e42c568999292a41bf65eeb)
(br 73
(br 133
(k 7 11 0x8fa5444898cb47923f597e828913594f5018d84dd124a94f3923ee597a144852f4053a548aca5e51028b965eeb4aa3c8ea628a8917c8e524512a30da4492a4648da4f0122a3ad1555673373e836cf53f0eb72cbd1e48c8912aeb8f853a466299)
(k 7 10 0x8e87295e3efd04293b3913b1d24636f926e77c0c7595d4763616248a3a9cc6df25551d2363166289152449319ca3b151159c8998ebe6072f02751f1d08531623397c84a9252c4954c90b1b80897a6d1b0958e8957293780badfb23))
(br 88
(k 6 9 0x13a8512acb0eb7e84e6ab1b32e029909898d0a255961ca855187d0cb3e92a4c50a729bd330b0a37da061970397885264a324ecb858fd0fd405d685a644053a4ab2e4687)
(k 7 12 0x97c9475a9c953e49091d4ac0424f1d7da063ad1d3f465be6463948f3e50f1970397a1c928a747d3711e3acff25aaa3249519909211b4478faf93acf23ed2a1ca7722a7d8fa29e6226285599bd4611f2f0655991565cdc479014c4989448965c9d0f0b))))
(br 117
(br 88
(k 7 12 0x90c7d3e72c2c7290b405268f89f3ec9cc344fbe427e5b0142c6c4f810b398fa7e1648e02ad09d2b68a13e8fa5ebace49793f2d12f4fa0345428a4c7d0172c4413f1742842c8d2780b2c0df0b2168da4c3e9329f9f872c444a93913d8a932368889f8ca165e25c394e219d2a4ed96932be4c9964aa7e3efd)
(k 7 11 0x1174bc2165e4bd528723e404792551e123254055223d4e24b1f11f2f08597a1d670b24242d0a24442d1f0154a4c9c869266421fa85c7d2a42ccb21711065c45fa297493952110a26ce6171f090c45f7173c80f3398591997a14496171f2421e63e224710d28f97c45529f))
(k 7 12 0x42d0f1153f4e59d90f8886d81acc4e8496069d1667db95320ef7ca74e5519d227d2f276ef43c9292b037e84692afd0ef91a7596b122e32e0221e067c8c1858c50749d63685a9c77aa52632c93216c51558199649a9c40d2ead206b38ea4412f819e55a1223cab451ace3a43c87acc97aa50e202a94987ea2aad0fd56cc53e9b))))
(br 119
(br 126
(br 102
(k 7 12 0x29c5e9627b097c550f60825ced5e455192bca35e9032333b09b879258cc8d62870a35e842c6462c744b90a21647015888cc6c338998e88f80c8d5e930899960ee4ba663f3111942d342154226e3e65c8d62119a3c4c8c9333125c50c55760ce65a1f530994d91922597235788d87789cc4262679b88921e5f150679b91943c8d7a9f)
(k 7 11 0x9f304bb16213e679792343af44b98a12a9f0f94aaad760c28192e8758c7425cf613b4bac450946bd438ad0ea1ed32bb1473b89b1ed0ebd4f87f304518756084fbe45e94296a258a871825ea442ecee0eac1438c53052e7d55c4c9d84a90b23659210872c50346d8b3b4991b226bb0c68d89510ab113759d2e8aa1e46cb4f91511e9ba8f210b19fc748ec3c4ee72476068a92f1f17a4c8952c5972344d56af))
(br 124
(k 7 10 0x1179ca648ba8c2ed3b1115e2ec28d13a2af52245c9f0af938ee26ca58baf53b1b0ab5d88d9472715e28d4a2bc4fa1c93a8d0b1109f42842a959626d2751c5d7b2d055855d14a343c445592b26cab438ab51c5e4e13651a1cab89b048e9271972357897af455b062715)
(br 128
(k 7 13 0x8f25d230ab5d9235ea448b97a2f48d439251969155b045893f5dc7443c242cb44c9d5611e1f596ab08965a1e761632710e90962cb91abc5e81b6464490a4fabc9dac4579234faf6362f446e9a5ec5d462bc4faf421e762262e48646b165982cd)
(k 7 11 0x26c4457a13652c4521608cb1394daf49c92290b065e8715a314ad90890b1457b349ca3a90ac63614ab1888bd29e5e9305794b3d21d214781e50e90a3c21ca59d9ee22244a556890c9c2450f43a9455e8221cf713608871e5212c4489cb31121a3c9c4396290c7596ab))))
(br 87
(br 147
(br 133
(br 101
(k 6 10 0x274950e9369128712223c9153874a3ca32b89143a9453891c8466a4251d4d032b89143889149729b5153ba643a89d80aae405462544e93259112e59086721d22ab)
(k 7 11 0x43a8c23ca39c952a508528c74946919c8a3969ca28ce92b642930a91e64a51aac36a1e1126721ea574939223572229cc3c1dcce4bd43214c8892033f1154c9567751b3487896a46360f248ce420ed28787cc95232f122494f321479214043991e3bc3c92a45320d63ca45150f3215685695d1b2021e4af3954c8a9017c8f99c9dd46bd))
(k 7 12 0x2ec5d92280c6cad12180a642644cb2e462edf23a52f7d84c9f2bb047be5773b11228636d1431a454acb81a1c97a468e866cfcf919b23808ad3a44e67e2b61b2f7d8ad23c668cd3a569369231b1f68d8e55a4da3a4ad3ec62c6d223ee432f81a4c808a0a3a26321a9a77033e64a4dd1307966a42afa7725404f94c9462c466962224792656936892a2741475222635390c0d96ab))
(br 135
(br 85
(k 6 8 0x1250478ef2566a64122eb9ca2a2730b66a8c448bb919138a89908f3c9374cc5421cf24cc8d9afd11d2a685b362a3354ae9)
(br 79
(k 7 10 0x4c97b1515a90c8c17afd3a59ab30cd4494a4bd23335671b089aa7378a8285facd264a9ba566bb0b39b8b34dc4dd671d97bec3a4a3598a3294519d2b311252892d656757059d650a749333766c2c495322654625e854380eea348ce43c93256c54254b11e4ce28c9c9e4ee2cca1a8e7743a157aeb)
(k 7 12 0x13ab117afd27280a641134caee0611d4caec26bed6615b9ca15d60995dbf646871d2519254b496ce51928d9a2cc495668f28d0e18c4294687589254e5214bc9ba5e8726e3a4a35393743c749294721d2a9b897a72a526f1548d4e3b85395e7ecd4c89109521e72850ee990913b90ea3139429461f4774cb357b0b)))
(br 133
(k 7 12 0xeb2cc4496624a4ace5d69f0b34fa262f49927dd67715a0e69f428cd4bd1b4c8599ad464787288990a645199a728cd96a9596048aac99989b44c97a89156494954fbac4c866af49992accce3f4e910aa31fb132464c5122f4995989975c94368cd449d6953bd1c27eb224c4c5fa9f97866a643b926910933ae727eab42f49998a7e362cd134749ca5a7ecc42b4999c9397ebacce1ca7327d9737)
(k 7 10 0x4bc2431146e6e97a7c7d8ad8d92e3a4505228e86d14a8ea444ac868ecb55c0c19d623ad32658978912b923338e956cdc9749891ac4669d42ba4466996335233ae8e23ccb4bc755654d2f48c4deaa0c697a3c6c2ce5efb2728a92e12a1f5329766aac1dc19c7742d1d7aeb0899b889a384e92aab4bb2d3efd))))
(br 83
(br 135
(br 96
(k 6 9 0x9b3accd19a75a468e8cd1764dc0e5e8710a8e9257599b0b22e0b68f284cd10a8aa3ae985a943a4a18e88ec0d222b53615b397590344ce95289912247d1d9aab)
(k 7 11 0x27e919d6990eb43a8c246eb4391950a1444ccd9191d1331315625e8bc0d32cd8aaec368e952874a8443c0d2210b0b10ab1091285fa42dd229f0b42a7c5da16871fa2749174aad9a0cda9a14ab09913285928991be3627a2664b4788c2dd6b3))
(br 96
(k 7 10 0x2ae8195593a1c7ca167f1034893675925123552d30b669bc1d43a65a85489011d2ad4d8909d49ea1442be5d64744e51d74879216630b0deaac059a93065a763a2b53642d2d0df270e9aa9553a4df03488f975892a4423acb48c040df25489330b66aac25291668691573f749391b5572721be361bd96919789ca1ccd142b4ba616284658cba78fe4ad0b32e5e87081a2b3baa91550ba5f2a5)
(k 7 12 0x1214541313caacbe91122a53ac2b4eb3c8a513eeb42829597550e590a843393f311cb0327e23427e4a49d3f4e6aa896593f27d0b0166ac422a8710e7f28621c92a2acd9889121c988878ab36aa6f4c8cd24266c8c97808515394553265a1c40d3225a9f65a45f2bb0a3488b12721fe2ae95289f1f29910b1128dd628c4291550ba5010ab74c0d9ab3)))
(br 79
(br 139
(br 102
(k 6 11 0x24244c958ca362c48918a959c91f262c529e8c8d253d12b392a8c3ad621eceb263155ea64494a159ba428e62908a348562cb17a25c7b2ce22224bd10ab3518bd12144ac59701)
(br 117
(k 7 12 0x274ad13a445492b49d8aa8c8c92d4e48709ebe65ab1388a12952f0f946672b106f1dc52984651625f9ca8e9221c4ca8e4a8524a1114953a90a64ad3991f4c451a4672274389391f7493e4c2a3149494954c95a3ec87519e62a26286a4af94544c9622ca9299457e1a3ea62797cce414f94c6d117d89ec451b495f32d42af43c843ce52206543ce498cb50a0fa9890d9ca1562cb)
(k 6 10 0x115394852f4bb10af90bd4288558896a2b0b0bea4bed4674851af44eac596a50a12744b5d291599762747ca45971d0972ed9610acb9684bc064313)))
(br 102
(k 7 11 0x2944ae22133190779ec46b69b84ca264ab110e10f11429255193726e92d654f74acc4450a0fb195188929f153ad32bd0ee10eb3518b11478c91ab3428eb10b1b0eb2cd4647c957a0591850a46a8ab3042a1d625ebae2301043c8d6221d155d842d133b9ec43c8c438509ec679bc557a3154909ba9a167724a48e02a4a1c43956113495ecdd66fd)
(k 7 10 0xa522abb24aa485192d74a4a91a390b394fd2747e8a174a466eb30bb246bd7ec4c4884cac50a24480a168e11521532a33b8e524444519494992174997a150e244519329d0571dc9948ce443c549c880ac4a3968952c479338952724ca8c793b95729347292a2a72652727943a157aeb)))
(k 0 0 0x0))))))))))
(br 135
(br 102
(br 85
(br 96
(br 115
(br 156
(k 6 8 0x4748aaa43890ec51155487d1c53b3526a09d9ac968611f272e656ff074cad4347cfe45c4198b2b4394f0b)
(k 7 13 0x2351111a62a429912b47e22a915246d24496165498a4752546ba454a921c47d245d24455712e0bccf2b47c3b90f430874d63a21e5307bd8c490a529a9434d447b164a48488a5a90a4a8d49c90a2aa93160625b110c73515221d8a0c67d1d4819aca60e4751518a8ac85351431ad7274c96174f129aa83b942a98a84cc85296284088d94c1e6a5d))
(br 75
(br 87
(k 5 7 0x7524e2e5fa4d98a811fa4c89928275549f45498a3b937116a60eaa931449e6f539c93f18e4679)
(k 7 11 0x1947fa4e8d1023c8ca1551b6523b3909a91b23839134dde657d352b24de3a9b44cb2aa69c9e7273bcb44a6a67e97b7983c8eaa91e7272528eb14fd269272b2bba3a474f34d94993d9449c9b8ece4ef1f12313b53839e61563e1e5361e4a09d55227b237e87d5051d629012e43e8aa32d943e85ca04792f8b9328b74f0b932c8d1b11))
(br 87
(k 6 8 0x548a9314eea50f22825d3e87740a6c3f463618c55288095c494da3cd05528f1293a4fa4790e454e941a843f6ae2269b9f62a524a1d54478eeff8e83e95c5099e1699)
(k 7 12 0x2748d26e2369253e4b032f44694951e6ea127249606508ab99d7a3a43a51b4924a4952d88a3a9a8598b75394d3c8e98644493af6a7390712dc8e0e8f11e3f8593a53a11f034c84889d26496a529118c0c4e9327710b20c7b4eaf4859faa1a384ec444793abd0fd3ca8586a7))))
(br 116
(br 87
(k 6 9 0x9d2a4136823eb1413933944f23f50295096b9e3209573cb622948a1254c58ec1c4f93373a521424cbf63a0514a8a340ce6171509cd0d02a5)
(br 98
(k 6 9 0x2064fc53d2b2d83a3c3b8ce12a4687f40c1e5a9f0fe222a3cb52983b9c296ff9f9414a5630be89cfe3e53d638892908f95d8ca78ef3f253077387d29e8991d7da54484b23ca365a97)
(k 7 10 0x8735c88a5b193f48ca1619ca37e88f3f87ea1679121496169d918aac660e1399f9fc2728192a329d52af452832a7d424b88f25c7525a8d5490311a32cb5220ee7f10b3f91d4852d4951aa70ced723a928819689b88a5d3ab3)))
(br 121
(br 75
(k 7 10 0x9299c4951354cfc92932e50b254871234a95989ca4a9b44c9cc9cef2d166129b4d8c791660f32554cb454cfc9a4d4fd0b1476f699a6d2744cef1f052525bdaa6c6166a96185b66e1e69292da42ce7a92d6d234d9374944e57bb4c7e4f11)
(k 7 10 0x166a127e52542495215e9252f43bcb45e87b8ed249f9524aa922ce5b2904a872dee93273b8a959c460e8f0a93b85097a67918859fa91091143299ba927f599492931d06299d42146c596ca4518873f88730d523952d62c460e9f))
(br 126
(br 87
(k 7 13 0xa3a83254744c8bb194e41e47d5489bd4d3e27f531539388192a3a58d6e7254c812c4a9478754ca5c4e6a62863a49492c641eab739a3c1c13e95284f22049f5c91109592a4f414d424b41229412ea3d524dd352ab1d04bd4e6e9f42d331509299d114041f49b23d6247d2b393c8446a69527d7223d521f49ec453323)
(br 159
(k 6 13 0x14724aff0de314b3a5c741193e8f25f2ccce6b9394652e27228d3e5f44cd73bc7c5491da485d26e59a7e32a114f030496c638a3cac9fe6ba5417d3e505ae913389f5193927cfebd)
(k 7 11 0x264a32228a83d235723fca147d118c8488b94fd4c2a4a1a4a322a682284bd4fc56c6670671ed539c93e216a0b5c7fa3c9f5e88f142a7618a10439caf42854e5b91843a7c772849aaf49a9fc9ca6a9196d038387731430e223ba7d2e79)))
(br 131
(br 148
(k 7 13 0x26a2866e9cd4c62d1c8f8bb28c671fc61aa4c55087f5ea061fcc51464573cfca7a3217297204a10ba8d152959a8971fc8ca44a94789f18b471139ab9d472d1533f98a29430a544aa8473aa51e27c8cb9d32af)
(br 136
(k 7 11 0x72cdc456da4766e1ca152a18ad4cb29cb2393d241e543316663164611e1e4e225d3b530c72393d142748d1e6a6464992a459a744c87b54b946b91e79998c59bc94127a99ce511953a2a7272a4c5578710714ac9ca93c8a53163339123a296b49c9cd7e9e1722e52ae715227cf3231523c87f389475fa1825c675ca34c512a52ab31915958aa68f2d)
(br 140
(k 7 12 0x27497ac9c457a6452cb65884eb5c75a3cafa988f2bd8607b99975a1d65137397454dd73906195e611e6ea9291f7585d496264ca7c508a9ce55e1439c94338d7e5a4e49ca463e25a31673430e2adcfdcf1d25a4b64a2851f0e32d39e3a49473cd62621c9ca3c4d525aba655f47)
(k 7 11 0x102491525d1c457a644b5520b657aa6461ca8d23e799ac944688d494713c83c91e50a9c2847993c55331d25a628af316462bc2047a28a7447a3e629e66a2bc739e52d8a87725a9a98c8fa5a2bea650dce7f0a19e63e0eea3d0c2dc8e5a739c4c58ece4234a9969390e254cb64701))))
(br 136
(br 81
(k 5 7 0xa9314549f645d8b5b12d629031dd5ea51522e53985c542c5ae4654325a8fc2d3eeb)
(k 7 13 0x24a728e562d6c1dd5ea513d4955f231ae4b94eeb23a4f9ce85c545c8f23ec9f39d523ac75a8e28e96bad2380a9ce709b3cb5e8625cd712efb0d727e86eb8c87f2329ea4aeb1ca2c867a3a9ce704a96e4653c1fd0dd6d7859ec759474b4774b9151dd5e22a992a42a62a759760625c4a99c3fb9491abc48cca7292a790b37292357aa6028f))
(k 7 13 0x1325498a589176b9dc8aa7eaf25a57c044b51f75915738a54555f0b0b1339ca2c4f24ad15294797387f19c588fe795e8b10c691a54a52a55e48c77119968da3f8cebd14a918a99fabe02058d24f2504af54976062c43b93f1f25662a2a314f24ea7e85b9c486860a5a19dc73a3dfeaf08f5393f7395f034c8bd2bc50dcf0311f759ce2645c9331557c2d4725)))))))
(br 97
(br 121
(k 7 12 0x5494287142529663ec252ef50aee0e8f0ce528675991125288a8494a228d83a7c274b12a4a5152b39685da749f2a447a944e9522a51ab388b1ca489b9ca521367dc9cfd58937494565294e66a7ec6c9c9fafb0b2525372932544a6d6627f214a460d243ec4454e4f2d1367ea857616cfb0e62d9f6504c14dc7c3d9824aa848fa6e1ecc13969292c455297)
(br 96
(br 148
(k 6 8 0x294a114e20e6350cd429dd628577271669b14229dce234890d27d12b73a3e754baa45494a4d88f53942ef)
(br 94
(k 5 9 0x1ce9d294af11e167419653a4295539d1222a893ca9c8aa2290ab229c831365da3c33a1e92a1)
(k 7 13 0x790a726cfe49506a94045393626d2f39054966970ca3ca9e2225d0a292970ca52a9d4210a9757877a6aa72a5ce14e4ba844babce714e4b95f0111e16ce72854e578bb4bd244b8b34295e73ce6be63059a5e3e7390b23c282a95989ec6cc697579d425d662248896c8539d4e2168925d5e20c85a9c90bbd495086912d539de5b216af39c505498aa855287)))
(br 126
(k 6 9 0x2bc8d95e970a18a8a4a860e2851b599072cc975798c8f8792a55e751662a4a4a84ce12eb114988aa4a09158c907a4a84f21670b166fb57a1c11e692725941833c65422bc83a7c3da4e88a9cf2bd)
(br 131
(br 61
(k 7 11 0x13514e790a973c6c5ad1199a862168f2d08ca729aaa4a7739d424a42c6442cd56222a92c44bd9629acb552599de87097214ef529111cc8510b353bd424449a92aa139d532909ca74a7252a19a85da9e3213a53aeddebd)
(br 71
(k 6 10 0x4b23294a340c71526abda489522a5ed2632fb15e9489f4384948e93c64418f2713bd7abb13a29335444a4a7f293485996253a5f190f2468c7110c66291b2942949464a4ca542eb)
(k 7 11 0x62ce4318874698b111422ee4e285de2cca7468b327caf62ca41e46118c4194e8dac89721df621c31a729729c12e7d286b29f5d95311aa71064a94a54cc64953550d1a9f75c644648d2929aa8e88911a9bac51e32119a3cb622fb13abb4b86f21c75acd4e71)))
(k 7 10 0xeb1d657a1c2aeeb429ce57ca4738f64d8795daf429cfb9c8971662aea775c2e32949391425797b192525797b0147c6c59847a5dd631c8f7d8b3858eb27275966fb1d67da3c539625992b3ace55488aaa5f67b4384692ea906952a3e5227ca714a7da3d7b11)))))
(br 79
(br 89
(br 80
(k 6 9 0x889d30b135838bb0ce9b7983d9948517a9799cf37ed2488a0e15f0b7490b2f5fa46d0b11b33a6c5250abb79cdc295d2237174a50aa7)
(k 7 11 0x7488da0e912c50b1912583b149f95e8dbf446dfaf31253990122f2551892cb549798c5748758e68f0fe39ba4ee0e6295254eba44e86939a3c3088745c9ea9292bccd2a388888c5d0721c41e52196b291101af92d629633fc889fa18d0b8d892bae0f598c96443a4a396224b492bae0e292bb79901465174a4f38d9a49692d26c738dba50a8d))
(br 93
(br 75
(k 6 10 0x75c1cfd3cce91d22ea9ac64fa46d8a850a318a91a160e748ef0fa74c4de72d1153e9194a9d262c441f4e93150a1fa2af538c9f532af0c5465234460e46dfa0fa96c4de6a1)
(k 7 11 0x4a5e72d13214f2d21a145253b112528c842c1e5a1729d88bac4d5193bcf68a8872651175849485a4a345263aef0f33b8951e6771ac8fa4cd43d9325650a0c6852643baf65f1912d50d1a255258cc460e791199fa2a758eb232bd1353d94542ca489bcc4297a4c9293d87379cde0ea1))
(br 87
(k 6 11 0x252e9133071fa2644c9ac831194e98ca323294b9d2383c6c918998aa6c428794c8e91423ca64a38a8e9264285329b13774a0c41a8d1220c5ea8d4b0b)
(k 7 13 0x4c911264fd509cc4d8a1444f626511759e4284f639a140f31139cf639d32b911b3a4e610a5914a8f0fee9419113a48abf43d9fd4246d0b088d8e1648d0b2e5117e9ec44616eb3caf44a60e799d210b3165ab1428136a92e4f2fd1723cc2e3e42c3ca6c1fa859e572549ed150f7072945487b5c98a97888465254cae5cec7))))
(br 94
(br 87
(k 7 10 0x18259aec7ea325291246566fb0633f57626cfd37c8c2543ea648f5d84bdd3197dbfc3994617c74a24f221452a8cc118252ba5070b077ca5198d8993048c88392ba44e50619495a19193e92574a8e1648c205464cc5536e7)
(br 83
(br 115
(k 6 10 0x236465352c6a7c2c898c1a7bbcf6123a1a5e8da15365b2163a5073bcf64d9fc478998d89b24b0b749cc77936464ef52c94a731b8387b24b1530616a3)
(k 7 10 0x9d2565d936c11ae9a889215fa4d9ec41e4e4d85923dde5a5414e4e97ec8c8ca4a7e9d2ff1fa4c8999c888da4c14e4b226475c6dae14b3d0ce60c95d30b2563f4f68b8ef3f646304e93f5fe26490ba4454a54c9d31985a845d8c64bc3be465b12f83aeceb4388a9825b3ac9291997aedfe18275a0c3ad06871d26098e1641d3546444646fd14191bbc455251d319446c61fb354e511a791175c2cf679))
(k 6 9 0xfea585a0ce7222749faa1041cbd3a21cf313a60bfd1e11e50bcdde2328326c48cde438f69d1fe3da85aebb1071951e1fa4dca574b5d42b3)))
(br 88
(br 121
(k 7 10 0x8f09b9291d1372d13725af9257ea5c494ef47849e22854948987952438ce64f2d4baec9c93225c7b928e5216420a946acc9c94a0b72554a3c62a1693a8c548fb93a5e5a1253da3c494938f74947c1c46a942a51ab31527e8bb93a5e22c7)
(br 76
(k 7 11 0x90a2292c8c88bac839d695935464f68b9cea30aa21c9742aec90a223163221ce79590308342a4a72c44f6c710b10a92b9eae232fd177257fabc46d1a3c8738a4c8e861ed1e6bc94aa22290a323f53f48e7aa10f64f52585b5d0a1ff2512f50c8492c45caa7)
(br 139
(k 7 12 0xf29b166c70f21caa946a9c8ca5c274a15988caccac8c59cc6d2e2cc469de7b53a14808711f74927a25e8b01236759193da9e2201e4b25496cf6a70d640cf6c70592d92eb31664baee4a8f232809018d8339530325ce7928a2a7a2e519c194e6f0975d93d4b5f65153d7598a25cebb5a1c4952d8c9ee2235c9f8871ee5a9739e72a3)
(br 67
(k 7 12 0x26c6395ea5176b315e80c8c294975797625d665389b39cb33ac93c8d1e0f34348c638509cd4f0b3dc44246a73c8ce11f2325d5efd1f65396610b2d10a9d5dc1c2228d549213f441c9496c051235c9695e839c9ce1071911d969cab33ac809fa20ce792a2441ce616a3)
(k 6 8 0x73c1c579255392e1ce831ce3229c979ca149c939139496171973a8c8d8852be0e284af7ea1611e53c1dce29c9741c5793939d2e8514e73a3ebe63)))))
(br 82
(br 87
(k 6 10 0x4b59906fb0d6628809de6b43c8c3a4d6272c12868cba5f6ff127314ef35a36e7125748519c84f6beac9cd398c883608830e941b9c224e941a1d46495111cf3913973c64888738ca85330b)
(k 7 12 0x25aa31392b2a124ae98584c9d250c2cef3d8593a4974db041033dc944ec4440e4a88a8c07b7dc462e13a8dc44358f72d79a5c9ca321ec8f88b9d52c70e54b465439112230b22210f0b96bcd8e24a8390b888a735dd2632467fca44a6364a46ba8c7fa068f92903525d2194a73a4630b2549ee23171070b216553119691172a1c438a5c9488ca43d9534963bcd1a07f74b5c46dd24a442ce71942a9d42b3))
(br 76
(br 87
(k 7 10 0x1f4f2bb0c64e5fa1ac83aed0f230d6474737d9592ae7d23c74a4a7e9a447c741e67291cbd76ff27e609554662a0a792a23233049a93f3bca19de73153c92123335222e52469526b1550c2c839de46636464ef359154d921222256433d22b190c1a1c9616e7)
(br 93
(k 7 11 0x92a746b9193c8d746a9c8c8f229d1b5714e8398e958fd3d8792764625d158b84964e9779c4449d435388d22a792e8454c1a1a9e2e29dff0318a8a9074be3245495888ff3cc79cdc79c867e12a8f246a725e3612e7d07b4b94e8511e4bb1582a1)
(k 7 10 0xeb28c9722e465ceb9075274f623d1a26c7b3c888bcd2e455ce2227b1e6859cea31234692373a6d72c71033d8798583da1646c0c1af2546c448da8a4649b0559cc2c2ad0c85b5e4ae75c88f5543da5c10a7ba488f889e42ab15549257792585b9c28dde445217290b1de7b42a8582a7)))
(k 2 3 0x444f6a7))))))))
(br 96
(br 97
(br 67
(br 80
(k 7 9 0x445212428aa24216222150b90d6456511428ea2572f485138aaa48984bcd48579ca40d2ad8a929454fd328338d6a94288ac2c34bf47ea2aa2aa4eb49093a97114a4ca2eaa2ca4ea4a50a1534114b34d2529067a5c462aef)
(br 70
(k 7 11 0xd2a488b948739e4759a49e5d9491e486ca50aad0c226d0a22c9b4bacc44927296ef24a23dca7912e898894f2229a9e48973aac889ce24b1139e4e5d8b3222450fd41eb2654bae43e8c79285b226f37288b14c4598e6b0892e4ea3bd5a5b8f8a5bbc8f98f251dee58886b2cd0a02ad16962cca1cac8b9ac05cea9)
(br 60
(k 7 11 0x4491e9122a5d9155e915739214e63e3acbb47ab48f83f9f52e478938e74b672173418aa45deab17a279432874b8a8bd5d90aa70fa09e5d955152b2e547d5a286a742a6c5155e7394588817622ad1d6aa0aa579cead13685a18750852f936ad8f88506980cd4808ef88b94909de89c54faa9)
(br 50
(k 7 11 0x5ea74af256e7073ae53a3ac5b53888a52e702da24b9a19e6ef558af444f3292fd4bd2c9a8972e68217677abcab29c979484bc7e9313094a455a539112f45cb9d3a09d77a022764a59122b915e114c28955855c9c798af80cd447d115cbf52f59)
(k 7 11 0x94a449d1394a556bd13a1b47d548ef13c4eaed7a2eca95782aaf556739152745991f549d52f41045556915e8ab25c4b9138a9caa93e855b9c36c9489c553a25d0b2d0fa15e739d5522bce7568a92e4445525c96c5c952e74e89b39d0a51)))))
(br 60
(br 144
(k 7 13 0x47ce70bb45527479224b89754abc5389754a1677a844b90a22c514a13aa5c9b548509d48553863a6d5acf19e63942136cf31d520eaa94b9431a4a1a1442a854ef307d20c93a3d5e50841a848f53af43e88f1ce8d928cf23caf29c47b9c46a5caa19e4794ead12e739f62a25c25d1224eef47abc49d1ebd15e779575391ea1272a1b9cea14e4bc45caab)
(br 156
(k 6 9 0x2ac4d91ead15631d365396c1225b538755487155b9c404ef5588ac2ccf5690115277cdc2448f92a2b0b3aabc4d95e5484dd0c85a3d4e8511e2455e5596750d5923d4ebd)
(br 136
(k 6 9 0x22ca12ac31d9e9b06326c8a0faf39ba5c4044dd0e4e928a4c2ca2a3af39ba56a714e509494d8a1216a75ecbc0c74d92e46d14aa2a4ef42d0b3d)
(br 128
(k 5 6 0x11aa90cf549a452d4e4d55249556e728a928ad9a92f48cacc9454cd4eaaf)
(k 7 14 0xbd1cb2d1ce47ce73a9cb1d073a3ead1528fa36be24e5d92e54abce73a844952af39d5623c47a9d7b2528692937978abcde27151ca2b449d1f56d64b99a87507fabca74291a50d1f23d5a42ceb5f08f53af489a9623489acaae4a0aaad15a559ce8d1ce57942758e84bbf426cfe538754bd5c25df61a5426708b578ce2249b53d0c8f94119e6950c4e2b49)))))
(br 137
(k 7 10 0xab93bcc295155489aa2556e714273855942574db3c448a52a5162a435a255652c8529452aa5062a4ef3f452a2d42af1ce2f61a15275294548ef429ed42a705c8f354cb446c1d66b0754b9cfa868a50faa91e6b98f88a9a4a503dcd515549d54297)
(br 144
(k 7 12 0x11a50d249a83ce3e50cd64e2850a2f4ab292a18aa242462b390af29d4246aa423552558a12ad1e0ce93aac45aa59e122ab10a3a90677a855e15283149569528d6389ca968aaadce6b111156e70ea859c88517a73a5a9112e39d568d14e77a865208da4a5c46ab439d2242a9c8a8a725ceaa1348ab14e73a0ca111f284ea9718e4ba35524f)
(k 7 10 0x2a4ab0ce2aca193b3c0a9a4a868e2aca4a864eaf0a941834ab494a9452ae4a946b1c2ad1ae7085569075294226ca16792714254c1d5e2bca925a88a358e08b80d2d2b738a1136c70ad28467aa516e70834894950abc3d8fe1d4e54549caaa59435061418aa248550a9cbb2f)))))
(br 85
(br 116
(br 127
(k 7 11 0x2830d057d04e7a287d1cf4562c84528a54d91a39d8b2914a508c5272a5578c50a59cd0dcf1d09d2948d4d87527491053d06d2504eea51434da36065e8892f43ba955e25623489a190c40c4ece61662965cf25)
(k 7 12 0xfd18a73ca42258a529074351f4dcfb410973890e27448d2e8d4d82350ec5968235224db3c0bec55295f43936978f8a550943139528a1ce50f0b738ad90642e6f1525aa592ec507d6291514647ce616a557c7421aa54691549486a955214192c0d364b5032bc81b9d8a0af92d0447d2d44c74a089796c8dfb13))
(br 137
(br 115
(k 6 8 0x18b250c596a520fa971de879ac1c54828652911f62a629741de7da0a4a4b58a101a58c5579724a5013ec1e6a89)
(br 160
(k 7 14 0xbd40d2d1365c94a172772965a244b9494a5818a92955e6b077778893cd071dd2e45433e2a9ac1c26a97455124d552fd578f35e87e94f77c56067d1fa93976549272a49b23aaf24e3c9527d9a94a2947d2b45295741cfaef8aa843be2a0ee4392e89928a902d9f66a91a5de71f15241d2e8f854a1d421647924e4b52e8908783aa55ec5206244a5948973ac8aa6a7d448af13a468fa52a5d530d)
(br 142
(k 5 7 0x818c596ca43c91a9688abf63e22b073f5423f4f33fd8b49)
(k 7 10 0xaf15e4b483a86527f07d4d87d2bd127721a50a9c819298f88917252c7cc5a487d2965a9724a9692d808f39091f40c12e7d79cb44894a1572dbbcfaa19495c25d034d8cf14a3ea5d5251d237e84bc8c4b4a179ca5de19e2e47d4bc7c3ecb4bd2866a7b12950a0641c5252950a06870fa22e46777783f63e671dc81c1d9e48c2e4799f51291cb44484dca61b0313590886c0c52a8af394c7d2e8d))))
(br 81
(br 117
(k 5 7 0x9c889113476284598b390c5a3c0e16af03891a2358a6715e06cf)
(br 92
(k 6 10 0x445033e94142e3e8710e5064e7711f21e721fcfd8e84508a1155a52ce64e2a6a0a3b034449a91d54e4f1fa7a5c0fe77d051d42cfaaf0a29950e11f77d1449e03353e88707f43ce54ae7)
(br 87
(k 6 10 0xe71df390fa7e90721ce777c543948195417d124cc54fa528a394ba0a258b1d1013f84556c832a822d4c9ab9dde39c915e83b954ef528a1045a987da085d8ea258a0fa62a2c62c0e1727)
(k 7 13 0x1de9740c77a8477af48088f92b9c738ee52d1f3cd520d641aa48fca69e869531534139d0b9ca9414b83a8693c0ca124f1f6791f24f034b90724e8591b2573899528468ba22aad31692206ad31672790ee3948d81a250f1d))))
(br 144
(br 117
(k 6 11 0x127a2994e531423ca724457a667247cbd4464e0eecf10eaf54847b16065505390f039c90322281b3c8197aa73cab42359e2454e28aa94d4c5b5881b3c50a9cf61dc8197654abc48a9e8747)
(br 127
(k 6 11 0x24e54a02a4abcbd40c49e56e70aca829ba485798b4186857a069b4d4c526a7b10e3ba068d9bd5c9b97a3ec43a8692f31410d7598197a3150b5794f51cb3315cf25)
(k 7 11 0x79aa6859fc671125693a144fa24a79c7d031ca9298b1146a5c3cd2e12f2581844d05591df573cd425e94323e2f51f2573a4496a0673886a9c81a22974d91139d0343c74141a1a24aa044c94aa75ac93708f2ace477d5c73d0cfa45485a83254892312f5309749c6b7dd04e7a289b9032a91588a867d21626489a19d444b163aaf)))
(br 67
(br 172
(br 142
(k 6 8 0x514b43a8711fd4a2ea96d3c5d46ae43a8a139d5a39c5d469e4728554e90325cea1666113d0325d1a89)
(k 7 13 0x14139ca09ceef29277a068b9e641d473ce821e4a912e8946847abe16067aa94547a870173c9c47e828b92911b0141e8e49616eb00e33573ce602948770ee57d050b15ae710339d128d92bfc81a22968ff40c3a8ca52c468214b032be161de83cb51f12f1125a3f543aa844a5e4b03468ad24a8d25aa299488a4a96a95ceb9))
(br 158
(k 7 10 0x48ce71ce2bce70b67392581a94e5a7ae41e672296923f4f3a08f3284a3a2e94c0d1a28481abe162e45cd253911ea1c052973c9c2a4a3d047b236065243cce4a985bac889e69482b4aa1fcea629e67223473a06a5395731d)
(br 142
(k 6 9 0x40d112227389b818e71fc9b0fe4dae4a21c4579ce7f26c73b14f3391e729137a198a2e462a26aa2e48a98a89a088fab4738eec53c87393d413fd1a1e54349)
(k 7 10 0xaf3ac79c9cff081c95d64a52b7f9294964e23ea4c55255c914889d647d032aa92891bbe8b115c850d25014345254281ca5fe8d127a4a729aa2a2ccef28619d8aaf92c2c11ab949e6a49e2a49d351455ca4f4192892d1527889272e480bfe52e7))))
(br 60
(br 165
(k 7 12 0x3e94e9b23e455255794e910fa628ea9724e495d61724352557a5c86a4a9b11f8a8a78691f2be4a91a091467903173114b847e4ab93acff3ba3492a2a1fe495d7432854f0b08d244ce2460e0fe759371140ca153883c7c83c0c4dc452e50d0720e859d49cb155f1d23a26b017f846d15255c91d4955ee7)
(k 7 10 0x4bc7c9cc0c25e3e5097b27081a5c7746a1629c8f93981a22978ea6c1d49ca82c52b9ce11e753161631481875316730b8eabc88a4a49511468a72448d3a8a70fa9772ae423cae19e1655d110ea62ce59e1370322250c8f8197a50c2d4eeb))
(k 6 7 0x819432712e42e4e9b1631c52e25ce742e4ea50912b9638e9ce39c81c9e16af103678e51d55e24e8d7387d246a7a3479a952eb9)))))))
(br 103
(br 81
(br 117
(k 5 6 0x1350d32715e2a527349e48d0a15486f12792c7d1a0e290a358b03)
(br 137
(k 6 11 0x9b1ec4c8d2409363dd4ca095250697034ac4d88726d424a4a93e9515262a2068d72894a358a5d0ca47d1a47e4a23495a3e50953579ce7d9a84a4fa8d72840e524da348762a2457a3e5ea070d)
(k 7 10 0x224308f3391fa4dc5423522404a4a0365528c508d3294762a443e906a545892d04a595852c0492a3e80d4cf34dc9c7294a27347628fd3d82fa34af0e241d0646a9447dfa6291687a58a52be362a6e924e4bbcd371d)))
(br 77
(br 70
(k 6 10 0x2269724ec7284a9a2e90a523fe9256501434f22cb21435d285113a49573cd2f1e68711b3cd2f139491349d1d4944ba4f0d74a9435a5a24a968fdaca5e3eb9)
(br 80
(k 6 8 0x49de64bc9392f2126d2474862a1a7797843a432779a0c485d62963a2528ea1c3dc85fe48527475e7370871dc3b9fc9a9ca52a5de713)
(k 7 14 0x1213a4506267483eece578eb0eeaf5e954c50e92bcc64ca14a5978e51d6853d8296731d44c45c9de683152294a4a3e7b8991f1f4850f39ea94d62144e95a5290af34389d2b4c50f68527a92869a4a3ea574a5c628fa3b95a4291529c1dd0aaf4c8a92e4851728122821d5b1515ae528247692c5151524875695e4354e85348139b3a4345889caad1fe21ca775a14f679)))
(br 87
(k 7 11 0x26b0723afb18aeb10620d6316d21206874885119444e2a454853b9e5320a93b90f1320e835083a99c629fafb069474ee31c6d2e6b1061e54e508a19a8a514b390d61f4fb8e9ff1520e2a707a5c9cfe0ea791d31540c977e8e50873c942850fa73a942e4f27554869152751d2a528697a0f272424dc8797bac4894221ce952c758a8b)
(br 83
(k 6 8 0xb687172505fb1349c93bac3acba0d2ff3acf239ca14392712eff74a2c54a3a152a17f88744d7210d4288550aa5d67b)
(k 7 13 0x43a943a51a3d844d25404aca0349359a5fe4a4e93fc91c4c7b4892b1e6959ac7f8fd8e9ed0e5048d21a509ec8d9e65049aa2b7b434f67d03a9ed423e8a11dca4a4a6b34bfd521e72711679a1c4764e2926b7fba446cf335c4d4a11b270f393a947904951b2b358a5235163da1c2641dce79aa4a8d294d64d4473dc4d7297)))))
(br 82
(br 99
(k 6 9 0x8d39c4b52ef31cf2f02ca6cef3d91d79885ce47798a8b1edce2a479ae51a871030f6fb8b89c91b1d8583ee4f2d127a49de3ed73117992724f011724953993c2dcea3)
(k 7 11 0x39d0d0f33f9dea10b64bc2d91f0b8183f9ec8b7390b1fcef50a1c939275e885c9e061e69b137274b90b7391b49d0b50ba4202899ac18d16e97f8519d28b0ea4c9adce0459334997c9c3a932e72725e932a313992a2a49cc65eba61618c8b31441aa445bbc45bfc458c52a5072f1de52cc52a491bbd16e71de2866b284479d28381c2d0eaf))
(br 94
(k 7 12 0x12f42d0e42dceff0f344dde1e42864ee921dfebb0a1978ef7385905597c34e921a215d3134d847aec508f28b079285164bd768726dfe3fc10343d0cf250c2dd6a70bb0fd5dd04458568ee49d4e635d8bb3ad072f43821cfa539254786f21453a273514e69459e5fe10e74a0c4888522a92bfc7d9d2479223ec9d164948aa6a3ec9d46798591b14b454fe23ce993a2c23cb39094674c2dceaf)
(br 76
(br 87
(k 7 11 0xbb284978f29092111675976691432f4750f2309aa2aa126a9ca4a7990892c840f35790d4cd225ca10ea798e8650852e90e35a8435936318a73a88b26c63429e65eff022a5745a3c8526a8a9f4f2484909378ea7ae51574bca793cd424f4ba4c55430b236214404c7270a142a2aef358ef2a4754593d454a1c9616e7)
(k 7 12 0x42e0642dce4d90339c7ea1620d1a25d8a870f62068d85a6e3aa309b4389d1f497a166539d46b91ce4d88d08b46a5d0e11a97216e75c9d6116e725c46854a068d4588d4ba1dfeb31e60f250bfd1e1e71307d508f2ff4b82cc4052559d251aff11d4bc449784bc8f92a35ff0343aec8892f42e064292e23b030ff819d41ed360de3dbac5da1c9b86a14f21e4eb21d4210eb9143130873dbfdcea7))
(k 5 7 0x216a31034388751c74b90977486140c97438a925c2792e875c880a1c92c841229792ba5feb3)))))))
(br 114
(br 97
(br 136
(k 7 11 0x2544e95e429491d679568eb22a759e48d54a1c48ceb3c893abd1eab1625298e21d3a4b92f2c5522c4529623f1d64b8b155abd1e15e6911aa9087758a4aa59e7956c041532307d23552b3438b3153235584d9e48c8ab29cf29d13325f493caa48c9529567bf45488fa6e9718e5392eb1528a5b1ca91629759853d2c2a52a9715a4dd49549e59ef3)
(br 87
(k 5 7 0x3ac75a5c58aac4399e4be9214428cbd524bcfb94ab4a48978c8ab25d52fd)
(br 66
(k 6 9 0xf314e3cd627910e6789bcb4539e5e7591662beb3296362cdfa294b379c648d8a52a4a712f1f14e4bd5de72912e539622528d05122715af99e79568b30a9ac8d2cf7e854b3cb325c8ca95e749)
(k 7 10 0x163250b319e4baa64a33cc70b338a4a972dbcc5c8d2246b9095589a52e0fa4aa5ccf1663cd234b853a347d6796d52fd24a08754c95494852956843acc54b3c8ec65fa27c45952cf0a93f4f62928ca94b9292b1226a938a5de71f))))
(br 92
(br 85
(k 7 9 0x6bc1c495524b8a959bcc4abf46b8a3838a31524b96dfb2d22a15aa714659a5e4a25a928bb411df1d83885c9485cb51d7ec0c22a6ba19ae454d75191951c8ea329983828e92890a9a3c1c33a5c93c8dfaaf)
(k 7 10 0x21c1c632f308785a2e79a8cad15a495468b885c94ad1df072062565afd4385398e1c52e31c9792d25e6b1035bcd2e1fa79a5e3e1fe97a16a71fe978190b24e81cbc7e9fe9757a6422e43a8cfd968839e67e9947920e465fa2327d79a5e3e4bd07119839fa6515a8320e7ea5d5e9f))
(br 89
(br 127
(k 7 12 0x35c4c8ab11a2ae9735a6642264ab1595250a26e9981a350e2a44c8d2aca144392ea0c0d6325057949429528756821d1a10e2da36928523a21e4a86c0ca10a185abd332f162256874be92fd12e49552234974a44851a2c52f494291d149428994bc8542f3)
(br 107
(k 6 10 0x46a6422d525250a3f54287083a5c872a562525014cc8c438855888512f43a2c4456273285330b20e21442a2e5e2971f2929aa154650b3c56a0e21dfa162972a622ab)
(br 117
(k 6 9 0x2bc5891a29d324bc92a350f0b0b183842cbcea2224d60f4711a50cbd0e1468d9492524b0725292d1c9aa4b0b20e3ba2a194a124a8d42cbd329f08792a0e2c622ab)
(k 7 11 0x25e87222cf0c526e967da7c6392e10e695188728d2144828d2e9f235222bccf2ad3a1e688919525fa8728d4208b1c5e646622870cf21ce2a35285592e3ce42890a325d134958851abc85848c7c63c451a2bca7509cc28d431515e42d0e28c87678ab42d4f0315e3ec83c8cf343a5d331d))))
(br 99
(k 6 8 0x26d9e12946c454a4a425e22996bab444549918accb446c448ed254a0993dc8d17125a4a2253c2daeb1019512fd85844a7c569274660e25f277eb3d06af)
(k 7 13 0x4bd4622ea358929091948889426b4c8f297103949ae75a8c4ad0e15b414d88727d425040a32dd05fa8727c81a22994baa59e152630a34488f21552870a344919838ad4ba7c4450a27c75a1d5a51b3d5e21ceb1d66794183b5c21e267594b6ba8c10ef341e263ccfd7f8cf3f507163116b92575aa47e92523afd9688eca60647458b5e229707d548a4a428927a2228958aa51e2524a6068951abd56c5)))))
(br 99
(br 97
(br 115
(k 5 7 0xb34e858a754a10e9d888cf14b3927416d0e33d363daa55b01)
(br 87
(k 6 9 0x852b456d2c7e8b154c6c4a60e8895220d1e2730b2a55a21cb122a67a55fafb10b4795a7e8ad15b0b116fd9187e952758388d8a97dab59e79)
(br 136
(br 66
(k 6 10 0xf2a7079a2907ac94e59a7419f4546cd213d525fa4db3cf2ad16628b0711ab379ac46b9072b226ca7a2b3cf210eb346aa446962a5)
(k 7 11 0x3ccb94845cbf4338798ab453daa467a2a548a2936cf3cab4438875c9254563a25c7912e65ac8b108979a34798ca79a284bbcc97a96cf0833d91556a1cb69d152172fd274a9918b92a62a15a3daa65213a3ed53077989b0f6fd29c26cb3bf4f2ad0f64baa59e9503dac53a1624b9ed52a5))
(br 143
(k 6 10 0x19f354a50b42c6c19f21236a9468cf3cab45295a54845d7d630708399ea49e55a19e4d92e791453c8cf1eeb2875481947b3cb3c568f6875c8cf0f33910e3dae44392ea94a83ca3c8725d62fd)
(br 150
(k 7 10 0x95248ba2a4e30704ba9cb14a94a0fb4b9076154bcc548873cccf4abf42ec54ca52a26cb10871ed1aa919e5892343a7443a55fa12eb10975d9669d10e4b8974aaa44ba95e65b12eac8ac9e53a1e479a3cd75396648d0713653b3c3ee5279a0c1ad6617d4e8d5494a41c35e4a4aca77ea0f5f1fa87097329452327ed64f653bcd6285)
(k 6 8 0x1251e72145497bf444a2a1a5fa651594e96235d5252c64528d22cc831e6a754a348388f35e4a3ce4225d0733dfa79))))))
(br 107
(k 6 9 0xfd8888d1e47ec450a991117ea1c3a4b13d83191143ac44b8ca1ecf29980c8c7d91b9688abee23170afa3e463d88559843c442a64a2165a2a6228d528650a93f69288a3429d363d9e5330b)
(br 142
(br 126
(k 7 11 0x34aec21e22ad2e441c899ca2aaf216319e62bd030554692eb30953391e444f674c8d0eb1032acd724552342e3e48c42d165190e97c56224be0642c4e6467957a6410e995983a4aa4e8f31f0799cc0c4ea3e3ed430f71f3ca6d5a26ca4a068d07b4e93625a81d451a871e44b8358f71f4453e2643c9ed36955c81ccca95272e91f68324e28cadba4e6819e55ecf)
(br 78
(k 7 12 0x10b4cae4a521c74b3c678a5798a319f0714af32d85b74cb47493e0f339858e967c7c3292a3bd0b5697642c4c90eef0f3a2a357221c3dac4a352937111364e5258b9254e6162359f0310b43936494e95989b0f6ef1393d9254b53951c2d72e724639c43a8d4a42d3e39cfb1252949c9951551c2d3246cfb26d9eaf)
(k 7 9 0x16240d5a264cf4d88726462b3d5e31451ae462ac65a7908f10b9ca8d4a4bc4dba5322e426d9ead095569294453951a94c31503db3cee315d22730b27c3a5f6cf8f93924a97a16991463ed5acf818919150da7985a64748f29f0c53ca0606762ba5f6cf578a1a4b030ada18a392c2dce91)))
(br 147
(br 82
(k 7 11 0x15e7390b3921639d0b568b109d58b9c5493d2c5cf0b47c9485a8639c589414e54943c2d1f1110a5688b26dcf2f41c5489d22e223ee5af30fb8b9114e48d67854a1b4b08f92a724e61b5b7384cc942a50e4cc4411f5b73ce6161531142c96bede6a3)
(k 7 11 0xad2e45464639e2a24a83c0c25d1556b9d2214625516fd2171514642c8d439ce9d5c8459372322b0b1114be468ab9d5e9921611efd2664683885923439e6fd08b91a7572b1079a5d52146439ad5a282349ce264e7978439e546a912e4687e9a4f22a4a19e5cead4d89b22c3f53645cbd07116f35c854ab49928c56946839ac518fd4ca2c18cf2214ad2665e40417cf29951a6d5ecf))
(br 92
(br 167
(k 6 9 0x4cac43f5627b2224b5117ea1c4562204ed664a7b81c5c7e9152530713a43bf63e2748aa0ea922afd888fd57a7c549237ebcc0f651c067226cad1eca39289d0a53daa622e7)
(k 7 12 0xa19de9d136779e4678cf3c83cd0cef43aa6227b13e2459e27c88b3cf25889d2449189b67aa50ead1224453a44562991324391113643c0e2e4448f95a21d4aa94f8b3295cea30ef0a5518ef43aa622f304ea7c88ac5324bc88c8d0e445e62344bcf6469e41e4654f8f61e65e46a1d9efd))
(k 6 9 0xb12468710714642a25061fa8941cf29f0fd438c51bdd228c3f4d2ad18ae94189d28c62ba44d95262a143ed0e3ec6b26d3ead1165485f246909a52f4da64f2cf02b49967a6e02295dee7))))))
(br 93
(br 138
(br 97
(k 7 11 0x4e97afd4444e89d24e795e94290a3c21d132332f7e8a94a44e94e549422853f2f8381df2934a549d2a4a11e62285055a7622214915e84a922690fb28aa55e484d70ef2a652af508d70af4de722acbd90bfc2a46397c1cf2ad)
(br 85
(k 7 12 0xef23b4308ed0e6b072826b9fe28703287498ebf48891d56927474ff23ad77e85cd05112231d83d2c2f4af4893228450cfa7917a91568af88c846b9410fa549edfa0ee5c95b414a45e9433583c4c25c9f838ad274a9438ef12d4bc4c5ea5b274888197a551114b93e790f32d275d625ca5bac96a1c07d2dcb43cc452e1f50f4f2229f5c89f87d274ef410f31d45daea32524ea266b85093957bf63ae9)
(br 79
(k 7 10 0x28ce920e7e9d26511344483abcfa41d112648eba53a1a51923ae94a87ea544ca7572970eb22f113a5f62231d0bd264fa74c4c4b4bd9abae0e2f4868bd47c95fe79054c4ceb83a2244dfa1fb1d44dd2a1)
(k 7 11 0x2bc47686474eb44ea3033ca1c57c8c15c7b75a3a24ea34b9df1715e1a4759527b9284dd429544dfa40c9ca32af15e53a865eff0319e50d93887898797583c9fa7b6ba463bc92bacd78b83cc9428bf44c94226f3549cf22848f0fa998ccbdfebd))))
(br 117
(br 131
(k 7 10 0x235194e8a32165a5452d2ea72870a92364a10a50aa6520bd3c9c446a165a2748509d2165a8d10a54a844d549439454c97a7997a7c81855549114d51d3c9454d53a222790f28f0b29a96271968794e48698b254a4254c52c4e32da3aac4b8bd1194aa153e4fd1e29c42a7c97a3c579194e935214f21e48596a1e86c3)
(br 136
(k 6 9 0x12f2333924f21232908ab10a4bd1e8754abc2c4b9494953c8bd13e589a413f01afa867918658c650b2d25e3ed25909190f6b9968ab0a1a7e5efb28696a4e97c068a9d)
(br 146
(k 6 9 0x48d2f439572d132af1866b956bd13a23c43a7c993c88698a795e897a6454d3255a3d5eff03c8794ba662e1524e8f29784ea34629e642997f89712e43ab462a8c48a4254a3d5703)
(k 7 10 0x247014746187955c84428bd1623d9215587b2c51d43c0cf215cbd21c419213cb0d5e40cb12f44b50a5ea7c316061353898a7996aad473910e07943a143c9dc3caf53e21c43b5c4e5212a47943abd5a09d18a795ea06870f25e9429f0de2f50e514bd80b5c6b859e32fb43abd332f))))
(br 131
(br 97
(br 137
(k 6 8 0x4950115e42ca4928aca16329d14e4f89f5087521c94a155ea90a9a094110b478c8d728692fd1192a4fd3bcf612e4f9f4588bd4e952d7314e2284979494bd3f19116778a14fca50b2d)
(br 88
(k 6 8 0x4ea1c4e9fa38a5c1c57a28438af5fa2843caf53a8f13aaf1579c88725ea22f69212f39a79490f3392a68a23caf0f234a5c4b91a4b5253ca1eb285)
(br 151
(k 6 9 0x4b5524ea1c428f2214418f2bd4e9428f14286a7ea70ea23c8b5e8c618d0eaf15e4893a429112151a4dc855084451a8f1595e9c4464a92fa14f29f)
(k 7 13 0x26a48c10e5e9a6925ccd54196857aa4428e32d94d3ca08a90d25cbf66a21e532714257c74548e217b1b2182f4d2fd0319e55e5097a9d0a15395ea99a84b93e632320c69f3caf4548972853f2942888ce4478694b8850e2794fcb5e60a1a56ba9d13abd07956abc173339a8a979cb45792e2a5250e24b553113c92d46a150f59))))
(br 121
(k 6 10 0x8caf477cb412b114e853d192ad2a74cb5231d1194e9492855210aa113ec5042ca5194f9f42a4c54fba65b1309f27622b9)
(br 85
(br 145
(k 6 9 0xf2488fd4b5d31d17a3e9220fa629c4e996c4c96ae450888aa4f2149389d2774e87b0a94a974474ee7144ce996b5c2a5622c532af)
(k 7 10 0x96a5c28c5d1c65a9f24a94a6a1c45d969034b47491a9d8ea1c93a52285038ea4481a2213e389f54396ae43a63a94838a766a47529509254d5295ea222c42ec4d4396b5c5892974838cb496d157240d2d206910e94e93596a22234fd81a1c275320eefd315d2af8e88ca4a9d0af94a4aa923a92a6a57bf62747))
(br 79
(k 7 10 0x6528450ac4779525e9e43f4ca3c94299252e9032a1e5a0877e9948d0ea79a2ae40f246a1d3a10e3e9e62212e2451a4d4f2879684aba5421fa953141953a7ea655f1d1194e8af5248d285fa252a15485e9c47f0ea42aa41c65a3150a8d1222a4fd3ea865e11a9d11a50aa450bf43d9494a50a1e442ca4bd38cb64713)
(k 7 11 0x4c9433f57ad722613b35235af2325a139545631d4e8b11fa995789d3f486aa45798d06274a915e21606990d79c8d70c72796af4f21331d44c4ea5ad72a25d4351a0fd5ea74af12a4893a0f69d12aa958cb44e91d5794528a9d0e942cb49695efd58a5c5789d4b442885a2aa5624e52d5e9e4226405af5142a2223c8596a364687)))))
(br 89
(br 127
(k 7 12 0x13246854a350e069a990e990874ca068d9088ca14438d721d0a8d58c94265ae04cd450a8d43cbc2353e0cb5101da64a9a8a350e465621624f94f2150853c857af31194c84d89f62c84348b19cc650a2bc2bd3e97285222b3194e952e91d25881748792a6497c650346897c6542fd)
(k 6 9 0x97a1c4c87ea15d29f24a889237e9e62bc79ac41948d7ea7e8ab91e6438875387ea1d5e173173cc79a1d621d2f31d2af28457a7488899578e950bf53f1d0bd7e8fd4b50e91a2ed7))
(br 145
(br 126
(k 6 10 0x1132bd1112d80853b0e2211eab57aa45e858a5d3d93a3a7f84a963010954ca5a3fca33d57ce444d562029957825eaa9588ae49c942272ff5e92707b4bc4e5ae9)
(br 121
(k 6 9 0x16290c5c46a1c3fd132e66a44d52226439e4be9f12d3a64e13b114b4a18e84ea42a1242bd7f921144a9081155d32d89a9c26e3a285fe2852d93894a928528474cb62697)
(k 7 9 0x495110a953ab496ae51310a5789797a61abd5a5549d4b48588c9c1e49127455aa51e1e4a92f50a0f2852a49aa4a9d10b214cb5c1e5621e57a2a50157890af4436422347913b5580a665e272852925797a9d11a162d71ecf257aa64a55c7b2c49f09d4d952a113a90af5d2ff)))
(br 75
(br 159
(k 6 10 0xe957a7c53d72578c56b9132e4d711eaf929d2ab0af13e8544cb113257c864a2642c49f42c640fa854fb15d2ff236c30132a13ec8474cb6261228d0fa48a85fe2c4a11139acb586f3)
(br 180
(k 7 12 0x3a425b477eae44d5537ec4c96862ba4fd8992d3f5723f47ecb4969fb116b84e4fd4a9628f1477e98ae957aac4892d5cc5c504e9244b993949284509d32d89bcc57858a1447abc57a764a122a17991909f2c50a2bd3b250993ec85d24e42166f1913a5660613234d655f257ebfc50a2229f2d7e911162fd274255e692a232147894c6d110d24e5621ed0efd0f25088f5892d0d3594abcd0ac3)
(k 7 11 0x2e48703dce4f253c93c35d2ff1fe89bcc35c8f07b4ea664a275d215f397e8ff25ab98b89b44cff2e5e6b10b935e223a474c4c912bed71fab9968243394a9628f1fa62ba55eab2267f9721422aee93cd0aff8c9112bc5ca26f3778ff14674a458a9f)))
(k 6 11 0xa923435ca754cbd322a4b12f5d2ff2267fbcc2e44851eaf35e4a1dde6ab11e79b0c7783bbcc3ba7ca78989f29d7229d8645c8ba842a5429f14274a9dfe13abd45c92aac4c91a50bfdae7b)))))))
(br 117
(br 84
(br 87
(k 6 10 0xc311141ca721d8679088a1d86a110e588506432555a3c09f22cf2509d4455215090149515484f2876188710ea113e405867967ab499)
(k 7 12 0x1114f88a9e40f6978184f9e622ad6790347c254f71111f4b9116ba8d56b909985850cbc8ba8d0e264ad25c4ba8d9e47d03051a5e07251195891fa0c1d56c5162265fe206a8a345092f46899286168b438991628f55acc2c4e24f94210f4509d438f25892a5399e7b8890729c4689d2341568a8a9e62250a1c50b3d5a125444f283a7c27542445073ca1c4691b508a4a2343222a13ca9d0ac3))
(br 78
(br 92
(k 6 9 0x12d133191322655e33e065e867c0e8a28e5b2513e618c327d5a27d464bd331525a19f27a28cf27c4f99e8325c9249495103a18cf93d14679864fc54f311)
(k 7 12 0x11735c9758851a244692e215118bc653e3fc8c9114bcca4ba7d0b1112170390a353222225e0eb155acc12a26d0f1112a43c1d121154fc1c49eb2a2c444f8fe24616a33c9354bc8da5f2109f42d4e6ba0c5794e794caf410a2e92a43c1c2e8974a90f1123688c851249480a4a2bc85909498aab44295393a2b070712168a8a9079388aa7e17113c829d4257c1d112e241ebe2930743a1632c3))
(br 72
(br 156
(k 7 12 0x4f8a7619570728c13e85aaccf5c90b599871f09f5993f46c5994f2d61a1412a975599e6282b50eab59c0c5593225d660878ca169506321e328507943ab58628c4a8ad43b0c56946cf62abc5190b2b4a357838a546bab485a8d560ad6baac9f0c52171556abc2be1662a8cf2bd)
(br 144
(k 6 9 0xaf3caf4ab1153cb3c990795e862af4af4c8cf0f2bd2655b2f0ad2bd862246b95e42cc5519e57a12f42e06b32bcbd4cc948f93e254856187342c85a15255e8cf2658b1b)
(k 7 9 0xc32ac619014650b1b19e5e9194289f45cbd33e363150b564b92171992a8c2155e2156625eb32f53e12a710bd38d1d56252a3a54586ba10f1942cbd87070af2865e41c618852655f2f8c84f8bd17313559870717233d7aa30cf1fd7a206ab19e2b8f6bd5cab68315)))
(br 66
(k 7 12 0x31443896a0e874f919237173fd62b30875994a44562c322e45c990d797a168725a2c4998c92d133194b9192651a9f59885a9d7a1e423642c567a8c58834a54b14b9322f44fab461a54993c89f24a2f65eff33c7db0cfe27c518d797b3d36132ff1429f0874a8fe54cff31b0e324844a8a1338b35390ec308ad243ece429e868f9af213caf61633c8ca52c32f43fd86588795ec84254976188758ce58aaf)
(br 60
(br 87
(k 7 12 0x2c672c31566790e2f616314cf21c5ec2e06a317a33cc327d5a28e6797aa319e5e93ead2642f5462f55a619c8ab2b4994b84bd5a26616bd0ab5195ac581c84216ab25e85af5464d50b4c87f88718d3e85af4cf26a85b0d5b15)
(k 7 11 0x4760640d3283b1462ac44d91a0e2ab83ae42ad722accf62ab41ae4b856d051135c9f8aaad721259686b92a4c9dc4bc0e72ab33d8a50d2d21739071a19079aa171512585a9c4865e889152567262b3d7aa3))
(k 7 10 0x314b12644a942558ab194a125d32af22e859622657a2f4cf0a0a24b19caad8aa30955c92125586294991ae4c93e35c9f55ae42547d42e5a5399ebd5184655685a8c559422aca14bd364be3285a644a8ab33c50cbc5ec2d462853913eb9569855f15))))))
(br 87
(br 126
(br 85
(br 116
(k 5 7 0x28e44af4a09257f8a384bcb68289a28b12041ea24409123ca5e3ac5)
(br 81
(k 6 10 0x11f0968f232a258b1d2a662b5c89a3a282774499e28a92d04a9c760f031116296218b1d2741f4c51be72458388967c9c488a48519cc749c91d83a4f5342d7315)
(k 7 12 0x61aa45ca5c5c8504faa962cf449c9aaa4fa5098a5cc4c24f5327d1d8c89cb14f254893ce448cf25712248d371d12e8aa7d7295272548276a727139a3c0ca98384ace44aae4a99184091d3cb152eb101f552c59e9152a4939fe618c58ea7aacce43c953234a88909cc74f25149cc7512c50499c952950f24485f549f5628f0858cf2740c8ea164fc552a1b4891f56299)))
(br 103
(k 7 11 0x4a94610abd748e94b86b88574af4a08a0c9cd28eb14c33ca2c112524d2859785690b2f749535192e1a435e86752649f3ca6c4f9868e9354284a94ec3548c31ac952821ad3e61c4ce94bc6c488874a82165aa0a6a8709b214f20ca8543cbc1068597ba68a2a62b6829508342cbdae2b450d37c1aa661a5421e072f09762ba63afb)
(br 97
(k 6 11 0x214a943c8cb30952c51e971474397b0712e2849743dac3c859c650a48cb30eb075489d11942a5431ac52f1b09f9e83394f3d9fa2a525670b12f254ea14997c1d275e88ea6a97c1d152cd0efb)
(k 7 12 0x22a952166512343a5c10aa1978650fa8ea8616b309918e1621492a328f265fe25d0721645c8d0eb1112464fb8384a9d47da1d2e0f31525c8a84e9ad2e995c88a9d2991d24399443a9274a849759a7c1668710a6ba4e6f97a1622a0e9a2ab28544a7c0ce5923e2aff0b19c8595cc8c34972449d30b41889139838fb8aa7c44a2aff0b144d1723272919128ac2cf2bd))))
(br 85
(k 6 10 0x4ba7e8ac948a91592a6462a4a5299e42ce78aa8c0b14ed4e4e2e54b2c48f265de5498b0720e24a96aa58ae9)
(k 7 10 0x939528b0fe54bec4d8bd56854a2c9b4c852c9c48ca44dc945ec85d2ff18a24ebd1215eb151618c9912d749662272f8aaf536e708f2b4a33a54a494929218eacc8e973154c9391fe2964f25242e924a889273fe7274a0c3a5128a9e57b0b24e54848ab4a36290718ca931454a641e64e62a8d1618b2f26497a3aad10e21e5e4bcc58ec1df6cf)))
(br 126
(br 81
(br 107
(k 6 9 0x142b323e9688aa7f1f4b63a8885492d44d044b93f4c92d2733f44c758aab1114c9414455647ca48999aa1566cf)
(k 7 10 0x8f83af426c8b4395618a8b26d7acf0e925c3ca5a8933d8a12ef333c3292e40d1a50a1d671d09725a50a1c5494155b3d8a1418aa1ca71d221cf2cf5ec4c4c83d9e685a9d7a2f4974f83ea2645489939dc9a9398aa1c44cee21e2a10f1f226bd83a7c1e5192273f8f81e6731d8195324f479692788a5d56b9))
(br 97
(br 66
(k 6 10 0x89ab28b3ee0e9f22a83966d7149508f279a9c59891967115089b17c7b28b1127288a9315159459f7073ca1c21d665389529c9ec4426c9f22e8a4b535acd24f2cf)
(k 7 12 0x79a344b9146792e9531419e91a1d3a3cd1a4d44d54e8d1f48a25cd74a8cf25c91a1d8a5b1074f85b12a8b6788d2adae22c5b25a1ed168ca344d5724d4cfac9e50e2267d2541e69225632714bc7c2b47d3ca5e1e66ba5c5592ecf4a8b333c2c4ce9762c44558ea4f83d9d4955383dc5497c1cb34388718a1eceb13111a7a552ea1))
(k 7 10 0x1a410f416b91b89a5d9e0a1a0c4c8cbfc8888f22c6725a97a0b5d56c514211a7729c974e88725c4650a8d2851610e8d1168db3c22c674387574aadaeb322a79856a6c4a9ec44e2a9f08744d3e44c953da5c8fa061ac8b1ee929a8ac9cc8b1ed2a8d679150f648cce0cf499aa3421ccf25cf61af530cf2ea468d33a5556b9)))
(k 7 10 0x20e4d9fe2269923c2ba16a33a54a28c529feab67b1494a2a90899978ab0d622d0e23d628d9284392f2b18b2109755825c2ca1ea25546c95d2b314a1152b32d4383ea53154962707093a5d2a44473ce54aa35583d9570708d2267b4bab59eb9)))))))))
(br 115
(br 102
(br 129
(br 99
(k 6 10 0x12598a6477a8c1df4d8d92b90a2246c41ba52b8aaa42531b749152263a3a446eab154cabc3bc8f95ac48ea4a0a947cac4cc7622a5)
(br 87
(k 7 10 0xc1089518a3608a526ca942dd3150ab23ce94a93a448a3216e952c9483889304998d86d18aab18a54a9499a8a75888bd2ac609d64347156528b924a11e16890955caaca55190b3158210b1e885cc4a3550ea7914a4aa85331d)
(k 7 12 0x2c9113a9eca31553a9310ab5592a648da4a3a851c55211df1b253072ab253a506bd11149506b123a20c755492b09e51c748ecfc90a4aff8592111594a427514690a0c455254ca45dec11fe314fe5191d4787f13162a3e221fd3f4c4a508f1fcf652b15d251c52d3f0cb433f88f1327f62c760e1651d2444f2166705927cfc8aa4a0cf438ebfc938676295222a92d3c8aa4b6124a5923a3d82ab)))
(br 131
(br 141
(br 87
(k 6 10 0xa69559dc65292521327322c4c98dae26aa68d7194a53f571526b93e48df65cccc2e4f23a5424a5521d49f4a58a4753927ddf452529a8839d84c4e95ea0d1d1329f858409333947494a7ddea3)
(k 7 11 0x589721d2a92e52e4917291048a26bd12244d2eb94fb2c52891548a1378c5123192c494a728faa52e12e45a94b147b0c8c8ef4fe521dcb99c89fab846a3c9f15246cfc27e522c672efa28ef264b908d9fb0d22a70bd2c4a79da3e08d466773f378bd478914e51d7793e27c2653b8cac5aea3))
(br 87
(k 7 12 0x27c4fa64a59399989f3fcd43ec8b1533391e41aae722669faadae4faa411ea925e9da6672276a52769faadae28d3f192ae27d4627c4c94739a9860931475327f08329e7220c9f8ca8e7f0b26627d1dad939a5854e72992329ca8e16ef)
(k 7 10 0x132a7132a307f129524ff3f8e8972760b33b9fa667f11e1073b21cfea39caac4f9195593935d0b13e9fc6516216ef4648ca443be528ca7c8583ed3c85d8dde0e23ed8c4fd233b8cce546bd2327783a67277548a99f8999231904ecf7399faa52ec3)))
(br 127
(br 138
(k 6 10 0x24a7dce55e9907d5483bd173f5391d03f9dcfb9fa67395593711e4cbbc23d52fb1f71d57b04619354657a232a513f48aae4ecb)
(k 7 11 0xa515222d4ae93047488b60c744b91e172a494992a731d60aac0759ca6425c36a9506e98c892a6422d129f94ae91124793750b063aaf0c34654a295622320ea9ca4b1d60aacfecb15e29c18a974caacaf92858d3f4baac0ce1d5174d5484693f3a9229755b0c5e93213e62c4d254491d27d2eaf748b12ac2f5173f65854b0c4ba9c49e569ca3a26a754592eab2269c8a18eabd8321))
(br 125
(br 138
(k 7 9 0x23e361068dd548da9e9dce532c722213f4b93f3fa944fd2e1d4876393b3faa5d2c3132272a3266362646baa44e5330b8890b14a24e9fceeaa8321693c75d2af0a325d5255e4e58c47e733b49cfe25c529fc0eb4927e834b8833faa58624e7f051cfe730b046d06759caa55ec1)
(k 7 10 0xa3304e913f5784288352ce5460975494ac30a58e8bd272a541abdd31904d48358ce546152c307f9f92eab2168eabdd20c54baacc312354b1c26646af88849e8a25c7f62aac62893266168eabd832111e4fcb95186714a33a3c4669a3aa5d8611e6191944532a904ccfc8f41ac42a62224632a5638992a44e69a3ab1463946748932c4a6a947526672106a52f4996bc655f1b))
(br 141
(k 7 11 0x5c9623bc674db2c48c48cc51522dae9f115245214f86d2444666b219f8c1778c145a9c26dde20cb912548b04de22a4c515488b98ecfc989228ebbd4e2f53ea307b2c4a94985cbbd36474915187b2651d1733114a98d8c1e4991ed729b4fb1c31e721625f17a6d18ea58c86d485d2294419213aa4d824652513f8cd5c8c9394662ac724b214c889112529331d1192e4e95e89f91cef52a0c4c48344a7d46af)
(br 147
(k 7 10 0xbe3f93911f33a727f60aac23e98c4532c7092a64e96b84548992a644493250b04254c64c84dc957ae933abc8e9319291d8882397a837491f4c49894a60c9672a323e28cb163851af44d946b913998a2a4d51f60aacfecb)
(k 7 11 0x17dd2ab04d6733f5e91d20c9cc9582a3099628a354b1c2846bc95321333117a559333f748a1a6292a25462ac9915244933391331d60abc262a76089fc64aa8fa98ce48e896cc672c151898c444993e4c84fd5c991f9371573f33ba44fe724fe42abb044f8993a49cc667ea357851abd8f15)))))))
(br 99
(br 129
(br 87
(br 60
(k 6 10 0x4352d09b9cc945bc741d56e5895a0634dadc93628752b42fa45333104ca6e224de3646cb71329b9298af90934283190b3aa4c999288ea4d8ac10c58e862b064288856d149531636cf)
(br 50
(k 7 9 0x524b90915bce42456ee91de28cad304e99d9ac20d6e2458a484e993bec4e54a678ef518a3254b14184494a8ace49c9724499e4cc75271b09cc9496a728ac7531a592d059a8d3a42ce4c1ac89949e430b)
(br 40
(k 7 10 0x4c65e74a6cfb1019393992c2c4a474c9582494a9a28e9968a516274c96731b11196a7242cc560c74214952749e216da20dd21d495a0c842dca9979d21f4a515277d15319c8e94bc5ba173b4c55a3be3b15)
(k 7 11 0xe914674b051514635a444493228e72748552dc49b14e96083a64e859ad222dd0b8ad542958228d3a1aca3489214552b4123a42e022024a9ad232d12774982129749b474a244dd8ac18d844a14c5588914b5214543abec454c12c4c63ac6c968a94b4a0c8512283216089515ae98aced6e49c48b159e83))))
(br 92
(k 7 9 0x1dea325a9c92d25b1d97955147458d867d2d2f92a448b89533e362cccf88aa49692f2b4a38e92f2cc59b3e4a28aef12f53e8af916650cef3db3e229d10e3bd461272f152873a84696f2f10ecf928931de8710e77a8d4ac1)
(br 82
(k 7 12 0xa90a34bd3948952276164ad2d8cb2f8ad44868898a856a8cb19c90d54c6c8e885c050a0cf88c05522dca6a7292a8d232d1114392509b92c7546435251470158a74679de4bccf49885c743898b394781cd1e5690b9cc95150d72721677cc48591b1d43847c94929df311f29cab485c048596e46c7546c1)
(k 7 10 0x10b234b304e5decf4e88d60ab42648d92896a8ce946d5246ce9568e912e60c852f5b92512546acc4a88728e9628a8d97ab42551eaf8a3778518f659cee5eb78ea4424b1d478245331d97952244989e48d568e923a989e43ccbc98bbd6e9b))))
(br 138
(br 133
(k 6 10 0x244ad0ad4a8928cb392b546a515a0efa5a449f2b54627e95a6643310992a52228d5b271220c1a5c4692484659dea39c877a8d331d)
(br 125
(k 7 11 0x33952ad24e619275784cc76360995bc7622950a9608a915257922c12556f2115e2bd062542a4b79dce5225693e26c19532b78ea8c3052d15f4ed4d28d6f274884aadca9093d5506ad4d89da048ea64276911231d4a8218a28356adc5496e4de369f57841abc4749157a543064e0cb3716e83489361452aad13b3d883438ea28aa586e9)
(k 6 11 0x4c8b36091f0ca28c9d5a6589ca949cabc4d90d93ab42ccb72b536438ef8fc765e4ec52c9c32cef8fc75462ccb711d4eabc0b79ba45868e8911236993ab5d2f9)))
(br 144
(k 7 12 0x5490d5b85b95262ce53633c9109d3291127719428b7444ea26c9f16e9162ce55e09d5996247d3f12acf54cac244af07b5496283428a93ace58648c99132cf0e94e98ab32dcc18ebec2dd8a1523056e91938992449c8912668f31132494955b84cc9523275784aa644a932b72cc57b063b0b1325893f5b8264caa3608c18e923182fb028e8f3a8fac193c2d5e12ab73058701)
(br 133
(k 6 10 0xc12a5190995196224a56a8d4b3927229428d4ac15690d48c9c429226082bd8a7910a32d0d4fd1752a8c18aaf42ac673310a52e65a1de9294aa30b9a189d928af629e6721253155e7914a92a8d831d)
(k 7 14 0x56825cc65bac586314e95794b39428e9146b90995694a2be8b0d4889b2c4a5047ab562c30428ea8309b3cc961aaf1624652551ae53a24aa31471160be45b8a928c51ade4e2c44ac744a886a3271254d62b5472752879244951224eab4a94d89b152952c48f93693a8d72214c127e9bce441a6e28c679e61b452462661b270799ca6e93c755e15256b3c7515a41ac454ba454883244cf96a5586fb)))))
(br 96
(br 129
(br 87
(br 144
(k 6 9 0x13244c043bcfb150ab3ed6e859397784ca8339929d45d68e1f525194359313a8bd24d06799c92d19497a7642cb7ac9e6028515220d42488a1122835b9394752623a8928556c5)
(k 7 12 0x89c452910b2a50e3c8266172533ce4899d28324e89c043a64e27a89a0e364ec4ee9674ce449cd701928aa9d43590b43a963b7b13b4392731622116c52b501899132dcef8a8878eccc496164550b077ce62a475433164a79a5841adc8ea4ac59784c56f1516e2161662c95d24951514d35916c589a44378499f48920d6e584458913590f4b77896c051d03ed2e63150999c8835293956c9616a3))
(br 81
(k 6 12 0x77ae40aaad0de8d8e89d0de8d44c1dc471ac8f3a4df2748973251de226b78ec549888321d9e2dd2f262ef101474fa3bcd6cfa5871234ef0ee49cbc9d33b41adcdea5)
(br 91
(k 7 10 0x1bc5f4844c84f9dcbc284ab909d32724a4c62aa525eb923a454316971d3c8a5245d21ec3284ccc4fa2b29192ce51d17542a4a0e64bd2d8b2b90bfc091509ec9e24292cad1d7f9210ce4192e1f48aa8452932c539cac96a2a92a45df13)
(br 85
(k 7 11 0x11526e4addf210671214b69e9762c4c8e92729e8d479de4a52109d9c95b251339cc549391b1d7fa1c1de87aa86712ead27a10f4f33e968d92ae493a3a4752e1fe7790c549de23cefac964ab9fe77d2d0e314ab93c958b699a5e2605b9cc95d2a50cf3fe4a44ca1c752115f2f9fe67c951a17cff23e161fe6799e4e4548aa4b1308f92c85de91)
(k 7 10 0x24e89a44a90e24693a234a93aae44758a4386293e26a5157528f249d1d43a4207ba7ab4a9236a514ac589a5c3d8a52d8ff2e552236b9242ff091988a5455431377827a1c23cb6778a7c95d2a52e4122e99281b9d49190bfe16a718a46850c2c4b86d2464a8d43892a5e875c91d11a62a2b2f122e924a4ad5211b2b858991228d62c85feb3)))))
(br 141
(br 133
(k 6 10 0x3a54a8f17227f1d52a9c8ea7223a7f5c92148adc938379df318a9724e447a44ad11f1d52a8ca18752b6629291549522444ad4e51d9e935263154954623a6324a4fe76a52f5d24f53149642af)
(br 131
(k 7 12 0x27eb733c5392e49ae41fc45d1672569154887f0eab719ec58eabc3e441ce4cb9d82649394d15354957226aad106b73bd5e19e8d2dc5bae45babc4e45ba8759378cfa5a963aa309dc541cca322d9f1d5292933cbd2529acc452cec9a94a24d8b1d578a1116ad1c48d2a586e909ab2d5a234a129cb78e8a928e1aeceb72829da52c50a13a88ba38bd24d5b355791d4a53518c499dd9e2b5df13)
(br 125
(k 6 7 0x1d2a52e428d72b7079a294a25c294fe54ba62ac316e0ad3cd155259c8b2431d6289b9fc9128c94ba62aaf)
(k 7 11 0x2dc50b0caf172658b95396e20c4198c8b57cbc196a52e63e50c56c564aa30a3938cb529271375555a7f61833cfe15a9331cdd5ee912e11a50ab44d4cb56a5d9e1969714a4d493569fd861fc778ef48b3d464542575f618a167cd4ef53877a0c4694297c743ea3a29aa09f62a92a456e20c24c7d8aa4a9118a4d4c550c7424e6a1273511650927152eab55f13))))
(br 81
(k 7 11 0x2173107d579073ed2713b839f685ce54a8303ececab839f647c38aaafb938a5cc513226f9778e91d33129e92877d2e633985a4441d0b439130ab2524cced6f0727693bec56c3cd3e721574b74c2cfa2dc93bec96be44ca7274c2d4b1d14a578a52bc2847d65c4cfe44dde548929253be3f2707d3f9de1fd97137c8a929a74c9df627698a735f1499387998a734b09334a7254d0616ad)
(br 87
(br 125
(k 6 8 0x15a5b0ea569fc42c85a2e72911069ba3a1330b2de73212169c8204be912669fa4e833e885a6693a0d1d5289327e93a66830a54191649cdd5ae9)
(k 7 12 0x24eef1561f5161f63a22d412855b13053a2c9c9e66e1f4ad245de117372ab259789b9df3947642474548d6ad89bfc9da9616d4b4cc286964e4ad459fe6a28a0ea5ba58e9558599d6773908745ab55252c74a97454cc1e5133a6a6915b83e96cad139a0a4456c4ddf070ad4743ccc4fe2a739488918994b4fd5724e91748e926339476430b))
(br 147
(k 7 12 0x5695277a2e962851307f56ba5f21532114a54ba5f6c311e3f85250ead7fb2c55cfa47c26e8babbfcef4395732cfe42cf94887f07fabbe62647642ab0f91f2c31d2a59587d2963a242ab42c2575790bec89be4295f685ba522b7)
(k 7 11 0x11e7794a54b0c3a54a41cff9aaac55a261d2a52460e0d6559ddfe3fc9da95f6b723a3a474c1d86244549df2f0ab2a6724c63b217f91311355bfc7f8ff61aa41f2a52a586ef99a2c7791d838ef7f90730c1567d9c92256bfcf21525b83eaa4f2c30b73bc3e96efb9ca3aff908c323a61c1c5291f1533f61bedd2156659fc55bbc32cfe7796e1dc3e9decf99be456bfe2697))))))
(br 87
(br 144
(k 7 11 0xa14c8496862168e9985842ba552b311b3a68e0a29b1fea7c2c67c9e7233c991332580af42f68e19e799c8989228ecb4a38b19cda51e106bd2add2c50831d68e2160212b4344d25488ff08524a7531673270e94d87555d1cb3a4e1d29b0953e8eaaba3d352e3a4449327510a264c53cce51d0990f339a2a4a0f29b62a466210a4c9d33725e26c7d9bce497c762ab7)
(br 138
(br 91
(k 7 11 0x979d3391d2296793a6723ed0b4ec9356a3a7f09b569392b4f20a952a0c308f2ad74d14276e97d939475573324a24e72253074dd4b4a9292a4868939bc6c508f24aa6e5e05d30aac284c29b8992921731137130c64b56d42cde1f5561f5373b74a44224c222522244418833bd234525f319c8a5112952663aa3)
(k 6 9 0xa3122e920e979d2a90917489951c2c9c94544c9bcec4de76795691b44c4c9452455b2f24a263559793b9ca8d362b4a38594114656ca41f4f251ce5debd))
(br 150
(k 7 11 0xc54949fa5e2145eba64e7f09d92a8c5e85564a9d518795b84e5626529c1fca39caf50a26c274da3e547272dc2a622c574a0c7782954692c9e162a44293a10a792c5534516253c85d6d472788893a8c3eade2701088add2a6293b1d12f9287798a89c1c112835ec6d0a1f259a6c4957a52bbc92c2d4612a554a551c6c4aa731d1568da172512f5854d495365352555c4d6e11394b1489addd291)
(br 84
(k 6 9 0x3c8b119e79a2ce6362aa3cce64f0d0b1938b333c21d162c55674c9c9394a67c6e8b1110e429136292a21e8b29)
(br 78
(k 7 10 0xcf56897995331d11d4c8b93a6aa10ea33a6823cc949384dcbc33d732788824c875cab4a32663a33c55067d55727f3bc7c9d23ca6e4b451110f228eab0d938aa94aa2c36368e90723c3cd2c47ac433ba43f9de4d835a9eb385a8e4b39)
(br 72
(k 7 12 0x4c9b4cf519d213697842b3e362160e7491e27290b33593610f554048e2ac9ba7c944a55a4c8872ce4b1d24e8da5e92ab24c82949b93a4ab774c3423d4a428a1ab5070c58e8b73164a79a58c50c53cc742dca53161a9bc6e5e2cc32d1485202a521725518b727694b15d339)
(k 6 9 0xbd2c48da945e93258d14519d325162c50a388874d1636162749670b929442c499a28b342e4a106b1629945ba4e928973e4cf16e6292636446662f54679)))))))
(k 7 11 0x838e94d9fe5284892e55c4d9ec521a3a62a0ad28ae995c340aa75245d321455feb325e74a422a28dc3474c549ca5e28ce988820cbee986c9d4a1eca2a5a8a91b3e8e94354a7f094c55420a18aa5b2928f213ebbe265140f3279c8852954595c342167212b4d95c84899134bd5a1e673157fadc4e62e33e2614745256520b333d0e51d54a519e0f68728d4b2d0ab8399e04dcbcef3a9ec67ab50e51d1622b9)))))
(br 125
(br 99
(br 87
(br 103
(br 116
(k 6 9 0x9bab51d4648c89512a4cced1f273378ebf456a3a254359953e2441fc969561c6c4e93748848cec4ea6f1d4a84893f370fd2de3a95329331fa4b4955bcdc4fcfd0715)
(k 7 10 0x4555a5b88ecddfa872224751f819414d426e6f1d30c9bcf63613f1f04fc6e6e27e3f3d7e9e44751f818eb4743f90ac38d9192dc8c96e6515a8389da3b375ba0e2a48c8fa36c30834f646eb15a41cec4d5378da3f5923e455399bc75fa95202405fa245821e4835685b8ad2dcf2958f91113f1b22227d1d8da642a4eac1069a0899329113cab48ea0224488a729541ade6f21))
(br 97
(br 65
(k 6 9 0x232fd152a6c6c3a51146d5246c1b4892da514ac556f371fa22ae90dafd3051e1d2a6a443a62a955b84e87ec8d154a9463727054c55d26685b952959488c9527e9155ba54a2454fd334eb07)
(k 7 11 0x2942250a56a74304ad80a447285141d5a051a5c544a5198a9132741d6e0915bc542b429a462b2746c2456e7ec1dd29515a3956256485272ad1198aadcacbf52a2328f3f59a0878aa447e91d2462a9574994246762749f24475ab50e484fd060a3e4f013a93b11d9ca421a4cd20f1d7e9d52a79))
(br 91
(br 65
(k 7 10 0x8aa53330e98a8e51cb153489122a81a563a58cec8e9312763ab06421d63621c4a63a574ad9da544ed220ca96c752ae98acdc46cfd4491d608917c88ebf47cd3444ba62a4548398244915569a4488ad3f4e98a939282fd2baaa98ae94485d1d5831d06b44ac67727)
(k 7 9 0x44d244f9ca4ee3a9514a5c8a541c9dc552b1f1015291520e2b434b962b3b0e51d60e172e5a6c2d2b271323a9f2214c560a6c12a4890ae59d8913948e8f36b42c4e5cb3b8f84389921cca42d3b37a464ea3))
(br 79
(k 6 7 0xe98acdc3cc7c3c8754a4d641c1c265622b441c6c75bf67a2373715b3f90c8c5691f519311948aa63374fdfa0e63f515359d4195fa8aa660f0b)
(k 7 10 0x9088e8e6fd4a88ebf48ea2d9a9920e8d90746ce512a46e0272bf532b11d2568ad2cd3220d1e10656c9d46153112023491549ccd8e85323c8358bf646871071159fa4ea33790e41c72a8c47946875881f4952bbf460c8422ca3909371fb27439948e9fa4c4cd8a8a1947211315199b159f9191398ebf452d3f66c560e454396b273122a3939bd330b)))))
(br 143
(br 92
(br 102
(k 3 3 0x2163950e99)
(br 81
(k 6 8 0xe51cb0b15a42cfd72a1c4c92a1352221c792d63d8fd0f23ece6769772adc7287b7ea2e26b15394fdb58873c9191328a9cab742c43bf4ca9f)
(k 7 11 0x971fa9f23227c4f995facf0634f9111d4e54dadc8aa224544bb956e2dc67454a3a7685b941e4cb597ea1c8ca224c8888658a9ac45672456235556856b0c3395acf19e52511a789975879aca7dfa1ec1ecc38dce52d15a3393efd25b150d63d8f2535394bb956e9505b4e84bab49f13e957e8b70ad98bf5cab1)))
(br 74
(k 7 9 0x8708d75b3c2727ec75ca12eeb4fac414b0b93874c54aca72fd8e89ebf48b93e1e47ea359f2109f328cf27cf33975ab47283ca6cad2724db944da1691938fd39432c563ab70f646c8ac451e395623a4915484fbf41e53e48c6c48a371529a8ab956e1fae91ca54a3447672888cf909e55ac3)
(br 155
(k 7 13 0x794dab4b3294b1026a6d5a7494a1faeb589ec475fa489ca5494a3f4e5588749237e9547ed647ec2d5a870fd245525280fd3d9e5d69711a223213f51b3ca6c8aa1d5acf1822a5d222a8756b0c52921131569e5360ca3cab4e961a7c3952e48848cb4e51cab152872a1c609f28e872d2d21989e53645586b7)
(br 164
(k 7 11 0x166991629d2223367260a948596654846a6d6e6719a06967baccd22a335fac354848467a62fd3ca6c54b0d6e16e873354a750468f2a96188cac43f4f2a975a7c6194a21707588a530d8211a4ca6c4b962c323246a956ee5)
(k 6 10 0x61bf46684f9f475ab4d3411625b93e61cb4529224f9cb191862dc74b0e4e4b462c85d630d9a44529a2a342456e214e5618b1669d64468a7914a4458621d212c5d630d9a33458b0dd22963265)))))
(br 129
(br 103
(k 6 9 0x27a9092a3f50ead2cc8b87ec7490c5d5aeb11e609114750e1cd2aa512e1fa54c450e3f43f51145d0741add2ab9)
(k 7 11 0x4566ead28c9ca1a8f53c5997249d52146bb2b4b3378a90f2ad0f24399abb3f8b32024aab44aa2aa94789521c2b49137a8c88a02cd528a5146cd09ca5aeb4a92d52a3d631724e13b8aa55725284360e7c98228cc18ea44a512a4894a22b1d8d8f27faf8a504dc84872c4a52562f1d08525522528259e460c84e94dc9d1eb7))
(br 136
(br 103
(k 7 12 0x4aadc26efd3cab420d5a132242794aadc254c26093a24255254f2ad8ea6c4a8958aa94485150f2fd5688512e955494ac31fa4550e12ea91365b9531509cc743cd266efd4aae413aad305362b5fa46c959e552121569e519079254f64faa62eeb)
(br 79
(k 7 11 0x6184b58ab16ba149d058c8dae52aa4618c50f24bab43152ea96bc84959478d898a6c1e52e54b5c52cca4aae66efd06bab4a52747a16e54d3e5a35cc32e4cb1525a3c8851e43caa646214fd0f21ac838daa68e233338384b5213ca6d1927a90aa62eeb)
(br 167
(k 7 12 0x21d9aa910f5f0b32a50efd11517656c862e799fc3accd8b88aaa4d28f17219b1b4851a3358a334d77e9bc4851a3accd548f37e8519174bb358ab112d8b8b13344a9464e4a95888d66c5c3f91ef38d92345e2aa51379084ad35298d84a90a8fa1842a0d0710e7f548a97eb0c8a8853149510ac123d362a44ac554a10a4ac844ac5507618a912afd0419532d4ac5572b7)
(k 7 10 0x107087334b12de6efd0eb3353a6088b28d4a5bc544a9465299a75c6c79879c8586254a530d6e8391511a5bc862e42cf32368ac5c4399aa50955c94ab7af9fc7ea0e29490a2ad711b52852c6d62cd19a4a854a554a272a958bae2e8f))))
(br 150
(br 103
(k 5 8 0x79628349e52b1d2cc26aaccde3627e0ea90b73f52ab910e464a92dd2aa5)
(br 79
(k 7 11 0x176186b7378b74ba545db144a9d2791e61368596e953169ae512a438d779bf43f51b4ba0e8a9074698a46c8d52aa4588f34dcac8a974c1d86107acaa4838c5465178d90b18b1b79ac5ae20ebb1198da0e8bac5d685)
(br 159
(k 6 10 0x45c6090109c9726f9db95470b3cc06f51b345191f3b8586f1ed073a62e35de6b113b3a6321628f858246333b42e0e42de6c3)
(br 167
(k 7 11 0x11b41cdeb121c6682dc751e46d4af322a49c5cbf5291faf38d89723c5996249d4a6f83b0c1f3474a4f38d9278a895294911d3294ecf383adc23ca3304f3938e93cc79a8c839d239483519bc294e5254a92d86342a3d621526292a9118a4552a9b2e44a962a50954d8e55296c4c4f94d88728cb152a156f17)
(k 7 11 0xcd304f3216749e63ce4ec315230d2a52adc58866a9479a16b193866a948ca9274ac62e16e16252c658614b1979901162acd2617270cd5289520d4958c5d0a1e6294b1618e92c56f2706bac6165b92748d86395e70713633495528938e2cd58c5ede8f)))))
(br 66
(br 157
(k 7 10 0x72bf44e5fa08f61cfe430b0b328c56b3c56ac448ade4317272609397292711a61cfe430d15a28dca0f956a74c11465bb94a22b4a32dccb150e53ae0e2de4e2dcfe1e6b1083a72d720d6279066a0d629d478a519a6bac42a5fa74b0e7f19)
(br 164
(k 6 10 0x3ccd74042a5fa8d93c2c0c15bc9ccd15258b5e4275c5c394fd6b85894af32dc5895252b0e4e18645d3f0775c6452830d6ee5288c3328c33ac52b5e3315)
(k 7 12 0x79887918a9294799cab113698ade2e12135d6252bcc3cd6245c90bcd46599ec4bb0e7e5f087529275b90b45412b5f9fc65867f0d7203175880f3393956246c5d0e0d62353631a17275b89fc651b2629aa730724213b5f8c9c49ca2a90a329561a3c9b94a1f290c6d1561880aa48da2e8aab5d6cf)))
(br 59
(k 7 10 0x1ec6f1822551ec309bc76423062a255cab711d12a4ec65fa4345bc6451c1dca30451982a5182c318220e9ca55cab78ad7c54966254a3528f3588b1182a52a5873f11d9092113a54ba45ba562acf0e552847c9d860952a58652c9d6e20f1d4649ba32fd13a608a52c5cb2719a3054a30586474c13956f15af8f342c588c15291945552c39f92109d254a59c8a58ec559f49)
(br 114
(k 6 8 0x8aadcf30b78ac1cfd16620f4b107275b907519bc5996e4549bc855a3354a7f0fe30cb14b8974544654a669bd473f)
(k 7 11 0x20f190a93360e60bac5499a0cd85bce7e3a442e7ef32a82a4954cbcce926aa292aad3c8474ad8bd1583210b78e87f0c193a3c47cfe162e47992311e7341a545189b5bb1632fd17233d52146a5a456e0de679542ad043a52265568a50c37eaa452a8c3a6aaad9f8a92b456ba452a8d8315)))))))))
(br 87
(br 126
(br 103
(br 151
(k 7 10 0x7523ac523a9513e45a6a266b74dce43a9012b4d74a8d762aa44467246c45c45ae80a1441cb74988745c0c5692a488913153e2b4459262e49543c745b85943c06064849088b88b5d014299488a3a2dd359c9114291d2160683)
(br 116
(k 6 8 0x1399dc644a937568a99869110741a6ead9dc549b92a4dd3e12ac326e9f9ac6c2dd2a12ab746e6e10691274991494e63e9546e0f1d)
(k 7 12 0x1190629e4919bc742a4854f89f9b9731f1494e5418a91141e464ee3244519187398f89da7281c1c4b6929cc7ca0a929ccde3a4dd1926b1b2229cc7c47d0e0a6792466f1daca5413f2d9b8d71413ccde368c93713e48a563f3d0772029735e7e13e48a563e2831b06927daf110991e4a09a55a4ed416bc54316868d848b14ad2a6955bc766f21)))
(br 107
(k 7 12 0x25e8b045c9cdecd12193af475848686adaae2a5d72f45919484316332f9fa4c8a8335219f93f51cee8220f19a992709533533378e83b9172785aac41ea6858429d4990831e50abd97a7c3ba2249e3a2034f09e49cef5b9084865f4d8d872c8446d124651b42cbe620ee8d93b8ea542b6b39de4f2f8385c8244a9a0a3b3b4ad9c1ac779dc862ab7)
(br 131
(br 151
(k 7 11 0x26aa4d545bd73aea7e56d173928222e92e50e5a4a6229e4ca7679172659cc7c98845899b3c9e732313e0ea4f97c175865d93e9504ec9d7a668a958a0eaa264752542650b6515b43a76c59c8b71669909f7595b93a1dcb1924e2de0652440d264f96f393a8adce4bb1555655d8c96560e93270b92de9303439514e48c877a4c9c4888732c0d331d)
(br 116
(k 7 9 0x2ae3b3723b5324e49d1b9aa3ac30d261861d9c61cfe32454690439c887b1b0d222dcc347d5a132b710619566871063bc9e3b3b27e4e63e21cbd2449a8bd22e82ad0b13796e20c7722d0f399393b2b2a089da4c9e3b0b)
(br 102
(k 6 10 0x4e45181d495aaa2b394cc2c206998e91d9193985a1c58833ce6162e49ba6450972658eaac428834794920d42475194e52ac3)
(br 88
(k 6 8 0x2749ca329521475a629f26a4d646bb2828fa46e513a4e541275ca4ec8cce45bd052a5043cce58b1d)
(k 7 11 0x8fa4ec3034b96333b23e1728b93c2c474a0a3b2343843c755654c8ca4f411399dc756e3aca0a731d4f94910b1911d47e760df2791ce58650421eab3946d1f24e30c619ce77190c32dcf24890e0f2b742d3242d3755c76b2950e55b90e2b49fc668224cab2de3a2629cc7d1d2922dc9912a25522ab17287acc9e16a3)))))
(br 147
(br 133
(br 159
(k 7 9 0x15b45a6462a4c4991c6197a1ad3277122729061b4bd4a890af6028f1395585caac992f5222f55a2aa992f432aae02a317ba68e9143491d586394cd4c8b69233d141a4ab72118359132cd55880c852f3a57a67)
(k 7 10 0x4a99c80a3c3393d47a626d0875191e2f4ce23c6b5ba240a1a4c758ac10831325faa8abc852f9188ed262a4d4c52b6a4c749b92aa4858a8cb741d5433b94adc0512770651d6aa335211625e9214ccbc8f918932ac32a6480af512505498a8a0a93150f255b149789990b95828b))
(br 97
(k 6 11 0x1dd3f12e9515941cc45eba423c854188f0e5429dd2a08f4a8eeb3a7f2311f3b4bc648c85d9de921de420ef3b74c5456921478953b847c8d3b4b91d4858301)
(br 145
(k 6 11 0x2f4335262ed633119a132bb476431525a2663b0104ea0c9b254ce19a4a93b5525f4d4c88b10134a5ebd438cd25e256428b0b92f4c597cfd2619b1d5582aa3cc52025da156319)
(k 7 10 0x4548ca2b4107949a2a60c744c45dc568252515089a0b063aab12e2f62a28c6092e3063b0349890b942462b411cab122a485831d55939304894748ec548a9dc4e52e5263b035bcec449032368ea248ea42c15b889304139629b6333f26280a3a3154390c0d272f))))
(br 143
(br 92
(k 6 9 0x4f9272f15740e5e57081cbd264f8955599c498a9a3a675593e9702ce072f33840d12599951551a1c25d15a98972f53e4c443c7606b7)
(k 7 12 0x4ccbd0b16e8598630d9a7512e2649d3150e5bc7425d2642d0e6184cb056ee504493250acc2846597bad0e4b96e9f09fb35323790324685a2c4752f42d32b343885ce49cab51d498914744c6163a63a675592f3a421c9959a2b1d13243897d54795ecc53e09f3c9d3454740f258a6cee8193f315bcdc5b92eac88a92ead39490a728ca467619d9a17b2f2c49f0ee27d2ec375830cb7a4a73152b2a4bae3a95))
(k 6 8 0x4451b4744e6221d485465760be9f8d89917c510b920eaa8981cc424cea3955228491265764853147606c1))))))
(br 114
(br 131
(br 140
(k 6 9 0x26642e72b70a34986b2729528d6f3b0eb97a160ba9cadc34a1676870b742d2a42d4642d9aab09dab2655c8598735cced464ec196731d2770b4a89fc2d9a27ea33ac2eed2a8a72652465e99)
(k 7 11 0x4bc36a62b148c2aca0a1e76282a90fe54a5434b35fe1734113b9993e9c834aa4b9a0a544c4d2a35b8a310ecd85c545c828e82b916f492492d504ba0fe62a4cb72ad822acc1062a1e762ac8785a8c5194a5892ab79c84552aa1194379fe32ce5331d))
(br 91
(k 7 11 0x10b454909218acdc999398e9372661dd0f4b8a9571624c92b3922a60ccc9ccde42ff1419092921a4a62aff1824862b3ba19152530da6842d4a8729a950dab126260c867327242146c14c460c5672051d24d228d73150a394c0e9b1f21a8c90d8191d10650c349d9392d93943c6410f0d41c0d4a42c948a32026b4cc3451c0d832f)
(k 7 12 0x11d2030d0a12ce430b24e6689f21d7659c646b843c650b08344a32d797a8c8a9156b9232949330e4e49c5064e8722b232a629682ff23e9f24ec3146266430b9c9010b385c850d97ab4619218590d4750b07f153338a83f98b378eb3485897498c542d5626d0b4cc85fe24cab30d0b1394a61a85cbc8e8ab1fe9d9fe2a1175785b3442d424998623a55e16a155c864ec1)))
(br 129
(br 91
(br 147
(k 6 9 0x9174a728dca50d27260c74588ad40458ce64225b3941e3b3b02950e913063a0879ca0d01868a48791960218a3ad2506c14c6432f)
(k 7 11 0x2d6a98a0d2d534de624a44e4e9419413a5221d291106ad34c567610e2969209132a1d72454914ad0ca2922245473b8ec1c80a62146c14b43c90143d144387ca1e8a98ce6222447927283079a2c061a5b5012b467d15319081e48367983210ea678cf9089ca950e918ecbc4be4294897cdc97ae66245424cf28a88ace4cab91159ca563b1f))
(k 7 12 0x58aa44e54674a0f271f25288525466a94fe295532f062b068648672749275448aaa48eb160e2a30719b270c1434a69f3450f32193a6c83939404f2a915a4351d18321938488ca3cce51d83b165e93086a3a90b064e2a4c53e458ce49cd4c276cd3f98b1d83aac2165e2b44552b518391b2371f4bca9a8297c1d523048da5c8ea5e4ac1d8acf))
(br 117
(br 131
(k 7 11 0x5448ea1cab27c2562a4dc958ebfc13ebb3063b2f13b4bc61a165a12a91166438ff54d3e58843ced86859c87f9a4a5aa69f30e2b1912a588b1438b15593e46442ca58609f21c79b6c449cc665ea90c10439e6761e65f398e89cb0cc128e522728512f9ca5632c5)
(k 7 10 0x1350ad27d53112229c84891ec34a8a35cc6480a224c88725c137674862b3756901203570f33760b3c8e9398c91d087b3887a1c5497c855a25f1d2023166f2160bfc19f1556867915486469b13e48646a9888a7a7c9ea42cf8d867aa4428cf54c4427d46429214cc665ed7))
(br 102
(br 147
(k 7 11 0xe918ac113241a8c98b5c839464c92330c55986bb6085db0d0b74c542c4e908358ce67617641ba5fe2770712a4ed06e9618d718658885254594c8831654b399784dd35391766ba141768b97a66471904ac1e7224c41a1c9caad4607f5160eff1fe90c5532156b94e41fdff49485824ec9da4c9db0c8a8956185952a1ca48f290a65d31d1864285e90f2f112296730b5191d096a4d0a52c2d8301)
(k 7 11 0x11942c8e8ab2ed1d7490b31582ff022e16999784cc8e22d713b499415598609574cd63a4dc6194133aa49bc2dfe23aab2324d63aff13954b0c304a306fa986f9fa667228e3b0b838a36bc544988ec1d871b))
(br 96
(br 138
(br 116
(k 6 7 0x49c93a169310b838914864ec310b83aac8f8912ee6e41834a4e832454ab705bcdd2241cb741854cdd5a15b3726c1a47d52ade3acf)
(k 7 12 0x19e618cf4da1624c83132775b96c20d9e2ed32568ea7f17a85833c2d26619413e4b3aa739679414ec775ba441228ec9d561bc45c9e1623b2712241d9d6ea313713756a6ca96781e44c9565ed5e6e9b15a9caa50b7f91d03b1de6eff47d6e504ad1565b986bb132a4c764f21))
(k 6 9 0x90880c9e5e930793a64e1d552c326e83880a153612ead12f01548ad1d424ce9838939bc758acf01e527372032f2793925ebb25e8314a3ac7429426489b3a1b4597c04eeb7))
(k 6 10 0x10703fc9e0eff1fe93adc11d4c87f4fc1dfe618488bd3b8ff4dd3ea99e4273377f87793a556f4b1fe61a221ff3749d6f211452463a4fd8615f3bb0e4ee9)))))))
(br 103
(br 117
(br 96
(k 6 9 0x62a4c9b0ce153013b9ac10d9ca02935491b1dc4298b174d8752728eb15567927280880aa44dab4ab9b856aa455b162f21)
(k 7 11 0xce6ba3a950d724c978d92146d197eaa40954bc7dfa25c8552842c4447c3892b1b4b8a3c6ceefd54b0c8d91b137114e88d994888d78a9e5fabd13a5489d4c91513e671524ecbc13f1f4b9116b897274ce957eae47e8fd3c840d1b3cc84fd628c523afd12a12e81a658b2108f99e9690c5522444f922a1e622b94e84452a971154450ec30872369790b1552ad))
(br 96
(k 7 11 0x8b0ad4d9525ba5c15aa912eb77f87906956a5d362a5872113645d3b4754a2a586e913645830e228a85bcde3a79187213a52efd1421e656cdc8a93762c753623ae9528b725c5bcbd721dc8f1fc9761c6c2de2a2dd8a1dc62a5d4a25c5bcbd7303)
(k 6 10 0x46c27cf31511a235111a52e951159f8ac9dc2b33574c1c53d593c8717494f4aa5e36c3079888c58c9338a89acb497a43118db5c6296e46d293f44392a97c444383dce4ad3cc557303)))
(br 107
(br 102
(br 93
(k 6 9 0x2f48da229915723288bae5e871463ad1e23d7a284bd2428dc4533172324560eff01dd1e7fc7458c660e232a12f5fa12a8aa3e22ab)
(k 7 11 0x444f34b91175ac4458f345c97a6497c66362644ccbdd6bd10e445174984451997a2e935c843a7f3b2221de324fd1b17cf6445190eb27c850f2f0653b887279014787b27e9325a88a34bf1723a405118da42f358a8c17b0723e4e4567e41cfd4452e1ca8f1218ba2a0774ee72b18ccfd4645c3da3a8cc1c47a7efd29e47c45d6ab))
(br 114
(br 91
(k 7 10 0x4bc8394a21707549534ee6625b178d9fc2771541d173f90745d3e1748cce50d10b2b45cb7a7c4a8694291a465424f97a8c4295a4654225a952828e8d2a18a89522e21d1797cb44a9424c88d2163223a958ad260ebb)
(k 7 13 0xb12b43f91641d1b4ba7c41d1612b073f52eab04b672b19f84767290ac65e119429532f4393f10a54cbc54a72214a99fc5d2646d2f41c4e4a996c5d3e23290cfd56a309f10e21d4d45d3e55a8e5a12e465d70722aad3f40fe8ccfe764665e1c47f2a62ea349ae413f8ca5dfa5345296254cb636c3058c8c46a332f43915465863f50710e7f98685a4828e2eb12ae5a45c8b9fe9920e7eaad42bb))
(br 117
(k 7 12 0x1529908797bf4ad0859c842ac65e1398caa296cbd0e4fd2f0f248a72429531749a8c7e952ab16241c4e8e27ecb5114f89f1562a53f112760fd274cb19978711fca98ba4d46b90fd5590722afd0b98da0e455fa9d4faf44c8991fc4bd326f8b88bd7c42a221e49d5e83890ab196cbd0e4fc839faa11fabd2468bc4556bb)
(br 126
(k 7 10 0x8aa7c236974fb141e62a20e36b703ca43153f89f8d84a8f34ee433f4bb0c49d2f4fd262369741cf34f93f559112ac979159fa4ca68f3498f388a7d7213127715a7a0e7f0a24ca56534466968727cbc41d3279a7d6ea3119a386faf91d17d15237075b93112b1529f1b22b2741d8610e992e45f13210e858cc1e5ebb)
(k 6 8 0x136ff15a9095f51aac1fd5a2a4289fe9fab642c3142286b1c5c50bfe422854657c52c7ca14ff4f26e99bfd2ab7)))))
(br 91
(br 114
(br 81
(br 92
(k 6 11 0x13b13ba793f2d40c968abd3d2681c5c53d3b21e5a20f4b46d26475174ec98a1e072f07f4c843935221191b4694b9ec7f52897264913291525d4f4ed2a4b45155541207294644a449a1d3ba5cc4fb1f)
(k 7 10 0x2071f10347e528c9293cc42a2a81c5cd24643fc5c40e1a4cd4b4e6332f2331f9da94139a7cb6364e6060d32d4ec53d1996a769129e8783894c0ca50a1a59764a53114b4981a1e5e2072914b394642860640d364b54b4920e8aa563f1d))
(br 93
(k 6 9 0x12eb126409f9096337988973051517c60a2a8f93a6c3f87747a5ec32724c61a1394c62e971174db0642099329173cd5e2a49c60c75151063e89f34c8542ff)
(br 75
(br 127
(k 6 9 0x29b212c48e8a4bcd4d90d94ab8b19dc34216b25894190ce44ad27869074e63a079bd9b454e7610f418fa462a1324ad344ca1a8529e9ba849396595a4c4cc7e434b)
(k 7 12 0x16326c5c92d8e8b958d3d030a7c6d721fab140c4fd2e3b070f24a8c3143210c39ca54b14791b11a4e63a1b52158c5e9f2709b903a4a6c54b0cb93c846834ae6822e54926539172fd8e8b961d2d0e4c49c9fb1d0797eae562252b91397ecec41de64e67645587272727ec752b1f))
(k 7 10 0x29e2ce5e25eb98fa442328ecbd4a2332f47d724751522a4548560c85fe12aa508fd3e5eb910a968958fb0e364bc96d651517c29b2d4652aa52824365e8aaa45594a618992846f0a1264d6859783b91a9928642c1939fc4ec873f897a1c955c91f2e44c94b2f60898a3b170fe41cba86c9c2e5413c92b1f10793a3a2532786cbd2303))))
(br 96
(br 129
(k 7 10 0x8ba3f1505f97a3ec511f5184353937a3ea362c9c8f92f04f9796547c9ca032f90c9d0a47c2f90d485072f046acd2197a3f1d62a6c989318a93b27248c9c20d362bb0d4e4df2f47d46a50a5518752965eb9)
(br 141
(k 7 11 0x3cd1f23a3cd5f47d174d9721fd0747d86790c58e9872117252986284c304f62a6d772f05f62837a3f4517b150be8fb164e2f51f23f15106c54d8f34049797a49e5a835291f1e68fd15151e641a9572a3)
(k 7 11 0x28c8e84cc75461331d5dcbc474b95191d30c32ae52f1f0ca404c33a89162c9c4c8ea186754b855ebf2717aff5d84c94248bfc285232723e30d1d93939475fe9709b8b88ba14bd7faee4212f1f0a193a3ec311722f1f4b9767d11d2463e47c93a84fea57493b17252c5c1dcde2457a2f4772454b271722f45048ab948c7d4715)))
(br 93
(k 7 10 0x10b2f25a9088d243413e4839079c87986cbd232725e9091741c7ccbd231d0be17e364651b11996a36979384be0696897c0d2d43c7493a36c383bf425499244242794d92d48c5e3a618474f9a7c5c17aa38d8bd41cf223aa174d7e4e2549092a3cd5c1a52a3ca8419e423caf5ff15)
(br 126
(br 81
(k 7 12 0x79c7c122b34c8989674b263034389b314958f8994ec41a1e0f1d13e22a91139a2a2a9a94d4c44fc565651e067d13948915474ce1947925d3e958f91b4ac8dcd49d90e98c0c4ca54488f2bd97ae444a0e8a907629314553659c98cac98c0c40d064752f33a54bd5c8650da4493c2e4da4b9bc25b4d277159591b8197d2327)
(k 5 9 0x45423e979384b8ec83d6636c32361e62a135839fd2f09ca234f4ecf34bc7d2ab9))
(k 5 7 0x20e05f51c6c97cb54b2720e4ee2a4563e2521e6234512a52cb65eb9)))))
(br 127
(br 117
(k 7 11 0x2449d214a90a18caec8ea2a9784baccc30b345a7e25dca93072a1cb14b9865cc7e72ad1194552a395622731d27319669391224bd5272a1c2167272ac44e63a10b398cb356610a8aa7494aa48f162972720ef398e93f10b39272978cb35864e44fc55291395893f1908ca551e2553ea122a9493ebd5dc1c809278e856d4d55c9e422931d4059ac1)
(br 114
(k 7 11 0x1072e4c112650a2c079c9e92526af21608992b43148d90b052697056a0e8710e839fe6627c8d2c4cd4bacc4055a2c4e62ac791272a62a8eb348fbcd2ec305887d4ca5c2a56246a1eae2428aa540fb214ca5c12f217991583a7d42bb)
(k 7 12 0x2a4ad055ce6ae9389ca3aab2723cb0d2f210559865ec85820bd4fd2e0ebb08ec9e0e748bd2c51e22b3320e60c9cfe3cd1907783c7424e32d14c560c844e51d60c552e22c4698a749e697049a5d831559880a94293073cce98e8e98c855ba493a3ef390893b062a976191d1d22160f1908714297798a12f5d225cc560c844c9195e8bd60c5576cd)))
(br 131
(br 79
(br 117
(k 7 11 0xfd454a922a54c448aaf47eada8c8a33f4e512d394ca50a149da485ea8d72b315225d2a50c8512a42c6442bf53910a9d222a997b0c9f89a90a954fd8644496c768e4d442a622f66b454e44d69f2d1622f52daccfe2e0f229279969431d13a274f21ca65428394e265234859689550c64469173cc465ebb)
(k 6 10 0x222b930c04a9a50f2d28576156349264557aa32ed7246c3a636bb61bf410e8d843d2546b3034bf65abb8e8fd12f1f24d72e5))
(br 75
(br 97
(k 6 9 0x54a2ac113547cbb4a96213f9c91fa3aa4bb74bf4549222148f27248c7d2a11e832ed62eb11b49cde3ac9ac6d27479194e44e4ea2cf3948a548c9fa939e7498f854c549d9314668e9cbf67ecd)
(k 7 11 0x276919498fa65ca8708fb950e39562b908d1cb49438ad276e558bac8b90e729e6cd07eac517439e6bb0931d24ac0d220f39390374b054a474bb0a32c4958fbf42a69e12aa98fc0c2333f5191d81b95723142369e18b1fa38b99da8c378c58fa54569cab1759532c475c7449e7e2c493c763e7711975c459aab))
(k 7 11 0x3954a1c5d6206a574b041dce2395623f5195eb3414658c0e3a39454a1ca32c5d60b19c9cb190fd1cb1932d259ab319a0793891acd8b8eb03f63a9521ae558c0e5e222cd7990317a912068bbac81847672953b9422c57acd55aec1c63614a508cf1b6682467ecd27f15055942953bbf57615a5dcbc8e976b1139488774fd76950ab294e2052a14a18ccfd0627ebb14b394ab35d6c3)))
(k 6 12 0x2e45db94274a9888b1236911629d05e93a5ccb66a4852d4e6322151146a8d66055a4a140ca3ca429ca16925e846dae5b2f1294bd52214429e67227642969218ac4576eb))))))))
(br 85
(br 117
(br 131
(br 140
(br 102
(k 7 11 0x972853f1496bc7c509013bbfc3885cc7d3f6b8ff47d2e3944ed1a5b0e54054a549dca14791c16448acca15388b4fc5cc7dae16c809dca1479744b9223f91e12a29495479333f1869dbfcee3962218658d24b9186958fce44793a5493211e952e65a0fa8aae4958f925396224fc99a524cc5495395429f)
(br 88
(k 5 5 0x653145787196a744b93957857c758afd18a1f55ea9)
(k 7 11 0x57cff27c11a9f38ae41ca974cb142449d3092e275761ca2e8e54fccc8fbf5521c6968723e578972bd3e25c27e3e7113957a3d8627c57838d2d3e7d13ea11420f2549dcaf9aa3d762bca903bce51e57aec57b958a9515e2bd314f89f2bdae12d4fc5d762bd8b1326a9da2e47c8fb5c889152563e9f048ce51539616af5c939132fd2a45493f3b94257b958aa3)))
(br 150
(br 60
(br 79
(k 5 8 0x38cd412b433889752dfb4711e2f51138d7c4e66b1712a5e9312e69652e2a4fd9b0b)
(k 7 10 0x1833f25c62a16af12a80a3c4695e40d174b91f4f2823892740dfa1bc7f888c451862b5ce23151e27e57d2c7298a46c0d8289111aa8d723dca2ecbd30e4a1aebd1869d1865891ecda49432bcd75c97466a7e8f8bd314f60e2b924abd3168225440b163a33423ce29512ac56183ecd4e526e3891ec55891719a4acfcd712a58a3c9a865254c59fabe1739))
(br 92
(k 6 9 0x5048d15f0b27c25c9f3da545d92a72ac43e8e53f69a1435ea7ce224515394489ca244e5a58c24c62a9f85a8c3d8913f9628586b97c809fd1a0fa7f234458fe2447d0ee8151c2d3ecd)
(k 7 14 0x14689a4489b0423cc1619354fb348984b922c327d9a28c6198a42d5e950833f92a1fd0248b346292ab19c92489847a349f66842d5ea515e5ea442867f49d0b48b3422c3298a9766ac672591820f6389fa938fe9125caf0af81b050e1ae9130cc54a8af25d623948090b57b054689)))
(br 160
(br 88
(k 4 5 0x93d1462aa462a4e40c57b163afd09c9e63ae5)
(br 81
(k 6 9 0x1031dca110b2724c62a9f3caf48e95a495ca508713b89cc2d5ec10c14491d2ece50d793bf41163a2f64b393c88fb5d52c511f534fe23e47d3e6bc54e235c9f47d523944fc5616b9)
(k 7 13 0x1115d88ab5c92a2a9f5e846a5d8a711033f90318d2e4fab42a925489254743163b0b57b043943891d4951f56a46724488193ebd314f2545522a503608c124a93a442aa8ea4b0360a2418b1d608c5728c54b9275d87e91ac1819e44463e2cc3c8b6524aa7740e4aa9aca1c27caf5482bdaf150a124ed73cbf57a15f3524aa93f4818fe4fd7d762a58a1427f087a3abd8313)))
(k 7 12 0x24a8ea533f2167e8cd46cc43147981a5c9fa4e339220989e64a8ed2d8224424662792859a0f2599c48ebf472b152e6f2162863a2075943849a065ecc4c5182a189845e6294c0c4eaf4a1669fc5090b29250c750e4c51518a508c1a4c76961431d5886183cd0cb38ed248aa4a94af43f63a94a859aff14b216a5cc460b164a8a9390629e5834b8e8fd4e5622c51d2628ac2e26af))))
(br 127
(br 96
(br 102
(k 6 7 0x22f2540423e4a80a1c92a9c8e8ee49ca724e8f819390a13c91f1d8fd04284f620729469254e616292772863a24b0b143a48fd50c754f37)
(k 7 11 0x49d1f0ee53c342b2a4a73373b87740d4f1d11a7c8f94e62e2732727281c96162eca1c9d398e881c9440e4b1f1274e5033c81e4553bc9d0344c76823f498c2c85872ca68250c38d5df30d07ca866e4e5011c6ce50cee81c76968714e868e58091f24e2794743c96824747e91f2864e531492863a40d1a671528f942819ee6f21))
(br 126
(br 140
(k 6 10 0x23cc54dc41cecab91e314ce93123668c3488cd8e93e26e675da840996692f1d3a8ce2e495488a4d5d3f1f083254b1478b3aaf231f28e8c558cdcceaf)
(k 7 12 0xc554c8440d4b3cc75152169e8c590862aa59b251ca33862a1ccd92898a44244794392ead0f2b195f398f959504629ee421e42e5f2950f7212823db362a2722c5f365058a2c792be7252df31f18a5d89966d263b371314e8b92f5223955223f39669215794b4842866e8fb362a1f2a126eaf2727cc7e3b23))
(k 7 10 0x15e8caa4628f63163321077a1a3e4758acd152282a9438e54652a244a924e9fc664224c3c9534127649c659a8f1032f48f98aa0c95153c8a5c0c932f414e43d0e971524a85c8522485434e92528492c0dcaad)))
(br 107
(br 126
(k 7 10 0x2333f25a3b93b62a3c888a962b3c2ae3daf67e4dd47578af4b42a6829695ec5678b907b3ca5abd4fc4c2a51e19abd4f84e51533cdd5f0b19a0f68b89857be44e95f4919ab995f398591d1230b96866acc66a2ab923a9db16331f)
(k 7 11 0x10104863e919c82871f488f3157cab49ca5a0f2ad28e2a33428c8f9da5a5ec9e022449d13ea9033ce5218fb34af1218fab41e52154a3e172509cb952d918b1152669c64e49d157c8a912d3ca9e4cb361711))
(br 103
(br 126
(k 7 11 0x465434c4c54f48c8c388a549bc8418b1d4868f0328e3947b9b8a0d1c14d5e96cdcfa0f73762c4c8988f44cb91ca89a3ac5498554ca3a9cac112ac38886f0df4181c9c5c88ec452a8987ca443da7c4ac765a304305f2454f6912b51d9b827d1d3ba5412e9f19d2ab9316331f)
(k 6 9 0x2b52a51c54889114a947270a360c5c4dd83131216089b87d96b0626494c14464f010795688fa34a90e53c837a948f8df2551c9d82272a311a1ed1d62b065b03))
(k 7 12 0x2a4c5929154c851e5a19c919cc2d464d4c526e23d0e52d3933c2c4de1619cc5a3c0d8218ab12e45ca548598619cc3a39d42258a28c674a8ca8ac749092a2aa8c9d4959e9462557291091ae4ce51d469f7ec7c59903668bb3351e0fe33c0d5a2bf2d4662211f2724ef92722633f23e5b0b6082f5472d25a0bd51cb672f922a4ec453f17)))))
(br 129
(br 150
(br 119
(br 142
(k 6 9 0x3f522951fb1307e90748a5521658a10ba9120e8a93f41d22952956eaf04a9ed72bb0919c8872451f3c8b73145b9231f4490b2544a94a8ac7d72a3)
(k 7 14 0x93d1c4796e23d821225983ceca78a2ae45bc4ebe0a560946579522a4a35cc4457c868e2969144c60953219dd945292541d225c88fd144b8bb5192b2ed6f13af9210bb28d724c55f11a387b1768f122529cac112a2bcf22cebb89a42b7202172955d9cb079dd047ea4a8a8c1146a50aeaf176b9888bb0ee4b94d72a8c928915dade27532222bd6e24521608368f2b71394956e910a54192548b06630b))
(br 103
(k 7 11 0x893944056ea911d6290719ca325dcac1089aa4e55b85b9fb1324a72c9d82910b75494647d27152a31531360a942556e44cb1a54f624a8d29582b91721123cc75461cafd282a9315820958ea0e4768e2451d8fbf447ea62563a44d1fa0c9d960cb4e48a4551d2e9467d314a52a60df272731fa09f20f2a18ea556eaf)
(br 131
(br 87
(k 6 10 0x404e53e51d089809ca1cafd9f951a79f22dc9d21e3a12a92a028f072955fa62a8d633b0a198b115885168248a1cc52b258bf63b47)
(k 7 11 0x394a7aec5dadca7a022c5ca162bb162e522ac18ea1c2dd467292a49492a8c9511e37cee4e25cb704696576729fc6f89a442dc2463e8d44d822828744d521241c676f9394a0aa546a5127a785ba8e6228c8e88725522978f852aa429eafa1cb2bb0f68b85869e878ea82e53fae49394f45cfe1651f1d3650b23cc7454ac51ecd))
(br 91
(k 7 11 0x3fae51d1465d9829fcc48e977132569892a51a26122314f2534f94aabd3630472a84518891e55e95041a8d82a529a263593e5fa294959c9319292589a44df270af2a52a958893e4b92824e62aaf18a52b063a24e25e26a91138a9319294ac128a8a9154957a282949f3274752a4945192b3952abd231f)
(k 7 12 0x66a3ce932c33a7e478cb23e4e2453f85b04859433f47cd7c549317ed1d0b48885b2cc1182fd8e8a98cda09627ca172511f4a8954056251d0b3e4cefd22644d22226e5315fac1216124609e4f93792531562a30899651fa0a3a2256223f41474b1a391f2c452a4a72d0489a46a60fd396b28929498a7a8fd0443a7a9185b2e4eaf)))))
(br 160
(br 87
(br 91
(br 74
(k 6 9 0x44c48a7689ca4479d3251524cdca1367d7ec9c9c972448fd1fa753cc743a52e3fe2a67c84555220c6912ce67243279c83cc563b1f)
(k 7 11 0x1fa3f4b92a68a23e9b9e43c97331131a59398fbbe2a2525ca8dca7d03cc9420c8f3c973154883be2a9144af47e92542d1da592547d1514260c744492560a2b0b439250b948c54a930444bf62633c9b9df1515223cb1a252325909d4495221226f122650ee4191e6d43889519d2a5))
(br 131
(k 6 10 0x17315394928b98ed449c8476a6cb4e9ca60c9c92a3a1228ea8e2a23ab97296928ea360bbc439627488accd82a914544d318a84deb2899635311f3b9287918258a263afd)
(br 101
(k 7 11 0x2268e921a3bf43f67e475294868e4a52519b1522b219bbfc4e49709548a8a90d1d362434785c7c47d0e12290c7d2e1831f4868e1ca48c9515123219bbbca28b128e7228b25075296b339488489d4a560860ae4609e59a495111230b7293949467a5642484b110b4d962790ea4aa25fb27)
(k 7 12 0xa1bfccf3a47e9de1fa89d9c8aa4b371facf24b1f11172a4b273388ea4aff28f1f19a395723364a2464327222929d22ec4d99d9a90cdc2450e90bbe86c11fa4aa4a23a90ced3f51dde49477b063e4846099a90c446693658bf4588809b4796689cb06432593a3c42e3e2ee870fd98983477794d444aa92afd060a263a42e03250958fa021bc85c7cb192ce64ea3))))
(br 127
(br 96
(k 6 10 0x12524a165cb1d23e3961a16ee58e91d173338a850e3ae52628ea67153cd2c0ef573f62a5a4fd1775792c4c4354a92ba48a8b98e9251227ec754e11a54a4f1f47b348a855176cd2464b21)
(k 7 12 0x2cc4951559bf490a4ae924244c5d087484b65519e4a435213f419cb3259591512e751d2a522a3a64a19e3e959cadc5492124f39568a93e5fa242fd2a5d227e8aaa48aaa29f9253ca456ebb1522a5fa748b965b34668cd58892c34a5c555a0f31d7e89112586a2aa91224555295139868fd8e8a1d2e2a929e56ee5))
(br 103
(k 6 9 0x2243aa2aa9146c10c18f8c1908e5242518f2c18e833aa4cb22ac189a445b8b75185187789add5255c4b9972709f1313b44c658df2794952a360a94838889e433c4d6e55d2722a7909192c4d82b9)
(br 119
(k 7 11 0x11d3ca1c5b912910f227222b393cc7483c4d2241c4fd47155caec1de2612e1f577135b91145572a9262938488913cadcb18e91d11d4c547155cb941e5ca39490a464e25c32d228724ea35291109128e63155c92515a5dc5626c1)
(br 131
(k 7 11 0x2ecc10f25d95260adc5d95260a9e24ee511544b0422479afbf63a8708f23eb7519ca2545497672837a3f253958359938c12dc5b9648ad3c22a595d9fc6f89a4424e89cfd6e2a5ca47d2744c8fba48fa4e5496e47a8d82a529e2de624548aaa4e53f925454938a35b92516f1543b063eb9)
(k 6 10 0xf95d8a5549ca608f93f4a914ae50a337b06be28c92c4e7e24b2744c8aa4a4a4a34849cc964e89892a1d1314aa38eb063eb7))))))
(br 87
(br 101
(k 7 10 0xf924a8ac2c88a5290d1c52ab20cb11484a9c54fa42c50cda7ea5492a2aa19e4ea16285a747f8ff93a54cf39242485159487ec7ca29fb25455f249d310e99cc951585a442548988a2a44ccda9888c9e16e5)
(k 7 11 0x23e9490b92a2290a2a990ee43a42484ae4552585b04485827e866a42c1888c13a4fd8f862b0498bf68e1fa334fd2458327858859f2fd1f2e92724552585b05fe670cd609d228b1149562304fd7cc1c3a4a2328f226321a3848c86763a5131ca256731145460a628ac8492a2a90916a60acbf673271d33144472a727487e8db3998c94989d3158591514a07d93bf52b3940450915272953ca45f2b7))
(br 119
(k 6 9 0x484b116eff22ab91624c8b93d8b92c60e2e490bfd6ea9222252b93fd274a84892eb7216cb4391158b94495154d9155c9fe2767f9ec246524a64a88a349289198c2d0e18b3b0c546bfe42c1)
(br 127
(br 91
(k 6 8 0x912427ea344b8aa456164842ce4274c951aa9092c2cea4865624327129aa8e992a352223576c122a49616e5)
(k 7 10 0x95177211cab13340b19cc9446ca5caad121548468f7254859ae91ca4b91f10f25456861773145418b5958a5cf9338bb242cd115669155da1c3958a3a47d5da5cf6fd0fd314f690939484f21ec48a35d212533c2c455257ea427b538e550c92a2a4552585872ca5254699c294e5949338a899d6499ba64a15992a36427b43b048a83a939858ad1d4f6216469d4912d8f924b0b24294a4a8d33a1d82cb))
(k 7 10 0x3c92a58cec1ca7f4392a58ae5272527498a98c4c338c1335962e489a4465b367e3944953274b34fe1137294f4ec396a317669fe0ea70fd1e4fa49d3f488a524e89cfca3a4e51e271f54821cfeb90f33122285c9dca24e89cfc4b8a3ae4ce1213a4be8d44c908bf2748c7d82b7))))))
(br 114
(br 87
(br 131
(br 88
(k 6 8 0x2a4284da448ee9928a314a9999454cc859de6d4c828ce5fb232725c9534117254889254449951e18b39335472d)
(br 102
(k 6 9 0x7f49492a7c9ca4b0b18a50c744f91d9391d083319170b27e732323a2e445b042867d5ca8e172d095284a3135454fa994f89d254a1142a32ae2da7d1fe7e2973527f3b8aa661719)
(br 137
(k 6 8 0x8ea84c50c150cc442e4f2317248d3e32cc12e4a91434985cb432e7e4cd3f12251d2d3e0c52ecfe1719)
(k 7 12 0x1194b6175727622e1727232a0ccc4749f8c9417782a54a77122a0bbd6e0eeb7314a93bc62c74455df0b60d2c939234653e4b5411fa48c663a444889fb41054d5d27a0c949bc744fa3a2a6172d2769686f9fa665dd1d93c66b20ef3324ecb27c1b4915bc2c16f1948c76969523a4ec44c2e5a8c885a24316172518a4b6171d4669642c42c408a2c13ed049dc662aa3))))
(br 127
(k 7 10 0x55c85cdc4fd5791a3c9b89cac52191893cdc49e7a90c8e164c44c6af2389bf4ab8a966a428e9395252721e1633444c4c2862a92c2c3e9431d9b91d1df4b4843b8fa50a4acda0b04264a18e93323a3be2a870a92e4914ce2a8ea5450c8682b7)
(br 133
(k 7 11 0x51e3a8f22aa32b2475199f93d28e724e6428ab2c90a6e43b049293f8ca2a2733f4563a28491264c145642b7092c8c66c66ae9091e7e835cb5155bb5cab82265b2547890c549ca956e4f5130b2255724cb3450a83216588714236b345094996848c96835714950a8321608b1264b919689121898992e67b2327a2866e5665aa0b05fb27)
(k 6 11 0x30458c4426cb18884bb2e32fd043b2e9693a424741124cc844cac62232e33277ec8c28c93b0430e4ecb8082a65a8ca5d4709d1f5973723291bbc19e6ed70a1918c132e5a32cc38cc9dfb13))))
(br 93
(k 7 11 0x2e5defd10e6b99a272794a95212b3f12aef5cc1c4062e44dde27c4653e870fe4f8799688f27e32cd12a5889512358d251ed71196b8fe1f495779311f53eb9839dc0f69f1f479b362e27c2c4f222e7f15299a7e268708d3f92d4651e315194fb360e0a9519823dcb44b62645446b064ec377866c8cfd07708d3bac51f076bc44839077789f282b77f860bfc4787f4f83fa7e33076684aa470720e7ebfdaea1)
(br 81
(k 7 11 0xfafd51c25a62cfdfad723a1194b496ce56f1d858858f34baaf2d89bbc66a16172f34cc4e6173f8cc5c16e77ae6622e64a0de6793e792e435cf25ccfe3a4ed3913e44dde35d9f4b0d767ccc899ae1fc6f2367665cfe321522a582a522a10e7918a894b8c554c4c6787911189a24a0aa58a44c3cc9562d727698854a1c379de5b27689c2cfa27daeb923242c9f2c5521fd0b5cb365b07)
(br 75
(br 147
(k 7 11 0x5bc1c2c51e5bbf40dab18385cc1de63fcc30b14cae5fa3351320e899fc3fe0e89bf448d4b46a8321609dc568a0bfd823fd6e46491c4dfa4ec3be47130fd314de7fd2c5cac60e1498ebfc3fe9658c1de69311e5b9fa304909628f778a535c77a1c60b344399ab18386096e7f18666a3c4d94a43bbde7111198b83e9e5197e9117984450e90c0447572fd7793f19a7f0f31453f6834b43bbe0ecb)
(br 165
(k 7 11 0x9f7e8cb182338c32443c9f596fd67c4c80a221826294c4b51160bce26ef1fa23afd0c5a4c8582242abb0454bcc8ebf43e972b749bfc314b7379fe7794f2273f1825cbbc8ebfcb61964cc64c514a5cadcff16e2e596ef3684756e77a32cb1965b8ef60cb52221c58cec0f2b99d90f1d060a267e7793e1733f27d971327e4fb5c4e531919498ebfdfb07)
(k 7 11 0x4f5217fc8c7e9e713227071fe0ef90c8d8224323233137e91983cec898b930cd70d72dc4dfa4753b35cb1276cd0c12dc4e0f2d05cab48bb04b7808ad121a0b042caddfe3fc58c4dfa29246962a0bfde6464b183a4c405de4062e0911f5facf8984d4fd96a331325a8cb360ecb)))
(br 69
(k 7 12 0x27d9a33dae46627072268a889b04fd22aa922b4950bfc6688e962cd47820ec585a3dae2828f162306829304d29d82a17f88723afd10f0715ab914296911a08909dc52cfa3ccee50a1d1ac1172b10f3304ee0eec11628f09d2c6625287760bce22c377888b0c90b059f27)
(k 7 12 0x2225099737203171159b83062b3750bfc7f8ff54854cb454c66261ff154452d08f8ba771966c1c3cc65bbcff9894a838ef32c8ea843be222861683d0485a0f2d6087eb3c30d9ea921a25ab785b067a3cc608c150bfc6790b142ff60d045b9de67c66422843f596cf1e66583bde76360cb47999719898285826591f07142142c1a0bfd9b27))))))
(br 126
(br 87
(br 145
(br 147
(k 7 13 0x5043c9527cc55110c3aa8b795355a09357cc1c8ac649a88faac044a98a20d0132c4a99e173d18a316725d8c550e3a596032103ecd6020ce4ccd5771323228442cce953c93555437a6a7d0ce955c84a99c41955339d5520fabb4750b4cb344e9012ec7f953a0aae673e840945554fa6711e3eaecaa1767d47441d768ea033527b554a87920d8ab1)
(k 7 11 0x2025b19a46522113ab99b314f833ac48593e33b3672575154e44aac5131558cb363b1f2664e465c742551e972728ecde7e121334ea4845cb34cf391961dc1eae4ce9f2321f572bbabbfc5888f2b92144cee2448ea3ca29218eb2d2eef2827c9397fa3a59c972a41fe8ea56cebb5889f0f92c6aebb8985caa62a4794fccc4c9720f29f8c95322c3e8ce9f9cd5d9b07))
(br 140
(br 143
(k 6 10 0xb912f59334778cd659d43a84bb0cf9488cd4f899b3c9dc1cac99a27959489d33f8ea54549420cd49d1da999cb79b9390ba3a6731d19a9f4ab140cba6a72256aa9135e7715)
(br 131
(k 7 9 0x3f895419744f9066505d2f93b8a9f4153594752a669d4564e9999338a89122a4552b675664e1ff1d2669f66ddca3913474cda98cd9d89528c7fb349d9aef9142c3939bc2a91e24e5d1766d27251d3b5d9542eaa52a19c54a7d8ab1)
(k 7 10 0x3ad1c3e4b1479973b0bb20d635326e32e7e16e51be547176489475393858d6eef0cba3c9d362025dc9d631319e988cb9f91d1775722a455f3639b85dbe41b576b19d81e4cd33a86c312e67c749e92af91065d94333ac64eff)))
(br 150
(k 7 12 0x26d1d47c4fe3a809ae314c1549761766b9835f1af5393c4c548f94f4a96b9012c45c8f21e4ce6bcc424a98a8c9fc04d71fa245b91e33922112956bbe49a8ca62b064f0b23aa191d27f5985874cfe7627cd74748ea674723b3b4b858c9513548a1a8f1d0ee2ec4d764051d2829cab27c91d2ed0158cec56d5540a262ab012ae675889d2aa95194274953c9526735c91acc2e4f07)
(br 155
(br 137
(br 101
(k 5 9 0x14122af9b1a443e51533ec69f28254d421414894228c54cdb1a671d)
(k 7 11 0xa9962bb116d726b01081245d25c9331d0bb3e85d9f4aa1431d142bb106508b73eb5e2a0fa48ae42ed4248ba45da64ca0f9509526762d94a0a8e41d764c51533dae4cc74933151433f8e9743a8f950547488c10eab726697075609635bc563a808b76ba242ecfa244ca4c507454cf2e8194553e8ea53263074c8c51f36315783aecce9f))
(br 133
(k 6 10 0x495ff3924a8ab5c8f8cd1d2a18ecfc9c8b7448896590e4046285b9e5aef93067a32c989423e92a0f3396299d6230412a792a44c4ee99bdaa6670959cb2d9b27)
(br 131
(k 6 8 0x3342ed6266cc43c9622559ac513e4edd3151433152a3c8bb2832718b39588792543b92a99292a1668a9cfdd31d)
(k 7 11 0x2c53b22a4563acb1f29089f668794c458ab2f903aadd124cc84e90fa284c5908b17c8bb334c51f467995d36522a3367e2548a982cd93d263aff1824c4f9998f923b6b23a7ccec49d2f5319f43306221f29135c286cd4c898d4cce2a76365a7c4e56e4e596204339e45ad31aa94299668a99f43ca54a174c762b1f))))
(br 147
(k 7 11 0x4953d50d1d0ea80a622c6868e8a311d44953438abbc9d89a93b37d9d2a0df3b19644a726b84ea263b535184fe4b3b1068ed4d6307153ac91d35e9255507808d72ae2c6a70718ac13e64a09135d13599883a922c13e67b0b1ae488b7244d728e67182489ae5d202cb3c8b299c8aa0e60975522a47516e37a4432ccfb3c0437b5d1313)
(k 7 11 0x54a662dc5b87d65a5d152a67e33c224a99acfdae28cb755c5196f3f77c4c1f35726260d1e4a484cd8a874cce3a263570b767865d1d1d3bcfc29877338775bcce26ff0d79a98a5d9131314e54689cce2a0b19da27570a958a273f92816297448b19c93974cfe3b07))))))
(br 93
(br 127
(k 7 9 0x1311413d983211d27cc7493a6f150ab99d3e19d4f2319a8a92a29d3a2347535c8aa46cd2ca7d33c6448e0e41c83c8dd20ce8f24432a1df20da2dd235127495a6e8b162958b14dd319199c339f258c9e32bd)
(k 7 11 0x9118296c4c5bb5c10e5c99b5f9a858c9c4b496d0ebe4668e055589d32d9d89512ae9919dd1e2e451e3291b3425ae991a66c309d2457a5083a6975f96c4d3f071f212b115c890a9d8603ba5676b9162c3838f9232bd1f2a11527c9216084abe65a1628f8cb0c0ee95888a32565ab993891182a913a989423ec6441c911f5524d4955ccb626ef))
(br 81
(br 107
(k 6 9 0x12712d938a928450b15191125483da7d7262cb67f130a162850b16322a4cf13eb90a9a0b165b0711d4a8955c85663a892a58a27e6689fcee2ab9316331f)
(br 147
(k 7 11 0xad2444e4df530cb56d7c1393e6828caf52266a3c4498a47542226799fc509bd1f3e91f4fc20e168fcb5720fa5f1426f2727c8958cc7d22b70c17991d2828e982f3438a3b2cbd4889123b2d5cbbc56a0202fbe582932331f2828cb2d22cf)
(k 7 13 0x8e95acb2dc65a441334b9f5974712210f1d2264aa44456c64767e12b1d96ae56f1f0978e9190918cc763e1527d4644bcb45097a568a94b58a1f2c1314445e6b73e97247ca12f5234b89bbc658972de7627c65b3c9fade9627d0e27c4f9df4b1d21dec19888acc67e999314fd338c8e94049f969f4929259fa662f6324fe5a91898552724ba966527689a548ea77195c93b27d33065a7e269dcfd9b07)))
(br 75
(br 102
(k 7 11 0x22227e261724c8f31d2341947926a7c62c663ed724e8c9399d91d0b4ce67f3b1161733160c8e3e23f193048f9014767e21d134fae5970711d79a4e3cd41999214649bc769635e76257192564f89f3b9e427cc32685558a2c5263a91b063e1af5714b44d23ab99ca5a462644fccab98ebcd26ff)
(br 96
(br 137
(k 7 9 0x28296ccc3fd1f8ea0279d2c1d63a4687d2444d5fe77bce820fa451e6653165a8912d47e7e33c9dbfc96a22ef0e93e55a8ec7e97231532bea3cfe0e4dc3a4ef474cd2711f1ace94886b2b5724cc7c9d31d3ecfd9ecb)
(k 6 9 0x444918cb24243c464eef15aaa8f307956ae4c3888873a63b1f09332e4e4051d5c9332827c89332d1f8ed2d0e246c374c1c2ab15087a4c74988798ec7e962931d90849c749b91da5c7dd2ff))
(k 7 10 0x4fb145998aff1de3cdfe9b1d227e0e7f8798eb458fb0c7fa3e515860b58ad706bc1d139684ace5150d774c4c619af198f862c4c4663ed7889f48f88c92b1f9f89596a44272792288fa27254692d44448ccf1f35d2ab9)))
(br 69
(br 102
(k 7 11 0x4651d27e9f50891a3c3ca7d7a48c9f8fc1c498256931d4551950874c8c4f963195e84fc1ca49d25ea3e8723aa09de6623b49273230a1609534116261c664eff1e6838bd7f8b3455198f90723a8f20f1f9394111d7fa4c41d8aa12828caf40e3478cc7e7ed7)
(k 7 11 0x778cf4fe0ec307777c4c2e438b0dde30d9f270955c927284799dd86ff17242d1341ccf6282f9f4799dc6792d83a4e0ea779f9c47f8a14b67e6761b5c186e921d1383883b0d9e30c3bc4dde1943aaa421e671522690a3e2f51f3a8f92b51d8ad2dfe0ee2447d17d9e53d2c19515488ef33d87212020ef23282f377c4c2825e9430b11d45696f97f8771e6245f2a177a1e4ec1))
(br 147
(k 7 13 0x7d11ab91de67b0c67a0e61b143fd2b19679bbd0e3cd358988d54d1d908ef4f44552279a3b211363bde713a093d122808b73bcc579c4e5a2842863a44cfa48541564f94888d5cadc858ad8a859d0f498e91d4ae42ff0839e4b965b3c3fe864060e505117988d30d96efa5b044660e2328f286b199ccb41c2ea7265cfc908cba0b05fecd)
(k 5 7 0x2a5370915c9531f16e3b88ec548aaa48a87b4fb366eff1418a9135489fc659b07)))))))
(br 102
(br 147
(br 131
(br 140
(k 7 10 0x13b48c5dbfc9ca9a23c4fe76d7928d762ac447ccb4b8a12555e19cbb4cc22d7a9147b0c4791f32d497f8aa899aea92ff578628cba5bfc53cecfe4fca4aaaa8ced461731f284cb48c740df390c59cc44cb0918ec7d2e1731f1bdae27ea8a8c80a3a8b48c8897b3947858ce4d74755f53)
(br 150
(k 7 13 0x28cb10bd1dd46474b658a3c6190135c5b2452e519bc809af131625263b4b0e25187716cbb28c474b151cfd1e22280a349cc74fe4e437b0c51ac55f3b08b37861a3a58a2d1e2c55f230de3f91e2935f3b89723a7f9fbcc1bd22518fe08b3fb045ca8d5f0b)
(k 7 10 0x4697a50a2c3fd16a70de7f8629be2265a5ca98c13ccee0b2c11e5555e94254d3f659fc23a774b90b4591d509292a7391431d658aa87f50c7532af06f23ccb4b850bfc2d97a50a3d1647485901589458e98c2ee22808ff8ea2d5f23)))
(br 127
(k 7 13 0x50cc52431f11d57c644fd153c9524ec932f48e962af8ca3c859390bd8f349234ef43292a18e91d406464541de871d4ac6291e3b86b1dc8f57c9455c8ad0c8f3a88f489434accf1fa0b048b8a12948f8ee50b05238ebcc42cc34762a42c19c6d50c748ed058224a8312390a333914b0127227499a2a423fc755ecb)
(k 6 10 0x235165f2952311a25b2558a5c6598224a88a8c4ba7e91bcdae32ca357c0423e52bcdae55c26d52509320cf39abb04445015c9014b672a32228089b255721d53229498d4c3fa433f9cb2d5f0b)))
(br 138
(br 127
(k 6 10 0x57a7c8ca3c2ce925e8bb5089f578bd30c4fa5c4fcc39c93eaf14b4faee33072821dd8685897172af339221fc524ee8fa5c3b972af8e976c109f173413f9218589fce4284993fa7e32cb)
(k 7 11 0x90b5c4b93e4cd3f17a50aecfe03e942994fd4c9c93ea9099b4aaf0b5788b93e1475f8e9fc4ee721c5ae172a38ecd427d86a91464fd5f0b96897226bb17aa3266c307f30d132bd3e9cd4c5195754d3f57c2c30c9135d2e519764fc4e666c357cee3307))
(k 7 12 0xa9152d70c148c11e65cfe4b198bc048b9ae28ccb3044cb5d5f0b0b323e977999632cb3057944ee1dc9346a5dd20eaa93145d879c7c9aba43bb152e8d60825d52f332c12e3b95e753cd52c117659857aa52e12c8e9dc24d2e8d60ba6823cc5eba49a98abb182235d262a5c80996af91824cbd9f95e8f12e1ecbd5d89f57ba436b2e32ff)))
(br 93
(br 127
(k 6 8 0x8991da5c1c59d2ab7172484ef087838abd0626b93eb0414babc9d822331324e4fa3b4b83a842de321dead2ded23e64ebd)
(k 7 13 0x6096e2473f6b893a44b9146d78b8b930d171434a8bd284b951c9c5e8b7579431377be44ed72505ae8e91d5064e49d4345c3b91d5067f3b518ef1195e9420fe77d04c347451a7e5b5f15e505199fcee2657d3f27d1d1654767ed723254b0c255862ae772333f9dabdd21225ccfc27e915babc48972ef03b9c4b79f88727274a444b6beb93f8993a4b757c742f4519232d89a7e9707))
(br 81
(k 7 10 0x5b8a4d7ce21c54a4ec748ea2e7791f122ef93be449c48cfd6e47445c1d5e44ddf0b1278f88eabe1619e56c9c5bc2dde1de9110b3bcfa4cc579df4ba293310b48d2d3f9dce452a265cab45ca4e2dd0b9fc760f41)
(br 87
(k 7 11 0x41c47c49e83137c85ba4e77d05fe2e527858e9aaa441d5de1f47ca16753c8ff42c228b91f6170721cfe1373bdfe16e77d4e0e859e52218685c1dd2282ff90ce4748b0cde268581de6f2144dfe5044c89c9e68a0459c9e5234b145a5ba60e17265bfc5bc2c244f3070a4d2e0f13484ea44c85ba54b1d)
(br 75
(k 6 9 0x5b9de47dd247c74a820fb3765b3cef89be48e91d91893a451da091d8993923e8e9dc8fadc1e67256d5e96ff0913c8b917293a442e67287a08890fab90913a945444fa798e8526971d898c3475d307)
(k 7 11 0x47d1333c89c1c1de821dd4190877a5bfc42d6e839fe779070a1d263aff20f0b3e4f23e43beaf634ae261228ed064327043c75133a60e679271f283c4dde48d4147456a3b1324247453a44ba29cf228423b4393893ab6aef943d2dfe8b))))))))))
(br 80
(br 140
(br 126
(br 87
(br 97
(k 7 11 0xcb4b90ecd11b3ad3e5d93a23621d969f0fabb66c54289d62c5063ad3e247272c57647c6f24e8748a54289224f88118cb28e69194576850857c91b47c93bfd2e17648a542169a43c4e0e12eff12b0775b14144b323a5b9d816d2f2747e364f52f10b132464bc85764852f41d1f7587f8918fcf59675)
(br 91
(k 7 10 0x9b9de9395b7f84fa14c51d6269b04fcbc4bcddfe3a52f83842a642650a25d3f5389aec20e823e68e505473982c50b3114144662974fc6c0f2439a4914752a3e4b1429133ab2c3bd763987316293b2c8e8833996e7e24437aecd78a85d86b93c7432e4e16576549a4b1838e5162bb23a729cc90b2d2f3b)
(k 6 10 0x8994ebb1ca8719a334651d49521576ff0ff5d91d2ed2a21c4eceb41bfd8ab122a4298a2cd3633418d9a91a5cb38d83a66e9791391c1c91a6eff5d9d619425d2343a548526e4c4ff9e9d5969f)))
(br 91
(k 7 12 0x6bc6c83c9c32e3e23f4b8e8874841d52243b2e4e9706b8981873b5062a729ce4e5048ac4cc314d0eb4139b5e36394951fe6193e754baa47785e9e6919389909777bcc47cef32a1e3a2448dc1d3f4bc4bc918abbe264fd2f2971f6ba8c898519627312e7f23e4e4542f4f917b1589a7e5e57d3b23d2f12d89a7e0e454e520e97c74a5a5e83b0c25e674b6ca54ca6cbe2b137783e64e831f34b4dc9ba5dfebb)
(br 107
(k 6 9 0x25c9f0cd8f9fe334e59b8ff53acc335febb22a1154592f33bfd76bd25e28842a2e0e598754b8ff25e19dff130ea42ba576c3)
(br 127
(k 7 10 0x116c30bd17ac32cd16cd08b4ac3147593a7ea961966971620973aa9d8629d66eb0bd6684cb34bd8a83ed950a29c974a8b117a58c9c9709561a9d3a10a3aa9c66a5cb110a4a9373a93725de69f12e9189f9b86910acda4a649886d3491566af4cebb)
(k 7 12 0x5891e53b364624459bad261d6b3438bb177131666596344d76cd3ad3e27c4791b4f91d0f28da7e65ced2ecd19a978cd4bd2225ca78e92f4fbac29c91a551e44c952153ebb61c1c03d93ecb4a89f8ab357a12ef30958e8e52c44b922958990706797c559a9f5d824683a1d0a2147533c9c45b3493a5e23c677c9573d88f19c97a768583aed86ef)))))
(br 114
(br 131
(k 7 11 0xaf24c579133ad769f15ecf0d2529ae8e89193adc33d3b57976758eb16e438af67a8e9615e5da7c598cb57b3c4ed5e6bade662ec57b2c65ade4f1110e336165988735c2bcbb24b3457977131665dbad3e0a5c2e76af2a697c9c41b5d6e850a35b9662b2cb23b132165653e67d5ca72761d6cb97a27155792f35c9793eeb1e64fc4d7613748d2f3d9634dceb4faec5390b8aabd9a99)
(k 6 10 0x5b99e1dea32951d16e67c9c27d771388bcc236d75984bd3f0d75752b2d1109fb365e4fd1565a655e28c4fd4a8aabd6f0b))
(br 117
(br 131
(k 7 12 0x5da5413e8561aa42bc4193e18d22c313ebb4a8cb52861abcbb628b130c619175da7d0b2d12f4f8a35992f27d76244bb10a9f13f5361c5429cd75896645c9fbfcb15d87f8859fa9c2550653a3c53b2d8629acb25429d863d89722d96a51665d91ba68bb30e5a851499492d4be9a4cc553ecd)
(k 6 8 0x2bd0acb04faee2f1125e10e9109157b3d97150954dd5e099598992bd8b1b6bc2c455766682c4c342c845d92727ca761b343354e1869127d5e5dc5596ff))
(br 102
(br 131
(k 7 10 0xa71fe47646af2ec2955e2451d43b2c24516106af25d9621576c3091378a72bcd7858af266bb11f1bd2e47a458610a611dc91a8f330d7266c34c4a6c4cc65ea453f1b1226b97610e74a9a91077d34f674aed860cb61a5c3fcce264fabb2e24397a9491b226bba6a44535762ecbd659d225ebb4c9fd3f15)
(k 6 8 0x1aeaf0af659af1509d97aa72bdde2f4b3116a71229f14a4cabdaf1b15e5d8bb17657cd425d86133235dc9dd22ec132bb3dcd4162af368912bd4b2704fa2d8627d5e0da995dc5596ff))
(k 6 9 0xb79391330dde6bbe43bc89a4434a5eaf35d6e12f3e923134f848a1427d0b1326a42ba587071136194b4f854c4c89a7d0a2f59615244cfa48d3444ca2855b8988da3cb2d070d23ecbd32ff)))))
(br 145
(br 117
(k 7 11 0x12788cb42bd371530457866ac4bd29c5ea7caf6bc2c5790d39497c5457c855a47490cdc43552a76092115b151826695190a344f522609162c4bb478ad21a8eb050e53c9d96ff11332c4a9971118a8abe55e27caf29c54532555457cc747cc55fefd)
(br 126
(br 87
(k 7 11 0xcb19a335968917666aa44292a514911e4ea32d0ef90c54383393f31484ea4f4439274d4eb130d249d0b43c44a3c855212785cf412ecb9f9454c6ae116ad2ee4f137cb0c395121b43fd7685315f2b106b3a81947d93c85ca2433729d6610a4aa7d9a4dc97c4ca741c2af139891390bfd7699)
(k 7 10 0x5491b66a7c182cb45bfc6099a3e427c2b64e8745aa586ef0bd7f854b0ccd8d8cd0651de7539916c193a9c244ea669626584f8cd3a67eff5987c91d74c1c288eaff61a5c12a0619ad35d2c34784d5d2cd12ac31ca96c4d3e49c4ac1c22c3ab05d21314ebe5623947d33532972de264ce54a9c3e4854551672a7dfebb))
(br 114
(k 7 14 0x41cff20ecf17685806b368b7074bd5e41d76ff93a642655e08999b57a4b05ff15056982ff5491b98c34236d7077b04cb4bd32af8583157657a642ec42e2677abd3255d9ec1025d329f5dbcdff210d78d8ef13614ac193b3d1649c65bbd2e11e4fc1cd75d85253244d8a77953071492c4a4a664e2c49990c2d5f11)
(br 102
(k 7 11 0x236d71de0de538e9598e94fc6dae4448e93e6bc8490a655f0b176132609e7493a63a2ecaf23a31576c115e2653549d76cb12e5dba44b976f39082949f2655e5db2c5db062aff08d748779ecc30a93bcc29f236521168eb0c0b145d263aa714a6b843933498eabc3fcaf31aee4f07)
(k 6 10 0x35c242a8a6d3226c4cc9d96ff0c3478c3216a5539de435076790b216a5152c333d5e42c10eaf10ec344df2ef129939de22c26d9e9712948a42af569134844dbe63a1f49b2f4c35dbfe2ac1)))))
(br 155
(br 126
(br 91
(br 87
(br 157
(k 6 12 0x1410b1a289925f11504b13e88945497a2b41054ab4bb3952e44c84d222a69177134bc72ac66369115304d25153109e4392a692892145497d15534911d4a828ab62ae9)
(k 7 11 0x1f28ec4d212c4254b17c92f2c4a22c4f9a68a93aa0c27cf21f31b2c513a687ca628515b154ca6c6089512a6322a88a427554828c55d2254a292f0e6b198a144c4da4b913609f532bb1f244d31288b144ce9a68b110af92250e224a0a22793ab2c348fa988e535d3128841cbd133a91d1dc93a6303438854545887545626749cd330b))
(br 93
(k 6 9 0x22b212543ccce9684bbfd831322a8e8978889790836cbc3393f132c662454ff44d82991217f90723715306266baa430491899ae07d4bb05fee9)
(k 7 15 0x23e8d9fe4c88ea1c3ca6e929709323b131ca8ec84474eae939872c848eba425c3fce64b8fe9912ee93a9e7133e81ecfa3aa5d030ff398754b83a9ca3a63a989ce17274391311ba0c9cf91613aba52207926931474bac50f24cb9536c128215a7f13e13e859d4e63d9f490a8291899270ada4c5495a7679c85fe2163cd0b39c9c4fc9f41889d052139c6daea9)))
(br 87
(k 7 11 0xeb15a72cec2ee268a890aecd21771348515979f21365d9d7498ebfc3a9ca4bce9598d766c2c7291d3961649c72cc472c8432d0e4cc75feb1226838215336b66866c54ff29a8a9f3134d88ea2aff14926627075d9150ea31c4c54e27071f2448893e62aff6589741c48be47c88559cbe36224f913142a2acb262838998ab3446e5e748e966ace169f)
(br 107
(k 6 8 0x973aca914e42c7b23642dd6a711b3da7d9abd1d690847616eb439d23a488a144397b1546d9ab311b4c8971ed1d0cd33c55febb)
(k 7 13 0x196930bd758bd6091d18272c0c90a2a8e98272bac8aa3a3a53258a5d661494859a995dbfc5e962334f322a1823352e9990bfd76ef041d16bd6688db356622acd1154759a3a549264bd89c1c98a422663a264a98abfd769f1ca8e893b049f4893b42dd609998c2c5da369f6685d8bb396631317625607210cd59927395820e5a4a65771d19a12e75265825e860af440cce995dc55fea7))))
(br 129
(br 91
(br 114
(k 4 5 0x25692ff4c47794a1cc43b2d5f11)
(br 87
(k 7 11 0xc15152110b46d8296a8a908a2c444392a4c545979d315aaa0c1d21e5967f8a8cb1971590ab48a915858638d92115a3a9293e4bb154d9211f215b2f54e5274c55969112d306221969718ac19093b24341197530369226f65cbe2abb)
(k 7 10 0x11512e1e4698abfc25e421df214bc851e62a9b242227293a62a910ad1f488d1456c56264845d88599c7956c55fea9122748455de97a6e621cc8da169126cbb938455232f898489135dca5210ee5dc55fec1)))
(k 7 10 0xbb0c1948e93064230497ab62a3a57665bfc728e56092e454094b365e998abfd76ef08d378fe1767f2a65e2ec6099a75c2ca9091335767f8b8cd3942ee42e919a45576cb2428ab05fea720e32ca9978668cb52ca44bd332114302b9fea6cb4bd33157f872c444cc5616af))
(br 117
(k 7 12 0xc567b0460c5c658af08748949504f2cf56c546089922aad6b860cb51557c2c4555e47421e5f154855a4a52119a97c758214560a4266c7443843932af2ec43ab4fe2bc43ab5371565bfc2274115e5da64438ad2edfe898bb66d24fe132af858c35488aa642e95a4c8af21d83591822ed3217660bfcc3938c185d263a21c2bcbb2a62b2f15f130bd539661ed7661b365307)
(br 114
(br 136
(k 7 10 0x2dc22e9f66aec314ef2dca996abc19ac54f8af6796f33196276732ec3cb2d6e0fecb22d9f27159968cd19ad78d86588756abc658e6b793c2c2ed624cd4a4863a2ee262eca7196484e6b70cb4b916cf9381ed075da7d9af3)
(k 7 11 0x99292c116e32cb7a4c541e73f4c94960844c8733692c1149a5a5eb78a9530f64db3cb7132276b7265772f1661cc975b89b2dc9f22627f498ea6576f390bfc0cf2dccb48b06b20f21e64e9919ac1a483c96f3123a19e5bbfcd22dd4a4ed0b4750e30433c9f65a16af2ee261828715e5d9de9966d262b07))
(br 102
(br 131
(k 7 10 0x45c2c116ff42e3aaf11d85874c7516c3085a1c4590ec38e9e6cb1e63bd86bb1224c9d31b17a6583fc756642c9957848aa445843b2d5eef61874a4457bbca907b5995e21d29264bd659fd3e1ec19d329f099ca53e4a5860fe4b0fe7b0fe9f4cbbd7715)
(k 7 11 0x9f8db5c4455e2bc77a45118d8d718274932af8ac2c3cc5dba4bab063a1619fb2c618975d966f30b33fa4e548b32ecaf9aba42ee8a9a98ac190877aec4a5221de9930d76c10254fe9927d5e5d98610e4f932af17a27ca99ed32bb77b2e2aff))
(br 96
(br 138
(br 127
(k 6 10 0x658f645a4eaaca4a0aaaf913649d96267617c816c659fe9675a4c74253274392e21c45b0d5e32c34a669b25c4dabd9ead15790a263be5e1fd7a4a4a96183f952a4d4c90c9d6ebb)
(k 7 10 0xcf4ed5310e22d9e5bc74a29772f1964982ed52af6187f6783baed6f13063618cf2dc8db0cb623acf19ec34583eadd76e911b6791b5b843b0dde11b5babe5e0af3fa4ecf11749d4ab7748af15e4893624caf26c2b66acb3fb3c236833f92b09367c6d22b789be414a7f2454e23a7f24e915b87f08774a455f0b))
(k 6 7 0x44d2122615ec3116cf74c1c3a63b0b186679354756e2be5e14b1d0cf61cd5d25145b98b1d15e5b85796d9e33cb73fcd626f9))
(k 7 10 0x1d257a269f13e77a7e4a4e9489134bc3b93e9fba55eb71de9789a98c48a7dd2c309b0f2ef4c8991529f1df2f13254c4e0e3bc77af44585124e779b55e3ca65960974fa5e36a643395e4c50a48ca44a92f255de1ed5aa920e979e56eff)))))))
(br 126
(br 107
(k 7 11 0x2dcbb2bc8da0ea93e4e918697a3a2dd2f728eb16eaf85d240af62cc6164c4e98d8c33a41e56ee583a0c25f2785872adcc32f4e98da9c3ae163a63617a8ed245dbe42ee3ae983a54292bb5e91b2624be363da8c9d87385abcafa5ebb5b84fc1c9706f97aed8713)
(br 119
(k 6 8 0x79c4d7657a7c5daf47291f46d3b57843d24f98e8799776910e5150a23a8762d24a989adc2bcbba4860c4c5257707549f2c3)
(br 131
(k 7 10 0x48b0ceb1d6951ca2bcc3a48c37cb2c2c4f95b93e27dd62ec911f2b117a2ee76e961c6c9787ca456e244bb618e585c9c6590e12ac312a87a4843887a4a55f215e1619db0d769574c7423a4f976c5bc95216e579764fb14e5988af2ec4ac74e5a484ac74095a6abd8625ca6a556e4faedd313)
(k 7 11 0x42d1b4743057713062cc6163a4524f99ec2c60c4d861f298c444f68257e624ac957cc6c304f99e8af98c2ca49d2549824c4e948931069a4d35761f4694c5491766f79c4d6f2706321e1624586254cb21c974f8c32bc62c748ea54524e93e55ecb23a304a92929779c4d6f1f))))
(br 129
(br 91
(k 7 12 0x95c4c33cef8988352862c9c949d262c4d2210ea512926d4689b163ac127e97885778c10ba74c9c3f8c53a4de175df134888f49d2f3bd36bb0b11de7998a4e4c5498eb942a3074c50647483778f91224a8e631c749d8a0cedde93a5e838d877a8c93a6210f3177a0e16252ef12285122c539536525133bc9991548a425d5d83c90abb0cf36c748a82eca4f93a52a4294a9139596af)
(k 7 12 0x47aec49cde43a8e10e7f10e3fd44a949e5e3a47f2a45e982759965dc9d0b8ba9c589270cb939532f19693c2d0eaf10b21d8249843a16cb10e53b04bb5ebbc28c43922cb3f9de5998a10672cbcf928c8384298e4ecb5788512221dca52a3472aa421dca488cb52bbc48489ca52225d4a57b1582cf))
(br 131
(br 117
(k 6 11 0xc32828e82cd4e65d7d0e0bb6590a9f978c18b9fc608c1448b310abb306528d1410f260ad311448b330c72b06b215f153948514ac1a4c2c6086690a9544e52c5)
(br 114
(k 6 11 0x304b48c1accc4a094167a162bcbb11ac18ed24176b71ecc244c5b9765794643bbd822c4bb1aeb73c8b310ec10c542d0e3159eaf448438d2d72bc5b88757a267d3355311)
(br 102
(k 7 11 0x22ccb23b3b176f342c3a63a0b665a5de625d224a4e95db0c6288d7483bca93149248a7c244a720d1e51d5e20c91378492453ec394c6c42d82127949df2f42d7a1967f3bc599965dc5d0b4f85dcd50b1224faa44595e5dbbd8715)
(k 7 10 0xd70918ea269f0a91e48557895215ae0ef2e90b293a522b71520d24fa6648aa65e276430b654cd48574b0c17b4125e618b789ca4e9488e90fe5b9d27d292a58e83bcfab725e74b0d7624cb7122cf1276795ea311d5b9864759f1319e244bb10a8361ba636c1))))
(br 133
(k 7 11 0x44d315264e47e36b70a38985bcc636ef16e44c8752abc6594e46ca3779110854fc6dae4749f35d5ecd14e779ae11f3bd471d35c54839b0693275b91132cc112721e92b757b9421452b054e3055e2141e59a57c45aeeb)
(k 7 9 0x11733cd73bc628c52cdaecd22619b3144e2e22727678a51771d177271771377b945ba2e474c37788e9971f09128e4eef0cf95a3e2bca577c6d8247c5d987270cf93c44234bb428bb659822ecc193c5dd6f9))))))))
(br 75
(br 140
(br 126
(br 127
(br 87
(k 6 10 0x10619a993a8994fa2c54d6e9b1539b823d325b88558d4e4e25433a7c42ac466a7a9991aec4e66e48646eb1325b8992dd22162b741843be4a9adc42ac5773b)
(k 7 11 0x29b2b0c34da56791869d0e961a2c2de2a2dd2a13e3b9266762d2c6b98a1a6922dcb19dcfc2c54e2928faa4b16188559b3433c9f5c962256a72a4b16191d47d3b4ad66eb12a137abd649da4695dbc7d1664f89f2c6de3e9544deae67047ac6ae8b2ca2c6da13f37aca623ea750abb))
(br 103
(k 7 12 0x11b2367944ce919674a541d616e267d24e7589389a458a0ee34c6c9da273f22249838a267d254d3270914ac7d86a9048d2e3a0659e52a9b1368d99691938912a4cb89adc19cb704fba52acb89862d243396e950729a51d2452acb8f8752646b93e9d0c327d22c5202489594fa5636af065a7491c54f249d1f4389dc56263ac899ec49cd219727439ac3ad967993e49c4fa72eb33c7d2ab9)
(br 91
(br 147
(k 6 11 0x95cb4e52bc8f93b9f8755498e21c79a766b7291b1633b579cc277674ad5310ab19693b9f89b2e5ca2433b57ce42763a875a9abd2acb)
(k 7 10 0x3953b5c9871b072cc53b5c9153949b2bc579725552a58cee36ef236998cb2a6af98865cfd4b8e848d2c9fb0c4a859d2dcab912a21562af9dc1c32d3e489e626cef22a2967d72ae4cb98848cfc48c6c21d22af27e556361866524696e59d857ccc9dcfc3a8992458a5d52a1332b245cb4b8ec7c4b53346d3e27ccb9f8579d48525434926428bb579f5df13))
(br 97
(k 7 11 0x2eccb1623a901244b62c53a10a952c69b1b0e9538a93f89d12a20d0ab1478aa9cb3b9fb1c9384f9e4e98d854a7e26d708b93a36759962ccbb0953490ab1478cd16266cec2c4cdad8b1336773932e7e14796c6ceb0cd254eebb12319a74d1d768532d3e12a750cba3a1c46e8e9195393d3427562275964e4bb42ced5f070a9a48729e648aa448d3b75a36af4a84f922564ea95659150cb4e90ee5255731f)
(br 79
(k 7 10 0x5dc7465b341ec65c8d77133ac13179c4d76ef04ac7c8a9cb315c865c7c6590a91c6d9a17265c7dd6c70cb91a363ad1b246564eacb8f8bb46c89dac668cb89c8ca69321d59675d4e0eaf07d1d58a13262c6d5e1ed1b15f25236e55c8c52e4598e55cc7c18aa92e5162e69675c1ea62e5e6d7)
(k 7 13 0x31cbb23eb30fa59abc579deb116621c53976cd638839ac3eb3459a1d5e08f75b1c63bbd1f0bb428672150eaf58c8c599761de43ae442b5d8e172ef58bcc48dd6798b91fe4e4ee7e0b92c4b34e8b372872ae67f3b83913167073cdae2c4759aeb3146668d78a8a9a8c9d72ae63e2c48a9cab977854b348d9d68527a66a6448513328ea21dca47d273ad1b42ced5e93))))))
(br 114
(br 131
(k 7 12 0x21c5191f65ae44ed46c70bb2be263cd461766591d1d69d9ee7317668b92ec8facc1f6762463aaf43a645c847e96b3438af89845c1cebf3b3eae5469309f9e7135d8b32bccb488659547b1975321d173cd460e647ec6b935d8e75a7c0cb48d2d0e52c798cba9c9c9c9973b4a8b9087a5c740d242cfd1f528730e71f5cced46b7)
(k 7 11 0x5b9664d849d2a45d1f46d46b7528ef89852b3c4ab1d8630d1747e1af308f5288f42833cd643c9d3216f271732317232d9b179c833dd72748c27d9b17929174b448ccf57867a3d862956f27888d724c638996ba7c9dadc57d8e6bb0c2553b5b8a561b3e3701))
(br 117
(br 131
(k 7 10 0xb92bca30859ca3e2155eb112d59941474b157a1c254b119659b36669f09f6691d176b127e5a2a6a30f68e94a54d3ecd19a19a7942ac6731704faee964e5622cc58aec9f66bfc54896a3cc511e8f848c7caf9c93f674a847ce242cb4548c542ce5621664ed1e4e50a65d7c2a68599a7c93bfc0eb3938a9265c7d9ac3)
(k 6 10 0x6785d99e4fc44cb8bcb430ccf8d997150d733e3624c47b1cc31525cb3e4f0124266921186cd2bd1eff))
(br 102
(br 127
(k 6 8 0x8f0c55d95e4ecaf47c84578c55d84cabc4ed62bb30d1f270b15798610ac32c57627cc38ac1c6194b5797611f54b0cb32ec6193e10a9f4cabe42e9)
(k 7 12 0x117047c862f2514647c4414b3b48dde8bb2c21562276ef49818d0a91b5d3e61c6c46e468b8c72bd4a2ec2beab2346d622bc44cee5c8cb48865a3e9951a471b4f93f4d465d4c1533f3d9973b139af8af9191f2be762c442a46af5d843abd1f65c9c809764f865d1d292aa4691f0e3473bcee66214cb063428ee8f27e529bc429969f0e265c7d2227d2d47c489773b63c6d8707))
(k 7 12 0x30c4aadcd73bc3ea82276af13f9da456e27c27d0b5f3a587071321864fc4e0e1f43ea543ea456eff13e619261630d9d996434919862c4c39dc1d019c89d9ae47d8707404628f327cd752c455230c4fa94254296beb193c049d84fd653b26ab13a5870728e67a763a586f996832de66189f3cdaf0190835d4674be4939ae61848adc48986959dc1e2ac7)))))
(br 150
(br 126
(br 103
(br 137
(k 7 12 0xe54d98a23a893a4fa53b0430c9f11d27d12673a58a23ac56084e9224aa1c810d69f65abc448e9224cb4a84da34c560adc6b8911f48a4a87d728e51264fb5d8aa90958e89aace650f61ecd695809531edaeb9)
(k 7 12 0x91a542e5d67785cd2ca34dcb3c04548955cbbe4f1147c2e67628d0193875d1e4215ee51967ca463e1726539457b142e6022be3e958ec0c5c9522dca92e42a5ca62cf4f230cb713aaf112c518aa9908b70d74764227eb247df2af186a920235a3e6bae52a23ac51ca628c53e522c11226baa54614757a7c4dd5f1d35dd31b))
(br 121
(k 6 9 0x2a4fb5f4fc58a3c618cb89c7c15223d632761b1c12a54c4d6eef23624243a264aaa5862368faa566d7)
(br 67
(k 7 11 0x359965dc4d6e2dc5d8cb618bb32e471357c9cd72464748ec4c8ea273b5bbbc32d6b8e89f35d861ec72a6ccba38af91c7c899131231da5881c76d64cd8630c58abcac8f9a5a7ca5c745ba071fa3881adc589666f080c4ece59a074f206588e540e268e96793abc44d1d5bbbe7613ecb296b311665abc5784abe492ae4e94faee4707)
(br 157
(k 7 11 0x15f070b11cab9638b91731318a5ca8c5cac4af838b92bdde41c28d73136ba4c9e91b6384a8f34f44dae4945495f6717254c4c254854788f80834a3d76b183b0c2c51d16980c6e4e12b030e53c92b1b474ac9532117713778618c34746f1a55e95172a30b92a603131065d8e55c84293d4157ac60eb7)
(br 49
(k 7 10 0x31c42abc195722155e9311f12b0744d727586717675a3685578c52ccb96ba7c12b4da3a2611eb116274c6cd70953a636af9389f11b54b5e3e4cc23df31b26619c20ecf4f8dac427e36e913f1383b0c5883c9d2916284195eb1429071ca8391f5cd3c1228f8da0e8fc9c4fc4c2ecafafc752ab7)
(k 7 12 0x15e74a4c255135c9d65787b227536ba7c8f90746d5e23e955c92b2ed6b12a5cd4e26b712a2a4850d72ee0e8fa54d223689c9d0747d62c320e3d863ae460abd2649c17685589534aabc4aae42eea713236106953957212a3e973010fabb89d7d6e44ce918a3150ab10d73948da2631e0ebb48cd235d72950a92028fa544951e62a3eb115e5dba6362a45dac421576e98385dadc5dc1cd789d7d8651))))))
(br 129
(br 103
(k 7 11 0x146a52bc53dde65ae428d4a3d95ec514a12224636a511d44ebe93a8d1a2351539435946a554828dcb132e48d99654d46a577844c9cc7522a32bc89946a562b045192a44e5628e761272033b3ea8cb61531311f4aae4f616447d2a10e5952abd96b7)
(br 91
(br 119
(k 6 9 0x5044d9771310e2729531c7488a622563a2ee275317690846a6cf22348889b3491a8ed7c394f68ed9d0e2443e98a832229c98ae52ed2b3b)
(br 143
(k 6 10 0xc15c95e51e4e671831d12a2e5133a426ccb93a3a959484e4e9bda6ccb8b84752a7b0a557b2d0e91282948a313679136b19896129651ce63a1969514d4dac64ee5)
(k 7 13 0x11d1627497665c9c658519625cc1e760a32c677078e818a6f5dc5e2659c7944cb110a26cbb379f488913a989b29491469078e962c512a1ca9b58a3c48ba64f5f0b19d89dae428cb183c7513af85b122bb32e4f3f0875ad962769510ab15d826cbb4a962749b410f395d9133a53665a464eaf)))
(k 6 11 0xc741cef23646d27638b3166608ff511632714a46962a91ca44ca348b160e2bc3db1dde9316628c9d235723955224474acd8a304cb0a30a9316733d48b1d4a23ac739447aed6317)))
(br 131
(br 117
(k 7 10 0x166b12bc28d725995e49d3531562931665c8bb2cc31ac4b99aa7c21652394bb163478885c9669f1728d2c6a22cc1c53eb92c66a2c58b170911768f052a3e4e46d9c5db152a49d353156257c5996246cd43794a589760c68f9dc9c245665db159ac3)
(br 114
(br 88
(k 6 9 0x2a438a945b95ec524e62949294af0f6b95b9b446e2e2ede60b79f97c5c9be76a32929c8388f72307b62c5cafa4ef36687b4edae2dd72c7)
(k 7 10 0x873bc34b04a912a51877b2d0eb917254865cec2a5674b4385ca9caf8988dc5c469355c95262ced469323a93a362a43d9398eae45c87b47672959d89d95f1122e255e71dac888a341ad4a5cd04a4a7219659a1c29662b0ced731da5adc6b8c73cd1bac86b0b965a1cf331e9623a5cc5cf3518a30b963c8c5dc5c5dbcd9a2e43e98a5caee269f))
(br 102
(k 7 11 0x2bc5798f2311a8ec5c65bcc116c721c7b91a2e11ebb79ac45d8429522158b29094b149221522631729c9d251653230a92c54639c5e369f252246be27d7b2375f5489f2441de53676285d84931d3f2912a54c566a14a58a022be4679a2c1d31d4068a11f016389d98d231b14a57b2c58863ac4d257aee4ec3)
(k 7 11 0x3c9222bf1d74adc2ddd2c30899473b45d263bc13ebe77c4c3e98a3bd174ed4aa35b8af57d350bb42ba58632d1712251a2e930a35291328c5b48976b71d2c38ab044f88ba8c955b89f2dc5b93ea313ab123e955c90111751a4451a7d4a1d29f6b84fcd4808a994d9c6b9271a41a5061a5775f47a3eb109f4a8b12a495afba58622e0918eade76a322e6b8a961ba62ac7))))
(br 128
(k 7 12 0x11f113cdae77c8c60865a1ccf0b16bb341ae4798c87589862e59eeb88c9c504c38896e7983eb04eb679273cdaf1313e798cdaf8930a50c6b147b0cf312661abc57e26295462c5ca0a558d7d8eb7938b127c49d1e72b0c63bcdae2e45c94a14b2754b1c4294ac12bee5678b7172cf24679a945cb94468a352b0427e4679b35df1b)
(k 7 11 0x89aa47289544d52cf45c6399a2c49b3345d99f1372d7c8994626e95a62b77299a4dc296bf2b14b316385394a15cc354b959f27051c6d2b52976394a560860952a563bbc4294a2c4e98b84694aa33a58223ecf16eef11d8f94aa323a2464ee916e4951f519d2c716e2de2e2dddebb8a88fb2ca30b18d8b92c54665c5c67847ac442a7e2e30c98ac4cf93c45d6f9)))))
(br 126
(br 87
(br 88
(k 5 8 0xaacd1022e5253ca7443a3e95051618c68f0f94e4a24e49f404f28519a1726d7290a99)
(br 102
(k 5 7 0x202c119c809731b0799c8809d46754b0c2e6365d8b965a7c9c8758e87fda49cd55762ed3e99)
(k 7 10 0x3bd072223ae731f139839398fb0c23b118fb3c0eb3cc7cef8889f33c67a544c986778a0d1d37679e6373d1824758a32c9bbfd3e6189e9ac4748ec6e6ec54c59e3bc779ac3a9e5332118a55cd60fac11525cab51655dd608519d76f9116a9618ad3acbb0798fb2d3e0a633bac4064e13eeb3c89f5cb2d9e15a3ca2ceb11693892ae5314eeae759ac459074faed3313)))
(br 103
(k 7 12 0x13a79254e909b32cf21967574b048f88715c9f8889b22290bacd213eeb65875b1d320e575b1c395d6cb9c88da4d1f74ab4245d244d8a23424d1362d04a0a4269236c39d9398f8eb30489b144a98ac388aa4888658f9673bd9632d1123665a233106588a2b1f3c9119e8f326c2b48d609ac9fb2c444f2eb8991f4449cb2d2ab9)
(br 127
(k 6 9 0x44e621328b0ca9f74aec3a60eb31662edf22ed633b19a608669d34d1625cd5d86334f359a4c759523ad4b5c9671f)
(br 119
(k 5 8 0x16249b34668b911b54b35263cc7b1262549db94f6b92768fb3562c7043a7d72cb)
(k 7 11 0x162b9236cd162eb37865ae4889968db353e13116266d3e366f0eb588b161a3e4e4f4952c4c311b49996cd9f93925427d72cd3a40f2cb4392a58879668cd1e4ad13a3ca7d73118fb1c1768561926658a7d2c6691b6198e2c4cd59ceccb378cd080ced62669d2c3478872e4cd31ccb065ce59a74b0e3e53d130e95db0ca5a4c61c7c43a266695a296875cb2d3f07)))))
(br 117
(k 6 10 0x8bce426c63c9e229d1ae6395e2bccba5a2715030d1f2763857c6c46d9a2bc2664eb172c45ae15e8dce45784d5323cb2d5ae50ad65c859f011764855e0a91e68ac517662b364aff)
(br 114
(br 131
(k 7 12 0x2c427d9a58aec498c5296828e8af24c32a65624f8c536877a3a872dd2c4a8a535d623bc58b159ac713e4a877ae4d75893966c6c5c8872455a5d86f2649328287578953358e0ff36aec22cde49b1d6327)
(k 7 10 0x44e4e2a582cf0cf19b31938a577b1c2b4a96798f0d226aba4a44d9615e65bbcd79c857b0477b2e422bccb4e42bcb13698f11938c733c5c99aef19e15b41272b163c9c428cd88b5e370117649a3e5788999b570c58982ecb6995885da659b3f929572af1305b57966cd1576793f55d66534498634cd5d5f216094b484ad2a4b310d42aede6ff))
(br 102
(k 7 10 0x6bc6c989af271de2c49f31c5293ed71726589f57bbe3630d57272cb2529cc6c2c4a5639aef308532d5e2951e2bdaf1193c043a63a2bcb331459bcc2ccc549ba64223e778af33a3a488af5db062aff176619014286b11e8b11ebb8891d1558ea6443ac430516c357857a1c45b0d9618729059ca51a85186cb13258894c9d864fabe3707)
(k 7 15 0x35d1724aff10167831526af30c80b3c8689130e033d3c8cf3be4233d07748227275788744ddef91de23f573c8bb89855cd6cf4e51d2ee42ff8ab041bcef33e7627d961bcc327cf986a02435013be22445019e93940435d53114a8a51177ca1a80852c9c52bbe229d1866baa56241c27cc333c93a2c34cb445d22544d8ad93ba62a1af0d0cb3ce4e6b8cb8ec0642c7)))))))
(br 140
(br 65
(br 117
(br 87
(k 7 10 0x11e658517ec8cd733c48ccf7e9973718e5199624c9f4292d1af157ca1627c23ebf2335c63b3dfb2f27e6588727ea70c558cddfaff1fe2727ea1d621624c529085394c66d97b1d260872765ecb2153e09f90a9ca3ece9515242ac4275961751e42cbd8707)
(br 103
(k 5 7 0x4893acb52b0c4ea22658c7063cbeaa6ba75fab9)
(br 99
(k 7 10 0x11f110cd5c962cb30c6584ea65722655213a652544ca15632f14e4bd7222e97a1562f923612661a3c5395258c6e760b1afa3d371553d8b1478b165cfe4613e4cae446c8db1526215864faa488a7642827a569362ac65efd0a99784aaa52629ca9618989aeb92a53e4b432d3a6699454a544b5392ee768ba156307)
(k 7 12 0xcd659720b1479ec875d93f042b354a0d2cd215628f25e10a65b367e9f61c1c5c82151f496183f50739a645894e855d8bb2e49da2e4f8cd2750eb165bfc28d4a4289f85842a7e0e4bcfd22ea3628fd28c6694b4bca933497a8cee498cd88a7d723f497a151107b42ac576d7))))
(br 99
(br 131
(br 102
(k 5 7 0x2be36b10cb9788f3be76589ec96a226592957a7c8d8b12a4f625457a74a2c3)
(k 7 14 0x15f2309d2a56210aaf2e526254b90852a562af5bcec4e89caa33b42842aa5d213a8f152e94ab0c30c28abd3a09309347ceccf4eb0cb913b4e932d79294d4ec3a676c3276d7428af1559d9f44e99e57a3c5499e276cf57ba52afd0cb5b99e52c4a86d74cec4ed2ab713acf27d5e4ed315c93b13b57952e9618a917254d2c9f13ac36bc544ed326b81ad6f3b13acf57849cecaf13e27d47311264fb5d72e5))
(br 121
(k 5 7 0xfd1af1b0b18e9ae1f4d75cc8c72a222e4e5315fb31048c9d6e6189dcbc4ec9d72cf)
(br 126
(k 7 11 0xf99da4c23ca2c333c24d9a16254945872b04ed0ac33356211f3b5489da3ccb57c8c25eb915f91abd260b1afa5eb914d506bea3abd6e44449d3aa6abd861632722a42a5b2f15f470b72c64e24c9f668b72c49f5792d61d7cc618acd35d322c4335627b0cd778cd9f9ca9315e395155cadc4fcbe4fcf65545493b1528b0e771b)
(k 6 10 0xcb6682c5972333e4e10ad71966bb962e1ec728a2619624c8e52bdaf238dc04186859692735e2af9))))
(br 114
(br 87
(k 7 10 0x4444f98667bf414acb9193f05161c8dfaef26e2de5e1399dade7f0b1265b923263374f89f2de16176a5cbc295972342d0e26621d4648b2c9315252922294915180ba5b34869b39ad2ab79d85192a4eb2d9f07)
(k 7 12 0x678fd0f6ef54888bbc22e22d752b0c29e0e0ff0713efd27e7e89f83a8daeb91521e68394a67c9c6b88f93aa4e6244c31ad2b32c22a83aa67665ccc455074889552c6cfe2173f20e88cc406b2970d52c2e5e4fe2e2972f1fccf085529733f83cec4ee2e52c214fe67cee0ed751adc4fcfd6b9de3bd6e1ae7b21c504996bade0ebb))
(br 102
(br 131
(k 7 12 0x4cd7a7f28c5884e48b93a368f26a296aae95ea9c4382f6aa98a8c7f4fb2c0bd7ecfc4793f334588f27e36c310e3d8870cb8a9faff4c8ff58847a74a761aec3fc8734a1623ca30de31a1562274951d25493b3312afd6187f17aa310a8d996fd4f92710a4f90f3313e43a8d4aaf)
(br 127
(k 6 10 0x1d227f3b4c97a2c596bb0b136abc17abb4c9971517630c52abc92a72bb478c32ecaf748bb2c458abc478b11a55ea565c9c5e99629e4e17aa75d84ac9c589b454c555efd)
(k 7 10 0x10b2311e51996a510e0b19192f2a4b19fc6d2661bf48889f9ec28d4a9f8d83da7c2f53f1b7e89f06d29636295d2af85b5c8d996518a313e5884952b2d5e14b2728c5e9762955f1b093c951e24727aa857c9d4acb8081ed5258b0cbb14e5d92f51af45497a58abdfaef)))
(br 126
(br 87
(br 103
(k 5 10 0x2dc4ab2d130b74d834cec32d3a5983ccc13a4ac1c48adca39d8a3459362559727)
(br 131
(k 6 11 0x21c23ce94aadc9f09db0d3a0bbaca74915e9645e861c6d3a1ace94a9bc2556e4f84e945860f930c9fac9e45926e692cae95ea14288e936869548a9a8ebd0514ea6f3b5350ab1)
(k 7 12 0x2ec4fc6c4f9474bd3f29a9f8db5c2a6bb5b8516193f3e44553fa089dcfd627cadc274a2c38d88f19c4a98ab10aaa749528b0c8da4e472709fb0c4fd1c8aa7eb78987cb0e4e4ec89af458b2e46ef1520ce695e93e4fc3a8b14288f4a88f62c9c618a910a955bc54a21764288534af44c64e2167eb70c593a6232c255965bcee7eb13692f4ec42a2b370b98a88b32d0b3f0e923e760cebd2c4b75dc9df2ff)))
(br 93
(k 7 10 0x8ac4c32e372705bd7c8acbe26d72be9d8e925ab70c32dd0ad79782f48558b0d1f070488853ec4d6e4542c4952762693be44e9132550a58c1d86ef12a2a8d731435d3a35e92990ceb72c50a0a72dc86852449d14e5891629c28ab248a3d3b275e84aac443a7596ff)
(k 7 12 0xd713b8aa0e4ac6b27e73938454fb1313eb913ed78dadc5b88541dae41c35d173f1af1b2f8f6c30b92f60e14b3cd3eb96b93f0b935d3b2f6372f0f91e42fc6ebe26d1b9793b9fc9c968d7428b95e96729a2dcfe77070fa8ea62ef5b82458a4aadc26c154792768f4b4fe2613a9b1de316ba9193af59ea3)))
(k 7 12 0x10a7484c92a48c9d6e30dde275aef905ecbd0e03690a6957a549912f6b95ea92821328597857d9d3f9da456e2a442a749161c1c428854c8a91324aa1414552af5b8990af48c1c26495428f249d22b75e84c92a48add96ff))))))
(br 114
(br 93
(k 6 9 0x44c97c34132d7919664bdd70104392b233ad8e3adae30ddefd14e779173ccfe4787f23d0e49d4b07f1b53251b5d6e1fb1318ecd085af8cba5bad3f07)
(br 91
(k 7 10 0x4ad3b32c278e71b26226c4d996fd6794a83c9c0a52ce5f1b619ae06b1cdfacf0e70793aa44c859a65226190b4d87349c43a1443887254c31152b1ca58a98890d42842a966226641d0b9f9cc3f63e1327321e0f4b8e842c6c8fbf48d85b24c4c99e6ba5c1daea3)
(k 7 13 0x458fe679116b8f321679c458e46c7ebac27eeb8590d445e63accf7eb1d4e26675c4467bcc758538fa670b67b67bf552c310123e30e3651bf59e44466c6c19f1b3ae5efd0994f90167a3ea36b853cbd110711599da16364be4a19b1b88897b0de624297bad330b038d2d863ad32fd6389db1c63b5c264ba4fbac458a92154b75a1c5489f06b9db3e961aecf2d84ed0eeb10ed742a8c388a310aeb4fb360eb3)))
(br 126
(br 74
(k 7 11 0xf3618871e6cf0ceb75caa43ad3e1d6a761b3432c994ee0e21ca775845ac4a79182c4a79199f1d338cf3ad3e1864ed72cf79b1c27dde32dfe3fdd60874fcb431c8f39ceccb8383ad3e46d1ec708f65bfe46bb)
(br 146
(br 89
(k 6 9 0x1768e8c325eb979b1c244f39d94b8eb3c04c956972f6393b8db5c3ad2252ca925ebb5c849d2e3a5253b66c1c66893215d61ae43d5d76ff)
(k 7 12 0x12349b346590a6694b57d231ae5b21c8d8cd639d6a754b0c2aaa76688eb0ccd63ac433e4e2467e35e3626d4663adc3493b334b23bd363349b658873b897bae861fef925e4edfeeb0c35890e66c1d1e41ceb6baec4fc79cbd8e21d9e14ecd2edfe49ceb13e79b1c4f98e54b3e862a41ad521873b33d4e5b13a4f9dc668cf7590763a4daeb9))
(k 7 11 0x1669d04ed2c2749f2f5cb1c59a8c4c99641cff13f2f32d0e51aec5c94653966cd1660f6b36688f9233b94ec30d766acd5241cff19aa719aef107a599acb5d9d435d8e3fcd75d85391e619ae2c5fe48aee0e41c31e3e83b5cff59848d2f5d93ec717659b5c5dbfdd685)))
(br 102
(br 131
(k 7 11 0x91a2cc728ccb053b2dfebb0b6488a75d85392347aed8ec3051922a7132c735e1623cc761899176851725db2c4ca16a310a65b1d3f1b06ba3d8e2ab3123d4e1c4a724442c043886f42b5d664bd173fd762ccbb21c4e90152a3c378872ea9d8631c6195598a9d964fc8899642d7c4b686214cb9f9bc4c8b3428b965d2d3eeb)
(k 7 10 0x17665c9c2ee4a2ee361632529596ef246445d648c9f8db5c77899494cb6384f94eef1322653ec714e5993e1664fa149963b5e3629c2229f4cb1c2649f8db5dd70b0479672532d7614ac3246bb1235394acb9385da764cc945c84fe2e9f5d88ba3d6227f5530c49d874353b2dd6ff))
(br 117
(k 7 11 0x494838cf92a4c2c5fe3fd4a3fe4acb11b4c907928ff10b1b13542a3f0713352e0f11aeaa44fa5e6b8cb1668519688a4abb8b85dcbccf8088890ac7097accb142b5e1627453c0413a8559946d714a5196653a44428b9a5a7c478a76195f038d750f4b4faee0f2d099638629665dc94589255db2dfe1672514ecb33e0321)
(k 6 9 0x3cdae61a142948586cec85b2c529079384fc1d864445289959c2c4fc1daea924e619ae295e64c53b2449d986f3262d78593b176c335e0f2d046d0a928b379b0e1721))))))
(br 99
(br 126
(k 7 14 0x1d2c3152eb2e4549d2cd0e9619d666a14136ad3c89930d6248552335722c5f24745895a54b0c54b35d33b0cf749665897633d522ed732d0b12e526334b94fb2c8fa4e484b98e8cb2971f98c2c979524b531475d2163315c84fcc59b071321ca5997653a653623c4acbc5892b1f75853cc4a9618992a59a1e63c8cd32d148fa557311)
(br 131
(k 6 9 0x8f25a32c5dc453a832228b1726b8a94a91d35ca91766bcb56223a6bcb5d2264e90b659ca59b1b0f24a844a924cb5d622144f96259d2458932a4c459ae5)
(k 7 11 0x3051b25ab11aee912f2c5d6274589e65a15aeb60858bbc2c5caa5152b9152d71662cc5fa79210a9a7c6c5dc9d1e4fb35e71109b35cf22a5621af5174888a7456b04b1759ca3948790c344463a2c4cd474394cd2a622d78d860a4d1f24a60cb496c45d64bc5895a4994e47a5f119385265e77a1c7592f93a66430b)))
(br 117
(k 7 12 0x335218892d3949d3352165aec306521574390d4c53e855d84eac48b93abb09d22d62568b11329d5da1c6688745d769f65bfc444cb5d8fd1213f57666b2dfea718a3349f5c92d0854cc04969cb115db5c659822b4b9186a91132e54a56952c1808ad186a909d8982a66b1380ae5facf)
(br 93
(k 6 11 0x9f0c322e59b351e32ce519a2265c9f28796819d0eb965bf53f0714e3ccc1132cb9084cd57438da21aa4bce4285728262a8c1df2850abade877cb2dfaff08f0da9911f073fdcad7)
(k 7 11 0x46c45b3c7facc4f94e11177c9d0e22c909d31b67b0c7f85c952c3778ef8d89326c49cff54a2c4845694ae9498fd14b014d8b945c6d9ec1054936c1678fd61880a0e9789b30e42cf0b354b5e3615a2c4a921d86ef22661a7c101435827eb0d523f4ff41d66cf45b9432cff1729f0889fab193a9d1610159c1c3a48532e0e9f099222b913ec333a9c428b61cc5b88b5e36cd)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [104, 118] [100, 106, 130] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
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
