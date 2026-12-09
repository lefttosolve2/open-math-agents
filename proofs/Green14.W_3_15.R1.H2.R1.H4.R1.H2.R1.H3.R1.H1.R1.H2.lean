import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H3.R1.H1.R1.H2`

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

def rootR115 : Nat := 0x180040000000000000000000000000
def rootB115 : Nat := 0x200000000000000000000000007f100000000000000000000000000

lemma r_bits115 : ∀ x : Fin 218, Bit rootR115 x.val → x.val = 115 ∨ x.val ∈ ([102, 116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits115 : ∀ x : Fin 218, Bit rootB115 x.val → (108 ≤ x.val ∧ x.val < 115) ∨ x.val = 217 ∨ x.val ∈ ([104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed115 : ClosedState 218 (rootR115, rootB115) :=
(br 93
(br 119
(br 94
(br 80
(br 146
(br 96
(k 5 8 0x94c3c226524ec0c4ec2449d3b8c8979591226efd424ef1b12e4ccfe1ccc318d12ff)
(k 7 12 0xc92743fe130b12740ea20399c5db410794490b3bd46362261210d40ea2769e44dd130921a545fa26e85a2612544ed8199ed2a5089545fe4a4c72761e3fcc70f69d033bfcc744d46064dcc73fc4493a225fe63d46134d24e1131b7f8a8c6e1a87844ca5518195d1fea3d353513b650c73fe9a9ad46133f0a298e26d470d1464dc2e3612e3fccc4c9023fb1c194d240a8e12cf))
(br 142
(k 6 11 0x2ca550519fa7fcccde849f66199461a123ec51a9d2e3ed9e46c8da9cc34260e950ee43d1b19ef14249a1334343fcde128d9cc790fe7e99d12a5)
(br 134
(k 6 10 0x40c81c2c11337a0a6a14f452d61628d9f1b1418da16798c3425515291b4259e28261a94b544c7c2d6a20f751225872718729)
(k 7 10 0x13626676b04ee1dced839131b1da7e8891db2b818fd3b61e1f4a70fa53cd61655421937452664cced8dcd60f2913344a824dd1b769494dc1de921de6f1b9ac2425e9da6709768670e633a244194d39bb54a1835121e998838dbb6aa20c9514e619f7511f637a74618de1e4819e26746cc13eca68a4cc999f676c6c5188999c2444c0e6b19))))
(br 74
(br 120
(k 7 11 0x2368cbf45063e237415165f0d084a8cb512b41cef338d8b514e5ac363e29d094ce33351fe8391981a12182ff2cb0799cb4678994190946d4633c3ba9c3bc268607740d94539d46119e9d99c7481a164c4f642ca74b89ac2d9e53d330798ca9ea76094f4ce0f29)
(br 96
(k 7 12 0x21f2d11b40d4e6189d7d8a37f81ce3699a9cc30e693bee8a146a74cc99947039ac64506369a9419487da66591871f8cbf446dfa14699c6dfe858419470b2f7298184ea36a2c2c3eca61f2528226759099d1eb3192cab884ed1eb2659292746c28dfe8da67199a90f0fe99947370615b96540a7499bfe5b09)
(br 64
(k 7 10 0x8dc94b4c749f99e83ca44752d4c91d24e28e5b0d619db611258191d1694b94b25878adc6dfa43c2bd13031131b86d04518ed83a0618494c961e3b46720e87abc30c6dfb3126e2764a26f699a8ed4d66247d1d4c65a1ec4dcea595daa50ea76a5c2bc8fade6e85a268309)
(br 56
(k 7 11 0x96a36750b76390343d3f4b4af868a72be368918e33cf98dbb43d90f3987715c309cc51bb6363f5030f70f63cc4262fd4b496be6363fc6390b3fd471b057994738d98e2bca37fbf48d9fe4e87b63c0e3224b0320661c9c52c6e1b51)
(k 7 10 0x758698e2d4c7769e484935296368688691947e12b763a24466a2848c90b5768f22d592578d88dbf5030f30f0ed4cc258f3104b3fe4a86a5a2370d6792d2370d7c86314324b034f92cb723686be486b3e8207925a7c4c95c448ed8588984a1e730b74cb1e6261)))))
(br 77
(br 64
(k 7 11 0x15efd21651aa615e4ec95e70f1298693f92c0c1964a3f5f62173120f3976844abccf25d9225c6f1f63e8de491126798485a1b39a0c6c0a38dc350f42c94c0e8261bc48da0e3ce1e1db07226072d10a5289ac9d252d92d4e8a983ba8e373d27f1d237354961709)
(br 68
(k 7 11 0x18e26afb2d5258d8a730c96c94b5869352128da1646de681c941be36b530d449292543c92bf4338deb58d84b52587bcc4a5259fa5f0321e5ac6e1a206c921e8486781add8f411fa87a063f41bce6b58d8c921e8486781add8f31)
(k 7 12 0x12519cc29d1da30a147d01da513250a3ec6c1fd6ac79883521ab520ca38c77699285308a578a64639e210349ea30d0cef1528928cf379da9d1518693a60492a1a7ed4636275e2a54185a92ced324494b51ca6a6490f41c8399e98c6dda631922830d5a81ccfda8c6c46d27a8c34a2a542881b1c98c6d0d3c4fa71)))
(br 83
(k 7 11 0x1e485a66f11e28db054a972829891b1f2ff38846e16733fd828512d464e225c99a95e2107968718c86192a0c4cc87c0e5a8560a7442d1b9891921b4127a39cc499a62f15287b14a7121a8dd053192a6429427664ccd83254e881c94710fb40c31cce4ac17f84b6a2a0c0e1a182c90831ce161cec61fe259bce285071248c9399d41cca21e47338a94378611c4c6193310c67139ad63689)
(br 101
(k 7 11 0xf343d0b46c4492e07f1ce12895aa644250f2128795146d097ea250642d0d216c121a8490f42616814ba943cd2e4247114a813c47d8a53b612c141a74609093f5120ca8921e44b068643c3053b09435e69f14a3e8236ed3fd0af90dea538825a16970de3ba950221285a0582a3)
(k 6 9 0x103237332d44487d4090b3b54a3fd0d5aa5c0fea50e6b544850481d461a3f6363f502a541a64998f910b76a66712049292584b05069d))))))
(br 76
(br 138
(br 64
(k 7 12 0x1cd0d274b4903436aa50cbc98c2c2fe62286c24dc50c1c21271a9a6c7dafe8e0f254d7e46d373185bb495a5a5a55510f4ce7a79b0a42f925697a4e9995a62869987613f5331470b15739bee6e24ef326e3ce4e1ce66fb638fb4253f14639d24848f33d8dc7449c2750b8da4442e9e99c86aa292a7ac2919685519f8124f215089143c98933b0c9c5095a4ab3cf329)
(br 99
(k 7 10 0x1031f681bb43ecf393be48e83e92a5fcdc2fc81a6e8e7176cc440e1a768fb8e8ad2369b24ebf7ca4484a0660481d46521b4958ea841f7333cd2e39881d3c7dcfcce3ecf34cd1626681d3c7da6679c9d3b21)
(br 78
(k 6 8 0x10d29e93be47c8b2a31076290753d4e20c93568a51e6a7a4e6f24d7e910fa1bced5f87132c8329c41afeaa2c2ed5363321)
(k 7 11 0xaf1426d26250bf4458f2b516ab1a4e5947cad53691045bce9e4c49fd3ea6216a16794f26c3ccbaad2864f290919791b49d2f7c89b30c85d3d2726e85a852194c3409599c1cfb7692b12afb8e8ed1b408e27bb542958590b1332633f4de16ed25ef927e9e891286931d8d90b4bcf9868311e53742c28c844ad1b27f0b4d90b46d4e628a72331b4b4793ea4479a16434951b6a651a865273))))
(br 146
(br 103
(k 6 10 0xbf1a6498c9506a634e769b8dbf4285022429d3c4c7a68f18ec24509e63251d17e4dd06370d13a27481848bf26ca124248b26370b)
(br 82
(k 7 12 0x143092069891d2133b2430b39c6c81a360f295a89192248ca54769b542488595041cc2e99d1262d348cbb642ff2422690b506a2504a144c34464bf489554645fb26429d136448675f92b26cbfaa93d3b4f22676956487a42ed508a1a0651c6c879e48790f85da49fa3721a0a0447c87881256127fcced2506a64cca0c6d46f1)
(br 75
(k 6 9 0x8dbf44754178890a25e70f18e78a3b0910243d214ea370b0f342d130d27ea98a38da1611283236939591d23b3f0a73164229de250d34648a13c63aa6a2666ff)
(br 152
(k 6 10 0x10b10342d8a5f20685a52639e27b2a242e5242d1b7688da06859848dbb485ca4be9b11b85876a53031030b2f9032370b36afc49a8e5b99221e8dd052d325024b440e9ab53258e43c2ec0de289)
(br 159
(k 7 11 0x79c3509253033fc868324df331fcb57fcbc0de484a184d35fefb0a8bce1a4ec50c76120672ea0ca37fb1c5b9fe0ba9b8f8ffa38ff949033fe9a3c50f0b4bc666ff8e81471950bfdda6d29a8e9021e70da390343d927691b29a76c0c0fb09a69da8eccdfe7b)
(k 7 11 0x1430920684a429d04ec860628f2128612c72a2545424b42c8de63d44a18184ac64b5286124bd3b18ea3cac49c2c31e5697c0c4ea5b3390bfc4cdfe485098190987bc4254a184a5240d094853a40d8e13b85a572149ca894227b3b18e4ecae43032124b64250ccdfe266ff126648a127a7d0aa897fc0c64926a3c3de27b))))))
(br 98
(br 144
(k 7 10 0x294ed26e9792d1073f9585bcb497a766612faabe4ed8dbfc4e8ed8d94324da70f23a7f88b13d7fcfd1b298674a9db0b18e5282fa744ea5aff0f6c7a6c0c2e69a9491b42c3192d144e74334cc38e91d5351b42c4b69b3330dff07)
(k 6 10 0x10f0798790f76ca52d0768a21868212aed5acc636fd09330c2552661bec4ecce4e097b0bfc83a44c78d931504b48f48dad2510be31c97939694f507399e4448d33ce0f2d8788b34c98861a0c6dfb1d))
(br 90
(br 134
(k 6 9 0x9ea5a0ea9b2164fe8e8990b24484ea12637c6d3f4493d2168da244495a754b93d2771f46d4b412361864e5465af9)
(k 7 11 0x4d92aed3e636fd2668d94d9891b769499ec24a08ed9887693163c3c505ff1b7ccb425c7fa26123c4b918699bfe0e1724abe63646c226067db1c5052e7c839d1e0eb91f24ccc383895d054d44bfe5a42c3fae4859fe3fd4b412169f90345824c7639a25fe21e81a258e0da7f5cd367a27a277314f5371b1424ad2a5fbfc4a8f94db1ddb21))
(br 82
(br 134
(k 6 8 0x9da831b07ecf6372f0a1a4a7a4251b43e831f21628e124ee1e28e371d0a1a491b50e3a2067aa8c9c3ce8e47d65978cf0ea36cf6764ed1b51d0b1933d8e90b40c9fa8d3d2168db3e8321)
(br 142
(k 7 12 0xfd4244f60e7e9274f476d5612811f667a7a3b4a333d3d39841bec1beaaa0a8c28c85c3d21b0cf5031b02fec73d908578cec324e4e30ca312a4094709485f625628e7f218593d8d91f424485424ad84aaa7a8199bfc4f55540955326429d11f13b0f12b09998958591b12b335191b4244ac2d9ef1)
(br 126
(k 6 10 0x8c9092cb2140cdc46531071399933d978544e7194f676037ccd0289103650e61cc8940cf6831b2362376d256420739dd44256569dd35418c881504534f924d13219ebfc8fa32534175136d25642f1)
(k 7 10 0x519f31b049d22594e9277f8953e46d28c91142489ce371912f4ee36465fe25614241ced2b8cbfe9a46ecb21065a06ff0b21ccdb1b8c8769271471b43e82818491932481a0f37177a0c6c538935f840d04399863fb251224c8365bfe433d))))
(br 74
(br 118
(k 7 11 0x1294749bc8485cc4949318ea434f0648a31b42e629b0ff3f50f948fd8e87ca7eff31c7c9f667d96432b21e2bd3b32e364fca8a42f97f8fd46c535f73f2625f2d2519ec30be4cf39893266a363c643f6769681ce771b8c81ce8651c6e3a46e5307)
(br 142
(br 178
(k 6 9 0x810815198f1b09b142735192d28463cc4c30f13f41d0250c2495a0e28ea320d0253d474999214633a04639856f2113f8493b4cd4387851a249b1733f8599ef1)
(br 170
(k 5 9 0x51e1e31dfe5a4f1486173f0ff51e42f910d49992cf049b4d2746d2d309e23e4cf41e4329)
(k 7 11 0x67d04f128217e627c886a4d9e611314fc49b3e82750cf18899bfcf933cf21fa87cc4f910d49b3cc233de32906163867146b4a4e5b13fa0879c7d3342ed2513250246c51a8649c2de2891fa848f133e16839077f91b31ca0bfc33e16f13a857a1681324204b72831f84b1c51c96d3e423ed0b46d33a0bfc4ce124ad337f94123699a8f3185bc51385)))
(br 150
(k 7 12 0x5452120ef1112a8d643d9213fd0f05b3ac250d4499f4117240d0f033add130963831ea3191338392b47d13217fd348696e43d2140828e3751256a3a668f933aac85fef92323c512679f2484f183ca44c64231c44c7e122068da24f91e624cc98db3e1a28c14630c368290a25310ae5b8a9d3d02f9878b912194a043c4c251adc6789b5cb260f65)
(k 7 9 0x10f4668f31236cf26246caabfe42f9232485724ac8fadc226428cd1d8e48431ea3197fd34878a0be63615c7326c93a568da76c78cca45964210b67c8467879cfd098f8f98dd968208161c9d0f1615967e83c0c50d9e83c86530d))))
(br 66
(br 170
(k 7 10 0x20e81a5e26e172121233dfa33e4246c8599f2186d041ff07908cf2070786ca412b7fbf6324a498cb61e14e4d907638d8b946c4cd1b53906ff90be45192112e632046493a5f5c8a19a69f5385b32451192354d8909f2c74188dc2d0721290d9490ca5431d)
(k 7 12 0x425290932061ef92829485052640c3c8cbfdf32d06d3e6329690343e52ed2c22167fcfccfa0864c6c859930f98849be435936819ec7493a5a43c3fe7f03948a18ec34849412161fe0ec99088da767c8c746e832109dc1d93297e82fd924dd432176851d2f90c1d091033ce424844d7cc3e5a47c20e4220e624d12164cf63a2431d252a11f32d12179a164fe0640e5e3e4cf8d93b19f098fd061b65))
(br 178
(br 120
(k 6 9 0x11f4c481a0f2d20685a1e83ca425c51a25031d07f16e498ff3d8593181885d8c97d3e0f2113b9093f2169733e8246c42e433f33e3b0d)
(k 7 12 0x4a48d9fa84c74208f933c7b24d721ed075391b0f44997c41926cf4d84db3c5f5fc8446e1242cd318f0946e4243c679f31b7e8fd2a31b0cf8fc244b8a35f90b46d9f2186d044250229f2f43c4ccf397c1c83c0e4220431e8e35c9b49c3df22428925d073e49f9f246cf34b91b67d061b2d2362370b40c26cb9b1894972a726e9f079091b4b44bd0b53e0e67c861ac9))
(br 124
(k 5 7 0x21afd16f24da64c65b0f262488a8dac4dbb4ff38c6c34d7263a3614f3314e5fc6dff21)
(br 131
(k 6 12 0x1212ca0c9f28c8da523c51b4a4b23692f1e20da4b4b3337fd351d0b329908a7a5f2147490ca61aa71e2ad25a908ed326363261a2434d4a5e29b)
(k 7 11 0x2e484a36339264765a9b21640d3ebf14e48487a370b16d3640c90a370b5f8a0c34489e31d17e4dc867e6d063c75fe4650d6490976893216ed216c91213c616bf98896c3d1912d2cc244252d2cbc442d724b54e3fd0b5fc869a7b21a65818dfe415390d56a5c15b1b7e8165723cd8e40c9c49a3a76c6e122051d3261610b90a37411e290c761acf)))))))))))
(br 82
(br 121
(br 134
(k 6 10 0x46c48c542c7350e32f8a8bf28636b513f0ff632b32f8ab0c43d15508489429ac0ea3250a192a5e2043fa866a8ec2447e5ea38b530c4da2e7627e9ec2450b0e3b21)
(br 141
(k 6 10 0x11d0a14dc842aa5385a1f33050d444089b64cc464c86165661f251498e8409e4a4a866afb0292739aa862a90ad42067a28c2b4bfaa87750ccc50ad66a0e68794681095aac8490a863b09)
(k 7 11 0x2630347483c845664a4863b0923a13350c761226c5ac1c2464a90c3c1f69524ce2609071f6bf48c568a7310f1339bc264a25e999cc4d89b38a5e0a139cce17538a849d2f4cea7157c830e0f210a34ce4e90c2450a127d8891ce662fe8b159a84cce71543d2113d4cc9584cde3a811f60cb59102bf998459f6912063a17e9121e81928c12061210244afc9b0777d9363ec8e9bd7e6524a5fb26429d)))
(br 103
(br 133
(k 6 10 0x1cca322c39a3b330894cca639947251599285319c737d87305322eb2952c33599c5426ce61cdf646c419bcfba186f518a335c14d171b99c8420c29ccd16f124299840afc8307f40a6d4709)
(br 134
(k 6 9 0x939263fb0c3f521339094864e0a8a6ce2fd10250c9d2161cec34d2e5189b49850546812264a0f250a4d16204a09c52113540a8e131b)
(k 7 11 0x4cc8124a0e68ec64f19988161c7c408c9448ad1029b224de1133324d16464464e640a6ddb1b13a0ce9aa049d127378a81417ea0536730892f86d1bc774d95726c9539a4e36fb1a62333b232909e3359982fe671509b9dc6dda45521242f161c1c409e20ff373c5a64ddf628c9d17e8126af19984d9c43995a812246992721127330ad26d024d51d44a8e3709)))
(br 58
(br 144
(br 95
(k 6 9 0x183032167fccc1cc9ea0e36998ff42c6093b3b81a9c8d90b24d3afb1194e89d6090313b0b40bb49f8ce0ee8924636b5)
(br 73
(k 5 7 0x9121a8d9e24e87f1da674a9c43c4ee4253e26b5111bbbd0478d351689)
(br 161
(k 6 11 0x3b4b510da088e9950b21653aa91b42df676907435869510b7d9863eced32a8278b14224839355051d449ce365049da82c9868c94e84e9dde2a7)
(br 51
(k 6 10 0x1a661a043ed0b458c338a6c1079aa9b0320ed384881768c1a16a37da543ed4181885becb55193d1e286d04b5425a62058689)
(br 183
(k 7 12 0x93c341133b5383bc249aa829da9ced418773b5471b12a4d83bc24ed418ed51c2ca393513b4d939359b8448f14dad44f54e849da830fe5153d4d5161dc7f282832329bb1946770327a8e91b9a909a685307322ca625d06b746c4aa8d07b193b2134da4ccc84a7e25e3623e99bfe9a4cc3b92f1b8e8a6cce16fb)
(k 7 13 0xc91aa9c4d98a1fca332a04628b1c0cc320536711fe4754d28de25061a890fb3993513d84d049ea671d16341965504e65187399c2c58e7a8ccee362171d1363887328d1341869331170b788b728c999da8313ec508b9e9f6a7186418a614d46957f8226668b2d4ed0772127f29853206b7458ff61a547f91b7d9da61b141170b78a6f3651))))))
(br 120
(k 6 10 0x46d4d42519050d493bcce128f861bfd034250b0e285cce33352828c869a87418fa5e46d1f9ac34163a1a9d098598643c40c266646c84ccd471d)
(br 64
(k 7 11 0x22a42e6a3ed073f49d2670b8ed8486876afe2a30cfb26efd8ed247c9150cbaac6df640cfd618fb1337e9f71d9b82766f99c76164551b0952fe2b370bf8ac2ddb3123a9a885a771b49c49d4646e673513328d2b1daac24878ff8e81973d37c6dfa46cc38689706f51b2c3fa1e1fede9b84830636fd06f8dc3450d469991b49dfb099b851cc50f4343ba1e51a3e8ec261741)
(br 96
(k 6 9 0x193358dbf49a895339351f6f95fc541174d3688f9fb4123f4d4a9154f4998bf9dd15f29ac64419161074d2c91b0eecb2b66a237414d52b09)
(br 72
(k 6 8 0xc98dbe4769457cc64256bf7cc54a492f2a33b7cc340df71aa89ba1695b087dc6e6230c7ea2afba4c748a881a4f718684497f27465fe22c466161cd92a72e2fb13e3bad63735)
(k 7 10 0x1fea29e440d1b7fa54236ff4ac74fd0ff147374ac24a8a1223745424f30d0954d44aa6a798d8c52fc9511d282fd4a89f1ce6a899b91b64cc44252a2d47c8974a9242d66b098d8849fa7cc6c9fa130d0ce69a3619c7f21a9784a56824d48c933505198dbe42d52e7f9194e9648a9fa848678d9197fa549a91f1fa51c6e825ac36a271))))))
(br 157
(br 40
(br 134
(k 6 10 0x24281090a9ce635890cfcee912c27891d8491fa08a722c7790d943c66a9090f48490c2e8289109a083f8d36bd04c990cf46163216b279a92111256c7e8351)
(br 132
(k 7 10 0x1210e6409e31d142254e224335475036512726e98c6e6b5129a17f7fc852721699c6e6a30ca1c6c99bc63a891061e5361dc691e446537909cc509951646c41bfd2a4c499a4e8ea635540bb432d164d8594d48d9ff214484593ecb26d033d)
(br 144
(k 7 13 0x3b4f116aa0a6622c8326dda286ed263333b88b9ec6d0f08ca7b63398539da73a185396a99a33354745aa8299cf429c9b3990650ceeed8d88b78c2c595354f420cdeed9b937465413b53d8d94d2673578c0c458e6418832c64660699cd4edb4895c0c76a0e4e26639a248310321a2e7aff)
(k 6 9 0x2669ea631b186448a6895a0d468a305415c67a2171b1fe55e9f031078d9e3339a81e49139c6c24efd41bfddb190769ce1e224c53b5fa26676cc49f9fb418d88943c45c2de31d))))
(br 22
(br 95
(k 6 8 0x8da453323610333849cc4354e42e4a24b0b41e6621721769210b2892668184a0c3f881244a62148921276a04d62249d20536505091032508192ccc38982425033d08190bb50703)
(br 161
(k 7 10 0x43c3b636fd20628a812751b85c949e8777689e9bcb513a40bb6064f44e902ed878a09bcb5102ed85c8492a824848fd05129e85a9fa78c7d2149ea30d032a54e243cf13c8ed50921565413c5122c6fd27b0f26a9ec850309)
(k 7 10 0xfd0489ce8a274893789176c642454e5ac3414277254e2449354f503090a6284f616b0323ec33593d1431f12250c648c9124da7b1b3990d2248da84ee49c869864c519768a1206127703bd05033d41dbc12a83608c13c4f20de9b254e2243090b26f2d42cb0d1220c4350b4193d81c946990709106ed30d0267)))
(br 95
(k 6 9 0x2d636849cc1f283d1636436422a31b58e128302053a838491983ccc3b89aa4489214d62053642484a1a5a54190cf43c6428ca133309d90bb50703)
(br 161
(k 6 9 0x4f4488a140bb446c9d3c6430309ead498bb6370727a5a88d93b2176c3c46c892763e4867a47d27a8c3422542388711daa1242898d93a255e22d31f4f4aa94265bb50309)
(br 51
(k 7 10 0x46c95bf5092127696b631427886fa091b434fd928fd1ff2109ed8dfb1b768b1bf48d91bb1c8612832368688149c38c6e12d31924193d26cde3c4205060ca714dc861242426ccb2176c0c839e228490a261ac3)
(k 7 11 0x9ec250d21a8788926cb51129ea0e072121f1d206848849c4c19e89d999db1926669986224711a48184c7c3b898a251923a9a9de6676838913412d4c99ec6c4d63646dfa27a76c6c7ca74f18c871274f127a818493d1425152278c7e1b59))))))
(br 166
(br 40
(k 7 11 0x2332b0938abed071270f1358a89322e430b1038c849ddb513062a1fa518fe9584883a167dc545085944c24e7370618957da67278e8ed1da225f72713544c0e321c4a126a2ca245191d99a561224c3ed2b49a543692a3b5428b12b7698a9ea0c3f8e64acfb16a7dc2c9330cce27b0342c8198649cac24ca65bccd168990bfc4858a4d422e6685c8512f1)
(k 7 12 0xfb41c76c3c466567db044d8fb4a9c4267096090740e429d099a2c83508e205d45c851207f61c9c90c0c8e8c12861220c254d217512175428b0e2449ee4333b78835fbfc4952181a5620c8e89d90a6a8920e84a2e66f1))
(br 64
(k 7 11 0xa0c6c051b2cef41768899aa3f0912f0a651c2e62ac933424a9bee6b1526646cfd3fdda50c518ef338482128957a0df61f643e128310933a8e1622a849fa999dd871d1558ea6a9e844a168310b3b90b33a8df645444ccd0b26a3fe833d4593d12e4d9474f0a37fb2dda2dc67089339dd8721)
(br 120
(k 5 8 0x14108b90d142131b40c84cccee2672120699c648dc2513350859deca4cca3216619dd131d)
(k 7 11 0x20719474b8a3b1520e3b6067dc84448a34190b4751709089358893389321483368894f9454d48ca1242e635315e4dbec16a714d9dcae242fb262fd4248a87776c2c165849ddda2ee9322c83225fb411167d8fb4d87784c74cb1b21227b413b48dcd63246e3a2249310324cca8b26a3b546505451db3f7d87132c33916899ea0e42ff))))))))
(br 100
(br 74
(br 79
(k 7 11 0x107125949db0f18216a76d8c67a7492b06424a47324de30b033cee1686a0e4c4ff4348690f3fe4af113185a1a83d0cc6182a8cec60a0f2924a76b3ce633cf949c6c1f63633e3e3b52987b4c76a4a21aa72d5259d92513b21a6898983250ff36a0ea70da83bb65303)
(br 83
(k 7 11 0x60a750d3fc83a06f11f23c5121ac731de0e6907fc66064a61e224609ce362247f93b070a25311229935838ee7db064220e911c521869032630b43c0d390d3e6b07435e27509d1ce424a5e21ce362744853a78d3cb49ccff9998641c78da4434f19a9de067b)
(br 77
(k 6 9 0x244f11c47899c7692d4ea045a91221b274851b43df267a4c15e1630e0e7889324af3878b51db0703ccb4c61e4be33a2606b7)
(k 7 12 0x21a633cc304cf8c892c3c3d982678c383c86ca187210f667c96a20f73f46cc121a818cf49a2c21a7b81a0ec39483b90fa69ec9733c87a370776a8441ca2a9a83d3e423063233c90c1e1a53497304cf9288c87553643030ee67c2c3d8913ac3516067d1616a6c8449c6467c75f618e7b20e4b99ea1252811f253d2e67c85da9d))))
(br 80
(br 146
(k 7 12 0x103948ff40e764cde66f20431c33bfe434d0c34cdfe505351774ecc23bca60629f0d43de616f3fe43030f34ec3e9a7b21e10ba1a14c642d0d79a5c21681cec3b88b2937822ca4f61a6819953e2174521f2908a277034ce42ff1358c8ca44c6cc6c11450be9d9371b8589f9a73b42d2709da2c6e1acf)
(br 154
(k 6 10 0x3d99e6083eb04cf8dc2c8c92960c0d0d11b484fa485030721683a0630e1a22507305fa550a1d14a29da4ee331b8592118319818a79f48dbb440b0e0e85)
(k 7 10 0x10249a666f08ca36c17e893a42cf86a2c86b0c8390b41cfd8e8379b632ed23240e42103435167b9f84fc647dc85822430b0a0a4e3669c359f450c19494f30cfb2167db0441b3e4243d1921643e7e6793b18ccfb2c85da16594d6c90a5e4667694c1dfa4ccc31da972662867b2052185cfc61c1c1fe4283b3e3a85)))
(br 83
(br 90
(k 6 7 0x2367d1f28b25c42d1b318b94343ac6df24ec7583a443fcf11fe7893d869d4a6434379031ccea31bc56e89)
(br 58
(k 7 13 0x7390890c2c8dc1c85bc66a891e23e4971ee4246d0f4a5192aa7d94f4ecee53d3b9ec85829d25241e4241cf996808cbb5339d9bdf31b0ffa3a5285c86aa4643ed83212322fe526d06f26e36f9a287ca0f3b27e4ed435560f2986894c1c3064278c2c6990781c343987329903458f941c973048931c6e6a91)
(k 6 9 0x11b448c11078dd7c41e1a1be365ccec1f5832948cd40ee7b2367f98caa3052248490adc9713b2074d90903789ec2530ba793320d039d9330d703236637fb053b25)))
(br 77
(br 90
(k 6 7 0xed43c0eb0d79a5c40d8e282758690f40c9ea1b0b78a2446cd33ce1e86be416f2121b2d21a48606699dcea40d3f07)
(k 7 11 0xba42d9f2505333e4a41dda6520e8d8cf92883995da8513f12e7d92881a1f3141c79be492cfcca1873f20687cc410d9f9dd8676c1ceab71e61d5a63f4428eb21475f609f8d9947c9d487a061f298d4d398da05dab923679a168192743d072430b40e9e28af928a97a9b21475f64649110a8112b7c99f21768631e26f204859e6970f18692185b3e4a9d))
(k 7 10 0x24a06590c2d070cb0342881d3c8198267c95229f1035364a8388dd15f224485bc44590620d0742c859e1fe85ccc4887518e43030ed10325819333b54549616831da29a9dc0e4a9f60a741f676a06627c9293b44987ea1685319e6b54b8679217ca4c974e846d9e7d10342cfa42d031f24c52240c6dda65131288f257c8da0f3b48ad53eb9)))))
(br 118
(br 103
(k 7 11 0x49afc489029b95a748d89127e56951825c8194814fa544dccab912555519489729b8dbf453c3392b51d0249c553a46c2c73540a669b89aa4e371550bec4e89d205425c89b136b928637090c3958204b0a562a9d04e9ec94a062aa1998650734f9294d546951469b2529aa6651a863707)
(br 97
(k 7 10 0xff48a9c40d2b8a895a0729839094556a9b0913f42462b030a748c1e520f73f232f941dfe4540d63bccca2a36383b944af40a544ad197f8c18194d306123ec31a04819f7370679584dcca4781ca62a42499c64999029bc548183d903030ef338aca60ea1)
(br 91
(br 72
(k 7 11 0xf941c95c3c3e61e8ea7487a06c71034fe5699bfc83a2a41cf94d9036392b7f881a1ec73fca35f098a544dcd62a12f614c63a3fe32137032072f2064fdff5f9083e89585a6b154644666b2112641e871db89d43d885a1ea76091983cec305fa7fa0e24c2553b33878a327cc520ea712b8a89d83a6e0729)
(k 6 9 0x14f1522a931fe638c730823295d3642ff22a84a1e26e06c738a541334ac647c8c74ac54a68934662a4cd2e255f321389829d))
(br 79
(br 148
(k 7 10 0x1197e8d3143538a89334e1f2b0a18a83150265285827f8814848ca75f212a3c94257d0e0f1b1429889d0ca2866562a445c92d1958a8114232a15822fca12bc5085340a6e2a4dd0f0afa185097c9babc6e0f03)
(k 7 12 0x28495ae49d21e8392114315858819f283a4492a5a2fe5693b053a30527142242a160cadfe10384c9d7220ea110ac11222729aa460e2158245049274ee1e57241d191725fb18a12e55e2167ca44b94dd7e366311b9893a4a89890f46df2615c87954c839f2b91f283a750211b81832a324dc6e17312061f6171508dd0e3a46d039aa17070b9959554d636f94891b13a7f8798da9c90a5ac5216bf2e58275))
(br 148
(k 6 8 0x2448dae4a6a8499a36ff14298c0c4886734c909a73346d4226c2f83397536a181c5453d02488409231b5c848c553af9)
(br 58
(k 6 10 0x3e41dd9624ea79dd2a3e572a3063a44b94dad4908814b8525374664271242910f2818a91b25b0f0f296c54a6c65f29d)
(k 7 12 0x12250c7450c65212428cda415f1b7ea1216a579371b85cc40eea34a96a46c33cdd43150f231d2a43d724247fc85192561ce6f1550d342e4a24241371bafc2d02236b914d3296aa14b838a7446d464e85d4da4443c6726b574cd2f39a36a11424aa062a1724da442e52a26d22511214ed35f263)))))))
(br 124
(br 97
(k 7 10 0x4ac9d3312a56cac1fea7488c12455a12729028abe56ff4ac64276817e9338c89512d1452b29044a9c28a5a9599bfc28caf4aa064307040c7dfa1c4810ad9da464f0d0956091f18efb18f334ad2213351a544aa6c93a6649d332dab50315)
(br 103
(k 6 8 0x1155b1b090c1d1b1e695c553a8b12a205154e84088348c555b330a3d14a2a4d3a12a812369304dd8d4f40ab62afb)
(br 91
(k 7 11 0x12aff23251b189d31495908938a8913fd6b2b11f7f88131c40cae2afb12a2248b4e85162a811464555ac73fca25148e8c525aa7a2a2a9d13a56b1c4aa3aff3189112240ab4464c243cff289029512d87a2a9d94ccc2449d15a4a95e811025aa671f8a857ccc2465a90ad61ef3)
(br 79
(k 6 10 0x79ae469b141d42774f909952222481628c54ea2c9d95912290cd68613b431229093b4ec6da6a721a546368a9150eb0d46cff4891b1e6174758da4572b5)
(br 121
(k 5 7 0x16aa0c6c122ad99899a7448c6df615a915ac54568ad2745793a619992d4856b0f)
(k 7 11 0x1f6952b487ad4b913346d167d9215a88b3ec8aa42b50ff7dc74a21c45a89b8aa448a3ed331f7190e31516b0fa698c5684ec6d1611b32ae48925414d2aaf09132a5a8ca7446c9d22d2240ab667292820eeb9254ad0f23fe5a8ca76664842b5fe4853b190ff5195a4753b1b13b157d8a6c3d150915048b1b13646d125cc856a75))))))
(br 64
(br 148
(br 97
(k 7 9 0x8a98283a54289031213bc1e5a0ef0760a8c4ecf38693f48451c560627690ade0e9b1078a92727f0325e93c561a13f81c3481c566ead20683828c8b078a90341d159b84292b0727e5794652c7d33c5642a1)
(br 146
(k 6 10 0x103274146bf1370343e173112a11b5196e913289313ebf3c89350c5487895226068590b0534a97f034fb042843295728d3350c5616cf)
(k 7 10 0x4ac13a50c561ef30a190830546651e651a862a4d5e30b1076990b79a2c1f43ebce1e21ec544885a1a959f90b988a321e85a7d822550d21aa2c2d9f4121e988a14b493a2e2a15f1512a569843c9154e9dc41cd725a60d3d2aa35b8518a7c55430709d2b4a18a83e916a19ac2d9f33)))
(br 142
(br 121
(k 6 9 0x266226b7090896284ecf64a8493112eb799c3c4267e43c4fc6e630b1870710b4591b31e1214f93856abe674524eabc6c254af99addf631d8715)
(br 157
(k 5 7 0x213632134312a4eccc24a8494e8669a7c9f88984a0ec3)
(br 58
(k 6 9 0x4c43f55a46e12274ad7dc54959093fc84a4e66127157d899cf4fb1094aa8e16b7212426169f1f60771fca295518f14247fa133f1fa7dc54a1c1d5ac3)
(k 7 11 0x1ae57cc47fa168b04cd2a89ada2b0926228a9cc6e2afb11b84a7c41c57bfe564c495a6f157d851c1e86c318a1f6b92849d3152e43c45c2cfb9890b4248dbee2a1ff2b3ec7da1225c32a5a897f87b25c78a26e3335b9151ff2b0897fccc2561283d0d8663))))
(br 103
(k 7 12 0x3f4fb08590c2483a164350ba090b928859e6b984a7c24a9b85a0e225824350b41d2aa3051226360a38dd0493b0e1a26ca304d9bd471b8492d24c958aab422e4230e0e4952746e1a2fd072169ba261242c53e0f3313383b0d092e21163ca365d18667a28fe4a833d1495a7bee2aa1)
(br 121
(k 6 12 0x1032624c53f3061683c848dc343d92e839470afa3a67414b51228c972429f5c95a2254227a9f60c244f87d4d98a25b09051a7bec16e5a3cb0d2a1f64b587613055a424fb53c9f0a38698e90b0d4315)
(br 157
(k 6 7 0x13310941a5485a0e1132581a6c44a0e4355a225074d88941d42c32422370b40c8589581b064a486129f)
(k 7 10 0x13d3149718a8911699a127dc5492899a56424ccfb8aadc868a1908951e4a18ab0c13e51a67099389f8d8608c383a8c8390785a7e4215a798a9d45948927dfa1464fc860630e0e1833318241e0640e8e99c84449831b848484fb0328aa79fb332668dc244a9034d946508eac30f2254a9a069b28c26cafb4a4ca250bee2b5f))))))
(br 142
(br 58
(br 72
(k 6 9 0xb719e93a7c4e99e5bccc22b1b5193a4556e2759efb28669844a0f435ba9c9685bc1c83c353641c7934d4ec3)
(k 7 11 0x4b9e2ad13e3099e988cf78a54869fe67877498f10f6a325d6e2665185f79a541167dc564293212379093ed26425e2cf4e9c49a9e26286384da4cc384d044351b3fe8271212289093ec7dbfe5a30c639ff4d33e832103b947335b92667bc52a8912a07f84a6c9f6784a90b4ce43094c446d3384b3d26b9))
(br 103
(k 5 9 0xa1369164ac2d090a1848a1276166f1fa45a129f0ad8d850bcc50c6e12236a112a90a75f693)
(br 91
(k 6 9 0xad099c95e2196429d12b42c859ff330c744a2afb90844a7f3342de2950fd3fe66455f650c42e7e8acce5243d0b41e76910794a81952b214488b1e47dcb522f3)
(k 7 10 0x18c7fa1729212f318a1e2af4a8a131a5279a244853a2429da2834cdaa19298a48484a847f98e894ad343ec9d9085693afb488f31214cd1b7ea2c31d2b091e65152afb50c547f844a5612494892429d3143fe1295a684d4738da9d09212f383846d4e84a862a9f))))
(br 97
(k 6 10 0x12120e41e429120622a1dd121de0f2d0eec14aa8c7fa0e4488a9130312d4856f073fd2216e2765b9aa430712a44c0cff60a9c868c27884ad1d353fd82ad)
(br 91
(k 7 9 0x3cc22c9d4b52228cf3609f443d2a2550d4851225583410c15182469ef1a188aa0e911fe4b676c112144d0606a71460ee8592d90a9d221e27fa9d2a18496912f1568184a34ac1c4aa431512d2327d53849232614ab053b33)
(k 6 10 0x9da4ec12074711541d2218a4a9cd825ccd460bfc41c78c2e6a43478c2cba43c8ac2cde7fd3c60931206c1a3860c0dff4122a86a1e08b48c561621a90a2498ae6822434d4c448c566693)))))))))))
(br 94
(br 77
(br 80
(br 146
(br 103
(k 6 7 0x3dd1b0f313b437bc34515ee1f4778dc2c7a8ac98c31c8dee3dd1b275e70f159308771fcca3e9212750309)
(k 7 12 0x1ee79c3d03086bce5e46df6818fe4f82066d9a9036498c8112fa1897c26a66189f819758e8911b2366d23646de6653790d23f0b46d0f1e64fe366f2e9029712e31c99204be3f88b534a99099fbd484a0650e1e9d3788d9b47f21e8190b8d9f4894fc8c84887bb68a0ff510ba898688121eed22636a5))
(br 101
(k 6 8 0x42c1bd6a890ca3ccde97076bf68a9a88487d869bd6b231094081bd1276bf44f8df098d890a2e1aa5)
(br 65
(k 6 9 0x129408df3512b48cfe434f16784ec7c90b3c4ea4676c3cc609d8795384884c7e7f23236fb37bd41f67319c5d4490311b90bed099e88112137c6ddaa5)
(k 7 13 0x19e7987f91c3c3291b5288dbcd9e081a7bc6470d14a4d6470925230897c35214a45319cca0c2f131c81ca4da194918da993f82e8cb0d246c71ea9d026686f52e881b1cdb6d4493d4a485a42a50a6654097c2f8c76785133cde33c6f3e86d15476a950221b412422961ab53b4fe71))))
(br 64
(br 131
(k 7 12 0x849db4330c4be42f30a51950e4b8ff23109789234ad039692121290cb484986f14b8ed648c924690db4a22dcca5f1aa3547d22e9e145288cb217d986769c42be4294851c84892422d985294c847e364b53b217d890b3d867692124298a6b233c451a1e90cb612951da848ee4244bc85f64850f2f87e88b90d5c426470f67921424ed3ed5e83)
(br 132
(br 120
(k 5 7 0x10b2870f21f1b28642e9f2310d91a16275aa25d2a4354b1f)
(br 150
(k 6 10 0x1e6638fe90a621e70fada2447c90cbdf61fd2f28d212a6adc3de6971e62432f7db3cada3eb294353dda58c4ac856e14663b552512e2fa553b23)
(k 7 12 0x98867a8e7a831fa91d2491b2c254a53569298865cc5439a8a9a94d592935123769aa9acc45952a32d3d15e63d0e6a6ac84a3690d54d4ed1964614463aa640d1f2972386d0cd5194be434fd19e2acd428ccaa5355062173521491994d50a332a959614393a5d5b4fc858cb76857bb637311da21c328c697878fe2a663d0cbf2347d2b41)))
(br 129
(k 7 11 0x6aa2437a96830d112769e33114f9194b210af4494a950ed8795e1b4d726290becde8312d8794f91852d0cc324e96a474f86850d5e96cc4a7c8e425f0de3f95e0712dccaaf368a19ab414b4c92621b4615b994be4841eda437d04909954b25)
(br 133
(k 7 12 0x43ccf29eaf0afa08cf2bc7fb188ea42511ee255e27ea4343354be9919e3f88fbf5063548fbccbe8b0af9889ec6c7f17c50e62af90bb47e8af13fa197c578a1d167e8315e9590bec32465a98af3de866a9273dc57c85f725)
(br 135
(k 7 10 0x3c476cac76ceca323678d4c9895e0c72524a18d3b86d05ee19f3b13b67a6341475e233ddb4309f93b4153de22867ed045bc95ee76c8c4348fc7452cf53223f210c2a292b0da082bd2d4bea6892360cb71506a73d0be37a764af3)
(k 7 12 0x3ec3c6631f0ed4b912af24a12e438df531de860c74328692d4dae325213c63ecf11f23ecf8d91b22e4633c3093a2c696a7f4fb294f9ec8c2f84ad052e67829a2c9952c7de227a90c8d1b28a51495295e2506431f79857d6c187433ced27ea5c798b4c7d86a528646d8679b3def0d))))))
(br 56
(br 120
(k 6 11 0x3aa7b231313fc1c67829d1f91d0445adc2832333e1a41e5ac93aa545a8f525490a62b5308b59ea6448d4e33d169d0fe40ca72d4c33a93aa5)
(br 144
(br 78
(k 5 7 0x19e8b3ec878be67bb47d903538f948ccf7696c33dda29d4a8314379a1e7c88348df6226066f)
(k 7 13 0x3e65a57c3ca185d295f643ddb0b0859e68199d3f5286b25e9fd04c30b57ed3e461441bd5f436790b2466b246c314e6196b4783c343ec67528f90cf317685d4d433a963e2d47729c50df2ed8783bd0c5167851578a52064591f3ecce8937c6c8791b7e90f0cf76c6df2465f6224f90b79697e06c719e85a0648c9921691a9c3a8b79ead60ed5))
(br 168
(k 7 10 0x1234e91f33ca2a4b23639aafb2568f9ee4e85ac94f76ac2c1bcc70b71bd121be46d58cc0c679f291867c96162bc519be0616b314644d662529f31f2bc7c864d4e4a113538ca6acf7ec6c8f92747e769a8b531e7e40d2725693d3c3f96b3f1357ec7d4a13b7ec7c61c9c28cdf1b7c87ed9c81cfcb5a4b1f18e1be061bca37ed3e4629ea1c8cf728651c9c1de4a288a337c6d9f0d)
(br 152
(k 6 8 0x4fcf930c3c85b548192d87b1c9c91f33cea6045a98f39448b51bcc242c5ac1d031452d54efb9e8fd1fa6f0737eb3ddb1b)
(br 141
(k 6 9 0xaf1bc3ed133f0a1a1e1e16a879fa8937c8c1de1e4fd0337a942870d30a72f91da1dd4a1db39288438af534e51f6481849d86d14a3232a1c3c44bf4decf)
(k 7 10 0x3dcfd1ee494a2bdd3b0b11fa39da18ca1a46a724641bb43d5e66f4e87c9fb2363c3c1bcc796a4a35437a76330324625b437c8f909da1b3c9695e897984bccfb1c8dfa43c30ad33f27ea527a3093d18507238186f2bc5b94337be461a941be8695b3def0d))))))
(br 68
(br 144
(k 7 14 0x1230ca5ac2d0740c3ce3e264afa190b4a60e21261d0c734187518445891d454784a5a41cce514a90311da7a872312d2d8be31831d1cc330c1d4e42c67cbe4b0d08b19cde578359446109647ca23091f7d99d2a4d64a3f4a096af965861051464de4907d94453379cd4f1b0ca2e8633086137a7486a1250e1e32c838d84c96afd16b099188f99e8319e4d63e957d833a552520e06c7)
(br 152
(k 6 8 0xfd2470f0df030ce41a4a2bc6f39c6c83827e6a5b2a69aad612d51233ec91c6dfa0c74348e1e11b28cd47dadc9ac8e1213233c8d3532433ade06c7)
(br 48
(k 7 10 0x48d0b40c84a061be1e9d0f5274f787891a3e9524ef584b1c12b697b892da6061fd0f2d535969358489290991a64837ec3465883428c7928879fa4b4a85398c871bd6b1b0819fb298589292591b1e122d49aa4afd26a40e4ac78d89529c258de63c948da0e1b51)
(k 6 12 0x11f4ad232651d23b5b2548190991a3aa727a67a0c85c6c869198187f123a1a3eb584b544251b3ed039a94356c9520ccb91847e134d256938838fbd56ec7))))
(br 76
(br 120
(k 6 10 0x1291846d32c658c22c891a9ccb36a1c619e6818c39194e48d967f0ba52a0c33e520a32330a547a92333c6ac1e527d)
(k 7 11 0x418e618e670b6859cd0a10b92b3cfa1da16aed8488525483a8c6c48e12d510976b1ca3311161928339929354da1aa6d3e8732528520c6a9f4821f44292b511ab3d0f948ccf8d89563bb4a32125683a164c498c95078186f20e363246f0a3c8cfe378ee1a49443d091a9fc929ea831232f99e953988510348cbe65ad42d6624c46496b519199f25206107430e6b51063f9464667a558e61))
(k 7 11 0x4a96a20f293ebc420c8da9e42116a778883c84f13e8485f6834285ad44c7236a8881a0f4f236fb3a833c6ddb2112308b9aa5b4f3abc52a5120e40c8307e9f6a8a431b67c950a10a5f29c81a0e8310b67c953a61))))))
(br 101
(br 133
(br 79
(k 6 10 0x2623fd126091b183350c18dbb686630511e2c14a9422751b3fd121446506d1869ef13e830932891fe1b4ca789f48723182a303bc853a868991f5e2f3)
(br 159
(k 7 12 0x531cce2449fc144a617d06b707b30489438ed21d069d0ff418ee2d47d9da5ad0d0ea50b54cde2435e64d612425daa105a92de60fa5f0fa5abcc861ea993ec4ebb5061dc5297ca6970d5298891f42493b4313244b54c62244c8b54d4f5449f42628928b544a4b1a8a98c6521b085114a793bd0ce6a712e3b4f54247ab04fe20c7d0ca8114a712327a8ed32b050e204eea3)
(k 7 12 0x24652a1c26a63a18b7294449833599a46a710278886204a52dca69704493ec6518b7418a316a893047e96f78c8c10260994897ea950e146418d758d1b29d4d2b4bc7c4e9e614a772527889d6aa5e570f089a994616f230fd486a65ba95060da44c8c40a945287d53946c143bfc50898a8ca1142fdb1891a84ce2850f13253bc4f24d6123c47f8639a8f13fced95a849bace31a8d827f)))
(br 126
(br 80
(k 6 9 0xfe90895b1c3d9969a972a24651b76a94195194acfe2368fd4d33459194ad06c11022047f24286a2cca18e832528b8c9292d4ed0fe6195c8c18d8e22d33266a9a4725328735296a89)
(k 7 11 0x123a89312663fddaf98da8c29df23da543b92a1db192571b43a943f9234d4ff3a8ff53843c6cff1e3234f84663e7321e10e459953f1b12b9194645bfd4ac111b4252e252a9a426521e77608a0941329d47fbb54a8101cc8322e3f3710e878df1b08b41bfd4a43c1cc635a87337c6c91bfd4e0df4318e494ca31d1f8ec8d3e89))
(br 140
(br 80
(k 6 9 0xdf0f2a6a1bdc7694a928f79ac2476a768d8890c131a2ea622454cdea5419461c479154949db6191bfc254e64d53f7f92e46c9aa7eff3792512e44cd58efb)
(br 96
(k 6 9 0x3fc7a83a98dfe890ae48de239831d4dfe9504492b237fa7c849f67fa8c48e1218df60c75310f2328dfe9d037c6c9d7d92328dfea5)
(br 56
(k 6 10 0x7f1da7bbd427ed54c9231ed2a26a37c6cff35512a71237f86f3fced7c8f54c8769fef94aa8c7d8fb29c997f84c9daff242fb918c73da748d90f7b8871bca714690bb5fe236774fc1de364ec85f6a5)
(k 7 10 0x294529da9521235495a8a644f8fe31d6e890f2225ea1ea9ac6cc7356121aa63a2421e364fdaa214892558e997dcc47684d14a6aa0c76a54d2354da43cf916efb063a98a541a46ff44c84538a74e84ea52f521e48dfed525532f1))))
(br 135
(k 7 11 0x813047ac347ab549e9ea28676f113a3b8de12b78a84fe1dc9d9bd4608539be4a7bc54e7124628d3313f237a86aa7c4fb1de7270999d8224e6f718ef913a4cbc6865a46112e242894f8891f4834c8a74ecf44253f27918c71324ebc6660fa3b9129f25de6b7)
(br 132
(k 7 13 0x2542d63689236226469f28c9e912a10c718e99988a34098218e9722c835085048163923909829d12320d8ea1182a311250982305da9f31c9c4f6867f8929029aa849e93d4f88926b3750c9de6125a8a6a893d6467f2464a93a4b94a242a50fb4f14b3d246f54c899a7a3ba95023544dd024e9ab33262b502ea7a99c9d2312b1fa09022649f98b1c1fe514a8515292748dea12ec727aff5ac8512b7)
(k 7 12 0x49c4864e8324efb050bee4f2324627ca144892a7ca728d8229490a9ca338821c9f31a24a50877d9db231464fb064f1b05abc64627ef348c8f8a72d646f112b3d5321e3232956a16af13d4f92968271a1852942f7123538715abc66a3cc4e9024cc8c22ce240bdc2749927b3b91bc56e2942656a7ac8e4f0d))))))
(br 83
(br 133
(br 161
(br 159
(k 7 11 0x4845790f1b095514c6418c151842d16429d0c9319064cc30d148c9fc348c321b08c9094cd52a5320ceef11314486320ce2d503ca5429a5cbe20d0eab14f1e3458ca3a4a51d052bc69e3c6c7192a8774248cbb6360794a4c94a932f11358cbb66273)
(k 7 12 0xf70ee1ee774a90ef12bc78a371f2127b8631ce369f29e8784492ac127483abcc643c8d9ab0914a4ba1e9d3b84498cab27484a3621495609cd3f2115e29523789ee3c457c851b83c348d91928b297b885276a2c652527a305da92a470987d4c2f90e579314d457c848695725a792548478cc61f03))
(br 106
(k 6 8 0x41dfe2fa142de62838fb91a541070790a74107534853f9192120e6323a3c63241e433f7fa64246f716b1ba89332d51b43e6289)
(br 62
(k 7 12 0x4cc608871ce7ea329f0308b064a6af1a79ee06318919831b1ece7731230c6c18d844933233056e48427af14c98263838ec28e1212e9fbfe42fb1fe4d485179254d4949da858c9351379fc248dc7dea26b211fe9abc60e83)
(br 40
(k 7 14 0x27b0929a3c6aaa2c6441dfe20c99255e31d0a3232ff8486306d5096a429127320ca38d829906a50a651a55e33527a4f5358cc0c819033c6470d041d4a5b9339a9db1910752c755647481a7f197f90f232ff1fe4f8a39fc1c9ac7e3648d07123a0a8a9ea3a146959ac7de248cf72461e63ef10a38fc6e1b85)
(k 6 8 0x55c47e376323678c8c3c69e7fccc9a91b3c6470d041ade463fe3646d0f8fd4c304a19e8a18c83cc969f03)))))
(br 126
(br 161
(k 7 10 0x10e348eac12061ccee7120685077399e25587320691bc58295090c64e646494c1de2991093f830e0e94954a54187b1da30894c1cd2774aa847b9218fa520f63794d0316a631ce36424af25c3987330c6e1a89)
(br 172
(k 6 8 0x41c4ac6606990f51e3074c984464b20ee614ab04318fb4cd1b3b93348d1b459072a319819c47fa1a8d840ea2ff2a281c34238f56496b1b30864c6c7fc0d8289)
(k 7 10 0xf10d24ab0446d23246ed348daa125e47d1b9aa461fd32266919fc774a90a612668685466a638da244b90a1e2754a9212826111981bc532182611ec2aa0c849827f5091b206ff2467d8778d9cd120ea2464b9d52ac1041909e241cc29910648cfea1236998ff0e6309f71b0c30d9191b81a24776f)))
(br 140
(br 125
(k 7 11 0x559aa7125e4bc368634ccfc21490a66a66f8d84c4f91bcc71b999cc4cd5628d3a6a8492366d0e6a30519ce6b218fd8c47c90cbd5651497a3f2123e37a8e36c30379c53a224993041be8297a6a718dabc5189f9cc9fc8c9fa8e364d51b48d2f07118e7aa8cfe42ff)
(br 129
(k 7 13 0x22ce21fcf250d0b5108b38899cd582750b751dfe890a54b5550c194cd4aa28aa524a96a8a496a2ff0aa528ea429124b4aaa4aa2d0d3a6f0ea44cd4e2224831fe8b5bd4c21a5721e9d9d90d619513c49da786d3e443b05fea30893a841a864a2266a112513044f8ff231126089da74e26f14690bfd0a2844eb04509fc44982b70fe2bd06224a22ac9da19c54b3d)
(br 145
(k 7 10 0xff10646c9d3560e132d523653ede265ab3d26aed7fc8430492d44da2de8af727a9a91d1ab4d1333d27f4513fa7cd5fe28b4f0712667ec386bc43fd0d354a2789824842266ac12849650cb748533a9886c7c50cfd4709)
(br 141
(k 7 11 0x4493f3e4e6224c74310a48512c3113332b69893327e0e41d093fcc39fcf43061e224a1304c650cf91865663f07266a1c3ce2770a53061e21a485fe9715b7a9fe890f544932f91593261e56dfec1318a2a42a50f760c3c18d82ff2aa8695596a8af938d4c35507132508e30d9f84aa6b073e63e21c7ca0f3b879fea3)
(k 5 9 0x10715314f14a739fbc428a79988e260be61e10b5526e78cf47cd1490b5430d4f78cd60f33)))))
(br 91
(k 7 11 0x4ab048913d47cc1253317cc3c0c184a2e9e4fc8b9e912ff10926af18fa522d45552a5acb4d51ff3590c1c1ab1f84845907217fbec8484cc3e7a26438bc44ec3c4e933097a87fc2487860db4833ee13474c512305213c4264893fbfc43535788891f6429f0ff9089ad3c90a6aff78a2e0f2309590852a2c9d07f52a667a2533b0993f97e0e4852509dc868f0d3fd1303)
(br 154
(br 56
(k 6 9 0xfb48ca31e2a8a4248c4a916c17a8632d496c85131b0a5226361eaf191c344191660a621171b0b2d147545c8de2286fb18323055a2c637f9ab3390c1c92891cf48941e1a29e7fcf48929e57c1e4303)
(k 7 11 0x790a37ac244f64651bfc3fe421ff211164f9fef191c1c3da1a2867a43512246f183c0c3c43d9e478c1c91a367fa0646c91a432983b052a1544cd1b7f94f8194c7d9dc1824bbfe36f512a0fb1b7a83f8ae7d90c1d420b53d481a0f2124c6c83c348d8b5236f550a4211badc944b6670760bfc48d33848b1d04b58db551263))
(k 7 11 0x48c1fe6acce3e91c2443512435239ec0c78a1215686982f927af187886c2491c8491bc60e11283c3494bc606048e7b3f8ebc44e956282898dbe448de21f31b7bc3446df2246f18689ea954748e430721a10fa0a74ab9285d10a9ea94224922253a6f13aed90c0ce343))))))
(br 107
(br 80
(br 129
(k 6 8 0x212ff2327f97c92a326f1192fa1e49433a6b3d465fe4953d464de8324a46525378813fe6a3fe127f)
(br 126
(k 7 9 0x1372131f24e308ef1b03bc6d076311b4591b4b9250cf1f06f60c6d075311bad88b4251b4b847ca68b46d4a1fc8322c419de0e0e67f14a1ccde830de5291b9a91b7fa2d83330c13996342502185563b44a535295064d5294bc7e3743)
(k 7 11 0x5648ca36ed2a68dc8c4ae469a825c7b4ea370f76c2c8c8972742949729a2c99b041cc8385a46679093d49495cd476a4b198dbfc16a99cd441c66362368348c9acce430724a9a93585a46246f54d4aa2ac91a66ff1ea1db0b878f54d6425ac6cc626691bfcff09)))
(br 74
(br 129
(k 6 8 0x21a94c1c41a24849169d0ce3c916a52465b9feb51214a60e4488941c32add16304a541c5ba2506af)
(k 7 10 0x5bc3c958b533c2c4496b1b15e5590b46d6b431fe20f4f5795643d1b3fd6b3308dc266a3e47cbb509a183d9f2ab262b57e844c842255f3133c57b0616731fe182fd2de1e2629ac7d291fa9a89a9856f21838af49c5295efd8d90d4c498a0e611123b830bf60e812a6c111f4c5434493383c861683083859073fced52828a647b0f54ca0d6e3fc7325d6b23))
(br 65
(k 7 11 0x891fa195071561681087a12242739fc8dea991fa81a664f64a304ff41c7f9fb1b081908897ec2c40913034583f6a290c34134894f642ff10f86a427ea053243c8c9fb1b1197f8692047150e172176a94819ea224c18c9412828130444c86160c1a9c652716c83a07331821dcf51db19a0c3c1be067a8ff3d64a3fca6c1e66464f576c84e29d)
(k 7 11 0x2168130487a12838ed858d520606144735ba645a9aa40d4a3fd0940d3a18c8490da0a6a98c0eb61feb50289cdea6a8fd354ff5aa642d6464dc45bfe660af90cdcff2830d81a9450e165ba74be40cb50de45a747a9aa3fcd55aa64e289))))
(br 80
(br 125
(br 126
(k 6 9 0x85a4631a2c40884d4ca9a36632ac4a906c33bcbc0ce83918c15448b20c893b891b1c814bc7c4492f0cf4f458c349d066f)
(br 140
(k 6 11 0x3d4c77f4b8514c7b6b249aa8b7f4597c266f54d5167106f246c7458b8afe1137f7f98d2f2509d3fcc79289d7a86f13a63c8c73389352aa0c18d2e236ed19e9d3b92333d8e95)
(k 7 10 0x1072104bbd6368e87fc752319e7ac6e1222c7fc9441dea830ee83a5642474294f541d0641d172138cd4318419be4227b232263a22c7aa0c8ea6a770b58d8897f8ada5c896398e13271279293d475254d4b528e1220c41e3e12a819f99e7712a92a8a4e8837fa5e430b)))
(br 131
(br 65
(k 6 9 0xab055c24ff3b30c4a5e23fe430b0ed4a884cf4ed52c643b48fa127f9d91f6188b19ca4c25fefd2069984a4ae3b5567f33e76247090aa31921424ff337f85511f8d871156667724299b3d8735)
(br 47
(k 7 9 0x90bcc90a1323121424ff03243331339489590c2c426464a535819454d66719119768c240ccefd0c34a8652ad3e154fd13263109484c67eb0d2e102993b4b513340cf260ddc31a1a40d8c7894712c813b66e55c24ff43)
(k 7 12 0xfd11d4ee8b194d49d90946e6a1fdfb4907b22d3e154810da408a4ff370f13fc8b204fe711fe1fe6a4251d2430b23684a4335b29da13e3d916cf1da999fe52950957f89aa2d9e2543b52b1912afd4f9031239bc2494a321339aca499c65e247dfa21a954de133b10991884c844acd666ff3f9ac46e167e861a2ce223684bb533266631daa3242f311b4866a8c9353b446e3f297eb0d2a77)))
(br 143
(br 65
(k 7 11 0x119434908fe295330b14b090c74489098c9526a554b88dc652725c6725e298ce7f52bfc4ae663058618e892a329929234a8398ce0ceff434fe8952bf40ba4a4aa9733d3214d7ea165d10978c8cc90c74bbfcd20fd85a466718678956212c36393b4315b4492f1b318ff1fe618ec2a8fe730e22aa74def5)
(br 59
(k 7 10 0x8ebc499a86f53cc18ea63dcf1a19466187f79c34318958c8ff090f13990916af1a19464848dc95e70b135a19864a489a68039b199d167323685889256c62268647455d3666532a2c352822e367328ca69928e8732266b3312a94b0d82fd)
(k 6 9 0x46ca1986f729e9d851d3e46f109fc84fef3246998c1519338dbfc46cc651891bd4a6a3a958c890a7e5350ca30cf233fc2425e6631d864d467919024cc95c8cfe18f25123338b5a197d12fd)))
(br 149
(k 7 10 0x5abdc4fa5e6089f8dbf47e8a0a76f7a1a665dc4376c3c0a667cd52a14e4a3e8ce26a95496870b0ed85a060a67f7f9fa3fd0b21681d0eee3f49294a25ddb0f21ecf2187ea072f216cf25e3f52eff9a897c0caca470f1193f4a63f48c9fb2533bfd8e83)
(k 6 10 0x49c61bc437c6c918a548caa3fc243792f91bf4424939274667e6f9190999bfc2467f9e87f448529fcff24e9d9fe6f8cc0c304544c14fcd22bcd49ac24fe15cf14259f0b)))))
(br 125
(br 96
(k 6 9 0x20c2052311996bfcc6971163badc1947945885d4d1b3fd2e42519186fd3ba942dc619de3e2ddfea3090c2eca1fa859cc5b9fa54d4585a0d02af)
(br 144
(k 7 12 0x2dc2bc8e0534b9a56e89041adc5bd44ed34a643fcc74186722c8d9fea36489709720dfeb705ba0dfeaf44944318ed3fd320ee41a256e6126a3b4cf47c76abdfa0cf3f1ff0919e2fa74af85884a174f24626b3383bfc9693a294ce14d2f1f08941abd6e811165b94a295560ee459448927848d16b721dfe18e26b0342e9e7a88b1cd338c86720699a2c9d83aacbe6787f9568b05b8c8b2a16a5329cd5e71)
(br 152
(k 6 11 0x8716a770b7999462ad6a10e4ba04ab7e89763c7c324814fd4625d564f18e3f5375154a5a8848718cb1cb50e2fd5597ccf2a642d51a290b1c440ade662adfaaf)
(k 7 9 0x217251fa7bc7419489928c720e44da66b09077679122260617caf3dc9199e57bf61628a639e48d8ea33d3a2bd12718c8610ee0a697a7a045295e354c75ba26134111b57891c2463c656e26a7ec6d0b0af2dd130930867c6d2d09921caf4499f2515e918af28df267c64e351))))
(br 131
(br 120
(k 7 12 0x13284c345ba1731484408f33510dac891a434f2d5094ce6a48c4fd3390c2c968999065f90adc5a8ab21e6735b298496831a8e6a45890890ade5b651561fc774b51b51cd66607f99cd612750b79692145851cb6129d116518b74d60640c8da8d6a28c45c8e9e16a7f2dc679645a8c151cd66729)
(br 96
(k 6 9 0x20640e9e8b0759a8891855e204ff26a61518b7485194e831abc4d4c2a394ccc4663a16e9d266ff968ff9ac24458ee4b935253193f55e25c8f9dd46c3)
(br 144
(k 7 14 0x2de529924679a66619fa858b530c965b99e890ff46d9233c8496a61c34b195e61c6c91a6661bfd125124648c84a3633bfdfa48c41a66ff85a6a106ff1fe895b98485879abc30add322ca94adcfd4d66612396d94a3cd6123f5868111230855d94ff5a857d0d2340e9e0ef1f33caf618558b76a8a37fcb417d568b19e4d4ef1b0c22dabc45a766671)
(k 7 10 0x61881d3cc3868ed948ed4a5fa48c7ec74b4cd448d464cd6f2d84a04424798d90b2dced559aa2acd546c8911622e66619d48dbb4e23f448dfaed26b0940881354559c42d63684cd45ac2c6793e46d6a27d56fd05f106af409aa43caf1065f55adcc331))))
(br 143
(br 65
(k 6 10 0xc121c81102631027caac6484b99efd40a8c60869789512a8ff304f13fa94a08fd3fd3249d4324e515217f8bf530d23c532486136385892bf50f1eb09918fd42444bfe66b7)
(k 7 13 0xa330c78c8c3056f3324a51a671b0fe5145b9e76946e825247ba66a216ef3908a5146cf1164c96b2378c34294b7458a19872b48d33a89517b93330d82265332d636fd182528fd28e3699851c6486bf454d127aade47090c3354c74499230e3a426664d47cadcc21fb3126661be4cf10d61a94e22430d3dc61bf50940851b0c79c3c99a3709608b519e6094a732125ad0c8e91d878b57eccc60a8c86bcde277))
(br 149
(k 7 12 0x1515a43a912348af28c84f10a2c11e27e95e232f1484fd242b77f8ed42cfd182b787d4c3f61e3f5fe3f860c2d5e42c7fa430315f0f5b9844093a43d8e0fe57c0d0b18f0f2a290bfd12585210c35186c9c294ed87852bc616cf09f8d8cf0a539864ad4c6f78688cbdc5bca47ea527cccc3890290bb61e21a794c521112679845299e2ae62711da81192528cf9abc61677)
(k 7 10 0x1e28dbd415463adc294a23a9fe47091199799e2be36fd0b7998a326684ade46ff1fa5b8fe1ec5bb047e96f2324253b08578be2046930add120eaa88a3add12513c4c18cc0c5180bef15ba6449ca2a53f848d3fb0a0452bc5fe232a516e89102c1578a30a3a2a66f126a40bf59f0b))))))))))
(br 99
(br 101
(br 76
(br 124
(k 7 9 0x5fc6d0f38d0c53e2a41890c5512b72663ed062428a9c69e22a7120e7a43c90c5512c50879bcff25a3ee3a894294f4ee2a15498a0d8b19143485158f845a5a53e7f15918810794f88898cbf430751c65a0bf453cc8e1e1b4790a8c34ea62d0447d261d622b53b6369b)
(br 127
(k 7 8 0x4ac51c6420e567b21220d53928938e92d4948cb5451c767e1e31d1279dc242a8d5369090a3514ac644a96a62c869a8910d21a90cf64e1073d16a895b92525b1d11b9ec858a3b42fbec4abc42a92b091aa9e9db2127e4f4ed90c6e3323)
(br 125
(k 7 11 0x23e9fa4228662cfd212fcf407162a5e434f2fc88a4648cfe5051d48e4e49c3f9065f5bc2491890d3d8a12f4f5b82fea2b0c8c0ff235fd242fe472193c543b5113188758d712564620c871cea629b233b64319)
(br 123
(k 6 8 0x16f0d445191438c9ec8c9595364a8e8aed04f316f3b84a248f841936b78791b17e4dd0e233122276a764651b498c5276b7a99e715)
(k 7 10 0x25c4eea29ea3215537232324d9192dc18e8617e469b9fc3c2f9369d9199993f25ca9cccaecee3e545190959fa1a436a29b9189b4641aa5ac9d7e17c2fd0d36484958cc8ddb090b72fe4622a7f2a3232dca8a7a8ac9e120bea4d3cbf098a2a5fa7c9e220b73153e3dd3c2dcfa27c975089738cf45b8b790a261ef3)))))
(br 106
(k 7 11 0x8a9f47f2dced1153e912a321a9b1464347f9e7253b448cf247d13094fa5426678c2512424fb3cce22228abdc4d513094dad490a222467b84896a043c87da12814498c4b8f625d2671938f7103094d87da5c48e224cd23849e56e184498f6710ff3dc86329d)
(br 79
(k 7 11 0xfd4243c61e43d0da0891bf4629fa3ce4b0f40ca446c48d428b7e88928d237f862c3de6254751e691a06131d0a1256467f91b7a87aa74a1246958494f040b169f0f142284a62e4957ac9de711246879722468da4516f90849fb3125d153e6361198dbfc236815cbf41d5724ac2646ed)
(br 91
(k 6 10 0xed1d4f31f20ea7188a4443df28903e53f5a97e461ee7ea12752045abe63e2463aa5492a4429a919e5f2b587a6c40921244818e8811e479a5e223fdda9d)
(k 7 10 0x3f450c24112b58a8b5868fd18a7ec3d03290ff3f41d52b09518ff454974e845bf44ac247ec547f88b7e8973ce128150c7425546454974e83aa6d6a3cc53cbf79c8d1550c4409b97a9e2757f23849ee13b237fbb41dab95189123e87a240f2bf91a3619c871fe3e2867787a6d6af9)))))
(br 95
(br 124
(br 76
(k 7 14 0x4185a68711286a0c6ce20a319eda86c8c88c0d1b4d89b3f6ca3f5031371baa9d44be063f5191c49b919da29e91c649b0a391c9df7150890a198e468197e4e505214c5fa40d1b2368191b50e465f10d3a92340cfeb94dad4a491b3cd032867da92205414c6b7232f8ff1269d388a2c456b3b4aea831b25e93921a1a3298c0d06c5)
(k 6 9 0x2b493a3262a7449862867a7a74ad91a2c40d3aed02467538a454623293d1448903154e840a743fd3538a4556fb09b1032e8b93aa453eb5))
(br 138
(br 76
(k 7 12 0x545219188ecc5518dbf449849a6e360e29b91bdc2229098d1b99838a6d462aea797ca4a37271fc18eae8da1c3883a8aa5f1b69292a6c90936a391bec3f93748cfd2227fbb919262fd4383f4ce3f547231fb2fa781b511a9c6ca7c8c92cbd363b49187120d9319106c50913683698ce241a6e770324697a76474fb4458af3)
(k 7 11 0x1da6aa742d4716aa2426e524ccb53ee6a16a7dcd44d9d622049c6d36f71252d53703038cd556fb6aa44245560e33549a8456881ccc2fbeca78bf095084ebee4e24a849db0313afb4d89ac0cfb62a043ed463ed3610340bb44882fa6d02fb4e9331297e863819e725127a69e613531d7cf340bed42c9))
(br 145
(br 76
(br 126
(k 6 9 0x4653108ea850a3aa4a6d109389312c871494db711420bf3711b30c9430a0e830d28e28f553a88d97cb90ed21cdd6a46d8b21)
(k 7 11 0x4dbdc3148b1fcbe46d214d97148632fb242083a4c7521628f746d218cbfc79c345692143436c953626f1113b214364e2374513786a42d511b36c96322371914f2fc444ea372162c0c185368caa226e220ff4322551093cc54338bb56a50c1066186a43190fe388bf270be38a6dab09))
(k 7 10 0xfd4345193a50c74496064d61281137111465a93aed10da0903425023fcfd4263a4643a96a9b316222d48122240ae5da9f0a48e29b5a8915682fa053ad51da1d5f60fd929dab94f9253b4fb5187d97c3b6069b1123e907194e9033f48b0fd45d0481ccc819fb253ed42c9))
(br 152
(k 7 13 0x5a9da3ec9386d49c6d32fd2367d9e61371b7bc4476856a25aa44449a2276ad47d9e676b553309018a9f2f9133540836a7cb5768ed28c9f6488318aa6c9420682948b29d4852d52546476c9c40b16225f1b53303)
(k 7 11 0x991aa6493279c34519ee13309445e61261224c95b1142666ff3ce9a7b0f3868991f64d5e6d5848fb1253ee32ff05ac85326ac2424ac915136b563206192a6492b264303a68419264d499b163a20c938cbfc26a938dbf49a9259494d0a128e6ac90ad36a6ad58cc0c0fba1a4f1d40a6a2364768693a05356ac26b689)))))
(br 125
(br 103
(k 7 11 0x18639d0e2246dfa53c7311b76932c38caacb917248861c54fe186830c33490e20c874ca563210681265faad1ee53e423f8a18e2ab236c92427b855849333cc41ddcc311633d3e2a819a91132499132c38ca844c94330e22132c38a8538f8954fc48532486221425f0fe2b5713217d2188d0e461f26a8b9649da1c5250ed408eab9a198c0cc4093220693472fc8c0bf3510a9950b0e369b)
(br 127
(k 7 12 0x20d86ad08948d2ab715a44a8c52532a10a36188948c44be56e43862be533191328e8ab2324cc5320d8a9909d99906112694aadd2e106992744cae5f229eb713ac51da255331991c8425a955b8c3938b79991d2dc4cd2ad524a4cd3f4aa651226a6728c2652ab791c24142636190e558a312ec33e49ec8e4e284c915a872ac25525355124f646998c8318a6971197c9122b646830837caad8b1b)
(br 143
(br 85
(k 6 10 0x119266b70b728cc34a81c6431162a5c132408514ab162207bda52140a542dd2a9111d3487330c5f40a866b1508db0d0620d15135b1c6d8af9)
(br 76
(k 6 10 0x2a6a6a55211aa29a894ac2416e9561a931d2321534dd7d1998862c852e18a4a8954d9462b111154d919137091371533884a929b51841a9220d2a5f05f4aa6d6f2323a968969462af9)
(k 7 11 0x4542369b3186351b244e8a9a0d3651adc1d4518e915649f2c3041c553626d46284ad0e2569d43252a3aa8d86274a28891c48ca44c617cea9b0a218d22ad0a31f8a330cea955bd3488846d8691b243c8d53892b112e536444465929199d3a1f288c6c41b555a3545cb254687)))
(br 159
(br 136
(k 7 10 0x15a30d433546443a9ec512e186ad2849b8a897849fc50d2b558fe8c8a1a657210241b0c1fe868ca64ab5085acf414d2f4f4644094f4caad8a27a8a91b3ab244a902c313d8d828d45192a2b2a7b4391a65365f)
(k 7 11 0x9555bb455b5448c6f4e8a69bd42c91213e4de1b5927687ca425097e4699142559251274ad05320ab2052a5f13540a2426d33236ac242adda6493220499628c30489d592409214cc8d3612a2aaac9909b4c9e6c950820d224d4c540ab44d592a1379330919ab0c1f8a133c8c4a95a50bccff15))
(br 167
(k 7 13 0x889c4991f26a9324091d4449ac566ead11564932a12e46196e04856f2311129ccd2ec52e5323cc43ae4459434bb144848131add3a0c679b243f51991909485154ba65424651108161c543e4c61f26381c9c40986426861868733819a556f234d8999034ce631113199c64999e68c9335bc542662aa066aa126681899266818ab15565f)
(k 6 12 0x899b811331a0a3a9921281d34a6bccf993820e4e61a6419cea484f919d329b9191113309090a663249e3a20490a66128924ef915a4a88730d274c8c34d8c950c56be7f))))))
(br 77
(br 129
(br 167
(k 6 10 0x15c9924c7684c9db2d51a1c50cc60a66340943438a1d4c3e53126325a198d234c91109933c8d865f018d333112d5cbe686424a624c7c9933b1724cc8cce9f)
(k 7 11 0xd54d612204c992a7d0f078c25aa21f256484ed2b1921f252baa3c85334d25e0be99879534ec76ae4326fe87c941e476a14c65f4fcc41123acb61e4f8fe2f87f13e3fae443cc65f5a890cbc9f090d153b96c3ddaf922a16c4564b3b0be9293b8ad7d3e2233148c92c565e4c4649db3b48e1f2b))
(br 149
(br 126
(k 6 10 0x2d47122a8e892a4cc394a045cbb45c8b99789330cb92d63e878c3225158db2443e9a43c8da1f2921f4d4748dbb66224cc323e87d4e2a2e4a18b73397d2f1e29890da8c7c98c3e4699)
(k 7 10 0x4f44cd442d5922d4ea5ac5ac8d331f126888a1c94b56489ed0c929e5330f093192c38f8c36789f1871f33e220cfa9926c904ed0d9eed87bd4354a196e999f899132936785353ba1926252a6ab32591a644bd3ba1a46ed8784f89967a4c43c50aa33d4c9da494ed67c8e2af7))
(br 145
(br 143
(k 7 12 0x2642d592255325bcfc3a87d1359d9353aad5922547516a4aab42e92d496ca8e93b58d1d3a955330d24a5b8d5292998a9250ce95132b192fb5d2622f723a878b50e2998abe48ca62948a8a6481648b5284515e2c986871204c99a898a645cad5f2fd1022562243486ad48e949a6c951508e2d88696ca9a7e67288672dc61d0cbe954c851a65ab09)
(br 167
(k 7 11 0x1545d4f4be991512f9d43a932cf16e948f30f135a88950eab9204678be9976c242f8324eb3d9082056e5f1c62a172ed2de1ef903a8cf2865f2dd330d06d4cc66a24bcb74588712a5ca7cce47425512a88ea991024cbb612fd)
(k 7 11 0x13f18615532cf0c99296a4f5330f1da49492a8a16b4576d2622f718617d6a5acc32d49793eed888ad97d410beb51324388725a90a64beed87be44f8c93b46292a92a644f828a659f0da890f7b8631f24959224a6317c989853276c3c264c32fb3e36fd1323b61e3b4fe132b92253e1da12aed4cc3c2e24aa64817bcfcbf09)))
(br 141
(k 7 11 0x4cbe5091f2c30ed3189f8f79891151ced7c98d321daf949c3c4d5119f888bd44093276bf49aa2276c266218c2147931926b5172ed7ca7c3b4c3888998682fb0c38972ed7c89298681172ed2644864a4285f4cb25facf26a081266bb1198a2a1871135488a2a41b25ea1022066267ca42d6524d512133518a99ec97e8c920c4352db298a8aa64264c9318b949ad42d4992f8409311856a5fad8998cb0df31f)
(k 4 9 0x1151157b84c90264c544cb3dfa476121c5f31f)))))
(br 143
(br 65
(br 97
(k 6 8 0x99102fd0f72fadc444d22dd022dcff26a8abe5225145b9fe7ea55154cab4466468a89748dfe22a679a48ab25ea0c98dc54a6a524cc8dfaa1)
(br 76
(k 7 12 0x4ed0d13b86a134313b4495ab7091c75114a9ab192326283149544a2b3b5b88ac64c52792331491adcbef71156493b25c90d34a6cc4a6a3b6b958a8dad0991bf442a2a23a8accd8af921a1fa8d8aec96675b1274aa4299d351211d99b15f209584c64c52a2fd05117d2a62ade46ff)
(k 7 11 0x19e7caacb70d53261a48dfe444cf1ff5348d1741087648f70c98dbf491bfd0325119314b79f843956274ad1425328d9f117a89d2b5f22365694655cd4c52dc5698af97fccc16e694a94240845502a12b45ba56222dc2556e40ab5ab09)))
(br 53
(k 7 9 0x3f4b712e4f9092d55a204c950c6c49d3e558e622484a5ccf3e4c7430325fa8192a12a327e15711325ea4444ab544aade122acc92240d23ad352ab77f8b97cccc48881286ab28d2a1118a9a47ea0542c3)
(k 7 11 0x7ea2a67a4c7ea12814448495ad50935abe410267a555639850d2467a54b949cac9f88a8b94b8a16489755824d425367c45ea16e954761216ac516ab97cccc649ee205fa1f29122240a555a0e269324f70c98abf542c3)))
(br 149
(br 65
(br 127
(k 7 10 0x9503d91e3262a74205115b899addaa20494a4586ad0816188d8ce5149956a104a48ead8c9fa62856c649795afd15ac518a2b4beb7918b73f4c548d0d4b82864b271aa92c64fd1514852a92adca8a824750290b151299)
(k 7 9 0x19276a23190997badc132a13898a2b4618c364a8448cc25ca65fb2f1fa2ac8aa5e99819fc6296e3c4f5888b76a88c97c8cbc46296ef713b7bbf5322ac2a8e29d76c3c1d5861db2722276c661e13243c65eecf))
(k 6 12 0xfd0fd0ed192a18cb3d26f719e5b956157113243b556f599850aace60b7354c94a9727d2525599f251fa62ad46798a5cbb5270f04ea452a142c944829e813b52aab98895122ad1da9d12655a862b03))
(k 7 12 0x568ad465321865693f33d2b1931462c55ee15ab71425687f464ad4ccfc5095b2f33e12284991332f1414255acf7ec8c1c4c5142fd97830e22f59fc6c192a12ac9193b8a8b744a64fe22b3b0ad7ea1e5f03)))))))
(br 124
(br 64
(br 125
(br 138
(k 7 10 0x8fa56a7a42952b42be9e13b235fa3613a49946bfb0c9c2bcaba791f2bc2bd076156adc49d3f90a224fc95a7e96c4457a7f21a983ca649d23e93a7e83b096117ea312a918da6c26ca22a6ad2a6670db1b438339235fa949d255e60fe79485324ac57ccca9ab29acfc9cc7c958af99d3d56c5)
(br 129
(k 6 8 0x4b5351459695f2ae6b1b1369e89b2de5a27a9ba2899aae6a62c441734f9689a9c432a6ca7a54c576a7b21)
(k 7 11 0x14918d2b0835697262d845c92a938955b8a7ccd3d4ad8a14a7132c9a8eab90e24fd065ca6c3396e53cee9591f4da544f545a0b16225147f25aaaa8ab7172a2a6c2ac672bd2a2acaf4fd7335099132ab254a232b160f2125aa28839121dd0790a544a8971213ba555621d5a639a9355164e4bc4891f90a54a3d145794567bb536475350af9aa3b332c2a0a234511fa08ffaac858b1b)))
(br 118
(br 131
(k 6 8 0x2e4952727111b5c8b0c6d2b3512d276465150f28b1181857d14a32464e6870f8da6c4fa220a329879294e438973318db1412a3b9732b8e8831393f9169b9193b4d4514cb2919e4fcc636fd)
(br 149
(k 7 11 0x3ca944e95640c9334d3e9518a3f462c3d56b91a62adfa3f5723fd0f2863fcce3ba958a8309d252d3878fd7f972d71fe3fd3ecb24e88a2a484a2c9cc54d606bf0a64862250ca2cbe062aafd24cb59269f33e360c58d8a6932434312a4e8555ccb61e9b)
(k 7 13 0xaf4b65f0316f969ee5164e0be3f4eecf27e3614597c44438be378fe4fc86060d327539b0c7413b67a56832d0a2254f22565b1114a6292b2187d0c13a121a9a949b255a7438785299487a6e46d70c534c9b3de221dc4fa6c3f49b4fd0e36cb03a8a2c9d4a62c451591852c845298b3125a294c590d0e06bf)))
(br 97
(br 77
(k 6 11 0x4ad4324d1521121514b79192183a074f103a79bc3ccde3f4be1fa5f079a961a14ca38a9fa6fad896a367b9dc971fa46e425f4ac7c91a560e24b52b0d8f9fca7a562563e83817eb6ad25636cf)
(k 7 12 0x10e48ab433e369512946cd32f8a0aaac55799e4d52726a4abf488a42c57fa0c438913b8fd2f88dbf4b74188727e7f2dc46dfa265295ba0c8e8a31468dc9cb78a9fa3f52d3dc7ec6e1a774a8a50f295286242994a56e485153f6368362c7c5b87717c9aa0dfa4841c6362bc5798e4335057ca642b71292f9334a4a3a53215792167b4cfd4a8529567f95e710ab4b97c8da66a288fcc5fa34caf90a558b07))
(br 76
(br 160
(k 7 11 0x5f937031363a943528a1a0c3c9a69b0f2cb62c3c3a88326cbf32d4a43d8b211961851b43d365f8939a71b24e62c3e57450cb2fc81a1e9b3a85bb2c2865f53e061545187a6ca7a4e7fc7d2b2d04ae530f06fa1c6d361a70f6bbf44ad0f5b9572576946c26e9f0fa189b35dfb0d)
(br 150
(k 7 9 0x454b9254939a65b8b78fa0c4cd2a388578be955b857a66a7a55a707256448e26996ecb0ea93afc8a90316ba2c3e62214954f4b68bfa9887db69e7529f1588841d1f53eda7520e8f8611125ba7a56429b)
(br 60
(k 6 8 0x52a0cad10343e7a1d68a9b23693a5249d0f4ce3a16f0710fa7a6e8a9510f98a7a1434da0f0f8eb142dcd331499c7d062545f4f495d245b47649d3d363157f15)
(k 7 12 0x48e4e1fe3161e35cbf47c7fcae4f618e88fa0c9b2fe2a4745fc548194f9189b2fe4e99d162231429e713157e4d9065c9973d90da446d29266518d31a74387c744d97f15b09031270f18a7ec6e6233c5f3fca791ba18852369528a6c699fecb21e3f4d31a74381b5c62afc38869d3d334a89b41c1e4355))))
(br 69
(k 7 11 0x5f0b7418ab62c7c5b9fa1c45597d8b072062dc7ea6b07999120ff49bf47eccd0356b5c3f4f38f897a369dc0cf38388da065f35c90a1b1fa09453f44a646819457997c909c69e9b0714e84ec8e2a2b66a0e29d4d9152430362afc0cb213153e4451b3f49e90e79c854acb)
(k 7 13 0x87bcd2340c49e223f63629429b161e29607430f388a1a29606bf14a0b79ec3e4627606d71234ec26cc587bcd3e21e86ced4acb11b2dc8d89d87d0eca1439dc354a1e70f6291b33cf39ac7c2750662814d26ab11f3b8fea35c85babcab0ab9a8b7969fb1f15e559353f54611147e6a5123b292ad6ed716e7e8d32de5a2ae6b074a8fd658830835293ac52e43f4d310669ced4a34cb74eb5c43d1b52b2cdf33))))))
(br 74
(br 96
(br 125
(k 5 8 0x90bfc8da461fdfe67849e3715649d449e3a46e2a19f1f8ca4c8a92145519a29e6a5)
(br 97
(k 6 9 0x4ac9f95e67c1c91a568f843cd5232de0f29256294a314a519ccaf33e0e4d52d267153f63f1b091a371947d4e05f4b9d60eff)
(k 7 10 0xee4b5194e8d757a4c839fe4eadc7f9ae13b0319f1b3fe561265ba744d51d7fa963e266b711948666a583a2c91a0e2322cb253a20f4340d232de521fa879079090796c8c4860f3325b037f9351e414d8a4d4c6699443c87321da6a520e41e8641da613aa9a1ca9946758cb2636a7)))
(br 72
(br 150
(br 91
(k 6 10 0x7720e8f9a44ccf348e0e571e70d256998fb1872b1f683ccc28df61a58699c7e9a20ccb94bfc45a523b4a1a3e4da9cfb318fb79a7429cd725cf235cf63b506ab)
(k 7 11 0xff2760e4dbb44dad447cff5183d43a9c459f628ddacf1079a895c34fe0ea43c6d0d8f84dc6ca3678831fc3f93346d1f31a9dfec320626e4646da647c3d8a72b34c9b2527f8514dc1d6a46c8da9c9b32c4649b8dc1dda9f0d79591b7a8511155a2667dc860e29d112567dbfced38883a3f3323ec31119990329e39cceb2a70e6889517fbec9a90aed8c817ccf83cd46bbb5a6ab))
(br 161
(k 7 11 0x869565a9db0f0ed55c0c33ca2a5321838ed819333b61e2d4c386b4c4654e948ed5c88fb0e1af70ab2dc4da3ec9538cf7d91d4844dc65da9d1561cc28a7c52a6a88aac8f936c9538c926a26e2264a7d6a1fa9ac7ccf619454d44d51226ce6cf7d8a716a27a1d0f0ee4db3c31919538796589a98cb1bf60e4da7ddb1b)
(br 40
(k 7 13 0xa330c61bf40be854b8f64393e3b98c4fa6c3f96e2d61a29c9f26e3628b7114e4f96f517f87d90353cd441add567915a3fd6e15a98adcca1ed191ae8fbf47f8838fadd568b083558c35391f32ca7319361367922c7b20d6ef716e14e9f8d85bd461a5c90f53cd705f33e6a5bc1d56d3)
(k 7 11 0x13355a9ccf19e5299213353c6556711fc6788b46d924fa6c4a4f32ad16b71ae83a62d312b4be2a678c3294c9868b721cc97f85bc54fd11f8aa6681c65563245391d5166676c653a43c83c7441d5719435a616b2726cd30d252839a9d5667c642d4c6538d326d3e67b263759))))
(br 56
(br 144
(br 85
(k 7 11 0x3ec99c1c4ccee7a94b4fe0e4d52d8dc7c5b9a72b07fccc8ccfc4399f437d8fb33c24df6af0857dbfe5630cfb15e7fcce0e266a1cd48dd04b79ff4d8f91c4c44d667197d9338389333ca58f8769a72d24e5641c8dccc52c7c9fa1eeda19cc3b5a6819034ce0e30e3e24c2fa7449a06671332f8932de3f2d1da9acfc4ad86819262de66af7d888ccc8fa7e99bedff4f)
(k 7 11 0x30c9924ca51f6768a69e6695b8cf49a74839f6538999db432f843936fb97a1e187070a2fb5792b232fb41d9e3d52d12f3525b658fc6c28a5a6b81473576c65962668953c4d5db197d8c3186fb13f2bc61a2eab33838a5097319da99adcc30d74e95e42a4e565948d917350c3af9332d12d4c92661d363eff))
(br 168
(k 7 11 0x444839ef191f7150653b4c64999e9d2564ae2a4ac9da0699c1cfb8c830d338cbf63eab1074ae2221c932ac7ec7e32ff13b8f8c3938930e62de8647d26991fac395829e76c329e7e8d793a66470d0a77f99e41cfb5781450e4ca9c539daa53687fa9c18e0eaf28a24e6a6d998970c38f93583aac30e0eaf29dfa157350ab3bc7c839f653bfc83b3d471b)
(br 136
(k 6 10 0x14d4c446df7354543de866188cc6df74522a8687dcbc87c7c8aa1f2b0aa57917335593b690af4c82f9d5566116e43d5621ecf3093a11b95ccc55d3c55a36fb8a887c6c41cd753e6687aadda79)
(k 7 10 0x29c55bb4f230c3c4da868f855bfd453f65650d1f0559861f2b96c6c1db1b9aa8a514f2514c3191fa14f234ae1e29ccb09b67cae364bc65c6c26d332b7b82dd332d8fc341861e1db191337ec7c40d33538c30f5589b19f0747c448eafb1352894a64a9c878a544883d158a790ab3a9847ebb63731))))
(br 48
(br 76
(br 127
(k 7 10 0x25b2b46d0d10b1925b1f25a93941535458c883d158b11119a2899a8f2b47d19a68b5466c2314fd25719aac8423721446568f9213f60e2469d8672c90b4520e539474ee3efd8c82fe6795bf5278682aa8fdacfe5bcad0715641aaa8fc665b51)
(br 85
(k 5 7 0xfd464474a6964a6c7e33111f66b94d83bb487906b7)
(k 7 11 0x1fb4123646ea2932a28c91f5464f1125626d2b87891a6ca732e3216aed2de0e545111fa93a1e938691941ccb20ca70da5a9069b8d95c41cfb47cfe0ed2d0c643d0c96c7d4e23e4d8fd3e0fe578ec8d89b878a0c351b8f91d261fb071967da0f1b7687ba363dc4fc6e869b14353d07a2b148dc6622730fe4f8b50fe533d4a8a0648428cc61e21e369b4988d92d83cc5dab9)))
(br 92
(k 6 9 0x21c6b9961371b769f610f47ca27f1dd6a931ae7d8871fa62a0e561fe76a0c76a1e0e47c8da0e8f91b99cd4ed3baac3f8ee4d51f41cd246d0f26ccb23698c1dda9f)
(k 7 11 0xff53b0c4e8fb35d5e9309b7696a41cf32d883ad4ce65a7c6b83bc6d1f314d35a8314d398d348587aac7f876a661f9e6a0c3d3a1da35d4fa0a630f55adc4996e27c9aa3a938da1a24c8727dfe26a51b0c9327496849e3296a431fa6a3a2dc2dca25ad45419abfcd289)))
(br 40
(br 144
(k 7 13 0x2d4c325683a645a89329cc3248ed3f433b1436a6d3213e53c64d3116428ce9b64c6c5a94e29ab77d8b729caf618539db1923e7d9fc7da3e9992b76add920ed65c6427d0a3f835add163395f2b2569194d99c1ca2a9a999dafb08b19e9b1f4cbfc7f8674183edfe7699d0aab)
(br 168
(k 7 11 0x156206a732cfb47dff191967da86137452d4fd16a7ebfe564d63f1b1fa276a79ff2b16b1f7b89f136cf47e370d20626476c0cab0b527c9991ae60e16ac94cc2ae6afb16a1ec3696a875c836a1d3233d92ed8dcc4658b5958b5236998684d63f1b40d332665acadfe4bd334ac8321458d6e4acb6795581b50e3fbec338f62372b47cee3fad57311)
(k 7 10 0x5ca1b6905b9db0f5589b2bca1a33638d887cad1f23e3ee8b197f8b18a72dbdc7ac3cb1c6e1a790b58d9922068d9d4b53b5721270f16a3b5ea64c6c2d89ac6d6a0a71de9ab787aacf3311563b4b511b29cea8ab249212b47d6eab15647d2b5bbfc3ecb543d371b136256b755c54256b755bb4f311)))
(k 6 12 0x237152367fd4443a744b4eab916a27433e36535fe4ed45926909f2dc933191b799561fe3998ccf2aea23a893c6cab8a8a1a9d3a26c4dc6c5baadda79))))))
(br 92
(br 79
(k 7 10 0xed14ec524626cea1931b07f26e0e650fe4d9d5da4846511ba8a523d9443f90f4452146d367514e5f83ac0cf30e71b4d846ce69b1fe0e5d5aa443f93617f271223f9274851b368ea9b7a87f41c3d891a1dfabf0484836d3a8ed11b48dda6d438fe9b5a820e7b2468730cc426d6b110a0c46868194f2d54191c858a99)
(br 59
(k 6 8 0x933040c29b20e8fa8d928528620ed3999da43d1b22230ccc0e29b87bb52623a86a426164a74768451461371b769d48f8ad228eab54983dceaa73b495a0e8fad59291)
(br 49
(br 76
(k 7 12 0x23e53e53515061a4860693035e562bd3721818510ea7a90b2d83895a4e8dd4426e374186d1c17c7f16abf818510bf17f653a951429eb2d839515061b2325a8e91d2a32d18a5acc636ed0f52d64e7e81c52633c858aff0a2d4419cea38c868207fa894f4f5659092b41c9b489d4859688f9ac3d58a47e865f1513fafc21dda3aa6d6b11)
(k 7 11 0x16a60a4c5a8ab7d8fb1437db25460cf7db253646c0ff29985af332d41c62281bed268512746d33379f646dda106610e223690a6cc32d24265498855152109ba28833ed0726d0a6164a741371b7d89b7689abec3abb55601c59e9b8dbb488a061ea3acb5558dbed263ec9d11b76a6c7a883cb4eaa76491b32c37a6c88a1a1d636a711b4d84dc6d9255c7d6a91))
(k 6 9 0xed504ea9b1073ed463b4fb2fc1d5a6a748b245068a262a1c3c5f8874dc6d21aa9114849390f69d05ea1fcd30fe2a32344498a22ed43a6d6a99))))
(br 83
(br 141
(br 79
(k 7 10 0x9b18a4463224499224c610a4492249132734dc8c085314924ec66b617efd3149b83c0c244892d4c626485232648775aa441e992897e83ca143ca94214f21d522b54d88512188a658b43091224872488909137a6c558c687ad8a518a8ca7499136910609dd0e43d3a8527625a2686d3)
(br 69
(k 6 9 0x1ea3aa444dad4244ea8ca744bd1f1faff3a8911e50ea515a08539b041d4c6918c85fa45fa0d3591e4bf628ff2329d1193aa44e2ab)
(br 49
(k 7 10 0x2333f47cff2291f1bcff3aa444e8f52d47548aac3fc734489fa3f1525af52d48f873a19d5221d53ac9242308758ca823c869a32f50e67fb14a247c4e9bc9089b87a3ec5a189106f48bd43fcde8f90f4d9d65a99)
(br 59
(k 6 9 0x15a44922214769d4c5a1cfc3893662c7c4e82fe323c9c4436329d9d8790f2c12445f9432fce67143a941cc79388c34b8830e74317eaca86c534d3aab)
(k 7 11 0x37a443aa241bc7e9a675488a19bc699d512c92a6123211a648b24eaa50c11d85150c3ba98a50bf4894a7117ec514a9b10726c89a1b4e7e2324dcfd2f14abf3fe06871231d92350c7da867328e7e818512fd43388bf17f037e8870766f1e47a90a514d9070def5143a99cda699)))))
(br 85
(br 129
(k 6 10 0x4fd2f096a6b154667e4465efb2424858a4866a22c912149da667b8cd3c96a522d65e43cb599862c441e4714590a48cd69e14b199dc1c14a48cd6322449d294859088727a97d8c31d3e2343)
(k 7 10 0xb093142c3c8f898c3da73b2869795358e3e8abec5a8268eb113fd321e487a3eb526a7f9d52225e87a9e8fc44ff4e90f182ad2d443d82454f2a5121838b78f85bb047187a74ee455192dd2f29e8894f90c1c4d60e888b78a9fb1f16e3891f7ebfd1733))
(br 78
(k 7 12 0x8f9453165e18e872108aa6d925b9151154cadc1ad0e184a0a33214cb153e26c7bc645bbd42663253d6f1510f2828cc8532c531c8c3d4c929632111a1a658a25b155bccc48496883a867590a2ac94d9155b98a294488a538d142dca348982294e3150614cb16330321e29e3f2b635ade464843acb425b4f1f96f1981890c0c3bc3e860973348c919459998e0ed3)
(br 127
(k 7 11 0x8798ca527c96a5e41d199fbec9e94f838a52149abb4b7a7f3d8c86327c52922c122dfa4a4fd27ac58787ea7a9fa8b197bc8c107aaa7b219f8c15649a8b55bcb4c64d452adc83bf5173314f4b62226445a96420f725b554c95a9a9d4c5038cf6464f6769aa9414532458534fa163303)
(br 134
(k 6 9 0x47c0e2a52449997bdc4c88769c3c878c20eea53891541cf71a70f48cec11618c9fb18c353e7e918a8264c64fa6c3894f2b522b734e1e264711a645a45fb23)
(k 7 11 0x11543c4fa149d8791238ca0ec12865f9433b9c50ea508cd0c8ad3e467d9194c54387827ced4387531c8d3b4ce0e910d3878d3838a7c8cfb8c92341c57beca213d87b4c8cbde86246839f65109b3acb497a7e87d0cc626343090b168683c8d3e990c14291220ec316a7aadd223b483ccc3161e8a84fcb60f230d3214c583d0d322d4c110343d2d5ba448392d1fa8aafe461fa8c9a675214c581a64af29))))))
(br 101
(br 76
(k 7 10 0x10f050def2f88895d3c79cbd1f8a89b2dc2ddee699431c4c745879cc8c86f4d89b5f8909ea9b23e8739c6c3f8b74182fe56f709fa0c3c8891928b5130c6d3654452d04e30d10f4fc31c6c38a9491a7e3224c8920d6e3dd1b24c8da7d8aff)
(br 82
(k 7 12 0x12243a3245cacfb3cd0f1361da65388bf22c488e24cced8c8eda19dc9f9d8890bf1ddf62568ccfc50e7eaf9ddda710b57e9a622c8abec9fa76ed8ca443151676b050f1b07597a360eeb54889dc6ce30d0b63889f0e2672fe76112c51c495bdc3eced8cc6c6092238bf50eff)
(k 6 10 0xca3ba443fdf6892563dd1b43cc62530f3b84348246c948eb0f3ba6d2221e9490e3ac6cff44ad4434895a88783b9166594a1a9b48adc22d1b3fd1247d0d3fd1b04d996367fbb5229f)))
(br 65
(br 69
(k 7 10 0x47d3f32a441fe915bab41bcae24ef57f88f9cc95c34ff5ba648fa0e137072b87fc84ea10d3fc452107f8891b3fe42674ca943891f2fc5f9d592224915285f9c4444d396ccc959198f9076b8388c3193157f211195fa45329d1824892f1fcaf27e2be5efb1fa294ff1f629193f4b73fc465fb076b8911fe0ab2b76a657eab)
(br 59
(k 7 10 0x182ad236a51458d887d0e069d0629434bdae9d37ccc0e30d23eafc6cab528c120e3de1a0cb1f8da455ac309b4890743c8710f1e5371b10f388f2ab5290319e244529c61f4328a6784994a7187caca1a0ed7206bf4ebb4186ad0712450ea58d8a527e93b24cf4e89d2b556fb)
(k 7 11 0x8916e2dd369126621cff7d89b24586ad10fa197e0de5f9d4315f676a1e3686838a1c43a4cbf7fa944487d99432aad2218248a3e55911112917fbec434ff46d22c35694108fb14aa4455aff0879e49b5695c47cad5b9ae3b5035faad321c444b2430ccc8f9fe5589b6791519f4564bec978488e32b67921245921842cb044d9c57eed122242fb09dd0e1e466431f6290303730d1481a47215fa653a63)))
(br 56
(br 95
(k 7 11 0x819d5569111546c485fe47d158da1c8aa3622a90a3693559ddf61fe8776a94528930fb46d2681abca37f83aa4c46d263b4ff81a2d56990fb4988da4c46d2749beced3b824606ab08aa8b199188aa46069925e515198da4d169d)
(k 7 11 0x27486921545fe991f622d561211fdf62228b83aad32079195f6870fb438439e4978d847d869724d567752845c1c9990fa09dc22d3222d5617c3298c7749bed3ac516e1b532528c30799dd86a50f74b62247d274acb59153f69f23a883c8c70fa0a661a33c37b241bc7957a643b50e3ec8cb0c50e72b6bb4eea58d83cd1b499dc4999e24c49a36cf31bec49893678932568db3cc6ed07987e5d5ba2d3a9b))
(br 47
(br 77
(br 72
(k 7 11 0x10f45441c5ac3de67d8ed41c8aa234f3ee476d16a16af348eda16eb52b83b9074f883a7c775bad44f96eed32ca41265b914755a85a95b231ee87a5af34cc340de636483bad526194124732e8eab50cf1d4caed4f86f16ab69cd331b0ad498ed1e68b649453b56e9d)
(k 7 9 0xc31b29430a746188dc454a4a46490f1b07588c356a3b4614e9e4368a54598646d6a2d50d1311856b1b276b6890b530a4210f5a97e6d8d89348c2e90a4489348cc3410a1d46467b9432d637118683cc4487a366121e909f644497a1e9fc86464443696b218ddb4e699))
(br 95
(k 7 12 0x6087910376b050ea50c11850e485169d14a6289d459f646d0d2956a891567d8ab021e931b4fad5fa22cfe9113a08b368914ec8d031563246c7f9570313e45c8dfa2acfe1129d22d8a157310ab3fc440ea9d91c84c699)
(k 7 11 0x2749913e529564cd3a2949d12346e6288a42990c22d642898388508b60a9460a749091699225f6c51822d52216a6192445a74ab0ab288b54889d2acc3609de3e294b50b594891c6e6288a6444532c3839031fe4eccc2ae66276068b14a48d337aa65aead)))
(br 164
(k 7 12 0x60a944590e9d26422a87a3eab1f71b23e7da75827703c8ab46d8277091bb582875286110e45b0460b153a2061fe4651c9cfd3148687f13b278893532264b51fd22bf01da5c9d888ab2364e95607f93afcb4aa2d71dc453221c3ba4c9d126c314a5593a3ca2d8216a871ff0735c458febf06198e367748ab41853a22287bb461ab421cf388a944351b888c2b53c91b0f2868798dc4443cf25a985329b)
(k 7 13 0x1fe992744453222d3b0713a8904c98d0e45888a644ea2e0e21c43bfc6093a21c7f4c8194b58d91d4e5357fa1c7f4898c4c90e7f93a55a2df62ac9a891305faff6bab41171b5694a22d3a09d62c64246618cd045a8ff114c8919269922c45bf47f4887e8c6ff27512bf))))))))))
(br 129
(br 64
(br 95
(br 98
(k 6 9 0x3ed250793c64a1f5333ee2a1e2a524a9f2ae433509bc1e424c8ab27449abe661e4f192ca45589148532495330b6275234f799e24954a0fb7b95f453c4a31112d1e521242514c832c854aed)
(br 133
(br 146
(k 7 12 0x799564d93e26d224ccc454e6ea7c54949323b5598a8911da99989b4509320ab69485926aa248d837d55463385093e48d54a62d34319d0e1fc570ce87142a08f26f4c898d653529e9bc45e60cf4f55a943253a286a7b25462be654f8830ca87528388ca2fd3d56c1)
(k 7 14 0xa31c451ae451a0c212a7cd4edb8a522830d243552433d515321213aa645b50a26c9f264eb4512256cd44f9554cbb6625f2824d65248529919353b6626d0485330d3a8ad9a9aa8912176929484ad286a7922ab27ca1a9ea39ab04283219d9e626e9ec44a09070d4c9434dc90a6f3d84898a57112569ea872176a94af876cc52b9f8356fe71a784c54533bb50953e6f15))
(br 77
(k 7 11 0x115132832523b50991ae49e8b976832c9652445354a4ed8392920c76db490a764615492a442aa849f9093b54f97892cbebe9d8a97c9e886a649fa4725949da1da9aa8490a52998a9b43262a9a9aa4a4c94d44eb564a892225b62a49d352a62997c91a0c7693b25ca876c4497c55211ee1bd3b2525e93a7691c26f6a5)
(br 154
(k 7 10 0xa52844266e64a8c3055e42515568b930489518c95098c20eab28d724246d5691519323508fb495094354a0dea5449fc60956112c15189ec8d070f34995715508449fc37a0c44a8c9e8af99a1c7daad4a71)
(k 7 12 0x26436c9494c34529aa92a243b64213289304a793d3b67648682a5928a2944a28f792a7aa5889c4a29da4867a14248532ed4f52915a4c93f312f90d1aa57c84da242751932516186a12d5449256088308992ccc505239094184cf43f81c50f6d10f258893d2835584bb54b27)))))
(br 107
(br 76
(k 6 10 0x91d0441d4f91c4491ca49fa0e42cd398a9e294d544869c4434e9f2191cf443d1ba0a424c50794bf491a422568dd05fa4464e25769282a7c8e16256530d216252a1958a548e7a2846f2953725)
(br 106
(k 6 11 0x49d3348c2675f2890f354f4276464ce0f211162de830d24e2266b0908752c9421d4a4e9254256e9a90927eafc953715)
(k 7 10 0x1d52315a50c5448c91ab4a17f890a2a5157cd4306823f51515f359992b1433526e4b29133267454555a1d5154a845484a26be951094a845ccd093aa2aad9a82b4ca274ea4ad0424c8b5693a4d47d4accc4dc9652b709290d486833d1374f08da869ba09d424b438793d7f943a7a1cde454a7c8486a2a90cec53cde3f8ce751fa4da1d16a5)))
(br 77
(br 131
(k 7 13 0x14f96c444f90d485114c896c45f62dd8607f90b5490cd6134721246ca7c866a17d0f2bd0d21e274be57d3c9f07f7da9f238891129f216acf4978c33ed9225f458890930c7d9a857cbd21424fb6ac5405b448be95315324b4a2cfd87290a521e1e53d0f2f8fe192635793eed)
(br 167
(br 138
(k 6 8 0x96b2497a6a21296a8e1b6d14a17d929d11125b35798874b49fa5a6f5188717c929bc64abe5f5324a194792f85f4f897db53524b0b3786d4855ed5)
(k 7 11 0x4452506315d5e494de314ed0a6b94f842e4a25b455a6223b643532fcc44f451bb5723793e1aa6f27cda4bcf32fc8c9292d495922435328e6a1bdaa89090c24ed1f9861aa4fd0ba19e65f1db0f438ed49476b549294d3e222868a384c9c3149dac9ab231a64ec8431489a19aa3cca34ec94dea5))
(br 125
(k 6 9 0x12f11b48450cbef72265f310a3174f788cfc7689ea1d3f2f83f3549921292cfcde0be753fc8c578496bf114d67f15)
(br 149
(k 6 11 0x8acbd0f14a7725a86a528a9157693b92a7c92a2aaf05f978ed878ed3b8506628a98d5e8314a14b0f4388b246ed2f95e9d1125286d224a5a0986224a5928ee29490a8b411454ca532527e3cb0cbeb7)
(k 7 10 0x12524a769ee264b94f8595334142462aca94c945793eed2fcc405f8dd6e820fed5848af2632f0aa3c4a19a9926aa525f92a24435219d90d21a283319ec45214c92727b21849094c44fc85da1fc9f1bc3793b76a1c438fe378439e50b2fa641e58a27e6f4ebce4aa5)))))
(br 131
(br 98
(k 6 8 0x5f22c4e916af13552848e5a3c97d327f13a52955275567712d2892d455219a865458889ac4b6225f4c92d05f94995da9f)
(br 154
(k 7 11 0xfea30fe9f10e5b90929e912f8875788b262fb424fead25e0f6c35b8ad2950e27eb721c9fa1a0f315a7aacbe15f2fa7643c24ed3f86b0fb7ea4283579093b53e950bea787dd6455c2476a133b3f87f28a4a6b24869e8b11b45676949566b0711555683578ed121849fd3ea1)
(k 7 11 0xc93544393d57c4484bb4095889e5327d91176876a7b11849fc8a9925244fa47317688522c2e55f330855092327d2aed0a12f92ac394bf44be2a9e99228f214548aa43096a8990993f95ead22aa18884aa6457b0e52d32121325f9484c97e222131521a8ab249092184b54424fb2f98609fcb4bf65998849867b27e2b110be1928314c5f2be661467761ca52ab7)))
(br 125
(k 7 12 0xab21c6f2bc988de3048957bf4529256a85f15aa507f2bd2a1fd335294650a266b09091cf6821433d9a8a2a6b2314a17e4695246c576c8450a6a628ab4d4b798a461dc57a847f13d56adca2b154b1115e48dfa15628c458a22418d425195643cfc284de2aca12fd3c19d424a8ad4990e2bf2b0cf4f55abe6b15)
(br 65
(br 149
(k 6 11 0x69a1c939272a90b698a52656e5f0fd11522a90d8d32b72f8fd1db3543cbc609723f55a1848a98252bb4ee49d6f0f2464494a2529aa22ad112992956eff172454c14a9155093a3153530916af)
(k 7 11 0x7e90b34e7e870aa6998a4a5155b8c51334255a245564cade7e5f22a5293b2a89962893a76b7132c5569bc295232261638833a9433c8dfa12d44a658a2944ca1233ab429461264be895bbfc7e94a2dd2a2845598aa59e911454a0a133b21c99ca55a424309161faa537cec30a1c30ca512af))
(k 6 11 0x223332170f0a29121a94a4a890fa61894a6a4fdda9555895314ed4fcc450925142629aa9ad3cfa34c338f6ab27c5866aa176888a6aad26aa161c544566a558c93b53a4a5353b53ec10c576986a5)))))))
(br 74
(br 82
(br 77
(k 7 10 0x67262a0a229097c9f0ca9a8792766510e9d92f4c946821124c9443393b0cf4f28b264203f3cd3c24d06230d1da8487f9285b232849fca1923868898c946820e3513b64288b540ff0929ce22ca5068a9a9d4f2324424a335505121d444944572229da46978fd32f1)
(br 121
(k 4 5 0x10918b1113261a672121b15)
(br 132
(k 6 9 0x57b4c225fe1a55eb713228833449fc53cf13fe6616e699568b908a1144ff0eaf13fa9c8d919455561fc71445aafb156789116a90d27d461aa7128448e6af1444fe53416daa0ce7155cd64307)
(br 154
(k 7 10 0x14f3049114e78a241aef10a2d545986124d57dd7c90a228c9216ad341de564acd741c1dca2f11e290b55166183d9250d0a2ff53cec5683c9de562665f30e0e1dcaf079b29154869e5f7d8911114360f2f119444f34f3fd4eab)
(k 7 12 0x15124695d044dea246cac90ba7a1eab98c5426464a9aa735ea23b54d9884894260c2eb22bd271fe832507795a0e19c5f6b8af7dc841fc91256438ee71288711fd921fd421aaed1d4f311115466b23b48aa4a8cd6483a3271a888dc54a6ab3256089f1231b038d3e2a76aae622bc6bbfc29da6c9354ed908ad1ab2b0e2858755b9e438b2462c662259)))))
(br 106
(br 131
(k 7 11 0x21a84891a15098c90d0ff0938d444d84dd8d3e22e1a912664d63216f33949330b73584bc42be8e19299ae84fc8d3526a4cd1e9e998b716e4fc8c28cd613210fb424ea5587f13a8706157aae661fc84a6c3d96e18d364fd7c26c7f7da128708b424be57aaea210e22d6e3f95f33948949e44fd4351d6e0c7434dcb5db11)
(k 7 12 0x12b09f8dc9449499a88a8cae830d28e3ec9ba889b78c64959ae514ea1f6ad4393e4a4754dc44244be7f848adc38922444f11c445a4a76a467e779584cc8490c248690d42525a888b266533f6b9ec2b56e958569fdf62124cab5ae17c499327f0a89469e9f4dc8c16e43a5610e5bc25f6435ae61a883ec9ba8c952200b751919fe99868a38494418d6e4f932439868248c26e13350b7418994dc95e289))
(br 118
(br 131
(k 7 10 0x8dcc44fa370916e122b74e8872bc9f8d88795eb70af28cd5571513e918b516a919466226cc32ac9f93b26e1eb713f06d648cb59ada7d2227c4f9fcfd50ca45a83cadd3a26c96a65722dc15f590f63890b4f96b155711)
(k 7 11 0x2dc7715e9184cc55232f848cfcff3dd842f8f6a7850a74ab13e2ac8730e7f37090a84486867155d3ceea712128855cc5153b8871358a9de9efb0f6509563fc7f8beab5b8871fc4e9565f7d8ab4bc48a7d0f23643e5227cab88cfc8d9724fc9f55cc42ace227cb7286c2142ab9ac54ef2b0ae8d8995c92b1226522a27c9998c6c649229d1321932926662b92f897a1f2b22a9895f1b0870fe9998ae4a29b))
(br 100
(br 131
(k 7 11 0x6196b29182305214454e9d1325aae428d32445295389d9fe66f127607596c45214d96e8c8a3a7e9dd742467ec394c344869e9d8f1998b93c6a229cc32d45a9fc1e33b5aa7e53350b29a89f9dcb526b33948c326aa14861a4d49b27e3715)
(br 77
(k 6 10 0x1872b075869e34f222a8bec95a9e7dc544e8a730cfb3a92b3ec78d3ea24ae52544789d45aa4b299893f46c4351b5a9872b3ed4f8a97c242998693a4b4b2c94a1a56a7cd5e289)
(k 7 12 0x3063245d053307b9490f250be4487f3fe329910d3fd6e4a461c5460a744d5727893a948f13064a0a3294556a9f3bcac21a43686634490d454ee1ec51a23192423fd8221c754a5e2892c94d2165b89da1c4478888cdd6e3c5a6304f1a1cb44cd821d68b19075918a0bc5130db091913b0da9f8cc6c4fc6d8c9124569f0d252f19aa9c1fe468889d8c8c12264a17c7f8aa6afb)))
(br 76
(br 136
(br 131
(k 6 10 0x16318630d4f2f95eab13662ae44cea226c1fcbeb71463fd0ecaf11238c97230c5f2bd562dc8cca41c69e4dd45e34516e5a88b2dd5715096d0eca50d199494f516a30d)
(k 7 10 0xbe4dd433d8629ee9ea73ec5b9f66bcac2f8ab7d86d10a5f07f2c90a7b53c6435cbe29cd73d81fecb23869330fe3da9cfb10b2dca2d7a2a2aad2563c69ea292b56d4f86a9a8a9294950d1d54d454da4a456d4f91c3428ae456d4f91bc4be9b))
(br 166
(k 6 8 0x53c652b16f071073092b41ca29b1f63d8932dcbe2de0eab0c2226420c250c65099b9250b7309471953909485aeff)
(br 148
(k 7 10 0x48c465612fadc918f144bfc2dcc25ccac449192b6461e27f5b851c8d5b7fa9c909314989895d6e43c3085f145732b9193105fa1adc92c8de29b13148c8da46f156896bc5122244961f234db5c50a421fa69c3c9f91855984a2c844cca39683c96d21a2bc56f07)
(k 6 9 0x24e85a32ff2dc465561d5654996f3116e24292adde256dfe8910d14eff8c8436ca5121a2dd279697d5a0f1436ca511531861a788755c97d3629e9b29c4b45aff21a9285b8fed726ca396bc51323))))
(br 136
(br 58
(k 6 10 0xd7274ad0be9b12d1e54e1ec5f4e89b35d231164d61307788a7868ad7fadc42e9e3d8fb14f8c95aa72f818e9e5f83aac838b91e3078484d9e54e9f)
(k 7 13 0xa7a6e95aac4dd4e6bbfc9a82d66f355b93e13e5acacb1858e6b29ad8aba78aba1a9c5ab5cf73f0a73ee8a4664a4ac9da6c8c2dc5b9dcad9b817d574f7d8b51645793e2d54f55cd6571521e4d4454c596c3e9e22b4f2f84753d5e0e22a262d3cbe57aad861dc8321e5791d23156b55b855c549490e55a9cb54253f07))
(k 6 12 0x5c8b73bcacd726c28cad6b9563fc7fcac9d8bf070c245b5d6f330ab9aa467f87b4b496a24772b41475b9d9ff1941c8c90790a1b430be448f29b5ba9c4d8c148c9badc8cbfd4e4d52f21a97ade0ec3)))))))
(br 79
(br 83
(br 161
(br 92
(k 6 9 0x12536c4421c2ea229b36ca476992252c93b56a2658a4a5113b490cd4eb311219a9354b6221d4c522264ad4ed94c1c495291d492a1ddac1)
(k 7 12 0x44483b249da4a90a944d82e9124297c449929b94876a233f438c1122c927aa59dc6c88a32324ed4465a324ed085d3d234d29e44a6488a1c489833b9288930483d1483a4a62a46521da94b04316de87d350790a743066a41d3226448933310c6a7c1e22264911427b2230712242b05daab))
(br 131
(k 7 12 0x3f488b1418de255cd44f499324ed918b717255b162226ea3bf4b712242b1652252492e418d22ab9a97c446324f49bca5fa06360a375753c31cfe6a870c1156912e66a5b9193f4b713a94b15322754a2d5151733564cec888a5326360eb2946c4cc8de21299a9e4969d5729b)
(br 155
(k 6 11 0x29515233312a69d9acac93f274fa0ea8ac64c528919316b61324ec64d67b0629eeb62764cbf49db14d71b132276761fdfeb721a92a32214489d492264b52947f8899a9d5e21fd7253)
(br 167
(k 6 10 0x3aa2c5f1dc7e98a6b11511955c46621f4ab928ab14b0d2e67691d5c528ea98a4a968ff2e67653142448992228525a889d4a58c848de3354c4ac94e167e830a424ea658a7b)
(k 7 11 0x5ccc6af23091c6d373f12d0ff4c91143c948c9e25ccd42fca61f49b3fd6e21c9e8a29d632ff3dca67e3147fc643c5367fade46294c90b794a4a51e32ff12562a329d24ab99d93d2244c8ea2647531c640ea9194932c527e43b4c5293264a8e2e4850d699918910f2b93249931a6e375b)))))
(br 95
(br 92
(k 6 9 0x4c49104d56a9b489d476876929505116aa6d6a791aa849da3b4d55a8919ac8d9aa4fd1b1ac76a469b929b532872464a4ed989074c66a48c9a8ed36cc6163b5fa7d)
(br 146
(k 7 14 0x2d499284910b53c94210e263574fc9fabf1b94b24d54887d1aa0fac54ec8d314c97c26ca14c8438fa3c53699252916a9b4909e25054d7f84ed7c90a647e936f164831d4436a444da6af16aa244850a2247e88931994196be8564b041129b112c59d8c512144a6de6112fd26d0ea5)
(br 47
(k 7 12 0x12750c949299f89a8ceff918ab3fe561124c99c157114853276b166e12412d88a429962a744c92244b564e6b242968adca67e1328c90794bf48ca42c59b886bf51942e5614a4921a76909529945298a9d14a44b564f5d076b166e265297883aa655731094995926a90b14a9b14afda08a535612274d542c6aa6cc53f5320f24908552932fd3156b1b)
(k 6 9 0x50cd41f53252982fd1da358fac50b586a6a8a860bb48aa65fa264ed629351fe454a54e84c9adab19222c5ad86d30460bf460b16924d))))
(br 77
(br 92
(k 6 9 0x5a9e475079a7c8c889aa19d317682634346d6a6aa1d326d03ac44c907548b556a16d948ea917687f1d53307)
(k 7 11 0x2943256b1b14164a52294c9122ed8d9943a8c95a94f4ad4a4cbc4768ed094a7a3588ad4f2448f1485321332b26a889330720e8aad48ad3c83bb522d5115648a10f250c6d4a236a111224e9fabf1b2fb2450a94ca264c90f253d12a5788369e4a50f136a648911257c91a233f95915a7a45ab25))
(k 7 9 0x294a395629455bb6365f0ab768ed2964ac5122368fe85911628c9192b53b6621fa62bb582b913b9a8ed4a5fa444ed0638d95735268ed2522666f1926a2d54594bf4be0993b4d73716a245da2ad325f628489f47f05aca53576bf44a5da0fa5f4cb157307))))
(br 54
(br 106
(k 7 12 0x48891448875ca8c838896b88dc844951538a8245642af0fe4fc94a2b1b3e912a35fa6492878954789fc13325a89da24c878a9c57ea50998c935093264c30da09291378596f154896324745465e221c9322a94a4622ad1119f89fc455a449720bf3f5b83f97f233b43c491929bd320ed38a945aadc92912489bc8ca2a244f1928529da91afc7f1be4299bf890a655e9b)
(br 82
(br 134
(k 6 9 0x14111629ceb110c34d828a1d4e7117e277594454e9109ba0ab230ca7a89598a915545111375979a8426cbfa893d1363fd4542788bf26e82232a726e22991864c97e4d42ca6a751213bc554ec9)
(br 120
(k 6 8 0x1250ada2a6a752468c92f88a6a4d51192d4414f194844197e4dc969a1364b14f8c8f7929de6a1061ef4d53a4622c5)
(br 127
(k 6 10 0x3b45063290a22929db37050c64a7c867a464a2cdd4f88a9c546324f6424952128e9ec666a26a755445acf622d708520c60a1e4a0c9a8c8c538934cbde32087a7a46fd10e7131642bf)
(k 7 10 0x1be32106ed9094456838bb4b55fa1c90bcc5798a20f232d54e264a11bd361468524c42a6c29cfb9196a875f85f1ae4d9bc7dafc419365fbdcb53289b2be3b44f5424d9be76831064d826ceb415fa4c8899216a9b16abf388ed60a1c931b))))
(br 76
(br 92
(k 7 10 0x21c98a46569fc92a8a34e7a2843fad652d70fe2850a56a9c19d4643485c94c919298a47293b50e4353148cfebf0fe6992307f21da7113b68b0710d4942855f4748d1142947444ed0aa495a7233f92527a49653234445abb50e9b)
(br 120
(k 7 9 0x465294345687f5fcdca0921a6a52a70be5f93626c91b4cf753d146b97e22298a535b4dad40bb232dd363fd7e08aa72469b2fe5229c9fa6e220aaa11fe34c5537a9c7fafc17e222a27f17e465ba6e9b25)
(br 127
(k 6 7 0x485452167e93f8ca140df4d8c8a144c949296a50919889452d4a894325a6b5c49492c869a48485c34aa8a7a2c6429cea42bf446e167e842a84a3a8c9646bf)
(br 43
(k 7 10 0x24b296b87f83a84a78918eb3f2472910a3ac363221b152160ea72327e8fd455924550b27f418684fe16a710a48cfea194afcaa9421fcbf5a890ad4ada0ea12f87d5386124491a864a1bc5396a24531246a192923a0afc98a2aaf8d85a94f210be92a84308a11c6474106fa787f4be0e1425f1be7e57c461a9b)
(k 6 8 0x24a14f639095930d43292469f8afa78a28a3a7c8c1d4c33f5393d42c92d4485cfd7f4111953837d3d36232a70ea9b9fa0f11)))))
(br 100
(k 7 10 0x60a457ea3042c8529436aa1bca89da94a168a30caf2fc7d9bcf38a8bf15e5fc6c61c344ed4f83ae66aa108b5a837c5441d5e9d917355086f05737d1437c5494883cfc43afd4f2b973354890d16a8a83a94f3190ef19a8ed12a7)
(k 7 11 0x20c5553330d823b2e461a8c0895b97cb95a85f61a6c3fd1248891a18891225161a9c56878a9d2249cd326d420ff5383aa9c9b2ba456e10d5aa6cad0fb26cd7918959f71b8aa85271109b5a85ba6c7fa9d224a51b05398e3626d07949fec350972ed)))))
(br 69
(br 106
(k 7 10 0x2649d13246512a5038cd55617c38abc909124548985ad5322127120f21216914eafc112a53f871294999084cc84525253cc4444bc44c8998a91224288a1cb7839c56a1126f0be37a64b748a6c296227896a1231412fc34fe612528cbc5320fe6116a3fbc5121dc6f2529a85fcecff86a0c48e5225a9acdd07888a7cd62a54535253498697d22ad)
(br 82
(br 83
(k 7 11 0x789a4790f2870f24bd4f34aac3f90d19321979197f9d4979e27f8699d90e435194d52f1fc5ba6a165214d632ff3a85922292a428c9a5576f29a2450e23283919a79a557592321fc136759795e1a07f88a433d4343f9225353d9097f9ac65fe25f0d07714cea44cd5e24bcff1a65f1fd5651)
(br 107
(k 6 7 0x12146c90a741d6221d4899abc43c51244535489410838cc45330d0a192a4253632284899a879464a12b622ff)
(k 7 13 0x316929293c858289572f7e97c789fc26636559412ad5a46535305110cb2162bec2ae6a2acf1888fd2bc559e62ae6a7f50919445211e217d573562c1c0a19ea32569bd3215d0d2b4a2182c50be3fab5560a26527457aadf617c7f156af0fe5bbfc6296e57848aacf13fd66562dc9a9fcaf83a0c338790f2872f8486929293a2d497bf52178d3cde41ca8a1683bc4fe9b)))
(br 100
(k 7 10 0x14499097a4c7b3bcac31932fb05aa1cbe3f88aa655e3b49fc549d7d890c54f10be9da7a6c3c5322524850d494c66550824b2742e42c124a4da453abf0a7cd4ff3a9421367f9d52227ea795cff06918c9aa1a7544bc56a1ec2fd19609d43aa453aa7)
(br 76
(k 7 11 0x119224ad3786f3fd6f3705f558ad2253afb1152d6221faaf5085f62c1c5783fc1e524bcaf24688d3c4662307868752d4534aa2ec95e29b0f616f290b578a1b11838b527512d70fd5a8b544850ad442c30bf6474120f11868b50559291b4a54d5aa2488c1de2314888c576c1cac9217694f88c555629a83c84839198a86f62a453abf)
(k 7 13 0x1822fd564ecdc8317e7f9071e2488913fcfc4dcbcff5ba9c1a54e5687fa9d2217f234541a4af83b0d4216e914e8a129c1c56a1d5233127e2842fab66e2b4a1958509dca7a78911d57f1518a29d6a0a72fd225154f50cd453b4cc52e8bf3ac1d571117e53813b839e556a75a8a72ad2213f958af83b0c3ed2b8d88dcd60eab5082fd832114e4da453aed)))))
(br 82
(br 134
(k 7 11 0xd726c38a1d3b28235c9b3883f9fa78afe6e0f33d45692b50f14484bd3fa1a0f493887f50c2495883885a79c536c30f24ac3c5e74f276d7388bf488f144879d451550c94274e23c5124d522464448e34127f0b119a7a7f350791c5367ecbd0e1c4a1558714843fa842ba4676a7)
(br 144
(k 6 10 0x2dc67768a130d561c476a45ab5103fa855653d072fdab0910e21556c11319797f1b038afdda1a4912248797ea79c4de0bfb29924f2862bb439dc3d4e9d)
(br 154
(k 6 11 0x2d47f88851893215f653afce24951960842bf47f50aac544e20fe4f56a711e62248b5441e929ba9e95a362568953c48bdc2fc8984cce4a122c521629e8e99a2632f1)
(br 164
(k 6 10 0x17ec12864f0913a789aa1e2a0a761e8dc944d9e619cbf122d59dc541fcd21425aaacd513392bc492a74e20f387a4c43d364f50f38a1c7f3c8d516e62a752311)
(br 44
(k 6 9 0x2ac8ca746284e98b59928f72754d8ca448aa3292b044d89da46b217f3720cca0e28755cc45589b0f2876a8879e44d94ec94e814f4d8ca752311)
(k 7 12 0x9d49d3353c46ce337a28a11e67b1126616a999c67a20e562dc48b166f1529a9e9ef1911b38850954c346c621e4559c461a469e16c6a98a917bc94449278493d24e95a629ea0c98a9e223de323c432676c10fea1244648d521ef1a68a1ac864a74f1888c64b5d))))))
(br 100
(br 78
(k 6 9 0x53c3d21354539ec92a1a12287cac92a9cf73f2228c8a78694f90c1c8c8ed9085559490bb49da524592b045f890c3d367d8bf3792f1a74f216bf07548a6d4f15)
(k 7 11 0x25278b04892e41962a1d60e0b79f8f31510d3c4b6ca4be4443ac34f138c1d6a1d4ed0791d65276c1d729b03ea6d6a1635abc51210d3c4de43c31cfd6eb526e83a7e5a9e25c91527f07869d522a70ba4292548515115a48c192ca4ca4949ac1d724a4890c332c561aa1))
(br 106
(k 6 9 0xe29b20eb90b94d926ad0909c62a1db0f4860e9d0ad9f8bf292a79f6ad25e9fa9e9b8a85bab49b83a44489250df0f4e92520d4689)
(br 118
(k 6 10 0x136b508aa0eb74d85753a44306362be83c6c83ca586a12e408b2560a2a4ec9b5ba7424d72428909c450e1ec12fd3a4553518283a1542ab)
(k 7 11 0x5ca4cb71bc30526558b92254624c6badd3b3312626eb748972b520e182ad9bb0c30e8e4fcbf9a88793f9a90750e4241e1a915ba9c2466a628915a8245e255ad49da69353144d522b58389112b2bf3753d2655a844990ea7a762a28453942ab13a2b6628aa4cba14e9d2e48a8b99889b21aa75ba44eb11))))))))))
(br 134
(br 64
(br 131
(br 97
(k 7 9 0x2f906fd2dcd32129091b426ca2128d9c66a4d4b1ca5fa4bcab242f3243291114d68a90b3da6a124246e6a14684a433f5b88dcd5297e87725c1dd699ac543f66acf13f90ca5a695097b1a36286ada5c4bd8e5e34e9e22294c867e46c2b8ef875bd9e9b)
(br 132
(k 6 11 0x11b4bca1af72304e8e2a18794728546908f35b822d4b3d69c749196e5a6866984ab4e42d523634ca38a9e335)
(br 76
(k 7 10 0x25a90a2a94bcc1d48996a53232d2a2a5a13f3b8d8a2c45e21376b1374f90d0c486863c521087a6cea4acb64626c3c95e9579adc51a8a4a62a25620c9b91d15e258c5ccf52914694ad73f90c2c2431564a52fd)
(k 7 10 0x4d5153c428e2b29192949ab21094a553a26e5a13a8719e9b3185092afd2dc9b4fc8c6a8b712b0b35450cd62a1433578bcc4852a485aa4b4a13c66ad32167e8a2a76354cfb1c2d0626de63551d12f90a5b114a448542cf6987e8b6c84fd4dc8c50936f31363f49e2f8908cea167b4e9e8b))))
(br 121
(br 101
(k 6 7 0x991424f5324d9b48793d8fa164da5c5f896a1f419e82f985372310f485322764a1372f4849ec3e12a5)
(br 95
(k 6 8 0x9fa649fc949ec245090951925424ff3504c97ca5a49233dd1b0c233c5f64cfe4a48523212cf5ca6c8d93f3dd1b9b86d48490b3d722367bb3ca3c564b0b)
(br 77
(k 7 10 0x4a49fc852525a4967e84c8c4967e7b92596a421fd2184cbc48d25a0945495928ec3c5794a6781b55f6d12b358a867c94f124b158589ebc4a3947090cf4ac56464a494944949b44952a890994a89964c54a587d3c26b5b2f85f2244eb3e4a33d721c4a29e2a49325f22a3c51217cf14ec944cae59233c5312e7d145245ee8da2a90b0c16d3e3fa652b1f)
(k 6 9 0x9f9fc51887284a3318ff350c317d2ab704ab0cfe45b4c2b5aaa28cf454fa2946794b4f2e48aa8429942899292d2b4a150cb709733d1d4ab4d8677))))
(br 126
(br 148
(k 6 9 0x4acd3126b195e69a2458d0622c61b4d3665c8c58cd38f88fb4c272f7a1c2ca1947234d95358daecf2564d9ae6189292f2f92a9b35e9f15)
(br 100
(k 5 7 0x48cca494c32662aa11418d92e195251d6461d4b96792529e8fb0c90a662a9b)
(k 7 12 0x8b30e473d089456764961691994f124667a564acb38be4269f2323653e46cf4d92b2569733dae113250ee9b99633daf1b19e4249f22c8493f434d93d65c8d2b52d0430e568da164f64630e2a42ca54544dc8cea30c28dc495a3691d04f143884a8452a46f19d885a3669b5c95a3ea54555614f78c7c48d1ba08a7c8d1b12b1f78a6cb18a09e353212a38db5d9f35)))
(br 120
(br 133
(k 6 7 0x5fa944a84db3c26d2b4f9a9f433e3e9b91f53d365fa2c26c4fe82cb3a84dc8c89136cf4a890a8b1f26c41afd4a99)
(br 105
(k 5 7 0x19614a712559f231965044fcd4a50959ab3e56f70da44909528a5558a7a12a12559f1f)
(k 7 12 0x4a93b52c6c33eca0a3a0a652a5951f52c8c4c9256794a1dd2a658cb48c32d329dc7cfe22497044a54754ca7b230ee1553230deea50752562246d2364891a4b6552b3d374319687a3e2129fb5c2b428e82894cc7c459864ccf646b70a5136cf958b494ab1cae3e4949106326d9ea38d861cf4419ae8927a2949567a6e4735)))
(br 123
(br 105
(k 6 10 0x8a941959dc528a12968215acf2771f6190f84a0c1bc9f299114d48714b3b4a6862565f97887d0c14e832b67a6ca09294b86f10e9da2d4acb)
(br 133
(k 6 9 0x9f4fca2b3ca09155793f5a5fe26b255059e19f25504679c66e8319e5ba9e4ad2906d5159f25a1a6c928c649852d04a1c9506bf09952836a667ecb)
(k 7 10 0xcf95d050914195884a959625484a84c75313b8f936c319619f2b32d260aa5664b2b22a529231b4181de371f26d872723e2a6a5658af49c93141418a565d4e56b713226596226b6445299f8834245a6b288895da68299136c3528325424e98c959c44c889185292764a4963661a6d9f43)))
(k 7 10 0x4263e1322664284c8dae12a4e933231099ea9596b72468f89a8e25a4aa26b3d5ba0e565f89d946a52132365c9c4ca4a8f8b4a66565f89fa659635c58c8b41a946597ea786b97e9da0c8cb589965cfe430b))))))
(br 79
(br 76
(br 145
(br 77
(k 7 11 0x7f1114a9aa255e2791228892d789d4928852f8614a9cc6a919398fd2a25abc64a1b4289f54e114510a2145e32d4a82d9223f974950ce6d1d5726b12d232a1c868283892972677e8b750c612852184d1c5157e185514f6ce3d686222f53c6b62d49533cb94f60f1b)
(k 7 10 0x1091ff512dc4ac64a8bf42f8e628afd5c887a134746c8d96b2de5a849ad2b0705c92531d1616284911d4a0d15fa0ea3b0851d5fb378cafc2dd07096bc56f5b1097ed0e8e3f473286ad98e36213071eab713d8da12fd1fa90a12ab8489d67e8dc64d6a72a2938f1858424faf55b890bfcf112a3ac2632cb))
(br 121
(k 6 10 0x9588c1c8fb2c486224747ba2a8dd64909ee9fa37115f91565c2c67a0e47cd608933e831f8d867c7c90a5b0727f1b88a6c83887c1d3645596b7)
(k 7 11 0x17c1f616b91fa14e169514783a36a722a2541733d90d1e0e9593b2e53d33d158da6c5b91b454cf4d88da6cbf32cada2497252326171531d4c284cb4b90b2427bc467e2fc368fe1e4e69b6792914e5ca444263a94a8412b0b8ea532112a5ae171183d0c2560e127889130b5f89745596a3)))
(br 100
(br 83
(k 6 10 0x20f1b0a6232ad98e37531ee46e0f430da3c87f20e5b9cc838913c56e631ee8e3d42549196c1cfd3c4d63f49b20e638dc8c91a3e50d1f27f0bae93b21e36d3)
(k 7 10 0x1e2cf4945cad43f6365192933d3ba18fd3c6462d45aae458d9f0b0f14ab4cef1f12a2e490a5a9591814e52910b742e52955ac1c4d4f53546aae4fa26f0b142fd458458cf8dbf64abf2824556a15f25123492e5fa294458fa5ac8c4ab3de2129a192991ad60e9b))
(br 106
(k 7 10 0x20f29888cb33c48e130730a5420f114dad4838538c295a0a244d87f3e92b32d071fc9b4aae48f92a6591f41ccb1078da9e6a12d83a9c79b2cfe29ccb5b91b48c45636f71234d6370720e919358dbcd36236a711b4d887c9596f33dda691)
(br 82
(k 7 12 0x9b5aa4e1a629cb54968679a6def111365f92334d4ef123a29d41908505354aa6f0922c4d97f2529de28907ec957e1e725658839ef430fd35a3723236d353a4446d098387f26c53c2ce63c4fd49c838a77ecf64632ca769883a2c69c259e2130707f16b1bb191190a6c56cbe9290965b4c9b91b5a91592c2de6a1)
(k 7 12 0xa70f15f9294d90753a443c4a7488f11e3253eae491a0e495e64959e24acf3cc83aad0a2ac90ca4a77aa841ee87a0e615396a4494116b212a253ca72d64323243075c8bf26d0724683a9c48e922e60eb5488951357894e8928685a8278ae446d4334d2353a463a20ea72469514e4dad45f9365a9071e32353a4419e85bc5073e90748d4e42cf348d075aae62275)))))
(br 69
(br 100
(br 95
(k 5 8 0x8c9331b42c08753c6d2250c5424d42cf0ea4e836a654323)
(br 83
(k 6 8 0x43d4c7ac64fd075a9c2c53e16276b78fb4c5b91546dea16e2ea44a51d5fa136871eaada3ea79d5e323)
(k 7 12 0x9916e27e67bdcef2b1e221c995a879c84574758585369bc54a484914ec7c46cde4d4679de5620cc32952924ecf216699153fbcc90a4e7ea663ea10adbf65e57897bc59e33c2f99efd1257ec2c48de28abce9e2369914a6784cc84a11dbf45164a48532121528ee92f306f25c4ca96a66986712ab79185a8fe968b5a2c8c5aa5ca4a4a4aa95e6484fd67bc63e9b)))
(br 76
(br 145
(k 7 14 0x22a424cf1912ab73f442cfd2f8b5121516327e96e5a9ad2a17d430710b5452f789fe7e8fd2b4cf1aa7f2de6e1fcfd8f87f2dc5bb0ca8c260e831e29792f8385a97c929e67e9be9e424fd2127e8ec8e8b5a08671fcb1d153f88bc63e1426d20e7f3f59e9b24e3fd6e3fc7f24e7faddea3c490d043fc26320fe2fcfd2f47d36cb1093f8f55089b1fd6a12fb1a36abd05fa28b0b24248c653a2a291485aabf)
(br 121
(k 5 8 0x53858955bc1c5bb2c4a52522b2fa79294ed2f838a513f32cde679cc1fe7e8d8ee3e9b)
(k 7 11 0x6d454a523e2de0ec3222839ee30dfe1fe83c8441aa2f75b8f13fc516a6f78c91d444296a614a8361bfe4e3fc9317e2fe967bd05fb2b14a8a99e88941446a247511938f1244d550419e8fd14da48c463209b5797e2fd9f417ec6c6b9363fd114a8bf2822f92a92a6ea63f4bf49852a0f1f13b83afc7eb3c8887f529213f5fea0d8c9092214acf7ed4d070b)))
(br 82
(br 80
(k 7 9 0x670cf211377b8771fe0e27a6f6595348dfe51122908fe7e895c1da629e770ff29a9c69c1e16ab2360ced38f9ee0cef18590b48cc321690b4e0ecf242698fe0be90a6ed342e0e0fe90d243fa43254d996f3)
(k 7 11 0x4abdc26e3634cf32d5ef11216446a22559e48cd33cc933fbc419e837ea1614f0b0ea276ff2899f419087ecdd2142c5a83fcdd2128cecf31366990b3f9417eb3de2890656a9510a7859a71d19654c78c8cd3538358ee951a6a7a7cd4a21fcd311b539d44194eab3ce221ee22b19839e26594432e3248dfa3f9a6870f63f8caab20e65bceb291))
(br 106
(k 7 10 0x46c7f99e16e71a0a22f720e93923849fc3fd07a890785c8446cf7888fe10991a3679d0512ad09b889120d383a9c5ba6ce2b51074553b0b783ca4873cd5a34d23236859a6875385f9e7152367985395b2d69c1d5691)
(k 7 13 0x15667a7479986237451eb216792155a8441d5691033de27f4a8ab029e169741e4267a74e2254a748512145222d429e428912a6594e61a46521073fab453936b515609b90a5d0733d3a2ad6a7116e55a462275)))))
(br 59
(br 82
(br 121
(k 6 7 0xcb1424ea6c87a361427f4467e530897887f50887d0ccb2430738c24254a2649422de0e2848f8f19f9ee8d9c536c3)
(br 97
(k 6 8 0x32450c9b9792f50e3ef723e679153c67f0719226cfd1373f83cac26cab50922032957598fc1ce21c48c937213f59f1b)
(k 7 10 0x1222132f49ce21c441a4676f702b956439cc32dee935acac29c78943098c8a743cb519ea14d8f128c78c94a9a86a70d72ade24d60eb5055d0d6a54c3ad0e1e41d47093889da440e6915a8ab5092578cd467d05fb1b1ee28e7e6786ba1cab2367bb3e4a0e61c48951cec488e26ba1cab5a91b4fc1e3631571b8f93b0f1a1aae7e732768f8ab21d3b9fa0d4f0b)))
(br 100
(k 7 11 0x47c4dd1f50c548f8a13c67f07143878b74ec50b3e3e43c7533c25587290eb4b83b4c33d074a972928a16187507583a6d6b2b12149475a789b1367d252909e2a72523aad67e29ea78a84ac848f8909d67ea70d33aad60e06f7b9e290a743dcdea167c2c4a8a292a7d4953a29e6f494c35090f0de61c7c61c543eb3c61c1d36f3)
(br 106
(k 7 10 0x87aaca0ab449ad41079094187aac34e7e34e0ea74a9c4518715054e14334d4f075aa2479837a6c7b25e7e24cab26d9e4243ccd355a5c5aa6e0eb910f46d4e1d4568ad3dcfc37927157b92579843da6a714e69ade0e91)
(k 7 11 0x2acf2ad0a75599e9d107558909ee8db0d9ea119e33e825385bcfd0733d2a41c4e93684b3d72186a7448c348851b0cb50d390a9cb909d2d4a75b841d6e951ee2de0ea761a46520b555cfc34d4e5ac1c2747d5cb3e2275))))
(br 76
(br 149
(k 7 11 0x456b2454fd94a84a19fe8d89f9845bda44db3dee2bcf7185fb4114a67a37110b72bccf7b9417e8f7126fd7fd441ccc34388717d365b9473fc88a8f079690733e3624d232dcfd41c839619fbfcce10b398c661c1d5f212367b8871fe3e19e9fc75118c9fa47c7f2bc3268acf2b33f85833d264fd1f33e474109ba7c46a2f1)
(br 159
(br 77
(k 6 11 0x1aa3de53510b543ea65199e33c96c8cc23cc8791f84c8ca3410c25056a0fe33d951d05f19e8ed52887f19d932115d93a427ba0e50de7112ca5964648d1d0fec9449211b4859e6919fceaf1)
(k 7 13 0x2dca31e284a167f0b7518b5438a18ad4648978c8cf33f8a32468893b789fd071f035c8d6e11f3198651c6c28c51d3c51c7cd7238c87314c7f4847fa8e1612185a46f1a1a9c0fead24ef591b5c5b8ff1fe39a9cb724652a1e3248c93c4487216a72ddeacb11d8d9290feb7798f14861707))
(br 169
(k 7 12 0x16e4dbcc4b6831b11f7991f2be16113251fe85c8465c9c24c87368e633c7eee47c79906f743d2724f1bada9450a431510f4391f10f8fadd066588da430b07949906b76b8424ab190e70b0f2b721e78a363ca12635392f1fa4b5e31f0fd42682909e30f4dc8c7e8a321c3c5fa838f8fd42dae12387a37411e68d95f2111b48e8264bc536cf)
(br 49
(k 6 9 0x8dd04f1193151061fef5658ad127a7a82f56b888889789547a9e450e3a6ac254e1e52f2127e86778c7c14461a0a4278c3d37231098e9213c491b565a3565e21ea10afa1c865248479cb62307)
(k 7 11 0x13b0cb41e764566e3f5218fc2c4b529a1996f30a3538879e5511513f96f2d8390f6b896bc4fd8f8f11aa6128e1323087a3e2be5e9b2dde68591d4be360da38a1c4992d25b1f4bd0f4d97c96b3c3c4f2545213c65a1c4f115a610e278a8275849fe4620ec346c839078f9371933b67c2c28d4a6791d4a60f432165bbcc3c91d3554184a5a24c833088aa5a849fd461fa83216d767c8c9f67)))))
(br 82
(br 97
(k 5 9 0x1211440fe5190a242254e4fccf1fd369592119e88d460e710f6a10835b8fe46c3fcfd4e91)
(k 7 11 0x4ac5451595aaccf1964dbcc7894107f299449a89b0fe43c7e82f14491d25ea7a3e3ce7e9b10f47d36cb09e9f84f4fd47073887f50c2426e364646ac2c9ba98ab27e7527f0b20e3a90e27f1941d5673a183ac25534fc3a9ce4648c22497434ec26a97a46f13a88943d9c2ade28390b3ded33f23223697a3e751368778d4da6a7))
(br 106
(k 7 10 0x2444dbdd0f484798af34e1e8d867a6def410cf8f996a791233cab9584990e67bdd37250a327e83aaca22acc248caf20eab38c242a61928931c6eb606d31d4c3aa8d439f91b0e631d0e0e2243a90e1d4ab21def3f071244c93a93f4392f4d4c7076987b1079690769a36849d646a7)
(br 100
(k 7 10 0x1e697454cf0a133d0625c878390733d367d10e21e0e3c49311538a1d36b50a38f91f2368abcd361231546c4d96e4fda72183b0c9d8f13fe46216486872923621f5b9193f43e86633d8532248cbfc919a652636f51228889d46cd39093b9fc1c6996326d4f91bc4ea186a99078cc6c46cf19a937230897ba0f4334d0ea7)
(k 7 11 0x975ba44f110725d6e41d561e2b91e59f110d726e4655832c9b4b9c4895b88335c9b2e59f4127e498a09c56f0928651879444a39186b6995306383d0c2466ad355a9c9089b27ea7388b73fd2225a69c845389b5b8a77fa4652c3)))))))))
(br 79
(br 149
(br 105
(k 7 11 0x7a9fac9444b523643e92ed2163c6223f5922ac7ec6ddb25236204c1a4911182ed92b14768c93d4ed878810818aa62ed7e8811e2c92628abb616950ed46c28499788ed6ac45ea3b4814a5157b840c54a51021e3234ca542862a52c95fa9b0990fa9d2366ac3dea0fa9903ec853a4453148502ed0f525532f1858489431d2948110226c878dbb5facb)
(br 145
(br 77
(k 7 13 0x43c4c9db07132950fd648fd43d332516a41d9243c7ec1dda41c64887942f73f5332513283a54e72921e8391542c4a64ab77b892bddfa811ee83b54264f73b61e3de160ff2d2d4ed8382e8ceed0ce997eae48399625485a22cb3e82ec3e4a232a0bd4d52328e9fa96a5487c95321292a29998c1d6af1)
(k 7 11 0x339fa5b88cbc4ff3f5323c56a951fab91218596e629517e8b92dc7e92a629ad6a0675cbf5db0720e315fe1fec542dee504b5142ed264949ff250fa2d532b97eafc9084ec545c9ab0f7a90f07518e9e3d5330b788994850f099484949330f85a05fe252811f4789028b1025c8817fbb5facb))
(br 73
(k 7 11 0x43cfd10f7a90b7b9fb4112e8a9823dca7c3e5267c947a9ee3dcf12e616325297ead47b8afa531b7e92785bb418b1b7f8f71727b8585abdd313043aa531b7eafc1452a444a52526a94925637155a915064c6c818aca47bb3e4a46c48c445cc2c8d9031529443deecf76a6c3544893a5cc45ea144a54743a8c140ca5fa0fd8da24a11f46088930653257f8608ea2855f94bf43f5153ac2c236a160bfddacb)
(br 161
(br 131
(k 7 10 0x1aa9b08ea5281444a61851139a542424751196dad363192923a94a04c9444a6b91114a53644488992734a8fd484d54a5350fe42d2929b243d6423149b96c4572b50911228726c8d91b4d94c4896a46dfa879cd2a09b369354898d0f07b2acaf94c638d86560bf572ed)
(k 7 11 0x173271211b5da31498a6d6b1b0d52e5924f45cc7e22534cf3049b76c3c9d936f71829f9313245cc449f936ed879194a4b925229494a068b257bc2c8e8b94c91b9a8b9648b9173310cb2e522c17691f2849b14a42d294087ba3731295da9514a2ad83251354a50264931305dab92984c88cbdd1b76cc492a9476b04e6fd))
(br 169
(k 7 12 0x12b1517252c2c3b4a53b97ec52dc7ea163f54a14248902fd0814c90f76a541fa5d4890f4c8fd40c962a9b1fa22ab59a96e42c32e167e974b729aff4c88cbfdaa0ff4aadc7f8fd4dc6d9246c3ba5c4e9425aa4b15888f743c988398ee46cfaa18a982fd1824a972305970b0bf60bfdda63)
(k 7 11 0x11d4a5fb07236c520e8d90762afc1ddfa628c514248bf57e4448dbf4544fd4c9115a9db074dd248596b535297e98a444c95a833bf5da324b53b91142c6d1db152948896a445db074da542d4ed16a76b160e193294d51d236ed7e898a6c3f662b51faed0ed839f616b9))))))
(br 144
(br 131
(br 121
(k 6 8 0x8593612b43888955b885c74254fe3c4b94dc46d6991723f96e12b293c4d52e536b505ccd67a4dcb9356a309)
(br 145
(k 7 10 0x1314d4d5abd443fcf446e7a3fcd5a8ad4858d5a8a7a1726ad453d4da644a9512757208b264bec513a4c96a9535863216629514a4c75712962c3d4e2526aa2c5c8994acb4b683eb24994a972674dd3c14eb7464fd26e8e4d6a309)
(k 7 10 0x1fb1d3247ea529b14e848a794839ad49ec266b431295a93584a8c265362d52a2d57232427eff8ea9a5153840cf52914e50a64c93e89fd3c5aae546192990ab2056b4c96a950c94c93f46d6ab91828d91b192c11929d318559929d26a64a52c114b1b39a9e870b)))
(br 101
(br 121
(k 6 8 0x9b5053747c949723d53b27276264d33064e4b4d34dc3c34982305024fd31455321329d92c2c5c9aa26a812945cc3e7a4d49ea7440ae61709)
(br 127
(k 7 11 0x3548930424b47a6a4c4892a76932095a6a6512112fd5284a8ca81294ed60a8c8e9aa14a6aa526b2069e08b2890ea50c59ea06828482e7196ad45291ea10a3fc65aa1447d62cf5320912058a87142631ea6293d8ca65db23)
(k 7 10 0x48c53ced2e434de29991878c8c48d1b4cc4448d32d587bd42047a84d1f5aa9910e4cc6ddb09109102ed918849374f4c1a0a045050e2846550676a52521950eed8dbf45c8875291d247294089ec448f8d3a7a0499788a1304990c132a1c4ca04328bf1964a8ca75db0b)))
(br 95
(k 7 10 0x424ff192529413a9094759e47662fd136629190d63da36c57f87f9aaa198c9b8491b1fe26636a723a3b5296293337132b97ec8c0a58fc6c8dc2536f327e48e9e3b462aac76a751b4fe8614d4e1f4811026524627f417993f788a7609d43a932b55c8a888160a364dd4d731568d8c176d0c8dbce4b0b)
(br 83
(k 7 11 0x51988998f8fa73172529296083d829a1582ab08231a75db431353266218c264a2c52624c94a9b39931294c11830909522476a458252bf6871b1fa356128785b91f29bc47d858f519276cc48e992245dac111243a9636d316e1f5fa0d6b77fa123c42e5fb572167e98a1849d359ec28a7d4c93a12a4c9adfe5bc459a6514b5e2245aab7a789d133091722249b8dbf68723)
(br 77
(br 143
(k 6 8 0x952e44fc67b1bc47aa121fb359894a67c6ca18f53f5098db4c4d50227f414c94a282992961e28a5f1e240c942067e4fe36952e622f3)
(k 7 12 0x7e8d52e613231da788533b5020cef14a9539292314d730b09f97c953541756ab9919291025cc8de624624a99679255284ac8ca50654aa4acf76c6dfa46c264894a972a89db238484c99e5cc445150292972f30cf8dbb61e51440bb426652264ed8d91b2bced11d4d4a232c25029515e33d09408cf8dc9427e6794d022549899ef34cae61743))
(k 6 9 0xf54249494afd1ea24ac97ea12d325252992282c5294a096a952e5e30b12a878b925622142a517250c464af31fe319293244aa95fa2dc284b993c45e66b))))))
(br 131
(br 121
(k 6 9 0x25a812848892d12a509233f94bc426d225083697d3778a2c0fb4f4ee3e12b3f28652244a13562ab51372e63a91a2b09)
(k 7 12 0x5c94c5ca122e5db1b15e2aea760839d5c509826d0e60e651628c931a44fd1fb09102608c90c64d9e52217caf26c559cc4890a4a98d42ed1fa4ed423b4c998ad6374316a7684abb4a72e6a214273205161292e6aea760896a967d0c1aba9c28652b57884d8697ead45a97258531263514a94e33d42244a14dbb6360ea40d6c2550260942ed16a448d54a9425cd461323))
(br 133
(br 101
(k 7 10 0x7529460942ed2223f491c6d2246d42254891db274241e64a8cc6d82ff0fa928609d6120daa176ae43e9da8d8531db1b0753e9dad3112c17e8bf26291d3c3fe9e284899bc76128103aa234f3e8750eb2314f3ab4d4e2543f94f519d612f1)
(br 95
(k 6 9 0x14d237230768d8a651b0414f1d48aac18af39b94ef128628c79b166e28cc592a04489022445328cfa244758e8911f48ea3675788939e53f1e65188129c6c40b04dab9)
(br 83
(k 7 11 0xc11153c522252f145448cc4a68d8789fb311e2306371fb19cc2aef146ee63c51b4dc8c4dd29299562ad3b21c296771f8d8952241d5224a9291d512b72528f875a794de2d313f3063646c254a644b05fa3045323694898c65299f9cdef43)
(k 7 10 0xb91469296b1b16a5c8a550bf49f9462568225ca55abc428491398ed408a578848c6c62a463cd4a0a6a167a064a222308b53b5228fc6c425e6426868f8a6810f398a468fbc52a244811fced081a794d729b))))
(br 127
(k 6 9 0x147090635386294a4a582930c6a365862b057f1b1ee0d6b70c71b5387e922519ac810da7e98b1b5f81d63a849ac3b4c58c8ed7ac6c474fda0a4a2fdda84a059723)
(br 132
(k 6 9 0x1729b88ab5596f309b2fd022fc9b2243cccf4da05aa0ea40a6d7232de32317e4f49b2fd6a32cbf27a5fcddfb1b)
(br 126
(k 6 11 0x11f26e40c8c284c9928a55a9230ea30556438c98fb4c44a621254a2443aa548960d0d4e1db23092a533c4099278c7d361da8108960d045114a4a5da40a84408eaf16585a9d4a507d6786d60b257f1b)
(k 7 13 0x4d97eb508f98e36a709b29dee2549bac6a1a9cbf16ac5079284a5244b5a1a6c2b66334d4ef58d8cb05aa6d7f1b1366292a509722fca2a6dee2062a147418d94f58c971724ab3ca5788bf15b25636789729b5ac7de711))))))))
(br 144
(br 74
(br 131
(br 106
(br 153
(k 6 9 0x33e46d32868c92f4a44b94f23698ff2ad295bcb4528a5544fe4fcaf3fe1612ca548da60e3691856e2c6a7b4d934d0cf559fe5561217131c469f35)
(k 7 10 0xea559cc22ceb232461de8e85b4c8da8650c838590b798979ff5133e4613ca89fca8abc2988e27b3da6990b795851ce76385a8619e33e5685a2da60c3654a48b79d7413a579cc63a184e98c9493267a2e465451f0ee8faa294d0c538cf45c8c1d4764fca70b69d3c9a93547c12c7b46c9e2acef476983ad344da644cd46462bcd31fc9fa6de709))
(br 100
(k 7 12 0x18e474f30ca6ccc919a626c91b4e9e2dc9b61867b4c35ade67652560c63a929b6a6c7fa52b7918ff464619feb79995c5a85bca586f313394c545ba166990b34d4e42df62dcd361c748d8875a9864fd1b7d8fb30ccf8e84d8c699cb48598631b04999f661cfc14ef13b99e5cb4e9f35)
(br 82
(k 7 11 0x132a1266698af859e6ab256519f6ff2168a88b78c4433d32424fb408c542ca242485becca0cf1550c74699e61431b14323a891b3fe661cc7f9e21cd573348c9fb4d4e266af0ef1b06728d5679cfdf60732ae8719285862843b0d33499c1f7237f833a25e2559451735)
(br 76
(br 136
(k 7 10 0x2dc7f16f0919c40909399c4a4a8e15f29a1bcc4bec684899d3ca8a5343968a1bcd5e632c633c58ea2ff968a89ccc357cac3f95e54461b15f616e62cb6665151d859154b51d515e73f21679a462de6628b0b3993342dfe42de230d568b)
(k 7 11 0x573ccae92d9990ba7a046784dcb4d322e9f23079abd4324699cb4c209e3fcb546b70c58d94f91a163d55516f2d99bfc95929999292acb969933116ab5b89b3146734c8b1161174f33caf2916a50ae6462d76315ec325658cc38fbec9fc2c1acc33ed1684a5b23051adcc596ccdff4d21628c738d9a628cf3136834094f33d0b918c52569fc2dfe06e4d8be3d15694cb56f1d))
(br 64
(k 7 12 0x4a5350b7968629630d629d3cb6ac3655bcb6222c2aabfc5c4619f9826995f4f9accc1a6ab8e8d33cc2ab4f55cce6b0926e859150b7b299f2d88899a128d95e2bc971e65f9faac8d95ecf9abec288ea558f38a8c5888cf1465599e3d10e7999e1c4c555cb48aa866a3f4d326cb716e4d95c2bda65bbce52c3)
(k 7 11 0x30c22caf5593a286aba89c42bca7c5479a874555c2c4a49d969e25aadc7d8fd50d0b3ccd35587d99494cb56f1d0cf918ab53a122deb733df629d1b2accf3fd8616f0b48c7f896aab6353c51bfd6f330a360a6a9196e29c99addfec39484b546ff1f699a9e96a744b48ba7bc4cf13fa7867a2c0e25f7fcb6661452d7d87184aae2275))))))
(br 125
(br 103
(k 7 11 0x23e9b1361dc9b9ac543188dd0e561fca189d4fe9e713b8559c47f7a93f274b946d37111415289d6494f2369b768ab46e6b19132608ce5785326cc119caf15f4540840abd722053a29e532564d553a799c14e9e39d0d570b)
(br 127
(k 7 11 0x16e6515e33a248b15e314cf2b0ca47e322bc67959190a5299872b1461d4c661d3d2e2570b1331f07e298635182fd5449cad4f5bccd134d1115353264899112a7cd4448a6c5998a890a9ac65da112811569785cfc29e95adc95c2cea47d1d1d4628eb4d5283f9d485a666364b04648a314a64a9c64a6a1963ab73a8c912633a950e1095ba16a7a252b13576c669a42c76c6410355536165465a893d53323)
(br 87
(k 6 10 0x4fc89256256ab8ec54b294f4b9820ab95c75358a8c33cc8daa6619e73544a044766221681448ab8aa649591b448ca8c94f0cb4523208e7395aae1613f33aae2aa51564088146c8caad32ed)
(br 63
(k 5 7 0xf3648f352b0442d828109ac250295888a46997acdc137234c992b9)
(br 47
(k 7 12 0x119444c94cc8dbb4888674dc9d7689a94b0914a4bc449bade6630448c935ba749199e2a19c45983451265ba74b9266ab85d3c4c8c14244654db199d1b528b199c58ccea51e62576353d5697888812e479a751b64c7c40862c6dda4650b26d9218b3710b6084da331542cc533d148c93662c6d4a2e4a74c814e6a2865c66a538889ad0e174f0ed85cac19d4a29f3576c65573f)
(k 7 10 0x46c53d4aab09788993511318dbb4224979a8ab50458cce8dcd54a0a22accf1516e19d8a4da945c9021dd5697888438cf1b64c7c25cee4484baae2209ad3d2eab769113b4a74c89ac650b6488cbb425cee44a33353cc2dd122dd2ea8c265e14f4b9133515636862aad2f1123285b263e4f))))))
(br 127
(br 149
(k 7 12 0xb74ccc318a19c7b2165b98b6515e339cc30c93a2d4a2dd3289a688924e4714a7f112c5061b2912b79f94116ec313a33bb6468313f46c919fd322653f48d6e2369924eed116b752b2c32ca6a2267858937e8459826324660a4d6ed7)
(k 7 11 0x44adc5bcfc28cfe4256f231113d6664fe161ab3f5bcf591899b045bcfd239ba9c45a16226362c654d2709745d8d070b0ca44cce9a30c812668c8a6a514661b25831f1fa5b9258592329b1f449237ab5c4c88b5288947d19858b71ea28e323d94d1448344a642dd0651a967e10ea5608893d4629aa0a76ad453276c6646cb))
(br 133
(br 149
(k 6 9 0x9b1fd1f132af0cf4fc8b0ee67b4cafa28459dccb0999fa6e3af110f0c9b097d3a17d0f35c879619f9dd5634c3b8699dcbf3f13a69c3daaed)
(br 143
(k 6 11 0xcf2833f16e8b196d32824fcce0e6a52d5418d84baaca76983b912418a64dd4d4f45cd44488b1a68dc94ee29445a8af106722e8a994dbcc4c8ab116f12066a33e52fd)
(br 161
(k 7 10 0x609fc989830f13276982af33c27536354c13f8ed274c14261e67d9c53c529328957857a6d9e35c76a6e1f531338486ac24fe1db098799e771362d4948529cd56a79a89b8e88914a770d58496a9b7989ac644e9565a8e67716e4c94a2d4a543b2ddb3f)
(k 7 10 0x76f11928c9f43b6320e64c4bf3f29b5454c3396f23212932f8146a6992dc146a6935785328d9e9b0813ba9e3563209998bce1e1e2993b44d8eed51ab25464fecb102529321dcaf53dda3b453dda7726e4ad7))))
(br 126
(k 6 9 0x42478a529b03a93337849fc21c999b8f1539093c4b94dcbc2648b4db3c558d34254a4ce6a94c7c3ba566b8609cc5054a89578112f152cd63e18c7726b1f0ee4d8994489b76b5d9f1b)
(br 132
(k 6 9 0x48c8d92e91c443d92e59646d5132529236a8a192e3bcbc7f65bcc135a1a333f25f318d87f11b232d54ca9c4665e3fb2c6a896a65ead702fd0c4bd3d021aa514ca6e46ed)
(br 135
(k 7 10 0x9d2bc50e3b1b19e51e460a73aa74af46e22099659a7471a6cf2cb236a92d19e9d09b4ec8c559aad346ddaf51724e8971dc969a64eadd963049b3d46489d6a94b2509b64ad43f92d449112ddea141b6a873f4da663ef3)
(k 6 10 0x55c5461956972866189d99b3c9a9371b1432de7e3b48b3f8d72869b67c8c9184c9fd9622c22c50992c3b18b92764e771458a92e2759ef516a3c5160fa974ea36504f1132c9132b51e2519fa6e3ef3))))))))
(br 131
(br 106
(k 6 9 0x26666831234c826647194eafc859a67993d918d33cc4093323a492b46d2341a6c69a46534ab99869a66ab4e91b0d39fc2c8593153cff5b94f9accc5b8ea94c8d22a7)
(br 82
(k 7 10 0xa114d2ae6691a9c4cd6e4d8a2c2d422ac91d3632832663c4814d94e62848d6ea70cf919e69b316de3b1361fc7717e6e3fc471fcd30ab9aa9ad721695a4678a369b4190b2165342caad6f330b77fc8c78b4d4e510f348d121e255b4cfd26e92264ab3cc61b166e236c32569fc2c424fe67c8d0667)
(br 76
(k 7 9 0x2469b17e34d43371e6999337f89b316465f2463f47f7f96e8317e4d883428812de2a2fd8b1d083858629c4835b899986b57f83fce22529b2fad4c591d3442c20d3733b4d421334fd070b5f9230ea8121653e47290eaf14d84e9572d156514ab38ad58b11)
(k 7 11 0x13720c99896ccd6ea714e448a74889116e714e853a4429d6e9d0ff4d556a134c744d92e618a75587a98a4baad3a4b4b524648ceaf105b9d5e29b17e5ba7405fa5b4c5a9eb335397eab4883cc9bb4cd2c329e175ea42d0aab50c442fcc5559362fd1114f4dca455b153a0bf8aaac42e2b110be41ca479891a66cf418ab3cccf9bcd54281))))
(br 127
(br 101
(k 6 10 0x9905bd4d333f142c10652253d20c4f5075324dfa54c3b53da993f959199da0d6ea50a1408a1769aa4640d74d8cbb4105fa5bcf54a1aa294d59e86ad353d76c64106144d6a59eadd3323)
(br 83
(k 6 9 0x11f3ec3ed831b029c2d92528b7a953f5bd4c3ed821fa75112b56487b6a93d42cfd52824ac9a7b04a7a7aa52256f332325a9aa2361ecff3d1f69ec654a1ad6f23)
(k 7 11 0x52ccd2314a4bcac294999998625c4bc5319d633fa95071f0a220446cbeed3186364820cfe515284b913251daa6ad485a94f54c956fb15642cb74e85aa6449a951254c224974c8512ad4b3312b4ba4d422ac44a648d8fd0819eade66a541b5ca98991ee6620418d92a123664a743ee66ab608206aa9b89ea663220e169d1924ca8646bf)))
(br 125
(br 85
(k 6 9 0x1ea911dac10738ca94408994b94a294ed60b1429ca2579022168dbb582444ed0f52ecd59e15efd1fd4aa10ed23a88a6a812662a24476a849967982bf)
(br 78
(k 6 9 0x2dc8596ec91da6490e284a5325e612f4bb15325f1e61ea8ca658a14b233cd366f22a204756087518d9211b9197c91a2532bf1923b4e22fe162a72f3cc928bf38c6d36cf)
(br 64
(k 7 11 0xc523e97915a2a6c6288ad4cf32fd32af145494c93b5359f9454d64618ca285f3f49ba9a64f38a92508348e8b0b137b1a9e2e8bf42cd59ea11fa05317d32fd1e67f50854d6e4c8b7d4d9e834d8439958aa5)
(k 7 11 0xcb7e96e62a94888a131891a22990a24c942a54d899628a54d433d4a4cc8e3215e67d5cf385867bf4c59b9cc5789198d42678a713f33cc6a10759191267a6d92284c519e91a6c26cc59f8a9a6d5e679cd320a797a3e5799efd1da3ce3e67a6c3a9194cb154b1b))))
(br 133
(k 7 13 0x19f2524a5290a2bd8a831921e725528a5628a511b52a85071f1da1fcaf33d069286a9c525a784c94b631024c9c5251923c5455b94a2dca5a98b7296c68314a204993894592bce3e9b24a9a94a33d1f558839491f8d86ad7c4c942af76b5cb38f12069e222f13b4919277f388409929d10248aac19d1b4ea65061aa5593aed92afc3557e0f6294a65bbc69e294c916e6485352bc63ea7)
(br 126
(k 6 12 0x12b4cc33cec5aa2a62a6478b2440957354a49b9364a4f153881102a5658a11957f230294ef2b1da9b29cd79789b4dc20d4ad757829d833b4a42ad4a60cd63e11d64b0429d924cc8d7e26d9f1b)
(k 7 11 0x3c49d22a4ba6499a2aab1a6cf13662c6c49d9626ccf9589d17e992866e32ca7132c52de9f2307f0be2d4e22049d92d153657d2724652cdc5093a2649d2867a52881295371f65bcc8886aafc22276bd53a6ab2c29c4cb2cbf76cde462ac3055667a84b5196630a735c3553252b2ddb191320af17d333133dda9b8d89e93a27444a645ba966e6ab2de709)))))))
(br 126
(br 118
(k 6 8 0x103150a1409730b1726596a7f1518a9515045acc6372f23669c3c4b91952a4646ca5a931d4a60eff)
(br 82
(k 6 9 0x50c547f9323fd862adf71918650c60a4c7fb0e4e05149a2c8db0cee26c55c7df71d055d454222de3350ab23687944ee2bd1b7d887aacf146e8741)
(br 76
(k 7 11 0xf12e415687a377d98850e3e7fd46468398443c42d1b43d36759890b3fc4d9a70f91d0430850c8c50a4ce60a3315c89896f1f55847ea3197fd34288ab0c2b99894f2bcffa08850ff1f5088947c8fa4cff48de31d)
(k 7 10 0xafa094278a4c788ff1e245ca5824a4ff6196e23e7fc7535559d45589b2acc2236579829323eab7d838d1d3315f151831f61923304559d42dcc2237417da24a78b495eab7d8a161c566a3044d96e41d566113610739aade22bd427d1828aa0e9192343b0e5281))))
(br 135
(br 118
(k 7 10 0x314d30ee4da9a2b242e86910ee42a86bb19143488ff508a50c2cfa088dbd4ffc0c94b096121467a6e832d07726ea694885a0485a46c3150ab26c62504f2077ae9ec974553a4b60e1266a9567922a9d46deb11)
(br 76
(k 6 10 0x28469cc42e65b1125226d4fa09298a84c652931ccab8cbdc94942216821e4618c8a54fd2d88bfc46cab0c2d598828da4559aa7f99e791727f9aa61a08ff11557aad1b88bd425319a291926e4af1)
(k 7 12 0x19e41e5b1125a8ca524b622d51564a50233caf2adaa2dccf2ac3fc305270b94a04c9354a529c945b8b722b0b408932dc25e9aab25a8113a969d6220ee83a749b648b70b7a0c45291fe78a9b1922249cb7a09e3256a9f4315562acff5b82894c7898c8aa0e78a6d92b5)))
(br 127
(br 147
(k 5 8 0x4cc4756ec323a2dca53052623e7f61bec5292515176a45ee4cc52a4512830a5418a530526cb)
(k 7 11 0x106c5106b72a224b4541c2c309514b52226464933530ea4c9868b191259192626a8b27f254894b3f891c64c512655883c2d326123353a29254d5115a90b0a63dc449a855cd6230799bc4438b52950755815eab21e6661c1cc1318cb4fcc109fa0c6343a463230483ccc6d2445594a970875291d44488a9666af20e4bad58b1b))
(br 131
(k 7 11 0x48c5ad32245871d08726276aacaf9a9353244d59eed948c33b47d93561abc324ed318528eb3526d8630da6cf8ec6c969339a84d59f33949352672d88bc48896a4450b7d9da216fb0911fec6ed4191f0af88b14558ab578c92054567cd43ed115794567c2e6615640da4cf0ee535294d59f3316e64ad5a6164d3222b722240a6cb4a224d49b3bcbc8d83bb4d571f1a62066aaf1da4093669b3d8715)
(br 133
(br 120
(k 6 8 0x4a51116a99cd415d3fc7c9b4c85f1fc6494a9ab3e671d0a53b93632c7726e7e50c4cb2e3e578c94d4f748c529dc29a6d9f45)
(br 123
(k 6 9 0x1ccd324c4994a77099a19191945149a6c5c90621df63b87d3b45ca526a9b476a44bf3f05f4988126536204a51aa40add06af04098c64902d33b936494abbec3a9aa6494a6d24506cf)
(k 7 12 0x81274b9354a09831d22298a7e2e4feed1da9888f95e98a4c9d888af33d1115f316abd4146224453226d92264c90e6305023253a126b7558ab9f97c2066e7f0e649841add56af08326eae2ac81298a2a6a8133b3df61dd33244165561dec33f1fddb15)))
(br 125
(br 138
(k 7 10 0xed16f111364458a2bc48b3e6a8114a2dd92315278e8af0f27b95e3dcaf0c66767a066b4526a19f352983f95e933387f2bd6f3723e6281c59e5794c55c925a99e6a1223ccd51f0819aabd6eab18688881102ab16b118f89b157354455e545190494998611e6648cd59f1b)
(k 6 9 0x8fc74ed0c649a3ed50af52932678ed3253a29556f718223ea5324ed9f8a5579331da911233128e7bd159f1b15e47e623d67e4c56a26b3313624c5de6a6399d959f11))
(k 7 10 0x1565c9ab1f12e26b3367a46f11336ac9c26b3324e4dad4be1192f92f3312e544beb58f8c34cd5f1b0938e94a648ab33d293ea4a285291ccab1272da05324a4c95a93f16e4193626cef2f0a13688348b3ddaf7)))))))))))))))
(br 101
(br 123
(br 124
(br 90
(br 72
(br 136
(k 6 9 0x4cc8986fa18d3b99dc558b9172771f51a4d5155489523c7d1956f4f23679afc8b94397a264c63e0ee6147e369b)
(k 7 10 0x43c127493ac3431d322771f4dd2ba4c545c90f9984dbcc87ac6932268ad1c8788d89ade932912b7f92d8b8aabb44798e55cd6263cc44cf347a642555651cf3638932dccb498a8770ea9b18679afc58d3b3fd332b86d442fd2b525fa8ba1e0eb2b4a61a4ed2f4dc0ca93a4cae2b710773a8c676a662aa4d9a6ed8b8ab2be99d145c91eed89824d366996e2e4ab7ed8c24d72558b763d361f31))
(br 136
(k 5 8 0x26454a26971a689a6c3f8be9ba9a932666983a9324dcb6870f04d84dd8d4f54cd63e4de5af3)
(k 7 11 0x11b44c899134352e06749bfe372b2264a5511d61af30a996c3c869524993645c8dcb41328fa388f21c938dc544393249c36561564ad1f1511e4ad370d7983f6372b3cd0f12b8ba1f2d0bd264938788f08a9328e9b7994710e933ac36826117e10f514b62e0c28f1da9acae263f43c8b7308a52dc52aac3aa4dfb630b755972638ab208992ac7ea4c1a6ab9598eb730d361f31)))
(br 82
(br 72
(k 6 9 0x1dd1923249c5c3f4eeed13f54d171de32a723244adc8c94e1cc98a4e2ebf0712dcf21378aaa48fbf4b73291744c98a6b1b28a8d8a755cce32c3)
(br 96
(k 6 10 0xa789cd445e7a3b98118b691e88bb145597e2fcda26689d7cfd3bbb51b1d08f30d523150f0ed95bf4ef1511737899a7b0f5387747455a0d8719)
(br 64
(k 6 9 0x8ba1f2f02dcf5324451719ddaab08b7991d11179835aacf387cf532b71173991779afc898758d93d1dd698e8ab18af38893121a7ece51d2fe2ec3)
(k 7 11 0xa930cbf07ecdd528f0fd43cf254aaca0a321d4498eaf343cf227b3322a9ec3d53110a730e268b832b0e1a1e69917eed29e2a26e516674728a2fcff76cae3243d1722e879e4539da8ba3499a1e7ea8b1998875133b49531d22e4d53d51666f32629e879a2c3e2222661af4236c33ba5c4baa42272b76893379396199c46d0d5490d17f1b3ba0c8d9fe1dd2ba293d86c3e8271))))
(br 84
(br 98
(k 6 8 0x11d40a3c4a8814b88147c5c8b88198a2a888f30ff2b9a9f488a1e8a888da488c663a9911f23e899fd560f3459bc459fe6e8d9fec3)
(br 138
(k 6 9 0x8f24cb731cab26e9da36a72364458e1e7115589eb0527172c220c3f92f63bcc5ba8e91a893788a644883fc7d5647e362226d1fc399562e26f32a466ec3)
(br 154
(k 6 9 0xa72dcc3222246274d08161cecab222224459867f89bcc608ff31d262fd561418fc34449362457e3bc6c488fe99ad24ccef132369998248c658675)
(br 74
(k 6 9 0x2ab3323687cc423e95d94619d6830d07f4ce8e24cb73fe56445e61feb708ac34887fade1f2d13149846d6199a4d8229c899e74f4cd6e4dd1b3fd871d)
(k 7 10 0x55a3c2363289adc559e69323646448c4e666f23689a2c1bd12558c12451a2ad021c44b24527172262fe368e8b8c751948b0c8e824d83699e88bbf443e3e266570da0849c5c24d8f0f18e1fd263cd0f55c442ad26ff9691730cb188b2acc338a6f6b14137987471130c737c5e9e1c50d978c7096a62b93798e7187a4eaa75)))))
(br 83
(k 7 11 0x214e2bd22ec111b16e892666225b33234308bf3aa662214519119619269560c74226999ad314a9112dc8d0b7444e64f5fe996291b5e84aaf442a4d830f0ee0ee938c93312b315b94313545d271b5f85fc6c287199f91145e9e225198f93b114755f9cc8c93647cc6ab2324e626232638dbfd8691)
(br 85
(br 72
(k 7 10 0x515130c71116f150ff4456b3aa2a990ea3e887a3efd328d32dd2a1941968aaaa6b1963ccc266c730a2234cfd40840afd271717e18cfec318e8991747d13a7889c7d3610a3aa3c7f26a810ea95958c725632ed)
(br 76
(k 7 9 0x314b72143ba5c44cc6464bf9f9333b9fc898ee46d3341b1c2fcc2998752d88325d31204ff2b1368c87f698954556e44cff20499c458b0f1a634c8eb150218f0f28b134556e1dc7325c62b1c26cbf9f9fe22f3)
(br 74
(k 6 9 0x1da3148fccc44666f30c5a0c3cf25110f18a98cacfa4c47fd451d76888bcd86710ee21e773988ba3a87b152e30cf2810872791e20dfe8788ca2ab73cc4cd6f0f3c869bcc3f63e7fa1ce661)
(k 7 8 0x10f3ba5c899a61db133f91934e1e8f0c27f88ccaddabd097328d33a89b1da976284bd144bb14fa24c7d11e3f5023f5271742ae43062a44c88b14aa91d31d8a61998c1205551271522243cf347502c58b92b18e710e24458ab9204314bf8e895afc899fcc62148d9331fe27353bb05da8d))))
(br 91
(k 7 9 0x47c62c3c86916455db2b0bda298e12b4187822e52ed48c4c56c8aa563e0651e69f4589830cfe1ef3086cac49c7486bcc516267f8f30f4a863c3c8793d79c4431e1e95c651d62894a5a95bcc9591e63a462a99)
(k 6 9 0x1473cc5ec3c81111204ea62895214b8a5e9149c5c96886d052d4286d43c968a27f4a842a0c889d495a2287cb68a43d174751162a642451f0ea49c6e2250c918b86d11f4523a959fc24eaaa2a4626ed)))))))
(br 94
(br 96
(br 83
(k 6 9 0x3c529145a9a2e266899ac6499919266fd3794a7f88da253d236c30ea448759eccc44c4e6b1d0f12ac43998549de270f)
(k 7 13 0x153339171178cc4c73528fd232f50fa84cd51d54a3c7ea1e475e6187191da87c2c3a8e661bf54a4d50921ef50ea43e371d11d39986fd54a5c43e3224a61bfd0f46895a2f0b3f53330d0e43c7d4b87d0464778ecfd2b39ccc3b9ea9a89a9f657132264649ac4d1ac313584bccfe22f330ea3b47d3fc4d1eab))
(br 82
(k 7 11 0x43c26e8b549d489272958a730c23de6b5868429d476cae3216c675150f0ea9591b87bf41d5870d2362a62629c673993746d0d61c76827121e44cc38e8753b5fa1fac3869251133584816d870d085ccc84bcc9ab0ed31d1127687561bf6c23ec87cf4fd4242dd0b8e93f7ea1e731093aa1f1323a43486bf4eac3a0a0429ce6474c3339272173d225e6a1)
(br 75
(br 120
(k 6 9 0x85a272b26661a271d14e30d0275256264a7a191d4a47523a8c92e6689c3c42d138e88e93593cf5138488fadc0bf1d47e7e3b8b5959fe1af3)
(k 7 11 0x1aa5ca6c2661a7f1aa21e79b54fe355123550d23a86a174721a4fe17353aaa444d2a3e9255c90f6a8f344e1ab721e8b91d43ca62a5864744ae8a87c348bc25e61b48591d84ccc799868591d0eef3849fc448c33abf44c85cccc27536f3a0c3e7e1124ea548e93324a84d0e1e79b542167d399e64250d619d6d28107e90b879cc8ba36c33384ea172510f6ac744f52b3fc35e6a1))
(br 68
(k 7 12 0x1eaa929e72136b5232a99590979d444ad0f3cd361d43abf4378eb1d2d4a686f8eb546391647cd5520de35461c6e6b1d43d4e22679d4c146bb2b21687d6c95aa647c39cae6679cfd6f410379cc8b4d93a1d49ba7e3ac7445cd4328de4b496d6e12d53d552810495354dd0d5323a5ab0cce1aa63c9492a6a6ac75e6a1)
(k 7 12 0xa9264475524c92ba898476895c66a2711365390f4ad3a4cbc43f6563c4998c8a1264a78e8c70992d4ed85cac205365bc3e86232751e220556508d554895274a95bc741554e29d6f0f9987521a284a999c75864341fc6127502ab13a43c92c2495c34fe9b79843d1d24af35ba64356821331d78a9c17275a08f3a891d24ef323b0b0ea50cf39ec3de29b1e61853653a84db3f)))))
(br 99
(br 138
(br 84
(k 6 10 0x24c5592679c447d9310ab7da9f13262f39a8f388a3423c83a98b70feab89875425261ec419133faac5a92b4c69e9379b548c94db094f44d3b51cf3a8893476623ce2299)
(k 7 10 0x992368b92b79a4c4c826e8e99898a3a65e61d47ec3c46a6af30bf1fd369149ad414f94a462624d133cd3a07320e575310f94a3b132564f48953e1ef34cadc4e8fb3b479ad51a1db2b24d5321e3fc4c398fef34c8a48bfa392688a6a73106899e67f50889c7d0f2325b93c4da6abf083b99e6899fd22ab))
(br 152
(br 85
(k 5 7 0x4450f2121531d17e9188a1f332122548d31622f3)
(br 84
(k 7 10 0x1ea1ed2b1114b46e6a7a86f8ea4c7a83f9d4f549a0489a2e1f6752563a1d53d12641bd6228d0c58881c563889d67a16f3a98b11a684db163a991113f88d44887c247aa7a20ceb11113135b913224889d5364448791379c2526d5)
(k 7 12 0x14388bb4446c60ea3fc450fa1a269924c88a12223438790f8981634197e6679c450925a8ea3f1309b24cdb0f4cadc84891888b78789a9d48d89836c3c449d422a452650d1304dd0e22914ac4d89b49c3d32b5)))
(br 68
(k 6 9 0x13249c743cd1b353544d91a43d261270f3cd32b5050c751a1271d12640c25aaa904cc761e23a79c244dc3e7e1f63b49995c644ce3a79c244da56144f1aec3c4588d4d8d5475523c4514cc4e9ab7)
(k 7 12 0xa1a6536b9136b5136a911a3a8fe1e67f4c89597d36b71e65f9362756e0ed8ccac1f97e1ccff3318a425113fbcd564d486a2ed518a31522314194c29da0c74a183aade6679c455224442511a1a669d11143e864444dc3d32b525e47427499245db199584cc250f0bfa7c466611a4ac45e6ab07a9d65a425333ce2e8c86118a918e84ca2e96d0c5769f3388aa69a7b))))
(br 84
(br 106
(k 7 11 0x1fd3655927310f349a5c8a848c569e9e91144dea42448c5489a771d448a722e1a11548a3a34e1ea7041d0cfe50c7aa0ca1a261f0921e4f63a2ac8e9d43a99623339f88aa2e56b712d1133579825d179ec3e221e6959ec1d5e6972961a2774922669d1c5b92e4ecd347cac4448bcc5a70f0fe0fc95d1d1e24f2b4bbce2ab5)
(br 82
(br 134
(k 5 9 0xb54745ac441868322ca21dc6540861a5ce3410ee978912327161a4c5061e9d)
(br 154
(k 6 13 0x48c5cf32ac4a92b41895186838c846d134751961bfc7e8935aaacee204b54d97e750de45842473a19e6999bd7e1bd332458619c8b212ff1e68f5aa245866623d228a87726e2215647ccc47a4632c5)
(k 7 12 0x99a1f194448f862d0632fd2224e87b132732127da0c5a9dd57151a679a16849862ac99956bf9b9ff1d0ff8ea2a4edfa0bf44cffb4a82316331d123154c9155acac22c9312679a3ea6073179c49b1e6879dc39afc799268f5584ad2315444498bf61c763717)))
(br 76
(k 7 11 0x12d12a3cc389d56b0d14f18b3d262f5878b58689bbcd0f0c587cf43cd6b0d1334194948a1ef59fc444668e3fd1787862c66574d12e1ed2a27e7f9ec87ac28da5d8b1d13716aab5865609395aad222373112228d863a274798bf488fe87aac79c5e2315)
(br 70
(k 7 12 0x4ec5d3f0b99898275049946622369323cff60a546191b4dd222ae622371760c548a902232890ab61c55420ab48c56a2474833cc29c758d95691156511fa7aa0662237331571711b2acff3a8fec360cd4af87fa469a3fcea18697186a7c555653cbf798c33fc7a96ab917ea6984a72741ce9e7d85bae666750917d89a9de66ab0ee30d7e2ae9ef39f94d4549d1337ac3e2f11)
(br 64
(k 7 11 0x43c86a5c878f345e5ac5262f511221a9bb0ca0ade7e25cc10c34ba622752b6081c61a9bb0ca0a12b79fd54ea3ec47c5c3fe7ec362c744f6626093d3d4fe1fec342446d06f54482fcc41fa7122ef561a5c504da999fa8918649b04ea25c23e663faad8b35)
(k 7 9 0x45c379fe3fe323fcb928b04488bf3fcf624d824baac4fe6e4bcbf8d9412461a7fb0c1ff714893f1fe71a0adc2d515489e64552612eb512ec51e645e1e0ff4948c555610d3b8ca5cad45f84d9fcbf3d889ad52eab0910fa9755a1a3cd09122a19e74f13a25573339fadceb11))))))
(br 134
(br 82
(k 7 11 0x256792443792b4ca048889dcf47527502275222231f79a2c2dc9b799151d448a4ceeb508388897a7e77389422dc16cfdb08a1a5c2da6cb73f68275408b71dc1dc6f8dc6522c322224d221328313af330d02bf)
(k 7 11 0x8150afc1029161aac34d3a30cd34aadc3a9aa30cf34cad40fe504ea282756aa6d720ea6aa656a173410f33f9413aa656e244d526448b0d4e6d0fe2052a2552213250c741d4ee9153845a7469a2644c9b79986950ea4adea995b8810b74a8379fd02d51aa7a8ee995c8f3264388ee753556a971222d4a12453224410b4ca4c8b48ad45fa85ab15))
(br 139
(br 64
(k 6 11 0x2167334cc5989b462a5d36b90ca3b91e3cd7e18a972fd86a521e9f93a4797e0b6618e6bf5289a9fac32728e9fa87b152e1fa879c47d23e8721e7726abf26624d337e91362a3d82ab)
(k 7 11 0x9d30c4884ea34d550afc6a8bf4a452a3cd59588a94a8f09b37a6a52b55e6b51aa768c545519528ab22a9892f1f0b92d5da498c152a3e5614ac314ac114229522ab06f4d9824b926b98e89b304970919a87b25e22ab037a6e22b51110b731245566aa95e6172993545a879a6d723cd57112225c982932961e95))
(k 7 10 0x99204ed3d94a1f447dfaed4baac4d9820fa81216ed4bae4788f1948933fd323fd0b25298c4c4c95649c55dab511f558949fe161ec5a9da972944bd3e2607f2d5328911941a95fe26452d0492b54489022651214d2f298791d2949911f1228fa9891186c2ed076cc4c248ca62ab7)))))))
(br 118
(br 99
(br 132
(k 7 10 0x4cadcab04da6646b917226c4c53689156715a93a1eabd0ea48d36b90ea4eaad03390995b83a92a995589912e26e46955cc7440890a263e1ec892323ccc62e26426ca098d12bd06d26e624bae636264204ea26d2a0fe819aae44aaf6469f)
(br 126
(k 6 9 0x24c892c63cc7c24e36b912b8b8ef1263ac7e361c52eb511d5c8951d498921a3a2e815ea8c2551ba08c546e6247d170ea41c6ce212f1b40aac5e8262898daf4b930821e368bae5029f)
(br 127
(k 6 10 0x4f97148adc48a8c5b94691c7424499b189f28d12256b72d4ab28e7e4edf291c84918997c9214f86328d23065aa9ea9a89aa5af54fbe5725a84c9228311a08d7ad0d19489ac8cc7c246868ca4d571b)
(k 7 11 0x1331568acac5a9571b246314b58b8ab2dc55a4447d22b58a811af54f89347d36b913223e754d89913249a6d22b506b4f89b8faae36f92222448883e4ef1548522995a848a432708fa46c71104ed069927667155b844a34992e426632bd5187f4642762f39474998989f3638fc6c9c90623283475324cc99cfc8cc7c4fe667f48c5556fb))))
(br 124
(br 141
(br 79
(k 6 9 0x4caac3c89b266420f2fd30af41a6f5075519952234d0a18a654ac51926775287722a653151ac11263d51a3d513226c522e934b8931de751de653d546b9)
(br 83
(k 6 8 0x2f511146713042d4a228ce260ce424271628a560c741ddfa468ab4d87a98c9f9dda6294f5608389fa7726c8fa7eafc658691)
(br 85
(k 7 10 0x4ad1999a1c4ad55999dc11a48b4e568c97c9c93f5045a923592c6aca5e571f27e47c939584d68625667a5a4ceeff08c9ac8c93675488812467226c9b9de3a0aec305a9235b61a264999c22733afb4e568f)
(br 90
(k 6 9 0xa325c5051189a3e9b09ba87214c513390674982871f4d99d0e0c3570f23094a67478469fa8f96324dde514452f2b077498ef34c69a651e1dc8d0ee49bbd2e15f47a3ec32643ba4d3691)
(k 7 11 0x11f4747c9325c19cea19d26910ea1944a8a1bbccb1d49891041d54ca8d608388ff3bcd24c955308992ba0c8ca72aa9d57aa324226c9ca32a33888f0fd409224c541077a8c64e2750518ce8f38af5861268322a9c9944788f49cac30e6e89899b1656a1875499dd82a5)))))
(br 105
(k 6 9 0xb50a5608650c28f11f115ac8c29d822452b14f375a91d35c3c9825a9225f27d57170a560847a456a4a43ea3d6e234912668f256489fd5607f32adc53b04ab4f8d727c1fe56b50775593e52b062b13)
(br 153
(k 7 11 0xc50e61dd23151163a88f2e5221d444e5247972914bad416f1f22eef9b845ddf37329025656f45d1e204c12223062a8bd4c182ef8ad152ea522a8ca3a57e262268f8b88bce496982baac32b474d78f9194551f257133faac7e919489ae45d131febe4648cbed179f9192c339474d78f86bc5c60c55dea3)
(k 7 9 0x9f11f45cca409fea50e6a70ab30e3e455f62e6462ac8e8a7a4dfb1716a5b91f55c545b8915a93e23e670fe4fb055616f2923eab8ac4e969723e2469fc65fe35e2e35c6ba2d630f54893ec18988cc8c60a331f2766b8d74ee7f177e84d5193051f231571f13560c4e2aa3))))
(br 94
(br 132
(k 7 11 0x28c4ba4e26e364cc8493889a08cac11234b8c15195b47c919fc9aa7a98c2e4e4c541182a9a433d11250983358dd8c5c91b2373144842d334baaca511fa0832c8e5aa34089f55d33246939fc328a21ea6540a8d83391430a1a6c4d234ccfe2853113a50ccd1613e20536509b413145a7e635393e5045acc5234da263616a55972511568111b5aa852ed7)
(br 126
(k 7 11 0x512c64c52145a663fe7e890955194a7124e999330df3f92893a66974a89b9fe8b52a842569ca5e46398d79989f51c5c27c9b93847ce691cfc3c92b9f92b60ccd2e139409d45f88fd84bf9fa0c9f51c2c3066a556320eea327e6725c09b98a054650d550626c52a1c8f08915d4a6723e77a5e5605aca5314d89fd0d4e890ef4fd5341916a521641877944a199a5dae1844ba844ac6552b053f1b)
(br 133
(k 7 12 0x2724fa8c35c9f89906284c14acfe19c4fb05472513e146ff27225daeef1429898251a7e4a4fc4f99c50a5c4fcef3889750a8e331b1562764e13e919069d1af330a2a75073f4b84e9c44fcca8117e7f865156a29ff3d464bf9fa0c9f518812248f9fe831fed72622864660a7e3721)
(k 7 10 0x3047515113b213064e8da7c46e320ef9987151a431b41bec4f94e27e91c654610aa3083528835193f211233f946a1938a3a8c9f232a7121538a7284b5ada242851e1ad46285214f94f230a30daa18ca42a50a33a86d4fb0636ff))))
(br 119
(br 132
(k 7 12 0x26f33459471d1330a3408da9dc6d4a34c4491f46c4f54a8ac9ccaa34fb04529333fd46bf0a5276664badc224a225ce20b2cc490cf63628dfe996bad426ca33a9028e89328c4ca5dae23ea349c4b8a360c6d3eb9)
(br 126
(k 7 10 0x2953f246a314d459a62945f94b37398b72b2b52664ad4ac14792311d27d42bf122b794c544588b28dfe0ce4fa857e4cd6f191394dd6a27d8209f4bd44c15cc5c10283aa83acad4a1ac36963418d61963ea34f89892e9327a3166260a7d72262a51559aa4298a4c5054a48515079a0cc5272b2624c52152b5d6b1b)
(k 7 11 0xc151ce45c8b951c742849d5f89d5bc6430c4b917458eea5608a111a274c13aa8d7e25c930a3a39d449a664ca456a23a45ccd6f150a56194628cb9294246a35fc664e036cf646a314649ad41d49f51b0636ff0b72d52e11a4ccfcb51357f94a4fb0546091a9a6627ed55a9829704ccfc9d5f982a38a843a8c22a8951a7c21c6d518814c52eb9112489ae8aad6370b)))
(br 79
(br 105
(k 6 10 0xfd47a44486167eaac8491522b211ab098989d85adc2ae6a13d8bc6c9ac544093a329572185923102284654ad570b03acd52b2f90f1b23aa7c5dfa10a50cd45588932c5e12c1)
(br 141
(k 6 8 0x24618d3148ca0a2ea33688bc2c49bf52eb92127f8937e90911f4f6430b24648526fd4b83acd432c2c529124f52132bf449d1226a89858897fa3546c1)
(k 7 10 0x7fa123fc817ec8c22e937e8b991a26212b91728385a5c84a167fa2e1fb235f8ff1330b1aa329162752f135b9134c4899ec85b0485909918f51eac189cd418335898937ea1224c43cd51785a5d73271098b9fe242ff424fd91890a7452a12811214e8a540c9e160439ac2c4c6169a92f0922efd5c811b1390bfc9a83f9964f0922e0eb3545e46fd1063fd1224f391072132c2d82a3)))
(br 139
(br 64
(k 6 11 0x1fad32427ea5c849fa3b9093f51e18a47539859fa97242849fad35583a9277d89ad3e17390ee44c7546c1126304e61eb3321691126fd4b835e1221c6f9f9b48e922972167ab0546b910b1d546bf)
(k 7 11 0x109256fd52b047d9fa26c7126e48bf44c51238847dcd22fb9c8fd95846d334788926dab0911b23d4afd6bad41aafb3f4eabf0d32263f5a697558156978f91f2b11e98a2234ca323d321ed56d75a84d9b47328c7ea3a48a5d7295))
(br 144
(br 69
(k 7 12 0x89a66b725a2891aa7047a3ea57e8a57fcac126a511b5a982a37d8a30b78ca95fe23efd09352bfe563f45fbec5b94aff8e99c5f8fd4247e9fec35284fdfea51fe995ba0c3062627694c7c5294e5ac6dfa12652b04b511e4eaddf623e538fd52b04b523e9faddfe9111b3fd4a237093fd32133133fd6ed7)
(k 7 10 0x91059528ce698959c52eab08da9cab1663a25cab41855becff4b45391952c6d22c3112289094c92d4249d99a7e0ab85cac55a452e425130916a9570b69adc25cd35b9560ff133f48f9a70b3fe5611b23e12859fe990f64baadaeb5))
(k 6 8 0x16b1b048c551e2d4b93fc4c3552e27e98ae4fe2ac7f8ac2c2456e5a94a29636ff08f4591b4b89b25d7212f1b4556a2e44a5231f3fd6e2942963ed30d3236999a7318fa5d56fd))))))))
(br 98
(br 124
(br 135
(br 96
(k 6 8 0x1d4f3505171fe5c85ca4e2e9f13b479fe8ba94266973fc3ba4cfa25c8f266811eaa7a4e2eab12a23d0a558a92152625d4aa7)
(br 105
(k 7 10 0x3b8fe9903ba6536224b926526b509945c98bcca28755c9bd26a9039a651ea51269f1434ed322349994839a647aa34938d96711a6327d1ea7252388a92647190854904512563b9c6625286b0fa930ef3313d4c9fd0250d3325673131469320ff3340d8c1f55240a6e22ab)
(br 141
(k 7 10 0x2642652e9f266136938b9552ab1d2b6126c799d1532a90937e931485414ca2e12e3bd048e963a2c4666ab12e23c974c95603b9d5fa7acc51148526b51234c84da65523c8ab0ee934b8a50ee88a64e6a7)
(br 60
(k 7 13 0x7f926a7294b723e29666ab8c8899feab0957eade534109922eab94a047a8b729e522d44cc5727a933996a53a641dd32b70f339a968a13d4ca4c514f514526b50b54d93d4cadd8e27a9905f99c5c33896469630ab333b8f350d330fa53d8e7a93081958c6639333b8f39e8c71dd1ab70779e94e8ba955731)
(br 159
(k 7 11 0x10639b1c31c734cad499a946396a2657252a6c47d8e2869da0c1ad2e3fc8cada3ef35ca7c26cfa26d6a1fc28b3347e86734cadca18737fa9c23e3fcfe7d9589b4651f23e4c511485328b94f3da194f56c409fc3fc7de604c91a733eadc4b8fe5147d0a23aaa4e71107f25cbe184a927a7d39a0666ab)
(k 6 10 0x5a5567d049aa4465061025f9eaad8e24c99da4289fd6e16ec727aab2e52e990b9225264c8ea88a42b513e5b9562945c96e25c8155d8e823ce2e2dc88aac2a4899888990a4d6a67))))))
(br 141
(br 79
(k 6 9 0x6554a2c5495645888d6c548a94cd1c93a28a97ed043d646698fd474f526d2717042b043eaa5a6a7)
(br 142
(k 6 10 0x45c45d82a512b998999cc99a5cc79791730d1e7faac1214cd2e63cbc26526ef1328faaaa4264ee242772889722d1aa7)
(k 7 10 0x3998eab0c18aa94ad8a531d359992f49aa418e9954899528a51114652ea9093a094588ad4222f54fce6233453f4f54ba9ceb4712e498935494e1833518254a4c63a2e81559451831552ce445c47d2e4851ec35289311e455454ba6447d2ec3549453f51723ec322225e3e47ccd563fc779fe8722a2429377a5c889211851133a3d6b2b)))
(br 138
(k 7 11 0xa9152ab156c114a5491f29ce629c26552830a988982f399a2c4393245c994784fa64c194860a7f1d0598fcac9f55a5c3cd168b8f345c8ba4c3cd1e9911e9f5489f53877cacf35a84fc5ca7a5e8bbcd56d30899e69f44889a7c99bcd3223a4f93f79a65563cd6a2a2930439f8aa79a644ca7d52c7)
(k 7 12 0x11f094944ab338b92ad3f1313e4a63b171f64762e103111031745cfc2ac8bcfc8bb048b8e81fc40a2ec71141ccc54a2e44454bfd0603d23532b7132ab132a98e821c8c216a31345c266268b4fb1c4f81fd565915667156a3a529f898a52ac9f26e94c762ed3054ccc4f8c152b4c54b1c619561831d9998f1f3fe3214b33102919294e52b4769699a5c5a95224d562a4b94fb1c5c94a558ab4fb4e2efd))))
(br 82
(br 126
(k 7 9 0x133156fb236c311d9994d8fa2c4f91f46d161171f2831b236ff61cac559fe1f6511963a1570b3fc7f8679f8892053f1ba0c8422e9a257418d9418789746cd32368b8ebbc408a0a05169b90f55856e831d8d88109740aada717)
(k 7 11 0x1210de4ec3c8b9331b13e11a514ca8b88854a2c4f8a988b4e2a4448ea4aef07755c5e1ef324e8d91109755c567e2448b49c48a3b1b8b833c6c8f8812ad1b4a89122e97c75529705f1be3a2329941881195228b9088ec844592f1522a908978ec6ddefb125444419232113255c746199e3622224c9f92cac126a94c87353c861eff))
(br 136
(br 84
(k 7 12 0x187270834f95661cfc25e3a13fa3a3a978d848a662afb08ba7c45d2e639fe5593f1b14e99a2f0f3a93f34c87c6447ad532f507f13e6d0994793330cfe4f9ee4e28a6d8784e98e9327c3f91eab29e31e561fcc723d6a262c728a662af3)
(br 99
(k 7 9 0x7da743ccde8ba7c959f679a644b9ea7f881275e63cdf612e8abec918518abcd32b71361270f3cd2a25ef525d22244ff27e51e2af34cad43088aa35f62870f1e6955a8799f73f4c5022431d3fc27e730ef4f8abcd32ab)
(k 7 11 0x12eab122409320f146a454e1f678a4423d32f35aa2c46df67f927798959fc6d8785a9572b232fb4ba544b9163c64a24a45c9c4ba470f21ef34083f93b0f25d320f129a5c484fe4852e995591b1230f13f78b4d4e0db0f27e7a923789fc49d0f46e2e43d1b485321bc2e8a27d78a5d729f)))
(br 76
(br 127
(k 6 8 0xa927c919215b9531d46c4f91d548a927a9f909212d5130f21e2a63224d2343d1b8e91d0734196a3dd345488e9fd6e2a4b549c8e42c7)
(k 7 11 0x4f8735bc3c8e91d8da2a1733f16e9d46e4297115698910f3310792758e0e6b777d0448c54918c7558893bd6e54c761ef32368a85cd061e45498c3d5213e48a5c5c881a0c3e2e24491a2a9f05cc8d3f0f90bd492917122c78c8918a92316f4d0b763a46420a98dbbc8ab1c6396b2dd2e24cb78a89716e8b46cc791c863afb))
(br 142
(br 84
(k 7 9 0x8930446ddf0b17263a36fb0939b828a4e3624d8e46d3f3049355bf429c8db0d2227c8da4c4f98689a089360bfc6090f13e4bbbe1622d3327e4cc8fa4d8317236c37e89fb0dfe48c2667f49b048d98e3051b30e2e46cc755a5df681)
(k 7 10 0x7d8fb63a347ea6c3061e3fc4092260bf64a3047ea5e2e9f12e4598e4948b4f887bcc484633cd8efb4eadc7d877244c14a8ff4fa9c3fd8225d2a3fc30bf4c33ec07779c3c1de1e7eb4d8247cc33ed2f17408fd3ed8eab))
(br 70
(k 7 10 0x204456428ba7c2462ac709f488ab4098229c2d58e77c95e30f10f558d3304f14a90f45d214f9df0b0909829f878b563bfc31ea227e422ac1bde29512e14f78a9da69f08d9e2b54bbbe16484a7033c558eab7d855b1dff35)
(k 7 10 0x2adfa95095225fb3116a3f50f5b94e9126a4892a5594e43d6af10a745d3ec118e3d4fd8b90f31c7f1fa9710f378978bb053e484c713f3bd2f0b09d448ef4bc3d6e43d0b1fb172167f91725dfb3f1fa6198e8bcc48bb055634cc12422429755bec186a92ae36ff13e4855213394a5d6e1f69755c2e6a81)))))))
(br 133
(br 94
(br 81
(k 7 12 0x9f29c266fd3bec616afd2d6ff9f9354fc9f1d6127f27e1de1e2c6670ef91d4491c24425726a90940884cf5197fcfcfe2627885184ae45fa04ea6d2a29f877cd48184834c3d4e1ab3110f272ef3ea04ea971f62ae6216aab16b511fa87a3741388fb2830940871242a0a053aa50ef8b8fa10f7a9f52e14a4ac253e27d3a0513ac2533194425df3d0254eb3584c648487d9abd4fe43c144c63a9fc8ea1d4ec1)
(br 75
(br 135
(k 7 11 0x12948478cac5aa123a8992d51253cc427532848789ea992622dca59ec26c6830b72067a3a89d35d321aa89212789d444ad43c53a44a64a739d0c4c67e848a760947504c1262a0a05ea5043a93b2b7892513a8113ab7295df331fa9e9ea276421f4b52644ebc65647453d124ec95df2323a90a621e64a7a850a067a27b093a931448a093d90a653af3)
(br 159
(k 7 10 0x12b4743e9323c56a0be759990c226564fa3a1526a8bf1d9994c2524ebc4fd9587dbf50914e5abc4ea1d5430d584d8e3a732663c4fe3c53258c3f9fb391e26ac7612112fd13b217da0c2d52b475e249c9ec76124ac4c96b1f13d7d8774ca744ea2642f3)
(k 7 9 0x789fa7508335cf307d78caebe7f1724953a47441a747578bbc6a93a3ec7d3a895bce3e1dd2b0fa4ca0c306423ba56f33f83ebc44cc8c3d5323c612830994e90978bcd3f271fa20c534f8750895acd4a548ddf1b)))
(br 63
(k 7 13 0x4c4c10ff84d8c4de7e26498c253f2304ca12f14fc4c4d53e4fd315bbcc90a564854123e9ec267e2d4a7426624c4c11322433f5053d16f3184d8d06182ff0ba7f96e8313a3be1214f1d4848ea43099f93f16f09989ce8616f1d3bc2de7a4dc85e60ff4ccaca0a4a84a7c90a9c949e29b91c3c4d46a8a1144e73f53895b04811833555899274774ac9ba562549d23a997893779cfd6f33)
(k 7 11 0xa54391f27eff5384d93f232125a93aa50bf3bd36051286126314d3e8933c6c528529dd3a14a4e9dc9189d5299d362544fce69b1064d8994a4d539a241e277c24f69d5b8a92e45ccc4f130429477c8e3618285425fe890833ce422132378830a248360a753e48c52a623c51d4a42ac844c9133129e9eccc90a63439f9cd4f0f))))
(br 119
(br 81
(k 7 11 0x112d50895280fe4b98a25ab0f0a3b566286a12789d48ea1e78847535849d4da2644c9aa1963a934bae4b186aa528d2948ea65090636aa521d54a27533159f84fcde9b3fe36bf1250eb3540887c944cc8a53d2b1511245d333acd51a22a849d54ac1)
(br 135
(k 7 10 0x12ea51326a8994d83a933230eaf34f847553312524c94d849fc949322163aa29aa9749ae44c8735287897239a64a524a98a42d54b878a64505218da949883bd8e42d549ad479a5225d322545abc4929525ab55121731d0de5ab544a933292665a87325d32f123b093a9251aa7d4244ba653ab7)
(k 7 11 0x4c51522ab514254afc4254a2644ca75721f43ac248aa656e3549909935642f3262849e2755a84253aa50a94984cc753ab91154c88aa65120e69924240bcd3a262a9255093c4eab717278915485aab599a5c35d4a4f892a12a55f89309f24526975c84f5ae14a733aa6c45522112d5294ce931aa4890d4c46ace4ea262756ba5d6b1b)))
(br 84
(br 106
(k 6 9 0x1bc9b22e9f8eea30d32f884bcd2e9304bcfe127f1464d92e4491f121799bc77498ff43d4e4250d484879e643e7b3f3fad49987527e7f9385acac418a74cce73f87931425a6b7)
(br 82
(k 7 12 0x10d93a7e970ff9fc3c84b4c51cde4253e3ed2ec10fd3ed46bf17e43d2e25cbf1dd22b50ff518d35b89b08795ceea35aa24448ff25690c3cee27b174ac830de9560a4c183171e7218493222e9fa5df69d)
(br 76
(k 6 9 0x12743cd31ea3d4e669cfc434ea0ea4ecfdea9704fa764e69a1e2ac8ca62799ce7f1513f2762a9387545546bf222868774993f242ab242ff434feb5)
(br 70
(k 7 11 0xf33ec7d957152367fa552b1e653cfc34e6e5ca37170b5938b587887bd51599895a7b15908952d44ccea4e91b53bd429d6a999f67984890679bed57159fc44102559fea39f855a5c3a9e651cfcbf0c1b78b99f9fe661ea890be3ecfeb91f6ff938951dc75224f5698752fc5fad45fc5c5fa9e3735)
(br 64
(k 6 8 0x1f73f3ad1427aa29d67ef5084cfc8ba4693224ca1fa99a133f2ab173ac747da2e424453f9123ed1746c9987d60bf41fd264f89f224975b94160c24eb35)
(k 7 11 0x2664eaac256f35aa4c237611178ddc52213355cfd1b988ab1451960830ae4c11a68d9174ad82930973066a499feab09793a1e6984a9867eb7a085c8a7c5557331ff2746d0d0b5938b5878ab99cac46d094549755884a667f1ccd3212975bcfe2275))))))
(br 79
(br 96
(k 6 9 0x10252c3cd310252a4a2961253c84485e634c40c9c949131b928811027f22422478a554628d72758485587578b4d4f350f387844bcc5ca4d2e1d4408ea95225460ea4f54e44bf5a717)
(k 7 12 0x275254247990941886990fa848834c87993a7d13b0910d7aa664e97081949fe4e9323fcf142479a76430f1290759aa25e2408a752849c94a72523abc5223ccf14e932d30a61d49d2469f89d8aa648b902a508d2949990a6a8951afc9092513a9924a90c3c48e833f0ca226759ac24fe0eb3521245c9ac24ea6d519253d4929e50911a22e79c84ca235ea9307d8891a4ca752eb9))
(br 74
(k 7 13 0x25c87a4c8784a512f3908971fe568d21e2569f9fde66ba6421f2b3f83aa8cda34c908999590f4fd367f3d92eb913a2d87fa0c9d16a679583b879a86778789d99c8443c794ccac4ca66419e73f3f84ec84224752761f2b0a64191f79cfd2e1e73f21e2948925e3e464a0c7d4f9fc848f89320e1e264ff2b69adc408959fc94a2ea34689722e95a4c8ba9d4ac1)
(k 7 10 0x26c9334ca323e9f9253d4d587a5c1fad30a61d50f3ea5d5621e893d546c12fc2644cafe2a132bf46d4a2448bae4244eab516aa512e0b590bfd46999f8a306d51cfc3fa5c1d448cf33fa667e69adc2963648ca551afd030d))))))
(br 138
(br 124
(br 83
(k 7 10 0x22cc123e2adf6246473f25a458ea6b8b71168f2ad223f43aaa4555226bc6583331527e933123135b852a3cab60c3c27cd7918951f4a989888c3d6a21e4fa541c6323ca9582d318230c5492652b068e14a1dd2ac18e93e2a47714a7311e8b1fa55632c10a94493647c54cfe32c31531368ca4cab152c339afd231b)
(br 73
(br 96
(k 6 8 0x1f41d63228a5418df62fe2e8d10e7989ebf4d38ba944cd2a0f2f33b8249d5178d91747aa445da625e7f99a1e3ed4a23669c5cfb3187711e3bc5c99bed52ab)
(br 72
(k 7 11 0xb5077a5d6b1b1525a96e1fc8b998b5878bf51851afc548ce3bd2eb58d9943bc895491728d7e1330f133335b84a6c63ce5b0f0ef45ccc549368f97e45c9925e99a6f7177c6d6a732ac29e4dc5c8da5a995493325a995b93346d5626677cb426e4647d4f89d448f97e77c6d6ac7)
(k 7 10 0x31d565ba6445d8ea90653a8a7cad2f31de6b51a65f829f473a92d4bde699639c42ad32618ce2aca3089bcd32c7a8879ad45a952650ce6b9ccc74594f21e9921e3bde6b569c8452833c6c79b4c69c3d6a18e9b18e31d06b716ad34c8399561fd1f3326e97a2ed30b5a291f4ad4f55c3c23e47cad6b1b26e8f8714ccf3a7b1d5311)))
(br 63
(br 90
(k 6 9 0x1468f26d2b09969bcc15c8f6196e27e45bcc67548d31a70f18e2fe7e31d1669bcd33212561a6ab87855c7d2b79c445b9860f396a5caba4855cfc89b1d322dc969cc4ca3c96916c72ae6691)
(k 7 12 0x1132ac9191f4ade63cc9f24626b71de458995496131cf308f1ccc7418c74891f79a656e0c13eaa4910775ba65573313760889a76c71134ed8e9954844d32c75b860ccc488f388a6b3f55bec47e663ce7e0513ab05465592b037a4428d82489d4cb3727e48c348f9119faad52c3))
(k 7 11 0x79c5c79906fb4cc56e2e9f2363ec9f638fb528992949d93252bed46bf14a28c47c8cafd231b54b0c31de60a545bcc6743c4cb1c3cd0f47b4e4214a77ccd22b51e6038d3de68b99a1e43cf321e99699332644cb4e6e21e9910f4cad44ba1e914ce521f620cf399aa40d333489e6b509f226f3a8827e9f3f2268b90a658eb7))))
(br 119
(br 82
(k 7 10 0x8b14690b0c909339aad44ccde5356aa916a8ba1228df7371529a89a9cc9aa8d7f1b02c922a322ca97db543aa1e43c44bce4221a36bcd421aa8b2664d636774889113e48a8d7e10d48a8d869324699891485e6122732127da8d7e10679bed829d)
(br 106
(k 6 10 0x1324b8a12c72149ad45b95221f231594cbcc919234bde6935ac344c85264e7f79849a44498919fc93a48439e67f24e6aa15f8911d43a922931164d52e28e9921cfe1173349bcd6a2a448a756efb)
(k 7 11 0x30443cc34cd22b70a95f8a96183ecea912a4849337da756f1d16e4849594850afcb70e248ad431d1b5f9335b9871d2662551213390a857e5bca5fa3cc91122a318ea112246c93a3699b1d425b89d46c29f3379b1d531d7da343fa1a2124e9271d638485469d43484891c75f6285e6c75f96a25286a5c7d899c75e6c704da9f2979c3d6e99)))
(br 125
(br 99
(k 7 11 0x51e4e9926a8e9e64d4910ff1d11e3fbcd1a1fd32a101fe6a913cca16a83fd1c51d113fbcd32b5106799218e9714453a0bf79cd5113f8833cc47a747f0fe7b6a89fd1d1d444a3a3a88a7532a911da38f30f3a7aa6221492a68ed547499c44235521e689a35422fd23353faac2ad224cd133cd5225b4722690c74f34c88e9716aaa49944848b5499c4490c7488bcd3ab7)
(k 7 10 0x1e6a508f4888f79ad423a9d4cafc29441a3a79a651e11d93a3ef34eadc1aaa724d22355e61faa56091b2745193553b557f170b714ea54884eadde653e3a1871d3ce2e950c14988f46c1433f3faac45cf34791f23d26a59a82ae7e7f2365589d1333faae7f4727e27e7f99bce2223d1b0feab093a793349d7f210bf8dc5e3a1dc891433922e266919fe7e910894781c52f3f3fbcc2673b3faddaaa9))
(br 121
(br 99
(k 7 9 0x213350899fd321093fa866aab09924e4e46850b549912b93c44feb5262469321270d263096a846c9d312ee1325a9fe4f2b095a66f54c5274f88aa45aa3a08994c3d1a0fe912622d656a7aa495a9e9d889212431d29e49d4f95c4532b7)
(k 7 11 0x44652222992951e6aad42651e47d3ab7088a34948d347a656a559110993f93b215ba545597e1a687a3c266429d5ba7c4d87f9a89f132264ff3f43d6e1aab569c345590f46843d5686a4c84a754a13b1d4c88793147d2b69a3c8fa1eab08d2651e27f2b559fc17f338f93395a76220d34ae8e4ba4c5849b869fdaaa9))
(br 126
(br 82
(k 6 9 0x22cbf06bc862e4c51b2373354ad490a1a1872b8e8c32d66a26669cdcab1a70d050d263b1b8ba4c48e424ed238690d2b31b34e2ea7)
(k 7 12 0x69c5c4f92b4aa2e8f2664f92a8baac3052a47cbf549174fc6c5a8a32564fa4e2ec716e5a88b2548ba7d2214e8ba7c956085fc5c5196e495829f0a7afd42c705ba24c25091760a551b291224a8ab50845d3e9116e60a542acc328aa4ea13760a36a90549957e94a368b1568da9c8db0c46d7e5589ba4d831731d1b1d))
(k 7 12 0x479569112146863a3429ec789add224349396e69c8533290b56b83fad65623693ad495add2a46c26646b74f855a74b5156236935a96e91638792d43f91e4e9338d89d256ab31e1e46c8f35c9f43ca72762e8d2568b849c5c43d1b33639d55311))))))
(br 83
(br 135
(br 94
(k 7 12 0x44ced234c4c110d4da3a91bc489a1a26d198dbe47c88cb05463c460be6261e29b1e2fd91ca47ca3628e4b3fc609f33b51855a1a7fbe4608eaf1a1846e42f53e44dbc478d0e473d13fa2877226364c48ba844ab06524647ea33311529fa2ec17a88cd15292331b0f21dc55cfe8a948254f53892ca548e37312365591947b05f23f47e91a3f8a38e3193f4b739cfde333)
(k 7 12 0x88bd44cbfcd52223fc991fed50b7919a69f9e8b716ef194c848ca7a949eb170a58c8a54d899354a59e85b9372394c341573339a5a4cd29294f22ad3d123296994511a15f98a228d7ac6c7aaac8d95626e1b1f11226c7f8d3499335b9dd23295a83aa4446652950fe8511ed32367f8d394a4c8c9a69ea944293d52aad82f9))
(br 153
(br 124
(k 6 10 0x1372ac5bca4948b52dc8bc651e55a445e96e55b5c2ae268bb4c478b0c74d78f91d35e2efd26a1dc8c9eb3fa382a65e9f9dc25986898e86998689156f52c6aa93f61c65231b)
(k 7 10 0xd51faa51fa1ddf71d1ead717e5b911222fb11a52bf522294b76ba2c22dae2529114a3052b1d182d77ec5c444ea6a84cc863a264d51af117a89fa36757eaa4465f63d478cd61247c9fc6d177e9232dd3521290bec246bf8d91b9f845a36712848fa32c18bbf63a48c4fe368bbf5aebd))
(br 141
(br 158
(k 6 10 0x849f67faf46aaa42d4992961a30c91afcff1fe4c9873f305521828ebed0914a22e461cca39fbfd7a7514a60911265524fcc148c50a42ff5eb5c7f98249878bf646295a69f)
(k 7 11 0x4d4465fe849fabd09778c3452916444d53fcfd54a1a91152868fd5eb5c5ea2269a7c9f92e2d460cd438c367230c2ad6a9b13561c642787545afd224fbe422e9127e2248cc117a459473f7f84b9829507560a7c0e74348d1209f3ba543aa2582bd7e8511842f50a1fe614ac749f1a64749f13f194ab043066a7f912156b54d84696afd5f89aaaa7521457d86958c9177aa45f329))
(br 105
(k 6 8 0xf91297cbf5091ae4fa530d12127dea7cc4c9481d583297ec5c2461a2dc8d09186a9451cea6ba3a95112528a560a7dfb1f)
(k 7 10 0x1fb1f122fb13a788ff3546097af13f4789d67a3fcfd222f194c8c47e1247c94c5dfa4a494bf45e8d7475fa485f31f0ab61bec849fa2f5e3239fa5c7f8ff21a9fc8d173a9ae43430460a473f7ec5d1310d2f646608f92f67eff9487ec5c7e92f0d1e2304eabd1f6848609423aaf47c97b0d7ecfe3ea3)))))
(br 78
(br 153
(br 132
(k 7 10 0x5f96f1d35c254a55bbcc294b92fe4e8cc5c4fe3a7a89fa2f1d529aaa91e60b7929eaf3888ab0eaa912eb78e838aac1d4799c52e3d4f6a92ddaac727a7a93d1831d8c85093f60d6481233233f93d112d529440a46f55485288192bcc4a91d6abc56ebd04ba4c2552eb78e892a0443cf6b75e91d05fd563a8121e79b054aef)
(k 7 11 0x5c96eef0ef8eaf40c2c72c230bbc9ec5e3a16ec73be4a31c53e7e31d7253d2b549ec31c955b91f4ad52970bf54a9622f31822f61e2e44baa622f50afc76422e2d517a3ad051d8c88e8f579c843d4f6474f34bb1e22fb))
(br 143
(br 82
(k 5 7 0x2424452187bcc1268b93bfc778ef939393ce42fb08390877b05464ee1f09)
(k 7 11 0x1e2d331c3bd723bc9b5ec3c425aa18eff4243fd0963b557e102c74849510963a1ed55b8c748490bec2471d63c2490a130f5ea245e8992f42f5330f788bd1332134c5153f9089593c44409aa225330f79863a471d05bcf4ea92a64a1a2691af4d5848bd08ba05ab39242f324f1d7da5c3bc77bfe5245e3a1468b1e68ebec44d233f9392331d51c2484c3d7ac1))
(k 7 14 0xc718eff1e622e90bccef5c96e5ec3c3ce1a2ddfe3c4ef2dcd33ce1f3f04853244d16ff5e8c744c3ce4b0f5ba240b98bbce224861a17af117227e995bbce1e9716e5f98e5e8b731dfe2dcbd8782dcd37ac850f86808b90adc2664ebd7a8bd78c4c9098f1116e5ec3e9e2f4f10f33bcf15bc3e4a43c43d72f31215ebd62f231e6495de3bc3bd1951a2c11aef11651af63687c95fec1)))
(br 143
(br 68
(br 124
(k 6 11 0x1351fa90af47e90f9692a46cc7236c39aaa443d2ab71e69e94617a8b7e8fd8da1ea50752445290e499313aa563ed23358d8c716e49c861e26721131959231b0b724d4d98c3dfab5)
(br 126
(br 94
(k 6 10 0x4aa4709098a2e6aa9092b1e621fe8d9254258e839092324a8360a7c7d9236391d32a8424a7da0e3639898cdc46d0699c8516a505b94b312b92b236d7a9a8643e464ad0f35e66b5)
(k 7 9 0x2fca92566bad5171825ba044093e8b8c727d7e5b8788eac721e78a556b2922e14663a7d7e182951d5520ea9f2c699a543aaa56f1d10945d5227e24451a694d90a2c45b4d6e28ca6a2e45e6a22ed790a2c43cd7a690f21e8da44d7acaa56aa5))
(br 132
(k 6 11 0xc75ac3c4a896a9aef5ab5c4f93b5361ea511b236b54ccff16ac79c91b3fdae31d412774d87af45e8a943c9f63a2ed50bd1324a92eb72a58e14a51b0c27695638c73c666b71feb08a163af5df1d)
(k 7 10 0x354948a127ca0ad5aaef48424a9527e995b9293556af10c7356320a92f66b198d88b0819a8a922d4b3914d89bce42fb242132b72d44cc858e2f4a53545e9636394658d1622d8660c764e2f5251866396a31e4b5b1520eb3551b0636ff))))
(br 124
(k 7 9 0x14b3d2c6489e62acb96bccc9a96ac722e5a860c5cb54b8b563855c6666fd075254b57f85a9d45aca49ca56ab9a855d0448a6446522c312b55922504eab5869330eac30ea22c6348ad5fb1b1522e50a09b30ae446546c14a94a2e45496f651de5ba54a54c94103c923291d662fd2b2b18a9a78631e63aa9aef0eac74dcb56b0f)
(br 96
(k 6 9 0x34ca311a3a91d4d54222efd3fd4a8b117518ff4647e9ff2b52a540a394c6d217fa12485351d492ca44b9a7177ea7c1724a8ff959d63a4744f62efd5289e8953abf66aa9)
(br 82
(k 4 8 0xa10679ca5679a2c47aa451916106a94bb0cbf)
(br 75
(k 6 10 0x6393e1219ec941c61a754cadca7a569e87ecacfa3bd32424996385369240a42653553eb9079a851663ad44c8fb9a88d2856a3cdaa464650c30a25f9ea564d4d58c9c4eaa9)
(k 7 9 0x3f50913e4a9213bcc74cadc4752a3f66a235196aaa43aad410f4dbbc9f5c84250f4cbbd6a236fb3f5525f1fa11d7ebbe66264b92d48ec2458e528ebf58e1e30d424254815c96afd6987ecac2529b4f572264d55ac345b933265722649b5abbe1f23))))))
(br 124
(br 90
(k 6 9 0x1d4917fa2efd1e63cc45a4627211fe077aa984ea34cbf3fd231b2421dd221852109b2258e3ba456e4ad4f2c6a798426c773c84b1d4c3311633ba45fa13130a429526653d63959dda70f)
(k 7 11 0x12345c77a32469331b0ee2a91a227353e889a2e879dc8da6687c652ac113317f17489171fa44e6a7d6089b43c1dd8e07787b1d371b34d32ab226639a69984ccf2952661eb712146c7789569c3e8234d2d25a4f54f48d2b69c3c1d6831b4c9131fa6994f77c3e6646c8ea9ed31368791d8d92d29f212430f69d548dbd62eb9))
(br 96
(k 6 8 0x3cc93a3622d0f9588104aa8d168d90bfc28d2a11b43d1b254f835d0f51a049a8ea9f10f51a562efd)
(br 145
(k 7 11 0xc71fe7ea2c3fc86bbc45bf522a3063a1e7d21f254f8794a8ef21e7fb1c1fd2b212430d4cadc928fd8b8d321e90a567f28d2a22efd24f0d0514852b0f778909df0f53c87a372521e236f54b947174f858e1ef324aff24a8bbf58eb91ea7e8f31fa7fa46422461a111434fe69bcc34e5634e430f4a85fa4f1143c26e1ef10eafd3fd8eb5)
(k 7 10 0x8b88bae5defd163639173bd030f1fa3be4e58e1f0d0b58da2e16b1b7f92b3bc3c52ab587a24489e222f2716a27d2ef3888639123bc9f4b9a7177e844d12c77f9212563ce42b912b48572ef0b516a97a4a42c712b3bcf25b8f35a9129587d3446c5cbce220b563bc45bbbe1e08d5c96b1b03ca556e235720eac75ac3dfb31))))))))))))
(br 105
(br 119
(br 98
(br 124
(br 141
(k 6 9 0x76aa44ad4a3b490ac31d54a5c1331d454ed5495b24d6a9f09c9128d9985294c35926958b89f1e68b912935a88976abc8e83ccee1e2431d1db0f183491064fa1f313b8adc760ea7)
(br 135
(k 5 8 0x8ea5298a9c5285b4f8b912311aedb0899234de5b53cec4094a4985a9fc5aa4d3f2b)
(k 7 11 0x14b1d13345a962bc5494a5ab0e57212525c96a4a42be3a50c76d2d3f37908812e5fb1712b4b8831ed5e515294f92b14f290a94f94a2a59e5ad164313022c96a92bc91a26a78e9134189bc5cad93d53ca7230c12068a94c4d3e2a499abcb5798c30f34988161845a2e654faa43ea2e20586af15e4f833a649f47ad65715)))
(br 126
(k 7 11 0x9330c60a9c1169f30d5a57a041a4b90ea91538815789113e8156c742459e33e365055a5a8975ca6433d22182799489ec8c9e99f3b4782647a3c9dd3d8d91b5a84fa2445d128157bb49d8c33b54195895a1d534084551d619da655051e06545a7c4ae2eaf9b898a42b099f1d23a9595b418d91b22f25485e2a5)
(br 131
(k 7 10 0x1210798c395d662aa51212428bbc461a055e1e291538c114e29d232152cd4116c35692b3cc25502c35789122c2451a4cc6d4f2911b485324855e2468b1234c8912d691c851a2447352c6d4e24457a0440c545295e53c85871d)
(k 7 11 0x46c4c51a4092552abc5862a90830de64869b151e627d0f4acf3a6c954a242af22aa715a242c357a043062a4dd1b3c642a59a82428157b0c234da51d0f2b4a260a9e5221e8da9caf1222158257ca42a4b54f88123694a255e51460ca51b53c85db03))))
(br 118
(br 90
(br 124
(k 6 9 0x4ec87a6c27e5a90a2b370619584894590cae1e45419ca9b0c86268f0934f9134c45053e27d92612451e48490c4c4899331539132564893e64cc5371b)
(k 7 12 0x294a11269b14244cdc64c6c2ce9b4ac4dd1e4643c911d51246d3b51c5926d4a8f03fc8d36d50ea4ae1e13695a3c98c6d3f1508aa853e43c4593695c551e225150c99dc8421c996b8994fcc636fd1ae4f8712844f94a8b23e97aa69b07543d120a18fa430f52ced1e5044fa95150994f89f21c996bcc63709))
(br 87
(br 129
(k 6 8 0x4da0445452c84f7470d54a490c9d1b4da7c3f6362629b22642c92529d96113b90a4a56e52a13d92106d2569b29455370f)
(br 132
(k 6 8 0x8a96c3d94789889296768f08ecccf6a5a76284d78bcdca08a19a84f917265ae95989394ce2a23c90a9ca12254b1b)
(k 7 12 0x810a59eca59ad125392a4dc5c1ed0214b21136819dc3c25299112813588ca3c94a24f648425652993249f13e4852764a05371314e4a832683134c5124d5414ec4c993314d89f326331b08cced295084dc75294081ee76a12764da062e14a4c9932121e265ae64944b088f9e93d1ac574d890a82d732512812c24ed124d93b8ca8636fd)))
(k 7 12 0x137090a6cea4259e8122a48d2b7e83ad1c67a771d848909d6068f21248495c5606a9103948465fa81c8d1ea72768da1e19cca28e4fc250f9e8454ea4399d5933e562944399f15548f94250f44c9386389c6d460ca30c9f52bf48793f095091310a7e8c981a1f2927a459034250f9da3c89896a7cc91de069d048d54ea21f3d5284893a28485a09dca0a24368f33d4f83f66a92a253d64c6d4ec1)))
(br 103
(br 92
(br 77
(k 7 11 0x49c54c8412a919691d326431723a122a745e5a12ac978840c5c2665a955143262f350f3244919fd3d4cb5643070c94a91b6a9394fd5706d9faaf1b3a8a091b78a42753254e2ae3f9d4c98bc3446d1a6484ac6d324a51d12240cd4204859ab262efd036a42969d6820fe909d63a3c5210ea8d1e656a066b09)
(k 7 9 0x95993173f415a64c4cf64f4ad8dc349ac24476369588e9931b7e91b22e3ecf4add3c46e82ad8695b0758ea6b1b84a4c426264269612186a125b9d93520e91093429aa2452324ceb1d13249ab42b66a15b0d3ab2636a7))
(br 96
(br 124
(k 5 8 0xe6c323c8ba268ca0e27e3646c3e9871347a8c8ba260414e66a7526a9f09d3a9074ab2636a7)
(k 7 10 0x1168d91b40a8ca711b1d42b636815194f351334ae2a257153c51b9aa94909e24f4244e643cd636c908da3c27ca356a066a27ca728e46d3e8f2b54b0911a12b2916344cd50222d1b0c391963325168da3d4a20e4789f78a36a526a51529488f1528a514a3ed144885b44cee36c9538228c394a04a522e27c978db255afd))
(k 7 12 0x26ca08a1939418dc34237350858dd04c246c932360ff3d4a62e9b40bf41e2993a8a11e2998e9192524dc1c89be522424a28a2a062af909b3a9e6136758ec3552050c551e9903f89b51c342dbf5099a90d3f652815683cd334ad163c53721090a053622c8f95c541b4812428b4786b1428b9b8894949dc75e3090ad4088e9c4812451e475e2fd14279a763f437a8ca9112409fd361431d242f345c354ac3)))
(br 83
(br 141
(br 100
(k 7 10 0x569454ee324ed12fd0ea4a9134484ecec872be32f926b07060cedfa29431a24a09d44194b3b86c7c2249a9b49aa4ac1818b92b4c17e88d26a751324697256b549583ca42d43a9b4970e2a50ea1cc7910e6d52b05fa35475112b50e21d642a5868d5294b514a6ad6490c760f3d)
(k 7 12 0x1ae9d8b3ade5b91a6ac111560be44563a2543aae48aad5f29304aca425c56b2498a19a848d0b3d3e52913935e529ecd572112d724483a3e9ec841d5228abe56a8d22a498f912647646855ca641133d4561a43cad22a9ec760ed5096359174762a21e8e9c67a2661c5219ec3c4db5c9ea7d6a1064392ca0a6a9dc7c43c5422e9f399ae2127ea1e839d8879b49f43cf582a5))
(br 77
(k 7 14 0x1fa848c983c5c7e9f226290a961f3b1320991c6772152c0c192294d5326430d078b261afdb58325e30d97878a34d5265461aa6186d5c9d4ad21e356421d5e2c983c8c12ec92944c94b0917278bf65e265471f14a0e2f98693a15b076ac5412af183836a0e99578ad12648d07469233e4a3a47073aa441b4ae9911283b25860eb212aa9920ec920ed51dc909326a9b57329)
(br 69
(k 6 8 0x1030eafd2060a5a5c7e1a43626f11f2838c927aa54784867aa51219eb261a48c91c5490a2b076aad448df241c8f0f98ca7441e66f15288fa521d499bc62efd40d92c1)
(br 157
(k 7 10 0x4f464ca44a53d46ae44f59252c348f89f9194ad5064cf57243e526a829c342e4ad7e8ad879b64626529047d6e1ac935512226b917329087ae4ea42cf5f23f443e5261be440e5243d1e4f5034eb25825b)
(k 7 12 0x11321ea325244cea2951f48e3a294af21e1e43c7cc4d0d6491522687ca69e5314117264cc4c187864c346bc3e473d0a587887608519d494a45862268f64c64608b21e2c3304ea1ab234d41d49561ca5224b46188730e7b23474468c13a9aa4aca593071864251341e8e14b0d41d220dab906d5ca647ea1aa56b92940c94a7b0d1fa868d529f3d90c1d934b)))))
(br 138
(br 96
(k 6 10 0xc311e2b43cd1a8940a8c6184ab0c5092a2551222c9583a3422666224ad8b8ad61a05472913e09d6bcccc351be49291661884a7c56b0e6e30d1e26645a3d3aa5)
(br 90
(k 7 10 0x35e364851e890932251e9911b5184c953211c51e21c86c843f9c53604b4d9fc7991b1e72b4fa4d42a513e435363cc4c93e49cad1e4dc2262614a8928a9395a3e42f908b50858d59799c4439324fa85364343a86d285e69b4484dc849595a6120626d2b79a8526d5)
(br 97
(k 6 11 0xf308d28c99449264ad029511e21b214488f26c95a428940a949593610279be512a91294c92926a1fe525b40ab42066a256812b65222d4a13294ab526a1)
(br 73
(k 6 9 0x23c95a542a4818ba6c409aa485f27d056cd5294090940d1a6a84dc5c22495b0ccdf26106d255362242d8a29b79828a055a99)
(k 7 10 0x9f50b544ac6ad2e2e84a0442447cad428d1334de124ae2ea509bc75474785d948a56a84a943074acad1aa94a6d029910945d0245c998f384a2f3512513325a54c3294691746c79ccc46e2e5352848653472942852d94a0532890799ec2ea348199840b54fa11b4ac7635936812962e12b909644ae8e99a42f32b5329d)))))
(br 78
(k 7 11 0x11d4341372983a1af1045a2f598c9039299220ea394851ccdf2c110d8e883c5d1a11749ccdf2266266958ba5d923e50725d32b927e1930712af98b892a3cad225322952508194c1c40a8a529194abe666af)
(br 73
(k 7 10 0x90ad421f234d843e827513626d6af3ad8a514ab58dc348b8c921a47a9586137172657226491b24a55abf4476b64da370910d4b90fa68612648b91891c3444a1a91c0d8609b7ca54ad10f4351246df2612063e656c31125693621e7ea2495a36f94aa655e56d031238b932fd4348da2e5791b4c887a64aa92b174dbe57329)
(k 6 10 0x1170d3f416c8b869fa9f1466483c62efd4253ec113252843e12282d73ce1aa51fa1d42b9be1ac911b7ea12994dad45694a2045ab24276c990a961ac3))))))))
(br 124
(br 83
(br 141
(br 79
(k 7 11 0x505db730932addb4344cee0ab76d0c87c4d3644488bb5297aad4485114e93148491a8e88c649b8617ed04a0944e60ee4198443906479b42e9f49a9367554b143a92a428c5255412e73744cee2544aca49a90a52a0c294da4d4ea42b163226b1356deac1)
(br 100
(k 6 8 0x75182a541c485315aa2446827a1c864cd314ecde173513066af5131448758c93f43c46abdea2448928a9a9f62623475182f58398c4fc8f61883d4c8cc541ce3283b3d8295)
(br 135
(k 7 10 0x11a4cbd44c91a499da952942ac8d3b886a27551363bd14ea7aae48894341d0e445ea44e52445212431376ad42953b8c887839ea29626c120e236262430728b192c8a2c648ca7298bd49dd0c4c91a43c1ec224c951324690e7742846ae44e5453a926a90ee54a6536c5)
(br 142
(k 6 11 0xa1a2e9b0c3a38af0f246cfd8a26a2368e6345d9f070ab30d3741e7e2144a90a4b2b2aaa444c9555c8fd485074dd8a27485609746098b394359e77)
(k 7 11 0x41d2f27e6f18689a3c464779b85d1ce0e89b3c1c467c8552629215a889bd5071dd833904694a439875f478aaa72c53065e314c11522a4a52649ec39f85ca4c44889aa8719ca34a557a0c4789ac4e5e135839ea8cd567e44c5a9874725f5516af59492f2aa7acfc8f304c37691325b07075a2a6b194e48c82e8eb070eb19608775cd559e91)))))
(br 85
(k 7 12 0x1434ee2e89b0413f9bc4666304ed4cc90d0e2e1fa909de0e4548bc86271d04d6429ccce0e1fc4ab3e2e33cf7899194a4ed81a4448686465153b4b9cdc6298343819110f2ed31442b06269f35c1cc7f4c9113c89ea87114292204abb65a4f643431ae898b7a7cccd612ab712230a52b522252b16630f)
(br 77
(k 7 13 0x29f2314f4fc4c444cf89cbc88a1e22691a7d0f133114858b430c54c99f0712624228b1532264912bca49d1295a84191748ceaa9324379ee9161c34968c52d4759087f8b8428eb3d8787f43e7643e2650d3b8183aa647ea428191148462cc61e8d3684852d679d552b9)
(br 157
(br 69
(k 5 6 0x45d151230d44c6793ec522a10b378b8c92329ea7e0629447b2626c1)
(k 7 12 0x10d4fc8c9ea9e8cc0d171035cc4c8188d27ca5898c5294854861e14a62a750d8bd744fa2a13f218994308f60a7e1e23294a42c514a2753ec12e43067a8ca3e074719e4f91343c27d8b034783cb14b59484f51a64c0d73310cf9ba52254a53247ba461ac316721b3f27e4627ab92870d25a90a2b378b8b9305311473153a868775cd0e1e2e42e4dec92943d5728d0a66289d60a7e264b))
(k 7 11 0x1332323248e2a4cc42ca61f534fc9192341c99a5a94c3ea69fa54274a9abe8f8789d4a60e8984793b0f53e466311e43ca64d52d838609d50f24464a763251cd71270f94c0c88a2e16e52a3c9d838f5465311ac9e8479d62b4f1175296f0729e4a6635b9184793b4f35c4e91f5b8189793753d3e731924bc595ba742d53e6489f54a3e268b)))))
(br 107
(br 118
(k 6 9 0x4088f2555648441a067607b9ba249b2562e1528f13e7d27655c648b8d627cf68989abc1aeb650d5613252d242c9c49495695958a927428933370ee23e56274cb4512b2911e87aae26b7)
(br 138
(k 7 14 0x2350200c34779cad268f2742528f9583ecade68112b1029d3eaae6613a9b0819ba2495a4240a562eaf0d63cc891e69d3e92912a529528f0f349851a54a5358f345a04ab13744e422ad029d99adc1ea9522d17519175284091f3345d2611622d461e72b22d6f3345d3ac1)
(k 6 11 0x4590343d32b710f257174aabc4ae1e15eab8bae45c89556d6e3d53212ab745860a562e44c2562e478811dc6b87a8c32546b911938a424f5073d502af08ea54d644d16b71023e90f5baae669d)))
(br 77
(br 92
(br 103
(k 6 9 0xea64c4c254751de870f12146c95cb60e4c51d1471dc862606da08ecb5cac399ee2e9de1e0eb414b6229912d3f9218e93d25b2b8791d4b511484ea1949525b554899317)
(k 7 11 0x1032570f4c8879dd6a43c7f15e3fa0443cf3a7828d4656958ba4c27b0f23b213f62e40c8ebf497a7f210513bc3c1de1e851fd3248490a223a95e484ff2b222f31314868e94c3d6ac512a12a3151a5f09531491469bc50d267f8b91744c8f2267f0514a875a285162c3d324c4a2941968c598c3c55c4c498eb0d18a3ac456af7))
(br 90
(br 137
(k 6 10 0x3247f0ff2111e4688f4c9561bd1148c51e8a8daa53ec50ee1228d1229f1965227e36444610756193e67132a94790f1d46b1fd56ed0914f89f86894a6a98a7d5613e614444ca451ef7)
(k 7 11 0x1da4cc443b53e222c508f95a1eed4c9926109f4891b4a58a8a894a3645d0f55d0d2b76848adb291e65b68695c35ee24e95c342a49f8db1488855a7c36cae36ed11b9591b88c5421e9f3092329ad97c02499e56938d8879ac2626787a4d568682bd265599c22e4c99d2611533a4ced55c3c629ee90bcc3b4ab46d329f30855bb52295))
(br 87
(k 7 10 0x20440a26c522a83a26cf04f9030f0814fc4d8a1564f9032b1026491b4fc4d9f4112a1132b27c408f349d3e2a2d72b08183a56f308189a7d9e990811032b8a88141d4944d8a3147991595a4c4f88195b3d2b1722e43cc981881c3c40a0cc929e40887a426155a7e26ed)
(br 97
(k 6 10 0xf70fe812444852b2459e9513b1eef337879a04fe204713251ea50ce7b8c53de7e3dc86d3cde10da1c5c79cac90c1c3a89548838d15212465683c6c4ac40ce48dc84ea0ef1b48c4d9ea9)
(k 7 11 0x3b4614a94113e3f59e3fc5c8d87f8ba262161eed4090345d0f19e3b53e950909cc7f4fc4d3246c45e868da7c50ddb0f11b4f840bb61f5b0cf55890a1eab28a5493a5681876a7e362369987a0c6793e879211db0f8d8752ac47a641f6b61f499a3a7c87a561d43a8daed1f53ecfa2c4d52c5)))))
(br 71
(br 137
(br 84
(k 6 10 0x9f08399a7413eb5319324553555bdc18d3e27d32295110fa40cd556c504ed1b6126a4fc6cc62aaa8c6d3716b4521e5b96b614c830d849593e48cd556ed272959353b55648876b153ecf)
(br 62
(k 6 10 0x2dc4c8995b96a60c545793ec50755a848a2c7b2656ef70632656e13240c3c31b255eed172cf135629351031567911122608919ccd5ee14d4d666a2caca0c3ddaab)
(br 51
(k 7 11 0xed08b4edda12b22ceaed31586a52e4618a562831c6c81ceddaaf13e9089f6284f932411324f9844fa45da22deeb50a513e5ac441e56b3562840b0d9e264b57b89ad3d3721f3b1577b91b4550fadcaddaab)
(k 7 12 0xa532457986558892c2615ac5430d4a5a8c35794543d564fb1422d6e55830a7cab5abdc12a615b90f4ed5e132615a8a51d582264a50f2b5a289d932af1323c93b30ad6362575712b474c23ad3c99a770f55bb45c8754443aa04ed55b3c57986559161334a5daab878a52e452b0c889339a90f76aac88ad4ea13576b0430ad53e3b49d13a7b8af76cec528ed5196a7533d936f))))
(br 131
(k 6 9 0x2bc7a916b717253d6e185211eb1157ccc4ccb521c87d3d563cc879e67d2d55e13340aac4acce79a9444532b561b142569cccd4f5584e6662426726a9195aad86cf)
(br 149
(br 97
(k 6 9 0x8883b485118aad40ec48512b52562a11534a548162abc1e7592ee67628339d5da26526a526e2948aa05116295b40dda2459eab)
(br 90
(k 6 9 0xb2ed18a2addb1b0c2242936292d157317b8ab4849176c3c7bc344f8991e6935785f558a39269590c54565274987aa64b96284c49a871525f49ddb11)
(br 118
(k 6 8 0x27c932228784fc550f60aa48190f3990fa78a298c514b29993adc3062a21e364ec90d3e0653c1c5521647713d828711556545ad881a497e1eab)
(k 7 12 0xf38aadc5baa45ad112dcc925293878254b71579abc8789343887b155e43e9eab192548465ee8a98c7ba2af35b91111a3cd27151e621f3346b155e21e8abdc8790f2be6643c40c569ec5559f445422b4d4a4f3a7bdd6e3dd568b0b68793b558ab5c91510f3ce2b4f0a492af343e2b275b8951ea9d03896de62c83edacfe29ef34988144c555e99))))
(k 7 12 0x4fb145abb50d3f45b8c95a952132670a32d586750c33ab251616e993b4b54fc5421a88ad53e23b3b55bdc19f2715649d6af788bcc5791531464a764c956ed27876aac55b0cee132c518221d56ed1da2658ab54fc6c0a53ab0e8e156ed1dab70aba78ab76b14218a9629ee49ad53e315e703))))
(br 92
(k 7 11 0xf74350346c7b90f678972dc8789d24e36af99932264b721e1fc99c3d8a4343392db5c3deeab1172652624c9943486bdd56cf3bcac5b88d3243bade6607f264d6b70feab7b83fa1eab6291b20c6b12b4c83dccd06af22e46d333dd1d43ceeab67c4c8b92d15e8d2dcc99983ce66ad8a6af08d2d55e3f8998e9e62668187aad8a1069d254991024687d45d224caad9f07)
(br 98
(br 131
(k 6 10 0x23645aa4a511b1165f1ad4a9708d274f61334699f1b29861902952742062ea535abc254409ad5e3f99e1833529445875999863f62e819c8af33c3f99f2114afd8e9117987d0ee992d61eab)
(br 137
(k 6 10 0xa52a454a5c76a2e4dc67c6ca387b9ba36835496a9f067a7e3619e9f3d8a53583e8de9d0a2679374a427cf695b3dea8126627dda25440a25871b41abc7a88b8e87f878cf4f91d43c53d2e3fcacd6ab)
(k 7 10 0x46d0f49b3c9f1269509316d3f3713eb5061c44814c879cfc40c3c764451b222f319e6e1fc4693249c3c8da1ecf38840a7c7b921769270f22a908ed87b3d2aab10f46dda6191b30c4c8eda2a369f548811e6236373322a294938db0d5e099236ed4faa44ec619da878dabe6e83)))
(br 131
(k 5 8 0x55895a1e6485f79cb56f33116518911dd564ac8b91d61c6c9aaac958d641a055ecf)
(br 137
(k 7 11 0xaf2dc4756f3310d2056e266831026b578b716f334e8b7102c3242b53fc5446d3e1fd860c694a756e20413e610a28941c6c4c8a2409ad5e29e878ef33133879ad56ed0a52a5862d53e4a494c343d860d352935a756e55bdc146c35491b10f4ad026b5788793eed25648b0d56cf)
(k 6 8 0x931264359ec319eab087bb487bdd563b4f724d3eb510f9486b21e931867f8a92143ddab71860938d902c35787ba047bc356e28c9f30cb71da0a2ed8dabe6e83)))))))))
(br 129
(br 83
(br 100
(br 69
(k 6 7 0xfca794c9f8f12753ec10754e9e2ad27644d3b11939cdd3e13b3b2328ab5e7eb729e53d3b44d124d89d3c55b2f)
(br 77
(k 5 8 0x4fe530708dcc5218a851949e2951153c9154a56a9f)
(k 7 11 0x50d3e87a5f292467ba2b0d090a1e7760a74b92629187521e6a41e521e2ad21e5341d2a14c1e47f4aab43f9dc4ec1e966b28a768b52b62a45513979352d4ed08d2247715578569ac37907a99cc39a272f4a84486d8cb0420e2aad4fc6c989353a93f949294944ec66764c55e4654745caf2770f6b87313b4185339a7c49abe6e099234da6b21a90a3292d5c869e25c94e9f0b)))
(br 118
(k 7 12 0x2544c91e4d9b4a523647a2447b04529526295e4ec9794b1b6084498a8d294b7a3a0c47936a789f95c9b53d1a22c9b8894f2168dcfcee912864a4a626c20a14530a19e9263646d1e5581ce6f0b5b8a90a614a738d91e916289ba2c2993b0b0ee0ea7321e7a89c6c42a7a214eeab60a7c6289d295824a4d64961622729275360853bb05570f)
(br 82
(br 79
(k 6 11 0x224912329e91e4eb049a85343909075479e335a68519d89d3c62e8b0788e6515b90d29e9ba2ef129c2c869e29b0a19e9190ea3c93b21cdb3d608752458b1b)
(k 7 13 0x26d0f14285b5cad21a8c85796f192b61610687c9423e77356288343cad8ad4c4958a46e2a8d0ea5798a3160e23d5a315371110687843c8d4b1833b478c10e683246ad16ad78d8b1c44712861b3d22a4d63211e609cc7f9088f434ab8783cb055a22aad26dae2ac42ce6144b6359573518b5948a5430521a6a7611ec5488a6bc41fc5f3caad5a27eb723dae8b))
(br 136
(br 131
(k 5 7 0x26536559d4619565a89aa34c362a446186b26d3221a7f22d56ad0994d8595ad4750d570f)
(br 138
(k 5 7 0x2d6369f11b47ab4479370f10b2ad1b4f89d264ab56cdc5b84791b46cf49b5a95ad7)
(k 7 11 0x48ca44fb148793d6b88f2acc54fa344891b4f8c35682f90e4591b4da7c359370fad90b26c5a95a4da7daf231252444dae46bad4ad9488d2d67a27c48a358a13ec50d79298a9b26e5161aad13e2d54556a1e16f0f6bcf6461ae5b98b1909f5656335d1a1d451636d74ccf44c986ad18a1733d4951a283454953261a6e7e6d)))
(br 76
(k 7 11 0x13d13e5684867b233a9b4618ea9292a892128ca4a485259e81b4958ca4292ade16243076284f87f1b55b51284879064fc862b4d20e0fead2467e157078790b0a2c54f8510b778a252a24c912b456895495aeaf216b70d792ae4db29)
(k 7 14 0xf116e9113d7891948973234545c8c32dd230709161856a2d6e890da4b52a428a1cecde22c7e9233f11346ede9fa2e9f9ab0478a42314b94180da44cecb68f2acf14f89ba9f0b41c5c9e2c5488b9262286473d2245a8892851f156b93d0b74f9ae8790f0c54897287a6d3d36cc435e7a27d0f4dc8c2de1e50c542555e5b8d74856a891062d52226cab87c1e528d))))))
(br 118
(br 77
(br 87
(k 6 9 0x24c49a044a8da4a6b627655c4e2b0f0d592844d3531a183569aada8e7b2ae269f22a989294c4ca6a9154c502c9)
(k 7 10 0x1214ac96a269594724e4261aa41fe562958aab0a29570f27e4227e621c42fa44908eec91570f055cc4be9fa186aa528d97c2fa369f2428aa3c3b8872acbe4a4ab3f93e3595855c3c43e528d8c96a9bc4c899949aa559fc8a894c3c75b6a3c2588f0ead546c3de96ad8d5a3ca4f60ba2c8c27b55a7e26b5))
(br 71
(k 7 11 0x22a90b0cab16e83111528b0ced115b91b44556911824456a458c12d636305569f094ac30f3d891618912b6a3c3c751228b5b8b53048b1ee4a54fad8b7304b5a39ed3e3048d4442d61e43d82772424894a4ed358a93560d3d57131154a5473dc93608f724d6a1213aa95862428930535052a666218c75609656e0871505946a22a5113a39267bb05572b)
(k 7 11 0x236955aa7c8a8c560aac9f96187adc12749a8f1b23685cdd8207f90cdc9092195b556e2543da2b6114a1ed433d13b42d1b3689dc6dfa4ee428957a0c50820d8ac107b94a365087b3bad53e1fd290773da7443cf64854ad55b844a0c508a1225067b12987915225926b5786292a6b21e509dd5713)))
(br 98
(br 136
(k 7 10 0x839dc8f44c4188f89a7c5789f8994352483ae44fc4d371704fc4c4fa6d562349f57c941728d1252e4ee54a653615a879dc3cd1ea9559250992ae4a9b26e8f09b3dc4d3eb511e14a8f5788f2a447a95222ac9b16a10236cdd4a8f11eaf7987741d370813f95f1325a529324b455a533740a3d5ac3)
(br 82
(k 7 9 0x9f43c60c544188f378a93c537190512bd0643d2b3cd1e0daf14dc9483a8a78c848d9071872b8a8f111ec12463225671244c192d64157071e29b8b8af2ac9b1228f9284855f0707f40a6c485023c51948a3d8735)
(br 148
(k 7 12 0x20e89aac43d5f251075782aef3409fcaf13f13558b9121579215ca342ac952e60e89a05371710248572454909030755a644c95a4f88911341e1e4fa66422344ad134d91e9f48ad4909222643fa05562249920e89a6e8156856a055ec3)
(k 6 10 0x23c47a7c4551ead09d4f87b47aa443cce5693eab17223d3e11e5ccc4f14855e125799733120ef14843bb055613e27cc3568c35785b1867f55c5430d52579564dd134fc850335))))
(br 123
(br 77
(k 7 10 0xf1529bc294de294ff1321a92a224466291ae413e48ca51a2e448de64fc9447c55322ad0d528913cc9f0e30906f4d67e5054b0d09f50c55aa0dea90d55687f799b4495aa9f0c21fd5a1853e3ac4e22b5)
(k 7 10 0x3045aa7c465164ed29266562328ac25256084cc654113f255ba0c1fd5a558835b83dadcb52ac60956a11562d4f62f90941ab53f1321222c26475ad9ed2b0eb135a85f22b634ec86c9c264ad224a5458b5c9c8496b473dc4d6e29492a12c114a495832b0914456a2d54a60c4d568f))
(br 133
(br 107
(k 7 12 0x9b9fc9d0ad4092917c95a54833a8652051214b21455254eb043e95a4a8c9294ca3aad4a38ad24aa5232999b92b49441d1c4f5021d61a4953b27116425024c92a265120f68ac44889b4993e8752247f41cdd3e254b513b2512641a661eb7142469324e8951729915a4a9175c932939889311749a044e942c912a4993a8d8a88143486a4c9d529170aa4acd44a90694a348b96ac911b436825aa944aa6512af)
(k 6 10 0x84a4a2129522d4a255327f0789fe7639a4e14b09608990c92967693d049aa9a8ac255a9f192928891155b9fe12af16a558369130f12a22d133f5b87d3043fa1e4fadc224a592abd072b))
(br 138
(br 63
(br 90
(k 6 9 0x478614c94a13ed726d9331192354891266aa651e295ae28ed525244daa9912ac94dc844789f6b830d25250da714dc444a48f4c88b27d4a27daaa1)
(k 7 13 0x45c3591e1594da64d511e5093e4aa94c912b6b937119284d92b0726ed78b8d514b97c1c354814455b3735e12af20e898833cc4c9929513a52b5e4a0d540a22ad2768315a97c1c4a88156c4cd784adc2ac8110313568ab0f340a94264c24a50251c4ccde22ad4784c99240ab440a9536c3))
(br 73
(k 7 11 0x30c5aa7c848af5a86d61ab484a0c928f316a9f16f0f3b857c943ccad57a64949329894258caf88ad410329568ad2d4a53ab0d1f2b15f579862be9797c4ca54a2c956a2b45a95a4fa943cd6a5795a40cd44856ad516a57b269e9b1825b888c950904099321a5c5d5ed7)
(k 7 12 0xc94a902871aa6497c90a626f1476a88b5293240a3c9f107378a9438649bd362944c94ab547b0c258c30a983ad4f623d16b70ad47921257595288335c9b46c8f16a90a94439fa90a066a121254c29922e5aa4a51d2a8d948359b426d32485868164abc2228f35d6e2488babe4216e60c951711156a661e9d)))
(k 7 11 0xb70d74f97212b1306192b5d6e20c81579ec6a86b9bc99578992272524a6aa2d6e8906b9fd162e4ab2be2f070b76b9168b89f2dcc992b045a84aabcad22290ad69a494b59898207524ead27d6a0d6ad61a3e6e13261adc4cabcadad423d6a2b4b709b47ad61f2325e2e49525e5b91eb587cc492986c19588ba7d0f304b92624590f4cadc22495a689945d2598abdae93)))))))
(br 134
(br 103
(br 92
(br 64
(k 6 9 0x5c447d0f3dc309453a90f3bbcd3625caf43c95bdcfb411fa8389cbdcfd4dc5c899e625c9bb889713b4e4b2a2f413aa6dab09)
(k 7 12 0x142909e2950a79b921a18ab9fa8a3d4d254c442563ba6c49bde8206f3ba6ca7788772ac3ba6d171e2a7889d44847f25c935594e5a47f4853615649c3d4213653a1c908da8f21253a4d5206f4d9562bcab30d043f89387a85214ab544983da5c9b24caa7a81fde29d3a849a844dbc52ac9))
(br 97
(k 7 12 0x57a042432b3ce224ac95a0e83106f340a8416ca0cdc8492b47e7223ea396bd44b5393f92745539519fb291699aa8a7ac4502ad1365687bd05218e8f388aa43cce2508f148420d37368f319e42a1459274845046747889d05361133b41ce422e9b2d88f1fe6ead28a9087578cac8da2a888a13c66af3409070ea79a6d52a5)
(k 7 11 0x44412b2d3786f089985370f7a840a6dfb412268387ea0513255371709f30a22a7111204c93e8c921e810d52952b259584ab54a093584a0450b262613a28cd641a042062e20612a112b8ba560e1424246f54b54c91139a9132268d8f3959f6822364be27358485691564c1e2e814d8d521e56a946aaa54eaf)))
(br 123
(br 82
(k 7 10 0x4794589a2c23d161d5e2a709aa8295359414249da5689a2d064ec89c2493a268b4788b116859d4ab0e248ced4eb711e5389593f411e7114dad47988b1166b89845c4cf30ff3b41823a713a888c7de66f0f3409fd363251d2454ec3)
(br 138
(k 5 7 0x56a522a4a111394ab586810a71c44f8ad3cd26a15ab5445cc35686d3cd1730d42c9)
(br 159
(k 7 9 0x15a971294aadcab1924f9864ac7b559dc257414956e2b5868318650c2ae3ef388879c7cb94086f1fc3aad5aa9b16e30c48ade3a13e55d8c85c76220dab51ea2455a42d12b76a84ad2c5ba2c0ea94d3c7e5bc2c122b744ced92a7)
(k 7 11 0x22cb8cd50b09f288eb4110653ced6ed509f23e89a2d6e16c3aa2d4ec90810a7619d63a0ad89adcc3889511fc9294e916a8439e67d15a8b30ca7648710144ee9b61a44136c34aa6a81122408eb1128624656d51175c889a2c95a27175691f4bca1a5f1753b26d297))))
(br 138
(k 7 11 0xd7106f30c34256e57a543c8c3b0ab461a846189f2256a137171e6272a324d4211ea324c7f56b0d03290f230c832b49f16a3fbcd421ae95abcb521261a0447cfe45cc329e0ea1aca942855a24c0d6a11c51e13ea11c536b579b5417d135684da0ead8b8499373fab5862bca712ac314e20ec34492ab5908fd3cc1fe9317040a6e2e53abcb4a422bd464987753b0d42c9)
(br 133
(br 131
(k 6 8 0x3544b95ec907fbb9ae2244a9d69e8b146354a32ad723f42554a64bc55f171928d843ae49590ad48892927ea79d56e2443a91d9fc85aa475212428b5292926af10d59fc8490a5592a7)
(br 83
(k 6 9 0x9f354c90509226d25c31a2e3aa25922d4c916e27e36892b450cf54afd04ba763a24644adcea1275f45c4b94f9188dab4b79f9d5920f248912ad29e55add4af1)
(k 7 12 0x16e8b0b745cfc0feb745a942e4b5112b79f8b927caba4e9fadc92abd072b12a2949fd050608337b25232ac1ad4679a5d72324ab27ca55a8b50a59dc844088352992fd083569121d52a0758e87564a5516f15bc7c2dd165a83a88945adc15a754b9392dcaf44b242ad164e5418ba95e31313e2d54a16aa59085695ec92d51b7a89712ec915a95a7a8b926504ea22cb544a95fad7)))
(br 143
(br 82
(k 6 11 0x45a9c8496a619d51708b53aac2d5122d4812866a4849f64bf414e8b3a83f947414488494e7514144d5348cea8b06ba2d133b0a745aad6ef108b5b9216189b2b245a256af3)
(br 131
(k 6 8 0x1352051108194a3a23aa788adc90a6a4754ec305092aab53b545c96e6189b5a8b50fe7552c9f8754da968da554ec9)
(br 68
(k 6 9 0x22ca730cb515a30c7aa2ca09e3355ba0414687d056ed52521fca32d43aa770fa08ad2423bad5fa28d0f46c4893b87a42b7136b5798a70754ee82f5282950de538753cc9ca4aa0abb3b45adde2c9)
(k 7 10 0x95246523f676b70ad789294edeac916e16a61cac4ad724ad5ad715a0a278a556e6b05abf6528b887ad5e69b4988b1b41b592fd0ea0a64d88b569d592f153c8c20479b552629d561e69d5b9862e445ab42dde69d236285fa13645a367578a9d9297))))
(k 7 11 0x2950f0d53267e52c6c6483a8dac97e89f04dab4eac978c8c908ab888a15282863b2143daa21c909d43ad2d93071129390f799fa1565b85c96e9549592f321ea79f8b91ae45adc2d4c3958ad92ab52e5366ba4c3092227e42325faa7919170488913a92ac909125592c34d83f9dd563f52122d0f91a9e0f29))))))
(br 84
(br 131
(br 136
(k 7 12 0xb54cc4850faea2e0ad2fa26b70ab1ee1e7995a41abe669d0d54d8b74585acfca28488eb614f5aa5ac8616a714e4ad360eb351094d94ed55c8a551495c5586cf25a2ac9b9f8ab26e422654e11f2b15e5b1ec53a2c95a1e2bde6ab99853a2c5ca6c79aae2e256732425155b96a04909214b65679aad8630c8790e21e5d47aad6ac5)
(br 106
(k 7 9 0x2dc51e2a4550b5ba244cc9945e3245e2a4cd0b2de429d122879213a88ec6c9fc2c859750e1bd320a23aa2c1d67e20c9f9d6430b5ba9c8b88ea6c3aa9e4226e1248445cf6a1254ad10ea70f340a6d5ecf)
(br 142
(k 7 10 0x4849945c8aa42485324862e9d12a8a88ba43154c85ba2a2de1721186c13aa9c47890cf66a1dc8f29e2a22ea7c552a25651e431522a954c8911732110e29d2a45b04ea28c8b2ac9b23d4acf04da04916192d4584943c9b9728da467e0b648a642bd1f40922c395a2e30c4ca9c9194acf18653d1c17d565789953c2e42c5)
(k 7 11 0x424628c39589535e2f1525a8ca12257518a8cf11ea71ae9d28e91b164245423d9e1c53a62c854b4d03ce2a8f16a47d8657c6d120afb88ea3d5231b53853c6cab23cb908f9ca5679c543a8b979c259e11e136b530e368922a23e42c512a4d91ecf528569e6c3186570af2d90f3309b46e427ac7c1aeaf8a8eb0b25a2b62a24642c509b3a8b93152279889a84753ccad8a8a313675172f3136ad84b3d0335))))
(br 123
(br 149
(k 7 10 0x26a6a9db132630f06326460aad1e3153e23d9e16e4fa0c9f99e7785c7460a6e5588b52852b15321228f2acb776c646a89935423d82ed87851dda4ca3c26c8f38a62ab0ab3b8ab47931262714db556b15)
(br 139
(k 5 8 0x2ac4b93e55c4c2357242c8b6aa9c294cf47c67c4d5644572246750eacf2628a8ad88ad5aa9b)
(k 7 11 0x29c8ea6c8ca3a4641ce6e6ac754f0b1aa26ca7878ab08b53b556b151562668b1db0b418b547d36274b91164db554f1126e99937137235a9370ab8f850a629f2b66eb58a87993655c7c5a98655cde221b453daaa7858b7204a533c304b54fcdc3b89147aac2454f0daf54795a22d4e1444898d121369f0893dab4ab5ab562735)))
(br 122
(br 118
(k 7 11 0xa114ec11832313e539ae8fc2c186a1204c1418b748860c6c752ad3f130f68d85796f1547c4de2aa78589ba0c47e1e43e36a70af8db5e233f13e35e4613653c8c4ba2b1f09fad636d78889b35c9da36a7115306771f87823cf64d9569dc5451d3ec10a78793f2389c842acbe22a4ba64ab47830643474f85bc561623d1b2ac48e42c52dc23d56c18788d9aa9f047cf6432313d8da5c23d6e2368f5ac56232b)
(k 7 12 0x315151570b15b30636236a731626113579730911324698982d784a06173508da42a78791f849090b78c91b9aa9e16d50d70b530d3395a431f1ae4ccc32d6571549822b2b57ccd3a09b9fc6423d57331361ed1eb513f47d32c3628234754bc6c8a9374f6472104cc7d15858879ae8d11a75186998dcfd4f11))
(br 121
(k 7 11 0x50c4d89b8e8d5506431f0a0cfd178e85cc8433d2b159589fa431f09913f1d356428acad061d51713f2b17244a568fc8495c55af0b02d66ed78593767c249592b6b92b256d726aa28a526d6b1f0b545e3e2ae57154991f047cce2b2b4e9372e48f236a28e2425729b67847cdc2369f30cab3bc7c8ba3e9b24e8ea5a0ee47cccb58acad8b11)
(br 133
(k 7 9 0xb72bc9f08aa7eb74a8954ad37629dc4856e1129fcdd5e256814dc27e7e27e3f1b62a0c2991527f375b8c111390add3a4850f2bc485199faddaa27e872bd1915e0da839fcdc9f9831f8da9c4f956204ab22b170a58cc855e24295c556ed7)
(k 7 12 0x16b37123306866b8c11826d2d66f1b0cf8d9566a8d5418ab6b8c128cb54fc4c6b8294b59dc7c9dc4d1e304cf48e6e09b5292b1f21e4b94a6099f135591d2bc52b044de46b58d84d25467a46a726dab2111525467b55363554e6b855b5c8d8896aa9c4555627daa9b5a88da9d8317))))))
(br 79
(br 149
(br 126
(k 7 13 0x9916a928818b9fc44c7c45a2e5a8b722d252d5178a811b3bb055b1722c2862ab594a4c5a96e0a6c12824cab426502b741860d5c92a6eb76bc2c8b88128292a3d6e234a525255c5d822ac8aa3d6af722e5a83bc5d0215ac18e8b51024baad3211e8b45d4ac50934793723d1b4c56a216d723e305ee49a3d6e0873147547b0556ed)
(br 123
(k 7 12 0x4551eed282989da226cf455023b4c51da8f60aac8988f20c1ded71326d323c42528eb04f14aa26771e29b8bab43984a9832920487b550622c4c48136c54529830f47adc92a62858a54c62623c1d51e6aab43b4a5479aaa103b5326147cc62ab5)
(br 133
(k 6 9 0x2049d132408ab2b4b52cc54928812dd070f0a12556a12a752656e30556ed23a8891140895495114e892b5c832d62a4944c96a9590bcc5155a3b862abc7985314540bce824cab506f1)
(k 7 10 0x8f87f2d62a24a9b6788b87f4cab4b562bcc48532494995791524e8aa3d6e19f2746d155688f2472118a49c6c39879a4d1e558c524e37155a864849d4e231516e558954c8955ac7c54e822b53a6a956cf16e30556ed8781fcb594c54ab86746eb6264b5a3b14a38fe4556a30556ed2d63542d8d54da655a3b50f55b3e26f5))))
(br 139
(br 83
(k 7 10 0x3044e9570b089a86c14e83aa6a76b055622ca1ad5aaf70952958215ac155bf44d8c12b696272abbde261199ab047eab46294a3066a6494e16f113d036cf5dac1848b531478ab49b8892b686324a50f2759eb05fb1b)
(k 7 11 0x60a0460bc5fb3b16b0b0ad60860d0cf362aac2bcb53544aaae1215b0b7885a9e222daa16a7b16aab3bab5ef131da6292612956bf59e1fac51faed15a1849120556cf1aaf7a184aab4355ee7e855c45e6b58f84c56a55bb42ac76a523ab556af789a6c4981ee6e55a365abb61215ac11831f26e5583fa04ab9da371523646d6a55bb5fa09b9fd424a87b46d12af0ea255dab51377eab426efd56b0616d7))
(br 144
(br 133
(k 7 9 0x25cb72d476881282f15ba0c6296a6084c9cca6274f15b8b7274ab0a65bbc69ea70ee4093a2973130556091a663a9529cc578c4c3053a538a75085b9dd2a15e890952d4ea44bcca2224c12dd261024eadc2269a3b62aaf2d4fad7)
(br 137
(k 6 9 0x2d66e2d4c18d9aa254b530557091563b453b164628eed8a8c523628556ed608c10994a4d54dabc4c89128496a05da206821034187aad9ef5)
(k 7 11 0x2ac4d94f2315e314935a94f1b19e2d63ef313623cf15383262b3b8f8c526e9306d57a6ecf1825ac7c1da52a458a2956a24c48891254a539d0d82a78dbf4132b50c19b9263054f1b7682373d236ed60cdd9e4ecb511b76b063f090aba193d8d8156cf76a6c55a9c305118da771f7a85ac7de70f)))
(br 133
(br 83
(k 6 10 0x304145294c5825314a0ea94bf522b718227ab50da4892aa094ac139c6c3b47560aac56ca794d8a0fc255923a83ab3d4a5327a448e643c6d82234a5051a79d4a7ca56ef1)
(k 7 10 0x1027d113093b442502b70e6459193d61276b040ea67c2502ad1e255855d055a5a8f328cb7102ad41c7c7b8b55098a2b53b33d29408c555c4c304ea3b4c1448535daa1122b71423bad4c13987aa2a4a5fa84adc4a4f344abc848757e91526f0979ab5021d556d7))
(br 137
(k 7 11 0x810fea12dc50ad4c12365b982116b746cc153849d1b50abcab127479028d8a755b05da204c11032746d8a184911da8130460c24409aa2bd372767bd43555d4255a0914790345117291ea0c28b5687b22d12d55b85396c849da7b609612b49b1933b4a41ecee1fd362855ad55a89b09b1dcf6b50fe569452451e53b0556f7)
(k 7 11 0x60903231da2856b370a1204c19d956768a14c56b1f0c58d89333c5ac6c24f1b5ac7de60f34d9571f7bc442856a47d379185aa6e8fa4c4c56a60bb447d1e4db3c1221da919897c9ea956a3b44495ac91d476a7b4115a1b4799ea9582a78dbf43dc0da51a0d82cf9b9ae16af733cd71826a9e22d4c1988cf3555aa71aa9b91840855d6d425a982ed142294284da3a90aed60a9c4381d4a553b04ad9bb3e3709))))))
(br 139
(br 74
(br 131
(br 103
(k 6 8 0x35435a944d440ca5fa146c18aab457a5a2ac9b2be2b2b14b50cde2e4d5182909d66a4546a87555c84acaca3049139c6d4b1d06f1d4378eb1b3988ac2d1b5191b45490ae536c9)
(k 7 11 0xaf1fc28d93331464d83c5214db24ab4ec7c568c95a95e146c94e8c12d4af3fc545a85c9e28d0d6815788e902af1e68ec7d564851b1fa90aacf152b143255a275723c4b51725344d46090c758a5f55862a34a513aab112294fed71aa4c91d147354095328d4a6b57c2c6a8fd528559e2a53555a1428d294295566ad3c529822531b619ce3a13a6ac84f113f94a5a8ec6c4de16216c14e93f8dc5592a7))
(br 126
(k 7 11 0x972ac25cab958a3146b92ae3a304f156c7c42e521327314187a2452ab63643c5299f19122ad558ad0aa9d5831d78a9c788f75c833e3655bb45599e408cf568cf8eca68612349ca4ed0fe578931fd0315172f79589148490922ab2044853248502b923af18fa6c3b67e13246902af44857aae2a53c9ba3678a254a24c52a9d82d7)
(k 7 11 0x4a51523e25653c7f22662af6b848556c526e6ba561aeab90ad487a26225aeaf768a7bcc64a9d2b23e25caf898af44d1f2ae5198264d3d4f1d78c2c44cd78582869360c763e8a84c556d7046e629b102896babddb0912e33d560b935a5c4baae3e0c9568c95ca5cab89867aacad0ed55ad44c85061e9992899949aa25ccf8eae5362744b94aab23a474ad64bc478b554ef7)))
(br 64
(br 92
(k 7 9 0x18248c95b063efd23e2bdae47cd77e8d5135519d60f0b048cd5564b4d5243354d82455656cd494a6dfacf12e30489b3d564b51d3f467d544f4fed54dbdc3cc95bf47e8ff075582451d90c1cf72568ebf536c5)
(br 86
(br 137
(k 4 5 0x8f98a2be16f10cf5587f33d36f7)
(k 7 12 0x33c94822ca59f430fd4d9153c4fd55c7c49956d715e5586b47c8aa5e55b3c6aa52789fd3707087a4d826782ad82770fd5597e3e1fc3fbdccf22a7891547e12454a9a3694b3dfa7b97d361d4a5193156b8609aa3062a9d045275561aa9ac24356d31519294bf536cf83d2461888bcd09156fd3b8849fa7f2acaf6b867a8c6785f3faac998a53f9710a5448c9296727f35abe0f37))
(br 87
(k 7 11 0xa11da64a24629126b07b0ceab3f99e085949139ace48a93b1d1aa9a9358ab24d61fd1d0fef323a09633ce54a6b62c1c314cf3b4be43cf3a786794b8ab260e3b47eb3d2b1da6299f4f2969592b324d54e81962ac967c1e923b6269b044a9507858a126c89112a57684ec1c27542275374914244cde2ad7)
(k 7 12 0x8392ec509a9d59e3fa6c2268951b0409ace60ecf5083f5353a922cf4d83061e3c59e3f460bce3e771ef130f32fa269b06b47cce1574693b0b47e3a798676784cde2f3256798fd566733723a3c539ac9c44d673133fc1d8aab))))
(br 83
(k 7 11 0x1292acd51aa222ab25ad583a4455b5c78852aac9d8e826b074699e52bc522c50ab839073a8ab769093f46bbc4226ab8ec1d4ac10609d5563c54a6aab46a85aa26d57b82b69639ca5fa2949ac2c3a87552ab5e2c9)
(k 7 13 0x3dccf4dbc47699283a260fa7f24cc96b867bc54ac118a192896b8a3186a10fe07f91c945f7e9ee1fe0e9b9487692b256f37ba6daab523a79a568982963acf838cf618f319f2b44c38a261c59e14b1d11a52bccbf07629aeab1565289d3c5926a92b0c17e93a559e31f1567893ad71aa4ec1e9217c619571f2127e8ab839fc294fe55b5e6e132c542c85bc46493a294c9789aa55bde26ad))))
(br 74
(br 144
(br 131
(br 106
(k 5 8 0x3aadcaf08b156948913269b335ba744d895a655ecf25285a1e42c45a1655a456e42d92a7)
(br 100
(k 5 8 0x28c4cd3a1fd9eb903ea76664cadcc32d43199e4d4ea4d93585889cd4b2c763630d4aa7)
(k 7 12 0xaf29c67a3c5baacb9186478a733cc555a949988167a1611e67b04ab16e55a048489153875286cf61a968e116a56b91516a57c2c20586cf79cd426cab216b74c85b9d54e1bcb72356a1d4558ab40a4467cad861af3548cb74582bd9e991635b95f3313223512b530de729055a6457b0d8a2948d2ac99454a1a372953857a64a5a3655a9c958e62963629556c3678ab16e1ad5e9929e171d)))
(br 133
(k 7 12 0x5ba74ab3c45bb5452932648ab7687792b5c558af6a81be9f1d2bde31312e1325a9dc49a24535389143cd7558ed075359074743cc9519290836abb4a39aa22592f15b85b94c5b9dc892d5e71f03eae52e294ed5588335c675785947c6a91d26556ed5b8ab07f3b8be8fadc6a8fa264a56babde72b)
(br 126
(k 6 8 0x11d1228ea9c6296a5ca6c2d5da499372b11d4a54e4758a256c31aeb523a225aeaf7691d23a9b23b3767c6c5c839aad4a2d6520c17a9af1b9a8912aca388f2ae56c309155adc488ab6bad5db1f)
(k 7 10 0xd5246ed33c456526a8ab2d4b72bdda136b92bc3992233aad9f470b7768ab102af67cac4daca3063e33daa354ab23655ad455a36af76819e9b5c96e295562256b1f79c3c8f94d29ab715e834746a95e5a8a555c3c5a96e1ec9755b5ddb09))))
(br 126
(br 118
(k 5 5 0x8f46c8f89762aac47c28c5556b50790be6124556b7)
(k 7 10 0x10b465152328ab0c2acb9a88ab8c88f2acb998a6446d0f52855c3dee85d0416a44c6e3e1571f2be161cc52a3cab26661a062b351321847585861156757b88b09357a642c28f46d26c38a84989740aac6195e5591e2ac8fb4a958b1d132315860895a88957a366a264c39185595e9930d0225c89305155b88126457a242de3e2de1f230b52dcc230d0250c5456b052729))
(br 131
(k 7 11 0x5ab24d542ccf23e4d5236793578cb45a8994cde32916e33d1b4c81d4a58db3d871d08f1cd5e558a513540a524eadc4e98a67aac52846a049994a6aaf998309426d0af44840ca440cd59f33618993256b15)
(br 133
(k 6 10 0x15a5ca5c3b61e7994a4b8be1e26767aac409aa204d74c9e2354811f41f4b58ab5de6af0af9289d3b63a0bf3f7b899aacb09e6205073f1e6af8a8ed1da3fb5c455da7713276a0e1eb7)
(k 7 10 0x2b42068aab156418813051eb703ba6556b5040ca4c98a88f1fc55ad493a2ab7768c32e44c94140abc99aad9e06b132630c131d3d6e204ed295568f0fa4d81026347ccc9155b3def1315a5a87f1aa94a0c6094a8f5b8214eecf295560935aca4a516aed4d9310cf4d96ec90af98b5426dee2e44cadcab8f84dae4af2ad9f411415bbb5eb0f)))))
(br 131
(k 7 11 0x919594223ca114428646284839599d4acf19e1d65233e6a0cf50cd5562844759e8f52b0453d134e899112a523a94a75aeb7132355424dc994a51285ad44c8675289aa045291388cac67c7556c50a52dd060faab29448ec7290b73e8c596c45222ad2d8e83fa5285a4494ad5aaa7)
(k 7 12 0x11f11f5a96f2b35c13a8f959ae4ad9e1aeb72ac49ad63ef30b79b8b54d8324fb375389da94c927662bb45593b4acd776a6a23d3764c563efd1e6264ab8fc242adae1fc9998a1d54f4f1294d6731f7ac4c418c12d455b163e2d4ab156c58985293ab72adae2acd533d3f0c978d3c2de726b8f164c7d4f0b))))))))))
(br 97
(br 98
(br 129
(br 121
(br 136
(k 6 9 0x1fc2d6b2938b52acf1a787caac7c8fead0ce3fa966e8f08f17e9e9b0be3784f22c674793356c479c495a555f070ad0f94caac4ad1b48a94ee0fead0f93faacaf0e628a9bbdcfea54089126d52bf)
(k 7 10 0xb72057e9ba0f2914a4089bcd4137455fcc636f9098cd556409320ff3717ef146d4b251322bcab2649aa966217e8d86547a952212aaf23c47aac9b133256779fec223c9926c8db88b726d22450be8388da76a7a6d7e7796d0315))
(br 86
(k 7 10 0x1150ff8ca64489033506d225e20ff48d1e914c89ac54891224dcf3231124de46f140ca4328fd3c91b4dd6a2aca21359bc549e9237ecc502f90ca47847d354a548539ec7f07f45aac2447f4587722d6a8f4c88a85f96d37a29944de8b692269b90748e7af117e478a3ab7072fa2645ca9a64ab9bcb50311)
(br 72
(k 7 13 0x3f91eed02fe5239c44ff3b8ff4451e9917e41cee2b7074788125447c4d36b71321dc9b2fe224851176aa414c6b26d2a5483991e992362a46cf123c76a363b5f67383846ca446c448d91b7f8fb46ce647bb4daa70d63ec4bcf146c9e16e97cdcf13f9ff2b06722e428abbcee2048da4d7e3fc6b20efb0e63bc6d4e194670cb1b22d1ea5)
(br 149
(br 51
(k 6 9 0x8926c4692940abc908fe51c7f4caac2364a1c6622ac51236422343fa66224d4a79c489788752645128e3faad02a50bf8d9fe445135588b26c5351128a4c6aa9)
(k 7 9 0x14aef10a5296a4f09e528995aa3c9093655899a2d5252afc528e64852945adc529f2788ab294a98c8a515654d44389024da2d2d909fc5295213d561568b5f8295de5fa2d6e2dca91f226cf6ab3f8558a28890295234448e64588935a955e59))
(k 6 9 0xf9083bc54e5596b290a68a2950f2f95394a1363fd1b53be5531911b5a87f19d1b5295244c47c1d5625a99236a95390711e8dc4d3721)))))
(br 124
(br 141
(br 90
(k 6 9 0x8f11f2b13647cd495a3e898c3410ea2fc4797e679585f2fc8f17e47d6cab56cc408f89d1cea15e9511f1395c8445532568bf0be5f87347a65e711)
(br 86
(k 6 9 0x5048aa6b1110e21c9323cce0da89028a4eb681578af23c49afd175714e22240a3d162247911e810799a9a51957ccc09328aa4919e662475291ef3150502fd)
(br 84
(br 121
(k 4 5 0x3bc7c4db3c7aa567dabcab95b4de8abf)
(br 65
(k 6 12 0x4dcfb14e4f25623aa2a7290bec249fb2bb093b2ae6aaf2428e881484ab9a8fd515352c32195bfc8e8921268a909fa56c6d4866a222674dafc22c97909fb1f)
(k 7 11 0xab0e23cb3c16d31474a8cd6ae1dc9aa9e6620e95a5c45afc28e5b1db3c988933fa29412ab317e8bf29c6797e8b1f67f8a7678b6d063e97909d46784b90e499c490a25f64e44b926449171308b67c1cbe33c90bed2b4dcee2b68b5f8a3afd3667)))
(k 7 11 0x41c4b91f39cac39a041dccf399ee7905fc74f2aa8fda08a2bcd1d888999ef1d7fa648e9453f52120c4b89fc8451399613cc7532a7232838710f25152138d94389027395833906931e624c8141a5512af0a74ccfd3ca221379cd542bcbf989e41e50695a7341409510831d52e6527341106799394d6a2a09e4e2116991164b97e44d373388926cbf47d06516574146642a5))))
(br 123
(k 7 11 0x29c538a90f354995173712345d7e3ce3e2b445bcd159b8a912e45906a5112af2b49b89a0425499145899ee322b62229c4ce267b17f4b8ebfc2962e07b8ec448ba22a70ef1f9983ba665a8adc44ff1f7987f2329525c3fa6c3fa2e26ab)
(br 147
(br 87
(k 6 8 0x44bbc475f61264a94656ff0ad77a760f2ad8988745c4487f4ccf23f958b579a3c33e262b62e44d173c9134744acacad2884abbc8323de681)
(k 7 10 0x1e66b3ec44cac3fd32b5038d451e4752b7f8750f2f340a94889391949b9e502ad17e3b9363bd514fe6e4adfea903c95240c4d3623aff7d85296a8f14a5496aff95a5c4c96a568679e6a932879a64a5132b5222ad478f31328b94579a9444cce515e6a9226b0a2211eef3fab5028b))
(br 87
(k 7 10 0x4acad111de4adf64ae2281040c760e41e6612a511c425a2a8ba0656fd1f695883a54891192d43f8d6514acacb244c4e50244bec479261574b898b5145df2b33855cdc58c4095244ccdff2b23244889abc4c9b85491240a3357959199fbed0721)
(br 153
(k 7 9 0xd695cfc5b95a4dcff2054a23d56551de11eab8f9199592b3be2a790a720cf614e89c755622e3ca3c3fd4a8395a5c79879a656a22290a3c4ca2e79a054a3bc8319479906815488f11e3bd133fa055a11f1715a419394751e79c7c4851f13056bf51e2fc1d568b)
(k 6 9 0x12b3fd1708f45c4c2543b9c656fd1f62565611e8b206271513614e41c85f622b491fa8aa547fa0e560833be5647cef79a042fcef91873204ab95c8447e0e91840ca4ab95bf5173f))))))
(br 119
(k 7 11 0x3ca3d293c44494a2a4ad2963aff0991fa3ee2a81568813fd523c4fb1f6ff52c9c264818ea523c62e4a53b3cc2951e242a5408ad949e33383a2c9082725bcde3a3ce6a818a92925694a0452c5dfa4a429657210a6c85122c2909454b1d7f840c745289aa532b12999bcd031512995c8452bc60eaf)
(br 84
(br 141
(br 136
(k 6 10 0x48d1c4c8f53ee2e26e814fd35136f767ab40b29dd9f217dc748a9159f86d24496c859e2d5ea25c5292eab7fcac4550e091328a2779f95e2622467e7b2957e0ee5fa1c8b26d9ef3)
(k 7 10 0x13120f151fe83c84908832b49f97e4bcadfa992829a9222047da0e914d62a0cf47e82fb282ff90848657417ea948395967a7e1fe83a047f9fa2460f2bb0867c1c95bf6620cf8bbec2dbfcada7e15e5fd6d3f95bf682247434ac4b68f0715e5959efb3fe431d1f62adfe3ed9e2460e2451d3f67e282fd23f071560e2774bbfccf95895bf491a7e4ad1d67bec8fa2695bfe42ed))
(br 127
(k 6 8 0x12efb22655bdc539567dcfc41e668991d12e57c4e964748344d563b53515f1d7dc841dc833f83aa544b6434927e9386790a0d2e17e3f52141a955f2b)
(br 85
(k 7 9 0x29441a0e8e9079aa049592b839f61fc4aabde711222256af0eb33839353b52b12aaf7dc8447e8e5065641d1f45c38a832b529da4cc8fcfc7dabe3afd1f623a9aa062a4753f17e1ed073317e8fbce222fcfb17ef38b8cf1fe26f7)
(k 7 12 0x47e56fd048c467e57bec7da5626a88ccd2b458ed12aa557c1c133117a832ccc958ad45abe0e1150a32152abdf61331510e3d8f345c45ef371064d8838a83ce2b117a92d4fc20e7f1511733cce418419ec95a2e673ce2aaf13f4dd2126b618ac9df64844d57f332669709accd5a90abe0e474a0c5c4767e4595f077e889a2c8a89188bec4d62a1e68b88cddee81))))
(br 139
(br 64
(br 87
(k 6 9 0xd70726a4554afb1f64ce0e7ecac7e8484f633c55f61ae0f1d1f6529073f51ead20e7d87f0fea55f883ccd1ef3)
(k 7 11 0xcf11e5f99e8b078bce667f0fe999fa3ecfd8e91d3ee729707f3d8fd1fd2e67bdc3f9e2078a3e668b23b1b83890a36977d8a0ce48fa371d7e84b8ff1307f55bec3fa6cbf7ba9467907478f53ecfd1faf13f87f222f5236444f199c1c5251e47cbefd458f10bf26e5a78c444dd243fc4deead))
(k 7 11 0x244972351120e79848c8cf31e71147a64af061246f13a91b24688a3d32ad1321e213378a428d38c1e6a2b44cbce22ab0911231b13248c860e7e88f44cada6707122fd78a948da0e7e8f711eaf1073de6aab0fd3dd5648636a58e85391ea548847c447baac7da0e41e22af12288a95e695))
(br 144
(k 7 11 0x7d8b729ca57f9fc4fe0e52cab11f55cadfe16e8109153bfcab7da5c5594e5292b7f852aaccf7d9291571d8383ed2b41d02ab122b507533d0248a952f1b1fe7d8fb0e31b838fb418fb41c38a947e9f683a0656af156409322d48aaacaf898bf47c204933b4a0a96568fc6dfa1568d20440a944cd6e44d4a9122611a5fade522551388cac8d91b67c760e8b)
(k 6 9 0x4cc8b25c7d9fe41cfb8a88f12eff7e879a3c8b0e267a5e36a5038a94ee41cfd458713f52eab22a3fc8f8d9073fc458fef388ad444441c6dfe46d157d93154440c560e0e2a51078ea05faaf)))))))
(br 83
(br 129
(br 100
(br 74
(k 6 9 0x304b6ef25f1b0b64da367b93f5186d3fc34305de8c85bd2d1b518feff1f63ed4f11b31c1e6a4ed1b115a2bee321292990d83cec7b3edde73)
(k 7 10 0x15e7b3c4733b4495322bd1b2909ac6cff488ff24af13b4509324883f954754487b46ca5de63132529158687794d13a5848c34436d651d2cd624a4cbfcf64bdf63c48ac3536772528685924494ab68a3bcfd4354a1fc94a362461afd21ab78a94953c8acdc2fd22244892bca47b91222652f10a1246530d073488634484956846c55295fc6e6a6d))
(br 86
(k 7 10 0x3f8b6752543fcf1848958ca2b4d055c55223f4ef608c1a08a69dde2a526a96a32465fe4d556123358d89123cab8abe47f8a578848cd5563fc52bc4ab7b8852967a0fe79136488feab8ac445584d96e5111e7f956911fac17c88887f30a55321463c94420e953c9842c8daf10ff8c8a316dfa77b04eb29)
(br 72
(br 163
(k 6 9 0x3c9828d87fad96c3b860a8c96a3e3209f3f23c76a52ef839ac888631fcef8a89acfe364651efb2364fcef2ba6cab)
(k 7 11 0x2143e4ba468f9428ab52d44434ab8acfc4ddf24649b17e7fa36522249b27f0776c6c8a87f96cab11b4dcdf157c816dde5b9d6520eea51f2751b5dac10b68d8ff2931b2486b3ece61b4a578956f71072fc3fd6cb65587f4d85b937111f3190a588a3256cab26de33514b0d7b8ab4dc9bc6ca7937113ec8889b94c1dda2fc2fcef398ef1feb65b0ef2fce618d1efb2ac3bcb63fa6e2b63))
(k 7 11 0x2363fc8f5ea8c4a9fc484fd398fe4a51a4bc7f3fc94bbc534a53ba0ef12da64778e2789733ece60b6ef51a247e89e3f8bd0b723e0e95308bd0b72d8fe9528823e7abd789e47da1a232909edfe4fe36a91524790a267191338c86b83ca52a1fe26a96ca4f17796d12c1))))
(br 141
(br 84
(br 58
(br 57
(k 6 8 0x11d28cc47caaa8e8f93b51d28c84c120e3e57e2aaf93b63241d1923abf7d8ed29a445f9fe243478fa6e27f192fc8ea25f741)
(br 81
(k 7 12 0x48d471fb4110e4b91b351079f8fd5f9173f59f1d0de5f93922e930b6318df470c6299134dd072d8ae30477356789ad8d3925b478fbe441d9e4e63e3ec9cc1c579fbb40f54652ec19a90748e4228f191db4314796a6aa0a731f7c88ed0e7eff)
(k 7 12 0x131504a224d824916316c49a08f91fb41266a29fa570eda0924e21ea8391f7c88cd15fe5b232839ea1557ccb515999191f2f541e8a490f920e7acd47acfe8e8ebf5821ec8fb048993d4e63e571fe226f93ed9e44dda4d545595398f926420aac65f24920e8c95d2297)))
(k 7 12 0x468c1485da5511a2648d2cc542352e518993990727a54284f90839255e8d12e60af66a4fcf923488a662a13fa28448da5190bb4184ed444928d11988a641d86d1fe6315d2e3049939af5ea8310e112f518228c540deaf28ca2957c84450e454f6af4cab4469f241cf90e6cf768679bc224de510a243bb52a11a7727e889714fdda7c9bc4c9da1bd2d465f25713f769173ecba41d194c9ce2a91))
(br 94
(br 142
(k 7 12 0x4b27eff038b3e8e52a6c38844a669e9c4962fc83abc3b8892429531b3e8e33d3f918399c54a1339f9c5ff43147595f628e0e286ff9992108d2864307242ff2127fbc67a22523305ef3509539891a648d294389e285b2839b3cf73a84ad0d0749652fd)
(k 7 11 0x13631a5e4289232c105b23546711194a8a1982634482da148d23c3f463838638cb05463c44d8c721090d0cc67eb052f470891fe7da947db0423be47f9f62acfe323045fa945faab3f7e9210ed565ea3fca19a98c9b286265eaaabf52e1fa38a948d0e246a255e83))
(br 124
(br 49
(k 7 11 0x8f23eff3aa6422546ad1072b65a1f4c128ecf8c89fc648cbed132331f8a84d60f55051c1c899a9372d1450df6d5c68e0df474d4ffaac64aaa6a554978c9194d51225d36c93aa443881ce6b430df2d6087107383b049a936389e63a0f2c1568389e428d542b5079a91f4dcb41250d4b8ff2aacf23e67bece67bc652257c50ce73f232ff08951c7d9295)
(br 77
(k 5 6 0x5f9b43ba442b491368cf1bd2aa31224748fb243aa452a97)
(k 7 11 0x28caf1924893c25cbf52852c1cbf9a9ea2643ca32a526a1d65a3c82d9d632913b813e5b070b71911f2da5c12e753ba871d073a192d4488bcb479838ab156612242d9d44b6aaed8ca4428e7613ebe3b489a189fa3e91306324fd170738c93ea2c94a9c4aa93529592075aa992915f8910759ab055a09fd0d2319097388798e93f45d23070f248ab52a15ac11224188347491a19c4eefd)))
(k 7 12 0x48c443a89b8ea22990389fa83398a10ea714b922a521244dfe50dfa0894b8e7358383193707286a54447e9feed489433fc50ccf44bec3bbf47da6ca393f50e53078e88fc649b11f8cbfc8e91f9ac1d922b48ca22911427bc748386d245eec98689ac1d1129415e67bed123dd360eb3522aa583c744d8797eab47d87323e0e7bb262e95))))
(br 123
(br 134
(k 6 10 0xa920c8e98441a3a71284388c250b248a9f25287c8ee5b64a447c8b63d9e21fca90893e4b7432dc9c8a92263a649ec3895248a6c9225c7f2455713)
(k 7 9 0xc9091888ad2454aab23a9d91d7d91944d110759ac75fea90e21fe55c2455c658245ca79ff13789353f4fb0c19a8711827552aac2548522582ff03dcf66a91a26f18eaf491864c466e26f159d93948d3311991a267b7f91722e8891f8cccc23abd3fc4d56f9))
(br 87
(k 7 10 0x1f3374a45699228a94bbcf70711127f1d5495b243077c97a2b71d77bfc779173be662527fbbcf60ff549154a5dead32697131f2434ad1f286b262e4548332445df25e95723a94bf5de8f0c950c360f3b1de3b5525e82f66a54cde3a3bd923e4bd22b173bd1e2f49f864944bd76c85fefb)
(br 81
(br 159
(k 7 10 0x277073e491a2efd1fa192fda58fd425079d9cc6488e922b71f27eb263e284b7142489bc50b260e424358994da4488ab484c74c991c341d5521d5da476664245e9de6ba5bfca288abe5113b52225592485fefb)
(br 153
(k 7 11 0x3fc648c97f94520e3262f293fdfa78d443260e44d2341ca92f4ef7f8c94a435a3cff7ccb441c8ebfc7faa5171fa224ad7fbbcea3fd923fc7fc757a09547d6c47a3f3b7cb043bde27f8f11deff3a95b09)
(k 7 12 0xf945c9b1f23c5de4dc4c45e0e183157c8ad84cec212bd45cef47bec899f625a44c4c64b05237f8fb1da12d306267590bfd523c48fa4709212305ff1d5e884a2b1348e1a192f54243261afd3c62e45c86a1278c4c305fa5061b23086cb4c1949da912b5df4b)))
(br 75
(k 7 10 0x14321a78a6c8395590a2a2f52126a4aa45561db217fbeca192986a2e3fc4dc24fd5e90d3fd5218c3d9dc90992f54262617a8f0bd23aa990bfdf74b0a914360af5fe51445dfa839f32922683bc41d5521ddf2ff3d9073fd1d2442563a0c70746522f91ea8e93526a52c64fd0fd3fceb1d60af55733)
(k 6 10 0x60a52fd4242b4c97a97a45df215a8cbf50977a3c4762e898c145c9a87b52c25def11215497a7c8ee50c2263a88d6e7e1ac1e35b8e8c94484b626f1569eddeff0ee45d133fd7aab)))))))
(br 103
(br 86
(br 99
(br 136
(k 6 10 0x11b4548d847c6e2623c831fca995bcc2ae26f723e3de2695bd42563222a912648aa54fe1fc9512a8754bec256362562a455f2106fb2922052a41d0c40c4dee42489bddea9b)
(k 7 9 0x1352a5f67e89a9de8910e4daa6831d1137a88fc6dfa44c509377bc548b8958dbf42284dc4deb099aa0450484a04ea23afb43491902fd4a8919431d1137b8a17dd362a990793a932264a3a6ca247c7ac5d130a232c550209b1b21535226778ef27ea89ee7f9bc5522f9))
(br 119
(k 6 9 0x1f32912260a3c5862a7ea12810655c5030d0b0a045651ec18a847c65fa20613331024348a886c9d159aa52813d8a525a84a0536a3)
(br 124
(k 7 10 0x60c4c40abc09b40a563e4ce26a320e8f90799bf4898a3226af4352a1062d8f3139a91f4ad13257378ac9c2a8fe5f936296932ac3f891204b69b89bdc5f936126a911efd08fada26913389341cfb5785fa05370814d93747a54244814dc4d471b)
(k 7 11 0x28c8da6cfb136f70fe4dbd48aa7a524ab9a8fba085f5243cbd652fd1f63ed07579073ec20447b054657bf41fdf64dbde2e95111285ee132610ff114a84aabc44c83c6e6a49c8da55134da8c9393726f137b9fc49d1f5195e7ba4650636fd40c3428e361471ba09821ef0d1361dd271b8889b28288c353227e525378ac442fd464b4a122cd502a9))))
(br 80
(br 121
(k 7 11 0x22a8dabc518fb41d5e4444ce6b0745c844d5118d909090c4e6b1540aa4909ee51921838f51472524e409e28da6f3584af48489bc2546ef1165789b7b9132fc9b8d92b15277a2c459531b152af9093f1371b51c3489846a0df61219a8878abed523dc8dc84234ef929eb0925623e3645c357ac7)
(br 72
(k 6 8 0xed54c6c0ce8d8ab1c8c8ab3c66a3b5de4851551876a3a2966a8b8dc1c223352269bc55521f64649b89c744dc458ef7)
(br 65
(k 7 9 0x1370d424fb5ea5c838ef26e1a20f234ae421df0916f1f66a204f177c1e668b01033345c1cfb9090744d2b86abc44509455f644dee081235eb131113891afb5782a9170d3ec458ce3ee6a44cfb7ac257ac7)
(br 51
(k 7 10 0x7bafc5498f130ab9a95e22aa917a3b917358dc1c4d48b8499aa42a98d88f152871568d63bec435135198eef08dc248dc357e2bc2953538c6e0e4d42ac8aa066aa922a8e9251573546b1df64342ac90a066aa91562adee235eac78990743523135ada96a331ddf3926a779073bde22be429384d57a5152154bec2350a21c459b45ed166b078d892a42234ef8abec89bd58f2b)
(k 5 10 0x48d2b17f1b3bc91a370d41c1215e9531b7da5c7dabc20e8b20e7b5ea8c3ed7ac7)))))
(br 84
(br 95
(k 7 10 0x26e136ef4ae1b272128390d91855bf444523079989aa2307436568b20e22eab42476a6a4d51148c1e6651484cdc8ec36464ec90a2b3347de6a311d2466e23b3355bdc19d1a0e2734892b1cd0e4d87ca8b1d1073accc9a91d3e4eb212b6fd20e7e895ab64d7ca45162448b2243ccfa1231d3cccb490df371454d6222f5354760e4d5f2246757e9c5471b)
(br 77
(br 99
(k 7 12 0x4448abb41b62a3281ecb2ed4ac748482dd1e821df0d21a7ba36fd065a3c257a0717ea12819a87dc5509769170e2adc6c7b921556363cc4c8987725a5f8dd1df21447e9ef314863a7522a1ec8ea22769de363bd137c89544dee91)
(br 141
(k 7 11 0xfd24448c4c7ea422f85f255320de750ea811226538a2c5149114a51d1f3ac86263e4ed474fd1db11244529da3ac852a174813b4a511d3b52243476be68a28f1323afb1f276c7e4251d1d7e9d4e2971223a843985fa1bca39477c91d7698e2621a6f1f339071255f2910712561a88bce3e1bc2b8de750ed37a460ea3)
(k 6 10 0x1073cc426264251579a5c7ea1283a264891579a8c88877a2d3f8ad140ea717d909899137baac0dea38fa469588ec8dde45447d2a77c85e6038d44eaf923aef938714748ec4c97bcdef0d)))
(k 7 12 0x46c7b7bc4cef23246636fb41c434484ee4bc6df22bc8ab1c3b58f1b7d9332be0f2b09722d1b3f48dbdcee1fac722dde2bc458ed1d49f1b838af156f703a9dc9f1b121444f62647529b1df71d18e8d9ee1f6f712f1b22cee911ee7c8c7908af838fb226959f71b1217db1e2a14c4c8c7289dc838c77dc562214531e37412371114a88c861af3)))
(br 82
(br 74
(k 7 11 0x1218ea8c8b023656af9082568b77c56664ac28ce290c748ca46370712b578c110746506af9089ac75192bc90a5c918dbec8aa2e8d851bbc9087377c650727e57c34435213ac6e8e23c1d62eab20f1b8ebf446e3a2371d8b89b0974d9c61af7057c1e422567f8895908d838a321116ef8a91b4861af3)
(br 95
(k 6 8 0x3ed093dc7b91b49c3fbdd030d0389cd1e4d89b9e309434fe2363c51b7e9c446e1a84a0546bd078c250d3f879a6d46ef)
(br 77
(k 7 10 0x12b50d133ac6c50c3fbcd1b38bdc9f8504ea978d9ee1e3354ae2e810f12d92b22679bdcfe3f50d425214b879a041d5fa78a36799c546bd1e22061a1bd1d12784bcd46ef10d3c63a41d06107409e33921a78c76464763641e5646c8aa228120ef1089b2c35e68b)
(k 7 10 0x20f1b3c5273f41fa9712e939fa818dc344364e45c86cacfe23a48c5c46e0f217ea2c3f884ccc1c4cf1b8c92b227099388b41c8ec6cfb7eaf4212869ad333f86523258ccafd43490a327888ca0c653c6127eccd1623b272134b20e8ea6679a2d46ef))))
(br 85
(br 74
(k 7 10 0x11b3dc51c848aa1a47dfac71ee3dd1323288bed8e83266908a2c6d330ed38c852e20d5e445152c61d636fb63cac9a8fd505da889194c899234750f77e88b90bb4e31d08b95a324b53f4da3622ac71371b7d845ccc47c6e0e2331f3ec45a37077e87dc6463a6dee91)
(k 7 12 0x273179aa04f90fd4b8fe464fd4588e92b88a2c3fa057e102f710a1fd062043fd1ceac74da647e9355f8f74d838cd44d60efd1ee4d5fabf45895d2c46546464fd1c5164acff332331b2221d66a40afc8d91b7ba6df23b43dc543b4af1b236f923689bdd8e91))
(br 87
(k 6 11 0x1c4258de76bf43c91b358dc1c9b89ac1e362249963bec4651b237157d93526a8b83cac4d60e26b157dbcc49a2241d0d2267da0f21449021fabd121898fd83a058283)
(br 95
(k 6 9 0xef102f91e27c9df1d1f277bcc8d9fa3f62e7c8f908b99c1dde912364b51b838ef869070ea7cc6c99a3686a12819c907234998e886c6de6bd)
(k 7 10 0x60922fd1fb1d3cc969831306b609168dc1c488c78e9134350779bbc237074a8818b81d6668b2134b7791d13346e0e8ca45f211a6b22c44e3283c6c8e90941d1b46b04849fa46e0e424fd41cf59c87ac250779a057a8f1354690d46e8e41c8dbf509107389de3d6273940890c34f12262548d83c6c919e2998e90744c38838d6c204c75389c6de69b))))))))
(br 118
(br 80
(br 100
(k 6 8 0x23e7d93744c288bf31c94957fc84379fe102fb22a4a4819ac1d5e24b21146195163689b40c557f03083a1467819034588cbf49487b90c0c7ec1d5eef)
(br 72
(k 7 11 0x95a26ff23e44dfe7d847a2c9795a547b915839f623ef72be2550efb11d4567e8fc1e3623f1541d560ef350513b907217faa43b894c4c8aa2294c1cde242899ddfe0adc6c4ac566b591565299d1f0312912999c1c94bfd164a5461714bd3543c547f91f214a606ef)
(br 65
(k 7 12 0x20e7fcccfd15e44c7fcad172115e7b8409b44dc878d9568d1167b95e458a855636448af3f1331b6372b0ce4b95e46e57217a91b1ed2aa92127e89799a4e1cc998ff90a249993f90895295fa578daf411e3f4af2725e1a51e465154a60f33459474cc456670710799a255eef)
(k 7 10 0x12f210ff4bbf47fc9c4553f3fd5241cff5ec6c47926445154a4da13677ca4548634a48777c568a1524d9df1529460a4685908adc54851fe2ac9e6b107454a54795c937ec0c958ff9ba260ee95c852a19c7d9fe8389b351569554831a522b691bf43f4d73f33a2c3eccea31fe899079d9157dabddf1d))))
(br 77
(br 99
(k 7 12 0x454454fd54c8c2d4a995c0c42646246a922a88ad5f605499e2b03959fc245035b92b1113cd2484a22715aa3c212889c56a2567f54cbc4d4f538851d531b2dd064851b4a8952622d4c97cc6dfa2d48116ac9242a91f24d5ee918a88daacb523a41aa47ba46222dc8d9d539476131f152938a97e8f916a24f514b552fb8a8a9262b584828aa43265ab52630916a06728cad521452d48c5606ef)
(br 141
(k 7 10 0x7581a425e92b5a9134ad532f0917c890922a90aeb545939244c9518952041c656a932454a44324915aa24282a99a8b53f65652d47505f22daf9909d52f1f038be438913215289592303090a24c924626f95a8811464e4b5339c57a8f)
(k 7 12 0x7cc9c245f277a8cf71122dcb5648325deb748c0c519035a9212d4a33dc5a9133be4303448f73e5033bd225708b93a0640c1c4ea97a99270eb033dd4a20e84a26819130ff234e5de751de91325468117a425de47d2b44c0cea5388a512264ad626f911229af9455095abbc3e62684af64e2d52b0ba3a877a263aa2d6a9181a3c8f9137b84a6267f24422b5f3fcae06ab)))
(br 95
(k 7 11 0xab0819c4ea20e850ea815e8448e30364a8c388673b9562428908f9d956717c884a07370a33892b90bfdde26693a068f2328490390a257a50c8197b2711d57946ef40a941d4ff2041de6e40cbeab468389d41237f9c4eb1d26648441e66757f91541d5640cad1641c459471521283a0640e562947540cdc4752b5296a1de96a8c8ea2ceaff44883a66af156f727e3f9ee225070eab799a2d06a9)
(br 74
(br 100
(k 5 9 0x11544d070ff8f881ca51b23c05135ade42ff898c746df62530346e0ea3)
(br 72
(k 7 12 0x8dc1c3fc8f2ba0efb20e7787b22cfb7f88fbed8ea30f74382884f438fb41d2f3f47c20f3b2b9be361ec25e327511b3de3222e4220c7d9de5a517f91b1df033dc46d2d3dca2fb63aa48189740cf22dc49d3f8ca42ff23d163e5032ddee07d95d1f519dc9723e36a51f68f87b6392e28c1fb2b41e668b1197ca0e5192f1b40d1eab)
(br 65
(k 7 11 0x7f08b1fe42892044991ba39021fe8dbe49d9f6ef1fe8d91b7db1c812268d9f72144abc459ee4cc615798eab1fe3f6363fcfd0a64dcf709638ab08dd04a2c71092571563adcc227ea68f6558ab0f73b4acfb63923596365190843c6cab1567d88aa7ef595b1e22a9)
(br 58
(k 7 11 0x1447b895bfd1b4b9c41f695bf52e81123849078d86526a46d097e9df07408ff3bd121de8121245a36718ea8c20e28e3e47bf50223e7723c47a2c7ba5ce2ab02ae32712663f98f2ba887d9df191f647d5628e36770c77d89fbfc14eb67db1ddf1d0772adfa638fd31e372ba088dc4cfb11b898a377d1c638ff1dd163e53f8dcae42a9)
(k 7 9 0x1163f52ea50e64592e0d62bbed8eab115a88459464231c7f88aa44592e145112428911e815792118f1154899caca931c959f72155854bfc4081fdf6af28d7c41d5f2911e2a4479c4ae2bcc735aac971d)))))
(br 82
(k 7 11 0x3fd1f44c8c9257ecac89a568a9fa464a4906464e2fd9986728232b0489a6e8b2568ccee4e123193f432a32718dbe440982204c119c306b233966561fc55d647e99d23030e23065626693a0c91206679d8518890b5196136f45ccc8ea12aaa32329095ac9caa8ca123215ac0ceaef1822331b38921424fd2127ea0ede49d0346c8da56c1ac838c650924295c0c408b52571938c6ccebd)
(k 7 13 0x424fb639c49117a20d1d608c73bd92af0f93a8459f675778779d4e216a7524641e72815e93b3ec41cef9c9123bd1a75475823e4c764883a26f91fa9ac0c0eb331acca0eb477dbbd22a31824887f2d404d1c5175b1193fcdd13998fd46636917c871256c129e13e5683a460611341e663e636819c49c8fec12064cc60c6d033a9033f91f41d2b7ea057aab))))))
(br 123
(br 95
(br 124
(k 7 10 0x20cb51fc2ac819b9fa5aa2c1d54a2248156a4c4187b4ec41c6cae16f150fea506b22d6f454087f4743fbcd56991565e83fa054a1c486a3683548f35aa6c3f84ccdd521ec8b5b8a926e7f5583a8caa92943a94aab388ad2ac55952651365b90d46c8dcdd53152768da950691)
(br 94
(k 6 8 0x1428b84c8d1b0e25583f636789c53675081558389d552225422248ba369b52c745291b435125590d1123fc9536f3)
(br 84
(k 7 12 0x911ea2466a811e62767991b4cd573541a344d8837a85f4dc88a0e2a99071529152961a09ac450d40d4a8aaac455568b9b9fc8a8419e6559a93726a834691d5344de2a8ea1b3b1231723a86bcd4a8908ba95567f8712447aa066a4d4fd26f0da089fa2f5b5248d9fe7127e86cde3a75)
(k 7 10 0x1233c4ab2622b43ac74c9adc6c3cd3222ac9508f15683f9ed561fc79a3a714954a810f65b9922ac9b798244a19aa049908b50b262a3f47f1363cd373fa054b0d1562dd4a2ac9bb193544445c6494a224d5027f10249916b7568529fc4951a23492a6e7f52aac86a362de5240a6de61fc8b08aa04fe0ff3749ab48d94545532af21a21a8b9a89aa2e2aa121a3ba959303))))
(br 77
(br 63
(k 7 11 0x88a04f14344095f4fe1a29456a044d5e6bd78c5c21288cfe46c711724b035591713288cfd8efb15a5e8a92f4a58690221aa52f5e2103031f2529e67755c4c6395206394df21c4815eaa4a59c822b31295562a58f2f8e8ab4343e5174aa2681132488a197499888a197d1340b1d5a4a4ab22e0ca4456b639f93b45c35e71f)
(br 47
(k 7 10 0xbd40c2b456c7e4616af92f62681ca445d03978f98fc6c9f8891865e1b4b515a5b15b03116294b616c8b5abce9e2dd1d46c2968a16c8b5abce3f0d15a5a8b5117a7a7e97a961a29a94ab60645d0348c52a47135ebc41d4bd45df626b030b78e95a20440cd43c69ab73ac4e9e2a45bc7450d192dd234c89aa52614085bcc494a6a813aab63ec7)
(k 7 10 0x8d9e67721ab717a4091b0e240bccb73aa5c9aa1a244a99c92f8e841a64811ac145027556899102ad2d4448ea915bb1c8f9290f38fc6cf15e8244ad2d627290b579c6df24fc455e74f142294e248a3a16a5b12a38a2de71f0b52d88eadcf34583cd6a5b16e455e68ba7c4e1a0ad14af3868ad222f378d3e066f)))
(br 125
(br 86
(k 6 10 0xda871d503350af8d8951fd571715615e3fa12819a919648b712a40abc409567f88c0c3f4a9438835b8952649a8b78ea255e23a8aa233744c8322240a548e91588a44fec7)
(k 7 11 0x15f1564c0c1228d9568d08941a066a157358eaa425e6a8baf49189115e8311a41b262a3251d192af44b1c46cc75496e559111573531d061199aa942dcc23fc452246cab1563048957af42066a2be3717029d3d5255889578995bb1e3a0fea52dd9295))
(br 137
(br 86
(k 7 12 0xa2950ca8b07c94b113c4a1459dc499064a92745abc1069945956c70f62bd0d3fc3a9331b4986f0f9379fe7716a5f45aa41264a902f931cd616a48c3494be5033d8af3fc56d4537c7c408c98698e6b45adc2044cb1c772d84caa4813d845d029522ea5102993585f21a2bf3b7ca0c30a2229522650ea4c94af10ea4cb1c2fa051618e830f14c9dd567f)
(k 7 11 0x3ccc9182458774b9371130d3fcfea50c78d83d4eb1b4b83fcf68dc743bbcd16a911d53cff3d8c73583d61a639fe8345adc1f2ff3b92eab1192dcd62ac40c34aa91b2ae3220512f9102c74188b0c2830fe530b61c5168979abc2961a9a8ab638a931e3a22a8b25caf798c70894554a77488892042a5eb0d22a44b1d0643424f0d45d1663abd92a1))
(br 143
(br 86
(k 7 13 0x4ec49c6c9da3679a2c2692aab21a1228724cab7c8b71f286bcd160fe916388b1fcc75fc43d0c4451663adc5b888c34fef34a9ac488fe2dd1b3cd16182550156a64f1de36fd2dc559fc7e8fe5ba2df21323a8f540a2d52192a196f3b1313e5fa54c6d8e83)
(k 6 9 0x8311b8caac9784ca2d5225f335586b18f3b5bc746393b1ad6a4351b52b2422d521170d5b8971527755bcc21aa514b1d358ab2370d31d0664854c54294973887754c35e6a1))
(k 6 9 0x22a2052aaf0aa3fab41c4ee4ed5e3ccfea511957848a2c60954245113cd167f56be41bc4c9567f5688aa8446e2a8d57b1c4ccf3459335590d25f159d90d1bcaf0f957b1e36a9))))))
(br 138
(br 73
(br 119
(br 129
(k 5 7 0x484ea56d3448461244813acd428cea2422da6ca148845a055b29)
(k 7 10 0x22c50cd422d5b29136518ad45bf4548815696b518ad45be426ca17e85aa6df2c714d569162b494a135751894ab55e4242a4b54dbe58f130479fcf22055e15a8115b2945863a842e3378ea06121d483116ad116917cccc4a5165148b9392915a815785aa64a92858e11e7f15a5a9172712990828d8502af7ccac2b50223c81084c766f57519370958e93556a055efb))
(br 125
(k 7 11 0x474a32bc9ba3652d5f2b0e626b272bd022bd358daa447c2b4ff375192b5784393281242409828f938c1464a926e36f915e15aaf9b8b5192a30812a55a4aabc4d89b40afe37171425285292a5490335182f93a87f236bf488888917c9943692a8f2229aa055a12b3717e4ac6c46d7e57a059303)
(br 129
(k 7 10 0x2945bab41fb2513295978ad3f8a50b54c8c143ab4529d51f2b08f2b66a0c19ba6aad7c8af2342055ab7648c90ea8f2843f8b515ec95bab653130949febe9794723c3fd7c9494a64cbe261526731e9e9b05ba656a5285bcac959298dc944696f374891b0ca8b1f2116b7949b44249ba2d6e815689b2365690d5156f2b0da1b6364d4b740d6c102a34688b5bcdd92bf)
(br 124
(k 7 10 0x3252a5b8c147c7c28cc74793645cc78f8a30815693751a2d7f232660febf23e4e24e7ea3d5f2b15a4b88b8f8ad26cfe15ac128d1e15a9910656ca55e0911128f8feb52a6a29b63c4c4456a44d4660826e874098e832328f579532a2ac89ba9a1ca8a663e08348bf51926d7f1b)
(k 7 12 0x16f0d10250b1e272911b6389b5682d63663d46571111b26e2e86844902af2549b2858ec904962e868c98da2d7e1173331c1935f9ac6e3e23e46cbe568a114256b24995fa2c1fd5a2b55e8113646d06a9099578995a95247c8f50b1c1027924639b04fe47d168d8a96388357a5656fd)))))
(br 63
(br 119
(br 82
(k 6 9 0x25642a68c115e39a05e7451334ac40a65177c94d818a68ce8ba3c40ab5f7370ad4088b48891485e70d)
(k 7 10 0xf311a3cd2ac109b18e917c87ca3c47936c74cad412ba3a3c5fa05320f360a34991e695a052aaf07dcdc8115e42536c78e828e8e91cdd0d12240afc79875195024fd4763a6df2a912331d294c8690ba9948851916948259a53747be5822468ea53551350eb29b092960cb4a29350eaf99b8874de52792127d8c110e79d85f29499502ad))
(br 125
(br 99
(k 6 9 0x4b532b51e65a9374ad1764abc4c91320d5212288a6419e7ec95aa6c4496a47511548992055e9519229a9926ac930899888f91f2691377ca65224252d15e9f91d4453596cdc9ac4c44a5502ad)
(k 7 10 0x52d2b2422bd0260c9caf899a3c0c91847b064e10260c9c4aabe5614a57a544d95a2b4a32bd2a819f85f25456d4464abc26c9540cfe074515e3b840abe2e26452a460626a889b4479323bbe4a92569f93f7ca062969fcd62e815691711764bd45b93557cac9aa569f88129b11818b6d462ead4acdc4e55e5f93656856cfdf22fd520b29928e5faa44da045fa4440ab606ab))
(br 137
(k 7 15 0x11e56b1c08d57c8456a0652f516e5292b2b4911124d92d56a066a1d45ba64812444c902ad94c0c4792215a4da04f216a8f0ad194ab31d06294ee4d8559f51e9105f56936814589b2b448994ab0c248a3c56b1ea211f2111e56a055e48c22e6e55ab4528ab3ea3d82f9)
(br 95
(k 7 11 0x121434869532345c2ad528b847a1a8b9184c8af2b5928b156a995bf423e95906ab548496971747d2b86bcc519378b91f7988b09b179184188f26c9c4d55179abe56f90a54889924481798816482952240a22ad2225bcac5295a5bb266e32440d6c3395f79a5e5bcacbe15699193211524cc444dd4a5496e8115a0ce7752952558812649aa22ab45a449b03)
(br 143
(k 7 13 0x1532b23c1638ba3cad40952ab1229a88b64c344ad1d4c8ad408b52b592c705462ead4ae2231d0d64bd41025598e6b268be2acc7418b70d6a322c9589145c352a4fd2b2acc728d364ec95c9c8b84899448ad4c9458f22465a2b4a52ad834b16145a5a2b4a5272ab60ccd1ef90b1a2d1e22ca955841a7eab7c8c94d61af3)
(br 149
(k 7 12 0x2448b12f2de07370a5192ad798c7435035ba5421aa9294af222445ea31d92ad79a0c095488ab2bd0260c5dfa45c954cca8c9c60a224092aaf7c8ad1512dc9a929352dd2b4b2bf330b512a5ad85f32779896aacad122a50915594d10288cdd5a529a4acade068f02d55163cbd3f7e9f221a40a2d277989a9925290288a54445324096a52c96069b)
(k 5 7 0x47a2d17063a2e8f91be4558a52ad221844c8d29112d9aa043493255c455b03)))))))
(br 119
(br 99
(k 6 9 0x284a3c84518f3579422b45795a3ed42f340cd4898ea26cad08d95abe0729142798a91532d143092b64c94f26f5b40abdf71d0514d932579194b5520ea9b5a8438a8cdcf645a455af9)
(br 87
(k 7 9 0x1352567dc74f90a59a9f22d446c84b22651d3e4da8f1f30d11a12a8d9a86912a8d2668e0d645a556f291423ecf32d95b40d1309cc766efb23a6b5194f12979d2c95a061ede74790935474f91e6a588d95ca66681)
(k 7 13 0x33a3e9a12239a94819a84dadcad94c0c529223e56a0818ec2415a759ac0c5a94a5b9279188f29ab799be66e3e61a0ea4c850ccd02ad24299ade528b1f2475f61f71d3287ca06bf0cab7948adafc0b6ad05b4a4d6f3a591d7d9dc51c799ae9616c81cdeb6475f66721d022dc3aa524c99c8744c4a68f0306b44e9621d219fbce1a1828d2043392240a951ea3)))
(br 99
(br 125
(k 7 10 0x106a92dc325365494f5b97c9aa320c31b232676488d28e99043ad86124636c95a8988ad326a26d25c96a456e8f1f29a89b6491b2268f568531f31b5491d26aad06d256a2c9518a926c97192a325b4b5bc7c49ca910290ade3a254508870b6f340d6e6a0615b8b790d1a8f26a46a8592af)
(k 7 10 0x25e2d527234b74784196c8b57c4c2bd1a40890c4d6e27250aa31364bd48988d0ad3dadd1e14f2fd1c5a96f2b3253703119132b74784cad4ad8f822d6e8f2be2623641c7c132b5192b7a78652d4c98fc4d36f9))
(br 129
(k 7 12 0x8f0bf64a84a30245168f5688f52852992bf518ad17ec92555f190a12951e2fd463ccc913579992812555e8d1e628caf8d8bf408af146bf528af12b8d88b28e6ebf7caa47c922102f3246b212275234819a8f35285b23e8e16a6f2fd929b09b64889a2caf4792112290b261a28c8b08badc1c4d91e5f95f2b146338c957c4e524ac57bec4795e7b099ab51e5fa2e6eb7)
(br 124
(k 7 11 0x2bc26e362555eb528c2bcb62dca9998a92dd13255468111b7d8548ca8b898b716e25cb7226a3a8c343189721d524dc6e3e22c2a636835f8632dc18ccf1347a442a447ad52e44c5f47cbf0c94654a5aa3d162544651f1351864adca91f6954655f21)
(br 134
(k 6 7 0x23679a8c79a8444d6e15f2b8389b242b779ca415954a463622c8fa6aa32bde6a515e519272324da8d422dd074885bbce42c9)
(k 7 13 0x2dc20de6898b799c1c41e6a4d85f9f6af03ed07adabcbe9bcd42fcaf7dc9c4b9469b40c5c2b483a94b745841e52b74b8f345d462571322e95a325bc1c95a2e9abed5e9505195f1d14657a66a583852abdf63ec50c1c30451a360e4ad177dc74106bf48a963645c41bcc3ed07ada264fd2b23e5191757bee6f1d2261e761234a18391f12e579475b7dcd502a9))))))))
(br 73
(br 148
(br 124
(k 6 10 0x2fc25532b70ef256464fd8da0d2aaf136264bf090a371363a6cea48ad440d1b1462dcef45ce493a068dd44a24b4af46c7ea3739408899de8b227030fd5fc6d221358dc648cbf582ad)
(br 129
(k 7 10 0x182af284899de1de9b4ad6e44d2b2fc89a6d6a75091bbd362045b9b4895fa44508a12be26778338f2ef2d53628c495474d16e1b5472306d5786d22547315fb2444d6e435de0f15ac4c78bbc89a689795f2b1125ac4c368b746cbebf9883692a5466e8f23646cda28c7ec6cb745afc4da565152b45bbe462332b44d82ad)
(k 7 11 0x6495b174845697e4dc6c2bd0290a362254d63c4c4d822c45aa2ad93c8ddf0d0bf0b73a9062bcb795a564249e1a11b1b535232858e44c99cad2308b56845ab4af78d6ddeff1317784a8bf45c344d8c92b57e4ac5c0ea64c7d36c70c75b94624e49e9e8b56bbe4622cc125c25532284955ab1c26495a6a6260abe5611e4d97f17057b0656950c95ab1e36fd)))
(br 141
(k 6 12 0x29463b24888fb3f5928721a3ed0943682304183217f9f6255fa8698f5f9a9d41f72b434ea4895a434c764a6496a1a7e8a4cb6a6a084889564ad4a9116ad43848541a39d4912b532f9)
(k 7 12 0x10d2267ebe4478ff171527ea5c45c96982f93bcd617e9122e3fca1779f31d324ad4587f96e47bf657331214adf63ec4a92e255172b7f90904ca3afb51a247d8fb23b09478fb7fa95de25c3aaa284916a5868ff2d4436567da1c5292256a641f6a3478fb7fa1a757cc9c919ea534991d5fe1d450c7491b25fa1d491c76121525aa6df2c7)))
(br 141
(br 99
(k 5 8 0x2ea0d36bd21ac90ea569922f66afb24a2b66a4bbfc32444d929b5a8755490d3d448cd55af9)
(k 7 11 0x8f2847c8bd47a941f73543aa43cd7a123190de9b528f9064a3cc735568bd4d4f9244528f39ac85521e6f92f4ff136a520e2b5f3351351f32747b256a8b1360953d5f22048d2f4f39ac8552242389d47ca447cbcc4aa1a26df2c95aa5c9c9e6648799dd2a0ff41cea79cd5524d479a949a9ea83b261a11e3bc4c5f9c4649e614a912b4f33ba55f2a3))
(br 147
(k 7 9 0x9b639e44795a6488f79a2c23aa3778f99b9353e44ac658efb2425e88123dde63823c8151bbc2052ac78ec2464a4a9a8ef1f29aa2e3a12a7f12a5aa5c2948f2de3a8b958a52a44aadc4ab1c5a92a971f22558e4749977a8df6ff08b546b622d4a14a5a88f3258e14a8f45cedde28cb51162b4a53f98e5184b9172b5ad45f30d)
(k 7 13 0xf93fc7ca0e143394acc97f85b84aadcef545e70d05f79a57079fa2c649e6435362565617b0d3e4ffa594b7da5c3a87cd2cc14fe723e4ff649074fde64eec627f393ccc97da8c648bd44dea22d2b7f889ad5f228c3e6c6b716e51b25f6c70ef434ea4354628e7e21aa5266bd9c88b28d5a4fca30a31425295b40a2ddf338e87acbc532a4b72825e9d4ad03aade8250c758f09))))))))))
(br 85
(br 129
(br 138
(br 95
(br 149
(k 7 11 0x5654513bafbb4126f942c3ecd42648b1f58a85c469e42d3558c90a225508f3b91a6b2be9aa168176cdc236b21ee7d9a879a4e2216f29444a7cd66629f1114a549420be7d14a4d48cd5f6151143357b99cafa3c4d6662a4813fc1cb776d24888a5389821265bb54a54452226450922d529450bb48a2b2992961a3b433c46424ed59222c527624c7facd7c5668aa7c2d0325)
(br 121
(k 7 12 0x13308d4c5073886094238a341fe6a818490d13346cc406b99a041ad034b9691b070e34f3edb41fd1b848f71fc938b90718b4f99d246289d3b8a5b98d529446c469e2942fa224ceb3672166290b88d3d0325)
(br 170
(k 6 9 0x484609424c8995488326502a50c2538c13a83aa4cb74c830a0c3097c9bc5c488be60c9503291264c9378b91b294b75393f4edf6f91825089b42d020819dc1c389825490b40cdd06ed)
(k 7 11 0x11643a9f1130445a4449a6a52a844466e2de7621711a7a642fa9e45e52424fb53e6a8124a8388d26a88c2c40b166e18a4c9ad0ba790753c85cddda2344cc4483bb54e9f1da53a9e3b66e1326107f9aa847c94a3f66ac118a85a6a45cfb3fa055a1f28b2929bc5c8ba1697893184a79ad3c4c62e4c6763dca79abed2363))))
(br 83
(k 7 10 0xb53041824f9791e0774cadcfe831363b45ba560e911822747f245323054a54cfb26a52b05f22444d9e422d22b521662d3e22ad0f92366a316227689ba8f353b6261dac126a88b169e4a446cd43f582ed18b1183a7c8c83ca3d8a2c256adc5ba6c949f319898484c12556f29242aca9430652ed16e62c460f0f)
(br 77
(br 137
(k 6 9 0x4bc9325eb721e3fa5ea528e5865ed508113a915b8915aca49d8b597be49092231c7f8494f7d84acfe712456b3513e10f3b9c4fe28f0f5b830a7c9dc3d5eed)
(br 167
(k 7 12 0x1e4a1244849f676a0425b0f6395e710c2638a1079a866a7d1e49aa055e3dd0f31c33893879e6af388879e6959ac95d1c339e6932fd2476833c3c4cbcc889029f6286717515dda4ae227b4bd8e22271126990be8157a54244936a8812d54a4ac2058a2053b0f0b52452a2bd02f38889f0f6912bddb25)
(k 7 10 0x91acc44b761c0c248d6622184712470f490fe254359034987bb4184889c44bd8ea10fe87a5e9113a878af276be81acc94628fe13188ada7f5a87f8489f1fca3abc1434920495949474ee5b0f76c1c33841a4b3b0834967631d2520e575f3f89a87f2d6bf2b578af20e2567120d52409fe7efb)))
(br 71
(br 137
(k 7 11 0x930fe6292642552a509351d528c8915bb545b8c5296b79996b2918a2d54a3dd6e15b4b49be484982a884ce8f070c1afcad52245095bbb43043ea12244a10ce3eb05da5ac1c53cfa849f719a3830abea7ccced262b5958518fe810fe9128499b055b35)
(br 125
(k 6 8 0x9da6a7f3049595a26e959fd22b50ad2966e0813fab6776f0ad2466a3b5834f1f253c2c93549d7e56af)
(br 149
(k 6 11 0xc11114d5524aabc1fd5e126af222c5a79f457a9e8b0be121a6ab288d3d8a2927f57a641032faca529d8c588c9457838cd449bf4c52793b2bd6eb509126a71278a7abe54a6a8d6096eed)
(k 7 10 0x304494ed424ca8ca0c5b93353e32911ee53d8a9f16e58c40cecfe18452b045c5358ba9e8162ab44256a10656c24b59d84c96b0f147b58549036da5bcd5e26aad0af88c3c458b557888a549aa2271a7bcd8a53d370599495f9dd54a78811755f4715e60a522a4b796c3ddb07))))
(br 86
(k 7 12 0x16e3fc242229ab169e2dc2f9fd332d424d8b4fa488b264b54a8c71fc878f93fccd072b04fa048b6289128511117424be813fc1c62822c594894335122f926a811f2833fbec31c9f8c840a7d8a2d50f5b87da44a10fb9aa04ff13)
(br 98
(k 7 12 0x9784f3393f4f21e43d325a8f94d4a51c69f4925e19e9e1cd4f2d61e2d53e9514a306b294840d3e232515e53e1e29e812653e4649aa7cbf131133f95e16a8d29e5aa54998783ba342fa2c2f95e957988d204222734aa26994fc1c888389033b13240964fe22c6712a6b57bec3995e0e6774c959103294464a4a51107f5b95f339b82948d6089f4cc6465898a2c45350a59a93f7ca227f1f295abdf683)
(br 80
(k 7 9 0x29e933bcd49f10f49916a50ee53cbe8786b4fbb4849da3cc79c96564ad1925735899f63f4a3cd49d1e6418834f9fe0eaf26625e40cd5118486aa232511a9a9194d5aa7d07f3ba66564648cca48cb5427e9e3b8bf35898af1fdf6c7)
(k 7 10 0x424ed2127716f19111264ed6386397caf5b84f1db3f43ca793276b1c4fad4ef2b1194f9195785496e6513f194182d526b711a5b995192f92f27c5a8b55b9db0f3bc4c14763d3cbe1118d96e24ccf2b57bec43c9f2dc20e8e87abddb07))))))))
(br 131
(br 118
(br 135
(k 6 9 0x60840d0c4d9524fd474ad642e4955493625447aa48162d3e232d16a2d41e50248db5362f42d536609dc48a556e2d448943457e8248f2813058b29)
(br 149
(k 6 10 0x4d40fd314e64dd1d3e47ca40fb29252674f8546bf293fc4c35854afe6648838b14fe1fcbf25ac598862a7c18a54d452daf9fe2711)
(k 7 11 0x8dcd45a98a2d43191a912368b96d4e4d4c527eabc5cff310be418c59b8c58988344cfe0f260d5c43cfd4f2915e84a5a15f3b15eb78a127e9153cd63614260903354b440cc4918b9331fc3054e284fe9f13629d3e116b53fa46535515e19d1e19c7f4f828cb59ac26360c13986299c5b2f9369f0454193aaf2a24e8912d51e2855e3545199d3f139482d4c58993657ca4a787f4d8409528357cb62347)))
(br 98
(br 136
(br 158
(k 7 10 0x6713a7f22cb50ce22d4e9f0992f8bf116f343ce22d4564be995c90f1329f539cc43cad27d4e9b09f40a6e1f4fb22cb53888d27cb55cabc4e916548fb1026b9b840916f30ee47c3ce21dc5aa6d7228e9f2b490c3d4f4f)
(k 7 10 0x2d45788ba8c4ca3d3c9789d2be8e29c578cf47a7897d1df6116ad15e4ec3cf399d1417e57cce5628aa6ccd4f8784c964a915953e6681022c7357a9e5f99a55e629e992d43ee9e6721e20499564be4f9cc53cfa5aabe8f2d))
(k 7 12 0x263191455bc845363290a9451cf128e99b06321cc6723c969fc609029f90cd4998fd21f3398a424648793f219e8c14842b54f5122690cce6af916a14e77469164a9721e6b74c89990856a2c5ba55e222e7727ca713599a2d8210c7f22c234e64e93245ccc4cc7f7987f4fc5d0329))
(br 83
(br 148
(k 7 11 0x21555514b5030942bda2aaa5a9740fea29649b3a90a4a89f5ac4426c593a89b22d2a43c45a456ab71060ea8b4882e9e4610f25ac44913055a4ec174c13991b1e4c12dd5c17c91318fd2d4e73f2765cd3b9f9fd3f35)
(k 7 11 0xb7294bd16ef922622d23351214654a1d66a1d57a1d49588d1c4666a4d5f2174b553e22ad25a28abd3e6320b24acb6230f07f5e8f95b88d2f4608484febda39d41fd7a5c8bd509829f182ad9a91948439a0c60ab41e66260a430f5283f9d41d4ee294b25ac3c43c4d9fcee45ab42d9163f90a1a5435aa7e233d))
(k 6 9 0x3e42b62f0925e3f95e3cd7f2128e43eb27cc640d52fa555e3cd7f1117e2fc6a9fd162b240a227f28aaac6417d135692ab799879d662f29))))
(br 96
(br 118
(br 95
(k 5 8 0x4d5294c62e4dc42d1ac590835a34852168192a7c3fc9308d33c2e432b)
(k 7 10 0xd69f3ec4f9214d52548a9c9890f968c511b359089f92a3c4787ec6d214192146c3a98a8f29d3e14342a9e1f3d1255098a7d89f1374fb150620c62a7c90a4afb16e62c4d1e65094c4c47c868e039c6dfa90cdc90947134f890d0c2165a92c4e1e7713e4d4ee21c41a7c879dd721217fa1e770ee2a52143d069f6296309eff122af98a4ce6b130d6498852358b2118a4fc3d1f2b))
(br 98
(k 7 12 0x1172114e45bf411e8b95a1f25046a7cb48fa528f742c89ccd1b2b9283b917495134f90699a36320ee5fa0c40a7e433504853e85539160e73345c2fe6690a2d1a11a6743c2fce73322627d7f17256899335fa2d03292522668329e3214e9bc644ad167d8a553c867a22c4f95aa72324acad89cce6af9)
(br 83
(k 7 9 0x5252112222d5b351fe4650a24427e32850999d63289ab66af913d4953a13f3509f9acf4479064fa1f1942af451cea4895a2450f928772b5fa4652125e9f97e8308b8cab4496ca20d7a42d19a7c3e7aa5)
(k 7 10 0x1353e91692cad1312256898c5cea4288192afc2668b96e8c8452064b295fa7484a528ca4a4d49a9848b49656121206527529420c912b5024ccb1c5d4f3acd44093f255fc2c848fb4de3211f0908f3ecac99922bf06147c4e6a17e8110b4d5025ecac5e88323cbf46a7c23cbf40a464af7))))
(br 124
(br 118
(br 149
(k 7 10 0x5ad7cc507fa8cc49996aa28a7cccaf9fc91a8cd42e45a9ddfe3144d98af74f8afd04abcd51f1b0ee4784dae471252913592950433b15030f1525b96a4d87fccc934a97e29ab562c844a848a55725f8b70a93dae49b23d6a2b21fec68d03d91e75a6ad58b11)
(k 7 11 0x9b43c6c35906478b929c8fa788f53d369122e0c598c5e9e2fc98a364b62224642a7a19314444197e53c842d4c53bc6e6e18b2118a50d372913662cc41ef4b4da9f3589a7c0b988a6e5a29e4204a8615ad045a92a1d8ab114dcb449895b794f21a18af16e16b3b4dca6270f))
(br 123
(k 7 9 0x4d5410bf9acdc96847ad66b2b1295f83a94a62afe63172622b4f3a789f18aad17ef39bc4415a48cfd4f5f862a7c2466aad9b82dd294ca83450e2488712451653cc33595c642dcc59885ba6e5227c918c894a83199589129e2dc8f5acac888a222d0248ab66b13)
(br 98
(k 7 10 0x12b2234f111a7a2c4453ea712195bec43e3333028a656e25699909032921e43c8ba06524cc4fa56999863227c5a8ff2be672b90bf43c9029089ba26a715afba89213cc53e232b99cd40e25c94f318b81e54f318c8fb12b3083fe672ba8a345389f9bc66221ff370ff998af7dcaca794f0f06b9b88d5c89d53a7e433d)
(k 7 11 0x20c7f9174dd0c4a8594a295578579f4a29fa995ccac4da6b131164c8758bafc0fd30a3e565690f50c8795a48c4d36b50bf22e9bb292a2fe8a2267dadcad99a7490a3250d4f4661e4b5354649ac455a43c912b47e8918cbfc2b56ab713e1e55a1ff734fd23359487fc848890a9f23213a4296c7f1e622ad04c57a85a1c3e7aa7))))
(br 82
(br 98
(k 7 12 0x1ee9fa34795a503254644d6322548b2064af113243ced4d4f2256711e687a6a4adda794a8959e679458ed409330a31954cc4539520ee670ee834653222d479a833a04650e28d76c8476867465322bd2a4583b51a78cfc4d5457d8677691769409194f48b1479abec9bbb55311)
(br 118
(k 7 10 0x4c41fd365382cad51f211364c6362fc9b9289b26f3d90a0c47a9e91023d5f4f1434d94f3d9094f13a3ca6e4b0f00fe79a083f9c4a1a8af440afe4a2848f136b723646c8b47ad41fc732a6a21953a53ccebf908b529e98afe232b)
(br 123
(k 7 12 0x5fcc49ac4c20c284f1acaa2a0a64b595c3486a264d54d9ba7a53cad10653cf45b97e7598c441f6af2fd0653450cd55a23ca0a9a9926afb958a72fd3548c644e97e464bf48857a849aaa28ca3c9b26a5e90b40afe5629e8f26c5e87f1349d40afde725)
(br 133
(k 7 10 0xb524a8c95a0fe8b95a0c95a9e2d5258792b3fa6c56857c95e62629ea6e4dd4f92bccad8492b24219e56832625061a20d5243503370679594f7989d40c9532bf27e7f8fe0ff1917aff2fd062fd221fc8b5687b2622764a90d0e1ea7)
(k 6 10 0x88cac92a4253622f324a2fe428c83bc443bc8426a755ec668e24a7e9dd19879114655a2d47f4844857e830794856f0f0f2ad22c26c98a43438783fc650f1432141af67aa7)))))
(br 61
(br 152
(br 118
(k 6 10 0x121a797c7f0fe8f11e2e55e831369111762a161dc5c902c520e6e0f2a704896a3d8ba8e9ba189b316269f113254b920cc54f90b9f90b31499a1662c469f2b)
(k 7 11 0xb913e8304cd0d3ea785e96a71212b9494fe9b00eab547cd51a4653242c3f8ad30cd50244c4892a2dd5afb1477da9e9b88bdc568754456a27d72445321fc8327c9ec3d7aa70618ca4226426e4a99a2e819485a906959e68d24a90a066a2e4992542489f2b48330a048ba9e3ce665aaa622c5))
(br 166
(br 83
(k 5 8 0x16aff1cc7f20c4f5424858a4456a9f12a4f49b5e93d0f29b5ac3c4c887a9e8996c7f22e22ad)
(br 98
(k 6 10 0x899c453d2b44d1af11da27c834ad521d49f19ca793eed3fd332113a0b57fcad2a2d4254ce2ccac83121308a29f0b2ad4c89ba274714f4d91e41cad5311)
(br 118
(k 7 10 0x20cfb0e2770713b8a92dd0b88cac27d0620d5ea10ee51df64f66e226a9a79353f4879eea3ade568f10f4ec1e4a1246534789827caf90d1c4465a92c3e8621e48cb46395f2112242e1f25a78546269f06742e434f22292c3e569b)
(k 7 11 0x4652b297130bd30a6c1f644656b74a889add5b3313a213194952b4184e8fe57c844192b2953c4c96b2b21e578ff254dc2c88a3292911464839b9250e2418a7a6e4a2452b1995895c64465634a89556c45f62a495ad49116e95030ad55e3fa6c5bab626f7))))
(k 7 12 0x2670b3dc88b143f63658e22ed1ee20511628fd445da22c9d3dc2d622c5222859faed3bcac92878c5c5a9d54f4a4445325acae1621a92a332b7b88ba04a7cd492a9e2e49529ea95ac458a9b056c45ee29eb195b1162853d6362c45dafb23241850cf48598b114654f0ed4a5421fcb588d0d3e1db4f878595454d4b5309e329094a5a9ad0cfe0beb545c455aa7)))
(br 118
(k 6 10 0x908ce47d3c2168d2657e9f84aabc8fa3a0c42d720cf4f4a88f5acac5796a3088d3f50b3c89b3f50b216c54087512b432d463a425ab14fd0b6909377ec2d329f11e4fe562ae9f4d93522e9b42e9e91)
(br 98
(k 6 10 0x12145c2fcce5bc2c3c8e222d2540cd417ef343d1a5c879104a396e314c9174dc92afd1340ca44692a254e22322169b30a553244d4f2fcaf25a9922ca388b1e7379992585985024cd4f2d49f43d5311)
(k 7 10 0x5fa449296a26d19136fd2d52a990fe4596e1fb2b24a8ba6d5e5141225d8bcd479c957e8107f184995c909464ad1413e9162dd332b41887abc2057a7f07f849654c9d41d6832b048bcc673ad3d362b445a444093524b292e92526e92954798ce4956e65b29fc99a2e3cc67a79d57f0b15a488b52445c96a9f4684fc94954c85d27d7a2e44d6222b652b511ebd0fe4896a39adceaa7)))))))))
(br 121
(br 98
(br 124
(br 135
(k 7 11 0x27aa6c7c8b828a05331d14f27d821e44e54f609f51740ca45b8c70739497da0a043b98eb73e8f73d53d11fb5c743ba4c3b98eb70eea54c8b185b1fe869b8bcc40f7a7a6d07988952a48a9f4a0a7a992d63f11)
(br 123
(k 6 10 0x2e452831efb3140c7445c608e2255034f2d6562647f2d63f1526e1419f9fc4784694cef3329e4dad63f1123a456569c94145e6222c1868288ad66b13)
(k 7 11 0x9998f312664ce631d13e126af27e8a11f9ad056a25f3524d8f1313311f89ad66a8e93716b5b26f33a2c441fdf61032b44c4acff17256fb2d55e45c256bf4fe8afb222b58d840c5c8dbec97c4d8e1fc41abc5bd16107613fc7c4fcee13c5f458275025f6391f26b3f57cfe11ac1106812567aa9e7157bee6715)))
(br 99
(k 6 11 0x11309984cafdef310612657e7dcfe227b10288888a3445d2588a0453e22995f89926606722d61a7a366a8117e9f88d2555e4ac4692b33a7c45f6252992529a9352fa062715)
(br 139
(k 7 11 0x3ec27e78c1cbe17d0747894a0440bc5113fccc2948d608a5988a98889b1397d9fc2728f8397f33408a5444858fe8178abc26caf2fe2244488ad5f71b1821313051b350fe1fe6a818a91307f3892b154954a22b1f07f1eca540952bf14b1388bdc2548122215e5f40c542a66288a95370f)
(k 7 11 0x11f23cb588c6c5285b2d62af716a2d53383888bed4aaf1ee8a81831d7bc2d0711694c550215f1516b1b8890712b57c2c5ac54216b998a2a6096b1b182f79aa7c1161dd2b9992b7da94133578fefb40cd62a21689a0e8b1ee41c52c3e7e992668dbee3a15e45ccc5aa66f716b1b133579332d6372b11d1f7452d63641e1e96895a0e1cd7f330ee2648b3892b4f15e1445d3fbeca7936b58acfe22a9))))
(br 123
(br 95
(k 7 12 0x1c48a4cc745ec949aa4a8bc2448c3445d024f8a79d5522448d2658f111374961a17a4ecfc2857b2584822a22849c427503258ba944762e26b1784b0423e95a45524d58e84840c34c79284fcfea910248cd4639222a48660d243f9022631111b35639c42358e29503258bc544d68288a2a29426e3f11455324444991a1d5035508125b1138c544f53138a962ef9)
(br 77
(k 7 10 0x5a95e9516aa91115aa7c5e85e9031757947898929fc5e8feaf236b5959ec5e8952a4bd3e8bd0ea88aa56a9710f44e124c838af56aa521e898910ef0fa793f0a5a8cad320fe7122a2234f4aabc48ae62e25a94c5c4452a5cc7c2e61a8acac27e6a95c4d6af9)
(br 71
(k 6 10 0x2f4b521a44df24350914b135e9fc9996a0972951595ad4e221a8aabc528ee4597b133fcd42d5f20b59a8a5a8c4cfe088a6b4f44d6af93082275195ad62aa9116116a58985aa943594b1345656b7)
(k 7 11 0x29e951722d52a8d1fc4aadc27e6a16a8d8596e27cc75085ea5c4ad1a9f5c84096cb72229a9174098e7f56c4c456a24549f53e6a858c10d554ae63e08d4b9f2b9514c713154c3c8a9823055a7f899dc2a53e3f88aaa50d0e626b3343be63e294f916f1512522d3357c2e5614b0d256a91523fa7c4d682f91f2c71f252a2e2683))))
(br 133
(br 63
(k 7 11 0xa508aa04bf13102fb21a9093e5488b97d030714a20e6a4f952c11073c5099a90225689a2d4abd1024fa1aad1078b8a92f47da05159581324e97d02af212bd9f82d49fa1c85172f61e9b08aa72af26f332964962a9fc350220c9fa2e9bc2445eb7155493349499bc44de2e56d379fc257abf)
(br 78
(k 7 11 0x4551d13f0af4acce2b2b115305261ea60ca44b9831d09b2fe531540840afd4b1724a22f3d4752584af4296729f828d029fca62a22a52b5c52afe370d1822f8a95789597c3ba5c2f84097d5f074a8958a53293383abdae25c8fc3c5e95225c5f40abd360812f87152abd7f21)
(k 7 12 0x1dc7da544a936788c12d6371f0bd2552e5f252a089705c8e4d641a8c4c5af1b9a90928c5c93556936b588a7c0718ad3d46bf242262bd16a0bf09a1c844b94b174dc3c4545785f4b857afe2a15ebf60c5d022b5162669586acae42af04d9af1729eaf8814443ecbf21abcad5f15242223151332195a952a1064ad36af43d5293)))
(br 78
(br 138
(k 7 12 0x304a11f23ec9963afc0909025f7da26c75091127c7dbe4389f224aa7c4499a04bec75fa348992a1026aa85064cd216b8871fc266fb4acfe7111199a0d7ea906aaa495a2e4982ec5cfe8157a6c4cdf213248be431cbe81569364cd7e47447d2b3ac44f912e2fa052ab7)
(k 7 10 0x44d0721ead2fc31d425fa342062e205f29b0f989a0e20e9587adc22345839e2294c1136f98d8608957c9f49987c7c254bd578f9638c720484a0ebd18e7cab46094a6397abf3f8638815ea845298e5eafd1a3d49518e57a0c8390784b5c6090952afd522b4bf02fc452183a556f33))
(br 73
(br 138
(k 7 13 0x4c982f90e2888b6abd3629e87a3e95a66f95b86b95b3342456bec388fe5198257c5e6a8115a6ba2c8b921446565a82047195abe6a26a1034f8b91b4d656af4d83e4a3c862614499a0499a975f95abc7cc3d6e9521e0a291e66a7bed5e50895a4299906af6b83fad43d54f8b91b4ce56af4783ee562562eaf4daa41dcfe57935286261c4a12644254238a357ec7)
(k 6 11 0x172f91637cc444c6228685a8ea4dd04899364ccfb22cb5a4cd44cca33b917517cc6c8685493ca19ddf30f1178da1e35d2e6094326c519166395f1322645d371b2b62469e0ef4f5bc3df329))
(br 137
(k 5 6 0x45c842de530d25697be4284ada5cd4a8a6a4bd5ac7)
(k 7 13 0x54ccd632568b9165f116b5099cd60e15226b4b40c1e2e1334b26681266a995abc41e6a5284588105f40d642fc266b07102fb5791126457d3551c812fbed8ea118e3edf241d1fa490622cc741c45c7cbead13e256a91f695a055e9b1093ec57c5d334082b7112b7359fbec56d5e2b68126c5c7d91110e714c6b65351104d40cd69241ccd524acfb2667da44425354451a40a84a891154497a676d57a658ebf)))))))
(br 137
(br 99
(br 103
(k 7 13 0x9b2b4568815094c949196aa6a7d0815693550c24629192b4a111a40b14569294451d0fb35509dc833388884fa066b6b2981f4712064a4ca6c4d4fa92932778dbdc9aa2e23745222754553222a81123355691703de6b41409f429a2a20d2688a658af918a2b4a629e53ec73551cce2229acce865051113650922284912055b354dc254ad3b8474ab35123254dd1e36fb)
(br 124
(k 7 13 0x8d8992d61e9313a3d5358d8992d49d87c7c7d96a4cc5440a2243d4f16b1f5b8b59abdc2063e878f599a2a122409fc2d66a9b0d6b77bab48e88fa7c40c3c879c4be43c9d234813589f1522427bbfd114cc642668d3888b40bd5063dc2d6830f0f23a847e367b9d47d9aa22a910f5b91d88a6423f1b3dca6814d84d4f251444a089f28845c6d152fa055ac5)
(k 6 11 0x2dc4cab49b4e91d4d5114846b1414091b88bd44d5fe47642fb11a40a22f162a5c508c5408d5132499022556f29474254a18496b357b862c7426cad8f91d57cd5f715)))
(br 123
(br 124
(br 154
(k 7 11 0x33c304fa2996ac50c1244fa5aa3c5498248c64409225aa6c9996a45ab423d8a6095a18aed3f845a5445b143eb068a29e6287510a3a9847d60a3cad9983086198cacad5a8ec768ed22c9b2b4fe16e830fa549551f5828f2b66626c8f2b56a55)
(br 140
(k 5 8 0x12b1db3111d62a2b3723b330b74c8a760895dac95d3c88cccb22f48f29c88b150a29e4ccad3745)
(br 98
(k 6 9 0x52cac5285b40a6c26d3e22ea6a7ccf95bb4515369b95b1127295c5445cad2932b6088b91aa52dcabbb6625153128a45cce231d)
(k 7 12 0x505394c4246523b6629b15d988a725252569768c2958ea2a23a98ae41de66835491d0ce489032914576cc5375f2629592b4d85b2444d95a45e567f048a4e52294ff95ad61a26e94a56b58a87f29e4da44a5a629ba7c4788f3f8b5245361fc3fb3e628acaddb5101f51e4d95b4b948a096b4b14b48bb6620ca8329e32d144a8cb1d2b6661fd4f3fe56b7))))
(br 94
(k 6 9 0xf111e3fa1e7126a5b9da3a89529c538fab97883fa6c8f40a5c3b8771c54e0ef0f1fd362d5170759aa04a947942a508bc750f27d4e0ea8b95f3316e8cc3c8c8a71f66a5b1524d4fa465358b9fd1ec1)
(br 134
(k 7 10 0xb705140cd42dd2250b548793e3aa5242c45ade3a0ea9112a819a85acd52d0b59aa5b6988a5c41895a64a714e29d228b5b9414453529c1d4ee9b5aa944d82d94a8ea229b4d68a15133ae48f3f8a0aa61ecf)
(br 139
(k 7 10 0x3b4a890276ced330a927d5e4d456c4448bb56b4d0af3d933244a61233515b110e248bb44cd8a8147a5c3f95e2d4c547a943b51e31447cd49abb53e1339aa3d02c11020ee671528f3f86b26c8f48894a3e66cf)
(br 149
(br 84
(k 6 8 0x25c25ca0a94cf76c644c9aa545db150fe19f338c83bcce171d08f45915769221dc305da8f9996b35)
(k 7 12 0xad2e9fe51d369907fc94b594a345a8b920cfe4dbb426d3276c644ca3a305fe15794c944dd0502305db0b1fe9892524a81a087fa64c128250616818e8992628110a4751ac176b14a0a4a4c5416282358aed6085798b155acd45b93e205352dd5e11ec5091235fe87adcf61d43fce278a344d4fa8108f1ddfe5a838c661e54cb948bb52e2bc2d9228b1fe87bb54a09b8dabc4ca6687b159e95))
(k 6 10 0x20c7726c8c9ea8f12e18a53678c1418ee294c119e60c751f33244b503fb3d421ec3b68acf4d86795a7aa058a2343fc243b9eaed10a48a9d820ee494c21a6227b25d6a9f))))))
(br 135
(br 124
(br 118
(k 6 9 0x304a4caca6ccca0c64304ee306771d0c50a76095f4f18a579cc3b95eb59dc845a857a7c48ad4409236d4d91525473122b55ba3248490a044fb058b29)
(k 7 11 0x23b432dd190ee8ca747f96e2dd4e2d42bc734dadca2c6527291322dd4e4e48d93b41868a0c85eb1f1524d9ea152a1d061a21a60d0d1949b3c26d0229d824856a4ad29264b5129958c13bccca75bc5499a52126a916e6327e623fd4129c54ad44acaa235194e8a51ea95a4e36999083fc9331d3c9f6094122a19e9b3d6827d24226cf5a0a6502c5))
(br 94
(k 6 10 0x1de670924a2de127a8f58f8ff16f0794a9c8480eb414da05214b854e83090ee95c854a4a60e23c5ba9d82ed)
(br 134
(k 3 4 0x129295151aacf)
(k 7 16 0x1eacf4545a93f2922a25653190f5a0878a5478a0652c524a8aa52183254a58a276a0a54a98cbb414e5326cf541c3b546774ac768ef6d5b90762883ca45bc547f92983b142bd4a4bbb69e1db431db1920ec5399293b56a3d51f33d151826784556a609de7612e60a4ccf95bb5523044dca5150a794826d03417ab3c8e88d1ea99a392950502305fec522a3152e2869b3159e2a4c560bb53f21))))
(br 141
(br 98
(br 124
(k 7 12 0x4748ea2c4c63a4746311e57cac506228b9987f99f2ba291d15e67cae436515e7f88b8e816666af959cca089ac7e4247c81116a50fb33cb7a2eaa2b6823055146cd667390993582166eed6793722d4e1da6b29eae264a714e67a6b4123246a82ed90a7c22d5a0934a8b2af0ce499528f9593148456d1f9a9db4126a8fc453eb5)
(k 6 9 0x4ccb50ed839ea5aa7c0cea5266977f888bd4ff54907182ff1db574f8ff2a4a09e288a7d6b2b1354760e09f353b51d20e579fe67cad5230476bd48ec1d1629cf508b94c1d3f21))
(br 103
(k 6 11 0xa34844dd414d6429f2664891d90bec26651aa451a7e6a2051d12a4fcd643074349595a26a76cac4d454936edaf8a99ba7e8a13276cac53865255da9f9091120e8c936ed4889f13e8f2b546f9)
(br 118
(br 124
(k 6 10 0x5192f355c89153bfc5192250454af6ca8f12a24d1a1724acd49b8eabc4d8635391e135ad95249a3e56b528a98a6a4d5464648d26cd650d358f87d50d4e9f)
(k 7 11 0x9b3d4b515f1516a4795f07041abc8f99946c11ea0a330d1c5a9aca783877425073d5829f1225a8c17a929253514d460bd53e12697252b5305ff2b054ad54a4d4a91527aa7d83211fe478ff1468f26651a42af418464a94bbfe564d4ff11e57c1dae41c54b053ebd))
(k 7 12 0x4d43ba949726ac14a49aa1b150b97f823666835789b15a48cd56a16a41936af8a823d6b3909b5aab63ef91527c93e3e499bfc52c7c9727d7a4cca513394c1c4dbe47cc555e9d17a0e28c93df28f9fe1f29b4f82d4ee4bd1f3fcc6f90f13065e35e3e7faf52e3e4bd09f7c97b191079991f4a49f266bd1192393e5295a48be58227cad20e9120e715acd516a7))))
(br 153
(br 124
(br 138
(k 6 10 0x7f3144889ace4b53f9e42b4d75ba74488768ff5f4bd1f5b82c9072162a2c3b51e6284d503614192b465aeaf0a9af8959f66a8c919538634ac2c88d2948141a2d8a4d55ac1)
(k 7 11 0xd725ced33c7f03a97d2ec50ed1fe5625daf5111d62a74478ed2e49aa9c8ea56c54b8774ac4ad8a539cc9ace4fec109347d6e4acb54784993ab76b8f5182489af355388f4aca7c748362a2c16e9aa54c58e8ed2aaf510ac5155b3cd5064d5aeaf))
(br 94
(k 6 10 0x2860e83045983217f9d47aa0e0eac14b8f54d49a9824d54a831357fc74d745a9c204b74b87f5092d42483955494f560c8517539ae9d1214781fcef21418ff958a541caf25daeed)
(br 84
(k 7 11 0x14d839db0b15e585f612a62a5c62a3ccf1427f040985066babe0f350182773f99eb93a90733dae09d83b5e2f090777f91e848ff1da8f6099e20ec54249aa3a1eb2b76b04fe47ccf27447b050918a6087735d3aff4b8b71daa135c9a8c12d5da8f1073f91ec54587fcac988ed608fb8a8fb5289d83a0c83b5d5f21)
(k 7 13 0x8f33c4d60eaf0c54bbc41d47fb5cee678c5256b71f63b656275093a8ed48d3c731dab54b839cac52a0cd75792b07f479152950753a4453b5c294ed418ed6babc245da4748323e914a852a454e14e6aa95aeb7065768a50fb352749323a95bb54226aa51357fc754ec1083475f6305ea83b1517211ae19e9119ed7838c133dea116204fead057bb60e67b5e12294b514a88b148894a9511e62a05e317))))
(br 87
(br 165
(k 7 11 0xa91f26320e788a919e3e50762a0673171f27899e3e4f16283e96af98acac7c862a062e2644aa42ed1f24d616769e31722e3a1363fc5490b3c7c9073e64278b16565908d7699e2430785890bb484a42cf5089abb57221241e42cf1f2848f933e42ed4d8609fe26df283c8460a0ef162a7c7ca2a85909103213e59e0cb0911796c1ddad7)
(br 177
(k 7 13 0x932570b13e4596a204b58bb141ae41842a2e674da4df217c459f68335ca6a629b8588d26a8e87d2369a974c47d91ac11f6a510620652f96287ca6c3d68e830f93f8c14c6169f1f2d776917132f513613650a7deaed0ce41bed9f2109b53e6a13240ca494bb5ea1171d2429bcd5f6204592a290cd42d66ac535c4f8992d656264b597a6df315)
(k 7 12 0x12e9d1172644dad6570b2222728127e2ec520e7c92626cd71aea508b42b044d9174ec1e163e45493141d029b11a40982116818394a7c9658a26c4dc747cb5ddb212424b531242d776c245a9ea42cfb3b4475f635dda590fb3b5524fa6e4286840a3c950c5408d776965f315)))
(br 81
(k 7 12 0x24cf12123044fc1e430b09727d2a3051e6b85c9829f84bb43051e4fa1a1fc8f7cc546087f91e937ca3e14a770ee3f93f07858ff27ca103baddfed7768a16791f0a927e6acf09aae53e33daeed8491f0ff3b8ad3f9073053f0b788770fe6793f070b5839eb214345abe62b4b)
(k 7 11 0x3d40fea916a9f83cd50d26a459327696af90fe8f8c54f829e6b150fe22d3f0b8384fb14ed24c8ac7c31532cf7c86294e7f08b62a3c45d229cc7c4cb3dea1729347c4a9730b0c145a9c1ad2a53bb42165f4fb15ff21115ab8fe5aa4235c5ca7ddb09))))))))
(br 125
(br 99
(br 103
(k 7 11 0x45c1c4ad26a495da914dc6c8ba3a0e22058a5090c26dda26ca125623639089158caf122928913885f29a6e37431224448cc752a1d44452b1d629372555b330993a91f3dd1548899c758a4448a89b88a32911fa486864451999c752a73133a3a6a4cdda13250d6450d1c8106720543358485319c8e9f2a3902204ad9a8f7338a91931473142af50c4d6122044a9425590d8e2283)
(br 138
(k 7 12 0x8f81c63e9b8d8912fc9515e5f85f4abb44d4f94448133b14e651c8d876a6c73a3c7c3de36af41d4c0f6a9888bf2b47b3f84667eafa9e5f23aaf05f2bd321d552bf7694f2bcad5b92115a9a89ad6cbf8ea044fcbf2bd4f958832563a56c458b332225b8af0713aafddaa3)
(k 7 12 0x3fc4a95b115349709cbd63699be45f92a4188ca22bf99bdc2371f4b850cfe7bc5c1fa5fb1c7c122838fc6e622c71f46df2106fd11f41c6d331339f9fe7b23e2454653c8ec7cff99a5d2a2641d62e95a667b3e57eed0889fe99909119989aa8290bfd170ff4c85920ddb192564188356c467e22245cea8ec849f85698c5694dff1b4b83fe668fa0c9c9338e8b1c7caf2caff41c6df2c5)))
(br 123
(br 94
(k 5 8 0xe699c6425ca5495fa0733895caf4ce332b2329a8a57e840a5c538e6a5306671d)
(br 84
(k 7 13 0xbf26acf1728ea567f12a47cbf33cce254eafd23a475355fa44315fa1ccb51823b58afd958cf1dc1cdfabf3a88f2fd23532925c9414a88bc740e2c1479364a9732b33867ae49b3a89b48a4c2fe6a4444a9194791b5fcd52242c294cf9ac66562e42951e3892b358eccc2be2a3154a0a0abe32a52323163ac115f15958c52221dac57e9dc18315b19fe7e83)
(k 7 9 0x2952567c2c1c4914b88f2bd4a18441abd9f1919e2bce616f1f23ccf2bd062bccf49c542fd4e2469233d2a3050b272a0bf5022e448a56c618a812d4355115f9024aa44388eda48ed5052a1733940bf6a717)))
(br 141
(br 94
(k 6 7 0x484a31fe3fd425fccc304e609e7f9cd0617e7f9ce3aa72324cc9aa8c9abf4519fb474186725c33a3c254e6338b94bbfe56ed)
(br 124
(br 98
(k 7 11 0x9bc5495a6ea1c748aa233503bcde3a17e579ac5f95e7fa4c2bc6749acacf9594130673451635390e474be26aff2b44adff1d4e52e3fc9c9d49f9fe8319e1ddff1d3985305395c7423453959557aa328357ccc1fe76acb45959459c9435563b210679aa422bcff2b622b5)
(br 118
(k 6 10 0x8f1364a817c6199aa51926d06af15e4752e23f2b474e6475462a48d26d3509b679cd22b9015c9333a5433ae6562a417d5231ae4a723c8fa6d22b5)
(k 7 11 0x8b1cc318e645bfc57a742e4ad999225196a1224e93949d45ea2b445a445a89156a72939ac7c578a35f88b17e735389cc7c9a936bf26a4dabd271505952f4324c96205114d6c64d80cf354652a4da4d5e2fc9b111a18b92566b1d1724d945455355fa44e6cf)))
(br 84
(br 103
(k 7 11 0x76c841f4810e29333a8a44488abe663b45298b1190cac5f8b9bb87eb14b926abfb18974d9d41dc7549957398972bc3987157cd6662547545dfa2fc950af9b92a5590c7458cce41c76a6ce623a13f3aae4719a9cd7e91)
(k 7 11 0x13925ca53049a91e4748ebf55f15088a3b3357888a3b335fa743fc914a8a324d1e25a9ca3b074fd7225c7fa3d820aa985073309b8e9069357bb49f890a9490bb6721163049e7707139afc26e3e7fa5caf0e6484fd2d452d8e3e485154999e56304289173f21c909fa671da52abd0615e93060abd2757083578a54566b332c2a0bf43052699c863ac5))
(br 74
(k 7 10 0x9fa0e4bbb490ac64b92139b3c26a26e3a938a9da45c2948db2838a426749cad9eaf02bd4a679fb4109733c8aabe671195847d4a76a232b0931cd9f1d90b1415aa7454c588890a5c479fe672b247cff28a45dab5)
(k 7 12 0x57a4c28d1e1369357bb415ec149b149a98a569639093526d227eb3c678cf5f94e24c5aa9ccf9a8b1a9c4794eed28226abf48b3dfa47452903412d58a2fc5fa4c20e52a466a888bf4f63aa714e509635fb3c244715a9821068eb054253bb44d4ed9ca56304cfb18c108d38932cf8eb16428b)))))
(br 153
(br 144
(br 142
(k 7 10 0x714e982c52e45089d3058a1d4c55caa412a777f97ea317a315723fd2a970ca2e429a549ea0ece1155bcdcff95abcaa98a16e7fd552b1ff4f4a87fd542dede7fcf45baaa98afd4e2543b51e4aaa4fd22a4f54e4aadc418f65bb166e8b)
(br 72
(k 6 10 0xb91da509725faa40c5da51a544554a24cff2ddf21fc9529a4c51f466767fa3dda2beff16b63888a70a7b0a9e41dfeb71023aafe6a8b)
(k 7 11 0xff16e7fbe44aa16255feed17e1537aa9e8b628c55c862bfc8b1ccaf4ac446792a5f91e314954b844573633f937254b92fce618a2d67a96c444ad35fe2a49d1f2c11821c58a5257e3054e8b9c9d43fca55387ea94ed6098a3fd6e23c7693aff5189ad8d3b3fc2658a609727fbe43e4a5aea62a93f854916a52f48ca0ef928241e6a810ed4d5523b440b15173917aa09073fdf2314ff102f588cad5e83)))
(br 124
(k 6 9 0x5b95a16445ab457a0d8a8108b1fd1f17d4f5ba444884ac74835796353caf5b88313a53d162355f1d628b73147f56c441fd6e2bc9d9febe8c845add4e56841abc7f1ec57add8ac1)
(k 7 13 0x4d48fbf45a8cf314a639a5c4748896488cd62aaf0a0a94d5083a0bb6328884458a832462a445194745097e6292a146bf3a8c52bd060fe8f4fc2051e8b08145afd23159a8579831d1da4de3a2fc4347c59888819a848a22954b93520c888b78ecdcfe47450862a0d03350952c9071157c5656a914629ce6424518e657c6506958a72763abd)))
(br 159
(br 81
(k 6 9 0x4451923e2942b4759ac5dfa0eab9254304a5b1a0e430b1524092a3e48128e268e2752457e204953e55b151525c8408e339254b93a8b94891548506ed)
(br 65
(k 6 11 0x3144883f90a9c31642cf07f8a8a73042a54a40b16420c585c8519455fb630ed7e8ed2aa14a6717a7bb19353b4a5a195383c2c285164ab3e421527cce4679fa3fd8e2aaf)
(k 7 10 0x1392b4b52441d5525ebf431673210a78a876902c514e76a4643630fd5f8912b54e8b121858223515cc859e204a789ac2ec721628ed2224ab3d5f4317e768b9678fd3e446871529da3b53550503216288cbb4c51da254ce1da95a1c2c529dafd45656314a72545f92a3054e8b3a82fe6a88b3c9ac2c4abb44d616255dafd14e4d57e29cbfa9c552273)))
(br 87
(br 177
(k 7 10 0xc595c74475da6291d67c5c8ea561fd0607f41cdc4dc958ec5dda256950e25c852cad2a5928630462a965683859170f68b8734a9171d4ac95a168367c844444a9171d106f90cf45cd66e2043f52a2fd471d8b8678a93fa0e5715)
(k 7 10 0x4851522a22b353b462a2e423b44991551a062e3b4c52a68bc55f3390c5609f26787699f21456ce24d163f51512a40a43430958aa8e2f1d07cc852667825ca54a8a52c9cc8894a830c539906fd858832163f895499ce2b2b))
(k 5 6 0xa53045c92a7fc842fe2eed17e23cbf908ad23df217d9aafe2f15)))))))
(br 133
(br 94
(br 81
(k 6 11 0x2942e4ea9ca3a6b13f848a58fa0c7f8ff4184a5fa78a42ff106af27d2a45c8dbb573070c25b902485da13e40c5c41ccced838851da8112176a0d4abf)
(br 65
(k 7 15 0x12123e8397efd0ed9092b2fdfb6308b3f907909fa276122872176abc8394a6093f0769dd3d8f93d7f95e5fa949eb0454d170790827e629fc24a714a0ca9f2bd822844fcc60eed7ec6c7f883bfcbf4586120e9d57852d0c3098252adc2865226aaabfe43073fccc274f66090952827a4fa1a954e2c72b11f465250fe58ccf2ba0833c7d3d4ac5a4e74390a9495b05db0f)
(br 153
(k 6 10 0x3aa543d92eb90eb0716e528a1cfdfe2865ba8f3f20e2871d9fa42ff3a8b70789cd4a0e71d7fd0e1ea714a959073dc14d2b83a2ceabf0af83829a2d4a254a72e52ed7)
(br 161
(k 7 9 0x952e40e67fb04ea6ba9c2747ea42ed4d8ed5f9aeaf1366ba8a908bf45c4a973092d4ea136672bc4c60e60a7c8395ed776831bfc4767e4f9fe7353c6c1d52a3b57229497274ed6b8812945b902424b5529d49d14aed4d87908742b047fa5c46531304fe4b98c3c54a3c52e14af1989cd4f0f)
(k 7 10 0x5ccac1fced38857a052a45c95bb5729b21e4ba62d72427b9294c61e14a60c6e3e25daea721e13f1b1db0f8f81d5025ca5ca54d93f47c60a7d0f53876a5dae30453a5c4b9741829f8d9ee1e297305073acd419cbf4e8c125cea8103c944814b982262fd83bb4c753)))))
(br 134
(br 123
(k 5 7 0x29cbf136539cc2fd4a15a48afe2a931258a84087f3b94ebf529573f59e83)
(br 141
(k 6 9 0x28c539ae974545fa9450e4251847d36569af35295facf12290902245216a8a317250922a72d66a22c51c5ca72d54b07)
(k 7 12 0x287074548f8a77f9aefd0fd2963e2e43f93e7fd2e0e41ca7a4b155fa8c286992d54b8382659e9b2fc8ba421cc8395c1de209b20cd740b3c6ba95fa1846b9c44f906a10a320cd722e9b58d4b94a6a818aabc22d225a8b52a74f3fe424851f16b4316b631724a84aa05365f906af107a990741a2de220cad1638bcd495d042d5fe3a94140ca5fa16b070819aa531526aa088117e7594bf5473f)))
(br 84
(br 65
(br 118
(k 7 10 0x99c642fe3a4f63646d158ccdc8e93b8ac1c305114661e84862b05fb1f1073063a8c857c1c5793ec18d97317f19237378acd42dc8a9fe66222a5454c1878fd4cc5f8bf3396ea523ac1455ef2b25618b3923e959cd4a35d2b8a94318b1f4ad8321)
(k 7 10 0x8ea6afd2568fa0f2121e1fac59f90790a64296424d52b7b85fcfc9fc6d211323150222d4b2b7ed04a19ee1ef1d9b9110e715838ff35c7fc1e4216e7f1cc5bbdc103113e8c2af1ee52a0eff958ff35c6094a628a322cea4adeebf1fe14a3ace4ff079accc5f9263fcea50d373f89ea333747c3f93abf9f8d747e4309))
(br 107
(k 6 9 0xa19da87907454750fa4a972cf8d98c9aa62678cf9b876abd2a20eed33d72731163985799e734a90725ccf5cccc4b84bae61e2e43ca548a9c55e93)
(br 95
(k 5 10 0xaf3dc908fd8dd0c14e3a4762e45488c1e560fe3aa34915cccc11d4cd1b8ba7e759b8e23b572a3)
(br 77
(k 6 10 0x27e95abc2bc718d857bf48bc3c3b498c5c4eabcbf1ba190f2bd275b2367b888a42ed8785052187bb56a26490bb49357a541d63a6a96a4747584883ce441e37354addab9)
(k 7 11 0x952e4e633b3c5088e9db1b5ca7c5788b9324aabe42272284952e63b172724fbb6362e48b1fa4ac9f90abc9a9db1ba98578e6950ed9ca56b99997c2871b3dc95c3c7bcdd8a47c7bcac9082958a6795c3c5b9ee754a8a1a5ca30ac9db1d8dc1c4449fbb61e7bcad7277)))))
(br 79
(br 81
(k 6 9 0x810485173b502af83a541acc18f8b51825ac85173b60eb91e284a2a7688d49483982b9908910eac12e66abf)
(br 65
(k 6 10 0x3f52513292c3c92862a04ff4cbdc3f862a05fa8b1ee87bb44558a609161db45578cf305637b82b67e8b3dcaf7e8b9304ff3511b628c53b5823f84d4ed60c6d1622cb19ecd707b305db4341d5f21)
(br 57
(br 161
(k 6 9 0x92a2276c3c7a9fa3d43abf50241c8dcc453b05db1715e2e49fabdfa1ae4fd4f3133c539da4c56b070912154ec18dcd48e8816295e222951115aae4a78384d94e7b305db21)
(k 7 10 0xb94ac102c533d2a22f3133d729b095abd2a5cb5c3d93129867983358da9c1335d484ba33c959ae4dca50245521888971aeaf3dd1b9a91b23e4ad1b6ba5d1511753b05da26a5aa2a3b5fa90cfc22e81948909f4b59aa22455daaf1022d4a79a8408a1246b33576c6e0f53))
(k 7 11 0x5ac1ccf19e29d830f1ae30490a647fa0e8162a5c22276a561e43d1b2628793115ec18dbb62e15f0905abfcd74b85c94260bb55f1b9a9414744b95f354442bcf660bb6421594ca5290974929727b98a3dd4e25c5aa12a0c6cf73acd425caf14e6bc6cf79a857c1e43110af8a82866aaf838b94b8b929cbf60bb6a663))))
(br 74
(br 149
(k 7 12 0x2d4731068b1fe6786ba0eff33d2f3313a136c524cce3b52e1e49d18a768c52c6ed419154999c629da97188ed24c76a5d6a0f64bae4298ce4bb14e70f14f2d6c66ba0e35c99c1ce614a266b78ab5d260e72522ca1a0e5bccd06af07324cce2bc934d85b94b0f0b752bfc52abc2bd0252b3d06f7)
(br 144
(k 7 10 0xa6911229705339c3c58e1e19d5e9b19e4b8972d4769ce1e1cc9712ecf1db0f19eaf4dd0c6784dbb52e06b51a5e8e33ca1cfc4fce65193f4bbb61f1f08b5b9726791b43cee43ccf4d93150c9b57b5c3fccf398a72d47fccd2e4cd162664ebfd4645c8b10222cc6d720d5f07)
(k 6 11 0x3f67e9997d1f14acf0fda18fd28e0eaf23e2f99e912b44995314a3b64a98d0d370f0fd8da1e46c67d0c7e9294553199c1d5ed7)))
(br 69
(k 7 13 0x266c52b44898a56c1c1645a93360cd4ea46d0727e8f94d2256a9c46d261739ea6f1b10276a6b079994f58c8e8752055ab1d6d46bf067d4e3699b5c4ad076281d51a76a3a48a56714957e09aa2307998af499c44986794e67256b8533b447dda83b04b988d9884694b331fe75a7a0f1d0751ff4f41c46ec71f29a4429b5d4e2cb335cc99b5c2fd829fc7c5baaf2b067b5cabaaaff99c1d0721)
(k 7 10 0x1ed730f17251c7c9c95a0be970beaf6293926a9cbf42be3b215cc1c2f9ee4b843d9e731fc4858a975c92b24a1da7a97cb34341d5e9b13541d9e26c5c9074e89b2e59e7324d5ed71da788f6175398388acad3935d5e1231b1edee1099aab42748f1d1db3953c38973632bd46bf)))))))
(br 161
(br 118
(br 124
(br 83
(k 5 8 0x62ce4304b59c8953fd3f8e8634889924462b053e445212445e9c61e73)
(k 7 11 0x679cc9f131838613bad4438954f8409829f2f860a7cd64dc498939c90f399c4474aac3ce65a8814fa54ee3fc3b90f3f43c4399c7f91a4c93ec741b1433c9f09f338e65f838910fd8f9cca323e4f27d061266707fa4cceb523e6793e879cca33bae44f85ca7c5bcee47d6f4f9ce1e3f4b52448b8933bc3c1852a1d46b47d729f338912643a9225312d8790f9c9c44e49387867272538fa0d8e9b))
(br 131
(k 7 12 0x9c9aeaf2629cb3c579294759e1725a99c8fa1e2d5fe7395a540a66718a734a8671cd721472929c19d22519facf8b8629fa51a0447ccf29d729106b28acf57a84629fa518b920d5ec19aa7c27eb921c8f8d79fa1e7727c2466acf3987727d46254f525a7533ca8b1496a6ab53388b8839accc19cd727e6acf57aa427d461ae814c48c8a394a84ce106611ad5ebd)
(k 7 11 0x3045794e10ca76b85a95ed713631cb52f94e9f9884d94ebd5284fa0ca760c244750627d4e17a4f90c5ea9dae29cd718e6babc26cd62454e9f9889512162aa46b94ebd2bd4a256a92f48fa1e77106a72bc4198a53a7d82242d71361ccaf90a542e4776b8af4daa449440ca62e2bcc19a89513240b16429f0750c29f4db1d9efd14e1414acad4a0b9959dc5ea9d82ff)))
(br 103
(br 124
(k 6 10 0xad11725c733b87383ae44e4732c68f94cee45c7383b14629328bafc8798e24d1131d32242b925c2fb1e2e9b0eab18634d87518b5918b1112a48cd4e6a7)
(k 7 11 0x3989b8ea548e852a3a9b879470d23a26a9f538398ef359989ac850d0ce3987348a42255471d8bc1c4962e31c548ee63a4c4f8ea6ba046ba1a35e2ea5a086ba0422e8156b1d21948428ba4989552c5c4f92652c84c78e827c914d97e27daf2512b3315a4a8754d83b93f635f846aa457a05af1712a4fa9e6afd))
(br 98
(br 124
(k 7 10 0x43c43c9fb6acafd23a294933fe82991358f9112ca778789731c4b98e308aaa0d1d399ddff3309b2fc40a229fad90f999271711d43c8fa1f394b8fd13e7fd553903bccdff1d43ce6a705066290c3d269a847e6a53d05fe51622b5)
(k 7 11 0x1170a98b96b3188bd42549595a5053e819485498e4fcc453a5c27d02c18e839a54a0a2ea952bf42654a11a53b053e0ee5fccc9fa64b55493f63bfc8b890a542be2e81948a714e7ea43178e89f2623c65290c5c1ccaf4accc90ad66b07))
(br 83
(k 7 11 0x4fc43ce70727e8fa5c3fe2295094bf5311476a848972753566b07304e69f23a2fe6a25e1a28f3d26e1e25e0e0755291f27d8273242977e81fb3f609cc60a5dfebd17a8f92926c88c3c9cac71f0713b8752d4c6ff4b81c4eeff07e9ddff290fd4f85a9de722951187c7ce6f9)
(k 7 11 0xbf1825fbf4ff1065fbe4608639fa4a8631dcc7b28c33326463888ab4eeb57cc7c305fe2060e45df23e5251073e57e9914a6090f28d7a63c263e222f517e6bc244453f5497a25d8eff17a8ba53073e6669d)))))
(br 73
(br 124
(br 149
(br 77
(k 6 9 0x879eea490fa0a64505fb1711f43d72ed11e19e3e262fd0675cb161eb502886730a556a314a8ad4a0bf62eaf)
(k 7 11 0x8f9fe7733c21666af083182777eab45a841d45524cc48bb419e3e7f95eb59a86522e8d1feed1313bad5fab90b5338b516aa943860bb433ad5fe1fa9ab047ea6b294555e8f22e3f5320997eab43a9227145afc26aaf4184c9da672bd1e15a38a2d7e45ced2a243e62792425261e7fd543b5fe7e88323c7787d06ca45c76c3e7223e7fa1e772fce60ce878b97f9dc57a3d6ac5))
(k 7 10 0x15a679197fa2c9a98e45cc74d8c74347b8f77ea2f31b9862a6a316620eaad8ca2c8a89962b1eb6bf1153154e28c8b8ee8747875244ad67863a0d5e1dc314ea1c5223155a8b22a62b1d7f37038a2cc75f8c74d8a722ca8922b509b968c18c84cd4431a456b635689b12962937492326293741879152a463a6c8ab1431eb6b184195aff99cd6731f))
(br 149
(k 7 14 0x14a26d9f0d02a6c6578b949536cf8694912a3b55210638b1ca925537514d4929db198abdc16b119882544d91ea95a98e57c462a3b582f50b5948b5768774b84aa628d0a1639022bd2b2915e0e28b5fc74ed8a85058aa915e955288f092ca53511b1d5fa2c2be3aa09daa960bf42543b58aa95282e48f76aa582ff)
(k 7 12 0x19e7fa1a8b0fd3de6211d53bf4f76091731e2a15315152a5152c14788bc5454a94c1131306428698e835788e92256bf59f371fa305fe3f4ff4c47e90f4db3c24516c190826d23151facf8684d5474dc544db3d8f1f10918267bdd0d408f7424569378ebf46787547583211358ac35161d51d1254da458ebf)))
(br 81
(br 103
(k 6 9 0xad1377e9377ca3c0e33b47835a555f070e211d549371c66b070e2f99d838be4489164fbf6c6bf1fa9a883a2d4226b074a838cd5094348e8719aaa42653e1f47154bf57ed7)
(k 7 11 0x1827cc7d0735c8391f7cafc8a982528bd83838906bf7cc644650f27d2a0ea952e4ee17a970715ea942827190a6ac12769cbe51e2945cbe4849157c82793f637eb05062f4a917a831527c97a711525ea843fc9f5e88157a542a53522ae60e15f0727afd16a8cc844667e4ba2a2bc5ca7e0f3512a0eb075caa5aeed))
(br 153
(br 65
(br 99
(k 4 7 0xff05fc45ee2bd0976cc51518a3166ef9)
(br 87
(k 6 10 0x1fe9acacc2f90635e84fe12a93e4d71f23e53554c1cc2ed17a7c86126e83bb46ba6e3b60f0954a74446423d5f214aa95f8c12943fd11223353e888c75151114a91b3530be656c5)
(k 7 13 0x52982a90873fe564ad5223ca721cff10e7fb149ef918a1ee4fddac110f8f8fd4453f43cff95b142366a8894abf548b923e2a6564dc29c7ceec529df227e9ba564dc8c9527ec7cee6bbb48c9faa75e9cc41d1f7691e11f9a94af9538ff23e6b9fe4f51eed20e7e9fea75e9112b2768a952bf48f94e47be58a29c54a7488b157e8b)))
(br 41
(br 98
(k 7 9 0x2228b0f242916f90fd3fe3a2228b31d5abf0ff0691e54ef9568c71eaf987c7c7c867a2e6a262f987c1c1f254abcb913557a560e12b1f24a5c8ed4452b0f095b1b3c5c84b1d52aff3b8f9204a910e579ff494943dcb57c952b90963aa551f2b)
(br 83
(k 6 10 0x2460f352b2182752366a52bf48e8fd3fd11489af21254245515a8b5234a523eff7e8a58c88ca2c4895b1f0639cc1e6af9038c1e6a13d7fcd49b97efd8e883bf452c661e295aebd)
(k 7 13 0xbf17a971525eb049a9fe8f89aabc7ebfc9a92b1f4dd1ef90b92561e12eb97f84fd4195a1e958f8489194a61e950fd87ae60e4dc408812fa6e5cc5c579ee2456a9515e26a6e4a9355cbe460a327eaf4244fa43cf2454952d4c2a94785096a8b15e5caa45292ebd6bbb43e4f79587bcad1e23c39ae4af8383f63aa95f8fd1fa8b0ed1173583852afcb97eaa5aecf)))
(br 57
(k 7 11 0xfd8e88cbe522a704ba54b97694e234fd12a5caa59ed71ae5f84ba2ad70c59a8af8bc1d2a18b0747df247cbf35d7a6b17a2f8c13b8972bc5797c0e2ed879dd2a0d6fd0eeed5c90723e879fe5e9075cbb5ae1fe54a329d5f82e63e1da52d05113e61e255fe7707554afd8b2b)
(br 49
(k 7 12 0x952f4f91f311232569ea33ec7353fc3fcf99c83b4d6f9878315024562258e6a7fbe55b1f0a3a5dfe11ef91ad5f070cf2c6973b83e516c508af718a76a2a3dd8267d8d1e22cbe12a6b0ed16ac54b9dc609073e4c1768f92a58a8f7f8185f218582475114d49abe58a8f57cac5e88aa0eaf0d6977688b2a59ed7)
(k 7 11 0x22cd722e45a3c12256be4879febd538c7135b19fe8b5f91d20476a3aa90be439fef90e27688cbdceabd4788b08f29dfabd08f76aa5af5b15245854a5c8b6b87fb1c839fa3de6a889fe8b5f87bcd47bbf41e50ec51da6798a8b2f4678ff7baa51f2b08f7b88ba3d8a29c7ba3cbf1fad75e98e6b)))))
(br 65
(br 118
(br 99
(k 5 8 0xc59b8fd12a848997ed8e3f3123e09fa9c7d371513962a6ef9)
(br 169
(k 6 9 0x10725683be423df2910d78491f7cc84609394a519839071365058b1f18a57c65f30f09b51c609f30f8f8f74791541cc14f95e29438c1daefd)
(k 7 10 0x7c9dd2b3fc7c9829f1521af519092229c60a7dfb3f18a48a4214f3f4ecd77ea2c7f862d1495a769bbf5f2f71079a9f21adfa90abc6092223e9eb05fa116a51fa3f63ec1908ff11f33bf4a09830f21e4a87eb053ef7958878879fa9f7bcac3f5ee3dd5f3721e48c7df363)))
(br 98
(k 7 9 0xf714aff0a58f8a595c3c22d021172b8e8ff282a94853228245aa54afd1fe09f3dd02fd446628ab1c9ba56484c79a9374adfa3dd1f458791fb4117ea52c7112563f63eff4c90f1e42fec64f17e304994f9cc7ea2d4ef9)
(k 7 11 0x117071197fbe44597a6389922d4a425827cc7c8498f1518e528a57c8f945888b1ca53042fc5fa6e8a23ea926e1e13abf6383a93252afdfaf9a0894b1c811fac12964af71828681847127491ac97e4f7c8529367ebe44da7c609f2295fabd39860c647f9f252983211ea38a3222af946a445e9353fdf21742e875b1cd58252bf516a7)))
(br 57
(br 169
(br 107
(k 6 9 0x41c42662a727a8c9fa4248fbf66226a950912548d228e2b983bb426cb9849293b44a9723892290cd60e12a5ccd44852a2ab355cbb5facf)
(br 131
(k 6 10 0x2549b2fc4f97e4d52a4a4f913f355cb3c21ef94c84fcd4f95ab146aa52295f20c69117e1229b6aa7e6aa70914d8c53889f21ef95384a5314da6a9f26aa93e572256246ab29257312aa95cd52aed)
(k 7 10 0x1fb15122f922a7ca6c7b853a45f27edcc5e92a4d8f521a84c84426628aad49a9dafd4f8869f29b488314ed4da944d98acf18a539414b536f987c7c7c8951fab92fdee2e447dfa7ca6dda43c9494a27ddafd0769de1e524b926e3e5fbe58b2b)))
(br 77
(k 6 9 0x98a2a7c94aa70fd67c5c9e9da29e2a4359ed708bafc62a6a529da952e5ef2b18a539da1db2b528fd4359e4d62a27c91133510ed2d52a5cd2c5ad25f31f)
(k 7 10 0x9d33c88a6a222b57cb147e93e6789118262a7e3e19f1d1f2911213e58a3e4cf305fa9fb9a9c29e4248853a45fa19f2114e62867cddfb1d14e3e58a67a7c3e54e9129afc7e9093f5da29c2be6aed8a9353c476846ae4959a89aae4a6fd67b5c2fd8a304f926425cf95a97ec53b63e2e4c518b0f1725058afd1fa3eafdef2b)))
(br 107
(k 5 7 0x971213f52e17c952e422d7a7183bb43f6526a884c1c1c52140bf66a41c5cbf5dacf)
(k 7 10 0x2d49143c9b1ee6787b9f2c50c17b99f630c116af962abd1e4c47ec545785cad58a2d50f76be421eed7cb3d372b18ab1a2a3b4a77c86294e9a90f76be67626a7e9f23b45abe6c69731cbe22a678b57cb1c538fd43c91768ed5aa5d371f0409ad5e1f213f099aabd9e22c90cd49cbe4acc5d8a21e3e4d548d644892f355390f0b9338712450f4ba6c26d9e35abddb07)))))))))))))
(br 81
(br 133
(br 95
(br 119
(br 87
(k 7 11 0xa69da94a34bd14d4a51a5297a8308d2644ca9642133478a9099f85297a4cd86362349929444a04225028399c74205aa52ab452899242a526a20c7b52a05122f4d52943ee7e99925a3a04fe2674f51d26f3)
(br 127
(k 6 11 0x1290339ae47211828e85954b1d848750ea890752469f230ed4c82cd34eaa541cc190ccc5682750648c952152841a2c9d0ada799e4615b3549583031192829ca6aa1943b3c9646267294760f1b)
(br 77
(k 7 14 0x19ec64ec846a91a5e8354b9206c66d41c54903153c4eb3925233d316a9e20ced58aa45031356791a4c8f641c3aa944e522cf3795f33c6c8c8515e69cc34338df1d8d89ac6d1d848b719e812528d0fe40a644093aa5091538755a875a7b56424a44853a8d29499037d3d22d513a7da123fa044683fbcd024ca862b3f)
(br 167
(br 27
(k 6 11 0x26f091da6a94a3549d4689d409553cd33150cf94bc4224818e91d90875122a5234556c233eea79a04489031d1e6998acfc354818a94a23481608ad3cd130309d11ac12125c53a608c135a062b33)
(k 7 9 0x94bc45298267c8433c543b83d91c77b78813b43aa946a9214e86b40c549f3314a3551a4c51540c0c6a92135532455214a51d4685bc543ac753513aa506f1ec758a8cf1d642d5489594d5211398aca43ac75033f))
(k 6 10 0x244dad5204a88b94a583213c5090409aa8b113099bc0c8c8d52d4ed908ed8a8b984cfc13176a0476a2ed58a8ed434b90ed9f906d5909e222c3a97a830ea4499e3763)))))
(br 129
(br 121
(k 6 10 0x12552a744ca1292a2676832769fa6c45478973179883690298c5d3b92d6c1c62a3c4b9988af12240a74869028992d3c1b64a113259d844c969f37)
(br 100
(k 7 11 0x4cc40d3c5e90325262ed13320d167511624d424c88b489254c498cdc98d3d0315252356321d5298684d683371da3ad3e464a4750ea94cd4ed98886cecaf0919f881ba95f4f8a9b47e8a7868a74a5172b66a52c8529e9395e9392848677252a3374c4485354c6fe2064b4f8aa2426b378b838d1515435322249d1aa4e9dc3faf64aa51374c62a22a948ea56a066a20c20d3a8b11232a064ac1)
(br 86
(k 5 9 0x449827524e7f8b988a7c8a90d5554522f15948a0982759aa042251540b541130926906a5)
(k 7 12 0xd72314f40c54c126a4eca7a062b5b0914993a1958244c942a4ea1d582455123053a8307536840bb582b91122244494a81268815c8939fe990eaa90ea81454469026d0814c899262ed8aa248a90d5368214e4a3c4811125184931769413c5214c5154ca95062dc91a2a9aa048d0da8aa64d524a46c9d8b89d4ca952355))))
(br 94
(br 103
(k 7 10 0x8353c9fa6c2126b9bc9c14e2b9d5e25491d0fe3ebcd43350789c4fe26506a510d939371ea7149445a12839c9211379ac252579a049994e928a8a42657e8a724af358c53a4a9b8d9210ca18502f59386710b1b0fe41a74539064753538a2de2c9)
(br 82
(k 6 8 0x1fc81064bc4fe40cdc3f8f340c9415d0a769370af8bbc4fe3c44c9db214e9c40e2338ae9d4ca1227490a05da83)
(br 131
(k 7 10 0x1928ea856122e3254f3108b1fd4219476ae662fd1394c49ac5e9626b178d841a2c9d99bc4475454e88da6c99bfcea135555ff334191b2747f5c828f3f4d9fe1fc8526ec67526627e57b1a0c9ab254f21)
(k 7 11 0x7f1724850940bb4938ff29c839089ba2c837e9d49c96a3254e324812e4ea4855324e84ae5da106428eafd0ed98c9c20c7f5c90940cd413c677f8b93ee4f21919374846ac245cbf43d592a70ae6a9723ed0275041c2572ed9f9b45088b4dcf1388c95c82bcfc57a7f1d0f59fb254e0ca8314ec904b3245a9933148e36710fb90a36b917264bc4ea24692a62849094953193ae5da7b))))
(br 134
(k 7 11 0x1e29283a88b4cbf646324f14860e0ff291aa64a9c79c962b4b06b20de620ca78a89909941a9450929a094f90b25fb3f1721d50629c459252e4a0a0d02550cf408814c8912248352aa6764951722d5e2942667e5ca4a810a73a9328b4dc6c679235c91533e4a2446a9923253267a85512465299f113c66f27)
(br 139
(br 64
(k 6 10 0x11513578c2493935789358aca44cd1d788d54d477849294e62a182f5454533726a769378e8f523b1526e78cd5e63c4449824de7315649c43062a13e9cbb64e8dc943b67e3da0e0559a9ea3aa4d82b9)
(k 7 11 0x24c2463a8d3b4928aebf66ec90933a9323d4428ca4d4eb311ea9acdd92f10ea2431d4693276893a372564a74569222466a768a74548964b5493a5249e3624e9d46e4a14a6493b3f4ee6e192911f4485269a9da755ca7c468891fd4a234992b6a58d972a9))
(br 144
(k 7 13 0x2349913a789d47893d0d67dd553b1d11d444ea22a9d4ca44266913a992182679d53a2454f6aa9c769aa355220a35f1120ff46eca6560cec2762a44a64cf64c944c49d354819f88919240d8e3e1ff3383a0c7f8a5266362244c9131b0ea29512ff4188d264ff53972a91237f9521db639f876a944d54d76d8e4e46ca6982ff9289d27e9194f98a0e609d5729f)
(k 7 12 0xc10fa41bc493a36848459832746d099b867c9d1b92860a128d41a04408fa205da504ed304f146ceab916e49e22469274254a5051114e88a34990b53a912a58d81d6371d4247da3a53c7f33e2276c550223a753b57211267a941ed4e1133b41a343a888a0d1a2254aff07d93f2746cea1db1526f099d9151131b7990967a04236754fae66aa9)))))))
(br 103
(br 94
(br 83
(k 6 11 0xf1354a10f12a4c13ace46a9e246d0d35430a7a46cc13abc6c71d09d2346913a6a963789d6721ab213bd3f2364f54f26de2549ab638e8f526e1f2303a8734abc6861d48d93a78a362ec9)
(br 77
(k 7 10 0xaf1b22ef123689aa41fde6a110e21d421de75549332307f8b88b548f14ca94aba7e939410ff1744c84bbc3e916839c909495178790924e90a136144de681153928f11252bd3d160812b8fe711e29544e2ec9)
(k 7 9 0xf3236c944c458fd29a3232447e7e817aa0c8c8a2a6b19475e2ef1fa788c92049aa2e423f445c869e3c446e6b218b83f8ae8399c1c8e9e6649098991d3ccc98389b9ab3d4641f64e193278f83ec9e26f5267074188723af1425dea1)))
(k 7 14 0x14f0d11340c5c6495a485174a84262ead1029f242958984aa052124a2050745c350644d2519292a27170c9a7a2c9a9114c90d236568ca41a43534fd1740a553632443d1a9553abc2371d09ac851b4562ec94a841d2b2135841d2a41d1721418153219189546cf19a9d41d41e3353ac5d2ac95383ce2a4a8799ccf19aa34948f39a95a8122a798329030956a95dec1))
(br 87
(br 83
(k 7 10 0x952b43db54448ff7784722a44a548e9aa499daef87a6450d172868bc3d2a43e06112ff27424d12f1094bc4d525c3c78a524e9aa8377a3423632569122248ba3516c9083a0a421726ad1ced988468b941cd4ed3d83c57283839820f6990da3c4f68ba3592bd)
(br 77
(k 7 13 0x37a233f4a8c945a648aa0440af422d174c864c5d022057b071321ab3940bbc40c77c6d322f592284996a8955c883206c92068b93977c54186368aa730740bb4a78a7cfd7a1aa8177881a2e3b4d54a5de818a877a428ba0445e42bd83a743bc9a9da78a52954688b0b72cbbc15d6e954c89fa5444d170d22b03192928f30aec989c5c0ca3f469314a5154942a92b1d4cbbd0289)
(br 65
(k 7 12 0x5cc9c2563227c8b44c8452a2b0d1eabd09d5ebec10309448a54561a1922367a3255a6d29452a744089aa04c9309168981852a757b3710222c4eaf66622cbd7d8bd76c1c8c9333b60e2524e9da8d22a4e9db0750881568f12dc45559458958e879a566a8112a92a127da34a690eed1da45a9512ef)
(br 53
(k 7 12 0x1154a88b1e31744c7444b2440881608993b512204653d5729f115868811026494af18bab422e3a6489b9731d2b440b262e5ebec26e89c5d921138ba042062e9f5691730626687212b44c8fa3b517409129f4ac1c60876c1d023b512465070992d890a668d9e29328a263a14a60a044cc64768a0a04f14ca261e0d53d9833d0ed408ed4f8852063a655c87b26542ef)
(k 7 13 0xce79a54bd0da5298226451294c18c8ed838871fcc10fe76c1d721168d2648127441e3aed508a509d8e88ea6afb8aa52815684098452ad4ed16c294ed266323b5358d89bc549bc24439da459331b132f18e88b266535b21a081a5c5652475e3133ed12ef)))))
(br 77
(br 119
(k 7 11 0x484275031524a296422544ea12818ad1c204839332142444902f13a92126af12647888b2762b2948d2c48c84cc68f031e21e2909033d11219ceb31b1898bc6122f44097b3d4a53b0f0a7264678e85e912489331981881294a0a5258e3a752644893a474b53ab56422e61211a9d22453e5246828d3daa91061798ea84a0440a662b3f)
(k 7 12 0x274789026a93a8b1074549d45c3413b074a841e42255fa750e22752a53c561a12264a9e073f045bc61a3b4951928b9083ea2cbd4364e08b2046d504ea10275bec347e83a9326ad1cc93ce429512ebd9fc7c0ed52c7d433b93113a53cfd7a24292d0e070f))
(br 83
(br 119
(k 7 11 0x1831542435632f10898988939c846a926468d54a512225e3391524697a1e30922b3f4c921225aa83141848254891e9d49913a8d9089d225e31d1da3551d18278cd6e24c89923478a3aaa9d48ab5652910d54186a93a7b3069e264912526aa24e70f)
(k 7 11 0x9d0c9244a29fbfca7b54788753243ad0d3a4fdaa1fd0f4fdfe951aa8f9097f8d5116608aa87bfe4212275264b92322363aff0da9d848c8515289111fe513ab567ea90774e8ff45aae3fcfd12264c567f0d0e622b554191507539c65222771964894a873b878464a2c91354a67e60d0dff030839fe3e243077f9318787fc84469b43f9ec1fe95356323fcd5909467e0513aa5582bd))
(br 92
(k 7 12 0x90bfc486ae1263ed3cf593a7c4f4651829fbd53f1f17a549093052a424c13a91f7688492760a7d3f1093053f1f9e84d61260a7c3b5098fcfdea832421093a911505da35c7e7e1db1f26a90c4e627714f90bec64935475da4cde227429935999f67590c1c8fa3a155094989517a654e8732124a5826f182289e2304ca6b27e44e62839dceaef)
(br 119
(k 7 15 0x849d49d14d2668e4a61e79a3a891aa465351331d78d8c23a753cd29328c14093a4748ea7612354994a44d6668e9d64223a94a0433b54306669d87894a1a9aa3a75788f124499a5284a424d52914de27509d212f199c746f4f2524a521424f1a583aa74d53c667132124fe42304f11324e983214253e26b214a5221034127f213c63aff)
(br 131
(k 5 8 0x4d49aa1a8ebf51506b7fc84484fe2ab217fccc86a3a9482989f35d3ced8a82987d35bfe433f)
(br 125
(k 5 9 0x3fc464891dd3a0c11951653464324d641a24aa891a69ddff21)
(br 137
(k 6 8 0x304f1424425026a9ff352463244cbc64e585518ac34275e23b8c14249d13af14f88314c41a24939de3e4ec648c14fd2d3320ca69ddff21)
(k 7 10 0x544819e28b3041950d1fcf52264f3f0c11030993a7c48c8993a6681a121446110275225099fbfc3053e3b46546460bd67e0ca8b1da4a6c73f44890a1e22509274c193a7c328ed44a3243cf37acfcd61ab212521d61a3b5ab3f09d4c6423b4b558e7e891214364e878fd424ed9fa94ef1f)))))))))))
(br 125
(br 118
(br 100
(br 99
(k 6 9 0x1fe899093b47e2a950712051e2327b4aaf44188147abc23e2e7ea063d5233e44dcc636b922e1c6327e9254c60611325908448eb2112118481928e28d24240a762abf)
(k 7 11 0x2e4ff93be45392a133289f2957fc8449cff031125c844c6cb9818a129c29e42ff23d162768312713136f90b926e7620eb99ac0c478b94dc5d022e49d21423dfa4da057aaf22a928ff538409311169f93a818ab562e13a5cc9c184814ec55f210afd09d53a4b215e89aa63150a7a2c8440a8a6ac9606bf))
(br 72
(k 6 8 0x254b9242638f91639089da6e2ac78f80a74d4ac85fe13a8ad3cff29631e8f1f26622ab8b566aa3c4ddeb7)
(br 65
(k 6 9 0x1ec8712a40cec4ed0244a9444d3b4d502bd1aa5cadc484779fe995b93b21c992247f93351dde8f9d5522627ca8e91c6c548e3195e8751949b3d572c7)
(br 58
(k 7 11 0x1ff2140c4568e1fe5ccce3aef1de22b4f4a9125e8770a3c8dde9b5491d4e572c706abbe32888274719187193be41c4c14e9312476140bbc534714c93ac78a854c643e54531ce23e4ef609353bd031518e6ac5e720ff3894f2107f9c4b993be51709a5cb1c4e5412c721939714853199bbe3abf)
(k 7 9 0x45cc716e548b738a6c5b8a9528c11c51a2462a5359dc5502bf22eb91f2909de3e44091b4ac5c508934a84aa246540bbd5e484264e25cbe45293226646ef5f8a926446e4a1532346dde892368aa42952e58f1d)))))
(br 138
(br 99
(br 78
(k 6 11 0x14777a0450902c91021e68d8888f22f272771926d92af1de06f77c7448be438c4444a051a3e47d28e7722532087490de469032564afc57891c75de1131d3252ab7)
(k 7 11 0x17f230f35f8835492b3513521dde08d9abbd7e1de7b21d52d51210da7cd1d7e9910612b3579879bbc958e8bf4c91311f89906a92fc7997e4b55aef6aa048e88ea9b131238ea8e9b7791d3cd5eb7142988a1186a25b88cce53107b93d6c40c957e56c4d4328d321939174ec9ad6e7e29b214d6664326ef91e69dc4d5ec9))
(br 95
(br 106
(k 6 9 0xa124453b24ad8526c656e7ec9274fe811491032564c0c8e9e64c8f330824de7490fa4991b355088eab3491338ea2f711273548827e7f79914939125b2b618cff632c247561798f352a7502ef)
(br 141
(k 7 11 0x7c9de7b09d48c5c58e8e3be3a9aa22751527c91d4d5def324a204a9389de122ef28a9cbe479a2e814ea9448d227982067aef8ea644c5358187129df2c924e819194d46491738c9df255c79abc9a8918ec9dde93)
(k 7 11 0x12140cf922257c49c9e3a48d3b64a2e44420676c9818891649914249c266c23fcce4227aa540c75de48c91c9c5254a29d933b23e1333f918a3bbe4f617ca7448a22409324ed2529d92264a7548ad1354093ac981927040a4c8ea764e71246a77c849be44ea941e6a54e8af49a05df45)))
(br 87
(br 64
(k 6 11 0x11d3cc49b244d9395696144be45689b15b3564c0c24d5a15a93798adcf456c5e35d3c2b66e5253d5164e99a7493a6e7f12a56a4e3aef2721df372b4f34e49bb25123ccc92b5263bc64a6d3b17)
(k 7 10 0xa7224ad9b849913358db2412653c5e3647a2c569178e88dc5de69515a2649ca354e26b514484ca6c79a54e60c98ba3444a9493478934ebe43051752849d3379a4df22b42949347bce6a2645b88d12a65499c452926512863aef))
(k 6 9 0x9db544ed920ff6323ac14081963a2249da0592954ec849387f40879c7d3af9083324ff03079d3c89408489e6f94753a05144a4451d2348a6daaef))))
(br 143
(k 7 13 0x13924ac945c3fd4e4c94aa923a23592485190c9a0a42a54eaf453972938f33d479cd636f90c13f63a7c909779111f33920ec9908535353049d9c87f9fd9279c847fbbe660d544cd44d5419c9e6224c164c845c9122553af993adc2b5397a91d15b4090ed51aa2664abf0a93bd02ad2324648998e4e26b5b26a837e9255fb243be3251ca0c74c94aadd12c7)
(br 83
(br 158
(k 7 11 0x48c5ec6c3fdf33916e26a7fc847fc6c7fc8d7a8311e246bf2dcef4e83b9161d55f77ccdfe0eaa91febd3be122a448d7e7faf4132515f9235ebbe371d1f26aab40c192a6a8caf6363fc237354693a4511b3fd7e752367fad642c9)
(k 7 10 0x13b1f35f1aaef26a779392d5070aa319de8990bfc193032f45eae4d59d8d5324bd3985e993211238ebbdfebf0ef7c80b2ef255131d468ef4c91d5e8348da8914536c0c2d5124e8f546be43d93a46af592af))
(k 7 10 0x569930324e8cbe490a32195198e9e664af452840be4a58ebbc8c912304ea3bd223e4ef79888c0d21648bd3e50323aef5cadc6486f23aef5e95e19432b25723255a354908af8cb24b7449114752d1df65173453d5f2c70ea8e9921aaad2322433b92b2606324d5193256391911d49502464e2a55e94d11a409322452152c75debf)))))
(br 141
(br 103
(br 95
(br 119
(k 7 10 0x123551f33921af307c9c491abc7429eaa79848a9e3a4d51d84e2c424ce141329d4a08c19aa04d5458409124892ce7630f9505291231d1325e94af17e85e9ab173e440943354761a27b414d478a2aadc76132712312d2248e3a3e493a7f392af1d1099fbccde9b)
(br 124
(k 6 9 0x32a34409329b1154c8a287d9aaa43abf6822c7158bcdca2945192fda0a2e71122468932648ca362a2768d1359d8e6a91168b919554c99fa6ceaa7)
(br 126
(k 6 9 0xd72431d24a9b9639089b86b24468992953526a8d9b88ea6a195932708564aa619686d792a7c458a7489321946bcd51a1cc75224479127152aa43a89b4c91d3883da64308e28d0e292a1592bd)
(k 7 11 0x1c63e35e929baa42655224a53a6de30d040b5e2e5e93e13754cfc1ad1a9f79c248e8476933b26d7a26ca98685ea9c408d74593f092761cc8b6bcce6a4d41931547676b188aa3a716ba348ea6a399356baa426a8aa04bd3891d102c9aba6e2f07))))
(br 86
(br 119
(k 6 10 0x1d46f868817ed0509051682fd0378b7417e8451be1335408871bd4a12a3acb42c689ccd03150453e9024cca73acd5f2c1)
(k 7 10 0x44d8f1113654c3410260cd6262a5af091024f9098689b2a44a9024db262f070c73a8955281d495aacd529052d24954ddaf41408c713540881a4a6f1729d92fd08f9b8448ea6084e4ea8137cd62626e152c789a3e660c94ac1c54cde2e06d9aa2a46431cd4eac10894a88998c9b3ab254ef9))
(br 94
(br 77
(br 100
(k 6 10 0x4abe4fd117869173b44aa9df222e769c4218c32529dfb431e229cb2c95fa254a72cb2586c7c54e4a13142bb5f313098a73537689e9da712562f07)
(k 7 11 0x1fb411197ea0eed22644ca754c240f177c24789658b9db07408f13e476c1ce3391fa3e4308eafda1a262c650cd4a548dde1c4a183c741c49626471379434c52922e8f94e757e88fd4d1778a0e20e92891d05214e4eb5345c4863ec776c3c37a4a1453892b414961a51c21281318f94344ec950937d4e260751868292c34adc25def3))
(br 83
(k 6 9 0x2133d0a125a8e91a6b070949bced8cc3c54878c35099e8ed48c84a7689d1d358c8a9d1c9d90943c8c9c9e26088754cd460bb60e7501cd2b197c8997e845d1b3511a3da560ec9)
(k 7 11 0x464c93cc3b5f31311d32a32ef252458c999890a624ee6a758b864cc5db07043a131d3cdde45c8ea2c3b517649ac8ebbe0ea11e69289f24ac97e925848a922f3d46454a33093e464881324a9b08c98cbf66e0ed60a3afd2c69293d8bc344d6728e8a179c25de19276be50906f325f2849db610c93b5f3198991d27d330fdb193d9dc5c9ea3a0eac12866b092720ca3ab053e64bb60e8f)))
(br 96
(br 119
(k 7 10 0x76a6b6326a1954a57dda4aa7c12a44a06521128d112819a88f52b5c1639ed054a27dda2328f2844688d16cea899ac24478aa92a8127e520eb3911a4aa7e6a4d494a6a912ae9f76c1c24475aa87541e721da9a9d54e41cf327d2af9)
(br 124
(k 6 8 0x1168bc1c195199b83b1c4958387d13eed89a3c1d52a254969da9a831cd592758384891464a540c74715355399d632a7)
(k 7 10 0x47875155144eaa95384088946cd5af0909f13ec922f37478ed12a46552750eac95388912b2114a1f43e94f3d2266aa908f9e88d32513176bbf494a3a4cc6ba2c29cea103090e28b6baa446909528ea4492a9f9a822ce2d71352a4eaa71527e8d74ee6a8f2520c6d79a8752363a0c73564a562f07)))
(k 7 12 0xed4746aa3aa111a0cb373bc4091b137c88a92b1f76a3c133137c8d53e51d7783ac7c9523aef76a6c225197c93522c4ce8a95838fd21a638ed26476b25f3131024a838a148ba0593074d84e91af91fa83a5424c8d4ac3c22a8d7cb254e28489135454e292a6c409324688d4d49a9c60e225fa29484a0ea190a2c194a1a25fa45e0e950fd449074aa7c6a9024c8895289a94a8964c35aeaf)))))
(br 118
(br 107
(k 7 11 0x22412afd9f86b2254b21112508fd9294e26c893d5074ac5c4c9614c5414851222e8d26612ef1093f4ff90898a3457a42994a93e4847ea2f5b21e7fc8d150e24a88d53cfc38943075492324298bf44cc25deb51fa48d074fd520ef313f44fc1e2e48cfd09998c25deb9)
(br 99
(k 7 10 0x2e40ee439c5f2bd2bc8a93624c8aa652a12a272812a536971653d4e2f95e93f4c44b5eaf95cc7c26d3224c87a651223e266329526d5221339061a0c3d7a24698a549889b919d49191d7c90f5e99572ef)
(br 119
(k 7 11 0x810839ad022f672830ca049d052a892882551a49a24c2224448bcb0aaaad9ac44a4d0226ca1a249ac1d431d102253619f92152929838892f4a560844ca49cc1d197cc3c41c98a82893082da25074086b24d729f)
(k 7 11 0x40c52a549f14a60af46492a326063057a2248332464c65f232495182bda1a9c5c91260931908c15e82428d44d1c44a7c5094e4d527449154db26063252711e539ea2433544a342950626a614f88964c6454d324189d97a611448164a6df31311320c95448419315452a8d1f31926cc22048f0813e4bd6493f1320c953588d2f4989f25eb254f07))))
(br 83
(br 107
(k 6 9 0x2a4869feef222988f64d5118a8954491111303043a266aef26a88aa56a8d0f51ee2213d91bbd72990af9aa2a4fc8f11aaf2429fbfd1640cff2b49abd48fa6d2ac9)
(br 95
(br 94
(k 7 12 0x243477ea1a7b4c4aca52a39fe9ac1cf909b4c8ff3887acf553231079a933506467f89ac1cf9266839f2ff9c9073e68e752463f5073fe5241cb18e278bbe7b1d0754e8710f59f9ed323fd654d5251425855130bd51ac9)
(k 7 11 0x77c742b49194be47e8717c9633fdde7521a3fdded507fa45f23551d1fe50a432907fca51548965de1157ca74d54583abe483a068e9f33b0eaff54a345482da6df21feef2227faa5063fc7ca221b6469b4888aaa4919feef8ea64449154688d277158187115a509ec7ca528ba347e8f99d8f97f88913af94d9d516c9))
(br 100
(k 6 9 0x11a44cd4308992b48d226a3151124e8b526a31bd4448e288c551af90388aa7b4487a9b481c54f946a2c3d93a2067b1ea4a56b073e51abd)
(k 7 11 0x11d2b44288c9de5156be41edded50f1145de224ef3e61e9923a2250f4aa064d52909394c3c9e92983a2a4549544c75de1c43692a897ca349e8de9aac2a39290ff90cf4da26ab94749ea530f9890f3fd474d42363a1c5073d4a60e3bd073d5190f5208c3297c982bd))))
(br 78
(br 95
(k 7 12 0xd5494ff125819253fddec111a778ef8bc1ca29eaf914a42582212bd8384cbd5f31f17a22cc72f51a2f6320a58ec2460bfddf33088bd44f903078b9492041d8e6498d64dc5c88c260623249536c98684693638d25377c8913048e9f291a34990f960a04848489ae2e23b0999a947ca4ddf15)
(k 7 10 0x22d1713264ae4207196488b45d1a10246ca5dec11364a5de1ded53251226cef8a87126ca08ef329367aae464ab5f2c71ae778d73bc2360677d6d1245e0e22e95233453d5f212a63a24a517b071458cbe47f88144a0e5292d465f2ef999033e486a067cc4d0722ed719245d0940a6c22f3909b2863b0940bbe2aaf))
(br 73
(br 95
(k 7 12 0x31c9ab0463d6ca09e60e2913cd32f9206304649ff254688d40cc724b2323a648c9818c963d6dfa3f4485ff2324a7ecc5de16ab9075a0a2eef7cca4869f2818c18b91722ef9b18469f264a247ea64c11928110331de640cf945d927157822264bd6b7173e64e45c8ca8a7324a4f5358ba13271e60c28156abddf15)
(k 7 9 0x1353e4192ad818ad465f3290b57c9172064a5f23e5e7138aa3c4c9aa4684aa2662232952b5f210279a3a9510940ab62aef089778ef8a892a2ec94784752aef079a2e8d8a879ccd177ca3d520f57cc4c919551ddf2ef2b61f4997cc7d72c7))
(br 138
(br 95
(k 6 11 0x810f377a4a4dc718b8ef26e779e735848a95aa340f7355648177a122348181b541f3519189b3bd02991274d4ef409194c8715aa940d73706b308fd3e5175b8ba4ac9)
(k 7 12 0x45c3bc3bc9f9ac2477c5d1a13f1764b040e2a53251e354a577ad411f133bd1a3bdaa1ded53255ac71f211d99bbcf91f34712a1e74784a2e254c7182ef99cd51a31d323bc19e6a1af333e95f2668b92b350d73ce66ef30a344d9de994090d0518496b3545cf9266ef528f91f28f0718bb5c8bc1c86935546067cc4d92af))
(k 6 8 0x22c9a992c121a0eea554843a95deb51251fb354f86b9e6a5548f341e1a264b57cafc9a9f23d4fd1eaf9408997f83aa2c7fafd92c7)))))))
(br 121
(br 103
(br 77
(k 6 9 0x10d2461de92c3492c5454c267ebf20e266262050f064a530f40c4e1a1274cc4df2af0958fa0e49e262266f27e99061a993b25878513c4779fc8790f8986391d6e12bd)
(br 119
(k 5 6 0x15b1343499c1c2844eb04c793935142bd31e2709)
(k 7 12 0x1071098993583a8489a0ec111393a12ad20e20e8b20ef960849deb0921b1f1277ac4c1e3339ac1d7a31c305f24f9fd5a832121f5098993307d89c9c93a27095685464f13267070a9838bca04a131e261a51393c257a8f08a88199cd43e6971310944e4244df3275783e8409e33545c1c54856d03373c66b0960b5c848f9212bda89074344f8a15ec266a41d0d2671521a9bc2552bf)))
(br 138
(br 95
(br 77
(k 6 8 0x2a4f924a7c909265533f246ef0ef3f9571522249d40cfeb71713d918b5425259d86b19242502579f8ef0d62ba053a1033f08192cecff03)
(k 7 11 0x27e6a98f1718e225df33117818c73be9e27f173e49990945ea216a8f35484a066b036b9ac40952778a93be2e53d2541c49ab6434ff1722e998d5264feef3d93511a264813f96f490afc0d1a5bc9445d02639c46a9094cd1739894a769eef35d2c484a11c56a13535c0e6611ac73561221a81ade4b3b))
(br 107
(k 7 14 0x11712a89a2c355173bd1a2724aa35025291724a86a2d92116950ef40ab5260ef99a2f2914a64c351214aef22e45e4e22e7b7792745d36814eabc25652358953bd3a325292764a4a50d2047ca74fa436121124893b52d0329252294c9206770d121358c94091f4cdde9d45adc99841d16af3bd4f45e5240c22e3ef945c4cdf2ef4eb0426d5b8894a40c9543592484a16a90d12b2935512b5)
(br 99
(k 5 7 0x449095495a5b1268b21253d6e6b095285261ec6b22d124cd5aef)
(k 7 10 0x4248b1f2295168f13323c479fe6b0712a4c881ab68164824b03a7a2e814e82060e993fa6c4e9aa45c6accc94a6a99a86b628440ab48f142204b69d13546932234f94d50252a269625347264469029d1fd36ef2764189d434d623e41a2c7c89d90884a0521869ae261ac3593b3321b098387753c52e2645a2435a75de3e4c9081579df290b52661e57871485df0d2122964a1c49114a8177a7536b7))))
(br 143
(k 6 8 0x4093ad705ba261b3b20e3261a41d3a9b2425ea6a88bc43d5f23e53688c9c449f2225de25486a26762825abbc4c96a9524a3ea75370f)
(k 7 11 0x9385abe55e29656e1e6b5bc4c6091e2e48bb053e45c7cc4d5b57b5c8b87c98257d6e06bf2262dcaf40eb6ef1075797e304af2fcfe35c2bd12609f3139387cabcbf4d90d21b1349481b049ba26f906b4c917075b8af24a8922ef91025f96f07305de49cb715b4dc52c9606bf1178482de433d17f2581b5c7c8909ad6f07206305258786397a7b304a58492183bbe669d))))
(br 129
(br 118
(br 100
(br 95
(k 6 9 0x44983291f22058321044a04c71964245c63cee2b311319189b26b3b94836ca44d676818ac1c45932429022d28113a639ff214487fa3435a744d5270d73ba9a527fa058325)
(k 7 10 0x92863be65b0f14192a5b4f07b18e899292122686af12557a9e45c4ec8686a71fe43cff22cee4b4ff5382264292a5296c3d360d6a111aa722442865458855e8f92529a86b9dc55029b57c4c98a5a2762a21f3b26c3d8a1224d64dabe5307))
(br 135
(k 7 12 0x2534b4ec90a53473b9ec1833b94c1c28294c4cf6ef2262534b7f92909da1c8676a71298392149c83bf427c899492111329a5bbcd641c831214a542ef12977a9cf6af06b2245c9eddec717249428cb5215e929091226525064a2448990a7445507288154e248d6cf6484951dec744cb56e2244cc444a48d36a844ea047c912133452873b3dc855e9b)
(br 163
(k 6 11 0x183135c9129f579ac20d5e2be0e2629088994c4caf122418d65cb1dde17aaf3fc75539ec538af89841923292be0f3b1de0b99888994bbd6e11a892055e9b)
(k 7 11 0xa096a1de409ec49dde6b32ae42052612177a24811273291ac135afc40898983135c91e22c48d27779ad7e132a68899dafd2505e9c44da129d5fc8c9fa462fc4a9522fd03079dc544da763fce22767b0f6155029d57c4d061de14f297fc4c77b1d2355))))
(br 138
(br 77
(k 7 12 0x3bcc714777adc425066b840c9592bf094add3551d1a4d52945d022053224a8bb1c8ba0592af088a34d52942055e2057ec9929118486b992bf10264abe2e9d045b24a55a88ba048890299102c957852b5c2064ac95f9fc4a4ea2229d46923212b7222af4c8122959f97e57ca448c3417e57d44c20eabf48a7592a7)
(br 157
(br 83
(k 5 9 0xaf2fc5fa641824ec3cbf1228d94932b717e22c50abe1a18237c648797e37add3ac9)
(br 95
(k 7 9 0x3b1c483204469320eb336494b19102b710614aad4c49aa06b6892622955a4c4b729445a05ae4944de2e92a2d927f14a10946a7ee2264a529a949f28daa8a58912c92540a345aa9446903356b81be333326e4de6b17102639218cc95926b)
(k 7 11 0xc90a94f96e11240cd4d557c2457a3c4f884a7cc95689f2b43da7440a6a5445acd54a64a255e1dc94a8e64a1e895bc4c106a1252892751a1ad32274a89fd4a204a16484ec3c3ac256f070952064a45838a94a15783562e2848145b255a1319aa2c64abd6a12a8d2dcd515e6ac5c899f45b8af205922ddaa8b0a5324d5458a53255eb544830abc46b0499add3ad7)))
(br 69
(br 107
(k 7 10 0x2229accc356220fed59acfc6ac5c16f33949331926ac5c4095164ca43f953112c8234a99b9ab11848193294495c52a3c2b49bafd2632512810a13f97e1452945d12d59ad6c20444cfed511e869d66a26a64cdc9ba4ad58b85096b3513e5797e8d11e4f89f234935fbf4ef1125fade534b)
(k 6 7 0x10256e9ebf29a44df2102bf2be535509ad3d020939ad3daa35443a055ead15e13544abe2621aaf539251024490da5abc3f6969ad3d7ec9))
(br 61
(k 7 9 0x21caf1351035b20d5f0726aa6a524a444cd4425128357c4c20529898ad6394b4d430a52ad57bbc43e262b4434dac957a9c2d531a3884a748496a7f192a79f92515f1721a4ea9cb5102889ab09ad92545c40a1a6ac24b511a64a9e96d7)
(br 53
(k 7 10 0x778ef4f94f56853a2e731fa9ad3d92bf0894f9920c68127c44b266a27ddeaf2527c9aa17f172d54a3f45a93e409fd922fc91a52c1468bf13e4950945d7e8d17e29b374a582fd49b5c6492542496a124ec5d4f5f899a4a3549d8ba12bf212b51379a92529e52c16b844a4c418b544b242262ea526a4d4c615a64cce528ba04409124f88164a655f5b)
(k 6 9 0x29cbf11112618d93355fd3c56c4c5b860ccd17424b5448c9538ad27494b048f2129f0da1833540afd26d7))))))
(br 83
(br 148
(br 77
(k 6 9 0x9197e9f8adcb61e751252fd228d10a184eabd0eaa39ae0893aade1e43cd79f8d72a86f4441b622d757a642d4752560e0614ee5b0f0b2288c33f2bcf625512c9)
(br 69
(k 5 9 0xb7244779fead0895784496a69112755b91ad704355a43632d79f87ed2dfe0da895786d1d57ec9)
(k 7 10 0xef6bc8c7e96e254896497ac11070bd8c91af9968f94e826a754892ab760cec192af368c92f5821261b592af15ad7ad8bf234a3af42bcbf368bf8389a9fa7560b26766b28e51c89d2c255833b879131079fa1f3b296ff6487f17260bbc4fcf9305fe87cec3688d77d2dae3246b91a649644c91a16b076495a6d21e64af55e7b)))
(br 158
(k 7 13 0x77a6d3b0bd9a84ea1abf2de767f9353fe42182759189dadc4d8f69d93b90a46bda3a0c165324451a3fc4e9833b099968754ea6d6e1ec37890a832d5b855276469b5ec3cad1e2535321366d1ee221d45ca15f2d7)
(k 7 12 0x3aadc5ba34a3a1e990c18797e7fb24bd08cb257e878d744dff3b0ea7c86babcbf4c8bf468f90fd465359f95e6d0eac1649473257a6b1f25e8ff568225fef96b91349444d257f97ef124a224c18ca75928b1fe555062333b3fc46a227c97aaf8795a2773f2270f112ff24a9aabd927b)))
(br 78
(br 153
(k 7 11 0x325f232512529ac64906779ec48dde2b51244df2c7037c3e26252911293dc3ddeb70c148d07949aa528ff2049da944097a45c8d065692120e60a8b192425293b60c9592bf1022245bbe4a509596a1292b04b611a4ca2457be46491ac1132a5358bf0957c912b70755f9fe77b0516d7)
(k 7 11 0x1071ae7b2244d8f9277075f86aafc4a8896aadc4ab05ae8b16e4da2626ca1a274b56dae264d54486b97e8128a8789b2ddae617c91907522dae5fadd834103dabe265f85911b4b6b844b24d54dc5c7790f0c2c94d89b6b86b19244d035b448d72fd8325))
(k 7 11 0x9b9fe8b13164abcc15f8954953116f231179b92a45d72f926a45d2a92b05ae304f915e0af45b5d6e890fead89d2c46489324a6992ad578af47889adc56abdde22cb92bc5c9833d11643d8222f3557a240a23dabcc13e8fd4d62e3bc1d5033545ab5ae22e9b88964a2cc10aaa446a902ad14232912c945983271124088964abc0fa4087f3a8db358bb5d7f5b)))))
(br 103
(br 77
(k 7 11 0x3e440c5c102ad3262e22e50484cd6a6813261a23486a6493a2e81102c97cabc1f27a9d4c9a581f4f540943391ab638484ebbc4e5ea3b5f2206127522e3b5177cb264e2750d4a4a2a52ed12e24e812bd4c7c884a06a68687d94892a5a81243454a5da6387af445c57a65f211764a3449d92bd0af92a2e817a84187aa04eabd0d522b3540ab612c7)
(br 157
(k 6 8 0xf51ea8abe44f9524e49f5ec245486ac257a2bc5793a4f7ca2f3321a3b5f25e952265094fc3c45552569092b5eac7)
(br 61
(k 6 9 0x3e4419ae2b4d78b8ad4f8892048a88993b5ca77cabc103357a8ad35ca77cb048c9ea838839ea83508c923b1753af486a0e8482b666254ad93be582ef)
(k 7 15 0xad5bc848f54257a132508ad4e502f515a6bbe55e3bcf53e583270af305f2212ad63c3c4d58211540cd51d29552638c95e8c72f5ea2b4bd305f227ca915af96b87acd483aa54e09ac1d1e1d54e44b04ad7792145cef11e76af48b97a25aad17a43cad40992af63bd4568224a295102ad578ed60be4304ad4f89aa05de5ec24d74b))))
(br 118
(br 107
(k 7 10 0x1dd6125a5851689a5845a94a6a25239d87b0ef44a2d6b2122f0708ba996e5a8af112b56a88bd2c8b865779ed73091fe2544ad2e524a53a0890a295a5ca4f60a232d2d151ff3313b274592928a9ac9d72264b91f50746494a4e8a9193245190a255ef9)
(br 87
(k 7 10 0x4dbbc26df3210815e826e535314e4a936637c89b1367b0f64a696265366777c3c9d9164cd2711a87cedf2234811edde13a7b3044da057a831128b9075e88f2e4429029b102897cb24204409134b3587c9826b093994d6419ed729f)
(k 7 10 0x212bd0a56a9eb2113a24f1f43e52f91f252d3b20c9991d326966b90bfc4e94b839fe4a4a5bfe42849292527b87bbc77a121ff21122efa589dc84f91293dbbe1ea71f27781d612ef0653d53e87be4d624e9f21287af44a61ef912987bbcf6b90c95e9f242464a2a2e49d93be63e2f44e9211849194be61e253211730915b94c3dde9b)))
(br 138
(k 7 10 0x2bc206129f29653a9e99c8431d922dc5bc8420440b255e53d6ec794bd4205331425396b0d1028698f099a85bd3e3a53c4cccc4e94e99adc29e81579212756f0d94bbc26d5e192c111a4989d23592af5384dd448b08f90abd6a0afa056e63a2c5ba743bc44d7d021448335c8cb2642af27623cc62dcee294b71edde535290fe9a9df3945b0666f9)
(br 143
(br 99
(k 6 8 0x994b8f57cae443d397aa74354c9319de2133b26d5221ef5132f10c284833a64a0a77094d8c945a556e89)
(br 107
(k 6 9 0x2b54a102569d5828b0994f8a5305174b22e49c4ec8b44ade1af121221ab544844a644c94b4d10d44b546096f29a5878a94c145bbc1028b4364e304a0c361ef9)
(k 7 12 0x4e4c92465298211d4cc3512f127309a590d3d444a72f993813289a0909275e30d060a9c4e98295b094d2652944bbc3d53a60be61e6b10d3bde223af13e6663e64e1929d2521457af153a2c3d64211d44bc61a779f23d50d25286be47ca764e0c6892f425a84a55124ec34448954ebe44352d25a95449294ebbe1e9b)))
(br 148
(br 83
(k 6 9 0x2f4772464d5828b122f51370709b57be44d88d16e6ac3696ef0b74586492aaf8b94b41c64bd57a52c5bc1ddef116e4da1a2dd1926d7a464b726df213ab71824e9aa7b12d5ba6c3d95e60d2ddf0f)
(k 7 14 0x2f44a93677adc778ef7fd3403dbd5035b578953d50d31cef5ba242ddde8b9213c57b070bd11aaf3092211aaf409453d56ef91f27791a1d5174953e3bc8b1f56ec11ea77a46608ad7c840abc4ca830f15ef526aa29ea5a8b90517791a8cabcb7304b587be463bc6b64345aa4660822ccad705160a46955bc8463bc45798ef515e35d6e0ca4696a9f1ae2d55aaf938b516ab787be69693))
(k 7 12 0x45c3fcc6bd1feef3e431a2e18d7a7c87cdac789aa7fab6631f293779ac2f60e0c960c85fe2bdf33b1523d4f15e8c12bdf28b860bfc8e95a3aae48ebc457b55de7b0b715e8d16ec92f5fe3d5096a87fadd171aaef1928eaf5e28b112529823d8b79d835dfeb74590720eaf8b8a514ec1121a6c1d7a3fd8e03dc85ff4d14a3fcf71d7789dabf1921ef512a4495a21e77adcca8cc75f29d)))))))))))
(br 121
(br 103
(br 69
(br 87
(br 107
(k 7 11 0x24a909e2137274cdaa11238cd449537218dc243c529a7a364fd572552912af195c4409b284831c503358a92b050a066b3390c1c9290753c3551b38a6c839a835507079085164e81356570b040a6e5e3c5219d921858959589522438a4a4aa6e370d)
(k 7 11 0x813c4d51aa31503151e263c44858819ac347b9e2102d5908f7928d50d540993258a89517a4c90264c961a24a4a921b3a66224a4f1434949aa0f74565e81869b44ae1a888409932585d169e9b10b4244192b4dc550242515254c563871095469214d8f96297e36fb1aa629214cd2a20499b549993385a54c52f8d529238a05093c440a5f214d8814ec468ca4d5026accd0707))
(br 94
(k 7 10 0x50a56171f04ac8616fb0a98492712b90a541aa95c85432585b5c3f9ea9a9f686b1c2173793a3e83890aa51e2170913584c9c84a171b6ba7c4ad1f9082a63e5bca97dc861613b2135d258484e9ab25292929256bc264e14592c2c256570d7b8712541f75f90c96369b)
(k 6 9 0x2544ac850712a628fb77c550907da0e952984ac54ee485070f999c544de6b096b8838a5205f63edf23e5df150ca3b91e504954dc458aa9)))
(br 77
(br 87
(br 79
(k 7 9 0x44c73127899112061e21a88b5d138dd04ac8b9499274851b9aa222224866a6140c944d51a4d57a24e89cd50249daa48440a4292b5e37091254a51b1f2accc4e62423697c7a88a6a96d020da5f1cc5b0f13d902254e6611fe2299)
(br 94
(k 7 11 0x24af74252117b97921496870f2168385b42d09939274b44c8de25503210de3264240c961e0ded78dd4c27461a09270c24ec3c3093a6bc6e4a214a927a4ea06126312587a1646c93a37096ba9e2172146df73f1258690dbd92107d24a8186bdc9289989c9cb64944864b0d3ee372b)
(br 84
(k 6 9 0x424fb24c127899be8227f1b7dbe424e12d51116292b3e62a22488b14898e3159a8525138ac25aa8111b4352a54ca7cfc8d8b72b8a8a9a7e95c55aa99)
(k 7 11 0x1155147aa6a6a8f54d4d53ed045085d4ec9444c6bc6e6b0905b1d85f16c571aa6fa992924315b6a648692146887c948d8ff2b24a4d5f721409115052d3c496a52790ff2b11a147949ab534fcdf214ca54a292743d1b1ec274fa3692a6f226314f55150f3ea068221b4120e898a249c8446e57110de18622950571bea622a9ec86da814c8afaa60fb459fc6df6f9))))
(br 123
(k 7 11 0x132f9226a91f24f87154afc8ea5610f4468a8ea65f24a5091032510b145a8c4c92a534339a661ab9052a663a0852d8fe991139a90246cdf418682dc34a0844d0b39a3699a8d14a1c3e4a435251aa4b61a1427f9ac4e12bd)
(br 75
(k 6 11 0x10d0f24a67e26a4a8e4d58d93a46c8789d8dc364a4441c93b1b7d8a935612b90ef8d94749e262561e46cfa49c90c6c8d93b0f928b9147a2a431b7d846d43252e449e421de1f1324e4f5318dbbe12bd)
(br 63
(k 5 7 0x1131de84ab43be12bd10d5684094278c2484a757b0f)
(br 57
(k 7 11 0x205f684bbc295de44d8aa90869f72f51d3fa2889d1d1f4fe423ec868a54d612efabaf43baaa97848532223459fd063e2162ae6f86d0455e6b09778f92ae633bd3f7dae47c9154752d4c89fa04a927e9504aa8b1f8d88ed0e7e9921a4fd3f254257213a84db5472629ea8a96931928811be831f1412a898d165a0c3254ed0d7b0f)
(k 5 7 0x99424f90ee7c8794fae450626315095caa446e4a56cb9848449034114b0954889ab7094953abd))))))
(br 73
(br 125
(k 6 10 0xf913a56bbc60aa62a3be13331727c8f512a54ae64245656af0e618b2b5784698aaf7c8448ce5791f7b2427710e57cad522fc2a63ab92b5df1b)
(br 141
(k 7 13 0x13a4350954b1c908b92b5f286c7c1f46295299888af2a61b2b15e12b2b11d4d51a9f23a7c88d2866a775c88498d5a132f96284d643095484964e14c779a98ab90ea0b7411dd324d44d65e7784aa58f131f2424c54fafc5495a2ae3e932b904aa6552c78681d63a2366ab91355cb1e12ef)
(k 7 12 0x63c3c998f92a61e7b22688a1215e3ec4c93a6e2e627094f8bf0773d5722255f139089997f1543c568631dd723dc3fab49388d949aeaf3e8774cc4df2090a6aa135c4d8f4b18e31c27d73510af2e532f9939352645cc95ee24b2715b3304d50333419251f5aeaf31c5693292bde2a0a93fccc569732709497333418f124e90ae5aeaf132266955789954b1e2215e54b1ca8a6a54bde1b2b)))
(br 65
(br 87
(k 7 12 0x494638e231d1b094cc494b6869f28798e435ae4d53383cec35e12204fa13ed741e42242814961a4cc93a4a7d1356bc257b0b24e858f78692788863c44408b9206168898f2708d2058ef792830a547cc544a89563c445e93509d2062b0b4ac1e672b09aa048d9084ec55f209d5cc857a2849544c9a91b091024a88d50c558efb)
(br 99
(k 7 10 0x12186a1e1eb3b8487ac25f6a104f9274ec266e1094698b3b89862bdd0d0c54cc46565449d425f6b921e454889ec629de4464e5b4c895c46661359d9fd133be120ef99a469fa1d3b44c475de284819ac25f6ad)
(k 6 9 0x2b47d8711ef0b868fb7cae486a1e848a51f4409921af6552a661627f0b21677c25f6bd05690b5e9fe4e1828d0a55ec2cc587862ab42051a62ae5ee9f14a1e30b4257a2169d294f918a85a7deebf)))
(br 87
(k 6 9 0x1f24d53ead0993f93ea10995c9423e44853abd21662a7cbf0708d5e84b91ab95486297d8efb02764e469f4997c884a749928a7d212895e9111433521a224a11f66a19489286430b081509fd3ed7)
(br 79
(k 7 10 0x5c97b251274957b09282236b9142bd928ad1525cb543c9e25083f98e8928af613351527c85f97262a65259490943d0b21ed518a87a1a3be1285df6822e442e367b98e7d13744c7f31d5a1b49ec84c75cc266a8114162895b1d5a3dd7e24e8da1e7d18a991520eb1b25cc79ac257311)
(k 7 11 0x4447da1a4acfb88935102ef84ab451d3b7d84cc6d2b8691526ed58486293b1b0951966e19666fb4ae22a91ee1de7f5083e8e71b26e95bdd52bf1ae8986bc24fb31909779133bc1ddf695226434fb4ad8e8f548bd2270d0fb8ea1a84bbc13590bed09a8aa47a92b212153478da1f133b90d17b096ba75720b94ccac26b1b5c92afb21ad70fb7ca1a3e5114d55313192858fb8a84d4c9a0c6e1a84bbd5a97)))))))
(br 99
(br 98
(br 73
(k 7 10 0x11b102af2664a236af94c0c8988ec6ddf0f0af4689d22ca90fa45abd024cc549b8a92be565f822d02af12b99aa66223695a3cbf918992a4b5106af16abf8ac44226265f8b5274d640c578af77c54f60af2d62aef4589f15e5ac4c5495e5abbc5aafe36f9)
(br 69
(k 6 9 0x17c8a9f28f88a64113134fabc4dc831ef1340913226f94544187f959f64b627114cab47893529f1d3e5ee4ccf73e62211b111353e6fea7c4c5692a3f95efb23a4c9337cbbe2ab7)
(k 7 10 0x12b44666af115446562455ab711b7ca1e88888cac8908abde565fa064a9f10f7ca2a05f94623159588a9f288ab444df288aa48a9317ca22bf8da64205118a857c556efb098bdd7e2bdf615f253e606102af0834097e9f16a102f95fa662a102af25617c8da1d7e9911b3dc839b85a9ae560e6f75fa7e227b)))
(br 123
(br 95
(k 6 9 0x2749f2648495e8d10946932a9262919f20712369f178a85096a4c8b59ac565623636930be3893e568932869591138a648492b8aa228d57888a2a831c5527b)
(k 7 12 0x4351511a5691b4ed520b79fc351595a0c127255c96a3f8b52b66a11d84a1a889ed5226a54c34578c91c48d5a846932af1924c8e246ad6a21325a9ed522d41f51646d3d6f1595a3c2655a27d521fca926a8132444a355e4ad6e16a5b9ac454f954c6c47915a78894555f2b498b5284ad038a54a12255e56cd45683ea251e1f28fa7add1713))
(br 138
(br 73
(k 7 11 0x2650609588c5c9947aa453d27a8a36b51554848b881929325ac451eaf12b46d1e2642669645a556e4b49526b095484c912909428f5ac4c46c9923b095493346cafcac95a555e2a490a649511b6aa856aef29e20c71578992d4a129e8496a0e31b57a36a21c4b529e8da12a19a84cc6cb52568da85debf)
(br 63
(k 7 12 0x13264abc264c94465a57ad45a95e56a2c648af4956e2dd32830d5848ad2dd322644cad45453240ab4b745c4c22d324a9420e24aa3c83548409229520c6492a89a2d5a112992b4b787cab53bafa2d6e17c4ca3c22240a3499a4ec9479ec1933146a0d5efb07da128f3d96a07ba3a34a3a649508145a855e3ec7d9327b23a94ab23edaa8b56bbc2a51a1533b4c8a89deaf1223bd32ad065468e277aa4f6bf)
(k 7 11 0x2a4b7212af0b7929332b3bc54932bf0ef5b84aa34c957bec2a299132bf5a8bf28ea69336abbd521928d2a44cbbd5e7b113649135687da6438b255e090c8d6a9977824b274792a2555efb29f1315a4abbd6e8b040bbd5a28e84a668d102ef2b664bed5e1331311199cac4adaafb5488d32435499a3bbc4451e444957d88d77aa4549dead3d9131aaef03e64ea7a3df61ae260d71377add169d)))
(br 78
(k 7 10 0x494f68f1127ca0c3e62645c81c951ab908344ea20f945c4e4ead1127cafc7c90fa7a4aef07cc4d16b71de7d92b222fb4b90f0d7093ed124dc57bedf23bc3bd72f94984464e77ab484add161375495e8311a569094455217254c46568f1022ab2390838abca988bec878bd84bbcf733)
(k 7 10 0x11b4ae4649d12296224f58dc4df28f13210f3c6266d2252ab708d3bd121de7b11a2362677a2446d6af947abc25e2640eb60f55abe63627caf2de5640d2b1f31b77ae43e51b5a9032072346d422248dbe55ebf)))))
(br 95
(br 123
(br 77
(br 129
(k 7 13 0xb74091a6d25a46d2d48e7a133159588198848902b7a49234a41b4de46d6a89246da5f12384840b562a4c5238893d1f34122a88ad636710a92668248e128306d51662919457cae42d430a44a2448792254a122a2c542456e515234e97c8928a3fa950213aa52257a22a9fa6ab7234aeab22de829928a8daf494a2a44b54498fe62a94db25)
(k 7 11 0x544b516b0b0d5848f13548ac6d6b35123848998a8b94d622a924a24b2384af42576992842e4a818a8358b95e8b940d14495025e9fe7f0d1450fea29730da091b28b0d455321730d0b98fa37115abe42f56a42498d8cadc6cda14a5c88aa84a90ea40ae4a66d172206e2913988aa044c96af92f438a4aa514a5e89aa95e227a816ad6cb62a4315254c9aa1e32552a042064a1c481285aa4fca578af4ff17))
(br 61
(k 6 11 0x7f284a526aa198a2d32b50e4a132f1356b6af07f5687f5087f52c343f89323499578869149952915435115abe4528869fd422561c512a557af45a92517e1645c7ca22b562a7c8d9094466e20e1aa9)
(br 73
(k 7 11 0x1430c157cd4929730b08d8ba5658e169f0fe256b72567f29e1fc40d3d4592c2e2b0d29e0da26a811b51a733589ac56562848d8d87f2636353c9f28a53e6a9291253e2a45582811319494f8a84c54b4f262af929b6170322e28b0d16f1521a8aa651726e5cad65623636f9)
(k 7 13 0x2b440a74408890b740c5676991154c888857da491aca046d9289ea2a16ef192cec2064b0b84a940ff254254b0d11b14b3b4cbe48da162d8b7314e62345b98a730995b9256296e769f09f266824466642e12a9))))
(br 129
(br 73
(br 133
(k 7 11 0x2224c521237254dd4a9f22a44935455828116a3550d45460ca55a4344b4f54a6d12baf90d4266e1829d10d36a96ee486c62d44e9aa86a969e4f15a45e2a43478a1a6d529fc1ab4f8a8a5a664ce9f15224c140886d7c455aa86d3cdaaf)
(k 7 12 0xa530416af93f9315b88d3bcd64c44c533514d45aadcef95a3606d57cc43fc8c5aa2ef94dca47ca524d4a578891a63253e6362048d95f311453c51b3ba948b9325abe622c51253bd3313b4f2794f0ad275028bd6c4d4c5399ae9629e27a813fc8c369021cc7f77cbd363bc56cd4409df251deaf8d5928ad2be9e7d2be77a529915f9695e15ed577ad6564c48babf250db091574dac636ad63715))
(br 77
(br 133
(k 6 10 0x1524cb14548d52656a4ec548b96a6293aa5242426d2892228a8a5909452467e4569e224a51aa4ed3e4a6718a435212d512af286958bd2064a4846a9c5258b93121b2b4a67e7f)
(k 7 10 0x92a04294b65a8b72a44c992af0d577ad4ae19cef294b53582067b1742414a5b2bd03254e835532529b4a913f2764a84a04ff151025291b45df216a8d29494a641fe2e818a898a5a578ff1753e22252529b4294b6578a53fa064ac5))
(k 7 12 0x1327f040c9612908a588ccc4c93a294fe1325296c529ac54a7666234a5264d52749d9fe131522a4b6222949915f119989da94af92b14278a514b3b1154ccac8accc274d52054b25af9114350901fcbd1b6ef511031108144cc54b259b89d12943515488fe992220af40d562b331338ac267f0b)))
(br 87
(br 73
(k 7 11 0xa7c2c6291b2e48926729222c5988424b99a9eb0b31582304a7a17294362b170a5c5ca7871ab8fb2d66b2b8a8f51f636c548b9457d8dac58dbe47d9158b89ea62226872185898c2c6a93d1848d409f71542666514a2c54f92128a8fba290999d6c98915a29154d444ca47cd049c91331ad9b636ef)
(br 98
(k 4 5 0x2b69b3bc8b9f68dbe4418fb8d9e2a5)
(br 78
(k 5 7 0x4552b15277c6c5e90977ccc4267e14a40bbe670b0f94690b224f9090c5dab15409212257a9b)
(k 7 12 0x24a3889977c844c97af120c51dde2f4819fa6c266565150d5492b266a5c5c9ca344961695a648ba6d022948d050d2e1a99094d1d329b77c544d8998fe41cd44c92164a6d0246cfb295521064da04409474da64a57789921a90a948daf4a921a48636ef03bc9ca6b1740c5477c86c62d6369b24a3bc486373f848a599a0e1689))))
(br 141
(k 7 12 0x779374fc2c54888ad53ec5092a129d3154a14a9d09144532c554a0c7793f3bd6a4941b5de4f953152422f4ef5ac2d122a452af53a3e4a962a6c3bd4a10941c55521428116a52bbca924b1f4d85ec2444666a91f247d4a9b0918aa66ef4e8c116af91822127da6677528c14fcd41f2b94093e9b05ad5c5ad162aef498a90a554c44295f65abe58a73)
(k 6 9 0x5b1aca12950b1e26a8e65094a7b023af152a0e16bd0e29b92b42d06a9052b549d8583ed82a52744394329163858937db562a494b52943054a49a7612ef)))))
(br 91
(br 77
(br 123
(br 129
(k 5 9 0x505252d48f21a9f1f23696aaf0c292a125a8de24a9492514a5b409255cc450d4f86d2255f43)
(br 124
(k 6 10 0x45444c3412b1f88a2612b1f4ae1b69040c5495a7a449185cc36560733ca641b53227cfa25640d3ce741051a7a2e274513f4a94527e4b6f695a088f4fc4a98a9f4cc3c8990f12313948914461ab5)
(k 7 10 0x4441035b88c7c2068b1315e475294f8a2abca293292a7e1613240d145aca42d93a27caf94a562b2b1022830b3a8849167513a814b95b2d24fd169544a2a12a45bc48123e92c454b0d0c25163a7888b28b2585941494f187892ae4a1a26f184840a94878715aa261abd)))
(br 129
(k 7 10 0x1f3414944a8779d4954ca4a5aa4c42477ad4ae4268e43cef28a43eb2814253a1df2316b2b49c544456a2869356e4ac5282629092430d4484493b21528c513f43cea44d050998890bbd098a86bc9ca1c3e4b0b)
(br 135
(k 7 11 0x47c8fc2c275078a84f96e1611267112972763e9511f4a8e627c894552612e952042823ea5d2ac92953b0d0e65053a287212249d85af4ad8974a84aad44ad3e2a29eaf12a3ba641ce2a56e52b54989502dc7d2b414e8a28813ca644aa8689a3e2beb7412d58af90b62126d294e64b82d52e33d8c8a892ca6167344833d6d0b21aa2c5419cafadca52614a48a43254253aef)
(br 87
(k 7 10 0x1073e456d3124ef989a4c4c9023bcf95a88122c9551e4225455e561f68a3ee42814e89096b6349c485022068aabcad271512b3be2a254bd22a9f93f3bd2e814e878a2b571e2b517a116713bdae58d2b2144c2c88893a7f0b41c1f75795c55024ac40a224a4b9514b589c9df2c5)
(k 7 12 0x5ac345ac5488840d164a3ea129d0953bd6a3be130b18a2430713aef20e2752b779ae2a4349d26a888952761af128a245218693b158f8f15144cc849131448a4289145379c4506420a2dae0f2137a5451446a44b58a9452249d90bbe168b0bd0fb2d63e95448bd23e954e889b14226f94788123c7ca429d35c54908957c8f927622514a2a0490a762b1f11237844a04f14fc2d1727)))))
(br 69
(br 98
(k 7 11 0x42c7bc7c23e4e7bc4d070a5306162962247492c2dee1ac830b57ba3c41a2692a044793a958acac4cd3a2043c902a5a28a5c2c13a8da795f3394bbc95a3e47c409832989853e8b137b88316aafa9e8f095a796a99c7c1ad3afb0e240983132562d67e2044eb0666ef8abe413f0b418af2163f9dc8f9588a9fc1e29529cce0e4c4a68819a93394c55df03)
(br 71
(br 123
(k 6 7 0xa7be453df3152770d0b549430d3e2a47d4f86cac1b4fa549353e553938b51533b8f844ad43e9b69f13)
(k 7 13 0x7cc9c938f981852c85113e63e14b091f31114d90a230799a746487cc9d2225c295f665326421c48195e47e4f215a8a6bbe664447c9c4938655566664c8477a453a4d4955b4264a52055e6bd242c2536defb908a5bed137c8b51136195c9c484f90b5226427cc9df68388314a952b30d95a275f1f2449115a8a4d854599c7cff15))
(br 107
(k 7 11 0x11340c889f299878c1c78c35131f077ab502112951129f1924893340ab65232448903350ad48ca61b1524281844a7cad242819de9525629452c960737328931de89398ef27c7d20e52a2aad14a2963a2966a7aa2a8940840c5495a2b0386c2c4352581a0e41d278f8c140e161c4812b49fbbc909454867e6b8a92527eef095839157c82353d7cc5509779ae669d)
(br 86
(k 7 12 0x8aa4e7f0f19fa4e3e4d62227cc9c9394a6b4ac7c35c1c4a9157cbec434818a83c67e81cec27e899ba3e14b374fc9c3c60eaf85840c2d1543486c7dee831e249e1613af98f90d27457a062a3c4811850923ea79adef1321213a9113a0cb1d4d68a94a062aef)
(k 7 12 0x23e83a26909de41c44e42ef2aa6448512af10385a52652424ee3e2bd3f2562948977c0e1611364c862a44c448cb1f7bc3442cf78992915f218389fc2c9fc35078fbc494a1699864cfc44c9e3e26647e426935869245293e490b25de9d)))))
(br 73
(br 125
(k 6 10 0xc14555211e4ec55f3271de9708aa5642135a5c55274cdf212a90c2c4a89ad1503159590b1031509d056d85458ea6a818accddeaf)
(br 133
(k 7 13 0x7715e424f12e64e7ba7c4cd5e2e453c9d2e55e9527e4e27c60a2a957bcac27d2e60844a56af4a89f07d4fabdaf210a7c555e29f157bc342bd0609d9293784a7ca3abdaf03044c842668e2d69e103454a667155792521a891092d499a3c56062e4a7ca61eef)
(k 7 12 0x2060e64ba7e2627caf22a27e7a4a51556c0daf4b2661f32957862a3f119384793b2713a3bdf3330b6a2893a3cef4ca4a1277ca3cef5a92928a94be451d0294a8aef99abe2a1724ac940d74fa29325abe44c96a4949d29f294a8992d51f151358a94553c4aa64b57cc35ee0b539abe6b8f993a3c455ae9f21a5c9251d8b50b57c92d1e455aeaf1298abbe072b)))
(br 123
(k 6 8 0x99be50d44c2a49f8988a91252c363f3b13f0b0a92561a99885c7515145a0c35324fcaf282314859b45b40a7e4b2b)
(br 98
(k 6 8 0x3edf32705b304294e70b77c3c22b0b7790b4542562285cce56255f6af12526457c46562bc990f257c961703)
(k 7 10 0x43d333ec4f84aca44cc367610d4ac9454a8a94cce5615e95434929332b0ef999ad121fc44abdf715078a657a43552294994f86d434a91e29f5684cca481bc49f13f456070d4a825582ef43c4253e4c9cc2a532505094f90d3c50913ec14a9fc548c13ed094aa5cea13f2743c7312b3f92b5797a548af77ccc948d73be2a25682435154c8af928f184c0d130b))))))
(br 87
(br 98
(br 82
(k 6 10 0x262ef8d9e213377c6cf13dc5c44878cad064ad1e1ec8d94ddf251023bc54a7424e95d14516563056177ccd06818a91118288a4e36fb18222677ab442c77ccd5a830ca8f40889c95e28b)
(br 70
(br 124
(k 6 12 0x2d42e527170c18a95f88a0c98a5295a36418f645c4d0722e879358d8813062aef26a98a2245d029b04cec2818a95b1519aa72934ce36fb)
(k 7 11 0xc11e30b1023ed83151e30720e36c4449845c750246c818888a8b9206169b115409831341e6a9f1e283860a2c81237117d88aa04889ed1e10f949733112a41e6af1444878adc3e3a9a95b88a0537172368a91e4d9158385aa67079483da3c9286d45c36d3d029b1370788c0c304999f68116a8f8a8790493e90745a0445b06520958dcc43d8c2459157da063aef))
(br 73
(k 7 12 0x1c4c12529e972608ef8a9151371740cef22a78cd4fa3bd164748b87f515337788d8ad99d866b157da044a9721c4655488f05b8ba6c83083959177dc550311206102b9879170f28f20c88ad65649c43c51e6b1ba09f51722cb58991543c45cf228a825ac6dde0a5cad272b29accd031513960a8247535504f223a9ad549ad04a25ac6df6f9)
(k 7 10 0xc10b59a85ccc4c109d2e627412d4ba4c47312a3eae4a2f91364184ac959a682835cc44a2a0e0fa51195de28a7bc4c19616ef458609f3130f789a1e4acef85d04456561b50f44c950608a2dbdc16e2e4554149622116a2cad178e8a0ad2513c66b0b22e929fd3681))))
(br 73
(br 119
(br 138
(k 7 11 0xd515a9915a44ad48da564e93211e6d528a3a65aa71038a3d4a23b1b12b294c8a9265ab311367d8b5a390b3ee661ab5f129356663e9325ad1c4ea526ad5e57210fa4ac99479123ec9d0f228a65364cc7cbec849334709b87894a64b74f4a85263a9acb422ca2a9e99a529a986c251133b09aa949955a81)
(k 7 11 0x5c95b1d2434d294f921e43e9a1578dc3e6244d1704aa8b5b4dc3c9a8b9a292b1b7cca4ada62131a7c960618498a642252b258789aa3ab946e121f4409326a86552a54958a2d7d47328a6994f61f44c8fa5f4bae498a6c52a62a6a26430b))
(br 107
(br 133
(k 7 11 0x1848b1f4b993a7c8ea4a4e8956a8c15c845a55250ad3052b338acac9984092b15948c15cc5c2062f0d26a6a9458892b29f338a814b45a7cae1a222a52053192c0c12b1d408976a932132b92244a9134d2569eb068212b4aca4a24448aa0445552d508937916a53284ca2e8111344a2d9321)
(k 7 10 0x8bbe4939ea4d5278992b88a1a286ad9371781ca44f9291030d8b84695a11b174093f4b3d8d52526aa1a89d2d164356349d032d290c5d3612b3343446b5492d446491a8b8710a29599cd499881a293a6ac9e5715))
(br 125
(k 6 11 0x222a93e425447552b995a2e28a951524aae6430b102478518da4214f57c9ba491b51506a91114d636959589acad3346c4793a585351835940c9df21494d52a4d8955ac6e2f15)
(br 77
(k 7 11 0x9f1aaa912a648f146c8da1e81ca6b6892563c51b8b8a2d3e0646c9f1e28dc5ca2a9f0310b8ecadee27c87c5ca2a1f0394cc42d6362064e40e5643e9e16a31d1c4ca2e5456b2b21ab4a1e0f295a29292e422c356b4f7bbe497a52909f29a86ac9c814f91327c7ca22988ad96d03172b685c0e9e5148da922052b1712a44503250a925481968f264853e4ea8d14a2990f2484da4f8994aad65715)
(br 71
(k 7 10 0x12b352a44862a282992d5f2630f994c5c2d62a5044846131ad5f31b1325a91a4a51540915549ec4c9114856a242b54689abdc8926b154089abdca52362425ac464e9ac552a4448a9f488ad44c88d2656a0f73fad45aa34db511177b851d6b218ac9df214b111177ca1af7222234f9205118b8794cc55532b)
(k 7 10 0x11a890811c4c19acac16af993889116c146ca416af993851234b59ac543c62e4561a2d246bdd271164cc56564ac3091a8990c2c8a92a7c88b10245c54c622a81194b53f845cad1743616ad1294563649c44c850d85893c2c7c8d5548f92a5724451522a88a16614accc4f88d29488903154ac965683))))))
(br 78
(br 77
(k 7 11 0xe290aa49289741e427b88b96c77a2e7f24b218aa047c8adbdd1522f2902ec56b643e07111eaf910384a42d540a3424aa1485de0d590a1a92c2c6a885d3d5b4962e7dc5502c9030c268e1f721495921126114590bed0206fa0a1292a24973e5eebd)
(br 65
(k 7 13 0x1fc95bdc6497b0b06494b0d2f6266b91524ef71fe561ee1f64f2b1ead78590f10252c5444c2ddf251032070b6b8888a98a88d7c986564547c953111eb218386aa045e8ad408f964985df3320e23499aa4f635e3622a81295de0815eb5c4094aef85c2414aa988852aa4ef8a852aa4bd10264bbe16fb)
(k 7 10 0x409f2ad0fe204bd998f14853385c1cfb1922e4995e8d5294b90d52662a52a231354a3c3891a24a93a2a813f92121a285418ba062947d1aaa190a0490912bd85b5c16e8e648a53885ca34a511ec99087d1aaad4088aa04a389cc552540b548684592b2542ef)))
(br 123
(br 77
(k 7 11 0x152d52f440c8ecad333113227dab1513240888a648aa0626f917a0be9aa0436a344a911a2a4a999888110f2d6528d151869475648195a662a21b412a3170a62f4fe26a93d052a2668b1306f4a851a2837d157a46d3c4c95195a265cad5f26105f16c954092b1354ac5d033e51a47494c544a9031725a92a2b0312a40a3a8ac34a096aa8be5321f31b1095a551a39473889540c357a89)
(k 7 12 0x9f102a107146932529155087f5692714a951fd128b0c2113358b899294b57c97a2247f5485296af921abd08a3e8c23e4bd5acd45ea067c8f98ac9c434e289aa65606a9b5452d62b272a4868a53262a7f06d2d64e2647ca6ac93085e90252c9cff1345a3c22c1529fb095a611023261a7ca2626234c91e2a509ab24a545a2427ca96a8f911d99cd51a085ccd2a8d1aa8aaa50222aa1649865683))
(br 68
(br 133
(br 77
(k 6 9 0x5d0da4d53e4088d9e3354a52a8d0f11430d2e90da384856992d049292b1d40a643be36132953d502bd135496421e286a429945838a342ab218a9694864a5d4091b12590c357ac9)
(k 7 11 0x46a849f2f44ca365a521868a1264a52fbbc296424851b5e8436267f06520627214f9094551b14a295332177b5c78929434f11924ac86267d84f62a9aa049924a86b2486a95de294ef25286c4dae8b08d4a93e548c91524accc4f92b25308f115340b5c4d57a4d51a5289a98502ef8487a95281102bd08150b24409e2a54592126a64c55f683))
(br 77
(k 6 9 0x1fcba811214aad62fa574091311e4096b5b9a9211b4952064a9deb5a3a348d96d54d02102f9b58ef206b2254ef242a8be68e991214c88bd5d0f28f211fd02c9)
(k 7 11 0x11b41d2b3bc54527959df2521a14aef8dc243be662a44cea6ef40bec132559391749d5f4688f35cfe35d3e0a589a3d5229e0c3294d6968113551d028d23aaca8e9921a8da95de7b0fb908e229552242a57786bb24ae2a49494d46d4aef998535dea50ef4c9932914a64c34fe8b)))
(br 138
(br 77
(k 6 11 0x5692a810511c55227d4222ead28502d51422b502c928e2574723c4f9113e6da81a29252547ca2e92d44a3bbd27446523261a1c56d13f130b5a3bbdaa99)
(br 65
(k 5 7 0xfb047a865222ca96aa341433b6aa7c4ac77bec508d28b4790986850a2daaa5)
(k 7 12 0x9f0be77a64838be212816b89943499b55dea12b6958a5222997c90d12b8bce50245cfb03ca64e32b44d52204a124a4cd1c296675b15a5094d2851a234a152933204a54cd2dde8f15a142813560e7d84fd5752d02869aaa10a16a902ad7788d32452c3456a0441d4229289a848156b55ae284811024ae229915a7d92757e56c9132256c9349021b4652567da1a6950a951e8b)))
(br 77
(k 6 10 0x30af445cef19a644fd0223b3f4343be7f294c97a205aa6d117b185e97e7e0812657a5f496061f684cfdde7b19244529435324f529409631325a8992d6c73f6a91712a45cfde307)
(k 7 13 0x458fb41c990a5356268b508d53c4fb44d2a5f25683935494a541c929950d24a83b54f6264a53552a2127b56bbc306528693141daa265091026ac9c818b59089ea0f216aa84f6d70955e8950c14abc483b551a41c4d5e2c14f8d54344252520e8b6a9e28693486cf54a83))))))))
(br 77
(k 7 11 0x9d12a77a2c970953be4e42d15819fc86a4e8d86a9fc27509435253fc0c778892953f1b85af493a364a9de254ef0bd2652a5654177c6e1a22c48592951036abbc8890d52888a559209fd2525819c4ef6a9fe2a24ad51de3bd12434869aa8b1e5093fc0c4494a4f9215048977c6e16b5)
(k 7 12 0x1fc931de49d0349ae4b51169389d8dc7c4ea361ec8b4a51b8b87f84852c341e48b50b556b15135848b5212c1126b9908bd10629516c10ad254f64b88345a042b516295065ea7484a4a5a93ab99384bcc49894abd2d48b89ea6f094188ea2452a0d16c18d8a50899a84ec854abd126b917a9094a224408755cc266a4a4838ab06070b)))))))
(br 125
(br 99
(br 65
(br 91
(br 98
(k 7 9 0x51d5312240cec76902889f3632a60a248d36c65f0a2455020a240a252aaf0af40840c74919ef1148ab44ed231277ca2b5f3f8973e4a4a4249df27f2f68e911486c65f8f844a464bc85fe22721455de99)
(br 123
(k 6 9 0x1db3b17c2c71faf840c7e761ea953aaa48f93b1bca21fc9aa6240a3c8f91f113aab423f312f91226d130c98fcee2a990818a92b0c98aceca2af)
(k 7 13 0x1eb19054af66a7cc4c7abf48993526a4ad36c72123256898d1d4d4748ed052b091524c857c4491324994a8913d55a0c9569327f15a464954d9331f15f55d53535474dbbc4ce6aa684aa051d32676af44c542648fa6c95029b1f4ad8e420a397ec69593a66898c89b2bc7c92f63888f91de57a24a3c46061de910af44a54a38c63a8559daa499a4e4d931154899da662aed)))
(br 87
(k 7 12 0x40b1418b3540c5462be47b9da1ed8a511f24489d2b62a22aa128b2488855649f23240672aa8592898a9193d4892a4957683dccd8a1428dc553144488a3205528a862ac97ba1c48519648989f244c6c35a671976af450e2214cad8a8f74444d5931595943111629ee6622264d0c254a13790246cde26cf)
(br 86
(k 7 11 0x4447b20444c7c368875489b3bd03151524dbdc3e53a1fdee18d3b26c4ea3c7f8ab2488a8a465aa8f8897b9191031d44488be58a0a8bbe47271df1326c3791e77dde2a990f61748acd5234450e8989aa236313348e32425de7ea1c77a6a8a9338ccec266321d4819a9df13479232c689a569194c7b2227ed0d36cf)
(k 7 12 0x19c26ca633bd4d50674488f47e469d02ab263226d1d1192acd48cbd612cf12b3d59e0c588cac5ea224b5f2f54e888bdc4c9fc989f2274c53b4cf1f1ee8987b0759194e12cf4dae4438ea5e91f23e7f98c7b4c8f7089438ea46c67274ed5e8c54cc7c8a8f923f23455daef1fd3618c9913b3082062b3b6a9154cbdc11b3b21c2a92a9930bb44462a7c87b21daa3543892390a23154c8f90cb235ea751ea9))))
(br 77
(br 103
(br 86
(k 6 9 0xf74b51b0a7231358d91ba189920451622849d646b908ccd63613240c5443c6e46ef147426823e53598851e6b1b4b6226490946c98c542dcb5324c53526b1b424a0a6b2d1929ac550313)
(br 92
(k 7 13 0x769ee7532447c7c6481cea3257ea124e4913263753064bf4f78b83cb243b522444ea2ca9c97c476498e3743135326427e87547521889254d4aaa6a7584826a3a8f351595928ed5d3f125478bf478dc8c469322652214ca1a8e7f1ea8f3a95146d9313)
(k 7 13 0x92a268db2450d138e848446903152fd4c408234e72590a374344d92af0911d62e1029105f242ed8b8a61c63675a99111fa90c5c17cea2447131c6e8622a9910e778994ac749107e29a36246da0fe2365b2868d98d2e50ccb493887314d2a46dde759184ca44908a626b478d9d626a9)))
(br 123
(br 145
(k 7 11 0x4e4ad24a5cc0c5a9722e55a2b5aa264b5222b92f4bf3f15a05ad34ad9fa64bd338ad2a26d224a497363479352552b5bc7c4e8a9264a11aa4ca46da2342a491b6a64bd38818d428d122992f64a3b4494c23aa643aaf572bf)
(k 7 10 0x7b2e48ca233f04aa6552265733117a4c8bf8d8244ad9acfc40a22172bf2bddb318bd0c4ae3288a4a3b5111dab92bc1d622445da992de6251cad0a92ddda234b79acae2b03075474915b85c95e8d28e990d5a395e8fade6228e5bb545bc742890246cd62b13))
(br 118
(br 129
(k 6 9 0x4441c5525bc5488888ae4b7988ef9191b051a3aa451ddeb78acac2da5f254ef5a8ef25a92a657251c8abbd6e9111b988af9288dbbcb71de1ee4aaf9089dabe2ac9)
(k 7 13 0xff171525ec7c8bbf44e45ab262e4acc98f8a6c5dfa096c7cc68d11f98a563be5a9912b4b532a92bc48992b78a848c7c47e6223f312f9deb5262b98dd4c4664e2d4af9087f2225cafc8e92746d92af9888cc9d1b7cd0c649222a3150ff213888aa64c90bf47e2a889c69247d2a11a4cc55de1325ed1d1f11f3a8a3a64fe71115a3a3f490fe8fa546aa2a8dbbd5207f326a2fd46d7323))
(br 98
(k 6 10 0x914448fae47ca228eabc4763e48e8e445234a91f899473e49584ac6d2da3c456a10348cbf4747d72454f91fd5a991474562651e463e440c555e4548ac8c8a93990c4e3eb7)
(br 138
(br 63
(k 6 9 0x204b507581a26a910289ab48ba8e51e76474569033b1513e56b478982d8a2a90ef959110b24ad368eb505b285dead91a640994adbc1c4951fcfd6a568ad15b512749dabe06c9)
(k 7 10 0x1aa4cbbc8988777aa412a679a9476a85c49533d1d32b526a8e91d4cabc254ef918751f2912431d89848d1e06b708f99c952268b5b891a065f44c48e3e955a898a77030409ac679dc4d5ec91925b8812a477ab4478812563e77ade462042063a7cadc47d6e57b262628e8d3e456875a3b5457b26069d))
(k 6 9 0x16e5ec4cf923b230ef2557a4c90232477c6495a982dea29511d4ac264611a4c992b52a490ade2689))))))
(br 86
(k 7 12 0xc51356a89122a997c83e62a889fcc517113228be62ab79b8991d52a13b1d11d3e53b1942413a812de3a9ac55df3326a22f356a9157c9153f453e2a8fadcc50409d49947915299fe6e13264c544cc7cf74a91947cc501d6e3270a6874cc55df231de20413a818a98c7b9447b912409d56e1f29d1355bbdc23cc64c4815bc55923e48ec7c8cbdc889f2c52e29da3a7cc553313)
(br 80
(k 7 9 0x2fe2a678fd17b197bc8c6ace46784493b235f8f711991b3d7b1d0fe5f99e3dd1546a4426af74cd138a88c94d9e2744493b0c65f91bdc3186355d1b998892747f91c557e2269298c9d1354fd238cbdc48c91c851b8cb3d7ac9)
(k 7 14 0x4449531497277153e48911f2344c47af4244c94798c3a8758f933769137b8489933319323048cb63a64c4e2a4547bc8c45592894a9232271d2458a991120e2889d58a4c5211da25cef91c547698b1107f8a875135da5f85f8bf1162a448a9ee454fe22a7f4a91522b3122a29b138fc8512c94cad433cc588889a24264b712e6689a563a0ff150febf1159991589a2592af)))))
(br 87
(br 65
(br 94
(k 7 13 0xa990bfc813243993a4649ac860e4d49d234c97a814a4b38c6c9d12138bfd120529c452b06331b14a9a9ff2123246642c90a2d0e431d9ea9c485fe5c842521a9a048489590bfd12424a694a9f94583c853b0b24a4650b9388cd053513654d1636464b72a6664944c5131b465fa224449029b1368c88990a7592ed038a6e7311238a745bd534da04308c94eae64242440973214642266e5cc75facf)
(br 103
(k 6 9 0x89529cc4d6a63168a60a5e4d60e81232274818a8889da6923439a94446568190a544e97220e9fa6cc54089d0f52b58a4da062af9)
(br 67
(br 119
(k 6 9 0x4fc9fc6c5691b44889528c9474f94eccc99890be636c51338e86514b3d23aa09339aa2636237338cbb4206a62ce23ebf338e95323c819ac5414a7b99a2a27f452669fbfe430b)
(br 129
(k 6 10 0xc9444296aa648a59ea9c22502234a92b4931028936840cd5fb15172a2888a8aa5249194551136bdc4a915548fd40992ed)
(k 7 11 0x4498b3342c24e2a1028985881295ee14d8b2b0f52b4899a93195a2a4543dcc23fd133509d8ac451a13c8ac853f7688aa2290a32c522a859ee23a8cd048110ba0c851162cad4aa908d14b191117aaa44742a8c311548958ca766658c41d528cccdda061444812d919444db1b27aaa87aa4e562a6332162846d8b3329c88a429d23c4498a49a062af9)))
(br 40
(br 166
(k 6 9 0xb744a5446895a8b033bd4a7314a7c89087b99a9ced0a514a8990b15de2665552b90a252aff1f2b9)
(br 157
(k 7 11 0x449ee9512aed0893150229cc57f8c55c9352e462a063a23a8aa42c57c8ff20eb908144bf52176a3422cef1218aa0542c92069088b3bca939877c244f54e629db217f8ed2ae999fa90a248ea2a90b1502a5)
(k 7 12 0x52a2481bdc4696152b143e5ea44854a254a2a4ef49bb42367e294426664fe42894a83b642a57788d7c84694b213e43d51a2254aa91f23154a27f2144a5492ff116295de5480ffaac863a2de82894a9941da8d5488d4a88d7cae44f446bd49b768f71de90c2c1ee3a9a9338d833cd6a7154491525490a344752144a958a4c515115a9c848588eb06668acac267358abbc608a9cd5458ac0d2681)))
(br 157
(br 82
(k 7 10 0x464894f442606f70e6207592a51e0b7a9a2503150f93bca960942233399088940bb43886560881a431315a44c5502c51153b4c5818c52425977862b05214a862b05215491325725206566571510b95c85022d)
(k 7 12 0x22a26c9544844a558a8112aed107454fe2e54e2542566690bfc85a2a4aa0512242816286093940bf521768810fd85a2a7bcac4a91721262ef8e91514f2122a769024e9727fccdf28d08d286063fc8f4590b11a46542ed275de1fa8189b90bb490c2cf71124ec5502c9))
(k 6 8 0x2b48908934a5450912c922a4554e254285de4abfd123058a8d22a7698a448c54a84498a7323e0626a5391315242c53b5dea5))))))
(br 73
(br 100
(k 7 10 0x24f158ba3c49e2e67c6c5fa6e456370326e22eed47935112ed8dbbc5f87b22aad9b8c1264608e2a71fa77ab6368b10b77890bb6063b5f230440d1b98982ed3de2e44c9089b7ec5d9e3e43387f26c8d47c5e2a81)
(br 86
(k 7 12 0x3bc4a89560a942371740e621de819b4a921667a56829910345845656994a87b1fc8a9746d19553110cf8d8a8a2a990baa9888493fcb928862a2b1733d82f90953bd128a9157c8f94c8f7315158b9173e418b1ba0cd59e45cb922aef5f845dfb3522e8598b1d19f1113362be4b09030ce95888953e5173be3a5a4959ac54a245c4a9de8ba231533cca81)
(br 51
(br 149
(k 6 9 0x1f281cdc7cbbc2a62221d177cd441c44d54554ae488a6ab2a5636cf12a254817ea4f0b1123285aa651e144891329b1328f54860c5c990d6c54091b13228a6c47a3640cd4a2d2d2b15)
(k 7 10 0xed4d47685cb3e6b5311546ea6f90a522af90b960bb5523b48d8d6c52e503170c57c890c5c51768c540bbc13744a5642464897c895204316433719e3f5dab913d2249b548b922444b15020be8926d2b1b8b8a1a645cc5c8b9da5ce2b272b6286892be9b7684a912818ac6ddf1d))
(k 7 12 0x11b22c45c845c9fe8d91b8acac3fc812e66631440c5636ef1de7c8ff4ad344ad2a14a8f1c55250c5c8a547ccc0a240a25da52a2b1b7792722b1b12a3891e254b92996144a33337ca1c13a5c8349c6372b4a91b11223651196872113a5ccad524cd1b7cb3c90a96254fd485724c46798b410ba306f66d282fd486364dc56c2a67ac16299e4c4c176c6e8717))))
(br 77
(br 100
(k 7 12 0x3e6421214cc6d0398bb439c2c4c4f976a162648f0992b94f1b8a8266a72167a2c1848d8b581cc47c8852649d3d82d465a6c4c2ea9d1321768172a2cfce721859453f48b91b45ea626a92a8a73a1a272167af41ed0790a2648454ddf1b1f23bd533e6431324a4ed533e64303769171fb1b2862e45c4ed8bc96a7212431367819e5f2e8cf38d4c7cc4c7e93b45e423fc0e2a81)
(k 7 11 0x1de8d1ee678cf3dd720fe859ee99216bd39881133151024c97af781cac2551a28b0b1df15444ed4c90242ccf04a9dacf8dc5e86132468cf0b0ef22cb2ed46cf709977c56271d2267c96e3e50333d0219e3be2b131ee8ac0d32ad))
(br 100
(k 7 12 0x3b50b22e4653d42e428a93517a7b8da9c7eb3c90890a862a9a8f71da6794f218ca1642cf733dfb5317e4948acdc4751946ddaef5091526476af51e1ec5ea3c678a14390b4657a7353ccc5848b9dea1768a0a6b274845b9f29ac548bbdc3d96f0b4491b17a8f1213bca24857a7b53c4c46d124d4a2c644d543157b82fc891fe4a46e2aa1768a9c6d4f03)
(k 7 13 0xf71328933cc519e295126294c62932730a57b98b031da628511fa8ac5d3b2f54e113353144a94efd6782cc84fd85832902c50a69508952a9c3bd214ca3c47a56314ca28481144b733c5391ebd448bd19e9509bc85da67a8433e36c52992e66112a52a53b1125145c4651e45cef485129989c742890222af90a2ef0a28bc4c314ca3dd0303529592dc7796e811428890344d027f2270b08181bdd32ad)))))
(br 91
(br 129
(br 77
(k 6 9 0x7ca765e5fb14262913e62609997d1d2b8883e5929d90bb41275751c4ed2256dbd1e1b48b2057e257470d5a3c8ddf150d52b491a6311979312052b5f8752b42d88121a451ef7)
(br 73
(k 6 11 0x3bc5853548a328489922b452af31959156489d12264afeee5f1da1927ca74d58c85c9ab472b613270ce3f92f3bd22263113e423ec31522a891ab19a3898bb4ef64888d34f908f9ac555b13)
(br 65
(k 7 11 0x409136abbc264f948d1e22248ab5aa7f0ef45889338fe445aa49c7f478991f2839fd72ed1214449da054a19c432e532c50ad8987f5ca9c1fd722948aa22ad6a85bd4a569d41d54a56d345051952a64b7ced1ef7)
(k 7 13 0x93ccc479021127c9653a7f3dc0a59da271514a88bdc8984ccc4ef9dbb51e3dcc540888bb45fc55aa20476bbd3a910ef24a8aafd3a2428ca2b3b53b248c9f244e2220448a66d51229d0d59d848d3535899fe2a2227ca7488a058a2754e2748122ad5445eead))))
(br 123
(k 7 10 0x505311fc4192349841c7c419268fa9c544c86498d3b190895f92641845ced1e4551312744d1644d075f4edaa23c9d22ad511e5ca4c4ca5e4ee3e8395aa448e3a9591917eb09aa3548191945356271d09d8cb2516bd)
(br 69
(br 153
(br 106
(k 5 8 0x11522b5f0fe11c834494f3b17f2b0ad1d5029889adc55f48bbc29e3abd)
(br 78
(k 7 11 0x29e7fcac12aff90891205df1d0952fe4222a9177bb496a3a454954888156be44949590a2ac9089b1642958ef23cbf488f95691564a64475114a8476aa7144c304d64ba5464a9c7f9828a94ebf9085563b232de2fdff4d0c1a6c245845fc863b15779d430444e428f29cbf8e8a72fd92bd)
(br 127
(k 6 10 0x2565e9f31d052ce52b325120b232a5616264a9294bf11295a55da41c8910723a89b795d4f210a72250615553c842569a52bbe3a3bd5b09)
(k 7 11 0xef2b442dde752f42a4e27789ad8626112a54ec7c992631137c912991de17e99909d62a1922d5f2631d464a3abd1123a94a48515648c95ececa289099289b0c4d4e18c752f454a428aced270a9a2844aa6c31376a3c3a9921f29591264a662a1d444a657e1533acd41fe2af9085a6b6126b718abbd5a454f929422507969de2b4837ca658a81))))
(k 7 14 0x1fe56c7c930ef8a87fc7643130ed4792142c29642ed7f9090f9569fcff13a15a997cafd2605688f48a65f212e3292a4890664a3c4eafe43151fe2fd7a13abf3fe430b9188f354bd1023253a4d4c9193153b51f2118a4d447d362a76be62727))
(br 75
(k 7 11 0x6325e296638fcac47c8fc544ec9cc6f91153b50b89bbc93a425c89d42d02bd22a7691f090c2ec6ff958a69ff2b13244895bfceaa9062ae5538f8ed315fef90ff76912bd0c5409aa3b4c5225097fbbe66831aa5c84e94f47d727f98c47d724cd4b7fa65f2274b92b5de93)
(k 7 9 0x1ff2b0c652876bfcb94cbe41f28f8a9daa911d2468acd4859828acad521da2762a631152e8912b56a997ca4c3a9923fd0628b1f24283982ff95884b54ff1ff210c1478755c9ff2b0958e9159a9152be7fb06569354828d7c31a3c31ae43b8c6ff056bfcc622b2744cff4ca4df333)))))
(br 95
(br 69
(br 86
(k 6 9 0x8113540c0c4892731502f922e8188146c40c9cff7ca649192746449cd606d507c9d53a48daaa71fe3e48eb253a42c4d52715408489123dccc99c644cc8724e6a4cc7f26a9340c55aaef)
(br 83
(k 7 12 0x46c609d4474f98da440fd6087554c6e3a4443a8937ca231b48b3c48e36bd0f6979154f475122cf0e250a1c2e8f6bd8db2464891234751dec9192bd8dbfc46cea47481a451a11b38c8d7a11d92c6c8db05929d19248e36246c97b81d64633d271b778712857ad5)
(br 84
(k 7 11 0x810fe4ea3460838a747c9492a68d9c66a81679d43fe167b99e24660c7c4c8c11fe7b3accc8abdc20440bb62a88b3e920755153a7fbb5df2b0cf408cf7c91588a44678ed3150b2423fa74f71ee3bd9f1b9188f2044e9322759e274ff3abbe671d)
(br 80
(br 100
(k 7 12 0x45c8599e8ac85032363f57a4d6075b1aa24ccf8d8fd184cf5e8ed1029ac5606712227ea6a445aa0ba32a3c2aa7419e9b4d68a26d35a9a04358fed50fd8bc6e2b4924e33e3654d1b3fc4e99ebd998a2a77151aa1fd02ed81c943fc8ed148ca06d57693346d9eef)
(k 6 9 0x4093a6a9ef231da4d5ef030cf468cf455ab390f73f4ef0fe76a1667c864617a8dc8c4e9aa33e369325c744e87b454cf8889333cff2229d4690b3dccf10e4d43fd262e48c67cd49377c55aa91))
(k 4 6 0x448ea48b54939254d9fe4c5aa3552299)))))
(br 73
(k 7 11 0x24572f724e4d8a139c6c569024e972454c51d51714ecf8dbe43990e22ad52764e1d43a87c9aaa72952229592cf8dbbc52876cc4c13e5722227ca744d5ee8ac6cd51ee45452cd4f98d9aa6d2052214a609153518af91353e4878d9aa6d111628ef8aa055a1cc9d26a988c127642ed08dcd632f713526a6d8dc559303)
(k 7 11 0x1525e8c68b9724646ac55df2304ebbe461dea714f1717245d0222e755483267f23081489935377b3c6492b8f848ddf1d22e3f5dec967af4e71b098a46679fd7224639a571b11d3aae55246413b258ccac409575152b91c757af70fe6285c99c4c9fdda0d538c545ec95ee0d54c903151aa8893240bdd220fe810c62757a40bb59303)))
(br 69
(br 94
(k 6 10 0x1252549b1358d892a8450a545288f0e71b3566aa79989aa3cf71367e83aa9c9b9ac6e471d0a71029b909fa42cfd23a23dfaa799a0cb7a2e7e847c8e362671945cfd1fa1c53626a6348c738cc6d4ec9)
(k 7 10 0x1c63a730778ea74812364aa6c1d49199890a231d0ca918da4c8e9222453a0e31d24636a70937c9157689509549a748f8e8a12548f11f2318a4a9cc7e840c858a8313a31636935288a8b19d636ed0c59088dd8ddea50e6585373e6661d4498938bbf4918e6c58dc7442d199094523dfa112fd2ef198db254ec1))
(br 77
(br 123
(k 5 10 0x23b414c5112443f672818bae41dc5f44e363b495c7572a923289925466562261d647412863abd)
(br 141
(k 7 12 0x3243ba7e4853f3a922a91de5543be3b5727e7793f7cd149aa3b213a88ea232111a96aaaf91f33f12a12b3112b25555db1726a8e8aacd5394c5daef489354fcaba7e2cbbc8105f4896590a5592b9109aba8a7ea421df3d51e3a464a99de9fd14a8aa6fd0a79f93d8bc8592bd15a29c9092131c4d52122f935448bb4388f9909228d09162a0572121409d4224a248e4250c757a97)
(k 6 8 0x10223b214eaa47c9aa768592551a4b509408813e420d03113f5099fae441a3a2a4b9205fa1728347642bd)))
(br 73
(br 123
(k 5 7 0x1190955687f3f4815cc5c455da0e31b4dc5092a56a763a47572a9)
(br 141
(k 7 11 0xed4751139a3291077388894b91328e8e9ccea23b570e288d14fd071226898ec84ce0a27722489c646548aa4465f25287725c23a89399d552c11521922c29d8ebbc555454888b99c90a2e595de738eaa4ca13a951de9705f33aa656b913a45d923bd2e2a454a3262be4ef4388aa6af912e2dbbe26ad)
(k 6 9 0x45513629723554ea91de254750ca9b93ac55492b226f93bc3a8ca95aa5721df13568489024eaa414e7554b046aab42b55277ae52f33)))
(k 5 10 0x7c93a2421cd632c689ccddea5608f9568f95c89a935319df330558c8b94fe172114e5cbf57a97))))))))
(br 129
(br 77
(br 91
(br 118
(br 72
(br 119
(k 6 9 0x4b40a33513b298994b2e2948a3450cea289dacd1e571512f4d62a13b1509da2c3e530728e85863d2d0b51ee222b4742d322e444b1e763265331)
(k 7 12 0x111a3a1e14763c851249d2115f2665b0f7cd0c0cf214468e87849d8f214489f1ee6d2562a28b477ccac1ab29a392128eadca51206d3989d15ccf478a849e8b11484afcd44a945554cb297cc4c8884eca4aea8f2d87c1c7b8ae41ce615c1b652731eeb92f91341c95957899cc2c66d89a1683ae4c74f8433dd1f31))
(br 135
(k 7 10 0xa1a560953cbe489a2652224a592d0428aa6c9d251f32da18859e6564ac3cca4a18274c75ba3cb60f11129398893e58e44c63bbcce256893e65a2649da26a1a255e32438c5495be4a514789a56a1a253b21)
(br 100
(k 6 8 0x1295ac4c31d132513a638e31508a8ea99a28794a56a63cc41851a4a8c70e663c55324ad15125579317792d95b1d12454f924a8aa253b21)
(br 149
(k 7 12 0x33ca4d514a4c8f345369295ac4c92c2c4c9453889923c2dca6631522a5283ca7cda1aa795ac4496896d1d573982894a99224ce45915295452253b2112d19c9d44897a5b318884ebbc7b8ae49a6490a262ac7)
(k 7 10 0xe6639124bd73310b685984a298e710d5099909ccc7778b92255e20f2f07389a3c2d626264951c43996b318a86396a9918e8990bbceb470993991e6394742c63a26420b52e54e2173126327217473a9e43e873538ea9988841ce6639734311e63973270993991e6390b5cd1cc29f)))))
(br 83
(br 57
(br 119
(k 6 11 0x4553d1459ecece244944752829294a8aa6491a3298a4ac909d2247d8ca4a1f4899eaf49f86d4862a275925e8bd24ac92a915277070da78cfc44d04eb29)
(k 7 12 0x1f24c8ea913242534348cfc1ee91368c95e9bc3e4754891564afc90a464fe5241c96a4a122b594cfeba16b070b99dd5c4559285cfe621f288a52792e4a50ea22a513ea644a5153ca5a41e7e91a3a7c368435224493b156494d7c889529214b41d65a2a8f93ccf50b455322a6bd87516ac99dc1c274fa96c4e5250c96c8494bc43c67a94cc57b0f))
(k 7 12 0x569b4910ea3e8f1388b922a9486292a41ceb2987cb42e662f74890745488a944a61e2965e5bd2f43c4f64aef91bc424b3141e5241ceab93c891bbd2f0771e4751f652235113262a455f252c3d3a5b0c9778325de57868163a09d5df232525e8711b4a23192d48d293acfc5fcbde24841dd1a3aa453a8b))
(br 123
(br 149
(k 6 10 0x9490d4a5331928a031d2a614cd1632132a54fe1b410c2224a5a09220f2316d23149d48dc49f93f4140c9431c42cc329988e23544c8af293e522b5)
(br 137
(k 7 11 0xa694b94a6a0752666294ad68e8f102448813e4bd3088aca48487931d6b35b18a08759aa77314548a1e27511e63984848f131c63ad4c2499e4262929858e8924a91a6a7c205270c62fd1d3e0a27920430a655aaf)
(k 7 11 0x16d2540911505252e4b59892948d0d22331496e69f0949333109dd54a28192a448c861888aa9845f9d4173313a8c7448b930a7e8218a31cc23ac456a4641123ab54da5ac9c63cc61218a44cc4498899da1681112489291849da5285a7c9140d564b43)))
(br 98
(k 7 11 0x1353e44691340ca50b2167c91342e524c448ca50b8c883ca445be642991f22434341c8aa235b2f84ca22c73c52a24278ca4a2a42f944626b518e449725295b42d324fd022a2c72e454523290f1246528112931e9a9910b40932a5aa92918e94a64a517263c448887994a065618e99256adc441029389ca61f25)
(br 133
(k 7 12 0x2e48121e790efa8a464a2bd6b2912a494959186b923252d4da3be2a991325c8992e4da408674a81b532ef2e4e62fc264953694aef4583548b90bbd6a484d7242ef849d448ca5a0a12242ef2bc77a44a694a5ec3e4a9d12a255162f42fd16754d445a944595e95a0886af4955a836a43431aad7848af1aabf43e4a12287ca51948490a1b4121ab52430913b64a5687c95de89)
(br 138
(k 7 9 0x4844d642ef2434725264cc444cef488f21b4649847957a4c31e9a2348194881245aa4848118e94cc59243cd712130b24355de910864a61e6b992814e84894540cad1110f409df2313241a1e13a81489311328164cbd272513e6b86d2d4c7a38714448131d3a44d2709)
(k 7 14 0x839f3211aa91075409165249544c87d6cdf4110f244f610d0f9f89fa4487dbe4624444c3eb7251aa1e4af4a8369d43bcf21e55e954c887b243c8326a2788db1343d1248d3487cc41e53e5f9de8793b239285f2b4c92270f2272d12a1f30f27e267913e568652253164abd6a93)))))))
(br 107
(br 133
(br 87
(k 6 10 0x8119d1b0b5264a19493a285216a84cd14469325aca6627b2425a91b4a5fa49d2946e1a46c2d63686b24868fd2d636bd12a819aa242048d24ac913a5ab54f651e3715)
(k 7 12 0x435234c5150ce4e85493a2247b144e6a72465299dde2a452a2c4254f12528d5e46734f9092526a9b494a1a6aa24495427b12586a94febd07922e5219315224a50793f9ee1a24a7f3bdaa1154c4e6a711592a7a0eac90e6bd98bbe36b51154e9436aa3650c52c9d064546d0fe4ea964abf))
(br 138
(k 7 10 0x4e8ff1713aa70a11aa718b850a051135612204354813fa964abf0a7a2ef94984a51e8ba4d0212b1724ca72751a2049308190a75aa45c4ec94a764abc88888c6c94a251a053ced1798a231b5282bcf683ca42be430d46d9209da2f49494e2779fdaab5)
(k 7 9 0x21a789118da644690d52ad4918614e923869414c53f1de9fc8e36bd15a102ad24a992869557883ab449502af06f186828b86192af53a0c27b12546932286994aabc448a1a26423e477c8c89324c2bd1e250e222bd1a4857a2249f95e7b64ad54f29)))
(br 99
(br 118
(br 92
(k 6 9 0x2830f92d3c7e8c5546232b14546e52ef2222fd060bf4f3bd221ec3197c36afc8bd3d3e3bd2f12d62c46561fc7515f1b64cc48883ac44488c58bcc69e51c32663170fea392d4fc44122b596c3e86f9)
(br 90
(k 7 11 0x242ad91191891117ad92a9f12d9395ec998d3c254719084aa7e223152243c9121e64a8f214490f222909225f7c8910751e462a44be9f22e8db26634312d87a469882a9ed2329262cc6428a8918991e4f65f0b2648794fa544c90e43cf6711acac90897a5a8dc86462449925a57b25091931b9892b43c8da462aef)
(k 7 10 0x2648910a46d064a87ba248db264a6107b4487b408204999894d4c52144d0d3e11b21126534f7252b74322a90bbe1e25290d0c9092144921276818ac949d85f8ba362662a204439293b12744c6ddf3164abc91a2a27d0f2fd5b24291bbe7a4251148446d2784a5a51e428926a0a27538862c44a3c849087596c3d06f9a183d8419de7b28a472128e18b4f91c44408811071196911564b0aa35528c5656a9)))
(br 138
(br 90
(k 6 10 0x958eb113e4908e23dd228d1113a9123894251d1b14d92a2638bdd22d518a4868e2451b256f74248dbbe462567f07b7ba36c588877a45269922298a36184908c2891fd5ec9)
(k 7 11 0x8d26446a4444a4a9f0931fc9d92b24285aa2232545c4fc251a1aa88c944fc251740911222671270f1123fa7d322349d45c4bce63394f2428d3d871205263fa6592af04c61e4fd3e2e4441d68ed584893256bf222831112274d628fe20c9143d26514caa44c83dc44c98b89935612ad))
(br 98
(k 7 11 0x2264fad42462e1d4915a842896cc4eb171132e4eab54fc440f728a2294a7e4a29f2302dcd53f318ba045364a2250f8b887cc5723c5211e248ca448c456a8d054902899729f8b9212263fa1e931729f5abe42b4b598a461525ad1c5aa4c46521a7a4b23a68a7cac4b62e92cc424b2da7c8e220834994f91cc4234b55cc849ec45f299)
(br 123
(k 7 11 0x915a97b250ada18990e2bd95c64a1c44ac8a0cb68e1525ab545aa343a892a84614faf66a16a9317a5acd547a6a2422e9f88892c453540884ae42466a88ad51a15b1917e8112241a4c318ad3d8958cc45333111945c4093f0911a5e9024fa57255fc8c8992d215454c842a7c4b4eaad27a30d562e2fd174c42b475a1c4451e522349f9ac4d6af9)
(k 7 9 0x1252375b24b232c664895c9646555177cae44c8856484aa269a26492b26627cabc4f8912627ca7c44a62c9a1895225231fb319589911e8921e4f922f989ad4449f2102185928917f239282bd928948c56be62e9d)))))
(br 95
(br 100
(k 7 12 0xa2c9492a25070a2abe6291a4c237231165e8d64a41cbd22ceaa7085908fe48853ca475a291b4a64a1fc67918911318d92533c8449636fd4483ca7c3faf54b0b10242d16205318b83fa849d27c3f95e819284ea2c39a7d4f1524a1727f28b0b9887f3f6467c92d4c4204ff298393120435902a18a842915509cc55c7f42d162155e810ef33a74103258ab5642ed)
(br 149
(br 118
(k 6 9 0x528939ee814187caf4a54ed14309070be41eba41dde675082e9325f5aca45462a8894213aa590915445215ab54919f2222571fe0eb9)
(k 7 11 0xcf0b1aa5ebdc8a8245ab1577d3c7b98a3dcc52751a3dc89275aa42c38bdd7a8b09f408488919dca51a27c8124c48a2440a75aa0cf0b0612253ef75e94b2515e2bc7f24e2a4958a43525454811f293295237b88114198ae42fa94918f18894a6785a647ba165289127d261fd0b2369194af73142e4d546c57e37294fa4c6ab5))
(br 79
(br 170
(k 7 13 0x3c4b90a12e56a23644a47571224296b0753ca452894c6d174984894a7353c544985a9331b3c481ad9062964a46cf153b1423cb93092320f290db255090922d02ed13116b1b0c2539cc67b193b0f948903432da9af70912d41025e9337f5be628a94a5b0ca40a2e3619452bc4244cb253bccf0b)
(br 184
(k 7 11 0x9920491902b91aa408817786d204919e572ed1de5c8794088120cef2e6164c51b204831119ea1a4c5dab97b9d426315a9876b56da22d09264ed418d53c5211da7bdec91929233b433c2dde890a62e51e1ccd52047cae6860b95a9d42e56b2910a22aa592973178da4c399e24090692b148892214a8896e36294ed44446ceaa91f288a44e62f4a5265e2234791b42d9d572a7)
(k 7 11 0x41d6c24e8b8b591d6c86ed2b6c51da2d65218a8ac6cb98ba4c27b278d8329031b458ef33c2c40a624c529a1891a643aad63643476cc5722334346d06f70a52d9351da79242755c85ecd4a5788b917a76aa4a525276a141d4517ca44e6a7)))
(k 7 12 0x3541b5728d13548c44ca54e22523859dabd262909e23b424e12539da6d21676af4e213b093b552a517a216bd3f91643552992127693a276f73990b458c524c2764a76d152157a0418a2e45cc95ee539b44e9aa8b2043dca73690b29d1640d8d1a0aac6c53236527ca9c814987ba2a62a048a90b3169f2324c1b54e12640cc492c8e162a48f2062a62d553291))))
(br 100
(br 138
(k 6 9 0x8d274242891fd328b13250893468b523489284ca1fdaa9f0fe25a97bb51725f2587876c1c4bee34f7e92553d2f41e4281)
(k 7 12 0x21f252d43ca9c5a9022f44097b254e8b92342364a591323e91abd2d54e7b26a0ef4c6969fc3cfd9296a890891fa8d2d54f0721a9aa323bca79488dc84a2a4b51286878a74968a5aca6624a42f56b0d2423bd6b3513a86a364085d98c95130b22692832d14d517a9d9082f68325485122e4409321450b452d4264898d8a9c953517b4540c866245d1b26a90c4df203fa7d42555032911b5acc60eed))
(br 79
(br 118
(k 7 11 0x1df29328a16a972672b65fe964a68e52c5c9ab47778a6c4d0b204a6b54b9a79eca38f945531369154c56a909154c5df1b08924292a52733569a264449948b9328111145ec645e16b998d0c28f119691b204b99894329a22d1e5307)
(k 7 11 0x44d342d51a45d033122e5abe4254ef4c9174089da8f133bdaa0f690a051229f113548ba052715098a2b47778a92e48d22e15a7b8aa052646c992f44d62a4aa05130b0889025a8be494991aa94ad6ff133d8499153e4c34512630ad636354a29292e56b3121a40a2686f71e24857211ab98885a91ab97c89dd3c908a2888f194c94a7a3644521a192183c5d02c5))
(br 86
(k 6 8 0x28972f92122628a9462e810a13f93a0ff1540926d516a4a54e2d54527af91ab4d7b91124c49a226ad362a3554d16b311026ac561699)
(br 135
(br 94
(k 5 7 0x6f05a974485126f94a9c0fa7b495030b09298481a08893e642ed)
(br 76
(k 6 9 0x889644a9212c9272911249494a22593d8f133c2ca3895ac9028895951c93444ce174859bc81444b315172948949b493a5292c469a85913494ef25428b2550ca24688f5a96642ed)
(k 7 11 0x22aa911794a042d62a27451a6a2e2e45120652f904a8da792a622226421e489948b9288f945502ed1212058a2062a24b0b11740b14a7a2f15888a5c2ca5a4d1712644ad436a22a794896a53611298aa8441cc650e2e94c4494a767cc85da8d)))
(k 7 12 0x12944a546d92a3485af48587949a6418a4ed3c629294493b2518a4a512b5469252d57a4442d68e890a29aa71a39025abdc444f70b4c964274b913a5cca5f22e5da0ed8ad7c76ca50214e76c6c4d511538a776ae476ca44464a8484a4dab9538812868976c845392176bf51a0f6485029d24daa084a054744c2c2a4899a82ea168ea712144895275720309968e7b40bb57a83)))))))))
(br 73
(br 95
(br 149
(br 76
(k 7 12 0x15d2522d5e25ccc494a2a3b9164351536ab448875458db1b0da09d1b54a98c2e861025f1023b9124f5bddc5a862a048b918b72bcb5449452d45ab15f221c76d8c1025f5bddc56d3c40abe2b6125e2bc7fa187f46c8da2dfa6296335c40ac67f96c7fa2d6f4b0b52e66252a14324da0b6b52bd1212f38abe2ac7)
(br 118
(k 6 10 0x2dc4be2a60a84438eaa510aa79111ab4dab915af8369122f9835723c77a62b794839a3c98adcea9f)
(br 90
(k 6 9 0x77b54a5077b562a7c8f746cb72886b4c48a9f31b94a7c456364796e23d4a7511588850923156a929455f2ad)
(br 69
(k 6 10 0x324204c93551b8a92925e8dc54ba4d48db2582a11aa889f294877c565e28a629fa77ca636ad073488ca448c14e828a046aa255ab7)
(k 7 11 0x16f0b16e2b2a16a8c72062315172608c14e86d3048f46d423055f29060a3c23e52d73255e244c95091926b154455b33182205118a8f72bc60a8478ab69a2bc305929d26a6a9113562a60a8485a2a4551199ab4c615b15438ad1828aa74ea484fd21497d14d50b9608adab8ad4789d5bccc7ba364e85d1598ac6cc1508c157c96527d)))))
(br 141
(br 100
(k 6 9 0x8cc8c8bbe44ca2f3126a3f55e22f35b1923a2860c964e24a9945e630b26a9294349493cd512496463bc5690a8bcd52598ca49787142e6e26a85cc62e4c64b15)
(br 86
(k 7 12 0xd54d44d4daa5117278d526517230fd2454a18a8118a91888811b533311fa9ab04206229ac544d58a4d62af906d5163216b31628852d4a2a6a26b458c8991d58a11275265fa8b28a1e248c5d8a81117225fa18335629b6b62046d1fa8b8771b56b311faf9a1923455df29)
(br 79
(k 7 10 0xa0a6ac14547f829dc4d544462be56a3dd0ba09d4609215293d454f97e89ac2c9aa233d1cc85c9c42e6a8ad8d1a49c7ca6b6362c5c9888bd8c234c5538912e56af9a195f55d2714e3148d9296aff10b3bdfe93dc44594e49c5f5a85f8bd8eb729)
(k 6 9 0x1eec136a949d14a14a6d438469b652af14e22e6d529aa22aa77c8c5455321174951aa118e45ad44695b3e5fea794894a9c6a9f294ad452a6e4a535a1c5c94a62435194c54a7c8a78aa66c691))))
(br 133
(br 91
(k 7 11 0x27cad122648792b68b2d53e1028b5686093b2529cb516ca43fd67a09294868635e660fe5f3fc99b5e6e040912ad4593a60cdc76d6e4e751154c5220da9b97cff2621b69aadc9d5a17c56e8a92c9d922046d22dae99)
(k 7 10 0x9f2041328b86902511aa2661a6d21aa5102c11277889945d73311de40864ab456992f12e44255a57a06620994893c3566a90a1a7f1224ea4a90a2e9f09abc4d58c8911aad79290d356426d529252e492a4492a52fd48492a52325e26d252908af92a058343))
(br 69
(k 7 10 0x4a5353e53148c4dd3e4dd5a2059243456c55ae5314e53ca72bd924d48abf4c556cbc2b64615a7f9b92929a94a67156badc3151953cef569ae358629dead434f1354a76b0ca40848902ad7c8ad1154a55a813fc56b54da29c789aa40a7c3e4ca789aa222c51de9ac5502ad2522062ac92988ab5c4d62a112ad949197f9af370ad7fc8c314d556a229ac9d6f5b)
(br 53
(k 7 11 0x1194553345c62c9c45d5a810f2608ad35e126d1824553a4561230476c253e1232d3049d0993b4da2149d40c26aa6493c0819aa126d5686d6b836d0d92af2128a88915e76c54f9aa91564b1c6394d18b2945c2d8e7714f82058aaf5687314c3b64294a2f436482962afd2bdaf4b)
(k 6 9 0x4ca53312041d494a056e2058a8ba7ca7a621b490a2f5d20531a1b2416e8bca53e52b5c53e222526d20494be62e1b46ba12628c19aa062aad))))))
(br 99
(br 149
(k 7 11 0x2d4a91da1deed5496a9505abb42a96a99908a92bcb588b14267295795215f295a91915e5aca45ab1532222b9099479deb576cc43b61e494993b5fe16a4cd8d4f1b51e4a448552ed77c8c4c805177d3642ed548c92655e26e899de753256a8913a23cef44d320ef4191e991de21d1eed5484a55f419933325288c94995787ba36770ea8f23657bbd6b15)
(k 7 10 0x1525ba7c76889a1919173293dabc5491521d5f1b0a9252af15f1b418b545c3e572754fa3c448454c54fad43544658af9326b6af358c518a324b594a244d572548c54c8c55abe44c929264c95796b158dc4c3255e1da4cae44c896c3ddaa925241992af3d876aa44556a910b976b2636ef))
(br 91
(br 149
(br 154
(k 7 11 0x12a7795aff22276a2b5f0af3bcff99a4a35d16314479ab155a9157698c7b8ff9988f5a915769d40c34729a64d7d5e54440b042668160abe4a12260b5c772249506120592ad4593757c77c55da122ad1dc30a3d6b29)
(br 165
(k 6 11 0xff2bd5f266a08af5aab419d3e1296295b153e4fe19dfe274670e25c9ce1e771823296a27cad0f2b5949412d4ea0b6ad4ca3c8a89d2bc4e9821455e7d0c140c944f95e7fa2c28a6652d7)
(br 176
(k 7 11 0x1411de7fccc44ad4afbb44a8ef095a6abe663bd6a76944445fe4ccfda0888ab4c55a8226428abbdda7515d458ff13a57d16ef2be66244455de9d768c52b4af5aca42d96a4bcff242ef91890ad51235df223c278e6ef2be2a990ad8888aa06524a523454894c84aca4c515a77c544869a94a256a304448958abbc4acc5da2d)
(k 5 7 0x222ad22218653251de445293bad46b95e5154d7f94d7792d274af1da6460a6213ddeed))))
(br 133
(br 119
(k 6 8 0x3c4ed1219893591840cd62a21f19266a1c869a751164964609e39a9e86274ad116af99ca494a62484484bf23224578bf15b09214949bc561299)
(k 7 12 0x6094d84a7c56bfc76a52af2869ba5223294b053139a1e43cad7fa9c2b62222d331fea70b9232ff9ac244fa1e2b5ff4d3a8c10ee2bd2a27cb91dc959298420495579f42247f876ad9b92a254892b6b68b08b305fe2561ea79489286d9e925255ff2322532d7))
(br 69
(k 7 9 0x2528aab44f8912527cab5fea725e91856c5533899151358c8ad8accc94c8eb6ef0889099acde2a27a455124555b3715a25457a24ad89d2e52174204d5af8892b652af0f989889446b6ff112103358abbe66d7)
(br 61
(k 7 12 0x35e23150af35c35d5f4b9b8d73bcad7f85a91aa72b5e34d14e3b4b529c5a29e3229cb556887bb4b5266810795aa56c2112c91da9f11eb512aa716aad9a86495aa724a1b49553b5c4f865354b51dc81256c21945794430922b556c4e9729242939413b44797286cd6266b84e93dde14c7fd0c43d4e84b5c113212c329a389f43e621943fad55b13a58569df3311eb51fea709f9891377bb6b675)
(k 5 7 0x252992fab43a83fd1a9f9e83c4ea5f56a9c5689ec8c9ac54ea14f3d0da40ab652d7)))))
(br 87
(br 107
(k 7 9 0x24a52d34991731704c9ad1f33135257119b93540847cacc60da3f9fa23e97378bc543f5354791615b450da4951740bf4f610278ab48da59193f4ef0f246a3ca0a4b4395ca4408c1948c92062e4c86f3045612b4ac94409ab091124ac5c44a64ce29c1e5021b444a051b1728a236525c91545c3eca5025107d1aaad36a64f70b)
(br 86
(br 119
(k 4 8 0x13513564ca41ed0b30a1278d3478a944a50315)
(k 7 12 0x10e9492998a9b0b0a93d8549ee1733424948c9304813ecac22a813296a0c67d264448fd4cad6568f07ca65172329a8fe355534d7b9353e440c458a324f94d62a22c87a8a3e4ff4111e3fc5c0ca8f358813d91733115309e2b594c4c1fb1b1130b4a84c9ed521445a9fe86860954c5949ec46476222874a506514a25a8fd4d5931b0f64c421c7f945179a8ff94d6d378dc2cda2327894478b2516a7))
(br 100
(k 5 7 0x12b1daef3e411a46d4b191358da24da53d1922e94a2516a7)
(br 65
(br 149
(k 6 8 0x183431ec274a92569a2e48d256528f0c1a18b93d8f93047b478c11297c982951f242e52b9a09f45288118ee22944094ac1456be314951fe6a9e335a6840c5446b065325)
(k 7 10 0x10d47cf47c98252c64768ed62a242a69a1025523440b16527b18a4262a30489768769f2609458a98ee21b5154f4a2860952897ebb50e4f423583190c5235827e8f990a26531b14da3852c64a915289a18629444554d8cd1c3b6628a9299e82a5dafd21d2944d566e454528a54a490bb58b3d46453a25df0b))
(k 7 9 0xb922a9514f2254a8a8899494c5c8f299095314d61e51e11295ca494bb44a9130b779252d4a08b92265258494a25daef25c3c22d1b628c110f94c64b91824086d44b14d62951518c3c5134d1194ac534a9721dac544ca5de9f)))))
(k 7 12 0x22e7f22e9d22a55e528b1168ba4a45c40a2e2a2947eab616c12563064a8b9094a48ba133126a2364ac185ae40779d553230f27b3e5720da50dfa7b1e2479fe5ca2a2967a1e264d2e525b172232a57f8c939c2c7fa2d82a7)))))
(br 95
(br 83
(k 7 13 0x949d4a90733a8399d5124e87142af48d1113a91a910f1444eaad07fca4ea2dd7a3b5112849108acc552455423bd225d2147e9227c9dac12769b9521d52948adce61dac1445450ed60c84468ea914ea7c1faad3aa4a224a18684355a43535448fd4d582757883b533928559aa2aa110e3aa443a89aa2a511de989d522b7399251231522aad2328a86992b04465213aa4a8aadd3ac9)
(br 78
(br 72
(k 6 8 0x22aef1de4550ec924a267490df218aa34919078890b3bcc529b198a911455aaad06aca50bae921465112766bc56661de6aa2442d3364b064ab7)
(k 7 13 0x314509da629ac44925315830b05bb06563555a2530720e60addae24ab724ac164ccc5ea664cca92f521a691135438a4288a6444a04b716ec98a9450ed9d9ac6bcce0e2df451ac8aa8af77c8f93b499adc277255bb25825b0992f4224b2b7958d51e299084b54be815685d1f24ee0e6f20e810712062a7c912b76b87ca2aad1f244add927f))
(br 98
(k 6 10 0x7c902b70b795922455293e493c455a2dc889f2ad40a64b58998d84c8eb27091948918899488bc6b62642fa0426522b53583e64e9d96c49d1e78d34205323e677377b860ca4f12d21b68a90a06169f)
(br 123
(k 7 11 0x3a91a48aa4a111b21ab72f5522f542277154647cc9c2de1681216d54ccac9291912244c944790331ad85a8ea8d2a66e262479aa42d035b0a14695337aa9352af191225aa34a9102988c244add0b95a7c5488aa044ce22755b8b52771510b8aa05321fc425294cc2c4092244addaaad036922612253e112b710d6aa655a26b1943495a6e9d8639ac5542c9)
(br 118
(k 7 9 0x3548111e42d02a911111f2108f909656a21c7f42d4223c42e42ff2163fa05532b0814496e4a4958a2c8e6f214543fa164085f14c6735c9542c926e7786abbeb61aa5ac9c8d0a1399fefd246938d55abbcd616f37242a2a06169f)
(br 133
(k 7 13 0x2a464a8440ab449523435425499c2f481548f120532b706d5b8468655bcdcef20d3e2828314f329031530552111324ca6a9031505ba64c9789314a5026d3055a751254c899868a6a65e24d5254083f54d4c9925e9aaa117aa91295053564ab4ce06a9bd42c9152bd1069f262928f124aff7e8d75aa663606541a7c998815eaa47f8b57891540a656e89)
(k 7 10 0xf9204409f2b708f3f4ef91ab25ba644f8ef4d542266ad5bb545691b3f5355096ec90b7325322841755ab7324ca2651e26aa15b44cdae4c95ab7408205ae24a9995592a1212446664d62e918b73be96244a19dab5aa7f)))))))
(br 91
(br 107
(br 133
(k 7 11 0x13115b9dc34b090d8c83b569294651544cdc95925102839391922a52ab48aa247d0c10ff313288940a0e6e9f262528952b432a0e6e4a50d0409462b3744abc2455a27b5b4851912b2b449254643ac4441a57215292b4652560bfc224916a91a10d908d5a69332465289288894c8a0c648acdc90a324d5293562b3326eabcaceaef)
(br 83
(k 6 8 0x7526a90a2488ab427677191de485fe1d4bd9b9194467e05152c86773d2223be9a4d6771510d45512174755690d0fe8990d9f9ec4fa7f53a593f2333115b15121b0a329eb067729)
(k 7 10 0x4d4d5263294244d5aa102ad94ccc4cd2b88856b54819a828922a5324811022055ad59d8b50913548199ab6527f09da572112a44daa92a44649027889535525489fe52455192ca455127f0b64542ebe4893fd7c4ed22594893fcfc928afcae4284bfc485199d915276c194bbe669d)))
(br 83
(br 100
(k 6 10 0x2329d434f11fc9f1194f88acbc464e69f9dcdc92a3224288d8519252ad9bbfc2b5ff131fe4e9e2434869454d6323064b3b8583fc9d9dc844b5ff13768552542ca964ed3f9a9d652ef)
(k 7 12 0x3a8aabd0ef3aaa48d276484f144a943a847cc5133fe9a11527f19aca948abb67625a691fe399447513a7fa36524441ff358cc2c23e6277c54449154460eed0899b93b8ca2627f3b83ca6c691078cf5fe3fd079f883a33313fe6e41c94d5d378981833d2266e89d74227574dd1f3109ea32a54a6aeef1199e9318a8b594c1e769f1e244c56cf6ff88828bfdf21454aad))
(br 119
(k 7 11 0x4347fa1a7735465282455294092978ab4434819a88fa68b5227336a933948c9252485fe6acac4a5e2244f16aab616891212b69194a164ac949aaad0c13bb26669d2b6246761325494a8399844eae5795818666456164552948d5444b24455212b8d53fe172b4abb48a8c13c44de625be4299a68a523c2b6668114a4fbc66a21725276a292b4ee6f217690b07748d545784ea36664ec46abe172b2b652c5)
(br 71
(br 149
(k 6 11 0x2749ab142cbb431427489b09ab270edb0a52294896ac4ebe3b5ff33252628ad2d5153b66a2c9fc52c7ca5286966a229a598c9579a87c96486cd64ef7)
(k 7 10 0xc51fcf708aa6462a967b3707176c1c58e2a23299628b0cedda0ff3b09d948998a91176d8e0e1da94b548a9db6389a449d8454c59d9ff3718b27ad9ee9f1f2628af0409fe133b8a9292bc9986ac55293fcee0e3144d58a4bd354262a7f12d6293b3313a1d499a6bde26ad))
(br 65
(k 7 12 0x9da243292144bb422a89aac2c868c94486519289769ef1326684865355db071291eeaec34fe224653555e14a90bb4f77fcac356660ba65122d53f8d5294991274ecfe213274f9097f9d43f5026aa24579ff2b8593b0819acadeead0a54089f2be525152925ef1898a52b442d029f1224089f39a666ec5)
(k 6 7 0x1aa35522ed132488409fd3ec50ed8999242c9a9fc85bfe56216978ff2b6283f9ff2b1073e6662747f8ac4d5a77))))))
(br 87
(br 107
(k 7 11 0x15a50b54811024a4b6a7f174edab07102204b5509ec52a3c1359bc5d4a4a51b64a24294c92f52932902869aa1fb371274ddfa5ac6d130b1355353b8a911948b54a43dbc51a42c1ece26091335112c95e93d1e25111e78c5d4aa7)
(br 100
(k 7 11 0x44cac455ee5848976c4c4948da53354487b26a92a25daef1123f88925e7f9b89996af7899dead10b788a12948d2988d0b28aa96320baa5119495fe86877bfcf1a697a949ed1229a28a527b0da8721694bc55aa7)
(br 86
(k 6 10 0x314f90fe62a0447902889158585aa3dee99216204fd44851216779e27e9e54e1330d224858a1444818adbd173f8811e240c5d8aa51352642a60f1126aa122677a062a1844554d899fdeed5)
(k 7 11 0x14af70a57ba5452a2452b1426695bdc7f314a74693718a7bcac448c53de574d0fe5387f44889959454a11a4294aa75ea0c8d844c6e6e26ef70ca44bb6263b5de484fd1027f06ac5e6a3bcfd1fe52ed838c11da88a5265112f11078ba058a9f))))
(br 83
(k 7 10 0x8aa171110b4f5154a4a68d05385a2a505112167ea867a0eb214551744a949a9154d5f20ea46cf18ba7afd2168aa7aef52b0442d29454a61de531ed1227d4f24afd1257fc2c2f93e7fc6490a3213b2585a52ef6088746c186527b0fd94bc430a755ac913a29535479fe1319aa25199488ccdc9d53c8dbfe1627e531ec94a36c1152609428f09f858fea511e8dbfe7abd)
(k 6 9 0xbd2d55b08d3f57a5696a6b1fc153213f4569ad821aaad23d6b150a113132a257a0ca4853a8317a896083f582812755b0b)))))))
(br 133
(br 73
(br 91
(br 76
(k 7 10 0x7fab4185ee3dc8a912af408af5c93343cfd545237fa5419c7fc244ae467f1aeaf4a89535c788ff92afd17210f1485155791548c9793894c55ef0d0c935e4226cad8a89515e4bc844091657c5498a2a4bc266610325253150af949e26d067424e64a4f157a245ca5e1eef)
(br 148
(k 7 12 0x1fa8aabc4596b270bf29cb5a18a72d626f71637e89b8785fcd42064a5aa6dee4541aefd57ccc1e4fa5a8c260c3c4ccb59a83eabd062d536f74acac5a94e256af4a8a745c848a848ad64e1132569e817bc348a810315b088aa44ad9aa2c8aabe6626c791847d0e6a713a57cce1eef)
(br 58
(br 166
(k 7 9 0x2e435cad28a22ff08fbfcf193889bfcf17ba7c368f79a87bab4b9549331fef711176c3d2b2b0b9879132e64e20cb929d5221276a667f4a913254a745c841ab213c44e9e3094588ed04f14844857278c261eef)
(k 7 11 0x5cd3c538ee35d16ff1092e4ff3c64e50d137ba7c1da9f182ff9385c9524abb4b57b8ed12a9b87cac2fc1831345bfe661da9eb5d4f1ff2b44e4e35ca787c841ea8b17eb59385ac55ef0d0f19aa3a42662274d58a92e474b5242ed10c9b4261eef))
(k 6 10 0xd71947ea12b909fa8982254a915e9f90bfc44d3e77bc47f85cc252714344dfef724ef14f85aa1eff95845a44f190c444892a14e257214abfcb95492105cabdaf3343ddeed))))
(br 95
(br 141
(k 7 10 0x494b516b2914360903170ea4ca2f0d060ab6ad15b60b262e266a2cc4a2c544195a649b5deaf0ea90a1a4ddde1d42b4a7170d55395f213be620a717117649330d15eef8a8539d4648eb2114e9ea4a2be6f17608f10b57f9d4569924d5225a89ba7a657ec5c5abbeb68b)
(k 7 10 0xf12e43055a5cccd0d10eef1e2909de3c478c5d2115b0d93864a8477ab4ff04ca2e8150840cd456de3174355b273da2c4cc569ee2e3249943456c5d16193214cc4555a649eddeaf1293d8948ea7b12249583433c494a066a1e25ca7c30572818b8a74944968699287170813dc561af7))
(br 87
(br 119
(br 141
(k 7 12 0x14543cb507d40ca45a95b350da4a98a4356a474ad324b59aa241c4892b50e1254f61e8e992892b62e4ca944f9294d55a20ce20ad99d85031512a2e5da56c62c5e7a3250f13e958c829e3a2d5db5f1da8718b172651213e64ad53731)
(br 61
(k 5 6 0x133474ac78884ae4a24945c913214cd0c6294d5c906265924555b33)
(br 51
(k 6 9 0xb984ca2686a6898a548929a9bb1c842d499448ad52c2426d6a4d62e2d44c9c476a6a84a043b4b52653721abc542668e184b5266561332928325a98a2c94a2c850923a84bc6870f)
(k 7 12 0xa9205090b595bc4b4c848492b4d5e25351726642a510245d094d4e24c95b1516a2d68a14b1d4944c5af33848d753417dae991aa5c8d53b502214b964932354e33108335ca738932a513e6b9928990925484256629286590a961f43))))
(br 139
(k 7 10 0x5c8f14858a9f3247ba12255e2ad1e24a9213c478a1295339924a460a62f7424abbc55a5f23611295a18a6a631321e4850fa691b1e30f98d0cbe15a813245cbb69e9b262a188dcdc23553438e9414c4c112af15691b64a9c225024a929434529825ca7c3889ad6c8db197289a04f64845ca66fd43e86d7)
(br 134
(k 5 7 0x35ca7193151fa2062b29115a9a56224a553a1c4d8a514af14555a29c9b64890957a0bf5ae99)
(br 144
(k 6 8 0x950c14a9f427c952f87b2a444a55071328619c99958ed26552253151525cd353e9b06aa0d5229ec945a9c4c972256521526312a45a65dad7)
(k 7 11 0xa6a6c56a9c76884c65fe155a9cdd0e46d4344cc6831aa1da51a6b5c46e628a9821fe5c9e251a687b9fb250c926dfb4f14f4dad6529f0812e4f107b454fa5adc43c5124d5734d2890f454aba2a43cb93d9f48b1154dad6520f68335c8b0d54da65522044ca94879e21aec13e96a4cd0c11327454d726d321e29b5a99d2b2b)))))
(k 6 8 0x49d0f22e86bf4ef045dda7b9387b879212a490a4e84a7d2eb90ff458a987892bf5091125cc845693a5cc9d3ec1))))
(br 87
(br 137
(br 144
(k 7 10 0x4ac75451575b97a4fd348e9ab311474d51a17532133151ed02133630998ad5d6e4c592ef2a6779154c63a284992053e1026acc4355171564bb49a8b52668a1448d16b2b19c5ea0ce22049920c40ac6a5a7d1707)
(k 7 13 0x1de8bbb5250ad5c9ab350a12053e1294c9926a89940d5e56868d50a16aa528d1aa4d5da94a046a8d52d6629977c5445e7228aef29a83c5e522d54517a4c94540d5e564acef45e62f1040cd467c353e0cf408b586a7c27ed25ac5c5e87f515032b3d845c345e9325acad6ef714d4c56e2f43b5729f9a8d51ab1513a409aa8aa22f53c6564e5354c62e324bd1325e8b564a24948d54a53315272a2b3e1b27))
(br 65
(br 94
(k 7 10 0x40b3c1945d1ea8144a2c46d0f3bcc32519e4e8c20bb1b44953274cf40c24486c68d9434fc2251a3dc6c3888d8d8f7639a830ac67b64844c6d212ea9c54c818793541c44cc636089a9cc64e236d750e42ed)
(k 7 13 0x35441c186364a494a04cf7bd0d3f3505b844cc4cf40d4c679da9f6b8812a476a7e8683c844f9aa22d9224a8928683b3d030d19231487b3d02234d5205072dd16103271030f112fd102f792cac5b93a4249d29d1a274a76a92946c29ec72164883a636321f3b2629dc6ddaef))
(br 57
(br 161
(k 7 12 0x324a0ae5250ed649ae324d7388cf9283f9da591dac95cc5c31495a2e8933d1a4fd1721e6bc852b4ca5435daa19e951aea74caa45393a67889236d7324928cf90c3ea643c92bde560d72e9db4d21f3121e3f5ae3d4fd64b3e2e0fa2dc8d4c96a712544cae4a7132388995c94ec99faf45ca7e3b461314950953098a5f0c52fae6621fa90a547ea42b9838952e417c8d408fd64c959e9f)
(br 169
(k 7 13 0x5e93240b3ced3250f152234994a8ed5e99c1729f90a1a2e5255eadc19de27ea2a8b82064b15ab889081928814ac561f2b0b7325e216f294961e325318d833a3440adc4a61e992629f8abbc24289a68fd46e6224b1b67b5c338fd484988817ea42956b894a4299172c51358a88bcc636ed4f82e59e9f22a3b5fa90a059307)
(k 7 10 0x9f13f2143429e3a13f1913253c75e33f102649db170cf8da1a3b6422729ad3d318bb5c8ea524752986840ca464903390d58a9e3318b8810a29919c4ab5c2d5729f13ec990c1c8b96a22532133112052a18441cfe992d5732b0b741e3a4d5318d88ca3a9d10264a25e23b48b9da8111276a34a3889649da9908976ade42262ed2dc8113176a3495a662aef)))
(br 161
(k 7 9 0x43431662234c967c94b91da6a932a9147444ed4c8c51851a950f6428fa1f4a70e25c9e2619a8308e28d214789f592485dabd107768b9254c221292a5c90c1d3a1212ca1f172b58a12b879297ea434121e7ea43174959e81)
(k 7 11 0x11a648ed40c545e90264b3c4553a671325e88bcc440992cf6b88110264cfd31132469031577c6c8c8bd264eda289ca6a94a3357257457886aa648d15a649da818a86b315fa1ae712e446917409329529e4307)))))
(br 91
(br 123
(k 7 11 0x2267520412b2540ca45396a91bc44ca5291a2641a7e4a61e2644ca042465b4088a8752fa64e7290504be993b4e6b94fcac5f85fcad3f27e9fa18949d52b2228b27e270d286898a6ad2739592350e7e5f8408e72b878b9172613c53ebd)
(br 135
(k 7 14 0x92972730ed4b8529323a9e4ed274b69512e2d87899c33a3e76a12734fc843c49d33889274754fd2b4b89f07aa732384a3294a4292d4c29cb98f8f1a1cfc38a4a5c93b2b39af41da97a98b63c6c61d4bd09ead5e24e99c3a85122a753c93a5b918a514d1331d4548aca69ea09452764b23075296325064a2062b5314a324a514b4514a4cd364229a7529632294758e91d485da3b4998ad8ce6ef)
(br 147
(k 6 10 0x1291d50d8fa569fa541da838faf4204f125278a2444c363e0eaa52241d502d74f8c51e2895f886afe460ed90a1b1f21a78a7e268b)
(br 75
(k 6 9 0x11f0948eb1f4a864c7d1721040bf43a993218faf420d164843e9165aca4849d52a0ea952e45f5ecfc948733a97a4a4399d642848a0ca4458fa1cd6a47483849d484af67eef)
(k 7 12 0xa725447529265225aa12245452d5e21452911d4a522649d44a50d3aa6642ef1078ca528fa43532422f5e22662a246521026d20e2949977c843e97efd3a890ca4f16289121afd14178c85121fa90afc484911b5e2849fb1f075a2a2a7ea4307a9a0c5143ac35fa17b1f788f138894c34bd538fd3c46f4a8912d46a9453546d474ea94933210754896aa2bc5df23)))))
(br 95
(k 7 11 0xf154c19e4cb551577c8c91906670d5538a757440d8d07071250d538a1b2308154a0d17270839f932494a09073f5e8994953e274928755ac8dde32441e428d2644caa49f8a783912bd16a4d60e938f5424a296aef9fc8d171b0675e840a462e29c86c94812e53e1194a57a549d44957a670a74961a5ca7cc64d45c95245cac42686284819a96395af6464d48daa424aa5a1c3506f7)
(br 103
(br 94
(br 123
(k 5 8 0x4752946ca08d55164b230949b4f18b821cad3228b0f0fe184e69f92d0c4e4a627e8b13)
(k 7 13 0x3f48e9af0903ea0c59325e27e91d848242c953bc509b188fa0c4ac90d8ca6f12468fa2e54bf5173f0d741a264acd7ab8f7270b925c45d724303892a53d14b9a19ce7e4e9532e6120b60fa97b1a0c7313f4c94e84c8c22e53d8d2e2e4a73993b4378c3c6b8d714ec920f2345840b5cc90c9112fd29d0c43d3f539ae77c8d2e192a714efd21f1f2a629e86d71ae4651d49592b183ed0525a2bbce71b))
(br 92
(k 7 13 0x24b2b24a538a74fa7e2544a90264bf62e8f86aa6a64c5e0e4d42366a9f244abc74a09558bb25de287211ea26475204c94ac5e1e7304c8f564c5c9288348d332b879fc64a4a192879cd1b11a2559243d02538b8c92354e2a4ef84a5c12a99958751aa20d032513e95a3627c3fcae86998691306f6a9291bd3343129a18d59ca062ef7)
(k 5 8 0x22e779fc4a9de9708da7ce64b9161031756853902fd3dc2652a2651153c6d52c5)))
(k 7 12 0x8da1e9524687bbc1d61a1d5de48e4e0ef64932738784c94a83c850d0738bc3c29ce69f2624c52e2a7313988d21c7526646ef8dad48f9de2467f93854d128394a670b510631bb4a7a9a5c8b065419210a3574c4e69f262102509b4834b83696b533989ea5e46ef8d876d1433ca450e6221229e7a92d4c92bbe471b050506ed4b94a4acef91a761ebd))))))
(br 99
(br 123
(br 103
(k 7 11 0x2a4bd2b45497a5688d204b92f64a6117a7d21a9690f92a641335117a3a90335958ada793548c9684c9029f92dae86530bd234752647c8998ea22c55c8f9354bd204995487d1d4bda6a810a6508b69956a3c12d7a234812e418e8ebd928930ee2fd1d331b)
(br 124
(k 6 9 0x4d4911355496e5ed045694f5b97a8b1268ec5c4350a4c58a2dcbda2a2a9903fa8a610b7a2a46520fab70a293264759883fa8a1fd529f2466ab5)
(br 138
(k 6 8 0x1099aa049a89120440891a7ca56e0e248cd56a8d15a5484a64a915b850ca56ad5246a392d2a32ba68612b4a3ad42469ab794a3a99)
(br 68
(k 7 10 0x99094a4a63a3a6abd1324ad7a1ab3194a3a1f5099aadc4084faddaa2d486a9a8eadd33691524d56e5050d16f4d475320ba5ba7d7a6109f9a93227d7a247291319ac247d29a4c63a995b92d4c5294d56a8d)
(k 7 10 0x4256e45d724a56a8d11762a045aa2e849d48896e3f926475453aaa2990b54690251ca1a8ea5c45321353aad4a5a56995b97c4c91a5e8a29a875184c52525ecd451051628ea3089ca3e2f6f4f9454d45e8d58ba6b3924a315329ac763e4a43091d3aa5262a644e85f30af61f23)))))
(br 124
(br 138
(k 5 8 0xb711aaf0515b95a8b147a8a365683fdac8124d5e0ada8cbd6e9913e6487f1928b9095146d22b5)
(br 103
(k 6 8 0x2a4ad2bc56897b248157c3c2a68a2b66b1b09f15ec9102ad7a91d2bc5390c5c15a792be1e2be4222249c742a4793ad163699)
(k 7 10 0x81234b716e2375545d722452125e5b68b0f13e2452187a5f1b5aa4c2f61a14d2146eca22c7f4851b9a893a1f4145dea1d48d264326b63f9294c61e9087aca4998da4d6b1f0a2ad4ea2655a264b50813eabc40a2d3e0b720653410931d56a575454ccc61e1454fd044451a27ca29d526b521e8ea66362348123a3a93ea911ab90893eadc5147f3a91a5b88d8faa94fad45c88b5b87f21ea39d56a8ea6642c5)))
(br 122
(br 103
(k 7 11 0x19240c9c64902af24ebd13a25a535c89089f509746aa4d1124e5061e810c2224a6c957c94326a211c530a68f5c89f3255e1e4889d48156a43171024d51a11a2b6813acd5115c83ac4496a828885b1e4619aa055a09f9aa8e8928e9aa849ca769a853a0a057b09)
(k 6 11 0x24d4d578913256a8903256a4a56e193515057b5b1252d6a2a0a1e10fa0af6134d44c7c505024d4b54688116a8d4bb14244815b8915a8932bc49ad59315))
(k 7 10 0x1d4bd030d0512990bd2dd122e4b791ca41425aa4daa4a5331517a5454145454c851b4cb3c14d5aa25324c42dd134d5e840cd62a2e492a6abd2b59f0909544829689ad92591a556e2256a4249922e4cae4b511d4c96a6d0c9929aa3251d4a8d514186b256a898f815e8d5aca58af1))))
(br 87
(br 103
(br 79
(k 7 12 0x3549911186929515021fd456a9ec498d59a96b8894c28481929331b172a28d52996321eb1d1c2fc9cf64e47f51436c9d0f22e4cc8686f51722641468a7d3d90d12a46ae4a622a998dbe42530f455214ca2e4445c9aa8dcd613071aa26b07408a1ca509455273684c52d83d2d273f87cc9c102a19abde8a1eca12061e28b3528af98d8549cca18f6811ead546e42ed)
(br 124
(k 7 9 0x46c409154ca2f2b0a246a57210992e9214c4de4089dc85db0f17a49cde4090f53893ae48176a0c49d1b888b9289154c82826d3ecd487bd51540ab45061e9083ed044690a514faed8d842d15215e902c9)
(k 7 12 0x10f0c6959ec848c987cbd1b0c618d2b3d90f8dbdc3dcfe90929424f7569931701330d56a57277a8812651713240cadee2828107ad05030d878469028341e42950d5242ed21a6aa64b22646aa6a8126a958d58bbdd5aa907bcacfe17418cf5a08b26f24a83a12505ea8128290bb61e1418788190bd4ed17243d03094181034187bd592bd)))
(br 138
(k 7 12 0x811424095ad50a17687f6a902848d5205ee9f062a7d6a14240ca5ea143292528116ad5252997bcac354819aa524a5eb2126a3dd326a9930d1aa40a3a18c8123a51768a3c753223492a0451d4b87a429921e8dbb652ef16a2c90611a730e6b54f844ad592264c9388994089d28ea9ce5290fe49cac264b5959539dc3c7687f3b532234ce4f9934b1322656a5153e64c9e42f9)
(br 118
(br 124
(k 7 11 0x2d34b5148314b94a7c7788d2053e2d593272820c255526830812a6823ca7c4e8fac9a2861262c95ac6c8da3a12a4f9848194c3c778c6549454c9294ecb218a9aa363a51c9d2050651d4f11a814f85ed153511a44ad59321)
(k 6 10 0x484ef45c43d02648c921e815e9295048bbdc2a6bda0a6b0944d6c4f86aa7e1225288a7dee3bd2187d34132d546d3e45def310a3d2d2d1ab354f88e94594bbc53cd63613b968a194bbe1f07))
(br 123
(k 7 10 0x22e8123445d1a2057a45c8bcd48ba6a8d13e45d0d8ea645061e5863a46d3ebd44d6c3545491299958ad0d53da7e2e1e2590c244a7d7b4d1aa4ec5ac6cd52053e4ec6ad04b528294a3a9995935474992b4789729f3562f3121e9c91b4a91b628951e61a236949b47f9a91b13e88c356a2d4bd0c22896a99256a396e8317214532434b95aa7e8af9)
(br 98
(k 6 10 0x8111a13e445e296c5d02f509527d1a4d494a2d1740c1c28902418b9173295b840ca51a2052911ab94f85c9451713e40ca64e13f4513e468a2b913ba0a042887d40ca61e29c5aa7c538515aa4e36f9)
(k 7 11 0x24e87a4289535310954489f16e49bbcbda6a62f122e538bd27d1749c3262ef14851245ca73c69af517a4862e15a64c5c43d1a35592ef172234891f592bd53c1c1325ca4e8a5a87a9fd452d64e0c3472dc8104f984512050a204514a96a938784d51aa704ca16aa7a88d9452a2549f5aa4e42f9))))))
(br 103
(br 123
(k 7 12 0x3e517048a6448bb636a90812a4a64c8911fc952a5da445294951d4e450ca6479fc3b48147a462e07fa1a045ad1b21f43a0a645089ca3675a0b544b4fe4968b11869414744cd14a2a3a5165211e7f11e9198bb5f2b92528ca123552926b1b4f91b8e91d0c238939409d49f3f8a09da7513250a7e8a287254a43b4813d8a1ae443686812989f152184ed369de37412563b8c64fa861ebd)
(br 135
(k 7 11 0xa0c34a0be427e42548a293a05b25e42ed8daa427e364ea9df2c524284884d0486b25ea4952976838a749928a6293aa70c248a3aed7cae45494e253214e8fe1924ea9c25e36274de51593417c941143a0a75ea13a7cd042869d7ac85da14220682f511b9091ba0bb612bd)
(br 141
(k 7 9 0x4f99248be49089f7caa44860e424ed778a713e4bd934128a1957355522ed7cae427cc9a2a4227e121bca2d1c51682c9192ed7caf48e94148592848ad28a476424886325592a71524857a514915cbb5f297)
(k 6 9 0x5c97b210b93b642f94243bcf9568f510d8bbe509106648f948bb5721ea3e9db451da84c857a04fd1552f909f7a855275f20aa4ebe50977ae4a8951275ea1549d13eed7c8ef20c5c9aa9f84af4ff27))))
(br 123
(br 94
(k 5 8 0x1cc9722c6a9e26d0b9398814b9174525286a56b5116788b93c4c29f0c2409e30f)
(br 124
(k 7 11 0x87cac9f22c45d7c4a843cf240d153a103455c811493a6265a2bb5225a98c86823d3f270c52d53f3111e4661f2ba2a649aa2a1852a2549da28144c2952061e0ca4a9174f1453292aed4883291e45a456b29)
(k 7 11 0x161103454a4f116a224753b522d50d53c4da29445a068a8786abb5223556a3104c9da912d48639a4c5c9aa45652478ed24a8cd043b4998c92f29878949aa8b129354ed4894a5c86d14532734fcac4c886458810c63e9165a9d52e49c4cda51152842503354a62b0d)))
(br 135
(br 75
(k 6 9 0x11f20f293b52b22a94c345aa3e1e4b92058a18c7d4e92b0f24893a6376be4848f14253a485dabd2b65054d24b29212bd8f9294e929505daef)
(k 7 13 0x282954494b0d2f45290d23aa6a829544bbc2553af91f2c51de274a72d4997cc5429a649e49329c9d778c529c19526b5275f32917a778a2a454148490832d1523297cbb417a52d163e434ef16a2769a4cbe62a14e4993b9687d29d3aef24213e93b18914ebe652096a529183bbc8494abd12295a421e49d4843296a9194be5da73))
(k 7 12 0x3e4ef29c931eb1f1451164fca5f2c509d2e43e927297cbb494845c84ef83894c850d7a85a921245da6321a5126419e4248ca5f3153c490a2a76c2417a4fbb6124ac8aa3f0d1dabd27dea21a891634a927294544fb143ea74478915c9212453aed7c827c8f275f3150994a5f2c511eed1357a8c986929434c5274ed7cc7d1727))))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 115 (by decide) [102, 116] [104] (by decide) OMA.W315FirstRed.r_bits115 OMA.W315FirstRed.b_bits115
      OMA.W315FirstRed.closed115 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
