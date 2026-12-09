import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H1`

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

def rootR113 : Nat := 0x20050000000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000001f000000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val ∈ ([100, 102] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 116
(br 105
(br 79
(br 90
(k 8 12 0x45473c84a0a1611ea70a791d2498cae1e2461af502cc7b90bb4254ee53c2e1e5052145429ca3316b9291253dd04948998acc49884da662b217382456698ca490a62ed15a2347926663158bc0c22e9aab62a0fb19436824a5194352243d1925f150ab4ed4f1798bdc0ef2111a42cb68e3ae1626c2ba164623423ceb26cf293262759dc338ae4fd313acee859493f12d42c8dee27694a63036b92b22b3b09b91a2a93136a49ee524578da1498842ace4a22d1b8ac0e2f01)
(br 86
(k 8 13 0x43427f294be1a14a75cbe22f71ae445cf0325281931484eb6bc2c0db1521af122b03738f11ce9b8e733e26f521667c04fb4f1aa81911185ea11375a1ef567888c0c3ae16f56b830c4d0f13b86bc44ee1a888d594c0dcf41073c548a9d7117b90f4a487c4473c547ba37357a9294851114f73c5606992364543c8fe36c45ee1ef1121f0108b2ae5e9191346d2373bc61a4064225290a2a98b5c4bd0f8a88b1fc7952c4488a5246e2ae781a9c3ad3f428952961a1fcab9cc3684b3fcec538fe89a2c878feab1498a89ad2496c4e22eb7b8458a53f88990cd459cb43c93b2ac9b3f8b49b52145c560625481b548193b3788b1fc794dc560317)
(br 93
(k 8 11 0x94d4dda8888529e4651c21cbf2f12f5389b928a751e63110773d92f598818abb60609159d1c1850e46d4f2309995c45eb0f2768f88929c959188fa370d12a86c3dea504356825f29e9d84198c949a9159ba842253f46c52cee4a9b232908f19293249521455da950da4553253d3b29a9e06e711236889a8489a3c954c8b30ee3c92f48cda3f4c40d588cbcda4be1f5d538a51423e889a227d9aa1a23280a3a694ad1444489a85ea6a94a4a494bc5014a9b4225aa7a92a89c3e82f7)
(br 89
(k 8 13 0x508a74a90b010732454f0b07ac34428952164621677018d88d9d6f5242ed85894c2e06d705262280a144698430a034722285a3b3792885142a48a3aad298199c525ea51d2f4a6068715695a16777687aa449546c39a9f0b53c3cf71421130d789490674aaac216924abadee2229dc54d51aaa12361a676951578da1602484809b49146c989514c62a234852464a5bd5753c672166b0b067a1a36495019da6c4952242aae0717)
(k 8 12 0x21af51253b61e7ba3c81a6c7a8f53e8f59183ebd59ea713575a424550f3dd1e22a87bd5034d8818e5879e48a9fd4e9920286881cc51533d4e9d19e1eccf909d60c6339f4769ed223accf11676a2e653f8f714f3b517879177bc8c43e02cf22eeb42a8491a3a7a92580923455da2430b6b851c062e5044b91575c5dee216d70f6f72161027787a06ed1d6242534bc5d3a5383ae263ae168a87729ced87bd429c8fc5e16f10fa43dda538a38bc059e95)))))
(br 103
(br 89
(k 8 12 0x8b81de2f3b44616f114e2849129e224adda14645c9c4492246a9e16f512a2164a10a9da5443a85da0b68d276952854e0a153cfc53a2242943278589511a4ac9485a9c4a843a1542ed8789da3446a8450a54929278ea162f0109b9688aa6aa10df2d94823d5a509227b10d389729b8890b2acab91d3f953234ee444de9b8b8469431b2ad0b53c1c4891d11f1508f4a92321122779d887a163c62f2509109152c3e931d4291b12a9ac644e692122871ee371d0674a8679ac842768ea2f393fc554212576c3d157a84da4447ab4a110fc29158ba9622fb)
(br 114
(k 6 8 0x25421a779d94f0b1424a87b0f7374be264dc9ba8448a9e162167729e1ef52a62227d29cc62671342d1d3b89b254a79362049ca667789a862f07)
(k 8 14 0x28c4bae4ad21642e1e42d2eab0a77d853ae61641c8586f1d60e7da9c4b883b9d36b90d229e0e24df6ad1238093b47e162749119c7783aad2b210931f680a6d7240480a8c39e2a7da029b56896896a6ca18ac1d0126a8ac2d5622a5094efb404ab1390a19ac844993550c55f621602b9458455f6932768590773845b9d4a3a90123afb49a9c7389ac2e0e80a8c4b83ac1d014dae42730b5193623a937d91580ab41579ac7e164552d4760e4550f12e45c8602ab4ac5c286168b90b45d022168ec9c37a5d07127174a94a4ec8b1163d487a4d3611d8ba4e3685a554e22e1de0e22e8b53a7445cfe4e90245a8499a1e43e02242abc2c1a547177887928e0e9555839d371722f011339394173bd4738a77a84ed0b34a9d1780a555b0d)))
(br 115
(br 129
(k 8 14 0x10f40945459bc436828b9fc2666283ae41fe5e12144a2a839bc289fd2a2767b26a4fe53073bad4086a2a90a565e2561e87115909bd3a0fe955290f2c64550d9d9fd422862065e4b0ee2f85a9032f37d4c3f8df3b4daec26c9daee7e26e1e41c4a5e2ad0ee4390731aec8597643c8da772f2db052a21a8acbc8a88d21c939888d20ca2972739fc6c8ca624191b39a1e4869f0b031a24bea787f1be7643c418a521cbd0ebb36885925455358bd3c23292dac7f3f0ba60926438988871b62a529836b1fcbd16a7)
(k 8 11 0x1e30b16a21e1ebb09529d6a7884dae4a7932bb10e29f353a8775da9c1466ab583c8453890a548aa9d6a18229e7e954d5e20be99a2c8a8b54d516a77b8ad2e423a739f839cfe6a4551d8da9c2b4b927e53e6a9585a8c485721e32d455214aa6e0f170f1a08a30a378a562e1d529222f70755289fa8a6d4b91751bc5161137bc4431a2e22f2d1172f14545c8ceaf15388b12a7b0f145a943dd16a123646de21172f7b87521c631de0ea75d9411174a445cbd4ef71360f7294ac1d6b0d))
(br 107
(br 89
(k 8 12 0x7ba0e0f30f1d62d68b3ae22f741d0f2f21e41c4dc0487a1af55a90176843d366129c80bb50f2308688b88cbdee1be0e254b524a88a3a76a14494b529e462d4a7979da9187aac4487f1494d92d4a9be0e23a851362ae1ea111546c453b8087f43c8dad65048d9d9be071708b26a286427b979213ac8b9d75f15c9092524292d3e067b3f8a155c7729c3d56a769ec48aae1e23442a551114e4abd44687f2148b1b54a4ac0cdf0b)
(k 8 11 0x42c4ec5ac8e0283824d2aa785c8424d23037a55eb0b53853c2c4590b22d4e935690b5ac341354c4da6f14537c3e170312a10737a555a2550115383c0d6a40445ae480a4d4646c9dc049dc2c80a168b1364fe3685846c6c9ac2cda1fd3f45c0d4f1725e8a83aa2af53b61e8582d6470125a8ec1c47e0f0b2168b90806f17d024ac762b010be22b1f4b52b078b8b509d4ba2a11f1111ef152a2c519154e8f548a0416a48c8dea45c9fa1f238091f45c8fa2f23788859f41de52b523f1783a561aab))
(br 123
(k 8 13 0x12f5da1c4baac24d4e21c5d92621d16a79793f1dc9fa0e951074acbc3b91f24c774a8a5459074fc8b20e9f9dd4f1d1171155c34052aed0e45cbd4e14297c5497c45570311e4b47d94975a844582fa2d4a14352aecfb53c450e2825aa3c458bb4d54e879189a842c053599a8287087508a11844d5427f4592d1494d50ea153c7414975cbd162954f1155acc9797214c75a2b2f4a9351dc812b425e818a9d6b93f84595612a6d245f675cbc284854a94b0f0a1459f67594f3ecb5bacc60eba49732f559fd661fd1f049ab4b936a2c5c966eb0ceab4b89f9dc9787124501304de95095454d52950e25ead9aa2c24cbe21c864ec97a1cb223a9537888ab498ad66afb10f2990f338a522a950feb397aad4f17)
(br 83
(br 139
(k 8 13 0x59cec0d236cfe6aa126a0ee49b0536444938d92f4fc3fa5f3355a16f114f379422551127e774d935858951dc0914ac4e5a889bc598a1729fd570721e26cab9f84fe768d2856626d162ac37a1e932849091d8a8fe1be7f3b4ac049c96a4bc378ef3f9d897a7f3550848cbc4dc3d2608d87ace22fb0872ae7608b559649b141559211b6173513631941559314d6167f22a92a5a24296aacd2276b3468ab25b1ba08a0c9436cc6166fa788b26a7308b3692222d1b5a8fe6309b4896a3faac2ac9b3f9252ad2242cab26d6a6f9f92706746a832506746cc443887a0aac98a2a92c2ca191a50c6099ea69b878989cc2d52a22b3b42c7da169d96cda0e2b524260a547da7689599bc2d93626b6b45a1c4a9162d49136a4c7292548515a783aca5155aaae5f03)
(k 8 11 0x1f6b31f7030695d888aed67231234743bc852a1223fa1c4a9434f598508ef1d1136a87f8ea5f1172a06ab1ca598729fd5624eb3396230b1ca12abb818289aafb22281aed66394819cafb26d26136931113d576b39188ec1c8ea463bc34474d543895808957aacc1de3a1e4771224ecc6227ab9494a8e51e22164b397c0d561bc2c956262f537acc7aa8a18cab2c8a39cd4f24a4a6632737c0c599112c90327ef537b96170f))
(k 7 12 0x176254222fb43d2566142bb2d45aace4648d1d0ee2a74f4ac342271199932e525e216468892f48d6ab355911216434e5559f448d72445569923e4388fc2c569728fbacc613625a9575acc47d2d4aab4859364550b54c3f89ad575ae4de075c74d53bd24379ab2d1ab110b94089b3ad2b1f55c5d2f07)))))))
(br 133
(br 83
(br 129
(br 152
(k 8 13 0x1fc28cda6f1262cc7737845ae47755cbc53cce9f1161226f518594d49f1466f3987f4bc6755cfc13a3c9fe6e16a3fdd49922246dea4466a5c62a6da7b5c0bd1a972889cca322c459464fa78a2c643b94645cdb159fb9c177459473f11622547370fe4997745cbcbe1fc4fa44498b66d1125e8daa39d84888d93cda9311536a8c558c63a8631d5e236a2e9e4d477146bd14f9a9b41132924c5b28cda6f18e4ebf1293c94f338a54e84dcfc46d3d4b11a2648db89652107328e96a79b62a2242362a450c1b89b44daf5ea27460a964d93a450a5305124696521091484ce3c93a990894a4ce6093a4daf64b0f)
(k 8 15 0x7aa8a9ac6486a8a2fe6b2117e879ff2917e46e8245d0f3fe4248c9439c9ac9e1a282f55142fcb530cd632284a296ae743c1fd7a5a95a891ea39cbf1d61a284f19a91950e8a6d94cfc21e9ba032f49e8a50ce59487744487b96320fe1cc2a95a7f9bc45199a91b4bd2725e93a7f298688793b112225a6021327fa89545fc6e4aa51ea4dcab1be4a0fe27e7f370ce519bcab9a87922290a4b4f6b88ca5292cdc45aac448e53f9466f7f9451cb194844668b292972587acc27e44d75ea94a4209fd0472d2dff29868368e751cfd2f1274989328d12242ab1d516bf9a83da8d0f2ba9a904559225720e4ac113e36916164a7cd44ed4fb89b66e49521037a8c7f0a3a787f9d86f399b6a3378b9172769a86d9bd3dae17f3b07b22e9e28d7f3723245e533f7389bca456d161f15))
(br 135
(k 8 13 0x14f3fc0e72f8c88998bd460a2a12b1d4554273860c941cd1b4fcc4283254aa6deb1706739d6a182931658a88d6aa856646cc128a8a9438eacaa124b11182e74ac844f51d46529183253394623633ad41cd12304fa304ff450cf4cc9642156670eea30b2c85da8e9ea739f84c8b546cf478a23450b59ea8a92cc4b24c4670f667912294cf8bc6c6794a448613da745a94aa28958e828913317acfc3e8fec14daf493890a533d7887fa4f1d1659ec854224aff0a19cca37face2224c7f99ca31cc4a5e2889649083ecf5e29b5e919222a0c95eae5)
(br 141
(k 8 12 0x20f4f4bccf20e9799f2106f33d427a867a6c7328dcf3f0de1bd261bd42495293c48acddea06f399473f0e6cf73c5c1ea755f9ce6787535ccf39e4217726e7ee7051bc66af58ba2c7aa0e4de2e6793527eb57389aa8511098bc56ae722e27e6d9abd516122f514307126508912d5eb1722250b3cce9f0b528cde27c6f1467b5091106f90a8448a6af56b86f24c27e6a37a843c66a37bd62e06f4a922734441ed4645a859eb322212227ec31d1473913f9dc64a7c860e305eae50931ee5e26c4dc1d3e1ed7e1ed9e4fc1323ccc44dc8dae12a3ecfdce9f157485124a8992429578b3ce61db4517e6b9cf210d74f97e4859f4b0d7978e735d3e49d7e67cd4242894f87167a6d1639c46a7e3dafc1c51619c7b46b3d46bd)
(br 147
(k 8 14 0x27e83cecf51125292ec327e3d946888a1245eabf1ea1829fbd4f66187b19e5161b110f6f54b90d4fc4fcc17ac5d46950bf4be421271733eae0a51d4cfa2a6b0d88878cd448e5e4a57e4a5353d8f13ac35ea8b2227a83b509862234b318f641ca7d5d2e45cff0711ed427ab3d1608d378553dcec45c446a88d33c469be2ef551accaba2255dea284f53fc7ab3d1630c11d4e6bf073ecc62ccde4ecf6a1167110de3dbd4fee513f8386713faa9395553d72a6b07319010aabf3d8389394a4ba4f602cf1261b4ae3883e95cbb2f05d0d24a913616793615ccf9a99c5f8cf06d98a221b5ea2aafe6a7b4587f22f3f2fc60a7eff1164d4f54e50d41b3d46bd)
(k 8 13 0x1171178aa42e722a39e42cf21a167072fccf1074a8e745bfe422234f33cff72894cd50d21b150bf7399e1dc8b7fc84379fe1d4bd2cd9ee551d2c5992a187078a8ff729171358bbc4949358bb95ea18247529788678f6c190a55ce22ef50c11f8f6e726a3f8bfa296a252cf0671fe6b177a9170db1d23a949edcef122e53d9e7f9454d419c7bb2aaa33c7b9a9542d513315e86a8b1a9e7f9d5823f155b1a9e12ac12d4b2b09edcf21458951dc4ba848bbd486b9c4a886bfcee35437954955087f99f4b1fefb2fd7a1313fcea8b0da3491a234eabd22e6aa869573c843786f45ccf3fd420ce94b3d177a8992428d5eb95473f)))))
(br 95
(br 129
(br 81
(k 7 11 0xeb25690a52ff1297aa6a4a47fd054f4588ccd44a4da4a5d6f50da40c55323044097a3ac894c99c276767f852a65d67792cdc4a50d4951225331294c14992514b412029291c3a9334f1299fc34df27075529271c44666a8acdd162950d45532768458774ca243b97aa5102c192b9c98a6a9f86d22c4b4483691c9fa7c8aa4a9aa26761ea9acc49aa8244c964e3d52117598c5442903254d69f17)
(k 8 13 0x8ba44a122e508a1379fc75a2a2655a09d2997b2507f9787f5ea654a8309d8a98213560ab4a7a1aa53684d62ea55e85324e738a58bc6c9e15b15294b310d529e44354a9d3fa4c0fe759de6e1dc4c525454ba4544ec969e7f059d3cff2f8b8991d650922454455253bbad333733aac29892b9ca7b5c244d7178d9d61b48d24ae733a7c5086d98856a4cab598a7a862a1314569f17284455424c9fc455424c46bcd5154f9b6d2167294c44fe530d15659c9453cdf154886f18cad27c4f95649ced2753227cdb311424055a89033a64ab53e6e7394f6bc5450853e86d749d2655ace8a3fc4c4b3aaa83271122249fb1a4e4d69f1708aa6a9f36932d7142e7908ab26a7aa4b270a137899106455254c99d5737142284de4fb5dd68b))
(br 117
(k 7 12 0xeeb913f46deb4735c514a2a6ab94963e5089930c9a8c3428852746792d1c8891142a3e9724ad74fc84929862148b495358888b485424a45691b35495eab30854d4f54f9271d4789011c6ba851554dd0b1d1ae9bd1426ea127e7ef51274dd464fcd516262b6a6e5c94b4513f3526a989274d53f94bd53227c93a2c9b87793a8c4f9464e9332113e4ccd64abd)
(br 135
(k 7 10 0x45428e4a0feab28e62f50993b52e1dc80a4a671da8aa4a9790892a62f58ba7c4b833bec9fbb5423ee2226317495eab3042a95262ac928ed4950a9f338ab1254f478d762e1e532a51569d3f94524a4d4a48b932a508d214be3bcfd46bd)
(br 141
(k 7 11 0xb31ce9ba02929869f121509010918bbd53e1eac359a5c8084c62f711558bca493cd5ea1d450af45c8e29921b01a281bdeb174352245ce712f6b9558bc06428b27e4fd7a1377aa65254f893c95661ea33d7a4fe1b2739d1649c37898d553578cec9da4ee724a4fc1be4e244f12fd6e52494468ea5f0c14097a7198bd62ea3)
(k 8 12 0x25222e622533739e6a86bc4a393b2e5ce51c88bfc76c7d2f210a325d4225f171da61a5c4c62ea37a8102718ba8dce28abd22ef515ae71297aa5de230c5ec5ce728e26b3b8b89dbb47dae5cea323e9790cfc186a52861a14a9314a7b5e88897aa522e3d5f6a1598b34b81edea26b1139c8b932f53f90da291190ab438a02203292649aaf6fe17a7117ab9223013d84d57a90ae4aaa8b0197a85164441129992b9c679559f9821c4b9103257389892e67982817ac5c41a0219e60a3e73a064b0d0ee25844becf64948b8887523448935257aacc3ec7db9c40bd4f61ea7b39e621f6459ed6645c40525328e28b12538a659e126fb0ee9952af54727)))))
(br 103
(br 89
(k 7 12 0x33a02a13d44d94b2545c3d62e9f83bc95ca55cf51573d4fb3bcfce539842a847a8f5929f6910f58b9f635e4a9533c3c45d3e49455d0a43d7b1739c6c938245cb3714b279282348537ceca12f44fe1ef58ba8c55e6e1f75729e7ac544a9eaf19f850cdd1706f50b5e364447f94580a841754a91af4254a128cde91bd64e8b)
(br 85
(k 7 9 0x11f28447e429f8e5484f1aba5c4088bc548b13245a2ee550883c844c9163c62f572028bcfd2aa312e4fe424f9252829ebd62e1ff110971e682f528492a6dcb0f0ee458fa0ce7dab9ae23e9735e42222929377aa543b8779ba85ca0959ac7c9e9378abd62eeb)
(br 94
(k 8 13 0x4948bcf43ba7445c132b99f93a729de1e731ae274ee8bbac2e525406ae8d83ec9e8a0774cae6424bc938d71de5e8348dd68b1323b879c9d164bceb2829ea870f8b873a2c3c521394eb3ba644f51d3d61f179f9fc1ce9b7889b937809cc4dcd780a2e361ea4052a731ca39d1739a6e1e26488a0292d5c9aa42d709b87c5dd69f13224a3fb9d164e4388713fb9c3fc3e2e1fc674ac41883939019b8f573a2c9ea6a458e53d535408e53d5353fc5d4239c15e7e46d3e33a649b8751a64e3c5ce8b1d68d9213c5ce5053987c5d2aa3)
(k 8 11 0x28473a54214a14588b10b1772a6c285ca3d4e74a8e51ea73a564a2249b91aa124a7a8f539e6a4da045089f9bdea2247373a562e12993a6e8ba8420e7ef539d16a307ac3ceb1fe2e0c17ac5d4643c8bbac9fa2e7f1214093b47cf5182e78ba8c3d62e974a8eb10f3adea9924239e3675a1f174fab4428ee46c7f739274588a9eb0f3ac73c6c3d48db9ce69522e2e26a929f48b24a133111331f0aaa145c844592a2a3157ac5d2e1173f0f58bc3c495ce39c92a5c8b908e725c8b9ac6c25cd79a84ba1ef58bbad3eb9))))
(br 107
(br 89
(k 8 12 0x48421b5f2826f17a7aad457de7173f87b1bd2f22a24eae5e837d3e22f312e1b4def545c9c262f58b84b957253d4bd45cf217b2507f7ac5d830f0678793e24b5122cc19aa424ec254de8a94187bd62eeb1364a85a87545cdf312ea8b86f2ae9f5aca4af8671314faf6eb253c89b95d5f15f3f8534fc5c3385319cda6fa885f494369bd820a594ebe3d95f2b9fc9bbfc948a7c5d29339354852926a949b6866f45c0c0ce7b0ce4595e5e1da7b8787aa230d4845aa4236c0c242a12b888a544a516a136cbd0f3782d6522357a123378b9cc22e8537bac4869e94a5d3f1b)
(k 8 14 0x3fc5c81a2c1fc6f4583fc85323ac7ac3e2ead24e3d51b3ac7aa030d1cf21458eb1cf1528280c34838f64cc852a0df431ec45c6e06b52361dc2b93dd620f1b40c33bae3e13128298a7b015a99e1e41c7b554e722ea50c18bc3c8bbac528f7033faf4132b92d64225c8b4351712f211ce515570da9722e6a26b0790ae4739ea262f539d16435214bad49a8ed9088398880a245c9133145af6364a521242ad11644529569015aa9422c99449374943fa650656836cd49b8f7255c92910a8d9453cc056b3115f4586d57e2e0fe90c5d5a107315ac56064949945c8a94b92c0c40d114ccd481a422e62ead1ea9a92922aa59073122e06b52be496961258fc0c45a824be4b214189d4d52191af5d69f09f20f1f9083bcc48ba429513a33af61e13e4961e9aaf4a889f4e9172127a8a84ec851583c5dd6ab))
(br 79
(br 97
(k 7 12 0xa5242e50f58b8e51eb172428f91550c1d2f3f0ceab878ad5ea43535135aba428547c9a9294750d455353689548a42a183c6c90894a4b117284a90b210adad9064acd60e28456bd43d55a5f4944ba562eeb)
(br 89
(k 8 15 0x103394f512b40cf28d8469849172c940908671de534580a16ae4543b9e6060957899c809dd7a3c54124b317aad45e8bd8d85f25501067a7aac80af67eed20640c40e4aeb3c9033d41dc97948778087790ad4909564857aed9f9214a43786126f1142c95caff2029aa423ac4690b1b9d91b3ad7a17b1b76c1c1e2f51ea90a8e7e29f57098af6ea671e41e64a49662f58789d9fc4a5317a9318aa6b3f2628a9512164a9a9e41053622a419d8244be4ac5525a799e0628c9a95f1224ac6424547317acfc928a8bd65e839e47a891214f52f9194a9759299dd61bc92a14818811e491215ea5f10a214724dd0f25d1a730b510a46a8cde06e7319e6f3b06f43cce9b09583a7a929294c5257abae3717)
(k 8 14 0x4fc15a4a90b574bc8503125818254cf4725d259091d495caeb1ca139475254abacf226c2567ea31573c93a17341061a3c95caeb3b87290175a841ddd69509549501a388a9d725aba6cce2143cae4929da9527e4ec843d64a5cb952f0f1ea244a381887bd4509724a93624445a04bf038a878c7c87bd52e4d485172509030f2f5284772067acd5322850a1fd5b2f122428f5569421dc9b4a99c408855692aa375c5c89a3e111a796b21a592139445dcb570855aa2a72cfd464d444442cfe6a485ca9926a285398e8e590a2b170f19aad5d707)))
(k 8 14 0x8fa044863e9fa5453e22e5095908f51d7112e5caff1ea3c47aa4a7d2d4a0a72ed24a7ac5c47e7f214a892c44f524a455eab924a9b72c3c2d5112861a2431f1433f4a8529430d12a55c8494a2255b95fec318612945521a7a4e759bcc350a22222395ea6310a394f2ab1e69309e98cab42915498c14c53d505eb171423962208998c5d257a9bc8d94f9f890c6d2646d3f7aad4127218d92b485821193197ca13d67eed87855986e51da61917211163ad8627f1d485274a4dea110f3c9163ad270df0f72c441cb2587a4ef57facce7))))))
(br 77
(br 131
(br 115
(k 8 13 0x13b9fa1eb512243d4a6189d9d56abb1465c8c35da0453887a7ea71e29fa6576619295a8519e33f0de67c6e2e2e4265ae61ad43f819e5b4f3188fa5f633b89929e7530e7ebb90a54908ce19d6a29c94ad61e12a99122a72d43f8f15acd4214954c895539295ac85769f16a131539fc4c4feb58793f0953bc3c9f9fc4b51b8bb3d462630f1294d54e4d5295abc47d90a3eca7aa8a73ed2a29e6a1fc770fa428c29f5ac8576bd12a1fd7a115989c494a42955a83c4f25189f3fab44ecde3d93b5c4ee1fd3eb513a21e9f9bd464ecfebd538948b59792c245214f853cb5318798c10276c55193f8a722ab54fced7703)
(br 94
(k 8 13 0x1fc8b9da5541fce33d5ac04338b54ccfeab22e2d602a325e0b596cbde6bb0b60de3dc3d3a46cb525e91c3cce4bd76099a364867e8d37c5d4648c91a2f1d27e2ac7b81cbcfea722e1568bbac8e9db0f428819d7173b53a3ac48e1e675a8919ed1d3fb5c3b4a7274b50ed9c8ed2d65a262b5878e599a37233db1c3eced4292d0ee3a902444f69d6392d3944c9db271db0f25222294c3cf62743e8c32d3065f333f92d44496ca49a9848d9ca991294688d254f6388eaa721eb28aaca5194e50fa9bb437c5d46cf1212344065a7d5a87d0fb2311a40490a02613ead4ce4447886790a6457dd663c5c80ad4ed088cb5d625b01878e5156a5cd6424b52107d969cb11aea36614293b48c908c2404f120278d7e2f3f16a1e2594a88b94457d3b809850b2d0fa329124751130b94fe9f)
(br 129
(k 7 10 0x1fc1dcf643d8f2f25254e2297aac31ebe26ab929df616a8d15a5ab544689597a9cde4bd5717115485294c8436bf29485015a880aacbb26a8a9ca9925252e6a1e50f8aa5a4c52d72a9e222b43fae4b516a6f0eb24485338b9404feab8b85587918f1bafa1f29061a8cd45aa973105da065e43e8e1bcab8bcb5da9f)
(br 80
(k 7 12 0x3faacbb12ec320c61875aacb98ba04226ab2e61e2ac5cc5dd622a9930ced5da7c8e9178a87f33c979aa7a474d523aed30c309dad733e9211b9aa2b173ec8abb5721ac35d246a94a3b51742cf428d3346e2e45cc390d5602b31665c8fb45c3ecbc5ca345ca659e40446e2a9945d3e23a4be5a8510a13e8515577351071561b1c3ed665d875aad062ec75aae2613f1709f8bc8432c7572e5)
(br 59
(k 8 16 0xc348461c9c8a8ab90bac21ac3939d64bc61cb64221b0f14ec767ca4728eb5593952d15485270ab7292b0f08d728714acb428dca63ced4e2accf7d890aec53976c761c74969327d986292fb598999f7151f72172855ccc5db0e1af30b9524235830f598204918ab0c4b50f5cb3d8eed15619eb312e59a1a72aae662acc710f4cd56e543487a7d4e1334be92b331df631d87111554b5562ccab17b09590d8cea23e7599b0d2e13b9f9bd1d518524de5cacc4b92d52513478fe4faadd717)
(br 66
(k 8 14 0x13567ab4b91d6ab079ad5ae6199e156d733e2e9516a2d61e08899c619a83099c7f8baadd6222eb1114c96a264b591987215da7c88a3a11e3fc5e5a44488cf488db66a33c9f4eca8c451d16a61cb48da5aed4a83fb3d7212f27e5ab53b48dc5e021235aa2f0121f1124f2112788cd45a8d527e2e61cb4758cf7d9871d0e24b60260bb692b30fe3b52d878998888ea6b1baf8ad2e4b5978ad2e62e11b91c5c23690c75114c9dabb26a57e2e76ad53e1f491c5cfb1f676acc46e3a9695146d2d9aae59e4651111f9092f78a233523690c7457c4fabf358dbb44a8755681462f215a891a7d772d61b1cac9e62ae2224688aacfa2429f2e43ad3eab4c9f609f75aae2ee5)
(k 8 14 0x12713b330b929cfe2aca730d2e5dc85170794aa1e2651775a7c25d1a25c7da667f4aacc87a667596627d76e508d8b85ca343da55f60f69d0793d93e952354e25425f4b9a8fb8ad44e54c89561b1c25ecf5697625e8ec3d5661875aae2e1f4b50fa5ab5c4ce22a7060c7d114bb0c29e462ae5e79986176f38f8a707d4baacc388c844765a47d860ab96a22eb6b9330df1b53c5d2a22ea7111759114761eab14a5390f55b3dca3b51723a4ce2e799bc44b0c799562248d22e6aa54ded711a5aa028f11a80972cf07933cde12f3fccc3f8deeb8b8a50f2cf7d98711598ad15322f2f2048aa655a11a40c5496cd572cf11a1d65a978a894998a42b58fb0d8e5b)))))))
(br 129
(br 115
(k 8 15 0xa7a1eb92b41d6868dad41fd7a4a4755a95aa70aa1da91328fb53cea264ed4292948497c6d6abb12a5e90d13f94c956a13190a1ebd2623c67eb525a4667e4a52d87a8c98a5e435254667e7f538ad242b50fb3b57256897c6d6b31639ec8ca1a13e97c850f1fd4e63886a629a95cf10a786b5c8784a5254c52d87a367b2f8fec75a87da632113f9ac6494a6a4d453ca45a947419fc34af9419381f94741878fb16a4897e7e24298a1c1757a6f12e5e1bc3ca7e77255da2498a6a4bd315d8bb4d6322232711153cbe1a224988518fe71a8af4225513883bd0de2889313c676bb92a947d8999887b4bd1b4844feae22cc7978ad9acc56a293294d45aa4a9acfc496be2d5259fa9f3b29e29e622a29d9bc38a1ca8a648192cbd7715)
(br 107
(k 6 11 0x4056a9f029e7959cecde8783dcb47946d3f1111b4f88d354b63ac8d35427cb54487f5286759941235834313f1b37851cb428d8252c949294741030603254568651a361f17)
(k 8 14 0x5dd4e4b5725a1e4bb4b64b2f1ca2ee5b472a62ce5e1672da3bb43387f12a673794324e1e1e4599d67f07921566132792462a1727f22692985d66755c5c9493e888e512aa29ca7b29490a52eda389d4941ed3aa54548a982ed978969bc558a337cfc3394612a3e8f2c12948b0f01fd4a60aae9e3ec519bcab9f8f549492d0ca387d043ec6f9f86728e1e8d043c5b60a544494a60af4de294c143d26295151828ad3c52a2ab555cbc4487f2b4b53795622b2924b3f0cf314bc4c64a8ad0e1e9f8ba9c498454a39ee1eed4f9292ec24c9f4cbacb308dae43cab532539ec2d44faee2a24d662368343cf6ed9789921e930ce51a3619ca3a995c31819dd68aae4b58f86387a3412d59a4cb687cbc46c79af91587a7e2ec7)))
(br 128
(br 139
(br 135
(k 7 10 0x95182a522a9e88f3cad4948cf27e4a33c9f24eaf93f499ea14254c15391b1e4c1678cf2c68dacc0b6713ca941c52ac1a4a4c9e90d5284f88a46cf44791a4fd262aa10795283ca949d2c6959294d4f49513f498ac449485296b4914b418689f27e23566b513a60a967a0cf69574b695c8d93a306d35f0ce4fd3d2b88d9c461a08674fdd64abd)
(k 8 12 0x2ae8ea145a8cf63af4a4a3b3308d6786acf45ec94aac767e27e47a5ed79992f16a9f4742cccfb1a4ca105b4499e7da46bd63c840fe90946a19f8770229fc51a2c1fd668150a22d7998654fc61cccafcbc4c6f69313a4ac458f150a12f4854f8c72844fa14bd6784fb1ebe214a119e9527c2153e49b1c214a59ea4abd0bd5388ea158f5f278224debd1235eb5c8ea5ec74ec6c438a54552324d2a4342f94a4bad4ee48c3fa244ab041c4fea55e8771163f946c106f24cfeb30608c1529bd16474febd6b92f16a59d248eaaa1fe2aa122b1116693246bd6387f24a9e9498ea14aa94a475498aa85110fe0eb552d87f28cde22c7f91af59f27))
(br 99
(k 8 13 0xed87a7c76a22c314924b5f1f7110855ebb49f830a929fa14499e6bf1d8d87b4451d3b64e07b4aa9d2528a4ac4446d2d5ebb61ecf2225a8cf8994919f45454a5d443d91da4a1b5f8d92522aa4c442f4f6678cf908cfa4bb61f2f0ad678b90fa61ab50e292869d4978f69d2562243c4f99e3b4b587cb433e5b3f0ed2d65b2113e5995a0b2af9ed6b4942887a42b908d9d65e46d2d87ad5261654b51d438bb4fa144fa667d987155090f23646d122d5d72f25e870ea4a91d42b3c0a2b53e85a994514a828cb492cfc28888d455f30c6d0a9f1da3e90f4853f5c8892748da554e13d9f838db55f96c3d1b5a9ed7b23)
(k 8 12 0x2cc88aac24d214a8ed2a69fcbc2e91b38898aacce54d3f3dc8d7aa717a2f4fa5a83d8cebd53867526222ac3d912bd08533acdda9f0fb12f2324251c4e7e48c89af5d610b212cc51af486a429f897a393c21d7aeb8d8ed14f0d1463b4eeb30a3439294bcc13b4ee0e2a5254a353af61e0a756c342554692916b31da2cd3f3f895494a714fa9bb5464a52f44488bcc9791a76a832347516bd93b3c23abd9788eaf59e0fa5aaf64621a5eccc505252d5665ec9de64344fad41be5e2153e28c79a2d9eb30a496d9e4fa6648d2f27c92916cf908f327d6a08b37b3c4fc8dd6bd8d92f0ef0d24a444de5a891a534976acc889113b59e494a9bb4b597846d2a52a9c9fc9413a7ba4aa6ed14957cf6b591af61ed7)))
(br 125
(br 99
(k 8 13 0x17293c543ace515a50c563e2f4f72313b2867e2d63e4fc56c7e2a88b0c46d7a172a18a91509d9289d1e6830f7682f6861314857a7b8d8f30f8e82b5d74111e1e6371d1358d84ed0e1e7b88b3c50859a34a10398cf3f46bd6e21128d2cca78c846d66851312a31546bd5da2b41da8d429ea50acc4291b9190f598a18aae50e4d47510a8d0574752aad0f23c49ac8446c56ae50490a2a8d4768628636b90731d48f9091d8daf59e12146d0a3c5eab529c3d4429eb63478958dacd87170b52f8a8af632246bb2471109513d9fac65f5a8398fecf5cc5e4247d230b92d4bf3f09a8a8c95358b97d72cf8d8409322889933c7c469491323ac5d352f91b4c44fd4f33a76174752a28d8bd25353888da42991ed2ab50814aab62ae7)
(k 8 13 0x498ef2f126e5222304ab8e8528f69d3053f97af44be4e17b2f8d8225194552a304c372bd41cc8b90946bd9f8c12871513d4c5eae51314953d9f94abd87c5c3b94e4fd1b1493bc3d664844bd214393f27e8b53c6ca388b97bac90a228e88ebad3a1dc76a5e8ea9ce70f5e846c5442942495355ec844769249a224944ac857a48497c44a12f5171b1159887a97b3f2764a9789d3063223a9eaf47fa1c3c5053526b2f25e955595a46d2f1ea8aa0415e5e955c89aa4b5726b1b26aa8cbd7aeb8bb3c51a4e0beb52042f99e958d8b923645d16b51122f93f3cc54e3e9f99e2a23e9787f9f9448aa7e5f4aaee42146225235da2f21028e32516433f539171458ca428b67c6d7ae7))
(br 122
(br 135
(br 139
(k 8 13 0xc14452d25e3065b1928e5c67e3048ac44f1a1c948ca1a2f45ca064a46497a470d4b4ea0c260c64b689fad92f53c342cd025a57b2544d042ce8233c40922b38682b48da0ace5a12246ace222b485608246db0d05697281a0cb4ea305da13f19e46b8a441e667113062b492922f54e2cc5996b5b1ca3057aa74484fd0c4693f498acc496a864fce546ee214240cb4e51662d4e2409e6821665e96a5f17aa7988bd46e224bc5729d833d)
(k 8 13 0x293250911ae61a4ad4a08a760a62bd26635c9f5a9594b5492f49f538539d44bd0e830d26626497559595047d2659ee514e09f30b3e82113415d95f2656a0fb4107b506be4be9ab5638f124b2314e91cc4339254667f415eb9ca09ce282ad6781fe7e60b3d7a17acf72830c94b559bcc3c8ad1ae8d3092358d1b5e8cf4944f99ea7638cf26611a6192acc99a4aab262a772c44608c14657a4b433d19b0cbc3ca325348196d058eed))
(br 137
(k 7 9 0x9389728e7ea723661b9c45c1ed4ee54b8e52f4379022057a72c5d46156e5146bd25e4667e50519998a8aac55902c196c5dd6cf09f7593316af1049ad4b6eb27e47986978b8a0ccc56cbc7d1154b65ea71722d92f176791b2d48fa5c5ac542e64a8bb3dcec7)
(k 8 14 0xeb46c4be3667acc46c91badae49c45bad9ebd1163ac679ce8b30e3e22ca71cec38db1c33e4e33c61aee3ee512e5059e25ccfa88cf4bc8f758cf7289711e6bbac2eacc1e475a09cecf0bdba9cb239389f22ce539c2a8eb3c9cb5f8a8e748c31c9fa4d7e37170d7096a7d769fb9e469384f8b32d491a9e5ed709f5d986246f15a845cbc78cfc48a7d4ee78d89119e991465aa245e9765596a7119e3aa528a817715509125d115508bb44954752d6da8312e8a9826388925d15738a367a563e15ab325cc11321e55acf0a34c93f489120ab489831549c5a92260c6e9227c28e4ecf075225e248b1eb65f0a35e96a559c44b8d7598f14b473a8d9e30478cd451d0512949498aa541cf3f27c305164bb3eae4fd151e260c9e5e2669f9bc75518246464b983498da9e2f0d)))
(br 121
(k 8 14 0x29422b1f4aaec22b1f4a9562957a0ff2746d66d7172459ca4cd1b0fe45c9d7a0791d6832759b3c2f6668d9464b8b51665597b3f05696a60a548b2d8a52acee5eccc2b4b32d4b62d57b1b6b85a852b0ccf4591751cfc5a88b618a312545af59f1b09fa6af1077b6c565e4fca4c542552e5154a5147f132959fbc63e4fd1f8daedcf0d1da5a896a22951de2e254a11de1a0ee7d7292d12b1125a8896a76a35660994a84ec9515294ef0d0778685f908a52264abd7384cae42555b0d39428c7f9387f1ccee147410e63f9464ec95cebd1461de4a76acd9f0f)
(br 135
(k 8 13 0x2ccbd17b1f4f43e93d53b94728c7b6c940aaab31d321554e33e3e0a52559e6f10d4f59e9914a4aa9d7b1d12a639ca09f5aacc55b945c93f5ab1d0a0d79296a53c34e516a72b1d2619c3f89943b3c9f8991f5ca1ec675ab1c908671563a9891d8da9d7b2324a4f892985664f57a19e9929c9199f2563829e86cf12530acc25e4aab72c44908bd98833dca4a94b438e846e829caf45296b49869292824f84aca54e930774e96394d24729669493b1192c5c2eccf4a9258b89512329532bb27e97a2e91ad61a28a4aab40eb3d4cae427b31b1817e47434bcb699c91a527b9fad58e4a43a90a539315acf4255328b89553c745389ead4a79188b9d49d5291b14e9d67c357ae7)
(k 8 13 0xd71270711ce46a75eb3c2f4b52b64647463c8dae146bd67c7c31cbe244b5599822659e25ccf14e6392e16b494e64e46e6a5718ec33a8b347c2d58e93448a30ab67cbc8f97b1d4ec5c26b272829ac6d6a5d81d5354598eb5236bb16a7b9f8b52bf1327f1b095568ad9d56b174b89fc5c4e54b58d3f5dc7c22d87271465e9164fc6d4a2d42d43aa9516c327e8da9c2649512a939d55a26a894f48f9d56ac729e9f93f31c2057b359788b2649fad63e12b354faee4648ca331c28e2f2711651c6d9ee7))))))))
(br 140
(br 129
(br 115
(k 8 13 0x9a9dc8b0e620cfe1b52145af4225314fb1c1c51622d1a151a29cdf61b49d895302a8a5b3b9fa1e7b5187d9cc3d9ae9da8c8b282a3c3c1b4f645bfd82a718e06f60c957a6a87d9dcc7518915284c8d5a097ca0922245219d9ff254f8c1132a326aa5091929329f4a8514de3fc9c22a553f93f3b0529be82ff5093713e2647b9fd8c1853e1fc319de7f3b07b9b8a53067628e7eff53aec8a87521d822442ed0b312422ed0a6aa25154f9350859a9aa893044ed3735a37155091508b298bb22c7e751f626a6d5d93f4cd16552529a8469b6771b5382467e11a48cee2a6d09dc551a21a616a891484ea1866a891221546d4d526469353ab05462a260ccc45d3ba89fc86a4460a8c489469f07f28ea2bd1358a945a89b54abf)
(br 127
(k 8 13 0x14a6b2428b2d45293f22d1260a8c132954389ba845366ea3a253ebb1414394d3ad3eab0f65589d9d6458a54a64a8d2a296a4a45b54b08a5254df41439370f645a942164a4ec8b9ba8dae2349516b3711a4dcaf254facc95a7626f4d4b62e1126d435210a541a6e6ba084f89fa2a14f522e4ca96ba1564f89f5288d24566609144f982598a344c844694a48512bd92afc2ccc19d83194c675ac2b87e31d2d162236b0dea30c62246d37d4c9f5d8a1d04b3305564dc4e9833b0c1186d73f0991b686132949eb5b5366e182a8d35299f82c92aa32d5219d954528994a9eaa28835a93f12ac136d1cf6a7)
(k 8 13 0x2cc55a85070a159b5c2829f2acc250afc6b8b3638a721eb34983954a59a1d7e0fef7166989d6bf558f741c4d60e0bf75c961e9bd4c4a5516b93163a0f3b0c22ed3220e9529448a1ee553d1d3f110fe5588b2d437a7643c931bdd6b36b8284a8a54de43d26b36389fa2c50531878a31cc639fbec5a9224586721e1e14a4cd04feab538931ac354e62ba9ab9526a5182988159cdf6a7135388731fc9152926b31421b4c153a2c599829884ed04d515aac459277d86d9d84b13f7dc9ca893b3b14123676733793b55a8d7e2ccbf1469b97e6b14e2241b54f315fa2c12b3f59bac489d60c285598429226714e7f83aad3f17)))
(br 127
(br 144
(k 8 15 0x30cea975aa0c9da9c186975a946558a6ad45a97ea32aca5a9c67a5e12eb5a6a0e5a28cab061a0d2eb58f8a6982bf20c60a8c354759fa9dce5145162641a14d550a2c285761dc26576e7928eb099a2a4a76aacaea4a76aec55976c34284bafc39d32bb6a8a30fa971465da3c9da9d6a9f09761883cb4458a37db9c305473b5392d39d3b27c87142991467511f39d3b298f625aa7288a76089d12eed5098d76176759328398d56951f6609168382d4d55387dd14a73b52a6d9d89294e8926e9294e8d21483a565a0ae8392d76a5542b314b53956554aa35845a9c45ace4e29ccf1f6b32ae1e12ba6a767f13e9296a8d51833a9d2f1124b56691a0e9f13e4a8955087553b9d76bd)
(br 94
(k 7 10 0x4448ea8ac145a9c2bb2f23d16b308f4bd6a8887f23c7a953a2a9d421fc8713a8f23a4768aa760aec50a22085a99ce7114eb5a88459bd1d39c8d60a8c4e5ea3ee8a0ea67cb49d888fb2567da8c54cde7d93f10e44d4d4ebb2ad830f16655836ad5455391728aa707145ace220bb22e7e156b5cfcaaa714e5987f55c5d4211d4bca2d4d7655a9d82f7)
(br 134
(k 7 12 0x29d16bf14a538889fd2a29516c31420c6a730d22444a145aec56cb522c88b0c9da9d2230d42b322e4ecf5538a161b0427e997a8e7388b32e2f539d222824ea547aa5a1ed2e2ecab2aa9d4212aa1089a0bd5830f18622d4e29ce712a4ca85765585ab0c25453a45ce8889950aecabad84897e24586e717e5394561a84a2c454a09529d22f51454ac4425f5b50d4ea15989512b1f14e55bd582f7)
(br 89
(k 8 12 0x71284910719e8911c64a850eb46885388f71167ba962212e85609648889ea14e221ceb1432722ef71da5a91697ad850cfd179b89ea8b3b1aa8bbd44bdeb0f07b45deaf7539b460838ad483922544e260a165a19475a3496a1e939ee851167ba962230456dda93a446086d53a25eb5d07f1be761167d9d4519bc7b7a8b5186751ea899585b25c8b1168f276a38b8245ea50cfc5da572d2723d512c18793b161489821a6a32d117a8c4494a85d6284b09432d02d9ee4e22475a991af5445ee95)
(k 7 11 0x4b4e71ea889cf5d17e50a5c28576122f55596af71255f986eb097518529424f92eeb61860a1c518f69713a60b9c43861cb5114bbac21c973d9464e4b547c9c245164c96af75d84391e4b8eef755a545584baadee2844889142942ab75833d46bf1ea2ca9c5597e3d45953bdc23ca5285864fd2d28556eb458879d6a3037a8cf743d82a71167b89f27e8f75b0c9fa5a4761e1231d7baad2b17)))))
(br 131
(br 89
(br 83
(k 8 11 0xb516a30cea912368d156619211c4d2951224bd2a1c491468729828923472a44ee14a4a9c48aa369134cec5292d26af72969db951a4a472d452b110fe4851a2ab31484c14492110ec14aaf40f76324667c9c9a9cb3b2088730c30dee50d4b72c748b9876349c4d4c730c558a88d155cb3b3b88da1cc31ee87a971d22e61d8c9199f270cf2a98633e373b298c311b3b146874343952d454878cf8dbb6865352d4548793b8dbb6e69522a729aa21c7f2969152cf4e2a1)
(k 7 12 0x12345c3f9466386ac544f62e9abad1e3959f3b4b433d46bd11a39522186f752c4422f21469222948b9ca919d872a4475a348b92d9a9cb3b3b8438eb559869727661a7d0a45d35396222947696a9f5e8e5454ed22e1bd8667cf5433726a768b523ac3122ed060ca434d45d717968c323c51b3c678c6214fe913067622f213057a1d71729a8abec4fb0c43d1b4f93b67bb542187290cf72d462295))
(br 94
(k 7 13 0x19ea10fe46c5a9ac769ed8e9f0fe3958e2230f484b51ca5ab1c919ce3953f9d9fcf6a71ca3b49d16a671ca7f87823e668514e9d2d47f7baac3ec9fa1e72a9e3a29c16a72c9d3b53b1c4793f53aac3898290a1e5e4841fd4a72a9cb53b53e27d0f26b2173aec3954e3b5564f89926a72a9c50bb59e1568f272a11f655c862e26b1b485cea3)
(k 8 16 0xc30a161aec4e91e1fc7150aac1fd5621cab30ce75d8c30c12a987159da9c2864630cbb7384ed82a70a74393f4ec9973aec9daac445ee29c8f5d88da3c55c7c8e9cf3f4bb0e1a12eab1512a22d65a9ca5d56eb8ba542852124636758f712a9709d1574fd1e8506742a843392e4ea562eeb13f42a8c7594e7f5591711e6122e9122f215a89d9dce74445393b30d2aa113b276899b47f50cd491c85769f028e77175383ba9c7d93253a1c9092a8894253a7d7627c4ac5c4752245d2b2d0bb53cec4c913999514a8911fd4f1113b2543fa9c7bc4cee1d645e268f33c89a76a7318f72ec8bbac9d9d67f4fa8556e50a12aa2a1cc914a813a4ac454f2f04a9cb2f53cec285114ed4e76a7c4452a4d447a65421f4952153ec35d93b01fa9e767b11f479174bb0c8ba5a20e3e9da7d6ac7)))
(br 125
(br 99
(k 7 14 0x834c90ee711e8b91761ad423e767aa22b31ce2fd0e30d1e33c59c5c2fd0e19e429ca61db51f2308f3699e4d4bb8ab9ce248ccf1277385561aed0633c1cd3261aec6199eb34aa842cd3b21e2e0f6bd115226762349113492a245ea6a713dafdcea327e8892728f3f5e91128493bd44ece628447a7e95599be2e5dc90ced9e22f5f142254f5768f58bcfd86a7)
(br 83
(k 8 14 0xcf254918cf9fa5e30cbb4ab9c28e4e3061e2acc10f53fb0dee15358dcf3f1ea9a96af749d17171424d5ea8e92f88a1e2231b43d9e4fc3d4fe1bd472714288836cbd3f4d5eaf724e21ec70f8bacc1cd35678a29cd3573851c5e4e4442a69fc8ce7a29242d65e1553f99e04a2888ccdea5ad440da8f918f597a3ac17b8a0bb51d222a0a624c70260c5e1e33c93c8c928de4fe6b17091a773fa2a6ae790af450a760bd97bdc3057b0f8e93b4d42464e87a942f64e3d5ee2f61f310fe1fd862f4c3399473f0931ce5e254a1a09272b98649d0f8eb062ee5)
(k 8 14 0x1ca5e94a870a53f9cac308f07aa3c7f91a0dca0a5304e28f5e875cbd0f22a529d71f11538917489d68f4aaac45e1e22e88a948ba84fe22f1127abd17a4d62e10b174d6236d47871244bd25e8b8eb112f897a2e3d511619fc49a3a8ba228f4aacc284528a5438fe1fe4295182529463dd271bd42bd5db9c8b90f5e9210a18bbac1394593b1775a555609539cfc12a739fc3c2850f1b59b3c495ce28d251ea3d54327156f78b8918930c3429fe2e45e3e0fe719da948ba8c5192542a76245eaab22e19c879d843c8c21f3d529829fc5ce2a17287a9ca39516711ee1c47ba4c87a1ce6a521e7baac9395649c9d9573f8b92173a8d7a24448a944454a39535508852957a4ec529ab172f4e50a130cd6da710c14291a1dd224ed112a2bd38851cecbd44c9566bf)))
(br 123
(br 139
(k 7 11 0x48d425a97e1c43d61e9559cac11f135096a2544aa95862857e14a61d6c47a55661236b56c99927adc444793f1353a2c2558610a9156c529c44e61e9559bac21c7f508c121c27e8572bad1e294eb0a53facc61afc5e885599822149143842acdd68f388c10b547922304ff631663d5821c438c754a870fe39522c3538870871de5ec31114794a4452f6313588bad2a1bc9f2622448ea154a4452e60a3e26ab)
(br 115
(k 6 8 0x45a8424516c317a5293ebf0c7888a528493a56822f448c344aa2ac74c89129491a2ac761aec117135e830eb72f15f1b66a97c6e1aa7)
(k 8 13 0x26444d7a142bd458bb2f53253a7c142995d9664b45087b60af54f2f09791e8799838983335e8c112238a94958f84ac346089553af496b961e25a9509d50b943d982bd89aac638a727dca4bc2849560c7e1ac314e638e5156bd31d1e2f43d5d63d56a2857a634f8a113eab26aa723e23e9548ad49a8a16382acfec1245cac38ac8c52a461cb2363822e5ea548d4e07b5e951504a572c8c2f4e587a363964675a7d7e14ea518eeb17a21c47a65cb23236919d69f5d8728a52ba9597a2c2948d25436922931ea0c341728619aa1e5e2353ea759896abb0f51445ccc29d33248c335048ace670d16648c3f91e2ce5f3343899a3c9f8990f48c1febf331064acbdd6e5558529247f3ac30acc255662454b0d0eb5087b53966c71514a54a4bd4e2532f599292442aea221652a55fb958711)))
(k 8 13 0x13ed78dc8c93861a840da6128d4248a9e36e727e284c193c5c157176783d916bf2ec2f59ea319e45a9c45ace4e18e142bf72c7c5d92f59c9c4a95159c5dd61233ad1663afc73a8ca2aba31d869f2cc868e79a93163a9e371113f49d4e146bd7388ba8c45d463951775aac22ee551af59e11230d2e75c5ce722e9f0a128dcacf63c4c598bd0c2c703db3d4e14e615987555b962213e8698ebb1315388da9d4229ca360af5ce27227ce7aea44bd0bb48b1c245672f12a5e8ce1769f19ec72cc5d8509135d3daf67f417685a83aa8d8249460a55672b0adcfd66eb08f156c6968a09d5ca2632d3952229a7560aae2f0f))))))
(br 147
(br 63
(br 97
(k 8 12 0x45473c3486a5c8a92d3de1a80a5439d1e123888fb73c5d2a4542a2958abdc8fbfc2fc9a26ef74ac45ca3948fa22ff045d2e221ee76f71160f691445ee78b9e1aa50c17da1a24e0221a83127014591118245e0288bdc88982e74a9154348abec88c058ead21a256027d824a21692a58bbec24d5a45c8ba47494354b015f84ac050d1d64992b151e647517ad90da590145dd72d1e6978a52551656cf62949575c45ee14a4948ba531d42d2475cb49594375c45feb31fe5d91512b177d886bdc31e2a18e5b8bbee7645d31404ff0bb7f982809e30d96886bfc598f69dbde22a7)
(br 93
(k 8 13 0xa714a2cd035382642565aa763c1c1bd0f53c0cf72f05292b1d4bd075385398f0114e262a7598991113c89596a9d8f073dc8c2d5662f4e516ab3839151114aacc1b46988a2aa163bcc4488b17a895285e90aa5182a3598bd17aa30997297a21ae540a843dacd1e04d43895354c74922321222509eb0d10d0c71d50a22e51231be5e12d2318e3abd1122250d97925434f7035387b23f210f629ca131c345aa46319e6b314e928f348e82e54bbfc255e6142bd878a1142c716a91a55f6484bd7f8a32944856a95284f58683d8fb44a8c44a8486a9606e7)
(br 89
(k 8 14 0x41d9e48450623251494d52183ad5e63fc3191d49c5cf39591714eff17e4b65e7f941799bc3ce4a5a8a0a5ef53c5018ba4c8b92545e5e41e3a3fc52c0682cf9d96c31c2396a86d6e2e40443bdcff9190125e6ac543fca31751a15a79a0c45e68b10e20f3b23a7ba4e5e22a83a1e461473b12f9da1c479357ba4c3d51e19c7ba3cb6638b8630c69dc5c2829dc962f21277010870c14798e931d7f890a02ff31de6fb0f74985fa0e879d8a789318e1ef518f033ec0fb47cad2657c971eafb31bde2e3ec7d94137cec88a1e25cfb47a0e637fbac889fe29e49501afc45e6101267117bcbc222f7998f73d54e5ac8c24a85a4837c35ea4852981a22ffad85a911474b224b1d42bfc50622f39590317e37ccc819ff252066ba0e7fad40d301839fea79d8c741c9dcbca493531e2a2860f2310a509eaff13b83bcdf67b)
(br 83
(k 7 10 0xbd0869cb077f87a97b1751cec45d4631bec5f8a1444f5918a13d5f617e7dc5c0aa7a9a62e86c8d0e3d43d55a6088ed2d7a4b0bd479233ee86637fa2c41d7a7aa223d5037d91143498af4c7918889ea48d170d14228582e5129adc0dfe0ad91c347aa223fcc6e513f83af45a9112a89bc455b0320688b1e767b)
(br 81
(k 7 9 0x4345c9831725645a2ef30b58687b16a8b81b9c81a1a4ecfb101959354589d22cc17da4e2e26a8bbec3ed130313f9dc35cebf0bf1ce5fceceb8b839d0280c5c8693b3ae2ec14a90d21abf4590745c3acf388a0f4f23a4ae1e83ce44ac8b4ee3a73c357acf)
(k 8 13 0x21a9322c86871808958f6f343d0d2aa22d1752c0542bd0bd45dea45e021393da552eb912f39d018b87b22e934aab43ad264350145880a4c7da028b08bbae068387b45c498f72380a7572206931ce86a2c8b9e6738e73da5d6a20283b3c83941889f6f31f6e70b583a0239df63cce74b9ec2851191911284f58b87a943152463dc45e62def511778c345462afb73a2d5ac718e48d163ad7a48d1772831c5c80b3c7da1a31b9c729ee1cf157da1a11b15356032310d40c2dc5e761eee723e5639d171ee80c8ccf202c145915305f69317a72901869ed424949dc5ce722297a2e435cf032063c5038b91d7db9440d324bd1d8b87bc450d404f6bd528609ee305f7170a549c0c1cefb3db1c509264051143449c0e5e1aaf5202a112f9aa4e2e45d031070d73a2d5abf))))))
(br 70
(br 89
(k 8 15 0xfb1f6871f68f222958918d915149369231d7d92f3fe064f14a4983ee0e29bfc5f9fe434383ca551eeb04a889499e4de678b516a954783dcbcff25e7fc0c8893d78a621ca93a59177dc3c878e23ba444be468b9feb55396c78841e5a7aa06889ec83a228f3c96a21c7d9dd421ec46e2246e2ef52362226f9d86967c1c3dc0c9188f8bbed4ec725e25311639010df171172d6021be22f36b93f45c80a061edee919177dcbd4e21caac5c81a03295f8a1574bf0963da9dfe0578bc8c91bfd9e8b08f43c7d8a79d8fba791b5a9be2e22a968fb8bb1cd77987aa3c870fb4ed2153ad5fe25a5b17a7a9ec80c6c8b67a8c87a22405074458622c4051116d871b91896a22f70938dc044463621e6324dd6f58b88b07522e899687588badfe2d4494b547a1f4b20288c6c4067e7fa2de697)
(br 83
(k 8 13 0x16d21222972763c437a8e2eb520e1468718c4d57e938d851c5df61feb53dc0c8d9f625cf63fc9da6624c4565e774882da4622f761b945a826b174492f43e466796c674991148c8793b8196c9799e16b1b43e46673d91733c45d9f4f1feb551af43d93b1ed1b7a85ec8c4ecb6252bd3db3c16e761a4a18db0e0e08949c6c979ee06225230d211f1550b0df6c70bf0e25f454a54985abdcbf3ecf631c89a363391144cf6bd91891cd4c70b5818b57acfc36a2a529267dcbc1752240cf5368819b4c749881c846d05d7ab1cc6bf8b8a34045917b1d14b110ba5aa47217f891bfd9e8b)
(k 8 15 0x22c45ae440542bd12645845ccf7a9f68b1113ed039287dc862a9d5c88b20e975ab1c05b4bc1d8e52b0c31c81bad064951519f3f1013fd0390d55160f73edca7b20663a4c1cb1d247217f8c13ae063ae2224673becf78a81b62e90d548bc56028b5091122a88bdcfb11749c0d4abf07da3c67a25024591733c73a252a23c8bb3c41d4241d2a41c1863a8ba4b0167d3d7a31d170739ea5ea766f102938bbec182938b8c173c0c5e99e1164fdf66f8bc047d99e1162945f7da4c8d8331165ea4df66f8b83d91538bedcf4f20663a257e39c47c5d6aa3)))
(br 49
(br 83
(k 8 14 0x1f71d11d8da0e9f91e3dd035fcec8791621e7b2ec8b8688f07b5dc3d6654c8da1f4128647a0e0da8f8dc745f89d19cbb879ed7a2370105696b014365a41d0f5ea227b63c8c2ee0e122e57b85fbec83cec83cb42bf0711bafa76f7869073ed8ea18e8c77688f2fe22c30c75f93f0b64b8b53d58e8f18e5a8f718f018e9aa6f8d84311e8796c7aa923d67e2ce1e6710fa0c0c47b1df631c819eb3f0f53aa3c1a4b22826ad5e6a4746963afd171710f7a8c780a0e16c7aa5c83b1cf64049121a970891e456a5e02c78d90d10d2f4c78dc0516cf107504d50c38697a56ccf41dcb4b2d89704386bd51121b3b10f338b7033d9f64349095b72888d6d3b86896a0d0f819ec2670d4852a12b1d5e911485cb075d8f52b71140c47af450d7a2f6222f61b4b10d494a5888bf8196516ff)
(br 89
(k 8 12 0x6797ea12543c8ff92a02488d5294552447da2e61a15427701bc42bedfeeb1febb4a8244857fbac4750a5e8debb5287d99c7db1c5f9feeb50a1c15b33bacc7878f73ed7e4ad1b67a4c3fd1146c8890ac3758fb2d5ee276fb10a6096b4910a5f0756096a1f66922e7dc750b01568214b57fbac1ed6a1eb177dbdd2a8f0abaedfe11f1b21e7fbae2e3acf33fc3ae2e224bb7fc742ede614326d25112edfed53783ddd68dc5c2160287bccff5a92b14288c6c8385f9362210b492872d09b117fbad8697)
(br 93
(k 8 12 0x418ee9d21a4360613f8da0d163ba848690640479ae440dce834e839e366f22d42c70475d6e57f90373855d1260bfc40d0dabb9d161823dbfce7508ff52afc48d8e378f38fa1e1bd1f1e63b52b0f738e52e41ee9a918fb7598283a55fe0eb819ca675f879c7c22d2aff2fd4a8720e8797e11f86bdd07618f716a254f550c35ce20f3f1cb1f1424ac3de61575f9aa5a9423b4299da9d2d52b211122d52a14ac350c34889214453a50b95fe97)
(br 97
(k 7 9 0x21a970eb22f1580a2c3fce74790d18e1e2e786a247ba02435fe954bad447d0714b86bfd2a4451b11172bac8ea1a88a028b478435114bb957ea510e12aeb47875a0d01202bf1fee745880a2c798eb2160e23a6d215f680a3d8ead)
(k 8 12 0x86a028b50822d4b018eaf44593ab91d6ad11610a4ea2c459da4ea557256a5c478fb222f34051612e931e64059e8b0cf3ad26455253ec8ba470145a757239c39d12930f646dce8f2468b880c6de622d1b2e48f73a5d6a25a5051d39e3639d3a444e73d52d223013da3c809f63ec8ec04f58b850c04f505fa7c45e61ea3c61a5f1e622a8f7ac4dce8b56b1c4b881bfdd619c67a474122e889a51d4589d25c4b9ec8e861888fb3de2a223232061b5ea7dc5c4e8c2ff5c87b51445d218ea148ec548b92191b56028b508eb09d3052703246738e73db1c456027d8f52031d202d58b87b10b1d3d480b55fe3fd032068373a2d5a40c970f75e9ca81a2e5b23afb206eb1ca5e9ed4abf)))))
(br 56
(br 89
(br 127
(k 7 12 0x1490f6c15045192e3c916224c3608eb17afba888125451a96831716a5285ac3e5a2f51792c045e501968a5050baca33790a8733e9215d4a94b015ec744b88b1535eaec57d473b37c34539224287b3dca30f252bac3794ebb43853a44878de950429bcc375a951e1bcc34588712a6f1d52f11)
(k 8 14 0x24c87a0e87101968a52032d20e80d250e4bd7a40461c1e771d053aecc74a9164891b1eeeb2ec8b10f5da9c6394e5fced0e43c86c0437a1e5fc0cf74986f20e8f1eebf61c445f88b4788f1154b54e950bd4797f350a79683aa5622c73d8f718e61c04fb4983dccd1b1074054ebb22c8abed0f2318e438a524cbe25c3c94a9312e52a1d7e1870d3dc31c859589330e369dc0421896618eb49bed1e12f0d24b0316a8d8b528e770113b5185b28d4e4ed8efb37c5c2848b96af78a82f8ded7142c727e9712d5a92d63a3e0223c7dc560e31c6384ab1e9e6f1174894a3dd0728a92c052a8f8892518efb0b50de5aa5e5abb87bcc5291d4ac7b878a0c45e60679da36a78386731ca0a3aa322e02cf))
(br 83
(k 8 14 0xc320e9f9473b21ebb0f625d8621e775d84fe367da8c2d92ec38ba5437812a4397aed0e26a6d4993b16a2550f5dcbc86bfcf7031fe0a09b6367dc5c7d8b70349829622f73fcfb6190325cf60873ba072f23a88b0c81bfd76e511b11787bec8196d2627616e5f033d82558317182ff236cf1ed4610643c87c0cf72f48c1b51e4191181bfd76bd083678e51e5134eca0841931454b6919b65f1b499012224466b073ed8617a67c050743d15080ad480a565a4357b2313b8192f46c67c345da37234ac44f6c71136394d1d4b5222c71f65f85b2fcfb9a98ebd3d90e222c726a63af4227355e98e9321e4622663a4e2e52c7521c88a0616b5f869edfe4344957b012225ebfd9e8b)
(br 81
(k 8 13 0x17abf21a5ec746b8ed638bd40d7f3b27e5e9ae46c8b0a5a0a3afb1823051e2f54a935fc5c11f176b846cdf131eb3f226479019faf43d511254892f91e4c53f454debb63bcc4b89586a0621a8eb04875e87ab04a540c52af57eff05088b7ac5c8ba3b0d6083d683110a580c744960288852c063b4f0ff929078ece4a98f14063b0d5eb3c879fe11b2ee22f31418791b22e22f517efb63845a36f50771826f24d7efb8b846d4b1116a5e91b528bf608bf44c960633cbb2d61ae7)
(k 8 11 0x739ec799ce8b10d7391ec3083638a8af51ebb21a3fc4ac5c47dfe8b8f173c358648d1703dc065a7abcc1ee1e116f186b9d8e9708b5e88a9ea932228b10d40516bd63986097729ec30d179f8a4c55ce23aff28b0167a2c638c7478c773a4d7e21a7731c8aa1a454de638e71ed7e8b0bd7f8809b5e6202c76188b116993ccbd3da3c434e57f8c7435ce31d0d618e54c915395e6975da84202eb5e8e724c81a2e10f494ec937db94475263daf57e2fc445ca8f10121a754a826c45ca9761886a06772fc39c6d8187dafdca5e88ad4480bed2a871ca1fec34aa5d76a5))))
(br 83
(br 61
(k 7 14 0x4448b21e0f73797e2d4c17fcecee1ea57e22ff33d170d0ce43d2e2ecee222ff33d16e513b5289d9eaff33d1220278cb47fceca6a6af54aacc9d90f101446d25abdc5fa2c88a0e87aee5e28c8b678f743cbb22e46bd27617c4e9bd0f9790d445217fc0c222956193b40c98c6c434b51e480c6d2a4e90d4c9bcbf43e5e46c8897cbf0bdba90196c3e462225ec6c9aa762557a88c1d9ec7)
(k 8 13 0x1de1a7297aff083a0d8e59b3c5998ec31661e51363a4c41d8e41c44bfd4631c52966839bc40d1252afc51966ff1661070763b3cb73b19e2cc9d99ea3438e52cebd10d9a8a312ab537c5c3c61a4be02b322e5fa5f030792265e2632f818cf2ab2f80b1d260f140692aba226d0a137b1d871b146254833788e90197acc2f5fea34386d19cc76183c96c81a2e8799c8e84a91260d562ea349bec25c831ca20d7a599bdfe0de771fee531d86182771073bb946092f3baf45292a60946b31fe29488a64c197c0d0ebb17e9185b2fcfb48e5e45c8bafc5e8889e30d40d133ee6a0fc7563cbd261d45195c5292d3d646877f834bd445d0d2f6370128651bfd9e8b))
(br 81
(k 8 13 0x31cbf40cfb0871bd8e3048ed54a55fcec1665697c3ed723ec8b5693b3ed666f63875c3dae101a09d4529a4278be6d0fb9a9dc86a0221450602818d91623a854ec458ee937d9bd7f1705dc3d664544483d97c88a02a09be9e9529e505011263dd3d7244bb58e4b4f54ec4ac7ca09aa3d97daef30f637a1a03ad25d66f59903242475259c8fb4486f86acd0e1126708b92a5a2f49dc5e72869bc869ed7eff117448832047b1427a9bd2a0df17086cecde3db1d5a45c80a1a8b5f84294b011169a8837aa84264ed4191b3ac88a1a4754180a2cde3da557a24a8110a6f1419da368711d8091d435fe8b17a2026f4a9ed66cf24a29e958884ac44bd23633d17172230d7a89fc35fe0a6a6aad1123dafd8f15047378409bc929dd7f177d85dc3cff12a569bc1dd4a495822047dc850d44afe06e7)
(br 89
(k 8 12 0x24a809dc789492f60267a2c40de2215032f6028718630d0a186bf1018b9fe799bc80b3d1626a30e5241cfb1f7018ea1440cff9b88ed552980a2d0ea10f331cde1bd9e17c799bc4b64617c6f9491543d0179b1c1bd3b3d58e2f4f545b3cf62067a9b44749a45cc394a14bb1fe4059e8b43a54758eb20279a06759bc10aeb8bc3dae202509bc958f70f638852027d8f73ed018e88b31e2f551e44050aa55f925434338956392924b41475170167a4c5a880a1cb59188791b5fa4c759be2e0a68720e6f7f8a110f929a47f8bb87d047f8bb87b55e61293ae0e6f2fc959174a47575bfd8697)
(br 93
(k 7 11 0x10313a509dc1cf034eafc39d3a25e6f50b1c4354a4e92a1bd421cea15f84051512b1179a747398679a858e8b03bc761a4050d6383b8eb40c95111830d1ce97b1d7e50431e5e879ff01117113052a1ca354e724a86cbe06bf0b4aa3114c8e745a554a870889edfe30450a645a8e705337b0d4329868951e6a1728c339c4067e254a187bcd8e97)
(k 8 13 0x22c8099d42bd0eb4a97a40516b91d6ad03da54889da9aa2d7256a5c33d161e67b0f6444454dea17999e8b1163b55549479c553a935c90d10644a4c4988b7390d25a73c3cf6975a8cf1e6444f5678f1739ec1f8871ce7b2f87acbc455ae97bcc4aa5ee737a2d5ac712e5286397a40cc773a745e8ff24ae781a950645ccf12f3790e444f645488a1a4462a9973ab44745ca032fa992f20269918cf9f888a2b3773a851617a90d54e726a7d880a2d1d20680c5eaa036c54a68b73a8448d171128a90d36b9d16ad0fb7297a81a9526bf10d4b8ff405161217f87b4aa5d6a1e67f8de8b08372afc3acee508c11ed2a9752845dee871ce242ff435015fa2c7da022026f45b1d5ac3)))))))))
(br 70
(br 154
(br 129
(k 8 14 0xfb1f67f1f63fc5c17d822771113b22c51bacff1759b5c11137cec76cbc5092612da79bd471759b1c29f119d9212648718e21def11978498df1b0939ba2ca8a7efb8ba9c444ed9b9ee1425394b37438a129ca50e63f98e93978368f7599821b4c78da843fa94454319b516a727e39a9e296763048b112e549a8e2ebf16626f215f8eb0eb1fc8b6b98eb91ae7bacc5198e75afe2231c36a2a90afdda4dcbf17e6b06bb982fb1ebe24c73484b528c358f2c79b8f5484c728d7f1b06d5c9375388a9b57e8b172112bd2ccde254b32e6beeb8ba7c16b1b22d3e1729f28d8e2228ab1d21121609371c62aa10fea511b3ece60e31708b60c95ae445214969e1831513741c8460c9676a35f87f16a3f96c1e6622d4e28b11b4fcda2fd12a3078ad5ee28e7e4bd3f3f9ed4ee7)
(br 131
(k 8 12 0x1ec969e63da5d6ac70892552e52b0c2f4b51ad8e0d6b530dee30c309e2b58d84ca2eb91e2b530dd69f1e24f87292b1760889bcd1727690a961ee6645e36cf5ea8c4f8fe19f3b6388d9117baf49688dc8d7a88a76c73d878b9c1ed3b969ca9fa36bd5189713b444f63dd3f7d84ee5b4f4bcb628636c761a9c638a88a196c8dee27c8a9154469ef30a36b8e6cfa586f21c7b33c16e2a4b69633e669fa8c8a951186f1969cac79d93b27ea30f212150c5e7e72b1c8ea22f77d891a2e9f33c3992e51a1c45d3e28d9ed725a27d42c319e4f89f0ed27b3d461bc8f33d8f3b8d897bec96a6e5c88f11e692f52b1712e4452ac322e8897a5ca7dd6b3)
(br 125
(k 8 12 0x28ceb2a2f711da083b54e79988c72d4a33ac7598431d4e51942f5a8c6c67a7e29ea2f10bf33cc7508c75988b1639db1d4e073b1ce55fa24abacceb1e6255cf3f51c8473859c6ceb5f8b33ad8e18ea71863ae5e5462eb37bc447b99e1514cd21458b93fa844fe2e73a8d7e39c1cf3f4593f51c5c6191672bdd4e4fc51afc458fecf07f4994245e22f759888acc4fe765f9cea30779d8f730e22a713f5c8abd44f74fe7627ea761a858f15)
(k 8 13 0x2662ce3622ee5236b351afc1aebf5193745c4b62f4f59b1c2cce5999d64c44fbac8bace361d6cf19e8da9c4f94627d7246d4ec789bd42a29f2d58e27cb56185ed05312a2f55384f54e2d445d8ea712d8bacce3511ce08f1c56a5f91b4ed4ee78bcc448e2e0fe63d3c18e7139c5d7e13e6d31d86a10c359b062a27c952f452afc25e3fb949f6197a0bf4b45497a767b63a9c186bf57e3613ebd0bd3cd7e5e56c7aa631b2beeb8b846e5ea70da638fec39bace22f7))))
(br 175
(br 99
(br 136
(k 7 13 0x3ac45dca8d88ac6de6277157da06a307120dd64c496c1d4646d2341c4192aeb4faf424dd61f679a2e2a495154e8994fae41178ac6dea11745c547b7b87b839f6a707922c3190ef79e88b3eca7b288b0a8c6e9e75c5c51bec35dee7da9e2a15146e2eb92368ba9dea3ccfb0fb3cc3d03928a6a92a8c5441e5a8da3c24ca4798f612d26794a8879e6839bc4dde68b4949da9dcab3)
(k 8 13 0xe351186a71e22a331146891eab38dc94a4a8298c748b896bc4eb46e521873f29294c6c8dd842e491429cb318ec1c5a966538f311317166ed96872bc6521f6b916653b94509e2958e85986b44c5c59bb428c30ace822ce62f30b3a0a62fb03dcfd6a3d49359bc64b0f059bae2e22eb376859bb43ae2ef594851a248bace4b03024e367b92566204e50f31ec34c6dee246a728df62371781d245f87159893236f553dc52213f7dc8c539721ad2b171078ea467988b46e2e29f1748c9fcedf661d24819ee45cc383ca54208f8bad4b320e7da2ea71662cd4681146538a329c73ad49271083ced2f3ccee3dd2673a46622cc34a9cb90bf519944ee060868f5a93b5994e6108bc1cfb40d661271748d4e1eb1739cf35a9c4a794e29f1b29e6b172eb8b89bc5c47c8df622ea761a86a315))
(br 89
(br 135
(k 7 12 0x43bdc5ab5c508e52d946a712e6b84999ed72dd2c27e2e28c4f946613b50e1dc3d9fc3da8dae3fd172d460bb52f2b037c5d4e18c934b8f71eaa70693d62e4b49f919317982064b2949a5cbe14942a5c7b43c6c4988bbfd1e0f2776785ecc56307b28e4aff5384310a7f28d0efb1ae21df65a92b0e25ccc44452dad897388795ccf62eeb)
(k 8 15 0x7f25d3f04dca73fccdff11223070fb8b845d472d83bc427e8b8089fb5de627ecf147177d84fe76a383c5425e0210f01678932fca3042d5cb580a5e2e1db3b10e4b5869783c6c889ae4460e3945b5ca4acb49b92a12a8725e669fc75fe22a888712e4544de9596c1c5ea5a88bfc5c92af58bbac1fe5e838519253c917116b92912b2d25230c95fe27c5193f6b97e4f92c26eeb6ba4e2f03296968619cb298d842a2cfb3d4215eb2d8b8a4d64619f6f51499484bad4349fc5b3acb31714f96a62f38a87f08730d422557a4303d9fd7a5912622b4961d2c18329998c383a2e3ed174ce02858e88701faba528a52548642a1e5e1cb337f91b79a2c3da96123498da9c918f597bec9e96353c98bae2a1642c9494f71a537a8f542c5e22f7))
(br 94
(k 7 9 0x43c3f9d61ca8b1ee819fc45bad42bf1ee2066b3f9033dd161eb294444ac7441a15d69f14b0fe7b87891a3a396228d9edee22ef10cf80c6c3dbdd16a71fe83875c44ff40d7e45c989e30f22efb3fc72a364fd1796c1d4ea3)
(k 8 13 0x10f25cb930c1feb56ba8c1d6bf808739da6b28e1e9f09512a45ad54612b1b1aa1b62a39d6a4448aa62809e2b52ca2d4e0739433f7da2c51849c550145c6c27cd6203551fed50931b47f2fc5516f75f88aa5a809171b08aa554a5a880a54fb53bdc509154abad87171d64586b2528b5a92525ab551875a7c528a124aa54991b1cf3b3ad3e4f1154954a7f1d61171fe9240917369d6a18aa2c445ae445fe2771511640c95ce0bf2918244cb48d8c145903258ba8d7f03092bfd07518ff0a0a563a8abdc7f87aa5b1747448c55eea7618c312645c5c27ea392891bdc498fe4589351c5e2afb051cccf78ebfc8d88ba8de625dfe3fdd612c8b14e7b3adef112225283889fc952d4a4bf1751c0d7ee5))))
(br 161
(br 89
(k 8 14 0x46c8dc5c53d8ef3051c6d3e27f1b13f8dc5dae28c9192122f573994745c8bced471b67c042d62e2d47ab0c918c32d65ef31427a93f12650afe93178a933237172468ba7c8b8f5a48c399afc639514cd2d1cb5d459495769630dd72f88bdc06f88b5c3b66ebf9d8459d687116f710e277113db1e5e12637a2c49c6c31cde4f9155fcee2f032522a3258189287729dcb033dc40c3b94ee599cb6224fc7289796a7eeb8ebfc444f740cfe638cfa591512f33e2ac70fe1fcc73793f039d93b27f1728e9d8a325d378b8309ce469f2469d90a47437c5d295198ecf8d8ff2d44f92ec375c1c7b8ed438ed1bdae639113dd033fd4e13f2333ca7bce9625c9799e7fb5c6125e7fad43fcc6ed14a1114c67a853cc5e56474ed1da9297a6790f231019ea3a929254c5eb178d88ed4d2f0bd92bfdd70f)
(br 83
(k 8 12 0xcf1b24a8a88abdd86950f7a48f7888f722b112ca2c23645c5d0f808b522e67a2df683c8446c8b9f683c86aa43cff147070ff4590733d3f51c752a13f8bc052d21e83c856a146fb0cf80c6c4fe027dc3e4abd29e4749d97a61c5df60932862f1525e9d87b16d87117b91d4460e47499a1e22e97117fb941b4d74ecb64ec4993f37c5cff0de448dae751888a2a4991543cbc2fcc627c5f98cb3173fd1621e445f62d6772f0b590a22262bd92b9cff3dc0c9d99e27ccf458888d78abdd03498499235ec3c9d890c8d7b0740c22a4a97cd791a5e4bcbf9dc44f63944bcb6444f7153ec444f61bd2f2dc1d86c7)
(br 95
(k 8 12 0xf53fc908893ae4b031ea495d7111aa728f78a881ca41b6a3157a872c74395d7110e645ccf9fc54e2a107b9f715445ca1337ba2ee51f61fc738bc544fc9606a50cf8791b8b88da7e46d0f49c5c90b9df6444639af291119bcec3892111b4fc944f86d49c548dca4bf170e22264ae78185ec3ce52523048992c0dfea30936397a22b173dd033fd160eb7f8eb81a2c1ee8b8ba0624c7da2e6363c55420d70f0f5888538abdcff0da495d64bd3b0db178ac0d3eb9)
(k 8 12 0x8792e95394409ca22ce5509171178094273b3d2aa30974a91b12af74f84452af772b0c44467a4d8e0738da1e22dd7011ee1aceb81a0ec722222e0631e3622dd6d74f9071ea80b3c8388bc04ff41d9e9551af44a838a5c956389f0e745d2aa36bad44987ba068a94d1619d0143c971d60db1b43ceb808e783a7d9e17ccf1173cccf50c543cc638a8f34ec4487a0e9712e67a4c8aa1e4444cc55ee0d7153ae0683a7d8eb9))))
(br 89
(br 131
(k 7 10 0x12345c277178dcf48bcb42ab1b7689596ca40d2d555e7a29cfb728919e74b24658e2f1b09561a2eeb96c844dd3f6199e7984bcb537206fb26eeb8b94b3ae5e40c47bac6791ea3206759fc48863394e21bcf3252cf30d42c79dc5445ca53567a4dd2f8a8c3454d50d245cf2959684bd2d9da9dcb11)
(br 139
(k 8 15 0x55ceb31df71b25298bdc4fe4a9887f9bc0c3fdd614efb3d636445ee495314de062b1fe27ea30c6c77d93f07123ca37db1e2a3d48ac04398bf5194f22a6963bee365ac498de6b97e4f89363c6d3b18efb819154b431e2afb7bd2427b013d636262f57b8f51ea9bca511818ed16b3d90898a5ef740c81cec7bc8c31e073719e28d4e7b92b4dc28cab3b4c58efb8a9b4445217f8bf4de0616a25e362d4857bcf6025544acb531445eb3325298829946f5968fb0fe4fc0e4af1)
(k 7 10 0x185aa1ed8f2f24a4a66eff13b7992d9793f6b8f37b85b27a6d1daa36792f4ee071b18e81a5218f033de5e0a163bec4ad3dacbde4613b1fd42c735c9796a61bdde7152368183995dd63f8f340e6e2fc496072f638f31ea79c6c4de77036b9231873329f371f6948f55ecbdee24a6a83fa9d3772ccc95a7621c9799bac5fa6e0f73792c0c9bbddff11)))
(br 99
(k 8 13 0x23661a9ca314e4c48933e36758a778c9453946244a14cc841d7174bc67cb427eb63c52e27ca17599f297ac4c8b9da0a798c5dea25ee7146448b975c5e4b030b59488b9e6b590c1c4edce276e72369dc5e061b4715c8711ce4f9856a2072f0c38da764ee0e8183fb0df7170b61c5267dc8d4e1f72306b36a0e4c8e31725ef322e45e062571748c39cf3358a32acedf6bf22ec350c54918f527dd63ac75a8440e2aa35f8454543d49375836d3c4ee9e638aa8437916455329f5c89724b2312f4dc218f73b7ba064edf71522a72c1d4f11)
(br 94
(k 7 9 0x40488bdc36c0ceb2028d8495178dc053ecf1011fe81c8488bad3e40488b943ae22f550afc7f9ce4049f97e2e24a8bc04898738bbfd9ea311727f134586793f7fc4c9d93f7dc5d461163d88b1ee5b13445ee22428c8b29e5b8bcc425f25739ee0628c45e02b520281c9488bd636a7)
(br 114
(k 6 9 0x2862e83a8c445ee22a1ee22f753b0c99925485f613f51c5c918509b62e79bde2a09dc55293689dc552949547178193311751bcc5192eff14b030f3488fef711f495fe7bbae22bf)
(br 129
(k 7 11 0xeb8fc5cff22a265d6b911636a0e3d9ea4bc459f7178aa9c3f86b4f9153051651851c5c51b04a522e3f91751c54495feeb228a73ac4462ea32c85094f2f0a731bfc7d9153051651c5c29ca38a9120caa360b9c4bd174ee2a75a7e42484ed252f52769792f4edce46ca3276f78bc54dabf)
(k 8 14 0x186a1142b911511b8a9b542404f529f1551afc495152d5010daf58d8899feb5071a48dab97b9110e78abdcb2a70b96788aa84a30a1978a32862f011553554251bfd7e45c739152d62e67bec45daa5abfd4f211720f173c5c7f88a9c4898bb05463fc8a9ef17202b56184bdf6f712f1b22a8092578ad411b839fe9761c854e950cf809117f8b57b8bf20e78cfc164e74593b618808538a9b57ef702854b3d8085fbdc17f3bbdc062a2fdea4545c97ef741d22519074056b1b0d72556a5cbae2e1d72314e76b3c9f94930d3b8dc5c4b94675bfc30e3675c1e429f)))))))))
(br 154
(br 63
(br 129
(br 115
(k 7 12 0x8a833a241f655b6c55422a28694d4abf10d45486bc5124548aa250d50aec16b159d8b93d841e5a9f9ac5c9ec298f68b6b8b190f3722a92cfc7897292ced769f2a245a7e4fce64387b1215aa668b6b87b22490d4486a4b3f0953d9132d9da8c25e9faec43a2ed645d3f318a122b5124a2b62b3126228d13219d889112552b41466e455214b5434cd3bb796397915252f19fdb4f6a7)
(k 8 13 0x76a2307222f709388857d4f6b9ef113d91535c53a2a94c1cf74f888c1c88a2a22aab5fbdc5f9262d5254fb5dab3b121559157b87da1c86a2aab5f850afc4c8bb4fb1c3da9dda1eca7aaca79d69f042a84ad5994a989d6bf0f67587b13eeb3c89927d76c707b53843a2c43bed6658c295668ad3c52cc556f788cbc759165c96a0ded5093459a4af8de49bac7dbdd661f64ddd63ed423ad26b3638fb538a18a7410a64c93b52b547dcbc7291649a8d7e4dc72aaa3c94a6b17253a2c5697212ab3378ad2cc78a22950fab9afbad3e454b3166528ad2652f8ad3c2969e264b5978d2a7142568715292f1a566f705c90e0e2b485598b975a7d5717))
(br 131
(br 117
(k 6 8 0x12f0fb59aac254b988890c744eea2a5c45329f1460c7334ed6617237ced3e1663bb542049a3894f4e6928f04d5687d5ca7d5717)
(br 123
(k 6 8 0xbd2d43d87b2d53ec70f62229f9d8c727e46a71e60b529e5b233d9237dacc4f90e23a88b9447af43ee3a4ce22b3a78af9dc1dd3f50b948eaf42227d2b54e5aa7e76ab)
(k 8 14 0xfb52c3ed4229ca127e76c70a1a7aec999115d9e431d5a4cd1753d2b2d0f31571739c3ed179cceca78e79ddc54239e633f097d2d3b598bb1773b29e9dd2d3e33c4c942f313f3b63d44868ad137156a72aa856629c73c5d2ac123e27c8b8fb2acaaa126ea5c451fa7844a2f1d19e358f62cc9f5584f9845593f2f5dd3e5a14f55c5cf314e5ad76e79f8bb0faab29d83211179d9f648d2114f53cb5762775107b53cb58e1ce4f89f63c8c27e9f11a584ed2b11146538a72cd2b2d14e29cab86853aae2e45d66c199852aecab1f6b345c2d53b5db9e7ef122e7d8f348c91a7c79a476f5d8398bba7a76a129c5ee7629d769f638a7bcc10a5e9434f55c5c5094e4fcee7e1e6919111672355d3c88cee66e5)))
(br 134
(k 7 11 0x39c63a2e73a848b9aec1296294a79f859b1c9fb5c4fd4ae77992d3047393e55cfe3e4cc9d98e0e7ada2e7e4b453bd53b99a262ef1020d3eb52b58e22f1530460906ad2957e0f72f0e745c5d4e44422e5ef325717598296668b0b67aa2273d6c8891197d2c8a8f1448f64454a295833b618a115a9710256861508e2b34545a6221d5e229c3c676619dcb338a94284aa1dd4a3eb0556f7)
(br 136
(k 7 11 0x3c46b98e4fa2eeb1ae7385094ae535ce78f839ccc56966c78bbcc788e71cebb8a8e7999177588ba9c67a2a75ab48aa858efb12a5088b9175eafc3892ac35284dd869f2621a43a9862a30c41a7dd6c75693318627cf72f2d67dc5c4f8a5618f73b538a525e9bb942155a9f0539c54a75af556187332b6559f62acfb349d71713745a9675843a8461a548b8ea288d275a95f6214388d2a555cbd66f7)
(k 8 12 0x1eb3f0f547e7ef118eeb23af70a7a851f4ecc339e7e29c992858e75c841554255c9fc5d7e24ca16784fd86770c356c7c22ee58ea858e14256a2ca8a429512a0aa874ed42c7738498c373ab45393e1353231c49acc9f568a518e59ad41edce24d669538d440ef4939e2e0ab29cee49c5ce77dcc41665fbccaba794e11639e76bf256b31492aaae2e2762cca743c8ca48ab6ac5c5f8bf63b9df6a109561895246ab8bb05ef15)))))
(br 49
(br 123
(br 79
(k 7 10 0x5ac5444d045a8a52d62f3106186a268a8c3184852490d20e89a2f1d22e61c54da2146b2268b1123e90abb63a8425444b9e1a29e0e29c958bbc423c831d6bf0daa74c863a14619ae899b54245cc30f236a9d4a5452947d15186491865d9b45da2e61bad2b11)
(k 8 12 0xa70c145d4e41d571d10755b541829553845c3542c31865a84bc5d6645d4e176a11074aaac88a2a8397612a791f50755a9cdf4f0a1639765988b558bb186ab2ccb54b855a771d48c86b9c26289255f625d562d5171753cfc50897295860d54392e95186a15d8bd2d48b2d6839869755c7c5a92339c4ed8317538f348c8d8b6255f625dd71759888a26970b3888c189a144b8fb45d0a491ae5053345e2610a3ec4517a796c8aa22182852562eeb22eb555a3c2148a9d69955839c5442c443690a2141ccc38a9b49b492221ce2a715087d987151870d23e25c38a3c8399c444ed033889da3eb7175285292f1127622a8973c0d2312e31d3250d313ed1245c5d4ebf))
(br 129
(k 8 11 0x6ba2e0fb2ae83179fa9c49b1c558c129445a241cdf655844d5d1741116d58bafc6388d917116b85d8e54c8ab53c4446cbb3698eed8381b5725aa2c22e426396a6f0eb2d5162e58f5f0d62ae9f9b516bf03ade2953c87d4587895aeb42aae2e9f17e11660afd4222c15a8b116c1abafc2d46d4483d982730dabb4a90d46c7b45cfd4e17a7315a8b0ad45a9c2164245486a2b3f36afc42878cfcf645ad49d8b53d9154c636c70b93e9421e2794a9074950a31c90a2a6d44aed3ee7)
(br 131
(k 8 12 0x2559e2551eb303ed4273cfc4484f55dcecf39a9c30cda908919cf570c3428c3509cf2139a7c29cc33d9150992558721558c32cc899114b69e8faae6629c27e26a7aae961aeb3142608b39eb0e3697123ab8a79084858697090a554ee79f8978f8444f29521412b112862a48de230e366d123a7853a848da5587214faec2229692d46d0a8f25d5a2cc8ba5c5ea3c8dab6c35088ec5c449321bc8f50b0c478bd44b3d4e0da991e4568bb36a24509ca7d15a5da153ec71760d54b87d92e9547c5d6604abec8347ab42951e4b888a5d2ab36184fd0a8f22e4852d1cb11a7a3e9755813b33aae5aa5c448e94b396229923a4b622c3079216be2e4954b84a9e496a7e8555c5d3eeb)
(k 8 12 0x39cb367c6c5f966972ec44d4219f1b56b1c67a2e47d17729177595f05cbaebe9f35d1f13ee78d91b030a7d9eeb14e508eb56b1e26f522e30c9fa9dce1165d88bb9cc363a846bb045a9766b89f91147ab4a16384bab4b367c6de618e6b8a713e9fad5cf2304aaec5aaae7f1f0b5458c314e8b9989fad58f1709f8b8a714eb5738b36b8a517aa709539acd9f1b78c344855722cb54787a9cc8b9f850c5d7e4fd1715a12a73598b322cbd53c6c56845c5d56eb678a70958aaec5d8cf16a90a54bd53c6dce39c39e2a8322e991218b867a1cc38d833d06479b49f97e558aa84224348a161a3c8b8ba9d8efb))))
(br 129
(k 8 13 0x888a56aafc6b8b347d8e14a59c457e93088942b36381b5763ece6a526e11677ab98e935f88714b2d9f64591b6384c97af731cf622c125ee5faed0f1153cbc53e2208b2628797c45ee25f151d69b9ef115faac4bdf614a6f282a36b8a316693638499162d5f72f5388b28c63a1c528da545415192d1e58e935f816cf216d1622a8b5aa9c294b651afd5717037a857635c6f518bb12a4957a7b22c24e367d88daf4f60f69522410cda875d8c118298af4b545cbc225465d906254f60be7b45cfd4e22a8da2444a8c24c878aa841b62a92a957ee7)
(br 123
(k 8 14 0xa7063917a8a9cab89bd4369d61415ea9cab898c317aa72ac61ace0f1d024dcec706e39c5ca55f8738a7a2de6a15d92f1171722ec75388b2e21d717a8a55563cc28646a7246fb29296c5d6631cb31ce951cf315ac543babe4cd1730ed23087995661cbc53b9c8da5e8bd7ee23cc599565392f5f6086196653a244c96a1dd4b5916b4905aaae3e2f455c7e3a73a2f697881dd2e1dd4ac30e74b84bbcd4210ee752aec9791b738499871b8ba9c45ebe45d2eb306b4a9162cca511ec12d8b323e975aaae830d07b25d7622e975f87722e24d7abf17ec3528bb17629586e525450a2c126a5978f6bd04ccbcf62649561b1d4e29445d1f11e544758fccd2e8a89723dd6950b675a2c23e0e528952fdd6bd55852c5c21442a1d421e52a2149321d4b2f14abf1175292f45c24ceb97a2efb4aa3d6711)
(br 131
(k 8 12 0x738b8e79fa9c30d1e67acc3d8525594ac6d861dc78a55563cc47a7eab1871b59a5c1dc43acc5598673cfd4e1873f1ce4395661c7d2e2d4a1394bd1ca5ecfc5a9dc11b7da550e79acd1ebb11d479560fb72c545a9da3dcb5e623c5588f8dc762e304f1296e51671b6790d1e23cc755d8a4c5447c6d82951e2bd73a8c598674fd5614ac312aab23a25622b3478c315644587174bbac8b99e4b45da85e68692325e61c5de20dea122a759ca9922a1ecc3a8a5622c7)
(k 8 12 0x8b9e272a8cbb0a5729ce6b8e567ccc6b97e22d9e33c4b916d759c6c35d324a896a556629f1550b1c31d9e18655a5e2e19ea1729d63ae3639c75b3c8b9ce6794e50b1e26f50e7519113054e18ea1304285762cdae2d4b30b33791ea1638c12cd9f1b7988b2ecb2a92296b31b4fc2ccab4589faac8fa7ef34b91747d46d714e9f92e1831f267175185194ebd14a4aace36cf09727ebb52822e36a71179fa36975a86b99f1b51b9c5396645d1f27ee75ab1de30d0a30a763bc67e156cf758ab9d693282bd14e51b9c2fd4675c744c54ef58d859afccf12ac712f4599e63bac14a75af57e1d639af48b678bf0e6cf598cf3ad8f1b8891b4fc22ca38bafc599d612655a5516cf1464ab9c47d114c88fd445dc452a45c9fbcccf50821d7ea173b1e2afb))))))
(br 63
(br 161
(br 129
(br 115
(k 7 10 0x242929ec1ed3ec714abf121494aa2265aa31217d8a517a890aa953da9c21e4a5054d909638892527e6314e509ee522a244c8676bb12d888a7868a714f07908539468917aa5929a42444ed7ef1928a58887b41e429d)
(br 127
(k 6 9 0x4951122292a8c5291612d56c44f6a715f08b3ae226fb5888cdc94a5a6f9d86bc94539ef0d0de4950a4b52534c44f6b325222eb307152a9e4a2cc94a9e1a29c3950d53a9422d4a429cab33ae22ab)
(k 8 15 0x1aa83ca483c44838bf41dda2cc2ce4a14e9f8ab1c4956652925349aa494a753cf625a1ecf3374fb5d0713e5397ef788cec2849d2946d2d68b5f8fb22d4e5d88b3ad660a52849d97a951a44c57a9d88a9c4e84aacc4a93aa788b1cf6059a2d0e9bafc3b566c749876c1cf73ac2b4b93db1c17a6f43c505259bcecf6a713b12e6e87aed3e1325ac1c2228a9c475ae6ce444999bafc514ea4862a22a9d728bd3950d52a9d572f053b953a28d124954a17f3b5981ca6f7da9c12d7e8b2cc8a94a639669397853c545988b53c94d208b438a1294c6bf06fb5a76b36a86b15a5c94e8b4f88a8d51a566470ae8bda8c954a3562a5d29e5a872a96822931534a9c728b92862a454a20ba3490c8559a7d5717)))
(br 139
(k 8 14 0x86bc4558ab4f9ab1520e7dc847d8fb7282f4a145c05071ce61bee421169f1f6c323a117014f9877b8ab1c2848eaf423aa1809eb1508ec357a7abc5162ab4941c8f943153949791f8e986f15588ab54e730df73f072d051d39c2fd66c395837c04ff0693d5ae3fd4e4b17e633cc6397ec3458429ea50842a84ee2225097b0141d4e4b0f5599025ea1a8714ec326e4454eff55ccc39e56115509cabf0de31a9df62f45997a729ea6f17e3d582598774bbcc3d61a5acbc42a931d1ead524a88949808797aa7d570f16a22c34c55725686d2245c95b154f8252f55094b410ad28516d539d7e4450d2471522a98bec5e91588a2d4e0d24f8b72b0879788724cd28b5982555a528a7294b73b12a599115694a8b0955694a53bed86f7)
(br 134
(k 8 15 0x254a75d98ef119e48c568908c372a54a159899285772f638c727e294a197aedcef312e6184b94af192829576f173839d5af163c7c2accf8e8970bb4ca1c78a9e4650497798ad29c3c9ea79aedcf0f176558a331cab115508f14852a285cabb4c8cf19f2916655cbe6627d2318e4f9cf294ed6a063c44f627cb31dd572f25b3b0c79092d87c8c4fcf69d88ea533f5db9d4f07186558975984b51128557335381dd42ab2cc39cf6284bd4b556a787bfc39d6a5684ecada4bcce75f81ee52ff063c44e73dcbc4b4f73b5387b12f5abcc96a5295bfd6613f30653330b614ec72ccf62942dacd172f0c15688b52c7d86f7)
(br 135
(k 8 13 0x60d04bb12e1edaecf176e708753887979e6474ad28d9e29cbb73c843c9ce7f8871de027b8b529d2f22a2ac2ad3aa76a96b0790a7c5d9560f6955388ea84475ce2adfea7318bb1feab3b895202a725aa14f9233cc3bcbc5db9c83a7e4212f48d4e7b14e475cebb1233fd4eab9f8cf3fc918cf769fe873dc49b5ce795af488a3a27e83c748ebb59e3dc839ee730f65597687156eb978d70bd4c4f655a9c41e9e6bad46bbb6464948ea4b4924a8e93329ced49692ab3ac3de0292cadfe3b5251da92d243b4b5b1c85e6b314e05d4ea9e3a58ceb4759e0bd3da9c95acc2754e4faac27d56eb978f71574f1eeeb918ab2cde612547572ab2228e93792acc88a9dfee5)
(br 131
(k 7 10 0xf34744ecf38a8ed3ae3b491234765a9faf44b6228e8f30599ede667d262ac7055966f38a93326f2d25467a5eb325e1ec9f96a9e2229cfb4b453ce429cf67f8a755cfe3ae50f64fa523ee3a13ebb072aed3ec7918eb0c73da9c2d4f675acc5390e4dd234faec3944cbad3eab978a31294767ea714e5a8ce60aedce2ecc72cde721)
(k 8 13 0xbd26eb313f3ae6e166eb4b93f53b9415a50c8c7db3cd775896acc92a66bd7fc042b4a16382865ec7798cf1e691867a863ac77d82d4a4b0d662843da9c4eea280ad4a4b0cfb638fb166c372c8c2b4b563897ad4c3598c372bcdef150ff758ff59899966d739c6bc547f9aeeb958f33ec256464b94e59bc4978c38fbad8e33c9199ee7246679cec726e8fbce4217f1f19e63bcc14a59a9e6625dd6ff728a714130e461d74597acc4be667d8b3618759672f7a87b27cc38a83da551f0875984d75cbebac7045cdd23619231eca55f8979ec618c73dced4e14e619ec7f9868b186eb59b95ef11))))))
(br 139
(br 117
(k 8 13 0x3d441dcb2117241e6f150b37fa072514a284b972929445ea2acb32f64b410b92b58e13b4a824e6e95819eac7126f7598cf0a12b5ea3962af755cbc818b32e455a643d556ad978a125437a46b92b440cdeb307d5c9423d55aab33896a4aff2be55c0d461cab906f8a94a4aacc72aae0e9f05cc1d3e3942e4ada48b972bdc569429f559033d4ab14a4a94243096944714a9033ed3326707509bd66d5022a447da556612afb22a1e49588bdd5a3dd4ac3)
(br 129
(k 7 10 0x5f96651835d666f0e5978a79bdaabf39ed68b146598a31ae6e1aca725aa37388ac0451cdc73cc57f3b0a113136ab498a76a35f890a633b5393b1aa97a1c9359bec8a89121566838988a52ce5ebf25ea72e93119c4c931529672f7b90714442acd3eab)
(k 8 13 0x3ecf109f39cb28f8e77991f39df7151f69dc847fa0f2d123558c33fc8bada760ff4ecdea324272aacc37dcfc95856cad3b7a84453f3b838ad89f30e57158092115a2d642e722a90966133155694ec37db1c276d580a0e2d4ab156c3166d57f89512e4abd5e23d45398614b4130d56ff14e4b51155c1dcb3312d1564bd4f317a92d3d42cdea6a95b4ed4b3d8883690a1669314e59af56a2849f6a84fa153b1169d9b41a49f35af54b3d8096b25e989875b08f2b4992c896d6e92265caab1634f9cf2b1aa2449925586fb14a4a843a485939461a55322e4ad2fc97a9cc336cee2af7)))
(br 136
(br 129
(k 7 11 0x3dc5296613e3dc558e22b4f0a54566e9f6b9151edee25a7b3549f83cec53a562ecab1aab31667b9bbfc3da0e2ec4b1f69314e5d9ee6e454ff95b9c728b33ad2aa2a2a3acb31cea592892acc558ab72c1c8397e63baeba1f6b33ac83cb4538872ac99a7c555b2f)
(k 8 13 0x1feeb0a74f89f75bdc839078a883cbdd60fba2c8ca2855d2deb2f7bacc41e663d52541e5e13e61bae3e1f69523e838f597bac30cfb25eb315a48d2f4abae8a4bdeaf713b8f9013cc9dbee4715a4b1c92a767a8fb3cc4edf627ca12b5eac78a8cf25ec735c2552eff75cac8f8bf33c2ee6ec718e456c6e77d84ad3e97156cf1aa2ed2aeb1aa4282ccb4fb4dd2ab37f839cde3d8a74fa549b8eb97c544f89529d66d583c849d9d6998bf176c712e52c7de61322ce6e4ae5abb256eb0b343861ace6e29492a6eb353ccdfe13ebb12f5da64a70631ed3b48d664b5234bd57338384cd5b59cbc4ed5707142618a55fc7c30eb630e760fa30c9a9122aa1264a555cddeee5))
(k 8 13 0xab9783aca592aecab7f8bf35c5f8b363cbc449372add62ac759ab3759bfc4be4a98b9e430313d4b4e591a524fc1ece74a9673316af31337f9e64f933739ab29206738eb0874a96a4faec5993eab968bb12d99aac59956fb72cbc1ca4be5a6aace662cc9f1564f93253d42e55d92f27c7b63c8e43070e7958b527ce704a942ed73c0c81a7f07948638c783a06ed0f77290763bcc4f8b516a56bed8e2ec7dafc98a9e06e79d850b1c909ca1e74b3ad3b63c1c2d4999584cb0dcaf729e2fcbb29dce29c5cb1cbf76c0e5e35c50856b0dd6c723e11f4aaedce2847b30c23d6a2ed4256b9d8efb13e4ad49598a70be6ba76b527ec315a3d9862b5cefb63855bec47d4ac372bde4715))))
(br 83
(br 99
(k 6 10 0x19f1b25e33e4b0f10397c544ee3646e1e0bb4c9ee5e41c83cbd8641d1b116fb67c449d85b4998617cbf12d1d5114a9325ec3cf72318625f3b30cb630df61ee8aa4d1717)
(br 129
(k 7 13 0x1070b19ec8797c3c28f0f5589114abf9d8bd4ecfb22c458435da1c4ec9928abd1bdee879ec3c97633916ab97c445348b8888b1a52f8a88b24c6311633aac5190f2d9be4b17072a8b2f4b6220de879ecab92bfc0da4ad16224b61a21f311125517660a369505b98af64ae7)
(k 8 13 0xab83c74ff1ff2d1117b8519bccf838931224752eab11b4ab3c5592f5da1e1e1570f7fd2455891224871bc938d83ec9fc06363b61f1d0fb8d8ed87c948d93f5591b8388ec3df67bc552a3c5153dd171712383a2e23b0722e28d9f018d88bc0452953a2c45ee0a543cf51116a889ce7fcb42ec7352860a252b1d0a32ee0228dfe4fe972587af491a7e9793b24625ebf1b8b86a86725d5717878bd48d1113f5d93f8db9c2557a29e43af6461ec25e7ebb46dcf0f0ce4b8bd17a889ce958d93f45c5de221f2f2371729296c8c4a93987c7496c460e1bce745c2ccb63d90f0eee70ee6f5d94b45cbdee1ec3392d4baac9793f2ce5af77fc3409387bec43d9f078e83dc3c1226f618b322e5ef707b67c1e221868ea4cbd4441bdef3b22c4ecbd92a3afb8b89fa1f2521e30672a0c7418e9625cf645c45fee5)))
(br 89
(k 8 13 0x5162286a2b2f22f0f146879110df1d26f2575911435eeff078aac2ae2e770853088576a1e1e43c877f851bb46121e932f91b20eeb2a6979fe2ae2f0f2764962e495ff0337b5c4391143515508930c276a1e1e10e445233d986952f849483cb5e64ee2e30c8dc5c42dac499e62295206839158b9e6a137b1c45c498bb43bce1e454458c348927117b90f21e225d71d1d6879ef117f88bc547f891146a58bc940f2a54388b5591731c8b49c4606bf0475ae852455624e36294e621486a02930df11202a163888a3a76c3d073fc1be76444ed3dc6d46050b1de70d22a48e37013fd16cf20e2acc38888b2d4c3918f74351141c21d639296b0f798f72366f2fc46cab34a3a1bcf36ac3e2e45d234b487c94116f32ae5b0d0eb378d53949a3ac4409aab8788975c75fe97)
(br 85
(k 7 11 0x8aa1ed71233fe1e972669f81de7ea311d4aa5e2a182a325c19dae2464767267679413551d4ba561f1708ba3b0f3fd2e43c4593f4aa8d9f0d11675851c3c22dfeeb5f87920e6720283badaebd14a75887cb4295fe7687728c60a2e2f2514a4bdd711117a492f40c557f03)
(br 81
(k 7 11 0x43cfb35cbf47440d7f3b05f438928698aae4de10f0f6b9254e48787781d4c2964b4121f1d13f7d852c9515819bd7f171ca22e1a7688ea548b8b86721a88a3aa15e87ac5d7ecf0a1225ca19c872557a24b036b8818811edca5e94b2517a3ad161d4a51edcb111cb1d5fbfc878445eb0f6382563a92c6e2e494f10b544cb463c6e1a0de7696b2d0d73b90e7f8de14a449dc60a04bd5fc9606e7)
(k 8 13 0x21ac721a8b9170ff3b92b0d618c30d261c5c4b67e4b61ef30897aa1ae763a5c4592e0cf45c4433d1633ea622e5f150eb48c88a1acf45af58e61876c0c395ff1d1034598e3d57a0cf18e7bbaed68b25dcb110f74586f21c97a4e0663867a2c7b9f64762e9372c557e186c71ce222c723f0d61a5d76a10bd8798608ec5dcb0f1caf722a2f64b031d622a2f64a7381a1d7e1cf032f473a544551d4969236afd762ec222c35fb947397647c46e1a7561a552ea5)))))))))))))
(br 128
(br 106
(br 119
(br 89
(k 8 13 0xff284539513062f3b05f498a722e7fccd428b22e7fa1611f334fe769714e4b9233fc9dc5d42d31e630cf645c798f391a4c3cd2e3fa84919572467f8bbd5364a4619272f3fc1265794c8c2aea1246f5adc5cf3458c324c609ec41c3d9271da896c2da5c3d9434950ed39dc9c21dda1eac3a589724c4ba8498a4af585c3c9996a27e2e2168ba5c9fab843a2c4399c4fca296b4124f5779a5d2626c29e460c694a9e1652557217458b9cc69a5e90a1e0cf2fa2a1d2750927092d5e164f5251db5779a5c871554f4634b8734fc5c3e87dae889a48a4a248d3693d4aa9dea0f6a727ca094e27a1c10b454846d43b4c29236a9b454393e5396a670b5798b11a62e3b4a72d52628b4134d0e1f46b4fa5e771b069ca53e2369f09b46c9ea0a1e5e0ce9f0da99879304d392869c7469c85da879d89d99e1703)
(br 97
(k 7 10 0x182a11364984ec8c86a94c19d844a9452a4c94a629198221a8e9bc7752a85172706727433b05421425699c7912ac17ac3c3d4935683f9071ecef3b529232474b059919313052341cb73b5384e923399ec3da0e29d1d4e923297296096c99a3a8b8bf91a2d42f7)
(br 95
(k 7 11 0x8da1e9321e8dbd5032064fc91a7e8b49ab425e36879177b843ced2f42e06a510d9384ac3446ce6254f65921a939ee779d9317a92743c9da46f746d26a72ae979e629e3643d1b27c76a5cd6294974986f24e879ee16636a727e93839cfcc187bb4f645c4998291cbcf70c197c0c0df17a2c6c7fad691839a4f233fcf7330f645c45cd2c12467ba4923246535fe7b99c8516a1)
(br 83
(k 8 12 0x20e16d828726625c73a2a4e4351d7b89713ac19098c3053f4b90d1b45910d7fa5e4e19c58a5e3648dee7b0b245dee52c8bd0d314364e34c21a7b4b9a72721a16e2ef79d9dc4b89748da648c2c2589b5a73b9382d4589b6771d0da5ac8dee0634492e5b12f21127589b45264648cea21a89294589b676b58d91b0e698c2e1e930738387f1232ca2cf64847d4b838a433b24e909dc99927b49232467d90a2d6222c959273de760b73b8d92746d16871178da166f24e7b9238da1e7b60a8443d1b4b8892168ba5c3fc8d31ae84492746d2eb1a492a2e4da25c3ea2c4cd0f98842cdf3136a2442c4598a848ba9a21c6f23e4a22e8f9ea5582f5)
(k 7 10 0x45c3d8de49ab42e50a485263b445c5d421271b1da7b9dac411b76972879da460b930636a18ba6c4290f49a064d8ed25c1f6428b5092921e8da428bd348ba428da5c90a1e1fd4243deb23569174ec49c8d6a9f)))))
(br 129
(br 95
(k 8 12 0x5590f3b0b3439572f14a28cde4bd0e1b52f55c5c4ce22948f71ae9f21e7621c4551b43d7e5e4bd211af3306b528d74f9466d1f6358875d8a127d175f8ba344dd561ae59a13379d8a355c528bb22d3e1426f519542856608a36d4509529ae2f1908b2aa509664fd417da8cde30497a36a50679dacd0e14a5998236d5d1b14a608daa3236435f72f49852982a30a51163facd5b2f55c9c2344743546284459da8ba8d121164aa8d821dc6d21a7f22ea3528576533f1174964e6bd1449ced670b)
(br 107
(k 7 10 0xdeb111b41cde29616b510f8ba8c1fe7657d0f07f529414a9366f8b929286b5117452869da6e7f28b0f85acc26e8e4cebe2a7372675f888a3d0c9fc643d841cf2b54d9175f9491913f3facc1f4feb91063f86b4689b8ead67646c2d4a3468fe6b089455728b079589075aa6e2e9f)
(k 8 14 0x9d25497a0e698499274bd16ad14a8aa0ea13faac087a1aed1a0cf454463226ea3ca5a64544451597a344ee3a0b586cfe52d37b8732368723a97a6c234da495093f87f5acec087b4d7d51469364948ead4929255acde76bb1364a45c95a3b54f50d4c53d5b2f4ecfeab8387d204aaa2a83a3457e0e52a54113afa3441cd719aa843a77371bd0fa1a24839122863e9743f892429946b19e6e294de9b0670b92b6da7f838ad2862aab276558ab4ee322a2b690943aec358ff3b4681b4ecab0731fc67379576d4dacc5688b2b492aed1213645ab4a18a89b90ebb3069b0791fc85a1aad3b59b4e2e9f)))
(br 89
(br 135
(br 122
(k 7 10 0x34d3e770614263254da67fa1c7f8ed8594b6190b84a5cae92a424daa725e1ae8d34e4614f2b14ebb7f89707d234959ea62a785cfc5588129aa29b45da375f4688718c4792e3faac538634b92abb938608cf4502add6574d8c94509739cf453cc61717)
(k 8 12 0x42cff1fe34d2f3fe8a9f424fb097859217f90e27b1934d3eed09523c2568a3fe9a9ea5cc6146471fc8d98cd31cd0e34d1b2321dda6bb4fc5c4b8fe2530d93a1625c7f25e94c9c98a5246e8b0b36842e868da5c9f8f2609febe48c4ac6494c9d0b1279794d91886c9e5251529859b442d2e2dd7eae9312e3f855cbd298ca4e29da613e6b94e731a6608d79f9fc55e7e60a3697af87b237172530d998ab1872183a849e895304d392a2a24e7934eba0798ad0456c60d7e66abcf47d927ad92750cf2214a1255822be8d8dd148d96312f1ba186793d742354e2148d4fb4e2f11))
(br 147
(br 95
(k 7 12 0x276a30f5444ea8b0973189543aec57cc3424fe1427f4847a9b51644525425470b091a173f1234bcfe50c36ca436ae2130d28e76146ff1163fc8c86cbe92fb1f63ed0a849261428b0ea97618c34bc51c2cde2934525e9d9b50f1b12a2366f50843a9576042aae228f10e44586435572f55cfe23d5721c84b0d2e29242dea889bd4717)
(k 8 13 0x4444692af50a350a2246dea6f0975d9f63ed0e3ed8642cde2d4a5285567f05b3f9464b83055691cee222349506f36a25ea8f0b515694a2279a16973793f57c2ac699da2250a9cfe0698f2ab5a98749444618ad2ac675a8559fc3dad67f3b47c1c7988dbccbe3cc932829996aab97879a2c48525504b51573345cbcde13bafc2c29315afbcc858c626c7ac2cdf173fb5c2d93b215f62ae7aa23173cd16205763ed461f6754eda64ec889eabb0554492a4ed1aa322e444ea8b53850bec9588d14a557da8c5193b3d8525159da8df6d326e142a5ad850d25f68b08e88895428957aaed0e10a4ac2431cac1bcc38b88f3a90e525e68b1073a8c70b22e3790e4ed57277073189ea14f579aed2eff))
(br 141
(k 7 10 0x1861cc6785cbc42dea6f1462152e286a228af5af8850ed919cc674d88d2ae88a1439a85a69f0a137933484972ae854fc1c19cf679837a6c37c642b8a737c2e5e1cc4b947512469b051a35ea5090b194fb5c4389728de6484a31b62e0c34bcdc22eae30d2f17af84bb0d3b14242a7627e46d70c31268bab94690cbe321ee16bf)
(br 144
(k 7 11 0x8d42c85b5c1773f14315176a7a48a758c8cccc85a333f9d8bb42c4d9769f0fe2349528632bfab87728450a7da71711a4bc5dbcd0a2ac9734d4307025ca734aee765085da14ad8daa4a6f3b13b99a84fe0db3b12e1434945cfc10d094691704fc5cb34941d0abb8c855d2f3f8584792e11a6d3bcec4fd374edda99a85a6ff)
(k 8 11 0x97b5c698c39ba764ee662ad2f3cc1427f2354e26c7b2ad6b3b9fc1c2ec6091733a48a725c770a37d8f345a867e4443b90e4bceca169bfc9f9763cc999bd2e2c73b44499a7ea10a179d44fe13b5d9dc4baae1bc45966671113f45946a14693f4ed5707999c4427c7f998a313e11455379fe7ea14d81651a5093b2867e37a9c4bbfc8889b50a7da7171ae2333b8385d820f1931a5e7e69a673b7f88cd34838a1c75075d91d519199984bbfc3ba7da73b09fab88cc8e7e1fc8cafc26d43a0a329f99bd62f09)))))
(br 134
(br 80
(k 7 12 0x1567f28d1b3fc3fc3c1fd8222c9761bdc9b0bf8dc2c0a597a2cfe22c99a1e976188ba5c7f06728c7f60a54a596255a2d4e07746d86970aaa322e0ef2f7d9fc1122ad26d251a42999171572f3fa2d7f270fe4553e45c99a7c3faadee29c53c8c5593f178789f3044bac5fed3)
(k 8 14 0x9717ea308494e6193f55a5ca393a162ac9fa9da69510b908ff8488aa7cff69855b5c1473f4a90952afc5f94e51bfe4e14f150ab3f89723d6b271565888aa7d6ad37b9174845a94e27cff0895392b1769bdc4bd6a0955396af7618305572f7d8a528c5a9e451b0414aa77d936295762949555da62e2947da8c9da96305f6a77fc9e927723611236ab456a5c52909569fc1be169da8e4e14613b3f946c152845a955628d63276b8a70ab918ab94c9c29e46d38788796b2f30c55a3a9d8b4bee5f2712b5587f55cb59db4dee9313657d2a34d3e5f9ae29c9183cafcffb4ab43c98235c34a9c9b45a94a48c114e5fc8eba13655b5c3048b9e692bfb4a564e2b4bb0fe22e66a7097304a5a5845ab498a96d327133157312669f56b4def11))
(br 139
(br 79
(k 8 13 0x2b5ea50a2c50a7e87aac0ef493d67e12af584aec3dcd6285161dcf5214999eea1559211eb095dd4428e564cd0f3dcd657c1b57e51bd4850bf294e6a18d85f97311172f52851641c7ba434906d47a141b68a516362544aa943dc79a19b61e1662b111318792e2a24c68af72bea8c6cdaf55da345d8971161b5768f429422149527f4d55c4b9334fcdaf5848a14444269af587c64424429ea88a2e663d488c5442c85762347d22aa29e491912f50c345a8457d76858da6c9592b8aa4245484a2a6d9d898ad49511652576894288d26c3eab6220e64d92145ac48aaad42d3)
(br 74
(k 8 13 0xbb25c4b94e8d26c26cab9f9774f176539195f8a14b9cc3f9fe22c9b2ae7e4ed772313f3fe7650b4c57428e3212eff69d343f97e47c767609794873998a791d35eb091a628dae14257deb3f4bc3d5826f5386d28c50d7c3d5170b5fc6c529455d5559f8a725cbf1bd82142a51461366f538635fb047a94297a7837a9c5396422ca35f89fced4efb146d7448a1156a0bd450d5422d4e1f479a852e478ff3d91c9c2949727a30e9ac15095d24660cf4a1a4e294e745888c32ec37a8c3794184a9c4f54191aadeb0f17e2fd762465b1ea6d539562ad1d1162dcf4509f6a0d144f54f43388bb03698c36a1d7661a9d1a22cc327630df6a73f843aec9d942a72ada6f7)
(br 64
(k 6 9 0xa12ec9b11e225a626cb513b3fae5aea31424eca15c98623c1c48d26d1f490fa47ced769711223d5a23437c9d0b5187f2d23cea28925d42bf)
(k 8 13 0x48576972fc49c5f9e6f73f927455461ae53cbc6f1ee7f2a293afe6629c6194e5fcceae1825397e4bc745f8a72feaf3390a845764e8d85291453965ee14a2cc9cf73f94634ca2abb2746c469a63fbdcae13634cdf454f450c548a84da3269e168a57c26d4a60dc67a590ff24e4da3d2e60d76661ae8d89714e47cc5ef4514a5c95b1536c44568fe51853c6c6b94e5592e4f53150523aec9c55bdcae13611e5fcc52393d766611abf2ac5fab44688d84a9cdaf517e538a7294d24645195652c9c529829b11949d3abf11a529156088d294ab3ba9cb225c4dac45faac5f96a58a9ce21e4710f224e9738bd55a06f5da5cd72fc518b153bd4698b129dee1bcf330e4e774485d1a46b94ea50ff2318637a241be661bd46194fec117f1b0bf3787f1bd3669c545598630d122fcc334d2ef717e1745399469608694bc854349))))
(br 144
(k 8 13 0x6090b50a9c538a712ec350c1c07f2669398d82a1538a725c855d856942972eda6ff21630523939191822ae47274783fce625e471949c919824bc2d42bf123558a329cfe126a712eab85936d70a19792f48e322cb23938a1858ab4bc4dbcc499430b6b84baec9fa8c5196249d4e56d2442d2724f335f8c11834b216b1538976189769a85fe8b05da14a17f85da142acfea18390f0b52acabaed0a1567f50c1e8621e9320e23d7e6ba1441d0f398ab3f8c34b8ff45a86321b4a10b150bfda69f)
(k 8 11 0x9710ebb2a21422d9c44b98d82a7147092ae57d198d93b4448f236a12aefb93afc3050e42c88c9d7e48d0b07d88aac48d567a88590d42c34b89725f1b2229d34c18d2e61b0448deb0953c3c246a7a18539569dc764e23a8713f25d1eab69bdc57e367f8a721c25d86445775f879091235dd0dee22250c6cff14594945425ea88c3e324443ba2b530e72311582a3a2d49328487a12f591853a126d07723cdab59dbdda69f)))))))
(br 96
(br 119
(br 97
(k 7 11 0x25456a1c3a90f4aa9c2750e48cbb246f71772753875c8d1e2b44950ea908a43ceaa711ea5969a4195763acf74349b54892a1a892554e24e8b22e4364e7f2ecf73ad4a770868da8b939ee758939ee87ca43b90e37cb52a49c94ccd0f0e645cb54a1b493a1aff42c7b88f87c5e8aa108723e2e137173f97675853c8dee0daa722e53a5476a468ba6c5ac79918a176a1c0ce879189b8ba3e1ef5)
(br 83
(br 133
(k 7 14 0x3494294c841eca596957509ea14aa13d5173f1659fa7a1eb3d0b72501d5124a96c8319e979dcb6ae4b4a1908970ea57ccf34cb49ebd467a868b1b131284bd3d892a7a98bd498af5370f21a7a92143e5a083a5d5c4dc3e4b03)
(k 8 13 0x34c3d97b2707b50c6c2264a5287b4ac0c486062c63646d079392112d3dc6e5e11250c841cc369ee760ea5b97c6d9eed12a4bcea46d0f3d85569e7529424275b294a92cecd246c8da2c97a5493a364a9ec96a95425552524e7ba372f33c939ee4ce36879ed7a4cc26e671b13610cb126cf70f7ac8c2d869d165612f3d2bf458d925485760929a5a73b0fe2774d494debb1ea43d7a9ba988da4e1cc5b7ba1c939ee27a90a8a738d93b28aa1266bd5d9be5e1a64d8b73b07d4d93345bd5631724a2a73396895a764ccf697075a49654be5a8b142494d2bb9087a9422673b50d2e7b12f509654be5a7aa2c494d21fc6f5eaee4eff))
(br 89
(k 8 13 0x10b3ce1295075c2cde49cf68b0f34683fcde3fd093b4f6851314ce2e3cc7b93bd54222ef526e3ce4e7b4d88392393bfcaba0f0b212f31a65ec5d2a7f1273de4634c75c1c5d9d63ad3b1eda691c9dfe1277f863aba147f90f37bd44daf62e8f0ea1d6160eb2d11793bd5e624e55e167fc24ab94224a699d9eb170ea26c8bcecff428a49a491a151aed31842b4c49e764ed1e4268683bfc4ee370b2369389521642f337a5c514555db2d40cbd3a8a94ed032f64a5554526684cb5030919fe4a8baf52a4cceb3cc25f2d9993343e4b230d3a48d39d97b1723646e764bd361ed2f50bb50a4bcff236f309ec6e663b61f231364cd168dc5dea87)
(br 93
(k 7 12 0x2844b8ee3f8d212aa526c26e8aa14693b3d49b58886a6c852944793a515254d94b3b12f2784be8b4932a8450bd43d492a751e0a599cbc92a3536bd37c5c4bc4aa5c969335e8f68f4e94a43437a6676c84a2a4317121a6c2542ff22e25c5092b0993811285a288d1ee66978d89b284595424da143da5642f3)
(k 8 12 0x494ed9d90f23121234b1458b12b4a13dbfc214a18d917170a92c636152f52f412a3c8faf554962879186f2349dac62e9b0d24a8f510da2c5d2513b9293b84a2e8f5890945c955288d91b85c951725a429eb095683dc9d21242a6aaf090ed45d0ba2c6d4242c3cd5785a2e971423cc3d8c7574b86f2947b24a76a2ebd3fc9c25eae5e84296c42c842950a50d149f1b20e8d9da2c6462c62ed30878d925918bd85bad36cf1034a87b3cc7999e1eb093b4f69702cbb4ea929034a87b255ea870756788d12a7acbd0e12b2d24685bd4f68b54925217090fe48d2575a06871fe858f342e128ba5d4a1da7b0f34bcc28b91b1ee123cc7b4bdda8709999e8bd5d1b4692948cff3da161d6939eca693749e5249e2e6f1273ad0a1ee668797a2d42bf)))))
(br 94
(br 83
(br 133
(k 7 11 0x1212ae496432712124d3f278892544f4da52d2590a2d9f1b11d9fa5e12d52ce68905b486968b24a5094a8367c0c52cea4192625a9e9d47b4aa8c9f9292c22ca9663262a5939fc2627fa58a32247f12d4c53d339f5370f)
(br 77
(k 7 11 0x1291238385f176519bc8aa1a559fe2e4f52307da6a465512a43912156673ed1e1e28d9f5311148e1e7b07f389122068db5c1fca337c5ccf4ac748a9ea1cc45e1a7f5288710f9e86f1eeaa21c7b929953a21cfa0b238a1c930a3c3ea67b21e8b9bd2a4cd21495150ca1bc7b2ca541f6aa43e626bbd5132f)
(br 84
(k 6 10 0xcf48c43c5cff24612745c8d9e10ea322dff6513b52d0e418879c4754988bb3ca5bfd175308a8ea8b678a321e40e7643d03a587d8d96cb0923a5a2d0e1b47549cbc1fe46879030d31b43d9e7b)
(k 8 12 0x7b99e19e1f230898aa4a40cf74fd0fa9c5c28d5387bfc86a4a4ce2a1566711e5b2ee1f2f1173fe660f69551c74559230bb43cbe1e7b93343c878d2bb1bc99a1eab8b8f743dfe0ab150bb43844aecde4fd3355c5c4be2248d2f8a8958f6958ebdea27f0f78883fbde461ef111ea92c5c7bc8c2ee42879eeffa992d1ef5507b2adee8dbd5254565e1334abde3b191f65589e88f8e9b5ee1063184acbd26fb21e7b11e4eaacce28487a244492a6711221d4a6d1233fcc625e8ea1c7b2aa757633c99a42ff1ff4b4585550e550499562a45d114bdeaa10577fa3a10d679ecaa95518a34ac7fa2c57d231be2e0d3074bdfebb25e919ec97a2a7a88f21a6510745ee698a854a0ea5912faaa4a654eaacff27))))
(br 103
(k 8 10 0x1171fc28a2c116d77da2f150f33d90f3ae5ef522e4648b9fc7d9c65e24e6d1fceb8ea9446ce23cd42a9022c562e25f2746cf545516117939fc3fc3c8586b23b3f9291d7dbad4a1178a86521e9fa2e45929c443c9fbae4a7d54a6c45d4a13f45ccb254681be2ea5093a366f8ba351e0df1723693bb42347111a6f8bc5442e4e7688b11e6d8bbd5424dc7f91d9fa066f1a685a3646cdf1716553d0d2892745d3738a2d2aa3)
(br 107
(k 7 10 0x25f170de459233cdf64bc87a362f152661fca6a7b0f25f338bbd422f252468bbd6a61d6710f53ea1e5e1fe16a912f25f334590b45e1e4bc6f758f342c48e4e87c5cfea51337a91a45d3f1d72f22f0f428ff4bc1be668788d3fc5c43e2e4be66f55087f0e6338ff3cd1742cfe7d25e7f91b8b88dc5cff4be666f0f31febe3ce7e46e5e7fa2d2ab3)
(k 8 14 0xed177232365dc5c48e661f487a42859289293193d4dda4fd338baac22e9641c99cbd1d55925255761167aa840d67f99a1e699760e725759169511aa35989fbec8b1f64586f0de7da3546b31a6938aec9cde34d0e06f51c9435c551abb1338aa5a243651ae4a4cd2710d93953479783fa94858eaad1eff14a10f8b9bc2362e9d47879c5c8b92f29497bd666872225762e4750f7d88ca94d31117aaa47f25e1c63a8599a3d5617655a5e2ee1f170ff48d2f5092a2ae2e7f08d2ae2e1338ea4e957da3d66f7))))
(br 89
(br 95
(k 8 14 0x3cc7bc8c75cbc11291c54f7a98f755cd31711e92893ab9252132316592bfc9e957a28ad2264b173491b14692bfc4950b113d84990e8bc6c2ac7f3ad0a4351221c7b24d2b258e87b1bc448510aa6f4ac949d8ea55bec459265591537c5e5f270e224d1d4b9121b44395410f6b8e8872ae5e3da15423fc4990f2345c37cbc40ceb439271d1577f8ce439097b9ed2b1912e4583aa2d5646ceb12745dea929a44590f3addb2f4383b4da8f07fa4e593aa2c3fd167da1279a54f6a9115496467f9578b9e65181da8b9564325448318aa4854943a143fcde4ecff7da1279837c9d5f8bc554225e8bc0c1cc6f2a8518e65738a843f916934aa347d84592e690975691293a2812145d9545939ae931e68da5d0a223273fc93bec969659ec25174a891bb5177a84992ead12e8523449a2449831c9cf640c819d65737a564b0b)
(br 127
(br 122
(k 6 11 0xa4cac536571910b1568f4291223c875487b21d2b250a6cae32f711722ca7a49172235d8c823913715964b270953f9524cd863cc4a9be7e1124a95333a4c545262a2eca9a9b2b878a725e172d)
(br 66
(k 7 11 0x2ad17a287b1bdae12d999db490ff2143a8421e6f6b85124b2f176759ee69a4f1d43a543dc7b9a7470c63f8e2269635d5588ec9c34a3ad356a3c41cde42cc60fa2c83fc9cd32d559253b50943c18e2333959250a1ab7119395b7bd151d8b9331ee8ec5ceda488d46492a3b2742e4297)
(k 8 14 0x48461aae25d1319a29d43a87dc9c7dcdd334491b1528a425219288f12ea90fb5187f539174952e891214b9528d8a88f25c4bac425cea1564a0f6a325e2a8905b4ba34ef3b14e4b88f25c875488f5691a14e61a24ad2362a07f34d5a8f0b145a9c34d125691aa32760eeb155a163ce561db532c4c3a4845b4d0b90a5c35d16438a1a7eab4ed2b42d2ea93acb40e6a9434fa468a4ab48d8a84ce93150a93e88f56d14eb110550f64dd274bd33378971bcf334a2c37a2445c37cccba2aa1c1fde64cd2137a362aa120e30c6f21279a352e4edae2a4bb43d4e2a46321e16dd625e5b7bddc93bcc93a1e759be22424f314d1654e7b14e799655351d84a1c468eb14f3f12e45c9eca3ace625c49eaaa7869bd4295)))
(br 107
(k 7 11 0xf30df0b08d8a95342d3b69c5c839033ae167992722b031034db4e2e12585c3469c5cff5f07f918938b893a361fe470945de73f0f584a4a255092bf25858b1234516870b15969c6e2f0f2161124391651c6cf7b58eb43c6f999234850d9288b4cc37c9c9b92737c6c85c3e2f2f)
(br 123
(k 8 13 0x4cc8ba9c8b8a49ecab3ad8604f368b69307e890732ed0e3d9262da554f2f117252c34988dc5c558f551636c34b8a712ac30a5b0e93230d355a36255771743c3c6187a8ea3e90b5f12ac38887acfd2721c2adeac39192730de61864990afb11579aae2e1ecab45c55a9c3ad2655bec3ad4b4985b4ab0e5e7f15628eab88855a9ca48ea55bee5e11d42526951275590e85213152ee34d0e938ab99a12f591887a151504ac650b5722b110a98d97649d1955bd62e8f)
(br 131
(k 7 9 0x859574562e17717af9fc1be7626d3b79a1624e8522b3b55cfc7698630ced496470f07d162754b81be2f151159da1675448c31768705b9da166f4aa9c48c8a94e76d250e26ceb618889d43b6da69a155629caa91b92d5cafc562e8f)
(k 8 12 0x10d484fb2528a7511e3ebd449893978873f86924c3ebd51ea907d21cde21cfea112724cf54785da1cfe454818b6750daf537a246187f439264bc69a4efb46c7aa070b37a54929da10d43c9493c24ed91893c5525514a2a2a26eae88a34a29119288c9532b7aac48da5621caba1945524ab939a62e10b654b4f513d7ac5cabbb44aebf2585816d2a92a2a525eb2325655cf58dc5c90a56486af0b0f23e91aa492b1161821a933ec947511e3ebd41d5864783a9c5264ad1b43aa46187d4985543a849192710e93cbcb18b8551da753d58651525262f585a24498f61768749e5e0f637c9e1625c8ba525b61a554f0f))))))
(br 84
(br 103
(br 129
(k 6 10 0x3b4a10731f67b53a544257e45495495295385fc95da8722e43492d3e5e2528bcc52fab8949947529e959087522aa12543aafd4675a2c4955a3ed174a86d15a751f6a5a554e93)
(k 8 15 0x7908f959f45688b539d448d0b5f884a5d5a2944fd2b92bfced4787d1167553853a1c424d6568fa1ed4e970ff41cd61ae7e29d2725e5646ca32ae2e8f9d9a412153a12ff3b5170fe90a2e7e1254fd1eff12a4dc5da6254768eda4a5c3b6929b879253b5d67705292a8b8d8a74944aa2e4e22cfb25a4a90f8aa9c3d8fa24e8f34c965614647916295372f14593a1eb18bc441ec8d8494e46d168b88ba3ca5a2c8b8f69ba2845a1c75a4ea794e7d9ed2a28c7f25e8b12a1a54e84a1ca79f63ed097f8fb799ec45d468d8aa84928953d90946838c9484a4a14f4b426ca69236462ef2b889257683ee2b3f46c4561276c9de613f8da1ea721e75bec2abb65e24e87a3745293150fe1fc7397a6c554d246c262e93))
(br 95
(k 8 13 0x46a8c81a0c478eb1ac50a8d1a1d516ff11a4588f0a146a2dfe20c8b8598c24e8f4365a7a8eb3dd2724f0b07775a4f2f11e7d8a4ca61aff2183de56ff1d72309553cec3edee93a1625c8b7f98c5390b216ed4b93f42c3bcbcff459d4b24b49da52a6a84f525249676a6bfd0b849ec819da22ceb2570f9190349481a9c7aa668b206ed9783d8b70f1daeb1d64bd0d99a2dfe40cafc6c97a2e2e8725e418a52850e24a979258892f1a62e650929a5fe97a2e88a951e2743d834c96164c54752e5e650d285931979d516ab22e6b92b4fced45d2e2543488bc55428d5183d8d68d20c8ba5c8ba1e361ec3fc55eef3)
(br 107
(k 7 10 0x42c21d16ff12f4988a9eaa11f6938b93b3ec1d4ae43a2dfe1ff090fe7fa5e8b11a49bede6a3063328f24788b98ca29eaf33e842cff1752879a170925e79bec81a1e69c5d261a67d2c43e9168bcbd0e9b03aa8c8b7f8b13fc7fa1f0b319233fc58c5c4590f8bcbd0e22e7110b7a9b48ba16979d417d0fa99179790f85a5526a7)
(br 83
(k 8 14 0x25f0330d0b0932067b97986454a6bd4368f53dcfe46f711114329618c314b3aa4c9596576a1e5e10ec310e4c4ea932567b1ea49a6e460db470fa5727f5f1454b52a57d2e28b5f499d426cfa50ca6170f1ea54c7ac2c4b9161ea7d47ac4c625487a5c349fd864bc878c30fab18d8d39d96c5895f4de5e8b2061e62a1c52a1f5ea9b4383890f3c9543dd097a9b428d1e878da21b0f3ca5416cbe7d93f43e127549c5c4b962519110b6952569761816e762845b95a8d0e2226528492a2a7aa4e879ee8f1ee5353a3dc2d9d6a69521e7b851c9cf79d9273dd0f95a1c9fa5249450c8492c36764b494d1449d0f57d3bb2a53250c62e8b287c447ba1e2cd3656973d9214251521a90a2b4922a164874a87d50ceb2d0b152e4f1113752d2393bd516ff)
(k 7 13 0x94bfc7fa3c7b93f8b86342c909da4fcfa7b1532c666286428b7fa5c7a81162a4bdea7f7b83d4fb0f4b88b9a47a9f44ed1192a2a22b1752c1c43a8e4ba4e454f528a5362a7addc7d947928971ae13653490d22b3f21a87a434797892a8a6558bfc4ec8bc454a48cfb45c8bc3e2a29a36c5deaf747aac22e9310f4aa2e877b8f7099cae861ee1a1ed42ff2167aa221eb174d87d29a88a527b50c3d2ec3)))))
(br 74
(br 83
(br 133
(k 7 11 0x46c3ed0f9ea4b5728aa111b9ea4af525a55e1255d11939611872d87cac9490f318ea2ca399bd423ecd71f6bf0db0f49c84979fe4b431d1437c9e2212f93a366f509170d3339472749c344952137a5e9f90d5f92d878751ec368e6519bd9f03)
(br 139
(k 7 11 0x1fd4a4d98c435366f0de4da4c7da4e19ca34d95c22c3baed0e4985b3ed1b3783ba1c6f24d372f21a7d8699466f9d85b21c4d8d350cb66f81846ce638a1c2d9f68d9bd424fc819ef190ce45947271f69dad65186f33d3fa18798db4c2da6d271d2127ba1e212bb3dd0f8c8bb25e4e444f53f8971270f10d529fd36c3)
(k 8 13 0x4bc69c8c31bfc8e9fe292ff7d9dc48cc649cde2467f34d0ea11278e92726cd391a4c678d33dd0f4983d5097ba1f2310fa18f78c911938b2cb612ff3d87ba1f430f5a6c665e49c5b07b33df677127424593d8f743a849fa363eda633cfb9392f7ba4e3a2ed2714249c3d872b11b67a1e4bc49c3c8da1ecf2223b9424b4a110f3b8b74938bfe860fba487b9dbfc7f8c31ee4646e3a1ec871be5ea124619c8b28e3a932521ec771e69221c6f3f9332bea5d14c6116cf4dc464e48c67c75a70d01a6d73dcde5fc767612637c9c9b978a323b191463d9172706d8eb4d9f03)))
(br 81
(k 7 11 0x3dc246f4bbfc2362e51d2f256ff11a498df178c91d103434df2f21aff1262371d234df179390945ca124e8bbec93a2f0d85afc499fe8b8bf4bcff3cd1745b5c4752640cde23679a4d2b14249c3485c0d164750b1428d26e69a2c285038e8a1468f5859be2ecf)
(k 8 15 0x25c7fa5e8e91161a1c619e625dfe424c37b861a2e8f4692f1f7231ef171231ccf7499234382c9f684cacf64752f8bc648da5e43836a2d2621cf72703ccaa7f1e6737d895c8cff3ce121fc732ee2e117af994259b5168d07f4991745c2d7ea11174b92b40c8f1270d1271fc8eb4d264dc5c1fcd31a66749bed9e0de22e979bc874590d23697bed261270d3dc9c3d92624df70b5f849e1a8723d86ad21e7d9161bc8b8187f8b843e467990d7f8778ba5d762356524f1d42c3bbec4b97648d2f3f89785c3485c0c40e3216c569fd260e23ccc6975da17175f89724e85c35031161c47f43e1a81c94878eb9589322e06fb07f498974587325c939fc3fc3d37176782861e9703cce2977f87f7bc3421e3fc44a14b90f47c5d86a5)))
(br 69
(br 139
(k 8 16 0x8d95c8d1218dcbcc317e8506d93a3699a94475462fe664ce431511a12797867a34c38dd15420ef453a91b10d3b8694cc6d12f3ccc2328d27f50c9d4a1365dc8533050afd1a33d371b2421765696289a2c9c99b4d0a4cd2729ad30a1274a52b68626ca38dc74c30cf28628e366f3cd428d8ad245890d5288d8a83e94ab133cbf4985fa5e61d5446d0967a946191a799371550847aec4d962cf12797843a851abf42d5c8688da2856e322fc53b5ebf452321febf259384e942569fc54c9d2848a9b34c2fd428d8ac448ea16126a39f89b42e5e29ca36b91d5552523b191421bd468d24b0b5f9314bc52aaa6d089539432114244a8d9f030a72ae4e1fe67a84a78c8cf4d9430a7a4c9cd2099d7662a2a845fab48a33cbf29c93aae5e61867947270751f59e1d47d53c656249c51c0c5728af10ab6797e539b616f5)
(k 8 15 0x93c8c5691a8c8932864f2f15a969430b0a185b5c34d3a468754484bd47559f48d29a858ab28cad699d65a10e2248f4baecad2ad0a2934510e25d7655a14618de4cde71550bfc58834d0b539d51242cab42897a17455256513685a143fcf34bccb1550b3c91a3a29c50a4b27858c329d0b07f5587f53946528a53b83eabf2511e5a54ea5888c355461c5488a5eaba95432715643877444a14bb4dfe2744da16a56b8699368882da6eaeb12ae84a365564e49cff24f2f8aa8446d364b4a185884a864ea567c3493850a365e49c519d7378585fc2dae11b93a1621e5ea1294758eba3897a864eab12f8591d23b274bd293687590a9c8e889284a5858a1252d746a8d9f03))
(br 129
(k 8 12 0x2ac9d84fe4a7aac62e45d46d70a38b876d1c43a4e589371787893176870a57d97655837aecab2710d3d4fa21d3a1650d52a6e5ea71258b822547178e8a3147172ac2ed0e499572f9391729439926a146afc49842a85560753d5131912944b4d4ecf1176b9653d449e1aa50aac9d0b34d0a22e50b4d26ab08720c8d849daa3679174745594649cbd1914a8d08d225470b5f83b51d44d5467893c350e55493a170d49a948ba5e165499133185bd54e6d)
(k 8 14 0x5185553a242a9498aa843fd2f4747fa85567f07fa228ecac2258649bec4ecce1552e7b5387d8f65551823a9d284de58c5d761fe88a3a1a4ff4452f474fe9d03fcbd1132a85572711d4e8b16b99e08a509631787a6c3de2267869474890229fd0f136cfa9a3aa112743e4ab18b821d12a3142ab7fb4c678bb24c8ba5d4e45cff33d1e33c212697f99e61a3c61a9cfe27e67abf171575262f0f4d8bf0da3fbdc515ef111264792e5d9462af093f897156619fca34dc5c4b986063479fd561fcbf51bfe4ea5))))))))
(br 121
(br 119
(br 141
(br 99
(k 7 13 0x52d8d261eaa92920d23daa4b1afb3c4590aa54792c506c62bf252d459962ed428bba5c59a55ea5f09d10aa517267a8516294bf285274f16253cf52152d3d896ad4ed979312cc5487159a4cbd2868224cbd29f2d25a5ebb6472715253d23348a7d3523588a7cb4a796753e9af53d856a2d331662cd52ed97816cfaa912a549629312d4aa868287)
(k 8 13 0xa296b270f61ed41a28a4c84a09b516871ea2164212642c2e8a0ea42c249dbb4b50ea57d0a5aa4c9391a49cd257ab8248b64ad5c3488d15a7549d1493926b5a0a5c52cb593852a4b3b14aa128a45ced15eae2bf3b3da14588850928dab8a13dbd44ed0aa0ad52ebb0a139883338ad2962e14a3719d0e167371ea596422627b11a57abc24468529b52643c5d2ebf10e2841525b9396a429425710a4994287458b5095a296ab3050a2d6649d5cce3b476a4b210a92c64a76821a36ced5a6915a93a0d14a090d849db572769393b4294149ad52ecf))
(br 147
(k 8 12 0x4945a9163d4a11eab90b6ad29620e7645ad52e276971fd37090771fd4a83b0c24b072d8a0d8c5b4dd234d85ec9509a582d4de554db090b584d2c506c6bda769b4b9232837b0b5a0d2d16b324a495664a54112d16225d5af5a0cae12c72622f5415a4de1312ed241c45d7ad052e25d6527a0953da5ca52ce4b3b0974a8a1294fe2958e25c955acb45087b2bb414b8b31ed2af58493b2f4853b42d6772d14b978972968f9dc960ebb)
(k 8 12 0x56b0c26eff598a14c5868b20e8592527685bb67e45c5987b21542ed5f9253b491a169dad59e97166285163d8979628b1ee461acc31ee0e23d3111661a865612e499425741e16c71254b8ee2d483a54a687b41e5e9d968951861b51e4ccf64cd2f30cbb055089d9729703ba849b76a672f12f9296b0745d0abb14a5f931294b3216cf45890c2c85d2c99921496768b9654965652e16bf2764fc2e8e757485258585ad2d5795b3d2e24292a5c25c529fc2d8fe5aa567608511a3d98695a6cb643071334bc5d760f694cb451e5a25d374fe5251d3792c2c9e8a1b2a5a7a84bbd46794b2d92cad8f09)))
(br 99
(br 133
(k 8 13 0x3fa8484a5a938d749e36425273fa542fc49e2249d097aa5a6f4a84852737c945997eed27efb428fb17eed44a8c49d66286622b450acc93a94fe146bd23690a846b86f93acc37a965e11c142ad939fc969ea28ca55e97c5689512d4aab5ea2e4afab5426f9f897d8c2cd2a2554a0ba6f50c9d9e8b14193892c251b1af2d1862d4c63d8a141c52cc4969ea45accdf27af8504dea10a0ab4b5378b3212ad2fcb415329b095a8d8ed0ad28cb3bad047b93bd67e45ced13f969eb095f913227370714593d4c4969ea7d284a607d569ec8f2767a5c938d749cde2e4a11425a9628924aa51ae93ace5e284b552c599fc2157225290a5a855a9be7e4b497a2f2146ca3a6f090e21c6c65050989cfd7e93)
(br 84
(k 8 14 0x939461498dc9d0e52c909ef2b1671b49cbc97a0e1e49d938d61266d294972ce567d893a5c889ea499f6951274aaccf67f24e51897a6e93acc952850e24e7b0d288ab4a14b884a4e711da5aa5434a8526cf1062132b46d2e1f68dd5d154ac8ad052f2461ac718ba5f6d438769f6950c2873dafc7b87319461149bb8e6699f9174bea21a509af841d7e4e2becf2963645d2122f092821a525afc9c97a0e4b56a496423d441e5ab52ca41e232593d2c2c541a394157e2e0cab11a4ed938b519eed97c6cb624b070d252e861a509afcac2c469afc6cd62831549ca1125456824851534af428234c5e2b117d897a0f2d22a91af48495f2127353e7e4b4bd7b94103086f5f92c464f2b091a2abd9fa4efb27e97abe57e9e439494b4f52f44fe4aed93c6cf68f)
(br 147
(br 63
(k 6 10 0x11538a2c4451625a88a3d86a511e1ed2eb50b530d4122e9644656285f6b31ea5085aa82b3166c322250a2e9611e9fbd51713a456a296c46567dab4449ea428b34a8b35281bc698a94a7121542bb)
(br 56
(k 8 12 0x8f1ea33e2a8b0cf5091b22cfb47a8c33e2a24c214be2376537cfc88aca91a3d2ab308b3eced42884a8c76a5c67a2dea5a5091ae9724e4a12679a2ac4285164bc84b3c2f8a13d4df3f5193f212cf4bab445c96c24c39590917b2530e360dea321c42a3df6a50679bd1625aa54780f658a3cb72d116504f6f54bad44a9422242833f34aa6952f852acc34a5ea13782d8f6b5162a30698aa84438b548cf612c5b34a551ebb)
(k 8 11 0xad504c310e14a5f459274f1064591b2ed2e274f625c6f4288b0698d8f69756cfc4b8978d8a145b3c33d623d56a5e8b52745296a569628ba58b31ea49ad4969eaa4ac43d9ae34af458a144b4f521562ed8d8855245093abd7da3c12e1ed46d71622f53a13f58a2546ed0599461eab33ecfcf6952f8ad1769d1ea8aa84a4a94506ca5aa54284936b90715b154ad3ca09411464295b654a89d28ddb3f3788b0ad1762a6f1558a8a322ab29be7ea4c6c3b8a137aee5e3b45190649cac4986f3b5471b0aeab52e3b5461671b4a9ec59942495114aa2d9e55)))
(k 8 14 0x13f9187b22cbb2b65f0d17b1721a14b3d127458b86f25a91a3e22f70694b891cb52a3782d4b18bbd4294b591cb51f0922e9790e6b8975a88724c368e6424b52da3c975286ba2c22daeb311e37aed4227e3da5c8b56c543d9863dea61ea42d4c3daa6975a93a35c494b5959165dcbc479666912f3de1a888b32247b9c45e9862a2cc95849ec25f154365a88b0d4a5050935c45af434aed4222f411172f0b608b2b359f66925e838d2429ea889ec979ea0da45bde22c35688bbd4932149d1113490a11f11329074cce245c38c55113683491238c56920b538a3c4c62a895ea948a91707dd949fd064697c54e24acf78885dc850aa11420f697184969a4a12287ac5d112567a943153692d3d452dea50c55022146922aa190ab6a27f))))
(br 123
(br 84
(k 7 11 0x21c9722a456f68f12a2860a20a8f5e86bcfc52c365a25c52a0a8f88ccc2948a8711f65abd47ad49f9152d69214a5acfe5a8883ecb438c557a2230522315509fc11f17424da1117fa4e8b22a0af3f27eabbfe5b090ab24e7fa2e2b173f8a4a3d6ab321a444a14b52e44488c5c3ba230d3fb0c8288f529152670d22b2b849410ab98a57158b89da362943da5e670d26299c5d86bf)
(k 8 12 0x8f2fc4592e2545096a88a5c589422d51146a3d762234511147c544294a568a510315509fd56284455428d5fc5c4b8a5116ad3f9770d11a4e96a284529fd7e1075a8b596a2a8f0a588840a3c88a862a0e3151179e8818aa3e4e7f55af44388ba5cbe21c514b595a5dfe2944a9b54525ab54784796c8ba121ff17424c38a9b48da2252478abe854462f451164788ba152eb5468529178aa3c596128b90930c176ff4b89547d062a6d0afa162e88d1424cff4b842d249fcb4a5956968718aaf51eb593915445170d648cf645d2f26e28646ff4592f21c4b8b6ff95d0c8289fc8d2f4ae2a48e2225eab1ff2b8bd4454e2a8888ba585095396c251727abd16b49558a9885b2c251795c9cfeb3))
(br 103
(br 147
(k 8 14 0x7b22c854bad45a88592e49ad4b1285172116a4a90911e90a7f252d55a5091622c9511ead285464d823e569fc942363dcfd2b47ad526a907b4acfe222a14593f08f35e923f92590a2d3611a6f3b48b16a9511b5a86945a3c1ea5d458f576a8546bd16a2d692455112562949b2e9132512b2d8f62f48585ad485a5648676918f5214935ac24fe2148d2948914a4692a21438a3495b2838a34a111118a56826f1ea24a8aced2d27ef5238a50d28506946942429becb0908d212817a837a541be368d5e87b1bd0ab55184297b1b42c24cbd8d8e34127aa28a12f48585d747a8e235d0b091ea95847bd6bb110bd4466e484de2dc9516b3)
(k 8 14 0x142a90777facc2f4fe1425e9742ba16429b0fb97b5c8485a92584aa454a168b908425625696b0d2127696b2104a942ed90895a167f12b8a9b4b584aa67e971665e84fe2a21442a6c83a3642b30a190a2abda884aa0aed092d2d1e4a95ab52969ba2c20f2d5a9171526e25ab54969655e56252506566d9fc255220f21041cb4f59fc2616a302b90e6ba8d6625ebe4849084950942cdd46b30d745946bd4d851a8a8b2d459917210a3439134bcac08b8aa0a5e95d462cc8f24c9736856a4d6b3f17e1f68f2fe8e5550d4ac76cfd2e55496d254f11522d425ecfdaf7b0ae27f5751449ad52f5f5484c57b37116d725e171b))
(br 95
(k 8 12 0x4dc8acbc9b9aebd24a29aa18a9ea55d3f599335ec5c5d92e25d460ce3fa848da2e45e2aa35e8a58619b636970fe36aec4ba6e6b963155214246bc6e2ea3598970978d8975dc5c8b8febd0b1c5d7625e36b3afa3490a7e4848b8ed45e433f518b327e30d668ba5c2cc6d2f62ea38dc2c1f66d295ae14aab8b892c8495a430910549461c35fe3fe561ae2f332569da163dcfd2e45d2522e9fbec1ecb34fd2a92bb47d8fb8bc544de4224b379588595e7e3d62f095188f22e870f63687b1b67e21d666708f26e8b9ae8d30a8c8488d21e2e61a5e36a9)
(br 107
(k 8 13 0x13f4baa47a92f4fd17428f52151654ad44be2a11f151fe66224a522ea9a7e448f61ed0b529fe4e4fc448f6529bc3d94a8f8daf422f1593a7e24331858a5548ff266223337fc343b4484d32d24d533f4baac2d48b939363ec810815a957510b68d85f23d56163497dc9e2e1dcb58691512741d1e09796ccd374edfe41e5f2112f143418a92746d4b171da7d892a356a2831524c3a8e21a52b2d1415362aa155cfd52a30fe26eff4bd46111b4a2a8b0174df1745cbca0a168b817511a08712156b4921717af9fe4e216952a49b0da908429bd6a8b29293a8e3626c9b956234be2adfe8b09e2f85fa59279ba8c46d0a55858a6c46c6c7e49c46c6cbe2adfe9705195d3624d1649d5f4dd233d9fe7eb3)
(br 127
(br 75
(k 8 13 0x24f0907f5588d5da121428b0b17aa22ab0954444092b4947aee4f1711a2928f0ab42d548aa864f212662669f9c5570d0f622c7b5084861a770ba1ec3b8fa5d969ea888909f48b424d28f55aa406913b4dcb28590a357648d2d494458b59689dc1e4b1513b17285468a4a2d53219f896a132b2229091195a2c96a227a8454f52e8eb4127e90a8284d94d2174952d58628a7158aac378c68b93b90917a4888c942f82e9a4a1aaa9315a9aee4eb3)
(k 8 13 0x1427f03da8666a922e4a95327054c85f62c6fb2567d8abd26468b1157da8e4eb30a55988ba54469125292ab393aec45d3f5493f2f450667173f8559fd860ee7aaa56622eab234524ee2b8692948bc54455214b6970755aa546142485571716621290cfd338ba357616cfb13b2d949455097da8c2d895c46be919f68b0a545516c32468a96a2951541d46454a5c1c34a94529628b54830c693694b1722a7a9153d4da4fcf652aa44aebe5ee864fd2114a5690b49b1acc34af4feab0891ea889b62e1a55d11538a048d5e86f3ec1a47f1c5029559aee4e8f))
(k 7 10 0x12d9faa49faf4c31363d87d55a122f56ab313f9d88d1275aa125ba5854d7b2724e9fa1296aa556a31154462e08d5ad2c4551a5aa6c3891a246b2c24b593a55664b48a9c49b22e3e92d5aa34909da4fd6b275eaec8590949d766182ea933f5482228d478febb111558c35dc562e49c939214252d49ede7f2869da965264e8f24e24b7b42d364542151a588d3259dcfd6697))))))))
(br 86
(br 136
(br 84
(br 99
(k 7 11 0x7dc2c53936236a74bb3c4d9050f325479294a92724ebf2530f8588f2532520a9491ea797846d2e47a9c9293647bed9e7b10f4bcf21ed2b3ace24551b8b88aa367bc8c36b3df6870eb7aa2a2848f4360a106611e64a4551b26e2e10f46cf68f0d28353a7c21f293d90626cfe3ac1a60a834f83d91b2fd3c8d9d69f23675cbca5936455331b68693c3d0ec3)
(k 8 13 0x166619fc5fa0c8f1454559e931662fccf7d907206cf538f73ad86870f726687afe461ee7fc352e3fcf71f6bf7584b90eff08b3a87946c8b43afc4a93330deaf759895034d4f278682554f2f49e074512b40ce32567d8413397a9c53a1c22cfec37b8939eea714ec312e43acdfe22cc31d6939ee7b2067592b46c92bacc393a1d7e40ceb3fd073dd3e28a51c6c5392b92c9c93bac494a73ed0f036790c458872fd86187273fc2ce0af78692f49c438a74f8a71d68761c3cff20a28d4e22a877da4acf95853a4c4550753875cbd7e8708b29e2a43ceb41e4a9f12614f154950ecf81d2c8184fc0e0e11b86a9c9727e2e23693c343a8d34fc5d9e9b))
(br 99
(br 133
(k 6 11 0x49c48d3141d4e7d927459d412eb31841bd2a79929f621e98a1a9710f49cf2955389890d52c9d175f08b3090d2baa2a54f3290aea1aa74952e574fb4289ba4e4354e7d9e44dd273794e7dd452acf)
(k 8 12 0xa7a5c8b12e455166f1164ba5e7b30c5a47948cc38788b3ae5e87075d451b1e4f64281ee9f1b3ad2e43b3c41e924a8870d69f818871169f25e919f67b22e4f88b97b0dee4bccf30dd63dd073ac4cdeec30877bc8c22dee7584aacd0f2f2067db3c8aa561b5f717a89fc8d88b7590d22b4f50447bacf629c8ea1a8a9154355d43a2e4646c436d28aa468b8b847d7425caceb04b518c71b08f9283491e4ac6d4e7b6788313a8706f97a2c544da8f1d67f61c9c42a1e4783f9848694f2f3d90f11d91a5e8b438aea1aa721e8dbec3ca3717678951162871b30a1429c8ba492a869e53e254a112f3d8fe611c42471b43e924a9e5869b))
(br 89
(k 8 13 0xeb43c75a1e7bbfc1e61e22cf71e5fe970ce19e0612a678791b51b3c8391643cff41e5a3fc4fc3c87a071741cf222d1712a253494be96c37b93733c33c9f81c5c4ee0675c1c99a462ac61d265e4cd2f8bbdea27f1fe4b879146a55f8a36784b51e5fbac8b99c4a9e48d8f2a8a5cc60e2434d32d0e28b0e245cc334bdc678ba919177bd444365a4589330d1710aab7b9843a92e528c31bd2a793fc9c878254fe51917275f92740c3caa2956790f4bc2c81a3611422e794fa5549878c340d178390f1f68bc6d9e9b11711686a2e28683aac6f3cbfd2e28c8ba6d9e1367924a7a9f4879fe7ba2e854f90d0ff3ddea929846788b1be9249cf7869e51ed3)
(k 8 14 0x53c3d0b26e87b4c678cf12e53c3e8618653cb6160f28f93a544bd365f84da5d2312e52c943697e115412c52e52d164e28b271fcd37b8699b49b8a8f710f2be87d16369b12b292a6ccd518286d1e455a768da5c21636cfa287926e2ad34f84ec3cf70fe792661e61e8da6c47c9c26e3648e4e1fdef514ac5c13669c5c6994528d2acf8d8a72d291afc29cf2cf24648d62156508ab30ca152da5fe4c5235fa2e4e2629f045a94fec32b6b48a2cc43fa95172722e20b337f9054fb4def0d0da43452a2a6d3f82ace2a549d5121e9322e0fe4da951597a2c8690f07f7bd45f695538eb0ab75c9d0b1f6955f88529ca8a8c3392b4bea293894a9d1749da69310749cde8b8871fdf628d270e70b53a559e45ccf116f71ee8b892c1d1767d443fa2e87a6c29e1e67c2c539ee4562e29d1767b4d3f03))))
(br 131
(br 129
(k 7 10 0xa725e4fad49dc9453956978a926c559524dd353e1364f9f431d365589b2a53f312a2a6a76b392c5c55850d3ca5abf434f99e31cd38b93b1a73113fafa96b3928ab037accab4ab3c1e4854d9de9f5a8a48b69513669cc54f1d)
(br 80
(k 7 10 0x1fe97cb51d2371718f6508725a8ba127f598849872d778849fca4c752d63a946186f424c37f84cd567f2a49b09b63d7cd38bc541214da7d8e2cc2a49b4fb1c3798eef9993f216c718f1513f4dd496399f1b8b84b521759eeef10ea909b3bd0647b1d8705)
(br 66
(k 8 13 0x8f2661371b6789769c5c4168633d1e1473f4cc9b9371b8ba7c478479cc698fa9b67bbc7fa168b88dc5cff2430b929250ef92bac255df1b11d77c245aa3a23b5d92c9e762ac34c6347bfc4da7d0b04fa163ae5f7122826a3d023fc7fa166f19eb54abbc8ea5e85c865a069aae5aff1de69c148dc5c4fa2e34d279492797a5a34c9b1c60a1bc9f1ecab8ead692b312f829234bc3d93f0519f1d5a91b8b90524b2313717027e52b59e859cf64b0bab87d27c4f84dad47d3dcbc5ab3c67ae24860a25c9b1369f5ac2e5ac7)
(k 8 13 0x47a1250c2d8d6a98ac5c84a2e12b098e9274264a1bd0930c3f953178aacc46d0952884acc47a9e3a29c84a3c84ace4aef2162a49287f2a60a9f9084092a6f23b0912a828ff42e4b2106f7f9874959831a861ed1ea721675b0c3fd0b2767fcccc33793b84acdde11ec314f1d0a730c7d3dcbc6187d29c47b0cf7231870b6388f2166188f67aa44b8156b5a4cbd1e52c8f26d9eb30699f59e2169510b549f41a52a8f5383ea9d8630c5a9254db3d66ef09b4a444c759e0fa9b14e5aa122d64ea79ec1d536c391847936cf11e759ec4db0e5e57ccf16a53d2c6196b4385b1cb72d))))
(br 151
(br 119
(br 89
(k 6 11 0x10d1d663c6c2b89f7b84d9ed8e26d1b2467d0a55090a7aa2d0f3311d938758f71d7bb0c26c8f24cea49c8e99e7631cf78282dc9d1b67ad485a669391d7591d81c94938a2d063616def17)
(k 8 13 0x7b1ee8dca440e427d1177ba368f0e64586d858399b4de2d46d4986d5cc7b9175f3dcfc3d87b3f88bced1b39926296b4c3606a50fe21c8f2d9273dc5ac6d267ac8c3f8e62d93f1fc9fa2d2624c39a96064cd1729a91a7e939d68b50afc9190e8b9174592d2952393845c5d1d08b52c35ee1ef2d48427d2133c2c23d431d75b0c29536214f52851637886c944d9f4509d614b2d286468b43885a24a507d4391eeb3d49191d10f057588b52a858611d429ea8b14d81a9c4fe5a818539370b7a9f492905349ea8f12734a070d3db1c1a54e5a84b5265b1ec50a1a3e98e9b9389309316e1a8b8853e9cc4d87b53b1c11e7311e5b49ad63624c3390e63c94b50fa16c8386a9e0623a8f0812a64a7d13e49ad5d6cf))
(br 84
(k 8 13 0x9390eb30f645cfb3ad2624d1e45cfb4390d45c86a2e7f61bdc8d89b879ee75a7c46d0b27f4b07b9f8ff45e2b3b3493f13e48d0f3da3d317a89f1ee0621a710f7989d47b2966d49a9c21d6627cc321dd621a59cb503166f5b08c31427b236819d69f2363d5d681a1c8642c59916c31429f0a13d64687a5afc939d645e3652c5b96887508539ec9f24a878189291b5a9f7610675a9f646c5b3ed4f4b498eb1f6b324a7d94f5324a7d94f3f10f46d27174db3c43d1b3d853b3e161278da167b11ecf2d89f21c3d93e43b3e06040acd36c322e870da75a7c87894ad525859edea1fc830eb33d3e4150e7d13e43c5c4150643b0d42c7)
(br 133
(k 8 13 0x3ac9589299e0630d2590c3c1ea5d8d898bd61e49457d574581c5c9187324d2d3d67e1267ac3d3e22ef545898a7c86a5445cab989ea869b606a711729e8a29e1a1fca340c3f94717408518fe29e070d4a90322ea33ad3e0f593c5d0d25a509eb3f21a1b449cdb4598c0c948a19fc8424aab81bad160f6a308e8b0c349541939455462e7f21a24f4181a426759afc29e8a5061a25a81a2ea326d020a781c34fb4a82b9cc8b8b5939fc5192a6759921435370e61ce06a721e1ce3681c5d3ecf28a9e9219285714e6918692c849194a0fa9b67867a9cd30d96893936b324aa2cc4eb12a5193e12a7353b3e060f69b13f5048e11d3e1167d27e474da0445849d1741519294c53e6d17e49cde957a882a421166da2c5c24e8b36b0d42c7)
(br 77
(k 7 12 0x534ab1868721a49643051562f94a40c732066759c5c3d5034f88b21b15116a58ba9c87a4e9f8fb4a853c3ceb4f8fb5983cc3ca8c6e2ecf115294b36187d678528ab985d69f10f46d6a3e9eccf19f17428869f4328fa454eb30a7ccf1666787352c5c59a2a52b0d422054933c1756643d9f177a81fc73529d69f1ee06c7)
(br 147
(k 8 13 0x869fc3d8fb49956a710e23a85558fb49afc7aa3a86b3c498bf33d462fc8a9ee7faaccf19f030cf55c5cfe810a78189fa06a7146cf86828e1abf0a386b3c9d8931ee1a7da9caa45c498c32dc34fb3fa5486852c340f68a8a152c34feab7b8933d44c4a555c0d4e1430d40c509ea2250b175fa2c9d95628ceb3ec7aa2d0e45d333ec8f1d6a59f63d55645d0a7f7b8519164721c6708b11693238ce22d0e550ab8b9fd7e45c558f61fd26b567acc4588bc6ceb22e75a468b438eb678eb28586149434ab1b087919062397e47bacf6c7)
(k 8 11 0x5261eb311759bdc9f90f3de568b87ba4d161171781a9c19e1e758498734aa9c7da1c3ee3a6781b3c3ad0e0de8b8bb1c61a6e21a59a1dfe1667d3ed376790f40d4e16c6f0f599a1e33c67a7e06ab8b90322ec316a2974961a2eb37b85b10e61a2c819eceb6387dc84b31253eca743c0c81b3c3e8cf4790521ccf5088733e06c71058a89dcac63967491667d8b33ed57038ebdc2d8f5459f64cc33e9e3d51533cb34fc0c2068536966f755c5ea27f))))))
(br 141
(br 103
(br 129
(k 7 10 0x57cd318e1f54eef25b2709329da616cbba1aa72bec77784a895539ec870d31ec6f5aa4c1b495a0a8e4f1d18e93927518c74f8c727ca19b486a554f0b085a254624aa90e6d34f9272a4aeb4d262828ea4df717)
(br 73
(k 7 11 0x3ec77a9c928675989fb4e1a2d5df410a951cce1f52e1f54e9f127598d34f8368c27b16a8154873514928a9a296d21141a29b5df2916629c9b548b513654c9454a9d3f052ea1a74d3684da135709b1363734eaf7527656d0d294bda4e69c56126d13749a0869a77091a68514939a6d3f17117429a65991719ca326c75947270ce53a2ed34a89722e852c221509bd9b48bc84eb06f4488f42ad5df1d)
(k 8 12 0x26c4790b4daa44764eb307b549234764e85b1c1f52e1f5362d51eef0efa092312e93c2e4a27c85aa449cf6c721623e3aef53829d2a54cfc8690d6993f85a7c9fa1292acc438674f91e16c4352a479cd4e14e4864a849cc86a4a11e958e9ed2eef1461cd3e1f4549ad2e48ca947c5e76690d342d3e2175721c47536859a7372162d63b275983da468ec9c3ea4682a3a9b2ae9089f5ac2d8e25c69ac50b057699369f23b3b24e27d360ae9f69d262e0738ba7c4d86d4f9f44b44b98f5f8ea2e8f2168b87b34e3ab377a144750b63854a174509b5489fa6d8f053e8ef295158484db1df62048506f42a8c27d0a9b04db1c9f42a5c4da3e2ea1)))
(br 139
(br 79
(k 8 11 0x10a614f482a2a9e9a482a2aa28b326ca28aed3428ef12aa290ad326d2749152698d3588a5456121667d4d93d137151524dc143e8e636d1542565314f4afd1469d350542d5c2252a1f68a414a50e66992f455090b2950a0b3294e64bbbca928a8a9495161ad334cec9294594a622625f2cd3629cb3778791f4a2a0aa69b49754bd4505318e8a0cc4b3929371675fa286f22a5994b371675f4d83ccdd311b552495454c417cb35ad05a703)
(k 8 16 0x631bc34a8a930a0abe85c3d2e2a51e16229ab14b98c5892e9306f428d2d310e2954249d05deb30de48dde2a51e42c16d16b17a8871123ed2a6f81851a54779b4a912a5492e3694a2b869a54ef212a934d0477a061f7152948f4fd2b1d10d9f8a998c2c1f4714590536ac526a72462a49b8791e097273786910ea91161435f3791f2723a9b31882a6ef543c29dea6f85b1c0d6c754893285de13b519bc51a4c2954259bbe3a146284f5459bc5193f4592e9385afc8790f53887bd58e4ec9b47845bd57ec3))
(br 133
(k 8 12 0x7acfd52a70a194a0a2caaca8b0590a7c50941598a79089d9427b27e9327e6f8682cccf3b045d143696652a8cdf2781afc94a6e2af3b4b8975f86d073349432bf1d4f4afc35267acfc7ac8d4eef1038ea62095aea2c1bc9f5a9ec98a9e5a214f50f7039287acfc25dd64dbbc9f875cb5de14e6f93d7cc61633addf2d17f0313f98bd4a289b22c5a9ec98a9c4c4b625cd34196d7cea43c4dbbc515427acfe520f55acfe0ac7)
(k 8 12 0xc30eb59cec5f96661bdc49c93a8586c717e514b54b8952be6d2d54e0a534a9c9b99c5396af72124aa8a5aa5ceb4f84968a75acc52a9d0eef17e9d8a7142c71ea509269daa490b4d3e18e9b1ee5f89f63aa587050b31669b1094389f6184fa4cf553aa448529414ce1369f53b4e1e0dab314249d0e20c59a1c8b6193ea95f834c9c4d843c74a796b2d93a1449d0e20aa94fa858e2cc4b9ea42942bf12753e5ac70c74a8951b48e98f2d349eaa708b5f90f12b210ae8ead54e930ce34c634b9ee2546d12d39a76693d54e9f166242b310a50b1d162154107b5065ac73e92523a9512a90895969a493292f553a1ddf23))))
(br 161
(br 99
(br 133
(k 8 12 0x12114a23aeba2a84449363bd0f3d898a9ca3379294c4eb4f9294351d16387c959f030cf45e6221f170989e61e84d7c8793775b3e4a27c9b13eb1a7f091de26e7ef194bd41cc759ad3e22ca737887ad5253d93f14e2f90f4d9863bdd75f3181fcfc75bbc518e70f07e25ceb77a1e6308b77a1ec327e6f24629c39a5c3da6e1f5f3a89f08b61bbc84cfe5243c5392f6326c92bac5387bb193675d7c2554e13e855ac759f2d)
(k 8 13 0x24f0303ae5acf939f633e071d0b58e87b26c7796b1d21e3bce6a79714a64e758790fea54a58643c3da3a25586ef4396c29e939ed4e24e7b848eb10f27619a65a1f71d10986a947d98622d3e67c55432302c64aa298ccf27eae49d1d0da8e90986a94958ca21ea52eaaf45149aca8223d8622c3fa6d3e4dd5f8ec554206f51bec7d8c62953e9b818af8a98799e4f847c3d872b0c65893e16d3761a2c6791543d86454cf4fa6deb17))
(br 103
(k 8 12 0x25e7eff06f26d47172162ac9b8b8abc5d472110d7f9373fc5089f4fd27178a92b23afb06f0e63fa6d2650c5e42d3037acc34c35fe4b43f9465aacc14e92a5cd33dbbe3a2ac9b136970de55a8c95837a4c33a15564db4e2f2704b94f275593629c4a9430d2a443acdfe24c9727c49a9c24e1a90953258292d4ad218584a8da852841a4b12155614242b4d374904092a989ce1658c4f92e79558790f3494dbd62f0f23a3ee424f8a15480c74733c8c92a5ddeeb10e2acd353a4e9092512936890a5a6f4aa9e160f64994625557270a3379f6870794f88924cda27f0b2acd352c5abed2aa78e8499466f43c2548533aac23a674987353bec0da8ea4df624c37a548555b4e2f03)
(br 119
(k 8 12 0x45d169307d4964625a75c75097f9ec43c8ecdcf7a693b414ff4b88b4ee2e22f0512f2d43c8b92d5abde4628f1d0f747c15d69f087918ff2972327f0b23a919237b9a73b34a0627f1d12e52c5c4a5214b67f0b21e1b5632349a9c09721e77278e887c944fad449d2143a2e4625c50a7696c24214a145c9c50a5aeb7f85b34c1427aa1c9358a2e2e22e7f07387a067599c8787fa768524e7a75a5e16b310e3f8b329523117ad88791a2e4e12da6c150b0f652ce6338792dc8e1e45c96c8dee3d47ba7c93a3c7aa0a8ea1dd6c3)
(br 127
(k 8 14 0x1151a692c2428e2e48e1a454d34256727216a4851c252a29c55a5c84a8c55946810ab3f8ab69a7e1a099c24f6a713ec3082cfd4ea306334ca384a5d5210e4bac49390e4352e6f11e4390b21aab4bc25672d0954b845a7cab8b86991675cb52713ef721697087a4e8721ef70ab18eba21c634aa5e5b2b45c75a668bd256685115a490545502116871a68f25e1a548849fceb30c5162ed34f8424fe699ee9f21a969ee2c5162a50d84a1c5890b3791584a5d66a113e49cf79588aa5c559418ac9c87a2af7599273dc8b1eec30678783c9a4b193aae2ef5)
(k 8 12 0x1296988f938b13ed0b26d499fa4c1b6625062a528fb2ae7f0311555c8289b8ad24f59f845a12a11410ff4d3692e2ac8b26e2af59991522b49137570798aceda62830b0ce9b29c5193f454b33f91533aac19d5617d154d844d152545b4e069f0d3558429ea7d0fe39b0d0e2d5091095993eab4b87b2ac5496c1cd2a26d52935389099c3a92155a5c908a996a06a785899a4ab309b49a9c95829ed33f54830ad4a712d3f8cec3a4925284559372d868699b54990a7e0a4ac58a6c39c2c7aaac4252a254b126e06a70d64c6160fef50bf03558529fc428a25999c339662fb4d369f8bc3c13f2b8a89327cc38689da9c1a54e61aa449cfe4247f3d90e1fd86b31095995229c82ad494c25a69f918d329c6f069a54a9539666909769966b115210a81a2d3b69a7c4f84a5eb093fb0e2ef7)))))
(br 129
(k 7 11 0x43d5f14ed3276ef0cf2cdde2ac59b3e4f1d1299b9377789f2cc98967275f887cc54e21e9bca4529675f63887a9ca0a96c712a2cd4a295472767c2c5f89f2f94a34d414fd3b678fa31cbf146359369f0d32e4a34f99e5d13e6788151aae6229452b1c49d1252afc549a6cf7d86f29aa0a3a4ee16bf23acf21611c7919d3626d3b69a7d6717)
(br 122
(k 8 13 0x19e7fcac85b1c8789b2a62b1710f1a675b3d174f9233ac4fa5c4f92e75b3dde09f679d70b638859de9f1d6cf31d0225c3da9c69a1e75a7c85b1d527d02a67b93c2d8e137151530f08b2ec9e2f3121e1edfe3fe5663896a6675c142a60b0f7786393654c544dc3c55a563c677278ba3c2fccf9393f27f052a6506570b878d30634b91e9fc9dfe48c43a0b0f21e06133d1d3b75c2dde26cef09fa058f150ef42cce51c4d92b413c8a0abe9b9fc3c2e83391651a0495a0c9e2eb3)
(br 150
(k 7 12 0xaf8a926eb3436a64868f0f0a78b70d14ed318e33d36a98789729cc723cb3435df2313b8689728d6612e47acda624f2b4ec4ee9b095486992f0d2cc8f4ac4b9a64ccfe7b3adde34cef1d625da693acd0aff14e1f5314f897598eb4344bacdfe4348795f93acd7e0d72b24f0d24eb3678cf1670f19e4dd4755d66eb779271d68790d17f719398c98c144494a4c4b342b3d8f0b)
(k 8 15 0x95bbcfb43c33ddf0518f2308b3addeff24e788cf1274792e459366321c33cd34d91657a98c733cef34d6221e69a6d3f1713e3bc9f67927638c722e9f33c93d7d670b0eb678eb77867bbd0b9390b2473f0a9918eb77a166714e549474f92377b4e1e43c1a69f2a4ef87c143ad9e2a4d387c8c599df0b21651a4e1a693d4c9f1670b42845bbc4fb4d620aa4e8b333c3c6793ed34dc5eae93216434b31670b9392724f0b6785394d84aa43aca34a8a728d5225ca359c9c25cfb2cc93a3e420b347c9c82a5e1ad31f64f966857f8679663c52e10259c75472714e4759e484f14fb4e2e25ceb13ed324e49cd30d24e33d2e758a723b2769a3c0f71d9390949d2e759170de3dc9c4f92e49d1e6969acddf3b)))))))))
(br 131
(br 66
(br 89
(br 118
(k 8 12 0x27d373d07b4d9348921e8d89b42cef96c14426464fd0940e3a42cef1decf8dd94408b24fc77cb57b250eb4265248cff96a3a42503a88a8cfc7f8ff45d3f571ff2d0ff4bdd7498c84fc6c3acff9fcb61646c7faec43a5c21e1221ec62edfe9521221ec67fa85de13d4f8f6590f627c871ecb240a5481aae3da86a49499ea849ea4a4f63696af5377511e11b47c5c3ad2eff3191b1d6ff2367598f0b378b123481cbc87a376523687c8d0e43d0323b1b678eb21296c3d0311e4bcfd5671)
(br 146
(k 8 16 0x1728733ca310e37a5c6ba0644a7c1bcab4b8b94d830a6cef07f919fe715283fa947d4f82accf4dae6ba4519e25ec716a7f33cf64bd0e19e7b21d463fc77a1d2e12e47ad5560ce23b03baad53e1de9fd5d032063fddf2d1178d8ab27ccf81d44819df09529649390b3bd275a9273bc9a2ae4fdfe9724e85a8c308fe67a6d724ed031038ba175724e848ab9fbfce28112f51d577fa1693c847fa1645c9f42eae27f174be062a30388891a5e7fd44d30eb7fbbd0bb289fc0e3a3fcab2228ba16698eb7f9bc8e8bb97a1ce20ef9dd9437c2cb2c44576771d93a548186f5189f7591b23654d0b69dd44bd0b48c9f3fcb49225aa527e979de34d0f67a6ca30ef96a369f3084fbbc6b8632ad1e0ff5f4fcfca993e97a1643ceb7790b9399ca588f228a5b3ec6d3b490b49e42bd)
(br 90
(k 8 13 0x24e69aaccf45c3f91e6793e7fa16bd2373b07fcfd1b49cb29d83fb3c3fa329fab89b34d27a4ca4699fe34cf746d279191b49d2185d9446a7693877a7e461de9f24690d95fe24f230bb3addeff978a327d7509723475379c49fc9c9f9de90d9425e7f2985cb42ad2e4d9510de67cb437a8c3f9d6ab0fe9b9792927f31484678d337cb61635ca527e8798e9b3d80ce9b5d8fe7d07fbbe5a908ef26e924d4fc141669246c8da4ebd13e67957492e43799e559c67a1ec4d89b3fa7c40d4acf1a625d36ab0f637a26aa1032bf3f3d964558f6144df2705b11e4b379c52b1d)
(k 7 12 0x2367b9ecd34ec69af4a89a64eddf2d13e9789f4be5b112464465aff0d3559217f8a8aab193be5e445193bd3e1ec9726c7baac3fd3b77a425ea7cfb050bd34e3614669c6caf95f5e9a7038e9211a71b82c5c24f654edfe8b9231659393b77a42ff9692349c679df3b1fe4f99e558979d89db3c9f819b427e81cec9e1a77b4eea67f1fe67a8c40d6593c863b09))))
(br 85
(k 7 11 0x48c9b25b0b142858eb4d899c1475a6d1e9f13b3c426e93219f83f9943fbfe6669c5c284fe24ea12549691d4a52ad367850c643acce554b53fa6d3f03117698957b84bd366709b9693a9fbac8cbdc7fa1e4767ed36b8f721695082a3a929867e16430cfcfe16430c0c4fe1628896964969f4c2eb33a6d3e43d270c64fcb443d368c91d93cfc99a4ef727e24b0f08b3323b27a9b4d1ebd)
(br 93
(k 8 12 0xfec7133494ed77cbc81a1c4cd4f4ed2e3f88da128f43c5c25cc628446a3c958b88ba3d7a23a829655353b96a843d8a131a5c50884a84968f77bfca1896d7d124b509545425445ed7c8b9da651da57e2ea14682996a769644b95f289f489212769098ba84485094ce469d92346d1a8f8c8f73ac8daaf1711eff20aaf9ee47cedde43c82c8487896aa2edafc0c96a7ebd2125acec9fa128da6f17236968ed17ab5a49098b90590c8d369f)
(k 8 12 0x3b51250bbc85a06a3212416424861677a7c7fa168b877a2ecf4d91751ae412ad74d9175184ac5c4ac0d9e3bc8f106468fe859034db5d3eb5081c5c4bd0f1fcf6b56b90f34d9e0f70346c1ec8ba6e0620c85a96afa6dd67bb5d3e11b8b94334d2a47b3d46bd2468b8a36788bc853e1429f8590b45c8ba16a322e9b5c885a2e67a6c8b92712d76a6d9e33e16a311b8c8898588d912ed19e46c2bcb4a24b51b449f42bf059f90b24a3ed7e36614da7d7a33c27e7b85a5c3f89585a7c4bcef9685e9d67e43c7f35c526375f27f0b12d5260b2f3d833a5b3146d0522e829e482a3a969448ea362524fd3392a43575260a614fa6d6ac7))))
(br 56
(br 94
(br 81
(k 7 9 0x3ac69acc85b1c9390b33917698ed45e36cf0ff42e5a8d84aa86264bd173fd762345dbfc879ec469070b9fa9c7f869d4d3f9291b8b89fa5b3b2ec8bc6d4e3c50f4b51b768a5976ff296699178db3c8b882cfd2d979278eaad6a8f)
(k 8 14 0xa708b9a7154b5232953620aa1117494c2a512d25ad3919ee955987ba847ba94768fa8f5585599c4d8a13d87b2ad1e10b599854b2d2163d8a155cfc4152312377cecf629556f7539fc1fd2a11eff45d42255560fe4398443c5d4a10f3b0f7818a1c0d3f1eeef3d9034fd572f095a4c8d1714b77a7e4fe2aff53aec1fe5b478308feb318e8f52881ced1b42c9da3685a0c77a7ebb12d3dc5dcfe5e2cc98b1e4631e167b538670b63f90f49cce41493c75ee54d1d69a3d5635cc724e7f236699bc27aa4cbd8e4b485cfcd33f9ec4b4fe43c8f4fcce23da6ab4dad44388aa0d4e1ec48cf6c715382a2e43dda22f2f1a67bd4d6aab4789f9a6ab1a6cf1a67688db3e0a919eca68ce4167e14f0331e5b2f098a7ac78d85acf52575c2d36a9))
(br 129
(k 7 11 0x494f73facc2cd2a4db1c1f8ea20d379da9caf876acdde14e2964a76acc21ea52554e76aee5e87052a84fe294b5284979433b51d3c8598b71d5aa554eab09592852a4a4aaccab12ab58e852d6b3112a5593b54c95dacf0b58e88d57c55cde2a12ab310e37a8c2d976a70b537a6c4aaae4b17)
(br 99
(k 7 12 0x11999b0c26e0b2f09b0a926e0a7b978bb14a9b0a72cd2a1d552528a524e95349ee461de9f8a51de9fad6be970755aa6c5a8a730cea9585cb442d1730c3da6c20b33494f68f54845cfe9b1ee8f52842d4e7b1bccf45c8bb0d2b11091d3517618cf213172172d528a9a5f178a88dc5c8aa36cf42c46c77cb50646d2d47b0e0aa1)
(br 119
(k 8 12 0x61aa46193611aff4b8c312e4ed761bdd6ff4aacc0b2ff42d6a5494f25e7f87b1be768f17661d0c919867f88d1ecc39dacd2aa71865d94914a5911d50d76952a44a9523fd772d53814e5b4a9cc75aa47f11d4aa0a3c50992a5c5482daa429cb6730eb7fa16974a8731fd4b2d599a45d893c745a8ff4750b4acb54e21e30d521fd4a30d6a9b14a33d6a5490b1ef3bc291d19692a7988c32ed1e7717643cc32ee9a0f73f9d6b322e9d986bb8e87f276858634fd0ba1a9cc31097faee5a424849ee7f3ac538fe5d9872d52875acc878877bb0e0aa1)
(k 8 13 0x53bfc53c2c5a9da41458bfc3f96b2f42e5a16285a0ab53b43e9a67641542ab0eb7f8529fd561463fa9e162332d0ab53c551d11e4b9561ecab54c967614a4756aab097559d6ff14e5ac2c416328e8ab8a8528975aaae4b3b3b885839c6497a1e85cb5da29e3a951561bd097fc55055091548c1a66f8abfc23d463f92f0511d828cf3fcab8a875067c8e36a59e92d25a8abfc87a4e7bc441569d96ebb1d4aa9c23d4a1d6ff1ef111d71d4a88721e7fa5c8f82b0c27eeb43e0a43d234749792f7fa3a91cb52aed28e23e461d6ab9788a9334be330515667c74eeb5a4acc234518fea55984fd6655a5c4b8b32ac9747aec558dea34a84fd571519f1b548bb15623d771512e4fd465d93f495e2152a511e9523ab584cecee23a9541412e3fcf49dc752b0913627ea334d564dd5f5dc55422ac4692abb15246b4e2317)))))
(br 81
(br 136
(k 6 9 0xbd31c52a7c54c9f5ea06639bc4f89d34d1e2558e2748d256072510f456a61b48d11e752556642d8e2ec7b1254389537cec4ab3e06a705092b5112a9b13655aa48d2a646b4e2b17)
(br 146
(k 7 12 0x2a60b470ab9fbfc2a60a5584d9530590cbc63c2c49d02348a727c34aad524551b8bcec55a764ec9f16654a1cab9791926ca923254a7c599bcab8b84a553314bc4491a4092a255533b67c0c0cf8da341bd1a6390e2359e9b19e33d361ee16698fe2430b34cd695aa833d368105953a3662234348811a59e4fa55662543fd172ca344691b2ad523fda669055cbccf3fe4e296cf54a051ebd)
(br 166
(k 8 12 0x31c9f0d3156a98a8a9156d390bfc819212a303153059788da76b331c4695226d2abd15546a53036789dcfc2aaf4a917a54977217fa9c33d3b14a4ac0e3a2a42ed2b217fc2418e5e865256072f11b5eb3d3619e1ff2933cf655a555212d7f99e43c44cb65e4fa5632ed0a122abd40d3627d762a4d38d8509214557a81a6ea6236bd2a4849d41be061bc9f84a542a636788a925612a541417a4a9bd3623d3f26ebb2f51a27d53159d903036c5484995427f2765e90527f155092aa906f4ab4d5717)
(br 46
(k 8 12 0x528bd11b215abfc5998e2f5215ac2c204c78da0627d0331e125394a117409dc46c0d6b1d18e2ae064657a2a4bd3a8549dc4091b032f56aed276558a16789daa499acc6996a1554ebd7f83ba0650d449d8895d95640d1a2cc77204bd4d89b4ec50aad5269d562f150895998e2cca93491710244accc70caa93b84393685accc7117558f64855345d0ea95089d13a50a0c69a32529422aaa154a1c6389b67a044851b8c9362ad5269a3d7b05)
(k 8 13 0x810eaa925467a16c720a5598e25482c6c69c562ea11a68da5e34e7e2d64e3fc93c2d1d10f9fcbd179e832a84998ea5aa045396a76a565228e12a4d9ee5e256173f96af48b850d2b297685ea1c43a74811194f99e55a563b0310b21655bfd2a3fca5a76cf598cf42d8e42c255da2554f2f0ed425673b348b513e952127696a4a8ff93a166993b16a85cb494a5aed548d4ee04ab3e762869594bb42ae1233d4e27cab15546b3d6b1d81897a764fcb47fa168287f87b8ea174f4aa9c25b0b4652aed15623469a3dfe23a8d4f91b2cc8312d9da368f1a69567ad57b61)))))
(br 71
(br 136
(k 6 10 0x1d4a9234a51ee3c8de9503dea6a73f93a2a6a75083de0a7d29d52bd12598899d260a43d274cd259189b10599a4aa94f9276786314a9b61b1c549362357626d8f17)
(br 94
(br 146
(k 7 11 0x31d1b156d30979ff27b498e4be421f48d224815a99c1ed4e558a726c40aacce276ff48c678693d9572f968ab699fc1ed4e1ec9f638ef26c7fa2e8d5d9a69d09f43cce0f6a733cab3f8ab6980ce9b3ea7c67a5e919ed8ea9)
(k 8 14 0x4bd271a63b469ad67e4151da1ca4918b58ea2e1525ac8ee21d49511b54ad6533d0fa1a4754e8951f4fe2042ac9b4f8f6979f4755acb4999a62d65a4c454d562e4c42a56b2d768879a7311122a4fb2d18e224fe4d8c733cab5495333da7218290f46c54ccc43cce8dbb5311fe97a2f152ca16a674f8559fc9b3be5f2dba97448d2d998ff24299a4e7b88d2a637230a93be472d4743fc154e1de54c6dda2248127a25e7d96aa42672349c1ee471b9e91b8e8f719ec734e5a495ad842a475254fa31c255155da34638ff5dbbc3de46559fe7f22aa95389092a8aaec4db1c779531b8b91b1d43fa55db4d))
(br 80
(k 7 13 0x31ca93bcdb051056385d98705779526512d77a2e950bb8b8bb7798e548ef25ac752854c5e2a1334862e63a6c3fd1721ec35dbbc7598ea9829748d8ef31ca9848919fe8baecab908a931c55952afc5e2a2a499a42639de13ec75497431e324fdde46c3ad573f549b46386d778c7548d42ee2e4658e43dde4fcc729d5265828ef06d61b1d4a246778ef7f876bbd3e8baec42552ab08baed1a21ebb77b0d2b4d)
(br 150
(k 8 12 0x87a7c698fe21e7d829da2c52f5aaac528694a8895a846952352569a1a45296a54934469363fa24ba2769f1d6ff1522a47f34d6aab0bb1a6eb7f8632347f2a67634c7f20aa9559a67eb306995255cce4a0ab16c559fe773eaa60a1ec4cd477fa5eb31523fd2f2e8549a705929dd6a0975996a0d2ff5da347f99e7f2467fa3ad31fe97aa52b210752041dd53053d8a91526927e464a46326d862d4a967b1c1fe4fcec4f8f705186276697f93e955d84edfe91a5e34c944ee460f3257f92f48d3b5347fa472534a55661da849ec2767b3ec146793e3d87b9dc955213b3ace63acfeb3034bace6c352861c14538de4f9873b296476369db3d6aef)
(k 8 12 0xab87bb45ac743bcd35ac14559fe2ee2e2a5da61d342ae0a0ff1fe66ab22abb8b9861d505769330f2ed09b050f749eaa32c756a5d162558955d84b98c4b9152557675a347f5988bcf505212266ab8bc543ad568bc95521523a9274a91b4254b3d17659893a554f1d27e2a49d938957885dbfe1325778b345c77917455530514a234815ac7441632426523be3b6104b977098b82ad2b098e855aec3fd2e52acc8baa62b4d07f3ad561d63fa343f91ab52943ad56a9599158b8bb77c94ef3b)))))
(br 136
(k 7 11 0x12724eb1c3c87b0c82a2a3dd2b330c249cb1c3c82bdd4e22a92c9ceb2c629d3b0f34c4f9664154ef7a9af42e52e194a54d8aeae53a2f4b3494a9aba59a9c2a652c34ab1c4d93e26c6383f9bd3e950a7cb53f159981654a33d474ed2b2d2a24b44a95686276a998c554e4c4a9a9eab33ca8cbc67a5a4ecee4b03)
(br 146
(k 8 13 0x15f0a734aa4618a724e3ea55762a49559bbc2a6464de162a4698a72cd52ff07d2cd53059f82a469ace9b330b52753628e979f5530509fa3c2e4229442d8ea925e29c959daec4a84ed4e8d1fe1fe76952dacddf2d1a613f63a6cd30ef5393ebb308a727c90aa69fa6c3bd4e4faecce49c53d8c5c92342d3b4492b2d27626d312ce5f3f136d33f89b10b639ac4f92742cef1fd4e4d88125e85a258f3113e4db5d3a0ce7d31c14f0f3ac85a4697b1c91b4cfa9b54af415f55cfe3a1fca924e55a3213eb51ae599febf1d1de2a59eed9d8a92ecab0559388d255dea714e55a6c4d8c733d522edde7d13e08d2f6d2ef2a54e559373129a9f89fda52d57e76a8ace5f03)
(br 166
(br 129
(k 5 8 0x950ab3294a4a89d156a115546c543f98ea51569553c743a8ef19ea912f33d5277ca52aed)
(k 8 13 0x1865d95653a5446843d52a71fd2ab31664154e1435da9c2ee76b34abbc1f53a295121db2f14f77c8d2ac709f295661fd8e0fa9f29c539729d295de20a7d54839accc734c5992e539236399ea90e64b8bb30eb6ef4a87f2a44b60a2cc3f92ea752891bdd1b4252aef9d9a45484d84f9f553052564233d8e07d4d9875b3ac61aedde166ff0ab7b92e63976a7133b18ef2565a2a5eec30a975a1eeda48a90eb8ebbe767710f1531b34c29d09528a74262a82cfd6626661c54599565d91b2ed4e54887a9c54a5d86950fe4d9861f4a730d530590884aec67887a9c6f425664bd763ac91c3d869518684a9430d767592d87c15dea10c7918ef1de7f1de9f136c79989098e8d9ef1d1768789f3be363bdee1df4f2369b63c8d4e46c4d9d443dde3fa55dabd))
(br 46
(k 8 13 0xfe63c2c4f92e1f5234dad477a1691a944c56a40cbd1425ec66aa2a425d0246ad65aed206638c718ec34254a10277137035ac74638b5598aaa9cb5818a92cdff1509098e9d18ea52a4d22cc52bbc3acd34daa44d93ac73b87d294485529b14e9d09f29c9b30a257a2cc96aa4475197ba1e43e5aef0a75485dbbd872150c14aa884d56521df3b40e3a2f4589520fe9b0fea75ed54638619ddde5ea942cc972d8ff1372f2073b3b89b5ead65a2cc14eef172c72ce5a6921e9f8c70a7a1bbe5a136b5909dc4a6361367d968a790af60b610c73bca9829277684ba9c4d88926e92b32460ea82d265e0973bcfe1626d9ec70ea4e9522ed4aef969052a4266c33ad0f82bbd4226c87a36a71de3f89b54ccc9fa673145433c4dd1e0a97853bbca7b1e4631c4dad6172d0a94f8671fd365547d96bb57a06d5396b1d09b5abb60775)
(br 176
(k 8 15 0x5ea9c30d361f54f2d14e59881bb431e5e7d5489b0b2a75ed5413e7d5c85ccb53a5ec142cc9f136c79689fa9c9f13f6b9053ea6d7a23429d1aed47606b508daf427cefaac0e5216a46ddabd9e849d6abd25e2ad5fa195f554d79dc0e3a156ed19eb50ef2da9c27c85a9e7e8184dcbd2342d8e7d0c354867c0d5631c9f33d6a6b1564fd035ab5c49e5e91a167f92740e76b396a541df03948b50a517659a55df3b0ef999da2356abd9e9270939d69577cec93a36254895aaf449c93ced4e2be69a549f5ac0e3a2f4a9123998bb43cc74cc4695277d3d4e484c7166ef619230c7a18ef9dc76122ccc71668d42c818cf63aa47f92fa7a76ef76a544cd663ad0b9f90f186eb77891a548963a94144bd34ca94a8a7448a92cd032f4cf46ad65a087bbd4e891de970ee96a7c44af60a35)
(k 7 12 0x9b1fe85a9c4d92ab305a94f0b4b8a925eb54d9054e92342d2933d2ac7172415522e442cb6a72cd2aef1da82855c155210f46d0994a5a30e3a9521e96c15dea10a94f8a74e869ad47f0bb2adda5a8476869ebbd4e43216778a73fb1d2a0faa713e4f6473327e48d2f9ea5a4aad536bd12a254276aa4aa9c4d8ab33d2ab58e84ac7449c4fbbca94aca5db03))))))))))
(br 136
(br 81
(br 139
(k 8 14 0x284a52349b2f49524aa909bad88d2cdf66703f91a8f26d4a9d1ae598856793ed306d33cca4a84da953a2fccf27d161666794f1af5152dd64b030d3368b3468ea528a508f54916cf3284bd3d2a1b433aa2970bab306d5092a22d62cf7a85ea14950d2a50b35d8852551e22d4a5792a1b2725e3ed1e34e1e31ca525c93afd262c52726c2fe8a7aa34d337859254f551447aa4d34f822d4aa934d0d1366988b54d14548a95265697c159f1b0d32b8651769209321cae555e822cde7f34cda1fc8d8a0a3ea2711515ea6d4a13e5911e26e5e4faf53a2a2939bc45aac978d21bc69a89cca8a7d2a16445a364f9a6b314e3ed1ebd0594388daccbd3786f4faed1a2547f93e871fe22cd22ac8b978d729d1a4fdac26c43a892f33cbf27e3645a94938ab3ecce3ee3645a3d5315)
(br 103
(k 7 12 0x4790d52acc46ce23d542bd18e818b393a544ad035e84390ab30c2bd40d0d5288f08723cae715484ba4f2b40cc718e819bd2b2518e1a6b31061c50e1c4f685af54210e479c421ce25522a4ae0a6d12b18f1b4799443926755488f24e81903434d27b4aa9c3ae165245594b2b2170d93817a58dad362546554d248ca4e49d532b24e54c363610e42ca953cbd4709552c9e068b)
(k 8 14 0x9d8b38c9531b42c98a762cca585c0c818eb1fd7a3ae323ac4c54f1b1d6ab11a45a7d520a7a796652c0ceb85cbc8690d14abd499032a437acc92af43a8759894b0d8584aa1a5e9bc75a2d572708f939275f9532a53e0851d6624954b278589d46ca0a4b27085afc9b81a36a50878187b21e36b30a926e071597b1c2a23d93f1b9784fc6cfb63927868bf05fa34a9309169f81b5c53a0646d8e31c871525e9662cc931ed8e610bb939bc5ebec639695e86d1ed522f62a21d66a7978bd1a6a955854d4c4788d599842cceb8c9a66f4f831ca92cc95948c71857b2518efb0328eb3194a9e170f24e1d72745893d949f698eb1a699a4f1511e22b3311e59c94ba454eba78eb45459ccc8b4fd4d7a1f6a52cc97166a7167270b3309f649d16eb95852c9e1aff)))
(br 71
(br 94
(k 8 14 0x27ca527414b337b8ff87a4e63063a2f1b13f0f4293a9b1ee5594e4e9fc5387f59887c94f514e4fc55768d092a153e27d3ad32361172724e67c6c33c3c1b90af74a88b11d7b83ea3af759a15560e70f19e3db1c464e63f92433a354e49c93a5ac743c2a3173988563c6c45cda45d0af7529c4878a714e829b646679418a8f733ca5116879eef50f745cd715b481b436bde0b232367ba941fc8b93a36cf0b2388fe164da2461fe5e939b58f15a8a8422e63b3e4e15c639ee1e31c4ea5b0f1494fbdc1ee1f31236cf82831e3634e1f311178d8d38781b47d3dd75171560b3493dccdef237a8f727c18b1c6d0c73ddf671528a711b639563dd1b539417d9b433cc749887a66d73dcc72367b98f1754c7b7d91615c7b11b31d2631cf6450f65d539c62aa9)
(br 99
(k 8 13 0x6199e3fa9c4cd2f49437d8ceb1863a90d8b91b67c9ce2b30c61a4fe26d769d0978d9f625c4fbad7e4151727c389bd76a106922e5922e712a29e87b2ca92618c9173f8690c64d9643f8eb24697a2ef746cda494fb45d0a715984dc1428a618c9370f2532713a49d168dc5d86a51aea48f786a325143cd744e91633cf30d93ac43ac9b9790f3d8eb46d0f3dc8aa46d74f92704e9ee670f928cf4ad1b1ee8d9ed4e21ccf7d89293b0f45424c8a1e53e9b1ee54c6921e2afb46e2ea9)
(br 139
(k 8 13 0x254a9274549368b0da4e89f4687f2c61fc6da8a352abb166619365589b1514a9521d562ab4b848ea258acc25cb392a55764943ada5311524a90ab32944ae82cf05ed2a6fa0c552345c9c1667158871529153d47a97eafa7d1a2ec49c4fd7e8ab3378a96bc6c46c36aed1a2acbb2953626c26cce13e9b3cac42ed3e3d6368d598ab46c3fa742ace22cd1a794a8b3162ab26c2c5562cc97962abb199c5fa751b54c3c4589713ea55f836a7d762c4a524e9512e529274be2aa9559053d48d0fb388b2a52ee93a547aac42adea82a156607316d4abf12a2b6978caac4b88d36aecdef7)
(k 8 13 0xeb33c4598667c9c8a91534e6614e619e4529ea4a90a8b34e4eff152294858d8a91ea8d1f685156953c8a7235a70f07aa9d1a414f5548ab3ed2af70469a7337f85d8a52551669bfc255feeb9392f1eb4719c469e4d3879bc186977f8eb14a598c375bfc45b3e4e17653a34d31a6b313a2acf2951052acf24e9a6a98784bbfc4694a4292a1569733d5230c54bfccf75c9c1575d25d0a6989d17653a34d34f89729d270c69d1e52a2ccab0b229d632d274d354c3e4b2b16633c69b5e362a4a535c5994545b3c598a2a2d9e4b42acc3b4a2d4a22d2d08b52da64a2a4b369bfe4e2ec7facc4592a22d4a29567270bf2d2ab1568b3ed4a1561f5673382aa459b4def0d))))
(br 61
(br 99
(br 84
(k 7 10 0x7dacc9f25c2a9ea1854a3ecea9b0f746c3fa749353893c3446e1aa730cfb4d9945f885a36a74b8c31033dc6e8790346d9ea74990343c4365f3326233e1aa725e21d0587b0c67a1efb4d9c443e524389792791a167521649e4729538877d8a1c3c53d2f43ed68725e1ae1f296189716387a36a725629f378dbed9e95)
(k 8 12 0x2fc9b1034dae45c9264f92719f0b127678cf4b9d54eb110526282af54e1d7452475d22a35a627daf5729d0fb8ca16458fe24e85cbc9f25cb221a6d1bd0f21e97388389fc21ce32f07143c3d660d2164c224c9738c648dc9c5ec2d7e25e59ccc87beca725e87b0d36a50a72c89f33cc3359f625e91986a517a4a4bd9199ea79386f3ecc314361a5e49e4667a9c67a5e4bccfb192f30d2333e4eb33886786f29e5f0325e30e46f721a91c9cfe236cf13aa725e2761ec34d81e64a7dae45ea94929f645acca2aba8196319f458792328b0d93a9e1695))
(br 129
(k 8 11 0x34e8e6f10a19c9d2a4d3a29f4989575dd672514f96a2aa681cd4b2d25b4da389b28b6327496d1c92a5a4ec2e62a7176295151524f8de95559271f63ecff2f27d660ff3b2769f12a5451b1554a50e2a49ca998cbd4ef717a2167f43d4e49c7f14392a830f5993b13185a774f262214eb969a74728a1fc1b8fe7992cdd3ed70d7116b12e53e2aea3a4e8b5488b1171524e2ae9e7da15420d75ea7ca91f649cdeb311615267a38671d68b1be4eab4a90b2a52704ac2ca9978951f6a9a38a916255a2e4f451062a5f7570734ac3d4ecf)
(br 134
(k 7 11 0xb3157548a3d1458945548a926d2b5767859a54a534daf1b061976954b85494b695396616695116a56b84b6d291a54a55f8a7aa45252d45a5425d4e2ccab284a92c5174512a57d532567c9c5d94e1fd661fd1b252a4a624a8bf52ccd524cda62c4b4a54a50c32aed22cca5afd164ef7)
(br 149
(k 7 10 0x619054565f1b236166a2eb1762a57eff097ab85ea84b117ea975b3c4b97661969539662cc3ad2a42cb5154957e14e495529702ca54b33ca2d9f271761e56624c956785e8875498454b0d7e1d6770b3284c23ea1d3e13ea1a545c8ab2ed2a549f4284289652ac34b846acc92aa442d43a7a4e9509754ac54f0f)
(k 8 12 0x34e66ff0c3459a72712f6b8a10daa92141bcfb36a559f1b10a4a95212b2758cf219f6314ef50a7afd16364cc67beda70f01fd165954861c5461bd51a1e4a913e36a1e3f9ae594a845c14f55885092b3307f5092afb42bdc1665590f4d94afb2369388d7ba1e3fa9cb20fe25e8b6b99e2ecb32aca77bd44e2116cf10e10c7f45afc93a368792f7b87f21e7bc14b2a754845ccc2a485678a726c9f6bc6c8a9eb270a126dae4f91b2754f0f0bb828a92857e21566274f507f91c154ef730845c9c0ee8b548a193bac4bd4f7587f3acaebd475c964ed705534dae53c4dc8d4e2742847da7cb4508fad34fc3c5467a2865a25aaec643fd452a25b2734ca9ba8ab0fe9f29c35abaa117e53aa5ea0b27da9c6b8a92f4a4a7cb44397e539673382bdea6bd)))))
(br 139
(k 8 12 0x35c4db1cbf1ae2849b2c58e284ab5fc8c1bc7f5d9560bd97b1d365144bd0e2367149b1c4bce2bd5fa94285fe46ca15f8a126c5d9370f1424dc6d8e2fcbb2ad2a970ab2369b9788b58b3c19eb1ae95f928a9ab75f1fe67b4e8a1ae63d7c6b88d5f99e69d16064bc9791b5f2baa2c9c4695d516c7431567d8adaa6b1cbd3667136d3878469a70f4bc5151abf13669b3e362ac348d358843d151b0f0d29389346afc2ae66ff1054f545439452acff2f7bacc8c8b34d8b36995f46459b4e8a2ec545455d956a114298afca2869d1576b37b8bf2ccd307ba84fe2cda6ab232142a5a189bacda6bb0b3338bd2ad4569a6e1e14abb2fc7aa8ab314a5997a9b050aecb3a2b4e369f)
(br 99
(k 7 11 0xb31666116650c8c419763aca54da7c9792f33c4d9670b9389b254b32f44b89b679675d28659cae1e27c9793eeb136a52be2565eb3166cf81c9426e5e27c1d69f4dcbc4db3e362c44f923aec65ee1d72f2ba194bd8ec8c59962cf9385e8cf93d76168b1ee17a9b85859a548da6d9efb)
(br 129
(k 7 10 0x3ac2af2f2ae69d7e4ab30a55593e2663fcbc9f59bdc24d0b5983ebacb303e9072d9993792af53ed713e10ea124eab1ae9f7592515697bec9f0a8c94e2bd5293b2a24964f2f0bd2564b0b59afc4f9564bc256caa28ab2969f27458d34c43fcac1fe8b2f7d8b12ac5ea9434eae6ba7e4acf)
(k 8 12 0x2ec46ceb7dafc678a1a5e1eab19e2ec559371dd76a1878eb5fa7c4964e24a50ebb277f91b49d9e27cfb095438d34f829a86794bc961e2fccf09593bfc55891a1cab5f8d73de5e0d36bc6d0f28af74f87bd0d271424fb4dff3310f5f869c6d9e24cab7bbee92b30954bc8d598ab25e2acfeb37b90f12a52acc939ee4bdd620b5387aadae3ac42dd6ab12ab31f643d1b3dce2a55f85f96645a9445a6d9e43d1b1d68b1ae7f8ff35dd60a3690d3599861f25069acdfe26c34ceeb38781f4c2b37b8f746ceb1442eab3699d6616bccd3ebd)))))))
(br 81
(br 146
(br 139
(br 120
(k 6 9 0x812946794a9512a52c9c4e88b938f540ea27f08da3d9e205625d8a1a4f1b22d668d0a5818897a84bbd4de162f567a6c33e76d3)
(k 8 12 0x58b3c8727c2fd0a2fd8e29d62930fe4d9a685a3629469a562a2b26942c2562a529661a48167d064ebd089256322244da043493e95a19312ce1617467912ed13f4092b41938a98a90b2a636f50de558a52cccf35cd22fc45b3e16254894f8a95882ad2acf12aa514f4fa2483030d3588a5254bf6384d9f73f24e8b2171b13ed34293f34c698819fc845994a5059f2709b25493a3d9e59c6ca888dd064e69c557a2ec8f2333f1531511e56e7e2544ad1e81a0c9c87a0b1b7a842cab6799c6b8ab67a2ca7a8a53e8216652c2ca99bc6c5391b6797e46dae2fcd77d9573f8195c12a93ae842b3c9b42cd357426c7147ae7515e867d742250233c894ada43fd6a5a54a2d28567af64e17e37956952f655af4468e218ebf2ac6f4a8b340d044f97e5448b6786f2fcab9fc649793b5fbee071d))
(br 127
(k 8 13 0x1094cc5d927235167da17210952a4d3908951094794ea99f8690a993cac938aa8d32734e2b0d2164364e23d090d33f548869dda72141823612b327e84aa423c7790a1a242869a566d399cec42516758cf4ee329382ca14956990533d3b0d21a5ae1a52aab548a925453d0c4ecab33d2a06955a94cf54a3c67a6649caeb39591934ca3c2c33d2a3f8cf549a68f276d725e51e5685882aa446a0a9db4e66b39085d0834fcab33d2b6515269c143887119e5593a1620a679566954a961b2d21e4eda622b3b548b312a548bb4fd670f95bd454d699388d43c45c9c42b4d6621669c850f069969162367655617276793749d0f11d93cac7d96721758469bc0d32734e770d11a08d4f8df37358a1d5c59cdc236aa479772740d4e2a1a69511ab302bcdd2acf1f634e8e2766f34cab3ee4e8f0fb548bb12cfb46a9e7ebd)
(br 133
(k 7 12 0x2cc59a5ca71d6819032f61e40cbd1520caa99494a5ecc45eace6e43486966254a9558eb2cd7b550615ea964ebf21e4252f2070f94822d2a2157ea55eb1c4a9664b8bd112469070343d4e1672b9b84ee1a215662cd535e8852348917e558de9581d54164b381a1aa59384490f1bd2b031124abd44746f59a145390f24f374aaf58ecf)
(k 8 13 0x11d04667ed749e3b031a65e8d7558c726cd313f4382c3c12142b5cc724e362f4ed93849aa42253ed3166969561529f5ebb61f4705ea1a40cbd435271d9391b27efb24e9fc0daf3b17e17a9dc84eb21b271059092786b5df62f4ab2a52707b4db1e0612a54d352927e7d9d659af42f61a31cf64fd2d548a735e870587cbc4a95216b1d5e8a92562567ebd0bd958d317b199fca49f8d378c149d87113f434e32734c164714692b5d25631e7f515ec76362f4d72cc29e86598a96bcfc548b32f4f1a19a7050a94985992ad35eca61e50c8d0ab4ac9c539664aaa44fe861af3f8cca497a7e4fcaba1a322348914b0d14abd17e379569593c7606cf))))
(br 141
(br 103
(br 66
(k 7 12 0x6bacca39af1d1459b93d0b250c76ab1726c13f8e9c56a2f459b5cc77685992a5ec7423e3a9e90fa2aaa8d26e2f431625aa121635d20709166b516abd8e847af5da11a588652f63b558bc9c3b57a21d661374924c5f8bb4c2ab039392e12936d14aaa6f1d4162e4dc5ec5d8f0b)
(br 56
(k 7 11 0x4343c61aa4acc469025492b17076a3c3da9d529315211a23c8da0c5e2a4fd173b42cb3f59c74a0c352a0a99fa2d1721aa4cbca18ed22e332b82a8452a3228685d05191664ac9cde22e8ec9d2fb990ba590b21693c757f031495045296b3d15958c8fa0c562e2d4a18ae78a32957691922f2f25f498288720a8b23c53a2e8d1168b93f5382bd051e952944688d47ad63abd)
(k 8 13 0x40c4391e21c933aaa42a49a810ca20a6d194f641502a10bd3d9022167b538758b8a922ed376a5452a2a1170d21aa4acc539dac79688b2048ba345491aa711d46afc3a94a898188f11e815e9494744da1621d5305508812244085fa2d5244c0c23d5219502bd0a2c5d1d32840c5e2a0ed4090e29cf6a982a86ea5d11a5a8a73488e94eb58184688d47ad57a2cc40a6c699528f2689b0ea82a9c3abb459a06b54490b47429d262c88b29c53c2c9dbb4d28d1da5a8675eb4c5a87b1a5daa90693d91d5a83daa495a7ed3769252b6127e4ad3d4dcf18b9474dd3f27f290a1589214557b17a1859a843a8ca4aaf53608b50c145092aed8c8a12764a89550acc255da2562ebd698651169529e10ea153c144abb4468ea20a815088d24c8f17e8b328734ac5d534d)))
(br 139
(k 8 12 0x126751362f5a61b47554a1c23c69a84da284f54b90b59a043a91d5a843a84898289b1030b2a28d7a93723c0b2b32fd1a6f0d27a95269a7e2a0de9b34c134a143aa45397e13eb3409130bba9749f9126392e5f8a5454529ea5f26269c3c2f5f68f4385097a11f150973f4aa9c5064e85b1c49d1abf3782c67ea70de47b1c17b3185945474a0c564ebf499c4378b14988f4fcd71765ea7c1b5261b4a54fcdebf12e9fa1e166bd4fd0d1a4d92f23d0f14f23d8e9308b5fa7d5214249a9cd727da74d08e91d7dc9c9b20a9ba1f0b638b3166d36b8bd13c9323a2351d37c9c35a6229459bc46d3794f2f4af0b5f8b30974a91259c2c59b4d3e85)
(k 8 11 0x34c5e8856b8a963bb46b8c75e95269c1423e4e6985ec9d7e31e0a9324e16a9f6bcec9d97a54a0a4fc21d53216b83dc143da6d8e2cc42a7c54a42d705497b3f7ab1c7d94e242a4acc9f6b8214f7331ae36966ed63c163217abf14e17b3f76b1e4f2f1665e92e0b37a92624d7b3f5382ce4f034349b90343481ca4bd93a2c2cca58193f7ac241d6065e8a13d50310d3692a9304ad84f6bd9fa9d7e4a48921a84a942fcf649cdeb312743d2f3a8a722c76a157b3110a50929415ea0953da9ced5ecfd8f0b)))
(br 133
(k 8 14 0xeb0675983bacd6a2f5db0f13b59c5c254bd8790d1068b2551217b4721a55414da0df031525ec3e621628927e96ac28d28e43ec29559a9c4e8eb2cc59408fb29ced4a9653d5054345567f2d17a7594a54859408868b30344dd4ba13b5996554893d957b3f40c82a8b1738903484539645ebec7d9da1ea5ec9d16b31663ec82a9e7f0db08878bd9390590bec82905263655ebb4aaa8a8793d5164e2f44f88e6d2c68995e7f1742afca59069b90d5064e40c2b8bd33a5452e4eb35a8a8c1478d5487a06515e2711160bf9393d87a05ea4c60775262a2a7a4860a858b8969544a8b09cc674b566892345ea0c15505b0921297031072d2ea2d4ecf26212b794c4f65993f4b496dac8b6792933d122cd0d103291163d94abd11245b3e8220450902449749e9eaa2a0a7127aa294582a162e24e6d2242fd0b3122e82acddac7)
(br 147
(br 66
(k 6 9 0x2cdff330bd1565ec0e3afb17a908ab6b99eb52ca33e06638127315f91e44c8f67d957aed1f69d88b3ed26295561bc37aed8e2adae4ecab17e55a2d9f17)
(k 8 13 0x33c7692da791d4b56abd1da7d8a92f56b3f23a67c0c2056b171663d94b538cf5a8bb8b8b31edf70d0eb4a94a5a8598aa890bd9fa42b514a3ee7f0d7f84aa9c2f6a69f9660ab3d9646d4593f40d21434aab567d848e9da4365a43445d038ed44768bd7599f2daa92d7a8549668697aff05b2fc6f08147aaeab178a92d25aa510d52d142f5fe2f59eb53d6c23fc8733c67b1c558b53b59f031160de9b1fcb2224a1368cf2ad031711733d36284ab0d131285ea9693345e2a2861abd10d7f850aac29556fb8b8cf76aa6ea5d2063ed7a6b9036793b1f64567655cfc5391d7d88aa3b3f5aaf44ed6a2773f5389dcfdf70d7f85fc0cc720663b3c3d9d69891967af5da33cf513d9da1f15514878de2fd1614a6f5d8a13d4bf11640b3d5621a554c4a57ddd62e71))
(br 140
(k 7 11 0x5998e4add445c9fba84f9ae8527ebd5acf4678ed5067e4fe9af514e33d6a14e63a544daa44d96abd76cb413e1dc877facca92a8d782bac29d525e98e16a2d5ae4eca92f54f3f7fc545a83993f4d2d5da8a8a889f9b69b3b085224eb5f9aefb089b08a13ee9a2ccfb2d48b42bfe0b21)
(br 161
(k 7 12 0x18e53d2cab67c0c0d755cfc2f54f0d8abfc2f62a16aab3ae5a0ce3b9aeb51665e84d9273f54a9e0a13fa28d782c846b8d731ed61ec63b3d365d8cf1dc8735dd72d76c3c7aa428a84d9bc82aac6bbec41557159f89f1764d9bc6baae6620aa2d24236b233d3629a9b2aec6bd09b2aec69fbd61e21f151629308d256a24e8fb9f9bc4db1c1dd769f33c19c9567aae0717)
(k 8 13 0xbf116cf1fe67a9c8a8ed90b5d170b37f9f64fe2e16a52d4eff277178a9157590c196422acfb1f7038bac410f499db3f9592d14f0f3db1c5e9ae1db0f094bb61e7b63903454fb08144c3c6f8b853c3c56e1f1767a6c678a126eb314259aa454bee0a14ebd20a559d67f12b758a735e42fb0a76798f038e8a72429fbfe2a2fd0333c5f99e53af49b13f31e0aa989854c142af5b82d3435df6aa867aacfb26e0a8527682a6e164f52f4509ea8d2ae9daa49b2e93706d9dc14e3150bd828892348598bc410b558e8b3137558a9553d49bc55021523f9646f26ca2a2a7a9c467a154d98c0e2f51)))))))
(br 141
(br 66
(br 103
(br 89
(k 7 12 0x2aeef42c9b12648d0b45c9c6984fb4e2e9391cafa4e7788d3bce629236d144d9df21459293b436d1494a930f69a1c16b2716a8baaeef42c8ba1e5ab4d2a24e7b21d4255c8bb4cabbbd3e6705a8a12dd451a4144f4d85a9ee4e2431d07ba29b616d70ed0f71d77a1612ab523b2545e4e1ec7693d36c7)
(k 8 13 0x3bc7b2be9392345d1d77a168b13e0d66d3addea51265f838b1d1e3ec8798f174d89b2866ba5476a2e639ae8910f2988e45d366b8576be9b639f4aba4263a3d3ebd1de49c8ebbd0b0638ea16c745885a2d0945d2e1172110e84bbc4bc5c97abe2f63ac74dae44f5814854249cef4781ad1247942ef31c117aa94d121c51e2132742ca2bbd428b4b8892845091eef34d3eb10ef42d4a2951e499032f49b9ae3ac67779a69509dc5dde69a3d3e2571d18e18e2f2723455e2e63c2ca2a9291835d5e16224b92563a1f42c92a6b9dbbd2eb5))
(br 79
(br 70
(k 5 8 0x26cbd2ecbf1a6278af9da8775976b317e65116598f70ae298965994552c5d76a1)
(br 158
(k 7 11 0x1d6c717ad73dc6b98eed0bd6b891a52b5292a51d630af58e8ba6c2f64648ca49da4fe46bd6b85a976952849b2e6a4aaeb31424d95e2ed30b5166ed9788f1665a97af79184daecbf17ab38bbbc639ae94a2e5e92115759bbc94b1c4a9365894a22d7e59c5e8b0b)
(k 8 12 0xd724a5ac146bbb45f8eb639176bc2c48ceb5f85263aa2a1ceb2ae8bced66ef0b32f5ae2d459c7418d5f59d162ed318e42cd36b83d94a57ca29b22ed30838587b4d91769b5d6a3bd170514d898a6e16c72768ba16d75e8c70a5638892962e9b22ed30892962eef5d92c294a4bad3645da614a75a6cd36b8d31de8b823d7d4326692925af9f58e9b1a623a92b1ceb4db5d7a3dcc727669c5c779a68f13b779a6a104494b1782a6d7614223c147b8bb8bbbc5e94220daf0b5f9230cf0b216bf0eb4ecce3ad0eef3dc91a163ae7642d7a42d234753b69b5c318ce9586f19d7a4951d69c5d6661)))
(br 99
(k 8 13 0x2ccb526c4dc14529263bc9b3d89b0bd779367b9982f5de9320a414f69b5a849acc3d9669b76cbc4be323ec47d764e0c23e9db2f4d8b92c4b32f5de2c41deb13ed3c2f5df2512758bb423d36474652f5deb54992d25b753ec166952f97f5d3b42ecb14e94a3b65e5fc64232fb5c90f0ea526be5f5aa6c17a9d5c9622548726d2759bbcf72313d5888b2cc91a1c529665f8a52cc71afa469327e2c44bae4a12cebe2c51e639387da3c5ed7c19d272f4dc5c4a52a1bc55d725ea7437a8450a951618c6f06f5993d5717e5c9ed2e45c91912b1112a506f939724aad43789e1deafd5dd6b34995724c7b2e43bd1752af42623095e1e4745777ad5370b)
(k 8 14 0xb9438a12465162eb94bbbc2362e2f50312e47c5dee17a136aaabe634bc5ddebb0afa362e45c93858a4a668b91787a1c23a82bed2610e49aa28d49e2e8f7b84bcce7ba4c16d265ec5cab82eac48d1a451676d38b90b3785362f5749a5c4968a495d628a71768ed978d38b9253b521116255ee5e84f69cce468777acc10e47af53610b8785f3b65e7b0d38b89b4665e870bd1ee5e6f59b5c59859a4e166495d68777c767628477ccc5ea4e82bee5e464bd07ad251a5e927499191f684c9cf6b30b39287b21d16ef9188724c4984ba1c938ebbc528a5142b3438a549a362e0eb1ed16a10977797aa51272f5263dace16bf))))
(br 139
(br 122
(k 7 11 0x11631d2eb11425393d18e91c9d627109f5a9622c444a7d7627c9524e9eaf4abac566ef1124b844a7d7a30c3ea7d6a2473d58a6c5a8da5245996b558a891cf5153880e64bdc68aa8d7cf1928bd2cc87aec2554e61a5c5f8975994e27630a7cb58f19d9bcc35d9b69a8d27a9895f48d154c4e24bc918cab10fa24687cf4da9f17eaf8d79190987a369a4150f1662352e63d7e4aa9)
(k 8 13 0x27d764945b59a341cd4a16d66710976797612a5b59bbc16d9e4257e59aa45297e598b35885999eef26c8291a19c5996e77255a8711cc58c95522a46d2fc548ed9392736c8c98a9a4c4e21c45893ea992d7c548e34963a4c18ecf1530508925ccf29536778c754dd4ba1cc368811b62a4aaec8294a17689294cf32a6c5dbbc455aea9a68618c34b99e9518630d2e3686d63a9454abe5d98f151530538a84678cf16b3ba0837ad63a31c22cdeb59391d243550cf8ead45381bce73316c6da6c5427ce613e671cd6a4ec951a1254494a27e4673157092b539b3c2d8e6b30e69d859ad4debb7786b98e4f96a890e2545aea52cc416ae27d2345b3d361c41ae6b4f92624d8e6d18ea51160692c93757484b53983496c6d63b3d52bd))
(br 103
(br 94
(k 8 15 0x9f9de2dc96ae9094f8299c4767e6b89527ca724a9faa64225282c9459bec34d3e4fd0554bb43885b7782ca966554a9eae7324e49c7126cb0936a9ab86ba6ca990a2c4fa5e105a89c4414edafac2a592f2caa67e48d2f0931d7787127c263234fa7ea96b9a610548d2f4754e710fa48d2f38aa516232469234bc24c75de3bc76a3a6338a9c9f07d94853d27b0d043ea7e460e2739783ed3e0aa933ad42d9190c72720a9b4591922a8e9db270ed938a52d63aef3687b1da690fa5a9db2f29e6724676a2a829b552c7)
(k 7 13 0x1deb10739faa4398ce2a4a52dacc22d66588959df5724b215498e0c718f234164aa91661a58ea508b4ad522c69dd1c3794a54c9d6625f192a58e4ed231131d4bddeb52dcb434ca925aef08d34ca925eefab8791843e9254e2a429e46ef3ac54b4e4f6111a2a68e3bca953a4f255a8a52323b4b0cbc3cc75deb52460ca811c64aa963a4c4588b6386ba2c40b1d52a1))
(br 145
(k 8 14 0xb32f4759eb192a41ea5eacca9369d7270525eab314ebd468bd2cd362cc7a97a27e4f97a7ba79253d50ea75485e99c5ea1ca769c3c5d893cbd4e2a53e13e730f546a3254a1c5ac9d66f70d38695211a699367b0732a54e635e89d94216a75c954d7aaa45482c33d36aa48d3987d2a49d2d46d69af53ed70d7548871a64e26ca90e2c3152875091916a9b29e12aed7593f92aa44e8da5a9527684e9d4a50c6b5b08e327498318e31909d9e9f69b126274f67da62a90f61b4e226c6316a506eaa9aa85a9537576c9d7ac724e4b96a14a9296b2d16a9307b9a6879996af516abd599274ec49d3b4a96c931254abd49d9eab10f625e4ed3e0e2954be3a7399a1ebd0af9615e836d84b19d96d26b55385396a9285ad95da9303da9cb516a4e952ed93af58eef)
(k 8 13 0xd30ef9490f2f30c2ecbf2be4da7cc714eef9792149c18e4ec761a847b8b57794d4945aa6cef63a4c6ba1a35d3e49d6613ebb0974aacc9294a0b6b34aa9c0b6a71d6d349ad5df3b0d36b89b638ef3dcd706d77a9c7b9aeb59d80f6a731ddf333ec7795f38ad65ebd121619523ac4aa846194d53a4cf54f89325ef55981ed2f9ea7d7a1a69f09b9792f11236b4d3ebd6b838a4e254b52a65e930a930e8e4649b27ea997bd42a4f62a52797af58e142bb0f6c7126534877aacc31cb59e87b93af41b47b5392e21c9759ceddeed15235da614d7aaa4c23dc54aa28cb1d261a69f152f79d85454938b1c6b83dad46163a6c4fd4e5f8931266163aa65e43c979498cb1d8705)))))
(br 94
(k 8 14 0x13e55bfc09fabd4d3334cbb8df3f7f855d1a3f936bb0a94092f14a4d9534157ce2c78bc5435e5e464a90fe55e32bb4cc224de22666d37f82baecc78bc84678c7166678b569bbe3a2ccd30692956653a2c8a815ce234a5566bb07f5987f52aadfe166af97e9319e9b26240aacc7037a751219d66bb0bf6789b54cde55a2e2f2709fb4a4227d211890a26cab3f8892cc27f2f51c31cd7b4d4d3705169a78c73be632314e559275dbfe5a12659bec59a6c3890242aacce2469b2ac4da8e3390a9f6989327c4f9fe771ec2d8f64bcff5d937334e8ab31c38a6c4ea5aa5049cb49d639ed530f)
(br 122
(k 8 12 0x34e0b0f0d33d8d3458975dbfc6b8b898ced13675c161e22a82a2c599a73b7faa429cd314e4baa44f96654bb429cab34d53058785592eb31564f927598ab2cd530f7fcac204950f6a909f25a7b54c161ec70b578a66758ff0bb2cdfe2d59f271055a96648d52eb8ca1230c59d1c2cca7318b11a6a943c8c6193e1e56227d4754c161eef0822b9da16a55a0459a56822ac4aaec505672baf8afa044b9768d0bf11a975d9565a6462ac3891abbafa5427d8ea98a85d234452544db1c5d81653e46ad445ac5373f1664d8b14589555c9de21cc2356a5890c46844a6c8d4f92abb0b24496259952214810e2952a556671625396627c4fa5576558814d905549e61f17)
(br 150
(k 8 13 0x24eef1861374730cc63bd0e254a955c3c29c979d8a1a67530296dac74d83db1d532f069d6cf616ac72cd3634d574787c1433d0563869a7c4d9a70d0ab21e12b3082a9cf64ad0e4d9562adaea90b54d83d90e5b54b1e1e28ed331d0f4eceb77c8c6993b93875c9e860fe5a8ee8b12e69cec9390f6b8b1424eeab5488790f2da9d4714a9d90a2d52a162ab0b6cf54c9e5613f51e569d9d71912e87855a5cb399aa4a38a3accab9985aa7c67aa4b39db4e4229c4baccab1fc4b89755a6621d052ae1ea91565d867d4e569dc9c49d665d893aa49555b4e1a33c93b0c4ce76b313b4156a25d66eb12711259a9c979d8a782aeddeff)
(br 157
(k 7 12 0x75b3c27ea975b5c76859c75d72716648434a330954909243195d88aa12a9999d62ecab2d45583faacef0d19e1e43acd33f16534c2556a903fc34f299ace4e1214aaac5d96a9f0d221a12a922a2348512a469a666b369bfc3fd763fd2e789d6485a625c4b97669bfe1225c67a0c59b4ced19e5d9d64b8b32d5a71d93bbc5d8bb8a8ab12abb2b62cccfae8b32044ba56d31d9385285b598ab4bc9c77aede317)
(k 8 13 0x21291b1c97891b1e7eeb055bae3b27059aacf218c872acce2a4589525a9ec54a94b316654aae12698b12cca92adda1fc9b3bcd31de69ad4a982c3c59a461d6ef1662cda648c69c15770f4f8eb485274259e27c5dbbc90abe99acdfe31c2352ebb19e5f8975d8fb57d672709f25d7627c27cf35f59c3c27d6a5884fa6d66f18b882bbc75cbd2715230d6627c61bbca982c3c25469c344dacc84aa61e2d44167ea963c8c5f9f62cc850b6b126e1e0a595d7d210e63393b15136f163c5d2757)))))))))))))
(br 122
(br 136
(br 99
(br 103
(k 8 12 0x39525524a72843d86f42d173ecfe1ed369513e28d363ec8f13645551388aaa30ce3ca7d2a10ea322a0e31572a3d42bd10924e8b508fb10f5983ca6df6953d845a847d9169b42ae44290f3ac75cbc75a1f43388912142e4a778a2e1609147bae322768322c45c5c1c4b32e49ba8517430a145bae4eb107b10a4ac2c3da6c4f91e07b9998536eb1363d88f29c53a6cf327b18a49c46d25423edea1a2f2711e92a2e7dbaea24ad3542c9b24e9589b8b9fe12ad)
(br 117
(k 8 12 0x8fa544393e27c7bb0d76a10de24d36b91262368d8b84a9bc4aa4e5e8589561acc4196611f8bae52e20c97b9542232834fac42f4952e53e58893c94c33ed527b13e22ec30c38fa2e9f5d892a3461a55661498ba1426a839d98609126d244bc4e2e63037c5e268d06f22e5e0d6459bc4b98c22a4e2e174a5a0b2f12f17619c5623dc7b1069f13e4165f251eefb12546846bed0e5cd5f4993f1754a3c2c5164783aa2e164944951e415172f3d84bc5c23e2efb25e8b4387f17e3f90a20b2f4198420cb14289ac5c4dc14f28b4f8a1038c7c7f43a544bd069f23d86ad)
(br 89
(k 8 13 0x8d21445ab493bcc4ae1e2a63ec31357d8a923657171167d89b8b88da2e4998d6223c8b9ee7f10f61a6d5a30c5190b170654289b3d8f345d2f518ed1a0f746d0f26c5c8b90f79bec3ce1ec354d2424d521528f1e685a5c3da6d5a3954910e49995222c426cf30f16261bc497a164bd62e542872dac54a3c42cf3a18879ed5253e2e5946c9445d1a234f61ee8d8a7cee2e8d1263daa51ea729e87843a454615f8dcbc489361e51b0f3d8f342c37cbc45a4c1bd5f93a1e53d2f8d9ef1742ae4379f610f3d8a947d1d2622c4591e9321e7b07b8d9be5e11b54ab48f1bc9308d9bd1e8d8b8879363fab421c51879ec24e3e87a2e8f6190946c8dc5c9292546c3ca7abe2ee1e1fcdf277993925e8fdac9ca4aa887b1be761ecea24f0f799e48fca61695)
(br 138
(br 84
(k 7 11 0x10f10f45ce743906bf1e629d0925d2626ca143857e36834f917424fb73a8c4f87db9cc327d0609faf9cf090432fc7f73bec398d236b0d0ead10946e6e1872f7ba1e73863256e77d9eca4867928f746d4e47c93bcce7848f3256e77d8499fc234be57c86730d68d8877d9b4499c62e8f)
(k 8 14 0x9f08b9c5762f445ae26ba37491f68b93345e6e419645e9c57ea31ae3ecd73d838c5d1ea709b2e48f4f9172fc7da2eb92f442cfb45ea26710b5f9728b17e5e89b2fd5fa492f45cfb5cc6c4d8715fb954645d0b23d4e9105ec2c8f4f88f5386f1ae7b21e22cb27dc2c27cb28d26c479ce1ed762367b5e9c5469505c9768d49e9e87838aecfe254999c57e116859bc9325229c6f5da3439d1a49cde4390c438de97518e52ec8daf418643468fe951275ea0c57e2e24e4ea747a8428c9b0f69722ce225c84a6c8b3a9270c29b0978b89722de626dce71a487d9ee30d1645d2ba89fc39d0623cf626ee745c9ca892f45c2cda3ec145ce858f68b0fec32524bd0baf9e6430871ece7388713f8739c47b27d374d0f67387b39cfe45c45b9d36859d52aad))
(br 152
(k 8 13 0x23417c9147af42ec8ba12a48e5424e2bf4683da6cbb13d236729d4e232afd22a326ea12128797e43d1b0e727d0709518fb0e3094951e26c8f20c4787541994424ea713daa48d9f65091b3cc46b0d1724a499527b21e939061e491a49175497d1eb110e1ed161c45f1164d954f223c8b36846d2e711f637986792687b952849b47b84fcd612799484f90b18d2e791095192746d094b9c5623dc79c9c49d174907b51884bcd0b45d2e46d094dcdceaad13b23693a1e6d4983aa5c6d8588d30c5891a4f9865f0c643d2746ca9498a94f88d619b51e1bc9f1c442d3e6d08b859d55a1947521646d5f21eafc2c672fcf22fce2ad0f79da344f47513eb132823e5f1b11f0f11ef738aa4f6a7)
(k 8 12 0x212fb14399bdc4654373a6e1f68cd1d3739d7ea789f3cc849f6e7afc6c7394335c425528f79c9c26ca90c3194f8fb7984d8eab92a430ab5ce2b426e86a961c3c29d2a5690f54856bc41652b091e645e9f27a885914ee50b227d2a5689a9b5430921239d0b868bb8bc9e5222ee54248b873c9d160e33584ab4a922e85a9cea0e53891b0943c11a38b9613870b28788b939cb451e685b5d6214e37c9d0f14323e2e3cc6f29d1793d4415b4323e2e14247c5c47b9cf393a2c8b88d0f679a2e955d827d1f518b126b13254a747c5e770917653942117479c442a8562e52862329f3cc8fb9d1639d5726e7b8488d26d4329e9ba844aa3e2e45d4e0de38a84a70f6a911eb161c6e9a97))))))
(br 114
(br 83
(br 71
(k 7 11 0x12713ed30a5a32b32973197bdc4fa9649c7f262d35592f4d461cc63610f311a6ab30e570f266468959f64e4ad4b54bfc51a1e4b8974584c4eab1099ac4ea3ecd467a631925ea99867f55898c54c111a975d945534afcc63717)
(k 8 13 0x2843fcfb291175dc548790b4b9a6cf091588912692a1572f24e54bfc2c5224ac3d6649c939d4878933aaa41566793433a3663938758ca466207f99a4e7b8fca59194d5ee4d61e4ed531170b9399c5463212bb2c3cf798cbc596624bcc342e8a9ac6cfa46c7fa1e3fd4c879173fd7622ef743ca7a572731d045495189cbc44e4e87c2d42c1097a2e4e4cc8b27e36117276784dd5f3fccc45897a28b33fc9dfe26ec34ec9ba769f0fe2fc7f9d9192a47f4fd7c9993793bfc50a1a57d195994198cbdee59c9f4ad531521bd094a91ab306713e7325e6e95a84548ee31966958792a53f31879ec46e5e4aca5c2d9e4ac67cc42459e33c87599361e4bc58cad0d152b37f8a9232912765da344ce265da84a2a8258c362ea3))
(br 95
(br 84
(k 7 14 0x23687c54b3125a5a3621f1b61a5c57e364969609aab5992e49444c833089a9f0faab75a3c3ad561953e4544fa5e2ea312e4583ea3c8b55875254b28ea7f9f50ec10f791a36938939fe7ba547144c2ccdc3890643535899f493a1e1cc9f9b84fd45ee619987fccceb49c30c3e4a1fca349d0f8491b3ac2533314994c8dd63fbdc4ac3d867b)
(k 8 12 0xfa9110a8d1ee878851ee4e23e574bc7b1d6879eec33f87b9ed1a9511b3ad2211eeb46a7c479162142a9ec42c652a3aca0bdc24e7baccfa459fd22ab07533d170758b9fc3ac652a1dc67a2c4b99f17236879338bc65223ac7b22a4cd0922cf7372129705f8a91b4bc5d1aa3085085558f67f2357649c8fa5e3ae4e2ec631468d0f67f99d441ecfe4dd415451b154a8999ec4b94b49d33679334bdd75119e10e3dccdd66114f50d31143a0a7298ccd1e1ec8d5dc54e22128b83db04eb33e675128a1ed333aea20f7339a98626a1))
(br 103
(k 8 13 0x26489a844b8758ba54479321a68f2653e20d371a651c4c8993644d3e6129e55d2741a6f1550af407598c9f3e83522e93905168f4889f164104593f9a68f4c8eb10a1f50d3d848a2d1f2710d459272152e59c7d758972873751c2c4ba6d2a1fe93a2e9b8eb22ea389d444aa6f1550aac43cd31373313669a2c7990f29f27929f52250843ccc33c3c1f46f3f87923d17274aacc22c48a5e4e117271168bbaca3388489470b49d6622c65055c9e9a4cd0f9aa15421e651ccd0f12e4cc38c9d17431279992745bac488eb4787551c5d36b1)
(br 123
(k 7 11 0xa1c548515143b04879ec0df173fc1be2e8f5093711a9524648dd68f4faec3d9233ae320b27b5488acdc9a9529f1fd421fe455313ae5e5251991a0ca7a3254a543ac75c6475cd4c62647d54c4d1eab09a13e4d1523f8ea46a54fa2347b12a8f4583fa14a90f68d0fe3d87f2a28760a5586b3)
(k 8 13 0x4d1f43a923358fa9522a9292a5949a58a3c23d2a2555209a791c4468e28f58b0c284951f682134b184846c54b19285952a5493442ac586b303f94733136509194c51eeb558eb1d63ae268f0eb89a84545d623e2a955d8309329b23cc309a1466b4a88acdd424949524ab122a4d47aac21cc242d62424184b1a3c94699dc3ea1cf6518612c430963251a64d9349547ace1e9f07f34c47c9d565d8bb1565da8445d762af4349d17559868f8a810aab3f87d54a3d820c654aac4364ebb1764ac50e2b2755a3c49d76a14b846a5d5715f3b8a943ccca0a4a09a770a926a1e66d30fa1f6832714997949938979593310e3cd2e7909a58a568f92c3d66ff)))))
(br 134
(br 123
(br 89
(k 7 10 0x652663f88b69ab42b67d9fcd34887da3d524d0b11f6631fcd34884bd177da3c7b548a59fcd35697c2acfe7f88724e5e0fe54cccafc6d273d91924e2ae5ed324e8cac40da8745df6a5aa51ea725223c8bb066a1ee4e1573345c479a421df655cbc60b0c5f9ed5256d4b3ecfe95)
(k 8 11 0x3d98669ab4b112f1068f36aac479861ed7ea91624c95234d224ed1b418adada7c45a2e22e4e2a48cabe918d88c9a69113e9924e69ab461aa4da2bf1b15f99c652723699aa4f6a71398f853956759994b2ec1ec8f3aaae4e4cc939534750c5d95661927539a74b948569622c4ab4889154d248da76a7988950f6a914e49c7b4aaac1edfe2453ebb0f6559a6ad1165493eb1ada5c26891538554bc611a73d5084798d6229d7a2b493a32a74a8438f6a711e6193552d4e6d10e1ecff538ff4b87b5f86345c36aad1f330871ed4e6184d559fd52c1))
(br 141
(k 8 12 0x57c57d662552f35149516462aefb9a858d144f8a3245621223cb04974dd26bea713e459668f891a2cb39384f916a78585ec8c8fa4f652163d9d552bf09523e47aa4b14d89512343aa57e21c7b5187dcc47da32c110e3da9e34d1f235385e9322463269c8d3e12226cd35689126d2448a9c2173d91a5566d71174f8a330c28e2e27a9c8f2fc29e5e5fa2c4ca2e29ebe9f9888b18653a3c2451624552bf27e46e7)
(k 8 13 0x12f47cc122e39e3ebb0c15f9cf4b0cf3f88ba5ccfb183d9464c962cf4589523e29c958b9fc8f9498ba6d83331ce246e756b4c35d5648c970f27b5f9760febf28cbb60885afc4b966ff1465d83ac8d7e58b9d164c5232ccc12a6979318592991a2c5995651916d70bf2ed16e7a7845982bf0ab3c91669826b4d6613582ff998e72fc22d7f2317e22d62970d52b4bb25cf217c9545acc5146bd7562c18b92307f34ebe1e498a468b116c15fc2caf966252d52c52e26cb11628b91845ac58317129a586319c7bad87b22d661634960bfd4e2b48b87b99aac18d2b3da9c45d5a5e8ad599fc2771733982a314ed308f28cea1eca31465209594aad320c29cca54226c3c4faa705b3c9c4a358a2d9f27)))
(br 139
(br 84
(br 117
(k 7 10 0x98a927927b1b15144c952ba4d4788710ec11194a9534bcb1a4a3d6647c9ea930f23e9725e7f61bdc5455a1f51e9f2be3061e4bc98a4aa4a3d3657c43bec8d9830f518a32628f558ab2a23cd7c4551e8dc8d3ed7)
(br 123
(k 7 11 0x1271b12fa4a7a4be7643d26fb1f648a668b08f4f8970be9f3584c98c4cb9c9f45afc0ff23358e713f23097aec3e361fd162648d14e87a4c544da87a1c8a9fdf6c30fb22d0e43c7f498fb6089aa7a98893234b1a4bed1eb30bf898bf3892a2648a92e7144c59a2a4ba551eab)
(br 135
(k 8 11 0x35c9f29c3bc5455a5c5396214eb14b96651493d242ad1f318a99c6189f48d561264796c671cd66292b308f58cc45584fda6622ae9315b19e44cd37a68ad94f4d2562c6b75d98899acc53cc67b092ba29e8aa6823d4e97292b3589491675713651d6c53a463548f5992f5d9ec6c246a74d8a99cf4d157453a93509b3ed1426cfb4d588ab26f4d1564dd262a29c9730c479461d47d4bc6c47becab0ca48cfa3ca6e7ac1)
(k 8 12 0x304fb25e98b9c1573d50d31af9cf090b30a3ada5cc19e88f24639afc89a7c98a9e9a17e28d3e97a884797e4fc244391ec129238847cf54d8493d4c549609fc55936971ce5aca350e6e8b8accc2628f5588b5f88f156ff116bf14623d564dd7ce7238e722c51aae9e14e8f2fcab0e73fa6c5397e8b91c9c26c438bea36b858cc413ce72f53873a4651b5ca7898ac4e64c5494f4b191a9d1e15a255828723c739868b25ca35f88b25c3ea446b8919cd4e6d28d3f1b))))
(br 79
(br 77
(k 8 12 0x47c548a99e454b35d884acc4c95acf0b25e92a56c54ff330afd16462649515a798a83c90a4ad7d662bf2315f47c54216beb348c6c3f90a176992b48f3c9152b6b315b599438ad8cce4d53110a47cf6122c49148c2149aabe79246929eace370f1568a8b387811f3358933491322ccce953c847c8d160cf29184790de55ccc479493cc3cafc56c61f47907f330fa4cd493cab4524f2379568fa884290f57cf26bd2636eb)
(br 63
(k 7 12 0xbb4cc5d895214ad99d4455976568a8a5547152765696645935256ae25cb92ccaba18ad254b95185c88528d2a9712ab1acd77090569e5099593d45556425770f11629cad2cc8fa324ee6a6722a2b5672f55bdc2b6b342850aad325455a4645093547d5b51339454544ad4546eb)
(k 8 15 0x12a9784ccc998a7254a136bdc598852be954b8599775f36c6c99976256568dc3c26429eada92b39e6a2adab95143cce1568b478ad254b98dbac4584c9424a99cb111661a289528c44d225092a8fa88eb15625f5b7599e1e0e64592e2ed2230a645f84d2c551245562cd234c576851335993209aab47badef1922a09729afcb30974c4a6bb7b8a7292bf22ab92f4b38d853a2c45bdc5c87325d671b0a18a723e4729185517b9435445392a47d7e362beb92548f8aaecda4ac5256610a47ace7b1b08523d660c2b31b67a0953ca3e2abb8784aaec8a92ebf2668495f8dacd4611954491c4d1e28c61a3d2abb15f8d9ee3c951928a34aacca2a7a2eea24cae5d68d)))
(br 89
(br 70
(k 7 11 0x46d2743c43ceb46dae30cff21eb94ba141fc9717ebb939d61e61e21e972be87a9e36d506f8d85f9ae5212abf0fe284dea75da8c1370f3ad1b2f816d77474a87d893a1f474c576792765dc245d92e51c6d4e8f07fa5d7228e9529d1ef7)
(k 8 14 0x23c53a847b8a306553a3d629117675a1e11eb17ba1424aa2a66c18793328a988bf99a144aa3dee12f3343ceb46c16c55d82bb879d74f26675a364ac53c6e1e731424a84ac3c972fd0a0d2952c51ef79a8851d6931ae5399e911d65d8ce19e467ba54338b112a852d9d68f2a21b4951345692a75a08954a5516a86f10a8f2565d9d70f58a5e4e63012250bcea315426ae13560873a8bc4a88619ce6a354c348d2b09998849152ea46ab0972449543aec60c644f69e39cd61e146d7758a11161e74154d7625dd609aad1aa8555d3c3cd2225c8b56974558a75d8cf45c8e4e15197a6afb09ad8d5b54cce30c939791eeb127504c3338859791eab7b9fc2e8ea2829a9e4915889561875c7c8da662849512ac1759bc1e64e759fc304a3a08379e65e1f479245630f6b9231567f117270f242c3c37a8d9e9b))
(br 94
(k 8 11 0x2ac93a9c2854e5fa8c4597623d562ec8b538a8c54eb519c4479762fd46539567f10f3adae9b08b5f97635cc10c17ba3d56176a11fc39976990cf454e23fa3d4e45443d42c122abf12a508459c51ecf51898a8c1f5830f18275b5c4598247839a647551b3d374108b5f839b3d3621e3edee8d9cc8b1829b53850c5450b048aafc1cd32136913ab3d4612327454c13acf755cbc5f97622abb06d5da3d4e29c10d4f153ad468d)
(br 74
(k 8 13 0x11621e75b5ccf4dab46b9ce3057e67a8c87847d2e7126e2a7589b67aac5d84baee1211a3f88d4baee2a2134321335454c1878518a34ba363628c31aec6aaac545165db0446d4629cbf458a123c975d92f5049755c5423ca3558e745b3e4e30c49d56d7156cf75d3c46d7e6189ac24318fe4dccc4dc6d82137331f64dc3d9e25e739865d9fc5d9468d14e6b8ad28d9e9b8a856b5ccf759cc1fc9b1374d848eb2333305dda6122aeeb2728b1b94860c3d1b9e91b0bba08d7a48aba1c9c55a128d9829b17623d4e8d8ac8c544fe25c49b0446c5424c97388fb3fab57e23d7626a8cb0491a2a5d8bb60a8416d1b609768f27a8ca6afb5391f23c47bac3fcce978a88d531a5d1f2708f4b88f75c6556f7)
(br 154
(k 7 10 0x73c9c4794e5fc6c0c62b5568f5393346d7e971426b8a11cead5f8999f48da66ad0daa153b04063589ce66504e712b56cc61d556b193b3c558ab2e4389724dac59eeb089a3d561765fa5d422acc35695b29e99a5d4ef7)
(k 8 13 0xa4c5467ccc292b167bac5da66758a11d6ad7b8c1293153ac3ac3e8bb3358b3d3628c973ad1b5122a26c2e9fc4d8c125d5b490bf4b99e711155f87367ae66611abf8d85091ebb1335c8c356afdef430ab2e44787da2ac59e11ebb2a2bf2a244d1eab29def192a229ee729f23a28bf28c50aac5f8bf73ab491ae4b212e738debb11347942ab2b43fd5667ae498a8218c934b8a0c255633e46a7368a72fd2f14e5cd04569565d8ad2854e5c95c14e7591b5456b9c47899a5d7623d4e11e6339c5c94e47c8d9eb1ae8ab1fead26c588595cb3c9191a568cf58a9c234992e4ad2148e18267a8cb2bf14e1d4328e26f3cc992155619e7114e38936679d48558858aaca756a3c265563ac75d0451936e756b5e9327)))))))
(br 94
(br 169
(br 123
(k 7 11 0xbb1235da9c459761ae2a0952e647434bdd69f087539560d3459766d4f91f48e2a0b67d9169529d668f0871f693598a123d560de9321c7f23c55cbd4ec108b1fe465d9522449523c4a9bc6b91e1c47f455428b0de22d7e479f55611a3fa55661ac1533d9195b97d7434e47410b3268791fd2b334f899a1f350fe87b5c91a5efb0a991c154e7b)
(k 8 11 0x479e4378fa0f3255999c2cca126e7d3d85d8eb4549a9b4c85f22b2547b4c479822857634d3e0d343c3c47c9d66ff1578a8f328c8b998478f68b1312f8f659a8e4e49c3d966798784ca1c6707d9ecf30f0a13d86f51c9dd6bf1337f8459eca3166ff93849e2a919664799c479667913d3e88aa6aa12a9274d449c2c3daa44f4fa9ba3b061ea721679a4615659bcd166985999c154919fd36c124655966d3878a90c187a6c97a1eb306f4892745aac34e469784a9a7233da7dd6d7))
(br 149
(k 6 9 0x184a30fa8f1a69987a7c87a4e24e8b34d6643ceb0834cb4d3e2853711f2751b3c878438fe3da556622cd355869c6c698f6eb4fb5c51a2a27e3633e4e4bc60cd61ea7)
(br 154
(k 8 12 0x69a363acf33d1666111b989664bc5094f3ec2d82a703ed5d98c6cf61472710e93c6d6627c49d2a46a8c97a3646d3e9975afc22cf659982304bf08b97a9cb30f623cda9f8d8539567b2cc29e16c18788b26c932ccab1164bda68d8f69f75b5c758b328c9b87851a6c8b3ae4e22628dd7270a7609a63cc3cf621e75dac199d445a6493a1e75a4c879d67b978a11169b21ea728c3ac94c9d169985851c7c42cd34cbac184f6265a63cc3d3ecf08791e8d5987b9d85092a7b558255d6ab0950fea73d8a747ace5e1b49521e999f41e51eb30bf4cbad3ef7)
(k 8 14 0x266cf35c132eb6b8b328c69a6c91a2c51bad9f271564d94e1cc1e54f234a9153cc53c8c3b8f2cf4cc3c919235988f55bdc26ca9a3a4612ab31273c9323ed52a77b887a547b9d687aac48dee8da1ea76b83f9e4519c493837bdca3a2d563cd6691264116f7bb9e6328992caa57e44c3c89b2cda70f08b5194e59c9d9e7b0ab6b97e1329b6783c87f2a49b60c3c919831b538cf24e29e1ec11aeeb3dcee3dc54a9c3d8ab2a5d6bf0ab75b5c26dd6cf4587f11ed31ae9b1d64da55672f07b5f849cf6bf518988f74f0f6f72367ba1f23538bf1a70f3dc3ca3c7fa8d668d0f21855222c7b9ae6f10f3dd666b985223fc308df0f51833a34a921e549a6791164c51537a451e34c3d9af1b0f269a365d8a1985370f0b217e6b0d33ca3c2fcf635b5c59918a1c8d1b8abdc34d9e878bf7b894c8d1b6bbad329f))))
(br 89
(br 164
(br 123
(k 7 12 0x7b21ca197e75a7c2fc5f91f2755855afe4621c2a50e5f1fc559a72923e5e2aca0c9c828a955ccdfe8b1561525dd2a4690abf08754a3e46234a934c7f12a549a68f97bec3d89f069a449555cbcce23663235263fcc10ca7b54a9c09a949fd0a30431a523c9fd2a12e6d0f621d82955490f2fc7f09fa197e49a151ac3)
(k 8 13 0x1fca90ce30c54a1eaf1b33c29cbf53c8c8a769cbe36d71e63787f1bcebaf822c6f55bae5e5052f0de45aac97a471b5f86722d9f270972a48d69a661bca72769728c3faacbb0ad3f8ab4b9e4518ab3f8850c6bf5db04aea828b1569c8976a952d393bfc5398613493a1493a54c621c9f2149558d1e48cfb0b1184a94384d4bb0c46952a78d81568f4292a489fc3092a48a6c479264a846562a748858c94fb30d0a63095319253eca747aa58208d4f98cbb0ad3085dcc28749cbe244a926a3c5491aa7699050a926a1c4bbcc69aac4f85f1350e7989b679842ed4b3ae4e35c97d0e661630512aab3ce4a6f0ab5f8a9438d367bec27c4d438b105d1bd36549352ec312734cce235263047b54a9cf30f))
(br 154
(k 8 15 0xa8d5cabc6c4a8a89829575861d5e371f07b4bd1f69b3c698a33066606f609169542dd6254a78db5c3c54153d2f57dae15685d053109575a174f1e3255f84abcca32168b34d9f270439b4c35489f25d1a212618c26d56843a7c9711e2a52e25ce62c53e7d18228ea9c24d330666305e28504f964f384830a7da68d928c14242371f4aeca25ceb39186679cc33a362366721e129f4a90b3cc848f29f0d3428933cb3d7223c2acf6791864f99ea387b28e170911e46b4c4a8fb1b095a375f53d393e8754ab054f0f12f4f89327c6095a78b0cbe43c5fabe4261e9f0f61ed52ab21eaf9f655cbc3d89736b0d2a49c9f30c2acf22ad82414ab47cbd4ef7)
(k 8 12 0x3ca12495a64248d46484a4ad34387d18284c8c608ab1d6130b0851f479928a09352ac34b91923460aa493a4685c24b153c3c1fca3af8569fd564954d09b412d299947514b92712f0b50ca9272214a9a6b061eff14643c147411ed0bae90956c9cfe28c43a4e852b5a6cf1524990a2a4c21fcd32a4fa2a4ad0a9698cf93a1f0921e43d413e8ff45d6cbe04fccd0a465223cd741e55a42879a5d1a5924e99a1ea9928429e493a1ec146c2467fa787f28e3e48c558f70b87c2455a2d2a08733e1f092c54ed7)))
(br 149
(br 79
(k 7 13 0x67ccc5d8d747d5ad30a315ad36b81fd422a33751d5ad367c24699ae34cbb738a92eca334e3f150d36b89734ca907d25576371a65c94e214b9355766d1e26ba45cf1b03fa657234d5a48c26a4ad32c5aeeb12e5381f52eab33c4ba64a7269ce15a7d1565da6412eab4a95ac329cf226aa712e75b0e3613153c8c30d0b9e96297051d5e6acf84843aaca113247a9c7387353ab5a70f)
(k 8 11 0x3e8389d612ab1091547155b0c1469723d763061eff07b30576e70979fe753cce21e67f6087d22aa322a8b1161d6129755b5c6b92e5c8c11827f25ca3569510f22727b2a9f44ca8c8a87923d0b93a2d56cf11e6b90b67a2a84847b9e363fc3d91651b3e4e49ca699e60cd43061642e470987a9c849094784d126a16189742cb112e30d830f7f899c7c3fa3625e1ec37383edd68791b1830f4ed0e7f8970d258b05e6a31155187d1e491c261e22a8f6988f42cb13552eab6b822c731eeae47c6c69a12938e78db5c3051eff1829a923848971ecc158c3d4ea9))
(br 79
(k 8 15 0xd703728c5c94eaf9b5cf1b0a9368fe8d8ab2fe66f70bcc24d392a370f1ee1e484932a31376b976618e7539b6360f669c944cc2d1b06d8da9e1f3106bb4e1634c69a8e3e55c226ad69b9c56cbf26962d78d8d315a226999ac99935565d9b47f7b8426862c6d6ab03dd0e12bb1564c5330b09561c6e1e970a12b5a628c69c7e6634c1fd5a9b1361f43e94e79b1aac4bec70b87b3c2be8ca63578d84a94655c8756d44254b9abc6e3e03dd44d3a3c4c28d2e465413383387919d32ab2c4ad2e6ae0c2ad69c7d9e1f42647d2691e67132a0a4a79132494fa15a993cb3c0fe6756b0c4c92556b4c1ed7e255871b8788b544d32a22b51669c7c569631b6b83089a34c8f91f26aac458f6bf23ebbb5a6441830b4d5a47c4c95a42b5c698f67d0851b6328f5591910a568953dd7d7f331622ed33411564c8552157e56b0deeeb)
(br 117
(k 7 11 0x12546cc30970e28f55887c7c971fc43d1f43ab586f72ae97a4e2ac871f67b18655d5643c7c558f727a8897a4e7b0f645a1c43d0ec38d8939ec49d3255cfaab09922e5e876089923c3e9ec4c9293db0deebf17e2fc13cf77d89b87abe69cbd0e494fb22cd34990f1f75125e8b12f4c86d1f51ef734d56d7)
(k 8 12 0x79c9c2fe4e146bf8db9c849a68dc3c5598643c7f5fbdc17f0906d6b94ed3938c308b97a9c4794ed70f61ce7b51afe362acc30bf3b89e5f11b5f9ecd30ee3696346cf6a78788f2fc568a13690f3db0c3f8da46e1ea77bcc47391f1e685986bf8d8e72167988b73b5cbf938ab30c6188f55ccc1ee76619567f7b8a7132c32ac35cbf4ca1242d4e7515685a373d18635d4eb187a5c08fa1d861f48b23d4ee710e319ce47b5c3d87b278575333ab9d16bf8d847b9c28c3aa2dced70a7a88c239ceabf938ab2164db5c438a12647d254f61f556bf12a4bb0c49986858f626d4b1871b28ea7c2cc61f4a1a98eea7878bf0938d87d284f6a725e8f83d8d687878fec314220d133eaadeec1))))))))))
(br 96
(br 140
(br 115
(k 8 14 0xa314e58c248a97922aa12568f25e95bed4e24c6f12eae9d5469523646c4d666614583fc250f5d9620d336aae256670911648935534da26a8b1b4c31b07b8990e12a7f61c3d4eef0de3f848d2f99a2cbb1f71b2363d976266737dbdc5dc3d4e22e8d92a45d1b48d441cd2a750fb4a86b12a67133599f8379aca70df39a9c5546bd0fa55c77cccea21c991d4439323ecead75184557a711093d994589f43eeae8d92f2388ba77091f7331de51c6ce610e3dcbdef7d1178492b7ba1e184a38dd3424c87368873e87d588d7254308927d3acd54e07b3fccc9fc6c998fb3fbdc1ed4f0f6197d14e3be134d4d493a36870c28aa647ba367d9322554649c51c6d33459d57ea9)
(br 127
(br 81
(k 7 10 0x1d52517a0b3a09d6722c61a1329510eb344c3c9c853a645392a75bc8a92f448976a22a5621ec43acd0d1aa58c5d132706f10e3ad256606f53d4d7a14f2f5061b1514e10d539ed2a0de539c5221c4a0c35162a4a129d0e0eaa69c44ed2543932539551303)
(k 8 13 0x22e81845c0ddebf30c1de6f478951be826189524eef3daec458bb77ac43a93210b4bcea8b21c7b5f89761aa43d90e3a86d47893a1d422c4750ea5268258c9d2e43c1a65dc3d0e30def5308f87bec29a5e21c6f12e699d51e116592146f3dc9d2ab32065052240d1610e910619d692975991740d155084964e7bcac58a1e7bc5c268b138c347daf51eab0bd5d81ee9a979fc919f891aa68b075478751f4f6970952f57667063448b0b54225aa3dd35766d1761168f19e8258a5e910319568fa09aa3bd0d2f2a8d846f3da5e7f938549ec59b0ca0ce448cbdee29a918194512b2d1524a97a44c944aaa66a8a961844a54a93dd3430e9a2ce8251c54b0ea73921a29a7b5497a59cbe1ea7))
(br 139
(br 88
(k 7 11 0x9b1f6a7122136a73ec345392743c75867879f431a4536ef08f1333ea6d9e093bee92999d493a06999f54e8b0f702fa5cea42c3e9243e4a28c518a32166787d4d4e21e7d29c42a5c43a45deb314e478ea1ae43d4e9b16616d4e55a3cfaa9)
(k 8 13 0x25e619f46b94e935483786fa9a9c37bbd421469b2843ba9d326118640d331b5423946d2f52f0da5ec2d224285f872afd563bd664bc8725e6f53a4422d9e7794ea12e89798685cfd330cf859ab03077a84deeb398ab5345989155d04c3166618509fc8f55cbdef5112e22d7e44c4c92247afd56152bf19e4ba554612e246925f0574bcc37ba5454d274a92eef598152d530c9e1bc36a1e4794709a9d3421645aa4aea9a9584a6b570e63edef2f539d4898bb7783f92e9524e55c8f87bbd660da40d0ed709526a6d4c90b3ab3d4628c6aa5f0f157a490343cae49cf743e5e859aa4f0c37b88f33d16518fe19ca31fc97c3d363dd0f1aabb37d4d4e89))
(k 8 16 0xa908744acc6183ba24b1439570d21abf15214687a1e1ad7127999d661bbc15611e3f9ed4e14f3f1fd86a9156e51153ed4ebd08f2128710e3fb0d2a3ec97c9c1cc674cc7f9787f9fb0d4eb37b92f0ea9322a3dd1553af453acdae21c8da66759ec12ab3156e57d9d40b23aa55661f67554850d05cb155f8515eea730c21e370d77897a245ec5486a128aa9cab24e77ac59f23022d565189a9ed53375f87291689132952ac558379161d4aca2532e52f5473767859c3c1d489619dee512a7784ca8dcacf4b93f435030e5ab90d69a0622a9540c81af42854655d2ee59fb3cab9574fdca2761b4839ad5e064ec8b28a9a984516b29ab9636ef049d7cea254a94d5325597a17a72bec4a9527297a7d4d8952a43e912e561c3d4e14f03087a9d321d526a910343d3612654d130f53af418e4a2bf0f53acdaf0b))))
(br 132
(br 119
(k 8 12 0x11b04090a9b10ea187b0c1ee4e49c6d53b3c5694253a7a2ae9b09937aeea6a08972ec2cca799a2c4f6361f48112ecfaba6d6221e6721e8f1165dd0c4d9175761c5c5999e22e8b5f87b21e2047515eaeb32aecf4b83f83f8fa6387c949687b2865692d5c92a629ec6d4f0b15a12747d1b3aab5a643c9988f89a2e8b6181fd16a9030c9d1b45a857e26a46ddaa15d8a92551311e22eaf170fa23d2b250959aa4a9889daa4959ec6d4ee71274ad5a4d88b1370f6183b47b4baa476a857e03fd7443d1b49cf73576a857625c1fd771712f1b1794f454d94fe2c43e8eb654bc9d66f3)
(br 139
(br 83
(k 7 10 0x22cda4f52b27116368619d52a2b4a134cd4519032d8bda8d3345936a91164d8a326ebe12a9b07f36aac4f4da51a2e4e0fa2a46d4592b3d8589b26456a1c2a5367d0b61625b959568f2541d469998da8b9ad5c1b41d6aaa6aa6624dce71270f49c4a9170b9e8712549993d879f499946879d44987d2547143916479b66b1b)
(k 8 15 0x29e95cb4ab8559464f55e9e17f57a1a5735099a8d0212e4d8d723d468122d63410369ce8b50873afd533d067ab4b32fd262a4ad2161fc6f93acd2e21e379433fb5ccf4d85188722d52bf0fe3695221d464b8bf45ab44994642d3549d2eb326cbe0cf4992e35d46ad14622d52bf14633e664987f8a8859cebf33ddaa111514d87ac5ae67a6ce35b1165d9562054622cfe284a3116559767f9a84b95651a045f8fe2fd468b858d733d3606a9fd36d711655afd533712e1469b67885a5c51a4c49ca9a6aae8b5f8559769a93628d534d1564d93d54d5d1f1305990b51cb5353a84ce86abd0449cae6192773d362a2cca32ec26e825717f0b1eec308db0d525d83a8df4f2167351b9e7a95))
(br 129
(k 6 9 0x9ba4e287279dafc2af2734d420db2753b3c4dd270a0c566e1333f93a8d7e26ca7132bf6b8a728d9f0b)
(br 134
(k 6 10 0x16234d2d4c48dcd54f0f1433f87dd95524564ebf0a0a54a92c4c64c90ed711626c8b58b3c2566a595522c49acf52e2b448d139f8b11de1e9b6789fc8c91aa48dcd5aef3)
(k 8 13 0x146d7055ceb0f85a9c27a9712f238790f1567f7b853c2cf36b843d4e07f7dd957e29d872308da8c7f6b87b5fbcc4f5310fb2d5383da86799fc4dde64ca8d7f0b1233f83fa2d7e42d0f0f72317b36a1f1b5391b25a2657f0b2628da4e8fced46e79f8619567f0919fde685b5c1fd860fe47c8c1b67f1b5391311f1b51b9c798939fc93a8e1624622ca38da4e7b2368773afc5598625cd70613dafc4da9e460973dafc4db5c4c4ea1f532a78588990ebf798a30875092ac31318da9dcf0f9aaa430d4787826c936bc944983dbdc3fb5cc6438d721e2a0fe43986f70fed73aa5403e8db319aa3d3f7b89321e1ea7919352fc4d6360579fa564ed7798f10eb2b4fc49895a5a9ea6a369d52aa724e102970ce4b8ae959fafc3f8974d61e1fd0f26a6d3a87f79b5e16b3)))))
(br 152
(br 133
(k 8 13 0x8b986a924ab317ae711740c8b932a921e3faf53621e7f22c269bc8babf2559b5c45d3626d5640c14d124dc5d462ac4de7e73a8d161fc8b942a35eb3c3f90f55871518569471b45a1a09945a8450e6e18e4aab1064dc83409370ab264759b8dd16a3818932143cc956624a8ba5c49d56454ea8b13f49cf68aa6552bf19e22c419163acf6a95f81fe1f170759ea5d66ef24e9f9de4d5030c6ef2a5172f61e455030ff270b63be730f3d845cfd0319ed30da26c9312e7b5497b0fb585eb3ce745c4e67f271525ec3d460a5a8e2b3f34c53d3b5453f52d47030a92f46d459222cca92f4fe4fd472706d5983aa4c995489b5ec3e5e0eaef25b172f4499166d06f18dde8ba4454a2e5ec3c4b91622cda45d232707b26475549661b48b8b90f5ea8e36a7)
(br 139
(br 119
(k 6 8 0x618915992f46d4f3d04dd4d664bc6ac6d4e8909799821d4f1b9191bafac4539662253d29c0c71b53ac479aaec34d8f339cc30774dac5770f)
(br 83
(k 8 11 0x2ac870f7979bc8194d7297a4bca30b151aae2c636e50fa44af6be9b11611753bd83ea647ba1c861ab3f4bc97c3d3622c9321c791f4459d562a90ab22eae116a96a88b116ab97925536a628c478911fe5eab29a6aaec51c6cde53467d5d1b22a9e83faf5132f4d89b29aab89125e36632cc25d564d9dc4987d4daa44ccfa29acf2e8a918cea8b58c9c49e5e3dcf1ab95f8d9572c4519164d9572f819572af1b1462d86355936355768ddbe1e2aef725f272bf1b0a322c9b2ae5e58c0c5da360f23eac42a86f24c6336a2423d565da3675b7c3c9f35)
(br 146
(k 6 8 0x17651c5426c55b3ea2eb17f1b0b1102a36b840bb57f2716228d9e244a32a57f030598811c536bd8a85dc9d352a43c8fa408cf91a6d622145dc9c9b2aeb4cd5130f)
(br 155
(k 6 9 0x146bf1565dc3c6b99e818a32ec43aacc387d0c75a2a146619565dd0e1e7f0a16b97ea9043d52671f67f17aaf9bdae4bd9e9b)
(k 8 14 0x2ac9328c971264baa4205125684bd56f7599fc228de0ef0f1fcaf9bdae67a6c3ad2625d56225462cc4baacc612e45ab42fd32a317eab3f8ad1ae4bacc2b9cebf548112a387b3d365f1525d850aecab7b8bb738499633f102878fee721e43d5f37a6dae2ac2c68697a6ca1a7e73a8d9e24c8b0e745ab4ab12245902a30eaa95f9c443ceb4992e20439cee895188f04d47aac4792e45ab423dd6b33189723c5f99e4bab45f90f26aa8bdd1eab04597a6f0eabf4888122d5a35ccf116e7448d710e8f05d67a2c7758a8ce210f3acfb40a24879517b8ed1e650687155faac23d5645ab43b946a88d54be4e3dea63dd2f75accfe10ec31ae4bacc1356612f26bdd568f0ab0e7459c4eabf5483bac4c322a5891510fa0ac4e2114991bd231d63f8ded526b5c2b440a8eae43d1554e8643e5e0ef0f58b3d3749)))))
(k 8 13 0xfb1872f54b9c2a5ce6bbcc779274ed2f5f8ab24ea329d9f03055bee4e21e3614f271277d91b53b5ccf12d29da69984c94e7b93859962870ae588f6a78dbbe46266cf1524d636d726625e36ef79c3453843a9d52494a7598cf4ac599564db949904db94b312ea961d245e96672c9469a6a49c978f7355e8b109bb2c341f5623aa7b354ad52a707b5f87d0fa87598b113d1b9ed4e152871364f4f6a761bbe46087236759aa9c11e44cd54ebd1865d8bb0431ba6a7b53bbdce12f0d39433e1a72a6c5faa45e8bf72cdc619465682c48572b0c588ee7297acf4d97e59d241ed522849b5d84b8df415989b61bbde70f)))
(br 120
(br 134
(k 8 12 0xc3292a09412f536254899aa9c5889a9ed4e59b5c5384b9169b58b3c6189b25d6212a8725d6634c3f9173325aa4c6d4eef061a266a15a6116651897a372711b34bbd4e18634a9e6a890aba053655dde9aac69212e5d936ef0cf28cbb44cd4146899a88b77cbc4483bd868999d0e83171574b81fd66952649728d7e25c4daac93a2ea36788da5e9cde4710abc6dde0da9922c9e99e959789512a3eb3e4f6124697a368b93967a254f0b)
(k 8 12 0xa73ac5f99e4da8c26c6194eef8b91712e1d4892554eef73c4c25d667389b2ac45d1245d2aa3678ef45cab2cc8ba8d7e22caba5444b94b353c2c0faa777855b9430cd74d8a735e6ab30975987d2cd4eef8784b9625347d53bbc1353ea9ddf0f738778ff5108b3e8bf2ccab428fe29cb3779142054656851a252a54422ddeb122d042fca739d5a29d430e553c9c59bbd12102651f43392e45947270bb26e1eef5887d146811624d96655a14429cc679765994e1ca409954689a8d34a89120faa75883eac4b49715a5668987cd62f25))
(br 156
(br 134
(k 7 10 0x18621ea7166ef43a249a8b3a09862a57e12e4dc3c9aa8d9e46ca32a5ae1665dc3d1b77bcc28c7baccef25e4ee3ed31f60bb37a9cfbb8c9d1225e10ea308b4bab4a125682d38abfc538a735da619e970a5a8cd397a9c69b5e2a25c57ddea735e364f46789b1bd3553a264f0b)
(br 138
(k 8 13 0xc329cd33cc539af0b21e7b90b6b8478fea5a9c87b0dce216bf1ce22c7b7fa16a70e78fb0c1ed7e538a725d8669c3c2fe161334b7f8fb47dce3b4fb35de6a39faa43dcd729e4614e7f7f837a9e161869735de623f231db2f42cf395830e1e4dc8c6bbcc54e66266d3378a979bfe92b31ee3cdae22cd328ca76785194e6914697cfc14b38a3ca1518d35994f537f8a7146d3026a3c2aa854ea9738e7166a735e16bd1ee33de628c29e664dc993ec21e96a751aa4558a15d88faeef654d4314f3b3ed4629e667f7f8b3146a70955194e50b3e16e5)
(br 133
(k 7 13 0x87a9c3ad0f5994ed70995383ec3d275f9ae35c87a9d7a59cd47f8a3678d733ce73f80f649acdae739fca706359a5e1f2b14e12a44a8d9ee50cf56848c6c4dc3d4e21ea70c69759bbc6b94e39cbf35ca710f4b9ae53cac3b57e43ca153cfd520a151b3c50a9dca142bf142a7779570eaa30c39fc3c55d2eef076c3ceba3a4ebf21e9ab5c26a37c9cfe1bd3587a9d672d)
(k 8 14 0x1ce1364b942efa08bf3fce7458739fea939439ccf488f6ef538e73bd861a6ff14e5eb9e4b130c329e4649dfe136a730ced04b8ce9917e539ae63919ff251db2b0a73a855a3c4388f5587d3dafc3ea9ddb35548cf14f23156ff146e75e8448df4126aa712e53b0c5484ba26922a54eed0a76189aa92aba38afa6b61224439ae539874991818ebe5ecfc42cac54d25ff25598a907d92a56a70ce438549427b5f82264a76a1d6616c9b07d284869a8674d9ed4e08f56a1c3d936a761c8c619761eca11868f53b9c619765044bbb4c359bcddf0f))))
(br 134
(k 8 14 0x123055c3e476b12d778539ae67cb61629d0b09b99bbd358b8b11ae1ed4e67a24264cf4bc2c29e1ed391d5c0c34aa1c978781868787c8dde09791c3d331632d0ee55d0e2ad2f157f85889526c679c62b331699a8524fe38aacbb2929b99c3e2e2cc619665dc5def431335f885a56a36793f2ed3377899b5c47d7633e674342e2a1664ce2e7f0c338a5c5092a678894bcd425489134de44cfa20495618a325d9e9b18626c8725d661fc770f64c8de975dbbe1ef303da9ca314e47aae1e11eab7b8ab28cf721ecfa1899c545f986519660dc8f22e4d558ab53c3cf73f8d733d030ee5e8adc5dae16d3f13d170fe7767c3d361176791553a8c6794f038582c4a745ccc53c0c53bddde2accf19e77a1c55bdc59946d70da3790e5589567a9da72f)
(br 138
(k 8 14 0x2845687da8cad93d24328e233d360fe4dd244d1c51e1f68909a21dae9b51879c3c2ad1f3fa3c298fb38a16a310f6ba6d5a810a728df65d899ab4bb23e37a8e8622c1bd46fb2ee4e29ca385887946ab99efb25e4cd0f56946d74da541ff252164da662264b174090b12e6bbcca18fb1be4e4d8751be17174a8f30deff3dc0912e9131748e1e9b1337fb4c26e2e22c9712f0f1fc40a8dfe28c95176458bb87a5cd779c9e92b315a20556254679ae81518d74d92f6984ab3c4aa9cd785c0c23ca1558285a6a373838c5c4494222c6f4aacdae266711ac5514945d023891e1ce6b4a8691c46b1065550a8d9e12a44a6c1fc44a6c558bc9c225370b53af426c7984d478cf4daac3592eb329d224c8bf204a7388398feff42c3fd0b7da9c9394349dfe49de685acd2a29c5399e71254999373599443899287333f8cf4195542e5)
(br 150
(k 8 13 0x4acab2ecef49c4395621c43a8cab7f8ef678bb2cca72aca34bc9b8bc0c679ce17e4a8bf28c5faad032719e9b8b8ab3fc2ae4ebf1565394229da6cf818799ed352544d91e1d52ead1573a87d26aa13da9ddf131424d8a7448a326c0e28f55937174087d0bb7991422eeb4792e4dab42848f31a9dde1f4a11a65689a44843a6c9777a04538a11e6a1a25df351363fc4dc5cf3488791234792e755684b9743cdde699d5134959818cfa4daac3eacc4da9c29d3629ce2b1285ca204539d40f6a71a6b31a6a314e51aecea9ed3c389aa2cc9aa9ceb2312e61946538d30ce318de4d59a252b0f14255d4e15a4515c9aa0d16136ad2ac44e2ea3408892ba448939469740d7c3be3e9295d6607d4bacca11223e942a772826a7a7348c5f98635d4e1cd461cc57599d46194e5182b8de4d59a252b0b)
(k 8 14 0x1f6a319e898bd85bac239122c4a48a77297a4091c254bd53a25f61de5e91c5399e890cf2f5da28dce156378ba3d1f8989a8a34a9031714ebd14ee50a72fd568b97a448971fc5fbacc6b385c9c539ae50e2e29cab1ae9b15699132559361af0b45d4e5bab859936810d7859ac19f0b53bbd222b4ab7584091217f1f35ce24dc5c67893a057f0b51c0ca48c3136ad0f61ed1ea777889113495988b96677cf48f9f645d66894a885a2e26d4b53a257a04d91e632648aef2cc5594335d464d89b8b9de12eef3fd0b45ced59a049e885a8c4fb28fb2cd129516607d4da9e8e216b377af6ea0ca95085a9d12112a777af68a0a32ad2347cf42469b1de8f32ac5cb0f)))))))))
(br 121
(br 132
(br 99
(br 80
(k 7 13 0x1fc6f17e9317e77ca41ae8b23c7f24ea215b4130885d052b94cfc15ce2216bf0b9254de175033f15b2e95aef9485d1c44ad0d389412ebbd62970bf1be525c91b1163fab5deb30c220c871fe52599295c8a322d62cf133738959fc5967256a9aa92268d08b1fcda4a8ba27639d7ce256c2e7e234b90bb3f8da53666718b8d7254185525da3c2b50638b3c2ece2569fe4f15)
(br 88
(k 6 10 0x13f3d88d5988d67a8c7790f59a4c49d0615aa6a62ef0719888d9c69aa93d96667a3c5983a9051e1742ea048d5c95a50cad35c4c495a4f41af9274190d99a3ce297)
(k 8 13 0x4fd2a1ed721fd1e8125a8a8b3a1b3db088124eed28693c568250c8f35ea27111a11a3ecfe49d0fb0961a0a052ab324e2fe160f642d7e714a89510253e2eb314f22692cfc931ad024c51521e8bbb4e229a92cfd3530afd1aa3067a1ce21667f099a4f418a9c52a13136916810c229e9507b33e6725409fc49d2ba08a0acc534c23f9ec95b3d02ef4787b2b67526a989313a94d27e93d062a714bab42cd1a499151de929ed1e0821f6a3250779ed1ead08f4b9255992715aef0fb253dd85021ce9308da4b5147821ecf1b23e9a7b0ea76927494afcac7ba8a5c5f95353d4d478bf1ce4943dcaebe8fa8c54e22b456cdc8a8bf23cf72507b0f6814797e830b33d892a52409ed1eef0b2c54754b92622a7b479c662a9)))
(br 119
(k 8 12 0x671dce79fa2c1ed1e4c5370f0f64c47b54821e367b5088d21c4ce527b2b48994142c8d9ee52a14bafc26687853e9a98c9cfea13d83b68207d175db273da841ed4187a66b116221a71a0ad52ebb0ad102b51623fa6e4e12950ae40f66d50ab493927aba66b12269593b11e3ed064eb54bb3c4952e263638b84c4574bd5e3625c678de4b94b2b96c40ad4bd8950f6a15d93d9d8a0ad6967f07b3f88ba09414b94f594b5a59b64e127409427f102971273f9274c51e49d2e41236938a1989b61eb3)
(br 103
(k 5 8 0x51ab4898ad8ef0f22d629b1135090f28c9fa664c52587a4e9b58b944fd4626e1e4ad252e64eb3)
(br 107
(k 7 11 0x4baac1fd7e5585f0ad26ebf9891b22cb52fe7e6d51c5c5587156825e675f16a58cfd370d06d518ab1314fd466d14786a7e2c6569747827f2b36a8c973f85b10e419b47d9fc4d6362366d9f89f9b62ea3216975faa49382d52b2724a8b850a564e7fa7851c6d7e17ea312e12e45ab48d2f87f4a9b67eb3)
(k 8 11 0x285312633f04aa6d359e858aecef0d26223d622c556e51421724349f3d58a622acbb0ad25556751ca11eab40ac6831722e17cc31568597727208a124f414c4dab321e25c478fe8b21e3f8b54ba6e2e12e98c3d5213250c34434e20f67f50a5576e71461fca373850c8d318786d43c7f1861fcf6970ae4dcf64551b73a8e7e48c36cd566284919ce7f0a373aa61a236a128c2866a4c5530f728518918e3333faac096a14c41acda4ba054653d2d5053187c2c11aa110ea939898aa28d42d2e2627121681235471b08d7284ba852a59aee2ebf)))))
(br 152
(br 135
(k 8 15 0xb147aac5687f55a6a1fc9728e16bf0fe30cab38858b3d362ac4dac4ef0d1375f976142cf2fd4642c7f55af45883c87927a6d860f248a6d5626ea15fb948b9ca07172942976186d24a7b0859c62f150c32666e18697389d57ea912e21c973e8877d8bf8b83cab424e5d4887956a5e46963173ec4bb0e9233c72a5c1034122e72a448bc552f5f09711a54c5e2a2a56217412f418aaca4d195234992acc859254681f64a4bacc4689738a3d622ccfb16644c5c2fce244cd52705fad8fb5f9130b51846926bd2c4bb0bb4493358cdd4224e8f092c2d9e93a5c1c4dea3568872b54915b3712e478fa11e7b7d9867107911a49cfc8f3d89a0f6b35893f8ac9552c71625489b2a5861eca15f83f98ea15d8a107b6390e124790ba91a09f42449a2451258c943f91e4385da3c970dc5c4db0d66ef)
(k 8 11 0x5585f51b5c1bd461b45d5634947b1c2a455af4b36b99e22c7da8c5195a1e5672563c2c1c4a3638cf162c713391a2eef86b941bd7624458952a36b856a2c378bea30a9a4a3d8e28c544b317d468d2a57e1ae2b58e45d473518e3edae20d7ea9091598a922eb172bbe1a45c8d39c1bd2559b5c2452e0e22fc5d46bf0a1458b3285262fcef4b8569bc5f24abf51b1e171b22ea18d70e317186e7548cf09fa8d7a54b9c2ad7a54b5c4694250d275683fcfd52c708928576152a36b8a911abb1520bf5f46a8d7e24a38a34a10fe2351ea92b58f177d855966d721a8b89722e2fa8c839fafc24aa35e966cf08917d4617ea32a4e225d5a28c5faa4ad92b1e1715))
(br 160
(br 138
(br 99
(k 7 10 0x11e8112745d0d9690b1af279f9c487a2e93894a7f0b49d2ab32262ccfbaf840bec8b1124a8fb409564e1ac4aacc408e24352abf12245a7e7287140ae616a30b987a263f89fc4e1623c5c906491764e2ec42d172f08b2ee87331264593f5c8975dc9ce2a113b1ee4e8585192a4bc2e7e4bca1c9c4fc8681a88388c23ed03271559f86f97c2d16ad)
(k 8 16 0x1dc9724a67c9cd71437f8a1cb44bc8e1e2445516a9707f0fe4b9168f19c968cea3928d73fcba8107f3c91633cd730ab64f4910b8795142e7e2cca309b879dc19ca15988b4d88b1546751c9d9e2fcbb0679390b49ea62fe7ea37393f6baf46199e47d2d739336b8cf2ec438ef0f1fe87a5e8612ecf17ee735e170d1f62fc975d8495f6a30e2bba881c4feab058d1e56a04a10f24b9c5570f0955faee860ab254ce30cf343176e7266d74d8ad0a31fdf6b311e16656d24fe6b87113238972812552eab05cacca106947942954baee4e05d53cfe1036351afc3fb5c1e64a93a5e17170b9558a159824e9750aec284feab12e25e4eb37f8a31274aacd9e25c28671509fc1fcbb5091751a357ee5))
(br 135
(br 150
(k 8 13 0xbf2ac2b73d4b91295097558ee2ecab4a84f52a3ba5ccf4dc34254a155861a5ccf58b9412ea15f89712ea15dbbc16256a5ca3286161c47d22438ac438912a328576c709fa064a42ced4a87b205de27e813945689bad97c4bbbc1d52e10234bb47548a543bd2e54e4e28c7924449cbeb163d844d88fa869731d2a25dde26eb689286be24430e169556c858975dbbc8248cef0569fcc2185db7b1363faac58922209124aaec25d3677d6e92b3)
(k 7 12 0xc72cc33d7a1ed0b28d8e77848ad3495999c3be4631c5dbbd2e3bc77844c5d354b98f5f153938449fdde2c456986d349599e41f4fb6396628cb39a8972f4b34d87b26cbb18e4bacddf3f12325d564f43f9856625c9b0c73d8c34ba3c19cc725cf2b358b94b18b3728cf48ce20a325cc756966265773f9a92308ba8c779f9ca97146598791c5624fc4a9e55acf4d84bccc1333f5dc7c4fce559c8ddf0d))
(k 7 13 0x4bcac172812552e16a569427f59aac2852a49566bb0449fc478fec759bec11236a3c5894297778569625abbc5ea8d9e1422b4facf12651cac1bd2f23cef16256cfd1218c58cfc3ebbd2e8b13f1423ebbd2ebb63c4c0674aa4ab36b8b31425195a59cfd8e28cbd11651b1c13d37a565a92acd9f0b0a3368ab16250aed2e0b94b92f4fd2549d66c7092b1d2759b3e1616658b3c50962c713358bbe1ae5)))
(br 148
(k 8 12 0x2ac3bd62bb0b125dde6784ba2c4baed8f13117638b531d9f0b18625d6228cbb31c67c9e261665faa42ccc354962ef86824e8b58b3c58966c785b944bc97638972fc5092ec77789ab5c10692cfd52c78286b97e31ddeb318e5f9cf3f85c6c31c4bcfd7b54a4e166cf2fcc72aea7ce4a7d2d3f8588d49c73a6c6397e49dfea917e2cd9e6b84dad5cf0b4882cd1aa32a4ad0a3639662ac92acdca54a4451952559662ccb52ea4a31d5a81a88c329ea919f2b12f4fd86c712b17152a18cf186c785c354315)
(br 80
(k 7 9 0x779ecb30cf30e262f4ef12ec72ce375111342d1631d8650d0b86cf46798e1333d986ef5d90f30d66891ae639ce8589b42d324351b22ce5998bf166cf35ca9a16c710b638c754b9df63fc4bafce731d8715)
(br 72
(k 8 11 0xa367af4ef152c72a27da46b315631d521d54d59cb4638b567c4c67a1a6390b49d662cdde2ccf215259c8d1f1362eeb3779653b553259f8ab2a444acc559f444ad42cca963843acddeed96c3c3bd8e21ad74d89b42d460f64b87b47b1c639467dafd521f6a905f639ae5fc2c86a16ef59c6c4b95631cab2a2b33f8d717ae74d85e966cf39cd7166166ed3ed46c785859bfce713f4c9f6bf2569fb5c5a90f769f6c7166738a33edae5f8b53b4fb63d455315)
(k 8 13 0xa32aca924e2a4c7878a918e5f9aea38d9ec4a97224ec73bd6a3fc619d44fe1eed54a5c8d9162fe7e5e9df231725ab3c4557225c4daf485a368ab1d6a0c78d9ec85a0a9713f6b89fbb4fb5f8fb63c55535112e33d4642d8e0b367c2e4e2d45fa8c59859c2d4654b1e361668907b1669b18efb92cfc2d67a2d4a90821ee92b3769132d085a8ca963851952c725d671b8790f051af5ce639ae35cc759c2c3886b9f6713689fb5cc7328993b4639cefb26aa62a10f599de86825c7f3be1eb36a9134350b5ecf451861aa4ab4ba4628d9e1f661c3d1b599d4778cf18eb3968a32a45192eb39f885b5c28e1654b1c54966ef8dbb6c20cf93c2c08945a8ca963c4c5a8bf24e7db1d5221654b1d4628cc70d751c15671b0fb55c7f548e735c975a8a91da7dafccf152d717ae751842e7eb517ea329e1f68f9fa5ea963c56a281)))))))
(br 106
(br 89
(br 88
(k 8 12 0x4dc0c5d9194bccca31293ca6a1f4858cbac4d52f11242c5e3215317494768a98bc64919274662f4104d2e62e49e462e52585c252f0f087a7c2aa8c87a5ca98cbfc518a98d844a5c8b0dea3938a37f9090fb352630b0979f89747c64a987a9c9990343e82236879be622170f848a325cbe2a284a044d90943d52799288910ea310b44a5ca953882c6c42936eb09f8b88ba6cdf03a4b5c22e1a12f0b8d822e66878187946454cc61e43c8cc150b1334c60a4644b91f3187c5dd6ef)
(br 80
(k 8 13 0x76c3d0d2168783f8c643bfe1b391fe27e2e3fcbf76c6440d7e42daf2907f2728cc3d3e0ff3912b197fae415628cdf170a38c828cdf3986bfe4e45e363fd234d4698ce57d178d98c978731be365186f4d4f64d48bc6498c2ccf3f87a9c879574be2e20687a24879861a1d70b43c87a3693c3487c167246c61a2e5b1fceb4cc2a693ce54186a2433a4e46d0f5392f4390f3ae2e6123628e9a99d1b87bb63243d2754475a4e48d0b30d1787a24ed9885389775c2c4ce4f0d1474f90d3b53343c0e52ef)
(k 8 12 0x27e2f351b4a917e6b8a91b54f0b0a714e4fae4da3fc7b24d53190ad5f90b6b8a72e446953198bc2443d4e3bc84a9c40d0914f0f438a728e2f354690f3fd2707f4fc5c49b5c86a1e8bbbd5b410a73bd121de53a4c6b9de45d0f53a355235d1743d250a712e45bbceaa928cc449dde3be0a49cef1d6d785886c9dfe34c412a44b8fe89085a5e7eb91da414f20eac32beed969254147d8f75f9f89f69d861e4bcff2070d0a38189f3edd7170d30df2d3a8339ae952467fa5cc64b45c9e4d3438759bc58dd7358bc3e822172711b3ae16d72a2549578d9d71713f45ca9adc3c87a2e30d1754bbe6225d3328c7f0fe21da646c8bcac5ca630b4bc3c28e1621d173f917468519273fc2ca0c5d2abf2169587f2475743c3f94654936b648e4a21f0b45d234ab5e1281)))
(br 117
(k 7 12 0xa0c5c9a85697335a085a66b25989351872f8c854ac4af8a155c0c46848aad364966b4113654a1f312a2112bb2e4c250847a147d58c662e9f26a2529f89861aa60a262a908d4faec23e62ab8bbdc818206829b8b93e137171174daa44662e4651781a7d621170b43c153518c854a466222e831755b5c27d0f4155a07721e621dc878ca52a121682ab586ef)
(br 152
(br 119
(k 6 9 0x8b0a92461b1b0a92461af70f64887b54c3c86a2e1b61e4351714f0f54b0c1273dcc6971b53221e8d9b5222163ba4e9712986a16879ed42bf)
(br 84
(k 7 11 0x97132e721e10f51c24da9f08f7baac878fb22ca9a2e8727c87a85eec312e4bc36b9d1751836c253e0da8f1470906d84bdd0f55b5c8d91b85891c248693e9fc6dce2470911b9d9867386d97c35ee24e10e71122758d87f7b97c4693f1fcea972361f6c37b83fb0ca3849b62e1c4424f6289d43692b45c49cfcea46b0c21c7b388873aac61ea7)
(k 8 13 0x2ec7baac3886f3dd225195a50afc858ab2a248ac48a2247b9c44496327a4a6a1da8d1449136a9c5198625ca8ab4a35fa040fec32ec3fa5e49cd347aadee162bb738a31221f68ba6d46b11624c922ab6b91b123495f885a2f270f645eae97bdc3f8e250922245630f26624ebf3694f4fd2f38899afd424256248c58c5c8dc2cd348a2d4f0d0918d853c5c1573369c35ee21a2eca73f87b9a68d89aa73688bafd46990a340ab4b184856b4c69c3455977170b18bcdc9ac944346d8c848c35a61fc6d9aa9e1e9f)))
(br 145
(k 8 14 0x17e4154eef21a2fca777ca4212948a761cfd522532743d0986894ab4c315abf29ddf61152225de17e77c6e32186ef27c85a54398fe3dcef3daa42fe4f0d94a843dd3e35c3aa9d521ec3dbdd1b7785590d53a2c45aa44f9df1b8c8232a72ad1e8b08f6b88f11f0f53aa44d5728ca1e9f84ac47ba1235c55a5c36a9c7394ed38789aa12a72129b03ac3d2eab0752c54e5f9567b8612c6128b17e818b8244eaa715634d5a1af3358c245f97653871558ab69c3e1a1cf0d0da45e670922e2c612f722e45c22532bb2ae6a1ecbb2ada70f4f8ad29c2fca789c9c5f8479b47b53bdc5f9860b12da3c9a9627b53c3ddf41)
(br 75
(k 8 14 0x3898673c3c28632ff0d72864e4661e84c2c7f92b849191865894273cd61e9f1ee859098790b3fc50a3284c3e560146b18db5e12e73fd0b23e3fd0f50b0e7ea907ba0a0a0bf29cb193c65fe1431b0a18dafe16ef1de7f9ee39cef8d8ff8790b3fd29938710bb29e52910bf30e52a10ff43cee3fd474113b739fe6b88db9cff42d4eb19f941071a0cac26691285ee85ca4267294894327b4c34319562c4a18587792aa18d8b1156917b854ac4519775129a4494d2a5630f8c88b2eca1bdc0c6b15d84a8a1a567a710793bac5570fa08b913538d454117211e712e55653ac61317)
(br 68
(k 7 14 0x4d6263fa52a154447e0687d05a621a8b9fc4f9ced351ab41f703205463dca34fac47d88ba1a3be1f4156831cd49f0b4a173545bbc458ef505230d58a9c5061e3bdee25486a1eef21e7f53b0c29dee037bdd0fa0a9e2e12a49e1aa77f91710fa09630d73840e326d0f745e5291057e07174d90f8cac4435ee232ff146aba8717818e74d48ca6b1787d053ebb)
(k 8 13 0x24c45a3c4a541499094a4939358bd0516bf1eea91a62fcd39d93924456973518d8d32e51611f411a6915da7c5495a5c8b91a6ada08a0afcb9409050bf35e372948a8c11a46d53091531911724e3271a88ef17623517171330d22e869c68243449cef86a172948a9c0e74fc6cf7848e713ef789858a7e1e226f73fc9a8b18ca830f9584fbdcff25223294a7d62d781853c9d031ce8189f699ef130bf73c6c163195053e29dce61c3dde1fd0f2e4a91ce5f90f6ba8c5ca4410b2b87a4e43e36a10a7778d37f873bbd358784d962754ae1b4115227cbf35dda8591b434a973c241de4fa64868a295538ef27d7229d521debf30c2fd2a54d445393e07387afdde54bb54211611ea987946a713ed758c641de699866b8ff0d7ba360a14f848a7d62d781877a9cbf85ca67e7b)))))))
(br 86
(br 156
(br 120
(k 8 14 0x4fb4c2261eb30756189f1eec30da3a8faa789bbc47d1343d8e22491a9a8f47c4594d3d9294bc250f77844d2f411a649d1b77889b4c8fbbe828986b9c3dca99370f598f726c7bb4e1a21e9b6389d9ec29cd389a569f0c78990f3acc795b0c699d663a1b2f07b9ed8625c9f698479b54f2377c142557e29ce79589fafc1463fa9d12e7868eb1164b9d6bf0971b4fa86a9c3ac94d5cce4bacdde26c9f0f69706f1ece2288722686f27d133b25a27e3e1ee4e6312f89a57050eb1ed365181fcfc44cc54e28d2e750ef4496647d439fca58f0b)
(br 80
(k 8 13 0x21f0b0e6d31ce7b8cf43ce73de273525227cbf8989f0da38b5cc395838a2c4fa16739af0917efb1d65fb0e7ea92cc0d344a2aff12969b9ccf418738e72fe171509f69a2469946cf89c3426e262360d675aa49b89a7c20c8754b0c89b3e0a2241b4cf94c250f25246d124259f130814d95315738eb25c4db3c45c540e70930e521bebf3723e4fd152b89f30d124259f1385b1c1d70b1d705a89332662d8fe7b18eb4863b9e4e971274090912e63c2c93c34fab312e4bd6649c8e47893c6cf7498738c785c24fe6d9491343c45c3485a0a42d1b49c8b1be1ab311685b1c7590587b0d120f686c9c82bac25cc70f695a167f94c259eef)
(br 64
(br 99
(k 7 11 0x2563d936ef07d4dc4c26d0f3d86b1fc87a6d3e3ec4dc4c4dc3d9f051293da6247cfb67851936cf8993f4c451936cf8784794623df6a91861fdf645a6e2ae70cf3f91621e8f95c3dafc8a9666f0de84b3d461867f1d63ed9e0fe51b3e823ecf61f73f8a95d3643c9da0a0fa6d949133f257313ac5c946458a32e67e4ed31a9c542386b5a8fa43d371373d9464784b3d3f0b)
(br 119
(k 7 11 0x12339c2d646415d62d4eb43d0da9a7c758e73dceb25b0c459273dd3343c869fcf6264c322c7d91822cea7d75afc759ee3acf725a4eb30b323c554e73dc364e24f0d033d5c7f9489b73c25a619d0542dd6cf)
(k 8 14 0x2fa7c3fd3e73b0c4c98645a4e7da0a8588b28dcebf1154f90f1f715739fed711e30dce0fe45c8ceb07a7b5f891b9c75c2dae069b5e367bc144d8cf28da7131a6a39ce3adaf0b07f34d130f4fcd4738d328dae1fcd36783fd536b946a91ee7383cc3d096790914667c55ae7f0eb22a87d4dee4550542dae17dce67b4d3f2b0679d47bc54938849fc9b34d9f0f918cf43c8da1ed73de0a3dca949c8aa92d37f845afccf116518671fc9b0de33a8d9f271a63690f34e56d785acc51883369273dd662fc73cc47faccea1fe739eec31273facca31fe7b89f6b8a373b4d121aed31af0b1368590b5182e8eaa369b9e2a21684a8c9a8e74dc3c42cfe519121fe532723e9485aca64e11384a8cb573b4d9f0d)))
(br 56
(k 8 13 0xa73fc7db3c85aa2d70a325cea8a8a735ccf8586bc2c4486bc2e2aff22a282d33ab9d170d10b9885f9fe73cfd23085c3d4e5f92b73cc4ea1f63acec5f9ce6bc2e2a3dc5f9af0b26a9f91f3ee2ae7a8aa40f69724c85a2d7e3ad86678459d424c9789a17513e87fa5c3fb0c4252ecf8f897224cf86bbc4bc4db0ccf3a8979871ba884b946459bc4b87790d4c67e979d88b26c93a5cc62a28b146978289b22a97679ec4c5361eccf1bd464c49fd045199f094b89b28c9f90d4c54e84a5ebe758581ecea43c44c34fb4390967a8c3d909678fb2d48b8aa6c8793b4d61247e1621715057ee33b848a333e827586a5dcec7)
(k 7 11 0x10f828b391a4e20a86a7cb3698e729cb30319b512c713241c361622ae7029e7e630bf29e7e99b2c2d055490b20a49616b30be4190b43d4e17e43d4f0b4167ea921e8281f4f69b0f65759e9719e9f0ea3e91222cdaa785b1c82a164150b4189389399e25c9baf9d58f0b21f0553c34a331)))))
(br 141
(br 148
(k 8 16 0x6d4fc5c9f9664b93ed7036c253ee71ce4c4a11ce614fb1c8489fc25ce25e8714e9318e31c95539bc7398e2f2712f40c9f6b9ce12aa739c3c56a9f8b8c3106afa7c3da2ae763a6c1ec3094650a7dae26a28e129f73b4c23dce4f8a74988ba7c1cd3e61afcd713ec71498ab9c6b93526b174fd7e27d8e4b1ae5f8e71ed8f2722e73a8d0239c3d902a3988e708a9853e61b1c4fc4d42a9053aa57e29dce24e9fafc8fa7e6a29cd78184db5c56eae1762a9f14625c8b8aafc9f88b0daa398a9e2e50c8ba5e254a79f9bc1bd16538f6bf117a18812862a9fa629f47d8f0b04bc25ce42c0c30973d3473cfd235f88911e6d12a2935536bc41232dcd4fab1539172af0b5987b26c92a1684b9d8eef)
(k 8 12 0x25cb31670b16118f519f92e27f512c5670548c13f408e21c66f17a8843676e742d17ac8e72a317a6c542ceae42ce7518b30c27b27d8e48cb31ed4245c45d8ec317e31ddf0b08ee71421b4b330a7ea227cc742c7798e35d3e9713f231ae879deb358cd434e5e4144da4f179f89b14eef49c99b4e464bc9f1dea730c9192e59c5c91a2e45c9f2ce0b331ce858b38ba8c77885a7e2eeb968276d769a7ce748c39cb11de89a6a0a09f4dc16a31792bc449e1a256a924e69a4629e770d31c8483a8db0d13f09518a908f2fcf6c77dcd5ce2a2b139c589ce9b1023aaa46388f2fd8626cba11661cd4a953bec4394e0c6c707945a9d6231cbf73c9e2e1364bb5c3db1c3d86d49afc45d162fd521bd8ea709f7398e5384598ea73a915112a78ba8e1731))
(br 151
(br 120
(k 8 14 0x24e698eb47c2668b7398e75cb463ca5df1318e98c3c25a7f14629d17273bd121865195117d567f26c2b6539b55727988c70c7a8a6c5055663c9cef75c5c3ae2e30ca73adde4fc4fbad8e3bc51b1c31e873f94845c5c9f0daa714653b1e630b21e69899a7e8b26d0b07f26d3e17f3f4589b35dd7518b8859a69f26236a9c3f8a7859d6bf8188b93f3da6c98c2d8e29c34cc789d3492cfc999ee69c8c999868b863a3e4aeb77c1429c8b3aa0a0a793a2e2e14b63c2c63bbc73b4e820bf29c45b1e174111745822d8f0ba0a2477a4e31e16829ee7e1ce63d0d0b34c2251663aca31d4f27988525370f0ef53c9c439ce266ef49d4e8b1ae27cab093d1533459367553b4e470d)
(br 152
(k 8 13 0xf740d0f21e8ad0c81966639fc8aa0687a6c868cf8185994ecf3ee1e14ecf8ab4c5f99e43dae455376388b31d4f0b029da70d45dee34e2a50c63a6cd3819173ac59c3c1b54f037d8a713e63bac63966575375244da9d3f0f22e6990b34d4f0367811e7f558fb40c3f9d7174da04559035fa2c92936b30871ed36c710b0b155c5d1642d8ea7939e44fceb49c8a92529e4ec78587dc9c26c9f67956eb0fb53bde2e45c6798e8313655d244f98e45cdaa781d4416aaec35177ba063de2a40c3ac550f519031864351753bdd0f7d84c8eae718e31dce8707169a4c5f98e7b071498f622c99116639ec9385a9e4ea9)
(br 160
(k 8 13 0xfb44c5c3bcc7899174d616eb1d61859e0f31759895a28c720ea30310b34d122c4892ccf231c3ea7cb330c3c858d31ed3f10b2ae2eb30e6338da204f22169f13e51a04931ecc2cf81ca414f031a6458b5679d6ef09b67b1e2640c559d618536b3136c78787599f0319e33dd6ef0ae939aeb3252224b33acea4d47567b1e160de63ced0b0ada6e1e85acc6395685936cf292478ab898778ab9aa7c9b3cbae2f2d0d739cea4fcb35193f48cb3308739859e0c2a72cc106a785b3e0628c3d95643a86cf19e2cccf309fc919661d47125a611e59e9b1ce558e767b4e1f0d1433ac9b0814d838a044d92a459d58f0b8b85cd0c63c2cd325434d174f90b5f84fc2c9b6390b34d9e81818508c733ce29b067a9e0645c36916a75189522444cc28b63c2c458951c5ae1167153b4e1b15)
(k 8 12 0x3bd034ccf64f9641a69f679668bd248190b4591545dee27c81a4da66d12642cf6a91275988bcb4d367a7e28cc718e939fc9b2a45ab4e2a12786a0685acc89a168193340da6cf24e6993377a173fb08ef09b67a17273dc99a2e4cd1767c0c164fe4d881c9517519175a8479167f2a49b63c56a2811ee8aa068b863c550b40c85a4e53d3367c350640c5fc9cd320669b3c93b1e2631c81d342fcc331e1b3f2168bacc81b3ddea116629c53bbd9e45dee31d0b434558a34d8b345c5e4eb1))))
(br 146
(br 120
(k 8 11 0x588c29b59c3c34c7d538a787bbc778d331c4b86998f713ea3eef898438f64db1c2d936184a1d04f6ef87b9c09fa6e1ed7598a70d34fb5e0647c1ed3b4f90f61a6d8e21c588b3a9a4c9d8b3919ec699664ed4775a7c75845164fec377c1431d124b9030f30f1873f08b9f9f62ce0631c9f75d44fe0a728e625f21e30d8e40d3eb325c87881a093eeb4d9411666b863a26825739c5256640ac64e0f24dc3ca088f61baddf17)
(br 152
(k 8 12 0x217091564259e51c3c43e0a17e2fcc7271a64fc3e16a911f828a333c6b99f2387a16b309ac249ac3dce1519f9ed1f0f70f8283ae6e87a4e7b146539273d9094553f5321e93cd616c70d747d3e9d94327f3534c6ba3f29678d714e2148963a8c5f9562fd332711f4f8c749d464cb3e17030aba7c2bbeea24b6163ac6394e891470b938cf504a0953224a333d4f0b19eb126a526a24d5533c9529f8184d5d630df685a242ae6a3ecf2b1878790f2338e649d16519511d6599e4fe4da062b17)
(br 160
(k 8 13 0x49c85bac3e8cf38c0c22ec722e63b5ce213e45d1622d8f4322e43dde63a3c1d71745b5cb330863a3c8198f4321e81b5cb33cd2449e268188b9333f34e1e216eb22f03a8cd43d91742d03a8867c3c28d9e63c7c8187fa9e1efb4490b1f7171ce8590e3db1e2a950cf818ef0c2671e61e21ee71deff08f28d37171d659c2e5a45d0b216eb051b3e161675f8bc0ea235c7fc9c1e4fe519167590f166a337a3e117570b33cc3ceb28d37170b37f90b5f8872871742d9e1fd0b26daf0306722c4d8ce459762e27e45bedce10c6722e8b85b1e2a81)
(k 8 14 0x164a92549f98e18f0ba8a042cccf858a74dcc70b3afc5cd74f8b333d1513e3da2e3bcbf35cc7858c72966767d450218e8903ca6dae77acc19d3e51b3d630319e35cf639c73c9c2cd7e42dae4fcb555d9f031ae7390b67a8c28f0b59a2a07f3da3c9b27ce713f0b67b1c28e9dc2d6613685b1c85c0c4d8e79da16ef678639de738d71fe4631e166120677ca4f76140842a7c77a06811666386b9ee0630dde24c9b1369f31c639c41ed8e81a059f0510219efb9ab9c26ec78a863a056631c41cd59f0ba889ac3c27d9f031164b89767bbc859271cc93a8d9e4152342dae19c8722d0f25ddeb31de1c59e0e2977389785b1d6309))))
(br 148
(k 8 16 0x4b9a6f10ef78c7c4f83fcfcef618a907b5993eb503f9eddec391bdc4f8b37f8ab67c0c598f6589864fd3e27cc37793f31c31cf6ef7385f93ef709f7bcac3d9865f9ae7387f1426d4fcfe47091ee49d9e30c30963337f9271fe4264f5b2f8814a8739865b1234f8ff31d6261a2c31e063fe66284b1939eddf0d086a07417fc542fc631bcb6aeb411de18e612f92e7b85f81a2a9f0c677ac45f98e7789fafcc78a9e23bdeec34584b84ba7d8f090e763bde561664bc24638b34fc0c61903102c714231d025d4fc55364244b9093c4ff330ff58c9c19d9e1fd3f0355c5c7f9ce67a9627cbf26e8b8e784a8c4254667a5e7e17e6799c27d7e67c5c255665f87f4f99ed78189f33c6f2d4baaa317282619518b8c39fc544a90209b28d031512a7b25ebe27e8b1429722a4d67e9f36c243d92e1bc3d97d461eca34abc58f0b)
(br 152
(k 7 12 0x85cfc1fd0f7399f0d19f0331c35e1e4557e67c5c27e468a8c740e1e2bb0f0fe33b3c878ab26eaea0a7d158b934456164250f0d373c364649d3f43c73a6a27e0b5721f41283158b97c30e1e0939ed8e49ccf95c3dce1a70d13e33d6a2cc9f61c3e4643d5349c818cecf0a378aa25062a22cde5890343ccf103154d974938504cecf818b1878bad04718aaae2f4922a4264631d0f2069987987d04bac562f37)
(k 8 15 0x13e56c30d2495598eb7798e157034adfe27cef29aad99ec773c3c48c97112558eab31024ab3e1e25cd712eef7583ad6ceb09b87b3d8f0b23e4ac4ccf3171a723878cf3fc87c8c4492e34d9ee796c341869b8784392f0f868c78584392f0d08b439ae9bc0dfe023d567f3ca04338f29522c4a9160f2ab22e666f1334f87967a6d1f0ce49d16c78bc540ef91c14779ce63c2e5a186f73bc63c2c61ab24ce8216327a4c5c25e5693a5ae70d3739411ecc31ced377c8e1af125a8f94147c2fcef35cc759863ac52f2d858504ea7b0869df414bc7c3be832773861166b103c86338b1d62266a159d062e34c35ce74087f7890fa09d4459664f88f2cc9f87ac6465050b036a842fcc740ae45f98e71a0c5e2b09)))))))
(br 81
(br 141
(br 115
(k 8 12 0x11542c9884c4f6bf84cec20c9529e132903aa9d2e2134d3d85357e5c9b45c92a7b22685a253f3509aa9e1e858fb25229e630b9f8bf3ed0f0a787cc45fa1e2fc2fe62a785cfcf64ed3f8aaf4458990a73daf67e4245393f311199896a2561220c549ec6f53cfe7612abf27ea78593f0bd38cc66b0d252435351d44fca5124948cc3cfb0713dc269a04abb57b194a417f3b368b92fcf7099f8a92245e9c4469395e93954a0454a1625ebd8ca5291212a18a8890dea109144ac44ece27daa43d91e1f66d50af41d64e42676bf98b1c17e53cc54948942409510a73791e5fcc4e2284714a4a6937a8a53151159b91e217370e6715f838a6aafa343990ea91170b53cc4da23c1cd52a74b835ea24896a5d94f3121e4fbc51317)
(br 133
(k 8 13 0x11225d664c4ada15258ba7c84897949299f89bd3c49d7c9b85f1cebf3f988952ccde2322f6733f4c427f5b3dace1ea727e4fd1517b314ec15d7aeb9b884d543a8b8acaafcc53284cfc2cd0384ca64e21b1500df55939b607310de2f50d3dcfd4e0a12448137c542052e598a11c49ba062b09166f10990de42a44be1964a1d46f53887abf3f0dce3318bafc8b9393aa524a5121d48121e7b12f9d929939bd661519bc24a1a4b2925f398a89da9c1be76ed0a153ca44a6c30917e5e86d2a4950dea1848b3166951434894338ae5da126912854f399f88926c5e97e710ea1c4892162e5f17a224449b62e2c47584cdc4a57e87abf250893d9172f4e243c38889246735f3a8b08e28d224498de9136a9e62c7)
(k 8 13 0x234b184b1c6b8b34fcb127e7b63854b1c69b5d3f0505497a59c654e27dae27f1907b98c0d8e26ebf0a9a686d1527b9f966a70f634d3e524a759b5c2a49b07148c64f61227b59b1e0b2f15212f5138951788f109b8e2a963824526715f89b12243891499c43690ea953cc65e14f2f0fb53a3c1668998c3c284b36388ac24928e22fcc57e54459859d5652a13c4938969dcc54e6f262848972258e0db3122b095fa4d1a2cca797c9896675a3c5361229e630f05f2cd8e11ac711ab3539bc1c5120e28d12ea953a4d6235d0906b17d7e4956644cc44495f59bc4205315faa53f17)))
(br 151
(br 152
(br 83
(k 7 11 0x1f678a2a089135514feb6fb93c5c8a93b24e5aea2fb8bc0cada969389b39ec69f8fb729a70f17e548912a6ea2a6722a53231c8b8a15fcfc5ece45888bc9d435106d498aac9d0f3daa4aa1b43c53250af4368f6a9122b30cf1b49c9d52246912c73394b29e4dc0c33e964e45daac9c38bc5162cda70b)
(k 8 14 0x729ce86bec5983eced9fc9d7e0bd8abb4bf63c2c24489136ea4c8c72fce73885f9123886726dd444885268e738d464e1329b132891c47717c7d9d68ab5c72afe7f171a6728c735c6b93e214e3179f8b545dce2d4a92f4c727f172247d93f8bacc9b0f058bee4e2d4e78787d889adc9c818fb11258dd64e8b206759272a5633f1129383edae71758fb2ac328e2bf81d462f49045b1e160991d6a7a2e16bf8184d8785e9aeeb4546385f5fc0c4489b0f8bcdc49e2e8a85456252d66cf2a2c70912a4ca4fce2bf818b3224698e58ba3c41686699533f17ae78788bb3cbf16644b1e1725))
(br 120
(k 7 10 0x18f0b1266b887a4d8e1fdce08f0b4fc5c22cd38693e6bc1473a264ad3b3ee2f4d22e094a2e070b5f855c5daeeb25aaa8aba18718f8e78788fc5c958958bca61626b170ab409c445a6c4492a3948b4b54f0b0815eb4e1a0b0d0d16a89c44597a9b16a8b94f0b34e0acf)
(br 160
(k 8 12 0x21eb30cf85b9517434435123a8cf2ccc73951ab110d6790d8a886c553244917225421d667cd48bb95625521a45e4e45dca22eb3116a592755b3e061a6e522634dff0d0e31711721c4c8da6731e87038adcc1c442d66750eba1ab68987a2e2cccf206eb8f82cdf72717a3d8a16796631cb3588c70bab344c3c56e2e2248bb3cbf85bae3211258cfc1d6168bacc588b138b3e1b5d10f2162fe1b3f3d90f434d72068782e48f3f85b1d123fd0d0f6438d721dff0f25a4fe4b1722e49d7e4958f0b5982ae4f130a1728b393c2c4a90d4188d8991f27eb39290d38c0c599135089b2cc9fb5e4a26e1b0f67859a4b0f19f130a1679294fd355fc2c495662848f679af17758ff18f0b0c789cfc39da685c347f90b5f90b21d9e1c49b24b0b63c0c9d85c9fc71559d624ab32e53633cbf0b9238e2c785c5e2a81)
(br 140
(k 8 14 0x5cacc891668d0b346a0aa918e33cea0d73dcfccf3adda33cab0ed8aaf43ae2e3accf858bd7fd7505a89c49fa929c87facec21323a97b3f03b9ae53bfcea1b4471950eb317785b3c8589f8bbaeba35c27d671782a447690d2f4e519e8b31c53acc539da29df73f0899f96667c5ee610b3b4da44cfc43acc42cf636906cf172ebae843acc87b3c3fc99aca73150a75990d94d843fd0b539f649ceb8bd44aa45e0aa1152638ff598e74fccf868890f73f14e4fb3c1d47da171733e7eb3878d71ae11e858ba7dd6b1)
(br 156
(k 7 12 0x414eb20acf20b5122685843d9f0d4c8d34343ad2b69c3d0b5a9f6434d73ec639ae6d0fb5f9aeeb21a878c785acc878d32d62626616cfb085f99e63c2c998cf5ac4c33ce735d6a4addb15a8a04968ed878bd2a62a49cd38687dcfd0d5761621ea922635cb387b4c59a1b0b82a4467a1e224b333e1a544738cf39d3253b4e2a4fc19d16cf31c2cccf2aabaa785844c3e0aa1)
(k 8 13 0x69a4f1345467c0c8993324e9986a2e2cccf81a848191740d1a22eb354ac45490b19e53c0c5399f0d2a31750875c5c59aa489a2e85b9562550b34893f0a785b3e06142bd2fcd775c144359e18e8922f3f0d389a16cf728434c767c4c166b567c2c55859afccf85c5e4e2173f1174952d19c6f6386722d7eb3113468ab938a5c9616cf81867c4c8193f5fc2c9fa5a679af177588d26d0b34c19e5fc2c9b2a4d34c93f92dc40892866f172e94b92d462a81))))))
(br 146
(br 139
(br 120
(k 6 12 0x6399e73a245a92b5125a17675a767da245d9d67da54ce2a32939d1633c89729fc2648119f532b840a5ccf738438ba89205629b24ea89294589733d6239c98a7c43d1e4abac975d8bb4a5668d)
(br 152
(k 7 12 0x11e53a343951a89039493151cb5146932395127116a1f6b32d472af6a2811661c8e53889395d1240c59c3ce5468225f7270de4f89f4499f03a8ac44691542c43ac4e23ac4da5cb340aa42ac8a2f4ae7383ad3e65548e70bb329bd3614e4557e4fd666517a5d9c51a40c81ca493a1ee70bd3385d969361691)
(k 8 12 0x3946b9672d13ebc9da27d133f27e1ca5d1ca8d35ca49fa2a8111a1668d06b46a26067588591a6b0e52ea5d220b3afc0d021d659a3427cb346a244fdf64792e40d9e35dd67114d2264e2164face064fdd6918cd44a191e1747d8ff27e07514488f27c8b6789f35c1553ebb23c4ed5b4f88d37844d6cfb2bcfd661fe4f837cfd660d68967c0e52b10729959e5991229c9b13e8f2cc7585fd259e599ac1fcd64f8b9458ee9910f4b51a9aa24c23ec4552a31ccf47c4abed12550bb23d1a7588b11e8d0ab8aa559e254c7449ac46855a3d1f4a88f72a5ce247c9fbecb31361bd2a1c57a22a75af44d9d6e52e867afcb3469ac2ccba2cc8a1bd2a11e5d72a5d2240d0f4fc2ad1e9717e43e868f90f6b92747b3c5464e9693b3ee7eb31666b91eeb0359675758e527393b26cfb9f88d26c5a8927147c550341)))
(br 115
(k 7 10 0x44cabc2c254895dc3c4a909455f62769711e8fa262611240a6a878790f12eb922abf8591343d0b67b1c859318782068298c3d9e13b9399c5064e8b262d3030d44a8a44d623e4790d0298d4c26cce5fcfe2abd)
(br 127
(k 8 13 0xbd22aa91670b166d315269ca449d155e88559a061bc7b27e7f1924e4fd153f9522ce162a652810d79f8e54b86bc0c85b959e25249c9ad324e8159d84468bd2cda6226cf2072985846c0c8c9a64a6165251ab30f621d66a92f4c22a45f9566bc0ce510b67af4e22a69fc550b22a234a981a172940d44234a98186b93e54cfca1a7687a4e4152922494a34a99face32b102aa5435d9e8187840c3c40cfc4654334e1e21c7b2c4612064f4959850cd66b858a349159d246b86b48a546785fb3dae4fd6681818cf1fc2ccbb8aa34d319e59c2dcb41)
(k 8 12 0xd731d3f9dc548fc4c8fc0c07f1ae5540d05570f18e6b9098f88f875c0e6ebf35d560b19fb5c226a6167099dc7c34ea70f4fc148f848902102b335e7f418789527cbd8985f94e2c44692a42502bf6b86bd2cb5a86a5bae3f0344e521c49f2cc811198198e34d6691087a3f533887f21e9b40af43890f4dac60acf0b325c98966a7878eb43d271d6878fb4c4b393cd449e620cea8ca52775967035f88fcc5131318fa1f0510298af48a909988894c63f296390f12b2b24e53c0c29d62e50d33966e9394ebd12a2550221e93a2562c718e93acd9f0b))))
(br 133
(k 8 12 0x12b2cc4492a5c92e9ba7c59a6e132e52523aacd2eff1662633f5e872c54868bd50cfc37acdfea70999f94e42447cae991d645450a9c75a2a999faf66e1ed3f13f98af4204a19fa630d06f3aace4ebf1424a96a1171f23ea15e8955984352ab54b8a1142e517e4a942bd9b85097e5ac3428516bd06714f409bd2a2face4e08b50af44a91248acd4ecf024e7b263155fcfd5229c8913f8a99ebf8693f05fc9e7e7b02fe7f313893f22ca750c545388b38853a6e93a2d42cf5eb9c9389f1726f9f82cd030908184bb63e122509526d17437836a842eae49584a065206f50cfc2865698c3e0a27e9109557522254e2bf057409e23ed1f38ae43b65a584ed3ee7e4088aa7f5f388878579fa9e62a93a88a89122a959fbb493a7e10250cfe2a8b5e8952f450a9d9ec7)
(k 8 14 0x22afb021d8f099dc7c2f6824d53e11e6baaea70f0c789816644a7da62265b5387c140e3418f83892b4a8bd0e32b268a72548917a719fd061e1425061b1f1a60ab5393c4e524fca1a6a2cca769c3e0acf09daa58e52d294d43691220e2a2f4b51c59f3b8681ed8f0926b0d1520eaa963c55f623269c5445a12c72522a4d39dc34548bf5097a67cd626224b913644aec28489388755cb1c9faf40f64db1d725e8a15dcd61ee713f25e3282a1a4b61e4353f25e2a2f47dacda60958689ba3f518a9fc9fa2a59aa44b61e3962622493acc2256acf868b51bc86a7f2921b3347e2ad34095325686d045997a86c9c12729cdf3f598b333ca9c557a22a9529e1a455ca7f0e71edf621c7b53aa486a2a4c9f6d35087b12eab33c9faa49392767af4e52824f67e49d9f0d11f5e8e71a7418691f4cc3dbec69a874172c54e2ff)))))
(br 141
(br 76
(br 83
(k 8 13 0x1df091de972662a61e4bcc342cdb3f10f9fa1a0db3f5e9df2309b34d0b4f90b48dde21669a7c36bbce52a6522a4859ce6d04d368fa9f8ca44234f613e91a2f45338ef1de3be7242ce78caf491a2a9f0713da54e64b8e73b491a5ea2a6b8120a61115a68ed9a90b45e7b0927e95a2e42d097789f2fe07291ce939239a93f8592977ce4daa1073a166d9c873a16ef4b82aa7cbd22e829b69a4d439c2d331ce85c3c892b66ba5c42e7242cc39aa526d9f821f3d86af44f4fa6ba1a9f21aef91bc48b97e0353d8e75d9b5de244618a15d9b44d4f2488ef1e33536cf53e24694c253505b859ce8327e7b9ce25c7316e2e23416c7d85cf61ec3548794cc8b9de5b09a9df2342e7a44c3c8792f1ecce25e73bece639d175d9b57b31)
(br 95
(k 7 11 0x11740c97986919ce22b098b894a2a6d3ae168b27214d3dc64c20e73dcda7b25ceb94bbc899d6849159892345c818819aebf294889aa068aa848a8f6610c25c90346a46320b9458f66d43c35a446bbae160f74d122122bb9ecc487923233adde9f1399aa121d6bd2123a8c21f6527bb090b39c859ce8c90b40e536121673c7d220e24188377cf49e8efb293d4fa2e4f6166b0f661916419d662a9)
(k 8 13 0x2464bbbc2d5de548ef5eb9c28485cc61e185ce26c8f3bc4db9d6a9f0952a536464d313426a6c3d9a6832553e1315a9ec5aa24978989be2e85bac26a528c9421b4894f6629f5eb5c4789b4f89f54b0c48c4b91f177b848a5dde4649508ca84debd142252a14bbbdce3bc73a2e77cf49c8c22131739e66287294d4d346494bbcda3b50545d2387a848b898c5d3645d0f9a9a626244c5ddef11a677886b9d174d9433bc48ce747cdb195ca453ebb)))
(br 71
(br 139
(k 8 13 0x8d2a41051a26c8d5a89b23562548b11f69b2a49a11a5ea6cb11ce58aa4e22c4599628d17a599622c552fb928a1123270e75e962939c4af8e2093389b4921b4639c6a214992904713ca3446a9a27c7dac64a126b138aa54e0deb52c4245624faec9e8a71955746acddf3114391a7a8a846acc46952a127a5462a714a898a1eb37781069a1743ed3662b112e36a849e8b145446b5c36bb6627153c245e89f2ec4f936c35a85f13e6bc94ef5888d1364d11b2524e46a541853e3ad572456250d4946bbd6625453563270b52126da690f92a34a6bbcaca62226922f4b5a89c54ef1)
(br 115
(k 7 12 0xc713e548a72fc895e8b50b54492ea7778b11529763c4c2a4b18cc3c3693e638b177c24588fb549359290f3ee9226aa921ebd4354e27c9dad443562425524ed6ac706d5a85a9c61a2f61ea777cc40db0943d5213e4d54f0f5e8c32d42fd528325469986710e25496f8c9a6a78690f2d49d93187a9ddf2313e1527153869ad44bd4ea9958a929c9cad61a17aa10814c471afaa2b513b4be72a693b38aa58f15)
(k 8 15 0x408e227c5354f2f17a0c33f4f967478c89f2cc2a67e59d1e130f0a75e93ed7059d1e32204619c497871a3c661e534539633b0a74692a1c562c384b1c2cc870b1639ee1229e5eef18e598eb4fcb30f62a486c6562c79d89b34cb30c71a6d73da9a6101352230830c64dac71a6d79f9662327b9ae83495d73b4f8a914ec70a95397e27dae24c4d8912c632544a4985527b63cfc5484dad45aac441aa58eeb1f653ace5e0a750a7c58acc5091958b1d87052323ad52152fb14254c264e1052f53e6702c662e525461d253e4d4950c261d2566870e5136b361a5ca483daf446accc39a9a64253154a9e1e254a908354a7c4faec26949244f14aacc5490f14278af418c8758acc87a7e6aa77b882ad4b12a4525361ed4ebd08ca457a215099a91916ad386a7dae1253b50eb31e211b652c69298a9c5a893cc4f153c35df23)))
(br 79
(k 8 14 0x8d34cef20c779a634e7a95105639aea6a46758c74152918e82c648b9af49489e2146629b26a8590b7288350884a0c48d05aea6aa493541c650b6bac49892247d2a20a8ba449a9cab14c5124ed17137051a69544c73a2eef50aec3bd224f495129186331307b3acc2ef50afc858adc2ced2474d41482a46424f12461697262186929aa0a76a1e1e42d056b9057b8439ef230eb2529da452f0b7795f20b512350b1d61ccebab9294c522ef25284a624d65648d3121f09112184ce39bc6ae4a53148d6c2eeae42cef48afe2eb3)
(k 8 12 0x1dee721673a2ec7049bac17e2e859273120a9795f535054c61e7b6382a29561c5c82a2e21e4fea298a4616c71098ba16ef4bad44b8eb25d8e3bc73986971ce61b1d761bcc325c75a1c2132921dde7b5fa844b9ca22c1431777a5d7620a85a2ceb08bd44e544a4c42d175c90b4489eb0d1750a5d8eb10f73d90b4a85265e5090b4a9edae2167b076cbcf6292186be5f61a6c94a2e828769864faf8da4169293638a4bdcef1ae77a6c4bd8e77a848ba461df233da5e61a550e0b982cec879de468d743cef58c8c789273bd6246c5c82878a25190ea9b2361ec3105878c39f9de262918b8c3af88b88bbbd26913691722e498deef78c2d2eb3))))
(br 76
(br 151
(br 120
(k 8 12 0xfe81a1e25616cf21689b4c33d3eb912a8693e3bd0b10d9390377a4c86a168b67886b9c9f1177593143512ef61ad41315ea6e1e7b8f740c7bc5c2f6461dc9f2f6630f9a90d40d17938819ef0544c1edee56d4b3fc35de10d678bd98c0c9a84d8e6bd98c3e1669a9c21e7bc340fe7724e6d53c0c87a4e7b87b9b54f17988d709a99e1e7b9a69f91849d7f0324e4fc5dd6053c2e53032531709b878ce49d163fc359eab)
(br 152
(k 8 13 0x35c3fb3c8189b8784dc3cd77590b455031370f69a7c7393e10f4dbadae61aa47790234c55448eb1d64550f69a3d3e08977bad0f3dd8643c77b4c1de1e216bd45dd6d74dad481a1e7588b207371d6ef5081ecff2711541c0c4fcf70f23e42e523aa2aeb54afc22e1a12547a2e2e0cf8ac5dd6103170793ba2e6baa48b8fe45447934ce9f878791154dc5ccf26e38a6a5488b22a7933e1693afe0633cd76992935c8ba3deeab21a859a61fc85a7e911571fd5642d3e21693aacda49c67c2d7a7917ea934e062ac1fd569f1de40c12cff17559b41b5f6a97b92734c869dc9a8792453630c619fc73859a69f09b9c93f4e4e649d0b3caf40fe2d9e467b182a8a273216679f9ee69aa61ea7)
(br 160
(k 8 14 0xd7206879d6185361548698516cf133107030614dc3c4193618542eb6790f454509af0b69a7c4590b3bdd60cf8192742e2a252ef75a2d42bf1ce0ce551843f93f3bda61d693c2d169b08b8186775a1e9f6786720645d038a90b75a2d7eb922e0678a84199c7367c2e06455ee19f036988bbdc6791521acf85c0eae4647bc34819a7159987b1cab913542ce628e2a98536bd27e3c9ca26d3ec387a9c81887cad0d09f879eee59192721a1fcd394c0c86c3d9e43cf706d50b94698869c4a185c0c5c9421e48b3dce3178a887a2ae50b39dd275f90b67c0c35e9e23dee4553f1775aac3ac9b2553e1d69f23e86bdd5611e4fc3ceb1de86bdd8621e7b224eb6b91920727206ef34c20e06879a61ae8375a7c86a2e1c47781aad9eb5)
(br 176
(k 7 12 0x2f4ef24e8792743d9f0d0739ec0e6699b54f0b9f893c4d0b08b509725a89155d7e49cd35594f03678939a65f9df130bf81a7f0b75ca434c8b1def79188b3dc42d4e499166d152508b92fcb53089f21ebf489ee7e39472c3d9e10b5f986a9394308bf50bbdd719)
(k 8 15 0x2569fc3c5f9ae509deeb1a642c26caad35e9cb151025e875aa4bd20913a489b1564dc5d0b47d7222c39d7ad312b8abdc8a8efa699f03256819378b869af4bf77bad432926617b1569889455ee14e5f98667cd61e3945fbbdd60a9759cb5513f75d743dc479aeeb94d252319045c2d131171710b3bd1672abe69a9703678819a6a5c2e7e45cc30ab3f936549a6818a893c4c619571714b4dd9e5f9ae77c2dd61ae1deeb50c2c408e22d5a61ca9fc2c2eb4cc350c5443d9f0d9c8e5156f73bc3949ca2e4e49da629cc32adef5729a6793930d128ac3c619deeb24e758728bf33d172743c55bde8e3dceb77a463371)))))
(br 120
(k 6 9 0x55c0c8989f156e53be1f2321e29c53c4c539770f77b9c43e6a35c47cd79a9a69f8188907f61ad43ea9ddf0514e2e6f21d667c0e522d477b0c7388f19d634faec4b8fb3f89f394955da9d1317)
(br 152
(k 8 12 0x7955c3c11255a2e4e2ac9f758488f29f87c5c27dae6797645d564dd174d5270793b8cf0b2169f5f89a8a2cdca7c3e169f53c0c1229dcde0639e1e21e8ba3c895a833a7e6993e3bc3c9ac254eef1ae5d99e42c3109b8188f26e1e43da69111a268eb3e9e53e2068799c9382f8f70b81935879e54ebd10934cef8787589f81afc758a781bbc3ec3e0a2fc35cbf938d729c53a7e1f351275f90f5390f6bc0c5f90f53bbe162072917e53c562ea9)
(br 160
(k 8 12 0x42c7f8959cacf85845b3c53976898bc9c33c91bbe262d4bb2acfb8b827d7a72b3cef2fc27d7ad785bac5d94e156539aeff3d893afc5ab5c6bc5dd61125c984a7122ab117a188b8f9aeb567c0c5a94e55847a9dde2929a9853e1aeb52068baad021e43ccf44d4ef91a7e7b33c5a976894a87f1843d9d6790614f94e6728e6ba162ec30a6dced35e85e9f46172c3ca188a15645458ab0a723c86bb4a9022fca709f5f94e4523e9515642d7e81818bb2fc3096acf09a1acc29f1763fa9d7a2e4ab0ff0e7177da9dcb15)
(k 8 13 0xe72262a44daf469bbce587c8c4fcd387a2aff45c75a0626cbf2e51640da672c2c7588f8a9374fcef81ca439c9f5367e72aba9c89fbec4fa4e8789f7f9ce8f8ac649f9574fe0645433e17270ef8989bbbcd785bac27ca99fc3e722e47da16919ce7f20677ad50f84a0448d0539e2617e779aeeb85814e5f9af233fe7ea90d38f8d347bbe1e0a987bb45f93e23dde3fd0b33e0672986323fd0b1ae778ef8991f35e16eb1de7f82fca79dd5d3f67a3e3accf6bc0e523bd034143bce567c2d230ef4b8b567881becd73da061361)))))
(br 88
(k 8 14 0x31ccf39c2aca959bfc559ce31d9f130ab4b9666785d956972cccf8ca6219e8b2ec5999eab7f855a2cc77dc5c4598e31c9b12e5d8cf63bbe0a24f170978b91793b1c45d76639174bbbe26f105599f2712ebb1f6c78bb943959e1764bc15de0a5b3d3b4bbbdce23e1949d9f5df0519ee763c244f9ca549de3bce718e77c142a4e5558c7395f717988ef3944f9caa71174faec768fb2ee2ec7448ef0e6e52a44392da68a982b1cf60a79198d051363bd77171363895248dcaab4b8a717687152ab12d19e82ed232ff1361955252ddf0511248ca1aacbb0ab3cbee624b4228b3758c83b49a1ccca9b3ec19d223c952ab2a6bba48fb26cab78c5d670f)
(br 120
(k 7 10 0x11f39c679ae73c8c29dde18eb573c4c5a94e13663176875989f0ceb33955629dcf0f11f43d6613eb3778b3087b0d2f4db1c67926979864fbbd6b051de1e4614692a2351208d27d12bb5388127c7da543ac5392ac7a889fa261e8d598955594920a4990226c811642c9033f46a25290ab4b88d27cab75853a35f682d456b17)
(br 72
(k 8 14 0xe53b4e719e35e4673c5431c5d98f318a8b316741152539661352f55cc64e2a48aaa2ab75c5c2ae4e2cc5387b548cf5586990b5122567278c86f4cd272ec157418b8ab72a5e2aff073b1d171ec81232779a69f5a8ef31c9f22ebb5387b18e6345d5218ea918e69a7d7a24f2b129679fee50cf939d71755c4c2d5de47d66548d713e97b1c549574fbbc4fea31775c1421cab2f5fe34c53acc54a1c339a695aac39d36bd9184dd0cef34c5e952ed13e898288abfd1729aa393fb0bb6321de5e9cb230ee9f9df0509b39c4da7d121762b1798863b9c69a7ca3a463edfeb3149255663bd4e8703b88a6f27d7631d6627c54c894faec524814facd371711739d361a6bb1129b4faf43fcd32688125e5628ed33b57a0bd4dcf4378bd20537158b88ba473d0fe45d371572aae830f)
(br 64
(k 7 11 0x45d8620a89b1d173bd9e22a67b1ceb1d6ef4fad4459f675a0a48d1712e45bfe2a10c675844b8fe3ecce22b173cd043eceb8bcc61e21f2384acc99a4e25e1e45dd649d172f4feab0978aa4e879d663a1222e7fc548b9277facc135fe9722ec73aea243d09b08778fb63a1f0521e8ac5e62a9)
(k 8 13 0x779e443d3e4551717b0f53a248b843d175d9e53e43c5dc5d4e8d22a2ac43cf67d8289f1f4126fb8aa362ea9077c5e1e43d17758c7538c745ca722e8489b87d1c87a12ef59844a9c2362e82873c3e82c7282b31057588aa350fa0a7d6a31c63cfc8b9ff150d37facc4be0a8bbad526111739cc3778a4c5ca4b9c87a0a7b6392345c8aa1ee75e8cf08d67bbc73b1c45463d451b174b812e61a62bb8bb1c235de45d8eb510943cf639c72bfca8c5d2e679171ce7fa2e978aa5489845a247dd45318b844c5dca45d318a83dbbc3d9773187af54e19e7f9151da978789743d1516a75d462e951234c61e1fe8bad62abd55843cbc6baac639d7050ab75c5c2fcd33d956ff226879131570f426461ecab7fd848bcc55271)))))))))))))
(br 120
(br 86
(br 119
(br 115
(br 134
(k 7 10 0x12513b2340c254594d9fc85a2e9193d8da5c4fe4a9785053d3aad6368b0931ec7f12f36a2e7ebf0b61363dc8c4d95b3dc9cfe4952f45b0c418614e452cbd36227412832328285ce450512504655285191cbd1649c9dc9481cbc4ba5e1864b233db1c458f625e3a46d1d28b23318a72374108ba2c8cea25c8b24683a6e2e1fc91a7c4d93d3da5e76d3)
(k 8 13 0x11b13645b1c60a370f18629da70720650e1745036c6cc31824bb4cc73a94d1022cca50a07560d05294a89741d6b090f625c25e268bb4eae55d439988da9e1614abf236a781826d2a971fc1ed2e45c7f4db4cc383852c2445c2d8f2d0b211f1b084c9cf7434a884a14b523643d0ba1a567a0959996b1b42c538f652c0eab1d0fe63a9a46d291a73b4b83fced4a12a40ca58210e899ec9b14525536c707b3f88723d82c38787b3041ed4e590a760a9a7d8191b1f43f87f4d964c312e0fe594db4e0f25))
(br 73
(k 8 12 0x859d442ce64b8b5485174321e426368f08d9cc8b25e42414da7d10542cda46d272173f4490f22d4a49d1b42d2e43d2724e96a931b91c344be0a46e162128112f82a168ba190f42425e7f0b24a378879ee13053e89da168da949d9258288da5e173f86afc12345c364e0e72b42e1e109a1a268b0fb3b28697c35ee4950b11f0575b0c1b517848a742497a87170fe1124bcee424bd1775c960a25c4bced0524e5dd2726d4f2324650d1b52c5e1ad321a54e1e9193b3ae2e25c8b0639ebae1626c8b3ac7b4354982891a0a8ba2c25e1281cec458ce4bc2e8649c4ee4f094150f40c8b9174dd4782bae4a4250348c4bc2c96c5e36b3)
(br 129
(k 6 11 0x8eafc3d9258eacc5a4e62d91624b1d758eb6391d538c7059aaa1a4360aa73dcbc3ae5e29e4a3acab8b33accf3b2aa0c30d529d72f82a7c27cce5f89b639550b91bce648430972733dd0c96c354f0b)
(br 66
(k 8 12 0x10f16647c8d9ef3b4fc2413e3dace1e4b42968dced672583c8c5f98e116b31667b918294eb438f6c72fe5e1ec97bac4d90f3dcf675acca48a4cce5e1d75792b4d3f0508d9d6634b91b294eb49426c4bcb2eb82d253e46c9f22d7e24e69a3692c744b882d24de5250eb11368d9254b5d69f59c5c3789693b9ec6c9ebad3e27a9f1bd2e425175f845c858f0b0c73dceb8ea4a31cf78290b49509b890b90882a176111e814865a494908a53f93f0b08f24a59b8a4305ab821e4a94c3d071ee4961f1709b1d69f2c9231ee75c5d075990f12f33a5ac7246258c2eb47c1692c3)
(k 7 11 0xc703de0aa731cf72f082a3d664150d20a5953892c1493c358e4342ca0a49e1aa743c8c4d89198283a9d0e20e8da9c53b4ca09a6b337c5c4b83ac6d4e25c3ae5ea1a2c4492f3d87b9187583a9d8f0b1ee42d8e49cf70f660a2ceb4e883b1d36c312e4f8eb20a86c8c7583f12175cbd370b6390545c26cfe4bc2c8b96d671f)))))
(br 105
(br 115
(k 8 12 0x515574fc2c3f9555188d89b0dea383cb440c75254a8a28fe51ce52f44525459492131b445254fc5c11745378813f86b9fc8e9b43fa5e8b539114c4214989e47ba28a51ecff254fc0c4bd1625c9f9289327c8993985a5e8b538496469f2474f2264a87b9290b46d07538954bd7cc60df4142429491d162228e5e8b09fd05119587f1b489a2e5e26c5165e8b91a9cea1bc7f21292a5c98a8ca29468d8448c27f28e4a9f9d81d68a3f9458887f928a7979468b2924bd1ba08974e851d2437d05129514a8887d1e489928a38da7e2f0d)
(br 79
(k 8 13 0x8f92591a1a425251258fa4e0a097c954982cad211270d888850f63fc949d81ecff3b92c14277259bc4606d709dc3453c0e3a4ad1f25e99c360a26f0325e99a770d88bdc20a79a487d1e47f928a546c4491f529674914e8dcc43c916448ff258194503acbe81226921b54f05112a508986a543292a25ceb3e9132549881cdc44a529cc4c42d039ba273105988a5a4ac2c92f44c4c8d96f7597e0b4913f2c85928c448c2eba487f81c950b17)
(k 8 12 0x2171710b379110de8555acc4452359a3c4bc98a2283c0c38c34b355855acd1e2cc49c344592644557174bbdc24d2a44428a8b1b65e938692f0752961a9525f11036ac65e4352a938b883aad0b0c6254de23a6d9f8a798cab3fc5c4a816e8a90a2c869b52622ca491daa87f22c9398893869b5572f81a9c8683face4606d0ea8b4165e91c348ea230349921092c7e0a11642c7e22b323a22e5e918afa2e224bc4592a92c7d270d558950fea712a18283a55362922a67f9292a9b599bc22e222049528697a2e3e26c4a9bd0aab0de27286a8cfe24a88a8c1b60b438f840c14519024a8db0d97a4e2ed7)))
(br 133
(br 99
(k 8 14 0x815194f3112b0721a79a2e21aa7839fc434f68bafc4d923294eb4584ac1c86a954f2f1463fa0e2265ca6e5e4bd074a8a1a6cc625c2d5367f26c7c29d2e23eeb45875a294525697a3f5d1170d528268eb6113e07e94964991e4fe2647538cf4388f248d073ac352b1112f2830d5284a9bd667590f07b53cbe630312e4d9164753d4c53e23a55d2b96d5482a8a3ce5b318b890a6c9e92f41eaa98a7d8628b1127288c75f68501d4f345cb4ae84cd0d2b1db0822e5b5b08b9689b8ecfeaa0713cd163cd2e4b4a1ca51d3dcfca1c8e7a146811475d15d205361bd474302fcfc7f45bce6208b26cfe22cbf5b12e3cd17130f622cea44a561ae7)
(br 95
(k 8 12 0x2549709f3392e8512e931454b8fe444a3939274461f2b1464c63622c7f8f88b28dce13193a8e5b1725a9e91f25b3114e93cf6ca4b42549f25d0b3f2869783abae228ba2846e2f2d1664b89975c7eaa25ca745d1f82c8424e864dce727e60a9ec225b371d72f1d60ba7f8b9ce4fd4f43aa8a31465f39d372e451c6c415732f0ea9093e1470536a9e63030a573888c9ce724e9728e2649c938e781ddc3fa0673cfd2a22e9fa4f2d24f1128a4fd4593c0c28e629fb9d4f0d)
(k 7 12 0x4451f87a548b96a214de414558de8512b111d69387acc12eb98f9059b8b998929236aba5690a144292b119e8eb28c9f9d698a142add686a632f20696a6286c6e2e0c3909314b62e8583a7ce7117052c362f2f4a8a313f572624ac3d261234aa0f2124f0d8890f14645c5c46d1651c35ce4b52b08ec3ec34312d4767f5522296c349f9ce87a3620a6d97cc606a7)))
(br 147
(br 115
(k 7 10 0x2aa9284db5d2a2ab134c52545c5c1ecfe1fca54d87d236931258da8c4951228d8246d2598a2d7f031160fe7b25d2a222754ed1751846d263dcfc254fea55f8929fc9787b2968a514da23d6a3fa2d870d12b478959ec45cf29b87852a629b81892a042964b7127a2947b92a561208f9da0ca327288a5e8b27a3086152897a226525e8ba7691d5cea9b18625e8922275a7a12929ee1ac7)
(br 129
(k 7 12 0x1bd476b97e9314e5faac2961a1d6bf0f6c792cbc63897b1c1172597afc7da9d0e25ea70de17c6fa3b5c7da1a28e4a2c2fb97afd261fc4a9434beaa8689592afc1c49521a6d97a9d571d2528894915731979624bd319689529e3a0a731842afca74988b274d731ca7378b30eb2aea2a53f914b48c7a8844d05514ac746388953ac64b17)
(k 8 14 0x13b2ad11109445aef30929549d87879c960e44517211258885fcb47d8c13ac75cedaf2540929444519d695cb47dc744461e2fd3b7dc952b1712529556116a7918c32c62e35c13c6322df64fe4a24ad711b9fafe7617e55c963f1d0d729cbf2286f26e5e22d868e96317499230eb45183251ae144612c54ea50e229d364744b97e1ecab53d953a9588c342ae3e9da1e11baf9569da4e1a10949c3c1fe5b079182565ad72428fa4a96c1d0f7983ed258e9864956285262a487f0cf0f928892c61a938b899a2e61d242c54a4ac349d8b14b84a9e445cfea56b861186791c57f2588acc4a8c3838c345e1a8f91d2c70f25a4b5e707428a4d14b28a2c5d234587541e5b0d27622de6255494354a45cc30e23c951594a53fbcd6630e0e2770729a25dae2556647bccf675c9622c7)))
(br 77
(br 99
(k 8 13 0x11ea1d044291e40e871d11d7d91d8f93720a84a1b1f43e4624a88a074111f1f703a1c762e54486a94a8a06eb97a1c21296d7c96d3d0f20e16b4987a164609ea5b435460e265d71121a23aeba191da8c0e5e7b0aa4a89da97073ac14e5925453d26a3233c8afca41e509af91d189848ba2226f17838a70626197d4606033db61e8395c818758f725828eb29622151a684752c9505839850a9f25e83897d251324afb22e82a5297c3c5252d97c1d0a1c48b859526464960e790fea521e3fa5e8588b0c4b94a8b8a5898950439fd4d5c495a8a5325919254c41e6924092b4127e12b1d29a268c325a19ec1364a48e7a256536d878a1c94a510fa1a5f318181ee5f0f45d1f27a294c245d1f12b233ad0e1ae7)
(br 115
(k 6 8 0x28c27e0f1b09592c3c27cfe5188ba36a74b93f46d1623687a56870d1434352a46c4ecff2524a4f916a513f0ff3b92c1daf03)
(br 107
(k 8 10 0x3cd0712591c3c22d03052468788b21f258891b43c8b2d60b4921e1d6228e8f34590f4156643c4f9171124a5a93e45c16db2120a2cd07969092563e0e31f14f2d9884860b2d47c97a824f89587c464a23675a5b072361035175c1414b254a8b159c3e93170fe51879cbd2312b1f2231743cb62cd270d1373da2283823afb3d9fc2563a3d9bc9b91141cfe9f9d91b0e24a94f430de0fe87d0d0f2509321c8192ac483a7e2f03)
(k 8 12 0x2a688a462c5e6b3033d4e222426791879216be9f16608587a368197c3fa9442bac444e63f888c3ceb09dc96af03b691b3ac92925aba3703a8acd3f170a38b87b4a8a99fc951f4b125a30e0a2c448d3b30e928b9364a8f598eb132309fc1e47f928b51fe2f030ce618a8964fe0ff1724b034848ba0b4930a153f0710d8893e43491c449f8789f13f0711d4aaa32f8184acb499887c950d4a93f1111d4a9314fc0e2ea7))))
(br 161
(br 63
(k 8 15 0xf743c43d4e3cdaf110f3878a78386bc4517211ee23e879eebf1073de22a72d8f749c3424c7da5449a2d7e53849582bf14a9fa2d571722e21c12cfb12b82a2ceb43cbc414da4494b175f8fb22c8e86d829ed175381b4eb2965e870da52c5c1b65e1b62ea755c0c37887a5d5622ef749879c3c43e4679b5c81881c955717a091f43c43e46d723e81c5e3a206d72130721225b0979bdcf6b31034368240e3a4453b3792345c81a6e10d2e517238fa2f1d11675cbd0e41c83a144b94a49683117990d2470740c41cf79193741cf7798eb97c44f6c70b387888ccc5250a88c3e2e293054451725a2ce230d7b90d0919d7254c89952c458ec30a3146958b8950f6a713a7bb0e1a2569329c3d9099da8e0621c4bcec889038493b21e1a7b21286b0d8ee7)
(k 8 12 0x4b9112fb5c8790f889cea723a3ae22bf0bf498e751844c952a14982c7d1145c5c4b9ce1057ba1e931ee83c4451b9d4f0d08b97d2643d0e7395641443cbc1b497a2e0a28c9522e4b171d6879ae2262f1d0671bd46e75f90d12643c74558f70522e9505fc165e4fe2e8b53c0c24c49a234112655c752e17c6f10f92d04379ec8f89321c499be0645e1f1d6b90321ef308fa1f25ae92a21f25a4c4481a561ecc3a4c1418749829030ab42c3e4b175facc43883a1b2d79821e07254362e18c4b92f459bc97a1c45b0c1d4a52565a26ef343e4a43e46294eb979ee222763da5c435099d90f3da8dcec7))
(k 8 13 0x23e9f39c1d6d739d2b11055c45053ce3e0f38fc15116b899c45ee1f692bcd234460eb312347dce24a428a730c85a4c8c97c7e0a12d3dc8c96bce0e27a9529647d0739e6697c9497a4a4ecfb9b8eb83845a1c9da7e3f53132528a7bce4b2b23e19e46839d74988b1c88875bee3a13b9998e75c1e5a1d70711f4458e75bee4a1262674988a2c41eda27eae53aac31cf7a4cec444b224b1163bae0b17055cbe3e35c4a9ee3ed4e1eceb63cbe3a3dc2ce773741c41cc775cbe221d7253dc224b33ae4b411f6759571d2767d9d63dd572f11620e88cde7657dd655a7e2e4ad072ab2522e17c40a1e4b3104acf69f92b5dcf03)))))))
(br 92
(br 121
(k 8 13 0x908e251b5c4da1649c9b88b3c4452e5585f8e75dcd4c62fc4bb3e162ed1a45ce71ce8d92e45b3d369507baac46e16a35f887a4c988fb4f53146ce620a88cdc88c9d169b67af40ab9fc1d1f262a4c3d2e147355fb941376349e3e4ec9b9f9255045d9573549c378ba58a6c8d8875da342d4ed8fa624267b0b8788d49c9391a877b893a366f1ee415160d258c1449c252f3f09a9c445a36224d60b1f6b9350851e5370f10e6b90b9f91193a2d9eb310b9787b879354948d4a8934c9110e787c9441c73c5d1143ce3351099d90f3d917270499cf3f33e12226bb87a34aaa7a9aa0a98a223942e90a4ccfe430b4b873c5c44c3c84c9c485ca2561222d0998c2d46c7)
(br 81
(br 133
(k 7 12 0x2cce513146c96a3e2ccebaaa63398ba7c59939aa8bd988e52f4b317b3187a9c7d8954b893a2f2127c328ea4ea370313a9ca36bd988264ed5ecd445c848283aa2e6288c0dd6bf13b4b51f4452e1bd662f45ecbe62c712d7297a4b58e2f43b5ca4b62e970ed96b1c9a13f3189c1c4b9214d60e27cc710a4caf662e7)
(k 8 14 0x83c7c72898afd7a47d8e9320e5eaac98898aad7e26282afd7a41cbf729074450563cbc4468a1bdca1165e9cb6b82903112bb929454964e1356d494a89258e93197a1413526899ac5c838891ee624d4da43d094d58e4c5075eb9c4460687a0e1cb0f41d5620684c9c3ee22d709f5dc1e7620682afc4e9cb0f0fb7293f079785d9f637a9c22c21526e525ebd98afc5991612aeb49b5c55977071124e89d4a875c950941d11a8a7e2e42498c0c47d259dc1dce7f18e0f70320ebd21e43cf6c79782f444b1e62598854b92f83a1e2e254bd23e26a894261ec773a6c989660b14b8fb4395717838952cc4b5114595622482bac9549c5dae22f071179aaf5ced3))
(br 131
(br 61
(k 8 13 0x9d9279ac0c9ab9d230c734d7a34dce594b5858fb42dca31c6393ebd14f3ed7b0b09b13aa7a9e86989aee79ac8450cd79a8bd394b31339aa7c2ce6646c3accd4eef09f3e8989d54ec7919350fae585827cc746ec33518e18e9b2ae866b83fc8d0b59a546393ee576cb442863c247d4a85998e8518e234fa6b966959e85da7c29ea78190963d0c4fb5c4aacc29e065998efb9ac443948daf67217a5993f1b9a85998eed16642d3e639f65a29c44accd713e859a67d908638c788cb44dd3f53d664fdae2f68721b68ef35c4f8ed4dace923bcc709b63a143be26909dc4e8c776af6630519e738ab33c53936e781853bb5ca4c41f4e6d73ac4fdae7f2069b4f88890b231ae98cbc40c85b5b3c1f53e19efb4dced8e12a3490a7f0fe9f1369abb44dc1487885254fe206245a76b6787f4fc456725)
(br 76
(k 7 11 0x13e63ad495242e50bd9c92f3bc97b4d0b2a64fa176d9088fc8426d8e69af6630509f5e863bee164ec4faf44fc7e0a29cc727c9d34e222ad3b13ebd44431d365589f5d8ab69c7eda4bc8fb1c9f10e679564fc0c2754e4faf663351ce27c5ea3f0b11b26dde69a16e79082ee6a9f2f44d9764bb1e233d1564a92f7284dc5c4db3d8e31c4ec448d911759768d27627551888ee739fc7387f0ee678fa6d3f25)
(k 8 13 0x12517673a17313ecb30fb97a167390b72a445a8c722eb392843aee6a8d18e7283acdf1721c444df0b59a5c63a064bc8dae91718f2f067b1e4a5aa3477b9e921d4769663a8e75aa366a25b0b72882a457a9b026b1f4449ac2cfa97245665eaac42da61bc8722e22e41511a79be16975982d4fb63c2c8739c41497cd5253084acd5f6cf4d834d2ad713634d2acf04f4ff5316a8bc2c9da4eb159890c2d1772a5d5685)))
(br 76
(br 136
(k 7 11 0x2f487a7c6b9f6c71258b9175450b23e6bcd53e63a5c4a97a39cf759c5dc7cd74f945134755b447c3fbeea3250ce7bcf58f2311f4f881916ab42c9f5f88fc5c9f6b89ac7d8e2fcd725ec713a45cd7a8a7e4aeb23e1d49d47d6d9a90b9e88fadb3513e9598f3d18e0ff5134e0725b584e8c7b6cd463cf49a2169f09f2764b030554db1dcecf)
(br 146
(k 8 12 0x11720ac71ae768bf8b9ca4158eb2a4c7293e26b054258f3b1ae116cf4162e728973ad3e0cf4d9270f4249ac158f1f1574d95d3d8bb26c263174da7c5d8f61cc7711267059156867b4db1e1ee70a727e5e26aed2762e7389f0bb97b1c4fb5c5398e4fb9cf607f31c5cbf25e8bb1c8798e2be9aaec8b0d69b8ba7c4f98ee744897b1c639ae9f13f177586bcfc18e559a92aed0d6499161dc8b558ab69c5ca8893a1a4e69b9d9f03)
(k 8 13 0x4d4554eb1a7319ac0c72a6b0f0fb47c4ea7e29da7319a88193f49d162f5d6bf1a6a708b77b3c2a9cac7aac2c4c5f63ed3139e1e1566d1de7b1ce3bcd3aab3c26cab4296b3181c747592b44c5f98f0b34cfa17abf242efa19ae8f92144c4593e8922e09f81bbe42ebaa91734d0b0a731e1629cc72edde69c840ee559a717818bb31cd38fcd4459d60ff3f2754e1da7b6388769af6630527a4bc9f40c81d562e73853cc44c54e4bd546797e4f8e55392f3d8589f25445eaae52164f90327d9e40e633504bbbe1614e75255cf3d8484abbc728957793f3b0e55397e43cfb67af42ec3da7d6a1df231a65dcfc85b3d2ae717e4f8b59f99e214b598c0e3a2fc53b941ed4e5faf45ea7e0b1b)))
(br 136
(k 8 12 0xfb4db1c8184a916ab5f89b63bac21eab4a8d32ae2e24a1d66b8b916b163a5c42cd34590b3ed8e20c9717a932d649d0b908d342dd68b4e88b11d31a16955585ea2e63bec50d2f438ea8b4db3c3c90945c9a42cab5884aa1c878fe9323e3ed3d3faadee2364592a8723e4251787a4c43e3a47cd358aadae1f68712a6f21e47e2e936384d92549c7455c2cb167acc639d64ad036789f0a75e93ebf10b4fb9c42e564152581b3cfa39c4a97abf085c851629d7a116ab29e06cf19e4d92333d4ec7a18bf13729d1626aa781b3c2354e33d36c77d893a55030759bd2653b1c8d8fe9f6b8829fd2753c81b5c2ad055890926a85c6cbb10e5e956799ec3c1a693a2cfa4889b42863a6c879f67f4ab3d667b)
(k 7 9 0x3bc45c36b9dde9735c485164a97a4150b2169522e4f56a2d612ef4b9092f49510e8b4db3c738cf45ce77788b25e16bf12345dde48c499ef0523a4956317063779558bc2d2e48d176b834e3a85a5443a6d9eb3))))))
(br 134
(br 96
(br 74
(k 8 12 0x24e5d90b5f9b491a1625a7f79acc938f30decf4d9a685a8c24f1d6783f936779eccf978779ec939a69391a16a70fe8e8ef35e4650ca7a1335798bf8586ba4cf342ca3a0e9393245b3d461c488cbc2f5118eb3c888ef5e9272310733e224991b3bd7b0b53cf43bcbf859e60df1f8b8bf35d26132f31ae7b24c49b3d4622e85cb4678cf85c0c9a8cf43e4619f038e834eaf1785a4d4e8903f92d698bd4dc5c3fc2cde1a64dcbc40cb4c44b31d43881d84893d8631364bda68721e779ed761ec9306f8b99e6ba046b893a2e6f67a6c8b82062e6f67b4d469d)
(br 82
(k 7 11 0x34c1dcbd3f8772468baf50e45c779a685b3d16a70a75e8f345cee35ccf45a6c618a79183fccd1b49d236789b3be2e8f22e45e4e859debf07722ebd24c3187794e7f22e875e92f3ccb4a9255d43a0c5cee9b1de47c55987173ba3cc219e33df625cde3bd869b1ae678ef91a3c0774bc3d261debd9187f25c9385a9eca71)
(k 8 13 0x1de498cf3bd16a73eac4778ef4787f13f5262e775387f3bc3b8b28890b81a9cfa9d0c329d1226d620ef47926b12291f40c81bbc1f562770893bc74679861867f5389aa9c539fc53b4c9abbcfa454ec9406d8197aa74c84392661a5c0779ac3d264bccf19f0b81a9d120ef91d9429cef1d0fa678775f8973bc45ceebf5d8998691f55667a2e7710e3faf54f354e954448d70eecf22eef0f36b9de67d95620ee9b2254e3cd0b23e79a16895189b45c699df25216222a728d163bd948baf53a65111538fa1371d1df0b3cc4759e4da16a3049d0b67c0e3aa744840a6c33ca7205366514e33d174d84b94653b3e1648d1777a2562e5)))
(br 121
(br 133
(k 6 10 0xb545c599873f39c588255ce8fad52e51966cf146bf0cf588e724d6a2957e4ec5f13f4888924d4a715983dafc8b19ea31264bad4bb93f9dacd2ac7)
(br 77
(k 7 11 0x2b9631f11f2f61e518812cc589dcbd5d84aaccb51ecb113f3ba22c34bc1c266a38383d9fc8b28d660c2a325c3ba2d62cf16a23f1b5992527e99db562d70775196d4588b5e93f22d6a25cb5116a5618ad8e292871529dc5a94abd132950974a8a344aae254529c57b3520ea78448ff1748e7e4fc9d8787f5145a932958fdb576e7)
(br 154
(k 8 11 0x3da546b835d9e894bad45f97617e7b18ec344a9429525448b091b88cf46ba763da252ab30bf20d322fd3a264fa2942fcbb8fa65121cea3112b50893d946bf13f5fa2e4bd8e2227b838a5212a373aec47d119e912b34a9fc25cc739d2a2557a31c73897b1ce744aec25a56e12c747b0d4a0a528d7a4f425a8ca573a3c73a542ee3e19e97116a373a256a13f8fa5453cc347c1c29507438528db4f21d1ef709522ecad7558a511f13f8fd4d2b3d0c73dd1e4391f19e7b90f1b4ad941ecc3528c733cd74a8692d4c34ba256671)
(k 7 12 0x61a944ca4ab514f83aac5244798f2552afc5a873b0c4ca7292b1d4a8912224b655292530c31e4aa544acc264449ed7e1093da957627a44d048392b7b9ed66950b2a3d8e096a227b1ad8e8f618495cf6507773a257622c27ac75e83d8d6c773a3c8f895b1dce975a84a96abb07787a5d5633cb28b29867f52bdc48d25b28c324692d954ac721e5948a594d261a5d6671))))
(br 81
(br 56
(k 8 11 0x23aab45c2f65e25cb3126898ba9c2f4938ba5e85b1c14b17598a514b2734d56d70a525a95415562ec7b2ae5e2ac969a72f8b8b531c9697aa785c1c9da2e264a52243da568642444c5c9d8898ba966a2548b26a89135295131710f44a64449093b916755a8a71a68da945391b8bc1d7ae708b34d2a27a6908d9851e40d0e34d12a55991b2369389a22cd246e171f1170308da250242d1b4a916e75a839e8693ced0b2168ba4e73a2c4cd17528a2c5d2ad314a53932308b59e89b1168f1cea73ac6d7acf)
(br 105
(k 7 10 0x45d9e83a544f846d3e897390b1131721647e2e7739e0e22c8129c53853ce5258b88b29c45c95ce8967ac40754aa95ce8388b0c245a2e9b08b73814ceb398ba559ebd053c1e1620ea522493a0e956784fa4443ac49503394eb127669678774fa262eb3)
(k 8 11 0x6589afc32a9c16a73b3eb6899392654e890bf21673a9d3241c5fb3d3a12584a9453931216cf5fa74ca24f0b12f1712ee70978b8d749dcf5b24e8790f49dce17a7517a9d8b8e72232785b3c6789f9da2e25b3b7392d49e17074a93b1765fcbc49606cf0699da3f171330b09dcb5765ab9d127f20e14e5ec1c5e9ae639ee5e0eeb120e599948fa241dcbd2554e6f8b82f60ea707b97b1e16294890de23e362552e23c7f44d6c205353a913310b511784994ee5e896a127f1bd2b077385945c37a1273a2e92a048892773a2c4492ab30ea20488a74ca0de9d22c538e745cdf1b4aaf59e9b)))
(br 76
(br 68
(k 7 11 0x9db1c1fd161df2f63b9c3b83bcbcfebf12f63a36ab8cf1272f42e061dec373a9c28295738ef0aa8e9ce42c499ceef8da5d9e3dcef11e23e4e4d8fe22ddee76190b097a2d9e1de9b85c7d0323a3bc8fc2c33a6e5e9307b22c9b8e845bbcaf9de93a6e5ee763ad48e85f9ee638df353be5e4f83dcbc9f8182d5024958e1fd2b4303fcec5f31e4a5a43fd5c30d047b0daa797bbdcebb)
(br 56
(k 8 12 0x1cc7f136c7093444e722273b1d1ec304ab9c61a5e4bdcec74daec678bb4a8c319f1f2f424e8b46d86e747861bbc8fa06d70f66190785b1ca2ab2a089a504ea4fd1b41e7ae74dad41fc673ba224b82944b8891193a3dee0ee7f25d0311f9fa0693a2d9e0919399c9712688a2daeab07b8a29b58f2f46eca25cf70fec322ebb25e23c7f0f7a5a0e91cbd86c7888a19ec4be1e67a0eab818ef052cbcb2c95debb7390f14a5b1f6858f6c70229853d978cf4cc73acb0f8d9cc2968641c7b20e97c8d179a8e777aec8ba4685877aec9b41dce49d3f3dc50dee9fa47333d9fd7aa7)
(k 8 12 0x4bd1739ddebb0cf3f9ee4b8494fe779d9074963e42e0620e630fe6792e7713a9f88aac6397a09b3be632f07749e6267a370b81925738e526d0b19e92a8b274d622a707f5f8791fd4e40cf7558919ce88d8576093a66ef44499c1c246bb319371bb0cd67a2468b9cebb2acea9511739dde1de8f0f69b1074d93e20d9f1f2164f99f03039bbd1e55c6198e7b4db9d6a1fd251061fe4b0709733e4a24e27e6a85d5e0f1f1315f99e83c0c4592e45d0749cf7394ff115589b077a228db3ce63f93a9f09f9a93177aed7a0aa4fcf73f9eccf17624f354c4ff070734f531abc6c0fe7b0ef82cc5071decf9793f0e6cf46e170307b9fe864f5458584bd164e42c93c1c8d92ecf9ac445d98627e7f4d91b2364c5772f495de85b9d4e59)))
(br 71
(br 136
(k 8 12 0x1f4a504bb3e669d083bdd5646cf7598cf156972ca5441ccf50d2a12e7ba55562ac7ba0e67a556625cc71ee30d2e3dd8f43529c453907558b34a8c34e883a2f3311672b1c45ce245ce7a1bdd4a7f12a30c3aa554e1d4e51161d52225ce2955593a45c1a5569731c8b0d2309867f11b45d6622ef75589db1d867152859a44c725c3ea2d63270975585593e61c1d175993a1d48d994899f5620e53f92e639c54a9b12341d5647d6620ebb4e867acc41cf70c2cf599c54ad3)
(br 146
(k 8 13 0x33cb32acb11de2cc55b5ccf0d325d6625d62ef9d9a42ed0e18e69ced9e14a4ad94b155c7c5a9de35c59a1cab879a60c2a52d4b163a4c14a59a1cab878cf2acfe2258e1625ab5ccf24ec70ce2ccd20ff2734c44b1d26ef9d8c70d331e7663176870339352eab1a655b3e3f1d23e2cc77878458c35aa2447d3b3eac43fa766a4bc5598e67c7c63a4c8f897ccd4b0fb3b83a1e774d90733da62cccf24c4f9874b1474f986bb1a630c9f5d8a563ceddf050ab23ab30ee49a36b50c738a94c227c1be3e49ad4878599ce364b58e4b51f45a951230c25c9f77aed3a0c79dcfd1b0cfab91b081ad96c8ba4c9c44889a088793493996929b27645a1e8d976ef58c5c18f172fd4a22431c8b46d13352945288b9393529636cf5a91b1af0f49c45986ef12e458a525dae9b1dec713b7789722e4e63b3d62e7)
(k 8 14 0x8ba9c48acc2f63a33dceb50cfa49ae2ccbd1ceb5ad89d1f489538cf0b2a727ab34acd4738cf35c9a33c932f45897a5ab9eb639e269b04aaf59e73b4c2ccb59d8a72d57a24eb31275ea9e462762c64e4b53b524c2b38b8089398eab5b0a72a7738951164b8b6485ceb122e45e66bd04499d261cd7a1136116225ca744ce5ceb567bbc5e8a7244c3528692f433c8ba44d2a52556619ebd07545cbd5383aa2d861ae9767b9d6a7112a528c312ab32ae6a212b307f31cf6a730c69aac43895599562ccc75296e5a1c42ae6a7d424b58f9351de3f8e2a718efb2d57a29cc31567f1399996a618be9b1765995653b4c6197a30e5a9dbbc599562f54e5a986718285b25c44b1c2ae5e7f0c32c458ce69247cbd2fa6c2f6365dbbc2ecab978c71dd86718b861c3c4d8c32d66a4d413e735ab3ddf1b34dcf07)))
(br 131
(br 56
(k 8 13 0x27f0b30c619aee70e7414bd3d8772f44e61661b1cea9b00ee8ba25ce7f1ce875d92e06173aec6b8979ed8eb512e63b0d36a50ee1ecfe31c859dc67a2e4e6167f4487f1ed0e33d030f6859fc679233db5d3606f85986b54b8cf0fb4386967c8c1bd2e3f99e5ec2c3ecd212e698b89785a252ab30fe4d83bad52e1653facd222222d6169733c35d2242d174b9d52aab12f42d7a11b5ea6dce2161ddce7f1560dabb9790325abd39cfe87246859ce8b91742d5697528558ea2ac7585d945965b0505d9574342e9e93c4421d4ab2896d94eae7488b1c44e70f625d5617b2345ca4a6ae75d9d52a25e1df3331d861fcc785cb50312a5a92db2845d774f9ab9d12a7)
(k 8 13 0x4492b351245d136699df251664cd3e0e6698feb3778a52c58e294ab1dea712ab32dcb426d8e26a77ccd3e24e3f8c777d854ebd0fe2cdde2cca707f59a24539665b968ef34d2d1334d9a618e9b176ef9dc94ee0fa5aa6ca75ec148d85b25c7f1124ab1e5a1fcd30b54db1c3f98ea75ec2c5283fa9d7a27c48d35849351df3b92a5424a952266aa75d853c2c256763a97a9b5ab9c49c7f5387334cc71fd362c81dc9f53a742adae4b93e913e8ab1565da744ce6a9398c50d3d598bb1e45949d4e7f1434ed2f8187f25e6663a6d2b11))
(k 7 13 0xe2a797a9497a545d9275588d87731e5f35021ce343979fc25d5661c9d4e2449527d1b49d66f71355d87f2543f87f3aa954ee7052c9dee6983dce21fc9aa51ee8da4e955988da6c4fa5ed358b5c1ee93acd2a31c7f0ea9552afc3e87d4f8a74b93626693a9d3a42c5396655d57031575387126d671b08b5588b31c9753c9d2acf)))))))
(br 146
(br 74
(br 131
(br 89
(k 8 15 0x5241fccf27c89abcd427c872accf9a9df650d39ac7cb2cb4af91b134899a93346cc777cec4294f9a88509d96c519a51a4fcd513171279d91f4ee6a4b53b0f73544831e5b5f2773527727b2bcc26cae3ccb62ac7b136778fe9f4289f33e072907da1cd23d94f11e3dceca7a7675a14c60f74f3ad3b3f93b3ac7328cafa770308f8b92d7996d1a1471f40c8d0b232a7c7b4dbb41ed3657c399091e53f359e8439fc5198e3f9d7171d6ab18e518fecf1d6214fe9fa890f3ac3aea27f07d3acb28d0de3ea6e5311)
(k 8 14 0xd333c40d9e73a8c26e5e45df62271b73a9c35dce31c4eebea4c0e5231ccf0cf77b9cf3b28e70de9b31c26c7f6ba7c51b3c4d87f4f98e679ec23dcea79aad457d3b639de31e4640d0e14f4ee5e878b89ea929fa76970eec726c84a764ecf735798266bf171f43b93b45cd277a3c8ba4652c7d3e26a8bd3c77cec948679a8ef3ce9e9d9640f63bd3531a9c87a796a2653e3b6aa7d22f1f73aec9e9da0d74b9762147b75a7cc6206ed0e3119393527c5b25e3b53f033ac8f9113da5d3625f1748da6ab))
(br 129
(k 8 11 0xa1b1ce712767aac67acc27c93b3d561df3b23a9487f88b3c8e93f1759a1421c2254f1739c19d1275a7d7613ed731c3bc5549b3d6a1d6bf29c338e269b3d569922e50dce39c3fafcab5284fa2ed775825a7f4fc5d664d4ed2948db9c8d11749d662d5ae7f67a8c21d7e29e5fa1dae2fc7790e94a9e5e2cca308759946d70d34d4b651a1ea78b839a6687a9ca367821d3abb050e9e6b98e6a0fb411573eca5de087ab96da6a72866b8d746a8dcec1)
(br 135
(k 8 14 0x11704fcd59eb522e6793eb324e4d86715c4b99e6b2766aab22ea192f1664d95676c5e4e2d44b9d667aac3493e1e4f6b39a855bb43ad1e225831717655bccef492421acd763848e8e8f246c118ef3598b3779351666bc8c1fc59bbd29428c14d9299ac5c28d9e5587f59bb6ae0c7b1accd72c7430c16bac7350a33062e79c9e929308f598b34d4ef3b53e09b4fbb55628c51c7418ea3468c128d37296786b936b318ebb08f9aaae462fccf24e1fcbb4384dd8d274bacde71f01b8f637a6d66136ab24675aec3ce1218cab3ccf2b3166c19e88b98e59a6c2cce60672c8f2b3067598b3b1bad3f359483ad3e9398c7f07b53a6d3b1106bcd4a7bbd4e518c709b63c8c639af3f0d79fa36cf5a8ef146799331f0f6609f43cd4a264be265360f6a70c131a5e9e264c143d0d76e7)
(k 8 13 0x2946baac63aec29e8ba358e26c7f93acc18c9b1fceb678eb6b8f348c4db3d8e073599562648ea3d6a5187f16675cd51d26d44679829d0ab6789d9cc4ee3b3959bb42d4b3678935387f18251c9d7e898bbec14a23d66ef9d8e5126c73bcd38f82ce4ebf35c52966c78884fcd355966d70bb8f859a4c9f478f6c791859566d70ae1c44dd3f49d66529fcf62cd1ac779851c6c0f69907b9fbcd6a5db1c5392e528a760bbdcf09))))
(br 68
(br 129
(k 8 14 0x2ccc714614a9943afc5d821caac1182e51cb073bd4e09322d82a728d7e176a316a51a4c5d9ed8f2f034d3b8285f29c679786763aed3251a0e9f16639493518634c85daaf2f13649a8c4dc3d8226426c8d33a8d8e02dcd54ec114e9914a72a8d7e2fc19d3669acc57cd35da645d91aa34fc5c599174f88b87b94a76b383845ad53225eaba6649e1ea760917134a50e55f88b395667f2528d51b3c5f8a789f9d935204e2bb838a724e63ad4276599791d4c47d50cbe19d8ebb4c84cd0f4eaec21e559a9a64c47d164988fb3577a9d8224e1fd375517e1fcee17e6763d0c4f87f26d274598e22cc199cc546e7)
(br 131
(k 8 16 0x236a305b4d8b130d2e13c7f73aec8b96233d175383f93b43c5c968b14bbcd76e519e43c18d4aeb6192d0f6296594794b1831b98b9d4e1d67745c538a73bb0c5a94a1ec993e83d932a729662e75dbbc618ef08f77ced1f12d3ad3b77a2e7708da76a38b9de9ab9d769f1175394a8f8cf12d52bccee27c9b25f350ae3bc9b618f6b5276939deb142b1c3d818c699aa3cef618b16789b3ad3e33ca7a4eb119e7b0eb4789b49d2ec322e75a7c93869bee2e54cc327dd677a4826cef266d367987051474693693bcc4d85391e4b96ca32c49f30e365ac4f9df4775c5c4688d27dca18f5d39463a6749a7c8e5a25cbb1767d88d75c5c4fd365d8ed2ed2ef31a6518ed4db3c9a93675a7e3e204e50fa2bac73965b5f04bcfee2a49cb271863d86f27e60b0d2e0fe34cfd1b10ac14791b6793f350f630c7b27d0a12f4934bbe76b3)
(br 135
(k 8 14 0xcf28c16586ef1623d831a5d8667acc19d175989b415de2ce6a9f19e5f94611747b0dde2949b28d8e2949724e77ac45f98e2366355d2b4bb0c639ed663bc9a91777acd3e10ea731c9f33c3eceb599762cc2aa9d8251c5c588c75d96349d66f33bd244d946589354f8bf30dde1833514eb128dca4d419e4616a678ba3c7289729e6ac159849e4223cf30aac19aacc30ca1d8d273d94b3585aa3d36c71362cdd68dbbeca11eb528c0fb2abb54ee527c58d27a1a622352726d1ec70a70cec347bbc4d8c35142349b8ba0b63a1931183639a9de296f393ace929318e779ca8284bacc2d5365db1e46166639768f2649aa8d3e27c993046392972a8d9e10e9393628a9b4bacde71f186519762ed3e294c111b4787b60a9c25ca7a9d82bb7789b2c4589e4265764dcfd8ee7)
(k 7 14 0x2c48d9a6b31275289351afc28dca1de92a714a799325189928c9a15cc32c50ac7046e3eb35f8b10d358a7c5263628cd38facd9e27c47c4dc84b54585a9c49b8d97627dd68f13e9917e598bb3acfe33d36a3162146cf5989911b3ad3b59a8d3ed38b93b14e5aa4c27d771f12e11675b3d6a3ad864ec4bc7d17598b5244eb1ec9d8eb3ba7cc35da3ddf05))))
(br 56
(br 89
(br 82
(k 7 11 0x29ccf17622f0339946870cf45ce651a3c93126818c779847c7c9340e3a2675123e87a2f4322e67b4e22450d39d98667849c3d07918439263d9875182869a35410c728d1b7920b518b8bb28c3db1de624d073cd170f245ccf69c448b491e68386ba07498d891da6120ab878ab83c8c83a1ef31079f9230fe870fecf10749cfef384839b3ca38d936ca0f68fc1493a3e8bc44558feb7a2e2add70740ea335)
(k 8 13 0x559870f187070c3838ab1494bb0e1f231ae87c74536a640e3a61c5c5592624e69c450522235cd33be0a43c87c9de765a4883c8c43d0367c444f51f4461e83bcc83bb5ca9110f888ed20e87c458629c87a4c4b94e630c784834aec97838bb87a1e46444d7206ef2461cb61525db079d88f07376c1ca3678c70d763c444b98e13b96a3d470718e46cbb3b52f0f7996911f492222e8e77911e539074b88f25dd641d0363883a3d4751103a890f21e97a4bb62e8d107a8aca20eab9a9514d62e41c2cb3f19e0ef32a317055b0d0b05a4877c14679df091de82867b28972ae6b079d8a8c5ccf1ae24f072370f4bbcc43d074b9414751eab8f8cf45e06b5))
(br 83
(k 7 12 0x234b514a608736785d957651367398824ce72f091264e6cf0e7177d96a2d5170312620acf818468ef0720e82a3e9241c9320ee71ce2d59f039a8e7234235ceb52cbbc2470741452c5e5a2930f4152614a83c5ccf8186b9f69912e45e0e43d2f35e468d0f6479ae33c31ac7177da9622c719e0fb114c883c5ccf20e67bb51ae5)
(k 8 13 0x45ce5047a35ca2358ebb08b12e3db1ce548932bf0e745d46679315d845e3a97d0c51d24146d7146fbb28fb39cd57e136cf07f3ad1ec30778b9cebb2622ec759264b98e86bf779091342692e3f90b5125e8b90f265ce11f055943f935869b2221ed510f70512fa8c5ce711143e86f3a49091ce43d0979d9445dae8fd466abf63a94518e745873946d733e0633c738eb52b0c0b30773887b9d0761a6dde25c79a0a8b91f4c8f320aeb45d095282966b0973a3c6188fd462e1ed494d5ce9b63ad4215d682a2211eeb16acf6b8c15f883d5c4b9824d23aed40810aa35293226b27123174589940afe06ab)))
(br 89
(k 8 15 0xa72069b27c6793e77a44538cf43d6248c443d8bf3bd861db21394d325282bbd3e25c9f48490c143d9076191b4fcd56a24c7793569a7d628523e31d1f919470fe4d92610e9b2ae3f238780d33b47e6a729df2326a72bb60e2ec77bad1b1df3b11a58bec16c6758c3e2e1df3b47c4d9a6ed1de8fad48798e41d174d89f4eddeb18289f1232470f45d4e8d1769384d99d0987ac6228f0c624eab276b53f888a5d1a27e972ec4ee7e8db5c3fb3c58867396230f4dbcc30d4787858aac9ab0e0e20ec326aab1ce2243cb11864685b43d634f11a589ce2e09b234d34788d3f9df070ab8fa2229cd749c3e46c1)
(br 83
(k 7 11 0x31c4ea46ef09d77b9c2d6522349b3be5f03067a2e0621f354f935235cb1116a6388bc1c4f98e77c165a1a69f09f83b962222c8d91b87a12ef73a3c7298e43ccf17639c1c8797669a7e2234c2ecb2ef7392709f55cd43bd76399ec2acc7979ce398bb4fc1c39b3e069915149ced1144d93345cd6060b122a6ae7779cac1)
(k 8 13 0x1ca8f22ebf39c1a46330e2e73bbc20aef0ef21f1775848a6c9dbbe0e77479329f05d98e67bbd1e0e663b5c41d76ef0f6d34f8276bb4f9de22d9e8f1de819ec87a0647d0377b0536b1047b1c73bbd2e11b7390f13b39dae639a882bac459d6cf77a3d3e186ef10540dd63d89acec2166b1f40ce783a7c45c9f24ce74789dc150339cf6c74dad4445ae23d2712e9b0d38f92734e228b8b819e759dd320c73560afe0604799e1e8ba0e6b8ff350858391f0cf118789aa15117592f1ed170fe3390b0781a6c8b89da3f05163116bb4d3e01de22974dc3c0c7114789b4fc1c34e0e4db3c60afdcaab))))))
(br 74
(br 164
(br 136
(k 8 11 0xb3157071ee8b20ea722e2ad4e1c47f1565398df612755a2c6394655bec93a9cea14e598b32ca347f11653a6e5345166538e239c919ec9f2c8a329c3dd0f49acd1a2cc8b18efb1237da9d373d13a2ccf61e4839ee595e8c12acb3a0833d4659b5c638b36b8b367bcc4a566f7458c150c8f1ee39d82d715643d3e1c59eb341d4e2ac79107539561fd3e591562347b98d66691667393e20e75a7cb3290bb4799e2acbb8389f759829d8b85591b3dd66631561fd661fd1e2ad7633c3f90ab31ecc65920e46d6631dd610a3d98d9e7913b0c71733d665590733c55bae7a294bb3a9c5f735)
(k 8 12 0x19f032730f0b32d6521ce5999f0396c6c898893b54349c26d5659ca61ef30cf519d628ceb8b8678a38b92f33d4f031358b89b1ce8dcd54f0f94b0449cd3918f3728b515626d66ed0e78b88f2cd4ec1948e73cc448bb3acc613eeb3f8a32cc29aed1a305361af2f182e769c5c0e6d31fdce49e864e434c7f73b0471478234e293c8d1759a9c51a2631e4658d279c8b32ad0a2f4a722e1ee46b3246ab38bb65b07))
(br 136
(br 154
(k 8 13 0x11b39cf735c5393e19c9f28c9713b35cc6f75587718cc713b43d4b4ccfa8fa7d770707151826cb238a8c4cd0f2c87f28a7d7a28d0f55b3c4f87da8d7e27d7627d3322c38bed56eb039cfe595188f35c4d8c65953b043391635cbf33d0f8d91f46d331fdee19f333c843e669f3dca227cf31ee930cf3ca6c1e4c1878cf35e361e52e30439a3c8da66879edee631e66793e7b9fc8246d333ac678cf85a0e8f8ab87d3c6790f33e167321e9991b43d4e43e129f157266879eca7318fef72c867a1e8fd3c8591b679cc2c71f5591b79bdce2b3)
(k 7 13 0x759821372353c3c8790b75afc879d64fc1c598b3468a7accfef70a214f0f41cd733ce71fc41d4e41d668da188799eab1d6bf116b385c8425ceb5f94e679ce3ccbb10f6bacca74686b99ea321e6790f6bacc73a9c9f3f825e130f85cac3f9361e61626d7626d0b13ebb136cf518a19f66b9ec48cfb0e3433d93e85c1ccf538873cccf0de41cf73d9fc91a761bc95a5b5f79a343d92667a6c3c90994c2d66c7))
(br 131
(k 7 10 0x5643be5e91ccc0ef3db1e461647d2ce16a721648c4f9670b6390b1667172bb49d82ce7727798ef73c2427e93cd5e626a939a6bd176e7918bd0b55ece45a9f68516a539569985c8427f1f9c90a19ebd1ced34c8a74e4598e753b04823bc339463f86726d6a76af45989b34d568515634e3e7391b09b338ff3f147275ea64b329)
(k 8 13 0x136f330448ce78d87f0a34ca34679ce9b7982651a93cbc39dda33d3229c53b9ddf1b17e558c75a89ca4c8559bcc598931dee753b06521f67392750cfb5e8fb9acbc5e9ce0cfacaf4e79a8a739ddf1b13551966147a1a36bd39d4ec18ec3c1a71f0b2bd67896b3c8f9d614ebd5992d0d6bd1321c6ba5ac7d9f395184b946b50879de7b146cf5ea9c538e2bf13749ca7678bf0cecf25d0ab38d91f0975ab1cbf073a2d7a0ce73a8c975ab3c4288d99c975f9271f62d64e67679274ec9da4f2d63acde61295eb3ce7037a5dde24d7eb32520413eca57a50ca1ca5ce0ea5e9f43bdce5e964b396a9d830b16685873cfc858939dace3631cbb2ac5d95631d6a97085878d78d92b4d4b2cfe4eb37984ed66931de2cd7e24d4f0b0bf35cf759bcc53b9d8309))))
(br 68
(br 96
(k 6 11 0x328859d53581881b3dcaa3085cb49ab9dde24e77a16751171ecee24cda878eb358190f20eed1032b987172071d72a9c4b90f4990324d4e32887b0d0b1ec85a4d0a4ed0718679c3dcab3)
(k 8 12 0xc322cc71ce81a9c898ef828a714e8718e7b11782a7e0673aec30cbb8b8cf8187bb0c73aedde43c77c2d1363ad48788e8d34fc5e0a2ccb585885a7c42d7e39d7717216c71764e829e16bf45c0c87a067d8fe45d76e597a8c72899215f63bc77b9c246b330d0ae513e6bcd61e29c6797e53c5c42a7cef0cf42ace162d44facc35ccf5aa6429dce4f8b56784c94f0b5fa8e071b25a7387727cc7528e504fc0e6a72c5c3bcf645ca74f83bbbd870514a1c66ae75d873a8c7399f030cf30e0aef19e618f64fddac75a87b0ed72a0a9b9de5d123729491cb2d2171f829c43789aa94ed61885b1ccf0ed6199f493bcf6136859db37206ef4fa1567071ca4b53521ee563861b9422e87b94fe25ac785a8d7e45cc720a0fa8d1ee0ee55d83b89a5d1da0ff0f6193785a14728c3829c566f3))
(br 96
(k 6 11 0x3bd3526a89885afc5fcd6065e84dc4dcaab13620e8790b3508d30e1ee54b86717b0717b1742c9777acc81845ca9a4f0b36a1e4ec0e6a72881a1e85cd57aa7)
(k 8 15 0x15515653d1487a161da4ea9e07351a65f8bd5d8bf27d560dac70ab54cda3bc0c3bce6338fe878398ce7b63976a98eebd53c145f99e2f4e75d8992f421645d0b33e0687a657b3517ae55386797ae521633d3e85598cf42cef0a777b9cbd03bd9e9f42cd56b1b0fe06b19e6e89a6d8e0bd9b85ea6e26414bd39dde9f5d846ceb2edde9f1de4f89f2067b6384f8f6c75ea6d6a10ae513ebd0e51a6bd47c4d5633c8d26a72a3c2d57a1db2372a6c3f95676a5c4297a2f59e4b817b2942cfe854fcdc4283fa7d7a81bbd66414e516a45ce222e4f8f727d57354cc0c4ca6a0f7355ab9c1e51e3889fc1532bd53c1c7287b92e47e6a458993bc5c5fa5ae510f5faf556242850c733ddb050ed82b941c5ca8d17e67af566f3))))))))
(br 118
(br 140
(br 131
(br 80
(br 114
(k 7 11 0x85a8cef43c89087278c61ecda731120df3b25dde4ec73112399ed4e3551f266ef4bc99c8d0eb30ef48cf6bb15b20d2347aac2ccab8784cce2b3132ab3f838acc8951b3c4d88755891166738d92e09b31acccf08744e8e3faae1e0c24c4ce524feab759572c611c8d899b44c95f429fc97bad769f)
(k 8 14 0x177091762ec08633a147f9faadd60da1fccebb177091762ecdb1b29630e7e968b929e364b63a4b4b393fb099e2684c3e6a9f08fa9a164f829cf70f10f5382e9ed2e4fcfd8643ceb21e43c174f69727e7ec36aaa43f99e5d8c39f8971945599f0f0619bd0a2146543bae9246c1c6931511a424fb351353f92ed55c9354142e8e31513f8d8a94d61ed55389733c75a1c1aa6f1ed4e43d1b292eb439cd232362ed0a46ceb6aa7d2ab31358789f0ce5d9464fcd6362a67393e2e92b4d14627d76998aaf4215664b8cf30e4e4d4d50319ce1621e76b326acf8d8429aab3136c38784ce12e710ac31094a8c342a0a7b1fe7390f6190f39cf67311b3d9094c90f42a7d76ef))
(br 88
(k 8 12 0x559b43565a23d0aeb0399770f3acfa28d123ac8942cd44fc8f51836ce52e4884266a55c3cee26b251d632d244e5d626aa4a1d464fc6d213351d7494b9c50ab3073a8d0e2cc7739c6a92d9a9071f4b8d52d51e27f1b11f39e6b0f23eeb3eaa49d9ce39e1e39c26687aae7142acd2e1228f2767711e4fa14e75dbbc1f471478891c44152f20aef9d9eca4a6a46e0a8f3490b12e47b0cee10b45cc39c89ab0d12972168ba8c3ad129f020cef3e86327c9a30ce3399aa3d0ac7)
(br 72
(k 8 13 0x23e9da542286330c7b9da3e7713e928c311e3faace223c318ce9f4aa1429cc34a87b27c38b0cee216ab27cc38f9cea909f9f88f4fca90ab4792e959d8255573f8f822acc5588f27d669596c5c2a467a567611e97b0d0b33c3d8de23d8616a6f9f86b67cecee0c338aa4958f89f09f4aad425586b342b1c5d96616b71254a9087598d31b9d88516630cb35a9145aaa43d93e2d4bb3584faec4fad51e1a45b59a565a10a4aaedceef0aacc67e3bc67957319392f13a2ae7f471ceef8789f42c4fcfc6397633d664fbbe36bd0630c79d9dd1f5c875cbc75c2c8eb3c5c88738c7c3d90e28c7167cec3d895438eb21d054fa15661132551d478879d67d1d6954b53e855587f1ec87a7c47aac928ef3e97238acc262cf38a8c3d84bcf6b9518892e4428fa9b4fb1d7ae5)
(br 152
(k 7 12 0x4b4e753a349d26a5ea645a83965aa75997a8914e778856393226a46d2d6aa9c73aec44acc3d932c7044b552e5193ae55c842a6c558f69d14e5da6426572a35e94496845cc34ba34ee27e84db50a2ec42acc968d573a9cab8a730e5ab57789aa348fa6445ccf4687b47d32b511a856389d90e67acc4d9461ed2eb9728bb14e18c7b21536c728c1ca7f31cb54d81edcac72d54e51ce57a71)
(br 56
(br 168
(k 8 14 0x67b947f98655c9c264958b8872665eeb0b33951a29c5d94e30d2e3ad0e6791eb34a831cf6a725c72a2e77a1c63a3d5207b5ab1ce517675867c558e2cdca8d0779ed36439150f6b53551ea90bb2ad1e29cc77da54ef3b04ed2f59b949da5e8bb1d1a11f331567f156b5156a3186c75484b88f75accb528c23e768bb1c7718e5d9861ecc3599565b4acb418637b1d6a12e45d1e8d10b1cb3b4b847ced466f13346c97aed2a51a1d662cd56850a777952e7)
(k 8 15 0x61cb429d871b0e75388fa5d8611e7755cfc47c30c87aba1636236999d6c342d2f4ee5a4e50f25e7fcb692216972a4858a37fa54538a94790b30d2f3b1124251a7718655a167eb318653861ad5764bd3b15246c1252e21ce72d4a9a43fc874b92a8559bbc4fc42c6c378c72d859096788510a9509b25e7682ad4a912aa76182a67e2a467a563684cec2d4959dcb4f6c714e5d84db3d0b6390b39d46bd0b35398e2eca33b8c728d7a1d6a32ec28d4e5dced0e25c5ea9c7d9464d8855997ac78586393b51af59ee5))
(k 5 8 0x23cab929ce9d13e5589f5a91b394ef59a144f956598e54b5527d13a39d32b9))))))
(br 106
(br 127
(k 8 12 0x8539d3e28d665498445cef538bb43c3ae9297157848eb96a556629c4bb0c878779f90f96acd52710eb968879d7174f9de12f3943d094b4368eba4a156611eb325a9754ac42556630caba5c54a8e4e27eb38a92b12b4ba54a904acb67eb3878c314910e4f8fe9596a7eb375a842d4b14f885235661668d5382edcea713eb12ccfa25ca7146bf13e08539e9a7b27b2325aebb3aec4397e4b93d42a3e1a620d245796acd2a29cef27c29e9ac30a322cf64f47d1a52ebf0ae27e9db4dde2d631bac4ab4c3290a8ba773fa4acd4321)
(k 8 13 0x1164bd5c72c9c8d89f91a5ad712e10aab59858a7cb309f3e92b21a6851e429596c3c558955984aaad7e2627f23c4b89559afe7629a9596c5c2555626e2a4e25cacdae246955f8b94c5210b936ac53f1f1622fc9f92191aed2a12abb2e4236459f4dab14f86ba5d52e715748438912b1598c3508d30b34c65a485433f095186b39695958c59b0d430f53875942a90509272f47dd612e499426387acdae1fc4bc8425642a3142285670f5f8a71661f4a190a5c9d92d0e6a11312cce6162934bced4f1b096a6aa153893285670f7788da9ca3045cfd0f5389769946b109551afdcf0b054ac5312864e2c459952a18789894287c5c25433a861eb321e5593b24d4e4c53a51853a248b9cc1fe4f2350b957e0eb5592650aa5ae2c45da36952a5cefb))
(br 81
(br 127
(k 8 12 0x9f9d68aaa414e2fd3e892860a4ec9db5c44c7ca18a93b16b4d23e994ac84909555442652b218aaf49689517ab587837cfe2a11250d24448caa725642b317a245662d4b110558a7c53acd1227cb32f5722c48f8b1a48a49bc8742acc8fa0a4fe2aa91668291f8aaf4e20774b44bceeea16c778a9155e9c48b91e59885ab84bbad159d9178f97a9113b47e2b214ace4a48b196858d253e05dc3d63495992d09f48c5c1be5a42acd2a25b6127eb125a9554859a2a715e8d70bd679d68f10ab312225e9fd253b55ce77d85e95d669516227e2c51f4959a264325)
(br 133
(k 7 12 0xb30b95597a0b925539495d6b38ba7c1bc4c4fb499554b4df399f8509672d2f61ea721e45445ec6899d72d4ee5e0b99faaa4fd2b3912aeb8fafc173319793b3ed1525e8fcc49a2765993b8aa632f11b98c7eaa2144a898ce62f2d20a2e5331f099245724e6c6bd0b91f8358953dce57e1c448ae42ce729537cee7ec704b9c44f98e899a8bd1124d57247d2ac78d91b43e4a0719fa4abf24a8daf62ae7)
(br 125
(k 7 12 0x5f9ae24e8f47d8f3b24e142a96baac729665e8224ef2149c1c6624ed12e524e758bd4eceb728991ca75c1439a4ebd4ee7e7b5f8b524c75aa5af2f1d6126899093b3ac44a63271630f06d538a75092a2cc5fa4d132197875a4c7590e2fcdf3b4749d8eb6b91f0df3b63ac6731718e12a898b8894e425513259f844a542773f44c964227ebd0f6c78d8952a49f93f92af48d9399db1e2ae7)
(k 8 11 0x2ace32d4ec63b9c548ab27d2a27c54b3dcb1f0972cc5ab3d313889a9c5631723e27e21e3ec79d847d52599c44ed4ea16784aa7c5c92ac773c6c113310bd989c45488572a84cf35e5e11e59cbc31cb39793ed70489c57a226bd50b3e3613eb11625399448962b90cf758d2589c41d68f2cc4f9668990c94a88cf50a621628f122b31362ccbf9da242694ea19082cd0a9f1bc449666bb4dd72f8b8328cf2fd13212ae485ae63c546393e67c6e3f05))))
(br 141
(br 76
(k 7 11 0x77c8c638c777cec31e76509475eb3c918a167a342a45a9c4a70de3ac5e9eec2b9638a910ebd35c5090f20a7292b215ea9df72f1428f848cfa6baf45ca845cc7e0a9f09512abb7798e25e9fa42a7242bb152c77db9c4f8bd17a9f6b8ef142e50ef33898bbce6bd5384492ab507b4daa42627b5ea9c13e7b5e9ce1ec4c53f246766f49ae58f0b)
(k 8 13 0x5a952712c44f895618a92d59f1f0b37784fd4e4a8b577ced8e2a4b567a4c4549554962e71864fa462569a3be7667a84678d733d42274b512acf8f829daf2f12a508492a49131cb5388a798b3d7a2a44ac90a2d4ebd11525552c773bec3894e30c58cec38cbd2624454a5e715e8a10f69793ebd6b8a92844893f38a26bd6794d1c63f05082a252225c4db5c85b1c6b92a9f5a8508abcd50b1a675c15ae9f1f613b75a3e0ac75884d8fa7db1c4f86f17df6e75d94742c0c75757e169708fb0df64ecae9cb5f85b1c91a0a49616d70b14389da5cc785bbd6685))
(br 76
(k 8 13 0x6392a729ce5ece443e16a91153edca911f63be1642831ccf7d9fe71a4849cf6fb3fd0b5e91573d444f89f8b89fced1733df62ac55a141a6894faf5fe1563ad7f3b22abd8587d42ca71f6bb73c8475a2a10b43ceb63ae5ca29cc733c3fd521530b63bac429262a5cf0fb08bb27e8bbec2454e42d8e67b9431e0b1520a49baea213e63bac17ac785c566220aeb09f4ac3c4a9815457b1519e43d4e5db95424146b99e638ff18e6bc2d3e27e92a2a72c3c85b1d4ebd11f4f9ae2559e42d8eb506bcfc938783dc2d8e285d61de4aa8516bf0fa1f57a738e720aef1ff23105455fe9f50aee432f)
(k 8 14 0x25689a76ef1771718e978a4d45218bbac2f5125593a3accf548b32aca93091743c950e74a97aa72ac34e76499155eaa4e20cf5998f3b18e67af4e748839d17211cec743d62fb1665490f04b672952f61e255d6b32ac5e90f3aec2a938873a7c1c50ab315621566952a48aa4e87af522055cb56654c3d620ce45a9cab1765ea743e8b2b0aa4599562cd52610bb4f952559662acbd41a4422d124b88b59ac642ff))))))
(br 146
(br 144
(br 68
(k 8 14 0x4d88b2c675a62c78589d2866169a6443cff69a3c24f03679031cefb1ce8287da76e781d0c739fe4bd173fc9da2e19d32e77dc9c8b91f3ec9a8987fa65cf0b5fa8c7f9ce22dde1ce50d3ea36988bbed0342d8eb108d8aa13645cbc2d8c73b77c0cb49ca206ef3197b0b6082c54626cd349ca58e79d94b97bbd83031de5e94640c398febd39d330b98881a1eb12d67391733ce7318bd85b040f76b18ce7818ef2fcc743ce785a668609b42ce6bd216c71a633c63195167290b5eb042167722d0397a2e24e7e42dfe254ff73a8df62f4ef0fe699df05116639275ebed1ea71fe8b9e625cc71de7fb0485a3e42e06a31173fda640ddf492067fcced63bc77c14fb1deff9f89b3ec69bfc43d3622dde69c151eb3)
(br 74
(k 8 14 0x139149549ccb31a68792e758939a73b22f2d22ae70ab69c3d1e07b55b4dae25c51b3c939a6ab3ae3e1fca93bcd359bfc559ae8f8d78a8ab27cc70998fafc55b5dd62fd4b59c2c25eef31c49d76e718e5f9471518eeb0a727cab39d320d76b39d46cfa18ab28c55946eb0a951b3e3e10e8bb5445d7ea32767f89f8baed670311e23d3a2a4bb3392726d0b428a731cd739c54a1669bfd461e6b31d642cc729d66a3189532765999f572768bd26722648f28c539ec54946eb10354b3c3fca4c5d4647acce6fb)
(k 8 14 0x136bb2a4479aeab0a9829aaa707faad1eeb1524d95625e73c5c779525ec2c2f61e5d8e745bfc498e737c0d4ec105988b55c2c59c0daa2ac77a6c970ef8291b31e167facde60b38bbec4b9d659bfc3f8eb35d0f4d8973ad527787faf51f2a5a705478a92167faccab0e72f5fe8584d90ea91de9181a9d82570e735c39d1ec1156977f8f30d37f85ea6ca9638bb31c972cdde8f828b3043aa4ab5fb0607330539570b40daa12eff23e31cfe47cc7549a625ddf05478c725de60ef539cf0b0a95f8ef53c0d828317655842c9f8b9ce97c0d4e40cfb0d37f9df0507fa5ea78197a73c3c34e0a39e1f3f1de5f85dc0c5fc2d8f313d84faac8faa52e40c35d3ebd1fe3d93ebf206bb1ae7fa0640d3eab758ab15640d52bf0e78b8e77f8bd858632ec779fe50e1e73a5e5b19c7f9de7381a9d8299)))
(br 152
(br 129
(k 8 14 0x44a7cb305ca744eed2638fe895383fcd4ef4f84faad3b0915998f2f39d360ef4facc5d89f599569b428e72ac3c8cf638fe48a9ce3070fa17e9f5d8ab8e2bf5594531cb498f35071a89641e6d2bd53833916136812ada418e7322c6a18f3513e812ad4572991ca45c97b1c5eb9c4291a4cafc52ce75eb3ea219ebd395222c4991c42a8ca0aa32a7c75afea2811ca1958e7393e915c8679ce39c9f58da45f8b367b9512a31ce3959e2cc93a1638aac728ca33c931ce8ba34e2a35f821dca911074bc672a8ca1a72f1a6cf3beae4884db95468913215637b952219e9796445c9da970719e439332fb4cd4bd20e8ba5ee52d9f54ec1)
(br 131
(k 8 14 0xa310b75aac1ce7f4d8969c51ebb1465d851b9e3610b96ae4ab75a6a9f17613eaba16365444692247d2e4fc2dd61d642a367e1769b146890608bb38d7cb68d3ae9227c8546e6ab31622cc46cb4b612f38d44a4a74799873f4b4ee26a42cf393ac428ccf8dacd0ac714b5392f3cd7611746acc5d8cf59a1453976e78dbbc58830536892456612244b543cccf59a34519671f2d8791f631ca3a59d6892be71048a6ceb59c7c14699a6ceba3a2f2d19e29e6a2eca331ebe0f6bb77cecee09f44ac4439364faecab0f626ceb4f92f1ec9f3e8cf1bc4b4eb4696297a1ce2b342b942cc85a7d2227cef14e54d0b55c9cfe2aca726c48a7c55936539c57626a85a7dd626c389394c89d1e4f6a703ea453685a7d8e2448125a728816090b9c9c546bd)
(k 8 18 0x33c73a76c71a6448e250cd39daf45f98ee526a4285396271304890ef15156eba4a3e236a728dce24451a351b3ad6608da356658a141628951b9d8e1373908524d7e112a373c9d1b09b2cca3469aa73c550228c558891c449a3546bf0a349a9dca26cd324f2f12746d36e75ec5c8f8bd2edde27c898b8cf35cc7136698d39788f4fc5dd7050799465fc9ee22642fe4ea3408eb0bf3d9e651c9d7a0a74c844da57b279a863c551b47c5f89f2fcfa29cc727cb227c6392751afd032d1a68d8b94d48151b9c539565188da9d321d68da64a34faf62e2cddf0b)))
(br 160
(br 129
(k 8 12 0x55ae4b317612a54a1d66ff1124dc8759bbc5581768738a5566bf17e5db9c1278fb3cb34084398495136911d63fcc759a057229cc70c739e8639df67b17eeb14e639fe31cff43acc4a8e7a18958f93f59b3ce213530855e3eff40afc5f94e6399e29dfeb30ff539ce63ac512a30ef5997e43c21caaa92454e1deb31562ac8322c8754afc85891778e733e36a73e849ce75f88167a8c2d9de19e559a90f5ea9d12c1)
(br 133
(k 6 10 0x73b1c5398ee512e5faac638bf758a759af412e715f89d9f54e598b30933ea9dca2cc73a76a777821e8977a9d7ac11ca5990f5f84bacdde15297236b36b887a4e35e5a9da5c51c54879269dacd8ef3)
(k 8 12 0x25e7eb331c59bbc548559f4b3728a32c41c6beb32a58e28e63acddf2d09b3e854b1d1e3bd66bd1664d467b94ef4d93f55c7c31d46558ef1434986547b1d6211f4b99e9b18e4ba3c47d2e67a55522a44398f4f18e4bd8d67490e219f1f5991f1e673903271cf53152698bf39d473f5e84ee4ebf7286199e799dc4a91208aa93cca338af449d46e76385492aab33cf327e59857728a92ceca35c59953770c172c9e92931522a59e63c7c2ce5e558a39c54651c53b3d8233c51b1de6bd87bec50c75aa46bb4e2a23c4aaec23e86778793b11a772924ab4c2ccd779a7627655c4ceea99f814647acca92c65a27dcf0f959de2cc3cd2a28c58a3cb30fa2ad1e57ca75996e1f2d03cd5253957271565396651cee2a50c28cb316254a3ce349879dc938b3698a92ccb975c7dcaff)))
(br 148
(br 96
(k 6 9 0x43c4d5662362acc375c7d522cca721e97a6d7b0714e2ccaba36132e71eddea739c0c7288126e0621eef394bd0aa19455a189b29687bbcfb035385ec3d1b3aca49433bdca5ebfc53c0d6689)
(k 8 15 0x5e95303027cc72ac0d32b909fa37070b9519561e65519d1b59c3c1fd3e39d47039a90f2731b39441dcf034d840d1b4aacdde41d035482f59e6bc6c54bfc4d9524fdd62f4e78dc1c428a9a484d952779ed7a26ca373c3c4d90a1f5322254703b881cea38a9d6ff10a2e5cf07286558ff33d46152993e827d363acfe9908ea35c83dc1c2e65e679fea359c0ea2811ca7785cb1cef2a4639ae679de5c89f44af60a1ce1a69f39d7b3f45cef2768f844a7d7ae57f95123ea92f439e37170b92cd1a47cbd54cfc5e9ce2cce713ebd8dbbe0e3ad0729c1073ed453e9510a8906ba891a4bc73d0c6b47d36b9077aa3074288d51ace0691))
(br 96
(k 8 14 0xef29cbf1de5f9174b84bbbcc6b315253855946813bce510253956bd10f2ac8aa9478a92f445d1e3952e8559bfc5e9178f8ef394a90e75195355af51e176871521870f3950a970915e8c318c61a6c75aad0a8f59c1c2aca326d025242160e8b97e815988799e93548bf126a772bec9a9fe8582a8caa340847a9dde11b2d8fea703b955fe85a8dca42c32c3d7a3fc4b9d70721e29dfe29c2aa5ceb8398c3284b94749195fe87286699de9a89385c5c7fa16bd59a241a73b47c40b9e2e14e2f57655c9cd3156eb0815995229cab5ec3dfe394bd10e6785ed4d5661aa46190f46d4e30ce75dbbc45ce54d86954861a5ca79a92d4ecbd77ace0e2ac24d2eb316654afc43dde43ce79a831a2f2d549ca46d0f5ea9e167d)
(br 88
(k 8 13 0x28cc748cb311b6b91b8b9df050813bca9938ab2ae5397228d131747dcaff18e1fe359358fa24639cab94b8d346cc7918a334c8b89777c6c77a3ec759c2c779521fe7d2e43bcc72a4e28f918ff55cc713f47bbca913e63ae52e14eef27c525e6c74487d21425ca324d0a711fe4da1677a0427e7142cd438aa49f92d19d1e3fde74959c3c51829e7d87cd53e524448fa42cd5661863d8c637a933b1030b0891c50b35638770bb4789759a14e77789726c8f11f87877639f5524cc23cd226c8fc2c9fcecee42a8c57cf34ecee13e8942b1dcb07)
(br 72
(k 8 12 0xe74faecab25a9d926b30935395620e8524d6671063c2d0f499ceb9117558ef598e74fd2b12673c5d728113b83a1e8583f8ff69ace7e3fc63a1f0b95869aac7fa0e2acb385cb485ced1f8b87f93b83aec8388745ca7a3ef387acdde9508b96c773e961127879df0b41cff0ee42d0734ced1f4aaa4a9a2e23d8e2cdde172eb13f8db3c8db5d170cf35ce30f3be0a2ac34d1eb30d32251e9f17238a8dfe0994d93e51b1c7592a38972d71fe8b9de3cdaeb385827e16eb43d2745d3f10f59bbe0ebd)
(br 64
(br 176
(k 7 10 0x11b1d6ff13b2f66a19e5eacdde07f9daac1f676bb2a6bd728a9a6c4f9f7352a5d70718e0f65eb1e362cc9f3fcbf12317f535eb5c5f9358fb1dd70b21611e2e4ab8fcd53e42c4ea6d8e54c8d91f55e7f3542d664fc7d549df0f)
(k 8 14 0x1769d2f4a905e9667f3bdfe2acb31765e9667f1e69b3be1e1f66b967498383acc6ab0c6b385a54858ff1ece75d90b2174323d7a217172f55624cbd54877bfd0742c87a0e85a14932a40fe9526ca3838a385af5667110f3fc8b9cefb42d462f566891ce7f86ba2e7fa8e0a27e969dc4da4cbd39e1e1ae77146bd39e0e55c2fdd66398c4f9e451b9e16b90639d70b4997a2931722e77896accfeff0eb599470b0fb2acb3a4c1d2a3fc7f8e785afc23dfebd0a33ae2e5eaac639de678fb5f90b6b8ff47aa428e167f87fcb60e4b4935490b3fd7ab3388e71462643b97a73a8cfeff1273f86ba65d63fc75afd4617e228ca932f58e73c2c5985dace5a73c1d7351))
(k 8 12 0x5190b53b1c43c4b9267d9aacc2e60e85b94598ef7f8639debb2ac4fd1b9a92d4eddeb3838a72ac31ceb4990f3acc6b385a5431ccf8d9fe1d655a14729fc42a8e0e14ec728c8d946b31aeeb85af40f661c6c23ea6d30ff3b9273f8783da3c3ad7b530979fb0e0e41c63bac9723e35d0f3bd1f498eb5edac87a4635d1f758c78398e16a9072a4c7798ee74c83accfabc5c4b5661578bd7d2d51bfc5596651c2c5d8eb5591b21691a2f2d59c1d2a46ceb156539322bf1741546ff0fe29d8e75859bfce751c2d7a45c31e3611f1775c143aca32189fa8de6ff0a331c5fbacd75e8d73bd270b17775a4e28cc796c1d5351)))))))))
(br 92
(br 106
(k 8 14 0x1ceb0c2c8f9cea4bfc2cc5998dfe4fc21ddeb381d042ee0e16a48c1c77c2e3731049bed1f409030ff0a37fc0e8281286922848bafcd70a18bc2c29c4691721cf340a5c3fa8566143350ee3ad43174f89125c50a7dcb0798c547788d850d7dd60fea19aa7c3ac971fd42b321e8d966ef83850d1f489431708fdb52250c1c83b9c21ea14387f4fbbc9fa2abf81ca46ba4e878bf253078189ac1dce28c59d063e07f4fd041ed4648d3e4ad1f4b8d7206ff47d668113e28c4b975024d4fa12f1f39cdab1aa91f11f43d1a21e9785cac7f9268fb945f9ce83c0ec220e0a340cb45592e4f97f578b9dc9313e599cb1f12e4d946205354fb9e6309)
(br 121
(k 8 13 0x3950711a0679aacce54d89aa85df0f18e878cf35c85b1cbd8d872a6c26c7b2861eef948bf31c5d98eef98c14508990a3859364885198ee512e4ad4663d24e339a886baf4e517ac70c71864e31c7938d26822ece509b2363eb317a046cfd2e519c566d71ca42d7abf13659b3c5e842d265ea8ce22169324e2fe16bd4cb1e6315093bbd76598ff2fd4620f1549d8e2cc51b5c45d46bf33c55cb567bbc469de5193127e87c2c8d13b8d8b193bbcf61de7b2630b4c82fe62a31de3bdcab138b1d261ae5fc5c7fa1e67acc7f97ee50a0a1643d333da5d7e20a9722d9e21e975dbbd4309)
(br 131
(br 152
(k 8 13 0x3bc46e6a5a9cb6113677d347293f9a8c74bc63b3d3631e1616b73c0dde5705eb1cef91a5e31d9f2708739d362f47397a9f17ac7858848e59c89f2acee5e9ce81284fea30a8c0d2746c17e0663c266a27c46d76ef31c84c0d6a44c8593f178284d63e0bb9a9b5429f0da6784d4fc0c8599e27e3e81b1c678914faf62a99050867d2e0628dcf099a867903558c740cf62ec4dc0c2ed2e4dbbdcf095a863c5e0a28c9712f43a2e558ab67c0c12e6f8b93f2861625d5611b1711b5f4bd0e40d9eb312d858a726d9ec71365398e2cb3951af62a29c971466f1de29e5e7b07f22e97a8d4e5da1dca71)
(k 8 14 0xe7b0ad41df1bb0a541c6c223e9728cc758b948b8879dd6248c394c79d8715ec6ec30509691738d26a31506713b9c9fcab1de971ce40dde9f0c7a187f59a6d0224e4daf50320aef4889a92b4d06d1866b6150858551409427f10e3d9ce9b518c740c63c151517655905455224151550cfc9aa7b1b1031d7499a9498ad4533292528f838cd5ce4748bb9c73851c7dcab10cf5993e4a8a313627cfe9922e7f9c5caa19e8819de31d03166ef40ad463a0677903176ef50a5447c3f9df3b8eb96c309))
(br 81
(k 8 12 0x1279dbfcfb42c47ca1544fe40d372908bbac38c560a1f6a709b52c71a8b1c544e24fafc8eb9e0629c40cbd8aafc1025e8da998ab1e173111739e1245c84b9e6218e7391739df73122e498c773c24e217aa725e4bcf6c713163b9d3613f7393d8fc241bd4e738554aa3aa658f3185c6c87896cc44c4fe454e2938b8c7395178f84c5031731dce2870f0e213f4398c5e0a03b9cf3f45686710d72cd0225b0f426561cb418f9fdfe1ff1545c4558f1f1ca2c62e9339df64548a9ac45d2e2f61eb317a96cf463926fb22e4ed2d6389f24ebf12f08e5fcfe2ac75ecc44ad174d4e54b97e0e33f17b3163c7c27cc72f67e31cbd98b9e1739)
(k 8 11 0x8fc543ad0fb0c14729de26cef82877d843aeaa72a2b5181ca417e17b0b63c15d62fcc708b3ad7e24c4e8aabd63c2e2a2d54547431cbf9a845afcc7858339176977c1426cbb5397e54535678268da2ad458f1581cc439d15858bd8292f27c1de9153915639355559f03948c71ce6b99e24d7163a0425c6d4f9de67a84395433d1ce6b8e729dde0ef3da4c3bcf6e7638ef67d861231c16acf7798e4f9cf090ef2f54e1bcef47ce72f58f0b11739d3e0db2f27cef53833cbd1f29673bbc9f6394b3ece717aa727c39d26c767c0e631b)))))
(br 80
(br 152
(br 131
(k 8 12 0x14675aac828ca8aaec559155d830cbb36c6e6a9f1822accf938ab19ec18a83f9769f08555b3c369823048aa79ac0c9a8d520a717583f92ed53062a1fc6f11b4250a6aa7ccf9b93541515236d553acc4b60a122518453fb062abd0759c50e5d88d1e6919ec42831c9d0649e26ab478851368dcdc19dd63acfeab0859ba26bb4f8599570316640d27559fc194afa9671a489b23626a36787d1826d27e3562a304d58b9fc6aa342067f438732ee2e244a5a8d9e7119e97c9d4ee50fe16d0b0e71b1ed4e6183dccd1d425030e62159e33d2372c6d664254d10946b0455e6a854143d8b12347b798854fb9576ef)
(br 106
(k 5 8 0xa715622d7e22e1c6aebf728bf59c5473897a7ea712145a4ebf8b875b5d6639c9746ddf0b)
(br 121
(k 7 11 0x10b26f0510b8bc2407f2590e39c5ce3151099b915424e223626e51564fd7e4557a27f054549fc251b59b5c13338a1289afdca147055e93f27f154249bc6d66cf0b32ecc128e93aaeafa141ed762feaf3517e59865504939ed76e5848b31215fa5c6183da5d7f330ee89aee0aef)
(k 8 12 0xd31d705085c54909133be0675c1516bf11526e4de2a9f818ef82aec214a7908a77291517e538cf4dc8433d1729cfee58284854e89afe1607159b3c49c829c6924d52789afc85aaa8a87f42e0a0e73f2766a1fc7172a9e06a317a2f5ae678e519e8bc554e1bc9927cef09f5d89aa9d46e71461c48559b3e0639c59b5c2ccbd51a9cef858ef28d35133150ef27e6a3bd7659a142eca78b99ee584c6c7394e8e8a7728cf39c2351da18731ce6f8dc5e2a4d46794e2af3573c5c5facc1cf178d93b42849d17aba36459abbe120c637c6ce712f49e2e4fceb59afc4ba128dbbe1655ca1a166f26a438df2f06f5d9150db3553b9c7390e2eca79a9caef1de4bd5708bd5cc63e9166a0e3170e745d1b570e32f8a93b4bd1772afc939a67787d2166a06722ce34334e2a1468d2871d72b3e06c1))))
(br 164
(br 144
(k 8 11 0x514ff1ca45c8742bec33d3614e5d54c143bd762ec7f9fc36b4d2a34cef43dca17e4d1769b176ef82a64429ca1962e30b17152e708b679ce6b30e2a4bc77a145b6af151574be4e77b95fe50c5f94355d9e739ae06c10b33f89da9b7b548c3938bf304972cdde2c44a8ef3288726acda63acb3026b4d66ff39c07b19cca26a1d66ef0ef5988d10eef60afe06d50cf35e2a166a32ec7f22a27eb36aaa43ee2b270bb729aaef7f859a14cf3fcd719e9b0baa90b3458bf0bab34b89f9ecb325d76ef8289bb9422e7fb199f43105254ce60aa430e2a609cb270b32ec438f642b0e0a1ecb372bbe1ef3)
(k 8 12 0x13f67a1e296cf2adfee51273adfe304ab81b54939a6a196647d5257cd326f4349df650ca18875f9ce679ae0624ebf35ce728673c0c49d7e395821a71f5988747d52ff6a899b3c9fb5c4fc4ba873354bfc9a99e3fd133b90e13f89aa52f0f1765e8d733d532779c54878d32a5d615295176990ef5fa1606152eb43e0a3ac77acc22ca3448ef59afdaa4545d9355987b2cc9faedde2553f12a6754c3de61d651aac8193ebb2cc5986521576ef1561fcbb4f87f5e896cd56610ab325abb779845188ba65769393b1ce4faec354feab8187f2ec6aacdd7511d643e6a0209ecda95a6881414ba174eb6aaa60e2a49abbc44cefa28b33bd0a1668d1962aff11a4d57a29d6643ddf070730bf33cba6b8a8bf6a8cf2fd0a0e7510635fb546790f15329353550f77c0d8329))
(br 158
(k 8 13 0x46c7fb543fdaa8db945993f3cdfe0a96acfc9ac3c6a89527ea7a1a6b1b17b2783ca429e2e7399e29ce71ae59a14998588da9c8511753b9443d4e5f8a773c2d820b30e661cfe1ea714e2cc9a89b5ce71232d6974a89559916bf0fe938eb17e53a5cb38589b8974aacda6ff6a83f93626e2633e4f0f24eff1ae2273f5fc2de7210e733c5999ef30ab33d5259c1ce245c59b04ca17f131fe26d9e8312e678bb8389733cc145c5c5d85dcd60e9f10f798cf1e70f41ce213e67c6cf326b079bacd0a09f73aec45e1e6bacc10b3dcfc975f846a163fb5d66f30c32ad5227e6a2ac4b91e4f8febb8bc1d2a22e9f22ea70d342b3c24ebb2cdfe1c47f5f91b226878febf67bcc3891f19f1b5988e9fd275588f27c7f5dc1dcb09)
(k 8 14 0x1d6d542c1deb30ef9dafcab6ac0c42c8fc0d4639433e3f03608305fee544de7151d635ccf8d917182ef7f9270c333cbd2ce373509b5d8c11aa4ad45d611aa7152958dc5c19c6530576276b32ec6535636ef838a733c3bd16bf22abb1771b017552cf8da8c2653e2a59e3bc3bcf6730fe33a7d2a32c1c17f3744ca717aef32b041173facd3e10eb37795b26e77acc9a9dec15fb5607291763bd3239d1f33d46176e52cc5487f4dd66d70a34a8bb133919fe6e1ca28d533f12f1789afc44dca59b3c938858f6975f8a69fc99a5d766791746d66ef799032cca9194599565d9462ed1a23ca35483daedde1fc59976ef2062eddf61248778febb4ca541b4999ab960e0ba39cbf33d1aa90a0d746d818a7598469b529779958309))))
(br 152
(br 62
(k 8 16 0x39c4c982a716617a8da9cab4c8bf39c4997a46dcea7608b32fcc779849a9c0b19fa2d4ee76ac2c09d2ee6b21538b12cc53976998d8b339ccf15742d56bf1ca0dae79a852dde73cd642a760c0c7785594ec181877c0d1b49d7a09fa8873a9d830346e6a236b36ac1c55a064f9de3bc77c1d662ccb118e4f9de40956599630715658966f31566986d53a06598e71b48177b06aa18ebb2cc4c80daab27d4e99819ce2ecb342c1c55966f322e778b342859afccf4988daae53e0e77a9c45e86abafccf819cec19a8b316655c1c55bcdca2cc16655b4e3e9f126a7077395274292749a3ebf058c854e2ecb14fb9dab0918e759a634c3683ee2f515ea430353834cef4fc0d7615659c5c44d3ebd10a8f885559762aca71229f5eb960e2acbb176bf33c1ca97599135dbbc58b1de705)
(br 131
(k 8 12 0x31c4f9862158eb127e8d88587161b1d2e22e93a5a8daf44bcf64b586c74dad44fa06639ca40d6a39582a311b779154b58e33d170c79d9ddca1b4b51fc0f6859ca718ab1d7a454b10bd3dad49391726ae733cc6778634db0606a713f206c10979db962a25c96a6c4b4e54d9343ac96863995ca9b9c9c47581bcc326c552ec1a487b33c5b4de30cee9712e8da069f9b8fb27f3b071304ee5ec551b0e23066b035391d10a5ec6c8ec0ddeb3)
(k 8 13 0xb328ca7136588d3598bf39d4634c991cea31cac153c845f98e59863bcc439271722e63b9d4611d609ab1739d4f151a644c72c7c4f82f93ed3588e513e53b4e5f175189facccf2fc11f72a5d66ef79c1431d6a31c93a9c9f5e820ca790afcc7053c5d7e25b156392173ce5462f451966bf08ac5d46e712eef608bf29c35e2a75accef6a84fd2eb328c4c9de8ab1de63bcc727ca71de63a4c63b9c5ec9c2cd4e4f8a763a8e370b0c75a521538779a63bb3cc75a92742c89a743ed4e679ce6057f3f11d6797ee55184db1c599629f0cf136c75aa646399e24e85cbce733d4ea38d89a93572b3c45d2724ecf0559ab9d0b51afc34eaa484909d66a2171739c5e8ee51cbe2a26a939371733cef72a9d8303)))
(br 74
(br 164
(k 8 12 0x7fce434dfe2ce06d507f26dd693c1c598b381893a6a59c3de61e42ce0675d460f291fe067598b32f4fe4dce43f855a8a660e28c4dce49979c547fa5e6a8878ab3fdd6b38391723eff25a0b331cbb9d9a4479f62adae77a8c1c2cc7921e2ad2e3fccf2fcd7898cf35cc77daa682f38a9c447e0619eb52ec3f8e65d9a6a77d869ce48f95159c0c34dfe8b88513669d344d9a61d4822aa645f9ae739a68197bed461667f49ca911e59b4c7593734cff0febf59c0daa31cd7055cfdaf271ae638c793c5c28c7f49d52ff19e5b5520ce63d8e862d44baace593c3de721)
(br 144
(k 7 12 0x69bfc3ae3e9fc2c618c34ecf613677a152e24c77a156610a47932b513e779ec4c8c6779533f73849a3e34d7acf39df643d1f39c618c359a149985c6c49cd35d8ef539523bcd3598a72fc5f9aeab23e4b51f9f926b385b5423cfb5d87f23f0b5f8d731c77a1e4790b6b87fa16c38fa5c28e1ecf5a89726d56424ff42c3bd0b4290f3fd0bb09b4276677799e42dae3bd0b6390566f3)
(k 8 13 0x1de396c31f21e39e374126a2ae4e778272813f95222f3969a8c77bcdfe4ec3bcf6bd1768db9c0bd3fcfdd63be376111b4d952938d57792d46c47d533f3bec29183ca446c51956f31ae8f877ad63625a42ad5e697276738c73bec30722e45e1e6993b7784ecf761838970a0cb53b7799c9c9fde627642e3f615190746c8da0f6142acd022170f25aff47d1714e1869d9ed8e4ed1f4b8c342c77ced175988b8b577a5c619761ad1f5194f3f73c6c9f8ab2d52e18e77c6d1759bcc57e7622ebb7393b4b42eddee718f1fb0c1ce309)))
(k 0 0 0x0)))))))
(br 114
(br 92
(br 121
(k 8 12 0x5dc9c9b21245899c15095dbbc43d15a08ff0712c49ba4c3e4a24eff093aba42ef43e1221290c1c4860f1f08ba8642ff2825062e8282ec8612ef5d87fc8498a930f21f0b14987a6d569712e12f1506d43d2f09212a33892142445d2e87a0a2829712a7b84a85debf05fc85414c53a50897a8c98931a0a85051324986f4d543093887dc1c4bc3c388a14cc542c47b4989550c264e25ea127643d429709fa0e6f9d9215e90f20e8a9bd42a307725c4a9be7622c42a4e6f50acc50459c965e4544fd2e8a9673d494de87a4e16217414cc48516286664cc144b8939ec2bacd2646c4b91b4ad2643d6c9550c25dec7)
(br 106
(br 83
(k 7 9 0x9142c55bdc2cceaff24222f3182a164752f22b3b263177b87d09793a1eb37f9dc8790f10f449661f52f0b77905123157ba4c4551938887c14ff11d485feb3232484fe48c1c9c917399271567f7b88b7fc54ca41cfb0974f5ff210ef90c14faa1)
(k 8 13 0x858632ecab8bc1c285275984552150acc49521598a18aa8da649c588b14568249d0b908872c612b31622851f456824ec51c7e122cc378fa4cc7c2a8faa190b4d2eff050898a862a41c0fd424cc56a27f55bdc45e0a485fe2468bc15364849b24c3fe9a9d88b20e7d82a844660622e0a0a145c7450c85fe87123829218591d485fe9759bbc4662e4145465e8ba6b210ee45d4319839190a18cc1c2ae121d74128633178188ba771f1dca1143437f81be2aa17b875bfc28667050fb0377a7c8c89340dde5189322b0324ef75588ca2c49df649dfe7b20a485fe971fe50455917177b83fa4e657dc5542bf))
(br 131
(br 127
(k 7 11 0xa716c77aecd3059a9ce2a8855cfcd32ed427f0a12ecfe284fb69a8c4c8fb518a723e97388d31fc53a2e9750c54266b0a84fe142bb779612c5a70516212eb32aca342827cfebb8f821c9b1d05dd7cfe939a73d50c243eceb598850eb4ca855623e8109f4ca857625cab12ea71564c94225cc6bb9384b946a78581327f0a7999ed42bb08725d0ab3778872ccab2967da8c4ca5da721)
(k 8 14 0xff037d840d6689265dea70fb5985997a81bed4e29cfb5d893a0649dde7ba9cbb9da1c4950921e84bbcf640d1f0bb36a85329f143848a12654e265ee1ee4c6067f7daac638ef5387da9cbb232465df3b438485194c4f73321ea707d50a653e4c475c84454ff351d69b34c9793f1955c1426d66284995582841fd4331465f6b3166ef438ef4b826d32ef6382ed42994fc8c3ada646c40ce6fb5392d2f477a1c5e83fbee06a731d3614e4b8a13fc74b1206875d8fb23e31c9fcedf66f518971fd562330327aa126224632a34fc5c2858e8a8a782a4a1428fb1df62ccc709ea862e27cb392bac1cd395084d943394fd8efb8c91f24a4cb1c285329f0a14cbbc4c97a47c1ec854d87b1bd473f63bee430b))
(br 81
(k 8 12 0x25ebf13f1724a23298c962e12f43cdc9792585c3d4e14f2f23607f8ecc64b175fc0c978bd85836cc443a84bd0be44a4e2e4748c9351171982cbc22b41474fe0da9ccc48ea2633175f84d8df1706f9fa3e92c2d8efb0671bc7b5f86f2067b53847d331523e3ee3a4dc9dc7cfb8ace48f9f62885d1dcbd214e3252520a137a3f15476721427b27e13433f8929dc4ca121ac94ace4a9722a07f5097a96cfe7240e4aa785850c544e5169dacc90a2afb0fb4ed6725082bc917a196645d424ed0b8f82e9dc8592a5da6ff)
(k 8 12 0x8cacc42566ef10b779ee970ef9087b50afc7d87b22eb14bc9b0f697c660a85b1c13f47e46136bd8b8bd47e16c77d9171418ba7e061a6bb10aab2169f2765e89bd448ad0606a77f869a5c3ecf78b8fb3be3a43cef3d84b93649bbe16c70ef9d91d8b81b4e64492eef85a9c8a9223bcf731d7a4547bb1c77aed429f8d882bbc8c8daab0eb232f750a061fe3de3277a85769f2a23ee423fc3be4305a69511f7211035590b399b4415de40dfe7b9f849bdc55683030ff3dcdaa18aa9c24e7e758eb9088a9d7197b87b0fa1df2146542eb82b1e5e99)))))
(br 80
(br 136
(br 134
(k 8 12 0x29c4be0693d740f6cf0fe93bfe8a33cf3182ffa4ccc0a72965ecf81842e0669cbc549a7337fd044cd9e4ce0e0bb3e91620f4b53cb52713e438de49d4e0deb312a53b0473337f92d1fe5d9c459956968799f6622ccab99aa45f87b59976296c124557277bd942ae0e23d2e10b378d2a323d9e3fccf2ecf69d11e8188b0daa7858cf1953606d45a2eff698a714e67d045399e6398463879a2e8f1bd277b8a72cc36a5dfe1166d67ce4e2b1)
(br 140
(k 8 12 0xa8a923bccc99b3c5b54999b1c27ea29ca8b1710e55855ce5320bb2aea3398b837a2e4d15d99a5a614fc1c8b83ad3ba89c4830a324eb6a493449c4d9e43c3062ebf39867a2e4b60f5121e3ae2e1ed9e4b4ab94f351775d839853f030306c61565fcccc789cd541308a72fc2653e6b18e5f9668b0b5cbc9f59899c8d7e7b2461cd134f9238baec3fa8a1ec8f11e97b06c61bc1354a7f0f6bf24683a3e4e23cbf27e26ab17e2ccbb978bf23c994f8a9a832723a4fa832317e4f87bafccc82cbd5613ebb2ae2eeba88ab0bb45dd68f0de5d8ab539ed3af7)
(br 152
(k 8 13 0x33d0f1531714d8bc1c2ac938ff17a791510e498f6739792b2ac399ee1e0ca38c557e0ab29cf69d10942ac48a93a215634f67869ac455d4729d9e29e0e7b4fc0c2ed1e8787d0ad9771738c549d5f86f08b24e7f328fa454e34124e99a1225cfa459ecb1678459c4849163d0c6594e25894c8ba7649d37458939bc8d5d9fd8ef30f35f860bcd761aa1968327558639565dcdc3ad2755a0d132725997e5d9c4654583d93e4393427c6aa6a7f26a26ab2fc5f93ebb3e88f1fcbb17e1bd767126aa2c4e2e1527b0f682849c6cad9ed0f2f0838f66f57d2f93aac24c9f2adaa6093525e5fa34a909a7f3dcec559822ecab47c5d4ef7)
(br 83
(k 6 9 0xbf43c20e871ece72f0f69f29e4fb3c4d483abf275583dc54c10ab3f93f079d8559053dc1e5ef70a52ee6e95907177373dd5f4692f4ad522832f20687cac2ae2a95cce864ad393de4eff)
(k 8 14 0x2ac9f21c5fbcc21d665d8588aecf558ab21d7e50c1fe8669bad3e851565f87f6790ec10f348d7e3fc54c1d3e2acbf7b9ec2fcc7798bf13eab415fe7b85d89f55c1ee68f0c13ad275f98e67a3e1771f18f277984de2b4349dfe157153ac5db05ee1275f99f0326e6798ef31373f83fcde862ee4eff0bf2add6f70eb638d53ad662767f1ee758ff2755c1e666f18e678899d660cbc2bb3e0653c7f11f2723e46d3310e63cad37a7a4ecf7991f4bc4bcac4691354cdc8ad049c90e067afce305a385d9fca919ed350e6f33283277f8b33cc2cd157fcdc8f1fe93aed137ba2c27dfe282f36790722a839d6f70ae46bcd8e1843ccc29b6083f87f8a9b44f95423aff40d9e7b9134f985563cc6393f070aa638c747836a353ef713e20e4b99c4fbaea247c33cdd278abfd7699)))))
(br 121
(br 132
(k 8 12 0xf6bb046c547b5da3c134b159c3c3f8a325693a5d6620e8ba6e7f13d4dcff275dbfc428972f61ee767f93a364c43bccc478994bc848397309b654c64e8b9fd76ef09393177d5d2143c9ea1a6d4b94619c9ba2cada8c9f9238789dcdcbda76ef939fd66cf0714790b10b519167167886a5c8f22dde27e91a6e7f08b21e36ef28c778cf3bd2b36a0e7159846a3c41e2a41d3791a2e5053b5964e7f0caa0bbd76c725690a1a9e87d25485115989c491a564d626389a6ca21e51aa44aa6e7f0951a48b9fe7a71a084b9c48a8c2a921e48e6e7f3d93714663c4c9ba27314685dc851b1c48511b4349a309eddebf)
(br 144
(k 8 14 0x2350b11a85af43fa16c7107639fe3fddebb2ac2653d679de23c991824cd261e16655977273bdfe43cc726c3059f0b09917e5db06ca58bbe1b4117624e7f2edfe06da4a623dc143bc3447c1dde26e4c8c137a8d9e26e7f3bd0d3fd7e26e7f162ef4341fd770763ccc2ed273bdfe2ac4b9debb838ef22677c1e621febb216c72fe7b170fe5d87f177277f88d10f43a2e7f5f8b308759c3c8f11abf17e4fd27599fd8efb)
(br 134
(k 8 16 0x2fc6d12a77acc46cce3f94663b3c63819c878da1ecf0fef70d237a16c712e63bbd661ef4312eef5d9c43bd76991fe1fcab2edee0de952a57e22c97116a36785f837c7d776577b046084bbbd7e43c8d89721e1eef59b548b87bb06920de45accbb3888343c60b3d360fb65166d5548b29bc1eeca7d07b1bd76589c4458895fb541bc8bb2b05df3111fa487b3552a1eeb32eca0962c738889a3e8da66cf4d87bb549d54841d464bb3c4599e4ed66c785899afcbb2741a46798e6d45ac5df39)
(k 8 15 0x29e99a2e7d9fc9b18f0b2a62a65e4ca668b8c785d54519275d9067b893a546798e8302ba4e9d88ac75e8c73dd661b431df68f5f84cbdd76719ed0431d32998ff41ca7b1df61565dc9c7f8bb7bc7c2ee4e1dc8747d7e49d8efba0d241aa609065d956f7a08d51c541458d51765f9c62e0872db1738afc4d565504e2c77dcc431d07418c74cc85c6e6e4cdde55ca331e261437fccc63877ccdff2319e63c6c518ef63c4e921ab0f06aaadee63a2c28d9e6397e558a995c7b17ed53f8bb17e5d9fddf3307f9f9761c57e0ff1563bee6305))))
(br 106
(br 95
(k 8 12 0x23645cbd2307b53a673b45c22f3187891a2c9d9ee670508b1fd1298a8221a9c8a798c5e2a46c7b0f73b24e22ca73faac46e63178e9170ab0f73b989fc9192345e62ef82bdc86860c5e33030a58b8a798a923dd2724eab24ea4c8c3f8e22ae631167198c5e2a1157b87b9c4a73fcc60a29d1714e22e7f9cc9e1a276a3c9c43c14294b3439572f07f19e4f232061ce1e51c5e32fb08b8692711d435173377893cf49392750e93154368228c3d94945c9c166608f733525164bbbe42ff)
(br 85
(k 7 10 0x10329c819314654f0f08329c9392f4ee6691c64fe1067f8191d4148cc5c8b8fa22e7f9084bcff3345e329f75c1c8a94926248c35159388bc5505549492a3311d60735198c1422f3193c341950d9c891994abad6839569222e3794e6598c54fef7)
(k 8 12 0x75a8cef086a43177fa5c45dfe9f10520b312a90d20b3138887c7505484a33290b12743cc637c5c3f849e1a8aa4e5e3ec871be2ef707316c8b869194362e0e61ee771985bbc8a8a93bc155133986845c9d0b116ef90bfd82a710504c61a8ca1e5e85bee1e484415d7333ec9783fa1e32a78386f069c351543ccc49e3a8a92786bec8e9334764ea7127a4a3e18c30a1e3a1a68786d04859a649cd35268226e7f49c43b4e662352742d4f217f83fcc4919497fa172109da9e0e4ee171926685839916a725ebe12e7d0fe3da9e762675f10799bfc45cbd0f0d16b3f8ff1ed0a04d9d707b2c84277073f87f43cccfa3ac4bd0f334593f4cd0f53c15deb3)))
(br 96
(br 127
(k 7 11 0x12718449d4e1567f0f6478ab3fc9df64d2868f84587f5dc7e8214699aa48f9fc55e4e1bc67c7e8741a4c5483851954aba0e394691f1565dc1e4e14f65778bb25e23a992ae0e7f266538bf29c3189918c268caab3faedf72717653bbe932108b2ec53aaeca157657da161761bc18d16bf2ee661bd4b53d95de12f0b08f9563a899c91f4bc4bd4e378878fd9414e33ce26fa189785c56830d)
(br 133
(k 6 10 0x86bbc8b921979194867e21a7f93a1e8193908da9663b2c842b29ac1ce68991b2366f12e7b9dc65dea709a8a322e2e53c660641c9712e45a9c22d4e4bc35decf)
(k 8 12 0x4ce324659e10ebf13649d16cf86bbc2ae664ca2af712786855a3c3fc55ee4ec26aac939ef1516593c357efb046e7af73ee8233c9aa9c5f94efb04553bde623bc5354e2fca79ebee4211a226aebf33c4a95baea7a24f5d27239cf54efb0fb498930e6fb5386f5d95714f2f55bdc558a32ecab97844aed1b078c8bf272a0a9c2ecab9ca3229cbb14eaba0bdcef86c5c8b88c9bc3d9570f10e938ab53844c662ebf22a86889989514348394e898cb3e06106ab25e55919a387b0fe9304be927f26aae4e2329e9c446c37c9e7a958bafc8ba1e45cfe45d0f8c91910736a2f390899cc364ea77d9275050d13b5f86f2fc7f4bd4e49c269fd574915f7d9562ae2e4d54f311765f82aa1d175384792223c6f428eb3f9345265e6155c65ef1d)))
(br 131
(br 132
(k 7 10 0x42accbb77a7c9d9decf07f93a1e4549529e06ab14e4f842a7e6a27e3229e622eddf1718f230d391a3e0feab2ee4e24ebb2ae2a0efa6932bb24e69aae42133210d358ce61a276a18a1ccd565d9fc8ba3ea909d9fd77271465997655b4e7aff)
(br 140
(k 8 12 0x9dbbcb321c42a7c51b3c7ba721d6f742aac428e22ac5ebbcfb2318e51823ddf2f2261fcc73ae3a91a7d7623ccf041985d69f55a6416e764e49caf4f618e9f5d8991223fbdd5627d770ab7ba3687177132673b8289731e16a708ea1d2a5d90f10a3ad067f5583f8c641431c7692525064752aab4790b63897cec1fca343d0e139939fd0f55c7497828e6b3b9fc2d4efb038a6c9ca8d7a1fcef29c53a341551d4f4610aa36a25323ac8199477d5d0a9f5d8226854fc0c4fbad5717)
(br 144
(k 8 12 0x127415665dbbc0deef598d31fd565dbfc176ff0ffa6daddea70829fd4efb14e2ac9529c9b8ab4a94f398b9173fc53c2df6a30bb77a4620abb2adfe1770533c2eddeff5383fa9cd348c539a6ff1364e4feab7d8950fea7176ef8ba3c4f9765581ed4997bbd230ab3f8ab2ee4e2cc3eaeddeff998eb1debb2ae2e10eb32ec2927f26d1eab7da143aeaa1fe7a13f2f48d1713e524fe18e4e6995525ea4d441f61a8977bfd7623ca4a162ee4e23da6ff07f4f89fa4bad5699)
(br 152
(k 7 13 0x3ec8da765d83fced0321eef3d8819fd5623cc70759c5668710321e1fc717b9518187169a1e5ea71363ac20ea2f7272a73faadf71d18e3bd66558531fc91a2a89aac48cfeef998bb1de3f9ecab538872ecc729c26ca94794e1ef231539cc54feab7dc143f8c73799e2ecab13705428b1146c733ce234d03416261c41cc559fd1e1cc8738bed4e2eddf17)
(k 8 14 0x25d4e4ccde3ee3eff2bea9847a952a53875af4bb3889914a9529eab170639463f9344ecfe519c45198e3f994a19b54e01fce226bad0eb32ecc71273dcfe09a7f75aadf60da3fce2a71d71710e0feab47917638519c46d1fd4efb9ec744c92344cef99899c551b538eb44ca707f4bd76ef8b855bac27c6d5d956991fe3be2650c63bbe3a8da9c0872add65d9fcc78e8ff31e46fba4c142ed32414ff1dea195f9dc754e23e3bca99dbfe660b193bfc31e4f0b0da23d462acbb3f98f1d7d85da54a70b15dbbe2f0d)))))
(br 141
(k 8 13 0x7dcbca0a12cf18e459ee8485e90ebf31df723038c550d11d38cc5397b838d051d4844854f3114138a730d7d867a63091770d77c5c6394e524e24d95222638afc4f93397b1ccf25e67a9e3305069cbdf631d3b2332f82a164549cc3421d4f312624c57f033ae2e4651714f21d1651c878488e9c50b53a2f0367a8c45c8bbec8bc0e623ee422fd0b8c89a937490899ec99a7d7f198289f2fccf216163558bbbe12850f79e8a74e47bcf47bd262a82853bee4248d0b33e321de4660a9f1ef2321a9ec5d7699)
(k 8 13 0x90bfc8cbbc81b3c414f64150b2a27bc648cbbce6a723245445c65ee4660ac70cf858f78c8ff69893a06a733c8e95182a1a8abfc868eb8cbdcfeab20640d055398e4550d1636389f75c65ee13f0f64fbae3245e4305139485130d7791522a29e0a7f22a29e1b2723a8ab4c4860a5ae3a0559ca261aef7faec17a58c5d9e31c63c2c4551d5f89fcec8753c5df61d71d4545392c539ec23c7b8ea1acf2124ed092771f8a91f8e91d0deb32ae867f21a4251f8aaa490a3e132bd9b9092cd2e0de5897b3f53c2c89a2e2ad1f8a8993ed171f7498e91747e1221c971631786b4dfe2331705dc5e6229c53c1445663175f88ea2a1c54e8bcc4548a785c359f030938e90e1cc898b875d1c3da76a7075c649a3887b53c149e913175fbec448ab8a9d62a57e1fca922a86b4d0e23a90a2b5150c90a2b0b53bfe5ea3)))))))
(br 74
(br 136
(br 134
(k 8 13 0x97b045591926d3f07093a9c45aa4a35f88b1529928d5651c2cca73c9832737b3c46c8dc5d52638bb31e0e1669b0a38da66a918f0b67bcc30c4baccfe1474b08729d6660a0e2fcab67ccc5f9416794b53c0d52094b0cab4bd2c4b54b53c0e160f6bf097a2916a720e478f6b311e2a4f6ab07b67a0f2d14e55855a5297618a5305075dd2e4eff18630c969ed4e1ed6625e61acce230ca2aec1eebea5a9c7f91e23e0eab126558f61ec7161ace4e294b341c57652c18c8b312ec31864ecf6bf17e1351e48aad52f7)
(br 140
(k 7 12 0x8baec43869378eab311eab0de4c93a9f0eb2ccab183175f8ab0b2a32cc5194e5f89dc1d66736787d22e7599e83d0c94acd3f0321e2cd8e304b312952b0cab998304a5619662cc8f55cce4e2347b27c559672f1431ec59cbea252652c3758a727cab30cb341c599561ed86eb9684faec1ec9f94accab07b306524eb0e8a1865d94e23e8729c8fb0d6618d57512763af7)
(br 146
(k 8 13 0x13ebb2ac5593e21cab27c42ce26f8aacc5d94623c871863ac94c2cde97598c329c5fa8c54aac29d1abb17675a520439c52e8d8aace9e2fcc328c1ee8687a9c46aec1bc30cff3714f5f999077594342e1eb3398b32350b4fbfc6784fb54fa2ec60afc5197e27d56cf0ab4c90f3d8931ec6f60839d2c6f67a9e8653d371fe9da16558e6a710e5464ebf29e83a52cf09b4394e9b897d460e9f59c0c11a3dafd521369d5d887c8d5618e42e1f291fe11a97939276393b83c5566f3)
(k 8 12 0x2ac5593e9920e598b31670f538b35f82ae0e53d0c3f952b367c0c5f95649d6624eb31275993749d52cf45854b3cc74c8a950cbf28659b1d86f31865d9669b8a726681accbb176539474b16653d7d1a116bf2ccab1d643d2ec328a51a060e69c9c47f99a1ea7a1818c9a3fb0c6191ebb28631aac4788f9ca9c559d613738ce5163554e0c6971fceb61ace4e14323d5623d1f5f91557c1fcdd668b14b43d1e18c7ba193343d66a70879ed4e25694d0d1f4bb0d52ff14347cc34f88f5595f49c93a3c979fe3047b61d0d4e50c8d1e67f0ce49a86a726e2fe4e3cd2918e86c35988f2fc47acc498f6a707f2ca861ed661fc9707143932eb8fb0d52f7))))
(br 96
(br 140
(k 7 10 0x22e277173b8d5186a58f92317717838c32cc86a9e16ef03acbc49d27231473b09352947175f91722e26e1e9353bec538b347d8624cbb1f6b3093294b33fb0e4617e53a4c619771f8bbdc5f8bf29e3a58d3b43e161f687a9c4754e1bd46bf8b89322ca92529da8e8386f8ba8c94a3a0df3b85a9d9f03)
(br 134
(k 8 12 0xef4bc7b9dec325e1fcef61bcc3ba3eff0ef53a3e49c2c3cc3fbdcef9e8ff3bc328daa728d12d523e7b87ba4df71d13b42d4e42de629c5194f0b7f91f21652e76a777c847991f455fe30ca72cdee30ca31eeb31fe4ee2ea7206cf388c322ea733d3645d033dc5f96567bcc14399df5658a89aff54840dfea70a781b3e1614e7129e8fa7623e8bcecef3d18653935df410a95f899a1ea96791f08b539665dc9c2cca34b94f0b07b30cee8faa5fe126b30f65dc9c30cee49aa5ee2ccbf0bf54b3c3fe861bd0f9394b85a9e060dea714e30c6a98625cf6a72ee76770a56189749c87599771f17e5d887598cf1ec37a970b53c0ddf29)
(k 8 12 0x5fbec2fdf62526f21c42d5f9ca8dff1f0afa4e8759859ca54f031ee3dc28e2ebf07149a9df73d059afca1a9c53b3e062ec47d434bb0cafa86a307b20663a1a9c236524388531acdfe0933fbdc31afc87a0649a9df74911f7d9ee13b24f1f5fbec5f8fe1c5262cca98fbde8208d3ba3eff166152bf146cf29e8303928166c37b8c37dc7430def230fb5f99e152f761bcc5d98649c7f5387118c2d9fc25cb68d598751ec7f235460b68b3ec22cae3da9c47cfb3bb0d52ffa4c5422ebf7d9fe85861c3c93bec25e16ef042c9e92ff1fe42cea439e7075992f42c96a92ff1fe45d0b49bed4f21)))
(br 144
(k 8 14 0x45c97a16b321623e2eab0d5868d596899499075d886a3c9d93b2889729e16d525e91a1642c1d66ef156216b36384662ea35f885a8c991469353bec3f8b37789f29ab32ada623f15468859a6ab4c833e3f2524a7f19e4b89759c2c1de4a49566d3518a713f1f24e77a143acb61f68f8f86f25cfb42acc5250a8592d69aae0e1de61a9c25ca79389f69aec4f4ea438bf1a687292973484b8ff270754bc2c2765b3f92e45bbc4392ed328acdaaff04bc9c9b25e618f6ef5d83ed0930e4e77a1642c4bbbe1a6d2164990d42cfb8f95c8fa127dc1c43d0718ec3a190f14b83a1f2514b87b0cfb93d256625d0b08587a6d56f3)
(br 72
(k 7 13 0x2cdf681c941dc61c7dfe47df681b545190323e51bfe4a11661acc1f62dc9d66548b338d242ac34ace5a9da3f2579c548d8a92ac3a843c7c9ab379a4a29cab0ea3dd0f528759f9dc55c0dab0d11f7f8f740e362a4d313629d2554c0d460c33bc342a61af717f036a9251aa22c16d667d12e3db0d530d79ca422efb5190b8d8fb1f70b08555c5c539f640c8555c760f19)
(br 64
(k 7 12 0x3fd0d1e7092823fc8ac5ea2fb0a37f917839f61e7418a9073cc7fa0f1f8491d276969511278ad063eff1418fbec5053f031fe1ec9f778ff8f8ff81c264a3cc6990777a7ca386aec3acf34d851bfc84c1da63cca32065d94699869511fe8e98d0b0f34ba6e4aab)
(br 56
(br 160
(k 8 12 0xeb0d14e91a2efb22a8ea2ef708fc5566ff1ee4250d639523ed0d21a7d90d4551d7ba4d035387fc0d76991de7b92e3bcf75287f9f73d424819f7195f8f721aff5d93b21af722e4bd0f49bec3ed0d3bbfd4e2fc43d26ef40c86a06ff59b5431e162328ea4e2e2fc8ca4a86b3e0622a67c348a90367c95fea317613f4bc3515548930d59e89716c63a4c4392e7bc7ceb0d1fe8fa764964e21ccf3dc7fa1e97276c7349273dc9da4ec749c5566f3)
(k 8 11 0x85c1e5a3bbfc5d893598a516d86f32163bdee2cc3ba9e0e25aa728c8f90ab37fc7440c53c1e3a85c6430c9342c47d462ee0eff126f39ec247b90b7d8bb2cc348eea37f87bc7cfb11f7f9f7251253eceb59c1c2bf1f4b5fe2fd177da8e3a146ff13b83c7431e1614628d771f40dfe17e21d6663c7e4725848f73ed070fb9794683c5c83c2c538b340d7e1670b77b54206bf6aa0e41c8f25e83bed4e1035f9ded510e6793b21ccf3f8fb75c1d662fc4ca770717f1711741e06cf51c763351))
(k 0 0 0x0)))))))
(br 68
(br 140
(br 96
(k 7 10 0x91a16ef25c10b1b5324589322e2ecf8188bafdf6a30bb8b89dc5c8b93b3bb561a1f47528a87af61645c49e3a4761e8ba4c2ed0f8ba16bd7d8932f44757b177b82d946879ec7dc5c10f37d0e2e0f74367c744ed9e55dde87c2e06a7)
(k 8 14 0x82cbd0b33cbf0ef3dcee63b0c858d541d4ab3085977073b8fb3dd0549a06a71ee7d85ea9ccf838b317a9da9cc3828b32f617391f67b94e3ed7622e67c0e4a494850f63acc7132879790513292c75234faee0e0eb81857dd69f83aec77acc45e06bf20e4edf6a76a8c735421e2f070ef6a8972960eb31f63ed05478fb6a885a76b383a9c819f682a8ce35105fbee4622efb518fb11b1727cb313ebd03ecf7391c6768188ece57aa783907186ef17e53bedab3122e13f172ce0e22e59c1c4157699779172cc6397ea3107859070bb1cd7a998ba9df7211231ee8fc14618bf30d3e17e7b4bd0b12ec320a9f59a163619e45d7f0325e1272f45d7efb518fb27c4293e8293b42c81c764a21d257d90b53ace0e91))
(br 152
(br 121
(k 7 11 0x1ee5fb549b24a8d21a82bbc0feef31d764351721afb5fa9422e977788b6792521a8b3ed8eb10c71471dcc7a488d92afdf6a30ef868fa3bca49370f08d2c4d54b947079284d99cd50fe51c9438a4abf31df6b31de43c8689ac6c9b87a5d6616c9b05b87bdcc73bd621763f9dc3fc341dcfebf1060ba26c550d3fbdc1c4ef86b1d4ac3)
(br 130
(k 6 10 0x81b3ca717efb25e3f9764e5631713e3ac4faf44faee2e2ec2f44cd3e8577accfa7d83d8ef1fe76771763faf54f070f743d4e3f93627cbb2cca76991722cb313b45cc33b92b44d0f49a9dded5)
(k 8 13 0x1dc930a73bacac114e2949f25e8ba76a73b893a369143d26d507d918bb4ec4faf4968c743d7aa78e89b09b96a9cd325a4faee2e4745dc5dd70712f53853cbd8624c24d4e61cbe1a22c49897bbc7f41cc19da9c0fea523697a9daa2cc9da9d82c38e88518644d760afc6d572dcb54ed518624d4ec18bbdc49cd3498a720e2fc5ea9e5e8717e09ba3c3d4e9314e1fca77b88f63b0e3a16663c1e462f4b11aaa518e49a8c519a6162a33052620e713057aa78bbec3bc83a7c51afc43cf643c3fa1e8724d4641d0f4bd82a70de4587b08b38a8c9ab054ecf8e816c9b0c6bb0fefb53c1c6787dac54e2871d5fa8c5191d53b062f03)))
(br 134
(k 8 15 0x939a677aec51831ddec328c92a1643ddeb37988793b7ba9c295debf6aa444fd0f7794642cef799033dc4b91622da649d3f43c36a1e9353bbdaab11ee4d8a713b53976f712d43d4f03938a333c81a9e162ecc310e4bacc4ecba2bea5cecee4bd4b43d6581a9ddec106d538ff3cd7612d83a9cc3126fb5983ba3ebb408ef12e67bcc69877458e73316661859986977f859a5dde0efabb554e116f36796c7989f1dea76a9b4779171f70b83849c2cef79b1c33dfe19e8b3ec7fa9e1647ccf4d88b9f633d16ff69a8d621dec31574bb3c0b63fbfd2e16c859fe9777acc7784b5fe0ff3b7dc9ca593b6abbcee3dd26a707f7f8cf4d8a725acf85a8d833912631e76858b3276a70c15994e51c2c24ab151b4dfe20e2c59e9b18f0b7985894e61a4a8f16630d62f31769905b27685a5d662165d045d2dfe7753b05df21)
(k 8 12 0x162ef2162ecb3798c7166eb8ec1c2c58e45d4e5fbec2057a29ca360853946c12c45988b9987f5d9d61fd0b51c7e3aff162539667990f4ec850a375c7c3054ebd7f8912ecb1182b31fe6797ea314642cef60a9e072917609f96aecbd759072c4a31864997aa77d85eacc53966ef17a4ecbd53bee1623f0717ea320e7790743d2d4ec936399eb12163bc4dc9c3f9de4dd661e25c9687f5ea6e0eb3798859de69ac4939de265a6bb085a8d9e79a762172d4eee2b314629cbb2ccb69d8b323cee8d07d9dd4e0a746cb4699de5193f1f1de4fa157634c69c3c29df70759d3434d1e5990b23e47b4d3e49d0b53af5ff21))))
(br 134
(br 56
(br 83
(k 8 13 0x415171830b14a5889dacca50c6c1a0bfc978b18ba16304b12965194b60d05fe33d051321828b2edde30c877dcbc28c973d94349df62c516ffa488710e0f6ef3fd2eb112e12f173fd8221c970ef3dd867f6aa94838c36a9073a8d328d0e304de91077b0ec21dec3a0a6676770459475760858c5c98c761e47460c5c589524c9aa45d3b60cbdee2651b21e23687aa5665050f58b55de93087548ff33d622460e4c8a0c2c43bfc22e82cf60c0c2ec7b9788b29445ac59e45cc3186549321ecc310ebb528459ec3696652a4c8758cbc25d625d9bdee07559a444ba4e85976a50a325ceaa91164b88b9986792ea951ac5ff11)
(k 8 13 0x8b9f649cef1fe9711179b1d86a51f67faa43ce867790f3bd8613341cb19874979d0c49bbd8e46c4464e5b1dec728d9eb10a0bbc77aec1e67f7798ec35281273fb5487bcddec314179b3d5212f071e6698c161bbc34cee304b60ee8b79b3d629b1e624dde6388731d4603be82f3499f47f90f3fc7ba231f79b0d2e21c79881a1dde67a6c61a121e6773ca5c63843cc722d0f4177a4d62424c303dbcd1e21ef33ed0f071e6588889f48b1aa889e6c34b90912e7d077a4beca0a22a4a2d0eff186829fe25c4bb0c8b79bdc3ccea22c9b3d9273cd26478934b84bd049ca923ce82691fe97c0c9343bbc0fef34d91f4451e49879d5c699dc69a1c88c9d16cf548c719f071e63b8445e6c363a441fdee63a4c11e2220eff3ce123fdf62ecc71e64ecfb839fc83a8cde871fe3fe2237a1231d86354937da3d4ab3))
(br 62
(k 8 13 0x41e2249b544ec772170394894c0cf749b0423ca78389b798ff60829cb6ff12f6184d93bde220859372953b060617e7bb0526ab0ff4a64a4960e2acff1ee221ee930fe4daad822ac9318f0b20e9b3bde6b315605188a9cf60d388aed1e9d2221ee9340c3fcfe939197b8cf4dc45564bc77d0449c8440e52c110b7f99e3dd032ee0e465831153a64505311077fd8467c7d1e4c89733c4b966911de5f8c32fd2e494ef5999f410ef3a92519f13186ef3bcc5e6129185568f0b27b40c3d87b59bdc7f9ee6196625d7e4cd9ef3888a71de9b1347f99e899de4ec3dbdcef1324dc0d4f2908f26c9a3ce62888ff20c98bbc7f88726606a794d9582a9)
(br 50
(k 8 12 0xd528c355de9310e49a9c14e639e4bb77a3c778e620ea733d464091127c6aa0e60bbccf22240d82a73ca6c1de9b588839277ba3d56206d53ccc13bd7e3cc5183fc1cc779c941ff25479471107f5590e77b05664944566241e92d51fe35676c11313dcef6aa4c3bca0c2d83030631fdee3dcff598ff0fe8cbdd821363dd0355d2455cc60f1153a445894e2fde62fc9b5192f3fccf24c5d9631f478bf07b7b99e1fe0ea788a74182c3778c1678f31e66a982ef116cf5988b0ab2cd22f30cf4092222e22a33057e1ec8b3ec2cd62930cf589831f0f667a0e2524ea2dfe2cc48aadef11478a33046aa4420e916a983490916aa4c2c54660c0c0b68b6788b0f67f40d2752dfe46c8b2be7b7bc454ea9)
(k 8 13 0x24e8cc4488a7418ec334e221ef19186ef60a94888c72ecc347ddeb10b1678a54b4265fe7bc4556a9058c9488858932f3a4855ac49d92a3e0e6384cb059e2eca930426687bccd5304ee81ac5de9b10612f1112ec1938c177877bcc3fc453a3cc8b87b459871130552bf14a354ea3541deff1df3b4cc844b8839d54628c8b1b5aab10f2485494cb04ee0a951ac45291d4cb060607b9787f55c1c295164e932cf14527497a663207b23e8aa52741be8a3fa664e21cc32767b54bdc25d3a08ba5a8aa5296992be9d939270c14592f4b858992743d9467554bfe22a7))))
(br 140
(br 56
(br 83
(k 8 12 0x45c60c2c6a93b839dc42d0f6aa4c8287d2ce16bd127978a331c4cce4439ce7628c60c5c549a62ccce19d82518e70f4992f0c187c2c92a0e24d83175ebec2ce22778ef9d85dc1c26a4dd5e82476a2c18b826d830f09122d3b60bbe1620ab30875185b48927459742448d51885a45824709322e3a3d93b859cd9f0325a2ce2249d7a08b2ed67111667daf50e31cb3304fb4989330452a6259c45862f5110fb49b062ef7)
(k 8 12 0x8b9f6c713d3ed8e77b0ca91f631e0a8b99ea3083c5d8e678fb20ec1107918ef8baec355dec35288bbbc354c177b0c0d35ec1ddecf54a6c46e0a21ccf1826ac5e0645c0f75188b0dee4bcc317a63c8c9189ea4e2ec112625e7343b55f6186f730445df62f5177ba3d52050e77518bc0c9d8733ad3b9793b0e69da4e2efb51afc439464989321c976084388783bbccf222c70c37ba5c41d0e8599ea3468871f67ba4c639df0b1f67ba0ac333d2225c7797e479ec5f92ec30d541e0a3dc839ee611d62287082b55de445ee931254154142e06cf5490930c83a168886f424fb30cea0df33426a2351033de6661885c1cd57ddb477843b54c77d9ee48d091233550efb83cf54ab3))
(br 62
(br 96
(k 7 9 0x5ec2dde9b30c22c8781afc2f49dafdf6091a09aabf81913226bd22711117ab89188afdeeab1035f92583861cddee2470740d0b77acc26cbb8b8bd8593b216bd7d81743d9ce52cf09ba9c5c67a1e58d3b77c2e062af0306f21c93a9a5ebd0bb8ba5e61c45eea7)
(k 8 12 0x17a9f09f48acc5e9051f725308fb415228f0bb2ac779261cd7aa790840d9ebd2aca748a645e89d17a3daa662288b329c4f9569d2a4c213ebd29c23c75a7c7bc150a81882a3d7aab10a13e55a1492af64682acd23070b38384eafca77d8b3778b32fe06d509d5f855a3e2e061549228f09d4faec2453eb3838093a39ccf70f0a72ce1e44c3da9ca1a8ea8aec53ace0e9f16675afc2a54e4cb3e0649d631054d552eb24675a0c9ac4cbb2464b889aa4f6186a920a1527bafa7c48d0689aadd6bf07f5593e4a58657454b0cbeb320e25eb3157074784c53f5330c2a5662a6632f3da9def11))
(k 8 12 0x5da34888ab839469d19ea9244c108d09f13f1783a757625e8bc1c45e0ebd305460d57592f7bb0427e0e13f0728aa0a2ef788a45562accf54a3c7b9de1de9b60867c0cfb26e444c10eb4f9864b073dc839aa60bbd1a11ef71aa6091eef24a88b3d5213e851ee8b094d251b305eec30c78d98283bec818cf27e0f2510b8d842c960e60bbd22b311e6a8f788881a2c8f608a30bb074947db5459859a3def1146881a8c23a829edf647c1c7b99e8391f114e8558b68f0c3888a9c5d0b81b0522a7)))
(br 146
(br 62
(k 8 14 0x17aa70bb29c2f5d6ab8bc1c41d4e09f5597b0759c2c17b0755848c1d66f313a0fe69a3c5d5592d5382d90a91235662ac83a7c83982a75ebfc31cbf3bcff17659bcc5fb56761667fca63e3fe07090a5a9e8f558a7aac975989aa3c4daec52cc2a8acd3e45c57d770715183acc4bca7c3d821cd4f26aa8a7e0ea71325e8736092959b3c4f9aa2a582bf81883aacbb10f52cbb2a29783acc59b3c9997687afde613ebb099699073ad525eaac4f8c13ad52bf24e2ae1e42c7b67839cccbb838591bd82a7047c1d2222c8d0ba870ab49ceb0e6d3a8a528f548911564597681a1f4f1cd4e16b439e655d45294b8a1a1442c2c8d28e4b877998aed34facdff11)
(br 83
(k 7 12 0x1074245244550743e929daccee23467ac4959165da3c4888b49c43c3d6249d0f46ace2247459c457aff0ff3d893245822349122c48d059e08b498733dcbc4591a05ba8c7522cf12616c8b26d224689b22d63179881472f2ea1c49ac449a44859fe8d59c0c41dfe1fc439cc58ce67645c848632ccc1a4c3d264bc5891aa0c5e06217154c57afb)
(k 8 13 0x33c7f8fb11aff6091733c8399ef3222ff5ea3ca8a2a19f5142867c5c24e2efb3fcf348833e2f033ec67bfc84bcc8b9e67f91f44cfb3cd271546afc778f36783ccff5eb3d1e043d063eff12ef31e709084a2d1f0f6758871ee2a8f7fa0611f0f28c9779c457ea9103778f367879c1c45d2eff1de43dfec31e6c712731c51916ff88b3d1eb103790ea35e91119e638f311175bfd2e212f3206cf51d44639370f34bd1f0731d4642c1473b8886fa0bfc5190749d8e87bcd2f1546833e071d1f685a063cc43a8dff4120619f2731d0f7988f09dbad0e61a5dff114892342c43bfc33ca5c3e4e21e0ef30f64cd0e43d2709079a3cf6498819e67b21e8191525e8f9e6617f84d9d66183a1cbb1154907146ff0933fd0e67c0c7f9233fe3e20f719d8ff33e070904799ec743de611687a3c4790ea3146a2a1e977fc4562b3)))
(k 8 14 0x6ac5c2ccab13ebd918ab29e2f0720e3ed6641c25d363f93b0f55bcc839aa3bcb32aca979c241ecb63b9565493a13eb326e89aad0a1564f94f655e84d9de910839ee879fd22ab08fbbd769d2668792f1ecc33b8cf5eaa5e624c49b0c3dd26ab17653a75ab0511e5f881af53e30441d033dcf33f9a620e9f4da446786a98d7e9d55879a5c5f097244e275081b3c9f3dd224d24e6784bbce1e09f48935ef5b0f34684d9a69f0c34bbcc4f956f748cdd662fc67a6c7ba3c4b8ab479135f8571ed9ef304b90767accbf3a9c4818cf2fde625c8f7bb05522a49d13a549ec21d52c10de30ce230cab9387b156479fd3a25c8f41c4be767b468c33047b54bdd4f11))))))))
(br 130
(br 119
(br 86
(br 144
(br 103
(k 7 10 0x5243dcb421cf6a10ea4286550a6c859094947fcccf6215369711e434ea23cd219c92cb50a26e3e50b1c24e4a4950e6389313a870874e90b39a254f030a7958f61d51f24d36d3097d262e24d0350c8ba3e4aeb)
(br 92
(k 6 11 0xeb12e7589929c41d2f3cecb333dd24839f41ec81a2ceb25d7e4ed0312e9312681a2d4f430d33ad2681d551f)
(br 48
(k 7 10 0x19d1741c97a76525551d725a3897bae2e9f13f4587b41e1e14947c1dd6c30930ce7b87a062d685a06674593775afc225a61370708f26e1e7b10f3d98618cd2899690b4bc4ad0b39c3c3692f44b4d2655442ce69d9fe8981a9c79a0e30dd629286a3c8540cf6c7)
(k 8 12 0x45d030faeb10945e76759fe9712b4b9d6bf22e858734981ecd33b276934b839a2606a704c9ee5e26e1625c731ede6c70ce45d3e26c932254e1a48ba4d2ed3112818bf758264f72f1370b0f659bcd8e22e9f126a76992c21481928d3a4842c94818c38fd841666390e92b0a06a224c8185396e1a59116698c34290940d86521866912e930ca31cd27b0fa30d0a25d268f9453a3ac7b1263da2c3e93240d2f45d16bf1161a6569d88b4983da772d19c8b81a9c4ae1e4590775b0c29e5e25ca7348f61353e27c36cbd26d3448891022c89d34d2418e8561863cbd3b92d856369))))
(br 132
(k 7 12 0x2c41ec8facccf408970da9309734cc7adced1f588a525caba663f9ecc3266b312b85894cade6c70c79cb3d43550da10f5f98e7b063c2e5250e3a8facc44e5295a3ecf40d841ec63b3e0623e81d44e231c87a0663acc8190363b3d0212e49dc46796663c0d6325)
(k 8 12 0x4cc41e66810792cd3f9296254ca9184c350c3c4994e0a950a1e661672fa787b18f4f25e83ccc58a9e7613ba1c8d071171f126b10a9a9897a2cc2a161bdc4398e21c50d2f43accc733e6644d4321a16c8722e86b1538b113b3fd4f3f18eb314e63b3e4b031d634ceb33c69ace921b4969270d126b3b084facc9b1a69313317e59c5dee11ec72fc2162e92acdd64b13e3eae48b87d24a8ba3dd6cf408a731cc312eeb1867592530eae30c61967171870f1174586561bae92851169586d9d8a730cd3878c375a4d6230d6122e1ed86f71328b8b161bac9994948d868b92c8b84ecf6f73ad7e1bd8e19c438a921cf6f709f23cda54844d24ceeb61d4c8bb3d4339)))
(br 106
(br 92
(k 7 12 0x1174ed2d2464c53b06f428ef494b62eeb4848f84516481988990ee912668ba06429b0911ee7d3987d4b9162662661e7b2424849a2427d94a5d42bf1070df171a6874d84a4fa7f0b14a6428b508a143d0307f83a2eeb4f88143c42e524b62eeb102134ff429293ec852eb31294c61e247290b12864749117a4cc5ee07b3f8692767d4bcfc1fe7b9f8509ee668b10e49b4e42a7)
(k 8 14 0x29cec999eceb22c459d6971073e9d681a6c1dc3acfa9f24d36b510f2628cbad1e4f87d4d8879071edee11930a52418ee9f0612e93a8775a8552c312e21da60f6b17b88bb4c4ee2e45c9ca633b86bdd0f3b81874998a243892216c77262b544c365a26248e42d31628686f0ce69ac6630f25e87a464ee1af74983ea2c971870f1160ef3141c99a1e919ed86f750a9c2667e8781bd2630d173bcc5ee119819490c345cef317ba2461a664c61e4c4a4c8dee7b2468ba1e22e7790a5d42bf086a33214c4fa25ca73886994f314484591e4999424e6271548d323f0f13e4988bcee32eb232929254fc0d62044c5dd63ea5c29e7e8187319e1e22e45a1dd64b0c3096cc539544cf1775d4d42b3))
(br 121
(br 132
(k 7 11 0xc73baa45d98eb11313d84ecf6c75496a599622fcb30ee2ccb149b1ce32512e4e58e4cc95893abb1c7f9490b19f2b90957484bb19ec743c85a1e7f98a84679574b89724d8e31e5626c55cb142a5c63a4c99a1e2646763a865224c338bb3da845952e2ca9799a144b95b3da6642b9)
(k 8 11 0x2fc1f4890589de7ea16193759a2c3e899509335c89fc9427f655aae56614292ac42c666b9086bfd125cad59e97152589662c6621ec3da3cb507b9dac424cfab3868215162156a972669d0f6995c84b972990d29788b58cccc350b1c8f89d3b85b1dc8392f254c4fa1624ecccc320e3b92f25448b52644587b4eccd7225f5d08941e5e58883a6e276b6ff3dccc639073bb0d42bb17230e1a102bb09353d12b32c64a30ca909192986b32c44cae4998bf2ed3219d86a194850afcbb2e45cad410e479a542c31765f9474d89d2c4fa598bb2c6b344c96422ecb3176599bc5f9769907b5f8b15d9dc9984e9ed32b908942b0e630f))
(br 131
(br 80
(k 8 11 0x1ecb310b53a5c8588561b1c58d334f897a649693b337f831a5e2e1069b984368ba20d0a7761aec5d84b49d3da9e461766961c3c485193e8971fc90a5a8527290aa2678b81850a9f0c27b119475fe12f5119d3e99097318974fc5d76639290c2ad8bb3bc8456e3a25a85266520ef2f11e438ef5b90d244fd2197cc419ca98ef519c8711549d998294de8f9fc6586eb07b5989f5d8bb25e476761cd3b919ed4e14e3da5f1d48c0f70d97ca42eceb97cc455cf65d83bcdd3f10f3375c6586f7)
(br 94
(k 6 9 0x9b29c5992d266d34e536810b338a1a27cb3435125c875c949fa1a7d166b9949338ca4422e7f4d85954e7b07f4d8795da7e1e22e16ac785a6c2967d5da7dd731)
(k 8 14 0x16223c38acea3193dc274a52a4b1478589ec5a8c75898627cc35da3c2a467266429b868c329c9b388a730c494a73d986bb448a72ec22e9b388eb26d33315c84faec29512c30a7589860a79cc34b98ebde767714a2d51e14b47c84488a3a9685c96430d0f613aa717627d6a2d5868f3bcc4fa3acbb0de67ad475b0c5296629cc3277255d9ed1226ca907b1a64ab3048b0d0b86a9c5a8b5216a730cef3138885acc98a9c9b2429889f3e84ec854e7b5ccb423c47c856a23d6223d212427d5d838ce46196238d252159896acc4f89f5d89f2456627d627d09f09f75d4ccf598b11ec8b9213e9329f5d8759769f13e7761a266231cb504ea3dd6c308f588c37b89f0ee4fb0e42bb0e258a76091272b1a4baea6b38c85d92d11775a76859bc8759a5c90966264b598a6d7285)))
(br 146
(br 71
(k 8 11 0x16a5994e8916a7111227c3793e3d9f52238cc45891f1845496a8119e5d93b63ac4fa294b318ea9186b512e4ed8eb138c24448c38984faf549948b32ed02224619c6c2176849a5620fe9b22ebb08561d2c639767798c3c4b91f67a76152276c7589ec3d962cf0bb58accca1fe9d9ec972ccfa0eec308b67ac449a9c51e66a58d39dacc878f658d2f45c4e8ce69ced3e14f7334c977f9171dd86bb44c840e2935489f13e49b3c87a2ec331d6a3fcc322e31cf661a74879574ee2e9f5d84e5514b6a69dc5d66eb)
(k 7 10 0x48431ceb548675d8eb4841ecc75493b315f831e16878c716d0f81cc424d033dc854e7d10f6187594b571527b2f58e212a55f89307798c3c5461618f513dc0d4e71272186932f45f87fcdd7653c0ea214c7f17619cd35eda44e5695ebac5f97642d4e2ec398cea7b4c0e6213f3bb0c4b8ce4e986a707f8f66729e5e6182754e9bc0c854faee4289))
(k 8 13 0x1552e45d97f0d1761ed8e5387d5aea208bb5afcb53b8bf10b44c339ed4e7d1765f86734d4e89b498117e69da573311865d9724e61a2448f8fb511865da863231ca701dcb6a72d51231d42c307bbc8a7618a723ca89be2ebb98bdc0e28fb08c71865f9dea22a45497a7d1765aa26625845f89ca4c7b6393f315c89306116c674c433ce526bd0eec30f62a29ca928915d9498516bf22e27c8f7b8ff1ec6144c3dcb236a271945ccebb50bac3b85f9763acef190ee40d4e5dcc4fa34c3b9a6b520647d03b5a2e53aed1218e7593f0c3369dd16bf08b986891ecb5a2eeb3396b9faed4240cbb17669a2431d3a31c99afe7e699ec0ee50a2d7e1647d126a163bad7321))))))
(br 121
(br 99
(br 133
(k 7 10 0x24c42926b312e5454a42566126b33ec942fc49ace430d24221292a5c8b9692524b2125b3142ab43ee4224284a8c908bf84a5e764c43ee422641ed32bf98a8d7a49487a7f291559fc245fa4b212428793f84cc526b913743c98c545cc853227f310732e67f217d897a2d860771cc691fe7f2b0931fe7e51e1f31161266529686598cde12a1)
(k 8 13 0x5e8e3251f69b8fb2ee0e4865ea124a1318aa867e44483c56920f6265f73726250cbc4e93250c1e42ad07d8c3234ed5a5c84c53ab920e89a1ead20e87a26a1a989f91187ab4456b645513293074791387a85864853110a2065a4dd073de22ad115a79ee53e5ea13f85464aa52d44c532b913b88ab4929ee8aa1f5317286a632f096a3d4a5688f43d2f50b0ce3350ee5e893111479844b90f498452126547ac40f68f58858cb4ee19e3da3d7a7d9288f0309ec14d1eb1929f661994908899dcbd989f498a2224c88a3d627186892c8454e9f3130c909a44c90e15184a1f253d8d21fd871156830ccc9b8cf8983fd4e630908d8bbcfe2b4934bec43b0d42a9))
(br 84
(k 8 14 0x21261cc4588c389c34388fa61911525672512d4fe1e5989faad4624ab30718f844536711f4a187b0d2f0727e1169fc861a2727b1f645d25425249d61851c94972930f59bfc4c5111c61a116870f60c34f26309369fd4221e4469f310a7c44fe5ad240fe87c266222cb5869c56611138c3421aa4c450ead23e167498791f43d2ea161bdc8785ea6c8da1eb30c252562719291b087a36651f64a89a6c46c7d92acc12f118d9c61a0ba8b02ec85334592e42547371498a9c51350828496c1cfe9b23c5967e932364261e4ad468716a8487192a5d5acf26644c71879ee2431b43c88a5c444c27192892a5c2ca8c44d2555c3c4964288c6c4c48dc4506f786887a1c4963e9708725e426911b4390925687c952e1edef115687b0aa872668488725d873722a30e927108f879464fcc34bc4d42bf)
(br 94
(k 7 12 0x7f04d9312d4feab87946264a126d770702234f544fea12e55608b889fd66f712526f3542d4642e360feab12555cd49294f98c2e1e5250d2e5eebf25e8593a1fc8b508929c442d3745a854610799a8c1f6622a62e4ee9d92c3c2bc6c2668dcdcae8b4db3c50931389723ec4dc96422cc25e67a495b5261a16667c864a9b8d8b921a5cc45eed7)
(br 89
(k 8 13 0x8aa5c3fb5c4dd2f9aa16cf14709b90cdd9e21292c85ae26ecf2fc485f7071215aa12d75188697209b0d285861370792c846b9ff094bcfc4951e2d5253f8a17f884a94a15faec51a161374713642c92a929b51cdd9e4dc9fc9492d249f8b597cd44592f0b6bc6c11eab3386b2122c586ab4b836a933741cfe444bb11138942ab4bca79092850e7b1424bb0e6a2c7251463f93784b3c92a125890d52486885a4d4d1128586974d8c3494cf2624864a9785c3c424adb0d424c488c3423e976196b491168496a25d8735388c31224c4e30d0e221331a9ab445895d4e12a10c3568ad30e9286c44fef7)
(k 7 10 0x14225d6a26d72cf1093ec9fc955a42d72d7156285767b8e2156a1156f70f798cbe6a41c87a364b562cf236d74d85f99e9709767c6e160715192e26d62cf236d7047e22c33f8ab38bdd162fccf15625d766b99e9b1ae6797f0b1432847f5597625c92aecb14dc3c5287155976294a161bdcef0d)))))
(br 123
(br 140
(br 136
(br 71
(k 7 10 0x48c7f9d72f0ab8692f5e9231d72f6386d23691a5eeb4fa6455a462a4bd14975ace5efb07b25eeb6392f5983ad52834f8b315287166eb55ccc21e6607bbb8a94faf46bb1e461539ccc65e7fa9cad8b32f858b1c545f6b309159848acc6d439feab388fb3fd4e0b163934544a9588b15592f599c5d717)
(k 8 12 0x75cbd66871d6ab0a94392e48b0c5597a0eb50a1c5ca4d8e2c463cbc4bd573316226aa4a1e5efb59837aec75aac7592eb92a6bf099d46a697811d0f2f3fd62b38b8759f475a845f8bd3e8a120c4d75ccc3acbe2fc9b174f8bf0248c33550a7c5289f75b1caea6a19692b361a143ad267f8b92ec55c7c5dbfc4b9d62accebf2b8bb29c5d8aeae5d6c79785ca2d1b1ae7faac50891d146d244fabb22e45d425cbad3e47cc73fc26a7c435164f952bf1522ed3e63a9d869909f55848d3e35ceb979feab2ec7f952c35084898e99cbcff5991b17a63c8c1353e2cd8675ccd7e27299cc4618a4aa6bd91d1497bfd4e7b))
(k 8 13 0x2a45cb1c850ee639221aec7226a349262176c7a8c7c0fb539c6a2bd1163ac3ad567f4f8544e6a72ed7a30c5ca2c61aec5ca92eb63a840b331cf658a3e46184b917a2f4a15489a8b9aea853228450cd4588c34942c8d3e16a5ca7cc72cc126b963966eb9791f13ea105fd25663acb363a15871b07d4d53e1869127247ac4598a955825e7eb3619c430cb107596a8f559867159a16920fb59a1c5da7c4f838ccd0e13eb56baac2cd0a38b0e3e1d6a90872e5f653accc71765c8ab3ae6653a7c29d5225ca759883638eb17675a153ec35081567f43a84998ab7da457b07))
(br 105
(k 8 14 0x1352a413eb188acc839aa45e22a708f29d768384b96a27d761dd4f176aa24598b33d87d23ca71c5562ac071458fb2f599ec11659cbd4e2cdf60b397a1d3b07159bfe668f888b5098a7d62891074c47d1c48948939044cbd264ed173bcc562a76ac34b08819890312eb32f6220a7a4aacbd83897292216624c6228b40daab9088a63494c8ab24d4e0e2266925c9fc8f409494c5110a1cc4a1ac69288a5c49a9c2acff8884c65ea749c34a49724bcab53c0d160f71124c98a9d521fc40a228f2221ff1155a5d66212b158484ac31f0b124e730d08fccc59c5d024cd1758d2445c53cbe060fab54242f94f174985aab64d11e47eae97a0c4989a40d1f848eb8b97c5586d49a9ea73108ba493540c3acbe53c5e6245c9d8d33386c453ead)
(br 84
(br 86
(k 7 11 0x4245f98f4909f818814987112661a4d44107559c8c348c61a0e5245c4190ec3a4a8414e63cbcf6276a9a9d3e1668713e43b0c4388761bed42109a9d0d2f0ca3ecda27e7f38b0c36a9d27310979ec53a4c9f0f294b0e6a17c45a9e2e18f2f2fc53a7e061c4539273125298d961a07b999d68b13e3dafc4fa2e4cb1c4ed3e41916498a8cccc73da9c458fe1c50e21c41a7c8b3c8499435194b0e9311)
(k 8 14 0x7741c3b88f11ea78ba07110fba49150cb2917efb049957151edf675a3c8a93a20ca7948a747cc6221ecc71313e87f11e1c4ff317daac9893e277494c4f6a727e538611953138b0e0e2663fd244fdf68bcc48bbac0cb3f98829cca913ae92c36aa84508a71f4839c5620bd3d95629d4307059538c329d42d5948618f649a06a71430714261897ac497a4ca153b566210629f07539649c90794a843a9622665398e47ac4755a66a1334798eb19c9c40f6a72ac99b0e0e1c447995674915617eab999f623c23d62718b8bf4bd8610e49986fb25e7b53cc6230d))
(br 63
(br 168
(k 7 12 0xa70fb59c1cd503ee6303026d6d6d29e6317558538439d7497dace0e14975c5c8bafdaa40c839d69f1d63dafc8f93e919d63daf4558653d83dbed0ab388a844983da9c97916ab8189325efb5989963933424559d7170ab8191741d2f5998efb5088bafc81a2eab08b9353e47b1c8eaaa31d0345e62fb4085393e4bd570331cc227c8f9239bb1c4bd6703061c7cd74f9231ed073ad8e22cc359d2622ad)
(br 154
(k 8 11 0x28428557310e229c7dacc1dcfb9caad4227cb30fa38942ab166fb98c1c15645d3f152cc45e1331508ab1568f061509ec5f89f559869986c4448cab27d2f10f48cfb9cd850213f394245598e4f984fb509071268195b8bcbc8f850cbe2a51497c569e84d4c839233d9862ccc329e5efb9884565eab05b3d97e1ec75cbd56435868b20e8b91597986b308b11e7b3ae5e61b1c3c8b21b4598a86d1e49b94e5994875ccc9dc2517268a530a7e22ad)
(k 8 12 0x1668bab4388b330c6aa9e530d1aa272a4acc4253e59a055a1666190753ca61b611073554e45cd55f89ca12ad59a848484bc9f45d5b0308b56c354e24c7b45c142638bb557e12625684a4ea6ad598d52b496893a4acc1c55a29dab0d61cc429c53a928b568a727d7205925e6d3da9c49afe060f6a125e8bab4b90851ed4222cc356d25664bc9f266539ecb95e8c317a4f91622c9f276bd3d986a71163dace1b11)))
(br 56
(k 8 13 0x46c2156711043a9cc3598c363c1c43e568f88f9862fdf6b3186c788847e228b116c707b4bd165a89361ace92ad18622d03558819271718e53d4c619666b94efb56861b1e0e22ebf116ab07b56b1c55853aac7da2a53a4e5e3daccc30a78184394f2f23d6663ac623310a74993283897a9c2865eb32ac44b0c2953f56a0eb19c831c8b97a9cb323e21c8b97aac30b0c29d0e498b34586f47d2e2ccc747ac6230d139588369ee0611f172064343d9e48f88cbc86bfd1641c22e5e3dc457a1a44c516d50a12b5313fd1649c0c1ee22bd5f85fa84ad111539170d6190d2e44389761c1c116935f9494392ead12f3fc42afea21ecc348893292871fe49a5d5a18c8724d7211eb11272f1ec45e1e9797ec39887fa1c971628f86c456743)
(k 7 10 0x16645d0f53c44588c329c99a7c589568f8393217ea514e9913a2ac99a2ea752a3c2751e4c9f6230d0bb29cc3309f6156993ecc318f5b13e63a0c3698e8790f0da8f9c8ab4ca9e0e0db1506b9350ab309f31e770706d478611b4f70d18684cc622a1))))))
(br 117
(br 140
(br 99
(k 8 12 0x45c3d849d46af3f09391a760e3514862e8f1220e293a8a421515496a7126290ae45f83fa7c6f5d92157572a14ccbc3898616a619621c65e8f498fb0e2c32162e53e61a6542284bf0b93d93e858b32858611e50b0d0b11f3b58cfc2d69223cbf2c4b530837ccd732f42c6c6185ca935d8d94918618552588b12a4ca8f2cc2646fa4a86662e4a111622d622e53a8508b58826ccd3a4e45cce289ccea28f8bc44274a13f89fac428511589bd1e12250acc9b8584ce9211f3388cbcf6106a10ee42a2220d42294a11499cac4e28f618832e42ecabac4fa851334789d5cc44379154c986132bb30eb616317899065ca853f07)
(br 139
(k 8 14 0x15f37acc50a7e4e8273114eea25b458d267e7159a3c3544ee730713b34e724ec58cdea2a3598b914683a7688acc9088b9ca852e2433b0abc9517390c32acee4296250cfd1eff097ae44e65e9faad16052943394ee0e2769ba85aa285467f0aaac4ce908509224499ea32f1473f59b5c54845ac6222228f206891524dd16a151b3c908b9172a1978a113b488ab4ee4325478912c4a92cc58a244e92544ae5461324ec8455d4958a1490c0c588ab268b189972a16a8a89628f12213a44c8437a46927705d9868948a4252562852669d89c9aa4cd4455cce924cc55cfe265ca860e266a29843e9462850a47ac45ca74274998c64da44a9478991225491358a3cfa0ce479344cd1f1350d46229f)
(k 8 12 0x11107128692154b32728daa2a988a1c444a12a8458fb112844fcc23a93a7754d5c46d2f508a15496642e073704fe4aa9ab9464d43baa62281b3c51861cbd422c4a144461a4b214f848471479dd1110e61a85522764966ea3152588979d88725d3750b55115992b3540ef3fab854afcb39bc9606ff0b99782e5332f13b3ead44ee7f254f85453e6acfe0628d3f4bd66d70698772867eab47861a8410b3358a233524a54e66618a9ccca493f41b0d43214f88d8772e5259fced1115113338b4e5e23c1fea32f07147cfd56089a8a769fbedfe494b54f84b93e8523c23ea27161d256707)))
(br 146
(br 136
(k 8 13 0x2ce0f331f62948b98e83ab5672f21e2ccbd545fe43dae116bf2ac7f9aeb31515f99e6baf4e34309f4c84fafd3a18e6793e9d5c84598463a749794f8bd448b8c721e9f4e90745ea26356831cb35283db1d5a2957b5138cd4a882465eb316619c7f15a6155a7e0e45c8ba7ca5a472f6384fc5d232432f6b89f08b5e98f2f45d9e1296baf435e5eb31665689126a79948bd2b4c29f87a6c2e46bab62e485351fe51e1e242a89f62e6bab53e136cf156d71ae9f5e80fa8797c1d170972932f8389f24297a3a2eff28610a48b5c9fa989fa3c3d66d309f43ccf2fcf63fd0f15155c1d17478610bf31e5e8b89f13f2f83d443fd2e5262e8389f21c83a5e7b63a755a2fcc711e10d7e7f99e33c59cbd8e2fccf25ec781d44e2a9)
(br 144
(k 8 13 0x9b09f47acc45d1e4292681aac8190355a6454532bd1514c91ea90bf35d565da74639a631cd741e1627c35d17033081a49f5e8f73534c2fcc735d3283c2d3ab910235ccf818814984d946544fe810c385a149a41c54b3cbf10345b5c8ba0e18c9b1fcd36ba7c27e06c730831e1669cb44fa6a85a1422e9f67869a7dae930655fa1e2fe6e8b84f9fc9b6b89f25e7b63c0d3aad11e378bb4b9a62b4b330cbb1a68f16697878a32cc5997ad37f845d3ead679031862cc77979fc2668f0b5f89f034d1f2f27cc342e5ab32f60e89)
(k 8 14 0x5e8b320ebd488bd20e5f99e4fcd459c2d02891665594611eab0ab28d72d73d93e35cc72cd031aebd4d8c717e6bc0c6797e26daebd2ce1621619e854d946b9b882e58e31cd78190731ccf35d7a9b1535e93781c2c1aeb95eb4ca948ca42cd2627d7a17e6ba660641d172cd0317ebd4486b99e9356859c1c30cab479af170d78b8a52b58f2d0b36b8b363a4c5f9ae3fd46bd38d442160e12f3bd5e1e42ca4c3c85b5c559869a87124455b4e93075986193f3513ed309b34d3e34e930f08969ce42d4e20ad38d2527510b227d3633e162cc44a7da72d8b8ad2e22e496ab5022b6929b2af3525b0b63871038ab59e63a4d5245c27572c721e27e7ebf35c25e9b6393542ca94fc1c5f99ea35e8a91471710b9bafc548498a94fab62ecf17e42d7221c7b0338cb5197a7d5ac70a89c5462a3170a33db3c9f2a30b56b5e0731)))
(br 152
(br 131
(k 8 15 0x4bb4c3f8de47a8c478febb0772f8fe544b147aac478ee50aa4508a1a98ee1bc8715610a6a9fcde43a843f91e5aab454b0e922d4c312d34c793fc5c3796ad712d8b837c5cc3a4a3ce21bcb50b55587d2be699be2e975cacc2849d558a11c536bd16a1fc549362b63a5898e2e1425ca5c9b13699136b58590b2a586c71112a27d2262e4ccb521654b0d06264c316a6184ea2a9988ab43f9518b82aa6c3fd453261a86921ae2c49d55c5e262f4889f4a1cccb521626c7fafc5d729f)
(br 106
(k 6 10 0x549a69f03b91588a6ca915a1dd12d34fc5c4f9661570b1371c448a2ab6897956a3495094988a6e2ed7)
(br 136
(k 7 11 0x4d44eaa44d53261b1c819524f90331ca95883398e8b17a2a606fb97b3c4e5034c8c740df6d7056aa45ea072f27d322cca961c3c2c49f5c89f18e4fa746187f4f9e55a1461651f5f0ea56cb98a8c74ecbc45ac41e48f588998aa7d361134eab458a3d522926bcbc22d9eb10791631356a7da717)
(k 8 14 0x4489b5087f26d731710b5093e2e47142e061fd7a1dd52bf034e428b27d7227c50a6d7ad717a17ebd1dd521dc1dd7a9b42d4226c9f93a484bd45c2d72c716a42c10b8197ab90ee4850385a865e993ed7e42cb56785097281bedae2c41ae9b8e96285a846b93eb913e8192633d4235d732f8ba8c859522d4c3878a96789f2cdae48c91a27512a49fc2d8e5249688f28c51d4692aba6ca925b0b040a4dae13649a059e2048544d3ed38b840d325a9870f15281b3c5a9f642ccf04d5aa7e06d7a1861a7c26cd355d9e13469c4d3f171174da16c709b9fc712a57e678fb6b8c36389b2ac4fc4e2ea122e22e9f2a59e45c8b6ba4c0feab8b845cce711fc9f2a59e1f6875f885a64b563c0e5ead))))
(br 92
(k 8 14 0x1352f47d91b48e869a8cf35da631d1741cfb50cd34891522b435086bcd46bb4c8b042b4e2e6bacc459358ba7c56b1d634917a42d8e4d427e36b3132bd44845a7c83a16c758d846b90b638bf35d4631e366a842cd5492f49a9421f4995ea7c85b1e0f291ae6984ca6667d0c1ed8e2b59e9b9b856b3c9a9a6d726ac77d83eacc2f55645d66d726a85b1c07f3eaf69e25f33a484caf6da9f83c845e96633d1625c4fb5c1f490a653f073f8256b159c5cbf0b34993245d2f45b5c5893a4c889cbd26c715a2c52e1ed3acf0f244c3f93b073ea7e6a0f245c9983a7ccf117838cf7db1d36037d2666ff12f4591759b5c5eb3da711)
(br 86
(k 8 13 0x45cada27351178588b30d1754a844d4d39593721f2b5992342c4de46fb4ac9aa171363d843edae41c83a0c54cdd420bf9bcbc679af43818d3097d469e618c733d373718e33cc726e6efbb0c842fe069098e1af358983ed9e1fd8e13e616bcd657110a919e6bb4d6a31cd74584f8d75199f351aed30d34f98e23d9e6bd462e0cf8b9ac61b1c22ea25458ed716a3fd518b986b3388518636793635ccf27da71730d620c7458c78b9fc117518ba6c61aa5424bc4c89f30c1c9998743033916d731d3233e664bc18543075b62e9b09d8b8bf4598645d0731cc2a934e4241c4bd074fb1c41d3e4bd8e31c9f6ba647f9ae8b04b91eb331d522272f4d88f33cc72cc45b5c4ca364593a43cab309132acf29f9a8cf1669f116214794fb5da71718e27cc710ea983b0e2349)
(k 8 13 0x206993551b2365450b30d8f07117099639138bc2cda0c72468bb5d362fc3fb1e16990cf8590b8ba8d7a31d0745d533909b42cc7132bd0c35489f30e168383831e5e9941c3fd66d5097a2dae6399e9b2a66f211514e57e618d733c5191545afd7a22cc3599070bd9c897afe429920f3317e81bec04da9ce62e12363cbd321feb36a897afc6aaccc77d89f0994faecc710e3edaa0ca8738ace0f513f82f532d7021c9f5ecbd32c723645b3c97a366a823e6627e5f1189c5c04d88cbd7a6385ec459efb1561566117a994f837acc9f0feab1539cd7e2f074d87f88b6785d1957e31d1f110bf7d9112a3394be2ea30ab27e2e31df661c1c7fb555349))))))
(br 127
(br 105
(br 86
(k 7 10 0x12eb325a8190d1af03b0a04598b36b92e40c868ab4ee2f394253eb10979989708ad25569f24a8b8b84f9af25818479254b89745cb61b11089518a322dae28eb31345487dc1d666947841855c5e931f09db5cf644c953e41d254ec4ee4b110751f55645c7d2f21)
(k 8 13 0x26642ab1115e83ba7ca941c54a5e428f047aa622243614889f58acc11eab5e84893455a12246075111622c875192eb1599c45893912243d634959a0611eb327d7a08faed3e990bb4f9668f08b588fb4ed66a390a245997a84848acc2cd22495528f11e59a3e2657a7d02cc9f9dc951e1769f4c8b113b92acd46899089f35d1113e59b56071916612238acc38a5e0e242b51621d49cac4e2b32420ee40ce5215a883a4b2108b96a773958a25462c44bacdaa2f4112812969d9c6732d2671105ad844cd7b398389d0b23eaa6222d5aa24441d769d13e4b8b383a264b2147c3417b072655635c448fb83917170fb83af445a764cd3b7d88b4edaeb35188fa87112043551721099a4258aae0e51899ac481445216aacd2eb9))
(br 140
(k 8 13 0x157112bd0a155986992922cd42d5045d5d0a23e761493b87b50cfe0e2cc6193f53a84b96aa5c459665e89f2f45e9172f4c85090a9f13f4f93abd8384fa142153e9d6aaec25f5747d165496652d9e16b4b3ee0e1dcbd2142ccb1a489f9da2429d16a1077215124bcd5509fca4829d62772f4ca50aa67ea30ee508488a3355433f598bb41c2a32f13f53ce5424fce2a35e8bb0aaa9e5e7da8c97861a84bd9fc1c30c8b50b56431504b967219d82a676aba429711f90aedaa2571f0b154a433b28547090ab13e3dcdd3fa8a42143a8a24a89aea50b1a1b3ca1a6e9085dcdea2b31662cd4e1c4b16bcfd4635cbf29c45acc2c656cf08bae8b392851d4545539ee22224b52c45aa7c2a2894faec284369475144afc1127b4f8b12848951acdab03)
(br 84
(k 8 12 0xcf103459ec30d2f0712b2ae2e2cc2e87b32a72cf459157d82aa1c7b53a8c45890a5d86d50618c269908819e425e66878a781a744ce2a2ce068b88847d668b30d42ad2222c5511de7e2cc59cfc2ad1e970d2ad9088f2cd212424ae23090fa5985b2ccab47ac61e286a714656b3c29d1614ab11f4ad43ace072503ecb5622c4a1948992b422d6622d9e53c46061171135507045ab6925f16625d7f251461664a19459285aa4fe0ea7222838a71468b1168f3291150db6430d)
(br 63
(k 8 12 0x2f50d11256972814a50312d24b035689f5cc2452566868ad8182ce06d516681ab61361030ab60609945e9245ca786c3e7220635d3e1ed5359ab612a116613e5e9671517a59ce542029d3b0fa4a7ca486d5261eb3166167252c929368b327c9d0ab2393e8ba4c0d5a1498a99e8b13908b3cc56929f292b3156599154faf57233cb3166a786c4422f395191713321839aa07159c1d11354246ab0cebb4c899838bb2ce2222dab2122222dab03a484fd33598bd146b30bd27cce45aed132102666e5294628d4e895d956354a359c0e4b51)
(k 7 11 0xb92b516172a35e93359d242c5560eeb1868569461cca39fd2429cd75885b55cb56628d7a524aec9429d256bcb497af6230f0266d54b946b909743d629fc9567090a8962a313245a9e4a0a54387b48accab13248a9c439ae53aa20ee850da8784a8c6b94e338b329cbf1b8a7318a73ca2e2303)))))
(br 99
(k 8 15 0x8ac5c8c9193893b5c86f0df3f50c2c909154867619e832464fe175b0cfabcdd42ad1868593f216619631f5984297a9dcfcf61368fab59e4fc9090b298c33fc7e120b1598b1546631733e07250bf3d96247c672a4bf23c56952692c457d4f3f91e5f9ee462cc928b159a630311e116ad23ea7158b87f45c8a898aa6131f6182928f549a447ac42a6568189b15aa99b9ed9f111350fe47a63514fc8c8fe6f8b84dd3d1f0fa5691950cfd8608f26d43512325494e4651d1ed369d6784db3d1f0214be284fe9b5c94f3f859214c42ba3a6798623c8e9fc3fb3cc31223fc2e62a109b6789fcc616b90912f4a19f99e24447a8587198ac1c1772c6325ecfc4657a8f2fcf648551474b18b8b92b4a12c41ecb147c642227b2c51ea923a232bd3da6d9e27f19444464de293354651ea11358cc7d871b)
(br 103
(k 8 12 0x4497250c848f94309032942a926e424bc58a5ea394e8f15221ce25c909539ee2208750ab497c4454d5215a50d447959c1cff33242054af53623eb3112bd47c860e26c4daf44264a86acc5e966b98888ba4c4453629d26a909b88acd5ad30ad4993623c388f68ea4c2328f1c4e6a71112e4a739a6d7a15a9326c16319434e22c64a8f0569ccd25884851e498cf3f3da9d520f69b1478caf4a497226e1a8cc4428632284935499c29d1e2f485438850915e9ed36d35989aae51914f0d06bc645e9430d38890af64a222464e2bd1aea153a3c38843ae5368545c6c2c455e5f25284588d397ae429c21cd7ab9232b0546328753cce8e0fe54d3c45ae419e9eb30e654a9e5e7b8887f2628ea4c5592f17239d3d26670fe36b5c1b4e24bcfe54a1c485099a92f6988754a9d5b03)
(br 107
(k 7 11 0x4dc6c51b4c26e5e2c4ad69a370d0d544418e231b8b869a3688c5d0b093ab9368d89369885284d310a50aac939fcbe428b25e223156992f0a4a4b3f47a2e1ee5e9b14a8cafe36bd29e5f834d3f2946d569fc4ea7ebf51d262b42955a6aa6c4fc7f4c88b1fd5a6aafc49a8e2f03)
(br 95
(k 8 13 0x12140cd546c51a42819036a8c38dd248197ab92128188990c943b8930be7b4587f2748b999761fd0b142a915222d3224b3b519dc5dd3b51a9e7e46453a9e6190ea98d8a91b48912554931389dc3f926a707f59a4255c494a756d46628781cbc4bd3242d5a23c995d844d5c4ee5f3f2730b51852542d51aabb10b6aa8e2a23b31071226a29095a475472526a92a631107f2a66215ab3224264ad3f873224e331a8cbc92a32d58193549461aa63717)
(k 8 12 0x10e4fd56a317a59aec619172ad4648c8ca4b172acc35dc842f448d36548e28cd256661c6c4947159b4c47a5e5d88b1269da8e7e4ec93445a64bc9d25f5111ebb15a42c9326c37ced473f2ae24e7e4c95ad390838952a12f45097b2111e86c463623b3b1624c86d56cfc15aa5888ad11217a894c95b5198cbe062ec61a773f34c4492224676888a32449d9fd42b31199da2250aa44fd4628c4dcfe428daf60ea7))))))))))
(br 132
(br 119
(br 121
(br 80
(k 8 15 0x17e5d9667f242c110f4847fb2cc41863dd353a2fcc32ecc7948bf2ec1ee0eb324ec1b2a544cc7f31eaa98a944ad2e639765985dc5d2bad8bf2cc3daec1668399e724cb1c2b4858b646d133dafcb34b9412667b5d8a0c4d1b18639cad8f5b18e45c3dc9d664ad7e41d767f08b6196646d7e2364ce4e7b5db06aa46cbb22695a36c71767f14b3fa1eab8734eb066335236908bb9483daec2ee1e8b9fc4b9163f91b3db045057654c5db9d413f9531fd41609566a0c360cd4176c1968258eec190d942ccbb248bb3d83daed3212e3f8f6bf30c3b8febb60ca52a1633112e3fcb4588f622cc761ca54b0d)
(br 115
(k 8 12 0x26c4352ead11b4995b2b73507d1ae7ab54bae45887f5281fd370f868a52d52a2aa9ea4a869fc52a7e08f5560a2d5ac302554a738dafc2d4b19293b46e1a2957e4fc4f52eb50739ea952a0f69316a9aa5d7219e25e36830a5256361c65a9a91b8688112e71929ec1fc959f92e52a2d5ac71310b54b8589dc7f8394b0d4d88d9c54107b83933211163d94ac110225c7b90c944b94a1c52183c352a11b49d215a8714e4b59aa5d72bb)
(br 150
(k 8 12 0xa917e478bf2ecc71fe62a516583acc13abb2ce4211ab32ca3d8eaa9989f43d9651d5521413e8e2970e29b5a81667b639767152c341ee423881a67a26a5d6a1c4b518ea5618a55f87b12eb50eea55d85d95320e7b87a4a60d53565419ea049b93d2093d2976583c844ee7a71598bf21abb0b61fc7b21e6f86acd829507b8794142d2e1534da165064e7f28285a2c1d56a9759830541939fc42cb25550d60a5d9e1cc8ba4e7f0b68b618591d46788f22d66811c49e8ea4e9a58ead)
(k 8 14 0x10b30c4b97e25d66b9173310b9305362b5860d63da5d7e1fc9759cf45f99e31ccf2cd720c7adae66212eb912746d7256b3c46d5a52afc19c9787a4e18f7b2d4958dace7a17f0f28215b419ac6e1a11b9aa42b907152afc24b7b9386725c8697238d06360e298a1a6d87acc9281ee4ab13e859c852a43459c94e2484952724c8e3355cb1eca930f612f0b1ed0231c63a055a30d821574b9762749963ae6622ecb30974296a0b54baec1ecb349b1eb6b917e1862cd6b273f85918290afc5aacd2e08e39a3c90a5d8ead0c32b4bb2ccb53885aa5c8d87193ace8216a9712eb3908bb2cd82959e84ccb54bac424cfe4bab43fb0c4bafc4bacc90a625889b16a971fce212e59a05214aaec5494a166589c5263f9214ab1e4a2fc5f8cf33c6c294d2294f655cff41d66069abc6d9e9720ebb058c6ebe0698dad495a0b1e1b3b))))
(br 96
(br 115
(k 8 13 0x232a7294534e69512a5285b2267b22e94899b0cea8baaab422d4e2940e6752c4faa78c8a72752a0feaba675522e8d88b46d7e5d81ee66ab9ce329d07f43d5798ca54245c9caaf272731b56cd4618a9266aba957e11ea511b4594a46d1e6508b8d9212ca9a96443d1b5496590a6b633a9f54e11622d52c31168d94abf0973a8f625c7f52aec83a1622c9da9a9a9ce36a74a8d321e1d4959484e6668b8b8459d4a5255358da9c2268b8878dd5516bf0fe49d5726a8bccd16c356cf420d7e588c32fc35976458c32fc6197733398fe955286333c3f916bf13b3f8328b33345b0d5a23c23c972c9c44e9622c89913259b289d9a9f41ec328e28f12e5d9167db28871ec8ba786f1ec87264e69507f2c92a1947145ab54f25)
(br 133
(k 6 9 0x56a1412e45ab6aea52329520646d4243c53c6c53967578ccd446d9e2556622d7e4b54e0d2a523e95166854bcf45997e2ccabb3d2e031d952a52cb4abc0d4f25)
(k 8 13 0x26681c95524d525539f425e3e8189b42ab44283ecc66a0fe45a961aa12628c98655c2dac4c34c499aaf199d899a1ec32aa61ca42667361a754230c478c3aba0ea14c441d5746842a849561c665a136851764da942ecd39d9943aa6a429f446d6661a545f9664d99e23d860ea52b0e5a2c4c310e4792e699d8d38fab67a2751f252a1176a085b43d86950ee34861a7543351165d8d32ee0e8d8398fe9b19e8baba961b172421ecc32352a2a6619d4a5129484f622d87555694d41c83c845496652d5e322ca9d2ca94a8430e52484aba0f2d10e5387b938a73bca6ca950459771fa08839fe5a1dc618f6a194a961a0bf14d599871f4b66681a2c2fca7b2a072b08a52962568a52b4b1698b2a5d7e24e819ed4e21c69a3ca708d2da5d673b12e41c9da5d665947b25d7e13a58ced1e0f70353aee4aff)))
(br 131
(br 115
(k 8 13 0x55c5685cd5cb58d99c284999ed5a7f26c18d5a25456cd572359352b4f62ae878fe8126aa12624d542b92c4288ea8e8772547f8bad536d305b9d83c98c3692e56a0c5a9ce3603998c5a964a9988a51d4b1869c458ab5364d438ab4f6a7094d4d36c32623e9322d4529fce22342430d494b29909acc5252c83b92ea52661a715384ba144d92e4f8484ff3d4cad4538974289f3dcd5724948527a9925292943a690a4f494a7b0d4cc8425d439e93d869c52a1024dd3b4a9fc216ab2122e9da530d07f5390a13b4d4ed293dcd542bb)
(k 8 14 0x172c74b427c7f56972850264adaa9ed4e4fc0c56da60f64fa16062958e21a9baa69b2aa7b21b3b3fa84878bb9694381826e1e638c714f435da858631c4b5372740c4dd431b6783da54b91762d4a525497598952d54e71031d0355569728cd444b9194356a23d8eb112a40c95aa8c329cda2ccbb16681b3cfe29c41b3d8ea19dc745989f4d831cec4692d4da9d2e12ead15759a142ceaaa18d8a108d96a6da625c9984a942854f8a161cb5771709d942a702852d999ec1c4855096e76b33f84ce767b08d2dacd2e1ecb36984093eb510b211724a9250d240a551e2c2952e50a254e33310a254853d8929c48116a95348854f89f58cec8c93312a4a5027f13232894cb50b21aa8b2a54a586a8576ff))
(br 86
(br 146
(k 7 10 0x1033fc879294ecfe5c58ee72061a73b40dfe1c5cf4d21642ca8b9ce23fd1f4ec86b9d629721631c7f73831e1631dcf513882153ed30e769a5c8b31d62a520640d161628725e764a4578590b0c258cec63c0e3ab323e29cc7818479fdce42ce721673d44e20fe24e072920631e161fdcf5110a819fe31e161fc4296b3573dc502276819ec8fc2e4209f2cd0b3b47c1c52e63b9c4fc0d62cf)
(br 141
(k 8 12 0xaaa6e9f98e7b12a9726663a942567a4ccb531eaa4f66eb313e58858cf50d4993d9d94221a7121ab12854a4ec499430d4f5671714a242a715730acc458f6c7aa897294c74ed1f23e31c979dace7b0b1412141a4db3b8b88547e161434186842cb127eab5710daba4c86a85039a85aa42484b534cec4990d43c0e3acf17e5389ab1caa8719ed34f618e58d542c64f0d16a10dad9d5633d4b8614d44589b22d8e4fcf49a94136a1e26c8b63c354a05ac4e6b550754d4b5409633d07b9d8a52d6822e25a98f5b9ac359ee7)
(br 161
(k 8 12 0xc3039a9e16930c78591f61a2c85a525563a18f0b39e6a1559dc9c5554e63c0c818bf93bfc8198e878c793b9e9a7b05ac9e762765f96c8f92650a2cd38b8b1285fe21e939edce31c2563a2c66ab9242484ea5a90f4857e4b51f39d8f3d85a5c9e88f22e8214e63c750b18ee7b090d0fe5f8739fd4e0d3739ed2e39d8f3d388c2c744cc7f31e3a45e6a94d541fe530d50849b4c319a69722c3d916c758a948f8439a63f9ec3dcee4e0b669cee2e40c47d8621dfe8ba2c638c7295552d64e21e073b8e95731c94c0c90a528fcf49d84bd5cc79484731c973acb48193b63c7616b3)
(k 7 10 0x8f06785a4c8591f285862535b73a2c5f8e7538a13fa1e39d8e39ca1a69ec8f9170eae7868739d4d331d621fc42eb73550a5c9d93b7f863ca51d85896a6d0b4ee2e29aff45d4b23b3b12e63c2e3eb31ce5887f4cd55428509a72b1421edcf3311373b1c286567f9a84f91e49a056acf))))
(br 141
(k 8 13 0x28490a145390e63c0c143554de9a9f893215669510a18ea92c64a24c58a1572207555090d15540d0ab9085aa88f86a863acf05896b3116667c345ca65262545559e5da3d422c44aa85311722cd2b3d42c5c19e9e96a9b6394e254a518f035f8a7126c725d724d5422ae6725c4852ebf0a1ab85cd5cb54bb3d0b0b021e66975c96a0a64d8b549ae59e1429f21e5aa5d762943da857e1cc53c94929f45a941529766797e2ed4f0d17624cb52fcbb29e7e0739e9c54a9507b29576a112a27e95aa84d94e7519e4bab6b52567ab94c89529424a3aa5c436829da958e4653d135abc341f6af2526a86a4ac767ac4538715293b5049a8738ba76a7276d39893517138c940e2b0d06ae5c67647539506b70d67ad51ee7)
(k 7 11 0x16ae720673a9c4da1625ccf1ce40e17315f8e75d9f45da7e52a540fea56199e14f3118ecf859517f8bb2fcb521a4aa9dce7115258859a0443d86679c48f9199dac63a1a65891f4b6668b19f2b02354e4b96d6633d633b13b598908f658ced2ebb7f84ed8ea509db1d2e26c25ae33b528389033b67ad46394a4b8c767ac5ce8f))))))
(br 121
(br 134
(br 84
(k 8 15 0x30c59bfc4bb3c1ed7ef708fad8fe30d2ac712e519fe7b8f75f8a30e2976792108f4192a33ce341639a43e897569131351e35cbf31d061fe5f9ae63a0f214a85aa5c8f12f0f1fc305aea309651b1ce241c38aa6ff0ab7f9ae5f89b67ccc35c8f255fe5f99ea315625c4db3eb70f2822594623d9ec72d8d530443cc789965929f43f91e7b88f1fdae2cc3a94aa37f88f6389b879c44fd07908c741d1538982953bcb421eb37b8b14942951e7124222a71a0a558e28291a2e7f6b863a1e71141389a59e9317e6787f0c767c4cca0ab3fbdc55986ff2fc98a8289b3ca0939504d261b1e2a1c43fd0f439861ed7ec14aa8445d1b1f68ba373f5190f1fd8607b4ac3c7f24625a367d8713da3d8e28c295158da0c90a557e48c9ac6c1173f919314d6367123663c4d9ee7)
(br 77
(k 7 14 0x2a661a54b312a529627722652a844a96604ab544ab0cb196a5d5f43cee1fc879dc8350c1c9a8a322c77609075987728562cf0b19f8951627799926d70714b82667e955a96224a1d66aa324a3b916b16782d52e458ff3f07f4ac3d86077adcfc56cef0f21e41c999f9fc9f84860f3f3f8814d4992827187a5576e7)
(br 154
(k 8 11 0x2d443d2ab32b44a86b99e93082e756d04116e756cc425c935687717e934ab04568d530c5d946e74a8e70e75690682092a055a9339e622b4830ee166f7146d749a55827f27e479ee6399e3dc56d0451a1e28daec19686baac6b99ead07b3556536acd26045a8d1e22aa34aad40d64ecf69722d8e1fccf43d46ad739c45997639d4123d8e31d9e33d822ec5047b60afd2a3dce722aa092ac711b4ac3c1ed7641d568f182cf388bb19e54c7b83887acdee17741639c463a0c1edee5d9416383db057e9517e5db9cfea1)
(k 7 11 0xbb2843fd42b30c7568f7498ad7397c7f98e73c94166817ba0e3b8f731d2630cbb738738f6bf1412a765608f73dacc3d9211332973aed429508b7f8479de1e0eeff4b8879ee83cb4a10fe4bb9d861dc839eea11254ab9d761b4ff2ca36bdc96c1d6623c7391eb51415952a52acc27a9734ab41672b48eca8aa842f93325b0747ac58e71))))
(br 99
(br 146
(br 115
(k 7 10 0x1351714d4e290ad45c4e2b113552afc33c909ed3a56d4607d5d87d85db43b9ed2eb91029f95bae89fa2c972867142ee223c8b33c38a5ca50c225ce254531ad9ee6a0f24cc446127e9a9c49191e45a04fead16a46ac23888f15d3dd0c99bee220fb9f8e65a9ee4295)
(k 8 13 0xcf26b3f1525f972598f4599fc38a429509d11a42cb3b0a546192743ea685ab50243e42041479f5625844694b312c4e22a490a5454826d854a7108f35ce2b13bcb43883fcd4a90e2b0a43279d82cec298a4238ced1a57cbf1670f85885ae4938651f67e87c845296611f5f4fccf43d5271b2838a3c1735b3dc3d6293106438f63f87326e939fc7b4c8971949a8fea53c89913a791ae8d5c85694b5115a529645694a2ccad16647a96e3530b12b4992283da643fc1d4b5d11a1155a1ec4dc9e7f52cd442c529632b1ed2e4acfb439262c47b47aa4e257c20e8f1670fa995f49cafa1f7ba68c45366e8394714d3dd0e1e730a9a3a87231232ccae294b3468a1a6b3b0aa38aec5994b2b3dd3d2b11))
(br 92
(k 7 12 0x10b234738b3499ae752b61332149ad488883966a11671146a548584cc4446a84da19e93127a08994e61646a85022230b05fa65424f6228d4ac54499ce2b49d988935a8991653789d5f838d959e9322aa09410e251c2c8d5f89367a844e9314b94633d42e7ad9111665fa7f0b2222ec8a99d428d4a8bf22aaf92b0e3412350b5fa844547b3ee9e25c8d5fc45af35)
(br 86
(k 8 12 0x204a8cd449e561fc719a8cf90cf449d1e44cd641d37121a1a6b5b3d871485412c65616a4f4cf39a5e1644c83d6c9393183cec988e219e75a09632b1314587144d314bc2cb72d10b9e90b216254a9cdcff3d5296d0da42d2b3d8a88ba564192a1a66e7f14a2266b1eeb34a9c42a4ea26e7f3c85fb5c49d2e529fce3319ac44858fe22c859fd4a2826f23c282cf418cf4391f5b0991a5579594142e623dca0cc48a54d4a7f9a8418fe6d2044090ea906f1868fad90b3fcd62aa12862c6aa9883a9fc25c873886d3fa944bad43f8fb1ace2959e883205131412564f3d07f54cc62a23c8b204a1097284c621c9708b25cd6953888b0e2b53dcff3d1023889723eb64fd273fcc66ae7)
(k 8 13 0x126b12a40e2e754cd42d5320b096c5749acc39d6a599fd0241d152fc47a9445d0743e86b310f59c2c53d667f8892d08f88cd5271f6bf2169387da86bb30e22a5141968a191eb3ac29773ad45065a11f41498fb2fd0f21e6d41e22b338a545950b4b9668394a2163fcdc85c4c42c85a5d7e1bc5d9c49c9fd66950e22344bc2eb60e6714a8711b4958ca953fa967a4dd1307f4ace4057368c32b11b135f976990954b81a471b289985a5d7e4443f9c438a556617e678ff2b52cf4a68bf4c895cf447a564d388991333720c29eafcac9a713f8269c438acc368e2bf6bcc66a2ec418994acac938bf8581dd26cf29aa0a3d53130950a53f99e715988d0d21f6afa551a8f27e99a4e7f5d81c66ae704b1cd2a8d1139fc2d7f3d0fe23d062fe260febb2be5b66abf26aa0885d7ce74990ea938cc62aa1))))
(br 89
(br 146
(k 6 9 0x12d0cf93a1f1113f6b8cf35cff4fc67c9e5a33cff19f278895cb0a62588a9a3a4225c549fc98cd67649ca595352d4f87cd62307)
(br 92
(k 6 9 0x14251bfc20e98cd44a96b3d87846a151522ad57fa5c50a3646d2324ca19f88d7fb5c4d4933389ea569bb5d16cf)
(br 74
(k 7 11 0x1ee7595cb4968839ee7f40861cb5823dcd73fd0707f6b90b4ad7e7fca51550d54a1a169394349d0b9c96a071a093b908971fd43277f890c3d17117a7cd42b9173f8ce30d2f0b5f91722f3f42c5aa171b0be304de27293214a13fc9dae4ac24d821fd420ff0f88cd45065a5092d2caa0a84ff277b9112434310e3fa765090f88cd4968971fd429dc9e0f3d)
(k 8 13 0x1c6ca8d3552f0f0e23551a54afc54b3c4695211a54c466af71218792d8b82d5032d9393521440ac32d446564fc1fd030f3de6210f0f10a6792b6ba8c7f85acf61e972222a65af7ad93d13d4552f2b19e6b87f43def3513517f159888724c5aa5e7a6d14626cfe4393f4f52f073884b9ae5f90e67cd449c6bc2e7a35cbf33cf79aa4c2fd462fcff4bcec53c3fbde6b111165196a1fdef2d9bab443c4bc2c8b90a529fe7a1fe2a214cf12b51b5c1ecfef79a87f4ac1fd7e67cd443cbf2826b97f159890f22e3de56bf33c24f35295ee7f9e9b449e7b07388a8a4f3d0da12736cf4fea5093c1ca596d546ba1e6787f2ec4b55b6792b1edaea343e9e91895911a08f67f7bcd66ea1))))
(br 84
(k 8 13 0x182bf33c44d7e678951ee9a09728e26bf33d83350cf51a0e8b85f99f3930657151371ab3f17e67cae5a1ce7f07f6092e2852d0c18b87d9fe7ee751b5c508c328e5a2667b1fca373afc83a5607551b9c90cb66e12639d1ea32429789b3eaaad21e4d59e22273cd57e2fc8ab3c4e8cf3a861db62b1106d1c4fe1c4898e27b67a4c6a8710e241cfe2a1fc67c3c38a8e6ae75681c59e23c972757e1823d9573720c713f84592e51b3c4eafcab351073dd564ad1710246cfcab3f9174fc9fc4d7e27f1367c55433104ad624d89fa426956b3c95a7e90afe7626651afc58b5c58b3c3e8e22fccf35ec21ae715887f0e2a343e633f0977f8b2a5d7e4fcff6b99e5354783c865a19e35ccf3fc9c7f83fd562c656976b895b5c9b6792112f2b5fccc5f99e19f2b19f276ba8c4b97e678cf11f0790c3e2325)
(br 74
(k 8 14 0x44d4318639861a156b3d223251565d9420febb47c1c4ee4a2d67aff11e4b8fe94847a5c9f9fe7a17c2344ba6e7a50e4b0f16a4f5427f5db9c2d4fe42d562d49692673cfd36d70e687a461131833d4967f6521e4b89eb9d37608a30ae6bab43d90a60a867e731ce176e7aac8e6a25d0f2aa39e7b3f85afc5594611199d0c55c9d2e7b92d2d53522a9fc9c27e8ac9caa4951538aadae1fc85a2a3b9356ba8c28c3d946d79aa169722a0da504b63fa866af75fcac2fcd739e6a8a85fa5a505ce8112e83c8473b0425c30e6ac141d3a23cff11abf17e5d9fe5242c5d9fc8d8aa86aa25cab0e23f91abf04b9c68235d832d17e30cbb0c39aa16bf388bb07351afd1a2fcbb3fa8461852c3c3992e51afcbb30ce22ecc33f83fafca308f51aed1a35d37110c126c7f518478fea50fe47ad5860e71b5f84bc3cbf16a7f5db9e7b17)
(k 8 13 0x5da8412650ab449942b99fb5c222ad156b92caa193bfc26c9321649b5d72cf0bf5587f126bf1565191e1470b5fcb44d93126ac151b9c96a221fc8f618c1445ae1fc30546d773a2d5a20e26d2f3d1463f87f4dd1342d546188f1fd5639d760fe51a6228c7f9e9b461a16975fcd45d83dcfeab2fc73aece31527a2acbb8a87f35cff9b89aa3e268b5088aa8c24d2e28cab5fd5c5f9ae2ec51b5e6ae7156222ab6ba2d7317))))))
(br 127
(br 134
(br 106
(k 8 12 0xb39dc94619762a49522d4e1d4871334792f3b59cb428cb39384acb5a60fe69acca9059c955a610970e24aace5a75b0a04548ad1669569869ab4479065994ea9308bb29cb338d044ed5a2b4a74c89d9fd2a10639d4e99256320eaad166956993b18659907539d421c4a94f3b59d95532111e22d4e25c87071136768f09721e76a7548bf1f4a74c8518a79692d3190e0fe5488f1dc97699ec5994e6321e77654ab044f92e5388f54892ab68725c4bab5a6282b322c4cd0f59a3c4ecb3478e745a9ca086916c92a5ae7a992d5664e1ec34cf73b3ba5ce2b1)
(br 146
(k 8 13 0xd23b9865994ec1053d958223c5590ea30ee59a5c81a2d62711665a95a2d4950d273ab4b33f839d7715388a32945694a61b08599cf3b908459775340c5986f519764bcec4597647c5195677a386726690a5c5d9667f12a38a8e77652071d6087711e4ec875192eb325a73a2d632724223d625292106558a8c9fa8ea18b32fc3492a43a8c28ebe970f634abea79db06caa903e88b25ce2b19c84b95ab1a192112a5288f0973da56cac113e4bac676d3)
(br 131
(k 8 12 0x7b30cb316aab25a5994e1a47b474e74aa8c1dce2508c1156a153871285667f0b53da765584faae96132609fc53a842c556599c438a55461429f23e738a327a7f50a5577192524a515294908b194ad52e51d5310653ced591cf2951aa44ed761562ecab9096138a5438847d852125a9d9c52ab32d8ab09555cb42555651895598c12c54f3b348ab02c676a73d8a70ea589c438a5556970b17d8a7254f625556a33b894c542ccfea507b3ed66619561c4635da5543270ad4b8bb2ac5acb4e74789c94a7120d4223aab13d0e3653dcb45997655a845db9d2ad3)
(k 8 12 0x7390e294b1283154b9c43f8e7698e2950712c65a1c4b1818b11c5cea71621562ae3e9da5ce2454b112e459c5ce1a64a4fea51523f9a7155086987f34d2a812c4b89ce9e8774ece723ecf295620d350e5a1a7678fd0453a3ee78a9c41064a94f4139e2aa151ce417e774e94216550a074353850ca453946142a71c667410e2097999c454a9e768fce42f85995651d04e3578a82ae860aea354a3c2acd32851f5b25a0554392e2acc33f9dc96a068ba1a9d4a49ca32a70f08a22aa53dcec699468e87f61c7c2645998c8a3ec43accae294938968ef334eda7653dd5c53946368bf2cca32291f14f035963a123a08a796d95150ee8187f34d43293d88b29c3d8c62da1e9723e7f61d0d2ac1))))
(br 146
(br 129
(k 8 12 0x2950e950735694a16d5233cad2a4a5418b913360aa439d0b60ab516bf14a1dca1a2d8213b338ef576783dc54a515ac143aac5c93242ca6c455a254ad528bb2acb904ccdda6ad17242cd356b5cf69f1ae4ce860fe592a488a5467c85322a48b07399a558222d0b29aa90f65296260d0d5aa72869b89da9b373d84dcae6ba553b266876a832aa443a34539154a50e95609271294a93ed724e54a1d5ab314e4dd6610315102b35c8d726eb34841ae7b8a82bcdcd759a045386f1dc6b9ecaa548e735d1ac14a8b30a52ae8633cb3908cf409fc554b39da870b13f4a69aa9568e717e4fd4e305cf4347c9d99e1773743acca187b269ce1ed2b9fb5ce2a3)
(br 144
(k 8 13 0x172559667f26e0c37dd367f191563ec67a3d161567dccd672742c4fe5621d4d33c28d2aab998bb13fa3cae320ab3e9073053d4accda651e172d049cd3a68bba9bee7a177599b8cf09915269a4eab33cb3590c327d5625d760d228d1ab37dd36671f10b968bb43c3eb4e7a1640ab4ba2cb327cfad30fe6986099e8f54d52fb998b08b369dac4f92a2548d59aee6f1109729cfa4cd0b4f853b04bb24e69ccd0b1279b8c1998a728e7efb4ab9c9388f699279f91934d2e12751893bed4f65608d31a6974f83ed4f3f1565f8a353b048f91e9715acf54827c8d3b92ed3034d94b17dc9d673b)
(k 8 15 0x465430cf458635d9572d182588349629723e4f3b067a5ca3b883f96a51dc42899e77459560ee2c56a9711e1c5660e269b08ab20eb329d827f12a57cfb534af9f7651f630d84d2a39daa449c71b28548c219ead4ea06e24641c6e2b30a338aa5621aaa926ea3a67591522a4e218c874ad958204d2c56a2accf304b33fc9c8c8b393aec2329716538a9e7e2a4b393a8e761664a9fc50cff271434b9430ad3f8ad24e3fa94e3715995f1271fd1ea19f6a526e7daccc14a82ad666085d1c59e8b03dcdcfb2ad66679fc23d664b6869754ccc2cc60a543052a2becf38aa66623cb393a8c166a9a789f15b85a54a9abea99e8b3a1c3e232b)))
(br 140
(k 8 11 0x1d52b2d4ec2c65a73855c5542a90b32a5632b13d38838cb51f4ed622a49550c5c40ca9528a7aa8619ce4ed3451c752a08d2ad427394d4e546a90b34a8a6a82a925547038ab045083faae5a4b6760e78a9fc2c65ab504acb67655a8d520b142aac27aa925676a334c2853e146a14aaee2e21427d2a1565dc7d6b4d12a2d4854fcb643070e7a68959682a4e24acb4538ee4bced662545889560cb65623e1524ad44c19dd3429a734e52b2d8b8b92c4a32ec36946bf1524dcb95183ecdcb94f88727d2ab381873cfc1f54e5c83d9667327d2b3b0b320e9d4acb642d5)
(br 158
(k 8 13 0xb0accd303a957659591f8b9c48b84ad0e7159ae49499e4555219e43a14a90b32527b2aeca95958851669515269c562ea123e7399e39e7e38859c2cd35892b45ca95092d2a40975a9c43f8e2955989552cac4ce3e588529c54317a1ab450c42b5d6625cd74a89512ea55480f75f4ba54b333d4612e5750a51a86b32a459abea18b30973d946a585a561e1a66d1a634d5aa515a2bf3334cda2b55315055a8eae26e7f11e51aa4adaaf431565d8bb2ad2e28d4a46d7e662574387a562e0b32e50b0b34c2cd5235c87ace169590c44939275493b1333f87f2a546ab09dd44fe99aec142b155b4e2e25447ce74452a7f16aa9094c7d6a25418d2a85b2c9c3a8ad5a82ed1b1f0e6b2a84e74ab4e4307)
(br 92
(k 7 12 0x950509fc40b4e2b1724e21cd7388217378a9f6813f9a6b325610b1723a2062b03a1ab440c5865ab34294d2161fcf61fd46b34a8999a73740e2b110855865a2ee2e16a4ab4e43071038a84f826a5c9f59a0483a565a4b4102b32565b2b40c204eaa88a327cc321b088d2462c52f1740c1fc3fa7c9723e7d9a6a340962b314d8fc86aad5)
(k 8 14 0x12b2b0fe255a71722a698da9085196646d0c8f91d95c9c94b4c34e0649cd31768d8bc552ac10ab8aa4e4dc1b4fea70a32ed1a9512ad38b84ac9c2ecab4ab4e43071038e8d5051b9ceb03485290b5356071f1aa29d271164b9470b12e4fd46a93acae5a23aa112b2b1822ad43170a32ac51acd020b32ae2b3750c0c4587f305214a8fb08f3f9462c52e692149ba856607f28cf673a3b4335607270a395a4245490b56070b0ab13e4bcee6e4a89b9fcab12d475154a6869f818d51430790b4eaaad))))))
(br 123
(br 106
(k 8 11 0xaba222c47f305cf351562757e1b4889cf3553c5c4089f5888ecac25289a7eab3dc0ec20591c62273a2c40a2223f5326b1169a7c2766d48d268883689da6b3f38a9dcea998ab44f907456064b41a66d255571f24650d2f5517655869a2c69aaeae45687318bae434c71588539273114e29d522b5a6b111e0eeab3e8930fe54b0d2ac1948b111ec12874114e568559c51e4acb42568223c9560c7e2e262ad2c49712d3888b16a71988969c422eae87cc562a7069c3d2abb0a5938a53fafdcf0d)
(br 136
(br 154
(k 8 13 0x11514a83a2a9f05f8fea555a52b320e8ab1cad836d6d134ce82306be87c5c45c5397ee721e3fb0d5210e3fb0c2fd0f38aad175981b66687b4c4ecab83a1e8b9fd3e22e73a6e9d9f67f63ab42fe6617e71638e745cfe2aca5ca5178793343c3f8e2c73783da7c23d52ab6ba542153e22cb32d88f0f62267bad88b6b9569f368d7638e72529da4eab2b655c5cfe8788187b60a9cbb20654afc3d97e5da7ca3a2eb30bf23cae23d622fd0f3d88344c7b0fe87a153eab3e9172cc40cde4789d91355b4d3e6d1668b90745d3e7f43c7d84f9867f9db1d5b31)
(k 7 12 0x2a43f87f56a943f811743369fd5a1b4369fd7239ca14c553152c220f3b08f1ec67468fb0f652cecfe54d4e7a9505593f074557209f39cfe8515aa51ce2fc9f9dc5663030a52e22b48f368a756d5315988a505095a6d8a8a72b471529fc295428aa345986d8a8539fc9f13ead52b4c116ad8aaa45d8c39993b17e739868b3f88b13347aad5223cc125b1546a567b17))
(br 131
(k 7 12 0x142819ecbb08727ea72cc9f31d42c307f509350fe8fd4d661b469c3c9f8b2d4e4e7f1a71f8688fa1c9f24e9f9fe06ab13d1fd420a1256aa0a7aaa84b93faac0fea1aaa7e062aca70e2b5019caaa13054e7f8685697250a7d8f3b2762865a23c9f4c44fc646188f1fd565998e232614fa866b23)
(br 96
(k 8 11 0x28456c0d0d14e2cc53ced2623f0d61a541ec8daaa3228450c6421ead4986b14e1857e7b131556aeab50cd55223e508958cc545692a0e33112b194989890e55d5d433559c8c4ce3e23e7623ca714e6990334d56ad46434cc39e97695a68618955f834afd4f3b21a4aa1ebba189330cb30d39da9c619661a4b130d4e5b09310d9a9358ca3ce2434d316261cd54eababc5c8a97e0f7155393d4c4bf0a16187f43d4e0c2949b47f5f9ee6a2fcaba86a712abb8b88c83dcd6aea1a9c55d0649afe06e7)
(k 8 12 0xb324e69c34c7155548a934e562a58e9ac8c589421632d2a29a89f69d5e565553549cd39d810a6d2cca5388a5509fc4f8fed355c5c3f97e69849cff0d4584ee1a9ab4d3e0f67d87b22cfb3fc553554838a95151f63daa53563b9c30c7b638a18a8c327cb12b63fa85319a93d13da89426914e29d5214e8b4eda69f1039aac417e8baba3e2fe76c38b9030713db1c1ae2f3d22e94c34698f634c7b5096248d1798cd5cf43)))))
(br 125
(br 115
(br 99
(k 8 13 0x54a5433d36b91724a82f97e8fa55162a506464b92544ac7ccf4d852a54b9888389fcbb0fe2e2714dad4bf05f1fccf4d89b1849d3dae64a990a58c8adcd5422c4a920c67abe71868a94a9150a952a562217e710f6528714c89967ad41f59e1c54ab192a3c13b8aaa438a951e088a728754c554229488aa52a4fc9f9ed722047b12b4d04a9bc770e24a9ee4e990e25c838a944a9ee4b3b5fa8c1d4993f89b4589b418a947cbf438408eb5f49d1e21c752d4950631d51618c754790f35127458631d4694785f9c50f153686f12721d162229ccdc8aa9b254d9fc495324aafc4aa4a4c61a10426cc66a8f3d88b17e8723c43535389378884d9c64a30c4aa6e867f5283fcd4a924a46d25b893748c9fa6f253fa6d9ead)
(br 129
(k 7 11 0xf65a9fc2869f9ecfea30be22aa13784c97c9ba869fc1c5092aa53faec9d925444f64760e15b350a6a8e6b19054927355691960c5446677259fa9c4c6224c5330b96ac9e82294d508736ab44452612a51a6a8e6a0b9255aa2048d60885264951828192a8e76bf2364582b66a929731b4980db3b60c6413babcc62aa909356cd54ecf)
(k 8 14 0xcf0b548ce62d51613d46531abb0456b55073f9314650b2320ea4c91aa798ced471504799e3f9c60e46d31889aa14e619fc438f6bf236cf5689da3c1d55b3f276bf51cd429cea5aa6a183192842fc60a9cfb254581aea31ee9a4ccfd23445251861fd4e5185f1fd7707085a76a32caa792839952bf0febb132a6a762fce6a310bb290b4ece6a79eb052b211aa355761199dcfc48cfebb83829c5ab0cc64d54726498d7d168f116519333f12a12a9954afc2b5264d93f548b12d516cf8d87f098ab4fec30d53f8a145afc255aabb06d498f68e93f9da8e4f0d)))
(br 136
(k 8 14 0x11b98b5c61c1c838c32ae630f23698838ccc38c3e4acf11e21611b2524a952ae8ea78790b08792d1d7e28e14a5095a7f9bb4c9bc6c2164b0f67acc4d5862cc3067a958581867721e7a952170f5f885a2c7f10a47b4c21ca79888715b37182a79e93343e4aa96790b2ad3d45491c942b48f9ea4acf21e48d7e51956956bcac35d0f41ccf9a8d741c50b3c8590f5f9ae0e65db0e0e959e829d8259c3cd71870709b59916cf92c845f9ae26ab91479acc49dc959f03152818a9a98399c66a18667c541fd4ea59e93d14342cda5b553152166181c662a967cd55a13b5991f52c2c0e34d878a98fb0d2a01feda99234da42d2b1521626ca12659f355c85763e5bca3a3cbf3dc8c3da7621e8d22cc648d151ec4aa95330b054c3ee247cfe4ec9eaa2995352ac307b568831ec732e5322944391ea938b3e4ac7)
(br 133
(k 7 12 0x1824c66a92aa4b309547582a1125518a52729547535354a3c961e4d49fa6aa33541473b95a432593afc34d0f55e564945964ac190b5c2a58243e4acf17e37a3e4d5155084f4fe9a89c9fe2aa112a8ec7d5a33ca319e4853251c7e4ac7)
(k 8 16 0x60c344350360b5c49d82598a13061abf040d2610e7f59852c0d0d51c9d7e286ad4958f3b0354c14965613ac186a43275f9ae2ccbb838839830d23eb38782764ebf41e06ab0bb838434fe90c9d7e10750a429526aa9ace1e0994a87f56c7c569270e6a52770747a858ec30a14ee1a494215431b21e69c1d66135a3c6c559661fca70fe46ace77078191949413532b9206ad0a747a858ecf1865d93b47d6609ac34fea15388a842943319aa42116932861b275f8ab24c45552a16b892b045496643450ace0e14ec145ccc5993526f2128f0d49843acc9aa4286a2d431b6789aa7e86ac2ad2ba83847d7430cfe1fc954d9364b1f08733d1e10e67cd5155689aa3c26e6acf83a858f23))))
(br 146
(k 8 14 0x5aaec5d8bb3da1645a9c4c8992be7b4db1c454b15a8609cc569825b13d4e5d83d982955198e6f1322890d528bb2669da9cf61ed3726cbb838b520e3d96ad716a5287b56b1c4dd433da8c52aeebe7f16a589290f67f5184dad437a8c4c84a9c54a7f5d8c12a22568729183352333b53cfc41e422643d9f6620ca9b20e3d9f43da4250e22955d8a51f5624453542c989af071519f84fe5281266627b5c833a86590f6d709b839518aa0494a161ee6a0bf5328c833106b52ac43e83d933374cdae42d35988a51ee871156a7c4a55a2af294c84aa8c85ab62a444359c5315283892aa51264cd16ad12a45a9c1c516408468e2d74aa8d82bf1625a826a8138a8d7e274b528c99a7e8b5389329c858b51fcd626485a6a7d26a9d3da7d7234c9d9fc3e946c72160715fa8c8da96939aa055acf)
(br 134
(k 7 12 0x1290afab62a2fe6229cbf2d43a85f8a754a0cb0a567649d314ca8e7e0d398d04698e253cec2b653a4d5b3567c6c1073556838ad42b66ad34d894cfc20e76cf5183895b354a49894226d633b53894d0d471463fcec1c49b51871264ff3f5dc1c3f93f6b8611356bad483ac53e1633f5184f8ff0727e955d9152957ed5)
(br 152
(k 8 11 0x5387551b045497226c56a7c67a8d0a52c442354e4ed461fd362b53f070cf508e233cbf428d31725fd5c33c9f5c9ec67a8e221764ecf6a70de0f76f3fa6c67a8c1736b3d90a9f838a308b539f4a1608cf13f290f64390a5a94341d1b4f90c8386d1474b46d074fc4d5b3505faa4e24ca0e19e5faa5820995f93f55d9ea326b0726a54c44ab867aa546c15088599f1b0a327c9b94c1c2976d54c4427e0e89cd55b15)
(k 8 13 0xa529a4cc545fc4c234de234a95f851a373509a9ce36bf89b0426acf519365389f13e7f5dc1c444c133c6099f1396a3a282d50a5a1c5d29050a943a9b66b1b0a3a0c542a57ec110214b3528257e5315093284819ab3e36146cf26abf60c4c54843906c1538419fc8107b20cfea14f83fa04a14dc1eaaad2361b5aa1271b6793f4ec27ca7a19a613e94d0cd7b6cb427e22908a71fc19d769fa189f6bcd60eb90a3a089f9d84aa7c8aafd3f0a138b3c58a166a0a1519364fcd40de2859ea327e6ab10992153ebb83835e7ea30d72767351a9c22aa15193542d1b1423ecec8da2d4ecf13530851a543e8a339cd53a46c12a831ae77578aafd8228c5c92abb1515c87d58a7c8a9821b49552afdab19)))))))))
(br 134
(br 119
(br 89
(k 8 14 0x16293ce434d1e21d2f211271c6c26084b91695908750eab51274d8614792ead1360df173ccff4b87f9bc37b054e891023fd17465296087112e8ba06823ccff4ee42952dcb413f0f339273f9176982774179c6c9dc85274bc7c4b891a6c9192194a2d3b938f38789ea5c4bd5c43a76a7277278da4c4594e8b9291f44a5164b1a62668eca5166190941484878d843ca4f345c18667949e74b46e1e1868707b999873b13645a37170674588b137173f8c110e6722cfa34c91a2cf72993a8442cff3a89f9d94741d2794897a536908ba387f4cd219d984979fe9dc9d0f03)
(br 95
(k 8 11 0x13125c1ed2325e42950e73e89339e7e39c939192e3dd1b2766744a44449320873da243d8b2959681fd124a9ee76c111b030a2dcf03a0845a4c14e8b49c8c34a5e42ad089399033dcfe25c7f9890f2764b53f94c0cf746d222767740d82a5182908c122d1ba0891c3d1b1329d9e73108b1e73f3d8ff42c3ebcd2e1bc9921c8b60c86ca2970f283033dc30a4f1b2661debe1fd3246e2e8b449271ec9707f91cb4858971fcf73f07f25cd64cc99cecf6f7087358f749cf6c10c39f885cfcf64ba4660a2e52a1)
(br 97
(k 7 10 0xa70ee1ecc150a2c14e892d92d12191cecf6262a548c3bb053629491a4c16d5a262895acb41dd1216c6f48d4b94a851727060ca542286970f0a744897d6d42608a7295174be822949da9c2769122d12a1988458f6a54c420e5b53a4453b0441cb64593b5acf60f6a760a8652f7)
(br 83
(br 96
(k 7 9 0x3fc21c7b7b8d3908b110e3dabe892472134cec10f3196c879dd121a54a1c49d9ec8b9fe6f23213512774acb446e8242c8dd04919fe858919ee7721b2831954859bc9da368712393a1e7b4487ba4f3b22d0b21e93a76859ee52a1)
(k 8 12 0x48e1e46d0f4990f27b1b7391b4b48db9cc34104bca4a23084f52f3b3484dc8c9749c8410b3186f8b9c442cc61366f8ba243fd0b4b84dc5cff42d12759688dc2c85949919d5261c489a2e890d325ceb2143c24cc29e82275b31d051212f3107144d04eb1b7380ee914494a630a0a249125e36224a569b9c48a7c294c2488f746c9144a4e76b507b459a634e4245dee2472743cf746d261dc85a2e49c61998919f6428b5092110691857cd27b2be934bc6c439263d8b6f713e0b68924e46636909b52643b4e7622c1d64683b4d0f0a91b43e912916993d4b95b48d3f4c43a8e33d45c6dceb1))
(k 7 11 0x142a50de46e2e39d1650ac4a08e75888b5093b90ab44ed2610f30d05ce2767d26697a4694a2d1750921093449431b2464ce767b1ce819428b588ad5aa7c8b81d5ce8bd0491c855a117329173ea4450ccc9187d73c85620ee9327c3bc5c589120fb31224b18b8a59d9213ab9d6a9b)))))
(br 123
(br 105
(k 8 13 0x7d11199a2c3586d266b145c5c58843a554abb13b116184f6a19993b2268b8b88bcac999ec48a668b58898ab56a2821de2e89255769f050cc51623d2f9d88f04fe626d0dac15481f9b4b545cbd264ac88a565dcbc4fd1525f3114b11258915dced3e304a0a632d13e9888727e833b2767d97621d834903fa2d4a4b983118b8978b73b0b194a821dcaba5e6d98cac8ea824fe5213f2b8b8879789f2528f89a2c528534bd124a829a5f3148aedcea70974593e11648a7ca48e27f508a92d49788b889c45ac4d1e57d174441a46d52cbc9f142775389723a9111641c6b25d23290da29d4a4bd052aab)
(br 84
(k 8 14 0xad20c45a3e4bc9e1b53e4c436c4434af64a51149e266510725cc13c9323051136934979358b9264ec931828ac7e821848b889c51e10f1711efb2268aa2c459fd4250445c4424652134d7a0cfd07116974aaac4f83fcc52644487b04609fc1368288a5d2a0c199c7c4ac3c20e0e9f2522692287a5d42c30e6458a14f93b6182c6626d0dac1498a11833b09596a5650d05fe048d2586fb12e8b8b84fa5f3b1624be6260a4c3da86524ed1b22e7fa5c458553dd7c60a3645d2c30c9397bee2227694a2e27f2995a3697454368e20db5743d620e27b5acc5cea7)
(br 147
(k 8 11 0x39c7b29e7da4c3ed261fcf6a10ee4a8f6a50954b899c4c954584aa5c4e5114a9fd4a1fd5a25d6ac31222fc94a22955289723d6abb091499fe24e5245c83ca65a4a4498609dd872f1165dbfc5d8c3286637dc5e921226098c3f9dc489624cd83399d85da664898c7f0294b6c3a59767715bafa968b88a9c0a1b49de5e30491285131422d47f3ba9c41d2295948a11429984ba5437a9c9da3d226309a2854e7f9c852a2c38a5425d5a5a52a5391e6d0974a8bf23d173314e478a738a4423ce214a8b539fe22ab)
(k 8 14 0x17c8b91fa0a2294a545288b5691109db065288a952ac3073c5c9f9d9f612f3b96c9da22fb6189dca4f645cff45a9c968972c44aa96822c4a5284ad23e6210f1831fa0a5c9523d7621e45cbc3bc5c95a2e45c5d9872f256ff3b8ff45d043fd1711539c45896a0ee88a5cb112aa55d888b0c9db9c61c5c2d93f368975a873cc61e770e743a2d4e21e264b13696a7706d0b697a0a5488a628a86d4c67e8b5580da38a552ec30973052a0f31320c3992e951b54abf14a2253e3045fc449f4aaec2ec8b528fa2c4da222bb14288b0d2a4cc87b0c55d0f3bc5d82a70479c54a11ec13e84ce2661a2d422845a52e83c452aab03b9ce8f29c7d14e61a268224ce798ad4c62d44a8955288b20c9556afc12a71529314455ac309f9d88b8b9174edce0ee713044ac4586a7099304fa4455a1a47d5085a9329d9867722a8b38aacff35))))
(br 127
(br 105
(k 7 11 0x16a779f941112b58ab9c60a1c12a8752aec938953a85d8f7279d87da2445aa425a999c622a5206950ad98666459277d962a143acc1665a9dc908ad2c64a5ab9e7622c73aed0e4548b2ee2e9f0a199850a2e4e14288ccc42cbb9293345c9ee215a589ec496730b11199a2ebe1229f2cc59ac42ee427d9d888aee2e97)
(br 147
(k 8 11 0x92a5c8a98250a2c1348960a8c519164acfb25a88a2c51ced1e1f67f28caf97e7da2d0e4ec4b6729d96b0b10e8b4bacc285161f67f25a50a228b4794b071b09832d24260c7d110e21f47b26912a14bb0c0a340b9e72182892957e22d1e10ea50b688a5d664843ac44888975998c889c52abb1626095f4595da58b1305f62c460ce491c8425d629089fa8d82779d82543f93512c1116b19687f0aaa32929dc84458892c5f6968b19dce54257d4b28c52cc62972d3a87b58a5c4b4754aaec308ea58a2e22a7)
(k 8 13 0x40d0f4392eb312d87a9c60939878a76190318250a1f39445667f0a72858229c739428b0a7388a750a5c2449fa05ae60942a3a082d9632b18621d4ea107b53b9c2c52b968a773ce61e0c1a0a8c5048b43ace062642d92e73a2c48d16b309f9dde6c314b43d0e39d321825b24625ce79f9ee76a790aa412e53a265a14e91738a5a9d4225ab381829cea4ca2c7389d93273cfd4ea309ea653ba5853cee7e9790c2c22d122ece229c5388751a2499608aba5c53a8d422646193b5381dd4f3b9fa5c548a75092a4fd32a30e73e8e74c8e71ce634aaee420a725576e70e22ed2b538c34acb61e2fc3064341041a8c9f6bad60719)))
(br 121
(k 8 12 0x618619573f9893f187430c39fc2e42970ee90aec305760bba0925256431f0c126957293633b943173f94745c90a5c519174bc6e16bf0a94d8559dc934593f4b860a2426a0444922408fb60a6c24d160779fa068260aa54611683a3c4d95645cfc454c15192f1f42e4212f1f1664da7e5f851d063f3523e2548b25d665fc2e36d711f1be362369b0fb2268b8a91f8daa54607746d3f25616a35f85292b351028da429b5db9c5d8ab3b860a5ca1598ad284bb30c61acd2a25ab339c3b89759cc4e2182508e21dca1a089528471ac8a198a5c8b8a5254c1226a131afce79a8ab083a3e95285869739d530f)
(br 125
(k 8 15 0x2928aa1e7721e619a6a144434d3f1a73b1319f9a6a12ae1be231b8b81fc97d5e629ca84304fe9ccec176779781a7314893f5889128c7f609dc51889454fea18bd264e1a7311832747421cc3988b393a3a167352c62ea187a9c146a146e2e4bd172061fd433522e81c661e2441fe7ea11262926f50a761bd12c112f45d3b40c1ec9344d2583190a346c8b112c149822cc6a750cc64ebf1461572743cee058cfd464c51622c4e676a360c9c2333f146c197c3d2628c9b2fe2218288a4e06d71163f92a40d62237315a8588b1226632727f1b13b9894156c554608bcc5173f04c67f354651622f310ae946632f54c6d4e284285172711945c6c5094b030465171b9888ca63279f93542c4c499204ab3b8aa8d7e4d51926a26e5e9fc0c52a3210248cfd3715132518a55f9250ee711624897d364ac9d76e7)
(k 7 11 0xa093b4fd6a7f22a3f9412c67ea31419a892c1c92cfd6226d6a9f0fe1bd6220e1ee7e775a8af9853b44445ca4529299fac49495ab54fb4c27cb1948772648c94969a7ca3a093b53c83a2b2f0b1948811de833f27e264b52684ca533f92a7d361f48b242994aaec569421294593289518ad2862a0ff412654abf))))))
(br 129
(br 146
(k 7 13 0xbb0398fe574f2699c54a2b5521352ab3156135559f62e7f8a89767d8383e8f29dc1c3e91a3cc5c254793f91a4eda6ff59a7c4f87d2e44f94a21d82955db9ca18e77d8ff0ee4ad0c4ebed4a1f47da55821c438a34ad127b2917a8a529559afc588e73f8ad0ff60a554612aa55f81fd4a295162951a5452aff5986b22c7b0959689b3c916e73ad3ed7)
(k 8 12 0xc151b5c60a0e3faac116ff6bacc45d6622d569f11a3887f46d4a3ec46a2d823ed66bf1665166617659bfc0c73560b9d162fcab2cc4f89f558c15f9ae59cd62e1363fb9cd7166bf7da54459ee738bf35ce77d84393ed77587bccc4385d2acff171ee2cd7e22aff6b895c55ce8ba4ab44b5667589aa5a9f838151839ae9f75cd4fa45427daeeb458e735ca4a6abf7dae4117454b5662edce3049b08724c6faf9feb36b87d9cc9526a1cd2ac114a46d421cd2ab35f8a135cb341c4cd3512b2d8bbad3f19))
(br 123
(br 139
(k 8 13 0xeb4543ad2b1f12e6093e27ceb25d7222d5a3ec559bd2a12ac115aeb9a8c32fc8faacb913e55ab62b49142568ea4e8d358869ab4de96850956b92b4569726f8a87d10e558ab30ca7368e2ad9a8509155ca3444c2c4daa73ecd4226ab50853a268b56b4d3e2ac22d4e61ab5533109153837afc699159aaad422ac6f14a7f14e558ded3568971223fa9cab5c8116a75085f25ceb5ca34a48ab569720fa512954e7f0eb5087f0be8985975a2d5ad34f85da1ec13ac29cbb2ad2e2fcc32acbb528ab759c429576266878929753a345f87da9c38a95867f4a8ad2367d87f45a9c5390e4b89f21d5a50b0c3f91e11f2311eeb4aaad533d)
(k 7 10 0xad4384c5f645a1e5e2b53173a9c4586bbed2aab21e3f91f3ee929893343d421fc7d8fb3aea645a1d5ac31866b97e4a55f0ff3b538512a4b1558ab29cc314e61d252a35d3b0c69dafc43cc62631b22e522a4639db0c8a8a92767f83aad4208336a9c758dac30559b54e10630bae66d31339d90e1b47d28461559fd5a9f))
(br 125
(k 8 13 0xe72fcd75a4c148c60c3ceb0eb8391b73849956eb46dae35c4c50743a9e1e156d722a0d343cc61ea795aa45497669817d46d727a22e62a711a48d16bf8d87fa3c2a4954d95112b3d0ea9eaa34545556d775855b5c55a3c608daa724a1aeeb186c19ea561f172924aa4a8aa1e0eb43e4a7722b0713d2a3257592587c5c568ad22c495525084d4ad45d62a61e14654c94508a18ad25a6877f88f1a7173fc618df1b1a62375f4641b50ed38b8952631b10ed39ac3d4e26a7fd5d170953c89560c3c3d926618879c48d4388d8bc6d7eb3)
(br 127
(br 139
(k 8 11 0x27b331464652b59c9c2bb2511a54cf6570f0a128c9727d66d313d99896acda62b696c646088f529672593837a842c9270fcdead24e25ca369ae62a8b14e4b44688752c95661670f167253e84853d4552d4b93eb35c9371fc306330f49d2abb08f27c42a3e974a850a5c878958ca3d864b48ad244585c92b2da889511e22d0ea9095969febf3d2a293c945464a9e89eaa29596c65661498ca4ab30fa5091f56892a7ab35ca5c5092556a7da6eb)
(k 8 12 0x8d5c92a8caec43a77332764ccde45b4c6991556c7545818d2e53ae431a557625c8729e77272be49cde2b5a64f86998c754b88b15a3892b2543bac21d66968971528f28c99946b3928a92544b4c1274c62bab3254a943c94a1a164f952087af9e5673d8783ea5c9f10f4392e25e4ab30b32852ec375cac69a5a26e8b4b445b4d5a2e44587f53a853b16653986a912a23ca1458c122d6727116d3a4859ceca90e7509722ce767f14e25ceb5997625ceb5089f5c98c53897619663ad170b0ad4f87592ea14587513e4b9f566d39e93d1a73317228c97185662e44aaccfe2555222cbb116b3938b369a1c938b369cee4b21))
(k 8 13 0x2ec1de4aab1562ad2ec31766183fcb519559a717047c944b8fe4651f1755986a90fe524de2ac4b54a508fa6f4d81fcdf1730d1a525254388b9fcb287fa794730ce66f4a8ab07934d567d26692925859bc69a5a4b4d33f896d3cdf171424b52ac34b88cc5cc315b4922e61a545495a4aa76618a9255568bc951eb313d908ab2b4b99a8c221e99cd4fa157212a33592818d2a56cd44b66b19618509731527a284b925525a8c648995a235724648cb0c6f4acb62e9f))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 :=
  fun r h108 hp hmid e1 e2 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [100, 102] [] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e2)
      (fun q hq => by cases hq) h3 h15
