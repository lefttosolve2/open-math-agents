import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1.R1.H3`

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

def rootR116 : Nat := 0x100600000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000004ff080000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 116 ∨ x.val ∈ ([105, 106] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 ≤ x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([103, 118] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 119
(br 97
(br 123
(br 136
(br 86
(br 85
(k 6 9 0x2845089dcf496c4d12f1112b51164bd1d27e83a46597884596c3bcde2a22c1ed367f909e43c4a79d91603f3fd8d370f675c858e91)
(k 7 11 0x224aea34a51454896a54a4c51522549ec31d164d8a2a5a912a54e23a96a8b232945a952eb4f94422e460fe8b528244fe49d443c9533d11649985d624d773d8fc19321368a10aa36a25e245414b3d57677213c92d26ef107bb596b9dc8523291274ecf152a2a08997a7c5492148a9c8a9fdd717))
(br 85
(k 6 8 0x10ab918a4daa4a10f25ac042a4468f13ea258a454f90c2eb0fa8950a7c429423c512c913d3f863c1d424d90d448839cc8ea5a8514a83bc54e91)
(br 84
(k 6 10 0x9edc452cbc0f75186a5a29e7a914749894a8e8c51fa7c48841a354e2249b14e4d98a44a444da953f171154c5f64be76758c52249b4f883cb43ba0ec52253d4887dc545190748b163a87)
(br 90
(k 6 8 0xbf28c1dc67499065751521a9122a44a0f0143a842262e4f4899d922235172768780a6c3b83e4c33b5f88745d369f)
(k 7 12 0x25a9d9b5074881b5e28d2967d836a6a73113273ee769164a9c78875c1d222449f428474f242a7c7c8f60619d8fd17458f94fa457ea1081519361464dc54f242875a3b2740c41cba3e8db451460da730da85539372d48ae414f3b9e88e87340e7a7909dafe4e81a464209b3ca7d1d8a9351b43691744c44ced3e64d749dc75e2a5)))))
(br 142
(br 80
(k 7 9 0x3ac4ca50c2484ea48603232922143aaa4cd86bac2ae42a28752ae5a1d49a8ab9f986262a4538c36112753a141867e97b1dd707149289494c91f5255624243d3d3f0f65590f478989a9e493a3e3dd14c726a49902a37d8428ee63cdd1f102498ab91d25d715)
(br 73
(k 5 7 0xa515aeb15a988cd91c042069a4c9d64ddf71525a2b5d707)
(br 66
(k 6 10 0x14eeb1e2244a93da6226c4a9724ed4f619194b13282528cd255d70d28a17253957131572396c1ca4a5a29c9b5252d408652a5e315)
(k 7 12 0x27c9b40ab426cda2fcad7899a990a766a542b62683a44204b92662a25427d02ad6692d13e53ce43ad4ecd4884cc542654ecd09f40906a926c7c569520eb3f4d90728f15b59153c43daa5561725255a54a2c4a8952a69a2a4ea9b09b96a642a6922a65aab9193107f28d3254c55f625433532127a9a7ecd48a9c8faae4551f6292aa90f2336c290922ad7582e4da54cc480c8ceb091568c5549ee7677))))
(br 139
(br 80
(k 6 7 0x4945ac352124a584ad96c8c4e61a53e5af904fd2e4a4e4a586bac909434bd6a102fb2acad519492473910e4fd1dd715)
(br 66
(k 5 8 0x4b49c94712240d54c996be4205d627c915454b0d0ea3ae721f5312953f15)
(br 59
(k 7 11 0x3ec2b4cd4c922eb24a90cec7593b4da972d19a3c4cd988cd868eb908a9334792631f8a8569fca91f2911f675a8e5a8116a668f1334b59894352e2a2d4ad245d7352962a4912b5d64563e2d52115af19d82a672aa9d498a7c52e2691226ad96c8c5a9233ad5a3c4989f2cd1f29153956c9)
(k 7 11 0xa712345556455f62b5d69f0b5454cd4f8cd0cd91a4448b254e2aca3264c91e2ad15ab51925a95acd192919f229cad75a465a5b13645486a4456922cd538a71d6ad0ad26e9b21242b5092a450153b34f19d8539473916a51d1c5f94e91086a268953b2490ab65a69))))
(br 124
(k 7 10 0xa11429f404286724b4a14f89328603231522e4a53365216a2d543494b43252d4889f325015acee4f0d14e5c898922b53345a90d5492966cecee27d3914a53b349cc350a4e51522a4ee730d50c4c4a453b36264f4cd918a19094732533055d552264c8e5b07)
(br 145
(br 138
(k 7 10 0x519dcbf13d90a6c4d87b28cee5fa840a33aa0572549291d543391525350216a4c9f64226de20fa66944994a43eaad429f1564c8da2074d548334b69908b288793ad350258d6b24d039089b2aca4a4d2d7883d9367526a90a65290a33baad42ad0c713650ad6b22b4b9a68b59b4794c95701)
(k 7 12 0x2449f0a12acee5f9365ad5a0aba2ab66e4ed6b9ec844896a5499a2a4a19c8a4ab5251925255b2d788b5abe77075a6a5a9b27617c7750a5aad90c4c156c909b2ae92ad968a725256a2c4ca524a55a58d473aa6c6494e3baae430715a1564f54d56c0e42314a4a9c92a8440e7aad789035a8ad29d9b01))
(br 148
(k 7 11 0x56b3429643032420993b90344ab5e233662334a695b2119a3695af152c4c5594e56848a9ca3992b911aa10eb49a06a524e22e86818ab26c8b89ab6430714a428509ec53b2481a942acc996c1caa86f24ca19cbad220c950c1c64a944894a50bad9b0d0bfa394a4e5723344d51a24e1a66ce45198e31d2146875a7d9b47508a3cdc81c843b926f11163c946638a590a855b15)
(k 7 11 0x48a94569372125a4b5d60489acc943aac9b81c1c4d8755688715a4899321838b51932d163326c2b8a82cd19a5492339448b51369db352152c3455936508a14184dae4639d6a90ce41a8672156a70a581a6c5593605f8fa25d6a14f8eb05b40cb4295d69311620537030be334792d88b63a855b15)))))))
(br 98
(br 120
(br 86
(k 7 11 0x94a943bc8c49890c0d2d91879246530707f2be5248e5b1325e94c54578af8a9072465b171124686d49ab24546d3e86f24c2d9260fe8b4ecef2348c14514fa22cda1b51222e6d408895484b5459490782a2e8b14a4487f91ced2311)
(k 7 11 0x2243da0e7591345ceb2cf0748abc40c2cc44fa45c81879809dc0ee579668e80c1d1aab1f675a0e1b4fb41c48e0a83bad22a72224a51119248abe0e24a9ac44a6c8441eba27cc936ca606a522e24e0a13f03a692b27e7a20f4728b2b2aa4ae269f1054467e919112b30583a465aa9))
(br 84
(k 7 11 0x75c74798818bc549c94d4f642256af89a2af90514eeeb8e91d909214545151575a431d57891c84a382dd06b71d96c1c48d224bcf38a8534ef2390c0c1ed5e47cee2548b21cba41d2747c938918f9dd03378a7056a46a2779193940c36c9c7949c1490855c847dc563a2073b24e8ac155a051d0f3f7dcec1b65656c1497c5c4faae5b11)
(br 138
(k 7 12 0x202a32948913e538b4bcd5e22d5a810fb23c82a5a9956879a248d25a7ca655613240cb54e222ab222ad4586d4d444c7c9595b115195e612622acb98889f40a148088fa072111d4c90346c055624d03528559170111f1f11e45c0d5a2421574f80a3490a955e79)
(br 144
(k 6 10 0xaf14b134441b69a48d5a48e3b0103bab4a725aeb488296b6c91331ac93ae929939e49157c1c2ac2464e1e4913bab64622cab03cca5262ae8e48abe0e2b54d2baa6b241ad1a9127a569e54b03)
(k 7 12 0x83c05111294455e0a31156c0c89a3a41456c0c53848ceea7126ad2be0aeb48ce412aab14eeb838892045393e6d889031233ae92246772bc48dd6a74a85694e6f24cc90a7b254f2336c14568899a829e7efb15a57c0cdb1122275840926475791d5451156c1d232d)))))
(br 128
(br 138
(br 80
(k 7 11 0x1350a331d57230434d6e71d266267353cd1621c47d567712745d379a98d460d2ad0c67d2b621d571d6398440a462bc40a8e2e2728151de6cd123668439e76b26a8898cfab5043a4c55a24fa56840c5cf366840d344d8778fd143e8ea49d2449cd63a79)
(br 92
(k 6 10 0xb5136499462649328c9b3f94e28c28cab959dc9b0f25a8b536ab51f1f10e4688d5a89b2ac7f24cf311087a3a2226cab2664703)
(k 7 10 0x5147d33466afc1de3e81a2241d2749a6c8891f10f034d83b98f1f13747c0d562228741526891f63a91624c24d17693691778849da59a20a16d6b1f2562d647031355a90536c451220493a7d0308b9b6228926a8884dc5c99bccaba388fc75119b9fcf2ad15e2b48d308ab2bc3fab4f229c919fc931263ed4f1f40c45e4a4cd2b7cabcda4d5232bd1f24d5926a49cc56a99)))
(br 120
(k 6 9 0x4c95a50c741fd0215a55ced1229caf98c5c5254e475420931fe433b09182d243f87731e9b0356c8c247035588d45d5e2072310324e463369aa2c855a48c90947a2ca43ecd54307)
(br 144
(br 145
(k 7 10 0xa70fead0feb515a5a8ad2d59ab2a4c939560da66a4c1dcaa7f568935a8551b4cd53cec9da9a31d3b49e1a49e3a2fca766a845593d5c89aa9a7f5693d434ad4881de9aad36893a3d075a847ad4498673fab59b03)
(k 6 11 0x47c2585c95a669fd03170cd8e89b13653cee2f3114e4988eabc50d2b8ea84c229aaad0d2b3983cd431d938a72bc326528e9e6a16694724f2981c1c142792d4fa4ec6493b5aabcda2bc912d59af9))
(k 7 11 0x15a8948cf92224451d50882c1d5b45132498888939d9b6461261ad0f118384ca4c24eba7d09b488271375b50c35f24c4436768f86d88d6c28c9b8f8a326e225323e1b49dab6234544ad447c7d9239da454e2772341d5a3e51f1f2935a9230a78ec1d424a51741cf957b3491a0e15d93c1c55a73235a91f15aa6a0f29094c343fcf55a5ac8d9b03))))
(br 83
(br 138
(br 80
(k 6 10 0xeb232fb20e215f27522e2267d2a4857c9177dce43355224e4e52933bad0a9f15650dd67dc748f8c783917a5842b1d5647d2731df6f3)
(k 7 13 0x444f10927c8b4a15e68123e0d26d969e24d4829b62222eeb3ec789d502ad28e1b5e61b55a0c779d44611b4cd988753e5022bcf99088e95b2d2bde2990819691f23a2055b2d444da4c4814450ab923e4bd064392622efb11b050fb26bce621d49921c932364251c5665a57926ad475e245c8ba3b073cc8b92d47de6fb3e50224eeb3ec46c5c56c1622a9))
(br 120
(k 7 10 0x326268919212349569532315288a2e27aad91bac97a2206da2c44324ad44856a447f1b54b13262528a375c5e52fb13d0da66ca52227b210754891b2d648ad1933d091324ad968753350b334d8ad21456a7a915582262f3306d0b236b352225a99284cda3ca5d707)
(br 144
(k 7 11 0x13b4cd226693d8e9112771d32426cea9d8cd19ac994c8cda277292764a64e9127624652cd528aaca4282ad88c7c27655a467a336532375c3426d29276548a566cf62e2764d9b426e76cd89be44f55d49d224f55228421d92af66894a44cd25a9eaa53655888a8e509473991d93a444ce2e88aa42465a28f2950b35d707)
(br 117
(k 7 12 0x1471429f20e50c748690d50ce48389ec8d054448ea23079f856c8d05445074791124e88c1c4f50a88a0f474765212d949298fa2f0d2522b667059ca44828a2c16464e62e49e0e22e91c150d20b079991d23a9fa730d8faa4968a59e852c5df62a447d52611c48ba664ed4994a3e45d2996a4445e3e94a861a1424b5232909142a5a50c760ecd)
(br 150
(br 131
(k 6 9 0x54bcc549d4c924648d119e8c918c649b49594a440953ab265248c8928e8eae50a0ea3ba459a27a4f4b93accd529b04aca4e62548eb1d0aab)
(k 7 11 0x4cd22952a44f48f488398ee915689ea529164c344ecf3122ad2524ab260a4a46495a4da663265323869297d9b412a3695a912a60a0f32aaa42673f9d8f33253648c8fcfd569127605d48b2536cd868489530519a3cd531915256c45f68913d64a3227655ac69132494a772786a2218d331f691ca62ef9))
(k 6 9 0x869f2a11054493d435f244494c1c4a8ea48e767cc168a9121a435f24150d83886ced1241482a263e43444c149dbe4489234dc1e7aa92268c8a147c48cee1a2449b8391947df6cd))))))
(br 138
(br 73
(br 86
(k 6 9 0x9b06da2cacfb1d656c33cae0644436ca5f73725e948a14a5f61b4a982c9c4a4a1dad164d945484af2a4579b490a22b59596b2bc285115aa3dd707)
(k 7 11 0x4dd2717eaf20a41cf919a99908335328f3083c93f0588ad428e8389f4757e79948f14ca944468a3c5118e9036694aa910221c7719e722d48d1327d0c2439d43ca5a4699e56262fb243070f3118eae42a5064a42ea1a66a3a873386123a79246b523aa93a87cc9d291525a8ce754f88e9d44190d48cf93aad58ea1))
(br 63
(k 7 11 0x45d470289e27d4daac7997eaf22e28eacbcd322ac262fba3a651e41481c85114dad42643ca7c4c9e681a38102fb8fa229b8ba9410d40c5d462053604dc0e42409d68e10288bee3ab9075a4717868a3c7df626b3731e0612f9b8ab0f29b19a99a3c0e4225f0326efb18ef31f7174088bbede24dc9ec5e22ad)
(br 80
(k 7 12 0x18cab2d5391d483a4ef308b2069a22e6ead08bcd511205464e49aa66ad45afc668fa0faf9157179c95f28641e8a5a95c479471f5688fa8de616a8f19a56a8c79aae8e7710244552152813a8a9418cd133549740bb59335528179a1ca38ad252cda291f51dd69f27248c54ce4549f3473a85d2350d4188b05d35a1d27043aa4bb59798a39cc19df6a3135444e6ab1112ba2d5ac7)
(k 7 11 0x4c4f12ac98ad44fd472daa45bd272d8d223c34bee8e3350251de2ad1521f68f28ceb31d5a3cd059884f8eea325e8b9e6a940c7c5688b294979e6a940c0c5595227a67528a541894a2ea54f85b58d3716a2d66a22e9f28cda54d442b7072ba2d5b11))))
(br 143
(br 68
(k 7 10 0x4fbae2e2d4a93341dd6a45d532d8c854d1622fb0c9429228b8775482b526648a33bad4a993c14798ee1fe2e6395b0ee2d51e4fcee4e23c9f12788a2ead22f3975c342ad1e4f879ad4549229f938aba7c2454a061919656a8f2b8cd244a912347ad45150a3cd525aaacee081569934d11e5495a55c8d8f03)
(k 6 10 0x9d8eeeb4449193b1519d89194c9d4a27256a3c47c9c9dac67731dd70d12b5284795c7731e47030b52a58e4c64f05))
(k 7 11 0x56bc51115a2b6723e523968ad78c1433642214888f9296762e4adad9d6910ad488a53ad42cd93c342455a1e290ab69a07748ae4515e224267668672d67748ab6463341b657212442b46d7892b26e426752c0c5685c95e56a465a11a8e922b9122a511a1e52aaf1922bc819dd22ad90846abca51222446dac891a2ab5e307)))))))
(br 121
(br 102
(br 128
(br 90
(k 6 12 0x484fe40cde9b13d2c8da206591b4d632d125195e8d107042d1c793f9b4894d9464554287127919f210e2bcf3478aa4c23693a4df22373749e469f)
(k 7 11 0x49a443f899c349dc84c2093a493340c55f6a12662862e7d87b41c5163645e429764ab422f471968195c7dc7c65ccd36518971421be3e81a6c8fa8cd62b4103313e5157da6c3b90e454f993a8c998fa45840c75f69749ae483840a6e2e28eaf8cb30ccc9ca7a5ac79a6aab172661ee4a26e2ec94e88d2545f9725692b330515f31ba09f526af))
(br 138
(br 90
(k 6 8 0x15147d0311e1b50ecb10ea10cb4c93e2b49b136cb908cb294a3a6ce214a8718c9f509fc7d92f438f993854d1d279092f10f4749d4293)
(k 7 11 0x24d321032d40c9356899112cb09738a4d4a4cc99c347da0445cfb40a74819f651e1e3ed2e9320e8b9f63b8a5c5ca3a2efb409fd42bf10fa788725e6621c25d4269515f6b907b21e6632c9b8b887264659174cd25549ee8e1c54a2643d9373315a5f9371740826c3684b3bb2d33470619983d937474cc1ca584cdad37173f85c95b331f496a6526af))
(k 7 10 0x2bd251bc15c7c9dc875f95e992462654a294af92c0c378b945c3436931133291325ac854a8184f56aa50fa97868499464da1ab544c7c8392e10e9940d0725a9094317052a1e1e83ccd7e4c53d0f98d899a04a5658772b4a11422b55240cccf70f40c4b42eacb2199c1d5e9d)))
(br 92
(br 138
(br 83
(k 6 10 0x8d202b51024991a36899c150a5ad24544f98dabc3b8ab28a9abed5a16aa54dc7c838a8a6a9ca927d0ef0da787d292852a63aa1)
(br 73
(k 7 11 0x90a63074bcbbcac43d972723a4155a4750a9911b28b27519030eecb87d3c1627d8291a0fa56c14a1308a523d5224e4d9bc24ecb4ba2c509f4f33315a0fa87146973483e9e68afb0ce434459f50e53e0e0cb524fa872be4eb5)
(k 7 9 0x16aab0813c9454ccda4348b2b26d5aa6c8fa8c509034d8b55591f518850ee7d2346d4b9ac41c4c91a7721d5647d4623c8d57b14458af21d464b9490871dd46529f494c350a26ca313651d32af2f68690391a5cdab1)))
(br 144
(k 7 9 0xa516b4d14b034343784bc1d1622d232920e476664762e4351d1f22652e6b26625d329348881a6ca31acda24f2326aa2c1cf95ac049e93d87827ab552cee1a2d43b9029708d3491b26d5e8f9b60224ca10a94988d57a6c5aaae0ea7)
(k 7 13 0x29c3e95a8dc0453898ac5013e89329d5b05162838b18784b8a783c9e031d2023145193382ac5019889189fc3d058ea1ab128a9990d51c04f6434a70fb8ea1ab11029aa1b014b88d22f3d0a791c14828b148c7b87c744bc3523392667d90547424ea30d47d4e5350521e83c758aa9048d3d14a43cee370d539230db1b20e7cc9e02b5)))
(br 87
(br 90
(k 7 11 0x1f283a74a728e51cfe41c95d1d2614b4728e9d29ce31511b7c893839471c62b0114a838711b4266959b68e7d8aac421e0226d6240c4854f0d52812ca68c936a7064a9e37017ccecac93e4384ca3c873e68e2b47ca0e8f26d9252883a2a41cf980cacad101838798aa6d2614acb26d62202f91f31b26d4f27)
(br 83
(k 6 14 0x909530f29427a91214a987be44849649992428c5324e653d19548c980849993014b9214354a23b018a88aa64a91029d1524eb144ea32c90da4893abf7cc6c8a9622053a275929b)
(br 98
(k 7 10 0x10123e93c151d16251e63151353267e43cbf989f28a82ecfc82a1f313e42a61ea511a49d4b1529c94828a5414c99292741d0343e8a24f05202829ec87be6724148d0875292682ac4186668128a809e62a7d0f993887c7552203310c998be67296865ccca308d65c3e2b17)
(br 88
(k 7 12 0x11721e828c99f9f48ea1a1930f414829933f3e8829927da2a4440e4a1972782832e4f0546481c968a40499c151708da1e999f517409ec979ca74a38832aa4750d9f9eca565aa43ea3a21e8da574f494ac94a26e8e30ccc52c5d7e22e5d0549ed3a2749936d1c8b8b4c5d0643a959715)
(br 78
(br 100
(k 6 10 0x13b9092d4855a4850f65a645163649d198293d46493ab47ca84cb8792183ccc98a060eecb8784ed27909ec97809f3251f224299c042c8d240a6e6317)
(k 7 9 0x4392e26e0f3310e21c974994b2523641d152da644094a204a58d8814d88aa04a58ec5c204a18a88ad945fd3d324547c8bf8aa4e4a0715fa4c8ca0e2055a7b99b1c2ac998a8a9484f641450c549fa628ac940f7478ac5cba13182a1f330f62632180c5d021338bc3d4acb))
(k 6 10 0x1391078191d309451b59321081529175081ec9b8b89ba3d3ca7a8ec710fa3b2d331513b2b5925f897405153e88aa3c56a5ac91f241c9740e428aafd3293))))))
(br 82
(br 90
(k 6 9 0x21e86c7c40e32137a899ca8a1e1ab103890f5127b21869194861ea722a1366587d50c55264651513665c853a40c9f29a9e93f191964fc55624942c67b1923e9ec8421562162fb8f87d50c554f27)
(k 7 10 0x93aa41163ec3e4f1509d1f66d8aa1c2c53a29e42c90a787a061f69d9970f40d3a2649d99681a749da9e4224c879f6a11624eb2c0e29d5252643c589b451d177da7597318aafc4761e81847531aec3c8fc9d034e849e07250cb47e1f1d5480a993a7ca77dc7d030a9988a958b2e2ac5))
(br 77
(k 7 11 0x7b48e0a9d2a44ec0c9395228f3149c43cfcdb15122203214e88090790a755a20e41cee4cd2f2703b93b2782a1a9158b24405425883ed1740a5d074e899196b112b4cdf68387f8ba862a10b1508553a7432e2ab198afc37926143150db012b88a95d3e20a83ac47ca0f0105d50a5a162809b59649c550e5ac1c4b11a60f555391540496be62e26a892030709380be592b5)
(br 72
(k 7 10 0xa79f7059690548c96c1d4ec50819ed3a20b2341d4e0fb96c158aad28a51c6527ec9928a72b448e72c514ec982ac48396280883912c74989d4051e3e53e40444be50753ad4266ad4e9294f49ec1d4e52453ced6212650c86020771961eb16589ca42a713a2730558ccc25aa72e8de41d272912e29c53a5e43015f8829ec9693918e53d861e80c8c498a796c1d8b1d)
(k 6 10 0x1b527151155488ab2d62c71010fb4083ea4c204fefb3cc554206d49c55622c47da0e3ee2aa14eafc1ec55c1d0a2053a29c40a74b18a84c65b1541d52c5)))))))
(br 139
(br 102
(br 128
(br 100
(k 6 10 0x26c27a752247f4dad44b9232774d4fab43e48927c3498e762b53b26e3e50a9c13f3d4290d2b5070fe9b50acc29d1a14f1b4389d9fd3eaf)
(br 64
(k 6 8 0x1ac7f4d87f21d46b919621499b2d461bd5a1ac3d9fd42bf09d1ac7f4285f9ac3c5219d9fd4222596b30cb438cb318a3a67713d818c7b1ea7431a54d64cc3dd2c7c9664d9214e49b3dcecfeaf)
(k 7 11 0x29c5f9667b1725f94e28566870fe9f1963e50727ab34293b06b59a845ab2d36146b912a26d421373b3facc2848abf1365093aaf3d85a95a59cec4ed66954fd1c4b8a132d7e47c2fe424aa854e2e42b49b9dacc1fd42bf3d8950b3509fd3f231221c56a14993acd0a26e3e13351936b90894dad5966f)))
(br 123
(k 7 10 0x12d78a7c0e275438eb26c3e5226498c8799287538772b43f88597a6c4bd2b50d498aa853eb51963e515438670de913247f4b8871d64d9bc7cb254eb90a51f8a66588ebec56a2c9b136cb37878ab41fd5a48a84f60b63d9dc3da849d94d3ebf)
(br 83
(br 79
(k 5 8 0x166759521d741308bf325221d7291131550c348da469d91b2d4c93b90af9)
(k 7 10 0x913ec87c8c2d52248e1e8d0fe56a1e48a9486a0e15f079483e6767711aaf9ea3ec911a6492948841e3b1b166fb21a5a966eb4287f09b839f2bf0f19ca8e87a3489907a59298db265a3ee3e6f16b289e23e507a384b4a1a86370722afb8e83fbeca394af941d224eca32d65d2366f15e50a961e4b4a14ec9e894c1d3d8dabd9287))
(k 7 10 0x10d23e4c5961f6b343c28e6a8fab49f5085a97256cb47dc7c569362b47ca7e96af21e1ed5a52ceb4f8a5936ad8388ed242fcad9ca0453e3a56cd5f6a13fc544f8389022b5e21f68143d427f0817ca7d660639694307196508a140bec8abe57e2564acc620499a8e7b5686364c1c98921267318793e64be55e9d))))
(br 92
(br 138
(br 85
(k 6 9 0x51c7bcac968469dd970f0eead26a57891a423d65c047ba1e12e459f45aa3603311524287f10a3cc066a1e52d47ccb21e85378a152c74214de1467741e8e4461e47c909dc27a9aa927f3cc455aeb)
(br 63
(k 7 11 0x4e4ad10f2b5323894b21e56bed032d04b1f6819c87b8790780a842b501a5a36af16b14388bee1e26d1f446033108ba18b5d3d018d91f09ba3a864b69e852929a87940a85f71d1464d89b2848d1424d9d6721ee1e222790774452e5198d5aeb)
(br 151
(k 5 9 0x758eb9591f32cb13de3a56a5c32e3a95a1c9889b22d5a2863aa7)
(k 7 11 0x2bc284af999d697065c74eb4b875162cb4d9bc25e225095e4d91d65a1c21d464d88b444af5684b5f6878781d5973d0db3180961237492bc51ed28da66cb8e842a9d0f2b5d64cceb1dc3ad2f111364b93343b2c6286d58abf0e531362d4a10f29b1eea389b99a8d0e3145193650ac55e484a314656bdc3695ab14b90f404a496130a431d2b54e69))))
(br 150
(br 98
(k 6 8 0x25483a5c83887a9cab28e22851233ad075390757a444b897a054726283c450e254f620f4748c87c4556a9)
(k 7 12 0x49c4467b1b26cfb0fe48bac758eb99c4c4687d9d6b34287748ca47ca0e46c7ccee7a3e4326370794a1c8395a2356a20e4f5f24b9fd226311d43d0a4a4a148aac32d363ec9b3ad4e48546474912b4c94b8a30f948a9c48a5c53b24c61f695a5c95be50e21e95865a444ed4f26a1592f90a39c43b8a6c942bad56f7))
(br 144
(k 7 11 0x235533d0ada6a3a53d1d3ae7b0708da39929e825c872ad928eabe0ec504dcecee8f99626cab1573b2223bbac9890e999d69d956cb9e82a54b3b8ebdc5a94b3693141eba41d5a11a4ecf22a8b35aabc4b94f1664bc9cd6cb9e84d93d26d663dcec8f84dcc59629c9b9d9b69a41cb326650a5c4ba445a676659b63b01)
(br 90
(k 7 9 0x4c60a1d55186ccc938ab7593b49c21556eb86a233d0eb888888489bcab75cf452d461af7166988de3e5314390714f310a79ea624f64eb3b89231f259cec43857a451a4ccc4fe4c4f72631b24659ce55701)
(k 7 10 0x2c4f7404828f78ecc49ea0b23064ac4c55784d9bcab29cb186bac58a023dd010813267b059889ec164613d58c144f54f0d21a49e7b015982ccc99eac440929558817b8814d46f58c35d68523e2cd1a41c41e364ee1f3d4395d4450521e4c6731d6289cc351d44450a1a7ca228708788a1a8eaadeea9)))))
(br 117
(br 98
(br 85
(k 6 10 0x12d2bc8f8a3abd1f909e44852d4561e568610ef2164a747c9473de5a8aa142bc2a947989de1e0a6f747c438f6af23e7b9215068e778eaa41fd476481dd5e96b260ef1)
(br 87
(k 6 9 0x2c4488f146b241fc9c9e29530a0490a2a78a941525d1968113ac98289ea048aa944eb25f20cd5183a1c485513c55a488a91534725a9ca060a0ef474e5f27b)
(k 7 11 0x23a8523e2451d1394855d8e9bd96a911f1eceead14a2147f15a773d822ac4de32d0ea30204c92aa1469294fe1a4998693fa148eb2cde4b48a9e2968654f672850857c9477db2d0eb30a7cb4823e5235aca6154692d694a44ee1232d838a3aa67728ea9cb429ced0ea7)))
(br 90
(k 7 12 0x25e446a626ca3a3a1c98a22ab1571f23e2ac1474750a1c55abc56a7e2a9d08ac453628e64c150d6588310d65a1d5e51caf47c86a853eb10a1438b5a1d36111569dd56245112c488ab44965ea14fbdc838919e89edacba9a8918887d22a711753e444468e2589124d3786f22a9f528b124454d4621b51525558da0e873490f0a94e666872d68894a8fa7e320b68924437a1444d127746c96c1d56a7)
(k 7 11 0x27c2953e9d083244f64394747d3eaf23221c91a7e0a51ca128caf0fa8ea1a9f1f61be1a919c8444a52ba3e4168e9f54883142829ec9aa221646da392b52a1c4354251e0a97a7e2ab1041cad3193e65abc254a183a3eab4e89d4443093b210ee9784bab4a6ab7b9074445688765c14196958e882cf427d665084fbed534ac750b3907d8893b47e3a4e53382bc562c9)))
(br 137
(k 7 12 0x11f55899c1d5e9d1072465a908912bd1f4cde2a709ba3a6629c2da7caf122ab4a51f4cde2b11e2568f1274915395727296a447c94b2155bdc4d8872c44da7637889414f931a9e6626c44aad218f89b10e21d36294c92b54e69136184854f9fc51aadeeb5042a1c41646919ca4248c88a3f05535e229cb31eeab10753a465a4c4a5acc90be41ecab908871ecab96c1d5ec5)
(br 142
(br 100
(k 6 10 0x3dc7ba5c43d62b313a629ee83cb45589ec6d4e6293d7b84eaacb30ab4ea6c3687326d0749c55a5d3aaf80c8457857c052e52842ac44d8ad57c0566f1)
(br 98
(k 6 9 0x11522aa3484878b39c8a990cec28e2a90b2c41c81428814e897a043da0f4754cb4416724eccb90a5a83a444ce722065a2062a49c9709f40c5602157214b60eaf24232e2aa5)
(k 7 12 0xaf13e57c0478a2a25d15a793ea73dc48ab44ec9112e59bc60226c6b3dc7da9c8d9f67f8aa842bc8aa0ea127cba4b4de0b382ccc4c5e3013dc5093657c55029d12e285663dc972cd3a20b6b1ec974887f06340936a12be2a136aba8459cec8aabde2b11ee4a4f7788af21e3ecfea18aa941d4a18a8a57b9151674710157966812953a13ea5152989673907ba8cde4153643d5e3ed0f52c5562cb)))
(br 147
(br 82
(k 7 13 0x10eb51465ac44cb057a231510f0f2449f5f84fc55969d15a879223c592105115aa9c27ab5252f109f65c55f62a2b521f1586ac41524f6424ae2af95799688b140f6bf13eb5508b53149b0f64fafcad888872fd96f7)
(br 72
(k 6 9 0xf7404b10fba490157880abab588831c0431bdd9696cc4658cb4ac8c53850bdc94a9c7b94e51d0e4fa757e09f5f936f708931a9d6af9)
(br 87
(k 7 10 0x28e40c142c93ef90cb2d62b113245696a27b1b21d92a712e32cc99885aa7c65c3e2ab107d0cb99946871ee0a46c7b0712a4a63ea7df2c507d6489d2d44389d3d9544695a4e9a56648464a743ead5f22649aa66792041ee8eb5a6a55222408b1314a67d0992349d659a62a12165a649512b10acb1ed8a8d11ab52aa136b58883bb2c9b64a766301)
(k 7 10 0x275ee45602871524051536a429f06b809ee538f721b015096228e80c44284cb80a1d3abf13a5389d58b247ba02969153dc98c06221ee892c4599f28a9d47c96698888cc47b01166c943838a9c9886d3eac53eb5))))
(br 152
(br 87
(k 7 12 0x2d487915528915a8912d4f164a9c2cc9bb5a22528811e259256635f91543d9646c9b32d929d13d8789e93b058aac44852d4899219240a74a91924092b489532d16240953158288288164a74a9272857c92b0ab64a570778b142656a0c9aec8515368b110a489e2c513e558c6b516a78b24fa0feb522a4d48178b1478b251a20b394548da76f10658f616557438ac448d8659367325e4278b253b01)
(k 7 9 0x22b0122af710a405e28a962444874eafc2149ea52912364f6429d55962c920296a2a2233b48dee1970146c65ccc1fc9f8899715b589d2c42c67242a4301152f7aaad43dd6a3de42788fb8f8aec3c43d7e50c87cf56b158890f3dcf12564fa1e1ee8327d0f5fc550a18a4ec3c2253e87c545456a90a2a4acc94b88527521257155fbdd96a5))
(k 7 13 0x2fc78ac478c0478a723c602c513d539056284e91b3fad4408d33914e4e86930c842b4fef180acc64843b254e2d53929a9e90264c86022a440ce44e9532162be44cd6a29ea27c8a94642a5630d878a90894f49ed461a5064a2a30d05f8fccb0e231a14a941cf622b57b853cf42fca74f56a4e8bf39952f7908495215fbdde2a5))))))))
(br 85
(br 90
(br 117
(k 7 11 0x4b5492470523683a1f1120e2268794991c149ec4491c354eb12764b50f91c7c5892f41e8e162a74f90d4455a3e41c4b153c8c9ea86a393183c461f151228782165b0f7c830cb61a11e348fa389632313e56cbe2a1dc2a48fc36a296a44488fa47c775392f4da7c8f9f254c3c1849a92faecf52d47b244f91648c86cb5353bab622f7)
(br 137
(k 6 9 0x40c448ad222896388790f4e61a892954f1f26241ca758c54a4a5a54a422c5218a8a519256a2456a6a48e5b0788931214a0a6290cec26d3e64c45f2f7)
(br 92
(k 7 11 0x9dc8d0543c48e5a14a7390a23072625294f1f090c0c4869f07a38614450795853c8c2be7a98c461e247210f31156c548692b2b62a40c2b643159192321e56c543bc1d31064cf54b3b8880ca3bcee5b0f4450d257157cbdc8a89ac54246bb318891b41d2b22a8d0ef0d7c90726a90a34ad13b90cf42433b53c364701)
(k 6 10 0x1051630720f1524688823cb32b8abdc8881c62b1183a3e9189d48c63c46370120e47e1e8a915445ee21a87a9c8690f21a9eb2622f79da9446e2a7c94783898a770147901223153e596af))))
(br 83
(br 92
(k 7 9 0x15b2d09ac760ea120e869f221b39758f705983cb458a2250c563a23e8da4715808435d64ed673928e888a0c8e1a24d1106fa7c8df32d87a1425b0f8390510f94cb494c85d6215f23e44b64688bac49a221d65b07458973e4286369094b96c1cc691)
(br 100
(k 7 8 0x83c843e6231b1424bc74889397c92d4e513132420d32188a9486907988a525c9692950c1e3a3e52d4841132d7bda49088941e5b1189a4448e0a1f49d4b60e4463a2b49d2527bcb51f1162927d489214ec4626f1)
(k 7 11 0x89274569624754750c5447e46a3bc4474ad78891c05114ea6c80a224e9114048da429714296893444a190c1e3a4e52d484f125a25ea1c46530713994be43c6228989a44a3915484f113b1d50ab128450a763a27491a22f1568214a6a1c451f46c8fa8f1325288a3b0748bac41d0a4e87ca1442c1cad898f15292d047e2a7123e969861e56a7443d1325b078e9f2853c5d6c5)))
(br 146
(br 99
(k 7 10 0x3dc7baa4f122a7b8b3a3844a747bbc451d43153ec4c5087f4c91d3c95232464cc51d4ea6c87a026490f406627c8f94462aaf14244d1118b05a38c53dc9d3c63a64bac13aaf0eb3f8ae934d84dcc480a1b1d6587ba3b233e486a3e7bbad4291)
(k 7 12 0x10129443cf74e8f7549013dde31d0a18090522a4bc44a54e8879ed1558abc0ae4bc7c81ac5220893b92f1f23ab10992563b01788989d68791381ca42b92e224af0f69b3acef1f07b25cf957c053ac9152112f70f7968f12a622878991d3244e9530f5287d28e5320687cf44566e4ba8f2b08dc050343d1faf88dbe676a39dd5e152325e3051314853a54c3dd6c5))
(br 76
(br 138
(k 6 9 0x31c9f4050f21e25ead43c3ed1d8f1314a414f743d9628450abc3a9269b63c7441cf73b9162632d878971dd5a4144168ead20e7b9431d63bac475428083e61f2d26a90c7490ab4c2b9)
(k 7 12 0x2bc48e0aeb09d8ca0a46d0f3de3aa923e3ad8a1235cc3c75c75ee18a64d74af4e95224d1f3dd232d0cb4e851dd62e4274e71d3ad270714a5cc0d8a2464ecc41f291ae93b3b107ae9234bc76024c48392d91c742961f3b0a79dca683bac27aa59dc0c40d8a648f93ad8f137bc8412f015788da43018e9051d70723a90c042431d89bdd92404af3ac7bc4c48d628f9ee48d1f80c758ef1))
(br 160
(br 120
(k 6 7 0x56c4c5890762bac7ba02588b13ac74315ee8e9d652a2c4058e1138eb1d622c48e89589bdc2563b0164857c1d012271114789c158a7d)
(k 7 12 0xb947c759924e50313d41eba81a94eb192975cbdc7b9395761e2be0ec5101414fa2c44b9663ddd6b986886ac4c522626e46192a175bde3a0c3073251f0eb6484aa1a43df26f5cbdc88a263ae0ec596a144b9d64484a9971d588c706f3a87712d7ca226f8787121e6f20e4b984839d63ab97b882a433d1231be1e579073de272d1d63ae1e2431114b0f7b890c452d1ee8b83c758aa9))
(br 69
(br 174
(k 7 10 0x2e483901456571d3ad130b9476862e48ac765693041ca58e95ab989bdc89a2264875b1c81ae52640d621263fc7449ab42863a3ad5ac78a88ec1c42c4d036291d08aab60645656b922a32622eb7bcbc438ee3ad261dcad5c9030b994a3b0f588b98091314a3b90f0f628899d72922687b158e1e2a523a27622eb089899d6c7064baca58eb1475ae5ef3b)
(k 7 11 0x4392ec910a50b1c94a0e2e6024b58a246a18a891c1de22024be2ab9819fc43d018e9d63ad8e41ca521e83bad8a21e4ae2a871dc818eb8a903406429711512d8ea032143e862032143e47075ca4c173294d6261730d1217cc4c3c59252c767612d485730d1036292b5cc565ef7))
(k 7 11 0x1d70520a9108ea470f3ae0a9d20af121e8e9518284f51d30b249ea262be0e14b47819e64278b148d8c924d3513b3b908f113b210ee4bae6461929712f2127665bc63b012268690d27689be642227390f65292f213c63af710f3de3a51d5e3dc4395e5915e9f0a4c04b18e9d677628f70f71e52624d5e1e485439642c50a5091a4841fe47014b926775c82570538a74ad10a185264eac491a5e8ea858f15)))))))
(br 79
(br 102
(br 128
(k 6 9 0x21f4d09d43e62bf2bc9294eb30912857e5796646d4f1d21e204c92cc64a9c29c938d89349e1ab59dbe440d16538a0d6c939ef035f83fc94a75991f1370329e3dca74dd7c8686d92ced6b23)
(k 7 11 0x2ce36759848d93b91a44758f9216770f099496061235f95f0d11649d7e57c0d2643c96a1e4859248842acd430d53ca45045aa95238193b2bca70a791ad61b1f0538935656aa1978ad12149ad453a52a19192f07f24e5e58e473716b478189929c49a42b57cc5444e3a8692543491c0c262a79dc3d7e44d0d12f7591f988759372f50c543ae5a4c6268692b8abe56af7))
(br 90
(br 117
(k 7 12 0xa3c450d0c21e62251d2f50c548887c984829c428f3d2b4f3118aa748887d82a1a43542b123228f7121e8da3e91d7c8f842a3e710e254c6454d167b3b88896a46a17c8496234728e9dc3d130e2a191f2382a9c2a428a8596be61e868a1162508b115aa1a2c8c958b14d87d5692d50cbe2a27a4dcbc9183aa6c208faad97d7c8f89b2b64e26c3aab65f7114e27a8f3283ed14ee28a7d56cee22f7)
(br 82
(k 7 9 0x2770d11b43e771111b88927869272334781ac44852740d3613b87c45f71f0fba38a6a4e4e1c493a854e40c1fd42f924f1143c540712a67b117d9032fca195840e5e874d881c8490aa30d13a2c551868a72fc9b9ec4676f7)
(k 7 12 0x414828f72c4a728c8c9693a86882d1cae83b9653a86cee02f9115889f215e4648dee1b43e602c94991512264be54e21a1b4fb23588f70a988a0b1511a46cfa369233f8c949c0420a88c9d1536ac6629b09b3684dc8e3e29c4c4a17d8fb3e871284a720ab14dd1c508ee53962284fb238a84d945244959f49b9dbe44e84b22cfa454b125a754dc8def1322a137152ce0a21e9389b8dcec95c55f2af)))
(br 98
(br 87
(k 6 8 0x3c44ecf66591b13b21257157c91582d3c4ae0a32c9492782d2c7ca2b2ba39213c447de293c150313a54be67725)
(br 82
(k 6 11 0xfb09124327454a987a4c8ab2c27a8aa4f254e95222c4e9533b7b93b7888daa4a2bc5157dc44a3891c847dca64e2428b14588bec4866e939217bc967703)
(k 7 10 0x4e9e31122a28f1558c0c4bd238a94e851624e87f16280a22a3088bee2a59c3d0a43d053ec7dc45521e2225531122a2229d7ca1626870fb82888cbd2e445059890344480a0b4f9189ca5b05444aecc453c8e264e5214b47b94f2312d82a0224d537da5e3a91)))
(br 95
(br 82
(k 6 10 0x24e49de2fb081a451123693bc5f69d0fb78ac43c90a5893a49888c9e4a21e24c9d93d1df7150a14450313b3b9291d09d9dc448ea4f157dbdc7da762369da4d224350f22a87bed0aa7)
(k 7 9 0x404f7043652f950a9c8890544662445f232e469d21e86a0a2762220b4f91ac42154e127154043dbdd4222282a4698a45629b0a15393a43c9d1f71528a36bc56222a7ba84b14d8f72c48da1e4e963311628096b273257bc8d231d))
(br 100
(br 88
(k 7 11 0x75a0a7d0b307d939eeeb7dc7448d13828879ee255d6fb4163a86892c0c29cda574fb05a2a44474f649e4a245f6232fb758488fb2713192abca53ad961113ebad5a9d0fb9489dbde3a3ed258184395f1d8091d44ceb13a3e8da8706da29d7290759f6ba928a53adf73b888898af32e3b4f226a713a3ec960af1)
(k 6 8 0x7ba749b14e1131178a942229d7d92109d9d9f7117bbac3c4854d94eb3094c0c4c64a3ec1425ceb4cab53a1b456bc43d9279d89956a7602af))
(br 88
(k 7 12 0xfb2bc8e8fb1f71d1f60a86bac8ea1aa2a4480a068c898abc93bae0a9d024a6d82a1b274d91d4c55e40c93bed4a21a82c9dd6a90da405114895e0da3facd238e94749c9387d91c15d6f103fa4f477d8a926226505939b53606d43d3292d1d5e10fa3d7449e0b4f08fa4e7da3bedd64942146da3bed4b15)
(k 6 9 0x4049d1324ebac1478abed3aa52761f2818a11f47787c5532105a3a648294a244a39845947c7d88c953aaf)))))))
(br 73
(br 157
(br 83
(br 117
(k 7 10 0x5c98a5abe5190912a57215af75ac449e8b58ca1f0516a668b5214cd34905a288fad4cd8ca0c464ad141568b5336331f868a9244b5828b516c4495c56a3c6286d5a99a6787d6c4158a6685163e96c44368a92851e33c656afb)
(br 82
(k 6 8 0x3243263a7cc3c6492748c843dd3d889514861a27b114351927b2187ad413d54636911221b593218683690a8f92c8ebee1ecd)
(k 7 12 0x2fc9b21a80b34406423dcc5549015a90166cc45a886a8616a64c145ac36b7274890f24e8782dab50f266c991c34256470166a2421a895a9295f8bf324aaa02b54d90d4645490b0f18a9486d214b580c6d5e06396aba5d1f48d09127b0f96a148688d2161e51602b527a26cea87aa5723241c5922d49eb25230d145556370111242c3d9af9)))
(br 90
(k 7 11 0x12298c148c881cf6223ae0a3acaea94638cb2fc9b25e8993cce1ab110f889232944e58eeb8692782c7c0cd96be61e192a521e64be61a3e531106648c9868c9215032a67aa50c918464c9ca965bae22f70bf21e4e21f5d4166210393a6c15cfe81ae40f29b36b364646c4dc9c13711938af87893a6e375d136137271371b57c3424f0d4db35f301)
(br 125
(k 6 9 0x3ac52ab4788a51197891943bad96b127226e5a6683e53685334a9478a53e50eb919a448f72c66243df2222913343de3af110a66c3d4abf)
(br 76
(k 7 10 0x2ba7c8af36c845891d5f95ef10b12fcad7885c98f23968c72246392299c8cf9162eb93c144485fb36461e3191ee62c854b030989b4eb829f22e4759f2af968af06d0daa52cafc57b1e4232c474da7cb1d5217e8547d9b0f)
(br 69
(k 6 12 0x15252ae42023bc9c912168a5485c9d705436723ade2b1086a44434f748846a460335508489ec89202949dcf7568b912782a44f158afc1129109532e0a86bad62c7)
(k 7 11 0xcd2a44e9524a97eaf122b110575922048c35d6cb5895a10d4d55acd5f8b12a43dafd7249cc720b3120aeb0958cbe55f330791212ca747bbc54a244cd2957218a7b94abf5688731ceb0ee368c6912224960680863bae0a9d0c7919d652bc56229493a36f93ac62a02336665711b7c9d6870f6758c57cb1d5e7d))))))
(br 145
(br 117
(k 7 9 0x2e42c6562855ab50b54c895ae450ad4eaf90b91497bad4ea94c443dd6a9587716b3d539970f172589153355a43cad4656b0d1655258a569334557217262a5c1f596c758851e227711ec75a8515725a99ca318a5c96a56a3d4f05)
(br 102
(k 6 11 0x25c4861a80a9c4a61a26e7f19e2a43d331fe027b90d0c7014b89e95b1b22c9b53ae41d490a1f2986a0640dee1bc7ba2ca780afc80826e4250c5501339ee0da755354eb5)
(br 92
(br 90
(k 5 7 0x3ba6c32cee5f0774d9073dcbf5f20e8aa1b4d29e9395a99115889154e60305)
(k 7 13 0x11d58d2726c93ccc86a0281d3c40e528ea0a29c97132a79fc25d2740e7a4a494d3e1a559092912f3309398d29ada9e5a25282ab431a0a7d2523e60aa7a2a4414f059c88b26429e4dbe4b245a9e5a8524e1328297e8526d4e11665d8c65c9c9b998b10c70119629ca1268a1869053e9054b55a610971dd163e9e69f1514e1f2a73a93329e0aa9))
(k 7 11 0xcb2b4a718a2857e752424b60e4861e9918a5f94f0518e20696a644b652a7629294151b4cc81dad7e43456a6440ed7055a858ca5972717e2b4b13e88eaa448952b12b53224454b1cc95392153456a6480c14588c740e02c91321660b315aa6c83a1e78897484f14563a314538a78aafcad24240de2c912787992b5a68bf2b456a2c87922484f164a9e520c9a6a7b212430f062c86068ac9c8ac7532a5))))
(br 151
(br 117
(k 7 10 0x2c443ad432d624ad7225a99568832ca266d32b2b56a075658c750ad5f31507ba1e4a12ea8bed6256854d0496bed723dc3ab1c2249b1964d9533d7ba1d6b1118a56888d14f14556213721455724b5110758898f155ac1c8a898c758a3155a15b155c8196c7308ad88c556a41c5a82d5932765a1c1b55a9723a628959648365b1d6305)
(br 102
(k 6 8 0x9394278ab45091f98ad44854b03096c9d6a32d1b4b8cb21d29528f7173297cc34818755c87bb2d39050a1def2b5a91b3dc5ac0d5b15)
(br 92
(k 7 12 0x8691d9688da56474ad7d98d2215b0d9090554a5c5a92181854c84b586a943dcc5889293dd3386be428b1148493d6d5a4b63a40d360b5a2a3b2195c1c8390799886cce722347d0b233ad6561336941c1f563058e881a5a82a2ca924288ad55b15)
(k 7 11 0xa922ab11117ba2ab51117ba4216afb8d85acae2aa517e589050da755a95a26658ad592111788cb90836a1c995ab254a0cb7ba53111ee94a22adc1c589ee16b7110f6932e662c4ad29d2d94c34839362d45ac46b67dc15232705895a54c345491695997050ad2c441522a962836a457efb4b8ad2c463bde2a484c712990a5a8aa2c62a2a31def2b838788f158b24c50f17dafd4b1d))))
(br 117
(br 130
(k 6 8 0xb165c550725a2c68a2e4579e62b2b0a9629621225cca65a29cb58883250e33ac458ad597270549bc54ac58a22b314a44c840d6d4f2d5c8ad984b11e56a1dd970f)
(k 7 11 0x12b0b1658b994bec2856a5c8759983bae450ad64e142b516aaf95be428d8a6585c962fb9482655e4f54e65c844c95e32d555acb429c489dd7227aa757ca5f30f15e244f1122b9538c58ec1c5689ea5aa75c91f4ac4ec9c1ddf32d5a8539f6b106d96a5693ad50e172a73ee5311))
(br 125
(br 147
(k 6 10 0x2e4ea1a532142b92c46d43c542c4da455324650ea51122fcda52852afc52b14b98aca43d847ad491448b108f2c56a9b09a3aae62b050c59e8b996851afc54ae430ad62a0c250ad632f9)
(k 7 11 0x3c5151155f905445155aa6c8894a25b0f7c94f07ca1e9e7d234ad8aae417e37936751015aa1e2acd07326cf625247a14790eaa90a95c97ecd12b5c97e2fcda8707f5c97e9b8a854c3c50962948f12853228c6d1fd0f43c554b1d))
(br 149
(k 7 10 0x113010cb999ee3c4a13dd321e29940e531510e8ea6311262242998ec1c5aa5a78848c9d12838b11629b2bc4ca66b90f2579014c572b58ac142e5524164e07d4794ab51052656aaf1323e87d5aae62a0fa4c83ac85015ac559af9)
(k 7 12 0x4cd032027ca0a88a0727107998fa0ae63ccc7d8290740d32af090a5aaf83853c747cb348eabe1e31c455f288a0abf1055fa9c82ad64e0cd4c866ca4d6af81d6c809158291920b158387d19a9911582ad6069b0a54747cb346391d3bd3e1e16b114164e0da8ac042963b0f0b987be40ceb54d8f9153155cc1666cb)))))))
(br 145
(br 55
(br 101
(k 6 7 0x1e2b1294a78a7c052eb905cc052ecd0b54483fae466ad60251d629b0975c96a11d54c158a31d62eb)
(br 129
(k 5 7 0xad2c4bf11eb517ea51474056a9b1ee808ad4057e40566cd)
(br 136
(k 6 8 0xad2c4a90f242952b90f73155226d632524e49d2240493a46962fca50e64a64eb98d89112254ae5362c4214a98792d48ae5d6a72267589b09b2b5ef1314eebaf893a6c53bae0ab5)
(br 143
(k 6 7 0x172f70b57bbac3ad8a4057297101202f75c8773dd6a9b06b89882a02b920a80ad5364750f2be8ec35d6a7)
(br 150
(k 7 10 0xad29c53afc5f94eb520a29e26c51224153a29d152268abdd6a9b0a7a460a20491878f71ee9b29d6aeb16a569072fd3a7b90743c9953b342a459c1d8a4cc4da0e3ae1f417b92729f1352c234ea3190f4c90f94c6c82a1a8989194a6ca3a721b47727a8187bad4eb9)
(k 7 10 0xc50f751ae44048abdd46bf1059c9158ea02b314f44c8ea1a475014ca53273593922b1d4063653c2e4b182cf5d6a714e2d4939eebf31493a26a74891540480a2af74d8122a782b14b57590522ab110d9390d75907908ad4762aa723a4760e28eb58abdd7277))))))
(br 76
(k 6 12 0x2c41dd464b4429971d294eb4bb144e936b31034755a404a90fead4d832e0ab108ad260aad75b1c96a4e4554a4b5154dafc11a40cdb01908ad4750f133938cb40e9f018aae456887bdd7ecd)
(k 7 11 0x13b49c4350556850ac4ad4bbac1969da3d665fb345191e41496997294bae4638b931d4604eced4163ab51e324a12e52e2c4c50cda0bdd7e7d06741cc73f8a93c483b1466c045897ef7a085997ea119a5c8ad75cb463cec14a5c95cbf9392e2c58ecb99a2c3acee3ad1d4b82451eeb13a9b638669374731d661464ba44a51ee4b8fa9b5889b294286027bb357f25)))
(br 151
(br 83
(br 136
(k 6 10 0x1e2fb15246d3b5aa0c83a2617e45c9eb613daabde767da36910f19e98a8a9ef1d06d4893a5a91b16af7ae8912d64e1b5e2c9)
(k 7 10 0x2d4cd24448a044e52733666225eec917e3c58a1b5725a883afcc54893b2328b26d92244448ea3e50748ad43a90748ae43696ac92dcb41730d599f2a3862a04f12367bd245994b3b8e889a1b3b3ec7cc6d22851f658883b34a3a2b135a93951c83ae4ea17f0d41d2222abf11545c1e3a33592a1))
(br 88
(k 7 11 0x1f67bc74488b39cc34465f624e78ccc4db260a86cec3c49d8c89d8a883a74f11ef158e889c5445672b586a845a8b5a2854becb58d848a250d2d64e4a53d51de212b4dad62a3ecc70eb4ed6a9b7bc442ce0a928c951e221ef398683e8dab98ac0c3ee3a8692224e819b4eb2953a414294eb1b6bb114356a474eb78886a8436a6c3ae569d256a511682c762acb)
(k 7 11 0x14abf0eb2654265acc81898a6ca5659351f50d335420da9b0b4a5a9b75d1e22b509b5a9722d499a86722e63a7f1329993324465915485332c8cb48a957e4e44152264c9c444a141c556a9d111359d640d114d83090d4451535a5c40e2a2528ac74fe20f414ccfb3aa6d720db1143441c54509528ab1c27506207214351524e9d96b75c44ea9b5abdc13a48afccb5287d98f115488aa14cb0fb54c4566c5)))
(br 83
(br 141
(k 5 11 0xeb4f4669229ca1e64be41725ac44ee5f8cd2d53626e62335125985ac442d53666b25f301)
(k 7 11 0xf716a629923e642244c52d439a72c97bc4c6482a5d71d16ac98293319b1d1f24494a910894896ac98691d1d63e57e448b5314a69105b26d3a225223dd6ac98886696ab30b588be6032723a4053d9395d4e4cd14b271d6529122b2e886c9c54c756227aeb3e44f63aa5428eb2428e8f93aca593d0c7c8c57587152a14a631462c4436b244f58aeb1525c9115abec758eb16e7a8ca151f0f))
(br 123
(k 5 9 0xb52223c63a0eb479123ad43115a840c751154b1c444f15890d26252c75115c90d40480c456a9b)
(br 98
(k 6 9 0xc73e4167218ec04152b38e93d13a54d1cc9295f30f075abd222bde24cd3a2bd5305152485273c4a992863aa5f711)
(br 88
(k 7 11 0x999f71d0fb8ea8422c7dce63a224eb86a441d656d2593b2e22528a12bccb24e9b64a74a909b3699224f5d0db47103529d73d88ad44ea7a266c98293d51e22193331674706d5f86d65967011479387b1d6cb99bee3af1)
(k 7 9 0x3247da9432532af08eb1e1e21e28592af21e408b564b1df2196af2d60b331127c8908fe9b5c85093abf2362264e9b5a865a36f916a5f9960eec93d85ac44c97ca755e4344a9424cc848ebc43f9125088528536cd14249d1b4dad56701)))))))))))))
(br 123
(br 79
(br 95
(br 129
(br 97
(k 6 10 0x90a229121489ad96cb9921277110ea4cc8eb68b13b48cce45d230db1fab890a4b3b47de69b22a1225acee2216a48ade2efb)
(br 102
(k 6 10 0xb586cfd4d4549d9374954b113e495880a6e3e4acb58a89daec529129b92bcc22d5a504404db0940c8c2d892d0d162253717)
(k 7 12 0x12148d1722e91ad45a9f6928a1a2c9b09792a02fb8ba440b592bee2e48436c948aa4292c5c38892c44a11767124ab1aead48887893a3686d1e56b5d92bee76a50a59d92b162a693256a2c3eaec9b91852ceca18919f4a59baec9b7982c66b4d47e2f090fb52836923091329bc8646f5)))
(br 162
(br 136
(k 6 10 0x54d4b3ec424cd1ecbb918334a3234d94b93d7c49cc3a19f691ca41e62a4954a30d257c89bcd4f9a58f526c2ea44a52d49b92187a3a7d16aad16a92b34f73b)
(k 7 12 0x49c4bcac25e3a474f34d99a0db3561c7c3ed423ce3e28442942a716250ad4fb9d8f30795aa4c4c9f65aa143e8fb8ea85364943e4f2b526aa16682064749079809e24dd033b0f31f123bf8f9a1a85871523e4ee5622a52cec9b7983d66222d3b2ee6f3513279cad2191c24849ea33523958f51e61c4419e52650a964216b3b0b529d019db35f30f))
(br 173
(br 136
(k 6 10 0x75121919234d9354864f5f0f2ab99a314a55191d23af14b4cd4885f2945299a489ed6a454a514a2ba7d294915a909569ee4216ac313a5aa9496a442db35f33b)
(k 7 11 0x9b242c3334939364294266a431d0b59d9e62d50a2d51d5088ec7c539f64d5213e56b3b5285a96c5aa859a0b58f96c3c4815196a8516a47642a161c54486768e941265253e59a24448e77217ac3c4ad0a8f8b19d828e6a853d6464852b0734ec9b95a15e709))
(br 184
(br 139
(k 7 12 0x214a110b3111550a62c3125434f913b1193892ce6623ed213c63a9113153c249288553a942854ecd0854d8409b4856188891193a134314298a3afb11f8ea134b0f67c8f13693b3b4884ed4e912859a53)
(br 149
(k 5 8 0x8acc486a449884962ab59da947893b3ee2b1d21a142b58a93b87b349d87326c52cede709)
(k 7 12 0x10f05a99a7593c4418715426920e2b588a3f4b098a949b8fbcc8688496a538892764aa588909495375ce2a1230d0795a93a4899b117c886b3452c851d053a94cdaecc54312248490ad490c254a3e59b37878a74244258e1b642425315aa6c4464a84a4444a2ac32420db216190f0db21539272ed154d50d5aa963f3b1ea22b3b8e93b3d41e49122ab59dc7e6afb)))
(br 41
(br 206
(k 7 12 0x137137849217a99a3d537458a13d51f4dc8c889099186d8b92345e3f4b2128a9314566e3c48533466ad488a1216a7d90a1a913d91f3c5090c39ba3f1513a4888fcd5234c91f40c84489630d10226ccd4c96317368c321e88a4440a22cd7ccec0b59dc7e6a30e2efb)
(k 6 10 0xf9444668cd459371709b8fbcc94a929a850c7424693278bbec2462e45e3f4b21a9086698a5893b1716e40c866210a50a6cc306d408732d542cd8a850a229126a88b35f33b))
(k 7 11 0x12145ca723a6199a8491d30ccd4249aa2e90a963e7ad344ec90bce1e1f67713a858b95f2bb3b19b1788cc4399473cd36669173ce3e294c321ecd2571d50917424cd2972730e222d47316a2d4b650a6c9096ac321e5ab34878a15a87990a9677152224ed4a6191722e87cec9dc459af9))))))
(br 77
(br 90
(br 143
(k 7 12 0xeb294498444f73b3ce7e8a89321a3eac42c5571175875ca45c61a8aa233b0f7170718aa1a90bcd4b5d126266022a6221fcaca6a88c5445e22eb2032350ab47983ca6aacbcd118a9094548bc4445cda8aa6b01918f352b0c4467a15d38c465226445e22718a8cd264889c6025352d1f56331)
(br 137
(k 7 11 0x17f19a8a96c5752d434e285129066d1ca315b3a84336528a9dc21498c0522263292531121b0138a9c446be9191510a4c4ee88c0676335234c87721447c0e52bb0c37ca2e22a75ca448a0290942f9a38549dc8528450bae4620c4b55a3368eeb889d43d8da434129a39ee066d3b86d4b50d2d95d43542b1)
(br 149
(k 5 9 0x43441a4e1c5d6668a11429356c54669631712d91a2a7595b0925e8aa2f31)
(br 125
(k 5 8 0x115047c5676295313ae5f1107b405159392927b115292f759352943fc466317)
(k 7 12 0x1232149da47110a17ca12869474ee2209980b0c9aa4250ab42c5019aa430928a3f8eb119188524258a4c2ea4a388bea126a90c2417d0a17d2650c342f89126271539152c50e48652424833aceb11978b126252dc48a9094c50a444a1669fc295422628314a989c4a717e232f8b8f345c8a94788a2ecd20288a8f091254062a7c8ad2fcee0743)))))
(br 97
(br 143
(k 6 11 0xa9484368f3450234db4d81a222351191d5c1c4bb42889489212455249c8d22f113694c8186d2361286911ad9113ee6240e46242bb1e62a45d4b2f10d404da4050d4483cd14514f3218a9154854af3)
(br 137
(k 7 12 0x2a4549dca125a48d297a90d4b4e2851ea17619b1153a44b6508889765b22a7cdad0a531499192d4e450da428486c72441dca1b492290d7e764847ca4277a38a11de9645c88cc48b8a990c8c4e62e90a96ae40ca3c5c3ea9a66be480a2a2458a444f544cd6fe67)
(k 7 12 0x10d4548ac8c4c62a49e1a85246f527711121404a1435f221d29889210cd2a5124854b0d0c52250e48653110a717d029093b4a62216c5f50c565e2843cc05214441b66a2eca990c264621248a2a669531126a91a22435521fd4a852862f4323a8188e90e94c465e222852444c4daad1228aa62a90b63fa962efb)))
(br 93
(br 121
(k 5 8 0x127334b4a5b318a8cd868772432784d0c5050245478a96ba13321406631f)
(br 145
(k 6 10 0x1291d498a2c6694d36a427d0b18aa2298c942a4a240a9c1625d2769596a3a668cd2067da6903484eb091093346d7a86d42889a568fc74989b4898814ab34b699)
(k 7 13 0x3ec84cac84c0c24b454552136a3a224912659b1310d1114868284a4b03a194122a9920286a2b254265616c85206474b7690a9539dc47a963352d98c4626404aec4509455454863f3b10a88881a5b151229088166c3496a1a2951581a430915f314ba868913e85f29d3b2bb313689166c46864550342656424a50a740c5484a23318f91114a98c25f72f)))
(br 98
(k 7 10 0x22e53a042d90944cfeb10b67a94e448655a52d05b9385b89bc422f1381c25626d1134c828cc48153a148893b8b8f5445139193b3cc3c4a23c4db17988f12074d12b84a2e88a072d475629112d89a122128ec84910496e30929e626d3b8c72632d22a84887969b44898f1d42923121288eaad2271d212889b5eaa9)
(k 6 10 0x3ca0647446c4d0a4551f0fa29c4d421ea2da04a10ea78a2a3c5034c9b4789173ec88c24ea79568a3c948ec5d0912d88a3afb1318ba1245df68924c33a468b898a14f597a9d52c7)))))
(br 83
(br 122
(k 7 13 0x8eb1c2dcda5298e8fc849894a14b218fab7090a0cfc36922a58f848a9489adc3463a4218a2a49d5d99b5b9f99233444c26631102aeb721888c52ec55899629775b18aad9772184c8c8ea4e30e3eeb13b2a22468b3525f3f88bec49d3f5b9574dd3f61921193112228921290a96761022ad42a0cd49f9d62ad8a5d8a961c864713)
(br 86
(k 7 11 0x5f05b9d9f66d1e23696a13ba295711899f44b51212c5b222c78a8889fde24ec8a917969e24b444c458efb3684748bc44dafb54b0c3e8308a33b3688bcc4f14c86d22d52101648a33b44b344449dc859245de208b889b48966a944c9622d4ee49879984a922e42646c7334b58f83ea2c8316a4fd9a7513a5a99a56d520b75b30ced172ae22eb)
(br 68
(k 7 13 0x5bc4c36c24eb176cd0fa8494a75a04529d6499112763c63e88cd489be57622e9d0f18ba45922448985b2162e88bad8e3249323e44df2bb66cc44bc46992215433b1d63eeb266a632d18e3ad2d284c99ac7e2a4d612192508bb16cb78fa5b350c93367650be626244853c46d06d9d86d43aa6220a5429224bd9b3b10a48aaceb0fe2a496a465efb8b84b4dabb2ad3b0f38fbae1ac3)
(br 158
(br 117
(k 6 10 0xa910f45d9a0e25b4e95222e90a44a950adc0a58aa72a14290d24e8fc852d4891721aa166952c322e157178a8a94d5178891747e1ab5)
(k 7 10 0x10d0fb1f7155d87dc558a12188c8d231d22e45c8bcc6462a4a122f318a8912dc308ea43d2342aedf2cd152244cd2768b957119183099a3c50a9919a31d0aa118ea98a923246bb10a669524451748cedf2c30e2514cd1442ca444e8bb4296a71888c35085b9924856a10a712dcec8a89111598ad62efb10242aec82a5))
(br 59
(k 7 12 0xda911f61739da44fb8e9174ed232773184b145167655a123ecab3e816e633b3ed22b511321343286f3438fa4ec426860fe272322250e469d9e7313e522bb0c94fd1512264be6763e5562549da627ca4576cd1135d9f6214a91115d9f66d9884891d42cec549094aaecab9186690a3ecda992845da42a98a885244cd1134299aab0a919a9189aedf2c3084a2b23a19433ce3e11f9da2f71143452ad6aeb)
(k 7 10 0x2649d90aa916a872d68ba269d8751b4819189dc5c36c466291098c444c943159a93b4561a13b54c45f2cd030cb4cd1b5321747531c6d5491104fce73b2d9b52210d4898425b0d48c9c1b52311429113e442c5542c3))))))
(br 71
(br 125
(k 7 11 0x1154d4438f52763a275119d9292233b1d47d56b1c5493a49d2f758790933d63a88a74fa2069d5291f0c73b2528ecaca6913351094a69b0348adc274a92f8871f5124d513222f53688ed4c8892f54e626d26a88a2522bb131143457592240d4a15b09978488fb3b15b092944fd492ba56cd67697bae22b5)
(br 137
(br 145
(k 7 11 0xc52225087b3aca2a2deab70f126b451eb213e8996681dde32b3d64a5349984aec3e84ea44cd1f290a6b5b091334ea3e5214ed16c24c656b50fa3347d4c85b1034948480cd44066a90d3466a6612ad0612158a648bb1856a32430ad522135309ed9aab)
(k 7 12 0xa11eb1d14b30a4f290b52d9113d44a6067ae0d762849096a14ab594c0c43a5311176f53d8336067a891889ec9aa25574713a5589d113115d85f3347d2446299252a8c7a912334a5aec45161f4cd1768119a55976c94c8c528e4866a13a8988aec468f5308f50da78a2622b79289aa261219b15294328cd9589d3bbe4488fa2ac7b1d4ca274ee1d47d56c456b3b))
(br 149
(br 132
(k 6 11 0x56a6a2ddea79cc4548c75693b1527321d8a6696b1513b8e85aa3a1855b3b3e896b14b72ecad398bb2d479ab4be1b4bb202b566c8c5a98aa50811ea615689312b3b5b96aeb)
(k 7 11 0x1cc5f3341933b3cd5a3d56eeb10362a9422acd5689133556474cd3d576990cd808eb262f50f55bb361e294eb3361b411d62958a47487bd449a76a3a46cd5d880903b1b34f528f27246eb22a9aced6f251034351549d31528809317cc3c7cc349d95a51e020be6150a63156693149450849cbe6315435d6b5))
(br 143
(k 7 11 0x21242473918c52dcb512384ab6b67b2ac262f348e4a48e1248dea0b57997c3cd221e56a4c9b44c9e68966aec8699a5293228a98c44a2abaf52945db364a15a404dacd2956a4347a95ac784cec5688eced09264ad6388493d57622c7223352e65cde70d21a8493b88ab56aeb)
(k 7 9 0x22c66aac7a87a9f55ac71224ed03529037a88b10eab3d454ab612c51119293222325488891f4918484c923036693b48deabb2222447d2b612528919e65f1565da1c4a6224464679c9c8a911456064561a43511223617cced9ab5)))))
(br 125
(br 86
(k 7 10 0x13b23a88bd4455d6c91ea75b1c88a3a80888bd48ba22eb4191d0b59dcd49cc5e267d098ced11368812c6124745bca43c8db3b1422dc5de2a511f8489894b132261b498943359bc565247c0f240a8e77358e8419b43b8c741944448f329888789528923e6d226988eb8e9dc475159d9158f898c56224753196a0e2ec3)
(br 98
(k 6 10 0x4b444c4c2265f090914b8429f62b1d12244848a5e3a222c347444c265ebb22e8992507796c45156188acb6120889450e61c563a4749fc45eaa912b8e9158b8f1455098193d8895d26b11475eaa5)
(k 7 10 0x913aca59584894b034488ea442fa75eab71865286d245ea24531296268790f4265e8eaec4e9137882de2e919692b848968eb84cac778eac48e9d61d72d0c78a9e31d5887d11d54bac78a9445d2e2228ba3a972fa456e1e4911e24d62aa523a0eb1d2258e44515475d6a96184548acd4fb130fac31359ea945262e8aa5229254cf52d88bad6aa1)))
(br 65
(br 149
(k 7 13 0xeb1151f6127a850bcdd62535321a8acbc86a2b3b1d652c5d92ad2265549893493849174bc84bcdd63ad1d22686a3b4122628d4a75c5d92b12263cc1e651d359d9b5627d21e1254d3b2a5097a90912542676425e7031e2a0a12f552b147a8a952816e2e45676ad22e2c676a58490928292d352924a84ced9ab714a6695951dd6262285293ce2acd0c250bad5ab5)
(br 137
(k 7 10 0x8b844911569eb432dd868b0b550856c44f50ad5ad2e8e2962e7b0b53d8b58bbac224f55b87d424a5588f9186669dc6199a8916ef550852a2454bd58a0f65b94629652334c32d6235d4241b489618629626d1eca13e8f152c5d5b3b)
(br 143
(k 7 11 0xbef51e6a514b4b0a9629594443cadc3c9f55a07984ab484addea0da42512b722ab5668790cd36a2ab722ab56184e91178b14788ad648a90b6f162c5c2b56e62c2490b0cb552cec588a119a42a24a9618775a90926a03cd24eb3b88ad44865e4d5e64861225af386a22c326a2134b88915648455927952c5d5aeb)
(k 6 10 0x819ea871e68b52c54844b143cab612212c5212ad7a84c51556ad59a3244851545a4a2a612c52d54b3b2422433b8894b14b3b86888ab4889434b18a56cee2ac3))))
(br 59
(br 137
(k 7 11 0x28c4eb24276918bac4204f6918cd26a7cd1c589e32392a120f24892d3352110cdac90cd7c94d86bb19a5887c912ab6186696c4893543515484fa669eceb5aa8413aeb8b8449d7176687d5a83388951cec1e2a344aad86ad)
(k 7 11 0x9da2ec52d4bb13b15656c8d8a5dc24558ab62884a5576f52765a95624af35db342d4f309556a8e760a951c8c62a5c515e648d46895593510d36b251d26af348c9d8a2d0e46455e6c55db0c2b62e2ac95143a492aad618932b56aeb012b178eac4668809d6cd8bab59228e91c95095d8cd126eb19a75ab56a051cee2b1d21ef5122988f31769b9f4a4a5a878a89da8cbb1625da4498a8e4b95a7391c258b2b))
(k 7 11 0x3e9868511161c0c575099d8bb25a8eaa586f5256818911849d7a84b62e186765b11295a128ba15623d49d8f591c9490a567ac257661a5422e853c562244489ec30bad6e5752b5a88b61a846296a12b3ac8c7aa233b848812241eb23a6889242819867694a2d8612b96d353b4fc4eceb88943710cd758eb3365a95112529212d4f62774d45c0e2ead))))))))
(br 99
(br 97
(br 86
(br 143
(k 7 10 0x4ed4b3ec359f6489fc2a52a489ec3583d9de76276777da8c20491968610d6a90ee914687f1b592a708acbc735388920e91358611234cad4839d6449e4eeab25e57d2f27e8ac5d0245d2d57cafc04afca5159a898a2b4b8890129c9696a445013c9fe469b)
(k 7 10 0x4744566a6496f290694dc5c7d84b5172911625557238383d6530725a7a8892447aa2e5313a79bc20e0e2ae2648d11538a720e89a2c4751748cea9b2fcfc8ba2a45d4e1e28aa9e6e475177d91d4544d9f681c5c78a2b13a790d0f578c4c3ee76102f196c544dcfb94a2e55c467e7f0950de8b2b675a0e0e41c7f4d8911e25b22b3b20ef51569dc454f2f))
(br 83
(k 7 12 0x1091153fbcc1b63f0124284828cee2a1b448a42759692d78c74809e68e92f7883e6261f62a4d61b3922e8abcc8a93f75c750a41c75a0f1f48a848e840c767e22f3907596a821d5431d8f90744d1148c91ce4428ea27e4fe0e754ac7483bccde06f839ac2149e9b97aa40fe8d222989326d8a8a591145df68d788379cc86d2c1be2686ce44b60e88bc522c9)
(br 80
(k 6 9 0xab1364f83cbc5a96e41de6648fb23a9b3a8fb28c8b2028ea6cc920e45d1d7dade9e5f12264ab6101559dc8ea029b918fb1529b0eeab838a920c549071d07d5ac0442b262a24dd71f)
(k 7 10 0xee22626122429be0eab089a0f2d0df0d4881227791c7e127a848907909d4499ea8f9863aa911d404fe036cbd264f05d206728e9231eb1d3a97d524d4930fe41e5f110819c4889f28aa0cff47086a1438a27033fa4429f033f90d8fc056a9b))))
(br 117
(br 84
(k 7 10 0xb722e32d6f3f0933d52a24d96475111228eb2d23117a7bcd4e6f0cb2ae762ae4632ca72ae2f1f09383879c5436a3b0965884cdd1f41d060594993d372f10e29a43a771d5b8ad23f1d4ac84a56464744195b1519620d270923e83c465e4749d846cbd2647597090f64ad0e379270d08795a4611a5a4aacb97c55e68f)
(br 86
(k 6 9 0x849371f23f1720e1fc5f8a88a9fc3f53886881848818a8fd1ef309b11a2465a88a9c4b62e91a23133f848e269b12d39a9c919de3eab1f689889c447ad348aa127dced1eb7)
(br 90
(k 7 11 0x19c910e250a2e7c8c9888f3868c93cc47a5f692224acf386d46ba4f1f24d6228691122e24de655c36a2494285e70d28e64c46ba61064d7497a8e489932d8893b123172522849196bce1a8525e2dc9310e5b9268f95829e9397b2c37a9c32ce250a3de626e97a1d9315)
(br 88
(k 7 10 0x50c5cb716e1bd56284b72fc1c2862e11d3fa856efb1077992b47d0749a0c9785f1be2e435157989ca1a84a4488a2a9d5b84de5e8fad64acf3a7c54448f34bccb0949b2c55512a793f50e4647d264749c93996a45561fde6a7)
(k 7 10 0xa789165c5c8484b4de9925a818abcc1f8de28e50c4c44515426471f3b8286727923a9ca142863a9d0993fa45360cea12423087f50c744c93a5088525a9d37bcc284fe4b4de9153aac12288a3c8b88f88b2c479843ed93154e92b1d47db251d23a7907fa594711f2b8a86107f7dc55929d0fe3092d3988bc351323afb9ca4542b7)))))
(br 122
(br 85
(k 6 10 0x21ecb1371f21a15b0914f0f13653c365e424a988a244acde44e222a63a254a707d192a73f878ab4c9474df4f0e22252a539cc3e94b53a6e5f07)
(k 7 11 0x3ec4fdf71113b54a4c43465c2488a13312564dc1c47936875495b2f01acfb47888cfd96a91164a53b7dab4da04ed75f6276a965c3c4e9294a894a76fb56c7cf64ad1f21ecb21b292262759610ea97dc45124a43ee528f2a4252837da84a692f3a8fb94ab60eb7))
(br 132
(br 86
(k 7 12 0x39a2c45c5c2b6a4cec995f8732641379a986b73b478534f31f4d89dafca7a3e9b8b9ec29a8f3a92b44e2e0be8329289a3e76b72562b623e5673968958f68f8188b11e2657e5b115538a720d7e4b0819f4694795b20d7e7b9dbcc26425aa74c87926a612c52a730c27895181a4491a5e9b8391f23e9b3d8818e688c1c399dcaaa9ca689591a6a5753588c4d12ab)
(br 84
(k 7 10 0x774a88965aac22596a710f8394e23b1f43c1d4f344cbd969329a24d3232c7b2de761272b1ec24e5ecb79a3c558ee4758a3ed3b24d4e2ac6f4c4368773d86f44d35963cc44adc3098a449ed1e911263b98a096c55e72b1ecfb47a1c29a98b2e2e23d2f43888c7d564ed232232f23d269b)
(br 90
(k 6 9 0x1014acf349ac44c89347a1c388889c68e48e029b13255891cac8ba5e919129140448d2f3f89347d1d3703)
(br 88
(k 7 11 0x14d1c41bcda890da0f336afc9a44a4c8e8a736a6491a0e8e8c22466f3cc9336a540ee6d4a91522412b173ce9e979b5968712a45865a8c91a0e9511579a4cc21123cd16a70cb8aa8c5f8f179a4caa1415ba54378cb79a9c8a91f78a8c196652590693369f42ae2632eaa22e43957132468bd54e615649996650f4a6a621ecb67243445d2f6597f4d12a4497f2d8188bcd4918f383cb51d126659175fd35e291)
(k 6 10 0x2448d13b79a9c0ee839f4f220e79468ae9f44d8ee8d44aac3cd1778a2a13665c5c9311565bcd4e26c911074a94e455961dd371d18a4494e245368d0fe29c78b2caa32d223149b21f073c9f55699)))))
(br 137
(br 91
(k 7 10 0x13f16a54835a253a8f12a02fcee3b15156f95087ca848aa75974f1232428acecd28182fa3a9d65892a3a9d10e41ad4918839dc55427d0ab56a0612cab22cfb23c259f655ab4d248cab3ed42275310c2f913a3c69a96a259691)
(br 85
(k 7 11 0x1474d81fd329b132509f63a838485423c52a7715a83a9c2b54e9123e3fa6e46510911227d378a140465a44fe07d3bcee1ef910165880c7c7f4d91545d0d4d487992f93e89da5a65c3c659fc659bd2289)
(k 7 9 0xa329c56a2c53c89589461f34f0fe89538cb19656a9ea307cd3c8965a9cdf1707787864a54a1192a32f82597c9fa6c7da3d5232c3fa6c26df28882da75928f5a82d444536a92fcfc6589b32d127cd3e2e87)))
(br 142
(br 77
(k 6 8 0x2643ed1f8bab43ec2fb2e2ea91f68714226552930cb24688c7cf612f65bc4a922ea18a89d48e0eab)
(br 67
(k 6 8 0x2a48f0a9368a123e2b2b262276a18a84ea3c47c5552454a929e9514f8ba7695a856efb08ba856e4b5391019fbc422efb0bf3ba785f4a52f2bb3f95c5562cb)
(k 7 11 0x6f196b115a20562f3196b716e13158a143ed62730a758aa65a1e649c0511789b49b97e2ae3e3c6572308f8f9f624ca793ab72ac5ba9e9e8eea9659110f2969e31f3ed5a10ac525a78ac4ad5f9ec429269685ad4b96bcc39aad4e4b450a6a5b8ab2de5b4ba79f707)))
(k 6 9 0x22280ad4ad09954894c45154056a930b597a22872462032383856cbe2a13aa720256ad622ab1028895213aa92d45a95a691115ab2cf622291c7d2b32d5717)))))))
(br 84
(br 71
(br 91
(br 85
(k 6 8 0x890eb9ec74a9a56334eb308a54f4611ea88a24b30f1135aaec3d67a4351220e889c496a3aa111d3791d3db2cc291)
(br 157
(k 7 11 0xcb44c5a50f85861455098ed3c87c7c495214548ac769e48c5a88948bee3f35122909d64beaa2433d8e91d87c34224ad889ea2b42252256a84ae86d5394792bd6263d4bb8f81ec74652242bb1143d160f48d53bd5973f0a514475cd51643d157d852c850d17656c556a2d41e8a246bd49322a75b2e132b0a55aa12899f703)
(br 67
(k 6 8 0x28e97aec9988ebee5e6311d25f0f839f7532268591d21f113d5d65dcfc44d767dc0c86a6a8e8bb8188490f7dcbc09b5136c2dea1ea849b4bb165272b)
(k 7 11 0x43e7b1106d41a1e4f52220e9ec3dd72f0da879d643ceb9e86d8a8594ec74476a6476565d92b4990d1230720f2320eeb0a25750d4760f0b0919ac4c2895192cadea1d70f12313109a989124e8fd4cc71d0b91e9230b1094197643d094352220c75a1a84a44c72f658f533490c24b51094481f8a32525b0930a46074d))))
(br 85
(br 93
(k 6 8 0x2ec2441c8984c3c4491189ad48fa5a7aa221c4799087cd3d3b2468890d444f2515aae423b4f44cde88907224ba91)
(k 7 12 0x164670f9a794a759bc888ba22af343c9137828d4515849ac2573321f0712f1d4a89ea5a8ec1c79bacba611363e57241d1521c71668851c54a0a2b924238a94cd2c82abac49a3e4f59688a94294f9358c2b92467ca22cd8792545432ea28a913090a0c363eeb22aa08cb504e2cd7990d4f4889966122522b511196896ae4eb2961e799210a5519d6f327e485d622d3f52c3e3ac5))
(br 121
(br 92
(k 7 9 0x21e83c85091266593f8788d858cd81c9441e4225d0730865a958b1d142908409274112629503212688f99681a04933083794c4994b03a8c342d67e2d65623450a04a647c40a8431a569312653d1acb97890ad60715)
(k 7 9 0x839079090710787c250e4941b597214d840a0629e7b659848948aec42e4a41c98c55362463a091659ec968ba878488ac7c8486f8ab2dd622a8490943e3acb52b148a92d48921495154ed4a494565418fc3452c55d614b0d24c7594acb137038483da849321e848931861a1c4a18ab2d9ab5))
(br 67
(k 7 10 0x24d372f06d30a2a4dcec2146d53c2c44d1543c4553d87c46762568324492a9a445219ec3d038587dc3c9b97ad426e763d4a5444475ea88a9e16c51f28187b0c24e9b51521e8188189be489ab6424b581c46761f66d2d4831ec3b926951ea84a6e3d69f03858fb1f7111f73f16a475272b1f62d5724554d84c0e5ebb)
(br 73
(k 6 11 0x759065690f31887a2a84bac90a9442498c5506cd95a06b51d685a3a0eb4195a95cbe9a1847c8b59594a4add72f40e76b91ea2d57226291a1f09172b59d836cac36a6d32bb)
(k 7 11 0xb595c7c958ad62bd50310981aec4889b5696a40cf55da643b9098195a5a83b90981a4489bd5767b102244f6244b9378959bc4bcdec512236aedea2127aaecb581884a04a52125a9ec849ea5c87aa3b691ea8ec3ca26f658998bb84a046596aa5226424b5659ee76102f53ac8ea4442596a51061746d20d0229d1ab912232d4ab531898a12f52d40da917aaec8792252b2d330b))))))
(br 91
(br 101
(br 135
(k 7 11 0x24c194f54f6766311d759099da2c29c8b9d88acee5f0d126448c644d16f9036a4489538b51124a93cf60fd063d4a50eab90fd161c48329e95122a71317ca1688a24df3f29a1b442676839789da0e172b2869587b4541b4a54193d3d91c44a9e76334489162250933450c74f7710a5334f695276958deaba787b1614f63b3b4add717)
(br 143
(k 6 9 0x9dc3466c54a794d4491595c243367a112a5245771124229e44d35224c6571714a1023aa5cb92966653c49a2e652832b368a127ef10b18bcb5231d)
(br 151
(k 7 11 0x22d1d14abb097669091431d759d453891122a73992b257091228ec5c3ac569e45c7512295a3a8b759bc448989cd2222e45d129110975922754b8bb10d4898d2b1d52614c66a249d9723ed178e85ad8d9b3d08aad6765ca3a66a132b2064ae127dbd5065f)
(br 159
(k 7 10 0x1127312a449ec5d8a53ae3a8b22a29a44a46260ca44c4cf5888f50895594f132434f85853bac29d2244c4c55492a437148d3e2e22e91254244e24ad3c4aa9e3a6f11245c73488588c23aa4448a24f621688a3a8b912911d52e4ecb9216cd474f545d065f)
(k 7 10 0x11723a27a9127b1d8bbac243474883da548b8ec4c24e92a440c34d48c852b858a9a569125e3a122474f613a534bdc62e44c898ab95c749289190a3a07548912ab95c2c486723acb9959255347ca433d121a69313e65a95112ab48895162918ec5cdf4f)))))
(br 83
(br 122
(k 7 10 0x23b27177230469e33526a6f85d3c48d1d0eabba98bb4752331c7c91a7686c3c554475f6633687d98d2241e1a90cbc3990e1f89da24388ea8b21e1b576872783aa243aa4426b0b8e976872f91148ceb11da6c2cdf3f)
(k 7 11 0x8ed4d1711b3b0ad4562efb186bb10f458eb15ac3448ad43d1a0da4256abb0897d9d67c8eb3351d41e7f0f438eb1231f17622f3d489718388322d5b3f1fc44858f987a3e47c66c3d2a41c66a24ad121469d47d97e5e9321e0eb396188343d723ed22455078e91d43dd6a1))
(br 80
(k 7 12 0x11d3d44ad1d3d49110bb0a5630dea8313345cf6ad23b4f2fc4c9696a1ac9fc2c9793f8ebad870722a1d4918e848a5d0723aeb9791787bec3ee3a2262618d03207234fc2fbedea4751720e8abed722442fab51d11d31a2e6b20e8a9178ebed871f)
(br 92
(k 6 9 0x23e21cbf03097409074590743906f508721e8b838a320e75a2df61158f90b838fd0675096a62ad7d8469363e23f2110ba892390cadea6b0d643d0612f84cac81becbe93)
(br 86
(k 7 10 0xc397949268cd4ac1c3351622f310f6914abec1bd0f45c4c81a3e0d71f4b86196a4be12750b55dc7d265f09da4d2240c87a3e9312f4cd3f3aa77116692f24ca6a7e1362f1f6189d8eb0927e89a3ec325e4ad354ee3e87bedea83)
(k 7 10 0x2128b8f18ea0c8eb0c41b3461884a4283529094344260e41c7f2d48841d4441a57412459b0305f30e3e10f2b3adf620cc323a5f83a4c42d0f92a1225691c248eb0e3e4848ebc62643ca68879234d97844976511866b091767591d90b0e0e40ca8c3c98c2c2445197a3f35475f6f5))))))
(br 83
(br 151
(br 97
(k 7 14 0x1ea6d20f0d14226977210999230722622245427a9112226d14291868a78bb8393483a84f59098c2144850d4760ea1444f510d7ad2cd620f1d7d8992248505144c45775322a8e8fb5090d41dea2ec3688948bec8e92224576871f73b88cfc4c515429423ee6a3ee2317)
(br 73
(k 5 8 0x4b90b8389b2b49721707909077cae4569e6224c60bf07225162e487b3483a1a911159dab6a6b5)
(br 67
(k 7 11 0x2450f4747c92d4351520f1d9fae484a2ab521e84a1a21f318e90f4b4b58aaec6690720572a109120f1d6289122a42c87cedf33d26c48a1f075c883a449ea0f0f5a89b2245a90a1fc1d77111117da0e21e6d23a87c1d8af5)
(k 7 12 0x44b2c50836a7b313e48965a44cd04d2851ab913562bd465831b2cbb488cb4d84847e815cbcc5c99a15a8d3345da447315a488915dc9c9b88843576912e50a54c4d9f73f12146aa63ee7eb97a94f17653c8939c24cd3d448a3a79a6d966f))))
(br 55
(br 139
(k 6 11 0x8d5cc2c8791f79baccb2d29f8cd8aa6253dd62270b226eb428fb1e69b11a8e9e6eb8f89b3eceb88913424a6a7a46baccd1222449b58c7597710554eeeb26d8a2c59695)
(br 121
(k 6 8 0xef23266c33aca4c9c869159392d838aa9e3351f33185d3c849315c89332dd70f10d758cb3185c98715435771f)
(k 7 11 0x10744c131369225d95b3fb8c441de2641d330ef13af85dd4e3e0eaf52ec2560eeb9fc7423ead2a6f543eb612a774fd3643c89a1e957588890a7ad6d772323a93865c86629995b32e724e4256d31d1763c63a850cd4aa4c5da3a23ac52ee6af51ea66a264863acba7a1e485312e230d2b1d22a988f18ea1483ab64c4fb23b1323b07b8c444895a5da469896955461bc63af51ea668b49e2aaa44958eb2e7f0b)))
(br 135
(k 6 12 0x109334f519b171220e63bb2dd65cbcc7c92a931022c453b59463ac147317dcfe2222a14e5a857c81450a508517aa231d3e521858eb474f90b93b92721798eb172812767dc462e87)
(br 143
(k 6 9 0x13b3ec48b2c2863a91a4c9f93b8884fd323a8fc758639ad7e3a4748ea6a88dc4958bb0c758b930c9b893a0bae1a4eccb3192145440c3576f3)
(br 159
(k 7 12 0x16acd11d36bd44891a5897c6697211d589029165c5c2ee26455138e9131775b8882456a1b58b351225ca04246e3118b85d2051d4d486a2a55d49554f18ea14a12623c4814d63af51315d862c4d0714d5b8ec461687081444da41dd6085a26f536cd47a850c1e3a8123a568bb4391b11b88f520f1d4a8eb4844091aad2420da90a1c7abb10a285022ec9b43c74bec3)
(k 6 9 0x8ea1c44d7610e2ecef1322b3b8eb0c2ec914088d26a816184aa34a1498a31215c98a911ea1e9431d1574847abb43c2c10b3ad868d122879a865c745c98665dc50317))))))
(br 75
(br 101
(k 6 9 0x12b4754a4b51d48847e3a6f75c5c7a86f5289fc75230b23aab0919789313f489be1629e8e861315226f8b8254de9155849893204c32f47c4d91f759bde6b9)
(br 97
(k 7 12 0xf575cbc3d58a3d4ea0eaa140e9e9b22a26e424450b111859d72f4189794f4fe172125eeb8e8eb0ee6f488a12430379c1c4fe161133f2462218b2f8e91d4fc50a228ecbe2efb0eb8b9212072314675a43173a923243170c520c771fd8d2256c9b109a9a2e9fa5a1d542911f6a318a508ee314a18bbae3a2ac135063bbac0ee6f3aa6de71f)
(br 92
(k 7 10 0x41c4094b171f68b90e558859f679a1cab30cfc4d9f622c8106d7aa1cab628475f6872acc20bf0723a43bed272f22e1e6930f33baacc31f1172ae9e11162bd5364bc475eb0b45df64448e8c2f524e0e48c48aac3bc5c758d64dbce3e6f)
(k 7 10 0x489d63ee3a1be1245cab969272424895b0920e7dc7622242a511122f21494de9112d48c260623a849d7230fb5293611d319464d75c5c1de3aab8f890a123ee224851155cbc41e66242752b6132326a9f911475f61bcee4bd0623afb2fc2deac5))))
(br 77
(br 151
(k 6 8 0x2e4214895a99c589c44190a6d256999d62d606287031732b499bc0e23aad6061b5333ac4550d5dad50a2d5421765ac0c5c9764550d5acad265f)
(k 7 10 0x3c942274ee5d112589c416279cec853d52a6d1762ecc58e85d9468b3ecb59f881aec99a771d20626b138e8bb88cfd863ed394743a8c52d50a0eab92d5422e6074f8b97c4760e44cee50e061de2e4ad130eb0722f433cc669865ac0c8ebd67e147173e50709536bcc798f395a4c2d62e1b4b579c0e9e6f))
(br 93
(k 7 11 0x17c83a26959ac8312241d2b87a14359061b5212f91d4461ef520e368838f52222cfb3d483c261e77095cbcd64bcbe0daf541836cc51521686a1e89903a1be4f33b83ce1e7720c8591140c939797e0eb911d9089a9b5ea44c575311e95d28c2c3689fc1e42c32f92b3ec20d264865a2130d1062fc86070797841e3a8517298a1241e3a9323a8387dc1e8e21a95c1cf949cb485bd61e95)
(br 97
(k 7 12 0x21675cbc4183bbe455a24de1eb3f26a5183aa84c5a7ce44a98b1d2fc4c0b92863b15a79172244462eeb978f522f2545425ac522523119fbec40cba409034992751d1d122798c5242958ed3cde4b4254a175c74f31129112242c4abae3a22d0b2aceb799dc254a17597c475ea50a22839f91d1f62549093f1d63aa17594c5f1e6243533ae3a4858a123212431d4a9ac8591d7d890bd51175a0e5f07)
(k 7 10 0x7d91189a168b97c23b3f13f8892b85bd50609b2b23a759119fbeceec510d1b616216778987713185a2e5f9591d2233f45df6b9172449f2224f98791d9f835ae4c5898c52e46b07a8ef213ad8a1dd726f1ea888d63cd113bc3e0eab))))))))
(br 124
(br 95
(br 102
(k 7 10 0x9165c5c8ba6424d1648c38a4d322566312380a2c80891a4c5d6e9d22e8596e20287a357242d0f4c8c34ed2319688c2c5bc5d22a710f455324ec3898d4e21a8aced03445862627129c98922cb8ba942d9176592642c91a1693122b7539112454a2568392b85a2ea098443cee9a90f45e5a9121e32e168bcc532b5)
(br 97
(k 7 12 0xb92645190145a8426d7240d151e72d4c921529b4405321f54220c4ed3d90bcd4a7907741d1744503116a13e92140cda8688baaab92865a9129a96915444614190348845d3248cb4a140de6264930939dc3602b5)
(br 92
(k 7 10 0x1be5a99126a10991d6a24ee022164c53b8bb2c45d4a5bc0c5bcb6426d14232c93a68cb368971272714f45e7b034686d1f68a206932528bade5a910999688b26d2b262cb20228e56638b89914e1dd228d8587d0a79da35e61761fe1e991d45d0eb0d1228d29a9d903799f526b5)
(k 7 12 0x20e479769d28c85a9c5a8b522d17509ec1b64a0fc8b5092d4c8818fc9941d6a931034a4518e64b517174eadc818a38b8b5284f62d52616a934444892d4e94332c7b5ac5e629b12b87a1616b0b45d9645e224444e8995d9225aa2f039389e849b2ca33ce2a7d2447989929c41c5c90bccc69d10f40d1790899125ae9c4818aa1a6d0412841f525909b6ba4a448d451586ad676a5))))
(br 90
(br 59
(br 71
(k 6 9 0x40e569b11388889275921014dc0d0f49cec7587b2066f4dc8c2ed0e488a12657275c2c64901324fa4d87d5c99a22a89b25d6ab)
(k 7 11 0x284cb1769b13632c51b262e32c65865aee9e9b9d97c2ae262ae5622f434d9132623a93655c5c9fa9f0b659bc42cbb10aab5cc3c8b8193139d93585a1c64aae7e11242c4c809931709aa4531a78c9555319fc2c80977233790b4ec55c4c28491948ab96bac4989196b34335568b830922854390b48cdf3187a9c29e1621666b2c40e8e9b498469014c90ab920e8990165b343c9329b55824501a1a6d867f))
(br 69
(k 7 11 0x10720ea112d334ca3e942cb0a17986932c3794ab9445761425f1726f80a6c44adc89a0e16f13335961870333429f3b439870122a30e0632d9af34d9fc508b9244a1a79013cd3610b0f40490bcc7997666a44439e6a18387d33444466b2d6e4987d55cc512a70f62444c8deb92961620691122eb3346484db2cdeb912250a95e6294912e4818eb889f424622cd558eb112cd29444e224450393a456e8f)
(br 49
(br 83
(k 5 8 0xa1142285222427d12665a34a11354b59a9120d3c32e2627665c4d272ec44d1765b366289)
(k 7 10 0x7f1461ad2b43c915ba845d92b5ba0c1f55619249d3d722ad9a112112a55dcfc489e695844a95772f26a5292b19b0b49d3d0e19a9112244a943f90e4add6a15bb2c9da4e22b61758eb19a26f0f75a25960c9558a15bd8421cb7809924ee1e898983092281c4cb70912e6163361e42e26cba790d4b489d2c8596f2714a294b935c5448973030915296e55b36568f))
(br 83
(k 6 10 0x41c7d20ea510e9d926cd10a4448d2149b37885c1c9d9e69b43ae442d1788880a1d9649837c5c9da1642c9a9924b6233b9faa64b4cb8ba1e6289)
(k 7 11 0x4454a87256a308099480a250e223152dd4a22e95913455128751b2c7586489395bac95ae5463ac65b3437ae5322e49952a3c197179892d32ca7c0e42206891d49f89fd0d0397aee2245c276b94287519a8965cfc45e7e5a4b9a7c0e0240c4392149cac4ed0e44526bb088a1c939dc0441ccb173039093b32c90c0e02f34785ca2665c54cd12683196f310a44d9701106485e619a79264b980c0cfe9b)))))
(br 91
(br 101
(k 6 9 0x7d3ca841e542eb087912eb3ca9436ae41264b4c34f5c9334350f14f177583e91b390fb4589a4448861262914a8891131712244a2d4a0288c70f45e62892268b90f44c235554b4df1798a454ecd)
(k 7 11 0xb9334818254fa419e44aa44878be9d50c4c30e069694f30d03669721567d27431a4441922c350c1c528915c90d455d64350f40d9a29428522b9116818ab88b360e2949d13b031224953aa189a3c44d421730f172c92ec5c99315368c90da46c44a105d9e90fa78bb83cb52212d48c9c3268a3249150c4c4b51587bad3a43d3d21a891929892307112930a52748d2467a18c8b83c459aa7))
(br 92
(br 102
(k 7 11 0x4ca3c8aa221fe2e8724c968f33b88abcd17659266f1961be0e26d0732d2e1dc9b41c3bb2cfe44d1129e246612452a431d69747aac446160c72308d88c2cde42c87a2a9da1759276c9101324910ef0f9da17114392d1231125a8890a8b19210a8d879dd5642c9b216879dd26a7)
(br 72
(k 7 11 0x4988ba5cbb65d3488996939761fca7a3e073d0ee838c9a68888bb31a9cb48ab509927d9ed1492a9e618539372f29e95aac3fb0e1a2ac6f1368b30c558bb3aa9e2221c9329cb6aacc38389308f45aac21d0a53c7737a9e1e1933b0de9b1572b0613787529e6143b2e2f2d)
(br 66
(k 6 10 0x1b53d27ac90633ea1aa127a43ea28d22e1971741e8e1159da1c37aad17958871075396d760ef110ab9ea9e95c5d0764843a8c49840a9e24c8127b11b9ced0ea708f32e9e95a0e3baae1f2d)
(k 7 10 0xee8890723c799869b8188b9e69b65d741e6c95393625c8ba6d974d087d3d0753903186bb4dcb49694e21e95cb5324344d5089329c65a8c25e4649a84fa11f0344445cf34b92b53d0ecb226478993b90b45d9610ecb4b656a3090b252da78f3192871766f3ba9c4062e4ac95c5c80ced0e29f0325ecb7992d61a6cdb15))))
(br 93
(br 83
(k 7 10 0x994d8952658627721529b428287a967a86a5a852764d84f48964c454a9d0a2111a2a7430e233d4359220f2730e5a911961970b3790f4448a92f88a1f3b1118393165c2d0e25e53e1f3b48c3bc4d5644c89d3c4a93b444da44d1148cfd86cd)
(k 6 9 0x3344ec4c4ca8261c1c20f134eb14485159ea1a4551166b2c2bea7c54da4459a25e799bd3a9b19a30e0e0a545bcc799bcc34d888a16cd65a5c24499669071269b216494f643c4c1ed164cb353a8f))
(br 97
(k 6 9 0x12d3352b070fe1fd9a9b13620c40de69b3fa9450879a64a5193153688abcc4fd43394288993f85b244459245e5a7f4893940488a5a20f2d37a44246731fd2a44489a166f48b259aa7)
(k 7 10 0x1228f32c4453aa722a4e448c84fa29a9528a8aa9d3b1322a89bac1be0e3b8a521e89a2291478770e2a5111348c29d11183a454ecd0cb528294f27d14a3acc28d8a846c4c8abad0a10f1326d3a11a0cba79368d36c5446875a362a851118789b8088acede6222a564a754ec5)))))))
(br 129
(br 95
(br 54
(br 139
(k 6 9 0x4a480907354b45c8b980a649d1865c8b115ab784a5c6189aa47092c4b979a6c4a5357988d4ed062464aa5)
(br 121
(k 6 11 0xb592a4210252ced238aae44544dc953216a9322a99569291e32552b3408d80a6d6a23c992462029bc8d2130a4d5a09b4b92725137235893548c4894d4ede258c94a1a6f2152c244ed36c3)
(k 7 11 0x122336562d4fb56adc8085ba2c9ba969356b0ca4a02a0866c056a202cd92901155409014cab6120f51330956a2c7aaec408cd426029b378b54242e6568b5b8a512145ab42656a26a8b56c0587230a54884cab64686a2a1230d4de5290858aec5894a919290d494a52e44cb34334ad4cc26570b)))
(br 64
(k 7 10 0x32e4e4048929676b7276c328a2952219b1522b09958b9212970999588f9da96430b0b9296423344ec86821d452a444888b90ab4484ad4899b0161848a9a66a9466a644583097d26225014cab61323115485724343fc559a1371f2772161858a945885296e57151355694b2114a1e4911cc7f569372384bcc458f34d8b933479a6e2a30c56c244f602cd44890ae458c252e212f32442451f84a0d4b17)
(br 69
(k 7 10 0x284992c466c5c3362e2124059ab52c426612669eaad919bc2ecad8a8568fe4628a96ae4f515b0983a4c4889119a894e85cca45c861489444059a89569214badc5ba0e12333a867220e41d32b524683a8602145152b686a6e4a53580a24949494d52191c1d5ac3)
(k 6 9 0x45d5b090de79a2e49b34c31264c8935c81fde6991e693669871515a424993597616ab93d4122f32655b0949987230b924af515b09859e6163098b98697))))
(br 71
(br 90
(k 7 10 0xcd19a226ab88d1c4fe233b212445730b212276ab5c8848de511ed372319a918de15a911e6cd3d93b44d56112cd07b41cad93a26915b88386b95a445093b90bcd4a8b084a650e44438a659a48cad5c94a40488cbc3d90149cec26602378ad404f7230e22e491c249da8e91da6024ec91a9aa3c9cb990bcd366d)
(br 91
(k 6 9 0x5693b2717252ced1314a0ea5dbd53a1129d2959b411134e84ea454a12f2b0bb7889748bd52a244f5294db251132c707456524ee22fb17241d2a20c915288acbc8fa274d226ab1f689ced5b09)
(br 92
(k 6 11 0xa514a572423682bc8d3219b0d42436c844dc550252bcc2046d4d94a8709b17e2a0f29b8394a9312d84891a22518a851d2344612489460e4b94aab)
(k 7 12 0xbea16a39013c5219ad3c226573b44c90bd44ca6ca521648d0b3783dc25e64248b55ab420e91a26953e932488916687b2547ac8422291c948b254f691123246428989342c4cc8dea6d4e849a6c132551e68a90c24213237892390bd4445161ec99132425e6812d84ca4c86a2af336b340da993794f13248e7679c24f655a455abb))))
(br 63
(br 97
(k 7 10 0x8979aac5589152888a528b2ad5b1314a4544aadd5afb092a3ef35281c4daf303cc569e1de3f015a86706d3a9232f5c87924697ae5110da4c89ac55233cc04910952e65e4551f79a0448e0289bc55a9b)
(br 91
(k 6 10 0x284081a6a7f173dab44252a508bf070a1928b994a5e14256c4e3e11a4ea844a5ea3260e952fbec5289dbed5a2269dab516226fb42d3b4aa0c9ea2622a44a759a25e89849eacb)
(k 7 10 0x859f68496222efb32d0b5ca5c918f6247097987b0a584bcccb5894f0fb9ccbc25e818a94b3b0fb97a4633532935c83dcec49cbc404f7172025684cc260f2321222b4f9d8cd2ff090e28092d4956265da4daf35aa6c1e71f44c4ba2a12eb93367ecb1364d58a7a9296692948d7212d56c45352534789c1ceeab)))
(br 91
(br 143
(k 6 11 0x66972528bb2b6127d97cc3213231971712e25d9614c2ed265f2528ba0d5a6d04e97d260fba29e46d1ea9d22e4a5f6913d8a5025a461266d349285355a917dca484c5d061f6f50bb2fc252730d2e95)
(k 7 11 0x5d97c244a53d6521232956bec44d061867dca52b07048a545da9626cb056a2e5f898b930d2716b2983892d1445ad42959a7a9bc3d53a4b9025f65cfc2d452c24be1867a8ad84a5ca512e25c835297df612730c8b116874a94c52a0c4e96a849f620c61a12955d97e0e22c971bc528a5408f54246d4b97d972f))
(br 75
(br 54
(k 7 12 0x137237a8c30f322cc390a54888f3909eacb1869b52aec529253eca56286f4d9174b612b1062c854a45cbb17d2221662a44f1133217aa12ad12d8b83c993154b67e0adb4c24a8c546593721045ac50615b2d425f6658fc90a125685da1cc34d97e5e099a2bcc4db0e3eb9)
(k 7 11 0x40a74b12b45d95af512a529622c55b0910a569113e92d4252ab90a13b92aa68b996b0c3d58a212ab22c52a64c956837a74458de4ea94f512a5286156c257629447ca583a54a103cd024aaed4a9b6191715d22b0d2b4f24352d2b4c32f08197941799158bc7d732116247c42c93c5cbba4909486026f568b12e50220e7dac4ad10945d564a4a56191724af32acc31fc7c5697c55962569bd2a91))
(br 151
(k 7 14 0xb95297c5354a8acdc4482fa551152bec5a9762ec36ad4b9959f62544a8bb928b15ca943897315a781028b4252b53cfb52aec5286d8aae45d9111c4dab52fa6c5c89d5a96219a84aecb54486d8a8b12ac36a6ea7911484912046d2faed4acb02faec958dab54d8c32c433509868a527642bb4a849a0c499629b06d2d4815d8754d97d7307)
(k 7 11 0x9b32c55c1c5597616af34d8b12ac55c542c64a90a959622a32e1624af352aec839361b54ab911541c4d9b5e6b52fd3c5c84ab34b926c4e92acb5588a8da48ae5862949525292881a2a741e28b5288091540a23454e92424af34d9254a515529252223cd153a6d09d2fa457630c839013da6c6591730c28b2b83bcd368b12952892bcd9617cc30b9336031725a13aa2d04f2406d2f34d9b56b3f)))))))
(br 134
(br 74
(br 102
(k 7 11 0x48a5c21c9799894a454f0704bd2602ad0f32ae0e14293758145226f22e859fd2eb9156122f32ad2e20eab5388f122294db3f13644a0f2f14f0f43aec41d5611f48aed2e32481294fe4bc9786f4bed297112a50e223a6f48942504a1245933f0de24686eb23a25a91192a194c1d4ec31965c9122567a91341388659727f25d022530713b47d121bcad539a49494ef50ea53b2d2225e02b7)
(br 132
(k 7 11 0x48a944dbac4b81bd570725e32e2e79a5ed61fcb1528979e70749ae420eab14a44a0e8797832d2e52a0f2f14a4b60f0f79aec45cfe14b178f89712e56977072965ec31ea65a3a32c65a5ed20c68bc7d1332c9128689a3e659b69a256cb13b95c75d62eca5cac8fc760eb7)
(br 144
(k 7 11 0x14ac91e649956ae86f3ccab4bae44b94abb14f24f075c847e9e89a4e6b2ed4a24ccb75adc5c9925d88394f2725cbb5b86f1fd1f61a4421c79a5d7229464a9c3d54a976192911f3d4ea24ca794c9c1ac757a996975b893324489eab70b745986244c953a95766d)
(k 7 11 0x11f186a112e89a3a75b2cf518630d1f3d51228461c7ccb3d52e32c37a3ec314225d96b775dd45b98616ea132c5596ef54b86f32c8fb0c539ea29cb165addd63d17261837ae451b0e7e2528bae4c375a142ac9330c4e4bb4ba0f2f21e75c5d7224e2c28941d872f09b47c93b2c6495b139f8c322621eb165addd7170a75d97249cf5649275b86f2dcc9619333cc37a6679b0e0e156b930c6192eb775ca5232d))))
(br 59
(br 85
(k 7 10 0x1863ac975c8b112eb984984569924548abac3f90b9091f75a5d727916228ca0a22eb5ca14445d625c4bb244b9e55a0ff1514e61c1c538fe49bad42cd07d26cc33367e27e87424c3448b933465a571718666c2e2a42d098391143dd6b5)
(br 63
(k 6 12 0x1d71702062a42a8c66a2aa75c85cc54cd5688517315589133356b0b109334c956962f313b42c46922eb26c2050aa35c96a0e666a2445d3b80893308cd40c544b48d8fbad5ac3)
(br 184
(k 7 13 0x3351550afc85a2e14f538df0b10237c5ed229c4854f0b838539bc53c2c378a740bcc66a4dd6b9037d3c8aafc244dea7858eb454cd0bf95c25e619ac90898499abf8bab41b495c1e121b49b4262ab10ad2862a908a728675a0eb9122ad3788aa8c5da0e9114256bae3e1230b15a48d3450c557ec30bf93a1626b0913649942cd09350b0e2a83850a229330d0b45dd6b5)
(br 52
(k 7 11 0xa127e839d6910cd50afc3c836a9c9b28e2a29d9ab90244cd37a9e161d6a7425e6324a6afe2e22aa327e839d64fd7e9161ab4424da4fd072129748ac4619511bcc921e64cfc4acde64c54eb8b86f1274852b9fafe16b5)
(br 41
(k 7 10 0x3ac3ad2e52d3b5fc5c53cde06f48d35155fc2c48a12284a741c975c99a2e5d6f30a594b489bc9d9d71f538975fb0c454eb518eb5385392f4b3ac539473b61836a9c9713b5c986a315aeb8b8a13252114e29cbf50b344d6c664a56b5858479093ad2ead0975fa845c93b848a5c1d2229eb975a9de79d)
(k 6 9 0x24440885c84deb90de17661a44f6ad12264ad453853936b97983cd0b90a9d8707043de6a75c8c92055a2166f14ec95a8b92fcb530d431515a08f408def323ec35c8879bd6aeb))))))
(br 69
(br 95
(k 7 13 0x24e0dab9334f59483cab4b120e918e8b9244cd535159dadc26e24572ad94a960adb596eb92449aa851d0ad94c46664fd159db0c28672053ad60f112864e25c2d64f070a1a78b79dc55722b456a3a48a8586142917a888ab43d60e91107618913da859b0b15a508912d485b367e2126697301204b12862a2d458b2e9b17)
(br 71
(k 7 11 0x7aab5762428aa0442a94569bd722956b0b15a142a55a8a1136cb1d68acec45676c9142a55cbcc325ea668a55c87b22464972a59d8889ec64a22890cd88a96264448394a88ae5d6ab0a5659ea081252917aab4408cb48a964e4b48499a41ceb48bd4cb5c82b65a912d475b3452b2ca9a7e2972797c1c1133b9fc4e22b7)
(br 83
(br 135
(k 6 9 0xcb5bc4caf96eeb10a2456f1d1563d4534391d5bcec7a8a1c1e1214a2dd135b14b159dcbc29676848cb75c5c214cb4ed4a15aa794b3b8a9092e60e25ab532dd6f3)
(br 151
(k 7 11 0xf510915b159dcdc7a933193214b8b12153b2845c992f552856ad4908b1969b62b4f08a94a368fd5a454892956e2ed0e2e42697632d4b0979d0c193151225d8f564a950e5b8a5224ad0ad3d54a3f55d6c294915d84d9e7211eb094b572244a166927126559e72d4456b07)
(k 7 9 0x22a870915c976455930b1725a86964c5c5a9925085dc2492a2eb5456e22e442a2ab534bcc326be334b51fa2e0c93497c2ecc99dd6d0e224b55b91d334eb44d573f02ddd7394893b45cf38491320e52d2d6a1e72d32c36a7eafcee2a19241d72871ea5691d83aac145723891248add9a7f)))
(br 63
(k 6 11 0x9156b0c7a89096a4fd9b11186f5569431341c2d6762d48a942b98b866ad5e62d4b90cd88a95869b09b9792f3cd6a5896ecb)
(k 7 12 0x10b4bd4a55c1c2f81ade6c383a840a6b19f8a1122649725887d0fb3d19576a597b2c3cd011d56a53c8acbc839d5724fc215732f5d9154b4b558a6c30e5e19aad2a6af9218584b5626d2132197875a849379ae60e176b945cf3172c34d84fde61768724c4dbce5eb965a5c52911568f544d060917aa0c41a1eb98389f92945c58cee1e2ecb197a9596b7)))))
(br 139
(k 7 11 0xfea325c2b4a18989115b0941adc25d6ecb0529fd860cd4b51536a1c439867f5ca6c65826d72eb42848bae5a14ac30851b69e56936b925a8fbae2a11256bac9b32e12a7097162a548a5a0fea50da518feb98a851c549723e4284d2c596a5848a52025c94a9b25d9abf)
(br 121
(k 7 10 0x90a2aa71622ee431d3ac29d4a758eb4886d1853b14e25cc2eb9084ee3e4846d97a9e2ab915a5292d0c31f2862a47c56cb5222e48aa72a142b0c26d722fd5a12e5fa8586cd0ad10aa761896a3ca75d883c752f4ac25e5e935c9374cc58cb49094a8acec96a772b5f81367f75ac458a959709)
(br 97
(k 6 10 0x852f88537a9c85a7642ee2bf0c99f9fc3f92e4d8851775307f9dcfd4f2f15a50915484a18584dae44d926ad2865e75083a9c9b5c88550a1c21441afd4a0bf3d4dab90daa52454e2154263)
(br 133
(k 6 8 0x244cd16e2959614a915f8bf0c21852eb9908b714a50afd9b331d63191d23af532e7e3ad0a1bc37a4642214a127264cee2aa7)
(k 7 10 0xbf1d68aa9c7f196424cb26d725d87a86d4dae4bb3254e870fa5386f0c948a9e426694b23e65a0f5312665cac2c54b3b8485da9c658ad759769dc8452b3622b70bb5696212eb9538cb13b538a565853cfd2b4dae432c9b58884b2d4a2a7094ed4ebb438cb19a489f456849cad721eaa565c24368bb48a9d6f2f))))))))
(br 139
(br 74
(br 91
(br 101
(k 6 10 0x121a6825cca25e9f398e93f1633116253bac8925e5a910898987b25e3a75a74246624b83792f4f758a5116eb25e5644c248789d043afa25224ad0f84814d234f4ae3acd)
(k 7 11 0x9fc4c989d687bec21f21368c94e99aa71d695891474c92b475d3c2b54e2fcfe261234d09158cc4878b6eb7dcb43ac32cfe264fc2465aeba792d27656a129a8e84bc753a26252e2691969134ee4214b3cab51d15a95cb6120fb2ae272d2b498c742c55aa5788a71f6970b63245b7d9fd9b1f))
(br 83
(k 7 10 0x12d488a584b2c4e92d475e203692e7758c75221dc4b5e21bd1d80ab59ac911d13125e9f2d488349234f7589f92d25e3a91424428e240922eb3b896a74f103d3c52d37a4536c514a649394294d2b4649431d23f214b52244c2b64652c7e1228434a444d95b230918f942a50ee80b259ac3)
(k 7 11 0x2746690ab930c9589690a6f898cd2749165aac25a855c842ae53610a9b242849098f9092465a4048166ab4a5619fc58972a7a5a0de772852d958b911d5c986a115a122875ccb5f61365594ac5156c90fb31861558519acfb3ac90a6cdeb91365594ac38f909061438615589124248b146137ae59697)))
(br 64
(br 95
(br 63
(k 7 10 0x13d16e52cc412e918e878ab58605f8aab61204d3dab59b490a5989213c452c558610b3b10a50cf51f3ee3a16e79a94aa94aad84a9c142854b45bb363a0ef4d42e122946d25e4214c1b67628616a3142b78aae48a9e23c662475221153cab5861361b677215c91d0db4d2342dc7b9dab6122769d0f64eab43da859b01)
(br 52
(k 6 9 0x14b2114a1e55b0933495a3e2435547c4b8db499f9212744ebc6631d2569f8b1276632d13a9699a7886114a9d90822596a5112ad12e29265d5522b18483695a4ec841e55b0913af1336034d)
(br 184
(k 7 11 0x18632d225c81969d9eced4a18a6d1969d98c842766212f3d4c602cd0cd988cb528a325ca5c7c245624499acba6c2429d0a4e865cfcda244c5122b13d88514690a851f13acb4b8a11e284c7c214cd268915883d4eb2d4b1d050bcd362022146d53a640ef3b51ab414ea38ea858614b8fa0c79a9d4a13b112859b15)
(k 7 11 0xb1212335098f91d4259697172568975893b311424b8509e537151721224ece5114252165a943cd364e8a126cf628eb1a3a8089d79c84a34b83aa14808a38e9e71f0752c63a798a6c24cd80b2cda24493a124f4fb47e3a9713b3ee928f85095ac3424cd13b90ae687150a3274c64445893acbaacc70e53))))
(br 83
(br 63
(k 7 10 0x8492224478ab54a2351175942b71223c54a0f32b662f14d82362af375b142163a9689712e6d9087723f1d2272d10b558493d23a474c99e93442a349da5a299366d2b62ab90ad848468fb64c7e2a788f12249b08d849139688d8aab4d212e4c91a56c244ba444695af13b88d1e72d0f38acf44b9d626d3d52c750ac3)
(br 151
(k 5 8 0x425211b4912124453b8ad0c9d8f34dc7c274918e91d78bec4c6428e852ac612cb)
(k 7 12 0xb732c484f1899f6212525e26d3ad210c9909d653a797c858a34d9d63c5f62744d9d72d1e685a7921425966f23a7989d6495a1e69b30c79baca71f0b930cc54293a2b43d25c88a3e315966d06d294eb25d8a1b4a527aeb5ba764208f9b69a4d17252a9b552b6122354d23f1d7893d4c47590f9d9434f0b752936618c375c7e2b71)))
(br 91
(k 7 10 0x1f71f4b44b5f68fa8c888fb1ae3ea510106148a0df613b2d2424ec46261227b1f6359fe3ead02f9019e95afb20e2a3ac3ae3b134e86194afb23b1378a8433484ac48952890a3a47e7a410f62f92e17dd6532253acb)
(k 7 12 0x4b50965ac43eccb43d463349099a96a2a6d4dae42b5d62151f0530eb4290e652b62afb5c84e5150fb8e8fb64a1546b90a3899f6ad6184b4f156b14798f11e3130f278c055ac306daea122465a1d63d9c91d4b50a1b43cab62a10a8766ae5367f08e8eb96b156223a9698a9b0a38a92f96bec26e4230b2c758eb244a37d99630c6f4dc7c245014d8917d9fd7297))))
(br 95
(k 7 13 0x10188ae45393a50932cd136668995c891137311230912d36ae4b5c75624b51156893a4436ae54619a8ea649886d2461226c918eac5966f15a28cb12849da5a888b11fe9280ab522122a122228475a48a180ab59a7b09112eb9122cd888b909db8a45960b1989b466a24a31129d25cd2b70d2202b511a4cab456a3a80a866a245010a4d0cf6ad888a32b56ec3)
(br 101
(k 7 13 0xa34548a9366d444454dac90daa52d4454ee192774ac529934f2f8368fb35444a54dac46494a3ac75a9f21202309b4de9714a06d58a24a5319352948ab248085096b012466a16a66c06225289edc5933f2225293164cbd0ea700fa4f5a99a89538455d70f12e894e8b9244b12563789d87a254ab7)
(br 83
(k 7 12 0x2e4b108ad3d72c9294298649f689ac5126301b522c5122b59a87dcc4eb0b53367e3ee2b0126275c3e222854a3ed130fb44cee43cdb3107714e767d8cda1c54a564a1c75843cda75d3c1d6fb44d3196a24d2274529d73d14a849d61fe2689276758892454a89ab622b714a5a9d616b75cb4628a58ecee1e1dca13f83c51229489569fe26ab)
(br 77
(k 6 10 0x14ac31112956213ab5222b914ab12fa1c3cd235ad7221289a3b6b48d622e4b14be5a1725a99b012b6226f07da232d27689bc56252c79c5479b356a1013695b15335721a44053234c8ca5445867f)
(k 7 11 0x276b71925a95a5c85cb261e4b956770c32f98a5c8ad5b8a32ac88875aaceeb9156a11861e29ab0cab3b94214ab72acae9e266cfe22ad3fc4c6288897d720ad88a948aae4fe3144b51136ae52e454eb25ca511388ab56efb)))))))
(br 74
(br 144
(br 91
(br 131
(k 7 12 0x176c313aeb0da14e61a12bb488bb22cc244ceb4e9a495a531f079938c25d9e23ad3a93061c74f229cc31871d48894bad1d4ea8436894cb43ac75222b51d15b293092329f1d1e253ca45590e4acbb2fd053af5)
(k 7 12 0x12b47c48d3b4a54a8e89d0c25d9b5ea15a7aa9c8ea52cb75c3c185234765650c20e772b47d5b0915a1b493286562746529a8e93b4f0c24ecad970b06129cdaa788b328bb9586d3ac75d3d2b4e8bb11e55906612755a3ac6513b2b50875ca43d9d69d65836a3a750f14746d57e46610f18ea4675ca44a5d60bf4191a75eb13))
(br 93
(k 7 11 0x7783aac32cf536a94a7a1689a1e22e0e9d20e85a12618c34265a41dea42d9624af30a0a5b0779b0e3e9719641cc923e9b4248fa95e620e7d246f529456a5a7aa3e915588fa447a8a53263e11f649d4ee6d618c926a43d926d2944bcf3969eb0743a9c265091227aa74f62750e4247aa75260f2309f48712eb90ba64a45568f)
(br 97
(k 6 10 0x15b372774f1294bc7c4d92712f235387995a48a9e5e8fc242469f0b091538611eb393fc4c55850c9d4e14f2d3d4a10911d46179c7d2f07)
(k 7 10 0x12e49849a9d4a4748e8a789bc41f4d641d4e911d69d55b241de76918379de164b4f10fa12e7d296ba791d69d0611e4ee65c7556c51560de499568f574f20eb519366f21cab48830996f31464d9bc4da1cda1e71f18a2acc30710e559e709142122368c34d1431d65c2d2eb9))))
(br 91
(k 7 10 0x939769c9451297dbd55a49c972c4659f6bb8e858c765a91091c96267592d0be36a0e87d05ea2266d25c3ed428fc1ceb0be50443bee0f2d8ea74a09f643e4a1228b3ec9992998a82618e88ec7e02cd25e8e8589b4ad33423eb15291f839d71db895d11e29506ad045ac54a23dd71d045a254acd9d92d3351d0796692d30c1d5709)
(br 67
(k 7 11 0x41d0a9b20e84a169712d8488ea13498593625f0965ac4274f133616274a5899134760e14b1d33612314cd87aac091274f116964c06773f8e85a4f18ec265e23a912d29d14acd14b090cd94a124fe3af18592f1317ac2e1ebb)
(k 7 10 0x1bc93314cb2124e4cd425e6109859e6a337879214cd49ae4368994255abb0f1424fa25b095c8c92ed22668789f4b9176913360e3354aab084ae4a106142572f511d425722e5ea659be1619a32e12b97988e99b1f41c65c2c47a5e19b238fc255697))))
(br 95
(br 97
(k 6 9 0x912029908a9b54622a754dae480ad448a0257e3aa11453d60e4249aa128acee3a5ad3b88884a2a839399bd1450d6e4612650c1e16ad)
(k 7 11 0x131454508a18e8a12b5ea06140932ad8485dc7456a1e2ee0ef50af97cb2b928a5a95a2b533094989d212b5099849eaad1295688a9b532b937c8c0f6f129ebb424569421ed07498a314683a74ad15b1137c9d2228511095d152783a4c24d11569bd730b01ce76ad7a8216f136a7436853a0327948a2ad48927252ad0ad93a2a6d25d72b7))
(br 71
(br 91
(k 6 8 0x4b8aebd4dab912748ad48aa7a1b57248a94309223d4e21eb291eb3b294b29d075c1d13888830a240a9cb927694c4deaad)
(k 7 11 0x16a56d76264bb06d4c94a2655ab9176b537c8c5291114aa76296a20f112845292e5715a6f5c869445770b14a5d96a4ec8ea857212752ad44099252ae596f30913d66a6494a244b53247b2728a9e2a59d8912d4c90b53e9227b17262a96262227d2b4308ad3cb148a86189b25d6ab))
(br 135
(k 7 11 0x28626b531443ae4314b93baac1ad4a41d8abb1099d96a79b2c52a0e3d50744d5a16475a26a789d9da9596b70635b869245561725aa4c758ad52aac2b4da44e0e529072b5d6b70ee31488ae60e872c8ad15a52d744896a5694abb848731314268683a1ca18b9988b92967a56cec5cbade6a7)
(br 151
(k 7 12 0x22b1156b0c61a5cb71ea17261a862a21e229b122455115c8b5849360da848b98aa4c5ba6f115685bd6d097aa9c7a9363d52e4754a758b92d462a9a8ea96122ec4ad768719278adc5a8975cbcc295e69b8ab2c5a8a522252aec48ad54e47455bd58a14e9316e0f30926cea30e5255c446196ef5568c3508ad4745a95a5f0618ea840752acf34556a3b1115af51568e9235dcb57307)
(br 63
(k 7 10 0x11142c808b71ed5b1341c47676326174f1325097242c5cc1c6196f1356984196b714ac309b2b587238985c9934f17250c4e173914f41e1611d9d91d2d5435f898c315b3b9b8a12b43b8eb9e95aa71869b91c5415723628f532c52ab56e1111de26ad20289a2252a6d86f1)
(k 7 12 0x1130b730d5a25c615cc1ccb113425154388ec1d136185c97664a9e1644cad20eb932c899971d1723bc2cdf4f1426589d4d8ad314c32e4619e69b32d2e13acb5b90719685a1c7a87556adc529d62b626ab5385cbcc1768e9e6a583b0c83a9c4d59644d4e196bb4da1626ca16189b22acb79a1cbe0ee8989783ae479a263d5063bab479a6c5bb2cdf3f))))))))))))))
(br 131
(br 99
(br 97
(br 83
(br 84
(k 7 11 0x2a23acbd053cc56c6c43506569e645ceaeb2a217cea9b0de468ea2226f1d6af488a10eb218e897cb497c443ad1a4cabd5b3d08d57a222632d444174933aa863a4b4a12bde715246888811f663246755685f284759f6919d63b1f)
(br 72
(k 6 11 0x23c96c7c75abc2bd1108f4bd1f969cc468fb37c9ea2ad29223639e0527869f2111ae9f25d256a2544750eb290ab3795f3d2371f9089e9d5e2c90f1558fb3ad1e3ad5e47464c84919928ecb63ea1)
(k 7 12 0xaf5691f2bd322355940464ab29abcc3ec75422642363647d117db24db150758e92d2a88f9d4da23d1f06f4491e6d1d64cabd5b09135205e68e8a8902f38a9354444a5d6f34749a937408aca6a4579c5542850f39695e090cf457c55025666af3405422bc4d9f68d6488ba52918de9fa5e8923c4c85b449b44cabd5af1)))
(br 128
(k 7 12 0x4aabc57d1b8e88f47caf9087d1571d8a83eaac8f2bde2a10934d89b284fa1e6918af939054462a26c499ec6b81a3e7ab509ba78a113d918f151653034789b1368f8f9032226f07755c7c23f5b3d91145a3d1222d031226f12a2be794d90548c7c8a9e21e52a45d22af1115a8c957cf31431d90a123cd058a95f414f37892b4a51181a3cd6ad)
(k 7 10 0x2d4a911ea1142f3045a85112f8a12572f2b6f34451ead09b5a9562228f5688f21542c91232dcea16eb52a50648d112dd2211eb5648424b51e4beab2567da0c0e64dada3d5b1f1153a92b3ae5220c0ea799583aceaa10c2958ec7d521064f1068fa8428499959928f5a853dd72908abad92b519275a56992555e93)))
(br 121
(br 87
(k 7 12 0x37a0c7b1063d883254bf37d6c478a2ab26f0de40bad0623cf7330f620c815095b4cd2ab11563d846c244892a6fad84aaac23eb22466a7b99b14132bf2b41851599a3cf6285562147892ab122ec513a2b53222ec92054315759fc998a8cac49e967b115978612a52b0c32fa8bad1e4d5294cc4851599d2ca290924884cbea32b5fa4c2062e544de242949bd26a7)
(br 117
(k 7 11 0xb523219255d9642254b594a74548789032d5685f16a8f0c9569fd4315091205ea212f547837a4d521bc771ea5f55b144aa4e4b45ac9664ca4c5428969e28a97c78864d262a7f509491fd26b122e22a5d4d55623a8a855d3e535909a8129e3d6bf353f899a4cf5099a4a5a1033562a7a5353599934274b53c491a7ca4de1ea50a0449e5a7a9bc5496a50a4d1ea7)
(br 122
(k 6 8 0x2a65a15765908ab94a748489120516212935487155b144a63a8484e9233d1594295333878a922d4b0e6ab9088b11239bee4ea7)
(k 7 11 0x589428b26635a3c9311e43c8f459f6a70a153a1e24c29d26a19087d8b129cba378a749ca65b1d1233ed4e3c45495a539631526a14e6948b165a26a40ab4a907b56c04404919a952c50975fac40912f9233fab6021fc7317d8aab818c508f314e6a9202b50f645a56b1202202389cd8a53aad2709))))
(br 91
(br 128
(k 6 9 0x7f55a841571f40d5b0916a16b274e893c0d5a12c939589312756c4516206ad0fe8ea85569116a5353a22b2b828ad27456ad652485154263a244a12562eaf)
(br 88
(k 6 10 0x4545692b0907dccc7796a0611d7da127b8f8832127b22c96a3efb56a443c4b54190f4748ba132b4aabc9793a3ed5a4a52a27448ab6224995e4bc7324c3248bc762a789fd42eb)
(br 78
(br 117
(k 6 9 0x9089796c5c0c2ad57c149599244c4b55d8b97d5b1108f2564e486c648493959212447da863a2235d48490a849564ca424d1e07f8ba863a2bc8ea2ea14455a1fcaf24288a3c7d87f8ba859315)
(k 7 10 0x11512d8f9338984a94247bec5a9057dc7c979f294a0a88cce4e9123aa0a0a475057d848a2c93a5afb94bd411ec97ca3a12a56d2c49cae0a32448ab4308ad3dd6c1aea649cae521f421e6f99a55564748ea5435ab62eaf))
(k 6 10 0x22c285d6b50fa84864abca15a80ad94a44a97dbd42ad5b0944c7c5796a548af12664bac7d8fb1d50881226185d6a112b2ac81c5d118488ba851175a255b15))))
(br 85
(br 87
(k 7 11 0x324e293404485924ad013256a4ad1d4041e4bec98ba742562a61f3313337c5d3a22e84cac4a51f82a5f0f4756227602950b11927f9783fa26c926a4ec048f8d622ac93fc762ea104a9bc7c9f5098789327490a12958e828a84a54d70f4765e4c50911f4ac7453d114ec062ec5)
(br 117
(k 7 12 0x4bd0525ab1143291358b8a11fc90a5a6f94890cfe22a703fcb62e1ea8f9765e3151547e6a17c455167f47c4fd5f3f95f8fa9e22ad25a9e84b562489425d14e4b52a6f24e5225a889435f4be2a424aea122f94f5f45e3f1d0a14cd3a16b2d2522565af15882b49b2862e7f112498ff2f8a89b17c4dcbc3fc5e3ec9)
(br 122
(k 6 11 0x11184c7c37a3e1bc4851156a1f2f99a742749789b22e6aad908ad7889d388889e2ad1f288c3d1254b144750f4e90f42844cde87dac9ea533529699c44434ea2eb25222b48fb25e2a7)
(br 132
(k 7 9 0xf113626d5b1114e4da4c40d2f4455a2c63b150de1a4a8c0c44c455a4b5118e92d4461ec524612b1d498244892f87d2baa8ab4ff3529a5355b2381c044692654d5b399225144492b0f4748ec0497a3a93444f31f)
(k 7 11 0x1292742fcac4e888a454ead03ebc54e8a88fcb5214548a97d3ac90ad22a8ba462fa76928889d8fc044a90150852c7350a23210738fcb54e2532d2524fe03211325485f50c55371d2422df299692d8789fc0488ccc78901222a7489bc1e3115689694256a451d94850c84f1809fe2e111a287f2229196ca4968ad22296b25e3330fe26aa13ec565f13)))))
(br 139
(br 61
(k 7 9 0x8515b1f18a2b62b11091969158fc745888b569665fa3e26b011333cc7d370911f5484aa2d622623fc444dc7d5aeb099cc53a31522122c50be9d56848b144b5152fa763a222b50c299103849e25aa44a7a7602af)
(br 55
(k 7 10 0x2454e45c4c4b94e222b145c240854aa2d622232b25b1d162c9598692229125b1d53bac26275a7666202951d64acb598a3a9d359014748aa3a4a501a7c6c2458a4abacfe4744567e84a3a2b50147480df48ab269f1b1228ebad4eaf)
(k 7 10 0x284a7096888a45e2ad1114b5e2b145c4c45c2425c4563a4b592a1589152663fa3e975684e853e2ac9509fd66eb2022759248850c563a13a4c915509fc2128d9a884c0450c750245592a78d8545554f4bab11154e93222ac9509fdd6af)))
(br 145
(k 7 10 0x538ad0eeb1458b516abf17e8e887c7636a7498a7a66ad0de2f97eb111e49ad45492d58c74f69108b6290380834a3eb123a4b50347d5ac51035896a47c9ac0d5b013d88ea44b51325fac443e36a749c2464893ad53a474ad6284c90384ab488a061fe6284ad602132a9152648852457ea712948992554c9539034c50980ad5269b)
(br 117
(k 6 9 0x132c94ac2458a4cd094a9ac64a124c92a9b05d22666849328309b3a92222506a923a648c9508c94a8a141ac44788f268994147528506b5)
(k 7 13 0x29ca92c4b535d6c4cd5153d2d2b15252d4f1d058c7491ad8732d4b195c2422eb647cc5a5a5622c62d2d4e29c6294e7354bd42130f474c92448a9b69a29d332d6521228e9934d12264c169616b294144561ea885b5fa6656af078c15090da9957895a3a9954878a5b6b1e329046c8523551323ac74c9539094c455493ca52264a9d6a9b))))))))
(br 91
(br 129
(br 93
(br 74
(k 6 10 0x93bec51e42c3066becc3968b2b0e42868558ea594c3211862f9565069b1f24e14c3b90d46132f09597d27849214b447d3587231274894a7a95f4bd9a3d5f60f32121a2b68a96a449088f48b358729)
(k 7 10 0x14789ad47d8a3c4d6a9d226579ea17612a90aba382fc241fe4296c4c5ac9ebe13c5b44c2bcc683186455518497e5e2a30911e2d4bf270ee23cbe0f24890236a3e9ac3918cd3ec1ed6b3ba261841ecee9166ad44851e0eeb51b51215e7748b0e52ad))
(br 128
(k 7 10 0x1271138bcd4334c39ec8c3362e2bd862442b523453356b2916a255875b03cc84cd2458644ccd5156a84cac26aad2c49499a44447ca6269dad90944cfe15a6197284afd268b15e5159a22e5ad1c51652454910fab59a9fe260ad3fcd49ac8e12ab)
(br 88
(k 6 7 0xb52529596a4a5f72726a1172d1165ad16528ac4c579f6254ea25a6d2d6565352d25b474888b23e6d1f67f25a8fa455b09)
(br 138
(k 6 9 0x1264a5f6b915a2a4ad44890c5d3acd15b4de8a4a526648a928aa13ab0c3f8da6191622e5f130fe2a5262d4a93a8811264bd2d3fc455b09)
(k 7 10 0x44c38d14f50ab89c5c9095a8795b1ea899fd228b15a1175b9383b9ecab22e26b53ec5c8f57d96a2b49595b2117e912b67d848ab68ab561a4c0eb09959567d895b0c2ae570991891122c3186b59485492d4896ac31f6cd02b523297dbd4418b59589548d2d48848d354156c251216b2949c465f6cd12904b4ac86568782452b297dbd53b1f)))))
(br 89
(br 122
(k 6 10 0x8b3ec324612259a0eb3ed1b0f13fa59d552142309030f1d53a20d1d32652a71524ea8a2a4cd75898a52ad1293fb25e30b)
(br 80
(k 6 9 0x1862a789fc4d4fe1fcf254c743ee2a78a943f88590d8a9fcf221ea754ae4859624e82c55a64a3b17031cde2a3251da4becfe4744a53a54c3d4eeb)
(br 136
(k 7 10 0x53b34668fb3ad2e21a8d0fe91b354eb90da3acf1424849b52eb107f8a8b1759011273acf29766ab4758871727d9d61604d75a1e36a1d622168321e8d1163984fea6eb42d0e7553aa420c3cab62a455123c441a1ea9588869b4cd53a941fe2e53842cadaec4c56d2487a9cd24747d8ab53c3d4a25255ccc2ba7f5591aa70eafb2264acad75c5d9a9d)
(k 7 11 0x116ad11aa7172759622354ea91218b87f8ea521c46920485a3c1ce3a7f75a745c81a5d666a255a5484ab34458cd46ae4a3a3a3ee1ea95391721e3a90f399c42aa048e90f9488e95a7f8b9a4978f95382acd32f48e663ad21226759be2e3c652cd4e8a927443d164cd2a4244d54997bad2e4a5174e9a5632d))))
(br 84
(br 143
(br 139
(k 5 8 0xa72944a94ecd14eb9084a0d334494ec323a4251258885cfd4e9109556962af)
(k 7 11 0x12d4543b927454fb31ab449df655c7449cee4ccc6bb0d685885c9d095da3a0e72387c34444793a8a6ab4c60e69395f11a590f558af445762e4cd2d4c385c843356a1ecaba9921464f108ea46bb0520ac31864164eb585cfc4265e455098e884c74ea17c7da125ac9c5aa42c3af933115a2a4299b0cb5a69273d449ae4af04ad065a8a9412468ac38287326684abd572b))
(br 87
(k 7 9 0x75a566356c244155ac31f282a2211f3345cb21bc4ae67050ee2046f35c5d5a9d12b84a2e2566b20e6685ac482a9a53e5a41498cb52a5692f2b4242959868ea8a56122444ce5a908830d68721677a8a5586bb)
(br 122
(k 6 10 0x9124223aeb9f9d451d53759f70f04852ac329e7e29cfb1f695d4484d1d1e246a71f2fb4261ebb28a23d2210ebb5140da879a8de91538897d8bb24e88cfde24bc234755395b27475d70b)
(br 136
(br 135
(k 5 9 0x3345299b15093ab52252a12bb2c4b923a5c99a21d76335f64fdd6a7)
(k 7 12 0x1f6245d6a7056c2d122b53a588c35d843c2c2428ed1cea1cca9a2d5a1cc859bd22eb23a48986bb53cfc498759ac2750b75a5c61a0c4196c619722ed0b11584cacbe935688922c8d2165da1c4590e20cad468b51d5225b0ad1d49e93538eb2e461ab4418eb569224563a5f50cbc2b4669d73d5386695f4bdd6ad8a8832451d1228eaae1620a55a4444e667d96a84a1d768f))
(br 150
(k 7 11 0xcd22e2d8911730f4590f7d845c3487a43230fb48be4a3a1f051f7179ea9c55a7e95a3a45d2f47506475191162dcbd5a334b987c5423a99a1e954387748ac423e8e4241c54e184b14ac750e425270be932a2a39dd220959acfc49cbd86bb)
(k 7 10 0x474a5c8493a12b110930e46485478eaec2755a4754e10ebb47c5423a4f15a21d7621e3a4351d3ac9e9e434a296b1503aa469b210ea0f505539631d9fc2c42d5a5d9218e83aa9c93a1242e425f978a8a2b0922a90ae43c5052055aeb47a4c90a6a8692121a90a3a8f858a713b0b1273ae170d0753aca789d29e7f2185c7456a2e27e758ec5692a1))))))
(br 124
(br 150
(k 7 10 0x1167da446684a9f6cd878cd6491721e8b3ec4a82da559b3348a745a8fb2e61e649272ac61a4efb4883ec634e92b0f156c92529a8348e237ccd567da459aa71562a2449b4cd538a72456a224912527119a48deaa74e83edea57a7448923538af6184f16caf15e619990f7db352abb)
(br 144
(k 7 11 0x5a9727d27424616216915394f29ec307faec4d278084acfa4887d2164b2468b134ea842346d539769e842d925da8a2367aa76693b11091324c2668b5498912d48d07f4ab3602202a69f4a2a84a09012469a954e89d040b3586955dabc4e855a454e29ca51869527576f5)
(k 7 10 0x404bb1ea64a02535054890511e16d4ebb2225095f01a2a748885d83b8c69164a9dea4044aaed5ecd1114e885b25015783ba44489920ee875dc454e10ba2c0542b507d809314a527538af5d893a8449e8b11266286ba5dabc49df641576f54e91128480abd6a4c4bb13a4a52b010fb4e83ed1e9d246a79ec444f53153bd59b0f)))
(br 74
(br 144
(br 78
(k 7 11 0xa7abc2ad417a94157c7c595d612d349934d66ccca794e284af80c745085dc4d2748933669eb2311d4391d2bd562ed2724c93a8423c6b99abca7c7e9b0b25a4899a11d7ad04de3d47a8611de5a9145847e4e911e21dd42eb25a0d34f8fb348e976f553ca4a5a16252859dc85a96a18994b4b425ec71f6685b27e7712242e3aa1758eb4755f17)
(br 93
(k 7 10 0x80c750b1872924c2531342522244616193306191d95510c253d133bca59b2d14a848a7c2d9a0ef0b25a66ca5871f091a9cc394bd442d9a42ea24760242c978958ee51336174d2acc225a388711a4513b8ad3cb0e52af)
(k 7 10 0x55abcf1127618c278ca4a59d64593f16c75a8445d571f1ea335560fea110f669ddd72948a9c3a8fe1e52623a7923a1dd4e3fa454249c539638bb34c38f89319a56a3a6157c2c30d424995e2851f25685abcc24a457cd4284f24895f1d93830e3aa115aaf4b8af7891f2168b90b3fabd9b01)))
(br 134
(k 6 9 0x25d2712993a9c93ac40ea5b539234a5ea4a586bb12212b57ac4bb998b11e42c65a9107791aee3f0917612d48cb8cd666bb42d022243baec7aa3e48d1708b938ef2996a9d22cd)
(br 139
(k 7 10 0x334579d666bc44742ba669ae57015791d8fc241fd9a1d6f1071324fecd27e3ee3e475133acfb94a454e2c294a2691256af055a463e0b6f199b34488d23c67e5788e984f128e9194bad3a47509116b906d95abc0d6973495eeb11647ceb7d8f13b92b57a45632d)
(k 6 10 0x23e892c48e90587aec949273ae0a47ceb8ea74589333ecc3475235d830abc4c6667da448fc75234ecb48fa169492d47e3a80b340f3458f87a99a96aec96c7e4615eb11631f0ab3cc063b09))))
(br 134
(br 69
(k 7 12 0xb50f266922b91eaa50cd3ae22449094547ab350222449e52931ea3b8f541aed2222a7f122935cab45ca2a4ce123ad095a856c459a2134925266a12f523a758b5938b566c443352724f433ac82a234b9e8cd9995543e532d48a9c969273ad223ad6a16a934b612b1)
(br 59
(k 7 12 0x7595eb515649962b916a22a8496a61cdcb9479091d684ad52625293212b124e1fe430b0a4c9d6a84890a137161aed22ad22a4888ac2c9587185c9c49a16eb5aa842ecda6685dc24eb5a89f91f0d2554a73f93c2c9391d9f87f43c45ca63fcfe7a3350f94bac90a461d6864852d2171fa5aed22a7)
(k 6 10 0x75ac4a72ec21c7585976075939d65da454f2115e5c8bb61843abe163ae2f150932bc91588af5d9174745ccacbb8f82da2ead2ee2b09091568892ed4acd)))
(br 139
(br 64
(k 7 10 0x612122122465ab15ca5c8f9e2968772165f3fab4484f1117155688fab51515af158912a50f14b6264451f6682f8ee7f7590b3ac42cde8f97ca5890d3cde6b57896c748fb357e9d0f17d911458a511685c4d3a23f0b4248fa22f14b52213b1d08d3fab44b4fe9175a9c474ea476020d652d0b3ecff1d3ae2a15f4b4b43ecfe9689fc2e431d25a325818a89725e969cc3fc563aeb4e9133ade2a1)
(k 6 11 0x2c49d1fc424cd53c78c4ceb3fa9c19abf4e8b958866972ad1631d00d489aa9a53d078d562675a3b293fa454f2d1d625ead2fe6622675ab4fe4242b66680c4c0893fa7aad9fbad4f11))
(k 7 11 0xb52943365a888bb7a9229d11d222cd3d53abf19a19a8ecb466a3b113d53a4f4f55291d4a49312399a7a474eb336532d0e6274cd919093356b111239e93594bd522a708aa94fe499414b494a1e80a354eb90ab858912e65229cbb173299683195694a4443d5631a52b9498a7212751762e4eb8ad7c52853c9c5ac4d2224573290a77590b89aae220478ef4f48ca5eaad))))))))
(br 95
(br 89
(br 133
(k 6 9 0x90a842150e1768528421d76b593a940fe875293a10f37133111a2ad50f0150b341be4e6688378bd41bd3a5088713a6f668a510237a748aa431d8b94506d3e642bb0de9d4c8991427f14541a756aaf)
(k 7 10 0x2562bce2c522a43c8384ac410b0958884bed4a4b5211b5324449907188a956abb2126287aa65762d50913350b36024cc4da12b10cd40d367109b84881a6d9b0137c8c0fe87446022d4855289d3145696a4ec055e2c529142578af284ff152026293b218e82855a7f15a1fd218ea744f5360af989bd3a4543fc754301668832b4569fc5295ab123a56b144d9358189957c061317))
(br 69
(br 97
(k 7 10 0x49822491264d70324e02b512225291498998cd91a2e6b2b2a2a3b3580a8450a220d6a1135424d70380845d23113d44a51112335adc0d8a08d48ca444a84f58592d425151223a84f4c8309273c4b29194c843a9234c8f52e49194c0d26ad)
(br 139
(k 6 8 0x1152c4a72230125ab90a74888ac4563569154c602cd202858b129c9a8baa18a91596c743fa022458a101819fc88ccd62111a598d4f09)
(br 133
(k 6 11 0x143211232d50d0b9ca4879aa847c8b510ea786c464e910a1142f95aa2a15ab512756c448ea8642b914e4853a29cb59382d57248a9c90a750e1023d90e4766b2150b34284a7488a1869e2f5)
(br 145
(k 7 8 0xa1314b1132adaec7a891206485eaad4e96214d84c0e026f10d8284cc86668e829d232d1762ecad94c85ea13348cb453832ca55b210ad3790509156ca4beb55c8b12b42b57640e034d101568ad5ca661293)
(k 7 11 0x8ea84c511d50a748490981ac490893cb5094ce1a88a3a4447aa22f91427ac361ea716b9684dae44dad4b11f29d8889d2d45aae606bb2227c8949ccb590933296a78688aa53218e886ac42b67331932ad84813a874a522a124243666434488c32194ab5ea4a5153e494977212128a89190ab42b6522b54b2ee5a84a2b0d05f87a565d85f243630bf2756ad57293)))))
(br 64
(br 139
(br 132
(k 5 7 0x2b48907f578af56c041ed2e20c439ac7b4887f15e6d2aa914dac42be3629536a7)
(k 7 12 0x9b18a4eabc2c4c54889589b79abd3b2d0b62e4a54285393b69484569e67f57c544e95a22b1f528ad4550115ac5292808b2c2cbe9d57bc448a3e172852bc4e8733fa862a2848a84ea86027390c741e61324dabca1a58a17d9fe2a0fea1242af8584dc844895a2b4f357cc44b66290c753a11512f21b1a841cd3aaf17227f212431d50a6e02cd))
(br 129
(k 7 9 0x3ec90a2a9915a4c8ad2ee2b091114357612651577098aa1c378bb405324acbb29b0184c8c8097226dea24cbb2bcf523e8ab35320bba6a96a2cbc2b54d91c0612f315a1d522798ad3ce2a24479abc47926ad6287899aa10d6af0489ad1e49ab602c3)
(k 7 11 0x30c5c8619e691539762e40ea9193a9cc385c84143338590b3cd8715246294a1859e642d86cd0a6a966323f2b978bb0bba6c7e4625aa4aec8929aa0ac452e5e4d54d99a571579c2449e7a29e023ecf315ebb2171b217274e8f324451d233cd3abb968af2ec2be022ba4eabe1624c4eabd769912691857aede62bc5755f3149e16a718a80b0e422bc889e6fb090a655f0b4059af9)))
(br 124
(br 49
(k 6 12 0x42cbb404daaf4c85da9d725087ab14bb2165d9b54b21081c864e176799c68a4b42ede685a2f2121727216132539c5e745578fb25a90bcc91aedea9d0bb4e857c2c389f6bb5292311190c2d4ecd)
(k 7 13 0x10f4845aa42c30915293a2ed015ac9c79931334404a731586244b585d163612226b015ac2e4e19b4510b4c986471727319a4ad5585866d1d3580ad642af03ed41a2ca53a12346a9d9a3144a4a7798a791aee42f51234c98a1269128a7aa74a2ad44cb36523345156ac380c0c5a8af3d53a5c8a74887987149a745cad44c4a3bd5e6498f526cb991a65772d))
(k 7 12 0x454564a594a2abb1154a4b15aa4e3edea23e8acac4cab612931363d480c25272308fab426e6b0184c5c5dad6264b1a089312c49a6d6a1234c96abb5c880ad42ee528aa659a4a448d3b417a89ad443892f4ad631526e26e464d6570184bcc5a9222bd5a2b4898fa2a3cc911e648abc1ad1e49ab58a29aaccad172b249ca52315e24d5a4dcd602c3)))))
(br 87
(br 139
(br 98
(br 46
(k 5 7 0x4544ac247889584a2af32423ad318ab242356654878a6d02ad22a84a431d)
(br 167
(k 7 11 0x9abc5091032d236406128aa5a6d09d96a2a234958484693681255e27f25a2745768e9aa345751a4ea0602234a52a44753a4da055a1029b2941b54e859368d2163593655a759321096a05364252d4a84e87b4da055a2163fa345993a44cb94da0592eb12d759094b4d61e2848eb90a5a531723fa6ece42440eab210de31bc52d2f94b4f5054b6a291)
(k 7 11 0x1315441869740e9a9e881a4452ab45693ac9aea3b211e61934d4e88156bc41f6ba568958ec2496a421e69524456a05e24c44c502ad24426d5a48c852d89840cb448c842628156bc5d6282951668d1474acb61365)))
(br 83
(br 117
(k 6 8 0x15245502f315121ca159ad4284ad1e33f0d6a54091126488a341ad0e5d0d6815484292365123514a52ac3)
(br 133
(k 7 12 0x98a3aa90f998ad498a022563acd0aaa458606d61a5caad748caaaa99886f4d6263245493aa18e82ce8e8d2b43f8955550f1d13d46b259b211029a84d642816199af116a5687f6482e6d2f32b440b26623259a1fe3b15)
(k 7 12 0x3245492acd1e22964248a3a8487f6698c455213692d489523e56a13a90a2a78a0592234c9668b512d454f198b25e69b28e80a3a262f92cd6a4b440515409f3314759221480a3480a559a4249126284c051d14212e02cd2ba96a2a988a18e8b366b250e4051d4d421e3a23602cd22a6692227a8aa04f99889ec848a9b478a2a7f2469ec93188d15a649a47c85d5493d40499c55037125280a55871b)))
(br 88
(k 6 8 0x78a048aa843b942b525647d478e9921024a9750d488559027f3ac4c9366d8a88eda44a91d428eb26cdb41095a3cb612b9)
(br 78
(k 7 9 0x75bcc6f2fa0417d010e64b69e6f40a6c2acee40a842b4a13b8832630115a809ed66b515217c809ad022a4808f64c4aac05e6814d8a9133379e61fd212020f623333da055a0fe90c744cd21266899bd02ad06f3fc056621c80838c863a6f23a968f390a052acd)
(br 63
(k 7 11 0x29a9ea3b4b5c98459ad45c8f34ab342559af1071648334ee99568c905f66a0464a64648c93cce2b54d853d92205e6cd19a53d671d508ad136205431d075956774c8ab3ad424db2573150ab0da9b8a91d53535506121b426e9f153c59216640a842b4a13d9214ccf31bd029b0de40a559a11a770f61ed4246acd6b01)
(k 6 10 0x8a9e248902a110284a542655a45542c91024b843acca6a6e99a429ea05420a2ab21c6f21290909a6a052acd10e21c9981956b5))))))
(br 97
(br 98
(k 7 10 0x475091e648cb480a3a23a795d94d4752d48c84534f34092a29a810f2959092f4d45dd342548d90ca44abccda445355341b48f293cd230312b4b8874152629a96aec96bcca2a5a75a431d4a83b91c90a0a8ed3d22a912a12abb3cd52f9)
(br 83
(br 124
(k 6 9 0x82c2c7982ea1d76a90995d992cd04890b335dcb41225d1f4aa9b464b3616282144c9a6a5a6d12a4cb357721082a44a9ae891869292ecc951e5a202952659b1b)
(br 134
(k 6 8 0x15a285226498c549514888abcd02bb0a92460b1b142a892921d9a266812862a4bd5b1934f29a94cfe430b0817995a4883ba443bbcd422346f1228ea1d053cd52eb)
(k 7 10 0x2eea26d14291094c76362b6161c53529576cd050c750e544cd4c91b119568a18ec2cc626576454a8bacbb79840ab51d2ec8d86d132ad859767311a488bb438633acbb79976422851515a48c1420437a355a28482d452241c2c37906eb17d0bb5143aee7ea9)))
(br 93
(br 74
(k 7 12 0x15140cf90f94151912785c36a2a903d4c351549291f286d45232d25a868914ccc280aa309101b491d29a0c6799ad44474f32993881202a8aee43cd421caba8a53473b87d2b43cd02498fa36d3440c342fc749493f79a5e2536754479be68f2d30c84184a89c412ce321a3821d32619a94a43496be4a39691865e85c844869a8ec0502cd)
(k 6 10 0x2a30d25af9049d4fa8c8515334da11356e42939b5f2990774888124c908da99079d1cee918187b20a9326552ad))
(k 6 9 0x2b48fa229a902a119a5a8b550be495a061278e9e46d90a122ab213e52908195c759a9510181885ad5f2253031324bd2b82aa55a4142a47990c2c1e643290f284c052a93))))
(br 121
(br 84
(k 7 12 0xa09850915a4b515486669d2c421c811ed1e0e2474c21b45b4fd0393a3c56a069b4c8999338ad9c3ba1b0f07b56d4612bb10e21c8126a7c9ed1e26c4a84ac7cee4dd04de2a32b12a48aa33584b1411b21456161bdd626ceb3e58a0c6812423b93326b5b31a1d76a7)
(br 124
(k 7 11 0xbb053aee1e2ec9b314a70e24094e29d774593a742542053aa713618d4e4aa65772d20249d4e0ba36a9d7214e5d0aea3c9b4c851539b44a9321dd4e9d5dc8480812b2d99c853a1029511e4da6576cd13a2430b538a2c8602b5)
(br 129
(k 7 10 0x11524e9ac644d9ea5c85c93b215dd044557225e712759a26c484cd4d84753d1e6d0f50db459090f9692966a5576990cd809624b44a97248cd58a4b52f49d7709162498a2a0c4993a80a3cf6274932c536b5)
(k 7 10 0x58c2447612c5334809223694d574c20da53ca41b5324753584c043b94d1025f43d1e6105f9994e9d5d90b1029d14a4390229481848a38c3650ff294caed9b2119a22a84ae4b5499152d50958890ae466a54909f4309621623b1355366715408ef095d9214251542c5abac4251540aed4f0d))))
(br 133
(br 90
(k 6 9 0x1226f2ac48a1c959272660264972262c953898c0451531ae99b210871be0264c9ceef9038ca505469322644551e509fcaa9112855a2534580a74f62852b27a468a166c050eb3)
(br 83
(br 89
(k 6 9 0xa51024caec5494266c747899b0122a0fe8d78894a359ac9094a359a3363a3c4cd8081c59a788f194a3499649bc8ea0245436c84f15d8a1294485435514290c744aaec9fc059a87)
(k 7 15 0x911023c54a16d0ebb056a64de2ed0ecd0de4c89119b1d0eebb4388aa32ad132bb0cd2864e8ac74c62c48d1768ea042048d5691d489066f122418492222ed4576879f80bb2ecf426c74ad1725dd35023351a6319a991064886d175768790aa44d5520875da768a40443a0abb3264e2ab3517664cc50149d9a2e410f4d3693abb324555194391a64b3642f9176284bb252c9908c98a850a1d9b0d))
(br 76
(k 5 7 0x1772133466aa40da4ec857666be41ec93a2a6d26a6487b09a8752c841ed3a0f29d90be576b3)
(k 7 12 0x4e9adf2c512a245f254ae44eaa2b30953f890a5456a02b34eb341765cc852a1922558a5cc85f22b44191ebb29a56a1ab95483dc85150454f6a164ca454942875982047b59a740fe7b2028759a84558bb4049acad0e9566984314534b49e35d3195d5590ebb0c61768143956cd908c92ec56977153361a2744883c93b01628aeaad932112b29b014ab35f27d))))
(br 151
(br 85
(k 6 8 0xbb09d90b14425722431d05f4990947c3d8a2e4a7a1a424ba8f5daa43093a257095890912184c74486569992b84c3d8a3348e99a991e21849d909f4244a8c86060bf1d3350d95c257695)
(br 73
(k 7 12 0xc509925b33b3aec4d9d614e84d4c82a6c2b612eb628176664249990d9d76a90c62d509456961f417d4b31c25770d0b532536316965dbe4254a9879e2516421294ac3c90be5322e4c506d62a1c99849455acac628992d42f96a62c265616b2926536264535062fc257703)
(k 7 12 0x909217cb145a86b5886b62cac4244acd6a926628f0f47612b362bac426562a30981884cad8a33413b213c4cd4a9f4548b1185514ac25063e53313284cac4c96b84c0d1e2a4266a89852a4555152c24242614a51522a90d44da995983c6872118c99a1a0c7337c86d1cc6354cfc8799a43c6d484968983692c6399acd4ebb)))
(br 85
(k 7 9 0x8aaa494a54548c95091d4aa74869524aac428b0f10f3253b217c90924284c3c56e431d4a847d3337a130f21e43e131d54b14335322e56a2e458c245893ab588881cb49d0995db35050b1336123144eaeccd90c752a2e413b118781de1f098eb1423d3284aed5347)
(k 6 10 0x1732925a909e284cac4752b4393282aa488a1e10e2e5333313294d4e4218a5a92d5c85a8954eca6a7450999092d94bd6365144ccb4a6a52254b94cc84b595be45c887176997c89913656ad65303)))))))
(br 83
(br 139
(br 143
(k 7 11 0x4fc6496a315e28aa948ac748a8910ff15485020c6fb26d52b909555c24254a93787da54b9318a124248a5556cd1f62ae122ae663ed0948866a54912a4ab19a4f53554c2e42c313d0c396a568e1524bb0d0225a750c390a1a88a448c9560e6a961ab466c767e14761a565230ca118666a554aeb)
(br 63
(br 136
(k 5 9 0xfb27e9b133559367dc5478c4c22afb438fb52cc64cd1355b3418e96226ad55c2412156aad72eb)
(k 7 12 0x109455726698c2e5095a99a33592ab1e24d61222a849228eae48aa12b5a4a14899158491d11d40a6c3791d3cd02eb04ba388b9a91391845bad1340a458a2448eacd9a102ad06340a531d1023ad6626cfb43957475c87709ba5a3698ae4a5c7499877a5b35932d1158e9d6484b5202649352163a75c55720a559c742cd570114f21d6655b259aa1))
(br 151
(k 6 10 0x172669154ce6a3cd0944d1d378b92267db0d024cc5b64cb448572166c966a26484458b7158ea8461955488a5c2422ca999c4ccd30d5a2cd9311)
(br 159
(br 55
(k 6 10 0x4852d23642a5acd055c552d5c90b3ec64922ab6692d19b114dcc442a5b1d111908ab96c4c90a229683aaa254ad5062e4c5335223363aeb)
(k 7 11 0x1133ac3ad6b4911d62854c846d5c89d6487ca2675a0c5c99b013256a87222648a11b4a95c99a6312a33496a226d0771a537214b87dcb4a1445524b454a0c968a175c750ac30cd2267599b11b89562272d0ab98a2675c455a222b544c50a22b9222cd80890a2a52d24429212457258a852d8e92124248a85114b5925f))
(br 55
(k 7 10 0x4552d47509242969018d92d8ea128722296a6c8491190a5b132128a91598a5219b478891d28e8118a9596bac368c9909d62e4c94888da1c8d2456a24484a36b51e6eb19a8ea0278a13574282157266c6c8c8d29b2422156a25522ab12279bae5b4f)
(k 6 10 0x75a4248ae454b0cb53248a884d5c912d50e46ceb61a148e855e1735908eb8aa842ad5a46e3a0da75922c51d6b5798f344c690959096a48aac4ac6d932d))))))
(br 89
(br 85
(k 7 12 0x113222eb3348aa1266d248496a4e89566c84254a130929162309431522b094293a2429d254b90fea166c748484567e855c92344491a859b011e22256a21ca12559ac921a4e87598475c456a21b2d2a7118a897a8f2d25b1d1315ca3a75c442e65af92b252a470d4283fa349524288a7480a22404999f31138a14469294bd0e3f8731fc7725e91a530d42a859b0f)
(br 133
(br 122
(k 5 9 0xea73474de49d0e1d51d75aa44fd2f438ea5d88d1fc4a9bd92cd09926a875d88d1b446b3592f1)
(k 7 11 0x2d4eb2425496ab92023363a23ab9a48bb4048ac74336023363b5743a143251d938c99488511aa927a46ad57227a8d6691d28e51e7e7575816b4593d7c44d6a66a4f2f2aa8a90a788bb475522948d669313343accda39d493a6266aed015acfd0f110b53342d4e6a52b8b516a7519b014750e242b9242cd3265e192cd21cfea1))
(k 6 8 0x5ac509eb0f0c2a8a4212c89a67494293f49c66cce22bb1116687f8e91d848999b4b5939113d4f987bec808b93363723)))
(br 124
(br 102
(k 7 10 0x26c632d4649167d831cb4274c7115da1c245015a8875d84f4ea4fcc6c91274fd6a87888bb0dec97ac2c246f546c91cb57618c7787846d337a89d9698c96a427764aac52a024b52164854d1d0112d4852ac919296a44de4b51e1532106f4455283147388c2529211b532bb0da4b5214ab24326224ccfb96a467ec3)
(br 90
(k 6 10 0x4450e6d2027d12655cb4436365364224cab96d3c14b0b3790e21e775594d46d0f498ab96cc442d0e21e7755c4c2ec8b43929405262ec4990e28a912e4df0106f3bb261626a96a2de727)
(br 97
(k 6 8 0x6f42c9b04acb69e4b67ebb1e63b8832ee7e8524e9087dcfe5a444a14842ecfb9fcb51e9125a49d214b4de4b486a4296a0c96a448894796aee7ea9)
(br 92
(k 6 9 0xbaa10632ec148797649a46558458c72f11637c8c45aad232d0634b4ba156a13e95d25d1a4b479bd4db2114743c88aed0e51d0f4989e9d49ea44bb8590b43c7ac85e6a9)
(k 7 11 0x25a6325a89a74445524453a4b44c65af34d92721a8519311027b0f3bbce4f2d4884468a9d4854a152123054ec2c2664623e4e49c4ecc44c94743cb61e264a527642f312248499c3d3aab7aaec8889d9089b548a2bcca8c3c798932228787aa42a61e5dc85eac5)))))
(br 134
(br 97
(br 84
(k 6 10 0x90bd51d10ebb1559392a7aa5a2431d3cd2d242f5a79bc4b67a8a9365d92185cbc24f1d3aa0a7991b2430b31921122635dc7c2b31f1358dbd6165047ad460a4863a2ec75c16233f)
(k 7 10 0xc91025292a254775dc247988fbcd724a85251f85c85921725292b215d9b47992d185113ac79a05723ad42850c950871085a531f64c841cd92a14ab3412734a7f2d093a3cc642d299fa8496a6648d05a9a7f1f4a9292be66cf52d23675a173f246829053cd2396c7cee91))
(br 102
(k 6 8 0x244489bc50a429564c2c2d51611685445762d488aee1687121252916484bab485254a13b84291138922bb0f51d71148ab516ab)
(br 90
(k 6 10 0x930ab91a16770939092396a2c0ea88a969345887a2c3b9be4622c5d992770aa9bcee45a4617270ee2524fe228fa4447e22ad8588aa5a8b79bac24d161dc93116ab91849a2de709)
(br 92
(k 7 11 0x2ec908c7230eb2ee4247e2af304bd269190c2c5588f853a7c2c87a3ef31e6439b6421930b3ce2a22af3849dc43c49a2291978ad2ed0f918871d6ab11a50c2c759eaf39092f42cf38a8214a55593349cbc43d572309399a2af384a2c8ea1e4750f378415164da4c879365da1e5e15a5dd4456a3a3aa9a43c861642551266859418fc848fc55e6a9)
(k 6 10 0x45455a42911051d4c9939ea4854a1dc90a1281212a57988544484864ccdeaf31530b43852c2421ef545a4556bb)))))
(br 84
(br 159
(br 97
(k 7 11 0xeb2d3d4fb07596aec45692508668892655a58e9b198f8bb0dead7ac2c2ee5a8f8853d48fa5a7aab4df05050a1d02484de4d4810b67a90a6f0eaa1398751772d1413ac7c8587575a84bb1d1222b51a44883112910babb438bb2b60b11)
(k 7 9 0x2e4c52d43aa3a9b21e18af53353188bec0ba5b9685ca628edac6388aec5a8b9408b5204ea4c84458a9133447ca18e91ab93187320c8899a91172669eaad17266c74de465214745a9762ee3b491768ebd4475722458a2751d1e35d5d848d74cd5ac450f0b))
(br 144
(k 7 11 0x14288ad47ab1488aec52e5e474a9875459372f62845cbd6a9306311a4d9d5723d4265ea9b628750eab90812655a18ca69b5224b48ea7a96bd4eac549c8c5091d2d48e95ab94989ea3c2b57266cbe2216a5da449e8c6a6ae4cd8fc2ca091a3ad4247cf55d8935abcc12a511d646204932ec4390249c743aa163344a9d63a6fa78952a69b2230b0c288aee5e216750baf32167998c3baee3ec3)
(k 7 11 0xf52127aab4589331d081568ad1b5225a8b8a3a635ca4c489726691547c93976f5a69330b12d28511213555a893cbd22216b90be45b163a53c18e5a22e232f5da1c4bc9125ea7c74bb438a8cb4f554d1f4c8859774f25a99911568fb8e9772f1771f31b0c8ea2a42a5a508c57a8a49eaeb22a969ea492468aa5a7ad44de475154b4a1176144eb1b58af5478bb186759e27ad4461a863ef3)))
(br 69
(k 7 11 0x244b93142d622bb11a235024882352948cbd721424a5232f5aa4c102b95082e51b291d462972638884d572a11725a977114388125e912e448ad5270b13a2469a94a889a5224248d2758a33484c444990988a456a19a59244610d2bb4044894252c74444b248d1184c3d72ab122529ea11a9327a43d1af5285724f4ad12224ca550c9c49c256af3)
(k 7 11 0x474a533444d1d4e91d489531dd9aab09d5590b8f926c511f0c2f579909246cd12726acd859e71f11f7983fca55b91bd4c623a66a3eab42e7e23e49d92f321c2761e8faaceebb1d64bcf547d7625a42e3ec91ea4fcee1de3ebb3693f1dc80a168ea4664942971423b90b9792d8f92942e7e736683ba7f2d19a4fc8d9e67796c7c4783b8fb359f8cd1dc3ba7f2d8fa8522c3)))))))
(br 71
(br 97
(br 129
(br 93
(k 7 11 0x25a911b46683c90930a56420f7354449548aac2059a78840b344c851409844bc9e25e5d8f9e642202cd45494bc4a7a5e3cd354bcd2173738fc8511368991746920491a6a94a227b0a248d11349027748ab44987591a2251d017c84865280c8c488ba3d9333544516094a22b93dab43348fae64280a64dab5)
(k 7 11 0xf2ad1b4b50389b56a48c7c264755a8611b55a930ea799223cc91529215588115b51d1f3cc843c9b43d91689a455ac50792446d4d84b91f3cc8466a45564a51f06b3c917211414a511a292921323a688b9a9b49a9114d51248d2944450cd4d691569290f99ac9d230d72b0ea9b2ac3d87b1ad3222294d15354d9b427b232b89935a2d6b01))
(br 124
(k 6 9 0xbb3342861624d115d893444a180ad4156911124897255932b55dcb4808b5498a56280c29566aac49ad57721)
(k 7 12 0x50c041023c8c2ad7a8ad2ae22c50ad7a897aae22bb20266841522bb9688f95701156c523a4cc9156aee122acad21655a3e50c048fb14930f24889f9a41de6b1f308b91724d64f1f05d30bd49313527ef33492b8f9dd5abb90a54508a18a877284c95a8424eb4299a48a942466ead222217373bad512232b54986d2444a922ab10218642204da1027748ab444455c8d0b3bad5770d)))
(br 93
(br 85
(br 137
(k 6 10 0xa3a227cad4486465a461244308d2b99a85c9225aa435f2b699cbe228b10a489093b879245724b50330a54889118e88acb4baa9)
(k 7 10 0x19a84c0c24572f5213110c219b335c861122308f2b984a540ba889e4715c9eaa910a48881b34c24fc84a5a90c0d72244b954834ae4819ea34869adc8c819ea5d4594920701254f51e6cd296858a991ae4ef4f1095c90b4ad6a19a61257094a89a9032ea230926a2ea221dd1184ad55287))
(br 121
(k 7 10 0x30a03092649d1ea8b0912e4424c29319a45612815696b0d0488a7a559b2d12d4852af54e8cd2e56af90f61ee9226462a052224c49d25361dc5a9f73f2a3494395112640c543dc7d721727b21c388c218642937aaa43c436a827b568934e881458910919692390bd440b3466ae53210e4cb34369273d9352a50e49ae56a484569525c848aa4b5a7937230c2455732f0915695280c9e1303)
(br 73
(k 7 9 0x1092e44255a5ac34265ea849055caa4275322e56af912384887952f97d9091f2b95a9dc4255a5a898972b57c8b92752a1ea3ecb55cc1443df64be124bd6a872a27c8f536a65532b25e5a8792a454ad57204dc84f14cc8dea1d42a4b5a687d2b5332308754cbe1303)
(br 67
(k 6 9 0xb5167090fb7c92a549094cc2e4dafb2d5672d13a2d5662cc8490f7d8989356b6b54c445489533454c24b9b5c0c7d96a2a4b54289abc5ea2327d90d5aaa6230b)
(k 7 11 0x2e49156952812641a45693b1345a1a3d4b57c83ba44b93d552264548b2b51524c94549d6ab916a4cb345495a49e9a4cc247a99a15a54d3499849ae060998992af50ad458ad8496acd0b51b532b9598911f45c922b50b53b9731f0912e66624454ae56b1113a2655226ab378bd6167b)))))
(br 89
(br 133
(k 5 9 0x3aae464bac5c96a325d685064a94b9999f611344992a52e456bad6b1113a75894ab43fb25e2f5)
(k 7 12 0xb53eceb26615284bd5d6c514a668cd26e661367528ead090c4d5a649ed8a16a84ae440d6a84a6c40c6f5aa12cd80c8c3899222c615c838a6cb944d6a3ad134483cc8456bc42e4eb429532d22675a2c54a643ac95a1e64ae65a44e22444f1242b97accc8790f46896d1d118e888c4d5b09628b51093c90a4c5095aa6c5aa06b911199881c8e124a523227115ab3602ab))
(br 85
(br 98
(k 6 10 0x2e537093e4758a7a3ab923b093acf223a96a1ceb42a547aa1240c7ac869e1851123a96ae62675a2c425218e94f174759114863a2e65a3d8784dcb5e6a9)
(k 7 10 0xf9122952063ae168b20286866c05f24848ec5481c05167f0c2254f22550a45495c3c999848ac25529319a7c866c04934ab245ca2642489ae4cd8090b335093ae1a2625c9133e99b017c8eb334b92951111175c2c8191166c05164251343cf324498a12798eb87a4d52b5))
(k 7 11 0x8a99b0d0811ea9991a163d47a9ec933cc4c8f6499e70981891103489ec22c997ac2c1ec935687b21e269b54b14919037990309990c2cfe22c7b42c40c1d642549be462827aaa484c0de69b6284261a792148e90d7995aa949ae44e8a91f281a741ee0701918752b4c91525f20654ae44252381c0526115276425c8e25153580c0c8094a8b2a5e6b5)))))
(br 97
(br 84
(k 7 12 0x1bc436a2a2a431f3d4474be41a8481883888a18594514359425410ef4710283029a54def303ba54de918fa240ea5f20e5e29a96a1a3ae3a758f883245729306d979214f49189ba3cb4ea0bf2111fa29d62b6f5909d63a24d1125a8e9bc45d3f96c7d22c5)
(k 7 11 0x8b1374066a7c8792664277629011228912290896a425f0be3bc7d9abb29e1de8a8e91d8487123a6196b152aab08b05f79a0490921818cd24493c863e955d8f908178871908bb324da48c0c17721246069562a944591f3b92f12a90c74455218fc048a8819e46d90b24916286d14f36a1b1512f86c24910f540cf2368a0c444a8daf54b67e21b1121b034b65e1846d4b41025f368bb5f8fc8576b9))
(br 92
(br 63
(br 139
(k 7 13 0x1d6c912a3b98a9125a12a40c7cad23e85b242867b01a791f2840ef2d64b15d61430b8ec8456a021b4286161bd361dc8555d3c428da468a140bad9247c1e502a18ec54192a1908ad0a129932c98a89b47d1580b344551f8e886a5ab1489314443bac55a0ab9ac0e0309)
(k 6 9 0x42c978779183bc848a99b338592f48e130d0bb968a0d145dbd464a025dd3e42f9084a8e77558fb09b5da1cab9789915a17c9b5d95f80c2647032460cd64bac5da1cfb85842b2556b3))
(br 93
(k 7 11 0x3344cc8490bcc3d4fb858cd45521798f92072109190890a2d57232430ba797c91884c0c7995721af884c0ca7c868f1f19a0db034362a10b33206869b42ac637ca06919684092b032cc86ccc8690d4b60691848612ac09a8b1f50e55c4455c7c96a1a26de655c0c2fa4e432f)
(br 98
(k 6 9 0x1ccab24c55a2f1f22a848935364275cbc254a924849a2c5f90c748b89ac8c998db178491f90c041bd6681a2e3ac53ceb8b9b62a23e791b642c925a47c8bcb52a8188712345e5a6f24d5291)
(k 7 10 0x17c8112120691a79323790147e1277202569212b448e0617e4301a79152431d1152fbcc30ab65e8b25e2a290ab69e7d841cbe2a15aa098455c2485a0a79bee3ea9091a2f2b06d8bc74998ab3ae2ec921a8183b9bc9997c819562ad931f8ba465a214ad1d70d20632511859e615b2d236859d6c98b9b62a45c48e1a2152d8b9bc4350a4994781cbc81923868a6d052d8bc7e12b1))))
(br 93
(br 151
(k 6 10 0x91206a508189990a94cd45ab4459098189095a588a52c6928b08184c0de69b19a848cd091186430996866c85098f929151438a897d570981a5425a90c74cd21a4865a4360688c250eb3)
(k 7 12 0xcd08726cda90bd44747ac8536f31167d85894a8515b1114af58587d081a04b14d94a8b3ede640c4855a21a7ca428b1ea81a555723095a48f97ac2e9e5f0f329f2312179a4709819f21eb0b28e2f936f3206874a9667f24679a1a21b0942c7dbcc2faad2b1f))
(br 98
(br 84
(k 7 10 0xa50daf51170e72123f2b84895a2f1f75891cb5ea7522e2168b17e4209b8fa7f45093439367ac848fbaceb1d11f759361123abd4eb2fab42993622e7b18c4ca4e3e53ceb474953787da4c84c8d0b20688c5cbe91)
(k 7 11 0x11f4b496848cb63a4b6121164b52a8575c5c24613030529ea999092f09990bd448440533359186d18e5e29496a445f26e2f0981ab41019aa43093e4ee2428e881c26025f45890c7d2d2431d23e4ae5a47e3b090c91928ec5e3eeb4aaac5584acb5092131143884c0c37c0536053d927f8ba5f2d759eab3))
(k 7 13 0xde8f837bd51f448fb1f4993fc2c0de712568e4181be43172ae3a569e69d0fe3790a45d424cd1788a3f01117264ee1ea75a248e99b012428e9216692175a752a3343c5eb030f57891f0a32d4cd9a955684a9bc9682452b2d8e8a125a9575c5d622c4a10fe37a6cf5050c5cfe0f1a49bc111309fc6f8a9e3175892145c9912a2c475a49be16eb10b3acfe12b0b2670137b3566c9)))))))))))
(br 135
(br 99
(br 122
(br 98
(k 7 10 0x2233b19656cad13aa740bcc96a0a2a6222a4439262b6810a9ada4de75d989b4205e61f6f30877dc455250454cc51155a2444556b32422bc29e769f15e8709ca054ef311338a22ab4e8559966f0889033b4f926a73ed52f9)
(k 7 12 0x9daa53105bbed3b54956890156cb9d865d6465a05e75d9885fa1c579ec3d8f31ed5ea99f9662bcab0fb54a3cb37c8888a9828409f6764ec7b5bcfc55a8e1f45756efb9dcc63e9d09da449988d1b676a97c91146c5486d989133b2363e44492f32df2a99dcf53e0a19ca74445124cdf2911f2855593d0abad91b86a244b5314893a11a65abd521569d9ebe5e6a7))
(br 87
(br 124
(k 7 11 0x5bd3d3d3ea842dd4248ad41e56a4c836a64b59d848a2a80ad57e9313b438ab898932dca39ec51cf73b2765bc4d1e5984c6731b28ead871455273b5fa741974f44e2a4648f1dcb30878bafc9d957134e8439569d27c9354b143267621a2648d274c998c6c1dd0a379314693d40b2de628a51e9f1b16a5484896abf0fb1910a489533db98468daa9adced26a7)
(br 138
(k 7 13 0xcb2ad292562d49965cbc2ae8e1ae5f131562ccf645d8a20cbf588bf49cec4c54f2da4194e27ea620ca7aec7e762633329e2231faeced962dd3b2ae262a5111c44cd062dcd681102c507d65ac4479069395c142ae66958cb2ad2b889434aca196b95cc62f010b52c4265620fab1264b549ced7e53d4e0de9911ac51311c4a1ac87724223cc2484e27ba3a741c477a38fa1c49d4294741ac596f3)
(br 89
(k 4 5 0x4142067aa70de2a50ec50b50f69d98a1301)
(br 61
(k 6 10 0x79afc0b794a77033cd1e08fc86530308f1c477a39195648199bcd969d27645d2981933266810ef4779891065d75324fd22f35fac4275965f95a09d65cce0a2b62206b40e9ecb2fe2f01)
(k 7 9 0x2ac102649f440ab49d80c5c102cb5884cd96816280de9d9c90b1b1624693acb53bcc2de3e44ca747e36958b13145898acb79a0245ccb16e4993b8fa532b0b124d7e1531b538b1266ada8ec565bcc13acb8bc06626d)))))
(br 132
(k 7 12 0x48c5aa4ccb09332e4644a441527b4991211e65aa4a791c7ca6a3a86a5a2b4a9888a72fd264349165891a9cb322296c5c4487359d768e16e4ee0b4d4c5238fac4798569526d093aebce6214e56893cb5626d15658a5521122a991846aaca3a228759b144ce9a4342ae9a86c7c86b2e4701)
(br 72
(br 137
(k 6 10 0x16212ab129ccb4f90311f4a4ee65ac56e6d09f2ac7d8fb81ade5289077588ab5398a4e52147ccb80c8c4a54253850996b72ae02f9)
(br 142
(k 6 10 0x98ab73b2fc29e763d9571f13a5893726f3b62849ced7e18b312473b53832a9e5fccd291433d65bcc3b9965684acb4cb5887981952ab73267632e2eb127662fb)
(k 7 12 0x7d9dc7d9053ee3ead2fc5bb2c9315a5f996b113d4b44999232d6f5d4365245cf34369a892228b92b829f60c554962cb79cc44057e21a79a028b539030b529c9990a1b0165c8c80881adca109eadd43017d87dc057e2228b4ec9d93d96bed4ef9)))
(br 137
(k 7 11 0x10a5aa9c5888dc14fb8f8f9508b13ee061234162ab165a7c86a2a272aea75158281ae5f1581891a85010c95099733246c57caac1f244ad60258844ab44fac43e512a18a832e0a456066d3e53ab7099a743ed3b477c9059684a5f62cd574781850bec3ed212862a32499a85f29d1662ce0a5745992b1d7dac4589527c8f97db167687)
(k 6 8 0x5f2569f3b15b58afc478a15fbcc889425f9521194acb412b4759aa5624458a274968c588aa45989dd6cbe1dd06b109d4085fa76ba54a862afb))))))
(br 91
(br 124
(br 55
(br 83
(k 7 12 0xef4327afb1f6b904890ebb2ae86a79170ee877db345a8694e93d48bac5a8735c8ad9f68766844a335b9391513fadaa6a1a473d75c445a88908d54891a17314493148d3d9a11ab52a44692944b34536021de529189848cf448ca5d6cb1521b551489133ed3a25efb0ab968512ae4353157239e9191669fcc616f5)
(k 7 10 0x3eccb09565d3c529964f54f5cc545a9110daf51eacb548b322e94b2d9a227030fb75c444454a66b2e2a8915e5c92215ecb5a88d244952259b011135a836bd5522441b5ea57aa444a52a565aec859294ce262672d3d5f60e2a53acf5202998eb949032550143bec506be245053ee8e1ed767ac4d1e202cd294f54cd669d))
(br 44
(k 7 11 0x173291e44f616516025d9054353d53a4449976538eb4488925a86ca52232c2ad969109165abe02b513d469224a8cb448b523455a44951174a9ac89808fb2d57612246c444043bca52216b294b512cb53b34758cd0b594a0b138187d88f99b3499919538877dd16221f6cd252eb9684ae5a3e96a8f5788f22c43bedea9d)
(br 176
(br 102
(k 7 10 0x12b4792aaf1671112acb22a256024483da3cbf4e9f45d84f9e4898097e24ca922596b5172448bb32d4a5488aa6649d338098d3afb202254a2234c21ea8d5c88a9b4469444ccc242d1536a1d52061948771fc57e629199c7328b2d12a7)
(k 7 12 0x1172027d2165d8b9539b41967f1e4fa57c7d8fa797584f9f55e15e8899679528819967d14e6d5cc547594a49865c5cfb858af1ea8b10efb5d82e91a3688d2166d7aa1c4f515468f536ae54ea907d0895394acb10e1967d3f88a9f54ea1898a1202cb57865c549ca6e1b4a194a9dd6b507d0819f62aa18988aa848a9154f54f117583bc4c89a544a8793e8792856a8f5784398485a0485a85ea9d))
(br 33
(k 7 10 0x1974f12a4e8af2e457a2265b3666610a58a8952959a3aca5222cd3d53afb052c54da2949ebac1c576f54e84ebd444b2c4f51b1166a9c17e659e48966850cdccb11136942a775829596891130116b21e1a4ea8626b515641a26222cd59891122cd6588586d1ddd68f08abad4313216bf122448da3bb2d6a14252c54285d652ad496a4421d4a22546cd0ee23c7a99a489dcc612a6d43a75f777)
(k 7 11 0x2450b15e9d197151061acab2ed1e335660da91122cd1f597331061ac9d898af2ac1dd5f0b0d6eb1424e9762be032b44d1e42d7e122509fcbb14d899d666a2596b50b52a52d14b1526280b35121dc3588f9998c35a1d3a1dc96a1c831ea66a3d76fb)))))
(br 129
(br 102
(k 7 12 0x91912bb47c898adca523809761968948e3e6f12a4e89d254c2247010919f93f30ca44199659c2cb2185231014869b0b8f85da3c85acc44b2cdf2510144922126a92249141923252899ecab22a2453e36aed1e42d7e2aca510b44aa596b52165f90124a9ec2d97171018b8a510254c5622fb)
(br 122
(k 5 7 0x50523152488cb91aec56cb34e8951b45451a36aa4a8a764b0b)
(br 137
(k 7 12 0x16a892b5622d6c315089a09624943d913418f8b12d62b0515d2c4bb93a6e2455a05d9de4236ad68e0a17da747d856a542d6bb0d1b69a91448fb48447a7447ad54a2756626f4d5142c4da1dc6d5ad1e2b29)
(br 147
(k 7 11 0x42c24b5b16b0b8fa3cfb10545d3a58858ca50b48b2c17f5d888b53ee522fe0a15b0d23e24b1f4797f05a6a2427a9165c8c2a61658acc92a3e0b53d916cb5d885c7cfb2cc85afc8b88b94b2d3a1ec8b27a8693ab32fd62a5)
(k 7 11 0x16b372ccbf22afb2562a4b59b841a2c4f62afb599170fefb106b55fac48a917162b54191e2547b143151538fa56216959287b2946d5aa0c42d2b47e4a53438c546d5aa3c274b13694a1ec489624ea94589b64a245150889e53a6d5ab2e8aaf0ba368a91b4ea2446d3e880a2a7f24cb1459157d89196701454458fb48ac676b9)))))
(br 134
(k 7 12 0xcd9185494166866d0613238f854923235dbd424c48e4e4a5d6a71273aea2b111e41933898f553aec588f5448a775ce52229c448e258923132bc53962eb5a875d047ad44a08af3d6a2bb0af3d6a31f075a9d22b154c143e95e48c3b96645a2f155c88b415170a1416268948d2207b909972322a91c4c8aabd6a2cc245765053b39c8e122b6892cc65c5c4a5418f88f2fca74989165c8d9b01)
(br 139
(br 128
(k 6 9 0x950cb1ed2222265a2c818aae44accb8aabc0d2ad4195e65c245389165856912fb2fc4eb2d024a89d2353b0594eb2d66cd)
(br 125
(k 7 12 0x59a5b1d2944aa4e254a10eecbaebac152b3669273354a222592048ea228caa5d60b5aecc465a5b271274e96aeb94a9c4a9475491d24e54cc5225c80f635c9d969dce49eaa54a14e65cf436cb4969531d75ac4152cb9899a284b31624ea944394a98aa424596cd8ec2c0a98892765a9488996b91720ef6b54d4e22596ebb08b91d7110a9a7b2cde2842866e53996eb0dab90eb4ee225088b65a956315)
(k 6 12 0x167372621dd1d2be6f0b1229589dac47593b5cc5429ca925448972bf988b995c2cee172b313abf0aea2b439d9d6a7888b15784ac2c75a9c5493e2bca94aac41de624f51575a759705)))
(br 144
(k 7 10 0x2cc27ccba3a3a2bab3296761d6559be462963e2a452cf45495a27aa7276cb52c448992a274a9658952a454cf54f235dbd444d16335664248b0ad848cb66ace1653465a269122ab912665b3466c264701)
(br 149
(br 89
(k 6 9 0x152b119b011ea84a026b19a8290913acd88ccc4e97224a831b492a75ea4942249d3b9061ea8943bed9a2c47aa3482ab4aab36130b)
(br 84
(k 6 10 0x888954399a5ca2a17311529d6fb22228b238f87da4a336128913aa5089989555161256d2392a9a6d85bd45d96215a43c24912168fbd5122448fa168aabcf523e85c24da17265c55d705)
(k 7 12 0x3ec5a9f715089c54fa488eb7da12b112266909244cd44c044899a212cb7591536a4c7a94a668f5ad996424af112cd80c7c1b436ad4fa1ea891b5226687aa74af24444b34a565aec3ac6d4b49691f56a2480a0ab12027aa0a96aed22244f50912be0a47d0b7a9b4eb4e8186471f404296bb0b0ad9194abb84884c7d2924a4c5f64c6130b07dd352544c059a95)))
(k 7 10 0x1117590b7aa745c8b980c5444531858a71254695a4cd254ec440f7334eb2e02cd056ae4eb5385cacc75a9e2210e5c9d6a71318ac4cee16313578a71dc1dd4eb9216af8f89bc2c899964151192aec7591191821e330b36891aec91bac476b64769f0b378a78a253e0b0b0cd57512574db3b8fa9deaa9)))))))
(br 83
(br 124
(br 121
(br 122
(k 7 11 0xc505db266232464a1abb9ca441455766271029c1672816293102bcdf4538c65769d099c645753b315d84e9031913b3162aa42ad921f6632457e4c4a0a620be9f15e6f51ce29d08798aa49e86f0632e8dac9a894f1de8e915dcb44eccb5f9724b428e87ada74282714ecf57721)
(br 87
(k 7 12 0xde2a49d4b4c64b62f4f0732ecda45c8598cbb4eafc4a50b13a96aee9e4a446a5b47659dc455334a69f0d0a98d853d3b451534d859d62a44a9326d2144c4c23884eca3d14e75b25b4f40a757626496a05971911a3e90b0c2bb4e93b32c38aed22050a629d2469f0b3acbb122cb3b890c2ceb12da7ae61cc4e92263adaec48b2d033d)
(k 7 11 0x1134353e5a274859eaec4f6625a8912d52650891658326ba868859eaec4e89ea7d22bf21ab59da9422c8a9069e4dd0d448a18c885081102779da748c86f1268798aa58aeb1219e898a42949dd3dab854a4c5f9219ed4c46a1a2167a8b10d5493d909432534f8a9de76b9)))
(br 55
(br 122
(k 7 10 0x7da268d839becc5b591b32d2747086abd138d996334b9315f72f25e33438a749199aac5499a1573d5c84cd3d135d9394858b2301b5933113d64ce52244539545692ba6d235524e48caed3a27b112ce21c999f88d10e8959cc59b0b)
(br 87
(k 7 9 0x4a6371927a19b1b32e32466272f29e4c59653dd7170da2359a534cd11acb9894f27e13248b2e9f313b8c92af4f1222a4cd46b2c659de7a132cd26266d6c4e931a689d2aea99e82747d9ec853166d3e330b)
(br 101
(k 6 10 0x13d0fa435225590d91c4cb08a92467a449471124ccc4e6167472ad2389849d1c8dc5c9e889244991668d98c2c94a5a8a8b39ec8e9ecd12646d6b8b89eb1646eb)
(br 136
(k 6 9 0x244b50969de62152489ce7ab912d217313b92d8c91727d231567319239a1e7acd131859435dc9c2473d5c91950d6aeb)
(k 7 11 0x4c4a7ca5192329d091cc65280a32cd1730520244d4f94c345c89f2cd9a22efb1670b93855ae4c575cf45a8775c8b91298d94f85956b566854b14b575a4c4bc97beca7c8d7648c94c6cfb27a26491a7aac4e93d53c91cc51213f2753d3227c7748aed9a1235997655cf48d8995d88555d3d7210a498ee214919eae4a0a6248ad5d72d)))))
(br 66
(br 85
(k 6 8 0x4cd1521b232224893162bac62bd44f566a5080a23159e8919dcf586911167231262ce474f166f596ae497a5296a2222291acd1735886a5b4f464f58d9111dc8ccb4f52864f8b959cf662cd)
(br 73
(k 5 8 0x82aa48b9e90d414a0aa32d7aae47a88f4a67ac510e4a50544a32b5)
(br 79
(k 6 9 0x29430a02cd0a5232eb50922b510d4f52225e870719eced4a44d1b0918dcb44b5973b0cb9ec8dea1447aa4491a659abb0fa2bb314e5eac5)
(br 67
(br 133
(k 6 8 0x40c65769d0a5a79762058a7ad7444552295118a8814458a4a51923d2f5dcf498a324f5314668e5285aa33454f622cd)
(k 7 12 0x16645976335f73d0af8aa5a3ecbb66c644353d5c91162bd425a9489652d3e3614b27335f62d4c54653d75c5c9f9014562621a66d0d7622ab513180a7ab91ea184ee20aecba0eeb53143b98a5b2ec50acc5d8b3aca7e2cd464ba392d4f49eb144352d3ba32bb408f5101a2b348ccb46292f5d8b347cf622275292331507159cf54b3b))
(k 5 8 0x9d1d65794a4c5eb5d0eecd1964c9171d67ab14bb2e50245d4b3d)))))
(br 176
(br 102
(k 7 11 0x111324649ac4c88964cc4ae89998cbc2953232c3babd1a5712f28c4cbd61629480b243b967479d8a2a7b3b11ab9276236162367aa988a1c48d768882e8b333d1c80a7ac91323267af527b119d891a64a965a7c4451a23ca52749564932ab08d30972276b54487d1a46d1853293)
(br 84
(k 6 8 0x13b16a21c9362bac27c88a1d761029d10e6d62bd4469020db112044665ebb43926af05d0da810db1143926b9)
(k 7 11 0x8750932af0fab905f9769910e192879dae69a314a52e47aa66ba14acb14a32d32af10221e22b98a9b4758a2c6505156c9348891a4813ae22508bb17e12d925dcec3269a9e9d71723228d7f0b5784092f30ced2308793a730b0c24853940b14bb7aa74404ee6594a21c935788715d88a944388751d26eb448aea9b3b2ac935c82cc8b3ee5e9da8e8724c75a7d42b5)))
(br 44
(br 102
(k 6 9 0x25228e872ae4210f4748e632d09ea349985852993211930143abc4689945cc6242992453e55b2c4891a2357e27632274a523446a467b11)
(k 7 11 0x57a347d0fab92221772d132324a524e9e126992957f5d909b446490cf4eb8888c98c9e8c71710b46d7e4b44cc657664a1d5e9d0eb11ab93b8eb295962168d579314845cc0526b507715649cf57232c4f9dc3b91294a4d6a24d451f685c9d7e42c9d4353d13e55cb57691))
(k 6 10 0xb9126af226759967a8f55d849abd1111a4c94acb8a9b4899d6314bb132408bb30a7c5daadea9d049d3d7213ea1143157589f89ad457830a647165848d32cb3d64232e0228b3713a3e92346cf622cd))))))
(br 139
(br 117
(k 7 15 0xa3cc5192233d03bcb4855582549b2d09ea165a10258a14919ca2a54abcde42c96b1612284af12d4294257ad40699892294a548196b15e74f11d0b543abd2da38af2154a12295204b50a95aa85e7372464fa1253c9486f8acc5370a9378e74712b2379b2c4467a27aa11a49ec45195a85d20442cf5196291932d3e14754d664088cb152b2d444629122a67a8cb2cdefb)
(br 125
(k 7 10 0x6365a5b310915f992598a18ac744b5154091556ae4232816581ce3acb4ed2210259c750a4ec658216773d88d756a0a1d75973119727081576633b8aa94095809119e964c613d889644f56685438112879892d93accdecd)
(br 121
(k 7 10 0x21a9ea945f92718b3148a132d22a93848a2aa58ea841534f9893127a256728a9092e715254a998d3e16af089929298e93148e12266a89b423553155782053b3927b214541033d9ca2b1d29b0912a3184893ac54fc9d4acb)
(br 128
(k 7 11 0x951b66208d5a93b3110b3b59a2aaf22210f318d893ace1614d369668aa1e7610b3b55ae465a460dabf0b385abc3e89936b2e9b090de6493b2accb4f88523665a3449d3b4689da1c9f2ad0b3d27665a25664ecc92bd2acd)
(k 7 10 0x852a44ee9ea1c544ed2d9893b42e4e9125a216775a90a4f50b21552277390859ead49da22a95996127731263118aae4254a912a54b2c369530b98840a749d99629f3185a1442cdea95993b32d4313a4693242d0254cc62aaf11159a465352326862cec559973310253d5e65c2e6309)))))
(br 134
(br 121
(k 7 10 0x912a6b6bb1265dc24545215c8912a4bb485ea116852a4bb84c8c5f8899d9ea4ecaf4293d2ec6d908852a2bb8489ea473b27d6aa50ee408a19968b5282b54f45ced731513d5891523e8aa433d22aa91ea8b2524551f4a4ae50d1f379dd7247c9193b8a93794a2c56a7d6aeb)
(br 130
(k 6 10 0xeb1d64e566b90bb113b0a72c9448c92b2b9266bb9192975a4457855c4d121bcc9598915464613e49d3c378914995191cf5d6b5123758af2e4eba09622ecaf3ac49bd6a2a9)
(k 7 11 0xee56c8c33556192b39d8b524e91156b91965d956998cb2ecaba085727e7709056a55562fc894f4ad4fb3647011424895290852967610b34299b4110a5499b3d97896d842ee121d59b4105dc24cda0c7ca086f2a6422cc9f66cf646f5)))
(br 144
(br 121
(k 7 10 0xa8a7a64a4442ed62ed0264a745484fa64c95d8c908727cdebb4e9b42b53ba19ea2e45dbd5279ec8c5f86d32d5e5cc54659762d51916a93284f52528aa7acb4588dad4cb1ea20596bb4fa945489ececf529a4991546aa572eb)
(br 122
(k 7 11 0x488c29f1bca9a773d0bb0a2cb3ad3e5585da7cab218bb32c932acdf4713d3ad3e55875cf4176a53ad3f1f9dc444766222d4a1575b59cbc3a932558752ac65a64de15309156659bc558434253e2ec3a932a937d6d8a10c5d881265662ec511d499549be7b23)
(k 6 10 0x85a46c52229da4685aa42accd325661bc64c7c8fa8e9d8cd9f91f32e9a6d06f424cd65ace16334a10cd0db09a6a7b3b0774269a9e93d4889f66b2e4701)))
(br 84
(br 130
(k 6 8 0x7abac44d0a579ea2a2f52c6768708f9dd76314bb89888cf5d60adc44dabb7aa7c578af9894f4c498891272c5a79bdea4c63f0b)
(k 7 10 0xee8a8cd8ca1c27acd1128cced0f1109e93d43c459b0b22240a3e13285172469331f2b92f42c42d1c1b51d42d0a810b31b65e1f67342c450e2462748c8a26d88aec36a3a4ee2291b153e444315f665cbc2ed0e14532262512362232d398e8ad132cd4754d8cc2cb08eb88c8cdef5))
(k 7 10 0x88ad51522a4f622cd115336333b046d6b11759152772916a8ac454a9f09d8c89ec46625c93127b114659b0b0872ad7242d5e4ec4f9614f55711252988579bc88a1e7b0b06f4492b2366c045a90a4442bb3b43956855c89695d88ad45a8812c672857591b4ed0b57c14b09022053e2648137881082a06730b082d749ca067a9f27a2863a4ed2f2047dd1e5a87428325f6871bc5093f1148c888c998c2d9af5))))))
(br 95
(br 139
(br 82
(k 7 13 0x9dc54418b143c2c336166286b1fc389b62af90fb4256262903106cb214f90cb7dc74cd20620d972119709858af4ec7f21703262f310a819464ed313fbee2a812167d823a24b13d87f314b12070b43acc659f632c62a4a65bee8e9f)
(br 64
(br 133
(k 7 13 0x1b461908a128e2a22b6d1971d0a798d55b986145485b285f65cc53aaf0a6a84a38aae4579012c4f67c881cf4f390a44a3aba2b4b3aa8a30b11869eaf12251b2e9b091421f259a755e2e4536770132d46cd)
(k 7 9 0xaf4e86d20a7b4895551e12b110a488f93cc9157b147d89d10a7f2c52b579033ecf36683e4f621df67f5cc544e4692444293b315787b484284f651c557227aaaa742cd3a509224fa159a504146669fe7665d361301))
(k 7 11 0x11d21627e02cd0c52c5014fcc45093a4fbe44e865b35465087b11a572168d9e68711a438f613b31799dd5e2bccd11d33542875987ca45093353f472121fcb15c8284f6b327d9b23022b013d962b9425162750913acd599153142bccd43a75f232d093353f11)))
(br 124
(br 121
(k 7 11 0x57a74cd262c545485a5a42d2229481abd3a2bc9692d388949b572875d8a7abcb98a8968871b6634728e98c2c1dd26a38cb988939bca51566a641dc874e915529724b51566bec48a2a868a3c550d5797214a18d268751c184da85cdd9ab5)
(br 44
(br 76
(k 7 11 0x43d1d7685a022bca58a9b4859265290b24d5eb517645443c854a25e8151d012065d9313d4c2930c251d2790c2d5e9d06d498a2a7490cf61627b2780841a757691091d3cfb8a89f25e9d94a53cfba3a1d765acfb48ca520616cd)
(k 7 9 0xb907b24d5f0b049cec3ca1d4a14a8724d5ec504f93785bd4874e9728b19a4993e3d49327c669ea874e862a2b3b0cb48ca4223454e9118a84ec459a8752bec528af3d8cd202914f84567694a94b92bd26b5))
(br 33
(k 7 10 0x9f13ec514a24c7718d5f0b0f60db2714277499471eaa10a11c4c6244daa543bec42c935c8a524c404bba3a7d9a0779bc2d5e15f2f1762e5f747080a855e5c844a959b0b43ad47d9662cc90a4e989de164f85d9b47d976630af2ba8e9383898c7aa066d43c2d4a25e8709d336172704d1c501439b4939272167d996cda39dd2613f4f0ee4fc9e4699)
(br 176
(k 7 9 0xb90a5629f47a9012babb36a6429e99578579b573150fb888809264dd0185a655e22c9925efb132bb087a792711e877d9330b7aa748a91540493578808a55da1c935cad427421e229d996a57d8a5101445769f24d6a24c9389fa3aec91c544c4da3b92140c2d32cd)
(k 6 9 0xfb15eb5088a2471284c6a528e3b94a9925651e7614a995d86b51c88aedf616a66acc50d64ae9f7110f238942335663d4daa585a1c658cb3d5f614b3b32c8a9eafb2b891122b5265769f)))))
(br 134
(k 7 11 0x5db35051771d101508b15290147c425625a94abb4f8a5455273b1422c4bb5288e8b552a12b116252aed3e4244fa942d48b43c55272f049ae4f5203093b9012ec5090922c775ca0265a4c659769f93c8c27d6217658a042ecfa2c4932ed2266a7ca59b89f8b552ac5150935893e24a9f2054abb438cd17666a2a7d424eef3)
(br 129
(br 67
(k 7 11 0x20abb15924ca5ae8b1224a5456221325a972bb172b14560b3b12b1acfb528a5498b329562224b32422c64aa55d9372765dabc294dab93362b2f2528a8a535889081668995cc54948b590a4aa55dbcc20572668cd4487a8409f55e9d1261731540a642e8b140526b53689959890ad458a426d1214ca054b0b)
(k 7 10 0xaf3342a315aea4ea516a1b52315e814c94a5717685844a6490a2aaead6760a5a18a57dcbe4e4545cc8cee930409266d2966e2bc91915499f4408b93362a91a64eef31371f692c9d4a1f6c5246bb7a93b16c4eb2c5a83ccef5d2066e2448920480a526d2469993aed9a9f))
(k 7 12 0x9dc14a52464ed235ab340bb44d6e0a3165e416470919a9b9054251193833616773d8f5202cd14a669eabb4f842a64b509962bd466c049da227a9112859afb22a5a87da859b0b19a14abb9d909978a1222a585cad0eb30cd4f92621c21e8eb3858b913ecd27709918bb01f576871331d4fd1c45cbc294b36284cacc4254a4ca7d773b027e4e995dc8dea32c66a2a931254e96a21d3252aede721)))))
(br 87
(br 139
(br 101
(br 88
(k 6 10 0x14f10a40503a3a7c245471224ec4488a7aa541aa475885c24a952a544750d2a48ea44464be9d9c8eb4cc8cd1e5a29b0b84a044ed1d9f864c2e6227c2d68e64a741b47da3a662a77)
(br 98
(k 6 10 0x52a543cd020ca8ca7af352a0c4894710a548a98accd09b3885a569e6f09555875a750209140e428ac2d1a772623250a4083e99c428fa572627c9de8e9f)
(k 7 13 0x40e4f3d50d32489dc488f91b532245034f2160a9205e6a54182868f4f2665f3d89f254a90f64fc0420d52f31b8284f6a927c4c4eb2967a8ca04ae1e7313ac8194f809ac8188ac9c59a2b3b4c60224e5469e98c55e747025a64ab090a624b4c952489ee8e53d374fcb32aa7987b82cc50264c2cee9d)))
(br 89
(k 7 10 0x9dbac5094a4a866a04c90f95aa966f0b16a84a161ec8890264cde7642c509324acacd701080d1eda0f747446625290b29e4aa6ef91393d91b3793f0166a744a9013ac42cc509469095286b42c95bacde2343690a95212a528e52aa50e109a3c6d3ec5)
(k 6 8 0x3e4eb13ead07b80962b910240d09528eb232f94383fc6d3ec50f962a124542033962be47c9094094a838588ac142758af922a2d539454cd7cc04d72b)))
(br 89
(br 133
(k 7 9 0x1374944694b0914ab524e3389d3ba64928852756a2b4bb0ee9d4ca127b0cd3152a4c88d2744ea64ee2748d18a950ee99939bc5a85aa859a18440e4acd42450ad4fe42466a1295212a523a4851536a657614b152a488a432507152a3a4855d46c258a87)
(k 7 11 0x758b59da024953307952c2484ced8a25e4be129509ebe6ce84a94214551865a8e9013691d1b47ccf65e995da1c3e53b5a93b8087f06f238993bd1d3a13b2528f0962840a741e52b2514b0924e184809ea6d43a65769f))
(br 124
(br 101
(k 6 10 0x27679b150b13d53e161674caec46b15e6152c51423ea654f4fd1c2653e1f4992d6161564f9f58b3703e99b154c98a5d90131556314bb7989111e46922b5131a3a661677)
(br 137
(k 6 8 0x2843bae44f95701133266a16489d877a3a1c43a856a9d10e37866a3d32bb1564ec9f2acfa04ebd6832f2acdec5)
(k 7 13 0x13310e49ae4464f53eb148c90b3bad4758c59d8f640ceb2064c9195aced261198aa4c3bc04c5558f50c94e8b98a9f49922a5154d8c855b25113bad6168f09327d8a27d6a16a93338c52ec51ccc49a16b5438c92d44c96a570c94bca6a768295cfa3353215c2ccbd6a9305aa4cc59baac44616222c513ac93e83697266a4ca54c91542d0112680a166d5aa1d1e2ec3790e5593211e9d5ac2cef2b)))
(br 129
(br 82
(k 6 7 0x25e13267859ac4de4a5aa0c4a532628714446b2430b5aa3c8590b44529a38c53392f16a485330b3ce4ecb)
(br 138
(k 7 9 0x8f0eecb414f30de4accb888bb978cb79824e8b2f42e6f25042d5acd1e685ae4ee1b45daa4931e68599a5da051e0fa54919194db4712d48489ca68e7765a6432c4f927370889ad1e87368a3a0a23ccb88aac588ff3b26e65c2ceeb5)
(k 7 10 0x12b13223d6b0b0994786f27cee3cc8323d0ebb21679b2c16b1f4dd1e1768f4394747d0b10b5a8915c90b65ac492aecee226c916b473cd0b10142c48aeceead102549473cd9a24d6a8f129a385dc9d477982d63292903372d6485032785b2e9a7b)))
(br 134
(k 6 9 0x77474588615da520f6bb82d4c326020875dcfc58926b5162eb82ced2f0325625d9de3e47c4553b5d9dd96f3)
(br 144
(k 6 9 0xa90ad47552c50ab19699a389f62875aac629969f88896aa65ef50b53353e2566d85c0423c9527c4e89512b255d9de3e24e42c8ad1cee9d09527e4e254813baed96f3)
(k 7 11 0x8f32d330b04fa831f077a3c4d761571f2266f62c1413217675d1e4a778f91d454a3c9596f30f5978932ec499b4eb828cd0659be8a84893669b4a585897bd41b57617c41973153ad2655c141cccb368c508f2bb2d4a4542128f32e4f3182c2d5225ef506d456770112a629968a9262541de76cb5dc153f2b)))))))
(br 93
(br 59
(k 7 12 0x16623d933b036c14f95a9f74747413a5aa2b0520b23899f46296616711438b1224fb0907d428da4a882d047ccc47cc442ce827c9232ccf9908b332e227924a7d9c53a3ec871f6c532d52f51094a895898f365893a2684c151219288bd492c767e1b45aa132b4866222665c84a7a27252d490a1b099186d274f32d5f29116a32459ad6028e92b122cb0795aace2222659ad5f20818fa544092948b2de6cd)
(br 67
(k 7 13 0x1eac52227c9e61e6f94a9033d47cb14befb2127d90d4acf9428489524487da3c4ccd819474c4f93edea40c8492d7d96d0220a7ca147c9f6f5649030f53ea132b1ea426a6fb88a3c809f222680be56a8492f7d8514da99192a3ad45aa94cd818fb18a44c243c8e2b588884a244292136a65eab3)
(br 147
(br 89
(k 5 7 0x4444e932f5098a751240884ced0aa510a4ecf24950944902cd)
(br 101
(k 6 8 0x13d2748909d81a1a1b499276427d112436464866251d312132323a443e87d4892a44891c0c3dc8532cd1093889d3e84293a3c9f4ae4ecfb3cc8ea5)
(k 7 10 0x12f2063d5f2fb24640c7aa5af97da5454932246a92629d1322653a2746d549cdea3cc932151120b031324ebd4fa4053b4447ac843d69a91c344960a44d052069a91c0c09daec0cf58994d12b2d28ef57dbe5223cc48d32f54352b246244814869b0316a4cbe59a8f)))
(k 6 8 0xf91f60997ac84facb0f53e4fb89a3c3d63a11166c0e8e08f66c0c48622f59d87d12691196cd295e617c454fa4ed4acb1e651e269da3caf37))))
(br 98
(br 82
(k 6 10 0x40d090b14588b658a6abab1205f71524a24e71205f632d038ba749112542481c5d064950922d1e1c4831069347df61f73711da3a4f5f5347dcecf3083a3c5d96a9)
(k 7 10 0xda4ec0c3693acb1f2850a3be50a3ccfb2ce3a8708748421d0665c5e62484739187359c2481a427c8891f2714e8909b4448812fa755a13210f477da144ca75095986d1f6f91093ee8e87102848f97d97d52f5084a032b3b9f60da89c0d9648c899962fc7447a3e51e26445f622f472231f659b55291))
(br 88
(k 7 12 0x40c1f62640d227724a8e91d9c8ad8abec9e9d61f4a51f6ebae8eb2961ab50fb3688ebed0ab324e1064495e2e227054750d2ba86889d750d428a3c5c91a8e82c4cdb1525622b1775a748b86d95c24fa454818a3c748acf62e4248cc5e1a852064e4f340d198ba74819e68baa54a45d2b27a247278186795a2e7d22e8922e86927819dd22cb)
(br 90
(k 7 13 0x1427d041bed42a5142cd1228aa0a0fa61245f211556e56599f67cbae221218a8914868f1381891294eb1d6ad8fa747d8fa2a54a47d2b6689891582cadd60f354b34eb5687da943d9e6cd23e7d906eb50a4c3e4819f29d4787d2b50d23e28ef981a74568ee7f8990d2b4b38487b24cad28e2ac3bcecfeb312349a859b01)
(k 7 10 0x19aa18a88524512122cb4e9011f652c54818fb75a7422a77819111f51780b355ac90fb528889e4f9668792148b9f642a948bb340e2fb5291766a74758fb52917669fe2a11756917449254244e93b32d1317218ab32c36a133b3fb3602b3))))))))))
(br 139
(br 83
(br 117
(br 143
(k 7 11 0x3e91ac5474969e24a95225b1d12240953396297232d3e1523f15a54a224fd02a361bec1033937986186818e88cad4c332d3e4e5410b54f895206732d0b92d4de558b54f830c8c81102b156d362632cc308da6a3a951969f52c242e5022d64624523948232814296b3926691c554a205291e240a9452c8616f3)
(br 79
(k 7 12 0x13663151115a9f33d048d260a335f20ceab16e669fe2a122f994886ca458a631514a30cb37c8b155ca4c6e0b3d428a51225a9219e86196e5a9f4a58abe5434f22284866a4228672f994c4c14ac32d4ce30c8916a9b2b41873f3fcf6362cc8b14a1393fcf5225b5bbec244b33b8b14d8cd2747d9f29120a7caa67a12d1ddf7294a8cd0b129672215523ed3a66cf632cb)
(br 87
(k 7 12 0x489dc40ab51923a8484b6529ea45f20914e5f333212485397cd1c8cc2e262c420a044f60a51e12273554b53d7c91b28e1691a79bc2a6728e9221dd192456a4e5154247ca4596870ad408ad554a58482e9dd3d204a57c83b8d64158a9e9359494a9120aada7b0ca588d2053610267034be446cd481619dc23453619fc298245f3294d9be9ef3)
(br 63
(br 167
(k 7 13 0x119235050eab30da4c8f94258a264ad1e2c313a568f114522b7a49dc849499c885c15093c5228506392a6f0ea812dcad16f478291522ab7848cd2e4264eac32dc30cb794a45f32d236272f15ba84258ad468f94290d508a53c494cb586424f14b58af3)
(k 7 13 0xb93ec9b20b3d08161878cdc48d2d6e771f214b1b14ab78488aaddf73b08ebc56e79a84455f71113648c29503399e89ebe4102c32de124f5f230cc579cdc94c4e5a3cc475f67cadd4220c912b6235f11d2b56e27a910c54299b397c878a8e28616b78984e6d66f0cd51b0df73f))
(br 159
(k 7 12 0x7722c61a0b23172314c32e67a8120ab7019aa3619ddf74710b62843a8d6a61a0d1d0a9829f6ad1525a99a2050a1294f5f665a1c8293d7c92ab70a1a7a26ab489058e84e4f13ba5a89c155a5f25a3c50a1dc4f5f252616854891d2dc5b9f34702756e5a9de930b898b93341a6d68315242ce4136c54aa45f62446693d48be5966f)
(br 167
(k 7 12 0x2ac5a9524692ab70e69e8f9948a155a443c586559151030b34ab421a4b5f24aa3496aae462ac8d9a9151392767a2844ecb62a4d40bcc9490a41494c5596172f94265a2544a9032d1f225a86ac462972813aa145a952848812a5f2cb9c93944d2910d4c53585a529ea1494cb49ea12cb4889112278b1485a2a3e67a5061a850f94296a62cb496a2a84b2de66f)
(k 5 9 0x9ec444468e8ec4c2c4c54a50d15248c4d3644c79cc5122728e92279dc67acb)))))))
(br 121
(br 132
(k 7 10 0x53c4fb0c8aa46c512325d158da16bf13e20523103575f91517f1b18a8b22a8ec2c9a22b1d0bf8ac354a8504588b26d3e2b2d26228e40d3e2a534204be53cdb314d81b45f98d3e162fca7c2d4aaf22a2a662534aac04a6c2d020a92d513559a85a8da9b919211628aa1a4918a53555465626d29a8ea1a912d54acb)
(br 142
(k 7 11 0x1e30b40415e65c06429688fa049d7897c32cb93790b4f5319a8fb19678c048f9213c57f0b40a5c53d961214c6fa78aa4de10aa910a3ea64a19a86329f0b14234850d0cfefb40c540ff3d409625093a32ca12fd2290840df465a2ca18a827d4257b0de2a5)
(br 147
(k 7 10 0x5a97285284368a4a062a4dabc2953e244b54b45aabd3616b014552d8dbe41cc369dd5e2bc8aae424ac9b49e2912fc2c4f4969b494a442854ab5978c72d496a4427ab550a953efb1254f55e7d89f2be02cb)
(k 7 12 0x434435499cbe4245f32d14af12524a66a217814087c981409fcc71324d529469b5923c4409b54b150b57c8812a4979b4548a145ad62ab91524289cc0427672f9579010c313aa585c7c193014d852a0c6314a648a98cc7e16af17e0bf4ec05364053d1b480a74a957b2e420dac32151f04697d028d84a8bf4f85abde22bc579966315e65c2c8f946638fefb8a8a3b0c57be65b31))))
(br 125
(br 138
(br 63
(k 7 10 0x26b114b51f0c64d97f490459b55a4f4bf222ad528776688727d36264c929456992c70c92f8925ba05873109f3b8ad29298d1c3993661d2e5a204871cc9f508a5296638fc74334c3268bf52cc60c3648c340a8e7e144a11924fad54b3b)
(k 7 12 0x47c5a99256c46628ea769b0cb3688b27c8f97e4fcec50c9d6aa511f36952c3064a8c468891d438b250eb59f8cb2641e91a5a9c4a15fb340c95ab342d4a366a242e4c95198e5a9869b2b67e186a30ad61b1e3e69))
(br 120
(k 6 10 0xbf47c0e64f9de920cd80c95421232996c9c51e329492947e4a2cd1f96c4c27d6e6497e42a5a14abf324b78fcc46197e2fcb32162fe52a550859ca65a2dd392963f1d)
(br 150
(k 6 12 0x2e42d5f22a8d215a551a5865c93f4a4f948c9c8fc4c4885acfcc31867f9e828d8747186b78fcc45987f245f244c48cfc4acc63ecd166988b394840962274915bcc63f1d)
(br 147
(k 7 12 0x1972544a622ddf2910de2957e32557284b62fc6f5189b63861a844654ab10de2957f5728c61b1d0a192f932c31e7aa110b4a57e69052cf63a7ccbc4f8c59f8c34d91256a55233906f4aa3241525466a21126591a912b51d8587ca44474b6284cb3e5232f187199eaa45c83bbe5225292921694afcd20c982cf5299793d27aa58cad42fe4a988a132c7ccbc9d94265c667a2d4cb2846925602cd)
(k 4 7 0x1012233d0af97ecb286724059b1d)))))
(br 120
(k 7 12 0x16f4f2fc4d4b7a797f0915248b0c59a7f130a7a351d6199a5fa142028161852ade264d59a16630ca50feb3abd3c4bafe3aa104693a7f15a5fa45024de2a1029a83e99b35909234f12b374b848afc90a2a3fab4418ce56c6466a554a44c26a8d64d3c8ec6566af0da4694a244c966a0a4e531056a72915b8772b519abcfe3b1f)
(br 124
(k 7 12 0x24a12242b0e734f08d9c8579bca55a99331262cd05f9bd2219b0117e91469422024bd226f2956a123392732519b3d6482d6930d0a73d0579bd2325b489ea14274b580831d3ca7c4d2227a9164abe0b270b92760264a7a2bc2334f57cf4b20b5336022d5222753d64d3c4fcee8cc4c488c9294cd29e5fa7a919894753d3f89b2cdf2107f4867a2767f9b8c333672063a7a34c327ab9142a508d57b359315)
(br 128
(k 7 13 0x4d4b7324469222350a236af47ccb4ea044299a2149d334ee244cd56a541968f95f5d23e37b36420cbaecd6122bccb938a68c932e3b21192cd9f9b49399a17e12a36a363e65d3612892720c34aabd1f32e4223ec9668579975584a5c899721966f668b52e4448cb9eb367e274b524284c4d3713a5a99a9bcf55eb3)
(k 7 11 0x61d442e457a7e91a7ce4162b39cc74246a219657aa459a14b512e919c82a49548947392d4cb98c9c8f92e15f1d598a786daaadc339135196f4728e5bab6630907f8ea7665853cfe815784096e30d933b29eaf32e6315)))))))
(br 95
(br 133
(br 82
(k 7 11 0x1214bab43f89d909e258bcc92a44454cd3893120e4250922f919612f090af41bc48491d78a45624844bbc478a458a454910cb43bcc8c9971d0f13e55e658f19d8cb8ea0d3a0e2f11e2ad11d5353d388f99b88aa13473e692f30ca215032fa44fe810f1518f13f90a5088308351bc55e555092b606b3)
(br 64
(br 72
(k 6 12 0x3141e2af2f827441672613c55e5f1b8cb2bc4e91b4bccb3c55e5f1eeab3118a58a5c669030b23ea42af4ebe47d8b1275213c6928f9013e4a7c843d906f15789ac0606275973f)
(br 102
(k 6 8 0x1f27d9fd72a315a3a8a34499699045c05122428abcc47e4214e73013fa844e4cb8e879cdccb9884bb2e422bd3b32d030cb4b9671d2764ed1f32e4281d36029d)
(k 7 14 0x2649d9969d1e20be5b2c27f8a8a79fc9d90a842b4c5908a7a64a18a81fe3aa12b5e22b5010633ea0c95a03271f229aaac04cb90a2a17de33107f3c521a7a7265c753aaf1213c4af4c915146f1569210eb1512e44bc542c312e1b4a31428e879569fe2a22a4b9e481a3e659b642b905d1b5620fa894c88922a44a8d5b09)))
(br 91
(k 6 8 0x206ad2c4405125ca8c22546206895688b0db0358a443c48940c81be5221e281accf966a7461848d264e78a3a1fd66a1)
(br 154
(k 7 10 0x2b480a1c9116256a5c8a9092e4cd2849121261a5e06770f60919f9ed5a186c518689519010fe913c45a9e2b1a48b117266922ad818c32e478b348ac75428b11d4c942051c26028d2642663aa15799ab3)
(k 7 11 0x2749132c36966245f2af11619ab5599f2a10855ca1242456b3606334a36584e932b313a16b014c89ccc44ec9d22f95788b2bc5797248a8c668b312b98a9ef957a76fa6f0a3485425c8a34e8a330c4eabd6a09d9cc944ec84468a34ec9d221014eabd9a2d4335473b32c9087f8aabcda2841ec8750b344247f4686f4e9015089d4cabd6747)))))
(br 129
(br 143
(k 5 8 0x26cfb12e1b536b924a5462a658205e64fa6ec645602cd12e5291548ca54d89f4059709)
(br 63
(k 6 10 0x14a122a56189aab612c51232910613b9bcbc6f14ac3052cdd499dadd5a0814db350979c542aa362d4ad61826d871b2dd7226d4d4d6121029d284f32dd9b01)
(k 7 10 0x4dc046289f8a9571b49d172b513e4da444393e4db36033b0b58a93711b3580c24488916682467b274256224452b0c4dd5a5994b096290921261ab431c36a6e9ef38a88aae4a0a6a2465cad491a467b2714f16a8d116ad9ac24247279eb36026b)))
(br 121
(br 132
(k 6 9 0x149409fc214cb358ad2624c69eaf3fc04a389f9186b1fc3fc544b8cb59d373307b4b93747408a4aaaa6ccd4727d4ab12ae2bd8ec5)
(k 7 11 0x47498a3a66cb462a3ef11315293133496a3e6d28d02638143498ea62169a4a859a813fc54588409fcb914240b362b0d0af1fe2a5c82055e9d15a2bd3b210ee2e50a6595f150af56bc66232c8f83fa055e0fe8127e9aa5d42f1099c7d022866b158e89f1e28a9214568e2bccb9989b2aea4a8cd61f7158f8af07b229f6a13fa059b0113a968af1fe2a31496a76620af3fc541029d57c059af9))
(br 138
(br 63
(k 6 11 0x334ad10a262816186d5c85b1025b9dca166c0428d02264a52d89d264ee2c431a04a54283ccd4a52dc4b6d20a5298f64b17cb99c87b39a05431d)
(k 7 11 0x2c6625c99a52ad432c43a863ac704d932792744ea968e0b152a7cad14932d631d404da27c3c8b930d0301518a11622868750c758e530a3618a36689d1465705b93e712053b31889474049f30ca51460d68163c7420602cd5082753ea5116cd6582d53ea530e3f71))
(br 120
(k 6 8 0xa5474245314753b29125a394a2b4a561b1429292a76631f2626193b26aa147ca59fe3a28e16f3b3facc15c6b47c7f8ea059b01)
(k 7 12 0xc313a80cc44c4b34298a284cb4ec747c966cd0a1524cb9e94932e5219731142f9808c540432d6262a44599f221d123e4d627d62b5166cd052a7c244b5259de921f287508879d863a1c9f65a768f27091474cd4e8269964ed1ca3a6247d478e96a9b11d3fa4436ae5622458b2d))))))
(br 87
(br 133
(br 101
(k 7 11 0xb54c881dcd227706d536063352140df34f11a5184ce635d54a2a254a58484094a54a5c9527a3b8da30a364223b394850948b1451931295225a89929481a4552574244f62dcdb4d296121dca98aac480a0a8a93d495371668aa63052089517d038c92511d40c0480993052031b10264864cc5e7210914869f03083829e664c54ee9d)
(br 89
(k 7 13 0x2b46696a28de284cac265465acdc3b880a048ca542059aa12b456a94508eb46b246494a29542b59b84a94a50c7446ab45086f46b269e7f12b469213c55a455213c4ba204a3294950f2428519d73730a367208175ce446947154243251a0a3378c28d56bc4528c92b52e184c94692b21a7b1475a62898778e8778090120a80a8c20547153c65651c6f2644194f37890bc50166a055a9d)
(br 137
(k 7 11 0x911e2ad2a42755a5492b3115a5492aa517228cb9272b74a8812dd5aeb066cae4e28466a9a959c94f90be44a94d2961218a5492aa578925285d67ca0c64861bc4cd409522442053b1962890a121fde28d274a95688095acd24251b0c56956245463c506b74a97c5c890a755a405213c67e13aad13f5ba56621925a92a9d04891ab7334fe3253b217c8244c278adc569925aa75d677)
(br 143
(k 6 9 0xa7a77214243ce42475e33f0b74a98a84895274c590cc4798c94e8f162bac908a518b3116f1d7894d8491909cb163b0918af175a0c2724bab495848ad3c54a48414ab74abc6622b51d3c5d66b)
(k 7 11 0xa93143c56e619d69523a2ed844753a1e295274ba8696a770b581a2a8e93975cf4475e23161319040c75e21ec8d2dca520612ad2622d4b13162a2bab1316124c46693a62be43cd2ef10b1316630916e799725a8a131469172ab51c54ef2b)))))
(br 117
(br 98
(k 7 11 0x8124b47324648c9a7acc18d0264a8f2b1e225491236731311a4a91d51d3a20d524b53940992cb19689a6e53c54df4de16246d3c9ba564ad1a2355b510ad236cf339a85492b4aa0c4aa6c21e569b92b47d2a7711ab3a3865a3aa90ad46acd4b091e6959924f492bcd522a672136a68cb9ea0c4693a274cb9eb26424e4649374f1394187764cdc4bec2a8cac549921e54a1c46146b2e2af9)
(k 7 11 0xa530c469e663992509731f14f6486d5ca6c5c86493ef95094f52acc4ac2b56e5ac4c2050664b2c598b7958714ac64cc59715828c92d48a92b2b14d99c4c64a6cb37ca742e6121565f094bc4d6b7284b98993b3cca109584a1ab9419474444890d4a8f336ae440b253613e275025484ace44acb68e274952a66627ca98ac144ad4f4f89910695256911529b999118fc2596b1))
(br 121
(k 7 12 0x405154c462c2445662848c57c9dc4b91d9fa62314b98a880c56571f0c90eea7a3e816688126440a8484a9eb526226481a7b262a2027c8f92568f87fa7c0502cd22a1312fa06022034f7cb253a16b4706d84a0440b25621393c6033f05f9c9e284cc451a671529ef962a6c2964e1b4c919a4863a48662818091513384a045364e98a2b47262c920684a95622624c6728ac0498be49893352c258acb)
(br 143
(k 6 9 0x4044eab4b93142d69a84a0c3d8992b4a12962a6b0953588ac84b53baac3343cc262a1725aa9b130b1a6c24f69b192808912033f2962629b3940612cb)
(br 128
(k 7 13 0x1ec4f96b3b16a08d629211fc4d539409ad5a284ee7ba684e53b3bc85f3130cd4269a26b094ee2a29a7b898649fc6f063c54f98daac4868e485025366a7ba7a6c4da3627c274af212d6761326d23426612ad136222b550b349da260df2166a74f6b309c89d3bd1e421234d4fe6a0ef358483349d3b89d9eacc4896b3f938a6cd419b21a69f28ad1c4e9228a899245f210e6d4b9ae9ecb)
(br 98
(k 7 9 0x1ec3d9152953f3b22a24495193252e69e9b212276a52e5099089b84e91aada79ed8eb3242489f22369a4e4c70f69109b13e469227ba6c868f130d6a38830fa84a7d8e27cc90f989a4f479092d4246b51d22cb)
(k 7 12 0x56cec6495a50866a13370e34f4facc1e45c95b0915a64b368627cad2e45cb269e9b16665848b2e4e0ad244569bc244eeb73d94b4d10648be62618eb326c56992cd8aa744567614b355352989851e5a8a9b44f9473690953e2ab532536226a6d1ca6a5a6d27aa509f84c5596b1)))))))
(br 79
(br 143
(br 117
(k 6 8 0x44962f30a92b441b0ccb44888a0c9b14688b2d6309186274c313ac95696a25450ad44ee7251b24ae91d9ca5a1f4a58ab2d62fb)
(k 7 12 0xee16a77a6c4c2d4c38499a22626ab14a1f4b52445a9234d1e290a96260f3150f323296124048966a6c3e8894894a1f4912a4b12dca6a961266b2c62a3a32d9a4ac2243cc555695cd44da9586f318e5a9e210a54b1454b1c4b56298ad5364b496d34162955bc741629596cc5222d4245132d0308dab728d12628404daad2d4ff156185b98af1262196b1224589e2c55196a2dd3116b3b102c33fc554afb))
(br 63
(br 125
(k 7 12 0x244a53ac4b4f1898a3cb63a40c8991d5353f9d91d94bc54a13d42ce42863a94bc52d75ac414a48c0e722465a30c9f96652c4de2c511198a3a244b530e0644c42cc51d78c0426464a22715a850acc59a6e3a262b50839887d47488cc4daad61864acc8e87d5896ea12b5d613b38acc9d86d2d563031369a9257585aa6e631113d5a925758f18ea854b15)
(k 7 11 0x22b0311531676a530c7587c94b039498a27f3580c4c2862a848b5314a6a2b09202cd818b11623c48562bcc8489562861a94718ac0c508ad1f236ad48aa9b0927acd81c069e3149094d9ac06269b13613d90b14a7a6f1518a94c4d4a26f153144dc06121499d8a14dcf655a4b150f61dca12b55624b434dc059a10a78a12b11f28482950250935252628494a71a7c55d6b3))
(br 163
(br 129
(k 7 11 0xc52d43154b0911222a52ad5624258a16ab1122c516a6296244c069e9b05aced4a316122749bc059ab30b15a89516b01488b1314589222c56b3b5285ac0448b1586fb16240496b149ea9a96ac5223148cac54a4054f66b2c6694a4881f4f2212ad3692215a894859a4853b4d8084896a2b6133515220b39488a55a852ca5e231cb584d356230c63a427d242a503dce521a6a458b13)
(k 7 11 0xf9599969d1362156625436a6c4ea2a7d658b344e12b11862a48552861c544abc4b580875ab413b8ac454ab3094c9d2222238c554a2cc77255d6cb4e84ec9c599971d0f1899f44c56a9b1964aa440f6cb9389fceca17893b28436b2e2aa5083569365082bcf4656592aeb5891d26c7d0a951b0c4462a4ede2a525a32c88c4c9287b78a5b3b9fa458afb))
(br 43
(br 183
(k 7 12 0x81acc529d6cb1d69b8eb598c3295f6334a528c54b1ceb658fb1d6b30b375b2d3b150eb9593659a2624475c444d92222b1175b242146d78a7a4f56a8aa95f622a44e06a514b091520fa859c9058aa12eb65ac428cc73355a59884ac596558cb1134de12b12d484889274b566ace070125629509659491e34d898a55187d9967d1529b638535371319289a763269a52bed22c5)
(k 7 10 0x3edd6b32b47d8cd3ad661d6b365875acccb4ec5475a061d6c9294488b5529d73d1367594b157d92d40c4d90352c55090fb97bad96b11426586586d4dac48489b32d9ab381c0442596294c7245f64247d2269122665a9606c5))
(k 6 10 0x26cb31d6cb07cbad661e6669d71565a7452a123ae564d96689913424f307d8287d84bad96b1058c24cd65858a6cb31358499acb44e0701196424a92743e8b38494a6d136c722665a4606c5)))))
(br 99
(br 143
(k 6 10 0xab26d130976591525a5691b234dc243c496a5c4b8f644e5a98add224548093a5a953314d8b54b454841add4220c7f56c5586fb0cb2c4ad26c235114daae122a4ad0f64e4910c63dc755256a5df6eb)
(br 63
(k 7 11 0x424b71e658bacc30ab20215a5ac058703a7a6c2b62a62a021424ebe50911a1f2753250a3e5434f75acc42a0642488bc459c0d62136b32b442a06ab6284dd3603132268e9d62532d25313050a167225c3aa14919692d1432978bad6225aeb1364b5d64b63ab30b3899d6ad6291d30d0322698a3af18082ce9ea130c23a9d59831acc9c94964a3ab75088326ea79355aeb13a50841a0264cc56a56a6e2afb)
(br 47
(k 7 12 0x65c7431597091667d996eb0c37d8eb65858942fb2b8eb32c5b9f278c4e673f1362ac9b818fb2c479a3b15137015086f2dcab6587ca744ec5448b1444ceb588fb6293659a147c8fb5883e8c334a3afb8a878a2afb80a8448891475f6798ab80b2c8a9352d4ad80c0cd74f)
(k 7 12 0x7ca062cc9ebad622cc9b0b12ddd679b2e2a13665dbc152cb759ad8a16e79b2c2cd0e2753627c4e672f0eb5991d3adf63e52915a21c78a2296bad66b14045694655842bad66c58990944c2548ea64a962884a549158bad960b751c759226b588eb206912a58a40d5afb1d61053e68eeb4285898b0981acc798a975855ad60244d092cc424a348aa58a40c80c24eb58b2e9e6f))))
(br 143
(k 7 10 0xad828ad2a482a569b09056c744e83f9dd5b314889fa559a1522c52b1d52bc444d226689d040a759a951225893aa998816d3a1fd9a52a55e228c528c3b8aa45c9fe2afb115224ee2449509516244a96168310124512cb84905404568eeab32c3b83fa744b512910eeb57d82d512775588965d362703)
(br 63
(br 125
(k 7 12 0x23aa15291d3356612b297589d2c501166759dc89853d4b0b4a63a28f1d75a8672f114a80878a73294062666c0c8e91d245d647456a44b90ea56922eb58cb45c963668ad619110ee40a85d62742e502a115aa514ab19d875a748ea9475a06ad13775a86be192b32b47703c93a52a063a1e2554a5d62cc815ca869f15)
(k 7 10 0x4ec56b0c1628aa967703056c0e52444a140d624fe0209d2b5d61224abc67e772423ac1163a8178a86171315a8a9155c9018984dd5b151569dc059a455018485293af111a4e9dc6694a2733784c0c53d728980f4a5a7bc63aa1858f91e2222ad84ac464949568f94266e19256cb42b6133b1f2a1a7c54568c97883aa74ee23af150c2dd6b3))
(br 133
(br 151
(k 5 7 0xfb20cb327659c0c788f17d96644d06a10de2450e4c44899327123094b906cb)
(k 7 14 0x12a5f3ec274beb3075c255248856c2512245624e8de090a12a95985ca8e2a25491759d42e5464c5222452ab122626217d22952ce4e75a76927709d2a64e1531d3ae2a9082754648c74519d6b14d5e2a1212908426629aa5cda488989b4b524509484decb0eb08eaa49d3b858ab5434f5984abc42626d48491788f11e2b123a9da49dc7888ebc4bea1898669223354d4753a23a9d0ee9113acdaac05973f))
(k 7 11 0x22250acd030eb37bec8499a4bcc975b2c4756665850cacb37c8cb19713818a503ba545f93a440914acb4deeb1963acad37c55f69d19a378b3285e228c6f8a89142429a894893b1317266a273f81c045362649d136588ac7478c4c81c9c509962e4a3a465a29491788a50dab98ad3c2e4f149cd72f7d9112841524ec460a1d4ad84acc25456c44a135895a3bec43916116a92760a2549184b2dd6b1)))))))))
(br 99
(br 121
(br 147
(br 83
(k 7 11 0x3d457827d434f758a11434d11ec97dc548d87ac6df210aae9bcaecb44e92254552f57589f22aaf152f56587abe5f7051167d86f27e366598612637a8f150fa4ebe4cb57c048a824d5f154dcf58d82b51e6911262bd5f623a24e9b3323b011621749338c559709)
(k 7 10 0xeba3a0221c935262b4f4fc8490962a023162aaf20214784b14578a95247184c542b62a8ea070195a3c569421eb194553a284ad808a96284a97c9f58bec20a84a3c9f6288f25e933ae2a0be9d2024ea3c84a4d6a22a8c9425f24c29a8a9f6122127d49a7d622630513182a12b113182a12c54045481dc7da3a65621ec3dccc3b8f7474ec555ecb))
(br 151
(br 83
(k 7 11 0x46ccb276a79151f31b22acb578c96182a4917cc6deb0515e619ea9e844b0c4894250512252917cbd65a1ea97908c91431934f50b0e2b0d23653ccb1269d9ea65855d6d86891267a84b65986979992546c49997236288b4ec56ce69da4c4c91a4348d8dabc2c69a1f50d38b2e2b09)
(br 101
(k 7 11 0x15e7a89d0a8a3d8aa913ab523291ac5d70543408d9284e8da934ca3c38942b5126b17584f4e29928ea13141b47d4cac4a3a755f150af2d424d1ea90499f57e44ac62a1e448abc44ac44f9262649347aa58b09)
(k 7 11 0x75a12b10af75a0684b14618c52749357c542c61a11275b16133703ad53096285aa4c78a0611a3ad26af1eaad84b1440c4696a938482d5273b759863144c8a9236125a84e9c46d3ae4a9357c56568f07d58a1a8a89d315ea1324fb148d8990fa41a4c899dac61240d09036a64b54998af91250b52dd6d32628a158925102834e89d0fa41ac492a644953a424da265f27149c555ebf)))
(br 159
(k 7 10 0x3ac47cccfb0af8dafc8e8ee7d88dabd7eb11398d84795eeb959f6c512b32dd70d2923c54212358bc5960da24490a64b51f29d5fc6d5f011424797e6583b8f9414fe9911a438de4e5029d0811c5018284e932bf32d624cd2562cad5e1423fbed8715)
(k 7 10 0x9750c8491bc63b0109329e4229dea13ea76183f91ea70feb175c3416a8f61c0c2a5ea205962fd262fc5fa4ccb1495fd1d6225c53c8c5896a5fa4c5a91b0bf2356c0e025c5032a4819522a5e33526b31078ceccb9a8f12a6922ac8d0919aab607230aea6aa73f891a3aa947bad8b09))))
(br 117
(br 143
(br 132
(k 7 10 0x2b48909612d96b108956b0c2eaac5896a26c4ad528f46a4c4ecab102c35398a2761352ba3a7cab588309e29918a912c47749c7424c899d96229cb5468a71d4b18e8a3abe1128329e769f08929e76c322653aad5b1113914e55d1cee29c3baa4b18e853c446294e7756865a4c9f1e449a3e5623a2353e48aa429cc2ad2c61b23)
(k 6 10 0x5387d29d2f5593b152c386849a4aa92b44eaac15a8954b0c1533b4f89d2455661a9e22f523a15a7b88935454245124e848b2d62232a75a95b119d88922a1233b88a9d86fb))
(br 151
(br 132
(k 6 9 0x11d65abcb30cb44512b52869599632d26a90819689957a22ad0ad5984fd3d194ad964b496acc2247d4fb2c99a22ad89ac42a465ac49595232d22af4383a95b135589b162cb4ad26c5)
(br 130
(k 7 10 0x10a57aac92a4c2c50a4965a7a8c52c6cea7acc498b35898a8acac256991063891ea98a88347457a7d2b4e849aa58a27a8cdfc27e7b670329f53f4f2532b58b2c1235d4b42b6823d4ad88ccc98c553a2b445932b316e4391d4ad161f53ecb588548832455e8715e7aaad8b13)
(k 6 9 0x9d1564b6522bca92ad8b130446d28cccc4e952c5898b52cc83061509522856b390a92d5362bc992a5969f05096a4d5991e89b262af9)))
(br 147
(br 79
(k 7 10 0x7da74b515b20a9347936214a17d87daa597150a17d8574a3d3cfb0505b98eb6a3bed96b10ad8287ac34a387196840d6e767a997059e824e9e65c148ea32fb3d6521498ebec3ea8a28ea14453bb8be4889264451e11ea965c162aa7)
(k 7 10 0x9187d8cb82a747dac56e5f1055b96262888ac48ea7566091a7c8c88a0ac3539bc5a8c924713267110b549a46197335bc153a24c56b0d4e0ad91c158a4147dc7429d865bab42d4a17c87c9f6b74e8b549b262a8f))
(br 159
(k 6 11 0xa73d4276a9619562d4a9919630d18a2145353810ab155acc5a89f2d50a30c9f548b33d672a78d8c595c1416a538a75898b05a3c4c58992888415298da9c828a3cc49188ac53e10554c6d86fb)
(k 7 11 0x2ac53c345898a1dc1dd5649a9c4ec938aa3c5891d62a2acb91c2407f50ce4c98a82cca12be8e64c56362ac509924848ab253ab789be413b294242840d6a14eb24ad47864a748ea84ad3fc556e11e538ad3fc5586fb)))))
(br 125
(br 97
(br 83
(k 7 10 0x15f4b488bc5090a113f11222c944827d431d9e91156c543e4852323262aa147842c54245424650af94fc9c46e0a416221e31146e5223c42a7c9d89f88aa41cc7d4fa849da22ad098c451a5693b444dac98acfc4152254882a44a98d898c7505969118485493223d431d15b110895184451ead36b262b1f)
(k 7 10 0x25a2d49181adc2baad84c4426d6a26a61444810819da233f0754ed024ccdd5a0c2a11924d87d50ad44f91f27e22a9106898349b49f1e27f9b93788ab5131501f51d30c554247c992064563e9b2856a44481c9ca68b54266241431933358ac7d5b01))
(br 91
(k 7 12 0x99a031d12d3c65280c4c5694d2cd338ea03090a18e8a10186bb1d509fc4753a8f43c544748e9191c4a17a8f947523290cb19223e3aa143c553a12a254919691d2fd3c659229f588f920a7d4247ca4422b4f27d4222a9d245971d80c9c15b3b8a8b109558c761215b0125b134151d0b182a26848772b4978ed344a5124b5624ecc52215b0315af144498a75eb1f)
(br 79
(br 163
(k 7 11 0x40c2c69a11e7b82c7d111f227e7caa58af51114484fdea836296a18a4ec9d7e22309115509156597f1d58a1c5a86592c98cee2a2d4b116303849ea3d5f24e509162f119618543158e9f458913444338decb5185fac4a717e9717e53be4e623ec523c47562cb0b18fafcf6910a127e715a8ad1f2455313e4feb580838a3ea944844c89bd67ea96293f224389122a52942a23153e54e9b)
(k 7 10 0x9b53bd44563a3d54f37252889124b5158e88ac74988ada2c46124748d9b488a74c509897c9b88a25eb1f24e1f32d40d274fe52475091f3272233f62865c4c0cb589431d3ecdc2b4cb2b89b53c9e2a0c93dc1415b119fa62f1263090ad8891d3e93f44c8f4dc563f3b))
(k 5 9 0x5fa84b528ea916ac91fc23e8e64a224fc8f549155fa744fd525fb143f84e65a8ac4e7e4757eb1))))
(br 143
(br 145
(k 7 12 0x8d245524056a8f2fc2028f3989c984bead16e2fc39a3d272b0952b4f2ab0b14f8449ecab48b2c1b5262454151d393d91a24486c056a1ed5a0bf494947118a9532d0155a6c5b9562446d132b51015a88089944d6d5a7b4781e552930be9e91a89075569350f6775ac0536c3)
(k 7 12 0x10982aa69f1ea82adc0f69b2bea3a3ca911ead0f6b744b0c3d56e1366595aaf44d3254c5b9972744d6a16a930ad488c92dd6a896185ba44f5424c324e7aa12618425029f326a6264b54268e7b828ab32c9b424c305bb2e121926b4ad868997d34325324856a32c9b2ae262645496a469c456a045789f89ac61244d86264b544ca3a5615a810da3e95ab15465f0930e0b15))
(br 151
(br 138
(br 97
(k 3 3 0x4ac95a6c4d94313)
(k 7 11 0x2569ba6424d06b507d0da484fa93959932516250847cdc1b53ecb4c88f1ac5096283162cb242715a8cb2a249cacc992d142856a4c95a3242bd42b50cba389d2c65664a650e0da56a64b54d85b95a810ab2b4b73fa845b899225564941b6d2cb4fac4fb1301b55e559c51a1666d4c96a2cccb1268f21c9598aaf21a9b5488310eb308321c414da7d4fb2c4eccb4fafd6211e57cdc2bc9b3f89f58c4d5b09))
(k 6 9 0xb72ae2661a247a95eb30bf2755e7a8a11369189be46595e4ac2b6d6b38482134743ace26b10f9909134c878c4c7cabe4a2b45f9964dc8c0f2ad55ace12c5))
(br 147
(k 7 9 0xaf15e9913e4d89f5792326e89be522b516a4d848ad57e9315e899661473da469f6592948d7eb129e848b12bd260919cc1448a644eeb725247094fb145a96661a222641f4c350a442253626cfab516e9d7c8c32ccbf09f1ed22cb09e9d499a7a6e4701)
(k 7 10 0x202628b52668ef90c57c849a643f926b5193258acec7ca022d47d8a8b311eb52dc32df29f1668aaae8f13252f50a915244a7c4fa34ad8a856b141ed1e5fc0427d960f6ad4797e7d91c242b2b5478ad1422856a081444fe7b1ad5a8f8a84f95ea10ee3f8d6ad1262b6b50a6c2529adab4f62d4ad35a3e02c3)))))))
(br 95
(br 129
(br 147
(br 133
(br 90
(k 6 11 0x2dca12c6924ca2c21c6190e8f2dc4cb2cee892943a8b913a45c95225d85799b454d602f913a58861a3c4c99a57a4c9f9f287809b452850c050eb3)
(br 72
(k 7 12 0x26a6596f4d5a449a5c4c83aabea1112ad618ad84c8c5785b8df254e932f905f4987c92e52c85323e49729586404b184a044b86b578ad294af378975b84b1254e96c5894a6b43856d3b9290da495b9aa8b1b0d72f2122c64ab7499b4284b1162992883796e49ab4b596e486469d202b136849ab4b12dd1220a9d285f28b)
(k 7 10 0x26466a84a5162669e249576809b495a02274cdae85895a4ec1501a7878ce478ab45699b016183790136abc5990136b364b45036aec80976f910eb34c84699b011d542424b92cc4c88b6686d61a1323568599f29949459b353a13b2b18aad0cb43aed4b21)))
(br 128
(k 7 11 0xdac318628a9f8da242d48dad6913353e5bcfc2ed1b4396eb30aec953a2dd9a2cd6b11099274b55d87da447da74cd236b54984c95d5a93a913353e2426d09949ad4cd61866a756ef9091568b52641aeb65dab6120ee3353eb50b71bd6a245321ad87219e80d69166b0c9aa770917617c6d49ad61b23)
(br 93
(br 79
(k 7 12 0x1ea6d1f64284a64b124648e429d01c64b454ea121e48190a9440a422054a1b5233e5214cb3448e7a9493229562294e2b5292a18974164a3ee524367a17c889c488b2c5460a5a5050ea82d6e2325a982f8e35d2d420b5b44c249ec96761092fd6c84b2e4691)
(k 7 9 0x4f4245219ed3c4867a13d4cc869e4f56a84d6c0dab54d89ead45aa2532222893e53a4a54a2cc32e426d1f686ca53d97a1c426b652941494992d5f206d2f9f6972949ebe65e26c484de0df21a796a84d6e4693))
(br 143
(k 5 6 0x15b2949b14acb1f68d8b50da9182b0c2446d7d848a2448a5e0ab7)
(k 7 12 0x2d61b2f12227d6b23065a76914387d96b5b5b8cb1325a8917dd6d3e172ad27c4fad42deba5a9f6915884f8cd2e55a48a2c48d5a990ad0a52da7c6dadb0c8d9363e6869b8912b49fadad45696a48bed272908b5689113691d6d3e294ad27c529ac488915786b0daaf22d5a4fd6d861d4295629f0897893a36ab44155a4bc7dca52e1b54a30c90d3d0991a4526c5)))))
(br 155
(br 97
(br 133
(k 7 11 0x40516a12943cd4a22a44c244cb34f1569fc508f3528a12959a11e790eeaf135445125ba2d5b450f35292945509404f1569b43e436b155e224f91128b508771b44996e895686d52a443b8568ea775083bab62248c66be602b5)
(k 7 11 0x56c4895a6b24648ca53e67612230ad46daccaca5a371f14a1d542294a114a284ea93958a116a50a4d3e1b4b526a5ba228b222409327f2361fc6d5ba4d5b151125c9321f24f646991153e49149a7d6a09748d2248d6b0d23491b3542445150933b8d63f9351330945c8d5b010811b5220db2b3cc9f05b1acda91528448618acd448c449aa2222c91919dd5ac5))
(br 132
(br 133
(k 7 11 0x1e66d09158a5c5343092236a5d2617ca6a2b3b5bab466a462b50216a569b49749849c55232cc3f8da48a5c96990fe09725bc462a4479ac4da24502a5162871324b830962912944e4ff15408b521d6612658cac5552652a9a912b45ac04daaf)
(k 7 11 0x9f628bb2b46695aa296a9f8acec2b4da2953e2cca6a7d765363e2c4bb0fe2c52e4ed5ab71028898a21c5aa956225c815da7c9d888a94c64c89f2b4c21fca895a6d57a4e2b2f0bb4f89f8082033b36962930b13e99a48a7c5699a9930c8c25ca5122909853e48ca5628a6a5c26aa69dd5a4fc8e02f3))
(br 102
(br 90
(k 6 10 0x264f32023e4ee9311b2028acec7c9dd2624479276775da7c79890a2252ca57624c9f222bb8a888cecf380849c04a2c461687111245014f85f58c44ced5ab7)
(k 7 12 0x4993ebb10e4f879c2cbb49d3c4d50e4996e368872dd661014a52293079aea429d11204b44cd5112952348aed3f2513e42c5755b3b5b8a15950e8b08acbd76454408894566abb4f8a54548abe5261769f91865c7c92a42bb798932765795c9a90252a1e1699))
(br 122
(k 6 9 0x10b1e71f14a7cc8491879c65216284e5454e9e31985d3c94845c851f4e827642f3243235dd0457a524e61648c28616f927c18df29094af34e84f92336a6491a743c52136a957725)
(br 92
(k 6 10 0x938acbcf35043e95e22b2f3cd0b48cdb251f24962b3b2462a30d4857648e024e6162ecad0bb97a16528bb9aa1c8d86317c6b97a4e2b4f0ae7990b3e480a23152950e454a522a80be526b5)
(k 7 10 0x4f9e69d122b12ec42cc53c90a0da90a7cf34e833a7c875d9f41e248c2d065549ebccfe498318b29d43a64ae95d94858a7e2a4ac913ce1627c456ba90a1d76b517606d4caee2a22b2b2ec7ca2a991f28aad52614abb2521326d15a80ad62a4049122a80ad5f2939d814b458a98c93091a2c9478a2a405191515d95b1514a49c968a990834055d7ca2a5989310136a1c9aa2277a2ad616af))))))
(br 143
(br 91
(k 6 10 0x334cb1eafb29a8589182c243edea6685298d0b48c65a461b6174d1625c9230584d8c4ad9a7a8b94154d48e127309f172ad245f60da910daad8583b524b9959152168925e02c3)
(k 7 11 0x9b13652bcc176cd919252470952a7c334af79986101495e6cd0fb42cf3a6b0d128a8933d4569324aeaf0916a29b2babb0e4677216196bba65e642c244a09b532f35c92f0f14ca4b0b27cad9214c84fa452113a6d92bcdea11b4acfb569b4528e69f2ae2eccb4fc8c535024bc2592f57d14db0b848a509f84d5c4f8f340503451e6809b41d5425c94b211013ed3e2e50140862a94b936a458697))
(br 91
(k 6 11 0x912d54b3b1f627cb11fd6a5c8ad275ea669872905cac5099d8cd1099dab68627d962d45699a618975ca4e571506d928cd5a9250a59da0b2b8481d692810b9569b5870b)
(br 75
(k 7 11 0x409f4486922166d65a4a9906d588408db450da94c85764941b57649d3e2a1162b4c636d3e16b90fb499216289d1b54524445bc616f510536882a4d3e1f4ad15b215d856c44b12047f0f3358fe24b2b499b62a0f336c94469215685895b4536cae17090fb4f8da2e62a2949f62831475a49728114a5c9b616c3)
(br 67
(br 138
(k 7 9 0xf32ed734f0cb79840c24458dab95dd0c848b51b5962d46d5ccac65972334b91624ea961649440a0ab9498b92d5099c893212812162bd05499b5e6264b1102cd27ab4a949093a588cb4cabc4994a2650940ae57767)
(k 7 10 0xb31433ee2229ea5908b392866c3466c467abb1621730d5d886b3512162b53ecbb1065d8d66d52890a95f20b5528b566aed672921aa787cad5090b13691a2953b4910d4459a84b2c7c94ab99584e96242502890cd1b56af92cc242bb598da29b0940a96cf0b))
(k 4 4 0x598c352b147897227d9abb)))))))
(br 121
(br 124
(k 7 11 0x16a2454f0d0cd858a5274a0a9eaf0b92bcc2b525a9d9314355e25a917aa9cda315294fc6c2d57229c31c955e2d59b2109d4c96a2854e2d46d5c8cb12665ad59a26450ad4970c2a70e246525909b4a792153a055f1509f8a13b8a2a72f54e96a28cb566c2c4358613eb566c063737)
(br 79
(k 7 11 0x1050cd14e919692194c343e99a9083d5233562c24215362d9762ed96212bb212cb4b85ac354f15053a445ab34c38d84ed6abb19b014b42954e2d448a957721868b524448c3521098a14f12b66105b2ec7bada466ac512686a5691c06133712d3c66a23a1c68a2d46d53a94c38a8c38283bcfc4854e9b2428ab0c20642cd808b533466cb5151ea668a752c861b1f)
(k 7 11 0x2b4a512eb9212b110635890d9c7631a9c619ea5399a29e5b3d04bb36430b1425c85cb0d094b9214b44b53b36a42af53c54528669f441a025cb0d2e4b452c846194a1b5215cc554f1f1220a553a46429694127e7d27e52b0d9a246a7224b106991c06133712230e5a14f239085dcfd9a24701848cd4b5210a16197266c563e77)))
(br 125
(br 124
(k 7 11 0x334bb444368f54f89d314bb166cd43c6c5d96a1ea9f28e934e866b0e022744fa9cc509d7a838a74cd2d5264b65ebb8c8c320228cb5a3a4ca3cb428c80ad586274a313eb5a3a845082ca4e5616aa14f94718666946a711e51a4e033b8a89d13a9c84a56e9d3ba444889180ad44059a19b015a853cd5233b13a4056a2927748a84a39766687b1033f1359ca2ca789d29e727748bd61727)
(br 89
(k 7 12 0x9acb48d8c51d4b1274a18ed245dbd47a8c542515528b10da5ad1d3343cec295625253ab716a2249d668a319c855285aa94205353190ecd508a12d4588bb42942a5a485dcd4628814ed25eb0b20a8ca3a293274e9275a85893b1d0b74ebd65a038ad622bb42d9a2b414a4da4aec5da3a3695ab106d9a8a5264b1a4b16132f)
(k 7 11 0x52d1d012025d94549c5440677052628e88ec45e224aa494ac52ee132f0fa4d9864890923b1536838a44c34b89da3b15528c3136475220db4d61d16031f25a28af18885da1e3625c5292ebb0a5488dac58485ab0cf51872d1ea29d4af10788f31d0f25196b3b528b561c563e47496a762a2912d5762d3471eb5b62a030915f4ed0a3c8a732cda0a26d284f11265d9e68a30ca5518bb2c4a75ac564f35)))
(br 124
(br 147
(br 90
(k 7 11 0x52d351222cc4391a4c8f67728e4995b37e0602af2964ac9491253a44bb2daaec066b3b09d29c1bcb75393a774889d1d5420b74ed1448c36034910d24a869bd35959494ad761bcaec945799b454d60311)
(br 72
(k 7 12 0x2029906b808eac30de15e6f9fa9c538a724a53d4d2b4994f4950d26ea7a1b3f21b2b5784ca4a53d4ca78299bd4f3f7a9b4468753e94d0c23ac953d908a7a46990a32dc539ea0aa729e2926f9cc953a4445a54ef5668449f45a54ecd0a7c154e2dc264f26f92a768a77021ed246cd54e29a3d5499eaba92a347ac153a275324d5428b)
(k 6 9 0x6d14aa2888c95472b17252aec284a53c814a792369eaf36c84111929e57606f92899a2c04a2ad282aed5e4e40f271a2aedea9d13a29d1a4c90130e7629cc38884caedeacd)))
(br 155
(k 7 10 0x1f430cef391391014cabe8a495397aa7427475489458090154498d74c21de72b50912d6721d4914e421c935ac068a544438779da466acd0b557986222b5575259d8b5334c33a8b51725299b691875114a578a15ad3c668a12055f45958cd0670eb4550b0e7315)
(k 7 10 0x28a7aa74cd2d43d53a13b48a9d9a177315a9b421d6ab3050ad57216acb4459a0a79b657692574516695ad55f1503686d5ad35722d433a64574c24ae2a275768709d4c8fa9726231a9d5e13253b2c2aa3ecad322326353abd9b21)))
(br 89
(k 7 11 0x84ac4b510136a3a992848e88ec4612474ad93a945283badd3a26ea526692a762222c4385a9ec9996a8793c0542cd13210eb52645ac242929aaba87528a34cbc66e43446c946f15a62c244953a494bba7a6421c56a649d80ad64eaf10e4c8a4ab61209d409434f13284d6c789334e93231613494964ef5)
(k 7 12 0xad619112859af10b79d93550a222dd23094d6e46934ec91a6aa180c9c15f274881725395e7748c9d6a2473716a21d9b3f12f2117248848a84918814b8dab9908972529d9111dd4e912b44088545a859a06f21eb29a9b448c8d6b278083aa84a527e3b8a129d169105688753cfd2248d3f50b35eb0d))))))
(br 91
(br 143
(br 129
(br 125
(k 7 12 0x18c4b836a25867a8f512e3c8fe488da5aa2444913418b536ab6134d2265c8917a8b56182856ac316a568ad448972253e24e9d2b52a36a469a2c425672912d42b52a2b4daf152ca47a9724b52228289618b516b093d45ab0c2b56a15a4513a950b1969b51291a68ad44cb930e2b05)
(br 97
(k 7 10 0x7b4aaec48a56226162469112282848a24a090548a426da6a46955d9dc368389b56a225220f23696aad2441b55a48d6cf648444a4444ad44894d569b6161b494a44309213c82560a7b489054552136ab41ed223683353d219e4914fad5768f)
(br 132
(k 7 12 0x1766598c44aac5582f9065aa2444ab5761223696a8965d34958548dacb44840aecab56c5420c4ace41027956996235122b56b371125aa7319a6c2c2456a2441dd22bb4a9960fabb245122c41227789906102bb42cbe89568b12e416d0258ab62b0515a4ac5cc154d12b829cd1e20aad08948a0256aacbb15aa4949829572b2f9055344f8b94b9224497d9723)
(k 7 11 0x176ad15b45226a5176204894ebd42957632d12cd1ea197453d43dc4e0a3d64219655c8d9a7d12f42d5e20b0b93844c1432cbb44cbe262945dcf4859dc4a57612278d8d0165a259a13a828f1919ec91aac335514e5230b13a415524155342d234aaedeb250ad3690b07b42d3a58d35153b885a3cad32c82a241b61665abca5938772b48929455cbc588ad0ee8948c1626122bb2ac54b2c80889a0ab59ab5))))
(br 125
(k 7 11 0x52a62631222254a93cec19cbb17261ab6be474ad9dc54245ea5289130e5a07f1e4893188925c7fb1a943fb0e2a28a912d448c051593a7c41501938ad296121461e4a15ab0c849861e63a9da962a17657d3b4151e5ccc46694a5cc555214b1d091a2c142460b2d1625754542d0598c252b2b)
(k 6 10 0x33480ad52119a25298b35ea29c9d82898c16127889899a2b54af190a549293f54495cc60a9084c60b2b8490520a91425e2a9)))
(br 147
(br 125
(br 124
(k 7 10 0x4ea3e0627deabb14e5a8911230311ea13d53b290a15a95f4a5054e99b0114e142c90a594a7d3a2a410f477aa744bd12cd08747ad5771909d5096a274932853e27e5b1508f4392f23e0a07743a7447ad6922448092287123295089d10ecd09d37a5e29c36a241760a9d47a45eb0b)
(br 129
(k 5 9 0x5dc244e96a17c6d25522ad92e2752f1f4b90ee9158c143d4a54e889295222956b29)
(br 149
(k 7 9 0x2028f266808a14b62b4f1629ea0224d3b4b4a18aa7c4560212abb9682e5528f20295498957ac141671d4154d2f8952cc8ad36925344c5524893a6f7a945263710a9275eab310936850bd53a1ea9d48a551f0b)
(k 7 10 0x3c49d1922953f154bc285474ee2a80c74588792a4589b4ea3d53b0b2121dc44bd53b858bb276ad8a8ad1920daf556c2d0125ea711542428c6d43c769e4265eb159828af594c4ca3a03090ee50996968c31f45894ea59dc553f35))))
(br 129
(br 101
(k 7 11 0x1643b8b2b50b59489d244afad83bad68eb113a6696a56cb59490991c04534c99795e414751234d848af23c9f95e775ac2c4e962528a520a66a427da08244ee44d7d054bc2c69b0b92848d350112a254a59081ed3523518482fa74a512254a3d6abb)
(br 89
(k 5 7 0x8b15b45a4a84ac40de8b66a130113a6683a9b64a07536a3e130b)
(br 71
(br 93
(k 7 10 0x90d05250488da431223694d5ac315a9092348c2488a162752e19a6d16985a451224aa92829d7ccac7c83aa449d3d8c3425128084881b6b74d56b0e53130a248e02426163342c95a4fa46522244899af9958c310514e8e949ee26b5)
(k 7 11 0x15d24cc315d2b459ad95b49ad45a95b45c4c2249d2b9264941ed22c30ad3dad6b62755b094a6a89ada2e26334b513a49be657010da1132530c44c25224043aa2280a12ad5a882a745487c9653a224449f2a6a75232508948b0d090914251252ad6570b))
(k 5 8 0x404bb176859012ed0b4490b0911b4cd61aedf20f93dd1c7c8952268e94aee2677))))
(br 117
(br 133
(k 7 12 0x434f913f5085493a8f4fc2a4f12751e8b7a9395345093a3ad3c4153a435212d4eb3f3bc4c4581bc754a4ef492842a420a949dcde91868917cbd69e3c53b2851119a7c8468da53cde91102ad23a888de7554bd67ea70ee8892529d421e34f13b2509ccfc9d334ea8ea9deab3)
(k 7 10 0x8e9134342cc9f8989186a9e52f501ea9f94c4d3a11e59a7c47951445121428f4eb262a2528892989a445c62a14313466529f53be432c658a947a4cf98a888847c44cb8acac969eaf94e82748b88acccb5887aaa45455225a13f5b7acf44aca5230d13e968ada26917abe54f05))
(br 89
(k 7 11 0x1e2a10ea43a0acb08d518da3a93af520a2a49d13b3120a4e5093aa0464912a4bc5ea6f2ba9da223349d28af11e24f13b5d7a88ea02871525c99a7710e234ee5f1bc1bcea33592f553cfc828a7424a4909569926d7acbc5393a13b1132e662764215af113a788ad84bd4da8f)
(br 101
(k 6 9 0xee7d122a72d4488af829e24ae129521209128a9d097a892a12f59d92f16b3f3a80b331478b157cae0aa9)
(br 83
(k 7 11 0xa92547abe43e5ea8b152868c97c8f91f2f545cbc868b5325f23e4244a2369313c4f92f9de92434a907748be5422246d078d3523488da5115266c344e99a368948ee829bd22f97ad3c0a92fd3c54922f13b85a9234f7ca768895d1b436b345a4536d256e0a6f48be47c8bb11d30a44be2446f4485f224ea1135d26a82a3b4f36aa5eb3f)
(br 71
(k 7 11 0x912b443aec22d014896b0d13a2d60264be47c92a548b55085d9b484a45ea1b4913d45db0cb59f84e9524855a6d1521f44164a9d7c88986a441761653af9a2ad4ee4a49d12275444548da15a891d49d48bd51713097b4845a4412f6992aa5097a84ea44b51222d5776916a2d29d48d35f224c4896a84abc48a6284bd60b2b)
(k 7 11 0x3e5051f3492627cbd4535f21524e9bdea12af582cfc13a5da1df206f4e96284a560aaf12a2b65e125424f14abd43d52a1d48754a84be26a869f2f52468a9f2253233e52b4915a3ea0a1134d4d5ea1ea56a2eba6196b3f3b89510e3e54d4152a6b15a2d5150912d53af950931176f94a9dd5f13))))))))
(br 129
(br 138
(k 7 11 0xb93352515ab505f2bc51622206e33b56c24579726683a8c682ab6132b24a3356a2ed862a44f9768910288ab6122e4cd0ea49976c30b624cda4456b0995a3c2c4b93364a0da890db2b20a4143fced06ad84acc4acb5579476685d88758cac548da8984b2c19289a28b52accba389f20c5599761116ad3f82c2c34255a810a922c6d65ac57713)
(br 133
(k 7 11 0x1252d4299e25ab0c7a86d4495b090f5224a93364a3e56a53612830af484a2aa4cd9296a1699da9612242a2c94b51225a9212d4dac34251f2b07f66a4a1133715d3699b2b26e1d4b1a4ab612b3162579ea20cbb2459a3356a14b5d334928af9bd3612cb)
(k 7 11 0x2cccb3ec659eb2114247966245123ee8e196b515a8b14a599f2fb3fc4c958b5419f69315a8692b32d5e3ed724ac82a9a43bee121f67f2723ede25aa94b32121b49d2d5961fdf74789ac46195a05f448529fd5b137d892abccd0a5959130944c5790d66a1289ab5060a6c311309036ad5861b4893e59a84cac61bec448b57c86d3e653134792512a4e88327a44a1d4a57b3488a0a2948994c4c66c2596bb)))
(br 125
(k 7 9 0x111162294c35d98c8591d58896c6496a2576871093ad624b444c25769f1265888720a93222bb1ea9886d4ac2e132b23a6693a2c47aa744454ecd9683f92b368874ad9a4455b0b23a4752b3686956ac612b3087668cd888b523288a75d6f9)
(k 7 14 0x4465715212153153e60acb2567c8f9998b32bccb42562197090a165be62b1315d33465c852a8682b6128f27e84a0a05f9fbc5eaa70f13ac78cfdea13c244be2b51e41cfd424fd5f1322a908bb848bb278f59fb2c65a4223456c16132b54895c442ecc936b2c494b55794e0db31256cd65c846489cbd4af192a189badf232c5c99b210c95087527492b35eaeb256256f54692b6688d444888c2f556c25670b)))))
(br 87
(br 143
(br 129
(br 75
(br 144
(k 6 10 0x24a11ebb32d3261c545d9969298684d34659922e4cb4c88f61ca418d2911e65a66b60c3a3a3c4ca128cb2e9b0b14749c197414968ac94e8a29eb411ea93c957625586f3)
(k 7 11 0x25a1f461a8bd41328178831a52c53c84d174f32b5524050515a274fb4112a54c942b6170930c9220a32cdf41202479724650165a6485941404b179c942c65e314b1406170910162b0cdb4520a25ab932d32253534bc3268a2edeaf30ca7a945a6c2e4a3144b50562a3d8617658d35050ada28cba6c2e1291))
(br 82
(k 6 9 0x65cbc64c2c479212d59747035aae5e15b09858cb1f423d9a9915619b4d85c268e670670aecb0672b6424896a8f859e727)
(br 138
(k 6 10 0xb530c5c996992ac5aa4232cbbb09459e830c93b8aa31b2ed5b37032e9f45424b5a3c142668a077a2d3c47b0c959964dad68ef3)
(k 7 11 0x28a32e125ac2c61a125a899424cf470cb4f98624a5ab2de62d448b2e17271414953a368c33cd0b48848b0c5dbcd0b9090b5a9dc265250c53bb0d221e6a395ca3986275e6859de8a0a1859dd6a46d0516a668b582d1c4158ac30cd4c88f6196b0b0b54d8a7986928b1a0d1458ad64e24b515152d09f1bd77413bbccdb3f))))
(br 121
(br 134
(k 6 10 0x5abac4845d9626d9fa2a759dc5c88a9b440ccc505eb2125a915d92558a5c7aa5a908912d521528930819ca422d6322a68367186777592d26c4867675c6456632a9276759de2aa7)
(k 7 10 0x3c492877618ad4654f210979c99a7884e99b5f1b4669869790c04969e30511d788b58a8815345aa4e421dc97243279a8969b49716b1582a7c465961dd861de4a3c456a33211473bbad4e25d150929dd7649493d654762cfe0aa9))
(k 7 12 0x4149919ac30914b932f128e2ad054b9454754b0913a6688d4fcda1446f0de9a98cab4b89719aa507766cd5e32116a529059f83ba4452946cd0f6b59389790c3418c932354e4c90d046ab491539333f8d8ad33612244a293fa8a63274260a23a25e8b0912ea778aa44f8c327e223144998a61ab49f08eb15869dcae1214e3b8618dea79faa61627d3b1294992953b0c61c2e1aeb)))
(br 121
(br 101
(k 7 10 0xee27452ac6570b2124d45b5162a1230910184c85769f0528f73384892984494b13ba64a78580ef0b4c94f4510a468f7334862aa9048848aee425ad34f609d2464a8489ea046d4caed2e48453612b1212c52328487d90aed4b03)
(br 83
(k 6 8 0x17680c842d6d68a8204db155d9294542d4fa193453693b018d8631525a4c94e8da2ec63489de16f9)
(br 77
(k 6 9 0x2ec27e03210811b57703176455528185ac049d09336a66c509d1b6028aa32bb7cd3c6496a213014544064a99be58a28f3f58836c043cc542d4389e62a1b4b516acd80be5272b)
(k 7 9 0xf9173152c42549f849059fa2a2349d7cb144a9925c9862e562212929b461be58b0b1f25a86499a335055abe6022e49908230a02b52a62a4542445b92b2442d017cad53a0938a9b44955223b091e30b4aa94465152dbe58a8f))))
(br 133
(br 89
(br 90
(k 5 7 0x95a7a870779e95a9909ec050a1dc3bc051aa713227a3ba3437a66022655a9d)
(br 83
(k 6 10 0xbb06f46b243e4325397cccc648f140a8c275032120cf420499236e2368815189d2648d3484293a8121c36a668a770f18e8872657633592f5)
(k 7 10 0xf531a047b0955d85092acd80a1c4e8c946866a54a12a50f25105569ea28e562ee1a192f913b05a78a525c952349d929bc334ad15b215d82b51e7b23423546404da8762c248e8da569253e4a89b48e8da56c85761ea6d0f3210812b905209ea2424b3bb2d3a99)))
(br 101
(k 7 11 0x1250eea70f6b5087265ea4fd2b4b94a9520a2947b2c6120c6812354e1e31d244bb4caa4a688714b210a5909b43d4494a277534f6913e8cd5346d0fa4394aa6a46121925da5ca509d3ba448099a929b5322c49d534809b56b03)
(br 83
(k 7 10 0x1132b425dea53e420e6ad15a89c141ccdaf59faa4205055682452f053b86494a912a24baa443b35eb0d27e1b43ea4446922b5334c61233f9e8a9334912d282aec66b25ea10e244df1b12240939274cd08543ad6021225198d93370ce4e4b551c4ceef9)
(br 137
(k 6 9 0x19a6b23cc304ebd67e9507b2f892aecc547aa41769d315ea284379864c8b9314b5439ac1034d6285721d3a8f95be4264f61ed158692a30cb533430d2abb082c95925aa75f277)
(k 7 12 0x80c345a862986772d6020c66130cb564be405d3d94b2526452a9b0917635b0d224056b0302364a61b15f20bb7ca1c6f30d2a08d62b0cce254629326196af95181274d7ca5420af9498446d2f943c9424d92192f962882a4c875d9f4499760da931528762c24499922a2929b4f95da64808536426d81862a026d4a8869b4917cb0c818404c9368b2930b29d7cad51f2b)))))
(br 90
(k 5 7 0x46c7b59a7c9307b4d996b109a9b68e5988f2cc9b1ac4da4df301)
(br 144
(k 6 8 0x4f89b6489f65a7424b3b11ec37cc04425254f925424495f29b4988095a48a3d86c513ba8a8e5065229e4fa65257c826e4b514a65e1dc1b4cd7ca3d86bb)
(br 72
(k 6 9 0x196b1314bb24c58a5280a2665a64545764bd8a80c944bea226ccb5892f4ed0562a03090ad2a2949f28f5d850be60246c82cac3dc4d8ac3)
(k 7 13 0xb31772f166659624ed290fb25628cd20a7d09d388f23ec95769f136930ad5d98ac31054453a16665a7c4ca133b08765cbc47b0ea24bc4d997475884fc950925689b0d8a0715d9629930e521f49924b3b30e023e488b3438a222e4479727aaa488b34c35109b32e8eb109f9298627d3b28f0584b1488c06d26d)))))))
(br 134
(br 121
(k 7 9 0x54b0c22672f516aa51522252230c548c948d22bb7acb4549922d46d3d54b2116a48c9b146909dd72294a10dac94b44094254c65871509b4f9211dc3090a48a7c8ca82a961939283212a4286462a682949dd721bc52a3656a7d6aeb)
(k 7 10 0x17264bd49109cb0deaa92d45099280b343d5054895d2ed05548a13259a1dcad224a55ac9c2e4cd4b94b210ee474ad918775595d334285193b9033985854ab44299a1bc7554cfc568758e8ad5348e9d67e949dd8630c23d8723050ce50a669528dbd53eeb))
(br 84
(k 7 13 0x13e13f3f61c4461c24335124153b9886594647cee2a7589109b3d63693cc5150f582a773f3ad3e11b4491949e6228e2a6313d2b6369d82d92d7aab60b3f61bec2edea939d62ede218a61bae4215d4658a5d856c642863a2355a23b193abad86f50bb7a88d4f4ad4889eb2e3af12a2988f52e4a8a463678c167f0b186479767584d9162a3d4c3263273c478bae162e4c311961bae42f3)
(k 7 13 0x3d4a55d8399b586f306d245865d9923259a3accd788c5192bb0c936b0c9f976648bb78b34eb3b85dd34cd8c9193c48cb0c27e771fd9ac956c2c122c530c5292d48aecb57987acb4eb0f33f93b3cceb428ad224992c4c936c541f4c5a28da7a844aed4a75bc4325769c94593a5a295e230dd69112249d15529d6b57d884b0c2ecb54d8a161bce429f))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [105, 106] [103, 118] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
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
