import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H3`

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

def rootR113 : Nat := 0x20500000000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000001f011001000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val ∈ ([106, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([100, 96, 84] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 90
(br 132
(br 91
(br 129
(br 86
(br 75
(k 5 8 0x7519e8fca4e3050de4147508d1ec9f29388754ed170af0cb86d7c9f2934bdc45cd2e9)
(k 7 14 0x1fc26e3dce9afc547bca494c14f63fd06129829ec731f68367818cfa388d22a667d25392ec545856d5154d898711660a7bca4fe910828ea7b9f85d1d413c5f9d9a62a1e44d7ca6c2e8f23dd0224652204929e4ea80a3c44cfa3dc57cdc94c4cea4543fdee3fdd27504f899ef293484ee2b05408a98af94be47fa52829ec486528297c8992982b3d2293))
(br 142
(k 7 11 0x9b38c54890918389767c844495e47c8fa4acf2bd224fc67abd2645492cfd362448a8cf47e527d19e7da252f0505d1551e3fc7b535361b54d0e657c1d2626c3a8da8311e7d9c44da252eb113633c86cfd0624c67a7e831559f99f013e892a022fcfd1f33d12a3)
(br 134
(k 7 11 0x89a4490c049093b27eaf97c57d06a510665abc406be4fe8e9b7b88f20c9b112931064da5d6210a4fd1a9b0cf2c9474fccf34a0ca694d4fccf2c883349f45d9ae8951ca49c9615567625ccfac83a912e93de9aff)
(br 150
(k 6 10 0x8f2243dd124acb23dd1e7d91774a0c9fa3e2e8f946aec41955949053e5072ab2914982c54ba9107d91f2d695cfccf3da25463a4279ed3f10b57e96a1c5536d7)
(br 166
(k 7 12 0x734ba248f1629b1f6495d23ecf7112e9aaa0c829d220c8fa6d62e5252419121d289112b14db5c4651f44c829766bc95361fe82c950620c3fe4e92a3e9b268495ee25dd29b3a9254491304f4dbdc17d362aa5935cfb41a8e528d0fb8f9153ee868c91549c7dca48c97eda253074650647d43658f9465051226bb9e2622a5e5194b8bb35c9f051173fd2ee9126b117617c7b6ba8e6e7d)
(k 7 10 0x45e2b3902ee2aa3cdc1c59f2b82850e0b3304f4d92e58947378bd149b8fb7b9624dd4650c67d1d3f4de0b290754068a404f90eaff19f0b9281c62e45e6e95d148594335e0b251ee4fca3b3cd78288326e8951ca6da8d))))))
(br 123
(br 93
(k 7 9 0x49c4194f3b0e245cf29b0ad489454dc7c538fa48ca6c55361f52da2a141bc3d906ad2528ba5d222869ddc41d55a96d1536cb09b526468b92945e9e4a53b05f9dc8c4b9372d9f8a324e2fa5c8ba6e3e29c4c6769b25dfe69)
(br 165
(k 7 10 0x24b0523e92cec8fca448cea3e489318af9487f95f2341d543593641d1c4ed05a88b8cec8fc162a11e4dc543fd2334a5cea2bc578ec418db3f0fa1bd221f47f348973893e52ad1f62531329425ce2408f2af3592323f7114a8a9f3454da7c9187d82a52106cb7f8ff1d5054a55f2b)
(br 75
(k 7 11 0xad24aff08d9682b6d73f45e864051f50c56a028d91a6c2444884f454d2ada488311a9112734ab49f928ad3f44561ae780cec234b624c5b2da7d2be0a17d274ecaf96cac54c42cad1e4ed273f85f4f848d263efb22e20a94ccd3b45c1f60a8ba772bb493b9387d2b4914b6a6cb)
(k 7 11 0x1467d25aa9891106a5469473b20a47d1373955406469b27e8baa6cb1f21f60a16e472b23e2949f13e9b91bec12349ab4b622e5b9580da935694ae76584ee7ee70d3234d8a326c31a568f1fdf7270fa26d3b3ed3e436023ec57c1416d2220d5f2d9588f0b62467534a4c5792624c9db9cf639d9613d0545c4984f3dcecb6910ba3c9714a4e23a91734a6d5b15))))
(br 81
(k 7 14 0x27f0520b1b13efb12b7c82166e52d014dcd74494f3f8d857aae7d0a5418af214fb3f85b3c8590b33e0215667cac96aedf24a42ecd7af9fdf7271019d90a07326eaa86be65b17115408fb2ecd74286ba35361ec674a4b12525897ca69fa4d1f28ec549ba0b133e826e6e671fa17c8a26c731a45fa685f9baec9b9fad744c7c8aa7e8f88aa267d4f93f44c4de2b1b6b8d727df6295154fe02e7)
(br 93
(k 7 10 0x3e5174154d3f43ed053e51a49dfa770b18b8e9838790fb052c44c642589d2697fcec8b83b93ee98392720ad77dcb474863414fe47874874ab4d2915583a4ee9103fbfe6e899f53e1222b47d2fc14b107d8287d7fba52e41482a26f922682c542c66e92bfc495fe82ba5371f1f27f8e923c2e917899d291538911a5053a52e11f2345c7c9d31f27e5364e49d3f9d891ba6a647431d4d27a5bfd36cb)
(br 87
(br 116
(k 5 9 0x2ad3b10710665a961a2727d2469a5687d26d2b4bbfc24cda12d6b95a792462a47d2f05)
(br 130
(k 6 9 0x1f51b0fa9715a44cfa9135c244ee678cf4b8ad19e3ba45f272c7c1f67e8d86bc5626e71378ea7622aad27f1d13f4bb953623d9628aaca5c65d2e56ff)
(k 7 11 0x9f9b50723a56c5449b3c1365a33d5a2ae1af92461e491a89373a94d25c4992ecf15a4b9d5fe15707126cf0ea3ea5e0321139123279192333c24d9ead09167bf49faae2ad3b73c36020ab4a61a4a55a51cad26c9f25291a6d2c9487d2b62b377cc4c6786bc8e1a49c978e84f93626e4f231270733c428ea977e8528da26c831c52e25dfb3b1314d89fa6d2e7529695b3dfeb1)))
(br 75
(k 7 12 0x1969d9364ecfb010809f5264dbfc39e026b0fa7d92d32e2e4dc679cacb1967315a72a6c928e215b4949482918f856cfc9fa348fc6ca4bedce3949f45c39cf69d9373f08949cadff0510d3ed060ff34a0c7112733e3649e56893987fa0d4a0fd72bfd2d0ea1a5cb1f10d3aa02e74dac48384fc1e4613e32e5616c389ecab26e7f1f829494dd2d32e2e29a9ba4b1f0e292b9dfee9)
(br 63
(k 7 13 0x39c7d883a2f3b2d9ce65a440e941c5cff20e7fb9e7641d96a70e99ca2a41c73ce4899d282c5522ab11774a941ed0a739057da7c3e53e40453d2e4226ef939e260e62062a931226ba9c7c8911f4d78aa7e0b1b0e9a59133a5960cf65a4473a3c809018990b4edd293568e952848c843e52280c4d5727)
(k 7 12 0x931aea70cb8b8cb214e79f9293e442a2b058fa6c3e63e1498ac15ce9f1ae32cde29307292d74f827df3058f841522a7082cfd5a936793f22a9f73865a2480ac4ad07d2f91244ce956a4c96a9a3f662868856b8fd32c34a4c52d9e91908d724c8f5883aa448974a9c4351321a8ec86464352144e7e48dfa1a5f252c749623d1ca8e95a692969da63197fa6e4e73))))))))
(br 103
(br 81
(br 126
(k 7 11 0x2bc8fd2c8791fa59cc106812247d9c85742cdc9c837abc69428349268910b9f88587a04e6a721e578818f91347d1b27e8dbcd0ad70cb3e9ae4f8cb35e1e1ae3ecdc4490540b2e3e970d74489aa3b3723a43d379ac04fa2c46951c406168123a2247d79a4eda03e9652640c0449a24ca1bc449a442ce66ba054f27)
(br 70
(k 7 11 0x47c19ce73ec4c53bac4d5ce79b5c3ae8e3ad018b9ae42cd7a58d708989bcc9d8814961701739cc4dce729de60b32975873c3602405ae8511e3ea021d6ad29cd21cceb26ad744a5c4a55a07d35d0daba4ae78089ba9a7d07d49c6444d1916737a68b3969a439d2da38e79ab5de727117418b339c5956894a5d177290b24a85b9e024142eca5af03)
(br 63
(k 6 9 0xad1f48f35c49e528e890a6ee78b8ad85c042b457c2d139ba2e15e49ab64ef90b31f66e236856b925405131af37738d711ea508b3e91e9393bcc4662e739ae102ad35e4f03)
(k 7 10 0x8f35c7d0faab11e47512a509d9a84ee02e7868f396a0475834cb5e64749d8189d4048f840d349d8bbac3ea5a0fb2749bcc8f1907d23d6226e7b10a26f1d3e976b22147d1ec3eaae6a23c3995e9d1312bc6996a14818859ba4e739f4de15a690839695a29d3a730833695a2cca720d3aaf22e272cb338cb40d274dc8e405ce7d40873a2c8508e7d2244548e8ba0c9390173a3d4b0b))))
(br 88
(br 75
(k 7 12 0x10d081215aefb057a0c41cde5aeb0fb4e93b0ab87abce7869c40e4da3a8830d71cd065b06741abc7740835e92a71d66b8ff3cc8e83348f335d1d27e5347f9e7599da6b0d23e6b94d4d5f69d38c644b50d3986b2adae434ff3cd4e2aca50b67347c9c47c409dce60eb41cb51f4ec1de768fbfcd22af0f46c8da9c7fa0d5efd)
(br 79
(k 6 10 0x10f1578693727eab90719e96713eabc1dce739bec35c6b9c50aeb08e90f7d9ccee474eb57c64236733b8b89cceb4287d20c8fa47392155efd)
(k 7 11 0x809f50b0fa1fe733b8ff1964acce839f440dd6d741a7435d0649d033eaac1fe7393a06758eb22e4b617032021cde727528938b703206eb55a3c0d796c2c27bf5d63f456dfb310fd49e76969cf0d2369392d85b5ce60ea4091234bf410a4064f23ab838c3d2365a5a73c3516296cb1fe9fa4e8b19642bad1ea7)))
(br 130
(br 126
(k 7 9 0x44d0f21ed711f3e9226ba7c87916a71471dc8db5d3e4b443d1331539cc1f44d236d74f89890f46dae4d53a148d9f68f865a931f9986b89b1f9692317265c7c358f6ab9970f9888dabcff35c6b93e6e97)
(k 7 11 0xad8bcc4879ff250933e89724d5b3704f6b90a23e2376d739269f3996d0fb47ce2733fc8fa92d74b8e72364587735c7da36e739a7ca72362371f3991f48d2b6b91f2632b7fa5ebe8d26e8e89f26e9306981a3a4de9a973e8ff35c7312b3cdfe47dae9712f0346c644dce735d5e43caf2b30355852dae8b27e732bd4f0b))
(br 137
(br 73
(k 5 8 0x1cceb1cf0307f7390746d5e75cd519296579d6fd13580a0639e361cc949fd9659de727)
(k 7 13 0x49d970b3f43b832e4e8390f3b9ce6ba04e651d0735d069d0fe3ac83997272729390f27bf52215ef922aeb1cf034e8671fd2720e435cf0346aac1ce73798f607340bf59611aeb0ea4e912fd98a1a3ad1b3cc7b6ba9c8f9ce428a2b9c879cf1b398a4c6c7e8f68511b9ab9cfe25a464fda49dc7e9ae85758831ac63131558d67f1d7190ab91bf55e9f))
(br 144
(br 126
(k 6 11 0x8da0e6b9fe7f0d635c9e8b11b53a144188da9e4623e47a4c839ae9f0ba4c4d78da9e967312624c4dd233aa2d4e22d572713a498556467542891a449393abc6ba3e2e5fe49c9dc6cd697)
(k 7 12 0x5ca5c9d9cc499231d0f293c341229724d9624d5ead10b4889f6b846a16a74282766b4d5ce9f2364d61ea739845a9c1fd5a93938d725651e36878ad32d3b4ae4e6b4bbcc49ccb4e94e07f56c9d2642d272448b0b320cadaba4d5e244b91a52eff0914792d8584ebfe3303))
(k 7 11 0x49c810d71cd3ab312d9392d8588319632cee41a053aaf0eb3b9064794932c8f3981f98c7f3e91b41c41a7473a0f2d2361fe0f1d57a4c8788b6b8f95793711e3bc7dd641ce78187ed5ccb06b2ce6b072028f93aac91a6a47cafa390f17238c7cee1171b3cc7cabe6e12d4d51a388aa732be0e4740fe39c55f641d2380cd5ce15f1d07175c8dae9f))))))
(br 87
(br 85
(br 147
(k 6 9 0x14ae726a48c3ecd53a41c83c848a94aa320eb18e85b12e1236191c844b94a919c61b0120e4b9011d49d126489171311e4592eb191bf448e261f656f9)
(k 7 13 0x10b3e47c9fa3bc8c4fc144547d4d83eae5261f53e22a81d4c9887d82ae5233703ba6dd60ce3bbae9623e0747071a1a322c5fa9713a274ee48d0b4dc1622b7ed1e721dc1d60afd162749c52f0f246137294d52313a47c2dd613b230a39f562eb9c885c4ce94162a4149ac3d234bb5c2c44ea3b0128f033a4e240cfe2c5fb07097879350e98a9fe0e2951585890891948a526c529c63b4322a52c2e06e7))
(br 73
(br 130
(k 6 10 0xb38594b40d363e5fb4709ba3a3a56cdc2e51b7ea5c26d4e4dca7598fd4bbfc207474d91f48c50d2f2b7ebdc8e8be1b489a6f152cd36206ad4744955a8eace16e7)
(br 49
(k 7 11 0x29681cdc9712ee50ce4bae481880ac4e98d8a71f23f1f25999d1b23e1644cf922629c8f58c06472708e338abacc9790823e4e53a9493acceb1229774bfc49d2d137958fdaabe6763ac8093595d2dfe286535147ecac4e9fb0191bdc8987bca49b918e915a2ce035750c2f8b180a3e4e23cb385a36e7)
(br 58
(k 6 10 0x15549459c9c73a4e39d670d12739d671d1078190349c59c2dce2064754d93acc977f893acc977ec8448c91a8ef993919246fd83881a6d0b73c4c459034d898c8dfaf7)
(k 7 12 0x1fe7b9f43e8ff42d23269133a4f78a87f13744e4e7d4e9643ea16b1246589231f30b939fe7ba0444ce9838731f4797f811ee9a687356bfc1f54a59c9e1624f070a7589eeeb2cc1a5ee58a5dfa3a436ac4791133a4fe7ec1c8a9237ebdc434fd0fa409073c9631d8087d205ca1039b9f48156c9c7f3b05296701938b373881c9c81b9cf74d8ff29))))
(br 79
(br 77
(k 6 8 0x1574dc759f3470fd464cf232a68d858bae46d70851d61f48528d0e46f723635c42bde46e70ba2ba0a4dd23288589d4a39448ac16861d451414ceff)
(br 126
(k 6 10 0x48d0f3fd0720ad725648e36246f741cd74587b9fe6ba0dd628c9b9af0559a1448ceb58a27390d63ac8b2466b7b93b46c4d828711dd6297)
(br 140
(k 5 7 0x52e0eeb20e75c8d050b3758c6a694d0e30d9d855d16972ce0aff)
(k 7 12 0xe735d167d2628d87d1dd628511b3e95a7914b838ff3de568d89da463dcd731a0dd625c510fab14584ee8b07202e722a4bbdc7388325e46d7358793a47f92e2b8eb0521e1dd0735e46738b13a52e731220eba9a76919f52e6b1fe54cff838f79192375883a1f531ef23162ff4ba2e86710a541dce41d391ee838f7415ff15458a58d8ff06ba58a38abdc9b81aca335a5c1c5c9464550735b9e767f))))
(br 115
(k 7 11 0x9693b351471d1464ea270b03fa74d62b459a2b0151cec938b344e167516621691a6a9d8988f7b98c8aa8624ab32631585c144e83aa9d164b887a028b21e9388693b019198d0b47848cff869d4919f536b10e92596653412e0248cecd623a5106b809233b3f88f1463f90a458e94794616a5)
(br 127
(k 7 11 0xfe8f0ee41a743f5061d493a468ad351622a4bcd44bbf54d15b9a9969d31bdc659222cd15479193f52f051064d49aa754d3189a98c419234d0a69c49131a75d2a50ee418274fd9da0a4b4792e12e751fb054585123b0523a369d64750d4b9d536b1)
(k 7 11 0x25c8b09758bac4acd645bdc25e1e3adae46cf993845d0dee6313a22dee25e0a1069d25d62fd0868fb01938a9badae35dee9b063488b31dc4064e634e835cc6910fe3b863939ae9d8982b5f327053a7696515189143cd782893a6ca735c5389d29c93a6cde6d23e28c9b9b94e2069b6bbad620ee631d257063589d30f1f24760274c9d4b0b))))))
(br 107
(br 115
(br 81
(k 6 8 0x1133526aab22e475e681044d6444cd4f64751712e2267ef31159bc15027f2061748bcd67e8f9629b1254a6b227c8fa391724b0540827d2c2ac9f272cc879ec2ae4e8da5e6a8d)
(br 77
(k 6 8 0x929d4ab24e4b94d81c844b83dcfc9f8d93f4dc7f9374fcf72581c1454e3e9f93f2349f8da4e25a7109dac93f7fc9606e90e64481bd127393847a260623e868ff36a252eb1)
(k 7 11 0x1212161e72546ba424e0d67192ba51a9707385a362369fa748d4141fd0b2361e8dba4f617442e0a8111b74a268d45a9c0e92c4e2859a874c1d1a20f1b115999ac416a23a66a7b3f88d22646dd33545933135234d74b3ec4683d90305a18e99ac6d2e9f1354690b10f899d33521e55cf32791f274588d1632716274cd52eab)))
(br 129
(k 7 9 0x37a7474acc2bf3f468fea311e1d6b11373f89e7b37a6c3a4de3ac9b9ed471d6588eb2be9b9fca7939a3a6e4f3d9bd370b2323a56650c2347b829d258c652e20b2512eb109fc164a53456a0aa69fc979b9ed36ff)
(br 143
(k 7 13 0x2cc8c8afbdce9468a183b9c6bef73a5053d82c6a63d8c624a95c151abb7fa5c235d6a31d646c749623a4b137bae160aca925964a7b748e558bac4fcf6f79185d9ef371ef257fa6c3fcfe519053fd237b88d87b40c14235ef233fd2e233170f62e6321c4e54d844ce91f9cc8525d1b2375a7c5d87d51ca98713b85b46c8d2e1761bd2f057e9171138b9bc4b94b3bd1c4d92e5c89746913292e93bc8dd6ab)
(br 150
(br 79
(k 5 6 0x8b929919cc91c5423646970eb8ba4648e2a3cc631c56285)
(br 85
(k 7 10 0x115112bb25d27058bce4e3ae2e8f0719a838cd5e623c7b8b84d8bb46bac38a5e473f1160e3470e3234b84592e713f48d2f81ed4ebb08d91a5e1e49c3f522bb11297379a424274aecb14787ea2491a74829d28d9f85189e5d9234ba244ba761e77)
(k 7 12 0x25225ebeeb0bbafbdc26ca374c5c599d70b127748857b9235384f25213d133f5186f1fca35983ee7f2308b49dd27b9bd2ef31274b94e4d8a728c75a6e2e8582251e9b12744a8c9779ac43dd4e5d8f7414e92c52e2743dce2979a89710f4fd5f7baed1a22a42bdc94abeeb4d853bae16046ba4b153847ba5364648d21f3551bae2e0fe0fe859fa8c4adee4d5239fa5de67b)))
(br 66
(k 7 9 0x8b9e69a8919360b6d246859e646d3495a268d882a9e1629c4fcf6a32cc971029f79bf44d8a78584b9373f1027f7989189a3dcf69b7f91346c9abcca5a664566eff2367591b3ace2435361cceb46c8d3f57)
(k 7 9 0x23cb327e57cde970979f95f37a6c4dc2c246b13a4eb4d947171764b875c8d170891c6da8ac9d1e28f074147591b1708f25ce23ad3646c8e7eab11b8e8eb8b84ebac4091a275d6731020ea2aa744d388e946a5e469f))))))
(br 83
(br 115
(br 77
(k 6 7 0x32c7fa5c5887f25dd227ca19d33f82c6c9f8dea324605f4fcc50a14337c5d234b83aab43da7e2af7)
(br 133
(k 5 6 0x414e90e93fc6c428f339a8c80a62a7874a2dfe48d3f4c4e70f)
(k 7 14 0xaba7a767fa5c87a36731161ee74a94b94b90105145a369f1d2f33984493a7331cd4436b23dd054084362ee95287498d057f95914d74a947ba3affa185191b2753e28d02732e47b8f374a966a7f0a39d869459053a4a38d874c1c414f33fa7f1b3dc94c3c2529ac3d2345d3c51cec9894a08b79a966b13074c1d16ffa58829ee51cec829ee7497c74bfd2e8d)))
(br 127
(br 101
(k 6 10 0x2ec93137409434c61f05098c34fd428815d9378a836a4ca593bdc1d61a4eba49c8e61cc79a2e4e2047126e1a16c75a14939cc79a2dfab1)
(k 7 10 0xf70a6bde4e50d2b257053a52e8d242485059584b9d72b8cbf43997611a465fa56a5c56931465fabb828850932b4e72708d9189f4e632eb13ebb748eb1360ee831d632970ee1cdd61dd2efd5887e91a85454bb06d2d88d3f50a8f12725c31aecd221b4d42bcc4ba4e8ad0def3b))
(br 135
(k 7 11 0x3cc75a7c7b2463ac7b8b93579c348593579bf48ba1622de65188b2ae4e15a7b22eeb16274aad2e45c74aacf35d87b2468baecab20b0b246559198ba16eb3b894929414e32308d1631975c5c204b175c2c7e91a458409cd7685bcd0b2d0759c4fd49e4626b0748c9aa4ea57983a46f9f8fd988e9529ce162aca51e6829d2730e98cbae2ecb)
(br 123
(k 7 12 0x297574b50511a4d8be47907454bb08d3f66e82a153f3b143469363d9553a4369273ac9ba4d0c75a025dd7cde1bc850b675a4d1e454a4aec930a53ad1a41536854fc8c15a4f9135dd7c37c9c1767186a57359684b9d67b28647aec378854fa6e47170378fe9b22e4e4b86f5da764347f123b683d964b9aaa1a8d3f44fa6d0a2564b913a5a34fd1172724e9b4992d24c37a6ca592e93a9596f3)
(br 139
(k 7 12 0xa32c4b314682be4eb1d6e9232829d22ae7e1fceb246bb4f93f1fcd33b28aaa9053a6da13175c4c759e6a32c505a6875ac474963232473b86a145d8811bd461272ed0d2ccd2a321a47ac5e60fe8c9ecab26d27748869bc9f0f62348137a8c4090a479064fac44688d9aa32e975cb4989d23a4ab9f8a79371b1d33f10d588e5245d2eb378911d2a53ad1ecb)
(k 6 8 0x127472ac2adfb2311e4fbcc3f88d1fcfd4fc4c25d27799fa1271d75ac427e36939764cc34aeca6a5a9ac9de6e9))))))
(br 115
(br 101
(br 75
(k 6 10 0x244812ac435ee748f32ad05276f704f79ba6863dce9939c447d2641502564499cd3ba18e93dcf39a879a4e4e7f1ee558f73cd4a9b)
(k 7 9 0x18c24e8abdd5a7f0aca4498a4cfeab085a961e378ab12715224fea30857b858c9cf77f89fa8d1b0ad8abdcde1d46d23a9491d82c5490a26ab1ecfe9b08bc05462ac39a8ca587898cd4912948ba6dee0f2408a344a4cb88989f6b6b12ac809e6475463cdd2404f37ba964e8f))
(br 85
(k 7 11 0xee4d4cf0f14a47535839fc1fd722027f5293c23d4642e1e14a5ca8c2fba5133fce4858e941489cccfe202529fd4715101518a587858a2c4054aa34793122a44ca344cd435947590f351a94ff2709e11d83d0c9fd6483a4c80a3aa53f87128f0126ca3a2a83a4474a951f0311a47d3629b2193858c9cb9101519d27d9a91f0ff2749879ba54a97)
(k 7 11 0x9b3a9e66f1e68f27c4043c9ece64d93e27c3cd1ab91e6694b83aa028f10b3abfe072113e2767fd0d2e1fe9708f56c0d370512e43c43cf69d27ce621e93bcd4a1d4f31e6970ea5682f91f2579c9ca395b034dba47988f5286f09d3791e810de47a96160e61ce028f127799174a527809bc23f4b35a7d1a10152a3c404f39fa4e2b501819bd36a3)))
(br 79
(br 93
(br 66
(k 6 10 0x1c5193f448cee7f88d1d6599c62e51cff2047f2360e7311a7ea443fa323fd057e87fd2d230717b8f77fd347bbf6767d105919377f91f22b3717d310ee524ce2fd1dee9b)
(k 7 11 0x2b2a3a2e57d079187ecdcb97f9f43ae2e9da465247b8ceb9958a699d077fa34a3a4613a46c8dee1229d1228d8b84dc8c1ce8e48e262752975c3c4a68e91c1c465d7179685d2053527f231f23f626589d30712e13a7126c8d3f646f79d87e9f48d22e949f2910fe469743d905a983891af72c676811ee24536469fa8cc8e3e77))
(k 6 11 0x9723705236e912d4dcfe8ca8c74bac75873908389cceb74c1c8287dc14e94b9d6ff1d64a50548e3e0fb3ae5a710e675a34fd1d43994a7f9fd0b0f146275d63ad2eab))
(br 75
(br 127
(k 7 11 0x13b24c79a6cb913b09af3468ea6915a4ce764988e9ca56d0e07050ea466061e6569a526e9125468469a60a1ec34a35ee588f70632e5258294518dee8d24a3dce25c9ec4dac63e1ec4951b0508d829d258c6606bb)
(br 123
(k 7 10 0x2875f1371f12d4d847a3e34a6d1b4907d0fb4512d389fa69759ec4b48fbace22871f3193549cb5a869b37c5c1033f9d93b49c15f388d24f1bd1a9b96bcc244fe4d49b1434d9be2e45d2b12b7e8ff3b22e9b07f49c9de6cb)
(k 7 9 0x658df172529317665bcc9394f49d22ab156b10f35d9234d44697ceb55ba4829d23a5d6598465d72d8b92d799231125f15a711d6770b18ea0a3f4eb91c7d563a5050e23a4f7171d2ab0e62e55693a0a4b491b952774bcd970f)))
(br 71
(k 7 12 0x429272743d0310f3b89b294939393c428eb49851cde752b606e9092a6e070510a45d2781aec58a0a3ad0314b0f3b881ba50523a2ed364eac62e079224e69313aa50be4488b9e71d52ac64ecb07b24e42748f31fe274f7213a4b15d901206913ac80923211d6b117681ba557071d64ecf6569362343b9c49b8b885799037f880d2c4e94a4dc5c4d5274e9054d92752bcc959318f86d93a1e82bfd96f7)
(k 5 7 0x414a33cc939058a87c8daada592715a82c5447d2736d2dfe49de693))))))))))
(br 126
(br 92
(br 85
(br 60
(k 7 10 0x9393b8393e41c8913f151caeb3bbbc28a4e127459462a1231f7589383abc49893819014555e12303126af9d86721e57a067d47e261dc9ca2a6775819701aca464ecf0c29c8de1c48da3875a4e63122448ac93a36b2d7)
(br 70
(k 7 11 0x1af1f19f2726a91c3c938bb6b90f3382ecd73b96c939fc75a4e672ecbc27d2e5d8899890f1771f6bc142ed3e13c9124e67678895385b19c8b08b1de5ebb6bc4c49e0e49d031e6977794b25d0349d9f21)
(k 7 11 0x25c930af4997423e87d44e520a90abd2e6b12e49c7723a977795e22aaf47daea30cf25e87a9cd789872a3a25daf490fe458d74b8a75dcc60a0eeef0ee97a1e8fb5d46890af24c4182857d1c50d2f579966f02bccf29e631332a4c9e12eef20619e4ecf28e4ba4eaf06f57b5cd635c91a5e3fb3c75a4c49d9ecb13f4b59f030cf908eb27281a4ecf9eabcba91)))
(br 79
(br 87
(k 7 13 0x90cdc33d058da569d86b919cc459d6248a33920a485ee13d4c5358da465135a5c2468b28c54678d7398eb116cf9c86ba2e2a790cf9ba724b8cf4ed0f0d7234162a9123a1ae5e1ae465449187f15a68731ac9ba8c6ba0e455ee3f9d9232cc8da5c9d898cbd1935e57158291944c8dc1444d1f9c88b1ae6b8acbd9e81)
(br 73
(k 6 10 0x46ceb11a4c502f712e20f2f75acc9f87922c2ca6a7f246afa8e5385d1e60e730d6978d92344ca3cbdd6cf)
(k 7 11 0x20a534b3484d7359467b9f43f8ce0e26b4b8d73989719c524cef75da3497840a8c4565e7fa46f7a686bd2d1b0d65182fcbd237b85189aeebe52c25d2f6bc6c8f95348deebb8294b0fe48ce635d2f1b25e91bad9e19e8a9fca323291bacbb23e35d1f8da5c598cf3f92e519775f1318d9318f8bb918979083f8e2818abde7677)))
(br 73
(br 103
(k 6 9 0x2153112f42acc989ccbb1b3ac1a64621432a4446de6699091d23b4f3fe0a97081a0f3b226eb4188a9e63a26e7fa4682cf491a0b15489210858da072f44e02af)
(br 87
(k 7 10 0x1f48aa0412e6b2cd0a4dd193e8eb2ccf21ac59c04899ee2c9f4898d6405157ba04791fcec93927919fe47c91c9cff90a262cc4e5d659cdca71672797875a2b2f2567293d48603237b98c2ce5645459cf5022ccf20979eb94fa4f43ec552305)
(k 6 9 0x146ef0e5828f3415de277053cdee414ff59a5c89a764fe0a22ceb7f9210ebafa77131e6a327f057793b4bc909018ad0c1cb1b4ae5e4ac40b9427a0d159dcc5eea7)))
(br 70
(k 7 9 0x20a7b8f74ecd779834aec0d2bb90c1448576f77f92748c809e72129e7f887a3f316bc159e971053d85f2cc879ede62373d4859e1af0b11b6bb3c26bce92243511214bcfc3f9de67c6c44e62909e6f79d8aa97687c8c6ba1f0b21e415136bb3e5aa7)
(k 7 11 0x3fd2322b0512f80a2a2466b20a9199c5d9eb3c7999e33cee5791233cf31e6f745a9c35de62cc8b2ec5dcc5fe3fd3123298b5d9e3fcf37ba5c15e6e43d019394e04f6bcec35d2f1f79a8c23e42cfd461fe3fd9f2121e7f840e8f4f2068fbfd9e27e8db3daf0528d2e1ff3343c5d28d4e7b)))))
(br 124
(br 137
(br 87
(k 7 10 0x4d53116e4dcbc4bd37372ac9890326697c5527a0a449aa4e2689f4e886d0499a4e49edaa6c6493cc4eb4716e3dcb728d0619c8abdc5362ab73e94e28e932dcab93cacb69421dd27156b73e8811d61a56cab4543b90b2ae4e750abab8ab93a76461022ecc51f28418d265b86f47d5616e9127d9e7d262b689f2accf3e9d66f39)
(k 7 10 0x3cc3bbbc41d569f1073e89155849de6339f5461460ff3741e367d0eeeb4fb3c3993e29a41a8495906a306145636535ee9f3e8bd27c81ce444aed361569c9845ea0a1eebd415361fcbb55a244de3e9c90da0c5522b72329c889398898688228ecf0cf3a912465234e9cc51d3944a6e62465352929aa850d0ce45927958ff5dcc4d24e449e72a106f0de67db4ea1564f4493b310f7a0c3522a7))
(br 127
(k 6 9 0x8b274af14e579d45d8bb5388322b3757cec47d27988918a8af8caf45b87522b3723213f0d4de2a83578cf17a4d93eb7a59e4a089f1228faee2af7)
(br 117
(k 6 8 0x2ac49d1f5593ecf1378f89f2adde27c8367a8c2466e11f3cc55de2325f232ef0ef3720d9f2f1235384ba4d5e4b491a5f314f8af15f471069da7e1a4bc47d77232464ad4397a7e2af7)
(k 7 10 0xef156cf2dc77883a2d4f2f12e2469da4cf35385f29d6ef70bb8d8a38f89148d191471b7785d89f9dc6d237b855bbc5dadc454bb5b9e6f793a6c9b89f8f90726f1f14e9bc565e47c49d1d2b20e8fa7e0a47d0d16d1f657152368fa1a0fb378aa7dee2c70742d1b0cf4093aa30eb0504fa0491a893a236b6abb233abde62119a39d44ea2a53a442ae56a321a10da3a4cb7488b795bde4eaf))))
(br 140
(br 127
(br 88
(k 7 10 0x32c9b1970f12765a2c48d1e4faec29e1e23ab7819767b0cb4588b106cb5797707025c9d964f95e08f9f916cb2bd4e2ecaf27c2bd064fa9e76eb0aa2dce64d875579654ec41adc82a76af2ecd29705e9972752d1613940d06af4e8730e2af0ee419a52ecf)
(br 60
(k 6 10 0x83819f4eb19e758eb47b2c3dadc285aeb30bd459d69f0b3938b70f6d78189f75a6c13f3d7584993f37598aca0c41a4d9eaf)
(br 130
(k 6 10 0x1af570aa35c9b4acce458d71af3b9fa5c5b966474d74d92b22c83116d74bc0c1f53e1ae694d9031844194e694baec678cf3aa3a26d3e25e56af)
(k 7 11 0x1f42bcfa27c57a5eb2710833bcfaa11ae276762b2b32ecea2cde66787533d5e590d74d8f335cbb4b9a45393a4d867964679a5162cccf818b32f416506cf5789b136538bd59a2c4593616c8b8384f9c45ea569da9d66af08308541ced5eeb9797435d7a6587b142cb22a8b27e1e2dccf8187b29c5ba6c9f5d84569b0733d5f13))))
(br 107
(br 121
(k 6 8 0x11b49cde40a5c8da3e4bd1f49d021472f47c22d7b27acacc1cc49cd28b539592053e1a546116379a434a052ecf)
(br 151
(k 7 11 0x1071425ec548a966a31669c8818aabc31845974ea14b419d5020c23aa16b2eb1364694b4588b37907a38b33aeb2ab03bd2d1a0d34b45834a8c1a69693a2e8e117271462d8d64191e12d174bac845a9c9f13e4eabc2765957a3ea340b3c28d0a28c408a126cd2438a8832acbb8388fa8d9eb7)
(k 7 9 0xeb2dc47dd6ab13a47d074fb3c1d679558591a481a8e5b9e59ea30794596e0f73f41ceb4f881ab29d67c4c458972be7644d1b47eb228c8d9ed0720e7da3697a39131479fc1c4692f1f5589fc4c9bc6c28d1a4bc7c4bc0d9e12b988a32ae7e5f236819378f91b137039f9ec2ae7f0720647b3d6f05)))
(br 117
(k 7 9 0x28c53ac483a7c2c60e40d1f778ef47c79ac841dde7949aac47c47c9d3a24e8f3c87d44c47e6e7949b3c24c41861729ddde0ab3e8bb2ac1d3e41c9b93f4560e932ad5e1564f9dc3ba4f5926e9394920d373ba4d9f2f1594dccb5789727c58b2c58a9c2bc973ea3e1e51eab778b2a4caf12e6b19657c4c23d5649d374988f95eab9dd3e7915e32d1e4f92e23c8153ac59f23)
(br 87
(br 145
(k 7 14 0x9f24c972b31f26e4856e12b394d240adc9f236934bbbd0705912e429a6429784599672a56811ca959a60a484b4d1d2b4e563310f2979054e458a5e7f1d20e2dccf9fc4c778cf3c880c6cab978a39d4aaacae540642075396625f33e261362433b2f5261e47519d565f27655a5c4bb3d6327)
(br 142
(k 6 9 0x9d2c45b83ed6c93ced262c50355c1c49acc58a5c4592e165264e840d167d5889d22c938b381a4cf2cf)
(k 7 10 0x1372dc2dc9f8ac6c8ac1c126592564ae1e811a62a41c9b92613f1b5b97c53acd0b3114d42a0e2044daac930d650936b78a99f131265589da369311e3e916ab2f9660a72ca4c53a2d9f271ca214b69d68e8f8b751d1f9590720e4b9d447d2625d6f2b1262052ee50b75663e25dde1d60e9f9d81e56f1513e72c1c4fb3e2705)))
(k 7 9 0x41c474be53541839dc83a7c1ed46508a346c42aed3eb72061e71b13f5ba4ea31398ec0d26cf09fc8c91a3b1f08d2622ecd28522a792fcbd6e48cb72465591d10b315b97c1966f2ae463951d5ba5dde9b)))))
(br 156
(br 60
(br 107
(k 7 12 0x454eb0a31224eabd0244cfb4fb3c44d1f1d66fb5837c4d1fa391347eb2ab19e33d46b7156b5855bae8e408cf5b822d6647dd6ab15ecfacc2c44ed6a391347eb2f309d599364553eff1153accf7d8a10cabd0b78aabe6e0cf3d9565ba8c9d22a75a7e271d)
(br 91
(k 6 9 0x23ecf26c8192f48ccf48923146cf3ec4c2acca33cfb1d0a08f6a122a9b81bfc26e2626c9f2891d0fa518a83e9069121a16cfa35a4d9eaf)
(br 87
(k 7 9 0x97a167fc3c26dff3724e4f91f227275589b1369f2268e880a3e4eab28c8c4de3a48c85a4697a4e4e0573a97b377facc48c91bfd2fab91347c85c8e8e3fd0b2170317b2f2ae6eeb21a9b9471272707f4bc8e2bcdcfa127274dd662049d9d69f12f44d1f40a44eecf)
(k 6 9 0x9b8939fc93c0d96ff1157f91323a91c9c47d2323e9bc74eeeb55bbc19ca35593e49d261571309332d5727488b324dfe26ea325e9f09a2d9261f4419551d3baadd6cf))))
(br 68
(k 7 11 0x3accf2dc55b5c122ab678ab1264c5372f33d4e07d81c75335b83cd2f378bd40a9c378eeab6b855b5c4dadcd7131336788ecdd6e4d8ab0938e88185b3dd623ef32062b31d799ec8f8eeab07740e3ab76ba8c6796e11d81adc2de2640e3aef4d8ef0a7858551f63acf758858bb32e1e4c533899678ed6c53cbc4792e1cd6e67c0dfeb1)
(br 44
(br 87
(br 103
(k 7 12 0x15541a744bcff48d4e8b24c8994614f0b25f0f48d1f13b13ac84e9470b48c53cbc4ec4e6281126454ad94f3d98a14588b16593e44d261d69da7c6f2dc931d72f42d467d10620e422dc75a4ccb89897a170132cd691)
(k 7 12 0x12f21e9d92643c939788127b0f85889c3c22c9b28cddff1513e40d0f9790f1473785887a9c17a5d97cddfeb32264de5e25e58cde162c5feeb10b9394d32d3b9082f9f5621bc932de264ec55dfe3792649d6f130fa43cbeb1ad84594416c9b22e2644cd658d34859362d91629d0144e4e75127358854daf41de269bbae5f23))
(k 7 12 0x2dc40d264f927197372dd46cf0f35396e14f2714f1367a444bd6e1172377a6c22d4e48d155d9661fc8b2ed0333c6593e5b99e4f908b710f2f8f6a733e2643c43d039f9ec5b88b4d845b2cfb2314ecf58bfc588b17783abfd4e11397a7c4dcfaa3113ada9d9eeb1d65d91608b4fd2c79cde4213e9d358378a12f5023da9c459d69f8988f9139da7cb711f3e90a40b3c4091d3dbcd46d7))
(br 88
(k 6 8 0x12e8313b98a9ca11de6794242d1d53bac29dd63d92e9b28e5b9fe919232473147506142551fe33e1620ca797cc497c750248c858a797cc50aaf)
(k 7 11 0x87d1c49d5e274916bc2c2ae4f230eb2bd4222a87a7cfa29cef3ac2bd065397c3eb3d2213e53966ff3ac4f90628516d7106af4089f122cf2dc85a3e9193187abc2749f40b5cd72f0a70eb4fb5cb713eaf508d733cff1ae679ff3743c57c8c538eb578432bd6e3ccff6b85593e579f41bd5e6b67d05222dc5d9ae9f065b3d2275875a85aea702dcd72f9186b1d5d61ae8313a4f9267d13e6b67abd0313)))))
(br 164
(br 52
(br 107
(k 7 11 0xeb9787b3f881c14de2849b578eb53c2c7b8f6414f71ed4e2047b5191b13f82c7d2ef32428fa6a52d274fcaf2584d4f5152e89104d4bc9e8937aac5592123e8dc152e44d1520a8ea254608b93c2c2968b2e88522d471b0e61cc7b9f8c71353b3c3da2a4d89d95667a8d1211267c9c67c0c4dabe162bc4499ea311283aee5eb7)
(k 7 11 0x89a5e107a59ce3ab720e9396e2270349d9eab0cf4163a971058391b67867974f79388916ea133e26a712f226f37b8f312eab7791f155226bb44cbc4dd4b8a92f276a344c756e9b12e42d4e14f0b033a254652d135392f1d67bac679d625e3a14ecf8592b40c7599e8ac2c33d2128e2b1d9b90722a8392eab12e93113a39ca8eb3e0aaf))
(br 60
(br 142
(k 7 11 0x2ad2dd6ab1d69f1078188f9388ac0d3623dd6ef093a8f035591b40d274983ba7ca324e9ba4dd6cf14239a4e2251511547aae064fd154dadc39848682ab8192f939071272759849c1dd627655c1d274144f8b349957371371aade2a2748313749acd9eaf0ab27ccf13e49d5617d9f470eb4f95623d9e6f20e8a99e26ca344adeda1cc6789b51d562256f2719f030de4f9565b8b767d2eaad7)
(br 72
(k 7 9 0x8391f67b5c25eaf67c4ceb1d62dccf3cd0b6b9cc41d5e25e8fc4d6e20ab76b8ab06f90a3eaf67c0c5596e2ac5588985ade0e75855a3d9f2716e678af2de7633c4aebe2be76b76b8af24eb733c15f375bb5e1715)
(k 7 12 0x5bc9c89a4e5992767a2aaf22633e16eb23697a16d70b79f9662172723e89a4ecf5792d0b72ae0a27cab11b47cf69b79cfc2ae3e9791f1471b79849d0337a6cab2be16b30459064d9084d968ab28c82cf6b8678d727d0b1b44c6bc2dd759)))
(k 7 11 0x12644d0523b0325d56ef25ef725e47e26988558eadc858a3558ab979310a78989351c759eeb15667849a9c24e5393d56cf24e49e62b789893adcf37b91d19f1382a4425ca38d8ab28e262aceb8595911b37a448f8a38d8ab2eca389cc65e204b75642eca3898818fcc45ba460a2ac53957132064be369f881a8c145596e40a8e3ad7)))
(br 68
(br 152
(br 172
(k 7 12 0x3bc51b3c28e3a4ecab5dadc23a931caab77947226e51462f4cb539264bc759eeb12f7b853a4c8eaadde1074725ebb2a31d5ba6c24d4e2ad9e2ed6e12ecf23eef1570f82849d56ef3584bd4e9320ab77ba44474e51cabb43e0a23a7297687d45622768faec87b2deeff10b968f79d82ae1f055e8f728e3e0b79687f2ee7616e4f5ea9c1dd7625a6f2dc9e45aac5593f4ed1f5ba8e26d7)
(br 180
(k 6 10 0x3bccf25628d76b709d97abb9793b415ee27655c4c91b95de9b12f7b853c8cab7794723689b959eeb08aa0dee1ef2b12ee52ee0a41c93c2d1358bfc519ee4bc5dbfe263dd2b14e51c4e0ad7)
(k 7 11 0x833bc2ad4e0deab6b865aac9367896aed6e156d723626d76b735c4c6795623acf4988fb5d6ea316e918cb16f5f7fbdc6796e39425ca72ecd35117643d2b65bddfe1caff1caef1caf74d8f717642ccf2ae1e7b9bc26eaeff146b76bc1429c77aac29c97a3b3dd63bc5dadd3633c5399e7319e972edfeb1)))
(br 160
(br 107
(k 6 9 0x226869dc7f91b5ba840cf99a7f138eaf426f0528d6e44dff030812de363ccab33cb73fe2617d0114655c4cfb6910d157133b90f1e65b99f1b47409f3f5594f135e8cf3fe0759)
(k 7 10 0x3bbbc51926cf07f5095652cab2069dcdd46b7103979137b855c04f344c7992640d5646d035bc75de9b22616ea140caa414cf206b72ec8aa2683b2cfa20a56d62cb25689c0e3aff0ef979fe44d9e162ab12640ca344d56ef3fc9b90389b3e3aeb1fe19eeb978ff7b8a70c65e956b7206cf89882c750d14e1fe97c356e206ab67c4eb291))
(k 5 8 0x17a79956858b733e2628cf717b136bcd46793f6b844e7e93b3d9633e071d)))
(br 60
(br 172
(br 103
(k 7 12 0x2072f09157c8c2455f2711349d5f3509393a071d1ae1271357827daf13a58a38ff44d1b5bd6c43d1396b5ce646c2de272f4760614640d56475267d09380acc8f93d045ea0640e26939fe47c2ad2245927371067313e85086a0d6f0310159c9d5e28c6f13f4b2268faac52e268320a0de858d8ff41cddaf21)
(k 7 9 0x2ac49d36b711f558e6428b721aab93abc5b848dee81addfe4b441c848fa071d6b9ec1372727dfe3fd0f49c93a1e4fcdc24e4f015787127b5b12f236f33fe43370af4861679a3b016bacc7b8e69391d819aeeb))
(k 6 11 0x22616ed78da4e26ceb35e5e7f855bac93abe4741155579ae6906baac4f9ae2be4659cee4211335cb78a8d7938af33c89ade072f226758cf2ad5f2311a20c67b952625e95c1489a2b3b4fbfe827d))
(br 144
(k 7 11 0xaf35c9badc5da4eab176ff07b9769b5b845977314354e3bd2757c8c29dfe26c42a8dae7b24e0559ad223ebbe3a20a9da4cb710377a3eab578f36b8abc1452e770d1df1f20a799035d9af377fa5c22d4e21a8b4b8972155e116a76b827a5caf075989aeaaa9d22cf)
(k 7 13 0xff14e57a4c6baacb70ff53846dee935791b44cff5b9ae8515629caf919ff2712210ab74daec2449b3fd6e176ff538a326dae7b1562adae26d5e42c8ebfd4eeb091559272bd261af0f10b13296939f54611b6ba349127e45a1489849923134767f4b0933a9232753b3c5b99e43c7795e87bdc29d5e4dac64615e2bcd767c3c3e936779971f0ef4d95f238292347c8fbdc87ac5fe97)))))))))
(br 114
(br 140
(br 142
(br 129
(k 6 9 0xef14ad70a36b8a34bc5c1de9749d0757a4c25d275789d25ca511eeb77a0eab126508794d9464b94a83adc4792e274611e6b25b8eb16641d3aaf4991328d4acf)
(k 7 9 0x45cab126558810e4bb4fcbc2854e4993e55c4c33c53bae722ac5395657c4e0e2ac7313655a5d3382bbc5d9564b917297074f89728c93a6d6e49c5192f3b14b2d12f43d06a16bbec24e87a5d7249d3614265c3c32d1e41d9e53c9c87a5c4ba8d4af3))
(br 134
(k 6 10 0x1271030fe81ba467a8e763a64ea5049cee0e20f3b81abc47e7e25c3ea7ca8a960e146a51473b7d90b146cf81b5c678d727d3d3c8679a50b45d4641dd2eb)
(br 150
(k 7 11 0x89a94cf07723d5628c8f6788d2054eeb0af8981e5574b758938ab5dd965e1764bbae2f070cf758cf6b85c9d6285ae1754b3d11e4d92f658b8eb146d715e678d78984951a9653031561d3174b9174f84bd46a55b87922ea30eb4688b28d4b2f6bbec41c22e0f2744d4af3)
(br 158
(br 62
(k 7 9 0x1d6ef33c758fb6b879b3e26a11765b8fb6b99e3ac9777cec35e0a7dc7c55dd62272f42c358d789c8c8589389b3e022dc55a173f82abc47d275790f3bd5626eaf1d659b5e1614ad78b857a5c4b93b51a956e27445cb2a30b282a4c499e59f03)
(k 7 10 0xd73ac2bc976b9035b903679a45b9236b8d727dd61164fb5d9e7908b25e6e2ddf62dccf12f1781845d2c67a766bc0e1620c7d9e63edd29738a94939596b885a0759758599d69f5c8a713ed71ae40d9e4f94eeb0cf81abd023ccfb0d733e168bc0c4190322e679e727479c54a5d1de2ac45d3efb22f0375840c0467c0d5e2bcfb40dae42d3b45c65bcccf12647984276af358d722e7751a054a9d))
(br 182
(br 78
(k 6 10 0x7793e42d9eeb20e85b5c3ec4999707758379e4a16b90757cbc678a51f6d73ad038b9e6a314a43c49c1dd65788bc0daee90ef3ce6a0fb3540879186b313)
(k 7 11 0x226f31aefb1af0510b415de4159e44c97bac33e5e79c9e0e9316e33d2635cef4d8eb28cbb22e839cd3e1af054bcec44e5e09f24cd72f3a60e0e939cfc4eccf9ad2c3addf398584fc1cb72021570742ea33f82abc8584bbbcd71aecf82c0c938796b851b3c7dadc82a5c25cd27486baeceb3c9de7644c83bac7d8b34be0e44de727498a33a477a6ceb658a342c6bc16068d))
(k 4 5 0x4d4798f3519d3450eb35e1644de759))))))
(br 130
(br 92
(k 6 10 0x9708b57a7c4b8a73d917558af47d3e167074991f7f9fc27dee23f4111331485fe9b296578a76bc2c558e62acaf918a72ac559169f15e7ba4e0e2aca7448912245591f0d321499f4262cb3ea052eef)
(br 107
(br 91
(k 5 8 0x2368fa8c74abc8f89b3baec47dd21372911da491747dd226c91949ee7e23f4911a48ca59f03)
(k 7 11 0x23eff2d65d9bc8113e46d9e47dfe29c4a59e9707d74a7ce343236918f746e762bf5911ba5d1ca5c8c4b9766f968949d2a4a5c67a8c9f8f8a0bfc47e9225ca350e52cf81a34558bb40e2e13e733dc7babc4486f349d29711f37aee461ef234751f485037fa6c4d94e2ce1e3a55e19f290f657844942469bd6667d26070b))
(br 87
(k 6 9 0x2cc3fdde9733c67891558ad49d243dd03a1825d4591bdd3633e161ee126cf819f44b8819f59e915bca41c61e41d5641d2626dfe8590b41c4c4fa48c7d6ee9)
(k 7 10 0x3bc5592e25e06cf252a729219f0394adc27ca36794e8588926681d25df131d28184fd2e81ba62e48c9196e9706f4492334aedee1ef23297312248ec0c9192334a5dde9b28290890a46b717681acc81b3c4856624297679a6b2073538cf2cd2e23e9b5dcc51243d0329cbb1429989745d1f81addd2ff))))
(br 128
(br 87
(k 7 11 0x2c5fe3fccf898a533e162c4359632713ad71361367d939af1391ce47b893126cf89849e1e48ccf898a5859f67a1f45b99e91568918de0d7273dd2633c975b9f44ba4449cb238a961b2915a24c83cbcff1470b10b35c8cfab9)
(br 101
(k 6 9 0x1410b79192142d9f591565b93d67ca4484ef91a6c519ee13986a7a6b3de4ea5052c354e23493a44a724ca367c4c24c518feab7792345d2eb9)
(br 129
(k 6 9 0x19f1b45c4356e67ca42b456cf59e2dd364e43e92286ca54b2712949d9f1312eb9146294a35b89ea6c3f99e5ba8e2e14a9b0deb333e16d7)
(k 7 11 0x2dd0b44c46e5e14b278589e9e49aa2646d713648848b5c9fa4eb733c3e93b392c8ff0bb46b5c910bb2acd7919669b3c89112e51b5c4bbfc939ee51a951213e4b9f53d5ccec8d91b7b8f720e5384bca56e67a447b99ea5938f724ecf89857d3b33e73273ddfe3dc55c1d7293))))
(br 134
(br 116
(k 7 11 0x10708397c0c81a96f714a4a5ee83abc9192352897a0ea71223eabd2622e972950748d6f2715e4a5ef1312727dee25ca72ae2e91a16eb08d15eb7a08ab2de5a4bdee2949496f0b81b5c5c448a9e4e47e7241c1a69a97908b340caf87885a4f3d1ae5b97647d2f51277599183e94a7f16653a3447caf388791f67a588d72074723e90a5cea9b1362843aa6caa134753e87340d4a2c45791f4ae06714bade82ff)
(br 148
(k 7 12 0x21f1d44c7592742dae12e51b5e76fb1275791311aeb49c44cee4ba4ea56790b6b8a547446b5c20d4ab15bc0c4f86b9367b27e8e3ad1f40caf32cde26ceb1d6af4987125f5f14e659844b53b5395e2772f65d2c20ccb34a5d0313b5389365c9d4a2945794b65cc4528cb48c9d6ef7)
(k 7 10 0x55b5c93adccf16ef7113ab94b5794b9dbfc33cb72ae9da5c4b89325d9eaf7fc84277597f85d99e2ec67c0d6eff0ff3dd36eb1fe136ff2de06d7a09e47d89b276b17f853976ff7ba2493847c2d9e1630b6b86b9e48e95e6b88352ac56e33de60b152adc9790b14697cecee81b5df644c2dd424993e2ccb7112d74d9e4578891e49da3e57897819d53629731294975bac5ff39)))
(br 142
(br 129
(k 7 12 0x772dddeab1decf2e4559270d29320eab5781d6839e682ab779ae216b1055d0dd66bd0485d2d9e106b120e679e56f4924e52dfe49d0b6789b3fc93b3c29a6f33e970b6b8890a3aaccf58d05de4f44fcf64b99e20d4ab15bce442c9ec9d5e26c2973d52c2dae1c52712252c2d9e33ca514ab128d6f29)
(br 127
(k 6 8 0x26687a4e90d649096219f1313a5d19eb19c90b26d72af17217627dd67910b26d5e5dc4c2be165b9de27cd74dac6731f)
(k 7 10 0x33c8916f2339d24678a39f923578af29c3eaadd739053a4451a4e53a959e0a7aca84539214bb2e1ef3049927559215792165bbd7225cbb126529632727e2c63632cab12655c84b193bbc2262627cab3c89f1de9321677aad62eba4c1c1e4b1a490f4b875ce50743d3e1ecab27c4b9473b2174913ea16b89ba3e6b94b3923f290b183d256efb)))
(br 144
(k 7 11 0xb948ccf065ae61e29ccf89bcc246af35d2e4d4bb49c5dc8e26f72160ab57bbe46798f244c55abc8587f4d53e2bcbb5b8b755b5dd212649c9755bbcf35cc1c348a725dd21665d9e43ea16e94e85ca1ea5d9474a755a2ec3a8fa24f2311649b3cf33907ba4e4bade2e85ba49a9de4995142cf6b99e849a746915ab90d712eb72ee461b45d95f0716e97a5ba69aff)
(k 6 10 0x10f1ae578af27d173cc5dc8e26f710b5789b1670b6b858a164ba6caf136d75bc0c14f273dceb2ee7612eb72ee3e25cbb1ae4bacc4bade0627631a755eff)))))))
(br 123
(br 124
(br 91
(br 127
(k 5 7 0x45c2ed4d89cd491c944ad2e5d84199751a5c344951f4b91fa585b2ecad2f64715)
(br 137
(k 7 11 0x24481a4a86c5c80903142579975db18915dd7c454fa2371548af44d89f3e8bb48d341ad3e4d8c626c294419f6bb63948930fe9127c48a6d7a08330a7c4195a06b3e9853eaf0933e95a41a44469124550a19c6918d229ba6d2c8a97b23)
(k 7 10 0x32ca3a570d2c717123828a6cb4972a296aee2e9b1059184acda831f5018d901129414fa1f57b2b8a84ae530d41662af05f8d925a585697a8f06f96a9d764054a126ad11e3ec055e4356329691ab48fa1a4b48f8b844c9606bb17a3e87d91c053727)))
(br 87
(br 79
(k 6 9 0x1847928477137309f40c23bd2c8a8c3379d84ee3737a89fc2e9454287d15182a0286a142866f1597a6c8990726e4ea031b9d9052f483a368a8bda2cdc7594535a7646ef)
(k 7 11 0x1012032720248a6c2268aa2ccb3f92725613a8180cd4c640536ff11b23d0d8083e8ff4bd072b0fb019a88088b56d2c5c95a41c6c4551347e96ff08dd550623c7d545358089ac552740d5b3b3f92f096d1e364552797c0d360ad96c1c8dc0505107406762447d5ea0a455055568b2312389d1dde93))
(br 93
(k 7 11 0x13eeb12d4352e2750d122a731c9c1bd4e4f8a71a5fe4c52509729cb647d3b2d2a24f9517fc351375845e3e6f3fc7988bcb4de7fa9c57d513ba7d728d08f798adcb5475ac8fbcc4165a44e3f233788bb2d032a31f7f847bfc34927449233fd1e6f5e81dc755ea44792622f44da2a153e9b)
(br 101
(k 7 13 0x528a5538eb4b88f1d697779472944ba066f4dc5c23e974693611b4ba969ba3eb93f91b7785f23c9b3be8e29440456c54feb93ae5e9321a47d721367f89bcc52d155691523e8ad2d1e4554e52d0345536ff)
(k 7 12 0x11b2b2b4779fe2369d94d4b5e69393a4444d15434c61ee2e7993726a5b0614f93779d749d22b0d9d841cec8bcac1fe769f24ef396a9427d3b3f89377849a1498a0b491262dced1a25e77a4c959bc1fe769f96ae4869515142dcb62e0a51a5071777bac8983dcec8b9e72d4b849ab486c042f6268bbce4e5550522f2d0f396c350a17a86c04ad10a48a7e2a9b)))))
(br 116
(br 138
(br 91
(k 6 9 0x27c4fb9c4fc8c32e5298894c4d5a9122e9493e2075f2632f1274ecd3235d89f97c3b0d33109194c4d5a9b276488a139d3ea52960c29f11330ab456a452d94897a76ad4adceaf)
(k 7 12 0xa50e757839d373e879b8abd3e5d80c3373ea7daf350cb4b94e0d2976b86ba9caf528eb2bc91b5c23e9db5cfa52cd53e710934893b39d4a236146629da7c4d53b4fb9d5e6b9fc5793e14e3890696a7e5e8b8ad09da531b57a7dce2ec4fd1f3d8854fb5e469b))
(br 134
(br 91
(k 6 9 0x4aebaa515e48848ca6962bc91295cf27252295cf132d247d2ba892549c3d8544f74d4bcadce27cae92f2b12ebba08e725e42ff)
(k 7 11 0x48a4ce704fe5af339d37131ce49c4f9e75d9d93b49d96a520e9793b4f8a573abca59512a3714f843cde9713e4b4dea78bbac52d2f297354f86f294296a28d09fa592f3509796a6de6d724e4f6b21762ed971f4ae8225693b9c4fe4a8b8af95d06d21971f071579762bd972b0af27cc22bd2e5dc9527a887b1e69749e42ff))
(k 7 12 0x49c972ec5395e2453e5b93526c46ad2b71fe295e673d749e35d352dcc20bd4fa6c1e53648add7614af314a57b9e4f131ae578ff2baa53f8ff3ac759fecb35d1b0f1fe12241a955e20c96a456e3fd766bc0c24c9f39d235b84996f274883ce827384faee47134d8970714f96f0757883a7cf31764f937236b90f26239e9a6d04da15275389b5b977230cb35cbb9a8e75b9ec2de9a7989b8ba5dff21)))
(br 128
(br 92
(k 7 11 0x1250af4f92624e4e24caf779f412e4bc4dcee2aaf4f877c1c3ea5c82c5526ad1de4d84ed5e9f24e2a214499f477a052e1ae851967d52cf427a8505b48d072ca4c44d174db9d4e13f3b40d7626c79a5d9620ea717665a5e428d)
(br 68
(k 7 11 0x2dc24cb793a444d4b72f62e2de2a2dce7869031fe269b26a92a8a24f518688bc9473c34435222dcfb15b4bfc207694d42de762965b65a0745468cb4e8e71414a60673ade1aa52465190d42a0629c86a468aa6d7ad7)
(br 148
(k 7 11 0x28c9f0a1d15214367e91a6c839070cb4993d4356e9793a444996e4ec9313b3eade0e2dd2791abc15e974f8b4a344d93e579f426d7a9191b5c184fa0b72ca44a5a1e6595e9f9847d9c67a15f2708f20d6f031ae938b781c36d2a5)
(k 7 11 0x4f9235b8b71765bc9d222ec8ab2dfe2067b177231261347d5b8b7a4c553649d051455bcbc93a6e97bfc4996f3b13b4d5cf4920a24e770712211648536513e850e2b3b1264792327a4927acc8d5e2bc5790a1fe2a9f0ff8a88513eaf91a6dae79))))
(br 130
(br 107
(k 7 11 0x12e693da9c8a92e25cf69f0819d8a327c977992127dfe7f12e1495d9493dc8c5ebfd4e081a8bcd4648c45c1c974fa344553e21437a5de625c4f11e8f9ec9892547d37aea4211a630f21ed2f249de926f25208528d25593ca7e4610d44cc43cc85fe9b)
(br 92
(k 7 9 0x21e79a5c7faeca71f6177174566259cfb2468ac7c8ba468acc6be9b1462ec8b5392e06f65a5c7389b379fea7468890ff7995a97498bb2bc5dc1c91838abd317fc5457a5d3f430de20e4bc851515f234993b12e4c430d16468aabd3eef)
(br 127
(k 5 7 0x177254544356f212429187b2a22349dc36429734d645b92547d36136cb2dc4b96e4daee6289)
(k 7 11 0x24c9f25244a2ab70895bd8c22486ca50a4851765d1c22523378772153e32c5910a65a256ebb1317389b26283a8e56646ef498a4d144f92627d3b5bc1c1164da7e46498a4cad6e16e95d2677153c89f069499fc0d30d98a2a2b49f516469b1072074722b2b3e907206974552241ca488395c8c4890356a5639a290d98ade52af))))
(br 148
(br 91
(k 6 9 0xa712e53aeccb242569031132f5d89717d224bc2ddc6629b2ae65883244a3a56719da4ea529665a5632e4e4c496c1c95c5676af10352a2a4552214a48c54e228e4552303a6a4313)
(br 82
(k 6 9 0x43c79d2c4f9e72d1224bd06799150ff4b4fcec3f87f4fabc12eeb49e2e819279791379b2c0a5a768338abd3e27e9752de6d7)
(k 7 10 0x57b9c75a7c6b8af738d73d8eb2345d9ae9b4fd1c3cc79b9c9f4d9d62c49f5784b87da5a7daf351221cf311ce79c4d36123711a4246e29f758a1bac4bb9d5e23e9692fa5a7c96bcdae6f0a7489d616398cbc1fd2f989d6cb4d9310b27d1474bd063a95a691369392e75a455e93)))
(k 7 11 0xd73acff0bb3e922123157f85dbfdd63fdaf41126127695b850adcbb8b8bb35d0f7f92b29dce1065ea6c7faec24526799157f9cea71feb71e626d133fd6e44ceb3fd763cdaf69a0a242449b276af738959ae73a1f517f9e639c7b1fe79a5e423fcd73acf224cb70d78990687bfc53b9c4ecf3418f32dcd7afd051359))))))
(br 117
(br 116
(br 127
(k 7 11 0x13525649e1e27c975d91f45c9e8a52c6a32765865c7d5e2a32327615c9365c9d4f0d17643c4ec5c87c9d962ed2e4f84e62e87b2c4e64687af54e2173717b0f57c948797624c6327a4ed3aa6c9c5292b43d3b17658186db314f88321e9c8fc4993e635789dcfca2a629f2ed0f263395383a93eb310a3e93abb09331abd2f19)
(k 7 11 0x29496c5c55a5e09120e4a8acde16af06f4d94609d37acc22e8647abe16d71290e24d93f4e52d8cc5d3efb25a10ab34d92d8c93f0ab918ab27e5a9b2a249e5a8d13f1953935464a38772b66f0b57be44d5560fb354f84b51a9f09340c96a5d1aab08fd452d46c5e1a14a23c973e89746aac5294d3e8579f4a53891a9f15626aa6c552d4fcbc5593e2adaf178c8d7232a713f35e324a4930eeab8aabe1707))
(br 124
(br 137
(k 7 10 0x4648ca4a4fe1a9c898a6c8da2a9c2ae6a1573985abc49829a67a2d1d3e45d1948d4e52d152b498a3e2bcfb3955bbc5753914f157789d2b449a9cab1264693aa39387714727a582be730b49c4195b359b88d1423ea7632cf)
(br 81
(k 7 10 0x2b616af0f643434cb5193792d25a4e90b194fc5c9b8ad435174689f1278691a4ea6b2b8c8979558b92d4e66e83106a5a6ead85b3c26a34cad27678ab24e33b3e5e4dc2aa775599e8323e96a4a4de2aad85851d1a25d3706996a0d02274decf2ac4ea7e2eef)
(k 7 12 0x8c92585842d353bc349bc65feaf10b579154f956ef2164ac9f8c9353bd0b23e774dd278ab3c569766589b23c8ba2aab7788abfca89367791908d96a32b32329db594b174f827256cde2a9b096a9a9f8ac643b8bda389b20c5e8ea770ad59aaa799bc2d5e23285cb485cd51510b579174553e6b041c2d5e2968ca6f154988ba2a9d4f9759f2f)))
(br 127
(k 6 10 0x20cbb15150eb645e329f33caba728cabc57b2c465964653e27c9b24d5f4b034d46b229c65c5c4bb3e322768315e45d1ecb29c53c2c5391f45d2765a6e72b1)
(k 7 12 0x10f51d5685abc1bd3657b5c8c865906a524c93c4c49caa35d1aa323238ac65228e16cf1292524ec9a94b2d8cc5d3e12d17d471713b518bd58aac9697a9f6b87912e106978c8e2b167bec499564f8ab2a28332c25b178c951949c44b55e53c2d6307))))
(br 129
(br 116
(br 107
(br 91
(k 7 13 0x13641c950510d8389b42d172568fc162a790f639d5f478830fe8f9ed4222e9ba3e8951889455372d0528a52dced06256890b68d519760b6cb50d5194a892562d8f252a349d92d8b9598287393e529113b45c58d7cb641a3cf608ccecb6739c48308f3685b1dc83528f7254dcfc4184566e8385873c5536af)
(k 7 10 0x8d93a6f0fea511952a8c5289d0f72d29f1b37a6c454de27319528529fc4591b4d93a4a54a6f598454a222c8323e5246c8f31a955f0b1363d88d59838a3cafa384591ab322a9b2e92742c8d14338885d3e4a9b2bcde42c5791e3fcec4dc5c15f399dc3426c47abe171552b9c3d92e4842353a4bc945287b1bd3a4bc65660f72104b1bc2a89e7b4ea7e27e7b3cc9536ff))
(br 87
(k 7 10 0x912b428f3b8cc1c488f956c9c488a525e1e276a3c660eab12543e4f0b097244e22b53656492a96162c49312286a964ee711e4193615ab325d2625d6221631ce432e4e85c949d93931c654aff05fa3855a951e226f94549da944a677071f24b8a6a7b1952bfd0623c9726e85a4c9b5684b5f26120a4bd05898e79dc543e9072967620e611de2626ccb93ca522b7)
(br 127
(k 7 11 0x49c4f4b319256879c44d94a2961f250750e32b86887a949b9290b26e42e70ea9709d2c64e4baec2769a495199f9f24944ec654acb24a25e0a4352524af93c89c8910b665a3c52a0c9795c342449ca0d4a4e5372514a4e53620cbb4bc667eb7)
(k 7 12 0xa525c15f4d9fe2651cad21ea559b9c23c86a328312986a467e1f27915b2d07d0de895d85b2a6973acfca50f29f88bbe65a919385f13c529fc3e60a86a4a8aa3e4549122a9b979e456897c550748cb420d4643519468835292f1d4ad106bb4d8ab45c8abe47cab30548cfe26b7))))
(br 124
(br 91
(k 7 11 0x1074dca34144063612250cde2b2f20224abb0bd4d95f0151c9c0ada5c54f2ff1222344daf68a1231b2be9a24a9ca2a9112945522ad8f867a524ae33634dc51ca3d76521852b2468b050ff47ca0cbec61e51b09bafaa6af9bc542b62a8c89b106a38d841a5655a4c9b22a94a455f4d3e841529aecdc1fd065b522bd0318c28d9f50646caf48d34a683793f27d35378aab54313)
(k 7 11 0x4bd130f24bbfc7f851e270720eab226ff8c9134bcff25e13b0151aae4e25eff12f96c9e16af00ea49d1e8b190ad4054727578812345d2ac93a4c4b95b055c9fe15651d265092b4ec643591b465264052b51856a329355c9e26cf))
(br 128
(br 87
(br 133
(k 6 10 0x4741667a02ca3e7a0d68f86c9cd79ca9424c6f938479e494a8d21738a56bacc102e75192f1ae8e9e4739ad22cf)
(br 115
(k 7 10 0x10d93d1cb712751a269788aa3c5ba6e7659159928cf9386b22c5baac59a2a9b97867d64b721a8aa067620e8f26c40926b35663a7909b558a34092119e59a431d49ae4156589c458a6e8e26cde1fc9b4996f29)
(k 7 10 0x3c95f8cc9c2c6770728e2964e49cb94660eab0a525e32b709116e933c9721c632cf04bac5219da0e25c93a9458c1d561c43e8e31908b5292613d38a426b48c9d9e24c9b48452a8c6ba3a868cf3eac56f2903bb3c4988e9c55707a18931bc83aac33ca555c3e4e1245297a86964454fa8695a794dd6f2f)))
(br 107
(k 7 11 0x1bc0f2909bd3ab30b1528792c52137a6c878be5149d3fa8c588b1528529fc5295f4e9bd670b0be3794a4b8a51174094a7f22e94a354625d15272a51fc359621ecf26f4db9c42d1628f1b4844663ab14b8a50554094b2705994a348ec6546cf09f96d6223c2764f58cfd3626f3f33d46b7)
(br 92
(k 6 9 0x43c90c5c24241c778acbd1d55bbc1593f9e4a39f8550f290a349b27e9759b9c45849d1a790f28b5592741c469de46e4f2f0ef4660e1e52193c74e74996311a49c852ecf)
(br 82
(k 7 10 0x55a2e9711d55bbc9391d44889a3a8955b9c8e8475635f3bc165472f8d88a9f42ca273d13b73c3494a3244c767eb721a2c50d9f8b324ca325e3628cb12730d0a322c8f117392ccf64e1f5154f45bc3626464592263acf)
(k 7 10 0x49d464a473c9c3cc6526cf07f3c879498cf51adc558ac9fdce779211e56e48439cb7ac9e59e2dc4856f072429723697a42282476b2ab3cb3e4e09ec9d56cf19e8690733c1be833f55ade269123a22a588f33f04b1575924d1e23ca34bcbd37859224379e63ab3738a32368ea5c2265e474f31521a4b90d898712448922a798ecfd6e9b)))))
(br 130
(br 127
(k 7 11 0xb333c89a5e9285ba3c9395da43e89b8e8b70735ba4c9b3c91d4352244c89cbd250b74bcaed28912657845d0c9323e8d1ae7b4b8972bd36b919e09795b3ddf210da33cb35789fadc2be56cf2cd422ccaf4743c8795baec8a87b4567ed74d895cfc8b2bc4ad9e4ad5e830fa1f4d223572bb08a9ee7e45b5d2f19)
(br 107
(k 7 12 0x27e9b46451e32cf26e25b174799eb70a3a8e520e2948815c9ecaf2cc46a8e862928b0cf4891eaf858a4a42286af94d1c5991246c794fcf7594d82bd2211f493cc5426e9226c13cf69194cfc8e9364dd3f51a256ee7)
(br 87
(k 7 12 0xab24d151269711d8a88a8479b69a4bcad1d8cadc56922908cf1a6b251c1de5b9e62a4f4cf3ac741762a9122a5999e5b89334ab6922044b926cf11d49acd7215a4fcb33a9229b123590b34da16931364752e1f4918aade52e7)
(br 92
(k 6 9 0x112775592eef0ef50e7e4750f25d66e7050ca19fdce9122d560ad474fe4752177b9d2624d1d0932068677d8c4868677d3d2ecf)
(k 7 10 0x7391525ddeab06f2b2ab38a1623c2ac97a18ab47d25decf1120a12e95b150e689a492f47cb1b3c928bf3f94adc1dc97051d2512b7778accfcb322a4b83cd267eb773a6c504fa29244bbdce1463bd26e767828e576912679237290f3192325a51223b3f23b153ca6c6796944a9294a456f13)))))
(br 127
(k 7 10 0x16eaf12e679a425d1620d5f191364e452ce79cabd6f130b726c8b12e5299eaf9c85292e67ce632b11765b95f0eab746435d362c55e16c659070b5bce67e35c4bd4b9ca3224682b78a83aabcd715a504eae759850ccb5796ea124d9e79)
(k 7 14 0x1070a597adc2c6528eb3c0e2b12dd9ed71ae15eb78988e9ae9b2268e8a324a9b6badcf21aeac9e642146a509b588f2af16251b5c1e5361e56e5f276112a38e89b29458b5c3cab258abe17251360ff4d14aaf5bc4e722451d06b2c4e224419e6b38aac6f2c6b209b42d4b359471d498b15babc25c9b2bcd626d62518a35bb5c519366795e2b4af5bc4e52e7))))))
(br 135
(br 116
(br 127
(k 7 12 0x39885cf50d20ae73d9194141a67e918892c662bd2964851a85b9d16a714a4f9214150d50845c343a88bafc9446c15ce1f6859cc6b8d237a2d7ab313e0ded727ca89194e912a75eaec1318c86d2464a9d09ca7632a547841517230ea5e91b3f27a2257a4e86722d1b3124a46516a553b2c27a2764a86a94c62ce0a22c23e1645acd7aaf)
(k 7 10 0xa715620e8d538914653f1304fca4ab83865c9de6a51199492973826351979fc4ba5f19558ac9593fa7c45497a1aad0b82abc5291a1c48d9792973846aae460dee7045a9cab2469738d0c739561464b966e7ac85992f5191a3448ea227ab3ac8ab29caf98c2e0ad7))
(br 128
(br 87
(br 92
(k 5 8 0x25d9e810459e4a31acfa22c6b56a7c21677a44a325cfaab)
(k 7 12 0x55c9c4facc85889a7e6a93b3c938bd116cf07f19e633eaae6a25689cd459c9e5e3bc6589d55c9e462c43188b5999e797f8b333c5299eb10ee4594a22d9e1e467a8d672719e588f2d785ce4162633e85593e529ace239c488b145b3c22c973e94a48aae4e564519f435a44a585ca413f2f3589f3c946196ff42cab4e92f3fc52c2c4b86152aac3c88b2ad0b3eb3e7a272b119e85a8d7b19))
(br 115
(k 7 11 0x9733cacaac22c9d9ca9449d5686939528a31592964e0a53fa7483a2e6aab3ec4c3fa162c512224a5112a76588913e7959bfc33d4649d560a3a8cd5121ec5e99e8b2ac5389122d570b9c90b25ca32ac469398587d2266a8b94b5c5392111349d1a7f5581cd1b212cd3e32c7b2ac909de46c141caa26b4b8ad8d79f9fc93a42ef42d46b9)
(k 7 11 0x44c0baa73d99eb901ae469728d9ed714e6b93e49c9cb5d9ea51052c52e232bb4fbfc5584660e7d29c51b3e261669f0812c632448cf226b2a77f87b1126f2cc11ab348ccf2a85d8f723116cfaca9c2250b12329aea0aab6baf441c7f25d5625cacaad9e42cab116cf5284894e51b3e2611a3d96252a3c5891233ca58ca9dfe0feab07f4891acf046c862e2428d49d9e1f48d55a5d72cb)))
(br 130
(k 7 13 0x3bc54662d7086cc6a2ff19e898cf2cdfe2cccf57859b9dae1850b3bc5393f6b95e25c5d9664b9fdfe1569777d443bd5e545ae2bc46a9c977fc84d229c73aad13053d4662d728a4c44bc96a2ff44d6452dce579ae244d7468a72bcd785ca47f8977388abfc4b51b3112e24497235cf21a18112a32be62e7858969ce45a9caf0a5cc51548d5e9f20e8a9235652e45497a089123496a249798aaddeb9)
(k 6 9 0xab27ccf19ea50a38b9174bc418e3352f55625d9ed7151388e732d439091f39c58d2e45962cb528a789bcc25cd2284cb8ca2614acb097ac8528af4bd463271588b3045b2d9eaf17a578e759a7cf2ff))))
(br 127
(k 7 10 0x12e4f89f1748cc167e4349f3c905232972727ca329faba1441536173054b9510fa269e4b94f93b1f0f910679122a721a1e45d416a21767e9b5bb2c6b9050ba4660ad720a3e5194167eb74d919174409130553882c64f91e53ebd)
(k 7 12 0x4d89f5c8b97d84fae5f31713555874cd4912e53f0713555a0a07f8b9ec38aac2749b9184e9be2e24556bd809f6d704150a5ec053e20a891e482bec97855c7e26f920a3ec96be64ee94882251993827e76659e48997c045ea3e4b44491348af425b5334c7e4ef924e4763efb4d8771231f0ee4b47748c1c489461453628d0a224915ec044151e45d3651bedaeb7)))))))))
(br 93
(br 85
(br 87
(br 78
(br 131
(k 7 11 0x51849ad3e21e84a7cc648d8a7921c4a8f2748c50f335282fd0ce358c7194f919439f4424f9318e57e84fe76a391c84c8e328310e26a8cbacfd4f8e9424fd2e9354449a8eb88a7c749765e3a4444968e23cc75d2c504b749db19232fda387cc24424f938bf64677)
(k 7 10 0xef090809f2838c837be58a20c777ec4c27ce23a51148cee8191546443b15f2254770998c9f4969231f632717ec7c48e02425f221ca09438c9f4389ddfa3b4973e6072712362891a5c77388ed44474cbe0625c919c60248c38c6491c2497a65fb0f))
(br 72
(br 91
(k 5 7 0x839f3091071233ac7d2afd1057c884a3e970bb073e52b03)
(k 7 11 0x43c76c1c28f2d48d058fa062121af23809c61e564ed10d476b24b50d4268e919c60f4320e22a719182f6072d48df212383c3c83c0ddb27115879478392d7c90722a98c3c258bb4125b1f12d5c9be5e49c96c1c83a2b0f7684aa5c2b2954bc3c4252b270d6243092aaf94a92d5cc1e4625e6f22b0f08f98a2a7c9731f0952e52e12f0987c8c259155cc1e0afd))
(br 76
(k 7 10 0x91c0483c0c86baced12380881c9dda6d20a40493c8ced12797a6a40646769f4f3150a6c0e4e232750ed8c9f41ae6a7f83b943f8389546d479051da978ed8383953f07919ac8790f49e4675a0e49cdab13e836a3c6ba2d2afd)
(br 74
(br 126
(k 6 10 0x24f2307d5c8d30711d4e61e4163e7c88cc7dd651d35105a49743ea7e0e21e46509839ac41a12c525e83a6a849f41c4ef1f919242e6429ca461a6c21271de5f231238cc1d62175392329cc8e3e6d)
(k 7 11 0x1073b503111839f2eb222809da2228ec1e063b48ea23077590136c84445231d755465053e8b748c465d30705d48d8a8cbae3a3a4eb1d65d968eb20a91d7475cb43a60e1c4c575c74f3090ed48d198386d21234890a3a6174c1d6ee5))
(k 6 9 0x21dfb0710e1c4f28288706f48c93057ea5c8188f7589711e4bbac6d908839d67d07d9188f759e61272824a5c8323284a3c479f5fab1)))))
(br 107
(br 126
(br 143
(k 7 10 0x20a5f20a6f4c9f418c88a5e4f9b9533e52f9691309724897849234982a241b4829f5324888719d1a1550925f2d0f996a130544ae484a728389693dd6425057ca544152e12f2d4482dac636ae51a424839d67ccb52a2252f25b353e53a77)
(k 7 10 0x12722296c4c17afb938449094a9de0e8f0ee08b44974b75e88c9dd07a584ecb47c9d65cc444b48b27512bd9a896a749924422e8282a5a8911149d12fb1112f6a63bbacdf2f212349534bd355c93554d054bd1220f5912a4ecd45442ecc65e4c60a895e884a349525e82895d6d319692b2575384a26230f))
(br 132
(br 136
(k 6 8 0xc508f2eac4589727d11e879051e6ba3ae3a16ee91745b9e65a950aa1f49512a8f22cc21d69749c4851eb73cab42d8f9519074c61e47ca1c3dd68d)
(k 7 11 0x13f22e83a4e9f9748d1239fa7427f35759f243c748f23a4f73f918f98b8879f275a345691a550975691a18b4720e7cadc4698b234a9e49191a93856be56e913482e4ba890eb2e927314b73ca544fdd687a3428eeb3a67e3a61e9d3bcb491a0a12b1d18a8cc5c3152a4b91a2349d18a953bc8dd60612452ab74144892d4a93a25c7746c8df31f))
(br 114
(k 6 9 0x10516e46c044688d2de5e4142c64e4665efb26a58c1e927704a97c3a52a8f8388aa32697dcb4242792260e11f075696311)
(br 138
(k 7 9 0x28c21df2ad0f99687db160a890e23e58a24688a5c7c98a5ba3d5a444ed5c9e4768ed9391f5b83e50147c9c82879415f27dadd7a910879ddda7d8712f60253c48cf228caa48cfc2f4de20c9191cbc48c7df29d)
(k 7 10 0x8ca02769e420b015ea444660e48923245da5644abb42265e8cc44917dcb41de3a8c88c9d27776a029d111909193b53a07745cf31112223cf2ed12a4e922e99690d233117d88ba22ad12745e5a9125e25e778986f8ba75f2eb)))))
(br 91
(br 72
(k 7 12 0x22f090256770520a4abe6120eb097ec7c7c9f63a43e4fb56c7c4a5237d8957ccb6127e9a48aa0e4152d9790512b2d8fa7e53476a1a3cc1d3f4b4a088f47e5af993837a3e7928282cfd2d89856c5c8e9d2fb11e17c978f8e956cb42563f0584c0c7d9f227f0111f9690589be60654444cb5fabd)
(k 7 12 0xfd0f2027a3cf2ad8a81a4f98fa548f90747ea22070747c97a3f1396a25fa3ed0341dca870fb9691f7e813f8fa06a32fcdc82c4cfa1f2874688f90581a5c468e24b4d23ca1d5a4b48b8819847983a3c2f85f81cfc7c90521dd27ec7d2b09))
(br 131
(br 79
(br 94
(k 6 11 0x30c61a7480a45150923e4c22263a414f948891be586fd03cba44b4f24ec468611d7482ea249588a428a9e444831c74f29d9a9faeb)
(br 136
(k 7 10 0x1f690ae45b5435c92a23642eb45417562628790ee3ccb52a3a4eb3e8fb3ad1b090b175b944662621d331d30f8489aa430f6187b1dc3ba341de5e8987d3c879a487784cd496844e6a8b9f477a2c65d69d)
(k 7 10 0x2ae957eb0c5893a3f52aeb22a0f6611fc9199dfab90fd8983c83ccb53b0f4384ac24fd61876c54908f9a5a1f090fee511a4a909119abcecfafd5c85d1da79063309214b51d4d4ed3ca54a08fda3874cbeb24b5da425590f3419aa75d677)))
(br 71
(k 7 10 0x1150bd3898a79112fd394908629e62a11695265fac322a25476c0dfa44456c5476962569113b52b2d3c9171dc979db030ee8bc45caeb087a58717491a1d26122e819a4459e55a45d0322c7758881903329115392d23a96b15d26125a3e98a469e52b090eb4260645d032f484d64ed3f884cb4bd1f280a130348ced938aaa8296c0dfa91)
(br 83
(k 7 12 0x90bac43c245c90e22c772225e8892e5093ba1e1e0895c9225d088ae51644612873fd0c4c8774e92224644bf60a212728b97ea243f5728d1d69d244ba274912243f51187a345e848cb4e54262e7f43cc44158648884ab49143c34424439d70f3889d8c896a44fee9)
(k 7 11 0x2e4eb23e424fd4a91f74b0c87875a127e9dd032fd1c848c31d3098f8255872d87c8c3ad623a5210ad274f2639a909628b91d65ccb4e50fa4691756c24fe23274a429d1724ec55098f8794841d2952c5d72d26a758952b4c574c2443893c0c2fd1dd661a761f112063a67e21ce93f94713b1104ad64f2245d22c4955ccb61eed))))
(br 135
(br 83
(k 6 9 0x25434ab43d9433ba7505074a44d2f313a48898a1d1248cd220a91cc572fd25a13146ae5fa12a5691aeb12afd848809fac3286eb3a53b111317e8f313afd619d6bd)
(br 75
(br 136
(k 6 10 0x11509561bf424f155c895619d67915a4a822a797dd3d721f67ea55862860b9a19c5f67975cb44498a46479225862244fa5b19232e975a7430df647d372b691aa654e572730dfa4c44b4e3434d5d709)
(k 7 11 0x3cd0511d48d722558630d3afd1d68e8fd82861bf6470909d749fa76a121a451e867ec247e9e676c9d2224e91bf5721fa82ae4829fa1a64676a55860c5a3ba43cbb418a77a38778b8e991c25d72d12d76843bb63a24e4569eed5c8968f24e9bc2e65a4b462c84f24ebb5d703))
(k 7 10 0x9d0b998bf453d722549d619091fb310fd5c93b15438439e509275d711098a2afb112fd438912027ea1e26404fd6191721dd6bd1153c8c54e83e9e4225fa9d8991344427662878488a9e5091234461296bf57225428e329d1114b57225b1d4ec25d677)))
(k 7 10 0x27622c30fb88ae461b942329d8889d7cbac5c8c32e5ca2930111a4ebe6122330912d4651384ae48c9f284a75d677096c45153e5d6bd172439f22460a224c32e5ca4f51375846c8d194b50d246799234d51975c8446c1612a7))))))
(br 75
(br 127
(br 130
(br 126
(br 92
(k 7 11 0x246931f08ad25218fcec40e3247c48c56922548d15e26a2a309f46b9668590cdc8c87d2344d184b190823459a149b6522289a4cac124918f8428fa49889232be333d08d8f87d8887d5782af6d4f55558c8c893dd0b31)
(k 7 12 0x15e952c43dd230858f9852a2a6af4888fa5459a156309090a3f497b85f20c95589a44766e445499894940c3154984c465652484a563e8916214f19484e53dc8aa428cd5c4cd6749428b3026a1ce559d263e23e89819074dc439f48f0b342a9d5e99))
(br 114
(k 6 8 0x992462b63ea8a428d0b98ba3a1fe3e55c589b6461626990a6c568ad5888f9fc42c84f24ad232b41d4b636ac5d2b7)
(k 7 13 0x22e91a3ef70e95bc0c0f2b14d881a651a56d3f40d6e048d1d334ed3781895579e58a15b9dc3633210854f8a71b47d8c8810fb195c8792dd5a1374f606579e415b4981856d255e9162c5424695a2922998b726cb911f91a54915785ba26060c218522b72e481a222435d4a8af48b14fa2424883aabcc2b7122c55682149a44ae4268c2ad1218191130b1462a451b09)))
(br 140
(br 78
(br 129
(k 6 10 0xe94851510e154871327d3d91c4685364274b5c7d3d89b2050e3f4a2c2563650997ea421541fa6d6221c63535d339)
(k 7 14 0x204205363ecdc589d271254a2a428aa127e9347489511f30d64b1a288d4d54d9093d4862a21c5993f3d254e94851518b0975953564ed10e31ba61e2643ea1c4fa5443ac5fa8522e18c559c893a768bdec9f7589521cb17ec442424f3a9322ca9cd4d2314f6b37823d4d0e4ed0f4f8c524e4c4e93166e671fa9094e87dac1fa1f5729614e9990c1cc6af))
(br 126
(k 7 11 0x5251a0da8d9088d0ce20eb345a125653d57a150eb90aa5450a908854855e06ba8a149f27aaf43a6457862a151f2be46214af4fa544a88f2ccaa23e546066727295a1a81a2c9da42af3682aacc69166b912a34837acd728b277092769ba7a90abd0ab1)
(k 7 11 0x992e4b1162e91724a9d215562eb15740e7a4a972434ed58c3c8f8e91f50d3b55e4360647c86c0c435623b50d4cabcda3a44c56210653d65330d2b2578af75bb50b2127a4394b1573ecf4f21da79484439573ecf573151213e82bc579868b1d4a861254eb43c43ceb3c90f42c356211f438f2c52551b09)))
(br 135
(br 136
(k 6 11 0x795c9f4848873cab43c917848955547ba2479424c69d12a5895a30c8718d3b270894e892a635f84a347b9d22247d2b44f90e9d1377b90e8d84b140f6873dcb19883dac656fd)
(k 7 11 0x9d24f3d24693ce493c344ebf43cc54868e9265da46935234c59f8b92351649c8d314f23a53b2121a848c60e231d5c8f9383a90f0910ee962847ac44e656f70519ca833d7eabc2bc9d92a2a49c4cb16422c493a2a49e42998685a6728acf4a0ac5fa0793153b251535064e62c85d303))
(br 125
(k 7 10 0x2ae86b9421c9d5364f0913d3cc541363f96f390c7277296b54ca99e44c9f23ccf62a1fd4513a5692721c8398e3b71172ac88d4a9d34d84c7c4e8568894ea1c18d6e2766a2767a798a85883cd4d5a46adc99b142dc31c1c8d43cd61311)
(br 87
(k 7 12 0x47c1d46348cf62a3ac912761279145848d25c84250d5bcecf3211092b56ef71014745bc85ca243077e82dd1e8f98a7918a318fd1f46b5bd561295212435093f4ea23c4261a7eadc9f9dac4909627b83898cf221a90b944856686c564e11eb11adfa99)
(br 143
(k 6 9 0x274f71d27b8a5c7672e50e25c9512dc57dd6799e869514912e5ef1507e122ad23a955b892a8af73a4aea3a95628a2bdd1b090b9589ee2961e8ca46c252afd)
(k 7 11 0xe53f423cb77b8f3150aaadd5a7e9211fa9546c24435ca7e8b926283a1ae59085cc862a274e513e434c69e9e431612951fa84ac48a88d13e95bf612f70d7434c53c88d13ec54c972434c584c86764052127a7b89d3cc544d98a122f718b2146c269285)))))))
(br 91
(br 87
(br 88
(k 6 8 0x484908869d26d96bdc41d033490341d0574b943a923868f72165b0923223c24a0cea20d0a47d2afd)
(br 86
(k 6 9 0x4a5d3031220c7273cbe43e4a29da5205594a447943bdc4aa42255f21112136727909959a41e612757bc8c748f78486f4889098d072124852ba2bdcf305)
(k 7 11 0x1d32948c7493b425ee3de07050637e874a44fd0e9484fda9a771981840b9496a3a82c0cf923282919415f24650991bf63e4158330c8ea127e91d415cb6b21228b19425ca465fb3b2027286298dfb2383853e3e1ae36f90e934c447ca530907d80a227e84a5232d2a6fd84c8c3c8913e479a28969fb2b84c15ee95)))
(br 97
(k 6 9 0x2451f44448c84cb5ee851fa27e124145f10a9f7b89111d7d83cd151d82b94414fb8ea5b0905f122634fbf63e95)
(br 132
(br 72
(k 7 10 0x48409f3b34bdce927616d9616c5f8fa54819292535348c4a95a638fbec49d07319f249e469d8950d2518694abec1c46956bde5207146bde2f2d22e3ed0a27ef78182d95b2515a5f0c6214be3dd232da563f05)
(k 7 9 0x9f4ed031467ec7c7e89dc5c8ec7e0b61276659f682ab4254fb416221d3372563e41606c5082c5d073debe20e4adee3de2f2da785152d3f52ab10f2ad8fa1c4fce9818519fb2d27e9dc0c9fc8dee16c4855a629bc2c4b690a3e2e2b45895a4aba63e9b))
(k 7 10 0x72c5c7e9cb07074ab62a729fb1f0fb969058f9967e93f47e0612d74874cb5ee1f274cb606ad93a4447882ab62a2c458c75ca2bf230cb3791f177b8f91cb111d3030fd48e2254cbf4f25a8692d7ca0281cfc162e50de4b4b6f78b88cba4b181a3e4e0c7033ecfd25a8a9fa25a6348be47d9f2829fb311ca396067ec763e9b))))
(br 145
(br 87
(br 97
(k 6 9 0x1e4f74141f4837ba74829ee991ee7c8e58094347e121f28ca128121216e3e7510f47a3e697e87ea0490a127e9d58a95)
(br 79
(k 7 11 0xb12b2954648c9094abe5050cb10248ae60a0849c49131d65054abf4254e2809da2c50523a5ca12957ec3c769193e6127284c973052c43a8753585ca44c6957ec1c4a87d03e93b452129535d0ce20fab90993e86b5c85c9ace3450be47cc61f4751c4d6957e8f90969c53a48c258af7)
(k 6 10 0x9d03f20284d34a6bf5724c4d7287094ebdc3f5730506b8f30f1ae93c860282882d0c31c6dee46d050d6f77ea643f4d63dc8089d7bc6c8294d41636fd3b87514384a7536b1)))
(br 107
(k 7 11 0x424ad2c4758691dd117ba3c72a124549d425d6314568fc254711fd7def1f0994d4888f73a65b5f3889d1ee82c251b0f0f75390f07584a552121e8fbdd3ac3013a7784a0af7af90111b09a7884a534f43c3dce907175ac6135f21f05968909d74f18b0f0eb8483b9edef5f888e92c475be50512513a56d2536445054258a455112bf0938bde3e6f)
(br 97
(k 7 10 0x27a4064227e0b1713eb3a4227dd223e4853e95415fb071013b4f250c8d314ed40484bf52a1724abf60b0f23e1d33f2230f539450ce3ba3443d2142922c517247d2afd4f8378953dc247c87b84837bec2fb162a85444255072d8953dc7d3af7)
(br 117
(k 7 12 0xb9212952c5214fc5c4a81d32dafd0ce22551a62c3c0b68f11a7e932589a4889321374323d63453788f22a96aa2629fb1f11e3a51187877132718f8993ed14950ad15b2d389fa693d877445092345cbf42f8fa23573450e2469117ea553ef7)
(br 77
(k 5 10 0x109058a3d1f7988d08f84a747e905a2a6223479a74913f6132d0989b48dd16bf11212a2c7cdef7)
(k 7 12 0x4e9bc748f79d95a7b12a629171fb1f1facba7907121628957ebde769f12d32e1e0c59d93b46ab41eec59d93b3a420b1f4edfa95429969f848f7254318dead93a441324a96246ca2a630982c3c4fa3ef77e91741d0f099878952c63efda791f2023960e235ee254263073b8d6f77ea7e7643c1fb117b9be4eb9))))))
(br 97
(br 87
(k 7 11 0x23222b197c84ac65fa3f60b1f1d24e9093f418dd2629fa9f4a89d2127ea563282c1c424849d262c452a3e53a122c582bdc829da20c1c612f7222769e53a415324750141494875c7cc662c44ed11942495a6a69b4bf52b0f)
(br 78
(k 7 9 0x20521848408df097bcfc79871206123dd130f20e87a2e3ed197c9072330f76a147da1252484a32957e826d0e7b92b2d12b197cc7c465094860e225091e4848f244a1e1e27c27e6e8d9718fbec3c9124a8fd50cc5b8c3dee3e52114387bde2f11)
(br 79
(k 7 11 0x3ddfa9906f7e8c6b9081849ca0a6817ea544490748438c24fd1fa7d5c8299845f23e388f2634ac44222e54252a3a4968634648d1d6315232d8492d4edfa958393524248a3446d1f4abf47e90548b15ee770e9222f7628fd0e93165a3e8f77ec44465fa2b31987bb52a85)
(k 6 9 0x205111117d9bc889057ec7c42888c1487843e0b2d37a22f75c884a3c4251e25b0974c1cd71099aa22f71fa3f4ed968fd1fb0988c3d2aa7))))
(br 121
(k 6 8 0x7d88d32c4dcb6131723e23327485724eccb4b49d99696a06130710d4d89b123278488fbf49b82bdc8491923efd5c88fbf47e8fd4e8a1c1e5b1d4250e2449693afd286a9997093b64f0f)
(br 139
(br 117
(k 7 12 0x9a9ec8726a58a3c1ec6340a6b1f04e9625c90dad8b134d3dee6f0215f225612254b988d7d1a1095895483ae66a9f088c7cc613a5cc44de25aad876956924a973354fbec20612479112063e3782e65ab14849ca5afb13af90de23503094fc642c4162698c972ed968465632d27622172465632d2742e65a48462ce4f24ebb6064d4cb26b117b8c51031929f3532c95c46130f)
(br 92
(k 7 13 0x10f3944b61272a7c32e033525a13580c547db944fa5a87c26ce21f013e67a4543fb9446c260a3ec4da4f2d43dee811f27d9271f65aca7c6e5a9b7b9bc0fb3d07da1cf2ad8a8a7bec4da4ef7969054b6131122a40cfb7284d69e93cb61eed)
(k 6 11 0x1032023eddb15394809034b5da1bc0929bd47034b61eed93a44879ee13f3b82893cb420677054889aa4e1bd1162bdd190c57bc1488c3d0f0913b18c46e5a197052b72d988436b72d849bdee9b)))
(br 79
(br 135
(k 7 11 0x7ec44910b597c878f8e91fa5f1f67e8c5748f68788c2411b09889da26505222877eae450e126291920ac574874b15da2c49923284a542a8ca38ae5faaf21a25b358487b889da44496bb488c251aeb1fa96a22129414be43c7c314be3f47b18ae943c46121fb1f055a78fd2fc457223a76cb450e131175831d0c88bdd053b44ca3241612445055cbf55f53)
(k 7 10 0xf922a72a4262c141631d10e4a963118c884891205724cd4c40cee0afd0c5465211f691848a7ae4475da8723282abdfa1da358952e4f72d758465d6465fa952c47c858bf6323f60a812122e435a54b10c67289d2c65b1975c4677072224450e47c468877ec4572445353140998fd4e0afd5792d7587ec24814d47595e5cc4423eb97e8b988c1676f7))
(k 7 10 0x2e69ed70cb57bdc31a0617285598f91033fc44eda785b18c254c650ce262881cb4e58cc447e98a4b4e5454acbf632ed57c1c2060e455f21724e95ef9445fa20e39509449ee65bf44698a2cd157ec460b1f))))))))
(br 125
(br 91
(br 77
(k 7 13 0x1069124e5250120e3afd42423692112bd162e54266e4bcff45d0731048d160a8084451f24828d7d052d9e44aa148291a4a505968958fa46121a4414f2950ff4a91f589b5ca25a8fd3484c14414f7448958caf5fb23079489ae123273fd1f84be49b8ff4188297c7fa0d220d2419b423d1f81a441b62223e064de3e79568891129b9b48b91f4de0a7ba44a79057fa0d7b15)
(k 7 12 0xe5212395096b9097fa0c7287c9fe1235c7b8c33fd013cc5481b943c87920cfe2dc251e4550911e9796c2128f4ac7c6b9293a494c260e23d0911ed77cc0c7ba1a809f21f27923c838aaf522ad1ca2544ac7e121ca236127ea55864548fc248aa121bc5f7ba143c9febd48a7c5891544903454378bf27489270f993e0c17c878fdae121fc72cbdaea3))
(br 79
(br 94
(k 7 12 0x79244ff11183b0c20e1e51311a2bdc0799a91b11a28878e99a93685244226227ca342230fa190d1ee87a2e0c65f1565e4ac466a7996bac4162e3adee3ac619fe56dd735464f31508741e3a3dc4291b076192f08988bddd6fd)
(br 136
(k 7 11 0x2b61d6f77eac4b90f77598a8526e30cafa92eb7b8eb8ba7475a124b496bac9ba0e968fb094a8c33ac8b8c3475093acc73511775c653a0a5cd60f1d0fb151ee838958bcb5727904d75887b0c41e1eb920e7b919254b98bbae5a2e5fa3ad3716675a1ca596d4ac1c919125b5d6f73fe128d)
(br 143
(br 38
(k 7 10 0x1623f532464811ee894ed241fdfe2647f4d9873708920a7f729fab904ac241fd2ae58e8c50fe8ca549aa32b99687598699123849d695033a1c7f839497bae5fa6522a7c8b93f8e51731542484bad363e44e9730722e4b60eeb8c9e47c919728c33ac7bae5fa48c3ad19a6bfe128d)
(k 7 9 0x75a747ea448e9864a50548cc584cdc7e8e53f63a253073e5238491723472a127e995d6951fa759157f8919ff0714591bde1222aff232eb07ca1d8b09075cbdeefda48c34248486299e2aff9b8eb46509212fd1d6849e52a85))
(k 7 12 0x10930c9127e97bac91a2a13a46c8e12f709d75c5c468fe7e90e48882c54fd6183f65f197588ab0d0913a8abadee07961c542333976a2aeb8b8e511a8cc243ca0b157fa148793643e120c23ca55860c70f45c51c8ccbe0e28f0987a2e957590722eeb123a18de891097b8658397d221ee4a440bcd2383c247c8fd7b884bf60e2545f2261ec325e9484ac252f4a5ee51d2f28e46ca60e12b198bbad0b2d))))
(br 107
(br 97
(k 5 7 0x3f91e43d0e11f098892d4557aad10e23c6f21e8aa2e8742843be497bf57a9d)
(k 7 11 0xee9697a9d2221d636ac65a2449d5ea6c3f82465a26c8f8a9caad115809033adf243c96bae5e9d06d72a1e23c1e65a72a6dd6b137c5c47a0e274a38a9d627296a3c569467f818b12225ae5aa32761e5452d27486a22f725a4b5f24b49d8c856cb622eb232e512d4454647498c653afd97a1c4e81bc875ea762a10e9d10556963118489d26dcaff))
(br 123
(k 6 10 0x9b13b09132eb091c053675c5c13b1187a3e415111724364e44662891060e28f9398626d731513a8688d88bae2e2e4619113f5730709d8891f13a5cc45fb3104dcb44d91a9d2a6fd88bae5e87)
(br 127
(k 7 12 0x2c49d1ca8aa1271212950f28493b110f91bc8d4e9191d672a132758a144653a1279e9e5058aaf446566047c648d88cc53a2447c87ca163218c8cc5e229d75845a0a42876ae4f29b127a0a0a488b9444bd3cab4889270b642a6cc52888890a9b314f247e329d8a90d1324ec54288ca13aeb3ca0a26426d72ad2762b1f72883a74589724692a244651e48d5692723d074ec7c4d8795689b3148d4ec461287)
(k 5 7 0x11a7ec0cb320675c5c7285891a9584bcc4a93ac3))))))
(br 130
(br 70
(br 132
(k 7 10 0x27e48adc44bfc3e5ae47c3e9ae4b58b3f5ba8c5c98a1ee7fc4477449170fe519fa48c7df29f2764c622246d7122f73fe92a713e45d0f10aff5398ab310f10e6bd7dee09af78f828c5b30bde2227ed73dcff81851d3f81b5c2066f48bdc5bc7df235d66ad)
(br 114
(k 6 9 0xfb074fc4c5389fa62a727dee1e42c9233cab56ec30f2515124dd471bd234c81e4b67b2cd5ad7112222819e4695688fd04a8c8532ff)
(br 126
(k 7 13 0x23ef710f21e308fa48c1d3e27c3e4894d8fa48cbd1f5bc4c878997b89f13e9983b0c4c5492460e1132f2230f53897a9c3ba229f7bae48f91923e7bd1c59c465e29d862368fa256ed712322536265191514c973072253e06990a3351232a49728b08988a424c646f75388908742ade87a6440d1145ae566ff)
(k 7 11 0x3fc7f8f95bc0ca391b47cde0d737a9c9f919fe5bbdc06f9e8b78fb5e061f291122b909f3c862d2491a0f292e522c309196c3e4de91568f92e4918de9153946d77bcb429c4fbdd7215a1239795987d0d4e26f1108583c8d3e13e795bbdd860bd32d335113259c0c264f6132a736bddff21))))
(br 60
(br 91
(br 72
(k 6 10 0x4b490af45160e7cabc35d5a3b91340435d5b493a4f9578ff0ad27dff493e57b1515a3b8f957c2445d1f3dc894b444c267e0da56d24e98a856c25132564b53d8fb5df303)
(k 7 11 0x28c8a946bd1ee14991a6dca474919f612b10871236b96e2a30cd77288340545475599085b20d4927f25848a4a42e5212908a49b5cb23212f922e45d1f4dc90cbcde4ddae4dc9d96d219fc5536ad0a1a3ec37b841857d1646f79083fe469b0f623b2156646c30f623c9b91b5dca35c9ba249b8ff9091d1f4ad2dc8c96be61295))
(br 98
(k 7 11 0x43ab612f70874c8bd40c0d28723a34a3e931511e43c255aff1f23fd2323c9d9fe91a4959969232475909123d7aff90848c0c3dcb6121f28751b5c6192145509439361eec34a87fc547fc8c6188f43c1d22af)
(br 77
(k 7 11 0x454f913eaf137224b38491724667166877289f32c2aead47c5c268da3e9725699c368fa4757223d6d32d5a878abfc3e5233788ac5c8fc0d0e3e52361891a433f42459c0c47e921a66f157fb5c6190d10e4fcb51225e222ad9da1c9f0de88b0c3e8919e95aff8a9154246193e43cb5f23fc9695a6f13216cde8f0c6149a2a434337abc90a7e46f7)
(k 7 10 0x17a43a124ed7261a7c5989f8a89da7e0eaf20628c3d9f2ad8b986d710930d3e3e50f13f075784c9bdae22a59a0eaf22a9f7fd4422a997f88aa1cb1037acdca996b90908741c598faff8aa655e23e57c740fab983b945c8ff5ec553f19))))
(br 65
(br 91
(k 7 10 0x7ea12a31fa1650a3f49b44af4394da1132f0d742cfd46b10da212af3086d4dab423261909233e4897e92310757c647fa4635c4767e99abe0ee97292315e490fa6b9128511e17e7e3dd5e7f98612951ee28e063f4f71ae47c250a4bd3f3b88911b4fe266bbe57a0c6f70bf0922ae92269192397a0e7bbe55e91)
(br 127
(k 7 13 0x55e2a72a122e4998da0da4499c2e4b198d5c92e524a32e6309b69214244493315162e5a8a6c29cb92662a84c642462a246124548aa455ec5098a6c8f5889b8b97bc8c5c9231541d5e22442a6444af54efd)
(k 7 10 0x6f21ec321272861c6d036b9234fc989af2f25eaf7ba6c15ee5838b92c448dca996bc646b8c335c45522af040cf69156c25eec5048abdee3d9070ba21ed7448d74c4af4ed117bcbd0e1750f24626662f711e57c1d86fd)))
(br 72
(br 126
(k 6 8 0x11f1f32f5ba6c262f95ba8c43c5cbdcee0aa99282893e57a9f2364ad1b7b8d796a9c2dcbe1fea4a6498a92b98a90922ab99188dbdd1f14e5ccbdf2af)
(k 7 12 0xa19173fcf6d71175ea7caf112a71ae8b9fe22f2d1af1f2be128182dcb45cc7d030969f290cbd1b91abc4de8a485fe6baf5ee9b1094b61e5e91540d097f8bd6b898a655906ba2a6956d244b4439a55b097b8749b5231ee74c555ec508f95ed77c8af7481e8fa2bd5b1f15ef9849092bc8990956be60615f4510a57cc447caf56c25eeb7))
(br 76
(k 7 11 0x23212398bdd366d21e8b9ee296a98a8a32cb9b9514665e870fa29e32857fc546b8a77f891b5e324840f4d2ad15e659f4579ae2bd037f9b536e521e51c599474fcbc87c8d5e23eb92463e9234be62af7b89bacc958c52ce6e4dca721e62bd12f8a9379192f59abc2be6e2ccf34384fd2490ae5ef1f12f43a6f037f8bd0e595c0d1f1662cd0a2157a57cbdaefd)
(br 86
(k 5 8 0x26cd223c5b9ae515317b9fe9b8a9b45b8811b536e5)
(k 7 13 0x9f136262a325e7fa467ba6dfa262b729c0c32f6b898d45fe4f85b9ae7bcbc7bbfc9ba5e8e92536fd448fd22a5b8d77ea2430d129f28d0abd13e1ca3ea7e3210a1ae6121512a703b996579550229249262969966144a7dfa1fa894dae45b8ff07d84adc7f8851969b9f6124491132caf5cbf53e1f4a2a42e516e4c5ee0cb4de12751f4897fbf46b8e95b9fe3dc8cbfdfa1ee7d909b536b1)))))))
(br 135
(br 70
(br 132
(k 7 10 0x3ac7589f7b883ab6532309fb590d7bc5c51cc39090729e2613e7330c29f3583a1deef307ba7e471f10e35ca71724aa7dd657d17131478f6877f88ba3c8707fd6d0e9d28c619fe50e2ea7052e6b074deda23d4e7fa7def11)
(br 126
(k 6 10 0x4bd3e41d8613b2f6b843a74b37fc6413b2f4389d6b8953dc21e22095cbe228798a75fe891866ba1a81923808ff41e323fc1132f43af427e271f98a644bd0e4b497c454e2453eb9)
(br 144
(k 6 10 0x10724679c4c80888a9dee23c5162280a7c48a0288a9e0ec309f80ae40f24ec460e04393e792e687117bbac21d66265962cd7a29c7920632d033c8da29d0a9986843acc2cd0f037684f966792e622ff)
(k 7 11 0x207291fe83c04225297b91379827e5f0704f9e5d66b89f5cbde2222675a7cb976cb48192d8c813f4544bdc4be0e4c450ed3457b8a727c878c84f90f591074fd14f2eb10e21d1221c8ca4a8f3cbfe2211e5390eff10e5ea06d72063fd9688d16029d))))
(br 60
(br 79
(br 140
(k 6 9 0x4e9e62bc21ea621eb6bd7facc4e83ea64af32cbd7fc543fd0e2ae8532cb5997098bbac4b5d227489ba4eb978eb8891523a27495ac9732d7689ac243ec4c7697ac32e5e707)
(k 7 11 0x59c052320f112e483911809dac311f445d279c74145179189508796bde224b5e709111969119790d0bd908b996c45ee0952c65b1d15f21e5b1184bac2f41f5d6f717aff889598092d7685c8cb1ef111dd3b4520e1451e3ea561220e76a02af20283b0c579155e84dcfb1565bfc3dd7a5153a41d2a8687776bac5153a2bc7d4ac24c7351d63b4e93ce0e0ed83abccb4c8ff10e8bc0483bb5723cca8bfd7a7f))
(br 87
(k 7 10 0x404f70e23f84b62856a74c707132b31323153a889daeb1ee808632f52224f014cc8c41c878483887598d2b117b9da4444cc1c4cc8e02c319641922479231969bc54b34c84cc5424e998a9b43a53247bacae454eb212c57b84cc34c523c47acc9787147bad0eff)
(k 7 13 0x83c253a264e21e6e91464ec258a21a8a90d10d31af50359a642b4c662a75fe87038a1cf38e862c5c41d0e65bce1248c62c5dd64845ea758621cbd2065eac440cbd93874af58aad16755dd68a927b9986a38bd23292a7b173dce22f58a9d7fa3c264c63898a08f3dd7cbd266463b476a7586424ed1152ce7a4e89588c062e0bd40d6640c59af53b19315fed7)))
(br 126
(k 7 10 0x35c35d3a2329d2455f151ae579730709d5e86357cc444d4e2755f23083a132d10f1114e6baf53a13a48c552341d5ec314e12315578d72068715e2f54f230879ba7b150615ea8232cbd2bc8717ad728cc410f538ac653aff)
(k 7 13 0x449326f132ff1fec30ad0af31a561225451af4b12650a2648bc24988f73fd39424bd2132d4387fc255e634ecd421d464a9321ae75c5c8891176a02c308e578758f6e95387b2628a91c63438bd40daeff4ec648191725e88a1c4255ec37b9091094a88748abc212f7579ae2f40fd131143a75fec5))))
(br 140
(br 70
(br 127
(k 7 11 0xa2b5c7ca1c27c6593e79a290313d2c89f7cd150eeb0a713a538a72629d65bb5d72103150a87599d65393e5351f40c6b94e4396c4f94e47d0343bad3a4ac245c845aa21b572875393e1ae4f9ac1567a215da1ecb31b455a8a1d3222c8fd441238fc1d3e614a93d20ccb26e1966b83a7ca707329e26d711e32d0620c41935320daa720ccb2ca1d3afd)
(br 107
(k 6 11 0x28c0de877ca745194e09ec5d2f3791f4bd0ef94ebac91a0e45e0610f0740d3ae513a518eb91c248391e8f9865b84ec1ceb4365efd)
(k 7 13 0x8bc250e3ad869d080946b384844477a2a7437a4709758429e7091da3ea125c88992b2361bf40d6cb44485af8e51da7e87d155cb2fa5bae0e9f202275d616691d34f31029dbae122cc4fbac9092a7589f4bdfac309f4e84c513a3a7697bb5fa7283fcd6128783a9c728c326d1f1233e536bd7e90748e12b7)))
(br 127
(k 7 12 0x2f48a9fa5c82ddfa6d58a6c15eeb90841ceb57c761211eb12bdfa9522a10e55215fa991ae4386bbe499a589babca719687a993729c8717ad79e8b112128a0eaf32e121457ca1c8a9f2d781831a6e83abca7206d70b255df218a810c6958f9a99655e5e996454f981a1dfa41c61c5c378c6af29c40e76958e665a1dd69d)
(k 7 13 0x1153e44d857c8d2a2bd2358bf411e9d75875a76124256f170fd4d9721d70342562394fd22f034c91725e8b82c5219f9ec6f91c0422ac397bf461a5e7e8438df1775be48bc0d3ad7084adc6192359c3cba56eaf4a8e54c848dae7b1112221f87498c92af9d8cb97a1c2c9322bcc288b0d3b07)))
(br 123
(br 126
(k 6 9 0x3fd092dc4c62684a22478632f5fe26c93ae4ff30e5ea70f92e4a292b09af84ac24b9838bd47d329f)
(k 7 12 0xff14e4f8b90da27d1f48a6c4fbac6bc1e5a226eb11e9b24483b5c23d36759af2d4ebe426cc31f49109b5b86d539a4b990c045386d35ceb4793e0da6f07937d14c311e978afda47911ef9a2bad3a1366b91ead2749f13eeb728628c5899d65ca7e43110857f89b1a49547885444629453e2dc061399ae7b47ab44d95f11e3dd35ae9d0de7f91ea72d84dadc79a0ea727d222bea713a534ae62a3cafa7dd709))
(k 7 13 0x1131e68a9d0f21967944d2f4ecb52129c29e5a0df134eb5c7ca1aff1073ad3e30d6e13b016b90113e5bc85fee5048c1d3e5b92d1d5ae12275a9c75a7e261d683a9cb720e9f0c5a28d2ff9091116f1f09f839ff211ae1fe9b5b94e5b1ae5393eeb4ac241869d2560e26537098a5b57898c32e65e1cd2b074f88989f908bd97b0c4aa12ff53889a6c26cd284a556efd))))))))
(br 114
(br 87
(br 85
(br 92
(br 62
(br 130
(k 5 6 0x1031de5bc5452d5d308878ac1c43d237e96e2dc5bd2dde97)
(k 7 11 0x23a8985ba8e2a5112e5190740cba650de7693542531206abca4a22167e9bc3be2a4bcd4ed174cb0f0a216f0124efd24ea5bbcd6424fd1012027ec2e7294a12514ac8c878874860e4a45bc551d81d0425646859de4c4255fa84c8c4a90f07939013bc4abac3b50f07308ef1da77a1c778ef85a8e2a0fd77a1e83a54879534ee0e874b92942e0719))
(k 6 9 0x20f033b4ea2aab11fcda991fa44dda3b4ea49d0328296a0b0712d4a606eb2e9554b452d2f81d04da910eb2328ec1cea07e9de4e77c8cd641c8394775c2c83adc4b90b9cbf5ae95))
(br 91
(k 7 10 0x4144660aa5c8c475de4254b49e463f4e967c2c8ca124743ec9d2e2327d67c0c3f4ca96903a489728a618c8918488e985d30724e465da2548aba60e42dde20c439d28f1d295222556528aa82186327d81a948a9da7e90b7791d46477c544aa0a8cb3e0640c81a2b490fe3b4c31925a869158eba60ea1)
(br 101
(br 76
(k 6 7 0x42d030978091942e070f21651e0648e0aef0fe3b9013bca0c0cd640d2b2706b3f913485053e92b07)
(k 7 11 0xfd3b4ef1df23088a12698786977a5c82a0624e697eb3c7ea323f612424fb070ef40cb20fa512224864755849d220c8190741881c1d0e598ca748384a9dc879388320e878c88312a7705996a328785828e527d12a519dc0da598ca1ddea51fa3be2a40cef5283ec1493c0d9e40d490750c295419151850343c660ea1))
(k 7 9 0x81c2c9cbf47e9d25084a932fd3ba2c4d874cdcaba5ed741e164e5fa831138089144dde21c42cef2ccdc10e598c9f53a203270776788f93c2c2466993bf452c399494b8c92734bbd2a12f0f26a1ad4a91c9c91a1e4d64efd12f052728a92393bbd32c3))))
(br 80
(br 91
(br 140
(k 6 9 0x1f4fd11576c2c858858619dba50613e8313e953589f9fc43cccfd65c1c28c33d0765a1e3a85865b3e0b0311d81843b2c6b83a161db4b10641cd695486764742160e4bbf60aef)
(k 7 13 0xf740d0b10642ddf070659862290cdc8384b88367c85fe1df117bc8c8188a9ae0e85883a168aa06830b685a1c83927456174f20e818957eb2e6e0918ebfcf791d243fcf75293740d9e1fe7ba944ddfecf24ce44ee2a27715818679ac455073b839152428ebfc8aa428ec1e6e4aca29231f23e85b3c9693f8ec1c569513ec560ae9))
(br 101
(k 7 14 0x3f481869839079aa4e1154b5d7078c849e2282bdc4b66a5264e03093b4b7598e330711f75a0efd0eb888a5c660e82bbe768724e1fca72432721e2a2649b8ef9693793a1e0e1277696c9123274c3d4b0b22a4650f7e9057788ebbc4b91d43475bb6968ac660e9f13507fa4ab3272ae99889a76a9c9cff198390f44d0b8288ea232724f0b11120ea38b31d43a161d4814ec6606cf)
(k 7 12 0x474818ff21f0345c9c9b24248d322061e9a69240e7243d0574c2c4390b48e7210eff748870ed4399481a0a1bc87859fe85034a1e0e10e6985a4621442d0e6982936923fca307d1d533050fe2750ae90ed3fdd69a8ff93a32134757e83b50a7f1fe76a724551d7493616879b874bfc528769bd330b21e22ceb8392710f42bf5fe1326520a4661a7e9da852327585a1d4eb3)))
(br 75
(br 130
(br 92
(k 7 11 0xfd2a69da7c8f87bbf656242f74642da42ef23e47d0342bf676932424da3221ecb24dde43cf71ac4d1969f1ee9321290ac5fb232828486b16c3ec85de4d9090fa4890b3127e3492b217ebfc4a84263e98bf5022628f8d6fd4285b26d2206127a4c49893a58ff3dd1f9d96c2d85b484ae30b2c48490c8dee7f9453f5218f9acfab7)
(k 7 12 0x21c9f1367eb3c8fa1e43d1f88a46425fe8c832e3f092568f9a5fac32427e8919493f40c8f93f95bfe1241c368b648c7c47430d15092463e7fcadd2b72124d9de184910ab9acc281c249592b48ba56ead0d223a81adc98a568fa1efd8488ec3c9b12a36addd2b1126919457f9078c9232a290bfdfa2327ec8c91a568f9faff6192346491bbd9699))
(br 140
(k 7 10 0x40d0f2749d90ab920633e1e990cf4e832e0f234cc844e88fa0eb332d322576b54c7ea06878cb83d1c8fa0616e0f3b5ca1c839324eba465887a0ecb4f91f23efd6784ed36514fd65c0c6586b9dc1d6e1fb1f12b8092b32dfb0f619071d68f8c32de7667bf64695)
(br 150
(k 7 10 0x869c5eea5206952062ddee9121e16f079089504dbdd6eb18882c63b0341e9210d5bbdc2456f03949a48a8b72b4b1888b783848a8ab781ba4286eb9189f21e1e1225690a9323eb781843d1c2563b3b08b7b94358c8e0eb9)
(br 145
(br 123
(k 6 11 0x71122b707ea6c0fc5122b29569fa5b5b9a49920e41e021160d299359366b89f75d0c90922b78a939485fab9)
(k 7 10 0x28a489d6ff1014cc3c43d32fd0fd49ca21c4b716e69568fd3fd7241c80972ff3f44f9fe76bbd3321090bfc4856f013f4d21fa9f20283add7204ed0d867126c61bf43f6aab784a542127126dfe24e4dc36025544dd063bc24997e901242ff3f47f8957ec256e11d4cbfca6c1c9886daa89528bf572b1))
(k 6 10 0x2e48b1325cbac7eb2c439d2484e94c87b93d50d2b35a64875cbfc31884cd474d0ce22b7097e8a5264953a596cf132265ee4a5093f52ac3)))))
(br 65
(br 130
(k 7 11 0x2528c9d2b70ef7b9ae212615bc8c5bc1c94a322dcd640dae2dc2de7f0b74b3c678d28481d29167c2cef6187bc8ccf45448a8b0312b455ff092067f89dc560ee95bab4989071b5d20daff8489b2165bca44c5fb0910947616e967ac4858d75b8ad1f4859fa6b96e464fd4fc8ca242cb716e256b78a8b708598bf646f7216d72f8ad16e859f44ed6e85b5e0eb9)
(br 140
(k 7 11 0xef9199e83adc3bd0e678cf5b88733c52d6f3b59e0e6b10f4bd0e83885cfd075ba3c1860ee910f41d3e3ad1529707439153ac48ca242dd6ef618439647ea0f313a4769fac367a7487a166790e206e99b84fceccf0454b33ba5a5e87838809d33714f0f14b85bbd86216ef0e699c1c958813be764de17035ba9421c9f878874ec276eb4990f31838205d6931d683a7daeb9)
(k 6 12 0x212426aa275ae4f5d30b08584bf4296161df293a53e4a5093a59ecb14a3bc91bdc7ba5453811c6b77d2d2f32deea59489521e12c30757f90e0fb353f53e29c22e5ed721e16b9)))
(br 92
(k 6 9 0x12b0734c92a3dd1611639bf4bf2324622dfe8c936256f75ba171511d4b519162fd458fd6592d85c1c52d262167d4c8fd2126bc2d0ab3)
(k 7 11 0x74adc9b9ee6b996465095bc8c74997071961458fa7f038c865bf47126cd22dd0b11d85cfd0f74b3c2465284867b2cfe2cccf4d92922ae922b09858425029b212951034da456ead12a2066d4d843dd2952ba1b6969b67ac44665e85a0e91881d1c8c9fb2f48c4dbfc8190f26f036bc2d6699))))))
(br 91
(br 75
(br 92
(br 130
(k 7 11 0x146969fa8123e819fa911de8186b65830c7430bf43089fcf4f24d8fa547f8fe519292624d9692323298c7c6b0f24653d4c5024d18498ac5fa852423091f16c7da3e7f23f213889fc7c7f484f20c31f2528fc0c388ca9348ab41de7fcaca5a7f2355c8da422633f83923485fe77ced2641cf7296ef6593f3bcff818931ac61196359fcbd96c8ca62fd0ae83c849127616c4d8ea8e3e7d)
(br 125
(k 7 11 0x11727c7ba960c659c1c94c5e5a2c496ca43de2a96c5d0a49cf749d3c268d651d1d4a5174ed464755723aa310a4abf56228e874eca6848dad0e18c5b9dc7529a58a0a63173f5ef1f06d58847d0f1547696ff)
(br 150
(k 6 9 0x36a3e0da8798c5d2923e48c98cee36fd29645e42255237e8790f6b1255da16def0710a24e8ed0cb39f93b475de49c1944d4389b519624ac763f03)
(k 7 11 0x9094193a970709523a799f9df032422455709332d5b218093d2c4256128ed2ca6a77217f8ff24c4a8b3484f22547f9de8558cec8391b77b2c588aac26971f7e88ad242462a2b47d909217eced1f7bc8c0f24abb60e1de6b1f48da4eed8093d0f24a91f3f91f51c760623e4acec2774b8394b8f8b347e071d23e428ef47cf24ed1f4ac8dfb19))))
(br 132
(k 7 12 0x889970715a4a4e94a9293ec0c046d34d301909212424ed1fa5bfc8385b52e3efd4a8ab96cff1364abf5621fe5163f4b32dd3231467488fbf4658cb81c752b192368194f9384ac74589554aca63e1675712a9122a8fad2a289548d2dfefb20640dfe26f4d122244f661875135373f8f9032069509ba39b441a6e4abf5623fc4adfe932369fc7ccb1159583d90ecb8f91f94c0d5b05)
(br 116
(k 7 12 0x47cfb2464b62ef71eea522e48949446462228ba329b048c7ea6cb81848c8e0e14f31c5d237dc9c12a918f853d5b8ba47277d893a94938752ae969183c7447df6222a57bb0c4f6421227b49d4b8e82be5b24e9150c750d0ad2547d149bd9d5432191848cac1d5232309186a3f03828246a193c75f6ff)
(br 60
(br 127
(k 6 10 0x47d1d7e831d2e429b27a276fdac8fd7b871a59572cd0d214932f6a58e6a190c8c8f88fcee422867e1fa7324606484509593ed2cd64848f8633be434b1433f23b034dc142462a4e48ed664efb)
(k 7 12 0x96a330322a8ca067b9b5210b333e221b646fd20241d23aca4448d1f7e9f6818cf3bc4e63e41bec778fb40cef518ef9085989e4d7ea6d4224e8fbec7e8fb40c81d24da9b588839f6a11db031fa81875455f74948c748fa0247e0a7b91747df6c3))
(br 52
(br 140
(k 5 8 0x9b1033ecfd475363ecfd61a5422f27809f632c6d4a90343546a5)
(br 148
(k 6 8 0x1232791c04469861b54a2b5221070d96bdc43448c9d1d96c0c939ee09548c9c86a2af7a78954763efb)
(k 7 11 0xfb41c4f5218083f56290c9e1a254a583c8c779237b8f73f521939231de7ba0f2d52987110a114a4acb60e819f71d11d908f73f5011429dc86467dbfc30d2188850c1e3a0a5254b1838872c48fa56071d96810e314a84a8c54a255231d7d861a4f010da22b2748986f791891296123157b8ad4744dd3643230878abedff49)))
(k 6 9 0x819f64163a405053ed86951451fdee40cf730a947d886cb5ee3ec5192b2d818ef47c9340e0a911033ed1d205363ec7ec7d861d54223efb21c0c2abc7df632d3b47606951f68e8fb19f039da8d4b19))))))
(br 81
(br 125
(k 7 11 0x11722e4fb5c849731f14211b97a2eb9278425aeb12321ae2fcae0a8bae50b31026a1e3a11d4263e875887d2521fc8d9be5e855cacc8fa2e4e63a22f396b94f27c1fd0b172524c62e1fc9f9dbdc268ed1db4f1231d0fe7bcecca415174ecfb1f5cc5447e32059979dd1f9c8abc5c1a676f722f1f8a88ccbc8a91f4be333b1098f9157bca42ca528c92d5cc5d0a3dc8ec7c43a3a9dcbc6b9099d9fe06a5)
(br 130
(k 7 10 0x2331f0795887319f031d31519e9b509293a5231d081c7e7e1070321563091495094b4a88aba62e2c4a18d89b92b1f079b28599cd4258cfc41949465424ab3e06d71171bd0a23e730d79f9de8523e107376bc0cf62067d23e37a15662441e49a852068f90a499f62ab9)
(k 7 10 0x10933c4065e8ba1635e06b925e9f8ed22e85809de4fcef33e06a510b4050913f33e7645e130352a347e9ee40c43bbc81c5440d0eb31de11977a1e06cf8e9192331b13f8e91d5991d1373fc5e2a475114659f036ba841339dc062e216a5216b9778a0a45090b28492f33e76a50be9d836a1d4a1de7d8aae606ab)))
(br 129
(k 7 11 0x1293a5092e4a69ed1533c4990918420e77293d87b0af9fdae5b1d2938a8a4a52d72570967ab42126bc54a0a1307568f72347b8fe8352bec8ead219f050cf3ac7515a490d1056bc55d2a122a86892c1d155c8455de67c14968cf82ca41fe0e4167e1e59e27e4f77d063a19f05848438fea5079476b240480d24b997c1ca0b3e4eab)
(br 123
(k 6 7 0x2d92949ab49b1fa45e1a246e98aa8483842c5e0249c93ca61a1d25cc5c1074f96ca62afb22a48c73456922144ecb7159494b45483a2a931064da157305)
(k 7 10 0x5082862b3b2dc1482a2a27650c562eab23a8f90a13f053a62afb13641cff1fb493a54242c196792e6830755874c54a57dc9c202779ce4219ea4c2c90c1cfd50848d4145e2a791014252991a543c95f8ea52978858b9fdf65654923e16daf291ae8a99e8fc24398a6c7cf64060e126ad8aae4a4a860b1b)))))
(br 89
(br 75
(br 127
(br 130
(k 5 8 0x469fb2b11a7e9f60b723485374924690cec0d7a1cae230f0932344c8f25cbf65703)
(k 7 13 0x115475d68723a23a797eac43ae3ae9095a769993887265d7210b14ecb63a4b14d8569425c89d9ad332104c8ea79ded164da76b108ed2536adba64f231573ce4e1431d47c476b327438eb23a436ae75c9d6249c2c49d2864f1d74becab9e6142792e481a667a3ccaba664224281a22712b621e56fd5881e6b1264e231d0c3a9323190f2715f88a35d30f))
(br 107
(k 7 13 0x14f41d1f088a3a82a334781a0e2429e973194163e931fa7581625ccee5aeb83919020c16233b8da7c44496a4e6f83858c461eab20a1e4e9416364d5053b51187b0c13e8d956e98383793f1b11b0f8293f43e0323)
(br 135
(k 7 10 0x2230925aa9ae4949da8895b133254684960f11a9bac758895c8ed1d65cd1e060793a55a58bae22ab1621cd3e558fd4b49f2ad7323074a8509438989f71f5cbcc444f2414872252d1053790e855c932c3)
(k 7 12 0x24e9da6e3f5623f52740d322ac4ed3e731e62ae46ad2c458a1e1223eed11f9a8b19da4c9da32464e9969354b519a4a4a9f222439d249d62ab75848d3b7ea4c9d9d69f1e7210225fb4b49a067987ed2dda870919b63a76842c8dfab100b73b499f63248c46d273b7ec157307))))
(br 81
(k 7 9 0x1d65c899234a143879294888f342c243bae43c84d46bad3f0f14a84a062943990b0987846c2410afd84936b18287f42c8195479a0a9ba6d42cf050bf505105223373fc0c2151a0f2857ec3d0e11123637054f9052847ec7c8c8a12360b031fa888ed508a54d4ed46c3d9ed7)
(br 78
(br 107
(k 6 9 0x10a2b30b819ec7f2329181751675c665e48d252071974a344990f24c908fa2c4e98e9be160fe81cdd0f7f83a61eff40d9ea121641c464de2fc2dd63f61eab)
(k 7 12 0x1019e9e4b1212e993bec529d63a50946452d25f707092ba51a2063bbfcc33cc3c2947d9cc465497d956eb838eb47c3fcc33acf23ad571187a7c3a55650879a94c3242748e955c44a187a9c2960e10739c8441ce6e98484260e7349d038c89b5090740d561cc1e4e6ff294889373cb0e1ecf))
(br 103
(k 6 9 0x1031867fc8c438ff35cf223a7981c3cab1fe82956b1086ca493c665e4650f748e955a9435e0648dfe24eff7488d10e1fd4a235ae415364da483a54b0710b93a1ef308d6bc1487a4eff9b887a954ea1)
(br 107
(k 7 10 0x57c999d67e9332f08c9d2875287fc0d330f01c656935690f0de879ff034cc1410efd97821e6e7f10e8ca0a414eb3f66e6f1322651d43c3e164751540d0508d0f27b828a743c3dfea11278394349c75d3e161fb0724e2e5faeb9788d09a52c441be6e53a861eab)
(k 7 12 0x10a23b2f88a1c5c91152aac3ad1d0c2e943a8425e74a955625e74a94eb50855bac3a556a547c1c11a8729e1e14a58d241e64e4250d456ae4251d45692877d8a715a53c450f12f43c0e0a49c74c3c24f1d455f7490ae454fe30915121474f3590d34924ee922a7ea3b3926cdc5890e828e987a9d42ff))))))
(br 97
(br 75
(br 92
(k 7 10 0x1f71720225b1b7e87ea55f6d708525443bf65a3ecfd3ce3e4043c92af32464abf5970f11f4aa42ff0fd6b92308598bf61e4fd0f26c98a3efd7fc14659173fc2d997050ff48e0a71a18fb07752cb64e3fd1f3ec42c1448e2a82cb53623e98a430513e8fc8dfaf7)
(br 82
(k 6 9 0x23e65c3c808ff889a48f9968088fc3df719075c7d1a23e618ec248fa5a659221af0d3891121a4365b293487d4050d4cbdc21a1c44d84bfcf79191f26a9cc5c67a3ef38c88ebfc8cc7df6e9)
(k 7 10 0xf71d23fe0a9909182a1e20b1d4490f8488b90987b2d1e4b48d92b87c45ae1119ba2f053fdd2950959384252b3f6b9213a484bac84a0b231013a533354462e1fa6911223519246fd4ac443ccfd3ca0a232fd4ab2e1eab)))
(br 78
(k 7 11 0x1de44d9f1913e4784667b1741c3c45d3efb1fe8087f7db5c80a22f7109659090eb4399f110fe77b2cf221c793dd01425f6ad0fe24e8775897c6c88bad0620c849318c8439ef3112743bad1b112267bb2e1ea7119424fd13144a9e1e212eb21e1e64efd6787f0f30f232eb77877c9c678674f88a9ec98a2a7f53c3d96ab)
(br 69
(k 7 11 0xef09bc3d969f0e99b9de405ae119256223fd0ad706bc566ef787846474c6d9e772024652987b5c74880a629bc3e52f746a94779ee3bcd711198893918ff2867f3be2af7829153bcd713130a12414f3111374fb2e1ead0d79380ee93c2d2acf14323e1621e1e3f64eef20a7eb5e5a10b11f274ab3c33e4e2544aa261ed7093c54eb3c9135287d0d28f4abbe22ab)
(k 7 13 0xf7126879f675a7c20b153f877c5477bad0e25b0f3ad1e0e620cff05678cf07f7b90567915415de872d99620284b3c6bbec1df157bc1526ad1ae4a5ee25b0b196ef418cf27d1aa514a46894cb48d4287bca5965648aa367711b37a147ba4e0aa70fd3ce1e6b99e22a44c3c7ebadde21e3f5d6cf0f3878fd75bbcd211342ced67c9c3f8cf3387f53c3d96ab))))
(br 92
(br 75
(br 101
(br 119
(k 7 10 0x40d0f9490f14b038eaac3b632466024751983cec21f3d26b21808a2a62969bdef170fd12b1d0fa5691d37c861ef323a1564cc86022adfa4ed171faf32421be96ab3c855bf5074ac8c3ce96262f38791d4b4a5a1f31408f74986f2b6a28aba7c3e4705)
(k 6 9 0x1050959192390a0a21c7ec166245d232424ac644c53b7ec163f0706f8b87f22e43a6c49bf60af7071119759ee2e3ac48e0afd4f87f246fd55835a0b1d0529367b1913efd15652c9de70f))
(br 85
(k 7 10 0x759236bc1c7d8698b84a962829de0e1ed4311991bf50524ea5c1ddf3b246246ef7e88ccfdf648cfb3f61e21c791f66ba54255fab183cb47d86f4fc829fe0e404aba4705141484b1939d70777a4c3f9292943f9faed8791541449e528abb451a0e1f4a5a1c75df03)
(k 7 11 0x4d9bc7b98cb4414f685085415de1ee1ef303f6628582bfc58931828485fb057b851c65057791d485fe931033f896bf494c6428e320bf2b47dfb051463f81345b7ec163f3b49a461fb057f8f72320f6813fe0afd246eb0eb8f9051db1920afd8d9fe2327ec14ff9d891233213ae46770634ec90a33058387ec65058f891484eb91a4d3ed7)))
(br 85
(br 81
(k 6 10 0x32c65c5c85a068b9151033ea625f1033e882a2663131158590b81bacee22687cc489a1687c543686d474369f62b0343bbc27f013ee721b47d8a84f897a249f1343dfad7)
(k 7 12 0x3ac7ec3c7eb5c439d620eed48e4eef20e35c7ea0eef75a4c276a0a5f07778ef87b2c4166e83859978a0c1d0f0313e81a0e232246fd41dd69310598a0e919438a90b41dd64bd2341e4f2d25e1e55524e75d0cee4bca525a51e3a4565f0743c0dde4bc93a4c769f68292f43e1627c44cbd0f7ecb5ae8b))
(k 7 12 0x1fafb12f46e0a7da2c8289b7788386b0de91c1483883d1e0a919e67987a2d3ecb0770f696a161e0b620e8abdd26910de8582a9c1fa8782813249c54df0577877c143ae968ac3d3e21645cf342c3c429152628537c154e41408727ccb358a8429ec878bbec0f64f9271d7d88193e49a241e68e7b82bf44392f4988727c829d6933c88521c9f41c65aea3)))
(br 88
(br 75
(br 126
(k 6 9 0x11f0d22228fc74f29b23e24f2d8888f9e45b21427aae6991bac8293221c7326cf220a43d11b4cc4d2ff246435377f839c8e7641421c9baacde224de3f09)
(br 77
(k 6 9 0x45c485fe84cdc4fd218691d435217f8d74343cab48f808ad0d236d547984c8c8da4f2d22e2ae47c8c77c7e9645c3691d424b72325274a131f9f836db51d4263705)
(k 7 11 0x368691ce1eff040cda7b828889ec3a4f71d87b5c81bac809573ac6bc3dff350d791a7635e220a535cdb2d1af0f819e623c879ac284aa8b7f850c750d1c44a61e2554996c0dd727044c1420b454863a697f91147529529112471d40dd6ef)))
(k 7 9 0x1070f093c450375aac7e94e424f23fc9b828ff10b86a94eb1fe4450d93a6d423f4ef26f0b0448f3117ec9c77a4f0355a2c35e0626f0b10b96c0cd755881a1d093ac41a12fd8788ea127e9032071d77a1cd70439a4790de6da5a6e0aa3))
(br 75
(k 6 10 0x41cef3dc1ee9b34cc4878792644aa959e484f7498919da4d9e556223374b50f270871df3b33e224e4998ba46eb1e625467c8467bae4648c3ccd467bac4d4d24a9353cbce1e43c7f26e0b09)
(k 7 10 0x558ab43bbc3ae46285361db2724f0f2130355b3c49e520ed839fd56a703cbad3e22a8750877a832740c48a130f55a74438eb7790f5388294313424eb3bc8494a265d70f4fa2c20a877b88745dde08775c0c89a12ab046ca626849d70f22684c159ea3))))))))
(br 117
(br 75
(br 97
(br 123
(k 7 12 0xfd2e47e8255fb23579d4294fe7f89ea2291bf43e636c557a0c252919bcff53847e5af925b1511a50e5b0903fca51796c354a3141d49991bf55e9112a4b4e20e24192b237e841cb48d2129693a6325a063a1cb612715287d2872d2128d2227d88dcec9991bf5729f14e0ff295282aa9bcd54396996a525a47d1ab90e262abe121094e94e10b292870952cd6230f)
(br 116
(k 7 9 0x48c7c2862acf25b17048cb5150918da959efb0af4192d4f8fb28e49cb5174892118a2be6f1509f4a8c548cb63b072324889111950accaf90bfc7fa2e45d1f55883c74ff578ab2bd8a18aff0c591b3c216331727c62a454b09)
(br 74
(k 7 14 0x25a9cc3c475199ca42ff02e66a47e329f2465b07094c861e1429f96921275197f89d7dc4422227e33454e8cf47d1796be44f8a1cb61e09f839fe15e65c752d063579569d87d0ce226e23e65c7511a1c3cfe15e11e6594e18d5e3d30c7455a76321d49f468ff43c8fc748ba1f2d21eab11d43e721bcab23a7591abd8b09091c6cfb4659e2ac2cf099189f8cabe3e15e3ee1247d278cc760e4244fc65fefd)
(br 67
(k 5 8 0x3e4893141427527e0e24307444ed4261eb30a665a1e18b2d275093f421f538e89d88c860eaf)
(k 7 10 0xaf0ff8c87fc65faa110746848a1e4fa36127eae43161211f5cbf46295613f1f5cc259e23b3709f18d3b192e5fe3b449431cd53a1354eabe3b0987887acc27622ff0b35087fa3e8ba7d3af913a3a92213e9d2468fae59e11f4fc65fefd9e855c1c4acff2ac7facd3b0911b49d1f67a0e273192ccb97fbf64279)))))
(br 89
(br 127
(k 7 12 0xb9274b12643a53a4c98c848a12767a43c83c66421432124a88a3a4ae3290a744ad378c98b09749212329d09ca770d8cc244ae32fd589d48a831c3e42222e918a9aac457c3e12ad21213a8aa13438791f0b1a4a4a5cd0c589d290c1e329f)
(br 139
(k 7 10 0x2862a9093a31519849d44453574ab4428f2518464ad31cb562454314df2d445d2444ed13a7692d275d26f2ae060818ca6b2d446130f0b99688f88d969426f12d7ca12813b6a2292749732d22a2e5464b56274bec0c6b12e65b099a896a1483a74868e94e88d5cc26329f)
(br 85
(k 7 10 0x2428489927447a3eb18e84b6227922309222e9568ed1dc234f2848fa4b48d5cc453f071fa2234307988a7e0e4847ca227925a50e12b18fb5c13b2d40e3a424274e24b50362c768e28f099a8872c5da1626d22a4d65a5888d5c9e415b432368f090e92fa76230f)
(k 7 12 0x4550956c1c8391541c508f2fd8fb5c4663e0c5a3c7484a8ead83846cb48fa0647dfa2bd2d83cedae930b98c88484e8aa5cbf6331f6b82c6132909da497335276fd28a445ae768b946911222b1494b99dcb48897299818c514e9c5252e4b19dc660e44490a5aed26b090992e5da4a6128d0b94960e4a51184d4e1e9f))))
(br 92
(br 126
(br 107
(k 5 7 0x1ee57cec8889dc45f64ee329f20e0f2ed4463eab12a4651f46dda48622cf)
(k 7 12 0x3bd5f2312357bfc48e3eab12d9392d8f89523e8cac646cf1237b848d26af7f8ff3ec9baaa2c5214268f2367a0c46d9e19f2d7c9fe126a706349932af12acf2ae46910f7888cf8da0e33c76d1e3e47c2669d9e41c4f34767c45f644488cec4ae22ef41c9da86ff8c88c9acb115631a54588f224479254b15784a94596ef0f25892aff2ce254308f3558f91142521a3b3c1e68a4abde469f))
(br 132
(k 7 12 0x3dd0f35cff162cf21e6baac4a4b11af43aad347f8cf242ff419af191ee3c8ab3f8ab8c9f48f848d7e2e242916790f35c6baac268b11ae4d38a7e8627c4993e67b5e6a4848793eb18ccb47c89d8c69f2ae861eccf2ad36184799a833e5a6d26a246d71aea1a3eab969c491a5a2ae6a7958ab44a9111566793e4d61f29908931234fb5dee8d)
(br 118
(k 6 8 0x43c879ae4659efb15f45d3e282a3aad3b6bc1c4960643c67c0d0796a44136fb6784edaf07558d711f55c3d4715)
(k 7 12 0xd71f48ccf43dcfb8b893578636b8ef50cfb6789b0d6ef0ef67a0e43ccf7d87f235af6315e3ed3e21efb558286fb55ac5ae713ccb4518d745cff24c9f7b81fe77a7cab3ecf46bcb4678adcd4ef4f8ef2967155ab4f31520e9189f45c1e55acf0f2ab1568d8782ae0f4319e8bbbe5b2108319ed719e47c35cf4a33de2e91968af33c91b5c2adde2ac9f6ba8c9595a4f857cde3193f236bbde2af9))))
(br 98
(br 85
(br 107
(k 6 8 0x41c908f30d0798abe43b41bcf293938792560e224958fbf42be0e4a457cd61e25b294763e0e27748447cee18d5e950afa9ac64709)
(k 7 11 0xfacf45c3a4b12554b8f907578af12a7d67c7481a0e154793bd0724648d62af7e91d2c42c646cf23b0724717849d48a9157ca1a8188eba60e45c8ba06cf84ab49091d3c8a394b034a4254892765b1d48dd2474474f32176854e2e2547191cb448e4245d23749dc589d2948b191abe130f))
(br 87
(k 7 11 0xf741c41e5241c83c6676931ee879ae212d70792c5faef49c8c8a9f24747515af90832554a58945254eb09918438f721cc70910e28325474c6e98784399c84a427526e9da564ae1a4752b91a0e32ff1f24248fa3a4351f94c0e5a47c48656ff8c890c6490a722c4958cbf4908d72ae8358c2646484b11e494a323cbb490ba421e42748b5a468358c261ecf)
(k 7 13 0x23e9310958c8c81903908819e61a4b449c54ff74849c55f248c9187926c7c96c0c48d2293848232ff9088396c345692386838d155d525398e9198186b9f691c350a20c8909a792165b091067f87792b1f233038ebf562cf)))
(br 101
(k 7 11 0x91424fd43c20f2d7ea32445de8712384a320514ac8dfa27719839094661e25b3b246f92228c89591bf5de9f1362064fc7d0f8c8299e48da468c9198fa55facf067a4619e7b26a9f1ee83a1e5a7988848e429904f99f1196a46798692322e6789f2224f91acf21cf32d19e137170f248b3e5a91c55f210e83ceccf0799ac5c67c3c4862e67c8e12ad)
(br 126
(k 7 9 0x953fc4ac8c578af8890914eaf9187dc443892a4250d53c8e8e7521a8c9f67f8af15e3bcd35521b4791a0c8da3e154af91a7c2751b3fe623bc958f88dabd2d47e6e40c1e64f112228f95f23206ff8c81f8d31140d1f4ddf71d)
(k 7 11 0x11909b4e895d15398cbfc3fcef908554643c9368cbee5a26cef3a496c653b110832165a4644d95b1b632ff90c3410717113379681f63f3cab46ba7486a14af3888fbeca39068e89d6b87956c8c8fa2f2d4d81e4751e8db0d14a40caa368f31d2744e94a2744193e81106a58bcb63309)))))))
(br 87
(br 85
(br 129
(k 7 11 0x47d0f21f2f21e25b1177a1c42c7ecbcef48833ab30b02e523597ecbc33bb67218b2f42ced87cdc4452905cc568662cbe1e12a564f2c58ec1c8589d62812a7990b15da42cef09b3bcf32d1d29d8892d20e918690b033a548396b161247c489db210ce419232d0f24cd05fb47)
(br 138
(k 7 10 0x1390b93bbf448c9194b0b9ccdc31672474917e8a12647ec74ee13a4c9dc874fc7c21df23e6260f337476464de16ef17277c3c4897a1224eba4748a15058a5d27e3a4642949d8ca1c2e622793a61f070fd3c851be47ea843ba74a09f24e926919e58a28c7ea4572d7)
(br 156
(br 126
(k 6 9 0x2475711391d1c5c84a9d4835891348cdc2474789bbcab8951e4919684a8795c99c50932075ab8f52a779184bd725e99cab97a752466f1f09b9f49b9e63e1724d31626d7)
(k 7 11 0xab879244264b12e4f22e5230f1222c4b93cb5ddb0b0bd85819ced9b9236bc2d22f9246a387d146919b83c89f3eac4ae8ce8c9364752d62a544b572918f8952e4b10614a88751d62c58786342c3e89b3cac4308f223a790f32d4ab15af09))
(br 48
(k 7 10 0x8c91d465d27ca742e5da869110f30d18ae983848c2c4fc7cd77ccb451cd78583caf462a168c94242d230d11d4a9224453ae983c844dc4fb5d062741dc9f8f8749c51983a558652ca3d3487a475d12b2d5c8839236ba3c8990ea525a13c574bae98ea543b90e44cd743c35eaf2341a758b09)
(k 7 11 0x4dcd74a9474dc4ab5cdb0912d859fa84a44444f94e8f90ef474f23e5226bc2c315117492218ae921677c44f3079690d908910f248c7c4792a48b5c4b5724e93741c4da16d75884991eb125a95077ab9d29d628f6134b)))))
(br 80
(br 126
(k 7 12 0x14910e3dcdef910f030f7619133dd1f4bd0f3919677a0e9786590688ced2f4f843c7d074bd862c48fcf4958a79dc842692a2153941cbdff1922a455f27688525648907154e4b397844d3d6b93243d24455aef925f39859190cb90c0c7ca3b151ee589214751522c90d050e09a8710e7559ce5ff370990f761be453a57194293729cf74762a1ee6f03c92a58cdcde4fb2c9092a9794e265217bb0e7323)
(br 138
(k 7 11 0x41c3e5199bcbc9f08726e6e21ea78cbfc6b8a78793928c790d737ba48795a879bc2c679ee4ddfe33d2f20eed3fea23dd3612b67be44fc1c41c874fbfe3248c91a6eff77b2c4e4319e6163ddfe2454a0799bbe59e232ff27256be50ec523e0f33729dfe4bce98387f9dc87a1ca741c27af93c90e74cde1641cf7067cf4879b9377bbe58a4dc8748427294c3e2291bdddec3)
(br 78
(k 6 9 0x2172111d5143be963be072d3cc448190720f03968a5c3cd741c4750fa5a42ff76c6440d0e67ba421cd78c829c8785b0e5af9)
(br 66
(k 7 10 0xc643cf5fe27b0b217237c885a1e166ff8ccf62214eff43e1b39021e173d74820ccb29dff1986862c3c6b9ff1976c8420719949471bc8ca952342e1a4650b3be2231497a7635e17197684f987191373bd866bc2df32d)
(k 7 11 0x4f51d5152320f372229e8e98e90b76865bfd0786d2c88a7a8e88cbfe1b3910d3b5325451942cef4390d3b51967c0c7ba0e4dd07858c320e9f9d90b1ee77c450d216f9438f96787788785be67221665a1ca39aecf81cb442df28690b1fe91c3485a06ed90861a4685c3462a1681bb44f54b85be65a91)))))
(br 135
(br 60
(br 138
(k 6 12 0x8717a2f50e67a8c32c71a18cf9a9de227353bd7a33cbd3bced5ca7c2f6d22f4658e25cd0cc53be82216ed9c9d2910c608777d16228c8cf42dd29d26a919da42dd299)
(br 129
(k 6 8 0x769d2ad1c474d4492a1a51539a185ec858a26e43a7632ff1327686ba549d13b1988b3c44421e4aed9c93d3a4ed909473b65b0b)
(br 156
(k 6 11 0x41ac476a647ba1276a5430e2244612264bd21c90bdd377f9fc265ff19048b3d2384b144853e2f50eef14651cd74a8bd7484ac7443ab45190e58cb61212a631d487265db0b)
(k 7 11 0x8c9353bc8c8c3778f623451074f91e1d2bd4a8ef3b45eba53b210fa1d49f569454943190e67cd53a4950d1224dd3b1d0b14f92a18cabb3d3b351ec244d4ef88885c644f8b99aa328589d77c465a3a50d3b4a2a1a9ea6a8598abd1de74a1a76d2e421fe91a742961deae6321c95b3d3b350cf9ac3430ce21c4c5918c52549d85cb61285))))
(br 132
(k 7 11 0x58b3c873889d2b4c7351fe2c646c526f0b0ff6285764a8c976162b519388b12b61a15d85986950e29f0c667a44465fe3164685a225ad254455732d9e9d1ed2c30cfe3fe32244c316323628ad137aea5a951623a67e6d0c66790e96a46173904eb0c4e90d18d62cf9a867c8c4ebfd8a0c69d0b19bcb61685)
(k 7 12 0x2b49499e43a5433d2b0318a06333c879cb15da10ec574a44185da33e063fd0b11d485197f99e486174b125485197fa170374a74254b12f6522f4b19c90b5c8c57692918b398690b74831bfc96a730b12ac38ca145694a4884350aa524652186852763227d72314cf42dd315)))
(br 103
(k 6 12 0x6b1fad712f6b87ecbd3e7d0918daa735c9ccdcff8493729d037eac47f88ecdc43bfe12a52427ea544ad57848774adfe2af233e45567f0b0abcfeaa32e56ff308d78a89da56ff35e069d)
(k 7 13 0x275f27eb0c254b9a684ecbc1849d3152b4d074a753f3b3b8a5063339f44e9633113ae908e33b166e3a4b15387ea548aa949ba7430a2ac543bfc9784eeaa9d255fe4549789d436774b4f89522a9d61973070a58593f40d262463f65e3f502932127ea7d72d7)))))
(br 78
(br 85
(br 129
(k 4 6 0x4742250f111478e917849f219d62cf)
(br 138
(k 7 10 0x1fcf24258acf3bc1de3e8ba7c1f7174f8c5678518c5217434bd0ef977d8c7485d3a60e1f71717b074f89b9e43c9d284b159e48d1177c740fe77a1ca307f618c3779e622444c574c3c8c92f22497a4dd23c91f2332f4243b91f439233cbe58a1e43cbe57ad7)
(br 147
(k 6 11 0xc30b38390f77c445047519cef232a78e8a12f522282772b2a09665e97ccf1419792a485413c9bc59c65aefd14e6783b8de790be3ba8daef9)
(k 7 13 0xd7444e91433150b18b1d445d3071de6bbe414e6767859a4dae19ec53bc2427cd711347eb2897e90733c838ee43bbc3bd0615783cb4fd4f9073bc5190f2d87a26224b4cf27ca2c444759e3bd072af1f4f8b36bbf63233c858d78c9194852d8e90f27e23077491711377a3e8ba7c44d0b5e91747d234658ad77c91145c3ba230f0ee9f22e918ee246599de3e49b5c29cb6498e93bb3e1261))))
(br 80
(br 89
(k 5 8 0x1371194547ec766e2067cc5c4b6da8a9d30ba49bc748e9858878399be3ae97f986a7)
(br 97
(k 6 12 0x3c99c889f22168c89ecde2af96781274c57b4587a33110f78a8672b65a8cbe5de871de8f0f74483de5aef7c86792777a1e8707fd2e3a87a5632a7)
(k 7 10 0x33c88a1cc522223b197f8888597fc65de233113dc4ac93c7632ff1ff0f47877a8c9b14b49e32e967ac44750f7f888bbc7ea2aff4392f3a48592d8b8878abe5ae0ef3c9128726c42d278eba488855146918a841a8c9b96be59e095a630f43a2421e92fd10b49ca1a1641e4f0f8887fc9d0b8eba433cef96839c9d15959156bbe54ebd)))
(br 125
(k 7 10 0x25f1d3e53ebd1154988a9c4832349792afd5e8849cc8322284a6d62cf088cbd1e41d3e425ee19ef9079439ef0956844906455453ccd48d3e4fd5eb0c8789e9e4b123a93ba5fe235471114bcf2589d23a4399e69307088a32793a4e6445190818ccb50a8ac5d3eb3)
(br 135
(k 7 12 0x20613e67c24ef13e67c6596b1314438ff31453c2dd2bd035a63694662228ea5c446794acb21612c31090858488788a9d8606161a1c24f111ff2153ba57a25b1914627ca78cc44859217fba4859fe3a62f0959a3423e42596b1115659d2bd4f833e2284ac4bd518ef11f32e1222e9f24e8788ab586096ff30c85b5c8a9258391784a7d6679)
(k 7 9 0x84819e12f753b0c8892f44cf77e9f2444f93a54e3e5aebd083a7c4f90ea76191729c7f8ff4262e83a7c2fa5e57d174bcde3f5074253ed759841cd62228753b0c4791741d3e1fb1122e7e9fecb0fa479af0367ac50719)))))
(br 72
(br 85
(br 94
(k 6 9 0x246f922a2263afd22e9687921e2a089a0c4d1526ea08a0a5a89acc75237ebbc4860e42c8992385ce4438f3157c91f2831342c90a3e506268acbdfad7)
(k 7 10 0x24676cb4879dea70f6338fd3e4ed96b3c4b4de918ae8cfb3a7f2d76b5c23e5d97849dfa5d1fb4708e44cae4a45b33bb59f03044d1f96a46fd7792f2124bc3cc8dfa676790b3e5154249f99e8f88b97bf5ae9306f1132d67877a2e7f21e939437793f839bd4e297093f40f2ad6794e77c54679de3e64e8acb4d243453c9c19c9f9bd4e67c2cfd1077ebbd42c3))
(br 80
(k 7 11 0x8712d10f157cb3cc504ddf2f7499fe3f47ebbcff438f93f53e4549f25e524f94fbf5ae4f449e2e85cb4a48cb9e9f61de9328e6f1567af445c74c1d1e4f99e4548b98a77a3c42df21de938a9da8756867a161377bc55def90f93bd0e1eef94fbf57a47474a4243c341ef298690725b0d74a3433e5a8792a9088ecddd30b2168bbbc9c8f77cbf54ec3)
(br 125
(k 6 9 0x42445443c2526cf19e51845daef90f3151aefd4faf422abd4f85ea7c84a2a8ba6d9eb908a99d9e478f9435093b5154388392d93a3d4a2347eae47ca2a23a957eaf53ec3)
(k 7 10 0xed7ea12528ed1270956b3c4db5c3e4fd1af095c8fd5ea7c848ed126fd938fd424d74284f212f70ff33e12e9618f93f4e965a9c32cbd4f881996cf2e4bd5188f21276a1c6799647a945ea7d8608d3b62e67cb44a4ed216a1c265ac332d4f0f))))
(br 85
(br 107
(k 6 10 0x1f4897ca1212d4fc4d2722a88cbc0f230a7cf6464ef1f7eae48a89323ea57c823c5f3c9213bc9c50c4c12a7b9f8ef1f7e9151474a9dc8aa4e12c5)
(k 7 10 0x45c3c9fabd10e5c879909177c8ad43d2d14224e27df2873caf48793eb98a92f4dd4713225a4b449274dcf2050a1e72795ec749f7ebbc25b1181856c2e120da89067939f5fa40c86843cf2ed81c845295a15543150f2449062554733bf42b66e8ba2a49896c5d4781c258acf))
(br 125
(k 6 9 0x51d835ad3b222869da3e45cc448c98a859682e4fe62994a11e62b1711743d2f4392f4983c9fcfd12f7e8fe3ca4c1e622277117ea7d72d7)
(br 135
(k 6 10 0x5ea34629725e888af54315090b159e778bd315ee25b11454ed85a143dcef8ba1613d4356210b9ec457b03679e45985c886a156319234c58ba1623a20e16b108d8f88342b159f09)
(k 7 10 0x3e4df170bd378832b50ef7097bf57aef1118191545df27e98ad70873c8877c98a3e4819f2858939df03439e57a12785c4562cf2160858bcb433c419857a56c55f23bc59b5dfb372124254e2e5de103207093f506b167829d42b30836791784ac4424fd9fa5e4fae5af19))))))))
(br 87
(br 126
(br 85
(br 129
(br 124
(k 5 6 0x127899054b63e91111122b793cac97a6e4dd13938ed2dd2d44e3f39)
(br 103
(k 7 11 0x41482a4c19c339dc474f2714bac4388cb349215c8830a0d1e72b1292476329cc7c9218b271398ea4e6f23a51d969cc7cf2951271631d8c92723b070ce3bd1c973ca7487877476829911d6585d4b5055c825d2a35cb45cc163e91)
(k 7 11 0x5aced4dc8e9138789cc763f47292a0a728c919a394176c9c8ca725c9392e522b724e8fa422c62247d0f828b90792e4b78fce45c922cb8ea5c6596e3c8a2a3a794e82de8339489320fb3743c97a3b1f5cc5496891121436b27926496ae65e1732d504564b1a38b19dc663b07)))
(br 75
(br 135
(k 7 11 0x38932488994e90e2e44ec445c93b233ccf48e8798883c9bd5924e47e3aacbb5119c86f13a9ec45960f25cc753d1094885727a45274713cd6646951593c8cb0f295c8e12489324c48ac4498c8d73050f2139368e23a8f311ab836c64991e682263119589ca127515b50d2b849c44258a5c9e646b1)
(br 131
(k 6 11 0xb9091091939e647212a69da6624f1d65880c9d1d03984c840df0127c319d4f2405235991a5491923489322451d2a69db5d73050f227d72b1)
(k 7 12 0x5bc151d4441730548a02414288ea34a54b18ec8c254b1566463a88ac8d232710e48d2a26425646918287c9e52d07958c8c172aca3a95328b14cc6435d1d3c9620927d13e6b9e5724c8b948c16f620a12a4eb2e3b531620fb2b4ac8c48d2a589327512ad725a918b748e0a912d84f93a8709f829f44a9624c9d4475da9aa224749f8289eab33920aacc7646792462e4b782a46671f)))
(br 138
(k 7 11 0xa2a310e35d2648c9bc453e7924635d2f48c8e9af493483acad3935df24743e8ea47daef93ca844e49f43cf223a80c9e4621e4153e7d1466d5ca643592f48e32509321ad1f35c30cce06367914514f9ae7d0d741e824461e91c74f29d085b5c97a3a4bd3b7cc7cf22dd3916ef9508a11f22de7279918b925e76a4739879135249909fa4e6f89be6820ba4996f4916e6bbe44c4fa32ae60a91)
(br 147
(br 72
(k 7 13 0x1d52d4bced141a388f1d56e264b9769b45056e21ea09964ed4c4ea032f42eb2565db070b785890bb4b78e91d272ed8781e672951dab996865c3d13a0b3c5093b42e5a26e82f91364e5092e4ba424f92783ece4b93e4aac252a4bc572127c93cef35833d1d80d6433d07ac9f3411378589d1aca189ce4276b30909b1d49d0e6aa4342486b209091cd54be67c84f323)
(br 78
(k 6 10 0x21c80a1e77065c0491c760e790ee0d67f38833e2276a47193e88fd1c8ec1c3151f9cbe462955464facf0fb233c99c1e536508fa4a8ee1e4a1279d43e84d8fc6b51cf2d7)
(br 60
(k 7 12 0x14142c809631d0575559cc7d2a4c87d58bb4a0a5e42d35504cb8090b6b8ed2dc509625d8ec1c628ea254bd3149b9d6721da9526e50b14bd6bbe4588339ae7d4c90f09e752826715987a82d715713e3e4d4b785ce4cb4ab3c4f52a4790b45847ac4992224768233eb2958085652a77b144c93d4ac3c4ac0496284379362c2aac863a5755584a54ea23ca11869928e8e907aa9da4e50f9e86b80a54cf23)
(k 7 11 0x2c422e0ea10d658a646b8ea7c88795d55602770ee75918ed42d2f3e4cf0ee504fb23338a1314388fa3d1d483b5d1695023e32755891941c6b9233abe5420ed339ae7d1d433cfab14c95440462a02691ae48e02b94a86721c8b24c888ce5561233c3b8cf239c835a8e678ca556251d233b427298c3c98a4323aaa3248c8ba0ac5326d))))
(br 156
(br 135
(k 7 12 0x11d04e9334789ab258947566161bc36ac65e0dab188cc4479223689f23cf22c47942d1615759cf22b3389526442cb94a9424c8f4ef2308b5893a23eab9f4774c879314a29ae3911f35cf22b4a84a99c97b5d22cf)
(br 145
(k 6 10 0x22e268fd1c5663e2c61232e273704798a8f9e52a508b94f43eb3d22b70fa2dcf33309f0952c47a671094aa267509f2b858c2513339e4158a12641d4b6951e9de3f57)
(k 7 10 0x2c49d26496a4444dde0f63e2162c63b1f216979aea396f139f9b435d378592f06f6bcde262224fe1613250d7627378fbe49b8b70b131533a0d1c2789196848adcd7a0cfc1e89e274992c682106d72ba7d48cde262c66d1d47d0b1a6695278992b295ab9e45ee1615cf296a463ecf)))
(k 6 8 0x2e5091733111323b1f0798fae52a26f131722e60b1f48b3c246260759ba463ef9122245f211699d1c849598ea6737111a299f5703ac75014a8cf48adcf323))))))
(br 75
(br 130
(br 101
(k 6 7 0x19e831870f06b3ca7c2491f26e6f3c9d4438756191d20c755b81be8a794fa8443d9e4ac835b8492548108ac7d0f359e53eb9)
(br 141
(k 7 10 0x43c62883245729304a9230962923454931024d2c5729f083588f94654241d114f52a1f424d3e48c7c0f29f8f9ad72b70f94654247d321a41d4df072130f1220e2c51353e3ac7d2ac321226f095889121ec3474d74a89ec3c24cfa40a7c9135d72cf)
(br 149
(k 7 11 0x918b49d53d7fa641273b23affa489535c9fbfe324c5f20ea368833cac49184b142644452b0987899116957fb0c3c8795084186b4ac25621317ccf522b70ef206d71aef7498932631110288cec7bd1d3e0d69f0917b9094c61e6f9188327a9106ba1a7c51cd6677f88509332c7c4fd267d09e924fa429213c9ad6eb9)
(k 7 10 0x3fd0f1210654fc76a67fc1c418992e53e8e93187c8c30d0641e3a213374c61e2e4cf6bdac2442e63ab17f953266ff0953a923236796b18ca3c0ca3a3a3e4b948c8d6e9b20e7f898a7a9127e461e4a2a669fa463e2dc5ba063fd1f41d3e6ba38b940c5bc7c5bc1e3a24daf3b))))
(br 145
(br 123
(k 7 10 0x21275084d0d073a9bc0e309359169f122808809e4f98d8348ea9545b0c0ea80a6d622428350888ce4f913695c252ab70834049f4582c6ab318d8932dc9f24501a684185b48a4c809de95adc1c4d69f9dae4404912d9314589f244d60ee5b26280a2d8699)
(br 88
(k 7 10 0x83236a6a769f0ff126121ac35bfcf27511695a362169a24c9f9d835a1532b92568d86d0d685a686d1447798c42c04398d69f9d85b0d2248ef484f26b13977a6ceab71063589c9d50150cb74d94f56c05118cf27187d0c534588b4c4424ee53c343892ac5121a7825643473b9ae36cf)
(br 144
(k 7 10 0x143192324a923090b74a9226909f4aae418d012456e2e491498ef4fcec0d7190d64d9e53a26e4189f779e5421247fb0c2d879358ef4dadd2a75122136659e53a5643ca32c52366b4ab3c459010ca3492b8cae4d699)
(br 74
(k 7 11 0x32c5c8b9358531093a9ad969f2128ca724269a32c5b9d9194e5093ab0c658b646d27358c59d8b946435c269a4e416eaaa6c24eab71398fa32cf1fe30c80adc878ce6f196514a6ae4d69f2885ca7c8dadcc613637a3e793a835ae48c86f3e91b6290f3fc71358cb8f9e59f3d16e0f2cb4f835a7c4886b3cadcc630c84a44359162dd360de8f93d96793a869065a7ce232d3a26b1b9b8cb8f9e59f59)
(k 6 11 0x119196a108fa1e7fa7ca227d9e42ae45ca4480955465729909b937659d49bced4222ccb11b4993f3b2027f8cb22cfacf5c84590f8dacd3226cada32a290143cef33eb31b19e4fb2d3a79)))))
(br 135
(k 7 11 0x5cdac8486b5cc6c0eb1d4ab2c848444873eae5175310e275ee2b31b20e8d87565c75114ab0c17287254b58771aca71c63ab14586b2b295131ae9318eac6362b29d0de3498606961cf6229565b3c3dc952a6b5ac5160d6b9222792d6a9ac484bde56ff)
(br 140
(br 127
(k 6 8 0x1622c5064fa2c4dd0625433ea6b13aa6c3597d5a5659c85b1cc90cfc90c0d062c5214fcec2746d1550e4c8b4ced533a94754c3a93f3b0fa3489f5cd36432b)
(br 157
(k 6 9 0x9f24e81c046591f6191f6785b32d6e41d1f4fa543bcd73b63619ed78189f13ed78fcf44e4ea809af2111f889da4986d41c1ad0b0123a1acf2755b813cf2b706b81c459e46d3eb1)
(k 7 11 0x22d2b1631b023a6b8fd4d963be562c41adaf3d484938da7c8d858cac58c6ebe27af91731db589b1df2b0754ab2ea6b712a254a3be51d8381e53e2229f4ac6c4ab2e3ec30956582c63ab5a2ccb819213e427d2a58c4636cf)))
(br 150
(k 7 14 0xb9196474ef3de563e4b98da7c8faa64ac5c9224a9631baf8474c6288d2950b18ea042e636852469ab707cc6ccb8f84fa3a9583827c918dbe5eec31161ac4f8b98e9349d6591123e7bbe6568704451bb49e56e1f31b7b8772e60e41cf71023cadc4298a9321d22314b96b8f741c3ddf31b4fcec1ac5c9228eb2e061e448c841ad226b91f4fa544fac636cf)
(k 5 9 0x32c8d93b65a7c4d996474b4cecf2196ada5681c46724f5f2b7088cacb61d5213dcb14d916ff))))))
(br 80
(br 89
(k 7 12 0x48c42c9ccbd0f0f35c6193e41d0b4392735e320798ec1c134de46d3ed782d241f29ccbc7cc1616233057f893a3a791ae4e65e40c98aa2d78285751c2c1d4f2ff4c90f0154964d0aa757fcac4747525cec8e8fe47497ce49a4bc9cbe4793ac2d0e23a98c5499bfc3fd07b1cec26cac276798a826cbc3f8eb3b42c6d3f370a34150228c854c82149ba325595bfd0b12b7fa5e2652f85c3d0ea7)
(br 124
(br 91
(k 6 10 0xd712b9ca0c9c93795a1d050cbaba2a23665a7c41616d74ac91a2b3928a1409b2b4391351495a16d7829e44393d13d2ec560a91)
(k 7 12 0x989134f5394c66e82c2c4196995bfc9c8ff22b05147379595d4e51541a1c98882d8c4153b4d9173712f959379da1caa9f081a565741e161e48993d91ce5fe4dc3bd1f3a922419159bcec9ea769593940d159bbfd0e0354466f131238ac14989234889ccddff3d4fb2c93a7a28e95a15278990747c8fcf48fa36f796879245274e44e64f3d196456ae93a73130b61d53af79188fa566f25648c8e0ac3))
(br 131
(k 7 10 0x2464c61e9918697897c9e163fc85a366f2dccb82840d2734b2e6f491fe22d0e117132553e20c5b1071b1279d9ad6e48491a369dc148791b22ca28525e8da7687c548ec9d8614d7fc8481a1e8e93f132768a90aa9c159719)
(k 7 12 0x10b3110b211068f9de55cb710544d2177d1d2b4292125f1d93c6432e4e5b9ee1577fc84779feb1055516af1328af7be89b16c41c2c4eb0e5f390b79b897a830f48d3243cd727c4be561872f879ae311af218c83fc97c3d23ab8cb48deec32de7242cc32161233b5bcdc4bcf761a162d6a9b0d0e42e6e30c9f91ce41a49f0a787b0cb79792b91c6429e1e44ca791a648715))))
(br 130
(br 65
(k 7 12 0x3fccf8ad2428cde35d37191e434a2a8513684903214d248d0733c679cc2ddf267c0c853ca543e4cf818f99ea2a19e19e6b96f4f3de2b494258a9112210b2311342daef920642b3e7a0b7429ac4889342b5c1966f1e53e49931489f62ab91099199e25495a628c9b48393348d9e793988cb3e060aacdca2cae123bcff8cc8c1f48f277558cc1c24cff348b7849733121298b3d0ab1)
(br 55
(br 72
(k 6 11 0x4243b9730724289a3e91909858754f636cf3e44c48db3cf99ea1406bc2d8b49679f30313f4dc7f9ee9b1af0b46c53cae9235df22868fa566bd2495cc57315)
(br 76
(k 6 10 0x2569192c4d99c8aa7c1ce62d70d78587d91895c3c4f616d742885c3c95a7e2ab910b48c91a168dc5497c0e3a1492692c39a06ff9592b217318792f13d81c2daeb3)
(k 7 10 0x28c4bdae9b22a8527a1267d3984ad3e811e62a11551c3c22b2f42d2b49b5d0ab9042cc487b3d4649903246678e681c75360fab90e6839e49593141d96854fac4849033488f9ef230eb071aecf19e7b8c5839ae730d77c90f27ad767c0cf212384c3c3e65641cf965a7c9eb5d0a95)))
(br 138
(k 6 9 0x9327c8e8476931f618a4bfc87c1c8ea1e48cff4fcdd669910f4396e4d91d10bb0b5d26444814fae45c9f24dd2b27699a563166f7712baf93b9bc7c5ba6e9291)
(br 129
(k 5 6 0x26e932dc9ba1e26e936bacc8f93b42c26e6eb76bbe48e9ae0d71f48a1ecf)
(k 7 11 0x10991a0e7c88fa12c526d9e9119eb911f8388f93665cdd9e11f3dceb0991a541969f91891a7d9eb10cf0b99dc1e3a2dccf42dae166992549f216d7af85cacc4ab3e1e1193889b89ac44653eb90b18ca647b90f51cf72f91f8399e95919cc958c387865c7c589f53e0cb4fac4752884d1d46196e4f97e0e13e6ba54bd7c92b43c49b5cff2f43190e35d26b95986592a5ea7d0f1725eb5d9e85)))))
(br 135
(br 60
(br 103
(k 7 15 0x9188e9af439c835ce29593843a2a254ff81c644565f0712f9ca2b37b58a2a1323474599113fd2d1471d4be6e43ce44465a21d078ec0c475234c939488a9ab288cdc714ac9eb68b09926a95216bb1b12a4bcaac9c93cd60223a84a8d2f24e22ca34fd5d9cd666e3fc4892a56e062549180c9cacb5e7b0b09bce48aae53e4883e8813bce51549c40c0d3a273230df1127293cd491a6a88c7d2acb)
(br 89
(k 6 9 0x21c9f10b51af430c9f319233fd0b15942cbcea2372f5657a9d040a1495ab66f4d65e2572f24f5b15993c06464ad5b7f8ff1fe9acbcada6f5926aacc061699)
(k 7 12 0x97c2c65897ce617030bd4a8770fa514c875264bd22225612514289f2c475116bd264959969d2b21cc8ba38993bc2e7242ccb0993893d85a2e4f2317a4395d4f89525e84a149a9972761c1c21c93a16c313ecb4e83fd160fea385a1d7244448a2d0b5e83eb0d3315)))
(k 7 10 0x274b130c91a2a9f11540d3a4a90748d62632724e5864e52a10b0912f48c9339589d485a0e2329d2e62a87088b0c8acbc8abfe322c44c50e519622c616599c90b48c489644888558cc4d75caf41226b28c9514eb145897ce497aae6bcf497a7f3125e8a92f27ea9a8e733785840d3ab10774de728ca5596cf))
(br 103
(k 6 9 0x1073fc12b67486ae9fc8c0d72dced5b9f9234ec5c8cb4e92a4ed633f7fce4899fe988d71f5721ff3935d3b152660d741cb29d12a4eac67703)
(br 131
(k 6 11 0x4fa149d92f40c855e9969d0a9ccd232073b4bd673588547a5448d2f4ec5ea76ff4293b81ac44f87d2166224daeb9)
(k 7 10 0x2e4950dab146c5cc545e963958b10c6b91645894428af636850859d82f4b997c5442a2ab78d9472764dade06d705bc8cf94a91b48d590d7135e842cc42156f2358bbc5c8814e93710ab7273570874ec54a216e28aae2f4b7146c6852c715257037c81ae5e90a14b910e26d7a65a7427f035ba549f90a48c2de773f9c9415453981ac4daff))))))))
(br 132
(br 115
(br 91
(br 86
(k 7 10 0x456968d98c9aa4a3dce98acec4ec9b7bca41d529819d249c4bca5237bd542766113b74c54c60daf794cb413649cfcda2269b91e4f9844d9034fd06918a90346d2f0522a41d152da3640d3f8589f08da966338a5cd60eb2325c829453ac553679)
(br 82
(k 5 7 0xd69f2068da0ca34d11e1f546404534fa9f3584892c8a8e924606a341cec3f91e48906ab)
(k 7 10 0x1d496a1a47a144f8be839f441841636834992e1d44ba7e81a0c81b5d366d079244ba17c974284f9225f12648c1c244b627cd655a5cfa14d475fe9b25c7b9461d5034d90755a44dab923a474fa20dd246dae4743cd74f709f2169a27e5a511557f9b646157190db5d2022ae324643ad54db4d20691cb446d3e91c752e10374ced1b25a8d89f1d6966b2aa9690348896a3a6174aae0e95)))
(br 92
(k 7 14 0x59a0e4b9224a8cf3f88ea4ce212e48c9c27d9e7f24a43e867135d2c358634b8a19ad222cc91925465fe6b4f8812cd473b1022ab2947526464cf82c6c12648b3e2626a7d8389528691107a1a327d81aac485660c7234a8cf46d2210eb351c2c174859682ea463a33c67a04679e55a1ee51a0480906b12acda9b)
(k 7 10 0x274ab26a4d49d3e83aa2d4e6314e20683106809f5464ec2c28e6b9b69a4d61a4e9c48d8a32af0d1b6029b11d4050f388476030b519d242c1846585a8c0c66140ba440d361470385c14318870ea8f858a1a4b0533c81a0a754d9e55a42c476165c4c69dc040d6714f87533d272108185a8c33d3b428cf3c9394dd334eccf40ba53ab3)))
(br 85
(br 124
(k 6 10 0xd75bc143ca0a0b76bd34da41c4fc7c256414da615bb5e5a9510daaa5aa50b7898f229441d1f94a565a35c368fab782a448f84d6566b94495a7279041b5e26107a5a26d73cc8d8a9d)
(k 7 12 0xcf41c4451d8fa1e18b2d0c54652115da3c3cc31d83a54a521682a446284b58b0788a169d067995621232dd23074a94a48ca586883a1e8728c9512641d0e4ad2a51ae442d235c841d2745936cf589e45ba1e23a951e646913e858b3c4a9630720687ca49b926a388f28d4b0b2269094a5351d4a89326c9758c8cda0cb52c2c41d2765c8d3b01))
(br 130
(br 86
(br 75
(k 6 10 0x9f276456569332c59bfc9b045a7cc221d2221cf2c512b819031e4910c2e98f93b0f23aa6c159b4cccd72b7f89f23f030911e6d21e5721254b6d2714845b30cadeeb7)
(br 60
(k 6 10 0x2dc3144fa56b77bc8c21d8a96be47facc629224f827adcd71cd36cf1864f90e1464f93737678cf27dae4ed234adee18a4dcddfe2569fa0c8f1ae4ee069fa6c2fa7d6f15)
(k 7 11 0x98bfc13ec5256b77b97c5bbe430dee10ec57f93f27f2b06195bdd6e6d18a4fe1643c95c2dd24acc52669b7f84ad22b781b3c6293628c546968a8ff2de069b408b718a5b9b4499471533cc22dd1b1f24fd3767a523dd3f48c4ddd2cf62d2c106b79f9ae8f9fe4dd2b7bc545bc0d226f)))
(br 72
(k 7 10 0x7b9fe9704a4fa934b85d4d8679f4d785ae47c99e8a8951f48aa063a99e9b378951f25d256988be7d1b42e8facf4183fd2b1d0c26d11b4993b1272b2d9367d4badc4b99e1fe9707acf8e85f16e0a75349a5c95a629bb3cfa19e2ddef2d0397fd74dac5)
(br 88
(k 7 8 0x7d2165ba145b8c51e8b726cfa5751d7fc8c6b9361e58a3dd6e246ff8ea5c28c9b3eb3c8589735d6e106a326c87a369767814e46c5256b77b895a0c26e8e878b712a48d26c595d7425d6e48d3f4dc75fe6d)
(k 7 10 0x12b7fb0c7fadc316ba314b73090a314b736896b141e4614f86116e56b77bc8c92841ade5613f2d8f894a9a1865ab76bbe44f89f1d5196187521c8e86b96a7d8a13ee915d95a3a1ad3eff1064f95d4b656f75ba5c268ba12d5bbe45ba5d2a48d151664ba2b1d3c8879af2d4289f3fc8ac650b12b419f25184ad9e83498ff1e53e27e95a0c7b9fe9f4badcfab9))))
(br 75
(br 140
(k 6 10 0x950b14869a6d1ae16290d346383a74678b3cee0f1d2b6e91215c84dcf2950f2b12b6a5c3e3a3a416e1eb1868b92552118ae91d2a587129c8386ac4da0a2c50c331696406762ccc59596c58a6d3aff)
(br 135
(k 6 11 0x247013fc679ee254ad275ff351254d64674923196c37b84a96256a2c0da5693b4392a8a33e6b2b7f9c422cc30d6458ad3ac8dee13b354750d21a6b0da4e8b11d4f2297352975588cadfec5)
(br 150
(k 7 11 0x14b4a93635c9d98ca5ade0e0f2ad35c9da561ae969193be44999e26c47df294b2d6f031229a8d709f888d727e474330c95986cb389360d73330c4fcec18e861f848a7e77236292354d034ac35a7c1c50e23f29308f2ad1367c8cb94a456ef7)
(k 7 11 0xb1484d72421b562cf0956189ac84de4f93531848d9c65c856f0715a35d3a1869d1295bab52af90ad3893a13691061276aa5b037d151d3c8b7316ab4b4a82dd064fcec4758a7516e4ad1d62b3d6218c3a92256c9c9b23a56a1a26eaa95adcaea1a56a3ac590bfc0d6d72b4c3389361ae510fc318914fcec1626dae95a756292113b3cab46d15a554ada596c9b05b368948ea5b56cad6ef7))))
(br 135
(k 7 12 0x4f8c627d8b2304d54b4b32deec30b19194b0b09f5892a18af74e8c326ea59866316262a327521cda23a9aa723dd0a6321d4aff1224e8a709bb2c8e9d5889d1cd0e0b12950b3542e0209d8c94b4ad8aff26f0b74b3c889663dd8613ab38589ca6a630c362bde4627493a7e6d13ab37f9114048e84d539418ef4b4dd2b26e958eecb4ebfd9e79)
(k 7 9 0x4ec8d0b0b12961681b3c4e835d7267d2e3a52ca5cedd3070fa41c4db3d6241d2a5288ea1a544c574a948ea9a950a3d2d038e95786ac4da52c2894a43b143b90e14ae99b93b2ab3f83b2c3150e1b5621cd4b40e424e49c94a535033f23b4b74b3d3aff))))))
(br 123
(br 130
(br 138
(br 92
(k 6 10 0x24cff13e22ccb7f9bc5ad233fd2224cf227cd70f2ad1fe2563b16d26914b9c41e55a9b07991bbc808fa242975692112f2b4284dab4a1c0451cacf22f44dab44ed2b2d9f522b7)
(k 7 11 0x7f3bc95adcc2ad18658d2b5ba4430d5a2462b5fe9162880a6cc50a19234ad8b49489bd7a6912b3bd7a4ec96d0d3d16f2b56896a44315aebd2be968c33fe6e9594535e461fc6ba56c52dc4fa6e76ada49e46b8de095ade8a9f35d421373b1ae3149b9d9e55a1366f30c91a3695add22f91de2b4576864be022866d56bfd9621e37c7d0126ca48ff38891cdca73fcdf433bd7a99))
(br 144
(k 7 13 0x1322dd72850b7284bd3149b28ab13c8ef50d2b0d24c9b4e62dc6912b9d89fac9e4b93089b1013c92b5cadc5b972ef42c8c314e60adac9e477ae4c2172ef428a2c8cc3314a2972b78d8b765c1c65936779592447d2b58a2c4952b4910fa86959569e56e1f4ad15ab709f3e8b756bbd7297)
(br 150
(k 7 13 0x28b071075e9a44c61e6bae45b8a14f9aef90b724e369593e6b95a30e1e12ba4d144d93e43d2f5913662b5e4643c46d4ba2a769f0de30cb7a4ab409338ae68662b5e0e2845ea7cd713e438ef6196ead7c9e43152e1e6b21af234f491b16924c5722962dd2f2312f07948c31262151b4fa6c91bbc48d034da3695addf291)
(k 6 8 0x172b7988b783c7c4f92661894cf54d5ba0e1867d12b4dcdebd12b404fab77cc6c4b9362b456b0cbd7789596d6f23))))
(br 115
(br 138
(k 7 11 0x6b26c8f34848d05323cd440fb392c8d23ccd52712b4882455b2934816cea26e76ad2f4f212b4ed06a124493a264a65626c839dab5d2b709113b1fa96722773927621cbda0a44f221c5693b7109b20c8756c441e55b3513a48d342d281568b7488830d691528514fcedd2c5)
(k 7 11 0x1069d52c4c2758b0f1324bc8444cc52e4fa252b73167a27b239085c98a918c52e6628517221d5a919e65a4e44394ae94ec4487a42528939364cc915bce45b97b2191c044c922244c5264da1b450c849110f42922484913cb152e31485016eb7399dcb54b0d))
(br 135
(k 7 11 0x13162cbc90bfc978a525d8625dfe3be47011394a586485ff0d0c54b82f68aef05e9865b070c396a5cf212961d7461cf483af44f8c591931315872d429350a548e8a98b1491bbc2f4e29a9de7912e10e9762ba53b110b9888223434fae4cb08774b165e3bcbd3164650c7d31477a843c8a11e66a1e58a4452977d2c2666a4a5decb61879264b91726b0f24c97a5ca2c3a8a0d0d354cb2dff15)
(br 80
(br 138
(k 6 9 0x65cec9f13a4c53bab88b3bd5a3e52948b0c97a769593e16d5a3a4f90b643ca522b712b9d84d6573b658f94f8cb7f8ad48422cef5696c9161cdc5b9229092116e5b24672959af23)
(k 7 9 0x10713d9190727a2dd5b23908c341d234e9234a4e91962b52e7910e4e5869d96c4494a7621c9ccec48ca52e0adcbd0f3909165ca54b0d08db0d3a3fc16e228db0c62877b0d3b239c84f8919380b73b91c1ddec325621cf21648724f2948ade5af9))
(br 150
(k 7 11 0x41d1514a568b710ecb48c3424c9f8d8d783996434a2a7c8da458612b42a948aae4a2a7c3cab493a9e438cb23f1b94a456ef913b438c5618a28f4a7a624e4b99d9b56e4ec3cd141f274d15318d8c59da753e24c3ca7c4a53b368359373b3cadc3ca1d5a24c62a7daf11)
(k 6 10 0x41c535224e89eab26bc6e430107c8f3454e89d2b53d90c44404fa5693a2b52b404da264690fa56ae6422e49913a7916e62cacada288d899809f4379265bab52224c9f315af15))))))
(br 138
(br 115
(br 98
(k 6 10 0x44d220ab50cf6233910a508b748ca51904d92669569420d34948c144e65e9d9394885692349829e4409115586d4e50f5292951426d6e52ced5a04b5bca50516e52ced22e9)
(k 7 10 0x126b5d14ff02ca026b4c94b3b1324be8a4bd3b9093b2769951a6c1334f9088f879470b0a2c64de2a2990fa48ad73908f202a39dc6502465febd11e4d8970e936a4c2d2793a4da9b568a33a54a2728c9d283214795092113650c4d0528c2e913869a4b2a1aa48a39c9e42ad294168a8987f28c21a0c9b9dba522b7))
(br 85
(k 7 12 0x24c5ba8c1de87658834e51d5ba848ea0225c8787a944dced2dd464048c9f228cd28311942cef4398a595291943c9ba8d054c9b48396e679453b5322dc5ba5c808b2935c9e497a764bd414668a1e4998e888d144cc761e9d216878cb77865bbd2e2e4529dacb9b85cd0cef838aecbc9495d97c4d3b2523a6768ecb44747d47d7244df244d1d77d045c91f4bdf274c156e91)
(br 130
(k 7 11 0x3bc9b8811bdaf0b08526d0b6ba4c4892e47c4992251cadaecf12e9d88728697173374587925d1d4d8a121e2b66e9965bfc35c81418a33c8970f31d35d721f53b07332c833ed1451a8a2e8fad74754228ae90d77c87d515d26d10620d1e4b9454cd214d9e55a2e44adaef92569dba435df22b47d5c9d36525226cd77c93b7497522b7)
(k 7 14 0xcf16e4ed9e85b5cff0cf2de6621cb733ce9488f933cd74ecff8ca5c8c9de8592110b9c890ab49165cddfe32d0b3146bc659e4ecd7474419967f2766ba3aa30634d88ecbc74ced39434679750665a443be566bc644892128c7ca44ba42d2926ca2a8e7225f450c6899fe9165cdd6ea11721e4e92e686116ed678970264bd9b9e6868ca2ccb7f94f1ff3735e170f))))
(br 144
(br 103
(k 7 13 0x3799641adc5ba5c4acf248851e3e47c3ad1d42b7a0aac938cb86893cbd0b808c576c3d1909732c3c922c50b946506b795c1435cc510b88ae52a4646f24d0d3b53218a86a5c0db2b80a648ea1a565daa12866b97a3b58a953c8b12b2c50ed22641c3501ac99412b598598b2b20a56602bd22282ae50a1e4ed4e81ad73433145ec0492bb522e7)
(br 89
(k 7 12 0x49d0524ea14ec464c54ba4c1326f878ed127a4a1d430b023eb64b42d322644d98a3a95a798290543d3750893314754bbfc25282a15264dd424e824e563fe772709395a771910a286134ce933ca6c368f249d1d564de1d282d3c11cf2329d3474993b768a3a3dff0b4c880a141bdae85a649d10a7f87d37a6d7ae7)
(br 131
(k 6 9 0x12e9309728596b72024065e12d77d1d0f889018eaac7798a106bd43636091498ea5eb151618a5bd142e4da4ec450d17b011725ba1a88c7556e7)
(k 7 12 0x912b5de1df3b62a4c93876c9ed2ab06f24ced122e9159959d248da58ae71057793626c8ca0a9362bfca68b920aad498ad3991f8d905534829ce7f9d40eaa6d2d5b7f98c948ffa6d4c2783c9d6822b5fe1d5014350548ced3647d1d2a727658792e493927b4a4556b7))))
(br 150
(br 72
(k 7 11 0x44d8b3916e8992e83ca42de5224c50ddeb913bb4a525cadd2e35d4310635a52c567c1465883aaccf19e4ba1d722ac738b755a949724acf9c84ba1c67a0eab0838d93647d1355adc25d6e7391367b1425d6e106b725d9e294cf28f0755b2e52ed16e39c94a4eb74b8b783ba45591f4d84990e9713d8faae4e09726cab93c7c93c6d6e05ccf63e35943270b782b5e16f9)
(br 60
(br 124
(k 5 7 0x2ac5b8ab1664f2b17a4659e2856e8309793ab433d0b5e90b26d6ed7)
(k 7 11 0x20ab70c54991629274c1536e721a505daab1114756e22c514c69b7385ba6e7626c9327665adca2a3a3b61eab9f8ed15a779ae87c142b56e58c46d29727649862c149321c465464eaf5ceb316e32e5e21cbd738870a125adc2c632e79d888a333b1118cd1c7689d2c6230f05d76c7557072164758a2c458ae62212ead8694349c4a942b7315dacf))
(k 7 13 0xe71f274972739fc33c5bbe5422dc35b3d2e1731173cac41d26514ed414f95b89c8978c9d2b12f441e22b921aa573888b150b67a0c11941af4cf42c50a0ab77c93b2c4bd41433d6241c49b3d73113a5ced705ea2c2cca588cadce415113b59e85c3c17c8367816556495ce87ce5da166e741c41b3e3210f83aac8c92e83966e77489728441aadf29d)))
(br 78
(br 140
(k 7 11 0x35c80cec8081bdd2b333daf0b052c961eff1aea6be4739565e893a0eab65c745345994ae973a221fc33ca565c3dfe2cc65ace32eb6cf8ece441d5667818b3b4ba4c406762db37a3aaccf88818a6bced2e932ac12f2710747959aecf7c821df28316612f2b7c9ac4ba6c2859ecb7f8558b146d9f1115641d7a1bc9359ba5cf45)
(k 7 11 0x21c18af93a64a3a4f94e622272ed20f0120e47e4ef90f993c441dacb9399e83c7682ab24a2ac5296667ce62210797a72ab42e0242cab0cb7fa1655c95d30f04b88152b14b3504599e5d28e82cea2990999289b8e9e40f30b59ce6021e4e90755991367ce622e7))
(br 72
(br 156
(k 6 9 0x29a46d0b9eadc44e0249ca699f1f7692747df24044a63eed23e44d6ef99baac3b50d7f9014351d3b5561da80a961624e85c059f0f050cc5a58a574c95da42d13808972961ae7)
(k 7 11 0x43c33cab5c99632d0f1d22687843c950719f13738cf41d97291ce43dda39e52e912555be40fab749e2649c938795bb3d078e8ab25e94b3e1e15a2ac6b26dda44d6f291073c87d1d43a9e435a1d731d73c04779293a56e1de93236b74b9f250c41a3655add9f05))
(k 7 10 0x2cc9ebe4858a52cc2c4e936a5dff190ed6781fd670d12e59c65fe445013b6170f01e6da7d14a315663159f3d3b6222e51324f0b1947796e44e9a33ca52ce7b2b2f6022f442d673d536320793e942cf1193161e51acc3f8a3256835ba961ae7)))))))))
(br 123
(br 81
(br 91
(br 115
(k 6 11 0x7d26cb90b988a1a898b99089da962a4ec436773f84a0c2e6428a894a773f84c0437a448a90d4567623e90c15115c82e4958fcee122249ca12a52765ec56269f)
(br 125
(k 7 11 0x254834042026f13b8b97e4e912629484ed0685277039c89da7e2251602107174a43f922808854fcee2aa522e27698cb6222f427d2e98cb60a46c98c15117e88bce50122e94a772b0bdb1a769f8aae44ed0595882a463e4a51147c88a2a0be7d234798fced3f09)
(k 7 11 0x8598bbd069b2628a9277ca44849174ad7226cb9424529724950d4ae133b4185ad368da77290be77c5d222e509222849733b4fa5c42877a84854886f2f450d31a388325e572d13b1f52f2113190a3627e3e20c8fa769795bf4a1a628f88fced3e80898a9e47e769720e57155c91f1370310625d3f3b0de40d0627c5c93b4ac7c17d224192b4f4bcae1305)))
(br 92
(k 7 11 0x1fc1aefd9da4c7ea7c4f91f3bd0f1722e2628a90e4fc45de3cdfb0f04fced2e27c931be2a22a42a1cf34d849a9e98cb44bc844393e49c55de2446121498a22893e4256d74992b46d3e1271f79a5c9d81e676d749911262a492688ced3f157ec141264fc54fe22a9f222937ebec41490c0420a8165c24fe14d25cdf174850513196c4415a81294fe14a36c5d3f37c2536e7)
(k 6 10 0x84c144e484a4f014db9c1094bcb5054981e5094bcb41fe1305438972949394a21d2f0908fa6c7f43837a6d4b1573ab44148acbd0e097a1d3b88bec88c153e2130579b147390f04d8fb358ab9e26bd)))
(br 97
(br 80
(k 6 9 0x5149a98a77c3c3cab497098a47270f6ef9c9353be1ea727243848cf73953bf422cde1af2d438245df2d0918ab5d5a246fd07b91bbd4ef9)
(k 7 11 0x808809ae5b84a9c6b87ece484bcc8a92384b5e5a09fa29ae3ccd796be43ce5b0952a5c25d96196a77e85296453a5c45d3e4c48745d4e5ea244397a798891747c53a143143da0d175294f111172952ecb84c3c4c83fa0e72446021fc83a7e120f311223095682268b113f57afb))
(k 7 10 0x79c249f0a487fcdd237cc55423e501454fd3ed3ebd0593a53643dfe6b8ff07b7ea2a455f2d7508e924280a2aff73a9c43843c252e1ee1e49c8aa6d1110e21e2a26cf624d2f09738f33fc888877ea8484892ba421d36479070952b9d6210f41e223fdfa8aa847fa028ab9d7acb)))
(br 107
(br 92
(br 85
(k 7 10 0x4b66aa589379cbc1de9222b0522afb9d813d131396cfc2dced36832a4482a26622247d52c3bc9df25449f20a892443b93e798a86d454991227b0ed2dd2a791158289924e327d09e2fa5a17c7b1dc5b82a267f1f0892e9da9aa3e1e4af887a9a26230f)
(k 7 11 0x4bc9f1114fa5f1b40c97bcc88c3c464c212a42d267a4483fa1c9f0858d93f81add6625e8727c9323e81a369fade2a13e4ec7b9fc4c4fcf64fd6e223154fc6d0f08ccfd6f0341c1413f9dc7d260998ca0b2b09335d2c3c9112a81945f49cfe0b3b25a889050f3119dc6d3e46d190f69989f8d91b82c7de69707f4bd0e11582cfc9fcbd264553f4453e1fc9f11146d132f5b88da328523a8ca4de6fb))
(br 91
(k 7 11 0x105081cecfe223374fa5efb0939f9f64fe3eab19e47d1b40e0a912762251d4269a19e4b49da5b399fc4c4499e4e5f29fc7d5625a9fc4c849131b27e7cc7c7c91d47d130382a54829564651bb59134667621c899de5e0f7132764fe0b1b1039bbecfe4bd3b0ba2a89b050f296d7cab1493e60a4fd57131f2952064167e1fc7b59cde3ea1)
(k 7 13 0x89264a123f2f2629f99ef314281c14f90f396a3e8184163e81a24bb592324fdf6286268d83dcfe3e81d1c9388acfdf62241f4899fcdc958f89799f272828ca62a3a0b3f89a06930890f341466265061eed0d223ef95087dd2487a0c952831323e9382fd4e1e8da073744c444f8cf23ef319f0f468f347d032368183dcde3f0510367c3d3207927655277378f95b4ae1e8711b3f8b5a37378fbcd42b3)))
(br 91
(br 92
(br 125
(k 7 11 0x40c4290e4492f2b23a4ad03a399c20a974548917e5681a44a68974560a1e57a1e6769f11b40d120ce812242d8878197a79215672f103a3a768092229a932f4ab0f33b8e898879a7cac5eace1640c80ace5f27)
(br 130
(k 7 10 0x2633f1319fc2c4f9f2448792248559c6c7c967032625e4a4a23552222448596cc6564749fd5606ef12a449153c8b22548925c465499fa2a798e8232a4d7d3b8a9e4a5849d7e3623284a426122a799da5d3e1573f1573127af90fa524cb152242a8ca3085f08a654993b2da5d231f)
(k 6 11 0x3bca689f7ca3b1f12b21c43c753b8f9de3be024f91b41c643392240c9524496a265e1f47922481c0491779152248c82fc754d3e52a6720696a463eab)))
(br 132
(k 6 8 0xaf922fb122ab1064156248b3c8e93e9583393f0525d62061416566713b4ba7d2a0850b6974ac15231f)
(br 72
(k 7 10 0x11b0cf8da172d3ec8fc147792f9b8bd7c8674fc40dde1be7f410f29c9132d5586291f8a8a13151f44d24292ef50877d2d3f9893d8fbe60b1314267877a84a4becd220a47d2f3f23e3147da0b1fa4c5444e7e8f91b7790581b3cf23ecab2930514e2addea144c74868cf8d9392165ebe5421bccf47c3e97d564542fa25f727)
(br 77
(k 6 9 0x891e43ca849c89fce4859889fc4d9e162829f444a72a14c5de830f22f5f701232409424644ba84d241497a3e77a851225c50c5497a3f3b1158f90377c14465624ab3cf31d)
(k 7 10 0x232b128447cb17d88f9deab25e5a8287dcbc9ca931f206ef50a248c8be809f6454fb979494563e1630367850c0dde79083468b13160a2255616483089156f92a99c1df392726144cb420e2a20df2795083ca148d0282cf3cce52aab2068d8b14ee7e448c57c89f4744667e7ccacf305137449052acce1def941a84fb13)))))
(br 103
(br 94
(k 6 8 0xf34e8f28302c8f34781c7449de60594ea7f1341a6c4887908dcdeb2918e8418f2872621373cd258a9189c142b68584731506798e879065d653998a0d230f)
(k 7 11 0x2329d1e5272066721c93a6e3990e3493744c249b2448291ab30831e61e8291f4ed1132c418f3038c87910d4b49d81a0c3c927a094187877c441e50f038c93721e0a7d8989693b9fc4c3cc143691d3ca5d362ac49de7192269f89732d110fa859b89f8fc14449062252e224834390544493b2cfa444cb12e8920a8553c3e12b1))
(br 119
(k 7 11 0x23a8708aab679a243c92d448a0a253987c4c28296a263a79c9d0ec512755820e62f34d8979573106923a939e55715226f943af422a9f21ea78290f3cd2e1fc4c44fde71f2f889899dc1973f4de1e97096a24da44d0f47d2f3c86548a1c3ca1e22c551e5e625a8748c9d56b9)
(k 7 13 0x44c88a5c445124ba1d8a47442d4f312457a28450a242aa3e81a644bcf342e6e7911143a1656de7095987987710e3bcc43bc55571f2be439571105f48966bd089a3b2c4d547444871da88c9d562d68dcc5e697082cb4bd8581b5073179a9d730f)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 e5 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [106, 104] [100, 96, 84] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e5)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e1
        · exact e3
        · exact e4) h3 h15
