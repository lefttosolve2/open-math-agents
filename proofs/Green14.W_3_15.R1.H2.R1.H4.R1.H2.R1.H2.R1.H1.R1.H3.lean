import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H3`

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

def rootR114 : Nat := 0x140080000000000000000000000000
def rootB114 : Nat := 0x200000000000000000000000003f120000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val ∈ ([103, 116] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val = 217 ∨ x.val ∈ ([101, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 117
(br 95
(br 97
(br 84
(br 136
(k 7 10 0xf71fea70ff46cee9388da44895394b4bd2746d2e5b12e48829e3e95a46574cd034d11649d234b901408a2a62bd116b11165059b018d844a8c3b9ee8b08bad91da1a56977f9c4388794157a2255a48d33409194ac09f569e47d2d882af4ad39d6e36102ad20a3cd027d2161a87)
(br 94
(k 7 11 0x24640858c74acaa24bc5328d0228aa8a5ccb239bc249392712e25ccb239bc1491838d0c2594b5ba09230813b917378493d14e38ac60a06f51d13552821dc71b8c8c52c16031b079414e6468475099bdc48d518f70e21c68a82a6e774586524695c251b41431a8d2eff)
(br 143
(k 6 10 0x4dc2948d1966f1d236fd0ef0104651b41798b18ec340eecd0ee45c566ef914e4ac2e91da29dd2e07126a5c469dd16ff)
(k 7 11 0x21a99a34a5077a6ea584a1b1d1378dbe47ea1a7f922a083e97412f379188b25dfe3f50124636758287fa36712454b492469b9237e895c6c2b6460e6558cab18ecde121498eac4779ee79855cde4741868a0bf491c250d071504b14589b9dd5656caba4c75fe22c58a831b116ff2ac2467a3aa2a58d260a85))))
(br 88
(k 7 11 0x13f8f9534fe36a71ee8b0aea4e53c6d159684193c29e36fd4548d9fe247354766f09106538a727c150a21c7f9099fa9e3e4b4699dead88a4451442647372470db38328e24f0fd1fec52dcb48e8f98daf6a614986a232721a79a231f318868753e49b1f04f4190d31a1442c4418e6e26e634487f212c541af656434ff204850c66998a891ea889fe44446c25027123e47dfa7a863428f562a3d1697)
(br 86
(br 72
(k 6 9 0x851dcff1019da047e9378491f1de0226f097983ba3f357fa94919fe27a8546c77c56922348da4e6996c142027f3f6364ee323f5198fbe420e324ad4920c8da4f013f853c6da63fddf11)
(k 7 10 0x428e647c4491a6a4854a2369f23e22791378489f80842cdd0d798a788a044048923e3f93e817c8d324e69a0234d2734a3c405a64fa06221e70d3fd010fe3cc454acd101919fe52891c2490bfd7a7ca22203353e50526a29caf1144901246ef0d38da3ea70d353935232f92bcdd02a3))
(br 94
(k 7 10 0x20a1de8588ca4449053f480a0a7ec9c9abdce31b08d7f8ff22484a227fa052ea724288a02485112052ea5062cde1253484cdc9b94e2158b217f8ef88882905406362468d99c9ca869bbddfe8d1297ba22828f77fa14e227277c043fc91cde6a77c244066a77c4502a3)
(k 7 10 0x3be53012331111a77bfc1a68cc6df27fa9c235ee7faac1a5221239bc244a63f0123e34bfd1a4a48123eff1027fa454e4250110aff22556c508cbbc77a061a071a09433bcef1d4340e3418ea1b1f7f93b12993c7e02135012034123291202791fe809c622a5)))))
(br 83
(br 127
(br 69
(k 7 10 0x44488a823b90a731023a91aa3091153113a8b72a5f22851f46b34428289f454975f247c853a88540b043a933282469363e21b3388886a3a8d5083f6665f2228e9553f666551521c6864cdfa7342ac40534e51b3b5189bc7493a6f0f46ea619a39c6c9399c46a3ab7998179cc88a3a8794c3a91d589037124a7ca3a102552a4aaa1e7158d1686bd)
(k 7 11 0xcd23e8ea225e875204bd2428d9da8ca5839af66e9d8678fbcc1cc896096211a40a8d0a037c7552a35084091273102a35ed4c4686291aab4292e99897798a0a3af31413e5021831d52881225574339833a34fd13a4b922c5102528a54b922222712359b43419dc399061414b496af6a6731428889ca357aa38d88310542a5a4757a739984294c5051d42a225e9cc42a225ea0e4eef))
(br 141
(br 121
(k 6 11 0x20a8695b284bd87d4c4dd471f252d3ce61f246b14ad699dcadaae15b55d0da0a5281295352325493669c463e9f)
(br 105
(k 6 10 0x46b141ad3b5ad0ab1162fd14210ab109f42a96127ec745ac526e2526b753428ef0516219a1bd3554cecee50be41d4ad19a56c04b11314e99af99f91d2b486ac5de13656ce76b4ed3f11)
(br 81
(k 6 10 0x3e4829f2751474a5054d50a50a342860a7ca042368e4166a15238a1438a349d3782366f0540af42a4f62864daf444aa67e1eddf11)
(k 7 10 0x10925afd156a3ca511117050c18297a2a4851de973d8445029d20a8555882abe9dd6440cd49dc451621a9ba230923afd0a93a94245c1666531fa7ca0a24e8b1dcef8887ea7e8e0ee5e88b88be67628f1d444a3c1666244b10c580a0a850c53bcf980880c9c459c4a4a02a982af6a673))))
(br 135
(br 121
(k 7 12 0xc511f7c8772163aa91ea42ac45496ebd2945e94a58877112bd54d147a97a8f8973b8a94f943464d30629cdf2779b87a97b214941a64d1e5153687362cb6a681039d05024697a4745ec8525a98a50ba2d6a2be502529ccee24a1745798aa469a0d3e9d10547552608a12152d2d71f5893b085278ef3752c3442877215822143e48d409dd8b29)
(br 124
(k 7 11 0x49d1f12d4091f4453a4b5574309d698b728d4339d1c5881de8673a381e686519a69d88862a0c18a77a19cc54962d328d033b0bd398bd2e8a13d44eaf45d0b17a8795e9cd6e25a9089b8cbd5035309d2449749c175114ea52cd418815184f9163ba74418ee81698b716e9116ead0ea47ca9a6290bd502c523ea92522b46d96ac4314a92c4b79ba5226cb1a2af4e76b)
(k 7 10 0xa305bac4a59db4c528912c4e611ab7519a6f50bd5b840d8c4297b5362840b1442ac5a7290e24d8751528ca054609f4ebd48e93e515633b69a871112d4dd295192d4a5a625a8eaac2f5119393f96e0c1ee22234812f4c10e6b196dae8617b27162608c12e88d26cd340cb6a705)))
(br 143
(k 7 11 0x9d13afd14334d630d052ac5197e85891a62d8c5ea8cd380ca4464d37a88315ad315aa31a6808b17a9cc15c9f7aa768a94857e76d30cd99c661b1108ed0e32204730c51e62b43102a39b8c12c70194be413e52b4d194a44b93a4649d84d3a9e5534588869c448e93b4ce22a9304549a6b10c18c89f69a961af3)
(k 7 10 0x4a5011431a64b4e7538a81a681a9bd632f913a2c4c1969425ec142e8fa5e8b12a44cc45d0e0abda281ee0b330ba5694c1ed7a8315ad34091d27c4fc1410719a19a6f94ec44294f558a3a1828516260cb60a3bc82ccc82d0e230d)))))
(br 132
(br 94
(br 127
(k 6 8 0x3bc5ba6c83136a912b419374ade6234b191a5c4e51a56c9b2629bbf56246d52153234cd6e8b102137909e43ca863a4c4b29238093a812851a142b725cd2a3)
(br 78
(k 7 11 0x41552415364450539ccc3be228310aa306725eb64ad0628e5bc3e4a2dca318a839bbcc9883b9ae5baa426a5d1ba49312df5728a9735d061531111a61204a1928a894c29aa2972dc0caa92996e8b28c1fcfd58a0e6f23)
(k 7 12 0x26c91a5c919e6a927aa3041d063e16e62a8cf387822e9eb72a249552d7919cc1022dcb139c8ca896ef34b84065e58a6632c8cf3097798611442a25346a1c979015ba2ca6a92a2aa297919cd52256f324250c74a8a0240834c05513152f2351cdc3cd234d8ada1c91b5d3739839c8c9bbcd2e0d754ccc2a66f2345890a5c4bcdd471b)))
(br 88
(br 145
(k 7 10 0x328c534e824e422edb4146c7c5253a314d313a45ade7629a651a7418f9a47fa1a20c4ea2cabab90d2ae8e14954c35ae22d1f27e459cc22e7620cab22eae8d9ba1486a6e2753610e14e6e8b4696e46d0d1173769a8451cd75587e96e9da28851ae835261a2dd3513c4e92e630a63152e5ba2e6ef5)
(k 7 9 0x1377f87fa147fc465644495916ff8fa0c8ea3e1ae9b1cc9ba2e360f641bbc55d0e5ba2dff3312f4ae1e25e3e9b91f868a3a7c5093e77a1c88942978db4c9788751c978d818d0a50c766e1428d26ead27434e6f0d10e4d9114191656f3))
(br 98
(k 5 8 0x16e910ab429377a83bced1f055c8e6ef50ff519c6821cc3fe3ea32ae3a8d)
(br 84
(br 136
(k 6 9 0x47c52c745283be36d32b8a0cceda2963a7d0ef3d9234f843d6cef40ab43889f296929292b495e629417cb6936828724a95ade669d)
(k 7 11 0xad15a8526e406828e88acdd1d13b411fe2af23a0c050a4dcff4763e16f373fc80a6f2313f27f2b11337aca831d50a344bd414766e77a022472f47438d06922033510191d0423522a0c750a1462750d91d044894138c763ea50611c49d2e871528871fe5593b4713da0cdc7f902274e27792f475419bd5d0a0454ea0477939225239ba354305))
(k 7 11 0x4ecf50a3215422dc9730826ed325e9b238084de47010269cd224050b3b246f59aa3434d1997a4623eff4bc80c8e9a0f30124427e76819a8812848f8a191c0682a508d4886334cef40869a488d2dc2354719266ef50c14257513f81ccd3495b8142a58fa3c4fc6c41a05a646c69caddf11)))))
(br 146
(br 94
(br 127
(k 7 12 0x1028b11622261155459c4814da742a6534b94323454e4ea19438f98c25ca69b45a8423b234d898c748ec3c5b91a8ec8d16a90851739891b2a273276485519bbdf0e8d388752147d235521f27d19a9ca35421014a4a68d40890a72a8a347ba14a8b24a19de810b7476724ba84d2a3)
(k 7 12 0x732821cc9b91aa44dd4738a8c518a394854a52a308d399424f84694c6f1a5463bc38b5d37238dc044e8b77b84da04a090222d4230a742750a2751b20536f71360c262a6e37019195116f019485ba6c5096e972a250902a30f64d86111a5339aa44fd3641831a7e9b20cc29d79c3c448a093e71284f924699bdc3f9524d96ef312349ce25081c6867328dee7c8f72dde76f4e8a3112274a338a7e5311))
(br 84
(k 7 11 0x66c7e82ff26a8d10d116ffa487e9447ea1a116717fd050a1462895ba0bfe3e3dc2dc6f14e830d0c6799463dbfd423f4ff4ec505ff1f1e6869417fa851b1d1a67987fa351d5081cca362cdc51a82ff8fbe4808f93e82b9f479c74ea1234cceb4d5587d0ea0eb438ec3dfe043a7e46aa97447646a09d61a3e4799d41ee7f9f4eb494cc3e90e464ba1163dd36710a6a13ac753b11)
(br 100
(k 7 11 0x156a113af3123475460b791a8491558910ee9d1024ea84a379c3c488a146854d1e914e8ab06320e4e9d88be47a848a144ba8e36fd0771434ed3339c44bb4e846a7622e3e6913b1112e85518690915bc444e9dc474ee85558ef43c79c44519e643cc691d242de23331462ee462af232243e90b3931c7542ff)
(br 96
(k 6 10 0xfd04d9b542315562851f51bfc809ff35042bbe1a7f833bfc1dca37f8ab86cec48dfa7fc7d1b2908510af555a1a7e81dd4942aaca31273aa85ff1d0ff0e71b55862bfc8fbf4f5518a1bfd42f9)
(k 7 11 0x475110697fa22a31ee809fe43cf73fe22ab08f881185eb0f3fd1a1c4918e9192828c9a48188a744de0222ca32adfe48d0d24e7788b2251aff8e89d1eeab24e69c34a1bfc9387b99a0622a113b4e848a3443c94c04ff2451a85047e53013fd1a2dcfd3fe3a2031f7c9a5463fcf913a2470143c19d1aff42a0556c5)))))
(br 153
(br 69
(br 84
(k 7 12 0xb147446450ebe23eba8ec6d0d88bdc8f9315e94147c9baf63afd2822c61a50537284ada6f1f26ebd8e95b88bfc3fcf697959505312467f982a09dc8726258d250a10d3fdde18e6e8d508b69f43ea750d8885bbfc978bf270b191cdd7b05)
(k 7 12 0xbd0ff668ef648f7326224444c4e3055ea74889ea4351b4396e4750d445ee236fd1ea48cffaa861a0c34a0993111eb1510d8ea62a49275ea23054eac426f1b7e9378288532446ac4774dc444c126addfe23288b243fe1a88ac486a22cd7baac23a58c8e1a2ce93c8d0d1625e85f09da29c54966bde22247373bc5897a26f576490d88c9e0a4451d23a86a347ba6c3da2286a0b27149829052c61a8ebbdfea1))
(br 48
(br 130
(k 7 12 0xc10b788a741d46944536215114889fa5631c453ab1040a23675451e2053a4c54954455c45221029d0ab88a456ead13a4889117c4e9c622a908da1d363bc5ba6c834eaf43bd0e3fd6e23c1de6f1b3fc7f88754c34f618c772dc3496f375591926f2307f23cea378f631c9d76a1)
(k 7 11 0x948bd4a636fd1522a646948f50a4a6e8e50502f329a2ae822868a49cd220c9b7ac8d630d09b2adfa0a1a28d2b186bfc558435769b24562102cd2dc7b9fe20cab8ca455a1eeab1ee7b176699dc55a1a7f98cbd5087109a8729a38bdc4acf621e82ff5482a5ee8f16e588a934d19438f7559349597c4bcea5e88f589c4559026497a568d349d622b4b17ba0d3b11))
(br 62
(br 136
(k 6 10 0x64a74a51763190e55885244f6a10c61ef1939843d0692a90ab2ed422ad3a5f14a3fd421e67bc6cff548634e9c42455a21cd734d4a2053a83)
(k 7 13 0x192948a52a63607760aac9d182a52a63afd1de468a97985594910aef52b06523bc8d152508a15b84d4a48352b063b0d10a5485594ac105b9528f134833bd4a156a946d061a156c9274a5156c123ea92f4559365da863aff12210a9156885548a8a6d7a2144fd52ab1fe4e8b777a6c558f64daed4305))
(br 119
(k 6 9 0xfd1522749b588770c141a154a0f71d50c342f45ea74a926c4d8f6a18e8a52a4b12861aff0b12f53a163492f54a214bd5489b1ed4305)
(br 155
(k 7 11 0x4699b1d50952475290c141bcd4a0fe46bd5630d1595054a5e8a0c356214b0d948a517aa92763afd0835287b54956508a52c4a116210a46b04aba0aa61aff0b7488b14e858d254a2445585fa4a15525e85baac3baed4305)
(k 7 10 0x15315677105548a93d8fd3fd7617b053d4799eb113fc415428889d7a89d5edb536710f788a0a7f8f5868f7558cd23e88b24bd111414f79f8f795ac53a0ef431fe5b48cb36223361a4524f1552a0c8a8609423fe82a514a919feb1868c909aa90a52859a691ec508ff52821e1a75548f74ed04939fe27e9d245eeb1888549235710a438b12ad23472de0b49))))))
(br 69
(br 160
(br 84
(k 6 11 0x4dd1b5e8bd66c045ebf447d1a7e91f86bfc878bd8da3ef923646d27508808739bc6d7a0fb1ba4c145e88fd159a274cd0ea7da4c4482839d6d1f7f8a12f4234bd8da8c54d57bfc8dee10a5ebddfb1d)
(br 88
(k 7 12 0x24f0f0f7475fe1ff1b8289d88888c6d1f8690f15711434c7431272de1e49cf78d84d17c8290f3fe3a26297a762271a19cc11e7521e869fe6d2147ea752e223437ba0c88893a760a7e90f47e1ad30ab275ea292f7888a11348f7f957237372dc978692710b6923f39808f513713a399c636bd24eaba5e55a15fb23)
(k 7 12 0xa321eab10f3fd46c90629de855591f33546c10e240864ca41cce31b4f832a1482a027ba0546bd111668b726247d277a9ef1116e8da4f053f57a4447ab14bd409110c24285f20e22f716eff0c2fd64a748288ebfd1a3bd0111d46bfc49e46276866995b5947940503116690124f0509da1c447ba03235e87ac8c49df29198c478f74ec44234ef90a222469d8ebfd92a1)))
(br 174
(br 65
(k 5 7 0x35d0f49c1031f6b842b25eea321e97aac1cd3a4889d13a136867310a694b93b09d88d0deeb1)
(br 142
(k 7 12 0xe224e8798eb62745eaa4879fa3f66ab10e260844cb4bd3d5621eec95098e6f53182508468e273588c128438ac42dd222a5824b505589cc9a49c88a1b1f14226e5b92562445530f15260bfcc62ac5ea3ea91fe8fac5fb4323e50dfe7790f5b9ae4c5494ac38a533b7b848adc0c564a14e250bde6ea31114e9222447cc45525093743482a7562d3)
(k 7 12 0x43519a9c9c58c6c82a2247d117f9c47e9157c9fe214bd82cdc699fe82850e3695a5e9d88bbc16e5093af925697c1413a9735e5e49c4ecbeab1110a2ab114153ab1a18f90694e90ac92528f894bde363de22bd518a91054eac5a7490409230f47e022765ec6c4c4c22629d2a4e2589030f09d06354cde8651c7df2c5)))
(br 145
(k 7 11 0x19a8a9b458c0469d244551a558aba3552771154688d508bd1fa8d54cdc2f542444812f49f2355222b012aea8a8afd292f5202c51ea80cb56297202415112f552202bd414c9509491eb0d17a516229489d6489d27a852f663053f49697a7ec0563270a93d51120a4eaf65e13b113490d4150146888a2af525a889a562b7)
(k 7 12 0x86ac4bd3e45ec164e2c482a147ea0282af6363fc435625e850c55f21b464a84bd82c9cc75311b7f858c6dee19305938f913a3debf1115f88bfc8dc14e2434ff058a5cf7afc44222b193c15df431925e90a23f0166a2a35cf788a0a33488adc444c942952f77fa8c62849cb734c3562143157c893ac60ad3))))
(br 62
(br 160
(br 119
(k 5 7 0xeb1b0a90eaa18ebfc2f4a193c1414a54c6dee7fc449da36214cd14a46b045290246aa6470d)
(br 65
(k 6 9 0x304bd182ab031c4592434f93d51140a74445f25e98228c9fa7502ad1021ef116483f65291c3582a509749d5a445924a57a9f)
(br 56
(k 6 10 0x4e8bd39c7459cb78ebcc5097af91024ebd4ada3ea88a9152f30a34fbde361e67baa53b11236fd222252a35ec1411f8ec8c631cd4a1e711549051e6274c71d508a123b1f44546ff)
(br 47
(k 5 7 0xbd18254aac308ab40a7455976a110a304a146a8c358ab35e86284c92a6922231b1a651c3eb69f)
(k 7 13 0xa92ac3fa747e952698c92950a8fa3c798e63f5a6970637f8f382891aac4b9ee1aa10638f8817a90a5e90550a8c1ff2b4be2212b1fd3a4fb4c4b93e7325a95a52a38784f9cc52942d31e6829fa88a8e3628c478f38da8b113fe3e1055e982a310264a742dc8d60a948e9fe7c88d869faa906311a548c6ff8ea0a1b51d86a866e444bd0c2c930488aa48e8ab888b72a5fe828a986a86924d)))))
(k 7 11 0x46ca413ec92951b94bf4ff09b9dea526e8d60c3434e322acc5102ad2a4a18abe42044691540a465a4292d1568564846d233bd25523bc54454d2646ab152a35087795273252a8a8c51c6d7b0512b27de627cbe274bd136571e69f3882a51e4d93ef325e26d3f23a489f1565713e2dd365589d86c8c4fa8ddf11))
(br 78
(k 7 12 0x1ef231ef1b1ea88c9c3cd7617a8fa234f3dc88c8d3651cf7519c48fa4eb88d26b9235595324e3dd278ddc4699a4d7478d34387bc6c88c9cff491275b8a9ac51e1528f5d8408fd42c8d5619aa110a669c54737222464c2294e243493c450249cf72473f4ad6283)
(br 80
(k 6 9 0x82c9c86a3aff0f6434ff4d91b55d0ca49ea3be1a0bb4d8ef55c75fe1ae3f956cd10a47aee032311d388434bd5499a9ba48bb9bbcc2359a9b90d48d6e40440aec4688d8eaa464a15eea3)
(k 7 13 0xb111a3047aa1a36aed629b2024dc38a2280bdd0a23eff1fec920a46e02bd2768fb051aa30b7aae9fc8cf70cd91bbe1a21b2310b1b7e88dd260a48c9b106778e2cd11e4db043f66e445eea37f8336368fa8c0fe711367966c8e02a52220d738c6c88a0a815e814e02404ff268ff38a950e12748d9b11080a959b1f4791b077c6d2b7b8fd4343f5ef1d9ba8c7e89a80a3d0a2148ea36bd0d780c7d1aa9))))))))))
(br 83
(br 105
(br 88
(br 86
(k 6 9 0x2444190239c7c2446d4186d08b95c45969cd121cc9140c4431d06434ab10252c14436b655c450b3385720a88b1c3ce6e8587a43d1a81358811030911ba0c2c86bcc2465b052b655c44e685)
(br 68
(k 7 12 0x80a133d1098dbf48b94b0d21a6a9570511343e522127eb1d294dc82c362eaf10d289174d452ca51b1f444434ce0f925cf51136a841bcaca5414e6eab8b891516027993728651e6e1ced6aec3c0e6539bc5df21b42996ca393137a160a49c87aac9fa8b130ea2e91b44cda86d6e232d)
(br 77
(k 5 8 0x87a3655a4448c7ca3a7e1b496974a0a5b0dad85d1b68a55c440df0d46853e2f6b21f533cd02af)
(br 158
(k 7 12 0xaa8b244849fa14152a2ca71f10e4890f47d1740abc4088125cea2948b21245ca68136a8487a4e8d9272531f0e635c6c82293372870f45d1b1e67ec7c46e6250e3a5288eaa4809fa82e0442d1b82ce4823db8896a52aea130f0a1358e62dc6eb620a1cc6f19e2e87837d5e164d559052770d0a1a3a771b1fb1f0fd45a7f0b1fa8493ba391b42d37ac93b528379547320aa5b5c5ca685)
(br 167
(k 7 10 0x11f2842d91b31cde31ca147cd655a3445a268b86b4ee3626a8d8fbf47ea021568582cb450894a1b1f284af4688ba84285024354b1f4581bc674086755a34848ef45c8ba2d4b0d22e47d1794852ca5318d8b5c5d1b63bf43cd05639160de4092afd8bcb50a53)
(k 7 9 0x1cd0e9523e1164b9365a50a04285024152d1445b285166d1522bcba1bc819c88fc74a586a348e9298091b2371d7e9131fb1b1139bc75f24fd1b12db5c9e0a3f45054b0d16b7ecde2e47c13d577ecdc3f6b252cfe1685))))))
(br 98
(br 124
(k 7 10 0x5d2342366280a14227214c51af50a280a4c3788d57926274a7a34ee21e2d6c789a35ea7111b2b73b2bd0e3a866c6c8f49aa466a02232cd11b9a9cc274c7236739d974ee243194981863341227217aa644553a54941464e64f487cc50a0fb194993743d1744c798cf195785064e157299b879a7e9d8cc2c98a4215d8cbce6f0f44dea81)
(br 142
(k 6 7 0x2a4638f5464e691126859378493743d137aa34465221eb212e885232932128791f859dc3bbd4e699)
(k 7 12 0x7ac2c92a5a848fd8b83ba3e6f2327aa0616157171030b46d045593746937799013d4910ab4289f9ccab3b85699b197aa6428a29c7e028c89f8e69cab5ea8185cd429acd809ea3d4e220285d3d221dc48c2c2451a1e4bb0107730d418d8918ba16fd048b361689bd53254c8d26e8fc2c2451b0114107925cee42b0e36504c38b842a3e7985bf40e73f53c3586b1f91e22de7370e645c7e1611ac789bd50329)))
(br 102
(k 6 8 0x4a452c5c2529988bd48fa23012220ef01233118d8934de2ef926e42a3e88894a6447d33117ac2c88887a167724c4fe3224527a1c45f24351107d1cd377cc3c4dd294c92727f2948c2deab7)
(br 86
(br 91
(k 6 10 0x77414a09ab1120a3562327119488a0c9d024fe2248409fa64e68124633373bc2c4c91a6aa5a498994b66f17)
(br 99
(k 6 9 0x1324dd4140bf4f30ba48903050d545ce61cd12174f211f1eb272e9e53e23e93c04f34c8a1c9c30cf31f23ea1ced0311)
(k 7 11 0xa0c7d030d040ced3747e12264817ec5c46c9baae6a26f591568d8af122779bcd532242916a9212428ca454a2428cabc8cbd49a8731ac77a0c7c4d447d063e2be6e5f0779b83d4f251cd6320ce831327328e833b40c2c185312462e4b49393c144fc9f9382153f27a1880a1b277790d0e7455f44045f40d041327323c80a068a791e6858737ac663f11)))
(br 106
(k 7 12 0x3e457a23051378ba2647e129903ec4df2a111247de68588984840c5c46a330b11d8fc2532048c2d177c89382cf43a83ac167e4449b1d2a22168250502226230d1370ef1747e124c60a8d54b0c43d0b103114e8774890f137859dc1dc40c653b115488ba2a8d0ee9d244939f542b7)
(k 7 10 0x20a7cc6492a2e8e88ca05f2a107cc649fc766e4dd0d8b91d1f24363b37879dc8683991e86c64fa1dd194ec4423e88d14a64dd1f7990122a80a330b22e8cbe48cc4502404f9415114f44dcee4167b1d13784a0282a363614d1d26693c1442c461ac3))))))
(br 130
(br 94
(br 137
(k 7 13 0x43c6092e51ca413122a8a895489494a4488949d3756b050628a8944488a8cbc91253e52c13c8a91e43bcde56a252e730f24dd1a2b2a2cc446cb5298784bce52d50a044d91a28546204989111768a892628d112a154b5424c9b2989b8d92779b1c13e3dc9e228e877c4427e8a296a271206525ac408713b8f31cca5a4e7b44936629d)
(br 141
(k 6 10 0x2529c9c494a730b35c42e1e0b75b3cc51c2c99aa5433d0a31429d37839a752e87d0c22e6650ce60794091a52a6a8b7984090e46dcc859533d2b5461bd8737)
(br 139
(k 6 10 0x4d533126103413c92e42c276a27141d6c63b046a93ad71826b85b20c970c72da1e49d06710e65192741a76b73116e4590b16f3339885a6a7b21733419862342aa042c51a40ab54737)
(br 147
(k 7 12 0x4c5374cc3cdccf622d6e7326680860c767a93085a742173d4e99c7b1164e8f76bb9856cde668326e19eb626e7b5498e1bc8360b0c3c8de858ad22453c38a25174514f4587344b066ef328eac88945936505065aca528279398a11e4710e29d0e260a6c21479186c21cd82898e9451cc8b25c1ec9fa2a762343)
(k 6 10 0x50c9ea863f451aa4b79bc749b9375b9454cc3c9454ba674f0a31ccf250d073f0fa8e822ca660a0c609e54b3794c2c50e6e0e66ad6d434de5a54d5b10651cde530f)))))
(br 96
(br 80
(k 6 9 0x4748693d8ea144b53d289b4267170db1b09363c9e7a2de5a09fa0cf455c663a7527a2173921527869194f63aa5)
(br 87
(k 5 8 0x253439fa6f0b26f1710a54c3c45d0f15b0b40840c4d8e83)
(k 7 12 0x14a4dccc52936f30ba52b0c8e9438d9bc47452ccc8eb0e16ab22e13e8f4342e8dec793827e7a56a3c8eaac52c3616831298793927b1d8d88c9fb179988f31c63c750d18e6f18e830c7a58de31d0d4191d55c5c419570f133379571baba4c8b91749e265b8878de419b5361378b8ab89d2c254ba9b2dc89bbcee0e69122448912752264d91377ab4b6204830baab22e89bbd0b2d)))
(br 88
(br 87
(k 6 8 0x44d0e3b371467992d1131da1c3c3563a1068194c2c1bd461eca314e6e28daf1729e1ed124d89b6a83da249b4098f13)
(br 80
(k 5 7 0x49e7aa541a5c778e22a8ef154da14b4f46a2c4e51a0da55968551b63aa3)
(k 7 12 0x1fa4d8899b512112c346a5c8b1fa4d91a5b89b234b756a4422c53a795a3cc40a8c9b91e63b0d2e22e8594c8d91e46d8ec337885ccc37b0d564f4890918bcd486a95064754f152778a511e4fce66f26aab85cf4ada48c322c6f11611641a7848a055a8d1fe50d378d9378b96189bf65a8516e26c4da0c96a5cda4cc25cea20c9736c9c4ba961a1de8325d5b11)))
(br 86
(k 6 9 0x46abc889e44188555855d451a9111b3fe22126d53fd1aa91272e92d468ef8888529a9ba35222ac11b372ad0a57be502c7099a4f113c91124d521f285956731aa22f3355a4d22b7)
(k 7 13 0xab88adc40abc7783eaac938c9332448ca8d6ea103accc7d2762228d423fd0d254d52328d49829e9e9bd0a49a231b24e46d2737c343b90a25c3ba548524cba1dceaff127aa857a549ea167e24e9b974499d52ed51fe24caf6aa3586a9)))))
(br 135
(br 121
(br 80
(k 5 8 0x12e23a96d4d4642c44c9c8d45ac49392e5494649ca945af47fa1ac1)
(br 70
(k 6 8 0xa90af0e240a2cba11994a46cac510a3fd0d57896c35eab11ea449434c5361fe8324c96a629bad8908a998d94496a298a24a6bd)
(br 60
(k 7 9 0x50ce6771310e71d3baa44094a46c7aa05f2c125a27485aa681948930ee998e929073a6cc43b9ea49a522b49d98d05f2c50f54f50224365475fe20c7b4e893a173724f132a64e8bccf6e248511a2d0c4c5214b55a9e8c57ad6ce6bd)
(k 7 10 0x222529030b13a40a6c28931aa84da09c44766e6aa521127aa2ce249d434dac43e54d5043eca5022161ac10994e8f9505021ddfe09d175027794b1409a83278af0a1da67a8526ef5458516225291127b210ef4140c2c15d622a690cb54140a6c8e91d15b4155662184811454192aa57a97))))
(br 137
(k 6 9 0x26d193149ba8c2c4aaaf5362f51a62ca423345938810c58ed1d199b94794937464a6a86a3c75312a60b144a368f29ae88cd141eac590a333713e2f4ef312322f49e19ac12f53e3bca6d6f9)
(br 161
(br 127
(k 6 10 0x284bd808a18685ea2e232711a17a79112a1bc9112bc399de831d0b19392e66899284812c6f219ab7314b14a8c510a5088d3bb355626d832d0772856e1dd8a60844a0c379cc46a6d7b25)
(k 7 10 0x46d7b2111a2057b250bd8d8b755c442359a4b8894588111abd4d862d9489558bd119508bd3cd94895184daf462a042058262aac38b55061dc4b49ab110223a990799da04ee2ac7942b14858adb58549352e4f488a436b3caf4e6f9))
(br 81
(k 7 12 0x4fc2f67f6b1831911d4a5622057b0b26e2f4b12b5fec5129858991ea42ac493628c526c85264a913685a057a9717a4f440bd46a90289858d51eb5b1ea4b51d1aecb374356e3e4d58ca846ba6e8c9ea4de161eb3f8e9fe23e9b4665212d409feb14488e9eab186a341ce3a1f2a9608378957fa14f50e6936287fb14b71f27faa43e4ff6296e859cc445526291185ab44b90b39bd57a79)
(br 73
(k 7 12 0x304c518a8d2f4a091ab74442ad6f1d18a2348eb1637092365b8628995bd048d8a15bc742a6628d8bbfc489820c1334f2b746d360ab9e8ab2051b98b150af911d4a56e2dc80d4c42ced164f4ab19b291830d8bb5c8da3a464c57c87c902c111abd11a7cb16520a97caf5ab1f)
(k 7 12 0x2b4f2b707c9e58a8519a0f2f962962f50514b67a152539b87c92184cf431642f53caf42f4c1315f26a860c9c60cf44298337858c111a4c902c59d89486f294819ec2c44532528ff468df3b338508e2889aa42d292747925d02bd0814692eb11f294b04f622e7b23f6b17a8d2529284267ed50b146ca63f0b2521298f94d027fb16c683))))))
(br 140
(br 136
(k 6 12 0x63a8430a4e48879c4c7ca869d881a5c7c4f8f59d879245f327638026cd4e73f85a447c9eac75587b0aa994bab493a664baa450d86244ad4191326b0b267175593344cb712a4cb0deacd)
(br 124
(br 80
(k 4 4 0x1f46aadc368ab3e8eac1)
(br 75
(k 5 6 0x22656b1c2548fa459a2371f54b0c2055e26f137a8a7c6c30a4240d0e3ec5)
(br 85
(k 6 10 0x1e47aa058e20d15024e67175b9cd22ad0f54eb14498ea122409267356b0460861c5e5a4dc6187399c5d137a899c5d26cd)
(k 7 11 0x2058e48ab4a90f524d6ecd0cd29e413c935574f318ef52bcc21dcf524c8aabd02c50235221ea73227151eb2740b1d5a13a24d8e990ee1cdea2b69bbd5160fa9326eada26f5638614555e8162811c73409f4ae974102c7103373988124c5d93ab582061cddeb0b27f130773792923cd531e6a49c7d9a83))))
(br 133
(k 7 12 0x3cc48b0cab18a8314a13946bcd8a14ac1252911464d4815491b4a5228d0c5354a53349a2948114ad53ba5d871f0c1529aa30d2e2041c4816ab0d1aaf057d0457cd502264b76688d0e64b8c2990b7236521d48d9aa44515159488d22c41a44979aa058a2ae9fa6e2b5568121a9b956a560bd42ac20e1a47956a56086aa8d6ea1)
(br 121
(k 4 6 0x60cdc50c24508af2a4973063f0d)
(br 139
(k 7 10 0x304c3107330a320cc39f8cd14ac1998cd0b5a35224d502c526a8eb0626f5093469861eaab26a9907ab1e6a8d0c348a955a0c79a9228d0ab31e6a8ea658a47c4b8a513761cd51aaf6ac245592e5498a46899986811861f556c194848b1455b063a10d4de8227e5255b054afd)
(k 6 9 0x47c2348108d48b3626f512224e8325c4892ec3408ab0c38f956a560bf4314c17e8c730ca130462982fd09162c263e314c113760bd6271d))))))
(br 85
(br 150
(k 7 13 0x629de3be23013e4475de15af99bbf45884cb34b18884cca737022d626094d0a314c13b943438e8c518ac719a6091630c58e8e10a45af94d8f4318a60bbe36ff1821629b2ddea26cb707966867428c34bb14ef7f8589829b0cd99addf226481102c5296c110d3a833b0d0a1eb3d399339bac5fb1718a315ea778f58e8ef888588c12c5362058af51822149758bf62f13)
(br 155
(k 7 10 0x60a0c42e8673216c319a282614e8c54b8b710b46d32c53c983490a630cee56889be41de3a8bbfd8a13240b141ce368ba26b17e88d9824f0996284f22d6213d83490de608c1266306e64f4187761d5e168516e0a56096e4f85a8452a6a23d8a18e27a0c27ccdfa244995b827d4c608734094b3312e60b0e1625c85b0423502c531e26f5)
(br 139
(k 6 11 0x7789eac5fa4f462c250b06199d02fd3beae8515a0a2791fa81628f93f5829309d5b9df112165b9dea10b19881e481a7b1439ade42102c1102b17e8cd10a471cc4090a66c3666f5)
(k 7 11 0x19a94a92a1c351d2871108d63a4a2b6433b056a43437787330d290e661c869e304cd47442ca67f0b0338b688b0c9fa8e889cc7fa4eb60c749a6c7fb1461c2e9e0777ed1c1ccc33b885444a163bfe8614a8544462a4c609cddf1b))))
(br 80
(br 150
(k 6 11 0xb1037902b18ba02798812f4d531df218e892544597a4755e6694dfe8d08328dfe60bbc3fd0d6087ac5d46b7)
(k 7 13 0x3e4ff1e6205f223ab12f5ff270ff4544552745d3c518a38ea248aa3af558889be5011e70911651bfd7a8d07fbe58207b3fe3af9404518f7095eaa4045ca66d52a0c3dabc1b6664191d79a2c3d61a468813686d8ea8d621fef9116a560825d064752551bfc10651d061292a057b0b04e94d3d5ce664851d06b8ec2c1bc820d73f7ac5d46b7))
(br 88
(k 7 11 0x459131d0f58a87aca61a095a1b1c2aa2e232718e4a6023ce1a7e96350c1124dc7545a1a2dff1f0ff6189b7989b7c8733cd171b0fd3d4f363c4c7c9ea6293644dfa434810ea2e9022054689986fdad81edeb130f63d4fd29b0d2b17)
(k 7 11 0x224ab0d03b92aff46b347c9aa468418ef3f4e6c74cab4939117c890c7d37236ef136205df457f91f1f288a531b44cd780890a248d9fe89a62794040f737514e630c4c9ce367f9847f861c862e817eaf46390213230d03171214c9231d7e8992051b44e02186498a68d2f49115a18677a291f50c469874f29a6492a05fec5))))))))
(br 107
(br 85
(br 88
(br 139
(k 6 7 0x10d3e4429f32d0de3bd46a113615aa3779531112a44c6f44897c2c4166a8d41936af1364266a1bc97abc94a82814d616f5)
(k 7 11 0x11e7512347a149d22223c9b869f24750d37ccc7ca1a8090f7a896c44af4d911549291374ccbb1d1eb35099c34ada0c4409ebb25deb238590d2831d2369788591c45de9911197823e7a44cde3a1de8f22456c44a18d8ad25e8ea249b20e1e224508ef88ab62647439ab44191256a144e8a346a8421a568974698e6e41bd64709))
(br 91
(br 145
(k 6 9 0x9120aa122a4b4f5444e6454416927a9cd3a42576ad0fa445361f4a0a0485aca94a65eacd0f24a814cf28f1f62223a46c254224a1f6930910986c04eea9)
(k 7 11 0x673ba74a92728b11614325293414dca73319a23311548f54455a73066bd4a107d54abea6232a914b7cb3526132cd2a44c9ea9520a54a85462b48ca1a0fa50cf47ea1aadad97c95122579433799c5c4892a4dd2550911254a1101a19dd52494a48917aa027d2559a1269d21249a44269cd5b0f))
(k 7 11 0x23226616088bdd431912a4c8a509e9950c2d9a1aa8288ca830b3be227d149829aa0a8c4e5eef88c24899fa8588992f39c45de995691904ebe5118cc4c298a0a154214d123984ea05413b8a144488c4d1f0b11d44682928a526602444a184c8d52bb)))
(br 80
(br 106
(k 7 10 0x4daf4b7044d3299c756242c89a172524649c7449936549434952e45c457af7093878978894313a9b21e9308aa727d8ba8d6ef9041abc8ea8e2e0c69192648d467d09cc7547175b89318424c1e686499be8297149476864991741a2d7b05)
(br 78
(k 7 9 0x216848ea0ea409bdf24260abb0938e93742d1743df224d2382adc48e2e16f178e851a3b17828a31ec8314d9ba0a20e82811364194140c8e12b11f285885d053345e3a1ef0f1ee85c8e4a24c5d96f370a9499254d8b75dc8e1249c24e3b1712641d04515de979068995191c260abd)
(br 71
(k 6 9 0x849234cab48e8f748e22cd2669193348d763e48d54adc2330b4054a4949b92591c2e3a1d489a2e931378badc4ce168b9bdf222c96a3a42c5e0ac1109319130994a95b235d9114744dd1b2345d46b1)
(br 64
(k 7 10 0xa354adc80a128582b61723888ad7c89ba470982aec808da469052829e9378a9059ca8e2e2dc4d9059e9b448d76ad113a9891ce491d05468d84ac426ca1a2c8385844d162224a22cbb84c2e6e2124daa45052521709299329724a54e020fc672de12bb9189c879a090b3be129712384aee0abd)
(k 7 10 0x44c632f4af2dc5ea2c1bca62c4bd3186f2dcfe18c84c4cf6bb20a8b8b125899212b19191748d6ea323a28e0a4248ba12a3588858c6446269712e8b08898e1e22c9782880c9c6133484a02a924a9791a6d7b1b)))))
(br 130
(br 94
(k 7 11 0xa9c3d1b14387a0c102931cd2e21eaf1264190297a09f44991b4d8835789893d4c5de9b27a13f30d44b7c9e62834ec5c4d840a4c8311b135786a911184e6ad0e66aa248124641829a24ad89ac52e1cc77aec77a6c2065e45e6291a0d3b0913e528970e29344812e37c0637532369387187d0d3620242e7b2f14b3721e85d0d068b)
(k 7 9 0x1093ca4c84aec41abc1cd2216e79a08912be2e2227906ac44f240aee12ad087abd3626d0620ca310d41c44255364349acdd06af8b88312341d5c44cef56c444dd462362642d1341abe12b10af4d893528a528c4bd0687abd162548316256847a4c9ba354641cb43788b28c378ba40a0e6e147371bc8386abe2ec1))
(br 135
(br 91
(k 6 9 0x4a43892a9bc5c264fa4e95b41133011115495a5ec24275360bd92a76464b4af12366bd5464ad315044ea1af542501498569632d26284894a6e02bd09b5e96256bd4e68d)
(k 7 11 0x15a548a91068ba953625230a049492540a1a8d578a910266a0c8ba3546c111d2b5521068113d3988ec2512a91114c891a16889ce12ad4b88125c226868b0ad2251a9304dd2f0b408810617a9c53a6aa0d5e040c2d53250e64a55350503012028d085a04a5a290194a0d36bd046c2485c5d060fe991328d518bd3d4af25457c044c9238493d4362e834d87115a41a649789b91889c8ea21cc8385c252eb1))
(br 140
(k 7 10 0xe3094e8711eb3742d9a24a77a4d5242d230f539cdcef56adc6a848e12d54e8711f54a111899de9956888b347c9322049f8ef096aa7477881a08fa35532a541aec1f2815787a9f2815188e87d94bf4579eb0b13f4ec49cce5215e409bc8b1767da0c354a0834f9471f10d4a5367708f7c88b91799a268f7e87186a4c8993754844ebaa5ca5ee2272915a41cddf221a8385abd1ac1)
(br 75
(br 145
(k 7 11 0x2947d26488a121fd0b4cab4888ad84b5450525252f5889110a939903410ef399069915241830aa537258591b4b454d0426d53252528da660213244a7c355121ab6d4d4c244ea2ad14554d37224a8ab4e6495014daa612bd25a44477c343ac05360652b5ef114350122249e1af54c84d95ab3c4444889d44ca56af42a2a0c363e26d7a8d13a2f49d3a831c2e6e86bd612b1)
(k 5 7 0x264af077c4532ad1293f62628689bde2222c730e69980af44350122280c4d32b1))
(k 7 11 0x54a76129696c8513af521215756c250a425eaa3216153418684dc9602c11298587346e022b49d8484ec25014990940536bd056962737a92d0a358bd61a2645e94649d3c7721a9b80892a02a92b42b4e66a93abd0a358bd612b7)))))))
(br 77
(br 119
(br 100
(br 133
(k 6 10 0x17b332822451155e4a23e535d91d5897a971624e4a15591b5ec5c13aa114939af6662844ec444b9254eaf646b7)
(k 7 11 0x559625ec6c90855c6e8258c745897a2456f23139214304fa2c29142cb5565883e91b2d5b8204a594b057b172228b9171425ec76a61622f52d5bc5c31d765881f4c75f5bc7666284bd04bade5a54d7b171624cd6f1d91bfc9197a123235b85bc8d16142bd2328eaecb12468eade6627223e5aab13a88ac47f93abd1338eade2f05))
(br 105
(k 6 8 0x6a8fd4692d284fd4c884a4496a060a4acb2901a0a6622ad2125061a94a2e9192726486d048dc242760a86c5e224351d24f112362674186c5d42b1)
(br 130
(br 94
(k 7 10 0x93a161471314625d6f23a79f41ec87a391dab9571ee4e0531ecc28312330a858e4744e983235bccc274c7899572dcc795c242b92e097a9cc44b8b1b0cf53a1465bcc420ce24088325d633d7f93148c9990614641d44b798dac2a663552629cc4dab17)
(k 7 10 0xc2a199850cae12ad0a55090249d52bb2568b8910c78ca1aa19990b1228d9189d123889c44ea048ba66912568b9179189d24666a16aadc20e569383550d93c5e26263179191744d231162de120ff398bcac8b91727292456125d9173350ac49985b2ac52956838b84356f33156428b72d86120ca32acd317969272468b0699ca5b1728a7f861638309a4a586ccd42c1))
(br 140
(k 6 10 0x44d2388ab408f4994aa18e852a86163dd0b88aec8b91711b2349856c8e224452313385b5542b711f4684694b293b885a9542c1)
(br 145
(br 80
(k 6 10 0x29f1b0c211a614cab44694923d3a4b94121b1751ac44e98e4450121680c963621680c949728292bdd1751af48a9fe0fd258589125e0286adc5950d528564c2ff0c792c057ac1)
(k 7 11 0x9d2b622b7296a091750622b1058bf62e1aa85a046aaa64a2c4518615b86129a0682bd19a96848c546398501568535890128cb71fe8698f1f608c116e58982ff1411ee5bb064b0b129186825884e8c325989311122dcc32560bf4949fe5054f49637015ea345053249486a65aa50498a83175884951746cb58250499216a0c448891148b5496b056eab))
(k 6 11 0x6098f1b0a160c5c44517568446820f71192a2e815e886c5c265175683dc4d015ec442224cc04615684cd6ebb22ea35e8bd60bfd422651345c89a2ead2268bb05572d))))))
(br 137
(br 139
(br 71
(k 7 11 0x86a227aac4889eaab0fd8f8b17aa3492a72a114208155bd58a3e452bd583190c5568aca34816083aa5ca158cb450830ce444869a8cb58216c99c44a158c144694a143393049122250a7496a5d62334910cd1ba1496a5d56c9)
(br 81
(k 6 12 0x815e962971623d43896219b2140982bd4689d434d550c8c57c6420c97889424e55e285823549d5ec14628d54a50d58b4c5e95e05e9cccd378af3f4ea52c9)
(br 61
(k 6 9 0x10d0b194a1a970b13169618250d2dea7eaac2ac46902af62929102ab60c6488942274d54355e434509515e65aab6089d2629ca22d55ec141f2af6292d10534c444c53a415aa94a1aaf28562d3)
(k 7 11 0x4a44090560992af25a86923414d3639314eab41a4c146a5a27439b1d92274c782af4948a16990d8290d96ac44145e9630998855a350b2c484b566a3d4d346486c1666204c72322c60a1f48d64abc869aa6392543702b2a851f040942c73560abd9c8ad20a50af43d65286a342a2af82d4c5697a57b54398fe4e55e0f59486986d44a14bac65a53))))
(br 132
(k 7 12 0x10d918bd82cfc4c6464c60b0f20a1ab055e9dc9190587a5c6982848d5e83294345435626aa8c25d626abce46274d5222274c23548d25d024e49cc6c9d50af45091b1957a15f532372b4bac60b4708f94288ab4bd918a88af444a1a3ab448d3950af60ac7)
(br 76
(k 7 10 0xc91aabd1922a4bb9f8bd2c4a987a1c87992698578cd3f556c93bd1c698f95684f9f2a11e6c95d8a134d62176a13257b2705da3e22354478b16aa8646142bb316324752317b298784b53eb131556f70f788857be5118c9922b5a6286a1286165a1c0542bd0a1808a1b5ab6463f448e024d5117ccfc4b52329bdd56c7)
(br 146
(k 7 11 0x142ab2ec7b8a15db34474f95daa43e42adee639228d0c73de3296a055ec50ab4082bdef1d4a51a2aca1235f2c10f7888a9204409828d1ea8589d31cd57ba8646475291478d9214c53a235022751b50bce1ebd05da768a274615584eaf49faed0e23a79c3d2e2ecaf19a8eaacfd09da5be45e90f57bce8e09d7c89d8589d79aee4e44460c7460a3afd156608ab3e94729be58ec9)
(br 153
(br 130
(k 6 8 0x2caac9850d162608bd54976870a12f4f62f4c134e361ed294351b3bd1c86831ac6222ce7b4a4d55ec9c2bd922055a5e8a8d1d4223aa13044091aad2f4c2c7)
(k 7 10 0x18a2bd62668638afae90a66c4542f71ea858f57ca223e58e1eb11938af294f947460ca45495b117bc649f9114a64e0ef29a391d6396751c2f64f0b7e8559845da1c4e8ef4728a5345ed153b271194e95e52d7a55935474fac77cb243368e2b6228e9fa18eaf2a493ac5f2d3))
(k 6 11 0x7e85eb1e03354a4a2c444066a4d5f2d30f95087bcd55e88c64234819a8c5304bd948bd88cb44d5f22ecaf7eb249392e5792723694902975e8af122508a140ab429af58f05))))))
(br 143
(br 105
(k 6 10 0x4d5414749a86a9fa266032308384a031163ab40f6ad326229f8c97e880b14c9949113550d4a5e6af282918992468b9491748c91a96124752321b177e89993fa0c45e6b1)
(br 100
(br 127
(k 6 10 0xc725ca5a82850ee22e4e578af63883116a094c57c952f43085ab91d18c8b9388513caf8b831abcbb63ccc4392545d2ea30bb2c4bd88bcc2529cac62e928525823bd5c970995db1e3b23)
(k 7 11 0x88847c9617451626697a24a9745e172917ac7162949322751b4a6822be4a2829d07725d3aaf13abd08b4eac6222ec11711af8bb2c68327252a0a4a9785bcc1f49588a328e8a38b899aecb1478aea5ab10e292af63645c99aec998b5ccca6af63be423cc78b88328c2c53a6391e4a54717a587120d1d45e3225c1829f2c62e3064b2931e46fd))
(br 140
(k 7 11 0x15e45d3548d5a8d11742cf3408f923abb498bb88a46a115e1dcc71aa3554a975d89498e4754186a35827102be527cb051a22c51c5d2e95123638c757884c8d76234a522c40c5cc7609170c11e68b8f963ab50252d0535909232bc45b053e83)
(br 135
(k 7 11 0x2536b2530b0972848d589455ebcc868bd2c6524b48ed150d1621e6b146ca6ba9928a868c685a5646d0da1862d5d0d40646152c528abd1522852725d16b12362c6522c48d86b05e74118a6086342d233cd1b4a57b25162514b1888a2a0c4ba8e160a1548b14bd164709)
(br 145
(br 75
(k 6 10 0x4744051aad1025694a50525425aabb0859aa811aaa903729a864a216ff31e02bd20212afd22a96c0418549404a64051f4145846a5afd8b939504d52830d25645d1612b1)
(k 7 10 0x2166a9fe3fe02bd04394c9107114e8e9d2d97ab1051c95fa809172161a4944950a2b4ef5724b177fb048488a8c30956b1ca28d53fd7a23aff14b0d6088b27428dea7faf4405fe2961ac14388693a51ac4c18b90915a608309169f5ec058ea1))
(k 6 10 0xc52026a9f2ad079c85fe80af446d6b0f9b594c8f3fcf3458b1a0e2eb104392f4179a02304d50ad40926c77c880ab4bb116518634b976bd15e21d164b976b111d468bb5e94328c937cb05fea1))))))
(br 167
(br 128
(br 145
(k 7 12 0x1febd11ac121a315562f4c18dd1c1568d6292d2850922d624a4588fd34c6c45aaeff5ea5c5897a15cfa4b51111abd21aa19f858cb458982a10de4baf6a62f45ea653e142c109734942b10978daf5172716218a6099b2d19a60af51a1626944484a42bd4b84ba042b4bd1f5764bbfc4bc34c15089718266cfd56b71565084b532ab629821a450a040d273968776987f50a655a0d210c6314e8660a857ac7)
(k 7 12 0x88ab4cd63c6c57c977f8f9037dac63a4d431193818f5f31926f91625ec4458c7fd4d7a22d6297282314cd9483e932c77ca22ab8dcb46396e1629786a16182771165ea5c5eb1e361632d4448da1aa9a8412e37c6ea6bd24e4f0519a589f2828ad11650ac64ed3))
(br 146
(br 100
(k 7 12 0x13b411115b9415ec2c0694e83ea756e31ca5a757b1193a36444a10f3a0af6161cc31c9d2ad5e9334e2ef9091af6360c596adc609413048228cd2bd12eaf8b8af11b34941a2af616fd0c755851a5d7a25ab72ac25d4654646bd8b8559232acef4912ea10779192ebd85863aec274d23a92eb72ae22ff)
(k 7 13 0x22e9187fb14c196adc8ba1645d0b609aaaf2a26080e72918583177e84cd3a8184a16bd19a102af629523fd111177e88d84a17235ea5c2f4d58890d445e61535bc5df212ebd304bb7f860be4639ab118c8c13547f9518487785af646a123658c50a3296be62e23631e87417f815e8162857a3583418594142c6a98b0991aac3e58a45d5ed3))
(br 74
(br 136
(k 6 9 0x6f1f2858a1ac60a286b1968b191a5c31e368b866adc3c99a6ab1e662dcb191aac8da2e7f9177ca161e67d5d87f9a44ebe499a4694c2d6e22d62c9)
(k 7 11 0x2568dc142de0b230ad3060a41592850c14687bca5173e6326999218eb711a37b060a9317616ef9668ab62890a655a1dcf9077468df05608ab22ed30538ba5d6245c5b98258c1458a368bbfd932d23282919858970b7a9947190a398c14589fa7cb4e2eaf))
(br 56
(br 105
(k 3 4 0x21286ac4af)
(br 100
(k 6 11 0x3e99a5ec440fa31d7b2788a168d8bd8bbe42bcfa246c727b1b13e85ca57b05127858bd8d8af8bbf42f5fa2c4a9af60a1f485af622ff)
(k 7 10 0x16ed5294a92c4608fd5ea348aa221624cd05111834986846ac612a118226a7ca528d12ed557a223cc91c2cd53e42ee1a66c45431904bc44af0af8a8554ba856e27436a1a9722e938534ba8495a2eaf5888d2bc8691aa11bd821f491cc44ad3348cc2a123691a4e8b9bd7b05)))
(br 47
(br 164
(k 5 8 0x3e4ff2132323642646ab15a2856e5e963051fe1e711938b12ae368590591b24d3)
(k 7 12 0x10d079adcb645cb74995e3e51150c6463a4e28e2f0505b95e931faa38bb2454e2eab34c3e65a8591b49e0a2bc7ccb62a0ff96a46a1246c92ae22246a10f93f62ed32168bb2457917ab97b0522a8d8c934c57aae2f2d9e82c64f0534c66952588bb2c543230b750855a659a608d30fe45902a10bb509a6750b657a35632d8684152650879a66a1326232704b59a992744e8daa15b8a14455a57c5e336d))
(k 6 11 0x1fa142f98a8a12c61b2d22a127afbce2249e16c92568594725cc78dc1493b4c6485ba861a12f0d7f89715ac7142b7152508c2bd2c60a2eca907926491184eead2c4264a556962a112e50af61323))))))
(br 149
(br 146
(br 100
(k 6 9 0x8ea4c7b6392387bd49389d46c8f8bbe44e52725ca35e85b28c319470f48c5e94288a5d6e43c798c69757976ff)
(k 7 13 0x30491af45d87ca04c13555f1908ca1e91304489832d21ef55b90123a80b04919fe2de530f5e8f71ff0f57a345784891140add9a102af629524447fa530f22280c8d7a971f21aaf73e62e15946b044ba2ebd7f8ff434d5889173de322f454d7aff1ff11878a90ff4751ac122280884b1cffa8af45e96ed591a8445c933cd5ed3))
(br 132
(k 7 13 0xba184912f6a12c48f472ae3568f232470f0d531e8ed328e24747829a6878a3a2f0506358c3cd3ad97c0c648e2a4ba756e5d9520f591a5c7aa348691d91a8452b4d627121e7f825d6323ab98e1aab11e458a962e830bd4364701)
(br 139
(k 7 11 0x5b91e9328c46d2651c3c82aa2544fe43c9ca7b05609518c9a628c17a54c15265b25c4a50d518af2dd270fad9c4246b13051910d31a46f51623c94b05ab90f41519304f61825ea943d8c12f6472951a0c6a992569621aa31adcee42852992c10cd304f264add2612eb72c4c98890f0c70528c3792eb757846c8d0f46431d295bb25ea95)
(br 160
(k 7 12 0x3241f59248d431d24e7f9e669a47110a925aa12c6ee31cb79f847a3c14519a6a9a470f1117fa1e7b92708527592ff06fa3c150fa497c649a67f8ff878bd3fe723fe461eab11a6af869192470f7b9c43cece639238788b59c48d5ac77f863c450516256a72ff938306330d1236092358c3dee8321a1fea188863bfc8da1b4708f2782927698f751e4625c7708f27123589295ebdc51926a2ade1f01)
(k 7 10 0x79c444195380c14f71494b479a871164880d7c971628382bfc3fcc624f054a6a70f1e63ce223dcf31e7118c8b2bccff64858bcd016985e96e7bca488a52ff87a648885da0dfe444f93de3249c8d9ea2375f79c44595734b63a16f5b16e9588bfd92162f9162868ad24eb188bcda6284b72ec5249537aa444a924ad1c1de8e22250d7d8e52c388930f3114ad7d6eff182429425e94d88c9e0b33)))))
(br 146
(br 135
(k 7 9 0x888eeb7055a6481a08af8eb147fa3ac10971821cdfe77558f30ee4bbfd5e22c8e9e67f98c668e73f1e691891274e6775bb248585f7985b92ec91e618e1681a28634fc4b8eef3222a088b85bdd3a1ef230b8c8dee4b9930b8d88d08b85aa7550ef3f21656e3aa998dfebd)
(br 127
(k 6 9 0x63c6c5e9824b8c155cb410aab6295223582305422168e8c21dd52a123a85a5d7b230c7558975e9238e8399239cadc55cee97858b724e972ae22c9)
(k 7 11 0xb721a31dfa2dcc780c8c12ebd7c850a2254d7b0108d6099246d7afd91d1c889111ea2355e275430b8c8549aa3557a9718210260c2d7a8d0c78891108b1dd3a8dc2d7a14588af4a4addaaa191bdc8e8f516ea12f5f214231c9d64aecb70d5508c71e69d64af62327)))
(br 153
(k 7 12 0xc71565bc2c8298f4702975760c148e982ab0af2f62255e3ac93b86485f55c446492a2fc756e23a88aac15e5e942838e88512ab711d30aacbd88b258eff2223e4ff4459243458c45a6284b3917111112faf60b2708388894abc1c622a120e32f7)
(br 160
(br 147
(k 6 9 0x7d59c88a92711112f4c73fece830ad3fe5a50a221fea12f4f5446da4450fa497c2151115a66a8488af4bf01)
(br 135
(k 7 11 0x648debd3d45248355846d7af70bd4ebd6422aeff14725d56f58e87718258bd61a2c450adc772f6032309d3fed646c5695260bfcc62a4ad3dcb715a5b9dcf3311ee3dcbe314752c43b99b0120ed62f4c91ee4b8975ba842dd162ad2eb1304c62b4c12dcf32d)
(k 7 11 0x2ce3b8773887ea64a1234bf0d4142f58f011a61de0a214bd0e2777e8bd0995697ac71235697a559de031b0bd4b9421c4838585ec6c2f5578da530b29241c448dc0646f7252284c925c63aae3604b95357a49dc7b98e306ae850b731e3a80a8646ff)))
(br 76
(k 7 12 0xf70d39fc84649a7294b45b94d0cd5bbe4ff1ef1196c3c13efe35457b388b1297a97a712545e943015b8ff63863af4b717a43c915b98e3f17a5ba047ba1e4192a31e02ad3bc8c5097a7a89f17af92c62229af52467ccb46396311b3c9c8d8f73fc3fc5e957473b8ff7b8a32448b1cc775bc3e5a3fc43ca9c065a8cbe458863a1a6150c7418e61509922c4c769c464f5d)
(k 6 10 0x20a64c6cff0b12f52e2f5ee1dd6e32464adca99febd1ee5bac65b0f1154645896e5ec3df217b0f7f8bd8289130496ac4a116250c563a21e41af4b5ac62327))))))))))
(br 71
(br 143
(br 100
(k 7 10 0x9322e3e491bfc45a2f0b9c8f9246ff66a8c1f53e4751923b0b3bc1c622799fecd5090b26692a42fd266ef4e87aa32cd27c4fbf485bbd32bb1462ee661fac725c9aa163e58a4e497215faa38b89abe48e9c44ea3b0b222ef3148b88551a662149791bf516b1)
(br 105
(k 7 10 0x424f521a85c9c26a5c42c934caa479861d0448a82a585884861b1e029921280a1a4250163d041dc40a82c784b56462167e881809f46399a9908126602c39a84f8f6a0c2480a64ab9419381ce46a0c24f52970163b0e22ad)
(br 80
(k 6 9 0x11111b230c7126ef4c881548810f38ea323fdde9966aec28dfe1d445d46ff8e88ba4c8b5288ca4cff7cb0420d2e42cf35d8f34588ec2440c5c8b518ff1468d968bb22c45a5c51bbc8ba1263a3646b1)
(br 75
(k 7 12 0x8ca744e932cd0831cce246951334918ca9448d32a91f24694a1133ce6a7fcb41fa77a02c72ec83a899b234cab43893915309399170c646c24779fa69a887a9fb17264234c70922e3165663b0cea314f522a8ea1a5454f7e94455e8a4758b414584692363a643d66a6291348dfb171fa6291718b2b4a82a8d2fd638fd14186bd49abe4c6c3061a47013f4aa48c156470162a2e5ab1)
(k 7 11 0x3e4d54eaec43424e52fd60a945289ca04992ee6a6a8bb8889f265170e6c37c93512384b549abe44cdf20c33330deb1163ab44dd4622e8131d5a548519870b23afd12651be58211721d46c314b22e84ce4a90c342517aba1546b10cd809177e9013f66e26f51214a0aa61a07749a943baa4ad0ce19e2ea37fb047ea120e70956b1e468d)))))
(br 119
(br 136
(k 7 12 0x69b0c4989d91adc2333f4bdee9389309d6a8a8a8aa59f6828bc8d6ea9091a59173dd0a34c92c4d2e28a274e631d454b84e9ce97235b895a0c9344d76c90ca22f132132b4360a4ad13648c3504894ae46b11235b889a5c41a2719226ab1621cd8f2334d3250491ade2e4bc2a30597c4c49a2a69cae122a28ca0cab18e31e560da405235193b4d86ad)
(br 80
(br 132
(k 6 8 0x1268d08bcde9a42d17a0899c65170c799c4c44a2b2b82ab44485dccc89cbd5a13a56c1431c7656b1)
(k 7 12 0x2dd1d10b5bb5447616c9049c1576216d5474958918cc156e4150b20a85aed9231c86a3abb58ccc8590b8e88324c8e86920e0abb9990d20a28c9386dcc919dc82cac4de465960a30436aee1719a09bc0a586c15821053fe3b2b58a2c5d919086c8d8ead4183de3abb31d2669a6442863152935b8551a4cd21aa519a96b24a08699c8692165b05608274ad9bc5418ca39bc749ca6ea0c356317))
(br 150
(k 7 11 0x226c909ba2f0560a8c3fd0d66849c6448ca6ff64adc2347fa248aa26226972162e81115458774ba658a22e810c242a3442c15823fd1312212234c4d2e304692450b1764aac8b9213050121a80d051a4050d1564b99b173fd32434ff6a8a892260ccc2462a49c34b1e46c3122244a590a6960c5e0aad)
(br 73
(k 6 9 0x54c5c5485baa557230bb5688d548a91534115a832368baaeaf1924e569096298ed30815680ab578b92b84add530508badc97a26bb7ea0ac9)
(br 66
(br 164
(k 6 11 0xb1849860eec3918c11238693f48d1b8eac4a5a0aac3a9aa4350952b4c30d5a4dc86ccd2321a4be3b6121697a6691cf448d3a1bcc322d238ecac89a46ad58c143093e5288b4955647562c9)
(k 7 12 0x22a2c6133521686ca46290930d631d22e45d1b7f91b45e120b18da533d1631d183258588386d040debb9988ec5d46117b091722e7a4e656b114ac126684a2ead4188bb042ad1222eab23a6f9cac587050a58ea0ad30ab8e93312555c6c4f557177e93315717828a09339bc7455c9616c9))
(k 6 9 0x4c95260a261e4c161aac2dc9156899a46b754c146295220a9bc8d5ad320a0e69d2ecab296162ae26c9))))))
(br 137
(br 139
(br 122
(k 7 10 0xa10e666b2450992a50f9a58f9a891a4d52d4b942ad0a8cb52e4b54215194d34a8ac2fd14d586971d24e1d5fa2a2734698b2d64ac45898a19c7d60885b04475fa53c31d2e6ab118240b150a0eaa8cd4a8cb412258bf696a8b2440b152e4d464d444d52d40b159aab)
(k 7 12 0x2a632c507ca0a8eb063231c4163206930c16a229616c120a86a3ab19c840c6482ac6caa1097142cd8c8c92058a23440b155a284c9588ad15a938ab11a1fcd2ada8b049a8469bcc9a8ac60a32439956c10a8b060aad062932892a2ad918970972aeb2b0a1425eb225ea26929ac5fb2d12e3e41f27f4cd450612e66c6592534a112750cb49a9f2c914d9382fab66a43499a7425cfeada8c156311))
(br 132
(k 6 10 0x4d4205430544422250cfd3782aa482a6ed515a54b144b91128450cfca4a229782856c14a112e25d02f59bac43d42360aa12a269c455a1432313588c1562c7)
(br 76
(k 7 11 0x12d4449192f48d422467f2671988a0c143019192788b4d8ead097698f724cf562aac559ea0f33f58e9796834ab49750ac424cf54455a13596a22ad0639565ab14b87e9eb373dd563d47a9c5924351d33448e4e9b879cdd1948d8e7f0f92474d4464e4fdee223272ca8e9f3196395542bb)
(br 146
(k 6 8 0x14291bdc4b89f275924648cc44f90f993a16c950aec649821ea3bb252e1ea4fe46c1315eeab047582f95087ba8622a9)
(br 153
(k 7 11 0xa90f74194282ab46087f18c8e885828a17ccfc34c85649de6e214284c2c126a8c98acd0a18ca22a97baac2acee26b19216c919255885a74ad2a50f059f888c14c99387ec74409430b2b250c147e8f528616c99baec50911106f90833191b0534d5a3e51126a285f27ab2413a56a0e222232737c1562c7)
(k 6 9 0x3e55669a0a3f50564d243e55a2ad8a6089aaad92f5182314c194a0a20aab64cb47b8cd4b84b9ee31aad9311))))))
(br 149
(br 105
(k 7 9 0x109414f544480893a4df2a921242444612812658e3cc3d65f0940422c1497a4f1161ab48887a94315445f20fa938294144505099569530110d549494550156c26462a4a10a9a4a830515250c341868254c2433429aa49915a4e8871f55341153259fc45e6b7)
(br 80
(br 91
(k 6 11 0x5750530482a12a92ed230978b87f186668498cf31173092545d092d8ff26509af92520a3fe228e86d4762e4464a61176994269618f2518f1711a56c264693)
(k 7 13 0x2c4a0b0491926c715a2ee22529920a4ab647092471514a8b9fe45e470d0978b98f1158886a128aac4c146d4488882a4d82088bcd8e8313a5292d474aa8b589531f21a4f95062212ac98ea0a935dc9c40a46889053e5821ee931f3530f74ca13235dc647f8ff8e88ea360a11a937c849be456a0576a9))
(br 100
(k 7 9 0xf58ba8c4453abb0b9be505498631737ca4d233ce223d48a8cd88bcc918f588a4d32b71339685ba2e3a1a54f4ce2a215338285bccc2564e5ba2e224144890534cb43e4c691c444aa6e4b646418c551bd62eb1)
(br 130
(k 7 11 0x7949adc49861a154ac112e1ecf930cfe18c8324cc39382ecc32fc463231c498931a4a58b88561b051a444935bab420cc393a6a5b8c311641987270c65692330d1aa484d96cd50a186184c3435072712eb788ac448d6e2ed0a2ec919e6b78892730446add26a9)
(k 7 10 0x213011fe848f72de0293162868a32b4b17fa032d0c55696e22a84a8d62f515a548ad2c458b150a2dcad3148a8c584ac5ea2c497adc58aa6221e6b711a2de2e20d32ad0f320d322dc919e655458f948ca320e2e3fd010854a8fef915186bd586b196a5c2a4ad7c8ad305ee2a612182ad41856be65a2dcc5304a51355051a4d445e1b41418837cab5ea3ccc3038a75761337ab1c79840b1deac356a0e2319)))))
(br 122
(br 133
(br 88
(k 7 11 0x630c21868207afd84a2c619358484b98e828d12e4584bca44b916bec74de28c8330e6a5052945502214bb25e46ab0429764bd06462832345e1a176519174d8a9171464b98c1e8aa8b8ea8494a3a9989723aa38b89995d2ec745292e42bf516c9)
(k 7 10 0x9721502ab12210afd1f502204914b84ca2c971421cc17476914cb4d6e5db2418a8d069adcc299a084ccd49ac652211aa3119455860c28a9fd6ed3408368d34cadd42ad15a1875152852ce4bb1357c8619d4691e63a855582994145cde5b9d4f92954210aab2941a50235a8d92c1))
(k 7 11 0x2dca52c499c74588732a6b5b4d6ef91621625291564d4e3af716286bcc378b14962a26450532b730ca0ab452b044b9424ca666184bbf682b186846c548a91ac51fa2362ab184c8c7c9020eafd648c3528c10977eb2461946214cd3f92ec5558a518a4b98e8d0ba40be55a0de8d294c911b35085559234b992c503fa155625299a1473649234bbf5620c939d4c25e42848b18ac8d6f17))
(br 80
(br 91
(k 6 10 0x213173fc318c12a44151d54aacbb29ccc608d523552212555dc8c58919496162c63a424d2f3133265f2808299573bc9456a661601ad3246ab6474d2162b6474147612d3)
(k 7 12 0x7ca0b191462163b0b34ccd1020c28d919a6c718e25d0511b0907f25e0a84c5c2350991c56a220282a1ac71232760a8a93d2263a48e1a8b93831a5c8e923476128ba8c43444c75ee294554ba2e16b11ee63916119828ad14dfe18c5385aae660a9214c611a85a14a6ab9188cc5c45c2c82c8d0622c23552669bc829f285c5d46c10a97f8a920b2719319798c9264b10dec1918204992a8d23b23a649de16bb))
(br 150
(br 86
(k 6 8 0x1868c85ba64c38abe46abfc11a20c8d34c9d870504bac5fa3f42e903190e61ce66b77c8acaa33506958bf499ade0b17)
(k 7 10 0xa99cc86bccd304946330d1aff18a1cdfb1760a8c45cf71f301186ff668489d47d1a68ca547e9a685648ff6290526661bfc828a71760aac998c34cc135128b7f89396e6941445bfe1a1324a8a75320ac308d316a6f78a84bb0c25c8d61b1c415337e98a8b8d85bbe4215519a96f050a31cc9712e55a167a1cc97133318c925ea68529bf62eb1))
(br 66
(br 164
(k 7 11 0xa52c48d8b1848d5474b1548f9404ff16309629fa116c10d2b112258982c385aac5495a52b4c30d5a46c31ab425cc6105170b58854d3f37916b154c147e9465287eccc82a167d1828b55885ccc8ea2d62c9)
(k 7 13 0x7eac4ad1462958630d5a8d031c2463a0c5192e41a2d626084ccdea95d845a7aa52161167118c458c70b8e91ab112346ab5870506288e9a4a57ea2d6251b2448c61a831b828b1849053fcb13051a41482b04b15482c516f70eeff16309628ff46c6498a5895b237e8a30eec32b66315a648c30c669588f76094c305168385aac4258a42d9252840be55240480cd480a12812955ad3))
(k 7 12 0xa52a4435154847b30d014cab410b619235b9e55a144a523a91add53050c129852aa452b064630460cd50b09733532c561aac48e0a8a89d1e639a44ab2ee16c915a132ad918a09aaad11d3555256c2d6e13255c2d92d3)))))))))
(br 119
(br 80
(br 132
(k 7 13 0x89926771568692b3e93a28d1ab708fa2f37a688d14b5123f01a0855b4e224cc3dcad2f2dc2ae2641b1e0aad133055906ad97c4c28ea37f84b90e5bd25454e897a0d8f2b828459773323a475124bd5a8320a5362e1944488f2b8ea8e6e15b4d12ea525652c742b65e95c45a6b122616e28b6551bfc21c69a488725cb7a2a7449b1e560f6bb12e83125859398b92b8ea8e6ebd)
(br 130
(br 139
(k 6 8 0x4cd1620c7b4b93723b3951ac419c899ed2e15b3951af41bc8351834a0c42cb556c1058cad192571d5191d49a66b7)
(k 7 10 0x1194e8772f58e930c63d8ff418349dd26bb0834761624e4e08ea324d01596560c75ea4c3f92649d370cec741aee666f16e44d23a485bb1d2625691add46126b710d106c79c915436922326f31ea2bb998813544ad46b70ee56a323fe56bb1274ad2641b1e827d18e2ac91c34c76081b68a476728909d4b92363cad628b))
(br 127
(k 7 10 0x15b214951d1764756e0973daed064346a97b25484b0a5644c7547370bb2ae4a2ae222ec9caae3a1567723a2ee4a8941b2445d6e5d88b23aaba18bb998b712e3faf447656bb4986ac445e9ab2516f4109b9fd7a2f5831751822592bb2668baf48fa668bab5072d0ab28d821aa612655a304c9354a99aa85af64a2654110b5ec96022a499294d510655946b1868c713349946bd146b112658ade3b23)
(br 133
(k 7 11 0x32bdc772dc2ac9991d2b686bb318bd24a12f438ea2486a2aad4190d455250de5bc7547371ee24a4caf52e224ad518773dd560be35a8d6f2316e5585d9169d888651375da748b89d3baae3a25cb7112224659b93abb0bb3b8772263a2dc774eaae4ac913a06f55a94c9608c922244c83649f499a26519333dd37419bc518ab43506995d9232226a9394fe3a4ca8d6f19)
(br 134
(k 7 10 0xb1518ee20ca344cdcd30b799c648c9a62dcbb968bb464d393c442827d4295a156a560828d526f5b883127515174f10a4bd053358c8c266a9378a0a958248c112569a673371395186512e41ab4d252d056317)
(k 7 11 0x1ab2524a96c5c28c935ea46648ab31e331d12d45c3b96e5895b236a9378ec544bd2720d92354bd9289328e3218e6acb68649d250a35e89faacc75dcb62631c6aadc51af4b118e5e9dc96a8aa1a4a8916e63c64ad91c444dd022f4b18d9562c4bd6384b57b1b16eab024c83a09557a20cd356b1e2301))))))
(br 86
(br 130
(br 97
(k 6 11 0x2445598e7f858c8e9285091c04f2348411fe10a9f28e466960843925232d06aa7ca391af4808d548a4c122c7918c795863a0e4f11)
(k 7 12 0x3fcd24ea0cb716e930a2c452e4994625eab638276467324d6e9992b49e827d0972aca320e2225aab60830a225887b356a2970da4f5510c12faa33741a8d7a25c7b1227308d48a4d6f17106498912c69220458b1c588a340c5d7a0c7525450974e95663d46272f0837f98e5bcae2309))
(br 105
(k 7 11 0x44b54a50ce3ba058630d621034109763a64c32c5fa50446962c313e4b8a0b1cee49a66032314a1a4a5589410ab4c94a55c9eced02c32764363eb18485293540b0c9da3eb17ec5c8b85192f1b25eab8485465e95a5c4bd2b848732827755a658e4ac95a4f0122e93c358711)
(br 85
(br 136
(k 6 9 0x45c2dd0218e614cc8480cbc30e1644cc3186245330b9ac648b8a59cc970feb116297a82c74c87f28c1e53248b1d87230b73e81a4796392283618970f789aec89a5e15469a092361b1d332d)
(k 7 9 0xa52369091ba09212a25bc56469922e45d099a91b48d17a0a1446d17a0901122b791a4ca0a363f509485418b848983171061dd870b8c917282618852c62efd4046390b0d91ceca09868b8c31831721a8bd051a1dc3eadcbb21a1e602405fec7126914c88bc35ab2d))
(br 75
(k 7 11 0x24c4c96f112822f4b7888868731ed8f1105380bfd320ff88af43c922d51133990649a662f2d0bda8a022de220bd419e682234d5282bd444b18b886a025b47c63c44a0a2280af4808a228343a89dc1fb2da096b1fab5cbd43a899a8325e6a8fda0a4d3323)
(k 7 9 0x12251c2d091225d98e9912260a764ed023061aa522e85b5449cf74c98e4349113248b1d8711091126b73062e146869aac32de1620c5e8bd8ba8c16f3548a829318e868d54353e1aa9149886a1c8a99c908c5809625f51b0e468d)))))
(br 98
(br 85
(br 59
(k 7 12 0x48c8e891a66821922a485a0dcc69cdc429933d8bbf426442a36470126a4d53223499a082a6829311b2330e2e48d2113254d063aff1314051a3f48da09418ec241f48d80a4613b216489daae25cfa99236830b)
(k 7 11 0x8d1929d254468fd64a24448fa45ca4c8c4cd041f52e7f9ee7eb24a621657057abc5c91a6a48e8264bdc899fec741a1490a3aa0891ca51d2268bb25417e88da2f418491b0fd3491a25d153ec8e029310245e2612a24c6921513177e8850a69714b51883428534bc5cb09131d7f89913212e7d94c6e032d))
(k 7 12 0x45926b70ff968ff8f8ff0929cc057aa30932828e9dd323f5015b88b945a0c7d6207d47545a0c2c4ca3aa0962fd24a155323ec057a2648a9fe3f4ff8bade5a971418e91d22e4bc6cc70c38f91f91c0431e7625e3efd58b4c45c8bc7dfa24c4e92eff13a1dd164bc2d6ec9))
(br 59
(k 7 10 0x4ba0a20c889f592bb0ff305012ae88c1482b4d865daa449849aa6462a60a21688a7592b720249491adc14e16c388882cc421ac74cc8448d522a58663c45aa25a7fa172120a85a048ba1631e4625f298988b1f48347499a1c4592ab)
(br 73
(k 5 7 0x2dc8096e8c9a6cd086b4d8622e23667055baa42dcbb8884762eab2de0ac9)
(br 66
(k 7 11 0x186ab11134c88c1586a930453d161fb2928e7fc7494aaa2529ca3a6f9dc8d5623b0d3f5a64c445d0618e2ba0d864c47fce5175782ac44f9325750514345c7562092a2e83969258ea243e88bac63a485119694d56c9)
(k 7 12 0xab05b9bd562dcc38caa4aa88b4b88b0f643b0e0ab10639cc50ca69755976c90c33044bac646202b1698bb146c18c87faed931f25a888a32ad8612388aad195b919232bb09796a32b766842e32889f448e22b723a4165a20c0ae9d31ce65d897d3d434b94e22ab648aaa2c9189788aac7e845cee1ad322e12e8b88b244194320d1661c156269)))))))
(br 65
(br 155
(br 86
(br 97
(k 6 9 0x91b1c429ea435aa183197c86921460abe0a9527e234d3638fe31cd33c82bc2c7f5da643f88a9f3194150e354f91ff0557a444fc6355d432b8609fc8ca0abb3b840c655ea5)
(br 76
(k 7 11 0x39921669dc1fd424bc3986134c8ceec7117969ea50873244ee1e68bd643f65a3ccef352127ec8d8e2a2fd216a0a6a0c341284529fb5191c247e8a8bf62f2d14a9a9fe5047e9a4d591c857a970fd7f884a034125e7f26a2f682fd9182bcfe16bb)
(br 139
(k 7 9 0x13ca6c10f94294220446cd5eac709d3d85d4d4812965e0ba8d25e8163abc5287e9a43d984a15e87b0d33f4d22854a5358a5c4094a1fa692057a1946d1fa699a5622f43f646214f59a8693f8f52f47e9a6852bac48a182bd204faa3)
(k 7 11 0xac91940c2c55c8c2c61aff11963869274a15d8ff57c14464ab7c850aecc782a463544b9a4bd202a514ac109786a0a7f846c350191a8421d5e2167ea1d465d90563a06827d048942c73489131d1a12e5798434a45aa10b3cc04a1528a3069504c2970691852e8921663a857a216a31417ea16bb2327e9a646b1d0209e47c42c8e7e4ed414d45395a8c82942bb24634c91cd656970d3798972848d91b1d6309))))
(br 80
(br 93
(k 6 10 0x4bc89844c0486bd64648e0b432827f8ff8e8b11ed4182c9c64909a08f5435098e8c182c64286a5326ba4cd090a58693a6f8285cc811be3341495ee13c634b8bd26692b24ef0b)
(br 87
(k 7 11 0x414f71f24686f1a485a2f0d52b04476164687ac7c5294337c76823e48ebfc7fc150b9988d4747a9130b23a95bfe1234e2eb11197b82062ed30531853a3e91b197c84f5514e63317829510778ed0dfe4fc4ea5c4693a7708b8c9338ebde16c9)
(br 85
(k 7 13 0x13a5f14645a347a9fc8ba0a28c7d22a9d1223e8be318c228cab1d22a92b36163343fbe50519aa0abaf78cb248e9f285a2e3e41f616c9296ba1d41be16852360ac1123a192346864d748118229c1632c7)
(k 7 10 0x8d31c20a8b98d2321a84bccbe0d38b97c46a1d46264369a4428a89a70929a952eb10fe85837b54812385542d0e495512747fa2ed51332710250517828ff8e9232242998e4a204ff84c2d2e4049191b090e229c158ebd))))
(br 98
(br 85
(k 7 11 0x4051d45cff0a38b88921323146f7458fd4258f3b027bdc30dee9e95c27b1cca212609a45510945cc4c344a147ba7a2748d8c8c342461916f71fa84b1d12af10a309162bd862028b30d1a2053a0e630a035d19a8120266b0d327709928899109399328b03a97c698ba8c6385d1a5168558982264a0a7502f5)
(k 7 11 0x69b0c30c9996832b0d0a0ca44c249930d7a45c1fa2c7e97a2ea64c37aa5c1a51a2142153245a244c86d84a2e650e64ca1248c919962e45bd5620e258cf425ce625e466510f45ce258bd57aa308d2c5224b8916387107adad1937a34388c2bd4e8610ee8525dfe184858f691119504c29d05d459861594d633253da5d023dc42cf94ba044087b3dcc29d06125e3a8bbfd92af))
(br 88
(k 7 12 0x30c34d86892167e91a6994c619162ec8b25e1630c97699fa691056189925c50d4982b0cfe22e61a5c5d9864bc761625c5661a7cb0da6475172ba8ba3a82a25fa850ff42d862168b23ac344880a0ac397882ccc7fb0c7ec5ca6af10f264f34ccc304bcb4ba6498629c5cfe22f4d4a4a892f0d06f5592e61c74c9858aea2c9912f177e8639868b0c229abd1af5)
(k 7 9 0x11710245d92f51ea2326920a4ee32773d586a5192325322053a2640eec18cb0d4abb0c2488773d47aa347ac659a3dc4091748bd4575ea3d5030b64aac408415865d186b5863984de8d12924a948ba0a7c917858f961a0582af)))))
(br 143
(br 86
(br 99
(k 6 9 0x1fb1713261a2ef90fa4c942ff0b16291a135a8a648ba12b126a8d7ec8c205aa9a8c34d5f230c8b89f61bd6231922e9a861bd428479afa76a0c2622d3)
(k 7 13 0xb1132284818cbe4132bb8c8b169c445061e8c8c7d0469a32a0a961618625d32d313230cbb40c666a4242749784d5e4625c28c9784897a0a4f0f1322ec7361c645887361b4e234522e34e9a11af305dd5d0255d4b0b1a64fd1a464d352c5e82266a88c3a2c6429586d388c34619194392e0bb2bd87197c90f2342ed03190a58b94188b4e12d50994b8fd8b95745c8ba5e46ff))
(br 98
(k 7 12 0x12921e919237f89d3fd92bd12522d2e1fb1725c233572788c9a64f8b88b30d2e81948912336b232811fa8bb253a10e3b8898b9174bb25fe3e4469029ab4d8eaf048dfac34252e26457c5cc32461cd168b87ac8d8697948af2128ba8c3f4c94b62e977f8990fd4252f2334d8eb1)
(br 80
(k 7 11 0x4245ec44425620f29712f095ec2c5d8f942c2470985d157a246f5425629d28223491a828ba958245c79c3c519764bc8c8894ad358c343e50b5e962d5091c2d2e25d6213946b255e49d76ff0bd1f5f27f901918f93fc14e221c4c114df27fb264e325093fc45d92f5468c92ee3211184ac5a6c7)
(k 6 8 0x97464d31a68cabc8c87fa169964aec45d461f31921a63a355e43c45e53195290b64b041eac37e8c3236462349987863a2d925f4448a6a5325a6b1))))
(br 137
(br 139
(br 165
(k 6 10 0x18d5e2342349d508c12755b191eac55599c5e962232af4e8af6a8c51423eb04af559ec232a125a2fab44b5eac555817d8af594885af5aaa3)
(k 7 11 0x4c556c518a30ab463af427cab30b04578ad2f855abdf2b11195592f638a56aa844bd5621a63cac20abd4b58f2f9c90d17a9d31c4ea1a63a72af1f252a22828f596a72ab99d4418eaf609110d329abcf55892f4ac5e9dcf550891af4af4b42ae5af56293348c31d425793349e23051aa3d58f2d56d34638f63f4c51fa62a14770c98cc4418632a15583565e7757860c345eb54628c12f4b15091d473f))
(br 132
(k 6 9 0xa12f45d90557a1c8283e95b054ea5c3164615e8717a62a5e5f0f17628c82abcbb43cfc415e622aaf1424454956c8c2841fcd388d455b0515a50c665ec7)
(br 76
(k 7 12 0xbd0bd87a7e5da1c94888a02ad2c68a2f4c587a5c0f942ece94a5c9d5e86993a9f58886a85772719a15a50c65255d89f588ab62bdc50933559624cd5a3f4f911955c45233ce7e3f48cbe45895af39388cbe50125a8cbf43f6468ca5a88ab65ec7)
(k 7 10 0xbb13a415aaaf15e559dc578a13255612a4653abb43cfc889197c91182864a5a2b632f50a18c9354455b0597b1c56811d3a86a857663c9c23264d7d5e192444f95698a061276331d5099cb38ee579ed56f719a2ad920f942d02af608ab13a1032f4b92f639357babd8a2f45d9235ea750d1eeab3547c9e691a4e445237b8f9232f597b1d4325))))
(br 86
(br 97
(k 5 8 0xff31c31e6a93891434d531d1b05117868bb2bdaa42505444f563c64939094362ed3)
(k 7 11 0x8710f4391c6292f6713a2edff270ff86b1c8a84065aff86a3243c63c6463b4e2243cff20263c8c3fd8f0da0a647c9278884357663c9e0a08d6382fc464f057fccc18a9d3565e18a9d4348c9a6d518a97878c57f8aca6a91cbcff63c24609fe4e862bfcd52752e24c4d18c7f9aaa55787f9a46a9fe4d1e4589fe6aa95461e58f17))
(br 98
(k 6 11 0x21e2762e48dfebd04bc3d179488ba8c5ea5dfe25d8eb121e43d17948506127ba34388c2f90f98ca0445deec94e823613196384b9ee8bb244b9ee8bc3dfeaf)
(br 80
(k 7 13 0x93c149fa1e84a2e7b87bb257643c93c15095e91124f0515f17425629d23a12634c14a0a4649a34998f7a0a2ea5608d314669a1c973dd270c652a4e69c5d630d0f7a1917469275d89745c339e7275e89722f5149c939c445d5e8d58bfc22ea325d7a14a9734d62d50ff10234bcd92464d36a8ff192f34681fe234320a8d1e7275e8712348491a6993499a133f58927193192868cc8d76c7)
(k 6 9 0x45c103194eaec575172361a26576405053fcf561a9445e3245da61867cc6482a1e3dd178698e8d60abc618c320aaf24687bd4fe31c87abd1a31caf21ac315e618af7cc5da6b1)))))))
(br 137
(br 59
(br 86
(k 7 12 0x222ab13e499b43f4a914b0b4b93542d5669d24af024e97113e542142bb24e0a69850c151122224d112860a6155ccc699264b9372849734d5e2244165a7ad4557170d544556222ab25c3490b8891942d4aa15d840a348090530a5c5d98ea15ec2449810ba2c8d2d1239bc04e6bd1194b4fe46b1d2e101b291a7ec8c9abe47ca5f11558848969a50988b1da699)
(br 80
(k 7 10 0x3044dca94b848e5ec72366a92f4cd3aa949af420485a4a9d6488ea16275f2c969abc1058cb558e3e4a5082d462e8d6084cdee82a748e99a4ec2c214fa4e896a3a857ab4d92ab21646455cb6224651d07b54a330509d8cbe4558539bc2e662467f2a47c8a5bde3a97c642f6464bd930b9291107b5493785af612bb)
(k 6 10 0x469326a888b348ea5c9d23a4453a4459b0b1ead364aacaf1561aa54aacc99281ef1154aaca788185b24fabb)))
(br 53
(br 80
(k 7 12 0xbd26e445eea324e930ce9f25c869026aabc23b0f868bb2f5024b5aa2bcbb9b84fc9c5197657bdc5ea1a97a7a64578f98d8bb3061a2bdab251a643891c352e1465786d4bac45192ebd9bc24216a8a8c81146d55e8a321a97588c920469c34d557c5c8c8e21c53e24a84cbc424d237902f33f92749843abda6c7)
(br 86
(k 7 12 0x14649a34d311a247015e95182a2231df2971194b4799f3374b9a6222a899a7ca5e9e9918e0bd9ba8c9331d1a2bcc76984364682d1d1f4dc88b1c869539b9054458f5143d2f0905464662a8d1a10ab12bda64b41fc8da8af47c9944b5630d0a8cd51197b1d2f17)
(k 6 10 0x24cc992b040c792bd413f4f3e9331964aec25a7aa5e2eb1025a52cbe2eb169abc45e5a5e9ea0654ba4d5222f2d24c45d62f512d4dd2e45ca8a6592bd518651f231d6240b4c928818bb255ec5)))
(br 86
(k 7 10 0x28c31e4669a7c63aac52d427ba4c4dc50bdcf628576354a110e93c15261f288b1d573311a091b1cfebb0fe935093731d569909382a4624e1e1fa46c8d0521e2848d82a1e8e2bc2c53546a8cab11a50976879b9051e7370a15dc8cd3222ab63c2427c9b8c591a8c86a4d1a246a324d420f697a7c2151158a8da624c0d2b17ecb490a5a264a599a8116f39ac66af52320feb19a94b2973369c455717)
(br 80
(k 7 11 0x2a442562d319245d02234d30de889031710264bdcf6af0a9354939279592f8ba757a931392a254cae8e26482a465ec266e17a99495ee25b370b16ace62ea310264a0a435053f8a9a4c40a7e4e27496a46817b8829027b20a5e9624c9027f9b8102f39b8b1266467f63aec3d51a4266e13237cdd8e4e52d2669ca5b61266234649f67296a24848648fa63d1b3982c64a58c966bd62eab)
(k 7 11 0x2a4b11251ea9964aec63864953178888d45d2611726502c90738b932b17aaac24d1a698b155abc20413b17699927b22e93578a39237b85ea645ec266e8d1099bb4cc9123469923d6524ec5d461293e4c93eabc63a2f2d0952348157a5b191524dc51a124e5fb1731d5e45e5a8913a609370c127c5cc744bd556c5)))))
(br 143
(br 59
(br 80
(k 6 10 0x25c1c5fe3fe663fcc6325e6af13a548ff1fef35792363a2c63a3221ebd54a4c809230e24ac653a233112961a48c92a470b3ce6e07c9c5271963aec21679b255ed3)
(br 86
(k 7 10 0x919013053e4053726ec3578a949a349187345c91c24999b92a31c8d899a18a52354117b0921a9ba66467380a5c809374049ba034146895217014c824cbe5354126c25aa24c849864cd2427c9361c0622d3)
(k 7 12 0x45a464bb0c6694a42d92bb11a69abc18280b0e468786a94552e3a28a869aa5391b0d2e30da6a901766e9926aa0a3a9369830e46bd404fd1414d5324057b0b07ea64e62653b1d0abd1586ff2824de32f94b8c30ff20586971374e92e45b24203474d51a187294081be52911e69d64b4d5ec5)))
(br 80
(br 99
(k 4 5 0x18c8b24c2228b5895ed3)
(k 7 13 0xd33cc5191c8ea24424f33e55269d1c5195ec91095190e2f4b14bc8c34ca9849272a4d388858a8caf49c87858472ec42d4669abe6e812227c8bd324879a66751887bcd3e44485af52f1b11d12ef313e4bc8d7623448d1624e82a56089722c5dc8c25d16f324646a16a322e5792ed358c3418d2e25de6498670bd85952975184599c2a5471721c859529791bfc5492e42d4625ca35895ed5))
(k 7 11 0x936689b926a36085190ec324d520c77aa2d628d152152859fb231e75d45d629715e31c2962e972bd62d31760d363a2d62c9086c8c608c363a7c9322e15e6ea346891a54a0886c8e1224c86c8d33014b891c24c326f1724c8b98eaf2a266a5da6ad)))
(br 80
(k 7 12 0xf712531bfe862a51979abc9990931adc18f435e829d0c235193792ef357846abcbd54a2c1c5015ea321054269292a02bd548254c113dff4b20a7f9e62a49d84c8c4aa4a7f90184c3ca588ac950191b1d6e9310149486a034116e5965e2de3b0991aec2653b18c63bcd5e3246393b4122e79a351d102297174ebe48bb556ed3)
(br 86
(k 6 9 0x5b8a949923415011524890557cdd868d13291909799269718630e0a6a9114c8206826ac2484bce6e187054a9092469930e02d3)
(k 7 11 0x464c91761828d4144bc6586a50c34b860bcc1ff0560b0d1a69abc3060a304cd4688ba1e932ec8b116996489d23a7cb3482b55a6b722230501468f7444f98c8b724e1e116b72eca69313063a4461a4051ac38284363a7c9aab70f941636869056ab0da6a9115406463252643c455f27fb253a3e4809f21331b49b4c3fd014c8ff8e9017c891c25015ea5d521ec633ccc318697324275f279b4d5ec5))))))))))))
(br 121
(br 83
(br 141
(br 105
(br 97
(k 6 10 0x12e31c77370859b4c729936ad87731e6e850b1314ad18a56a7cc79bc442a66a529294d4ee2961a2960a2b6aba7e231f)
(k 7 13 0x21e88b144294288ac49291f828b12b44fc66220ee88ac487a22c5222bf8ea4407d4091aa95f93b21490a4c4fc455a1353c9229923428c914c91a850918e91a931224cc458a5654727aaaa14a106d2b6931158c2408a4f9cc1ad0a1c49149942d55f84bc44a10ad4f9313bcd68558a94528275023a85d4fa3a85549921928ec3c1dc9346c25116284b9dd629b))
(br 95
(k 6 11 0x3b7f8ff3d83b61875204a525c5293cbd4dd4c39897619dc1371f4dce69f07d2f49d29f1d4ee221cc4689d5ea8e1219c12275a4a4aa79cc474ea469aa5ea8dfeef)
(br 75
(k 7 11 0x3bac493952779131dc8b3be12bd063917375e88b56cef7f89b992bd0f951a1ec10752f4ad35b1e267d09ea3a7560836a25622c55a23a7cb04c949a44609927789bc2c368ee43c6d9eac447e1677b0516a507758840a15823fd250c70f1217f8ada29214450f9894b1f13a28d924b64287c4c96992ef5ea6c88921415198f844c96a6d1990d4d7a46485cdc4b503133b92d17b5b4dc5ec658ec3)
(br 135
(k 6 10 0x11124c398738598b371372771923516a50b32f6162f632628932f449a345198ea1adc2463bfc6483c91a64cc63e9b0b328c3c9cd52628314a94688d64a4c6098ea10e6bd8c88d3253713)
(br 55
(k 6 8 0xa7accc317a60922304bd7886091177af592732ae53d1fa99662f48ca85dea317a508ef7f8938992217a60c1586c7)
(k 7 11 0x1468897b4f27a56c14314a54997b1918e4595a2f6328d0ff3be7a17aa517b138cb24779664590b9e853d929114f45a9632a108524d825e82f632a315b30d7ac74684899c8fa8de217a60a8c48b1d420e6910bd89a8c49d22c76491c51852b0452af5162f58e18a5297a8b7882f612488b152a2c4597a48986c74684598f112f59242491119358daa521246464a4566a31161d48d48b1d4337))))))
(br 133
(br 105
(br 97
(k 6 9 0x109484853d457a4f4f053ab83eaa493ab6227a815b1911b1d548dc6aa5cef37127314b1294a2314fa10288d155214a8cc85ab1f)
(br 87
(k 6 10 0x28a1294094b538f91549c93d169e23f454850fad9cc49e0e276326a7291192bb45a9a963e83109979454bc9c8e7278392f12327a784d68a8114a88ac4938912747da2b263e63)
(k 7 11 0x8924288c1cad0ee5087348885284b71e3110ee88a45624443ba229162c741cc8ebc4d544436a4e8ea844ce1a4be4e3c445b563a8558a944747d234ad9b8475117891d21e85444e6474776acdd624dcf11359b9dd1162c2448822e4e9164818535469594d53264d0427533110992366a4662249c7364a449c8da13b27a294f2333711a8b99919878a5ca51948a058af5)))
(br 135
(br 122
(k 6 8 0x1e6231f0bd3c8512f52e2f47d64cdc12e18d923cd163e5644b8c9399f66e81040d0511628811024b99d7a9d)
(k 7 11 0x8b1624457a3c8bd649cc4592229444a2c2b6225e9ce6e28aa91f428516910e632516a58fc9c448a145888b14b1399110b344a146aa845898a1cd6e7748839b14b121478af5364cc9d354588f15e9cd4b1d24e2333b102528e72fad8a31128b276428ad88840a22795e9ce6f0923a4a439ced2f8ca4a0c939c843264a25cf132643452b28894b1da192922252c748894a64d1426cad3188945c9e3eaf))
(br 147
(br 120
(k 6 9 0x4dc7c41e222444d8f93d26d7a7326a528c5294529363e2c4c53262216260a949150822290d2e0ea50c264a6d7a8b122245218f85ec8444a460eaf)
(br 100
(k 6 10 0x7d1ea911ec9b0a9a0c9b14f4f5821f68a634087b26c1f68a634eabc244f525220e8a7d8f85e95e7ad2e9e14291081574a12f4faf59ba2c53c4ec1d5e1b49b9f5ea44c3ecdd7a73)
(k 7 11 0x4a982204a5998a5369228b0c145825d621cd826d08539916918f8369228b50840a942949b36a5c5849720e8a4f55558497369cd7a1824e89eb065213a39c1c609bc97a28b16a9b4419364d63e3560e11681274d59ea455f05)))
(br 87
(k 7 12 0x519bc2749aa04d59ca2a830515028b8fa5c4188383ccc949356a8a123a14a8344d03535144091a50b560f4b23e474a2cbe9641e67051338aa428f9334848fd4d3a2cd1f9488fd5d1514b210a5839eb338692153d1312e09740a2eaf1fa2b24908971eca2a0c25c83a2a2e5e4d4a503eca4a54b883abd163ef1)
(k 7 12 0x52c8897a468a55088d28612102a1325eb371825e9de64888cde3a4de122bb377aa0c2447314a5152139af6124ddea304c928abd4de26099204d53bcdd869706a93978c74f58f83ebd4c329e285122f633099b85e942ef212619eb37998a141c2225e9431d4666f090bd8c93583a6f1310577b0c324608815e9427d9bbd696a3)))))
(br 77
(br 135
(br 157
(k 7 10 0x73192792f49492964abc2456260873648c142840992735e93c5e9624550246915648575929d4a50d6985e9628305d2058a791f258b24e6770c52a57e3c8b1252c569a7c948b1529a6304c53c840b1440af51a2bcbd47d928b)
(br 173
(k 7 14 0x15278abc54b4c589922c4c97a8c95e82047d94b2464a4c698f264bd4aaaf6ce73058a044c992588c94988113a833257a73a28b186846cc51d78869982939491d04094a83324e6bd1259ea5a294c920666f5a993c649520f2649cc2c68e977a8f111f54992732ae121a9a043da74ffa3a5d7a0815e85d1c562971023eb2478a355e6318a1e5524c43c94a94c7da69f)
(br 189
(k 7 11 0x8eabb3d1e28e9537ad044a6923c553a0a7b27129469276484c4f58fa048fa629d4b9a6263072527c8bda0962988bf1e458c35eb1f39d1ca688caf45ea742f69a82bc64e324a0bc66217a9d1625ebc63a474475832d7fd0c7a90a2329d5e88e9e4c93b8f51dda616264c345897460a14649e2bd4588d54cff13a869ff5510646992634a55f33)
(br 181
(br 161
(k 6 10 0x4b5652c41cd7a588648c9589ce5b1325a484b15e8f92c622314af11939af545408324e6bd4e88d2f5e3271f2545653988d1f3112f53a234b2af5e3310bd1dc572c4e62c48d2147724a96af516ff)
(k 7 10 0x13a86bd4ae9e3311ea3fe5a0c17c91a49c4e524a4ff1529d1457c9627398d1c4b68ea0845af45ea5ab1448f523f2d28abd0bd8fd044b68e47e821924caf68af925a5eac4e634d3f271ea2b4c52c44452da2a047aa229d3c4609630d8389d3c478cc44b6825053a86bd63f33))
(k 7 10 0x8ea52a0c9c94892b248d318649cd0d4a4ef4725292a4e0fb4147418c79a0bd43255e2957b458fd4c5e9ea3d5118391d5043d4f252d4e3f331e2869fe2c4c53063a2627fa3ac53050a1fea2d54469622748d6498d5e51492a42789214752e3fcf1459453998c8ea957b43)))))
(br 105
(k 7 11 0x12d8ca2a90cc4628a558c741e26ac54649ab191524ec46623c4d5446122750d7accc82a1218af50e62fabe0e3c49d12259e67191164f9df4588c9c588d52c61a8290507d9dc359249d3b888ad23ac522a78b24f22c4c9093a056264c1493c465230cc92c54b1f)
(br 147
(k 7 10 0x4eaf43057af10917a97ac9113a9992428c15ea0c6097a3248518236af5068b0f94097a4a49d3551a1826d2442c4da48a342c4c13692283828b12f48d24521788ff2744ed544687b2047d4e9244490257d1a50d3b2111a4e88b13c633ea4592af20a8c85ec1477c4513a28969e2b13042eb247348888d0cd5909434548ca5b1306d5ec16f697)
(br 153
(k 7 11 0xf527241af40e2409bc835ec143150a1bc835ebc40c62ac35ea554635eb24325ea3150a2335509d3c4e254902635eafc2f51a0c93c9053c54b1f162295823c5195ec1d068b0bd3560e13a6ac1d1a3fcaa9826f06383a0e0a2750d13a86c1c31a5239894d0c83cb54930bfd92af)
(k 6 8 0x86c643c45ec1511989118e8c9444969930d7ac7c1933b20e0e8990d12ef10814365a445e2c908d8c945828832426f7888d2749c9e27d64d5e3eaf)))))
(br 69
(br 135
(br 157
(br 89
(k 5 9 0x1e4c916e64a34a50f52451a648f214a774f4468f3073d6ba5d0d52aa24529922bd530d)
(k 7 13 0xb71e4a11625b94a8d13b1f08160881628815e8b71eac55894a3142950a3bac5a62c4a5224529530d508af1f491062a05f21b52d435636b4a458a95924b17a4e8913d51a3554a2942058a3d562245528d1ea52b4c5794a295eac91525e98a792e862a1c3151a3c942912953e1c4d32a5120815ec645eadc5892240b1413562528a2d31435e9e4294bd9bb24e769))
(br 165
(k 7 11 0x19246a4c6aa8488926235431d0c526ebd3e83bac4c52f4e7091825e8d5142b12f4aa8c91a1dcbd5ba942cab79b88ed0d122dc8e943a2af67aff1924e852c9ca11e42ea360e23262974890831e57a18a8358992739bbd4949aa14a8314ac91066491a9ea325d24a8892f82a3a89a1838ac4a5102a10d52ea360eaf)
(br 181
(k 7 12 0x96d0c6a8b14697a47c1ccc75885d6a91b4357cc41b55e24ca1222a52be0e4a54144493284354baaf14abd8c8a11622babc5ea9513271122dc8d3b8af11a929dc88a4a2a65a89a1bfc25a98d35115064e53486d063e34cc54644b69aa08b114d554babd88c9e6ef5)
(k 7 11 0x12f0792867a14359292a5978509075929667071498e9539485bc74206a6f5a0c7c6a8c9788f15284f69a81564c912657942911e26aa964e18a789aa9311a2f4b118ca9acabc6a94d565e22c6baa58e91d17944cb5ff43))))
(br 105
(k 6 12 0x1223d592b716e889070ba26c4522214a14ed118484f65e9bc249dc348ec1c4ed274ce2a21a6d8ea8428a36cee1b1f0839368b1152ac49aa2241d118e8810914688aa350307445ea1d4b123612c5)
(br 165
(br 131
(k 7 10 0x1115ebfca523a2f64e23ab124ebd7f86a98d5e30457a94274815295ebd8ca0c57a3a244638a96aabca58ca348897a528af3fca54690917b2717aff17a4694aaf41bc424e8caf4fa235221e2b10c6d52055e12778c551d17b2111e6ac654aa1)
(k 7 13 0x11d1e277a6f09192325120fac97a8c914a1128399af63211e78a845449bcce32bd4443268a6a93d16d4f59319354da53d8eaf1429e8a14451218ea12be3291828893d478cbc6a86a9e34f23aaccdd7b1984c9c4dc5497a58a24508b14b5934f3d62207920c2f4f241bc4a199d0c49d624f57a2849760cde3aff))
(br 75
(k 6 8 0x4365a485e228a7aa06af1f1fec72221925ec855e415114654a17a58c45ea23ea1bfc505458f8578894657a6da1c16f727)
(br 65
(k 7 11 0x4ec8c8d5a1a5e1ea818fabc7f86357a6e97877cb4c921283c6676c72127a94a10552c75093d4e618a5e94b190ef52b2676102232a586c7c0c652d160a2f4a58cc1d5e4e48fc14f123e5168677b25ff331625e8c12f4fa4891930448ac458a941cca58c9054658ebd9885e9830511a2057a52c642c48db5bc55e0898fc1444c442355f1913788bd59327)
(k 6 11 0x9129449c99a3ef17f94a8d08d18d5e234ef415fe1548cccc6352a84325197a9fe3fca544460c14bd0f52f6328d222222f52957ac90e235a864e49c638c12264ea111193b267737))))))
(br 61
(br 165
(br 87
(br 137
(k 6 8 0x3244e95a9707d409aa4ea84326328d12e9493a43d476a864d14c17f9dc2a488c65054e88d4145493319285aab3)
(k 7 12 0xa2c148c86d25231e3311a1c9c44686ff1114a63212563bd49495f98a2492aa494947324c6274d5598bd23a8d13a46b258f19ad8449921e2c9388ff469347fa8b5513d4095a508a13253a4698e870f08cde58e20c17a4eb1e32c92870218a5499315485192327720a88919515e2465aab31053c4e22b49d8c98a649353257946b1eaa10264a0c368c94ea84409fe64927466f254a34c707))
(k 7 11 0xc131c629de850c6324bf778ad63c441de855f89bafcef11987d6c25e33135ec24648c11ce1e0bd89d1489c3d2e43c77bfc1aabd77c4d463150f639f44e8e6193070c6ff1fe1ce330f5188998d2e4643c84e9123caf6322f4b146c3c4648d879150e72783b258ef5041626ef51897921939119baf49bbd444d217f9aa774b88cc4449d7a88c158ec3))
(br 157
(br 99
(k 6 9 0x13920f1518657c9c9ca2a3d483abe4e8d07d3885e9f6321195e9ccf21f49897a50d621855a45632af46c3c112711322257a4ec6487a1a83893c1d0f8ca355e4641cd121b4794ac9c8aa35eac9)
(k 7 10 0x1078c992234c52a57ea321a6a95220e6f2528308d284da90967278c894ccc88933839672764abc608e619319232b351893b24276866a96671192454ee32450b55668d578a313e5f9cc3fcee598b350abd530f))
(k 7 11 0x3c52d2cc7aa124d511324c6839de12f4a49c98d071921a83a5231b255f330c97aa0a15e628735ec645ebc6121e3093d60e1e3337fb1c398f125c8ecf4895784bbd41eac7429474b90d24a8ea6294a25e2af4681454baf4c939bd42f4e71313228ac9ae9474442a6415ea044eb252e3544e91abd78abe3217b1321c0f3095e9cc8c95a509552cc6346abd530f)))
(br 53
(br 165
(br 135
(k 7 12 0x25c6aa8c5698264942c71422527d1fead2328d2131db28b324e46a32c72e863a4d3e91166848d54ba94939022c464c642c5223cb148ca822ea358ef513e314bf15ac7428ee2fcc94986296264d4c58b1dea73)
(br 99
(k 7 12 0x30c5457a464ad48c9c8c83cb0d5a7ac44498d550a222863a49cc908d62992d37ac1c11ab1304ad8291d236322c48d64846a3a6a97b192a256c14c93e8469199b9112f64f05618b128430d022857a2f5474d51b190bd8c92d46b25eb132428e8a112d77a6b0511ac9898f541e4eff)
(k 7 10 0x9112305222213195ebc4848ef939193be260eb4522693a4477c85fe970f53be1254c84a22ef93873294428e6f523a9392777a460ed309ec748e98e6e7788cc24f54760e20a284c983896b25ea3d41ce8ebd8cd4c6aacc4b60e1aabd8cbbe26a3)))
(br 157
(k 7 9 0x27d22548c52a4e70f11986890bfc2dcfb0d16e649cc48ace1ea31fe839de93921425279b839ab456a445ea84618c54893951a36322c52708156c642155a245ea1d4813cb143e8b1314ad465228d8788aa347d11aff07d254bd8c9391471546bd592c7)
(k 7 10 0x3d4c347c28e978990920c97978c311a50c2483a32f59bb1c11a214f562b1ec618a8ca6f0921af5119a3c4d462142458af51529f0f562b1ce70f12d29454aa663cde3a24263c7486b0cf52ae3bd22908f52858f099783c68a90a94f50f52961a88b0e3e2a452a124852d434649cdeb532127ab1e1ed3)))
(br 105
(k 6 8 0x445090815794b0d2124be1a4f0af868852a48fa6e73879dc86bbc84a1a8790f1aa58c26e64244095a0ee9158cdd06c7)
(k 7 11 0x3043b8d5598b13558e712dc4dc733b8aaa6e4b626f563b1431522608ad354bd5189d2044eaf4a510f52902d55789d0f940a445e8bd3e9229963c64598d5052c3daab35782a9de264818ca0c936385b95235632b306aa0632c751a8418a912a4e613d46bf166274913bd0f399073fd0d25286a4cb3578488fa930a12755e17522831de73638f53fc3fd0d3a98ab109b9ce3262be546c9))))))))
(br 97
(br 95
(br 123
(k 6 8 0x4745192f11119528549e35b51854c345897a6687154c4537331664d89b2f499a5a18acd98c46b607188a7c488a93face6f1b)
(br 75
(k 7 10 0xff09b1109aa333726e3fe4a8151af44d8a591169a0c88cdc71958434eb371094459a718da94a594b97838a6e3e52488c942f54652cf7371c6564ad5b17b251058f8cd889c48f91f594ee5e87d2948988cde36a914b97888a0a86a6cd38f886dec88d2c4953725b4e562a4d3077548889dda7370bda2a6f252121b5fe889c636b1)
(br 81
(k 7 11 0x446b71b17a226232b12210d95a36cd314d2122cd112c50f166a962221288cac468e31b5ed1c27da60511a622891a69123243466c45a68156848913116282371162a14815e8489031f23a82a144285144903112f55337)
(k 7 10 0x22291294a926c4f88d5293618a9f1fc9b08d4654a1fd1956d1c294b33fcdd2219c58a127c84d1c622870873894910e16d3f5b33d5c1c53e14a88accff3754c6c1dca390d0d240c466e8f08687388cde369f568446564f911a399d4a4dc3b8779bc6c9b11b3b9054350a0b638cdd2b88a1d52d3))))
(br 105
(br 86
(br 99
(k 5 7 0x21a2368f88cdc25884a22914192d3d42a2699bc451f2b21a84851cae22ef)
(br 59
(k 6 11 0x1212170516290c352a44495a3cac1364c92247c46923555741885a05474ac7c20a88d15769d888a6e56ef0818c840c64a9356122c43990a548fe818685d8969a59a8f27e2337)
(k 7 10 0x4cd023d6322c44a65a9d9ea81868206b2f5848830a2c2d069f07f308e6669762ba3e23371112553620b1f05d90b510f635b366f114792126f0925642e3f0523e95816e769f9bc450608f5dc7d0909b4f89586d5d90b5147c45df27)))
(br 98
(k 6 9 0x992063e7703bcde3b091373bbe41171f4dcee495362573777c4444522244953b881123118fabc1de563c4ef1063bcde122bc774dd1f8583289141cac3bc7cef23e93a6e22b1)
(k 7 12 0x4d90b4a840c342063f0b57b349b885b552e21282cac9110b9390b4bc7c21a26bc657113d51e1ea88cad1f49d36a504deb2a3924829aa913b9091e28d92d938d58fc143b9de8fc3456e56a3a4e19b1b4363e435df114daa48288102ec74ef3747e1625c515024deb27712bacb1e1a46ca3a4f2d41477c244fcee8fc340ec9392778d0c95cb50d36c4536b1)))
(br 120
(br 89
(br 99
(k 3 4 0x3fd1a3fdaa99)
(k 7 11 0xa521226ea588852cde16cd0b6a914a5484268f5b2234f4888685b26a4a2943ba366ea93fc6c0eebd222a90d5b2a966e14a69242852ce9b94315337448851345ba7c444caf64e8b1224682dd3c41d0d3712d9ba4a915894314b375e8bd23488a444a6168693788a959a1223fa14494ee8d08da1452c44ff3754bdc1bc830a541bde164fd4755e560fe8d24454933250fe378b67108952a0e4eaf))
(br 77
(k 7 10 0x21c125549bceebb1762a438a96569712eff12e9da2242d1542511a4911111a1a0d6225c852225b5494f21288d257b2710a5e8b1294ee1dc8e2ec692f4de2f41f4e2a525a1fe88cb64ab12d8a5216771154354a850fa25cba1168325d621168352c4425e228caf686f7)
(k 6 11 0x8b2bc4fa0c19b2b216389dc95c454a1ff2d12f1112723612564a585a1a11b0d9692b23a96c9c8ea1b0b3162337588972c4a3a8c459766390b3147123285a054625d4a41493c250b10b1158cdd7a8f)))
(br 130
(br 86
(k 7 12 0x11b15795a96af08f37aec0bf1f44cef2d9062ec9591b152d58fd5cde870429531b3f88f234779cc479de852a5461dea321c998da3c879778fe8f5dcdc7790b4188893e4796737136a8bbc42ea27ca0cfe2269b03fcdcf28f1362666f47bbd762549120d5f271113c92227c8f22649c859ba44c60f28f25441a44fe2cf275449592d93aa25d0c26092d48cd489bfd1a214444f28f222951628d245dec7)
(br 94
(k 5 8 0xbb31c38a8ca50ff4bac457acc106ff46d165d9133bc8393858a367fc4d2e9b)
(br 88
(k 7 11 0x47d5749c93abc8f95e23d0d46cee8d085cdc85a564dcfd1f47a5c578af9398e4d8459527722693a3c9b4b845a367f254852569b8c789cb49391b4bc7caf46bfc528ef25b274a9361527724e8f11b14b3f8692d36a6d2f11)
(k 7 10 0x445de12e2ed339b9fc4ba44ee3fcd506ac9cb61aabb3b9bc2963e868717f80ea5b8f9c5aa974d91b11b9b85b93cb486c44938ff46abd66a91521373baa65a0eea58f8434ff31e567709391ac79591f55d2785a0d5e46cff0bb49c975290d54c7c46cffab92e93cb536c1))))
(br 140
(br 75
(k 5 7 0xa512b609aaaf14a8310242d2746c90a2d4a8f038b554a4451f548f749c8324e7bc4d7a9b)
(br 65
(k 7 11 0x33a6ea509188839be49d8ef39c455a23d370f3115e98327013c7388a455af71661cc1ea48cd6274b1eb2b2968aa4f3b091a583c9232913b48d464f1156b1c092816287ba4f1347d0b5688122240ab4d521621729409f2c14a8939ee3de523e51163ab440b152255c4450294c9c89bdd4aaf)
(k 7 11 0x59abc2268157b143dd3644d5ec11ee3dd2221cf75193b296f56392b21a639aab30f749e522965b639ab1357ab451936146639c4c19a8de11ea340af41ee7789941778af1dd2a2bd66a91aa26f1b3b91b49e3e7a8869aa772cd5ea5)))
(k 6 9 0xc12563fac418f2b44c4597743588d51aa91549dc2ec5dc4d2b2343fd119595189c9d628f088aa4869feb1958b11218dbfc549630d8f840af45eaa47ba4e0eb59444ff9fac6269b))))))
(br 132
(br 95
(br 93
(br 88
(k 6 10 0x12f0870ef5293a779d91d136389de9d2b6227ad14438449030721d373310a5282f9de85868354f144a949b2e8a11425f4dc8dbbd5a7f)
(k 7 12 0x204ef0a093e97cd502a110a5084750e4f976224ec454fa4ec4502a91421a646dde6988856e0e2a4d39b9df1140ab4a493b20e9b4eb546aa5e4bc9f3560e119232d599a3a8725e9725e8e9aa48d214fc1eb61e33534c428fea11e2a92367f9e2334268fb076a9c69246c3b92f2f07f97a6707778a4a772f14690a7d1d2a22a2779db566ea5))
(br 105
(br 88
(k 6 10 0x9713b4466e9f15b46d2b4b842cecabab71b4f90d235428713b9b8978d82b53d3bc6c359072bb5a44a59371cc839d8970a677a1e362228795a94176221e26d25d429b)
(br 82
(k 6 10 0x3c6b66311a97d9c87809a87add5e369f11a23d0d3c60e25c789028797cac8eace4d51127b1d9591b4fcdc9d9114093b869378dbbc4f9519588e9c491a484ae0f5b12b83d252620c874de76d5)
(k 7 10 0x46d1ac52369ba3a469112b67793d2266f3540a844f87346cbb93f3734891828a0cdd0d2831b4689da0c83d6c83bbc284f54ee6a27e23374089133497524244ef3b6aab43bd373d90f4dd3e8293b20e778899bc450226f0f24448a14505025ba851aa9)))
(br 81
(br 94
(k 7 10 0x628ff46dde8506e3bdfe97137629378c9de7307d8c98af12821948f2887d24a9bd46221f5e2a91e226cca26c653d8f226ccd4688ebc4fa4e52346c4bbfc8c91d95bc4d2a111a465aa3d9255153595877a4a9b4e9191ec8da3277d067a81)
(k 7 11 0x3bd422568dbbc4bc155a1e29d2aaa2ab4cd222465231d629a4444fa26b070fe8c91154cdcef5689d4553566a0440881498817a8cd50854a84f58c88dc147fa36cd2363fe3ac534a348c91195aca3d4694690f4dd2311983a6f3b12e9bc6d3e484f11e31109a918ea9426e8da889d8c8972a33742926d5))
(br 75
(k 7 11 0xf6464a90589cea28c9ee1f5b1373bc9626e77cbc5b8bd8cc3ce64c5234dcef7fd2c439193bc488b790a8affa5cac9b8a97f89f4ad262ae9377c6c17a589aa5b95892d1c48525adcfe1e334a11475ec948894292cac334a1abbbe369b)
(br 135
(k 6 11 0x1192dc8888358b148d817af19dc648e97ac52dcb69d08d528934e9112358acd11a46d0e1cc4696246e22873daa433492aa458952599fd0e0e7232321ce3b3b0b1868bd8ccce0e334669cd6e9b)
(k 7 10 0xef20c2ca9d28ecd49cac10ecd509527b0589e2a0cac5e962ef83a6c529493bd2624c788a154acd0e1129f12358a44a489f77a946299a2955287338959667f12b0c278acc50aa4fe87091292a514254a1d6667a3854a1c2c5114893552acc779524f9ce6f1b))))))
(br 89
(br 120
(br 155
(k 7 10 0x2165bac488b1485a9452af4629625288da9452a2d0a14ab150852a2cbb5edbc4e88ea154a29a4463ab1295220cb0b2dcbd4c8a503fa2d4ab1116294959a4febd50d641351a4894d2343bc750d52aa49aa3a2c692264a92349d0d2cd07f34846d130b3ba96763357ad5)
(br 131
(k 6 8 0x14a5e86546c8c5e91b2708d51e46939344c91a3354a33495a4693a1e9d6a9c44667626a8caa33b9187f4d65611a6b14acd2f64e83)
(k 7 13 0xbb91a4f3121e4764f190c719abb91a1e276c793c948d89193a461fe52a22a3c6d2708d86c8ce217a46c9c09aa946c8e924749918a54a344748d91a364464eb115ed592d3c4c61e8da4618a8cc3d23a384651b0f13246c8d8f5b043abe7eab821eaea5a8c11a89a5abe8e55c91125238b1295067f9381b532d5334c50af288cd498af6aa358f2b)))
(br 135
(br 106
(k 6 8 0x1312970723633696ada4c93a16296324650b418cd11238a951b3b19abd0a5418a91fea39848c947839c51aaf)
(br 99
(k 5 9 0x1274145ba4e992345b88b93ac48e93b24d1d445324ed625bc9346b144453a5087ad051acd)
(k 7 12 0x42c8b2442851185b3466aa4509112344f50a66952a14385897b4789891216a518acd2a66f1b10a309252dd62668a1264a52c44395e8d54c3449e6e2a44dd5257a1eb6ff07f27e6e0cd9bc2c9b24c92a269baa4ee24b4b42c18a5f3c8cd2a5435b20a58c4cce3356e0a9579372cb132d9174b10d9b93189cec89a6e0e9d)))
(br 130
(k 7 12 0x2447f93a0f69d8889b5e8b109b3aaa49124e8a90a54a86367f26e13b1114244a6ebd93a2c5b92b48c888a9a4c6e8e2f4d514288aa66ea3222445122f493a6f113c8a3274ff4dd42bb22695a5e7f86ac4e8e0e2d593abc5789388d43a856212311176a12bd5ac7)
(br 80
(k 7 12 0x176bd2562ee5f0d26a49d7a44cef52c6cc7176152334a99fa8c5260ebb8694922c9c99a54a8c83aedfe51d27464a0a6aa3d6e3623446ab446b358f23116222cd5188e9fd766391b1625e94a8b0a53faec58b1ede4ad3b42d1b21655e4e2f4a53fa2c11d444d2cd15a9ea1aa53faec21d625e91d0693faf59aa319ac7ac851a444588bab94151a355337)
(k 7 11 0x13735421d522b5231b26e46cff4dcd593a2c6697a548696aa8cb78cd6a89149b1c5694a2bdaa13b272bd7a2f4d51231b1ea4995226d7a1c5aa8b17aa31ea4995a6ab1c4ee0e93a1a2b58e1444d55aa3984456ae93a96716aabd1b19)))))
(br 77
(br 119
(k 6 8 0x2b542bb0a320d0228c2d9334eaed420a1abc6d274baf428ebb898b71464bd5e56142b12dcbd998a12c41953d4e92ebd93c149392743493c6d62d3)
(br 131
(br 105
(k 6 8 0x264a9a048d0711cb54c50752b6828e8af1323aa4e2b667496aaec1b4ad2364624695c34f15091d49d2b57839c8d333c622b1)
(k 7 11 0x1625ea2ca317a2c516334a9518ff43576a116e5e8c5102bd3555e1c513508519aa146812853abd41c648c88317b19998bd17aa32be561625257a8b1625ea8c3349d1425354532af4be504cd19a4eb54e2bb918af2f54917a8393bc419ab71214f6a6bd2c502314b70a0a050644d42bd15293ac53a19ab70a991ac61a1315e8a0d6d4958c8c2f69a9ec9de30f))
(br 137
(k 6 9 0x9712ebb49c1424baf6362f64f191455d87d0b3d157aa94b8bd2bc589aabb0a15ec6e8e2bc544febd93c1451c98a5d275e9450bd54c953149d630f)
(br 149
(k 7 11 0x1455b8d5aba8c518a097a8d3555e354bd20e4f191529394749d7a28c20dfeaf5bc14578b12beae2c442cfebd1194884eac4cd2f4feaf93bc4356ae1eab115192af42dce30517af19f8f14664e970a923cf162877204d549d62d3)
(k 7 9 0x176ff46d0d24e17ab7459468d08b28d7a49d5e24ebb24ebd50c6491a4e2374749d7a28caf49d6f05176578b12f4a32beae24b33177235b8b1292bd10b3f8634890b2dabe4ef1058c6cee163492be4ed3)))))
(br 98
(br 105
(k 6 8 0x3b9074991f1d0ef23e3a23d9b11122a0863d05321a43bd3e49c7347a6622ad0ee31c774687b4748d83abc234ee21511519113bd3e41d5eb1)
(k 7 11 0x8b31c4ad269d20ea309348a82ad1161cd8e14546bd11651ac4147375b8519457a18f13578af44c2656e5ecdd0719056c453e5b831d3256adcfa12631d06bd8993b24c223375198e6b0989c45bcdd1a8b83c3c20d410be38a830757883a7495abca98893d235621261467d9b848d46792fc1c11ba0a6b375189ba56a35887354a3c9ba0d7af1))
(br 86
(br 119
(k 7 10 0x85a5cc71ec909114d636a311b486b6bb2762ed4118f35509454f4a0a6aa15ec643992f49c3e8f649cad2e4ad465bd1528c889ed8e4cc31d432f267275dc144b8a14ec8da5711639374bd2713252963494ec282739bc4576d3)
(br 137
(k 7 11 0x16297276c728c0c788d45353f952bb1464b8a12768d6383f952a15dc8c16f46b1e6a2bdaa29663cd545143515ec6407ba6a249b98f515e8bd11aa3abdaa2352758c3c578af25d1223d37a88a325d622a251aa425d373b9fd7623443d3fada0c50aed8f05)
(br 131
(k 7 12 0x28c3f8c7518869aaaf276c78c849ab67b18e6b87a342ed19ad8d64ac31cbb918bb8cd6cbe152a318e3baee6ea114612d114ec4fc9d8e28c9db1e462345798f270c79dade1e2f42f4d5a5abca995e5e84c97b59102d563cee32830af1ae962bc3995ec7ad8a324c31e22a0a0c1e4911fd6e519265f49c9aa22a09aaaf95858cbc5893388d143bcdc57b5576d3)
(br 149
(k 7 10 0x3d511414af0ee3549a9712e9318e25ccd2a66ea308d7a9271ea88cdd6e234692c458b545bcdceed316e2dc5b9ff4b0b782a33274b9464655e4d52716e4551b2316e4551b050afa085ea3cfa2f47a96e81ac8816ac658e2bc57b1ca0a222dcbe9dcdc2b26963c9da683)
(k 7 10 0x11b49d629731c2a6362851985a8c888b71f57a162bd16f1182840b344650b2dd271d9a542bb24e2dca5a48bb14a93c2dea1eca8d049f42e22d308ca5cd317a26b197ab1eb64644f89f3ec9e961a68ca8c2a673879a6b70d3878269ce32918349633d93b1e760913d4e65ec645e8c61221d9cd6e43c58a227f4fc9e1683)))))
(br 80
(br 94
(br 119
(k 5 8 0x12e25d4663cac1ed2e63847b1c4760e1f535449fd7653d473713746d2e5d8bb63840aed4b19)
(br 137
(k 6 9 0x43d1b499fc9fa3624e421ee1e9711b1499f93e90cdcfebb10f11f3f4b9198383ed450b9ba8c2ed051215dcdcfe0febb9392f41497cde6a5449328c225513eaee32c7)
(br 131
(k 7 11 0x2ec5dcd41fd1f271165d8c749cd648d1e28c6393ebb0d629a2e6e28c0fac79aa32bbad9343f98e26f351548d26e7f4651619a789fc3c66b5b4654648c9396f9acdc9bc65765f0fe4583fcf13fcd4b746546464ff26a4f5335ba333b13247c9d8e83)
(k 7 10 0xaa3f9528b0a89127f66849cd22a8ec2a8fe5f7aaec1fd19ac952a30fe4583ec9c288faff4b9195185196f3b63a0c26ec745863c952628c4ba942358e545352a66e4de4ecd1164dd4622d8e5f479272dc8b14b7fa4e9713baba7e7fa8c2f93f9d9053c5fe2dc8f93b1d072b))))
(br 88
(k 7 12 0x1eabb31ca31122967a235277aa0c4590b51846a2c57b4cee0a53f8da971fea313a8688d789277fabc3d4fe2bcda4e840abd1ac741cac24695a749588b2ee470d18e3fd2345a36a231c35a8c408febb5b8bb08d35a6e8b06b63916839393727af131c8ea5e918af95c35a70715e639238690b106519fd3a102af28d1b1321a4de3a25ca322c45a56c718e5188d45cdc8691ad34384dcfebb22c86b4d4aef)
(k 7 11 0x146f134c112f15293534d028308393a6a111205072778888bc41eeb68169c1d13133222c74c888c9cd34089f31c88863a64819acde2629447440b1c9f9bc9c78840b1c9f9bcd44c94a44502d3838a89129920444a944c9354094ad377aec839a60ea4e8d328d1b2b11a35c1c51bbd6e1fc812bd76a9)))
(br 94
(br 120
(k 6 10 0xa325c58b1c549634918e93a0c152a331c54aee4631c8313a5f8c8834f64f0713a11a8ca16a34088ea741cd6f3d4c84ccc7939cd620b722c9a735489f2a43192b46d1a859523fa8cfb37)
(k 7 12 0x1272dca92c477224f54ac58c4c14651204b12da3628cd68d0732dd3a1cd5227ca3294266ef4dce6a92889d07320a648990844d2ea32a44ba9503191465489d2a449d163bd762ee668998889888a3216a5408899cd6305))
(k 7 10 0xd3668ef3553a20e42885438fb490f14e883b4c3ba0ef13ec4552bb0959119bb4cf14c878c454a1e26991a9320a7890b41d2b69c4552b71ea4683be7a852344ad07118285d1524d2143ba3409a32aa4859532b8e83f9532b4ec45e2b1))))))))
(br 146
(br 95
(br 127
(k 7 12 0x88cad37136b70976a9525885ecdd334ae3a0a93dd6c4dccc5095226d633b88bdc284a9142549eeb651d6712e27d0c5e878a74852a4b61625ebdc5e922b73985498d2f5b4dc3c778a12f451a342c490af52e9b146c516251682a9a3851a6b2b17a26d622458a54acdef1b12e7b9927788113377b25420c2204874ed146d4cc4bbbd621d4812c552bb)
(br 102
(k 7 11 0x142d523a4843ea8c7f6a8b71465bceca164c34a589dc7da6136d328c64942bb276102a34d977234ae7e13b1d1ee6613f3b28a9b0f64dccdef110a327ca1102a906aa85a6549eeb6314b72a4548c92f48d5b9f69634e3607b27e22812a64763694a344ba8ea18912356ec9089a287b96e614e9478daf5370f)
(k 7 12 0x354c90bb4a6671113a4689d6487d1749d5488fa756213ab725d1b5ec3c54933509620d32eca31e2918fcfc9d9454dbdc58869a1d525d8b3aa4b71e2f74dcce22314444e6a918a54a36870509d4bd5483aaa4a69b87c745885d93ab12f62228c28c73a9a6c4b8974daf44dac4184b14da761ef5)))
(br 89
(br 100
(br 102
(k 6 10 0x11b3fc87a2412944c3d5e454893c5468d09b42d462ec4dd769395b4de1e7f299169511142d169121e0cf0b8da1a21e7f3bc8da3487c9dfe4bc77a6a8722687a826f22687a358ea1)
(k 7 11 0x132a308d428855188b508bb28cd2ff1210b65ed150f93890a8b4725a5157b275d90f1334721eb751a6c879453fd7643cb751858a54a114230a358ef5049e2243c47c9dea8b10a992e9131e32746c7ac3c8d8773d61eff1fe7ab1d1a911e27f83fcb58e146ff3c4916297a16da3c3489a4e87bfc56e1ef11124ac89c654f48a6228489a1e617ab1d1aaf))
(br 80
(br 102
(k 7 9 0x93bfd0b2170f1fe49d517892742d519bc4431e268594187852539adc7487d05fe8d07f42e6e8d8bb22c7f28dfe3fd1b2761ebd08b2be424fd273f886a17375191b0fe43c358e14349eb3734f444c2e1ed5)
(k 7 12 0x6aa8c87a4643daac72364fd4648cd5638d51aaa987c7428c8b4751a46e1e1fc7ba1e8b28cbb34bfc3dc4ec9cfe23af724327459472467fa3af749d7651cb702f96c89c8dfe8ebdd461625ebfd130c2789531d87a6c4693f31d4749c78bfc93a8e7fc3daaaf0ff46a4491830af61e49cadc3dfe43d8ef5))
(br 120
(k 7 10 0x32ac458c762291034a2c5b93816e4f117b816f5b8ec461e9b11d889ee4464e2344c91aa92b6d587abc8d8519224e9a6224749923687a355215e9921ea96a87b96d0f47448a3a22d061749125a692dc4562ff1466a9278ea1a1124da34d58782ea744d8f734a4622cd)
(k 7 12 0x16ef52642f4d55799a7ad2c5799a7ac2c57899489aa5ec643fd468d88ea36ff7b845ac47fa44245fecd638c52a49b18e939eeaf3d462a463223a336529119a4a5222a55f311fe52ca957922669dc6694b42d5e891134755f190ff48929669215053146cff5e9629b0ff58bd61e8d))))
(br 77
(br 91
(br 135
(k 7 10 0x27e3babc4767e9719a5e9622449d28acd3b9cc5789d25483235621a4af3d5920e264a757a3fc58c34f13ba2c8e96219a733b9293d478a52cd56e7e0bd39c9c2c4e6f5474a0a52cda988d3c4469e2b12f494a4686b25171f)
(k 7 10 0xff09758c3414558a5e22285fe266b186c8c7ba4e4ccf749d7b1909d266223fc34c458a1438e8914b64f1123e99c3450e3aff58bc485891c448fc2ec617a669434e8913ec444eccd9089d2c68a51c367e42d0d24258858d7e22ff999193c48884ebe6174512e8fa87212162228ba79112234f39a464ec9))
(br 88
(br 135
(k 7 10 0x3299250d645793f54d2f2d25a5eaa44b9531f1452564e514953b883234a110646942af7b88ebc54528a8ec344a9cd2e25cc93fcf111d5acef0d3fd0c5490e2a52e9392725c988717fbde868b11d549454fd472a62620c5091aff15e54c3488bc68699)
(br 105
(k 4 6 0x2cf0d28a28a9da38399746d2764f11)
(br 120
(k 6 10 0x40a473b28a8ec34b392e7b8239064b8b65d05b459434b9b448a764f1124649cb64b86d097a1a762257d4349e3aff)
(k 7 11 0x11a3fcdaaf0939ee5336aec7ba8c223273d457e3688bfe56236ff8f94d444a693f1b6225389a5c2f5ee22c8aa8c7baed421fe8e9697aa8a244a3d14c33f46c29295d142d94e26f74bc8c5797621a8b2ed0e176579868e2267792d8fd8c3f89da2cfc3fe5b1b4b88d21689913446869d122a2cb64ec9))))
(br 94
(br 135
(k 6 9 0x167b588e13a69153458f8484e75389c9c204c9399fe3fd1ba39dc7f8ff50bdc409fe4e84fd024489d54d163e46c50c74204899085350d4e2697)
(k 7 10 0x226f7111939ef190bba3a4e48c466271b226d52b2888d547646ff7ba847f8ffa39115551913a7fc842b90b2275f1324757d164ec9222474d54b4c97f8308f942e228922688a168122688a4649e32a9a2888a273f27b1b3dc16d421d5027d5188594588d0c5bca2bde2693c6416fa9c4d2b7fcb64297))
(br 93
(k 7 9 0x3c4d32644b502265a64751178b347f9ee04ed164f1169aa41f502266519f4999471d3a8939ee9966a843fe4e4a87f9d43b92f0d077999f4a992785b354207789a4eaf10e3bcec3c50e42cee5147d4bc7c4b9413e68e287210c34593c453ac9)
(k 7 12 0xb7111f2274f188b4c88889a2aa16a840933117884a5331169878a528128278a528d21a9494378a661e102f724e8d1022051b0f21e27622d31fe87850e1e8188bc58a28a7d22686cfc3ebfc99a870f0c24ccd30bb0f4ed1c89a1647c85a234f28b13af9a618d13879334850f09940d14ff21ef123c9c2450f42840a450f3e8911e2869ff212e229c3d1a23f2110b4451f2ed14318ef0f4ea5d92af)))))
(br 80
(br 87
(k 7 10 0x7fbdc869fe3fdee7b1114367ed30c9869114367e4849d3c4c79391d266a8c35fe2b28eac4d57ba0c879fe35616434ff4fd127a87885bc35a73b42c649e2bb3bc7c7b98e13a6ac9cf710f649fe6a9dcf621eb1232d510d2767e938552048d63b25061dd7713)
(br 93
(k 7 11 0x1025ea8cc713f54e5a23a239125b9a63e2a626565415446926e1fd9228d3334d3c4b4d28977bfc49dfe42c96bfc88a1737478c90775ea749fbfc1f63264b1e26f50772a24fbd6220d29727c4464e69a3c69a16778f84f98f23242518ee4bd8ec98988110b475129926e85af48687785b25decd)
(br 94
(k 7 10 0x4ba8c20cc220c6b4b946c70c25490f4b8974594643c8b28cd2ff047c9d162733751820e1f3721eff4b9273fd0f44c1fc9728e267d63bd47b98e9b92131c8b28e364acff13e4fd473707f95b1e2225c96a462975141b1c4b8ef5458ea38989726ea38587724e85a0e1ecd)
(k 6 10 0x8f1e24793a878e877a8dfe146ff12e6988d51887a358ef564adc6996e49e2222ca326ed385a1e25d0f31ca38981a4b62567f3bcf69728c8b7f8a331c63a344588b91a75eab1))))
(br 98
(k 7 10 0x8d325fea30d34f8d344c46bfd46b108f7f91111147c7488b35a6a91161fe8322c6491a9121ecd4c843cee43d268d1fec94e88c8cd3fe56833bd46b70918c992116c93c4d31453fd92445e24454769cacee42c879dc87a2464840c9c40bdc4ed02c78cc4c4467e274c73c64e3c5fe204f17bcad06af)
(br 71
(br 88
(k 6 10 0xff3d444e5a0e6bd13f8989195cb5fe454546272d7aa5c5349d4ae2208754a4f118e91d0a92dd171f0ba4ec45fef12222462625ca31debb2228693a8b7f81ec8b2ee4e5ba165d235eac9)
(k 7 9 0x1a69d1e2445a6cd0cd44488b4d3ac911a88888bc53244446bd4458ff5d895b34ff88a7592b719a5152e78888cad0b21691335a6222ff34d76a914663a4e232c742cff468b70faa30fa4459aa94b89d1ea66a8d92bd))
(br 88
(k 7 11 0x77c8c69a161de1eb712e78c449199287c4c958ee1dd2b418c945a449584ad1ba298e534b87723e31ddec90915ba0c3ba56974589732576ff21e4ade242d2b6990b22c7890d42da72b41abc298c745863a1e8b46896aec46a2d922dcaf25c88a26c716e8593249cb742c8d45c3d06f5)
(k 7 12 0x34c204d54b9a6cd226445de2171351b240d23ba2cbb7f8a3245ea3d42228b28d92435a72b29e324d343dea216d32ecef1f11a64bbd9ab721e475e26988b42d1a2328334c5da171f233136aabc698789a6773bd6e34d76a9))))))))
(br 76
(br 137
(br 174
(k 7 10 0x63c344d58f1d0589fc911115db1d5a2bcbb17a579375d9fc5e962a322a4d434c46a2c750cb4222bb08388b1d5a2a25b24cf56291118f515e8af0febb28c599765eb1d431916218f5112eb15687aa3ab10978ea32bd14649b1d42162a324d8a0f6af21c711eab10ad628f23fd1a9108eb555e63a8566435274742c6b23fe3b2d18a58ca5370f)
(br 167
(k 7 11 0x18e5797b51244518b363c8c0d596a6d5e1fe26d1f2d27e8c9199b87f9ee9b96da496a6e7f5d88ea6b374651517626d621debb3357a355672d5188c88aac5dea308d43acc474fa093779513fcb59abb63a843149b5192d1294b50a4b50d8aa8c4688d48b1d664b463a1ab327e5164e9b5788f11e43cbd0b25b69085c9d360db512170d222bd59d142ba16a30ae97b1d76c9)
(k 7 11 0x18f3517a59c841629726e4e2428d285ee2b4b1056c84b68d0cd90a2aa163c8c7b98e2b52e17a97166a30d54dabc4185b4691193b1d432d1461aa8d5787ba44a36292d0f988d145789d4bc84939ef515ec642852e6389b5192d26e7ba8c48b1d6625ab314593a6d5ec90549dd2618ab135894a1a28c9796ac44ee4296af50628b19434649455ec845e8549dd5358cb43255e58ca5370f)))
(br 119
(br 127
(k 7 9 0x12918a588a986d0431d5b21176589115e8a0c851156a5c668ad2f6220bba0ccc3368321868bb23699c8e3a2ccad2363faf43361a8893353c898eaee5aa12822cc3ed062219b3331cb30b39692d50aee1ac9)
(k 7 11 0x1332ee330b0c985c4464c345d95a1aa691926aa4ca12f6328a81f576c9162d329456896ab4d24f9629188c9c17b3349e324b91522223646b110d355465da6ca5508b12ec62c45a71d0a1968bb34e2a192bb90a16242ad02b6828ecdd76a111b4b521508a0ccd215bb261acd))
(br 65
(br 127
(k 7 12 0x2b4b13c43356e4cd7a56c8425aad3483b9ea95b34b30e6ada081a49195cb563112824b8b14cd42136b12f4a5936b778c7431d6612b3fa5d620f731e5697192cd5bc342228eaf51625b4349cbd31490a5a8e8cd23b4b9f8ee45ade6e4352915d2dd6d670f)
(br 122
(k 7 11 0x1a697069a6e8642c94c444b96f0d95cfc0cd9fadd4616f3f4b8b769c7c5896e16e519a73f4ce22252a34ce17371a647c2b52e0e67f2456f37859294aca28bd649a71f13a5e83fa7d5a5bcde232717a588a13264e2848ab25460732464eb769c1ca093f88945274315464bcdd7a26c4ba6e4dcfd6222c39c1c96cdc39a945050d21aa29ce3e9bcfd6e275670f)
(br 102
(k 7 10 0x14b1d1e32109b78847c9c9b90c1c8e90b9e8f14dc3c49d1e4dc4422e3e47e7a21f1f3b90b10234d1e63c450d95888a1ac90a38fbc4398a19ccef0f4d90f0e65186145bc4638ee9507d968d28897a8f83adc4350712795c458e454399364de7627e4f1169888b1416d023b93763adc39a6e1ead)
(k 7 11 0x87acc43ce669adc78a4227622bd1625e95a11ac518ab322a41e5a4b622b123243d079690f1f2c734926574794b4349f31988ab5222222ce16ad21e8c88927622bd52c9c24488887d7522b76284798a9111648a6d6213a78a957b1d))))
(br 74
(br 105
(k 6 9 0x93a6c588cd5bcac47cee0b756bd51f0b16e334af3b8771292c4ef1f4dc3c47ca12be4e5262a2b47c9aacd908909e2cd15e47976f5968b157458d063b07)
(br 100
(k 6 9 0x45546f50814a54645885a2cee49b348c96e26e1fd6ef5478f5334c78390710a5742d36bb1fe528bb28deab3)
(k 7 11 0x335264588b4dadc47536529eab30a98e99a23ab32dc90bfccd348b17a8d510745966334a1ac5370f57a342571d8a88e9febb0ff96842c2e3ab310f94abdaa26c31e5a2151f8ebfc4dabd6220e2526f4dabc8f88fa2cee21687d0c51a1f1f4d921079b2cb60eb766bc45295e0bb8ebfcf520e5dabd6212d83a2c9391e5951583aed9aa1)))
(br 56
(br 89
(k 7 10 0x43c5753a86bc431d0d64907788a0c35214a61e256bd21687a1ac9a2abc5e9aa5d9521e29d528c9488c923288bc429529aec3d5f2709eb56425762228ac92530f86bfc26e82244b12f4af4688aa8caf1febb21e57b554217b3d17b4515b3de569ba335d0afadd05e31d)
(br 77
(br 105
(k 5 7 0x21e3c622cd0813c59a475ab0722224e66b551d83aec51d278aa224463ab1)
(k 7 11 0x49d1abd1625e8bd28ccd1fe86aed432320e86a22123a1bdc9d8b633647075d9074342d926a1c456e16cff24e4f6430714330c457af111a1dde2077a0bc56e23b0d2356219aa120ea189fc767af15ec3c518879cc0ef4387a2ca35b82832386a167fadc8588b88c9c9389f075d81f62286cfc88a3286ccc46c5441cfe48c9c999264a4fa5b22a4549ebc50d8fa4e94c3d5ec9))
(br 71
(k 7 11 0x19288adca5016da6a95b9625e9771d23e256b786869cae2211d445a6b7222445a664942bb83b3416ef149888adcbd459110c92846945c7c45c1d76ff05bb24e6458b14b91145488b35a61194dd7a4dd9aa134c4fe8250b2576f5)
(k 6 9 0x28cb7146bd0cd869febb0bd7a94a3fcf13543d9a72b5781ecd395abd9a7711d5897a528a31ec8b578a30773d91669abd9a3349f2428687f66b1d77071a61270f34e3e0798ec3cc934e0ec5))))
(br 47
(br 155
(k 6 8 0x62a7c31d4258a2c7a87f42d9a1923cc1d8aa30cd1eac9478ff21631cfecd1271fd1ef550aec4690f1430b6a90f628c549d223c47891987a1b5d528bb49c46bdcaec3dfeb3)
(br 135
(k 7 9 0xaf126ad31451962578af24d5a62c1c94a8a8dab62bd261630d1625053d5ebc60e116b10e629516bd1e23c4cd49eaaafa1a6c18e93d5479a1863bfc7890aaf3d6b64652f4a4aa94a3cd0c638f54765e474f596887232c794d6ebab3)
(br 100
(k 7 10 0x31cb708b8690763abcbb3146396e2dc5bb34f55da3c2bcbbab84696c919391f4ac8fabc9090796aed1b1117fa3653edb27af821acd2f5774191a6c4bc7bc2d5e42d1122a88a336d9390d7a9411770d46dfeb3)
(br 120
(k 7 12 0x5b8ff334b75d8b12f60e8f14347d764857a2dc46ac441d437ba4e99af43dcdabbaf846ac450e2283af450d073685b2aaee469b232a191b49c7fa1b23a7acc176cd838b72ec83b1d1e4cd072668dbdc19abb838b12f5ef234d88ebdc8dbfd675b)
(k 7 14 0x2f46a83d8de612455aaf1ea93a96b70bd2367fa1a4554648ac5360c7a0bfd67232568392b19b07434ff1371b086ccd274da36a1a3f6d1ea41cc766d6ebe444ff1fe56d8f07a586aabcc723a9391f435eabb8c8235625ea2c52dfe7a8d566a8c3345bbd61a11f56e82f57faec11ab37f8bb66b1e46a1)))))
(br 155
(br 29
(k 7 11 0x1a628d8a28c7faed426b0d34f856b4d6e7711616ecd6383352788ab43d4e642e4eb76988ea1a15a7f2dcd388b344467e64942ff1116992133542f55da3c6294216d2748844bc4a1528a315d93a1e8b2edfeb3)
(k 7 10 0x8b1164faec459465884fc1d764fd2b5b866a8c9f629ac699625b866b4d5a770ad888b12de3a11d5bb4d4a1a628577211525bc34628b72b5a61fcb734d7711668b1152296973256e8b13f789924451d33542bb7fa3c1ed462dc94a35165d92d44488bfc4291a5498b1d4886b22c6a9524344ec75e27723d4ab3))
(br 105
(k 6 7 0xaf18b1f21619b1f88a3c5891f19b4715e56c9e221632987a6c3d4a529e93b356e4d86aa8b213d55b07)
(k 7 11 0xcd3d50d13659bfc122c5122ad2f4b11e5361a4f528e7fabc6290e488a94d9e5670f19a8690d7f85d99b0d0cd2ee3aff9184395eb31fe93a6c4db361ea10bb8f98a2ec4598e33576b74792743c8aa1a16f3f2bea0c9c3e97b0f88d74889117f8a0aee1a252af87d1c93c6d3617652923271764394a48bfc4d90d46abc87927889114550f48bd566c9)))))))))
(br 69
(br 167
(br 119
(k 7 10 0x58bfd15058a6e6663c34549831916e12796a6d82588c749d6705052c1d766290543562d30b72c4b38292d29452966cd868b7122b32c4a588b24889338686ac546a98f05163119386a94ab32ec4546191936434d552ac63a0a999c3496c44589771d7f8ff42c18f658d8c999965166d596c346098e246b36ac559aa1)
(br 155
(br 89
(k 7 10 0x2c42224d78aa46aa844451dab8c94451d7bbfc46846bc5621432764826a35529110b35496a34bd12b117890d4459226a939fe85c750d10e544d31150b3449e0a435116491b42d0d10d8dcecbd11b3f87954c45e22b2f11054464e4921693b5542a5)
(k 7 12 0x19ac941486b4cc516250b1c10ea92957649d335956e10b8eb4d6212d34cf1519526b6285da731d4641825dc766a69a332d0a5589825d8bd2c4c163c9c6388caf47aac481295765350c1c245335b9622957a29452aa47f91152ac44e95241c4ec459a2a54abd788a9295a62deb72f466a8c435117f90d7aac4a56482228166aec42d277a94ab108cccc9998f277a91d2a31166af5428f))
(br 74
(br 105
(k 6 8 0x3d56e8f26c324a55d8489dd623c47a99a770a5246168f5bc7c7c8f923a96b5478a95762949109d3c64ecd5b8a517652c756307)
(br 145
(k 6 11 0x15226d82266639356231d4231de31d11d529425059249c9d4b493a85631105d9dcb30ee9bab88ad5c4dccd6e63c343b9365882852327599275b848acd8f05066d152db28a54148d35446ac66707)
(k 7 11 0x528a558c141a56e5894a2dc58a951af116216647c9d4aa10b74785b96252bc458a846a8a5789fe8d8388ca845295f0515e6694af125a5290b7a91142d9ac959d2c434d55788d20ed5598d51422949b60a363219b1115260c744d96643682336528d10b5b92759a9457b55e22bc938af5baa43b88742e0e2bd36c18287a888c9d36b710b93acd926f)))
(br 164
(br 80
(k 7 10 0x2bc88a2a2be0a69b1c8d9a65d92d414f15782edff571e32735c7c5299a8f0f78aa2282927474a58592f48e1ab3091bfeae236c143878c2d11938ff4345e962f17ba6c919a62672d414d348d3648c698c73ed2cd615e7f9f446a442c51e6ac745e9156ab34e20bd66869cceca5794c4b6463c64eb3296296162eccd6994b939ac9b07)
(br 77
(k 6 12 0x4347b91193a362633346d279182bd828d2f4a50ba5eaa4de2bc5297a858a92c6232717a58bdcb6f105b8ee8d588b11857a2a4b157c142c4ff4396e22b0b091294fb1193b242a57611b0743562d3)
(k 7 10 0x5495f1f0c527d7a24442b256217b4517a7d162913355216ef134cc952a3c868b129457aa60a2f4b13344459a58a44489272355ea91291aa1a11b2726a95e222a85a1a8d1eab122a93a162e99a4550b46a4493a9592b3)))
(br 56
(br 182
(k 7 12 0xf110e93866aec8899278abceea10b1698408d237c45e3070a92f5e26999249d428f1524651a0cd86c8c57c654219a693549192737af491a4e8ca35e218e8ca1b2f48c4458e78c9d92b31275e87ba4ebd09d5e9bde2183150789aaaf93c148a8b13061b231275ec651a46c8da668723a88a32f71e257c9d4247d2307d5bccc8a87d82a22445e327649072c5a69b)
(k 6 8 0x324d31424d966871e2b721a2cdfec70bd4448898a4457a5b78846cb6b364bdc2f48ea863246499c45e223aa126da707))
(k 6 10 0xf749c7b8c993c2c4d9671b11e324a1235674b142478d52ec88a0a8caf4aba0e2bcbd93b053614327599bc1771f5098a324a1234bd2ed3612249d4ac91198d98e93a8486a35672312750893a6d62d3))))))
(br 160
(br 77
(br 119
(k 6 8 0xa112759886ccd6ec90755daa43fd0d4690d6487fccd2782b040b67512e699426d2363a47d1b192469428ecce1ab1)
(br 74
(k 6 9 0x1c4d53141bc971dceaa906121ab73fd5ec11275991149c86c3c434ffaba4e87c7d6ec9096c9e0a8789d4359269888c9d2b47d0f4b8af3d51ab1)
(br 65
(k 6 7 0x21ac928464adc43c98c1d2746b044450593878d0e1e1d4789849d83af443c95bdd071e24ec9cc61ea9d23652b1)
(br 164
(k 7 10 0x8796ef124e43d0d5790f21e8fc356ec903aa34e2bd1926a8cd5997649ccd1857aa117a23a7120a789fceaa9086b248eb4c973a88ea367fa84da21b431e28da523b11d36dc51ab121a2528d2c5fe2468d3c60e49d31474469e3071e286d0e1ec1)
(k 7 12 0x21f2748c4450f939ef430bd284b193c7c5891b0724e2761e16f0f3dc82a1e88c9e8643ca921c6097a5895e64c9c649766096254a5c93a1eb78f8c124ebd1bcd3098a74d55e9624ed6560a360e0bd2c44baa68b110b755e4646d2eff0872dc7d0bd98a3aa98f91d3c49713a78ade870f0ffa1a56f70ff3c51a34d62262f15e858a74bd21f1d5491928b236ac1efe71)))))
(br 89
(k 7 11 0x468d587aa46aa845890d1e48d5490f1072aa3a8d5084ad2a8320a86a3a96a844f4da4687bcae1ac934bfc11b0f588b121a956492720c9550bd43251a3c52a3fd0d355423c50d21ad51e28691d7f8ff87a3552af13d50a36252c926ef18588dcdd230f13fcc7a1a6ef78882171d9b9de3bc8dcddaaa10d242cef50b261acd)
(br 71
(k 6 9 0xb72a483a3e15478a5ab723a86bbc4e9fcd2b118a20e4e5339ba4ea15e90721664ccc6394264c9d62f51425b850bbca92de1a16e93c7c3f87f34d765b88154cde22cd)
(br 98
(k 5 7 0xb72a431da6b1222cd10f4f91f1073741d464dc8d32562f5106324f11070f8f8c70e24abc60eaf)
(br 80
(k 7 12 0x42d0f49d7a58bd44457acd05eb1e6e9399a7f88131c5546386bdd5e334f51eeaf11a58952ff3bcac23b0d5789ba37110c957c359a27443d275e9625dcdc5d90f58c35ea15215e7746b04b112ebb7fc7c1622c63b0d23a49d62c723ad55784751ac10fe4692393ac5fe23a86a5ab110642d3549e6ebd7ac1c20f2344562304868bb8eac5fe42c5dc359aef)
(k 7 10 0xcd2ec439921471f3bd9ab71763bc8291a5b9ddfe3bc7766aa477a0e3b846e3e7712e25cc734cad077f886b241ad2e41c3deab108d0b786a16b141821ab73fd1ac111aa912e1e2b741ac63e20a5951ac121646ac60eaf))))))
(br 174
(br 119
(k 7 11 0x1670516311027636c91a6b188858c44649aa58c164e9b064c6e2219269c3676143051631193a9429482acc48add5262888b4c52c15631d12d34e0e23aa134c50b261acd058ccc5b96658c459216e52966c912249d2b88aa44cd36c113386ac60aff)
(br 155
(br 89
(k 6 8 0xb12a49aa842ea44588f78ea1eff20e0fea185831d1b6aa84c986b341dd221a4234d5879dd6220e86cecbd7891910b4663687c3542a5)
(k 7 10 0x5499252aec668f152992b70f5518773d54ac10ff95843d4b1d21a8ea1eff3b887a168321ac97aac434e3a668a32c5ea12d32562f5878b72a4bd83b145d9054664e2c4911825d87758a963a17a5d8bb31e0f1d1928ec359a4e48e97b0f176475275ec1c6490b14b5158c35eaa10735b8b12864e24f054348fadc40942bd528a11525bc359a1630d2664764f0b7a82963ab70f18eaf43c4978e87f86ac5fe8f))
(br 131
(br 74
(k 5 7 0x284639fe8d0f166c448a846c758305042d119dbc62aa521a2763ad5)
(br 65
(k 6 9 0xaf0409aa445e2af50b3410f6aa8566a514a5160a7889aa3478a9542c11191fef14784e9c44ea04999e287985363d48ea6d3b49d42bd)
(k 7 10 0xbd379a646a6c698bd78b14414d52f5e21825ea6c4c61e8cacd1a2dca9315a61025e9aa4ce22f11334db4c7aa3a3e51d2cc3c57a9b98c3efe710bd548f1528bd11a5297af143c3c54ad34d89143c3351a4ad4af15984554af11ab27222cd21a6a87f234d363c754349)))
(br 143
(br 74
(k 6 11 0x294829e2b70a36095e1373320b275b9bc15f5749d6218258c34ff19248c9c64ccd6e8325c29491588a324e82a456ed312923af14356e1e286a52af2942dc949dcba9b13a86bd5630f)
(br 65
(k 6 9 0xaf16214b0d3fd5e3fccf5710f5e89b5895f27096c9d620a54daf61e9721626d1a31522589053c4d343d4ab7)
(k 7 12 0x23c3ba4ea124e9b17b0f14226d62d31e21ea3259b0d3b8d31524a55f0f6288cc9c938a969adc54962974787aa3b1916e4bbc458b4c5897a234b11e2bd5bc3c6099a5897a17a5b9f49a96f43469936d4d9c4939e2474cd868af629270a5a2a5c52b4d1e324f1252a1c143fd1b435923fd45829e35f145829e29714a29562d3192528b72f4a5298c92f4b11e286adcd22a4b12f4a5a2c3d3749)))
(br 149
(k 7 12 0xa58ec142c58e18e8357c3469864acc2cd92951628f888af18288a729582c9c4b5498281752a244b1a4c14f18e82c4c925d3649d66418b131d2a5d88841cce1aff0b18aa1a31ca51070d648b112aaf4744ed4a524951462c4c563a0d5f1523a14a8357c34ff7885ea6ca512a41abe32f7)
(k 7 11 0x88a0a8cc9c85a5e23aa6cc44891952ca6970f086b1c8cbde5e44488b24a2923054664e16250bd44a88d54942af11a324ba9125e1aa771fe09b6578adc78bde6293a961e4cc969318cbdc8e91d2c6621750dab81c563314b87fcb458cc5ee4b48e85ebc66296dfc7fa8a475e2869dd6f0f22213b118c91d25b1513f118285d87c9d3743))))))
(br 77
(br 119
(k 5 7 0x23ad3324829922951ac10ee2360a435a66489dc351d50ac486a322c60a4150b16266c3592b7)
(br 131
(k 7 12 0x1bcd30c12c6aa52a34528ea17af13e91a43cd31aa5ebc6621625ecc458bfe0b491aa262a29bd7a444d50d537af5e217a6f828bd1825ea34b11214c57a58b56463044c5e2bd2c61e35498ac5a6710f22dcf9294d5414de304b1468b169a543c56e3e41e33146c1482a958220aff354f1142408814e9124b4c35513a409e2a55e8b7c8d1525a3560a7898c879e282a956283)
(k 7 12 0x2dc78a3282c9c78a32f723a415fe1e2292f13bc3d6e46494a3a5ea23050bf0f938868b72f4b188bc45ec6498c3def430be43e922a4b12b882c354921e82d148d88899258bd51d868a97fd5cee22a66cb47d29460992bb10d829e217c9596ac4588a13892aa9438a520a7890d3c61e465051fe86b24fa711927fa1a78a556f1f)))
(br 119
(k 6 8 0x32433592b728c8e89123e0aa9086b25feb116e21cb78f9263b91ea50b18e88ac1c6aa3b0d66882b04bb21a8eac5fea1)
(br 71
(k 7 10 0x1eaa4c9c2bf055bbfc4650534e4e20b275bc7c698a114a295a7311ff05a48b7294b14a84e893b34f5508a152af43c45bc154a7f9eab141c1c64888b256e5e8cd5187a99abd5084b56eff3d56247495bfc88942cd54854af46988ca1a817894982add4b37)
(br 65
(k 7 10 0x49d9a415ff074dc41e4e7f9eab11077a99a528b1294be9d89ba0ebd7fa8c162ff25683b352a23e1a60e3bbc54ab71194158e938c9465ee11aa514ab78f8d51ab190b721b0b58c147f98e408cd6aa860eaf)
(br 59
(k 7 12 0x41d372c4a92bc34d763fe9215f0d3fce23fc7f9c60e47438bfe569ba845787fc156e588f215f50d8258a34a92dd4a5d8a113af91a646ac478a944355e2dca97fc160e334a517caba6e69a1c52c54a735f29666b256eff0c782abe5695)
(k 6 9 0xb12bc1828d578bb3054a235629506aa964e305fe2f5ea2059a52d0f34c2aa0a9517737a1a845495e14a790a55b8ff57a345b9622c54ad34a87d294f5334af1a691a545dcdd4253)))))))))
(br 62
(br 153
(br 77
(br 119
(k 6 8 0x2850b4545464696850afcb7326830d182a8a3a4ee1629452976c93545daf60f190a92857e1fca35e96e2f4989842f682812857705)
(br 74
(k 5 8 0xd308e9fd4a51b0440a32829a63051aaf19221c7769aec3c8a346a0a1e592b7)
(br 65
(k 6 8 0x15e4715e69cac57c7c51a1c629822957ef71153354618d29578e6b70b721a4eab4b61849d578ad0e6b73c8409e2bf2dcbd3054b07)
(br 56
(k 7 11 0x46c3c4a64e18e0ec91421468d918a12361e295e221a94abd92c1192284c92b8c934d0e464649432334e0ebb14f21f49938f1465ee43c30c151915d41692f183af48287faf51a20aff50886a52af2ec91a1e7364adc1fd0e414ff146278e64459b0f5b895a1f1d46446553117b905283111e31515d2f56d98c660ebf)
(k 6 9 0x94a1ac121a7f90d64cb441d154370ef117a32483bfd763255f0511a6a841662bb8f8f1234c983c8c24592569522467fa34c9609075ec3c4458a354a55d992d3)))))
(br 93
(k 7 10 0x13b11414668cda4a6ea1142649a6951fe2749310277698a50af6ab4c3b93ac94a8530fe49b1c3352a3366e7750c1c5e8d33542de3e88b253a2227ab4d5a444812f5528f15a529a62959245440c650d3351d21a8ebfd42ef07fa4d371feef5684459ad31c4ef4e93707788b34ff508adbfd521de89107ada8c6a9de524ef3ba4c46505ada1d4abf)
(br 61
(k 6 8 0x66a7ebf094a457e1eac747ab43dd1ea907fcdc9b98329418ff778cd20ef50ef94bfd7ea3256232629432b418c52860eaf)
(br 81
(k 7 12 0xd24697a792942358a4148587bbfe56f15ea3c6296e9b8b714b3b20a2be330b8385b8bd294b7bb92c3d4cd568a160a1c295a6454f78c8a182abc5687f5e98a5bbfe56830bd8e99a23aa10bd95c15feef1fe9d8d54a507414a0c449b9ee5bc76b63347b96f1d20aa0a3a6a888b14b73491d60bfe56bf)
(br 73
(k 7 11 0xff77b1c1fc7360a9420a7f34e56ad0d5324a51ef291aa94be4cd41abc648cd31cb75081fde239b054a292419ded35692c5796e464f152c528c943d2d4655f5b8395b5f8bf11d3fd7ea10f160a947a8d366a4ead0ff14a94ab506af958a12b5de5b)
(k 7 10 0x2228eaa50e21d4abf11e2844893abf15a5292b14995c9d528f2dadc1de562dabc204871a6a55f82da44a523a939fe4758ea15b8a54fc52c1c64a82829458cc2c4693a20a8ca745160a8ca455a3e4cd20b0b4a88698ef513a63c9c639ab1d21a3365a4e60aff50cad5e83))))))
(br 160
(br 77
(br 119
(k 6 12 0x324731822fd531b02068abd82a220eacd4761a4464e2b488a1aa18da5c5495ad30a9334a1408a93a9055e9111430d64aec16d425d9825e90e2f60e334a2af56ea3)
(br 74
(k 5 7 0xc10c1409aa28c94c3d1aaf15e4b887b3546b70d54b883b55a61fd92bb)
(br 65
(k 6 10 0x4bcfc569452771f41d5f270ad2de3e83c3c6288d60bdc1e64e1e61e0bd3056f1f9f9cc5795ad30b713e3e3de560bd4b9ee5b9832b1824b8755bc7e7ea3)
(k 7 12 0x1ee2a4a19f8f78d86aa84c9939fc2a4a13f87bb04a92d87896d5e1fe86a85762b4a969d5c9188734e3e304a19f8f78da8c1855e568cd5085b1e2bd548f14352946d830f17616e4fd7675354a166886a1eaf2367f8bb86a8592142c920423a8ca525b57a1e1144f51a3582204509072731d2d88ea8576755485b28a479e2a31e27f11f15cf78d8f7789857a71))))
(br 87
(k 7 12 0x4ac2c879ec25cd34aaec509a72b16e2864e21c973d88d2049c9e28ea8a8708187a8a972dc275424a95b2785897d147fd2c698d34b9453fd0d5bcfc3f9052568b270f1204c9858a186bdc19246cfe1ac795a0c419462b4956987328c34cc68385893234ad2842969398d42832d8789a6c5284f61aa952857707)
(br 127
(k 7 10 0x9311b77a5c43d8a31c41a5d42b70f2608fe0da830f6ef4b850a0d8ead21e5faa411a4addea95b8ef5683ca34f16282966b46c1cef608629a46295a54d14408779ad1ac15fa8c5089d20aad2a51e49c50b1e0e2b4a111140aa57e2a447e0aad11f82a1a8ea85debb)
(br 102
(k 7 11 0x2522f43d52ab70837c9aaad8f862c6c4ebd441cb45bca57f0f1762ed425685bb4c4aa8abb4acee2f440ab5061471b1a63c4c934d771f1a651cad1e1771f0e29bc6c8d8f14dd1b5188dd752d87d6c91851cfe567f11b988a91524e9c4838f93f27e6f455fc4434d1b5f9022a4bf3a8d3082b71de3bd76a1648778fea11376991b77ab5ab0d)
(k 7 11 0xbb146c50c750b046297e5d8bf2dd1aa912e24f076397e434c75d82fce2a36288690f1470763a85820bf87a8c9b841c3d8ea15e846b4d0f0c783a4e0d3236b70709dadafe1e5f11a88a16445079389f28c409ee1f3720e4467e42e4e2749b8738fcfc7987a0d5af5)))))
(br 77
(br 105
(k 4 6 0x474c93bc3457c1457847576953b9df07)
(br 81
(k 6 9 0x444888b721dff1d2fc2f45ec74d5508cd4551b231073beae286364ac50c4def1916f050e20df1f48e0e4adeef1)
(br 93
(k 6 9 0x5b7fc742d9df1124e8992777c644f8a4d5e3b232fc246578693f0492768a698891985b248fa369184a6166aa3af724707388693252af1)
(k 7 11 0x2f45ebc4c9a28ad292b748c9c294f1609925f8649f2c143877a386093a6aa845257af13264e7f2362d97e2f4bf1cc306265b8c816d4ac1222bf22238af5e2f721a2ae5b226a18c8bd8290d49c9fa4e7124e0737cc9e8b136495f1924a8e26f17a4690717af73896de2af))))
(br 93
(k 7 12 0xa508f86a0ed50ee3560e2f44f9025eaa51ef107f22278a752ac911b5248ea54ee1e27f1ea8ea8c4b51d4aa6e771e255e6e9f17a465928eb1e0e1dc9191d9b9fca311d127195e992c789852c551924e3fe5b1112d4dd7b1d77a84474699534923a27c3f9dd4b3723aef868a12a43f8c6779a443c7423a2bd5d3754a7e22474a93bdfebf)
(br 81
(br 95
(k 6 8 0x4454b1ff3b111abcac9593e1531177866cae8f1b4dc2d877a34d621a88b3454c7656b71e24ee2a8888ccae3a46c78cadfef7)
(k 7 11 0x509e33b42c60a0a08d63ab4639158eb04bd50c4c7a88d6290520e3de563de3685bc57a8f1152da322dc63ab60a69888cad1b08d414d52f58f133345ec7542ef049a528d60846adc7f90d3fcf111a8c96ec78eb04475fe7899abd508f711a8cb1ca993e4658f0756907464d33c58a6b))
(k 7 12 0x649cc5e88d5697e304bf3fc6c56889c65422959222a86a3a8ccad7ef70b682992af0c95b95e11549e0a8ca46a5c4c38bbc1ac5b839deb750b1c13ec75680fea16a9373c54b0d4157e23b0d23b050c735c1c1fd4211d48c7c56bd51f0b5b8a492b0b12b2b07785c1d5ed3))))))
(br 153
(br 48
(br 77
(br 119
(k 6 9 0x5faa4b715a1527fc157a2fd05589fc0ff5096c6f8291914166c359241d7ebb0c95d886c15524155a43562d3)
(br 74
(k 6 10 0x304ad0815b885a055a1fc2eabd622dcf30f15210237abd822bd63050cd5d88358bc443460ca50520e66c3d5e8d0755d95a5490721c176628e9dd62d3)
(br 65
(k 7 12 0x1fc20582252cd31522334e6b705b244c17b877398fe2751d49da6b10bd43553838773992741cfe4b488c3d197b8b169ab47fa521a664a0a87d0d1f3fcee4a4ff5b90f465ee274ff1592785697b453fcee15a81274ff31d560eaf)
(br 56
(k 7 11 0x111126d328446abc235e2b70cd5b886a328d57b2464887abd1ac10bb839053c50fa1883bc50543d26bd2468791d6990f25286b4e86b103faf60a23a750ff3faf5422ecb169aa413b11549622a55d13b6d7f84eac5ea0f6a0c459a16e73222f71fd7abf)
(k 7 11 0x649828d182668bb5ea84505053a9055eaa423cea4887fabd1ab120a2848d918792343cc1e1e2c5a6ad18a6090f4148d568489b4ad235623c4bb5e8ad15b0515e60a34879052fcf183af45f9a6b123c275e224677508b16997ebbb68d32ecaf08157d4c57bdc2b4b11e4bb839ee2468ca04469e56e4f17e69caeb65f)))))
(br 87
(k 7 11 0x5092abb14216da72b11a4a8ad0eea13d83da7424cbead0f6a106395a55a61aa4ab4c434eea15dc1c9f95a8c8f64b5191533555a5b20a8cc2c4e90b4a89d354c750d560e4b5192329d069409aa468c72de0a252f78cab43560e86941859112351d3e4d58c8d521663b04889fe5ba16b182a546491d86905163593d51d639aa2b5057fa865683)
(br 93
(k 7 9 0x589528f1525095a254ad2860e2b4c923aa1778a93bd7eff15a21a63a4c2228ea5ab19ba3d42f5077b2488b4d1e435115f883b544991f1121a8389388afd5a1261fcd347c441dcf631c3b9df0d49b2449af542cd)
(k 7 10 0x47464bd4668699edeaad0444a14396d9a1079d93b669fead4187a9fe91087669fea12a4f6bf11e15a5b488ad25488a3d9a12d83a44444ff4884a91e42d031166ab42b52215a917fa8506b70cd4797e474ff07f21af766afc3dcc766af5421fe6692a773bc8f548445421ccb782a1e1cd7eff17e69bd43bc97cd486d057e34c3f9ee5bafe226ab355a93))))
(br 77
(br 119
(k 6 10 0x5ec9cb70bf5495a304cd2a54209d35633075e9fc11ac1334a1232bd838bd3356ea30a5334a95fb4c414ee17a50c164e4b56ebb)
(br 74
(k 6 8 0xf12b47b9ea3f946c106499b2d51adc609026a88eb051a47c46c1e1e102f9434d51ab0769883b060aaf)
(br 164
(k 7 12 0x1c57aa30cd38abc57b04349050eef113183afcb73c8354f2bb1fce2434bf11b2343c9488d8abc582a50d3888468f30f60ab47f8a52f4fe17af15186d57891c9d761fc7922a6d66a842359223582628b76686ac8cd32530f4155a910d5294f23345fc34bd3a91517a869d4e2a9)
(br 65
(k 6 10 0x10f3fd5e5b8639392d44443d19aaa52af7bd0c3062a7896e7f9ee2b4af93cac5191913a5bcfd5e295a71f15a508e65184f4e81c93aaf318609cca31fd4b07)
(br 56
(k 7 10 0x5490b5d864ca4ff579dc2957654a1c2fd465d88a99a8d19a812755eb714a548a3304af4693a0fe51bc4a28891d662a95e8d343d2327488d14f115ed566c1c4355218264c354a324d51d4859aaa5668a30c9869fe6aabd1a21b4114b112228eaa48a97657b553a20a8cd3c8884f878ff43105579471f1522249d5789d2a5463fc1d7b6d)
(k 6 10 0x1113c417a7334d3a2b4bd5d88ad54bb28acd57a045195e1a48c8d2491548fa866d5da845691e9117a2bd1a2f47fa1a8daa85ea05761a48d2054ac1))))))
(br 65
(k 7 12 0x50463be55e284915b94b073bc3dd4a474f5438b718e48ab45ba964e31c41cc75ea8dfe414c91193253af909d93a84514ff1434134a3a2b29d7c9aa4b57cac3d463b346998e915693b18aff518a298e7ba4f2b10250c1d5e7b0f560856a449da94cd5b927155668a2ab6325160a275926ac1d5f0b)
(br 119
(k 6 8 0x5baa40b747aa63a9108ec6d262b4bf5191d4150b5da948585d8a59dafc6aa842ed4a2ed42c986b342fc63a852611e56c1495a8483afd462b4bf21a8ea8576ff)
(k 7 11 0xa495a4acada6af0ff34cc795a4c828af50aec42c5b2b485a54509ed5e2842fab45295e3da55261827a95a4acad470707b42e0e9b83d55ac70bd8e8c97a834af4c57fa8c3d55a0b6b752b4e562a42a477272dc334f5508ff54cdd768f1073f8ff334ad295ee19aad2a44ecb6a569817d4a435073dd377fcad463dcf51ee83b345094654bfcf6274cd2941c54a54a1c1c54a54bfc232a52a50e7fcdd76bf)))))
(br 77
(br 119
(k 6 10 0x5bc7c3356e21ac12b4bd4bcfc2dc978fa16bb0755495ad321a17a86a5eaf1b1766083fa857a0e70509730c455a17b111aa3a95a5ec155327)
(br 74
(k 6 9 0x64cad1f4badc60ab42ccfe6aaa43051a4ac1a71f66c844b63e316870f40abc1295bb24c17a830487a16cd94a055e314d2a3)
(br 65
(k 5 8 0x569210c30f468f74eabc7b8ad3064e16f1f9f9cc325074e8cd56b4c9589ccae7ea3)
(br 56
(k 7 9 0x354649aacd0d5668bb3345dc34eaa90f741cd53f8519d5020fe7554af443c499aa9496c8c982615784f09ebf51a3434caf23685aecee2ed2e4fd0f5b92128cd343e0e1d443d1acd23ad524e7b94347e1e28af743ca383af6da9d)
(k 7 14 0x30a748d976c113a49d5e51976a10e6698a3c3d275794722220a90d4d7b8fa87275da0434c765485e9a40af25cbb7fa1a69569841fcc26511b3fd0d3488db067a6d0fe75508579847928418592629a423a86d5c2b4770f3090b2870f62b051b49)))))
(br 87
(br 89
(k 6 10 0x20e87a1a8591938a344699a43c8ca4f075e91943daa9d0d53893a21b0f46aa48393b87890c1e16959514f4a8a7ac73549d93a843565629f2741e1695)
(k 7 10 0x42c4fd427b2ec4a8ad255a72b0931a69d23a8d3884e91a5f5687b508315a72b18a549470b4ac1c22287c9c88a1b3f9d8509397a8cd2768b571424a87356c9e1609b3b13b49d9249d5b0b8388d18e9d2b46a98a3e48d60a549f888a1a8ecfd8e475ee274c793a865683))
(br 102
(k 7 12 0x142569531f27aef0a15dc740f78dcc57e46c93a36b3a7927a184e95a1fd2750aec5f9662cd531b9b8a315a5fc6c2fd3a5088156aee3f11028566c715ad311f4193720d7e59a8e760b338a74ad1dea15d8bf34c5495a50bbe370d16e0955bcee3e10c49d8f4b24f674dd670f1460ad9ba8d06285de2233712a46bc43d52ac926e0ff3793a85670b)
(br 122
(k 7 11 0x1195f85f2cd2a628712057a0c92fa169560a8c5b96618e93c1c59c3d7a9d12b2fcb35188324eb36388ebfd0d31d8218e5f5e86388f31e4e5f1925ecdd76a110231d2795a165d8a334c59a5641d0fa5b1c5eaecbe1670f25c285665952952d06c72a28c98a85a8c5f89520d02d309fcde2285aecd223c4dd76a5a7ebf20ce6ad)
(k 7 11 0x314c1182a10599351a2ccea4e8b31670f4a98aa90c917ec1034a748d5fb15460d2c914631d929518e3da768d9769d598a30d563946b32ec2363a234d2c1508c52fc2363651accbb17e73548c728d3b15277c6c829aabb2768d9767307f2caef31622176ef828519ad1b469a55aff)))))))))))))
(br 133
(br 105
(br 89
(br 122
(br 86
(k 6 8 0x43483a342368209d23e6679889bc5291b090e64a4c250841a749da2623e4e7928a879ce224445b88393ca52299)
(k 7 10 0x8d0c29911d4c93b113c44c88d9a91d27622910f115650a4b410a3294686116e9aa45f213aa110749d1619d4e9188b340af53a343f4e6993084fd2786a949988842b3445836cbc33ccd2753c354223b6151453ca4a5a66879299399c4591d1fb294c9572dd2792dbd2223aa7257071324752225499122a72ac9de2c9))
(br 87
(br 131
(k 7 10 0x2229d4342b27b5091ad519a414f94453a1514453a529c5aa234951529da09bc0baa908550b550e2243890a4652144b34aa9e28c88550b554a20c354e2631dc99a4e6f46a9c32511a894539959444f94e9e249c8cd151d26a52c85aa99)
(k 7 11 0x11d405aa994244a50d3565f4f0d519d328483550e514ee9942656434d53c69f572663561229e951ecde4044753d33272022b27b9991115a8d3548c91256a96121cc4693a770e678b24438f63bb54222573d8eead4ccdc4145d548774689d4c8675281fa7352a2478a359206b42a84a50ee8d2323ba65aaa7))
(br 102
(br 136
(k 6 9 0x1ce6e8b11b9b92f4de3295a744dd164654e9123295852a8450b566ef10a7495225095b01091939274bc2849135cdd4e51487116ae95b2713a9ba8a6ac4e6707)
(k 7 10 0x9194d3c2467b2723b07087998868cea53554e29612f11f26ac04929372025945901378a584814b099bbc50142878a0248d6535122b70f148b24ef3b2464d51a0c28748c4588d5388b10aa783cd5aa49c9bc249ba32a70ce485aa0db593544295753e6a6753c1d4a29d92a1))
(br 82
(k 7 10 0x95c9cae932226133714e424aba1ca721a8999dfa2932722a84829cee3b3724e53c35e22455722a82c4c58922a0c760e8516e5393b2771b1ae6e2252b9382b6671310d35844d1491ae95b2783c4429e1a5588506b93a2c7f6a8a70ce83a2c8eb55e2a1)
(br 132
(k 7 13 0x8e96eb116ead1320919ce0299568992355212239cd4b70e648d25626a8d52a49d9ce1e77026c75221417ea644d6028d6295a1fb590f651a367ea4f350569ce6e4dd5649de3490ca5593d09b1d78d5d621328d1631d6aa1416254c766f110b1235e2a1)
(br 72
(k 7 11 0x12b4c94f3f0ee5b8a153d3c2c4c93b93b444c916ea978cdc1cd4e2a4852869f070874dc32692576230799848d5a649dc55a1456c4532284a5abb112669fa14a953c4c58992568ad19278a642a4baa74289994ef1314c92a49d132ad8888d2b48db254327)
(k 6 10 0xd52c46b16305162549dc7e8a92c4d5aeced1121a6aa842166a1dc854458a11677051c1e923c429de2d5aba15115890f3c477445520fed50d59b829c4d9a96ed5a7bc5431d)))))))
(br 83
(br 122
(br 100
(k 7 10 0xda3ea644b90644922a521a18c5b28de28d2529a935123193e92956c8328d1a810479e29545866d14f1127408e60e7277899c4088ca04e67d48adc3e92922a94a048abc51a2a626a6da2933949297899c8c9f522c50fd4b8890faa1205161fb410fb113c4f2474fd0ba3ab348c94b9293d8e8f19a9f522ab)
(br 98
(k 7 11 0x13513546bc43c51a7106f0e6668c335a08ab28a732744e883d14e67728a4293a9f88a642648d11af19a91927c535e27588a442669bbe62a07da0c9e6a5548f8c34113af1888fd27a5694478d64898999228d2b4fda78fd8f99e521592e95929a749aa728a94528b0f39ab63281)
(k 7 10 0x4c984448791cd33112228f93328e328a8339e447dfa612ce3b8be9448cd667e4994a0428273409114652948adc3c51a0ee9d282889cc8ca2294bc5322548d129a084fcf3298887d4a51178a65860774e89fc4447e1ea2d04e647d274a5e29926a465f24fe2294a456ecd)))
(br 87
(br 131
(k 7 11 0x2341268a24448d14a249c4ed15f246a04409aa25486a353310d319b49e8ba9193893c34d58e8fd4347ec7c18cd51ccda2945d1b61b270e71da2ac4409374bd3a1429d8e83c50d469226393b242668a11138942a5112c986899c647c9c4a14849bc453a10aa10711dc6b50a1c8aa3290a6490a35aa49c8d112444e2a511ac906b90a65e2cd)
(br 81
(k 6 8 0x66a1c56a3478a642348578ac41ac6f4c962d5112c926e8f91f9c93b2869e0da8322e67448c98c8854ed5a81)
(br 151
(k 6 9 0x2c4a523e86a043e9222c4f147d033d10319102ad21a8c8732b46ac66273f020a04c63987d2148135884bc4fd8f8730fd39a24ad4662624453502aeaa2fd43e6f17)
(br 51
(k 6 9 0x93d6c354810d69507d6a9e240c662f4f089588d511af19aa223f4914243692b451e27eb150241444bc54a43481112a2bc5931f)
(k 7 12 0x8ccfd270c62147c9428135d3c23256a0506036d163256a04d7370b61dc7124294a4e8131895244295e26aa1493a2e8ca04d61bc770d542891409ac225621dd1a4241255b4540a0e3e1dc204ee831aa214952b45d4c94a2b448c65026b9b8204c63c48135cfeb60fa4098c4c90a409ac4a51d4667f5b0ad465062328135cdc7f57)))))
(br 97
(br 136
(k 6 8 0x49c3e8771454c9231966cdc4346695b459b83c9121e55b4593c0444a324750d28aa88ee449f44cb366ef1)
(k 7 13 0x2363986acd41da04cf4f0530a99a96eaf372b212b1b0f18dcd66f490919e99a2953f0a58d8a586c5dfa4143e503290b182aacd523a334d594bc494a3a1e25b4fd6c8da53250fa6685659b2909f9a94b1d78cdeae264b106b14d139f9bc4fa4e9bcd456d2f3689e4fa9692851412032946894a44a98290d1cd6224448cfdaa2531b1455688d58bf5021f4a2aa44dd5aa2c04d59a8b124425eb142bf54b1f))
(br 102
(k 7 10 0x2549924483c44a104de82f940494bc50a28294a3478cd63e1161cd0e4653aa91e29120ea09458ca6622c50a7a0e8d1e22b652910f29489152a2c2548ea529178934488f13c8abbc652132739f9de3e464ad09921c918c95b3f09f9cd321cd227713a4887952a2e22b7)
(br 82
(k 7 11 0x127489e22690788942b7105424f14582b60a7323af148844bc478a44b620e44bc62253c41d0d408a7a0ef136a2d421028699c86c5c3389ba7689cbe2efd2a63f5168bc1c4ce1a09fab94e3af111d83b550ab1)
(br 132
(k 7 11 0x23a354ba3e850d3c7746aa40ee99398264e67748ab41fa8540842a2337788776a89e8ee2151156a04d52ac5251fa791247e7af14882456e4d4442dcda7709e3684d48a1e4dd1b7ea14a0840c7e0aad39ac4469620e6559e2b11579b9deb211a9ebc4779aa22c5)
(k 7 13 0xc9444a11433d117071129e90526878cf50a88ac4535358fa7a83b1480a0a41e22ad1427884fe22a927ea16a878d6442a22a90b74466e82a0ed558911628c94144fd455bbc49f9524f98a8528447c50adcc978cf4788e6629055b9dd1910a297354dce61927393c1d231d222509224449fa149fa8c1de760ce56c1494a04d58fa2291588ad1224a6028515a83c458b13)))))))
(br 131
(br 87
(br 76
(k 6 8 0x7d1b4103159b88aa428189b349ba82a291d50656950e6409196aab4aa8ab35481899334ac58d052a0e74506acd6269bb355a77)
(br 139
(k 6 9 0x4d5210fd4088d254a1558831dd3b3911a4893a163394a937484255564ece5431d0774695a2951226e7f1ec9ac4c6a992529026b0c910335899dd424cd210f152ce52acd)
(br 62
(k 7 11 0x15229481a2895284d66323a24489a866a771221ed02204a550831c6495a86222b45153d4e50244519103156a8a4b261aa1418813e505324a4a6e28627113bccc2343ba044767293b25422348107740a755a3243f4be4aa048ea358b41)
(k 6 8 0x2ec899ec569ea28495669dc40a1a22a88a33594e844542cd6aa0c11a812f866a0441b555a2ac5192b5597c6690d588cd515aa834a82fa748d11a4eab49989d1ce4e2df454752795a56826f))))
(br 122
(k 6 9 0x17d130be89a848aa3a9512a4e8455e27f528991324343baacfac950aec455274c8a0b252a1767d50adc8ea2a3988d27440a2cbe89b148aa6a8889d2ecc50b7409bc61a0816e8f2ae563bc4532ad)
(k 7 13 0xfa4ca0c8f10d50a2c4a90548845a94ad888418fa9150adc29448a22a95b8b72959214abb093a463eb70a4cdd3945a2ea0ac52a47d112ad8a1dc5f2c44e5273e8a58badc41916bb50c7444562324314ad99c44a155850a643b856cce2220c77509f5771322256844e22c5077a78999de26a1558529331f0fa4cab46488127a9ab24fa161a2a9a9aa0453ccea54588b20d32a15d893a544cc456ecd)))
(br 137
(br 71
(k 6 10 0x25c1227ea5cfb371ea445522131f3d484c455ac50872227d54899102889f44ca2240840cdcef095684e9f592bb18a5285dcfc1dd022ec8528a9fa96798891f446033713513548c163e88c9d5ac3)
(br 86
(k 7 11 0xfd107330835d92b5793f0913e1ad46c3067579214fc9c20d324dcab84a5c7e93e51906355294dc9f25d058f9420cd285027ea0a6b1aa409fa8297d5f171333d8978f86194c998d52c6127b9b89104caaccec32be2e77)
(br 98
(k 6 9 0x404a286b9bc442453e5191f4452eb11290fa61d164e06ba7ca62e1027b16230e22648c340a0c88962649026b9babc5181eca344abe2e11151cdc51c5cd6ab)
(k 7 12 0x2948091790a0440829a05235594a2bc775488ba8c80abdaac308166842a1c40abc619ddaa4854abb0ee245ea48576c913f27cc34389f8b8c33b861922850c39b9de921fa978f93722e6720b2f57ac48b9174251126a88bd445d3a49c1ad321ecfb377ab255e1ec9ba0c4e9029708166992775d89d21c8bc0455c2562a1))))
(br 143
(br 71
(k 7 10 0xbf417aa124451d2230954b1456817d42c97aaec6a9521f4d520aa92b64e1e2a91e327528489f4185323eab5ea105309aa80ab44f54a2968a1747d2b522a984adc4049b8d540429aeeae77135488a0a6a4980c9d5ac3)
(br 65
(br 91
(k 6 11 0x27e7ec762e194deaf0a66a91978a94505e2cd25264bd46a88ec5d09789eaa11ea12751502af334408614cbd6828b88b873a2aa68135612ad)
(k 7 12 0x25c2944250252a859a64abc0a697132675288132542bb12545d5e0ce8b1fa14e3b17528a5849013f586b1097488976189d30c8b9193d682811623d4cd40cd492a1261c448bb255ec51ea204a53340af9ba4e813e932f5a0a2e2951117681356124bc3b8ae6ad5d86ad))
(br 59
(k 7 10 0x424cd101668cd4bab44a839a5e12b10a12b5ea1e2c92b440a859abb08da5d6251488c6c8da555226a8884294d035756b0c92878b362e4461212a6b4c91711a4ca22434f16487128b0125503573391121aa2b24ad1ea4968a44612c53dabc5791a489014c83c5325dabd4213a78b342c458c767e7e8b119a78a66525dabd2ab7)
(k 6 10 0xa312eb104d78851916f1668cd7aadc58828c6794b350228d4a354815babc3d56e3243eadc3353228c672dcfa812955ea108bb0d4649c66c5cb7578549ab0925457a1266c052ead))))
(br 149
(br 71
(k 6 8 0x48adc2dd2252c9c2856e62c240fb375587d2456e628950915bd3c123095b97ca0a232756bd43d5116291152885444446ae504812ae216a3119bbd55ac3)
(br 59
(k 7 12 0x2b4b12024dcc97a86724a4ad5c13242d5d2ac966aac848ad7a840ab440a859abb19a0f1469324ad5d8a25cab292476ae95588abbc43c6aeab0ab356ae95548812aeab56b0c588de2562e284ad84932424434ab3c5350cd80a06af1733abc133454743e8ded50c25d91d35ac55e4059a7a84d6024cd151d3d455c25420de4cd14cd1322bd1a48c242bd02489414544ea52614cbd55ab7)
(br 91
(k 5 8 0x49c6158abca0bd4888952455e122817aab43ea8a529ea10157ab612868af475aaa1)
(k 7 12 0x21e121428714a48c9c88943094bac44dd0d3c50a476223d54a56b0c429ea334c31271133752932f556815e77370ae15eae33c9d42bb1093361e9792e314cd3548499c97ab8f15142fd5c2961a7899e4e4bc46962528ad409ab090912752f28d021091fa052e439f4ab8a53c65ec39b820456482a96ae95589925f4de2eaf))))
(br 71
(k 7 10 0x2dcad112a5192142b778c745683eaa4ad153112856e475351751162c242f8973e839a644c9f56e5d98a14a4085f1ce2220511acc24939422823b49d6e9916e5290217ca0c9e227d56bd4102f51164490b116294a24f112821250217d510fa7988bd55ac3)
(br 86
(k 7 9 0x84c5c13f11102afb5aae265092456f2722e4d6124255efd09f13e818489f2ec39add321032913f11618af4249d91939a64888af40b0eb22953528249e6a810572dd022ecc3318c530d09455274fc44faf5)
(k 7 10 0xa50eeb70778e94ab130c5b8fa61abc2656e2dd92f514a2743ebd59228c2061230abca558852902cd192f55d836cf457a3a84c648ea12773d56ea123a0e69784897aae88a5d8623a84c5c3ba5e4cc913d984648f5409f448aae27d1797b0d5ec5)))))))))
(br 97
(br 120
(br 83
(br 87
(k 7 11 0x14f4dd438ea1a8511286a94244a3409aa4c85b529f4264fa42902bd14f26ef594a3a8c94f4652250e424bc8ca5f370e35b2d91751a340ee7152816e434f3d5194688d1f49fa9697921a19dd322343392f3ba9512cd)
(br 81
(k 6 9 0x23a299bdde8bd5c52dde2266f1126e4d5334de2ef508cccdde26cf511b1929e1e6869712e818b89aa348145e6ebd)
(k 7 11 0x534bd110c19eaf44dd0a0fa91055cfd3248b36220859b96d7a16ca4a22911324491148b34cf1b081ada6e0ef1da1852ca521a487d4750d04d48b3622182235625b19a6d7a87510a184fa464ea5b12f0f59ad6e2e6d13240a321e461a788118687215e827d2414d0d66c442d8ff242819e936bd938851439a9659eaf4a18b2a657a2869188b363697)))
(br 89
(br 87
(k 5 8 0xaba3442af44687bd0c6744a945295746aa490a642358a91)
(k 7 13 0xa52a45599a910cd9b833a14a9939cc2e877468a50851a54a5ec9d9a0eea50ad9df5749d378e92786a14938ee8d549fc294529531114abd01c8c27715d7a21486c45521a4bd2243f9dd4b1b9b8338a5a4a143391f1114a26e654caf64e8b11a294ab524a1bd48e94388a92915888d23a8521a434654de3b11548912349487188a959a2148d14a0e343287374ca2d7af7))
(br 77
(br 119
(k 5 6 0x22c54aec2f62ea31822ed625497a05b5eccc5ec8d46f7)
(br 161
(k 7 10 0x20c1e55215279919571b22c388711e4b141aec20c549c67e971ea8d883458f5518a526a52af4f54bc5c4ed4a0bb114356221aa9106a54288aa9499a1a46ac5ea20c669c4a4aa4524bab13b894d249197c8d25d7af7)
(k 7 9 0x4ed118d885444bd51bdc4354a21511548a32347ba2e5b5e9c4415521b5622a57a076b124693aa61b490ee1354bc5c45d214b91727cff275ec04526664592724e8f071406c7574b85ea5d575d880c5d472b)))
(br 71
(k 7 12 0xc50ef3f9eac111d23b2b21b494295d1131d888970fe5192f377aa94959371de3a28e7a434434852352e1fd4a489de924dc45c9c9bc7442c36221165d92e83083459764b840c5d47377aac43f91624e8b9fd2e19c93a2cbb4f87f22ca4a028b87f1b66e9752852eae8bbbc8b88b8d93544545079b0c748bbd6de4b8ef27d2babcdd46bd)
(k 6 8 0x156970bd236424884911acdababc10b375895633449244ab892235233757a0c2228b548b1444067a7ca51a43af546ef)))))
(br 130
(br 94
(k 7 12 0x13645a0c5158297054cdd1ba088d8a993cdd45106a2d44e22522251f278091b15223c368ba8356d15820e42152e6311e8d8bd946abcde128d58cd45153e5489f2a49ba8ce244c6bc6c11e894f95a54c9e0212946d454fab48da6c2529c9a55a194a2944a2a729e9a4674fa3d8213647a5c4b9469484da2e368d58c8ca08a7608bb22c38982730fe45a3d060795393647b052ea5)
(br 87
(k 7 10 0xab127358ee6f12a1233746acc2361a235aaa710d0df37418449bd4ec12aeb587353ac4112a747c97947373991725c4bcbca32cc0ce6d58912a786956a50abcdeb2245379a94a404aca8a1cc4952b04455aa914183ba0289137418852254ec12a2418ee1dc53cfd2794929455276aa44dead)
(br 143
(br 82
(k 6 9 0x1434ba4f0d058a54bb49ca67322e08556cdcae4ba8c48916518a323a910eefd28a428d2c14ba3c4d91e17c732345b4f8bb3b88f11e77136d7458869dc4d8ee750ee4353647a2d2f1b)
(k 7 11 0x4a912489be362149a9d52ea7136539121bd2a46a8c107274886f1cc1bd22855188f1828714528b57479466f5dab48e8ad84a4e0ee73a28970dea349e1a514518774ba45aa292970a2cd4b6a72127ea8a489de36a90bb418a29cc46a3d2e2ec12a734890d3b87e9dd1e97918bb28d0d13fa18a6519cc7e94680a3c6b8a923c7ca9e7e434bb3b88f21a9b45c6cdeb1))
(br 66
(br 171
(k 7 12 0x349849b8833bd279495626ca73e63626cef29d46910a78d956a9286107373bc8db5cca45c4b895a5cee45a9445a56339bc7e91b2347854939a1c742b4a7a7ada22613352866bc8d56b11de8d8ad9b8ef46c4f9522ed5b37328a5176ad14a568a52b6b3370369166f294ce29eb22962f3d478833bc8da9d56c114ed5)
(k 6 9 0x519370a79ba8c9b9af1b48ab44cece46d4e50451a36919baa44fc94a1b33b3889a9e8f4b91b538bb46c53aa453a8c23d4a53e47339b83995647aeca7c6daeb1))
(k 6 10 0x613e6365dab423d164bc6723c4d83994d2a29430d149147cfc23e6e26e9e6bc6d2e23c8ea54514da39a9576b1156167374589b255761aa3554e4dcab3550d4acfd2e53c22d6656cde36a9)))))
(br 85
(br 140
(k 7 11 0x2a48b14a2555abb0de408abaed4a691ee2058aaf15228cbb569351524893262a6b37668ad28dde35c99c351d11228c8b4cb144d8184ba9125566cd0ef399462657651444cee9926a9166ab5ef1104ba358a5694a2b4cd13218a4da659a3355af7888ad408f912e147333dd5a812ae26e667ba9582f5)
(br 160
(br 136
(k 7 11 0x8ea544d880c6c3b93695ccdae7d26623c4bcfc571463ac526642841994579165d8c637a5492a6e5da7e184492669f9ee3f37859906f731a163ab10d226c7ba425328d02205524054a12b9fb149b07327c778da9d32cd0a74de3628a3bd324cc7f47cdc1dc909cd2a4cb5d764dd46ad)
(br 122
(k 6 9 0x314ad2947f94a990ad26d9a3f58a8103aa67374793653b0440a4645dfa25286a0535085234758ebfc28e6f23998bb26cd725e33acdeeb1)
(br 87
(k 3 4 0x979472b06728e56c5)
(br 66
(k 7 11 0x1827524af91fa3dca33f63ab10f7779364cd213f5ae53a047b9faa527e4b87ea369fa5d4e058a3d473f46d339b81ddfaa92c5ae242c53048eac5ef4914e18256bfe52334529ff3d909373be1235ca71237fd0dfa304a78c62867791ac4272ef12af7589bc5487514532608832547bacc9b91b3de927758bfc1522cdef3d28982a58e93d028ce435cb33bbdd6260c7435d521dd62fd18240b364b57)
(k 6 8 0x3abfd32972b43092e5dac44ce1a8493f46cf78e859cf746acc8da5ed77eaa446c7bb344aaec5898a2eca3569a5022024c902cd1018d8a633aa45d99a609a54b3b)))))
(br 145
(br 122
(k 6 8 0x7bb34c51ee1e4a35693703fa0e6ef766c449b94611f3712ad75d847936fd4252e19cd744c3bcddeeb113e139aba673747936c1)
(k 7 11 0x6294a56c845dc0480aa48e95a22c973a8ad43445c752a2128eaa51ab11fa95811e3ba356260c766e33426d9a9130406f593b81051b398e9fab192846d62770b1479369714323562d73bc26d1a2c55a304b18ebde928526e778c5266a91f4928a914c2c68a899bc7459936cd14628c5d9473714713a891366ab5ef11))
(br 136
(k 7 14 0x1943d2a454b14454f226489629f44c9520e69521562047a5ca344b141dd2aa928828d32c518aa90974a89728e8612a429bc5d18eb254ac4ca2a4f31d0aca15624fc59c6d3354c34409452a491077314a74c83bd150248da4a228c4aaa412f7b9fd66913294d5147b8a5244feb312ea73cb3448879245ee1671b166f725e1e666cd3f82d88f3fd542d88f3f9e5761acef1768a90a3ca3d46ad)
(br 122
(k 6 10 0x23c9994656b3499b145643fbdd06478831dc1deae955794b55d2e14c1a4aa3fa3d761023a8818ba3d46b11464d53e5394b2ec5d9163fccd1ec1)
(k 7 12 0x7f59c6c8aa4a29652f711611a52aa4fe152b17b8474bab12b57617629637010955d88dc352e23a5d23516b1a49dc7b84a4f956a448aa52237598693f46c8b8eac44cc7f4794ec1a490919a9d9029a828b34609f5ff2910229d821ee8d58c943e50215a911f5099a94b1502a4feb37b83d106598ef594d44a9165988b3bbfd6229d831daba14359062032f3b842a04234ee474ba51ac58aaf))))))
(br 140
(br 75
(k 7 10 0x18aaf13f46d4e54891514d5579f4538d5579453551b88b3488af435d52528a1a0d5e35c51a6d7af70995388129d8a3e4816084cc44c12057a04d47a1ac15285ea044c91a5e902a70a5608815ea3d46f5)
(br 70
(k 6 9 0x152bd22c48ca5a66815ea8c458710a79987729eae81579373344dd39454925ea0546f519a5194352c52acd0d09f4189159cdd5e46c60cdc306528dc8c4da057af7)
(k 7 10 0x48ab42f58266a94668995e88b90d6b88f9bbd54a8b0265eb3f1fe6e264aca04f53e6ae0ff371373bcae6ad5c08133af50d77b5d4abb053af512204aba7d5a04956a04c13552a2040e7514566ec1528ad48abc09a94a959a16caca8a7f28abb0ce3999a91568b30792ee2260902ad10d60a95ea2448e98295089a7c9140ab4a192f21b439ba955ef7)))
(br 70
(br 122
(k 5 7 0xcd5994a568c51368151d04338ff4ddee11e7f13652d1efd4b8f719d46b1)
(br 94
(k 6 10 0x146195ef1d4242ae47cd64f010a38094f7e8f79289f226a33e8b366ca422d6650d014d9016bc6c909272b49726ea380b54809624d87f5695209cc0447afb099a88f57e3ab14b8ad26d46ff)
(k 7 11 0x314a52b439892b114a19d622371556a441af013c9223dd1b5447fa3b394249158a5c2ccad4891b4347fa1a8dacd6246e02a907e97c7120dfe958f746c4d966ff9288f2ccad9b8609628f12b279163bb142a4fe4588eaa5eeb30a56aa6c7ba128d8f7949fe86ab6928507726d3f03bac51e4dbf52e27e871824da5d471f)))
(br 77
(k 7 13 0x102c123e409aa46c8135622a911154911408669c481aa8608e240c7c60a14f51a477a08c119a8107780b54f2a506517636479013f63e4750d889454749fc34ab8a19d4959fbf5eab10ea4950218492a04495026aa0269aa8751a43de4a28e0281a0880a0440502a914546e4a23ca33aac4cabd)
(br 107
(k 6 10 0x4dc32ca50d46c4048f13e839ea56242ff4047b91b80b54ee0fec17aa943dcf5b3a561097fd2c97bdc52501a7c6ceeb1089888652257a101a7c6c48bdceea9)
(k 7 12 0x44c7ec7c14d4a6aaa44fd1b868a094d1b8e91f7eac4548534ad62c50c59b8f55288ea3e889743b94c8ea14f51eafd2ae47d112f4f5a29223d5fac558a0c60895a057a27a8b2267717a4aaaf2b0fd60bd54a0ef1d24f0d0ef0102831d4352b3f3f92b51bd43b851404fe51af47a828cfc1dca3578fbf5628f))))))))
(br 89
(br 80
(br 69
(br 82
(k 7 11 0x2ca669e455a4224a1e690ee53886cdc3264f232b9b43fcf15e87ba1a9195cda990da1b50d24956850da5e866a24912b927474424d2bd0918d9ee93b35e255c1be9e1be771b3dd332464a993278688db35566710d1e23c6ba7f2f25953da7c86361bd4f0ff3748e4e48ccd1ae1360e6f1ae234cd242a8a230d839a47799e661131d5761ed5)
(br 93
(k 5 7 0x27536275eab10ff1fef536b2437a2219c7b87795e6e7b64b347899a48d36445ae15dfebd)
(br 60
(k 6 8 0x222cd1fe6b8d726e87a1c6b90e4d8e8ff48d1149d9ad521235e361a4cd21de27f8ff24ecd35daabd)
(br 38
(k 7 10 0x91c3cd506f48d1a48d7b092444ac650df4f21a8ec1daaaf1115e8ef46d052230f6ab5c889594d51126a88bc5236a91148d7acd0d2425253dd3320f279b9372230720f1b2568391327162f7788349bc57162f721e4624a8917b2b1aa5ecf61eff)
(k 7 11 0x86a347121221d9a6508d669ae6d2368488d2746d9384eb55ae45511324d5669bc21d9a0b17bc950d29ab2c25fe334872464f2321a1b50f0c9869aaaf2464e355ae154919b48dbc42f4d5348aa48c9dfe8489d405350ff91af47ba4a86a2ac924e518651a47199b559b55)))))
(br 81
(br 83
(k 6 12 0x43c234927883fe3a869d47f9198486f8ea35525e8552329fc4c44c6f42c75aa8711a64a44469aaaf0875e8f541c8324489648d51e3353248da7e87bfd1acd)
(br 76
(k 6 8 0x44cf542442bfc36bc45783aaed157a9fec90878d9fe1a47921de2bd0af9b8428ab590651e66f353fd0ed5)
(k 7 12 0x91bdc7a8857fc3c66cdc868d58e9364dcc91454766ed55784295278c1dfe227077a88ab54c915b1111564c1c6aa1d9a24687a1c7f95e66cde4a192af0a9438852a60eff20ef50c923280a366ecda09bc7886f13377bc415b6791a1eff43854bfc2f48da7bc56e2f4cd10e5688d66d646688d5697b0103fd0f1d3a8269128746aa66f09)))
(br 93
(k 7 12 0x1fc34a0c2f5ae48d36750d741878c4478c750d3fac4324f13fd0619288b34af9b9ec2227b348ea1eb235891b4dd7a136bd13e3db359235c7fb246b9ff3729c943b8ad295061dc9b9ec7893735dfe8399923908d73c453daeff1fe14d4b373fc2478877ab87b2b45794a890da850a53259a579fe6e26e7f55c7b14f3fc6e4e105429131b3fc58a75ae6f1065e90d2f448cf2ad9084ddae579ecda99)
(br 87
(br 76
(k 5 7 0x20f1d1458ebfc4cd27454db0d21a1b487985fead0f152e422961ed5)
(br 83
(k 6 7 0x26a7fa34429fe1126778a941ecda1b4912254a3fd1ac914a2950e4a83dc9c52c849ec3d0a465210f73343d1ad5)
(k 7 11 0x8d21ea5b546691ac909bab6227c83d92156bfd1a20c87a6e871119b9edaa4dc3da359333078a6e56c44d215aff4694b0914a9384659a54cdd27a08aba4e6b99c93c1c861ec46a74f1356960ff56c444ebe44355b051fe5490d0d2ff56a347fa944f51d26e83b35fe41c839ec6786b242b66e2748d12734ab5f20f73749e0a435152b30515b1983b56666f)))
(br 63
(br 132
(k 7 10 0x2dc5585f35d3a4dd3b26e87789214ad1d7fdec4e90f153377f8532dc2c4a5298f653d6f7b78c9c41449d3648daeb11fe1a56ebd4e87b15b112b21edfe8d1febd1e29ba959a0ff8e93a751e23bd257fa3553332221bcd74e835d3a43d238e9d43fd0e4d5416ba35531b)
(br 153
(k 7 11 0x3fcf51fe64b34469618e88d11b1d6b9363243fd928d2b5223549b1e2157236acd44751a485616a9215ebfc21daa26d7b1121a2147b7f956c9669846a8d71fe6bb547fbc4d22b54508d1d9ab1d23a11b8aa351d20b5c4e8d556a3a9b549130f6298f256bfc3dc9ca7a6e8708d295fe6ab5c20e2243442aacf1529152b2abc644dd5b116a91564c1d9a6f)
(k 6 8 0x7fcdc7f93ad719a7f93b270a949d364750e52846aa5af1b055334a66489ab34537b8ff1aa4387893a6cff1fe2a4ded72463725)))
(k 7 12 0xdf234eb5c29512439110a752a164219285224dacd19229612232a53254e910d56b85694b09192a7489011ab25156789aaa714b096685ebd46a97acd084c16aa1ed6e42646d74ec3c1ecd26b9364888d2f4c915d3d90f116690d4755219a8ea44a92189d23a913389b2448eaa42af3521f414697a2f622cd1366691d335525392932f7))))))
(br 100
(br 87
(br 76
(k 7 10 0x1377ed7444e4e44dee28a2463af72a248bf66e6524e879ee49c87bde8a5753d474a8c1c516a2fd9b9cc888b0a826d30a430d0e614f453786b1cc928f4328ee4951d44513459b88ea4b5923a92d0e1eff23a4749148450e3a9ec3eb626e3daf68af1)
(k 7 9 0x839464f87353a24448711cc399457899d4e155111293fe425102ed0d12f145a9426c434f6a73092741c999fb431ff5114183883d06de434ffa1d74e2574a1a2c48686a778a340fe418f68d9982ea94938779b9ee8d4594b3fcf10e23ba354e91))
(br 122
(br 72
(k 6 9 0x10f0ff332ba525258794319d461dc7517c837ba641de6624a772de1e23c9290f48ece48e9e679381ff4341ccd4f7ba2c4593f4cc78c9c4ed5678c3ccea7)
(br 69
(k 7 11 0x16e3f50f4c94e6121e7b833653670de55d3cce0ef3343c17d325292af7a18a714a52d234abdc91c9c52c3ca31106729e6693a1e294958e81ce4a750be857e891a66939d495868f73fd0d46ac42dca787847656a1bfc5765699ddc255574f7b8339564ef1)
(k 6 10 0x538a778a340793f8e66f29e2229de295086a54de21eae9cd3221a94a548925286a64ce4944491aa75890f20f331294a895a52f72fa64a778a8c21493a94de929450f7398a2986bb1111d4abc532bb)))
(br 102
(k 7 12 0x519bc8ea4255a2c1ddff2524a2dc5599d163c507242225e2a5282909e2953788b23453916913b8a326e950ee83ccc3b8ce8b4950b3b10a5389b458839433f94f2873741d46339bc39946a70e24a4a2428f126e9394f7bd44d28b4a85b4ff434945b8ce1dcf7a1a2c41cce13477a1a9d231109b28e4a26c7f9e2a545878a2c3c5468d11639a254ebd)
(br 72
(k 7 9 0x3391d5ba2c1ce1e7b899898879cc9ebc487d75fe23a45a6653c3e76771273388eaae663dc6713b39cbc33aad3285062a64a718a4593f49d4e99a4a6726643d15315321e2a309a879cd4e1e4a545d0e3b11)
(br 82
(k 7 11 0xf199c1c9ba0f1120e85083a0d7a99112429113fc0f25719d06bd4caec137789ee3dddf1d1ee93c36220bef70b13be7a674293343c9b2ae7bd3c8795678cec2230fa1bfcee1ff2144429e7994bc57a8b)
(k 7 11 0x23428a992561a28a62a8299286958ec447e929496b22c5118ea14538552b71d0861069bc451db0d1532bd0869118ea2d2a0b15b8857ba2c839bd4669039a657a2660e1dc9925485061448734caf5762870f07711abd87adc5ec9d169b))))))
(br 120
(br 94
(br 76
(k 7 11 0x84c8c4590951adc8ea6a94bfcf510f459760698ca0ea5257093fcf551a0c8c8a32754a4f5fe79087abc939ee49cf78797eb622cbb43c7fa8d060bb28e3aff10f4597651c244a51187861a2abe6e1471d425de65)
(k 7 12 0x9d0d23fc41b353a0d32715d34bfc90a329ab34a1c751a8b11952883921a7a32cd46a9c28e12106f506732c253a1eaa31ea28e13230a39a88b8ebfd1ab11ea2942ec41a46679988ca7a9599e1e1a45f294fe9d15b4ae1e77a6ea38488714353e52a545843d3a731ea43a8c294a2294ffa1a2d4e79))
(br 87
(k 7 10 0xaba1e12329aea34348a72427146b344253ad51120ce891196691a7153871226124ad4f41c29e8683a24dea510f4584e92ad50ce5160ea53792743d0929c0935dab9194ae1e6f46aa44884693b2b2868ca7b1d8789514639a9e652745b66a7fa35aa99)
(br 122
(k 7 12 0x9d0a335a349493a26693a2ca748853cd445a6653ca51acd17643d4625441a7427576519be662dd0f11a43d3a235465d97c954c8bb06795c3c4ec9e120379071112a41c56670724616f438ec3c256ff09a4ad3d563fcbbccc3fe575d41bdc41d5b4189528c9d1619c2364e49e1e8b28d4eb1)
(br 136
(br 102
(k 6 9 0x379a4aeb54379aa95085274dea5091d1450e8b294a8f7354aec3c7f4e9e4418a217d5626f5916e839ef43574348f2255574f458839354e91)
(br 82
(k 6 10 0xba1bc37aa49b4d03ccdeaa4ed0977895bfc95ceeba9d1121ab37112428ef43b682eac49d1a92a0d238952449bc3b9122dd1622d4f4321245cac9b1d16e3dd164fcaec6c83cce7604d37aa64f0d)
(k 7 13 0x954341952b84a74265457f899a6c4aa1e3a489744888da4e46e864aeba9d7f842a648b10aa72ae7b94eab12b0ef4f349432f8952150e255366f0a91dea33784daa49128d32658e8519226d0659b95d95a7612b112206f7fa12694eb142545194e43a163a26c4aa1d521bc379a449d169b15d95c253ad5)))
(br 66
(k 7 12 0x22c4ce2a90db48d90799c346a88d4886adb44d22a82a7429c99acc354b271214e853ca454a64d59ebfc9a89bd3c93a6f41528a505f588ef52ccc5289b9de4aaa5ee51a644894aa7abc7453cc5356da4dc82cad3a06f8da4e46eb282927137a4c6d579aac67a2a4d526ea521e11a43aa43566ea53f947578ec244d51a6a93322c339468dc254a4cd09051b166a8d10119e122ad4ea511d4d61253b56aecd)
(br 59
(k 7 11 0xd52c4a92446a84e91b295891b52a2c528a54ac82c8c2966f1b4e90f1599bc6d1b09026a351648895c24ff4e89122d8a26443e129d6a84e84d46c240e6b79bc75521aa9d24480871405168d6684c8a6abb1d4ae130f029cde122a5331b08dcde12bb266203070fe48cde362dc8dabb3787a2d4b3b)
(k 7 9 0x27484d648493d27652ff1164893ab70ce489095194142516c51fe2349d84b5425445a756e16e8b275aa4246f252254f28b46b3441e662753246d2729eb715d506369391599c1d1626c8946433cae12a5)))))))
(br 85
(br 122
(k 6 8 0xcd2c48892241c839ff4158a2c0e7332c492a32914c866c444cd4f88a447f8999fa73a0ac516f719a132ad13a4ab3622424cd4883999cf72aad7088c25ae53a4492a4650d673b8ff7b85d53a2d630f)
(br 136
(br 102
(k 6 11 0x26f33266953dc2569ba0341428a74ac3c4e9fc3dcfe0a3334aa2c1bd2a14b3345aa41a66643d19538a7c8c7bc651691)
(k 7 11 0x7bd050f34bfcd710d3ca9411687d0c7ba662c543a08ad879cdfe1fd0f24af74d87952a7413a8ea65093287b9551ae89c64e69926e87c255a912664768224a9b96f1d87a12087c74e695026c3e3a8b6b87f1af0f23af74d84766e6bc6c4de9e4cbdc8692a3dd4126ccc4e84d8ec3d4a0f72dcca8cc7522a9))
(br 66
(br 171
(k 6 8 0x48ca9424a0a1250676a529e494a748b349b2828787719dee23a6692152d0516d716230890cce0e1dccd2c5161fc8b2465063a92aa5eeff)
(k 7 10 0x23687a94839ee9b099a45ef1314a878a50918da1e739bc2414a8b998458ff078d8a529e1e0d2b12a4917bbfc2a4670fd405528b8d848aa43b922b17b884d051d09a958eeb12b61ed710799852c1c7f88099d4ad7202589ae4054a48884a94ff378d84f602a51222459a52a9c45b5e1f3b))
(k 7 11 0xa0a1e9523458a4287a747f94a87a443fd6216f0948933669fc7f94a0a58cc1e662dcd787a2c4e89ba3411d46c266f0f398cd1523fd6252c24fe11b43d62ff35ccd24210da0c6e02a5458610f720a46c3dae8487f21e737fac46285053a43d1aff5890152a2c47509468994d8b7a9e459ee4261e8d6b8fd2130152aa69277))))
(br 130
(k 7 11 0x21d0f58a2c5894a48a9c5894f131626a91b3554e1c4910a6329526aac66f0908b1e441d4f589be3687b5c4888b1170f58a266b8549c41951b54a44459375d86f8d854a747387ac612770a92951a1c4a2a124364ea094580aa4deaf093a6caf21e4eb5ce2475621ae2755e41e4e7115e89234294d7a09e54e13428c8b918459472346ac612bd)
(br 135
(br 70
(br 127
(k 7 10 0xe72748d2b2ba2c6b24ce5615e4581dd237339d7603291430ca62d24f54894321349588399363bd24a1abc50d62f5a0c7495c84a1a822c4a907358891549de92354a9579294841a687012c57a0c0d0eb2a0ac5eb25)
(k 7 11 0x1231ae66adc66963590b1ac96f370d79292735e022c4ad19a589194255b59266464ada0a12a50cd424ee5eade6e730399dcbd26ef78e9254ecbd66852cde120a915273a49dc80a3a92a14bd6bc6c48915474a4bd5622c6122444d9eab192866ca46bc6458bdeba0ee539ef1d335091232968258b5e369d1ae5792915f5d42457c9602d5))
(br 60
(br 136
(k 7 9 0xa504d7fc744da1252a743fc95c253ad5087294d78d8ff424d713a44a947f93af5aeaf44a93a274951374a9be664de12052d0cee8c9ea7353b345193a35d674dce62749b1fe275ea529be661cc7fa74a94c89d4ad3735612ad)
(k 7 10 0x908d584bfc5699a6ac04274ff4c8996a89d26e73354264e7015289d132912a484ab43993aa5a49dc6a8a4c7529356462b54323aa919b01355fe0e62b5fe46d3b4106695a73a09ab0152a1413256a7682f511b4c95a4e89d5b8732754a294a742642bd))
(br 106
(k 5 8 0x132d7334575ae29d9b01061113374f63a9084e99b5592bfc2de56334bd2b60309)
(br 78
(k 7 13 0xe6669fe771624cbdc58b5c122669dc6735cca456aa444a58c8af334910737f9eab1928bd294529ae19ce6b184dcc889324457a232715285eb5c1cdfe50d256b9dc185ee554a56bbd5635d0ff3d439c25623d532ad)
(k 7 14 0xb74445696359122579ae66ca44492216e88c75093d53235d09474770b784cec8ec442e9faf5588952459a2c4890f551a657a1bc58c24889095ba655a3d5191613d63a94a223d6335d0ee8c95a7ad0509529cc28733488ad2f4a55787a95a91053a463a2447ea664b43398296bb432bab70d72dd3252af5164dc53d0c8513221562568731957b5d08953b3546ff)))))
(br 140
(br 70
(k 7 10 0x849fc94a1a48471246368b122334913f8c5334a5458a0c1d46691163dcc215b334fc22c89ab652f748bd46689928ccd288f714b8ea2ca309d4591b27546cd38af41eead3e483b5441d5b4130830ab64206f4eb34a520ed53885d29522af)
(k 7 13 0x8b2ec2459a569aa41d414254a690ad5d8ad489331174b2ecf7529ae0614892a5693b074fc15b334893a16ea545bdd9b110612449929e7e3349d2b48b122997bbd42458a1bd0956899c1daa14e712454aaf0a35389d29516424f5296d7242bb0ca4e9aa2133739a8d32bd))
(br 122
(k 5 7 0x669cc7f19a62a2c264a54594426493a2e5291094a44e63f886c1c7fbdc86a53274588abdd46b1)
(k 7 11 0x91122a90a9849fc5894b4552247552f70a526e368488daa5fe8b11b4ce6e23b1b4ce0e1221534f3fc6dae2448395a7f20e8b93848a3ab12b48eaa5ee1258d93ad7136ff1098084eb5d622131b15aff489fc849077fa8c4d8b15299a53d071ddfe8baba14908f7928929cc7f8ea121cc7f6687fa646aa03095184dc7426d2780c2441d0138b345260e1c6a2266024a49ca931d58bfd16bd)))))))))
(br 81
(br 83
(br 100
(br 122
(k 7 14 0x47c8f894a4a6389d2d0f2522bccd8f91d89cfc89ccc162554687ec94ea3048ea2aa1368869d46d1128d40d64449224a9151cc9ba5d1e12a5886d2548d489ae52142589833f1833386812a5e8eb373992f3f4cd0f08d2f6322f6534b2531540887cdd354cde317)
(k 7 13 0x102bd1e24e91d276221e28d03aa5e268123b175ea6c89847c74ff4b9e22746292a26c76223fd429108b2649122408e41a2672a5a2a813684f68a815e8910f689117398c633894a3292906b2465221b46718e8a814e8a1ca525474f114f21a90a2b07409e371033a0672476ba78d6c1152aced5922a9140c651aaf122458449d5821233f22e225089906d4ca248d578990e278a357acd))
(br 120
(br 87
(k 7 9 0x117292427fa1f4326a1f49126a8d11a50a1e81318bd2345ea05171f1194a4de4086f2069617a7d23487a04c62c48d17a8143d173708ed0c58ce47aa323d61f3737887cdd02112a7a0e1f6321ac817ad2e6b17)
(br 122
(k 6 9 0xc126a8ea52bd3ecdc3048896340af4fb1f0bdae8c140ccc9b85884c903195e9834b9a9072066717)
(br 102
(k 5 8 0xa109aa358a2448d2656f1f09162c444e91a608aaccd3511977cf5294c88e9c47d0fb3544542bd)
(k 7 12 0x11128421d0a2449b8f86d1224d88ac4c116e4654f888b744536bd13d2691a47daa2368ba3a474adc6e7a8513736c44468751b67b1f588a7cd48fac5116293723699a6a23e8da1ca74f0795b89bcd63614e3f3d088a6aef8da2e8fa6c9c9394dd335b84d90f579ac657b091295891d508b131622304515626291d60d2e3e41d373bc4bc6c3987da7a0e4dd2c9ec3d7aff))))
(br 135
(k 7 12 0x5ea6c6a97b092bc5eb344dd02f523a2359a334bd4463611ac52f450b353a1214067acd6a9091199b84f25e3ef5409ff6516257813d32c513d3d5194c902bd1fe84a3a1b4754d95a45deab141858c4420562f51524c902bd4b88e9fe7ab14849fe7aaf4f273182355111ea8111da1bfd6289)
(br 130
(k 6 10 0xb706095b359fc4c369022c4a95bc248e873204d584a145b8b18493f30626a114511e409f66a8e8a12dc8b81cca73d8f89b21c738ca268184af49a8b13788fa1283226f928502af)
(br 140
(k 7 12 0x4243066a2356ecd19b112123e582a1022b2946a458a23a750ad9a92e8160bd42767cab502508cd3548146abc9093952cf5334e211e71305063052e23cd55081c53a6aa34849eaa15b94f01f532831e67e779ce22234a28ef2a8fb13296418abcd52f090e69c8831e69645d3f4bbd502bd)
(k 6 10 0xff3d4d52026a9eab10839f626848974fdfe27eff669177aaf4479fe7c8ff5eb043fc8d668ff589aa0ab390d68545502af))))))
(br 77
(br 139
(br 100
(k 7 11 0x7ca74409394e93d494e6fd11a52c3414aaaa762a86bc44e6aea585e9c4958d90f7e9615643892b398293b29eaf2f4a5c7de31d081285823c4789c525578328eaf11e2714957acd14b8f9422348120c2051a4e9bd5e205295ec4c43e4a52c97478999cccd4549707eac5134b9486697b292871d78894c5489cfc0eb074192a89cce1af5)
(br 120
(br 94
(k 7 10 0x9dc8423e13411016688f84ce47aca4aa85f998aa9a45559a84a06723d51d94adc1a4752fa0215c991052b9a44a49cced092ba05060ea812869c9a52ea507540484bbc465325fa592905738902204eaa5418a7c245890221440994409b47d1d6b660d8d2f35)
(k 7 10 0x8e9825ba848ea12476971f0a5588810d2a5608a111d3c94a695bcec9aa520accae2aa56092922a868b72963a94a6a5f58bd44c89d1f495a5282a34953789d2548d11b3923ea7ca56e1327d29682a366a3042d9354a69687b3502af))
(k 7 11 0x57477a2739266cd23e7a8c5304cd579bc7a95e2057b4b16e408c12a4cd3785ea74d5a5a846291d2947aa058209f4b10339182409cd7a8323a848d5508c17a8a1226815ea5c163098f9094748eb04b75089d43420d62d557840ce5351062054258c251d5ec143353a33452c7636224849157a91c8a99a9d4a6570f)))
(br 131
(br 153
(k 6 10 0x11b4ac4e9fa86a2a4559a6f142234c957889a84c920d7a22c45a0e23190a58a87ac54952428a8f28340a36334bd77bc5051425e8a12f4a2c459a1f5eb23)
(k 7 10 0x11546d2b46446d153be6a95bc4476722f4306731d82852b04c50fa46abc7b8711a42d9067d9caf5e28b26a2bc829059c8f19a98c9aa46ef3e8143398ec1417b21a58b127a9caf636f117a5094b9ac8d174f11b9d877ce63a0b15296e37c760a46d2b2962c6366f6490d3dc2728ba5c7c869ff1b485e2202a11422c4c535845a863677c747e862a2e7278bd64741))
(br 123
(k 7 11 0x1de7d2227a87d5ec94495130fb1d5e8b17aa344ae4a3be3a14592cadea095d157b2589a848e8c58881f52f135e84697a8acad5e27e45d0ca0a2a5d9254bcadeb1905ea14a94584ebd42a4bd92bfe570f04accc628a13d5625e9214a55f4345840ac4c1214a10a560845a0d62f51163e932af12948ce2bd95888ac43eaf5def1)
(br 91
(br 119
(k 5 6 0x33466c04d5232355e311212609aaa1123266f14c94541466c8cfa414a13c612bd)
(k 7 11 0xf1125abc8c90a464ca4a17b2345c3c8287ac6490c3d234ccfc4c939434978ca0a5046ac264648dfe59484a5c7ac544e911212f52130140b361f2b29622de29192e41437a54424cd91c067f4f0408814aa03413e9018481f68284a5c4067e3554584c8c204994259b0f959193247a9fe3ed2c94a3264b342be9648e1e80bc5171f))
(br 75
(k 7 11 0xf560963432a47aa5428b1f66c04888cd50bbc8d8b12f5191437fb26ae10140af61e1ab4b43cc916311089ac4daa118258bd4df2514a5091f2358a4747f92a8d0f1349eaa50f17aa0582141919e2690ca7f9e2a922692a82a114f808ff928cd7793989a057a7d14a5688d628ad2346d588154ea81081a7a3e47de223e95bc523abc049287558b54328f13a878c05131e2ef3eaa57b09)
(k 7 10 0x80af42a57a234bd60a847a8f9388bd4442f502f589a3e106bd77c648f850af4b13045ec26af052029591b0fa80d5e3e304bd77bc4669e2549092829fb3602304ad0cd3c57a45525609f47faa41e309abc06570f))))))
(br 71
(br 122
(br 139
(k 6 8 0x17cc12f42066653e82ab0a512e81608a52057b190a526a81608834dd6208340ccc41cd499cdd7af123e95a6e097a0caec626f3f0d25e9574ba79332329acfc1ac8122d2e26c9)
(k 7 13 0x9bac448c817ba6ec126ec90a5608a16483a98d625052540889cdd070a0c7582275622055a62caede11599c1c64c4c2c4c191852b06324cde32b339bc2c66e14b78c7ccf090c117b6f9b8bd16262aacf1838649e2b12f5ee8b078aad8a102970834dd02f15e87524a316832b29e898693e4a52066e4dd2ba0aac25cea5e8975288aa0c89a5d031914a5e93540bc5827d))
(br 132
(k 7 11 0x40ab443aa488b144167e4392e21c95c5eae2ae87508f113a56cde2228415287ab8a99ba2f05272a091a272a0d5e3a9ebc4528a52355240a5e3eb120a78a46465239f9051ff2326695a46f120a21495aa64678a1eae29481103193c62e29644e7e7329454875409f52e2467f9028d08b4088158c1445e66abbc4a114f5294b7f8e689a5e6ebd)
(br 127
(k 7 12 0x1073dc839df570d59093755e3a86a845494278993112522a63a4754288831d5e0e8f93d142ad2af0777821d4288cfca4bde57410f79182867a2f4a757256f79b86725d932523e49446d254bc057a0d2c50a962c455647c5498b11256a5af5e27d10a508f7789824dcf76493710183d2c3de6ec910152e0e253377bbc57a8b)
(k 7 10 0x50b0422e8555b2445ac4508c51e288af4c13e8509e282ac41d542c137a1c5044fd4b8fc5c78869215928b5888b20a4bc5d82414304fa9716353e2e1d44bca4faf10e245b257aa513741e0a508a1464c9888873de4a1358294b64c7c64af62e12e82c7c548ab62c449291741cf7102978c88182af4fb13))))
(br 65
(br 86
(k 7 11 0x20e7bc4cff142878818cbd43fd42ef0ff589424a828576ff2bc9fa56f51decd40d0429632828ff5e847408bd77852bfca117ac110e19a479b8bb83a06827d26e4654a0fa9aa1aa10bd9cc145ea7719899294549bc3c9ad04072a56094b40c65eb1710f0d58fc14a1588d544446ac4a15e84163e9bac53e256334bb8f91977a1c8ac5c4393b2bc8e2bcdd0309)
(br 98
(br 122
(k 7 11 0x3fc9d1567fc4464a447f846abd56b13047ba2ef11337ba2f1310e2729fd0509574f15b87fa644c8ea7d4b9193c62f1f1322448b13a5e99a99b793f097278712c53e9915d9d95e8ba1811a7327682713c491304fa52d15182589935d25c43e7657bc62f37)
(k 7 13 0x266f116e6490978c7c3fe528b8912c63a444bd77909324a2a6af18f9942f4fa4a51d4248ea475910a5797a7d45cca43c7fb24f18f8ab3c4bd77cf411684a2f379d925425178fa2245c8b57a2466a12898bd7f8cd4248895e5ebfe1e3fc1bc8b7babd922227d0c134a22cd16264912af559453fc88b348897b0978cac306262bd1111ac16691323a2447d89abdee222cd425e319))
(br 80
(br 137
(k 6 15 0x1199faf47f919778f5465ef2508ea1a82a223ecad190bd2c502f59b8c97b9374145e93e0e0875ec65df3326e5884ba05375ec246097a21a4eabc86bd59317)
(br 87
(k 6 11 0x4e88d2748b2b1168b91222e324248b45e3e102aba1c43cdcb723a84c5c475626a992f795866ccc7d11a589028b1928ec5e0e4d0b73ea12425178f833502f51ea7d19b090817ac5e6f3f)
(k 7 12 0x2dcc10ef9f9823c57a8711a4e8872748890243bc57b0917617d17558750dac96088d275621e50920e9bce49d2a645933426564742fcd62ef15ebd43258223e5dd3b21e6e77a0e4d13a6a8879bcfd7a41cef13383ced76cd20e6684e54b3eb556e256778979ba0ecd5d887589212570913792a1339087c9509959ea83c8d7aff)))
(k 7 11 0x23a991e2409f4464f19dadcaf10746477bc5324dd0757892c7c48d17113d47a8de495291eb413ea04909e241d2b889ea995bb343fe1a4ec44dee83c463a435ea41d9a23a41d9a995d8ff20e4ad078893f8fb347889fb350248bd56ec90839f48b45d4a504c96688d0738c895945e2a5232839193ea055e3c425e1a23b4178a94504de504fa811334562e1349bcfcde45b25eac1))))
(br 119
(br 80
(k 7 9 0x5886a9e27d5ea1c0d6bd3e8bd2dcbe2c4bd43c241bc99438c11aabd3ec4ca5a46439234cc6096341838992965d9f56e20ec107d8387d4baf427f3748d4b3eadcd6ff0f19a8995d937204464fb3526a4cc8d7acd)
(k 7 10 0xcd3fd82232465e2cd5bc7c4b81bd56a51e2ff5bc44414fa2f62e2adfe669575050508182c7d112f612ad08ecfe3e202ff4757a0bda799432c4ccd1015ebfd2e4244bbfc27f4127532848a944c958519bc24fb115593317a889f44a63ecd1628884d4f27d5ec25e2c5))
(br 131
(br 53
(br 139
(k 6 8 0x559e2cd08ececf555b243d556ad192334f5112af558f578b14455ea4d421556c96684566e8126f0d19aab13566bc55ea1)
(k 7 11 0x3d455902a114223511628f15e8a12acf15798c4458a5ea7c528d2578a5414af6086515ef16281a5e27a93748d9abd15eb1508bd19a57c6457c146097a62bc6ba8b088bc59a6491913eab3258a1e2bd17a89b3542990c13e8ab4ddea192855787d56855a1464885559e2f50ab42abd8a182629f4629a43c4c98f8d2a508eaad9247582f5142315e255abd2b41))
(br 41
(k 7 10 0x44aac8c99278d743c5017f8f166c6c999e2648a0c8e3e3c4c911155837ccd923251178b34d23350a3c4c12728a8a0c3666c97aa5482a365751b9b85e9f6264e4f11825dd043e9372accc90a3a4aa031b7f8f11933917a2c4bd40cdc609769522e4de67137a8898ce8111a23592c1102afa464cd1b9baf44caed9aa1)
(br 86
(k 5 8 0xab294416563fcaf3d52ba09051ea8d8b9bc0c733888633e4bd50923227191534146a0a7d)
(k 7 11 0x4cd4132440556788713c49164d742adfe64c6c919112bd1b5589946de24ad17265922be0a951922463a2ad373c5ea668c989846b04b13343192a429534111d579ea8988d3259b1737889aeccd15618d13468ab7cb0478af4fa2ac66866bc57b5d19b1b4c888aac7ca0a3fd1ac10ab8e9fe7aac4a58f79ba227f90591af516a1))))
(br 137
(br 53
(k 7 11 0x2122f4fb3f09964a0b1f1825e98a222a92f52e3149f0cd62857324b119abd50cfd322c44b85740af44067e52d2ead1625ea22c584cdc6295e2c5ea17b094e54231450af6328285e956214cd57a842155e2534b7ab15931705ec75424c92591852902f51ea88b1462942bd8c8a1314bd17a55c5d92f7)
(k 6 9 0x2962aca14c88ca848cab6121ea88aad0520a2b5ea7f88788a8667371357a8f5569423d49aa863217b394d60a12a44d2d93170ad5ea4626613335aecdd235089cc5d92f7))
(k 7 14 0x11725cc90f53fe4629464b34ff2bc789923ebd66e256ff19252bd52ec10a920445902f11a54a57887a34c93c59a11acd22ef127e45a2ec97aadc325ea6694b19c928fa977f86a9e3170405439ca2d4b7fcdc354f13fcfa975e9621169f8204fb3f23cdc2059a64c5d5e43c3c55f1715f3f5ba843fd2e2048d4dc973e82848d809aa355012bcdc80a5e122bd194162ead))))))))
(br 93
(br 65
(br 153
(br 80
(br 107
(k 4 5 0x7fc8c5160e2049d77c647788f575eb37)
(br 131
(k 7 11 0x143a289d2b6b29b0c94ea1a45abc2f4565519bab6228a8b115153563113261af513d204da3047f99d7a8688ca4278af532a50ab15d4a408ab2f49ab24c21fc308691844a574cb3448e8a2acf19a8ab3c6ba15f454ec77c4e324dcf18a92744e0a136a515b1124f052725867aa4b261a7d)
(k 7 12 0x10d3c4b71fe11e4711e4ea1b0593cac9788f4164f1310d47478b34ffab89da949b121476c2ff5bbbc848992f4a520511669117a85ba944e91e2bbd64e15a7d1922cb51536222b6b2f5898649ec36902b757888a1a8e944435115b8a67d222ad0a25051156bd5ff37)))
(br 86
(k 6 9 0x44c3fe83072267f8ff888777acdcab8a515128c466e2dc3054a5baf5de0409855f45223134ee0f1922609c8c3455ba04c1578bd08558d261305)
(br 107
(k 6 9 0x13a21483c44f54cb347a9073d6464748e8757aa7682b1088b3477af5322f45ea053a2642f5026090d88a2cf50d25ebbd4b19)
(br 77
(k 6 9 0x50c870185e3433b8cd77d5c82c9c82a561dc8c8fabd77adc13b11669116a860d157a1f4444faff0cd308f52bcfb0d648bd434d58288ccec7f8a51029d66c4446511669febd0c98abd5e307)
(k 7 11 0x4247d5ea648390a5e9eab117a41dea9d1fe3c54a5787acdc1e6230716e41e231920e4dca2c1e227abc59a11583bc45288b82abd8210226eab2dd164cb343b932a50b741c673490a49caecdc86c1dea7d6488e9a44ca1c3ba94838b71860aaf26e839922bb370b6d061b0778bd56295)))))
(br 132
(br 126
(k 4 5 0x47cab0bd409274dca2c7d6305)
(k 7 12 0xb105ecfd6e9b1233c4ffb396e1f66ea109b274a1a5b5c0ba9b2842be6e4392f6ba75622dd4a2843bac457a76815684f23e97a5cb38ef5b848d3ab12ce97af5ae14a50945139bd2c20b13b388f9b8b1284a507d4d942bd246ad5bcfcb7451e29f8b77fa4e12f3f49e2627e97a5dde6b86a99a2e6b75ea64a5112295624cab423d27b98bd2b4f591a866e7f1ae8c85ebfd1335e4721))
(br 146
(k 7 12 0x1029d1ae991fe438b74d9aeb119a3dd571eef51faaf35d6260aac24299669824857b190d73a87f254854346b9344f4f56b937579369d15e6b9fe6d5887f8f788aac559217fa64a69394866a816686ba4f3716f91bfd7aa10faa589bce4fe3bd1f4de8a1377a9fe137a9bfc19d42cd77ce6ae1247cd14959fe4e2bc0ce9d2f68a34bfc958a1d5ddecd9091f44cf50a1a5cb78fa6dfac9)
(br 160
(br 76
(k 7 11 0x97bdc8e9eb3f1fe9da4e3fd278fa0e335df5703b9ba0e4dd1f17b2b408ff20e9b27d1495a0e9f8c90f52b66e83c8e4e7f14a2869b14583b5d7a47c5ba4f2b35c2dcd7a1bbd9a1dea533491bfd5b210f555883a6d92fd)
(br 62
(br 126
(k 2 2 0xc1136c9)
(br 63
(k 5 9 0x2b43a841e46c97f9074fd56a103790b3735d079c9379f93719239c1e4ea5)
(k 7 10 0x294f515a691538f84aade569ba0eaf1024dcd7b59612056e15f2b97a0ea1081509822bd5a26cef2b54a1fe4edee5bcdd071364651d50bbd93571364e8bd2055a2dd0720e4068aad16791b5d4a0c6a510764a7464bfc9fa4e4068ab4919257019ca05425b1364e860a6d4a1447ac650556880a9464bfc9d1ee9d9fea293993a05426d)))
(br 69
(k 7 11 0x24e814daf464a545e8cd40893a6d929d20e3489d0e63f4d2957a8695787ea747e9d4475e26d4dac435c9b4e8bd3f8691437b9bc5799a81368c92f4cd90a84248c1428c16b83fc733c4da3d5fa2dc3499c92b110d3f5ea57b052a35d3741d271026d27a8e8f78692477c8542a5)
(k 7 12 0x6b86d4dac44dab4409ae35d570dab71ef434da9450d36334b1568812c5ae9d0815693a1350d0aacd23291a4ead1029d23a91a4e3d5ae85ab93f49cfe15b2b35cef1ef439083d63e778ef571de4d95e7aadc1eb3957cdc579434dbdca9a569bc9c9393f9ba467bbfcdaa1))))
(br 76
(k 7 11 0x15727eff22a9fbd49b84d93e0f45040cdd4264c9c7884de5286c8dfe6b883a6ea11354f60ec9939fc648a517af10bd83c8dfe24e7fcac78a331f1423c4a14095b073bd9b2110749d92fd24e20626334a2c4e3249d535a495d15924ed4b4fc9d8ffb9d5c668a13349e233375ed15e224e29626a11433bd078890d50b2426f139fc649daae23a41e22cd27ef5a1bc4fe325fb5d)
(k 7 11 0x304a50f55894aa109b589826b8a593c151912a2854a4e8672dc4ed42f749cfac90c90f52e85d34ac52a1929b1f53a3051115ef10fa86a854b4525e9b8af26e86162952845090d60ac6a58a89b4ecd758c8ed0e721425ec14c9939fc12a4a54ac123ab18288fa6d92fd))))))
(br 137
(br 100
(k 6 10 0x66a7c4f92ea126c399368f11e4349cc76d23dd2f0bd1dd2e40a3e8a27c9b7e9f47e877d1466937213f52e27c9b09f7ea3e4f250668faab3b8204fa774a9073d47320a4e9f51e49c1cc77a5c1d3733)
(br 130
(k 6 10 0x2c52a4dabcbd10d4d8ab4d4ac9599c936813e89b1bd4aa10772bcbd548a52b44792ebd408a497a8f26ca4ab5621027b1ae8f15e3ea464094b2f08156951515495e9fc535599bccd4309)
(br 80
(br 145
(k 5 8 0x435453b99d0728a41e42991ae23c4ad1f457bc942ae5e2b44caf51f09)
(k 7 11 0xef0714c3d51e41c8f23a8a9feba990889027b23e8a1355ea3d2f3fc24a6ab21dc7b1fe8f8e8204a67f0be239ec7a9dc6b83bab5ea8f88ccc5e89ad16225293503bcd60f454084d51e6d1fc4ac30cd5ef450cd9ac85321112f5de9735ca2bde4a26abd848f92f4812944e91e55c1c4e9560815697b354451ed703daca2b51ef588907accde6719))
(k 7 11 0x17a8f1625e99a9917a6086558c94978b12f51f090c1295ea132ad88840c24409f44451e995ec6427e0e514a6304a94787aa23453f532077a29faad1ea88a3e122548f1dc3bab4af07758bd41dd2a4795b119984a95a77132848a93ea3c92877569ae73918992668923c408cd9093f4ce2295077999ea27f451af3388ab632ab))))
(br 145
(br 77
(br 80
(k 7 12 0x459a47505b9af1f4ad07388bd1b436d64a916e839f6921fe8dd045ec246ba66022dc5ea3e4a291ae5252517b01ab880b5e3635c92bde861163ed25018398ca19071f4478f745a64a2c24e241cf749c992369391b6b94fa29f46bc26921323e98283c9d0935e025148db5c6b8cd35d2ba2bde4a43)
(br 100
(k 6 9 0x17aa1a6449cb74583fc1c7a97ab74c9072dcfa711274594520e7f4c92741ca2982b73ed249396e1e2f54c8851a4789dcfa951fa1fa99addff25)
(k 7 11 0x2c69309242255fa2422f5fa8b808a52c4588c13ea54295825e963491625ec06821634917b018484eb54c1102bd13a5e8773d43aa3e8232ac64a972ae7b855ca292a997abde864443b8815b83ec052ebda789705ed04fa4cd5c4593f4c94584ade3e13280af44ce222657acd3d60ef1)))
(br 107
(k 7 11 0xfa4a95a23e5611e50509163259596c849332121884ab4c69711b0fa37a12ff319490bd30c941dc244e8867d2652e0ec37cac56a3a4ae4a2b4bd8486d4c90d1ea1081508954b87a8ec4a95754cad1e06f1f50aa125c998fa95318888fa4ca54e6ab)
(br 71
(k 7 11 0x1052225097a21d5a5163f0917a25e3eff0a12a92e2855af518215a5ea4e3c50f37848788789f5095e9423b7f8379322b4fa3b1428b04cab4fa437a9091fe2f4b17aa12f1324e77320a1523c57a56a1e124252522c649425895b4f0c92c4ad2f90e437a8b11527d1ee8b1ef2517b090fa8f97a4fc56963457a90dff2b)
(k 6 9 0x7abc44f932c919a7aaacad1639593e50d16a10f1a78589e34f4590e1e34f5084bac425e9ea1266a09624dd42ad7a94f2b61277))))
(br 153
(br 41
(br 85
(k 6 10 0x7acdc7a83ecddfe8f2ae2c5ea3349bbfd42162ff0c98abd4459ea508ee2c92142b352b070a1928ad2caa115b49a089922cad1ea22e228915a549628f08b7aa866ed7)
(k 7 11 0x23c4aa949b0b17a8ee4dc5ebfcf5478ef41d36f120e77858bd4669ea779b8bd2c419cd2444fa9d3d51e07d7acac8897a2f5deb741d36c90ff4790524ab74d8a514a66a560e09d7cc95ae1fe2b32b7a8accac81669fc6694a334a5939fe8b19aa79dc8f173959ea1febd29481458f547b5e6ea1))
(br 57
(k 6 9 0x26e8f0ad84bbc9b0cd3d60e4445b9099baf4f547877adc7a8f5444f22227d2dc1d36f111e2225ec9c3883eaf5deb70f53be97074db24294ee3d45299a2c5ea774a840a74992b49ba2488a55aeab)
(k 7 12 0x50cdc558c905f889fe1f5ea22d5eab4a866d0c14a7f9b9567d0f53e9dd430709b916a53344860eff50bbc0ad88cdd12117414a89510255c64214fe2f5173750b5c50d4f19aefaba4e6b838c645099222a7d78d2e0e9b)))
(br 161
(br 107
(k 6 10 0x634942751b13a2f502f79285ea2c929b4319fe6ea117a2544aa95820bd9b9fd421fc37bf683050a1224a6378a928516205112849953d25a280e6992955b419083e8ef412b5faab)
(br 77
(k 6 9 0x2423c8bd2949923bc4909ee4948ea1039a660ec913f27e735b83ba42a4bc5ee6f03c4b1324e31f458c9928fd10178d3c909ef41494a697)
(k 7 11 0xab1e2648ab45a9478855a2c7d64bd45588b78855a2c7d64b342ac97a0ab49089bbd47bb364a3e93b26e92bd4809ee53de29bb34a6a109955823bc446cfe19a9f4cb244ed16399110c7574859a2832b7a88b1fa909cd5eab4a8559fc48696125568b0fe4ee6e559ea2ad376694d430712e55a3e28a90aae76243415687d22d42116a50a6242479d8978fb244852564a859aef)))
(k 7 10 0x285fe97084ab52e2b47aa249ba555622c929b4a0c8542d702f6374f236496aeef0f1809ab1f4b84aa031f0fd3eb264e1018d90193c15ae9b077c24b60f7a78f7a5a3c47e8a356422dc90c1cb69b7884d89f4a89b254fb0712548536ef648a784a95b1197b5d56137849928f0589bd3a4dd56d72026b840c7de20811f55e5e83eaf5deb764a6ea673))))))
(br 85
(br 87
(br 137
(k 7 12 0x10701f59a5b19b4550a649f9fb174247a83ba84f629b154460f3307d999454ce229084d6668d0ba4094a7d6083051a4c8990c28d50cd4a51322849999c459b1922e848de9a8205354dc5d83050cd50939245453ea4a1dc3bbdc19aa11f4c63bc1e66272fd4844ce0e9b1221de6690a862ec9)
(br 65
(br 107
(k 6 9 0x22f3931a5245d224950928717878614a49ad5666b107a9265e4ce6e19c9d2961e1ab352051129542cd)
(br 131
(k 6 8 0xc1060a2eae0c71d29521a5d047aa3a24521a5c5c3d50a8a88aac44eb26aa22e42b25fa10aa1528648c950d546488b8ca959b33)
(k 7 11 0x27eb70c97e8c93f5058e8812c42e90ac97ac5c5cd6392a12999333389999c8790fb18b132666778b8999ec4968a08e611f6c72f7b85292a1fd33509231512a3151a6118a529414ab356f2b0fd426ae4951721e7ea2e863f44e831a148d509ee6624b434cc8e124fd14258d4c3f50a55ea7412b22065e6ac947e8453dccdee304668cd30922952724ce2a30a856f37)))
(br 107
(k 7 9 0x2147d1ea83a543e9428b26c11a7d54890a668143d2a3dd3313346c647bc3d42495174242ec3cb1a1f4311a1dd0b335898c234a0bf5521113eaa4992224844d9eb0f40a559a095a0ccc99aa6494acc7511a1c3d6273)
(k 7 10 0x2748d0469ec8599a84950914869617ea62348b6289ca434b1398ea5690d4d2a22c7ea42953984e9120c6814697c19a632fa843185899a6345881444e6204b119a5898cee9599c1c838a2892c5d0190a05073990711d3d696406c71710f9290f5ba0e09966c84fd43e2e73a194314f4ae4a4aadc7e89131955416921ccfd102588c2634ac1e669b))))
(br 122
(br 135
(k 7 11 0x575173b3fca19112c4816296e73116274cd9990991848ac4c512252b045bb3462a2d072b0e612a9791a661627318258a5e4a1062dc5c8aa4af72dc496469795a6c162739280fa915b9cd339ba9c244e6132731f288a459a5344d22aad123a6a34456aa9d1412650991a5d62d7)
(br 123
(k 7 13 0x23cd712a4d9ae730215399bbfd1e2560e162954d89d6b84d8916bac4204fa4db064b23095789fe12a53838326567890c589926094c4590a282853c656ff478f141d366bccc458911fd334d9337f862a2c7319a574b14588b3ebfe6e26c91a6673838916ba0c4ce2215a7326c972664ca2e91589171fe2e8974087f19c8f529f58228a489f51711e23d221cca166ccd9313)
(k 7 12 0x8b9af431af2326e8bc4c45d07a08418eead23e6e26c837888f26d9211f370c9192633ec1c19b19899153c50717608c50ff9ba0c7f94f3fe6e8f05f3f52a3fd1e17cff10d52a85820f18897d8b070f140806e63b9a94a0a328160891026a0682789cd620cd29d3d92a735d1733)))
(br 136
(br 102
(k 7 11 0x4fd36539cc3f877399ee45a0c6b93f4dc8c15a739b9ae959ee0834c9dcfe1dc7fa0c295065052ad714a48a9d173312e276669284bcac4b9ee9ba09162670712f1312e839ee9b5490f4a44182b4e6839b839cdca2c654f3f1457bc4d32c51ee25e5649499bde26838879dcf7267075090f2dc44cfa92a5d074d8531cc0953b9ce870f24a122631de8689a5c50e36095284a74f99a2d4ec9)
(br 100
(k 7 11 0x29eba9d1170d12b20e29d1733ae8a720c41ebb3325295839c3e4b434e88b25e1aff2664e90d13b210faf74bc4c21ea73994a4945bccca74d90f226f746c7bbbcfa11e4dccc4da6441cf7318f74f9f4a748853bfc4a83bd0d4e73091a54fa50d4e9285bc8dde9b24b134b850c29d4b4f8dbbc43e8620c9ba3ca799bfd171d)
(br 98
(k 6 9 0xf74cc13f4bd134bbbce70923a3e8f10ee690a7879cd3a13a56a9c77125a2a42ef1de43e86899f52eff10f3dd0241cf75490944d2e9b)
(k 7 11 0x6ba2ca1027a863a9114e4953325d369d091a66a54a9090fb334787d073a0a324d08b1ccfb0f6baa4398774ae668490f3dc779cd22265094bab42b4951dc99a2c89a5c89a0e5688b539cdfe55d0721a8ebdcaba0e49489ccdee9d1e250d23a094387a5d3629d090ad378ad4c8978499426d3a29d2b8ebc52243c43eaaad125244a0ccdee265334761ea91254264610d3ac6e824251d246ad87a5daeb1))))
(br 80
(br 123
(k 6 9 0x6f106b732422e76a5052b04b78ea6c4ad064ee0e4db3430453479362571d11e4dc96462e71d0cd99cad2541bfc4cd2392b5c6b9360ea918757fc74f9295821f43ea7499b34474cd99a459313)
(k 7 12 0x4ad6f09294cd26e18e0e19b3741d06ff22e83a6c41d053fca560c4c5292266831c1dfe6b8839dec942460a94ff26cff1b0ef64a120be9dc1ca73254a05f52c1d9a29dfe6b88ba0a83a94cd1434dd4e2c60eff35e668b14a669fe424cd0ee5bbfe56244a5334339160c68b44bfd4e324772dd362469d11aa92c5af0f))
(br 66
(br 157
(k 7 10 0x1faa720e3f54e1fa9534bfc3bd5a4194e911337ba1ed72824cc778f13fa1f171e24ce82f74d8242738da674123b0f53b043f53709fbfe82a739899b3516256ff12599b35137b8811373b894a427353bfe1ec5125348fa495222463a44d07668789f58a2670721e3bc833fc5d36c9)
(br 164
(k 7 12 0x2474f1166094ea510f539cc21e6124a83a459260a6c538a73989914e7326d8b092b24264652992484fd246969989148c3eb25ef131522a4994d880a64fa3490729c4a9166915a2a51e53a4562266ad28245a4a3de260a72b14a6322e668f12e7ba1e3dca1c3e4a99a6c90a3a77916a76084a9a4a512a910913063a25e4a7d1254ba6d92ff056a4636245ee48d41998834acad1dc5698e1ed7)
(k 7 12 0xa72464794f4f14ec111ec909bd3ca760a9462c24324f1137629214752b07266a7a7b34a08a76092543c77a4a9764a12254a741cf766a6c7b91622e66255331624aa2e0e0ef254d92918b1d283257790719c4888b3ebdd06ff14e9292e4cd2521a20e3b417b88498e1ed7)))
(br 157
(br 52
(k 7 11 0x39ab426c4d9ce8278b148387377a262667f4db247f9254a90f6b90f0def72267f4dac41069956839a343dd06992758a43c504f2f7226839cd2acd2121bc56a04ffaa87ba6de20e69b0f17ba0d6e474cd26d929109f46941568a5267072dc1dea5a093378bdd36c119a20cef648869faff58841adc99b358a4cdae8b)
(k 7 10 0x1af3306743dae52a0d1307fa6492a058a3fca526d9224aff425627309544d361cd6e1024c9cd8aa909b9cd8a05d4a91ab12863eb25fe6b8c952a2c1ce1e1ae8b1fc831ce6646d3322c8311a4853249537505027362887a6c338e645a5592cd))
(k 7 10 0xe69d10f6baa43de8219c8b25c9b080cdd3273848f71cd213c450e1e7c901286734ca5c4caa5fec50fa485134748b4a94344c3be4278a2d4a1372107d948a726e829087d485e2ff1fa99892a5e43134eb24898ad22c56a744752a4685d2b53a737f9092264a9844ce1a84a3aa9091bdd0f9291399a129d4d88d099d05ee286732132387a74426461d6822132387a5daeb1)))))))
(br 87
(br 137
(k 7 11 0x972664ce864cd4b3dc5c5ea524e8afccc94a8b4b3dbdc3790628a6acd6962229d356670704ccf73f539330811be863dce5358b8812c49ca6aa2af45152e539ee4e27414f4593a6681266d583c1447c5c6873f539290fb452b21fa973e87d539ee4e4e529266829fb438b899bfc49d3382a760ec9)
(br 65
(br 131
(k 7 11 0x11716d564f58bccc539ee938f13dc40a0a4164f5345836ce4245e2a2cd5211591f6828b890cf5354e54f53a593949c95a4e33642f113953b26c63349d3fd0d19a2f68b1921a49e8b059998c4d5394ee2e234852c49da088fa3b574cca9c9e0afd)
(br 91
(k 7 12 0x2a9af17256a1836d06a623b2b9988fa4b530f73fe672b3090f21e99cacfa202d71eb1932447686f18b8789a43e99a5ea041cd393c4b9a86199bc921fa34254b13b9ae8f975172923efd0f520b33a187d23a9dc5c78c263f3f)
(br 61
(k 6 9 0x12735c0fa972a6a78f8a9ca5ae24af7252d727ea72526a91d78c5e874b1ae2743dcc2813264a2746ba044d5af05242488faf18b8c928af153d8c4665650dee3fd4f33)
(k 7 10 0x2032755c4b823278bd653578bcac8b83787d335035387b5c35e1e2c5ee434d53c62e4ccf712178c5e5222ec97e8613347ac5c1c51a43d02414baa79f88b10532519192cd9fa9cd71aa7890524248bc4fd2f905242f14654e2f4d56bc5c7f43))))
(br 57
(br 100
(k 6 8 0x49c3ecfd1722e515212c6fd4cd6f4f0b799890a9e7e2dc31a7ea7879333f4485e30f8bd0c93a4218ca79988bc843ecce9707)
(k 7 10 0x21281305211ae83ccc3dd21a1a5c47cf65b82a63e7b2dea6496861ae7b1aeb72a67fd0d1b0f24e6b8d7a18970a2d0d2ea729693a1ed73d933296999be0e15a813041b5024a51ab15bc148ba4e14e4852f1f3d8b184ec869e8121e90a344057a2359a995b94b0b6334d590d8e0e1bc7f18a5e8970de4686f409334b66c8411a4cb3453932bd90c3e86f1))
(br 49
(br 131
(k 6 9 0x8d267050fa408e2c920a7b88ec6527a9838b24a2c16666f272354f19a866bc478b26422729ac1493a729aa42f10713e94ec9a987fb26674b)
(k 7 11 0x49d1713f8ba4f4f1e2a712987b5c46484c14f195d5c4169e2350f6bccc7894b3c485649fe20a789926f8b9056b91752c459ae1c54f5708153cfd2e13a78c5cd787d0c43cfa1e23de334b0d729cba7bc3d1a088c3e86f735d421f443d1a1853aa764887c946bc248f8515e363a1a9d2e7b))
(k 5 9 0x1272dd071ee53d6e83c64a1c3c8393528638a4a8121a495026aadeaa45cb79fa842dd17a1a0ec9)))))
(br 75
(br 94
(br 137
(k 6 8 0x4fd2720a9fc248499245c8ba133f49e0afd11764a33212863250547829bdd193264a2333f8491927e93c154f45)
(br 145
(k 7 11 0x1273f43f64f011277891b778a1a373d0f1abcd6027d1ea7e90f49d0649e023c41a5e2830b7a28cd47636ef1ae93c04fb411e23094223d62355572dd0623f3f16e3c4d74aeaf352368fbf60309212a2812930d5daeff15fa2bbe3611e7d0fa174fe284b13694c4787794ebf457b9097e88522246c8b5897420552532de1f25)
(br 161
(k 6 9 0x1297a8738ed0487895a430f458949e2f58ba0c2062e8790f6b9ff01029d15ee64901222d74742dd114ebd4318e63e8a645bfe1f2520a788f1908c97e8a548466a3a7fc961ea7)
(br 65
(k 7 12 0x1451fe84a8b2b27a22c7da287f514fd6483d96f5b2735778c9c36a8a47dfa5146087da2ca61f4b11f23f3f24a426570f23e92c9ed635d3512b4964e849ae813fc95a7e53ab8a50c236a84938f146612815bd4c3ea564fca6414f1324789293c6028b94eae24ef14848892540c3cf62946aa8487a3e77a056f63)
(k 7 9 0x10f49c5891240c2464c941d48153a4aa90818c840a9de2d524e485e2294ff35e1f0107a6491b23e7b78890bc48894a5bc3e0247d2528ab71931b7790f21e1864f4921e204c93d8d753c87a431f8da9c35e1f011258da7e4fd1ba2bbea673)))))
(br 91
(k 7 11 0x49d0f1098291778d8c529021e2a0a96428311d1f501a0a4a2c4409f4a0c0440b5613232322133f78878c742c603098783f64a43e831d2026ac26466924a809de494458ad294fb411e30941892c3c8790f3c63a69a1833495788efa2d05254264711094d8d1f4188b4fc45a7e7d28a8796743e4a1634584cae461b459dee3c62e911168b89d92c3e86f513a3e8489f6460a69d1f50248c58a0cdaa1)
(br 88
(br 122
(k 6 9 0x47c87a964ad17ab93f4ad6f23f17b1a0c8bc4ca29faab871226a4c252547c8c7e9231ce1e4350f21ef18b8f71fe282614ec3e4a3f48fa468e89d92c3d1743)
(br 80
(k 6 10 0x38a7414d1b0d237a3d3a2468dc255b4510691d5c41a2650e467f08348d3a1855b0f15a44cf644c8dd0ca66d)
(k 7 16 0x1af1b4ac95a0c929ae5050543e3b43193132ae878388c31b1eeab89d30a3e4a1a51d2aea7d15163fd3f43d1b84c8c28a48c064e8ea1234909b1a860b735899171fb4364820cb757212910db457894b22d251fa47c26462830114e92b5d1d2a63da370987c7ca28a1bde4a84835e1b1b13a5323c84ab682091a1bfd0d275922ae8328284c8c8ed0de207e80c7c8348c2b5ae8ed0e1f11)))
(k 7 11 0xf1469224448523e89bd5020f629c7c1f53b113d5920f1335027cc7c9fa4e4891348cb628b230ff92d0c4094e1f1154821f2948a355ac503e99a815495a0e280a268f46d4a1f51708f80a2cad34840a9c3f8c9908a0a2f43878f116480a2c77a03171e2a7aba950a32443ec689a04ad123aba1e43d1722e8644d1ea57a88b8fa11e6945a9542c1))))
(br 135
(br 161
(br 57
(k 7 11 0x2a5ee0f28553b1492a3a9da3e29cd78891d4948ea4b173dc4eb5deab108d6491d1b48d5894a2343fe3ac507d234eec91453bab5221c52514e929dc53a4b1124af54e8418c992bd41e4c9a289ea65e27766adc174993b96e102529e3171fe8e99aa735c132f166add063dcd7204ff0714e99ab74691724ab72764753a66a9d92bd)
(br 69
(k 7 11 0x284f18e9ea11b2ea95ae53b041fe78c8cee53911284455254e888975e2f57bac47a9ae35c90992a7a2852b5cf5474ae8c23dd4264d153a14f1d35e36474539ae7bc95fe1ea8ec5ca71eaf778af435cd27a9455e88e9ea8d3253a17a8ea34c9222797f88f9ea3d63a5d3dc0f31da0c8de2b7)
(k 7 10 0x8dd054ac119ab7099a76222848d222508837aa764ab12329083d53a7fa364abd099569255897a2f59a45c5ec958243052a143c54af513345d4aa16084e93378a0d6219a788889fef719a52b5ca6a10f18bb247f91778a0d7a7f)))
(br 107
(k 7 10 0xff106829746923453a0420d0248d338da947a88311b2da352254854c8c834e8a4ca446c947accc7b46ce6b126639860ccdfe91852525299258dccc16d525151b3fc8d422824954999923ab94c7b41af445d2b9992b918999740af291848141af516234a4a74ad1024cd1a1c53abd077a5a66494bda9b34e6b7)
(br 143
(k 7 9 0x4e94c33602ad13ab130428a475e25391aa4609536689d202f110195b3646b710e538bd1dca70c2204ba0bb0178add063c4a2aa494a8a3e9e2b791a2c1ed621ed7a3b91b2c4bd53858a74cd13a2b522669f416252d15160ef4566c056e73)
(k 7 11 0x2f4f51258d96e5b07d5e8f125278adcb68310a324929e224592b77a88313a1f59ac95e9cc5897a8b81757b3348cee04096d5a58a0c84c8eae2c464af42c47aaf666f73d93345ca91422d9297bab4848a91fc8bb39293c62e285eebd298f528433646252cd4196c45646444f51fe770c2bd41a2d6f2b))))
(br 123
(br 120
(br 94
(k 6 10 0x99c8c218e647545a5a461f4b7632860c245d2c8396e664ce465f052cd2d52a494d0d23458a94a4fb490cd0b71d99899c7646ef)
(k 7 10 0x50ca13d41df594d62a949f54ac1121a184ec44a199932304cd77943182a13d62e3546a8d31112929686f545adca18a1a2d0614b0d998ef20e83524ee20ca4c8c20e0f3307fa8a953789d2528b41d0e2221a8ea2d4225491292a0a748b41c4892922294ccd3a266832670d2669d2668d45d0deab1))
(k 7 12 0x4e8ff45ac4851024895a22d62f52663fc94bd51d4584e9c466a0445ac439a863eb064abd1215e98213ab10a19c4ef8daf4c1a09079984eac42a49d278b646c8f4585346c3d184a91aacd3faf44e922b792a8456888982ad1220cd94a4506b77a84686f2367d52b054211b389028b0e6c12746695246d234588994c8b4ea857b19))
(br 69
(br 153
(br 100
(k 6 9 0x1df1724e20e2ebd078a1a47bd62e50c4e9ff571de8f3bac4889ea50d7aa7123abade0d2ef9d8ff8887fd0c2d92591d3d7ab7)
(k 7 11 0x7aac483af4778a4a22bd83a84047a1aef52a85823bd115b883a844ec9cd14cd83a0d7b1903564e83a856229452a858249ca120e835ec1429b11548a724e3be2e3d54e2931583a95823bc34c1c41cef4909520e0f110614e91a41cdaa124e14c8f107438b88d1030d83bd56249c20e87172922d85297d499184ea9507075e86ac1c3cbbc5894a50c77b54d34929e3360f1110741943a4af56ef1))
(br 141
(k 7 10 0x29542c110750af4202a55086aa2ea1a85624d493a857b050a70b6a5608a19bca116d624e54307fc1d1790d2c5b5ebc45ea3e2f62e53b242f6863051110160a843f53d80af64e30446ac45293d4351d58a8423a9f468cd4747714f9ea830150af60f23)
(k 7 12 0x2031f284c1202bd23e3d60e60890c1d7af10b12f51ec91214788d304b1838690cabd5b8f5378b12dc6f2f60a2225ed3d92730205eb57538fd4352b47d6e47c1fa228f97aa71015ec1c83886c063eb77888521aa110750ac4b71fa2056e28a7ed4e0ebd82a0c549628894223d015e8648f13f602bd5b8a2c44f508d1b562a10c2ada92809ea405493294926a9ea830150939505213f51a504fd41af60f23)))
(br 63
(br 100
(k 6 10 0x1a4fb271427ac5c0a53f676435eb33838f59391b3c4a13d62eb122e0cd918ff41c1c77907179989949495a0e7d45e4ebd)
(k 7 11 0x20e8ba74a946c7ac9c48c8a8c33349d430510791850c8e3614341dea9528683a0cef0176aa52c1cdf4999bc482841c9c3d56241c850a6a1a0ef552ccde20df051fef922e45d238d8f14f666a550b0460a0a111205523559b3324e41d1b35667051de3fc47bbdae3be0e41c1946154b5e361f4991864f235082660f23099426471b0b641c83bbe4649c83c8e9222f4314b0741ccde2bd))
(k 7 12 0xbd48c6097b05091589013bd7a3049dac60e314c133466af54ef11253bd7a2c60e22e0b67d6087d66af54ec9048adcb17a88f2dd7a152488d2b130489a0241af60a12229d029d2024e8815391154b142d93a28b1f1065392b113d522b1052bd666c1090d6d494069e53af5e211748ac47a93ab707ec5c7d7ab041f325a7a2624a89a7b172667d60af59327)))))))))))))
(br 105
(br 119
(br 136
(br 132
(br 86
(k 7 11 0x4bd2728b1f0965dd2f2fa4e0d2a29ec9aa8b2f398731ec7723c8361cdc8ba4e18f491774597c4c49d2fa4a3e49c245624fa4e5545d95345bb97c4489f2f9ce6f1b13e8d92f2ad1b31e261ec730fe39a7d4522f555366e1525d8e74531e3f3b1024788b9fc5f1dd56638a5156639a4b11561fe6e63b0c8e0da3f92263cd430d1e1fc915598f512e831cab5895161cd5132b)
(k 6 8 0x8acde3630cbf95c748394528af12949ba057e7d08ba4ef14d8f14dd1318e78cecda18f1f0f15f9432b17e4d8bf9ba571b8eac45490746d135592f49d37162548c355cac26cee3ac5))
(br 97
(k 7 12 0xbf26c890f12e8ab3c4fa8084d8bf26c5b4094b4527ea386aa429cda1373f1372786ac42a65ac513731d23968488912258f512ae13f37a2cee4e27f2b27f13247450da1b68a4898f27828968a9a2c8c968c79fc4c5146d5dc9c1b65a22444aa68a2258e90cee1aad)
(br 82
(k 6 9 0x5f962568a71628ba289d2b523270fa2ee262ed158e8b3176990c9ad8d52c696a715a36d064f070a89f67648d3b49d160c945c9c90c4c5164f1b24e5068a90ced4e2869dc9e2f0d)
(br 137
(k 6 7 0x5489d6495a2b562a71562ac9b63852e42ab8b83ed2c58a6c1aa9196aad4f07276538a92c464a9d174d8fb0d)
(k 7 12 0xd54eafc9698ab313e3d96622f2d62aa4b11663da5e58a2e53ab43e93a5989f2cd921547d10d3a8fa4ed14915484cacc1cd414cb1d5a13a86a2c9110d4585d1b4ad53a4b455885d176649f483a76629b14e2fc92a6d4223693a6d5256d3b14f1b2468da4e9b5882a6575d0b1ad9234dd060f1d)))))
(br 130
(br 143
(k 7 11 0x10248a262444da0612ad1361027d0ee9b5491314d5054540c255a25c4595a6752aec4595a3254e2ec93a1a8b0975dab4a7528434ee51cc9348a627d0d1fd5c53a8c3b9ed36b102eea26128b010378ee9b24a455a29c2894a80a830d09b91926d55482bc9ca70a599a8b0d31d62c3)
(br 150
(k 6 10 0xc724448c4c89a0231c2dc4d1748b0c99a468b8919384aceaf12ccbb8ea262473f2ec355231361aa42aca74085da6de229c22e3a899138baad22c9)
(k 7 12 0x618a9136b18ecac649522455a20e9b58c4c2669b5895a61c8c8e858c24c314f30e7e84c765604dab58ec3918ad2a4c90c3568c72ad4eb18989b30c78895ab55709152589332c54a26d931d053ac4ad4883a902a911a40ab4c94d8bf21abb528f12c4ad2958727aba1426c4ad276a8a778a1ac3548bb42430927809171ab2748b0d5a2ed9293)))
(br 132
(br 142
(k 7 12 0x46cf1095a3d1ba09e2711769914a24c42a95155f89322a99107b2a9576a10852345d96675a088f48895d1ca3ced1f7894226c4daed261c449a3ef11669152aa451893558a338849c6cb327690aad3211e1ccab3ad05524ac259271b1533b48b144d8ab95837c6c8d9e255987574289b8f8fd2ec5dcd4639e3479d8566364d92d4214e8523e2fd0b0d08326e768fbc44ade24ed3386a854ab1)
(k 7 12 0x4d91aa9136a5052d03418f855a649082dcf6829aa0455a9676ad26e46d5a137505019dab4a911b9aa851a21af146c8da4c95a36a121a5941fd273d8d8a8aca9b20c7f78ced4abf23678a8230d415591b0c30fb3ba0aad32c5236558f16186b22d4a2ac46cf13fa6c911022acf19a8ab4894a85081136a5a09a6764dc5054b0d3c63e2674d2aa0f46d25e1b411573515a3c69a86a9542b1))
(br 126
(k 7 11 0x91c7c10e53c6c58c8c34845a1563179da9462892aad92495622725589ca6e1ab18bc4c11f4ed024ed32c79188115994d2d3b08113d40cd4a59daae2e14b2155717053956818bca58a2144dc4c10b0d0853baae77172528698f1f58b0c3487741d214c88d932a72cd2211a6294b411324e94b2127626d5659a45922ac83a36a530c5994e21c4e917b0a14a624455b0cee46d174dcec3b89d4dc7d631d)
(br 128
(br 102
(k 6 11 0x46c6293746d7f17083a2d422856623ec356848c55642a0a728150afc8f942ad8bb545d861a448fa368d53853c6d661e45193649c1de8a93c7d8624d1f8ba055b29)
(k 7 10 0x451a47b17e5994e8d56ca49da3eb112345d5ad5046cb68d588918c745e6a204991328b9a652ad0a15995ad523e50ac64e9b0c510d93ac42965da068a9dab63e12d55b14a9067a393b47e6e47d2d6389b4ee4ead22a9da3eb1918ab8b13fce4569ab2118a56848bc562691219dc7c5492956a4e2ec3))
(br 131
(br 142
(k 7 11 0x1925497658a6c8da9c588b18aa4e1f44da649a94aa78d85f53ca0a6d274e6ae850a55f95224539484a0932bb64854a458a931565385598a5d99b214c84dd055232459b34a91665494ec548cb48a8cd44d1b48c6aa95663548b1371729d7e2957646c5052d4e50aab04d98532bb6488b29c8ba6c45a9562a1)
(k 7 11 0x58a2e4ea544c102a14588aa66b5a2d66cd16252a26116b32fd0d668bf2cca5166c92b44cb344d99b0da4848c9c6ac4c598bf116b311a1d5aa9b99b365b231625292d898c51425284b536a16aafd9b17))
(br 142
(k 7 11 0x69598711a53acd1e22149d936c32ece2a5055e7b1b4cc538a55dc7e8226c49b0c999268fa95e2a907d2ccab4a85dbc53a47c9352b242fcbb49863936b32fe462fd4a1f49b47c5dccc4ccc36507b26c7d5da7592a1091a86b629c53a863648cc99d91b237592364ed1b8bb248da4f234d9275644dc8d8622c4594e4dc7c458493c54e0d71b2ed7e8513345a854ab1)
(br 139
(k 6 9 0x324b11394cd631304da37579384664e78d5c5049b588a0a6d7f339da941269d942a514a544205373350b557ecd05599a283339da055a09b40b55524ed4a28291ab252ced62c3)
(k 7 12 0x2ccb11f49d9164ed7e22d62a514214245a9566cd1272772152952c30c96694a334b12940da90ced4a66a9c5694a58b0c58856a059a2143ca333b52cce4e06f34ac4c92951f0a731e673b0ad408a764cb627291aa649620a34dac4649f62626f3b0b126c4d9173b99c9d4a2944ce4ed514152893294429164da85aabf3259a093a6c93ced02ad23e42a4ea514a6aaa4459464dac58723)))))))))
(br 131
(br 139
(br 102
(br 87
(k 7 12 0x26e9d264a11ac6a8a1102899b9dc20542204f13549d3b899081264a59b9e289254d74b089204d63c481132409ad2a2750d0d246bc4fe12a4b10d4a98cef2b11a1dc6ac049092d4cd21b288ea148d9cc4d42102a30ef334852aab23a6aa563c4d5a58ab22a8ca6290d4c4d52d46bc4539214b52a4ae02d5b5855a34f9142485313890280b56aa4453905f99921beaac22290d966696b56269b)
(k 7 10 0x48a9c952ee4d92fa787f2163a4cd5189a8488888a04995691b3c5115188d2229d3c54e1024ccb429a99898814dc4556c52c64dd63222a911a4d50258daaa14591b11a8b5385493a52c44538a71c54a8511a4450252a02a14dafc122a7296b1a565a2744dcd548ab4a5a9e22b7))
(br 137
(br 87
(k 7 12 0xb10b13e5026308131cac40881629ec0c7114e6561314e5f281234b14d8a123a88b14f69d242629924b5620b1509ae563e464a6464a3536c71214cd2d4d8969ac359629b1ee96d509d5888564831cfd9ca5ab14a8a6ccd210b1b288d44cb42352d4756264ce542214204be9d16240a543f5334b6de32481bea6c28f395892140a358aab)
(k 7 10 0x314b11629d31c629626a98ea71338892d6a890899204a1969434cc50d2c34a6622ad63a6c84a42474c90fac79c94d0b19ad2c274ada5c844e89ad2d5156aba0ad48984a9a6cce221f45353758992910856385395ab1325234b0c9429522a2c52a450b24fa162d5192a148cce5aab))
(br 132
(br 87
(k 6 9 0x20c8698e6aa6c9baac2c511091589ae6e315e226daa18b3711a90c05574b0c73555a234b135602156b116246b146aa825055588ab66f2b)
(k 7 12 0x55d16812357ea908da09aa4de22ad0c73c54652d1b53880a4ca5c4556c518a58911569422fc53ac4ab428b1788ad17e53a351d12635cbc8ec64ab54a44888832ad422848d94b45a9d6235488cdc55d063fcad1b5fa94539521fa8da9d623544dcaba5c455a7310a52e22295521aaa088d5094188ab58e26a46c0431cab4c91aa74458a434d53c456c443c506234ad80a85629b))
(br 142
(k 7 10 0x4a9572b1564295225aa7152bf39d2c5f8931cd4e325431b042ac54e52d1b5f91b14e45b5421592ab50a942aea52841c54aa95f8854b4a1648a912155a542acc746c49d2cf2a7628fd2372d285629b1fa1433722a95558a1254771aca9a58589742dd6250c5656af)
(k 7 11 0x29c931153c6571f15629cad8ac445295a2b4a920a6a99252a16ae11a548c7569927913a6a9e2a58f8276835d13a2ad534d0d531e87158886aab47c9aaa908555b241dc696aa36b196a6c274c7354f12436b4d9012029bb1454a555620c415194e98e6a89d1f264b1cd5aaa6c44a6e0de3baa52aab998ad20a4552d589aa4e52d7ca546a88d78c0656af)))))
(br 132
(br 136
(br 102
(k 6 10 0x1ec4c9e45da84a8a9a11e99284f62a3354565e2a499246a18ecdc4094a2268f26d520ef134c82fcacb2c4c8ec8d42ab09a4bd230bf99a476550897cd532f1036d2d493c8794d94a23c99a6d52d5)
(br 86
(k 7 14 0x58d2c40aa440aec47e969792f2c64673121a585fd5656264a123d762ecb72bc8f2cc8acae5e2ed2ba085d11281166733d8650f65d9cd633726691a5648ce62cd2b4d859cbc3b966b189aac26e46244af2aca0a6e6625f511634950656c71520f6733c8a94983cc543fac5360e6b1137a5a461075b2ae566148852d1512d5)
(k 7 9 0x538ab3c536b1246938e6284659b98e26d2713723789b4509e25165e48e826a8a926454a3c28a82ab3c58a7d0c547956122a9122b16a8af16239a2c51c542855e39d1e6e0b1315562c5ab5b1762848badcde462c462a3cc71424d8beab09b58b56571d)))
(br 142
(k 7 12 0x28cab29c8d9415195e7124238a942bcc28a8af6681c526a762a642341c54b3d136599d43ab1682a9119548a90eaa72bd8a9114e4d8a3244a52fc8d859c6d4aa70635f877539664595757428bf1aaa71aa9b8f8714dd2b57ac42449b2ecb73a84c92c5d89b231599e89b21e364791555a959a15e639164d2364ad5e632ec282499587f8da9562a1)
(br 145
(br 88
(k 6 10 0x245528d0da46a6c46ab478a365586b8697e28d5a5041ad66459568daba14458f11767e9dd371f08d90263957551164d9574d4683fa6d5a136bb10a5dd04458459ad0e4dd261aa1)
(br 106
(k 6 8 0xfa668a4a35669919a8696e13685122935f966a510d11a66d2566a904d8734c92301a486b24ca2aec80a6e3ead)
(k 7 11 0x3347aab428c7aaad8a2449b123493d55a55d521375fb34488fa4dab5421366113655c0499a3e2857e59aa4214f151861568f555b16828d0b3468ab1568d3f58a0b77a94335668a0bd47ac4ca08930c74da866b0156a645083aa8ea8d25661eb350ab2ec8b50d365e14351166894688fd46821345d9135988126a86caa5)))
(k 5 7 0x10d0bf5295256a4ca5893958935dc7c2341cd1a9959895a3435a6430a455aaf))))
(br 83
(br 142
(br 141
(k 6 10 0x99244548916698a589dc54852d04a2314c2294e22ad2254c55a4459a9562851921c4916298e930b1438c7259261f5921aa55acd4aa1)
(br 165
(k 7 10 0x26caf51d1f04cc867a8fa8e730c7508fd31c336ca4ea44ba18a30bf4c70c9b293a629aa9139d74314b1a286296e52a2d1e18d3a2dc45ac4b36a8499221dd32c52c423d42c963858d14c719258a44499ea50c85574f)
(k 7 10 0x24ce6938b126490a8aa557d4c64926c70752359a2a6b152a2c294c94e8b1868bf2c5aa0f2c53258e9b09d2227964962215112854a1e4854443c8eea166885222969cd22ab0b1638c74d828491b7accaea86a78c9adb1d5713)))
(br 136
(k 7 11 0x21ab15283554b6b66a2c668b5b1e4e14a58a2cc798a6c274c74d87722d9aab08698d9a10d58a94f51aa86b36d622cc7294794d81e58e9b55ccc24e99b1d3631d210c7428b31dd9b3355c4c588d58c9133d4cd55885244529222149166aad662c4ab163270b12e95aaf15a5052f55bd44e98a568ad6aa6d8e2c46a98a58a6ca53d4508529cc559765e1225d25e736ab35174b)
(br 124
(k 6 8 0x12d1164dc9c8ca4242b347a8c52dd9a242cd5592d12d66c841855e96c6537330c64e458cd58e18a64b1d362143ea84f555c4c3269296891938b13249aa86262629aa1459cb59b1b)
(k 7 12 0x14993a942851655b344651548696af0c755c4c4ce2a8f845ccc6a98f1919299c7d0f4d8c72143c93d5353516264d4d222c54b1f11b48cb64e2c4869aa63ccc4651598a4f530f1274c72fa8a2cc5699258b1e4f4b5786aacc58b1c64891589dc488d5549921568558cb46a8d54dabe2705))))
(br 76
(br 142
(br 160
(k 7 9 0x2bdaa612742ad2a438614dac4c512a23e7731e964b49694a7516663a86374f09b878bb96862d6e421b46a98b213f46498a58b1e961dcb38d9cc7a8b3314309629b1d88f1629b2cc7ab14e22a46125a8fb144dac52b23)
(k 7 10 0x54956479662cd3a116b362a4444c6a8fb495862a22a8d9fc6a91355c3c57b1cc2a113a638ab23c9d31e96274c72ae5689c442ac57a6cc52c2b3488ab1567722c6aacc45626c7508c52549b166bb15e508b31dca196c4d6218b650f52bce73d15f272261665b95e6ba5c54284899dd5657b344a936508d559aee434f))
(br 136
(br 137
(k 7 9 0x5456745136c713a31d65568af2ad9b2115e0ad39d15664ad4b558ab15a9b63cb45598e31e4f5d0afa695a2ed02152b3166bb478b30af599ec1ed66bb4e85955a9b638c50c25dab44acb215ceecd19af925ab118e59cbd5733)
(k 7 12 0x25a979636b25a2ce5f4b14a5dccc5d96626c579224eacd522cd8a14531e0241cb49d5887d2754a0a5c0567450b32ed06478f73707b4db1d5b270da3e98a2ad4520c23c83959413bcdd5af511e2ecc52b4938768f9b862cdc2ec8f26e9af109b5784da2d7662d14e202ba2c4793a78caed63daed06cd))
(k 7 13 0x5092b3588759abc1c62a9095ecd1424b6331314a2555a50a32123351aa48cf6024065a4842b642a112111a34c04b1558c518aab1564dab4b1638b32edab2d8986a943190d5898d2069b2aed432166850a8278cb4596260731da74c5a0c85eb2323213abb90858cb42156658a443e8d54a976af938af15f21162508d557cd62611355c85ea1354be42ab2ec2565a7aadc8c92b909191ab214dabd9af9)))
(br 69
(br 102
(br 153
(k 7 10 0x1532d14a5fa84484f5408a15284d8ae5fa85ab2315696a32f91e252826a0438acc5293740aed421565da74a51453885fdde6ea92e85da84594d55094a54dac2768a286932f868bf2cc9b14a40a84a2a932f1425f931598754db564711)
(k 7 10 0x2cc852845b94a314c6a989155852d56a550c742436b54d662756e48556f92425087aacc55b14a1469215292112155a863a285ab2302ae5a9114aa18e92d0912865a2464f43059a44ba25e9139d2e235d))
(br 122
(k 4 5 0x11b232cc889e21f28897d02ab)
(br 142
(k 7 10 0x5898b5b18a0c2389d55254c7ec8d629b11f9c956a512252852acd4224448a3c8aacc2868abb548ab62852d252d12252a54c525a3ba6c52a85634f0a18a847adcbf1225293b1f14288c55522a4712458b5d)
(k 7 11 0x4447ca22c51aa47c91cb480a471140aa44b4fd1aa779185d12399a7622b10bf5098a23e96c14d53e49983ac8e822edab1154891a844cc80dae8b1158888adcc525a469aa24e0a4b5f21f45d88aa49694d41622b148c9c888b36a90d588d5222b709b88ac45086a9345d48e22b3a5843563054a88fc8ca4963050b1266b34ec4662a5))))
(br 62
(br 160
(br 122
(k 5 8 0x27417d56a2a6e86c4456848ce6811033755b141e2a52857618ea15789ba848ea5556c9)
(k 7 10 0x2b4a925a7ec8c62c4448d5a649530f0c955952f90c5548c75692b5dc9c5951f3f6462569d889052571193a949994b8fa1e4b53352e2243e564e455936a909d88aec18a712763f4b21b2ba289b1aa31aed2b31e4eaf0e209d5f9e54a09b27afcaf31d421762ed367517e26e3e4ae2257a9552274b72bc30aac2569d5789d5d8775598ea164864abd8b1d))
(br 167
(k 7 12 0x26c8a8f5918c989aac64893275236aaec7a8ab5b8ab1fa9b57d4c2966b5794b5b8f920a7ca468eadc3d5f2c52a6829f2244a18eb25563551d5d98c2ecab649aa8291346df232446aa45ba445b976a18e9dc2469aa3aa15584d956a157835936af0f98984e4c6a18eaad92136f90857caad8a23457880a6e46d509b8089115e8189c155ac7)
(br 136
(k 7 12 0xcd4b5f215e9d284a521a2a3659bab4d249cb7142af6acac5096e3356b19a8f44d5a2d647b351354886a751313a4189d3bdad5e7b0a54184f2bce258462d14d589a6c244a126e8f6693618a632955e19261334a919a409532b19a631927789aac4c53a44d42143134bd523d54513b5113a52adc939ea89a855a15640a84a28813a8a1326ca9d6689b29421cafbd90595a75aabb)
(k 7 10 0x89aac44caf8c9e2bb19a7a8f5528ab1315da6d9249c49cc486a6dab230a8ab4bb47caf93846aa6a50be31cbb4192aaf083569522acbb64a6e6221456b1c98aa2bb18e6aabe27050c9668c98996e334316629399b19081628816699313578558ab89abd52f9))))
(br 55
(br 160
(br 122
(k 5 6 0xa512a8111e4d88340c44569562bce2c508eaccab5292ac9)
(br 87
(k 6 8 0x49c446628ea6c8e98a4752aab28a1ab315153626c9555ccc4a89d8c84ac9df21b459a744eb14ad888c52563b4b09d2b6225ae1e43cc73e64e2949d102ad1aa5489d43562950714ebe68a4363b2b)
(k 7 10 0x58c6c2229d549115687ea548d0b1829497c8353147188a740f3019187988ab6622cc4eb244ab143aaa43b9fab18ea6c93828c9b58c7e0a10f4da569d12b4ec9e221664aaa442ac42cc8f1529b3892b471664aaae3aa5)))
(br 136
(k 7 11 0x6a89d2b55e939ea2de54a74d589cac0f2ad7a847922ad11ea90710ba6a9e4899a5669d66859a742cc771667120d3b6b579ec578c519a8f0baad25a3e4d54e88556a2626ab0a9152cd1aa549629d3885495b49478355669d2a4ad3c8c913a69232335e2d52c54a3352d2d28ca746495258d841e4814b59a3e55258d142744e952895992d58b56269b)
(k 7 11 0x46c669eaab14a484f12cdaa58a6c15713488599aaa92b459b2454a2625b1334ac53617e599a454e6278a344d90ab152863a443daa6812a4c91222cc95122548c2ad9896ba8b5453496535562a44ed150d226d54dac55f050b12a522163494b5364844a95319233452d72713a6a8a49529d31c1ed3a4d92ad5b5c4d5e315ea1523c89d46e92b31194e8950e240a6daaaf13589921233534aaad9af9)))
(br 102
(k 7 10 0xad26e4281176559662aca491ab34db24275761667f558559768f91b545d96e13af512b2d59817d1e4a9372d5589b0bb4ab544d92aab2428ca755ef91aa2272d408869ecab5486aab489aad2210e41cac478bf4388141aec89aac1dd5a2a51e1e51924ef1599ed3a0f1599492d751869ec89aad420eab32b43baac8c89d206c244d562cde2869ec4653a55be53711)
(br 122
(k 5 6 0x9d046a75f2af16621b1157b244688698e7b1362fa0622ad)
(br 87
(k 7 9 0x7ca0a1c48388dac15b114153a868956aaec54c9b588bb6a953106d531d5a2cc832a4b111a236d6c57c85da74638836aab6233104db1cd5828639ab4d131a6a75f23546a9b44d98a5d1aaad1569baba82a762313)
(k 7 10 0x4455a8324c5b9525995a5b088ab5127b21a2b4b1829f221aa92c48698ead8882b2c7569630525af90c52c53a0be9d102c756c46629b0b113648a85f22b44dac60a2849d07b5984eaccad55a442c6c2102ad63a6e2313)))))))))))
(br 122
(br 100
(k 7 9 0x44d2b0af0c7959dd42b72227c89111d42a8626ab21a1138e9f58e142475114c9dcc755a6c4892a4c9335061a0e689a644c9dc4c922b7558950a14692b4109a8992b330a12463b2563acc639365591d1572f8986296e73204668e69ba26ab0e62bb5b44cce51b1e76a7)
(br 102
(k 7 11 0x274ab1565ba64408ea14e996285196e4fab44f89f50afc4ca9e6e26c4da56af2dc99a4ab3136bf09f9da9d3a12b3ba6c48acc99a9d571112a2866f4e89b2243d9134da04ab0ee55ace6626c3baacb74c89bcec2fe769d0f248aad4ef9)
(k 7 12 0x90a641cd6e93d044493b9b8bf13b5fcdd021a533264a74e84cacd56257091562053733276a763c44274aba0851d4ea08b3348a74ca74538a748b1c539214caae3a0a0a0656af09d2668eb312644d02ab09d389214c919121ada6f3b44d02a77c827656af18e4eacc27c9326d33408b326d32ad16695a6eab1564544e984850ce56e5e739da9e22c5)))
(br 124
(br 102
(br 83
(k 7 12 0x1324990a7310ad50ea499122bd32275923783b9133742898839acd0b5b28f1322242cdcb73b2862bca3949110ea38a8d434ea6c445324ec4da7693133113c889a771926d2224494a3a98a22c542aac4449d9dc3b912855985d214515194cc441e5369362825a767710e48c444da4d7f1b)
(k 6 10 0x89844a0656af2dc13a20c7740cad5e1327755b1456e2250c20311a1c5d5645c93c4d5e9b09b4ed27a18438ef47122c913b1113a55adc13a559dcb79889d889be66b313a5489da8ca922249a6e2ebf))
(br 137
(k 7 10 0x314c92a44dac4a399226cdeb30fa1f6322c4c98ea845084d985622058a648ab09d599ec9b54abc4ed664748e9dd622c54223aa93555e990a911ab116b39b26762c4948b1316627ea3b3b428c72c43eb25421bcc9112c70c78c9acb5a6d5ea7)
(br 87
(k 6 9 0xc9206a61cd8f3b2b614e5d1ab1132676b32d655862c5c88acc4c91a648a358841cbca340a9e77370d596a628a9170b36acc45ba82255322dc9b3ed15523544ca829d2264f2b)
(br 77
(k 7 9 0x475274aca711d4c51a23682254fd99acc10b1731d564753107764ced11599434743c87942cc54ec511729e862ba5b0c222f43399de6228b112864eb117e11950e23452e8a128b114e8c5222b58c54b6365d11946e7618aa788a766229c9991b53d6c938958b89353d0e3aa9)
(k 6 9 0x9b850cdc50b1e66b32764dd3d14319ad83bcde36a7054c6d4ebf039b241ce869eac54e2ad3b46c3ba335d13d42953335988da9ca95f84b53d58a9c446663267695acc29d1158afe4e91)))))
(br 130
(br 137
(k 6 8 0xab0ab63ab458acc639522bd2764886aa486a366158a6c514af0c758d255b09042ac55a0ee2c55b494b63632446ceeb14d8b12144288548cb556a7)
(br 132
(k 5 7 0x2c4446b6b31aa8dafc2c4c74d858cf6371f0a2afcb354852cf56256d454f463d255b2b)
(br 147
(k 6 9 0x24512b12b4af286bf0b316254afd1623e88a44a5166529ad4f5b23e17e63a1b33ad8ad3243496b57ac6869b2c258a028888fcc5119984d858d355e958b85ad2aaf26e832b)
(k 7 11 0x8f83ed0656a923e4456645d7e1ccab538bb96e5ad8e5486aaa68218e6aa562f2b578a1864b1e67150b19994ea94dcc445863a868b59842cf442a947321caf53814a852454eb10a58daa57e22e53a444c47521438a957ea913350cde55d168b94346ca353ac5371d))))
(br 126
(br 66
(k 6 9 0x4c42fd630909b63c4c9b814f3b5886295b3ba0cde13170b15389bacca7528a598ca42fcd248932122b30e248a6d9212b3b16653c6cab2fd631d)
(k 7 11 0x58c749323b1f14a296528e99214ea523e9b58cec48d622c6128981f556912cc55a6c6484e9dd6626d56c510e44c3bd0d1f4dac63a6116252925898b1849370839ba94a0963098b9310b12963e2966e09d64962af2954f3b94853a64245662c291538a1d04914db24558b0a834314eb79da364951729d365fac63a73))
(br 136
(k 7 12 0xbf35429e5ab125ac50d2968a7a2ab46383eaa5276286d5883ca9c50543aea9b17095dac7b63c9d5a9b1aa62829e7695ac4d5368fa1ec9b0e627d179b8b329e526aceca093231cd224dab2b56abc23e811423cb555a5997e1567517e814d8b326cde2aca9156a1142d5928a126c95a764dafe2e0734fcec1d4ae4fc6cab12250b554ecd)
(br 148
(k 7 11 0xaf10a1cd274d84d94f130a796a1422ca79691b274892b26ca757ac44885893289cb4246ba89a4e8d4d92d20439a355ec52ba5387b45ca79391729c6394f1323f274d85b90b2b14f3b57ab4569aa4689123e57a364a11aaf11a9b1464d926bf8b93b2271b3554ecd)
(br 139
(k 6 10 0x57ab42ae124ed3657b144d94e4349d9371b5fb344ed2b8492b57a641379da36bf4ae12256ab4346924ea14d855a1b4327aa6a1b2b57ac429cbf84850afd9a16e53cec6696e41cad5ed5)
(k 7 11 0x570e7495fc24af0e64dab44da268495ec502850e3b94eb38d956cd18ea098a1370944d5a991274d90d8995e28b0d4f5650858689b4695b4108d2bd5239d3612b1086ac45054d9dab6125792527647c711e6830929d9ad5))))))))))
(br 137
(br 85
(br 123
(br 97
(br 150
(k 7 13 0x48409988c652a2048d8b6911225345b88a6536cd1019a88d2463a6a93328e22a9246a89de20248a6416cfa455227a99a819a8bb1fc77a44639228d26a8c92177a065205b8aa45aa0912659a7f05b669229b0913d946ef88ab491890a02992066a23444933218e8a32044b8fe51a6622c504b98d12568af2ed065988d14d4abf4a93b829a5d36b1)
(k 7 12 0xad1662367d404d556cd4334a51fe3bac63a48533948609fe52ca6a20c73bab4f59aa347c8af1de3a254b6a24b388aa42b5f22be3a7a8cd214a925ca388b143b8d63149c8fe9bab4b62143f50a314629f52e5b298a92cc7e93b3d51aad338953143587d88a24f51ea1ad0aad51c8c62881305ea4dc7d13254b1446cc24894626576ad12a52952079184ef3309530d1441b1d3207f5114b2948b362319))
(br 139
(br 150
(k 7 11 0x99a844d89b6681a4d5286fe8326d5ac70af1f4cd508cd1469506348a3e32245fa245dec911e568af468919a952244a6a5448ab5fa2b48f1fa5492e534dac4484b144472778833389098e5b4cca61f4a93351e1ea851f442abd46c5)
(k 7 10 0x7e8c1908ce3143f672ad51cec2b66a2346aa74cd928ad90a841dead26d623358b1126a629fa90bd47a9fa11148a3dde1f4f52bd8ac90c123ac933542485331eca357899a74ae89127e6acd8892911a244c7a5cd4304e666ccdeb19))
(br 76
(br 150
(br 136
(k 6 10 0x1dcb34fcef0fe33536548c762848d3dde570ef5d89b1fd8e6693f28c66b1d8a69095668b3548952a44f2ccc73bd8b1d0c79da4a26ca919ac5b5a7c4d8c72cc9b6287f2455ab1)
(k 7 11 0x9b3f4a11227ed444d9fa7aac46ac845498a58c042a49b48959588912c5ab250549fa62d346299b353d890a0335468fd0f41dcc72cea254c347e9eb3558bfc568b116266cd45899b51468b1354cd4d8bb2443eb2448b36324849177ca431d365988ab34c950826ca9329ea62d648dd243fd529ad85623bcc911b4db16431d))
(br 140
(k 6 9 0x11d324246527cab494a3aaf1f28e99aa104bc866a8e866a4652f513a4a45d98e48cd4639f3335689bd1462cd492a6a9f6694b0c792abb3f27e3b96663cce3b11)
(br 100
(k 4 5 0x4847a91d1f622c511d909113e922ef)
(br 145
(k 6 11 0x31cb11dea33b4dc499ab2118a2969bd354558c44469df29056c06923143bac676234ad33542485eb350914694209b62c463a285aa1de3168a156d254c749d3f4508917aa356325)
(k 7 11 0x1e55123c5459aa1091588ffa88b31dc66a84af3d66a8d22a9a8af8e93388aa47c8b18ebf43e5354750a485ea474f51f4cd88b1411b254869a5895118b217c89b484a10b31dd1a4d9fab11ea4da42c58e88d19aa8a6e530f)))))
(br 146
(br 88
(k 6 10 0x1474ac3b846ca51d4dd24f513a8e91d2748d3b8fd19c6ba8e760ef8e93a6588851b5c9b5085d27535234fd7ac8c2ce1a4ed4918b2b35451869a898b4d918a90c24784b96ca69b316232d)
(k 7 10 0x3e4fd1f288acc40848a3652232910d2a18e8a926d2d0a8d149134c6622cd057a263a7c91d26c1023aa6d3f2d07d449522053b1988b144689b46443d368d948a10a28c87ac6542752320ee4dd26468d8e8a17cb043352254829a6a77b1d42d5))
(br 153
(br 48
(k 7 10 0x8d324b116246aa29a8c1324cd8cca4236529aa322369a314c1122c97e8932a3294d51966be46495e9d890b14c92c65a1629b0a9b0d7c4845996264d865b3507d64c65431d18a285522c43f936cd2a456b165a07b50b347d315923145998ead166a91224d5f21ec8f8eb363311)
(k 7 11 0x354fead07aa166a4752d4d92d7eac48e848c749d8c9fac908f64a3a102af7c89d19296a162212a3d0954191e8558b142866a4d91111f1d122f98c888a058acd1024458a475114b562a908d9a99235440b348cb248cb06521933146466983294d5f218e54b14c924464a841d5429d8691d4c57ab063a2a454b143150a66b26227d))
(k 6 11 0x8d23aa90bb4783b98f0714c6aa8d4335222c515e1eac18e8af09360a85f24a48e9f33588c6494a3a1d45698a69476232d07e298ce47833a848f14247a4450b1e3212a48c451d778a2c458ac9))))))
(br 119
(br 99
(k 7 13 0x2caad356428a9fa991fb2508528d62608fd4455ac3111569156ac64869fa8e91d1cc915388ea464a524978d28ecec86a84fac9192324b1a4858b0d098888aab48522aa30faa714697c2543050a18298a05b83a05296085255142a85923551d2971116656a450d23aff2235d4c8234d5a588ea234f8da6c509827d06f454569926a9ce0e9153a4a05da96892662248946ad25282b05872d)
(br 93
(k 6 9 0x14a648ad829dc4a95a30453e8a7eb24fa52a5c8899225a7f3f5214ca13070990a388aa65a2c428511978ad58c260ad7)
(k 7 10 0xa7a4ac94143fd8a29d2564cb43e8a7495922448296d631120a3f5051fac51177eb265a0fac52c6234b1ae8386bac54212e949f47fb142b5aec39689920e849a4b115ac38883fd8b2d444225115692328456c4562d79fa8c8889929ca91323e8ff53a0ec53065a24d1123b0725a0eb11869fa92a5d931b)))
(br 107
(br 84
(k 7 11 0x12d09996967112227f99c96823a7d2dcb51161a5c3e86b42899a7e8926e7d88832a5a8525a8958a8c0eec322309a292530d0923a889f54611d2c65aff3e6664b4777eaeca5a6645e02267197c9faaf1f23e4214a18e9f26f1ab25424405263ba65661bcaf096a3a6f42acc86a3a84a2492932849dd630f)
(k 7 14 0x9699a91096cfd62970912055a1872d18628612ad58a8c13342a8562af096ac52e4fca14247d578ad20a4166b1b2bd224b4af9984155ac31fe0a8c14f95698d0a205422055eb1519014245390939acc5195e4ba1241439bfd23a18508eeffa8ac61e8d1764e884a4451b0c7caed5a2665da8446932af4441233388be59b19109488a3618f941576fd))
(br 131
(br 153
(br 136
(br 140
(k 6 10 0x2bc6a89b56b1c6a8fa1712b9aac75695d4e9cc4e966a90ad3e98ebb17651d2f5789d091284c2b33f848cd52f12a4eb558ecd)
(k 7 11 0x4e99a63a6cc514d568b3668ad13250b36a21634d5494d62cdc588b32b4569847d3f86ab1d3615ea8a74979f553051aa2456215e51a8463a459a2ecd514256966b10d550d5150932cd3f8b33346a962af1aac74d8b34bc59b54a6966b15488915e66d952f1466399a6918e57ac58b2d))
(br 130
(k 7 9 0x122c914a3e89cb1ea22ecc78c83ec66caa108d3f5621f5514654207d4db24a891a7eac6caaf1522a4c9308c72a47eb24d548856cd5425342bc39bfd1b6d58d2426a915888d608549fb590c34d988bb2a445cd23fd1ac10fa42976c918e9a99210b177fac6a32d)
(br 124
(k 6 8 0x1510c79db1462b247aa9b2115e4ee1e15e3ece592fd07d7e89166cd418e7d5954245d5e0e65d88954bf4a28919ab367719)
(k 7 12 0x2cec32d18f1907eb2642166408c12423d542608f51b350af629fac912bac831c7af59aac65aff1ea272fd648568af152a1468a166cd4c935632314628cd63863ab51a1ec6698262a3503350d23f951578aca14204adaca9a2b6a2737aac43087ed650a6689526ce6c92329ab565b17))))
(br 135
(k 7 11 0x4b4669522c50139864a6cc51fe43230cd90be47ca3b5d25e0fd59a44cdb28854f9214c496c151d4bd8e1519dcc496c1450922246bb1d19a33491aecbcb641458c7496a771909164962fd2768eb14e6a72322942a68a0ee732a69ab13564709)
(br 141
(k 7 12 0x23b3723a31e0b390c93063a82cb429250cde3a18a64a428524ca19a863a85213fe5a99135192fda4a7633491968a1242cd0c94f9669133896a14609aa9692626e7cc653550905429f44d5428a88d4d50a9123a2466acd63a9d09)
(br 165
(br 99
(br 139
(k 7 10 0x11d0b17acd44687a285113d66b211fa1f60a28602204cd2b4b108d26d5a66a86cb3922226d9a4458a5889b465aa48519508c12851929b211fb61ad8a120a648a14c9a44150a9f099244c12866a82a343988314e2848a6b42ac6a32d)
(k 7 12 0x12318262c742055a2b52222a8d3e58206735a34a8a2a63192214b69b50cd411a284c56695a88cd64215b357e95d08d10a39a6c3999ac5908c52c60323202ff03995d3615a409cc8562c465a99039cb5621fa2c66b2d828143353addd3b22b5d8e8cd2455d12db5c8622a7))
(k 7 12 0x11d3149f096c05214458a9912d479354748ecb4fa464fd648114f5469532d0d27abf56218288a42f5132cd0ce4d602889f58b170f54689f8891158c243b93e5489f2a4fd4c8fd44612bb11d9d84d952519232d485322324698aa306b629232d0c28c8a1469362248162c862e44612af))
(k 7 13 0x455391ea4d522a725e91c243163a3145098acd4c896b149bbf42365acd18b398ba8c9aa624bc9ba668a3f51948c468cd2b48d7ca3b37909058a95b9c923446123f4c511a2c66a7e98a750ad4c905a78c997d44889920d311315326a91acd0d55391d243234c8d52c42b563511627eaa34d8bd6e5a7323a23a7731e5a1632d4ac2b65a8c9fac74c8a894554c44508a99588ca6aa163c8e12bb)))))
(br 99
(br 98
(k 6 9 0x899d817d133b98be45687d448d25888946ca41ce924ccb1b29127ac744851a5963a1fa8e9a5632313218269222998e85393321252810fac14689914353a148b885538530c4694c8f5632d)
(br 126
(k 5 10 0x11730c40c14f914e4cb2456896c7512c122e929323488b94e618d2832665a12d299cd5e4b5eab1)
(br 154
(k 6 8 0xf912d3ac7482a5a1f5428d096acd222cd1a2468d50b34246224b502445327c9052432d0c2a1186f546ab44b496d0d1b5690518653a3a7acb51ab1)
(k 7 11 0x11130a02ad23a5691d3e91ac12665320a475831b0cd338f90fa1f5f2c94d8284f533946b10fa50b051b510c34cc99568a12b456986b115a9996896ca461c44f91f2c121a7c8398a14450a8910a612229d8eb2536474589eb2515186a528ec8c2c63a2c4c194cb51b43))))
(br 139
(br 87
(k 6 9 0xcd3f952a10a39b8909fb374b512c51fa6494b2258a832427e9394b52126aa1ccd427726650e969b)
(k 7 10 0x771626085f568c150c1420d8a50d433714296854a860a8f18a264c588896a446095a4693619b113d58b211ea5465afda5a5c8e85097c8f4688f548545ea8f7e8a12b458a0c888a9335428f9f8224c12c55a2a4b15097c2c4cd9a9fa2c5528f999374fc9d846933217a8568fa89326234b192224c926642235821a4c3888a958cb58aa3))
(br 83
(k 6 9 0x2c496acd3f0ee6713a3150a3159a334669dc3b8fd3150aad3d4ce19258bf43d5f258b14e70f2428792d52d1b7e8b118a591925891a305fa7718a80cb4325362b45b13a4d95b2162c467e97)
(br 75
(k 7 10 0xad4d446d0f92b1426462b0e968da3ca592530e369b0a92b49687d88b169e1845353d3618a90b0c26d932518680cb448525a8a6a5498b1147cfc23d1b3fa8a648c121ab121e51dfac9928b12b53228a2349b336427ed2d8677)
(k 7 11 0x8890ab323c533d4548c94759aa10a13d8b13f4a947aec41a864cca6af14b24b0f4acbe267054799c2860a0cd56943431528f9b8509fe36324b121ac1286469fa54cdc2c5529918226d921cca958c961e57487c94c30fa469626492a21a5b53550e3b33495434708d1533350cdd5e77)))))))))
(br 93
(br 100
(br 146
(k 5 7 0x146872369083a9bd46972a2c70974d96626d8efd11d4d9fa31c4494f57d534da5dfeef)
(br 153
(k 7 9 0x2cc9b0e24da3c9d19a4db1c4e94231d3626ca13ec142f5362f5423f5194ebe42a299598871fa3e85796c1c3487da8b1d36ff08eb34989027d4e9622768324d4a07b3ec1424296c1cf641d06ff50882b1c82c1c30ac463c7536ef)
(k 7 10 0x254b31671104ea3e331d08da431d5993746d3e0e28f2468ea6d8f070c78e91d7ebfc4f92112e49b35425990723a2bb1d36ef18e4745511d5091e717b91d1dc9f23ac78391d28b1120e9b1695162225c8d98e938ea85de27c8ea6dfa7d)))
(br 130
(br 97
(k 6 8 0x146a91fa4da5c25562c702c5070d1628f938b163bbc4a889106c15286d1fc444fe79568ef0893692a25d7a3b9fd62d7)
(br 132
(k 7 10 0x153568a29f542810813e9621a4812c55a49c975ea3c2b4b12843d9de8e106fd93945162fd4ba74a98812857a58b1c112af1fa9d5e83f8fda99aa6f047bbe227915e499463fa055a1fc3d8959ed2f77840a36329ecfebd5085254228a8da857a7f17a1bc814ebbd62d7)
(k 7 10 0x2229d2b460a6c6093a1077fa549b588af0b183a6d5a830639a47524d36107779a463a6dfea11268891115a4da050610a41d064d8cc4298e518774d92c8398e930ff5489d779ed427d1fa23c4495ab35493663854cc48128e869fe63a8452ac5de6f)))
(br 80
(br 145
(k 6 9 0x9a93697136c70cda296626c4db358e1019aa3ac73ec1c27ed7136c77f8b1162ff047c763228c58a3a8f4dd1423d1d4db1def2517a26b3703fac55a16335464a95ed1426d7a07d4c9033566b1e0f09)
(br 140
(k 6 9 0x4cc1c4c8379274531e4af709d09f4798e9911e0d35d4e8cd63cce0e10227d1e63a644fe8a63c95ef111320935e95f257b84cd5a4cd7a8f28a92a75aef9)
(br 150
(k 7 10 0x18e31d2626a49c6c8f08377b1d33070de4988f0de49c6cef4cbdc1f5de1527d136548ef4ca3c66b1e0e28a572047788131c63d75369918f257bc441a62224c9b1fc575e8609467524e3a54415dee15d8e9b3bd322f45998eb118e6bcd42b8b35898e9b07b88849b5e3aa917a15fb0b5e3aef9991129aa9af44aeb2276f74dac64aff)
(k 6 12 0x1354cc1cf70fe938fa49ca97b8a6c1e660e20a5b7ab2bd3347d3f9530784c44474fe5488eaa666ff))))
(br 75
(k 7 11 0x3f48e8a3185629b1294db0c9a91e7e8bd4d8c111d4daf428d36b19288f1622a2655ea6d86ff1ee294bd2027fac58684b5c8895a4057a6081fa54537537faf47b886a6e223f4afa7ea9a6dfeb19281fd62d70ff3f8ff63888a42efa7ab53209b7fb0407540a6dfebd0ee3f42986d1d5469b7b8c73f47aa6dfeb161cb42b49d7c9de09360c74484c12057b250bd4451e1df1156a641029b5eb0def19)
(k 6 9 0x294334bd4c8814ebe4ef09d7c83555a6188863c447ca6a31e23334c8514c7b2af428abd91a76d584c1c335267a8c788a4a0c794857a04c77c89bb1e22ad29586f7)))))
(br 77
(br 135
(br 127
(br 83
(k 7 10 0x58982f5182851321b56240abc4292e54ce6bd182305267a846b255e14c549214bc6c25d0246a8d7a6309db88814743992e8dd157a2a49712e9558897609dc475324a4f92655a102a350d7a102bd4b860c7456982f93c8af0e648553408fabd649312628dd6c8da551ac7)
(br 146
(k 6 10 0x46abc12eaf46b04a90c75989757b245192e51c50b1c97a984b952a18e93129b2112ea19233dc7b9a54621cf725ca75112ec146af43b8509dc50bdcc2548772a63b9852eb1)
(k 7 10 0x870a91827d0f26494261a39dc2c4f694a3a102c52f430ac6ba304bd17a7d428f923aa154bdc3063a2f49e2f4e62f50a20b314a46495e509825ec74c2c70bd214a9438b12a494a8eaf3b85452146af4576528ea5ab12a5ee2bc46b148096d90942bd12d8087394ab58e99)))
(br 123
(k 7 12 0x11b17a3eb1c508bd38c645884f184cd1ce8a8698e515478dc74408612158211a9698562296c15e88d294812443eb059b2908d2f58e28b1917b217c82a5630d0b19d8b399c6c6297a50b1e3a15ead2c428cde91af65299063a357a28c9d5880ca469ec46dad5eb11825888da968cb0428e8f5146af6520609625eca458a76967b28e91a8c2c51a4997a50c6e3b25)
(k 7 9 0x12d17b210bd2c53a638bd0e650ac68b09030d86761e4c9192732749d992c753c742863a9089d1931b31d272bea3a77315389d31d471928d98f3b17a31ca2aa4a2b36771999be45950215eb139a3617a7d6380e76ba298f3118eafcb54f05)))
(br 100
(br 131
(br 99
(k 7 11 0x96a96af08d5797a2bcfa0cd1f5f2af0c2bd41ccc48413d07335e896a66546728311a4b51d4493a234a1309394d52d3ed2d5f1708d91a3a5e8909fe88a3b4b57a64476729aa5a0bd9ca5b434ed27119468bd7cccd064747fa3a8d0c2205464eaf48eb0696a7)
(k 6 9 0x2c4c12749da5a126a7a5c6c8d84e902bd5387aa5ac12c44eaf62e2222f62f6146cb789eff99a8c45e964851111199c65052664754e0d28cce5218bd2d3a485054b44762e96a4225a4599d2dfeaf))
(br 119
(k 5 7 0xbd3042f54f1b14e29d25182fd5e8869fb2545d629708d4cc23e46a5a656615c8d12e2dc6d4ec7)
(br 99
(k 7 10 0x9194e7212d3e94d2e1d485204469061d48129c5c1c6a29951af41514852d46a3b234cacc2049ca364a999320c3171f499a5abc08141af4e623482902839c84091abd4b890af45ea37534741ca3696a7)
(k 7 12 0x44b057aa7037cfc5888d2646f5e89917a60914af4b8b89f96cbd041a057b3909d234b62548d7a88d5ed2d4ea3125297333b830dbc4e91a3ece41f5713b8c74b539334e4264692728d17ab6a3a9691546476874b8babc2c4a31847d12d5892128d7b1b9288f28c96a865191f4b8b92d4952124a90d6c713047b28c3f68616275234bd518631dcf74b2223e5255ec6d4e97))))
(br 130
(br 131
(k 7 11 0x2c453b048d8c12f4285625e9bc7f9aa83999fc589822d90a18258ccd4225a595019cc5c4ea9c53c6c58850ce53b335ea8c8b8a7938419ec5ebe437ac43d8c146962ff162d5998b2a8ea9a044cd7a58a744b62e2c666ff25a4449128432ac666d5a5abc538a11174cd062727d50a04a88a130a355a45c53cb582143011429d2629c88bce52752d0645d4227283999857ac7)
(br 119
(k 7 10 0xc10c147af42f485b586fa390d17ad58b86188358c4460a8441af64e7f17a4286a9526f5085b212a19f850962d54345e96227d2e2e0b6b108338af54ea314e10d3baa4a5c5d6216259d174796c3da742628fd4e133f11f275ea5c30c91204438619988d84a855a0a396b0d8228c8d20453851a3586c11465961230a857ac7)
(br 99
(k 5 7 0xd24690245c30ccd42ad0a8a34e21f4974e48ba666150af411b518b94e1a4bd15151a3586c1)
(k 7 11 0x9fa9c14277a38b12f42f552a18ba367f037ccd0e20c5e9bd3f11e234be0de41af460a84af4b8b8bd0b12d90a5ecfd4ea30ee1433326a28e5a1ec2dd9e734b8b846963331624189546d2d4eaf09cd4e365467e2c44eaf42757a3e8fd30d2e2e47d2d13abd0b6b111116d625ecfd1b538a90b6b11468baf43ac6c8897a0b6b1b2923444bda8cfd8697))))
(br 140
(br 123
(br 80
(k 6 9 0x7c94a12f171825192f455ea3c445661458ec945187b15d1db0c5d7a9d0972757a266bd88c6ca5a6a52ca5d1c938e824e969988846902ad126bd8b84faf45ec5e46c7)
(k 7 10 0x8eabc45d02bd46c8e8af2f62e22e4c986bd91b1c3d566099a89855e31caf1849695e7aa455a147515e87116ca589ebd60ca4187291297ac5c618a19854b63c455a274889f2810c76288160c5d5e83094a2e7b578a92049493a40c5c54a42409bc409827d5e87aa946092140af58697))
(br 131
(k 7 11 0x11117af90a93357ad517a83998bd8d9fc314d2888c1508425429d1f288ccd1b5ea8c18af940898a351d1459994593be5114e871205211028313aa16aabc5467645d3b22e9322e3067735a58b2af6464d44690249cec1f63a88911204c126a88ab44eaf62f4b18222f655697b235082053ad511a8e9f2c1132285aa52d274cdf24ce22ad09da667f1b5121c452d5d8ba22814eaf506c7)
(k 4 6 0x8e89731c5192f174757afd)))
(br 145
(br 75
(k 7 11 0x5894b92af42948d609630d08096590af4b18b87ea427a8a32db0c608a5618a33f461c857a58c5e96234ad08d8ba4a61af58eff0bd468ff4a5620a2a863abd1454794605d2768a7ea3cc21faa2daca2d6ca6b1928ff1fe94a8d86f7)
(br 80
(k 7 10 0x20ed504fd7a58bfe2e153243655e963170bd2c68b0983a8c48458bfc90b562e2f428d3ab1054a8d7ad592bdc41daa0fa8d6084050246c5d092028a8b29fcc2995691d24249e0244521474c299272909117ba0f1715927c4eb551d7bc949ac257ac7)
(br 99
(k 7 11 0x1292528a9f4c3186691328490966883a65316aacc3b9072d907079184d32120e914c9210d242bdd078b82f8eeff3dd8684ab448426642a37f9390c338d4450ca34c8a361c85ee4c434a124cc860e12951bfc8b986f741d82bd)
(k 7 11 0x1ab0710e2f440438c857a60bfc478af3f8b8203394857b1717b0983a8c2c64a2c4c148491139589823490a0db395ea8e522c49122e61b04608d25e8c11a430d6240982bd9c917264c342a8dfe0d242a8c30c9990af5aaf7))))
(br 75
(k 7 13 0x2f41a6222f63a314bd0ba3096b298a316c6d86ac64a31494af42855a4a4a6b18b8a911b17736c36228b88b94e52b161bdc0c28d6288124a8d6091d1845327ea5aa6a695352e431729d7a23ac111240af4a96189f96cf527e7ab0d175888d204ad2a44951ac10f7b58c3a587d438406a6516bf1b102a298250d2c47cfcb614e89204a190af42da7e958f58bac4ae3051122e565659fac61aff)
(k 7 11 0x15e2663626a49a658f070d531d32498b137bdc1ab33266a32bc56a96c7838d515ac7132b304ce36a92a2cd3faf4b17bc440b157b544195b11a5eb0696c78390d0a35e8a358b545689c99a7f28d7ac77bc5c8388517aa999899c1c3a94b2b96260c5d462670714b58c5d5e07f54af436946b17b8d526417a5b8b8bd3ece4569823051d2f4fa2f4ad4cd2d8eff)))))))
(br 97
(br 130
(br 107
(k 6 10 0xad11ebd17a294ad0ad9b9fc5696d231b0a75e94a4fc2dd2c1dceb1b26a2f51193cad629725601a5128d96b04b11491ec5b46ab69614a46cdc60a5e36a3)
(k 7 12 0x135146a995ccc17d5a4782355a5f23e2e0f22c51aad538831dc46a9d5e14e1dd520e277589ec3e90a3b9125b4bd2c3891a28ca76088d2cc29a55623f48d56b1c2a4ce2d846a9cad638b10e2754bc6c3d8ad2d88f1625495a7b9982d88fa5c5c35696a75183ca9c4a87553b042354e4aac45888d2dab58eef))
(br 140
(k 6 10 0x14b5ea5c8dbf45185ea9c5ea8cad63bbc638c12a4af12657a444b8ce5b16656b1e964445e8af304912355b2915e548f956a04f62f4f944636f7)
(k 7 13 0xcab12a454bf4254f51dcf6152778dbdc2a4eea98a933460962549dc58bd4514c115c58982c7539ae5ba587aac4a9958a7a9c479350eebd334c553c8636ff077885425af2b024269255fe6b8b9010a92dbfdaf4b5185b3fd8e162528531dd5a59dac2b62a35672a30ad28e522b4a3408ad2cca37f8ad15aa36a9adee0ca7fb5c51a966382f6a33f6bcad2f23)))
(br 89
(br 76
(br 100
(k 7 13 0x41cf51fe4760f1b1ff0f08f0552365247d2cb652c46dacd652c8f1ccf62149344636f7236284f58a96b21e8ea231b3991b83837a1f1b11b3b2a26291a857fa8c4a51d358653d88e9960e2a2fd2b68d7fabc2da3611925a3691838fd2368d7f887245dec7)
(br 80
(k 5 8 0x45432a147faf47f9ded50474f6234b7073fdaaaf11b4384696d5ec7)
(br 135
(k 7 10 0x91cb43f562f518b3b2f46a92b6295ac70e256a7462863954c556a44426421fe27526c548883b14d50b63bab6027923a948398f558c7480ca6b252c3d6967b0ee5ec6c8ecee8e1ac5b9181ad473b17a969214a6771b0d74295e7a9edfe8d)
(k 6 10 0x20e5b18a5e9522dbdc6b907a585b7ba8c3fcb6c71466389aa465a5e8917a82a33b8396c379ed5e3dc3e5110ad27622c57ba446a97aa31aa09183ced1156b1d0719))))
(br 83
(br 141
(k 7 11 0x4a4f910a49849b35f25297a23b0706696d12ff46c3c5e911548a918e8d589230512d7f8ee12d245525b3bc414ce3fd1151b5d12334a519a52d144b60a18f4f8ea560e414f98ca844490e6384b512ff17a1468d225430766841cd6a110763a4c7f92d8396d22c9)
(br 61
(k 7 10 0x7f9aa3fd5217ad7142548a133b353a1525e9e4c939c3c3fe5a888cd508cd648829927309564b360e2f4415aaa119b118c8ff1ff0f7aa8c446322f5125484e9ab071656ac643fd9a890d5838d58caa51a1fe8d6488d3248cb5542af)
(br 53
(k 6 10 0x20a12a42b554264abc4667e414bd324b1356963fcd546a8c335224696233542041ddf4b3aa4477a327aa544554b488ff27696c1d9a8d64b1c8c9ea1933b0c92c676c708d9db560f0f)
(k 7 11 0x28c31ca358bf4c518e51c643bd8e46546a10ff518951de9163b243fcaf31c83aa4ef96846a8c46b1e321223fd1aa31123351ac76492f0ea46a8c236ba7c88d6ac1e1e1230521e3560a4a42860ad58cb5c285aa28450d744895250c55478e89d2244e9aa8d2949182c1e965b))))
(br 132
(k 6 11 0x11b0f26a93953110a36a87aa347a9ab270b14e9ab0f276c783c8c2f4444f69d9398e28c9d09d46d424687f2146f2351158ab4284b14eaf44eb55af05)
(br 146
(k 7 11 0x1ff2b3d44a9223553b191ea6383dabcbd07b7fcac58bd61e4b466a4c1edeeaf3d6328d1fe91891a1eff246f795888bde3231c3dbfdeaa11221fe7aa858e2855ec908d2549d2a6320bd314b12a656ff3d61e0ff4ab1caf18ea3648cd3e48d91b28c51aa656ff0f651bd5426f)
(br 55
(br 61
(k 6 9 0x57aa60a648a111a629532b08d28aa950ab66eff1057f9054e8f53982a542ff1197c91988a0a9d1521c53a59542d557813b3b8c992f903fd954264c459b07)
(k 7 10 0xc52a5190c962952ff5184a9193bd42c712d1f31983a8e764b08d3e44e9fe693560e3fd076b8d52243560e8d20a8f0d583a4e9607ca763287b5c4453a7fc1e765b2768886ba757a35c1d48d2b55287509070d266b1d2614a13b8cbe59b07147468ff50b5cb71b))
(br 100
(k 4 5 0xa8a341fe7b57a443fd2212d1b6387f9ed5ea1)
(k 7 11 0x1aa950f54ec937c9aa576229d2b41aaa92d88396e767a897a0e5b1ed5e1ef2946cc7355268d17a6a891275623e4ad2f4d54987b7f8953fc2a4bd98a4cf22a4b123641cf53dd1cb08f794a1a8d98e6aa4c24e36544b121cf6ff46c3c1263dbdcf58e88ec3d197c91b3dc19ad531e0e1ec66c6def1911b15a7b7b85955a7b83cde222a416e363d9fcaf03fab4f7371618ec3dfea1)))))))
(br 100
(br 83
(k 7 11 0x3f4c50bd7e98a4688d2d82da34968735ebf42452ec58d8b106b66a36774f15e668cd4683ab051f276af7ea241132d0e339a880eac196a734b0c758cedfa16248d2d8af508e91d7fd2d1b3194b0a18e99a5ec6ea623a7faa74b08d66c6c668f9476327e91d45457ce4cd46ced8e0cd99cec2728d11a48ac4d60892768f1d11d46542909228d2dd2e2f07)
(br 76
(k 4 5 0x7b20e7fa34a8af429e737f9eac5)
(k 7 11 0xcd5ea849518e464c5958f73da0c19a6331e363de5646c62cad628f16231ca62849528e4b94d1a7e88525d8b2525625a7a92d959219dd451a3d4c12a2bd7e89692d4ad3ba8b1c9a8ff20e77330d64a9512c51e11a5b20c5799a6b12d608fd5ea3c8b4b83896a6a4e6332b2a25095e6b7b88f2444eabc4ebdc968bd4b6a21ee6f9d92e17d4f08d224911a6a245a5bfd8b17)))
(br 130
(br 83
(k 7 12 0x5e9633f43c5e88eb0446942bd122b18387924481114d52c43e9228d5680ff44c74eac120e8c8ae8e9aa2327d46af4778a93f4ef235fe56ac4b74b081468af5160e51436c255a1431941d7a12d142ff3aa248b8c6549dead609ec5491a968a9234a19f8a13191f12e9311d3aa85820811e47150a1c839f57a464ad2458f1b)
(br 132
(k 5 8 0x514444812c51e21d42bd1424ad622c51156b1c52d1b44a563bd3a22457cad1b4688da355ad7)
(k 7 12 0x1532b3bc95a363dc1c95a0e4ad07508ef56ac48db1c3bc7791a3bc8d50d3d5a54480aa34f202a8a3c839075492ea15e9f41df330fb5b3d858a3254860962ff355df3395852942bd20e1a542b10ef348b1528b148ab4272b1304ad348a1578b13049a95196ab52223c8ea249aac5ae450632355a2724e6caa1405515e9f69717)))
(br 135
(br 83
(k 6 9 0x5ea742658a589cc24e76c783c7499a6294ad68d8932053f232c79dbe417a9717a792355a1338ed2c90cedea23ac1236b10fd2db1d12ff)
(k 7 12 0x2844a8912c55a3fd425f062b1e763da0c6a8f79488d277190bdaeca460c55f2142bd1fe4558ec18e9f46a850a328dbdcf58ea520a144c6c2c6a2548b162cadff25066a855e234831fe35cff41cc7a1886bfea2a158943545195e883d1c93063ced2b3792149be52948c359122c4bd959eaff62a64589455e9af09))
(br 140
(k 7 12 0x234a123a11aaf4edf2c109993b095ebbc888bd1f3459d84697b350bd9c88da8a2a20e673b638af3043aaca4eaf41a67630460b1d264d460c749dbe55e18e4093aaf246cd5ea3411aad6391d3e582246c713acd5ea86962f45e89ad758ea18dc1c4688d476568d8f52bd1162849be431d1aaf23af560917314378fa8f07d6287d47a5c1bc99438973ea857af7)
(br 145
(br 80
(k 6 10 0x8ba128d24a3fd018b87a8c77bc963ac112e2434b8b85f639de080a428d8ba134b838959eb251eb177baf47f92b7b9ea296d73d62e11546a1cd73d53235e12b1)
(k 7 13 0xbd2c45e962358b1778c10d74cac512568b17ad2c349258e9394b47f92d2f5ee7ac950917a6ba65632b1827a8f731d260bf4b0faf75e8ef304d71af3b1076295ac7056a57398b856d1e6bac44e656c192bdc0695e96260a3e2e3f5de1824857b17265098387d425af4b2d8d70c5a79af3b040456c857a58c5dfe425ae1014862eff83d2c18a569eb174947d5ebdcd68d))
(br 150
(br 80
(k 7 11 0x545359b835a358f070f59a952f73bc22e8f1631b13b18e6a77b1e0e06d37ac4bd2a5ef1d0bd10ab12a4c78385ea5ca97b9df1115e6097a4dcc106b3792b4b92b66af4379064dc6f9c9174bac4fe242a88c1448f49289e45c7d17aa71ece41ec7a96cd758a142f6a28087b23ac144b351a30466a728da96bd7791d0de5386b3eaf552ff)
(k 6 10 0x63a96496368ba1aef0889f57a45d62f70a723453a658a235294758223c66a9c7d11e652b43e95a47856c854f1b0fa5698b2b5e9170f5a5a9c224f5539d495c9562ff))
(k 7 11 0x4857a58bfc58c448d87ca231b99a2e3e48dc745e99b11182485514e57a54562f538d0c4e5157c9073dc46e867b9be3a2971d1654759b212563dce5fe8d0538faff8e87bc44839ef1d5eaa44567619a3e8f5450ea46b069629cf9426364fc544634843db062f4b7f94b404f9425ae2771d3541b5625ea65ef35))))))))))))
(br 97
(br 119
(br 145
(br 99
(k 7 11 0x1054565a5b4da341023a9947ea0a8d4daf486a0211a9566acc41442a2d1e07746a2d2ab104daf5fa88858d4b47879215472b088982809a4f29b8285196c304918a8c29b46ab486814e868522242a55626088d2148690da19472d21b3b1064d8731e5321fca19bca195d221bc5f51c455aab)
(br 123
(k 7 10 0xacca4ab09b5ec649d89b2fcf15ec0419a56ca456b54549624dbc451aae924a4d509b54bc4ab96c540a935936911628b10a458bd4da8d7e29445922a928c51a6de21f4ad14c525458ea5a56cbc4a98a314890de958e8a90fe851bcfa1fc6f56a8d5711)
(br 81
(k 6 11 0x3c6b7172fc86a0a1826916d1f1fa829e2bd8b90d6ba6c20a9b4390d18246c14ab6bcfc47c26cbf7ea0a23c23e029b78af478c4495a3e1ac8f26cbf5ebfe2e25b0115a8f8348b6c196c15af4b)
(k 7 11 0x46aa4cf0d1ae47a6c5e8b63f45497f0d1012d680bc5525696e761e30d2f478a1b110f28f4d8a50fd42aa44454a5e9522dd2ca1cece72721a23e6e8b83c54a234bfa18cf0d08f26cbf86d246290d4145fbf5532d044936f121abf5490d23c4dbc4bf58c464e8b))))
(br 149
(br 130
(br 69
(k 6 9 0x469126910aab294378774442bbfc8ea22d52ad2a2d6771e255a157ea90772ae858e863a54832fcda1e27731d1ab1)
(k 7 14 0x2b4b11fe2fde2a91527504daa4eb3305eac51e12ab16b84249ba4e849e622ad22278aa452b04428bd3f89536ac6fa0ff8eac4eabb1119b88897b4b8b896b04b16b878a22a9304b123e305018b93f42622ad0875688708f3745d1e5faf6fa2945fa2e6721c47d8258b5ceaa323e5589b5e88d25562404c124484ac55ac7))
(br 127
(k 6 9 0x8892d445aea305be422a65b116baec282ad88b1c215622ac2263aa99680cf4b51c5c47c757a1628b1aebb31c6385898a69a5912a388bc44455213927c5d46bf)
(k 7 10 0x25b11222bb0ad88b1c889112971751afc0674d5395ea8e2ef115a2eca331d7a1762c54142c74628c59b8a331d5b11558ab22c8ba22a35f88d17e51b3451af455c8b112a342844aa52617663946475ec740bfada8eb18e8bb31ca35ec45e309)))
(br 157
(br 120
(k 6 10 0x5e89b225525894b090935496252c3426d62528bd0892fcff0d54c442c4a5868a5122a90835898b2f88bdc628a5449064d83faa4a55f84da950d9989f2ac419569b162123115483fc054352afdef17)
(k 7 11 0x12714154ccc60b1c3f916444a55d98e8315252848ab4838bc2412260c9e522b58e2b42b58ebd1165da9506fd090a0450642a586818e779ba42950a996b14a284898e9996ab622315112945698a445532d8baac8687f1cc8b856a448b88c040ff1154c364e14ad514a589530d0ad4893754c45eebf))
(br 130
(k 7 13 0x449d54ea30a75495a2a57a21a78ab215a937fad6a93f860a9c7fac4609624891fb5ab27fab58e29cc714e63bfc4a9123fd595697f17519ec8b87fa9c3fcb65fc5d46244bd0ff9697ac163a6c8ba3e12786c7d4a4b4b3166931664da1450d575ae6e4d9dc214777fafd52224bf52426e1a1bd131f58a2c136c1529522549b5882248537c9c47cf34111f7f91f2f64ec10c71de3e2a28393ac55abb)
(k 7 12 0x28d09434f72127b854bf4f7968ad2a63e4a5095e9ec21a6aaa4a54a9668b18e3dd1f1eebd51a6c6698210249ca4d52ed5a1771f5285dbf57a83052c761a2f42952623c51a6d7b178493d334bd49445937170a9136a54985daa65a2ed7b1d7fbc428c8b8b8146bd78c5e128684dc35ee136a31524754958a2dfebf)))))
(br 123
(br 95
(br 141
(br 94
(k 7 10 0x48422623191173d0fd4455258d24252fd0fe5b54711a19453e529446327109f14142a8ce24087154838936a90b67ea5d63250a54b8894f8a3112a92c51737044a7c38ac5160da3f9fab12952e11a715188b1fcb694aa33f55301)
(br 84
(k 7 10 0xea2c5222c5014688e8ff3f66a8da4acc66a3a7e9c41e27f4363a25a7f245f337141928b126ea58aa1a244a31e438ab69ba963a4c5412631d29422cbe38ac5fa8508921480a45665751d122cd3881ed22b31229f07f2e8489747d1f90a21a66a0466a3a5d26a2e6f11)
(k 7 11 0x711ee229b136ab07f91b1d19b1148880a35563e442a3434c4546c52ae888f11c5014de76223192028d10a9b09380849936227166a944f9262147c8f990a0288a2446a05464447c88d1dd247c8b388cdc499663bc0522ad05553cee4d8469faab08da4877968ad31622b326d2218a2451a771fa53d5b2d8779bcb445c452eb1)))
(br 145
(br 85
(k 6 9 0x852c414b8cab622234fd42a4480a224d4c5408214fe4699d22cd162a4a029b91524afd4285d149494bb4d19ab6cde22a913912240c548aa228556889629152831d44552a3)
(k 7 11 0x13b468ce91569452026d1fca58864ece62331133a454a27d5210b172725490b5b519ac1c4889fa650e2d54f8389354091142af5462233705ed6e3aff5488a99cfd1fea958a2c5e99a518a52c4194a29268624b11428a651af6520bd45ac43f57aa905f5497aa37f845511a190151a9451af5aa9b))
(br 153
(k 7 12 0x62aaca52c42b68b26d0a5eaa4a32531910622c7fa6e863d45e9eaffadc5c5289b58941475530d09b528b14588ea945594acd25a1fcc59b8669ec66aae32ad488ab26e3c537ad87fc95491c493ab22f6db37b584b686ff23a3ebc4b68cd1f6cb373ca2c17c7142a6d522822f65a8518a22c712057af10bda68e21ec8b9baa54711)
(k 7 9 0x244b13c521a1c5454c344292258891569014dd435289154c44569522ac5687f52b5454bc6ae2c4a921aa524b551225489b52bc6861524458aab4345e90152b54444a55498a3156d0a52066b015ebc54717))))
(br 107
(br 145
(k 7 11 0x1211672514a2c4c1468c128d362ac9b1373311b4d9fca354c7450cee2c65a0fe549124da5d7b011224dd5626e8d9434dde2a52369bab58246cab07d52bc5520d29b156ad286929dc3c53628d1af55889b4f4a926ead6ac543fa4e8c85e8a56aa5cab14949562f14d84963a52489544faf10b3968952263a233373eaad5311)
(k 7 11 0x222489467eaa41dd36b111154854c344d92d4dd53119989bcd428e3a7f9333b87d2cd2d1663e97b4d5133788aa42ccee56bf636ab0a94590d4d8a95585697b118dc64294b12a62a8689baa62230449536a90f552c3426d620de8b26c3b936448faab54c46661821013ba356252ca49b8a586c74928a92c6920774dac4a996bfc449362cc9b58852943bfa247d1613e9354b5133754c4636f1))
(br 89
(br 145
(br 85
(k 6 10 0x11d2cefd0b17ec9454a2b370b1334a98ea028ad2480acf2d19af515a4d8175224a94acd8c98a4b43f93745a4b1d3355311)
(k 7 11 0x7ea6463ab42b49529622cd22a1631594858c558e1eb5b26dfe4b4bd1192b4fe1368524cbe1251c70a8ca2cef4317b378da341ea8552952222cd11aa92228cab65ba58670f58a8a929623434591919a5494c4c9622157a2644459aa53c91b434d84da344dac49baf43c94a4647746aa42f5362249b52b3636f1))
(br 141
(k 7 10 0x334bd19a5ed3c5e99a4363a3148ea5aa933445af45ea9e5b7f8a1d2c22d5266cde22f129e9b8fd3fcf10a9335fe2c52978d3c7ca6b37a487e974629524abfe5a19ac5112a9117191524ad3c336323358a4cc9110a7f54cde22ab)
(k 7 10 0x3e55a6694a0c7a5ab44892a52b36228321a17a992324dd16a514a1eccaa9079a58b69b88bc40eea99b8f17a937968a93d6320f51fa854b5feb1334a98683fa141e4918cab4c513625a7f26c3f8612e85d3dc6522cd1121ecca3b8772249a2829bc752d42aa622ab)))
(br 77
(br 161
(br 120
(k 7 12 0x2c4a52f43d56252c545e9213b829676498ef4d4844b48d58bd62b230a52f4e2ff16220d4a08e41a94d2106a542841a9526106a524a8691ab17a84852f015ec5c1234d1c55258866a94a93c8895241b56254c945297a7137891494529c52e13ba69b43ea1a66a950711)
(k 7 11 0x968a6ac4a5354cd88911405215e83f563293fdea2b2bd3d45e8a37abfc429215eb542fb1c589826a98f150d24997a2c471484ef1b46c8c9481f3215694a8349831d5a8388890a5d7a4442f4cd94c8deb19))
(k 7 11 0x20229946f10f188a32222f151ccc548535882d8a933692774443064a851525884bc852a12e7731e032d5592d2f4f90e255c46322c4bd294348a53b87722ca55ec051d10a1632d524ee1c57aff0a59da5a5ec5c38c45e31b))
(k 6 9 0x22cc75595e2c5ea8d1824454b191115891122a2659a42c8c88ccd56c50c74ccc5888f52ec2358f3b4464618e91c4632ad)))))
(br 145
(br 85
(br 122
(k 5 11 0x56d37abc84f11e2891e2991fa22e66b1136c12670d04aa8e964de6717)
(br 150
(k 6 9 0x15a22d6254afc2867f1622cd528bab9dc16d36970a35fa57170ad3b86921480b053604d46a14a1a36b133566c709728c9b588671dc495014696d52d7)
(k 7 11 0x46ac4c518a9708d56b1c5691a25cc74db04544679f95719e660922db5e36a917e2ecc7418b34a8b3a183b92e63a6c1dd52d707eac48abf1626b98eb39287711a56c151d9b854afc4de668d9dc234c547936970569663bac51a4241dd631d43552d701dd6256a35664db1e9285)))
(br 95
(k 7 10 0x2a42935b939ae33c6c49d622f4938dc263578d957a29dc49ca2ab7577e99d528b10103b669c6364d8772f55226eada2c3f4e34b2b6045a14db4938c6d629717a469524ba6e1c4fd26cad09b4084f38af4404d2c518a2055246c9b52dc62e236ad06b42aa5aea3)
(br 75
(br 77
(k 7 10 0x5b46b0449502bd0a4cfcfd3a902354812d87e946752045b5eaa44867a94877808c120c950b701458909a43eaa429677a49578f9c6a247c78af4eaa503089e21d24ee2f480cb43b9259fb5c0cb2dabc7cb652c6bcfdeab1)
(k 7 9 0x7ea2c8dac44fe568daa4c525658a0c304bd316564ac8b5283f63e7117a458bd5dcdc4698a7ebd5628f0811d495a3582237430f538cd49a9d43ba565dd454a1eabb46c46e86869c42da35621472b05b3bc6d52d7))
(br 70
(k 6 11 0x1664dc9c2872759814f2daa4feb326daf1b0ee1dd5258855ceeb14d88d9dd668b02c438af4be9b8b880a3e3aaa26b4ad1b0d69b6ba8c17cc10612fab5361dccd2c48dab566c7)
(br 120
(k 7 10 0x1824dc8b9c57a6285e9fcc55892b52a3c609622eca32365d9fd4a06b42a8c9354b5c49c0b68554b5e364dc46e7b274589963accab845d0e4e24ab129a96aa450d16bd25a5ea8e2e1672524a4f69296c6caba5a7aaec7a8f22da8dae0852faf58e9b)
(k 7 10 0x9bca4d2ad136598599a55a24c8f28c8b5ecc412734a6d5a54c042b4ee6b91e15a694db04549461dd5a146713f51e6b8b112ac7236a959854d5ca1c9c14b015db5d366f0bb5284db1c3f89b63a455a22c7eaec5da6d6283))))))
(br 141
(br 95
(br 84
(k 7 9 0x51c23557570ea5291ad70b1a19575982e9634f2dcb4504e64589b2b6971026ba2cb62ae8b0717ea5cef1f25a0fa5b3c896a44970ba8b2691d3354b110b6469360fa3a9025b4b88d5189728a771fa6725ad727a55cee339ae7145af43a85f518489ccad9665b28c33a4e8b840d05116ba2c9a1aea352882a441c4eb3106755ab61d5af410e253ac5fa85)
(br 98
(k 6 8 0x24cab29c4455a5894e9111a485021d5222f44b68a770da7e9c429a8a17b2523a7e9d6b65b58a5c1a49e0d25e99e5624d2d444bd202389a62ea3)
(k 7 12 0x29c55a3426d4627a714b85b24280a3490901aa935788368ee9347e82506227166a940e2d7458399c480a5d4a1c48923423642975388d2424da04a38578b94e7151af41dc8284d7c901469cd2224280a3546ad0a77e873469361573ba349b458bd2342f6b6204754d842c95fa5b042c74b61059ec7c35cee42d24da22d1f7e9c52eb1)))
(br 120
(br 107
(k 6 9 0x26d35a4a22a5059a14774689696d36b10a7428a70b69b96b045b51a4951d0de4d4b73d42895c762211253936851dc488feb317ba796e5aa9)
(k 7 10 0x2ac5192e25c529c66a525012c64e2c4ab62a3c1c50116cab8b880a42ab3b90117b21152714ba6c046a5aa93fd7c1fd52496aeab3b837a3c4793acc5ea2292a9215258d24bd9e8851dc2daf4304bd51a6c488bd5192d2f49fa14b6a91622342dac65a888975eb169e1bcab19a489566725c60a8e86a7))
(br 130
(k 7 11 0xa52c4a907ea5d6254c7c55ab41c4979a838ac64e15b2725e3e8f24e2ad8e1825897c5d8ab3f98f012290114a25d5258c7cb60b7171dc5eb1c47d115491f58a5ce29b0b616d522345b518952148d6389e9faa916254d252d0ee3f5352c58f1f3aa9c162609145b96845a346f09158aac97146378b14b9c68624453b0446ac45e9c66a092912f425d7a4d63ec17eb5c444bd8094e6b90124446ac58eb3)
(br 85
(br 150
(k 7 10 0x166a918a152772023164297182c74d8a935cc759d3c10ac16383392e771626099ac75384ca6a8ea22a90a93bac5ae29c54b5cab9fc135ae8b10a4e429a156266b1d67430f92698e2a5ae2a41debeb1282c5928cd136b10eea912ec54a83bd1c4db1e032b)
(k 7 10 0x2cc2ce86951ae4d96725136598a1a9ec7538a92c5ae26c3f8e645acc9098f2b0b33f98e2b4c5336434f05b09a308eafd54b5cef4918a13654a5562152c53e8428ff4331428e87355694315262cad9b11))
(k 6 8 0x58b1490cac908c5959628f1825492540492c7d6230460d3c60c7e429b1825e96254b5c31e3e1dcc7a18a9c7c608892648d29d3cb617afd0a6c50815ea6c9a83baf5fa628bd4dc7e42a7)))))
(br 149
(br 95
(k 6 8 0x24eb106735e66a91622a5094891da2a420d29148447d4a58d164e971112f4ce8ba6e2b488aa5ae17a9b08988b148fd1488aac4751f54b5e96a3)
(br 120
(k 7 12 0x855891a2959a3155e26c3fa3d7b0904b9348f58952518c528ca52c5ea5784b98e51a6c4b94b12f3951a3d7b170b1418a957889063acc8f20d1a1fca34dac5ea1469b09749e0a41a3d7b1d02666aab2cd9a0a344c742bd2759b354a25c7f28c3facc4b9069b5e82f51e5988f419fc5ea6d6224e578feb326651b5d522c4a915333122af12d589569728d8b11)
(br 130
(br 147
(k 6 10 0x45a542bd1f56a0c2f56212e63c7d2a2c4bd38863c7ca1c44a1af6029b22226e80c45525e91644488ac58e4055eb308b25d4a092bb568bb1068b17a48a5d628f)
(k 7 10 0xd71625e8e2970696097ac715e518af9b83bac48b4b89728dae136c112a59ac58e8d0468e2955793352e2e08d1c69655a8dae26c5794a2233f589c52f4315e14ac11c4b15e9338f8bb52c4cd12bd11231e6696ac6233504fd2e57a66953b8974d88b2bd66a9))
(br 85
(k 7 10 0xcd2edea2a4bb889fc549352351e6b8a59dd8a970469eca362abc908c724285848772a4b2b155e2b4c533490c74b1939214bb336670d7a84ccd4264fe0c3339aab44da1a56ac426cb3146d799aa46695e4b946c588d0426460be447ac6a29a98a166a90bb54a64518bb3f88d63ac61a18e532ee3a31cbb2c4a8a6acd1325793735e6651976a912e51b16232d)
(k 6 9 0x1aebd0958eb04c508962abc1b58a23423e4e14c835d9fc3b906c59b87f31deab107b28d2a4d93728daea9)))))
(br 95
(k 6 11 0x15a7b26cab0f655936a933429d173d8d745d5617aa745c54b5d36a317a0ee33a349b5883892d286adc44bd2fc5c9b8abab9dc2b71d49dfa6711a8e87119d7a0ce5d25abd88b5d528b)
(br 120
(k 7 11 0x4694652a3c28c60d0c3d58f5b3d88d55a9c336b62a4fe2c58e11166b1d560ee5282ec45533745acc4754a294518f552c758245d1d2356245c2ec8b9688b2ed271d0ab1173744c4552d70c12f54e29c6097ac7a792549ca724e53c447ac5c8ba2ca311d608835eb1e8624aa91528b0f58ea22bb0f22da8dae9b)
(br 130
(k 6 10 0x1375893756a0c106b1459760c155d4456c9e6e8f1461e463ac4a292aadaa44495ac13d956a71274dd524dd16444c755acc2a51647e4e20ca31567f1471f8b8855388fb058e9b)
(k 7 13 0x12986a228eb1d17047c5dea88a9c2349b6394e8887731ca78e84299af529e2f43143519765883b9371154b5c4450d4d8c7599114354f5cdae19b29166a398e2c4c16b94f1d15731d6612aa96b8c753c46868fcb408ea227f59aa4c549c7e2ccf610a47511599ae7f0ee53966afa182ecc10c13ba2ecda8917629fd1e28654b5d4737)))))))))
(br 93
(br 119
(br 153
(br 130
(br 127
(k 7 12 0x56d04bd049a96530d11e1bc54454cc6a658a828f939535054d1413e85d34d5cce324b128258ab43e8d2a1638ad2845087356d04b15bc7c3a9572dc6396ec90c2bd98849aa45baf5e211e419371f10637af56247c5063e958fd431d)
(k 7 10 0x51cc7162b741c63c7c428d25063e435420ae3ea3f535e963271260c2a15e8a1648c9588a12c56f1d1372de3e2849b1422245ba6de31f8e90d24c378cf1f15137af44195186a864ea517a508ad284a3a6ebd2f89fadcc74d93716256942c71521cd5a50936b78f8ad2c42b58e8fa8498a8258aa250af64f09))
(br 127
(br 100
(k 6 11 0x14a5316650936c7165506430714a0b7a0a649d2d8b15945f8fb374b44da3f4150c3415d4a58898a743e9162c51e145069526e3e2565a13a8f16e9b5e88317e968fd431d)
(k 7 12 0x4852543486b0426a43682cd4c97a224752f418c936ba3e3f8ecb456883b35422b6522a434a863a10da0a3a85284935288528562bf1429492d25a49a3e1133550b35324a52147d4a14283c6d7a27b1f17b2923f255883aaa4478514a8735488b23c7b20d631f037a7a89ab8955b98e08e2d95737b5d52930a36b98e47d621a4a5106b11fa84a3a6e6384ca3c835baf63af1))
(k 7 11 0x5e9ae0e2932f54b190a55f9930d0a0a94b15f8cd0b79ba9542126d705ba4d32cd2c45063ea5788529371f1323d927378449bcb1528651847d4da85922fc90936c97e81d4a5b0a6ea114a58afc0fd6550a762a454adca58f81fa843ea3c5ba6c735ebc6131d)))
(br 141
(br 127
(k 7 13 0x2b425cb29fc66c84c7498408ea37d05252654659a84132ad34a3a1f447893509145698e1f549264736bd8e82ab081294934b8b324e4e16309166519274183afc2fc895192624c5897a2644cc849aa3a7166a8d2e504b1212bd838a52c458c441bd6609966a5cab519a44b9394d54659a85aef10fd31d3626d073986f2fd071424cb1d66c9)
(br 136
(k 7 11 0x3794b93a84c90b17bafc58a5c436022849b7b88eda449d1478a8c5f94228cea28603413e8c926c44926a111d43592b34593714149bdc5090d64c9c6489b78c7532a50a326e37acd421413ea8c2ccdeb1788ad50ca355b5c2b5ae2b56635c35e82ad558b328d7e17a6b8bd9ba8de309)
(k 7 10 0xd7334669562957e29452b5c5197a52b35e301153648a0afc60c641f64ec9528ab6bbf414b41146a0ac5560a59bc349a9265054b07037a8e6f0950850b34424fda0a9429566b15f81bcaea954224aa0d5d270d09baf547097889b14a4dacc3de82930a1a0849c84a14cc1c4dbf5931d)))
(br 132
(br 81
(k 6 10 0x15b412c4bd0fa4e8454d2a12c55a1427d26d7b050f64e88aaaa82a826915682ac55a0f658c143ebc57b111422dd070ea448fac714337b1855c467f1d)
(k 7 10 0xbd4bd145283fa963a4e9410fe63c442dcb63f8a163c155a294528a550c759a0a13ecbd191fe4dd14829e22866e7f15a4e8cd16e339f54254d36c75ea0c4855a2b483a957e142c78c88e9fd6323a0c31d5eb1de23fc9b1424dadc5096f56b5d2731e0a93))
(k 7 12 0x5fb34969e31d19b0109ba654228592a0c1c24d8e988bf8e9e22749d9218eaacf1529af11282939414d8a18a12b52651d05af050b111d3f9114758e90a6482a228e93fb291da983e96556c46c7411422c6232541878c748ed3d2512db785495a5291e4ea98a924e90ab6c7414985894a5095a9731c4b62225a78d3e3a7d22290844c765a48458c4496c75e2990b1448f18ec9546ff))))
(br 127
(br 145
(br 132
(br 94
(k 7 10 0x2568f35c32a6c4096510220d12d5988b326e8f35c9b58c145b8654ad075496625c8fadc4cb1c4d5456a963074dbc4a29ae12e6b98e9b2dc35d0728d36063bdc1d2b5bd94d21ae7f20e9b58883a6c34adc2de3e1073583935928fe3aa1)
(br 80
(k 6 10 0x5689b2dd4b4d19a4055b3515b0519a8290752d94669012a2cd4c8ad52d040a31469b3aaa47f1d136528b726e1a102b711641a6d3a16663c9cb74d55ab1)
(k 7 11 0xbf4eb547eac47eab429452b54b15f8d526423a715fa94ad15682aa42fd52b1a4a146b97e26c8eb5d525055a26cb324ebf28a275e30715a54acad76aa4c4154156816f4578c755213cd725c4cb1c23a896baa44e95ab76a88f2fc8392e9b1064d95ab717e82bf5631f)))
(br 146
(k 7 11 0x4b4a094118250adca0bf5920d712e9b9696c969522fdfa85285622fdab0d0c92c4d51626aaf52e17ac92858e1fac9598a94d421562fd3dd7e1626a97a9b17a50cd5af1b1822a44cdea264619aac4ca1aa9d1aa9917ea90ab2fceac11571eafd5f8a93f556b1a095731c4a89d1f536b7182a0bf5922249b0955b86bccd5255d371f19258bd5e20c6bd09b9c9d43a95223d3626d6e290ea589525baad431d)
(br 160
(br 76
(k 7 11 0x31cb32029ab5c25aa90b150a5ab79584dc6ca19e8ab9fab17ac74479ae4d95224c4da8490bd56e26c2c51e4d966f57ec347a864b1d36548194f5256af1d29623a95abcb450a3b335bc7c809ea2a65a2b480856a0d632d5090d3f51d14920cfe5452b2d648a11eaad11e4aaa49991da595a0d2ad63adc4589563bf55707)
(br 62
(k 7 9 0x12d08b5f9016bc6c508d555d36548a53544a93620c9b50b256e294c9192bf7ec345b8715288f142b7648a55489b1ea2857e7560c74142756092d2b4a14087eafca10fe5496e18dfaab5289d295aa1fa9d294349ea42a6c4da859307)
(br 55
(k 7 12 0x38a6daa9d1271358e9c4fd5f8474fd5f9c56625c38a4cc14da941c51e598a52757e1ea42afdfa4b4fd47486a029696c96bd536b11aa5991d4d91d13328e3a7ea157ea92923f61a152851a602ad202136a5868a527a23e6f271829b2a63aa1)
(k 7 13 0x56b1cbf21ad70b731d371f1ea5f8fd56cdc4990e41936638c925ab159c1c55d6e3d5062ae0e3042dd929d12d474fd348b712a7f20efd7aac4a9478a9325662743d455eb655a15fab123a42aa57e1fabf304c9152608fd64a14254a5648951c562f54d84db248e93649deab126a41e4e4da95428b))))
(br 153
(br 131
(k 7 11 0x50c14a5142284c2c91922b4c1828c9416a2117215b860c1430b25fa692b23f4f59a828450a6cfdb2a6ab33081c46e134713389e2fafc3f662214bd0fe7e9a60a8325a869eaa145ac4274a59083e8c3315460a26ca4cb52114996cd5e2d5)
(k 7 11 0x21ab711d64b1c4b59223e4e28451a374f63acc5985f458c6142633386aa3b7393afc3f5064c4854d9162fc2c5fa833386322d6e2dc15b3134a3a6aa6d8f1f116419662cd4615a415622c51d50c9c6aa3a11685284bd82aa464a0afd4788b0992c4a19e95a835bcdc90a6a2c4d58689a952bf1268f9eaf123e9ba863ad7))
(br 167
(br 76
(k 6 8 0x325369ac8490a5a9ac04868959689b1e2b73f65215650c1e6ab112112b2d78b5425a9b2dd422dd374d45b9373d908bd3d49ec7de31d)
(k 7 12 0x31c8ed148384dac43faa426e3aa1a481a542bd1424dac60226c35936b74acb429452a866a23b5731c50c1d3617a9b5bc841b52e2f4a1838a163883c75531b13625a4b8ceb15f91d64bf464a6a1ea50a944d942c92b864cb48dca4fd348f16a8f512a4fd1ba4b04638a9969fb310a96b91e4dbc63a7d))
(k 5 8 0x8325a789a57b01121285930d04a8fd41c1e5a4b4f52861a1faab1365bbc652b11214b5e2d5))))))
(br 153
(br 95
(br 84
(k 7 11 0x10949421a85a0a941ee3e2b66097d0a12b56cbe7d50c1409b5322e3e21a416126bacd0ab10c1318a31ec3a98e3e4de5a1367550c741f4d79584289b5b35d1613a2695a2b47119ca33ed040ea8bab87d51c74214fa7b318870d742ac44590e8e9d443a956711)
(br 126
(k 5 7 0x15a21d4ac103498490c7d3a20c7152b242748fa6ea60eaf55989b23e7aa7516b1)
(br 77
(k 6 9 0x889e55516538d043ebc4839271e3072f8f19288ea4a27b5ce29d10e1a51d9387d83b24325421f54ac120e6b8b6c34c220e754592b1024f2cc8b4e88ea0a14e5a69284dab1)
(k 7 11 0x28c22230b5526ad0be608d54091f44512a520a126a590889336222963a92a842c4595aecd5088520c475ae930da87529c40c1a0a0a9356888a3aa0b34828f2d5106c923a505aa2cd62714e8418d5334c68724c83acd4a04795a4c324b12aa2c498f6b320e325163d98d4327))))
(br 100
(br 77
(k 6 9 0x23e4e6391c23e4e11d8e1f56f2b06355d0e1c49543416cfb115b84763d3c4389d9f56e0fa6309e8363c7c0c67da585ebd4695652d1fa992ca4b5110ab0da09f50707)
(k 7 12 0x545279b9fc544fe5ba54938348faa15b9112222c5ea55c7b50c9cfd07d50ade6e08ea11f4673f44acc73e8cd1427d4aade3e1f5512b23e87d318691f58f27050c9c50adcfa9583a0c4de221f60e28471938a32749ba2dfa47c39cfc1a63e8b12d668d247d112f4fb2b5ba3c4ac96d3c2565b3788a0e23d371330793890a648391d9ba95fab3))
(br 120
(br 77
(k 7 9 0x2228e9bd1f0a18ea228fadc8ea3e2428e87117e3ea120d7ac712d379355092547e12354b1888509c4831324192a356da7903f24ab3ab96e938eb5c1e6821e622356422d8612da692c49a8bd2762290b550707)
(br 84
(k 6 9 0x1112848893f8ea3e838c12547d95a3c4b63e2c4d59284a9132d1f62211651c7c11c9544c4451a843292b22d12938eb5c4c8de3564a14a5d20e9d888870ded722250cde3ab3)
(k 7 12 0xd526e4785ea849526ea5598594d2a129496ac5ae12d50b34b183c448f8710f65897c3d962838381c68f2b156418e3074785ea6466a841aa7120e0ea55986aa644ad073d4fa355121bc7aa0e8338a948d8cd4b4ae24a752963aa11ea1b542b16bcd4508652863e222b1264a122d1e08366a542858f1f1424a85297a8b19a5eb1d07218389d2c45293f58a0c5891183a5449441cb56224c838ea85aeb7)))
(br 130
(br 131
(k 7 10 0x4c41847d5495b4109b45b04569362dcfa2a517110bdc9cd24dd161ec9ba8c9b3ea8414258cd4fd8d8b70f6a92c622ab24e282512828114156984a10c2b18f8812842ad628b1274d4594c663add5a26cb754535589862283)
(k 7 12 0x1424a8a1255362dc2bb114ac9d1e4b4bd12aa5c445952d446bea11bcab2f8c717a4351d508611b52d58adc536232741cac5b8a19e93f5692795856c9cfd061569622b53f4ad42b7418511131124e7eac493a841bd0a578892b62250aa567371fa117375488b5b83c8c74297c5ba553626c408472a35758bf45696327136c70615683e8c32b31d4231c8b58add071f))
(br 85
(k 7 10 0x4d4a931c8891d4465a4455a4441a6228ecb51eb711e11156a0d6f370b188890cd454856adcd3111062a52af91526388345ac65a2c4a91529505894b0da8a6aa125612134a0d8e0bec79a9faada0c1c3e5fa20c8ea2295081498e6ad5b850c748e91d595490fb1195d041d47d1d8752227d95cb552d7)
(k 7 11 0x21ab731e4a9b015c5f5ea6d8e24a9b0fa2f63a86a0d6f2b18e21a835bc7c1362c69f2588824c8b4a9071f8eb5c4d5f286858adc3aaa52a5950d18cc708516e751b563512433541c1c8688925b0717af5888830bd8488988a3b590f65060e7d938869fcd70d28f17a86a0ca996281159445214352d41ab56e42456a823dc443ac755337))))))
(br 141
(br 89
(k 7 10 0x5ea2c3f8990d24dc96bea10a13f83fc1c50c9490a66bef11327e8a11363da66bec9082c064e1fc69af87eb24f1a790526a54bc5ae6f0b192838a74b1b6884a94b10a384a4aa19a814a50c06822c464962a192d164e0dea3548a5324b124dfabf)
(br 81
(k 7 11 0x1f484965958c73dee6596a749254508a17897e2751d2f593250de1a46f7887d4245ec952e31c63c7c31b5d4235d7f6d20e6b8de47c50c1e0a35c9911d509f46f789561bc959f57ea905f9364c8a93047ba84fb4917e71a085095707142d72fe120d750bc450952bf92cd448460a0b1f182d74b95624a9b64864c957efd)
(k 7 11 0xa114297152508a13f52ed708fa04c14060a2f5e2214bd6492725c36a42d7192c750a6c136d7379e26495649c5293afd2a46ba6c26cfd4e92710afd54a2d7e7305f11d42558549e249509335422a5572b478a9d052548492b1c5092b37a13051ee83bc5360daa5092dce5628517270da54d3a1f5829b08b60bf57e93)))
(br 81
(br 132
(k 6 10 0xf12ac2ac829fc1f4ad88b5e6a17aa15b9372fc829fcd72ad53630a9558b2c460b3f0ce4b83ea856e2f66a25cb73483eaa4b75580ea7d54d25af4b)
(k 7 12 0xa115a2b54b351014392e7ba6c889378ea1a7baa43561a4b62213f50cdc4455260cb45492af18e82a60282d2c2a65a9f9ef1d19a568bf16eab54c44304a15b8811d5530da09f425622285371c4958e89b9082568258c442ad2b1da787f1929b44855addee2a450cdc589360dab15b9532d3261a9927e7b85bcb53f192898892d3248883aac4d596d461b25))
(br 89
(k 7 11 0x5887b37d0420f014da643dc943de6a1093fc1c6695a7b939533715a26d6249d4254896a8aa9222a0c9d164d49b90663c9e130520e0b13fc46a2284992966a4451d54bc463a0e20f5f4d91150486a228ea64254a13d91f2593b24368a1a29073dd3654834c84a08a192d164ebf)
(br 73
(k 7 13 0x4d4a918218e90a559a4855ab704ca0d5a12a993041fd21a0ab46baa5564444ac744843f98ecd41893c7cc74a8691f4cd80d0426cc788c95432d1ae304a94e42b60327a0893a3c50d249396e8384c142948e88eb364aa19a94147483b553623c84a22425aa23e3ad754bc429492b04609b45295b459a82b642690a192d1492b064ebf)
(br 65
(br 91
(k 7 9 0x2b40d26d92ac42f4ada9a644a8909a4f54c9092655aab15a4257a42563051621f48b4a82d9f55347532c90b186886ab4b490da2886b258e7da08969b48ea1a31cfac92f64a294a298e90ab482af612a1)
(k 7 9 0x50486a12b10b13260f633fd443c5320ff2d4e4f7a0a4a5147f0cd2ad42c784cd4588635ad422f4b5ac60a3247bd042863b250ad2a92db5d4e8a14abf07b41cbfa08bf92b26422c4b5a845696250c14588f683b258f27))
(k 4 6 0x24a6d0a13256e16e9b2fe4f4517e5b93721))))))))
(br 123
(br 145
(br 146
(k 6 9 0x3f42dd153f562f51422dd1e5988ca7440a857ecd1628ca0213ab13562a0cd24946bf0b17a89f3559b438895b3f63a9b04e8dab116254b562a1e2b32323553654cfe22d7)
(br 160
(br 131
(k 7 9 0x832544a966a514278a6c548d58e8834e97ad70da4e88f5e9faf50a917eb12f48ea853620cab2854a26aa109da28ab7eac5ea8b13517ea3514fd52860afcf12853628ab749c5297b353f5ea11d4b6ce4766b57257450f154a8dae7d)
(k 7 10 0x26c52afc26d7a304c91669926deb190d7549434da4e26cbf7ec042a28f2ce320b193a3cb37a89d0834ea944de4ecd023e6f27a29467d5f92149ca919a5ec65ae0fad71571e2f5458fb5b1aa19a83639e249e9235cf590d0d3711))
(k 6 10 0x27c889194460e223274652b0e3077aa3c464fd7aacc6a9ea3559a4a907808cd405429b1e28c839ac62228e02d7)))
(br 141
(br 107
(k 6 8 0x2ac93a327e935464fd3b892bf57b290f12fd6626d3551860afdfb1d0971424852e5fa2e86518a12fd6711)
(k 7 10 0xa959bc43f51e1fa9959b24498a1838930a93f63a24ca3889f57e284c90bd23311649429959a943192d5185ecb42ce4f1147542255011473110d4469f1d78851c448ea14a1143928b145cec3e51d60a4d7e9b222142b3142639a88753e3223aa116649526bf4d859992167115f9c409d38afcb388c6447542274a15fa6e8a09b88a8459b258ecd))
(k 7 12 0x4550d22af10cd0e2d726d7e3d4cd649351aa5ad3b58a6de21eb412fc3d56ec9868cd35caba8aaf192f52f63329282192af24ad73362a33632f90b764a5a788a99b854cdcf14c858cb4f125416250983619a95337a7855add27868a10c718f2d4dd4299192558832fcab9a8bf3264f41838c914a64d3c24de299506331d)))
(br 153
(br 130
(br 147
(k 7 10 0x11f15220d6311162a1106bd21a6a93743542af12a5984e91186ac5064dc1b46758c3542a50b12b6225e8bd63a1a0c645a849515a9b8634ea1a83579843255e5e95298aa22b4a52a4bda08bd4dc9d434d58890d31c95222a0cdd427d)
(k 7 9 0x25488a333723228481184b14aaac1a4889b562609512a2a13e89ac7c4da6a2c4ff1106956c64c2831623e86a962ab162324fa4451930a0d5e194791234e9843c9927d2462fd233097c274f2648d591a5488a46638bd7887d6aa0d3731))
(br 124
(k 6 11 0x18662d517b4516e274a2a6622cd106579456b9eaa104ec64fd4a82c4a92b65b11465ae7a8ad242950834c92b1966aac7a89b2759ac9)
(br 136
(br 100
(k 6 8 0xaf0ab21a7b508834eb344d841b1d0d4dd42f515e2cd275288318e8f26c2b8c73da559a1ed417aa64544f1ae95e254a12ba9d6692754455cd5ea274a0c3434bc5367d)
(br 120
(k 7 11 0x12a41936589dcb30be4355d4a8ae9fd068b0fa26c2a6f74d4e94d5b5355ec24599424d841a1a2857a7f1065fa6d62f510d3a92a1172f3e8ae9f4a96a89920c6d1064acb50d58b5c22d4a11675069b29aa614a94d13681149b2abaa69c53a274a5204a1a326917a4d5027b508544d28309b2467f458a10d29563d941cc534a8c741cbd32cd)
(br 95
(k 7 11 0x1410f2d5b6a4e5b5529d069206823c85f4dd42ad093a74f22053750b3426c86a856226d522a458a6cf54e850bd449b5d5a2329d2859a6104e97c93cdc4ea6ea913acd14a4eb54c621b414b4a8a4f37959f44088c9a48cb553a42496a82d754886a6c4ebd5628b)
(br 85
(k 6 9 0x1173b1350be41add5b0926aa093558bd40b13bcb5521aa9d8c8b150abc3d92f4c823e46b73c84cab463a7657a565a545355092f11ed58cb3454854c34ada08b115a50932b71621f4b6a996a32d7)
(k 7 12 0x2049915e6113a44af44349d97b345288b4d89d1855e21aa56bb54a29ae20434b1ca8c359a17c3368a3361a7119a9518e59489a28a53361a838c86b99a4d9625253a19a8b47d145299a7ac34a494966b1e462c44e8b120d02af22aa6c24545653490d594f6cd2865054d93bd66ea1)))))
(br 145
(br 106
(k 6 9 0x13b1265ea6c5293a24cbd4cb5c35d2624d21127194e90926d6226c932827d52afc4c5216689320e1218daeab049acd4a20c4ea3cb36688f20c93126b36b8711949697a8b0835ea5a9928a9a9f536f1)
(br 88
(k 6 9 0x131294598d216695308a8a826186b5c4c64e4c417e6186d05fa1cc5095b453c66af521a568bf8f96526aad1654dc35422857a2b43489d434fd42afc0ef415353af13992728255bf42b55678cd5eb09)
(br 160
(k 7 9 0xd74246b9561aea13d55a990a1166997ab247889a936f124e9aa86123c5ea46daebd17e569423c4a1598419370d3c478942b34c8f11ae7aa130d2b62f9063c536631ae5092a4d9dcfa2f420d36f12ac86a8516a5)
(k 7 9 0x2b466a847a8b707150cd59a992323c9e24d456c6542a50a1669317ab2490942485e24644259af1528c72128ca840c29b5ba32f15e8f52428c9ea61649a44b4bd4650d039d6d1e1336341bc59a3c5ae284335e250a644354278a944d54223c8378af6132f))))
(k 6 10 0x952b44e95258b5ccd1324a91659abc31863bd9662c48145a946692a6b8b63344eb5c8ca9506f10ad25457a76322b642ab09356871109b2c653a1fc632cd4abf)))))
(br 145
(br 132
(br 80
(k 7 13 0x10d26acd03b8feb12655a6691b8e91b5eb5c274bd2b50da08ad2f66a9b0b7588b1568b72a5195e8ad336aa2c61a2a527a685eadd19b2831c818091b31ecabd2cacd9a8944ea3a2049915686a955a29aa54451d103356691d2a4a2c6463c9c6384db2a03355e8fca283fcdd6e939652c66af5)
(br 120
(k 6 9 0x3e84da961aa91ea09b3a9dcf586ac451a746a89b529354cb348c96e549665950114516335ada02651aa58a0d36bd)
(k 7 12 0x99132ad29452d366ba3e9db54a29659089da084db5502bd19a5895218f4f0ee63ced5a2a5aeab09aa055a28b11548930e22053612738a4e429d6a8389132110a49911449ea7f28cfd089544fe519fa7d1414291140512434cd409453349d0b33f926d5388dd4a2a4693d44ed5a1cd0a2b5ea7f09d15ba0a6a857abf562bf)))
(br 76
(br 160
(k 6 9 0x5992ac91495099231e0211b58a8418636c98ea6c4368a2adfa324a12ae3a2ce4ea511e26e429387ec35922dc4abf5564d44592ab71625ea6de2f51e225af1518f123ad5908f158e5628451a0d66d7)
(br 167
(k 6 10 0xb3166d718e16ec727c9b2db344f962f51ea4593e63aac2549b909e223a9b63921334f523678885444e69b4f91d3d566c91ea1ac5f668b1475360fecd0e280a6d3e15d660be4db358ea1)
(k 7 11 0xa13c496a427ea0c31c9f64858c04a550c9c938a1388d53589f35536222c911e4dbc4e624f11222f11454dc848ca426910e4464f2f1e290b5506cd1e248490bc4ae0add15e29b3f53e3c4fd58bd4399063688dbc4fed7)))
(br 69
(k 7 10 0xb30989c45f4057a9b17a54921529e4668f52f91eab1622f4b18e89aaf49aa4eb17a91d0c734871274c731af44be02908a1d96229aa059a55c26d83451372152a8407f31d7af115260962bf09d5891b0c780c9d7aa14d86089b78a0c1263640a8450aad4a1d455a9427542bd12d3f8ab254bd2768a43485274ab7eac5eb41)
(br 160
(k 7 13 0x3c4ea304f12fca14088d98ea13c57a3c5aa46d0d3c4fd1063891d4ab1d929b11d9c84dc7426d925f9429f156509de369393526c4993e3b9cc9aa1a95b068a10d64956931573b7ea948da4e354f1436ae35452bc4fe4344b552f11431b518508bd4db04774ae8ad70c996a8a5b8f19aa4e29452b25faf5)
(k 6 9 0x4451d3542f53e4d5aaf10f53b8bd638a5334f54f83bb063aa111d4a9424d8a126c50c74c63f4ee23a9b638939b44d9fcc73f53ec9)))))
(br 141
(k 7 14 0xa32cc38966af8cc4ca124709966a12141318e659a2c994254b3726a5289506352a868649aac2a4a14f9160e2a52c4529626909d38a4c49a8612bf282608d25e84f9c4c1498319fcc70fe63a4d4209b30d05210714da8532c9024d3280cb51d32450afd3666be450849a864e294bd285ae1a4bd202a12fca0942a50a560850956a5a0c745997e55b5d1705)
(br 132
(k 6 11 0x5052f2c4a918f7315293acc3ea8c528a51f66a5b9531d15e2b5262a51151aac0f2a094138a94a9284b18e84e95a932cc4da8e22bf14107d51aa44e99b510835e95166cd622f1)
(k 7 10 0x418a52ce6e4b5565fc7431d061af435597e31de31110655a1a1fd456b859ddcd593855b063b0506d31e5a90a4e9c8830a54197f63869391929b97e47506b1c35273ed048e91da28cd19b1d63a1a28259c9caec766e13b66893578a36bcb4908f5476974155851ac6cd282f549ca4830c9ec24349d2acc78890da0c759248426d9a11cab6b9417ac45e299))))))))
(br 89
(br 141
(br 127
(br 69
(br 95
(br 107
(k 6 8 0x711364e51aa126a26a4068296a851acd153414a9d54e2155988de714e88d26a7150af4334a0a2238c74ea4d43f50142d051aa9)
(k 7 12 0x2349128246b34a9162508bd2c456d1aa14299a124fd10b5b54a1c2c4bd3f53a508bd17ab12a448a850f27122589520379a54258a34a926834942d51fab11fabd20a6a9625ecf41a53a284fd5886aa859a3f55d5ed94e223acd142d510a47542b1778a90a19ea5ab1136bd80c1c3a91a1428d122a9668a16486916b2349e9b5e94f11a54d0c468ea9b0ee910e24d9a562f7))
(br 85
(k 6 9 0x3ba34538a09a58eef10afd1de7eb2441d4e2f880a84eecd24a174be2547720aa0c060e1253bd3dee4d4214a1a19e21749996c74288ea378774cd05aea9)
(br 135
(k 7 10 0x27a5f0a94d842bf67a8705f42b1c9ea9c54cac9ea029285897c5291a405255e962777b8c90d285638792848d53d0c5091a10a2035d494df433f57a5253d4ac294ef430f2529254f5fa23543531aa88ced52d7)
(br 145
(k 7 11 0xf731c6a9925097a9b24f3d1fa7b8649a4cd639573b846bdc66b1e4b4328219aa13258eef0ee2c45952946b358f4f20220a588696acf4cd1aa255632d0d5594e2bd7885919454934710a996bbc950b1778a4ac49a1a491334e24ad948492da0c051a2346aaa466a7a23abd336ca7125a4b51db2bbc50c8db2a54a0a5a9ec054307)
(br 55
(k 7 12 0x9b2722264e690d57791acd0856a88d66952d714341d2a41c83d7e9220ea1d7e03051011fe4e52444869255632d0e2355df3d2860e2bda9c045297a2f4efb8901234711aa58bbcd24852a1424eb54a509a38af4ff658388d1c4a1aa6d514a2d85d3faa5aef124e2844a9654f5de691114a93d50b358ec9)
(k 6 10 0x1250d36540431cee2860e23603050bd235018387753deef1101838bd234b15969e2027ba36be1534f12b80854c060f5f828adc9ca4a821fecb0729ef7788cd3dca73f4adc9c3354e63bbd925b))))))
(br 83
(k 7 12 0x354913344f531449aea913d54885153112f68621e4f4b6a98284297a6f09918c669eee65b18a54c3de21625b1decd6487ea44588992c58a85559cc7899210a46b354211acd2a45897a5095305048b14e666b24f12d87e885a1cf4a1a261ea30c587885559922344b51aa10a146aac448a146b259ac7)
(br 76
(br 99
(k 6 10 0x48cb448877444d511d96926c53c93b444c30f32408e790f323509932714226cfd11ac587901202691de48ac55625a0c27b8ea6d9285)
(k 7 11 0x162889ee1e559e216c42c3cab32492a7af1488f10f649c3c3baad52f704aac501548d7489110d54e89554cecbd78911215921fa871dc236867e91154b5e1e25a88b5c49501549dd56730a94060e6b88715246b5e1e508870852fbdc3892b0764848cbef720250c1c2f4839a53677a1c5094387b5de2a3))
(br 132
(br 99
(k 5 7 0x5955b1aa56d1a66c3c2355a5899aab414469239399aa1)
(br 81
(k 6 8 0x21e8720250834a34a52f57e29450ac43be7a9aaf5e307080c8d1a0d7654047b5f8bf8885fce44d51af13343aaa542d7)
(br 57
(k 6 12 0x294b12ac334a96b8aba3a3424e8d6299a5288d0eb4111af1414235af0f54849ce29d2a5aa414f10eeab24ebf43d628524e404ab1626a89134afc52962275aaf183cec27663110bf3bd3abd)
(k 7 11 0x3548523552d70a18e885468a4a364e8788549e0a18a8d788839ae93c8c4f64f050856bc3c2727b5897a1deb1ac9231dc52c1d266abc53a12556d4f15a83d251b2323a2953a505651bd1af10a19ea930510e2c4d52928d6bc3d527f))))
(br 146
(br 55
(k 5 8 0x17a49d62731aa50cef58b5ccd050a1cfe1ae8539aa443a8c508a108950b259ac7)
(k 7 13 0xf1069468a09a5e2c509d6a89aa827146b3428c9d5faf45191d63b2435d0a18e85558735f885648a378ac43484f1fd3615fa7a1cd7518475929b6388d31c51cd59aa109b6b855ac450936c909146942a93f855ac4a3cec2fd626499a2c5532d2f4e612912b55d0b414d51acd15646942a903baacbfa4855d64a99689b50ac45f84da7542bd7b858aac6a8d566a84474cd50b258e61))
(br 55
(br 160
(k 7 13 0xd729e29469838a1355ae49c254759689d2b54307093284e242905234a156a1c429421aaa14d877a028d20b5c2029e9050a274fd4f4e2a5549fc468d522226d27a4ac53a2344792b1104accc4abf60e6ba1552730a1438588f14048d9d9a4405523c56264a144a90e4690a54a860ea3192235422744a91ac91de0ed1aad348405424a91b4310150bbd9ac7)
(k 7 11 0x163053c60e43c6abc5ae7f0a4ac60e6b9cc09578a3478bbce6cd03c60e2c4f16ba1443daf11398285e2829de870b1788a182c1c9194987858cb51d78b5cfea91212c4bf1fac941466bc43499aa183a8c234ef348711428d3bd9ac7))
(k 7 10 0x136d70d224c5b4d8f14883dd0d9a24ca112b2d21e5f9571110d52f71e2629925690f1625ea22bf4e855d0d9a1565fc4552731565088eac5e23bc7ed259216d232ac17dee2c4ee354b1235af0f549fc5089b2848d8789515a5f0eecd558a126d92c7)))))))
(br 119
(br 136
(k 6 10 0x54cdc63b24a7bc4bf14e4ca3a910de21a8b938c9638997ba6c80856a44a34c88ebdc9ba763264f0d458c93c51953a94808a914a245528b5588b1630d78b5c4dc399529d2b5564dd7e23a8acdde309)
(br 145
(br 131
(k 6 9 0x119475329111d548bd99850b5447542b1458c72451d4ca6c3c6661233b28532234f114946956851e29323aa145a94285aa28434af4c925a9aa343c4a145b5666cd)
(k 7 12 0x1421219da14a1528a11aa8566899938285aa64a6c6a96528592cd638690d26f2c478854a34aba0a15af0d1524891d49c9398f3b4284d94a48c9d261ee9b5ebf415c879d9ae1fa63c9c9d8459fcfd93a9451b5c3794663b368218ecd1564db5e4b01))
(br 142
(k 7 11 0x18e37c1c4250d2125960ecd35cde20e6aa2d4b3706bcd50a508852854a1526f24c54a9682152fd41e5aab0b128452963418686f1628b7e854917418393d14a9dcde12bf29e19a509bc3dd9a93133499374cd429da961a2f42a6764dd425e9bcada7aaba4ca584bc42854a2849b63845a4c49a94a1668c714a4da14498994950a917e8913360ec9)
(k 6 11 0x31d42cd1565f88b50a94a0c042fd9a35c2c4bd4d9ae5289b12637a259af114a22d2566afe021aeab2fc10aa509d96d3224d169193b25fb29))))
(br 123
(br 76
(k 7 13 0x2a478942a525a445e2445929102560e92c8d1a7887950937284931c463a55920be3ba3455aa448d1ac50e22fb252243c78a4d232ad3612af112aab24e7eb24a152c743c9fa5290f2f65211d495530f1525ec06462a4f128454aae22d7)
(br 69
(br 107
(k 5 7 0xfd54c742ad5250cd4bd1565e942a51421d4a5548574f6a15e83ba955711)
(k 7 12 0x12da0a3446ac411a93284c91271148c9ca0a4e94864c9ca926e22a517a5888d3c552234bd21493252956493743c83c8d4212650c942a4c5888fd64d3d22296ab90f11a58bf6b7411fb254d89191155d6c889429524655cdd4b1d122236022949a95262aac49afcf13263a2ac5e92648afcc97c9070c7a0c064653c4ebc4a10934e922bf17e55b14506469b0ab48aa622cd))
(br 146
(k 6 10 0xb10714da029a88d2857acd1529a8bf5897ad70d7588cd5eca45f8a12464ef917e2c491558b12a5e22fcafaad23a488d122559e2a94990f162bf5e854a4c4d8a90c231a6e4649c3d431d)
(k 7 9 0x1632315b11142285523c450aa5222ad2321b0f4dc7448d35445625e91d0ea245571154b5c4da3294a3a24ca0a34ab325f212b191261ed7e7117e55b14479263d8a1438ab39aa43d9262f5e25089328eaf9ed7e55a6e22cd))))
(br 131
(br 142
(br 83
(k 6 9 0x334930a939d1ca514a43a345894a48c1424e439bd9a488d552a846692ac90c92859a1fb3b488fd314e6ab)
(br 132
(k 6 8 0x1947ec3ca3a76bf1522a61e244b15f923247352a5424d21e48c93127a4ced7e43d23509c4a38fd5293b2f523468bd0a5589233b5f93b55891c9d352954337)
(k 7 12 0x2f4a12c46b87143ca14da7409b96aae751aea13f8a15189b1ce1ea91271fc9b5894221e4d285520a53faa4e33d0a5a489a388694a837ac60a24490922a555834c8c3566e4aa95420d2ab144710cd2e94a49a44269379a92652a86ba0bf1aeab26aa4a114254936399c6828b11a64845af44695664a44a59b835ca5a0c3c6a9ae51a84c93894109b64a1455992931ae52a852a99)))
(br 130
(k 5 6 0x294295424057a8b122a712aa48a2a84508e2284a580af516d7)
(br 124
(k 6 10 0x26217e64cc4e2214931632d4a90f17b4106fa0cb6029b1554b51a5f91921ea7a3828e5b9da9cbf122ab9a9334848797e71404de234912545ea9d92cd)
(br 132
(k 7 11 0x8d54a4ca3935b2af4294cd244b117a66a866a234b6ac4d50d5b6d1d524d0bd4f8a9264a1146bd296822854507354c34fd4d56222ccd6acdc469355954a10a8d285622aab2a74cd6a9c45f4854eca1589aa3559a2aaa9d05fb01)
(br 76
(k 5 6 0x7ed04f11fa54c04244e24f6032710d3892a4f602d7)
(k 7 12 0x2a6033116249e02276714e87ec0552a521a9e88d8090d10d466ca712553ad70d52f4e24a9393c42af412c676a9528f11414d51a214f125aa16a962a96b87317a4d51a6a9bd9b330202bf34942b11e25894280b540f1a09aa0c28d3c6cb31388bf1bc388d230a34a180af5361e33b2f4a10f12a52786d247eaca951fb01528a5202b2890d950146af446542789659089abc49aacb2199b559a8b))))))
(k 6 11 0x5ec8d111625e9aa574cd88d0c2948d1563ba668288aa40a14ed526f152a1a963a0ee354b192d0c869314963a1bc999eaa6462871d232cd88bc4a1c141bd5213a6f5e8a92144eaf54afd)))))
(br 145
(br 123
(br 76
(k 7 12 0x5e93b4188a2c88a44244a92f5e29b078a8cc795877b1c3cbc5164641528caae23254891927a20cab4ed054a10f49552ab0a992bc5371d1197e8f26488b479154465223456a0d3a244465fa8392a929cc9b55888d6c831469516e4dc95e2f50a93c4d6152f14d8ef0ce1cd5a9108523a93339013baa556d71254694325a7ab142ae5aa9a092d0ab255893727a9b8c52a65741162509e2234ab54c963aff)
(br 69
(br 160
(k 7 11 0xf123aa526a428a28b7879fa7321ef158bd488b343c537888f5b587ac651114b07a5c9c09d34ac57e2f4b10f2a57893131d290f583bc51a50a6c528a51ea8d3f592274549465bcb47abf5625ed372cf2b058afeae55d4216eb17ad6e3aff)
(k 7 10 0xf52f43d4a911a52bc6630f1368c83cc766e26f1d192b198c44668f525e34b36223357a484a1444b2bc54a1fb3126278bd5630705f9eb314de3aff19a5e8f53fd1a44426e1ea5aa450af44d8a97fa3c5497afd8e8439371d15650de288894d0e2a7ebd4515498ebfd6325))
(br 146
(k 7 11 0x11d09d23536bd13a13a9b4684da3512cd04daf44e8ff3fa359aa119a2ac789429b8eaa48e8469fa73558f122a9d2a536b11118e87fa344455650c75521192fe9610a69558f14dc448a855a564dd052987a359a28450a22445369d5e86b85b7fcac23dfe2a5aeab11e17a8d23d3a54a6d6261)
(k 6 10 0x5f064a230793a4459e3223e0ecd35c9ba3205ba4495889cd9a475fe2b48cb341de3aa96baac2c62243c949562a4f31198a321d4692f42f5e28d2c60e9b))))
(br 119
(br 69
(br 99
(k 6 9 0x2c4a119258a3a9112d47532469423f50d64a6c21d0a22486a3b0750825a99789a450c96c1cd2a16a850e5a6921447686a164bfc3c63a1a493275aa41d1a16549c359232433b5483a3542cd)
(k 7 11 0x11141c83b343fccd2866e0a9335fe9321a7fcb56e25ad51e26a9263c67643542a514a1fc9546886a85622a4528d296bc5aaff1e250896bc51a48452bc41ff2146a85aacd83ccc2c543868d50f16accc7ed060e16264c34bd880b54f1a5c1e92244f15065a2022c61b2f20a53e1b430526670d23a9d5889b29499b35ab075095b1aa5051e4060e9b13a8e864d3e1aa52462327))
(k 7 11 0xa92c61ad70c9234d566c1c435ae2c4d51aaf112d6aaa42f4a16ab34285626183a6c2d91139847a0e9b08d3547383cee662a4914cc9c334d7a594b050c150d5b866a84bd83ccc2c4a15b9af250b74fe3a4050d444a16ba6536a320e1424892624533070998390d41d9a5b9d8928789a4a0a3a734cbfd56234a120e86b246a90d445932508d398f20ae46c1cff11139c7592484a1404ff0e7076aa6536c7))
(br 127
(br 69
(br 99
(k 6 8 0x3ba348ea845b9561dd1b311072de9212b4f96c14388554c9053c5621a456d254695542d506986a3a494a1c74a09430d2a91d9889525ab12860ac920e11a951926a90746a84aacd)
(br 147
(k 7 12 0x1314dc17a589ab0935a635b26e424c92c6b659c4288d50cded6530bf1624abd457a0d0c96882d6d7a7aa3c96a6a4b56219269192bd4d8589a4bd5f8b17aadc134835889b954c20bd38906b17e8a4a5ad525a7aac42c666bd9894126282ccd2a4f52d424262b196d060307)
(br 135
(k 6 9 0x25a7ea4b431623893624b434290d2133152501495535714617a58d6cada145faa6ae870956495224a78a34952f5362a6120e678bd4a19dd62b7)
(k 7 11 0x25b0d283070795e942428a1669530926a6695243531ad83f51d42aa45faf4469fa0ef4954c166e11a649e34f10da7a6e551365883ba3446ac4d52f613310f1a78a92c4bd9bc156e09a4aa344d51acd14278b545297a6a87eac4d538a6e2c52a550fd468692357a3d4fd5884e92a2deb6cb55252bc5ab310697888d548f16a8988d2bd4b4789534958c160f33))))
(br 99
(k 7 11 0x1093f5062646f4ac1c50962928cd354b18485bac483b54839a5325b18a2dcc514249b34b72b1014c856d22991851a78850a641cd321ccc28d56909080a15424fc7978a65aa08d92984a092541d0d46a3a9964a6c1cd32325054241ccc54cd04d24c5093c40fea12147330ab484b351a24a85157a08999e662c5046a84aacd8e83fa444a887a66865253b839cd62ab)
(br 81
(k 7 11 0x4ca12b7212d71af0f080a67073788396c429525516e6ba0e6b4c951096870c53496240469101359fd1b0713911acd20ef1348f12a542b784cec789528085492b338382aac4c50f146adcd7928bd3f46b94983cccab8a93888d2f6936527e1b4ad2f46ba36af018486297a8d3250735c852a4496ae87bc5329b)
(k 7 13 0x41c9b27741080c1e764da641aa34c1e765ec2415a8d0ad46962a10a6569490cdaac060f3b26e1235c24a8d84adc212a5a4c1c6b879324abad7492560e9b0588b14750542942a99b8912a4a115b095b8a514a6499a692341d906b183aae667f0939ae156d7929ce861572510e3b89b6bc24334435494c61226e4aa96b96eae2ac9b13a0ee5b54a64958a95592b588489cd37251ae19a5b95c256f0f))))
(br 131
(br 132
(br 128
(k 6 8 0x11a2144da34695ebc42768d398bd78846a2dab271fa5699a11a5ecc5e2335ab0f1aa5899a56942c7)
(br 65
(k 7 10 0xf13544e91a3f562335ab3b0fe639ae14a354b1aa9fb3b39aac294cd9d8a53547eac4e6294479e24eaf498ac64e8b13b5587899b3b1cd16334fd8788d3f4bd33409ab746676f1518cd63d9463891468915289131d320d28888b2ad42a5668aa94663ab44e95a1ce1a7ea148798e459dc52a856214b3b35c9d9cdab51)
(br 56
(k 6 9 0x21a4ea944eb548e99a3344da754a1a4855883fb343f8e61a5169d6aafc07fb2b354a0fe879169d6abc4335aa3546acece621546314cd355161ab3b24d8e8d1e22c61a136b14e98ea1)
(k 7 12 0x11b0f31ca929624d5215b330cd9997b87d1d376d0bd334ad99cd43553a4c51a2755b271aa22c5499a7f559e246d442c463a8450ab6661aa2c517330e62948d2c5e30f19ac75b93b0d598a2e4e3548d1624351a6aa2c51a1f47549341cca08bd5350d3f5626a8a52c4d51626aaf51198a2e662225eaa250a2e4e23466aac66a858f37))))
(br 153
(br 69
(br 102
(k 6 10 0x1c4a91e4eb2f12a508c512ab7b29a4889e215d42a50ca4e86978af4296424d4628f32d78a3438852c35422f4a4cb5e224ea1908a914a3f888a917a889c662d5)
(k 7 12 0x3f5114148d2c44a84ac460a2a4b12f458814d3abf3c57a1e25fa74bd17a8d6a9c446962235aa9598a6c445aa8694d4650d7890d3f44a9542c62305938591121628d3f4b3371567891a4d0fd58a0c7ea5662a51e2628a0c9c550832364f313c562f5))
(k 7 11 0x829423889941d147a8995286f669aef11ae66b5439a1a1cc3898aa3788cd639aa5045499b0d0cd3f8692648d3c8234e26f52bc466b54b73b07f9d84a9cdea0d537b1c9d9fc268614186a9bd2a73668444e6b721a88aa5aeab111669621d55249ca94c8469cc589fc46b1cc21cc17b31334dea30a1668bda090d589fc66b1c3c488aa4cd3f98ed5388b11aa7f28c5198e99162469852a9b))
(br 76
(k 6 11 0xa93c43d4a578d2c86a0221a55a6e3a1fa83255ea2a47328daf0f31c6a93a1062b4d5a4a025b1233b2029b3988095a9b638a13c49b906550d5469422352252d444798e4b4bd788a56ac051727)
(k 7 10 0x27416d52731ae4d8529c4b625442ac4e611a4d8714054a5b2024a9cd530f0abced4b5293b1064ad2dea52cf12a49505ecc5e3014da8cc714511a5896552bc69626c888a16a9214b51acd6392d14a25562f123421aa54aa842c5e250cf64e11d17b31388694a86a8d55e9543c57a46cc6029b0a15e90f49c8325562f50792a5e21519da0ca8a546a9e3018790193a96828b))))
(k 7 11 0x52ccd2a44a8d52c5314e93d54bc41cd3611af154c044353d4c5e3331463545fd5786aa435a8de228e0299296558ab43536274ab7a894a348e91aa9256d50d6b178c946695a3c5522a49d1122c5eaf1202d5a595195838a4a9d1630d11a40562f14d88d19ab712b4688d80aa55709)))))
(br 123
(br 76
(k 7 9 0x1e287b5c3c62a8cbd46bbe4314a9558ab5050d455922550d78a331d0a9558853143dc9d9209d47c9ca978850cdc7ab2464cb61a21a92d641e6027892d2bd534d12d6494a10b2d3d58a2bc55cb5534117a5bca61eff)
(br 69
(k 7 10 0x10f4642462a8d2c435e1ebd1192355e3362a3d61ac913a17abf43d36578ab2f5ae4559af92924aa5a9b8ab24f53a09372fcab0ab58935509e35d8a8f1284a0aa4b12322c64ec986c741fca92dd564b496cd447c9d7e49c3c4b1aeaa66e284a91ea2ae5ab118e5084acb562c98681c6babd54c2c6bab712a4957a14b4158d0c5790d4950a7c96252aa61eff)
(k 7 12 0x66c3435c98b361ef919a49952285931d0ab20e5a788a99b8a925ab13261a1622a5f32d0a9a0c352987bfc19aff87821eff669528d1fe8eac5e22c4f947542334a95590d43cb12f48cbe41a52d58894a3446af420c7f5ba86a0a52b187bfc3fd428c8b178c74c325)))
(br 127
(br 135
(br 91
(k 7 10 0x12d19a9689d19291256bb111422746392958974c32512220c870911a6ba776394654a643f89d2a4cd19ac72386acee1a1c44e97a6121a4e91aa913a46b36cb090d54ea5a5e8649630d9386a8f5589741c45293a6958c36ba13479295528b)
(br 81
(k 5 6 0x31444d44869133719a3253612b0d4688962b1c42512163512a61ad7)
(k 7 11 0x4151140516a0a4a1ac831bc11e827f22e4e22c45c95ae435014443491a589aa8b0d5a6a23331161624cb148d55d046a89b22d2a235572563d0c16d5228aaf22c55aa4ee1175115e45aa2b3aa50e49450c24992124cabc8b0a19b85d434be3724a5051184866c24992d91e4e2c484b344e99a5b22dae2446a95a9904d6496295095649623553a2759a710f24c886a65929b0b1335564aa358e7b)))
(br 99
(br 100
(k 6 11 0x2ac5091a0d34315134ccd2a6f050d7cab20ca1956afa563a20c7115178a4e66a562211a831ea9395f66a561a8b222575278692920c958ea644899a514553361a2873f49e3b25)
(k 7 9 0x132469a44450934b14b123a8891a50b343f9259c9411ab25938692359a26442b1442ac423516cd55cb449e224e5275088d49d09569352dc4a9229688b50c9d630511a4753211d4a9fc0def58ea35621424aa3a6912ad52128d668254d258c458af1))
(br 87
(k 7 11 0x6f4a9063350d80d0411a8383ccc3561b2523a23486b56a29a93328a99b5499a35521414cd09569ec4249923c1e4f3712750893a7254a86662f49baa480c9d162a41ee6f2784c1426f1d4c8a5334a926539a089d174cd35450e7e93c764a1ec11b073fc9e12f126e93893a84a5a094749c41c1c24ea13d91737999271278ea1a714c84767f67267474dc1be8626e573dc9e4ac9)
(br 81
(k 6 9 0x2923c64a41a1c5fadc5f8e24a89adbc7f41c1c0ea8b5fb5c968a9508a98890943444a1b11a88a925a334a9888cd509ecff3716e6b8d74e4cd2a66e152874260a1bd933f)
(br 69
(k 7 11 0x82882d252d445560912c49a3893d7eb71523883c54ab79fd060fe5ba0cab4ac1c788b755827add7ed723a2dc868a588aa60b371e24442d9430d6490182855057788bd82c1cb7418b5c1cb72d6a121b5d1418897b059b8b720e478bd274b15b9a4a4a5a1c47b5091d5ed157f27)
(br 153
(k 7 13 0x1053244764a23b25b9bc43c5ae5260e6f20d37142324f119aa128866a865a0def141552274a52a50528f0720ab74996c8284451db9c9d07789921425895264a0b2719250adca3c1cb649c1a6930737878953111532d08d3259a20a88c2552a19b9ec4264a4b4cd0f6a99b96f1522226166d24a891154cde0e2a4cd192549494b511669856eab)
(k 6 9 0xc909b295530512266a1a8e85b9ae6e2c4cd475e224593251415660e4796e474b13d87b444bd828224b641c8e99a7bbddcde309)))))))
(br 131
(br 132
(k 6 9 0x296a30f1275f8ab0a95798e31c7f93a866f1d07f2a5e213abf13a66bc4e231cd51aabf2ac544fef1419155446ad54564a9509e25591c8ea266f11)
(br 153
(k 7 10 0x1aeab324a98ab356630f156639aa3d4d7335e23c4335e2d738845b34af21a78c9d062ac8698ec918e6ac3c7a99af14a8ad2a2aca4ecd9bc445055221c4aa2c6a838b5552af10f0d24995e6f4aa6e62282af2f4535599b95d4ac464f05)
(k 7 12 0x11d1e2f51456a9e286abc3255ec709d15e4d9ea6bc44275af05b2a1b0f15e2bd8e9cc9c2be2a86838b5c80c9e0a0912ec563a35454c541c5ab651ab018892117a468d74e94b0f4e42c58e2950587c36828b10d649e2354c93c55e048c56bb1d638af31cc9162a0bc64e122349ea52c44808af1aad73d6ca86d061e99)))
(k 7 10 0xcd2a5566ac441bd6224a936a9415294d0c294b3622f109d4c8de2744e9bc8e2a41bd522556ed50f298a76ca037a85aa55d64559ab111aa4e8d54a51a559615051113b313cade66f92865b9490f1a1abc86a2e8224d112de1305))))))
(br 85
(br 141
(br 107
(br 88
(k 7 10 0x429230712215a852b28ea12a15187325c1026718d42a3a1a34888b624a5b43d2e50c3ba553a9b08923dfe1bc6b0de890de9524a8f4287313b3311da1c3c5b3b880a650d16c0df7b7bcde22a9091918a192591d243ac452e474ad2128ba3c434ea4495b1110947a8546ef)
(k 7 9 0x11651a848c9369d07310a4150950a8d1a245faad142889014d87fa0e812443391651a850146b34399461cca3918429cca37f9073fc7b9fe1d4777ea366a434fd40477528839fe275fb3109a92bc4a18e87bcde22a9))
(br 127
(br 119
(br 99
(k 6 9 0x132ad09934b14284ad15a509f54621442ab4c1284508856295a69a1d0415b29468c511a264d2ada0a3a28563230d250834a3a9b28646c9)
(k 7 11 0x9120ea3111475073990751aa43c4f63c65245c48e421a5fb415284592992949a0a5c4d943171179a8fda0c1d1ac128278923102934b91110b070b697518929332d4442049da36824ed3307222a0a3aa73989911a4e9fca59e242a224760ea334b147e92e0ff070fe7e943179188f15b1120ea151ac45387ec1ca714e8b1427f10a34a5e860d28e8b2cb4fd474ff0706996a5e46c9))
(br 83
(br 161
(k 7 10 0x43c913243148d298c69d0c53b8c64453a64a5c3051131860a4d118b850532cd1f23e4a57eb04b111d282f962a74ee73142468b1325fa8b111284c24b8c12c672202889e4912859a10c3e5426324423a7c9e58a46b36c6504a14453a28592c7)
(k 6 10 0x3f425aa0d3ceec51820a16694d1a0c112ab13b9cc857e8f1214cd0f1504854453a736283050a304ee7310ac74dccc608c74d8ad88b31e0ec17e91a29e7712f1710a66b1d8a93))
(br 95
(br 139
(k 6 11 0xa68b1cc398c17e98a930234e6534e952234a945850a3444b14a9518a10cd304e645a4eb65f1294d59a0ca3b9cd6213a4f4d9fa1cc42a8d5228d8b2512328d5228d8b01)
(k 7 10 0xc52a54615280a8e0e28c937bcac4ceb6244a12c4fd2a686182589555097cfd073338be80aa60e334fd2b6a97ba2c50cce11a23692525fa2764b4339845d0c469521fa54d0d174918a6099a54c96ae2a5011fa11a852758a54c95ee77))
(br 131
(k 7 14 0x26645a3c62a4c648ce4598ea10ee0fe3398cc722d421fac1334a922d1f4918a18c8b139334c6c7508f916211a4d932c71324d9dd5a47428e2eb10ee8b98e8d1463b98e9962cb43c58a93b68b13245898263a6c318ee26c992347763ab463858a35162347f22c9c99ac731952a1a497c282fd588cd282c590851b15929508b7c87f28d6226d8e2633b18e9dd0428cc7a0cb58b01)
(br 77
(k 7 10 0x2471703bbc666f7202304b13264a971054e48599882c042658b412344b90b1d91b1c5252d255ee6389998b173dc9289d2158ac749cac4e8c1274e6304c91824953a649fe2e2c43ea2e1227ea164ac94b84c93c910a0ab6225098410ac1929413e602452227c84950230d051162a743194214d2a4e4612fb258f43)
(k 6 9 0x60a4c2c4fe0a166a358f4324a56cd4a90fa274d21f496c9463c044e98e952989d3c42752e7d1014852e132404f34163b3526c50b19a95204ac5cf7519a58a8f))))))
(br 119
(br 132
(k 5 9 0x49a3449946a5126c52c408525d058a5894a10a39b15271d26e314c749845d37629f49d2b54711)
(br 142
(k 7 9 0x2470713a839073f51154afc4ee4688ac429e9da149d9ce0e0e6bf29dfac912245d464454114142c5d522147f22e7b94e8b10db18a7a7a5c7ea0e2fc89889cd92a512341d3a3c4a5445235484cc8d8e20f235889731cfd09363c1d929b)
(k 6 10 0x3f449c5c4ec443260e639073f6829282c6033b1932d13b118bc8c4994960992888499fc1f5ee8394e3c4914862e730fd3dc839e317399171fb4191b04838909ccf1868a77eb2676a5)))
(br 131
(br 77
(k 7 10 0x2661f3335389348e025b2462b7174983f61323809fc475924758230453a146090a631929f13a47523609de92192a0c8d1722e5392b1d23a5b62e40646cd968c11dc48a9d0118253923354f98096c0eeb14a94e9d093538914ab267673066be51d14f351f22863ac9a194119af941466cd4c999850b349507966c06464046298264a9d26c7)
(br 102
(k 6 9 0x7ca3a8bcb428d8a29c62c5c6294f1d96831cc651cd451c75437719232446542d59192d7c8a9246c58ed3c4a9f240480afca72551a20250afd520a760c7410aa760902514a380be58b3b)
(k 7 13 0xc70633eb24a9182649525f18264a3c548a90be4ec9a738bafc951263f4e6a7077a791626a5491a938b81534f47818e9e8b9fc8aa2d421ccfd53b041425398e6a7eb263a1353f953170a13b91d45a2e53b04c99da9418e51cd5423152628c938e8d52c4c5a79493989f13ad511a8e94a80aa49a9aac711a549fab1246264b15392380b167709)))
(k 7 12 0x316c6cd1527e982649372327eb254a18b631118c98b4f66a3c8b8a922d17268fd9284acfb374054a53c43e4a80a349d8e609d889ce66a9111998f94449f2348b39b159abf0b1304cd204a9b988548d3e476564cc638f94758293a78cd4744ce22274775886aa4d8f4f4a812263b369e9324a122cd8bc8e029b)))))
(br 123
(br 107
(k 7 11 0x222d5091285014d91a44632cd222a910f4659a43cff4dd1907d9bc450154d0411a6aa459a44450a231d54c94475524e88393a9b23a88aa66620e87c7454c4496c05320eea91532d14654c74518a38a95187a343b8534d95277a764ab1)
(br 77
(k 7 11 0x2a4cd88ccd171572de662de2e830ff11b313362f010f51ce228b8731fc214a64f2a4418fe2dce681b38a128288a3a851fc3f50a5b9ceb72521e3d62a808b716f0f16f01a085896e9519a9dc062e31c913d42d9ea66d047aac4d54764b2b1111632516f17988b114588c963aef1ea3f49d8a4a7697311326298254834962951ab494ec7460bd6822c5393344c51a58bc431b54889aa66b1e6707)
(br 127
(k 7 11 0x66b143d5fa3358a285528f0b71ea28cd2c5a08c5234b192829b14ee19a8f11ec50c94796e629a43151e41a34478d2b18b88323ca92dc59e5a7ab149fc963b2b054a2c419f682066a16828d0ceb19289d1527d12540b3441a949c90166a96325257e98a6913520c42b164a20cc580a3439ac62e4c537062a149baa4fa2843aaa4b145d04489823343aaa54258c963abf)
(br 157
(k 7 10 0x3358b11454fd1173358a5b8c5294ef2b24a22280d0420daa2de03175293513a2c51630546c524ab77a89bc45014cd170b72a6232566afc0fd4862e88add4aef09566841a22cd3d6661e29bb145b9fa77a968307)
(k 7 12 0x2fc3be23252223be2e504998ea94568c541847c95179597ecd11526b17959154942c64b175fbd42fc3ebbe223bc20d3799a4abf8e91112a20e670720249501499019698b88afd9a314fd12a1358b07119998609f48b081304fa45d051726845d051741891304b192afdea73)))))
(br 119
(k 7 12 0x4151135cff018a5ba0c1c78a427e88d0f1629826996c5dfe2c5aea324a2c475494b707d1a56f2d7f853265ae142b725a0faa15bbfc8894258b5d473f1aaa0a4a41c929322750764a6e3a32494aca8d1826492d18a56942324d246d2e0f41105434d2b112a4e485509625252d62c75fec7)
(br 127
(br 88
(k 7 12 0x4dc418833bc1c3f4ce2a4fd8ba6e12a50a34a910a7abf60e8b069479362650905ba4a5b256ba5c1cc9710a5089ec95eb17a1846a0c7ea4a4950909d24506fd2a6aebf3389707ad0ce64ba34a96bc3c2451a62a6e10a3d52e54cdd1e08b2fd2cf12142151e7e98a692860e22487a9699bd4850cea110aa96ba8c3b83ba343bb142b48920c9534bf60ec7)
(br 142
(k 7 11 0xf50f55bcad1e255254d9ae970a15b98a2867e4fc8396e8b25709b2a8c5b8fd2a477116b75f83b97ea96bc3c2a5163b856d16bf5b854a84f59b8b72a5af330cd4187762855cc331133213045049949686c94d92d085284956498b414260ec7)
(br 70
(br 99
(k 6 8 0x8ba828498a4259a8305f214a1308788c3254258a18430c95829b0a1669e256d492aa4850956a0e6a184c1828214c2ad3168307)
(br 160
(k 6 9 0x2644250f6bb3424d1e3b87d10751c2542a905bb3439aa61e4a50115140542cd0d619c849ad42a951afc4782de930f5f8974d845cce0ec120e1827717eb78787886b66c5ca5c1d4623c87a6d2ec5)
(k 7 12 0x970f56b93383b343b942a91494948b99b290835260e8bccd0151845d22a4ca501334a4aa61ebf22e839514a533a490745e02c1066ca61e17f1712a80c1d4621e9b4bb144167e2fd16434b708582cdcd70fe3b8a130517079987325c4ab343baa4266a593d4648454cc50187afc4ce6e3c50780b043f8cd1f4695189b4bb162e292808a14059abf1464bb161365)))
(br 52
(k 7 12 0x63ccc31d6f1705692b174256ecd17e4db04879460f14dc5d0941d8ec5080a6d8222ca59367a9e250c5d095ba947e856a6cfd60c1431cfa4dc2dc9b63c1e66c907f25d6e2563f52da18809ce0e99639430f543e968498eb7668ad11e1f56e4d9faa5608a112e4b50d63a6c6390d3352a2fc92a6d3ab70bf4e94afd6482fd6f0f0994256e83a8c8492da19099590183b1d8b41)
(k 7 10 0x204668a93358a99182a513a42942c9026a958264942334a95fa2c6296e2dd361526711652add7e09966adca96bc3c5b86498b17478a91fa6288554c5c50add7e264c910a2157e56a960e2dca96ba8c6695a1dd8a2b480a860e15a60a049695a9914242b2536c7)))))
(br 131
(br 99
(k 7 11 0x165649aa3c501a0864ce455eda4acb62e305050349853b111493eb24d599860993410c239a663a9b0e64e94224d116291113b46937392b62c6925be227356c2453d3b21420d6e62c452a06199a120bf654cc4488906d55693311b090fe2a91b3b07d1e47f2048d2fd3d4224278a64488f240933110c9444d5998734aa02850631850680a8536cd)
(br 135
(br 132
(k 6 10 0xa92b41dd1a54b5c9b1fa1cdaa668a15488d26ca93f5622221e2a32a48ba0d6d8a5f19a3356e13a9b0737a90afd58a0ca0a622b4b1a4878d367701)
(k 7 12 0xe6f5136254e6cd25a5bb5c39842a967722e7622c853c44e9922544abf5621325f629cdea0c2429e2609528096c12b1d549cd3613ab706f5b8775887d4b602a96bd041de76111b78fd2c55278cc5360c711668549630d058d3553116b82fb1498bf5eb33))
(br 153
(br 69
(k 6 8 0x13b304234d55f96217d8b0908d26242bf562102588b17897d8af518a5288518af50bea19a81ccd2b73142f85f6296f2f8889512250afdaacd)
(k 7 11 0x16260ce4851926abc4a4a6ea90833790a20d362a4789de76a51e24e4853c53a4ec7326ca494d889425f54c24629829c84d27683428b1315e2f525e469aa3562e31b3437a22429179d8ad11a88b14418d250ac61211a40ab418d5ab119258bf49b8b12fb15ea10a3a98c648955b98a691eb5329a2866a8d668cd14222aa466adc4d4c654ac5aea3))
(k 7 11 0x17c5898a9919a8e9ea7d041d9e763f4c518a9918a7d0b12fa2dea2c458a65af4113b6683c65ab72c5ae4b521276fd7ac5c314b12f9068085099a3d511629625f18a58c046e33c247a8c5668c92c4a912ac51e254a9682334a92c4668f1334bec584878a94429e217c850be3ebc58af508d7895208d7897d8b092a21427f236ca2658acda7854842a34a958c25af57))))
(k 7 9 0x4047aa12ad24a84a02cd26c3994652a228eaa43d52252543398994b8f5265462b49d25d3626c9292a4c9dc98a130154ac44c83d62a39ab5223c53a1269b1230113a48827683654f532f56684a9dc2368288c0552b7))))))
(br 119
(br 95
(br 127
(br 131
(k 5 8 0x33450982306828d19a54942468cd34c74a523a2148d11aa120284a06cabd)
(k 7 13 0x112751aa812948d06214296a448d0f4cd3c6ca1f509449a41292dd3d2527a9492992d5cfa53c52902468d35784a5c445aa4d496942d520292af6a64b4a14441165a50a2281135508cd29a3448942d507524e3a13a816a9310d73946af70ea7081234694444290246af49e5386b1022b4d260cb4468696aa3aa14441ad0a46af46e14a40dc44690253304252cd2f5e2369a52f17))
(k 7 14 0x11120e92af44997a88893444bd8ba947e8fd3aa2234858c91d3dfb2d234694458a6a850a4688aa43f51138942bd4d86b26c444f17b9f44997b1752c7429e52354a0a4ca126e38939506c6bd8b8285ab1706950c761a262acaf45ec8d350919694252c760ecd09312650cd51a24d4a102cd2857a2849318a6929450af63a18a7d274ad2f62309))
(br 120
(br 94
(k 7 13 0x1234dc051d0236534f3e847937298b87d53826e9e7d11e1fcacac2b29bc974dc5c4d44b8b765988fa8ea9cea0fa594d32d47542ff2729e8c54f66a26ca71623ccd49e8a91e54e4dc74ea4d5430922e1f453ca420448e82714d88f26e7294c5e024d51d8486b22e41e669ea3c5098238a9dfecd)
(k 7 12 0xff44445d294693511b296b850cd5296694a4a435c9a6284db28d78f91f594a19a85b12e6b90e6994a34a57fb0450a220898f9428d11e4a5394da74428d33d7f82dbfd2302da9c9ea25ff1f13786c447fa224453584a85ae29c8f2871129ea1a863ab1))
(br 80
(k 6 11 0xbd096a4aa0af4d580c8c80a22d70b12f623091351bd1135c4da1a83c8d62111adc2421e6e91c1d7b1d1654057a3051d16263c945ea4a96c0646ff)
(k 7 12 0x304bd11d3fc9b35d6260926034d051731dfe66886c5daec1968ad20e8ea6c6295a41c8731d36ff20e14f83c0536cd5ec8c4d9ae24cbd1525e8bd60cb5fe8484263a53b1435d32b10a0cb5fec10a94d896bfcfa53a12bd3a88e88d7fb146b92d7fb04b1058b152d7f884a04c10d591c04b14daf64a2826a82a4818ba6d7b234350917a20491404c115a505832196bfd9a97))))
(br 127
(br 95
(br 69
(k 7 12 0x4747d102cd2f41431d6091d3e5116692933455cce7b9a57b4313a1f58229d9241c3c4def7102a75ea6c35d42284711f41c501839ee695e8a76494304f9cc1c27b5d8228692a031720307139c3a9c42942d766a344284f6087b9a57afd11e17b438b8751023aa245ecf45e91b018382d8ce750ce812354e0ea5edc5ee50475235aea9)
(br 139
(k 7 10 0x12b29d2513d11b556697a7128e35ea6a78b2cc52b406f6a925a9ea4afd0fa1d466a34a611a936094b28280a22cd1125ebc42626b389295064a2f6028534b1454942214a12f49e97b6d3888118a691928516da3a7aa1121a3a7a94af64a23429af6021aa85444bd53a6c989e2276222a54215264a144da84bd92850a22a93054e1b47ca22cd222a90f6d712650b04e343)
(k 7 13 0x234a926e920fd2f5364e68307286f738a02304a11522a5fa234c51fa8eaa49b4910a26c529fb41279c4fa1fb470c94689b4083549a7e93cbd3ea5c2049aa358220475549aad7928549d4812345491a40a1409a752f5522458a33587468ed4f530de1c4fa05b348f6499c52e41535273412caa49f434c260e2a45e8c1314a9a48c1929f5ee11a1d5527d26a54c95af2b)))
(br 83
(br 100
(k 6 8 0xa6bd0cd5ec1d1f0811d4715ea6c3354226c8d5ed0c25e3e1cd7afd095245e24b831a0e5b2f4e6c5)
(br 120
(k 6 11 0x244d74b51d1ae96a3a751b436a6c29826d4dae8d0a13883ac747d54936c10668fb4f469074f5520e2c1a18aad4c634daf40f3535e91a2f52d45d62c5)
(k 7 11 0x1ae5e99a8d0bd1d582a918e8b8468eac5a99ae182c78fa863f43a91ac517a60a4a9b35c628bd3183aa6d8f1f90a5c17a792843c9cc3e4f24694289a1c3c21c910e2850ea38a5c8fa349c91aa1588549d48386f25e86932844598e1d52f1f6082a69e5b43c54a857b05)))
(br 107
(k 7 12 0x1365b24a97084ab50a11445eda9294cb68d0f11162e25cf1849320e317293094966a202474e29949686a112e2827d4143a96245c8b04d4a69292a027d46cb4b61f446a2c3c91a4bd0c4952efd3490507d24b3550e3a7520a26d438e94b48d259aa3542c1)
(br 131
(br 100
(k 4 6 0x31450d422c4bd265374914295)
(br 120
(k 6 9 0x26c95316829a834cb450a360ac111a275364058a4250150ac4468e28094f424d66288b9176516222ecb494051e212b11539eaca7129691c0536bd)
(k 7 12 0x17a59582711825893656d248ea429508b58a820cd8ba13655ec046099a5492a8084daf4c111d6097a58838af48d669534923a950e254c0646a111a4d8234fd2a51e404734e5366f10a2349b9ca856211a8b2024051e4055a4a9bc54a858208b149594df394d9c4a125a0df439cc057b05)))
(br 77
(br 143
(k 6 8 0x162608a92160a4b59217a60d4de28715a9286d3f4c52f612304bd3ea5c5e982828bd64864c945e9f2829f52ec7)
(br 167
(k 7 12 0x1a44398ebd22e63a14608548ae8b9c443c057a304bd63c142022fb1e964282032d2baf552a1085438950fd91c962e1252baf58ec90714057a6098a24a80ac496942c12521fe02bd8b8b1142c10e280af5eef10692026d1c5624057a1015e9f4ea162711095e8fb0150846b040da7ed4cb650ac41625bac93d4a6461a47564af64a97)
(k 7 10 0xc53242c478992c534847ac480b04b72d1e264913110f725d6240582a11ee31cf745ce2808c992af443c5e9be2e142571bdee20242a845eb2424a635093d8e1bd2e0c942a2250c5c305e211ac150bdc4694264b1cbf43)))
(k 7 11 0x6499c508fd64b1c7e8c154850b052a56a5c1e21e23b4698a54d5d0e414f118ac9338569828d3f4a90eac51255e98a634b8495134721292a5c50a4a388711fd623dc92a5d833512e78a0aa90fa2f4b11ee6978852cd31764b16568f))))))
(br 131
(br 142
(br 80
(k 7 12 0x14ec93189e8724484b348b17e116bf38a6c2f4993249135ce22c4c91c53606f4daf46bac4a7318bd3cd0c1f58245d0923d622f45898c58a7a8f38866af4b126843a3c4899a5cd374398d4f350ea46837a34756086690e4dcf57aa9)
(k 7 13 0x4c94e29d26c530453af426cde2f4c131526528399526389b458c5a0b04b111e1c536bd91a341bd6248c6f2344a88753a4d8216248ce29b5ec1411a8508b425226911a45d0929d229362845ca73a89146a155222e4491a690e6936093b1527d4245067717528a904ea7b414d9c57abf11e1c5364a82c33b9a9fabf3142f4e29b2562e4c8c5122931394388d66af54ec9))
(br 130
(k 4 7 0x45c8b05b272969a4a145b04b1)
(br 124
(k 5 7 0x18a5897a8d1525eafc1c57ac91825e93b29c5ea5b175f89545c5ea9d92cd)
(br 139
(k 7 11 0x276a518b0935ccd19a335014daf410191ac5ae26abd66a841374324d4a142d7294cd9a93562850c2450b5d624d4a53340e2594b7394853180a6d7af10c5848a16b90935c4ed42cd0a1848a166838a85ae8d9a880a12931365491a5b501a0a6b3b5287124701276a50c54d6762caa0c05370904e52138d95369ab357abf25a5e84d92b3b52890a84bd4d59ac9)
(k 7 13 0x324b11825899269214998549fa78d04b89fb331e365388549e34180af4266bf4982029b60a2e761375327d4f11e5f8711e3014dd057aa5050d0582588a14cb5c6489f23490d941f51b015e8bd32464acb3518a2f4c590a325266a8d99b340a19aa344fa957e0488e6939aa358a0ad9aa856226b371fa9a9373326a1369d1fa4d1e2c5a09635b1365098a284f13349b654057b09)))))
(br 123
(k 7 11 0x1112f4788bd1625eaa4c53f66f1d0c9469fa45c8b628fd54880ced2b0bd8ea229d9f42fa0249a223f63a15278d0ca7911a19c5019dc5d4abf0c12f45ed3de24553d434714057e2b4b122e14abf9d8b12fe46690d522ea55fa144b89d5fc46621825ebc52b0e228450af64a4d656314a9234379523f4e2bd45afe3a9b09b285322858213e7d2229a91154a2d7ed7)
(k 6 10 0x15a54c44d523266911549d48d2326695a54a048ea0a888a9a0943405118ba949194a1024bbf652284fd8e88b29c973c60ac114253a0a49511475e2b1))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [103, 116] [101, 104] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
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
