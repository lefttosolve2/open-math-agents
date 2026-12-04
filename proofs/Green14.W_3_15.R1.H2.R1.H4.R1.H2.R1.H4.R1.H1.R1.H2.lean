import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2`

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

def rootR116 : Nat := 0x500200000000000000000000000000
def rootB116 : Nat := 0x20000000000000000000000000ff080000000000000000000000000

lemma r_bits116 : ∀ x : Fin 218, Bit rootR116 x.val → x.val = 116 ∨ x.val ∈ ([105, 118] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits116 : ∀ x : Fin 218, Bit rootB116 x.val → (108 ≤ x.val ∧ x.val < 116) ∨ x.val = 217 ∨ x.val ∈ ([103] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed116 : ClosedState 218 (rootR116, rootB116) :=
(br 119
(br 97
(br 129
(br 96
(br 71
(br 93
(k 5 7 0x7d1594b53e7521a36a1412121a7ceaa121a1d642ad)
(k 7 12 0x10124448890bec3b9aceaa1014eb2fb3a88b26cae9f122425213a84a68e6b3384dc9d371234ed574de7a9122a9089b27e53472ba942566b47eae15c688ef1f1226b9b8751f43bad4852468eab21a31d4790915486122435751e260eb2107563a4349938849dca9a93270ad9d4f6c78fab41d67a51c48c8d396889ea44855589f484348591b4ea284c6892268a93b90ab5f6a7))
(br 83
(k 7 14 0x11f454214d69d8897d81dd3d344ea910ea36a249ea9433aae852b8ad21433aaaa540ca44284d9f4a590925214a5369352d24ee0a50a14a527a5466a26e5e415559d9b5230d12242891216ae27a9179aac4293b45418d93251e6851f67544890cec9d8ab4ee6a4ed0a1acea5720a9a93b929b522c7)
(k 7 10 0x31ca51e63cc9163879a34eeab122213493b95f424914585f2048522c40916559d455a253ead0ae435e615c42d1c90bcd5618cf31e70d14733957ac8bb93ca479aad3e12179ad5294343b992488d64fd2b79aad0ea108abccee2929f14a6d14a8110a55d4a57949271dc5aa1e1a11f3ceae771e687558850d142aa42f842c3676ad121ab88797ad58e9b)))
(br 82
(br 83
(k 6 11 0x212479b484a4448890ab5f653484a42752433b22a90bcd02246d115afb47d147d8d68a9fa2ed9a14b488f2ad2ec478764f4cf473ce432910a369230d0ad344fe242ad3c90a15d22ab)
(br 123
(k 4 6 0x24462ab4bf1125697e43497a4266ca5369f)
(br 51
(br 155
(k 6 9 0x8915ead17ea91530d06d2464e95c245da8e259f6536222fc8f368ad224b128ed13fc54478fb4f828a44795695f2cb2356e562b5762bc9f23e8e2fc35a3de721)
(k 7 10 0x4c497a57111ab250cd89ca44593e398fb47a524ad3b6ac84849091aa86da4da1e7114150d3368a276af1167d8d68f488a0ad33b48cf390c9c27c73a284dc85aa12144abc56a7c6899a7ea429b948688d1959ac344a142a6c4a5318abed1f47))
(k 6 9 0x6696a1ac51e3e354d6c548a3c478a9244a69f04d94d3e10a6696a9f24682a524ae76914789f1ec214b52c93e4ed290b59dc45228f9b84a53e4d94c579ec2d4ea4f90916b1119b2927b2148a3e8e57))))
(br 138
(br 86
(k 7 10 0x1aa7f2d54529ea2c84478a2a3ca223c90a34ea44e52672525264648455ce63e3f5459fa5ea726a15749919139489b97bdc95895a3c3a9029ba292fa7b1c484f69782ae4688d24a6abe8a0a1a3a228f4be1337)
(k 7 12 0x29caf0ab29d76d10ea1ec6723ca2a1576242214afa2a7cf36a8539293391e9f01dcf7372888f26e7b94aeca3bcd9aa10d5a3a6e434409a337354da204438f633a8455b468a5146a8d19bb36420511f4829d68ad163aa422d52214794d92a444514dd1e1d4f34489f21c5d8ea8f1474fd0ef350ad49b98e26c53a147e98e8d18f2b339471424acdd7612b55d1ca731de6b1))
(br 145
(br 61
(k 6 8 0xd13144d922c91227eac43b86898b459c866d54439b4c5488c780aa463a721e491079ba891629564231dfa1534911e3bb168aad)
(k 7 11 0xa756c3456b1c639ee53898a549135aac359524f86b5394c3a91631ca494736ded3621c4db1e572f036a459233435a9d423f5620d139d150d0754db1c4db55524e46ac84459262a693453f55a6719a688d10f242b155628455964a09818096751e424dd4751556509d4a3a4e9f0ab28a456a244a398eb53f41fe6e2268f21137270ab44855cdd4731ca728d155a8f))
(br 68
(br 152
(k 6 9 0x488da215562448557b244a89557b3410a32a0b45488829b48584ac44a5053cd5e25a8555b149789b29821c9095d569113755c051eb5)
(br 166
(k 7 12 0x19231c3ad155a1923cabcab62c84798a14147956c2447d091ab2d2d8d5424da12b096390d31e422b4d531c88863cae42868af1de3f7718a21cea2bd5a732024da9e8aa91524a6262561218b4518b2990b3422ce22990d0c74d94d9214d2f5691f43493c445598f217992107550bcc86a2223ea39449390ab51eb5)
(br 159
(k 6 10 0x14e4788f192a7a2c14a28539572d5152266ca43264b13053b2458ce52229c91515523cd274bd6b0d02b33796a8aa9798b55155a16a2acd554cb429cda6293757d152311)
(k 7 12 0x54a450111e79cdd130ad4793788cac96a8a5152266ca49482be72912a40ae9147ad61a1699e85aa3e5b3b0ad2c4c63a8b543cd5058484888f5acb41b443abe034588c9c5393e122af3d848abc2468a84ab4809013aa0aa08631d68eb54789f2bca779c7c1ed5a29ccd12231c51cf645a3caaad9a8a1282a92b4648a29e55b353a8a731caf4a89f27628e6b1ee52af6284dd0e63bcc5095e0b33b49a3d6b21))))
(br 61
(k 7 11 0x94b44a7a72c512a48aac4aac4488916892aa90ae3451e53cf7434ee514fd0ee68a450ea10fea28af18a77489faad03ccda7ea55621a26ac850923e2ee26fd12751e421a28f226775db354228a6aa3cc7081284c20959b9fc4a936c73cc255a1264d90e6d08b24cee284d143d141dd27a2a1a2b5470f2f36ac841d4ad4d86d4ab1d534d07d688204d6478ee1de6e91628c555885122c526c36a556331)
(k 7 11 0x2545787723556c509790a714f89ba7d7e31d362acc74a89b13e7947ad4489e62ed5e252a715e53a559a11a4aa9d92244810409ac8f48abc35868a3c815da9d8a27c9526c4f89f3ca3d6a176930f3a2a044a90953b1d6243414c8723d22af0cd2d51ea11e612b2f10d35bcd0ea90299cc8f435224359223d0d5da9e7e6d)))))))
(br 138
(br 80
(br 121
(k 6 11 0x12f0b5958519dc8f21d1f7d84795643cae134709abee3ea711d9592f84b5cc0a9228e224acbb334446565dad51e24248582fb948a32d5ab27)
(br 85
(k 7 10 0x23a3f5af4314e7b9295697626a94d0c1467d9acfdae50d4f4fc9fbde3a48411d0ea34243464a4747d9abf68f131fa0faa49ef454f80af453bbdd5a214a303e9dd46f76b88528c152773d8309dd46f72868fbf63b2324235dfa42452a3afd4788705f3e91f51e3a84b5d472b)
(br 148
(k 7 11 0x145474a523a6113752a1414618643274ddf61e4a30ae1a489c74c3217b94935c7b9af217eab495a3a29456946fb14a56bdcf25151d42b54468bb3ecea3deb220c872568f234518674f91ead3487ea7ca70ae4794f7352b0421e5619c36aedeecd)
(br 67
(k 7 10 0x1aa68c741aa75a38d58e9ae7b26e0af434f9ae8b05256a8f4364616a8f4348ea8ed589a6c6a91e19c8f5a8d5518b52925acdd458491d335457ecac23b270675ce8f2ba294714716b354fa3b27085249460ce41d1d6b2b6a8a3a3aa92c495867a3ad66efb)
(br 58
(k 7 13 0x48c4f9074b3ec4bd5a29cce51a0419d263b97e2eca194933bed3f370675d8b8a153e1ec3ba6cbb3dc5dcdd5b0d16a474548c3475188526d7e2a454c844d9f6a2ad53e2154ed523aa29ae91817677a3b04d58994d938b59b8b516abb86895dbca7256d77e92b28f334dc9389ab06674d848a6c9c47ec625a9b4d4345831fa6d1c5acddf68f)
(br 49
(k 7 9 0x9f6ac9c889ab3705da56f99387cccc47ad66f53081a292b3ed1e19c8f9bd1c2565dd4e4e23c6adae6e2053725614ab57da3e8e56cbb434fd97d349b89f2b61a3eca723af76a86bcac95a7e9bbed1f5f)
(k 7 11 0x20cbb1454781a56a9f07734ab4bb868ad4adab271710f2fb4f9093ed5a516573726e2d51ed704d9f6676a9634851e474bb539254b496c751f48d2f7b833a2caf2565d87dd0e3a7723a959767da3e6e1162128b20ccf3716a8f6b8a91ccd523c20452a3ccf2b24e23c47c9d377dab421b274dcee538b547aec409099b8b547b5e9a51)))))))
(br 136
(br 86
(k 6 10 0x2141e74993a5e95a6e79137428faa90ab9fa3e95a5e3de6e5f13f7b8c78f879d247998e6a890984909e65343939059785360ad731e5616b55d151d0c655c266e8b)
(k 7 9 0xf74dd7e790a735e0a14e6bc150ad1105a2945639566aaa410a8714593a56f3409052358e1fca324695a3444a1556b107d9e6652632b4781953e4ad06799e57e354c7085548f23514d3c9953628e874154d08795a0c9ba864165655b5c5654d958d78fbcd12b5))
(br 87
(k 6 9 0x1ecf352c4f9e6ab0f9ad87ba587cb444aac57727176938479ac569ecbb26a7eaae8f131023ccc78f851204a6b4414eb17995ac715b29938b11520fb1d5289f2ed2ad12b66efb)
(br 143
(br 88
(k 6 9 0x3ec79a045695b25f4b6b91935de70d09322da231851b5c45ab69a2b495a96d782b1c569ae4745a4c745ab4d7a1822ceead0eed7519e6ab)
(br 96
(k 6 11 0x3ca7cad0a74188b569442053731d5a28f2b3f49b8b5a685a95c47b1bed1e3ed4e750f73a8fd3de4623c46bf68eab1534788f2ad4e08f22ca9a2875acab58f0524e3ec9b2acee1d54ef3)
(k 7 11 0xf2a513e2adae14655b5d12b5045944a29aa79568ab35429946479e6895a828b5d471ef2f54c8429de6136753cd522a59a08b3d9f737075519e65b1093ee6e26c979e68b23a424fda1aacfb2dd84077519167d30952514f32156a0466a3a4755610a51b5c5194747bec6bc154a0eac72ad5218e511d4514f2ab11626ca2a2ca23abdc3abec638850f349a2c155ad1)))
(br 150
(k 6 11 0x10e55a0ab50cd40aa4474bb539562ad52d1146127458194eb05959477da8c9baad1e1e6b51574716b2716a41b1d360c716d12751f4558f363a154ec1)
(br 164
(br 73
(k 6 9 0x152d14cc7c86891f535d8bb7dc9c14a8f9b8b50b533cdc7eb5cc7afa0b2b0ad26d5226e9388b26deead40885414a520aa968886d7c874156323)
(br 66
(k 6 9 0x262b52a418ca73cd4a49d231ef3756a0431e0a18f055486bc154ad10b627c63aacca2b47f15ac7468559e69b051295f28f5ab0448e1a49d8e0fad729d56156d7438a52ae6eb1)
(k 7 11 0x415aea314660a6c3a8a2354f21d60aa92561e4c1182ab1ec40955608f2bb479230fb51105549d5360c2609625141442582750f72aca27945ab411ec13a88b26c2acad28a3cf2b5147475523350226c7b891aacfead6090d31c91aac56cdd628d)))
(k 6 10 0x18f2b4bc35d4a689ee31dfb230c25893715a6bc8c2ed625496a56cbca34d1551f6d15488558844a0d6a870d12c5ae1a258cad8f05)))))))
(br 132
(br 96
(br 143
(k 7 9 0x29c95a3c5a89f2b54b4d0c7a094252d4e0ee63cad1e750b54f88f3a8c74dd5a1dca710a8f075214eea1a3aac3dd360fd56aacee2b58e214509d4a5538a70652868aad28e5390d93a94428ee63a4eb547cec29d564ac590ada6a8a4547847cac54ab58f05)
(k 7 12 0x5093656cbc2d4ee1768f2ad432b25a3b8ad29d0a4b442a1d2107742d151e4ed474c455ca4a63473bcacabcb55686c4c0f65da3d5a31d3626d4e29cb596846cd47511e4dad45d98e5acb41228b0b5a4a668f5694e5255531d0d2d5373b3b89b29298a3c4ed1f370912d6770d428b55344ae8211ead11e4faee6b3726a525559dc354327))
(br 82
(br 155
(k 6 9 0x56a569307b9d9571f0e65d842a055b1129679976475491e71195a7c4eca62b4f6534224af3b93abc79a564ac674294d3cc4896b3b9392b057418ea33cec50bcd9a8f14d4ee4e56e56bf)
(k 7 9 0x14e57452ac4299a8f08f898932044299a8f9591911f1311e4452198cae8e67142428bb157314be264ec9b2ae3ea726243666143a2a048c942476770d9789dab45355a8123a2155b0d23a56aae3ef72aa2b49ba687b1233b0cd98cac5aa6d1e4bd4d2425a95548cee1b27))
(br 152
(k 7 11 0xc7308da650a763c1440956851224650a9b91f2bd560f691089939b58e950af40b34112af2c66e112af29d1e2c47910a79a2556c508747a6e6386bc7d5615cbb28cab18e9b11f5598e95388c721447d5663a556225666a3c4d8399fc574f9c463ac4da1cc14d2a49d36c70934da3c9c8e6226d742aad12b5)
(br 68
(br 166
(k 6 10 0x12718ea923e3c846676559a8a9142793a9191e52a4460aad18e47a3e89879a2e4e18e47d56a90ad63a1b27a182ad5a6bc7c5492a5694228696adc9ce6b511e25447ad66ecd)
(k 7 15 0x24f35152950d73ce1a35d568513b485195052a0f6318ea42a3c3a9e655d5caf22615d6993cee6a14221682444f31fa288f23eab82ab48f95e2ae962ac4b5ae33a3d0a10aab126c7548888db2b1566395e47c7ce62bc872770d10e2b67657b1c4590a4994257a3e4eb50af9b888a42ad2bd1e4ac9b9ef1f55b1451e4249ea62a49f2be6ecd))
(k 6 7 0x24ea11523691f63ac40ca81284c214247d8e752055244c50cbc4ce6e1373b63c9c3aa0a4ac7cf2ad)))))
(br 126
(br 137
(br 85
(k 7 13 0x2846b9c4569ae7914e6b8d729d42304ad2d4568715a8ad6093cef4b12a2b4953b87550821c7b5086496af91ecc13bcd43bcc41fcb52f8913d9832db798424447985425793112a2556af90fac13baec568c5408f74a891ab46b90e4fceec93d94a10e3ba84a7314b527e55cee6b91d143357bb25f285)
(k 7 10 0xad294529424f122294a1288c13aaec52942cd0b64c4e20eeaf26c9f64a1458a1c66838b354a214538ee33b35421423bb34bb6095a0f929542b529a16a52c84cecd02eceb2d508cd2ee420ea32a850ec10bb3284d576a12b4ea26a915a856c8cf942b26c28f))
(br 140
(k 7 10 0xc72accd12a31d0ab118eb510e7b8ad638a109563ac41dc6731e76ad28c8c48d566692a21455b44cd5088523eab10a4ab1d6247c10a7712ac79dc8d5a7b0a12d447d4d290771ae85abaae561625594e63cee46f913f51df62ba6735c55ccecd206a648d1f55850b3652a5)
(k 7 10 0x95314b10e66698f2312a6296229c53b1463ac4b59888f2967729c5ab1e4623c2b6524795677276949562b4eaa715ac760c7c9889f2b58215ac1538b1324ad11a276a5d654556b058e2b4a50a59ed56d16b85892d55a1c4890a478e630556a709ca6c955a939588b16491f56b1e4705)))
(br 123
(br 134
(br 96
(k 6 9 0x99a4e9b1274bd36850a5ca536495571f12547e8247e6a19448a14a59488797a84558ab19287508c94e464aaaad142a5a82852954e19c282772167228527aa9eca0aaa9ccbd373b)
(k 7 12 0x32418e51cfcf958a141dc9558942145aaced5a368156c99dce44bd3b64d15122c49cb25f215619676ad1772152a448f8a5979218e951484ea4bc8eccc9fc4d0e44d560a599a4d1f4469a142a48d70f71da0ccc8fa3ac7267512673914b219daa4508a0943a6a5f1f0ab569af112824bd27a28d749ca990ced124bc6bc7c1134d93a5f1109b6bced4a2922ee229dc9df2b5))
(br 136
(br 90
(k 6 9 0x15a9310a8b21c3190e9f0892269b4389b262a1a5e832b676d504c5af3b4d84d9133b56b1c1212a5ae89898d72b646ab)
(k 7 11 0xa109b32ac41ecab91a522050614a3dcee3aad08129436902a79d90ec50916a820522a728cab62cb41ed5a026cf33b2ae46ad6a85da458a1e47d8569e4919d9cc948bf27e6e26dab2715abb52c849d8c5294314ee5fcec62a1e6e276856391d244a70909ed36c71134edf24743d9f6919fa1daa1234db545d8894fb1556a9))
(br 137
(br 106
(k 6 8 0x1dc50c9c50a14a9262b50774d942123553251d53b345487b48891246a1246a98e842aad932d16a4a94a5095a136a19384893f8e9dd5321)
(k 7 10 0x10b310c52b50a66c74b58772b5772114a122a76482854a91c855a254a10cea529d9a1769f14a5da6c5290aa70fe4f865122573bab450d3e43833a869f21ccaa160ca4429195a9521222153e1dd772510aa587f1dc85ab83ba168b29608b5304254eebb2a64235cc906121592891ee5aab))
(k 2 2 0x31d29))))
(br 144
(br 134
(br 96
(k 6 8 0x2b42255ac925e17629d92779d9134bd3b46c944be3e2b43ba4e9b9d92750ad449ca78f8a713656c9d42a5)
(br 90
(k 7 11 0x35c49c6b9e71fa686bc7e5e58cd73ce2208f639af1f297271e62983b47cfc638c7388a618473478ce93d6e76891e64ee4e1471f445aea515a808ad649ae27cad2b6d78888f12234ab43f88f49b243b877a18a126cce47c0447b5e7723)
(k 6 11 0x48c1dd425782acec539d49da55122ae462765da9c6aabcdac908f9452a0ee5729c798579da467b6aab425251677272ec2864ed548a941452a05150d14ea3cc91a444a9425393b286471d295aaa9)))
(br 128
(k 7 12 0x254cd314d512a26e95668a962be42b4a99b98e5585694f3b285ab2315a31d5215e4a64e638afa2ab4cd15663826d1d1eb503ad155a515521d52923d9b4d4486d1aacd256c504d944aba3a76b598856a7ca714b3baac2ac75a3b1ca38a72d6768f0aa112508afd2d5b453aca5831f)
(br 136
(k 7 10 0x5744ab42ed2210f3754b14a29452ed1e4ed8eb5056cecbb538bb9ba943e9224ad27528a724e9b4ad5226e4adaa4dd56a962863c9cb1a8f371ab13091479aa55cad6af915a057952c79d91fa288fd164e895a91f49c3fa4e27d525dcdd4af3)
(k 7 10 0x1d4b519aa51522a52a12b3b56826cd33b5ab1c334d52ac55ad45584dd1daaa93b82d6c28f18b292ac2a49f2468e64b555e1472ed6a8f0751f58254aaca392251d6a07d3bd1d2b30895a4552d5509270bb2a54f5f1533b11d2eeae93957b0a3c182a714a5695e965d852ab4c12ecc993ca5f713))))
(br 150
(br 130
(k 7 12 0x14e639a431d5e539123d839a9e469115e48d4ec5031e9623e262767331e46a718eaf0f61ee26344639ee46ab48b244c43b936712448088a49c6136a251e1c44391327f1f6ba25560e248c7c47c8d8eb50939f5a248cab9dd561e691b458ea9026a3c2151ebb4f8ab854e566d93a3cc75180831fab9dcc7345565489aa24a917679a154ec1)
(br 128
(k 6 10 0x3e4918957cb345598e7caa495a4654847c9c488872ad133114249d2b48895a76872ad12f92762a557235ac445384aa2444a9d9a2ad5223c55cc455c8d6a31c5a9353a9568f0449d465a2ca5831f)
(k 7 10 0x3d8a142b444894220ca16ab343e53f6aaa4114d531d12142d531df2b516a5498253442ca5768ec4c12b48be5aa204d111229c8179a458a1233f27e870919da56f910a2252b1133762bcd5208748a2431d0ea9089a68a9439b450821c6f9faa512f308f4ec1a53e41a1d4220d1221c639569b10e8f48be56b11)))
(br 134
(br 96
(k 7 11 0x4f95a5da144d60a2b54b94c7ca4a6a0a55dd269a0d62d5374943865214a594a84488872245a976775081f491459dc1be663093314242d14b52b8815da3d5a15a3ba454e15c872e65b4ad82aaa770573b9055554e911012ed42aa8a72ecad64d141dcc21dcaeb50c9554ee0aead34b1d373b)
(br 90
(k 7 13 0xa6936535265154d35c4447c855292a465425691144857a4495232a1222893588944c88be5375b23e29aa12b91f31c574d8a11365fc4448912af35d2c508a129a8f7c91129aa152aec246a2143450bb3bd44da53480d1448a03394489510a33a848f11e9b2edf224447936d72ed4b3b)
(k 7 10 0x146449f2b10a72254a26cca1f44dc8c892960a4142beb33b1d5921232dc14415124164652ced5a15b3b0afada7689192f99ca44a889ccbc88dad0e14ab11aaa114b11a68a6976af2a22ecada2c460a0cf5114d3e67219ca694a7ba8ccc4d8ad3db1c2b5018282d97e7550d1676a9)))
(br 130
(br 99
(k 5 8 0x57b24254f61ed2348ac4888f6ad0a6ab4f61ed1191aa42546ba029b36ad408f3aa763f15e3ec1)
(k 7 13 0xc90e264a442564dcc4da1ac95937314494ab513b28298cae3ec1042a9d825a848b454a2d48fb049156853c7d11548a913ec1222a541853b04b51a2a5222a93684494aa95782bd92910da529314051144ad43252b56456c063ec147d1414ad12b5394889f14f3b146122571cc6d5383ccae36d14a34fc7d8329))
(br 128
(k 6 9 0x9dd15f2a912a91b349d8b59aa522c494b34b59894514e47ced351423255a9aca5831f18a568a2b155208798d7456d1212219542449373b7cd156b11)
(k 7 10 0x9d93b42892a24f95496ac7152284a928d9a5ab541124fb04b5479196a93104f91f1fa2b065215e50a3ca48a690eb5508c957b54508a7292bb176af6684fa14a290a528caa160ca5f31308962937568b17c8852942ee8ac51224ad0ed50e631cf65a49bdad4b4487352bcd5231d450a96393750e8a8909f9b91ea518e6a9472ee8a0a147a0ca293734a7cbba6be56b11)))))))))))
(br 85
(br 107
(br 90
(br 88
(k 6 11 0x7710a3bc8c12acb4387126277468772550b150cb438af15f0144442953090be8890a6595f1543cd616c48b2c3de768788244d22853788510b0d11fa2c3c4c622f714b21663092be57c54ee89)
(br 79
(k 5 8 0x23e57a5496c8c515312a6224c4c238c541cd220e6918891348c53c6c444998d9d50ab3)
(br 70
(k 7 11 0x82a1b411354b63f0123654c448895f091112a9394b45f48c8c45d1396865cb6461970d425012b284c4636b3454436821531b45622a50955260a15f5d05fae964958d9ee4ec2bd123bc4c0ee579dc6dfa15c46d4b3b95e898495f22e889e447d11af895d1d17a49c62b31)
(br 160
(k 7 12 0xb28f254548a94792a42854a3caf2311348d1b42acc2149b3c8a923c8690d2ba14e2a5147898a78da3e3dd019185b10ecb1dc3de761dc85968a717c6f1de3e4048fc25964520842a2296c4c378ee2fc7ebe2121dc731ae3689839d6e1e5157865c2490c44869ef23109a19964fde71f0851dcaf4792d4854d48ca5a1c3c80a1a47d0f4eeba2771fa583996477b78acc453b54c6cae89)
(br 169
(k 7 12 0x11952a143188532ce632ca548cde9122e8d9358f89ca46470120a47d1b7e857a26133114a25a2a62323294b3488429532315242a951e28a9ca5b0f0a996bcc0e635a15229889da1602574a988c6c21298cb50a57826aa6228f04cc266288884c7cb7abb1b80b2d1257)
(k 7 9 0x458ee992469894a85088aa4a5478a5429c4568b3308732167a23f212a622912424c52d82898c7c4fe3f2180880c7c9a997171179dc85fa50d1f27a52cee50e232b8490114554c4416c61216033b8d94348c3bcee1e89))))))
(br 100
(br 126
(k 7 10 0x612442466a82a2444d1748be42aa0a97122245664b8a12a6913d8898b7b2e2e917c9d4154afcfcb3458f21a31f24d2ead1a28289db4447e72770a132c8f9de7e613d892c752e0658ed148bc95f29d1195095a44cee50489cd5121031d4b93b44d1b45c7b8d71d5991d15395857cb6761ee1de86a18ec3c9aa4a1618ebde771345df285)
(br 144
(k 6 8 0x2b4658f9474ee9521e197234ee1a4ed1345df29111d4a87cc94c22248ea5c91a0248e1e899ec3dbe4ee9d)
(br 150
(k 7 12 0x7b25da3053e47c9d44150fa9a543d87b8784aa443e9860a224a98c27b18f2312b1b43e0209568c3d177ca74ab9224ed2387826a6a4aa460a28a50c4d9ed8f1f28a63c6c225233ec3e020ee958871bc4324c47bde7614247d164623ea70f09165c5df285)
(k 6 9 0x15f1b10b0f07b25e3a869018d8f9123399233e50b4587a744ed224edee414f92542bd12286772bcf6276919edf29d0a48af2382a3a29e9e8eeb17ca161f39))))
(br 104
(k 7 10 0xad4b43aaa40a349a762a25a9d1234ec561ef911f48e5a48e2b051154991d14b3dd1c3d92f534ee3e3e5154ac7cd4c4485747cf73b8786125d3b8dbf48a87b25c4e91d50c55fa4451513b7ec4c4ed2d4e92b2872d4ac3df2bb)
(br 88
(br 138
(k 7 10 0x12b470a142d14a1c3c50cee468faa29454e9454288513e7d13a51d3f429dd46cb2560871dd461bd972ba386588588cade64d47cd0d3f15a3bd258110518d0a214cb24c774ed1432cf62b4951950a21c7ca74ef1d0a38f84e9dc9320a85a487ca149d659f646c7)
(k 7 12 0xada2e13b63ce43ed153a32c9da148f90a572bd2218e951668554c34195454e952277392829dd150b01042aa6221ee26f72467c9233e68a286b38e9761ec6b1bc56aec498859da3e224f957ce522495451f2918b323a8fa327b9dce44adf2bb4e92524a8ea541ddf25151259a15530f0af8d93125e56184952159625d7709))
(k 7 10 0x10b0f424fd0ea4ac8490d344464248a5c87a568d8a17e8911e642a503b92688c75021ed1d50c540f3492b93b48dee3dc82a328ec3c8ea36fd23b15429053f50945541109a3a77210f6918f8574849ba570923a44c5622c7)))))
(br 132
(br 96
(br 139
(k 7 12 0x1131360fa876294f2d09a924815251a15246b150e2351511658a9c4b91a54e5ac53e87d0799ccae8d4d9dc3e9222d2a4cd448cc52d8989b29d4a852929083ad54a30eaaabce5a1f4454fe8d1467510a3d8a7a567f469466aa109727cae27e3e4adeecb)
(br 157
(k 7 12 0x10a811761f4aea90ea5d852aa61f211eea3a6229e5b1319654c3aa351e1846591e75314b12350e638469627f2825891af711ebb3bcac5d94e43d5710aa731c1acdcae0ee8d23c29e728762c6c9b8fd1393ea3cee14a4e4fa48a3dee22c852448795b412c54e1cd8f1f)
(br 163
(k 6 9 0x23c47c84236063b83ad262a0a3a4c55432b14231485244556b6a1a1c9b96c3c1f6620ea8513ea114223475a48fa7795c4c14e7344cea11e5729c4d9dd431f)
(k 7 12 0xb79772b0774b94e7bc4c2f90e4d99620687234ea1dd431b1314b62629487a6d138f8ad14e2258e4b93943cbb3b9f43aa7287a1c87a6e361fa90a5cad90fb7a1c4db1e5741047977490ef0f95857196c50e628537358d84da3c282754b94ea58fd4c5d863a6f2d87865b1d21958a0c0c9aa8636f3))))
(br 98
(br 82
(k 6 9 0x4842aa24505312a9c426f1b0e31f09765cae822ee6215e65d0457c76427928221f3d2252b8891d50642a9)
(br 89
(k 5 6 0x12d87a274718e53cec1fb170fe2c61f3b42842c5d9687)
(k 7 11 0x1524fcdc5493ef70c254b1c90829997418f9cc48454cdc90b1e1eaf23614693444308e6cb95828e8258a4c90abc54c461e8725626f4123b4f8d9414462632d1307965a231b4391326a90c6d5e0e72b46c31cfd3995f1fa9a2e9710e2bc878da269591ba9838a7e2e13b8d8578f62f4f1624ca7cbb22ef33d83ba548d12a469e44f91779ac4be214870c2af2368bbcd1331)))
(br 90
(br 89
(k 6 9 0x2231b10e10e71234fe0e28d539392a5032bcec4291189847cb4236763ac8607472362349f4299717)
(br 82
(k 5 6 0x4ae828732c548b2214e208a9bd4d228f121448e2484b2a7)
(br 68
(k 7 12 0x12122211ea990c3c4f642f327623d1f43e8e8bc0411e519ea444066223d224c55e44479a36a711f63b2c46ccb63a6caf1e68da6247a44af530cb6391350cf3538a70cb288eac74d8a18ef0f14d3aa1f5f438cb1438f9778da9c3b952870f38d93195a7687885534ea9b2b8638959bc6cf30e61ce9b0f57d0447879b1ce64392621cee3cd011cc7757a344ee368b8af5361e4dd2b7984a8c6cb0de31a1522b1)
(k 6 9 0x23c45ce247a346399647a441dcaf58a545d89b887959e4a9888cb13e870c723ea64693e9b388af26d6315))))
(k 7 12 0x9122250c544c9229712e25cf751e4225e5628488a5e6ea5054d4139a24974563e4ed2b2569b888891361ed324492e6109b3d9e60640d22c70772bd0a454975687ea1e772bc57a5d2a122b322a7d10e2255e48a5447d038a90348ab58e2563cc9f8a98498a445453b48a545782467657a24b37ea1596b1))))
(br 137
(br 139
(k 7 10 0xfe4953548b04b507d284856096b510b52b2c14f8c1489921f4b5325ef2d1464ed4e53c889434718264cedef2108ed265609132697250775699321476762443e93b488649f491a5dbe6a13e8eb1425ca6c90fa1474b48b065afd)
(br 163
(br 123
(k 7 11 0x9126c50b046094ac5182224b33052210ac506150a22819ecfa9f12a598c13e83eb04a640c4d87d30a8430a0642b24c53d946870b58a85293e422d5150fa32522892cca513146b050a152c1508c526290ad6228f090ab4f62421edfa7d648951219da228926d6a2844784ed24f69b11a58945a09f58277)
(br 126
(k 6 9 0x23cb5042b24ef23262588afa0935485922bd8a890ee21c851844853a1f49b429dd92629ec2bd8aa513e0faa71365048d68a1c4fa3e0618c9f5089d235352c42b4a29b22a92941a29f4eec1)
(k 7 11 0x47d832512221583290c18f8bb57c54294c195a220b547cae2a2d45a98b451a26088f5ac56621ec48d151521e48b06521325688d5a98a8906aad50e48acc23d6a538c52ba9423d1ac11922258a18aaf688c13250e2ecc13b9ee4303)))
(br 157
(br 123
(k 7 11 0xc92d43ba243f8eef918aa50592a50e3f87d3bb04314c9304e62942d50af9378c5182ad3f842be4c13bd5c62830b250e0fd428a2a14b7bf4fac910a2b4fa4db04ee7b085245922456a54843922b50fa48b25f2244c5122c93d89131442b2512222b55283087d3bd041f4eef90ea56a35828f)
(k 7 9 0x3e88d2147d252ad2bb04215f260aec215922450f2b88540c1951926d0b0f59cfe872066087e962c156862bf63a1f4912361deae730f25a98258c0d92222f906fb492188a95760ee3e50b1b1423b9768192d42d5e1ea7))
(br 145
(k 7 11 0xa1a747ea159221aa9153211825ac5692888c92de3250afd1221a35b8788564d9e5a8711f60a42304c97e87e90ac5122c11227eb265a9711543e92888c12949121e7321e8521e8ec56862351147a9c54936304fa1375f3b87d09d1847e877a2a14fa48b2542097af91dadd1460c554b8f848ad6224ac4693e23d3648ad44e830d6d0a3e88948b265af7)
(br 123
(k 6 8 0x24583291223ecd4294de131649827d3bd5c438c512ec9304fa47d114894c2858210a8fa5ca521d8aa3)
(br 83
(k 6 8 0x48b04b543c608c94bc845ac540fac1245424748ec6d0f4285dc8622f90a121686529222b464982773e8449827d2465afd)
(k 7 11 0x2ec648fd3ea245d9213f4853ebe428a86d04fac122243c7e89abf52150a5a81ddcae2852d1230335a1c629923252260945245768a857aee424845692264c7e1a1923457745192609415dc842b66a9123e5da3e060fa18a1dda27d8daed1f1826498a5d057d0457a3f3564a25fa97)))))))
(br 142
(br 126
(br 104
(k 7 9 0x3d88b9f5f2c91f2bb1969714e7c92e22b4745c976587cceca3c8d8e9b1f28a863be6764553b8b839be49719715958a751c32a84934b44fd2ecb91a1c0e6f927315879394562e18f310779bbe49bc549ba5e36af)
(k 7 11 0xa52768fb1c4a95e1431374ac6ceeaf5d81f2775787c9dc8bc652b43a143ba56579371565ac44092d32cc21dc4292e30cad621e44bb2d4a1dc810ee7957b14142731373991826e72b114930a85f228a914b87cc94285f2654e8a3a768fc8c97568812bd8a1dc4393621c9b9ac8c4395e4da5c8c861286654650e48d174dacc6591950861286c2579224ed174dbe50ac9))
(br 138
(k 5 9 0x2c4ad87b1c53d3f45d96579362ec4eb1da2f915a4d84db1c58b2e56f7)
(br 135
(k 7 11 0xf71dcaf324589221dda22155ac7152042cf522f7648c92a454b1496b445392d4a9114e48556a443c992689529b63c8c274bb688910ee4d8ca9d0bb2465a1e4919ca544fd0e479424da15922869d95e852229d95ea962be4649623249fac6724fc8f444a1548852a5364449c8f742b2522b30af0878892657aa58a29d76a5)
(k 7 11 0x64c3501176589924ed37888ad80a446498a2763e55eb11922bd629d1f29d8f93544bb25969186ce4294775d911146a2c058a2cc9b15f011664dc458ea90a962829a44850a74a93ad17c816c7f439362549b63a145785b28c3a902c72bd52c580cb42a4ea52862c5df209d4ab242ceba32d2ed515ec525a57aa60232459865a452ed529424ccb4b9532386c8431676869451455693662c8e22f7))))
(br 87
(br 157
(k 7 12 0xa92b8ef010ae314c93bbf4649762ed4a324bb7e89b34539126c912a4eaedf20b5448cb14df2871f33780c6c28b250bb3dc846287b68cc4a5a1864b1d3703059448c534462a266e1394e90b472ec8f846b14b1a3a245dbe4ee0a990a324667268a3c0a944d6eee1a2548b289a394d0e26c21536f9236274853da258f0f0c52c61e3f50f3d8c91222249b5aa43019894a26c87b1426c77428a6c932df317)
(br 152
(k 7 13 0x11522b4757d0120290a2af326e8a8c9192cb8f8d13148f09b224d12bb2c3465b110c53d8bb52c843457715a391519262c7de70313e0eed15d8c7648b5244bb13e162775dbf41413cb14b12d4ee31d362d51301af91179c6c52a2a798136b5488b521592f918a26c895ac063717)
(br 141
(k 7 11 0xa0a24f9113110f93e8f94d83e522649ad12c705344915294ca2948a9528935a1c3c842b2501244d6345413e9012ee22970f912f0135a3e2149d5d9dc879762449d21a2042ab45fac94b8911127cb258f530974d8892958af3)
(k 7 10 0x68a5aa6a8f11484a3c542249165a5225c871dd5310ef392cfca98f64a525b5896a421dc4d8893baa64b4779834623251132da1c3c1ac5f4558e52d153b9034b8972441ee06c943ea61213dc051518e284ee47889454a565c0e8e225152a464a5c629dde71f))))
(br 82
(br 152
(k 6 10 0x40d052d410ab58da0a445ee214c132dfa1968d2648893b51e42609a25781a4410e53c0d82f31216291140d4ebb)
(k 7 11 0xbb0a7569770d2565d91f2b4bb86c842b4bb8682a522b52b4bb88bdc5d894a4582257115a86891f473dc3dd828728246a9e430327a62982a387cc644f6072119650b052220721206c15691b0858da9d76fd06093c858b9ee21ac10712166eb50889bd5242bdd1e08d95ce2478911227f59ad44d9424352942b041ab1154b150e18a2249124d6a732525048d90c0cbb0911c4595a92960a154f0f))
(br 90
(k 6 10 0x1f31905947997154448093b7b8a5aa69f7ec7c82a427b89f405fb23121454f765c5c91831c5765c8cbe44446c8677032469d9fa44442c5df2085afa9cafb1c888999dc5e031b)
(k 7 11 0x8091148b1c1322bc0d22d11fa0fd3b8593fb2d3a2228bbdd22b125a9084a93b2180885828638ae4aa4431c573da748581b24959157e9171dc9d18e8fa2e9a9f4524ee31c929de3e658088ac5c96a2b1f82882a4b1f2469d95c27cf3468c94ed26064ac27e4b03414494c78dc050ac1))))))))
(br 121
(br 82
(br 132
(br 134
(k 7 10 0x46c8e8b53048d4754e4751b43cec17e4dad4c1162cb8bccc25d821ed3b5f82fd2650c757616b1765cdc28576126819972124454c3f8ce4ba6a856a2a4852ec43b2c5390e1fc8732ad562292851765a54f0310e4bb2c1175f1b69a12e69a4a85832f)
(br 141
(k 7 11 0x3149ec9c2be7b1728a2d632222b5222c53067a13653aec8b94ec111e24cbb4f94ec5989c45d88bcf56a2853b60c845a857a22c5304444dab59e92fa28b1285032628eabe9e24c18c6d58a9c60a6e768709ec0c2a58b114f888a7d7737)
(br 71
(k 5 6 0xcb23a9392b2629bc9e22c52664665e21e564654993897b2e6eb5)
(k 7 9 0x19a304f6304c545a7c12e5640d11358a14ed113dafc3f9034faec0dc60977274f83db052e2d44bcd6c1122b143b2c21d218786d47434997219794721c97958c13144bb2c4453ebb23251e428b8a18e8a91769f47622bf9b9cc136a76093365933266a4a62a6c9d7630460b2c4b8cb4faec444b0b2e7a46511a6917aaafe6e25ead10ac110f4295e81a22bf32e8a81))))
(br 129
(br 147
(k 6 9 0x24457b34aba1ec10d1336d248a1f252624ea8a21ec194c145693a549455ac4426e9727ca7608970ca9f5d92f11e9f4dd6a1964dad5ab21)
(k 7 10 0x223250cb48ca4bb96aa3c844455290982304589aa2d49325afd0e4345ac4460ca525246b2a5e46c854f3b17e304af948af8a8bb0fe9bafc9eabe4215e60c3d2514946c544dc4d8719eb556a59c65cdd7e2cf3b51d5f2143b342764245443a7562628bf2bca2a6e57a1d9a10f1b4549bc858331))
(br 135
(br 102
(k 6 10 0x176a13442855e2768745c277613dcdd7e49d771d102608d550c54689421eca1578a15d89b276bf1429f60ca42d63e26ebf498c113b9bafc3faed422fc7da363da247d9125da855f21)
(k 7 10 0x21c62c6c5abecbb1367d8ad9ce421ec9b3ee2a26e429ad5226ea962832a7c90a9d771d0a3abc9b9212c4d5a3afcce304af16a24d3723294d1d0a4dd52bf4381a490b556a73182852424863abb53cec9d9f644552464242d553cec90bec4793a9b5a85250a3493aa71154844dca63e9f60823a7c318de4fa9d7727))
(br 138
(k 7 12 0x4c5831f2bc0651f50f2707d36b5d6204b90f27a296582cb0459371f2bc2333358b2daf0d12b4ce3a4cd2b1336aa3a8723f4745d9a24ccb17e57b34658bf32c92b10a78f8bf65b06622248e9624faec51e3e27d42c10af2c49f0a1a4b569a8b8a1a3ad4948c1a29aacb93bec5d91b1272bc48e8a876597e9d588d711e449362751b95c9d6b11)
(br 144
(k 6 12 0x4ec608cb8ea4e66c5c51450d3f4de3a9d2a57e4dc516868da6e795d88d35d2726e939274fd156b112362fcb53049b90e1aa97ad497b054e7317ea90a797aee762fc48aee3a25e54ad5af0d)
(k 7 10 0x4a43556b190a2b2d3a4656a252cb0cb2869f94c7d8305087659521a2a9068a7562cb2ee8a2ba9d08723c9fa6cdc4791252537455ac4494a628c85467615e910a79dac68ab515153b061a14554b145553d9d8891a4b10d229d626d24e9f136a9a2ad6231b))))))
(br 102
(br 132
(k 6 9 0x4a88a2dabc1364ac9d0f4faec49d5e2657626490a34132a195c556a8f23a42a6a12e932624b9829f5d8c5548935acdc24d155a8975d844cf51510224d12214954ccc55e17703285831b)
(br 135
(k 7 11 0x1aa4f8369128f4d8fb0a147a6e2ab51024e9aa1ab215a89d27d522743dcdc3d90a928a3a6e2b2909d9ec8a4087b4ee42d550afc94899356422a4811ab2113f92921495aaa13d8315024aca4b296a928b5a2c851228f2128ea128e2526d27d421fc931325747d029b28a5094d45d5340bee2aaf0af23d320c93ba749f2aa8ea4292a84f627c9924ea18aaec4d88fc6c9b0c54866e26ca193aed3ec1)
(br 129
(k 7 11 0xd5454455824557ea91373053e07750936c92649b94d3064e9f90a2abb05721e4617e4d91e5711e8717e28e992351e899086aa6c47a366aa1e2ab52025166213e896593f0db318d927145a3a4e8924ea3cc6422368709b6ad1e2aaf)
(br 128
(k 7 12 0xbb2bc4baa49f1825a84da4c9f57c7c4ea520cb98abdaa1264693e6aabcb53063e27eaf13ebb8ec9c5089557976648bf1298fa2eaf2ed3e112932349f5a812f494fe3aa109b64942af2d5ab21062a7d8210e91a6c91a4c9f5a8970ee4ba4c24662315829f5d89b4f421e82890a1225933f12a4f896aaa953150226d923245953e9544cc55f1b)
(k 6 9 0x157499831b050b557e5a84c90331579832d4848f9465082ba857623d6a21c9395c93c744853b175788f25445d3abf24ebb24e8bad52612665a649aa5699a84498e226a459528750ad5ab15)))))
(br 107
(br 90
(k 7 10 0x41490c344794549d63111119691190897c851b84826e3e57c348da4f016489c94586a231b23649e9b0958a244d91a8291b31e2232c34a9c80a1a9b6491b1118da9c446369b5885b26c2b74588c6d3f232424b4e246d425162246c4194ec715e46c9b8f89b65c356315)
(k 7 11 0x8925c95a4c84ab4499014f91148939514a2c153a41486a5498a161212a469b4850fa98955a288cccd4586a762a05b1ad53111224ec14578a0cfd0a2be022a6231b0ca4ae0a25693b2d2b092564ae925792b8883188d2569daaa4d971563ac49083da74a0a163658851522af13a07b578ee49d155b218682b89d244f6af091638931969d9ed3ab14b60ac9))
(br 132
(br 88
(br 99
(k 6 10 0x9593d342a832e0b2736cc422d8ac10be4bca4c9d171518222e6222c979ba442a676136563058a09b3b40d2a4546d1128aa4c24e6d456aa9565a1c1224ab2e4e12b3145636af)
(k 7 12 0xdaa284298c6d43afc304b63d893b05969f2aa972ec41481c5536266af6589f08a96ca1939dc975d8c1255559b92f22b2ba2a04438878a8870873692b31629150914aa5d7625ca710e53a830307721d361c55518c314b531aaa8753ced831b10e4b8950af8bad69a2142d536cb1035a90b1b60815e1dca30ee3b4dd562f330c65dcbe2b0d))
(br 96
(k 6 9 0x26aa132c45a9c509960cb1b62aec959962863687103569764292f868a0a86369b0575a97e46d8a525035683a90b1b5392f0ea4292b5acdc16b559a8b5a0c6d4246d3749d7673)
(k 7 12 0x14525d1526e7b121123374b93749d150918da1a9749aec4b9118ab1c32caf478736391118e44637650ae4d91b5790f4dc819531b43d04538ae63a3486a362458f2f2764466e938c723eca25b0f4cd3749e8224ea10e66391f2197d352625ecb1499389327ca3a6ca3a1e57110d246d0d97826c8797a3d322a72f4ac8dc9d3ea18aad43582a50f2b8889f21caf8d89da36a7112af1119b8bb112af8da7e62c5)))
(br 87
(br 138
(k 7 11 0x13349bec474571ee4e1032749aec8e899c3d273db1c4d88921cd24991a46d3e222691369fa2ad4548992055a27481264a15f96a65b548f821d0a32d3a659284dc3d0599863c3c4e94f638c72ee1f398e89b3551b1f6c716a99a8a6a8418ee9d2558ecb0a126d022850f0ee5b4eaee4e2ed1b3548d8950da4ab2d0ec71361f7175f87b5143bccc7f1539383ec1503a3a2e6d24ec765a7662b1)
(br 152
(k 7 10 0x46aaacb04da3f276597e9d0c73550520b454889b22282a32cb1194ac6d034eac48191b24f11415034884f8bb4990245cb645d0e9196b14429274e44ec862e46c4ea372d13a07b4da75ab218088512228b714ec9e0a51465a7453d4e5152d449371b11a4ec8606c9)
(br 75
(k 6 10 0x27cb132c48a428089182b249ca5a356431d04ec05aa5882049d10242922574d9971f24a204b12461a80c6d9345)
(br 68
(k 7 11 0x16a4d50d2059246d633910111e935a8369030f64cb413b25648690c734a64638c7a6a4c18e7340eb68d5ac8431cf643890b2439ad4ae152c5242c92c458ad69b2718a11badd0450d1f0e681d6e42695a888b153e274908fb34a828708f216ee2b680ad485a0a4c4348110f40e9aadc853a40cc7489ed9227f1f27f270a99fc6d6345)
(br 61
(k 7 11 0x6a862ca481a1ed53b84eac4244eec9a2d1c6a8651dd45648489531b62a1c12254b14434aead8d830b5454afc94a3a2a642ad87b1c2229d659aa243014159227a65a9e91628c931d2156c9c09fa2ab64204dc164e49e8ab1242495214398e0ef1f1f651cef21a290f16240c164ec91218187715ac787b553a12d49e22c51194855a62b55534d)
(k 6 10 0x4849117e8124e32d1b4850343daa9908f938993bb2463927418573bac454a4e2589531636242c92c5f640d9687))))))
(br 142
(k 7 12 0x9311143d3a21e8754afc88a1ebb12d4891522a87a029d09d908a7a8699bec9b8aa857ed5049a468a11163c8c28a935d9369790a2aad031e02889ed5229ca915a5f13756853c7780a232d549ed22c513f87a1a32c5f9973912e25e729b4e8888772fc63b461f2317e86a1e316233f26d5212387ce480848c9732c9e223161f45488cb22e65a7493aec428fb4e9aa3ec956394f51493a66d51f6c765a1e2ab1)
(br 77
(br 152
(k 6 10 0x22a4eb544e840c8da5e99a052e9d64aec8d89d5385da153ec10d541503649761b4bb8a881c5440e2b1b60882b2c82c7d1124a4ee0288c6d0311140d7e415556581b68e775dc553ab1)
(k 7 11 0x242a2c8c4cd3a35642488ae974548d9aaa2952495194448cc8c4068a974e8a29333ba762ab11224053a5884eac62abb1aa2031b2934513e1233d55602d59189f2751b2a2a4b54979aa4f88758d162ab504294990d161e27521514b5809290ee2ca74818295506d8dd1505145a4c55624549ea2b1b24215e1e48ca42d429a154e5d8852bd153ec1))
(k 7 11 0x234c9354ad222b11626494556aec25d762b4b516ad52c602828ad0cba2ac6233f1168d89f13ec514ec95d90140d0544563310d51aaad6390522345589054044150153cb44f54f53c0ca2c458a27c53c6acf54e5114f53a256a12647ad5972310309a9ec154e315314f54513a63c156214e5a98b03032d147d976c594c3c50875214b55392923e5d9958b010bb628fb53c153ec1))))))))
(br 79
(br 145
(br 107
(k 6 9 0x13951521043596912367ba159232d2d0a78dc0450a5af766acc4889120282a75967b8a2b2d018d83fa0a28c7f8681f68b054eb2e2ab111508f8abde5612d829ee8f24f0d4d896c0449d4e3fc4636b5)
(br 102
(br 129
(k 6 10 0x32c9b29ea2a24598b365847a1c6096a574dd1c4592119c8f958c12d4b38d806ed53faccbf65cdc458914a51b4da9c26cbf2d4c18abdc12d4f636b58085358a3dd6c6aa529b0895fb2e4327)
(br 101
(k 5 7 0x46ca7c846896660c544857e46d67010ca4781b536575291d252575f88922e811639b9fd66fd)
(k 7 11 0x95936b0c54478bf68902908a78dbf490a3b011ee46cc6236b5236c58ba4c8ba2a4a45996a4a543130bf136b311eb550c55ee11d6aa8527808b308f28aa17bcac94a4a4a54249a6e1f4911b5a9a260894a6d1b8782db551b8b85ac544dc3c2249b5996b137b88729c4dc9c4ec74598a7d9d0e538b593c6e032d1fa8087305b8a9fb6344c8b88f94a6d8245498bf5011326a9fa80a6d6b1f)))
(br 142
(k 7 10 0x1ef2b5f98a4552765a94315665153927293b2d629107b32c529529b5f840561969965152188a458a75096996b3488bf2cd369907ea8a9d435255f89d21426d1b42acd9228b114b58a3149c9fa8aac59687)
(br 137
(k 7 11 0x7ec5c7ed1ca4bdca392d7b92c96915a38b1245ee5b0f728a7eac47eab59214b1f0a152d2582445214b4fd15a6abdd8a7b1457e95a3dc3fa84ad29d6a05750a945387349d232d10f52c7d820b58890af725b293558a8b12d3f5924547bd14296522a68a4850f49e1b4914582cb58224f05122a2887a2a90d1cf730a3c87a4e14f2788a3f0d22a29e4e264757bb556a9b)
(br 147
(br 77
(k 6 9 0xcb48ac4429621626d6a952bf1455689143d0a32d035294521f0332e0ac120a5ac88a932f86886a074d45c80a06996a8a2a631140e3610e4c90da68516235b8295ca68c982a4d1eb5)
(k 7 10 0x8ba0282882a2606c104595c9526a3dc57a5a84be29ca160ad414f2980a0a46c898887b0b1448b13dd6c94c6e06c518a868a2c3562cb22a8685094e5fad441552c5888c5090d6d8a7b1825ac6e062146d2744e922b10bf8683291ea382b0596a5))
(k 6 12 0x21592b31fab12068290542b0420b2d47c3f6de5724d033dd1e404f76a8809fb2d1f31140e36b524204dad68b117b8c51054292ecb7e89d3f44852229c977eb142b8a726cce5fb04539365fad606a5))))))
(br 139
(br 141
(br 73
(k 6 8 0xc518a5ac9c6483ccc56a9b0b16285f223155ac244242d672f9628f913642cc592af10949ca96289b5aa9448952344950d11da2498a6d5e40515242a50ee4dbe56acd)
(br 83
(k 6 9 0x6099b254d44258259cf4b4cc416b1518266c942ab2760ca686212c19aa846b8c17d94f7ccb416b27a19099e896b149ead66311)
(k 7 10 0x6494265ac4439424b6a6b30cb4b522988a132d9a284cb84b04295ae4461244662b5060cf64e4f6124ad579893d59484a621a29b9ed5c4c56b11b58879225ace465840abd2d599833d09b2cd222ccaa94a9b5acc6a65722225a50ace3a22a60a8462c4612324213354b5115994ab56b862c24fb262a514f98be498c544e52215b093090a0c6915a91d1f73164acd5e7f)))
(br 125
(k 7 12 0x6096b2d0d12966f211825a8b312665afc26e3e65b0424d7e4dad54a13ab557c547e93110a4e922b318af99c8c518a49d3c52d0e422fcb3122c5968948589eea64b487a85aabf0875895ecb8ac744a6967e9299086ab14b5252c196c4ca495e65852afcc92b448b1431522284cb52b06522fcc513652ad4488a55aa845acb452b2dab27)
(br 149
(k 7 11 0xd73342450958cc47e8b184a945fc5414b059899a26ccb84b043f62a6b88aa852d1fa8a8b5215f2930a1305facb668cb1624456b1516b3fa5a65b061337050bf450c3c50bdd9a4555a062bf5963dcfd43d42cd2971360ca43f5621467ea947bb357e35c5fa956a294cd608cd19a93b0435e2a7eac5969d04d942b57c91d4c45ab35eed5)
(br 165
(br 101
(k 5 7 0x14f94bf45789d43562d72032711f15d5e6b835e6eb13050228c913061b09)
(br 61
(k 6 8 0x314c1122f718a52494c7d2d60c4cd7182304ca23ec140850a3ec186c24328c13dcee48459be4f79687bafc3f9eeb3509274b521103094055ecd)
(k 7 10 0xc518a50a445696a14ad56292d60c4c2d4c58f852ad42d542c186c2427582628f75f865304bf17f2935542cd0a55ab5c6694a1eecd425664a429e4e4d6130d6081fcca3045095ecd2bca449d0960884a4e575ac342bca6d5b590919b290f966b54304b59388523ea184c365e9b)))
(br 137
(k 5 7 0x3f50948457a23270d54a686484fd42450a2327b5a2c2cd9a3dd8249e1a2d5214b5aa9b)
(k 7 11 0x86c541fc81668c5102cd57bf43fa225a50286c24608a12bcbf66c3c6095e498d524cc588c9c4361293bdc14ac58e85a982651ce12314892847bafd9a6b8f72125299a6ba4c6b99a1946096b0d848b193a842964e6ba1311b5a2c6ba727c99a3e55d4e4d72524e55740b35fa23aa533458b5c4e9aa86abe2a4f53917f372aa60c36124142750d58a4e4ecb))))))
(br 169
(br 130
(br 147
(k 7 13 0x81b0448b146098b4b01ed5e9164931434a523d6a4b419cda5ac7c478b543eb70360a6c16b1198a2a6094a4c4a6a62a5136c1ab8c114a813388fb0460a754614ac509b3694ab509b8fb051f2b2621369596a675289110a9b608304da9b978c51b51507748b04958855fa9686314bf3d86898a5a8db3145448b051ebb15e5284c53aaf6498a1b452a143b8fa1edae20d4a9d588a29463154736a9582cb)
(k 7 12 0x8aac4d165c7c58c9b818fd0b527465a5d4b159586084bcad8a65bf45a9831516729c1b607576088f5aa6c325367d88127596af8fcc46593616a9b88a1e18a7b11e60a6c60b2e3e16b314541c68ea504dc7eae2ec4dc7ceec125e57091925a9fa848b111e52ad656d7))
(br 148
(br 102
(k 7 12 0x14345032d42102a15d8cb285831595a3e1dc32ca12bd669735e36fd093b063e0c998aec628a73148a29cdac11ae4dace37012ae7b8a55d91f19ca2bdd822cc53b06370f0cb57853a6d8214ea517657cc426d4e93b063626c3b94abb07b93936c1878cb28e87b04284da3c936bb2be2b03)
(k 7 15 0x938c931662bb2368791b43d8ab32aa628368771958b1b8085da161a1ee1ec124e599a210ab36495a45503036c6e0286a1f2760a6c3dd030b348c3e8a071204a11e68a51a1ebf2ee2a315fa13765c5415d370315586a1f2760a9428b1b455f618a1231f64d1606514c5534a52cd1587846e8ac91923292d43c98c6d02c57eabc11b59bf592d7))
(br 76
(k 7 12 0x13648c0d0116a48c451516a2ec36c54fd1625d880a066d2bad53616b151925ac0c8fa36fd57cc41f687ace5a25c429364dd5eb37e90f1fa87abe2b1d11b808b57eb5c16c49c7350aecb58a91f43c57826a85771546dfa2373112f4d537509022ecb598c5606cd0ae5888f08f2ba6d6a2c423d9abb314f6334c5448bb11b488e6c54b90f0d7978d79ac6d6709)
(br 58
(br 107
(k 3 4 0x959112ce36b5)
(k 7 12 0x2ecad2a4b518a5a90160a448c9451525ad3622869474462aa50f743cfd52887a727ea5a91598409a2a58ac742843892b49e229b236958574da9497a36b35a8912cc88922a51cd8a20493cd48fa3647ccb9594d93a948fa568d9cd830905da04d13062a081306571543c4d5971b47dfa12d59a0449d968f8a343e5a47ccb32b06122570f46c60c7d1d8085ac248f9358db044090f60c5606cd))
(br 49
(br 166
(k 5 8 0xfd40c8a96a40d832723e32e4eaf196569825ac2481a562d4af8fa1e40d0993b34d7)
(br 184
(k 7 11 0xfd43c4c5fb1923e30657090fa23e81cc527529276695f1510d3f55e2d4fd6b90f46d9a1c48dac495b0612465031ae57c6c2d63e2c4c10e2b58dc26634112b849ae354ad09d5f976a50a2a454ab593849caf4eb44c508f215095284797cb34885f90632a945f97cf2b598c4421297212a50f23f54258c56562bc509a2bb12735d0a49d3ab12ce371d)
(k 6 11 0x1ef1107baecbe46cbb4b9664554b1d052b2d621b4891124ba442ed22a56292b256a55a92b46d830925617659a5ca78db344d5578dabcd7)))
(k 6 9 0xb54d85abf6322d6233123212bb1bde2a4ae1ecd25e878c12d49b32e3f09256d719a2962213711819152a454a94b514ac1868bb09b408ae5db3452b045dad61327))))))
(br 151
(br 107
(k 6 10 0x414fd089a1a82a448564845519a5bdd9ab32123dc65c55090931ed0b05a2893c153a32e1a8dac45153784a0a4251129695c55ee52e1a26636b5)
(br 102
(br 129
(k 7 11 0x1532126e6a9845493ac12128a94749e428108911250d14d5a691b6098c6081948dabb06122ccc124f4d908813062a750cb4ae421062ba845a9848126ec18aa36870bb3d83daecb59889b2fc47942b58aa645f890a95314557628e7ba6c4dc4d662fc36d6455ccf132ae90c9d8329)
(k 7 11 0x4ac4a542bb142c10d5308d550ad446d6a484d1305965045da932789be48f84dc7e9612950c5656286262a2a09a298aec19d76a147c26d765aa4e36fd10e55e2632cbb2fd4b14a8a9832b9b832d827521c5da663709))
(br 132
(br 141
(k 6 9 0xc549a5ca744c294b35a8912d4b32958a14e4bd64a9609d45d839a5c39acd8a176b35aa64549595a9821fd9687)
(k 7 12 0x8fd8c2d4c1339ee43cac55d8229cbb5ac4c428a1528ca32d0e2ee0a568654b455e2626e3f0560887177134ad1e29c872ed2b10525a234b39d142fcad459965d94d091b18e699a594b2c6cb29e1d44ba2a99b1aee063148910ea51625a99688c54c195cdc2b6a5883b1a95825a8cb1970344cc609b52966b53a8ada85030fe60b2d0f0d))
(br 137
(br 147
(k 6 9 0x514ad1455488b1ed22c50b4a9482a6cda2851b10afba28aaca4215370548b044d84db568e3550d0c13250f1b53ad44c83d9d505a290586860a946092d62a4652bb)
(k 7 10 0x2d6835d223510a186a223e6af4516a25d9225d76182a717660a5df72d17620b1f4b58221a82a9c96a1d6b1512e53885b58539cc854da567d83460a850eaa15d8a712d47d2eab9d455d2da8a6496a1e36fd0c10fabb4b88b1926099cbbab8fb26cbb21c2ccc17d9295d99e8e2528b16a60a6c3ea22bb0c944bed4f03))
(br 142
(k 6 8 0x3f42c4f78a858c55fb2b0cb58a221628786843cdc5392624d2d285774f7ec6c3de8a9c8c52ce5a28ac590824cbba7c6dfafb)
(br 147
(k 7 12 0x6a976569e456a14589b45daa4207211b61a82b047da0640daa285118682ba1c7ca6636b52366085493abf2ec5261a82b0454b168a1969d22a8690e32d0d82ac4c516986b04da32cfb4450d1824a58b03909111f6d51f31b435055aa942aac11f721818b5316222d460ca4609b61a16a60c360a91)
(k 6 9 0x9347e36fd16a21e371112b7bc540b5306c32b8ac1417ec19496958e0a236c1236b543c0c4651f7e895c162a445ee16b4515760ca606324c126481a1e369b)))))))
(br 61
(br 137
(k 7 12 0x2ecc12a45d983311119294b40c3064e818b32c4c18a9fb6f98a74568a55d86d5898a4c53a3148f24e9d31832b145063ec13a8c518a8f127589829d438c118335192689833182d14438af9084464e48d1481a972162903132af66b54909454846a8449de06cd57881b356633521628c53445096647895284eecd5d87ba4e9089b334a524a8587d244164e2161f1f2425646787c0d8329)
(br 129
(k 7 10 0x43c850f47c304c5528c93155f3122a3043ab164210557b163f090bb2bcc1328ee0caaf448b32ed4f14232abe421772d0775795b4dca61ecd02ed9a0cea560c3d21948316636b1055895e4a47562d6e8a3354d22290a95ab27)
(k 7 11 0x10935c848304ca876684cb355e53d1d4e857b35ab0f20284a1e32e0a4451541491486524049697f1143ccb6ac9c3f53684921455312628ac1509578ad2c5ae18a318eb110923ac143060a4860288ca44a622484cd80b564f4b0a4a962a8f91547c2a4b15f9930f8e8295aabf0a5245aab13144150f5284ec3d0548b064efb)))
(br 49
(br 148
(k 6 9 0x14a6690165c9c2957632d5f0318a598c52ccc1489451832752bec5285f982fd40d15669af2b08a9ee81b0656314b3305f713)
(k 7 11 0x8e8b530626fb1226691335ca55a9832b10344e624748ab342b4771395a74275035d85794b03658b30c148c9c6296a4456660c4c92903988c1345313e64ea57d8a12d4ad294c11f252982670f92956a49d828f10193a2640ccb438a582a7657452567d92b338d723afb47895bf48abec2951557c0d9737))
(br 181
(br 148
(k 6 8 0x7e866b062b2b2022bccb8aa232711152c3c6695e176a53064f0307dc0d6622b4940d82a18c5335ab13)
(br 106
(k 6 8 0x12765abc9124e89a6c258cb2b889be5032db343e5226687ca2a88c9c49d215ac4d367522287a5626e2611965c9c9892765c55f624f1119659c8495c560687)
(k 7 11 0x98c4c3ed0341c9d2b0852448312240d9a5b938cb959d4818a98990332cc195a1c9392781843c24404ea40d0f459585496c54a6e268f081cc45b89823ca6bb16c4860680b2e4e40d21454294ea4cc9d1335c22ab52fcc12d8b1305968795a744846685b6bc5488c2656475f737)))
(br 37
(k 7 12 0x8723e7d8cb81a26958fb4ad0e20689a56b12b493a56a522695b060a811f62428ac0d9737176568a515e529b47c966850a194665ddd4a44d669162859d2c8187c99e260ef1340e86bb4ac45606cb6687d91548490a4686a5c9ca5850c56560ca9b50c93b2e06cd2b2339463ee871360ca449d13a59131625acc46296a43a941f2995ab36562cc2958a5ad0df64ac93bec578b366c0d96d5)
(br 193
(br 101
(k 5 7 0x10557860b364219ac17e89b2c4af8ac7c3555e2ecc16683555e5390a3f03)
(k 7 11 0x157204abca48f3545a9125286aad62a60c7c479aa0ce47b363f030a640861478cd3065240dab131054a54393833a84774c49895e3ba7449eaf452422bc33a864e3bca62623c3347d294ca671dc9b0a59487d26c93a95024e91e5381aec20c938b32d62a96a06534388911329b04b34882d4c141c7c939bc284d18a862c9e3e8199c93847c9e3e8194d4a0ce29a3d36fb))
(br 148
(k 6 9 0x1592269b296ac91548626af19256966d71fa344c18acc42eca332e2a1772717713909fa1764d86765c9d82a523e8791595a061766723e26cd)
(k 7 11 0xd733495a4ea5136579ae4ad9a4ad4b4d10995a1c207315a92b8492b66a644496642481c4d8252c14295f62bccd2d88f5d882b5c8765866cac5794a4391f22b2b15f0382cc6c29d1363e4b36694a2bc90a4e8aa269b22a7cb35323ec16acd2962b2b40d0f1f64dc4d0ed5)))))))))))
(br 73
(br 145
(br 102
(k 7 11 0x25e57012363f48dc0c47a370f9e8fd2370368a9c4ddfa242a5284a3878909a2a524e7ea8cea13aa325a9ba52929aaa180afc4845454f137558dc5df22723a9928f1931b7e8913260611f413f4a4c54479aa8dc861e21d274dc22493a6d0e4f4a1a249b53c6c9388953b5602b5)
(br 107
(k 6 9 0x1054eab407765c150f4e831e1e8520a197054ec9ca9a288532c2160ac72021ee0a9d9c90520b2b0a31fd45868a2c153a0ef27514f929f0563b2e2ab1)
(br 82
(k 7 12 0xfd244a2a2a7e8f7908f93dd2114993a6e7bc54fd8e8484b2d5878fd56afc538879e446d4f039088ea5d5214f0323a977eb148b90e339ee21a6aa36a74884862e7ba6c8d91ea713b5397e4788f4dc9e1eb5)
(br 77
(k 7 11 0x13ad11223463aa913aad15535481a0b45489520404da48c9d975511d92a2aa2b453a2049d7eac43a93d3b86587e7721c6daa8f90cf0f21a7cb24289497c91b32cab010513b98e913c90f2b50121e56949556025551490921a2b251e32c8f1ee31dfa3e672670ee40d053e58e9111e6a9172aaa8c9e3626428d44a7be58f012aa46d2780a0a81b2662b5)
(k 7 11 0xfd50afc44431e5b0162aa49c89b98ecb8a91b31c9d3145fa1463cec9b85163b2dfab112e276a73155210b454e4c5272cb5884bbf55a08b46d4ec70a99692d80a2207b4baa4b125e1ae36a781b1415b0d27a56c6c21a67ad95b8da254eb51aa8690d58b2e4e91)))))
(br 139
(br 141
(br 90
(k 7 12 0x2aa3ca6ccd272aac241924ea34aaac64e26c26cafaeaca8914e449366d2bc044e4ad57818d63392224dd4258d56122726766c542ab314d842a9c9ba5a9895310b4f9ca241e5559c95598a6d5e15596d441dc9b3c93744aca26eab011515969f212aa1e60213677488a726d933166be49389b28656425119ea4226c43cae62a5)
(k 7 10 0x2028507ea1e2a20d4a9d1f252a44254908fb98a6c25536d18e8f9878f980b340859cc75f29895a15b1d09d334857dcc43450af957b24475fa122369533d84866a36422c4af33458a562c6022bc2a824a5cdab1aac26621fab12a454a9454868a1672af152344a742b35f2c5))
(br 134
(k 6 9 0x4e42154b0945422a52d0d3b84ab4489ae9c848a9612554aab5e2acb09d58b244d8a56591529452d0ca6a2a9b0b18ab2e1216309127aa8b187a94878af21ea513665a46a21370f9cbe676b5)
(br 78
(k 7 12 0x26c4db5c68936c92b44b9311fb150369fa838aa1c2960a50e2ad765ac4164973e6723e5fa2be2a2bc32c51bee2b1d6895a32c9388eb2e2a591558ab454a3e47c8f93454a7566afc4d84dabdf2101aa9533e4f225648bdd0165a6e621062cafc1b56248893a2b2b5fb2d4ab5)
(br 148
(k 5 9 0x6291d23b153f54a0a57c9d50f4059abf18a1f23db35361f250e4ec5325f6af1217e87da962aad)
(k 7 13 0x35c15eb12b62abf1053e52d3f55ec515e25cf9488af968af7eb242857e2fc9b43c671f298b5cc957b343f5095895a314485093f512529f21ae44b34f73b11214a656292112efd4555a193214552d68bed5e2c47e92d48676af2428a9faa503d8859da0d624e5155a8a52571556c24528529ee1e3a8a180b357e294848877eac47ea2a4e452bf4f9668284b143c54456567384ad59737)))))
(br 151
(br 107
(k 7 12 0x52871274a18a9158484ca75111ee1d68a47a52548f74ec550568aec13b2b4b921232fd52834b4450dee811297ea8420687118a84ad2efd64ab42760a534a2c161a5143e6724ec912168b0d7b898a14204f64baec24b1e122741b533a6895d160abb19695b1e2ab1)
(br 102
(k 7 13 0x2067d93d34636a7071484d1529155089749ca74188aa06d129ceabf0c9908fd8d91b13920c75b099221e3613331285aafb8c93112152a632b8491b4e4484a19b8d523def2b8aad48a94a4a48aa84992d64e14a8acdd2923cce3e450933157b88d9c43ee4268a745ddfa2eefd8a86584a852ebb)
(br 132
(k 7 12 0x25c31d12a928a0e697958bf8e89ba4e4dd2790994bf5da944d87f3f4c74188725c6731e560bf31cc71517e214a99d90d46d0ea58e854c6ccb18a44b1d22294bf25d76b10c74494a16229cc748a9a98a25159c88acdc47bdc9894546d4a195118aa1c21c991535b448878ab1e561371517ea55dad4155762fd1214288aec88ad62a2fc7baec915292b073958998db141663686aed2ead)
(br 82
(k 7 12 0x12709d41a3b1524416268c764e13a56bed0d13a6a95b0390840d2f2b475278a8ad7eafc0e6a78195215a25e57039090346d1d7eb144661a658292b12464f0d1528da062fc9b93c443ec32d230d93c6515aa8fd485372428aa36872328abde56b518a5697e1fb37236b5434ce939ee13a86d8c8a9153f5218d93a86d3c9093a86c9d2ebb)
(k 7 12 0x43486c1424a9981a1a3ecbb82a5c4154e445055896b3116221a8ca9d6a5dbe4638b12d45ab2512177111923256b0d7c899a8a5896abb2b62a1eebb1fa488874eac429d27828f721d3a2ec265ee939651e445156a8fd49ca721e3622afd2770309188be58eb598a6c7d8ad868ad2c5fa1fab143858bf6622ecc9314a91457b98e5389d4d939514aac6d0e21dfab17c8bf0bf63996b11ee63a6e2b1d)))))
(br 124
(br 135
(br 102
(k 5 8 0x23ca709518a8144abc23c952255e0dac553a145a88f5d9bc3dcd75d8852555e20290a3d6a9b)
(k 7 11 0x11eaf12152afc13644a155ec909cb24fa0d75da74ca13b392731d4a848a9c475196388ca0d76d7428a91ae5fa754ab11551e5520da5890a54904bf1397e95242a255e0ae6a8bf29ce65d9e4fd2a54ac50ce1956d14932993450830d478a726d2214e1051f192fc8d85731cce21d1e8924e1125763a6d5e0bf26e8b272ba4dd1ba2c4426ca723ea31909b4c8a726cce1045947c854ab5))
(br 141
(k 7 10 0x14a792141e602cd18ea92aa53dfa4d94a3249b27221d0acb48ac426d225489166a72648aaa4e9b08953936cd80ad4479a23251216a91404c9538c924e9b98e43a24d14185a992a71aa5a992c74dabc334ee137254345ac664ebb)
(k 7 12 0x19a6baecb54845a87714ad75dbf45a857cde42fb24a8ea22f70e6324b58c8515626a94a9d28abb0d758b1c54b1452847a6d764b457d160209b2d0af80d1522b5888bf17eb50bb54922294915ac661b27)))
(br 82
(br 93
(k 6 10 0x86c6d030ce314ad1094855aaf2fcaf3718a2455a13a595fc9c8790d5a8b59090d36bdc829291629d87893d4487848ac64f454861ad7)
(br 90
(k 6 8 0x81c6c58c9c49cd56591b3554e911094857e3390526f0965836a84a9262909651f2b0674d8356423f5f92112133c348ca42d546d4e4842caa454a128887511a6790a2436a851f0f)
(k 7 10 0x7ea131d14e0ce8990c3cd734441a127e841c9d226bb2c658668fb3390f2babe6e0e60ae9143d12af9387ec6c84c9c47c3d0e46c56c3c90a132723703212879a2cd53b1481a4e8790f21e1ab03629e46aa764221f1d0da39cdd0d8490342442a121c4a13686d90c3d9abf)))
(br 152
(br 90
(k 7 11 0x2bc7ba1221e36b11369119246e021ee8190390cac7baec264b18dc053603b8ae798dc059a18f2b058d563701849b464a024ad112230325612a679cc258e6a89b1fa90a1248672671aa9bc04c9478c926e4389b99c66937572bc063689)
(k 7 10 0xf7324cd35c1230311b80b358aa706ba1481976950c7819f69d689392031b0bf15e6e2458f0362890c0d9223b1b1124d8898fc0480880a2637093ec324fd8d93790c0d9aaf11b5748da143dcf69d9c832e3282a74c70612163a809225dc6dfa0aa9b5061b522c72021966daa8955dc6e12b1))
(br 68
(br 166
(k 6 10 0x2a4b50f23248fa42c57e882a1ec5548ad21a6399c8f5aabc3c952d70aa3695247cb109b3384547c3d6a06750ce647ad55b09202539521a33721287a04628ca8f57887cdc64a3d6a405aacd)
(br 107
(k 4 6 0x86b2487b34a90857eab4829059c93942952b1)
(k 7 13 0x2a4b5152568b5324d553864c348731d62910e65898a12743e1aa721c6710ecb14e4d90e8f5a87b504878479d46711e33c3e4248ad449d22b163c243546486d2a6028f5a867244c911e6ac3d4ecd091404ad2b90e2032740c4398f0f3ee86202b516aad15f21e1e2d61ac9478c514123642b520286b24938c5549016696c88a4243c8fc059a6288164becce18a5716262a1e64b1cf6af)))
(k 6 9 0xb12a40ee7d5d8831d58e2a493aed5b090ad2b8ad27462aa64e13a34552830fa3453ac963abc6495a49d6228ab124258c3d76d712784a3235ca90d7329aaa11aeaf0d550afe1ecd))))))))
(br 67
(br 157
(br 88
(br 99
(k 6 10 0x84b2c6b9fa1b489206b384a6443505ae8b34292b43487c656a20c308774650a9cc75fa4c481ace12950f63248368883659ae16d030b70f20d7e9d14319d5b51cb618a8323a84afcf64250321566a9)
(br 78
(k 7 9 0x1dcf6a11253db4420d4a0db273db2c3e4a5298611a4f628af74e4404db271311ee72fd658aac0448e062ab018dcc487a8a9c90f193452d64f0d0b2206654192764c95829b28a1b68e999018182dd0e1ebf)
(br 106
(k 5 8 0xa719653a44a926224ea726d1214e5fc3c369528346420e1e48c354ab5)
(br 141
(k 6 8 0x14caec50fd4494a215397cb2c284fe0c2910fe8565acc548809b43f994a56087f0d7404da5495d6a9b10a548809b485608691c4809ae6d5a864b0502304938893e6721b506272809dc692dad492a7)
(k 7 10 0x81a4e40d0f5fad4c11276586d2957e43c9159c240a952afc48b2e122d28540dfa4e50924493b04829115298aa908b5997e21e80a2d4e4259685a2a0412a52b2cda14a80a72cb4289532d2210f3ec148521ea5548a70ca9b1368d14e8510a24596a5608a191249ca64648935caea721252afc9386b95e5e9b0d77b89b2949193b2d6b0d)))))
(br 106
(br 89
(k 7 11 0x1335d40c264a18e9929ca140ca4b5092d4849090f509943ed3250c648799289899032430f5293940d36b51133ed03a3a721ed1311144a961e444fb8eaa48d87599a4216a50c651d7d84dc6e0220264c8606294a9284539424f5194292c2863a29aa18cbee1ecd)
(br 90
(k 7 12 0x32cbf21e8091964a9c369ee14e4dc6e0331127579191dd421421de2eaf65890a4e87a64a15f8a90d2a1063208ee915383cb250114421ab6c9c7f3c9524128536f92222fca7878a915250d849b418a748a9488852d85355f917445133dc80c9c9ca031b21e2a65b6110d48a03355398e44446e026d14288aa53689)
(k 7 13 0x214474449f29b63aa44e842c3d9a2149d21e44b354243c8c9f281840a861ecd21a87a072152afc8694320c9623693c059617f011969d2a4869926598a9121a80a1e405271dca99fa84f617f035285f863c3d1e5b21e648c91325493b0f6398a5f8772fd427b14e648852a58a63c6c15c7f8db2df2af)))
(br 100
(br 87
(k 7 11 0x1410cb9fc7423ccb9fa340a6fb0c77da825b0a6cb3484798a6d1644351f3531d1a891f6a08912863a31d0d18e47bec80a1acb46acc448ca478b363882a3cc7488855083b8ca82d8468a14329a2c74e9ec274aa1e41dd1e1dd8e91274658611b51e895a98a274a2a850af9)
(k 7 10 0x6bb1c31c9d98834b1d1223c9d31d8246c21a3c608c29d31df29b06d488890894e91e8d13a1c61a8d9a43b8534ea1a49c939a63647be56a0ea5ad0426cee26e4e6911346cea5abe582a712232d6a8187f429013ec8dc0d9a40c30a153211efb40d4e12a4d4ca910ea32b0432b341fcca85508a130419542cd2d4086614798e14f4e63b293fa1536b3))
(br 82
(br 101
(k 6 9 0x48c9c8b99a4164e2bdfb471f6869195bdfa4dd6f84a36304b59395c474d74288da2efd4259a4150d4264f332128682bc2493c4493c356af7)
(br 87
(k 6 10 0x31a9c194a621e3f63a731968623ab33383e46d53b341e49129b16364b0f94882b8166b673b0c852987927334669fa5845990a4e738ebec134655089162820c6566c3da27b)
(k 7 13 0x2444589143d0a509213f486c3c4152911b0d87a1443caea14db041af1b318854589d1b41b48da1a712baa536b51225490f109389124bcf9489cca390946caea9032be4e6a108f46e1e6ba1488a5e98a1a51d0f90a37035a8810ce26cca1951b849f6a11220f721a3a1f0366acc1c5275a8b5424a3c8451ce69b93b0f548c10e6b5212cd508b54150d2570928a948574d873434f70f4283fcacb2c3e06bf)))
(br 90
(k 7 12 0xc70d763a34489ae571366b826cae714687bb5e5e6d0b0c8480cd5093b86bc6cd246c9d1ae1b521426028f46a5e42451d4d84a0c419370f15d889fad763a2440d0f63887a3c90b1d1a20a84b1e6621337206c72031b2bacc51c57274f74dc137313099a2bc6cc74185991e4d91b50c64aa937110735793663c84cd878b0a3c9d1371b8086598e8f0ca2bacd22f9)
(k 6 9 0x2743f47f4293a54b1c4e8c754afc4093a3ec4291b4abe4585f23e50b0f57b3423a7b106f96388e96c4295246d9af95384258e612de4258e1966539a4426aa48da1246e1e7e8fd63a1566c5))))))
(br 145
(br 101
(k 7 12 0xc749e026bad47e8916b89d101435372735d6ac90c1205fa81905938fd40c15e2a1d4c515dfa81b36564350311b66be5223163a11586ad5aea5202274c746dfa3f49d2960616ac909cd553a46d0d5ac0431e0286a464e4e48d8a363c5450d394089fce53a2729563bf63a4047c83ed8d3f5161a266a363c55aeb1)
(br 129
(k 6 8 0x13ab11665896ac9122a5182236a75a8c7236a75897e30480ad46093a46d6ab116ac94dc9c5291b5a88b26c809931b5382151b9ea44458f68d91b4db256612f9bcad7ecd)
(br 136
(k 6 9 0x8e94552afc488915291325b1d26ea2a36a554b144892d98a2631d1b6b8f72373114e5f9372722a54b5d4ab523635ea2122f705fd6d0a26d530f1ae50d22474d754c6e8a18f1d0a963b5e2ab1)
(br 150
(k 6 9 0xd7474bf3345388dc756644ccd2031d54b144e8d7639018dad449c7cb358222d1b31c9791e8d87cc9d8e9b5a89491e639ec3f63a9ea2ca79ae4059b1b075335423f47f31c8f42a6d66c9)
(k 7 14 0x12187922b51faa2966c905150ab364885274a95fc74649015ab5c4550f1365fc74325671b7ea02cd0f71a30f538264a5879cc655997e31452afc5493252accf61926519af721e80b14474cd9ea9c64b448eafd162fc63c3c314b551bde56334c121ab518e5ab253613ab118ea90d758a8ca703da756223d6a9b3b8bf13ac928a9384da4f0f52b048aa1a21a9b939aeb53354349)))))
(br 139
(br 141
(br 87
(k 7 13 0x1331f28a94a848f998cdc4c666163094c66f5111d5291d5988499ab34c6673d1928a8c944966354c91ab1511a8911a6aa3aa525852b14f7430599214c52acd31462ac4a18e8b1354f9488f9648c914a205f2c5192b33f9011aa5898c4096a4b0d5599317cb254f4f)
(k 6 11 0x1ae4f43e4c74f53936b523a988669f669a7acc2ab0935cf92956a6086ba13510f74306b9ba5b4f59a844f61250e62131aac258b1116a28d6218d66cb))
(br 106
(k 7 11 0x284af0b3202bf50a2c9691d335429b1665f866accbf45d0c5aa422d65b13162334285115299a98a6d6a5fcac9ca1e2fca32d45aa864e0fe888cd47542bf19a19e62b58a866acc4e99a50afc2849166a26b596bec989f28aa4e7b85abe4455315abde560b18ec54f716b277d848c35010af112b57c96955603310cd80c7666cb)
(br 134
(k 6 9 0x28499a6c22c9b50b04425423d8a14d91d4242957e7ba1848c9c489af0989ac45095ec91097b88aa9ab135d1d23a55420cd7aac54aa8ce809af4d58c2666cb)
(br 78
(k 7 11 0x266a35a8a16097e8b14222a82ac4b5a48c1326269b0589ae50a8d6a0589dc989a4a1b5a6d82284631fb6b5fcac294cd5f96228d6a2bd92fb202475fa2d4b17b9053f4f7a18a5192af2d44762a93ac5f61faa5202af24e4150198ad44050593b044064e8e901989058aac666cb)
(k 7 12 0x5995e7b16650a04598a5578509944c91d50afd17431622957f2b11d3356650c359940c966c853919b1532dac669ed5efb22a475fa45612958599631d14acd7d866a62214af2c63af914a4e51558c2666cb0af6683f50ab3628508cd21536215f63f53365acc7dabd923045f88b26d82a14447dabc7b9fa485f623af999b2d4b29)))))
(br 101
(k 7 13 0x1d4424ea9590d4252224f472561f69d8ec8449d3a4851542503358ae6d4cd7ea50c724612212818851b5ee40d22cd52848c34d76487da06cd6aacc669667c850b35aa0c74722a49e2286d554a33436a1a7ca94ea2951924f11435094884dc9d9243486a2af76bad4868f98d90518248c364e19248c9e061b4c70c793a0d1d16a4e98ed78a8a50da8335c63a4612b1)
(br 129
(k 7 12 0x6698229cbf3ec9b5a8c119ab348d5463828a6ac4e2266acdf60cd598d55a9d537470b5a370958ce46097e31d6a2fcc758cac4c4c14d91316a7ea6d623444a5457d8b58da2493b054e145489fa5ac4c4d9f68db3566c9)
(br 136
(k 7 11 0xd52cc4854a0f31d27490a95aabf0854c9094886aa454e12e36c249392e9152896a13375144ad5548c6c4863a48b548db1d52c5122638d73edee8d8c746d2b8a93746c95b1e12b12264d9f614a26df31b0f798bed0622cfb46cc71137da36b348863c265644c63cac63c6daeb5)
(k 7 11 0x44c6bc348e9ae95c24a1909ad86a936b51926aace261666096afd8d8bf11d6a99ab319a89922b57dcb41aef78a85a993278690d1665fd0e121a264b04b510d3d91945acc5a8fd64a6e261625abdc5891d5fbf419d7e60c2656304419ae4dad47e8d719a6ac74c20e6fd2447f46ace3619b1916a166fd64c4c5f8a2a92fd59c75f6a1)))))))
(br 139
(br 61
(br 106
(k 6 9 0x139245f22972180abc25d2252921152f957b143c90a5891d5092d14d276f93cc84a5c555e4c450df71d21e4edef2152afc87a02405421ee87a944853380a857e1362cd4d50c055ecd)
(br 88
(k 7 12 0x26c87abcd7105315155796c5192e712cc097a7c54fd52852afc97849ae14b094548a91525ca5849955f371ae4b936444a526cd75984266f313e55f1b0af295528a88515b150da56a1ea5848294db091ae852129165842a4482832eaa87c24ca9b17e65a95830d019449e77053ba6d8226283244d704e5f76fb4905406664e5fa1b533272fd286d78aabd969d)
(br 82
(k 7 10 0x3142b53612799b2c8f9372273350ab52ec108512294a859a242878a17eb35aeb321e44499d25318a88ec848ec24fd07f9dc3e6e43c8e90f66a85111facb9488aa142767f5693b87b061abf09b9fd33849fa90865c5521688fd2a4213558d90291628d11377da12a117e4488d909374a51b508a168c3c2250250898a42897cb5d9aaf)
(k 6 10 0x54cb5213f5152744755ebf0849fa8aabd7ead042c3d022fc35b4490a6ca110a26efb26e2b0f1f2d757b344899ac5))))
(br 55
(br 106
(k 7 12 0x7bad5214544e93945562598f711b4ceba9cd54959f2a55aa6c1931b3ed4e2fc5fc454a10188a74c90f99693129622b54dc9c588cb4b8cb8a96632d4b1d0a762890a5a9b5a9671311b5383b996f9197014d8f914afb14e51997015f840bec7da028532d66cd)
(br 82
(k 7 11 0x9d11b5a89d60a6c3053a3061a21eaab0490ad636a70738493a1cd6a66acc6096a4b9294354615afb15aa313b425829b1829734c7c26315485095f98a44d3b49c35e4f0d1364c53d53c6d6b1108d9f6c12d54e1472b4ecfb5f887cecfb46d668523a3a88e9d546277330813690a304e6f74192e2cdaecb)
(br 88
(k 7 11 0xc95392e9135c609463f5969b11d4c47b9fb3b4d9ae22aaa9a27ea6ea69d09135e960c148a9cb39d99621299d4d234ec8ab2c888f92ccc19d909455975516a84c4d370d064a9d22444b36b84893b551827c9fab51fa691315ac442bb2d371b)
(k 6 9 0x9733652c5028ea6812759abf0989f29b8dad4236b56bacc46e62609f20694da5d5a11b5acc49711b5abe44c53b4d91b15392a759ac15386916a9699642b5c948858db3566c9))))
(br 82
(br 101
(k 5 7 0xb12cc0857bcec7ba8f2741afc8d8fd3991f51d06af)
(k 7 14 0x52d153351121446d6ad704c53b35e225090b1b056c86968a90a66becfeb30ad0fb4ae5e4ce36a160a5c4348b27582464895a8d54259a21290b146aad63e31422e4e4c512354489ce7ab5888556967da372f19a1130d10648912d55a9833b50a9c4299a8490941842a5c42a8e5625ea126225e4e857d88499a429fc3c9823556a4e90a839dafc42522434d59d884b14426629eb3490a629ead636af))
(br 88
(k 7 10 0x8da26a321260a9c183276588694f4ee36855993b277391f260a23275392b3ec88c6d2e910fe0895ac6d4e32d0d16a53e2b1b51b5c84a2a10d27672f99d81b56a84cc4495fa5a85cceeb59cbe49c94f6bc563646c4c5398dbe452cee2629d41c5596af)
(br 76
(k 6 10 0x12e913344bab424e776a9aeb51291f29d1157d9f287b559abf062a5d2210ac92d5aeb31668a9f20a12fca76abe4b39d897454b319a5abe63645480a12b30d6474d72bbe596af)
(k 7 11 0x16a9108151901508808e23e522a75a89dc0425afb3fa0566cd0b3122f99d91529ef94c636658cd166314cd7ccec66c6c4c6027cb2d02af01431b6b850b559a7f11b66a5d661664ec971ab4b8987cb064e9110d9d8912d52d28636d713a28636234208e248912b56ab354e18af9166215f33b09159a627cc6c3f4f948b2c0a6b3082338a6f99d8ad14e8693d80acd3109da9ca6f98d8f965a355ec9))))))
(br 145
(br 61
(br 82
(k 7 13 0x9b111489fa818852844889133c0cf766acc5095a40c81bdd6647493a45968f10f4d90f9d845521889969b2433b338fd9b8889966793842953114edeebf1960c590c0d135683f59675196998ea5c21e7bb3566d7)
(br 88
(k 6 10 0x11132e4e414c55193b31d662b52e9124e6a8d549c6a93af71225493a779d93232c549225161a262a2a1f472229dc9d3a7782a6c8293b4149da0b454889924f054e8b353425cb363c162ad7)
(k 7 13 0x33418e916299aa92cc20ac724e898c79db15222422a52193b1d36485aead08ea76c711d22240d0d4451f3b63ab52228e48a3a2a48e879206559dc84446769d56b1cb32fd36284670a180cdc43d0150afd9ad50186769d13a90a5dae20a5153987a74a2a0282b04274ee27543210356929d63c0ca293b8ebf53631c40c8563a6c8193b5093647b3420b4b4e52218f2d4281ce5a951eea166b5d66c9)))
(br 82
(k 7 13 0x5a9829b2cc5f82468a4b539ee7314e59b3416b0d53916304b54dc9c35cad86a0a4acad35e2a16aa72cd2b22e1e29c43d4e6bace768522a7e8899ae6b538f744d461fa8aa1ec14dc7c244599224baa58a484909464dc9c51936f75f887a6c5fc9c5f936f724e87922a723659936d75ac4419ca3c9c4c5459595af74d895b152e11b939ac3061e56a6d4f0308a99a9b3392e11547ad5aecb)
(k 7 13 0xc7548c75696a9117e4c56a9b14e5489b29d6a32d0140d66cd04852e16c9dc849753b146392ead12747ad5221aabf2cc7b87bc0e6220298c9ea68d9014c5136aad53619646d3659ad5ae2fc1aecb47840d374743daab566a641dd1125c62a8c2d85b9da9c63b2d223545a9156aa6493a8a22327868971dc88c9d3b054d89d85b63a36a7236b32aa68a6c4db2daeb1)))
(br 82
(k 7 12 0x1f6a14444a4cf03a391140deeb326e254a133aec3dd6619af728ec165a3c22a899d50560a3a206484ea40e5282b055a44456c0c4364ea7a26a129e233294164ecb5da5c20b4520a8890599a43290975d969998bb90c364ebf0455eecd598cd19650d148d90d7ba452110a194ad50bf576d7)
(br 88
(k 6 10 0x1762b52e4250519659ced8e9123624f058693b4153a9b12a4252e0bb8d9eeb325d0a28b0d24f054e90d3dc994152225d8ed7)
(k 7 13 0xcd07eb5da219689a5cd72fc8f2069d66aec6393631d226bacc629765f9092231d63aa48a903445223ed153f63a454fd89847aecbf2ba4ec9b8fa064151588b1e12111909fabb0fd4263e88b1daead1194164e3352e44c195197ea06cd508fd11e13b1f4bb5c40d054e903909057e913415829b5687f19cf731c63a6c819197bb34285fa7bb5d66c9)))))))))))
(br 123
(br 97
(br 95
(br 134
(k 7 14 0x9d88ea829dc25213690a811ae908a294699ce50ad110a79879c55aaa111252848516519862a4fc4650250c550aad14a1ae42d3b47de66d8a857e162b4d79d9e71542ac43ced249d3b24e9dc2d460f5b4a94af9e69dcfc888753b9eb4d99850c2c529033ad34f34ee42a909da7e8d22c9d9e67b2c413f3f42916a1a488b0ea46915429169f9b9211e71113b3ce422348929622a914a294c69d91f79ac506b5)
(br 106
(k 6 11 0xc2408633cd4315056c3dd25373cab485a2a8ea85172116a27d428889da94b528616f914a0e240a42a50bfd162a66a42a12421e475508a538ad53e10290a948aa42a17989f2929ba2d5b03)
(br 148
(k 6 10 0x21442c5435c838a8a19471542a94102f381903688f31234da7d42cd1159087921606ad1154f9f208522d43494dc712b44dbce06b5)
(br 64
(k 7 11 0x49c52cecf5548a927cf36689db16431124279c0c5094a568f54ec7b3ccda1169d99c7b276f39083d45bada76ad51c540eaa18a8a5629091ae853cd621172111648d1542c0d5a444f940ca166d145288b5355240d215682152eb11aea107cc2cce344f6a5266909066b94b42e3aa93187a99c19e2a90c0c40cf533c2cea10a6899aa12941e642ad12145aa67621288aa4d148425e2290c0de737)
(k 7 10 0x162f910a6693b276b113b3aa862ad114a5893e276a57989f2928b56c0c284d1297033a8a5116b12b436aa69a40de6162f940c79b4448516a99d88aad422d5a284c522aad116b54fc0c588419169f5abe48581fd4acd8887512eb10f6a58ab44cb37)))))
(br 143
(br 85
(k 7 11 0x27214a6f548488fc7f818608fd8e44d0940ca93053f5712e3b89b638909225ac344d92a2547ec76b9ec095639532315a64cecee2b454a5c9187ea153912b152a6767711291a7daea3242081304a13ccd4a9a7f218a8515216b94f531ae3bccc52a7e4fd6e1a1ac6086292a79a68c194aa6771213c92260a9e06f3)
(br 125
(k 7 11 0x4dd290c14543aa5d02455aaa907b2dd2f488409d52f568a76485a94e5ba44c916ead94c0c5b8972dd224dcb7568b764b440cb2f9b92f40896a8b3544492c0c4d56e51c55aa14548512c92b490a943689b52ad42d606c194a7c3054e20d3e26c9f3049ba62192d19ac56be2a4ad0ad0eec98aa8c3f8ad41ade76c7)
(br 157
(br 99
(k 7 10 0x1154ab2468aa425686ad0ea8e99207ba1d255aa30b75888a95248add5a8311556952222850bead2a41dd622be5f56c5546d722a60889193153065e0fd46a71821d43ab44889e55235d6a3052f0691d4bea30fe2f8652d5692b9ed5a9b)
(k 7 10 0x11515a733545a844dae8156a2c408a0addaaa90a7799ae4a4c907b294a945b5e2628a9bab4c911651a6ed78ab442d4a516a2d62aad458b1294214a5a0b0479ad536048ab5161ea56a2d52835b86d22a9ca1491304468852a479b06829b538c912228e2ab11228aab49090a5153948a9490946a90124a2891c4910aea945ad5af0d))
(br 165
(br 99
(k 6 8 0x2b43462a3247524582a70955885ac44fd0eb1556a2c4a88ea548354877252b7569ec5a95aaf8ad26291ad4c194886a2aa922aad21a8aad4ea9b)
(k 7 10 0x204d50569ace614c7b15a319153acbd021234bcea9b6a8a1334c12d453b245a982ad94c0c0d7533987eab4631fa4be2a754085294f39272cd30429cb781a4652d122a5496a489092a4c12d4d612e244a95ba0cf61294f8c945d0c1a28b35adebe25cd70635b8911a2c1539ac294b525ca73a8c11a2529d53e9b0b529452ab506205361a248ab4b56ba2e5f0d))
(br 173
(br 121
(k 6 7 0xb50a76aaa49f15219b4568c4428a8135935504d54dc0c6b828d52b718268a9cd627c2153ea52064fb45370d)
(br 58
(k 7 10 0x12ea929463ab456adc51b5c1528ab1d463446aa544ab1c295a28b5b86aaa4d115248c350307ec7539ac2a4d74b8d51524a97d6e1a2a925e91ab58e7b21a4351681897c34898f2d54f8ad0f27ead4818a98ab458e9b)
(k 7 10 0xb716e6b9ec5b90d3454e81868a9ca3638c74d8688a0a8e1ad715ab70ad2fb1d1620c51b5c2856e18ec918ed75194e6b31d7c26cb7206a731d22464409e445adc1fb1d5a12ab718ea325c454cd4aa9d921463dd4c528518f70d5a95a8b2a645546c76b856a0cd726d3f4d)))
(k 5 8 0x81868d7d8f2321a45686819033543c9fa68b1e467513e4e61a91a07290d54a60613f434ce1af3))))))
(br 79
(br 125
(k 7 12 0x314d1284c11a2a512160ab46288a8f54b6262b607453aa048e92d4862625f218185ad8460bd440ceaad0852a6927aa5ad18a85696b4d21e233711d4b62621e221022d44dec26350cd5038ab5423a3051d7ac5456c466ec72de122d12075fa58c1a39154852d22a60d24afa43039393112181b045ad8e345031a25a98ef5afc566e5249696b7acdd19159b5c445684aad4be53c0e7e16a90c0e5f29)
(br 107
(k 7 9 0x25251911798b50ea79ab65e21a94a8e268b2527992922ac74365e2b45ab1d2991a6c5a952254455f2852d442ab626ab1215696a152ad2d4f910a54a2ad19b9572af213e5561225496b370a72715a3d5525acbe1b0b)
(br 137
(br 85
(k 6 8 0x50d2c8912317f42d2ccec110a4483a95a4299d82a712e28ca9448b5142750b5a5a345aaae8560828e2a54a242556a548fd2a542f928e5166e40e969f94b40cf59ab046a77)
(br 148
(k 6 8 0x15a2dd068b19a1b5823552251ca48a6755a85696a53103a599ebe9b0c934522254a1142d166842a6c3450a770eea160871254a15a84a8f910ac1508910cac1689debebb)
(k 7 9 0x3055a106b57c91568c2c3a9a2bb18262a6e1dc569825328c5391568854c2c60aeca7373aa0449686494446165dc867e15b0315b4914d5ac464e22cbb0c1454a6444f533c2e6f0d0ad20d162a43ba54244a93b8a97aa9d7651d43050c9df228467909d536d5)))
(br 83
(br 155
(k 7 13 0xa530642304d1284d512950a062a34622284f586829a060621286b05e6bb0cd40df2448853d5152b233c0d82ab0a94387ab4419cf2c1182a13a8c1798852a49128a8e91d7ab061a0762f879338a9299d43e95247582f340864a24142752b48533b05570b)
(k 7 11 0x11d4861a55c2c2ec5321d0216d8e6a8445223e50a530856099d57230ad2068a40d11869ab271e6445aa638c121491182889ea6d86cbc21288b1c84b5431e124b62a5261a4a6232f048c468a445aa86c9d361431544488ca44b4a18aa1288a044a622d529297c357743))
(k 6 8 0x4a4753cc4b4a14465e445e74b0f53442d6b2a2c365e52454c45e70b18e6aa524a488b550d9392922a90b54c71ea508ad2a4b51eac12fc365e9b)))))
(br 151
(br 107
(k 7 10 0xad0930be8b56a0454d02a92224a4b1116ad2962a3f42f8fd418db1540b4464891272855286d0929da1484a8a9158891212429228b568a527617d1693109454da48a1490bd5522544aa1c9b22224444c44928b5ac34455924447aa7715548a8a769b5a83da2224cb4a9e2b3b588952769b22a44a9d5ac7)
(br 125
(k 5 8 0x509eb21409aaa91112a71940b44262815d95a2b431576568a764a064303)
(br 83
(br 99
(k 5 9 0x8ab248ab44da4351560d2c569a2306523aa6c4756212a4491b156495a608a92b49eb05373b)
(k 7 11 0x935698a8112285b542221eb218ad4d021430b45488cfc50a22445eb216aaa488883262fd1fc5d9926d8ab443261645502455114ec548dab9c2c445451b6165d86b3fa066f0304dc9cd7e8ad14284ed4ad114b1d48883106ad28a851268187f7a90a816087d1ab09474f512e91548b127aa7aa4c126c8a937a2868b26433b1531123a64bd48a8d1b4921193152d2c1a7c0cdb0d))
(k 6 10 0x36922a186a424b4f5444a5c35a2970ad24286a95167f31c21d4f22d02485aa1434f22e1a22ad50a93064a2c4a92d52a1dc360653c3090a8a89ea7ad49d8fe3a90330515a7ab58e9b))))
(br 63
(br 159
(k 6 9 0x40a1a295aa5589dc3490b54ab56c4c344c75894a5195afb13b8687b4ed622770d22a42b454a22d5ad710394a1a638c7356764dc810c9908913063b0d242d58590331df62073744d56a7)
(br 167
(k 7 11 0x4dcd513b35e16214589567789be48aa161dc3ba04ad89b4435c9da9cc64cd3b23a56c4ca68b57c82363a56c4d824dd138ad7cef0d266c70d1336164d879a6c136673ce76a78a8569927d8b5294ad4dced37908912b62703)
(k 7 11 0x85b5489856c4c409ab4315b378aa2c6b8539dc58b5e1608931a145a962559de26f90a532a421f7378a8a52b41de6296a046b95b2989b44294b5998f5a193b3d48b12e8a9de6e35c31a145a8ab60a2a2b4c1a49dc8e8813055af589c3426e4626e1a29c26daf238ab1c24a2b66f157d8a512e24294a6df252a442ae8e94ab62703)))
(br 159
(br 83
(br 55
(k 7 12 0x102559216ac2c429223348524556244852a5ab1310b4490b40d221b436aa488a06918691342daab70c931e76192324b1244a93063b0d1924452254b561631df6a3123a486ac4e5a15291252ad0a948aee2343)
(k 7 11 0x3ed0246ced2910a4b8bb1769729854b550d51d7c484a94a91a4298e23454a5c8e976856a8fcb71ae649762ed022145daa5aa872b655821e9f1d2b44aaecd72994d4a43562686d7c5da1e862345da1d6e4f))
(br 107
(k 6 11 0x14254a1c5490d58a5c4b4ad23a774a9212a542ab0a12a49718ea38a8429156898eb12b4b52a62213b51aa61a1625295a54a048885aa2a42952a39dc36265f)
(k 7 13 0x116438a925c445aab741864aacd5152d12b4355520d53d92e752ed42568c9284ad5593cee1524ba045d8a164860a863a56c340f71d2ed52085a0d52a10ad475525da556ed52fc4c244c950888a2ad55488aa3288b44a9206d512a2c5a34d0a528da3294b98efb)))
(br 167
(k 7 12 0x1330eea98fba4c5435e670d0f3538c743486a6e4a27243592a7908d54364f0307caac55bcdae0a3486770d3554f0b1a27c85abe44894a56b4652214f526a9dc0c19315519de1a4550d0ef210eef940daa3e492a5b030a38a9f27755c4c455219d881cde1618f0d0c790c0d3627631e430342df625c2ecad68828576f9344a9409213e5aa869dc40890aed2e43c0e265f)
(k 7 11 0x2463549dc364e31c6a98f09a1a9c346161525694b3b45606fb15a58891aad526382b58f438a87caae1616b3b276f386b5c7c9a2869162d4c92a4649aed1968d515b0d09528cca55d12f914e29e5286b450a3546496b0d1aa86aa45d992d17a894b44559520b142aacd553be4324d55390d1165dc855a242d554d0c34522254d164840c555aa33b89b253572de0713))))))))
(br 107
(br 85
(br 90
(br 79
(k 5 8 0x222790e24451f24689cb532059186469ba49ec1491d65a853891310a713b8990cd30d24f6b3)
(br 89
(k 6 8 0x1dc8aa272d07e214f71132c8592d2323fa084299c7b7a891a1687216672927b8889944c43abe1f9c4ef0f)
(k 7 12 0x42c14d87a3f3b4fce27b2245285144a2a294a9a24bb2768fa7e224a5afc56428b11f84a423d53142c3bac62a435214548aa1f2d4488a977213da54162799966f06b65c7d0f448446769187f1f09baea470f3d87b13644a343b93f43ac62ac71093b9ea4d90915390bd51e216f526c889093d4a28f8a88890a242f5444e28f52887a1c87858c3e264a9dc899e66f1214450b21b413891189a3d12a9)))
(br 100
(br 138
(k 7 11 0x274b10e29f11f4ed5a27c988cb90a54f266893284cb4eda42cd6224d5a2748533542611422743e50a66a848f89842a843c90f31d0aad27692658b14853110b2c61e9098f4921e63a431d4a9dc22c952a85258f2310e163493bcec958791e48d3ea3)
(br 135
(k 7 10 0x10ac712a09c9dd3b3b8687710a4ac8d8e7b18e4ee1a429ea4847a9232d4aa245089cbd5222459a14991cb455e7e25a9cc8e931d42acc1953a668cd3a84e923393352a46450c749e8e2286929b86b4acb50af9)
(k 7 13 0x10b3f2cc2151ef90952249688fa24977e99b354f88507b668fd4b50a9f5981dd2a97909210fafd1429d12acd28a55c91668185431d7ea15f31304ba564224357122cb7c8255222729142be51e1214d52266a84ab919489fa85122f54fc2c1cc9747d2123e9a9ea4ace522243132549332c4a89ccecf64bc7d3b0d)))
(br 102
(k 6 9 0x23c4c922428204ef0f4a887a269547be4446667e9524ccfd5089d11a4a90242a843d6164b6264dd3f88a453e10b29323aba1cafaa67710e7b0814a8852054225a88be442a57534899e1eb3)
(k 7 10 0xf68f0f652c3c888ee4887b295030d11e475211ee1e95091868f547e1210a7ad4c4a5213dcec42c8e1e26f09244858891107d468234a2491f63a818ab1c3791510a23a774abe47c9ee1e2747c844ebef9489bc454914ac7d9611595abe6f10a25a8588a569f1124ecf60f73b8ac7c59a561472b2b646274a91123da143b912958a49f55b159dc3d8eb1))))
(br 88
(br 99
(br 101
(k 5 9 0x22223e938acec27884a2a954390d424f90da065aa9b49d1fc55272f22284853cbe2af3)
(k 7 11 0x7c8852d62213a24d0af9868a3083328ee6897e938a90d2d44b5f23e61a88a14438d12fd27152dcec454994f9154bc87c8c87ced0e0ef0909f51c55e6087a5613230ee4bc4492f4abcc3697e44ceeaa07d309473b68c55272b1094544cc448a9334b97828c938ad34ada1c88a12999191179842c7442a3e56c3426f2d4296b1114f2fc3250a4e8814c4dad14990f51c56767b))
(br 134
(br 121
(k 5 8 0x9d9294a2573f42afc9f94acb10647c7e1ec54a96bab50cb9585fcac3bc7e7632c4fad65f15)
(k 7 11 0xa9244b5a6cac27c4ad76930849b526cba6859b2c2126d65cad0f2f0a2a728759926274599f285454b5a4817f514295152aa45364e97ad62257c1bd265994e51436c550f2f65c2c9f9f22b4ba8f652a044097664d152214a325f2930a520672aea1d3a204499475109328d4b5d5483d90f5d5a87b2141ed266125e21c3ba4c7e409b424ccb4e90a10e9d3bd1497c3c32d0e97ad46590f43a8e2b3b))
(br 78
(k 7 9 0x1773f1663790f2311d4968a2665a9f12b499324ad0e1ec515f21774568a1e4617e4de5af99dc3c28b1d4965655d25689250bf2864b457cc2c1f27b24e5e858a91765fbe428a7728a51cad26d19d84a9972b14689976f903d9dd764ed46d14384acade715)
(br 64
(k 7 10 0x464a2be48c9f30f232222f9a2a44429194454aa9087196f395887a5e5f98c65a1d670912617f2314950a230b0d185a56933190b2ed0e1a254aee76222499426d16617e6321d422cc43a76d164a168b15)
(br 57
(k 7 10 0x97acca992f95a4c499f2455a2548429526321e9959c2c658f93443f90b87acd0a4250b43d2a870913d915958d185a7c68bcc36865be52244d0b1e636a2b2b0a14392543d32b328e13e87a1c99919e6d113e444774391143d0b4cbe50b45)
(k 6 11 0x930fe4b8975fbe422a934292e43c4b8854385f9b527155db44444cb3f84ca14f642cbb0fecb43acc3684393279cac8aa13353e496a2a4468ad14292217e7b4ad6a9f))))))
(br 100
(br 89
(k 7 10 0x4aa868b0957a9432b09186b2c3d50f4352a297295090f4c9ec28651c552f18f0f9584a943151432f12d63c3cf72304a6471529296c4d0d3d894c5451c4d0d95a7c5090d08d399030f042cdeb29f10a1fc524fe8540a1b5f3187e8a2a862a909cc669eaa2a045a9230d3a8fd14265c85330b)
(k 7 11 0x10b113465a228ad186a744ecf3b289f1de8a13e44cee5092317c9749d14a1926954ec84858976888f6393f4fbf4859e64a5260939bc852a1e642d3b49c861a129519ec97a161a6769368823e469d9ec4be76f3638509eb294fc5493897b2e2a24e8ac852a1227b28c8aa9e1a1e70d2470f11e1a5314e94f156381ee47130f70d0969eb293092f9891f90c5445531a490d7ac2d3eb5))
(br 90
(br 79
(br 133
(k 5 11 0x3d4a11433508aa85113d531368f652a3c98a427aa741a6921c4917a859cbe230d)
(k 7 12 0xa4c5463c446391156c8c9aa1b1313d2b6123d47a9b491d262a23e223d4ad86d6c14f312b65e898ad79a2c22b2f6390d7994922b2922ac791a6c0f345a866a14950c55139493a0e298c558e4bc4bcf71f86d2c2ce122cca18983892af509498c7538d24a18a859c250d4565e16709436a610e2544b4cc24308e25095b159191f42450c55e72b))
(br 82
(k 7 10 0x1e6859943ce3e4bdea3cd969d11179a3c888889ec3dc56422530f0e250c55110ae32cf5444f72197a16b310b7a93f88aa454838922b313b88aa4599ee5e4eca0bd42ce5e20d7e47c44cb8591124488aa5e70d)
(k 7 9 0xf342c85c9c1ee5e85aec79a5e2ecf6859232630b1ed1e9506b26ca990b54deabb91aa421e5e26a872fe162fc32e124a6232f17f0b2b90b4eacc84885030c84f73b48e1e26c5250a4eeba7b12faeb2e22c7)))
(br 86
(br 99
(k 5 9 0x8fa227b0186967b0f7530d18ac8e3e4548acadea3cc4dc8e229f)
(k 7 10 0x4cc2c7e93a4650a9f1525994a13b10b0b8aa042862a85a2d2647c3dcdd4b22af32432321210b5722aa19b8f305b79c56932b149434f27e84f5435b0793ad26430b4fafc25cb3858889eab3222d1254f6094a44f6b30913dc843c87b48c354a43cbf0512fcbc455030d2920a349a988f9b92b4bd0d4de2aa92229b92f25f2b2f94f57d2f8ab44264ca17c3bc3c8f28a5526bb))
(br 102
(br 89
(k 6 10 0xcb252a1c44889ec2520ff3f409ee23231421a25fa062265c2c8ca2a2462245519a588110294a8440c24489024dc46462624a5024468e7b899132149194e56444a122250cdc3d6de5fa047aa76169f)
(k 7 10 0x1ed0b2461033b3ce2a9306349885a06221263dc8c3fbcc4ec2da2a5111798f585847c454aa9111a99e61a2a11426d26e4611e79c5445542fd9581b66ea2a049d85a7c4bc52c3d264bc98a330b1030f25e4793a991224e93b1365fc4485b2d02a57c92311e97c543d9f225f458aa7411e6d88a263e492a522868a96c8e1e2049d85a65a2bb))
(br 93
(k 7 9 0x7cc3c284f62142750a7b878a29d48588cbc08f3ac86221eb214b44893a3e47b42d161f230a17e93b0b091c86228582fcbcbf12f4ecda8f8a87ac55523e5310f997c342fe4697c54486467c95d0fc818a87b23c9998c2d3a93)
(br 89
(k 7 10 0x2fc87a647a8858890f445332f10a2a486a154a2a4429530f15242a964687115244a9338f61ec8742854cdc9d4cc2c519fa25b134350b488223453a8fd4c9cca29fa8aa0497c350a1328507b89cb485bd53a9f)
(k 7 11 0x13f0d44422228bd65e4fc541f33b8a91142c3d851be47b9da1715508429531143c7e9530b4c8858754a5458a91542dfaa121a8aa747aa1a858859f485bd62aa94f90d42c9187b9da171513b206168693b42e2a850958f99dc5526215e613293242f385a744f9117989d9ea8f85aa54abf)))))))))
(br 102
(br 85
(br 89
(br 135
(k 7 11 0x87092a5a1dd5349a3a3cb727a3043f8ce817a81350e1368547d26b72310e22f1d4969e1578ecf519495424dc9ba1e227ac2c50a5a7c894a4b4748e93132a68b8c12058a204a9d065a27c5319d4212b0b1424a903417a8670a940a3c50c5c40d4e932b)
(br 79
(k 7 9 0x10b1114d8912849e9ea81adc8cb19371714288843a8511859632167725a33996073710a819422443f90a40a849a23440cb29128ea192891284478a633a052b2b08d05baba1582234574ca7f25a3d84133a15421cc8f2629a99c8e9ed220f53ba750313)
(br 71
(k 6 8 0x22b4711d84854c749188ccc3a90909b46c568e456a72b0a919d0e4942d9c53723046a15113d646324910715a9236f141b699c3baa68f13)
(k 7 11 0x8532c32e16153118e9642c90a549827508550b248591510b0b95859899133d9115b88a85189d1c958918ca2a2ae511224acb3598ec2d96216cb19633ac73711a27460943611429b8e8f548c4ebe23b1540c1d467a39294d4f94886108d65b0496a4433a863b13232928ab8cea1141a2b2e3a142182594ad971dbea2b0b12d898c1204a1a492d524a194c5e9e7f))))
(br 101
(k 7 9 0x13f7ea5c1dc9b609bc4b8ee122978f8a5478f31022d6624648ed3d226f12f1f8ba5448a622467e16a958a88152847a049160c0c1c4813062e1dc60a3289a3c8aa32266167f959112227122e811024288f46b063a2631747485a671923b13232a7913af9027f22289a3d22f9)
(br 83
(k 7 12 0x42c3bc4d0ac111d3263e11d2d85b6496b31284914a842b053f1708ad3d7623ef51dd9213a42922c14fc0c9d888cc64643d0b22f03a78339fc8f43c9186785a7e6e23498c0c4291a4c899324a21933138982771235d9228ec4626f9)
(br 77
(k 7 8 0xf907147aa4308a39ee269f13e951f244d3e4a887d05115488f47c87a544787b4fc4d02c52928989181847cac4790f3bc4df211f132570f5481851b2b26251e5725142489021dd1a4c53526a7cd142e8c34142c4d3ec1)
(br 71
(k 7 11 0xf521e4456a60aa4446462a63bc3e76f90a53e6222ee2b032069dc7c2d4c22b68722a10ab0a061f3b7c8914b8751c481cf4408e28d5283d4c54552587aa4206768abe448c0d832b1423b9ea5482d57648cee064b82d657035283ba3e7acd448c0c87aa58229288c8c9588d42a2210ac13bcedf313)
(k 6 9 0x1f25491a4bb145b81e48d98a82b78fa5443c43a7c39c7c27e854fc4d823cc4edf30f27d1f1023d92f134a88589f8ba1ef910943d1ac108d60c7d8a77))))))
(br 106
(br 95
(k 7 10 0x16a16d43151024a4b53cd42266122848187cac5b96a5088892ecb285024c4814442da853f170812253a2229f5a840bcc449458aa7d424953728445e4aa09b488a054b0312b4c895a94e24085acad318584fcc62e4b61e4dc5dcc49ba62a52d622f9)
(br 91
(k 7 10 0x44922cb036a0c891228f52c0c8990b44d1153844d4e9112b3891344522a565be4444612462611261226919588ba454e9f2220e248cad0e22a87cae9a282712447ac467624c9ec449fbd54ea912b8492b8992b8787f0dac998889a1287a24546564a4cb89be5313088bc9484a3b4125623acb8bcc4e243d1322e4ad17a8c9495c74898a581ca443e5689be4858224decb8bcc52295)
(br 93
(k 7 12 0x85a1c5289d1154a4ca95a959644497c55361ecb547c0c87a26222874d80b54da1e5f1144d0b6590f445134790f44487ced230cb98c2d4ef90f50f6778988ac0c1b4f987a128acac368f53d8f591c4d1e4551122b2b1324887aa6647134d87ca454e9f)
(k 7 10 0x771e67ca3c14315445522443d9268f1068722af381917445f29b19210e8bc3d5243cc922e89a2245d0b98a45f2a720688a3e51e264549122731959131133dc449ba3e89a57155089ea2d4e2448aa847c949293138bc45369f))))
(br 78
(br 91
(k 7 13 0x88922cb2fc14b3148c0c51e2612331224a5306564ad25183495f9110f28892260c0d4e9f2823d5823d4a712552afe22a922a44626223155390b4750f182164e32b5fbe49888ebe50f23a9991d1f30fa0d4ce211434a247b3e52295222444ea4accb948891a49112a75b087527c609fc3292a194957ca469643c8ec4c7510332e631707348ca48c8ca929ea3ac44b2b3)
(br 89
(k 7 13 0x1032067f2061fcbf429970b1225f8ff1701fec2f591894d0c2c9021034516da32388862e86bb87911818a2c547aa465252d3d6a70f9588511d464eb8b8594b42c254d10eec1a4cae2e4c4b5a176f4b54328e8f1f268881a48f58583d2866522319a39ec858b63dc5e269f)
(br 93
(k 7 11 0x930ee22ac1478409830f5fa7c948c1928a588888a7c810c94453e409268a14a4f92b254b452c452303065a3cf62463d92f111825fc2c54c7b2572fa2c55263d414ef51de8b1505f5f87953c443d8f560c3c3054e2927b42cef134fb448a945294389a315b68888c9609a298a9c28a7149afc6a1268f07149afcca2861de565352989a7c4789b87a4d2af9)
(k 7 11 0x22e9b3e443d173cd3623d96d110f49aa443d1742da23e592a71060b654cad1e1eb0b53a7c54926197172068888328a7149be481aa42227c9d52612653d4ccb8b815e668385885c9446c45e6d15284b2174503f25a170f0abd4d279596d3ebf))))
(br 71
(br 121
(k 7 9 0xb72d50995a7c3d85acae124acbf256b58a9372fe22a916e5d8b72ee4a27725142bb2dca90cb5b93f26ca9ced7ea588b4427ca911a4fa957e22a9302f8a136c466e9f5d893b2d2b12232ed2a0c7d6e284912470912f54d431509f13e499b4a99bc456b03)
(br 91
(br 169
(k 7 12 0x4cc22491a7cac84a23270fb21f2b1f71fb18911f2c9a78cb4ae4e49d1f1fa2a62a2a49587cac7f4d1824a865cad6649d1f81840d1f52c542963e122a565c6511689d4244d1658954544ac3e572910f444fb549f24551f23f278187112a8aa1331246562d296c54659f65dc445292b19073348b67ac3da29914a3ee0614b0f4444c94b1568887c24529831d4548a90f7ac45533b)
(k 7 12 0x489832b12252acc4ae1e89be44c8a5264e247d2303169132fb8a852bec52cee1ed112227b474ee064cd137c8999f69da95a31112d899139988cd051d9582cd97330cb226623e8fb3d5531311d4551965cae8e40c959197dd34345037d8a995a1c47e064665640df69997888c0c88b442963a88aa6776119689865a27478192f2fc40ccbac97f6b09f309a260a4e560a58790f8ab467729))
(br 79
(br 149
(k 7 9 0xa13448aa04318c12d5274d16a991269e96612a935d898a2a615aca492a2649c7326c9697e5bb59270b71331d1c5261e26498a272946844ec34d2622ecb589ca4c32326212b29292306c6fd29b1987849cc6c12661207326a84b314a3a8b6c112a4caec98ad62b53)
(k 7 10 0x5acdcb3048ace235b1525a9275fa2c9b875223375988ca151121c68a66b6bb10f4d64a51487a3f29a4a6c445270bf98c8eb622a88d1c8b2a649c8791aee6e13294c8e3f031422d6227a8b5458429ea50cd4f94d87acd488be5761f4a9103446c35b0ea94a6c4dc7acd4ea4642866af54c93540cf916a6794aee8f13))
(k 7 11 0x2d4ada26bb23e899365fa945d8a909bc45f268a957e24451df2689d43ac0c7ab2566206a50cb1369981ad4a9129212cb0eb0352ace5e7b0cb59888acdf614265a9452acca9958344da48accb516abb819032cc5dcdc598995dcae461a2a7206445f2b5294a99da1c106d152868a9c43d374adf268a94a9608a913b41c0c22b2b3250f30a22f95a9033e434436a04c19d92b91a857693))))
(br 64
(br 89
(k 7 12 0x2528b9ec2528bc44f6bf26e2525f21684cde0619d42222d1428346232f2ab1765a1c1ed2a3ec7da850e45d0b4bb242568625656223314266e3d4832549b994774b62650d2b42c5da1737439232472b42c33a5b132d69191185cdc4452d2fd4cea10f95a54b3a864550f95d2445503446c73715fa18d1339110ef473dc4e5206560a6d2b255130859581ddfb2ba4d4e2e9f)
(br 95
(k 7 10 0x853d49a9498a832c8ca19a3155da4c0f70f4187b9baa417cb62c298c54da2b71d3d61e0c1aba1f4994860d24a4a868a48cf32523a9e64251d2fe2c2ee2a87d8c4c8ea1430ba2c9e6e9f28a3cc689ec2234579a7eb60f70b2224c52981bcd062530324e95c2c25e53176593b1f2689ec81bcc4acbb42cce1cde63da7e6ea5)
(k 6 9 0x4fb4468b2c65a6c12d88a5c4dd1396a7d8aa91a2196f912b29f034d888c0d96875289528494b448593130515a98d1899dc8aa229492f0bf239585389a6d3ebb)))
(br 148
(br 43
(k 7 10 0xcb13e9b13665b4450889a8492a269b4faec4f89f1314fc7d363e596b5052cad063e452b4596b71325094a1315aa6460a95f24eca88bb49a842de5620e764cd96a56882d4c2689432b09597d0abb29695a464ade69b4fafc21d4232c3d9fcbf5289119632da248a956e2476717737177131124891345c532a66750cad3eb3)
(br 57
(br 89
(k 7 10 0x2945297e7b04a8a152cae5e0f646cfd0f91a1c9ba26a58a5aaea3c4d3624737223432921de8f135d8c123244d92469ea81a444d42ea6cc225576a195a7c27d1a13f030eacb226f54889144448b2d4ab7)
(k 7 11 0x106d12063e48bb454a64a9c345064d83ca6d4e9f19625e87538a11314aa267710f95a269b28689a9d3ebb0bb5081e7373d67e4dcf5918a19b48d8aa853e304a10db0322ef922e8790f3ccda41b454abf113418d10492448368a959608368a957e09f43da2991ea911f232d3b68a954eb7))
(br 79
(k 7 11 0x2d43dadc50aec4554244d76771a25a982830f3a49130ce3dd262252542488912857640d13525829b22644d764d8b3a6c1764d8f667a3c4f1e1371152acc20cc2292b5889a240d4960893cdc49d764d89b3dd2542bf)
(k 6 8 0x176bf11717f03122f949ad42850eb30f96589b609035d88894265a1d66234b33e44199632d3b3db457ea5091106d11a2bf0953e5220b68b245a2cb52845d1365a4412d5348a5448a2265a9566b7))))
(br 57
(br 162
(br 89
(k 6 9 0x1ec8aa1e87092c2d134450f48adc898c93d498a4b030f987a272d0ca9f8657cc452210b2b21d429f1a21429f2dee24542456ecb12311a68a1216cb22b030593292368c450ea5)
(k 7 12 0xa52fc32d3229cbf52adc64831aed321964c52f53aec65b04bf5289590ea52656ef91422ed32304222879ee4679afd4a0f53e8ea9906585fb2ea72b8aa4a8f93147e22a55bb445d83baed8a5089594789aed362444caecc111f44d2243888aed0b4ccc54e1f26091168a9495a857e9f))
(k 7 11 0xd179afc6897640c445e6d15fa944ed0b216d140d0ea7122538f35faa4294bf3d881a944750995a7e3fc8c42942819970b43acc899824ac68a957e0658891396a456629cbb1a21ed52bf089cb51148acc123035994ec13a885a0c918a985a9c5da562ed4391a16b34388329c98aed32304bb12384a2287afde69f))
(k 6 9 0xf368afd26a10a143acc197035d8d14b87b2123462250848cbd968759849be4b31e64ecf649b457ea516a2957e2456644459a44a49f2c10a58aa22d13a85d9033d86785acd0e2d4bb222b1afde69f))))))))
(br 122
(br 85
(br 143
(k 7 10 0x2556e47d4c16e953590d48d4e4b11522d4e4549514a8a9371dd830d0a6ad522a947cec1e53b5696e18e4fa9d8213ea7629cc5498227c87cee4228248ad4c913ec186a07130f65052a5493e27ca96295f2bf0d27687a048ea1ea91358993591a7d8210fa0a3ac14ed8e9b)
(br 135
(k 7 12 0xc14341830d22a31c81608c7adc867619e46a709f91a6c5d8b58a8b53d8a0ad4c544845ced415289baa582116454c13bcee1b1312a5484a936b5142c98a89527cc71dc21ceea32dc5a98a245928f4485aa3d4a18f4122a92c2c3b8c54da7d832b24a136c72928723e6629ca91926095349919414cd47293238982350e4f89f2355347c8c4ac2e56b3)
(br 79
(k 7 9 0x30642183354844dd9d67230c9448339cc876082a64685a1d1f370c521d821928910ec14789d3045aa1c92a45662d462b05372b0a962891649375a8c927491122b5598a289b23ca29de8f35141bfcac3bcdd8313)
(br 71
(br 167
(k 7 10 0x12f1316a4b94b2b0c19591d2d62a22a60cae163051d2443d982bb89aa45b8a52456a245924cd132172b139408ef1d60c341235395846d1e262d4a9304429529185acc31448ad43db067645460c96160c52d6622d54a5983ed4d83211825ac568f03)
(k 7 10 0x223234dc4a966205532b1660e2a94250d95a1c9194705a95cd591c0e569b13516660cae164d5219184b860d050ab326a3056135642a924303a3c4c44d66166870915492b0914a59983131465ac56561830b1311c4915a983231822b56b150b546c4e076f))
(k 7 10 0x3061a85a06cb0c91aa5ac852a548cb818b522ac93bc4c21b1d6085ba54778983bc4d4e22ac9256b525685c0c2456a4551d60b1d974f18e0eec140e2640c4761ac1658cb15a1431d6089740c9ad2d23135987718a65c0c45596c70cb9589112260c74509823b91b47898b5324959354ae26c185ace9e7f)))))
(br 91
(br 96
(br 99
(k 5 7 0x4fa0c48bec3d9065489d959471533b7da3c1d53ab3)
(k 7 11 0x14150c4c20d429f22624616b313b87848c2cfb59839922754f90b23e4865efb07d9ac4c47da254ceec23ed2b21684a2b4d049484e62570940cda1670947522750a122a98a95a254ceea68f2424ad1329c3aa16bf4f91d4855244c90a4a899d5669d12b5292b3e836a94a957ca217f2726b13083a6cacc626b1322659c2c899072b438bb3252b14212b41d754ad12a6770d))
(br 104
(k 7 13 0x4ec9915381a1e8f1772917652c3423cc74a8732d28f0e63ea843ec7b4bd0b0bb96ad3534798e9510f5561a1075594a94db152be23cc797853ca63e28a96ca6262768f31e1e326161125994b73256948cb97a5e1a912162967627696c3c1773b90c442ecda3ec56a6087a246d28a942cc50c4cae4190b4bcda75256908559ca361a11ab30d69dc7c8793b868518acac4b61e8893b8abed8ea9)
(br 90
(br 99
(k 5 8 0xbe8fa0c485319da52fb07b7d8612453b41ab42765f21e5617c8722b3b7da3c40d22cb)
(br 134
(k 6 10 0xa92844791a711924ed5a506568914d3d8adc851213b8795b2113e4ed2941a862a69095449422268f11f2b54a1c0c6a1419162853e2768f54a942a4ad4488f32d4a91)
(k 7 10 0xa525422e76264295173ba9c841ee7622b2b24288a2b3ba9aa447e9a96a424845f21e2a20c97a765f21c8f93b90a4663031314552a0f7532a61762b62b0f9da2c899329f909134c42653b21e6315256a0a8e0bf5f2fe772181a748982fa562a44c27df715909130e25089597c6d13e9530c542275f8ac860729)))
(br 106
(br 84
(k 7 11 0x43c71109b8a441b61e8992e52c841e93f21c47ced1b112267d87b56895a266f1218994d95c3c97a7e5f276a6c7d064442ecdb3f53844e5b3f1f689852c4c7b1b677692d240d1343e5b4d4794443e5a144909d52e42c4ee3e121a395b3b899ee7ea1)
(k 7 10 0x15d0835dd0452c24508a1819116394144c5054b0343c4ba86429d21e8995a11e53c3d4a29428ab61a43c5dc4c4bc344c4c22957642d2f2b4a898cacfb03da3e8f134f85757c5292d4aa0c7d91e659b6060f695ab41cc6140e568f206fb32d8e91))
(br 100
(k 6 10 0x18e4a89512ac79888694b9497ca59cd426d094c4ca7226256568f4f8a2c2d0f28a94c4d6623f2981859c3d0363885a5eb310b59a5c5992f4bd161a91)
(k 7 11 0x2cc9508b9092a8f31c2653b3098f092764c92950a7421a7b142889ce1e23c4ed1f532be146770d9087514423d073b63aa44c90d2268f288512641eca30d548479452a1a43d87b479453994439a6486a568187b89ca56612a41ca43d82d287cecf71f2a72b11efb419458e91))))))
(br 79
(br 133
(br 67
(k 6 10 0x9d45448acc4ae122041ea3d52c51424dd0659941135a38a99fc4c0f452994a1ac9533747836aa54ec113a21495c251e2161ab5)
(br 76
(k 5 6 0xd12d4205524e9f46296a42492a574559a445d98a43c87c2464d156673)
(k 7 11 0x10d4d4f2ad135a2952c5304b50c1478c53054e13a42b056621aa7256fb21abfb18a72fc29d2251a8ac113a2951e2461ab5938a2b144ae1ab526a4ad35a29592a66e26b2786b0626630be435459387b454bf13a4e522b36888511f0907b48d158a3ecbf4ac9597c4fd2f539f61228f9588f29c839b9cc47840a9d2251935a2c9c4767e536564dd459ac4d8275)))
(br 145
(br 93
(k 7 13 0x22677212bf00eab31fb144250ac10eaa11255994e99a29cc4a8a2a45a226cbf2cc8a921899956b2917e598a76092116c539671143d1368a7444cee4c54e2429d2657e2a4994db540bf539589b4dc3062a84cac958752652990c4e8e4ae628f)
(k 7 11 0x2b42b487a0686bf22ab3acc688c53066aa4c4c5158a5a9450d1429329d5988121e909ccd55fd6c23c6a902a762889a3d6a0b534c9c369cc2a4b5a68ad9497d7e8b22a11ea962856d34872263a90ea6a3d82113948ad4e9dc4c90e8f5a8929cc5f44c2262fa068a1a2994e8b59492d672b2262144c90abf2b448b14c12d68a44d152fc9092b8a91f81ad6522a49920690afdaa9b))
(br 169
(br 125
(k 7 9 0x1294796c529828318c4a66e2a4c12d63e7b0bf3063e17e998785999c948bf4c9eec64b17e324c52a4da242bf242c5529154bc488b242c3d664558273122608c75a93726e4dd1fae93747e636331859a44a9454c10a96296660a04ea22ad13245151598ad6525f)
(k 7 11 0x49cb305a9831f9390f59873223275fd6c0a554b14b541840b154e1cc26c9c5a9b42a69a9497d7e8b0b38795b0ea0beb5949334393aec2b4bb2d62a5288ad358216b311765ac544569ac13b856b1cc514ab51151ccea43e9ac1418c11d4304b586a2b4d063ab4b58aca4be10f4192a4b242489828a89984a1e730ea43e9a9497d672b))
(br 151
(k 7 11 0x9d21d825a98e7b28a9495b86acc949aa2b48aaa4c1638b53061a9b1164dc0c5690f435822525f21d6a0c2ad129534beb53051e534ad3144a54a4a447a662ab53053629b0d16b2959cac1026aa444450f6aaa58a214948c93168a912756643c4a67f1944495a1f215a8afc844dc3d82fb)
(br 137
(k 7 12 0x428b4a42d554b142568519291a2a521ed3ab30f60614d94315294b3949214ac59ca51e1eca52cd3ab51257d830a3d364d5451f7373db04355364a5662d44eb44c13b88a9b45a992b30852750e60ceac1479290d14e9aa7713a5a8fa549212454d6a8a960a3cf6bb)
(k 7 12 0x1212fc5997e5d8bf4dc3c2ee6f030c12d4c78aa4e4a46496a60cde06474598b368cb4548c760c961efb16a6389b8186096a7728ab317621cb6304c7398b531a3c0c2b594860ad4a963a6e2a2ec4494a59b14b5304a10a5628a55d966609d44556a5d9669918e132b))))))
(br 73
(br 96
(br 99
(k 5 9 0x9b136b5296a711e5f99626d52554428eb394750f3254e42495c350f10a44c556b3b)
(br 134
(k 7 10 0x8fa9c9b14ecb12b4d8a52d5974d19695a1c4de3a2d29ba9ccb0ad1975f288bb31afe4e21ca0d36570b12b47d362831f4dd1e16a5d87756d245d95b370f61ee86835f8a30aa9b50648a94b565841d74810eead23e65b254f3b)
(k 7 9 0x29e5f2124284a1687a049d0a7cee428493b4ae1e1432b85a3c204ea1ed065d8bb4ae464ae5e2a73913abb0a32851f2b85b449794e5f81926d97a9d025044da1c90afd3a495095a4a9a5e2d2a0d3e772110656ad51f03)))
(br 90
(k 7 11 0x10b1331511e51284a924e43cad8a9762ed0f13a47c552a43ca9c552f48d53211431ed2f94885cc5234544857656afd3a1428322a8593791aecad47c0c4194e65ad210f4d9e4a929488a24658f691a688795a2b65f2110656a1620cad97a862b0d14e6590f4d891444246233125e11ea9959214461e64c5676c7)
(k 6 9 0xd525f1513a5094a10aa5046a744ec2d4a8368afc90a0632cbf529922468f5493111e5fc545fc8c23d5213136c553b0b68aec22a4de46a947886c55924a4991433b22a2171540c3440c0d7ead)))
(br 133
(br 106
(k 5 8 0xc512213acb23e06091479ec874aaec49606bf0912731d4452e4fd4e2548329c3690e3da3d76a9)
(br 100
(k 6 9 0x1a27b47aec1830d4bab4b522a688c116a1273ea05826f86a9c3a93212f8ad150218c4ad45489d61a24421b39489824ad2f8a9d448a651eb3)
(br 76
(k 6 9 0x599528f152bf131598910b4a451eb384843e32812328f54b144e82fe6303262b347ad421ebf11e0879ba3ed287aee2ad1)
(k 7 11 0x215152d49d17e2d4c147aa415c6f4ed1e43cac98865a3cbfa98cb10ea706d6098a5aa3c2bafe6f0309592565a3c9ca1ea76089d29a43a3d6618281106454ea455259da3c1bd0620cc63aa757ed1022a42a1e56d15997612b2456665a1ca723d6a09cc74c6a70de506768f2728ea56876084e46360c741bc63a88d19cc9d7f0d))))
(br 67
(br 145
(k 6 9 0x2a44ad034d94ec109b95ad4539034fd4a23a3daa4d147aec4ae5e314b5878b59489b2ed2b47acc5191540d4e11589d1489ca566c9)
(br 157
(k 7 10 0x27e8f10f688c72264fe224aca731e1ed554b144d91568a0626ccb29e1a21aa764b0444552a39224344365e9b23cc795854c34c78790d31d92b50cb23d6a0f68f5487b68886a9d9227e87c852b40d0d5286d24281a741dc8329c44d1136a3e7ea90a732e7e20ca787a95aabb)
(k 6 9 0x12b9b92143d116a98ea910d4ac4d90d65c0d4ac11035390d143031164a9532b4d98eb50a2a458a5a88f878fb22a5aca41b55248939428915ac354a4647da570f12ba298f151454896a60c3592b3)))
(k 7 11 0x44d1ea923aa715abf08f549a2bb17e2269b47ad444c9590895a3d5223c62976a711ebf81853b0481a2abf68a949094e29c88a6d525f889a65032a576d50649dd1f4b8c12d53644c68a069b08b354a989aed1e0994d8bb51e268f59847aa487b449092159836c55a2a5142d55f90d206b511e266069b26e1a281a1aa5608c956a5ca79f64541d6970d1f72964840d974f0e64dbed1eb311e59b1e5e7b)))))))
(br 82
(br 101
(br 95
(br 104
(k 7 10 0x3cca3a77151294362e28e1645d0b8aa149ca228a9694844688358ce62e272750c6928be93851ce49cc8676838590b2a646a2285cede69d0aa9b50628e2a2721b4a395cee161d44e61a93846a7662838b83690a39c35e6c1)
(k 7 11 0x2630b45c98bcc93a4212e42d7d2716160a7290cee1a30460cec95c2498c0de61aa9d23a79c844c479da479555ab090971364b92e3a2c31d798aaa7484a6248676574191d3ab062e8116e16a99858b51831d8b9151e41472b8590d8bb044c62e95ad676f9))
(br 71
(k 7 11 0x21a7ca069112140cb38493b1030b7e84e616b340d22c525649d0d7992b4bca388795c2d6626495a84917c92920c5593185cac988f94368a8494790a4493911484daf381ad44d8ca1223a90e6d2ac1b67a95c2e064e490a732b2570d45495c7421e7685c4df2c109d10e918591521686a32915b890a1a8acbc24d06488fb28e2b3b08798886a4b392832b9dc2d82d1)
(br 91
(k 6 10 0x1226515195a32849230d11659a74418ab4a5317c84be427c99444a7441c3516b525626291256489b5f2194894583cc2495912914ab548690d90839ca4a2c3522d1)
(br 83
(br 121
(k 5 9 0x12f47c4a891305211830940c5c4bd1f4d91d8cc344f4da6289b8f91524f09a7c0c43582d1)
(k 7 13 0x8bac41d48168b047e88fa2eab3c982c50f940d210d543cfe16305514246a98b398b9213e50d3446d314818d1466aa316723f978932ae3e28af9434d118b031a262ce4de9121a6a9f240c88a32f94347ca1ad5978629332f103a793d4667e6aa1c6aa1a465026f85aec21e1626e4223e97a6d19868c144df2122c510a48ac440b062f1d))
(br 75
(k 6 8 0x718a9b44aa4453e1624e1be9e6526e5f21081858909e444d1d7ea0556c50be4a48ba5f090f32fc84ca4bcf31f23f4bf174d820e2a2461b2f126a98572766289c5c86bcda2c1)
(br 151
(k 7 11 0x85086a32f30928368a7491039cac9b7c895c342bc5d0340836a7486a4da2c10419b5f23cd16b509118a445aa8b9085f12295102589228b86915445291825aa3b0d21a8aa22d57c8a1a565f53c98cdc4ad3753e12d581aec2c51642915424da23b3951440e6e86c252209186c256ab3)
(k 7 10 0x2730d40c9ca3b1722e5f11342df2688ab25460b46562ae062c4ab16ad58b8d11a29d2062ce2e8122e2ee06d52fd3c418b18e8957990b5992b4851d4c4486d33b0719e8caf35d90d354ab1765591c5d8c1255574f3780db5d588f34ed770d04852932b0576811769d0813e4f32573b5db54bf3f)))))))
(br 129
(br 90
(br 152
(k 6 10 0x27cbf1665f92f2dd06304488fe4facca196ebf2bca427d661ed362ec9f2dd7e9d0389fd6653aac388991c5061067b54c26612590a32112b53e8af9488592445f9c53e8f)
(br 132
(k 6 9 0xb32fc4ad1f4868a42c90bcc9f1ee6e8f1660e232cdd134794eab09144a5617c799fc79a3c9f4d890a0c9f5fb5479a7612b47cdca71129e9362835995a0e5f0d)
(k 7 11 0x16e5f090a1a552f8fe9b1f64552195a3c94a422ecf3aea9c4852baeafc8b89f29c4fafd378889b19445d4e2dc9f5fa7427d7ed5123a2895bce9aa389b3da3e4217e47c2c479064d9ee1b2722a4ae8226e221fcb723c9587b23d369f9484da7cbb4ac2ccfe26d3e47d1e4313)))
(br 95
(br 132
(k 5 7 0x12b47c8fc8c29e770d0a0cad0642c95a42f327eb6d524623e1606da6881a2c8c9193e6ac85e737)
(k 7 11 0x10d3042dd3b4506f9e88f858792757f4f90b5b9438bc8426f2b8683cda29d0dac1949695164a344811b492da423cb7688a1bcd03458a8959775d0a7314de810f2ad3ce433b023e16215e6813447990b689b62a26ef331415a79a06a69b9e642194835153910b41888d152179b453a11794d5c55d51949b427d024793b419e69bc858331))
(br 96
(br 71
(k 7 10 0x4a531227512630921a8993b3166284826d3f3136d5c9493b8691f4367215536cf612912767d83dc9d3b44d5a2b54727d361573713efb32851d57375069f2124a29e8fd4c7d9569dcde422b49f1366d8492f42e1b69)
(k 7 10 0x13e3452ea126e4fb14ad0d13152e6b097b4468c852e3456e10db48fb90cf490cac435291e73790ab53e8325e79855a1b4f15f53e423697d0e4942bc4d0d4fa6c4090d2042dab486a6d3e09f94a1b3d13e4a50d79a6cda1ac979e69b1e69f8554df434de5f3b21a9bc2da2a7))
(br 98
(k 7 10 0x13e23cda68d1423c9faa8cb110d54f91e88aa4859aa5589f11e4fa44ca1aa91468ab29e978de1ab172ae3e4da5c514de55a9cf32112e5393e25ca715a32a7e6e2568fa5c3cd369f6a8a7559211b490aa495a8a48d3baa8f39ea451f09)
(br 91
(k 7 11 0x48a1a8921a59cac958915092b485132570914548a85061f69f4acb49117da451ed516209f8692a90a0c90a9cf21453564251493a265586a0c2acce39a9c4a5069521244c5fa2acd22ad0b4a0e769888f4ac53bce424a45390b41a770d25286c8423cb347d133ecca44c94c7d434548889c3552d1)
(k 6 11 0x479ec5494548a1c2f8ca5994f07da565f97921a7b553628441ab49b4b842d226f2ad4e0cab329c4254748cf36aa6d3ebb))))))
(br 136
(br 104
(k 6 8 0x89a4eb72cc418fb4796642c5445d134f90b2169f3cc42e8e4fc9c51883a3a1e485e73b5fa745b8b742c9f5f84de8e23d37879e6bf9d890a7e26a9)
(br 89
(k 6 8 0x17691296ae976b50892fd6a27efb8bc542ed224c5378aa4254c74a1a2e9bc242d6964291e2750948443696ae976b54f8aead423d6a54a245a953192b67f13)
(br 84
(k 6 9 0x1192244489ba27191f69ba26895a91962a3c4f98a4356a9b27e4866e8488f8bba1d4c4fcdcaa9770d9389d23e7da4a8f24a5752141c347991e2d5213dcde76bf)
(br 124
(k 6 9 0xa71216ac4c538d527d36bb3144788ba0c9f4d88cc9c2ee8b31538aaa9ca3a6ca39228f136bb08f4da7e26b52760bb93a2e9db553a4dd270691067993a7d6abf)
(br 134
(k 6 9 0x106ad23c9d8ad93a9c4f89156c4c12f48ab54e2432f4d822cf32127e26bb085c9d3e4eafc23e4e7989b5d8a72fc9b11e4dc4d3eb5)
(k 7 11 0x4ed278f94e89ab42267956aec5393684a2a47d3779976b50da48b14a19f64a6266a9764a5373549d5f98a17e4dc9c574cb135aa7c356263554e29d1322afb4f927157096289b2dcaec4c559aaa71f68994e22698b55369f5a86a93b430fbae8fb8acc498c2450d5593a7684a057f17))))))
(br 143
(br 104
(k 6 8 0x4648bc84a92629190f9da2e0852a61b3b79afc4ed0f3ce4225c86c9c86ce489a1b454886b54adc2427b8784797e53cee1a276a18a8972dc0af294da7e26c1)
(br 139
(k 7 11 0x1314da7c1aa9b4fa9c41a262269f5687997ca912544e1a9f4d8435369f53b0413f096a956c516256835612b1a0cb18e6a7297134f8589096aa5d2a54adc589424fd3d6089cb56124ac53a4afb98858c355228679a9d02bf)
(br 134
(k 7 14 0x4ec2a676f312b4b8914f895a76559274593e79284915685f92f092449d588aeac49dd0552b716e4ee1e455e610f2467679a3cbf549131e69b4fad44ed562fc9b4ede62ac559e69b13b79afd52113a5ca44dbcd3ec1)
(k 7 11 0x4ec6297f1d23a91c646093b5fc54182758e88ac745151f0991893c6515a6a527988ec643049b151232653b478c56a9570954855bf455c24479566aadd2b2b27653a2614d8ac3c8abcd6a628ab252558976aadd2a11eab09da3d829354884cbc93927959f7533cd3f21))))
(br 80
(br 157
(k 6 9 0x8b29c0c73d538799fc8f2aa879e6a768b04bb256454478fe20ce6c124e49529484e69168adc1e4499373d92b31ad426cf631b05f245487a148790d79b05a2bf)
(br 185
(k 7 11 0x27c356427eadc959fa2568b9cc9b3ce42bf11e45d6e4acbf31886caca71f695a3c2571739afc8b9e69b4fb045592a1cc9714e5b97ebb90a2e2dc9bbcc5b8fe5fa671710e478b721d664dcbe1b0912e3cd4e5b89b1026aa9d3e216914242169f90a1a42df2b51f685b051e0c7172dc54e2a8b8b623cc69f5fc9c859564f89f10b4fb051e1cc8323c4898c9510b398c69f21e419224352960b456f13)
(k 7 11 0x454fd1221e6795f92b3ed375dc84b108f5f9364dc8f12195c353ec1133868c148420d830d2049595c245d8792456e3e4479ab215ac4c0dabf2ee424dc39ac5fa12f45cc74f4aca5976bf17e959369f6085a9fc9f16e16ed12164da7d827309f13ed160a145b93ebb898b322e3cd1754e1a851175f91743521609ce1357)))
(br 73
(br 95
(k 7 12 0x84a3af3434958f39bc8498a1b1709b8b80b2318b62fcdd831d4c6575708e9336591a164c4b13062e1e498ad4b125641b04266424550f3892b42d1743cbb609311ec86a1e1ee2a3f589b676f922a0b29d21616938276430b13a4e50a0691b6ba8311af360c3423ca39586daac5676d1)
(k 7 12 0x15a830d5958d54fa6c17d524f92b27c90aa51e4349890f9dbe54eb513e0da418b33b276a927e5653841a355a45d0f117a7a5624b2b47aa4949274ae1a9f4d8a73ec2768f9093792c2c28c5423c3695aa79dc35a2c1))
(br 157
(br 66
(k 6 9 0x2a43fa6c8b9f2505a2a710f9588b0c1a0be54ebb0be3f90d5390d47ad41157988f28e172b45c2c5069ba4b0d5483d8ea1ed0679c3451c55a2bf)
(k 7 10 0x182305a29b04dbe4d160a3c8b9126885abe50d0c540c5c21b1743d82d1378d179a9c90a1a9591e14f0d23c90b552a1cd2728a911065390f47b0423d5536c55a2b714e29de64e509484a78b82cb2b90a4b0b1215a92514e41c3583177c88d49c92a2e3ce1a87b05a2bf))
(k 7 10 0x2ccd13e47dc5c10248c34f953895a7c2c61af30fb9c9fb175f84fa3c7ca2ea7095bce1a8bafc4ae1a4962e9b60c744789f26d82598f35f8bf1aa40a9e2e2ac5fbcc4d9672f14f1786c245994e4f819c7f59aac959f28f2530d5a89f29c45d3e9b1564fa3d8221c9f09b4fb05a313))))))))
(br 132
(br 106
(br 77
(br 145
(k 6 11 0x12129cb116255a550308a90aa4489529f1e615b1f818a75492b44d31222ad4fad4498a940cde17d3ebb04991788a7e8611a9f9588f102569e63ec70f327d6a2d46d588639a49329d32bf)
(k 7 12 0xa931d03439474f92b559e62acf34bd6c5aa669784f97f034364e286b516abf32e2e0f70327cbb32e264bc63cec3c96b178fd345f97656896b1d524ac5262e45e3f115a8cb44cbb09fa3ad563150bb9084862695d1c5dcbc95bcd3e51d2f126439573b638ab2c4b518a6582fd96b1368cb5ad5427d8a5ac4e2f31))
(br 72
(k 7 12 0x9f48c2dd2a3cc7c8198e5da562de3e8309f6289f5d8ad5bc4c48d5227681a3e7b07747cf6a96384f97c8894f818ee7b25d7644d6e13e3baec133233baa45493e8529a47c9991c0d6a8f18e10f3b42d8a4857622ec531cda31c45eaa5a93b63976771e68bab646152b5448bb4ba9c12ab1a79122ec2ad2b2b29e8994f17eab17272c79892ecb)
(br 67
(k 7 10 0x1de56b12a489adc959134c4eebb13e1de5627e26c514d18f155484c9525118e86a068929e9590b1773b3b9c56a8f0f32ee428b8bb22e86ad62a2a48bad512a70bb4c8519e45da64895a95f25644cbc8ba063cd1d63d3d62cb)
(br 57
(k 7 10 0x1e69f12a31d12ab07729cc718ecb5589f5da642ecbf10395a3ec73083d92f2117e8117e63c44f2ad0b727d0627cbb3b90d538a71fd9611717206930fe36a5c8795743d0a22f4356c79cacda9f5f81e66d9da9c4f93b49afc2684a9b489aacac8e90624e564ad2f79b2d8eb104fc8c1de46bb2de42246bb2de1e1561dc8f9dc7c8acad8ea9)
(k 7 9 0x7918e31d4e1ed3ebf13ebb18e4f94e1dc89a9e7b1164f8ee9722556c5063976813090d09f1dd2f2116e558ab4fc44f2ad0a38a90322c8aa06c72a88b0fe951469f4288321a31a9c29de6cb14e20cf34988b4fafc2556e4fc4cdab1)))))
(br 96
(br 85
(br 101
(k 5 8 0x13b1021f4892aa9163d3c63a567f0b385a768f18f1f)
(br 137
(k 6 8 0x8ba1423d42a90ea878ad43d42b31354691f43d6221ea916aafc347da09dc28e9da348fd051f0307543c468ea77a49414d5421373522f314ae065063e9f)
(k 7 12 0x10f47c9da3e42c42cee9e8f032a7d4210a818788f9da6c99a768790f2668ba1f4f5984fd24a118a7309f1fd2243acc8793e9b0fa2349f4d887d25454350e8f9589b054ced368f8f9c44ec4fa3e7321cee285031cc42e1e875988540d3b2765494f4ee067d21e508779d88528454cec4896b0338a1d1f372469d91d2430f122476ab17a787d1cc81a1c1d4853990e9f9b89f2064fa3e3ea7)))
(br 79
(k 7 12 0x15b50d2b059cac8f2631342d5ca591795c7ca1a3e17d279ba5651d1789c0c5f95a2b479a84ca2fca71e62270b16eae5f1e6a14289b87795bcd8a1949ba3f3d1064790345d672b12b42d1a29290cdd4550ab4ea7313d85a464f54e14ebba18bb0651433da4a070b9b9030cabb06550c2e2623c1956647832b148f3bd241d51f03286568710a819421425ad2d2b44c5aa3e81b1e2e4ac8b95b9794195c35e69b)
(br 91
(k 4 7 0x7d549668f08aaa4b34696b0d166c7)
(br 73
(k 7 11 0x1e6bf16a36a3c2151ea91175690a2a4a728856cdd1a811362b51e234ad1b57e658ad0a35f9368d2a8ad2362a153411368d4285694d21e2e775ac3404b20e76bf32d620e651afc9b468a73a881a6d6ac7)
(k 7 11 0x14947d3b17e1ec8759953370a72fcc640cf67990e2aaa7a9a8a8110332c20536214b553ced0e14e5b1665f9ec468773296a9b13648b2e2e0ee9b136a712e4dafccb79c343cc879591f2fca79d843a8c81a4596c7)))))
(br 98
(br 85
(k 7 11 0x9b13f1311779b2c5689b4fc7c9ba5629c8f8fa2629ce64dd130953bcad0e2546392a792c489aa5372307113e9547cee2a4874789f4d88f0854da7e2631d968907e9469527d0a07f95a3e732429b3b91323e7312b90a6e060fd3aa55969704a984ab9fa854f82c69285246a3cb5118782153f13113a3c3d3616a549c454c443f9fa2c4a4c2e1e8532d0eb3)
(br 99
(k 7 9 0x1e62d441a6ead3dcc429c9b8187b54c8c222819972f3d84ad972f2230f43acc959232ce2e2cc5fc8d1717f3b3d895a0ca72fc29e62cb7992b11695acc29f318ba5ecb43ac48fa0647ca72fc5fcac56a6e4623e81d6c2664681a6c8190336cae629f)
(br 71
(k 7 10 0x136b51213d92e8b16a951221344d9de46a91963d94940c5497687918319cc8785acca395a26a91264a916a548a936913470a94cab64621c2466e95bcc4896a44a666244421ce24450348dc448a65669f)
(k 7 9 0xbf12eb1065a1e9943acc858ee418f35f92d445030f619e168759a7c54843a44fd10b43c3d662a418c6da287f246bf79c0c43e161fd4543d0eb3588ad217310ee5fa5c4391140cea42d32b304ad668510e799b562136b129c90a064b656b348d153e73))))
(br 90
(br 77
(k 7 10 0x3dc0d1332c54a4c2664640d2b0eb13a39e69f0913da2a5888ba853f0d21e45447c0ccb3d88ba5f0f48c23e623ac0c95c55260e215238d0e231511548ceb034fb1c1968ab1cb33f9471ec89aa410a75a3acd1e40c9da472b2b63e22644e461d5667724651d66858781d567134ac98c7d3eab)
(br 67
(k 7 13 0x2c57695163030832450f2ee5eb327c959372468acad524dd132632b4f91125e91aec486230b32d662cca727c4ed2b48ede4ee9e97d844993f3781a3c206715493e13e770e248a3d2a45ca7c0c9f53848a559611f2b206912064ad3738a7ca494954c3d66ab11e658a915635c0d1232c9793ea10cbb9ac62a085559971759c349d9151de564ec8acad1e5992f45c2c65653d2f79c5596c7)
(k 7 11 0x2dc47a7c5391e17695a3cc72fc8c55865c0d8e27c3b93ebb26e508eea910615b3747d4f44d3303479ec206c758889c0c2b60654a3cc75b8a914e47c0d568910b478819fc42a068f558559328508f96a22bb22e23cae4cc0d3eb3)))
(br 88
(br 99
(k 7 11 0x1264fafc8195ab332c5397e32ca9a9224e5681d14fa20735569542f81ed26735f87b21eab5999665079a4d7e4382fa345556937276a7079cecc6bf25679b2cfb1515643a3e4ec2de771f09f21e628acad0612612de73b122ab538b721cab40d6622e4ac899d99c4bd0e833cc5991f3992d81a459695)
(br 134
(k 6 8 0x8326ccb0bf32cca32c6d4ad344f96e10a87978652548532e2eb30b721e56798bf1e6cb3f895a7cf314285a294715)
(k 7 10 0xb3166cb043c8e868985fa143cd7e659588517ead0f3658f35f9b44d9964ec91bcd7e818184c8994f9cc96942398ca87132ad59d1421e874a821c9995a553e10f4aa1c8188742a7d6610e79c0c1768797acd961769f0bb8a8a92ee6a8106391a7628b03799cd7f3720695843922952cd96ab)))
(k 7 12 0xde798a92229dc4cb340cf68f136050cecbf2b4dd1e9314e1ec9147aac22c814987e995451e685147154f842a0455e2e1ec8a92f2b79a7ce6bf09724288a24e61ed2212e754f891548694a88f43439a2c952a62a1851128423caa4aa4566b71e60bf4de7683136953d903103444be2fcf6731311864688a069b4f82fa2b2b0f24aa2b1f122b35b8a70772cd2a539cc3ca6c81a4556c7))))))
(br 137
(br 67
(br 79
(br 96
(k 7 10 0x9b8c9a2a831d4c4436ea4ae8b290771f28fa3a6325025995664d92753830ad50f4784dd0c8eaa44d957173bd240ee753d832cdc29d0a5ac345a8ca8f858574348f4d854a6a750fe48a1e1de8a8555a840f67726a8a96a8fa389b2ae2f03)
(br 90
(k 7 11 0x61559dc55c648a92912b2991f0b45df3731434ac55cfe2e49d374ae175d07ca0c32ace6e177292ac48a743e51550b54ee1c44d9593da842929aa862a908f9889047c9669147d1c4d9762cc9b2eebe51c33c2e6e04914d62954e8a71473da6c38acd5626daa10a88a061ec9b0f2bb7cd1c88c2d1f31)
(k 7 11 0x50a44509faa2a5a8525a1ecee0ca855993606d1ed1e2a537476a83b967430be67032d25473b9eda2bb09d40ca132896a445592d58a752a2062762aab28ebb6a8525a25f1157d9dc344ee48d1ebb21e3e5155091eab0a49b50f28e2a45dfa2ec30aae5ab342b2425668a44ab918d58b890a44a98891951491919505662adf2988d1a4bf4344ab918d58bcb50ac5)))
(br 135
(br 157
(k 7 11 0x58bf51516e27ed55d84e9a56a26d17211155884da2d6a215830d1823556a4d90d42aa45d8a726d6a2d4b150813d568f0b5304a640a9c9b42be4429526083e517431ed764fd0d455624356ed11153550d518f95584a91d3e47b4eb243e53a54b54869f2a18d13dac576162a90ab549ab210b1a6a2b0d22a28491948559bc9b90be56a2eca926c86a1486ac58277)
(k 7 13 0x53d0ab329296a6628e7e771213b8549dd210ef4959d1c27490b552a599a225494b4455acca950adcb09521622d4c12c4608ab5a95277b088f2ad36b3a484daeca9284255766088f152ab5a9de422ec5a8ca3b936851414fd564da85f2132bb192b30b3478b53047d3baac5591540ac42927755aa6562ec0f94ca156616653a156213b2d5dd14215665dca5a323))
(br 71
(br 100
(k 6 9 0x454b51272ed224e8515ac842d4893051522a819dc342ec3b90aab918a72ecab10231a8c5a915215562d48527576779dbe45aa5a6590ab3)
(k 7 12 0x33d1d667527685a0c3883daad521670b3e532bb1522cca985842a22b318c772a5f2910b524566548952a419d0ab355b14214911f4f9818cb2156610a752ecee1f4c52155240d6ec11522067ca740289b67e8acec48be4eea95d82446d9dc0caa9554ae1612277a3be44183bced7648aa56a3e448a5428e9150aa56ed5))
(br 63
(k 7 10 0x304b50cb6096ab30b355865aacb72c85993642d96b12dc31446b04b559aae9f2b1150957e8f92cd0a3e455accbfcfe2acb588b316345354ab6288111a235961567550acd831d0c19f9563456e2c4c559917344ab07cad556b3428b312ab7166cb4b8d515f65ac459ad60691)
(br 55
(br 167
(k 6 9 0x54b5464996b106ab2e56488a732d92b509d7c86ab2e16bb196b70b54a8cb4b85a922cb449031dc488915ab2df2ab)
(k 7 11 0x13b53b14b50a3196a740ac4648c95a82d51565d55630d16a286d15d844a9d6e9d0b5658b5242bb1625ab2e1632d6ed50c93b83bbe4892dd4e2d462a045a9229565aac6496a31453b24345fa42922b1408d11228eac432d6ac9868286d15dac426296b456234576c92dd3a26c3256acb196b7176262b565c2daa32c449117ca9c5d82152a21596f9649dd575f))
(br 47
(k 7 12 0x2ec65c5c196a740cec2461620cc9244bb32d02304a945424597171033b868a307b68aec68a2ecb4eac44a96a304b52c4ca1936112a5912ab14eadc8693b5a9522d4c54749db254e2569d0f6a914e1952a3d9973b5d86d05dcb52295142a95bb5430440ace3a5d8609531d2ee922449d6588ea748ec345da06762444896b0d8b90d1629d1773b6496e2a454a2ab10918bad4b70b5486762452185aedab4f)
(k 6 9 0x85acc1dcf6bb0c923a64accf6ab04eb44b55d84eaedaa2d4304b53554f3b648c11653b09d60c743e4ee3e4d58b88116a959db2556cb0ab649aa3553a3256a304a9598446c29d4345aaac44b554eb7)))))))
(br 72
(br 79
(br 163
(k 6 9 0x28a60c752511755cc45a87760ca42ce6e18275478b76a935558b32d47d8d13bb0652a114559a2e11eb57c8c590c442d662137454c6221b46ad16522ccc1354598c12cebeb53164303)
(k 7 13 0x4d481a5b291351a34526aa1445037d8a1345762cc9b55d7c959f22acc12d4d525d42485614a490a765a3e462c8622116225564dcd63e13b2d28a96a144a64ac112d1f932bb23e4b68ac568c8c92aa2a2921475374d425c856096b4550945262b5316230b25a819034c46299295cb69a2464b8629a28159cb6964c44856640d8281a18b1304b5434a59f6d52ae7f17))
(br 91
(br 106
(k 6 8 0x444cb176257272ee5a9511212d47a74db03015a7b478bf3f50aa426b21515422bf2114e50d1596f9)
(k 7 11 0x12140c1fccab3206950754d5662b43daed2a4852d818b554a3c4c5f20fe651d5664a82b66ab32a43da3a95b0aac599034752a2555a4b5a20f6955a881acc46b458230481ad5f3291127c88f6083d9f2b5206c12a91f32ca8cd4afa2f3f4b81a4f6b556c346596a5895a0a736ac60640c64b2c194c6a10a1939761075f81ad5f21d54b25d032221ee06ad5992915b6514265be5a345))
(br 85
(k 7 10 0x324cb19265c7c6092e8784bb2c7cc44dea704b51a88a1503598a10b346a15821135f204a3865af8358ca8d6089aa43471f35f5aacd967f1765487c966c9042c2d6640df2b53084bb24c1518ad21a599527cad6228f)
(k 7 11 0x599fc628b33e4a95a8b36482b4eebb6aa3c6898a1117ca3d6a2a45494eb52223baedaa2a4f9589bc5a88f8c537a9d922cc429965ac3562484b5121324b525a90b2cdea76ac5c1cd626a92e0658eec9a2890b261a5154f12165cfdaaa73789708565accfe0773daecb51214d4ea2d4bb9db242d5f25491159a651f0b))))
(br 77
(br 85
(k 7 11 0x274658cb40cf227cb31022053efd4288554b145488f598549668f958952cd5a2cc599f2484f9919de1e2c41c566410754c8e23c87142d1438877214f67ccc53eb50ee8e83b8ad508abacd0a6715f7cb2cfe2d47d314f92343b8aba15671d10321566ad4788510ab32a44eebea39de1e2d48d092d2cef1f1319096b0328a1fe6a46a8498a8223a92d5cfe2b33522b315a9478782b9dd7fa2a153ec1)
(br 79
(k 7 11 0x2623aad4215766296a314b53ad145d935485315ab545d8a14443d9dc38942d51324c4e250a3d6a142ad2ae344f987a1447ad583290995a8ad2d45d9625698a5aa668a2ecb693298ad5aa1aabb2b44c942524d226662b52ae8f8ad50b06532309aab43faae8560869286abcc56a10ac12522866a95ad61a214a908598ad5ab17)
(k 5 7 0x1fc8f1dcb30796296a2ec7c952b56a86aa65626f086ac4d53f8c52c46aad4df17)))
(br 91
(k 7 11 0x631ed4258a5495a6296c543f49d18592549828f19260952ab196568a12c488942ad4f89d13ab109d4fab6061fa4eac4c17c89f28465a648f9333b68d141b5925693b2c44fab62a19650b24b14e90322aa15491f11f0324a8a8c99aa85830d206285f20bb34a06325969d09d7ca86421e4ad13eb12862ad5)
(br 85
(k 7 8 0x7cc744491e4bcac1ed3e102ad2a51ebb11f4b89f4289527cf97e952c51f24f92e27c4ba765a22465a3e970cb4ba7642204908a147e6a9f13e47be5fac90ee20477538ad097afc746591d3bbe4fe0ae773e5030ee42aa51ec1)
(k 7 10 0x549929729c2a51e37aec2a4a7629821aa86c545495aa75889713a6089d37a9d921ec6f1924ca3d770b12e314c12b46ab254f1713a7e9213f55a22e851178f83ed333742bf496aa58a28468a74a911147a65769f))))))
(br 77
(br 142
(br 96
(k 7 14 0x959f227665d55258ba750d21e48c10a8f2049da7cec9dcadf208f8fcec228ad2a90e772772b14f47cee95bce1a2b4aa9429287942c34204a9aaa762e20d250859da9d8e9325647c43c8da4bec8acae521431f11521e85a498efb08592a1a63cae2e4a442c35e69f1492861e4942a4c79dc3c29d259d9e717a791714f8a9c5259588f1e6771031721ea9056915429f27692b1e3e23f0d2568fb1c8fc5d96ab)
(k 7 9 0x2569310f47d5648d154fb1c4550d0a98aa7d7613f1522e9d22e459154fa857e48c4c9531563b547e849c5cf34e95222f150ab515227ebe59624c9f246978ce65a1cf35dac42ee72484f245c4453f21488f92cc4adf2599dd520f6c72c48ba469f0779599631d178faadfac5))
(br 152
(br 139
(k 7 10 0x2d42d5064a8bf65adeb1042a4a8aa7d821064ad965712a2fccb7ca4c4a8fba494922a3eea2712ba7d6b2916a5682452b3f87ca0d7eb5498c1182ad103aba5e18293a1849a07433dad53ec707b3f819d1a4ecf6c78f9234ad3e1024fb05e631495ad463c7d96ab18a2c5961e69d5f84c92238a7ca891132e2b2925e3d99693d556ad5)
(br 129
(k 7 11 0x4855a23d6a9908f5a95a589ec11ebb5a84bd769d58a1ca7890b04b11065dad57e0b12d576bf47e46304ad2c44e91e3e58eb597a4c5a86296b2f18a5ac8d323044565e47e46b594a7c4e97628a9f6291529c9f6089f568911a29d58bcc47a7648d474565608f8acee9e49460bce3eab)
(k 7 11 0x5889327d6b2f02d53f1f16a9397895a4c4f9a31f918cb48d1f55bf448455cae8e1831f1832b7982c52b2b12658b440ceab6092b5a95a6ab1e764acd131c6393e79c7c5a8bb6893e2d58e93162458b1688b563b2e5f1509f2ad6a122297234fad44f956ad638498bb438a2ac5e69d0ad9793f156882ad622edab2d122157234f93b274d55dad5f311)))
(br 79
(k 7 13 0xa1a2c54b12222c62ad51453c90a58952214589b41f543216aafc4889190848c468ac51498a9220f250ab68a40d1786b045262a8887c92a48d153e4c1a48af431478a91760bed1f9492145c21d177ca3f1124295a3e2b547a4c55aa2b61ab5)
(br 106
(k 6 11 0x454908f94862e22e9110ea988b1479888a1a6d4850e1529321d1e4850d444979e691c0cdebb0908f3a4a56a98a85f2226f8b8888f691a3e0645c918689597ca77cad4818f940d261ee2ebf)
(k 7 11 0xad22e8ab04818bb245f2b5103438d140de68bac45a8c12c5f221c4bd7656a4da23ccf9176569e6498439e69d58b46222fcc51263dab449ad43e53ab181d141f28aa4d7656856c5d03609172461dd83032068ba32f95aca45689797e4ad1ef95a88f2fcb5234f94bc4896a5fc5d8221d2f1965a8b55fc5d630d)))))
(br 142
(br 72
(br 96
(k 7 13 0x2cc8153aac2ac9ba569f59a3413566c910b2174f3ed4e930c75687caad1e3ec428c9154854dcef0d07721502f91567db1d4f3b13e2dca723c9f9397626e959217da7c22e9f39956b33a843acc1fd66ab21a9ba567d92b4368a9f42a844294b18afb8b84b95450a161b1f0753f91e4388f27b3f0ea92d3d5615353a049d0deab1565994ec78b9730772352e5d9542ad1a50a161acb)
(br 89
(k 7 12 0x872ad453f4268be43d0a1f70f32863a1c7dc5cab4acb4a28ab514cb1110e27287256b72ad0b3f89fc2d2f10b172fb2c5bab4658cb3285d90b45e72cb21f2d4a86509b89a9f39956a12164b62e5f1024ac3c4ad234390f55a2ef942b243eccb28a90c465e23e1625a65b1e2e3f545246959f72d28a90c448bb2d0e45d453f4205177dcb490c453ec5)
(br 101
(k 6 9 0x4acb6624badcbb21686895559311ec1ed764ba556e22eb710a4aaadf2c909753b14434ee8c9453680be812567317272c79889ca8a650c78ba147ea55f2b1)
(br 98
(k 6 10 0x1528f24263a9c5494610b6ac8517538a73ec459f6b163888cdd1f10b9ba3f314f97c5498e4453e8f9f67b22e8f87dc862297)
(br 100
(k 6 9 0x9ba5a9f0ca27daab70f942aac3e5561947ca1576a10fb4f91f4b88fa5d6e23d5610e4f9568f4acfb5da541f34f90a62484c7434aa47c3bc8487cb52a1dc85cc490c8c86a5daaa7)
(k 7 10 0x538774aaa44aca94787da5d424c54eb713e54895ced2d4a93521688c850d53aec4ecf64c956264ab5392e2a43d9173f63e955b88f29c5f2227d8d510b458f9ed8ead0fb5158e25b2b16f1f10e4f896b556e63bed2a3549da9e8f93b2ae6e7db1d4eb1))))))
(br 96
(k 7 11 0x13b0a14fc2d5227ea927c216767755a3c9b8a12167a093285530b10224ca154cee9e10d87cdd2310d15717a7ceceea70ab48c2ac8f46c2d0a21b0b0ea42aad42b30ee275262a4ab4298a45c4f8ab3f98e85598559dc47956a91569f0ea2147555acd432b085accc718f17a788510b0d15650c5e7a09d2161b3321a53e2f3b3b8a327459a84518771f53ab10468ea511f67e42c236ab15a7aae56cb)
(br 98
(k 7 11 0x29c8b8b16391124645df70f598539571731cf90a7ab6ab8787dac58eb39ca144098e23223c7795a0556063cc50ab34c8a703bcdd4f42accfb12d598a327cef2b276518c74ab2d62fd1f2204ab598d5518fb63831c47aae1eb309bc3e76f93b825a779bc8622a9)
(br 88
(k 7 11 0x7ebe5150c78a9fa9518e5d89d09fb1e2a7ea5656830d50531de2ac74abec7e90a54a9c0eec78a9522852a22a879fb3712b7eaac96a8a879fabb1232f817df74f4ac9a48c969fb2b3ed2ac742acc7c93f216b33e67221a3690d2fcfd3a166205f263d3c4292a63cfdfa18eaaa6f2b1371f3452aac795cbc329174e9564adf20feab59816676799dc7ca8e989f41265619c9f92e769563d3e2acb)
(k 7 11 0x3ed2b8a92aa914222afb121455432b54adc4f88acad3a09da174f4acee6d0fb3ba571554aec434f94e89d5b9564acfb1f6b712145656ab4a891842be43bc5656ab5084eadc4aaad964c4f9121a7c548abec456b72353832bf463c5490a54c087da567230895c542acc2fd50a1566c9)))))
(br 79
(k 7 11 0x608bb4a98b2b1034456a247034457616b03446168f8a9c34306070b95a3c8586a96a62cb62e1aa94c5c5a98b2181bec31606466221aac92d488d7c88b16620d588a06bb42df22c425b194a9aac92164860688a32c53691247c1b4c55d9297dc0d82a7)
(br 71
(k 7 11 0x20642da2bb2066894e4450b54b1440cf67cad415b0315311629691f28192165c2c56c449d95b0d5d8f91f3110f665c0d0d5ab5432c9dbe6160d543cec9d9970b86b243442a4d590a8468b2e16256a147c4bb2e1a2b4f916a6aaa6222d26d1553a88fca52ad107b41932ad08b449823d9f2b50a92b89d36b5606b7)
(br 143
(k 5 7 0x7ea781bcc2a622274d50d165ca6061629512aad15aa732e1ab7)
(br 55
(k 6 9 0x206b71467704e9aab78b8b781bec8ba16204ad86886ad4c51aa869f2bb888a7c2cfb145859f6514c95da04515925a9829d1822d2c936c3606a7)
(k 7 10 0x1194356260b2c5895a65a5ca291744519a98c14e8609b61a3e51112f17435aaa7081a55761aabb2d4b16592b1aa45d62fb32d2e22ec92c488a06f31963065e436be930c12c4c54091143450d967da9f176aa1d4e4348884e9b606a7096b562e274d534606fb10d68b2d6e5f))))))))))))))
(br 135
(br 107
(br 91
(br 124
(br 88
(k 6 8 0x44485a442468a0a124e6e7d8a9cc549230d0ee4b4ca10ea1292899dc3ba7e1de267d8a94a4e45d88795cb52a9d)
(k 7 10 0x910ca9d1214e943153d44e8919c9212862a950f515652a53450ab2d488651769ca55fa142a510b4ad1e1ad56958ab44a2a6e9491124cafa99532c36b3d8a52543ba757613b3315cbb24c5293a3452a446c2294952c9ae562943d5524c9cc25477579ea9d8581c53a2cd22650fa4e91b15038ccc35cdd2b88a9438868d4e6e95bd47a861358f51a32b9ca5556cd))
(br 89
(k 7 11 0x14258c541fd42fd15a589ea9ca169112a4ec88c2d22cd2561432b152688fd22ad150cde16730a99d88e91aa912b2b7ac34424615699a3d4509ead12b47ab352211b330ea398de3bc2c4a911222f5469ad52ab0957a8771fc90a927b508770d2494ef013d59a2167f25a42d427b149859dd629d)
(br 104
(k 7 10 0x484a9a56fd21a558ab35bd47ec1417705489fa1ea956689590d9dbd5054488fa76cd2a65850d9dbd4588e65dc14db3f24e4e5222ba47cd6ab2761ad1e57556f5548ab66a940ef3b4788f2ad2a4bd3b5091d4bc2a54b3b7a855a5295294b182823e9221c8f959162bca11ce2f3725699861293119b84492a6f9daae1715)
(br 84
(k 7 10 0x25f2b13a86cec9da5623486cbca211f2b45c95a6e1ea955591e5185c548684abd493959111dcf51eaad4595b1eb2b35888bd55656c88ab6712544aa2a2be8b2113a8ac5e16890ab8895e4ecab0d685a3deaa5)
(br 134
(k 7 10 0x1211ea3b87b49cbb4aa4480922348710a728a45ea1ea7b0d257921505ea894552a1cc8091f3dce4244f6bb13b44d1244cf74d454eeb524212ab527444cee4aa44f616b014841ee0a9144a2ac916a84a2a24412a7b2ed221ed3a1ed6b4d454eeb1)
(k 7 12 0x84c453f45444a2ac929288ab41ed3a44a2a42484a7e8a9dc4c8ad976992aea657676f55a852a2aa7424f556c844b539184cd2c258c566e1275899a7b202892c258c553a3348929438943155591509d7ad6ca1aa6bb0b5334f627e9d14a8aa3deb3b0ee325125693b7aaac4ed1f55c2e422d4cd2c4588cd3d53a185568909d2adea6495a6694227563151225891f66a965695))))))
(br 85
(br 102
(br 89
(br 66
(k 7 11 0x9fc046492214e912848b7113d4ae168e8c9216912c8469c484a848c94e9122d742467296a828ea543b8de2829c9dc6f99a3a8112d203393893d1eb394093921ca748be449509404f90ee8d3891d3248d408ad99c7729d4349)
(k 6 10 0x528eaa921654a8452942811421edea9510b1ace642435a1c359dd528d07b508817a82cb44a11c47aa04ee9d1f20e70b1ed423e49ba7a95c2c5f10bb0a1ca78883d97caa9a28729dea91))
(k 7 12 0x8a94aaf1363b8206923dc8dea858af1dc46a2a528f69b8b850d24a514b412350b95a54445217a88d42e2a52aa44e89d2562a528244951444aa8653cd67b7ac8c23d424ac5576d103a9ea9947847a4c4ae5a8525a90bd44091d4b50a774a83e8ee990faa9132d10f53e88a90a52ced1347936812428089b3d502475294b53968a555e2044292140a4423a854b477122f53591d40a5592f9))
(br 90
(br 89
(k 7 12 0x4044051b3320240495a1271a4c2c528c214e67489234b51b8089d9055f2773308252a1349a08434c22446135a1c8d8d6770d6a746848cb430d24f64ac84a335728280d261685216266929088d0a537a130b54c44112a98887b9084449a8717c42a9d22f5)
(br 84
(k 6 11 0x48415cb14d82b9c5133b835962774ac2423ce24852af50ee255ea5f08d7ac544286f11a429ac959c5ea54d36a529a42a222226b13b446671b8085346c88a3e1654c4de571108d9475b2bc85ea89)
(br 99
(k 6 9 0x244952421c5399dd3422242c6e022bcf54a43d4f73bad8ae9ec486bb43a6a24888ee202779c89513948c050b230f646962445eb15)
(k 7 10 0x5d945150e27b0e2146264ec29a471f80a24424ee2950a4049da1448a031f2561c5159dbd61a1153b9eb5d0ee44a2aad90a2c8ba421de7e50457c052b0f5a9a17210ee5789142cfc8fa2e95a434d449390890e6b12ee127725a45d0d84a144e43daee42f591890bd62a95))))
(br 100
(br 138
(k 7 10 0x9d2149504abe50ab103b9e55a31c50be50a204b12849db453b450af24c9542e421f285a7485a55a25243b8f942d156255077588a10cb214e8a19dd2a568a49e4a126eada9ea1856986929d28651a55a31d123688c713750be50af5)
(br 66
(k 7 9 0x2242551317080c8cf640512c70f6489495895380891135ea524451431d7e91d3d4912562869248bf616b309ba76fd8c850bf63a4ac4f47758c767209a7ad7448962550a9cdc95488710ee4d25562809ae5af9)
(k 7 11 0xf91f24e8b33e5fa2ccf9968ad254284f5a289596a448b8b3959f2fdc09cc7a8f94153a274914ad7421a40c1468bd4f9488795688f859a463dd4d0b3e5ea914a885a0a4aa244ed2342cee31cd1579ec3b9a224cca4abe53b39)))
(br 104
(br 93
(k 6 10 0x20a2544b52aa907d9e939a98f69107e286773da75eb230795088f548b1162774a9431433b9ed3b1503da8450ca64b4f67724695a5af54e93923afd287154b52af9)
(k 7 11 0x1d5427aa44378f622e859cc4ee167b29d4224b0b3b85f1dc409bc35a167b7aa748e895a366b469250ea52c44a12922346f92bd616a90959c82acb5125991d11d4a93b3b8a8911624ac560a2444b68a9d050cfb2d4ec55f21f23d9410f6b311a96be6720f640cee2a9d22a59aa5eac7))
(br 88
(k 7 13 0x12a8aaa41dcf65691509d3b9ed2b0d0a29dd0a4551d2572d4abe43292a8291f4468a24c414fa4aabe721667cd743d9667cce53a15a3b8d64a9ec46ecaa2a5a8928a96895d4d2314f3b82acca291d9c87d202650a9dbcaa226ba4d1ae5af94285150a8911914326cb50af95489d14e8527624c77a19f40fb4995c162a1222b6aa652470512d449661cca991a5612c7)
(k 6 9 0xa9a3c7707b8a8f5528773d52b2112a4087ad4c7b48c344ce925048124440d250a2249cc8d158f84496691c2622122b3222287414ee428913b40c55eac7))))))
(br 73
(br 99
(k 7 10 0x8aa6c44a2b5b04d912f9428a726c8d2262b3b1094562e9188abe48aa127b13282c8eb60a94a90910b454e60b23456565148e8aa4e85b1b4613ec5441912225655149a85086a924a8f6859192b8ac1676b1)
(br 100
(k 5 5 0x11545c9da2ef909d919218aab44562e8689d214b590d31c55f2b1)
(k 7 11 0x11509d2151540c5c40c348a9158686d14a9d7cac44552a48d05868389154a88342c341459d9dc50a5aa492b2b1fa75f245452a2a9514a8a828bd43ac55522752b21091295159d8a08a2a91534916254a56470d56aec8588aa062e1534793a2249b40cec9b93a54d1740c2df24544e94af95f852d748aa048a94b2b14a102951011c676774ebe576cd)))
(br 133
(br 89
(br 78
(k 5 7 0x1194950ad1119525a2990eeb115e7a9a22bc858b8b5345322333b1a23bd25627b)
(br 141
(k 6 8 0x4e44050a264a5578b5295433d2a6a7c944894227ab54c8a12bc669528cced4b2107b489622a51a334a919a9cc5c5490a6f10a2bd3b669ed4a495210de9baa532d1)
(k 7 11 0xaf22e7f1627c8a5265a27b22266962285a287048a14c622aa11a285588b51767e9a2851525ac445496aaf4c831a849112250ac49b8871de562e7494852b97a668a730912a48533442952669bcce4844a91752ce4f623a852a4fd1630933445d0a7e9524459aa50a4ac63a6686710a88a1c8b9ed4b159b84892f19c9d9ed9aa51224283da1542b104050a63508854c92148b268a81)))
(br 93
(k 5 9 0x1a24aa3d4595c8c5159af912a13b156888aa8a9d7cac44f5028d88722e561521ec875fa05f2a5)
(k 7 10 0x27323455a27cb2447d4a8bad4152cd5299203dac66f152962e1178ab241eea626e7b8ba95a218d17121a29119ba6446842a847a90a914087b4e8f52151ec97cabc3362e1ea8f548669524ec8da208cbd50657b35f2344429528111568a756233466b4443a7414c67418a9222cd2568ba150e19ad119a42c5cf6810855489d1ea57aa42b90e8568a3d4abf)))
(br 139
(br 88
(k 7 11 0x20442922549470d1469d1462a48553b1c1ad6631d2551cac22ad1294874e93b2be1a9b1525a90e4eca326d099194a152344a5429bc429528498d671b1373f89b9186395c5aa2a4e8b5869fe7621296891276721ad0ac72d6367b)
(br 100
(k 6 9 0x1052921be77150955194e48d154dad418e40d24a19588e98d5308531a863610a7f0b54561a63a1c8a8c25a99a429be76b314e0429fca746ace3611553cec53c6cdeaf)
(k 7 11 0xf6c712a54acc7c8a95f89689ec15257ea14a959b443d8957c8815fb348898e3692a90863cecf614663a2c57c6c639ee7e18e9b9193b13a18e37332366b59ad49ca2a5483da36a103fa049d9dbe44de768dabd9a1fc9da1c5090a9b0856899a7b5f8a122c4ec1457c356aa5)))
(br 145
(br 61
(k 7 10 0x10d344215056884eb4536b11360ee9b86ad4294b17c815d46cd2c442a95a2bf08fa6c293818fa656a085a4d6d1f5688f91f11285ada8d62c71329487ab46362161a1326f4e91b13a888b53349d7a8f513af913b494350b5b35888b34b11f228a81a491586b24feb30b35090d4a8f934482acd3a17ef92363d53a5facd4a2b4f519af913a3d56a5697eb3085a2a5a4b60a2cc9d7ab4532bb)
(br 67
(k 7 11 0x21a855295266acc15c6b548853354abf035a3d1b5491b59a1a56c95525054058eb509b4a89b638435ea429ac9b1424299a7ac6d66c910a549a22a42ce7695a15f228d3a1dc5997e858698e10b0d8dac41a56a1a56615d527c8f5085a289d96be5a21f3113d54a095a92855988568859a15f34515742c348095286c6d62bb)
(k 6 9 0xa7136b50517a85391ef5688d17caec5a97621440bd552b30a95d881235111f28510a4e96a54bd566a51f231d4e2143450a4ec9954c6cbb59886aecd126468c1536b1)))
(br 151
(br 61
(k 7 11 0xb12d48293b0a5266b6cd7c86b22a949335b04e9135b4cb35a2af0b17c8b110aa568afc13a3d5224cd6d9226caf29a486b6995a8adbd43d6b6af0afada655a214adabd62c70e626636122c92c61a4e8852bc444f52bc3460a85adc6cd6b304ed25210ca3797eb5599f2595a2335392d5213e457c354a040a14958493b4916657c34d10b34292a4b5191425165a654ebe562bb)
(k 7 11 0x3e552bf0857caec204c742acc24288b1d122555d17721063ad9767331d66b51524350a26c50c6d9a13b1ad5216c6b42b457e3e5762a4868cab35aa944a8f56391b0968511b269a2f51028da844a9424d89bad863be50d9994f3b59b242161a6885da364e61a855998e31c428955dace1218f1128421b3b1ad66638955da15f2b1))
(k 7 10 0x2cc3d966275f2bb0f95db344852a548ad9ed8e2ecc759ad45488128440be59a2a4853357e3e576284868cab30aea95aa944a83ba6e1a1128aa6d8e24286c6c3da664dc953f994668f942a044d9324ab1d66c913f8688559863a1b1b21a6389d434955dcae0a22ab31462ed0b0d1465f8850f6775da74548b3232bb428bf3388512ba2a1b1551a04548a38a8b342b1df2b1))))))))
(br 87
(br 89
(br 79
(k 7 13 0x9bbec9cc6e2e7f1534a5364245a93a474f5424c35d22e4650144c31cddf20cf451257acb5a285202275023d509308b521232902c5489a33909d2c8855088744b36374711b44c829294150a4dd2548d4cee25b1b50c18532d50cb2f43aec33a9e2725164b4fa389e91b9ca4b4f8b95b475091925a850a1d9a68d644968a84c046888ddce3a84c5e6f0b)
(br 133
(br 106
(k 7 10 0x101494284f60959098d024bc90cf53221281081495ea266326f538336332f40c808a78ccfc8c8cd9ec850f5b040ce6324e51719a54a863a29c4399a951324090e1bd4f3d9084690ea2c864b4f1118e92f7c91d4262e0f930a645093a49515475094c9dc4c95233543173d9010a58a99a84a04544c28886b27e618caa4a2aba548a2a162a0c33f66a850f37)
(br 100
(k 6 8 0x1171214c8a740d1424499ada2e112469bd4f1b0b545485a38f68f0674c85aa648d2443b8992848f338678ba14c737)
(k 7 12 0x95243250c75b0c75711e1224098ccea70a76892123a20ca790cf440d2490c968a53c8cbe5218da1c53cce3d891146091a797d253db453a29d258dc5c2d4d12fca919cc619c48942689ee2e44488aa432a84478ca9115266a0454a2a19d9ad143cdca489ed1e423ba2e1dc5862a7b9b884c840e70190d144852a80c6c8ca2a4568a84cdd6a23a90a4b5314e92a7453a4b1b22a8c9158ecdda299)))
(br 139
(k 7 12 0x123434ddfa3e5016688d264a521c6a94a7b18e131b0f62322067b1d53bec5294f63a36405aa21c529ee6e40666344a48b70d46c10aa120489244f73726ec926e4389ba02a13db54fe234811528acdc86a36214551026d6aa1c428813454a224809028d649bd4f3b)
(br 67
(br 157
(k 7 13 0xc91493e50d31e66b5089ab721243014c95251d42d5101434c7999214a4834dd1316b01a3a24528a16a8c924444922a59b9fc5a94a5384bd4e73a2899dde529b833a944298ac9408b53258efb102869aa13495638a7ca4c714b371014dcc2d5a3897be4215a264a0464c344090d36b554e4b10a0e632b45325288c8da318caa521290a64368b24f5191dd0a84aa5aabb)
(k 7 10 0x294899eac91f290b543d592212534493731cd67b0910d699314cd14ed5319131eb5b33489b24f71b13234423d8a32a4592424952a484aa290a65aabb23614c6d19c65192669ea4dda241a07061944ce8a812591b4a489091529fcf6fb))
(k 5 6 0xa12444892941512a513735a644966634484ad6b64cc6b2767ad6d92c7)))))
(br 124
(br 137
(br 91
(k 6 12 0x1424a91e631292c32f4786aa848f1aa4dd2747d3411e3bc056a6884f8eea16aca6d67b1334dd2f4789f2d67734652fb09d2a51e295424aaec184819651e115b0ccc1666e99daceeab)
(k 7 13 0x2c28f236a70a6456326898c90c0c48a665382ac54b5214d5648d55d9dc478a13466e435299386296a8a9447d2a48aa325db548ac0c5486b1ea576331b5a98d0f2f062952668ef214a6365d89918a5aca5361a27b23294becbb12993a6e5e9f05a9de524a66602052abbab9de76ab))
(br 125
(br 139
(k 6 10 0x2d43e94aae8952aa7429d4a6492162a0428d4ec71495a881628a763c9c4a89d31d378a89bc55922729bc55a226f21126a962c746894925502314951028913252b466e1a33720268ce636cd)
(br 91
(k 5 7 0xd11524a4ee4a52a9d2929996b9b9371a27acbe0616a514a42d8d699a9a3c4cc6b5a84cc55a2c7)
(k 7 11 0x64a668f102a708128d4e77161478d123cf70308f26906c714e18b2924e5aa3c49d9a6498a8181a4c9484cbd4d19b8994a4132f59b85aca49953d4c9ba7a25481a6890bd44096b454ca5303498832547aa8a20676a71064a97353a6f0343cbc314b59489520d0e132f59ba7c31454bd4cd14e4fd165e54c62840a9ea73b09921e7e4f8c9264ef459089918a9f9384488f3b8cd325ea68c566f0b)))
(br 95
(br 133
(k 6 10 0x294b193d142d420e76a5a395393a3c979458092f8ca749da320f6a299b01a78cd9ea5e0819cd3c2c99b3d93b54516e631a2e20687938a94546ab363337)
(k 7 13 0xbb45c2054a46932588b522ea5354529378a96ab131cf620c41aec5a93f153175289b86d53c85010eea112f4e92166a05ab610f6b10b1314d51626a96a7badb1d0e2029ba7499314b516a9b0da1b56a20c7d4eac48a8996a98a1373d964835ab1d273b))
(br 155
(br 71
(k 7 11 0xa9adc5352951c1de8a8edad6e979ec16a628937ab1c63a665f1b06ab1cb654d030c52d482314b58c912c7498d50b23bad4224935a89d24daac73dcec3b8c931421515998d6f50c268902cda98334b52bd4d031de76ab06acf64e2d6220631debab52a6321dcd12227aad49da8a7ab262b0b)
(k 7 10 0x932dc3d5aa5a8cd689ec24c31deb4743a2f1b07f588c51fd4a1dcd13d8c70c73da37474382a4cd62c648d8cd4094563a25273b28a689aa24ea2a25193d56a3d44fd158a27c2251949cec40a0288a32295a28766c2c4bc5327ab99029308529a1e764ec9da1c3463a66c5e3610e8519b19102264d615e328b99c818cd8bcbc5487766a3210a879cc6e16a7))
(k 7 12 0x27c16a5f4058eab10d9da37171178d86746c5321a436366f11b4da4c8d929434d50f31b29a1e7623d150ce16a5947c84354f59cc6e1618c147199fa073b0c9334a92c49b162c7206769302058a11acd6ac867a4bc206a6205ab3b8cc2eb6a7)))))
(br 138
(br 104
(br 133
(k 6 10 0x47d3c2951e2c492a653abf041ced17a9bec4f8b73ba2e5385091752895294cab74189d1173da941e4653da657e2dc81a1c1f4da2fd3a3c9611655249ea29902c9e4613eaad1f37)
(br 85
(k 7 11 0x4a99cb713a4ab1c57e861334933451a7495a994925676770b7a9a7651d1d4ec4a94a2ec6166d4e6e8f07745c28a8eb24f6c74e85f1324ec959a31c674aa6c4a6be2de7640d3f0fa33a6c3e92a448cd0aa9d3d9de8f13)
(br 91
(k 6 10 0xc716263d6c58cecbb1329dc7c14a8741486ced293d8a1264955dc4c9d84c9f481a76a95d93b8fa3c1de768b8959489dc0c569524c94a1ad2a44d4d1e2644f932ad0839da3e9992935a558efb)
(k 7 11 0xbf2762fd33370bf4cb1c478c7ad847c0d135d88e8f643562771f73f25e1dc8f20cf658c0c47825a657e41b1e768713631d0d132529623dcde7632451ac48715ca4a6e7b7dc5c89ab62531356d3644d7645df69f))))
(br 99
(br 88
(k 6 7 0x41ade771f22e4f8831ad6e79bec2327992e7624e9dbcdf6a711d798f31069326e4c9267b9d8538a78ebcdf6bf)
(br 64
(k 5 6 0xfb26c7b2b650d3647df69f1f64795b4d879a746d53b243ceb620c9ba3c17d3abf29e76d5)
(k 7 14 0xfb1365f92a6a9923249b8957dadcd556cec9784da3592f508d0bf3d93623a617da655a1368d1f6ad0fb3d8fb479362254e9d6487d94e4d9a44c91229c9b0f643becd3453d4255322a63b943798f37dd1497bd512730fb4c879bd47abeca3abb3b4499c7d89b26456936699d9ea615a823cbfad9569d9f68d03da655a4a91d3d51a5154c8426c9b8ab7aa256a26c53a3e9bcec9bbed5b11)))
(br 129
(br 102
(k 7 10 0x5718c8722e859acb093696a3e44e5347054cb68625e9b928bf9bc44978d59d855a77499b92f4ed2927655cdec61943b8da44ad44d912c90d623d2fa3a868b211e63ed0e47c899dc8fa0c8fa3c3d8ae9ba389b3ee2e21cab1072f2165599c3b9064bd0bb09ec4856133a545da16bf2763d92655a3e6e81)
(br 88
(k 5 9 0x53d0d494342957f3728e9b886a9c2ec21ee70b5fcde5e29c79a5e9b1e685afe4b4527626e5f13)
(br 100
(k 6 9 0x26c1e6414e88d27d3613f135155b212262274745d364bcf3234ad53a044d8ad3b8909a443d142b43b9ed4590a053a26e40bd50a1a5453d4daa1)
(k 7 13 0x42c932529b94a49aec4ec8f9ba3e4a44a9533b7d92f4a49dc8626b7051e26775093b25313568a2a26a90799ba26ad5d879aec9bc2ca186d2066f3b5fb549b87d94e4d9a4a5ae877569474ee267a84d9b47716e558da891f64d93e27cab2dcee79a283bd0d3714e9089f7d8799bd1622294d50773da1654cad7dadc859f64da7d42b5))))
(br 134
(k 5 7 0x813243250229d624bdea15a1dd4258adc5096218c7740a9e76f3)
(br 139
(k 6 9 0x3353629e761629b4e9aa3355743276054d857e17f61508bf58c76173709566858a54ca949370a166aa42b56e58a553a29cad29253a6ec912a9bb3502fb)
(k 7 11 0xa115b110eeb11e64bd0b24a41bcd62bf10bb0851ec2f3509371ea8f27679a16bf216a788b34358ad898d5419133d4f323e79a851147adc4989d5b90b3cc55a5ef55a8fb0ab8f9f6f342d9a0e6f31ec9ba4c79b543dafc4693226ea28fba9a3ca26aadc9794754d562ddf6354992fc9fbee162544797e8d285e6cd54885a0c2ecaba3c4c5585dc9de69b07aa549b85794a856a16f454a53756bed3f21))))))
(br 82
(br 104
(k 7 10 0x5ba2e730b77da163dc0c7d8f685a1440e523ec81cdd0647885a873940d1762a449da2e0c68f28e169d106399561571f478559ac39a0c35a3d6e1073b2767b1f63dc5c4953747c2d7ea909ba0d133d88f9ac8f5589510e8313a272858da9c28d3a9bafe1620640e5e8727f0b11eb72369bc5df6cd)
(br 129
(br 144
(k 7 10 0x42c35c4c5692a1eb3719b173584fb1462c5cbefb16a26e896687da16676291f3cc42cbb40a455a8315262855d3c896696a8f11724df623cb5335458583cbcd76a7176176879da2e19c8f8589dc2c43aede6bf)
(k 7 10 0x47c4f54344e4e2ae3f050f32ae3e25ebb11e5397f3b93c34a19457d8448ad2feef459b82b6173793c442a51e5d97e14554afd621aa22622a911e916286b2ac254d6a111e5397f1166c945da762ad1e2ed4e1acab8f87b2ec8d89824c9f48b1414d3eb57d8a10bb66a057f29))
(br 139
(k 6 10 0x216c54ec3990b0910962aa46a8465223cce5025a99aa7137848538853366f099d8853354f4de1626e41cec1ee6f0b54afc0c548963391cc90b352a334732755229c54b14509124dcd65fb3502fb)
(br 134
(k 5 8 0x1271420dad548962bb10a10e79afc355e6a75da044388f5b843cecf35faa48d9769f)
(k 7 11 0x66a3cbf0c57d91e4648ea4b455fa1c1134514d7ac645f91f1d85cdc6a91147adc938911cd27628b729c899f62ae860fe43a9daa911aa6d5d8fb23ca70f342d424098c8d902558aba190b6acfd9a18a5ba0c3d9f68f2fc6697647d1362885b151e11f0b3cd7e6326e3347db14859e6bf438858d68f5bcfd5223685a0c5a8a962bed3f21)))))
(br 68
(br 166
(br 99
(k 7 10 0x2127aa4cb715d2a66e5f8a3c7c5aa3c5aafeb67b04aad4c945d26286c54fa6c0f654ccc7a96a62953434daac5895a2c52a26e2fa3cbf2ac23c67499569b5a81d86741a4cab62cec255215b98a1214aadd6a0a72ac85253d490ad59224e9ca443dad562fb)
(br 84
(k 6 9 0x415450289ea829ec478d6418f5515099bc2d5ab72a6206068b880a3d6e4fb349b91e5889bc2d3e5148f94c8f44d56c5)
(br 129
(k 7 12 0x10e5bbec2755a6499a1144e91f214356a7b0b12663e5766e90c2c62aac2759256921669372ad8a9f111485325b9294859a23d3727d8a04f926c594bed925150d589b413a55227053d59227c89b24fd6284faaa653d441a6e26d3ec566a042ad8a2c456a4c859f6b72ad6a54c80a83374a59a95)
(k 6 8 0x55ad455b142dea6cd192629131e69b66a7c14ec9315021f69bad52a26e9512a9ba059b1709f2556e4256220a9d2767727d921ac9316e8baacb10f6559dd6b0d))))
(br 159
(br 102
(k 6 9 0x1e66d2052122e9793744d253da16d10f540b243cd521ad2a4dd2926e8f68adc89883859131e643a0e369f)
(br 84
(k 5 6 0x898f541b141ee763168ab109bd151362aac2ac4a94582cee3e20b3b2ae26b7)
(k 7 11 0x20a7ab445592a3d58eb50ad324c590895276558f37db1d6a1a29d18e68bf4558b14a93b63ad6ba730773d98e0c73da16d14c90d34479b1d620ee9531d5618a3ccfb63d153e85058c056a40842ac4b74a91f3ed8e3eda20fb439e6c710b43b45eb3909da1d177d91f85885a1cd6091274eec925a94a1ab5077428874eb44f628677137629015aa3c92c4d5703)))
(br 99
(k 7 11 0x7dadc358f57d88f2fe8e2fe5e8725e9912a24d8a1f6b75a8629f69f16ab7a2ca4a991b07916a7b2fd4d29203474daac15293539215f8a2c85f6f3162688b71ed5a3f5094083db443da047d8ad344f7298182d56efb252fd0ab62c26ba1a2552b61a1944e8aac92b4950877d95626c969261d8be8f0ae2f876bf3dad419d0655b16433b)
(br 129
(k 7 11 0x932dca38a2c94a2c86169928e0b192cde16870a93448188a1a23c872dc549ec6699243a065a21a53a6e2d4c547a4c4a96a3da1c344aa20d6a4aade433b24a51c7aa065a21b3b3d4a3d1642f31923d85a98a8f25466a0526798955b8fb26d3f29)
(k 7 13 0x5592729c93a4cb72aea6b5156c512624c35adea6cd15618b3b3cc23ca279adcaba9aa429cc9798f32ac7ab2454adea70d13b3d44ed924cc2c7a98aab1254786b7dadea6d1145648ab629131e694a6d9a86866a64ab42c3148594beda29f)))))
(br 61
(br 166
(br 84
(k 6 7 0x26e4a44455a85eacd242498515b886adc8fb1e0a11e48adcc77aab45b99a5084893b63c7c8688b9861337109484915bc4d5ad5)
(br 99
(k 7 10 0x274203454ea6c4e97ed5132b1132488991113c932654d82b87e93242995fad41ea84a7c8f3c84fc25022bb091aa5ac8532103390991e481a2c0ca08d590a2240c9d3a26e2428fad9217dadc8fb5522ad)
(br 79
(k 6 9 0x1eac93540ef4789b3444cfb948659b9aa86ad4848b74e850d250d4856aad28e938a38fea1668a2c85174356a9b)
(k 7 11 0xd53346a86b23c9b648ab12258905648916a96b3b089b24b14e8ad35522bb3bc341566ab3486a42b550932264328d52d492a121ab110d4856a614e8c91214356ead0bb56b54252adae8551345790a1ab5488b50b15aa6ca299a648514f547add6aa1368d514749d36c90f527536242d550b350303))))
(br 95
(k 5 7 0x102ad102a10fa8e842b4542b119a1ea92b35a21dc8f5485aa142baa58e99)
(br 71
(k 7 10 0x34454c4c2a6173710b9b82d55737bb913a39dc12236ad4cd819133355268a1c1473bc4d1f818ad6888ec2c1ab3bb0c4c558d59d8a2cee0b1f54adc16a61ae89dab44ed22b5125415924edaa9d9c8f520a7aa746b35552c7)
(k 7 12 0x11721cb722e8107aad4cd419f69f0d53cd9a5baa45d90a123032a5aa25292c0d0d64892c0c6aaa49f6684ee5a4ee530311f9dc356a7722e094c0d22d52069921a81b24bb3b841a7c20daa82aa56e47c9dbed8ead18e5b84eaad0b4ecee0ab20a9fa39de2621c358eecd276c77d8cd20a31d0ab10a1244879badd06d1))))
(br 93
(k 6 10 0x4dc2c4eef317e11f2f42da2344a723d922fc7da556220c4ee268f15286a9cbf6aa1c7d8f33ba7c3d52a20c778990b44d1eb7)
(br 133
(k 7 9 0x484688b126553190a9336434f15b4c9aabf22e8c9452a4a2b3642fb11e2c44aa649f3b88f13257152519bd4e0d14c9ac54a3c9516a66952255aa835bc7c51453453d1532cd8884f932cd8c8d1334668835baa63b37)
(k 7 10 0x1522a4cd4aadc2a5ea2a62614f5659aa78b8629dc4a5058fa0d3e79c6c214a921c20c66a556f1f1e643afc960b78f8c92c499539cc29cbf175626a96ea92dcec5388991b7aa8b2f19a5a88f29d9258ced0e45ca9162c7798f52d4950fe8fb153efb)))))))))
(br 99
(br 122
(br 85
(br 89
(k 6 11 0x2d64288a24ada8e23622a909529d0a4e9528102fa750242912c1153276f996a428e91d4aa4a4cc3ad7c3acecbe4ed4e9103d9d44ccf68d54895a42929398e9d52246c1dd374309151e4a2f9ed3ad1)
(br 83
(k 6 10 0x24a96a427379a375b0c9798b59dc549d93729f394ee36f908ecdde627cf91231d07d1e6a61f68e9b136858d89ca448546e76c1)
(k 7 13 0x9babe5f254608be0f651abe5f449154ab44448ad13ad18a89d97d822a5150c5a0b06567716a5486296b4118b210912a65a90b445a9534d44838ad4c90514a93ad18a86283da24909e4915a97c275a2717c84489d408f25f0d19687990842a72f98d9c4a98651de8f2560829d348891168c549287919c85a093ec195851e725a682c113a548952762a2829d60b463e9b)))
(br 91
(br 89
(k 5 10 0x234495929115b48ab4234754b5257d83aa4417a36b635aa49d15221cc23252295)
(k 7 11 0x2b468a541a2959d89f9b4892b65677122184915a89508930656a968889222958f69156a0c2a45495b15152c11394e9520833daa69a222ad8a81e8ca7b16ca960c7e7647c2a4d62a69a891522225156c54498d6c195a3c7c87ca45922556a254893e5522448aaa5a2222912428912a54c555a224911520eb470d33b4ea3d82fb))
(br 79
(br 121
(k 4 6 0x8f15abf0c18da9c2fd6a6095a4dc60c9d4efb)
(br 163
(k 6 9 0x8724f1f23c3a8752d50ebf02a4c15fa1c3d95a75a1a6c21d1e3054e23ec14dc6c22a614456a11e44506b529df2222ad10ea9448689d4a6ab4534c2b53d83d9d49398c9126d82fb)
(k 7 11 0x46c2a4894563e454c153bec2248d97c7b26d5222515568a72447da365f609d4569521267b5a8ad60d343d823d3d8fa6c4f52d18b39539064e5371b11b4953647c9341cad83050879b91e4ac9320a1d505b3d6d3626ca690f5b5f882c6d4f2f)))
(br 73
(k 7 10 0x31462a9c48490cec48a234d44a2a26c47891539373b7caa49d87b90a821367ba68bf26c9dc8444c462a11e5f936870874797e4d85490b1b53cedf2b52563592b4797e20c8f11b415069b5a88323c28a0a0a2831c6769b54882c6c53eb68dbcc8d88f8f9364e440c548ad242d6cb2125e8dbe6e6154f328d2fadced4ec1)
(k 6 10 0x14d5aa6c2452a23d36b3136548d12b6a92556610647847a0c9556d66a902fa256a1a35b1224d1229559b26768709393a48a427b5688923d522054e22a1ed1547ab48a82050d9ca448b60a9d92f3)))))
(br 132
(br 96
(k 7 11 0x24c9b051a4ca4aad8a27c95a9296a8c5aa4d0e47c5994e81053ced6b0d0a79da3e3d4891f0613baac628915aa4d373917e539362de5626ca79d853cecb73b875414b78f846c14256359b5622932b1ad46c51360f69b48ad5272728a2ad8a2fc8f0ea629dc20c8f62a4d0e3141f58aab24d36a9)
(br 89
(k 7 11 0x12b27254c8c2190d52486a92a9998ab538912dcb5314254a73989530b541b532315221cc614aac4d33b10504c9ccdad51220f65b4ace695588589326f13948a1c154e6ab6284c889559cd6a48c9dadc46aac1ed2a4791a4d96d532d0629b490ad686958ad356ba2ad2b0f65b95695a449da568707555a6d5311)
(br 145
(br 84
(k 6 10 0x2561dcf6bf02d5329595cee526229b04b9d82c6873b2d936a712a4794e23c891b4539214a86d1ee02b54da4c23d26558bf11249a3cf60f6ab112516229f24d371f)
(k 7 11 0x2fc2722249539c7c4e4f29b5587123439a6439a7290a454ec512b4a8770399b50d6a8734aa254e093a4ab67b20a24f492aa2d7eb112b4a895a4d1e2243ca7c995f84151611277559cd4e053c4488c7d3e69073264539e556770675392a2b63dc9e02934dad49589bad9211630d5383d9de9226ca74ae2229a9b0a4ce4beab1364061a4a81851e73a49ee3ead))
(br 68
(br 166
(k 7 9 0x54a761233b53a3e952225148f94e959dab40e6b12442466ea9968ab8f856a0c8f15abf12655a9e76d514e4d8ee136a949c9b9ad268f84daa4ad45c56c3456e4e54c86761b48fa872126f270a7a1a3e9baa622b5)
(k 7 10 0xb53cc2ad8a2acf3588872acf35496c26e8e55c7c2b45590ed50e643ac4b6132b52b45f94eb134cec26d5679862aa45397eb10735892250642b5978a916a0f69b29c8f54848d74bf589542fd6254a067693))
(k 6 11 0x24c9dc7d1ea90773f63e126d55fac41347724d1e0eea95f91f1ac12da1a3ea9559dc8b9564cd27a4c444192a934dad423c4cafc9b242779d827d37434de2254c5bcee3ead)))))
(br 142
(br 77
(k 6 8 0x3445694947da22b4c927df7151923144292ac94395b55acc454ea5393a214ab29d923f48515649a22a962be42748543853a151f4f87d149a19dd1f215562a442a9d26c1)
(br 72
(k 6 9 0x15ac123c272c529e9ba1582a711e1d42c4ca2774f26a156624cd109dd3d19268ab60a154ef90b1ae94753d3b8b9391532d4456e10ab116ed17c91f4ec3165a8fc9c4fa1582fb)
(k 7 10 0x22a4e982b10c1629a2a91926889d6091b3cc49ced528f09d9d87b1acf93f6b605b96d6c4187c96eb73b54afc60888b155223655a77371635b4282546b58a15fab319268911254bf0a296b455217ca4a0ca4afc3b9a295588b72a40ca3eb462a428a962ac5f209da1672b122a162f91634942a649528e2bb33223479daa566fb)))
(br 77
(br 79
(k 7 10 0x42922c51121d4851b4893e58aa9152222a90f68591a2aad1538f9260daa724e46485118a95b08580d1c42a9ca1ab6937cad42d6b2488496926115c1860b1f22ea74283d9745aa2e6d0f636c15262149487e47e8eb510aad23e95c14d2c1)
(k 7 12 0x12288d34710ae8fc844850130871525012871199a3e4848f8ee71404aeb515a15d2f5ab24275923e55224291a2a610f657242890c2f91f3012b648d15304f9a492a3e602c95aa1c628850c5414da42cbd82202f904f23d0a0d6850d6551b58ac15484192a7b07b90d6d2321a1a49190b048a8f629d0d60c149d84c90e8bd0d064bd4ef907c8f75b91c056a93))
(k 7 11 0x14f4326f111ec3e54e8f85a89956a3c6b81d6c2dc8f9b8c18f8f31829312d4f3b0b7a685b9273b1271760cac6a919589212556a47d0316f215690309f8f84fca607472ba90cec242ad5b8c54f881ca5aa46462a572d58d35122c468adc51d1e53a7d821aab745c344b53556f0311e53cedf2fb)))))
(br 91
(br 102
(br 89
(br 78
(k 7 11 0x13b80d843da561d5177d919484a0a921be42fb2aa4a9ab019d9a495a267d92b226fba4955292a091390bec526aa6ac06767708d2768f3886549523111133b82cca43fc84821ec95aac478fe3d91b3ba4c0c4a92d089378ee35c86264ad21208a3a763fb0692f5)
(br 72
(k 6 11 0x23d0b1eaab01ddf68583fa9676659b8438eafb0f634ced1e4ac52cee523d557770699da064ecab22290c2e8a276858fc8892948607473a87dc454a253034a88f4b43ed1e55c85eb61)
(k 7 12 0x8590b1ab3b5387ab55461dd568d28223e421cc8f68844c84494a3c852939b460623c234d27308cb548ccdc8f234e67188a94358715584d1dcf51d4716a8f5103a0b55120ea3b877226f535aac3ba0640c77061a394e35bd64288b551a1115053b6a9b455a767aa34819ea51e768907a9aa6d23676a747aa4485aa1214ae7611e71a796e5a25644aa6061aa55c85ea95)))
(br 104
(br 85
(k 5 8 0x2952b1f11a4c9153e52a770a53e5324692a1eac13e522a71034ee6e8f8c13e6561827cbd69e8f)
(k 7 11 0x3d9dc8317e444488ff0341a94224f95387b45442e2a7aa25521f475042e2a773ecdd322268fcec35cac8191a448506073b2770b4188cc2d4f37529cc468a748892cfcf907739c55322564ed039ba0c9d88381afc9da9d4a40c9f2072b44d1f4aca43065622a449833b5386b2ec154f539a24554da3cc544a92d7abe5321ac7b224c14543da2a60bd5523cc4acb634bec39c0d4a8f))
(br 74
(br 144
(k 7 10 0x11f0f93bc4c20d4b3706b4481c4ee7d9ee923e47d9ec3262a7c9de3a9d051cef133d81dd7635d7cb1a26837c835c7d0352b548f889be4ee144f92954eab126454da1f671244f64ac369f74f2072728e7ac4df22a54a8f)
(k 7 12 0x42e3e0f6770f6f50fb6aa26063541ea6b6aa242ae3ea5958f511e53d2b6acb495ca4ab08f354ab969c453d2b9686b55945f3412164b5f623ea5958a6ca60635495ca47adc442e3240e53619f81aafb969eb477ca4420cfb2531381903226779f834a741ae5681b551249c1de2644eab29129939534a4aba7cb5f301))
(br 84
(k 7 11 0x44ceca7a3e3d5153e4899bc2c44885a1d829d22e1ea88c2e7e4847da166f7cb541ad0e46903448892228083e96c6b60a1d3abf1e621cf629481b043b9269f913819ee76206874ed1f2067a8f9304ef13559371dc24e77530c649d133baa6f9282939324bd0e4852d456762247ba3c0df60e288a94b0be4318f59db040c6b5354933d51252d744251fa08a5889ae568f)
(br 124
(br 95
(k 6 8 0xa50fb42cee9d1ea88a6427616264d514f31a75f64303e98c774e9034484e91e7ac8533610b54f83cc454a524f54e88f1217aa753259)
(k 7 10 0x7b2ac1454cd4e4e13277223611ea88964d72b0d53d64e4394a24c90c9d32fb20228f2116a28e7b6aca495aae06274992adeb130ee469120e2609dd3a222609dcd62433d0799e87327e331152880a22791f6891293ba456a1232d07d9dd23116a846c8418df655a1653ea66f02aca3214cd85eaa7))
(k 7 9 0x13a4cc444e94744d33211227b2021ab2d4a6ba1cc478e6990c98aa764289156164afc8423925486cb494eb0416cfb2ed1e20c8f52854c44cbdf63d490d86768f137859cd4e6d22644c9d818a52428ba761645c1dd3b0b18229489aecad7e103a3c4c1ec48b0626bb182aecad1e9f))))))
(br 82
(br 122
(br 106
(k 6 9 0x1090f911b2138a744a84aaec51d3b90c0d064ac90c9d031064ace51e484f953a44419213595d2069ba267dd1c90911959ad1e1b48906d35c8566a9)
(br 96
(k 6 9 0x1478aa0c40d0ebf14222ad14197e53c34ab0da1ad163e881a1d7e9d1a29da567d845bee2a4ec871f71381842c7b4fa1a6d0d682a2e4e0d6829c4829b5528f)
(k 7 10 0x9cacc950d30d14e59855906514ac847c93e0da838689f24303156f9071828d70d53921132f91069f2a57e1228b1f63d94248a7cf90da388714489fa561cea67135aa51eb513754ce6574399ae1a1fc419cc4ece68f4362a4ec55d1c2363aa38ab7cce52220c276832b88344cd70d13b2b8fb4acd68f14344c9ea731f2a6456172b35aad52d1)))
(br 129
(br 137
(k 6 10 0x20c3da3ca08834dcd52830d588a990a242c4fe5d96647cac505fa4a52213e6aa0ca70f6469aa9190ab453a8e9d82c677159b95628a91306524ec7b0da7f2b68329e1ad1)
(br 147
(k 7 11 0xf71f0b1869294363e2546093bad8c185b44ad9ba0c1a256c46163e45705b37c2e564e49d2d4c14943e6b7217d851cea2846aa44c194a0a7b8fa3c42d0e47c5b478e611f0b41afc568ad216d1488fb2ec44a2d6a23d0d6093aa7)
(k 7 9 0xd50ad53c345397f2917e5382b4dea790d0c2d6222764294bec2a95a3ce522cc56a0cbf05fd0765348a70fe44a0d1af390cdc1fd661fd061cc338fe2ba0d7e2cc2ba168f3788b0b67f02d9c4febf26e6a95d86a0d632b)))
(br 80
(k 7 12 0x792d43692b14e47c2d3e24566245a27310b3ecda3c89f1f6d16087cad4790fb3f8da166fb218b558d251f89860b44b39dc545a9623192a1065391e916895b47d2b1218fbec244f347c2d3f27039a9d3ebb)
(br 136
(k 7 11 0x2ec7c9cc5d8f339c84569f2599a31502347335a3c59aada2a902455b2141917538488a74ed7458c55660e647a8aae839d0eab1568826912b313abf08fcfd2b26a3d533b054cee3e29e869b8d51ccbf4de2e1ab4311337598d511654a3c6aace5709090a45064794e4ac8ba56bf5488f29cbf45d2b4f8a72fc5251f2b7c81ac8947aa5a327)
(k 7 12 0xaec850d1351321aa716253921162833291e22e95c245dc85aa9516248a422c62a3542b522469ce12b30e6575454898211ec18ab4449d823054e22b3b49d5a29c4896273868799f649e17211072b4f81b5ab21163154a89da4e304714e8d68f162950959cd7e10b3ecab38d04910d6c147935521167311f15053d764ea288f29e729124e4162ac106b869564ec6b47aa5a31f)))))
(br 122
(br 96
(br 78
(k 7 11 0x21b271214790d53aec96947908939cc0cf9152506067d11e5f85da3e260394fe3a47616a925f0d40cf953a1c49d1514ebb27e42226929b451e5a5f94f49153a0a762268f29e8f2181897a1c5f94f3b3ce1a29c53a1df21f75f11589865a4ced6669)
(k 7 11 0x68a8440c43b45420db2b096d84db0328f211051db45228f11d548a3a0ad148aac29e1a23c1acd30d5087ca9c7c8a786c9c29e722ac8f90c0d22b51a27c8a917e24c7f2ed0656c41cac97c4cd6a127635a9e1a434f922c54e5aa94782262644d42771f245a9c54d032a66e958a989a3d567d))
(br 104
(k 7 11 0x23c419f47311e1675339a64951513e87d3687323d3207d2c2871615dd3cda8f2ad2b1520a47886899399dc39a9c968fa8f3683d9574714764ce5122ac929d566157390de54d572d7ca444a887414fa23f0d3a85397635d3c4de16236a67323a97c34da1ed3723c828d70d106235051ae1a55d6d12142732c242d1d55a5447d427d8a90d2168eaac1d46b5586f86a3566a9)
(br 106
(br 84
(k 7 11 0x21621d768f2169da9c96a1a44c43a0c8f91f51e268f9f9ec424a22331f5088fabb3f88a243682346d43cbc21cc22a8db21b091310b36a9c3692d48a54def908936850a0cea4ed1a2163598425692c2d473092d4ad2f35a348990b9f9d496a4a9095b889b50eb3)
(k 6 9 0x478a8c0cda28303448484e6a1598712843ed7c508e2ab21df29d25a4e92a2ed4e4b50d147898ad4191f242a3c4d1f3f3d90d40d123ec590a3cb52a539bdf291))
(br 100
(k 6 7 0x1ccdaa1206139449c61a7cad4448891b6061ec29e7289868899dc55a3c539bdf256d1309596d856691)
(br 90
(br 124
(k 6 9 0x18453826a1d1e6d0c29514e308872ae4288a244dd1e26ebf0879ba268f90a6425f61398419ed2b13a1854747beca2c2d0ea11063ed133b889a3cb22268f29cde91)
(br 138
(k 7 9 0x8d2241448f90a649087b868994fa843cce246841c451247ca3a5f6111ef336aa4478959594728e7b4be420f6a125ea3c86060e250cbe1a870a1818568f3539cc9d84fab495a19269d9089dc8435a861a69)
(br 68
(k 7 10 0x139465112549c895a0c0c1a5224ad0923e95ce6830d055a5455aa6422832d28ea0a6e29ea7218197128495aba9cd0421cf315263418ab53839d06272186d6c4a941484245164ecef3986847e1a96d060644479a173715f90c34466e29093788a3d533f)
(k 6 8 0x8725490a642168f1e68339a842ed1e2344649bc461642d768f39aa48f8509228f9687125e938738fa8491868952444bd1f86a06a111f4788f5d8d62baa67e7b))))
(k 7 10 0x2cc8a9152cce6610f644444e863ec8512143130a1899a5669d222508831219dcdc27543133d845926752347b1063cd3b90a2289046d4cd652616b339aa48885114528cecf32ae4248447d131a61b4d0486268f2891f82cfcf611e56ce72f2864a873adc8484cac8e91d1574790c4d6691))))))
(br 132
(k 7 11 0x10b2ac29cbf9d8369073b3bb543992a11689a3cab5ac841cd2647d560931aa771a56a5510650941354b13b8d2ad9dc345497e2540e71f44d1eb515a4ab5642284bf47d430a9418b5478a95f834a3cbf1dd5b3b0d22b5421525dcecef13869ec54895a7ca9478510ee5085094f2748ad61ac10ea4455a15a54cee1a2848d245560a13a94982ab4e60733692ab106d9d9432672b88853cb48d39aa5aab3)
(br 137
(br 72
(br 129
(k 7 11 0x58ced2f2a2535455465f2514d7d961345760b12d6c2689aa559d8ab08f3692a6895f11a2bcecef6182cb42d48d0ad44967653567626f6506d0f677a6b541ecef45a3c84309457d8b52b42b516255f655b544a8ee569ee9a20aa2ab5661471debaa2ad451ca1aea8ad57c882d4482cb58329)
(k 7 12 0x2770d1667c8b51f2d5ae92b4354d304f9938d13e576692524ae0a8f8b30b535642869a259d749b8b1a2a1a6aaa43450d3d982bb9d9dc3465a9094d2adf22547cad6520eeb5868434f6770f69f2a4f96a8d13eec23449dc363ea1))
(br 62
(br 96
(k 5 7 0xd13e50d142bb0ee50aa486c9451e0628f0354853c0ca17c8a3a85a315)
(k 7 11 0xbb077589a26aa1b0321a2c60aa90d17e90d162509494855b034e8828b1a69dca1549ec2b6428690568886a852d1a2fd15b218183b8d12c6061d5434506896277a2c15528910d27d422a44ee072121a4f952a1568538ee1b4a99b93a6ac0d0d5893b25e2ecfba391f292b19dcdd0d054a767b474eeab68c542d6b18a94513ad51aa27563155094513ad50fba3c5606f9))
(br 80
(k 7 10 0x95152b51f25994754b5422a954e903435824343dc0c23df6f95a8b31157dbe43bc0daa6890c7e881b553a4558224347434952564bd471ddf6f95a87cccc3e63290d1c6b47553611aa7e8a2be56a1dd3ab1)
(br 129
(k 6 11 0x6aa6e9512a54acc274f64a5f6254894a556152065aca74d543562955d9dc5a9825483553a549ecaba38368eeb5304a95da3c276c2589f65d846b4556a7)
(k 7 11 0x6aa56952ccd11152ed2a30566255a33b1562ad7616315306d613a5a952fb07b4eaec68952aba38952cc82a3aa9156d1968b52c46a895689635d242485926a982255a23550d58c545850d9991d2c4d553aa45890d4e8b13555213a6aa1ab14aaee7677)))))
(br 142
(br 72
(k 6 10 0xb12168f1a254c7c548b13550642c355531f478a29ab0b539b44794e195f650c23c8bac65afb4abe415475478755385091f2854e7568b041d5a25693b9c83f545509d4c92b4e61d5522548599562b3)
(k 7 12 0x1fad10a14466ea916226447a55a242d45434d5549b42c57e2c52a4dc53d3c6abec4eafd520b1a4a2250c2d43058cdd2a2a51efb68c5419495274aba18d12c4649528f12a9d7dbe4344a94790d1d4509433ba754e23c8a8508eea7495529d5fb044a93235542355622858223cab2768896150b5552b3))
(br 124
(k 6 8 0x1a27720c64a3c274a9479542748f96a5425a953b90626e77206591bd1e3ed4eb50a38bb96a54ee42c96bec858ab2b479433ed4ed5)
(k 7 10 0x81a421dc3bb552a40d2156bec86a0c15b0b8fa1a4f4ad81a3c4dd1f9d9372431f859052b42b5628323e85a3e561ab1740c56c85f62548b27c20b1f45c347db4434942415072b13e6a8b12b50642d4e2d4ad3551f03ada2429d298b83cd4223d298fa7e421dc4ea9c4faaa2760a165215aa3e061dc8f15453c161a24aa123e94a9c53c15a2c1))))))))
(br 95
(br 102
(br 79
(br 64
(k 7 10 0x9314347d0624c8f95e9215eb680a6cada0284a3e5352945d272b127a182fa1c2fc9eb61dc3b8f7272468710ef3a4849d1e97c0c6094af39b92748e02bb1539e92713d4acb687ad897a568723f274187545c870f9a2c9e0223b4f0a18aa127aa228ea1c7c8ce3dc9e6f0b)
(br 163
(k 6 9 0x909f2d512193890b550f5b1254051e214a194a6c4a6923464a21c304f9438f93ba744cb5686bb03390ad14392f28d3b0b)
(k 7 11 0x81a3c0c181a1d761827ca1e572f2571708726d82f31823cd2f4ec2c7c88ba852615c50a4c79a471f4d91f0a51b5421dd8293958c13cc3cd23aba1c3568650e461424e90a77a9c9d761a2a10f55cd1f93a6e9d858fc5da9a4c8428f2bb8185dab6872524ca9b37958509134d0bb81ca43da66a64ae2e176a50874dd767b7988ea84529ea404d142a76175d)))
(br 73
(k 6 10 0x405290f38aa842649d2862a28479a758208f4cc841c6424a582a525e7991ea1252a7368c11aa448a1a92f38aa85030309d938a30e2a529cda13b0b3b88f20536f9)
(br 106
(k 7 11 0x88a94a304790e6d90840a1d3a21c2250e815088f20c27b1127b2140a1d4b0314618c41a0440906874e92122e2050f0308f20c873891728a9ea8241a1d031152840c539de164ecf6276a70eeb543c8532f905b50140a74a52862e22ea522ea13d87107190c0c215763f86b1fd03111f697880cce7623a7f23a8585a850eb3)
(br 82
(br 121
(k 6 10 0x13708d9088745c47cde22a922e2344466f0b43c0c14590a4a94d1d37339292529b8b89ba52a107f32a3a8591b111294693785c0d0ed1)
(br 67
(k 7 12 0x4a43ed0b40accd107d9cc9da17375993b1f74523c9d5492b0e73b12fa2bec1953b0b68895a2f3725626c32d8676f912fa2bec5966f0b40c449b87f29273216815990b68a84928f906da09f3231255262290965689032f42e8a0408b25588a433b2b2a096588c2e6e56d2b4ec12e564ed362d5772f45e5303)
(k 6 10 0x4a493a2e29d3a1fc4c8819f268cde768313b45d02a32bc2c949023e49493f9db44ae3e64e42c59cee6e0af4924b294de2e7b)))
(k 7 11 0x484539426d16af91e690b44368870ef117c82e8daf568879c84d13e415dea3b9ed528f10b0a34bd0b8aa4a896888aa8b0b1113462a871213450ef57ca74b68fa2a9ea21c9b28e4608726c54f5216a322a7aa84da42ca1448419470b09a7a91162976877c896a6e55142f5214f681)))))
(br 122
(br 106
(k 7 10 0xad94f23021de75b3d84e8f2a528e91a65769f0f20da42a054a50c34485424853a2469d36821d769dc854b031473d93e214992850eb309dd74bb4c824e76a52845da76993c88315c93a6e6323249cec90a6497890a33610be2ed06599d91985a1d3af9)
(br 79
(br 155
(k 6 7 0xea4c832d1d0e7b1321a287a3aec21c3d94b5d5dbcc68a4a3e632274812f88a982d13e64e1f2a91f2b52067cb045491d608858ab450f0b)
(br 134
(k 4 6 0x20e4e7b29c4194e9b14e3064e485e641646bb)
(br 78
(k 6 10 0x26448c993ce4271093c2cbead14749cc640e0a29de61e6bb2930b43b0448d760631cce3477d8a7139505493a9332724e92a5e87858859768729de6d1)
(k 7 11 0x1eceaa90e229d42b5242ad0f262879568c554817cea36aa421e7e856091548442b1430b440cea5628ae53aa420c5f3a85b1ec53a945397c9b79896a4f4124f3982b06a68109b609275292721d060d2399dc5da1687087859f7471767d95385c9e921ecb329426c874292752b064a8f))))
(br 73
(k 7 10 0x15b233044856a5689926ea112f40ab62a52885a77370873689bbccee9d1154855a8160c0c4e91540891c8491d041ee6e53a856a49c8729c45cbc408bb3bbcc21c77938a5284ad15a779b94f3b60c343c93221c53a6ea10834388f939114866e995a81e676b50c6a506d52a3c2923f9385acee6e23d0e9d20582f9)
(br 82
(k 7 11 0xd12ba4f530c1a9c349dcdc3d9463e4d12a5274787ca064eda2574e8979252bc0c4c8f649cc6f904e90a8323cc63db466f0b14e29e064dd5251d3712f4e53aa768bcc216a941818d82f928292c0c329159fa0642d4192b453a088ac28185cfc22a6385be4216762a48522b3f85b442ede69d92585c0e6e26c5dc8c4d976f3127b9a06598851a28d9fcee1a87)
(k 6 10 0x4388abcc479ec438f72390aa410f2191842e6e878ac0c0835aa3d0eb30a290b47a1d521ec418486c33b054d16230b9ba1d6af908f908f24286d2347d54842d7629e464bd0b8a8bb7ca1d3ad1)))))
(br 132
(br 134
(k 7 9 0x21442a7c5d8ca1e643a7d0ac11820bb43acd2342ac4284f6609499183ba243bc8cc1499234fad424c3d91259ced5a27c9358b5450d0e9592721ca791829ef6634ac43ace76176631375da7de627a46a1429d0a81093939525250ac10e629e4e42a862ea5)
(br 106
(k 6 8 0x2952313e1773b42d0eb307b569324f899598870f25da7d4b211164ad3e28c9927e9a2647359881102854454b17)
(br 155
(k 6 10 0x62c842a56b4d10b4ad3ec113e019692bb58a14b50993290b47b150eb31e61773b10e4451f0b95885cad3e4bc1fc42aed0f3b08121442a1e930b598959cc8527c50a222175d4f50a8114d88aa62ea5)
(k 7 10 0x9f21c26485c153e30460acc418bb9da4631616a943cac4f8e62a4bb4389f2642253e54a1d8a1cc47c9aa952c844ec2951eb3c2d0e2945284f9cd6abb0b54c9432771f52aa6421dc2c458c8c5dcbd0b598ad9772342d3e2853b1423bc8c1dd1f0b54a1e5745))))
(br 82
(br 147
(br 79
(k 6 10 0xb1105368f2c10f22ec9b60a851115a3155219d824ec0c829764946d3165625f497d8a316a3450a8f23ea4a76164711f85a1a1834926f117c9ec4d9f60b5589830d275268588142c6abed4f17)
(k 7 10 0x5dcad0e08f43cae16a910b09d85cad0ed111e22250d4cf6176286172b4388f2643f29c3898258a16870b5304b213ac15898d26f906090d35642539b5260aa4eb047ca4621abb97a16a943c0c4194e0b130692f94988ca927b408a494efb9489da9c27582938683689ca15028710e42a9dab17))
(br 142
(k 7 12 0x29c19d371379da3e1611f377984de1642d3788cfd0ea92764ee6e4fd0e18d26f90a18a84396d3a143156090b26ef321d52d126e10b3785839aa4409aa86a150eb307dc7c91dc4ea51c5dc8cfb42d0e25f4947e52216525115da1c908d18597737242a779a7cae8c1276722c48ab05260da7e9cc2c30b9b8d54a5f7155082770bb0a047d9faa109ba04d5858a724a9d355f6b113a1ec9b40b050b17)
(br 139
(k 7 11 0x3dc2c570e642a9c3e5264448524c88a0c9c90aa7b0a742a6a28c812c7b166baf99084b0fe2d926f92a30b1ee2b370aec456a9c84194e4e8db61166424ad372c62a1033942b540a93dac6a21fca713960a4df30d)
(br 83
(k 5 7 0x1298292f15c58a1d03030c131a8e4bc81a1d02f918210e5b4e881a1d0ad1)
(k 7 13 0x1f242d660d12a4f73f2bd1cb0885689f2868f922a6888aa434554bed0d9f8f956c454a1215020e685689155748554dde561cc1ce8aa928410b88d252ba28d1949aa2ee1a855987122290a535b15556d49958937ddde06870f92c62a11ea940de63d881915688b5465157cc2c932b8d143454be48a911548b2c54a97ccac2856a42d52464a4c550ab31627c911859150ab21b2c0d0f37)))))
(br 142
(br 67
(k 7 12 0x1153ca842edf227ca18aa747c88559b1459a42217214e85862f15216b350b549b9aa7e88ab542730b9b90245daab34350a26e68c54f94eac43e53a455423e42166e7ca7442c35621024953a86c8c2153621576f308550c2d3ec10fb1633b7c90b1e7439f860bcd0ba489f39860bcc4562e9fc2e6e154851664edf2c54783b9b4f926e92b053a0a760a161aa9)
(k 5 7 0x2a4b12cd171828bbcc29df213ab1102c18ba4c629621f7153e5521f71721a40bcd829f))
(k 7 11 0x58c5c689522a51e408c12069d435628708f4385a90d60cbe064362e1f24562e9d3148297653a2ec140a4c4c899808b50f6368e234b060a31482b050212342b1440d0ac10d2b59490316a60c1429df72f1f3471f281a9323a28b12d4429022146982b061a9f))))))
(br 83
(br 102
(br 85
(br 104
(k 6 8 0x9523c50d2a47c54488f54e92af908d3c83ca548d7c94ac513a0b238a751a48acc4e8a51ea8f9d522c1)
(br 124
(k 7 9 0x101949e4968a52748d909c4918abc8c4f4cf17a793f8990b9b89d234912328510a4da3295132609de866b0918c9364649b4994f26c96c650a466224051113a29f394a9c490a644b50ac13b889ced394ddeb1b)
(k 7 12 0xa4cb50ac112248542484a18a83a9ea9109b53d3d5262e8560a7c8b849c85034d9217a8a11924c8a3218a90352a54274952342367aa7a3285388a4a158221c950fe8d0ce35aba12d2a14c6b19e92855090312a7a8eb61129494f54646b08b1bb89194a51dae8514aa1522b3)))
(br 79
(br 141
(k 7 12 0x10147c1cc8543a5254a8423aa2a456711222f50b55093d7a9120da5da854a3d543142969eb4f91854d237aa441eb61424c6a15983b9ea631ea8725a7560c84214a5628914a47a9d5663d5291ea7560b4453e461cc87085489a2425434f598892149ea1c52d3c9b60c5ca188745e6e122809a32d3d51a2272924cf5082808bb2cd22689828bcb4ee25b1922f43079439328bcde22f9)
(k 7 9 0x912d4c9264488915a88560ca447889be44dc0e5e50c8f09d35686346272fae8346272f0d11dd3a132f96ad0c344f5a78f58188c9eb2789a3e8ebb27aa78b58f8b33e54711f4269b5d9b8c14e48ea9b375749bcbd3b0b))
(br 73
(k 7 11 0x2d44793b42e2a3551b9191b628a09d48f60aa48aa5253cc18dc5c4d8c539860cecfb47c0c97a52478792149b5a89da3d821aa47a2efb1373b1216ac2c19d2f3991ec5ae8f526c6aa6f0b45cd65149b08585d3d3b2764d89cc0521a7c5ca7a7642936c522e3b9ea4db0636f9)
(br 67
(br 106
(k 6 7 0x9dbec7a90b54c8484c5c858772167646497a370b0ef3b5dbe47d8fb8b854c449090aa185911153211130114f9090a7124242a8676b3)
(k 7 13 0x13b0fb50e7614e161521ea44dcdf259bee5e56e520d1529f259cec9fa068b9330b9b9cc4be064644ad0df23e5a23441d5f2c960a742ee461f2819a259aee762cdf68f0f59f8f59195248d0b4ec91a7685c856608d42c92b38b92d0b31de869bcec8cc444b57664bd5f31b))
(br 55
(k 7 12 0x46dea85be41eb1b2148f91b442427323df2c5089598b346c85445f24ed1b688bb13a9b818f92cc599a29d16668c6e16089345669d10a88c6e2ea50774e844acc4aa5af98d8912647c9671b27616c92368587aa6576444f529f0b1f6a7c5d66d5)
(k 7 10 0x776aa3448891106c168a94529190a988cddf25da642254a1651f4c8f92228fa76a50e6998d8f9294994e84c96af90a15293b46acdaa4a492a7a9d850a969f1b11a489424653d7d89ea9e8d59b562e63))))))
(br 122
(br 96
(br 85
(k 7 11 0x4e5378a842d0537929254b692454526a64fcb5030323a15c5dd051dbf87d277152eca3a7703b2c848f91b9ca6e57c215031f10b23a0891a76a99dcae10a9199d3e27a9b9759daec326b7398ec345089cd4d1d4898a23b6f5652d4e87f2449ca2a7522a9ca054ad112da7a6e4e49dc843e90a2988533c8c4e90b2d4084e90a9bcb44ed5342c8e9bc85a7ce636f9)
(br 79
(br 141
(k 6 8 0x12d0d14367a96e04ac9599b8ac9b4859e8f913b2196aec3c8ea8285b274848ee6d0792da150e28e9e9b536a906341486bce9e4b43caa50e41421479b3bcd3739)
(k 7 13 0x3cc97a4705089c15762927c86d2a4c74f49c872b48f89ec8d2549e9f0585854a4e632b5f68f15a51d0e4b434ab4c625f032a497c360a3449ba2cfb20abb79a748990521e46416a64f48717d27799051418fbcd3653d1f4748ecf4a2c9e162445f3cdf681))
(k 7 11 0x11b2ed2720623cc73b1a240a6c408817c8634ec455394794447c15a30b07d4e93b1f268c2e6e485398d91b0fb2322649eb72f86a1c20606275a23448b2061af311e409154b606236877c826c9c9f502f321e1ac90451d48f09b968f281548414db0b3ec25b3b7da9e8181821d3b42a042772d4294f9cc6df2045c9eb64dc8c8191647d2f4dbcc2a7454f50a1032f9cc6c5154d5063ea788badcee1a93)))
(br 100
(k 6 10 0x1569568879aecdb1517646e721773f0bb968ab47e7323688409572d15662ce6061bc4ecdeab7c855ce49793e55cb56691091c34e24b4b30b39cc3427655cb51937be522b5)
(br 98
(br 124
(k 6 10 0x2044389b4986f559e4851214c88506d232859788ca1676d54383d12140c653e53d3b14528a1446ca29b49aa44990a2acf2b5)
(k 7 11 0x585194851143aa4205114151b54a7cb0a2209127d032d8188b27c3ca048d9aaa906d4f89327c37b55534f13e2caa96ac4e422a423d52992ada32308d2046aa447990a944b52f4c82453ebb10f3b1530b47854a428708548a7e3608d4fa4451616a925a4fa15020de4850ea96a956b3))
(br 90
(br 85
(k 6 9 0x1110a5146468ac8490a36f90f996a2223c1cca2ad90a2448e1a1164a93f230cf15909c4ad921436464f828d4d234a88d424855981be7242c6df291)
(k 7 11 0x2166731be47c8854390d79a2c42d1b37842c6c8f43acc8aa463cc7da3e062b72f5048da8456e5e91a461a29e674348f2771b7ca4c3395a388714e8bb86871478b31533f29f2314248be6364bc85cdc9d434859f68f25a3e46d54c6d0e21a91246529c60a435212372325e56c55e69f))
(k 7 11 0x277394293a1533b22b0b4c9bc871224bd3a216369f13b2731b4eaac9094a0952894b21264915584291f231668ac2cf31323e522548f911e794a90d2468f1667cc6d0a46cf34ea7c1f2914a915236f94eaada21e61572d7ca742cc6d90a644f911276b32169dbe50ea912d3684a93ea529e89c8e42246518682ae9e48cdf2d7ca45aabb)))))
(br 132
(br 89
(k 7 11 0x9939d24548e717132588bb16a5dc4486a154a6f039c5d42888851ce161d50d0b539d25769f053316424ed0b9b9024ec42c2d1e4ec9c8a14453b9ec5e3628517177234ee1a4bd1742c549761cca92162e86cedaa872722d4e62950d11e898e652d250aab)
(br 96
(k 6 9 0x27c6294abb18aa910a54824e870529452a150224c771268121557170931e68ba7c4393b5da26ab42869214b12ac9f5a845ced1f49cbb13e2aa154b0d)
(k 7 11 0x2ac86b546a8a186a941533b6a9562ae4212656cecab8688f2ac46d26215570dad86ac9cbb1aa8da7c6ac5c488d64fc354a1566ad0c6aa4e156955d88da4cd554c84a2a828f8589dca0ab6761629b2b6930d91ad4559aa0eebb13e499aaa9908ab24c24d228b1229f45d4ac5)))
(br 137
(br 85
(k 7 11 0x30460c7c60a844edf285091688d1305158f848b24b130452b454225b3b818ad1f2c53050b6916a8a8b5818f92cd0a8d029a75920f244c0471484b15a8592c48560895274215f2b515a4e90ac14d881a467cb2486a067cb04fa77)
(br 79
(k 7 10 0x4844b284688c1296431f094a85f281bec344a124294c0f061f268a14a125aec40a3694a6c3ee7e09140c15a21830d23226e92f910e305364b63649c4b5db450a0b57cc6460a245db45422b4bb15afb26e072f0a2a92d18295a3e4909f32915a1828582c35361dc94b444d8fd2852d688ee810ee2928568c157723)
(br 67
(br 157
(k 7 9 0x25ebb0857c966c51823060630460b450aa516a1a5660eeb57c82d5f2775d8d1434a387525502f98a9050d21d4957ca5e8181b244855d25aa95a9764650143494a32f942b548d8d546d4959842bf5a221442a051b7c92d818ae90b1d4bca346e1ab1)
(k 6 10 0x2cc4093ad121a465497c82465a812750d68a1486889465f268a844d84cb45761295aa25f7031a20a62c547610b23050a28d62d1458d121a85182774d89b0f942b445a9dd7723))
(k 5 7 0x344314b521ab125cec3ba6c2ccf910ad14c94abb))))
(br 142
(br 96
(br 82
(k 6 9 0x50bcc799269f042c6c9d4f84da1503172d25d9699cc343782b95679428559e5264f48f2ad42f923e49d42d1)
(br 77
(k 6 8 0x27cab1624f9a48684ea1d922b53e09da1c55567715a3e58a8a840b1552930f9558fb3e438a3656c353e85)
(k 7 11 0x4f926c553c3a89362cec5890d4988f9d4c54fc9c28556142753153ebb059aac818ba1a24c2046ba7aadf28527a2050d2ac79cdc8ad0cee2842c315a19e6774e8691dc54a4ca11573b8a168a2ef33a8409567708f54a4d8a4fc14e6e22c9eaade7170ee9d86b14c4e95677a188f2ae7af908baaca650d3b1234ee8b1b29ef33bc350a87)))
(br 89
(k 6 10 0x689626d0fd103396288cbf5628510a215620859da2250c2daaa90fd484da3453a42a9444517629925884851762d84b111762a150e11997bec33a2f0b18a4b5a21dd631b4f850b455691)
(k 7 10 0x454ab2943ce4286b54254fd56c7ea5b4f918fd156957c84e8ab4a9334313e9b8ab445da461569d1272ee5a9ca45f21f6772843692ab13446884aaacf23453a9b8ab2428843aa4913f5a2126919084e5a290a44fd5289b14a50d36930d13cbf44d96221e2251428a6d26a92224fcfd5888c8f2814da15f2c5)))
(br 147
(br 82
(k 7 10 0xdf0310d42a22d51024981368137c0c933c89f23ed11ab171261f729514de4fc0d22c525e858d57993e27e1a44521436062750d1f6d58b89b53ca9a8e9dc6450c34465aa86c5df2b5216798a124d3e274818b84093b0511e4ec848b8fb26d3f29818bb08540a6c94cf5f213e919e68b1022153a9b2728bcec23e4a9bc2da24bd1728aa4c8d0322e344f937cee1ac1)
(br 72
(k 7 10 0xfb42cd52c481d6c4d8d59d9f6434d140eb6c920642cd590921a19031ab21808bb15128912b50d55d9b61b2325a214953249e8c93bb557646543162499ad6af91f24a482c0d213e5024bcf986882a4b0316a4be0b0d16af96488296a42c356218a42ca48f9f64793b4710a4b58a8118a42a2e1768f2045da760626cbb86c153ec1)
(k 7 11 0xb11bc2d6062d4c97ca4c2d5929f1325699210af9629031f2932467ca7d6a0ad4153e8560ca42a5210da0a7455494542be58a514f9455924b51541445c9f42ca4908c5215f34560a04404818ba06688a294ca37c8771a5829d04fab456a759248cf95a881a7687064d0cb19d9f25255b97a4c2160a414ad34a7d830d)))
(br 96
(k 6 9 0x2b440c5c3490a45c342ad5a4a50d36885cf453cfb37ab490a6d030309cc5e869b8b494e9e2067a46c8190a814dbe486a069ca2a4150d243034e5152884e9bc8754c8b40e864e51513986a162ed1)
(k 7 12 0x1152069d206910b610d91d0c9610da192d0e851153f502204918687d50ca1a46423cc7ca1a856aaec5da0624c37c0cf234494c0c45e333911f859263ee0721488f945c94c0dfac50a64d8b1067445124887d8d236d74bb50962637c91140d0d2721a55baea072121a444b18bc15161a4a10a61b63219d56850859ea3212cab449bd66b5))))))))
(br 89
(br 139
(k 7 10 0x9b26e4b68e53c96cdcff1b1829691b5094f4dca7cb4b9d24fefb042ce69e22aa19bc2c1373fd0d5627aa1446364f4a126f2d103491234d9567f95895a6e8585c242132d103499593d4b63604d34477a1aac9ba1280c6e8e50c9190149537a1aac408e6202814d88155cacfe53c9bc0c84a8616cd)
(br 67
(br 133
(k 6 10 0x4dc889ea4ddf31b1561eb5747895a4b45257091028d956f5b393d49549145aba36a124b0318a244d12692a1a2cd3064af5a784ae930914288a06cd9b99c495394f4898d891224b52868a4ae1301)
(br 163
(k 7 11 0x345039b9cc8f2227aa06d5206898cd1846d252854091e9b2027a888c245a95b66bd64244c2265a88b341852a89bd5f31b23a66949848c124492a2721525ea3d51381aac368969f31d25a4e5aaf54282c5f31d0d196bd5222072908f96bd56afb0f58d93712591a3c485eb1b968195eb2121337a1866a132d44494a422059b033d5aabb)
(k 6 12 0x4ad431eb1b56c8d91bb39fc4d95b8d8fb3f83360688b549b8fb8e8b5304b126d190cad189a132d5dcbc46c29a053655d675587320a8f2ae8146d0110216a853d61a4b5110caf58dd0d7723)))
(br 59
(br 133
(k 5 9 0x26ea7c2492881081429224e97c275a325a7bd495a4a564672ae6e23655c9440cde9ecd)
(k 7 10 0x7a8e689c6c94a6c405134891312d9a405134dd1c8d81ccc6f57d889d1d09092d1e260e689d1e86cd558959398d925a18808cd92d0d13a3aac89a02304c592c8d367f1494de124dd0912b26e53016694910a48c95ea29309236f503a9aa818991b7ad5e462930909d19268a464af50759ba4acd060c960a334b5564d594c4e8ebb))
(br 51
(k 7 12 0x12b44d5b28695d4c95ab72f109a9cdc7a94a22644deaf91ead140d221d59a206910e6a7b355610a82a52334eb5310a3aaad37471134087a8fb8ed3c16aab309f713488292b5a3bed4a20444d2219542ab6690d25246e1b2324640c525eb67a3aad367f1228488121475669570856694984cdce6143091575092581b349c8d192925abbd69f0b)
(k 5 7 0x4447d9475da171d28f1317688947226754a50aa50948ea7ba3a16cd)))))
(br 77
(br 96
(br 139
(k 6 10 0x1434aca1c348693916a3290b434ae1266c0486957250a5474cd2b8919fc9350e1a2867dc7509334a54091d0614690242c255749)
(br 163
(k 6 9 0x3291390d1489881a4313478f98da1c214a57a8833d51381c1480866c0e3e3e5037d9054843b86550be43dc0e272919a899ea19b013d64244e06ab)
(br 147
(k 6 10 0x25680d4c8702732dada032ba9c149590e8288fc85497992b47c8fbccadc16a68116a5690e2af45123a1d445d8f54beb73982c34a4a027985d927497d85695cbb898a4bce3f29)
(k 7 10 0x8688d21557132521e48555ab4495ea2ae27050919fdea24692bd5138290d292bb19b1f799230b5226ad91d343f95348e3eab227052868f94347e92f3ab9dc4ad564092f0a5408f98dd0cae2c480c8c8112542aac11f234beae3d486c151bb395eb60a49954242d3c48dea46e4a89d9cfe11b7aa94958f3a792b082c964679c36ae48cf3b3a157687))))
(br 93
(k 7 13 0x11b12a42a0489c143d60b6716a428a992a1c4868a948b586875314952150216b0d82c9c405520d28f216262a5ea495454156220a8dbd56a08190c9c87669b4829e64b50d1528f22666a050e1237a9e68291140d15294364e50c94c4c478a12d4a9909b68f151234388f50c47a0489a1a9490d4a4ae43cbe4e1c45adf63d6369508f9185aa865313a3be454854a064e2050a15c5aa1ce2a5)
(br 90
(br 124
(k 6 10 0x1230f2309ea8991397a46871f691847d352949c9c53d2b50d268691b66c5c7d9271de2644513226f58d9013ec818a299543139490124e91a420c2a194c4d1f47)
(br 82
(k 5 9 0x2a4329531108ba14ae1d46d4985741a26a111721ccab116245cfe45c8fd1cae71)
(k 7 11 0x21c94d1c89a5224d1f2709393893a2703a3c8493c34669492a69e7dc5c3360289895203174853244c93d6ca79fc3ba9e932131fa490345c7ac343a90f5b2b65721a414ef1f0733d4ee4262e43486a5282d6e4e932f87128af5236829bcdb2329228efb94a8a8682568f03444a16688728a86c9c47957477a821a0b2310d3fa1d2751e2715)))
(k 7 11 0x3d5224a91522491a2ef94283f8af2308150c54f96683d4d1429fb232869587a9e468a14be4a8a4c9c40e534710a5789c555a089cb52a9158b241a285569620ea82a2e9347d522051b20a8f2c4da10aab1063364a23c7ac6cabad91b10aab89aa51219a48d1742aac49cf5ada2644d1b23e8e45d26a97c88d9021266d47aa54ac5))))
(br 137
(br 163
(br 93
(k 7 11 0xfa4a942530874a5f2335420fb210f93052266ca606284913047c8f9908f691984fb03ec868a485ab277aa3c1926a9ed3a1c4915a8ab415522a5824a440cda3247ab548684c848aa469083db3652f94a8751f266ca4ab508f909d2588612d0ac109d475ea21cab41529a49eda277)
(br 85
(k 5 7 0x892060ce653d59a48b041f512485033444fd4268b358277)
(k 7 10 0x6a90394ad449d3a49e52c1081943275a8612072760a3c5a94940c9bbd47aa0687608b51f27aa06c147843922b11214a5f2b5242928a4c0652c13bdac50a3e305ea3b8568a57ab1452ad454b06420eec16885a982a11216083bc856af57cc6c3f51558852bf492a32a96286d26e4a50f15294244a18c89128a52922a194be56a15a5088e40cd11a281ca5061157abe50347a9481a4582fb)))
(br 145
(k 7 9 0x5095c3460ab1142b5314292415ea5793ab43d58a07d42d5da228482bd4d193aec609165587b2ad0e1824854956a2e4e194429841860af525aa49eb275da3c5a95a2b8c13f8f62748547cb53055616aa1344a49422a4c1479a2811494794968c157677)
(k 7 11 0x3044a63e5d97c6898a3f976214c52d4c12ed1e87112334949ea3459abb7c887142205a2cd609dc5a9828d847b04f604297d625aa1c58c9eb622d1b192ad116419f6b10f52f91e23ed618c969ea838d881a95f6c12b842ac47c94ab514a66b045a87cad442b066efb3f821c5250e85689425f119939153e432b047b43a3d772f)))
(br 125
(br 122
(br 96
(k 6 12 0xbe47e4e8f20414c8f20e8e2369691e38d1c96cde9e29a8f274912964e46c812f9d4a384e91f4f2365f9b9379398c0bf219b89bc864ef3)
(k 7 10 0x454294f925a17c838ca049f9f2d554b144dca9628a923c956a8d18a9270a9629423552a49c7321d1f477c854922c552aeca38a3a3d0e3ce6e3cc85a1d4d3d93742cf304aa9299398a123d0f478a89113790a854a25417caea123d0b12a4b48aa5b3750896a1c9bc449ba849147d1df2b5))
(k 7 11 0x81a42b51628910a4a92d6a962284955abe451cee21490c7c51d6b0347842a3f4516b295083ba8f292058ac10912329488f90a856a0b995e52a1106ad2068f9268f6086aaa414c5f20e52c162a945d88a98ab112a2369523d0ebb7c8a111f24d52c55283bb148f28428e93d251e509275688f285a20aea18ba95831d))
(br 71
(br 155
(br 93
(k 6 9 0xd579b3446de6f51e63cd9a2e6f37a85cdea24f5b5cd9b03a69ec40d9a207477ac5484a4e7a9470bf530eb2766881d1c7ac2d0ec1)
(k 7 11 0x3e522f53345462aad1563d443909335e655a246690b7abe5522568d884a22878588c96de6a952b147ca123cc36c2c24cf74d08785c549589351e364448724616f97a8444937cc6cab2b640e8e3cd267b6687b28e79a231b054c44e24452249d430b52ad47a9165585299a93958ab07abe68e878d8a5424a68bef514d568d248850b44f95354b270d18ea120f2a97aa1e16c1))
(br 149
(k 7 11 0xa53142a48582b045a8ad41582f51565a982cd16a5d8e6608c52d4bb0d2c120a7c9cdea22a60d4d9a771ea8496a2135b608215f35b0868aa4660bd460c255642484ad44f50a4f4617ab06162b2ab25a80c8c7c9824164630616f508560c25768722a528751774d608c54544e58aa50bb349014e4bb4894ac18285ac54f916aa51f2414d241525405222b2a0c154a5150143b061727)
(k 6 10 0x14ac5216c114a236a55a90d60c24484a920d8a28e732945f5a89ec2c20b0b46e4b4f17d82f518255b343068e12252ad448849c850552b061727)))
(br 65
(br 102
(k 6 8 0xa540cac3ba6e43c6c0f57cc6c9f9f30b9b8f914a24df31b95ad48d8871032795875057508a168a966ec1)
(k 7 11 0x11f2164494742df33754bd42c61240dfa49c93c7c1eb1b42c8da174138cdd52a525642d1f23693a56a584885c9c2964f1f0a3a16f94c94742d0e7982a61673a6cddeab518a84893284859e71f2164de3e45c8795c242b4f61e6d18590b8f851c2c49c5e5727528276172715b14152d4c9d4364f1f24e1e653617275290b25685d34f32f8f3237471530b43cddeac1))
(k 7 11 0x955a9053cd82f51293cd82cd109244244b61eaa58a27ef55a8b566c2c3142fad468b05ea10a2058a205a2c166aac2edf2608b53148ba0a43b061246d0528482942215564555ac905f569233e52ab5054be66ec52a6526be18a81a690e82956c17a81f31b4aad47c942bb05d9271b205f2c507eca6a68b91b204ab62b059b2b)))))))))))))
(br 107
(br 121
(br 138
(br 99
(br 88
(k 7 11 0x1267f2221f5969f1314962eaf15ea78a7b2d255754908d97c37023704a91acb958255972715e65c5c65cae1249ca1c5c1c57f2b88843cec99c5c57834a0c871ee76235972f86d5432e4e9791b32d258b927a49170939d9972f8698c0eea39d92f2b31b5788d6593b25428e76a2d24368959697f3182838cc44688d56d252532e233f)
(k 6 9 0x1214444451aa905b25705a4a7627c4297ca78888d465ea8112f9092d3d47aaace213f4313f2b88ad424caf97856cc60ac9))
(br 134
(br 88
(k 7 12 0x4cd2b2932309e9587f2bcc6292369fc9ca93333bcec51a36958579974d09b5fd2667170ee4696a2575f48c10a5ace549afa333b3192b45d2315916b49bdced4b1f0cba6864d3457997559995532c4ba289f13653ceccb2bd6b2f06d2d4a3349512d48d428ab4ed1b578512b265234acb24ee23448cfe999dd973f)
(k 6 8 0x466769fa5f2111a4fa7685949292f52a49da15868109fa56f54f93f27ce213f230f56193f2f0c327e9a97c7e42b515a42d1f45d5e4cd2b4ec5a95a57cbc28cfe42c9))
(br 84
(k 6 10 0x1865a9622ac5aa3e92284b14acac8ba4217e9d2ac38963452d6570b0aaa067e49d3b4953f4ad1e0b547cac92c5c95c7c95895d651d5169292cfd5628e9fcae3711)
(br 79
(k 7 12 0xa498511204a10c250cd43cc844a4f24eadc4d4509293cc86b623e85a46949e692bf081b49469a8a19083ccc56e2748112ea15fb3455a360b6cb46c659fc65d14a395ac4a4a4247d3f157434ae2248495c44e22572926b1b5084acad62b5)
(k 7 10 0x142c914961992ad2be9f8ab8fa16b516a4e88fab4c915ab55582fd4957b3457b250317262648a31fcb711b98b255a5a92f47d1b4cc5ba367f156b5588669625a95eab0cb0b198abd3a4ccb52665aabd570b8ba4295)))))
(br 132
(br 102
(k 6 8 0x2632746c2a5ea46c8f4ac842566317090a7c7aaa66ebf12a44adc4491b23c4ad2aab0578da7e46b5)
(br 90
(k 6 9 0xaf48437cac23e362fc8f2ae56a90a98db1c2c65e31e4e18eb115eab8b890cbc2b53f171373d53e63c9cf74d162558bf0d626a3c26d7eb12ad52444ab32d8e56c55a9c2d9366d2223f9ed3f23)
(br 88
(k 6 9 0x4144c596852a44ba6291a544284895ecb4ac5ca681aeae1ae928512a27d0acb91c340971551a2fcaf36d54ca49d2307d1b69265cae0a2bc4f95e2bece2f9352ac7)
(k 7 10 0x184852fa04a91173d95b95945858f528aaba166e9f08ba4ea72227acdc9544adc1eb213c8aba7d0a3d92712b2b24e5fc850d26e27eb6a944b0c918891ed5e293234ac2a9533751505889270469235b97a4e7b15293a2446d2b4fa5deac7))))
(br 144
(br 133
(k 7 10 0x12a8904aaa512c312e54afc255122544aa25862757ed109e57856a552e23e3464a9d15a5b91f55a5662c909d5b8495429f24aa92555e34556cd12f27b274f90d23cc32ac8f95e2dcab54d6d12b512e4891f12254b0c23d524eafda247c515314f512af0689953abf6688f11e8311e8fa9c93a2e5fa7c5588947aa56aa5)
(br 128
(k 6 11 0x1b48f8af3da4a9d13a49d6e12f1f61a542dc9f2a68a27ca992844adc5593eaf4ab342a63e2dcab1162648faad125718e0af44954cd64895559ec93a3e8da7e7e1ec50a7e46b5)
(br 134
(k 7 12 0x47cf509f8889f49a3e7a9d45fa7454897112a94658625c8ca7499a3ea95fa942249113e5b9e68a24d2a12f4fe968948dea5289f2fd2e1d44ba46f51869554ab453897578a73a93f12f1f2dc9fa4aaf4e8498772bcf3455687d2746d1463ba452ac90e61ce3e14e22dea295974b2892f23e5b9868948ca53397e2fc9f15ba29233f0c344c7c21c9f9fa46f525e8889f8fa9552b5)
(k 7 11 0x1b43a8daa10c3285ea224bf12e4fb1ceaa92941cc91c9c97a288b14e9f5284bb1dea31d2223e46e6f4526e4ba46f554ab42dcaf4c87aafd4248c975487f26e4f902bf2bc4dccb6907f27c815fa854acd2be30cab8f8ab07b93a3d4a49ccd9f91f5749ba3e4fd1f8db3453c9d3e4ad5d13f276388f09a5593f230a2934f55591f2fd868909b9c48947a9552b5))))
(br 150
(br 130
(k 7 11 0x246b5236b110a4e81ee3f3f04aa466b235aa7c579111229e91195c8d6a4c52b46c27e959581ee9e9f8be5fa16932358b1c8f91b1931f558ab5b91b2fc5393e0929727e364ad1b07ba4a572363ac50ad1)
(k 7 10 0xcd13736ad424a9ba7d9a13e6d5ac5c9289289a9f9b50a27c995756ac724649537959238b81c5572b2565f92b56d13372565fc967ea9097928a92dd9a152c314254afc27f2b1ee6e8d93b4958eb142b44247294888888b2ae3f3f5491d48c2a69eaec6d8f01))
(br 141
(br 102
(k 5 8 0x25454845ca99bc442851f9fc053eb5036c055209598c062eaf)
(br 90
(k 7 11 0x101169a0857cfe730d0af86a02889ea2c505444a2c04da285113d64645c1c4912c50b0d52a7c4295e1ec9f7a89da1444abc9fbd61a07b44abe0224e406bb3f88b1c47cf586a2247cf540444c467e13e9dc35113d64616223ea30d13e4fd3747c454aa9)
(k 7 10 0x2461ab11624ed0b5282154a2963f0d41522d115641482a755a262415019fabc8295e26f1110f05a2a444fcbe9d836c35014c55e9d58b1c0f524aaf63c148f9eaa28c75155f0d4891710a578a7912af80b1cd1055cfc978f84fd034557c353ac9068c7d2e44497a3f0d52825e831f09f68bd41c6b6435553d5069bc467e0b1368b144a144bd2e27e7ef5112af15f011379fc458ea9)))
(k 7 11 0xb134427c4ee8b3f61945494f54ad8ea90a5658a957b344ad3e23d5223ca727d8eb505acfd523244a55ecd13ab58b82149d65ac457a2291ad58f01027596b14f8c36884c55ec92b41ed224eac58e2569f0918ca7e91b1d6b0509d6889592b4eac4a91115bb3488ad44e99ad1a6868ac468a4468a7457b36630b))))))
(br 133
(br 104
(br 126
(br 89
(k 6 10 0x1491254ed3c54d3725f1b4c89bcc492d5d3e8505be2e8dcd5254888146cab6694b53d378ea844889ba368511732a753e0ca9d26e8da1532af)
(br 138
(k 6 9 0xb72ac5b8a39dd56af28e1dd562ac9f8d89312657adc57926c99bab425e935f8ab22eaf64a7415f4755a361f424d765f96f610af276b734d4416e618ed266ea1)
(k 7 11 0x2bcbf15f2f4845fc7c4e63e2429303aa466aa113512b214e5571f5b97e0958bce52157a242ed32569564e8559321fd5a26432a4d3abb099272ad47956b79d8ab2fc244992249555ade3e2ac3da644dd3263156771259ba3e5584ab35322556f5309966a7d5f3126a2acaf8b8af15f372724297652d7e9d26e57aae4af9)))
(br 144
(br 141
(k 5 7 0x19aa126266abc44c7c4e89d2449959c942be628fa545491114f3fa85662a444b355ea5)
(k 7 10 0x751315d95e9508cabd52a50a18a857cc52a2a54b6115e505260f6af5285da4c1ee4aaf4c8af64a74548a1445174f83bd5caba7c549768faf82a51e932869e1ec891129513a4ac544899aa557891254298955ba2448891649ec2dd5266a963eab09d92857926ad12664a762a16661a2c932bc57a74911162768fd06224991957aa54b0d))
(br 138
(br 153
(k 7 12 0x17610ea1599fc22c9350afc588ce49abc5095e88adc214a92b5263d4932d2852bd4b0d0b33f8b12955f1b0af528bf4388bcbd269d15eab0775d831c9c526d254c454a64885292218bead16942a9586585195a41d69288cdd6e1dca90afa38a12a4afa7985568f)
(br 63
(br 155
(k 7 13 0x214ad0f2951269d049b0a921625b9a6a2a10851e6ca284851e692294a17a84993e852b424a94a117e9d03b16e834989d7a8b12ecb72fd437fbd92c0fa9325562214af0ca64a4d5a167512ff4916f61509842dc2dd5524a94ad0cab1b7c445b89f5783aaccbf3253a1f4f53354217f3122e24c9f3293a7d588652245790a8114f31a2e668812fd0aa10b7668c3429454b69)
(k 6 7 0xaf8da1b3b4ac296629587b17f694e93b496374707b4e89dc961a45c8bcc4598c312ab1166a5b4cee374f))
(br 54
(k 7 10 0x236a4d3ca691b276a2508b32ddea88cbc5288b205424eafc26ea1295865ba3c15e9d46d0d9784a94b1b0c9126b19d8a78f6af8ba7662276556232f08b52976294a15ba3c52898ac4a5498a57a88b14a8f50afc6496252966334a514b318babe6f69)
(k 7 10 0x277272369d8a523c3da751b98d3c8da1a4ed3a29f1757cbc5b8515787a9d43a99a515483a90af517e5b9f440b35422fd3a0b73aaa49d0ca3e9023dabc1457e855289d0655f93e8510aa517e579f56337))))
(br 141
(k 7 9 0x10a52c6459c347a91757c945793e14ab39d892ace2e2cc57aac598a51672557c5d3a2cc55c7c2cd9245d4aaf0b3648c955bd5233913e444f59189f528f5142296227acbcaf59aa45586f2ac3d5229f5989926636911466ba8ba955ecd)
(k 7 9 0xf514b2524a2bdf33714b0d16e6491229c64abdf22770d2dd4a9105797ea54792311a23451b4a961aa903686d52c950da887c8fc99ad3179ca7419d5e17e57a4c57a7c1d4914fade6e4ccbb14a7cabd3acd)))))
(br 90
(br 89
(br 141
(k 7 11 0x232a13d51133a644352152832e33214c84ece30d505310d22549965c869e6f12a4452110a50c5d4a7f0634689d9ed224850521a2467a90a63175290126e486027b26a4d66e1066232c9597857509cd32af29e4d531b789babca10af48a230daca024d4104ff3d10120abe2e9f)
(k 7 12 0x4cabc90a7c8a8a132e434f12b222508e3494ca2a446432f08893cfd4c8fe2a27ea655e2b450d2511262fd056a862f154f8456baa50af2fe1299117578a7a8b154254288a7ccb370cb8b87127e2a32caf15e65a949f90a741bc9f3883dcec444af32d4b2f90c3465890d5c4ca2a90b2e9e2227b21290d5d3eab))
(br 134
(br 138
(k 6 10 0x2ac579ea9f14f3b99649dea5594a3d53e710539a6761dc9f579972109f5f85fccd273b8951a45f9de762324aa7c8992a775792b1dd96b1)
(k 7 12 0x2443889515a77488914f89158c9c3d4afb88a71be224458629d622a44192a899dcaf30c54aae4218c23d863d5115b95f272222acb78f95f21ada247aa5e2a51e444f54f86f23c7a8f53da7e4e25428a3d1132e43231064451e1c4b1244a94e53e17e2fc89a288b1126fa6c442153eb111e1bc8f4587aa9d3e9193888cbc53c7c9f0838faa642a5))
(br 84
(k 7 12 0x95a42c30de8fadc53c6c90a3c8d957242b746e3e4851eab14e4f8a727e364851b109516227aa651e212889ea8f23e47a255723014cb78faac5dc9a8f90a949793e4443350952542889ea9f9ba362227a9b43d5119badc88a951e2549f13788a3d5715)
(br 79
(k 7 10 0x9b93a47cc49aa2e45ce64c51f0946ca2a372129247dfa41498c064e8d8a11570949c8dcc62e49c57d3d1f45c57a47012fe427b055d25621713a97f375083094288a3c5f9b656514bf908ab46d2b0ad578cd5b50950cde2f151421c48aa851e2748aa7a98c6e2e23c8bc6e42a5)
(k 7 10 0xb72fc2862a9d1098faac8f97e284a5478bf4bc4c8f652c7e8a1131f55c84225fa2ae122bc5595f1b0af8d91f272af55c266215f1b2be57aac5b8fe2acb157cde2a23cfd11e16e8955c244e91e0c28f55c5656404c911eb723e32d1f2be631b22a47caf4488a9135f22a3d9134f112af0f71f3baae4295)))))
(br 102
(br 85
(k 6 10 0xcb45c2462e7c8aba4ccb90d3c509ea2047ea4242a84909113d636915983a8f69165a7c295fa25ca590c7c5484f9f44e932770ee959093112a3bc54a58b88a88ad3e427d22a90a55f2af)
(br 141
(k 6 7 0x98a653e2644ca964213e4acc45092144a962eaf25e1ed5e11aaf6489114f90dc53e324489969f11226efd4f92152abe2eb3)
(br 78
(k 6 11 0x13124a98c5c98be4659615b8b71c4817c8579973107fa88af32e63378bc54324995783d9f4891268fa2ca92cd6e132af23e57ade2622c952dc995d941464599954b21)
(br 64
(k 7 10 0x12124e284cb908cb7ca942431f28b111f2f55493526b091179bc548a84fd14cb2150917222f923e50c854abf0849fa994f8652943292a32d4b539086312b4d14a4acec90a65f22544854acb1fa19c7b8acde2eaf07f50890a855e45c57a2315142579962fcafa9c854a1fc871ea659d49087b5792165c5d3eb3)
(k 7 9 0x2dc9f0a55b8a113e49a555f1710e294b73f97e32d114f895244849098aa862eb309f5b888c5566f90af4a8b74f9525985995e950af8ba843d5115baa62a1324fadc8babc578aeaa31750acdfa2bcb33e49a888add53151924f96615e9f5081d682b7548754cc868a73)))))
(br 100
(br 138
(br 87
(k 6 8 0x770a1274ab3bbe456942829569f12e184b8a051a26e6350acc5090d2625ccca4c5133746865262891dc1dd3ecb4e82853140cdd5b17)
(k 7 11 0x13e4352a13b49a2f214eadc204fe2153e4b8854aacc4ccafa9f213b8cb196774eaac1de8a7a8fda88a2a7cb3042cdd1b3fc5e620b74e91ea49dca4a8a9390ab422e9f5684fcdc8ba756e1b4234619b9fca289645ce6855982153e7355a8425d1a4dd0d23686a54973689709bd7cc6b322e45e362363998e8a9f2be4faad0a24cab1570d3e49f05250d3b9fd6e5585a4eecb4fc5d3ab1))
(br 126
(k 7 10 0x559212ad3e9703f9943f922755087f26e4ba349165848cd49ba731711a2aab55e27c2666e730a2a866b1b0aa13f3745e3a812ac56e6a9142acc2756e1427514248a15660859e89d3bc951757892c5d56f9)
(br 144
(k 7 11 0xc64fa44b712e7cabc4e4a2a048b0f948e8a47e6a9f48aac4896e1428fa455628497a4566750ee3aab41dc9f1f2b71f2af11f3baae8a156970559dd5ef992a7411727a4e9d24e8f5b91f2755a434915984b9bd1f23e89a755695)
(k 7 12 0x12e2bd3e59c343d66a868b7276b10633eabdf3272628b95b48e1a15f457c8af19657a7d178da7425d625582060aad0c6b12ad3e8b84b95e4fac5f209f3fc5d660b12ad2f0d45c1dd62f94e9234ad1713e4a8558ee4f9f455a552f0d057d3d2f868cb2be2eb316e4ed620ee55214f557be52339))))
(br 88
(br 138
(br 101
(k 7 10 0x53ca124c9515604f3688799ace5e85126257374a8235424aacc0fb3739be69e7f21a2543bccc9ba1a6d8babc45cda51c194fb373f95d46c8cc34ab42a7ca783e877a28773fa7e5627d2710f2f868af065b4a7e2e9d)
(br 87
(k 5 6 0x1190ab3bbe43bc34464fa82a7c9b852a050d3d84ceab0d4dd6f17)
(k 7 12 0x14597cac97a662fcdaf926f1704a94e99c351ba7849aa436a7486a56bb9784295337046a950b0d10e4190d3e5269d5f85090ab33e4468c2142bfb4a8a8146c53d26309192350b0d09bc5c3bc356e9d3fceca78b345c284b79b9cc959173b8952cc77a7a741dd1b0d3f84ec153e06d50cdc4dd3346c3424c8ba4e775ba757f49042afe6e2fc9f11aa92ae5613e5fcddf311)))
(br 132
(k 7 11 0x16e732ac5b81964e6d23655a15969f12e438e6558cb08565c8c42cc53e32c658cb91cdc65aad2b2b0652566e558b713e4152acb98c5c10e8ba0a3995685a48652546d0ab46d579aa8a855084dd7e858883fcac4f88b9243fa869e26b1b20b4597a1596b3)
(k 7 10 0x12b82a7d1743419576f90f99b865cac214e62dc9f32be68a13f5b3e49189da96aa56d015460b4586a445b93ea28852947cd150208152d545297e2956e8d86aa4273054f8415973109f65a962e535170659233bd468a25c32d3ea59cc161a1dc50925514eeb70a1a2afdf29d0cb166a556e1a5a62e1972f27c5994b1722e32d6632eb64168b0d488af16652b2c5566252c5d3a2953507759aed531b)))
(br 89
(k 6 9 0x24237d7c4a8df4f2924aa9e1ee6eaf0de4b8489ed5f2f0de1fa909ed5e9921a27d3a2642054b153f66ebf04566ea13f8484fea14e933485521fd22b7)
(br 95
(k 6 10 0x274a910d4e92354d1454a2f092929a8a4d145b93f375484f9521fd4214a7f40cde2e0296668da4a061b151314fbf425cea2862a528a509f3c88f54d149a2a45489f3cc344f89f5ba74bf21)
(br 97
(k 7 11 0x24698a2a8522afd09f9184fa862aa914528a3fa261206e791fe2a17c52543157e840913093f45bdfa3fc552a5151554cac8c94247d5f0ea9f05f27d02a9a283aa7e360a5abc7d57211235484aa2422e4ea548895296421ea5491942a062b0d)
(k 7 12 0x1234549929eab294558ab8a94a2bc992ac3093a934ac8412b2191a2a2428ad3d5610a8125e57a454b0d11e1bc8f25e5f498814643aa84518aaa443505489fa27c55a56422a4255111ee1a9122f090794f8914a8a713e2bd53132551321a688fc84849fa90a54909fa9f9890d3f42ed2a4fc854a22c908c2951113c88bcdd429f08f50a222851990aa62ab7)))))))))
(br 124
(br 102
(k 7 9 0x1174bc2cc32e5e7b52aec4c8895289512144a962eaf117958f606590a059613a529eccb57a7c4a9324e88f5162223c4aa744e9ec4e92abb57827ccb3709125643290993ea028f65adc5792115f338b86497677214688ee9da2eaf0ee2c35f45cd653b2e7eab)
(br 104
(k 7 11 0x4fa84af1769d10a3c855a759217653946b114628d4ac3146ab9d89f13e97accbb26e94adc4fb0c28e7eab5084bcf69f12ab726eab57c544c8a39cd421229f234438f64fa14af0f657ade6e1ec4faccbb4e93f16e6193ea10fa4aabd56fd)
(k 7 11 0x24a9d0ca50d144693f9d84fd873b42830e6e6d2c261274ab5084eadd5e25f0d15e2153f3727eab65c54284afa28a29562dcda2ad3aa11562ad2acb0ab4eabe4204fcdd0ab319650adc28c9f1454fcdd0a2dc9f4eac45ba5e9dabc578afccc4e95142a8e7eab8a828a8597acc5093ab716e97a2e9dabc508fa204a12bd3a27c19677226be9dcfd1742aadfac9)))
(br 126
(br 104
(br 85
(k 7 10 0x2e9127709d044a8e77353b945474cd29628c911ce6a5f50cfca38b329e5a4d43c8eaa751d429f091454973e9154e85dc749f4a89525a90a6a8ab2512af1151427b0f646a256e18489116448554753b1507d4fa5d9209e309ec2547d45c544aa5d871f)
(k 6 10 0x8b846a165eb32ec14221c7b42cbd661124e9ed5ec915f8a94707ba3c6d5e46ca5c5d669f0a1a383dd2c4ab351515ebb23e1178f9ecbb5095e739badc27d5a11c9f5089fa84ad22a4ba7e36c3))
(br 139
(k 6 10 0x4492ab713e57b245bab45b8f64fad45a9194859aa512b4f8856499a1fc3fa7c852bd5ab30598f72d0f64fc856a25a90a25929d0a19fa3e12b1f26a8d1669f5a8b36485bcef3f102a50de4facd9aab)
(br 89
(k 6 9 0x33485abcfc4ad9acb1962b4cd9fadc324b70895699a29d6a4cca742aae7f3b19a9aa3211aa19589f2bc408854269228b499aa855b2f)
(br 79
(k 7 10 0x1331b0c6cb2ac2468a245019badc1131b32d5e3341ed9b3f4556e51d210fa1f5133555b241dcbe19414261a39dcf623655d1e422931529656b5186055c75478ad24c229515508c926e2aede325318f98446cab9f864aae2aa19a8ab26e55d7c286562663655d1e42ad)
(k 6 12 0x9d852cec29676cb9badc9f8cd324b5af83dcee3eab056c7d56c303bb341de8e22682b55591d23c288f644a7e8fac2ab0cd4495b375b96123eab2b5861315056aab1159ba7e97adc2ad155ab0e5695)))))
(br 132
(br 86
(k 7 12 0x50921444a9284be2428ba84f69f10d1123dc5e3e444994faac57d56bb1114595645c8fc34f623cab9892b4362ab729228a890a18acde561435f1531f909234bca0c7e1ac3088a9347223174f95e03dd15434928b110b54cabe5eb3)
(br 102
(k 6 8 0x11726a8b93745d661952b2568f46d6a9f152225322247b2436147adc4de6a132b5256424554725c9f9584fc8c7b16a42ace2eab)
(br 90
(k 7 12 0x1667b2c4c32569f0a4acd2b97857ac62e2a56e46490d1482cad3e731666192120b2b4fc6c2a65e3d8952a56e25695618a49eca74fa3c9a81dd767b2cc1dcafa583bc7d5289908a3a7c919122c62b5f95889054d35131f14e9f112af8baac8a88fd356e47d8647e46113412564fac65e162cb5262f0d)
(k 6 8 0x772bc65a7c32d4997acc2aebe2a49512a979793f2b08565848a5450aa28555c5c15f15468cb32917224772832b4a8a4cbd1728aa4c8c91d050b0d))))
(br 128
(br 68
(k 6 10 0x10d1672d13596b248da5aa9055aa67e30c1573f516771b86a2eb513b5b93e4a62ecd0c33693a12ab70ea4aa7d9a1333f16e55c7caf30d6b21)
(k 7 12 0x4b490b24cd090c8d3eb52464baa42dc2753eaf909622dc5b9569f16e55c5d9a45cc31273d98695121a39218b91b22e7b98a469f5a9948d84ee7e48c34b3166a9a2855acc8d956a996859cb42ad3b216483dc84b324259adc266b39f87523e9590aac94957176688da7c52e42486764862e7b0658f69d8b855b0c8da7e433125a30c9f90c8c46d1a3d93f5591b4facd6a77))
(br 138
(k 7 11 0x30c30cab988e2b5262c912e5b9562ad6a3fac46589d102ad648611c56a28e3ec6cab097dbc7f65cad629f02ae7e97ad4e23250227c5bd967f0ee28d1b9d8b72ae5b3f28a4e8cb36cbd62b30b730d462949f23e28e76c38d848d2e5192f46c91d0c7d4fa14524af4f8c328e97a469f42ab44ecc34295ea5a281dd473f0792d9471f2bd56d1)
(br 150
(k 7 13 0x1565b9869127c27d9655c5c8d9564fcb7c5d3a2ed22b312946cab45d2b0ab58a140fa6d2262e9d4f84ad3ab122e95a452a23655ac43ba4566c91233b91216e55cfc23ebe91a7e560f658a5453498cfd4b44aae2e27497a2e732ad66b509f58a522cc9f08958b0e365585d9672913e61c6c8f87d57aad22d1)
(k 7 11 0x3bd361ac32cc3b93eb113e8ba1a59b2430d0a88822c9a3bade3e57b4465a8a6485b93f0d45d629d12b4f9118b9662931150569089888e227d2258d14244b3568ef5186ad42cd6215f0d27e9f2cd9227cab2224fc9f8fb0da227e97c3497acd3a08f245873f2949525e3692b52a7c2bd11a39415451197acd6b1b)))))))))
(br 139
(br 125
(br 87
(br 99
(br 152
(k 7 11 0x5bce44892b211325bc544889dc563a5b88512a2fa741ec5f4ec553ed11e629c9f254d19c84ace52220cd11e6bf1e6954e8275a28309d6892a9f0953f94ef38aac493892a0a9d216722069111a4ec964229c851364194e9d8ab246597e0be9b4f96e122892cc9b202ad2fcf6b5)
(k 7 12 0x2c414e81415633913718a819535596a420cb3dac6729122a485155bab40cef93fa3e4851553b243d8de2f85a9a2589925f2b88087b3e522b13584551a7cb24398c94e48937ac54f27192214c57c8b713a56b244a961254ca2757eb11325495a07d194f73709932d2443b2d3a087551532d4ab462b1d))
(br 78
(br 102
(k 5 8 0xa112b21242d12722066229642689644a92701121928cb4092af31157c851c5502c9)
(br 100
(k 7 10 0x204d116a829052d6626d20a4e6aa929211b48134492a7e9a13e409a33924b2198a244c56a1373992be4a19213e48134676292a126f210a5a9f6d9c85328ccba4b463a1b41dc8365a7c28d4e2fa042b8539094627c8765b466315)
(k 7 13 0x3cc8a92635a5496a72489fa21c489fa7b9f8244f67720a6d1e6959889f528474a52d883519fa9f8ab2c659e680afc24254c54955bab4989224563a21496a63154f88ec842c8cb39529495f8a514a9122a4554b1d24e554909471598890a942fc563a9f65b444994a0f6b325522486022cd5a1622552280a1c56adc56a7e260b780be449a549f938b11664aa444c89558c042cd325bab41656656a7e62b5)))
(br 141
(br 102
(k 6 10 0x2544d9a26595ca73cc90902688509aca70f6d18e9e6a513659859a254ec91377c8895489b4081f3212067267262f31397cc052a475a293)
(k 7 10 0x21c9f48829d2339529f2c51f2102a31b62ac914e9494a2aab18a89527e02255017cad4314d152896a72911927f29d664b468cdc48a6ea79a3397c8872549f142c926a9b8a7a8e72d18ac748a853a1d220853fa94cb68892a4485081344a3428a736c559214e4aa1c9f13e4aa4c4f89558994404c9538ad15a44a5526492023b89b4f8412243da44995995d6b31))
(br 148
(k 7 11 0xa529c909fa8aadc4282dd2a919688ea54a5908ad27d310aa94349254db1d8ab445192220444d3e91968a507cc754a7923a24c9f2364e91908a57eb141668d09f4fcb348b16427e8a327c10a9f51cc42051a5688550c762ac903d9ce421669f9687b2026d1269512652a7c80be64e16f1125e25e93328ae2b49f326a32715a64826cbe574fc5662b5)
(br 155
(br 64
(k 6 9 0x123391226889162cb452868a14ad1a26d64c544fd15648a54fc296baf962c8490901324b3295159d8a54563afd098a24d1528cb1dc7eb463a80992cd)
(br 50
(k 7 9 0x1327b12280893649b46496a224972958a454a556a7c9689f8a88945458cc56a23a80adc33a02936695a950b53f6162169f0a1529ecfe244cd13eb51424c922c9242ad2bacc9684bcd4c50cd8ea9642555393351d7e8ad334588da3264227c95294ff3112a24e4214349585397ec762ad1)
(k 6 9 0x474528a565b444964222442acdfa3f4851b4d12b62ac914a7e84ac84a114a4ab463a808a164b345084cace7a1928727cee32466c0443864b2cda082875992b314487b2cd5ab5)))
(k 6 10 0x18afd52ce490ab40a752ce58a65a44c925a9085b484c98acc46287cb16422cc25d8aa57e8bf3262b1d0862b8d649835a949314a49a5452b2e3a1324ac5521798a4c5592cd))))))
(br 102
(br 95
(k 6 12 0x264b74b42152596d5c3ce2a3ce4a1968d24d4b212424988a91f90a6c90a5d4a81169509150a52f92d3899653cc5112c91522a265f35128f113a851943157995728c989f2b52844953a50c0e02d5)
(br 91
(k 7 14 0x1fc3fa5c8f844696b33fa9444893d7c3064a8ac7cee0e22c88fa9f1d79993312070123a225e622593212620df2d7ca452a29e6f121349fd6617d1f65a7453cee53996113312465a1fca732c898a91f1fe06d5)
(k 6 9 0x32c60cbd273d0894391d27264a249b978c90ea5281b6068964b04df1b1929d232474c9978713241b662893792d3f919454488894f51a63044a44c9979014c488cf5192624e602899fa1d6ad5)))
(br 82
(br 95
(k 7 11 0x13113136c543c853b04e627d524bc8429c68a4e720da5ac545b99679c8662182fd12665c863a4c53b0658ed2421582a7262204d18eb2ec29d0e26095a3ccad1461c56a9f8a8a332c60bf45387f1cc9713e93a4997218e8c113ecb14d4f5495391d2b49f49c841429329d3eb593ca427e4e16ab111d42a067213940c742d543270589b4b54f88540cc62ad5)
(br 79
(br 147
(k 6 10 0x25290b04242a79ead40c14d8a71365751d42b594850ad5ab4918a14253a45820ae9b252a75aa43031aa6286aa14911479ca75620c6345271b2ba24d4690ca582cb)
(br 137
(k 5 9 0x4c416b5d60ca45266efd0a70b5b2a22819fc5a9126895b1f9b87f1cd0325e5321)
(k 7 10 0xcb196c10a788ad44e92214e911362b49b5396d8226d6b030da28c6d1a285598d5274795b8a726c65a8d820ca38a6d6b150a9839ab66f1f13653c0ca7b2d8226d6b2109b2858212ec165832d22c523250ac44692665942284cb8db05fa1aa35542b72924de3e50b0413a6558982688b13069ecb8a9493144dd3d0e64bd2582a110e14293a7b2e431d)))
(k 7 11 0x127475193f522b124e46c658da2b4cb3ca32819091b206817eb1490838a74d59d915484459f3392424f606919887cb54355167c97e4eb513b49df21cd164088b11f79a05360ce378fe8156b0425cbe20c56a2c909fa978f84bc848e8b19dc542b6624bcb19dc0cfe474fd0b589c0c8ec5465c9e5240c81acc2fb2d3a4a53b0a732d225496b27050c76c2958a132e9e56c55aab7)))
(br 137
(br 91
(k 7 9 0x1a2fd2d425dfa609f416a7f9087f25e5a47c5696a7f81a443e56a0b53fc84a696a60cb5232920258903648fd4852d24296cdcc13e830c8460cb42b4b53fc0c53c9d229d16a13148ad64e0da98a465ad5)
(br 79
(k 7 13 0x22298ad45a8fa2d5228ebf46895a60891628772b4655ac84122cb5886522442952d11a291628a79a2c560898922655acb4628c92b448b164218b2d484928ea4292129e8eaab2d40d8a9160893cc498a1c40cfe691669104d9ecc18f84bd4f599832d484fe25b2f539cd6b290ad25a7eb2cfa1664aac40b6b329e5a49d9614f2581b046092a59ad5229d09b2856a2d60616b3116a62a465ad5)
(k 5 8 0xc9304b516248592891fa90ab44858a485932904bd0eb5305929d16a47462a465ad5)))
(br 142
(br 72
(k 7 10 0x1393249725a8dbe4438c93facc8d9920ea7320526c12729d81fd662c52b4f968589bd964c4c18fb1c968d14b9f22165f1fa969fd664e44abe4b324ac14e84acb44ac7ccb6392d6aadc6a9211a31b5988560a3e18b2116660c6c46c9d31d83276582fac49709558be44a84ea6a656885762accb0aaa53c5362b065a9f)
(br 77
(k 7 9 0x3142059220526c10a11fa855988510b1b15a9285b1fd0a7310a62a05829f04bb164211a42b0652455251f28a98268a4d3a2d20b69d98cb44093258943156aafc599522148ac7cf6314c92b47caa462a4a1e52542b053ec7)
(k 7 13 0x314d163aa48a83e49d65ce44b9f32d3f41466553d97154f83ec54c526253cd18aa542165a7ca2acb63ac49889d7c8a11626893a6a868a54cb63d3e2ab70fe63a7290836a7c588d5215427f31e2a1fc971432931ca7c6dfa31d52b30d14b9f232e2a9487e8cb9689db2e2ab1638589424ecb42bea798d6250c55aabf)))
(br 147
(br 72
(br 79
(k 7 10 0x2d492b044a58a4a8c5304b58082fad4ae23646d42b53152627ab5314629b4555254d838c6cc79eb04306364e98e8953c0c5b9825a98a304c59292a16b3118a6d1628924a0eb29aa8c51c67ac153cb40f653b556e0c7448f73909d368f72d5887527a8518f2523663b1582cb)
(k 7 10 0x1826f1922073f58881102b1608b57cc6c1f25f5a98a16aaacbcc960ca45687ccf44b67b3f2f8ded5182979f2254a72622d4959497d3a14f1dca7969bc8594e5f6aadc42a060f665ac4b7b785a9aacb5385894f2d0ad5194e8540cdec7))
(k 7 11 0x129354628799b5820d29d1f2d55acbc9087cc0c589f260cb496cc4609210aea1304d224c5798ca47ca62d55aa7c519010a739a7d6a27c539b4a313eb56aafc2d4809ed7e454f93047b053cc56a5486960cb43dc0d3ec7))
(k 7 12 0x6a926b512645502c116645492a2b2922a928a74950b1b608498a724d113985f1c4af1514e328af1b2361c65ad55aa7c524a74a58227c58d3f035a880ac53a274b5253156aafc5f8c90fe1fd9280d3cbf5a85a95a7f15b1f2fcf6304ad25a81a3622d8229df223640e86a72f87f3dad53ec7)))))))
(br 121
(br 132
(br 95
(br 106
(k 6 9 0x57a64b126ea5132589dc2c45794e9965b1c9f10e4d94f06198b2d5e6695a26c3d936975894940caf0d61b54e99b2d4a81)
(k 7 12 0x304ad2d4b1216a514a9090b5aa7c6095a215625489f2a54a15a9f2a56a7304fb0450b366a335334290b4844b90b43ccc5254281a227f52a04448af3d92e429498a8815289595552667152942354a855882854a7b142285272b1429b6095716250aa56a14a8510a52b04b565c34444305155aa4e561264cad596c7))
(br 101
(k 7 12 0x2941eb565e6d0a52fa4436922c51625584da054ac104dcbe1a558896aad4a7adc17c48a9d8a122ab6082fa44a72656a2d45f58b1c4c4ab2958a1191036952a149ba1a6a92d21d8e6d2624646552a456212e409d407553b1d22c504d48a1429d022846586a95829f19a29d4a1034f048cc69f0b4cd5611597a66b1868952d4c56389114358c549704e54353a0632a5052a454e1234f8596799cc5aaaf)
(br 83
(k 7 12 0xd502854ac12d61a639aa8b2422ae57ad61a6aa6c3c94a16a794faac5a9822d54a112b72c4d5314a5a46b53042d54288a06a53f8c531cb52166d2246296a2d487aab0485890ab4399033d8191b88a953f3714a8595624caf2ad8e354ab31c42daa6d1aa6387955c8c354da35522a5628ab42c8d9564d52d4dc8c58c54a55a84fc0c4f4a25aa4c4fa844dce65a5030b14a399029b0ea52aad834f)
(k 7 10 0x4c512c50c549b044362a27c7f60adc21d823056a5b85b44493638a92c481ab4638e6b71034454a2d4294b550b04e6314c12d50b43a7e6e830d52ac559ab23628368bf23088ab68695c54a55a843686a79fc2d4a186a4d822ad0d18a2f88166b545aa6212ab5a6d3d5e9b))))
(br 102
(br 95
(k 7 9 0x80a4aa912e52b448592116d969f2425262a1971f2430b4f8a4c55214454a8113e98a0211a47d3e9b32e07292622234b32e422945a64a296630b0b54c94a4fb2e0737057b2e4227e4fa860229465abc9f1214090136a6e06d5)
(k 7 11 0x42cd1156405824dc47e169d0be4569eab0c155b456e454972430b579dc55862c0582485114056a4a5210813f96a90c5494a4236cc42fa4a0f3158fc4498a521fdaa23731a7a3f0157a6c2068ab04914855614a731325292a2453f2914f4a8a568aac4592a0fa3b9132753d3e9d5b8991b4454892d8da454d52848990a7c47e421130b98a54223694b4b636a662949ea62d590a055ecb))
(br 142
(k 7 12 0x14aa762857b55965fce417ed565c84274d55f9971526e8f84e636932845a5433747d4e2757e34440afc204ab4691550a7d96c11830d0bf02752ea15f89d28596d5908aaa7465b1c4d93753c6c3ac858301)
(br 147
(br 101
(k 7 13 0x274216c548a04d513a949ab2f14a5a93ab70a72fb1c5898212d988dac513a2232d46465639aab126a62b052242c60ca4589829d3554a9f24220292cfc92cc4a52671524a8ab244aad53a204c52d652224a73142d6028aac58e4952129e455213bc2c244ee4b83b9369d98c05aaaf)
(k 6 8 0x31c52a7c54922485016092b1951b15d6a2034f57a6c26d3e5791b122c715e27536136b59184fa6d8301103488913060228cb58ac2e9ea7))
(br 87
(k 6 10 0xc990c2c11b15648356421b62ac985a9c40e5a2424885f40c0d929b0b1355364549d35616bf18e4e9039689d10a254a73693ac78a840cb58a1b462a05921224ec052d455aacb)
(k 7 10 0x10abf16e2744f25c855fc7c559aa2dce68ab2c6597f1118a5b90b2acc525e5a63ea7b054e0d160a9cb765881182b4cdc14ec1409214eb2d7f030c9304d590a2222a1fd3a4949548b24c50d129642294b136b060640c40d2214e9196b142ac8f96e06c14f84ea2b110c194868a94b14ec0d7e9b))))))
(br 129
(br 87
(br 101
(br 100
(k 6 10 0x27e13e3baac8d9abf4588814696a36840a35232d24a6291a6a9f3211254886ada64216e895ac9c4553a18b214549d3685593b2525a85102c54889d14742d568923622491558570d46d4e9056b31)
(br 128
(k 6 10 0xca84a44fd085b4b1c5593acd1622632146b144e9229a93f93859a859a4d612d511b4a4d59399a4d4da212995983bca5397c844936ab55662b5)
(br 72
(k 7 10 0x11f32b144447754652314a514ad5908a1a7b214b64e16b2116a62cb663471255898a3e56a204ab06b2091268cdd4a1626ab1498ad4226a69ea961218e6acf463cc4295624e98e6ac964f3924e166529f35f13144eba7cc456a51d0b212a56286b4a51106b96c4c858a535c25ab55)
(k 7 11 0x4c58e7eb14d11fab118e2956a09d688895aa945a98e4eac662254b50a15a9ab5584a0c2964214b2193890a661231cfd25b211fa8162898c254708520a9d9886d84b1cfd589112631b35498a228112940bf41363b8ca810c529515468ca890ae224cea1a3c859a9f))))
(br 137
(k 7 15 0x1627c9aa630fe5a922809f296a428894718a91404ad9d8d126290ab53a13ec513ecd0ee56ad652244cd1012aa913bad448b144fa02b31294456a5361253642ad6a9ec9d86299a5aca4b49f21dd27a6b54f69b142325126887b19cd619a5ac043e5fa5ab24ee2444891298d0d36ab)
(br 95
(k 5 8 0xd12942d53a63ac420612d516a529096ad549d89b9ab2f85ab46387f1adab01)
(br 89
(k 7 11 0x2869b12931cd5a19494969e404405ab09a59ec9886493f4fb594327a98a0d251672136faa9099c909a3cdc4de1298c04f71b24a29c4acc5258d9aa27b01192b4864ce522236415acc427cfe29522244a15ac266f0b125404f62944c91ac921c9ea4a809ee364044dc95aa0f71b31caab56860ad13d494f6918da94d514e6390ec9a78354a5324d125a1c689556a86896a91242ad529ee6f3b)
(br 143
(k 6 8 0x24a7b16a359365baac314b748a425ac2c6a9562ad2f1ed6a638c711556b54ab5bc244c53629c2062a98a6d92252894c602cd)
(br 83
(k 7 10 0x192cd13a192c74984559353155949314558e93a1a6c4bd3a2722d55a1068d64cbe6f0b2422c58e21c930a53192737418f92c4555263445352b14449377c94ab54885298c93568cd126c5162b58093b50c4967e0f24893b257c8639028d3362b4f19a344c792891628c78a8ad5acc5931b)
(br 77
(k 7 10 0x97d24950ab629aa588498d53db1d2224298b3454b1d3e354454f949c6d9325125a589cbe4aacc63701109558ab31d294984997c49a0d2519b013d8cd0f2b520292b246496a68c16620f6ad276508ad2fad449b34418fd31d213464a1fc932fb262b43)
(k 7 11 0x2944893a1b62a5ac2c294f6294a394a7b14a938d8d5314b585c242dc42d6e484fd2d526ad8a9314853d126d17c8baa4c2d53145616b7448314b56a8c52d4fd345634718a5ac2c56a4cf64c55518b3d18aad22a90b454b3b))))))))
(br 95
(br 102
(k 6 9 0x8f89d53a2c909251822ba9e526aa6c304810b7319bc2c909372758250a62408a130531206aacb04dca5372524eb2d3e13eb52a49b87faaa756e27c59a7465a85ab01)
(br 132
(k 6 9 0x40ab49f09f4056227d6a8713e27d6224c9f22ab7568b724c9f5a9cc5aaaa5690b1024bb2d3ea50a75690127d36132b565b1c4c94a1371f4f885a5c3ca955a27c972729da6e02d5)
(k 7 10 0xb1354589aa65c049f28650e5263a4c608935a9622c49498e65ad602214b10aad5e520f28563b0463ad53f31081356720a73cc855a48490c9427d97293564e2045b9973713a25e5b32d821f32f2dccb5ad549482d96b37858368b69d65a7c85ab662a5)))
(br 79
(br 137
(br 85
(k 7 10 0x53be45a93a4890ab3136214eec118262a24628c54b9f2122cd598b31dcad162628ae9b09b42922a76099c286ea25290dd51f608b32b4446969b5a89b629ec2429d648fd275620852da9d4760842b053613b2116262bf4fa2cc3b92542902c16691f24a6a9048fa6522cb)
(br 101
(k 6 9 0x2ab2d18b210a55898a7b1fa88a5a294c5306426518a2cd9a26ccd2444da958329122669574856655505242cd244a560898c143bcb5629d13a6694a575474890958844b3566d5)
(k 7 10 0x608ca1aa2054f6b4487d0d5909fa4a582a556a2c2b462a043e99a52996963344495a3bb04568eeb5948b52b496a96b34e8a7866ca68f6b0cd5985ab34913bd2daa7b18a2cd9a50c184f74b6087b286978f6655a85aa94f92cc21491628755a9edaa9b)))
(br 102
(br 101
(k 7 11 0x2ac4e84c4ee2452144a7427e774f52244b564eb71424e93d0ef314888d956912769eb311b9e93d84a6226277226ee14e2b9dc28465ac93784cf498a864c5099ba250e2364ea9e4e4a4651312ba044890aab4d88d18a9110ea50a59b9948111a42922ab12290a769ec1)
(br 89
(k 7 10 0x2ad1b0f64d901495567f0c1284489433d55a9c13a42aad0b9883daac98c2cca42d1246d099ecdc2741fd2140b54f62853651c39a46a78d833d1c269fc2e8a1244cea755890c6d3149445525b8aa298cde174f)
(k 7 11 0x46b1582ab014ce73785853127430922458a2aa5c555929b4c560d3e362865f4f4284912f899245f34f1222450ac155a9c0cab529e5224ca78d9aa1ecc11fca7558c10a76096b1b202d52628a9f2314f629d82aba784c56a494a760ca4d50be10a6760aae3e9b)))
(br 132
(br 101
(k 6 8 0x29455966528c70cab348b142950a46cd53698e14a654b522b101026daa9d43287563b152226ca1a7b1b0ca9ecdd4ac1)
(br 89
(k 6 9 0x1ed371b3545398a244715a8b50c50d2b5aacc4388ab53cf6366ad3c85821ceac10ea42d8a910f62463685ad6aa07f3dc6c5ac2d4b37)
(k 7 12 0x6296b0b286ab07ba58b53043055aa58d8b58583dd2d0b8fa0c0c1569cd160e737858871cd4312630424a94b6105294dac114ac529d3e360b52f91260d0d56a7131559aa1023294b1b2aca16093d1942faacd55a8b50b58083f8f6c52b4b598d54449e58e22a529566aad45589326aa18db042f8ad304b5b4927454c1aab1e8616ad516ac70f66a98e792963e9b)))
(br 147
(k 7 12 0x252a542c0eb050db256098a0a6c12d54a24c16d6aa5a1c6c24e3616a608a629cbec73542458a2b47caa58e09ec14daa7404368ca63c9582273011f3315ac6e9e9b096a04c7488a1a7ad52956e4149d1253299214f2596a4562484c72aa31c9d9288131d8a9106d9e8859b49d92a5290a9582cb)
(k 7 12 0x42c448c156cdc4de160f253cad2db04b58da9c4de162d636b3081489622533d6094f4eb2c0ca91648851558da5291628570a5538ca2bc6cab60890b144291ac12b58e50c50cbec71f31b5a8c74bc10ac12b4b563d3c55d0c0c56096b551e46096aa5a7c6c40842b058e3148555b2cb62d6229b)))))
(br 99
(br 132
(k 7 12 0x5b9267f286a78b156858848ac4c649d3e3607d16a9158d3d56a716b9787b2ac872469eb325e1265587b5683a9ed6a6a9fc409123d8ad4687b2ad016a97e9e9b18a60880a642f8d69126d6a40491588b153b2c16273538910f2ad2f901245962d44f5393a9e5371f)
(k 6 11 0x32493162649b49937d3ccb0a7a1a9e4bc2ac7cad4ad1f2c915656b44fe2d47c8f6234b665aacbf4f2a64683db04d10cec9558ab2fc7e629b))
(br 91
(br 137
(k 7 10 0x4bc65c7c2b4f67f0529ec90b2e3e15a7b3f9943d9f222ccb97ca43f92f0b1569fd1f459012b4f60c9246c31f65a7417c92be54e077569a28d3e4fe32c771962b4be2b4ee8d8faac245564d67e14aab14a489ee3e20c2aceea1112b3212294b390ab4fed5)
(br 102
(k 6 10 0x4067a68c2e6e4fd1f0c945a253a2167cb247ccf44693148b4556a70912f8de3249113a6aa24feb31a29388fd1c8faab3149d2229c892448fa7602cb)
(k 7 13 0xbecb09d355662b49e9a2569627f9b8346167f0d12b66e4e848b44ad55a9c2ad224eacc589a2cb0734895a42d0665c7e621aacb93a942254a1dc85a9ccb5a8a52d45a94b1f1667f5681225f5a8234953c97d5a52c7d5614a7f0feb314acb25a5355a65c7dab09)))
(br 85
(br 102
(k 6 11 0xb3344c11557c8b39e9361d53d235a291013f469c662b52f848ad5f22853d5983b914c51d448a1583010917c833be536125212d50b12a5abe4eec9)
(k 7 12 0x3e46099c4f58268a4448582ad08d16af911a2d5f27909d2d8fe23522d1a78671a2cb8f82db04575213e48260867305a2912b54b311925a92511b211831f1827e9233fa18fd244c13387e8c5909315ac044c5f2c911a9165c4c58852b143fad42b491aba362958a8d20256922b1a789b29452b0498a86b532e3f09))
(br 78
(k 5 7 0x235a20d148d55821829b5aa942d50e2d4ae24a91136b5939272345a91b2f3e6262a67c9dd9ac9)
(br 64
(k 7 12 0xfe9ca9452a44404294de9158b2c96848ab60a53caac2456a6d26196589f285cf448b449b0dead52b0417c6f44d22244c13f5211229092198a4d3615a42e9f0510b2bb2948b049b8aea451b2127afd52b146087d7e9213f4c14d83a9347d554952630522617c6f93b1522c9)
(br 141
(k 7 11 0xc9379962d4488b593cf415e726086f48b44ad528554b537a4439b259b3f0916581be76438c965d566233456c24296ab3b9bcbc8486d4889112acd648489b54a334c94c830512cd0b584ac45a98256a949931880ac466b250e24e49d0136b044882fc9e0256ad41f29ca5ab5938c166b25263e4b13143686d5a98a58c24628c53060211a411b592cd2420f2c52d6723152256a94934f)
(k 6 9 0x127430b1295825a8a5264932d55a216cd64cbc64b2c65897b04498aeb54d8cb9385aa94c915e2632c5293252c9b2ba45011124db259b29))))))))))
(br 87
(br 101
(br 155
(k 7 13 0x3463a428a52c4851aa589a2598d152c7523390c920c891de62b50a14c4d18eb34336aa64a72284b13463afd10a6698a284a527c914c6aa142b315d5890248a963a102a52c4528651ddaa62a44244b14aad6730916a27cd532464ad66227cc92c25fc754220d1d08d3bb247ea7d6212a5293b311926d23b3319a8ebf5a315)
(br 143
(k 6 9 0x23b3f12a688b0a95033919a3253a3346694ad10a5bdc645ee635f558234c998d7c956ac849892a335024e519255ab09)
(br 167
(br 106
(k 6 8 0x952c490946812724e6128a865264a190c7466a12908b513250c85f30109d9c96a2647c86159a34afa5e428ab2417e0218497908a54c6124a9214e5f291)
(br 141
(k 7 12 0x27f21102334b5449f33908234410ad151c5448be673250c54b89127c66922d1528910dec927d673d14a2951a404f2315925a91522ad122ac92d45a9a28ea96d22941924fac62a8499a6d10944a8c27495314a59ca12910ee13a24a1cab44ad6ab31)
(k 6 11 0x9cc2484c9c14b1962c84586421a258a7cc98a880ce45a64a8296a20a772dcc464c54688c927e635393a744e9926296a6685952ac24d53918a5a94b318482db45614962aab)))
(br 137
(k 5 8 0x1334949fcd49f8c9b09610be3bd74cd6ac849d899245ab0924a262776a83bad61b27)
(k 7 11 0x2428acec7ea2b1d27280a7b0922b274c48099214a64b453a262c92770109198b446490268cf636245196aa9c808b34563a4cd394f6122028910948532b3242f921b159d9159389d16a9927cc91225aa663d10234482ac4c92d53a6ac9c33666489395aa12574cd90866a045aa74d593d7e62770d14e8a54561a4244c5031d2621b52e7cc05aabf)))))
(br 137
(k 7 10 0x16b3149498b545483b95b495ac34929351a25f13f9a9dd562cc6696f3f27f1d9bbf49a82c4e6b5a68c50b3254ad39ad662089a6cd531558b32024895d56cc5ab0906128c2559a629925f16a649dd560cd4a99464c644059a5a8f9649dc2a4f652ab44fcee326322a55a194a12b4c9a7acdab21)
(br 143
(k 7 9 0x2946296b313345a94a9d16a6499a31495988c9334d6ab1522467e4b8a9528972959a314bf33466a5662d513f4e4ee418c92942de6f3f8e8ab4dd9afd16a628952a54a3350210144a62950b74a9ad56103390b74ad34256722b495aecc5ab09)
(br 155
(br 132
(k 6 9 0x15240cbc6696b1b1424c58a2a42952ad55ba0c4bc42aaa8a9aa0da54d854a7b40afc1555092280ad5322aa8ea84912054a4e480ad5aab3)
(br 126
(k 6 8 0x11b29a7ca0c80acc6895a5255164c544e5a22ce02cd0a54555a4fc58c54ee5f86493301244b4a8566524b313fa483da74959cc55a31d)
(k 7 12 0x2a49c952a723a14a98a4672c508518a21592919c952b32027c89caba9a90ab310a41966575124e4b12ca853bbe662b51f216a7734662404c927c80ad566cd0d14197e6689f262c91662c4ee5fc74da2c4d113968b34344c9336722fcf2334d12b4c331162204a16684ea9d920b798a0c98b25a3693f86696f31998b315aa10a541ac4cd04ed324159cc56b15)))
(br 95
(k 7 10 0x121121a4852c85067b11556a8c2c50620e4a80a5e28cad4069e9d0d14e952519015a852b44b108152ab62b0d040942ad4942c54a8315a5896a4c943013d93142445502ad9787b28c59851c552140ab426490a84f651c069ed5)
(br 89
(k 6 9 0x1311fb3948498a4a9d1930d051a04a1648814c6120ca50c74ad1325252546b2642d51394867a988509a31d2442051a2628d224dec95384c89152cc52a4742748568a7c62a44488d142b2448aa64b1b)
(k 7 13 0xad0d69119d574bca32d4cd32441525455929d0f9498d152898a4c988a53c9ad0228449b451d4059a4c4b129480be56a1cc6b24c631124893ad126225d8a8aa05931b048c6e7228e2a4556b0d101669925a90e518ad324914e4294f9aba5e16b31454f98ddcc284c96696a3b31864da4408833119a5a92224592f92d25095a5a88164c544899a5aa94d6d5)))))))
(br 95
(br 102
(k 7 10 0x13b47e42b72768fa8c4b875499274853ecb1318aa4280901485968116e4f8409d49f499423449f658a129465a7c4f94a8184860a7c60a94369a2a17ecdc659422429d294a732cb2205213a88928c8f9969d0b390a8602d5)
(br 82
(br 106
(k 5 8 0x48490b2ca114242acc8a809f3b41c7c8eb2e4228c51c7c851464bb2e1281)
(k 7 10 0x1969887f1f2b59dc543f92e2d4974fc2447ca19088551882b05216593b23aa123e27d0a508c12149765c266e811214ed27348a34753b49d0a49d3924e9f22a93b45260b18ea4e9f051d55698a89f93b45969d068d55064f8cb28e561fca35685a9473b021506b5588b55088528451a4d834909f608c1272b4a74aca728568b2e4f0d))
(k 6 8 0x50842c55626522a688a16089734450b05969d0a49976960c3432c65c553232d3a2151550b542c44fad50e1828740853a64b12b44b859ceccb4ca1dab09)))
(br 79
(br 101
(br 102
(k 7 12 0x122b3212c113153d3759a0492a6260a2a47e429d098a6e9ea1c6892240891294ca2629134481469434f599312732505343cdd831b102988599828aa7e40c748acc49bc250e49531183094548dc869e4d50948626ab)
(br 82
(k 7 10 0x46d27454852428aa4e9d0da20522c50658a9fa13d84a72814350a0cb3949d224e443c54196d3274eac48aa3626e878e92b10540cf495a6e658488294e810ca9da7937425218984960a32a749ec6c9cc364ec1)
(k 7 9 0x2c52126a9fa6efd11521563090fd157096291d4550922a475fa46d3784a1441498da64e8aa756226afd4841c51a215431d1424298a2bf2b29f1b1fb3732c25828716253d66908b1345fa1d48510a628eb396093548626214c50654298ac1848c5095276aa276d232ac44366a43453a764a62b064e91)))
(br 143
(k 6 8 0xc12d49d2ac17d56cd14a98a6a55c4c3149bb054a4152f122ab1223063b378993718a60aad9afd0a76085a9cd139b94d16a66cc489b055709)
(br 137
(k 6 8 0x4e9219fadc9093f7eb244852743ad486937157254d5fa2bac126a98aae12850b5b2a323054b16f3f9aa124944899b35425215589ab04a4ad61aa1)
(k 7 12 0x8a860d24877ec7439c242863a93a1249c8ab342d62b093bcac2f9825086d45428522c18e95716cb518210ac12d64ea124d4a0a160c6c60aae122ac4553f50c6d9a16b15182305fa8ac74143151831bb2b35099ba9c2d6120c97ec744f636cd0b59b919abc250a26a9114b211499ba56fd4548a88acde3a4848ea4a90c6e9ecd26e55e564dd4b46d57a7c2542b3))))
(br 91
(br 143
(k 6 9 0x29654922ab152d51a25493a6aa944a9a2369566ab34689822549a922ab0c18ecde26528d11a2ab66bf42a44899a2f94a95558484f29891952a55ab09)
(br 101
(k 6 9 0x24236922d5274345225a8a5254992459a484529b4b5212916a9bc4561a2cd3a12e9519ab36acbc4e86ac84fd2d6264754a2d49d3549bbf468c9d221d4688be91155464b29d20248b5468cdd9b3f)
(br 80
(k 6 9 0x4ac8aa9c368ad7ea2ab306d48a57271662c3378a859c84fd0b09fe6f15a78fd45490acd379fc744bd3f8689aa7eab048953619fb56421cc5967f1d2749aaadfb1322a5a9521fd5709)
(k 7 11 0x95030a55aa4566e831614ea1a4c5154fdaa454cd22a66a743693f66b552a435a2a7073528d5668a52569bb362a0ad234fed584acc4acb39d858556868ad6a9617e8fd2d693139f9150d590c4c5993f7ea449f9667ea2acd0ad558b3262956ac249089d7e9271a31d4384ab561349a79dc848cd2b69e41866922ab43486cbd4e93))))
(br 143
(k 6 10 0xab3542d4c1559aa911aa2b4d1205825a8972773965a941a26732d566ab346088ecdcab898a3c84ad4e46089cd85971d528ab66bf42554a305020c19cd5c4e52acb5593112240a95ab09)
(br 101
(br 159
(k 7 11 0x1213f4486021b458a149d142c18ea1c2c4d11a2c18ea9416537c866212f21898974e5554f519344aaa7a68a326f8e880c6cd51a30d93a441a298a03554de362cd3a484b56a8609a2752ab010b39ea324d46f68a4556cd)
(k 7 13 0x4c42f90f3913a4255633491455096a860a04d593816309296d33d18148aaa244a5b4cc490923398d9091228a8608f2a5334b524642ab12216b3984a2ad50cd9288ea94cd9e8cd1225aa96724243052e9116a48b34234413463a25d22a598c6cdf4f2ae938cd4850918aabce46aa1b2748893a45932f))
(br 167
(br 73
(k 6 8 0x3043458246c60c364e910ab909fa24e47636d16096aa50a58d9562ad8a60c242d4c13263646d56cd)
(br 80
(k 5 7 0x90a2b1d033aae3acd1a20d18ec6d56c10914050eb507ea431d49d222ad9ac9)
(k 7 10 0xc12cd474b1223550e1bd4b390a560889244875a9cc60a12304b552c5416a599bc878d93a2cdaacd1fa438c52ccfd46d22166c5848d515746df259aad9a484629015aa1c5586aa1d6b09a49dc23709236aba4562122b56a8d12728eacd4a4fc9d434609015ac6c147394258a2456ad543957182848b56685a8feb352c6d5685)))
(k 6 9 0x19b2f0b53f456c5676454608fda4cfe3a13f8ea853b6692f84cdc2c2585ab210b0c85aaa39f886c9e5f13)))))))))))
(br 99
(br 121
(br 147
(br 101
(k 7 11 0x11e2f8425199897d3e910428f26920684a453ec1122b708f4c8937a83da3c5f48ad49f89f60a2a05ad25261b48953cbc115968ca829f4da9f8485f1260c71953a7d22b102bd1d12454894c98a425156a8912248ca13312233f10e44836d1cee1f4854f87d1dd3a20ca39cca396d2a1cc6353c5562af)
(br 125
(k 7 10 0x9d89f47427ebb1996a4434468aa49dab4de2b53e22aad2d51e22456a3c215829f53b0c23d5a4554e22a8ed3c2d6322d4a98aa3d6e6a8ad22a60a9d3ef527e09d53b24b1988c92662dc434aab46196a23592a726653ac62aaf)
(k 7 11 0x35c4449a7c888939da368f1525688a982a32dc93a79479f93115a5ac54c13448ea0a30e222dc82a22b12fcfc3d6221eaad8a9821f5269f4183d4915486b5ac442b4b588d34484355eb0956cc41871111a4fbd55a30c4fbd56b1547caca790513f11424f545a761ea9330c314da2fa46425033d5829f21218261d765a578499054fb05157a92f48c379264f986c181d3e36a7)))
(br 151
(br 132
(br 101
(k 5 8 0x98abc57b144fb0418273245264cad48281e9b4896a98a4a8952256ab1)
(k 7 12 0x2c4b520630deaad15a7904fab4f3370414988d7a8734591507f8a92e760d649c0c57483349273b30caf0b58a89330d82f58da9c2c4b54984bab4a9235ea2d4a916a99578730f2870735aa4e562345a91558a4c98826a1e2a999dafc1b4af6281acf511a9395b55520c38d8c316c6b95c0c988812362af52bd5a26e959444c86b43986710f53da456a8f))
(k 7 12 0x98c548aafc2c62acb22a45460c6d4ec301274f30d82a78dbd45496232d8210a5aa3c9da9d860b18aa9c4ed62bf162cb5789111e53b4453b0415b5b23ca744846aa46a91aad4b85f9965392d832104eebea5ad6422fccb29d83157ac344554e5f85156315658b515e4855b3101ae9ea78d89390b045a8cb29d8264c55ea22aad2d44f4a635a9d8703))
(br 155
(br 132
(br 95
(k 5 7 0x81d6c499522c6073b036b55625ab2c588c22aab115518562939189327d832b)
(k 7 11 0x162468f540d56a715a588ad6083d52e2c4d52de06ad419034ec9c92e81c6d4e156c530481ad41f4c195aba81ac5967f11b818224c181aac7aa231b538c511240cdab112243b05969f11b09165c8d8a224889ec3dd74446de731ea970892d8d5359214ed1b3dc0d5a48d39242a691110e8d91c0d6a40c49ced4d29224e76256c588c8d528f))
(k 7 13 0x27e95304589524fb165b012ae3067665c34539455698b111564e42fd2e9fcb562405821113da3cbf54a1c08d27d5a5a9533f13ec10a94ba7e2ac9314e9f60c6e1a2b4b52a44fd53218885496b4d3052911e4fc6c0916a97ead17ea94b85fab66219653a7d832181bd40c18ecb602182f50b52a453b05eb1b8689fa14a90a990ab417e7e47ad62213ea7098c855a4854d5aa3e06c3))
(br 125
(k 6 8 0x28a989ea2b587110ad648bf12b3158858a54ad618b515ac309556b25eb152224a5592028a9534511556cc55e2b4d50be43a7c5a94754b0c64abdeb1b)
(k 7 12 0x1225a91145562cb46c90a5a18b2d808c5888cb4b43043baa65b011155895262c450e1a47716a5688f428913048aac4a90c12a4c98aab4ef0516a1212a5071556c458615209fadc84c156a0c908b5a0a54cb0c18dc1411b15568cb2b4c327d6a27cc354c45eb2b)))))
(br 125
(br 97
(br 143
(br 157
(k 7 10 0xf70514e4191ec10a93d55a4a8a95a85a952ad88c8426d6a25562262832555a2b582fd083324ad2a5360831ed6268a556e14e57b24c1192b516a344894284198c9b8e4d5308a720d82ad47844b041dd4e1ed2aad1024289b13653ce51a4a831d7c6d44b254715)
(br 175
(k 7 10 0x25562fd09b2fad44a46495b2111e90ad69a514b103a9e55b212a4318eab580a2424a9b13e56a3e0649494ad42d4ad479d60249cfd15b4108d7ecc456922429534582b041829f26aa726e3610689041bf562955b89f12ac90c1484eaad518891122fa7c9b0ea4c4a2956883690ac91121848528ab444ad4234b528a0a515393ab051f15)
(br 163
(k 7 10 0x22aa722ab12a4549fa8aab447ad44555a5a8c10fd2452ab12d48aab4a34d1393f5924e4fd56880a3c4a93eb75a9252d583290ad2d6527e8a92d60211e53c0c5390347c05822c2ad2a45257153b0454b462a75)
(k 7 10 0x8a9825a86356a3c4d96a588b13054e047b462a609d55a3f0851d58258885244755a8915695c0f2b52a5361d4b629cad319152b4b50ea82aa44f5453d60a59e52c1418ad0da3aad410a8a9d5061d4e6c147a7c8095296895162977e8750b5479123d52a2255b4d1123252a2255b298194d1d62ab7))))
(br 147
(br 87
(k 6 11 0x244b512213b8ec556295105489392328ab250a24422506489ad2ad116aa6a0a9d8514b5ad92b2125301465122a482a52610c2b71a2b8cee2aad23a82a324762a465154488d6491928b214555aa7)
(k 7 12 0x25a8190a8aa556213b9f9dc8a9ac4749a414e222a754a906d1548a35693b27244d7d4e6f07522a809a5461394288a9a48544b054e224c14544551260a1457e4260c0d5a2326b40448606ad5aa3c609a25386894ea92d42247529e2a82b065a2b42d5f34715c4148560a9e069f))
(br 155
(k 7 13 0x1fc57cc15696a8f14e9f1925696aaf25b1d081d7cfe0ad81a7c8fa387a9d55f53c6c13ea75489f5a9034855b1109f54860ad51e0f53fb2454b444c4afc753b3f868c755eb14a8af13181a227a85110c899d831a2290a256a075a39450a3d43e840dc6df3b60a3c18c7544a7d5a0c1a28c9306628908f1d48560bd47a8c1a88ea1127f1828f9dab54f15)
(k 6 8 0x28f1915b111125a9625495a1473b16a54bd52b150a7829291fc5691564a9d5e15aa7888c11474aad441a8ea912a20eb6ad22a6487557d05548c95c4216730560a9deb1b))))
(br 91
(br 147
(br 87
(k 6 10 0x2d4b113a9092148ab44a441cec56d36421ed2980a328920ab5cc468be45893e0614a93254b463a345924c44193b47a53213455b15)
(k 7 12 0x14f23c8ab4458b2c8c85ac665a16b196587cd7c9f819290b19aa0b313044184fa249731825b635a66a534354d226d6eba8f3dd1ca69833b8fa4422a895495a2a4ad22a9523a82905af97e9e2446b0f98c8ad2a62b4747894c551d07d8a891af95c4e96a23d82274455a2a93e923474f81129f48b244fad4a91154495220c7b48ab49db043053e2349f54b463ef5))
(br 143
(k 7 10 0xd130494d4c5a952609a24464222441a5c48848d36a67b11ec1182a997e0623b4f15a2a51e68cee2af510140e9a40dea4e6621a2c911aad4762a4a47b1ac2b4d1818b54b5eb4d0c92b49981cc45693315a99392a4fd0d18e8d16488d1ec951128356c5676af)
(k 7 9 0x12e44552324a90cba7ac44a93254b462a870fe8889515a7f0ad348a92f90e8f07da78be9f8abd43d93b448fe8e84b52144ad4d12b6221068907d2563ab13244f88327c194c2184ff1d4ab44468d2234a2344a93d93b4441eca33144ab62aaf)))
(br 79
(br 163
(br 122
(k 7 11 0xb52a4c107b3e56a54c64609253d92516a5492e3dd4454552184915abe633270a9304eb0316a21d5214ea93684d90ea944843aa52e10e4daa494a2248ad5f212d349370560c6c2044daa23a9855a136610871eea2715a8419a287548631d58315)
(k 7 10 0x494988a92d5f20c2524e2b51a2a98a85262b2920692c15822bac13e453c644794f030c68cb2c608e6224c62a4b54945a982753dc7d2327043ac65a1065497e874b865ac4758a892a6d82454304d196c9df31d))
(k 7 11 0x20a2b94ef5056bd62a8e88abd54f370c1568948d25f0be6115d6a3f43ac563a4544c536891124c536314ad2253141c6c41b2c568916296a4c8ad3444d95b31829ed5e0ce47ad4818a98d9b45795a54a245a952908af2a6362b4a9262b5819ec46c539532d82b043ac55eb1f))
(k 6 10 0x8aac48aaa4474c98aabc5a9520971524423e2ac957cfc57a0a0d5122f947ad4b12fc589927cabe32192af2a423caf64ad432d7e474c957ac62b27))))
(br 147
(br 101
(k 6 8 0x992bcb11235a9628706d0f6af6283d912af089318f6915882749131a9d829f121a6843932916889f2549d2b6a3a3e9158857a4451d5e8fcc4ada8e2a6918fa256ab7)
(br 77
(k 7 13 0x1932f12f6a8c95aa1c0ae7c8f6913255e2d4f93057e183554e457b265e2fe4693152a38a925a82a8e7ba6891214c52b43094e2b929acad6622a4b57c850d2b8d9f34725247c42c960b53608a714f1b05696b314051b1eeaa20aa92d51e2a5135b91a7c489922158220a07ed13ac7c9f5487b14ec1568809d42be893051f2b2be0e34d3ac7d6ac3)
(br 149
(k 5 7 0x1622a4b160a4c12d8247a7c4f9478f860c7c9347adc47d626095a35835a62a686b60ab51ec3)
(k 7 12 0x2dd478f85b986ad24c4f89f2dd5a186569d44490556ade8f1f478122b5202ad4783ab047ca0a3ab44ad53b0cd75b11e53849a0cad5fcec15257a4c549269f30d1e131122c147a7c5795a1823dad4ad47b0e3e53c0d2c120c4bd82c97a92f4895e93094cc4c17a85a8756098d229f1822443ab04ad12260b24761926d2db0d4f1b))))
(br 143
(br 97
(br 77
(k 7 10 0x60ad46a96a9114e1234c6927b5ab2453ab42ad926090127d521835f157010ae1a48dafb243ca7d6a154308ab230fe428ab5f5697c1e49106b1ed22ab6484692942aad824049f54c94489560f6910f248a9d921e48294790945494f59c9458ab455228a84c8c4e54568c555a0899097c21341919c49491e91c056a75)
(k 7 11 0x2d4a6a0a55922b1156c915228ea98d8c955b445789555ab4ada563a836b24911d5a2548ad2555e1224a9ed566b056cf69127d6a1d46aa023543ac06b66b1474e5350f2424c34928eafad9ed5a8f075a38649b515122c1a587aa2b4715a60ca5052b68a84996d82758d8ad15a428eac146d56a7))
(br 122
(k 7 10 0x2bc5491b5389529d2522a754d898a2b3922ac957a4c1d460c145f2be3620c82a4aaf3d8a6a6329183051832515a754da7c0e69312e560ad3050763048a0d5a4a6b6af3dadca0941344a09a289a6a2a6084db043054e9f1228aa624d54160ab45a8910f6b598a2a26d82c9a98732bc4a95e6b26c4da9e8eab)
(br 132
(k 7 10 0x2d4ad2c4549625699608d3aad44cab5372307526e720eab59585f91f2b16a9b91a4c958af6586598c5f8af4199705248b515b0515226d5a5ac8cbe0bf1b1ec60b2c41479549234555a48d6a9b3aa7c2f84897d5a538892459628280ab46596a1ed5b4d4c43d8b565c8cf2ab0734989655844ac448ad596b7)
(br 87
(k 7 11 0x27cb70cb4f96e13ea9b2d5627c418ee47adc929972f09f244be2dd0624596244d192d4cf74d2a62ac418d165ade8e484b115a64b465f1519215a7b25282a4a9b1064485f20a6d2258acb4f8ab32d6e08962b2c1ac9b3d8b5314d165aac56d062b51e5582ba249e912b134596b7a38c91969f2dc2b4d6193254d90624462a7d39659ee5f31)
(k 6 9 0x24a64cbc928c99796a9318a5692941434c8d6a2a623646c192a7c304b53146288560c953e30492b24fd122d12b8cb05ab2cae5f13e245a24e50127d823047b64c96461ec62b2e8eab)))))
(br 151
(br 97
(k 6 8 0x95ad43d8d6ad0755a92aa4a4a24c6b2b49d93b1d4e2b595a6c454c135a369d8c122aaf16246d8246d0d11b15649b69ea7)
(br 122
(k 7 12 0x548932dc7b5a96627c41a4d830d15e568935a82a4b547cdccb09b4f992a77c96626ca714e6590e4da7c4d89b53a4d831b10e15268add662fcb3136a93144fad5f214e9f1369590e9360c8413b39579525b89b20ca7106b710e4da7d821825ba0c959369f5a841add5a2b44aacc5a8c2609a29b29d9315)
(br 132
(k 7 11 0x15a167a395d32b31669c8b3106599ed5b3b1262b49f15e9347849d3caf539671b13e9d8b529cea16a714785693b5acc5233ca6c588b55b8b10da53b14c14f8911829f29e72cb11e1964dc8c4d9d5054f88a982659664b1cc3f91e59ced6e2a4b330459a46b10b3a491530531419964aad50e454c11820c1829cd5221d6a8f09a5aafc304955aa6d272b)
(br 87
(k 7 12 0x478c9599ec7c89327c3db264a9b14e29cb30a72991268be66f1b13a3144eac53e1aa5abe522cb024df216ed1324ad8a868a4cf737419392448ab2464a9e7b4d8244fe53b25673b0ae5f8ad0b756a742fd06b5888b1272d113e5bab44db262a1273729e360634eac488a448292162a7d9731)
(k 6 11 0x2d4ad22a92a561fe9e235665a94ec90c95aa1c4e52b415826484ac908da60afd073b3e56a93046c95825696a9f)))))
(br 97
(k 6 9 0x1627f27caf0fe5793ead3442bcd61829f5594727caf8da9c0f635a449f5a83a93107715304c71b2762beb67b07557e429495f959ad5a8f)
(br 87
(k 7 11 0x28e8d9153e40cb15a3ac4a38f67c912c565a7c15b314782247b48ad48aac44892ad165adc485f28a8f94c515a9888cc464c568eab16e13ad13d9564c44496f1122255b1488a4a8db543d96ed1aa88dbe43551e7b2cd2212145489419ed5a2420613da762ad129c48acd933b)
(k 7 13 0x53996ab2dc438b1498b329ccb091598cb9191ba3d3c2249165d7d56276832cccb5b9fc6a8225aaa94383550ea94993b5ba3c2c4cb0b195ced0ebf0b52ad8a17d732247356821e8e49c6cad9267b47839aad4e5f8c12c4589f48765a7c54891106a929d2620c4eb2c304a922aad9da3d6e14e2d4c5659fd5632c62982ab156314c165d4c8d843c6d1e538c51214890ec165d1d3ef5))))))))
(br 95
(br 121
(br 155
(br 129
(br 97
(k 6 10 0x4fab433442d1eb55088754a626d121568cd485425a89f29d52890678586b478b73f9094854ea50b12a61697)
(br 102
(k 6 9 0x1b4b50ee3050e908c15ba7468835a4cda1ea9335502a10c12256ea91452d61610ec1658909b490b05769f24a848b70e69f13e87888870be398bb4390e42a5)
(br 122
(k 7 9 0x68a952d2626a89ca95a29d14a56943090bb91aa4368a542e3ec12169489327c8791ad42f8e62a50e30411b7797a969648cc129676304b5295961aa6d1aa9713a5696a930be9f12e4993ea51525296a6aa1d7721)
(k 7 12 0x4952944488b141b485b453a608d12464390cc4484c19a8992dc9f204b1a29236284bab4b16a8bba5ead2d44ad5a5aadc9f12331ac4e648c5dd14aab04d52464fad50e163453051121a9ca9a0811b6d2b113f11a28bb2046d98c8c6597615ba2c8d2f21c854b09))))
(br 132
(k 7 10 0x246b10bb91982ad1ea42a84a512e5694252cac1772356842c8d622ed2b609dc91a4248e1a21b190f72324721b38ee25c58c8cc110e88a9656a92962d576334c165a1632e462ec58982cb19723868ad9ec6099acb16a52aee4222289295230e6186b61cd2685b06569f)
(k 7 10 0x6083aa5cc154c7412ea96199b110f51ea9d296a5688c30f61ee46f51455aa95521524fc8c4e8fe4ace611a732d5521d4619a4814fa959a30c8e952cd808d50f260965689529da945a93f29552c305293ebb91821a9440a4c5da7c7760bd61b21)))
(br 143
(br 129
(k 7 12 0xb109b2d2831a32532d2e32c9b1cc9d5396ea512e516162c440a5d96af0852a4974d8b709697958b729c9785b0c30c8d538d54b86aa5c5a9822744ec947568a9d3614b39514b512641b0616f51aa5290132d3e2a50b3b87330d0b14a4eb2d6ecd)
(br 144
(k 7 9 0xa7688b75482792f0b98a9454abc4555a295a25a822497399034554b0ca9a2a0f6b504da752ed10a51ee761ee8aa9888b72a6294c19da9e1af52a630c8d27c4f89f5ba943eccba2a5e220979294a9d3561627e02cd)
(k 7 10 0x1870504eb04972059b010f5828af28ac325640b3602a905398254bd4c382b446199a53ccd26cc395882b04b112f11292538889e452c168a81066d26c24ed2b88a3c9d8a2a5df629488b36569d5481de76af14e29d4229d62c313b53bd61b15)))
(br 129
(br 83
(k 6 10 0x16a5494a58a6ccb1ea849318a8989eb5390a042664213321a98a54c468bd51a9d11a90ca4408af90844c84294d6a15a92316a36c5562295a216a36c2490bd5830d)
(k 7 12 0x2428692ba4a6c57859d273b2132b10d4c6cf0b4190d2124d977232ae42c5a54abbb3c869228aa913a3454a549626d928c10b113ac128ab4a9492354b13f8d5296428116252b442656a21b095894a28acd102d528ab1579b596870ad2a48d7a8a48db0d52936243312e7095d9254846d20c4c64292dce1630ca2a1a6ac265627c3d50940890a94dad53459697))
(br 104
(k 4 6 0x1050a5858548cb4ba9425d9653bd61b21)
(k 7 11 0x7f1b61221c970daa790a9484a844ae122bcf58aab45388a98d2b84ac44ed4a29c53996a58484392e2cf2153a95eac104bb2d351eb0d8a830b54356ae3552f2b1762c4c165c361217685a1c24d967d90933576334c385a5c94a1a354da23acb3d53a2d4ce3ece6a790a7c3d64251616828a127e49642af3d62a4ac95d161224a41a1c579ea9716a3d62a90a9e1aa9)))))
(br 129
(br 147
(br 90
(br 79
(k 7 11 0x20a9b2ec3c8793993b311868690585829c2cbb26c61a0b5b918991627312630a3c8fa169d989b49494e5d8c348eb62c49b8889d23e16f90fb09d43c2dea263294db045da1684a4218c4d9d6224f545828c12c6624c5f2a5)
(br 91
(k 6 8 0x2228b20c32e1a4ea9c7c9ea66a4c49880b0ccd4590d41c2c2b51e498ad7a8a966984274998089916253a16a54195b31)
(br 97
(k 6 8 0x8f26e3888f1c642509d449847cdd12ad131368a9284871aa937c9120f2509b421d42f915a1debe43a251f01)
(k 7 10 0x4051f5b29c4c91ebb0d56687c98d5e11e6f52c2c7c94a1de460aa8295a6fa18a53e46aa647c94ab115a8693ac11f8859764189da6ccd809b4774788b17656d2456a9c36a0e5e931059da468586096253cec1b4a9478771b53a3061b0b418c13e4a712923c9d98c8c09d36b55961b460c251f0b8082a51e85be4163233688f355f2610b14e91e1b65e2748f85cc57687))))
(br 144
(br 106
(k 6 9 0x4fa6442cf2ad23ead8af85a8485a7407945d6d0b5687aab47aa75772309f4c87aa82bb4e90109bada7c9d50be442e56568810da40a1d7626ccb0973c88740aed3ea5)
(br 98
(k 6 9 0x1772311e2ee46a508123ea62b4ca294f22b48f0ad9dcdc57ca51a930ad4785123c52a068a57d2b4ee6e2bca52b652c30ea33532236529f)
(k 7 11 0x2ec32a641d586a91253d5269d0bb27d421864fd144fa3d5248c92a242edeaf94eb344ea6e27d36284b72523a8752059a9f9a8b713a9f7ab045b93e4c95e26e94a8a8961860a4cb727deaad2169584ec2d3e1032f13b0b1429f5d8a6a8294b452b12643952bb2b42759a10f0d4a5829f21835cdd2910b4f8815db35f2a5)))
(br 162
(br 102
(k 6 9 0x13104ccc4818589b14ecb2630b88a7c496172b14a10f37918294927928452a053e44488a04529333185aec22652152f9888a90b7448b77ca761701)
(k 7 11 0x1426296210b4093e4c586ad24630c874bac45890d409a2a59ca14449f216e68cc54a284b7344d50816a8f958abc4f90227c82a0d62555a2a524857c045db444f90520b0d5d90b80ac4da9d04bc6758abca58585dcbc21abb9789baee462049d85ac50e3e5233d482a953e216a55b89da56491b44b94a2b55e4458a404da7322280a0586a9))
(br 171
(k 7 12 0x27454861ab4c53561240484a7d9a8921a13e852a6122748113a66a7e62a509f66be44150d204d1528a504fac4d152ce53a30c3597643672a55485261aa560827ca55dc459a09f65c8d3b29a9d96260c3458831a5d5a21c9f52b56124921a435521965bc7c4993e27dea4ed4b0d609314ac94c059a30d3b24613665b061a6aa7c9a98a6ac06126d)
(k 7 10 0x4494a85061ab4c53551210ebb0f29f52c2419d867c94aa914a1129f2950213e892951e13ea56ab34868a985885c9460c14658cd2ab0985cdc859970d0cb58b553e23c23e4b3735427c4993ea560c357621221d9b0b24b3b12566d4d0d356026d)))))
(br 155
(br 97
(br 149
(k 7 11 0xcd424096a58a915549156685baa4b10969ea96126d15a33509529fc438a9868d10963ba8436ac62a23c5096254ade17450d522acd508b7549234555a1ac4bd2e931fd4b2114d4990e97852ce51e0a12c62a7ca4c3a8ae25c2d6eb5)
(k 7 10 0x29c68ac43449298e16a510b248b690aa43454a5a88b42d527505a98b5b458a914240b3411e798894238ad6169f0329aa24a6d91b35423156209722d8b4510e3ab35521424fd5c7ca62b71233e5428f5ac0414f2fa58939d831c241d503150774288f27cf227d53450fe48d153bad61619c5b8cf15109484b52092151509af98a891293397d16ad))
(br 133
(br 87
(k 6 9 0xb50a9aad1423d26438d128ab1163319c866a64b127626431a86e72f5d840cbc9356c541fa1fa675298e7223e031f0635291a438d12c468962879c854a1c68a64153453190eb15d89923e0325)
(br 102
(k 6 11 0x2842ecfe125aaa573b41a941b5762d53b41a645da4c9581e4fe9d80adc0ce81a7a7c20515496aa304992055515d2054a671322054acb5d84c9fcb522a92d14fd95892ade0287)
(k 7 11 0x455252a25a8b1a2cac7ea2216abb2b53209315d7656c545dad67619ccb0891e4715ad547c87f689033943cc49a8812c68a2c447902ad8a88f628ad6a8409774d1155369e63126204969915aaaa573b5285da14a51763f90a36994c1162d51154e4ca11e6598ad50f09054ce64a2962a27c928998aaecda274a12722649ca962ad12122062aad3f8a922aada284fa732309f98a945d9318aa1d6af5)))
(br 91
(k 6 9 0xcb088c56566594b32c49cae5f090c12d4ad458b565bd427d014599695b345496a528cd2b63fa9656152cd80888a42892cc2c4e71522af52955b3b)
(br 79
(k 7 9 0x12921e5e91aec54d2360b2c6584bd8cc62ed3232d2b2ed0e0fa632644991665a264709098c85235d8a5090d4c298c7235290ec165bd45d9964ad2622c3a932888818aaec25b2ea622c4fd02bb0813385343b2e46cd)
(br 73
(k 7 9 0x568ad45a57090a11d6565db3442602569099585aa1d768f176568bb66858c04ad84884a94b5102424eead16a52886c858215cd52c62abba186694b2b0a16695f012b45a850b34af368ad60aed1f3b15e2d6760eb4b9c84edea8b568592b45694b09102cd9582b503091a2454da28502cd1a214a98c851536abd772f)
(k 7 11 0x272cb4ac8a89d6a9214454a4451558915484b10b125a4288a9662668a287d1962ab135488911484c6da4c6a5262b584aec4588b14a6b16a5296309959090592054b39658b50d2cd0ce29b09167319788165a9419ccb84ac5772316a538b114220c7f4cb342d8673fa96561ab09808cd25eb50af8a93ad5212b1067a08b3204c12d65e212816a832c55112632558a95773b))))))
(br 143
(br 91
(k 7 10 0x2d4c194d8c65aa67321686897295aa39c2442d293543564a4192ec639bd452912266620972960832d3a4b1ce56274a9252c180b3454838ad53e2342a4a1368b12a52e25c7f23d4b49958a75686a9e4cd2a4b525e02c3)
(br 97
(k 6 9 0x80a84ad15a1b6562b45895b3126284c8e03571522526acbc50a3e562047db553e2a6029704db14cd2b6520eb390fb398fb40ab65ea7)
(k 7 12 0x29452a6c11b014da9c2020e68b56c24cdab8ad3d44c4d195a94af29e5e9311e6a8539ab397a90d3548f32c979964b10d9ca9d4a6692f32c19c8f3195a23ccb80a5d5f0b12953894c947d9069292965a5c4e89b16ccb94a9d4a26c7129c65a5c10539a2c52b2c82a6eaf2342e1226c7da16971f6858b5294c14da9dea494cb2622a647010c19492980a9d9a9f)))
(br 83
(k 7 11 0x588b154ce44d9f69f22a4ee42889f6ad2228a85698b313d64245445672b12223ed2d90b140f30b8890b3d62a1327990ab68a8115a7a99a216830da48502bb528ad5b905216485967dbd488a42cd4fa7416b5518773988afa18cd46a423345ad56232928a8aa4248582688da2b4b52953b176878489f106ad7a8852a46d619392ec454a540ab55f0d)
(br 91
(k 7 13 0x12b3eccb13b0b08f0a91b4b5869aa838582d4b1959b4ff3b14a27d6a5685acac9dab51e276ad276439972b8684fac495a94ad6ac244556a45485d8d3e13ac113eb52a6724855af519685885d8d3e16a831cc23d324e9fd0b13a4fa4e56cd09f2a64a24b2b3690b3ec52ce4ad28a2d6526acae92c3)
(br 67
(br 93
(k 7 12 0xc113ab12524ead416b114e8328e2b5948816aa1a4550d486ca103454a662a510628acb4c8fd24b454356222a88d15216aabc25d0d5890d5296a48459ac4b4a94b56ac245a88123c5a642d54c888a436d0b232ca4445213892140b554a24b570caabc853acd)
(k 7 11 0x65a1616b3b32c336cf0b41d54a7929389f65785296a6ac86924ec90c2d062c44090b2ca949f65ce4484b53f6162d662304d52deb5848b52424a56f98a945496ac30fe88b34a28b36ac2692152c3186cd92909334b51fca28d58489d66c2d972b))
(k 7 12 0x58a6c5da9412566aee569f2564acd6294fec305095ad57a90d4ac4846d6aa8b6310db38d5a798d4a18d4f579450e729099416570915af515aaf49832c842c481a2c15290cba790595c2485bd53e1a2a52c4a918a9f24a16325368d5a483fa174928b2562cad8697)))))))
(br 125
(br 147
(br 106
(k 6 8 0x1191255268e142c39ac544b53a2659a2856a1c4810b5958610a7a3ad53ea18a89d2027ab34508cd80ad616f9)
(br 148
(k 5 6 0xc52d51513e80c84126a56094326250c656af909d8c91d0a3a3a7c4fa3a52b0e2ad1)
(k 7 11 0x8f28c8a91d0eb15858bb47497a16757ca4c475017cadc688d14154a9f13e2a58613ec10a96299a10eb727d3af98e84f986a93460a0d14996f1d0a12d51d4996ef911f32cf5a3a7c548f92929f5084d6892109f509534929d02c38a830ca55a8a560a7c1434915f015abe45295ea919a3d53e15ea5265523344fbd4af7ca743d4c53053e4e490a9c30673492d701548a4aed2b15260ce5017ca061745)))
(br 143
(k 7 10 0xad498ad5bbd4405262029d5bb34609ea2d58651c9b3d428daa5ab0e2a304a714225d82a5142c37e8a5115a9bd4628b75ab0e429f097618750eb054f9054546193f210a54f9014b51561d150242c9f14a66add1e27c3048ec559a52add3aa9052adc5299e7219c3f5261d586972de3a242a51154852ec34f86685bc558675023ceac32de2b1d121528909fa9761a7e92277152bc5bb3596d1)
(k 7 11 0x3e4d11eb392ec0a79fad5ea9f0f9a29861f2bb66c44689824d549598cd305f31d23a4651d5991d68bf42ed9a989ea2b67615b3b3d53a33457933313d45967256ceea615ebb4ae2229432c65cc53b52a746695e21cc32be7230ccd95d161633423c735499b5314a9d5163b21)))
(br 147
(br 134
(br 82
(k 7 11 0x111272d11825a942444f2284d13a90e82a7c2ed829c842ac442b045da57115492b2d339688d12c49cb053e2910a275625cccb21d05608af23e4e5eac15488310a752d2aaa1d056890ca493b21d76958c10c658ad672f9)
(k 7 11 0xd52c44fda29d2a44989d6594242b04569a2454a1024c873cc05f2b56a84ed1432ceeb558abc3462a428a12155a215621f48d2928f9d468a142868a8110a564ea36850c54a2a4289568ed522a42b692809dc50a026d22241a02890a2c05124aca2c0542f95ab0c147394e89d10315568a1344519a29f548f927c27cf67cc444fa856a2ecad2dcaf946b486d2060a272b5348b543a7d82f5))
(br 106
(k 6 9 0x992742927961ab4668d240461d24eeb518666a841e5422ed4a202990f2a125624a795da964207780abc5dbd53a444f52bc88a76a51ea99668294a1a49119bcac5099a1ec1ad327757c056af9)
(br 78
(br 124
(k 6 8 0x1460cb01a2c44494bb0a392cae224ec9949a949ba4a495762d602af22a9c8c127d3992898a7d461824caec989829fa28bb0c260a0d6af5)
(k 7 12 0x41596414a3609115aa94304816591f44546cd20a7a9113d4afa28cd29656a915e17618c994fc944c96e1953f4566860a22658758fa7d4b211337a94a2bc2bcc61bc9f2da951e106a5098aecbe6694a9314a90a7d96294831158894a265ea9f518f51259ca944fc548a8bb929b4334ee22c8acad0f3313ea3b786322a3d4da8714b391260dacb43aec52a7c3b8bb2227aa0ccb43cce6ed1))
(br 64
(br 162
(k 7 11 0xf2314f530ca54288f996a53d58247d113d4908a13d66acb66a7c3153e444f54390166901445864454a404f50a11dd8652c8696294f6293530f680cfd5ea91112bcf515f01549822733b3d51111154c059af9)
(k 7 12 0x115305210d18a95260bd42564fa7285146c1689524e5f20b657b1642a51214c94a4f89f339013d890a7d962567113e8332d0151b346298247d110dacb669355485d93f15689f229b1101dc87bfc554252b466737))
(br 71
(k 7 10 0x8956942c30f251a424858a142c312150a956a1ea8714647e42a560a7c272a56089f11240542c313260942a509ba6602af5abe427dea1eab518a2ec62a7deb454395e4451f16c852bd4aa90992a4fa57832cda47ca132ccec12a482898da62a4ac9f92a72855284faa4c32bc9ca9457861c5542548c12a48552cce6ed1)
(k 6 9 0xa5a4abab506d609095acd42958266843a8499294a48b1889ea9f5abe4264a12962a2959a6084c94b15474da15e9922aa129666d1))))))
(br 155
(br 126
(k 5 9 0x1492cc8aa7213250c5692d110e59c24849667ca9432df2285a2cd1f22c48aa644cc75a2af)
(br 132
(k 7 12 0x9923a4556b3b057528d52d532af0a123d0a454c132857d546552888a94996a98a48c264cb155aa1c2650e9d9423544c942b5578b7205525349929ac322a8719acb0da91bd53f3522aa2861c55115a8314652d4772869288a1c4554a368a5a2825a956b3b5994505aced4a2851143a3d532b)
(br 122
(k 7 12 0x65222988af30c87b0a0427d3940b34c12e2b50999dd02545424e5830d1525094a41a7216c6d4f8b72949f608889828310e61a7d6af91764f8a517699988a11075510ebb1060ca47a6577693685ba8424a726090a4e6f688ad2a509d10cf2993f89d2c2a1106534ce3a90ea503daed5e116bb43a6666d1)
(br 102
(k 6 9 0x11132c4453e44502445532b0af2850335049d44c19d95e1c4c16583a93f4588be45294215e444fea510ea13283fcbc21c3ba4e663fb2d3ad1)
(br 97
(k 6 9 0x14550ad42d49f28aad5083bd1495ced630d22250962222a55abe42ab3b5893b47497d1502a910a5484f9f51d5086d2154ad1)
(k 7 11 0x9a966b1304a911128666d10930dacb0ff1168842942b32a4d18e9514445087b2d45aa1d0ab32322b6a30d15528f693684b444b1214fed128e5155195be676a50d12cd76568b35a8992c4ad2d423c7d2d2654c9474e54ad1988f92a488942355022842cc44bb4cace8a284b12a499b463aaf))))))
(br 143
(k 7 12 0x294a91825a88525e8a294af54a3cd50cb5254a6698668bf4a29aa09fa393c4fce44fa5ca909d68833a3c4793ab754ced4a25cd124a51d4aa95785a94a4ba3c1d5525296b0d355860ea62a24c10a33a98a971463399620ccb4ba941968a9283aa7d4a9d3559b21)
(br 134
(k 6 8 0x32cb7102a723453abc2bd626892b50b0c56843b04d19cbd420672548815d95a354bb2b55e2b45ace492cad8721)
(br 106
(k 6 9 0x25c87142c313250b346695e2649c8a75dcec53a2217695a6596cd26231abe42f91152ec859d887849112859a7a8812644ca5c41a1d5eb3)
(k 7 10 0xda874ecaf30cf510e57a2218a6d95c24304972a54a4655e315872122a90a4a95a7a0af5abe4525254395ea9889154852b40d1490921a4836a42d165a224ac9594ed112ba2be4b0c867628a5dbe443976d112eb35784394eb3b4457be4a2cac4646552911284af32e2a4468b216684fb449c96aa2be5ea9d)))))))))
(br 91
(br 143
(br 129
(br 97
(br 71
(k 7 10 0x1226d28a48b44ad0756096a529a213444d7d5a8b1226094a294955a8c12d4ad09548a95172b16a568951aa5aa44ad2883cab47eb443694ab50912d4849b66ec13a890b444494ab5798d10e256522b513d48b060b0b12d2952214a9168852a459a1847f0f6791123da455a1b451c9129a7d8254c4895b471223ca7c3da543a8634f9b56afb)
(k 7 11 0x4f95a4a83fc55a216a17d3ea12b4489fa07b1febb315aa565224480a2aad13ea16abec488f3245524541cd1248abc499174956894bed2b1828d0f23d4d524875369015aa24608c14f87b57a45421b51512b9f836ad66329095ad67e8ac3448824521649b69ad54a9dc2443691252d1427e6d489830d859f6a7))
(br 87
(br 101
(k 6 11 0x9d122d50f6a299a6514220a8aac4d53e8c92446496345334ca6d13a6a8ca9512128a916a84250648ac4db3d0ca1ed3a32464c142d4b1a2bccda3349d2ad2a8912a4159218c7b25455a9522d1)
(k 7 10 0x4a482a5313a39dc94929253476aa0c20c2a4d1a3a3e9a0daa12b4d194d6c245053d88095a9312256a0a7b478731528f28a90b54122f586bcc2a68a86c15070b1a22a4858f6d147868cc4799931516a274b564a24eeab0d1a6856d7c56d4d1e23d32828a9a0c9f404c90f65293a3b8934aab448b4652fb))
(br 102
(br 104
(k 5 7 0x4c49691b290cb3991524557470a098c934785f55cac558ab2951e2629929596f3)
(k 7 11 0x51cf342c9f12b52ca42f86344a7451d12257414854ad505a9dcbeab15f14193bce56122226026314a7528e48a65f64ad1355a3c45831d1d01080d04c69d7d8752d2991329d858f504a97d927755a9c369321b44c4f23892148a967a1326d24298a82a595897a832b40498bcc23d326d13a6aa540f2404ca63a389d98a7d12cb))
(br 122
(br 96
(k 6 9 0x1dc39a1a9f1e60db0b20a8b868459d4f34e956a71221ccea79a1a1f42da427514e9155b441a52220c858f69128886a94858f6918287b1f75304dc83a3da4db0b3a8750ea89a45568f)
(br 104
(k 6 10 0x28e6492b3ce426d2562367222497294a9a16469cde6a90c91d55f448f623c4cbed2e29c4b5459495c652a6859cc7da168f368a3a53214e54a91)
(br 90
(k 7 11 0x8329c1b54a3da3c4a447d34f62167d916891ecd207b38a3c830daa752c9c4bcc6458a1294913d89155c4c568a6a624c4e30b478f311252c2d060e248a941dca985a248593e799b54e7329657cf395898c1452a9a98ca5f6262a0ab4f3324a919271245565f)
(k 7 11 0x1412628aa424c5154851e61282455429d28a2848d0e65112e9990aa44bd5342d0615283398fb20b0b1ed1e4e88d55a44285214e8a2a8452c855251d131f63dca494cfc569454b5434d27290a9522d50da4a43e85736a9c6a9572d15615cab53ce522c9))))
(br 82
(br 137
(k 6 8 0x25455a3c830d5949294c5054f86aa54a9a3a248aa4228f210fb97d1522d11217e931284a3c84f215731484a2ca522ad)
(br 147
(k 6 11 0x2528295a7b21aa094582cac478ad4186088f68da44ad04ea79868da5325150d82c2c4e6528289f344489825aca68efb147488b5216919e90948541416562a64688f85a45a2cb)
(k 7 9 0xb554c7e89127d6a60ca44e929419964b048a3d3e14e9f6095a20a916897c489822254e1632b6583c826a451683568f330482a45a27311e26f0b5399629c85a0c4f522cb44831c34d523c41541bbb2e561e4b12841cc9541a455b09)))
(br 132
(k 7 12 0x1154151e17d56ad304899135590528e266a642e9ab503d9d4ab5aa0ac147a44829056089888f60cf447cac2ae8e859dc1074d264ab98a0a1b4a92ae8e895a9310859d4f34d13242e9ab50912c68b0514258c555a7307716a8921655ab69ad5)
(br 137
(k 7 13 0xa927515304828894555a8b12ecb14156aac325f63544eb25972f2963049b8d1a2bf4589826891e4e9ab157d89d3248ab544bb45964c4a912f211a2fd07756c54c155d1c419162b44f9620ada2ca5aafb13e6ab2caba6846aad2e2ad8212e989a2cb0c9a2bee5e4145166294d2c479aa16a8f15a68d16622d4344f74594bec2c4d544921354da4a5a2cb11a6aaae8e91)
(k 7 10 0xc10ea2b6be94a0a8915a7b21a28b31828404c68f6acac94a0a27cb1252d5a698227c7b0f7293568efb1625a84bd7c6d6a81d68b5368b2c80901a2a7214e7923c86cf4a9a9a4cb46d243415b4d98d160b0b))))))))
(br 121
(br 138
(k 6 9 0x65b34a9bd4c31214e9569520a1ea28586b53351e32c9507dd146595b4388c853a9f20a1629529d3a4845295e4ad9b1147956a9056cec3b95aa12c55e4ed862428ccedeb0d)
(br 144
(br 134
(k 5 9 0x54abc5485092a54cfd862a54b3b1822b689294c13989556d2e54a76f5)
(k 7 11 0x4b9535315e7a94a9d15e2b44f952b5618a91a22d552891522849baa5a2977a89923c4fb2c2a5a265a5d9a29c7924eb533439a4e66a7c4b9693999ad109f0d68d47aa54b111861b4a9528a52a6a62bca53353a2bccd558c3334a5056abe829f14a57aa68b0b0955698227ca2aa55e2b4a92d494b058627c13e652d5128f1272bd2e2752944a559b01))
(k 7 11 0x4059a9d19a6082d4c180a0b450cd808cd295962d4cd4aa76569f0f585820e2225e02ada28a50d73f4e90b2568590515f019fa247da16972951ea90a782a160a782d144152252a3d52415822d252b2d0b66b4412961a55a208925d3a55b3430d8223d9a9f0cd95823e56cd44982a9808f530c60a7c619eaa9054a35ea23d2961b460b2d)))
(br 125
(br 104
(k 7 12 0x4752d4844b8974895e66bf42663a25cc33a8c32bd9222c579dd5a182f529452d633fb0caf4fc5432a72968c924448a9642414a560ca44a891828a90ee56992af12ec33d4cd908af1824b92ac3335fa42c32e8b05938f52941e5424ab0c6195ec91869f0c34aab62a8f)
(br 144
(br 78
(k 6 11 0x1330b4a64e9115af525648a94809923a8cb4cb342a6631ed222bd5a24e91648c966a54898f54ba4e57a7c44456cedea2655e4ad016694aa9)
(k 7 11 0xa514aad1ea2955a9515e93a269f12a22457a5d5a22c579874d5a85ab0d8232cad2544b856c4cce9f52ca46096a2455a244c12249725a996693b1232744d4a14b290ad3262a4059b534a8a7ab640513afd1480ca53e1828a86352d7c8a94a99256488c1808af15f1556ced528f))
(k 7 11 0x2d49c92efd03d663452c498a02d5488912d3315ac9c5891e142c36ac544ba2a4b466c55aaa90a512e60b0dfa274d59388f106304a1a4a941e5aac38a84151ec10cd295aa294cd47c555219a244cd4b94a8aa3c9892d455ea4559a9d1314059a96b552b2b)))
(br 144
(br 85
(k 5 11 0xd122c27e98ab696772a4549169116a569524ac24245a254a9468932cd0894a8c968901324eeaf)
(br 76
(k 5 8 0x972a454a9452a74848952a55e528912bca5b4892b34a54ed4c1cd3f45)
(br 58
(k 6 11 0x53a5b054256a7c28696a91a24aa12256c2304c90e64bab68a54d1913e4a8daa152a3c1f626668a752a7425ca9246261926d25d86344ad2a54b0d122244cd54866d352ad5)
(br 157
(k 7 9 0x14256aa45694a49c614a84aabc56922a568909244a2abc57a95528f08f60836a44af3352a54a7444caf5689130caf4485495e2a586b59f8912965ab0d821166895339116ad52c3452ca514acd4a8512333f29552d5)
(k 6 10 0x334d12a45692a54a5c0a96199a9f5a9b42a4fa4e8ca0ca9f5ab0425d2a5489136b542b55212a8324454d2a244c32951654ab51e15b1312a5ab0c9c95aa5868910c3a599a9512252aa5aa51)))))
(br 126
(k 6 8 0x6696a2849ab04ea4c48925d322449d1834582a7c55898a44c33093714b2f95eab9c9374948998675414e62449526460aad9ad1)
(br 132
(k 4 6 0x3542d52a54a3c135522acd54aa944151ec1)
(br 104
(k 5 6 0x125b4a0ac10b6369254753948cdc29672415830d)
(k 7 12 0xcd0a7169489868f9ab04ea244b53353219611e911eac19ad160a9f23a7aa4a4066a8293f0eaa1111505059fab68a5a412252ad6234d26480c151e3d52507a3c87550d14a2c153a1431d445aaa929a3a9018284060a3bab42c69ab4ce52214b3b2569cd35055487a90527220c7756d35227b15e5893f4894588a02406d21163ba467289272a55a9395a416ab4a2e722d53f4d415830d))))))))
(br 147
(br 125
(br 106
(k 7 10 0x44c56c5432d2d122f5898c38aa7c2721b65a66a5632254489528f8588f14a9f8acac23d0e8c8b542d15a4919968a91354a5231315211e8748c2dea274a9202b50ee1de1691122294915aa7d42f925e143452d4968a29de52914f85d9b4b51357c8aaab74594a447cc051f03)
(br 78
(k 7 11 0x18250d162a8f22a950b5305ea9f0a732e5e1e6cb0faf54791d056a3aaf8aca52a474a08872bd434554844d2956abc2b652f54fc842d6023e99a23d26465159689116a875089527c476024ca52859dd5e51c8ad7c8714e99123297abe44a52251c989f2c92b68a4c42cca56a4eca0a76324ad97d142bd6a529ea244af56ca64303)
(br 71
(br 162
(k 7 10 0xc1334b52b4a524245656a914a1eb131eb156682ecee7ac4c3bc2d6af908932e2ad10c12d43eaa5ea0a136ad5864d4cb4b43e616f54894a9f1522a47ca4501668a115a53977311f3015a97f4ec4c6d72f05ab0eb656d4a15cbb7cd7e4303)
(k 7 10 0x15b354ec7c9831d2427c87ac847a95a911f2b59ac4c4f9928e8d10933b917219d89dc844ad9ab59ac546887a9b4ad26636b462a345821f4912948a9f2f554880cd44ae6a7abe56b0b1a2608f940d224543c844c0d22ad14ac129e2b6069312b0190880c84536430303b9eb47898f5284918c94f80be56b29))
(k 7 12 0x770b18e8cd85a545ae3a24e16d12768e8176952662a776892181abc8a8618ad3ec566a4563a292791b4c11357aa44b585a7c304b581857ad5f2122c12943d4a590ab47a9195095ab54f86d13e52b0417e5e5787a9d4a54fa45a21431511d15f154a88aad4c129452ab53f21048bd44fa856af918251cbb5a857ad45794aad90c0c578af4f857a24da608772066f1032fcbc818eeaf1454b6269f48b44cb29))))
(br 121
(br 101
(k 7 9 0x5a94a8f13a334b54851e9501b4ee9d859290f53686d484ee9d57845a244691148616a50da44888d1d4acd47c0c0ee911f4a54e885cc50114a4cc45210bb8889d85a459a9f0f52964242d221312d2974794b1142d9ad1)
(k 7 11 0x3349168c2c1b54518252ad6169f2062f8913b812a912d6173f12685a7e6e2022fab4954ecac3469e53c9096a4890b608a598cdc304b55dca47aa069d4fa9c42da21526894b3b1033452e34662bb04aa4452ad606224f5295523d4a51317aa45a30b9b94742c8a8a988ccd210a9326168ad145be2285842e6e80aa5121269f2a4958a8a152ad6568f))
(br 129
(br 101
(br 90
(k 6 9 0x21c7711236a9c5397c648bb2fcbc2652248491528bb3343da466a14e12a91859774d4c6128f111ad888a2677a383d937449de16af)
(br 102
(k 6 8 0x849b444c8454cda1b4650f644b553e9112f54c8947a647a891484f62452144a7434616948914acd18889f25285a8e5990a12a5)
(k 7 12 0x1b55f210e69489786a4436a421b4adc855e0ee4348a7411142e6e6514b0d48887032d167e829dc7b07d32a953ab10a10795da9642112a58484492e2dd14889b5214e8a392e22290d6d4710e38aed4b5f11e26a4869abb2235b51d3e6d0fa0c643bd4da3d8bb51d0b0555da16a3d34eeaf48b543d4af2964221b5321b2f24286c2d22d1)))
(br 83
(k 7 11 0x4892aa528a4ed6a9792944c88a9a2b50d9a93594a0b5b4f889dad3b08966891569833515b0947a2c6694a5a86d4e44893260a7c369f2b5478b5113415229f3d4ad4e8f53443d53ac113e7a95aa586aec82945478ad3d53a15aa53d420c6d344ad47a44b49221b49cab29182cfe1a0e65f1225a8c19aa128f0a526a84b04ea1b4914ca7e6f0b)
(br 71
(br 149
(k 7 13 0x1351ab3b26a9c8d590855414c35ad7c9d89cb546ac845299a61ad6be13a5494a4ed228b14a5b105b5a7622d86b5b795c4868a1cdaa19a6a9b44ea94b7471f2608c19a8c184a4c7c8f96aa7233490b053e868b5cc44cbe56abb1528490526a6d608a9a2a424ec994d5091a2549aa4cd5486a8b054889ba0248a2443932f918643922c104d98a956b0b)
(br 137
(k 6 10 0xea5a901484a956a526ad1c4f96a1524f95f47448912d55b5b06a96a60d7c26a91406be892b6b68b1322a5aa568cd3055f19a60929414f7730f660bd53e868c315a7a9ed6abb)
(k 7 11 0x89344ad2229ad7c5a850982529a2c3488c180891484891270956cec244cd3d6a60919fa625ad4d3b2c89f2d460c366a5353130498ad612bb0f55685296c27dea6d15b455483d5766d608d1132ad041d650e4c964449821a4512655b3548901122609f280cd56a06d7ab0426522ad182988ada6ad6130b)))
(k 7 13 0xde9112a37ad6173f28e9f048c2c5d8b5246166f27e1a04a5230d2d6a6bb086aa69b0b099536169f05a8b5485094494aad9d8952b4a51630d5d8a9152669a26d2441f90eb585abe6e830579dc3b9ab2ba385ad163dc345fad87a92a569a25f15e0f6954f9dd7713))))
(br 101
(k 6 9 0x57ad448ac4122b54788f4853a2128f10e244ef216a8a51dc2949147cac16b5148bd61a9513a48a0a434911053ba75622759a9f22a488294af99858abcdb1515e4fb366e1b4a52461ad1)
(br 71
(br 155
(br 104
(k 5 8 0x29333142528a1264a5219b48a8b49b5ea16d4aa926636b041dd5e2a5424e43ecc5ea91)
(k 7 12 0x10945484a72912d4306120f2ad18648ad406115d42c33d4eac19aa7c508a13253a077a6ab4c9488a1142c311140512af14228bd4a5057cd4593d94a915a89f3d5830d0958ee87489923d58213595a1c80a64f55abe44455a4887aaec910917aab4a23d4a50f69112252ad44d509a6a2aad9d88a9f27706b7acfc254612d8d72b4388a9f252ad532a9))
(k 7 13 0x5493ea122448ab4223694161ad11526096a849095085a92295122a916986b4482a7deb4f07acd53e17664a02b57c8a49dca116aaaa0af52bd520bb43aa4809923d522f96a848952368754fa84af0b5808d5489927726af512243a9b55091305eb0586c4c4a95a6a9a24e9113d55284884c45312256a44454a5c9ca1288a253148868bd45ac44a1529211864394ab55168240493282608c1868c1a2bd60b2b))
(br 83
(k 7 11 0x1aa86bd43e4ee24c8729a439de923e45094d1dd2260c34d17a97c484f96a860955415223b1928b86cbc6890d1f254846d3cdad52d4ee34676152ad346223449baa454a741b4ea9d837ad4ada693982c340de917c822622489b552d57acfca79320a936982f58286d1eab50d150a227aa44999b9113d53a18248cd4b10792d55a7509aa44c17ac161a9f)
(br 137
(br 106
(k 5 7 0x12256a85523d52a5f2921428716a909eb4d9f8951224aa1d5e77)
(k 7 13 0x27cf513eaf13e2a4f94e9dc2f8af3b81d55a5f2bd520ad2f9d4994fa84454b526af51526896b119f8f90e6d15787716a8315a589f4509ea889d45a906994fcdc5895a0770fc9fa6ab62205367f5148ab429582488b4d3552d17a848952369d4870aa8ea25d764895a5fa6cfc27cbc2d4ea9f508ad0fa41a7c404ee870774896268c155f0d))
(k 7 10 0x444369225347354bd49f9f24fc439de1a254a519a6d4cc32a45a2af1a2889ea15b4515ab53a9329f26e0bf3b4161a29a82c353e2627c8f5284ada6a0a5f1222c54252437bd52b3f22a2ab352c69a4dc9d4c8f582a7cef2b))))))))
(br 125
(br 129
(br 137
(k 7 11 0x5a8ad7ecc42b68b114b4568f51127aad45096a48952ada28a915248b347cad482b06c28f111ae83ec14f5262ada88bb969472ec989f2c922298ab68a9d1554884495a8f28e655a8c115a91a88d1166ad2742cad68a3065b2905991256c447c94b29ae8a1142f50fe64883a3a24ada28912ee5ad5)
(k 7 10 0x648a56888356abcc319a4ad4a324af294aa618a556cec43932334a5126b52b51e19252cec64a1caf4ecc44eca5276634e9312b449cad1e94bd421d6a15291256b59d8d12ecad57856ad48f355861aa329a2871a2bb11e59cad9b11))
(k 7 12 0x334f544513474c122660a7c305ea23a48c4d1166acc122b5305ea21d9a2c55e474cd88be423289a465212b1947b445299a8e8c323a51627354f88ea856626b132328f68bf4579864ed9a7a866a62b515e65a94f5b08cd27256bd53a196a51861173b25ca952a3c6695e30caf47d16160af56d143e656f51ea2bd3b52c762321))
(br 129
(br 137
(br 93
(k 7 12 0x912644ba74a716aa12d24e9aa95122509aa244a15aa3c12c7b2843f90e3dac596285313051e17ca10871ed621f54248b2c2d4c260a3ec2650a1418b52a4c14785a9428f61cac3096220c7b48886a94914588f45552ad0b10db618a8cd246522a4c12461ad1)
(br 101
(k 6 10 0x334b516a0a299669fc689aa0da274993fb3488ad68e7510d3687d4e88ad1daa4ac98a2447a659a9f0b5354d157932445555393128a6ac443555f29a3a442d45a839d156936c568e2354ec9)
(k 7 12 0x1a26aa0d5a7f08d5a51ea2a1a2d28f1fd0e27447d150d8287f1848d948ad326767b023d9a6ad545991e246aa23ed6ad3f81926d306c33b53a2c438e61d825d15064785699452a2b0d2744354a5693ab323c515158690d274be4b142424fd4555a3f5a22aa99668ecff2b)))
(br 101
(br 102
(k 6 10 0x26f47132a38444db47489cc585313462a3452b88ddc0d1529b50e11248c869a177210bb52c46be14ad125668c44a1c86522741b4fe731ea6891252a3d33630d54a52a13a994f84a91e9934576af)
(k 7 11 0x912d4194d5488894ea7c8aa22868b1324ca2c67a325126d2428a92252b4425247cad6a68844b2444ad42451ed157cc414a4ca426d21a916884c9b49164898c54265060e6f948c856af51228684ccac8a8bb98a568f4356a09144ac495a95ab09))
(br 89
(k 7 11 0x6d22242e6e94a449d15248a7242c7f1bc24616244feb1959294dc3fa455b3b1375294914b37568750919dab51e2b49dcae1a224ad2772b6ac2445456c86761ec324ad3fcee86245470ad9d9fc2461a6aa8b0b95bd46a8a53984de2a88a5763088c2e6e959ccea444b5937a5d8d2b9488b2ab0b2172b438b0c448ad543552ac92163fcae76cd)
(br 83
(k 6 9 0x29a9490e8b186bb1862227322ac33a9322737320d0f0b2624c522235925691111a88c56aa2b4988d18a94a7f41cec33439c25165d9553249e9a2bb10d52ab67743)
(br 71
(k 7 9 0x55506222254a98ac255b3b03dab4a6a0d5e1d5869dc2ca6a2a98868c559a2628a94d86262b54553d22aad84aec7a893669158494d4c4c10b53061620b0b529bc1b4b55162a60c26762ec5292160d245d98224d6a528bb509b5872b)
(br 155
(k 7 13 0x15a68d2d2b2ed0b1123287f68b34454c195873355123547356c24a588a88aa42689feee253772f8d543a4e561a27f2965f1cc9921e16f51ea528a52aa62424a55687a95b1515b3112a6888aa42953455aa53fcec436524f489344254fead9d8d10f54a95a1fa48995a34d11556cee1619a6511554ab42549132b4576af)
(k 6 11 0x242f533427ca956c241fc579d8b5345217a89566ca45749f2425f859265d9212d4fe143153061208d2f90b142909a27fbfdddeb0d1217a9158499ad5)))))))
(br 134
(k 6 9 0x2b6a715ab332c65abc9da6e1b4c14786d53b0d133d415550a0d0e16268a1d965788d1d4aa8d19ca1dea16268b0c90ab43d4af5692c90a367715)
(br 106
(k 6 10 0x9d94e162bb32475659b4508b19d92b88aa46690e2a4649b676b329a23295958f54e4ad119234db2b59c24a7a3211e932865621c4395d2967695658438ad9da9465b356721)
(br 78
(k 5 8 0x669eab3132196a53d4db2b1eaf9050c4e5644df2fd04fb2d9a4468b21)
(br 71
(k 6 8 0xc344cf53f44ad86899eb15166416570913e7c96654a7a88d144f966549f26896144457cd4265eaf92226195e7ab462a1521669956cd44462a60cae1337)
(k 7 11 0x569f254c4c89850a231354915445137c9a290a9ccb109509ea3359644e22b307ad342a626991673b9591110e4cbd5f268857b2c9f087265eaf906d0ea7f2450615e6d15e669fc9165b4466accca4acf9276cd08a9f543132bdfa14e65cd427d4e95aa4a28a98aa922b4cb9aace1337)))))))))
(br 87
(br 143
(br 129
(br 121
(br 101
(k 6 9 0x12d455212424793a6d1122254a2c4a51325895cdb45242408a5354dacd09d648b113d31a968aa7089a28da6aa5c5891229489408809634536969081649626acb52220a6d5a8c9252a9a94afb564327)
(br 77
(k 6 10 0xa2a5b3104ec84914b89d98851642798a82fa449084297e8b290be7940b241b54e93ad42ba4e484469025148f4c9b66251e2acd)
(k 7 12 0x23c47a5c618c32968e203473d8cd14a368c94896b271ea56a5d06242a12c48aa42ad314448da90b34ee2b44894ac522a5894ab522a26a629eb31454dac953c6c24482a03476296a284cd0cd2d521a9c9c97418ad2a450b24515521123d9ab3924a80d1522c507320cda5152144b34ee2b42968ac5122484da4eb2452ad54f0b28e314449fc66c84eeab)))
(br 85
(br 163
(k 7 11 0x44ccd12e33a541ecae33a8419d155099a9b23625cce19262c846898afd2d4484a2bf592a13d9dc528b5488c5334b5226028f0a5328916884714a67254254a5909fa48b46ce1a29729427e7a44895295a33124889295155099acb)
(k 7 10 0xafc041fb533db2414b3d08f62bd4122a5afb44ce2449f052a3d22d12b8448f69f0a6b14c33d9130115f448909faa13db24ef370c58099231465a7c1e4a962c04628fa0facb4eb264227d011124d9a2c97e89b23c68b2d2297))
(br 97
(br 130
(k 4 7 0xb1a443da4e3f49153ab410d3d9dd224b94ec9)
(br 148
(k 6 10 0x2942ba268f5b2722d50107352ab51efb1aa2556a56e421dc225475094d3e226021225aa4289568a764c6c5089c9dd8a14aa1688c58085a92289285920c5514d51aaa1489dd5a7b)
(k 7 9 0x12e245153bc6c2952256a3c42c6495afb978c92b46aa44f61f63da448a8fb90ab51f4d09129d1e0972952256a3e160d12b51f4712e12250d1cef4b3d8244aea112256a3c2952223592454a556a9c52824562629dc8f4bd7e3663)))
(br 133
(k 7 13 0x9b91e9312164996970cd4191e65a943d8418d66723ccb52880b14d12b48f49890a94489422d51e7b6ad3432cce23692a0c8f3252e3f46895a3389d27cf62449f274d16591f310f6478ad3d51b64a5ee2106294f26699c28a83629ec5296a8f1aa284911ed6227a672454a68b2e9a6328a5159215a4fad54214ec966a6423dfa20ca75a89f6589acfc65a7f450cba2cc59305)
(br 79
(k 7 11 0x93a0c415067b07b9bbec829212d4cd94a6c4253d2266e0b13260a6d2444d9132193b2c53531265f66584850664c6cfb12228489649aacb4bcbc28494b35064a5052845a9291030562942773d8b50d54a833a2652cd4d8915146ac8429a54448c6514fd829248a9fa129428cb45455924b521455aaa10ce529324f46531b359747)
(k 6 8 0x2c539065d356220ac532d4a91132ad102284da20498ca465c1450996992b850a6c509ea6d1254d89d65b452ec91292d6725683ec99539b59293))))))
(br 121
(br 134
(k 6 9 0x4ba44368f55152e25d4ea912ec92d46589faa46aa8ac93b8a916a65a954e0891dcaac93d52f2106aa0430a84b19d836b24cb4b846c90a333b64a048d996a12c54f15)
(k 7 11 0xc52d4cd4b42d2816696a2d60a42e032719a50c544b885a034d6299a8a83552e8320a3d5f6256167711b42cfb93885d14d52167ac6c809f72d3bb14858929dcf5888ab80b367ea909749e1642d0145485b558627f274556a1534fd124fcef0b0ee4b8c344c059a2847b0f58da8a893544b8fb7a8fb23d121568f355361aa972247dc54eecd5487dab4cb0fb42e4eb513665a0212ecb85b353f21))
(br 133
(br 104
(k 7 10 0x9126232cab9f90d4fd4b390cb4fb3436922224a59c851a7d9b27156528c3294ab2652230ca556865d1c2247d658eecd21b274f8939f498c9444922c564c8419b214e5125a4a71499ccdd0598864da44c8571dd57370ee53c167efd)
(br 134
(k 6 10 0x2c44494a4ba44a2aa4cb14e48a725152ec9101368809dd1252ad42b43ba8c5694a8f4895227d96495052729164880a2430d12534f67727d6b2714a13e7b0cb9394e56a94494d564a5cc625d5721)
(k 7 11 0x48d14b5334314cb488a15a8ab66c6c225925a95a16a575099afd0cd409aa3d91e28a48a5e3622280d1452a3c2333b41506569056299b1b9faa461932559532771b202ab62919186776a86330cd50cf390776a957016686ab0d5a1dcad091288489464a354a3a96761dd0155b146a94a558771265299d0680b35520ee4bc6c65a74324b5508cb66a642544b912c53b8c53346299a9765aad3f21)))
(k 7 12 0x9c992d115a8098a6693b23a80b355259d3b1158e9935368a4c9492222477809011154091e3b9455a22a4be433b4155215d3f27f2710548a5c11e4ac563a0a18acdc9556894a8c9123d927768b0c101969fa91629393f5921426d1ed6a49d39095315224ecb5a21ec6489162a2493a942458a97908fd4844de2a0ee7b5a997534c8978125fa65b46a69723612b1b68c9e0a9f))))
(br 129
(br 90
(br 124
(k 6 10 0x97a1e9f1b29f0b2768d8871ea831ec51535226028f85cdc618d61dcf71312664a764a43bc6c226028f61bec4993e9b)
(k 7 11 0xaf2954d369f1064d83ed22c34ec899974729a264bea9a9165c2cee7b0438f73732e1642cfb16b35c4d861626f10d48a0279a1c5390e930877db0d2a891f6a509d27b1b58844c452642cfb26d3e216cb126a7648c31968727629c66b2e173f1961128f6188f132cb85cc60229c479114853a6ab2de66d))
(br 144
(br 101
(k 6 10 0x324d51927b0fa6aaa653eb63145292944b343b94a5a4f6d5a3a7c9884494a4cb34c9a2a1a10ea510e9e891264ef696ac2c4c8675294d4c5921254f52e52da5aaf3)
(k 7 12 0x488912b542224f28f619ac1926a9dcc389a76ad9ec86ad2adc2c14b0d14b41538afb0e2615f47b0d3b9baec50c3e5772f4986aa65294f9e69b03dab526668931ecf96482b54a4fb144faec5ae6229df2c9193299793b064a2429676ad408a50f2ad47d144a98a52ca586fb))
(br 72
(br 162
(k 7 12 0x14aad126d110b44d1e4db54688d12b4569ec56887ad9ac6895abb898238ef29414d17d86b1371ad4ad10318d68152ab54ec312644d4d27737618fb26c7da27294f8f579830c7b47cde16c521618a7b186bb8989f252c5345f656d254343dc4d3629e7aa050d1a2408dac51e685a754ec90b1324d5438bb2024c6261de23474f9e608932ac47a8971eceed524a86b2616cb)
(br 180
(k 7 12 0x216a719284d0ccb14a61a3c61844c267620c7b10e40b2c68a3e173709f3b9360a6a7618a3a1c92c2d961ec4494a82b0d5a1f29310b4ee4a82b0da224c9bcec7aa170514ef362865a7c813444f8da26d0230da32d64c6c42d965350521682b458620a319f5930d06b4ed0b618c321c9c9ed76325361772f25aa6b0e262ed4710f2f0773d90f0b3cd96d5)
(k 7 11 0x1aa4161a3d4a53550520ac9131368d53d8d152b2d3b5126a30cf392929aa861bed438288d24ac97c9054bc53ab6c38683594a324bf0556c14a8faf90e3d69b370a5328ee354c97a8a568b2e1739216439125284795b5390b65a967250d1332c56cdc65b569a0ca8293761ab4c598c24538871dc4ea6d7613b4d3cd96204369f31b6494d414f362841636c3689131f29b27ea6b2dab2d)))
(br 54
(br 162
(k 7 10 0x995db44c50835d996b12264bcf365b24808544cab14f9e60f2cb26c1955165ac449b457610585a9c4c60a86b2cd164a744f9112d2d14c8cb3454a09965c2c64a02c32522057632cae9f50b34a389b4f9e6316020ee4d97414b4192a022c4a1405f34f1369f43576a9)
(k 7 11 0x5dcdc65c6c284992c576d111e4d996d510258b14142830c643a16cb29e3686b2453846e0a9f404f36288f29e4f9f252c6c4db550d5daa420279b2d623cd012244ee0279ac58b09065c962214b094093b0bb27d970b9b89b20288b2daacd))
(k 7 10 0x5689f2058a11252b2d622b4a16486497693176c368a144f8c32049f2254208965a7ca7912813454acd1622049f668a71264bab5923247a9123bc2c588a79eb3140bcc2c4ca163313b88144a7d963249368a74186a77c94a23ca711e53d3c6698a773d4ad408973e44bb0ca53e8513cc2968280b3442d4e415017db0d12a9)))))
(br 121
(k 6 8 0x10b404629155abec62898c25156ab2c4541b5155da173f7daa44f96a649761aa52aed4e2941de16d5142859aa9f6593f27c5249f8aca5f721)
(br 125
(br 79
(k 7 12 0x1f3692d5211325ac6c314d15dd1490ca45a87c96a998da531926a1774568c144566e15cbb4389a9a31b8286283ba15a2a3050992856898a56d145298a56c845094a0aea17cad652c31a2314d13d4cb26a34596911f2b59b890ab443b1462b2e8b0b)
(br 104
(k 6 9 0x3267f290c98a8c982cec8a894c651b97a4c1dd320cd4c90e779bc2c8d8a32249120a246529721c5d8ae2550e8f9f88a94485a1c82c6c4ee2a82d1436939428f948ca4eec3)
(k 7 11 0x2529342c568873b8ad94b0c30e362eca2b0e2a454a53152f42c1de6ec39084895a5dcbc90899a2c2c43881a2853c1636c39faa40ee40b262a8c843b2464c665e4f489192f50afd1532102479459277859194a42d6531b27246c8f5d8a710a5aa3d933f1014766e18a8123d1b28812280ad51f4546d0e202b5949dd86f9)))
(br 101
(k 7 10 0x438eed51328287d20a812128a995622458a089849ea81668a2b34328ee9d90a7c3188aac53e3244fd22b129458a7e7a325ea20ac92be2d69a8aac4ef0d121176cd0875d993154c85190e0c7694ec55621023e90f1d13a9090d4dd0e8310e915289d16928d9a90a2442848cdc42c350e82a946693a195554154690c553ed1)
(br 137
(k 7 12 0x434d121a2b64268c542c4b532429b4929b2140ab61a1928f20264a245d86364bd5f21ea448d5569ec8f54886a8da33f132438cd07b9fb55524dda22d49d08728a995ac04bb11513b4531b2433443932b580976244174b5af98d92d57c8c929b0520287869dc2628ada5a20ca449ea628c95697c13321569de8a1ea455a21ddf2670c9334b5314ad3d66a7c9ee6e1a2a31056497c82946324b53d9de1a9f)
(br 83
(br 173
(k 6 9 0xa91930d0893d6721127a94592f91925685a992f97a98c145264c8c66689d64b442b4b53261a3d44f5aa3d56a9127a449eac97c890ab4569aa62a455207e3793743a0cad24437b25a33f)
(k 7 10 0x2a60c6439ddab2111512731a9b446486898d4aa685290e40aec68a42c98ac343789921cee54cc6f90a93e4c63583b1ac869a2a337835522f5202489ad0f3f29ea69128a844d147a9b488a467e15ac32c448a2ac91ea21d1252ad61a334b12441dd2219d62b518a668772256b012761eab531b25f2274499327914a7cd5c3344caecc9b49b4324a59ca45a337))
(k 7 10 0x5acf48919af516aad0e64487b4f8ad10e7b9faa4455921ed6a18ca6ccc910f6b556c342d4c53b85127e87448b5325eaf926648a3618c8733b44324c33b945244b59f82455ac3122c907b3bad61a0913bad41dc895ac04244b516af531b25f22a45dc544994a4e952491765b0a945576649b4438c931a45a28f))))))))
(br 129
(br 97
(br 121
(k 7 14 0x23485304a9244209ea5a5a22050d469b448436a14a924515304a6254c9314a5454125a2852a4989374854a91037a24da48b04771b1a2294c518b45488d12b4a5909521ac908a1369227360c2c36868a14912b88a94a750f26090a306823065a5f40a6c2b4c59894a8a824cc4a54550a1ea52c8582272a50d637b046895d22ab)
(br 85
(k 6 9 0x15a792149110a1926f48a240a2793055a2559215d223f19a10a9f609a20be359e435a155a334d12b46695a295a33d48a3c2b4c516e8e60c3c8b648d4d371b)
(br 141
(k 7 13 0xb111536b24a50a53c91554922ad079214a92446d448318e6c54b9395289a94c7316c96a7a9a9b5821b4c127a8ad1c449922b2325eb6960cd46486d60d06e27512240539628a54059a214809e43154a91568569e4911126d64827d4a5725a3a8a15052d4fa02649b583290573a8792a4913055a3044b53521b453aa459305)
(k 7 11 0x7d8912b49fa68a2c2ca3bec2853ea294cea828fb42c7d8ad8589132490ab4a34d11226c80c2ca67540860d2c404a660860a1466a44ae9b94d5c399291d5021d5361d54529a810db0d85875224f54e4ad0c1324ada68ad30652817dcbc609220da9168891569010519ea447e922d110a144f248ab45295a1b43d6d3613aa0ac1858914044f83aa0a6d4489f7ab0460ab5f68f))))
(br 121
(br 122
(k 7 12 0xd142842c8b055a2a6e625f1364589f3268a6d2952254b1437926558a0a6cab919218a8a14854ab521653c5a8db4186896d3e3621a6d12236a05921427317c4e5315047939c2c8b0da3ca6d3e24498a82909e4506421d522d1559392d282cc54ac1)
(k 7 11 0x314649624fb0429e689b58a31535415830b07e3053ecb1295a92e4a48296ac92c48da529f6085592215cad4eb2413e4088164a44be1a32d36b144f8ad3144f9b4bec198a6c629694158231442e424c60ac12d64ea5))
(br 85
(br 102
(k 5 8 0x344aec10851e47560a7c5289f24583470ee26e461dd8301099255ea4d833a165f304eec9)
(k 7 12 0x609a2910c11e58aad0c11e4b62b4954891b55d6a18acb91a8e30521244304ce1829f65c8e4a9b0c13e9225287d3b87e9f4912951b1304f9e4950ea8913e3aa6c42d4744a46912956a0f30b07326e8e85a5ca51961e537236284587548a3c56a958309242484f23893e2350b27c5748875216a0ab415ea60af530cf0b68902910be899369f608529827524240840c2d82ad27d8a07dabb04911228dad592f5))
(br 133
(br 102
(k 4 6 0x32451d4a2d4c12753f4d14a99)
(k 7 13 0x6293d4d5827518a5a93e58d34568da9916a0a69f24d830518a6096a6895a4ca0a3144858a6096a304916895b4d15a9915b0593a944f9221261dd3d4f9cc2449f29a956a1228f20a4153e415624c9cc56a958a1d5050ea8293e8f15aa560c2413e4c993454e41b6622952309628911429f20ac90a14f922a55a8911d5052a6869bcc91060fd22568ea82a4c4356a505693a92782a7d82f5))
(br 79
(br 145
(k 6 8 0x6098a2b4898493166846d5dea8b13262962948c1868f5324c140a6c60862982814da1240494b059acb)
(br 169
(k 7 12 0x44c6ccb0ad459318d98a15a2da36751162dc1582314c165c2432e9e4484c4b6c156a94415826482fb144a542b525a1cc5b82b06363142fad43aa0ac17dbd426329458b512794b06360b6c165b341b4751c56a4158210560a04f22045a9d45a90d2058305528cd122388911c4ae52ad45298a5a9212d64e1b47966b06529b)
(k 7 10 0x324cd0b51ea66b24da126b5196244814db14bf311ea6691b150fb26d6a4158aa51f62968d9cc9bc18fb20a94a6d26c11f649d960cea519a2754a5b093b0636730e69bc18335128a94b1b1222d5ea244b552bec4894a66b2cc747)))
(k 7 10 0x669ac5290166b2c4e4ad529629b056d6d16424cd35866a2c3d582669acce2b51e18a66a45012b43cb244a5826499d3611b4b1829b14a948ea26cf55a9091f6f52529b62ce44d9ea84ab440860a44b51f66d7a92966b265e93))))))
(br 121
(br 144
(k 7 11 0xb513ec104f9ab155a9016081e602c9306629b1391cd1510b4fc9d6a03c93ebf0d08b9da4f0b60a9424f112729ea7d4a13f458a846e6e296761f49327e830d60bd45092249d1511252a2a9f2455a22a6d1222250d454da95648294db0b0a536c35a2294d1101454ea50d4a9f60860cec2249a30515354ef450fb4b9828abd552c3)
(k 7 12 0x122c52d48d90132d0b20b1b93a2a49c93c1652c118a3d58225c8db051561aa45a85152e9112ea9618b5528792945a67a13e5f4ee72f5608c104fce582f514258982c38ac34315ea5290521b391454baa5861454293b529697ac342b33d4d53b515862b2b4cf43acd5eb05608619530542cb4a3a11b48a7c3689f489cc7aa164c50b528914fa060ac1938c111b93a44628ab60bd4558c18db0e5ad1))
(br 133
(br 104
(k 7 13 0xcd1464884fc96d213e49a460ac12726698236864c951d29b3948cdc9c9830d054922c318662bd44e922a59c9252b41253ab0c4f5353a8f2f5b4a7c529eb3960848a94c14e59b1b0324da609a48d982314db310ea54a45861d4c53049d09160aad9a334c127cad19a6099c1d5821cd222ad9a9352c84629822146d304ab0da60c6d8626460c6c60aad9afd)
(br 144
(br 82
(k 6 10 0x628a647a2c953541231962d1c1aa8cb152a19cc50a6c145ce423d1914d6a27b47232c514746ca6c10a647b0cea9f12a1e53e2447927d8a2828b27d82ad)
(k 7 11 0x448ab4bb24c5156c116a1e4991264c9562ac9939a5d8a2ac3aa7d83090ab5a8d524c9f13f4f9aa6d1aa9762855a2c9f60a442d4c14f93211260a7e3627d3a6a8c912a9727a4fb0556cd12260835522c51566ab344899a3550d36b2448ab52a0773aa044b9824ec759fc6d0d077489199fb5552152a68ea6d1925499a891560ad3c943453ab053ec3))
(br 134
(k 7 10 0x304528b5648c926a9ea7c5493f3960bd4528c914b394893f54864a733f14582a7d82c303b9aa56a443b8774b912a96182547722672916489c939272f54fa956a2c4930a5b48f564a0a810f52b54a49a2c82a7d8327)
(k 7 11 0x9ca44b50856195d4e5eac1182cd0629626d225226696a2d45a91d3d6d27516a3d68a5151b48c1583270c92d4c1488ad305862843ab059afd1225a99a20282d14d56191323d820754158697306361116aa8c20a9f629828f09927cb5305ea27c996693b14648c64569230561c6e7ea9))))
(k 7 12 0x454c11ea3045a982ad325019dc84809394059a46c8f648809e4915692d1193d4c68292f1b147150c64ece622a631828a9d5032115a15a7ac6e8e54c8ad1cea9da0b3f54b0c314c1183537a875415862d46296a4b4fd2a5866d122648852a5868913628587159a85a982f51eb2f1921e55a5492960a5e2b4910e6569014e5151cceac147b0e429f)))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 116 (by decide) [105, 118] [103] (by decide) OMA.W315FirstRed.r_bits116 OMA.W315FirstRed.b_bits116
      OMA.W315FirstRed.closed116 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
