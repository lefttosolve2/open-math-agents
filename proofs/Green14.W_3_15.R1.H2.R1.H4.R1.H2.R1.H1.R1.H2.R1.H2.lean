import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H1.R1.H2.R1.H2`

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

def rootR113 : Nat := 0x20400001000000000000000000000
def rootB113 : Nat := 0x200000000000000000000000001f011000000000000000000000000

lemma r_bits113 : ∀ x : Fin 218, Bit rootR113 x.val → x.val = 113 ∨ x.val ∈ ([106, 84] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits113 : ∀ x : Fin 218, Bit rootB113 x.val → (108 ≤ x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([100, 96] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed113 : ClosedState 218 (rootR113, rootB113) :=
(br 132
(br 90
(br 104
(br 86
(br 58
(k 6 10 0x3facca70e6b729a73a7c659ce8b1ce538e74fa6c4f99e738e9514679a4d79182cccf34c146bbdce97f96e971ce172f725d963a4e713b48cbef728aff538735b8ff1e71317239c159e93)
(br 148
(k 7 10 0x26cb70e6931133d8d617dae29c3fb3c2fb5cb28d1ce33c679eecb3d87b9ec44cf73d9647ba06398cb3f9756e3dca705f2eadc40cb2cf49a447392e26d4e6785d25d6e09b3f916e74f9c429d3633d2e2cc971cea701d9cd46cf468f75b8f71ef3f16f1f1ce5b9fc819133f9073ed0339b3d2669)
(k 7 11 0x4b8f33dd4e5b99e1ec414f6cf27c7ba0ab78f88bbdcb76583c8e29f2dc26c5f8d94d4163e919edce1fc7b0fecf19426c726d1052fa3e1eef3414fe679a527510ff122e7122cf1c8970b8a067b22e5260a7f2ea456e1fc48dae38b9d3e14e5bced0524682b3c7f8ff9d99e829b52639cff29ccf1fe9712eb7276262a6bfe0a3fd0567a4cd315)))
(br 126
(br 88
(k 6 9 0xa7232ff0931317fa2d4e1063bbfd2e691964b93e1e685c3c8c8d2ff539711233cc64695b828eb68910d539968b0e2970cb1c4ba8f679cc48c4b89f96bcdee0979da9c9cb2dfe9b)
(k 7 11 0x4152223ca7919d652c87a468fd551a27cd73286bbcc8cbfc7ba4c75a469f2dc6b9f625c938f88d24e26cf26d947b9ae44c9bc859e35c5bb3e1613e5b99f1309f839555959f213de462b247ecaa6c84f77f931829d41265b947679ccd796879a4e6a0a3679fe8d0a3679ec6ba26ab1136badca229c1ce4e8fadccf21e7f893414a367d6c3fcf65b9fc2459eab05bc4e167fb5eb289))
(br 134
(br 127
(k 7 11 0x65cd43a8bb32c4b9773b3cc91a1ecfa8c840da3ab2c879ae3ab9c724e5350d791875246d773d34a21c44693443ce73d92646a24919274ee3275acba44ee6a47e9a32e1e32dcef7067d1c5b9c86935c35de622ccb67df6a21773b0cb3bc5c6bb3e6a25c8cab69189f29dd616e754bcec539ae4bbcc458694bb3eb2b1)
(br 115
(k 7 9 0xa723e9ba39d4749ee9123646c8d9c5f67ba7d0f13621eab33ce28983a94a9726c87a3d9645d0f48c33e729ac6d4ef325222c7312e8e29cb326e465b8a710a38ac44292746ce248d2746d1ae944e6ad7)
(k 7 11 0x33c19f1f32e1eeb1ae35d6e17c71678b751bec1fc8fb5d3e4eccb2ec20d4b4b0e2fb5bbdc539265b93b4f9562369f2adae33c96b5df61570f14e89b3c0eeab0e29f8fb5dd72325a33c8ccec2c69a89c7c4789767b2dd625a65c3def1714a3dc5392ecf9d853c3cf714b0716623d5610a8f5893ed714e5282252eb16bb3e5a4fcf7226cf4983fbdc2951e4bc3c4bb3d96f3)))
(br 150
(br 38
(k 6 8 0x73a2e48d176bba46b9ce4f8d75b845ac59efb176739265b8b91769b4f894c8daef714e24ca53f93e6788d12e599fc5196653b3c4ba7daef3)
(br 70
(k 6 9 0x2dce66b8738b6d72fa3c5b86d6ba0c6ba9c7b8cf39cf75c85dadccf398e93dd1742c74946e72262dbcdae8921e519377ba261e643df6a30a717cd783bdeab29)
(br 46
(k 7 11 0xe748cccf61e66ba3c9336cfc5395b2ad1e6bc8c28df616f2345dd245dee27cbb82c54498d741ccf358f7a384f99e839ac8f35c26c652f97238beeda1e67db3c29def07aaca435d3e5392629ccf4593614f071e6cf2942ecfb2fb5c658be790bb3ccd79f8ab0b6d7918f32ecd7839c51eb1)
(k 6 9 0x79a9ccf097679ec4792eab1ae4d8ab478ab156679aeb14bc8c1e6cf519ee58a941d28f28daeb70cf9590627ee73dc94b3de693))))
(br 70
(br 166
(br 38
(k 6 9 0x1ad9ef31665dbfc799764f96e3ad4f130d733dd60e6cf35de61cdcea30eb539233fd7648cff6bbdc5393e52820e96b73990310b5bc7c2ce1645b9daee9)
(k 7 15 0x3cd054646bb9c3ddcf5122419e737989bbcc47e52eb518eb24c6ba2f031123ab9dd2246751ae8912673a068fca5ef550ff538f71d2829eeff3b82425994f1b44ca5c9de6cf41c74a0aff1fe1a5e65bbdd2627eeb246f7242ff8f8d733c82adc6b9ee82bfe0725))
(br 182
(k 7 10 0x1ff451663de53350d7749ee8b9e682d243cd29839377b90526eeb20a89bcd9e20b451e72720b1920b257fa4c4959e0b79bd162e20b257f8d72dccf94c0c899139488da530528c3b9af13a285ca7c44ce6f304d156897488951b5e6ae7)
(k 6 10 0x2467f87389639bccff9084ee3695bcc2266f1751d14499ce449374acd71073fcf79d8d773cc4749ef4926cd47f8f79d8d7559e61fe7bd7ccf3cc9a1ef232beff1d30b3a8a31fee93dd1325)))
(k 6 9 0x67bac81b9cf720a29ccb749eeff0cf758b739dd27fce422ea55b8932ddee32cb77fa0c7394e1ce9b294fe26cab24ca54783dd26a732dfe28c9723c3593f51a4d9ef30a325c9b137235895623d6ed7))))))
(br 86
(br 72
(br 103
(k 7 9 0x2dcfecb11f41e5b293b476996818ed40ccb3f91e0d22dd96735383fd849494176d5440cbe27c7d3120e3b4ce6b49c4c3ccfb2d88f0e61acd2978f85d089a4ade067389ba3f2513f8aa5244cc4988d68fd252705)
(br 91
(k 6 10 0x4a4a6a1aed0eb3e4c68a94d4ed17768933e4e711f0394c4c348590fe670fe419a471948225967b20e2ef70e68b91512e3dbb42aa24c6e91154a63e17c7f3fc7dc7d265260652447cbe38cfdcf05)
(k 7 12 0x1e63cd152be73ca526f70206633f434be1749974aec48e528a87b4989fbcd2965b0c0b67b5da3c3dcf61e613c7f94bdd26970e75d87f61b5c349ce4ec79b2c829da3de2ae740873c1482cfc829127687394c3c65bfd26a7)))
(br 64
(br 118
(k 6 9 0xd733c9f0a735ccf95a3e73a8c7393716d9e33ca735e9a08396d9e931aee7a0c4c8f8a735ca689391a82cf868d724648cd3a6b3e9321)
(br 138
(k 7 11 0x11eb714647b3cd70a36791317c835b94e6914e5b8a74dc3ce4e9bb34988eb9bc14799d713678278ff4b34c4f8ff372c2b8d35ee931ee35ccf2de92a08b71ee17c639bbfd17b0c0c27c89a6e525134dd262626523d46cf6688b22e79a8daee7)
(br 68
(k 6 10 0x146cf19a1b54e5b8519057594c899461b59b5b67a4c1cd6e28d9e3fb2c4987f539460dacf0cf36a8d9ae705f47873a0a66a4c8f28d9e20a735bc0c147355060602d8966d9aa8dced7)
(k 7 11 0x1ae6796e33d4617d1e4fc7c4f90f539055b899414f37b8a312779b34a4c159e931867987324d4e5b882a4ca367b2c519ee28ccb11b49946cf668cd3de6a82b9c29cd739d162e47317ce74f8a70f7619b45396eeb2cc5c8e76687f12cca40cd6cf0eb39e26668b9262cf8297140c7f7b97d2675))))
(br 56
(k 7 11 0x1d43dcfe1fecb0f79fb9c1059fb9cfea73da6c1233fd963edcea73da2c334e71154a4ba39d2991b2c7687323eff8299acf3d87b3ac23ecf829cd6e970d713548dee7fb0cbb3f891b2d2e19a9767a641cc9b3f8eb418d31fe25e52d712ecf8187b22dce9f)
(k 7 10 0x3dd06654c87f16e48d173fbdcd3510fe4f88f5b9054987fa0c7b9fe7f4c83dd866b9fc85a2e7f9cd1b150619ae1cdfe5bc7ce7468eb0e6ff1ee8299ef949a2416f1f09733d325bb2c7b879c1ccf398f3196f73fa4ea23e4b31135251a44d373f9493cb3ddb21))))
(br 92
(br 64
(br 118
(k 6 9 0x126cf19e9f21e7f9ae7384f9ced78fa8c799171464fc7ce76b859db487a2e8d8d720687ace5611b33d063f5567b341dce76b835ccf8cd846b9ce29c93a369367d06ab13)
(br 102
(k 6 12 0x8951b9c7f9e621ee73cd96971e61dcf3036cd512e751b5c6b9034590f3cc73b5d2e2723f42287aa3bee929599d0f1f692a5649e923ed2ef349b3c39e628f8d639dae9f)
(k 7 11 0x9f2144bb2c7b8a739e0a29b213dea2093a6bdc23f6da0a6305448f75b62a8d14653873a8cf74b8e74f89f29c20c73c3c4c5cebb828a72edee891ef15468a728c41d9e930e75d8d624ce77da7cbb2d149909133dc42cff276e7518e77b99e82cc512fd)))
(br 72
(br 118
(k 5 7 0x539ae7399e35c3db3ce7a0d5439e8a1573f40ca2b9eda45cd707b9fb9eaae9)
(k 7 12 0x398f9243233f8e73d8e735c49a7ca733cea12e7b07f4b99eab1ce9f27e7c99e83a4e532d0fe4f92e429ce25ca727c79a0a89b3c1ecbe3bb9e8e33ca71ae12e6b6796c539ae1ef374853e679dc53b9e46242818ef257f8e71569727c164ee3aa9c9285517441b694d8992555642cf49a347f92b91a422ac93448499cf6d2472107f558774f85d0fe6549bde52fd))
(br 56
(k 7 9 0x19f133dc334f6a70749fdce53a6c4b5da3d86683a9dddad75582827535e06cd67a2c32d061fa66c8c5d21e6b8d743dd2ed5594a970f73b87ba527f73929097949747f9ee4592e4d96890a5ca1a626b84d8f8919fdcf297e847ce740e5247cd7a0c4c20f0339d1fa0ba5da9f)
(br 144
(k 5 8 0x9b25c20c4d36a7c33d0a930a748cb31e69733eca1f279d54cd09a92d36a28d)
(br 152
(k 6 9 0x1ae1ee7f9dce74f9fc9185dcb5fe459d4518ab7e8739ed9a891ae35d9e7f87f0ff6ba5c35a7e3e3f4cd4144dd3e48daee90aba3a46f70f76bbfcee1664d5570f156d727cb59fe7baedce8d)
(k 7 12 0x739fe752ec7499a9ba9a9f06b4f8cd3a4f69709f669da3fc7fb341ddae3359eed3aa2c7b86b9cea319e6bc4dda266b319e50dce7b66a246b8d76792b7f84dcd69f0d6971566b92e5b8f867b5c970d61adae9ba7e061ef49096a9ad76193ee92563a4f7838d720e9ba7ccf3fe0620e9f35c91bdceda48ab27c7bc8ced3fe3f6d23e19eed898d7749237bd54ee8d))))))
(br 116
(br 88
(br 118
(k 6 11 0x25c9f20e8f0bb3882aa441ce3e8344adc86a7e21e4f9dc6d224858b93625b1748a9c448479227721576d7)
(br 134
(k 7 11 0xeaff0db3521e6ba2e1dc269cc651d4659b5ce20c27e654794ecb7fd8c35c319cc9a2468f35ce71cecb3287399723112b73a8b71cea7106d732cdb4d1ae739472dccb29cd77f96c4288f658a727c4fa06e7196ff08f26adce60f365a3d4a45cf3196ff17679a8ee74d8e73fc47addae71)
(k 6 11 0xa727c93112418836badc24d4e5bb2c25c4acbb7fadc799077f85d9c56e8f1ce4fd6ecb0ff9f8cb56e2ea7399171ec7517625de6710ff5393e6d4d82ae467faedaf2d)))
(br 72
(k 7 10 0x14f178acb41d54e8d1173fcb61972390915545323fd0324629dfe7714ee732c8aaa299a688945473a1ef30b61ce71a8c8c1d512ffacc348f89f25ad70be89b9d364b4e7214899dd1e1fec3099d36264ad1740e6e4ad274dee2b74493b12d93add0d25b174854eed)
(br 56
(br 118
(k 7 12 0x73d34ead729c6b9ce9b0b3558e73da3c9f0a6c7ce7b88b7524a29713e26cb3738a4a9ae76ba645593e4acbb27c13323a4b5d0f3b849d36bb1564cb5dcf5124e25c95adcd727e3e2de0635c91a364b10f4792f531ae5dc9dce21e5d9ec9584bd25aec30d72ed1eb70bb838bb6b8d787aac3d94a4ba7cef41)
(br 102
(k 6 11 0x1e6cb136e716643c282f73d94af36591555a3c4b4ff0eb1f618e75587b8a593a1ef365a5c112e787a9c1dd56d7)
(br 134
(k 7 11 0xe713f230f64fcec919fe4ae76630d791aac73bceb20cb7fd2d0f06bd24ee1fcab35e3e2dcab65c8ca68bb35e6ae7288918bb7fc7c43dee7fb2c5db9d33511fe9589f25c9b0e52ed6e55a3e3e2949b35dce2dca509723d4a4d658b718620c976b937233a8418b739d76a50960eec37f8975b9d51341)
(k 6 9 0x14a5b8f69714a5ba3c258eb26cee9f11f39d3e6bc548909b3a91522451d3645cff6b9d66225c9f1ae3d9568904f9ae8b0ff3ba4e9761825a4e7f4d9d6832d))))
(br 144
(br 40
(k 7 11 0x33453a34a69473cca494e65c8c9294e65bfe1a32c53b9d9b510d74c8b3618d70daa74f9346b9ce25dfe11a4b93f232dc969ceff538e751c4fc8cff4d9d473861a15ae39cd74d8429cf0d16e6bc4c4d478429ec4592e752354eed)
(k 6 10 0x25a6689729cb346d941ce9f13e798cb87a4c8da6865926f313b4189326596ff8688d053b9d3e4d5255347fbcd266d66d445385da3c4cb5c4991aa7918930e76ba6473a3566ed))
(br 152
(k 7 12 0xd746c541ddd659895a4c878a72dd066ba3513411ae66a6432c9b3f89f35d1e3a83dcff9d8b727e926b9dc6b8d75b872add1f1f29a6bb9d1a2346b96f150ff45cd75386bbfd6639d1748cff4d9d443cd74ae4645d2b35d6e2ed2b16e46b5dfe8996827cd729e2e771131f32c52a8e26ca72262e9ab9d9a51)
(br 68
(k 6 10 0x1870718655b5c6b90750d4eff22e7ba0e7f8af96f131af07969dc35cb6156d729ab78993f9bc7c7f83fc4c76cdd6f0305f8690f35dda1ed9ae70753cd9acb)
(k 7 9 0x2d96653a344de3e21a5f29dce1b5975112e0ee8d5386b9fe8d5981e56ed708d5356e730cb25c6ba6a951e4d12e22c919fe975986b9fe5b22c2d92e459354e4342fa2665995367512e1493bb5d1a176e735d361164b9d48d5382da346b96e73c4ca712b5b9351eed)))))))
(br 134
(br 56
(br 88
(k 7 15 0x1cd9e97176b70960739ce0675a7c81b94f36792b206e55b8735da3c3fc5b9febb01ed7c997fc3c6794af347b2c459963fc97348cf21ee70e74bbfd9a1f6799fe769447996e7f8f33959e33d3e4d39a9c558e58b9e62edce39ce53cdfe40c7705145b9d3e9b0e75393e33d2e33c2464b42d2426cb43ed6e33dff03156e74791f12373a3c9f3fd36d7)
(br 102
(k 6 9 0x19e6bbec87c5c538a732cab878a726cab6bb9c4b5413a8cf27665a9c4b5413aa5e5639ccb878a09d4996bbfc838d796847aac91b3dce1157ba3c7b84d1d67e87a5d96f3)
(br 123
(k 7 13 0x3b996c313f32d861fc8f4ad0f799ce1ecab27c65b0e6a35c8f2529fa392c659ae32d868113e3ccfe39c9f6989f5d879a1e9722e739e68f65a94539064f91e1568fa394b3ed1795adc26ca71e6cb08b23dd64b88352936a23a88112d3ad6447dce818c33bd05122ecf335e2aff)
(k 7 11 0x7f264295ce6baacb720e369d628ee74d9296ba7c33e4673891b9c12d970f2468799629cd773b3de61969d9e66789b512b2757f90f2b2a0a9aff2928fb5c27b9c4794e43d4947ce76bb3ddb210cf7e91729cd7089ab99623daeb714e48d1ecf758d733de627cd719ef37380cf9fc8e9247d3b39c6796e6b9ae53611ce39e4623d9f2111f6b88fa068f678cf73d05db13))))
(br 68
(br 89
(k 5 6 0x988ff33c45d4ee740a8c5387535e6224acf35d02cd)
(br 45
(k 7 12 0x11f739ae205fe204a5102d767a8c30dae738a325a73cc429ca33a8ce7988f1563a902a36bd059f130ff03aa8c9729e82cf288d70fb959033a91b44de66bb3d02cd0f36b91f1ae8f738d729dfe3fc14639d1dce918a77f9d491b944bbcc39c95bccff518ff53b5d9eb1)
(k 7 13 0x1d4f3066b3d16d70bebb73a04538f32adae14e6ba15036781cd4e570ea5f73ac43fe621ccd74082ad1f7e89176a06b726210682cf131428ab8fa06d726248b9e264cd1f0ff39d76879af311ae812a6938c33fcee8192649dce917b8d71ee76a066badc338ca3a89b35cda2ecbee71e673a065284bc6cab6bb3d634d)))
(br 44
(br 144
(k 6 8 0x39dfe3fd36750d74794e32ca7918a75b8b748c32e465b8cb29d270748ca47fa1e73887a3ca79f8a4b5ce7918d729d9eed)
(k 7 11 0x9b136cb0be4d8ff658ff53a8c534e72f82f9dd3626c8f6594ef708d5383bbdce74d8f72dc81b5c76d1d1f131ce499fe45c1d5967db9c65bfc35c65b3c47addd7130a54d4cb26ae7b183fd970f136e7a6bdccd28cc4799d635ce78a86b5346b9cf41768ff5342dd965385ba3c8329c5b8932dcfecba6ca5ee91))
(br 88
(k 7 11 0xab27c7f99ecb12e6b8671ce7fc853e9b10748d561d7173cc9da3e81bfd7614a6b8e69728c739ca16cfb6bc0c729aeeb67833e0616d21ad8818cbfc75a0655bdc79b9d968f0eb918813ae2e43cfb739e63cceb35c9723c81678cf0b73b102cb24291b9dfea7)
(br 144
(k 6 9 0x1964f99f232a226c7ba9cea94b9c658cb7b9ae27c8f4fdce29c25b2e1e27e539cc73b5d9ef309310699144929066594e81246a229ceaff)
(k 7 11 0x22a771fd490d239c479aef7455321cebb27c7fb5c7b8d710acf39e268f1463fdee66a9cb328cc4166cda4859b36621ae3356653d062a1aea311e21f4d658eb35d4ef707d9e6cf47847bcd963cd66cda8a048b94e1d7236b9ce32c61ca517196e714e65bfc1cf299888f10a3b9268327673926a72c6799291de1ecba8d35ee91))))))
(br 140
(br 56
(br 102
(k 6 10 0x59bfc8f12d7fa9ca6b3c29c8fa5a977f87d87f9de068b0ea53a5c4163e81a3d9f2b11e156ed3fd2e19eed8f847bfd970f2167f91f40d9e0973bbb556d7)
(k 7 11 0x6b9e7131e70513e6b9e6b104fc1c58c3cd7799211578b85d9af711af599f86b9773583ac5ff2d14767865b3de6242799cacf9189fc1426c844789fa3d9667ac5fefd19e6b85d96e8f29c7facc9184d4b966d708b5991e6bb3e420ee9f33c67932408ab33e828f0ab4793e42a5ad7898a716f1f0eb5da3c7588f5db5d62ed))
(br 68
(k 7 12 0xfd3fc33cbb468737e847a9cb735c32d4e478769cc76bad26cf89867a945b8cb7f8a6a4c5b1facb679cc8b9e667b5d46810673cd965d92e22e79c3c479fa20c7566bfd4e098935fe3fd3f7e9da730a31ce3e7f976a55b815dff2d1fecd0b731bb5ae1034fc4b19dfe798f3146ff6bcb4878cefd0ff3392325aff3a8ff6bb359eb1)
(k 6 10 0x4cbfd1333496867a4c2693e4cd34cd7f8cf7ec84968d77ea044f94e6b99e798cf08f67bcc32d6d5667e2ee0e67bfe5a1af0b19e41ccf96bfd9ab1)))
(br 146
(br 56
(k 7 12 0xf71e65b1fe1aec37b9dc7b9626bc0c7b881448b735d6220e48cf33fe7e81a6c898ff7bc544d8f347ac4ba42c4f93f40d2b7b847aec4bb5d62ff0d761bcc9b2d21e11eab30dee43d9e6b861a5c8f2cc4ed62a7132d77f82cd2e41d1e6bcb5e6cd)
(k 7 11 0xf72160e6cf7992b7f8ff81ac444cf70735459f05408b727e81b3c539fe9b589b472976414f743ce52885b8eb3cd9f1316e75c1461bdc5dc0d028d21e13f87a5681a4c3fb0dee13542d02676788f33c8319e670cbada0619d9eb17f89312747b2c5252b4fd7149b3de6cd))
(br 102
(k 6 9 0x1970f126a71358792324d4efb12645d961f70f1fd86f70a3cfcea8796b25723415357db3c28f3f127a3b3cea0f6659fc2164b539973f08f28d971787b9c204fb679231468d2c451a05ced7)
(br 126
(k 7 11 0x5f43d26a712287976e70e7479139f8f916d39c163eb71ca3994acf12342e1e4fd0f73865bdc396db057f92327f0f033905271316d5567e72ac4398ce7293f87a8d9f5b1ee859ce43cf7415fe43d1310252a8d9e1637ba0a915b9fc14acb7b9ce2943e53f89a459e095b2dee24626515baac28d9e4d556408f77f92944d6ed7)
(k 7 10 0x1fea34143fd4743d86f71eeb135c208757c87b8ff51b2cc3408f739cb73fcd75887fa8c1fd4a2ed0f619aef722e6b86bc2d237d8bb43d1717645e1e50e574515f33e562ee2ed77fac49b2d1fe2dc3f9aeff8f926738c35342ece57f8bb73db60a33c67d34eb39e2639c39d76619af371866bd35ee8d))))))))))
(br 115
(br 93
(br 134
(br 144
(br 89
(k 5 8 0x22c87057a2c873a91b491324291a3fd0ea70f64390f768af919414fc51cedfe29c46abe8e95)
(k 7 10 0x11b539474aa6228e9511b5392a7310a51d1b4aa467e7b065488a397c3a9327f3b53627e5f10a27c648d85f3dbb54e14eb726c4fd06996b8771fc49cfe9b16e8db5c489ec8794393927a790fa385b116539ec8dac4999f97d2b232460ff9fa45964fd3629aaca834b2b294d0d3f04f8cd1d4e0b73bd04a0a87232872915e2bc5f3091a1ccd726c3d9565f3bd1d2b07))
(br 135
(k 7 12 0x1292872d14745e7245e5a8103d90ead2065a9111707fa8ccb4d9c8832547990e8129e719a8468f643ab451ec283a54891073c9c6535114641c7b2943dc8d2a3dc91ba42647b91a569a1ae96ba452bdc3b95a8da54e20ee96ba45395e955995315b432534b43d04132a71fe835194752d437bcc443883d6d12122459dd9621c9aa8e266464b5290ef23adaa65f418529dc87087a19358d97d2ab1)
(br 126
(k 6 9 0x40c7d2746c8f8897fd2c7fa3ea32524892346e829502550eff2be4e8fbdc2cd0a3a94748c4f262ff2468dd04e22b655c1c4ee3e7fa0d1225a94c7c83abca0bfd2ab1)
(br 81
(k 6 9 0x29ce66bc6c4493611a40a25ae12a61529fc12245d0f4944a7c96931083256ce53c667693bfc41a923d8b73fc7ba69492829fa0d4a0839da05418a9671f)
(br 72
(k 7 10 0x1074b51b47d2728241d4f4b0cb15e8332912b12528b8af27e579fe5f9384194cab8fbdc2fb3b8f82f87f65ced4d9383b8d71fc779f8ff1fe4f49919071632396ba42b42f95f47949070b723252ad0ee2fd1e5a4a51b29a83c7c2b47b2d8a538c8e8295)
(k 6 8 0x89134cb13e4c94a711073885f5682f9851253a1c8c87b2943dab65a13241d0e52986a247c8b94d1c6468fdee82951279da4647d2349c9d9279aa4661a891b0c24ff1b2308730c7e82e9))))))
(br 86
(br 67
(k 6 12 0x8da4e7f3feb6891f71511b43d02554e988c1d31096a9a7f3fd121ae445d3378a829eaacb622e983c0c1c50f4c488c7cf635c2382ec154e7f08398c3d13170889e66651a1eb3)
(k 7 12 0x1029b0414ea3a50241cf2af99809f15329052fa05222bc5f87a2c7f87bcc48aba55e2bc748af17e7e915ba0c7f8ff879330f73a42fc167e915b9ec2452a4b45d48dd226422a654093f3a87948d32e91319fc14be20412b17258c6415728d448b9244a313faa9170bf3fa182f9733f8f8ff1731798c149f9225cba4f67f))
(br 116
(br 118
(k 7 10 0x579433fc1ca1c3c83c5428e7e4ce0e87c64244a55c8711e4536069f9ed2b2720e4653b07f9bd067e05d839fca39ac6c1027f27e6a12a4887b41d353b07f8ca667f231194a8730e648a567e2644f9655ad325f0914a9ee462bc3dbfc8ca870f05f3dc8d6721)
(br 78
(k 6 9 0x25a8f81ed064ccfe465b12757a063ec1ed4e5b9fccc5794e07b96a46612f8732465f35cef0f12a3fcbea684ca322dd2a6b97e4648d41444918f32ae8f2d08729cc34d8383fcbe7b2056721)
(k 7 12 0x4a87b2ac9127c953089505f32a0cb358883c0c8396648c4d93f07a38d798c842f936204fe17d21584b2cc5233f3a8951063991651ac429d0a44a7c41c5f4f9191fce62cd5e8122a83921989152cc90c1d02872692322333107889fc3f94710f3383a2b030f64493611341172449154da05313f838a2c952261e2045c94e40cc41ccbeb148cfc4ee621367f254d79184a984a089526e8e7583c84bb2d)))
(br 122
(br 89
(k 6 10 0xb19994614e46a5b233b6433f03c87346c8646af0be3b91143c7c29e2f9ed4e1e450d2a73578ee44535266a1bb50f0f)
(br 159
(k 6 10 0x9112ab712a489eca51363ed06b105b9e65b2e2a1cc5624d03da5505286b12d9510beb18785f29c5392a7b90a744a906538893dc53a8e621ee422e4a748a340f7214a841ac5aeed)
(k 7 11 0x87ac446d334f8ff5b1ec938b18da945793e87c8c112f7328a33dd1b3108291b1144828d128d98887bdc2253eb19192d46c5888d51cc54b17032cd5fa4689b29e7b11a8c8ff550fe5c87b4a84cabc9f4dd0c7e91b31053a65da1d4994eb5e4721)))
(br 92
(br 118
(k 5 6 0x9987b87d043da448d91b0f32383d2c1d487a0566a3)
(k 7 14 0x4d9561953e528a5438a54a8226230320b1724efb14b146f7b0a433f48c43a96129438d6430712228d213a8c214643d4382ccd13312e84c5467f0a344a7c9093f4c4b351a0421ea340a0e486628726cb4488408b38890f98c14f720e2bd67212983fcd488888c5d0f98c1487bdc21d663fc414827f3dc854e8d1054091f888aac442369399547319a81863e98a467b2530710e1950246ace42fd))
(br 140
(k 7 12 0xed1fa48cb37684093d3b21135534ed3f6461fecb2427ea6e0e26d4a21e771da8759ac427d02204a551851a6d622cc2bd4f2114ea34685989f408b354dfe2349f91c85fa6515b4fd31518fb0fb9f9fea343d6243d054e90529a9887335d02a3469fa891213d9a6247671fa59ddb4127e3fe0e15efd0be3dbb647212c8fd27f058f896cfdf61cc3f5fe87a1c4e92176846c85fa1da39d9c46c868e82abd6695)
(k 7 12 0x3ed623ecff51a0a1ee43d3d331627ba0b3f87cb48787f1cc30a1c7fb5d468d20a7f8ff23693a1ea32c4ad956f79abf4919234167e49d1b236a52373f2ba575db232c91b1db236b89197c21cf6ff246af5996f2433f2bc9091a889642bcff90a22b3236444ff908ff91b5e0e13583a7f1b1ff271fe3fc8df62354d28f2d24288bf42442e9fcb79f88d59c163e95)))))))
(br 92
(br 118
(k 7 12 0x2dcb326a444f24ad2c2042e903619fa32a31021e44190e558da24e8dba4f3410a0c6dd241e26819a8a08f34b081235418dba67eaf0e935ea246d23236749aecfa08971567f1573343ca692ea38b89327c4b9267119e20d5e51a046b91b7489327ca3146ab8fd067ecd1073f9075799e14b9fadc9f2bc4f95f07a189533408e9167c4eaa254a35983f93f350da48c6d2727e83cb5d303)
(br 126
(k 7 12 0xf321688b5c19efb8d88dbec55a252933e2223687d54aa91acd0a249d0f32a8e63351ee5192a27c7b1ee9323eb79488c985022dc8fa52a306ba5c4ed468196a534b10294b349188f9f697276819688faae52f7b0865334f706bbcd0228935668f32adee05d8fdb48fd560a8911a0ca26cab3ecbb6d82ca6633f048c163e23e9f35c9a20a3919e81308d72ae3d9e48d2868fa4659bd65321)
(br 102
(br 144
(k 7 10 0x20e679d43d87f20d3e24d2a2aa919272907294a9d1a410aad04da3d8ff43867abd262ad2a611e64b90f156d71e67b1e69726a47e0acf499c447d364b90709b311fd0357879a5c8b9e682a7d962170547ce911b498f34b87b4f9375567836d55ae81)
(br 154
(k 7 11 0x2347993f7a848d064f945d216cab41dae49c0812d8db5567c6df7511024dc8736923a191b2adae1b49520471185d221c3d90ea72ac9188724e36cf7dd046b9f61af29838fb67c444b95614e6bc6d3e2ad5e35c799aeaf2d855becfe2047f2369f5188d2ae1f31)
(k 7 11 0x10f82cc43d91a1ed2e1fd360f7448ff4d3d53f23043ca33acc60a48deb111961eccb4b93609f43e0b3151a048f89f2ac7b9b87b2adf64143d947479887b2ac518a8c8d069f2621ecfe51a4cc21364b9ecab1ae4c61e933888f87f2170f28e63050af136ad23e9f3f84992ecb879472d40cfc9f99e41c1ed3f3328e5b03)))
(br 86
(k 7 13 0x544614a4811c47512f0b0fe68a7f1b08d985d28307f4f90241482cfcea9b12a51a262bc4db3dd226c26d9f058bb4c368fb47d2e20e46112a30a398a6ccb8b8a33ec9b12949b2e7ef70613ed2e0c2e951414b94add2a7b9d251cb494c167e45d29226185d33510e899d32d8388741424eaa6bc4d9f03)
(br 150
(br 129
(k 6 10 0x2cc7f27caf0d12452a8287daadee0eb277488327c7fa4541345473f15535e267db3c5b99e3ece94f867957213a68e3edaf07)
(br 123
(k 6 9 0x51a6c28e62ab087a04a54bb2c09b712ad439889b91c8407f2ea7d367d898adca565b4450ca34d9f65b89729487a4cb765844cc49394c93985573f)
(k 7 10 0x24441e7e7535c3fd072cc83cfcb73b252135024a53e1fe83cfcea9b13f87a0eab12320b3fa1887c16626b92135d0f59c2c519412051720e67c84ea20eaf14712ab790c7c90bfd0626283c7caf3fc83b3c8f81d5d2ab67c5d22113172166587721c9355c861ed3)))
(br 70
(k 7 12 0xa2a6b0324e4084a60711a284fa04579ae13182db53f1199874a0a7bcc61e247454c43de7e4160729489312633555459bd48396667d74556524c5553a5234d9094c74a26a5a164fe364ec79c2c3ccc63ce9b1b9092120c5799e910938dc3da61e7213edeea716e6b9666793316667ca60a3edeed1)
(k 7 9 0x1a2751852934c13e519966214427cca61749293eeab3512290a2211340cd52124e3a91311aabd426c9f898ab4a89f748ff438832441ec8790c3da64c4296622dda290d544f96e0ce9f295360a9c7d06b76591f55d05ef4d)))))))
(br 91
(br 107
(k 6 10 0x49cfd15127072cd2307320d5e13749dd34d81c2c4494e1e41b49157ac428286cfd5e95418a6a533f51c6c4a87f4560645546fb27e20e89a3c89a0d5eab)
(br 86
(k 7 10 0x2067685ba5050f665bdc4aa260fb419b43d8fb419fdee691033d8834682361af74fc3edee23e2703948e944c4488f8989dcb5d30331847cf73f23646e7e5262b0382a441d3070ea82c2c82c6d261d27bc545b26274c2c86c6d06af)
(br 72
(br 134
(k 6 11 0x27625e532d5049091b1964ac9c6891216d2b1f9d86590641d2a97948a744ce913f2da5647550939ef3b3eca629cd1349da09e9f9ed2a1d496a433b0953ee0f292522891b4d8193f15e47c0d5747)
(k 7 10 0x1572d0fe55a0afd20a1630511e8fd069a47c897e93f25d0523e859f655d1e5a9512d3f48d918ed236a720a8fa545892a145eecb9fbd446875968308953a9469a7682ae5a9529ccb9f92748449d134451250d3f0afa3c1d2b2d81ba43de9a11b4853147e9a6d82903254256766328e2552f2909fa0f4781aacb692b05968e907b9feaa8329d1ad1))
(br 79
(k 6 10 0x454f71a63a4f57ba9c14a837bb441ee7ea0d4a891ea3a852ba4d1434184a37bbd6767b0fd1fc89a8d4a21a73539a31b08311241a8d4afb1a68d886b4d4acb)
(br 65
(k 7 11 0x162a510b7ecc44fcaf29aa526ba41d319a68a52be5ad10f73a67ef50f728c688b651c0e7628e3e1473b2ae268dc349f93f1d3032f81ce334d4791b2373f1a2869334846d74c0d5f471237b8d32469d8cba9bdcbe3dc7b97e7e1dc83c0c8690a28cea216e946cfce621a1a26da991f9fbdc44836d052a748e968c0d4a3d420e61468dae91053dcda869d2d111946d4a8392146e7e918b186a555f55)
(k 6 9 0x8f8beb327e274e68913f5382fba5666887e9030b1a4cfd46734487b97cb31ef3f11f44c8197d12539cc41d3f49abe8e75))))))
(br 101
(br 86
(k 7 10 0x10f25c4da7c3d94d4c486a3f1504d9ecca26cf33f3f9170be3f85f87cc43f9228ba1f0d22249c7d2ef71263d83d8e3314452e24c98a04206aa1032da1a3e5052d98cfc24cc21e693264e226ca340c34fe28c258894c546811ea989318b898bd61a6123e98c453ecd)
(br 79
(k 5 8 0x10d08966c3c44898bd51909b38c35fa8b052c64f50ff8c9ea8966a8c8f889989d22b698cee1ad3)
(br 71
(k 5 7 0xfd799232728c2266222e833cd4af71a286a2e918cd44931464d108ba69e70d45d4b0f)
(k 7 11 0x2947326c3f61a7497d391fa1949513e1a9124e55bcc345313a50d9cbfc7a9a228c51bd4d1a1893156891fa66922f5346624fdd217ca51b452a8c98aae1b0f1311173f48dfe3a4868bf3f21aff489e63d5193a424cda2449322cbe0965b44cc4838989cc933693f1264cd0c45d6cbf0d87a9c9f93f2d89155a3222e1acf))))
(br 89
(br 104
(k 6 8 0x17c8733c9f8876784bd1dfe751113fd0ead10b679217fb5c10d909d4f274a0a2170f0753cab50eaf)
(k 7 12 0x146829e687840a8daefd0f351a0a588f335cd30f335dfaa39b88735d4e41449d5ef31fad71fb0f388b11e66d1468d20a1ae8129546fd32c6456e1e134a7518a39d4f335d0f588f329c879236b8af43de67190c3422d0b6b92779886a2d0b87845ddaa39d486c3da6e90af82881093a6d02af7490343946ad))
(br 102
(br 87
(br 86
(k 7 13 0x67a048388121d9f0d2823c92748c9ac6d3105b91a3741868389024353130a0e7e2369320c439414991b48c91d061a5b12349d021d6229bbd9b4858b61030710248d2741e1b5327c93a473f20f034d84cc8c93a7eabc5494a2291c1d167f00c29f9fc6d06204b61d4611c41e6658a899414be8145ccc49931435064c61610f3128294c34b70f)
(br 74
(k 6 9 0x14461107909079f883c861a0a32144447985074710748e424852946c4ba0eab86841926a0c6c74a1aab9fc3c9690da094925c86c8c86c1e42f32424352e26b214460e12136a4e46d7)
(br 77
(k 7 11 0x1d445606d708da07410a3213a92158994236f32d827c8335c89bcd0265908968cfa09d4d712144ea61172346d9ef338c3422e4e46d27988409630d119a39e61b494995af2191812cdb1b119144949964235d632308b32c9e7ef51264c9020e2889032d4c44cc9cfe49ced262889031536881174651264f906769b642e9)
(br 83
(k 6 10 0x1273f236f511b49c34438e94351b42ce64353142c989d21d61a1d4719fc6d270f126d708d74a1a3d4e9858f53a50d07149cfe368311a6b898d1d5535c46d2ef512367c34ea8b)
(k 7 10 0x1031c444d561d6370d13110246cfe3627c58cfcabc2e46f51564995f2364fe4299bcd024d53f4c51ae9081a0d4a56409b07748833ce1b3b2d843ce26310741a2624ef320ed70c30f38d4d03558a522a3a60e52bcc389321e7151e73140b5d168f)))))
(br 122
(k 6 9 0x9704fd069f8da1e22e655192314699a1f354844dcfd2ed70449cc879c5ae35d0f13f6b93e46e1e893291111627d0f8dc8ceaa7)
(br 134
(k 7 9 0x19e20e429b1ae878cf2ae4233d468f0ff48d06a70f343d5633cf34d8459d48dc3d4e2ac8da9c67a6c9a8b646e4287a5dae710a34fa1e1e69b0f3a4a26a30752d8f338a2d9e13e7fa0c8da467f9d4466370f538fb26c46d03ab96d0f1367d867a1f5b2da8dae89)
(k 7 12 0x4d9464ccfd45b3c4193e87a9c679fa27e6720c9f5194c4fa1e698a30ea8b16c6767d6c7db5c3ec8f538a7418a7878ab19e9b27e4fc8dc3d339aa5dae1f66ba0c33e068f3282aafb53881d1d9e7f9d47f9a651a0d0f1a68d9361d5169f1da9a853c3d038593619f357db5d1319))))
(k 7 11 0x156116244b633d6cab9fbf44e94123c8da9c27d373f7e89b1ae8f32842daf030fb35e072d13652bf513191f616ca347844e42f34d8d328e879e68b1ae7ea3c4588dbf53e6b845c8d3f1171b79a6ce21473a8874f8a36bc0c26cab46eda21c673cd0fad90f46d4efd44c34458811c4409b53625a86a9c36a1a9b69ba44d875086a5a8951b5e06d1)))))))
(br 105
(br 103
(br 86
(br 129
(k 6 8 0x24c8f0b72e60a24c8f27d9b5713e88a0a23e27450c52bc46d263da5c928b6ca63e95ade0a9124a868a4d05db21)
(br 87
(k 6 8 0x4145b9fe76c84910e92170f11376c84e68d20a5b87307a6b20a9b7f95b748e976a044c93e41d364ac95bac47c6b7590d7f93776c852e79)
(br 73
(k 6 8 0xeb102e90eb829d32b09729dd619dfe25a88ba60f210917689174a0a1ec991d4494e69120a7190b14919fe769453b5d246d1f4ae0ab7)
(k 7 11 0x47994899468d10243642792b623c9b7d8519364b859d252147bfcd32d102518ed5989123d6e4844fa245ba3c2dced484e68d19a4f9464d8a376a049a13646890bfced47acc3b5131e51e4852eb734c7c4b88ba449b23c5ca5cb33d8ada6c17d1e55c3756ced4dacd021d29112b828737492b3ca3c9587390a0a3ac7374a5d6e26d3f11))))
(br 98
(br 118
(k 7 10 0xa33a51121a28e778cc8443e428f9218c97c28d2b8887590d243c874c7c25dd221e8da4d0f2ba09c41f29ac6d0e1d49f1164395f0f22e917489b2bc8709343cac49c3c3b8e29f25a9190cdc4388f95a1e5041ee6e5b555a3c453e4449b8a38bcb457d052313)
(k 7 11 0x9b23c75a467f93749475cae76415233fe927712258a149590a1dc6b25671438ff48abc8790595921415229321e8b8da10e39d1c49c8d3545e0e12b43c4433a06911364b86d4f92287ac5f60dc909464d07a8ba069143dff2d0a32c6723ae560879a893a0bac49bfe1f0d))
(br 92
(k 7 10 0x12f2b43c1f355909553ae2674a442aaf9898aaa4642245d34d24a5b531205219591f077759d2af879031268b1d67d87574a9d228d12b5b86b338ff3ec83c0d228985d1d44a68e5b2624a5f69143e0a22e83a452b2321750348a1eff9084290236cad0f24448911ad89141d567574cb425a9cd5c88a2f33484ea12e49bee561565395e8d24e1ecd)
(br 89
(k 7 12 0xa3234cd105668b10ff589b443a347fa06cd44c9443cda40c8f116479c443dfe81a259a1dc21e5672a1e7176c644cc7fa8cea334a3486563fc7fac53328dca2b6ff3b61f0d10a24f4926651c5c66a5a2ae7326c87a492d3b643473a905444ed1daa50ee14726a1e22cd2be5622307728ed24676cb45286d43c444c8ed46abe1ee9)
(k 7 12 0x3a474a9c1f69f8c88b9fee58686d1138bcb445c35d222f0d21afb0da9692386ba54e25627e6ae95348fa6229c7b14d077d92b45dd32d23e7da06cd04bc7dd643ce57fa070d44ac43b491394e23b475b9476a45d2464ed242394e30d11e3ec91bad261d6e5468499b48d4b4ed48ba54e0da871daeb09340d0e670e940cda093445f6445db2b40d0e3b50d759d424b053682ed14ab40e5a76a4512b7)))))
(br 127
(br 91
(br 86
(k 6 9 0x28a1a66715246eb12215f3324682951719683d9a6664892548d1775bdc4ee4aa684192f2d12e4a9e48d3a8a6d250d76c844c5ca8b9233acb322515a4a0705)
(k 7 11 0xed32c5d8f7414b3928914cca0962e5869c420b2506d9886d4b50592dc53e11951cb4ed10e75a062c5db0d9c933245768901351951cb67272ae42948f96851925525232d232ed2663ad623ac9748c36721f70711f23234ed24276c644865a1851b2516241d239095d505230d5d82831f76d25250a5c7d23a0c35ca95))
(br 98
(br 79
(k 6 12 0x4c5354941b9265792165d04ad24a99a6a989234cd354c448e77213289090e3da090f28d218cc344dd3548632ed10e5185187124a659b6437198a472d24a40e5a1972140d5b05)
(k 7 13 0x9311752cb4ed1410e72176a5a75126910f60c72141526ad096a44243273de76bb0d2ad12d489761a55b053d90f20aad4992140ced4ca3c4a8ed0ef0f589050ea82d1d0f49abc4847ba0b25a38af8788b9228786111e4d5dcc448917267215dc1e5a1079090748aecad9d70f869174845264e90c344d6b675c65da87))
(br 92
(k 7 13 0x40c4d19a7298ca523481a2a309ec5694648830ab6429320a4d921414cd4b91a3ac90a5c75c1d26af0772be82504a1a1f19a68224ba3685dbe4b33ac947c9f68390f989344c5461d6431940ca19663ed437c848a260e9596840d768b46883d9c87d0cfb09a9ca1e72acd9a87)
(br 93
(k 7 11 0x43482ab4992348390715a869db2790a0a1a50f15a86a45ee7b1376590d4951e11b212560eaf071435963dd1e26286ac5053dd129f1da4b64a13343c9b2d10392a351245d2111a23cb3059d1e42f941e5b251db194a847c9d1720f21107a5a433343e1a87)
(k 7 9 0x8fa1a9f21a4e4a0b950f21f214a86d25d0756abc484a38ca1a0877da3caf878438979da830d10e4451b25728184f68f25d5ab31250e3310719da2f0d23e0b28fb366e484a33362ead4f895334489d70d1319092350e1b0f1069287786a7c4c8834fab55ecb)))))
(br 135
(br 79
(k 7 10 0x892bc51e6221a469daf5918869d27ac8d4e14a43cb47b9d3110e998a0a88bd512bb0a2bac538af1b50d3bbd64621a4855aeb8bb2c4450e07717def17988ed1da65c5d4a1b465c5c74a42415ea772b655bde46c5)
(k 7 10 0xbb4a9724458aab0eb6292b2ad72435315dc5c2ec9391a161117b9ea76aec7b852bde5a869dac555a3c5d9962c4b308d5c95e163ac3d5115cc2d0e21a6d1f6890f515aeb91b2c3dd0544a4646ca375891ba60eb949a9c7591b4aceb918839dac52e495a1c33490b16a648e568f20e3164631495768a3a0a47b15d6775592108774cac7ac8ca508d3b8a3c858aeb12d2347ab34ed43ace16af))
(br 87
(br 131
(k 5 7 0x3a494bac94b14314e940e8eab172748791d55a436522e50d7cadc5b8bb3955723)
(br 143
(k 7 11 0x19c91966759dc23ebe97196488b9468336aeb332d2e32d1e5712b36a42246f53ac75bb58a48c48a4297236eb5ca4c9c97649c770da48a5e56262f5485033ae8eab2461b59a1b52140d5a246f53b58a3a4eb65a7c489625360a2622b62b057484aa9490cc44ac8dea15a50496a82914852b4d455dab7)
(k 6 10 0x294b314aed0ea72be419a96c2c62be656204932dd5a6d0ed3e54755ccc18aa6ba6169190d768952c4e918a47a960644c96a1a711255ba1a95262b97ca44498f9559313e56e15ab7918f93b61721)))
(br 79
(br 123
(k 7 12 0x11f2670d126294917d83dbd47175840e5a86a4436bd4eb44891256f53ad4e12b909cc49bad5ab7088ba4f5969313e5178687ca46652464d29c2e89a9b90aec8ba8e9aa4642898a43237a92306daac44819237ac155a26aa0c5e1a10e26e9181a431114a88cc42228751c54488da0be4dc164255c8e5ac5)
(k 7 13 0x21a7a9d28f206769033b54a0966d44c36ba486a8dea8910536a421b52139ab440d123a42072d74a1a3b4e952a2490ab421a851dd1244ce956bad6e3b448c3426a6648a25762b4f9038ac61a0c32120a8984d90d155aeb19a4da425192229b1975ba5964b465a1af907726ce944d21919117cbb58b17))
(br 143
(br 91
(br 118
(k 6 9 0x2448f036ac50628dca48a541caa5a0841a5562908ad10da0a5496ba5234d1127495b1516207b72a952ab3)
(br 122
(k 5 8 0x5192ab348c9691b311ee1232d4a8e98594d82c0c246470d0ad12d94a556721)
(br 116
(k 6 10 0x50505a4ab43695a9723415b5782a768f0ba40c755686d115514f2ad4b94d4844869a614a91ab92563951a3969a48e1aa50da8691a4acab0cb89c5e5a207132ec81a3e0a91)
(k 7 9 0x8b8a594a829512ab115b0516282a4428d725684a91a56cee162b44a946b9948ad12b98ae60afb10d389712ac45d0548c0d1212d4ba0a914a93b106659571740c8aa472b5c8399b49d8978b93b82c842352d948659774d8b90382a455af7))))
(k 6 8 0x48cab246f72524a57251d56122e5918cb266eb8b882b2c2b642b9122ab48c106a5629722b4ab65c5dee97))
(br 71
(br 123
(k 6 10 0x438695588705d96a1aab48aec438bb55b142a70d7c92b8294d1eaab918ad13b2772d1f32781923416569110595baede20aad12d435226309155921504613ec75a423adea8d948953d4ad82cae9eb7)
(k 7 9 0x222989b44a8a574b947aa062dab44edf73317627694bd55b2121a9086d3b5d20eda6a463daa8eda0887254449dae996a4420688aed560e996a2255aee460832edf32d09544e5303072a35d21d75f56c456f07))
(k 7 12 0x1cb230c581997171264acc52ec4b58b1743bdc2e4cb8ba9c8592d7c90d3a5da24423616a3485ea1f32d32e0e44d3307b569773b05da9e1a435f3530468952e4ad1ed55419489512b6b82cadee2541edd6ad1724352a435da851ee829213dd7225c9156836a5c9174b2e2eb7))))))))
(br 85
(br 103
(br 92
(br 102
(k 6 9 0x1d410f3babca62bc7776a3423f297e9f647d111ae7176a5c8889f35d1a35ce22bc773aa2c3c8e21f681d5cea0f232bf5ae0e23aabe1e93)
(k 7 11 0xb748da247e22fd18a6b8c5a0a22ed11a9691f23f4d2069887b8fa35d64c44a4cb1f1ac4463e3160e9f08b24cca42875a4c3ba5cbad77ec84aa91a0b7a09235511a48abdda15548c9c4f922af26b0f7e83ba4c9a877a3a221ddda7b091aa9aeb775c4c428ea1fc912e8338f65ba44d14682bd11a3a7c44e8e222894a66e2be3e9105d989a30f7ec1417485968489ae45cbe3bbad1a235dae9))
(br 98
(k 7 11 0x38a74868794153af940c588909de8e45d4786847ce29710d90923495d2829de1e2c43c8ee9d08523d629088f89c35aeeb05f519d22566bd247121e75cde4243d2d46457d0481c4626ed24e8f9278992344d1f2a69f913aecdc89c9c8292148ebb473a845b0c4b64283a26af4f94b1535766f0510791a0b13879413448fa8c85a32a0a6f21141445265051147c4daefd)
(br 104
(k 7 11 0x868ba4eabcfb20a45d0572c0c48446ba4ee21a8907186a3d62eb0671de3e908d7969273950f35e6a2bd6e11f579af371630f888cb26ea3c84579d71315eb191889cfc57cdc27c9157c7c8fa5a98c3e0afd)
(br 116
(k 5 9 0x46bac75ac427489941388a09c6470d75a244b9d657a6c728e520ed745849b34d787acc2155ecb)
(k 7 11 0x1414844d8fd658cd3f56626c8f588506269b32c40d2645acc658eb91c8423dd6b1869947ea5632d3e878fd0eb3b8973ad26ed6b86d1ae59a0a9d21ecd928cd26c65a7c57cac579132c5d6d743e1a710b7768910bed75186ba8c48c0c88a62488776bbac3fb0e260fd48adc445d6c38284fd22fd085465fa10ad786bad6289)))))
(br 87
(br 135
(br 92
(k 7 13 0x2627586b4bca44b9d705038a5ceb858973ae0a1c438a5c46bae5293077214757282ea5c79c1ca1bae42263050cd98a0ef30859dcbae99fd1c25c62c1c55d0e66cc5e62345d75cd46292b98a0e2428d75c449686b25aa6c4d211572fc14f71eacd3a84ad9b311ac9f9a31f0ee7bb5e520eeeb484f7a88485ef2d3f58b2311933513a08a0a5475728a0a3e9523ecd1231328296ba67eed)
(br 98
(br 118
(k 6 11 0x10d4fe82950779b9064b5414652ab126a54d4f27d233ad0d4fe83131418fa5ae9157506461d43aa552e505d721)
(br 126
(k 5 9 0x499c48320e950e2970be8b12791c4c5064688bdc4b931688d14c67f05)
(br 134
(k 5 8 0x2c513329473cd4c8993150d62909eb231ee4a9621842e896499c4b1368f721d4af3)
(k 7 11 0x12344c3c8cb214149884796e7ef314126b4b91bdc4d53f54c7ba4277aa8f72c4caa08a1c860aeb1e689a0a14191cadee4fd117482dc85050b19fbcc8888f9192b99bdcdb2d20e3b9070ef319a8d148452ba6161a27950468a83130959e5eb21242a0bde46484e91319abde2221c6b262774443b90e4c5233ad06612467585d4b9c60a9d))))
(br 101
(k 7 10 0x12141468ca413f94c34e94bd640ee6d988f3838791dd2f350751b49d98a0f110309c51e2750626268ca430bcc74c2ceea50909629892e778684a875389630d0ea2553a25562d17e89f12f2b25686a42589ddeb23)
(br 104
(k 5 11 0x2750500ef433a64a98c45234e8899626548e1aeb20e13b0791a2658a0afd)
(k 7 12 0x4452313f36861469234eb34899270bad72f8768bf0d222e98387695d86d4c48e1a389d33f75858a428c994328ed36bd4485dae907ac8c5d589c59a8f076b5cbe3f41861aed3cd4a03a50d90d1e867720a8f7587748c2fa1a9f90d1435b65ae93bd1e0e25b230185d33f76a47410f38392e3d647211237a90774c459a1da8b21c2ba0e4b90f431ac3d6571f1e650d5383c358695)))))
(br 131
(br 145
(br 79
(k 5 7 0x3f4cb190cb909212c4e30d0f258b441e4489d5aeb912d388f7484fe1dd0ac5)
(k 7 14 0x1214a9a232a0c3a8cd41d1c7c9eed70ca3f8cd21a953ab946883e521434fd4aadcd1418346aa32922835d886a54ed17262bddae344b913a434ea42a55ca630b628ed17e8ed1da3453a79a58711ae951aeb9346261b45dbf56251dee0c57bd1c2f89528aec7bb5c5cbce427719a68922174485fa651ee1c6823f5d89533458b14b97985da54b1172cd72832b3486a54d12e490b168e8b))
(br 160
(br 98
(k 6 11 0x4353f1213f5474a8774785d4387151d16bb1da44d217e8fd0eaeda3b5c369333f4e21d5163b4fe9f24e4fe8a22c930fe3ba74434e23ba1c9aa7e65a1a5bab84b4e28b05d389fc1c66a86a1e66f3)
(k 7 11 0x19421d2124265418b7388f72c52165c34485e60fd5d9af2747dda1ca61bb6324cc7bca47c9db1f1265b9e72186a54588c3468b74e89530de623e999e48d2669576ba426af33688744d213a429bdd1a127485e694d752d2e88744c8fba5dab9))
(k 7 11 0x444ed1fa888c576aec989d2e522294a4219491929d268876a229f62d5427474b34ed888fd3ac3f58b2134462c0e53470875d888b153e4a56e344e90e92556e911063b86b818e99faec314e9346229f9d90d2e4d12424d44fc85d206e48ba6071111174bb68e19a90d1c90a54a1a6a2c68f0d26a1de8ee910da3a6ac579cb474a8e13ec53a56213386a434709d90cd5e719)))
(br 123
(br 145
(k 7 10 0x9d1e66bcd448cac4d8959b47111a484b132aec36b351ef506b23e922c488922f91232b928cd6ba544deaa4c43ba6f5590a562352d4ac96c85aeb90952991e4b8833cd621fc5ee566d07e47c865a214772820feae79a0c799fd3a2ab3126f4128e89a6f210459e642a0cadfac5)
(br 130
(k 5 9 0x66a3c16ef93ae4a3e63e950da75bd4454f9358388c32b988b78fae48a9d62e8479b4eba3a22c5)
(k 7 11 0x19af50c375a54b5ae48ac440a68d5c83f62be47ca5644462be6aacb13595a223150d4454a3d4f3a6895d1d11988799c5111e67f1d286972918a9114345ba62869c435e225bae5f32d0f32268fadc7ca632d45572484eb7489f22695bcc26675c4c99cae6a9d4b49ba2695bf58a16e659645b9c43087ecace2f922695bce1b41)))
(br 107
(br 145
(k 7 10 0x254a092266a26b90791b56255e2655e42c512a1dac558a4255d334859af521a7a84965a86add2a255134858a1da46c4c76a5a955cbe43892a89824ce26d588a69db1329b215c89fccc5c9ea389b4479072166bccb68b976a1a4950d688a7a3cb7286c52e642314ae9dab92dc8f898c512e444d1484ef430ed4358a8f063498eeb74a88f21a76b1562eb)
(k 7 11 0x75a223ac2e6a6a3cfdda1413c9414ab1490ae42826b4aaddf31f18a455da0b92991f5f2dc2996f477584aadc4f87523682b907527682c57cc4c45682254b112a58c9c8a9f21b6631362913243195cbcc5b91518af9ab921314b94c4ab99b15172f9969158c82e642974544a97262be696174ed2aec52dc2e9da5bc65d70b))
(br 143
(br 91
(k 6 10 0x7112b244da38bd47694a46996e91fa308aad049176ae47683b50548c0e9a1fb0513924347a094148bb67e91941283390c282cac7eaec1860a917ca541b4257230ef3f4a9d5fad1)
(br 163
(k 6 8 0x11a4bc14a685dc86621b46743646f512140e9a91866a54c52e67eed1059890d346464664e1c4953442db14b99fbf41dac53b93f1dca6eb)
(br 79
(k 6 8 0xc54b9d67cd6462972ed0ebafa7622b05ab85cbe66f1118a1c5721c4159dc5c99eae3f4d117262be66f23)
(k 7 13 0x1dc19e4665cdc5294155df275a1c3e5965ad112a64167f230ceed5ca4448c43bada212a43b15f224675b44f93b8cd1dae9097254ed19d8a6690b48c33bb572579f8a69d7293e47492276c2e073911e48c36c1432cb99195cce4445cbe64e254b91c491196754b9150fd62a9462972f943cacaf91111ef9938eb061a9be5112950ebb))))
(br 121
(k 6 11 0xf50ba713347aa6c4863248deacb045a7f2321c971fa77a18f9162cb242cd47a544864625d2312f21aa87ec4c3bc84cd98ae44b4e2254711db331fc4392a6da587155c919f2fd1fb318987ecfd62c5)
(k 7 12 0x1253d45c9fa7ad54196b17ecc42c5ea76a4226e677eb142ec911772191847bd4ab9222ed1e86a54b9315da0c585cc44798aa50ea3450d2aa86cfd22344b97288f4588b5dc8dfa23462d05f313065962914852e4cc32e2691529f303)))))))
(br 91
(br 143
(br 93
(k 6 11 0x10d38891749ea8f22214a6b1845f51922244617e846984fe890f94166622230a954641cf9909217e8fd21b4105fa3cb42e9fb0548a548a92341522435d222491a55fad1)
(br 123
(k 6 8 0x29424cc2b90d2518ce30a1c479125052a45d733912a3f57212a5cc84fd4b8952e5472b1724b5054a8cb1c46d12a448e297478fd1d25c984fe91)
(k 7 11 0x10548a24b934421d2a254ea2e48925a82a5522970899386bc9cee09744973313e65610548a54909224849130ae482b467ea30952e6262261d47f43bb5d212e504b72b38843a54a0ba45856da08b6aab4176ae4c221a953d496ae64245d0b10f0568817d728d10e749465368e484e90be954bcb4748a33a5123a57212f2d12f414abb48a91aa6c152303)))
(br 71
(br 123
(k 6 8 0x133484529ea48ca53fa0c308d27e8a09c44a9a5d6bb1f643444bf6aa21acba0a0a1c44299689252953a494bd65a91)
(k 7 12 0x1133f92d4851381a444ab94a5a42534f948d2a3b444bf503246f589aec3a513818869db1324282bd5761eb0509572ba43f9771375c5c1d644c953a6075548888a92e90c276a55ca127afa8f031d69fd2c68c8440d13133a416c61439414b522955dc1c7e94176883a554b44d213a65a246953a6227a9111213a6474f1d3172424aa2674cfdd6d7))
(br 63
(k 6 10 0xe2910b272acc5284c52530a95763d482a145d48a24a7a7e8b9179c9ca0be5d48898a7e449744b64b3922e7bd54e530ae42630b7e95f42df60e546c460e3a62ed1)
(k 7 12 0xd27aaec25e220dd262544b88948bd62eeb1660f749996913ad120f6a509796996914a8eb126f75c9ae394d72ec4a9aeeb3b8919a24b52386a32951768187724c9575c4c4a86ba54b97e86ba4dd7211d62e4d181c1411aeb3b99628ceb20a45e5a9181ba4bf3f))))
(br 107
(br 135
(br 136
(k 6 12 0x1d28d3f43b48d7a8ed748fd235a217ceb2bb074a8e910e8d3f512bb20e908897bb0c7bb147bae47a89321c7a9d2975987512e8bbb572cd)
(br 122
(k 5 8 0x2c4b33ac66866ac66b0b0cd76c5c488e9336625fd5750e4204ac34ed47aec47b356323)
(k 7 11 0x1c4b32522c52175b142cceb8587717267918712cc758cd918cd20efd9494344c4bcac91a529ac1ddab9131898ed2470d589137eb1527572a666986688759fa77b5895314185fab949a160a6ae4ce95bdc314ee1dda21dc62d061aeb9181de8290b144893fa0ae5db1f1555b66a498f7af8933141c67e83c34d1b5a168b92108f5d86725d7262bde4614166ae4c52821dd660ef235dba5db2d)))
(br 143
(k 7 12 0x3b45b1db331db21099a55864458a30c9bb14b99099a3b50b05b4ab0c4a90ec5126245dab9a5bf47a9113e58a1f288bf4a0bb572a309092b51a4d72618b9282c57c862986f95062218619d7220c7725d8a6d24646f71268888725c6122ea30953de463b682776284bc8d4d23494a22fd146ed5cbac7e8ba4188ba8cce4ad173e48aa827ec450e282eb1fa75ca4f944475c8ceebb)
(br 79
(k 6 9 0x12d4847bcad233ac5c896ae6264b62ea3090cd5237b82432d91bdd8a851461d244b0c90ae47eb15ee48dd711146246f761827438a226d91bdd8af5)
(br 71
(k 7 10 0xb67b9c44b87191bd425e164fe268391722655c3bd24f5868714851376c8dd644488cb41b65b237bb144348d9183ad6290c8ca08eb919ddda41cf945c909f67b87774c8c4a98a41dd2ed96893be4ed45c6296245d472434f8691a76c8dea504838c5254e991bb43150a1fad13a4ba12274c1d2b2d1073ad2a7a8eb68a3622bb)
(k 7 11 0x7125497348b93150a48c15de6918a30c579cad23a3a2f2d282504fba3889d1dda3dcbb3ae463ae2f493b893d0517176255d7230fd176f93488b2ec8ba8cef2d12144ccd4590775889b14b951a4cbf3f)))))
(br 123
(br 98
(br 126
(k 6 8 0x87cb465d04908a532e82f92424c63f051622e49da3ef998937a087f1729f90c8c4dc4fd041369f9bd55f311)
(br 134
(k 6 8 0x65cc62e0e2f532e6b0f2625887126287a1de72d075c7d0f43a4223eeb23ec3294e221e9726c87a959741)
(br 78
(k 6 9 0x26c19d870f2422ee224d483c461e870ee888831c438bd48561a7c9aa4221e79c8c9aa4721504a243ca51234d5418792d79b0ce209f43e625122c1641f9453e87b0e227f)
(k 7 11 0x9f47d492c49aa144c425d3e47c8646f50fe30e6a23d4acb13e1368f26a9f9086190f0710ea510e61a5e1e4d487a6283c4414572619372321e79a94fe43c98a7e83a7c8f10e4fe4258cd49890f3893179a9426cfe2949b478c324258a6d3f23083478c30b2874f92130c8787c44db2d))))
(br 92
(br 79
(k 6 11 0x55652a09dc554e912d8ba53313bd1c7ea9a21f2d3f4e21b5513f642485eb2304c4fb44a0e5d2627d9b65a0ee67116618fc484ee53468751b59a0da32be5fb11)
(k 7 12 0x14a432ed6b1f26741ca322f0f0f37e92210f391ea65926918f91f32cf51318bc461e9713f7e830c7d2145c07e5148461abc8c45e9e22ebf1112d3f59691aa80ce1fcde473f11148cce51c5e723ed3130d0503f30e3f23123a8c847ac5e1e7f))
(br 97
(k 7 12 0x9521a74b2c2549d244bb8884a996914bc7c839124344fe3e184a39d61a952252f0f0ee8b8e99f90d3a5e615591a3e888fc91222445eb0f11a1765a42bcd1227ef311227ef32ed64434e94c67e87cd511659fc1de1a48d0774836c8dea2a67dcc438c3423485174713f9d677262f50f53689d8fd1a5b5354ec45129f)
(k 7 10 0x9122423c9aa1b0f3889f3f425d1f0f7ab340c2a33f47e3d511878eb0c2a51fb110f679a0f0f4a8358613ba1c7ea453e10f0f29e88a4e911222449abac970d2227a9254c498bd51175a342161a48dea48ca4c452afd2628a90f3f60e4888bc3549759751ebb))))
(br 131
(br 79
(k 7 11 0x2e4c31734b1730f1da484e95c986bb2929d8e9618ed5cbac3ae26245126188730d8a852662e4c3878449727f24474c3d762241dd3ad124274b0c90ae5d7110464aaeb2442229d435d648a25764858a3ece9222a3cb4cd28296bb5730307f878cd4ba06cb)
(k 7 10 0x4db14c33344fd8640d8a5f03b6071f5c996913cc2e4fee51d63a5215c9233b63e4d50d2c459972cd9685cb340bb215cbae2265c3c3883b61e7121e95088c3ccab1668eb3cd8a1748cbb51145c45d032e8e9889da9112a8185b5a28d889292de87cd496c0c96c5cba40ca0a1e7776a1d768f))
(br 135
(br 75
(br 101
(k 4 7 0x9d43425586cd20a9390512b8299a7125586fd)
(k 7 11 0x6d43c4492886a4b2738893444f50eae90e988a5449a22769c566cd11168905334ca13b113883ae227ad2d054485b0d17e9d676c7c919d711222f54ab0c4447aa234b22305439052558621b572463b6424a52386c7c4c62e9a8919de42f575b144c4e9328e9af838bf58a262fd968fd12175ca4175fb051d7232460e2cd9fbb63e245217a88f966ed1124d4cd9389895cc561bf494912484da76bae22b9))
(k 7 12 0xb921c3ad314399a4858a4d5215cd1c39663371d64498662a1422e651c57645c41622c344888cc48bc8d8a19a74a6b4d22e33c8c8bbad72f5057da244a1c449a2eb5d80bebb98a1d8a17c7b0fe3b5466d10544d760bafd3b5468911a76bad7277262a6a52828f39a83699e462e53530e6e28e2ecb))
(k 7 12 0x1d6c321a232eb38859194717a9a24141ddd67a8913ae463ae6a3d6231344aec90a0a3d6261da9b81b147699a1b48d3b4cd2428294674badea33476c0c82a42bb19a2e9daa3242829d251baceeb919a999460cd5192f3544606cb))))))))
(br 75
(br 135
(br 101
(br 97
(k 7 11 0x2569a9ea79a74418e262bf47a8b94443150d38b3d1775c84344368eb3196844ae4ba3acfd62c144a61a4d5a24350521b293094d41452ca572345298890d2229ad0e2ef71ea222f51e68bc34e239512cd02ea229d3d8ea12b94a9472c8d118f92d3f475628750611c54a1d64729121459414867ef345e1a95)
(br 121
(k 6 9 0xa1c34cf2e93f499cc24d1766c9c19a8ca049fa4c8ba52a539852a55213a4cd93ae474a963a42e92b35484529030d458e920498a1a205d2cf9f88b21a74a0d3eaf)
(k 7 12 0x20aeb29a30a0a94ae40cd9485d3160ab9a78f53a64e48490a570575a4c334e911262c15724155e242b924274a0b4575a7c445ea1ace917482a42ad758cd02e9cc98a87117b92b75ab4f7171050753d926cd7a824c7b66a0ab9315fb0b0c528c68c15fa1c4d14344ae22e90dab9126126714ea1ac522e4d4f245e4226f212631718b2b82ab5d6cf)))
(br 97
(br 74
(k 7 11 0xfb0d745a5685826b45f6690f63ad4a1d65d0e248a9616828d14ad0b1eceb9192d0d296a4446c9b41485db1f2423fe3248da2242ed256eb8f83a9c4185db195988598d2921c7f921769d58a1e68b4ac79c6c38a421c652eb86abc294ed1f90d5c4fb3892390bd431555bb92b1234375a0e3ecaabac4d5d67dc1d0e4acc525ad111a66c941f8f646a5a76d56522571f2ccc582a2f11)
(br 102
(k 6 9 0x4d09a465313a9941e7253b49a4e90d3a9c4888b33ec599f71912731434e2234fb263117aa9c7d8fb282ed8f87ddc50d1db194c5262628d3edea89)
(br 123
(k 6 10 0x4b494bf5724b511628d23d5116ba2c26b113d5123d572262a1c451f6889aabcf56292945e1aeb25a1c4892e5261c44f97183a24c525a94b4622fb)
(k 7 11 0x22424d6619e93629c4889ea3f4cf49ae41ca9aa56eb4e8b93d4c57691f7ea0c75862a2c7ebec29bace23d50d2163d66a3f623311da88bad06344434e2b307abb4a0a530d75a26b2871fe1c5661dac54190d539410e2b3222832227aa9c2e92946ae5d7211660a1bae233144898bf5a24b47ec444c5fa2451a224ba935c890a4d117a9113fc7a8934ebac4fe6220cb995bf58b05))))
(br 92
(br 87
(k 7 11 0xb6459daf30ed39b3c0ae8b798668cd414e99fa427367a343fe561c5163b4ff3587320cb31ae16871d2958759850618a710cae909a308ed749e516194948f2ad129929b448974ed35a7c2e8654191a09a2e99a65408ad1744d1fac510e829ee28b054b4bb293887ea5a652160e67114e5675974f293)
(k 7 13 0x9498a9311a3b5290fb94c44749daf53d876b34f70b3c2c95d7d47a788d17529759ff0512772a42f349a9c1fea9a171121679bd50e48479ba4871fac549acc458b61f7293b4f627c76a1ca527e42e427320a949da7b8f89f256871023ba2e4c4fb47d3e7322c33652769ee222968db353f20a0e2ed66cac7eb1526cf))
(br 98
(br 87
(k 7 11 0x41441d5b90c443b8711ef35486221ac358e28ba9a7c2527158876ca642828769ac928f7414e28b4fc8c274ed434869ae9618d531dd272a6afcb4a5aa31195863166319844dcc7531ddd6ff1d23f49bbb562574ed3a43aa53214152648433a863a6af2b43c2c3b8574fd3b6366b9b8368a2bfcea6b1de4a2c486c844ae46929579aa1aeb2bae9282fd13a7e89329c14e2cf)
(k 6 10 0x399d68b9fe1fe85a0a9494755cbeeb498f5217111fe85a4d0eb31ae43a6e2c498c14e24dc90934829c495a428692176c7dd6cf))
(br 89
(k 7 12 0x26657bfcf30829b4af7fa1c16d5e0f54447e6d2bc57bcc2b6817aa23172327492d434449f72540bfcc63d413617112a73341c3590b26abd0e1ff2b52c7fbec7f9573a4a7a5c2c91a8f1b0589dc9aa82fb2690d38bcc3fe56136163b4f3a5874c46361d49d38abd26cd)
(k 7 12 0x1ccd71168dabc869197ea2296a24399ae1a2fd8890d10d38a2d5ea72b63fe3233dae1fe67cad0b19efb19f111ae4164a8c92986a4c444f691a1648d4749bd54e12a5398c8c8f324dd286d4c7710d465fe6793e6b246678e950c31a3dff2b0932b59e21a9579c6c1aef511ae953874c45214a9314851156c2d5ecd))))))
(br 130
(br 127
(br 98
(k 7 11 0xf64f9dc930eb92a56af166679224f921246562449f8f69fa189f93e27e9595abc67c0cdb2d1864193e9d04fa632147d19a383ad4b3bb0c466823ae929f921aeabe56fd12633e0606b959d77140d5ead)
(br 92
(k 6 9 0x358ce79a34419e6652421fd225d28648d3f4c4ba4c472a571f7e8af569848c87f465113291a1267f23f0356c54819033393e3cd1a2334166847e83034455a23f3109595c45fa89)
(br 104
(k 6 9 0x13f95abc79d34255ca48872a54890f647dca77618a2b95668d04acad6e0eb314ac95c7d86394f359bf44987b8186b5794316ea1c5566ad)
(br 97
(k 6 9 0x3acfd0fd9585d2569d929c448a22274959ca8d27e5d98a328928288875599237d8e58f8f323e7da464a2bcfd8ca54524af444da29c30a548946a5ae9)
(k 7 13 0x4953a7e9c4465fa8913ae912b5395e598adac51247ca72cc484b132abe32045666b3a4c452156b3459895c94275ca712cdd208cbf656931d70344881a5672a1c47cfb494e92da441d4619592b35abd2a08988a424893147cfb4ace26315e571d65f125485265d0713a903449144ad3f498eb8186b0d6eb579855ab7)))))
(br 103
(br 86
(k 7 9 0x1f68da3e48d2b75a4c4ad1775c4449849a23253994923f255b8959aca396d99bec398613d8892d8d71f5cc0c928711ae561d47942c3598a74c6e6e2e42ddf2718fabc112eb98835a6262bae6e0735bc0e3ecb)
(br 98
(k 6 8 0x912bccb1a238a4c81cb44fa7448c46d362bce3473a90b292fb22246d27370e2b8c7d2227efb27e9b8afa3c6d3efd)
(k 7 11 0x799ca9b15ea732c394f34d8932bd4e3f59611e6d13647a7479b364a711197e92d1dd9a1d67512549a456e1d7313ed1f61a2426d3a244895b91126ca7618eb30d9629c40b2d5ee90da4689bc6c9bbec9b8e265c7dfad104de3632e3e7da7c9ba62f37e89f15e48526f36687e871948fd44a7c98a424dc98cfdfaf315e1ad313ec4a6e31f7ea44ba2bd2128e2be463f4eb49a7c35a444993f57bcd1ab9)))
(br 123
(br 91
(k 7 12 0x1b49d38bd428ceb3f526658519d69332c3ed2303928a33ac917aa2451a42489217e85f1ad1ab912517c35ae51a0be41a4caf32cdad123e11f3da1cc32bcea15e6d256fd4183d9f72d3f522952221c51118432ce643b44fe1eccb13a3a95930cae4253caf0e247cc27b206fb489211eb174add6ad)
(k 7 11 0x7995f49ae41226ba18909fa75ae5262560ba6b3ae86b908ba1b153e0fd90ae5e6af1d623ead498af79b2c4453e18b210c54fc46661d69f8b9253d4c54c43fd547da7e4648498bf49f0d1314953da463ec3))
(br 139
(k 7 11 0x56a22cd3ac9fa22c30f5758b6972eb8882ab45465d72320605f546aa98ab5d71165a7c20e7e8899623c3990f1f13f7acec16d5a5c9a24fdeb1b149554be4b63f0b32e0627d3712a2e4ad98c4417cb94f922224751855af50aa9ad3e47b2dd6b7)
(br 91
(br 86
(k 6 8 0x4fc308e25b0739f9fc9fa449da364853e26653254859d3459583a4e65b9fabc4ad1baf8389ccf621df60f62edad96184914861703)
(k 7 11 0x175724aa4420d2a5ccfc5ca7c7a89d234cb749a25c8914b4e93e52b2b0e217d122bd2a5c8950e6344be893a8a39b5064f84a9725d1122bd2a6d235230313f465266589590e48a2444891368ea5f32da20d644975724fc9fd1c3390e618671a27557cac57a452afd02fa35a25c8af05b6195e8d0e9ae97432e3621e969fbf52ae5))
(k 7 11 0x919595a55cfd72d7d470ea4895a244fd7295c7e8f98d8388d65d85a1c52d1940c95a37116289fbf48d061489ca5d0e230ab5729305d5c89d0e25d6282eae4d61fb478d8814ed2365a7c4a9064f9ca0bac5256563961627c4aa463620d96c3))))))
(br 140
(br 127
(br 107
(k 6 9 0x7ea5b2b3ed9b3f24228d620ee2dc7c205da2269ab2ae43b8b649b15fb4b216598a3484b16292128d7303)
(br 121
(k 4 5 0x24ec30931725b93acc2e4b67e8c32e642af)
(br 79
(k 5 8 0x22451a42b90eea592124cb893274a431f75b0c3b86b6281ac9a62c8572af)
(br 65
(k 6 9 0x4ee1a7dcfc7dae4909213a4fb6688fbf69675b0c9f93f9592d2570d81adc5c9861cc9dc359a21aa29d74b3a4cd9c87e99c8f2de56af)
(br 58
(k 7 11 0xb7166a3186951032cc955b986e915ecd1034486b2cd2a21a7ea259e1468966ac45b8b316f03748fd58b44968a34861a224d1435fa1b5660e64db3c2ce424352da5abd8a296fd15f216187e9c42cca786a5ab110d539672166d1c2dcd1598c53455e19aaf30cc52cc4aade4212ab72ccc512d58b35462869d0c590c94ed0b39cc3486b45d619a5251f4ab0c4aadca196e51acc9fabdfb2b)
(k 6 11 0x2c458b34588b1669b42c59aa30b730e9666bf43685cb3c61b342cb254e99a4fe5a254a786abe4233c58b35462c33f186b2d2dfb2b))))))
(br 139
(k 6 9 0xe928c27d867a84fac5dacd19e2545c9634aa767b0f674c2c1cdd2cb5bc0c1db39679060cb74b0c4a996b77281adeab72e42764274b2d3eeb)
(br 121
(k 6 10 0x172d724212a5c9965b162fd0fd5c87e93a8165c864e22c76ae427e42cb83abc3894e968ee6590d345622ca6bc85722369b0fd90ae432dd27e88b29c3f502cb0ca9b90c9d5ecf)
(br 133
(k 6 13 0x7330c8774a5a76a0c969da3a69a7513a76b940cd2c67e90d5c653a957272e94184a972f5958eb72abc958e91d29d335cacf126af8aba4d5e1dac530c76ae63e4dd9ed7)
(br 145
(k 7 12 0x15e7515ee51da7e9d632c4ad2aeb61858bad3e12a51d2b58bf56f1f1862dd5e055ceb0d485faafa38cb1fac31217eabd3e1d27eadcaf72c1c7d8d17e8cd3a47eac458b447d8c526c58a9dfb470b732dd72b3a847d9ab91fac30b97eabc5cbaccb4f8fd11f74badcacf11f2be967d9d62966b15e7ac6cfb3ad3e618cd484fb0b18fbad9ed7)
(k 7 11 0x15e30dae3945397262a4c4f9ae86a7e35e42af67c6c5c8b9499ae2c4c50d6518f6a0ae53e12aeb12a90c6c90b5d86276b14848da4255ca372d056e1333ad868926e1dc9b4de42c50eb26cd7619c466ae59f1f13f619535b82bceab70af998cd7eb0e8e6b84ed0eb912ab772861a24c52e53f07))))))
(br 125
(br 103
(k 7 11 0xb72b430c7333a36c515a9691f13f117eae40fd49add124ed1140d5a2231b2374b6292d266369112eab419e228fbf572870ad499257f8ff8f92b274ad88ba492a1a435d60e30d0e286b144f9e6d17eac43fe1a4348979888ccdae1d27ea9c42c16ccf35aba25865691f26a3f9fa931ae95c4572cd)
(br 91
(br 127
(k 5 7 0x3a4951d27f244488952b68b4b28c568892e4ad498b913f250e99292b2b10e74ab622eb)
(k 7 10 0x1cb3b3a4499eb4f0b13a5228f2224793b1d6934469e52ceb44474c0d3f070d194a56345531114b5a3293f894a767aa06911ea834786895a5cced230d188a067aca53ef709548986256fd28250606f925659c2d0e1a25c92afd14720699d4d0ef91f29592b59c2ee2296e51a23dd72345494abf6761124a97268a345050e40e8a3dd22ad04aa44a3c1e072d3f6531f))
(br 97
(k 7 10 0x19a05d79a55ae244254b93d652fd7bcfca5a0e24cf54447e9d7237ba7c1fb473a8e91fa87488e94f87e9d44a4d1299d6345fa9f1fa917bc7c758689d4f34a8489494fcfe75a352d7483964a3cc7574d5d9aff)
(k 7 10 0x4fc86bfc85851cfde6435fed727e335fe1fe9321c51896ca5ee28f29818a9a46f788a7daeb91fe4a4969fb1120688d4cff48d3ec50b9222729478fa1cf3838c512786b34499a22833324d1166ab42c487688a366b942d9460b6a366bcdfeb3))))
(br 150
(br 123
(br 101
(k 6 9 0xad15a7f2529aa2223efd9c92948b0c254ada6875889074c6761d490ab499a7ea985d81a4652b71224848fa4586484a7a456f171223f92614ad1434e914a9505d2067e7f618a521a74a055ef3)
(br 97
(k 6 9 0x3f41ccc7fa3efd18a4aa44489e67f0e250cf3579fe1feb931479a54278839c53e7fb5dfa8b0d73cdfa0e269488fd2f8d78f8909d4a1a44d70eef37f87b3ccfe9b)
(k 7 11 0x12609135a1c489fa930fd4585335a7d5e29695a4c4aca3358fd45a7c889fe876bae43a90e1079d9ac7ea2d3e1fe91a7c26d2b7fa1daec51fa51a4a345215c87321c692bc4a97268bf69608738ab451894c7d0e7fa54568f50a6689a52b3b3d8ff45c3fc53398ad20c71254f691246254b97cc841d46b21cf54493b1ad724aa8c6886b5c9234abf656b7)))
(br 129
(br 103
(k 5 9 0x10e489628934490ab428d210f6b1a48b192b145554f47d5acb06b95a3e47e42b9)
(k 7 13 0x11701ad0e4f9b41ad0e74a4483c855e1169f42c4550eff6bae435e168b8d74f89124aa1ac451c55fec5074c5d3ecb1d2518952e45cbe63e4fdfe0e62b50f1f172ff0f9af8e92549fae5ff2b0959f91e435ff3b2d84793f07074a4521b1848a54832b50f1f17256bfc9389523dff2b15a3fd2a1229547cecf62cc8ba3c494ad478ad59bfc519622b64221ca32c4524f5a6a55231f8582463e9395e953a596b7))
(br 87
(br 127
(k 7 11 0xfd48433d629b18a09f62c864a486620e2539a466a561b3b12a5c98a2e6724855b0b0d685886ce4f32d80b6f3a4cd50d99874cd68a1e63890f0d488e94c50d27c85ab4f390d2c589d27e971999210e30d2969099aad348a5add230c3488b790cfd2a16e950c267ab41fa8667b1467ba68b2b)
(br 121
(k 6 8 0xb1484ad3a426cca4cc95a172166b5c458436ae5b2ae4d94b2dc859a65c1c658ad1d271254cb2d8c31d2cb489fb27)
(k 7 11 0xad3145888f314b63e52231462ac5fb270b12e4cd4999ed713626e1a9585ba55fa4fd213f652122316434b7687a95a2dd2a5ccac679862b4b9122955bd2c2e4955b98667b2df21635724458cac48bb448be4488cf18b2b58bf49f8ad2e5f276c86171f0f9252cb5b83f5176b56c0d6b77c9db4ba3862bb44fbf6461a212aada1cb186bf67707)))
(br 126
(br 127
(k 6 8 0x2dc35c911af2161a545b879a55870d24e27c3190f2b35e961344984d43b5e42b907533e8e30e5620e9f9d4a5a0e8729685b3daec5)
(k 7 11 0x4fc8f18685b5c4dda2868b931616cf12a2545c9a26ba5813572f912b239584abe52965895bd47aa5428922b98585ca7c4db0c52d2161c2dae34494a4685b14339ae4a50b35e42b9085c85224fb2d9f1f1869d8c32464627ea5adc4867ec3a38c332d3e2e49093e4db0daf07))
(k 7 12 0x14b19e6b94eb915a3fdae79acc7f9064f91779b0c3b4f3839ae8f874a1a56bcd9e2c4c32cdfe5b22e45dea768d716256b3de612a86966569626924a5c9174add31110d3aa56799ae5b7fccc76a160ea4fbb62e35ccf79840acc86ac5fea304fc5dea8391f07779c1e8623e92bfe1721)))))
(br 123
(k 7 10 0x1e646926b906b14d4fbad720d69f62b5c3ad26798eb4f8eb6b8fd66845a7d8aaf15527cad3f8953d45692b3b3d9211eafd9588909f3fae43aa54485ea3c83d6be7faaab5d6b71ea2f93e12aeb5787f2447aa9aeb14d328d18f9eafd9c862abc3d8ea48a5420c9f7584aa44f67faa9291d5aec3)
(br 102
(br 126
(k 6 10 0x33c15f4727e0e3cdfe938a71e67167c34484ea7992b2563ef50ff418ff262cf7991f19e8fca498a2488bb53eb9)
(br 144
(k 5 8 0x1ae2e59e173074355ef31d21aecf49e1aff09374bb427e2e24ef327daef5)
(k 7 11 0x3a5cac30ad35cf32d8f3b0acc4da1665cfc33caf799393ccd77f888c5caf1e64fb5dea1ae27e3eaaae44ae2249ba427cd788bd5da26d0b1674b3f8659870747c79926d71727a898c1c9aa1a95b5de6af15a5c9dacf16621ab379838abcb10b386d05ca6bbfcb7570af33e8e3fd063d4ff568ed3d53e1ea9f33dae32c839ae35e7e2c4cf86abde733)))
(br 116
(k 7 11 0x11f24d1132c1871f7fa4e8da7e16eff30cd709561a36ae5b10b5b986659fc2dccb868b75691a9104fb0ccb1ea65ade2e0ba9584aa34a0c35cac32ddfe21aad11ae5126889967f0e54e91156d159e4444f88d67ae5aeeb)
(br 88
(k 7 10 0x3fc3fc911d47e9da9f578ff4343acc64cbb5aec51d63ad120eafd6884ed55ea083579d7554aadc3453a8681c4a757c35e63141c5ca12b504e31f6bc35d639448479504e2136f353c3447ce29b87553b44399224fb15facf)
(br 144
(k 7 11 0x27d9707059ae5e6ff1554c5722aa7527d8a18b5b29ccb86b3c2441feaa47ab56e3d53e30c56addfe2dccb3447eaaa4fae4769493ab1449a22123551e596ad678b9172cf6bbac32de628e4fbf465bce0e1acb33150d1a262a1a7ecacf37f895ab43f57256d55312ba569fa1e5dac50ea4f9e61e55b0d6782b5e6b90f21ad3ec52367987976b3daeaf)
(br 74
(k 7 10 0x31a458aaf079abcd75ca3441d967b21a8f8d23d87f9fb411fed13a91f3fc418eaaf488a5c7c869498fbfdca4fd4b296234b75746daec30e5246da568918694b12b35abdfe7a818648d2e3f112565154d0afaaa9a758fb45fa23d0d3fdd6b7)
(k 6 11 0x15b35c5cbb4a0a2268d14869ea3feb66b9da1ad2535e66505113468a6d1fc27d5a869da5b8ad3147295a76c7d9e1a2e50c53468a76cad0d7f8b9256cf6bbaca0a222dc9cb3da2fd))))))))))))
(br 70
(br 91
(br 125
(br 123
(k 6 10 0x99d4c82cac1d6ad279768f12d4aa924152395a071f24694a222671147ee22e4a64c5233adea17e069f24e8f843c348fb4456c0c43c460e758b921a21e06ad8aa467f)
(br 81
(k 6 11 0x53c22b373fd7d2702634995a068709f3fa95120be3fa952a1d468b95671f14e748bb35d1214b414452aff)
(br 117
(k 6 8 0x12921c88a544a49dc949292a74cd623071033d85b1d33749b3cab84aa4ae509f2b9d9251254acae22ff)
(k 7 11 0x47c53972cf21a689078da4e33dae21482c7c4aa0b1b1a2232a4d04d14a93b2932374c9dca7f2528284a9d282984d14799e0877cc7c43b3cce444ad20421e3f0520a7492a61035d2b2983b44ff030fe2528f141446467f4a844a2a7ca0e7f107949f31f089988c2489534ae2241da2ff4383fa1cc322a91bfe0abb))))
(br 145
(br 117
(k 7 12 0x13e445cae9176f50ea3d53e222f55da244f88bbd51e5790548513a2859d179bced111458bbd4fead0ad3f95e27c1eb17aa9fd86b907aab4fe1eaad3d874a42cf16d26484f7444909eef55da9c729763d4932be424851788a541eae93984abd4255eb11358af1d2cf2264acfd26d7)
(k 7 11 0x952e4445d2545114ab944883fba4526229572c9c33eaa255cb1b0930f5948614aa0a83858569732115a5cc14395559da5651cad3958635d2b30a54b6af15a4f8909eb553f89507f90ab43fbd4f625656f71ae35ca52bd2a484f75688f11e579ae832543dab5ea0fe891fe578fead0ee222f53fa55861fec3244d70f7988479a642489aef5538fd04191e699d8958fbfda2bb))
(br 130
(br 104
(k 7 10 0x176ff3dc478871ce3e495377fc0c7fa2e2ee3e20cbb81a2447d4625644bfd7614c7f7bcc440e3e257037facc52d378f9fe1fc8fa56937b87f1257f8be91216599ce0642d3b0e7172565dbfcb73f1468d91b42d2b52c2fa4a5c96e06cf)
(br 48
(k 7 10 0x9fa2b032bc7292595baca727e95a262f90329a9fc5cf7418bb3dd4ef512b498e9222a8c9606256f70febb3adea890af7c8c32be7e16c932bdd69522e81903448e92267e1febb2423fbdc95abe623a62a2bd9e27e95a4c92c0c3f91eaf3d414f318b96c4fd2657cddd6ad)
(br 97
(k 6 9 0x1ca7f15aaf2ec535315d83d6be9fcc47acddd717090ab4e52232b758592248fa5576ff23e1d6f5177318b841c7e7ef7)
(k 7 12 0x3ac2e68f030b62249551890a1c7488344921569cc91818f55d8e912b2edf2950b63c8eaad57c7c4a84f91e8aa7f3b1070b818f55d89526f03444af85f1fe6ef575c5c4cceb5692a3ad7224a8912275ab4950d675ae69624a7aa633b4ad06f705ca4e3622695a4dd61eabb2222be5f7a8e927ef52dbae2e05b44656eb262bb7f9331eb174adeea7))))
(k 7 13 0xcf4d53b20e7599e177079d926177073ac9fc6d5e2375715e2dccca38f8952bd1f30d044ad9f2115e7589f89bba69b038f8eb67c2c41c90bd57634472906512042d88f27ee941cec13f41a6f4d74c2ca6a0ebb8184a96c25440cd6064ad317ad7c1127f818d7225eb3775c5c758af10298a8c1845ccc4819da0657bae564ac68c0dae20c43a9c81a249fa0ed1030c7d1286a5576ff))))
(br 97
(br 135
(br 87
(k 7 9 0x41c8709fa573110eb37a875bdc8786a9c484a7918a721dd68383fa9c875990720f5114e48e0f2186a548294e989ee22686bb60e3cc435db1b4ad0b6790541c3fa9c98a1a5ad4390bdc8892176a1dd641c26a1d66ad)
(br 83
(k 7 11 0x7bae4d106699e167d87ecc4fb2d87b27e9a9f686a43075dcb455d07759210cdafca49099acf24a394b2cfe63052d86d41cce9312b495d63dccd2af05988eb83c44408814867e21b219188dcd48ba051110d8dc85d6247212468bbdc88c1433b3662f5)
(br 79
(k 6 10 0x26e3f1577ba147ba6e3590e3dc4c66e92c444de628891b29bd4fe24c88a62f533a247b9261ef3141e227a843c7cf50ff2575ab4484d63988bbdd051d72120e8788890c1d263dd1111775c85eab9)
(k 7 10 0xeb254b92223ac5f9892a445a23d5728b16641d26cf22622dee3dc8988b7ba4cce27e3d6462374144566950cf76c4cf73fb5c107317a8eb112cf25b072e94141c56972cf76845def31106eb0b93444a913357bc1e2287))))
(br 125
(k 7 10 0xf3539ae7f03fa7dae414cd67c6c2b68aa7e919fdae1fdfebb088a7e0e29dfe21c4fcf6a767bac2464f539118f91148c5ca4491bf426b1183bad3e48d1f22a8f92d546469f13e7a893828a0d54d791cfcfef7)
(br 145
(br 87
(k 6 9 0x90c34f525672acc4463e539472edee24347106908eebb83a547f8e54ae0a4864e3fcce33cff538bb3b60e0ebaac85eead)
(k 7 14 0x1447e8baba0c758f545ab4434e9759ee1d7550368c2e9245d62220c3557abad5a242f55dc5cfe21a96aedfea71767ba3e7f8f71eabb3fb5c51dca394d73f83a68e1ddcb1b1373bbad26394958d172accb945849bad4ecf11741d16434e945c5c99a74c1cd78d890c5cff41d7629c74a3717758f52b43594c5d9d35b0449aca1baeaa7f0da68b5dee9f))
(br 130
(k 7 9 0x2b4b31d6225153ad3f1708b2be6e1dca747c75cdeb244d1f1d73749b3c1667e3ad5e88a2e4ec3f9ec489fabb8fbdc57a2e2bcce2bc95bacee4851f27f2515f317b8f752ceb09bbce62bb1d65dcad4eff)
(k 7 11 0x75c5c768bb0e574bae2f3f07f2ec419029a93583bae2e9f23e47cb63b4fe7eb5c1ca5b1fd217689b9dde624ef37e90b47c29dd31775b3c72907798f31e6cf41d4e1d643bb5271e7074aabc4f9ae9390719c52e4ef31fb2b5788921a3f94e9514f215d8bb4add6ff)))))
(br 93
(br 127
(br 104
(k 7 12 0x8f35c3493e53cec4793f1f29220e872568a9a8a5a1c95a684a9668712aa714e4aa3cd207e8f29cd70b25983fcee0e20f3b47d3775a1eb31911e759663de630f11e23d2a4450efb11e23e98a1c8f29cf624a8729d6623c496b65b6631114d43c0d1305)
(br 83
(k 7 11 0x21df691c343dae42e4658c8954144ac64d33b0872461a5c94910f0d0b90ea8943cc48697321244b611e59a547ca0ead34cb45c85692a59c8e92415212ce4a19c829eead9885999487256323dc9521e1aaf07b1fc82c950e2ccfb35d721ec43bec226db05568a4bed2b11)
(br 92
(k 4 7 0x917da1c27c839fcd788a06166f341d5e8b)
(br 74
(k 6 9 0xa4b5c41e92870678cabc1a51e23241e92514383f8e699123a49455f210a4a1df71103e4b3259cd1e40d116b823e065363f19222fb438670b68f1d659ab55e61)
(k 7 10 0x10f0d082abccab31214c9032bcc23dd2110e831073ad0e4853235c7babc87309361a8f22247c439ee82c448f94d20e0719434829ee40c82c450f2530a24061889cc48532419a51e3dca36b834a448393141c7dc5517114381066383c84f708759c3c59c155ead)))))
(br 79
(k 7 11 0x9090e4ed0375c34919ee87bd421e1a48ceb43cf77aa9c2467da1e7721c918391f14f1175b443d4ee22717227073dd4a4451923f4b147371eefb23e4c5ea29c98ab73341e230f43a24484888f591c162e3b490c8c88bee0e2be9ba87471d7112b7231237e8f575bedee47c41d0e90c44af24229bd61eb9)
(br 121
(k 7 9 0x25513293211da8711391a0e44d2120e872429a9da48646f587a9c1fb2347883a3c51d35504a583a1e1ef714a5992117256c4c2ce4295918953b4812422dd1c12a18d4e3f90c8e0e09590c8dee2e4a3a6a2e4a3072941dca7909478287698c6143ace1eaf)
(k 7 11 0x10da0a6268c1c23d5e2563ef70ee7b8f721eb953c8c419ae5383d64289c8c3d6464c4eb88c1411311afa1c91b5cfe1d75f12c813b47591143c1475c8d1e10ef70a1a1def110f64450e6b88f121a1a62877bbd61f17))))
(br 92
(br 87
(br 69
(k 6 9 0x769fe510f28126ea39ee3cdff05121a19212c8f35992a243474ac83bcd9a3ccaa9e647165ef230b333cf24aa2648c7f90eb31feeb33e562544b5da7fba67e13448966430f)
(k 7 11 0x89a04a39e61dc6749ccfaa89f96d0b6b9672305b679d6599354b491167419fc3c6b931485e64dc75d1c8aa62959d6f7828599d693166f3242959d6cf878679d72120e7bc94488cf49c9190cfc95895b3e1e1dde6b30f33de563363675b5e465310e7f92343de6194850c633a043dd2275498d73cc7f9e70507f66c8c6792643c3d66a7))
(br 83
(k 7 12 0x1273f27c46505334e93ed26cf1ae7f9fc6790e13e7f9af112665166a2c3ce264c5558289496cf524c4c6531166c3c45d293d61e27d0f33e263d5111ea888b6d1d0b57d270f02dd5d26cf3fe0a19f0f4d427d061dd163dc5c3ed239d9177acfdd2eb09f8883acfe9f919fe10f8bc4427cff231aeff458339af2b3ec919fe87a2c83bad26f7)
(k 7 12 0x22d033ad23206445eefb14d485d643ce619c919cd0f3acee20afb81835cfe3ccd77e8abb5dd635d0787a04829d2910879dc8248c8ba488b83c8490a2640e0ad149b3c81a1e206689d443bcc1ccee43c3d9e1da7fb3523126126cd3a59e2171143c3daeb3)))
(br 89
(br 103
(k 7 12 0x1fe3368e7543c91b9457bcc7f946d70af798d743d470d10343a0a1fc40d24a71e624e1f25668f335d1f1ca6bc0d4689256799ae29e1e43cee43d264142d85122c613fc8d0f7284de3685b5c9094ef31e70520a46de64852d2424de831b7687385c3d5ee920a878fb8187f9da87c842d8fe39ba50521e8757ab4798e99191f87887bfe0a21cd77e8495ff053ee06d1)
(k 7 11 0x87a54768c2185124a872c8cfb2568c86192c3d1eff1231d24abfe5641441d2b237284ac8de63fc92bcd0b87abc7f95e27e4fd4657bfe563fdca3a4ff24c74c44a390e445318bbd4af87a9c2bc7f858a37f8f50e61cd5f0b28288bfe1e1cc3d4f349abc3ce96859fe46d70919f687ba487c1440ceb9b87f256eb7d91187a1dfe20a87bfc7fa1eeb539173ccff2163a5ff0f48daed1))
(k 6 9 0x21679a7e91bd4e91ea12b91bd487ba4b68f08f7f90b0936bc8dea3fd0f74a9c49a167f8f33fd0b29507878e535c7fa93411eaa4c443ce92aac864695))))))
(br 65
(br 135
(br 87
(br 82
(k 7 10 0x30c4f8953dd874d1867f865c2c65bfcee30d23838c348c56d2b92bfdee6319a98871868776290d3dda3290e93dc74a74989d212e1ab1658e92c4f762bcc1c59a688889534ac7e6d0da3f50da095b969c4959e58a87)
(br 117
(k 7 13 0x3a8cb31bfc95a16870ff958ed5ca4c1f9da4155a3a50541d969f1eea08c582895a68439372234b31cd53f10e82cad410f27b9313160a714e888c849abdc88a1c4fe6295c155a2831f3d4c529719768f721e1ac3)
(br 131
(k 5 8 0x5c9969f15a86976659fa12b0d76b0c4999a12ac345886a042ca6286a7d96f3)
(k 7 14 0x65bd4b91317f8cd1e676d7cc6b108b7b94ec3196315ee9f13e335053dd862c4cd414e9858770ef47126d709f45a56f79197c7f9862e5e619624e1af342c79cd432e96ff1a311318ee3fd0b9591b32d3e1969f0c5435dac31da4094e619270b11e596564e473858a6cdc7765bfc5c8eef39f8cb2e432cc6b127e95b0c9587aa1b534fc23d4e7bcad9a62a4c7b90565a7e466d))))
(br 97
(br 79
(k 7 12 0x14729475c8c8da0e75bb410eeb8da0e3dceb2631b41ce22987bc8c1134b7bcc4abbac75c1c7f112567591314f2133636299533ede64c4a9c844d52b4c6ae9bc447ef50e5446364dd07459f622321415d63acfb7ba147d91b3f853a0f2126292a0ef72630575a4c4c60a9ba0ecb)
(k 7 11 0x98c8dea294a5cc6228b3eceb14b75a7ecb1075d9117d91145dd68707bcc4be27e6721cda0ce931ea98a1d1248ced4460ed71fa6b9f642c16c853d90d83aec66bee5a256eb41c7b9578299b318886d21a3dccd989ec276627da1aeb222897a87acfc33cc50d2247b41c20a869b47527bad26a7))
(br 93
(k 6 9 0x75bdc1dd1175a9c3d5111cdee29dd61d6ed6b83de6311098c45127594af543c5c48d625290e1a498a1c2da9cf629495bac4162f3188996ff)
(k 7 13 0x17262bfc1b5263fe3248cff24e1a1fe5b24d1251c2b6fb35d130b21a989af237a87b3a44396c21c519da669d4e93bc441b47b3add2f52148d9f63dc98a82cd448f65041d68b053b5d6935ca9c52cf34984358b170c57f8f54c47f94b0d1d63cd4ac58bbdd1e3344157266bfc535d28389d1470d1d2b92424c60aad8bbad3ecb))))
(br 130
(br 127
(br 126
(k 6 10 0x4852b47c8fae452656d1112344bb918438ee5391f2b75a7f1917224695a7e75688cb10ebb2dd1230c51912bb32cc49f857cac95c65d62572191857cfc2be8e7bcae62c5)
(br 102
(k 5 7 0x11548c8f47c51941b6ae4818fb9fc94518711944f893389b55f19)
(br 86
(k 7 11 0x24c75abc43887888989844893f989a3153495ebb0d227eeb4992b3ad5ec313e1b498a56eb57b2c4999627e959849fc555e137494c34d1418fc5606b70525314790e695d99611548d3fa4a826d0e230bad5ec5)
(k 7 12 0xbb48c57977312622ee46c50f34ac9f57925344951d246525196e93469b0312a749a21d33f95abd6e2dd2527f31344256cb4fbac749a24fe56af618c312b1f91f4dc75caebaaf629b42555e08775ba4955d9190af38c9495618eb30c4450ebb0a227cc20a29f38abd8a9d))))
(br 123
(br 91
(k 6 9 0x254d10c23ac94f50fe206719294d27ea6c952a4c52b3eda20ff234fc47e074d7a9b43f9724c5234ada247c91cad2afd03d3c87f3a8af2447d9fce24449da564b3ecda32c90a0695abcc2ad)
(k 7 11 0x1264fae43ac694790ebb0f949888c5d1ecb0814451e3ac95b35260ea1945f1855a29ae4a3a221c646c54f8f948c669724552362cade6af26e27e3e0fe909227ec7d2645d1f888af27c629f63f6624c49144521aa911bf9fe46c3))
(br 139
(k 6 9 0xad13234a7e88b0c2b5113f8ad3d51ebb03b9eaeb07aa74ad75c458640c445860e988bd53a223554c55aeb65a7c7c976073a6ba44b67ef5368bb0897c91f8a93b0e65b9fc0d5ab7)
(k 7 11 0x32e6e8151c13f7ec8c629b419d72f9a3a4c3bb0c3e6364452365861c6cee9f256818a647a36206ad8a862d642aec525d1c628fd236abab572937ca1c9f976918f57c895bd4e91ea74865ba4a8922f5a6c0cda12b4fd465dcc4b927e7ca4630c912ba55fa0e27f10232cc218522bb2460e9259b67e8a86d1511e88a717cabc22522908912047d9c49fa2a61a885c9135552430912e9a0c0d5ab7))))
(br 125
(br 91
(k 7 9 0xc6953a421e3e20e953fc6c4fa3e7fa8ca78a7cb5118392924694bf46190ead8f8a0c7d0d2464cea64c4f995cb5febb04a9d27f8384395af98fc0c818a7cb6668f89d886cccff5f26695d3c81c7e521fe46f7)
(k 7 10 0x19a5d826ae975a7d870709fa8d9a29d8612d74a9c3ae564ad339686322a7cd4e3e875dbfc5d89f2767aa5b3f1fb1f4443f9074fc8d86f714e3fd4621c930f7889269f5c8ff28c48dee9f629764fc7faec2746d91bdd86d7))
(br 127
(br 117
(k 6 8 0x24c9f29cc51624dd2b57858c1c86c5d3ecb25653865c84e94fb0c1ee2e10d31c1d5e277170d257cac8fa065798481a8d0e28d4ebb)
(br 93
(k 7 13 0x2469fba43a6624c56210e6bac4539ae15e8fcc4d143898a1cd758d4c6587b20e872d9853b450f68392314d40d0e7b12da5a8e9fc1e1a15f23768d748c439ec578c3074ec848a94a4556340c53cfe1a4542dca79da5b3f76a8c1ed5b4c41861b079d92152e4645898add1f4dd23a99234c656fd)
(k 7 13 0x30ccb0892e4c532e622dccb9f8d727eb166a8c4fd8a0995366e8ba7d964fc28d4a4fc749474d36a056f03246346760cb344dae93367229507a38e918b0d48440a625c98b237994d4b43153a6693131466ac46136cd4a686d43a8e315e70d162959a345123369473ce0f21a5868a96060cd3a5211b66ecb1d3072dc748e94c4fe1d281369fb39081368b1335fb2b047b34da1d53b83d1e7eaf)))
(br 107
(k 6 10 0x3ad3f51c2be8f1b11b9fa2a75c7c4f8bb5b9870723e45606578ed75c2c2ecb7818810b162bb5d71710757bcc8d82c67e8f93af51eaed5d84fb344993eed3cd5e18c9327dd723)
(br 131
(k 6 10 0x8f96275b2c45d0ebb045bf476bad3ec30bb748bb7e87f11ebb76adc5b9594f890a934724cb727e9a30c18c75a0adc9f059d7672c36764cd0da3a1dda30c988a5204b186b2de6af)
(k 7 11 0x7ed1c931d67ea04a521a2c59a7583da1a95ac5fb231864f92127e8e45462bad0eed01033974c0c81cb61646ca311ba084fca34152a2aaf76adc14676ac5d609fba596eb618ed1dabb186eb5386d434204a32c40e70b4eccb36ba69b033b56f17)))))))
(br 60
(br 135
(br 103
(br 87
(br 92
(k 5 7 0x21c750edaa9d23b4d645a7c4648d9d7379a91f4dc76b5e7e4b65693)
(k 7 12 0x10b3fd3507fa74fd38acc5893f90891a533f4d5413895b06bd6d26439c5670d21a4b482a2285cad373b885a2282a74ada572d1ff0d59ba448d96162439dcb34e8ff4b458bf516d10a53f8714390d14158bf490bb5160ff48e8a257719aa522569d3f489c36827149b1430ccb3f9613a50d1cd3220e9b9da6b4f8ed26eeb4ac732cc9594d0ead))
(br 101
(k 5 6 0x8c98a56a8c5c83b8ce7162a4c3457220efd6190d1ddd69f)
(k 7 11 0x4b451c344b51f434d751b449692668b0c3b63e8891f4fab47691647c898be43a154612ba2a529a9573f6827149b148da567d9d24343d8a543c7c1ec87689d31110e6692b6ba4ce24ad1906719a7721cd7498f396c36b6252a0bf52d1a27489328e5a4718a68ce43b90e899bacc222fd4b5161cc3b6568fa6e838731ac8b26c44399dd3e227354acc541d26b9)))
(br 87
(br 89
(k 7 11 0x20a19e163ac67265290b933c168e930eb83a8ec310786886d064215a86a2c8f0cd2e5266724a5c9de8ef3082d0cf31328f238993bbfc758eb618929728b2ede6464b9345211fb2b15a66ba6162b4fd15b2509b0d3adfe87)
(br 117
(k 6 9 0x47bfc4147149b14132829ddfecb18a1fd2ac311618dfe28a8b6185f5146328a6b4f8ff24a95d4d1143ab430d2a26e43b0d5a50447ac44990f21628935cbb432d3e1dcd79188710ec52423bb2dff0d)
(br 82
(k 6 10 0x10b3cc88a4c8caaa12d079f92795b0c8690d76aec15d0722d2a1d30b1d286bfc102f59f9d22c48186bcceecb01ac7eff42cf34a90b3cd161e6714985d9c50ec5)
(k 7 12 0xff30c62a4c32d321ee950c5255ee8b61845ab4cb2e53e08f1dd96f511647b4447b1422d3eb908b61a54a21861dd969923c5c9969f0c34a8d762a4cdb230b9498cb1fa769d2b94f82fa54ad12abb32cfd12aed61843b1449ae44855a25a712c58a1d2ed5ca2c749351aaec458774fb2de707))))
(br 79
(br 101
(k 6 11 0x66b9488c5cff03dae4c3798671ddfe3d4e93fe2f3f1861b572434f58b836ae4ef231e64650d3d4e98b8bb3ba94256ad4362eeb1295c87eae511618b930de707)
(k 7 10 0x873ac8b8773d64610f1183876bd5d68f1517a8a79fe89a9487968d147c8bbd499a0f114ea242247b1463dcfc3dc8c76a470796ae48fa5a929ea6889d3d482c962208710f2575a0f1108bc452575bd55a4a43b6463b5d621e0f110893b646528813b5d6f5071529d683a4d72c3))
(k 7 11 0xa73f4a9724849bc4440a22f53f492a866285f14ac59fcb516c32b641de63adfe4d456bad86444eb59a1c43899117889ec66a4c889d6877f9113dcf51eb171073d9eaf30b3348eb88bfc3fdd61dcb383a1d7650d5b3acf30f3264434f7179f8cd919171dc484774c935505398bc35d6ff65a3c7f8225ea75c5cff5d89309985a1c24c8ba188751bfd6611293127232224990f070877eacd86d7))))
(br 125
(br 103
(k 7 11 0xf335c88888a1cd77e8409a32d15b113fccc4390d1e656cd6ae0e2933693f1a2619115ca7c26a77aba925266ef3222d77ec6c868d135d6e3450d598d76284f90e71568734146ba0e5b8872de0b2d0d749b3573032564f9ae27cd77e895b146bac61a11f61a1c47add5aeb)
(br 91
(br 86
(k 5 8 0x3dd861a263222689d52a7f21c30dee8183d8c71175a7c3ac87a59ee828689a52a8f)
(k 7 13 0x3fdcb0d13ae90eb9282c5073ddd64a5ae71868bb3add28f1d210788cb66e1632d3f692083a1c9a36cb488a764a2c44f9766b9c61a891264387f23ea359835cda26cb4fd4351235c7b9765f47b4427c4fbdc959ae4fa8e5a11f95a8c2ce3e9309a9f7eae42ecd74e8d78692d1233e4fec30ee3fa9491b5e821d69d0294febb83cb41aeeba4bf6223f47ec1da295))
(k 7 13 0x3cc43aec758eb61a7c07f93bcd9a1fc398ff3328c1a55aeb4398620eb126428cce2160e9f0f941ceb1a2ad8f9252664960ead888b8a8b071f2a326e93a66569f22b60e7f96a1d76ff14a8a83d66a92a1a9f758eb13f569fc83a4623f154fc5c95b233f8ad75894ae491b45fa9f61bdc3fd8a3ccff51888a5aff5d9471d69322a75896ccd237bc453e24cff27c96a2a919277c8f34a47bc8cff9f9fd86d7)))
(br 103
(br 155
(k 6 9 0x9b0f34db2c2cce94e8b92ccc57ec6c2e59a1ca79acc345e6c57ea2c749a2126876295aa318a4e8a326d5aeb1721fa8b6288fb448d996e94f9553a435a7c9b21d5aaf)
(k 7 11 0x4e416c5bb2e2f3328e9c8932be7f2309322c8715ab77f8e94656d0933b90e5bae68e2ae77206759fe871a25c88f56adebe28eababc56bae472b2462248f2b56e1d64ece44ce225b48e2e16ca315aeb19b030b6359264dabe8f131d26889b628af5c9030b949abca3958af48d3e3a416f4999b45ca10e5b13e4785b43c0c4d90eaf28d5b1f))
(br 123
(k 7 12 0xfe4f9f228c779fc944fcf93ae4a2de561b4fd8fd2c8ba561865b996ad2ee3e0a324d6f3f0ad90be43fd5aeb9291c15aff3cc0ff65a228b569e6c33f8a327e8a9f2c34f8d131462be41ff2156bad5f3713e12a8f75888ab4a1921ad8b93fa7d862b4b9172955b847ab4b93145da56d109b22d5a629727f2423f46d68a555f23)
(br 127
(k 7 13 0x4ad254ccc32663faec2bcb72d856c0cb72be6eb326e90857bf4cd5b63227c7726e12c9b11e3b96cdaaf15a9d976b792cfc175a096d88d255a6880a381d0422edb11a4ab4c504d9174956b466e0a0cdd3ecd8cc544ad8a1765b4de4a18b2b08712ab795c65fa16e578cb90cdc0b721e936d88cac9bc955aeb1763accb2ed3e1ca56bac5692abb5b89292a62d443ccc53f633211fa56b455f23)
(k 7 10 0x1d6cb4dc75d1c749ea3a66e8a8f52e4ad75c447585155aeb6589d5dc8c6193e26e9f8a96615a32d3e717c861ab4bb05c99d274715a5c9a23e5969f91abc12ae99693a0e94f91e7ca7f03568b9254486aa2e6925b54944e2227d96ad7580b74174cb42bdd29d1413f89f96cf95d81751e7321e06454f957ab42bd2a242955c844937aa92b3f11e4f92b2368bf63eb7))))))
(br 103
(k 6 10 0xc540ca3cb453a2251e06ad1376884d93e49b145393e29c6749ae67efd0ee56ba44f8d721aa775ac453936478a71fa9f99c444ce6bc0c7f8f3a0a230f499030fd539ae9325679acd16cd)
(br 79
(k 7 11 0x12688a46f722281883a4d23246225a3117bb5c818f94fd4625b237bb1440e0e7b8295e70f3dc4a522122e979a470710542bfe5a43d07246f77eaec41dd21fa288731fcda21a7f4494c4465a3692d3fa1e0fcad1223fcb4fd91d0c8a92236a1e9199c3465a3f6462b448a1f2d88c1deec3)
(k 7 11 0xfc48a1e24d5b5f1262f887bcd9a21e3ce0e0a3a4bce4ecd7f809ba38fe5ab120a41d624cbfd768f18a5197605f0bf3751b1479ae5261fc498fef761b5c3fcf62bf0f3fd26829ee25aff5d87b14988962ff0a37fa1e936683f8bb2460e8299a127291ae3fc8def3f17615b0575bfc969ea13d26889ee2249366c3d86a7)))))))))))
(br 136
(br 105
(br 118
(br 102
(k 6 8 0x43c9f40dd240d491cb2325ccf50abc5788d0f536a1c26f0b43abe1e08723e56e910e87a8450c0d9eb3)
(br 98
(k 7 12 0x43b3c3ba068f8b121dde143210ab778a59b9214bd377399f031def9a2abc25c58a6ca57389712e43a95de1d4911df2310e47a945dbe55e3e490c0d9f27090be50e23dce14b0322ef94f88f48c4f92143be55e11e4da8a13650c853ef940d9f13093242ab21e4e4861e3a44e50f95a1c4394321738a2ad28725ea314606d1a459a2d553943c6c9ec3c5590e09748e8a7550c85def5)
(br 91
(k 7 11 0x1132511f0d0894351e67ba40e2cf4392f3a51e2069120d1224442e5e245d28f93a940eb0b454cf24ef950881c54cf56abc49d224fa5e2448347c9f0ab81a3d4a122a12b59e2328f3a4a2a2427a8548a85f3131f6434cf93858a24ad284cf8b88ca247293e48a84ad97bac4667209cbae56272877ccbc51c7e362ec51ce45da72f911f2b93857c9d2f47e42f5)
(k 6 8 0x2c8cf2b146e52b50f0ad3a50243abc4f82ce1ef513e55ba4ad5784390693ba42be463a52187bd5cebb))))
(br 83
(br 102
(k 7 11 0x2448d21e0c70f46c2c1ee835c90d58b9c20a711d46d97893bd55e2bc58a6a6d162eb87a4c1b50722a83ae43a9cab39787dc55071d67d86d85accb1878f541d5e870ea3dceb58a7c7295a22cea0eab9434eb8288797287045cad727511648ac5f6cf)
(br 92
(br 86
(k 6 8 0x3ec499318bbdc7d92145dd3070e9839ceaf1ce4a5054ad3549c3c50c555d65949bbc0e69b40890c1526cf)
(br 70
(k 6 10 0x4ed2721c919219597c39d761f27daee66455073e6424f08b48827a1d76f70bb8390573abc8285990921739214ac9143bbc3dc7bca5054984b20c83a4dce2250f0f)
(br 150
(k 7 10 0x752ec7c8e97db3c3a8a34987543bbc9399e1f707498f73ec77c1d0f0f0f73a4a34096e19e554bb97be4ef27667a1efb1de87bdd0e6d122262e721e48b3d023bc2261e77cc4779f6cf13648976f921e5dc1d0e41c83c845799ef91f72b20ea0bbd265d)
(k 7 11 0x3d5ce67a0467adca2a5e54489aa8fb3d451c3cf728a1c2ed0f438bb4087cc54f71d70f10743966ef1d23bd0ecf3a89110f73877a452143c39bad9e8120e7b9de8790f6790f75a4c879de7b8f77c90f83a1cbb3d))))
(br 122
(k 6 8 0x1261b4eb4f905988486472f86ab443d0e21a74c6c91bdc9ac3d3ebb0ad938eb48dee3dd3e0ea56d7428c59a1ebb1b03197d317dbdc91c865eb7)
(k 7 11 0x16ebb21a748e95dbe45d91ef73bc72a4e27d9621a1b6628706d7ba7d769b0ef868969cb05748b123c9f6587ccbc868917ba7d76083cb5d2176877ccbc7c9ee9f1f2cf5bc4c4350e678cf21a56a562b576e7828a110ee910ecf7c9deaf1451630f4f874cf4938e59893934c359e394ad1cb073dc7ba7c918ee1a65693844922738bb3d6eeb))))
(br 125
(br 103
(br 92
(k 6 11 0x95a1c9713645d2b8290f2444ed2645936757484d1d48192287c1c95b1481a566d43cb4314ce83936256935b92d2069116f2b15983c3d0ebd1d2499364cd2ead11621d360ea8728e67498ad2452ecd)
(k 7 13 0x2f42c57a912b423d6e43d662dcb312e43b1676a50b12681350ea1224b12ce7248847937451a52d56843ace1eff10d4d84168a1ce5e9f1424d9dc97931515124f50d52542875e89ca1aa10ea48a24319263d91ead5bbac26d7a5689b0ea33a2c56a3c1b6561c4a187a1d66cd))
(br 91
(br 127
(k 6 9 0x4951250a669f125a2ab4448b1162a54f86b568712b44965e9ba25772d0aa528895d83cae46956c545088ca0e5a3d53a20c8cbae1a2e448a0d5b39)
(k 7 11 0x4bc9f2cc7490e27dee8f08325a25a8697dee9f4488aba4244c641bdd1f3b145438b309e899d8f70ada2c563eb904ac4f44966879782f9399893952cbdeef5028a7117cf6224ad31c5d3e17217a892fa4c9c939508bd1225f44a1c56a3c17a934487a93a5ea245ea84ad31a7e5eeb))
(br 79
(k 7 10 0x8ba6c478874151744bfc8790f7bbd44bd05a2843be50f0ad4968a21e8798c55fe08943c3cf77a897a1c43c3c5465e106ad25ea125e89a2c5c489337a8892b49b17e5ef775af48a840ed251cb5ee0a597bddea29452cb499a1ea2a0a51c55fec5)
(k 7 14 0x41d313ac8ba8cbb22f0f22e97059b360e7ba3c5e85c8c53acb496a440f6cd5cce466a1a8bab52e4b4448b392844af4c511944a62135f2b996d1c5992d5cce4224b97ca2e19e6e4dd4b0629726d27d1c44cce0e22e869c45152f92a325c6628906345e0ec51315b5f2b9ab82e4899a93533cdd178aaec142b32ec59b1498a2ab99a8224dab32e4c58bc3d0eff))))
(br 69
(br 103
(k 7 13 0x4cd273c8e30d3a44c5257f8ff3ac1e5ca4fa961a891fe0f91caff41e4a869c53626c4d922ff0ae3bbad1226ccd07199bfc3bbad42bd0e5938ef1de74a1b2752899c3c4b66292843ccd2786b95fe09b0dc8799893c960624f0d495fee566acc45d074d887a947797a9193b14958ff87899bfe72194a521e851d43fcd64cd0e749365a24aff41c9b5e8eb0759cbfd9ab9)
(br 79
(br 98
(k 5 7 0x1f31743cef22e4dbdc26df240dce485de25b3121a5ea4445e5aa57bc4c4161e246bd415eef5)
(k 7 10 0xab177593148ceb4d88b9d6ff6689b294cd3fc1c62eeb58b2c7a8ff4787bba4f51fe8bc3536414f71ef1326286bfc7bbd512bb0eb7a897865a6e26f90e2435314490d285f2eb8b8449429121a50bac3ad42cd12f4cdd64cc9b91bd5ee24423ca19ea4b150f71eb4747a1a50be426e4a86baca390e9b94354e2e10e5f1633799cc5febd))
(br 71
(k 5 9 0x39c568c5335cf0518ca518a3d41660aff5d9ec7b8f53349142c637faf462838a457a3dd9aab)
(k 7 12 0xf5166ff1fe1572d1233dd568d5c8b93d58aef17641d8a3d5662627ab1448ae4629315caedee2cc7b9eac52e61e1c455d2f41e1abb266a1038c352572892a7a869c576b311509ab3879393e50724211e5a8792d33672b33a92d23446cc576b97f8a32cd410b341cea29475ae92b8bcb48790f268ea43d668d0ee5090f598969d45994b0f55b15de871ea126ad5c82e55b23758495ca56acc3350656ae5fe97))))
(br 139
(br 48
(br 102
(k 4 5 0x33c59a1c1cc7b5095a9f)
(br 82
(k 5 7 0x3dd3e28c8d13e9d5ba2413d7faed0eb312e17655bdc96bbc2332d5dbfd0ec5)
(k 7 11 0x13ebb1de4f96ea11de4fb148c89c9cb3b2ed0e16e51ceccb0c543aecaa12ead1665b996a134bfc15a8d5b92e20d3e10656a5c9f39839542bd43821d5620d3ebd13ecb1422b5d227cad98adcaa12e5bab4d2eb0b72f99e32c62a8cab7788fadc55bbc51956cf17a658bd5090362a7e261564faf44fb2c24abd4493d5095ab77584faf46793e4bb14989d6b716e4fb2c4faedfe91)))
(br 34
(br 79
(k 7 9 0xc51d24f52d62bdca2881b3d223a4c53dd4b1318a3d9964b533455363149b7bcc456b344c4e27489d12f98af512568a115a50cbdeeeb09b3ae321d7194495a27aeb244cd5098a09aeb0732768375936bd314449392a72d4095341b2e62ff)
(br 75
(k 6 10 0x1392b4919889166bdc7bbac3ad72818b97cb3c122a562840cf4912b572ef0418d6b9314f639456ae48c94ac54d8b3284b907b9eab5d6ff)
(br 91
(k 6 9 0x1ee48ae4891724ed313a54a831125097217a8975a1c123317bc7c3ac5694244a44f6cf0a14e8ad4887bab5125185da24b913d75a850e163312ec9d8b1a9b2d06ff)
(k 7 13 0x285222947b44a8c5c99a2f5ca2e52f5692f17258d15222e4c51195eb94414d297ab44953da18b1989d23fd8a2c6aa912fa6c508ef2628abfc7f9ed723bc9dbfd8a3dc989ef391121d644d1542396624e57262bfc50889989395cbbd3643c9c9d687bbcff335662e4f743c9e93d4550762bfd7687))))
(k 7 12 0x2629f2dc3dcf94fb1447d6e2adde284868f75ea24c54f90f3be4e911035b8970b138a7d9621d660e944cf61473b41a7c489069712d77a1d8aa51317b92b32d3b5b898c14f7878a312143c83a455618aab51a1c2ac874895a97778ab15a9767ae42e4b3438ab33d2e284ad4fb340a3cc5de43d42bd2cd0e6785cbbccf4b850a1c44b3d6eeb)))
(br 146
(br 48
(br 102
(k 5 7 0x7709f41abc5788f8f798a0d3ead0389caff43acc1ca56bfc2add70759887196ff2ad5e8f)
(br 122
(k 6 8 0x16e5e976f70bb4e8b75697b2717647d7b0f21e7b87ba1ee9ad8bd2ddd659d44759765688f3a59621d6721)
(br 82
(k 6 8 0x9f5ba3c3fcf74f88790d7fa1c9f5da24099cbdfe875dacc448914b89f47896bfc27e1af712287bbd0ec5)
(br 72
(k 7 10 0xf64f8f7559c455ba43dce936adc41cf72c85bbddd2cb0ff4393e4ad035b87fa1ccf103679fe8fadc3fd0e8294747e267ba7d7a8910e4f99e27c56dfe83a1c75869511ee21ccf7792f40dff2d36821e5aef2a233e5ab4bfd7ac50cb4b893578ef15e4bc0d9e1fe47bdd6ead)
(k 7 11 0x55d0f1662b56eeb0bb2cd1a2253a1df2d62a1c2e95a21c43974b14e91aaf08f5b976628cf18b21099a257643cbb62a1dfe0e262be4418d63e576ff19623c9f2758a4eccf56c843be6233dff0f578af256728cf56addd65511e3bc5dbfd0e19e5bbac24c9728e8fb0bfd5a69)))))
(br 103
(k 5 7 0xb90f93bd8a5ca1c669d68f28a41e5a529722ddd689)
(br 91
(k 6 11 0x1d3031d6488ad27474a25ea3a6068f24e899d657c1c244c68193ef714656966489124c4af418892cd0e20c529ea894f881abc81a9444a447ba42f51227295aeb47cbc7b9eb1f)
(k 7 9 0x1073dd47478ef4b9ec3ad123a4b93155e112913952e3d4a517662abc839eecd1129147aac3151e18a8f7b8ab2ce1e40c75c3c75957075787592287a249590f55a76c577a1c262a3bd61e244f5262529eacb1214b68ec577862a44f5335ee9f))))
(br 122
(k 6 10 0xbb4792eff0cb4bb9c39cf73fd0f628adbfd761fe8797d6687087cac8793d73c6c4353526b5b7b9ed8a2b4758873da84438be8910e3e5319ba0d7a20a89a257639d969f)
(br 127
(k 6 9 0x12144d3719ab30cd4f9661d655244cd50cf44392d7c88f1128720a2850e9f2cdcb311074f531439f24f6422ec7b1a66ac5226284d227cb313e41cb343aee5e25c43aec5da7c4b8bb43aceb70d)
(k 7 10 0x43e6267abc4495a23d9eeb0cf13e47cc626e7067a269110e55abc23d56cd748b775c1c6293d44c50913275b889a3c2ed0e55abe0e3ac86c4d9ef9087a857a6292e478eb4c4e92b56e262c521a910969ed8aa53340aa66a867a19abd86bad3ef7)))))))))
(br 135
(br 97
(br 123
(br 152
(k 7 12 0x53d431154194f4b11b52d062251a296633f54287043a2696a3ca4a5aac2849992fa5a0d3a9b95d94a0a52ca1a972f14b5091b3543b4411a21d3a8368845ca4a7a9683568a7882a7c87a5a0c4dcfe43aad12e5105918fd2848d41487a596348d56ef106575155c9d629df6286976594f25b4711b43928a797da1c553929e9990b2d28225c874d4efa7a6623497a1d751317)
(br 131
(k 7 11 0xe25ca2a66cf44a6ba53d43147a7ab28596b442ae7a9193d75875a9c5d89717d16b9a1c8421d234599615f23559d6ef14354ce211b4354d0e0d25299b29116bd0712252eab083285ae558952b4a154c8b3499a87a789f2da8714e4ad4c538874ad0dd735)
(br 117
(k 7 9 0x4843466afb0d19ac7c2f48fbbe7220ca753d1f10e32d7b439abd4a395da5a6a5063e107357d84b90e4d53e779b48a8714eabe872513e439564b84bb44950873cab418e42a15796722b7b07ba3c8451e5255cd4a895d544aa91ae7172968fbbd073d)
(br 145
(k 6 8 0x27a9091f49438cf60a2e4a15e838cf52555d641174352dde55855ce5250be3dcf57a0a1aecf62ef5)
(k 7 13 0x3f4968a7cb46d7db4490a6ac5143909430c5255167d8f6872aca1c5e6af5266a18e54d697251350cb22c7b9b9f72d689177a866cd4ef45e4a1eb351a33d494aaa4a3467a3f53d38ca42ed1b3ed3e314fb4bc5eeea50ab9e937628ab2ee3e24ac547e96087a7cd45c98a68d4c20cb9a7c5df63443c942bd11a4b87b22d42871424b9253689762c5e8715)))))
(br 102
(br 80
(k 7 8 0x3ad0ecf19e8388d8f28375a7c398839cd0e19cf641c339eceb41a9c2a8831ea573c8ff3ed35968ed3d4769eb33252838d90712b4d4c6834ea5c2cdea3f421d66f59a8cf10e598954bbf45989d4bbd656af)
(k 7 10 0x9729c959ca8310e24c729349d4b8b320c4ea5afb53867a4c8704ecc54e831074e872acdda978c9c49891a4f838cc52e09a9710eaf598b34c40f69d989c54ef50af0877588bbadea9f3c8af2569a9f6a72629f41ab41ca8d538792ad9e17c834b48cc6c41a74e54b90719e83964838792ad2b67d0c8399f1f1294692e43acd5e95))
(br 126
(br 67
(k 7 12 0xa1314959ea9501eda28d538974cc8311627a26a3637295c9352747b5082aea59c52f2b3bd8b3110629c98a96ef508ef628ef1e435e6662a2d731511b54d2f6b94e252b93d4da46c5392b0b5789762acc6291f3ed2a09a9aae4f2cf)
(k 7 12 0x711ae2ad9eb91425e99ea701fd56674f8ab5799e20c4c5068b08a99c8b41cf5ae6b1061c4ef598b325d422cc9715e4f9ae4baac65b3da2246598b34b9aeab7a84a6468aa7c59b5c94a5c4f5164f66acf5c9e414b275787f1563facdae5391f4d472d2d3d25672ca4b494b47e46ab4b86b9e445aac72a6a9767a5450877cc51533d724c4cf628469df3d4ac2ed0a95a97315386898a5c9fe98cac72c7d2f05))
(br 114
(k 6 10 0x12aab12e3ad062cd5e870b343bbc9897a3c9254abfc7581fc674f94e3bd1f4ccb6d2d0ebd15e538bdd2d06ad98843906ad08398a35a305)
(br 117
(br 87
(k 6 10 0x2ad2a790d10834ea84f22860a1e49120d2a971254f6420f2ad1dea1254509aea63bc95a1c1c4a8711428582a9c689de25438a62ad27aa1828909acef12a5693d50d4c539354ad0e0e2a32b29dea87)
(br 131
(k 7 11 0x27b3527a4ec8427aa12764282a9cb1aa613a3890a3cb4417d562757b3597a0a17aad0919ea84399163cae6429f0ef2ca6a2434327aefb18a127aef4d6a20a750c844652b352622ae8ad126228b5393bbd3a87)
(br 65
(k 7 12 0x163a8bd4ae8fba88794e87d943517acf52110aa8c162e9f117242ed1174ecf4f23b49d4a850a629d82a5c46c9d82a9c15a897d92b4f5423bc9fb189f296ef3c9470f6abcaca727ca5a8eef4e84e6aaa8cac9ad5c7d9ea1c4a19ed1e3687)
(k 6 9 0x22467a5476a5c4b88fa5d724a827dea891474fae57a7688722e8290e51dea9f569e4538f54152e2b4f53450e29c82a5e361fc8710e53a34974e8cf0f58ba7c2e53e9724a7a95a59a1cf26d))))
(k 6 9 0x2acaca968754d2b4845c98a4d60e2a6831fc96a2a4d60e876b8275073113f0753bec5794e22f2d2f48d1e5aeff22e4f5ae112aca7a874166217244c5caf29c3cb5e46f5))))))
(br 87
(br 104
(br 85
(k 7 11 0x4790eeb1b4829de1d3071b4679741760e6794a5919eb181cb49889520dd67788a99e8390765d16069d04590e7723c832a83ca74478ef439b4439d68a5284b9e48706d96aba955cbb48ca3e8a9434dd1f6789d919594bc67ac64e0bb3d25c47d2acf6b84e8ea6b11e5d11f36a1c36ac662fd)
(br 67
(k 6 10 0x3b59e4f5317f9ac17303768b3172cf25dfa25d072cd5a8b2064f5fe22ab94c5fb2b1fe1b662838a2cbcff25f072ccf2bb12f4183884b20d1e56aec56accf250bac479062ccf213153acd430b)
(k 7 9 0x142850793987735a5435a5c7e8971e5da8b0eb25dfe22c837381dcf28b1169767ac4062a7506637f9ce0cb3ba5d9ea50568755c9e49ba85162850a1d41ad72794b89d3f4274fd9894ac50713dcd63aae5069f)))
(br 118
(k 7 11 0x9711ab3749434f542cd0e73a8b33ad0e25450d3d4ac8c6bbad56f510b2ad192859ae5049a5487246ab5cbbc6785915725668e733d5a335422844b956509acb112e50957276288339cab09520dce41d56bb1254f61625b0755b35d227c85a1ccf0eb2eaac1e5264392d558b4738eb499073ad3e284e74545dc1d0e3ad9e3ad07559648393d948b333ceb41e4a3a4438f36d0f3258ad2d7303)
(br 83
(br 103
(k 4 7 0x933f45c92b989d222c58cc4e97f9fa9719aa1)
(br 115
(k 6 8 0x3bc43cac8290b43acc82a164553141e6a48c35d269710e3a9ea82cc656cd0e24191513531c1cb3439152573141c43acd1abb)
(k 7 12 0xcb334bd26a335fa632627596617315256eb2ce0a5e8eb25cae32c669968d0ad8aaf4c6ff0f7948b352e0a3fd1b217532cc8c9727a8b37fcad9a19a6d3ac7b99a74a357a9321642e56778bb0ff42e62ad2e4e98aa0e272bd758bb1d25cc55073ac7a91b7494f5cacd1a216fd20e1fb0b59b354287)))
(br 69
(br 94
(k 6 7 0xe91fe1627155a3c2f906c50e241e963ad319aab42f8ca438cf19e8574907286eb1d667ba44995667b5cf2b9)
(br 86
(k 5 8 0xc5075b2cc6ff1664158ae70979498a9320a4c4f5629054a5729f20e4b9312a6b341d7625d8a87)
(br 126
(k 6 9 0xf514a59a543d53ecb0519193353d2e21d6648c4a8ca9710eb39493d0be8520a559962ab91565993d4147aac52e505de27ae72ac82d3e06c51964652a35d8a1af3d4d572cf)
(k 7 12 0x266aea54a10e72add24aaec18dfe67b2c98850c0e8ac51072cdd24a8ff658b34c5231df075c8ef14a598ab83c0d8a19692c0d9e0b37483a60eab4aaec7f99ecb2ecb41aea541c7facd2a09531bfd962cceb10f151d648d072cceb9e8b33a85597c92a7a598a9e483a2a59aec255d6575217bca5728d))))
(br 146
(br 41
(k 6 11 0x1eb2b3ac1eb532cd03a5a5611b29172bd75a4c62972336565d866a0a74a3474a0d969f33c5c8eb829de11a4e93ebb0d775af4918974eb35ea254adc84988bd75cd462bbdeeab)
(k 7 11 0x23c9511e9d2b4295fe4fb2cbd12a4799624c85a1d66cd2065690b16c6793e439ad8a33d96970872c8439651e0b2cb2ed5a4a4bb1fecb4aa343d4eb5e99618dfe4a50520ebd498eb41cbd22a83b34c5438cd262c518a7493156b2d3e8307ba0666a3ce223c7bb2dd21d67baec52b2c4d5eecd4a9033dd8aab))
(k 6 11 0xcf08372aac395d30506b6697a3155665bdc359762b4c5284284c54391e7120c5994a67a5656ff1663fc66b9e565ebd46798a166ff9e8e7196cf15665b363239c5da1c5160e334cb8aaadd303))))))
(br 93
(br 85
(k 7 12 0x26222e877ba9425b077693120e98a1c22a74a1df617e0f4f4f94f7bae42f93143827b2b7498a17e628b256ed738989354c5f6877bbd41c4f52e53e494f52e4839f6768f58ba3ea24c43460e894e917494b91259aa2e4aa1ca993d4c4f58ba3deeeb1622e67a7492108f388892e4d143bec958a676bd4f23b47693168bf48ba5efb968439fa7aa947ec54439d33112f9aa43074587dd4deed7)
(br 115
(br 83
(k 6 8 0x4ae5a7bcc4969ef4f1d245c439ef3598966f5043a5b2b9883dcad66ff0fd236f54384f656fd3d51ad7)
(k 7 12 0x10ea527a98bfc2550ed704ad753d4393e9abd412a8752821e57310b3438cb2392b4c459cf4be41ba5fe14a830bf3307b43d3dea17ca52348d93383a1dae8b0f752898c14f75c859a2b3d6b859d15351ef310f65454a1dd66255af3d7ac5c748a56284b6068748cb314f96c1d72272aecac4f62f232cdea12b52966f541daeed))
(br 70
(br 127
(k 7 12 0x25a2e489a8a1c4f87d8f74b662892550e10eb313143a25ae4144492a8711298c5d1e6122a2b6624bc7b599ae8b24a9e81350eb3a286bacd1622e8f08398a1d3a4f4d7087aecc5eed11532d8b31b496173153acae113312cccb318959664ae62872e4f6a7)
(k 7 10 0x1ea8f1055ca9c7a8909ee93bd44e9eeeb538a8bd52f6bc5c3dd723ddd61fb2b1fa4c5ee2e4897dcd441e5a4d5537bb45ae26244bd4968eba88f59eb5c4953d759ea56d4398bde2e870877d9ee29c1864a53a1c41d3a29deed1758759968f29c95a0a7ba25ea4154f0f775c848b9ee82a42f51ee4c4ba29515a9a1d729f))
(br 60
(br 79
(k 6 7 0x344ada24a519674852a751221ced275a2eb045ddaeb4789d1ee43af512f50f57d88b3467a41d4f3fe5a21c83d2ddab9)
(k 7 11 0x8b9177aa3c225151f64962e49456939b6cbda2eb27a9abd5ee8712534490c1ca9a56fb052a0c2265e6d7d93d7ac5d0ed707595c9e92b828689a4f58b9ed1e2b47aa248aae452868d15d6e912516d9ea4ad18a8fb4944955ad175a3c5692d08f68ab6663ecd136acd0e1f6459a31510eb30c64b45c9073d43a95aeff))
(k 7 10 0x12d58b5c75895bad4e7b2627587d9a2f71fa7bd4dae13aeb1d698bd49e897bee5a8db5c7a94f1623d8c75b98bde2e870eb0829562e54dee7b4791529422cf75298dae3ac630f7989d27b5393d2f47d98a2072522e9abee2a14ea7cae632d1318b9374f6a6f70b23088aa3df63add229468c558a26a58c5d2b98a750eff)))))
(br 89
(br 102
(k 7 14 0x6bc0cb10f54b8ab6b9e49d19e5588d7fb943c90e1632b13aeb46cab4b8ab10e559e5af1710e4e88767bec439ae22f1b3952eed0d71ea23dd71710e6792efb3c88735c76a2e978d9b427ae98b8e5073959f6794382ad3a7f21d9e1fc8d9423c956876b88da1c3ee5a14d3aab4bccc0e527556eb928cf2adda12eab10ecf7dc1c479264b8931338d9ca875092b42cfb14247a743d90f1b2167fb951aa7)
(br 92
(k 7 11 0x3ecd1083b5ea2a286bdb62a8b22e1e5a221cff33cab20e8d45cf424c872ae8a33c46a1d16ed1ae42c769a2e7ad8ed3ed9e24ea7aae0f2d0a7105a3892cf4f307498d70a645a5d56eb07b738769a25d5582250ed13c89799efb19e918cf21cb2ed156678ed2250ed19688733e3625ccf21c1ed4e67846c54ed439646792f43956d708abfd0e558439e46baad9f3319e43b1516fd)
(br 98
(k 4 6 0x1562748b73bf44ba167d93aff1def5)
(br 103
(k 6 10 0x998ee7909e868ab5427b28cf28713d99a4a688d1729a47f8957e9333a4ab72a944cdfe768d149495ab4689173d81899a2cab26653a628925455b45fad7)
(k 7 10 0x18c25a344e9ce539ec459a48590b4ad317e899bf516870d24ac1ed1b3343b944b8afa35fe13d34a5d562b48d41c514da839e438a0ee543bac4b839bf472bfce7468819fb2b1fa7fa0e8b3ac458db0b43843c1c2be97ccc6d43bf556d71561ca8d7f87f3fc9692f72a1c45aadae17c9d4b5cea5)))))
(br 101
(br 117
(br 83
(k 4 7 0xcf0f5afa0a1ee2e8d0b2336627490750af4b1)
(k 7 12 0x2c9d2bd3ba4ccf23c418ad83a7c3bce59189d67a5c7b92e2e474af4484f54fab456a5c7792e7f81e521a3ae53e8d2b848e8e9f418a3a4cb5ab6165352c45cc868e9f83a2c4f44ea0d1e1b427a95cd55a7b4b8a7ab73d041cc57a56a7a7112e16331154a541a74ada6aa39215767a27ab14d6a246d5b25c30a342a89679a2bd53f171174b856a5d9e13b1724256ca52525597c1d3ed1))
(br 102
(k 6 8 0x15a7aa7c478f53fd074f8e94bc9426248deab1478a7c0c3c93aff262f54f87b9ea7b1eb354bc5c3d92e3a4839353da857a23d62a7)
(k 7 11 0x18afd077b15fa45cab7b862bf64ea515642cab4b84592d8bd3d3e6784152e932469f13d9ab3c25d56414ab4f89f67b45fa344932adeeb905ea2d2f49956738a526a974c62e0bd919ce8b29dfaf524aa291752a2a173152953e2859e33cbd19eb929c5cb45fa116689fc459a24c4576635b8ba3c11b4352e6236a9deeff)))
(br 103
(br 92
(br 69
(k 6 7 0x1ae7fcb43caf425d0e3ca4eed0ab2f43cbb4aeeb0ab4a90a4ccd70d799c64439aefb818d74dc32cc5554f66afd)
(k 7 11 0xe71ec819fa7d9d6194439e4e62847d9e43cbf4328ed508f2cd0f2eb3da7c35e363c93e4d49591fb599d1b4391f1d67e8cd7dcd4e61f6ad4b43691b1a27956bac7db34fd1d2aaa7a3aec28fbb4f6971da4ad4e0f2fb83881bb4fb62a4c52dda938fb0338ff03b1bb59a25a93bb419d2ad17e87b1dc76d447d9a2769e5d6ab))
(k 7 12 0x1caff35c92892bfc3ee4b03969313ecd17ea241ec689ace93edfe2753d75896b44fb6b83d916eb55a54334ca0e94c5caff27aeb35ccd4ba9c0fb6b9e5263ed5a3accd538839f6930ff9ba8c21dd666a9d42bd14a0a5929a2977f858a7a9728dae156d70a36bc0dfac5))
(br 85
(br 92
(br 123
(k 5 9 0x29e11299a1e6225dd717115338eb4c62efb1171218385e9c62a8725e9e48490a34bd759ae8b)
(br 69
(k 6 9 0x27c9721c4bd3c1d50e938e9a7c1c2ca0e41c919dd1a2427a95c3a643074f8953a5354b890c1daeeb0c53b8c54392310f314f92e25c9ac5451cc5aefd)
(k 7 10 0x4bbd4fd1ae45d2eeb20e41dd63f48bb34eb4b8673ac45e2acd6bbec1e5de48c96a5d176696353c5b50eef1d297127a894f143438e7a7d865b078189727b1775bb47e87f35c9f7584f92e35c973cbac4c53e4c4896bbf6c64c498b5c10e5983c0e5ad1)))
(k 7 11 0x28c7a8fb3b48392f2522ef738a3c08744bddea21c30a7c41df68f668989ea3d5229f0f73964a4c5f6870fb22d3e1ec531f68341d0ea17587a9d67bc947b98441d9a20ea1225ee1ee7721dd6fb1121d65d21cf79aa2daebd1de116ef45dee0ef45bf64e3ec7dbddea2629689745cac4be62d11072667d916a514a974c66a90bddaec5))
(br 83
(br 92
(k 7 13 0x25a508a13da8c51af422e6248ce7a79ff0507b0458f68d28637292368998a2a8709f4191a1ed2e2629f1fa7b3388320e1dae795d85359684f5357ecc5238db343bd17988d791898c5df623483a4c3bd179885f7fa7c83a1d16f713e4ac90a56bd4a5264a4f612646906bd4a6a22be930cd9aa7e3641d05106a311a5eba51611641a7c90a4deeeb)
(k 7 13 0x8322e82a5c3ad064bc644b95d4f44f87b8bcc4caf528a8a89d22c0b687448bee59892304ae367ba250e9a962fd7a895cc41173143bf47d916f76b87b24c1cdf68c9ea20f4b74a0c7a891a0f4b74a3441a0e09d98cd4f6a1668989ea21d12135d28d27a92843ab45891b43a26620cd9a963313ecd77a92548dd28328aae8a2a6287aa9454a67a2a27b92b72a4c39a7c41a0e87a5a85d6bd))
(k 6 11 0x7dbfce71d717117529ce3f4f746c1fa569e62a3dcfd52a2c7fa2efb4387ea2ced3ec769033f4eb459f75f49ae445a06345fa8b9263edfec5)))))))))
(br 123
(br 125
(br 79
(br 122
(k 7 10 0x287310bd75cf44e9473697b350ab1d644b5d7b331479a93128e97bae92135525d6bd99bf4428ad234749b42ecdabd9a90d0db352e447e76b730d2e4ed3d0da0f2c35691b3526a8da670d26a8d8d799a3e4d432d265ebd75d44ad88fbf4ad758a3abf1b18662cbe1b39)
(br 92
(k 7 11 0x2b41b51775af5391d668844ccc2527145912eb5ed7447cfe2828fd8c6bc0d1a4e53b40c9cb455a079234ab9487992d8ca1a6e9db5d7b1510748c83965ae45481c1e7698cb47593b08b2266697bae92455a2fd)
(br 97
(k 7 10 0x6295b6926ad71a28691b2ac5693968cbedaeb0da4bc9a9b6d24bd4b22f154e5d64bca109da492f41b45fb31286a5883106eb68847e2a7f08368bacfd9d897c3475b46521fceb8ba946288aa84c522692224a727a969c4c58b91b1125094e8710796907a89c61a91)
(k 7 10 0x21a92a2428c7f418e2d10d62f91e1a28b9fb634189b5dcc429d42568891c52225e6b18c47a94284f631a444bd1e4bd125f5b90d1a36d294449a28d0ee47aad76eb087214a31b6da1c4408e24ee2a8307f28e76655292d4352241c6d3ac4491a22b4950a457ad7))))
(br 107
(k 7 15 0x2e41b51ebd0a357e7631475af44c6a6027b45d644d5c294b97ed752d5451a1b4eb3caee5e870bb43851b14bb1d6bd3b92310e9abac9e21aeb246bb22a83a46bd47aac236873f844af4a4931a99319a93514a7126287b49b486a4452bf65ec3)
(br 93
(k 7 14 0x15339cb7083a1c7ed65861064682266b55369468713a2ac8343ce42354e2e48917241b450efd9889a9513f6928b85fa9a1dd72f1ea11717dea61a0d6e12283b0cf5030d53b8a0c5ca34ab8aa72224d17ecc46194b9793958e2eeb43c7c25eb707197aaca988d5b8389eb5155c5dd68f)
(br 97
(k 7 14 0xfda985b9b4eb8ba0c2245f13d0626a295318bd545b4a50ef31aada47aa63392b4da0be9194a837e9232a3074882a31709f3541a1dd72f2a68b96e45cb1a2e87759557e95a1d68a8534b96f1748c7c8da3e262529d66325a7ed4e5e29f2d08691a897ad462e4bc96ac71748824452a0ceb97d4c66a1a2e4954393b179c93b3450d18a1a5075309b3c98a1d66941c5d5a7f)
(br 91
(br 117
(k 5 6 0x12f4a42fbf43d61b390be1fca9a3e1a17c7f23e2e9108f4be6a1727f23c479ee2ead)
(k 7 11 0x434892548696325e876894f09a8758e2e254893a5172aa9cc342c51e2f8ff0311e978fed19da0c47ec647d0e25a9ca1c8fd8e2e1065197caf9a27f272a8a2a7ec7e7641d150ad21e5a8a841a25157eb444c65a0fead4e62b17a7ae4435065692f25ea212a5f11ba4a4447d23a9a0dfa26252a47539c82fa0c4bc97a44adadd462ef5))
(k 5 8 0x4e52f2f44c431915439fe2eb911e23e44a448f5e87f272f56288fa1c263398b939459fd72ab))))))
(br 115
(br 104
(k 6 9 0x27c1b6628325a8695a8b0ea4fa6c57843a7290cf498cb536b9036a0e625293d5c8f6b700d27f56c55217f94a2ba96cc572cb)
(k 7 11 0x31444cf6b72622bca56299aab32c4e49f2b55e4c5151ea972945794a7aaad8a294828eac52b59621a5f2bc86bfc8da46f521a4887ad754f7ecc5768b0f58d89f2b49787e923318dc359a5c89121aad65886bfd1548c97a360db5d2891a4be1b315da9c4b9564c4a53d58a3d5311234c4fe1fd3e9b262ab5c890bd496a45390f64bab5960a727eae47c5c8e29f489473106d2949ec8d314fbd57717))
(br 85
(br 97
(br 79
(br 131
(k 6 10 0x277154b450b348698a9899a5c9b43be2a91135a892f82bac5c98a4b5f225a718692d9accc5098a6b9221e57321)
(k 7 12 0x2e4f54c4da9b0fe8907a92cda45d3b31a0c22c9e318ae48cb8cc4fe712825066299a76494cd242b91fa225cb312721b642f5918fc4b9f252e461418ac7d23b594c74828c8dea525152669bbe5422fe9b9ea90c8d310daf94557210abfccc7ca2b376299c7e84cd217a9464628498b1436ae62a4950d1ae8fae44957a86a443fa6613a36ce646f509d1b6d3314487ac7c3bcc4e926274a3eb90ee31a85d72f))
(br 87
(k 7 10 0x4bd0743a541c46b43a844587ca0e8b20e529ea774aaec1d2774ab9441e761444b9193309d83cdc5097f62c8c7e41d0e14ccb10da8895284e9436423a65b07a38314da3a5cb511d21b4a586db48fbf43694a75cd65e83)
(br 63
(k 6 11 0xf956e2e91d5ccb07a94646545121b4692a2515292175cbc455722e45293ac523e98a46f519ccb13a275132f41ce474886aaa5265ebd448759555ecbd7255496a2b2f65a4426dd227498cdd12e5)
(k 7 11 0x91d4c8b2423f521a0a46772667597620aa0aecee2ece545892c5450bac9e8717635c999fa8a9f27593c54c7e4ed6b22b533da0ebb4383bb5d2f1f0f5a5ac655d130fd97d2d1648c3f48d97d2dd64ddca4c4979419da96eb20e5c87b25b07509129113144b950eef))))
(br 69
(br 92
(k 7 11 0xc59cc54f941c7ecc4338a7cb4fd418594c6727f2ba96a720e27f48bbc194c54193115d2632d3360f471f24bdd7553a9213f576af26e1c44c65a669d6c24c4af9de7ec4e964c5131219e99aeb2ca7c96883d1e423e66e25b330717ccdd3e41ceb25af94865ed7)
(k 7 12 0x7aa1a74abc388969fa71579ea8f12f20e95579475051ed704fa85d65783f91e388717587f89a85221c444d42448e3414ddae15f237aaf46b889b94fe3d53744d3e4796212341dca6ba5483a84711427f262869aefd57b341f31321a4365a7ecc55e2ed4a4bc97c15237a8bd3f449dfa908b3410a52ccb5aec5))
(br 48
(br 146
(k 6 11 0x57a0c96a444ab94578a0a5a714784b55e9106b438eea54a843bac910eea544aec8faf48994a0e998a0c3bd0db1a42913955ecb04365b315794a455212432d6bb14658871ae589c51e26ad73952acd)
(k 7 10 0x899d6a14c4489cae91133ad0e4f52224512bd14a4c472ba49c9ca4c68f0d57b2c1d69f509ae98823dae710e25092a878687f12d729aeaf74b34988834c55e5289ecdc869fb4113e4191e13c9f43cb5aec525a7ca6221abb2f5d64f4bb32c44d42bd488bb3154a0fe4fa84cb2559b17))
(br 146
(k 7 11 0x13328c4f976f51ca5e88f5dbac5d8bb4a8468e94ea0d9625a8aa0d3328f2162abc4797a48c90cb58ad70a0a468f6b93ecd10e6b836be44692f21578a34cd214fae43e6669191e32c8aaf4cd8f91f106af23cc6242a8c7c5d99a5ea3e2e2bc35d723d512bd4f857b2c47af5de91)
(k 6 7 0x3e451cc486a269111e23d76142875ebacb4a6223dd6314bd91bd44a92e3951e4fb341dc8715543a45de3d53125b131152cced3eb9)))))
(br 130
(br 97
(br 75
(k 6 10 0x434c53fc6287f296afaaa3e8311b86a2e0712561aeb579177f85092a7b24245ec69b8fa44a5a3e459d69f26246c7f3ae1ae5)
(br 65
(k 7 11 0xf549438891439eb0d27a25f3d1a3376293d8fc544f9de8f862a3e7fac921296ef7ac8c34542aa92f09fb1cce1a4863f070b253d2f4d877cbe9614f8bc554bbd84891ae522b3d1a25dcb4cdab8d158d391a2214cb44b966625e91bbc9189b21d6397b45fb310a4bbd420ff3b4ce1a1fc9f3f49da7aef2c9312850d4293348c4c48777cbe96eb)
(br 80
(k 6 10 0xff26291bbc839d62de3e7f897d2c43cdd23778839ac83a2ca5bad5e911d61c63e77887087758f6ef5b88b57ab4988ef8a81addf2f75896cc498ada6692290c544dc1e6e1ac19d3645d6c75cbe469f)
(k 7 10 0xb721c569fc978569731f8a8928569729fa4cbdd74b2662b4d12e62a2ecb6aaa9f83cdc5c8b72bd5a5d8d10cd3fd25ca2b2d133475a72aaae417b55908ef9cbd53f23133569ca5d897a66396628927a396631513197a66eba5823f495cc54aac1c2b4891133372cc66e242b924490ab42e53e57aec15ead254d19bb96468d))))
(br 83
(k 7 12 0x1d6b91d65e88b5ca7c90a5a8aab4a49a286875adccb52e623fe6ee513e23dea0ee9f7595e2bf3b4bd4b4ddfebb07ebad6e2629ec545b95f231ec5b9217fa2e91bae722f4cd24645ae49993b24e9633646eb4f8af262eb335caa127610d9cced1b7a84ee0e75c359a262ad334fd3ad724c48f2bc45e624be1aff5da0c3d8eb2c5262e5fe97)
(br 104
(k 7 13 0x49ab4bb0d221d371331fe1a5689336a0e0e27c93256463f45556e83394ad27d2e2149312e4cd6341adc4b87e9d46d41a1e62af24a4ba2a26ead28e20d76fd10620d76e598bfc96898cb4a488325cfe51c555a1fc8392f2146846cc48aa7c46aedfab9)
(br 69
(k 6 10 0x297073ac5ca4c839ea1cb33989d69f26e4b9d6ff15a2e531284c51555cd75254fc8c758f61d72f4989bce4ad20dfecb04fc8dea4ddfebb)
(br 139
(k 6 10 0x15b0f6912b7311068d92335ae49d8972ab238dbd45085c9dea123c8e2544c6be7f918892552eeb05c9ea835b9313ac75a0d1e3d4eb1ea75add2ecb1d67a9723d4b948d1a1fef51fe8fa1c75a3d06bb)
(k 7 12 0x285312f427cd648d3141b1415e8398adc4c56ecb0cd2464bb14d6758ff242f512352ddeeb5b83be8e831ea5799aad6582251a41a1c469072140d76062a449327d2e6b3ac485ea5c863296ef75adc334eb498f52e56ecb0835b8b94faeca725))))))
(br 80
(br 145
(k 7 10 0xbd136d11262268b0b2242736bbad3e1ec7a99a1cdd69f35d7aa70cd19b294593b68abc227173d9723455e243177a8478ff170734fa9dd6b709b6b8d78f8489dc9091b295787aa76759fa830f675ab45697a4a490d565a7ea45de56c8db5c909ea26daf292422baad335eb170d61aca6136671cc39a2eb60e6524d63bbae5e6baf53ec3)
(br 155
(k 7 10 0x35d8a66a7c21e5e18cb93345c98a5eb5d3e1f2b932cbd7fa2c1fe3fc9f7ca2d7221c45bfc9f1ed7aa707ecc53e4548b0fd98a7dae3fcaf65b44778ff2bcef41898cb4bd3353e4b45ec55ae1f2af25a5ebfc7ca7e664b433a7496a7af915e7795a4fc1c2f5731590818c9f90c1cf90ff1164fc1e4218c9f2bdf22ab2977cb43bd0e5e88d2f4c62bcef94c5522c3)
(br 75
(k 5 9 0xcb13b35d3e7fa2ec50d727d1653ae41edfe8b93b68adc909fa489fe2b67fada98ccd1746d3ec3)
(br 65
(k 6 11 0x1131a28bc545b8633f57245d0d61be4186519ee2616e275a33b30e362dcc3044d5ee2a38b729cd7afa7c729f2ff998b732c77b0e2f31172659135b857adca7196d19d85793e77ced8707)
(k 7 9 0x2dcc31873118a61c546596e61be422c48bbd870716e658cb8b8cb688cb538a71f2244f943abc7f95e5c87b48adc8f5f09161843adc77b0e6216ee527c3455a4f9fc538ef61a462a32cb713e2bd222bc9f99b0df21a24594e8727c196af2e66648ade0f4b)))))
(br 75
(br 145
(k 7 9 0x94ab572116b93149d9d6d14fabc242af7593d4b5250d69091f75b453ed70f51ca77bae4a14a5ccec4ee42f5162eb8b8b912135abda2b70953155e244d73963e314d723eeb4f8d72bd1f9489f0f675c7e2ec3)
(k 7 12 0x35caf09287168ced3e7f89da7c8d9fe49436b4676876bb144f87ea7d1627da23fc9353868a7cff6bae44ed26cb2621eccb172309633b9291b24a868b1989733b14a5cb2e2e20c8749c7293f3b19620e3640e76af09fa18d698ae5a2b705ecfd9da3755419ca244e535c26dcb173f8868cb62cec913955e1af3345c9ba8eaca631b10d9aced3e1ae62cdc3966f4345dfec3))
(k 7 12 0x309eabd344939d60ff1b2428b126ebaa9ae1ea75ab4d75ea9c04745ab57a1d6a70b20a62fa4e8e3d45ec86aa8b5cabc3ad5a748a75c9a229c894e89eaab177aadc23e2e44caf458af13eb93d4d75389f3acd768aec578fd2924eb95211ca6b8fd3e1fc4ed54e5778569a29f3bc77c84485def5948aabbc4f8e53f88329da29d0ef90bd62e0e9909eaad0fe1d235d1c90d553eb913e7ab5d7ac3)))))))
(br 117
(br 125
(br 107
(br 141
(k 6 11 0x17a8726a106b11069ec5c20d63472a27e8508b1a89fb494d49f2f5ea7c2e53e3f9172932f51adc6689f29c50a1d7a5b853a6c4d9e42474786a5d62cf)
(br 69
(k 5 7 0x9f05366b3c1c53f2f021e7b074f9434cd9e126cf0892faac998a2a6a71a8a7e5ebd)
(br 60
(k 7 10 0x22e27b175b9fc45d5648d2b45d9a29f3d5ba3c1aec63889e954f55e9175ca7c9ea2e2925b1c64623c93958399c439d1e66cf0439eaed10f3d9c84a9425c9a36da28a4af5fa254b94f42556e5d972ed3345b93e2ed0ead0aaa250e498b14faf6a32f)
(k 6 11 0x45c8baac2c51eb70b9519629f08f66b3c4392b1731751889284ad15abb1264f946b911a43af65e1272f33c8f6681c556f5588cf12f51adc870669c51e4185e8db2f43aac8751))))
(br 103
(br 86
(k 6 9 0xa712fa893a8d82e6567b3cadc12ab93a6a21ac7b1d3511d29d46d2e28a551a4cd16e4bae4f26d07b4b94e2568f1e56f33)
(br 79
(k 6 8 0x23689284a714e29c8da3e2924f97a1d42bd1398b8fd4b94eb10e63d8d68f94e0f2bd115749b62eb9)
(k 7 11 0x619dc0f2a161a1c2e4958d85c9e672b70f645a9c509365389b21c388fd4492a9723645a9d6226ca75c825e568bc6c4aa749ca8a4492a126ed5c9e56e751da9284b90e4796ea129e7a14e5b994539da21cb79e97aa124a3a4a19e956a229d1622ea72dc27a7ed252a5ca5c4399a175da10ebd9ea863691)))
(br 127
(br 78
(k 6 8 0x9f15ab3083cf52f4153ec312544899cf5310693cc955a95adc53834a3d6e25f4512f4ccc68bd5d0ebb)
(br 69
(k 4 6 0xb9266bd04ad0ed13a838a1c43b355ab3)
(k 7 11 0x14541af4829175392ec311e5392b0d1a2a350ebb1d213f3d416664554592a56b716e2f5062f44ad4e4153ec311e4348d2f53eb72a886a1cbd1125ca3577510973a81c68a24a4d66a1d5a05697b4583a7d86038cf50d2f60e9f0e24488bc3672224ad1579eb462a1a33d2f441da2ada2a1d764342867a8697a5ca7c4ce1a4488f4aaec436732b0871c4b927b258a8951c525a2ab56e79)))
(br 131
(k 7 14 0x29ca2adc22f1f29d1561a0c61886d456e9110e539864353545c929454d62e8f089a8cbd6ead027cbc4bd17a8aad1e04e9dd132f1127f23d6ebb0c32e68e5d89711a8c8c32ed3d4168a4fb196d30cbb2969aae461976529635cc540f631ab4aa2f89aa5c21d5a4f6193d3a489345765b5252b42fd8d720aa439724f5ed14f222abd4587317c8fa8e9987f17e2b3112e551d268a953a9f)
(br 139
(br 91
(k 7 11 0xbe5ca0a58a7c58856c55d28f11e0da8f1fd2f4882b50f2f12f9a9629f25e828ad749628f2ad44568b94f876a1b49254b99c85094a9f2daad13eb98a92f12abb13d388bd5ca7c36ab68a7913e29e4fcf417e470513f2fa29053a62a9d1464b94f3f84a9722fa8c7f978631ec9a9aca30be53ac53f1b)
(k 6 10 0x3d8a893b575da3c224a1a29455387aa8c1c6a32f046c55d2a75c88f2a28d27449512515a27a93d4bce25c9e57654c3695b3904f1fd0a1fd5b9ac6d869f))
(k 7 12 0x52c4fccc5d93f490e27ca93451123f4ed2564fa733d508fd4a87f27d7375089438ee478fe17a46a247691a955d8b90bd389ea554f81e51e13d0e172793fccc23c873c9b55b5107f27e6a284ad10e3b87ebd4be95093278beb99584fcf43a9224f912fd1125caf6931b04a912fd958895d8ad11abb478691e4fe224794fa751f))))))
(br 130
(br 139
(br 75
(k 5 7 0x8acf4f6b91fe256e567b0c679662b5729b1124a886a9c729c495678a71c59ab1)
(br 85
(k 7 10 0xa8aec12a17d1287978fe544a8aece547adc5b89d1428aaf5064893d4342850ebd9c90d0895ecc5caef0954e91630c66a2d224cc50b349d72b3c668895e9722f4b13088911a509124e96412c5741a15869f)
(br 65
(k 6 11 0x2c89f50d147f2e4478b91545c93348545545ea4f0e55457a568b14e8dd3ecb14e276870aa7b47aec21ca750a1a7481e57a4ea7caaaaeef2c84ea9c8694274a7d0ac3)
(br 145
(k 6 9 0x15a5d91b274bb61a9c4789b50b3c4e91e0e54ea15423bc5d9ca8f266a7abe7f46adc334b9a49398c8b93f82b4bd7a97355a2844a7521468f54645b9fd429f)
(br 45
(k 6 9 0x1fc8761bbc3fd768f11ecf0b32b49546885508a8bd491176729551eb716e395fe7784d89b9c9e59e33c4c5ca48a76b747dcc0f68f5d85da1c4c4555d9ed4e1cc7aa6231a1c5391e5514247a456f5f)
(k 7 11 0x117392260ad394e6b747ccc9da6223e668d2762b49f39666334b99c9e409d4491acb4f889254ad154b92843d4c28d5b81767b99a354e1768f1ea659729f15a434aa5cadc2f47b538cb4f84ea156ea116e5d8b70f6a77a853aed0e59a348f5f))))))
(br 131
(k 7 10 0x51c20c9f5389f3bd87291ca4f8b64188327ce5558ad2ac8361cbc0bb9da9dca50e5239420cad77b0e5f1514e13e57c35862ac4195aa4b0ca8c965f2119a5d95a29cb71764195aaf10655a7d7a3344fae44ea54ad2a32590861a7c186cda8ab427caa16c832ad5ebb1fe4f8b72daab57d1e1a15e8715e53bfc2ec8e32d069f2763d8c6b7066c645eba50d30aadcb33)
(br 127
(k 7 11 0x5452104492a875d8712852520695ba5315bccc32e564cc658cb23cb157cacb6418b917258cad2e8b131a594b959334ac4f9193a5312365e0b93ca4c7795d2d6e24448906a5cad2ec30bb72a4a2a30d9082ed67494844f976579170d15ae5998af1629711941aec2bcb93492a8cbf656a7)
(br 119
(k 7 11 0x32ccf2dc6584ecad6f2115e3b92e12f23658972e59e8b106509720fd50b956e678712b498b949f15e4fae4cf0e6b7898b9126274f6bd13ab791a9c13b55242a8a7367538468f29f0f2ad12ae55b94f29c5b94e43d2caba0e56c3)
(k 6 8 0x4f606e9091818912e6432504524c72a421fc90a7eee8d91b0c928a11caab618c3186a1439255b895cc44bc35250ab3b8752e44aac52e8b0af3962622e461632b4ba9e8ecf)))))
(br 140
(br 65
(k 7 10 0xa786a06d70459a27fabe0e13a9f8bb2c19b0727b174f8ff41d5e19aff5393d3b4fd335aeb90af4bc4e91286aae0e21a550e5469633955127b5ca78b8873444f51f170a395a9dfebb12a2752e2550e27a7aa7e2e21a66a7c45d3e8fd160e1fb4b273177f88727491a3f3d11f4aeaefd27b3912f43d2ddec3)
(br 85
(k 7 11 0x216cf2bc68bbc3b4d130e3e30dde33497b0c4f6a23d59ab98b9452e4cd83a7c3463e938449729f23e2e2bc5793e9d22e23c9586d460ebb12512aed13acf9388f30c4aade2e1124a90d3b51ebb0ed86adc47b360e10d8badc4490d4ab0ddee50b3729ea394f5998a31a313a294541e7a4cc93c5cd18692545c8b6688b9e4e53342e63f3919a388cd7ac9dda1ca45c9c1727968c7dfad7)
(br 75
(k 7 10 0x1fe5bbf42559e5996e344ff1a31f57ce4162b710e74b0d123b4839498fb0c26b354247c47e7a66c1d1765868bf4ed28c30e3e1ac2ec7ce33d19e8bb35729f10e6684acd18fa4c9f5c8b967b5c11f68a1c8fc2d6645c4e52aed5b84abf54945c3f4e2659d266843a1657524af4ac7d86e5)
(br 80
(k 7 11 0xcf236a722eb714eaf11e4399e3fd4e3b48d92f3fcef4ebf56e1ff0d1865b8d130d0efd57cac2bd6e21c7ac8c3c8aa5790f4b61853a0e8bcf453bf47ebb57245c8b90ec366a7c7795e3f446dde21a8783a9c4ea1b1715952467d2cd2ed5bb94524a759853cf4fd24e8dbb56e22f3d27acd3f47ebb572d7)
(br 107
(k 5 7 0x68a4a53acc3b4d129d0ebb0e58b923928897694eb727a47d13a2897acc5b7e845d7ca727d9ab9)
(k 7 10 0x3bc3f5fea71330872c94b417eadcaf08bbd4ed29d6e28a8929d860d74b1de8f866d162ef55ca7c598af12aef618a718651994838a78bba42be97bb4b6919071da61cbcefa5a556ee503b9253b51f275b87aa3c7aa7e2e30c47b45fe435170ff27da28bd1421d126892ae58383d6bf1714b9aa1a8bc1c2564ea5bfd4ebb))))))
(br 145
(br 119
(k 7 11 0xa75cabc28a51643174f95ecb08b394ee538a757b0c7291730cf23952a46ce52784ab0d5eb715e21a419dcaf619132554e4849529c8693a3cb0caf5ba845693e2be68ab49311668a7c4f5215693f17658b90d17ea1ab167835d2c9515a58c5d6e971218b96e22e4e17a3a9dc2e4f258a7c48686af0f24aade8e0d17ec8468c2c61bd6723450d2742de4a68c2dcaab)
(br 122
(k 6 12 0x1da1569561abc50a5eb715a5d98651456c8458a8f1b5b8a4b343b59b1b27aaac844b8619965ed54f223c659726b485133351a44ccd50d153f17099a7d7a2ad7611729d3ebd2de36254b72f55ed7)
(k 7 12 0x1722e556d71453ca26748e94e8659733d908bb30c50a7d4e1dc659724aa5d5e4c50d072aae4b2f1d22544cd3da8ab44ea429fb09314353d42c5d6e0e23b8ed47aac4f95612a89956ed57ae417d561e5214f8ad2e55ebd0e98b8a7858e52bd421211c62e8f1dd56b76bbe41cb314364e0ab4ab0c5592ed18f84fc34d121a44e62e5098a3eaf27da22bc8b27e1a3449572a5d9efd)))
(br 131
(k 7 12 0x30d3f451864f9232116e77850a2ca2a42c311690ae53e07961a84d109ec84eab957d1c3f8b95785510e3a50da882ab45313a53a892e53e3a428b55439e48b90d224e9a895481abd1ebb0ee434e22e42f9d243af51608d688bd8bd148bc5427d7a86c84f21d47922a869c4116655e8bb2157b5c99886a1d421e447966872c5a24cc1dc8317d3a5ecbdd2e5)
(k 7 12 0x61c7d171356b9de176613b4748973c90ec30af309dad78f92508b6bae64e17a4ea1a7124a5184da3ebd89a24898ef30d06a10e599ba47493da88e928d16b98bbe44d52f6b9de35c6b99f1312272bbe4efd24e49c6897347679351ca2a92f25176a3cf62e3948b345df03))))))
(br 129
(br 125
(br 107
(k 7 10 0x4f576878b8b914643aedce21c952be9da8d6e7f25a839255e97627a5da1c2a30d83a54b15ba3c25c7f5c85653b9bb149692dbaae54628a48af44b8418cb3751b167a29496a5d629f099bf5722e4a15e825d0eb92dd2a2844ab14b79e87325a975883cae59acf)
(br 102
(k 6 10 0xab39c458798c9722cd2a156b948822eaeb32ae8739c55c4792a6d5982ea9f492446d5c99e5611e24b073f8a143acd5acf)
(br 92
(br 103
(k 7 13 0x4999c458f29f0752443ca7e5e5f09f3c92e730672acb725d2a4a52d82d8caba0e41e8e272a115a7997a1c096d1d666725d2a4b4769fa96a5d0e13ebd28aed07f83cb4fd3ccec4985ea4516194790795e9fa8b4f8712cc56c1cfe257051e425f453f5333ca0a9f2ac99895769fab3338951fa96c152e19d2d0ed3f433af53e569e48a9079692d76a8496a5d0f4f)
(k 6 9 0x8384b5764b52f4f2f85dc1cfee71ce25b058b9079d8a2a72931267c99c7ca8c9c9fe5eb7026ea2f94148aba62e10ea7d6dce05ecbe8a790ce5da1ca2a2a2447f96ba60e9f))
(k 5 9 0xa33a479244fe2065e28d3eb712d4884bb153ecf))))
(br 115
(br 104
(br 107
(k 6 9 0xb12e485a36b703992e7521c8b7facc8a8795992e5b96252abc0aa1b54b398688b10a3a845d5cf32b46e7a28c1e6569321c4aac65acf)
(k 7 11 0x4795ab344c67906a5090cad2e8a94a0d27508ba2ab566ff25a10b0d4b64241d1533caa0b395c353d4b5153488f21c83528ed2cc62966284b33ace4455562951562a0c4990eada2abc2b5273fe8656eaa5595e4840fe9356d0c4852d499659e4f49799e671daaf0cf95cb566b9))
(br 118
(k 7 11 0x439072cccf97ab450962c503cab66e2acbe18b3741ba4578e9528e95d8e92ac3a94aaf62848a559f2715e156a55b8af67c4c3a5763bc21d769f1d2afad81e48794843aee5f4513da198a27cbb74cb60e4ad2d0cf2f3bc3aabd6644c89a7b1b2aa4aa7a27d2d899ec2452d89aac438f2938871e67221c5b2ce5b2b67ae45089f7483a956af0932ae8650b3d72cd)
(br 139
(k 5 8 0x314bb05892a9b628ad14b3d5db5c1ae7f27d7627a9f2284f53e4b9ecab67ae42e53e569aecd)
(br 69
(k 7 12 0xaf13d4093da3b5c434e9528ad4342952a56ba40e92b65f6ba2acd5e12a56a1c2cd0e82c3452ba5fe0fe79254e90fe7fa1daebb20e59a6e14afd93852abe2627ccf255ae33d1312186945568a5244e914a67ac65a7eabc33d2ad7a7b141c59e1425290d2859f2b1429f14a8399ed726e3f937998438c73383ab55ecd)
(k 6 10 0xaf17659bfcd744ccd1fa96b144b6266b823d56af66c642456e2ad5e6b8578876bcb57666ba48992b7f9ae2bcd7628af66843b5d773d)))))
(br 85
(br 104
(k 7 10 0x9b12d5b896add0633c4392a93addcaa520e4ad0777853d27aa966671659eb924e434ed528a2bbe2a07f72c9c49896a42953b9174767853e5b4725a4ee82acaaaa7876d152da3aec7685d4350e0eb454eb960eaf)
(br 118
(k 7 12 0x52a3c628c52e5f2af11347896a2ab93353f170e53f8bb0bb8999b2d478c50a1439d289ae45cb353e1425cc9c1d250972879d8a1314e92e68f2d1225c9d25098a27ce5a98489d32da3cdd5f070a120e95578af898a562896c1d155cbbc254b33154a314a157896a549ea859a4ad270be51d1749cd649d072d92b59cb572cf)
(k 7 11 0x2dc3a5770705eb960e6784491f254364e911194956e778e567a9441e328698a0915dc1dd216eef19662cdc315f3272aa8698b0792abc2bc74821dd2af8ca2e2328f92b960e22f1912b2567b342c2f95c99a18af95789117a4fc4c4fae4465ca4fb34554e5a9a8eaf839072944867a96897c549ea5b07a0ae5de24462abc53c99a4248a565a7eae4a38a121a9572b359e8b)))
(br 130
(br 103
(k 6 9 0x7fc346685b5ca2c9e95a66973171330ad43cadfe4acad578ad5cb4453d3345d9a434998b7171332da2c86899d155ad17fa842b5722c4c52e42b4b93d9173311621b2168cadfe97)
(k 7 10 0x5cb442e4cd4fc5c4bd729284555e45572b768bbca285dcf62a2ed664b892adc48aec5b99662c54224ad28423cf695ba56e97309453f441aec4de9226ecb2ee7b1525c336562d895b343daee6e4bacd165149587ecace55ba5c0afa2cdd5a2ee7b152565d95a2562b66e8725d161d55e13799d254572acda2ff))
(br 140
(br 104
(k 6 10 0x96a1ae552adc5292e41d1ed70b74b8976b8a2d1c9da1cb783abc13b4babcb910672a956eef10628a8d59895adcb335d2eff087579ae2bcff18a3f55e753944f57258b5d2ecf)
(br 139
(k 7 10 0x26cf96ba3c9c9aeff27a1557a4f57266a7c6b9723949f66b3c5d8bb6b8bb176d747845b5c225ae47aedfe35c5d996a53348999ab94fa3411ea52e56e18aa52e53e23c5c97a9f6b82ed3a5167a11e6bac65aa528a1fc4da8e5af97fa0c5c8629d48327dfe97)
(k 7 11 0x2bc2f5ae5147f83a7c12e7520cd711a7eaeebeff15e5c9ae668b9514fd4bb3c41d5e6b8a2abcb944ccd0b92f516d74f8a517665abc5db5d6e1cb2735c4399a45d1c57972939ae9767ccc5b8b727e0e2cdae32c52adcb3778b72ec5dacc5d9ae2ed668b7f82bccd479af071962956eef2560aa6694ae99b9aeff418b741c5bbbc93b3c9693eff18a67b5d2f25)))
(br 80
(br 155
(k 7 12 0x2e4cb0ed44d225cadc46e165b843a16b32dda22dcb38bb5c5cbbc5b83f50eb32f4cb4589b19ab31124e4893dadc33b2e2e32c15a878aadc4d93d3488b3950eb368bfc5c99a7f889a443e515514ce4bae4cd8b8749dab95b91722a7c98a3e57266a2dae9f15f42cc6454cd4386319a87a08a9c1cb70d645bfe6619b3b0bb0b083a2a755c99a9f2ddda12ecb075174ad59a1da2af)
(br 103
(k 7 11 0x658b9599fc21e26669aea31964585ba4489abccd0d63f916b9768af35da35f1134388b9db13489136b99a3b5725b0a3abcff19a5cc1d16226af3348396eb9768af68d2c6b8cb57827d4f35e668b12a2ebb57297)
(k 7 10 0xf910e971f25ca2615eed93adc5c90e2e5da226b768bbc4ad6e196f925c43acd16ff13e5b8a3a7c5ebfd1622ab768b5c4f8f96b8b732c4dbe5fe0f6b789c5c8b8ef5999622d5e22e8b172334b9a3a76af226668cd44e2ecb4f8d72263b5727b0d157b2d6f07)))
(k 7 11 0x4352a68adc68b1445d961228f5b8b167c9c6296e689471a33b83849b14e910ed19384964e9509593b459eaf047ac64a8b8892b4225170d6787b0d65994658c942c64acf19f1762bfc25458c959e2bcb121c58b3da2d710b6ba0e678cf8b8af22e9f13ed71aeff06b4f8951e4876bb3d1608748abc9f095d54d662b3dda2bc5bbbccf35da2b9)))))))
(br 114
(br 130
(br 127
(br 153
(br 65
(k 6 8 0x21abb1a31510d578e91130d5d8af5bc1c2254e3a4ad21ad115b43a25762247b6195b17a56d145d9fd6f31)
(k 7 9 0x20e67ba50d176619a2262bb53a345787b5ba842ce1a5b5d230c8ba48ad224a7116688869fd4eb3468b70cd53acd424707f8f88d5988b5088a91a2cdfb49688ad2245b97aa1988a71867f16661a2cbb2bdd337186334b317a8b508bb0fd5b8a75ea8662274bd08961a35d233c6119a5b976a7112c38690d14e47898a1d125b8a7618a759a35a25b))
(k 6 10 0x7eadc95a3ec30b345844cc51553a8c89a629ba5e958e92454553867a2a98d2d2b618fd68abc869a22b49514e61a24d1468d13a483c347ea8a1861fad143a269630cd1abcc506bb))
(k 7 10 0x4cd1f45c538a7266bb8391b1174d9573367c4c33cd18f8a5984a2922b11a29dc54678635b8439845d55cce0eaf025e6f1b678911313f96e2ad9f338b8b733c2362aaf25e3ec3068c4d9e15ed116e678d12552ec38fbf48b9a2899862468a966c31237eb455eef))
(br 85
(br 119
(k 6 9 0x4c4a30ca50885a9523197074a8a545496c1c91bf5a2af04d887449667f6184ab0c61b45fa1668b838c33455f27)
(br 131
(k 7 10 0x6baecaf12a1228992c9c10e4acb44aa74bd8c843a264b331153455e3457619a4790e21dae8b14a1859a7f10d4189d68916af99ba4998b79384cd2ab712ad157810e755788f6bb444b55e2bd4a955d855e5aaf2859aed)
(k 6 11 0x914a9a250abc57b5c26f13678e913799c4dae15e67c4e4e26c5d946233274ce26890d751a845d98695067cc666e98bbe461867abcd7688c3246d1068a2576d718612aaf68b3e26fd)))
(br 80
(br 87
(k 6 9 0x751074fb2c7f8631accb838ef1233abf5a20a2cecd70712d4a8ef43c2ddab712d7c9fe06b4ac1d1376b3c4f92d4dd0e42dda22a67d044de0e4dd6667ccdfecd)
(k 7 10 0xef0fd6b8877f8ed1a221e6651bfc7fa0e21d5a46ddad767899a1c4cd0ecf067cce0eed03d90f3799bfd9ab320e6b9fe2369f0e9334fe9b1227fa8e2e41c7cb3c7c9fad726eff458fd26ef941c4cc45d2d0e51bfc439d2d710733dfecd53af44a9d21d251c5c3f546a71fad17f8216e939c9c26295cb4fd7fa8c7ec6daeb7))
(br 75
(br 140
(k 6 10 0xd703b4aecf1db1f6189557be428ab71a28757bbc6696e42c689db3b578689dab793c1c5b95e12acf10e46d4b4ac7d86fd)
(k 7 11 0x35c988c37490d7eb3c4950d579ae67c2c74c5c5b85bc2d5eef19a22acd2c64a16257b3e1a06ba259eb1988a58a757b3c8bb0dd2ff28621acd858b11dacd346763fc669a33b0b72c4cd929db0b93876b34cb2dc5796e7f96c5ba46970724e335da1869516e61ba5f219f272bdde1870d18657b45fb23))
(br 70
(k 7 11 0x8dced4ab735caf14a618859669557bbc5396e216b722ebb6b91f57be46b8fe12b253b55e166931665da1cb793843acc4ec9511eed43aec12a7f52adc4a93e2556eaf99c1c5289557844aec29636b723eb36b877a3e830b74aa948f9deb361bf441d3e30dde22e68a94255fac35b8b316e59c9d1b2edae42c650ed89ab4929da3f5863f4c39b8c3598ed24ec385a555f23)
(k 6 10 0xb714e5d98630d6e578bb42ced08999af5aef911e3f8753b55e1ae45d0ebb2763453eaf1ae2f4ed57ade670709dc1d5eef186528c38f8b72bcc37785db0d1f0c352c6daefd))))))
(br 126
(br 87
(br 104
(k 7 11 0x1447521cb11df230ea4f84adde7fcc52341c141df31958b721e6e10a4a90620ceab727e4621d66a110e21e562dc8726695bfd064f86924e8f88f84f67d1e3623f4728e6991d64ea6ba5c93a3e23e20d626d988ef2624c60b1f8a88fa167527c4a916d7678ef1454c6ae23e671f13151cea5dc9e46ab)
(br 118
(k 7 11 0x8faad2339d490832edf230ddf19077c8d194b82147589c9c8cc7c3abbd560838dbbdcec50aac8d2d23e6bc65f216e4393e9739c1ad22ab77ae427d9a5991b42d272ab1f7c92348491c4dde25c73acc55a162dcab89be5aea1)
(br 97
(k 7 10 0x1191fe2ee3f0506296ea51fe8fbe6324560a8324e4ac95c65057f850c6ccb20c4c657058fa5c2547ca84c593850cc4cf2ae2548332e67198faac6784a54262a44bb93829e98a0c9595d5d338f855a45df23)
(br 83
(k 7 11 0x2ec2ca4cff0b37fc1424e8e95977231fe82a2a21df291a0c2e6362e4d7859fe21a75244d767a5c2e996668cd32dfe3e43aacd0ea10ea6b88735c36a0c91a62434d74b9d65625635d2e1024690f2b59cf424c87958978dca5720cb0b46d9e4c497acd1b48d76e7)
(k 7 11 0x9726e254c52e49f4bc6c55a46ef25633c8c9433725e9b97667d5e824153799bfc9190b21d422544ab3cc532d2e1775d505572713712f1b4f9214d59e4b61614a575f31355b5c5992a2cc599c459a557646c14138c34ea9b23c234658aa843a9ae956692312b5889190c2c4c47ac85498dccc9189733ca58dd058ae7)))))
(br 141
(br 107
(k 7 14 0x2f4b318a5e9668714644966b71164ba7c5984869ec327c86a6acf4bcb414f499782cca120e5ea73b459b456e34441a94974f88323e976190d67c6430c2e4c55192f474f8618949b4894392917b6f4fcc45b90e4fa965e16e4fb444399a9e93da3862a2e5f0d27a66cd59efb0bb318b914a22a4c6b66343aec25a5231ade5e3b63e1595ad0ec52e53e28ea0a2c48c8453ae59ee7)
(br 115
(k 7 11 0x20c9708b4f94ecb26227e1acf2662459ec50254befb7aadc2f99e13ecf4adda1fc9133c43bbd2b262678fe9f53ae4869da26c12b97a25f63151653a1e624ac4ae62a73b57213f3329c529465895f2571f43bedeabb)
(br 103
(k 6 10 0xd15ca7c4881e68e53b0c9b84d54933d1d373cae53efb19a18a23ec35cc84ef48847c8f9f747398fb43ae418b47388fb20b1f5cb0d3e97)
(k 7 15 0xbb3f8ed34452b0c539da688b3618bd91a34618c3344b35cc141f2914acb327d4e244b9769a261a841664c6565f13195a1d7228e9597c19e56877a92941459a1d86fb978ed344769a227c8321c9561c642cc9761c1444843a0c952cdea2449f0cf2b51d721728725586fb8fadc0975ca9d26106a7438d110e7a843a8572a74f88317243a8429632276a125d72ed3456eef))))
(br 93
(br 115
(k 7 11 0x3d4ed0a5c7d2f4392f6b855a5495a1dea2cc4fcad72fb1724acb907f52a62d77d84ae62a77fcb429dfe29cfb7aa743d66a35cf599a5610e27b5e5e21b2713ef5918f520a890f543acc224ce21e5ed71272632f43c35fe8b)
(k 7 10 0x11e4dd23978871a286cb506262d155868b0df6186224957da763eb71a24bd0e618d18f8d121cc347d064b4448e242a2c769168f1a31f5592b4dc45886a965b2f7db5c2973195986275a225e89b5d161a3150b7112a7959a3318282573143a9cc3166d10a75c8b368c151aff))
(br 147
(br 107
(k 6 10 0xb32dcc30c57c9664b61616d0b5b986a119e61a16970689871f3ca5a314ed0798fb454626a5f23ccf45aac76867b1516e7)
(br 72
(k 6 8 0x1552345b94e61a8467aac958b9315dae71424b8ef0ab5cb3dda1dab912f0d2844bb15872d021d86ef508c30955cb3d5633c67b15ce8b)
(k 7 12 0x892cc62cb47fcdc77c8c21dde30dfe33496ae59e9725e3b63e2e59eab043b151676b9c7796e0f6b72cd4e1a262b3c5b9a2ff16ef53352e19acf1a2ef5585992112167ac58a8b335ce29c7aadccf14e31546ef1de314cd67a2e8e750c37f8a35b822c7c9126753bfc61bbc3fe963fd46b7508ef5591f10eef035b456e61bfc2ccb77f99a754b865a5c5bbb465a2dcf2b)))
(br 153
(br 107
(k 7 12 0x559ff370b733c469064baae3f1909755b9c0978faae6e30c61956b3186f912ecf44e324adce7919e4ac98a566112ec37fcb42848ca6eb92f53e6192f558bd0b94bcb4e77fa2c558a34bd3e21cab1169f6292f5e8792564fa8d6e10f2d172790f22e43caf4c625eb955a2d9efb)
(k 7 11 0x1acab0675cbec465056183fa24955283ee2a91a7d72156769637dae4ce30d3b1f065a7d2e344ab8984352eb12944592217a794fae428f0d24516cd7db3c66859b14cb7a92312b3c828e3e97acccf33bed72e71a2538b32f5164ac5b98686a62f90c3868c34f8b94c656979684c53e5989795a9c2cd7262a624ad2ec30c32ce92112bd4ae624c4b35ca2c4ad2e4acce30cb345b460a2cca722dceff))
(br 81
(k 7 11 0x3ee5e33e3f5512e344fb989f267d1c8f85c9eab721dde7fcac779fe6791f33cef39dda1df132e4cf68859b9df7631135b97212b5caddf633c77ae5a2791ce2e45bc4dde44d9e3bd2b33dff2d1567399e2f4b933dfe8b)
(k 6 10 0x42c91a56e7045a7d723d67210e196e72de9eb916e55bd656ef13b1f287335da4c5a2172ed13ed119641b0cf218aa53d4c34ec7c18a75689194b52b0ceb9538348f32b5b8cf41586ff)))))))
(br 102
(br 141
(k 7 12 0xaf8a8ad14eb914f0d67c148289b12ecb9190548d4e2666192e30d67194149cc8d5e09f5388759c641daaf25d3f236b8a70b198a469f1da99a623b52991abdcef504898e6216331738123313190e48ca54d887295472f6b88729cad35c39ca78ba442d838a9cb96b8a539d228b12635d0e329ce10e619af492d873d252224cda671ae292916185b1b421cdaad12a76a2e9106d2066ad75ca5d9efb)
(br 147
(k 7 9 0x6192ead116d70ab6b9d283bb42ad5e2bcd78c83cb5c2ae72569aeaf91898aac45a2ecb0974592376abdcef50b328e56043cdd5ab322e53986cf50847a9cc312d539d461a4429e5aad4b85691e65a2dceff)
(br 144
(k 7 12 0x11f41c21ab1538a161bfc7aa0a2cccf25d0539dfea3025e0a91c5c91b5c91b9dea0c34b8e72b4d745ba60e0ff0539c1063a9aeb11ed4e1067b61a5c5860e6791533e6e1ae33e9eb0cb52e15a970c6a112eb30a1ada3e0a73a2dff331ae7aa0a19e61cb44f9aeab8389ea6f0726eb326ecf0cf08ba5a170796a5c25d5a7a89786895a5e4b057f91533c13645ca5eb230ab7494e11350a7cd745c1dceaf)
(k 7 11 0x1f71f39d073fc22d172b453a2e6bae5fe35c4e4d75cbfce77da8c5697219e1af1796ba4e78390735ce71ae35e6a39c9795b3df60619e49d13e6ba2e92a109ba84fb1169759ab425d4e25ca37d8a12ccfb1f6d745ae5ff3304fa5ae9266e783853a66b91339aab5feaf))))
(br 125
(k 7 11 0x468f282b0c13ec39e8c32e60b1722e27d870709f1fd36e7256518d11fc9b98a11e7968d3e7ad70ad468f29e93551a0a1fc20e7a510ad2e46743a34368d1a2946344fe7929268c163e10e21cc6830d19e944a993a458c62257a8d1594391256459cf55a5c96d4f5a2792623169215a872dda3059984790f3d2921ac839b8b9abc162eff)
(k 7 13 0x2e4d71861ae893148f9aeb98b8d11da4d65ae983aac4bc57a9ced15e22daf337484c50ead262a77fb9c3463e15ed1838e922f3173917131526669b931539864dc8fa0e2ead1174189baccc329d1ab911761b145255a1767a41b45ff05))))))))))
(br 144
(br 105
(br 118
(br 122
(br 91
(k 6 9 0x9dc9d2f1671f15e8f8872ce5f0327623df275c4c9ba7e27a9aa84b3ada964fd7617656cfc56ace76ff)
(k 7 11 0x970ab87c8c7f87b2ac97a1e1eb313e438755592340c91c4dde0eb43cbc5593f238785793f3f256b348c919670f07b4fc4dce13e7b0f64d9d48c8ad26cf2990ad478ad28d2f3b08344e8e87a1dfec5059d1c1dd3e53c8e1e15e4fc8c1ec8759853a66470f7382729195d328f11e9f081d1c81ced1e628b384fa3aaf3b59a1dfebb))
(br 127
(br 98
(br 72
(k 6 9 0xe70811d4d643abc7710f4988f1136799d5e435cf4104bc969a28c7b9f91391892d4d1f67cb425c9bb3cf61ed2a1367b28ceaa1)
(k 7 11 0x282ad0ad20d2e4f89f578419dd0e2048ca653747043ace170f2822b49f21a75508758c84668e759683d8f92cd0ebb0f2ad20849ab44fd133a875c94f3472ad6489a4a13e9721c4993e439b4439d65a27c4fa1e8712e5793643d13439d542264750a14b95ead0af75c3c43aecf345))
(br 86
(k 6 9 0x7b24c4d8933da7c8189bc5446acd5ebb12623c4dcd27b59b3c1c486bad2622759508750e6359e428a0d5e0d641c9447c4c4b92641d2c3d907373488312626e5d509ed22b7)
(k 7 11 0xbb16e5da3c9f9ce878875dacc27c49e0634aed1e43c43aed67250cf2456a2bd762ed3659c344388c9a447a3e86a456e3e4234d2b30f92cc7cc0d0e8f246465f221d66af0d640d1947a1ab75d92333c4ba1eb366a548793e08757c3d6623c48b3c1d4f69f5a8eb0eb25ec686a456ea1)))
(br 102
(k 6 10 0x508e92861ea70a774b9c21d6613d4692a21d670f20dd208759c3d42af0b34a857b3c67acd4222a9f2cc59abdd303)
(br 117
(k 5 6 0x27d42b715ec50971dc43c3d5e254a1142912b56f0b)
(br 87
(k 7 10 0x48c48cec33ca119ee913e27d9ec589be4569663a64e10eb37389f13d8d966e70ea7caad8a0e97ca544ba848aab56e27287922952842dd478d8d6ad10224cf21dc6b48b159f0312225a914a89e92e91509155688f24e970f23ad643a8973c87550d1447d2e91a458b0b)
(k 7 10 0x2ed0d1df030b733c67c945bba467b160616f3d11f25316160bb4ab9c9f88f2852eb716aef86a448796e1def96282853ec56783e62e9f13ee70f94fbbccf4d8e729c9f2ec73b1447a3e5a45f9f9f2b71422dcc581b3d2313))))))
(br 122
(br 83
(k 6 9 0x12649d6f29129659315b9672f1de2edce53d274bd6f230f95b9ce13e9fade471321a5990d73923778b72469b7bc142469921e6b0f)
(br 76
(br 127
(k 6 11 0x6b26211e35836c3cef2311af957b2c09f899968f9184f93a8f7caf43993e438569847b8f943a747ca473d47aec4784d43acc25c4b8ee9f176874e821d3ef95e87927c82a5d5ac5)
(k 7 11 0x4bc91c4c12a92d1e0a3ae5f1f03153f2389849a468f17a2b4bd48d8a9f82bdc10e56b1457b360a0ad82b16762ce5e0b29d2b4cd44e46ef0cd9892e3bd6623c4658a9f136af89b9c4f84790e4f9668e315312cdce2f44fb2c4fbacb39785d9968f15a15a736287765a7c2ad1e4a8369dd9659abe470f))
(br 69
(k 7 10 0x1d72f4d52313e27c4fd1e0a3146289f82bae5e27c2f53f1318b0f91bdc8984fbacb3829f227c4358a20566879783b92f0520a9318a9f07162aae46ef10f18b059892e31427e2687af6464150f59b9c25d72184479369f21d76176875988356d3311e1c4999453f230a14386328e9f47be57aff)
(k 7 12 0xef13b51dde8713b51d2377905226bd7ba7c197311729782b9c358b325c62a7e761665cced051675b3d87c966875dbfc3dc931ee27e1e2ac98a7e3f47828ef3dc7cc0c32e622bc9f759670f978a3a5ef927e26275bde5e277314fe3f055b8a3be40f6b732c82aee7e10354d0ebb7ca3d1f17a2b57641597310f65b83691abb43acdff25))))
(br 124
(br 92
(br 93
(k 5 7 0x4bc13596cbd0ea725a4f48d81bfc29e5e559feaf)
(k 7 12 0x26c9313b24dde1169b7fa1c77a9c2694e4988b25aa74db3c9294eaf08bcbd4e7b832cbd8bd3c819965ecbd6e16e49c1d5e1b4af0c2877fa0c9fa5e4bd6e49d5e276872adde22c8114e5d17a96d3c49ad42e92d5a9d59f2b2aa2be7a2dc55bbc4bbfc25a5e9856e558a153b3c82a4a53abc86156ef20a2364aaf0bd929165ab3e9629c0eb2d53b3c6d2f53691))
(br 72
(k 7 11 0x52c4f97a9b0ff96821cab4795e7faec184a747ade7a952ca08d89adc0c2cf89af6aa1174f89f1368b45dfe22d9ebd1fe8b8eb53ade7aa113e40d075d90322eeb0cba6c4d6e41d2d107969b465a355ee9)
(br 87
(k 7 12 0xc51426912d8c84393e9d2f58b590c54091e4ec77a27473fd0e3fd0731025b168e4d5563153e3149567846904712556e2cce902dcff5da3cb334a5427c9d2aa62c530c9423cb3a285da3cb392a621febb0ff5dcf52a2edd29919ea7)
(br 127
(k 7 11 0x26d6a6589b5ea7c2f51ebb02337198a7d7a598515328f034a3d372517a65cc5767108cc0c81a5ab32dc21c6992a7a8f5da549e89ed849b8b81a5064f5314faf5164b4a3a62bd5aa843993624ca12f50e21c9b3a8bd32c21d7a994f89f2d28ca1d76c5)
(k 7 11 0x11713ec52dc45d3e13ec52859e5baf4629de8b8ef17acf3a85ecbd7629c8f3bc74a065099628450bdd7a9f17acf898ef25e77a0cbb1057b85aa84cb2f62e9f98a6c142ef14249b3d8a18acf5e917126ef2f50622ecb28433cf72631750af53eeb)))))
(br 116
(br 123
(k 6 9 0x5aa6c1dcb732dd648c9332c89b9d373122696a1a4c5073ae5e49d0f29b139189f04dcb5cec532c17d96b78ba448a896c1d15439155b836c3dce1570f9184baac8709b3ad4e47d2e8108365ade2eb9)
(br 131
(br 139
(k 5 7 0x18ae733c5b89167c4c5bbaca691f1564db3e8e56ae46792233d5acd)
(k 7 13 0x631d572a72bc1e55eab1723ad5e14f3693a868a72eabd768708b5c826d02ad2455ecf15e75adc4c85aa6e620baa7a9c1d526b55c9472dd3589875174814d59ae719e3ac9133456abd32122b7334a395ab908156abd4e14eb916e47a456b0b1722edce03aab572932dc5d936e79785ba44cd478a717266b9e1e2b4cd15a87ae43b98a5ba459f23))
(k 5 7 0x10b0b3978b325ecd4cabc8f8b39796ab719a33532335152cd6ae7093adc97488972dd7227d9b17)))
(br 130
(br 127
(br 146
(k 7 12 0x15a4796662a644792a15e47b355a5c8b9629842ccb93a87740c4ed6e5ca4c5ba0e98b2cc2262b72cd3a27c3b9268762964488720ee4392e57acc5ac34ea4e8912658a9b18a2cd0d348c54886d0e2bd2766266ac44793165847d8cb34c6761a4b94c4b341d771f)
(k 7 11 0x2b499d6c5e89d5691f4a98a08f839158fab42b522c54c82cceaef1625d8bb59a5447ab517490bd4596a2f4c25c55b2e3172658a3145e9968b0bd8a98a2bd96992d422d722bd9632cbdad9855b3119a08362a743298abd3353219a650bb2cd3a9517aa6b162e2f44193e47b356b191dead92a2964daf498922bb12ab145858b2c7119a348693aab56b0d))
(br 117
(k 7 11 0xef13e22ec57788bb159e41d1709d9fa9d6e3dcef9d9dc314b1459324c4591072cadc66ac54e93077a1d8a5c849c1ca593747086a44ad83ade4a4c8a3a1ecf53abc41c97a8eef28e4794f0f4989729e2e51c53a8f0f15b174f92f27c8b89397ab56ecb07186887a0eaf1172dd22cf5c90722e9f33c1ed224f926b756883abc43d0e1229b8bb3d8abd)
(br 92
(k 7 11 0x872acb724d2e2ac932de0f4f16e24cb79f84997e5e21e1f3122e157170c33b5bc7c41ccf4392e4c467a3e4da062e13149b3d6a4c45d0839750e49b34958592ceaa98a354ee71264390211626d4f493a8ba2accb22cb505995a76a746861122468a72bc933a8d4408459d44da059e22cf6499944087b204ba22ca7469230934594e99b3ceb556689313649b3d5aef)
(k 7 10 0x5ecbd3f33d1f18b17049cbe1a32d5a1dd8af713a2d61aef132177191770d53891a7c8fa4a10e532ae62c577abc2e92624ce71261749373cac4f92629dce658c8934eccf21f230715a85d10f38a4d4ee786923097659eccf14e25ccf8fa4d5acd))))
(br 127
(k 7 11 0x19f3f4e52f2735927e8fa1f4d4ec23ec52a857aeccb4899b410af2f52233c6927667abc4faf55a2f67210757a45773319627c4db9c989664aa1d761414aac50f67840a3c40a6c879c44f9068399e99a843dd3ead5ea2c4ece79ca1e2b4bb26c912725dcec87976bd4789122a24ceaad11e1626941923395b824e767b2ec3da8449ab45e8ea4fcee73a6d3e2850f11e49ab59eb5)
(k 7 12 0x53cc58ac4c8399ecd09b23d9ab51ce16ab70bd438a749865a9cb55bcbc98b9d2212698cbc5387b262935ab9d36f70b5926cd6791324ca719e0eb3f33d9b4119a5acedce24c4f99e538935aa6c678a74f90e27c8715acf4085a9b4cf49b365e0ab5aa4425473926a73ab348995e14e9f24ccf66ab45595e66c3e46ef20e9d85593ef741d0fb599e41ca74993f27d075b8629968b29e4627e57a9e16eb)))))))
(br 102
(br 87
(br 118
(br 80
(k 6 10 0x25c67a7c2adfa2ae16d718610f19859569184e89a814b88d30c85a1d6612a6b40d9f0f23e898a1c3d137a92344e92f3)
(k 7 9 0xf321697206ab1433a9aee70b33087fce43f907232888d25cab92c3c2ae7241939166a78584bce5fe1ce1f1921e8c8a73fd2e4647995b3cd1b0f598f33fc4191b469570f91bd41af0b3fd0642d2e40d5627c29c9585b5c81a168373836a9c9510e40a5c438f340a0c679668d8832ce168d0974aaae1ee9))
(br 130
(br 86
(k 5 9 0x24cc33fc6721c7fa9c30de632dff071071851619e8761a84678a7266460cf92bcd2622dfe97)
(br 80
(k 6 10 0x8f1fc8727c83a0c1945d22a8120e3be467f9853e0ef4939c3fbbcaba2b0707fa4bfde68b1061fe8343a9c1c5e63cd0e27506565233fd1ac3)
(br 92
(k 5 6 0x1564092661083408a39d498966f338a2c4191a33cb326ceaa7)
(k 7 12 0x47984166cf23d028b12658a9c3086145849a0c175ce499fe7553c64598935388f14e759587fa2ca730d0623c5991f0f12623d1f7fa0c1570725d1e59bce4a15632ca758c3c409264b8ff83a0c24ccf3fd166190733cc21b562f30994d90f20eff25641c8b24e8ee7539d61a7109346d4e4d8e71071f14b53c3ca3bce6246c8111eff4b84192eef04d9176b77a9e4629d66f5))))
(br 126
(br 115
(k 7 11 0x40a6c48de6950e2408289d4811416b9c40967538902654d832a04a0a32714786b9d4919ae514a8692044692a7f2aa9ea9229315a089fa7935428b10e19e49d1c25d16b13a8651d48d21a6d41850d5c41c6daea7)
(k 7 12 0x67c344589f2ac21d4eff50cdc2ad862ae0e1d4b18d8509064ad2e8b12e4ec4bcad06a714227a9fc1d064ad2ec37fc6424d4e1d5860f3599724aa2cc329d1a14e652b6f52e430cea951062644ab0ca73ac652e0ea44d3179c9c22d064fc1d5624ef31299b92e83a7ca713e41b0d4323))
(br 122
(k 7 13 0x156818a730c6194e8d0cb4c846a4d4e2358630c9a9b55731186b387cbc25c328c25992f2511a5992ec387bcc8784d54f0f9892ee7135468838c9ce2329fd2c47919b5cac1326199e3287d6c87bcd2e4644be570f59bfc25c4bbcdde2643aa9dce29c1e68b55c9c29d362ca94d5d6b3cd16e78989729cbd12e993cdfe1444aa342357a23532a709755b0e1f23)
(br 116
(k 7 9 0x85c3c4bd164cb9c43d0eb308b2acba39d021aee78592d13f191aeab14e27c40b5d16e79ac1c23e97135458ab61c1e5a08183a2c51e0e4d92a997396b16747095a38974995665a661ef32328389f20e830cb53c3d1a3cca713e79b0c569e6b314e61916cf5092d43c539864193f194b84c94e9741dceff)
(k 7 13 0x2548b14210ea125e161864fa844993e97918751364aa6421d0620e8dc8ceaa773bbc3698627e838d733e8e8b30c2568212b418d9970f11e3bccf45c8d2e35d0728e91963a09b423e87d04e29755832a2c4184b99e8b3892b41739231ce40a8e91867d1d2399838b3e828b077a1cba25669a3902c350bcc30e322548b25e83a9dce116a0d6c3a986950b153987194b87999e8b29c67b0d42ff))))))
(br 115
(br 92
(k 7 10 0x1ea8283da8e369f12e8189b2ae0e26c9712e6593681829237ac5c1ae55c1e7e0e635d2e4c56349b3e368287fb2c83aadd2b50977f9ea3d6a23d4a1a630596825cf6ff21ef520efd09795a16256433d937059f821d224193e21c836bbf491bd44ba0e0e75967c1636a7)
(br 90
(br 116
(k 6 8 0x206879c48392d81a6c46c8b4f8839c55641c83d2536d70fe43d6349d2e48d3f7fb2c878234759ea5c51916434f73f7f88da7c3d936459d60ea7)
(br 134
(k 7 10 0x713d87145b3c36a2638aac2374944cf649879d244fbbd16a12061c5ae9b1264592224e1e4fc913cc285270f3f90f1171548d1e0f649956672444d84dcfec69dbcd2ecb1266b83dcfcea1d5461ee1e1fb230eaff07f9d68f07458910cfaca468b24e36a7)
(k 6 11 0x27e7b331e7498a8d783a2c13e6bcf5498a86ba2e0f3f1ae1ccd74fc6c4f85d3d9264088b4ad1b32c4fd6340c673d8a3a574f0e36345a36cfa4c1467a92ed)))
(br 88
(k 7 11 0x8f33c45a5687a9c45a1ecb35c7f9266527e8d8ff24ce2079a6d9e7145867a8c21a5c398ca4390549827c8d063bccf4bc6c33cea20e679d52b38a2d4f0d10f45d9626b1b53820c7145b2c1ae738d87145a9e460e28f0ff76b5c46cca3aa9d2ef5)
(br 83
(k 6 9 0x4146b9c498aaa41c8321827e0e8b46dfaa110b48d168d90f8281ae711d67e8b7fc3448d064fa1e48d077fba44d61e0f687d1c1ee1f353fe7e0ff3f22c1cd3e87c6e46f5)
(k 7 11 0x46c50a2c0ff234c8a48e30745a6c414236f3389330d11622de6e94d89b28c4166e13e79c16928b50b3c508e91eb358b838a3c1e74921a6a525133d93f83a8516ab079a1ef58b89189f9fbd448de67fba53220e7fa0c7aa441fa8ac9d1ef31d23287b50a7d16cb)))))
(br 75
(br 127
(br 97
(k 6 8 0xa3a1e959c496ba4134839c4ea14938a2de6b321e4b60e3d52d434f607374a1b2d79a5442c8bab89127e0e20cf61343199e2dd2c8ca7a9ba0f353384195c9d13745935e6a1)
(k 7 10 0x232f53b4b92d48c91943486ab4869263da856a1e66ba2d72cf21a434e99692620c339ed4220c7b0713dba4d75c90525a32c643dbd4d727e498679d923465057a885a32b0a0e7596c3562a70e9254f53a8a36b9e635c755383ce1a5c942811e6935a83f41cd7126ad12d8387509e690ea349dd27a4bcd16b3))
(br 118
(k 6 8 0x8da841571f9f8cf35e371914f2331f6b9df0b25a35cb38c92a29c79acdd218683508a72cc50b0deb0f)
(br 122
(k 6 8 0x27cf391c6c14eef91c341661ed4f2377c14589031714e6189930de650c3dd8c53c6c27596818b8cb2acb10f658a9c58a641eca79eb0e470f)
(br 126
(k 7 11 0x27c85b5ccf0cb91bbc35e762161c556b530e3e30d4227cf365891a16a710b1972386879c7d075c89327d42b5082a860ec33387999eef13f0735d173f12328e8fb0c9f83865c8cf377886a9c9516a4f8b579ae59e3cc5ab3daf1b)
(br 130
(k 6 9 0x4f9970714246e92cf13b0f0b55998627d9632cc38785a8a1619c40aaa145ae59ef30f64393e32de62b4b92859e33d0d16aa11161e6cf9faaab9408cf166679a467a843d93ecb9190b117294fd26ef)
(k 7 11 0x19e4b44ed2667ad6161ec6594e9327ccf91bbc1875916a61d1e5a91845cb52325a8fad5ae2845a9869292b2d13b35d6b236788b11b27f0baca76b519667c8dde2c6b530e1ef3216197172d465a661e1635a9874742c30e5a28f2d2e903170d72e9028fa5b3518627c8150c8e0ee9))))))
(br 85
(k 7 11 0x246912074725b0f21e45bcc1ea50bae0a4545088b5cbae06434e93d41b5237ab2c7aae43d9d6a1878e922f030c24c96a7f17244cc350a2c869d21848b5c942eb83a7c2842065945ae60a43dd2172672068b7e8951430376b3c1672d769172cc41c8dea27efd51883d44504ed7ecfc45dea83a75d613f86bcced10d4665e4c5479f99efd3d516d7)
(br 90
(br 103
(k 7 12 0x51cd74591ef31334593b47bfc24dff0f11e4991624c8b7f89322de7232464788f388932044f9267fc645192b9f8c358de749435421e68b29c9f24d722442da068f0ce8da4d5b050f61c51635e361027f8a7a3a2c45c8e1a2369f0a499e369312681a2d72fd11628c8b40c33c3d42ed)
(br 107
(k 6 8 0x23e3f94e59c2c41916598812648b51bfc48e7e478fe1431551966f30e98388b7f841d428b46dfa456069f)
(br 83
(k 7 9 0x8ba467b0bd91a7c3a61eed0f622d1b237234fbf411b919060cb2345a853e41526ef17a9393722b4b0f6835186707b5090b5e8749b5973f126418ed3a69a919672d879072462f5073f09f5090d3a57b330cb2f62a2f49f83d2d16ff)
(k 6 10 0x7995a87bfc41632454939ec9faa26d868a89b493a1e7b74b2c1624ca3dfe7990515a6d498ad11af30f340a3c22cfe49d1b43cce9359886a6cb320aad071285167761bbc1fe935688aa0440c1d429f))))
(br 80
(br 97
(k 7 11 0x1760e8b29249906eb1da41e4e2b482d2427d8c82d4482a75d61eceb41e1e871078d848906ef106ff758730eb83a1c339ec91a0e3d9070f69d46dd68387a9c7f9238ba3614e779ce1e2326b1cd3f46d0f838ff45c46d070f1fe82a1f0775a7c82a0e524ef11ba4bcc7f8ef82d2d230ee828f327e0f374590b3fc21e661dc97a1e9305758a741e1ecf)
(br 89
(k 7 10 0xed15a79a2c2b4939fef3459da0f39ba2ced43bbc4dd491744d768ff21eed4994b1fb3743d0ed707fba62e3cc3ce0b4b0f37f8f382cdc49de7234589b8f391a2d0343ddacf1de49882bfe561fe876b8cf1fca3a6a7f9ec43c1e1ea7)
(br 83
(k 7 10 0x4387fa468b4fc1c498399753eeb1074f91742d0513e554b3237788b24e677f8f54161e7b20e3fc3dbae0acf19e87887bac4d61f237a9fa48d0f123459d69f83841c8c27d1707116cf21e1c46941badfebd)
(k 7 13 0x10748d1728c8d91675a7c3fcf34591e1e63ae464ddfe2c7374bd053cc2b2654da27233fe0e8b103174fb2c26ca38b95b0f382d241ff4982d2c7993e414ffa4a0f2309f3ce0b3720e1fe83d2c4fcdc4fc8e0ab9459dacf))))
(br 65
(br 107
(k 5 7 0x2167fa9c2467fbd47fbb56248c4c9169f1fa7fa9d7b19)
(br 83
(k 7 9 0x8d8bd74c8c85a0a236f591986ef086c16660515e90d51c64478b186c167e4644795186c15d6ff07b3390d3a6363a5d6434e90c391c1c3b4ff2d9ee5a434ff0eb7fba57a1318dcd42d8c38dc8c589239a9ec1631b91badeb0f)
(k 6 9 0x1261ff191170523d62ef0ca8295a1d6991159ba2dfe3ccff51c75a661e22c9b3ac75bfe0e9f08b3ac568a3badeb0f01b60acb569d3074f88a8cb91a0e8b1233fe322b45982bac32d3e43c3ddec3)))
(k 7 11 0x7491ecb0ff0eb46e6b0f7a9073fd0f74a9c13598c3c91ba54e12b53c8c4394f0f4ab0c778e9678e93d54e1197fa0a81b3c7fa9e5611723798951fe76ba445ddef541c24dd252d357aa9e1eb310f24d9e2070f20e8bb2d3e1029f1378289391b3d16236758cf41ceb3fe97051fa7a8eb82a8e3ae57230bd24dd27ac3d4eb9))))))))
(br 126
(br 122
(br 145
(k 7 12 0xb31cebb1969f13e799fe3cc4d8bebd738f35987fa9ee75d9562372928e99bcc7b9722c58aab24e7b9cebd57a2c1629b738ab6284aaac46bfcf702f93d59abd2ae75da64279622bcbb0eb2ed6e4f176952aa23d76f74692e2ecaf12a58a7a98aab1b2aa15ef32eeb319739292dc75af542a7053a349714ebd7f92b1d65b919a3a0c94a84ab7785d9420fe4f9447b55c4deec3)
(k 7 12 0x3fd5e8b29cab0ff4b92f3ccff458b72cc97538ff2ccab1ee8f9e651dfe9761cb430dde186ef2bc57a5e8e0b75388da0d873116e55acc61bae5e25c599421ed064ba9c16c839f92ec37fc64459322567fc34aaa6a3dc6d4e276cb07b906ff5d8bb62a646585dbfd1b2fa2c28c8b25abb2bdfe4edee0d79fcd417cd75bcbe36a79887fb14cb2dd2e1033329c53cbc53c34276a75dbfd66e7))
(br 92
(br 90
(br 103
(k 7 12 0x25c8b05d2ae061961c4778fa5e7e246a5a4cab25cce1fc556b29f99c49a9c4c51f2e85d35a5e3626e590e34b1266b45a445391b499491fe2cc6b93c653745845d0c4ee7e8dc7c6b4bbcc25a9fc7d2e4587b1ac559ce7922e0625d3725e9491379d250720e4a6927712f0312f1f39e369f0811fd3e1a4814b8ab26e81a0516d7)
(br 79
(k 7 11 0x3ce2a9187f46ca37c92eef2622ee3e25d42ff22a20df22373b3fd2e4ec98aaa93186a191bdca5a4682849a2d1b2ee5255c1c91a620819dc6d03a48970c294a7a7b99894aecab83b9c3fc818a8ab838ff1225d2052ed7)
(br 107
(k 5 7 0xc6ff0c6e7232f313f4bcff458ff2052ec312f4592eab)
(k 7 12 0x3fcc3122ab13b48cb34988b22a489fd8679897a467f55bbc1227f499461227b41d561467b5d8bb59b9c839ce0b32ae56e78f882b9dde7f847e769314f47e52e71fec310739e7e778839763eab4887bb0c829eeff418e747c8aa76ef3fde6970f61554ae5ef73bd260f7419773b067959767b98c348c28ac15fe0c624e52910f6bb7384ee3612e9345bbc509167bbfde6a7))))
(br 104
(k 7 12 0x10708735bfc79b5c4f5fe798779ef3d1767bcecf31e6cf91a341a5ae47c35ecb2746c35ecaff798af1ac954ec4893ecf3ce469703cdde7b25cb30694bc7d1a0f34b84bb2d3e0cfa589f8f9e759499946792e953082ecd2658ac14469e62be46828832ec4bbcc21cba1746db2b5cd22aa5d19422c7799e6ba4c9f3291f4a98447d074f976798439167109779a16796b936b2ab)
(br 97
(br 145
(k 6 11 0x414bd3f8ab2f53ef7156ef0ab48b3c4b84abfd164f49ec65139f85eaaca17bce47b9de4a4ab2f53e27cab25d9f471fe7baec3acbb25dfe1423cbaddf2b)
(br 130
(k 6 11 0xef47c46bdc7792b5392e19eab20e2d63bd563e973088727c97629748f9de2369f8395523e8325dee93122107634ac8fd551a20d0a20d294aadc17495a346a4a88325d8aff)
(k 7 9 0x834fc1c7fb5c8fa0e6bc6c949f2f7107459767baac28f298f9ae04fd3e53478391f33c678cf2eb5e1618ccf7fa5c6b85d4f9560ba9f0bad74b86bcfd1f418cf1771516675a842eaac839d6839784bc7cef11f46d2ecf7988b1e65da345d9d68313e6b862d965679a5dff19)))
(br 83
(br 115
(k 6 10 0x6ba5ca32766b88335d2e42d462cd2309f98967075dcb46ba7a4acf38283194343aee0e0834ae9e205af5712241cfe16af2528c8bb27ccf9e8f31354399f3d9889f4fc9710e40b3daf1b236f7)
(br 80
(k 7 10 0x83d1d3b20f2f20e6bc2c4ccb64192e25e96ff276a3a5e52dfe2964bbbcff79c6422ca58f34bcadde097a4ceceb7b875d1e0e0c2657fc140f98da7e8e3de7641e5e1ee9f798458f6872f5051eef37fcdc578651df5582894a0a3197b2b55450d554fbcdee3fc9491b79bbc7b9d69f2bcbb23)
(k 7 11 0x9f13e5dcbcff3cc2ca621e65d90491328ebaac142ee8e2ecf70b2af9588b3dc5d916af79889a7e8d90533cf3579137bd947b8af67cf6ab2320a1d644e46f7aa84acf382c553d9893b3cdae832162bcef49883244b37f849a459e2771b1318db3cff05d8285d8cabde63cc8ca4dae97)))
(br 69
(br 167
(k 6 9 0x253471ae4f8af41cb343cbc35d7aff049c1e8e41e5e27cb335dfe1af47236cf1aeff4bcb424d5e28f074f93713e97678cf2cd4b20c977fc1432d2e20acb2f53e27d5e4149751d9f23)
(k 7 12 0x1291af2f3cc83a26ab09f7b89f839154bd2b7fc1412749b2cab77875a847fb2c7baf53e20f5711acb2f59e234651ac951fe7957c8c6b883c145ea5282d1c3acbd8ccbd3e1ae4f90757d1d2f558ef2bc2be32d77982dc14799ae971aeab67879bbc839e6af0f72f6629f33e462f4f30f65992f2d1e72316615e4b93e658a91598c15ff33))
(br 75
(k 7 11 0x1ac7b2ac3d902cb1064f9e62adae7f9053cc9eb9d2327affc39e49d8e74ecf64ed564ecf365cfc51ce6918a3cae9e206e73be7627ccf2adae7fcb447d6e32d3e1969f6789a89f9db9dae79c6c9696e47d562dcab3cd96f7)
(k 7 9 0x3db9cb328c0f6a1488bd414a107f3fcc69541adc17ab7418b72cd421ae95accbb73a1c0beb74187396e7bc7d0e24448bdcfeab03ae0ecb418cb2626b9eebd5587ba363990e5d5086510733cba7fa1c1ecca36a0c8299e79a05ce9f)))))))
(br 72
(br 98
(k 7 11 0x7bb0c61abc15e67c2d8627667a16d7768ed12ac37f8f7236cf0c367b2c3a895619daaf918d12bc5791f499fec382a5c4393e41d861a2d730d261d6d7768ed15ed115e4b87582b0dfe0f74fb0c4fabe46a11965d88db3cd74c8751941955e6586567c9c8399ed7458d733ddae7)
(br 104
(br 90
(k 6 10 0xf70f791c4c3cc979e6a7499563dd6f2720a79a4e4b90520ab732e7e32c4f458974dc79c8d057bbfc22dfe5588acecab5bb5c42e96918cb459238983d92665cfc4789e8b7f89f216b72adaecf)
(k 7 12 0xc335c76bcc41d861fe97897456773710e3ad056ea113e538a7679762367bceccf5b84f9fe2ab1b67b0c319326792a328eaaf4b87b9d44ba367badc318c33aabd432307b23e5796c8315f2b7f8af3fd76142ef29c539424ad2f491424b9075387ba4677285de41d544ba55870513e3adde6b8cb678d75d91f07f9fc9cd75b867cbc76cb481a0e40d1376d0419506284eb2322a54cea67c155eab))
(br 80
(br 97
(k 7 13 0x11b22c9721a978d70eba4a26f741d3e49d075790d779ff411de7f8af23f1b7c92f24c85a5eb70af3aa520f72be9f29419574715eff838f741c3a929a7c7c1d6924a94eff4bcb41de7ba4c95adcff256921ee77a4c308eb25ceab7aac14978974e5fe3fcf741d3e3ac4a93e8b3ddde2345d0ee570ba6b0eb46cee359d55f23)
(k 7 11 0x3dc7b9ce8b02269f3ad1eaad70f73bd26918a72be8e129a3c1d234f812e935ac9dce126b529dfecb0ea3bcca236eb44eaa54c9bbfd239e84bcfc4b94944c3fb2e4e6746c419133d92965bdd6a0f64b9747fa0c7c9d71312e44df275cddda46cf73e418d968d90c829238d9237bbad4eb7))
(br 74
(k 6 11 0xc313b3accb3b56e0fed7129a7c7c8fb3c86bfc41cff2be1b231298fc15869712308b7fc1d765bb9c65883a46af33d162dccf0d744e5aaf7683de3e9723ed73bccf21a35abd86ab)
(k 7 11 0x7fb0c4f96e578bb1865d8f3279654e30d2f2304b61826dee6baf4cb196c3a08b732aac7f9ae28e6bbfe6235cff4ba0e3bc32dee77b0c5bb5c3b92620d0765bfe8210c7fa2c7fc1c658d73fe5a8da5e963fc89adcef162a71de2edfecb91ad45d8d7106bb458b71de9b5a8ff1291064e1ef152c5feb5658af0af3dc7f5dbfc5bb5d4ee7)))))
(br 152
(br 104
(br 130
(k 6 9 0x3ab3c48d62ef28e49a46f7091bbd163cd2e41d7648c9724679a0deec31764ccbb458c54acf39f8cb1065354e65cac61996f37bbfc1b420cdac5aa87794e41d1c41cac419de53d54eaaf)
(br 145
(k 6 10 0x1ff571de7f9e667b2c51cf34d85da9c97618ef33ca732dd69d1de679e71b19e30ddf2d2561a5765b84f9dca725ca161bdc14f193a89f1d542144589a45b962631865895b5b9d50620c419d556af)
(k 7 11 0x13e5596ed70cb45bfc285ee2accf7585ba855e0a1459071b6b9e63ccd707b916756bad5ff370af418af6b855a6c8f9de7ba8ec3166d779cb4778a73bc77a0e836183b906ef33c9f758a720dae4dcab16283578cf35de654c5d9164e95f4d1165d8694b8975785da0c976b89779d65ff19)))
(br 98
(br 97
(k 7 10 0x14b7fb5c7f9ef051967f842dae95bfe5a19e9f20e4632c711fe8382a5c21496a3e6120a71aca8e25aef33c4190aaf3de46ab216978d7499073bed64b68e106af25c4ba7cd77f89712f3aabc3bd168d95e4bcab7ba7e46a1)
(k 6 10 0x2ad1e4bbac829ce4b5fe871fed728e33e321aea12ae5e8589b0eaaf82867a6c50962af918b10e2af14f85b5dce8b1fe6b8d74b848dee9b35d561eebb0a227c3faee6e41a6c7fb5dce99))
(br 80
(br 97
(k 7 12 0x46c6ba2c7fa5c2bdde35c83a7caf47c9da8eef7c91b3acaf978eb13a9713e6b92e8b0ea51de627475a6abdff19276a9a8e12f1f23eaf8593f47c579df47798f335d4d0a5a7c79abc973994f477fcb4538f3579de3bcf74996e4aceb56c75d2d53535fe12e932deab0514e4adfe778854ac2ad3a8327255e8e959d55e1ee55cf53f23)
(k 7 10 0x1aebd12b7f89f758836badc39cff2ac9f6b8e73fcaf65a2c7f9277987cbfc7fbac739f275b5d7a4ac7ba56690ea41a1c4dd4b3a93e27e46eb27685a3675b5d6ea70b732e7e4ad479691614ecb256b73483d926cb4d89b1169f23651addaeb5))
(br 56
(br 90
(k 6 10 0x2f516a732c65cac9f116969eebb0a71fecba38ff39d769b12b459ee6792b4b93ec317645a367ba167389725abb0419d49e8b3ddfed7)
(k 7 10 0x2cc73aecbd32c559ce1ae57b9d7a2ac3ddfee75da64558d773857b9cab35d7a1366bb9d763fc9739d968b0af3fcd78c8ff5d82bde66bb3d2e17a8b3dcbb19e5e9769b10679832bcd9e5dabc22d1b5e976d773a9c2be0e14e9d778eb27e75abdfe23ef93fdae828ff1fef3257230ffa3a5633c65c7cff7988fbccff6bc652e5654724ea39ae15ef32ec6495c8d56c3))
(k 7 11 0x32ca748c5b8c3798c37f8b72ec65b0caf91a0c858a39af2d25a2c5174b7f88b4ae46b50bb4c8d726d6a2325aac54ee71ae17a8b7f8d73cc0ead75abfe5a3ac5da6caf9184596a9b0bb4ca0cef136579ae30a9dce2ec57acc4d8d7246af5d9665bccc598ef3fd361465d916ff6bad45667e2dcbda592d5d8bb758bb4d8f31764b696ff236e76b8bd33c39d768157a9e3265)))))
(br 52
(br 104
(br 107
(k 5 8 0x12f3ccff10b46e0e61a84769fe3ce5a970ba12d351165d6190742d6eab10625d5625d9eb5)
(k 7 13 0x1fe972ac33dfeb52dc8399e7f9564b8b729cef2aecf91b0c508ff4dc53c8d054b90548d56af1ee2bd4f839de1ef2375855c6548d6eaf3ac24683d5ca75792377b0c2bd962bd86ffa3a0c75875bbd86284ab42caac1451d865bc8d5f2b19e3bccf8985ab3c67962cb7f87b9ec8f9fe970ff828ff4bb3d86f30eb30e0e11ac35b847c8dee0ba41e0a23e46ab5786b23c91a341ac8f41c1453ad5febb))
(br 80
(br 97
(k 7 11 0x4bc7c4bbfc8c8a791abc48eaaef23e29c977f8f93ad237789748d5f390973de3e3ad5729d5e246af25e7ca46f712353badde2bcf7233477fa0c7c91f3fd2ef30a493c8cbfd2ed71ee41d6e44dae41ca7978f341422af393a0f190a7a38a79ca5723578eb51c758eb4552b57d342be469c9e70d22679a8e978b729caf91d55df95)
(k 6 10 0xf329c6b8f344ceb3fc799fea7956d745875b5c75bfd4ebd1d620dae3ad2b35dda3fcd713b3fe6e91bad4eb71ce4b85193d459eecb2ddfe41ca720eb725daeb5))
(br 74
(k 7 11 0x1fe3fcce79a5cab07fa0caf4594ecb1fe6ba3239c3fceb9cc65da53adc4dd5e7584594f197f847bfcaf918b70ed8cbfd062bcd75583b4a749e3283abc83a3eff35dcebb15e6b9ee29f1f3fc7fa0c86bcc8fa9e678f37fb5d2e51d2b2ec8310695c364647ccf3fe0a14e33e964acbb91a3457aac3adde5b8ff57a0c24ef3679fe3fc83159769fef38fa5e32c3)
(br 134
(k 7 11 0x26c579fe8335d7a65a2c739231fee75ea643fd232dd0632d2e28e95bfcd773a9c0af979ff194187f9d52e1ae5d48d56c30f72dd062b28b25ca33dd4e19e4b9c58632c163473ce4649a9c455de7bb0ca389779bfd362dc9726c4b88b67a9daeb5)
(k 7 10 0x4cabca70b5538972d4af79b3c7394e3fd6acb15e73876a0cb57faec3cd2e47d06c31065594e39cab5d87694e4adfe976188b41c9733d6ad70ab3cccf578cf6b8af15ebb4c85bbacff19639d7667abc7392ed7538ef0cb8fbfc7989b22c977fb5d6a65)))))
(br 32
(br 104
(k 6 10 0x16e57877a0f550f746c3586831fe1d6ff4196a20eff828ff2dcaf91875abd56bb0cf8ca262cdfe2cccf23e9761bcc7589fbfd2e5a82e8ca7712e579c45a9e556d7)
(br 98
(k 5 7 0xe71ee12ac357843bfcaf73aec4c98620f4112e954ddce2144a9dc41d0da09c444d377b9e556d7)
(br 134
(k 6 8 0x6bb9c6baf420dfe918af558ff35c59abdcebb1666597613249c55362cccf455aeb51564b89b24c975a91a23657a0c5d95eab11f3fde60bb2d6ba5d2ac3)
(k 7 10 0x39daeb732c41dcebb1e66b8cf35d5682b0c759552dccb3b55e23f5561867a6c25d6a59bfc5399e65abc778b5678ab57893b3d1f3fd2ec3798b739c20d2a328c33b65a234834ebfc419562352a0b37f9cea732abd7612ec32d45397623e7fa5d8612ecf5a93445447b3d6a2649322a8153995af19))))
(br 104
(k 7 11 0x832ac7799e9b0b320c41aee3220c59a6d6a2ccc526ebb8284d9d4f32dcb34bbfc8c92e33c8327cbb55bac2dd073ad0609f919fe711064f9947f91991a0a754b86793e419e44f9235d9c48f820e8f23868829c58a7555abc5b9d6116cf5a8bb33cb328249a3eeb0e23cabd5646cf33fd2ed7)
(k 7 12 0x16e659768f2cc5dbac9b2bc5ab5c23c83578ed15ef30971fe8b79a3d9e2bd661fe57a2d963fcab39d760cf45516bd1dabb6b9c44d9ae578cb2ecb225c57833e5f416baac174876bb9ce21aeb31cebd106919562cdcebb4c8479065926c2651e41b5d6b0d083428ab3a88309d5592eeb1563fd068713e4b9ce20d56d730897176eb0eb55a1c28f41559ce82abc1ee89a0f415588b12e8773b5ce2c5))))))))
(br 117
(br 130
(br 134
(br 123
(k 6 10 0xa72ec65a4c9f18a20d2b43d96ff2dc21c772bcff5082ca9ca1a54a1a861e2552e3fd06c30bd314b799862d1e1eab)
(br 131
(k 6 9 0x5ec3c9f0a75ec2c09f55cfeb24fd26c302ad2d4e25d86b72b220ec6284a9abcbd99bfca489518aab578a715eab5e8694c59747)
(br 127
(k 6 8 0x5eaeccb2bc314ee0f2c54392e9912e15f2b5bb0c3b90e4b887d1d968b1062eea243c5b97b3f2a8cb4595ea7)
(k 7 10 0xb7246a7034a9e4681d1c5ba8e12ec514ec309161adc578a75bd1e1629c5396f551965b94f4791bbc4f99e2bca1b3c1dea1b5926c34392332ccf2eec34b86793ecb2bc438cb4f8cb4b8cb57a6457850deaab6299e33c9f65a2e8e0a13d5862157b3f1068b0cf48d47429631b085618b167abd4f0f))))
(br 86
(br 77
(k 5 8 0x19e9d20e778797f8cb7b95e990c6439234f8cb7fa2c45cff9892ea7)
(br 165
(k 7 9 0x1313d481b3cef41c838ff5396f3f16e27c5cade4a2eccb4c8872dd86791961856e538a72dd8632ca710ec367a747f9315b8bb1fecb4c8ef25e7fcdcb76196b19683cc54323d4e1c4f50d6b916ea999e6d28253a764aaf)
(br 44
(k 6 8 0x3d4818c32ddea1fd96614547f96e33c9f13ab765861bdcef1864fc8dea7919613b175b845a7c67a1d86a1)
(k 7 12 0x48eaaa49eb170b93155e8b0832f49196ea1aa84f99ea120e9227cb77ab0c9b853bbc61bdc779ee838c39b9749b94e7bc8c838cb40e6eb7aa84399e579acb315e912e64a4bd4730c6194f230c52ed0e4f98630e46f7246b77a9073bc4fe4aff0b78182dc8f5557cdd2324a838c3779376796c5e8ff2bd8a83107246ef0ef4396f3761a8448d8620c61c8dee184a15bbd6ee43))))
(br 94
(k 7 11 0x1174f96e4d89f3dca89630f53bd41073faad221ad314f89f29d1741d060a741cc61629c55a446194e8a8ab30a7e86b90554c2b706918443976aacf488879fea7418650cb310ba30d5430dee8b94e5bbd53ea10ab3fd0e22cbb2865daac3b90e83579312459ec5)
(br 78
(k 7 11 0x53906af24d864ac4ba7d6f2512b5b90f6180e6a795adc48d9e1ac59778af878a725caf41b0eaaa110630c61997258784bb0cb7958c329c5b9ff190ab34c9576950873dcc3093779fecb0c261abd06878af5db1430dee5b89f1764fbdc4193eef1870f3d84b95e4fb2cbb12e77b0c2c986b795887a2e91aec91b0c50add4ef5)
(k 7 10 0x15e2bd2209523d5e9192830d5e9162848deebb0a791b0c2ae2e61b144baddea0af32c6459a8a30c5bc9522950f7186af988c340c93186af48b169a6d0a1dcd8665a4a32c53abd255c8b732c29d5ebb2329509fb0c9f8c8cb0a791926c315eb7aaa842bc2dd862333f53a84ea8aae69a8d)))))
(br 135
(br 118
(k 7 10 0x53a84ab0952852e27a43a854ec323e6b95e08741abca148b14678796284b94ec3315422323164b2f21a4fe3292a3d5eff08b2bd0e5599e27c4950e4fa7426eff3c8ad46956af5d83cb3c4b9fe25ca148abd8b0314e4195645cd73c86b91eab5789322e87246a3aad8a28e97a1ca3a563da5ca394743a9d86f5)
(br 122
(br 139
(k 7 9 0xbb14e2cc945389f5ddac12d3ecb1631b0c33167a58a04988c332cc518a65ba44b93e2c54f1b9ec8c658b932cf630c832354e53c5ed8e4a27e5e3dc53a74cb2e4c513e53af6d616765a7c970619735535d062f4c32e4b346a9e3735)
(k 6 9 0x6557af40ad579af355ec9411a234ee9f658af26a9f5ea641032b2f50e11a50d0ca198a50af5eec317a2f4c5558bd1ee6baec938ee4bb2d322649a8f64d53ebd538f725c5ea9d8723))
(br 116
(k 7 11 0xbd0c52e55e5e996f709934525579254fc0c6589eae607171726b86bc94d157c2c5ec8c2e54210ed12e421d3abb81841aeca329d7a17a4ca9a2748d92cbc5d8d162a3d5e22e8f116cf099a3a2e9f29c33d4d4088b29d1a0c68d4cabd96ff)
(k 7 10 0x3449f30ccf156679876b18a67850bdd0761a4c818c324e0e24d963bca714e7b12661b2c77c1eb230ca72068b3dc50abc3bd3e49b2d234715e2bd8627cc324e4ba65972318630cc550833da2565327922e0614ea35e868a1c5da655e2bc8b3442bcef470f245c9ca6858a64aca9a7f9fa8ef717a154af6793250a9d96ff))))
(br 140
(br 118
(k 6 11 0x16e9f15ebb1765b94262b5c5b841cbdaf0b15e14ec32dc6183cd256ea123e979584b94ec34193e1066913741abd76ff16e47d236b8d72ee2ef5)
(br 134
(k 6 9 0x8335c6b9df231860aa5793e9720e72196a715e4b94e29d96d116e14ea120d96c395895196d130ca720d76ff)
(br 122
(k 4 5 0x4f8a72dd771709f16ee90a15ba9e2e9d)
(k 7 11 0x61c7d0304b8bb32c46abd074d12e2ed073d9886894e832cb3d1061d49f4b8bb25d329da2bfc658b72e53e22ecb22f1f2bd7635c9f0b94f9ae970ff8b94e831062e53e45cb729caf5da369a1175b88bb2c7fa3ea1618ff1871f1169fc5d729f041a9dfe2348fcfc798baec559722e4a12eb5e7a33c50906c32dc9f08724cab6288b94ea15bb5c35c91c5cff418d755aed3af9))))
(br 145
(br 134
(k 6 9 0x33c15eab7ab5c4b8b757976142a725c53ade56ff19e5396e24ecb0ab9394ec32deaa2dc4595ecb0776194e29d6e29cb74aa84629865baae8eef)
(br 122
(k 6 9 0xc313faa97656adc5bb5c27ea3dee7aaaa9e9f28e46eaaef0749433f1969f8b83f93e47aadee0f6ab156c577830a34a1117479d250a9d6f13)
(k 7 11 0x284bd15650850a7d731515a4e62eff048abdae30cbb12657ab4d128495b15feed22e2e57611b53ae55e2bc5796ead1d2a75e8ff0bb479454f8b92b5df17658b9314315873b1722b4d71d58aaf09f2b62ecb4b845eaab917ae90f72be725db149e857b153a769175eb5d562bc959ae9d13e45daebd17a56c547b9ae89a167f89f2f4c332c35d2799adc6bb162f3d0d762bb542f9)))
(br 85
(k 7 12 0x1765d45d3516e2f55f033dc898d72de2ef517a3dcef418af3dcc32f48badd224bd1345daef91426285bc4dea81bb416f170b98f8b95ecd60e172af2dc27d7317818a1345da49d1f284c511f7bae42dcd757a3e938b777c4c5bc0d177c8839de913b61b41)
(k 7 9 0x17b0720f170a0c9d7227e514889d186bd186ada2bfc45dae45cff418b740c45bfc418ff62c5e7a3fc4eadc832bc7f95a6bb162af92262f4a71dec32de2ef50af5b98a2dc2bd6f137a8b7818c507956addfeed))))))
(br 123
(br 122
(br 145
(br 139
(k 6 9 0x26caaa1ebd09f43d8a27d0f5eaac4f9dea395746d4387b0c2b48d2849da0cf651cd655adc878a77f88d2ad3e27a992dc7b23489aad1ebb)
(k 7 11 0x4148298a09f3cc3c569457a5584ac14ab5da2c2b4d75e90f4144a9566bd7576990bd1768d0f6a18984d532bb2f61e2f4bb0f65dade0aa71553a4458f6a113e77aae264f49727a792345c91a50af45c9ae77aae1e1773152455d374fef62eeb59eddf550fe578bd4f82cab51a5090f4bd0e0ac3))
(br 75
(k 5 8 0x87b9c30c65a061f170e76592647c8f984588b1228c31730d6f051052761ae0b175b90556d86ff)
(br 152
(k 7 10 0x4dcab065a64a786b9c11a55b2c5095629d1ac39785dd6dfe30c4195646b2c106ffad88da1aee2f0f0ad658e724b4724a53bfd7620c932b6a9bfd8630c41c5d6e2ed0d18630e1a2ecc33153a32cc32dd5a8315a20ce75b8592b5968d2f95316e5dd1c4c8b75392f61c34db05)
(k 6 10 0x5b8ff61a0d371762d6c318aff9b8b716ec31175b8ff23eb7619b5070509abfd176591710647bfd7632c8b88ba0a8f29dfebb11a53b0cf70f1355398a415764156e45c748b786a9cdae7))))
(br 130
(br 127
(br 98
(k 5 8 0x1254ac4c54d958ad4db445e95e73aec988f6455314cb2c508bb32d061ed2ec3)
(k 7 13 0x254ad256d10cb1b50647d2f254344194e6597695ab731056c552325cd68f8a730d42574a14ad1f68a4a39c8789529dcf3f0d15b850bcd0f61a5e1a13f79b0c2b48d2f94d3cd2eb921e0b30f142f331b2c29ccb86832e1f573cd5a4ac61996f3a6b4432c69538a6a9d6abb98dec6197a4a9a20f64ba3d1f928a10f3a6b46622b73f27e9dab6970bb3d84db0d2e911e687cc61b51))
(br 97
(br 172
(k 7 11 0x2742e90750cef46846d0d7ab91e62349d9887792e9daaa842768da7cbb0c3550a7509970f46b442ac53c3cf621ea120cab83875174d115b2ea852f0d0b93be3e1ec4fad457a843da0e8d9b88d41c439ec8fa4e1e2371f11b8fa4cb74183beaa989fe46ad03fc7d5626ea12ac972e8af2f646c5)
(k 7 10 0x1f3370fe8aaac79a5c9b90d47d061a25ca452e9310d1231f41848c7d2eb70b9a4c8c878ad3489534446ab4aaa92a1488873e4975c90714337236830b928487b5c3c9749847d0d4187b50a444192eb95bd3ca9825da3639d8cb2ec9712fada76835b8a6d54428ee57aee4731))
(br 92
(k 7 11 0x1a32b4947c8ad8ac7c4695a7c868abe460d156abc1a35956c7d2f4309127cad4bbbc27d7ac50f91f24bcec50a9d0e1968d7390715e5554ef91ce97498f90ba971f21752eef55855906f9157070ba468cb1ac30c7d5a975bd3c4ac6124a753165a1d416ed13ad351a15e754548ad0d5b31)
(k 7 11 0xc5097b44c5419e645d2f56b2c91887419cebb1234a848c5479a9d5a628a7868ad1c4c50615b98a979285d2b42b56e9726e2b68695c8da249413a46a85e656b2c21d2556aec7395627d2339cab9993b27cab92b14534da1265ba0ccb8689f24cb756b4662af))))
(br 124
(br 145
(k 7 11 0x2ecc31569116a5b986498a72dcc3579555eab4539ae44caf3fd6e4c5552265793e7fcf586a10ff5b97a4f47fcb4bd61ba435d0a2268aaad5e35c4f53ec3508a15eb145e91741e5a22c3a5165da9c5793b50d3ea122e9da5c89a0e4f8fe77aae7ab9)
(br 155
(k 7 11 0x2767fae4749fec31e67f86bcbc9f196f317aff4583cd16b92f54e244ad3bcaca7c5693f13276b5a6b150ea5ebfd86a118a24abd24ab9498c51ae314a14fb0e6aab0776187fb0cbd5091313253bfc7f93ec35695d2b47fcb572b5)
(k 7 11 0xff24e9ab918a31525ac89527aa14882d63e930a79b52b8fadd72ab0d75c8ff6596e11665c1d8630cff5a8af22eb9117a79feb716e77a3615e4f9df4783b0c27d7216f3141d86495feb54184adfeb72765b8b78b91f26dfeb9131a39ae4c5e61e7318b9fec34b8c335d311730345d572d)))
(br 116
(br 92
(k 7 11 0xbd91a2f3d1e6918ff53d1345dcf4d1fe1971712eff8786d1fe9773dc44b8f39b8ff3cd178784f9fe234be4bcf52d12f4d9189ea9c65c5dce811ce878ff44e4629f0f1164d9e6ff4b8ab48c49bce0f41)
(br 72
(k 7 10 0x20e53626f30b789c5c26d2b4bbfc4565e7fcdc44de68b89695ebb25a869179e8f3a6b2dff0f09d9fe8b98b319691324c8aa26b707b5b9766598affa69270bb4096f3b27e4bbfe1ae715a234ab1867715693186a19e8ff0b73a98b13968bb11ac311361a4c5db9e9b23)
(k 7 11 0x73c4cc31ceff1866b90335c87d6dfe9715635c96b0de7072262ddfe2f5ae35cff61c8c559e67f90745cff968bb12d157074fa5ec30ab61889a7d6ad71aeff91823596ff0b591b5c558cb7988d25dfeaf87865976ff18a5da6c0daa75d841a1c68a7cab62abdcf31)))
(br 115
(k 7 11 0x5bc545d85dc54d1578712542dce265ad465b45232718a5b8b72729da8359276a0a462b1316e5d98a0d33b1b67e29ccb16a4594e81aec691762a8c540a462a1a2b74bbfc2d4bbaca8e5b9e632c53abc5d996459a25396a9b978bb44d3b19614eb71a25ab2cd297cadff31)
(br 135
(k 7 11 0x35c14e4a9436b32d26a3b0c0cbacd0d866bcbc51d964fe260a132e8f310ab21ca73d82eb2d2f5961bcc2bd8a2d68b619315646ba5ebd262af5d8a0a455925f1528f312f41de8e0f636a3e7ef31e64593261859469515ad3596ff)
(k 7 10 0xf32dd064ba444bcf341850bcd2ec31064bb5c4d99623d76276798a148d450635c9b142914bbfc619ae1ec61a5d2fac89d9e751097a84cb61bbd22ab09151cf36189b30cff35d6a1e6c33fc2d67679cc49795979c1d0635cc317661cc451d5961899d1daf0755841e8ec335c6b88fd6586f327679bfd2f2d)))))))
(br 129
(br 122
(br 124
(k 7 12 0xbb20a4ba04ed13e3b556938ab97abc0c2972eccb9688325c5dc944f8875dc5e32ff1fe45d19628933fc4fa857ad725e414c211e6592a61284972ac4b9566d08ca34bd11e6b9d28fcb4c2838b84fa844a9562bc579fe8350cb5dab7)
(k 7 10 0x45bfd1713e9d90f558ab768993b5fe8bb1429e9f8bb2c23dfe3fc27e5a184cb56da62e252a128eadcb5dab70b73fd174b92b12f3b2646b8bb7fc5e323bcb7132ff16f17829563b52f11656d3276bfc5d8ed55c5e1eb3))
(br 92
(br 124
(k 7 13 0xff4ecab0af82af49d9ff2d20a33c48abd1a234ad0a7b5d073fc6b9ff1f30cb52e09327d5ebd16e83a3f2d55c942dd064b9561fe8313e972aea217b058d8b713e8325c5592e53e3e6196c5c11340c5d3e142872ac55c9d5e2bc9697a8ba7dae29e6ba845b13e4b5ae9729eab6784697b19085cf5421ed6b4bcb5fe8b0cf5689f2965588fa7cad4bb3e5ab5)
(k 7 11 0x1de87d0cc5b48929d4c559873d3cff67cb47f96e2dcff4b8a7a5c5786b4bbfd9ead08b39d9ebd04bcb5ce2cd0b3fcab1fe97928b310f438ad2f53e55c1d0b25a4692eff45825dff3d107a0aac8ac3c25d079eb9c409fe598d783cb62e2ccd712f45c55cd60e9f12d55a5d6ae9))
(br 107
(k 7 11 0x33cf30f0b3689194b58a9709b27cf2458cf478835b8cf51ad4aca767f855a0867c2c48d051619f130cfac9fe5b9c56a11648d1d3b20c67c4da2e728e499fe10647b9d6e0d12dd66ff0b72f6822dd6a1feb32dda2e7a288b96a73add22e922e7f86d5b88bbfd8a15e932dc4c916ff27645a7d7a09f33cff92b152e16e9d2f45bcb43fc8ca6e419fe9f5e99e8b07fa6d7a4dd8a5bc5d42f9)
(br 127
(br 72
(k 7 11 0x25c4948fb460a3a5ceb732c628629ad2e1a2569ec8296a835b84fc3d965522a33c558785d97b2512f0d828c53a45dc35cf5105bc94c53b47396a4bba69a494959965dba5f2494f904aa5d8aed67cb4738f9658a143d9e8b21e3460a435ce7c865a859e1a276b148f10b41add2eaf)
(br 52
(k 7 10 0xcb19e950cb4cab45d9962ee2e5ac644b88f678bb59c942ccaf4ac41aee9a29aaf56b445082de5aad5a85b996831172d506bb8cbe443ce74a867c3d5a2b4a5a1ecf508b308b2bd670f12b59b9da2ed0d12d56e2dc9739cad43d6651c284953a95a9727aa3c3d9f0d)
(br 162
(k 7 12 0x8a9f28f16a928977489ead420d2eed508ed6894b4b50556adc628754b95a87b3c1a2b72b52e0954b9d5ce0f75b1ce4bcae1eb312e569153e59627ce75da6c14256c5c25cad50bb425d059590556b456e20ce710f56c54f95d90f2b42b51a3a5cebb0a17690f4151a43d5ad159a1c0cb46a54ad12ee94c89ba0d0f16e9792856d342b50e39d32b314956c15a23146898b0f18ae716e67a85daaf)
(br 172
(k 7 11 0x11e5998a45c645e942b50bb2f4a6a6e8b2d63225c8fb3cb39289912d4bc958a17695a35a3051ce12f2b33d429289733c73acda219e0e67533d2f2d12d59b9d8aed16e39d765a85bad45db9d0f8a8d11065783ab4656b74b8d11a2b71a29710e57c3c5790f439cebb599390af3aa5c32e8e28ecb57c3d9f0d)
(k 6 11 0x39ccb0794b5da34486a8476ab56e970ad5b85352d41ba4a12b59662be439c976889720ad1a38971f33756892c2c4395f5b87acc628d12867225d5a18aed4361ecf)))))
(br 87
(br 118
(k 6 9 0x4fb1474adccf07ca7d8a3e49dcdd6e67a843a58a3a4c57ca2a2444ad059eab156514914b96644c4a90d50a2cab67c3c868e92458a284d18a83ab4474aed66226a12559ee7)
(k 7 11 0x10b29e17a254b35dd64914c89120d1368b9c4c85d1670d688d12dcb3778a116667a54ad29a56b468b0509349e1e1a2a0c1d5629a68a4a22c99a2c3e1643c830bd4c8ab282932dda34508d8aa45cee90b733e322ddd227d8a33cb7508b75584bd1c33e3231557072332745874a349712a74aad322345ba0c679275ba5c478cb2dd2a748bd62aae4af9))
(k 7 11 0x14f4bb15da1d48f1a30d59976e70b733dda1dab79b867bb61e1d2ed12a4bc35ce911561192d5f3071da465f3174f9de1d2bd1a276b15ce1f2ab1daef13e4b5153e63e4348abb5ce77a456e284e716a2dc24dcec576a459f13))))))
(br 93
(br 135
(br 122
(br 145
(k 7 9 0x8da7a7b171965ca7c4f8fe31495459320ee9576b9c4784eaadda255860be83274418fe479e532d709d369321ec991b51a46c7b41a9c4688f17d7a17a5f5592712ae7156d74c88d539860954688f254f29908f1dcf2f324e3b8776baaddaaf)
(k 7 10 0xc320a9f39c27c8f799cf35186538834e86bb0c993cbfc418a723d1a254831dc9f1e68f3cbb429f538b93e1fe854d54e45ca39fe9aa9ced739ec538be287051e6a714ee72be8e11b1b3cc2f48d53b9e6a29c1ed4e8d0be2b69d3da0dff3124a76843d1d4e10ea78b8af2c279a9c45843abd32797f84590eaf2e44590e95a9679a9dceb3))
(br 127
(br 87
(k 6 9 0xed1a28c98a98c548c98a27c997488f34832cc6834897210e8323418d06e924a6894f05989b4798b94952b21b5b43876a1c8691e21a6379a9d1a22ced29dceb3)
(k 7 12 0x4943d966a3c349e9963b5ce5ed1432da2692e41a51e11ebd6b8952e5cf3f0574788d4384c97dae0832fc3420e62e95e87b27ca765820e6248c3429c8398ba5ce8b10e6b841ba57a29d9614e4acbe43ba5ce9d0958c8e7748ed0698ca3d0d3a462a32748d2489726d9f839ed63da9b2b988769a443a0ab91ae5390f2b598749dae7091869d2a710647b5e472d))
(k 7 11 0xf24f85d55abc989ae5cb9c39d7207796aadaf2326215f315cc143a48789865a7ce75c986515252e4539733122614e8d24a6194e6d2ce630d1021330710eb3a3ba55ef312d8998629c91a54ad2cd5eed)))
(br 115
(k 5 11 0x13113f7984c65e9aba55e6bc1c62c14768264b54d9064116a714c44194e918687909a4ea1d8aff)
(k 7 16 0xab0b52ae0ef318a5c8e914eb95a91f8c84664eaf076a3c9155b5e46f915e5c891868b9175338f24e95e619a22bcd7458d7434bd3b49d1daafa58ed16e5393761d4c8bb18b90d25ca053110d5797ac39fa0e3247c9dc653748c53a6e91c9c4c491869a25cd2c23c838c8d72dd27a5a6f6324652c8686976c667629cb7659234dd7b3f5abfc41de614e8d262ad23256ae42bd5ad119630d5e5eb15ff05)))
(br 127
(k 7 11 0x1866799c5e99ea30b9498b918651a0d422e5ce0b995b3e5a7b03a97aa72cdd30b21a7490d67850a1a4899c3a4da7353843532134da734785f0b2569722fcb43689974cfc349731521a24d5a50b3d46cb19e34434a8c68ac4e9538c3058a9ccf869a5963a57232c97418e92b4bd39c2c61a74b2d328b)
(k 7 11 0x65ba4ed0cb27ca733de676c4c42c91a7ca6966e73aa2e126e7558ad1274d08d1ec8b93a5c499ce89a7de629a8d24b2d2b60ab909f22d9e4b90d1054997250a7dde13e67ab4a176b0c23c9125c8b559dad7)))))))))
(br 104
(br 126
(br 152
(br 130
(br 87
(k 7 10 0x5bc5462c7c8a89150974489060ba91aad8a0f73fd2343d8a83589b428869145151267f916b141a144d91f5591544c99953396af2343d06106abc8d1347d0faca163fc95c550f0cf4dc4d0b07755c7e7e75)
(br 123
(k 6 9 0x107636192f4ad6e1970f7fc544f9e66185091a4bb0d2632dfe52c973ecef32c4b89f4ad1ab95bc7c4ad6e5d8a727c42add722ed360eae512e419158723)
(br 135
(k 6 10 0x2b29f33c4b576870859689f25c55512ab8f80cf471a45d9ea3596b914e10e4bc7c4692ecbac89f29c1947572a5e46c317630cb350996ff)
(br 159
(k 6 9 0x3bd07256ff0ef41cb7b18ef95c541dd564f947126b930c45bfd4e6788528d6f1316e2dd4630c44ae52f1f)
(k 7 11 0xff257150ef9684dbbcff72c8c4f843ae4acbfcce19475225cb1f05bc4dde33c194855cade3ea324639547898a3a46671234f99e8b226e5838679865bc4c32d1723778b716e91a7d2b3cc4f9e667a4611a42ae56e6716ee58f8ab9428b0c3898b78fb95ff3322613e5bc4d23838b92de3e087ab88d65a2c4288d8fb95febb)))))
(br 145
(br 123
(k 6 11 0x27c839d52b43c234834fae49791e2e43bcdc8fcbd3ebb0539069112b46ae69ab71064b83bd06b729c97a7d1f25e9a142a72b6974eb0c4b942af)
(k 7 11 0xcf3fc57c3c4f96e6795eb9045c9d9e8f9fe1d4cf2ae1ecb0e58d8c32ae1eef21e2dc5bae433e362e4c387976ae8f8750eeab20d5f2f1de678cf758b71569f5d8cf29c9f13ee522c29d869d8789f1d417516ab13e2dcc61950f558b73aa0d5f130cb8796a394694b8971969f11ecf236a775872bfc55996ef33d361d443cc63fcb73aa0c368833aaad5eb1))
(br 127
(br 135
(k 6 8 0xadacc4393a7baec27c9729d8621d66a116218c589d485a1d061d459a1d42af15e11a9d22caf89867a2c57a0d62186a10f6b52be79a35eecb)
(k 7 13 0x75cbcf705157c4c9ba96217271cb1f588e522c459cabb899151af1307f35e268ad2c6ba2b377bad495a4e5d8a5962973ac65906bb4e897a26c32ccb12eca397759226d722620d62cb4593b13e6b997130ea4ed2e13e45b2d06b19f89bcbc2893e3ac4c42a1c14e7558a5c21676958518990e10e6d10e9d9a4aba7e7558a0d5f19))
(br 133
(k 7 11 0x2bcd71ae4395eb71ae35d6e2dd1357cdc9c93f5b9ae1ae5d32c8996339578d7146b708358abe5aab1132c54e5b82e96e9167853916cf1d6ab236b76bad435c21cceb793bec618875c8a365851c4490759439632d32d4e1865597496a1dae0ab2ecbcaca1c55ac55f0f)
(br 121
(k 6 8 0x35c2ccc3508b92c45cb5df71b18623ed755c4c2359e24e2eb0dde1665d17259a4daf1912d47ccbac84b57687196b90f6438a76792ec3a382854e27596c311f44ae66b0f)
(br 135
(k 5 7 0x16687172cf17253906c31ae2acb34389f21ca761a84214754f90e21d4223c834d556af)
(br 125
(k 6 9 0xbf272ae2deb62dd065cc6427d8627dae06d4891263149619ae755b8b71dc3bb5d9f1b1d63dcb78da6e16f1b16e43bdd731f)
(br 140
(k 7 11 0x11b6bcecaf0af55c7c2bc8b27c3ad865995e87508b311fafa96c346877a851f1628fabd565d0d7458d7518cf8d861bbc72b3c62972d77586d1d458a0d5e9311f51976186a10ee619728d1ae61a0e3610aa11623aa0d5eb7)
(k 7 11 0x44d1b27c932cc106d78dadc1aebb1aeeb2bc5b9ae2ecd73b8b75086d1755f41898af8faac3ac4ed265bbde2a172a71ee5c9d612c3a8ee5d6ba7c489720ba851ddaecf06b1dc836bade36236b733c4d8ab27cb733d220835b956776bd06263bc3dd26b90b926d3e3dd265bcde3eb5)))))))))
(br 140
(br 92
(br 118
(k 7 10 0x1466787749879b3d36791563bca3438ab21c79a76a34b9b424667aac8321e679fe57a5cd62dc43b3df633cb70e65b8f65650e970ce79aae3e9527619e9325f2d4ee964ec5993349d9f497981af4b4ba7f492464ee963ae5f550cf4fceb6bcf44dc83a1d3e3ad3f6bd663e8d)
(k 7 11 0xef116cf11633c9f35dd72f035cf34b4bbfc578af8989f3cc8c8399e8f85d0977799e93799fe6103dadccf8f8af35c46ceb8f88d6bb3c2e90a0ee35b5d0f46ace5e19e779acb347e460eb33ece6b0973ad3e5dc7cb311a3c99e1e52ed77fcf49792b4e6461b46b9a5ff15))
(br 52
(br 127
(k 7 11 0x1424bc9cbb1764bdae8b0cb959af3f106af10632e1e5d8976b8619766ba2c3ad064babf033d15e4b906959e625dae296835dd245d8cb30cb73c8832ed0f578a1087b3d867928650a2c8794241abc7609758a0b2b43e7f451e68786ba1ec32ed1a24c9b0b1539ae8b5a8629af3748d0622d3f13641abd0f186f335d2f59)
(br 145
(k 6 10 0x97799cacf11f12f3f5b88b778971164bb959ec3053cace57789767bac9793346c53bac5dc9d3f9e93f3ac5dc9c5da5713a691327f05a28a713747d2e29d5741d1ce511f55aeeb2af)
(br 151
(k 7 10 0x16e67c4c16f4d8a8b72ae0e21eab67abc9e841abd0f2ee0e11aed1ca932aa9ea925d0ef176ae1dcca43d4f5967b0c16e49d362a1868b156af2ee0e1e447916ab14e5ba34b567b5c0bac37795e2d59e2d5aeeb)
(k 7 12 0x2bc83b5c05da3483accb60e25487a3e95a1d2ec31ae5784394e8d0fb4aa5d86cf15e11b075d84192eaf0bad75b86bcfd1f11f4babcef618972bc4bb944692ed767cec6782eaac931cacf5788fa56ef41d87050c335d2e44cd7046d1c46cecba04ba56b289cb5330a72552f3b76b0d9ef3))))
(br 162
(br 127
(k 7 10 0x103256af1664ad5e23d970f0f2414873a889a0a851d49528a846b88f35d761af3d5984ac9d2314e4acad868d15e508af629ae4fceb9593f20aaf31646830f335d6652d05255864ac95b5d8a24c67c0c19cf367c7c3aacd6209a7920a6d162829d55e97)
(k 7 10 0xcf19eb71de2de3ec313724cb720d0a24cb7368932dceaaf04d1dccb51d9e24e9b12747d66d749bcc1cacf7584bc7c47e7e0d6cb1dd1f72b3c2851675bbd8620a58bbc41d2789a0b532260dab11d60b3f0755583a965062af473cd655f23))
(br 172
(br 32
(k 7 12 0x1770733c32dde67a6c5b865175565992e43d9e2ec41cc68391abc7790f3d90f598af08776c3c57aee0e0feab0ee8d3cc4c8ab4a90e14eed46c3d9e1cb233cd2ec320e1866795f2f15f23729072bd76eb02c4c32ce4e97799070838d68746a74af5d865b3d3f12eaf87bfc46906559d64ecab5989fa36619668d678bb26e53acc3c90e28d1acf09335bae5e126cf7990f40c974fdfed7)
(k 7 10 0xcf31432dde25d9e9b2769187993a7e2ed274fc3ca5d361768d20c93a5d0eff13e9da3e67872b3c728b165bbe460ee67bbe5e2edfeeb08b5a95625eeb33e2633c67adc46e5e7faccf2156bb33c9743b5c22c9b3a867d1d050ce5dc8ce24b8439650641c970aba7e9f919fecb10f35cee27cd74db3c6baccf2af))
(k 7 11 0x48cf333c5b99e2dd43130855b962162b741855c1d762ac7948c508b155cbe4e48ccf0835ba8626af1e62ee0e7799e2bd0f15e87a86261422855e2856e5116eb30f2cf1e69793b0c3bcaf498af33dda186558ae2adcaef33e46eb10e0c328a8481962a5a5c57861d2d2f2b1870f338b343c97798b71d6c310d4990e4e562af4188193a57a0d76ff)))))
(br 156
(br 92
(k 7 11 0x1666ba2a89885cfc97abc3ae5e859e46ba269fcb63eab0ff8a893296ff8f89f13ed713e49b3e26b50d733e168abec22c972bcf2145ee33caf85857aae272311f7987fcf513679374f927246cb24644e7f1f0cf25e4e48e26113356bcb4768ca3b4da2447f2eabd5640d1f06d288b33cabc9787db3e6a19f270bb5976cb50f0f)
(br 72
(k 7 11 0x55b5d132f3fc26eab3ee4f0b1d64b92d559f64bd6b1f0ab2d65e2d5ff150b79b84d9e7410db2d558d726eff25ab725acf5ac4c9393725a87a38c310e89454cf978cf35cc319eaf858d725ac32bdda2850313e67b2c67abdff0f035cbd5e186264cf2ad5e5b8789ec9c6794eeb09bc9d56af8584c994a143dee2bc49d1f57aac41ad430d4e4f96e57a862723)
(br 32
(k 7 12 0xff0b597897cddff150cf2de5e2d5ff13033cb3439572f5789fd1ced61842abc959ec877fc3c3ae5e2bcc37b83dbfcc3878ab3145b95ea189c8c979fe1d657c8cfb8a833e82ab1d657c8e263fc55b5c678cf4386d55abe1f45035e6eab3ee16196c3156af0f287878ab2d6263ec174ee3f85d3d8ca33ceb3caac3cad4978f8328f241abc57c3c1e63e62c4e4759)
(k 7 10 0x28215f2316efb3cc5416f2f1af41558c515ea191c4c7f876aaccf3fdae23e50a1c509e58633d2321c48d967957c3c26eab3ee162be1e0ab9eabc758ab57c2e463acd72bc7595e7716a9b1d64d84b9e55ecb25e7fa1eef8f8cb2bc831363bd0e194795783ba25aeab23e1ec9f2dd0d41883156896bad62759))))
(br 160
(br 72
(k 7 13 0x2244bcf741cd7318b53ed9e4ade71b0872acc333dda30d2733e4679c3c67936224c533de62848d2adda2845799e6b15e67b16471312b619fe33c33e7a62b0e361d4891122260ea114241d265799ec589c147b9ae32cd740dfe2dcaf13e439ae7f96e8941e5e1fe2ad5f2f21e2ad5f1391c346195e4985095f335b9da0ca2ea844f60aaf49dfe0eb33d26b512657aac2ea865e2bc57c3e4715)
(br 162
(k 7 10 0x1429185b99ec316e67b5df60cf3aabe0b1b0cb959ae29697a0aa132d8621c91ac52f0873a9630557c3c4152f83a6f151865b8cb2bc65b0e1e43c5b95e830875b9868d16e4d98657aacd608d1d50e57adc4595e1ec8787b0d4230c468ea8d986a11e6ab6b8af12657aac1e4756ba858b13)
(br 172
(br 32
(k 7 11 0x6185598707196cf93c3c0af55aec61c3c43caf55b5e0e758658ab57c3c25a7755b5d9f131265b84cbec4cc3d05618b3798799ae5a9c4650c326cf64c926791031ddae8d67c6c44d362ace52edd6264ab0ee4990f46b3d8621e9720c41cbb43cee195063caad5f23)
(k 6 10 0x15f2713e4399e57867cbe1a15eab6285d95eab2d5af131de678cf758f30f2cf6b89724c4bb3d5f1b09332dd6435134d8cf20c328ea3ca5c3a8b118b133890f3caad5f23))
(k 6 8 0x3fc4b5860f643cadff0f0cf579d6415871b0f619e878797627e7b33de6434a141c4c8392e5b99e4bd5e30e5b23))))
(br 138
(k 7 10 0x932dc3c94216ad7859ff3705b8b751b5e7635e16fb0cf2ecaf0af50b0d22055d8d3b48c7c4b9de1733b7bcad260b99dccc5c89ed7d3b48c7ca28fb2771f489732b5b830d0a57a7cbb13725d3e5dc7dff05)
(br 150
(br 137
(k 7 11 0x3bcd707b9ae932dd223bcb716e2ed571f35d721e6ef3dd34978d77988915ec523eb782cfc2de0a25ebb558e55092f42daf0705b9131f3160a4bc62c153e1db6716b1f729e60e6a713e6b0a335aadaecf)
(k 7 10 0xcf4bc6ba8e35c5db0e5f070cf2b2895c8cf2b2c561c1449cd730e9a2dcd75992730c9bb5c22daefb6789327c59912b713ecf19eaf25e5658ac3828b318acf03cb159ec318ad779c6c33c14ecf8dd65ae24c8733c539ae67ad4224b955bb42cc895bbee4f0b))
(k 7 9 0x6919eb909f33daf1b44c8fa261d65c89f33daeb58dcdc187076b85d9ca7bc1e3e3acf3186759aecf8dbec7fa5e678f713e72a8ecf8d8ff0eab72ac2e56e61cfc30d261e4619d56e4cdfe971262e56e394bb7facc578c32bc2eae53e28f3f11a4bc6c55abd221fe9772b3e3f05)))))))
(br 114
(br 130
(br 127
(k 7 11 0x244ba40d0f21f23accf48f8f716f33918284599764d9a6668fab62b491034bd5a27aa1adccf16e4da862e05f16e8381c3459875578b333e070f9584ba0e40d9e2b62a9111556ae5458fd040ff57afa6657844c5dc7cfe6522e8fbdc1a6668b8c32ee2687db51a12e6911f3fa341a666879844995e34cf434c555a21499a1e2eeaf5b13f4cd6e57a0c22e5b9fa6687a9c6197657c4e1b31)
(br 97
(k 7 11 0x57bbc4694f0f21e22636f71157b9157795e0ab48d259e33cef43e6244d1b0af89bbcf716632c10e8979cb6630fac97411a978f9de454488ff1b17225d2298c7dee9310f2b255d2f98bdd3e43c9ba2d9e262f7578cf122a2c7cf743d2f231767b83fcb4ad3c848d31a5ab47bc350647cbb46c1fe62f7468f72ae4b68a48c7d2eb7)
(k 7 12 0x45c8fa2ecf3bc65bdc1dc9b5d9071970f538ab778b125298ad59f131454a8b742891a3f514a498ac42dd06852627586891a625f41ccf2e88724c41898c552321832a0ca29c696515318fadd5aaf0859e825ccb23948499573115f232cc2cd239492344e921568998cb4ba29c870a09e5969f20e41cf347d2e9322a4568220c1edde0f73f8fa5e5247caf98add5ab9)))
(br 140
(br 118
(br 92
(k 5 7 0xaf35d5635d070b10e21d064b8d73c92b0713e47c3fc9d6e21c0ea9fa5a4daefb)
(k 7 11 0xa32bc27697a1e0eeb10e469562343889792a1e0ed7043956d77d89dbac4ed0e23d56d707525556af83aec2acfb1071b3f92e0d68325e8fbed463ee4e1562d299a1c959dc1cabc2d5e2bc9fa363f8a120cab99c1c28d4afb6badc47d9e59a1a1af1b0835b9ae9f9fc55abc2ceb30f3ae1624eb713f25c7fa490f41b5df6c3))
(br 134
(k 6 11 0xff3b2bc13475a0883acb5ceb0d733eb235c65b3c93add4a35e17031075997643d8645d2f035cbd463fcec3fc9cc35b92f25e7114a5d9861472f5ba0daefb14a33c43c3d86f3)
(br 78
(k 6 9 0x14b0b15e24cab758977d8eb35e0679acc35df61d657a1d2383aec5288f8cf25d970f7989f35df6c3)
(br 70
(k 7 12 0x1a461b6847d463fa4efb0e99dc0d6e1f681adc4a606cf59a94559665b8a30fe51adc91aedf62ec528a367adc1fe16b381b5c16625d4b0f79824695abc7c9fb5c5b9ae7f1064ac3df6c312f5163e9a9453a8d7059a9676499970740edaeb)
(br 150
(k 7 10 0x45461b3c3f9065aa9489a2e979d3070cf6b8d733c6badca58b8ab1ae67a4c4aadc6b8b73da96530309f5c82952f0f61897ced2713e45d298fa5eb925ec35b9174a52f6bbec33d3649ca344c67acd4a0956792e27c9752c3d86f3)
(k 7 9 0x52ced1315623c935abac679262ac6b99eb552867b5c5592e35d06a55b85b8a567ad4778a567aacbb031d65997621e9f619034bc4ac7d2724e55e5e25e3ec35b89f8429de5e14a47adcc32ed245d8a56192f5ba0daefb))))))
(br 134
(br 125
(br 65
(k 6 10 0x246948ab96a06d71febb10e4bdeec322e979ee25ea340cf71461c5ee7f9d8f7618bb2773346d036b8bb4cdfeb7)
(k 7 13 0xc313e3fb5c87284759fe16e5b42dae3dd8627d0f3fd0e7712f5b82864e99a1dfeb30875d8875b858c5cff58d3b051ced6e5b25a93a764c65e873b8ff3dd360c397adc5888797bfd6610e7faecc30ff10a875d89340d6e8f0a36b9766192f2c48725e4bdaea35b9dc49d6e2c52f21dfeb3ad97c244ca2956a3fc7faecb730c6188f24c7f5bb5e8271))
(br 135
(k 7 11 0x11748c2ce7aff1566796643a46798b5495ff591177b8b332c25c46a9d96c379821d66a10ea43942af7fcc448dd62ac81b3dae07f20c9765bdd862cc12e43cad254bd67030589c491a56929d52e41abdff410af55857967590e289996a56783db2c32e8e20ccb52b0dee44c89a3e564a565b0de729)
(br 145
(k 6 10 0x5042dd665ad774c1c44d3e2d49726d1367bcc2675b35ea205b3acbb4195f3f2db33a08adc9e62ff)
(k 7 13 0xaf9fa6645dd70715e75c0c6b8b7859e640c4f96ef794895a3f394c5fe09786b1de76cb1c5eea50a58bbac8f8b781b5c3dd2b4bd42266e92c52f077418e2f79d87bc963e33cb723c831063a8e29747d2581bfe82b51176b852b3cb708755abc939af0b16e157136785bad5af298191325d1714a24e9dca52e710f62dd2e877b8f719e98a947b99f1330de72d))))
(br 138
(br 125
(k 7 11 0x1ee3b546d71feb305d3b50e0eed7558eb4f89f1334e51f3ca1dfebb10e25dfe21dae27cff077a48a0d5d3b4b506d79e91b3add22b413a972690625d4b171ae4fc8deec31ae5c8f728d4a1fc4fb5c98bfc2152d50506a59e8a52453d2e8d72e43dcf64190e3dcfe91568a0bfc791176ba8ddab7)
(k 7 11 0x3ccf430dd6f7051cee0645d230a5618a55b89dadd5a7f28def2d24619f031db070879bbfd663dcff4b41ee69579ae2443dcddfead0d2a0bb56ea1123899d63bcaf7688985d74cb4a5a82ed8385d2745c86b529132ecb43be9689bb606ab2463bc618cb4bbdd4a25a25e82a59e8186ef96aacba294a0cc53a03cb0def3548d5a0a2af25ea10ad0d62ecf55e81d05fe04ba1cab1d4795cd05db0f))
(k 7 12 0x11347c8fa1e43c7799f1355c0c8f8b78b812a974fd068fb0e1efb21e1ae6595f0f7b855974931aeb78190347c25e073723e4992e4cd1b230b157c3dfe3fd131178185c95e6b9d74b83a5c939d6578af3acb92cc1e4919deaed70ebac86b19e759dcb3a5d060e22f2d16658a974181aac6ba3e2cccf818599d48312a3aaad5e1670394c3ddb25)))))
(br 130
(br 123
(br 152
(k 7 12 0x1233fc65a2e91a6c22f47106bb17665986f3368cb2dc34aec47d17b19e687b0d1a21d2545c618877fc3e1a234659065095e611946595e23e9348d861ed6a6919620d8654d5e6d56d442c69b5a92b32d4230ccb5c52b25665cbca9a5e50d4b87bfc2e45c90691b190eb756c54256cb4993b4f87320c7f2156e16e8d1750e47d1751c91bcd362dd471632b2470f5782eebf1f45c8fbcc91c3d872d)
(br 127
(k 5 8 0x1230aa3688fae6bb250d215a918fc5432e1e5464a4eca11770332e2e8fa2b41)
(br 97
(k 7 11 0x92d8cf323f1507f798af4889f245262448da2b632ed6f412c656883a2a9fd8d6e4dc7191ca421e875095e1e72d0a148c569223e41d1594ab483a5a13721e52ad8aa452622a2e652ad15e8f91f3ee924352d45652915bd3c25cf33f85d8791f0fe8fa1e5690f86ca6a23cc8389f8da464fd0748c978f89f79a4447d5a799fc91c3e5b59)
(k 7 10 0xb4adc499695bc1c4f6a296c8c2dd5a2eca4cacda15b2916f4948c540b58fa36ba16f2347e7a4ad1f8a8839744b91b47e0e8aa4c96a2ab7a093f11faea5b070b5aea5b2316f159488712e28f2d83a2a931079488bd1d2b969298aade9eb9))))
(br 129
(br 127
(k 7 9 0x12522e16ebb92848adc9795d049fa571911fa491f2568d22e33e268fab6822ec6712e41abc5b92b598b35da36334508fadd224961e23e4fe4b0d092acd0e8fa3577511762ec912e91f16e5da44a1a3eb91665b9768fd255b15)
(br 87
(k 6 8 0x870baab1de9333c2cc45b3e8e19f1315b45499152eb9c4892e39e2a0e948c562633c9f99e3a69a6d0e728265cde2a8fab68ab7)
(k 7 11 0x39c97a3e19dde3a4749fd1f1419fa5aef48adc5b8ab126c52dd22cf02367e8aa5aab7789ecfd2d11a96a1eb373849848aac932ecb42ce8e44d268d11323689a3f4123f4949ab59e2328d93f33cb39ea3407f17e7e6797522506572d19e23f3f1f64a5498fb3e8a8aab56eb9)))
(k 7 12 0xaf48c3ed861069157adc98848d254d3693d4bd1f32c41a46658d28fd246595f3156bfc46c8b5395627c3ce5a875d896aac57652f31121471f2ce520bb2d98b9cbb5c98627c869312eaad5e13d3da844592b59b9c4c51e5049bcc516cb0879888b5459622a59d053157aedff0f)))
(br 134
(br 123
(br 115
(k 7 10 0x27e629b256ff14d0ff3b4f9313a88b43812e768352abc5391b4a45292251ced0620c1b49141cac5694e4ed132bd071b139899391515a8751a6d32b7f9ee9a2763dd1c578835292948cace2b70ad9381d4fead2d6620fe932267b2d45364eb748853cac1232b3dd349cc545a91a2d69b317f90f23c3b86d47ad43d8ff2573b41add4acb)
(br 125
(k 6 9 0xee9f276c32dc20634ced6e45c75ced868313e13e3fced87630ee50861a34be21ec32dc5bc5c2dd4a55d0f4e6632f41a1c6b986206bb13b52adc32a7612e41cfc4fa1f0796b0e5271)
(br 135
(k 7 10 0x2ec10abb6bcbc2844d4e2cb75c5c21ca589bcc41c52cbd5e08b29652af65894c7caf06d58d06294e2cb4b843cb44b93525f5953b2d1a26b174bd291163d9d68750b0c30d4212e75c952b141aba87154bd5e23c4acf29915198a3492879a3caf30e8363256979c596ff)
(k 7 11 0x11541cba99b0c358f6b70cb5b8419b4911fcd761832d4ab707f3d9361b49165b0e2e30de6971e626c65a944a53ed7388d70cb5289f4d9af31159a684ad974d98bfc529aef314a498eb0833bb5d3e13b41a956f29a58932dc3d9e64f9269b2060da2de772f65a9447ca132e2eeb2622a9225b9761374b1235f22e544b795a0d96ff11f4bc52cecee7984dc7d037fb5e82b5))))
(br 117
(br 127
(k 7 11 0x4648322e8c95158d1a50b2c14183aec4653ecba58cf13e20f3b5d99f511766596739ac9e410b595983cc0d764ac3cc955e2b2b32edf6106af14387accac91f46906bb8ca1c8f857c3e622d45788365c3c4f85aa3c875d92b41c66a22070f2b6fb14a98c6672b114e56d03a08cb5464640d231765994e65c9d414943f8b321e073987849e1e2d4835dd4420d4a2ace632e9)
(k 7 12 0x6bc645582c52f29879ae35ced1af1905522caf94c3d9f0311724b1fa8a2a2c429682e95a8af22a9f0af76aec25c25e768f95eab3888baed06d78c82972555d04544a1a38ab58ca61f072a29c9422acc327e1e0bb4793eb113e87838ab27c9321dae25287a1c81ac59efb))
(br 129
(br 127
(k 7 11 0x16f390b725e562dcd733cf20eae91e44b99eb19ca2b4128212765966992565da1c58b3ea216c4c94a588f6b317611e978f67959a1e730f25616e4baa32ba08938449cc7b25c8395adc4ad2f2face72e70bb93825cda87d465610e551ae41a967319)
(br 107
(k 6 11 0xb7162cf42c95a5a10ea516a3cd648da0e7216f2d10651c643f8be898b741ce67616623d6b2b0b35296e318a52de76438499e59f2da0913162971474718a28d665ad6451ade52e7)
(k 7 10 0x11b97adc2dc5f4888da5ab741b9ccf19e8388315a7f245ceaf1564396e25ab73a465ce65e8589cadd0f768a5166af09b3c90e2ccb77497c439228c848addd27173c9c5592d5b99e3143fadc2456e52abc2bca59cb3dcf13)))
(k 7 10 0xab11997ba45abfc5b847adcab21dae21dfefb0a789833e5afb3cd4a12d91aac0e32f5599efb6b845acca108b5388b59b9c588a514ab147b2dfe2bd230439e4ab57bb41865592f43cb5aefb0a761bcc6b87943858c5c9f29d9610eb357bfd770f))))
(br 118
(br 129
(br 138
(k 6 10 0x97a170f12ecf25243e82504f23be2651aac7f896a1d2e3a55621c8795a3ad1475843ab6926950acc7d8ab5784394674a4439d5ead9d8e77f8ab1294893756a8626b712f1e50e21c797f9f62bd56bb)
(br 148
(k 7 12 0x33c47dde47d6e73a8c4b63e4b61e87055c7c92a3e838a197c3d0eaf05189557b9e373b1075c848aad5e11f4ba44ab39d9e12b1f284e712d8faac8f94a47d22fb5b8ab5d8cf2ec33e3e83aae1f2709712eab87825cab62c3d9e12e5592f43c3d5eeb19e7795e2be1e284c5738b72bc55b3c679570f2ee5b13)
(k 6 8 0x11f93a76b733c7490648c5c579de748489d31796833ceb9cc7d07a0aac7f8ff5987942c4b8f2ff57847d723ad072e55f41558172579ae82ab23e62a5d9f0f)))
(br 117
(br 140
(k 7 11 0x97a2e5cb3c20d8a5cb5c6bc2c4ecaf5d92f21cb16b8b14bd3f070af5dbfc618b30973cb0e964bc83a5f4b2c55f0f10fab94e29c36aac5c9e5ae0d647abc47a0c8f966977f89f10e59986ff0b643b3c1e69241972d77dce46197633cd727697c1c1ad762ccc397bfeda5286bc4c36a8c4b94915e4f9af413a9e57315)
(k 7 10 0x1aeab25eff113a0c1c2ac5590e790873fcf33957c3c14157c4d5630c8744d2f878a102aaacc310ecf8fc3c6190e27e5f077dca435c44e830755843cdc97b0d4215f4111fa09e4a0a861e30c24d9e5d8ff619e46b9498ba8df715))
(k 7 10 0x2bcd730cb90d72e4ee4a54109d3bced5eab069b4972ff16e30c5b956a36b8797fbec7fa528a8f203bc1d3f132e4c310e13543c1d8607791c1d56d7968c313e27c87619e44a4368d63bcb68e91aac48c3591f153cbfd5f0f)))
(br 138
(k 7 11 0xa526a2b66e8ca1eeb16a558b52ae6a2d5194b56ebb1764dc9d2b44b8c34f848b159f1775bec122ab579ae14557b9cd7498af1661073b57b9c27ae75ab5d4a083244e71cead57cec97c4c8593b73b5d6f03052a6ac39b8eb35c489d6932dc1ddaea55a8872961e30c27c9a4194a30d6efb43e2e4c49114aaf06d52b2c20d4a9781b506a524676b77383ad3ebb2dc5092ea6b0c5297661b5e46f7)
(br 140
(br 129
(k 7 12 0x52adc5996ed71d62cc5356aa56bc2c4d88343d4a0db4d1625bcb40e636a950627683455785f15f37216b76bb9c4b91a4fcb3176eb05dbac97a8d642d539598bb759547390e5799632d062d5aea59e9392ec1d68325c614e91a5ad6416ecb418b56ba969a32c97176eb1064b8cb33883579b41ec6ba647392e755997665a768aff)
(k 7 10 0x2941e74156499a28b332c6595ebb9ebfc1869f8b8a2a1c7745d9e15e49d35358393d09f106bba68388f2bb1970f9ed44578bb2bc3c906cb1666195e5d9ece4ac99621ea69f8af368579970f10e4fd06bb12f2b4ed15feeb))
(k 7 10 0x25c6595e8342c6595e85a3f372725dc8c5284688d53ad44eaec3c962af7fc3c4995e468cb5a81fcd7a6aba13ed796ad6261dc758b17fabc79841ac53d2748d7fb2e1ef70555b8b735c529af0f8586ba94529aeb78b89712f410d721d665784bad49d58c3dff03))))))))
(br 124
(br 80
(br 126
(br 97
(br 123
(k 5 8 0xb1cc48aa268dd040c249a1e1a435318dcb42dd294c63f052624e53b23)
(k 7 11 0x9ea0a9708548adcd722644c91a0a89ccc8c95582c6e0e9f1ae75846d272d1e4419225b9ae952765b93f98c152f1f10b47c93c6425e73239e8eb1d6b735c8c92a97a5a26ff079a1e964151320a9f113a391952e4e874583b96e43d2c2de470575bbc8f92386821b1f34a0cf38c89148c91bfc8ca470723232c35a0e6248c7e7a10653c640ee5b9d90749d5723898b716f1316f2316e91c1c556465bc7e0aaf))
(br 90
(k 6 9 0x19ce551cc429d9620d315b9a429c9f2de6229cb734bac1e6f73fd969b0499fef76587bc34195123de53315ba444a5267787b0f37ba4d2e3cc9a9e6931137f9ed4e1947b9753eb9)
(br 118
(k 7 11 0x25a4de3e89cf444cff3ac959d6d734c64465aec51ae1a44d2332f06bd566a35e331312d19d6e20c5599d5e4f9136bcf51a35d4f15f234a9234a447c0f642d4743d8e3f3db8cb45b92921d3e24c876bc64bab9)
(br 83
(k 7 11 0x3cc3abfc48dd6233617f90b44c28e8b89c65aebd23685846e0a9189872c9c4b65672a8cf77f90b6b86bd7c7bc143f9ff3710548c8dd6b724e4be364fd271ef151ef1b0af5866a5867a98c4e6e07f5b9944f9743d8655ba14f382879c4c429e7051e6f79191b10a79c14a327e579d68d9749785d4f9474bd6e9192f79cce32b9)
(br 69
(k 7 11 0xf722a4c62651cff4bc4c53f138cb5c05d98bcc9f5788a83cd3e57cc6273726e2054789c65aec50914f889bcdee778f7082c8e0e9f5784fabdfecb1e610eaf10e9f83879a049304fcdd5f237b844e0a8cbcc8cd1c4f89579c8dde4552d17b23465fe0c598c4c268cab0c552d465aeb9)
(k 6 9 0x2ac27cab6bb14cb0f6558ff438651753eb910621c694c5fe4649f7585b3acab6b89cc4c44e833d1378993748d058fcc5220ca7b09f3292a7f0d74aa1c7fa0d72b7))))))
(br 117
(br 138
(br 160
(k 7 11 0x12fb1a7c438ef4bd6e93ab42f67a8cb9421d6e6797ad711f868b730d3e56883729544dd136b8ff18a5bb5e33451199492f898bd7292f2dca33ddaeb924622d43978f78f91e206b75ed2789889bbd1f3de1a91)
(br 176
(k 7 11 0x14e57c8c53c5c77b0c3fd17868ef29d7b3911a2e861176b2134bd2345da288d5c8b745c91a2c45d6efb27a7bb0caa9f1ee1f7593c9170f2c348c21dfe5b87167becaa16a619db3748c5b99efb34ab47d91a1fefbac8cb26e7dadcbd2a8b72f572e504990e9d2b58a19efb14e4fc8d7a48cfb0693fcdd6e1eebd23572d7)
(k 7 12 0x69cbc4bced45da72b08316eaf74cdc7f96b539868b8b9699f691923246a7246c324e8fbeeb33d21a34d37a6ca418648ab5d24dca730c8fbec69a9eabc5e7a3ee1b3915a6b94d515d20d34d8c8d749d1f24e8f8d3978c308b48b3c9fb59749b9ee33e4e978c38fa4c29d7a6591f61bfc45cfb81ade7b71)))
(br 156
(br 134
(k 6 8 0xb723647d57412268d85bc4dde30c29e36877b9472de2f051de16e877b8b7939fe2de2ed30b78b9fe21d9efb)
(k 7 10 0x1964ccfb10b175b86795e6bb1444d4e7d8b9b4d338badc29c958ba3ec32ecf418737858cb8b9370cf2de6f1719e5bad6261ee67c6d130cb4dc5e0aad09348cb7aa90b107179e8c335ca72ddea1ae5b94f0b10e9192f9bc5c5ba9629cb733e6e91c4e6227cb726ef72264ccc59bb3c29e2629e468bbbe0abd))
(br 114
(k 7 11 0x45c5b92b13737679472de2f4123615acb0a36793e9184de7ea37faf4afa664f50ab78b87ba2e53b2c6b99e53af4126bd67ad6273119627e45eaa4168a615b829d17a2add3a14e8bae4539f68bade7a2aa9eadc4aae5db19)
(br 162
(k 7 12 0x22e8db3c7795f291177f99e44d5f31061a1c9729dde18b197f84ed05311ff19678cf30d233fd5f2b186232c323430ca7948619dc8729e62bd77917465fe831de0bacf8d8b53b453b3c2d57aef898308baef3fe324c51916e98cbc2ec142f5162e27116ef59f8bd69cf62e9f27a8592389897947170af1fe6e91c4e622e42eb142bc9d98ade32d7)
(k 7 12 0x226ed1334bd3f19133a08cf3de530d22e9185bccc99c5c44e5e20caaa466f1ba091f49c8b8ef9191b2bcf78fd061a46d270ad5bc5d13097cfe2e45c9fb4d4b4dcb789d8c8da2e48c85ade27550a38b93748e26d7988af15eb922e7b8ef2be8e831de27b473b59e0bacf578d32bc86cfcaac6d6e910f78689196ef78b87696e4353169cce26555318da7c51a5e858bd2dced89b5e535d)))))
(br 123
(br 90
(k 6 8 0x13117a3fe5a86a44479314f84c4fe933fd969b1264fae420d6e554799ff371970d4b91512986a2b6322a4551b96cdd3ec3)
(br 97
(k 7 12 0x2473d4a5351570d4c44f5318288786ce441d1fac9fe48d1f98cb4569059e85ba1e1a4349ba473d8a85bc5d154350708d9965d4b96f1f14e9b926277378aa7c538b794abc98a1a45eaaef286afa2e86bfe5a91)
(k 7 12 0x44d233fe7a2bcff86b147f9aebd07fc7e5ab920a9392d5c9fe1a73d89adc1e70d13743ab55e455ae2444fc4cff35d7a22aff65824c9f3fe273d4b42451a48cff5ec55728b156899fe21c4c66651a6d8a3fd961cb3d2829ec544d9965190e4f9572d5c89693d50442cb4d665bfc3f92d99906b907fb2c89aae3e915bc5c25665bfc915b8ff35d7a1295ec1448d173d11a5ec5442cb572a7)))
(br 105
(br 72
(k 7 12 0x27b0b45c4f62f03076abeaa7ac6c3bcaf27caaa7acfa3a46554f54f56e24e8dadddb1310b45d6e4f4b715e1856f1b226e5468679f65ac2c978cf9ec5c6796e3fc5ab3dcb130a344d9f1b5ecc4579fe172cf15e3a59f078d92733c98bfcaf858b927ab719e4fa6e2f2d0ff266ef5e8a72269f5a81f6a7938b57fce56f0d)
(br 90
(k 5 6 0x49b3c4c506b721a27e5e27e267311e226ff227174fa6c5399eb9)
(br 81
(k 6 7 0xbab908797adc93a2a2ae262e62eef1da39536cf076c65179687da2eb722a89a2ebd9c820d7a4f573171175ec4dcaff)
(br 153
(k 7 12 0x20ce55bbfc19e8b9da9f19ea3af4b78991727b1517a5bc4dfe870bd77844d0ebd7f9172f53e21c89a7c5eb959e9b0973a9474d4ff1cab7438ff2dd065391b13e5bc4ddaaf0a721e5a22a89b3d17959172bcff418872dc5bbfc96abdcab9)
(k 7 10 0x7f94e33cff7dc642f572578ed7fc547f93e32cb75392722a93adddb1316e17a21e7b617f97233c62a7d371707dae59e7795e33c8bbbcff2be721daef1365cb3c3bccf5ca9c76abcea3bc43bfcaf15e7fadd0625eb7136cf1f65997222a8bbed6eff19e76abdca5b)))))
(br 114
(br 92
(k 7 11 0x8cc0d2727e93a9c2dd153fc5c53956204ff438ff48d3e1567f21d6f330ea20e7fa2c5b93efba5851bee3e10f0745c27d1643ccc2ddf65396c458b78b8954bc5bba5f6539fcb526cb408b8bb2d3e25a99a2cab6b88321c7f0a38fc5c4184d43946fb5b85b1ff331fc651e67553af444d4e23f411472d0838a36bd665a2bca39ec64ea2374b1fea7a4f1f16e2acb757c652aed)
(k 7 11 0x262b708b8bd93a2ced67a6c5388b9229f29d9622e53af4b567c4c4ce6e5a82d547370fb43a9d7a07f7dc5447e5ae9246539da56d2b8b93310e48a5ca37dcf47d8fb28e2f315bbfc4de2a3b4a78c845ca739c9c8b9f70308d8b91976a8d6e22e7d87353c9c8ba2644dfe24e4e8b0b726e2e1d32d4651627df7035eb5c2351616d4e465da16c4a9acab23e8cbb56e2468d11ab712383a2c67a9d96af))
(br 90
(k 5 7 0x7f5b99f1304b97489bb59eb909f7695a2b62a2f63228c51c648c8cb8fba65aff)
(br 118
(k 6 9 0x9f4ac2dccf7dca415b135b83aa7d2b5cc540e948c9c74bfc5192af55b84392a3fcbab705d48abc0ba918f91faab3c3a4ea23e912ea7d732d)
(br 125
(k 6 8 0x47e7a0ba46a7d72224a2a7c2b49d8fce5eab7046d0ebda28874ec4b90f4f96b3c314bd4f89f5b85cc645cc559ed7)
(k 7 11 0x67c151f13e256af5b99e33c4eaddaf1922667855add5e7f8ff4edaf151ae4f4f57f8cf19e5bb5e3235c959aeff8fcb41722f6269f83889a7d0b6b82e4bd9bc545cc65fe27a83d14ff29e4fae49135d9e8b26e4f60a0ff33e8e2f53d4f851d1daf1916f05a289ebfc5bb5e2a09b5eb5c6b99e5ad474fae428d7227d96ff0f58fade5b17)))))))))
(br 152
(br 105
(br 114
(k 7 10 0x12f2470509296abd67c4c2257a5c96aff172479fe6783897333578b72bd96136711225790eb919e51cff43a257a0ff5c8cf3fd1287246e996c1c5389f29d765b89f0eb74add960cf4d9c4678eb244874fa257a29c28d2f42adc43bfd7317)
(br 150
(k 7 12 0xbb2cccb19eb91765ca2c244873fd6e678cf5cbec7a8cf57845e7e912ed72a709144ad43dc48c1d1e4f81c54748d762e523075781ae46ab27dde2bc42d22b96787dc65ff4b16a3dc8710f17272ff4187da2ebd2d53e27c20f334396aff5d8f72470746c4993e7f9570d13e55c5d229b)
(br 156
(k 6 8 0x2168b917629eb3d2748291716b131de67a2f05448cf2bd8abd1172ecbd14eb73285b8cb62bde0a15697a765ea256b0d)
(br 162
(k 6 9 0xbd2d45e96b1345c858bd8bcac16abd3d56e2dc877f90716e91c4d5ebb22e7f87fc645bc4c5e87165c5d3eeb22e5b93e3148d09f33d12bd1d222e5d2f57244a46aa14a97c5e571b)
(k 7 11 0x1ee4fd1c57a367baec8d90b939ee2e62f2b22e13d42997177ba375505c97a5ac9e1629a2aab99ea140e2859eb2cbd8ba3649d1722e7bcae1a910b7898b78da2e16f1345c5e96a42d1345d6f2722e8dd55221de97c4c5e9971710d5a98af710e7a917b8c6d3e17a7aadcff2bc4f95e979179996b1b1574291345d961dccb5abdd775d)))))
(br 123
(br 90
(k 7 10 0x13b5d8bb4dd2d2d196aea9a22ec326e5ae90cb5b8bb32dfe24d361fcef618aab0c750971fd872d1221571365bf48a46c3fc4cff2ba3fe5ac39ba2426e49a7ce5ae88124cffa6855d2c8515694cec61a26cb07f499861fd56244814fc7dfa0c34091f41d262edff4d23e8dcde5ab925a13ec3186b78f882adc4156e44d1b3fb0d263fc49a5c2452f49913619fe7f1860ff4b48add96ad)
(br 85
(k 7 11 0x544fd1fac324cb716e2bd8a5c9393f44ed5d87230c532d32618f33944996f2d92838aec6bb14b909f6bb0e47070fd5c95d6298611a75d7461bf6460b9468daaf32c930af62bf683130cb24e262bc79a56cb7e8b7828b730e5b0d0bb32cb9968892ecae93ac513e3fae646214489731f17248b2d6f17)
(k 7 11 0x79a9cb72ec6b8d76296e20f3d2758615e8fb0dfa35c9b46d172368badc2bd1f5b9e62de2ecb1963ccda434fe29c9b28e79b2c35c9a65ae6662e5fac396a5c2bd9618cbb3f5721fab915eb722e9189b8fb0c948b7478c37eb2d2e14e51cb455d4efd1fa438fd79b1443aec0fd40abde6498818bb2c3f59657adc3f63e47d2645d1f5b8ab9fa7f91b0d0705)))
(br 117
(br 130
(k 7 12 0xcb2f51256ad415ab716eaf8592527ea71cab589b3c61843aac9f172b75e8830aa61a7d962acb730dea23447aac8357891a7c38a0c32913390b92de2655646fd4288315e20d7b130a732d064893f234dbbc48d7a15b51102e56587116ef513d3290d44ce45e9399eb950b17)
(br 90
(k 7 11 0x8f27c4489f5c95acf15ab707faec831d61a2ec8d43446d963fc72b3e3efd4487f93e6d1fe8fbf5723fd172363491765b3d5aa30ee45d3e23c9f126ef538932b49f22e8f26e479564f89ba25ca770e58cabe9ba9d9e23c5da2465ab56f13030cbaa6a7e2e2173f1174669a5ed44e57f88bb2c5ea256ee9)
(br 125
(k 6 10 0x27a3fe8a2ddcb191ea29d7a22432a9d6e33c9f19e81072a34855eade5e21c7a97c729c45e93f7aa9c7f9865ea0e7a27e2b5ca8db0cb713ea88a72ddcabd74c5c33c2f6a2ff438bd14e8dadd470d)
(br 85
(k 6 10 0x434419234896e24ae96bc2c35ce52156f17091c7dae33c498878fb5d8a13ecf0a33b93ed75c8ef14149a46d75e937097cd5063b95d388c547b5d5e4fcaf2ec4e88f1de7e57b5d6f13)
(k 7 10 0x45c6b9fe3962ee9116978e52be262dcd716ee574a3414eb714eb94f853adc53916b96b913264a2c5c93a2e7fa9d7645c4594efd7282758647d17658a35ca7c62972d723e8bb952e3fca725e5191f24dfad70fd6bb147fa2ecb12f6b8818b91729dfebb0ef438ff74b0d0719)))))
(br 114
(br 90
(k 6 9 0x10544e0e17b137f91f2f489bfcc367a243fdfab904d9ff1751830d131f828a726ea5b3e26ad0417f8cb48891309070bb5ebfd121270725a5ebfceae9)
(br 125
(k 7 12 0x9347cd71fe35cff418a727c55ba4a39fe8783cb482896ba43fc664e8db0c9e90528cd70a5799564f90f0722eff9682350eff11a9f8faec4650545eae1c43fba4b918643922998fe82ab63e2e47fd2c5693d439d2829471f96adc2ed0629cd725eb7043aee0eff2d91b488a735c5dadc4f90e48d76ff9989fbfd46bd)
(br 130
(k 6 9 0x1871313f5383893d5cabe6609f5c8ad57cce4619f3389c1c578b95b843ab456adc9693f7ea5d871f04da24ad2e57630c5caecb79f8a705daf6469f33c5cade6717)
(k 7 12 0xb730c197176196f3310e35d869d0bb28cb78bcb415e6bcce464996ebd16e1acd7458b753843c7d86fd0bb8988baddd21aebb2dcaf0ca8b08735d7635d6f1717a226bb6b95ea78ca3407fa2d0f2d2dccb8381367f9689165ba45ca8e2e29c32dd22e54717186fd8ca5c4945d9255ca1c91ba60e224b9495331aec3898b922674c8c5cade2eab))))
(br 90
(k 6 9 0x4dc647fa8d1322633e3620b07122cf94ae46796e5d8b78d88dbbc5bc7c8fa32ff5189b8285dc1cef13f3bd267fa9c528670c71b48adc0b73fcfd1b48b3e2689)
(br 130
(k 7 11 0x2be56ef0834d9860b999a7c83578af2dd770742c2e445d54bb8383cd7261ccdde14e99ae499b155f230cb6796e4fd4613b075d89f156bb186ef45853ae4c557c4c2dc33a5d724c862abc6293f5ca5d871f)
(br 85
(k 6 8 0x47d2f2bc5d98a9917657b0c8f8b94598687035d4b338fa16a31ae6796e1aec54c879c9c6baec62abd8604f6baf462abd1713)
(k 7 12 0x53aecaf1762ecd7599961165db5caf53c646b851976d753a2413e5b9ae4644c8748d4eb9176579722f45ca9cb7116c316e7faec53986af1965b8b75d95e23ebb2bd866b1865b92f47cff5d8c357a1c3cdae5b85e9973f7fa8e328313322caf172d78ca5a19ec324c1731b61c7c5cabc5c84dc1cd72e5872d4391f3fc2de3e65cfc679e71b17253cb54697))))))))
(br 72
(br 160
(br 92
(br 143
(k 6 13 0x1ee3dc174e22d91b43c0c4f606ed1eec396a5c1745baf4c23dd87050a375896984ed8189686b5e984c37baac75893cb60617ab772bec4f99e8996d82830cff65cb5eeb5)
(k 7 14 0x1caa2cde0b1b11a659033dc67b4d7b171de57a067b8cf3bda7131962f8a6539053dd6a3ad03558ff3bccf6987bc6c72a067bc5d1508b9fc9f206cf8da2b0523d0c49cf74f62a1ef2589881cf43f88d2f53ef71562ada6ef1a6ff0972ae06cf22a89abc861daab34c77ad5360bd4fbdde66b1d67b89e9d7154b91345c3dd7b1555b5c2dcff729a645469c1d262dc83a7c49696cf818d72dc24cb769b3d7afb))
(br 68
(k 7 13 0xc34b87f96cb76984988f3ee062268f658f78fadc25cab7bb0cda40c89b4cc376847d2665bac678972d4fb5bc0d5a19e16b135bc0ceb06d55bdc8989f33d36d35ec945b92e6996a3fc6b8d37faecc32d8899ae7fa3eb730d262d477b4d7b0d)
(br 56
(k 7 11 0xcb5b986972067eaac96b4c32d2e3ac67c0df6ad1864b5035d81fe875d96efb4188f206fb47c759eec34b87b8b781cb4ed1d67baf55652c818af3fe5abb12d39536bd69c945b8c37586196e5ebadf62bceb3dc75adc7bb2d2e20e6bbf444daeeb0cb5296e32d26f7558cb2f4bb0bb7fcb5a70d)
(k 7 11 0x6b9dcb70777b906c30ef3fdfa7583b9063fad4ab7bb2c7d83da3cff699561db251cb1f5b87f8978fb947d9dd8610d61a5c86b4c47c43c34daab57881aacd3113478f73963f3d15669c35969517a2dd965788fb0cbd20aaf32dca1f65ac345e91b57c145d91f44d2635cb75e8a72d4976595f157583ad6f051ae35ceb5b8eb67bec44d6e1264b9ad1367ad606ad))))
(br 168
(br 134
(k 7 10 0x2d474c8c938b745c876b88ba14bd7fbec254e99188f1ea5ec5c5e8435bb5c5ebfdf62dd230bd9cc5e0aeb0710e2cb6188b45cc35587122eeb11238b0e0a1fecb2b4e90cba5d356af70b71969f75a0e2d432e2eeb7b8b5778a71122154eb70ed2d4fb5ba3caf3be4e0fb5b8955d96b270bb4acb5fed3)
(br 116
(k 7 11 0x45c8fcf4296b714e5a986f734e0e16b073fc2ad86f716e5585590e93addf7038f8d31da65c0c2d4d34faee361ff3349c3fd9635d273fc7f9af1f5bc0c6196e3fd96f734e2f2d0ed32c93adc29cba32b0e5a558c32eccf1278faddf623ec323eb7828459da7d94e9fae43ae6e91b2d1a23eb72768f9969192b968ad9bbdd6b15)
(br 122
(k 6 10 0x5bbb465c5c11f5bcb62eab05190f2f25e9ec5c0da8796a7b1f5bbec12d4f63efb5bc147d91782bac2be4e7f810a4fcbdf6b73be36d3)
(br 92
(k 7 12 0x1438bb4d233ec759ee858ed23efb81d54729ee3fcaf40cd38592f4f41acd79e9f7031fe2de5e1fe6b9eb4c1ae7af78b883d0c45da67bd549790367bee362ac81bec2adeec32d63f2d05a8d66bd2e563dc2d55a7691a6b35e6e1eeb58f88fa8df611653a367b15)
(k 6 9 0x3ee468bbac35cc37ba072918645d033ddaf2d1177ba0642d17698c38287b92f2316e2dcc3728cf47dd62dccf81bec91a3e22e8fb94f7619172772375c155b3d)))))
(br 184
(br 105
(k 7 11 0x3fd6f2d14e44ddaaf2268bb2c1ddf625a7dadce22dcb532d1217a710cf5ea25372521644dde2f5137f9131da3b6268f08f93a36fb5bbd48b93d2f6520da1ecba9b929179684f52d8bbbcaf24a42d1796b3c45e5aff3581365baf59f291fe22e9b67cb5f6b905797457bb476a6e4ae9)
(br 130
(k 7 11 0x8f9d6ef0a1c6c41c7d86f716acf1de3dd762e4835799f470eb5d95e1c48915ee9618cf1871f214bd08fa5d9f0324aaf5c9743ae4a7d96a15e3f54f130cf94c6c7bc945ac7d723bd073dc7e8ad236b97bc7d869308bcf418637295c925515121ee81ae48da4aeb3d68622f3d4949f896c5e06f5478b93ac1b62e75bd5f62bce527a8bc0c57c55d2394fd1ca2e5fac313d7ec4c7dbd63eb7)
(br 125
(k 7 10 0x27f251eb3d1d33946c47c83af64a13d38adc41b0c8ba0e8fae65ae50aad15721458daddea9e8bb22e9f35c5cb3c2b5ca8dade4a2dc8916e2ddaead01b5128fa1d6ef51ae4bd1f5b88767ae65b031fe8fa7a176619263ad9e2edfe5bcf55a33c8faddd315)
(k 7 12 0x9e8eda59250ad2567aff3d63eb71121ff07196729ef1f4ab0c42ced45cd66b8acc0cf74cd17046c2e7a175ca2b2a5a1ca381bb47bb0e3eb924a3a6722dc5c9d2af819ee4f476c95ca0cb46ba62a30d0b45c79a3e6b9ca1ae0623f2735cc37bc94f51da1871f83881bb6163de2eb996aac1765399e5bc548913f11f3b4de2af7569252868f8cf35cb441d1f9291747cff96bdd720b79bc55d2b5))))
(br 148
(k 7 9 0x2267ba06ad056c4cf75aa247592d7b9a620aeb20af734c8216ed31eeb544c342bcd71da4b5457dade0610d5392f7dadc5ebbda6f526e3ccd78391b40df64b4fb414829eeb58f85ab9489a0aeb0d33ee8b033de4a15e5bc0c77b4deab9)
(br 156
(k 7 10 0x5aab4f51846995a868ab34deaed0cb3d56e61886bad033dd5640df60babd3d43fd761947fcb56f0d69886c4d6a891567d8cf2de0a4348b5a8ab32c9292d8b91f7d88fcb5dab71fe24f2d5bad60632c96b0cab7b88da2f2d15e5bc345b99e8bbb5a6e9)
(br 150
(k 7 12 0x30cf58ba5446d074a869a6e5e8289b7bae43fe067b8cf699766196a2548d24ed33ccc220e2de2eb934ddae907b8ed3ecb581c7d7240c41ab43dcd633df640dae1acfb4d86b91b038fae42ae0e7b90742da62dccf26d1f81a264a30cf712ad30f7309041765bc9cff69a261a16f07087868c32ae0ef70613eced24eb58fc0c49e1a2e4af83b4dd359)
(k 6 10 0x2e516578fb8d9122e4891569b69846c6c5a91b03a28b515a8d72886d2cad254658da468b53a9dae90da30891aac7bad44697ad33a8fb76ae6d325)))))))
(br 160
(br 92
(br 64
(br 105
(k 5 7 0x4551a831969da072b15ebb22e7f9172eb942d96a5190745dd228e7b2d)
(k 7 11 0x35c8a8cf19e8b82c0c91bdc5d889c55ae45e4652e0aeb0d72bdd67b91f35d0315e6bbac28daee58c856b9457c0cf73ae0a83041a4c5b96dca4550547dd641c4fb5c46a5ab720a43b3e06fb19e1b4ed4188bba4fb4f9ae3b47d9d28fa7cd775895cb5ee0fe51c7c8c87f969341fe5a5d146ed72a5c2cc9332c4b94d4fc7dd63fd1f72835b3e06494a18bb8fcb5eeb5))
(br 56
(br 105
(k 5 8 0x49af4439272d10745cff96a0c9e845af68a45e5b2b0af3fd0ebb14e24c875b89357897cb5fee5)
(k 7 12 0x75c1496ba435caf21ce90af47d6f057289f1d27dadc82abc24cb75eb5e061971729caf17ad7759ee831ae33c45abcbb26a459da9f8189f0af22e26d77586d22a1fe465b926bd2566bcb5eeab25a4fd1f3fcb622ee913f2ec14fe3a505758a5125769fe35cba33d2d568d752a1c2e91733cb756c141b45d0ab8fa2e4d9689f76ba6064545d1b427cda23ee53f87f6bcb5ee97))
(br 48
(br 105
(k 6 10 0x8ca2e728eb3d08715eb7419b420e87599f6749079a88b2245b99e7f9dc8316eb30cf92a1e972d12644906bd)
(k 7 12 0x24dca27cb781cb44f91649af43ed1f3a8e51aeeb40caf7684fbad032bcf73685bc0c6bbad7a8313e6b88fcb41b4ff5ba0c10f4b08796ba4da9f08796b5e0623e6bcb5ee23ec30658bb1f3fadc8f95e8772a5c35c4392d2bd2b0745dca1cab70ea36abccf06d9a91f76a7e0622c931b45ea25d61d26b8878fcb4498f335d12bd22a47e5a6d7baac748f74b92d3b51220672bb526b5))
(br 70
(k 7 12 0x47c8fbfc8fb5c48e0e8b8fb8da2622f2d958af5db4c9a91335d6e27c21e6acf35ca28feb77d85799e4fd1421e0e6b8d767cd496a2aff45815a33a1d9efb19e8faadda26e9f5ac0c699162bc9f13e32d6e6b9791b749472de0a27cb714e5baf467b2d1f0fe35d063babe26eb1ae8aa2e3cd231d26bbfd1611ce935cf35390323e7f9dc7fb2d6af7)
(br 68
(k 5 7 0x32dd616f1581ab48fa06ed16e415d6455ee69af45a9ee16b072372b698ff2dcd33de4b2d)
(k 7 11 0x1450b735d2e21ccf2ddf6558872adee69cb41fd6e1f67f1ec579a6872eb943dd562acd30ad8190374a5cf62d4eb06b4bbdcbb3f85b93f0315eeb16ed313e55bdd061da2dccf7dc0cf72563fd76d3439b45e82467fba65a8b5a88b25a950ee8fa062548757bb55619e8b15e969154b5fe876990334cf71ee2bda72d1ca7595e7bc8c96bfc8fa0657bb50675))))))
(br 82
(br 56
(k 7 11 0x2bc7b95ecb1f6769ee2bda6b70af759eec30eb5b99607ec6596eb3dd862bccb15e65b15a69f03b5d63acf72bdfaab62913156f761b5c32cc34b9a67483ec65bae7a76adc35d063f52ec38cb94579033f476b95ae0eb4f96f1f0835b93f037d820d96b727c4190eaf6988191549e3eb71fa968eb8fb5c3f90643abd56bb)
(br 64
(k 6 11 0xeb30cb335c6baec2d4bb7bb2c7ec646b8bb27c61b5e762ecd30eb34e1aa344cf78b8fb10d4b5f6bb34d0e8920632da622e5d9864d32dcae90af35dd67e8eb3dc9f1eed74b8eb7d893bb486b2da6c5)
(k 7 11 0x176cb2cc659766bc647d9a66190330dae27455bf44e8b73fcf741e5b250ab6b8ab34d0f0d5da2445d8624665ade3240c44dfa2adeec36b8af2dc81a3e87206fb10321a35abd0ed310e35c86bdcee10ef78f86b47d0d57aad76950f74b9a62ac2368757b4d76232fd3acf71ee75c7c55abdaec5)))
(br 162
(br 116
(k 6 9 0x46c4e8d79695e35caf5ec1c89893c4c93a3696c1d5ed30bd8d84b8cb41bfc5d96e3fc931feaf30a763232c6babc82af626eb09f4d8558978cbad6e157070c276add5e16e5dc65fe16ebd25daf03)
(br 98
(k 6 8 0x579aeab3ec44d5630c618cbf46b9fe3fc8c9d4d74b8bb33c5eb5df60f2d719e275af1945c35d5f1355bac7f8eb5e8ed57865c54af3ac6799657c4ce2d3)
(br 140
(k 7 9 0x2ecc30d73fd765bc0c89986207136baf45d8fd498eb65867bac59976ff08d5d96ed7819842dc5dbfe0617489c8d5e206ff16681abcc29508f12769bfd762ec3ad869317635d6f0316644daeaf4e8f335ccb0877f956bb0af599aec37e833da69b1a634d362ecf33955e8f3ec8187ea0679a5853bf50389b5d7a71)
(k 7 10 0x15e69a067d90740dae411132f5a626c59bfe06177031764bccf1acfb5e905d689103a5816ebb47967035582aed75da96e511b4997aeb1af037d8bd2bc5d8bb83857a06bb2f6268f0eb5b84f99e9b5ebec96a0657acda671))))
(br 42
(br 117
(br 172
(k 6 9 0xb3106e90c341843c7d035da2420d7ac50c3394bb8c8c30f741aedd24ecaf0bb8cc7e1a43457a0c7b95ebb62a042bc57af48fb0d0630cbd4f821d9e5bbed5a16efb1ee5baad7671)
(k 7 11 0x13909f618d73dd7620cbb35d8a49cec48e1a8c939898c52b636af20a2bccf2469b2469cb5e1abd18a8695a26aab5d838aadae0ff2bcd75dc645da32558f73a4a36bc36a2465ca3b4d70933b61aab9cc7c33cb73ed5a35c5a8438baddd21ae7faee3303))
(br 107
(k 5 7 0x8c91774b945597a266ab6198af70439febb2f632232bd2ddf703)
(k 7 10 0xb51a65a956f73bc395a6cf0b7315ee2ec3a556b7818b72f438a8ec56984faec5eb4c40d1e4fad5371316e4385b976e9728b57b8bb16a5da24c5698d31d269adc225a6bb232569d2b581bfc8a9ca2ce4a3dcd38684197703232e520e5596e67b4dd20e9468e2e540d5a1064b92355bdc46dda3b666d362abc7f8ad19e7fba5ca3149715b44ad4869d24492362aadeec3)))
(br 32
(br 172
(br 56
(k 7 10 0x25ac3799aef71af031f62adee35e0625aff25aaf69d5c7d89ecb5ee4b52b156bb35e0625aaf136bd69ccc8ca0a47e1a436ba2f47daec8697ad711f35df6ad8abac21a8cb0de615eab5d815e835ec65aefd)
(br 64
(k 6 8 0x1caeb15e4192e3a5a6a70e534dfe40dae206b711556b3dd6fb0e519eeb7d8e9266f721aeb18afd4bb0c5690d16e11e5b67ab5d62b586b5)
(k 7 11 0x21a7ec6443b1420cb3759196b8af3ac3ddfe3dd5e32dd6830cb7591957b94818e575b5dd28d0f7558fd5d8bd69846aec629035da1dfe27c5b925435fe7baedd61ee5d6185d156bd0fd8ca1a8d6ba244b5fe4b5335785dbfc99abcd78187f966af35cc3728559768735c91a4e8db0dfa95)))
(br 117
(k 7 12 0x11ab730c86af482a3230e1a6d0ab86ce474869b2e1b5d21a23dd2b503dd1e4bad5961943de1a45d1f749b58648ca721aef2bd7a8312f8b9fe21e3e3fc23e0665adcf21254362e9f1d2a711a448cb47ade7e2d497c14ab7b847aac8d57aec8b9f645c33e3e65c4c27cb73cc0d6a0cf2be6f1b82ab40cb678cb5b99632106bd1032bca716ecb2ccc28d748cf46d174155ae5)
(br 126
(k 6 9 0x177191ee7794e6785d96e832ad0f1312e4356aff0ab4a98aaf13f167278c87fd2d13252f7868ab25d8ac3)
(k 7 11 0x12d7faed3f107415139fabc30d2e2ecb730df655c9c2ed3625dfe234ab57c0c2bd6e62865a5c36aad86f70e97fa268da4e2bc69bfe0614e9b2bc4150da88e910f0d96b0dee24eaf3fc3153e2bc96b0de6f715e45d8611ae97fb94ff7b1a63dc5eb4e26233031763ee3ee518a65b4dfea30e9728e92b6061564fba4ad156894d9053a44d90644bdd86b5))))
(br 56
(k 7 10 0x830c57baac5eb4c5e9762f4bb93a6c5d93e6787d9a6bb43bfc27c6297687418874b88aa5a27e7b33698e931462a2d56af1567ba061570d17b197eb5c67865ab4bb3d882ab4bb0d77d9a6bd4f8bb23247e1ad7558c51771f40c6295aaf0797d95669af50eeb)
(k 6 9 0x17ad72bd610ff35d763ad9657c642ec877f8832edd62ecbd6ba24679ee2edfe23ebb11acb2f5d62ec55af5ae20c41a355ee91ee698f734dfe33cab0ff41a1dd617a832ac976b95ec5)))))))
(br 64
(br 168
(br 140
(br 117
(k 6 9 0xa72bc57c7c8b861cf63e47e5e45c659731f95a7c97a4e4bc5ccf62e45d3645c878faec45d2f4188f28c7acbd3626497947178fb5c8293a768a516e619948f91f8bae67ae5)
(k 7 10 0x4b53b47dfe47dae8309f2dc6bb3e663d4b920c7f89ebfd06bb11a9eb5e2e16ef513e67ae49eb5df7031723bdea3d41f6b92d65aff418a51f65a91752bfc51bd53e16e4795f27042d5e7a2bd154b65e1db270db2d43bfd76d315e14eb72d64e20c876188728dae28d2f26635e2f3d15e6bbb572e5))
(br 92
(k 6 9 0x8fbeceb216d340d1b1ca235ee0d756a8df6698f71ef1f5ac5428c8fad443946fb7294322ea316e67bee060b636a1c45eaa2dcaf7287da1d772f1fea36991f1a68fc5c10f4f8bd55ef2d)
(k 7 12 0x394eb7d8af0b58ab0c7da0aebb68d73ac75c1440dae6188ba3f3d75becb534ab4a5a467d8cb47c2eccb3cc8c30e76fb0cb8bc15d60fec311b75c1432c2dd5a697588315acb6194ab57b85b976fb1d6b53b4692768b9174f91721d76a569c346b9ee1af0319e435156bbadf645c86bdc21caf5dc9c49e1a8abfceb6987799e26e2eeb82b142ddf645c8bade0a43517415d649c778fb5bc6da6f5)))
(br 105
(k 6 10 0xc53d4b948c2ecb73b5d27a8af33d731324e3ac5d98a5ac9cf59cc35191721da53cbd2718a5cccceb578cf18aff2e60715)
(br 90
(k 6 9 0x394f71ca39519434aaeb30c5b8fd65a94818e54d476ce47bc55d66183dd271534ab440e3e89913395030c327cd65763ef7928e515589bf6320bb27e3f1323e45a7ea31fa56bde2ab9)
(k 7 11 0x1d25c9ea8d24a9ea2af722a9c8b94f8c56b93516e5dc551aeb18a5cbf44b8c329aaf4184bd5e8fd35ae3fc4fe4ad7818a723e4d53f7fa0d7620c2e506ed1128d72876ae430d0e266b951a5c4fcaf2ecc57693f6191321e66837ec640f2ff8f9158188ba1a45c62c34f3390aa5ca3215acf468cf1aec52b4f315758d723eff0ff22eeb7495ab71fe3f91975b0c76a4a8cae5cafb))))
(br 56
(br 168
(br 105
(k 7 11 0x4a45b95e4b5ff1912f5b8872dc7da4d724cd5e3bcaf15eb741cac578c52670d1173ed6e5ec65fe3a465c644aeb252c35d63fc3edff1946dea9f12d12ab727d4a25e875c886ba486a3dea14e99c9c5bc1d5e22f3d27b150ed93a5a99c3493847c9c1b50f2da381b4b723df7271f72f35c65febb2162962e8292d16635cf5721175ccb5d233c41d5f4515ea28cf2be672707dcbd6e678cb8b93a76bae32e5)
(br 117
(k 7 12 0x1d3150ad3b4e535e2a45c8bb967a35e1a16e6bc3557230ed7a91b9a85b55a7915b3d19e8fba62a33c3ccecbd1aef586bec4f89f3fcb75d8b76b8b913d8fb2c5b92747c5bc5e7a76b94d74b85796ebb0e94e93b16f338688776b5d5632c528d77688729dfebb13e778cb7f90d2763ec341c64246e91864bd175bc650d22ef54f9230939ba7b155682dccb91cf44ec65cb05)
(br 123
(k 6 8 0x2bcd756c553d08bbfd6e1848b29d724f4368fee91e66bc35872d22a8684592b8bae4d730e5aab21a629230ff1f07f8fa46c51e6acc358705)
(br 129
(k 7 11 0x871fe8bba43d93ecb11f8b8f576adc578ed4f88b45c4fbb65aab0977f8839ae9f14aab33c6bade6624e7fcf46b99635c41bd56ee98bc648f9172ddeb0505dbb412e9f1d2bb2f8ad0838faed0eb77a89f0970fe9f7484ce5b1f4bd0eb733d7227c870874557a9310e4aaddaefb)
(k 7 10 0x14e76bfc579aeab1ae4f48fa1dfefb2da5c8b9186e91725791f61899af48717ae96bc6447d5f0541874cb5051969393a20eaf96c6414b2d16e47d87194a91524f190b745dff2d7488fb0e0a5b0cb74a0a27a74cb42ddf719939fd2ee5)))))
(br 140
(br 126
(k 5 7 0x4fb5c67a5c9194aab10e4ba9c5c976ed1de2ee0e2be4e22dae47c99b5d0621c79a552ec3)
(k 7 11 0x5ecac579febb22e15e6badd3a083a3a3c5799e7f9ac99a4ad710efb5ec0c5d9ae27c5bb5c2adae27e2ebb4ebac899fe2f4973edae16e9f1725bb5dd62dc579d65cb3cef1d62f5fe9f6982ad5f2724eb708b3b556d70d717a799f8ed29cd397bfd771529697a265d96e44d862dc89b0d4a1732506b9e68e34e27455e93f4cc8fbaddae5))
(br 105
(k 7 10 0x75c94e506d5c92f4f5d7151fe22d72948b716f2b1fee59284fbacff3d61b690578ff5db162a26694aec294af19e8bbae565dc561a2bc5797a5ba0c869f65ba7c7b8ab41d5e21aaf5b90d3d42e96c6d2f5febb3964a79)
(k 7 10 0x254659866b9e44f95a6b8d74a8c32dc65a7c65ab4d73cbac314b930cd7839fa2bcd78abdc4f945759137b92b0f27bb5e2a3148b3b5fa2bc76b5c30d5efd15e45d6e1e5aeeb0d72f64a7e875b14b935e2af791aac439251af15819151fe5b99e9790d43da5d613597ae42dcb997c942eceb30ca33d7285ebfcd70bd92b9416f256bc0c16ea2cf62e8686790d2b56f4b043aedfe5b99f3d8abacf2fb))))
(br 92
(k 7 12 0x3964f0b47c8fc0c76c6c7b881d55563acaa97b037d885a2f55698f75aca515206698d31a6e98b955236e99a86bc2d1546e963a4c313e438f7333941ae631fe8799bdc4cdeeab0b733c9f8185ba55cafb0ab1ca41a4c9f7bad63f2d09f24d3d35879974ed09f4b906699b546394999f7030dad343896b4c7fa0675a0cbb07f47d6e57b952b19)
(br 122
(k 7 10 0x41c5ccb13e2ec7492e3a506b78bc648b96f051ae22e9ba246ba5421e3e8b9ae835bbec45d6e4b91f45d7616f3716ea76b8c324ced418ef1375bc5e0a2328badc4f8b78c8bd2de2ed77dbac4644f9552aefb41c6c5dc9d6e46dde0954391ebb176939277dc65fed3)
(br 116
(br 42
(k 6 9 0x8cc0c5ab947bb0c2350620c6eaf23291923ad8899b8a341b5c5991e2359621c3fe328fa3ccb5d83ccddae11965bfcd720a8cabd06eb)
(k 7 11 0x5aa248d10646a1c43a6e47cbe658bd538f7232ff41bac559054650646abc4b95620ca746b5c13b1972855906af232d7819050cb679ae0be6594ebb186837fc65d7451ee14e599772d7285e9e4419a66d11e539068d578e51965596af76188c919b6a342dd1e45d9646d2353a7c868b729e32bb0ff5d9863dcff45d965ea0dd62ac4666653a35ae41))
(br 98
(k 6 11 0xaf2ec21a7955b5dd60d78acddef2309f8185591543b5dd6fb2362bca5868ff3ae2ad300ff1b47eb291bdd861566595f232edd7050af3fda62bc4fb5c4f62eff81857986ff2ec438ed9bb5dd719)
(br 140
(k 7 11 0x40c2dd3e0cb5ba35ca2dd1f5dbacc30b7758bb2de06d70d7598eb65a942dd7613e5db4c5dc0dfe11720cfb5bc0c81aedae2ec4b94e9bb2c5da7447d770d75886bad86891034cd5e2dc8fb0d062dc5bbac1ad9634d668fabc678eb8fb0dca30d0718675adc4364e30cab34e0eaf0879688bb2dd681bfc30d5e5b9037fc7d7695)
(k 7 10 0x20a699ee75c8c34d033ac87174543edfe6b986ac897176ab528fb75c7c8ad841eecb52841b0c619aeeb08357b4c0ff43b4d4abb4a84f976d3176f71052d5eec335c20cd7498b58f83ed0f595ebac5d96a69a95130d))))))))))))
(br 116
(br 138
(br 152
(br 130
(k 7 14 0x11f15e46c3c3291ae719e2d4d35385da6c8ba1e67bac3ad9ec33b90f1d6cf658bb738872ac46b0d5e47c658a757c3c6297661c1c69976e7ac97415e4cdce8bb4d8a2bc5794e8d5c8a73ec538a736853abd5ae75da0416b0f39e5643d0721ea73ecc372a4c959ca4fc97cac7db9696186bb08d61b963eb7)
(br 121
(k 6 9 0xab4646589929d7629e99abd9ae711f619491868fa5ce7172cf668e75dbec92a162bccb728b932e2f0f)
(br 125
(k 7 12 0x14ecd13656818ee29b0ad28a1d762b59b3519e878a773c2c21e776689691a855c8759ee728f73ac9a9fa3412e14e8d3fb967e8107f7ba95860fea72acd313f3512e4790f3f87f4fa956a1a6759dc2e5ee69c7d6f17)
(br 123
(k 7 11 0xa529c3896e4ad4ab529e2ed4e27cbb15a9b3356b3508d9a8af32c932345c99692aae1e43c65bada621d4f27e9929dce0e2bb2b42147755b5c8790f3b99626dcf3f0cb669ae34d3e32d265b877196cd73cad6b2f16e4d4a52dda6214cb8785693ecd0e2a531421e7152b2dcf17)
(k 6 10 0x2d67ebb0a75d89b13ecd156d75acd4729d655a1e47da64ed6a21ed32ec5d89b29e7eb573cbc2d4e7568b56bc2c16f635a89735ce5968b7395a62e2cd35dcf17)))))
(br 168
(br 72
(br 130
(k 5 6 0x11f5791f9f8b75db0c07f50c5e4645c5bc0e5eeb)
(br 145
(k 6 8 0x6b97649e1ef313f679ce72850c5ccf47dd65dbec27d723355639cab5d81c542eb5b93f10a3bb95862eca7156b5051234ab9fb0daef7)
(k 7 13 0x96aec2d61a95bdd033ec43ce71564f96eb5958e79f82ed4a5bb9c5bb960e39d251ce9981cbc6586598ae752865bdd030eb81cdc93a3efb5bc5c9b9ce1970f39c8bade0627e679cecd2ddf70b0fb39d5a39d9a196cd30c7d9cf3b0ab969424ad6b592e90f05acee5a7da1f6b39d26196f735c8b8cb5ab9d0f52bcc053b9e7f0727e8bbed9a41d0f3ec979f6e75d857ae49d95673aec9dade06ed)))
(br 80
(k 7 12 0x33ccb087a354e5150f76abc679964bd1713a26efb29d1ae51f68bab56eeb075c1d035bb5c9695a27d6a11a2ea7c6793e5796ead75b0c918b748d0f8b85b916439465a7691ab91ce35c9f8b89f15a6b9cb3583917246eb15a6b92f48d3b45d3eb57b82adef23272569cb1739c9595acf7d8cf20e9f11a1fcaf85b5dda0af83b0c57bb4fb2468b907769f67f28c39d264fad5e6cd)
(br 56
(br 114
(k 4 5 0x86a2ea52e448d2e699f6cd)
(br 184
(k 7 11 0x2ec207194150fac8e743d05a2abc23e4b24e1e22e7dadcb54f8b55dbac5d96a40d6e2eddad710f1cebb3cd3239c4fb4d0f8b91739c9da3e65a2e4f5cef70e77ba1ef35a90f40ddaa515e2ace70f755ad5ae39c67bede6cd)
(k 7 11 0x10345c52ad45ccb475974579d69d0e75d852b9d6aed15e67873b2ccf2bde6cd13e79a1e3b57617707276f73cd6a28a7bcac558a773aec14ee75dbcc7ba0685a0a79c3d5e2bc45d6e47d6a9f117658cba5a3f0f16a3de46bb758e733c7babc578cb2ad6af3668cd2ec75a06b713e47c4792ee752ad5ae21)))
(br 92
(k 4 6 0x9f9444f90334cf69721c669da22c5ba5d5a79)
(br 102
(k 6 9 0x45d3522e73bdd031465a93e3dce741cac29dce559662ad6ad713e5991e2be4a1eec32bd0616af739d96f315e1ee81a34fe41c7db0dd6e519e53a06738e74f8af39c790e74fad53239c73ad526ad)
(k 7 11 0x13b2ae1ca8d3fa1f5921e799da56d1440e5e8b88f9970f16ee59187dcac81c3c6796eada29351064d54f3b20aaf40c81a4682b2c5aa471facbac3ed074f8af56875ce44995ead16af37b847e0a1fdf6235ef570af32d1f46badcac3073ad503a2883a066199e16a36b2d7))))))
(br 176
(br 80
(br 102
(k 7 11 0x21c9a9866308a792569f8c397883c65371ee7999efb9a9744f98643839df672a1e8d2a8871ec579868d30891d2442d0e67a9c1ede6cb2ed642be169a8439748d768ab1ce7b1ee9f9194497a16919e641cf399867914579743cd0f57935da1e6b3172cf7d8af4cc67bad8681)
(k 7 11 0x859e6af35c4f89f75ad47b9e63cd5ecb206858d37690328aed578819035acbd231f6394ab177588bc0dae3b43acc240caa8d12332d2e5d0ed45e067b9f6ad48adc45df627c8ba46eb21a8ba46917bb0c7ba1e91a168b845b94f716b0348c43d0293c5e5a3ac7da2f0346897a2e958af87c0ddab9))
(br 72
(k 7 11 0x2eccb1da859e6af2168ba46970af768f791aac8b8f791bec2dd5a668bb2bddae709739d5a21c930a786a06e71161125d61aae5e3ec7d986f7918ab30cd7065bdd2e7dc9e2f2d1862dc7593f7db0d4e22f0330d5a2bd03658fb1da65cfceb2162de2f035ca34499962b5ce43c53b9c9fc1c5361af71ce4f96f039790d1cf3f3ec568ad9fbde46206d749c2ebac4f5d639ccb93bde2eb5)
(br 92
(k 6 9 0xaf2168ba4697206fb11781b4c19e8b207176988b45e1e2b467b35f6790bb1170f97a2e1a64ba4f177b92f45e0648c8192e12f0369a4f177dcb443e0e1d6cf45df635c4f9af17819e68d)
(k 7 11 0x2ecfb176f30f35dc4c7db0c39d76d705bb94d743e2eeb1763cd5e8985dbed8608d7dc5dd6411f6898976187da2675b4c759ae5390b3ad869713a838c87db3c75b0d1b590d7599493b8bb2dc4692e7b8eb7db0e3e3b50b3cc85883799db0f34d5e31416d3a869dabb73a9434ce74c820e06e7106f3999da3cd3311aed20e4dd9efb598f348c67bed86cd))))
(br 184
(br 72
(k 7 12 0x25ef742c1ae5bc5e067b8ed0af4fd6e76a84b585cdc7b85aa7c46abe060ed89cfde64fcc52be168bc3c5260e4ad39056ade774945dee2dc8d16ead33495a72ed81b9c4fdda3ddce43c679cf3f396163ad3b53c29d9a5bd262efb2262ec235039995eb77585094e29d5e5d24c72883578e58fadd8705)
(br 80
(k 7 11 0xaf25e8bbac4ddeec31f6539963ac81bb4fb5b8d75a92b3dd87592162dd3a16a618fb30d6e755686ba1ea73ecba34d0376d142e8e745cc33ed024adda3b483cbc53986678ed57c2e9642d1720e81cbd3613e450e23c9024d234819ee35cad838cf7d9766a19efb1f72b227391ce186cf7dd25e6cd)
(k 7 11 0x2ec9b1da73a0679a0aaf20aeb0eb7db0c618c31a65d2763229cfb30d1a266eb82d64619da8190345cf3879173b5a62ed353cc4ed769913b62c5ced738629275b9871709f628f7618f727ce55bcedf6a51031daaf6990f30c59926cf7d826b073ce668b3b5cecd)))
(br 172
(k 7 10 0x12375a9cfb10d4add6c30af6593f40c5a9f676d2d1f5b8f761a443dcd729cc309afb469dab920683a1e41cfb07b5a9f73b73883c9c2bdcf2b8587399efb918e71ce39cf64fad487bb441e5ac304d839ce67bede6cd)
(k 7 10 0x6b9d6b730c91841ab50d5ba447b9f6b91352062e21e65c5c879ce6bad4c37993b1ce4fd9f2345c39ca7af907357db3448c1ef2349c864363eb74887ba34ed5c8fb3cd171ee7dc8c7689f19ead35e2e45cc33b4fb79a059b49))))))
(br 130
(br 117
(br 139
(br 156
(k 5 8 0x9e90a658ab5ecc48190a5095a2845ba057ab907fb0cb73685c94f3d4350a2b50d5089fade0691)
(k 7 11 0x92c0dfe5bd049104faf67f3113a4f9221ea9f2456227d0f21e550a132d1a2dd7ab9a0d749e88d0cf2dd7a5515a2dd7ab9a0861a1433e66cb2aa16e7f33e661fccf27c46ade7ebd98b94879221225eccdfe284bd32e460da21cba7aa629f0c22f4aa98b9429c9f3fd8640d6e91218a733c7293e489746589f5ec8c4f9caff4d8b73d44193ecb19e4faf56351))
(br 135
(k 7 11 0xe52d6162d65629e473d0a7436475110a5888da5d6a13d2f50a58a1b1b53ce44dd9e39503978cf0872e60665bfe57411452d65619ea71965ead5cb3115e2e4552be82988ab1564f99f5948c5ed1ea24e5414c4b325)
(br 127
(k 6 8 0x5049c9222ec99a0c91a8c94a892ba2850cfc538a79baf6721867707761a5c515f61c56a1dd86b772c8c2eea22ed2b81857a06bb4ae8a2073d4367319)
(br 131
(k 5 8 0x4fc13f472dd7a4cdcb31151284af5ba1a27e5095eb772c6424d4e6188724cc35793f1b)
(k 7 11 0x25608fa4ad4c309fa8c967e163494c5cb2324a4c49f9a7412c56b130af3d67e4c5cb1911b48d3e46e1a44c48c6c4396e15aa11e66f391478da2691d165630c6594f130b79985592f3761c8c29c53d057a589871b7282b88b57cdc2f64a2f5f611bac974a8c8d867707b898728a19ca041dc7b50d65478d858a14bd186a191a9c91a4a44d2353ade7ecf)))))
(br 114
(br 127
(br 152
(k 6 9 0xc319e5bccc4b4bd7d96abb146578fb2d5762dcaf0614196abb99c7c30c4796c1fd1ebd99861a146196cbd9fc5c57a2e17b332354e2f429e668d6193330c448eaa32ed6b1312d5c95e15e67a2d7b0f)
(k 7 11 0x9e879c3c67c4d432d27a11f5bbeca7508bb33d1326723435634911316a99c8d175093d515633908b678a6a0e67cb62e16a7da66b727ec317abb918a32bc1064a98d6e67ccd030895a881a8a6141aee3f5120650d2b25ab987855142cf30c50a06b98b9032ec9715e5dc1ca2b3e3f41))
(br 97
(k 6 9 0x25d170bb91a2e2ec5dc8ca0a5c4a91a4b95148cfc25ccb9691a56cc63eb70978f8979188fa4e8247c8fabc4bcfc26f13aca4733988954f4ad23522cf)
(k 7 11 0x5e8b54ce470747c67867ccd3f5e997171761770717a65c5d3e17b312630f11b43c9b5ec1d4e1231714269a9d9f131318f855997318794114f31102bb0c68cade0e4cc95c3d1f0a787a3f31046b2d4f1367abc2865a0a78dc1d0f47d1720e8fa2f719e89f25b0f28e4ed6f1716e2d4a79852e2bc99ade0f1fa087526612f23878b58f8b734c5bccd0f1573f8bcf662b9)))
(br 129
(br 127
(k 7 12 0x41ce52b3096ab71325aaec23c87232e75d8545398b8ad999179f9845095a2733f48ad56e7b12d5b845ea215682b724a53682bb308bd1cebb458bb12d4195a48add6a8918a2572545c4195a47d254b522b55ba5c2832b8784dd76992d63243cbb9289cae62eb3)
(k 7 10 0x12eb9102f512228a96a5d721632545c49a5deb0f12d2d5a64b496d045065a9721eb35cb9c978bb8f892a2ed322e8f917565132d0b14e62f3f48896c5d1f5c95108d1b53fa8c7cfb0a6c9458cb53ba8c5deab713e738bb2763d577255b8a2c7c22d250ad30d057265c3d2e24a9339d66af))
(br 105
(br 135
(k 6 9 0x27c53b3ce719e86a1c21c93a09179888711ae724d4e4e54127e8b98b3167ae46299654432e573173840cfd234c54ef52822ad0d83966162a76783baad0b4ae62af)
(k 7 10 0x107092cc55e0b79fd042ae57315c9317ac7c29d9e26267cadce33c98cac489ea184b157cfd6f1313e246b14c467a44b789828ccb5bd0455cc57317107738a76788ba9c9fb9c9e88d126ada08a748b3d7214e29e7ee77a90b0a29b67ee71cf070b93089153b3d5f1b))
(k 7 11 0x2ed0439e7f3113e53c4c4cdce988e7262a7a3a46f50f5738a3d142acba40d650d8396639cab4ae62af0af2b8bd264599e50e21498af54e4353113232c3d9965f45cadceff2624c473aec4ae9a98b2c73a45fe11f9fcf52d0b350ce424cea46d0445c3d956259ce1edff3f9ecc572b5)))))
(br 134
(br 160
(br 102
(br 127
(k 6 10 0x21e7394a22d2e43d9eaf11e439265788b4b88722c87a9d42b307f3dceb4b942c314e32ceb308a71323a94acb14eebb1853bacb6294a730ce243c6bc0d66b5)
(k 7 10 0x59abc5791b4b56ae718630d120ab38ad54a30c8793eb534c32d2e285d652aae2e2bc4bd2bb185592ca538ad5cef715e25d9e08babb3c679ae9709f6bad45789f5ab9e360cb5a9862d47f55cfc4cd1f6188da4b631c56a977b92325c49942cf22627ec69192ecb12e67abc57ace1ef3))
(br 82
(k 7 12 0x7791aba5a845932e708f65ad5ff0f23e419ae0c341a7319232b57fbac5d8979fe73b2d161fd861ae89a76770be89b9c4bceecb0ee25e8336ac44ecee2edce0ff97a3c97659c56af712b7699611687bfc95b9d761fe73a2c7396eed9c8f7256e709795bfc959ced70b735d121b563395ac0c6b98635e461d71f32e2e25d0f1061ae3fc7d0311e4d38ad5fee5)
(br 42
(k 7 14 0x1ef574cc81bb439e062ec5da1caf7bc4c6789715eab23e5bad5eec30ab39d762ddca2f4c31862f5e6b57b84caecb716eb581b5c13243b9caf5d89fa96ad9ae51a5c5ba8450ab6978776bad46bc3dca27e25cd75ab0c225cebb7b843a0cb512b43b9c35d6ab781bfc6197a5ba4647d5b16f030a721d769cc65feeb)
(br 32
(k 7 11 0x103132f71ae7fb942ec67b2dfe2acbd33daf0f0ab7bb0c224972cdfe12ef7618971ee2de068913246acdaeb50aea64c30971dd321de76b57fbac8185b976877b872a1e8d0c26d5785b93e5dad45abdc658e72bc875dc3c2356ae57f87fa341fd2e2bc4491a7f558891966d0cb4b9c56af7618b70da4951f5abfd2322f5d0ff5a865c5cdb39123478b73fd2346b95d76d)
(k 6 8 0x16a43bdc768b63fa1eaf12b8799615d4cb9d761eecb2cd6aff17a21c4ca06e72ad76166615ab5c1972b47d6a39646eb)))))
(br 88
(br 90
(k 7 10 0x39d2727e7b9caff13e2151eeb08925e0672881b9c97bdc72bfd3625c878f33fdee81a25ae0e687a468cbfdd7591ce35ceb918a744c4f94eeb49840cee41994755b869a15da4b475ce4ad9ae76d4432d32798973ad65fe9113e6b841c0c73bdc524e2e55b8b769875a067ba3c40cf747add96a5)
(k 7 12 0x3ac7586b90eff5d92345c8bbac45d254b6a28cbfd970f0eb8b9da4b47fc3ceb67a5c579ae818af35c913d5ee12d91a2e76b5c96bd61e48dd6ab0ff25af54593976893922993b60607ac5e6a95a4f510cb8b94f391227a8f59fcb5eee719e3b5363b55e1ce658a75b9db2716e919db134889399e8b3b54a0b765c5dd6d3))
(br 168
(br 72
(k 7 12 0x43d0b1966196f1712d5a8bb87bfc2ec729d6c37fc8c5b92361d9432dfe24e8fa2eb7698f30f65dbfe1e49dce43c65c9c65bae474d0ab7a9ce818b769bb4768cb7f8ff1257fb2e1e738cb30c87aee4699057a0e8fc2da616a5dbfe1e24e3ce36b5738ff0f33fd4e3fd8707968c3075a1eb531932ff1965dbce4759)
(br 80
(k 7 10 0x2bcc31ca32e1eff15e3cd8648dd619f2d16a618aa517fdb45a9da29ced57887a9c879eeb53b5fe1195abfd237584ae3291bad8759075a9ced5b8eb61bd47fa4621cab9a90b266ff2672345867acccb8b87fb9420e0e67abc4f906bd5387fa47331fe91bad8629c799fe7b1fe931fe8ba7d6acd)
(br 56
(br 172
(k 6 10 0x39c8ca4673c6c3b5cf0312e1fdcef708b3b6564ed76d31a629c41b0e32eb1e60f495c6479cb5ff0f05396ebb27dd60eb5ebfe1e07f9da94cd09652bcc25d3235cc63dbfdeeb5)
(k 7 13 0x2761aef339e8e5ba4613eb5395fe43dda1cab72ec698e743d76ed1ca8cb0c4f92e3950f3f8699cef7196e543d1eb5528bb14eb71d6c30f32ae1e69bb5ea25c5e9568b29c4b5234b956c307fa5de62adaeb5669443ae32738f33b493a66ff878e53ae4630c5abccd72329183fc9dcebb16ae519648cf33fd770f528f335cff1ff191e62f5af2325649dae79b9d9a99))
(k 7 11 0x76b5cff1da246eb24616a469561effa6db410ee75d8993956a16c739fc33dff0f578bd1ce43d56bb21e7bad5ae16af76184ad064ad25878cb2ec95b0c3d9063bad632ff1865dc8dd7592320875d97aff17b173ce1e3b429d7665bddce26ae73b5a6f51fe17aa71968f11e991ee931d69f5a8f31ef1748d562bccf48d17698af32c7b836b5c838da9c6591b53ad5cecd))))
(br 176
(br 72
(k 7 13 0xe725e99a4ed348c47c65c9dfe24e7b85d96a5bc9e0f2f1d693c5da616a8f20ca71fe8bb2e1e3ac5ab36473d1ae7f9d616a76c0c8bbddce0a2bb2d61e2d452cbd0b45ced69ce4619129d85a9873f7f89f9eec30f57b9a6b78b82dda65dbd6463cd1727679a2e14e6196dff3f1ff23b28bb2462ee0ea71e61d5fe91ad43cd237fa0e20e877bb0eb32d)
(br 80
(k 7 12 0x1d7171967293675ad4ed30c224cf8985999e79ccd5e117033945bad5fe6188cbfd237595410e43dcaff2bceb539da0aa3ac0ce526ceb5a8eb61d6430c977b9a675bd4968ff9994e61832c832a89a4cceb61a067a3088b2d47bb0c398ce2a90f2ea9d12cd)
(k 6 10 0x53986ff1ef171d7231272bcd730dca20ce575c642659a65847a1d233fcf31194b5fe835dc3c4e52d7f8993b60629465bd5ee24e8b66b9c67843cbd0b39ccf459132bceb0eb5bbd54e8b9dad3)))
(br 80
(k 7 12 0xed0ff20d072bd4e3fc972cd6a20ef761cb45a986769171d6b51d6c34899b490d33aeb24bd1b10f3adfeb545cc33ace4334b530d6325e7fa46e514e6196a753b6921865999f2f16e73c2d171ce87bfc32d9a758f5335163d54e61a067219f2f19a48ccf5ed3c3fdca24eff4bdee48dd62372f48d9aa707b898f7669d624c9f0c27b1667592e757fad42d5ee4652375b0c87bb6b381)
(k 7 12 0x75c8ce7045b2ca73ab4c32cbb878ed7390b45ced69ce42dd121a6bb308559cebb458e71ce247076992f2d2354e10b93b4cbb768970e54b9572361853a24ed09f1ec97308ff44869c0d0f7698c2dce7819eeab1ee32e1ef31963ac96a4697388d729cb7449d56b59))))))
(br 140
(br 129
(br 127
(k 7 10 0x5645d8aa66d0421d2eb11064b93640897588a52eccda0a2c5d99632d4a9e85d996552964a1064faec41b2cbda2852abd9a9909b5e89ca0c2a9ea52c3c7a94a9f658a52727b14acb3ad6e0eb879aeb366c5c1064f9aecda089f154975088ba94972f44bcb562b5)
(k 7 13 0x3acb72d432c58c955f0f16a2ccaf43e4ad70ab2ed5e6b99a35ccd17a66d0516176a53353228aa5335f6e705e9968f27cb78989f09d0812f8c28d72addd620e9b2ddae11327675a7cd7025dd6719eb956f4104e875b2e7ae55b89f62a0443cd70c532cd336a7e9a43c9f35e7ab15284b5969f35c3ad3e3adae10258a0c9f35e5ab77a81ce714d966d714750a7d9b17))
(br 114
(k 7 12 0x33c19e52b2cbd57c3c75a1e216cd087b357a3ad87175391f11f93b0c2862e2865eeb5bbec49caf1319d93b9abad6e0af40aec8ba4e75a66b7246286b21af23a0d153a2d48f89f29e76bb040a85d635e3eb726685abe7a266af1765b96ad713657bcd1796840d55454d450923938832ac38ad6629b1168b8ab27cb75ab5c4c94eaf5e84d54e7714ea10ab29e6248d42bd26685abd9b07)
(br 117
(k 7 13 0x879af0b19b1719e5b853b3c5bcae4633d1f9a89196f5123e50ce43aa1ecd8bbec9da1635e6a19a9f14247ca166b5e2f0705dcf67e09f65c3c618af5d8a745c14ecb2ad352587cfc262cb47e9b2ba8898ad428441b2e2f3d9c861853b2caf5d93187cfc5a84ba65253ed3b2ba288ba7ea712621d42b325632c4f62ea14fb0d9aff)
(br 135
(br 139
(k 4 6 0xd70a529d96ff3d4a689eaaaa73d4b2cd)
(k 7 12 0xf535caf14e33df6a0b34294cd0b32ad9afb3d65e14e4bb34a6857a9d9af58585b5ced703b8f6e75dbd442ccf27ca699e7b2ad42a0b35da2c4d714a53b2c20d5e23cae17ab55392d132f514e47af5ae3b5cebb08d27c7b2d4fb14d3dbb542a0b35ff3f066bd65e768cd09366bd4ed8584cabc57a5a3ca1cd70b5d1532205dae70bd4b6626b92eb50fb3b542a0b35ff2b))
(k 6 9 0x3a9cefb41c22e8fa867230cb525c50a8c61abe56ff0739db3f8589fb9c9ca6a2ccc395b3df642ced13e6bcd60f1b0e713f57c2dea25e9394ab719b170a166b3df616a66a0c2272d9aaee0ed3)))))
(br 146
(br 135
(br 88
(k 7 11 0x27dfebb33c3fcd72bd7a1eef51eeff1e6af6590348c6b95e40d0eff5da0c2bcff67a5c438bb3ddea33ced578f73b5aeab103898819969f33d4a27eed57b4c32d4a13f2173153af45e93f53b2dfe13147af5aeb5)
(br 121
(k 7 12 0x33c658cd294ff4f8a32cd9e1ea05d206827365b352e334bb2f45c8976694a07b3091a8f7fb2dee1db4111e3990632cbb14aab3bd1d5f3f0b3669ea3357a3fc939feb50ff4f92ecd65c5c6697233ccd14eb95e84493ecd12eb96584eb3440b2c2048d65b3c46acd5ee5)
(br 143
(k 5 7 0xab5cc0c157411566bd467e72c8c4e45ed46070b)
(k 7 12 0x19ebd1ae988af2ac9375bdcf515157c0c12eab81bb42e4cd35d7a7ac8c7295181c2c1d6859ff03ac9032bc89314818519cbb6e248c5ebfc3dd4aa395d2f4cdb2947595ff3f1fe595f67a823d6aff658ab0e6a3bec23c8365946ff5ec5e621265eae4eb1ca2f6462e4eb8bbdc7595e8b8b976c0c29d7221d666797619f2d3952610eb311e6b90ebb8189d1732d658870a252a0c8d57bfe8259))))
(br 129
(br 160
(k 6 9 0x8fadc369567b8815bcbc3946b88f20d6e5525d6aff1365c99a528b57f8eb3343ae6a7fae45aa953e0835abfc9ca9425cc23ec4b985462acfeb908f72bad6e2dc4cacc8da95af17)
(k 7 10 0x42c1d56f173fd390eb978d31dab735e1612eb57fd64768ff2dd6a1693ad6f177d92f12f47d6f0b16f17698b740dc4273177d8b727c9ca8a1b6d2af6992f16e6bc5c8bbfe5a27c23d4ab725aff14a4bb5d6ab1065ade2e15f0b19a25ab71da9f7a9d7175582b69149ceb5bc5df64bc2464e10f275bc2c66c5da751))
(br 133
(k 6 9 0x35cff14efb46c3d4af4c45295eb111e5799e8ba464ed312748dfe3fc5e87759c9df6e50e55a86796ee5919a6eb)
(br 137
(k 7 12 0x2c66291bfc5e8bd5386d25a729fc916196e45c4fc5b94b173f94675d044885ea7c66a3dd6504969cb313fc8d5617a5665ab11ae8b8e508da6abe2c62f2d91cc432c614687f8bd32e8f3f1fe49997696686b9fe79cfd171af2b96d056af70ed5b84f9567713e2d4b93b83d922b765c5deed3)
(br 127
(k 6 10 0x282b514e2a2f359bec7d8518b72d2f67e1625b2d45ebee4ee52562767732c79cb56a3d461a34988bda8ad646f705b20d969b8a8b9539918c315d544e59385a9b6723959a7713f7295ba8af5f6eb)
(k 7 13 0x9133d272764b6622de4ed316e16e4bc9c9123e16e8396cc5865c99a49c5b96a2dd47315eb946199a244c514e55b34918aa07f72cfd9a27d4a20523295222a23aa6c55e3e8998b0cee2a2b93357a244b11476196f3113ea384fd6d315bd45eaf719a72a82938cd9c93d27420522cda48cf2ba9f122728c32e53f510c33699b398f8618c34f96f517a8b93344f8b727e9f72cc47287a973351569b4fd457aeb))))))
(br 152
(k 7 12 0x1ce39cfb938a71327d8b753c9da61af2316ed375c2c46dce46df611b6189f1873f5396efb7592301b53e8929c46aba96a0c4fd06ad6184688356d443f9472d5bbedef1725a0cb4cabca78589929cfb9787daedfe2647fbec06597a46c54589f25c46ab4b313e4ba0d335b0e748c4195eff458e7216739dc512468d4cb2e5625aab2f423d064b91a559d6cb0cb2c8cb79b362f0f)
(br 135
(k 6 10 0x48c1774d29a8b7f94d25c978aba3acddb0325e7388b081b0962a7176ed918539da1ec81a6d84b17f8cb1cebb79cfc32d621daab314a69fe91b2ec317)
(k 7 12 0xff16e5897661c8dee0b79fcbc7393f5bbb4539db2369c4c3fea216e61c8c971ce48d564bac45b92b7f8b7ad92ba6d445b9865353f1865b95723aad85ef171137f9167d81556f13055b141ed2e55ade9b1f7684faac27f613d9f624556b71aeb319609f49cff47ca35109fa44a240d84b15ba5e2f03))))))))
(br 140
(br 88
(br 126
(br 90
(k 7 11 0x48c48ddf3119e91b345b8b729e46eb136478b74194ea0bfc33cb723d96a506725d9a05ecc5fe8f5d83ac3db34a57fa3d9621e4b8bd45845af67eff3ac25c8b7fb354e0eb33516a723d9e7127e4b496c0c32d0687cfeb20b33f9888314e5bcacbb7589727ea712779bbc20c75a39e65dbfd361e68f07341976b733d4a3fc1d5fea727e5192e9c8ff87b3d9a89)
(br 125
(k 7 12 0x27ee729c27c4b6a69faf5ce4fd4e2370d13e53cfd9f310958a0a1e4ee75d889276955b93b67a9449d2f5b90367bac24617e7ebd28ebb73897891d1e36835bbd420dce20d0f23620e7ee75384494f4743d9ecd)
(br 118
(k 5 9 0x12b25c3bd3f2be262773f7fa0c7f9cebb0e71fe832ad5e95b145993b39d12cd)
(br 83
(k 7 11 0xaf3fc3361b1b06d57cac668cf5793f4c5ff0f1fe46dea4fc48e36ef21e77c4c36abc43512f508987a962246d9fbfd7a15ee73fc9188915e6d7393d23dff3f1123a8aa964daef08792cff448e715f2315eff3a883cec57b9cff36c359a830ef43d26175ce0f69dcfc9dcadfe43cef1d67f8879e671578919d50f66c359e97)
(br 153
(k 7 10 0x27c4d99662abc668b387b3cb71de43d3719a52c1d3e41d5e5ba0c5d866c1d3e3359e33c67d1c3897441d4786a7f2357aac578af6688789b2bde6712559e5ba5c458cf4a9454c58a1668723c439e62249567a2d4a2accb19e896693148c599973f045a3d96ef4adeae7)
(k 7 14 0x1130ea514e2af19eeb0cf32cb3388cb33d12ff196578cb2361d67e9b2bdcf310896598a4b8ff4181dd765109f62a1c2561ecf73a9432d5e959063fc81b3c3a906e744b345782beaeab67866b9c62a5caf4989f3bc4592e75b3c2ad2aaf9184d8955d8bb59b9c8325dfe1de48d3f3bc3be4e8da7f317389fa36e767a6ceb1261cebd4792aaf1312cdce6793f39d8aff15e67b368299))))))
(br 117
(br 118
(k 6 10 0xd7176315ae1aeb721e6bb15261ae7fb155e13f1716e4bc559071762b5c4bd8b0f7ad44538c56b835cbd6e35c579ae5ba96162edff39044c3c21d12ff4989f35e3e0a79ac3c38912559063cb5deacd)
(br 134
(k 7 13 0x91926ef0a767cac5a8cb8b8f553a7c93a662468324e7e8db5c48dde83a2e3fe5619b03091c6d4e932bc8394e8bb2c8f8a52de2ef54f8cf24e98bfd17878838cb8ba7c939f68b96a32d3e43bfc7d96ab72bd763eca524cb713f49c8d0b23e2ddeb176bd4435e16196814d4a51a634e7665ade2e26423d6e4bad4a488725cb79dbec1073f2be76a70699d8d38f85b65c5dff39)
(k 6 9 0xbb0af98ce429d2b4502de2e95a2a743bd9640c47b2dfe29c9f3fd26cd22e0834fc5d965b90f22e9f21ea721e81a6642d4e8b9237db5d9af5)))
(br 129
(k 7 12 0x1f65aa9473c9c2dc9fa7ce70714bb3df6d71594c869294ac99623d9f2d5abfc9996a858fb7388b2d5fecd0da33e8a16eef28acf89833c6db6c5c1b577254e4b508ba553a2257b457f83d91259bbce7089a2b3c2cdde225ce9326e9285ad1656ff66c144496617a66c950b17a66c5e1e22c27d7b1716e7b1162668789f43cd751cb62ea5419172cd5645c52b5c28e5ab77d90f3fc8bcb42762e7dadd2ef5)
(br 135
(br 122
(k 7 11 0x12d86bcc35d4b170877d8bd92859c95172f68a45c41bee5aff0ff4188f3d966ed11e3ec9941838a9d2632c41a9cf608f25a8d96c3aa8dce46c6741a9d12494ef29d663eca708985a4c44bb43b4a745cfb9a8519f73f96917a2bfd2ecd)
(k 7 11 0x34cb549caf2a245ccf96b5c49caca2f2d7db345a94a2965620cd30cb38ad66216aa539e7234c5d99efb29c25eb229ccb9899eb5968872cce71f65399667cb59aff1ae0af35e0e59aeeb213e57b4c7f843bfd6639caf4aaed4a12eab12ea712eb310ea6abe8f8a6a7e8b954afa2e5d2be439698b9365a14f0b73a259aed))
(br 105
(k 6 9 0xcf19f3149c14f2b67b34669312bc49b3672ef16a2d47d96abb968fb50432e2e20df6a32d672ff28a89849b9d9b050b744c62abc47dce57b361649ccd7d8bb18a18a8313f179fcb5feed)
(k 7 11 0x1ff2b13f4ba0ed71fe2cc8ba5e27ea325dfea7146d77dc347d92d515fe3b425d46ff95851bedaef524648d3e39c5aa4e7214ad714e51b9c4d8b539d4e4b89b246976bb3df614e679164493f49b9e0a39cef35c14e57a0ce73696b071ce27ee76bbedda0876bd443bd4e25ca3c8d5e14e8925cb308357c8dae5b1ae0ea8973a8deb1b))))))
(br 80
(br 114
(br 118
(br 102
(k 6 9 0xeb43dae77acc1670f4550e48d1aaf1aefb04ed9e7b13b3d89da5e7343a545383fcedde8d5989f0c2871a49d99e55a355f07)
(k 7 11 0x12b0735c33dd66bad485869839079387da8c3ed47471668399f1b6b9414bcfb10e978539ce0e85d6421c979de9621887255172968dcbf026975adc6b83acc6d74f85ba5e0e70743d0e51d043d9664bcb0c4c26d660f2d10f59a4629dd61d69f13e4f23699a1e8783cf4ea3bc5990b83956af2dd2ab9))
(br 91
(k 7 10 0x83c5c45e0627d2f7dcb428d4e47d2327df6bd12f48d2a539f6fd098a360aaf1077e8874bca37db5c46a7a819fa5c5410e69d19677a360a07383c154e20b0d07597a0afd5a84e84d9e8a49a5312e5fb2f7d90527451a0b0d1414bd0e1f653cc4b942cf62eeb)
(br 90
(k 5 7 0x49bbc83a7a1669327dfab913e49867c161a48dfaeb19e969fa33d7ad7)
(br 125
(k 6 8 0x43926a719a4f8879cc87a254e24c872ac4990ea727daebd21e45c8bcfd2f19a43c3d4e21e97a1ca310e55926cd6b92f3f43a94e6baf53eb9)
(k 7 11 0x19f0515ef34d45c9ae41c46c155f231fa1d6cf828b97989f3bccf20a7e99aaf918ef19a579d6cf0b3669fa3f5d72f1fa83c8c9395e5cbce828b1fa1720f75917a9366bbe1614699926cd0cd3f5deb919eaf21624e0e67bae0a08165abc519fab979a9c3bd07146cf4d8cf246ef668cf6b90720e75cf477a464f60ebd26a91b357317)))))
(br 126
(br 160
(br 102
(k 7 11 0xe712643986ef3fc3b50e498eb618af738c3235fe832369195e2d4c324676abdde1d6c32bdfe9f03da9e8e0ca3ca4d8629cc32ce5e738c32cc59956619cf3f7685392ec37f8c327eed57c3c4f91b978977393fa388b2cd262bcb3769fed7)
(br 152
(k 7 10 0x95adc4e865a9e7e45bfc4592b5b88b5ea1c4589f5aa6c8984bd7aa744e5629c4dc9da9d6ea31ff139fb5c3cd4eaf20e4bd0f86897c3cff35e5656c43d66a7035ebe8b7fc4c5b9ff059f90f0e641a1e43ccf3f13e43a2c89abddec3)
(k 6 9 0xb71de9b3fceb2bc1e7275788324ef37f8af3adde29cb325e1ec30e73fc3fd4689cfd8a26c89b5d7a35c6bbec3ae5644c89b5e7ea75b887895415ff2b12389a0b3f296878439e5d64587557bbd8745)))
(br 118
(br 102
(k 6 10 0x15635e7624695a694735c3dc3e5249c6bcec235ae1ee1e59ca6e33f13b51dae739497f94721e28e9d975ae4fdfe971fec3b0cac438c32bcb39d93ba486915e2bd8695a68c327e52ef)
(k 7 11 0x3fcaf3ac57a0c20d6e43c40cfd4e43dde4fd5ec31474acd75b8ff43c2be273f11628ea5a1e1e0d645c4d5eef619a47f897975ae1ae7fa5c879feb31feeb0d728ceb8f84b52f4b7f8ff87d86561e49ea264305d6ba8e0ba46b5e763ac977fd2c1ee7aa3841a546ba8e771f106879fe23f3b0812eb5cff518c351e27619f8b729c9743c9f0b3468b32e859d543b8f74d4abcddeb9))
(br 97
(br 127
(k 6 9 0x2dc2567b53c3c3d861289074f9072cdae8b1270cd65cfd2b2892b59abc5b94e57882a9c2ca96b795897dc483a5e91a7f0519b4d4fbaca594b3cd2a5359a2972b4fe0a97)
(br 119
(k 6 9 0x14b48c79a529182064ef3439234fa2ca3a530f1133364627f312dd2382abc5b85bcae0a174419dc41d169f0879593eb79783da9c2bcea4fade46eb)
(k 7 11 0x9720ab735c46c95bad6e4fd07236b36bcbc4396e12ab70b794a0a753ccd74bc7c989d68f879a5dae22d0d14975a52263712de0b3f83a7c24c95a1c2e60e9f29e5e14e2cdae52ccd4ba4e530f1078290743e5e41e8e4acf34089fcf49fc14839d72f5b899d1d2b4fe46af)))
(br 90
(k 7 10 0x3352679a5c414b349bbc1de933cd7221e9366a9c175721d72966a7c409d651e5279b5c9884b9d69f1ed724f59a35cb94081ecce1ed16a734bfc988519ec973492b27c697588d94675cbc27ea398ca5aeb7)
(br 125
(k 6 10 0x13f0719a5cb9c73acc13f22dce87b357a4ac8285d94cfd72a7292147294bd723cccd4bd7ad725297a461071f2372f438526572f7584acc31f4bc82a5e9f5c8a313f2914975cbdaeb7)
(br 83
(k 7 10 0x25e9348cff02eacd0eaf32c9d8949ee8e3cd3f9189fcf4919fe3bde71518443e5621e9327e7e0f643975df29b5ae44390283a4621ccd449052471320a9190f94b34f6bd1ae93841626ef276a58b395bfd4625e4ae52f52561753eb90892ce5ed78d877c6c918d79489f82cfdd6b7)
(k 7 10 0x1e63353f2919b2f1ce2f4b997a04414e715e77bce62262669729f15e669aeab83d1c778ef4f8415de9f3cd5f230ab2cc976b8d7252b94f85585d4fae68e2e4b32ac9f918ef0fe4bd0e4193e27e52b913eeb12f94b5d6e61)))))))
(br 117
(br 118
(k 7 11 0x13f5ca7c8b8fb9fb5c4fe0e7f8838d6b522e7fa0e5d4f8aca7a978b49ba0e5392986a574b8787db149d13e40ad5af510a0c3e1a277592e657150ff95853cfd178788bbfc106c39fc1d3e20f3f25c4fc6daecd)
(br 134
(k 7 10 0x14e3bd26b515ec31de30c77a9cb785841a04b78b93150461abc5a986837fce45b9234159e2de2e5443a8c341ce5ff2b23e838a75b90721d056183a8ab055a8651748b9feb566a7cb58fb2d443a0ec349a2e4e45a98662c9c314b35190f31335ff0f)
(k 7 11 0x4fe2e7dadc4fa1ec322e6b897c3d865ba746b94e4f89f6190b3ec4be1ec349a46cd2069fa2e4fd174f877b0c7f99e33cff578cf2de2b2b0a75c8a75b88abbd171eb3f61a7d1a19e5ba2b2b4e861bbc91b3c4794e43bfc14e3bb0dde2569fa9c4aceec37fa0c24caba5e5d48dde83a2e2569ca7ec37fa7d9b05)))
(br 129
(k 7 11 0x558af4fb34cf2dce709f778b9335ce2bccd6788aabcb95bc14679ce19ae709f66b3e0a19b05067abd9ae71665cbfe828b1395c99a27d397f8b313e25c5ea2506b77ac5c22a9f33d7227c8faddea39c414ce87b3d9a6bbec2cccf0cf34a8dfe33c9f6688697aff19e4fb360ab5)
(br 105
(k 7 11 0x939c93e4a51787b3443c95859a1e1ecf66bec27a66947170695bbec33cd266ad67219a65ad4678b33150efb87bfc3bce78992f87886adc879264fb354e17225d8a5ebfc4e97a4bcff86addf6f510f578af898678cf5acb45aa7c5995f0f7f887a0c9fc4c27e3628e5ab77a85acac9f0f6678cf5787b15e8759c3d9aed)
(br 102
(br 135
(br 118
(k 7 11 0x438339ed1aa727cab1073389325cba4fb3c45cf64f89367ad4318ff678d74995633cf619c19cefc0c6d0eb307b539de1414ea9ce620c7b0ba891129f21c83b3cce0ba670ba9d19eaba0e792c6177031b069418691c45d3dcfc1ff6196cad2ec310e174cf2cd86174d62cd0733e36166878588ac1d560774551b0b14783aae7e13743c2ddeaf)
(k 6 9 0x24d872945c21d6621d9e8bbec585f619eb517a67966fb17a67b0eb230cafa0bfc14e8d24c4bcff57a1d6629cc325c778631ed4e8bacd3a0caa72cc26a7326a675393e4bb0d12f5))
(k 7 12 0x8590542d2691bbc679cefb0975a94e27e976195e2bc57b0d06ff04bb3ce77d82bd4e24d6a4cd572bd870577cac1239995eef8285d129b1bb60e25caf7fa7c5195e21c69216839752ed71fe3d4fb3b43b4b2ff958fb6bc9c538cf2bc5d999331064fd04b5778d715e48dde6b93ea730dea29ce735c0b68730cce6bb3df62bc678b333d0ed70b583a7c5793e27daf3f0e71aecf7dcac4fbbddb1b))
(k 5 8 0x3bc1a546ff14622dae2cccf19e9f25d860a3539ec1ed46971aeb31273589322cf289b3d72ed)))))))
(br 64
(br 122
(br 126
(k 6 9 0x1aec521e2bceb438f311259cbca5a7eff51a9c1df597992f28dcf3311f3bc25e8f0f79862c4dfe14e8d0be529d68397b0c51859a1ca379a462cc6bbad3f1865bcc65efb)
(k 7 13 0x14d6596e59bfc5b8b751c5c519fe82ce443d467f8d78b8b73fc5796e8318a9f82d44226ed3ee5a047cb62682a9c10647cbd6e7fbec7f95e4fbb6ae16e77a9c4bd6e7fbeced51843bbc62a7c82b9e662f473a162f5fea31ce7fc4c6293a2cdda5e93f10eb39689f966852f6a32f87b4c4161a15e21daec530dda21e6bc2d170d77da1f2f0b74fc16a2eb))
(br 92
(br 126
(br 152
(k 7 12 0x17a8339d150e7779059fcf47f849b949f3fcef0e54b93e5dc7e0a27d3f67ad409f67ad43ce1e838991f454b50b735a0e5e43b0c79a463945bc7ccf1ca4f9e6ef13f30b9e0b331ce51a5e1cf2b3947386767cfe0afb)
(br 176
(k 6 9 0x4ed230c561bfc565e6206a5bec77bb6763b5fe8713f7d8738e78fcedda1df2723f3b798b512d95a7eed7fa8c135865a8cf2bdda33ced48eaa2bc5aa56ff27695bb5af13)
(br 118
(k 6 11 0x8fcac2971f77a7e524a5cb51f39e56ff0ff13e6199f1fa5812e77618f727097618974399e7f8f71f9e879abe27471de20d3612ee58f867a4c77a1e9615e8389820e3ed739c25e569fbfd473b)
(k 7 10 0x39c4bb0c97bec25c9a2ccca4bc67966ff9689fad69a610b39792f0bb599ae27d038fbfd6a43c8326d1f27eff618a716e679cf0514a75a3e4d86bc1ccf2ccca53cbe673d19e979e61969727dce20cf312eff618f3414438e759cbdf6c5))))
(br 114
(k 7 11 0x9728299a2f0708fa5e2f0316a4b898ccc77a2eeb828499177591d1f35e0e4cc4b93eb51364f8eb4bc5e065d21627651a27178191709f21e0f2f7dcb45b9ae419a643c51adc97a1ed77daf4578af12e57b5e160eb4f95ed7838a735df6ed)
(k 6 9 0x17b0310a4d93e27d1aeb07db4d7b150832345b2bdfe44d2d47c7f95e3fdcebb8786bc1cff19e6bcec4f99e1169fcd5ae9310f6793e6b9471f1ae0fc359063bcbdfe83abdd6ed)))
(br 98
(br 126
(k 7 10 0x8773aecd71ae7698625e67b5df63eced73845a7e75b5c619daaf419a415ed74187395e8315ef312e4d89ca6e6e30cff3cd06d73c8af25c2892b9b8d72ecbee71fe6b95e834386b95e8389a944392e41883116e7a086ba0c82b9e6621e25dfe44dae43a0d8731)
(k 7 11 0x21a8741986ff20ae709f21dfefb0790be47906877f8f339c41bfd1376c3c7f88b89fa6ebb92bfe0b0304dc4e0a49df625b173ec25e877dc3dfe2bd270a59692f87bfd1376b4c2bd0615e9d5d832e2f0f15e43aecd709711e877f8876ba0e1a1066909b25dae35caf41a95daeb))
(br 68
(br 82
(k 6 11 0x33c619765a9dccb1a65b87eb9cd30d312d7fa1e838682d9072f7ebed768719681a5a768bb16acb7ec4c468b708345cf37daec419deb5868b57683b9966b16c61195faa3)
(br 152
(k 7 11 0x1f629d0e82b9c10f0d7397aff073bfd7661c3c4d90f7fb4c86bac3ec45c9f7590f0735d764bc4b4cb87bcc97bed86186f30a74dc144bdaefb5eb9417ad725c35c875ea0c2edae2ed36e75382f54e9b16e4bd7ad77d88fbac7fb5d6afd)
(k 7 11 0xbb1764dc4c3b5fa5d9a634d6aff1762ece55abac75889bcdcac3046976eb394598e76bbf54e22a7eadcbb1fe3f4e56baf5f621a7ebac7e97ad75a87d8cf79b9587591a640cd31ca28e1a76bacd75a8eb35c53bfc1fefb0ff73a9e1a8744c10f037f95126d073fdd7055d8729d68744d8655)))
(br 50
(br 126
(br 152
(k 7 10 0x4b946b312657a9c1fca77d89761a6c6b8d7538830fb6b9d6a75b8a720ae55d91f08597a9c4ba6d860ce45a0a5f29cef59cf46b8d7598a513b9589da8e7ed75b91f39d7644c1e6ef5994e41cbd8626467a9c59b0d5f15)
(k 7 10 0x3ec53abc29e7ad711327f3d7f8cf4543f95eb397b0c7f9ae5b8f36181ff3f53b5d6a690fb51859cccfb1aeb50bb3b95ec397832d46b513e4d9666bb0dfe1ceb32bde6a51366b86ba9d5e3accf25cd761853abcc319ed752c25d863fce75da6e7a1e6c3206d717679abe2a35c2ecb33b9974b1865da6d4b41))
(br 114
(k 7 9 0x27c699de5399ebd087bce261e65b99f3382abc5661619f2f26313799f6c3041cf62e67881946b7276c308f43ca79e8bb29e5ebd7db5c3ee82187594c4ba3ed154d50b19705468ef28251c5cacc2c45d765bc161aeb)
(k 7 12 0x20669a1eff3ac758eb6ba0c3494a45dd6cb21e43dd669bbc3ccffa58b51366b9d6fbac82d60687bfc41b5c5d96e65966eba09e43cc1ce792bd2d5dbfe1e4e50f2d5a72f0f39da4e40c73aed360cb52c3c26e830321ed37f814f157faec7fc0dae32cbb2dc15576a714eb342c26d1fa88bb2dccb9cc5dd6a30e7579fe14e99abcff69899abc2ed362ecd2ff818b32dc29dfe8b853bfcb7a590a4daedd705)))
(br 130
(k 6 9 0x3943bccf72b4c69c4c7e8b32d606ff0e569a62658e53f5163f4e553abc7e8cf8a8b54f825c8f13d4792ecf5ab2c98addcaeb)
(br 137
(k 6 10 0x5d8c320e779ae3ce1ebd728a725e919febb1aec37ea0c5d97a76b4c5b8fd538ed6b87ebad153b51eb5)
(k 7 11 0x9f22e7faec47c3c5295e07dd5e2eeb47936e50bb3fceb2951e57b4c5b87eb0d5e830759ae8b5a90f27c27a8f75b95a617a7e8e53f576d71faaf196eb1861ca8f27dd627c5ea3daeb50b7758b77f95ed335cbc454fd1fe6b94a98c3452a633d5d8fd1fab34b8af1cab71fa75b0c7e9fe398d73fc2aab3071ff311daa522e7f95eeb86aed0643c3edfebb0fb41d764c57a75b94047a161eff5dbb5a687))))))))
(br 152
(br 56
(br 114
(br 125
(k 6 11 0x2ecc322e75adc8fa1e43c43d7b179ea1c10ebb2dcc39e8b735c87b0e1a18643a9cd77e89ab5d7b2f17234d7a618eb5bc144989359897a1ea75e986cd)
(k 7 10 0xb725ec32d40ba43cf44d90ebda089a96f1775c1c44d7a295864bbcca094e295236192e33c89c8c6193f2f5abf445857a1ccf698ef1871f186cb10e61abd2e25c2d57ad32be8e0cf75ad475b0c2f51e2f59e187574f95f33919070eb778fd276eb83a9c4bb0d26049cfe1a4ebad6f05))
(br 126
(br 149
(k 6 10 0x49a9e5f0f19a828a72ae5eaf0cd4155e5596a20d86ef1e608b4fad43d42ed5d165d95eab97b5c579725d8af828cb1165ca9c24d4e4cabd9ae713244c8727f05538a725d8612d87977134156aff)
(br 119
(k 6 10 0x113abbac73c6c73ccc5c98630d9646d7b4b1562be0a73d8c196b505161a0d162ac61a0d5f47087618cd73c3c5c8a75e8af20d86f3)
(br 159
(k 7 12 0x25e82c1ce7186294ff27861a9cb515e22e0eab25cbb7109f2acc333cff19ae7458cd4b84d996752261d59a8357d1c5c98630d7a579ce2ac32d6aff8984795649cbd9b0f0b52ad1e52c733acaf498bd39d16276b52ac17ab545bfe262bc57916ab1f69327626cafa0b9d9ad7)
(k 7 12 0x41ec6799af3313e739fe3cd9e4cdae8b0b57faec9383ac8e664c986af0bd5384d9aebd458a7578af22d8619e33caf27e0e879fecb05d95ed741cbcd61febb18697186ab1863fd7a834388b0eaaf0aca831b2be5ed70ab10e49c6caf97c3d9b0d))))
(k 7 13 0x3cc43bfc1ce877993545dea0539f72d2bd0e8312f95b9dfe5ac3c77a5621c43bfe1e10f3fd765ea1dea3fc2d6e75ecae0ad3044dde8bd8d2b82865c3c5b976874161aeb19613b2f59e73cac46d7ad70a75ec3df622f0f7786790e2bc9649bbc57b9c65926eb8283bd8630d3357cac29e3657b5c4e8a72bc20d4ec3258af264fb14e4b9f6c349c3deacd)))
(br 48
(br 126
(br 159
(k 7 11 0x5994e41b0cab0cf8f8c3879ae931722e45cb5d564f8d7678f55ba8c528d729d6e29c94bed722249366b9c449722c844974a520e6ba4c5a906b79d8c32ddea73cbc32c8b8985b972a75049dad546ff061bbcff1d661972b79d8b9738b930e3f05)
(br 114
(k 5 8 0x870b76b88d10553966936199435ca55a8d729576414a565a244b92914a2ed6512b9)
(k 7 11 0x1fe51c59c3cf3678bb73d6c61a0e738c324dae10ebb30dfe830ff1fe875d9861ae87a4cf539d9aa719a116ff51b2c1eb2f8789d8a720deb2f106658a319d731f5b8bb2e505335ce4b48b224a59161a4b596a8dfe4bccd277130f59794b7f9cea711625ce74388da1c8b94ae5af2b12d6796e2dc758eb41b0d4e186f56586196e4994666994879e6f55989321c8b5c832ce75bccd4121ea0ad512ef)))
(br 114
(k 6 10 0xcd21c8b85bc5dd7071865c8b95784fd0753a4ccb08932d9e2bc91b2cb7778b783d2dd70505d986894691396887b0e1af319a43cb7ad8c3126d72dd063ad2d1864390f66a4d4e33572fb)
(br 122
(k 6 9 0x25b5913579a2e544accb5fea322e24cb714682d151a4153a5648ba8d0586bac4e8fb29e1a1fe8796b4c0f6439270f5390f77820e364d61ea72473357877bac4492f4d50611297d2d3553c3d86cd)
(k 7 11 0x6598657bcc29d962b6877395eff5dc3c778ad95b43c3dfed32565d9ae8aa722d4c3498779fe875782734d7fa8d96eb087b3c96926a735ce77d94722e73c3ddecd0ef0af24dde73cad9a09ccfd4e9321acb07fa9cb79f9397788920e8329cb94992b1864f96eef658a7314b957d2dd705))))
(br 40
(br 126
(br 125
(k 6 7 0x1769b1ceb30b739d662a6b744d6c35c52b9d7635d864ace55ba0c4fd1f39e521ae8fcad3f39512b9)
(k 7 11 0xbb136cd578755e9945d996334d75ea242cd5e5e996225ce19b29528a333466b9cf34168e15e679df0513e6795e77b36473308326d7a434919fe8f1ae7fa0d7633d661fe89cac28dff3f62a643fc2c8caef5985dc1c2dcd643ccd72176579dc314b9979742ecee3bcfea51ca57c8d561ff5b32c82ae52e2bc5799a79835b5e5ea520e77c8c89a5e82adcaba7aa584fcfcaf898af18b3f82bfd06c3))
(br 114
(k 7 10 0x75adc44b0c5385bbae2f0710e8b8af678ef6188b2bc44b4e8e1d65c95f3316b99867a25d6c39181954eeb08d32b0cb95bc145285ea9d5e27caf29d7243c21c53a349714e4392e8987d1c86a26a561bcc2250f25e47adeb630c5eb5c6badd062eca3b0c6b88966af4619ae35e5eb753844af572fb)
(br 117
(k 6 9 0x2bc2149cb2e2e32ddf23256ff1965789f9950ab7069a9d6e35c4156e2645da9dff399d8cd315970d069a9cfb5ba5e3bc7da2eb782853c8d9af5)
(k 7 13 0xf33ec0fb5edc67e16c739f653a8c4188b49dce8786bfc438cb30de67a826495a96a7518fb29c53cb48b43c35ff0f048d4e61a0c4cb9d05778892cc6b986830ee619ce1ce8b28d2f33d0f5ea9cb97d8fb1f62748953c3c18689296a71327d88953cd61e4b0d73ee37237ab346694a334a5106b77d8fb1f70f7f8b71f6ff8287dbfd2f4144c88727d4e7db35ead3))))
(br 114
(k 7 9 0x6b95e5ba0cef0c34283fb0d1acb0d75b8829fa6badd4e3bcb70be75a7d8635cb305bcedd657a9c3f45bc154e33429d5e5bc1566c34699411361bce5a668bd1de2959eb517afb1f625a5ec3de63be0ac3ac8c3334fd0a77daf65289)
(br 126
(br 119
(k 6 9 0x2bcb316615e51a3444a0d7a20d6ea7041cf4ca44ad43b8fe5590f14ef34685793a5915e6919506c3)
(br 159
(k 7 10 0x2dca739c828b530dfe14e44adce70c362912ff9599c30e5233caf30c2259e10aaf49986a7978b530c42a9dff0f066b9c42849bece72f146ff538a730c44ad4ab89b5c29cd72bd262bcd755851af5ce2f4b57f8a735cff618ff2bd050ff53a8d6e83)
(k 7 11 0x6b96e30dfebb2bc1ce7faecf30af478b5449670fad8ff0bb97a1e30dfe671af1b2bd0665c346b9ce2eceb46c3ed4ed7236e79788332e3e39c49833a4d4e73cbe1e4b461a75fe44cb311a41b0c48cf546a9d5f2b)))
(br 122
(k 6 9 0x45c29d46ff10f5384faf47fa5e41adc5ba9df6d30d228d2f46887a9cc32a317a68c316f3986bac11a3d8eb4993ea71d6c39492323675ca532cd)
(k 7 14 0x10e0b75190e6697c878875da3c24e1e5dacdf679d6c21c997f821d2d2bdfebb878872dc8796aff6999a2ecc32bdd6830992d5fe79b2c4c841bad8613eeb33452c3d6aef1264e466cada639cb707d96b719fbfd7633ca72dc6994e6195e830932158629c4e9dc29da6855b95e65a7c4fc9d22e9fa356e32caf7faedd705)))))))
(br 160
(br 56
(br 126
(br 102
(k 7 11 0xe725c93a0621a8b19e7e435038db3c2ae464babc919de7f92357a0c19657a3dde2cc47b2caf7f8a70eaaf73cac3fd2f59a0633d7a659ce3fce757c3c679568194940c4ba4d6624c5391b8ab9c49b3d7a2ac33cea8ab9d5ed7)
(br 82
(k 6 11 0x23c46daeb30975ab2c4f9ae10f1b7395ebb0729ae7f4d8d7418d74b92a1ae7920c974989f21e976583faac9720d5ec3)
(br 162
(k 6 10 0xe50ead732c21ce77faec2ace73ed3623d5e22a8399f4b44daebd04b48c41cff82a5c919fe833a8e54fc879ae7fcad3a3ec67895a4d2ed72692ac3)
(k 7 12 0x1ce67a6ceb16621d76ff1662f4b353abc5da1e1070716727578933b491b94f36794b167274fdfec315e618ff2bc33cb3a5b0e1e41caf39c4c90eff5d8679de9b176ff11b67b0c679668aabde610ebb126c320e67a2abd6b84395ef323643b5ccb13627426c8f7395641c555e41ccf237156baf443aec5b59))))
(br 114
(br 102
(k 5 8 0x48c21cc377a8e49c1477a2e67c0c2f45ec5d4e2f5aefb)
(br 130
(k 4 5 0xb9172930bd5cadc6197b451074990d2756eeb)
(br 151
(k 6 7 0x15e34d4a6bc345a8d32d64e43cb56b85c97452a74ed75c1c5c83fc9d0f618bd41ca56b8bb30c49addd6fb)
(k 7 11 0x3b430e7e99c3430de640cfb41d7a30c77a947db5c91bae1a3ad271de67cec4f96e30d2a25ceb43c7c41dd6106c387a4ddb4b11b528a52ae99bb60e7d877a2ea58185abb467c0c5e923618478feb752bee4e48c7dadced1da5516e27c932de06b912e30c8bb2d3e25d6e678b1aaf291064bcec81b3c32c8316e65a3eaf17358b743a95d73d))))
(br 102
(k 7 11 0x9f8e733df71b15e67907031f61cefb8d90521a829ff3b47ccb7582be8e51d26cf16aff10d57b9e072b17a779d6738af30d2f455fe4d4ef09721d9f1f39ddb0f23687a0640c87acdfe087a5e7e930e787bfddad7)
(k 7 13 0x415271ae7f9db0f1ce6b887cadfe3fe0b031262ed0f10735c6badcf34b11752a1e1a24cff2de0aeb057a7467af60675d1479822cfbabaed0f2d5fe2ecb56b86bc8dd643c2647da1dfebb1f6d7528b72d4439cebb16e21c43b9d76a50d7758d75dae5da2d4578af75adcb9172bd3ce0b15))))
(br 48
(br 102
(br 92
(k 6 8 0x2ac931d69f1ae5995e73bfc33cd7499cefb10e3bce747c9f99f474f903455fe256cf22a67c7d2705)
(k 7 10 0x7ea0627dfe8f19e3bd9653a4c24c7da354ec323623c93828e78190f7fabc2ad1e1af032bd1a40c6bbf4ff1ca87bbd4b26e77c7d26b31ce918a533ce781821acf35c3dfe1feaf15f231ca47e1ecf618ef3fd0f1ff1f10f7fabc558e567a2e43dff0359a5467841a1e93538a56b9033f43fe070f14ed759877a0c8d9d69f23e65c3d8689))
(br 92
(k 6 9 0x49975d7070d64a87921c9b0372cf41acb347caf39e1e0837da0e9327f1f1feaf75847c8f926d73c8b34ac1c6b8b78fbedcaed)
(br 82
(k 7 12 0x43d0309f77996eb1a6819d640ceb7fce4619de3ad96196ff879af15093becff698fb44c7fcad0d75877a244ab0cb318a4e52aaf22b1f39e1eed1963ec81897a3e99adc87b0df73d021e66ef9dc3416efb93899c1e76ed4ab943153e44dae7297621e6bacc21ecf4ab0d2617c39566ef16e95176ff8189b92ac51124aadc4aaedce4f477a1f4b19e77c8c45bfc51b9d96fd)
(br 42
(k 6 10 0x1ff0f28c819036b886a4d1f40dd6b50e740dfe47ce740dae578869ff1f0894f9ff03123869da829feaf75aec1db1f2be1e29cb3728a710d49a3e8975b0c6983fd071f2bdd6c5)
(br 32
(br 162
(k 5 7 0xbb7f95f0316e2dcff5dbac40d0746b942ecb31cec57f8bb315d624d03315aefd)
(br 172
(k 7 10 0x105434ff0d730e1b0f1fe6bc0c206bb8292347e1aeb10d758b32bc8f996c3879e6435036bc542de0633cb765886b2d8640dae1072ccba21ec3868ab76a5481a0a8d57b943bd0321f3f1665da1dfe196e52edd613f3bd069312e46b2d8627e930b79fb9c5bc0daefd)
(k 6 9 0x1770321e2ecb32d6062ccbb40ccb7ebfc81a1e0b73b60e3b61f2772abc6583b61e95728cb7eb0c2ee0a9c8bb7e899235ca415393f512eb)))
(k 6 12 0x40d0f21f151665dbf433d1e539664157629c9720abb658cf62bac59844aad763f58ad713d1ca8ac34ca62abc3ac7ea2576454eb3f58a87206275d61febb7e98b45))))))
(br 102
(k 7 12 0xaf25c7f9ce8b1de73a3e7f8af6ba0c51ceb828bd7d9fea70eb82a067d87399e8b30dfa9b15e8187fc0caf3aacc3fe3e3fd961ff03598ff0ff33c95c8cd648d66fd57a543ed9e3f53e3bc87bed4e1f71f1fe35cfb67c0d6641467a1efb24e75996ff61a24738e7a389aa2e0635ccf0ea49ddae77d81dc9f29ceaeb45475a3e7390f57bb5feb9)
(br 92
(k 6 8 0x5acbda2c0ceb4542be2a25c4fdfe7708d7fabdd6ed0eb838839d71722e061d49190735cf28b5e83c8b34ac1c5bbeddae5)
(br 82
(br 126
(k 7 13 0xcf49c5b99ed724ec344c898c3112b793bb417689315d611689315ae3ad2761cbc6b8c54c897a573f618c345bfc3ed6e106d76297644c791769561cec6b845bfd7652d6f0325e8993d246ed4a84a906c362abc224955b889236955d93d0bb4dcbd8ae709520c9b1ff4b44d86cb)
(k 6 9 0xff1fed31ff03061a0ccb9cbac818fb9d9d60874c916bb30dff150ff7594b39e1e1ff0f0c344bae7230cbb8abb46191e3ad9640cfb0b77d87f77c3461a062dcc37dcf430cb77d8fb267079dbb52ae5))
(k 7 12 0x49d0343c13ac34193e414ed5dbac619d61870f3addb391765b8cf2de262dc997f8bb7584aa655e26c6595e9561bf40fe959383f56e2bdda3f64695618297514693ab73b5d6e50af44cd73fe0675a2a1d6579868d2f5ca0ff86aec87876ce5d6c34498a5513a3ed862dcff186950d75e8ff81d2c62987137e875add1f0ff5d8eb5bc0c61af4177037f95e61a560b45))))))
(br 56
(br 168
(br 114
(br 102
(k 6 8 0x7592f0b246528a575c1c8bc0c17b1753897a4daefb1ae2cc838390735df6ed25e998cf4fc4399f33a38c32be462771f4bd2705)
(k 7 12 0x33dd61da979dc2c83c8c5c98634c67a5d3612e47a94b775c5c7697a495173ecef24eed10d3b56eeb6985bad6528c32de2f3d21e4edd6ed4ba1c1d7171d6ed5b98645cef3b45bbada62dc43d2ec37da541daeb8592735c34cba4ebac5abb60e16f270b793b0c5ea5ad71865bbadf72f2665389d2f68a48cb71f73f6186196e9d0ef45cb791c35d705))
(br 130
(k 6 9 0x15ecd0fb2bd6f031fe51cb77a892bfc3ed175e9173ed6ef5818c3186b71032bd6e65d2c9b75a7cf3)
(br 118
(k 7 12 0x49c9790ed71067396aff1e6428559ce43b5c42843a15ceff27ef55dc3c13eb509b23d2dab96abb042a3d7623c8759c3dfe21e4fdfebb7ab4c4ad2f4f92f25f075d90b21d2f6b8479febb10d43b5e7620e97a7d0f16ed74985d9870f16ed77abac22c8f5a8ff3bd0624c7f956b309b9d8ab96ad5aecd)
(br 122
(k 6 10 0x22ea50fba5bfc8790b3fe4a436660877faec4fdfebd2ddf6d30d7858bd7f8ef35e662ddf68bc0c2de5e53a2e45d2f4e90b45e1aeb10e61956499fe3bc7db9cff41844af5aecd)
(k 7 11 0x4cc3ed772730c4996e919e6d71a6818fb29cc32645a9a61eff14bb68d2eb0ff5da663ae2e6196aa51e62d5fe16aff6982ddaefb818c33cc93a56ff878a716e5dbec218838fb0cb575d641ce67bec5a9d6ff958fb0bd7dd6481bfdaecd)))))
(br 102
(br 118
(k 7 10 0x12f3f12e698ff7584bbfce77ecac9f87fcfd2e4cc2ac934bcfdfa10e67a5cb526aab04f24d573f75b5c758d74b9a67da0ee508fcfe9a23c8725c5999c9d166619573f126e59a84192e5aa9c25dfeb314e27efb4bb0c16dae4fd534baae5b0f)
(k 7 11 0xfb1f67fc349996b031ce7f95e0ff4bcfc7fa2c6189753abceafd1f673825d6b2d7f8ef2bc5395ee716a0ea9761bfdfb2b1593d65e12ec329ccb858fb03aabd2ea70cb4794e4bad457857979969d4894bb0dff0f0b57f8ab1334fe2abd7d8a712e5abfdfa2ac9348cbd7ab5c435de30df635ccf1064952eef09359986eb09734e0e25e1e6bbee16e5))
(br 137
(k 7 10 0x76aec4fad448dfac31a6759ca2d5faa714e5796e61a54699d68792d2f4ed728f31df233fdfa1fac315e5ba0c818ed7eaac5796e76b4c4f96eb5b39ac558d33ac69bb56e40cfd1a6e55e88badcff16e4390743d5669bb576264699fa41dca9b1faeb1a67e9caa55aa3c559fe879d60b55ec0c5d9865abb5ca51cf317a5d9865abfdfad7)
(br 151
(k 7 9 0x7f9ea3ec7696aff5dcb430cff1fe61bb49fbd65b0f3ac0e75dbb5ae264ed34c6997677ad5fe47dd71514a838fb9f8a514b073ee6634c5abcc2e54e2956efb938b50bd8394afb6b87dcd4a516a69bb5d6e5)
(br 74
(k 6 10 0x52bd47abb4ff0b72edeb0313a5dbac879761ff17868ff76b4c658ab5d86785da57234a55eab2563fced8792b435e69761bf422e76adc2961e7e9dac34b885abca521aeb3b5a6e5)
(br 67
(k 7 12 0x4cc4b9fc256ed96c3c3ee5a21efb869454557b0321a76a663b61ed30bb30e1a34ddaeb1765e89767845bbdce7994e4ed477d85cbbdda43c4bbcced61bf43ed033bd0f14a618ef5bbae1a3bcfb29c4bb3c4b99ec37e90f1d6e58590f39419efb5c97661bf5e61d6a70d396bedfe3ac3fe562e4c377bf47fb4c4b8cf9d93b75b95db4b)
(k 6 9 0x1591ca7ed1c3957a868e596c2c759fb230fd4565aff1033ecf5968a549cf512e4f96eeb0b7998b77d96ad786875a7c5e94a939d6cf17a5ab5c7799e6bb0dfb29)))))))
(br 121
(k 5 8 0x1ea778f53fe1b0f19657812f592e94a8961972e5)
(br 143
(k 7 13 0x18691a168bbac2d5d627d9a43c41bad86ef1d65d8eb28ccd5a841bad868bbfc24e5e2962e30ccd0975c95e6199a4f4cd75c2dde4a47599b178182dd2ac333445d2f8399ab97db941feb32ddf61de86bad862ec51adccd3ae2ef519a86a2a16ef50bb8bbfe0616f3330c44b35cb05)
(br 165
(br 122
(k 5 10 0x87887ace8e43d4a3bdda870b36ba1e9312f3b61ec30d775adc69a0621d0d5361eff)
(k 7 11 0x3badc934350b065b959e0a74f89572ade0f0521e6b84f4552d12a41a1a72cee0eed20e678ed1af0d20e5bb9676fb21621ad33ac9990d75b967613ecd18666a54b95792319a75c1461c3596ef1967789f2ec2bd773f758879ae7720ca19f69525ac5768c318aed1d73b4b475a0e82841bad0fa6b2e1aff1d6668b72e5ae1d7258583956eeb829ff03))
(br 33
(br 114
(k 6 10 0xcd15e15643abdde33cd72dcaf75c2c668af11ab7758cd2e5db070b797bec42d0e45e7a20d3316c59bad9b0314e33d0799986186449746587757c8c4aaddd62bd9b05)
(k 7 11 0x35e4e35c4fc34ef8db344f8ef414fb9d8fb938a32d496a0c629969f2edfe2dcef0bb93bfdead30ff3bd062e50d2ecd71fe4fa0cee2ec32a7cef0a77f9064fc3596106ff2b30d10d41c155e27c9799ad704fc5e0ab77abac33cb7859fe4350e3fe7a2bc59bfd9a2ec9ba8eaf09f7584fc5deab718a3aca1adcc51d623e7ebb92bfe0b03))
(k 7 11 0xe51da86a7a791ea434f5759ca2e606871fe7a8b71fec5818c52dc8195e7a90d65a7dd672c1486a0640e8e40c8f10394a670d4f8b32e5ca15f153ad1b173036bb3486861c3c8b9febb7a85dc3cff1eaeb76894a2ef51175361aff21e699d6ed5184adff0f34c57bac758ed839f6e51de0c34f96f173bdd6f5978fb3fd031ce77830ca775cadfe831fe81a7c599d644972d71077690394b959b61)))))))))))
(br 148
(br 88
(br 122
(br 126
(k 5 9 0x314f2af29cb74b491a66ab2164b54e99b9c2f4bb1771b73820e36bb7b84350341cb56efb)
(k 7 12 0x58d6e978bcb42f5de5bc1425a5ea7dae1072d5bbec828659573314e932dc8bb9c5d96efb868a712341bec52a7ecb21a48e2e48ca37daee5af70f71ee315ae5bbee1a2471714f0513e2369f6b94efb5ebac85a2e226f745d561667b9d6ef29c3adde3adee9382853996f746c971164351b53a25ce3dc2447553a5c5794ee715e23deeab0af85b5e46cd))
(br 134
(br 102
(br 68
(k 6 9 0x39c518ef33ce74b93ed312e40dce27c81b3cef69a2c7b893878cf1de87a4d2e24da60b70f25ef773a9c21f5b1272f538f342dae1af231ce5392c39a959eb5)
(k 7 10 0x22c5784fad5ae831ce82848b9c4f9ce67b4d161ee3dda69f0f741b5d6a9b12d55a0a3c84b48c65a956a8f20a918f77390569839dee4b48d6aa71064985b2cd1e35c40ceb2da3c2ad1e1e4934bacca61d6819ee9b19e75926528b68f5a877d64779cf471de75c8c8792743dde7ba4d4e65))
(br 82
(k 7 9 0x3f47ea067bcb44b89f25c449e5170f1de1768732cb3308971ee9f1de81b3d16d309f3adae27d763dcd32823cb94839ee23e4e28d036bcb56e1af030f2eb21ed367bec8192e34d3e20cad8f797a06891ca759ee2272d396068f5b840d46891ca7589f396068f67840ce28f1463ba2481a0daeb5)
(br 117
(br 90
(k 6 10 0x35d0f32c69087a7d4e27dae1566ba248f1124291634a9d9e4b19e539af2313e43d4e93093539121e5312451eb7)
(k 7 12 0xbd48a634724c7e833e8e72bbd57230af10665bdce51e53232c32c93ae923411e51653c3c6793548cb78b89f33d161cc8324c488d3555054ed309f81849b5d8a20e7ba7cd713120ccaa75e8b307b53a7c7b8f28f5b85453f5ea069f12a53c3c4e4f2d767bec32dee2adde67881d1c22e8e53c3c65bdd0749853c3c53b3e463dd0709369a9d6f05))
(br 107
(k 6 9 0xbd20e67cb449d6ee510720e9fa7d0f12ecf7d847b3c4189147add6b031077d88955898aad7612d6af7)
(br 87
(k 6 10 0x5bc0cfd49c1cf411e5fb231ce7b9a6878a7969fb0725c4ce0629d411e5facf05bbdc7bb944192e55bf68243c32b960b31)
(k 7 13 0xfb19c4fdce8b05dd8d3f73ad48bb94738e72ad964d54724d6af72463f5ce4d523699325394739473aedf619669976e725ea75a83edcebb34c3dc91b9d76953bc3f51773b2ca708f12e951a6a77dadc4796e23cb7658931eeb753ad523271e677833e72ef699ca39c699caef1a6cf818e734cb51ca5acc5ef13))))))
(br 126
(k 7 10 0x25ca0aaca08cf57b9c39cb7938b733dd6fb067c8cb775c147395d7d87b9caa72468b8293f2ec8fd1c7b9ce2de3f2b3950f5acc448d5e679073ad5648c91bae0a26285c9c4c636565478390791abdce1074f68a5050598abc49cf2a58782372373a6c67bad3212f273adf6c5)
(k 6 9 0x14944cc50cf7587babe4a9898a6d087cc51219eeb628af4c421ee5538af62bad261a7132bc7b94eeb91af45a91b2630f53887a9cb521e4c5ef2549a46cd))))
(br 118
(br 80
(br 129
(k 7 10 0x166e721e20e871fd56ef20e3f94722b2b77adc878ce2ccba46dce4545d55897454eb5babc8a83dcf4cd116558f7138392e174af2ddd69f0ee358e22396a25a7b2e86708dbecce46d2e5d2d65621c839ec45843974c53395e6b0c5498954f4f6978782595e7915e6b0ba8715eb190ecd11735bac3585d3dc4d3ecf)
(k 7 12 0x6bc9d1b0ab93a37071177d93f1f71783bac35cef4689fd1c99a7eb19d69f35e0e2576d25a9189f0e33f4adcf3d8dbf4898b325ccf7d845a373d8389fb3c59956af1564b439cf3a7ac73f0e79fcf4f7076691f19a57e7b07758970b34fe3f6d07ba7963a592b13e558e758cf73f2bd9b610c30ba934b84aa4c8717439a356614e5d3dcf5fb0f))
(br 72
(br 129
(k 7 13 0x33c8399f1f10724c9f5788f9ec554b28fa359f0f11f4bd6e21c4aa5d9efb1de33eaa2bc44e2e83a7c96b3c33e268abbcb221e77c543d8cecf3590743ccf7d93f16e514ceaf27a83cb63eab089b165a1448db6897097ab287336364bc23c6e26cfaab9c7386b44ccd4f8cd08b2b9ad9eb5)
(k 7 12 0xeb0938abec2349ead636fd0ab39d2d4a8e7668e78b92d39ccd77c1ca59e65591a41d6a0ab4aa7a77855bbe0e25e5b7dd865a46cef156669473f186e58f8951e6e506b55bbd5e2acef4ac4a99a1ecab77c1dcf0f))
(br 160
(br 129
(k 7 12 0x1670f57a1c47d3d52e1e23e6750d075793d28d1377aac226ef28b1f5591f4bdf6b72aa3d90e2ce1e2be26e70a5a7a972acce2ccab22c7b21c1ec675595e6b27a978783d93d35a5d5acf13e5559e4184fa3e20e5eb733df624c8fa7c8fadccf4b84bb3d6a41c254b30f19e77c4c4388793a262bdd71f558b32ab1b2ab1373984779ce47d6e5159e49ceb9e85bbec67ad4e797822ddeab2dc55b3e2671)
(k 5 6 0x2bc46d9a72c7c49a1efb27e4bcef8782be7f2f44dd707))
(k 7 9 0xab669d707083a2f37559ce25eb727c4ab3df70312b3ed461b50e40c55b9cb0cb52a207550cf81becd73cc3c75a1e39c5b99e4fbed0f818e53f44fa2b030d71df4f1ce55c4ec30f968b6bed0708fc3c67c0cd63ad0f13f0389d856a71))))
(br 126
(br 80
(br 145
(k 6 8 0x3dc2d4c34bc3c4167e2aca7879fc8383c9c61e3ad373d5ee9f14eaf16e4f8931667b0f2ab0fea29569f458f70f6cd538951d687c147abdd86ef)
(br 91
(k 6 8 0x4c51b216414e78da9c5992e858973de0e2168fcfcef23f2b82b0c6b91b978418d63d9eb1b4f812f2b8d9ef312067bc1e3efb)
(br 73
(k 7 11 0x27cd73bc1df377592ef701fc975a94f3f7387f6bc2c4ac977b9ce77c6c39d661fc73acd6a3ac82a5c35d2ef761c7c979ee14666a9cf653c4d69eb535c96a367ba9c52cf28293147deec34b8388f22eb5c8dc1d670f)
(k 7 10 0x4f90f0f2d425dae41d3efb13e79a1e43caf85a9c3ee0e4b485cdc4a946fb6b93f2bc7dc7c5a87b53c6dce14f459869516a53b341ec872ad4666cc4a796a1ed4e25d873d87cd45a98639c5392ec321c7b0f62587dc1c14f497dbacba9f8d89f13e43b0cab0f71e48761a5c2665d4f9863353d539ee1f47))))
(br 152
(br 90
(br 114
(k 5 7 0xfe931269f7bc6c528911fd264f9af1f12212ec327e3e12617d5661a5d970f)
(k 7 12 0x8790b41d0f4589f1ced743e373511b47dae46dce27c9735d1f32ce787843d4e9321eab0913b8e747ce29f7bcac28dce1f6f728e3e42c33d565d11f679ce7ba4c7b8ab1fe3e9fb184f956f7236e7958b6c168e4ec30d3ba5c6ce747dae2accf0ba30a4c6798628d5633d271f0ab42cc34b99ecb07f5585d33425a8cf60b1976da9149b9e1f3f))
(br 130
(k 7 11 0x1230ab389125d1942bc67af68e498cf2bc77cce468b03969643d0b9fa4cca2bc43e7ee72e841a4cbd21687a46499940af79a4d2e5d38824d2e5d1ce3d872a575752ca5cfd266530a9c4fe1e8f90747c95897a5c3c3291af74992b1de7bb9646234855bb0c33d167b873d8cf7a991f39c8fbde56728f717acf39c1469f09f30a5c7fba89f1fc1563fa44ba97b6c7e7efb)
(k 7 10 0x27f0b1cf1b10b0f10e0bd87a1cf749a46711236187bb9df6510f79187b9468b13e20d26a70937bb0e1e334a33dc28e7e7bd3dce126f77d9948d95e7b833646af1ee91b2d16246f761832c3c7bc8c1ee9310eaf8790f42c2ec6cf773a9c21cf787b0c0a72de571b14f3f979757bbed228d)))
(br 72
(br 90
(k 7 11 0x13ef739c81b3c23ee732d2e35c9f7584fc6c4ba370367867a1467b2ed65d19e1dd3e1acfb8789f13f5593e5d8fd1c334f7b0c8c6788dbdc7bc1c81b3e8633cb6c1441ec2a4bddf61748293f66b9c9f33c2ad2e3fbde3e93)
(br 125
(k 6 10 0x19e48dca0b74a897add0f0710ecf8189351c7bb0e7f2d1035b9ea236cf3d65e525ee8d1ce678e733c9629c8db3cba39cf7236cf498670fe655b85b99e73c6d232466785d0ba939fc7edb05)
(k 7 9 0x16e972c2e72ad0515648c6793d87a4659126919951a8b1ce6786512b91a348592b8db9e8643ce76ba9c85a0e1de8fbde465846588d49cf52b12a4384ba4def1f878b748d4306549b146790733d26918975bc7e0ac3)))
(k 7 10 0x871f63ee0e87bdc1af0b1af0714e25df661c3d0e0c3a7c3def2d13e43ca54b87993f2310b0f4590f2ccd733c35cbd67d2c4fd0743d56f77d87bbed2319e6bc2c25e3e29596216a5d5c7b4ad270f619e48fa0e27e1e41c25cd70f9e887b0c8f8d787aac8fa7deeb5))))
(br 122
(k 7 13 0x10b34ceb40c3ac75addee1f62bcb756b4ceb8592545c7b83ae5e3dd3e8f9856efb81d447393e579de8fa0639cd313eeb8987bbee2e2acd31057bc94a71eefb49825cf796c5ca723e7ba0675bed6e44d053ac13e5b9571796bdc415174f94ecd91a445392389896c8dee0fb5ba5cb381861adca70c3779174f889a7d4e415173ed6ebd758af22733246858eb1de7b89a9c4fa8e91c5d9aa1)
(br 130
(br 152
(br 102
(k 7 10 0xcb0eaaf39c43edaaa8e7a2d1c4cd9657c8c5390f1ee8aa2ccaa10f71d6cf458cf5a9471d67ba8477a1e52dee9339d4e9121eba8f73be2a29caf15ecf2ac43cba87b58539ec4491641a7c45aac3be1e87a3841a6e9f2be463accf47c67bcd2661)
(k 6 11 0xf39f9df4509f90727e57a9cbb459e8b713f0713f53c3d7aeb3dc879e61ee931eeb75688396eeb4ac77c3d7b1512f8794e47d0f16321c6112e71498715bbdd5a47c53c3c55bbd7ae5))
(br 80
(k 7 11 0x1273d0cf96c0c96a0e91bdc4f92b13e3d939515273f53bac8387f43e2a166ef33c67bee0613e4fd2b5bb0c3b9157ba0e8b22a2cc879de5baea9dd68d16e8a8fb22d9e07f4fa1f077b87f049b0dee83a7c246c33bb3c24e1e418711753ea71f627d4eb775af429e8e79867cac75a7c8abcc3ae8e45656a732867c6d2326c8aa364fe1ef319f1fb68cf48c759de7ba2c8d9ee46cf775a9eaacd)
(br 160
(br 91
(k 6 10 0xeb46c46dca81d0c779ac72a06b3206fb1d61d6ef359664b475af5257dd2c41ccf69a067b838922bd235d6590f740ce57d9871f)
(br 73
(k 7 11 0x87a5ceb1033accacf0eb89a368390733df69b1ee5699af30d35a98640d9e3de0f1f0d38394f6788d1f661af5d65910733d5a3bcf741c7793e53baccf5e8cfa582bd9ecd7984b9ef6d1a7071a687a06cf8f98421e9dbde0e40cf73950f3acba14567b4ce510f83bdc628a713ef77dbad7a33ce51de87a3e7db4d5a71)
(k 6 11 0x3bd6683a1c3adee7795eab1072cd5ef324a05ebed9e87d5433df71fa28d33dc57c6c7290777c3e9e41c69a06cf8984b8c557aac778fb2ea7c3d97a46b3dd747)))
(br 184
(k 7 12 0xef14e5a9f6e70d3779ce7b0c329dde7bbac6697acf1de47e7e11a9f758558f6cd1a6bd67d1c0f755af466c0caeabe4a2068fa5c8fa7ccf5a8438d33ad9e852bd4e19f0319ebd7d9748da06879ee50cc53ed1f1ee7e43cf316a61c7d2e1f677b4cf78384fdf666c6d0f11f7dc0d9e186bd136cd31483bedd693029bae4a3dceb538eb61a3e23ee540df6b7)
(k 6 13 0x48dde678f73ad4e618cf41d6b49069bbcf68399f3d494759237b861c8dde40d9e6b17ac5081a5c81a7ccf5a8e561c7c9f848eda92cfdee16ebd758f772867c7e06fb)))))
(k 7 9 0xad2f4a0a62cd13124a98b361ef31ae35d5a3bcb735d7a43c69bbcd766c0c32a5aa08f235d311970f3342dec32d4b8a0af44889398b3556f710e51893294b77b9031ee935692d0d74f83ad3eb7a09e57afb))))))
(br 126
(br 125
(k 7 12 0x15797a0a73cac4fc73cad3597c6c97a168292f416da4d50b1ef2f414cb1f0d68289f4adef2324648dca39d230f335e7e7285d9acbe364d45ecbe1e22c6bc9d0f0cf39d9a51cfe164ac7bb943293f3deaa72c7e0a8919e4fd3b6b8d733d0f1473f8588b19f534ac3cd9f3f0b795bde0b15)
(br 90
(br 138
(k 6 10 0xef156d71229c9aecf2b2f719e6bc2c519eeff0a33ddfe13ed79acdc42d5611a499173567c3c24dde2c687bbc77cad163fc5593e67d8d2b055c7eb30f9f89f1df0f4adef05)
(br 158
(k 7 10 0x6bb0c9f2accf033cd61e20f358db9c0a34b33e26146458f65133e1eff25a8d8ab7288b21f1b66855a5c4f956ef23687b3cd614e38cec8f9de95d3483aadef2303f99f1b6ba1e1170f9590f29c87b9ccf9fc2c1ceff95843cf667a9c559269f85d72c1e2651d0f1de4b61e7bcac6588a2eb964619c5593ef71ef2b05720eb33f097228972eb963f05)
(k 7 10 0x1fe85a5e82cac979fe4fe1682c7c55a0a43d9f130d78589f24ce7292cf97c6c8d9ca33cd689a0a43d2b395ef230ca12eab228e2096ab0ce7290693294c22ec5d9aea51ecab2883299c83196e510573aec7f9ced70e76bb3d0289)))
(br 97
(k 7 12 0x44c6b9564bc2c8d8bb89913358ab395ef2311a19d421ec509566719e559fc5386735dfe116bd2865e4f898558f333a7ccf26a3948b97b5cd617a72cbd0b08b46d43354392f0388fd4a429964b956e53bdef0f0972e8ca5644b9ff2b08b779ca41cb70fe5d9fc4c7ba1e9585d215cb230b70ba979f82ea5dca2144b975ef1f9e81fe8b509943fcb28d1ee858a8870ee27e0e4b9ee6510e4b9758b05)
(br 83
(br 115
(k 6 8 0x10b10eef9682160b2d10eaf25ef795c3c33cf332848d6479a6a81448ef27e9798d3b08d9aa1c6bb3e7b1b)
(k 7 15 0x10b0f37b8ef4acf3334f746c8c798579caf30f68a8cd21d12bd4191519e79a051b0f12d3dcef12b3bce54fc2dc9f394fe2d90b3332c4c20ce55e9e642c3d121748310b879de95a367a2147790f9f8d22cd02652362b050f39ba0a3ce3625cb31ee1e174f79189fc1497a163fd0b4be0b0f12f95c8e7a21e829a62aa1))
(br 69
(k 7 13 0x11b44c35e5e7fc5426a9f2be26ab2172d15e2f53e15e8d4399e28c873dd568584f95e5286b3dd1a5133c46a1c43946bd7f84f95f1328cf718a8779c3c578ef27c498654f97aaf33cd627cef33caf66c8c3cdee25d9e7f87fb2c79abe1e25ccf21eababe4641d13156679e70f226214bd8abfc7288d77c8e6705)
(k 6 9 0x25a50a8f0f21e44cf74b50f50bfc8788727f3b8db9c668ab7bc8c5b94748cb75592e27c9187f8fadc879232de3eab32855c4c2853e4bc8c25ce244c7cbb05))))))
(br 130
(br 114
(br 94
(k 7 11 0x23e8b97c5b94e898b78bbaca29a609f8f98c3dc4e6617c799ee1e09f419274b759849f90717e668791722da67785bc8c27d4f13142408e31775cf4778758c387a0c328eb43cbaab4f875c5c429e70f53a242bc1e69795506a7408ef29c539f7074983fa0c43b4dfe18447caa811a6712156f15)
(br 102
(k 6 8 0xab579969f20e978ef266af91a268b10f43887a853e44d0f49a9c919ee8fbec699562ad4225d9717)
(br 86
(k 7 11 0x1ec8122e24c9f87a3e61133839ee16b0789853a96932bc6193ecb87a2e45cc312e4fad63f3d0d215e6934d0208b57a0457adc3ee7e89a4ccb1505393f073fd0f1ee87bcd2625c8ba7d9621c9727e3e89)
(k 7 10 0x83abea193f77cf43099410e4f91753c1d06559d447cd32ad1209f7d8976194e89328ff30d2f13e27c975a8f725d87230d37f94e30ca777824d3eb529e0f1309f25d6b1f1022289b388cb27f1f4b89743c5e7a5d))))
(br 123
(k 7 11 0x1230e78bab491843a162e1f72345d5b391639f8ff5d87faee7a1863ed273f56c542f87f8bb39319ce29c9f21d7648dde27c873fcaf2dc579fe3fd0ebb23e50d5787b9e5630cff0ea5689b51d2b43cba719fcb443c8fa46ef19717aa8af1571f48d1731832d130f45dce24c25f1549a9c8aaae7ecd)
(br 117
(k 7 13 0xad22e29ccf56cfc45e7e16e43d4e85698a75789332c308eaaf5687715f372dc50a9c4d90b175ece428e49abc24d5e4fbbccf1de4f99e27d0f33c46bbd26a714eb789867cac4697aef9193f34cad05bcfd428d13f5399e48d3e5baf62f4521e4bcb7958b745d5a43c9598c53c4d7b1513e24c9767848d3f1722ecf093898cb91bbd163bc4997acf6983d93e49a9c29d7a524ee49b3e7ecd)
(br 135
(k 7 11 0x15ecd0ad2f62a10a8b2ee5aff14b42d4e33428763559761ce172d5ab9c2165a5152d15ecd25a2155e215a6a709369893a28612af3d2265ab573cac4588b9f9a632d765152d27a4f65a8173c5c39e7a39d154691339c3a8ab44c8599655b9e7a5d968ab21c28cab8b8ab5a94ee7698126b5738e796b2c4690ea5a9c5392643b4c53abd9aef)
(k 7 10 0x33d0249cfd390976795f2b1264f85aa2e32a067228caf0939fa5e56ef0cf7d825e7ecf196ef45840ccd5ef30f34093f235febb22e2de3e20e5bc7d1767824d6b1f05f136cfb5c5dce0fb8fa2633cb721e2f717f825c937389321cb32b2262ae2e91778ff0ef40b341265977cacbb08d24d9e7fab62ad3)))))
(k 7 11 0x334ef19b170cd508cd558a52de2ef71352049366bec2f4a3335f6194a150451af4a0a6acd87bcc6994208b508f728d2e7d9fc22d424b9f6d7968af1a5371ee7121cfb0e21450e9716ed35692d25ad30b73590e4bc7f51a857aff)))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 113 (by decide) [106, 84] [100, 96] (by decide) OMA.W315FirstRed.r_bits113 OMA.W315FirstRed.b_bits113
      OMA.W315FirstRed.closed113 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3) h3 h15
