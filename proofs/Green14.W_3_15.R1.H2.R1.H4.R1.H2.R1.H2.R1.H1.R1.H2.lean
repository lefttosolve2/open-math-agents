import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1

/-!
# Certificate for `Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2`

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

def rootR114 : Nat := 0x40180000000000000000000000000
def rootB114 : Nat := 0x200000000000000000000000003f020000000000000000000000000

lemma r_bits114 : ∀ x : Fin 218, Bit rootR114 x.val → x.val = 114 ∨ x.val ∈ ([103, 104] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits114 : ∀ x : Fin 218, Bit rootB114 x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val = 217 ∨ x.val ∈ ([101] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed114 : ClosedState 218 (rootR114, rootB114) :=
(br 117
(br 95
(br 136
(br 78
(br 81
(k 6 9 0x4d47123630e06ef1133ce6a44dde2edfb4710a1374123277b0d02a7102246a52b64664a81a09353f5193bd863cc8da27351de50d1331a153ef708131a7e4944a502f540e8647d139a89fc0e32e7)
(br 71
(k 7 11 0x508ea633d47b9eb230e78cc0c3cc4b98d362c516174a508b7aa3eb1399c41d576324e69505d54838c74e727c24e5d8eaa4e61ce5d1d53725058d9e461d2b12568ca94e2294fe2c41c4594ba94c68311938838d9c84a2d62c3)
(br 116
(k 7 12 0x27755325624fa83270f7a083dd1f29a6ebe52c95d064e8cccc58829a1c975489f22c8308ec9c7e29a6dea14aa90b129a6d197b8b177c8c1c4ef29c12e7131a6c1d63a58a2c5054a3bd62830a98eaadfe4942c49f93a0c5894a717a88b0e29b1624f8b1389de731415293e49d334ed2358a0def4309f398fe20c7baee324947129cbb548496864963e28f4591a666312f2b10e2bcfd36f3)
(br 66
(br 97
(k 6 8 0x13523e9a8a4a9686712862c912849fc1e4ba58bf4538a73dd0691820d4a591e6aaef0f7379270c639bdd3e2626f5390d1f50ea9)
(k 7 11 0x2c646ef192779626310e3eaa422679cc50d1f53e25e79aa4928954be566343aec588fa24e649f5430ff0d059aa85964bbd4a831ce3bd1244cfd3be120ea58bf4ef3c91313eef6491349484c7d0d14ea09624fcc552731de0ea52aa49f8c679057adb268246d4325616c579fbcdce9b))
(k 7 11 0x23e2ea7c2367d2374151632752868fac458903458a727c64ac4e623f7d1d5760f3311630d1923c9cc649f5564247a9e42ec65866712e4a906494839a8a730c4a912bb13158a0dfa3f843d0e41cd430c5dcc50e4c506fd14e51c8e93f312628fa56c343aa454a06959fc73ace0fea995857152e79fa6cba0a91e53e730c69b22695a32590e60794f9cd4e39d365151d4bc7c7b92e738834f9f4e2f3)))))
(br 82
(br 81
(k 6 9 0x12d449db4514f1ef434ad0644c34959564bc80c7e8a137234ad0186d9c64903a1838a5e3225286a14895492b23295324ff3b1014ae6a3d4eda19293b6330f)
(k 7 11 0xe7191da712361d5fe3bcfa20e1ae90ae15cc38d82bbbdfe26c8386a1441a3a76a1a50a3c539194350620d1eb503ec4d1f399fe868871f4892367f9c5d21927329b1b28243bfd0d428732550147aa47786326cb211e1fd07273bc76a029487a9ff2735e929b348979cf5d23694cb51d43632254869413f8d73dcfa9b23c86a1d52c1))
(br 90
(k 7 12 0x1133549c1c5ee1ec690e243a7de7193bc4788f21de61edfea9109389de1ec8d9fe8b1e67fa1c4aa4a8f54d341f62623e4e09594a36691293ea063277cb412ef33a9621d495a3e7aac51e3ccef8d89749c318e34326292aa4ef7fc7427cb1478a78c9130d34d2268728c8f54c34588b112a4b9ec1ed2e751273992e1634348d3354a2e3613e8322444ac44b94e3d91e7586845907434344b94e4ac7dfefd)
(br 74
(br 126
(k 6 8 0x124a922444d2755bb41cd4e5595223d1b2ae3275146478c3242a38d9fe35d2124693bd5566911e8fa62aa93123e5ab1)
(br 118
(k 5 7 0xf38c94e0e3195186912e1a47d61c65532921e93a06ab)
(k 7 12 0x1a458a6234aa44287a9deb123e47a62bb28c92023def1b589a552c9051948d254869129349c4878c8ab0f67f929595e6a9648a34648c952750ff2aceac9b69f439d3627ce78c8a3284857790e26d27262efa6929252872e8a12aca33492126c47c9d62232f70e74654626d62f314255bbd932d0a3558ab1628f8191f4648c9528f1531b798bb25c478f6a91531f43c99897a18a947b25ff1d)))
(br 66
(k 7 12 0x3b50d12d7784f8733d974434ed3ca0536a72863f6b6436064b4fd1ae349fb0d4f83fc6c7fbf43f8697ec352eb10b13bc7d8d9fe0c7270ed408ea9b86a840574f9a4ca1924d0d74f994539de80d563652cc37f9014786912b3be52c93e9010f6808a7588eb1b0a78fbfdfa20292a3dda15c89d7c53ccc58853ac66244cd34d1574fcae44ebe14f4199a1e1aa9)
(br 62
(k 7 12 0xaf9ee2677a8c7f9563fcaba4840957192f84b9ec4d956c11eaa38987b156c1102a377a84778ef3489b25cea28c14313739ec236e7899de9b25c8f22889c343dbfc8f4380ae9b22ceb1b0ed8cca4ff0d24adda8f388ff073d24739c5134dbcc3aa522f9de26c97899ec94a3d92a9)
(k 7 11 0x39a9c7eaac23ce91e63a50479325fa86886a6c55a1a9f5d9133bce946c819deff0738d91f7f8f547bf41fa79a0c352eb108ec951e4347fa1af344cf621a5599c7b1da1864a8f5d88f3b582a108b2988714de63f4ed3d91d0691927345879d05234dbf6363a47b55898a3efd2668d871a189726695a1de614f4314e92cccf71d7f88ca1c21ca6e905f39e9a44c2fa3333439ee1aa9)))))))
(br 121
(br 129
(br 140
(k 6 9 0x9d2ec74810732763aa5146c9152529462948153ca4326822950d8e853d6c4b94e2348151d5e531f1225094a29cc35481c54a8326695b0d3a294814a4408ba9d08d4093ac90c9a7c8d46e7)
(br 134
(k 6 7 0xa313a2354211ae751895ace8754c942354625d6227294a354a83085419467e858a14812358a06f4690ec311f769cd52a7)
(k 7 10 0x4392e62a0c275da918879f9297381c4c541a9c977fc74275298e864cb51d87bd4648a728ca976854a34c50a94688d39cc54eb261248c284a943cfc4ea522867354c3c4eb9c25d6a5394243d52ff8ec9458992768ed8e87e952871fa92852c74e2970a91da64bf52ea323aa0a9e8a3f4234a9a0c75fe31454a1c2552546952971521cd8aa1a9e531f)))
(br 134
(br 118
(k 6 9 0x1533729c5188d4653a2728d4654a504544ef3710f42a9d533b1195283ca6cc54654e30c9b2327b272a0c95131398e941a2a9d531f11348e6249485ac92554a32a1)
(br 82
(k 6 10 0x8c9dc74a3c970853a52ec31121fea239c6954a32a3272429829b11a2254639c94cb4a14dc4c1ce32304854da9c7ba6e969ce4a5361d2734e494a151a0ee9c92f3b39e3283)
(br 88
(k 6 9 0x8d3f4731433911e0768f3983fa143fb9d063d4a139d369d2468983d4ba9b9baec216264e4e92166e2151a1433914ee94d9473fc42c8dfa970a74286944ca78f8174f29b1314a4ba919cdcea9)
(k 7 12 0x304a7102a39ff390a160c6426ea1608f54eba4b9a3e4ad1f37851cde46305fea91194e96a13aa76287a90a89a4a9d12eb51ce25cd28c93751d8aa310a214e7849eaa703bcdca79da3e29d1314f3b73aa51b2913a5a88ca5c3fa32bb5083fcf6a12828cc7ce7548a112e43a263fd599baa4d215250cdc54b9c92aae3a4c19b8a973c8c4e66e538bb50bfd1b1d))))
(br 132
(br 115
(k 6 8 0x26b2308d13ac9a8847902b52766b2511a4dd4a488649f44e66e8d548810e2a53253b1911a152c93e8812754313)
(k 7 12 0x51cdc54a1c8ca569713a09d8c9299287b3a66e8d325522a33744c3a66f19529dc137319a8c522695a7444d5262ca51a25689cd54a3fd4d29aa9314fd5888d93b5764a1422695cf47fd944de274d5889746446672a6cdc4d98aa6c4c4ed1b256489d46c9194b3724a9ba56ff8ea8423448d1ab1a2851646b12269291352903354e823dfaa6ac4234c55094a58b2452cd66e4d44eb1652f5))
(br 135
(br 140
(k 6 10 0x294c912e48834a548d5196a234c93b5525726e9689497454bb459e3aa58f8a514a7691aa93b9cc529da3b4a53b8c19689716a51d763e25d42810713987723a548eca38f9429d)
(k 7 11 0x31476a5a50c845487325e5a275431d18a5485293b359081c4b3d84e7494a49b93a94aa63b1f14a26d920733fd2e1cd3b43314275378faa63ae923a0e63fd0aa976862b265a1d24da749a839a358aa32d42874576929275378eaa63e324919ff1d12e54bb543251465a8b11d2a514a51b24e614251b243165ae94093514a588ae9cc978eba53af5))
(br 127
(k 6 11 0x2a447d1a294b147d37213f45489ba5d2b59c252a8a728d52876874d0d4928cdd41549de3e183390f6a909b98d2b4da5c9baed431d)
(k 7 12 0x296a8a5b2908d2c4a5968b12949d7391b275432113e969424dc529524953b354a5cf190a11629dac858b16922067214739649510bb19297a8c7c73a8e0f7514952f4314653b1652f525e1de6e3243b66e4ec763e2c5470ea2d4a9468a9769924c562234ed324cb371ea9d8994919258cb45496264c7e36fd))))))
(br 126
(br 118
(k 6 9 0x96c645493a15253cdd0a29ca32ae5b13046a8c23602a9a28318f623a7b39aa66e28d194e9392ce1ccc3a4aa5ff1f0694a9124e941548a74be264e5450c39cbfca728a53a8e3f03)
(br 142
(br 129
(k 6 13 0x13f0b14793b1f058946608bb431524a912c5558891e4591446ba8d3a25ef50ea93c652547d6498877a76322a49d8fc8c519562925128d3ac928648e4a153391534929e3eff)
(k 7 14 0xa946c97a8e64c4c53889558ab64825d8b135889bc4ca3a4e2c52f1b34cb4349622a4a329cde2a4b115258b2561478a72a4a308cc8d52519a412e479cc399ed5229269519443d86551b2447ac66e4257d0a33746484a33231161dd7651b253a1494e5634ccf61d2a931cdc399862a4c74b1715492a9b83bd5c67b3c8dff1f0c9a39494e8c518b494e66ef5))
(k 7 12 0x8093a8547cf525a0794ecddea49c4e8a986d9e07412267490908f9b9a63e23cac9e425d1a08c4bd5d3b0911a4eba5ea067ac95980c360612f0d12d4c52a4f92f1b15759e029b903a093774a3c40e8284886d05d29d42ac446e4a46e5a1195485751963378f858957097a828d3b1981b248fa0648c4f51677c6c9b94e9ac7c506468fc0d6246d03091c255258c7d92ff)))
(br 116
(br 127
(br 80
(k 6 9 0x1dec923431a462748d64c9448d63090c69196d9994a48d630d1164d82eea645c9ca61234ba6c9b8eaa911f271274587b4bd0c50d333dbbcc71d)
(k 7 10 0x29446846b0446a755610d469cc9a84bc75df495288d1865968691c75527709b4ed4a282a7929258788d27aa51358da46b1848a911aa0a9454ac61a85022e3a86a5c39a756224e7321c0ef371c586972929b528b12830d49431986a191e0ef373dc755222c45d0c8e943a09cc28a973bb0d4f1f))
(br 132
(k 6 10 0x55a6e8d12b59d06a493511b4d9ba94284a986850a6d3a47cf54349acdd1ab114a0ef5493a9ba34779578ca94ee09a8d11ac51372754b198f87791aa32324953746c8d431d)
(k 7 12 0x232a513a529194fb247aac43f8c94e8f55893b52ca4649628aa4a295199494514a4c5629d13662aac2c4a1a94e628e4d91b43315563142c62a1228d1e4e62952f43247274ec75eb0f08510a695893b52853c7c46841dad6252c9c11a4b89741d0e1e93c745296220d3628ca19ae93a0c90a4f3746c8deb0d)))
(br 96
(br 118
(br 129
(k 6 7 0x2c68d11a73a8c62a9c929fe2632555a1aa12929ca028692721a556028d94a949e8ab928ab23e2364a8f8e88d1254051a6b9488715743a3453d061aa9)
(k 7 10 0x14325094a7ca373c4c5055228e7650c342a4548d2a19281cd531f13731892aaf4991a863a29494887a6685a0aa45d86354a841dca121686a786bfc22644ce6a742873aac47dcea346879214750f269039c7e8a4a52534a355249c5911a4da4e6913946aa54b01))
(br 142
(k 7 11 0x75294528a131557134340e64952347aa4869ae73a8d1a0a1abb144492247a462a6fa75235564648caac50e329cc3495a3e86a332952c0c0e6a516791879234e6a98f89b2929c94cac9379c893cae92635088711e11a8f43aa4a1a94a724a494a7a1aae06ff)
(br 148
(k 7 11 0x539cf0310a3e8a326cd30d13b8682a4df4511b39839b9d4655a44548a5b14ef518e7559a60207386aa4434eeab7f88711e7321a8b14d98ab247dae73a8cb1a9aab81a3447dfe27b57819030a92b9570f2aa96a7a8f9af3b8090f4b51f0e6518f741cec89c0e1aa5)
(k 6 10 0x1030ab09aa986bfc87a32146e73fc11f39a8c47aa4ab73c051b3510f909038c83aa3c25a73a6c6c4891a47aae02869193d4a0c0c8fa3220e460a98fd34e6465570173847e9b011419cc35fea5))))
(br 81
(br 118
(k 7 10 0x1032b4341534186894952850a9468f634a861e4b4a113ee789c9439e326291f5484654b1f9c8852520d2a9a2c7c52952e797c0425264c95394689cc741c51a44ca58a2a462ce432502234c52a6532f4b8a920454a728d538216272f0690aa34b251a274c9a1c95cf03)
(br 142
(k 7 12 0x11a64a3221a974dc38a6e1935192c7cd246c91c949b9372cf2591a342364a9bb254206f9ca4a8d25ea524ac9089274b9ace8d92c8c4f55292c6dcf090974949b94a4dd93398984ba4a690979bb261ef51ce1cf293d439e5e9d17d9c94e4fdce6f11f9c97359cb3c7e4b23469291df0912e47dae435cf395289d08362aac39a5c23652287254eb9d9303)
(br 148
(br 100
(k 6 9 0x11544c24626e71524dc27e6a0b28d62a5d0a26b2544dcf090c548e124943193f4331626f518a46897a9444e5e1ce4a8d4b913465cf03)
(br 82
(k 6 8 0x44cef47c4ed2e4ed5242c04404ef42bdc7791f5490a4ed1f84913455ea25e072f1137b9019d89dc063e44d3b7a91f0bea34cf5735e0739)
(br 70
(k 7 12 0x92c34a292f18b25484a93494d23e47e4a4bd0ac548c0492897a7292b144e6775f2ba9788b5469a296c5929a63e4948dd5415e56c54344b94f1f11b539232bd5d0a44c8fa271b0a78fa2644e1b3926b2573c246296b10a92df52384a1a08173a3f2589bd486a3e5561211faa9cf093888fb5ca755dea47c9739e5e3145f18a6924409138b16469706f3158648a9c91a1e48e3ed727e97a46a19438cb9e4b03)
(k 5 8 0x4b477c0d010a8c4d1f96bd48f9ce81c6421285212e7b48f50ff03a09038ca749aa32b5))))
(br 115
(k 7 10 0x49539424496129d1132b71b8492506554cbe028d137808a0c063e4d62648e0626a8c9530142480c0e5e4648ca6b098da942862644dea08d2766f2311a4ec4ca6a6a1b62a9e8734ec6e1209da8c94235024ec6606c9)
(k 6 9 0x849ea9d10142939425ea43492c0c488e247e6e7ac06828d0711534d2160251537849010ef80a163642442c04a9a6ef511a47d2e6bc0e72a513a8d88d9b9570578acddea4951925e061eb15465eec9)))))
(br 141
(br 66
(k 7 10 0xa4bbe2a193152830d739130735891352c5652f7122aca261cd4a0ef2a4ac8d2c545ac4a591c04494ef9987b8998621a8b26c8988b5894a64aa489cd5ce18a54a2c4ddce9b91c244d877ac477a6e462a69b08d5088f955628b298c9234a511f45ac4505023bd4a58a9ce60faa93155712e5295253c7d86ff)
(k 6 9 0x39c50a4b234348f8c914d9b91d92c8d4222c732ae22e6f2330dcf091275084594c7330e3eff052ca5864b64701))
(k 7 12 0x152ed4345488d9a8f547e522a5db010c98e862c74275ce2d4a9ab8a12a4ca95a342a51a284e74eb26470908d54876a3aa9a4846ad4505da23a63648632ce7346aa63e3b454e4f1d2342a4697692725e3a6350bfc5485a95635d528d948565128c88946ad448d1aa11121fd1948aac6294b0e66f3fca893ab39ae4b8e72346aa63a112ab284234699188da0aa5db03))))))))
(br 100
(br 119
(br 126
(br 85
(k 6 9 0x286ff1630307d4bc4c4e55b18e5d979354e497a3b49546262972f0ef2112f1362a64449222ecb52a47aa465e0f58bcf4f222e91bd5628f232126978d897a4c62cb62624c912762ee9)
(k 7 11 0x47a343d897c249bc74ba08fa292f3ec45ee049d153b8cc75d29d25e276267b87740c11f179e9239792389a4d8aa9089d0c639fe531ef1b18f2f4b93e24c4e86b8d9fe972369f338a903ecb4f5445ee970e6419113d6469f25e3c90e0fb197ba4d1eb523a3fcd60aa6714c852426927d1240c2867b369a48527c889d29d41891c7c84bd420c75a1c451e3fd1d11f2313b1124645d2347bd536b1))
(br 116
(k 7 12 0x25c25c9fa76872953a8309da194d13b4591a2c1f463a84b12263992f3ea7622bb23a27277142910ee9d55828632949f4478ee11ea19bc74928774944ce3292a436d209293e89fc65378ea75770b098a8a9d4192327491b1c48d1620d42978e828a98a75071112a4e89ba668350c757642c1a50b91c84b188ba1a464dd4348d431d11741897a1c4556ff)
(br 136
(br 88
(k 6 8 0x23622c8363d3441a7431d2a4d8a925c4bb1e3a31ca12869736881a0c8997c9b4e9ec7b92b418f591852d0d238e92b1074348d3a8f)
(k 7 11 0x10ba5893979230c28325ea0a4deeb503eaa6521074b7f842a858e4bd212542e8a1368faf74792f4247b9f47f9ee858f749a3c8e8f73ea6481a267b8e644c4be8689bdcfa7b4eaec1dc83978c725e2620c9518e44d2f4854a77a186d508951763f92f2f1525d92f133e825c3489091ce6c74ad0c1765e0ee4bd0d2b0328e12b674bc4cf616a54cbc790a994a551eab))
(k 7 12 0x47d2b1d16a54956358298e641aecab4ac2c358b543c24272968fa9755828506bb2427a8bb31e5aab8588fca45d949585571d8183d52d12b1d2429d859fe2749781aec7f8954b49d8584ac7606ab92a6410a8b22e465ee9f26c28532ab8584b957217f84e562a10f293216131b))))
(br 137
(br 126
(br 85
(k 7 11 0x2044dcf69b09d104f67728a9aa329c96725e5f28e979de92246a20832bc771ca64913392f0ef471ea4e4ed4753525cef373d9f428d12147174184b9ed36c518e4e8a3a6e7348857cdcc725b17448c71eb174194745d3625c91a5e595498ea74eee9)
(br 87
(k 6 10 0xbb0f6a9035936992c6461ec4be32246466b22e9ba982f9eca312e831223da6e6e811ee8b87b9b83a4ee4daed034087b0f67726e8e2144bd06673a4a3a5e9b9ed2e9d1264d84d9f53220d0ac7)
(k 7 13 0x11b1ac9724ca4a3e9b0389d27331d2e073428a29cd125f5189ba8c638ea4e90a628f621442bd5d29741854cdc8fa5c4b52e4eba536b10ee31d06274f61ec6b1dc834f83bc7cc51ee7b49840d394497c9ba0d46b506b468fa106a326c979b81de863ecb48cc0c3da131f3a5021ea8888358a5c9927c9b6384dd0c3b9371f0ce1dcf67d25e28e979dd1f8eba53abb)))
(br 121
(k 7 11 0x12976a6c3a471418e725c4698a5f18a83518739cca9121a9a56968f546a5c49c9527e93d16229d4dac44698a3d8c713a4458e834b8831ee7392e6b1eac551ad44c9465093a6388cbdc54a1c9731cd631c9d11a7693f5153aa93b89b8ee732749b93c968fa4eba536bb)
(br 116
(k 7 10 0x28c508c79689d88a0c8c89d0ab2d9484f9ccc72762285aec1c44ec665231c9d88a16af0c521463c74546528d4b91d2528d5184bcb5371378e994a6a5a811264db1d5e23a85cdc49d0b26d2b2916250936c75d92345cc51f48593945d0f4d8a325d8b1d1174d89762cb556f5)
(br 81
(br 77
(k 5 9 0x22e859ce52873cf4ba39d1a1cf254453b0922e9ba3e45cb1314e62bd02f5)
(k 7 10 0x8d3dc85c7c98a3e7a8b14691f85a243d9528591aa121281855c0e4a1237b9cc44aae728db144d51262884c951a2128d2730b15f1940873c0cf5097819eabb0ed9aa8685a2487903a39258bb16523de366b0f540e86222f712927e9d8bc0e320f6f727294bd503468445ee4fd0c8b9ac5593aa18589d0f540e2f294dc9c892c0d398baad8a83))
(k 7 12 0x27d090ca96a364b58e1eeaf42c3b92f98a36a926d3a1625a953291ef1b1524b8a91ea9ba3aac858775494739d362967746606233450bb2a66a7d2321dd53317ba74f71113607142cda3d5113e8a97690b4e9ec1747d7aa6d5e0a99493b0318e4e89d3ebdc88bd57624e49d061f4a19dd5217d8b0311d25f2d8593662bd55699)))))
(br 143
(br 77
(k 7 11 0x7fa171b0ff43bf4f32127ea8c7f89d23d2188891bfdfa3f50b246ff7488ec24fd22f0b519110ef0b1d2ff79aec0f6fd908c73f49287b99bfdd20fd9ba041bd029d51abc4749d8888f4a48ebfdd21ff2312f5b109484c691cddfa4442349dad9399bc241ee6efd51894c2c87a172111e4ec449bbf5e6b1)
(br 71
(k 7 10 0x24c476127ea8c889fe153238492f1edfa255e64242fbf52642c1e553093f546b5111424ada6efd318fd7990b11d388afd35399bc2442bf546b12164bd1d44428e1725849237f91126f0b7992f1e66b1e68713ae92c474a8dfabb)
(k 7 14 0x24c274ff4a88b24dfab52424dcc79794325f033d87f94c25dfa7f8ff999edd2af0c723a43a75fa1fa90a75e642cfd74aec46606848af7e8216af2a65f030da3ec44e92068590342d2aa310b9e89758976f3948a316ae71e6978d8e93ccfd1524baec749faaf7f90b3fc2c52efd0b57ea4d8e6b)))
(br 149
(br 71
(k 7 10 0x7125e9193a769cea914a7a87f3165a284e74eac42d48eac58e1ceb509b2a5ce2564eb179c4424a74c75421629788bfc25323588c745d2625ebb063ce51ab124b1d50925162f37a858a6c12f4b8eaa62309)
(k 7 13 0x13a0feb194a8c9483d942af2c58e464c54eba42c58e2c49d162c779c4451862a5ce7948f323293c453b0312f25c9ccdc579ea9894262a7288c5d4628cc725c31d1a62ac5e709025d6343888bb286af7491121288ac5e6ff1d22c4c78887392f1b12e9392798ada9d7984ec442e85d8b91b8e91a4453aa309d58bce121e674a840973dc75d2af07b9983dac6860bb5579c45fe9b))
(br 155
(br 71
(k 7 11 0x9c9cf0909ca8e16f70508eebb85bcc3bbf421d525188d474874250b5091706951c2e5a73c9445dfa3b8969177eac50a23aff156475770b50ba454533589d248c3f98b2f8a842a2a28cb17ec5c4554658a5e7ec8e1213651ac4589d251aac5196a2448b1fca355a0616f5)
(br 77
(k 6 7 0x5095eff46c5095e7390f0af40c2deaa325a28d5e2be32162205470b16231547177abf428e322330b5d92925b0f42562f3)
(k 7 10 0x3fc979ef0b1427aaec97823434b164b238491542450ce445c949c9eb4385a8c4661612ef52c612f310a5a8c5558b5214c54b5464751742d5e132ab11a5a98aa31224eabe3215650cc551c2c4b947177abf49185597828dea10aa325d6225d5f177e8af14250d5f1d7f80e69d3b9424548b28deaab1624c8855193a4942ac7542bb08e274813b88aa06660fc7bb9abe16e9)))
(br 77
(k 7 11 0x11b444f315e51bf446d0a479e625a8892655a3e423fc5dbcd2a4251b45d0b51c9451c4ec9cb18894949431e67117f8b10a38babdfae90bb799277e85dbcc2be4251bf4579232ad2aff9284a49d58c4491a16fd125474ee25c4ea3ac78891158887c9452cc29c92f1d57bfdd2129a39ce15647ac64f1118e28cb173c2c3a56212ee955c3deb43)
(k 6 11 0xee88bf40834f94b115a869284508eb115dbdc4ea16152559a5fa7fc949780e24ac74fd58c9c389fb2f0da3e8b17ebde2255c4aa5ec71233892a1172941bdc9292a58b9e16f5)))))))
(br 90
(br 106
(br 119
(br 126
(k 7 12 0x13915225a8923ea9988a324e931b13991c4c1dc3ba0c7d9cc5c4b5120ef2354a821267d9c92f15649c4e931d0fa3489d20c50eb28f13a7d3c88b24c8723d524c45d483988691f6934b179a18a33de632d44c4448c874b8888ee479cc919aca5a0d3e44d4e11b130fa479e55613b2f0fb132268ea5e874988fa1d3723e81a754719)
(k 7 10 0x4b429cee5654339126ff1464bca311eb1919239c828c8f3d10647ac6830308744d4e0ee8d22c8f558969a4a15196b55c0f33d8ea3c4ea464fe16a381c6458a9621ca352c58a5c1dd1611c37a1d2625a8751d1ca495a4653a464812265b65818559473f4e423d5621d4653d2c28cd23c9132d85957126ad07d449535d061418f220c6d44cb5ef11))
(br 137
(br 126
(k 7 10 0x2aca32229f272af2721a6929312d222d75589ba465f519268915e5592d23b4b48d3e51d2f28f1d48d26770af4891140caf4e8892065f5192f3dd264e41f6234b1ae8bc643ccb53e8315e20c871ec77a481de3b4923b1fa5a32234892728ca065a12675232812741d6624753196a2622a7)
(br 132
(k 7 11 0x94c7d03252e70ad889262b47d0d73d9c55e1ec3e95628dae4f0fa0f76735d1b390d74e8d746855db49d3e9cdcf3513a12f40a76cb1922228ca77395e47e4a47c5595e53b5ca59ae9b0b0e707bb69dc73926a74694d40c51e629cb9c4c5ce938695aa9)
(k 6 10 0xe753c2c39e730d12624ca750c6439d2d9489d27c3e8f244cd45d9470b49ca988bdc272a98e94310f3baa52794849c9c8692643aa622087acb5c939af1124f2909d3d92951c5e3303)))
(br 107
(br 126
(k 6 8 0x44c448b84cc6f44cb6230d25e292539ce960f73710288a2446902a751c7c2049b93741a8e2e0af40a0d599788321c8fa8e2319)
(k 7 10 0x294839695f291292a64a86c442a4859530d11e4bc667a42c4bc650e20d1111f0d58817e3a86a4aa913d4190e2053b1951c0c85a0639d1f40c9591d8c9e69639c2be33330a65d8d7232221ad5e839790b073a070d4490d47aa5621f4919298188fa9d372a32573a3481a3f190f22470d44aa54709))
(br 83
(k 7 10 0xa185c642463e8cbf4445124455246452ce649c7dfa1cc9ba56a910b8ca56152938fd2e12285094ac73c3450c641cd128cc7de68711f7fa2247e1212e531cdfa0ab9cc2c44a12fd1cea986ac48c9198593923446903190dea986881232224818fc2c4993721dce8d08f9bd1aa98488cc5c24d122770940c7dfaa3)
(br 143
(k 7 11 0x93126790fd4989381a1c54926126891763d8e638aa50e0f32faec7324cf23cc2f94c4dca679a067b22294a1216eb64269273589372469b97c8190b84c95468f22294881a3c978c92f849031194bbcc9312e73a8eb624e52d2354a162535748e330311d8c8a385c24449118c84994711a5bf69242c48e929ca530325e918a385c264a6b)
(k 7 10 0x222949c424f117ea1681c6439d03358e7518e7445ef2510d1e63bc2e5a1530d21b195090915651c35ce15f090fd42d5e42d2996885d6452ca5099dc34284f242c2852ef3438af285471941cdc8884992f12e7157c266a3dca3207094684babc9312686bcc55d0f038c8969ce25293152e77bc341531d50a22ff08d103192a527091528c92f4b8472ed3d2c64e27a94c351173c0d1f2b))))))
(br 136
(br 119
(br 81
(k 6 10 0x891fab10fa4791234897c050258d14534f58b8f544c58c8daeab089398892c51d54858a852f1b2060e65353181a8a790e709a587928a81296329d)
(br 71
(k 7 11 0x23a96c0d2b2072728a42d8f23232405524650295127203234f8ff0e6c785d2c1e4a98093a0ad3cc0489408a122d4a2464b9ac505268713a793acbc54891a163ca0c933283c9d682f710929679418fd52e062a49d3f47ac7646b1)
(k 7 9 0x58a9c504d20d2c79790921caa9a562972369f13a2c54e3fd2e46d3e20479224694999c40c4a9127320d4e46d3e22c8955b04438834f92610639a7c27e8b1924b09408970e69f12e5952aab2ee848ff8fa4cd2ad)))
(br 137
(br 140
(k 6 10 0x1ecf3404404f34f9013da04978f614a491a42fa065b2912649d5f4f8754bc6c15a9727cb685aac4094a59de625481595fa20469568f350b1c4094a204239e66217ca50f73d9d4fa1d5429d)
(br 115
(k 6 9 0x40a9c4a68a9ca8ca4869a6929a2a727b15a24c9d3e89d44853a8c4f92e4253a7b38cd4304ad498ad55c9c4354e558a75189cd0c29d2a4e9574b3dc2c1f65228d4d2b51d8d87b55849e8b5f4761aa9)
(br 145
(k 6 9 0x28c9ca5c948f74a68a9ca7c9796227ccb27086a0d3e55869525394255a51c2c4c55650c3a91d1d4cb31639595361afd07d94a1a35d56a9)
(k 7 14 0x4a469474a942c09f7b98e4ba0e863f50b33834a3a932524a4fa837988bcd454ca546651e62a5472b2863ce4e1cd52182c72adfa2ac224e6c785a9c1f66a54854a546d28e42ca97b9f6523dc84a8b3512b0b206fd4e8a71317ed1d17559ec22497358fa225ae304b2af294bce4e1aea1ca45667f0d06b4a912c78587d1a44f92631d0e790a758a722bf4353ed2aca25fb2d))))
(br 107
(k 7 12 0xa13d91f032a486c2cfd1523d501859fab3a54949331fa85a0d234787ed8d0b3d5572f2860d2973d847c8d764a43c8a58ca3c85c3506f7071a1839c7d0d858a94b47ac74319338593348d530d47ac42c68a8da52112f74266a3dd018c8ad24b1d14a43563031198da1af721b01548ab1524bc6dfaa3)
(br 83
(br 88
(k 6 9 0x11f4048e894b9e1b430ba86a064acf579c9c9691d7a8399755d4763e4a42ae73414b61b0b11e47e3a1d421d46e786aa47a9310f244cb61a09a9528e3efd)
(k 7 11 0x3f44667e4664e8f232f3129434f38c8f323d532b14394843984718c8e71ff1d5487ac2c4ec64fd40a54498f61271f1272b40d1e4648c9532b79885ca424cab308e31911d39aa41ee327e87a9ce16814a9033cc4788f4188ccacf687143819e623d5617481419548086b23e3243d2798901a189389f7eccca2a3b438f9ccf34b2362a6521318cc0d3a39d4315a8693b192368ba3efd11f9492d86c2d02a3))
(br 143
(br 71
(k 6 10 0x2a481176318ff1eca51d4e6464a923afd49d2c18e8a18e7b2ee6631e46464a93f5272f152738954944b9cf014094aa307e739019a873112633ce4e1cf5b2561647452c35521ecff48dfab1)
(k 7 10 0x7b0fd499e43d9192a526126c77ecbc54a3285897c8c24d8e7fd2dfa950af1fa9713e1cd2f4b18e739fb2fa190d3f6462a4a5bf52613e49cfd4bac5e626a8c9fa4e54b8599c7ec5c449453ce6a2730d4a616e70fa1fab144a5d466b))
(k 7 12 0x71124809e49287ba4e2b9ce7d80aa4808c6389124e47b9472920279146892aa048c8f22330d1127d7b9d439d4620deea50f238871254448f238d25ea434fd80ac44b8a32c484cbe6a08725ebb29434c78c834ab4255fe63bccb1939032072f39c4265e73cd4448f324cf240d6327206102ad29603190ff4a501439ce5291d14b0d58aa51f2b))))))
(br 88
(br 126
(k 7 9 0x28d2d2bc45eb284bd48191d48caca13377aa3c57a06213177aa9c45d1d7a82867947d0606ef26e91a3a8183da5ca884ab1cab9cc8d5e2544b9466b18e4fa0c418812ad125652a7b11726f1d9ca9e5b1312314e47bfe6226e48d8e255ff1d9c847d351d3fc47c8e131f)
(br 121
(k 7 10 0x479745398a49cc58991f20c73a6e8f0baa785ca4538acc2e6e24e8f29cff9584794ea512e53bfe3e4dd1b18ac726e8794b294e6271d13794840d1e53b165628453b162709073a06a75482a66e89d36121ac5366e8f18a8311a62952a71ea349c65240c53c7cac94b2d25a1463d90ec550cdc28e264dd1e1cca553b9e730d)
(br 81
(k 7 12 0x389df4910638ca42172d4769240e52f51131066b9530f9ea5b0123a0c5949ae9ba0c73a3cba18b3d4d51d388ef26e8305dab8ef47cca8fa6c24143094b91f08b5391e86b9d531b047c7d133be064ac8ba53132531f08d4a63e89c8c4754257cdc216a78f8711ac46a9e26e784862a1691c0c316462ad3785abc91a2629c8f8fb9e0214b1f40d1d45c53a2e9bc2c6b88b9c51e42c8d53b9e1b39)
(k 4 5 0x12380cb48693984a84116a91ce12e7))))
(br 82
(br 96
(k 7 9 0x47440c41c2e3b4921644e3a28d138692d566033922640d0b9e8268e28380881c2d272069590b53c4c93bde1b2904a61a83126a77989e8e55927b2980843506af24dee2828ea3cab27b0d14e3cd0e35d4689ca60719)
(br 121
(k 7 9 0x11b8cd24519c44b88d2a519499194752922547132128992912f377a9454a5378c91926f392067186a0c819fe4a48ea530b7a8469038ecae1226ea33de1a1ee83143371c6328f0e24a50d47e1642c718c90b1ea8fc750d4242e8e3194388e8e786ce47aca446a170946626a7)
(k 7 11 0x42485a47010a91ae1224e032f20249bdc474fa12938c05ae0ef4069681a04d6212af10b94a12f51df0341854c0454a5709252808ef4ae130347884a5c8f9ce4491ea98d839d12712374921b0124640e2e4b88973c4c4a6064a457d048980b5c8ca024de1644c22e6f0b7a8d781a0c42dea22438ca60623ee780a3e72a3)))
(br 142
(br 52
(br 81
(k 7 10 0x92a8e4952e73ca449c34a394b4662e3ccfd9b94b4648c9fa97216e735c4c48d2e8b90d958f342d093f66e8321a3050d819371c42358b251531b848ac994ab46dfad7092c24224cafd9b844c9444bf55642636ef)
(k 7 10 0x25c639ff1f2b231cab97bbc4a92e8d89555b5c63a6e46d373d8ab31e3252d1b31c25cf737a4c4c86839cc791a7c970e731cd6938989f1377ea5d06f30c54987fa847ea4d5e1223f527135592935c3f69294c4d3ec1))
(br 70
(br 81
(k 6 8 0xd70dea73bc3e88f4394748dae3108927279ac83cd653991bd494a265442c9132547894c0c92c25ae24a5521d4ee70d63bcfa2a43d696890a0a3e2e53964be93)
(k 7 12 0x24639cba39d2381885a06a94a88912352e06a943c948fa6e978c72ac93899234dd1914b0a7238fa068744e4a2250311b31e268fa4d2a08fac9e49cab2897abf4418739ea426563d4e79bd2c8f9ce919272f478739fe49d2d4e3d49cb9c63a324be529389bcc4dc81c4d56c1))
(k 7 11 0x2849339c818919cf0924697a96acc0cd62250f25049c4d564e5fec110377a6e50d3735c7f9271fa591f23f2346448cee57cde5e4653712e63c7c8c957031399ba32af12f5598e8da4e26fd0974dd0613785a32a124e4bc0c81a12e7478ff0879aeb27fa8443d099ab9c1fec59e90d3fd0e935389f25c8c9829ca848ca4c1cd4e4b9269cb9e26f3)))
(br 148
(br 70
(br 96
(k 5 6 0x10d4051310389aac3de1a1c4898091347caca3c89a96acb5e06a3)
(br 81
(k 7 10 0x23ca70b25f2068088dd54aad36121a496965ea5d0fa434d225f1f296e740e121032f7a9c4ac885c0c9339e0240c8994e9321ae78490342d1320685a274d12640c35eb392165146918a85c263e4044794f0949884a171f35c8f10ea7739194c485a87591ae85c260644c89d0c3585947c2deb25)
(k 6 8 0x7ba3e3dd09738952328781843c2deb25109479093d54e1268323e5e435ee18e9727c3164a2fa4c831ea1ce5f49a9e26f3)))
(k 7 10 0x1ac80a54f723e73919818819039ec2deb252ba96824ca72ecf606126f786b049e89727e263d450e1a9727d0640ce73d51e10d62a4c21e1ae710304f73c4d8a4dce718b4b85bd54ef307b9cf131cf0d7a873c266a11e53a4caf24a11583038c8af272e71cf1f25a7a8a1a1aaf2969cbd66e831097389b8e7abce5037aa3c57a068488fa1b397aa9e16a3))
(br 70
(br 160
(k 7 11 0x4050d49a0626f0b48deaa30c522efd51937608d73bd0d569a43cd034e5593de1a22ef53bd0d7e8a30ee28e3e81ab440e4e23e46fd809e4928a33de1a24a8f1fe97ab43ea16a380aa49198248dfa799462b4c13cc85a0286a8e3e404fd1def7498fd24679a1c27efd4ea8e0719)
(k 7 10 0x23e96c4c8fa27310e7569827e8fd448e711e51c7c4095673c4e722b473a8c8fa3d5301055b060226e8dab441b0451c7c2055a778589ba1f1f24de7190ef56897cacef1e67ec4d2628c92a9c92891c9546d71ae53a4a1f5e656c4dcf09))
(k 7 11 0x11777a4a89d648991392ce43f6b20e747ab4a31471f06ba8cad9187d9685798aad73c4e730115e28ca5a72ad8089dab41f491569dc20ca99ad5a51abe1647c9379c640e285a9cef5691925e56cad133bd264e49ba2644daf2f13789bf4928a735e72a35783cc4ea8e4aa715a49546d70fa1f5e618c713cd3956c4dcf09))))))))
(br 115
(br 88
(br 121
(br 134
(k 7 10 0x4b9c451c4c959232831f1872b388a322cf714645a567f18639b1e6e8f04bd0d4f89840ca4a198b239b9390d24a6ba9cb1c3494a3fa5e56832524dd165b541398a28613fcdc11e82a39c84193938cac95c4d2e1233ad044de820bac5989e5529b04f85a062949b0a59ca528d0ba4c43cd667294b15162368f8ac95e569b4b88b21c8da06a29cd52a7)
(k 7 11 0x9520c9b11aa714b0b094a0d2e42c835189d4ad3653c4c90a5a4e8c709b29cba4f50329859210a33294f2989bd44a54e48e6e5450b0794d8c746cc49eaca274c7a6a86270914e91a4e24e4dd0d3a20c2743f92b6547c9c47aa451e36949294ea6e5624e858971e53623d534d2b42a68a2543cd15369d8f8a331c639b463ab44ad369d4b62711))
(br 106
(k 7 11 0x13626d071502758e4f93190d0d062852d48498c553713137479431434dd470b41885a6ea32162a4971e4c7431423cc4d370d22225a5592d51c46262568310b41b5c94c4e1b03029aa785a8c3ca6e3e13a8313e1e48351ab4a711f3ca6e264dc4a5ae236735393748d1ea91393ca6e1b09)
(br 136
(br 86
(k 6 8 0xa1106899274ae0231e926910614296c4d2b3fa641428326e2644c34c36062ce87a8c4191ec7809e426e3e26c98cd62709)
(br 134
(k 7 10 0x95a0c8f0f5948830f4799c9c4899ae35c4fd0c994191f2074f2075b1872b50d1f272069683d546a79f8428f28f20699a0885113509044b50650a96730b08b9c8da1234b9d49d478790da9721652ce5469b098a154e1a531274a0a951ea9)
(k 7 11 0x8b3d4a311631d0653a1498a5645454cac7a25693bd4f2212c70e6a932a3c4192b3fa4e1471f8591b236a34d9b495863a0c9b147038985914e4dd0c13653d0e52639ac28e5255b5c42ece45a3e032d1864a53623c4a5064dbd65625454c2451a6e3e20c9b286269d)))
(br 86
(k 7 10 0x44c4e5061073989bdc26c21679aca0d039cc3431c971fe8648d2724f2fac8974c84bb151f23c2474d34886caca5c8d27acd0cf231c47945519248691fa28aa799cc0491a3697889a3e91a342629791a6c8fc2e9a26f2314691b5c988a36bc4e6b09)
(br 141
(k 6 8 0x9bc35469b09b3193786a3c6b88690d549ccadb0d4e26e8fa6c868da44d0d46a9c9ab5d462171f26e91c351f09)
(br 81
(k 7 10 0x1030792e8a12531f36853c7c51537b6c4d1b0925a4b54a20c8f294ba50c409570b3692342d1347d1b01037a9c8f549598587f22e9b0810826bacc2cda47c8f9bc8bd64ab94e45d1f08936a9d1384ca51a23485cb485a2e8fd054b0d2022870147846a3d018f8831c5491521073147d1b0926a5490f46c05ae40446c2480903214a9849942953541c56272f)
(k 5 6 0x40c8aa26f515611a8f31e4615961a3c89aacbb01)))))))
(br 96
(br 128
(br 118
(k 6 8 0x24f1143c6391e1e55a0e6c5538794bd5211b2923c46cd4a951c7c518a728cca23ea318aa7398939f4c528e56d0d5713)
(k 7 10 0x20ce642d1f47a8c6b8a347aa43147d89aac48e262a63e1755911f2385a649e91a11a8f27b434be3211b131531f11e8fa421ae5b0ba68ab0ab31e7214f3939c642351ea99aa948c8629969a3165a44cd723c4dd0646487a27356b90347a8c90a5e4787d89aad1b2907d89856c9d1e12ad712aa32162ea9ca91520fe992a5467d948a7112568b218c9a9dcfb13559132aca51064a94a47ab58f11))
(br 129
(k 7 12 0x12944427a949130b51894b150b538a712aaf11aa36bc9415262a9e522bdab2b2826b9414795610211f2b50cd74c8a346d653d948af1468f146d76ac641023d926af11a1948d6ba8c62a86a79488eaa424e32af232a36a88ca9c8ed843b8775491d4a4a762d2c8891d8c9655713)
(br 133
(k 7 10 0x4e44a4d551c7c41947132424446ac763e28c5298a9c9528b29ea194f50c6e50d37279ce32a71294d5462b42b53e638a59bc651e1aa7b0d69f272a389bdc2644088f31cd6a5968a52644798e29557491234c8c752ce63a28c93c4c47b1e22f5)
(br 123
(k 7 10 0x7d7aa4b110d6888f30d6c746e3223281568d5549310d53d906a11114655a6b4f89192613f23a1a0c4d5114088c9527d948911f476a85aa7b578a8a6a8cd4c9f286a28ed236a28308d399aa50cf7392a54713)
(k 6 9 0x51c4c1aaa98e83563aa98ca9c2b4a32a63e4a52b10e8da53195384f94e7524e2868f1b14653ca4c789c4455896a949694b3518e0a19c9fc26672c555c76262ac3e82255713a19fc0fb1355c9e22f5)))))
(br 97
(br 83
(k 7 9 0x4cc951123e92a2211b2110256d1aa38dc244ca222969aab511a189524488aa44650246a8e3f011195189d28c5191f193164a12a4ad3b1988c0cad88725ca911aa38689d2574313b1923e2548795aa6222a64653a86d0e1e21aa9314958a3a7c6606f3)
(k 7 12 0x294f326a0fac780a1286ab444486bcd4a010f358ca72815789963c055b2b0f34590d518f33b84cc04f35490910963a1ca356c7c314f25192a3cd114044661222e032f2023f8c73891a6b143889118ca5411b4d22b3986a028fa864248fc05038ca8d4a4444453b0322a8c8999283cc7c928da3f8f3276388d40d1f51c0446a322066a8fc255a8f))
(br 98
(br 86
(k 6 10 0x20c8f079899e69b7bc6410e918c8f30109125dee1567980a3444dee8685d24c639524b8f3238090d29624d2397c06829909ba37138c8ab8188993b41bde1a2468723f2f26a97c4e02ed)
(k 7 10 0x40cab09b1ed197bc6c4984dbde363b41ce26972751b53880a548dc84818d780cbc819524b98f1355a642271d0999b9ee4a6270d4d88e94b94bd417499acc642763b0305d2663a94c3c958a927c4c28a874e91354c354ef3))
(br 86
(k 7 12 0x3dd2b47c21a88a3dee12f1f24a8f80d0c4451ef30fe44535287013baac466464ae222234323211e812666e0f28126687238092f2344565ed584876c3515444469da88c65ee2864e93e0c30946cd445612d51ee0992a8d34380c46268310b47c4a92747cf34312a297433cc8c1e491a1c4e0211529a3713849354450b20c859191e66a88c4c4e6320f3438888f1323cd0e021a499464a18ac8dee9b)
(k 6 8 0x142831423da6c0a6a14da6485909123a1a12838984a90d4c9110c634c8d42f74db5407385a5480a64d54d83f91a7720c9b35626ab))))))
(br 85
(br 137
(br 150
(br 96
(k 7 13 0x4747ebb4a8a032f11a9a902528fd7691d4a456cd4a53b4ae4a4ed3bcdc0ba88d2d537795a1f4c5435022843ea62731fa8cc0d222348174c5c27ced419352f83713d36216d54d511b6894bb5232709793eba9ca4e4d4d51131d11280c46da26a94c048ebd52218b1d4a5d2c71121ccc51de6d4c9291da7b27d0b408ed3552210b36a0c368e6912054aa7)
(br 99
(k 7 10 0x8895a1fc44a4ab39cdab43132284ef2f127889431f4c5979234bc62cd51156c04234c597bd41d26944498b552a4455a06956a0c3ca9c4a91ae95893524688c340e665a692324e3ac522e2476717eca45d2fa8ba532fd)
(br 93
(k 7 11 0x1aa74a2425e86748be222ef6b8fd1ae8d4185f076bf52e2ab5c9a92f50ce994a22ef3ea64889aa50cd74c9d2354fd3a4779ae2fa8c409da889ee964c4d73a5629511d3b5115185f22eef35d3274a84859aa48d62265011d2fd9a82f9df271431735e22ad)
(k 7 10 0x2849f93e81a0c3a5fa81c5cd71fa3f4e98b9aeaf03a62efd5391111ae94d9234455a971622c5d22c445d1a3d562e9162ad1ea6b95345c591954e994b87ea54891269aa34272ef8b92e24d356ba648b93f27281c5d066bac47ebb546c5))))
(br 140
(k 7 13 0x15a76c0497bf46a8979fa9912a4eb558e2a49b609f4d722e2b4a597863cbdaa4be0218f2f22eed0c797c75fa930d529616a104eb561214ac1809231524dcde45d2631d3791c748bbb5faaf12a264ad1f4b645cc74e83e9ae5b8082867ec785c44182a71599faa6a5c5e3a304d594824d825b2762303)
(br 135
(k 5 7 0x26c8e9daa92846a897b0602af182748c118ae98ebd4494c1183318e92535453b065303)
(br 145
(br 80
(k 5 7 0x18f0b060c9e2223ac128e724553974bd45882f8ceb14455a2c54709)
(br 122
(k 5 8 0x3cc356262a6420d6212e992728d62a8c4a93211a9d25d6225d8ae912745d064d4ee1e536c1)
(k 7 11 0xa912f858a55692f425aa74b1c97b044c95a18f096a862c25d23a4c57e92f42692931320ef01608275063ec25aa5b441895264ee511124c952657eabc255aa978752730b0eb2f2c6da7490b132518c742d2b6d10644850dfac74a95a4f3a4a235c7d4344a90d4c95a20c7721a9b6093ce93c8892644c5fa779434be16c708954a1677ac4cb11)))
(k 7 13 0x10b0998e87d6a9dafd0ad858d57eb1c76a6a132ed7eb04424812965e9a9aa356527686ac2460c044a9066a87d9a8449edda31490a7295bebf4a23a4d5044a666a255aa2245d9525d8e9dafd32abc2b4e915a51881296174d84a848aa724e5462c53518aa4a731d7e81ed2f3ecd490a731d6091545c7e8fa18f4b25d1b35292234c1aca665262a9088d9cc7462921be9215453946ca5d2f5)))))
(br 119
(br 145
(br 88
(k 6 9 0x152458ad4bbf4638d731e2a31e3a454e97fa84459ae1a5317e8ad11e5b1fa569a6031108f93834a3d2f0313a4b92725c9d8889d132977e9110d23cbf546f5)
(br 99
(k 6 10 0xa112b111dc4452a90c6c222a4b54993bcbc9295a60bfc4452a5247d4b65e14b2d445821214ccb51156c0446e769684e8551a52b434c622fd1658e91b475fae9)
(k 7 11 0x57152770238af114eab413b111ddfa81b545292a40d228f26e4b52244552e922ea324e4b95225d5a50c45a544e9164bcbc7e8209dcf54e92f214c8a925c8ebf50b748d71ae4ba6481a3546c5088c849e9e64e2844f65a88bf44ca22f58b82444f8b91193c844460240e7a793a4ae4dd4711a4588d39a5e5d0d588a7a2648d809e48b88d7eba4eec1)))
(br 140
(k 7 10 0x9aab4e947416e23010ba498c324cd58b8938e8265865b24e97a7622fd1d26091b142c1354953a6a645d4624a748a531daa690c75691e2ae8b2a5aa2a5d277139459525392f2558f1161c2c4192a29e7e2564f03)
(br 150
(k 7 11 0x890934cb163a888449374caec3c9124cb0428d32c50976288d60ba62efd132609464be23010fd354a38e8609e49528e23030995d982223436384493c3549e91099a19cc4695a35d434caee423549ba3cc515a6aa445693235e22bb272458771aa8b6186a8892646988d0ce6c74a82066aad3040e6c59aa641ce42d52ce1aebb3044a912c7a1c44f2204690d2408f434a94a68a53567a929427ac5d470b)
(br 160
(k 7 12 0x24c748b13a4d249879265eb1740440480d0cf211ec30ea3686d1a47956d0d623f62e163018dc444c98623661c85154743a8fa56c44f2284b1869a198711588c32c6a1c6c52952499431d15b1174bfc2848d609434c856c55214748e8fa4051556c44f226436c4488ab562234a50a946c942a4a53b9431d15235d7711748f50a57ac5d470b22215b2f8aa3a51893c444192747c756303)
(k 7 10 0x61ba63aff11d3c822e3b4323ac374c2c31485ba50642e861d3096190122e8ebf4235d30934cec2962a0a39cd64e92963a45420dd31d7f820d62ad11d41ba40deb18ea8e12a11615340d2b15184798ab184bf62e1599ca64c10812962a9ca8e16f5)))))
(br 107
(br 88
(k 6 8 0x28c4eba42258a20daa74abc43d5b110a39695e4352d10f48d36859b6230112e1233cb1487a128d518972562226c8d13b172869192346c3c1bc81103234ec2dd2f5)
(k 7 13 0x4cc044abf41ab1914623c896aaa492a361228c9980c8c7a89b974889eaa31ea957ec5c242992e8d5444f2222a11029d10627a65d23d52d205110993a5eb234ac2c7692e5488da1620e5e4bc97918a934927012168793a43d2ef54c95a1eb59153170d23d5474c895378f52bd192e91749c748ea368bbb5fa21e8bbd449813cd323809177aa641a5fa43deb1d3b546c5))
(br 83
(br 116
(k 6 10 0x9bbf411a932863212e8d315ea0ce39bd423682930977acddfb170c57ac3c0e6f59b98a0f240bd53a488929372963af560c2c1334139825d861e63a99296922948d4988d508c742e22ff)
(br 88
(k 5 6 0x21b113d4a1c0c8892d4ddfa6aa2c88911809eac7)
(k 7 12 0x3d460c7440d5a609faed202768768998eb15fa31e2242c3a89962c75114049aa3a42e231960d2c6a9fa46e9e354fd46e6e0e70ba18ad1424990b398f54e87324d2e99628792864f1fe85ce4222f599926a1c9c3f4ff42d1bad84363af59ba86736093745d0b524265fb2d13244a1b111fa87bd5872109d8c8fd3b919819ea3f50b1fb3711145dfa85c658e26430dda133198ebf58a95)))
(br 77
(br 155
(k 6 9 0xad1dafd15a4b4f57e90d6ab1c6a9da4750146696c115a475fa6aa5a579ea951fa569322b4d511d2e879265da91bf58e4b446dda91c04ff13252bd583211fa50885a46d55790b12f1748deab1)
(k 7 12 0xb14455a6ac2492bfc2232747894a8258b152d44637011494964646c3b92e63c8dfee909548487a167fba4808a3bf490c06463a5fe3d5213a61ec13b92d4446a95b233fd0f4b8a14440ba528f31d0f31160bd64e42d0d222f525a7aa2301202919018591193c84859fe2bc91a172d80919889ea952462470d475117fba58f43))
(br 71
(br 155
(k 7 10 0x18c85a0284c8c296121fc3cb160285b0c3551d4d434ac48da2eed7e848c2e032d042c8da6ac46288dce4e958c76122c492a4286a3ae97fa8449c4b9768d1395198274b14265766289758bf64625c7f1d3351823a52ec51764bbf62e3a4a311551ac48a93951b0c9c852ce54674b04589467487761aee16f5)
(k 6 9 0x4bc7918a549763cc0448d76952468581da8cb1818777fd5c44602455ea446067fa5c4a6025092188841a0279254b181880c8c4049558c45eb27))
(br 122
(k 7 9 0x2758b2f09cb164685931315258ba8c9a8693163a0818ba8d6243491a168bb1532fd10b45d3242d4a1d462a649ca963ac121a8a8773161e116c311c0a6a52658677858792744f13a279ec40a8c519cc62c562ee9)
(k 7 13 0x3fc5c8b24e8b9177ecb4609d20c545ba61245c2c517237e91748d465720245d237eb1c4e84ea4252dfa97b1532264ed2ec80a1286b1d5a14a4c53b093f43cc35aa45c91c05822946a94a9d13246a3a8b8bb85bf44ebfdd2770263158ca74952c5aa609013f4575399fc2d4618b173f428c8f0b14a14c8eff74abc2b45dba5fe15948e3aa3056c2c8d5888d8eba612a1))))))))
(br 80
(br 88
(br 145
(br 119
(k 6 9 0x478e94e9fe40daa97222c703ca3d3a9b10b908c73fd038e8749b49d8a8c723ca492ad518e6d14574a76228b0a2ab49d888551a62a15d7bc4434c551d859117a89cc549c9ab1d1aa4ec4606a3)
(br 77
(k 7 11 0x4e425ca58ea1a0f3494ec444267246d0d27622a31168d9fe1d46d86a64479154250223d762043ca1d3a0c6794bab423aff23c3aa7692424ff434a285325e866ba750625a971464bc3429a8a9d89ba41e4815195e3fd0d4b88e9e53ad5)
(k 7 10 0x43c2c938d645c971ee4358a4e51a5f51c4c42cc5a488591abb4a8868555d90d475470b1468d06951b166e8f11e4248d91ec551b5c479e65684e98f134ddd21d2869ab130692054656cdc749aad7858d74e4ad18e9921a63ba51a28c63bcc4b90963ab58a83)))
(br 135
(k 7 11 0x978ec4c88911216d557b5ca71e60aa6291a6aa1af353a2c568acc34ff7990922a8ea748ec34869378ebfdd22762226e6bd0d0b6aa0c4e9324455a50c3fe868344dd215a9779a6c62884a0440ab30d798f512d9bd661642daa274d5207478e89d1ea7bd0c8fc2e22a3)
(br 155
(br 127
(k 5 7 0x8ad0c50d36d53a4a19154749cc35aa17393c344b9df1d74a0c1fc5da729b3161a2ec4da5e3af3)
(br 132
(k 7 9 0x12f27a86ce4e911b7491b44e730b10a8da4246e7286bcc518e9102a33f889ab4a34d88308337a8dde3a51b1d2518c789ce61613f31cff1379d340da3291b4d11a36ce54679828cde52c2c3d90625c4e91a6f51bbdd31d)
(k 7 12 0x83011b618eba5ea242f5475e71309d0ad9c9d2811d2a58a852d24225e64c9ab59176519122eca33794ae91de3794b398ec2c6a959296720833fc5c5194e4786f2948141c2dd24b51b01b5326aa5cbb214ff2111b85a8251ca5a8ba4858c762822d8a4d97c7fa39590be7f4c50225c7f52ce5e70d)))
(k 7 10 0x1aa83958acba62717086c5dd2f511d47a1a49dab031274794e8f841b1e2628229e8ee91134d98b5986bcc8e890b5626265ea1bca510627f3989d661b0b2263cc90bdd0620d130a7869aa4351f030c795a26f393899a870d06d748f7130978d889bdc9786bcd3629c9f9aa63c4e1711))))
(br 93
(br 118
(k 6 10 0x44c7b88d81a3c4684793af7434ff4d82346992a3cff43553230998a82a52a7bc95fe26426dee89bce1b3711a979379290d8889bc349bc4de719)
(br 136
(k 7 9 0x1d24ca8a8f28e4da4e27f1385c34a1a5624ef31330b89889c2ddec72264d8f50ea9b2a51e26c671454da3c85a053a13685a4ee915293a171386847c2c0c634d0dee9b63c8c44d237b8f747885bde1a42c409326d16540ab58e1ec7b98f0b12a899d219c8f13f89a867b7b9d53b19)
(br 142
(k 7 11 0x23c74b1c7993774bfc4a91f44c47cdde611eff6090b2129d4344788f37a8f371138698e60884c649b1ae9bc2d1f2309b8f88f9bbfdd27512a2551379854a324de13254e54628c95434ff60a34858d74dd2340d1e6387492189c8c74836bceb33786879cddfe99)
(k 6 9 0x1210f754c341de9ba8e163cc4794725305ef1908124b3731e167f82fa6c46a0c42cf37b87f26c7bc2dd2758691f03ea0def371ee9b2167fbbe2a1ae9b98f0b3fc1d29b91c369a99))))
(br 96
(br 106
(k 7 11 0x3fd03042c2e5a1df0b3fc994694326c7fd2c87c9ddb212162544d9532b47dfe42c91aa6071d0f24490f8e8859df0396889aa426e26f776c44a083ca1503b4891a6f311ef415484f4f73794a7fcde730d25a23aa718e20c8b53c2c54c35e628c475238fa4e6b3be0719)
(br 118
(k 5 9 0x899137bc6c54d2381a3c43850536f79285253653cad3747e42ff08540ed21377bd05530d)
(k 7 11 0x1211464798f192422a5ee595d30d3fc536422bb0b40e320a362d061a99113638c743c4798f0b0efa6bfe4206140c40e7b4185a3c85b1e323a5370837b84193c8574d061aa50e90fa62a6491a341ae3274a961a14b0b18a1bd0d8c91f35e47034788ca470d42d8e06b8f91f478a5495372314e48537377fc7429c53bcc35e32898296469b28ddef78d87bd9491a261a7f9133bc26d0b77c8c1ee6152c658f11)))
(br 98
(k 7 10 0x146ad0a3468a38689b2467fa5d5a9908f18e4e51aa7798a949484a728d5189707986a8d331d11d5392523719237137b891a3e0647457848d0e7bd0553257f84cc3cb484d906ad3ceb3370ad21434a3d53414661aed)
(k 7 10 0x26c11388bdd369909b4cba40991a6469b7bb5435477a26a5859fe4cc2750b8cc4e222641de427ba26a503cc2d023bcd3110fa0d2f73a4ee264f2d5918992468a923869433bdfed50f791a4e26469a19650d2f78c8f777c4506ad)))))
(br 135
(br 88
(br 65
(br 116
(k 7 11 0x2868598aa314648d2e26e9779cb4628a549ca0ab3438693d84a14958f7354ff1369da1c449688ea5c8ba3a85a8e6e28297294a0a145190a8d8687ba6e6bd0d2742c8ea3479a2e45e5693a469b4ebd445c86ca4ffa8896c449bc74ffa18ff6289bc7616af)
(k 7 12 0xff217031a4949033d53a25cc58988d315ae0f5ae9747a9c48593562a166e18a6bca49d4c89d4dd5b2f0f5a1811d5aff0b2424849ea7923a76564a5af112861744bd0c42cc4c59b89dcdc26eb3438689721453bd626f30d784888d0ce244c51a86d73fa16d5))
(br 70
(k 7 10 0x1d2f50e914af34b95b4054612ea3899ac56909246f57488540c74bd546d7085c6ce91293a6ba9391d4a4e94bbce3e2648693ae97aa6c2025553584a1a858d8205eaa3748a921a8b21a85102f512986c0de6a7)
(br 75
(k 7 12 0x919e70d1b4d524649e229aab43ce4e54a5474a36195e71315a749aa1cde62067b28c9e8a322e3a892067a9cc74a870d388889d247dab1d1d26ac35520e71b0e6e962a9c0e26ac46869a81c646e9206d511d0e9969b4ada1c44e619481354a71099aab42b48591b1546d70f51c5e609da19e67b12d36a8e220714ea7a86a3a3d14e4750d38d044acb5d248c919e72d0738d9fe4253a1cc633cc455a9b)
(k 6 9 0xa921a8e98a4be6aa3113519ac474ada188dc8d8ad710a1ce22435e6444628c518b2d4350af34590315281a224d084cf6363ce1a8551a9c8d886a3b1f24e4ebd5e61466d2b4958878fa76229b))))
(br 96
(br 65
(k 7 9 0x14eed1377686bc0d463b54e1aea50ed428e952a9caf2912d94862ca5da516224b5ea35c6ba8c85a9e068113228ca7948998e90350481ca54a14142a9caf11d5054f0376c342be962bca74284ac6485a8e06d5)
(k 7 13 0xed2a6269f0691e6818890d205da474ed0f388bfd529b1aa1ab1121a809a5521daa0c3489b546ab5e06a326a8e91b3fe221ff2144454a063b8ff42c04a2a422a6830d76a9c4391f4f86ba5686a3e899e729464e925a434f23ce3274ab5360d754c7c898baab2a5ca4d56bc0d468d))
(br 97
(br 83
(k 7 11 0x1113cdea9d21476a22465aaaf14a4353210a9951840bb51b1528cbcca1a3254c44d54aa5c1db1f216363b50321462bd5e61da95102ad15a76aa4389522970b49e3e17485a1a76227908fa067aa6485928858d84ec85e64d51d4a4ed2524364b0313592bd44a4ed86a15460a325ca926c7c2664247e12264a986a15aa8d)
(k 6 10 0x1aaa943a342762225daa12ef312e42b566e2748488c974f729494a32959bb555e22e43abc6293a23284b548cbb4a557cdd5a83))
(br 81
(k 6 9 0x1e6948f386bb4818d64d91d3b5ae4b92926af507ac36829a9da8553a643a509918859a9214351976898a15033d4429d24ed948e9033ce5276c354e8d)
(k 7 10 0xf33a48d9e6990399dd32970739a8ff0733bcd53223497a65da0d27924274a343c8859e53235c7fa5d1b3529225cf38fbb536ad10625d03398ff11aa1cd44689923686ed568409534c9cd138d8ff4a47a9437fc75d242c991ea4cd051d08e9de32ed2963a87a9d341409031ea81a74854ca0c22674a0d223a5168d79a9c769d2af)))))
(br 140
(br 75
(br 93
(k 7 12 0x2348191f40e471d24e8b93b8f91f91a06d50ee57bb4769024798e6ac446aa2624d031ee8193789abdae7790647a64425019a8f320680c8d354c834b1e2220d133cc8f434919e6c7768236468fc2448e3f036aab4479363a479c3445d1f48d5e3bd26fd0754d9df1111f6a90e4ac0ef6444206396a8ea3ccd540a54790ea3cdaae93b87e9e6931d27eabd0328a929433cc7b1d3453ac46269d)
(br 97
(k 7 10 0xfd6aa544a90d11a4ccddd24dc4366ee90757ea55aaa9132255aa23b0974a943ccd526ee952a0c1da889c4d2405034a9d28f132265aa11f8e9dafd444f20654cb148fa068d51879c0c7691f8ebf43b4e24ec452a14b1111d8fc248ebf5d2a7)
(k 7 10 0x23e46c8d350774d5e69192384b5484a0279a94798fd9da3eed165246ed0e676cedfa7983c90f2344d2580c4492824d22ed7e91d3f5d223afd40d3224c23dfaed1233b84e8cafd49a06995487eba55e20335226819262027740c9391a6431d1b8091f21c93126997ebb55ac5)))
(br 70
(br 93
(k 7 10 0x63ab4ef146d713a569dc3b8c14d899778ed478fd1da99216d551820d3785a033556cb49097d5193b40a6a2aaa2b54135473713731cd57ea550191c7c202c1212d53c8ef1ab1f253014a88bbbc84a02d7518d54c4569aa639f4d78987ebbc97a46d74ac949e7137ba4c354aca3d0e226d556889a1d3a1bd1f48c8745c9491f91b5d4703)
(br 96
(k 7 11 0xa51fa79a6a0e701529527721a9a9352032310e404eec35484d863a2c9b26c2c94c054a4a44de1680a944debaa2c8d471f1137b88f9aea32a5fa23c54ca6029306aa1c93548935291d22e6bca48fa2f0b21d4703)
(br 97
(k 7 10 0x46c76cdc3bd264dc878f843b5606a325a48d358f8fd47ddac71466389122cee206d5212e977891274ad3a44eb550642d0928c81a751ea5252868876a828e3f374a49d216d57788dc2c86a1cd51aaef084a1ad522e3f373baa44dd52244a39687ec6c7ec9c7ec5d2642c8ebb49ba3663a44a5a743569674aa4a586f5491d24526a38f843a744ea1a43437a763a94a8e06a7)
(k 6 10 0x99122f312284ba49c92609137c94ac9230b81a8c1ef433ce6e1ef35506365391b498731a49340d46ad0e9849e60e70b07385cd53b216426663a6463f50b39c7d5ac7))))
(br 87
(k 7 12 0x18274a5476cdc7687ba6ee9206c152c347488bc0d82445232222b4a391bdc3dd5a7ec5e8a3dced0f760a961a216c115d435832918228674c2d5b35097bdd5aed9ba04444c11dafd4a84fc5d2f4044fbdc13e617b86980c4450deeed56b1c28cf7123a1a5eed5683da26f78891d3b5037e844e2281295d29d0454d254497c550230ab421d132626bcbce93092f8a8e95da761222e9d7e889a1d1735e06d5)
(br 93
(k 7 12 0x40c7d1aa4c90b4dcd24dd0295276499031ee80cd532226a191f011024790f651370d11e404d24cb1e224ec9d8f788b1d0d769036aab4749023f5da425aa3dd252528eba42663a44ddafd25e7eb55263f4812269914f48daed5818254e993d0d2b18f13165818773a616ef10b778ee2870b27e7b89bde229d)
(br 86
(k 7 11 0x13727424d034ea64ed132529da354a5a4e7b8bb114eb0c165a2a06223dd014dd0d52b0479877918809dc798ee819a9096a93b7684e984710b63cd3b2265b4f88f439e41374323ce9a29134ee62810f24e8aa990b29e64e4ece60be8f309a622c7)
(k 7 11 0x813b4498fd3a50291049c75fa79a1624451c7606990871e53a1dc4a62286c9cf71326a9d3371e674a4488a754ac30ea6a8751fa81a1642d1340e3ac54c86a9030b21c9913207d85ca5026ac0d461aa2dc2c88bdc4451e4b496c44e7010ee7b8f749c342b8d78594335e3a14f3d868a36ac0d4ac1))))))
(br 75
(br 150
(br 88
(br 126
(k 7 10 0x23c3490a832421cc553c86da8a9c3c91d9091da891388a248ba3e46c8329e2635431deb352271144881a470147c45d1153c4cf36924645c40e4e8bc354e1e70d9b88690263d9c63a1b5189d6410653a071126f178691d8f840cdd0d0d653b1e27391512050d31e262ce63c4e3a4353707aa361a638839bd462ee9)
(k 7 13 0x1270839b8a746889c7d374dc349589ba468f26c91a0dd24c62228679a6c2962e7992750e22838691b2b412b5194ba486bcc43506569371189bdc898a8c4de611a26ece18e8da8c4c48d1b0d74bd46ba267a92b35c56c4ea223e8f3d479c351a0a78fbcc8691f112b46bb564e4352f2b58b0325e13669296360a59ca8c8508f4698a990f234ab6461af3b2273527623d172726e2301))
(br 86
(k 6 11 0x10143448e1ac71233c9d2c510d3f6b2499e64345163ec51fa4bd4d80b1e4645463bf463c066a99202a51654544c91334c058f112223ce1a47e06d5)
(k 7 12 0x1fa74a044e54674a34749033f62e46c8ba36fd40d1376889bf5038ea643550d41895478e920286a34769d206551a431f3a532fd0fd3c9d20caa31fb213a532c553b0c265fa204e962abc799d23a431cd2fd8e88f31c8188893c44f318efd7688fbf43f63f036a8949e691c34d52a24461b13206809137e9294461a6ab5c8f0d5215fa8308151bbd32bb)))
(br 88
(br 137
(k 7 10 0x235d27e99c4e5fa568f574d0c3d66e8fbcc3d4811966e222831e63a4a69b4e883639212434d4c61b671fa798d257d44215fa21a6b25e834c8fd434a4a8b1128aa4bd441a6441a148699dd20fd428e28326de675)
(br 98
(k 6 9 0x84ba41c51efd1d23f50d519095693480a1a3bd1f7e845a3cd784a14af14647a5e3bdfb031324344bd064dcdc4c8f284a828f7e87ec25d2f5)
(br 163
(k 6 10 0xfd4a50d1fad52224750d519023990d6a8853552a0e70956b5c84a021aa697e90d1d48fa1a435aa8b88827895524a6e97a95e9b)
(br 119
(k 6 10 0x4048ebf47fa0214c8ec7dfa690833fe2a4bd390a635c6e02505fa85146134694184151469a4834a0e621a46391ead80898d05fb1104da76221a481275faf513135d67298d6115476929eb550703)
(k 7 11 0x45a2e692bc519d2f508b8088695b0188a0621a7521a8b7aa3c3dd1738874bd5114d880c448bbd50347cac404fd524809fa8342886b5441bf55e1fa3f506e97acdc4594a399ea28c6322d0a43488a1aa912a80bf4d23550d1d2ff3d486c043552a80bf4d64450d1fe74bf5014dc7c4295e7aa223a61a24ed58191b43602d7)))))
(br 93
(k 7 11 0x18e6abf43390a79c4c205fa3f5aaaf0fd4091f11394bd50346a8c4688323c9b88847cc69b799097e8f71ee89424479ae4d9098f9e5aa0fda09c4791414dc4426e22811ae15d36d574a746aa1a468ff355fa1fa6528b0d8991e202819c48d6b81aef540d3a7126e27626fd41a64136899ae7909ba49a5da6a850d066b9c48f91e44c6941bf53220247d0144e135f2651aad)
(k 7 12 0x4ddd283086ba6821fe80d0ca2958a347843511a1ba506711d247a341ff1d14dd20534ac74269db496a8869fae94c8e90935191eed1264bd1d30cee0d6a34be069962aa4478fd40511778889a43f4ef88a65063b434a12a50fd4263e8d4d8931213a52f3ba065052f49a644d499808995661a4053b84a358aad1fa6a906204ed2b58aaf))))
(br 93
(br 107
(k 6 10 0x1092a423c8326e4a991354a602c1097a269d84b5484ab443525819294360211e515293389e2bce441b5481c9612a3)
(br 77
(k 6 10 0x11310b92a0286d5c146f73f46aa52f3899258690d80cb44a84a9624ccddfa434a3a5313798a32648f25284a764af512a4264a8091d495311ff3924b09b3a271f)
(br 71
(k 7 11 0x4c6071d3d49b90698a430d26f0926e4052d2af03958954063f511094e84ddfaf5589d44ae12424d6063032b459e06a91eb3747d0e2b42a8ae9923ea94a847e0619c5780d5d1723e7acdd462827ac2def25)
(k 7 10 0x2b44ca7c7ba8c2653e3dd46f511d3383f50143532674f9291e6abc34ff43c7c4e95a1aafd42501a5a5e3049d2a4ad899dc4c8993553a227214950121a81a6509569094348b9ee7ac4c80a12429317acdd4683))))
(br 88
(k 7 12 0x4ebbc8f9ea8187e9df1f11f435d28563a3c31dde31d068b23e3a4f37a8e91fa5053174bd53a9b212809093f66e424e9948fd3a61a09ea0bf4e92ae8b9af4b7a88f47cef202d7818ef1ac4a5ee2125f15a9895e6e830ae236aba5a9cba4abc24abaa4be8f139808276ae5f84b5d0aa3)
(br 86
(k 7 11 0x4050920290a13371da8fbfc92a5b1b21274a4c8087986a1281a8c485de4dcee4383b9de9f21a8754885a0662a02ef51b0c92a4286a02435012423fc8f808ed86d9c4f8d751cecf207723ddb2543423e6b01548ff26e44d379abf50d74b0427c8f3984c86174c35094190d3a47ea1b2d13989a12424ef74c7d36c7)
(k 7 12 0x226fd1de9bc2d0d09e35d3739c049b9af3b129808e91ce1a224e94a53926c7c89901479ae9321a478d52528f8f887779af0309ba3cef519214250d6a8f50918ebfc1de6f0914642c35d22075508ba6896a6d0347eab014344851394a1a121458a39dca6026923a47c8549e1ae960a94435013b82b90e6b8d647c7c779af03518399dc80a3d2621c3565e3fd0d749dc7e92928c99808e98ebbd86a9)))))))))))))
(br 121
(br 77
(br 93
(br 95
(br 123
(k 6 8 0x28b1111a58824c44fd4fc6c86a229da461d48d2c636ff14626a8d908ed2044a9a449a34d5279ff13)
(k 7 13 0x142889ea426763d6ae075889a477a1488a3a84a863623a86d5dfe1f496a22810d28d2147fa86273724a7aa1a4250da387ec447ebd66e0e26311d82a1b3f0e2e912a7a9194d5490ba4d1c4958ed5e3e47ca3dbc4de223d63a4de1a134712563f577f97b484ff89a1c89835c6dfe279474dc7a9578e9ff1f3188ec4492c345891b0913a436db139f9214ec2067f131119cc6dde97))
(br 75
(br 137
(k 6 7 0x142812745691a4093a4f0ea649622c4c94e91f0ae29a852d40ba44867e9181f5433f829213f592ff)
(k 7 12 0x1b50511d9fc34fd08f88a0b271fe354a1849438888f2750923aff7a8952b52d1dc5693b1128228e3aa18c8569dc1b562a11fa8c864bf519a085328c84a16da3dd213f5fe4d2227a8ee7186cdc3a5218684ad151d829fa08528d430527a749c47ea54fa1e22052b05969194341a46d1d52b0520a3c5d2ff6ac7c3a6224760a4443491305938b125a8925afd193098d8b1050c6eb23eb2444c15feef))
(br 100
(br 155
(k 7 11 0xa12262661b2d21658c4458a1af52622c4909fa8d3b895234d221689a1a8d7a93c4ccf5b290d212f5588f58590942c58c45059384ea8c3b8d228d1a4f89db48ca168882ba160a2c51111a58c3662435eb572222230d988999467ec2c2c6670d7ad044383ec44f5278a13d5113f87aa233321a7f07f50a23219f87ec3511486ae4247d22282aa64eff)
(k 7 12 0x47d1348c5b4867e44ca2a1b23a38f542c86c8eae770b6c269e495214cc429eb237f8f5082aa6aeff8f9473fc4e9217fcfe26872462db09a78f546dde3d63e48477ccd1b47c86a3f237fadc46692929094444ac64e9a78275d311416861ff251ff498f85720a749bdde11b452744eba62727))
(br 80
(br 155
(br 127
(k 6 10 0x11d23a34c840d246cfe42998b7abc142b8991a643130fe369210da495274855a7facac48693f88aae2824c8d258d6642f7)
(k 7 12 0xb123a86a224760b3313b211ea8ea8c1d49fa4f2129a4c69227e2296cce0a13e468d3217b83a8ad3bccd211b43695a7f588b12342ba043e88d2b96e7b9a5476d23a1eeed2c51d868a33dc2b4feb18891d1194091986cc60b5723a15a7f27ea323b213de224cd2128c1d46dacac4f78691d49e0b41))
(k 7 11 0x12d868f78cd3c5b9ee3fc5bc7cb75b2324c474c763e29f1922282c7e367891d16f1f7fd24a38ff1ff3f5b92d938ff7bc944861627493c6e3247cb0c9cff82bbc4e8f78d9278288114690a1af796c4c848a7c65258d9097885ba8f5b1d325869492dcf77f8574342c4ed90bfe2723))
(br 120
(k 6 9 0x10942cada4b0d24a5bbfc86a167fbdc8482048d1daa986cecee4150d96cdc28c54932e9868a92544ac760a21c46addff1f)
(br 70
(k 7 11 0x1ee7aa3eff1377ac24849294256256c7acde430d0c23dcb6368d5436423dd372744cc3484b56da1ab3f51d37252a289d356427ebdc9e27e872a2909faf77fc4c355fa4dd2d47d464dc7693786cc46ac24a0a1327909470d23bcdd278993149c94a5a49c4def19093a4e325252d9b89fc2d3749dde0691de6ea393cff8993147498a3a93d04409ab5707d3550eff29299aae93a3a7fade3f05)
(k 7 11 0x14347e9251d278991c998810ffa4a1cb78f843cfe263be4e5b23eab9ee7f91b354ffa488146cff3552a4fd2789c8c2f96e204b12dcee2c495162ad3549e4c51d22327a089fa4e99c4421e66857f88c97c8ca1c2d90ab71aa3563a4366277abcdc4dd131494dcba3b87fc4cef349f43fc9ba630d2e91f6a9d5521de16d52129b3aa3133bcd27d07fb0cba4b51f6a9373dc87349e43563e44d3196a055a6f)))))))
(br 75
(br 88
(br 135
(br 86
(k 5 7 0x26e39c7928627591d21a4af2d0633c898a4aff3490d275d343)
(k 7 11 0x234929b4950ea3692a571fe3d5921b6227312d3d51a25284cdcda8106d184ee1934326a741d27ecb51a227591d27ecb4daa311fa488f936b64443a8da3494139a1afd9b8a11d2a09d48d9287e9a43a8d240b24e94aadc2fdea899214742762273c94a4992f5a19292528128a5f95273252475529d8f8889257aa744ecf446a831d749414a53713a52aa474d0e1a71))
(br 141
(k 7 12 0x21aa139c848ad8894756d6d868b69fb0d1fa88bbe4627a8493786a859215b111df0914f0d73d642961a39c48ce25b4e886c451f7eaa477a1a41489c3444cd298bf63e1fa950e63c8e29d1de758887f1b4ef50afc82931436763f47fc163e435ce4150d50b548f89574836cae2211a29d4b5f1866d8692b192889ec36ba4ad8993744c98c7dfb2d)
(br 147
(k 6 12 0x48c7ac4c6ac242b49d908ad3f8e73683fa75522549b9d2948f2ad252749b65b110285d26d4863e1b622739522b495a26e99692d39c2d8da90c7dab052264459219254c7e0a44e5afd)
(br 123
(k 5 9 0x91a6f110a2c466e262a12632d39e570d10d485421dcfd3a511286464adce4c4a12570d3a65b13)
(br 159
(br 137
(k 6 8 0x444ad14296db4889054b5024349d649ec2853a284f54443695b2d86cac8690d6490d8288196ba4918fd648a14460aff)
(k 7 11 0x3a53a7ebd505424476869bc348e84abf57e475524747b50471868968a97ecc4a29aa949d31d82c7c4b5022b51e1c5211b45b4e9314760a0b68f0b681274d58496d0690a6739b50614c5738dec348d54b4daa306d20475268bf3552d41852992a93896e1b2b08f16e56445050b723778909faf50a16a96e6eff))
(k 4 5 0x11f22284a0484b5495a3f0d))))))
(br 95
(br 141
(k 7 12 0x1a692a38894363f5313b0e952c253144d0a5147ecc5138f94130d1d889433f20a16dfe84909ab9473de5a4c4ff8f8b71d6224245b64284a3a4d44d432b084cecd22af213f509429095083ad04504a13ac7622ef)
(br 135
(k 7 12 0xa514a730a69d0b647d25789254a4da811e20b7b1864c35468d2b93a444f510d2dcaf3f4093ca2a464a53513b6526ac32341cc9db291a8ed6e6e4747aa228e9ce8627473a391f434ff21a8f93550c4c2963e1d4a5275431da98ff287131419194196a6af5085a1949a3cc6f663)
(k 7 12 0x11d1e2409ab09103114352323a2062286c7c7aa3a829374961220c8ec961a48c50c742950692c346a84eb24a5428b2b2426c151d50c244751e949374961a15c5b4ec465621a4e8757ea3b112622dca58ec163e2628f90952942812745190a14a8595854c4450b24f70d89cfc8c82950692cae1a0fd98c8e222145494b2d27f111023da8626f7)))
(br 91
(br 150
(k 6 10 0x1a66f0d21a415119f92b7b90d057aca0b37878a5484f74f43de22ed8dcc4889058f8b2c453d4166f2719286bd41e2953494a26f1143e4218329829d31d)
(br 161
(k 6 8 0x3d50d193110a18ec14748749b48ea53218891147e0b2721a119939b622f7046a3af1b1842bc47ba0464c35161d2a511134ab4e70f)
(k 7 14 0x52c34869fea10c986a1ef50ff14a56c34d20daa12b4952b8952963a1023a92a5710f4267a569fa76919446ca2b61a691431d9b81a6228ecfc7ea22474ed50c6ddf5921a88a127b91128b0d649273de321fe8da84abc460a1fe3fe0b4910d43dd24760a7110241519324ae958f887222879fa950e6a31418894242c166e142848c98891d23b2347e0b3f2b29ec6dde7d)))
(br 96
(br 106
(k 5 8 0x11f23693c64ff14228ca92863f0523e46676508a5388f7418a51314a4d2a39b94f0d)
(k 7 11 0x226519f42b90543cf6ad21e2b90f3fc86bb5e24286110f7fd95290579185787bb49491339889c3dff05569a48790f42826cb47d51a0489a1a3c50d43e3e20b373bc408ed268ed34c4e5a4650544c8c90f44e525743448676525293a61eff56a3491a0a3a5298788cc748d0486db0528e5a6939886a272d0d30511a445871910d9488d8c9d30f408968694763f051ee74c34469da4c61a8ec3de2a5))
(k 7 11 0x3a9fe3f444c3d02113056a91b0f227c3cd54e8710af132549d0ff388fd76a223fd2a690ff829da3a4ed21b05389d48d90d9da5a232fd4343ac163ed5549192548ca5b13054cfe1b0521a8c9e2e921a8f888a0b5720b3f959194b626a321a8c8ff4666e4b626f710247c4093ce21646942c3d4ac3)))))
(br 81
(br 120
(k 7 13 0x61c642dc50aceae61a371d1421431d8daaf0509ecec3491aa18d89ea148ea846ac66af091868e87b0b78eab264d5e76628c94165b0d029eaf1d868a72dc6096f5717eab96f1d82c7c8ca462fe36e711961a0a4cd371ce8288da0cc44953745a573b86bdc2b673c8d3b59953293334ed7e47462c3486a1482a3aa19b84941f653753a6ba9ecc49d9ce29d825b8a55fc763f0f)
(br 84
(br 115
(k 6 9 0x46c46e62a291b4c60b1f2526a9354a53b28637131293e95b191aa6191b236a55fc741e50e3f8b1276c93885d162649c4326aea09366e226262154f0d)
(k 7 11 0x13716c5566e7b9a4889623551611f4394f0d879e4213294284715c86b0e2221a7b7693711144e528692926f0d61bdcd21192270d34bdd4abf08dcc622849050692166f1396846e26c57e9da0439366e539e443a961ac910d26f1d6290d7680aa87869a48564887305aaa1))
(br 66
(br 95
(k 7 13 0x96a6f0d20a87834b149d2962218b3729e1ac313f4cd291ce9498a4ec6e22828811126495c9d16e2b9671b4a61e1a5250fe34cdc3c8d28329e1b3113a94894cde1a2dca54d51126ec987bd444494a048d1a495b266e43d4e738811667b26e3565b2b7bc4c252695b92930cd59b877c6dcf09)
(k 6 10 0x59c3c34c14e716ec90f282942739f4628a1324e723d664344166e234c98d86986cc494a1a564c987bd56e2348d8572062686b9d872d089a866e73986d5))
(br 156
(br 115
(k 6 8 0xa50c94686d4388fa6f0b44c7ab310246935234d55091342484a759252afc898899b489a752d8888db0d1311a3ccc61a46e12b1)
(k 7 11 0x42442eae7b88ec363e304c588c645288d3542363a52c363e14f0d44dea12a1e53a5d14130ced4a8c34ea04a588afc8993144e3e25a95162a52265fa762255c21a8d216955bcfc2268d5f85d0f28d2258b377ab242dcb1368b111abf4e8a09ef2b47d130c54c992474c946cde1a6a85991d588811026d2bcdc8883dc4496ac4d589bdc3e90b40adc7aa1))
(br 57
(k 7 12 0x25a8d12996c1582505051e415e5a8d5893b4444698af56491112a4ea04889eac90698f9ea8d5fcdc878792fe3e18a589930f7aa9c4458213f96a233144d6221b3b10252c457ef71222647689b9a59291628993e84b63a1a502bf0f51c9d2835283b21286afd3710da793f9b90b77cb421b232fe7e28274cfe1f1f2128591f4de1ef546adc3be3647c4ec44b6c35099f89ba276d13b4129d62e7)
(k 7 10 0x16e9526e40a9458a0c436ce89a1e9b8691f482b563e414e91199bc4c5ba6e6996a34274ba6a8715291a2331f0574ec44f54082ca869bc9dc8d1b3710d46902b734afc869110d30d98846c3446cdc4ec461213752c35eac9))))))
(br 69
(br 123
(br 89
(k 6 8 0x1234ac4dd4a4cbc446cff3c6921d44c61ab121a999b9e43fcf1a490d286a78999bbc65a2329d256f1435ce8d11a2350a3fd32a1)
(k 7 11 0x7939ca10f1266320f13490a3ba0e862642d9ce7fc366e1747120b4f21b3721ae71e552c3099294b620c79429191e486886cee86f134886d3c21b437890b43486cad4f969a498a1a8546adc55d6f9d869131ae9de868290d3c90d1dd1a0b74113b0f3315166f0d20a1fd3186cadce272ff10d446733122282c9d42b1))
(br 135
(br 155
(k 7 13 0x264a70998c89986adc264f26494216c6190a4c9827921ac9286b28714a1e4c9548f11eac9193595ba546085d1e27708586a1d661747314a42c356f210955b9822dd923055226285152c186c142b25b2e88d28679868468773c9925d3088d1e43bb247114546adc468d299398444f53c99250d0c398ba1cd332d93886b2552b1)
(br 143
(k 7 12 0x4e92739ca0a1de2b308692aa29dc8739eba93ac45751b0e9468f273a48e93264a23442b251b4a8912548ed0de2b70f21e4c94a93147437a560a474c12c5d2a90ea30502515621d2c50bab14684ea1a789dd92a7)
(k 7 12 0x98c8c7124678d24a3a47250a132428532b12b91d3a486871475257f9e2b33048ea8a475257fa1ab13b90d3c4215fe215e37f03cc75257f95d2152586846a3ae923295105469db49789dd6e14a588f22625d648f1469dc748f246a154f43)))
(br 147
(br 130
(k 6 12 0x354f241b04b7152649de2147796dd32d0589528c9e42c4d2c99b8b32dca9378b12a458bbcb71f14a549062c59214e8525499aa4b13cc449b8d558982a10711e25d548a2cdd6635562e7)
(br 115
(k 5 8 0x1758b119b9dea909936a7a47d09444d590acc96a4227423e572d88a12b1)
(k 7 11 0xf53f50908d7e85bba6231913d0b3348b71d8f92127a4acb4e91d24aa431f8593727a8584bc44a8889d54e0fa3a95c174ae8d214235d2439a5664b4f51a49921442dd28d1214b6164b622955b885a1247dfa6925a84bd49b9527e93a96c4562c9090bfd8221c3fd1a52992e91fe9912185b55661437fc8c7fa1288cdd2d35562a1)))
(br 141
(k 7 13 0x8ca0a4146f8f841582599635d23e50aa6ae7729c25aef47e4247e0a47de20b17796c3bd1a3bd624a9a44a9de8564adc849925092a23aa09aa96c34acbc4a116ec9908968fd34b24a1588a11e221a7754b0c50c260b3715247c9541482aa58643447c8d86b0c86cc45b61a5bca977c2562e7)
(k 7 10 0x8714264cdc468849ea5d64a9c788789e552c30a1415fe78830a844166ef14389b843cde0a790d2a15484290252a0d4ec121a3a47923e74a34a98289bce5421de5b14e8323e77c8c445fe446124250d21b5d7acdd92b12524866e214589e60a42474c3485a1b194151a1de8890b0929ea4a3e8889542bfd9250d3747de2b7)))))
(br 123
(br 84
(br 95
(k 7 11 0x1f43f4ed4a8f210d4b6370f4cc96bf4fa69046e227b2e9293b4d218d4a8521a3f65a43d0d25b13428ff4c47fa630f1194b6261a662fd889ce7321a12559c6c9bc358614a508d30f24b0d13799a37119888ca23372231b059cb6230d23296ca6267f)
(k 6 10 0x30c82a323b61e8698a61bc44458ae723286931829fa23286bc486a26e73f8ff1199ac4c4de2258cc61e79096cdd0d348ad4360a46459c943a8d33721e96a3313769aaa1))
(br 96
(k 7 11 0x90a53130792350b0f049ca51a204409e623192325650a4464f0517e7886949a224350a43d19434415fe86cad1ab72268781a51b2113794c35115f888ca60a0e68d0734197f118c887ba5192770d78a948294a769057f8858689cc35aa435e226289a1a6ad74869ab3911998bc4b6a1)
(br 78
(k 7 12 0xf1464e70f2187118c94224f1973ab47888ca95ce24e989fced5089310d465134996d1ab30794461e21a92d6448e73315083c94313227111452967294c35ceb104f469aa22686a950a2942ce428cc4dce4948792586a33311ab135082d9d498a841023c94c7f23eb21e68a1e4a198ac40e2c38ca9622bf)
(k 6 11 0x354234e72864e11a50bfd0a0b69914d526364950f415192da35e2b30ed235e27ea1611a50c953187a0a8cadc3546aa524f1ce263b4d5509ce11b293b61e49e0a0b396e5239e0b271ce32ad))))
(br 63
(br 147
(k 7 12 0xe721e8290573889c3ca139d8aad1e25082b9d485975923c4a14eacc6491142492a86c973ac44e869355112264466eb31e60a53d372542dba505788751d282a26d53154221288cdc88bbc9b9df052364e98b1312d2e93ab1738950779749d889fab112a9b9df0564aa410279879373bc1de50d319b9a55a7920e0a53d371d2a5789051214166eff20af135542c1)
(br 135
(k 7 12 0xa93c57e1527921a4ea843c8852a5434789a1c2c53a21aa93c42a56347a18a1899dc549622c626e70853c566414a1568f50f5445625f9927317e64a145f966f14e850a1452bc58213e5992a3045d5f8a1929252fcb186d65050692157e1326095a69162773c8ed50c4d5337)
(br 141
(k 7 11 0x2ccb6f11dea10b144d4347155435523b4755983aaa4f207582aa46aa4282acde20d24150ab3222b16489d20a6487588aa488ac57e132435da6ab04769aa2a58a2942bbb4d560c4c2a56660c148e9aabf2c5433715a274a55f9624149880eb4538cde1ab123a4a662252ef8482ea3b2b82a1abf1429b8c52850da3c4d52e7)
(k 6 9 0x2d882bfcf141d5d470a98890d15309ab90912d92c368ebf14a10ac12223aaa60a20ac120aa97884b51154ac59210ec511143a422960ac12c5424748ec342a4c1b6a3b1114288c257f37))))
(br 57
(br 135
(k 7 12 0x9f132c51194c8e9469daad26ea1a3e324769927ad0c569db1f90a0a0ee7ad0c8ec7dd223a325eb531457a93d7eb708539d02568205ea42a9d7e17e3a51a6495c3c992469dce758a7429c4cb9e26265d2588b110a3b9cf136484d4ed8f87b9690a27e233702e9da9f42a9d7ea9)
(br 147
(k 7 9 0x22623632ad14347e42216f1465d24b51f82adc568c911ee758a745887ec4cb164aa47ea2624c89c463242de21133bdd32d1de3bcb2a67373c9454a507111374f96e2b4b7468a728654cdcef37c7e0ac1)
(k 7 11 0x898c1569628d324bf15a44cf11195295305609622229f2c57f37162378c57899213f1f1829314135511779374fa157ea71e247e42829311fa84b1519262ef47d7e414a989bcc67e445debf60adc2a62629c9113fa2922a95f9132a562e7)))
(k 7 11 0x3fc216b23ebc424f293b4ae49ce740ab4485059b893c1430ba4f18fadcbf16e44ce92dcbf2b85bafd022b282cdc5b90d4754abf78b042b2813b55a234469dc89b9d6648cc926f5949d621e242a1d7e9d21a24e7120a8d8ed78d263e49c5fa1e4a2c44288e9fe5d43afc1f4ad2b9e286c166e253492da749fe8713b271054749e414ed489297fcdc1931b48b9e26a9))))))))
(br 97
(br 95
(br 84
(br 141
(k 7 9 0x13751cf70ba7b91a7b0a54891a7715b33a6e26e889cdee9f09d9cd1a1f48d948951a58a1744ad1333a9439a3512a3087a34913387b235462225d11f4aac473a067539a9c3aa4a1d5fa9d874ac4a596892d6e064ed0f8887e9c452a8c588fd3a9ee3e97)
(k 7 13 0xf723f0308fa2688cfd460f12ec15093b4ff44666445137b9ec8ca224644392f35c960628cff0ff4b96e264a52506b92c0c3b49d92c461f4b07f818a787846a3e8cca4f14354628c81a1e8711944d1f38a5cb64243c5db0f0f79b83ebb653110a34ce4a8994f0d3dcec1ac46922a72ae739fe0640c7b4b909415111da5722337206f114e9bc35472b))
(br 81
(br 98
(k 5 7 0x52d374490d4b49534c4451c86a26f744bb41acde21329a38853d66a25303435da8d)
(k 7 11 0x40c444f6ef11347daa1a636fd23a828b2cde2212e6940daa2973723a7194838ca434b55db191fa77a324adda40daa0f5879391e6224c6133521288bbc888f78193b73c650240c81c6d1a9d23621e8f9ac81caea220b1f1118dba488cac3ec4e6a1f43ecec1c6521c4919e8714ec6caba6e1f4714bcac40dce7b9ae32475294bc1ae069bcaddea5))
(br 78
(k 6 11 0x495131c44c506fd464ef31481913465eeb3086ac4b33f8718c9037798b3b0a712e4b81cac468fe62aae14e731fa978f87ea5c8cbdc7ea9e062047f14a3fc641e562fd102c5889cf1b)
(k 7 11 0x314e62161e11a409ae06a71ee39a864ade211b2ec1495bc4fe77839c6c81a1e6b468738fe4f50539c6c788e70f3dc2cc8f38c0e32a51193f4f610f1d6322068f356564b21a1648dba66a3a4789c443d063e8e2d58c96d4a07b86cec81cac1fd0f3dd0c21e810a5a367736a1eff3da34296ff3d9098dbf56297))))
(br 115
(br 82
(k 7 11 0x23ea340c59826aa363c4c44d464151163bbcd74b22631d66244c726a8ca1a4658e8fa8cd73b0c729e6e29e3e18e7729e271b08f81877c44a4a330563882ccd1b40cfe23c834bcac418a49069bc65662a48da1f1949c82a463e4743f9531118e1fd1f0523681c36564649b844cad1e4658f052321ac8f8e8831ac8f93c2420e4e8f8b292d4a912c795c45de8b)
(br 84
(k 6 10 0x11b237132528e91d8481f4768b8287b16c9ba52a307d1da2e22ef10326e7888d94a1aa312989a3e86c3cf611f87a5c4a4dea323e738da9c7ba1e22282cac87c3478d2488a0a7bcdd16b3)
(br 88
(k 7 10 0xf54350921a44c45bbe134d0f504752ddf0994a0429e3e8990f7a8992864698b29263398684dd1e53dbc45bbe13470f589a1e49c5693aef8491327e81cad433161b5925623c9711e9d11e59a2e4e256836282968f95b1c35a8c31cda4ea2ddf11)
(br 86
(k 7 9 0xa5c4cb3166539de274b32dc0c2762627566f71037792746d03479fc9588552d2789909445de2749aa1282a3486a229959849e568dc450d24f0947b1c42a964ed3f8f91b47881c649a93594a354e52ddea3)
(k 7 12 0xa588d63c4c8284a4d6952527d88bbc358a193b0f10d445058fc6ce608798d3b3507b2653b19079254f68d4b831a748e8ba1ed3b1913225499274f6ef03be53474d4f64a4d68d51a9c21e86a2c8988b86b1c459743dd8b114c94b49d031e47ace43dd8b594648c9d41ee8e50d278885d07b7bc458a990f62e92937889c250f232f79aa353ab3)))))
(br 120
(br 83
(k 6 9 0x10b15b4bc6c46e0a4ac46aaf1b84a1e414a5868a33a50d85a1449cd643e1a29632244a307918aa33d8c51daa9464d74b0da21522519bc3c94751a5e5703)
(k 7 13 0x9dbde1a25c85a768b74882a1a9795a0c23705425190ef0b2569ba0a4ae1b2d24e4bc0d4a8f0a50fa4951aa98d8909d33749c1d30b4366e4264e8b2164354ac70999bc3e7613754c1412337458997b81bcd2a563c2e5a1dcf72370515727b378d92b4de4f0918e4f5d30b0a57b89963c350f42919494a5119495ee9d21a41487958f792aa606b3))
(br 130
(br 75
(k 7 9 0xa50bba19fab1075ad916292758daa45895215258d24ca5252d15196ac58f13071528e911652a227158a3c429fa117433f6220559ba2d2b52a0c3a90d47c47c96758d88c9d243ced1d4f29520688ac43b876c7e0687aa4f6a7)
(br 65
(k 6 12 0x31c8b14a10ba8c9cf743d5a1cca529d821275acd2ad2c58e182a545cb45283c91ead25658a558e2c44ddee3bd3793a9517110c73fd623dc77a2695b1d5a1ff271dcf752886c3c4cd2774b1d4e85)
(br 55
(br 83
(k 6 8 0x8511246d0a730734a91243d5242c6b4ad23032221531f4ae061e41ad312630d94aa50aa30308ed3ca562224e8dba50ac7)
(k 7 10 0x63bbd2aa318223e6b48842b1c7b9ac4ad8eef518a308d9b92777aec2ec619b92b49ddec747ab44284288577b1d4628c233373be162528595b1d1e18f4911e9518e5988d3bcdc938ee49c47cad8eef45a94898196ae4a91b9ba2cee1ab032eca3044c9cd63ba2dde2272710f45cdd66a9))
(br 70
(k 7 12 0x2cc8f29c28e3e59a2649d4f51077549668b13153c3c39a36478e94658e18ead11b0e7373baa473351464dd161dc4dd16ef3991e2272d08cd2cee544d242d258ea5052937549dd164783de928540c3baa566131435530331d4eff23e898ff47d13988c1449314b493c7c16ddf03949278c90d119779cd521cc8f22c8c88595b1c2b626bb11f7faa692ed)
(k 7 14 0x28c40cea28c734490aa726e7693726f113b5463b4819d54e95165889fe6a8539dea32448f2e88f26e465134ad27b3a1f590ef5191b4f91f1107f47bfcd214e3bd8ea326e63a1c8da7c49d032ec8e0d2bb9ba3ddaad04dcee8b3092d0a73292d6a9747d4484ddde7312a47e92ff768ef2549bacca73aaa43bd4645877ab51e23dfeb1)))))
(br 135
(br 89
(k 7 11 0x4ec588f752850cce854ca2c7b9226a80b7378cc4453bd53a1ea9d2229963d2c9ba3e58a2640c44cfea92394e1aaa921a8b4388b2a4548ffa491394a15ee2952d3d44ca158e8d08ea32992c511329fe226673dc33a9d3a1fa854642353af5639130d281c65aa79)
(k 7 12 0x9f28c54a1c5693e1eb4b0ca3da15462a463952a5a7c31e760853d51ac7a5a8cd7130f72d93b4b8f745839c2c31616a58c727e765b568c7286a8a5c265ea86888a658a8b58831c8521a58a5cb73b12e2c58e25cc7429eb4b89a0c50d2e07b4aa5c4a93a798c81da91274a9399e418e363da5e3e2530b8184688d3c9ac31d1a7b03c9ce6f0b7a863863c4e966b08d639ec8f8c712c7b89c6c28c738fc2d0aa7))
(br 140
(br 75
(k 6 8 0x1aa950f70eb1b89aa48187b96c8da76c789a94939ee831034e88dc351140d4a8f21a52c86c6cee12b63bb4a518e9d8889947e06a7)
(br 65
(k 6 10 0x9ba94a70a53489d22e232725a26e9d8884ca2c3a5171152911294a5a4452e269ba4e9d59bdc889354449d5989acb493cec1eeb29da79276961e52b494ac9d33b93c455ac7)
(k 7 13 0x1f463ab45487d3a55aef24e7b98eb328e8591394854bf5da087549762958eef24e63ace766918e8d88b14ac79c859bdc8b048ab56642d4e52b1e9639889c6cf7548813b447ab4a95d9dc436660a9459dca78d887152775d8d53b64f1f0d57e8a394743bbc37a9d4610ed54a4355de5396747a59ef03)))
(k 6 10 0x74a361a7eac443511329aaa90955285664b0d444fd58a3c2965686a0c8f87ec7e061532b8893b4ac749527ec6e1aa70f64dcc72d94a132a52c4589526510d3a562c73b87ec6d2731d4f13)))))))
(br 82
(br 69
(br 89
(br 83
(k 6 10 0x284e73541b5432714f49cce39daa324e72e881c748688cc3daa63cec1b543272ac2c8590f58adc354c72c90f31cba10323a93c64ba5f0c990a0a589d253368ff1d2f110ac710b4269687b54d68d)
(br 155
(br 147
(k 6 10 0x8ccb46a96274c7484cf42863a7b91d748a4748e984a335d242589d243d0946511a5cc4749ef1b25a3263e2c622465cf05)
(k 7 11 0x10b31d0f10f42eba4a54f82d2c86a2285c6c23b07444449ef0f22319a585885f46bdd1f8dcc4446567492ba88e78c9192374f85c2443552426ba42e9616e2e98490a1442d4690bc58e27b1944474a325496f0d1d30b8d854c64f1152890ba889aab50a94c919234a96ac344683ba353a475e2448853c4a986ba61f3b1eeff))
(br 164
(br 70
(k 6 10 0x484a34144a5052e9f481a1e829094ec90c9e0e9593443d2726ba4485054291b43dd224e818ecbaff1461350a42d0f05f85a0b2b23a82c1c2fc64bac7216849097490949e324251906926c860ed5)
(k 7 10 0x871767693bc48c96a49dced520e7aa32c70ffab86fa3864ce4f163a1e23c969e28cd3e4e18e6ac650543c878e993bc60e7f29e438e993834bc60e1f5ce107519d2f126aa40ba269d26978849cd2f13fd06b7))
(k 7 10 0x46ba443d1b3110b7a88d42e1b4f0de1a4fe85863ce51a2349ca070b73caca5a1652e4e40e761036ad1d273dc4eb9e561a463c74d542c8d24e7bb9e9f190ee4ad6e297191ce465ef2b2f88c92b85c0cf7a790711981a1ee72de761dc87adcf77f834a3c349248397442a34b7232829d2589314653a7f885a0e8cbdc44c14e978db64e83))))
(br 91
(br 65
(k 7 12 0x42cccf740c7aa3aa7c3485a3af12329ba1e3a5e33b10520eb11074169288ba666819077b87ac1c589110fb3b74cde1e730f13a60e9b8e90b15aa328f1d2f1a4c9c0d3212c4f70ee7aba51a2c56a1d3378791d2c60a0699dba5e2ff)
(k 7 12 0x10f1fe63a6e5256b071fe4158e415213a5e23fd0543c87bc63e4741d30f3998e8d23e869d2f19b9dc1a5e25a8184778ec147892ee916ab19ba3c1fe78c7cd618e8d11a85a3ef13b882c9c939fe1e2ff34a5d1e951038e88e9f434a3d2e29691bfc2cb1c95232609d27d4691d0d3192368ec251123d6aef1193c6969b8e987858cdc8da5278a1a469094a50d589356aa7))
(br 96
(br 83
(k 5 7 0x6d94ad447632e7284a1a1a474d54b878c9d061b5426320a1429f3550b8c88dc65ceef)
(k 7 13 0xf13fc4baa48c90f54a169507f234a9358f174a6e2d48d3a4be24278921639fe6b3a429cdd4242ce72848d4ac1c244e939921414e97f89554899a9690a3446b1e0e771ce9389749e6e0eb190f1ac9a4e921a09a76cede2a383a0c419ea20c6b738a14f90516a234d590bfd2e0859ae32e72228c87391b31829dc8c9f490a0a888610c33b20b278ca858eef))
(br 90
(br 83
(k 7 10 0x751b4739547f858c464e2c542631261df4d48493c2d4242c26a1677ac62243c8ea164250b97d2dea6711d43519508859adced509a4993947c6b42c84bbdce193273bd0b7a88ed0c94c2c2973d84bbe0624c49966325d)
(br 119
(k 7 10 0x1cf1b8589eb56071d4144798e85889838c97fc8440e3a24d032e8a11430b27a43c0dab191ce8e8358e73e91f3d2071d248831aca123e9a2367f98e7d23cbb092762745d938891467d2789d23c47b1e56475ff11)
(k 6 11 0x46c93bc43e94220a7d2866e24ef1216c7354d61aa8ca12166723f9f43fa24bf0720e8c82fa9e93cae92174509ce7a8b193cacff9ba3c1fe93a5e56435194446aa5e6e1746910ba790d9da8e0e83)))
(br 88
(br 119
(k 6 9 0x4748186d31e224a4e94686a9d31d50c8c49cff4191d1b4c74b9293fcc746c143550b90a0a29254c9e2218f2149caaa7b1b84b9c0ba8d4f5fe479114e90b414a68bb090da4ec458ec9)
(k 7 11 0x3fc951fe549dc46937085c7493a572da4a6ec750c1c958aa5489bc2c49e6e7f5087f1113fa93272a5ce0c241496c464e7f2a5928f12b4793940d273f91a1cd4f13f3b49e168312d4b91d112631379c9b54226e41974509b59221a7aa12e72422253996a3a86939434daa127a3d65a86b26163253921a63974850c94166687ba51aa7))
(k 0 0 0x0))))))
(br 89
(br 99
(br 133
(k 7 11 0x8f1dc184f14e66e5f2564166e870a321e6e4de57092563265e2f90f43bd45191910a4892cee0ecfe4352b4650e46c489123c4c942a8c83d2cd73b256839079790720b373fc9c9fa4e1dd110a13f90c37a8e6e4842348564d6c468913b9a4508913bc6696464aea733749dcf13)
(br 141
(k 6 9 0x1050c99cc347f85ab551d085a4a36273511a26e7f50adc84a2282a2727142276932d4a19794b0be9da266127b2734893285aa274ed13b4b55d89ca51b19)
(br 149
(k 7 10 0x46450adc24d924444ec65ce711461fc1a50aa337893c143d51a8cc4c8cc469612789a3486a227110f19739ac4289da266f4681748589a3478a0a71498b729e7b97c7120b274784f19285113968f744e321635f64ce488850c465a44e3264a0b271fe49e0a7bbc4fe5b)
(br 157
(k 7 10 0x10a6f10a489dc5b84f439b69b4389845a942918ca1c888a490a8d8783090b0f3c61a3c54b08553c3e0e146e70a34688d42c3c5448e88590db51b4b89889a3424cdb4b28c51a96918c9ac429130e2899bd1a21a89a14ee107435192ea268d1c5264dc2ead483b24f124f1944cfe5b)
(k 7 10 0x44c8c89ca349cc6626e716e11a77a183ba44878cc3c14946cc40bb4946c7527839370fa4991b4f49e3211a464ee11a4f49db62643c87838a4c9193c6490846d263a8c8a793c1c224a72466a39ca12d64e47531193214e4a4a5a7aca51a29296a342b51a918cc4cd74b)))))
(br 81
(br 133
(k 6 9 0xf111e690f14396f0327e8f93f52e6ee723255d119b9cf09069868d6f526e27478d2537378471bd061c4b513a6f13a6a9e283258f11e30739cd73b1ce39d3a39dab13)
(k 7 12 0x89a1ef739cb71ced51ee5ba1e2de3ef110f8ca6e54498bc49d838d58991943c98c1c8ca26d535d2c324f13881a5e2b741843eda74bc49d3790f13a1db1978c1c27632e71e2b70e74291a6f2d8b7232d510f5b91f4b476c660ef135cec588a9479194e91d7891940daa2145ba0c7ba9e9dbc4d535889bdc9f9ef371ee8f2dcac8c8be8993d9b840cbef110a54a23137b848afc1ad0af106b78a356f1b))
(br 63
(br 141
(k 7 11 0x7bbc478ba438c669e3c48c97cbf95db416e8c96cbfa7898d7c27632bf2329ea630f2f85bcac3a4f778a1f317fd6ca3a4e53d278c85fadd2795d24425191430b11d54c469e2343b5e2912229d2f8853c4a915278c641930b4295223a86a249d78ba67621688ba505222f793cdc5261e3549d8c85a942d51de6e46424cb5ee4b64f13)
(k 7 11 0x96c4d031e26ac3c2a5aa78a4e1196aa0f0f10e83afe0612974bc4ae9523a5e223278d460e9d20f030e99bc9cb73b0bf818f71e32713d93a3c3c64e465ee9d2dcac9da327a89d95d8eba66e7b8c93549d20e1a4a195bc64e2c52f21cb73dc20af195c9e070b))
(br 123
(k 7 11 0x1191429f119939ce466068f08d90a0aff12742e5620e87d2c7691b2b46e623b632f110e2272d0ee8d48a1ea91261ce712a61a465e221dfe16c40d112dbfd1eb51263b90616a41c9c73c4cce1cf113c5272528d111938e789c64b69d)
(br 129
(k 7 9 0x20c3c519419c4848a794a3287a345f84e9dc874688d49d191e30b41a4421e1621daa13b83a0c93a168738ad485839c47afe574510b43c3d521e32b46cc91e2a1127358f185a0d22670b1414e22769d23647a463211ee71dd1a20c8f5b87f873d3cff49ce28f2369d85fa0b0d7f9dd525b)
(k 7 11 0x21285a44b5122859525b846542912d54f4f1194ae0a14264a449ead6921429120ab553c9c4896a274918c82327549ad64e54c4c2d4a935696474d52761644e363fc8e9daf11138d9fea90e23c5191379d8f18daa444ce99da9644d528d3b9273c46aa354b41a74b70f))))))
(br 81
(br 53
(br 137
(k 7 11 0x102879ee12d40c1cf74688cced2e2969ca048cb544f63277c6dcec1081839ce4bac44a4d5a592d39c811ee3bdcf1b2730d13973b56da24d073dc9795ad415b1925a7a90b0f469054b5353bc56c652e648464fa58919569136d245cec7)
(br 119
(k 6 9 0x10526284b9c41d064b91b3d5cec129641ce7409aa39e36bf12b479aa8d9ea4bd2b1cf1b84ad473b1ca592d408a5a34976385a97f1142636b7)
(br 131
(k 7 12 0x48c8ecb52f1ee63cd42dc76c65022c418e428ca3b51479190ed6096f317895143c8ec658f4b0a891b0d31cf12fcac18f2d7ac2c2d6228ea5a5950f2f3038c9094452d1db1940896c2c96d44aba07192327ba064661e464f71535996db61a2dca8923b6c345496e85cb4b2aa22fddb19788a8a73193248cbc58f3b)
(k 7 13 0x215033c5ee5f06ac0cf1419625a9ee63842c356f4f1aa5b90b0b796c35ef3b2364745bcf61e40d0f7a81a48d2a4b79ddb61a2230f2369792d4c61f5b29691a062de374f25e73a1e122e781cee32276971033c4be11a54c3676f7102b795afc9aa328590f21f195453b4b9354648ea770b738852341528d25eb6a49f478a556f1f))))
(br 133
(br 65
(k 7 12 0x436261ce761ee83cecd21f48f139576770d88a0643440d5716f24cde5288a0488bbdeab508135632444408e76ac64f1257293e8f13d5d23dc9dc1c9d9eb3786b0477a56193114747ad54b24ad1e575034e4e7253052ba81a72c98690574ac49b84d77895a5a4ad038ccec96bd5024dc4090b2b40e1a4b50740de2b7)
(k 6 8 0xc72268d112b50c789b9c2158e414ef18f13469e26497c5a9924d53d738b531e6e16b1dad87aad4638b59b96e568f))
(br 149
(br 95
(k 7 13 0x2dc81c248196f1d0d53c4d24292f234d5849113c45ba0f038e903444d53c6ee5f088a1b4d2747116c84a23473384990334c65ee2050d5bd3c1c4869a4fe1a4b721af71ee5bc0c9641cb74fd033dcb73b13a6a8d52d8f7989373de1b13)
(k 7 12 0x112b53243267281a349d11ac7182f10b1139969ea42b1d1a6487b9f56b130a5a065f2dd1a31d2e23a476226a8d5259f56aef05b25c2a4d238b25622a4ef1078ea4c8c871549038496c40ddef55aa3c4651123277c0c77bd4819e23552e695a88d11a40e330d206f1206d56089690d818c94b4ff51113425ea88a06ef5888d1a488ac41149a2d5052732d58c356e83))
(br 141
(k 6 10 0x13711af711ac716a639628fa3c2a4b7b98a929f192dc8c96e4b1d25fad8671cc5f12ab7137398e93fcec762323de622a61b6d24626bf1ce40c9988f9eb9e124dcc72f91d4443ec256eef)
(br 157
(k 7 10 0x3249d16a5bbc4c7073448c75696c6496a788ec4658e6496b13296888f7868e92329f8786096b3510e739397ba3519898434f15b8acc363303074b04b546827aaeb530632244e92328e8e56e5b83a0c3a5131070d9f9074c42dd070d10d2760e4f49d245cf19818e939d1d1023e9061c52f19112a9072348918eadcb6bf)
(k 6 9 0x8ca0c3d41ccb741c661ebf2328e87d1d23eafc8ea3eb611d5a9828d1e21c93b19072b741c1c0a95fa248ca0e6218f19272469524dd0f31e336d3e84bcdc60c1dd313))))))
(br 73
(br 99
(k 6 10 0x12341519468829ac3dcef1950846e326b73c4c3c4226a1a5a771935c1c1c632a7105959491270bb3b469ae0e127a586a9f6322251a6b89835a354e08f4388f1f4bb2b46c4b91b739addeb5)
(br 90
(k 7 13 0x1191ee81c1c252ff3e8d550c4c5f91a29cba14f0d47c819ef0744c8cbbdab3b17e9392747873c146a9ce35632548d577a1c23cfe77afe063044397ed54b92146490a1a8ca0c8cc4def2b20e7794e44ca7a5843582f13552e277072332b44dee49c49cbe174d59da3447aa427b196abbe066b1ee49dce1ae3e235195f88d0eb19538a70973de32bf11a939524ac9f8c9ae2629c3392e6b1ce4bafddf1b)
(br 96
(br 141
(k 6 8 0xee1c52e73c7c3dd424b84695d8c97c7773c4c398f1938730ea978ca9c748593a66a53c81cec7bc4e32bf)
(k 7 11 0x44c469528cc0c88a068c87899c469ce0e23473bdc7fa5e26207071fe465ef132dd2c8983de2683a1a8d918f740c6aa1a7f1ee8d5f883a350d24e4b8bf81b563247c398f72d8ff0778cec7ba0654903036a357ef71d8973dc4a51b051eebf7f9071fe93c151911a34846bde770d17e4b9192a6071d788739ac8ca0cbf21af721a7fa5dab2b))
(k 7 13 0x44d197b9194748e91b2908fca51a1c63aff232f123ad5818732127f8f789cd473bbc4f4e3198d92b098c1ce73f91a2770739e3277c0c958c9899138cbdc4687fab846a33137b877c2464a331373c6d3a1fe78a14a291f465299d9138d91d7f92922695c24e94653a4ad1f465e27123a4ee320d31d7fa1a4ad1984b552ebf))))
(br 75
(br 149
(k 7 11 0xb523a20485589aa630fe409196a9a44093a425aa6d25e939ce2c5fe2969fbfc5ac9d1e1de8cc0daa6b036ac67e7b8f78c9192dd0e9da264d42c6067ba7eb77f8465052cb1d47adc4e91eb513a4450947ac64e5b)
(k 7 11 0x39c3c3d439c76868cc0c91a7eff0e71323289911778f544c5bbbe5240d2f1df27478bf1ea88a3b4344c34962ef7f8ef21f196a874c3c9abfc6aa5f1911d7f91d3566a2c456562e9939278ccdc13e713989f2c5024ec4cb74b060c353727f133f90d5b93749c304ef0f40e324250313281355de464869038cafc7fc4c7f9036abbcd64351907bd461a1828721ebf8ccdc9693a3fe6a8cc4cb73b))
(br 91
(br 90
(k 5 7 0x789fc94a32f713f3be5a42cb11a62221294d2d0f7a9cc4acfe1df0b3993b41c8691e7fcacb703)
(k 7 11 0x43d191e28c9a4748f18ca528d07387a071d03de6274bc4fe3c481c6423a4d7890f8cba4e641ce91191e31d989d2bf2dcec93905465ee0f78cca48e91d82bfe072b0e9878e924e23d4381ca60a3dc8ea77038c84d41c4752a4ec9ae978c2c869e243d032572721e21f21252f70fee986ced1a0b70313b87a06f11074164e819ce3a20b0320693a0481a0a732328688ec9d3b74bc616c1))
(br 95
(br 129
(k 7 10 0x13123cff246a18c124632234ef16a4752319a59ac253434689d24448b9e321aa4eb9dde2348ea22ef0e76093a48c64e62d49d0e2912d8ef2228ec1c4e9e3311cf191ceb6c34ff3b08cbdc4e84ec6522e72788d3bd19262c10ef8e84793b1d8ca44ce3dcb641c8cbdc475e286b9cff2b)
(k 7 9 0x20e73cac232e9388399e2773f8734ec429eb4b35878cec3c6621c491306973513b4e8f148c64b70f09aa3311a5882a1a7fa268510d89b9e56227214449087386a34242e987a268885d12485869fe76f7))
(k 7 12 0x7f1d285c3c9da26f71191243c5eee93988c887c65aa41de24a5198690f3c5d33b1d241cf78690d41de30b3fb0442469838738787312d83a265b9391322729465eeb510a7a8b50f574b06162d6760b5399ac2d4e70b878c12d467078c74e7608735a9ac78a1a24ec13394f43d2739c2e06a7))))))))
(br 122
(br 93
(br 100
(k 7 10 0x63c4c89a54839de41d0b4790b2268d11f44d0efd59a6489a0e5987ea16895a90b4a8bf4dd1f18e86c1c84a72a8a531346a8c84884a23370da5f4787d2268d7f91125b136383aa165f44e1aa10c789a0e2356641c46cdd1e15c89b1c8f4b90d2354249d0324f0744c85cf442ce69890b44e528d21631e0e89cb52ab1)
(br 95
(k 7 10 0xb525443a74779fa25c779fa952863a690fd4a8fd3bc3bcf274c753a3fc869fc4dd398ebbd427504e9ff1d504f2474ff34a12226a8ad4a3a6e43a76528d25283a0688897254fe3fd1a1134a91b29274ff7789523c9bc25fab1)
(br 90
(k 7 10 0x14b4de2683b1cff16729035ca52a23d3a0e34d1fe52d3763c749bbf4d3112467fa9231cd224c47c8c25672ff4487f9a6821fe8f24ab344e528d09594863d2d231fa27e4e5f8989514648cff46a260e1e428e6e897788d52483a86714dc950e216e93d166e4aa1c9394b48e0e1fe88a13273f66e0f3377797d1eb1)
(k 7 11 0x7f9ac5153786a067fa3c485321ad461dd3a264a358c1c4953258acc435294f89d3b84f8de4a50e9959c4c2c51e8688d252992c6261fe6b1fe9ba868f13e2c49d3bc4e469723e7792785a0e0b758c1c4696313639138690d1662560e89bfe461dc3bc4c1ff398ea1288bbc1fcf21df114a9d249cb71fc8ebbd3212d428e93a8f49d5897c8592d475218392189921254a69de6d1f622849a66ea1))))
(br 88
(br 57
(br 69
(k 6 10 0xc988c9c3264e91bfc85a4e6496a49d2e49d0f31c5b9fa9741cdc73887a07251d2954bc7c469ce274955ac1c12d62cdd063f52e28a889e4895a99242dcea7)
(br 61
(k 5 8 0x21e32547071073258e50d2e8f0c76489bb1d031fb0f5a8954ba9c2561e11a7ecfd2ebf)
(k 7 11 0x18eb73f52e832fc4bc4c4f94e49c3fafd3a0c589a7ca7638712dd2e0c56387e92da8c3e6e83a0c63a9d473b0a7878a793889cfd2e43d2750c8793b96a9713276a5c1d8e085206770f053cee1e3f4c59fc4c9188d4b6963152d10396d4677070977ec7d466b1272dc9ba4e81a9d6a29d1f24a8fa525766eb509d2364a29e52e711a4de52c90c9539074dd0647cd689cb5470b)))
(br 67
(br 69
(k 6 8 0xc939c275ce50a7c236524744abf459a35fe3bd3b230c5285de1c54e4a49740cd6b50e7428e21de6e4cce720642c3d4f0d)
(k 7 10 0x1032069d15d49d4b5a93ac726e4fd3710d5acad6e4749d7784e96c5a9adfa9710ab321e818b32d4c9638bf0ada97374197efd222297377f8c764bbd2e7b13a2d48d276963f4ef4b8793244342fb1d664786553cb50a2dc86d648ea534b21b0f1fa86b2477c8c4188d16e6553cb606a3))
(br 47
(br 81
(k 6 9 0x2744e89d4688e9e47791e63a2477a74252c76496e8d1ed2c31e1e2170f48cb710f1d31363b265a85)
(k 7 12 0x7b07b4f94b49d0b235669d16e51d27599fc2354e18a47d2d6a29d920c9469de93842a856f2b10a10aa15bcec648ef8891110b075bd2d061928d11a4348d42a843d90649dce9d59b1c9195d7393739c6490b73a158e51d4910659a14aecec8fa6f0b8790f2cc234b5838c985841cdd0787b1e962744a64648d0f7f992510c92e85a9748d4093a7f99c3261683cb64e8b))
(br 81
(k 6 9 0x1e481a848691ec910240c97359031de9ba5d06b518e44e1a0d71321641c87a1b379da9e4a4c789a0e5a85)
(br 69
(k 6 8 0x39c31447c9dce5aa7c738c7648c75aa545a92aa11fe20c8ea3e4e26e8321a8f5b8ff1ff1f10647cddfa2062d5ff1d26e6391d7fbf5de97)
(k 7 10 0x10d50a0c93a7c1fa611fa854192724eb72cd4222642a4e834fb1c25274c4e5a4a4c7071a5bfe3a10a8899250dfe7f1099f92b63ade1a3bd3744c4de1a1c464a158f3b1139d92147696ff7e8bf0718690f63d0c63bbc297134090f63bf486a3a475de19275254b57ebfcf697))))))
(br 89
(br 99
(k 7 10 0x122793aa741d53ae72222dc8511185b9ceaa1222b50479292ed2d6a4bd0942c51c4dce524adba452d5b74d043c9133587a344690b25a8d48885a1487a2643d0b0895452935c4e5a8d5192522688a174b0da28d1a44cfb3906d74c9c87a2228e1642c8d89a1542c9)
(k 7 11 0x2d4c91422356a42511738ff64a2c11aa1265162868b7f8858c63f9d4749228d24e445416294146a653b0f07fa844e4fd3c87f5fa763a48c2525f4ed2cbf4689d22ca109da0c3d322d4912645396b0d17eff64c0c43d3a2070d44440d6b293490b1232de830d0be9d0599c90ba58b781ca51a12946c8c5b98a42c8d4ec3c4a51185b9d3242d392128523e85c0c8f0a1264892367217c8781c3592a3))
(br 90
(br 100
(k 7 9 0x12a8b2228687b89a0c8f11f948ef39888bbd136391e6b18e1ae062066b4987325d0331cf643d0d29642503488fc88a1a9345a9cae862c4c62cdce647c83107399ad0244cb711ac514f0b94885ca44091aa70459c93946b144ec8720eaba6e5f9ca261a41c971cd1ea3)
(br 136
(k 7 10 0x4a4a310b49e52952129d11e518c74f849c7c8f4e9e43142ea7672849390a385d35123149f12a1f54629d4da5c2c2fa1ae794a04435273f91622677a4c93a96836386b1cc8b18f5d26e44d8e94c9d3e0ef3f48eb166e94d2c2557e4350652cd6735187ec4c5b9fe9394349cfd9b92789a0c3f51d44bbc94afd2e69)
(br 142
(k 7 10 0x2251e24c49a258f4921a63a465b85392e7b22dff3921681896a971340d261470b40d6e4dc3d8b645d2dff290732267ea5d0d2063bcbf4bbfc27c97419dec7ac8a325c499134bb1e9210ba5a06a312640d6e7fa5e5269)
(k 7 11 0x34d244345f518fd434f339053c9e1240c6b2fc1a56ea386813f3952d8ac749e261069f11e0faa588f1f49cc36df3741a8c63896a8cc7a5a4e81a9e161464bcaca5a4ea70f6bf0a32fe3f0317e29d4614e6b21c5ba8ce30d06b4b8a5a0c73a966b63a4f130a7a58a3378a714e73a8d02296a35bc2d1b29))))
(br 91
(br 81
(k 7 10 0x20c5f9952217f294a89b9d31d509a45f9428126e4b84e58b0d50a64638e68e89a21e8fa6e7310787b1c849394cc358a207232fe528d2469b84c8c54a51b0d959370739dafe1e52c40e1a63cec5458f2b8390d2770f40e3e4b4204e6a720e8f9ac9ba0e16c9)
(k 7 11 0x85b243a5330f12a9e97f03081c3d32c113d24e49e6ee99d888ce5090b64365ae922286b265623b0743c36c4696c70368fb658883ec449ec35921d63a40c7fa06ef23a1d61b2b4ca5c648bf8187fa0c28606ef2fd2e41c86a0ec963a4c3a51a2548d649030da3f5069720e3b8e941d070f21a2b90f4351a85b25328b))
(br 95
(k 6 9 0x9718225264c0d226b1ec4b87f0ff77a5cf6a113a1de9528462c44d2222ef0fa4ecd50221e4ee0ec510d62913949ed1a4d4fd08f9bc7b48b14434be44ce647d0f43486a072935a3592a3)
(k 7 10 0x11a8b31c43532a30813998e23a994889aa2299518811d28d45c3c88a1ee706b818e642d0f3f4a11294b61687a1a8d4587340c36a84434ca2ea6443672436068d51b243c9ce508738fd879e43f61e898890f222e7408970f70f4c8c5224a11120c7a592e8934c44225ce87873a26228110d858977e888cddde4350f62a6546c1)))))))
(br 127
(br 93
(br 52
(br 119
(k 7 10 0x112971374a893c7d3747aa44851f479264bab4225fa3693d4a88b2548fa228f54b244ed374bafc45856d05264749291190d5482a431f4bad48fa122b49b8db4d8882c60a26e7fb2ab48995a46d344dd13b2bb6422b49097e89bb64a4fd332f74124299cde3aa1)
(br 137
(k 5 9 0x1050b3988b3908a1a8a345f810f059893788cfc46d1566a923e9da6e097a5c1454afe62fd)
(k 7 11 0x90a4a8ea845b9527ea7f11142234439eea916a64c9e4ab3033a84fd0b34390347aa64abf056d260a90921416a22c421e3abf07d43a6e19c874ac155232425d2b059392725c789ad6e3244b898a92a947c142556220b4954afdfb1f15223612153338fa2211b094ce4a8e8508b556adc26e615691d50a364242456c844ac14c912ab523a76949bda864f07)))
(br 62
(br 137
(k 5 8 0x21c77a5c1ed9212a7b5a8ef4bc445fa0a272fd64a14236462b60a9311d7791a11a8dc14fea1)
(k 7 10 0x1110c7919112866eb307ecde1abf2826a8a1468c9193110a19889588c164e2d4234b591a4c5264e22e6ea18ec1c2d63a7e85a9431d192fd9e8c93c5d21c450a34468878eaa44a95264bf57e16e46a844382e96d1ea9142575453f5529582c7c648a1828bf0fd42942c98d84985b549422d4fd4bc163e24f370a12a4eb410e96497e47e0a7b888b526ebf02ea3c2dc0d5250c163aef))
(br 67
(k 7 11 0x9d254ad0b5325fb131923262625c9388d415fa952b42560a649e2a98f9ac498b72a62249e3e282b53c4a492b0581a3c468fd192854c85ac94469343f5928554837aa454bc4b549acc4859284a0611f31a766a2c440d62950893263e11b3181a75fa0b1a2a3a4d167112ae84a66495317ea14929454c51d8fc0d52bf)
(k 6 10 0x44d53050d677a2647b24bf1524a88f5a8951de8f6497f110531ad160b6b53c456846bbc9554c151e5fc7c0d54748d91d6e0e89828b1f46883a24958e95b057797e93))))
(br 69
(br 89
(k 7 11 0x12687a06b52c49b8c9236462161e9905a9346496a71919279ba1ea923a4dcfe5492324f3743d1aa11e23dc4dcb61d4e3055487b235427d21e2648d7888d54846a0a414b7278f88dbc446c8d2624aed5084ccf492bdc29e570581a4416e4a5254351b0f16e46bc53247449d376a9fc2a2e96a8ed4ca354248d3743cb112b2574938a6f0521a2d50f92bdd5269)
(br 88
(k 7 10 0xc921a32492a630f53d0c4690f9d8834290d88cdc8296b0711a1356a0fda18d64d1dd2f1f16a42854a34549dec93b85ad2d0f5388ec9c8d13a4de3aef50a1c20a954188fa556a27a9564883c9cef508fd21b2b21a3890d7e8fd478a93f4ef370957e8fd358a93f4ef1f2428296a369434dc8da87232d63a2773d4dd1f193437ebbd2e69)
(br 90
(k 6 10 0xa114c1f46aa22694b9428309716e223dc950eab7819428f20a8e9054744f60a978187d15341476221093e87d41a5cd22547d4990547482b5542ef20a23e869362214347d0d8291a4d8192635542a7)
(k 7 11 0x828871a60e3a50541cee0ef05778889038ed2c4464f3743c3f6869ba5c47c877683ac7e3af110d3b50ea153b0440d22879e24a9921d29146877244514871d2913ba34879e31d1253f51a20c8d8e82eba50d8784ac7de2694c847a5c254511d6828ec1420b1f7684ac7e3af110d438771de7d1113ea54ae12a8f21288bbcd2c90a5bbc34a54d61de9bc154b43cee53a3552b7))))
(br 61
(br 75
(k 7 11 0x23e3b88fc15de2554ec10485dea1828525db138798ead0ed2428dbbd421f446a3a9111da588f9d636fd43d52bf1374197e22250cfd0322290d2dde14353a3f03398479fc3292a1d61aa926e1de268fbf423efd4151dbd86a9b4fd2b4c7b2bbcd2b126e23ca721e9da36bf928694d4848b154a2250a3ca71265091b88afe5624ca10d2869422a4fb11898952c4bf12982c0e3eb5)
(k 7 11 0x20ea91e250b04839137bad43bd0f19282a961530d4c492d0e1f0339a9c0fa774889d9227754882a449d16e06445034ac78992274a987c6c224993c53a2568dbc462c0d225b7b8a11377baa44dc2a66f0f50a1c44dee8793b3de6e913facc10aef538a711aa11254394ea9878a122259aa5eebf08890ac9127052763088d42c3c495219dbc56643c9316a64c4424d6a64ced4ec7))
(br 89
(br 141
(k 7 10 0x324f13dc0be7f50953052fc5fa0b1f0469527787a0b130936384f1274796c0ed78a1ef792a267f549a41325b4783de82751a4495e29918e495ee2a4b68d3b892b2410aa182925649d43a66208f053a6923a454bde4a416268d3f8ed1ee9192982a349e93d82a471d0f29091f828a7c95ee5fd052691)
(k 7 11 0xa91225b96c91846c945b48bdc17e7bc952303046a445ba861ec720e113549225b878b52fd2317e58c9606242284499a5d341126264a143b5443ac411a9121aa1879e26b24e3c532498fa5b63cec2d4f132450c14b617e788a982a4ca112624c829fd425b7b8349428314287106931ac3c53224e691fd423c5051a5265b63848cbf21c43a0d224f1227f1e258a0a1fc82a456e7b96e072b))
(br 73
(br 90
(k 7 11 0x3e98a475431312220e47d2177d04d23bd13468a0c3492c2489a3e77c85ab3b20a869222b2549254461275212549763a15229cbf94a129146877a1cbf10577b1c54bdc4695277c0daa475292528e91d88de48e8c52a62294d342fd2f21043ab4fe43456c85ee638ec40a0a7795216e832fd2e5b34cac3157e29c5bafe560bf48a34d51a63e44505898bf0694a8975fd05df1b)
(br 95
(k 5 7 0x11d356364ba9c5b848addee23e246562366992adc8dbbd2ea1)
(k 7 11 0xa10fd358b61dcd248a34c50839cc89bdd1a4bab41f53225d2112f0d4a4d20d69912e1de87639321dec70d69734a863a31c91122ad145358d248aa51ab71071a48992b1d0d27712e25cd217d1aad122152749d63a6aa9d821f491122a90e95087554c74568fa0fe2dcad1b48a356f0523a2358a47d2911b311a453c7476b15522364bc7c63c1d6ef1)))
(br 149
(br 129
(k 6 9 0x1de368fe695886d1625b5ba5c3154e5686488d82c2482c756e910c9414fe23cad4b8349623eadc2fc7d5ba5cb6b5)
(k 7 12 0x2d5425b12284a1a8ea0a4169288ccc4281da4696d230550bdc0fe695896a2456e0d2b12d64e7b8ef0d2b10691f5425a962b71624356ef70ed4747d509115a963272d8b716e0ad90c151d15b095aa8511a5a5c2dcad4b882add0a2544c8ad4b9a62212e694cd4b1624351d23452e3a7d296695b96d42c7))
(br 157
(k 7 11 0xef6aad421ea5bf4ee21afd2d8710b5324d2fd8990316556911555317e9a5deb116a2c52e2c4b532484899236429163a9c0ef5896d4213341242690fa3b48d5096d223a488a54b1222ef63858a2228642ef4badc539031625b4e842a06ef0d258add2ebf)
(k 6 11 0x25cc714f031035396e1deb7090a226944dfab14b8ad29c53c442b6422de3aa1638445de31e0e242889a48d47542b71134b86935542b50979ba2644503098bf52e6977ac4b74b))))))))
(br 132
(br 72
(br 100
(br 89
(k 6 9 0xc72d4851273c4859e9b431cb53d9267d1298189ba36850d654a8cca49434a8de21c4a363a3446e76fd)
(k 7 10 0x11a9308324e5e24a8d51c0c227457eaa43bca781877a0e8f7381351a6b226839ed26b5042d073b9b93520c419473b8391b20b03778a714281a0c46a4c4190353a8e56b710353846d1ab74988d1f4a13d92b25644d2bb2a4c46d0aa127a2848c9ad1a4e89d2358b3b08d9fb9c8c894a349d92c0d46bf))
(br 106
(k 5 8 0x7739c5391e14e9340e56116e740c3e9272a4d693838a59521ae4e9389ad42354612e9340d6abf)
(br 130
(k 7 10 0x46a8477b9c40d4e29ca124e5618f6739c63a862614281a2c9377ad49b88ca070b778a10c78ea4c2054e4188b47c0e56b721e818a343d133d850a5c5490a9f878a86aea30b63890f039588f2849eba636bf09e9a5e21e2c718e93b2821636639d49fa1e8d98e69a4893b1c4de4f19738b728e41c9c8dc6606b3)
(br 142
(br 52
(k 6 9 0x1de24697418ef49ad4284f6518234c59ba8e4612e73c6cf149afc31cf6236789c4338c5545472518ae991893bc4c749acc5188d3c5662163a656c724a9bbc45f8ef51c6d42b7)
(k 7 10 0x142c51de4794eac86b3bca749ad43c5263c542b714b247035a89196f1b247030b791b1d4240d25465ceb318a14ee718a3ea4d6a20651c8c73a0e389d29359849a8c949ac7b09328c734e98a94c6d7e2a491a3278a4ca10e678a965fc0d6e8d))
(br 148
(k 7 10 0x42d4e4797e29678a4d039590b39e26b50aeafc78a4c3c5463c58f3b40e5640c53cc429d6a6b14681b1439d0343946b30a325e961ad2f3be0673afe4a05fa8c97a598e314a987cec5a97e28c85926c759b9e268d)
(k 7 11 0x2dcc526662c6c5fa7448d2673b1c29cb374bc4549665f96e46cf14289d1665f93b1b31c59a0ef1498c70d627636bf13a24d8eb373dc45997e1669d31c53966f1498789acc709d8dafc519e22b58eb3738e41f46b5a8855f8b713e3dad44fafe760569ac8f928ad1f626b52fdce81))))))
(br 57
(br 83
(k 7 12 0x1164bac42b70f589933b13b27679589e28291b5fa1446e3a2d5aa49eca23a465aab5326769316a648899d33746c64a1f3b29825cf7130b14766e83c3c8390787cec899df1ba29371930b162974cc325df1b0e94c55213a872158b0fadc442fd0513ac9778b14760e162c94148c849cf60ab593c0c4e889c2d6211b86aa49da36ef1de89c2d6ae7)
(br 95
(br 84
(k 6 10 0x9f10a6932473874cec839930335a342369b9dd1a08d27e0e3b994e99d877ada74cdc3e93b0788aec2167618b1d226fd1927d88877c6dce7b)
(k 7 12 0x2686b436761adce1ae062924fe7641e068d62a8c4fcef23b07498449a4818888ec1e0607d3fcd41da2635a348dbbdce4fcef1df034b8c520e9318b110d63be36e74fad44ed034bac443e22819ce1926ac64ef1626510751ba6762233722628ddee78d8469df3b26e27e0e7e90777c45769d))
(br 119
(k 7 10 0x8f64a74b714944485ade0a11a44cfb4520b330c59da22fd64aa44090b222bb82ab4325054989328cc924f0581851cdc379064b869a591d1470b9be0c314d24fa16658886b105298d6499467d0c932a3dceb5)
(br 137
(k 7 10 0x4ed1163ab4276c7419ce107371933b1931110b35b9d4612735c44e71dd2eb106b4f86b4b87b07b62a7c59cd69788846a8dce49c4ba464fc9fa594b739ad26b50ee1de460eea911aad8283ec44935a8a324d92bb)
(k 7 12 0x54ba4b116a2759274c4458b9c4456a4ec3a53e85c455a2171139c329d33b58a0c315463249da353a11e3587d0fa39d1a6b316969f11a2343ba393b4089ad2d3b35a8d6a39c35b249b88fad90f11a40c938ead4d74b17632481a34d6a31aa23b4946a22e9548a59d33b20418a9f1ed6b1118e2d576d55685d98e7740c3591a4442ddd33b41c3c8688f3162252e06b511e4ed4623d3ac939d6307)))))
(br 67
(br 93
(k 7 13 0xe91d31112542e7e978c91ab19938b52b48d11b1d08d63d2446bc6462147896a64ced119bacc2665ac9552a390d1623f4812356a4e8b5324f154c95199793b4466ebf26a6a8146b181c349d91881a75e23546aa4c2c6470309da5a6f115a840e3a88aa48891981a757e21aa90f181a348c8772fe062a48dada75930720e464c915d079d8b52b46497e9d888b116246b1c5a95a46b569313)
(br 69
(k 7 12 0x1e2a95b847696299f440a84509ad6a285630715218e9ba85622744bb1c73a23371119bb144ea856aef20a315e2509922856a1dc8508132632a19b854a1a7718a8516a86a861e2350d14286ad5cea70539e486b2439e1a8d588789a446b9d0311aa75a8324fa1351af10711356ad51237393b4ae061aa9bcee1f0d5491d18e3266e7d1630d24664a3542b3)
(br 81
(br 133
(k 6 10 0x21e3166ea720618a4f16e62bc66e8310f9288d3563221492a3aa1232e74466eb310540cf14193f0a1538f141d5e6f2b232828c773c4c204c74dd4216b3788a06252b131dceef)
(br 149
(k 7 11 0x3c4415119bccc789aa4bc62c74d5498ad205372745a98af1508b105aab6526988d2c222b5325524448528566314b741888ad45a9115896e31d430577cfc4444b9e2a14196651450cbc50c654f571923c41c5295a9628f0f1a58dea7548d58c8b114f0d5b91925247c15df03)
(br 61
(k 7 9 0x3548ccdc4e8c978c1c44562ef2a2949194e9ab13151419192a231633375991d2c51109d8cb260e21eb14448cb544e952c989cec43d624fd376a8b52e887ac5053568e1375998e6ab9e6a22677ca53788883206a718e2a50386acd935b)
(k 7 9 0x2228308d5a96e4458b0716a5886562c4c9b93a16f0524289ac511b68b5222b132bbc31e261946a962e941832ac48c952d55987392f64a326ad2d0f5388d32487c4c8c98a2d4b7838b718a5bd5c7e9625b98b4b9ba0cb73b))))
(br 61
(k 6 9 0x8d54afc788a74e8a71e2b31e286afd530f40c22250cdd6a2c48893ab589864ac5de444a92d486a857e972563247789795c45621de9756966c7)
(br 89
(k 5 7 0xa91aa78a6e879fc35446bc4fe0d67f42d6b0312616f3b0c2788572b0c278c2d42c7)
(k 7 11 0x2c4bf40c1074ad425f96e06b509bad4a1276762742a9116291a4656ea195b1c13aef3f5622964465667206715a93b1622056b2b5b91116f2927695ac4d556a5c2d5de5f850aa4ad1e2b52fe56192a929ead85ba334b839294bc82c748c8ad54b56562569d23ddeb5818b516b133bc5aafd2e4ac3593b7785ba0c8f12eef95ad58e93))))))
(br 137
(k 7 11 0x5f96a9f16a930a90e76aa761e355111276ac6493c146a8d546c3cfeb30d54989359b1c1427b5f816d4b34a0ca58d62057e7b5aa5c5f89346883d2d6a2d5ce39d0a234bf088a0d02b54b90523552a31aa4a4d50f68d12ec99d89716a64a7622354468a5cd56a64c1d262048d902124ad3a58f0526f1132542bb)
(br 119
(k 7 11 0x11116f1d16e2357614246aec50ade3b1923ae70a35094b4692773869175370ba49946e78e84de364746995a8e22b509d46d0211b1b2763a12b519773726e73c6e2203dced1aa927652bf15211651cad0b5b9334bd2915a50a233715a50c9d76207194ad2709395a3d6a07b73ab44b89bc757693a858f0527a2fd3a414b7236bf5085ba2c469374593a47aed52c9)
(br 95
(k 7 11 0x86a0e6b20ebb1524e8e908151cac7b5092c4991b1ac5bcad464dc50ba5774f07f1ee0e9589d356323c4d5a48bb0b6a31467b9bcec498a3359075d8a924c9d2584f92b4bad4a92767671081a8c9da5d6a12c3f98b3b4ea0c1fc3faed421033c4d2b50d2a1234d551883a4cc92053a5f)
(br 131
(k 7 10 0xb311a6aa2c6aa3abb16a598a163893a35762ec2e85d49ad63a176ad13e2347f49ad5aa2cc5093abb64cbc5698e2856e1378ea8576e90f12ec5dc669e18af131e762333b408a12d45461a4798e8d8e8812748ecde22a3)
(k 7 11 0x2ec7b22273a8c5da22e901a5ab3b638c713b78a8c204751a676975a8a32856e830b75495a12f0324d6a126b5518c70a16393751851ced274bad425d5a20a74b1d4220546b741cac56d373c9461ac5b8d2a38e9920f2ad27473a8daa0bf2f11b54a074f14273cdc389069bc9e0a3243a929469aa64cbc6aa8e1a31c6a992469e454a6e5b89ead64e1e2a163c143c58e5ba8e56b3))))))))
(br 137
(br 72
(br 89
(br 99
(k 6 10 0x739d4748611274b8c85d8e887cec2ecb485b9c9394a341dc938c9ce9908d969260d649d2dce2849310e49b9e4e42c1439d192328d0ef0ba589393927094cb4d68d42d0ac9)
(k 7 11 0x2770f25a73a16f7105348c54c992a31ce9388d315192a473d2c2a5462dcee1e14b42c5746d24236962355b2d2162bb9def290e70c33b87890a32a14ec23652e7a591f284e793a74524e946487a666a25a1ee3bd1e1e8d9490f4de3a0e49390a24f298f9744652993a4e0a4a4a925b190ad54a85da28c7ba4c2b94d54c577b9ed931b))
(br 81
(br 95
(k 6 10 0x8120e73b24d524243e333b23a9f8a97bcac4651a828c5648f79483ec65023f5aa7b14932529469de5646a91d414d349325fa1ce7d2863220a4b59246ca5522341ed197eb258b1b)
(k 7 10 0x42e0a6a91910a2166b73ca51ac71324a5197691d4a439c651a1cc7686b465faa964b1448d19107969274b4683291b4b7386b0d73b12924d1b1908d74a3f0523a5460a20cf746e323e88346b9ce6475053b424ced35a352ec1))
(br 73
(k 7 11 0x2b4b552c16a9fa2a522d5aa274d595c9c4a51939d825f82350729242d55abdc39ca72858229d8a1ee5f0baa707353905939ce7b9053251d4b9ad6a29c50a5c50bdd7f1b0a18283545d4194e316972b46c52e423bd29828c98c9ad6ac7)
(k 6 9 0xa4a52d59a86b1f502b516a970d59a9022052e1de46b24d55091d414c915951e0a64c6c4761f2954afc4c92918ec9276815a97e49c4a481354d70f099969aa35b1d4e83))))
(br 62
(br 93
(br 80
(k 6 10 0x4348da1a7f20a414ed8d8992361a4e89aa5a9cbbd02a323a434818289724c549ee22b508d26474932c98c9390378e65a1fc6f9ba46991dee98e919093348ea648931c91b490eab292da8ba60ac7)
(br 90
(k 6 8 0x1cc9d3dc442048d5193a204c94b96c8e95146d2d8c92d47652206226913e639aa31cd518f1d7e89f474949a4d53f8b3468a2c1c9731dde93)
(k 7 10 0x2a5494e5291027693b348a93b8a30eead2cd27190c71dc63bbe5a31c8893aef11d4e9de32970f6469191aafd1fa24c698ca8d2a3bcfd12613ea388c653a11b889a413b118c9d496bb4519fa8d54afc4b91a3f9fa214936394621c6aa4c97252a4834d26a28d5684453e3b4b6222753bd14b389ba37493abf44b6a2a354c1449888bbc1dc97a4c72fd4e8870f67709d43bf552c9)))
(br 81
(br 95
(k 7 12 0x73c6c7bcac39ca17787bcae328123a34a0e739ee3bc4ec65025b18a23b4b2369fa8a4de97114491b354214ca6a91d415113b4e689a48879ef511ceef3165209e4ba04d511b889ce3dd26738c844a344a48928622811eed59c873c7444c1487ca49d943113b5527b)
(br 89
(k 6 10 0x18f2d09923632a1444e70d24a51a4c88d20f2d16b11a594b7393c6a86ac8d1a3556a3548d265ce0be991ed43390f244542445ce2a3292860a851423790f4dc87bdce78686710f94b9ccaa9)
(k 7 12 0x4648d232d5050c65499e919524e9a8c144148da8ca48791ac503153234cb43d9ef114191f25276cb4934688323296a1e6b4b88d98f1d11b4dd131135454bb54221f2910b63c7477c45cec1050926818c88d11b0d948499ce7321a4a636698e83d9cd1907b87ca60a296fd137a5c64a5ca49b9cf396a85488125269a599446cd32b0dea590b7392e2528112e6941883d2cf72f9ee22b5)))
(br 89
(k 7 11 0x94bdc939297ba369f21a3dc678d893c65396aa843f44a51a7f7b84cca44a4f62d9330d878f71fc509de36a90bf466361d499252284e78c9ee1e2968d8e728672548e74cc4488942ed7ba741ce8cb553a324ad29252d278c9199cb5464a154223a07724e96798c8c9284e79c8f43248d3b92642dce4f21532c7)
(k 7 13 0x284e7638ed1a4994bab418f4b42d3e3248e99294a22694bad42a5ce2051b25210673a6e6152ca988bdd6a02062294bdd3eb51ee27e1ea95f8445293b552c11de3b476c3c9aa22649dafd54afc8288d948738e66a46529409191a43aaa62220d92b54b9ec7b8fe11a4b9cec15687309f1fdcf1b25239c9f1ee224a51b8cbdc609394a450c65aac711a18f1d608f7234fd3da5d6a93))))
(br 93
(k 7 12 0x2649d254ad1bc86ad4519324e92ac90ca4a50d4690d21a9f18e979689718e46ab63225431d2e1a51aad11aa982992174ad24f1f4444a4c74a95a695a9ac13a51529435532315a355524ec651a27486871a289d7eaa5927715a1e5521bced0a93bc648698f2346905355111aa889a4935a85a90a4b51aa30c742a642361aa964acc549fa2a49d27c5149d54cfe6223444992fd0a2cfceea98689f2a566bf)
(br 81
(br 133
(k 6 11 0x444a12222731d44543370733c952449022cc833488d2049a902ac93788a14a950cb4444a17b862cb51110254a86971911f2867e15934acca196c1428418f1134ace961199bacdeee7)
(br 61
(k 6 10 0x20d372a250c1488a7656d3b96a3273bdc51cd54a5661fa8528aa3aa54e1353f50a43552b39dc3c08d599de62a165231473a9ce63153a464fd3bc5997450bb5ab4b)
(k 7 12 0x20cad04b4ca8d608b14195b3113a3bd8e6a8caa118e27450b1eda444a8cb52932b149f8a12327e8a162a0d8e192589ce6aa14434e2a9598a131443d0a31e96ad0ed296c94e6da305d243e325942358258cc464a730d7e8f72473f43c56cb47bce58a832dcec468ad2ce324b58a77af64149320f2d2625998b1118e6a9828c9da34a869612f3b542b30a182bbe7e1430d11a54c8c9a98a54cb454c65ef2b)))
(br 99
(k 7 10 0xfd31438a5c1a5114f8fd8685b2226962834b04d550ad43989d9cd2714262d2cb62c4264b7231333512794c452ead11d3bd4214b8ea84d6930e70e7859e449a15320ff2710b465aa6124e524e9324d65249985a1542b3)
(br 75
(k 6 8 0x56962a59ec5a95a2c4b521e93ab652869ac349da4c92b16c44696ef1929694b4ee22fd589670d27328488c356a8314b2d8650fd4a8cb1f28450c34f6bf)
(k 7 14 0x5a92653888ad616730bf2d9825a8a11aaa95988527ca70a130a961cea739ad42d54e9d1aa7e8428eb3b8693a2d486afcba274fd4368e3549d13aad9a8b325286afdda14e734349d64aa4f70f152588739427b6089bc4449cb6835a873b0435929434d252daab549834c44e724ca110f86aa566f7)))))))
(br 142
(br 72
(br 89
(br 129
(k 7 13 0x16ebf132e712628cbf4145197e695b9da16ea92e90f39d326524e92c6c1d6462e96e768e74ca3cac85197e8d94892afc5f85f518ba8d8c892b9d194ca742369a3b494c7d19388a9464ba234ed9291f297191da51c94539272dcb641cf532f1)
(br 135
(k 7 12 0x11b4ec3b4b7349ce99076cde7673d2c439d2612532713222c771d27f5baa48f919738e93089993a742665a9d925738e7284c21ce992de4ec70d22ddd20ed8cc949196ee9509ce1a434974ed05b9ea663ef1)
(k 6 9 0x49d1b1ce2de7e638b73a6362843a8bb590ba930e950ade4f050d231d422325d738265e2771d2a139e6a14b8ca3ef12363c54663a856f0b09da587f23c9d9393b1845a94296d2c4152650c9d8f07)))
(br 91
(br 69
(k 5 9 0x1052d43a51a10f74a34f14c9dc81a0a5aa3c81881b153283075174f2418935a882c7cc53a51aa7)
(k 7 11 0x10714b2fc4cba61e43cc7839293c6073b18e828994a6072b13787a4e398e978894cacef81c2c2fe0683a0a2fd059490378907638ef094c0ddebf8da4c63a064150320a50c2c819431b77905216f128485a068d9e28d5388da340e7039da5628439b1636695f83be1643d079d9cc85bc42fd2b3be5278c0d06a3))
(br 95
(k 6 9 0x54ccc9bd2c495271b09348d461de54a8e568dc140e64ea3697070692468d518a9174789ab353dc3c5392913b2351851ca4f12747e8a177b5425c39a9ce777c6d2703)
(k 7 14 0x12647876a8d4239c73a648194b3a4a39a9268d1fa8191987bb54ec50e66a87ea1737418a10d673838ed46c41526c7046cea938290b40d1b739cc24e0a43d0542dce50b554ec11191a53e24e8d9ab23174c7778ef41cc735873974754785d1cf355389aa5c8f90b73a068f18f073d9031234b9a5060974189ea82d57794f03106538524fad577c144e9036a8176434913b1963c1d26b5))))
(br 93
(br 95
(k 6 9 0x20f353f48d11f7ea54888e2444d2222714b834c652ab52c446a327ea748f89582892c7e1a2633727e276af1f889413c51943448eaf1f81847cb4abc0e0ea9)
(br 89
(k 6 7 0xdea92068581bcfb3754bc4107769a5321a491c944d54a34919255492344491a22a30fa928e2a934926b5)
(k 7 10 0x4a953054b5112827495b8c90b16f0378856cb6555a8a90a95aa560a1524ec644e89554bc45242dcfb5b25553053b92d464f1153052322a60afd13e49552233234452ab535c7c548a5adca5bb454c145493a25a9f1dd034789f13e81a64a91530d35c8d1a13a6a9f444c3449d2f48e068f103549ad6b07)))
(br 133
(br 91
(k 6 9 0x234b5083349031de69469032068d58a8c3c5169518e8193731e1e53c9dcdc459471f78a643c8e94348f4696a09aa74dc9578aa419d6a43c9bb1d66434c73c546a1)
(br 136
(k 5 8 0x28c87942a90a186b0427542b114654acc3be6e2a51939d3786ad49b9662d5dec7)
(br 154
(k 6 8 0x10f28d52c50a7738a7354c750b041e53e548ef5188f1acef146a7738c131c7794ed550ad43b844ad4a973861132f110f459463fb548c93992b1d42b3)
(k 7 11 0x29c1e56a29d8223d52a314628cc75090f142a324b0354acc284e762878cad07142a76085198ea15882866ea30a3509ce81a3c6a8ba28d42a70c7508c77382eb5606ef5a85497477069224a75a8f14c95303079224695a86d28c2ab1d321468797552e710f458fe5a86a9f4651036a9554649473cacae8ab3763a856759))))
(br 149
(br 129
(k 7 10 0x254a306d78a9c1fd4254afc4c919232a15187d1fc3e91aa354acc88851aa4ef91ac44c91e2a454c8d054661ab705d23eb24a56e1e49d079acb55de07129e830d2b2d53c45396f29548b2d5c789aa4ec9c6abbe32b5)
(k 7 10 0x54d2c3f8b724d6b271e2638a139cf117e41a5c4dd52a39f8a93c6670d0935a8b52c458b1dde142b306ad656a939385b12a9312e25cac9266163a856e25c1e29393873a9e668b0ba2dcfaa354c148693a4345aa75162d45aaa5462fd0d16a5fa752e26ea118a8cad4e7035ad50659c9c4fd6aef13f77a5d8f11))
(br 69
(br 89
(k 7 11 0x49c93b9c63c8c5a9322a6f15088fd054954c3c235621e4931a56a10f34a068d39c87a06f14c86123486a1e81955423550d1fb2740c74c3d533b13250952888f13554f81878a64879aaa90a934ad4639aaa18c854b560f4b)
(k 7 11 0x2c415774aa61eb7162254a95a85492b0f5b9ac50871254a36096213a7d2849cb144994c8c94b549ad6a11a771949da070d5bc1c9183e98a50ad491ac64e152509cf059988192eb7246b11fa888a181ad676ef1422c43cb142c4f22dd1a7726a768ed9da861e21aa907554b04c57388d2d487a845090f62c64508b51949d62c1e96a7))
(br 157
(k 7 13 0x4e9ccc717e2d5de970fe2fe062fcef4b98e9309963acc2d60631d07418e743d4e264b5284388f2a959a8c2846aad5de0b7464ef50c0d7e16f035182856ec71352de1e7ea8c31d6e97046a8d825ac1c4bafc5a8b54b98eef4196c1de9327d6a3bd0f5484f94e49ad4e62a4fe3bd2e2cd8e6b0b32fd1f8785fc3e0e3bcbf0bf3bd2f3726e629578cc345896a9d31e2229c3c4a151952b307f548a14bafdda7b)
(br 165
(k 6 9 0xbf2cd4939c2de1e938a12d5531109d1fab52a57e59c0c2844badc88942b541850a8d4e22250c3d035f90f2d4a331d67190935a854b54732761e10f358b6a92d606274464a95a96e6296d4707)
(k 7 12 0xc718e3992e3547354c3c2fd521de54a4d3f48d6b0320a8387f3f435542738eea987a0641c5a94954c3c87a724cc59c3d52e740cba9a90d41d031662fd530f7693f4cc255522a4b54ec3c2a61e166a93bd464bcde227b))))))))
(br 89
(k 7 11 0x48456c664646526484639ef195b88f9e2a9216e99a91f3a48cc0d0b94a3413b214a61e7382d8d33d42d0724b03788879a49323703206e70b64f4f781ca632990e71a4a14592b16e0e1eef18192d485258588cc6dfac92164f65615a692a4c925ae914246e0673c66da0fe5d324ac9926947c594fe1927f4285b9fc8756a842b632e79b88ca3f1b1268b126c7075649292ec0d4f05)
(br 65
(k 7 11 0x23450c14c92068788cd1476b1e0e0c7348ed8ccae0a85ab4234993b4c983863a64a1878a18290f46505818c140e16a70ed9b93b4ae060c73a67645cde1e1653b6332b8288c9d28d2428caca99121958b6c908ba88c9b2c1464a0a7893b8cbb60e4dc82cac8292d78c1e16b7)
(k 7 11 0x1ce50b14c71058c835476fd18f05778525198390577a7cd635475204c947ad434a0640c6954adc3b45bc14f22dd1a4156a648769e4b5234c981860bb4c950a9c3f5055a92b1194168a6aab420b453c69641656b5092a3505292d55a9ae0e3f5052b446cd57e8c7121acb560ab5778c92371940c1d28d639216ac1c458d595864c7ca0a332b8dc154e93)))))))))))
(br 129
(br 85
(br 137
(br 81
(br 115
(k 7 10 0x5095a52d34608912969a8d052d351b434642748d58a0c84a5225291a19014e509b6850c249c966a21f43e942598c8a53b446d443e99d5214252d341435f84a74febf24a4e52f61962122529ac7d4b8166de732864f2a6979fd7eef)
(br 139
(k 7 11 0x2f86f5faa41f67292bf4536223263a92834a247d1ee52c52224c4ed324f5a89390faed0faa6c44c93d58a5e47d1929cb15fb2d2227ea86a882a4c9a1d46630520a9494a6a8499f4252653e91a489ac48afcb6354af15ca50c3889aa5297c4c6da48afd3a2042b8fd348918ea0d9319)
(br 131
(k 7 12 0x11abf034d4434afd2653d4b546b21135152cb43593ba3a630f09129499bc8a52653b1902be86897e87b122a8a0e322728962b249287b2365a1132d3266252d2d13b9694b3ccc448b263aed04958a7b15eb10891f58b1da581eecaef1123eb165a1ee3311)
(k 7 11 0x1f4a123a7691ac50fb190a1a6c14c908aa688d2a4fd82a32254c5649ac4963a49505a992d466764a4b1444c929505979194144652a62b268e1dafd51c4be53678791d0992963a76a320fa52cbe0b511227ac95de97))))
(br 106
(br 72
(k 5 6 0x474e741445d279ec05091de1ac5aa0a7d93839cd6b522e93afe8729)
(k 7 14 0x8d2329d1193f87e96c7f19c2531b3f85b1f8cf195f8671324991a5b6085d0fe0fee741cb6930793fa756a2344c92a28e474ec65767d166a39da0b38cd1d324a819cfb194eb0c0673eafcb38c82d9dc4491a3facd5224c83235820ff070fee704e91a44d0c9e775aa942d4fa5083f519359f47ea32774c858bf428f431fb4d3baa52a0fa3bad4a114241d063bc653aaf))
(br 96
(br 44
(k 6 8 0x4442d491acc147689182a22ef23a2b2a6cce22c5222829da0ee939988925e1ea922e8889182a3b19)
(br 165
(k 7 11 0x5f11248a9c3e8549f532469dc23a46c1ce72f87924499539cc418e63d8ef3f48d3b89146cc35388d12977a45ce4f0a93b8c5738ed4760eaf0e71a439d1d62cccfd499294743eaa499a1ec518a3ebf532475293f5224a48ea0a9496c80a7294d351a670fa2944894b433154e4c50f1deb50ed9891d3ebf4ee47448a1e7e99c51dfa2956b1b1115a9ecd697)
(k 6 10 0x12d53451cffa4a722343eaa454932c5aca331d1de18b494c87d54bb41e6b219c975489146d438cc142a48d8e83ea665215246b9c3bd22468a93ecb5da11a5ad64246868914348ca60b61)))
(br 86
(k 7 10 0x730ed3eb1476a523147f222949f5ce07f61c46329d16530e2224e7791a7d94a3230c1a52e16d1a7d82aec93a32628594251a4247d4bce712a4b9a62212a4686b4b9a4739294692e7d82ad44bcfd12d93d34d61ad4e4654911b8c89729e8650e4f295a9071094a60b271da46b9d6691)
(br 76
(br 140
(k 6 10 0x54522fd64c5c468912e8a3da453966918dca44acde2ccd2286a3a967d3d9ce2cc9d61c44628c54e966648a5cce22324c51926289729d1751d3b4b13a629666f7e8a52bc59a460f1d)
(br 115
(k 6 10 0x7dafa1a8d49c3e8eea93bc2523b64a8d488730f23b8b23283cd1cfa6754acc4e92e25c7f1f4b20fa670fa9d28a87a5e96c512e3f95e25c7f2be22b1)
(br 135
(k 6 9 0x7ea4aed11a5498aa188d2a4c59787729dfa2a60f1d1922c8c93e83baa5662a61a62848a34a93164b29)
(k 7 12 0xb38d94d4365f290f64365f111de62c742766f8ea22fd18aa6925769fa314628fa48bf63b4b2a2468a89f47f5498a222bb0ed444fa1f5923d58a9777853c44445632f11162c5c3b553070c3889531a4de1671158c9e8a107a89fcc507761aa6661ac358fac911a93acd222a63bd071de83bb6931d18a3ec5c5947b06b36ac54bb3c45fb2d))))
(br 61
(br 126
(k 7 12 0x1610b520eb3316b34b296ff18a6f1474ea5a2d461a745aa5e971108911a4aaa65aed0972628d254bb2cd524b5314f56b050e62bc7d4e85493a77272544ed96a5e7d4b86b1f4b348b240ea36c34954b84ba9ce62a49d10d3ba5c95618770ee9d2255eb1)
(k 7 9 0x4b45a84eabd622d4912ec744e8955a8ef48b2454854a755e2a4c948bb41767d0c544abd4226673162bb073b14a739ad52a3146282db24faa90c936a545498a232549926b3ead52e1cc7d0e63e96b4b0c5a5a12e71476185aabcc3a5c653b11))
(k 6 11 0x15e5da5452cf20f359145118ca74349da829058ca444b9264a859c15220eec32fd1aa91393e926106af29288a668ea5e9c9f53a0fb0507d8ba3b1948b243b8c9192834e8a7272ff4692ab1)))))))
(br 119
(br 97
(br 81
(k 4 6 0x14d359fc274fe478564ba52d34d72f)
(k 7 11 0x2447f1dc22cee1fc910ff113f4d6990ee2349135b043f8ee1fc912ecd61fc775684891a6b11a44c158215c776ad5c1326b3f8c10d63e95a7f73848b054e152d5116992aa23662c13bcbc53892d34d6232174ed8ea226b9d91d4465e15a6088b27622e729e567b25e858a6c9c48e8e771119585d49c4c92a529632ba6b9d164c5254bc4751197d1c969052292da6c9d768f))
(br 122
(br 142
(k 7 11 0x48b2464bf41e58a5a8a0bf5628f2ae7ea7a969e2628246532f6494158a644f56a525293252250d2b0fd34a2c972d42e9434bd92914a850e524ed4364a457eb70f19794a91959505238382f8e6690be39a656ea3)
(k 7 11 0x9785396f413264b0b16e16a4bc054612d51c1c1669ab706f52e92c15287e92e609474d0fa7e94628d6f414c85f92ab7648a33f5632312f2c5324bd2548d4612a8b25c9692a5fa441cc6d1f5320b2831f54a4ac7346a8d6f29))
(br 82
(k 7 13 0x609225aa0c88a4e989575b9924451d11f095aa2c849927f14d4448091d4667ad55a8972173d609ac4c48e9747fc8d164b8a964a5425e4be23630e684c2c1dd534d5b94d3fc4891aa6cc5830512216494a2a2846b1663a916a88d10750ce69160afc1a4b58387d5b873afca0906b72c8c122229a8897d7e60c1c46d4f358e6e708322883a6ade6239c97c1c3eade12a3)
(br 127
(br 91
(k 6 12 0x263150b52663b3d25647420e62a19a48627e1a6871d78a4644498a56a1c7592217291231512b34c4696951521f434a5494a351623495a871d48afc948915351195a4705)
(k 7 12 0x31636a1c753d2c44f54382ab482b048ea824a8693f488ad4c182941415628f2528e892a628b2623047f1828b948998e9f6ae7713217ec18d860d0cf62b42fe8282b0522a720a1a5052c55a4f4a1ac53218b3d192952c498a8695c14f64149120a608fd589a51e97))
(br 132
(k 7 11 0x1055a894cc4c546adc82ab4a7a8e204b72fe7ea3094a3ae75f90520a50c756e2dd9256a444bd464744c549829932f5ba0e0f65196f1d0bf5bb26722929ec155a0b52ed2cbf16542e9673a8c939ce252c997c16227d)
(k 7 13 0x9eb54c11234a5aabf3247e847bf63264c147e91a348ba20a78a833d6a89e9e49527a959fa97873a1c1450c54cc549b192f256768b10b1fa693552a17c73518d53f60b415b82eb9caca52d513f95a8616cbe9d85968698a7a69524a9b193b1fa92cfc3ed0ce6b75f9072c2928a1d8525b39510ae1ec7d20cbb2997943287613f60a0fb295fadcb0a65931d))))))
(br 131
(br 87
(br 74
(k 6 11 0x6aaa43554523915508ed98941283312a28aa863ab725a91898a872d5063afd0e788a3ac523a58946465aa9d1414c8fd5887ea663af5)
(k 7 10 0x32493952629fa8926247511a189d2a299929dc4894d5293a1fa9d24592831aa4c8a5265ea2655113248aa4c53f5926b0fe4e98a444ed264fa3f4889256491d76b151212544b2464c644c912fd11d3b476c9512c5359193f4488ed5086952adc8892d8e88ea76a2444a8c76322856e4edfac941a8c0db25405122222a5aa8b0fd92a74496a24345d27552495fa993b89d1ab5149c368c94ebf506b1))
(br 122
(br 142
(k 7 11 0xfe7e951519822ec4b6a2a3304d214efd3cd64254915bb24608fd3c9152c53214751454b164d042d4c9192a32fc39ac4fe1625d246a3a651a5649317697d1c28d12c97e86d07d518915f88b1b4914a9a48aa656f49147a082c8a34cade9691825512b51325092a44a8d9339)
(k 7 10 0xfd09528e02b7314469654056ea5080a8d6e265fb410917e8955b8c551b244c5fa49cc50a326682fd39ac45b98a0b7a6cc4accb54a3f4c11e422a96a8d6e7ea66823f41adfa73589154c52512f5b98b2d3f59317))
(br 82
(br 74
(k 3 4 0x11ea9146b7146c9)
(br 95
(k 7 11 0x2829c9398c94195c742727d225462358253cc40bea38b851c5e122249119c3e90644a8ca1909959fe3b77266245532334b0b229e5b438e846d2c6096e8316ea7989cc5b952234c1122b7398892342248d35d24234d7010574696e83518b72628caaa5551957e9280c24ff3b11e4e8524bb1d109a4a02d54898327)
(k 7 12 0xc12d4a4909a8a025250133aa47f101444aac5531262a4c76964453140454a4e672c8f12d4c9849743f91a4491e0fb154645bcc416aa9464b73ec745bc24569192dc60a22a93e91d325136d2f82dcb67d29a548fe849ac8f8084e993191828d2ee5e42ca1b4d9dadd06a3)))
(br 132
(k 7 10 0x9db551111a17d522456e62c742e89d8889d6a883648b716ed507d5bb25232f1124e98a2d4c5348c588992a30a3498ba5b8c5348549067d2762225e8ea45921667303fac9067d6aafc4e91a2360253856a3506b1)
(k 7 12 0x608fd649aabf2032f3b4324b37e91a4556e2dcb34583a91a234bb59126a3a462d4b32e8599756f490419764ec99788d05741adc4486d41b25462b2a0adc1ec73548575ba4ec94a8548339d4698cc8c3482ed45521d632b70a9224ea49495348ba6a9191a48db2d64a1a92a88fd5194b545155bb257f1d)))))
(br 149
(br 83
(k 7 10 0x23ac116ab708d4456a4c95a11d82c6416d1e415170b608b5296849052ca2d6ea50f60f2314da8f18a49cc558a652e0ea42cda3ca648960b0c82a323b64a2173d4bd3224f0512f414cec35690511d93a5e82c2c8e91d82c65822132f0b697c749797c458792dcec5063a174c915b194260b270792d91d29294c150933bfd6e91)
(br 95
(k 7 11 0x9109a4aa94234a95286aa34a98497c4e8c523d113569223e4ac301d5231d928c31f4bb2a6224746908d33a9482a3a91608c32948ea45ab27058b1491619aa1268d49c54a9582e71522a44692a254d28b7f88f106c112aa35288ccec6a9053265f09119a09ab2711a49612ff0ba918d553525bba76525094a4419163fb265e41519324b0a9b6593819d064d292757fc7522b7)
(br 71
(br 147
(k 6 9 0x1552172d504809aa769418e9e4769415363a4946a96f1d1525ac4616475ea95282609aa506222469a30519425064ac14415fe28296c9488c0586b1)
(br 127
(k 5 6 0x2a5491058da229511b4452a9712a20c5b59e0ab7)
(k 7 11 0x25ca492b470b52e9dae70952532fb1adc5b91d7384a8592a60ab711a548fee7b1897a0ac151c8092a970b525d1a54b9e9ea512fa78be0a95997c6ac068e12f2f9e40b75751cbf055bc242c4c54b92fa396ef50c52342347669a4a4a18a58c9495092a04a54698b2f4b8404954ba348083cd34994452ec51464ac668e25d190f24a9624bb144c8f22b325404b2589fdcec3)))
(br 89
(k 7 12 0x2c53ac315220d013c8202a9315866706761b9e5e10122516c358a641fd862356a24f3d4bc73a4f0548ab44e8a9528a3a4e8b61b544c9055284c9167d295523d51d3246485d2663a7929a28e5fa485d2b54d41c1522b7)
(br 91
(k 7 12 0x98a9464c24122c93fbd448abc2d5fe3fc84a3b2723a979fc1fa2d22791fe3d488a3b273fd163d5764a4889a41752f44525534d31d21ea2a3ad557a543265e52833a6250cbe12464a517e4e19d4d445fe24495295190a69752250b244894a50c255f051ea4fe3a47509282f52f9090de2fa94a0a1ef59d884c2c8ea0a4532464d9c6ac3c1b469238c92fcbd5ea3)
(k 6 9 0x11d424f51ea48a223d4c53391158876cf4b1414829626756833c15832720a24e67528978a1c2d1982b055ee7))))))
(br 95
(br 122
(k 7 10 0x1763f9a49108d3165e16529424c9193258ba8c11a791a63a25479588476929164bf452b04474d205936ca51a0c94a85f4694b2f064d0e77175198227b1d424176629288ac5cb2c7686c90ba2cc1748d8bdce9a929171152ed242ea5525a1ca522b7)
(br 128
(k 6 10 0x354469ab091822a51939d462056e29a469cea324697adcd5848913064ea512224e916a8914787e91a62d348b88d97b9d46c3)
(br 146
(k 7 13 0x2744a51ab728c4e91a11aa95b87ea35822343f48d5d8b1235528f12a54adc2263a4a51ac134bfc236521fefd1fa2eadd9215284d442cd6f2918247859aa56e75146235820ff592334f49cff47931107670e7432ee84a96b35b9a42a3175196ec98e894adc5bab327425aa9111a4e92227435a45aa55c952ae73a4eb12451e0d71739d46c3)
(k 7 12 0xd51fe2964ec128c3fd0946adc9c96e6a8234cefd2ddfe16ea324ec152a0c5b8a560a9c5b982324378c9a1c142dc5b9ce66918c92dc6f93927326871d7e89ca8c3eb561212a23b4348adc2dd1739e8606b8ec5ce79c92927622a30de848b21653ad50e79d9414a51d2291d4ec8ed3cb6c15284ec444693a4abf44ab558719))))
(br 89
(br 167
(k 6 10 0x10529c58a33110752a5632506729d497a8a59e63211554493cf5226b11a30d3a0eec354ac64a990911e51111b48c16320ed489acb192ab441879187058c835b0e4ad5)
(br 161
(k 6 9 0x264fd0d72525e1faa782c9c6a893c065e49c48adc93ab60aa524e5b94e099a0a4e538a934ac64aff1494042a93a48c95323fd270f23fd594c962245931d7e96ef5)
(k 7 11 0x8329c354a7619e48884f523277ec14474c525b0ba4864a456e43d232931d7ebd4979114a5231598784caa6232f618489fa5bcbdea1415496a06b4c95b4115b2948cbc61ac64f011527e96e64a7693848a64c97a8629faa8a64aca74910eea9618b510b3f65e93a44d61526913af50ea314fd4c8774688d4e8fd0ee9954b0d6325)))
(br 83
(k 7 12 0x30c8b1052230b4654ab524a910b193a32628c54e90124e85c951948a64445414164e12580a4441612b5858b130d8a30d1141632ad18a314504731b53248c2c8590b8ec64d611d7aa1b0b11d7ab1461c64f223642d4a245871982b043252a16a7ed05622d50515a4cac61a1ff292642556ec94042b4c9828c1132b73263b19488c904cc3616217058cb0422d2a82add4b43)
(k 6 11 0x5bc943b64a4a4d53b6032724e49e3280a9486a1625a78cbc4aa4b4f8e89507f1b49194c0448c9498823533413c64b4f8b84a4b1a0c5c2c682255e31d93bd45a88316e957a89512e54ac64aff))))))))
(br 93
(br 107
(br 130
(br 74
(k 6 10 0xa31fa43146852161ff1346c2fdaa7fc7dfb490d55b8a4ab4b5b18ef2343548e41a46b7a6949859e41ab4d51836b5562890b55b8c1162d511a3fab491a628fadec62568fadd0e2d61729)
(k 7 10 0x1de5451aa311e1134920daa1de4910e4497c4393f48d06b751ad442a226a951234ef2dd46b110e0fd7f9a4d5499094a491c643cd243c8b62af2b49cdeef478a8c4cef1516a91f49468ef59c588d26ad452ead08cd14f127aa493184d356e1463686f2251b59465824642c55a8f077cfe56ff8885b97d1f0b78fd24aba8ea4c648cc4e36a1))
(br 95
(br 106
(k 6 8 0x1193a91a4650940ad446502213232cd1aa32864751148e4e49c7f4aac494a1245c3bc8d1a505fa1bc1c63a9315725d2646c8c1c48391a06329d)
(k 7 11 0x8ca8c5485090d549d6822a4466ba7d4b4fd34c4454847a8447aa4d20e28f304fd14241cfd4ec64267417e88b60aa4eb1d1464e892a3c85304a8a32a39188dbf5fe152c11528f12647e46a31fe9190e9d8e84e90954c949da7213a812a4849a64aa3146c194a3425b1b48cff21b114292545c494df1d095aa64aff21b111258b87f2a6232d0e246886a3a4921b1110135c1c4e91b2554c8d1eb1))
(br 120
(br 106
(k 6 9 0x1fd324e91d49437a466b2328e9e5533d11a54bdc84909919258e925119919025ba0e2e4753d8fa8c94a468b93d8f8b72a454cac5bc7e3a95)
(br 142
(k 7 10 0xb70a9608a15b85ba0c35bbd333d12346d32123abaa5820d22ecc420d2392d9c548d24ccf51f5ba54928831068d9c8a92dcefac849a8e2547120d6e57c9720dde99b083be7292a361212e930794aadc92cf63ea3)
(k 7 10 0x953dc4b5014962ea301f546838b8a32021a64aa927ab71014955228d3d5bd0646990a35a92a4e93d10695232f722e5647d3d4b25163ea34c895236f722e465313d5252c8b74963e29a5d51d2584a8d1b29)))
(br 145
(br 88
(k 7 12 0xd546c8d8ff46c8f8588f28a7fa0d6ea10714782aa3e1628c4f4ba8ea1a92a3d5228454a3c43906955bad419c2d4d60aa98aa4b68f9288f8d88316a41a3c86a1e0e24a80a3c84932835b90746c4c52b9ca3683c24f52a241d6f0d2da5bc044a6bea8c95468d)
(k 7 12 0x1292142a4993044ec1cb7468b75a85bad4854ad645b8b78e88cc951b106b74c82a51e4bad5ab3d15a12e5aca51b232859528f8890b06fa2c6532092a3d6b4123615a5992ca51a202b56abdc6a9422228123e990f240906d58c840a8486a526aa0d6e35480a4b2947c80a1494901495aa20e86a034d4e48ca0286b5525acc251aa3))
(br 140
(k 7 11 0x106a31060def746c2c2b56a2b4834c83795a60c4c568993041868aad37bdc92a3ea346ca45a94224aa944ca34691f10e899bd3222707046a8e6f89bf420d0e3f6269928d3b1d1062d4ad4b87d15a97284b209940c4c1d5425a88f56bdcdf1108d54837d252520d3a1324ea0c4b9ac13ab5379e67a2748d89894a3488ab2830838bc2480c7d46d5)
(br 150
(k 7 8 0x8347ac47b93223d630b0de4b8990df591062dd2ab147c7444d4225e1a12ab11de54a16f747c4444d45568ef23f51518a1a8cad12a5189558add6b2905b9e47ea228951858a3c892355225692c452ed5)
(k 7 10 0x222ff4a454a22750f294a044a52a46d257b841c5c5bca5468d0b22228ea8cf21bc8f0e23aa1c92a3552d50f621b1b09d2c88d54c951e28f1d51892a34478a91e47146c7454c356e1530d88854a3c97275aab1)))))))
(br 97
(k 7 11 0xb12b44ebc482a3212951c642c52b05af880a4a1c501494cea391a344b5622128ea4a48ea28d465469708751897a1c3f4d68f15a589de462c44648d5192d3f5628f4b89711e2a4ee4bd241e48e21c779192e9582c7c7e8d525e3228c950d55495a5186aaa4ee8d25e0b1323a1ef259485489356bfc5892756a3e0a11e9d25282a3a4151d3784cc768e7ba8de2ef)
(br 87
(br 65
(k 7 11 0x10556c9c4155a2548ba0e9d6ac644652a4ad42b705bc155a42d134652a2c4ff16e81508c911711156627076ac653b330815090720eb79185156f2b44e0a41c8692b1630d50add922b50d1428122283a7444d3a2dd2ad58c9b4829053c4d52c52a2b42c61ab7509fc204ff4b8b1354ff4a86ac6421b415891989b253afd)
(k 7 11 0x7e9aaa959a4c6a92a24676c1cb31bd3241c99254fef116e41cfe0f6b31debe20b1f20ab322282a33133791f2cc7b8f12752a58c1e46a10435fab324d52214b750878c1c979457bacc464fd37abf134c888a331341c8381ecef5f89bf53ac91922644ab54829aaad8c96e49d19232d52326a9dcda2c5050a4c15fe265aa6b21a8ca0a3fc9d64c4dfa97))
(br 67
(br 137
(k 6 10 0x599472916651c950744488bf414f7e9532f8691f11a54cbd2794888aa4bf6acb42a4fd3d8569fc76a34fd0936aaa65e5446aa8e5f51c1428e0a3f50723a3dc453a1473dc465251c7b28c88c1dab19)
(br 95
(k 7 10 0xb50ff7e88fa1b273f5aa23cd51fefd4aac46a8d5468d58c89791d8f99caaa828ccc5fa9d111478c94460e41c78a1ac113a468ba3884b4a82a3233b4aa8d92a3e3a3f45050511b317e92543446cc583570e247d2a3c4b50d68d92a3dfea9)
(br 131
(k 7 11 0xd516e54d05191624653a6ad7e3ab503ed7e3a444264a9276831d86b24f10c94663a831622c6627a88d2d6122d48f962566124ea368a23a9d264b51324e952c925eac8acaa49d13aa8a8e128d15228d924c41c4ada296a51c251ab18688d0a346c25e323)
(br 89
(k 7 10 0x1fb052d51e46ab4889aa379e23f59203c97e0a8f2be0bb2537b556a2b46a934978f647c950146aa47e91e97a323d497c343f4f6ff6488cc95e29920a6a9e2324f146523ab85a993291528cb54f1b389ca34869e26aaa46ac668e414f10f19188d64d9c78aa23563347848b53c47eb25eaa3)
(br 143
(k 7 10 0xc114754b54b7424f50fd16ca312b8ecbe4628c46a748e9aaa97884bd1b2914654c742a63a84b5415325404b6b15a8a91fa5895a235091aa7ebfd53490a95aa560a8f1aa12346a6482b547fbf562464b541482bfd5a41464c747e99278bfc3c44951a8f8e957272fd7fc8d526b)
(br 71
(k 7 10 0x434f513a51925549631d25e49547090de35613190955885bc255a1573797c9554c1446441a4a8d4e81be4b1d09d6ac2552f124a6aa221e4898e9ea1eb0b49cb7588356173f233470b6b720b27848979fe525259396c1bcb18e85717c5516e135f2128e9254691d58c8d52b5)
(k 6 10 0xd52c48c9196aa74235194ea6441612ad1678e886c8d05252a8cbe128c90d21a78bd4b38d5aac2616a307d3d456c265213f5556b096a88492eb524696a0a4bac4ad2661a162c921258c1458ad5feb7)))))))
(br 62
(br 137
(k 7 10 0x1fb1d07ba2c448da232920e2662225dda1527b12e99868571264693265948948b528622ef3f48d40cb40f69d8888d30446c6d11948889fa444a3bf4de9d8e837a643b8814194745cde9d24e83a4dab190549ee222d4a97e81a4fe9322e338ee8d0f63491a9756850a5d175189528dab05)
(br 127
(k 7 10 0x4148dbdc8d96e2d5aa2371d4452a435ee17c54a3c47953113544a9524245ac4506b782cac5a9e216a8f1fa974a9272dc4ab54548a92dc97a4bf60b1f11b4459278a7a292a3a832b054cc63efd82bbc5491a778a93be22234a9608b52128fa75aa25ca09929d0ce47aa5fabf)
(k 7 13 0x11a5a88f2de3a2d5aa355e216f2b47c4ec1cef64cbc41c919394bd3b3bde28d8ea222dcf1465aaa308d8e99241cef88838a5c8ca75aabf0a4a8e5f1ab27958b70b7a4c6c56b563e28c8528a94ab51177c144367248dfa45c839fb234c8f123448d32b794847cb47ea0f231827eafc77982f18e877883c35eeb73f592f5)))
(br 122
(k 7 11 0x3c5825ba842165bc8e3a22a9e9b682256f72528ebbc8fadde29911f4a84aadd4228c43506b73f532c92168e8b14757e2165b9fa9924e8d16e7eac6460a346c8cb51624a8f728d1a5aade5224a8f8c977adcc116a50562fd7f8952841bd1f8e891c9420c6b83ced1aa30235ee9ed064a1de8fade521de28e3eb78ea65e269)
(k 7 13 0x78bdc5896a508a1469fa19c8f54afc4250556a226a8b51756e20b273dd664947bbc424e4e15a2e97c9554c151e2228d91f275fcac6a96e7e91d3f56216ef19e92730484a92d5292fd8282a51f25304d5292fd5fc7c25441ac56e3f42de4a88a55924942556e0bab74ccf5e223c97262958ad93c4419c978fbf60a15250c9c7ea36975fbbc15a50a4d172367ea5e0b13)))))))
(br 69
(br 95
(br 97
(br 81
(k 6 10 0x2348ea22446aaef464a922276b14888d591886bb4d5446762a44e92b1931636f7071408938e91b82853d3b34b1622d711e8d86f23552234ef11a88c653ae7)
(k 7 13 0x7ebb43f632752348c88ec65aed513a8698a275de1c48d31636254388b29d7e84e92b273143c9113fe72fd47ac441482926ae4349289d95a1b6d12b46e932709dabbbe222744e63e3b54192bfc4ba4e6bc6c2ae7735dfe35e368524693892a322af23adc75113b53a8690124f5b8d893bbd0d2b7257f99dfaa9))
(br 107
(br 106
(k 5 8 0x3a91a40ad42556e4152946a8c94a123f91a7e8818ca749291d4464e4684d49488a3b392d632a1)
(k 7 11 0x16a73a8c43552254a90ea80c6c7ebfc4cc80ced530d348a110d3aaa5cf111424a8ea2331b738b528449a8cd3051fa274a92e8a120ea91469312a1e25aa5552b7348b52743fd1b7e898bfc7ec6d8224a5524a4acc4399e2a5c6d6ea93ac748691b7e8c113a2754660d6451a4c2924d548a960bfc519252544d54ade3a3f4b746e0a2a41cc4acc552b7143328914e8869956e1ea304c69ddf50249a8e528d))
(br 127
(br 91
(k 7 11 0x23446ca46a91b0904394a12690f134a546483a9052ea463a0ef3147d0d2451aa71927683eb24134fa5d256a5aa631a46758e8ed2924ac748ecad0d10d6491f8e91f215db2522248e3aef348651f48f8b392a1a7721a2bea0a1e77929de7346aa47a8e2434234ef251c5524c4a0c7d0d538263253bcee38aa40b28d3f6628fa1aa72629543898bf50d0b58e9fa86aa432498ad63a7ea54d2b1)
(br 126
(k 7 11 0x43ce444a729711ab324a8d88d8ce750ce878e88fa4b4924692a1b4110f313493124a98a140fb398fa4a8689d9899d1aa9093236758e9254750d20a64c7d1b46a9c1064acc6468f91f4b9315064e1925d538772829510d4968298a5cd224eab94c4a99d0eb1)
(k 7 10 0x3243aaa41d50d549a455e1ab10d25891b1b16a938951c5621746954a3c389de4a51a3bc86a35424754e1f455d4346ceb1d0ea6924e43a1e8d54b044684ec451d16b09938b11425895584c9c8d9288d8689711d4b90eb12365253933a85ded5)))
(br 122
(k 6 10 0x2dcfd4349d10d5bb242760e23d0d5b88f4349d7eac41ee8d518690651ce3e86a3455d0a4692ab15bca42d4a1348fd252a3468fd5888d2c42ae952d49194895789a56e14ea312a0baf148add931d)
(br 132
(k 7 11 0x91a75110e64eac413a86c8e0e1f42c4a9438e799a76228511558a3c408c934882d3d1a2768d5384ed1b1d8388d464ef1922528d93b3b46a45cea3105324fa0bb05325224a5113483eaa43c48f2e91f3147d64a463a1f429d0f0d1527346829e3e839cd62b71274b96224f2b0b59391b07246164878ec653ad5)
(br 142
(k 7 13 0x2c4a91625493afd03e8baa9788a711aa986b042556249c4ac64ef50b54588f14a81764af143552b72763f63e4edce15275182519aa6f14e548539ce83a751a3550743976b213a20f1b549d4525318d9194ea34d5918a714ec11cea3142d5498788ca918e6a90e68d1494c6363991f1656a690ef0fa47967498d93146c9326277cee522a69daa5e25d3556e46c9d11f24d4e73a8c3c4ba918ef39add9291)
(k 4 7 0xfd3242028d5b9832908d5b982237197ec14d5)))))))
(br 89
(br 130
(br 83
(k 5 10 0x2bc35d0a468a1bfcba21f43398d72961ab724ea5c6c5b8ed15f0d54c441ce8a8d9fefd)
(br 164
(k 6 9 0x8e91e35ca9888f728ed78d86bc2c6ba34a96a8ff3548f35d6f2b10935e3646cff35dfa0ca39a127faa446a956f1f1ae889fa29ea3b5e3635c73aa446a85ab19)
(k 7 11 0x8d8f2649530d1fa6ac6454a121ec858d8a988846a32a111aa96acac5899224f43548b122509222c90d58485bc6cd5a0a22a99591b10d3f552d58c9c43f4d58c94f35e1a35452ade56831ae528c9a694128a5aca42de96506bf2b28e96a7a30cd7a0c3461c663635d272dd192527fa323fd2786aa6222c446a844f4bea9162508ff30d530d0c354943196a87fcc493c65fb5b)))
(br 88
(k 7 13 0x52a12771524e8e307152fd1fe619ea9928c7f8f52a4e646c7abfd0d52adc6a84e9fe49dab0b23646a10fd41d258ea2294883cc454d0483d643c93254c7446ca61a294c34e82dd0680a95aa35443c94ada567b05091b253b94f43132528f250d1ab77fc3c4361216e7ec35ea0850ee2ca364a434e2a921ea77f8a352b2486846c1d0d54a4e859451530d21a85a4ed55290d11f2515262c4586e7)
(br 123
(k 7 12 0xff92a230b14a619ff1b0ed445426488dca50b789115ad2c618f530cd749e5230e22324f17f96c98a5235e222be5e4adfe14b0d222d70f15296e1414cc3592f51e2ff85a0c223074064e2a48d2de62132c50f14a5324a64b0b2ddea11b257f8af16ef50f546b0e9623678cc43c61620ef14a51af52362364aff42c8c4365e1865064e993b64a4c48ca9ec31454369e47c9e22e7)
(br 81
(br 107
(k 6 11 0x5bb5420d4a6abc40d2a952ad48ca1a52e3e4052587a342649493a8d296a92e94ba38f12768d2656e152b53c42325d9da0d4b1d252355521aa4ecee32e70d55095f5a89db561e28e98aa5cf11)
(br 87
(k 5 7 0x324b5232e70a52660e29f0b73c343b54ea39ce18aed83bc44668e465ced5)
(br 122
(k 5 8 0x2dc276463c63a94a3443a0e5ba6446a163c56ea50b729e5e16f1d42de214e43cbe52c9)
(k 7 12 0x32439cca788f1232e74ea641754e39d232ba349dadc6496a192a12642aa8ea986925788b5285aa8711f1369253d0651cbe1e286a868d25251d07869e2435cea9107191e2b79888710678adc8da1a2344690d34bb5e30720286a32e79da945a9e2889193c45b90d43c8c51de291ca51a21daa434d52d48396e85bc46ac654a2d48fa326d12594a350d64925404d520e86aa46ac64949aaa7c2dcf09))))
(br 151
(k 7 10 0x2130d14a48a744058629612d508d4290d4c88388386a9443abdaaa10a526294a353a1da21d322956f2b868af12b54b0c4188d80a95ab0f11a43884c44f6152a5478af21a4260e80a942a61e40696876aad44752b05d8ec94f54c87a9756e4252b8d85790e9910eb786b24080b0e1a9921a24ea584b551a2531123ad541c47c045388783a570d5482161aaf2224050d4cb0d8ae7)
(br 158
(k 7 12 0x2a56f1d29473942ed1fa4650646d4223ad749c48c6c928833d50ab7789591db450e64793a78c75ce9910b465ce1e220c6f8c954fd4c9271bd5248c932028ca956a464af21eff508a51bc1c552b5152494aaa14382d63a3fcd7868c335e32a91fe475196ba84f2d5)
(br 67
(br 165
(k 7 9 0x3b5521c51b0711afd04d46adc1ed1a42ca98888eb256f292be8c8a5071266468d3b60e4c5194944a4ed4764b1f14a76c1d6ef108d2d4e22dc5a9c6562352b80846a644696aa92864a4b5251425ac760ed5)
(k 7 11 0x6d0c9ab8f68d1293fc5ac3553110c92b6a7a661a43d237fbf4468a78684051a54933233b5e3071fe4c8949fe51d2b20f3b86c3c41e1a7fc8d1a24a95a9d924e476c1de2b708ca34b20de3c9547f8aa2ca353212b269e49290f26a355209aa95a88e9350746426c3476c9542d5))
(k 5 7 0x83a641363ab71328f13264a2222b078ec6c809014c9928ebc46183790f5b9424cc75aed5))))))))
(br 83
(br 88
(k 7 11 0x41487a3e86ad47eb2441d6a829cf090b55ba0e4b4b521e7921ac97ebd44161a7f8b720464ca45b9faffa587ebfc41d2b56d6e7ec361e435ce870c550cda2ea1a18ab521ae7838a1a3e39e1b0b3154625a82a5c7fad48fa1ac97eabc82a1e39e167791a4b5053bc73c2d1e43c0da499482ccb54b9c847a3f4b84ad56ea5)
(br 100
(k 7 9 0x9794382abc4148dc752221d057f8c57a886cbc3fe3f0557bf42358a53d223f50e4a50d216a18fd44ad4c557a8c2d60a1298fa1ab523e951e247ca5a1f317f895c3e1a8d438469da2ecc49396a39b1421e5e1ea8ea1cffa590587c7d22b7)
(br 90
(br 82
(k 6 9 0x42c849de4264f2f21688c144a50547632164a1d2c4351b8ca5239859dec125243d4b43919424a69660ab7)
(br 130
(k 7 11 0x232c13f4b705d609fa07554a528cc9d6e9123621c735ba230905bcc52960a364362247dfaff22249d0b25286c65827eabc3d8e22e9312252911b2e90319608ef0f743213278888cc6c98bfdfa0751c5234910b398ae792ae2af1fa596d6ed7)
(k 7 11 0x3d4d73fc579ea122c1359192dd0e1ced710985abd460e28710f39daea346ca46096e11e399ae42cfd7f9e69621ea5d245bc24a5d6478abe5e3f4c12dd0e274fd10e51daea32dd1b1d0869faa357873a8dae8494b4248710994abc43902d72e90f21a57cbc43d2ceb11)))
(br 96
(k 7 12 0x4c4911fe43caca36e76bc44738e746443a1ef13ac74438fd087428eaa9578e748bb4508830eb1d488a923f2914347e53194355e23e86ccd2b123414a4869da7ecc44a8ba3ac75fe4c417663591231912b291023aa25af0527210d87a0a8325e520af290ae86c151d39c46dce4150653d0d50c2e32a5)
(k 7 10 0x1da8e9d48e9daf110f39c1443cf121f0d438f143c33d2dae8d1ea3c5fe415ae87a540ff2e85986c1506434949fe869748cce51aa5043c5951b5c5ba451a39c48c6423287a8dae48a363a142af35e221cc408f651abddac5)))))
(br 107
(br 90
(br 81
(k 7 14 0x46c1f56e0d3313d50921220c9d3d4b35929673d1c20cd23c4e2b7468832bea1df5024351943c44c7d4b2911b10eef2e8439a54b39e8e21a78a36693556e2325f3bc17469a5a0d4b1d2362932d1fa7792b3d102898f88687d6a9345b9df3d226562dd1950e53052363bd256a98a1f4c52a6521743c95244b54404f281b0a1311)
(k 7 10 0x3f519316227b105444ea4094a8f0694392a20cef225190e32982b041ed0e29238cac38c6444a4e8cbbe0a2234922493ca486aa5eed51056087ec14f61494a616f70a11c657056aabc389062922534349d0705528425196aa3b4b0d5ab931878fa875490523446cf18ea221e257d0f52d531d25b11949a52ab7))
(br 91
(k 7 12 0x1c4949aa870e2a320c5647d549320e31d444d504767b0b418e2993c8711254c50d52d3b94a0d463548591b294ac3c92824b0f41a8c0ca5d06e8da588d1226f8da1e959483bcf2478e2a91069929427a992969eca5592e837a7a999ca563af106a9465d4a8832528d42c41c354b05)
(br 87
(k 5 8 0x10f6a9e23560e953dc3151d7894273a8c10743859fa4a4e305)
(br 96
(k 7 12 0x1dee71de8710f94a548c89520cba20e1b050d54a67a46529a594b1ab3d39eae284254878ea962dbc43bd0e4452ae7999197e93d2250d2aec387aa40ba86a361e28f4b27b0f47de2354869ab191ab0f14a8f8a51761e234871c68ef18e8d546450dab0f88919262fd2528d1128fbbe0a24a8dc74afca488a3a4a60223662a90e31922a8dbbdcea3)
(k 6 9 0x4444b9ce9922219c4b9ce4ac6d324644ac3cf16a83e91a8ebc488b9d463c4e70e7519498290539d2b1b0a93bdce4bc444b91978b554ac3)))))
(br 119
(br 97
(k 7 10 0x978cea92c4439eea314694877294a36ac64146479826f52888ca4aba221dd277ebfc2932352cd6d5548ff1fa8f58c140fb33608a59adaa3543ecbd4a47487246f751bc420af16087d51497a8a9d889115284ea3d621e24e9f448e52789ac529624ea3d46e7)
(br 91
(br 127
(k 6 8 0xf23f52a4c5628d15248d2a23a9558b244389eca48fc752af110e4a83494b1d3567a14a7713134a548f58ad48e858d2c978f8529748ea22b59584c5522a54b4d3f64705)
(k 7 11 0x2e9fa6ac1495264a311f4a85ab54fa871053c69a414f1b18f1438f12349720c4f4ee478fab58e8788595a9dc3554b5a9f44451d6aa528c8f778a0e76a511d5a8b16487d4a45aa3c7382847aa447a95e3090c9a285353946c8c52d2258b265214a4b5254f53264c8c2454a21d472916a51c75e2f5))
(k 7 11 0xc9424415fa528f139c8708778bd546c107739e3a7f8e73dd4a1f4a1438ff13d3c54a415fec1053529fed5102424a952a3d2e39c78a3af51ea8889d8e888cc5ee23dcea513a4151d789aa275428751ad4948889326ac74b51b450c8fa0a62fd7f8fd354a128d0e0da4451d5ab543dc875a88f8293173a8d4ab1)))
(br 131
(br 87
(k 7 10 0x162b50b138b9c5885f8892517ced50919315ce54ce71fab141a04528c524e62ac5421d43ac445ba948892d9ca12b15a9192a4c573c348c919738a4c9ca946542474fd23b1914b5bc256ad50a69a54a2a4b7a09ce28b2d6a8c525a92cec254835b86962cc44bd4187c9ddaf1)
(br 91
(k 7 12 0x1090a90d580a951a2a4a55a9f49506a8a586c3c588b18d84ca1cb1869ab2346897a9446d0d3554ab15a897a94ed789dc4bd4a768b1202a55aa3c11e86a3a997a89948911474869e32f123589cc7b8f14a90d58c9ca29e21ee596a8f7212b186ced4a83)
(k 6 10 0xed1471d0a92354a1da73aa48ca1a8d087868a139e371d10d8ebd546c10958e9824bc88a32a51531d08d2a46b97c25aa11a7a90f1d11a476322230122552a551ad49196a23c8691a835290eb1)))
(br 143
(br 71
(k 6 10 0xc312a7e942b12d4295520957fc14a55a89395248d8b451fe52ad4415867fbf562970993c89129452a5cb54a8733fcfd14552cb452ad5622a4910849fe5d549623fd4b49079246a97fa560ab7)
(br 59
(k 7 11 0x30c12ea961878cbd5e246c32471d216f53fd629911d3b476a5c7fc15863255e474ff5a886abc91a0ac3091ce56a2bd9282bfd62fd0f118a54ca6627a90d0af38952f18e8549fb4b1fa1fa9554c15fec11e2414e60a92956a64a0b0dab8255db1d0f14cbd61e2c4f13242a4a5a492b0512a588a5254a0a46b15a8b125592294a9247492560b577f82561e48bc4978a69faa982962c9101528694aad55eb7)
(k 6 8 0x15212f2f57885c8c94c3d629928c3255e4756a2369520aff58bf4294ff338b515f0f938af2d4a1438a915e52c3c7aa3a46ad47fbf52ec1)))
(br 149
(br 71
(k 6 10 0x14ac11227a9fe1529749cf739d4ab508589739d534f3fd2752ac4828a55a919162b512252c164e14b0515252962b57fadc39c975289392d62b9d62c3)
(k 7 10 0x7f9aa52ac46aad4a796235486ac458bd5eea3162609196a8b142c85b55ee0a5415e2c1216d573abc64932529622be0a16b2f3dc5aa1e7bcec859629790b2c5eeaf94909276a51ee3eabdaa132f525e3de7693a9429aa525a91a0a64ac6ceaf868a5122245922960a5ad9dfeb7))
(k 6 11 0x2d48ec650593adc6096a5b88c8f74bde282adcb110680ad64ea50b78ea16f50833c56e47441c3458c956aff)))))))))
(br 97
(br 95
(br 81
(br 141
(k 6 11 0x4950d47c3e93d3888f9c52a3541c54a6a91b291ef114ec6445cd73488d4ebf421529444d22443fa544b9f4850f735cbe895291aa9089214d21c4afc751ac5)
(br 149
(k 6 8 0x224812aa98a3446b1444902469ac3c90223ea5314e224a4518b4d25a5c3c90224494a1a8d35a9c2365211b2910938c764a13b196a886aa434b1622d7)
(k 7 11 0x88a53252622a64b170f54950a84c8c5454b1f1da548d50f244bb44a511495ce8ca053a04ec44fb19528d51ab191ceef11a2365214a76cbde2a922276823e4b2946b14d74b07d11138a053a1bc3e912a55481a51311629012027f1c5190d221af721ad752886d351aa9089889da14f0d46b14d73b)))
(br 106
(k 6 7 0x25633c9c8c9fa46cfed7038c64fe478f71de7735c80a568f4890d47c38cac2d89ea3a5b38c652ea5)
(k 7 12 0x40b14a5bbd3a43443a75525b12620a27622b33f8224714b94eb11133f8e2a5162c50ee6b8b11d54ea92dc6c0758291aff548b119c0ea9754bfc38a2225ea7769629da592735c3a91aa71221d54e246828e2754b90146aa453838aa52eb18dbf4939ce1fc0e2759389d1052ea46331b528628ff1b0f2fd0fe1fe367ea75628f)))
(br 75
(br 83
(k 7 11 0x3151930458a6447e0afd28c444b14c87520a8ca4582222769e48151cac7e9821fb0d52d324b5198d8528eac18287fa649398a7ea15623b48909962a14329e28d5196c165463fd3216c60a230f10d46a8d5246d394944bef6994444a91b3cb9c51bc58a2550513246a8c4a93b118c88fd14ff434589da235521546d1951b435332d13b28c958e89588c6447cf28c91f54c15fa7b)
(br 107
(k 7 12 0x1327d12afd25216e9616e3e8d11b8ea221e28d9d42da35820b68d5184b1ee899471b4c895a2471256956aaa4478e20f14a4e2a312c3e96d8221b3b888956a88f2547b9464aaa444cb6354ee478f7414e3198da944787b28c8f9288787b96b16222548f2a436946214b6445ce48d294751196b1636b1)
(k 7 9 0x6aa5552589ec8c952414fd58c6c264c121a7faa44c9fab12d886bf4a29fe86aa486a0a415fab13d91921a435fab11fe3f922435fa0f64cceccaa98dc4c4644acad4a46ca320a3dbf482a5a51cad628f)))
(br 115
(br 141
(k 6 8 0xb6c51052d947190fe528ac9fd62244c553cac628775285f5494653c4c82895529620e6c513a48c654e4ec4f471276aea3c6546d7)
(br 149
(k 7 10 0x16252c341ae7121e1aa916629c2e8f2b33bcf69d15e49859cbc8cabcd62bc498a740cbc314ef4ea1b113da648c95e20491aa44bcca9194929414a52644991a3f83b43aa61a1fc1f5264bd0e3b081948ef76a227b4eab4499525788ca054e0d743aa4af232a778b045694a589822b5222c4fe8f)
(br 61
(k 7 12 0xa318b2509d2d90d51c6413b118c8c52442ea764a49511adacc277254655a202868a5a772992a349dc6546d70c5888262a735d468d3149d91132aa65211aa3043d153b97aa61a4a51d18aa59199dc9462cbc52d8a8cc453b131821e2c112f4ec455220476892c4d2f88a748f5689d3c41f6928c89d89895989244e9e244c6ba5c9546ef)
(br 53
(k 7 9 0x2267788d1e2b392a643b5294bd0247ab444d0d22681569272265ad67194cabc3bd1e23d5a578914ec36876ca522ef53b046b92543480a1a52ca5c8e4ad712540a1b13468a7038a048d539af3b8c9290ed476533f48c7883ed2494c4c3ecc492264b13b48d92d2ddea3)
(k 7 11 0x2049d1530d56926444c12c44093a49ab5de12652b044e92949ab5ae3144ea2297a64868874eab478b054e3144bcee44c92b15269913aad5993143486aa51920289a4a3c5522a5199db5c3eab62cf2989bbd465b)))))
(br 120
(br 81
(k 7 12 0x14b21c60d1c2750223b1942d32257730c59c91792d2c6f43d1a2a487b15daa710d4ad2522e919aa4ac91c058292d451a27492a344cc74d529632294a6a35251324694b1b355521c58ad714b11b2b8c86b947238df2b8e853539495af2b08552dae7b9ae4621252eb32f4ac1f4f57bc8e16ef)
(k 7 11 0x1aad73bc12977b060a8f016cd6d524a0fa8d6086b6aa1dde3048ca7a7bb5423b57609aa876baa4af0f74c84667a52e029941416e1a4a4ed92901123254cbde3621e2ae87cf6329d10e1ec879588792aa5aab31058d94b46c359de4750f95a1b2f4c842cdb4b0ef1130b369bc3b6570f075548ed449325296d82a7))
(br 70
(br 135
(k 7 10 0x152870d614654c349d15a54b550f130fd10d94b555248d0512360ca494b555a2522526b91c94fd24a80a3294b5546d712f132871ee4a1fea90899edae9d7e91922621e4aa96aacc4a502475314e84c90a95aa61a1fe86aa49d1da8592b86a8e4a1da858ed3da74928549ee62ff435faa7)
(br 145
(k 7 12 0x6bb040b6d577819cd62db55aea905b77882a445b6bab435c9d25f0d54855d23294355a8715a2c53a8f1fe8d93a048c2def25354fd23d1b398808d5101abc6d52772dacc0b11d99eae3546ba38878f8a59ac85a1c85bddde2c505080ca672252ad929aa5b1451ea95ca6725455b1634543462ca64a5254b4ec80a134d6a9ac3398a252718cc6daea3)
(br 130
(k 7 11 0x6a8d5a8ab45994e4351b568ef46c1133396c89a3e7b98bfdfa465495448fa566f1de44d1f3ba4c8990e93acdaaa92528c91e23c47a371911f295691321a8754b04425129486aaa4c1ac91b52843c7d0d46dda08f4354f1f21b13129354b63569652b5ea2a3)
(k 7 11 0x44cf794ab459bf43de531b037ca55a435fa1ef298daa44a63611359c75fa9d252252875488f52b044e8b5aae55e16875489d59b544091e4e9aa43451c6f53a763a3547b8f737c941bd4e6b9ef1b9493b4950d14f1b15977b5616a3))))
(br 130
(br 60
(k 7 11 0xa2244eb410ff7ecc51960a9cb10ff46cd5488fd12319216ef1fd1ead2228d92a18244d3147dfaff14e1d5671b1de59d66d549aa43f5ae778246d777cac58c2d1e23c8fa9c8cb5e3610f1f44c47912439eeef232246ef56b5daaa3)
(k 7 9 0x4c46a93d4c5fb1f23228dde46447bbd8214eff23dfa2b4899de59aa5ab4b21a28d1e7e848ab477aa43dddea36ac2c518ff4355235c869fea714e51a3d8210e47ab44aabca310eab946a96acac5192747966245ae28ca90fd54854c7d2b489d54f1b))
(k 6 9 0x6aab43551156b5c232d589858c447ea32d56ba8c3fd320d73dbf495c453a0f69d6aacc3b4819788fc74813b476a74ff7e8153314ecae22a7)))))))
(br 89
(br 133
(br 81
(k 7 11 0x6ac4464a9c495aa4352564b9c8c901465aa869e243cf15b86ac65cea51aa4a45bb56322dca78682fb543993a6ac961e2946aa4a8729c46922434f13550eb78f852b54a793bb0c3444855438c948c95cf1d1056aa023563241480a4b239793d14e4396f4b16f238f84693ad5404324d5a7c95cf090b12953a1329c96b4148e1a12534ad65229cf7099a086f47e730d6488ea534347c5b8c9539237bce5e2f5)
(br 87
(k 6 9 0x21aa508586a847ba742449d5aa0a64bf482850c34ff52ab4789423c50e3265e19271495ee9920a4e8e74c86f20d2f264a78f697a850ed5)
(br 72
(k 7 14 0x8d96e751597e8ff5683de82ff3c4979ef295ba34ac843a3643ce6b712794a372346891a329d0d7918873dd6f29418ac9ef257387a93d8eadde227a2364b0f3c5fe990f13dca11ee835ba5e3dcb528636a511b978f57bb240d7a1ca4f15b9fa29ed747e3705)
(br 78
(k 6 8 0xb13dc39d63091ee7d0a0a34b17e8a0ab30f3c532f511b469194c90927b196a8997b8830e6e70f50f639d664b0f58b5c888b16a886a328d2d636a5)
(k 7 12 0xde6488f21e7ea1e3a848e7285ae670f246a1a0d749d627ba364a355ce1fe8ed0c3fd1b2587864a1eff35dfa731fe528a520292a9e8735cde06992bfc6aa940b146c95fe6ab5e1e7f10d3fd420e6a77e87fa355a525253fcd707f6b8d73fd0ea125e55c84cbd0ea56a8ad20a731055495a8720a7ba951eb5)))))
(br 141
(br 72
(br 145
(k 6 9 0x7910a5b92532532f710152afc2fcc952a8d2f20f1d13256842bdd012d92710b071ee5b4985bafd0510af73989dc1cd71295b8d74284a603472033f849cd468d)
(br 95
(k 5 9 0x4752f3fc4145bca50152a5e41435d465bca51b6b08d42929295465bcec1fc8d429054756e93)
(br 45
(k 6 9 0xafbdc8e9daa105d8e94ab50a33de523fdda4f63af111d5191f978629fa8ca9d2789929133197bb2447d6e11947d1ab7b59090a995bfc7fb5d133d8f715a3c50b27127959278fadd2705)
(k 7 11 0x3c94244d92671ae7badc7ba26294ed465423dde25a87fadd2747d1944e0b5f03fcd77b84cc66268d9483d8bab53c63a1eef17685696e93a4c7f8a4addae7b1ae93c643b5294692651cf71382884cbc8cc14f71263dc4d9247))))
(br 107
(k 7 11 0x294b11aa3da845394a5183c54ad52c5528905fd05191e27ea327b6a962282bf152f14654a146a52c6469d0f72a4aca3a46646a378a644a5473f9463f50527e28d6f29b585a8a38c96f2916e28e8f053fcf62971d4043f8bf5a947299d86d2d4809ee5b16e17d1935a8e468d)
(br 82
(k 7 10 0x2323fafc94a1278a46356328d20a6497e11f27123478b146adc789925888523d7f572d85b8df052567bbc4c92261d4b7b58b79dafcfea9053c1493afc218b6f74789322641d7e7f6aad4899232f82a512428fe4051b079d84ec9a850e29d93b2fa356ea3)
(k 7 11 0x274991523dd468d232414d55aa4c50a0a3dd923dd6a7b1054694215a8d5493a2dd4617e829628f105324f65896ea31629d06fa3a7641e4628ea35ba34e7090bf1928297efd398f14149fadc5fd5c8f8f14167b272d8f71eef11ee3e8be89c14fe1eef12fd3a23e53c151324ebf05b3dbdd6aff))))
(br 61
(br 127
(k 7 10 0x54a3e873dc4ec5bcae4a58a267bb249ea3e1acf792bc43f51198a5214e6bc4c87152b1929311fb139d8d51594a5ae5bc951195c3c898a9227439491343cb71130b75b54c442a56b89bf66235498bf63e0fe29d5311152d514d48ade5705)
(br 87
(br 106
(k 5 7 0xb50a3c64e29d11312637c65ce99232a11e222276a1d4226687c4dcea9)
(k 7 13 0x89037c643ac95ce9923243c52def19889da28b11226a93148ea231973a748c8ad8281bd331d28b1124a88c64568569442e99622a904493b1351622c5738ad18b115a8a9122a31528ca65932908cc44ed50834c7434c456a284a98289d2644e9424cc6444b148290e41e1ea973847d467e8a362a24a92843dd598c9fa44c7554a65930d28e8f873b247bbb64a1259dbb60ef1))
(br 107
(k 7 13 0x264d53f4788d55088ebc4d54a51a73d1c949625d139415aa4a49488520dab0558adc589193f53250c448288d94a4428e3a8281751aa3948a32862223efd1fa890ba8d232a16aad4928d58c9471cca31fc1ce0e175468d2964c89c93347518518ff476ac642d45be6279a5bf63a2d4f11fc278a19754644daa8d08d1764a28f136ac66529d)
(br 122
(k 5 13 0x234acbf49987a74878a364c342456ef116a0929545929cf757d434698aa36484293b48b256f29)
(br 132
(k 6 11 0x38a4b078ea22c507d1525ba365286b246a8a3a8cd52de3af11469284ecee0e275ab192222dc4450e5bcfc4ad53476a88f97c14325464341933b8ec1c6aa5282c4d5214628d926acee32e7)
(br 137
(br 72
(k 5 8 0xa3c75053b4c921e475ce494a5c1e329d0ed738e70ed73992579783b49373a34b53264b29)
(br 62
(k 7 10 0xd5284469ce31497a728d9488d8688d11ae76aa8c265ce1db0f15f88b2497a23051615665e9c94788b9e1a3248d1ee43d674edcea394aa42a61e41d2906f839ef1135632142a9222c506f4ca226ac65ce9d)
(k 7 11 0x2b4769928d06495b510c9a8a33254e51b291fb0d1057ea32d521a13951a365223489285aab511a738b523652414c91fb0f042a8e5ee7869051431111a5091d4a5115ad2c4a45dac9db0f0ba7694b88b9daaa9)))
(k 7 11 0x6d154fd0f282992b10faa119223f2f4e4649cf25948b147e1a78a344a48951942b50fe399074ac95d255b16a64c96be21a2d4a16ad6e1e3c438a4a73a5852e0e7320ea373aa43264a3256e495ce47d0716a649cf25192324b539e4b29398e74790f46483a4a8cb9d3a1ce1756e9ec95e291)))))))
(br 149
(br 53
(br 106
(k 6 11 0x9311aa50e25a8425195aa1c39e328352841c654249d194cabc1f53205f49646d746a8c6b8ce5780bf2346b5d4643d0ea9)
(k 7 12 0x16235d1aa30914688d54a64488d746891424af41ab4578af73891a2435e468d5195c5a8c9548a528482907918a521d7e5061ea9428b12947396a35caf54a4c8d5692343c918552326d73883a86e74be1eaf4c854912a514a6bac43255262a32992766ba35470d11a739da49d071ce8eabca0a3aa94c8a94742f892c8dae252d79da3546f110543d52315272a51121f434c887d0d5aff))
(br 45
(br 71
(k 6 10 0xb71055bc24829ce7b88d2a45fa0ab7b188ea1229e1b2f4469ea5083c75234698a5bbd42c63a2fe22444d582c9c24abf1ab05939ee4156eff)
(k 7 11 0x5ba34788a54e9fe8514a1327d11aa54e87ba5e83a644ecae2fd257fadd228316e2dcf13fd4215d4a1feb7488a511a282789c54b072b53a7f13244d5a3d56e2a5ae294b586876c1de241c315ce991226b8d773ab53a17e82addfe2fc8d464b520aa96aa4c488c5448a523a58b148d1aa2468ccfd0f434d59dadd060d55ba1413b3b83a34dea3))
(br 81
(k 6 12 0x9da94a3c74d71e224499294ae4e9ab1914a7b9ae193290fa324b13c8c994a1f0d3c43786f52d0f3cb550ea90834c962c50913288520c1926558a1e1a087ac4f2475428721252a0daab7)
(k 7 10 0x48a0c870e26296a495528f04ca45062944ca44873889924d8a5b93c7a94a39c7949821daae70f2478d51ce1f57f2943d146ac3d5213a41de2931ce5fa3d22670ad3560a1cead0e307355062b51141c38b544a55a294a1265ab1915a978879bca16aaa50eaf))))
(br 157
(br 53
(br 81
(k 7 11 0x588a3c74ed46c1c8c91ae70e7a18a735d5210a48a9d8a26632122e7122a735d1b29073a154a1923f952a535d6224a41c1cd714a8cb9d322caa89db072122334352b9ca7162d746c342948ca4a8d6b852c6480a3292a35ce264a52a252602295ce8d25a92bb60ef104654a8d73820e32992324664694a35aed5)
(k 7 12 0x162ff11a47519528a52a4b186891a94ed78c1c2849197e87aa61a16246992fd7f8a929473a3496a4aed78a145291a2445492550ce68d9489311941942a51528d868469630f7fab49287ea334b5660e4be527f9e241c3c60e735491925ec920ef124e15983a1c918cb9d5e990875087121a80a528ca347f5284196aa5127465ce9908720e838c8fea15782be0f4b15e83c8c8c9196ba0e89c3d52d5))
(br 45
(br 81
(k 7 11 0x244f52c4a514e212692ba34234d2328f5294d7869e235c8ca95aab70c95889935489a3423613197382ba948d838910d50c992a3329b3a3453c3c4c8f152a3a215093b51d46c1d6e7310739c9d3c45bca50a39d072270d274f14a51a6f)
(k 7 11 0x1fa56b5ce707f58d5c3557e14a7f9dca739c6ab5d62530a98692729ce74e9ab2f0bf5295a23291122794ca1a2944c9e4879ce8cc4c444ed294e2bf4e8992fde22344e9f44e91a2fd26d72920ff19898849fd7ea56ac1c35cff3c88094a6ba35625f88e9e27f9e48aa4a948738eafd22b7))
(br 81
(k 7 10 0x388c94c963070e258b9c0f241d255fc7522b720e1e307152e7429bc869e2476322c5fa295197384cc64fd6b8295aa86cbc46652869ab3f1424c94a4a562284a56ac3d6e832825888cd9d078e9ce32464add19948b728256d130e32f73aa43256e54ac61a2a48eadde216afd1133caa450addaa87)
(k 7 12 0x5aab4d52146ac644393214ae735c2c5ae4654b070a5a19dd3a0ef430ee78c1d22710769aa48c1cd74ebf45f8deb71322a50e1f8529629d26491a182d4e71ab198997e58a740f299a289978a460e264474f24757e915b9cc3550d41d061fb674bc869e2232a5284996ac1d0eaf))))
(br 53
(br 165
(k 7 11 0x469ce2365b1346525146475224c92c2355a4646b9cf254c8d739d46152a514a912329915a4c8e28d83c8c39c91a352f2bc8e91aa94c8932a473a44b50e68d568b129c46b5c5788d6bc8d47292828e92511a232992364b23518ed0eda0880aa4991c4a346c8e0ef114211a43c654a1cf131fa46b5d461234c9271957846a948721eaf25224c8d91b5d52d5)
(k 7 13 0xc521a43dfea9123469924a541474e727b23488e7578a988a649190515ee748e1a126b51052d6d691a342655e44d22e79490f7fab4b5a4648e1a41498c3c21d52bf2af237fbf44967ea3a3e87835d1ae7869e22fe522a48e9ae991aeb10be4a4f11293dd59a8c95ae8d91a8c73919a3a861ae9343c51afe3e1422fd4a7f2bc57a4e4e294338ee1e25acf5aea92bc35d527e886a4a47ea2d746a8e46d5))
(br 106
(k 5 6 0xb741c83c644654a2dd0739c244b60f1311a235524a48cc8d3a29442adc82a528d519192a526d7)
(br 120
(k 6 8 0x8d0e712991b5d4725099152a508528e628d91c1c9489935c8fa96824a426c8c94a0b0914694bd494a0ad74688d2a492a463ab7)
(k 7 14 0x16e2649649c74426223b48392c839ae938ea742b4998394620e879528d083a3e7ba354191a0a20f238ea456e13256aa4c50b12361e2c57e6bbf446a2241e3b194e8529632314b112330514e5ba32928a514f6583c751f450a313249c963a2a4c5848c57a8935aca38988d12346a8dae4748fc245f946f50a946b5d6f29)))))))))
(br 81
(br 107
(br 141
(br 91
(k 7 11 0x722685a91b29a99059f9ec20542272714a51a29c2365282a3a713992507146ca4348b14a51b1d2122463208e2fad657053dd2c508731c51b2311a2d68d4163e4fd173f838a34e6bf20a6a90a11d62d6c91c04464fa0b27b53ca51a5b)
(br 88
(k 6 9 0x23c234718ea5c94a3b4b088b14b628f1d14f62c452f2d12f0511e0d68d0ca39a5c2364a50a3d8a4f52553ddf2327626311a188aa842065291c95dee7)
(br 98
(k 5 9 0x5092f1124648e3a475429909714b78a325f9765251d2d8e8426b71d13b22f253592584ca6468d)
(k 7 11 0x3c4a139c828a1255aa88a5c3bcfda6a643bde24b89ec64ef73a047387d1c52ea5123809254ee528d0951fa891760a3f5aa27650a5c89888ef253251ce8c9fb3b1117789d8ca85024e50940529159466524a6472513a1aa5b8087b466533b4687f0b69714b3bcbe8928217e968f52ad4444e20daa11236aa76320fe38c648e8fe17ca096cfa474e22826b42aa54a4a44a6329d129929019d9ad1abf))))
(br 61
(br 91
(k 7 11 0x8ca04f121e96ac420e7284a32d508ca361a2541e6928c87d9ca85aa2849504da5a35e31d1622d61a20cb508cd1e3a5665aa16ac448483c63e869e65a29aa1bc441c366253458c34525195092ad595c1450d3b23b4b4a86aa447aa55060ba408d2955a8acd7c5b27e832b30f23e16cb21661f5b20a8c905afa1f2b21a8ca1f3b21218af1354b2354731885d0da7332d2d1b29)
(br 88
(k 5 7 0x2344692962d2c869aa948c588cb4356a24768688c3c25694bbdaa25694bbe2305)
(br 90
(k 6 11 0x2763a50e528d414469fa8cb54788fd8281f4a19f89da3c648ebf5aa4b0388b28d949091f47e91a836a9746a9314ae0a4942b64b43466528106aa2529b0a1311)
(k 7 11 0x23278ca41329d8cc74508a18cc44107318288cc45058684aeb298c142251b1d7882560b1d081a5c648ca0a52dce9896b4ad4bacbbc78b144750525759584724750521f138f8730ca399742f9e2931e28ca06968d948a115982a22ef0952228996bf492a3282a2e8f887a335994a35aac1))))
(br 149
(br 106
(br 53
(k 4 5 0x588895aaa51914f9196225d6aef)
(br 45
(k 6 9 0x4a505252b514a4e88d09a7d6092947d6b192224291d11ab52c4ad3caa410a409348d475424148ea92b6934fab710248d1a20a8ea856e13d3e913054451d5a9230f244c1562ef)
(k 7 10 0x8f0692864667246a698c4c926589154145b64677c769a4651d4e9e4778932d56e4e9f42524ec64ef2a56a3bd6220a8ea856e872264e8b543888a3a52d0f5a962795488ea547d2141347d50a1d6e0a19fa1c82d2c5896b230fa2256a4151d58a5dde4b)))
(br 142
(k 6 10 0x24a8d2942fcba46d841e4a59c56a82a46b111a828b70d68d2957e10eb75aca42c5525f84697c849c525918b7828a7446330d046ac646234a524b235a97e9d052aa44a45a48c938fa3582f1)
(br 130
(k 5 8 0x12a529295ac4421cf2408d23c4af9dea1ca51ac108f4a686b10b1236522528d2c61ab7)
(k 7 12 0xa51829c90da6a348c846b05e25352586d049292586ac42dd19408712056a1e25a97e8112e5a97ea5a08f104aadd2550d02b5286a6836dde4abf3482258b2318a5ba86b5588f12971929a38afc92c3c7b94d4e4afc96fb2324653519435823c5239c824d5a8112333909499c64a5b29a2fd239c8bf21e5fa04a597e9315759efb23929ad1b2916210934ad4bf21e5aac652226bf504968528d2a95aac61b11))))
(br 157
(br 53
(k 7 11 0xca8d545190a952887a468cb1532464a0a331d18a54c8c2cca51b0d1322a48ec654a232b5296c146bc448d29469fa4a446966328110d469527e8598cb543561e25b0d73887a5a91c351a434d554825e232d0831e48d86c8d8ab1)
(br 45
(k 7 13 0x5a982f143478c5c8c8b739e1a26286aa4b7465e2a5054c061b1114a1a4a50b28d86892aa4b778c74444d22dd4a304ad2dd024051943439e1a89ce45a95a5b98a8c8b7314b32546ca480a1a5a82d502a11f4ad20c439663222446902b57e8569e5522847d079269014f472166ba494a5c6502835bb541a5525b865204d54b9393144e61a0db256a90f94add06b1)
(k 7 10 0x14110620de22a6463c50d465cea505fc061b1110624a59349ce194711a683290ca2a441a9441a644cd861a4e838b052510e41adde31d17e2d552102b57e85a9944385d4ea0c43840a7506598c88720d6ed505092f2d0e30f142448e2e73f90d3549d10271252b721e94b1506b1)))
(br 53
(br 165
(br 106
(k 5 8 0x8cc8c48d292c5de49119162ef9188ea5c8d2fe3f512530f1263bd022a3231454264649ca51b25)
(k 7 13 0x2465f98a8d26418b2546ac446458c962e18a938e877a32a51de62a02a890192a8a8d05d2364ab191a3c11a8cc962e162ef24a8d91a0a811258b846582a51255a94d495828d91a0a4948fa4aa94663af11de226692352323f513be9a544ef9c841a6477a0411e39b14bfb58bf464ef15b534088bb1526464ef2ae1cd22c591a364b29))
(k 7 10 0x98bf63f05077cfe5a92c443f462bc462a271196a6211aa92664b1728e21ec54c92d4150f588bf43cf11aa9cd44ef5287898a9739c62afd271d17e78911879251411268d92cfc46c7ea239ddf292726092d4e5255891f05b5351ab5094d351abf08f5a92e4951ab15488fb548fb049c88f6aac5de474992528d08d9294555d5186a5247ac58b23))
(br 106
(k 7 11 0x1748d24a812943bd19404834951b230ba3f5194094a414acca4b6c8d1a285014943ec643e9431349b04409267eafc4492910242912479072377ac42928cc151d5088c934ef3e825873194949e8b1928a58cc8d06b7)
(k 7 10 0x495631741418a8d4993b1d2464654a8286296e8d2963a22e91a3b3908d919032558d145b92d4e62e1255a9824962e8da0898b060a2d44652546b045291ab78ebc45290240477a335746840646b120289a367208f20e46b11ce58a328105896a81b59262b4514e2c520e468d92869474b109338893408a0c8c7d28249522713992532a356f29)))))))
(br 137
(br 141
(k 7 12 0x3163a76a448f9de12948bb58a58a5c25cc588c64888f70f711474d53e8890bef725d4ab509153c141da91294d61ee912d4be2744c91a9153b244450534864a463a408914694a11d4bd22c9538c92629ca960e0fb5f445eebf0979f5de525194e45f8bf48ca6862fc949c457e3a84a1a8d22a0dea55f94ea90a55f993199d832686919289d17e64a4542e7)
(br 61
(br 100
(k 6 8 0x2447b9ceaf0875890713b88bdce757a0c1eec5578f721d6a5f252112b1314e63f47ead4a94385093b1913afd3155ea7)
(k 7 12 0x8ea530f0a75790f0520a464464fa970d6464ef3eb9c11e8621e623e90f8fa36521db0f4161a43c3ea348ca0c778871f632a10d621ddee76ab041ce528691109d8bca632c513a9690d2763a2050d828988fa629cc7e98a738c54c43ea05458ca7458a0a73c3622272a192e7d1ceaf12e7b90e8318a438c557a9c1a62221d5229d8a1cc9d4697e5217c833dce728e888fd41a1daab5))
(br 149
(k 7 9 0x3163a15ec564a1e1478ec46329d15f4690f548c11eebf779471ef258c92f193470c997c3d8b2925a4a61e28ea982c34425295a90f548609f44753aa18c8b516a58a85de087548a4a85df0510f19a39eed5)
(br 157
(br 53
(k 6 11 0x11d4a4d51022351d94b246a8d541cf729d6a41c46bdc6291aa76492925e889930d4bcb48e9aa316530f23a86a522945a486cb6a2b13f8b5304c946b9c3250251ce7949ab19)
(k 7 11 0x10f39c39d63451421a486a948cb556a6497c465822526911952c7443b556a3d50f14ae70e7a19c496992fd588b162a0c2752232494a1a6911725d8a20e9d8cc75262747bca50d5292914a7f2524a5cf19409196aafc39e1294853ac494a1ac1a8887ca487b5429e5a879cf0d5490d21a58c3c4ea1a6aad486b25fa23a88943451024756a56a75291ce43b56323b51d0a78ea750d4a58a5b))
(br 53
(k 7 11 0x8b94f532531912253c1445c94c6505a9a0c86a52970a39fb318290d3563a94c3c82a224465a92864d0e1a494579232d6a9191f451d829194b9c348c58e9ce3151a264892356223482a2eb10b177b9c8c9fa76a0b5340887a5c648a950cc55a9231723a205622451aa703eb05dee79490f234a1142234af5ac5c77b9dab4b)
(k 6 11 0x73a3a46ad452afcb131439d6a5897e3f5192fc7ec16a68123215383cc63a39e229d0a7549178c8349ce46b0473ac5de3bd0f1942463a5891aa71231762ca45087d738fd3bc8cc5d06284fd39d7ed5))))))
(br 87
(br 83
(k 7 10 0x41c74c5084a52b142864c64fd409ac3268a2763a204a11928ea6464a76324144ead447d3ac97e8a13c4c9629ec849321ce5d0e7acc35622132929f0d8887396b292531916a8c9cf0d252f51428fc25020db1d13a83244588f689097bd4fd434da1bc7b1cc9ca4b094ea05930b)
(br 131
(br 53
(k 6 9 0xb539c929fa326322d68a812863258a43c46683232868cb9eb628462962b5464a695138a32e72327e98ac99dc344352d25b51122c5648448d264b15daf1)
(k 7 13 0x2b70d3c44a912324a14e83fa8473a261a32462bb5e2531fa204a1a28c916eed788a19fa8cd3c3b4a51a4c92c56e7e915276336786a0c43cc93149193b41c36222d462b24918712248364c363b2b13a5a81134b4ed8aed78899224f114262a759219319192fd0f12054258add067b))
(k 7 12 0x6a92c7b25e3dd9c50c2c1754d4748596287a5e8194896a3264ced231932f868a12168ea46829345a8e494a324a523a2c3c4149a42c732f6aadc324f10f71994a0a1a52f2c4d59192d32464a52f125243592f585bdc356327e8b53262f1f)))
(br 122
(br 133
(k 7 12 0x1420409b54e4b5de9911e3bd06a578b0409c9ce52ef4690d50840a9c4b53991895286832928fa868d949438ebbde2b70870ef43a864629e1eb103c913591a63a42443a3c9d4356221a8316eef0b23bc928f52843a3ca794ad421af74182358a5f24aa79cd4ec9)
(br 148
(k 6 11 0xf13249188329d92b123e29d8a4ee86b52764750d64a460e68123ef10f623e40a1a8795a76c953846c8c254f6f177adc1a4a55b88118ac92948d3586294e294692056f2f3de76bf)
(br 142
(k 6 10 0x2fcb53143c907a4ac52b077c8d620fd3cd6453a0f494e56a5fa749185ba66829c8a750462ce5930d0c9a1982122c95f9392fdde47c5fa3f4b09164ced6ef1)
(k 7 11 0x80bbcbf202b70a0bc5de41cef21b2b5ba642fc78b05de17e41c356ea521a7e817e0e8d628c510d95a0d6e18a6b5fb2410eb7958b731438a8a1fb0d41cec98a021cd3b7e9ae0e2628777ac4528b7469626485b98b2d1932578846ad4c5286469fa39898a5ac578b24123a0bf4e6b135862a64b13d8a12d4c916ef116264a9c212f1528a891a81071256a25b98af164afe7717))))
(br 132
(br 95
(br 157
(k 7 11 0x1078c92546d8a2456e3162269222810e74e862a744958a8cc7522c909d8c87d5bb54435e26491b4a4f14355240448c1d2b5b8e7474d58ca9417c8326286a94809cc76405292521cd92c52526aa1b5111b435926ac64d68d)
(br 57
(k 6 9 0x45d23125949ce6a86ac64c5122b78e852c74d513924725a29aa94a34d74b23e0ef5ba0f39af88eade7e45e9f1b)
(k 7 10 0x13922297a3a40525949196ad2c44529354fa4e93f16f4b1df458ecac46d6e2368d44446e731d8396713a64d5c24eaf1b0d26494a46d2e5e1e24052594d2c234ef949aa3bd3b2bbb97c25d1b82840bbe226a895b242363b2520a494ef8ec6cd54892f444bd92278a1a6a9ac97a226a8d54bcac9192e8bc6d4b4f)))
(br 119
(k 6 8 0x8ea0a4741cd8a8d295e2b710b43847a1e0ab10a585873c6e2205b43cbd1182878cad0b27a73c6e3ab5)
(br 131
(k 7 12 0x814351b20e468d23aa13c44651a88b145496e12321b4746a248ca7434b163a31622b52222a63a21c5b98a730a8a766b3990e8d918469ad1b73ac42c4b74184ea1a8723a915385651b2311a9dc744693a8ea458ac9)
(br 83
(k 6 10 0xf12dc4ac46c6c46c958ac91028291f39d055889d46d0d13b25649cc4a50544473a0ab10f146a1ac9548c98c92b5b95941481444b71ce82ac61687)
(k 7 12 0x23262a5c3550d1ab191e2555ab0b5a848e1a8d58a1c9789898a3ecfe528690d0fa4667643cfdaab70a55a923415622a48d42c4a55248d1d415294692985d5c24dab4724651e0ab143a3c20b1b08794a3a17dab2b42d6a24aa93150b18a95a172311a85c156220a648e6b10be3563285ad4d71f)))))
(br 82
(br 157
(br 95
(k 7 11 0xe3293c4d53dc1c6526aadc4468a2629c95fa4c56362dc35aa5e3071521aa94a0d6e236949e2a935c041ee855496e1ee73a342cadd062a6030d0388b6833e91d358409e24ec5c35881436a28a881808714ec1c64881388714eb9cde17d0121a6a9924ea0c4f6362de5246ce74e9c4b319)
(k 7 10 0xb5304b114338a3297094ad4c986864c3486bc616f70592065221e8c965aa272b51ef2d43d1986adc435622dc37ad4fa4a90d11a5bbc4c910d46c9d8c912b52f8789926f0b1739fc809e2869928d0c98da1a52c6f78aa43791a5a993193591d23b191625b8b78cd145ba32f11195a9821927f272a8a3562265195bc350707))
(br 142
(br 95
(k 6 8 0x3551f112478915b84b9f4838c838d0c38c64d74b16e839071e26a92eee25e9f2b107389072f82f965de1cd6f1b)
(k 7 12 0x464b52c44690e4b8a39c56a1c56210ec12a285ac44be1a2d5196aadd072b23223497958715892b5aa162248d1aa1f4719c9398ca86b511a254789c52ec122f0b35c7c8696a5889d16a8fa58b130454ad486b26561c49516a5f2de370703eb551b9e93a4483786a965070b46d6e11f2341562ef))
(k 7 11 0x78aa45692b1912a0d2f12348cad4be8f1195a8f146e924ac1c9590714f91cad1a20eb50b643b06328312b23495a97194194f46d2a25286a348d9177888586aa44885b3e91a4ec64bebf11a4a8a6a557e25286cad06b70874793a2dcbf948c1788a29e2e7222949e24523e888bf949e34d358b529a4eafc3eade36ef)))
(br 67
(br 119
(k 6 9 0x1e2990ed14195a929c935aaa1112b09194e9e2274896a89d3c4d585ad46a88d2b69d9188f16ea3b560ab1)
(k 7 10 0x8ca16b5216b10b1868b16aadc46854d1d6a24a8d58a3c3e8ed4688d5888ccac92c2d6b1f0a18687d2348cc358223c83588549fa8911eb11fa8ca756b072ce8ca0e8f878a349d9888c9530d03ca361a4ecc67623254c351f11f9493a4661b5b3d8869e216d6aa916a86adc86a2292c66562344ad1f948e7869545bc1616a7))
(br 95
(k 7 10 0xc935424e528d06a9cd6e26262b24d5498d5234c935d2caba0e16e77a4c4996e4bbb893a7cac838c939d1716eef11a50d93073989294e8ba4cc9a7c6c62a321cc8d93b4946492ca51a08cb14e6693556e31439adc4a4d68d24a839bd933b)
(k 7 11 0x464a132443d194c9194694f1cd92a708d8f9078d91e47daac11056a83d8df43788ef41d060d5a095737bbd071056a9e31f20a64864c1e361de8fc15aa47de3772f850e16414e2ef27ea1a0e832168da9ce610639a9c8dc1e76b7)))))))))
(br 141
(br 82
(k 7 11 0x12e4149cb9cf13883552e739c6325492946441cf72f91e5b07794a329146b044bcba29e0a1cf2b41d013bdee0ee47a35821132f9133bbdc2d91f3bd2e6b6aad43693a4b95520b1f4889d9cc6aa3a97a186d25c911ce9d8c91d2128f0de84b543e91ea1a14fe424892329dca46a8b28f91e86c0438a751a1fc3e942112b51fea0a3a94a44de2d4912cb5409e9135a15debf)
(br 72
(br 95
(k 6 8 0x32adc8fa12d525284a7462a0a415294683a98ac10e6b78e8fd0b639add92a71924ac919935b4963a18b1d235820ef2491d5bd25aaa1)
(k 7 11 0x11d1e2ed09789b2411b13949058c8e709789ca444dceed62ab44bc1ad2e93c163e83825e7a7bb55de3f4c10d682ab482a964a5ced589ad4246f78392f3dddeb70c989864c4d1a3242d4c977c9d13978f116e2ead4314b73ca26c98e8c111f2dade0a4bd051196092962c4dcea7))
(br 62
(k 6 10 0xc112e1cf1360ab41debf4badc2fcbe4a9294163e475de25c4bdaa2de0b1f41c6aafc8ebbe123dce718a7ea5c25e3ac108d94a0aad08ca84b622294a12e7253194eb5626b5)
(k 7 11 0x10544cc520aad0ef78adc368b64bafc3dc978993d7785b96c5ba5d7eb514e20aad29d824156e23aa75f8bf17e9ebbc1a60b1f0c5888a78ea0b135a8ad105a2aa456d114794e14f1f828d55f8d52b4d629c82ab4829ced589ad61273))))
(br 149
(br 90
(br 106
(k 7 13 0x294ef14aa910e1deb77f87796f1d488ff42484a455a3bc94a12911138c91d779f53a1ac35a345263a88a32ef5293c5b919234839feef212b73e88e9ee83bbc83c9c8ea12b748847c648e8ff4451dae91d23b2fbbbbc52c614f63a56adc475de358949a55aa9438549ad4a5b24e21c7fa12b7418b71fe537783fcd284add7e9709d21e320ba1f50d43a0d6eaf)
(br 91
(k 6 9 0x84c147a8878ea3c0a929ceb1d4388357c340ca1d9a50e2fc8e8d287848a77a8693dd2f57ca417e6917e8d9485f9a62221294a348f87d88d060a0699ea53411594a6624bd2c1065397652a6c163aff)
(k 7 10 0xc518aaf3fc8884698a9d8ec1c468fa4448ec6427f112dbbc2eaa50e5051d0ff1152a3c1cec50f739e267fa365242439e2684913869fe69889292524646957c348f0b2a9a6988bfe0aad10d888f123e3a1e294c7632244ff1298691ea5468ff0d6af1fe3fd0d57c4447c758ac1)))
(br 87
(k 7 11 0x1ef294445bc74d5088c365a1ef294763235c6b6aa5c41883868977f9aa048c75aa3563284a0d6f053c41f632549e220daa1ad4535d13226c147444e1a4ec458ae713a232549ac36a9d3220d0d18a73bc60e20d6ec9)
(br 91
(k 7 11 0x1052fc991057f82db5daaa107f8958e9aaa13250e23a6aa85aea90fa7f8992b46d4386a9f48e952568a12b68a6aa1c1f60aff778d50b636bfd7e9713264a0a1ef193248e9af052fe5223b2523abf0832fe3a4769b057f835e4635e0aad23a5260aa12fdaa91)
(br 96
(k 7 10 0x1193149720a6d244438ff48a9c9492241446923296b9fead1fe12ebf6a9e24e44bca4e23c4368bf8ec342d92ed58c88f12e7b9436bca47891e6ac651aa514a21ca535c33d2c8e94a3c4d56bb9e6606b3c4eb1d10eff11346827a7578d5e3a475aad70d682a94b6a9)
(k 6 9 0x1114b91d3fe9635dce222444d2d70f176a455239d2f048ca5cf1356b144e82760ea54282d8fea5478438fa492325b25c3ea444685b389de16c8d06b27bbd220b6714ba95aabf)))))
(br 61
(br 87
(k 7 12 0x20cf10c583b9c274978c84ea1a26619697292eb15ce1aa35632fd05d8e94b0a7a59ce5d88b156a1f48320e73b15931310620e0e6bbdc1f50d898389fac16bc14369225482d54e6ba0c76992971e244eb6e7092368f1325222531341d6b4b62853a0e6ba0c6aa5dfa6b)
(br 90
(k 7 14 0xd75b41c1ce3e0d72f83c249481ce971f297078ebd453884a525494b25d6e7ec163eff0e61cea3c4505354a11dc4a4d6973e9223f4971113561b2d2229483ec1dab199d84b6be3fc1c2751a770e6a711f45e5a4a632305113f60a9718a48b9eb64a4206229d0fa2f9fe4e8e68d0e67faa4273078ea5225c7394e733fe22c511d4453a7fbf47b8d6234a93bb569713)
(k 7 10 0x2264a9cc7f922a90e76b894c6448b9e26ad02a60aff8f81b6867ec147ebd54e39d190e6a709734aa6264644652d88a3ac520afd0e794844d232982ab5aec120e77879416127a88ed0cef2971f11d77a3f057f89508ca52ad48c15aeb7)))
(br 53
(br 165
(br 90
(k 6 10 0x12911d8cbc48291a28282aa7194250247c39e871394ab45290929454c748d39a3c8c87ea1d25424af8f8a923b193f60e1ee73d0c96c1e26d5)
(k 7 12 0x7e91d83a44489421e2912144b91a8cb554abf1ae1ce39e8697ca522ad0a533852c64538d756b14b623a7aa9c9491a4a455e3af12aed58ca94da4a45295a94a3429e52c50a72965319488ad7eb0405d8e9137f878c75ae5296c6a9317fbf5823fc89a0e9135d8aa911d6484cb24d58c9524751114573d0d2f19278c1d8aaf))
(br 157
(k 7 11 0x61c9748c851223695244e3277a6448d0286bf44652225d5222697a5d5a464f120ec957b143552e41e4623b0d2263791b290af839aed58c8af15257b5de2c10869a62244e5223ac52268d609192124650691c1c4bbbdaab51821fe46b054221438846c1cef48b548ea52474d58c91946b054a434f11eac51de294b284b556abf)
(br 95
(k 6 9 0x12960a443c60e48d1f49c8fa5daa12327234354b28fc6582a50f13548fbfd82a111f949e247894a451d425aab5)
(k 7 12 0x1112470722682bf40998cc74e74884652e73c4d5a3c48ea5d235488ea5cf132456a0ee757b148c91f23e6d1531d829e2354f11778ec65054191f1aa911fe6abf52e11a5695e54b5c8c9527ea0b1f91883c75271114758a2464ed70916ac4dcec1073c4e2244e5244d0982878c742332794a0a73c4d0709746c7d821526291a39c242da951e4152339c8725c41e4673843a7b272d8534bc75092bc73c4daab5))))
(br 157
(br 45
(k 7 13 0x4b5199ed6c5a848adca73c8a11e2c116e20daab50d55aab50e2b4b52ddef070791521fe7d2b52e2a49150a1cf75b8ff4451d2b48eb556aef056aa4539e4f76086aa841de9eb5542795bb5c2a48d6086ab0632648c5252ad1de7b8474fb1983b556b1303fa950a0ed475424754ec5609190fa2cbbc49ce28ca948c9dea16a864a441a6221d4698e87d6aad43fd0d889da2d4a8a7b0d8e8ff35c916aa856ebf)
(k 7 11 0x1423f52ec12226094b6aad4b70af6a942106af788af64886a5e1a4a5a0c4486c747ea461fd06d55ac1c4b95a2324f63a975b8ff2228eadc7b8a143a464bb556aef0af25d825bb5c608ef0fea11078c83c8b48e965deb56a8d51da4363a2d4916aa856ebf))
(br 137
(k 4 7 0x60a34355826716a2d50209f394451d4e9ab07)
(br 65
(k 5 7 0xff1ff4f0a77e98a5bafc2fcbe23afd2dd0f071aa7e98a23af111952ca452b55820f282a856ed7)
(br 173
(k 7 12 0xad15a6aad47941408752b04b72d63a848c12d482addfe8f05bc74e63c4a516e738285bd1529438c120ab77fa9c7e8d54a4839313cc75526282a63a791294891d98c156ed708f8e91d6a8ff1aab57e90723d8a3fc6935428522244751e47d5ac756ebf)
(k 7 11 0x1fab512543a127a9497fadc4894a438f51293c58221d6f1d3fe3ea70ad2d5ee3c8a52dc8ead4ad43c1c41e3a7e907628c12d46a91f2863a915bafc1e26aa94ad234fd2a5826286aa8450b043caa56ed7)))))))))))))))
(br 133
(br 97
(br 120
(br 116
(k 7 11 0x1092e8fa46aa43f916a5156264915994626c419669124e4dcef7ba2ca3528b32ec9b9dea91ee3bd373f9224bc9bc6d16a53bcec293155296d4151a132b3146a705d82aa67a20441a961a8513726cf7528a513752bdd162657645c4694b55d4b3708d8ba9d46f50ab87f245579ba95062644486723b5741a956611248a954eaf)
(br 106
(k 7 10 0x294638c75284391b57549dc4c89b967594688b31ca352cb42754e2949927566af09b529663b95f01152518a3529195242951e59d665a24e8b06b53b1c4786f53a8d0a21ca31ac45acc2af214e9228357cac26d5245894ced2d22a4ee525665aa97b8468794caac1ae7629a969a6427ba958e0df5729c55d1e8ecb546ef)
(br 96
(k 7 10 0x86cdc638a9132a33ebbc94a02282a5868a19df29106478ab9f4296ae8f77d665a6907d7787bbbc20def0d5293d18f2d4354e8510d53abc8e8ab0a39ba6c45d568309a9f546ef10f36a1aa74c85398e6b0868fb374d91ea33dd4af5)
(k 7 12 0x9ba952d0f74dd4a53a1443452c043ccdc9bace7629d430acacdef379682acee1deab20d0d52cec18f599b94e27a31cfb5977cb4af1565387ba951657bd65e9909ba349792f9ba95ea25b0d1173745c3d51710a4acc77acdd4b394d81ea9d9aa644350a4bdea8d15e4bdea8153853d5c8bc249ccb44a52d4693211263aad4a14e999cbd5dea3))))
(br 85
(br 122
(br 81
(k 6 10 0xc73ecdc4552d52e2e2c4a508d296728a88d2c5776f12d52d5e6e8f296505092524ccb62e272811ac96a249c9f58eef)
(br 96
(k 5 8 0xc7a5a1f1122a458e657841c4d764dca787a6420ca74c93647829d37a0ccdd2a5)
(k 7 11 0x41d2d393ca742cd3a46ac45292a58846a227eac5768f1374188314f150d7a19ce1e23cb3286771433bcdc3ca72d726e599af0f4595e12d9ac5ca186d478950f27d23e233706d9c858c46667eb5d769916750cee264956b823a5da19dcd707d8a8a52c47a8f9b827289529334a933375783fcdc07947cce6e6ba64247573f5ae20c8f1dc2e91f339ba5576e9)))
(br 87
(k 6 9 0x529aa748c10fe1f51d24922e99ba0c26e777f88360891255aa31d277e8528912266b0512f3bcddd21f4890449034b8b9ad4713)
(br 136
(br 119
(k 7 11 0x589d25684aab41e55a4a9628f0fa56ba66e2b4992de8f15a2c51e17d33576baeca5a8c9081131d51a54d62744d92aad28c4bcee99aa856a749ba9696a244e52d368891e63a950693994b11d8aa2c733ba6686c7)
(k 7 14 0x4e95ab111663a549985da66430d24293c946b8d74584ab5d76e91273f877304e90553ba4e8f4583ea3d773726e1cc95a194313a6795c3c6ba9635c17645ced59369463fcde364bca5886c6eb3376386ba2c8f2827f31e4e166c725b3729cd787c0429e7e31e5e4b64e35c539af2f08fb3ab727808c749c9f96793cb626fd))
(br 150
(k 7 11 0x176d731c102695d9135198f371af0f12229d3226f1b494d327159588aca661a8086f4d5ae49c2874b3c8d24cb1c548834caec8ba8e26fd04787f46ab4c1265760899a902564d3175185251a52b04b3b5497a727d5544753222ad534d0d8eef)
(k 7 12 0x809d27eac422c7f3be6e1528b6b98ed51466f0c1779d21af417ea04569aa60a4e116d78d94614390b1ddea51394855a6a852952993563625ec712f50d8ead11963b55de12abb749fa26ee91d23a66e3f5af1b08d2947fd0cd72133774874d0c2a5d33729e8c88d82b5e368b1626a83ca355a2a4ad255d27eaec4be027791b4bc89a4aff13246bbd5a1234c94aef6a8997eb1e9277)))))
(br 130
(br 87
(k 6 9 0x3de529108953b04fd07729e7e44e4e29d278695728e6ee91521dc60a9d2244c51c7c53d0c4754e93ba52ad50f7a194360927748c11224f8e6e99b8c112752ba61a286455d2910d28c93774a55aa83)
(br 143
(k 7 12 0xa71aaa911e2ecc743d0ead0913a963350a39f8a36a90963c8c6392731ea21dcc74586aa1ca787887ca53724f1b31e6a0bb6bb04e94dc9fc345d946d531e461468d9cc51a3cc752a342544049593a3c6092243c59c6d0aa7398a93a4fd1621d27e9dd523a54b1b4586a91ead1faa95d89ba1a478a927e77dadaa871228e88584a9d466f)
(br 150
(k 7 10 0x48ab41dead48b544694ac11826aa2435513b486bab456b56922b4c1166d5ac9e4569692272915a226ad6ad26461fab128cab913a18ef44e92ad378a8a92ad3054a0c7abb042aeef56b54fdac9a450d5a50d822b4c19ba360dead3061a0d659d25aaa9)
(k 7 11 0x2947ba36252f746d524a46bc6c77a3d762ed1b63ab4fd26e14b37459291524acdd7617645cdc97b5e36e90911cc248f2bb5693748c8d1ee6f54b544843794b29425de49d2b0de29e871b09f46a4620d4a3bcdf2927ad5152528a54596d565760ae84ab28f0dea751cddd244c23cc750d5a6abbc2eca3247339b9aa2b33f11b3394837a9ea716653cdc22e6ed78dba69285))))
(br 135
(br 65
(k 7 10 0x42bf41e4d77e87bd0c92b5d32f51ae2b4c180ca4458e62bd5a49d823042b6b3250adacc45ee0b63991699305eb371ea2bd5a2c4af1aef57e895a544c86752a2c1252ed666e19e562c492bde869d88bfc7b9ae5685b2154e2229d5987bcdc8cd0d5ed5)
(k 7 12 0x599af11063a6c33a9e22ff12a5393d8491118f1da4bf447c919fe694c896a64fd2b5622cdaa12d4c9b4951527d282a584d9a6922ceb2ad88c0429d3a14b53a7453ac5fa0d74bd4e9d4c89b09588a5ea7518a590aa760bd43f4d56b8f73fcc71fe24a7331d5a6aacc3f4d596b5cd20b335dfa129525eeb329dff2542839ab453a8c9ab0451b548e9499abf63e24a9d28c05992a7499598ff23ec753bf5ea8d))
(br 140
(br 70
(k 7 12 0x3549b9ab57113948a3243576aaec28e6e2b3373b94e4bdaf1b266255764b5462aec11d33f0a99298274cce52153330399535996a8daa1465694aa59772f13ba5b552513b3963bbc46ce65658e54848ca4c75684a6264353731d252b71bacab49aa665af7)
(k 6 10 0xad15ad515abb0d53a5162049927576ef13211548ca55a5282454aad14ac15782d8fead0fa11660d754a3055b290bb4c8c122d4b0d059976993e85da66b252a7622f7))
(k 7 12 0x90bdc2ce3626e73749aa8b22677b1c7b90135e365691b749aaa90d580aec424fd7482a5d2ff07fbdcc759bf64a1fef71d231ddf211d26bc26928521a898d71fb278086ac4dee1434bd4a56b1ddf2d0abc04fd5d84265286a1d464e4ff0b128c958ea12fd63c7c9289cacdfa4dcb31293fd66252b3748b37ebdd1635c8f1eefd5d894a1a874dc9b93994bdd46f5))))))
(br 81
(br 122
(br 119
(br 120
(k 7 12 0x30416ec596855b14bb23e84ade6a8d050559969b42aea5c053d9a9f5824b41566ba0c556e9904cadc4cb065a304b712d5ba662a2d49aade12a50a76287b97c8d5d93d27a9695925eabcf54d50cda9908396a949c86b05f2c8d2c5a694b1ce868d5bca44dcc75d96a4a428683aba6427a6d4cce56f1d)
(br 85
(k 7 11 0x358a5265292f92989d2c4c899b192989aec4950713294ade9649444a5343639cc44525a5c242962e14b4129711839ce4244a9232912d2e8da4a4a5d04fa995b8952527d63c54448f241c2eadd3241cc70dab74684b48da5c1ce72dc46b1ce623b0739c4a696b786f12d4c91a5fabadc46b1cfb39)
(k 7 11 0x5352d52e52264819cadc4e65a5888d2c51e4e88d6384b6b2848819cadc4c89b46aec84ac66ea111d9c896a3a929cd39a9881176476734f2129ca1c4e63a52e22739bad44fe22234819c89d10e4447b4b22294a12852524ec556207d4c94a7323c96a2a8892d1f6728122252b1d82e7)))
(br 64
(br 83
(k 7 11 0x9d1098ba5aaf0c1224399e6b211ab18492574c3c84a524692d60b9c47d3725a94d2d0f5b982f107ea1b119c939222733c61239d2d12d39835c7d5f4b29af194ad4174e622a949b55e52e2610d9ccac17673251e329ac9153c423dfb4b8b90d20e7322b293c45a8b557ce65ac9)
(br 77
(k 7 12 0x84a72a10ba7eb2428492b9d3a45ce71cd1ab126e2568fa6f394250f4689cc552b0db2506d9ccdd421c44d4dca1a6e41a349692b4dd1f9ca559226b0f45c4e58f3709a4aa031f78adc3c9152b32d4d5e2c1)
(br 71
(k 5 7 0x8a9254050ab1080a941b6ae879c88fa573927a21e9b2978ad48a88b496724d5e2c1)
(br 65
(br 131
(k 6 9 0x13325a3a666730c97ea22929593265b4b133868c196bc45b9d264c543244ea1b115a89acb50d609532a6f75b88b256b713a86c45353255f39)
(k 7 11 0x10e5b857c8cc97bce496a1e3dcb764c54072af21eae304af8b8c17bbc41094a56a64d2e2e22a9cc8d2d7b899ac4c14553973c4c5787ea4ac924b29297111422b8a143ce56a2948708e43d2c4a686869d273455622234328686ce49aba5822727488623abc95a1c8b9cc454f14385517494a127496d5e07496e971724696cfce75507d8a8f1424e98787d284e9a5ced6f37))
(k 7 12 0xfd26a928b1304b5889e3330953c6b264cb4749931518e3a52a509131e2c12dcb53ece44688d32494ad4e73894b4a4c7928b7252b580815f4b5a9cf2921e73b1c96bc52a044ad6727122a3255996a54ac91564a732502958eab2d6724e52d78c060e18f3916a6f14383aac16b297bc8c4e5eee716a22294ad4b1304af7389ad4e0e41ce7284c963d2e266b)))))
(br 53
(br 120
(br 100
(k 6 9 0x10f45c4d62f4f10d8bcad1f256a792d8fce48b8c72563e2354f2f09b4692223ce245c8a8af96bdd062dd2b431398694b16f631121744d42abc2ad064acee5b07)
(k 7 10 0x3a4b712b41ca762850ce4e95991d1c49d8e74d4e56a1014d964a0a3a47d43949c447c96d0e52695ba3448cda475353e8e729d0724641bdd66174404ba851361fcbe6d11f50e5280a356e991122255629b291ce83913395a88aa461b46996c1d1f5b81bc8338ba4455163e8da9921a5663a5665a6960841a248f8f77492d839a566a5))
(br 85
(k 7 9 0x4541931731e2a4561f2b07ea5b4b8b94b73c4c4ee5a4ec234e7350e7252924499211ac739cb696112c9125476a74b02e8dac9449131cd4146b1e7222252892d052d64d5c5b94a888264799cc752d64d2e2b07)
(br 99
(k 7 11 0xb103990ab13c9494bcfd1132546c3c4690a25a8525a9537897a4ab308d92cac57896a4a85455374347e1e4942354f5b13647d0c88a2f13044cb55e1a4958ec7c8a895236721628524458a34952728996c1e96c92ce40446c944695e9b23e864ed1759e26234a52c452b063ee7)
(k 7 12 0x3044054ab51154fd9220e5a9191729c7ea5b07a59ceb11ee4e46523e735b85294e5bce43485ba34e647d2d6a2144be134b05b9b47bc8e7245e973d2722dd17a5c743988f9794344d1f9ccb592096995324e51ab308d9cad44291ab173ca49c829cde26507414a65a4b5390711e462a36726f0e68a889cbc6f9ca0d9222b5716f3f919154444694a2956a50d3b44d1f64ce5cf0d))))
(br 174
(br 100
(br 150
(k 5 7 0x85132428bb2f1224a85d4c8c742c1d2510a14a4d10a5d4486297cf339)
(k 7 11 0x8914a226730d1394a91220e9bba5064dd365989547c74a78fd9ba0e2730d959372561a4899bba43c8899bce44de73078e89b91e83aac5d92d6449497a475b13986d3d66273234ce0e4e44abc4c723e3e670734492a22b0724a1ce3b373c45a88b52c350615e39c948ebc414a5d0e669195070d5990d18a789fa86cdc4a94ac74d8734948ea551f43))
(br 82
(k 6 10 0xb34dc5888323d8220d66e72260d3414b410934c5656b74191eab11226c45a0d6e1327d1c45262a696084c867448f741cd28359bc42c8e211d78a0cd25248fce486c4512b5)
(br 88
(k 6 10 0x6525ec72844191eab07341888acd8e065ac9d30d50847a1b1173a1484a6e0f25f26c7ba5608ef7a19439ba0e1e20d5608323ccb2573a74869595266e5391eb5)
(k 7 11 0x224795992a60b9c20d3a4aaac3cad416e9510618a839bad69230462a8413f3741ad45b98e78a56b2156a10c755a544188986ad622691ce2028ab04b710653b14ca2146516e599f4e78683cacce74e8b708aade573713352eb252e6a73c4c2549f5da2b075582e96f1d1062725f59a747ba0e4753560901599f5e299))))
(br 42
(br 100
(k 6 9 0x92873a0ca78e841d0d1f96ca444896a728927296a560e45d2d18afd41aac3f50a17488c752a3f4a58e72546b1c968895d8998a8992848925244a36730d)
(k 7 11 0x156891e43cad48685aca420d6a23d372ed4252c4191ebb4ad663a69139454e78684b51262a2a5f26622f4b2fc4c41d175d92912b155b98a8355a642d4ba505594a65a2d4ab7e84491eab252b58eac42de7231e6a13501a092531c2fa2647aad621ce91ac449646bb11e9cad447d3653ade528d))
(k 7 10 0x21ae71ceab1ce878e92dde211e89aac4492a50b1d0d889a41669d8789cacdce3049b29c9cacc2e8dab778a6411f4b5a84191e4da748fa1b117384ad064da761eb1266a59562448924a7ea1450e2a47e3a9563823d2b4378915283331323c91f44ce61ac9))))))
(br 132
(br 119
(k 7 13 0x2c4b711b18b575bbc45351d5a88d294b7475e221c3c67a812944dd62e926eb782c7c2166e3a5e22dd1721c3a5578ca6e2d5e27d409373c46f2dc9b96e698e8b531c40ade0a4144dcdd62a10e63e89b50843cdd6b11021c9b4091b39568730a5a34e72511340a3b390739bc4439a22a55a91b23e4de2252e4a8726d62e7)
(br 128
(k 7 12 0x1191fa6ac3ca69aaf126e2dc56a1c9b2ceae29c41a56b701cebb2946b145291a6aace1e2cc4dcb3a6a7ab778a1412343d4b928b7273233c6ba8d9485bca69a16e5da34f115a7ead5ab1f1aa18a6d14a7d5589b87d2b6968114b40b556a1aa7d78abc5a82b652b3469132cd1f5289bc8c46ca431e9b1f58859a34ab8aba5ac64a1350a79ade3572fb390e72546ad436ac440ab5aae7)
(br 120
(k 7 10 0x18a414a123a6a9a5664755f370fa29d3a39d1a2cd4a15ee98e8a51f48d15e9d6ac646a9d22cd0a0e99aa0a8d1d282a05421d26ac3c4d4a532672475d2275ab5757cac82897ca464ce44eb56ba2d4a70d22de5f0525ec99e81f47e18e73d6ca735ce63b1f)
(k 7 11 0x399531f0a78fa264666ed50294feb31aab19b92b4deae14f4f11e17d572b44cabcdd424cd131aa55cac354b760557418d559cdd5e4fc8ecdc0a673379765bcf63ee90195058eabe6e26e2973764cec2b242cde1eaf9291148c8b98ec915f0515e9da2337898d52929e8d546c3c56d6254a5e9b8349be7b050d55991e4448111240b554eb509b4dc4d89147d2e2e1948f54b263efd))))
(br 137
(br 115
(br 123
(k 7 11 0x194c90658894392a1ab10b23e95135b044ceba26a8d92acc598f6356420fa574d2b31667b88a141672d88aa426d3a6aa1a2b44694a9d9ad8e50c8ca1b4f233375983eb049baccf73914a4ec536d6a9cdc319674f9c9299289b2844a5393eb049bb1dab15)
(br 119
(k 7 11 0xab242d50d553a2a4394ab1139484508fb156a80e72da1a4a911f652c114a295622047d2c652244454b1256428ca948a9395a9f44e4faa16accc1bc2251a73a1a2a29a9286b88d2c294d637d0e5a21e66297214e63ec7)
(k 7 11 0x29e4362f392869696d9cb1c534a6a7ad53582b55e2354a22f6d3e9ac6aacca79c8b30919498e4094b1f41e5b4b20e135a5d0e52122d541e9215252d0d07a88d5465298a8831f43563294acc4652931d67510d58ca866705)))
(br 123
(k 7 11 0x1110d58aa22a126a2046f272acac5aa2bc871a47d27f598886aaa56b2d24a1fa92b1cd54a65a4456a1f48d20457925acac45262a21642d50d596c4543232525284e52d41a955e18e7d13a8d17657a054225b2931c52a76231910a54835cb474c454a0e61ee7289089398f6b310d2a91540a0c454732b685969ad5ec9)
(br 119
(k 7 12 0x82c7c558ab14ed55ac441f48d314bb94852a0c8d2d5aa52c2fb11244a5a5c1d572d25a9c85dc653a2732d09a9225fa5c1d56106b52971729daaa105f908a596e320fb4947e0a0de2f8a5359a444c455611a4c957350fa812929c9bd110df050fa2f843b05372325e91aca8887d9cc6542c7)
(br 126
(k 7 12 0x1f46996a2220e0d683a2e899ccb441cdd5eab23e2969bcee22444fa3546ad25113489b8d6691024dd62892469bce55eb526a2acc7a48639a4e9a8c144e9d253a6e234a763845cc7558d2892044c9234dc31d1735aad1226e8326ca740ce49b9234dd8e85579372ad22c9)
(br 128
(k 7 11 0x1230af6ac648ba3e2bcb59b88882655d3eaad5f0791863a04d544633390a76a857a22b59b89ca233731e46276d5446325241a50d57a3f5182cfca590d9fa5e21b3f539112226926a40a0a889f440a0a9108120aaba5a966e26a888ca4088152d2c27e96ab8388520e7914a264fa48aad8f2d)
(k 6 11 0x102a11431d44490c8c0d74b4e63ac9040cd542474c915640cd55e88c64948a4d2e6e324156a59bd266647c9bd2457a3f511028b8691b47d292512141950eb39b90d53a867f05))))))
(br 142
(br 119
(k 7 11 0xb70b7b38b73ea649c9aab5132c518a2868d9ad6e2944190e4dade9a2944aadcb56a9a43545bcdc2a5d3239f9232d67216f3978c7c31d560e654a1d6b1106aaad8e3a4693556e5946aadc4451e4e9ab3f272c7438bb31c7887d639396aadd36a11433994923c88a9289139152d59fa1d6ae7)
(br 120
(br 143
(k 7 9 0x14b14e4aa6c2ce9655d8229c94a55aa16f0f74852b1c6494ae99cd7452a862ddaa5042dca74dd2dd30522e14b396396e2949118274a728d268c111609b0f46adc59a2e5b9cf39388911368d53829cb754d2c5b8b754c3c91ce52a6b)
(k 7 12 0x8b98e0d7194356e9b2cc868b374a37370c1958699bcb426d6e2de7a50e321825ba6e2e305393a42ddd2d50ca2ccfa992b269043ba6b3050b74dc6e6ea1086c5d4e4369e16ee945ca7a188329e561f463d0d0d2b26aacc1a4c929506274a559ba455d4b74c166eaf0d660841accc7a18b39c85789b5998f4318f3746e1ae7))
(br 126
(k 6 10 0x64acc1cc65aea72839babc43d3757c94358c58d93718b1b21c46d933b34835a0a22592c757c1c31e722bb491d28d8793926e35d256a16f498288913a9b08f54a45931f)
(k 7 11 0x15ec9156508af64ce44d696324a119255abe724de2a550af9c95623cab8c9399182247d2555eaba59ac6488d325431b22a4dc9626f0f4cc4de93152f93f2a515439174d858c8ca5122c9192a1122b71aa39c3e3e4ad374cc559ab4b14a4492a731822aca18652547d9bca52315578839a5192a460ca4a19aa2a61a83d6423e328f91b22b3783a95cf05))))
(br 82
(br 128
(k 7 11 0x21ab52dca6a1a56b9c3c61ea595a25b393c6568309f9cd6e304444e6b78782af0d34adde221b39355ce9b1562ae5a52d2d25a2333526ac1a59ade24b6370711b41c832bce66a8b715a46b561e2a441d5e889ccd55a90d2428cb55ce39d0726e83c6de2b3)
(br 120
(k 7 10 0x86a247d46c25502564b5224958d94c3a47d8383eabc69958578d32b8691515f2b2863ec6457ba44b4df0d40a0c43486a3e5b22a96941869a5822bae91069bc3486c7d6e9b2328685a982f731e564e51b4648692a3ec54268b7296c1418af1a52b2d8395d1cf0d8f9ac9ba0e7390d8f9154b5293490f2ae41919a5c1c8fa32e73588a8d25249b071154350a2831534cde36b3)
(k 5 8 0x4451521ac90ad436668da2b19096c351526e6e085868e93262a839582728386b260ef7)))
(br 120
(k 7 12 0x3ed743ea6cae87d9aacc8092a4d4fa6b13620c6b958692656621491166651014dc9bcad1fae9f43e922559326b9a84dcd29b47d6ed521a2249d246ba26485244d6c925a203353e87d8f90f45c8bd3c7ba1f2b18f1f1ab374d894a325d4b50d1d286a329d083ce4e99a9196a9f50681)
(k 7 11 0x2ac8a84ece61ac90c99c8204fb358ac64869024552d6a90d64886d7450e5274993159b828296d661ae70d5928a1939adcb61a4566ea14d89aa2240c548698f2d2d4969398684ea0e2ac983bdc558a4911449cc29d626ace56a25a90a4a7311f6395d9ba1422ea786a4a1071783a3f3964bf4589024344a46b3e93729eb2815a89495986ac44e6b24e66a81739174dd07559192ac40966e708340ad5ab01)))))))
(br 89
(br 87
(br 130
(k 7 11 0x1e2a12448eaa4638c94f8c94890d31cf15291d3c50d549c4434f14490d549928513e21a639a5424a4c748841ce683244a152ab45492f6498efd142284915690d24592267074a44bc979fe4e99c3450e3af152ba407ecdd166f5488b2a5193a5230fa1ecd23ad6542d5)
(br 100
(k 7 10 0x21b2f226ff1133d4f6f715d7b8f59281d49c9b61af597a641ed8e10a4cbfe423fe265742658e24e85265e32d435ef0725e29c86a7d1225e7ba2d520f6ff48855226f7226908f5435377bd6c8688b63cbd32fd0fd4f87b215423c4789ed223f43fe7a5661a8e9b5320f5949217fcf450d077f89b891abd0ca199de31d10626e694586f44c354ae9)
(br 106
(k 7 9 0x809018ca947493b8ca7423287529231398c9bd32e710e3a53a564388d32113ae95287d0fa8748443e3ae94cbc41243c4d28b5287fa0e750b27f2267b4ead424e7f0d3339b90f4f499c4c87c84999254761ee97f87d23a8c919ac8691f67a8713234c844e8a1a6e7f8eba5e2a1)
(br 76
(k 6 9 0xf7484908aca751d87ba48083d5ef231ea6f92921839133d46393a22c6b1ea7b32bde22e71117b897bd4ac86d12622f78689b638e92b492a27231d292c3dfe3a5e2a1)
(br 82
(k 7 10 0x63b9c3dd8e7fa844b58e869ce2427f1a5e2434e72929c886bde32b50d28cbc4e3071437f94319d3a43438a763210b0d50895a0c4351d388f723b372ed0c1a62a8c92790c1c122a7107579fa1e21a6b9399de2e91fe20e738c9ce2b2f731c9c88574bfd42ad)
(k 6 9 0x24289ad5fa75069568f73a47bc653a27ca90ea3d8751ea7b7ba74638697bab5ce21a56a7c3deba56a756a21a7f9ec6386d185fead054bdd3a869fe1ee9d434c7429d54311))))))
(br 122
(br 53
(k 7 11 0x2944c9d2731323a54a6725e26453b25fa0cea1c75d30f1fa929e213d64ba652f7093aadfab51227e90d5096a265ce41c288a53f922e978846a843c64673878ba4b741a943fd2f918e7928d73fc913f506997b89eba480a4a203414f6b699099928997bd0c4c8994689929d92b71d2f187a2c0b5326968d7e8b12948986d88a847e892d2e0ec94288d06978956a529692a856ec7)
(br 174
(br 100
(k 6 10 0x49d1648aad0d122c71228884fad4a0a92917e8ab0f1a5d6d2f4c9e48884d9d4857e97623c8563ac422cc75094a445395250d3f4bb4cbdc8e8fd4287ba4e879754a3fd762145d3f4a4c7522e9)
(br 76
(k 6 12 0x979d30f1ee3a52505f49cce1e4e71187a744e54991a82969ee488e713a4e511495492eaae6649dfa202889748e9faff3c478a761e8b1e2bb)
(k 7 12 0x224a144c7e9e48396e693a48698e0639ecf2136ab2b67974c3cad956e70e7899ee26cf2754e84f93a479e4695ac44869fe6391e18f133de0e2ac78a1c41bdd6e0919587f8ebc4505114e8918ec3dd2a50f22228f739421d5565d844aaca163805f879ecf231e13110a10be939ee475ae8387ba53ab1)))
(br 42
(k 7 12 0x1420eaa174c744e60e505fa5b88b74a347394221ee929693bf5565d88d11aab2858eb111a4890a2c4f75b94114eff11246936c716244827d2d22ab7e84354249d0f53a2c8ea45d2c91e24a4f17b92743c87956fd21a94cbc5850d4a65e43cfd74894cb464c34fd7ba0c7f8e955a53251e23c61f01458f11e26912991b5d7699)
(br 31
(k 7 11 0x4cc3cb51228798ec91763258f1309d5589164899788a1325762848ea443a9326ba761ee90bb10ac7648c773842bf41dcd7748734ca761eb10a0a65114e9e2444997396a445424f4fd25e99a730d64bdc324ab3394e3fa1e638838691cdce8b088b9cd74ec3cbb11a428d239b1d623c4539233c60e8b0f1132c9839aebb08ea75af0f74873ac494a342dd06a11926ba7c1cc46a2cbe1226925ad741a65ef73)
(k 7 12 0x8d1ae3491b0715678a6463c443f83264f0d21e5aa746ba4eab458a563cbc3f8fd878a707355c1c33b9c4c96e2adfb2743d16193073f5762349d11afd2dc5261e739928563ac42c4a54a450c44969fac94288310667133399163f49d3388b2765e5f4c873252831fc789928b5bbdc33892c3ce643ca53f85ba86731927f0ea4d5326499d2214993c8c7bb244a5ee19e4ef123a78c3d163c44cb2576e9)))))
(br 127
(br 80
(br 93
(k 5 9 0xc92c4495376b9ec3a8de368fa2354d474d2485ae991ee1fc8e9b4d26bba44c91a1fd62ad)
(br 69
(k 6 9 0x692c43686d87ba44cbdc4953214b3d1930d2af1d7489398f233c474c3daa551071d2f7918d51ab251579eba61e6b053c860e484b13de4a1624ec9483a4a24f23a4c747b9ae53cf5d31b)
(k 7 12 0x24a88ccc2464b1b1d20e956cdd6e1ac9bab60e242e924f11495ee0a956c4490a3ae915b258784852307222852dc89b54348aa4450d0a99bc743491d3252325b9ba449511163159b858c961ead998a48bf3d41c749622dcd73de1e23593258d9fc244852b4569fc6b10f56a1c5621f11113214793b90e9924ab710e3fb5492a26ad9992147c909ee48c9636c7)))
(br 136
(k 7 11 0x1d2569fc8b09d3f8e90da34ac5162741a5621a4f29963d045687baa469a0ad456aba2b4b1808a92b450ce69d10eb5928992944dc798eaa4194e66a9255489295d8e9cca5a1a75d30f089538434bb3aac4854d857d4136c75324755218e3a5171d152638e93dd170d52889bdcfac9)
(br 66
(br 100
(k 6 8 0x8d1d35d091122c7928a1a44a5748f747c2b27518e2397523258dcf43aa92488fa47d213a5134d93d49552fd)
(k 7 12 0x35dd31b26648a427ebdc7496e7e94983a6620f2120ee98d9253f5ee8b101494d26baec1cc1fa2eb634b1c26516908d513b253f5623f5ee1ab5750dd2404fd2367eac44eb54f2252e91218d9ab01129564ba1325493b594a5ee3a5091a47495d4c8d35907358873748697baa6932546c3c7b9d22744f5d329454a6a7b014c846e9b013dce9528e91322953b211524ccf5aaf1))
(br 143
(k 5 6 0xb50c934a2c4f5e264c6c6b90e324b515b2134aec55e46c7)
(br 59
(k 7 12 0x1e2abc1c6ba0e8b0e94596a405e31b242485d30f24a4955641c469232564a1e78b1c749257b8909d31b3dd16495076387eaa4948a9a09fc748b1246e98da2c4c95a0e6b148682c7559253a4575d28b3dc23491929214ce0ec76491b24307099a4652908a58dba5e22429ec6c22c22eae5696ea991a660e71d1a4f7a1c944951dae9e239892d648ed0d224dc48e3b4345848d1604d46d0ce71d54ba61f49)
(k 6 10 0xfe484b1236e94598f411214a55a6aad44352115248c956e12325485d2c927a46c5293d4cb564211b29485d2f12366a9291933d24284a2dd30f))))))
(br 107
(br 123
(k 7 11 0x414b521e496468d0749cd1b291622c4f25a91946a747e8b12d49494a5d89139a355a2523ba468d14a48976834ccb45653a564f22471b274fd4351a5260a85135569d22343fab4495593b8bb4dc8c74a324666ea58d8acac53aa10a54188c8ad9bc6d4226ea124e9f2956b11)
(br 126
(k 7 11 0x46cd51ab0f1095a923051522964d65e2a6af1b4591b5048da344eb556a8283a4e68d2645a8991d31d54aac2931d74a74d5879dc3a4e65653a0798d9bc39adc4ecd532405aa2ed1b82a148d9aa54845a26a955815643cbd528b27d6b11)
(k 7 13 0x99a2c286365dc8c418bb34a2250c64748d50ab35542e987891045692a548a8636285770520a20b0d0695baad1644507122b7398e7116b56a8b744425ea95ba22ab0a75a93d27a8b52932d5878851594c9e41746dac8d2277215295229522ab0fe14a48a1f2f415168d20a888a7295aab58d8a92657701)))
(br 132
(br 126
(k 7 14 0x46ac44696ad527a5696a48c1448b245a88da263a63b3748c74839c066b0f468ab23f0f588b544c8796b1f6a9130e6639764f5531f82863c7d9277039ac4d58791f8292523e8f039b15533764a14242731aa875a89b648b53262711)
(k 7 11 0x7322c46b1c89a6e6f1378d854cde662a61e46d2f43c99a1e294ff3742887916ab26f1b50ba40c99ec163e27a82c7d6e14a8723f056a82b25ba863a22c549fe6a8d13ad508ec9d0f9584754d3f9366ea574bc458848d1ab110aa58d8b12949391f8d8ab1ce1e8d5b8a69ccbb1567398ea52c55a0a746ad4458c7a6a946396a11ec773ab5ab01))
(br 137
(br 123
(k 7 11 0x125091569072b51b1918e94ad4749fac914a18f073f486a5241d2363ab51a5a848bf5932d09d15a4cb1e6a20ec752992a113a26f0d27452d4ac750863a95922848693a7d2956b111220e7596390d16a235232908d294ee43b1d5a2d456a7443b1e22e7)
(k 7 9 0x14a88c6496bf42e90d2ad4b0516a324ab7ea0a32434cb45ac460e4447ecb4839fa50c14ff2709b2860a15a8d15a88ad446532d58084ea226aad4a48a96ac144db25fabb03554ab51329689988aac2455a14a9b6a888cb532e78089921c64a6dfac7))
(br 142
(k 7 10 0x2ec276ab324a18da94508a18da4422cb526687aa5aa24454c3c3c97643c9b54899a1eab12733c6d22a174c1450863ce426ec750c3422e1e488992958f1f5b8bb087508a573b1c1ce50d5d0f1921e5d8a563c7daa236244a587cdc2365ba2d4a6908d45936488670672a937348da8b52a85d2f111a829923262221e871763561e26d8f1f10f0710fb890f324fe55ba4eefd)
(br 147
(br 82
(k 7 11 0x21a245066496a8885ac354273bdc16182cb63e2de1a524909052994920ac93fa144ca84545418295747e42a49a60ef110d78886a350521af127ac9428c9889053c4789aa86a2d42e915a6a8b588837c148d24282bc50a234569aa88a5aab3c48da0f053485a98f1108f6393d45b55cf01)
(br 72
(k 7 11 0x4a48daa50a3f5014a55a4a5d23f4f1404e9203295ba3431d1a78855c044a5014f6361073d4056ef1349ce9902e8d31f8d9fa1435983854c7ca15b9354f5d3051058da4a4850508578cb60e0f7a4a42857e8524ce85285d2c9)
(br 52
(k 5 9 0xf27bc4463b54e91e21175780a4a748ab326228f1053c4c93f98f1b11a6488d78855c058eb7)
(k 7 11 0x5042866a992c5051e254a7274b54215fac919211e6aa2c4c879414c947b1dce2b41fe364eba4b70fed55087e9e29913246c0474b54c942db42148da84e7ad91155cc7222fd9b9212dc78b55119595b524c921aa1748e73f64a15a791aa0f29963b9c2dd324ac63d6cf28580d647ba0a20a64c7dfa099889aa79416027d))))
(k 6 9 0x21a3fc64868a18cc6c5ba0e1ac86add1b908b741c1b46941a2c5766e5bc3c8390d9bc6dd2f104456e733c44f516d5878ad3550f16ef124254922ab13d6aad63701)))))))))
(br 93
(br 137
(br 80
(br 116
(k 6 11 0x3dc409929d09b40a22649f43fc829930d205063dd366d26e2330735c2788e0e45520a64a14af374193632482992ab4341f59240cdcef330d726e463bd932120a4750d26b5d2b4aca6b052066e7f)
(k 7 10 0x1ae4da74838996baac4c95a4db1c242af0c7a1a6c18f078c9f66a6483ea7c4ea1a830a69b1374b4fa7b88bdc48c63b260e6089d434c74dc9b9ee22f5088a0cce0ad9ca23373d8a59ec9ba2a90a66242efa5a0e0eff))
(br 100
(k 7 10 0x99099a14fa9d1d23e87d0ce1f4ee90ba52a20e7e9de7d0da999fa3f4ef3ebd532ab08d15663a248f9d2957a91116a3d58f072a21a4852f8eefd3a4fa9f07d3a4fd4283bbf41ee0e3bba4814e9073dc54dfa7d4cabc31dfa3a6869b)
(br 130
(k 6 8 0x7d1dc3e8eea929235ea2ad1d2448b521454bf4e93ea7c748fa1f4fd3a6463f46bcb47e956afaca547e8e93f6869b)
(br 90
(k 7 10 0x2747a89d7b9dcd70409f66a8e9ea13e5253a7d35e23070fa16295275062046921c58db412a7d5593a7b3b8ab2549d6bbf43b887888565af114a83b9f51f35c7fca51aad1ae3b8809dd5621c3b9f43bb5d3ad5)
(br 85
(k 7 11 0x6a9d211a7d7e9dc3fe6622a86ba6d2274952649aa05faaf1d26b8993e94d3f50218e7956c442b23ecccf60fe4fba60e2749509574ac4998657ea66baf512a46895235aa568d70ee67074bf4ee63c1ce613256c847a95efd41c8c4c92a468889f44cb5dde2544ce229d74c644a89520e3f5064aa65ea2044ac44fd30494ab42b3077a89aa7d170b6c77e8c777a64fa3f47ea54485de7ea65af2d)
(k 6 9 0x409aa9511174a64749026a8813a4d5578f788a74a18ad204c7354fa2b5ae18e7e9aa569dc4c93a56a0c63a6e468d))))))
(br 65
(br 107
(br 80
(k 7 10 0x12a5ac7448dd2888e9829b43bd627ba0a8d22a8ca2292925445ee26e7d222829b5d28107d249113687d0eb212225b9b5de2423ac7491911476667d74aac77891ac48183891ac484a05d29d074d06661d31d267259b92526684a42243578eba646ff)
(br 90
(k 5 8 0x1ab052c47aa3c409ea252b734a221ff071ea4a4ff34adc96a3b1158a546a883ac5ea9d)
(k 7 13 0x8d0abc156e6aac4809ea1aa475d2b116e16f3774abe0a950969a632991ea3546aabe329d1052471d4445ba222c646f520e4a5055b9aa4b6226d11d748889378eba5eb3312d82834add1177c844b4d23a489b08339a696fd4a8e93f4af1fa07599ac5d2f54e8998ef909117e9a43ca7215479222499994b24ae97ebd532ab)))
(br 122
(br 119
(k 6 10 0x26b174b696990e64450706d6496ab73e8abaacb525292a7a17e96c947925444968c992d2d4295050c75fe23c4ea84be4dac44e85ba65e225296a64a16496af7)
(br 131
(k 7 10 0x9d11134a844ca1c5791d444c93e8993251e264c90d2648fe446675950a544c8f106d64c35424453af707ea1b41326662ac9d0af5593b4323c8e91a4ea841fa99326830db9ac47f90d2755d9b88a9fc55e6ea594b4e646fd22a436464ee23335591578895a644750d3e83ac34daa11398ea5592e9)
(br 155
(k 7 9 0xa191e952227eac48709986911508609326fa18a147bdc4a8a158adc474fd4a8ab0fe7eadd324e8af11e5b95542e92b22dcfd58850d2ab73f5921eea14944aadcfd4c8a105f1a542b10fa3f55613b1d455e29907d5087d4c81ce662c4ff1d4ab25d35d)
(k 7 12 0x2c48747823c6793ac4878890d3c4ab6084788550a544b4fe5aac56e23c509925aadc78b05ee3dcab1eef111e55d6e7bb25d32b1114a962325d20daa12c478a556e2d42dd2af1078a556e7eb262e32446a22649b4fd2d5ef43))))
(br 132
(k 7 11 0xd28d0d225677c451ead07d232e956882a32ad5ba6c8c857b54ad444fd9ba56445de465273bc9d8b13555e88cddd29d0ff4166e444ad11d234ad58ade5644482962ad1214d8fab77783eadc1f56eef0ad5787b20a88902b73ecddd2a1)
(br 127
(br 80
(k 7 11 0xb70ad9ca2226759254acbde4a23a6923a7d74cdc49c6792833ac52188892a3a3eccc64c9dd24748ea5456622b115b210d28e91d3eba56e242e9495ef2b1113a66e1d3250d3211624cdd290c756eef058c3521ac89526ee98e858ab458a971d3484e63a9521a8eba4fb07)
(k 7 9 0x1253f43c532592527d2423264ae90ad3492541c58a0efd3a47d64a14838fa264b1137a5a54d21a443c348f0f2349f56a0674ebbc5ba6c1d31d4a9a48395d959de7d64c445b87b12ab79b874aac74a560eaf))
(br 142
(k 6 11 0xbab74aabc938b79ba845b8e912a50adc2556eafa188745e562dc9b2846a843d5dd22556eaf9bbc45791e0b72755f3774bf44e89d1560baab3552a232c94eba55f071d21e2e92856eef)
(k 7 10 0x3f4808c13a60b57082c365621afd9badc3c56e3de864648bbc464bde561826a89d74bc46089d6a8b4c454264bdc64bf66e3546a9f48cba4445d27886aba6323dc8aa568cba5929d11546440c35d278a860e324648e982cac1d2952856f371d2508a13a4c94ec1e4eaf))))))
(br 145
(br 77
(br 80
(k 6 10 0x12b7f8d77b8ff4743695a3e9a4c10ea3eb5dd34923616ef558919445ee3060b3716e6b842b5dd223d1b3fc468da4ebd5ef25)
(k 7 11 0x74836b5daab11faa90fa49cdaad16e5686bc0582405aa525d2790957496e205822329d255aa23f1d2bc5bbd532f1202405fe6b880bfc80c24770eed7a48d7968f1139abbfc7fb1cfd213058f88f09536adc425623fd2afd7aa3488a3649dd24ddfa26efd639191ea869fab12428d08fbc63a47dfe7aa556ec9))
(br 107
(k 6 11 0x5b982a92649d2b51a2dcad5aa1c1d4f70b1a1d5c733b850d4c763dc46963570f55a81b4aaf75090e568f132444a10992c4952abd51e234749ea95318991629516a90d0ce6ab)
(k 7 10 0x434f14f91695abc50bfc6488b508e9112b11d29555bd42be0e194e9848fd12ab71424e9e2e913a274f14a8e955c1dea770e9788c13a4a92560a222509fae90fd74c7c27488ab50f2b8492b296abc7c4695a3a5078ea4aa17f89514269099275d27b92a7316a202c14c85f508992528d11ab14a8e92c49555955ea8f)))
(br 153
(br 41
(br 107
(k 5 7 0x1eab13a66ea10a1458ef4dd1e1de8f58ad4226422c5fe293411433774847ac49bba5eaab)
(k 7 11 0x11147cdc2de76ef1925b8b1192e9214589d2a19b89d2224466e950e93e8b134aac3ea860e215deff24a1e2ff9584b56e5b778f122242b245b90b0523a58a0aa19ba6c222b51fe88a848887d2860ec911112d3eb260e47aad2a2ac9b24a4dcac2b2fd4451e4dcdcef095649599b85f1ccac9555707588ff0ea4dd32f11424db2483aadd2f5))
(br 57
(k 7 11 0x88874c1511849ff3722e9bbd411158ad423d2ac90ee1f4e94aaadeb0708f2dc82ab44eba612192957abbc4b51108f58bd56a135445fa4d5117ad0d56d725a2dd05468c1354e92dcf57889bc6c4166e3a5de8f1253a519a78b19b8e977add929b)
(k 6 11 0xa6c46b2a17f858a844452a7487497d62ab12ac97ac1c1d2a17f8b1305eaef1de0c19bbd68614228613378da6c3fc955a874a04ff50856a34951d26aa2d56d7)))
(br 161
(br 107
(k 7 13 0x1e56246937069ab88ad252d3cbbc3ca6c8d5692b050f7928f53de6e0ef37c6c1bcda3a4ff3731a84254fe2dcd5274a1458ef4dc7a9cd1eb50f258a0a16274bd4414daefab877c6c979621a60b2d162f55a8a1132449a642175050eee97e8a12247ea347e9213f6b23f5210eeb188a54c60b75a9fa8d1d27d11aad2424ddfa74a245a9fa9090288a54e6ab)
(k 7 11 0x9b156829e27e82dd2a55cc79bbc43a592fd4dc743c52a27c7f22c739b9562d49d16e7893764a54928b73a66ea10a6254e6ab3b855a544e895648955a9cd1e1117bcdc2356ef10fd589d21fcc74ab2536254a12acc1192789560b72ad2b2d16af79d94c4e89f6489555864a22955a9cddef5))
(br 57
(br 169
(k 6 8 0x4b43a6127fc7cf511e4a8c97488f414e984864a55eaef0852560a254693d56a2b4fd2dcaf0e94492af555b5c90874bbc7ecdc57b5e0a3a51b31c3c9d24851ab77888f3f51b3a477add929b)
(k 7 13 0xb723c326730723e7abbc2551e0eec93c46484ab264a11ec92d64f411e23d49564ce464a3a7acb60e16b1b23dde12d7ec6c3bd5a49d1f4ac14348ee8fa4eb56bdcc78a0a1e213e4aced92f58393b47c82c2447d2af5779ae5320227eb777a3e23e7aa3d1b29e8f91ab77888d96e74bbd929b))
(k 6 9 0xff3d49398e26f2731ca61d2ef1fa749ab1f182325fb37ab8a13bc4258f1f8da6c1bc958296a304e90df1b26eff1d2815088d2249528556d7)))))))
(br 85
(br 87
(br 137
(br 131
(k 7 9 0xd54a9434c9cc809fa404fd9b863d6e5a82c9c1ed42629d26b83253ae90e6993b8911aa576df4335c6a982a122a8ca0ae941ccc1b542104b14e92224435a2450a0d82245aa1bc7b072549dc1b642245526b1213b8809f58e734c83bccc4ec85d34b)
(k 7 10 0x49c4a9cc18e95399ac8ba4ed70d53a696354fd3a67e7720c8ba0231dfe1ac4cdce8360895245056a93345cd77493f35d17095264ee1336f39863272831ce67377ed0c1ac8331d82245aa5a46bccdd2354c9067418ee74ac49b8a9a19ae74cd4264eec77ecbc272fd968f53a6963a60a52c9b136570b5a589c952fd13ae9999de6e102c13549bc45ce1fb2d41474d2dae7b))
(br 65
(br 116
(k 7 13 0x95274ef1712a48adc19e2e4e482c556f2b07ecbc474fd4a94a4ed0cba28499a74f626743238690613ea849120a4154d2ea3a7ea556f3705d9989d8787ea549ca2aa55bb5c4dd354ee2a2c44eb267224521a584e9cc86a222449527632829847a9199dc566707)
(k 7 10 0x5d4143fe4282b244eac4839ae908f54dc3d6670735d631113a839396b8b11274eb243493a48b5ccefd10735d2247425602d71af0958b5493a424de5e25a7ea1a5d21a8ec860e069aca32a1434aca334304d50a32565130782b044aca19af21488272f5b1cacd60fa175ae912860a355114743d4ba28824c052b1225abd503290d578a3b1925649e0241dfa789a52ab7))
(br 107
(k 6 8 0x1d22dd2a8b0b1889fa244956a9d2630916ac8c2a5162a5361d2814e91221ef53f43ea4258c05323f4e90997e9aa74d0c96a464b541938993551199c1d2a73)
(k 7 11 0x2049b9f6661f64607f218e6990f14163ad5306864cc639ce3fcef430d582cdcf626e7b103230fa735ba6c748fa4a8e6254b141443632e912a225624547374bd666113052c4958c6314e6959189d2969504ac747acb521a59cc829621cd2b230e922a90a55fe254b10e68aba5eb333b8a0a6a29280d2e8691254a5a4e4494b4c88150d2a731324494b488734ac8cd707))))
(br 99
(br 137
(br 131
(k 7 12 0xa193950a9450a441332d3e96d330c17a86b15a1b532775284c8ba7711a6b11a4e9155098cfa1ea509bc9aa76969ad234b08d0fa99a5a669d84492a48d9c0ba3cde532264b67d09dcd5326489952889104d3433165a28662a562252c44b05ea73)
(br 151
(k 5 7 0x509926b192354c28a9dc50a442b4999692d455dea5182f5)
(k 7 12 0x4dc9ba669f9841426d14281142794d8815287acacff3ece49b8f5998d53f5119f9cc3d6962234b7f87ecb4a10ff52862a54e7119f99c15d9c9aa569dd4a489392732db1a6618256a6c7795a4c9bc4899c0cd323f4ef6a95a770fd3fd5a609aa6ba5877b54ad1fe9bbf47f9df3b1fa1494a54ad50d29977cb49b856cddfa12b4b13244cb5de4a5ff1112177b9c26c8960bd4e743)))
(br 77
(k 7 9 0x3bca58a182cdc9fa6e3bd373d89088d358faef5b9cc6a9117f895305eb3326e4050523aef8d893a22509e4771cd6f2306094e1ced54abc63a202790ee1b4791ce22957f8813241b4731e52b1112a39adc3cb05eb43)
(br 119
(k 6 10 0x424f5078a76a58e8c17a93d0f53e9293494dff430b7b18a17fc8c20e99354b78e9234ed117f89dade1252dea044a6491908968a573b55114ac742729588bfc4abd68673)
(k 7 10 0x508ef330957fd0d4a3f4244f2c17a8849fe774441624ac45ff431fa60bd4e6a70a19388292a8886b50c9c6aced4a095a0839ce6971d2731b125484ee14d420d239a554b88cccb391d3e8b123a9550c8dfe272a5d0c3c92a5887960ccc4683ba2c892356225b434a9cdeb07))))
(br 69
(br 107
(br 98
(k 6 7 0x6944487bd4404550e6ef4cc84174b78e8808eeb71fa99d65327910111d34bf6b21fa809a56e3be2295)
(k 7 10 0x115264a94e4264ee730fd34896891a0a55ea1d24b4ba6924a80901416867712a475d2f587a0c888a49dc294a97492b117f9254dc990ee837eccc4e4a9a189bcb51126ee73983ba227aadca59114b4e654bf482b561e202d53f429daa29d6e730fd8884aadd117aa0e4e444f508d3b8d5349ea88bf666b5))
(br 122
(k 7 11 0x8f1dc47b9c609d23b8589d34f3fd1f3708aa3e221cdfa6081ceb33774a9c78862a645ac44f24a8a5222c57482fc44749cc53622436831558c1c182e72dc74839ba56f37418c524a9bba54f0f0c54c92f6096e20c20c314bf4b609e49503c8aa5f1fa534cac60e1113cb04b75385ac1c4096a2058a444fd649e43496a64a543c92a1d4953f4d22aac51f27)
(br 127
(k 7 11 0x12a41adc1a4c94c93350d6e50dd21f4a528677b2447ac416307998b1a1ba6927721e86a0277a560b195a0e8f1630d26e83ba6661a47d2661dca7878efa5a541dd0734ac426eb741c7729e661dca787ba687111254a87729dd214ae96084ac7562a1)
(k 7 10 0xef0e941895479a4a126ae714e4ac73c051e11e692860f271ce77883c6cb711973b060a44441d82a1749070a1a9e3701286ef133839dee99d83060b2b16e4794f010b618305254d250c1e4ea52669389dbf4e9418b723e561aa5b9d2a51ce73539df09))))
(br 135
(br 107
(k 7 11 0x48c509ea831ea730a1928734251d7488ea2a9184699c2364a8ed0ce6e97a8ad1ce7aa658a9d08d5b88d12a6348cce12a99202889aa445d2b1074a34eeb739aa42027739c7ebd51a3d522444889e43f5117a9a4a94a9013d5250f534bf4d5445063f47ecb480b9c2c52b111fa88bd4e6b5)
(k 7 13 0xad304e90f2829d2b707f9eae9a196e731825b9273fccf2b15a889d26096e304fd2dc888c17acce6e3242963a7aa6ec122e2768ea547aa748ea64ad3b88e9ea997396e73a1a6c5288926ca56096a19c7fa0d22494e91d2f509174cdc39e3a16a777fd0ce6a7))
(br 141
(br 57
(k 7 12 0x4dd072dc9bc245bbfc4cd623fede2d4b7a7b5ca7a6e2560e27a909d31741c4daddde264b10ff5896ea91077f94ab53bcec485de14331642ef8e8a7123079385bbf42de96589125652ab51aa1df214156e916bcb49b9013a54e2544aad5ae4dc48532b735ddf1126e4760e6b88e9aeb5305dee7)
(k 6 9 0x41d09050a460f2714e0c931a860eff0b60fa95998c57e923284e74e8a14884891e4a98c92852d0ca4a3602162634a9dd6ad70ff479361de3251e911278390977a9483bfcc67f))
(br 147
(k 7 10 0x1826b23ca09e2829624dc3c96239e0b2b4787aa3d37330c94c92f5691e26c97bd49792982a958241482cad6e414b11427ad4c41542444c92c5eb3383a0c2f8f50fa58bf5059792d3d4a183c4c39cf58986ab9cf512b116b8914147a8f548a6c5a922a720282a227ab5d6e44c952c4c9182630b5888c9254b17aa7e0e73)
(k 7 11 0x1ddfe3a4b17ac1c4dce72f9053a52b8483a5825f7a8484b1a4a4b07163377fa3c32450adc82a963a8492f0be39ac43998264ba5ea0ad5887774cdc9ba56b71d258c1dfe83074bd62e3fc58bd66e9b1117f9ea96a0a7389b549114dc88b54ad223071dd6a234889ce46ab4839ce891fe82a848894a284f520ee79aa0c3d87b8ba6d8313)))))))
(br 99
(br 91
(k 7 11 0x3dcc91e4193257f8c92865623b0d9b9df3314a4c888c0421a754cbc5053c9190ff43e3e77c8443cef9d8969a5eaf721305468f54dca5a6eef649cc78a0a20a798088f9e4496928fa349287986a42a124247d2ac97f92b47c8fbf40f357868c4a563ef1414254f25251f4687d6487950bbe3a285214161323)
(k 7 13 0x23c42a324850523c86c6cd28d04661f4348eb6a49059b9de2145389a841113d50223af14cb04f246992a70c12260fcead51ee3fe2699509111438993afd64abc93a12918264fe4294e2650c9923ea1a031121250c992ce86a86d5292a5a871189b9c84873d664f053c8f718a47c63939e48f9ce612148490f7f9cc73a87134690924a91bfc828455aaf73fca61dcffa1c4d42ad))
(br 87
(br 91
(k 7 10 0x43448b54730869d5324abc43fcf1122d524a8191a849b8811227e88b869d490a0a851f6463a47e899a430d3aac4e6c90ff3c52256919119949ab2b7b8c1464d782905324d50baf10daa120aad748690d2f1021ca4ba4a4f1414aa43d3321f11414c2810e978b552a0c281174a19ae5090d64a0a750c2951d2848e9829b56283)
(br 61
(k 7 11 0xc12b60a730f7889d23de32788d52048293b44d026abdc1b48582b5d823a44eb5d0558a0c3d4d73fe862c66e0f53fe86f71026ab5d06256f71ef37998355119bbdce789a843f68620afd9b89d539cec9)
(k 7 10 0x4144c9aa2267ba6582a112144d32226a91fe89a6e857e91374b24649fa1e24556229c4ec5d925d74869175aa0da8160a0c55daa0b691b05e221a992b42060ad57388c9e2e90d21d2f141502c104eb5d05749056aac5062b4e930458b554224289a649b92116290d0e1a4dc62c9e26fd26645d278990d274f113aa7a1ba5923f)))
(br 96
(br 80
(k 6 9 0x8ebc4569326a93724e8320a1b5d33326e93c4d4a7f1213a5059390e3fcef46d056ba2c4dd5a86a0a1f46d4c9354151a2265b1418688f9e9b478906899fd4a23444e2a7d27282c35aaf7)
(br 120
(k 7 9 0x3543fa1e69073349bc1f63a5b1fe8ea9c2d91a21e8512d469a64e47c74a3e8d2563ab70458fee921af7348f73a47b90d74a0d0a4149da3ee910d9dbdcb6a513205b4293d36a656e254f72828e8458ff438aba54af5)
(k 7 10 0x444f715a528f73d5020d24cbfc3fe227aa04f30f0d71ae7356883528d72d88b24e73116399e63e1a480d64398b72aea5869aa8342c14215ee2667eb5c7ec9cf73991f21e2dc648790ae924e4586ba2d1b829013a61e4353b7b9a54a3fc6b9238f8ff48cd24047fc850542a2c4350af725a8f8f78c9270f32d829cd6e8d)))
(br 91
(br 69
(br 65
(k 7 11 0x4b4254e91d23f1d277779ff6f0d577874a2a42b25ff570e92230d3f49bbd5923a5e282c9c3d5623e89bbf4f53c58a222ff162f5a192b11d445fe23af578d0dd20777f9025d0851dd32736bc3c888994293b1e3331ff4334887d0dea1a477bd4def7)
(br 100
(k 6 8 0xf126e4de4e4dc7f9eb43879cc849fe1fb37938f53fc1ddfe3c5eb4311d78c7e1f2310d4ac87d0dfe444859b91d10a7d4b5df33)
(br 70
(k 7 11 0xf578c3c3d4ef47d051ef19a5a6e47c8f9ae47dd3530f28c91d3d532495d343879cc4650f9d878a334b233371af0fa4877c74d796ccc264c58087fd5d0f18a85a4a5a8f83fcf1ac878d05d30f292788a4d5c9194bddeb23)
(k 6 9 0x6aa5473096a04749a54a4b5014c9493552d998778ea992323a4d2a523e7aa54def11aa425621a48fa6447e46910694a933337887bccc3fe568fc8c47d621c4969fb014c9ce1e79))))
(k 7 10 0x4a4f174a0c959af230ff1e294bd6461def51ea7f9e26a96d06f72321328ec3cf24648f9df2121ee91eaf74688d9df211ea77bdc1a4f5368f546ba5e247d5b46487b5e0a2b721415190faef3d47aba59273))
(br 88
(br 69
(k 7 11 0x3d48f8f5a1c3c84c14c91ea3fd1b878ff5090d46dce990ee7a87aa3b430ee7aa361e1de0a275424cd4321ea749d92e914a2949d5085d274751eb276484ec24808fe90c9dce8f21249e5a49c4ebdd4206d80a5650a1b27425ced5)
(k 7 13 0xe7272475093d62a398fd93a36444fd24ee9649ce7f0e93f5ea222495d3593d54223dcef70e67b9097a9fa494d74255a3d51f08d3b87b235ea50b5c1af25ac9251cc2e9fdea174738ed0dd30f1d26a9fa1fb0f3c88f0ff1b1133fb55ce0a539cfe8f3f592a9))
(k 6 9 0xc9235d24887b1ce245931b3988d3241ea8d789273d592e94591b274889192348aa6522f704c9e61e3fce93dd1a7356828622692227523a7f9133ddce9911b7f839a4e84cf5137eb2552c5)))))))))))
(br 137
(br 93
(br 127
(br 131
(k 7 13 0x2c4ef2a454afc88ad43f55f0507b55952c903e9fa77a0c875f9115a8ef0fafd64a743f8b1918ef3f457c75929909d5f854c7454b556a3bc98bf44ad316aa3aa982a4c9aa0a0d2931da8e9ed520455214c4ce6941d2c526670577a84598a9988fd4067622ed72924143395b4b989a43f9f52641418f398e9f4909a54216650c84559429b8b391ce5ea8d)
(br 141
(k 6 8 0xf6971faf735c31e221de694b8fd49ad43f44b936c77781f5de2993697afb24638c735d0a31c7e8c79aa5e3e1fc931fa9718e9b8893526b1115231d3646d254305)
(br 61
(k 7 11 0x28454c44d5152fd090a34a96a821cf72faa62220c4b9066bc5dfab516a284fe10ad5468b51da88a848896ab30f788afd522d45f92f172cdfb3709f9671154874a7297779373bcb37eb244c552292a96a8a112b2cd5277ccdd205b68f2b2f9669faa4ef888a4a23374d488a93334c5fb05)
(k 7 11 0x12efd097469362d4ab1064db24977ecdc31c572c6226a933113317ec14444d513188bf56a1df1112ee927299bf59224a74a5cb510d0d3216aa4a284f59ca34a296aa90f54f6429887ad4e72fd918a93542fd3f549df110a8a84a9126ef99ba43a66a998a95448892641d2d3398bf60a67))))
(br 119
(br 130
(br 99
(k 6 7 0x49a22588839f542a312f41cfa25e3e41c9b50ab44083ccb5565889525c9b5681a5465960e979f542e9)
(k 7 12 0x15a608c974d4c4a9ec3d90735d4674883a355a9309b889421aea323284ab483a5e4fba5261f4d7284f635cad3048fbf41bc978fa5a1f52d50ba6a6810d747d82254b1126ad7492788ca47495a1fa7d35c50d073e9aead28e97adee9498a30d7449922967d54bf4ad30425d5a52cc94aba65a3a4ad304839aea3508ad12ac316a5092a1629556b5ca28972855a4bd4628ec93d9f622ab))
(br 140
(k 7 10 0x7d46c1c1f60e41e96ab25e1f60e9d20e25a7d7eb24324934e8692343ea658e1564ecd4c783c74349269292d74ca48d8ab46e0e4b51b296ab0d79d8d74c5269d7ebb452d274e96513e3da768a2367d0fa4a8ea1d53b3128ed77e8949a43e8934e9d29f1293e93a7b1314eb0def11)
(br 150
(k 7 12 0x325d24c850ba42850655a658f1d3b44096f55c4428cad24240992e994890a644c95250a8dda1ec9f0f729192731425aa04c788bdc1aeab4c831eb2690ab31cd2b511aa9016d8e6ba2556998e87316a8131c6baae222ac95156992a5da102446366381ecb699559f592fd08aa64c78ea52f5)
(k 7 10 0xa1162f51eb291fa83bb4549421f53e588a3558768952882daad1b509f4f7111624ae22b520e3d6527691b31cb107d4ea7cab07d558e628a7e9f53a7b88911222f50ab7a8a4aa31d2369aa8b113ebf42751b8883ec44e994bdc474fa0f7112436f5591d8dc1ebec9))))
(br 123
(br 145
(br 81
(k 7 15 0xc927292a34509ea27e229d11a64942c725a88b543d4284f54c992570a18c89d7aa34b19c88d8387aca4b192896a6dab2b29a2427aa347aac60e4852d6a8ed3547aca519929311da6acb4f57e9944dcc70d27aca68628450a64b11eac99c87aca64a6ac5426432ac4814b8812c5422767abf592e9)
(br 131
(k 6 11 0x8d15e7aac43253a50932284f521c509dd1a2427e9dd621fb514fcdc4ace9408a14c8fd1c53e126509eb354685a9c4fd0ee8d58d144f8fd649311431946b1c4f8935a9011f51ad5)
(br 51
(k 6 10 0xe93f456932588fd469193a474bf4389fa74c45034524a325d23d5fa27cb130c619634588a74235ea25cb52355a235828889d15a4ea5c4eb25d3290e9446324951a7eb1c3e8fd2350635d26d5)
(k 7 14 0xd64d86d1069d2343e8c32c4da4ec468a90a645092913a61c44b13689726c8d9096aad0ae25d864f92146b044e8ad0e64fa76423d4c30ee4dac4dae915e7a899398464e9a29c441cdcc9409194ec4188364abcac8fa989193268b1116288bd53afd04eb0d0613256a3488a8536c713a4d88325aa49dc7ea42934696ad5))))
(br 136
(br 140
(k 7 10 0x31ca18a1cb5294dcd24f07d2b49da284dab49d63ba4254284998d9f43ea76da1f49d74a7c20474b1d5a1da834eb0c1354fd7cfa4a4ae26495398ad2d4a14089f9467d1861dd3f3e9bc26e949f6ca61d2d3a7b)
(k 7 13 0xb10ea3e9da9f1ec1d4a904db553a5493ed20b69093cf226d42254a92622c4a92566efd3dafc6a87e9a4d5278fd2a4a6a6a254697e953373dad450840cecbf06a9ed12b57e8a3204ad1d2b12fc594d25890a31d32518639a4b174a853628421daab554cb449c7d434e2434a35490d274a2a1cf51a4968d24f9f42b8e64e9edfac9))
(k 7 11 0x548a34dac64a0fac97e9ab2d15a28d3a2b4c14689d31d3264c642c5362b51a12546a8c46b044d851ced1ad55f8ad25a49b556a3a456abc74cb43a51b3e84ea4d069924a8d8c8f546c4a93a1464acb4aa3d50d1f4e2e964ca446e424a44a93a2526946d247eaa4a15f86aca499236a12a65a41c90bf59228d2541c50c6c12e7b5792d8bbf632ed)))
(br 107
(br 126
(br 130
(k 6 8 0x9728c8d08920546224814bad44992e24d1aad14b96a4e9b91b09e3dcde9224caf47c6a95749445120d257cdc812add295)
(br 140
(k 6 9 0x24ca3903171524e93252e8e15245d3b4b498a90ee49893a5a742cd5e49a64df1d13b4695224caf4c8b2cec97a2e93133278f6af4ebb44b93311)
(k 7 12 0x4e9531d3b42733b6a86aa24a947ca49a63ab50d26a9da468958883b4d52053a475354c92aaf1324ac45561aa8e9ec5263a6909e254f7115acdc4d532236559a404f9a8de8955a663a1355a956891569508955aa444a65aa1a455a2455aa4998881f556992a5db2d)))
(br 128
(k 7 10 0x28c1c53551ac41193dc4546b50fe2c4ab2d64e9525a408ca5581db4b518a34995e7d8ca6428d562c56aa9145498a341cc19691f1aa93198ab1daa326491a6ac1a8848d299ca8c4a546c141c1ee9648d199fb5476c6e768d)
(k 7 10 0x2748ca46a107d1de5a1424e9de32ab0a33e8da254a2946a12a84352eb112ead2543d8898d902a13fc14a4952918a11569908d55aa65a1273313a4c9171dd1aab46c25aa946843ccd4b4b53246d270b74b15949ccd3ad58c8a32328890a46546a1292509294fc83c9d1b3fab60aed)))
(br 122
(k 7 11 0x23490cdd2d07d5fcd4c90a1a572d0ee7489599c7746d2d56234156897e81a6a25d46cb58e5649cd1cc928e9c9f4a128e3f935508fd64ba66f1d0e22fcb52866e31d2764c44a289f3a545274e2112ab2744fa644e96a0d689559d2b109955b25fa28c4f96259a65372742736f51833dbd274caad1b23)
(br 87
(k 7 10 0xfe7e8749a4818c8a5c65aa9511d444ed3d97d4d440d943a8f640d65aa9d1da4093aa11fa5487b5087e9da7b4c8a90f60fa7b9b83bdbe46fd4eb24368a93e89526628a9f938fe99099a7cfa4aaa5da1f4952742247da287799aa4414993e9fdd20c94e9dc298d7170ee41905988c9414fa74ccc0fb674fc9dfaab)
(br 62
(br 118
(k 7 10 0x234468a134d645081fcb6ab96a64234ab969454b622a909d5089f2849d2a57e1279ba5b3511a54d2d561fc8d156a982d24988ab275fac9236938ad275511332d2c92d15a27d3256450d94f73746c11b3ba4b5696126d54b46accc4fc6e6b19)
(br 126
(k 7 13 0x4ccb4bf2d43b9268d0691748d55831e468d0d2b59d8a918e690b6999685be32749329d2acc746d271d17e2473b4684ecec9da4e32524a4a6a935ab542add23a6a21a4892a442d1c2ad5335a485598f5149c141dd3a8d89927d8e1dd05a48990c7b28c7a8a7e5a23a9d46c27b1d26c9)
(k 7 11 0x13e49ad455a6449a349188d126b59ab546a8813556a52d2755c44558d55a95a2a29315b2d46923445530513a24d8e1524652d3f98f1d12d46667115581dc9f5593b1111b4dcfe4dd1963c754213b11475921fca32acad18e2acaa27c932ac49b1cfea109f55aa60ae9)))
(k 7 11 0x9f2748d24cc91aa2cd1a7e8b1355d3234442fd3e2a4ee4b53b4444b51aed099769956615a4a9530512ac97488d2d45260a76cc4918ed9d8cab3132254ad82ba68a23a22319325db310fd64ba53a1daad2740f72d76a344b4a5cec937ead4464894f966bf24e7e91a4a911548a949c15aa87))))))))
(br 85
(br 115
(br 81
(br 119
(k 6 12 0x1471123ea5c3e87d3187d1114d44891b297a889988fabf3980fb074489ebf3d84493c11af592a5cd74b2522865e45476c760f1b)
(k 7 11 0x489aead122a112235ce6891ae455427d083c849abd61e1f43e94b350e64d62ab14187aa743ea857e7f0d74b8c718e8918e993987325e12143351eb67092b5c2849ebfa5c5cf62fc8307d5f9cc6ba5d2249492bd45261e22549a8c1441e5a4bc60cd61f011aa829259ac244494280ce6da8d0fa8283e95b010a18dc166a8487d4158f190fa142791da39a243396a7d6b8a8943051334a88aa0b333ebb57ea9))
(br 96
(br 122
(k 6 8 0x3bd273149c92177a9452cd45654918f393f8892658b1d27231497a5844875508a162ce58e0e67f27239b16662575d05d44d364f11)
(k 7 10 0x1da3b5353fc6d0f14b62952af0fa48686628c518b4b578a296a7d31435d0e4e27ad54a494bb44887d468ed2c652cb67d44cd61e14a6b0d520d2252d0c6aa52244790ea899a9f4c563c046393587a6643d4b14b793583fa34971528ca9452d12af11b49e3214e35d2e5291a188d2bc3ca52b527ca58a92366620e4e730a9878af1ce4e25cafa5a26624649114b44abd4305))
(br 106
(k 7 11 0x58c144152240444923055a84bcbe77ad440522bf3fc9c4e9622a494c9cef5ac6c2a5622528d244488fe4841e48939cd52946c056b0f0b5809272c4a982abc425299388da548da86320fa93244a1a4e7f15b1910d29891a1a6e022c648cbddec7)
(br 86
(k 7 10 0xc29391ab509b2d8414ba675993a4156b0f20a7793a21282a456a7f101a1a1a3bdae0fb01629110b2544d3055aa5c2044c9f4a50812466a24653431324894b2f13652c460224ea5a6c7791a234913f8a54bcbc86c6e0ac7)
(k 7 11 0xbf0a92d60a76c6c3b53a549050e617553355ac3c8ea0a76abc50844c14c33149d26a54ad6361d43156b4b4b84e5eac526c3153a50ccc224449426b629374b57c441631b18b0f2be0e09ba5abc2ce232725a152b32c65f0f07d3f98a4652718b2d88b1e02314b122248c9cac8a53163b0f18a972bdea99)))))
(br 119
(br 99
(br 130
(k 6 8 0x4bd5a972344a9d2254916aa4c51929978a49934b838a5c1d2f74cb45295a4c4e94a52b1112d83a5e2b52d235821f4916a83ec5546a1)
(k 7 12 0x4a5110a1569824851d749112220c251a942b5429115a469cecb218387d19246ba483cec98c45fb230fd41e7623b070a31473f8ebf52613949e468ec1d42262fd88c64a5a4e444629d2a1b063a6471d39846c5b4cc762a0c54c9aa6484ba64c974c8c4a91a1a4c94487d0fa89315331d445fa0d294a8deb2d))
(br 81
(k 7 12 0x27f191af050c5132e918a749a5fa4741125b62bb5054b91d4d462bb45ac15ae14b1518aed02fa366a828c5768a548d0534d2e0f2d079204896194a4e49d13a4c96cfa27c909a4b18392e6bc44222bf1da911db1b839aea114a4c962468de445094a488a5239dbc8e26446b146e112629a44a65a992349e11a58cd458c460e2d4c52c52ef5)
(br 75
(k 7 12 0x11b2226281f4b639bf43e89539c441dcc51f5fa254134e69d2ca7d88d2c968950ea7d88c6d927b192139b4a434b7a88dcb47ad2c489272231b0f74b3eb24b17ea642926982a223a4d75892d62ab426a76bf6760b7353b5059689f4be2252deac1)
(k 7 9 0xa10b71105b83cb483a865096325e8396daa60c1452e221ab11968d525264cb46ac460a305ea1217ac8c96c146ac460e732527f9079d8ed16a48891305db07968c11aab549cd78891141c768ed83cb4ff1b))))
(br 127
(br 141
(k 7 13 0x18f0502266a8d26ab108d2a6c61329d2a4c1b78b3afc761e0b174b1c74aa60a7713264877252c715d948fd9ac3d1a35c9731c8797e7758cec27274aa4ce293053f90563a84338b55392e63825ebf1d18e4bbf59218e4b92a44b0c7eac60b11)
(br 135
(br 116
(k 6 10 0x24a25e1a495fac921a25c5792e308af54d664ab10ad1528d3f693050aea367613a3ea6cc557ca4918e626ca4d0ca950852d062549939b1c4d9fa549dd5e4dc1ccee4cd8e4bd0deb1d)
(k 7 10 0x1da3d8692bc234ee73a1d244d91af50a1988618d315a488d2846992ab4226927a93b08d9a92576d24f5025cc744d8e931da1b0458882aa55e08d3bbb43db241cc8982cc4a58af31c2749731cef4b0c7578ada64ee73a1c7692fd))
(br 99
(k 7 11 0xad11ac123ae918a46c1c58a3a4c4d21331d64bf44684d91a77162a15692130ca4c7582234c519c9fa9743748a4a342947346ce60e1a48d0a8a651a58cec398b19cabdfb2309b8893514288a6c8d60846d44266a5a851b35748a5cc5fb05)
(br 87
(k 7 11 0x52d392a49d0c9416661b6969b10d1f5523253a5aa5c434c39b84dc75929920a26613244aa696776189ba84b54163ac1296474fa6285311d549de6e4d5511363bcce0ae90b13b91791898cfd338283b9ec274952249929c74434eeb19bbf42ca0a58858a3aa93169707)
(k 7 11 0xa13d51115a6094223ac17a8a988d0c2a49b88939222a9509ec7aa223d563070c13a542162e941e92304b113658aa623051051054de3a918c992d0e929d87b07b3acdc1fa9a9eceb058893b05a9ee767ab0424e427aba49a98aa28da5a8e90f6c590c448881a4f7370c3888e97aa9e2e3044f551a1a64526a23d5493a99c1a56a7b3bbf69697)))))
(br 131
(br 99
(br 122
(k 6 9 0x1d32d1622248d9a9921632d11b3574d2c1ce5a276738781a5fb4932453a2b39159325fa6288d9aba6971d24e49c44b169711)
(br 126
(k 6 8 0x26a9791d296d5326762963d1928295b52e3a73969055453b499f474946224952644491d3552a23a7d3a5336f398255aa2329c9f533234164eaf)
(k 7 13 0x14a4ca0a24daa7d15a4b489528af4b522632224bd354463224c9182911969fc4c89588b144698a1931d1623263aaf9c82863264cd44d5235092664c744d55150c144990547456993350d264c65429107d9a98a23a6a9927d1aa9d8cabcc24d42b5224d4fb050911f66a62c762a2249125a829fc2a2993e888cb51d4a91156c6412aaf4b4938e858cce22c511d9d92648cd596a34e6e9)))
(br 87
(br 147
(k 5 7 0x324b13b50526a888a125a8982844a7ddac10fd4fa2276a6413b19414fad5)
(br 165
(k 6 8 0x24464a74749927d0c97687d74a841f430c749d74851a7491265db191114151d748c13547b76aa4225626484e9ec5192ab11d29f8889ca244a92d32512e98e828d131d27c2d311449eddac5)
(k 7 11 0x5b1053b502448e94a88c9547f4c9191dac5ae9cc749322c6a28c8999a98b15112244525da892d8992249539aa4628d5768e9ae8d507ec5e5a82ac427cd59ad74e6192fd445199c8ed8a896ac4d51aafd09558c144d53e6abb55333)))
(br 81
(br 135
(k 6 9 0x993e9053b4a527d12a90a982a4613f1d9d9a42a63a3148c9f49176a843153539951135a9a76734563af5)
(br 141
(k 5 7 0x22b2d192a108d9aa569687d2a543052324ac9f96942ed)
(br 153
(k 5 9 0x12d1199d8589cca996bf44253539bd4152b174c44544fa2c5d250c14444a13d92d415194693eed)
(br 51
(k 6 8 0x14d484c91224681ea34fa5b15a62a4c6287d54c444741ec5dfa2fd1a23a9aa358af5074a35ea414ed8a83ebb552a1)
(k 7 13 0x1f4474692362e73095888a1769ec1e87d5487abf5063d47b1227ac74629a4a15f9bc3d5fa192889da8962891548a12468ea6af546874c5d234143e8d21f439b163a9311a549051531576a842763262953110e97e98a4d51af5b782d512468fa932848ea6af523212634b5cf57e83b51d3e8f58a24450a22349f55224c769d32d284f546c5c6491a325532b1b97c9f)))))
(br 63
(k 7 11 0x25aed13e3b6323b65b1125a50a23050b3166e95292220b2726a266a2414ed4d6931523a82a6a7693b4b54aa92d89acb42cdd21dddb3b1d24cbd4e70f1aa9aa0a25b1714a609630507d54c45d22fcc113ea9294465669176893c45eb330772ce929687728450c3d2d74874cb42ccde245539a96349829313144892d54acddb1b)
(br 57
(k 7 9 0x4ed2d3f4998932466a091a4bf474a02a996c14166913065aed1aa7ea5a32448a64c17a864a335313f2d768b54b60a13a5aa7e232711a5a8993a55206abf56a3a552779d87711a5993e35458a64eea913e59a465a24248a64e908d324f64c89174c75eb0f)
(k 7 11 0x7727d15052a36929d9ea9d11a319358a8d593a440c146932649f446a94ee11a771aa768778ea249f9d88d0f69126a829da6a94a8927e5aa911a23a9aa467d1d2a55491d0c12a692ed508b50c65993599945454b69103bc1666514b6a996874a349aa932722b1d7a828ea97ed24455232d08da48509f5522cc80cb4a148c1448bb63667))))))
(br 126
(k 7 13 0x8d3b53a11b055ac3c1a56a2d60a76a5c1aa8ed2d464bcec6a891828d50d24c8a92ec7452cd305ac91d1224bc14de22459aa4469aa912666a2249925c91122a976cb42971d4b8ed47444922bf51a4c355124a826636735489aa1273213391123eaa5464dca3a7d2707584cfd2f112128e8a9768465021ed13111094092228d13053556aaf)
(k 7 11 0x569354654643c4885b58a1e9708d58a8caf74c14578c50fab54b91b0918d87787aa41de1e8d87d1b622972bd320b14d65e34cb49318aaf18a2a4c58d84cb167f115184891ab509923632a324e8cabdab01))))))
(br 77
(br 115
(br 141
(k 7 11 0x214a35f96256bbc88876ab4a93b91126a465da88ab58a27d7e4845184cc34f2275431129298a53154ad622521e4a1888a18aab58ef714a5490d568a9c3d4609ea1a7f42aa450a8d7e14e43ce686a8d6213e86ab58f05)
(br 81
(br 99
(k 6 11 0x3dd1a579cc0ad2ba34a57b8a57aa033910556a5c2b8e64ba442b4a19a92d4654a3dd32648c99287bcb50546434a85ab15)
(k 7 12 0x59cb4f541411b45808c97a831a9c5f9927b88846bd64a213250ad84c44508bf2bdea2b55328b1780ce50251446962476720ba589e4a188bd53a0b32fcf29dc045086d5895f056ad2c86a0a23a2766af592c3c26b39142285ab7b3182fe72d51392a57e4d4ed356767b1aa918b8af21c5084a4f7394695d66f7))
(br 106
(k 6 10 0xb317e7f119809150f74b109589521fd4248c9e0aaf0f2509522849d2a6862457ef707ba84369013c8792864e2845b8aab4a61e4435215093956bde86c7)
(k 7 12 0x94accf71029490d7babc2cdeec715e2bd4e14a53638a292728ac97a9eeaf2020f2b37bb1d321ea828284fa494846d27696af0c52329d2722768a485399b89da5a855e54bdcf7112864352e103014155e435054961e454435632b0a98693a48d0c08d94bb4a2c461a245020fea2c44ed4e9edee0f3010f3050f7958a507940cd480c4505b594c14e72309222049925c4ca227980d0d8ead))))
(br 123
(br 80
(br 136
(k 7 13 0x1392a4ad3a49915a608ad639a44298231dd29f15ab10635f87d0feed608348c73715b2363b5406134ab58e5f85fc3456b1d3e13aad25ae95893b2436b4b45793a908b663c8daa530ad96863ab48515a76b04e94f8ad2756226aa28c72a4c1b6cdd2d6ac6c589aa2c5d2a302c68a7aa74908573068aad0a998a72a2c3490bb66e15aae9db1b2763217e6284b9b5630d0c52c66e813565a7b)
(k 7 11 0x48d5ac71ea8db043a65a12ead24ae97f84eab44953ae908ace53aa391ac496851a7451b1e322b4e90ad58a8c58840ce4b151a742b4a39ca4a0c2ad74b1e4616226642ad304e946dff352428c90d608c12b45313551e1e8c9ec4ea8e4a2ccc18dbb42730d162569832126290bb66e1d29ca4317968518c7244a3a4c54216d631c432be864548551c8646d5))
(br 140
(k 7 11 0xe996852b1d1b4988157cd425c8d5681eca346accaf9282b5668d0b356cb63612263a34639672d12eaf74ca44995e2bc9d9289d7ea36ed15a51857a0461a74c713e6194d1b278a325dd228c4eabc57a5c54afcf711)
(br 95
(k 7 11 0xed28cd518293162f51aa2a582518a326ea93dc44589da6a81fcd2a92c4d528c4c5fa2cc54c366e7b889e45191b27294a8c6296749428d53052627294a8dea8d062aa62207e8fea93dc442669f88c6d0a4d5293b4314a93dc45460699891552a8dab2d)
(br 135
(k 7 9 0x2bc9dbf4918ed9dd0ce92520d2c1768fd3a5629715a4c8977498e46dda162e994cb446cfd4c91b3f562292ad305da79182929fa31dd23a44bd648d9fa60cd5fe16660d25da2931b058c969296ba6528d)
(k 7 12 0x40a8c3f546568f574ac4286ad28d6279074962569de92252909d2c11222527763ab47e9d2b19d83a5fab17a87eb0474ac4a63a4972564a5d28524294a8a252b39cbd5468d0992944a4eead638c73544895b1a5d273129639aa85519113b476834952a352b0c254348f26d889174a4a19b49ca22a5236c52230d5191b4a494c355a45d230db2974ac52f2d)))))
(br 119
(k 7 12 0x274c18c8d52c4c182882cc4a15f9fc3a50558a4e13b1141464bfc324369fa81192ff9c854b04ad39d2cf69709da9d7e4b4b110a88942bf1423f562c94bc6c235534b98621c469629791917444a18c88d0a158a04304b12150e53942d58295125c96a23311aa444ed4ba857ea314a518445472314244446c7ca151c15821fb2308d3563e20469235d211a6aa2aa350c155ac7)
(br 141
(k 6 10 0x4b8ed2c4f2485294688e9e46094e4b9294758e8da49213b42658f1d50c3c3a488bf4854b98ec92923f89fa1e735393d4a45690b490eb11292a14b8a511a3250ab32b4a4a858f05)
(br 135
(k 7 11 0x142992c4829a62b4921a524a982cc48aa6a416621375091b498eb0476932264c1214f5468af648ad265432508d76a0a0a942d0c7b6482ccee57d0e3a1e48d0f6428a957c1662fd11a4a55a414c95789758864942570ad2858e4b9a460a34a61cc256f558a5c2534b143473b94e4babcf60b2abe0b3104ba3439d25932528e2c43eb255e31d4231c977ac7686e9)
(br 99
(k 6 11 0xa50c1a18fd0d53a4fd39d0d664a498a72a4a534356a3456982749aa23b394554ba1a847e8429dc9d90a73a1820672fd57a96c91821d450a35d27e93f1aa41ccca705)
(br 87
(k 6 9 0x1826a858c444cb0418c3d95e66a5b566ea12923051225ca1549d215274a5c4bcacf6306961822a5aa74a86670500ee7da2a427b8885392e7b2bf3313a1ee3b4b749231ec9bccdfac9)
(k 7 10 0xc32c45318215d527b06a8ae7b599865887760d0c444f2304a950c142c55a608c12c6463a4c1182a1036a84f7118287e9ed92162e92b44851ac118256962fd085748b15688d608b1304ad215fb431925f8c12b52220aad3a4da2a4b11116096305272c97e9ee9697))))))))
(br 97
(br 141
(br 115
(k 5 7 0x569522c52e11286a5d4e1fcbf1436bc3d4705162548770eead2a5264ed46f7)
(br 130
(k 6 8 0x126a916c29526c726a948a9214e9a4a229708d294a727d2211b4b12b150bf8888da4a15464b54911a428eaa721aa511286ac52ed7)
(k 7 10 0xc59dc44ed22276bf432894ac47eaa4eef7129809da3b5114b859a344bcb4ed445ef1923a7f86ba8c42a9dda1ee3b4f754cb476c7c4f9ae3b4c7292f7598ff3b54e854688e8a376aa47fac44aa942d90aa74bc3c1ed1a6a8a38891d445fa2341ed1b49146549672d14a315460797ed2d194e8fd28c599ed53117b842a3e88a5dfebf)))
(br 61
(br 123
(k 7 10 0x31440bf5063bac47eaa44ecaf24a7ed25da356530f1253f5da0a946c9496ba6520afa5a749788c6425a7ec45623fd115484291b29152ed1374a93754c443f50ad551afc11956a066a11992ab4c1768a32a42a55a60d2e5228c90a4b4713b3309d2a5673721a4e5334ed6c5995a6295224ab34ed2e22e7)
(br 135
(k 6 10 0x3b4ac9530510d206027a89d10d73ab5db2f2527a8e7829da3d4af7fb047a8af3d5ff251da7fb54276a36a876a153a0a7a5d25fefd)
(k 7 11 0xef51afc7ec640b1749530d4b84951c14518a33545995eff8286aa8d7e28c27499578bf252ef51bd451851d0c2ce6554c46530573ccc498d582881354d75f905153113b51712a4ca4a3b512ef1398088d7a823652f577a049d73889106912a462862bd53a1748932b9d5e11cfd1ce81274748b17e854a72fd5fbfd2f4b)))
(br 149
(k 7 10 0x126c721e9710f73abc20ae75790f3bc414a56090556b9d8e6b074c34d582a1e18288b9cef638831fc8797e7399e676b12e3d5151154fe0a73bbd8e09980b9cf587cbc828f52fc52d3f6a91124c52cd68563c15dea3)
(br 53
(br 165
(k 7 11 0x1ce6714a234813fc46b555a0ff469cead6090f3fcd554bdc43d026a9fe4d4a9828404f5a1a05ceaf1aa7e8304e994a22f78c88d0a57799e0a15ec12b5cec706ba1e811de87b54c7468d512d4291ac78288d1eaef038d0e022728d7a846ce50977a0494a6a4d48d7aa0a4a50577b1dcea3)
(k 6 8 0xad304a928c639ef192226a8ad2958e31d470515e7b98e1de46ce442bdd46e7027d46d57b8c78c846a8c56846bd546c7738c728c28dea76cbcfd0a37e8a37bb561f3b))
(br 157
(k 6 8 0x2bd0f13e7797ef71dec704bac4af7b94c7392e5798e204d53d46abf47ebb61f2f0814ba1e1ab1943dfa0ca971d24a52e3a52d9ca34bf7b853a35192a5cea3)
(br 81
(k 6 8 0x24a8d2a4bf14e3d62e45d7e8292517e8122284a75ce4a4e710a46c158eef0ed1de4fa36520fb013f5023f53a21e8d2fdaad7)
(k 7 11 0x415827ea5c6095e4bca43f52eff1ee7f95a49cef4662225dfa9d046c154ec71623bc56bdd32304e9468ad0f756b04748fd58a5caf408f51eead07917e65465ef111ea2325fbde22fd4e85fbddaa24ca70b17e9d288a5c3a60aaf7f8d53f5194143deda7f94e74a3459b9d8e67)))))))
(br 89
(br 141
(br 127
(k 7 9 0x8890a730755491a0eb49488ad28446a141f43ea860ea9444fe1fa8563c144e87b488e611a588f6775484a552632c46b94f530c92c5ee539356b9ed0a0ed4295239a9c142613f9353f50a16d52d731e770f)
(br 107
(k 7 12 0x4a476a532d146404ed2dcec8e91d4a40e75396bb480842aa4215527f28ddb3b46c3c5493a528a988afc8e92d4ec94a77016a83dcde22b51374b5ee2a64fc6488bdddaa114e5291a43ca125a50a35464447ed250a24f292531f0ba4694b492852305)
(k 7 12 0xc929542e90a98089f24ca12a454a949a9122862a80a46930509113554a363264899284a5132469422354aa92b21cd32649429196bb443d1a6488d11a3d90a3eb24448fa4c90a5a97e46a965a2a4994a427c7b48b24a176849d4b5a9429f1526484ed2ca95a876aa5427b1921d27f50a9622f7)))
(br 61
(br 123
(k 7 13 0x274c91375097e64a32495ce0991ce0e325fb37092d261e056d2d430749632495ce9d9abb450876a6b253f492ba61e3f592ff192234b539d5a2d446c64f51da52d1ae79284b6328d325d32923228b5f648691f543233475f9457385492475152a1142ad9b886cb44ec645493ae7ad862abca91cc2ee509f6321da510c5a2c95ce2bc7d5aa769711)
(br 135
(k 7 13 0x3f442a5a6b95e54c14839faed4a4929d2a185193242a132f549fb0d0f5929d23b5fa26305474ed15d1d3458e91976cee0e7311d4d5ea35dfa47457854ab677193f5da9d2027e8fd2a60a1468d4a45691b3514351d1a54c15ce39cfd13250abc8ca742775983a52a976b546b895953493d64a4ecaf15e9daa5aa1427f1ae244fe39a34928af8eaa5d22932515f314edfaff)
(br 87
(k 7 11 0x1111530513250bb44156a649cc2a5da5a828696ed8ca744e91d4b5190accce32ed5096a284a982b54508d52226abf56a2d46aa860ad7139354fe4fd33549113556a153113a4fd18a7e953376483260e749fa912843793350aa60aff10d13329356027a8a2aa60a464c5232a911162bd44a4d554c1666152991524c854c14cb37132414cb291da9d05ac266a54b5696e7)
(k 7 11 0x51c3a4d544543370918287f949465daa1143119b8d55fc1c50a768884b60a4eca3d162276d2ce64653a13b88bf4ed09235543052027e88d194a13560a2fc8ca85db4b6b935464a928a948a16ac144e51af51224c9524e5251351a089548a932c166e1c476aa48d1ea65949353d53a11b016ad2dcea3))))
(br 149
(k 7 13 0x1fcc70fef7094b9dee0b594a46f709aa528792b9d5a21a4eb9cc7889d2414938932a60ae76a99c2a5ce21cf510543c558e10e18f014c935464a96ab9e1f2f1ee0ed569528d3f95e414af7f85b3b476bdc73abc8e95a879fd3a0b69d2a45293a5a9424c905939052148754abdaa1451a4e246a0c14b234151a62a4c4465a829fd8f070469ea76a746291ac78388cca4294ae31cd216d1a58c8deea3)
(br 157
(br 81
(k 7 12 0xd516afd21e1ea122c5464d345398464e637d2c37c3d3a2327ea0d8f072024063254b9c6a88d7e8232d587c04a5a72f57391514a4c91a234de9d11952992469da1db4599846cd4c9474ed879cc4c94a0e6e95451ac78396c43e1a6a83b49987b55fa23476a3b0f0fd649395451ac78390113231d23191aa1ccd58793963a35ce6b)
(br 131
(k 7 12 0x6ac646aa32738265ce6496a730a976a740e2ad274a12d63254b5696af091768e912d34a3a46bb48e9da3b55a464aca4476a3aa94cd14e6464ed26a8e9197696d3a1598ca74294a12655e454ed549ac4c53a3b499234a55496dab0f091214ee244e6464fd4194b498711fc8eb146a9322b51a64bf474c644b5194c94a64a3b5114264c54b62948d4647ea334b43cd6c7)
(k 6 10 0x1ceaf31c29ce735937132e73988d39d8f4303556afd39d5e042952af86876abdaa6b1da7ea2a234fd429525b8798f2f)))
(br 165
(br 53
(k 7 12 0xf78892782dac325da3a50782d4c748990d246a45ee2a4a510f3ca64912d4969ea8d83c8c27292a3546234c549d32e71ce87856932e7578c915a4b5d28d15a4c8a946995ee23e8d0919a91ae751ca4528e946a2225a690fd236622365b051263a6a71d838c52b49a89cbd51aa373b1c8795e23e87a34fd5182366a93c0493c15ce1cf0f31c1c5265a8b50ed41c654a49d195093254abe0ed5)
(br 131
(k 7 12 0x4895f05444ed09182a2239d11416d6414ed39ea6294529daad0a352a24768e752a4451a343b4878eb6591a668a730a5236468e873d142953f198891126f191428c91b3176a7424e0a4b48c98b11414d2294932663a0e9b2c750546b1c13154b9e1e284932958e13e48d4a1c4a59aa0c59e3254a4d5ed5)
(k 6 11 0x235262448d39bdc4f9264c83f66a76a521f622f74e91139d8e2bc9324e54b9daa6720a4a446b56464050518c892441cc49888896aaa443daa0def592a35cea3)))
(k 7 11 0x1051fa7ba3231d2782a0c938c92345088546bfdef231d2475237e9aa10aed0639634992858ab457b54589aa8598bfe86132af978ed11a548d53b5fad751c3c2455a429aa1274c86542c3480b555e7b88d11aa512782b558e21e968c7a8a147bce546e7))))))
(br 141
(br 115
(k 7 11 0xf244b0463911454528aea4cd452c65825a83b2628693b3ea7d7ef72522c6924252929749388ad1f66a0fabf8c94314a48884a93536b8848f6b53ecd4a98791918e7d2329150c143ea4a1f5422d63a2fcb5294b12532504e5153ea04b19a87d88a8612ef)
(br 107
(k 7 12 0x474ed22258c149da0a4153511d4a53554b0476b161e8d21e8ea0a3f5198890f415624051d0a996bb44fc458a9726a529524d4a54b9291493992f058f94b13e3faa434a5e760b627e6e73276a90654fa5e22b520a3f47ec163e0fd829aa7b0f68d2965a2326ac06765ac25485629ec62a5a18a7b80cee22bf23a1826296277bde22234b1829daa1)
(k 7 10 0x64a4d2d2033b0c948a84304b174848d0c5f9f4e9a488d1f5430514211a50c658a64bb42161e8c8b517e5a2a4a54c47d5f92d46450b04c97685a9925f0629527b3eafe22f70c1446324456a20e7bcb47bc457e1aa8ead47bafc76a4542ef)))
(br 61
(br 123
(k 7 12 0x1a4af41ac45fb55190b53255e1d30f3242fe8719a48d72fe5a2fdea24a54ad4c91ea324e246952bf9dca45095e1436ac85299d8af2523eafe5a4a632ed13186a5225e8a2fc12e9f90cee6e35cbf0e631441ac61a2d4bf6ad6c1a56a5f8c97e89f4345f9cd8a54cee5a4a49a92e3797f454dc4ed6e33111174ed8230457d1c609ab3b3590d284469aa910a9888a98b9429d9f57ee7)
(br 119
(k 6 9 0x50963050f5949aabf0a16a8d53d582e708117e2fd42d582cfc3b4d5444f50e640844b9ca16ac15823546ab5d623b488a047387d315eb293557f4b)
(br 115
(k 7 12 0x20ad717e30415351354a1488a9284fabf828c107d94afdeb332869a8b5306ce28e9da866a9ad3f0f0d5608892049d5387d5f86b1f482b5c4a6022fdea3052982d0ce209c9ab016bad41aad780b042a2d7809297aafd1a1cc80afd534b)
(br 107
(k 7 11 0x2d44494241c142232d466024950d354356333b7e90d17e491026aa860b3f1da4d49aa3446ca4ed0b523632d5808c1182a126a949c432929206a250a360a16a628bf2d4e64ec74ed1021cc40c7d830520a4ed6a5fb55fb4b2020e66a93b1d7e84a5023f54b9ad4d2b82929285db0f)
(k 7 11 0x829db3343c589923d63a3d6222be0a76d2c475054456a254c53b59220a58a22b5a28c916b175388ea0a889db455f9cc10a56a9d5e2bd621112973557c04f55a8ed5fa04589118ca1e4456a15f1d3f47ebb5929d)))))
(br 149
(br 119
(k 7 9 0x444f515396a22222b57a9532229cafc3d6464260ab150a041aea158858a848ebd5115a87d2957e9d22e538fa4c488ac4c14394b6b843a2f331ae24d0f3f262a4c55421498aa845fcb5eed508ea84934463228507918ad2c44297c1a6ca3062a58a860ac7)
(br 123
(k 7 12 0x5492ee911a588fa52ce49cc64466a6304c52a5322a5195293925a7a8a9b295c696483d66a8ca049d14a42b1d1a214a9085469525f11a62a0c92b5d6323093214f54685715ab11ea8d9a893549258cca45f8a111b2360bb4236465f90a142bf8a8b528552d5)
(k 6 11 0x4fd0f142b17490f9aa3305152469ea5098a32460a343fac5d225e2b4ed43ea62b563350f5a58b12fd0a3d6728d408325db352347ab153a3242b4c19a9ea8d14246b158f07)))
(br 157
(br 53
(k 7 11 0x2344fd1b2d08135696b546486902749ab0f08109ed55a8d587bf44651a2356a2a676c6464bf44068a76a350223b538788d22b19296c914a469930f63c1c425021075a86560c04f53551a41d351ea80d0d191ea6aa0e9f878c163b9c2d474a36526a846b14b5968ed4a44f98ed5878215fa348c54fabca964876b04b5324609fc638ca48a35cef7)
(br 45
(br 123
(k 6 9 0x2fce72d4c90ad304ca4895d748d515191992e99ca3425d8211ae95896a2730d3a592fd272749234c89b98f23589920e72d28ac91933988864c35dac5)
(k 7 13 0x7d436726aa1f0117ea5a1e6391af52522361a2345ac6502297196a84e9ab191ab0f11a408a91533f52daab57eb5c888a93f4c523b1923462a0276d14e646464bf5153b53a2bc4056ad7232bf4088d3f43a4a996a323b5cf45999194d4314e71d18a9f878c513246992fd1024c89d64891d451ae94558f07))
(k 7 13 0xe7454dc4f9623b6327e98a464fd3168a2d4bf3149f2c53b4b02d6baf58e9db0f23262883325fac713a434c5102528d2bf2d49fac4d58090f1aac11aa204d534ad5fad70d7272a943e022c4c91825897e7f7a98ee718a19562222948656bac65a0fd41ac61e1a4629522a66a9f3557e0379a4b1329aaa95a8c52a46295269112314fd41ac59210d324e2b13049c9524fafdcef7)))
(br 165
(br 53
(br 106
(k 4 7 0x87a3301414fd20213560c050546b9c509faef)
(br 99
(k 6 9 0x126a132464d4d1102369250d4e6b050c99c85895146ba4c51193496246a865b170b182bbc88a522c4a59aa0a32535235ea2c5dee7)
(k 7 12 0x16b1713f2315e235eb5313e4c96247c9346b5c528ed48d1aef0fa488529f66a4e5252c4c14688d305dee7087cd5193f4ef4f8c1469353f450bbd62324712129ccd42c612ef73874c14fd0af0faa13d66b0712d3d5824d5055abbc9c8324c1469db079a8b1272c177b9ea681139809198287d245053d45a881568fb35235ce30482ac5df29)))
(br 119
(k 7 12 0x414ed1056098a76a342256a5f8e935d624b4f539c2860ab51eab12fea68108d102e79a9da39e2221cd758a741956239d7e3060a2c4bf7aca43491a58a522c6222c5ce2847d142c12c60ac707d5a97e24489122ad1f421c835691a3ea860ad5)
(k 7 12 0xa99a51d27c62a3445c7498b23a2891a3a9abd462abea67309f918b526af526aafa997e8113e2362e88a3a15327e62bf76a7413a831f6327e98a246e93d51ac70fa2247d5486a8d554c7c4495246cc54ee70e748c62a4ced46962212809d335464fd409353f5059b876a3afd4e905273019488cc048cc1487bf5aad7)))
(k 7 10 0x3bcf71fa839537ba0c639ee9711d3bd8e1033531def190496b84bbbd8f050c92349a90a81355ef23232466027a9de8487d2945291af53be7230431ea2851aa63ce5eee71295a98e2a71d4a4468b17e8b162c8ce61cf0d1cf2914ac74b8c931c63d0c58bf494b150a47c8ec3529355530f)))))))))))
(br 97
(br 119
(br 145
(br 81
(br 130
(k 6 10 0xf731c638f731c789aad742d24989fa3c5d250d2f11a34ba494cfdae50d5b26dee534e963cb452e2e6b82fa2c3990a7963c7c5284ddeea93e88552d5a4ac9b22c63a2a7908f8b9ae63aacdb11)
(k 7 13 0x1e2f509da584da757e5588518a8b09d37a6def1106b26e2e222d55f84cbd4c755bf4157118b9ae0629326b23d5678c5c559e2d77a85894a409acacca41f5324694d52bc5ce4444db9c52bc58e56478bd5ef01))
(br 99
(k 6 10 0x101415164db047b91ad51164ad1e73c443f49d2d91e23421cf305101414f28f4dab4264b610b05478e741516b120282a764050596882965314bc1e4731dd325652a5e49d265fb433a622ab)
(k 7 10 0xa928639d1f4b4ec829aa415827e8a927622ab0a97e8f11d337828609ab01143152d53a65b0515658852bb441d143a54a589b60b111fe26daa444ff5888f55bf64e8b09f20d5a2446a9faa9359119d8a94d8d53a429298c15aa889faa91114eac516f7)))
(br 149
(br 130
(br 69
(k 6 10 0x2428f9398f1118e1128f73b04242894788f638339e22251f277486735c7891ee712a47b1d82a512731dd2b10e919eae3a51110a49a22d5938c173aa46a9374393752c88aadae24c4454a609758ea3)
(k 7 13 0xe92226baec52b1c9b8938b89525a42d2dae47c85638ab31c55d2e22a308515252b9d82254891f49b91e1bcbf6a91135d4955917789a4788de5fa4c6a9e2174ad849373c5ae8551869214a92c49b9060d31155a543c8832541e4ae3fa3cd24250a49ab57625474a3e14b4d91ead0da3ca5622691626083956b9c5d94a931d23a45696311a7a158f7d152429823a58e2c4a93057675))
(br 132
(k 6 11 0x29cab2c45f9e29c842afc4693a4f50a24a8d7abc65224a78a4e3aa32b4588859a8295e2938eba45d98e2b54613f18b4b4ea8d7f11)
(k 7 10 0x4e453d2c4866ea5aec9cb1c22a9d13ab111545a958ee703a4fe35e42bb31e224457e182f578bfc5495a156e760a221ce8f0a573b04d51ce5f88f55c451623f4b0f58baac8898abf05291af58bbc54611e8d1ea88a2e4464eab1523d55714b7ac5d32f15d8ad14388aac4c92d3d54af113208f45c4425516c152836a656211f1147d1556b9d8f01)))
(br 157
(k 7 12 0xa09fc13281a0aee2e23a88d14939769d0ed54b54538ed56b1c4464eab8cbf42b4d58c8a9354c1788ad3051150d2f55890aace61ce88a6478911558a573b0455b5516304992b43b92a6088d569214c86915a4ac464eab12f48532f15dc0449d7e7e91924e63b9d5a294ab24ebf08d8e91d52bc5d3090a97889d2a622f7)
(br 130
(k 7 13 0x4295a448fa8fa8c4a96239cf71feacb1d5a3dd5231c47512f12fc4a8fa5f9244a912564ed24eb65f519ec968ff7e8ff748a96a8f1355ee2942428cab34b49cf241ab58e4c4e92143551b1f51a6c3fc8f8856a87f9ddd3370fd3548fba5fe5b0e97fafce754847d1973b0441ba54a11f7fba5628b0b11fea97e82e9fe49d26a92c5d24c52d28a7fc7d8226c425592ea3c4b51e49cff49a0c63a355abb)
(k 6 10 0x1aa11e24d3b1d23eed14654b5632fd028ce949a363a28c52ba5e214ae9136a35f83d916a30f6ad73c241ab15a58d59091d09b91b658eaa445a95d21d258a2d7eff)))))
(br 115
(br 141
(br 130
(k 7 12 0xa712ed715a0ad4d9fd524709527aa52b4a7ac8ada4856d25525d04daa4fe35c8ea9d2e2fc49d4a8f08552b5d16891469a89a8a329e867307d3b4e6a9a28a914a8d2b61231c751528b93c7c4794e1db115191526c38b5ca1a6e8f5283e9da45a8d520e2a51ae8d608a2c9c5385b12536a956c649b95a28c93ac51228c519c4ad8c85053d4d9c4a2845a6d473721e5055951a9d530d)
(k 7 10 0x9587928d2b538a92943b4f2a709b929354a438bb632a36b93714abf1354654654b5e1211ea52a45289953c8414e8552afc4dd3626e38aa5ae5f88d2654ea386bc4878b1928549de1a4c51108d6386f2354a22aa3589530d9b88522211b3786a8d7ef7))
(br 149
(br 130
(k 6 9 0x4658eab2bc31d0d42ac49fa4e638c747a941f6522555686aa42a55e1374b4552763894abc214794db1c97a1aa987ab4578af23c47b1d5a1e30f232af538a524e47ab493a246391e8d55952c1)
(br 128
(k 7 10 0x60a9c90a3c4450248652788c12b6c6a5abc478af5698288c9c24e950fe36916a58887f46488a6d274c847a95822728adec26e73630309e5374b49d5ac7086a47414a42a67a3c4a986cbc96c45322a42650e4aabc24499598794db1d5a14a235568315678a9d830f)
(k 6 10 0x31e5e991295654e48c5d4a64a1f4a515652a0ca760c3c435154944c87f52b061e43cc70b14b95e878529c44a94a9b63d0c1753a5289d58cd4296495791687b1622f5)))
(br 145
(br 77
(k 7 12 0x7ba64b11572028f4592e2049d7b87ba958f1109d7b8564a1d2cf301059a625faba86f763ab418f4b80878c24294b1478456a64f56d8b9b50245de263c067206d2b6b287856a3e9663c048ca2af73c64a1458cbdc37a82434378f29db6bd48691e435160f35963c0622a3)
(k 7 12 0x23e152c12b4a5ab6a36b87b8c780a647bab5665b1015995a60886ab48ca655e404f110f7aa1a809e3432121cc92a72a1ca4f18090f86a34789ef19519ac7aa1a18eb38088f272bf518b10c5465669908d5fa8e4a23f01609011ef19086a8d7e59aa42c49d7a87a9eeb34c8b147b16228b))
(br 157
(k 7 11 0x28c51bc456d375f94e2c4a58f95b0910260946040ab54eaf1624e49cd650226c6b52856a048d9aa8e2e2b4c193c04518997a88129445a66022b5da08b294a378b5d82182f50a35698301a1c3c5698a8684962ea32022872d2361aad4d852c5d7ef7)
(k 7 11 0x2cc608a392b5c22ed751c2407b4ecd4c58882bc9d2ae8662c462e2231f0a528d1628d56d70d755d0e1ef5182888731455391ea313723e228b0b39789588b1e3f0512541427427532c52a51618a991ea8ca74a93dc4566116518a93dc457ef7)))))
(br 123
(br 95
(br 141
(k 7 13 0xa51fe11aa94a64a4a42a64aff3f5d285074a4a8510aa97f8a9949aa2a60a1ff313a5634922a80849686a33a62e4065221a26e02a56acec4152931546405354a5055494326c4161a853554a11a4aaa4869fa4592329566851363f52ee958cb4435464c5194a8869fa975890f15b4da32a3528bdc04254859987b1a58b2d0c58c86918b2d9b9f4808a32166f0d14d1c4d258a02fd5482a50b3707351c653b11)
(br 157
(k 7 8 0x286a508b9ba1aa9137435527b21a5290d07d45a1b1154ba4ab91543434c5c6ba1b543b64a4a5373562a87880a1a8d2943a50a404f134b562e2949d12b4325a555374ecd49ba1aa921a76896cdd0d34b1622a3)
(br 145
(k 6 8 0x405aaa52a43550aa31523fc8ca75fa0a988ac5d26a88aa4c62953112144e902f551a2c3d47aa329d7e92910a7abfdd26a83790234c44253172ba142353a3a51540bd5469b)
(k 7 12 0x2744eac486aa45894a54ba487a1ad5129879298695b8ba0aa313e49919315061ea9510a4aaa4f635485094a1a6942892bfd0d3daa4254ae2f8f24667254a8d3628c9508cce5469d12a4eac43b49d289591fe0f74d4366e4ecc4ba4c5623fd0d34aa51711))))
(br 107
(br 141
(br 136
(k 5 7 0xb3069215528b13645895464f3050fa2032d4de764dd438784ca940d2717eaa51697)
(k 7 10 0x24b0f0b326e622a64af1414589014689aa363210146aa5e22b60a454f111a58a6b0f4150b490972ae7780846871215528b87840536a5071458ed4daa426d4a26c8b54a14528d53b50d405527778cec769231165494942c3d1a26440532769aaa921a28e02a57884c87e9ddaaa910d3bac4429326aa952e2b4894060b2d))
(br 145
(k 7 10 0x1d26aa0cb12cc3560aad1664151956846ab5821e29143d5210a235e305519ac314a98a897888c51e26b51cec4e8215063bd2c42887a95822a5aa97a18b10f24693aad0f187aa4a611a870d52da5d469b0ad152d58a846ab60a15b4515256ca4d58891544446c1546bb)
(k 6 9 0x1da88c642a492a14f5153114592d3fd29445370f22215311868529530d6a876aa50d788ad29445aa4ed1526081a516a54d5ab290a945c461f3b)))
(br 89
(br 141
(k 7 11 0xa99bc4456848ab633050a992a028c87ec9494c3d0a40494c650f416921d20b192a03234ca2c53c777e8fe4de1ea90b14a55a17d3249448ca55897c4d42b1e5a8d24a0997fa5276c950a01a64aff4150a8da48e92665af1)
(k 7 11 0x3f5da2b4a5116297593da76231925e4a4ed929fa1ea294aca76334b2327988c3c549492bd2f8c9fa294a988c147f9e22444887346ca474bc4469194e9e2638c73c6b65ba588c87abc48ca364a466229910146532464f546bf43d62a88ba5163a47e9d231e22791e24e94363a353723))
(br 77
(br 161
(br 75
(k 6 10 0x214948e9356472d1461a55224a8692d749b49d5886d52c44588e952946f50a5609fa436520c128d4af18b8549dc919a5aa3f4a30a54093b0f0a93d9466acb6233b)
(k 7 11 0x2a55a6acb445845c04db110495191b569ab490ed20a1a62ad5548c1202969eaa352bc46a87f6089935486a32e9459051114e91163c655a3a49d588204b12649f235da0c202a9788b13b485027b1d5a4e8ff31c56cde03110fd27562f5878b12b456c6456bfcf115ad5829e42155a3048b31c91aed3e21b3b091276ce5da4cf53791b0ad8db0458a2c4655ac70ad8daecee8d))
(k 7 10 0x25d46f1232414f151ccc949da888a5428ed4463215a7d223190892a65b0d829491da8bcec1bd5220b0d4054b2d78c6c8ca0a1ec18ead276327988831e1f119d8ad3547a94c8aa0aa30a92989751c46460c518a779dc041e243d530d9da5aed07da48acc365b051824590d549193c93b43c8b4bc463737))
(k 6 9 0x7fa0a2c4a588a2c1114ec655e7b1d26a93235488ba54a222e95889d2b423d0d2f5dc8c0e952bc4fe6292f868ad252c13561e43c22e1e714d52703da5d6256b16233b)))))
(br 127
(br 141
(br 143
(k 7 10 0x31d36ad2a43a89363a9c2a4a73a852962549dd168d1665d88f2cc9526a5885d549dcd7459bc1d343071749cd4a18e8d07739bf5621dd5297077538d759818a9ac86823a47eaa60a751622c4a9a0c952e11ad71fa4a89d23439bf52e234fd3bac47e8429122ed5cee6baa516bf)
(br 136
(k 6 9 0x952420db1d58caca192a58c045898ae91ae12b5d2a47925e570f12e45943287278084a94a6d1527d0de26d5615242a6e1ead95c147e899aa5d213b0f95a02bf)
(br 164
(br 59
(k 7 11 0x852a4c70a52c5369718e16254c9449686e9a0aac90846c953d2534374bc44a68650dd3051161d2a50e9468e962ac52e234fd0ababa8ee954afc484e912a9e9d2a90e93aa4ab14b8e91d2a90fd4b8fd3a5534155846ac446a941d48d7490aa95f846aa4909d2a578848cf491929a1c060ad7)
(k 7 9 0x9b2cc52936598ada7a59ba54ef118e40463ba54f0512e53afc25e0a11ac714a974d8878e982b1d663a46387574c1495c3d4e24a8d0799ec3c74bc495c15ae2c4b309e59916e90ce93cac0b6b14b936598a945b5d7e85))
(k 6 10 0x9b1d278acc4bafc8797e2fcbe4a8ad9aea1a349ebc49ec1494a6226e7a2a516bf7482cd1ae943cf1059a35521d284a5c506b68b58afe4a85))))
(br 145
(br 87
(k 4 5 0x959aa7ea0c908d53f60ab3)
(br 122
(k 6 8 0xfd3044da1e06758d5dfa8b1fa7480b6754dba54a43ce910a3c93274bf562970b1468c13a53647dfabb)
(br 143
(k 5 7 0x8dab9dc23d1abb02fa6c4594b4d9dd1ac70a914a1dd52d5212e9139389394abf69697)
(k 7 13 0xe90a96aa4a11ad726c544909d5af4b74a5c156e9469434db1c5da1e2ec9743cc79593f4ccc71af0f9284ba349f9769998f057490f2ec849fa26ebb1fa8b26e0ae9046ac4a9458bf4d9175dc96ae8515221a8d26d092a5aa4ac5698f019c8bb31dd217f0d7e893a2cc7a1835d768f24e63d0e92166c70bf3a5668b0a96baeeae93))))
(br 149
(br 135
(k 7 9 0x82abc579eac104c9ac952c55e0b14e8ba46a65eb250993592a2ccb2a7a6b54b5415e5491c5fa24254bf4b9535d3e8589fc2e8792a5aa95152ab05994e79a1895549ed3a085539e44eaac4ea0c1533735ed611cd7a18aca021a6ca7963a6d5b11)
(br 130
(k 7 9 0x1272ceaf14e548bb31c2a64e978f83aa9d5ec108931d4e23449aed5a5251f54841a449504a9d54ea957b54499272ec93a5c4db1e3e26eb324e45a0d5ee929631e664ce8614b339a9211065591e7f31c2969a1fc6da18ce294b147a2e4e286a6c9c459565fccd5311)
(k 7 12 0x2c6999216082797690c742ee670d74bd44b95e1367b1768f3f95508b1fcf28f93863ce43f98f27127314a94a85f22d6222dd33318e4ba4e62c86831114947d116b91123c679392121290b55110b1748a56aa23274bafc749aa2128eba55e30417657a645792ea58eba5eaf1)))
(br 95
(k 6 9 0x1ea276230f06735d3a5544ec44e90ee33bf5621053b9af1f2921de3ee90955889b9dcd713a672e87d3f50d34c45528b)
(br 130
(k 6 8 0x35422e864d89b449531124e2be3a2be2e2cc9b17ca7a86254a52a66e8b88ba426d8e2a51626d760d53a4f6c70fd3a4ee8b2ed1b1f)
(k 7 10 0x4346ba861e46bc845dc5dfa60bd42bc737a85dbd61a08b6b88ba1bd63a35d4388ba4305ea254628771ed52b118b218885dbd41dd53112bdd3370f66a8b11e62225445ac4b307915cc77aa6c57a22a7a1925444116797e982f56bc3c7a82ae9b6bb564249450e9a7ac5c2aea96b89b22e861434dd16a57ac75d2f1))))))
(br 122
(k 6 11 0x1231e24592f2f14a2c4999a9354743c6ca80c8d1a23455ac480a92996291d09b2c478c051b2392a8c265463c54ac10a340a6a274998ebf4518e69b84cbf47ea8c4d98a7ea5d5711)
(br 126
(k 6 10 0x4d88ea6a76aa5572d47c4c55711262a49353b54396884c163e4cd312929ac7c97c06231b13a549164b83790ea922c978c897156a9808559ab011da204ed6ac66ca3561b3b)
(k 7 11 0x2163692a8c28ca98f94942ab4d50ab4a87956855cad4a54c443b6362958228daa18b1b14e4a55252b04d52d91b10d3b4e33b23646e469914ac108ca8c3f88d4588b4ba9676d5348a1aac968a997a6e48d2da1c6c1528997852bb55daccee23010715287176886a953228c86a9582086a52a5aa48c469333521aa52629eb5452c1454a92868a992bb50af1)))))))
(br 93
(br 127
(br 145
(br 91
(br 107
(k 7 10 0x9fa0c4c92a0c6794dc7c588a94cc6d20d1a8505596b1d4a8954688d5888d2ac19c8590a0d32f509ca4b1d4a83e92a56d041e5321a52b1d558952b60a47433a54a6aaf0546a4c4d88e8c633a54a0a0a8eba4794987ace5253a4494e98ed5c92cfd06a1)
(br 77
(k 7 12 0x909fb1731c7ec94e91aa435014689564a143c92a931d2a10d5234c94150a254b13c5053255e23498a547eac5ea414b150cdc3490d4158220b3f4e4da20a74a844fe9a9c9d37ba2882a149320a9c9054351d74a4aa16391d20a934053914234a3a49ba44b8933c94946b56432b0da7ea660998e9fb4b1ab05142e92558e234c917c8a9fa5263b4b2c47899250ba43ea8a3f6628ec16af1f)
(br 65
(k 7 9 0x11715a435324aa1423ae94c898bf4e958bd411d2aaf272928691f5d2a115e0ad849a4520d2ad0d29911d63a42952e91d4e4f52bc4869a475d26955cac3d4854a87496280bd5321ea8b9384ca1434a4c4851d34a858e25434a3a58a855f07)
(k 7 10 0x324b54aa1c28459696596deb595a4c1faad469014c8fd214f52bd2a508459fa67142af0c94a84752ac906d3f52a8d43d5c368e9494d5a2a964551d3f4568d23eba49a89598c16ae978f9ac5085f1cc3a4b186dcdea45d278386954c34a5c2c62e0ecbe21c7e9a4d7578f8f52844b942690d22fa4e568f))))
(br 126
(br 143
(k 7 10 0x829925fac48e9372560a1aa58ad441e9617eaf0520e43a3552085255630574cc46a9622c57e354b15a8264fb1d6484dac4adafc59e3a9546ce464825c6746b244eb557e749314de0a41c4c539398b634a3d6309)
(br 122
(k 6 9 0x11f37a0a64a0b24a0a6259caccdd1e33ac45f8c94786b0d24ca3e43171365f899598b1274ce53c58acb3747c744e96a4c843a749506b90a651a649354842cc8f2a8d7414c56307)
(k 7 12 0x11a649d29b08b359313a507071574189732486a353608d1a62f25163314357e46c9888d86d5d6615258afc4e962c915b438d28d83a14235055981a64a86d5d7e2b2829d27d28225483989a4439d33b0e94e8e956d960e93106598c91214e92a58a0e0eaf)))
(br 77
(br 141
(k 5 8 0x18f4f242d706d4b97e6491a8522e7b98e93262a1)
(br 71
(k 6 9 0x2843e8da2855a105434daa146b04468f74982da5e3ed515a3e8da325273dcbe3c497324e2e9058bd67e0d63d4a12bafc1d49d8eba4b1ab87ac5def25)
(k 7 10 0x11a92ab446b04939056b8a147c6963ba47b9624047b96325568829923d5630d1324ec75d22c41a562bf15224c814ebc456c1456a35aa0f290a0aad15a16d1ac111f568504ea57868509d425cea9d8eba42fce9929552ce022fe1a13a5b6b8d725c468f2c78fb547f57)))
(br 84
(br 90
(k 4 5 0x87126ad35443962499428f)
(br 45
(k 6 8 0x1aa24dd2d711d74acc3a5054984ca348943c1c748e949474a0b07a494241d1719e3e0ed172ceae8f)
(br 153
(k 6 9 0x8d2848bc7c43925414d2524e63c4a12acbf070ab99c414d30745883a4a69478e910a34c1d0ebf08d43883a3a9521ce949b5c939253a50e6b846afce9125434e6b14160eb3)
(k 7 10 0x24c87064a1e3e6b10747c8ea0b3134a3c55942d70694591e20e8543afc214695f9d232562b305fb04d5126e9ab846a4ca14794b11ab110934afc49942e91ab058390724a8d9ab3d2c447982bf1266a962e91826a893748a147d4983c149345))))
(br 70
(k 7 12 0x10147c3dcc7418b13dd6651533107576b91f2cc5ab5d5a25499afc509eab13dd1f250692ac92a851e1a4494d2a15f849a85aec123e23c933e885212936b8849574ee4292ab4d2d50d2809666bc6c0da90a8455942bf14248532b34589935c3ea8442932f5090a6490ab4ae284ce69418731825693c4a8956b99d2606959ccf2b069508678f9217aaaf170e634acd1e06921566992b50f07)
(k 7 13 0x10720ea13a41f542c114224e0a40ab457841a74ad2d526d50af4c84757f071e284a427b8f76b835e12935fb553a568853d4579ae975891d5a9c42842c5d2f547850ba48f192499431b59850b0434926d50933d53a434ada6f1d23a6350ba57e264828af8ea54132838ea842cd3a5a992710af4a8d508342b253a5051d5098e0f27))))))
(br 153
(br 95
(br 80
(k 6 9 0x16234ba4c1102348c14699c1f46923582930ef349073a4a9234ef3e9ec234d28f0578d9110eb254785735dd2235829b)
(br 84
(k 7 11 0x1074940952e9cd624690e3d90730525262a4bf4d31f11b20b1fada2e7784550da0c1cd721a4699282a1caba6cc60e6b123483a1c7b59a140ce754742e90eb11ec9891d3f5ae6945a2e23a34a2c9b2ae1f49da0a3a20e7d34a1c4a9ecc623c4291e871ed6711)
(br 78
(k 7 12 0x1cc239ae9b21c20d1a3e8812c414c47d6cd784a34e6504c9204425fa8d4d82560e6343a1421daa38a4a0e9a09aa63938649cc98a1dfa162439e418cf274d043a90ec94dc4450474c74ea3f51a1371141cfd0714dba562f50478e3113f4e9a0877ba4479d26b9c63a23c9b35d1a23c870fd438fb0720eabb5daa93)
(k 6 9 0x11e469de44488a25397eac43496211234962fd4a8fd0fa34b051aab0f57e81ce227a91a8f2de9d8dae90d73991f3688ec7d0d3cb55629b))))
(br 130
(br 119
(k 6 8 0x11ead2a454a6c458b72b51e2dd371f08fbf50709b8eba5521a439a343e8d274a0d5a93089608c1121aca92ad1f60e47c1fc75d2a1)
(br 131
(k 7 10 0x3ea844d54207d47aa4ad1dd242a4854787b24e691f5433709355855a4d5a11293548a91f5425f0a1318474987324d5649d171cd1e32458cdcab29a542b456a84d215b273f55e2b457a54ba0b2639a43ea8450962af0b19387d9ac455683)
(k 7 13 0x10d136349d226cb746c478b7b2ba54220d5e236b7a48a12a445cb72d8c72dc9523863284be9b02b50d50d1cbe11cb11534b4a8939a5568f1174d858a3e4e5ba0e232b09b2bd57609aa7e94d0fa478a959db45b8c94d89b54c3622284b30b72a62250a3dd33705b11734a4d521aa7ecdd66084992a49345f192955bdec2b4f216e95648b746975371f)))
(br 120
(br 116
(k 6 10 0x1ab0912650c6c136d54ec7c55dae2745493b577789927423957126d72dcb6a98f89b7a85ed6e20e6ad726c1fbbc1b53620dde990836b9595b959779a5431d)
(k 7 11 0x1df1b1de958d7132ef509eb1d1de8f84d9df150a98f88f2dd576bc75824552b11e2dd371f6a884c7c5b88f2547d5489977c560f4b0d721c7790e8f8e82ad32d78d91b1df151326b9431d23b1f5b91d4545b93154aa29ac7dab3d0ab8d84ebbc3d4879aa360e4d44ea6daa2d477a768fa643be3a4c441936d747cd29511a0d2d7768ef8ea856f21))
(br 100
(br 89
(k 6 8 0x4f4b111d4c942e911e8396c3a4b121e4b5f1277a90a50a0c83a7a2bd3190842aa4a1588af285d337)
(br 65
(k 7 10 0xb711e11f2788847c9dd21d2a12bc3e87d55c456f2b2ae7aa2213a50c9dd221c47a1a8bac4e97e898c44af0aa5887d74a856f371319087d2ac4e942630a1348fac793842a22952643ea856e45dfb0712a45d094284dac5ea1618eba542ef)
(k 7 10 0x2643ea7474a842227d3fa540fa53458fe1ea9539bbc7492a1fab1348ef16e2c55311162f539a3c5b9d22b2b70b74a88ea55d247b991f4451b23c2b98e31ba44a8e93eadebe11f4a8e6b7a5858a3c90c441ea8f5890efd1fa88a2e484fdacade6e9b)))
(br 90
(k 7 11 0xef1ea256232b1ab3d0d755c846b94212b113d51e3f4d541d1141ac47a9272dcfd88a7a11af5285113564212a47c448387ed651ef524e778f65ba85633723e0ef47e9b0923f1d5b8ef0d78ebd42c4958ec7dfa35daa272fd0936a963090d23d5626ac860e2dca90b795a0e2dd422de6283127958fd7aa3e234b)
(br 85
(k 7 11 0x1113a40d29588911475d2b7142a48b188858c44e97aa3c24ea12f91e236424447ebd45091f214a88f0fd34a0c98a1a735887ac3521445d30702b642b73c888aa48ea22349eafd296b74a9623f40ea938e87588aa4888758eaddd2d7093c444a9d3412c4be2ddae2dcfd234469fab1478952c42556e7e9a47e93a468fd4c87f3f562f52a2264ad93876a3a793a56ea10955babd0737)
(k 7 11 0x2b446adc11f11304ea408564af273bd3223cac8c69b23a835b9e44554d4c9257688f204992dc691ee222728f1de7b2b29cade3a9521a504ac8fab72a6222a4b73be3ae91321fd5a7488b24e77a0e0e49c4e95a9b15a8ebbc5664a8d478ef3d859234446b28ea0d6eb1)))))))
(br 141
(br 89
(k 7 10 0x4c91a7eb2450bc44692652543050e93dde226c74a85921425f41d1f1365492646c04568f75488b469073dcc7235434982d7c2030593905638f1143056b9bc588b17e91a0e63ec4435dfa8516a69548588eb1106d5891a6911a854d8851ed421c48d1ee9b1a526bf)
(br 73
(k 7 11 0x1052d64e7b88ead5055b87baa4f11525baacd32b2960d2a924247788691f45a97c14134caee6478288ecac474a69a65663dcd57070c74a9d23a6e611a4f4d2955a88ea54264d32112ee978bbc508f7378b731e3e2dde29b12b6a85a9f4305425a9a51a2d43561274a75fa274b5285de17395bdd36bf)
(k 7 11 0x3244145bb25361aa9b15a4156a694bc7c3a5de0e99a9daf11d3056b87948464ba444c1536a109b5f89925464a6dde0b7525dec90469de9d26e422343dcd7a9aa5fabf4285a992ef888f10d2b5162bf1e249e0a16a4c5497ec9cd75fd4e3e73)))
(br 89
(k 7 11 0xc920cbf0d73dcc74d9273f8c908d6a9d305af8468fa7f0a156905889aa9b9b94c3551a4742fe4b09273119a85fa1c84a22285119fcdcf7549ec3f81526988cdc6491a5a952879f8694446a8bf88ad488b24549d22b4a988c164e7ba3c2a29aa0c49542bfb7874962a105255a69908b1486a28d0ed9c8f11d258cdc3dafd05a2aa6c615e479052d50f45101829927f1374060a648a15f8ad5a9a64f07)
(br 73
(br 130
(k 7 11 0xbea94744d91e49cbe809a43c9522a63ab70ad46936090a5536794256e17d52d52968e8a92b6122848eade4ee90ea23cb73e84fd6e7d3d8671ec54a3c35e7e90a4ead3485696ab72a5ab110891de69908af28a7d28a594b5a09a64f07)
(k 7 11 0x889f48891da28b763a544796f210b790ba43dcfa2a50e4951141cd20d584a3a0f27d1a622b71016a8a988a3c438a92f8b72a4d307a5ad43dc495114e8695096b27478a13bc4e96a1a51b4b1353be8a908d55adbc4e8695096b2783afc348f68e8f7478a69db1711f1d60877854d2d1f1d7484ec2418e958fc75aa4d54123492bb454b560ef1))
(br 65
(br 169
(k 6 10 0x21286a84649090f564c3672b7127424d2a4884a4e69508f1162c957849e2ea17ac944290557b54829272bcc78e9278691d3545bb2642e9)
(br 185
(k 7 11 0xa0c9c748d52dc5bba42264a2660e59483a25d2a1a29072856b1d0b79f8b7354e91d26abdea223ae993c344397e2bc2deb233a85623244ea1ab11431d8390502dcfe7550c745fa0ab17482755f4531cb56ac240fac941434aac324fa34ad56e18e5a9a45a9f5de0fa568ad589fcc711d3bd35a5ad6123a50516234b1c2863a588ad34ad64f11)
(k 7 11 0x12a13b69095a5a0ab53ec4483893c34b2c75d25a4b588a8449e22748a1264b1838992856e444284ab3c63ae93ebd45690715b099d92541ce97a856c1c848951b47d8eba44744695a5ac26b28bc954218e3fab42556eab0951b47d2b6caa10fa50ad622690f620a64c9e0e1b4ad0e982a54888ad909218ea856eaf)))
(k 5 7 0x5791d41542c114b49e0a64ba425c4bad63e3c55ed52425a890a6d92b7)))))))
(br 119
(br 107
(br 153
(k 5 7 0x9d23a76a34468a38ead458846a8e523c428de25bc7c24dd2235461d48d5ba863b09)
(br 141
(k 6 10 0x3c42c622b51fa2c622ab0b54b84ac45564254263129475e25a8474ed7ecb5561324aaae227305b9db2d3490a425420fa7bcdc40962b525c23cd2113372aeadac72f2f96e50aae22a3)
(k 7 11 0x4a40faa355c445a8f149824a8d78ca51d44547090972aea1748972b4a11212d4349626d888ad3a542aba18ab2c4292ab889a45885b2d502559247896211134a5488a25565f0814a90ab716e4788d7888c9b4f14088923d56a151823d7c2dd113a4beab0be0beab5b8ab8891d1b4475463d9f5d2a1090a135f1ee6f479020c27d1a46d55ab52705)))
(br 122
(k 7 11 0x16223547090c9838c915678a645a9569eac42ac37bc69ea3348c149537170935a9270bf21558b164c742652a5889d518b11a56a31c4798eb1649414744eac4930baa30da455218e9a4a591d519f5571109d8794d4e62829abc5325889f2c593071095f8b164bf62f33)
(br 77
(br 141
(k 6 9 0x25276cc446436d04a3508a35fc445fc041ce764b48ea8d2e47449c457e3a43e9d31d64bf45899232652888c93c63b09)
(k 7 11 0xed22301182748e9126b716ea39883494249ba63b0516228e524764a2b4829e23e93b1d7484eac51d88c24192e92fe3a28c83162c92fe2e0c958adc64bf52914264946234748fa46a856f1d848b123447d1b09474ab896a04ed2ae5d0572dc77aba3662c111e84a4e8fbf416cc98f91f848b78e95793ba60b33))
(br 57
(k 6 8 0x2345fca48ca761d2f12d63f1d0b79db2416b1f7e88f926ad74c1464a523c4c98e84eafcb5326231b)
(k 7 10 0x74a845690a274b58892f4144e9571120a88ba5428325e13a5ac1d7e16b1182893c15d29325224ca141ce98e96311d2fba60a1ed1d4a41a51da788ecdec6ab88a8c508649e4e91425aafd264a450c745f9424756b1151c6c4693b6489d0a151a363a11fb1a8c8523ea4ab456942e9064d15378f88f24e4efd82a5333)))))
(br 123
(br 122
(br 145
(k 7 11 0x2dcb10f14d94347a643257efd095adc5354178a6d32256b76485d25274a75631505196ec9398a09b47d478325634304a96a64ac49f47cddfa13337079136e93a9325727c1d35b5f8fd28e6e1469ba1ac53b111320e6991333546839a344a91afd588c9264b116264bf44391e2c4e68d9b89924e7eac41629ad14e66ba353a4d4b732428699a0992132519cc8713a4c946d79aa35e307)
(k 4 6 0xc9434348f14d8f1304b73250717))
(br 107
(br 145
(br 136
(k 6 9 0x47cdc4c89b74a5223ca39b95d2f03ac644cc6d373e88ca84a976d0446e5a26c74d156d368205429b56ac45a8972d64e2544965ab10f2ad4d952d5)
(br 130
(k 6 8 0xa6a8c8da142555e1b5420f198a32a146b044a44a662b14d9375249bc652946ab4578a8ab51a049a4db448686234adabcc449d2a58c0536d5)
(k 7 9 0x1828d15e99146265662cd0a354b13bc6c3ea522da284d2a325ead768ad46c2855a8ddb5622da9d2b434834a5edab12a5ab151327682866b194696211ab31620e2b3469de36274a089d1f66a991424c952ed1425a96628c992c85b2d449942a39aa35e2153254044c8ad49c85ab07)))
(k 7 11 0xa95fbb44dc549192a546f1152d57682a4d26abc4bf94c541e28ca4ddb0d11a484a1b04a1b55365664e2b4c18cc144065249cfd828a9265da28e761054b68e9dd0c588ad46accee2fcac88d3f69305428599471909b236b2236920da46b0446ab633055081b52e0c6a11aab545d0c9b942a316a4dd421ecb15face231b))
(br 87
(br 145
(k 7 12 0x263292222b49927633450955bbc420d2780b543552e788c141511508ad3547e95a3496218dab434bd0737142a0a0a2dd623c4a2c15aa414c128a2c652b722a2de0ad541cac2855a51532b30b1988166fd428fd4e932c91213b4c12b6624864ea19b856a549d2c4568b74093aa1a29aa16c7696e2a5ab310d54a87d4cd15e307)
(k 6 9 0x21a2b5458cca43c5194a4b1162c9355071715a16c569aa24a0eae1aab7909194864e041a8492b70b74ab54284dac11365bab68b05))
(br 152
(k 7 11 0xd51e32911976c343c5194b5071712618c935b850a34789a58230685152936ac14214a14b4935f9e22fe523c451a85da0ed1d6321d49f2c66ea114649afe231b2324a53714d46962b70a2d96863c6aec13f45152d486861a45b216aed5828493f4a308fa28bf286366ad6c574925198e124a331e9218e58d3428d626aa75074309223cb6639fa51cde2323)
(k 7 10 0xd543423e5a8cc5c514a16096e6ac14286867e8fd2dca0a3e221fb370fd48686d5809151290a158d14d5a1c45d32312e4697e59a4623274c44d20c236a34609aabf4988c89d74a6f11508589ab2d46458afc80846a4e33413a5fb1b)))))
(br 122
(br 145
(br 70
(br 107
(k 5 8 0x1e53324b090e23ca724c838ac613452130d099a5946f1)
(br 67
(k 5 8 0x28c52de2990fd4850986d6c789a45188f28d3a5244ece4f124b5916635c85334526e479e295)
(k 7 12 0xa30e228c794c9fb4f0e21e26b51cec19d7f2714624251d3d274794b48509266a5a133b2132755852d2a909474f2962966b51cede26901c4f22ea7447966514ab1135b404d69990884a74c95f89d10135966992cac92ca4e94b80d0546264265574b47d2a56c4caac478fd98cdc84a430d11e389465b9214cd156273)))
(br 88
(k 6 9 0x4349d156a293b35074c766ea29314e8649c61b2728a2861ab712a514e94e85191e895a9920d6478771cdd29519232499a093b749d556fd)
(k 7 10 0xab4349d1422ac9da0886c84e94fc9c5a8749d542b705b9faab4a84de721d2b7909d5425a9271d27e9d53b1d21a242755b84fa3a3a4478bf4ba0bf452e8224341b2a02b755851a434113b3521a0ea6da0adde29924e7e9273f682254898e8fd2fc8e9fae99b874a82998684aadde2c9)))
(br 153
(k 7 10 0x790bf39cd40957ea6aaba09214d5e29904c8e273469417e94d564ba2fe6ab1039a34b19a8715448d4d4fda094d0735466e8d98b24418735f8835590d5366e2c4588eac913abf388ab2744eac4b08b5284c9b2a9b370ab3e93b4193818c17ce3415fa766b11)
(k 7 10 0x34a8c28e96d728278a649b90650d56b10b12ac20c7f9da8cd257b2421ab15a84ab1c93c35922caa09627f2dea5adca5a8258c9d57111415666e296638d71a563495a85bc84174932dd3274cb488a861e527275590d09da0d2a4989523546c7112a8a2a2a23ca54b193aad931d)))
(br 107
(br 145
(br 120
(k 7 12 0x40a84991da6913a2a5354ca0a28aa976cbc1464aaa5da2027d27533411321b45b0a0c95524ca1e961dc671064f978b53b52a02d8d32da58959674b8fd04ed11f24ce6525013ecd54611234942c182a3413269418a947846aa474a429d152953b85d3a495a544e95259a666713a3a47954d5d2627454a555ed5)
(k 7 13 0x27696a128d12d588b510aa346c6c4a9324251ad528252d1a52e3a49e1a41446542a38d8469e499296a9a28931dc4b51b2f11a9513abf6abb451a422a6ae2b4284eb1115646542994142a4a10e29d254ea285331d1563b87720d42b1a28a12cc509de362fc5b8994755258aac4c962838684eafc4789d2a5264aaac4c9194ea0daae9))
(br 141
(k 6 10 0x1e250bb44ad2b0509d2a5e23f51a5a89dc5d46285053b5674b1054288eaa48ea8cd247542bf12d8b8a48b18092b433b91d41451bb542ab)
(br 153
(k 7 11 0x2d42129da4afc5f90719166465562329d5fba441844a2d26f1040a8c833556a20c96a55563557e27417506276a33892a8d12d1a506991068fa5ad578c5c868b12a53555854afc2556e2547d54aae5a2ac7120e33112b2a288d20d0d0833cb5632254a0a8d564641071934a644bcb6558969f696a91190d32551a842a62a92a55e20f2ab2821e498c65269d0d28ca844387d10a8721a75a091a34aa57eed)
(k 7 10 0xd5121a183e92b2d12b1151aac13a938e8a98889d35692bf15a49d422ae922dd272ad2b0510d5260a25482a4c3c8a09f552a3558a3284a4a729d10d598234faab51aa57eed08124e8228e6a22aa2a42936a84d692a1254286924aa360a051cb5526913a1fd32435529322a92a85daf1))))
(br 87
(br 145
(k 7 11 0x2c4a29196aa54255aa9d23254a841625f25e58a0dfa1432cd0a2cd3220d3afd9b890a5e1069d58bf61ac90fa152d5415da1dc83113214146b099a0a3a555aa950909ad2a19d06b17eaac3b44c9f49da58951ab05ab8991524ccbc54c146aa568a2649527642f1)
(br 153
(k 7 10 0x6aa5476888ba5aa9d042506819b93776a844a92d5056227c98b55da20c7d058cb52a4b5191ab373e9194ec45d2ab10d2ac9d74841a1ddac90e94a9424f883869aa5585093e852c4768fd58aad0d08c9fa9541b5662434810fa50912232e94aaac4355a102e95086aba52a58a0e8b05)
(k 6 9 0x59cdc7492a20543050a12661a4eb2450d2a414fa0b73e92a93111474fa275064852b4374aac4192a28aa98289d2a5aaf1)))
(br 132
(br 145
(k 7 10 0x8d3248ea8cbf11a649aaf10a34689f2b5ab012228e9aae90d55a8d57884f52511909113251d083202b39da3546126fd5f855a3427a3efd58854c451d11949d3ad513a13a7755ac5d2730c91963e23a58ad4ada6e86a3486b2676808588b14eafdd22768d0d297b25e287)
(k 6 9 0x16ad511150ba4649aaf116a649e28706497efd39874cec5a992932863b1b16a24e322a49d788c95942fce241cec6a9626497e274a31aabf789ce2e2fc9ba862333))
(k 6 12 0x1324ea0c47906a313213552b310d275925a8a982a4c4c952588a92c4c1749da1069908d26aa4b1254ed1624aba4e62ccfd1529a8bf3246558ba66e4c51f23e98bf45f992e94ea1b23))))))))
(br 89
(br 141
(br 127
(br 143
(k 7 10 0x5398e90b242464a29427b553a57d35768c9264d51aa5b9ebc444a5280a924a549638a91ae2a6028b3785b9fa3f64e8b0b1d249e5153d93aa4458a54991a42b1cb7051922dcd73d8a6a7aa934882c1c7720ad72dd1a1a5621251c53a54c1d27152d72dce6bf)
(br 136
(k 7 11 0x16af72fc31435ca7adaa61e5f99221ead1922668b2a61f1d07b94e7387a7686e90829fcb5938829fc5fa2d6e1fc4d96e389528b6b8c94141fd4a349c42649d3d9595597d8e414d753cac2943cab4b5141524fa1a55aa98297f01)
(br 164
(br 66
(br 130
(k 6 10 0x458c93fadc2d916d72823d8d246962f70d54d8fe26cd2c714e1a446a458e4f5aee926a1fa6aa24b19996d4d62b071365b91a1f4ad4f55301)
(k 7 12 0x242d52c441e421ae63d6d29748afc944a4d248c05ee8d15f4ad0112535e8294ba49289d7ea029aa52f7468b72a47b94f3142454a94692123f8e254b5d630f1d22024055234bdc9aba51a1533d6abc4536427b95d748b749e7a1f4917eb24a98ee3d88d49c5495b80adc4e9530708d54b5ce63244c5fa1cc912a46992a028d13ab17b8c91524d8d2424135fa80d05ae8d142d52123895234ac516bf))
(br 80
(k 7 10 0x2342c51d749aa9b0c9235ee910f75b9d24155a2b48eba474b553a7f192246e9938f74162ac711d74837bc5aa0fa378d2d50da994d87b8f73dba4d52651a8b20e7b91d1f48d5b83fc155a3c4e9415aaa9)
(br 73
(k 6 8 0x63ba4f71d23a63a48454ba682ab116bf12225291749ee13a94ba54a0f29d27aa96abc4454f1488a72dc488d3073dd5305)
(br 59
(br 120
(k 5 7 0xe274a9492845c1e0a7b89d31448ca5d28d0891e53a4f552d5)
(k 7 12 0x242749257b9cc1d258c1cf74598f391ae749eea913d3a63a31ca95892122a39ac41fa8b39ba441d25588fd74aa682ab23a2dc4a602f746901184469cd623f492a3b437487927ab13dc496828eba5530f0fd0fd6bb544587335d1ae94e88d295221d3573dc468e98e8e958c3c1a48d929d2234716bd0552bf0a545880a352215b012669ac1d5305))
(k 5 8 0x15a7f424939212fd6e6ba6c58a7aa924e53d6e2fe0e29474a34a96ba2cc7)))))
(br 157
(k 7 10 0xa717f0707731e7ab690f3254ee9099355e2215920996bbc6424e4732a44d51b2310ac95886bc8c468a9275aa6bbc45388563b25d22449d16e93a0e8d143aba4e15258d3d6e355ae83a2d7f2511a0a94caac244d74cbc4b59e85bbc6420e68d4f57f01)
(br 80
(k 7 9 0x21e7f09e3fcac639ae2b88ea6ad73fba41535754c54d6e622dcd731cf79597c9891563a9c78a824d48393e4248d6210a6aa2d7e24ec71dcd7748ed504429e2548996b923357b87f31cb12fc3f89163ba421499a0bdee725)
(k 7 11 0x24e54ba4505d2ab242405eeb52421dd0774901495eef114a27516bf09aa2d25749310a9a0c95017b84f602749dc495314051af72621d27bc950146b5e1e4950141c354992dcf42364a9eba452834c95011ed32404a0c951af77884d9532564894a7a988749528d0f6b1929414f602f70b12353a1a4d754a2d7e85))))))
(br 123
(br 107
(k 7 12 0x58afc4cbc48d0992a5e2ed11a2b485828992c4405327495a8d0a92fd624152546a16474911a8082355a5d82880a4a8d10ab107d49c28c91b6a3602999185690b0509949e03235281e28554891c95328d76cb4494ee519154d891a6b494660a4944853142a24992a41ed5a4c8999b8564f69192c65daa1162549231ed322c45190aa55f9150f68522ca9509272a56b11)
(k 7 10 0xc93c50a50a5a5f11a2154291cdc2d4a115323ad9354646496aa99bc44235e2509499487b126bf2968788524c7bafa8622141469632511afd1622c57e50c46469b1013f6462a4a1829012028d1378a9fac908d80ca4569074065b054891510b0512b82ab69b92980cb54a13a3493e58afc4ea84649425aa962327))
(br 131
(br 107
(k 7 9 0x51c4b5524251ae904d116a174c74235352dcfd26c1476a3e3b478a334b23ae99d8e908d74c7495a6b05a49c42a45491934a348ca85db251463b8b1354518e68d42852933412c65a235da12242cb60b01)
(k 7 11 0x649013a5aa405621d2d507746a02b1a49cc48c235d33b39c74939321fb0964896c060a768468fe54a84324ff3b25a730935f93b5594264c54549922a542ed8ea44909454d50d7492714b46ced4d24f2d808a0aac21e7f1ce768d324a18e9492032782878a333b11b01415daa5))
(k 7 11 0x1224293d50dd3050ee4288d13a929d2778e91f82897c65da25ea926622fd1aa888a1a356211642b554a25288d255211a979224bd52770f25188d4888d222ab549a426e4648d1a854cc049a9414d5058f882cd49ec75422dca5146ed4149aa0a8526a8e90576a86a61d28d15ba0a4a9a882a36928524aa19188d1d24c88fd74e946ca494a02d51d24c8e29bc7421486a664221b6d11b0151bb676f1))))
(br 145
(br 123
(br 77
(k 7 12 0x98c9456e624c66f1104eba54a4e4e90f542c9532f122a808f5879ce274c72627ab9e2227e0a23cff275627913a274b17e852962ff1629d748f539c6906958a2d1e0d2b15b82168273a9546bf11956a7246515748ff2c41d53a7fbb64a1d41d662c788a841e2f52b44c5ea31e5ae926280bf4a0a5216c730f55256e8b7f82fa8d3a2dd31638b7264e978c961e52428d5b433f60a8d)
(br 69
(k 7 11 0x1e252a8c7ea6482a0e16b372de22222a928cfd57cc45b89d889fa19252c5511748b7444fd80896a643c5328d1119ba02a506978abe0f271d283892a64e90a1a64e62664f07468a32744ea658a4a41071511b014c86956d4af15b8469634507346a75faf501fd0ca0d5d1a2a42af4192a35d24c44cbd5057e8a908d80d5c930d24694a58bd56eff)
(br 149
(k 6 8 0x8297c831464155a41c56c168aaf1d2234e9788b78a89d11af183bd42742360ef1499292744c90e46bc546d724a828b6ff)
(k 7 11 0x46bd5d2234ed928a51ea9980a0af11523f55e3f41fa99a0c950542bfc88a0e41c808a4d1496bc60e919389d23c78d6c2353b077a919232ad14a3494538878c64714cc1d5e2329d232ad232e908d74ca4294e2272a4a151a20e8d74bc5ae2647e94983a44939ea13256d0d5e2b4e96bca47a854b5dd25b92714a4c8992d51af516a4c5251db494b552d728249549348829f4e249532af83bc4d74b))))
(br 127
(br 99
(br 131
(k 6 8 0x10d34886a64e6e90e928b05b19072b1492e8851dca1588a1748e911b4982a2c808ada49498286923a4e51b4974962ab)
(br 91
(k 7 12 0xa11d258a649306949cac2b695c850508ed24d2e946874a4482a159206da6c14234dae9509593549e9c474a1a39882a34b75b2128e8d582d25013ca6c3a51a21a8d15da4c75324154a234a558a2c34a3a406423f60a1431d23a690f24954939a35d2ab)
(k 6 9 0x58c944e63efd21a2860ae90a14db547e8a1568ada34d5406421fa8b2ad62136d52b71d02fc9c85adc35d3570d5458731aa7ea2d6212224f1d24f0d34a2c9d9cdd343)))
(br 87
(k 6 8 0x21c9ea4282ab40d68764a0afd0b5cdd2707780a6f57908a1126a982b54648458f14cb5469908348d554a2e0b07)
(br 69
(br 147
(k 7 12 0x324b113247bd49b85095c8fad88f80b542b828a5f868b1356635b4deae1bc7a94257a18f547ba46a8c9354b1869d24dca18bf236af01429674994359deab7046a0b654294228458bd41fa8d749633b418933880d28db2dee9210a6a93255aba82a360307)
(br 135
(k 7 10 0x3a6923a5eb431fa871fa4052511a54cc5aa24a98aa5d21254c50afd10a54ba50f570bf2c686748a5264bf4288d294992c5ea0b1868a998bf5250d21d2a52663a295aa2a5053a51a4950111a4f58d0ceeb7)
(k 7 12 0xd5152e915d2991efd08f589aa0429528d5f89b589dc266ba42952877e89b26f391aa468a18ea1aa974d5c58848505a48e37b468992c5fa2fc46a1a7eac4a4ba4a4c15530702c61b4f41e761d22a57e26c6958c94429525053158c36ae49490a0a58c1e9215264ac454962bf4163eb7)))
(k 6 10 0x1fa6a854b5c7774d5c4c91a152e948adc5ba0e26c4060f3b428e92dca4a0255c1dea3f42b4e91d2f53b882ab442ba426dd2f56bd0c559439d93d3f45f8693c9014151a1d2f555d0d2548ade1e73))))
(br 115
(br 128
(br 147
(k 5 6 0x31c4a55e63ab422e1a63c443983ca6d8e24c8507d35a655e2c44795e991629ba9516d5)
(k 7 12 0x12d4e5e22fc34a34abc65aaa315a21d214c81f6324da648687178a95462b4a5136996aabc549364c9aa2149914a4cb555e08d1ade26ad2c438b64345294b46bc455d0f46b54d73b2524961a295e22948d6aa6d46d7046a8e5226455d0f46a8de2f520e26a9794b4be9a13b26eaef12af299c8b192a3546252a32bcc75683cab456c640d33b1cc35b5d468d18e1a4b12ae8d51a6dab09))
(k 7 11 0x21e3a2a5af0f27649492a7696a308597a96af23e2963219d094f435c9b87a12a3929431af250a523e8ca4a8d51c25aa48443c248492121daf0f1da3147190abc212712a42749a9351a54d66762728d21271035b5d1b25a5a8e0ef108b4698a24f0d0af4da762222d1e49c1e30f92a6c8784ec450745b153213b52e0e43e864250f92a345291a5b62213b0f13b1592a6d46f5))
(br 131
(br 87
(k 7 11 0x46506d52b4789746393a12576cc5e2a31e26ac14494429332d105389327d14a21682ed78856c64a12145696a54a4c996a9acaca6e868c9264a0bb44cd65e240464bf4264c9388c962bc5473b1e26a851a0a349aaf1388c9628f1415532b0a5264e6142529524ccbd0586834c158e2644c9da2a60a697888ca9490a6482aa5aa8b)
(br 99
(k 6 8 0x10128c51956730e99d9053b499093ba4ae8d45879414788e6e955a4410b310e33b518c98284ee928d415da0ab568b196c9e02a5)
(br 81
(br 157
(k 7 10 0x572baa5a0c529bc16c3491aeda585888f9ad1b4b7a88323b49749cd3710aae8e954c34b289135cd65946b0d6d7a08429ac2968d80bd5323d49121c62a1269649da5954105d1c4e94696c5bbd45491a3888d35a14379332b9a54af1)
(k 7 10 0x14a7a8dc2a61a3d5e2870a2aa4f152a127a8429530d1eaf14389d152214769a4e246bc5af2b2122c4c57a85296cf516e9290f11ab71db252d9ce8a42488a94f535d3a09a768ed34d245299309132648d22ca809ad1af509f234d60835ba949f13e8d2db5de34b))
(br 69
(br 147
(k 6 11 0x223092444884ed11b6a1ae95282ba34468b15bd95ea8310a888d53a543370d546aa22ca8d7a8a6aa21c6ca8d355e34926e575055588d4b50578858a95ab01)
(k 7 11 0x4ec4edd28d046ba53ba4aa426956418831d24d78adc21d1a6a86a96252a746ac34528e621471439495ba35d2274b1355fb091d24c98a2c5faf511a3c5223f4b77a8d53a4a91e2b7528d511ae923e88a9274c74a4a230918a2dd62214993a4429d252525405334b46bd4e62acf13545b9aabf14a7aac421af1468a55b8e22351da4ba676235251c492c34768d21d309132f546bc50f0f))
(br 135
(k 7 11 0xa93552b13a24f01548a4a032748aac0d53a51ad755846b5c9088374a953a2ac909d24060a76bc5225b08d52879235322343d51aae9da3d51fa2a441fb45748f29d2d9095249889980bc4d50f1a4a03591aabf2c438909474f1a4ba6762128d12d13274d251aa9292888e924a997aa74968b77aa455673)
(k 6 10 0x514f1418e93c692356025b078a4532428e9388f1a48e99b84894a24532f1356033b1062449a264b7525ea11ab51214c95a82a4602ab))))))
(k 7 10 0x25e888ab2964290d52d1aa374c142c48d4c846ba53a3a61a27446922e90e6b755bd413725868911254bd1154a655616e46a8c996ac04235460a92bcd69906b4c86b46a8e4a405314844d6029588523662a314743495aa264a52346a8a0c352546aa4338a94c8991bcab6a95750d1a9d1322154a2529146a8dd2f1)))))
(br 123
(br 127
(k 6 10 0x2bc8289ba82e9509053255e106c97ac34549ea3b48b1fd0a52457c055a284a188b5b952b10f53dcd43495f290f12a4f6264a95bd064a0af214a98687b92d64275e21ed43429534111a5bca5d30f)
(k 7 11 0xb1324a524e7a862bd65e991199aab456a1e16f0d45549988af6b8e73245bc35eb2916e4d8838aa0e43c1ed254ea2a83a848aa1a83afc928a91c454c960ef16bbb42948557852daf192a440483232e7939ae40441ca55f4356842a6c86c9d6e1e2969451a5232707b1c5e23266a2b269938f143552af07f1c48da4b5e0f05))
(br 127
(br 135
(k 7 11 0x235e29910e63a1418a85a0c443590e45b543590e58952284af56846a84af24aa96a846b1cd70d75f9ab510a12bd0ea974863a6c35e6b5d0ad4394ea9889ec1a4d557882962ad3a4fe4446aa0aaf5391122216246ba64a7f6b876932ad0f2d50d2b10ab92ba58f431d22fc236bae92d8489ec92a227f54887142790f53da44348c976a158e3a454a861a64a8524a435d2f544516b7)
(br 99
(k 7 12 0x9c9ecad0f2d51110419a622ad2de4e0eb219c83ace5d2ab1438887f234b1838488da42a849e90d58dcc244a19e83fa864258d7c50aad6e44450c3486a3a6d2148e8a13d61a8d74b24354e94466644488a0c74a233f2be20d6f21428e9142d51654194e80c1c284932d8b2a850644556b793c142347691b058393d2bf21143056a86d20e8d475d2f1)
(br 87
(k 7 10 0x1272a5aa56a1c6a952e920e56834a1daab5121839372a262c1ca1a0f2774b244860e23b3d485aa41c93c75d2f107f24e549a4549ee224cc34993272661c4ada2aa60e214f12a49bc9dd224ea12a5ab05)
(br 69
(k 7 10 0xb720e5ba0c416922dca988cdc549115baac0a124d1a5493e0e109416928893d6ebf1119b956a191f3d42c5925f8a52c4529526982c451e2ca5596b414dc5351a6abc4a6ab280a3e566cb05838a0962bf2223d4aa98b244362249c156f27)
(k 7 13 0x83c1492882c356e4960e26f1d26f2574890a0a54a72b726f071ae418a99bba6caa10f190a0b491d220d2583bd49b95d5a8b52c455ba42dcbe2ca7d0fb6d9bc1553111d2223412b4a0add562b56a14b0723ae97891141c55adce9649073a4153655b9d2a107117d0154c460b27)))))
(br 131
(br 87
(k 6 11 0x284b50834de1a4e87f1a42d4c93f98b2f638e92a5ab11093953377496a31d931d1e2348a9a291543e5e192c590b9c788c7112f19a9012244888350912e93264e2243ac3493a8af11453ab555305)
(br 107
(k 6 9 0x2dd16ab15293b5443e0a11aa32a5daf11ce11d5fbb4e74e85fa0aa4a2daa43c86bb40ed52c3e9305789c45a93a78854afc4c88754c3c2926978a8ddb25)
(br 147
(k 6 8 0x1373f95618f2d80a9434a1af5192a4a6e2d463b2458a42ab7ac7422445ba45155301528e94052305)
(k 7 10 0x414a742431e22f514a769ea3d4ed63c7428cc75b89d18ac78e9114761228d0f0852459262b1dea4b14a7a9374b63a7686b1ede2192e922af53c58e444f50832d8769bd4621a74adc3a4dea9458f11d22da74ab3fa961f3b1091cef545876c34829daf1054ced1622ca984b561e10a8f23a7a9db0d3c54687))))
(k 7 11 0x10d93c440a14db560a15a52b55113d602c711124e444a15b9279b88ba4ba60a7a882ba457a0a28451c7d3b76b55e23d5291eb2f15e5598e234a950e0aad0ab31e0a13ac77ac449d893a2e0229437a641f50e274baf1153055788d2b6388aca6a7b538872364af16bb55cf0f))))))
(br 85
(br 141
(br 127
(br 73
(br 142
(k 7 11 0x314c713695116bf0b731d212fd05a492116b4b2fe232b05f4944598e95ab82fe868b12a82a2ac7a4c1c5a98e18e9928278ade7a264c53c523908915fbbc4e88d458bf17c46c9441ceb490fd3aa9d8212e54d058a41ca707da0bbc234952749e30a6d8ee9)
(br 70
(k 6 11 0x4044a56a63a544969e506560911a68278addde184f12834983c8460880b0516bf0ada48b780854d0463d260f05054c1cf118245afe6a0d3250e63e8d2fda09490c13ad060a24ac114e77b1e52e9)
(k 7 12 0x78d35290959de7d76817e0e92b043eba4ea124593bca93a54a3f5011521de993ccf44894b210a983c14bf1524e98ee92281d3256096e63a6c6391f2b24249ca93f60b070952dd16bf18e18e999e97e4f523908c774bbcd341)))
(br 136
(k 7 13 0x953a682ef13654845d05ae4d51d1ae31d365bd7435e833916d5362e5b9aea995ccc415165a9923bce94e88b31c732a49d115778c780d2c2a5fa4eafc3aa030518a5695d4eba6822750f52c959debf039a757e26d8e25c4db1d92e98e8a71fa49cc725dde6b93653202749cd6343)
(br 80
(k 6 9 0x20e8b26c63b144591d63d0c908c52dd2a15307828a9748c71e422d92950c74699231e3ae928274a9305a198c92a2a09545c1cef4951a19c3060e8b20e77b1e3a31d6323)
(br 157
(k 7 12 0x264838e9a18e9918609d2bf22eef1d30739a343bd432985f9d34313246bbc74c1ce7410569fa979184ce9ea1ba43a53b0739ac431e46182235d27322d7e48dae14c45a0323839414f448652485012de748c531d3225d5b3da08992b56323779290b731cd7132ef9e9295f9d34124a779d2c91d27e95a64ac68669)
(k 7 11 0x1629726a58a2cc710f4b89d414fe252e96398c43cf14151a1ae1fcc722e86e941e8258ccc948a3afce99a8b78289ea4274a6430536691d23a57e6096e8da08e93bc5f9d282d0e3a35c6bab50708ed0d3a2a51ae9589cc5f982415215b98e24274901a5a641d5825498e69107909d28da085492ec5152b730477a0ec78e8628ad3a51a5492522ca9839cd6323)))))
(br 107
(br 115
(k 6 9 0xb51056aa2c829aa56a5c3b60e2d418d6a8ca5e0b4309097f0717f0978ccc12b07a189d20e829deb52c5aa41cb14c9cc4496241d2520b4346886bc44ac1d52416324f44491e35ac5dea3)
(br 119
(k 6 8 0x47546a10d525e46133239d8a5146994a4ed96c042d6763545198a28d6f1d18aed96bf42c52e918b5398ed3145a8991f58a1b5630118a2a5622b47d8ac254711)
(br 131
(k 7 12 0x4142dd6a3a55323080a2b412c478a034d475473b0ee234955a9221d3332d85f9628d2544692ab51aa829da91398809a42d4b7829da4d4cd1616e8d224c54cd154042258aed14a18b4191a0a8e9626951cb418a9d2a4ce31516234b108d9aa0af10f162bb546a1)
(k 7 11 0x12f20274c8c29946a193328dfa1ab23286a380cec50dd211b414749eb5505232ed7e876aa4a33f448cee9980cb48288918b2378a841525a8a3449334acc44b95251cddfa28c6295215341adc8c5aa0a58d0e0311))))
(br 119
(br 132
(k 6 10 0x58b9c23a949a6763a622739cc5a8889a43ecbc94a344f5e31d5b921568abc75d2931e294a3a234b14754223c1f66a8e8b18a8a59ed8c5f9cdce4a4474fb150739f62b63044c766e739ce22a3)
(k 7 12 0xed039afe9224c73908c9749da2fce98ac749e9da324d2324bf49890a922a66274d6c6907d17f4316f313a6b6938ebf45fa5a2fd270112e0e996c744c65aed26e98c44e64c498a831d31d264c4e94b4475559b93798c46460c1aac8d2d24c6397e58c46029b2420e6a30e7213a63a465da1cea33a5271d31d8a86397e9317f1107f5f899356422fca08916ac8c93aa822cf4568d23c5ab21a1cee02a5))
(br 115
(k 6 10 0x9b17e4dc343054a1828f2fd524d88f0c1466b64aafd3793c14254a30bf989cc2fc6b51ced4b071363550d494a35fa6e2fe0f09)
(br 82
(k 6 10 0x22e76cb51d1528ca6a11d74a4d423b51d96ddc3a64618e9576a0a25aa322a64ba63b4f18e5f8a128280a4e0b2718e203175f84ea2a7d11a34a24952324abb434c05461fc1de323266b33455d33b)
(k 7 11 0x4045099295202bf0c95092aed0c9a18a7405262dd414654305073ad8894ecd217e4d121ad8d69897ca749893192a107364cc5da48c39a76692b29aa46a117e2fcbe53a4c50a7639a2ac974c742c6460e68d3243a4be80b5474c752648c9ac75421468d324d514658bf4588a39b87353ba458c067709))))))
(br 119
(br 99
(k 7 10 0xd54bd1d12797c141d32d398834b49315aa193c1c829313a4571d3411d2508f2d58883f51a245ab0514d3a4a182c756e9b25e889211263252139a54788e6a38384991a8ec1c508ef2f4460aa523a3a56241e9e2de7e3a4b19d84748d90a0a2727d1a52ab7090a73658eba526041ab6cb210a4ab60e74c1458c545bc7542ff)
(br 147
(k 7 10 0x5ac4435d6aad105489055ab542449b829019da22224997ab046096a24dfe1214cb05ea0d6d52b47ab047a9aabf48c1c414a56a8a1444f5978a14447ea2223b113f562f54786ac14fd20b111214bc47ac6227ebd4ae3d4d5132c50797ab04525aabf0997aac60e8b0d75887eb14b14c9014144dbf5110fd90a5ef56080f258c46873b56834c143f4eb110b10da7588869162c97ebd51e97)
(k 7 10 0x908e9136fd8e8d5415ae4ec1f56e937f87ecec82cb5110ff7e93211e694bd8213234bf5114556ef5a5a5c2dcfd8e858d9d1103e9a622b724a888b12243168269265fb170be294b298a991a4b28be8d39c1dea505352c50520a7ad2daea3)))
(br 127
(br 88
(k 6 9 0x57a6c5492ed723c0aac72bd3307087a4a774b82128d39c1d8ead1ae4d9520e6772a5161aef54b98ee904b98e69a188b31e0e1062a52a1dc6b4cc1d5e27419d7e4792783a2c25532af25deafd)
(br 142
(br 116
(k 6 9 0x1825f9dcb7152d717e2aebf4dcee8396e8b12623cb735c6bc3dea970a150ca189d1d493add5caba87494d830a72a1149a58e69cd960ec7)
(k 7 10 0x1250af31d2a0c54a8c590b1e0e9904ab1c35a0a4aabe0e2552113a45afdeafd09b7a8f58392b4dc26a9235c1e4220e9bd660a1fa5487746a2d7ec11258798e22c972561e5052560ec749820e562ca7983b1d4212283107050fa285066b0775492b24307349074ca555e27a4d8c926539a5a544889145afc16672304fd348912bc47a2c974cc85eab7))
(br 70
(k 7 11 0x1fa60afd071253f45b89d2a4cee93057e1ccad49419d3a54ba5af0f0f55b8ee3043d5063bade0e20e1435733ba43bb042792643cee7aadd7e8b2023f4f54a8ad2569bb04fd90a0a24c87bd5d29716ea1a4a21e86d0dd217c4156e19dd2839588283c509a6a42690be43521424cea174a0c5260a1a549908a59c92141482ba5e23a47492b6520a909d349399de0ec7)
(br 52
(k 7 14 0x10d9490d64a0e16a5d12136a1a2bcc72d4f12ea944252136909484ba86b269ab72525a92e41d8ead0bf94854c34ad82b0450d8e2b44592ea521ac95b98ae91074de4248592fd1014846bc54c722a909b50d06d4a97f255b83c92a454fa4861ab74c9212fd821cc9728683b1c83c855a18af52430d242a598f072425fb25fa1fa8b1fa86a0ec71367ea5dd341)
(k 6 10 0x76a1ac12b4fd0932858f070d621a99a695a9287a9e5fb3d15a7ea0e284ad30457a64d60e64b98e993cc847e982bf09b3153a54899274932858ee9)))))
(br 131
(br 87
(br 88
(k 6 8 0x112c52a4254998784ca544ca26de1d498aaf43047999ce7220c4ca5435a264e157504ee9522552fd)
(br 74
(k 6 8 0x54c7445a6445b544c9521fb37484d26a9bc3b58a4c82663af55b9ab4b0ed13a478c96e3b58a565194849ba42731da8ece5fac7)
(k 7 12 0x2a4f10d52653f2716e6ac24648c57a94d80d2c2732b244549e25f3e8fd448ee16a4ea5635522f11274e922fd419743f5122dcf1122fd418932643f4d541a448935c844756e225011123f4d283608a1244a96ac1424a8962883106810c535a24265fa809da7d9c84f9014c9f431dfa893984e9db19142b70ed44b15e2a3)))
(br 99
(k 6 8 0x5f1cc4a926508c12b49941c9c488ba1ce421ccf15187758846ce4f11067374c24808a11dcad8282f9f4895194f4ec4592727088a76478c847469cd2aa5)
(br 147
(k 7 10 0x5318c488a11f4957aa7c4e8b5304b17aa0c1ad225b12a13321254b17a85697c444f54e982bf3182fd232d444315324a8c15f962f54f9cc354f2284693557e588285830528295528d52dc90b0480afd2208fa4a4411e91b2c842658a50511475827916e951093491abf02a9fa69478554cac5ea8b)
(br 135
(k 7 12 0x109064a9553111117492d1d3118ea124d51123a9a99258bf44850162962990c97e96e56d8a12afd58ba48ea4211ae9162fda086b92941808e93f52b8b7a9cc3541deb6fd4043989d418a923692e98488b1dc4687754ba54a1fa3a51a5ba2ca59d273146435d2f17acec4e94616cc216ea3788b712a4898c3153a773989d0749dd1a6296d52d7)
(br 81
(br 171
(k 6 10 0x4683597d8af50b184aa48488d315eaf11ea11aa53d6721f4a523aed5482949135906570c54697c315ea9f78cec7698a18c2fdea8d2c42f9dac59c88d2c43e97eed548549a41e47d76b15e2d7)
(br 165
(k 7 11 0x149126734eca4a22595113b63a20c4062e6b9da944969a648a518b1d2347d19d263c54288c245b8f14b4d223c4acfa5f2929682dcb552314b7789ac2de2e234b1969cc6e2923c65a8d2a4ced711a6296e12aa4d94234b1a29e35b0b17e86b4698b011b82f9cede16a58a3439bf4cef5)
(k 6 9 0x1e3350737485891ae95482f906a5325e3090e629486a34b13b55212a41adc76b15e2d70fa3c4409ccb14682048d74a12589cdfa11a7897c234b12f9cd8af5)))
(k 5 8 0x889cc2dcb174cec7e8d52dc46b1450ac5d30917e5886097e74962737e9370ee730b17497d8af5))))))
(k 7 12 0x5898af50c52c603110af7891180858a35eb2508d246021468d245ea12b018888d11b0112a46922f592adc9292512f2c52e7725eaf25e57563118084ba344052ec52024a922069418d6f11cd46b77aa64ad0a10a14192ab74ad25788af2dc8d80b544d9520e6a308d7aa5ca9588991e28d069789ea951e27aa443baa56ee9)))))
(br 107
(br 115
(k 7 12 0x714ecd42766b09435024ed0d5288d41c27a8124a8d84cd44a51a52aa56a5053523a465359ec3d82f11292c749293079a9493c4aec454505aa24b1a4c1e8615a4894a46b0633051354689d1173d4a511408a956494c9419e6a88a8562ef)
(br 80
(k 7 11 0x2474374c144c91a48d354f5aa26a4096f3d829352de3a76bc4235e291846afcb18e923524952b22369335464b78281ed2a92adddb0710226b37588b12de3a2041b62ab188bbc264810ef8aac6461e35911a58d251982898ac462a2c6098a2b562ef889daf7)
(br 136
(k 7 11 0x2c4ed0f22d4d223e9530440ad51247dda62bf42bb3f398fd1232656e589e50a0d24c94b2f2c5525247ecfd2f0118225d6243c22562a95a83e832b16769707d54ad442a864d676bf4f834ad43d9022a4d2bf45bdc628408d2731012d8a52c4699ba46a925d6aef)
(br 66
(k 7 13 0x1099aa468d12e41de22361eed06b808d54048085667b01484f2ed87a0a13d404d7530d6ef11a41e5b173550512a4d53d21a9ed661eed78adc4350921247c04979188bc061e2de0ab11093f484a74c50549ae4701469353c4f722f01529013ddaa204b71367e9a4a18a9c3d365ba960abf)
(br 143
(k 6 11 0x5bbc4b52fc5b97e349414d4b70512e2355208db1aa73531454e7a46adde23f4b71e3358288d0e629494a6a9da45e223552b776c3ca68973c652768b73b5fa2de12ef)
(br 150
(k 7 12 0x16e76bf5011e28ea0a76858aa647071055f8b51369758bdcef16a2557e2fcb5a58bf788b12330f16aef4bc8445a2e2922a489316b2fd8e9433f60b370ad3c9123f4ef3147797435513353b4f62a46aa456e2244da32405525b9f54a21e77a252920b010e654ad43f6b2829da94a02b725280876c1eb27bb151a26a62bdd625b)
(k 6 11 0x11525c3e8fe38aa4294d55f8bf27a2a2c52e54c0426d822a56a1ac950b69b5b8ed62bc480a2a18b4d7896211a58c06464563a21e78adddb0708d2d4bf5489f4b8b5315e2f7)))))))
(br 132
(br 119
(k 7 10 0x14abf0859abc426d1a58a842948d428bf14a3151f46adde3290b7349625293d285e31d16247c9713e8e9cd6a129454fb2f47497a3a8ae0d7f110974d8a526e99a52b19cc2e9024694a9b5f91127b1d2942763e2967a4f51d929cd6a1ac94a2e54a6d62e7)
(k 7 11 0x152315e23c52247ce68d14d5a880a7d7ea510a50ac4629fac917e789923250a294b1152b51fa80a345b98a9abc47eb267650c5c0e68aafcb53252650c74399192a63e1cd4e564c909d454e63ecd60e2a4294e2295528ccec548718c83faa5199da4a735f84fd7e58c7c275026494a8bbc536e7))
(br 82
(br 119
(k 5 7 0xbf22cb739c1f49d5f96b111599692d919da3b5cf0716a22a935f88aafdcf1d)
(br 131
(k 7 13 0x16ef148ce716eed01cd1abf498c12fdcf1d07d234892d84aa34b54590124c69464f10f144ad4c91d8f10e29d2241c52673c550116c1013a51a73a3a734491547c8eba4e23b5f83b51af139c952d4b10e21c49573a02bf1e28a9626490d4749d23b155fba4a611d44afc58b24f711a465ce44bc43a51d5f9cf1516e8cbb496a328b88d76c04d73b)
(k 6 11 0x1365fc345fc142f854917119b8f10973c62e91cb49bc44e74d845d0a455239689f8897d7e53c305e3014dc8891786a6e1136d0ae4a5e2a980afe76f7)))
(br 77
(k 7 13 0x23e50a35825f88d2856e58bbc34a8291a52738e71152768273a045490a4a95a629a6220f260d04693c45b8c52b4d2a139dda142c114245502bf142b76a9233b45f96e85284508d23c69e4357e9bcec1a4ae5fb9d1a25c8d077ce6228aa842b48d9bb9d62f7046c157e16e58a5c88afddf1d)
(k 6 11 0x93284e75f83e98a5fcb4a15bbbc325124e9825b89dafc24dd28d284c9628e7325da30462adc3156ec908d32526315494ecd2bf39ce616f493a45256ec98a9153b444a2abf09d9cc7b64b155307))))))))))))))


end OMA.W315FirstRed


theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 :=
  fun r h108 hp hmid e1 e2 e3 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [103, 104] [101] (by decide) OMA.W315FirstRed.r_bits114 OMA.W315FirstRed.b_bits114
      OMA.W315FirstRed.closed114 r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e1
        · exact e3)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl
        · exact e2) h3 h15
